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
v n2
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
v n3
s 34
+ 35 4
= 36 13
imp 37 9
all 38
imp 39 9
imp 33 40
all 41
v n4
= 36 43
imp 44 9
all 45
imp 46 9
= 13 0
imp 47 48
+ 43 4
= 50 34
imp 51 9
all 52
imp 53 9
v n7
+ 55 34
v n6
= 56 57
+ 2 4
* 1 13
s 60
= 59 61
imp 62 9
all 63
imp 64 9
* 4 61
+ 66 1
= 22 67
imp 68 9
all 69
imp 70 9
imp 71 9
imp 65 72
imp 73 9
s 22
+ 75 4
v n11
= 76 77
imp 78 9
all 79
imp 80 9
* 75 34
s 82
= 15 83
imp 84 9
all 85
imp 86 9
* 4 83
+ 88 13
= 43 89
imp 90 9
all 91
imp 92 9
imp 93 9
imp 87 94
imp 95 9
* 75 13
s 97
+ 98 4
s 75
* 100 34
s 101
= 99 102
imp 103 9
all 104
imp 105 9
* 4 102
+ 107 97
= 43 108
imp 109 9
all 110
imp 111 9
imp 112 9
imp 106 113
imp 114 9
imp 96 115
imp 81 116
all 117
all 118
v n5
s 120
+ 121 4
v n9
s 123
* 124 13
s 125
= 122 126
imp 127 9
all 128
imp 129 9
* 4 126
+ 131 120
= 22 132
imp 133 9
all 134
imp 135 9
imp 136 9
imp 130 137
imp 138 9
imp 139 9
imp 119 140
imp 141 9
imp 142 9
imp 74 143
imp 144 9
imp 145 9
all 146
imp 147 9
imp 148 9
all 149
imp 150 9
v n12
= 76 152
imp 153 9
all 154
imp 155 9
imp 156 116
all 157
all 158
s 43
+ 160 4
v n10
s 162
* 163 13
s 164
= 161 165
imp 166 9
all 167
imp 168 9
* 4 165
+ 170 43
= 22 171
imp 172 9
all 173
imp 174 9
imp 175 9
imp 169 176
imp 177 9
imp 178 9
imp 159 179
imp 180 9
imp 181 9
imp 74 182
imp 183 9
imp 184 9
all 185
imp 186 9
imp 187 9
all 188
imp 189 9
v n8
= 76 191
imp 192 9
all 193
imp 194 9
imp 195 116
all 196
all 197
s 57
* 199 13
s 200
= 36 201
imp 202 9
all 203
imp 204 9
* 4 201
+ 206 34
= 22 207
imp 208 9
all 209
imp 210 9
imp 211 9
imp 205 212
imp 213 9
imp 214 9
imp 198 215
imp 216 9
imp 217 9
imp 74 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 223 9
all 224
imp 225 9
* 13 4
* 227 120
= 228 22
imp 229 9
imp 226 230
imp 231 9
imp 232 9
imp 190 233
imp 234 9
imp 235 9
imp 151 236
imp 237 9
imp 238 9
imp 58 239
imp 240 9
imp 241 9
all 242
imp 243 9
imp 244 9
all 245
imp 246 9
imp 247 9
all 248
imp 249 9
imp 250 9
all 251
imp 252 9
imp 54 253
imp 254 9
imp 49 255
imp 256 9
+ 43 1
= 36 258
imp 259 9
all 260
imp 261 9
imp 262 5
+ 258 4
= 264 34
imp 265 9
all 266
imp 267 9
+ 55 1
+ 269 34
= 270 57
+ 152 1
= 76 272
imp 273 9
all 274
imp 275 9
imp 276 116
all 277
all 278
+ 162 1
s 280
* 281 13
s 282
= 161 283
imp 284 9
all 285
imp 286 9
* 4 283
+ 288 43
= 22 289
imp 290 9
all 291
imp 292 9
imp 293 9
imp 287 294
imp 295 9
imp 296 9
imp 279 297
imp 298 9
imp 299 9
imp 74 300
imp 301 9
imp 302 9
all 303
imp 304 9
imp 305 9
all 306
imp 307 9
* 227 43
= 309 22
imp 310 9
imp 226 311
imp 312 9
imp 313 9
imp 308 314
imp 315 9
imp 316 9
imp 151 317
imp 318 9
imp 319 9
imp 271 320
imp 321 9
imp 322 9
all 323
imp 324 9
imp 325 9
all 326
imp 327 9
imp 328 9
all 329
imp 330 9
imp 331 9
all 332
imp 333 9
imp 268 334
imp 335 9
imp 263 336
imp 337 9
+ 22 4
= 339 13
imp 340 9
all 341
imp 342 9
imp 338 343
imp 257 344
all 345
all 346
imp 42 347
all 348
all 349"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 231 6
imp 238 89
all 239
imp 240 89
all 241
s 112
= 7 243
imp 244 89
all 245
imp 246 89
* 243 1
+ 248 5
= 249 17
imp 250 89
all 251
imp 252 89
imp 253 89
imp 247 254
imp 255 89
imp 256 89
all 257
imp 258 89
all 259
all 260
= 7 112
imp 262 89
all 263
imp 264 89
+ 69 1
= 266 112
imp 267 89
imp 265 268
imp 269 89
imp 270 89
all 271
imp 272 89
imp 273 89
all 274
imp 275 89
imp 235 276
all 277
all 278
= 17 0
= 5 0
imp 280 281
= 231 112
imp 283 89
all 284
imp 285 89
= 7 127
imp 287 89
all 288
imp 289 89
* 112 17
+ 291 1
= 292 127
imp 293 89
imp 290 294
imp 295 89
imp 296 89
all 297
imp 298 89
imp 286 299
imp 300 89
imp 282 301
imp 302 89
imp 270 303
all 304
all 305
all 306
all 307
imp 281 191
= 231 17
imp 310 89
all 311
imp 312 89
imp 313 273
imp 314 89
imp 309 315
imp 316 89
imp 317 89
all 318
imp 319 89
all 320
all 321
= 25 112
imp 323 89
all 324
imp 325 89
imp 326 201
imp 117 191
imp 328 89
imp 327 329
imp 330 89
imp 331 89
all 332
imp 333 89
all 334
all 335
= 7 17
imp 337 89
all 338
imp 339 89
imp 200 340
all 341
all 342
imp 186 89
imp 344 204
all 345
all 346
s 127
+ 348 1
= 349 112
imp 350 89
all 351
imp 352 89
s 146
+ 354 1
= 355 148
imp 356 89
all 357
imp 358 89
imp 108 359
imp 313 360
imp 353 361
all 362
all 363
all 364
all 365
s 51
+ 367 1
* 51 5
s 369
= 368 370
imp 371 89
all 372
imp 373 89
* 1 370
+ 375 51
= 17 376
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
= 169 0
imp 384 89
all 385
imp 386 89
* 168 112
s 388
= 7 389
imp 390 89
all 391
imp 392 89
* 1 389
+ 394 5
= 127 395
imp 396 89
all 397
imp 398 89
imp 399 89
imp 393 400
imp 401 89
* 168 5
s 403
+ 404 1
s 168
* 406 112
s 407
= 405 408
imp 409 89
all 410
imp 411 89
* 1 408
+ 413 403
= 127 414
imp 415 89
all 416
imp 417 89
imp 418 89
imp 412 419
imp 420 89
imp 402 421
imp 387 422
all 423
all 424
imp 383 89
imp 425 426
imp 427 89
imp 428 89
imp 383 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
= 231 69
imp 438 89
all 439
imp 440 89
imp 235 441
imp 313 442
all 443
all 444
* 112 1
= 446 17
imp 447 89
all 448
imp 449 89
= 446 69
imp 451 89
all 452
imp 453 89
imp 450 454
all 455
all 456
all 457
imp 173 108
all 459
all 460
= 25 69
imp 462 89
all 463
imp 464 89
imp 235 465
all 466
all 467
= 8 112
imp 469 89
all 470
imp 471 89
= 59 17
imp 473 89
all 474
imp 475 89
imp 472 476
imp 235 477
all 478
imp 121 89
imp 479 480
imp 481 89
imp 482 89
imp 235 483
imp 484 89
imp 485 89
all 486
imp 487 89
all 488
all 489
* 389 1
+ 491 5
= 492 127
imp 493 89
all 494
imp 495 89
imp 496 89
imp 393 497
imp 498 89
imp 499 402
all 500
all 501
all 502
all 503
imp 402 89
all 505
imp 506 89
all 507
all 508
all 509
* 5 5
* 5 511
s 512
= 58 513
imp 514 89
all 515
imp 516 89
imp 235 517
all 518
* 291 59
* 148 70
= 520 521
all 522
all 523
all 524
all 525
= 231 127
imp 527 89
all 528
imp 529 89
= 8 127
imp 531 89
all 532
imp 533 89
v n5
= 59 535
imp 536 89
all 537
imp 538 89
imp 534 539
imp 235 540
all 541
* 168 535
s 543
* 544 5
* 243 535
s 546
* 547 1
s 548
= 545 549
imp 550 89
all 551
imp 552 89
imp 553 89
all 554
imp 555 89
imp 340 556
imp 326 557
imp 542 558
imp 530 559
all 560
all 561
all 562
all 563
s 70
* 5 565
+ 566 1
* 17 567
s 568
s 69
* 570 565
= 569 571
all 572
all 573
all 574
= 59 112
imp 576 89
all 577
imp 578 89
imp 204 579
imp 235 580
all 581
* 6 127
s 583
* 584 1
* 243 127
s 586
* 587 17
s 588
= 585 589
imp 590 89
all 591
imp 592 89
imp 265 593
all 594
imp 595 89
all 596
imp 597 89
imp 582 598
imp 313 599
all 600
all 601
s 248
+ 291 5
* 603 604
+ 17 605
* 1 604
+ 607 17
* 608 243
+ 609 5
= 606 610
all 611
all 612
all 613
all 614
= 169 587
imp 616 89
all 617
imp 618 89
* 1 587
+ 620 17
= 535 621
imp 622 89
all 623
imp 624 89
imp 625 89
imp 619 626
imp 627 89
* 587 1
= 629 5
imp 630 89
all 631
imp 632 89
+ 535 5
= 634 621
imp 635 89
all 636
imp 637 89
imp 638 89
imp 619 639
imp 640 89
imp 633 641
imp 628 642
all 643
all 644
all 645
all 646
all 647
= 59 127
imp 649 89
all 650
imp 651 89
imp 472 652
imp 235 653
all 654
= 5 621
imp 656 89
all 657
imp 658 89
imp 659 89
imp 619 660
imp 661 89
= 169 535
imp 663 89
all 664
imp 665 89
v n6
* 168 667
s 668
= 7 669
imp 670 89
all 671
imp 672 89
v n7
* 1 669
+ 675 5
= 674 676
imp 677 89
all 678
imp 679 89
imp 680 89
imp 673 681
imp 682 89
= 112 676
imp 684 89
all 685
imp 686 89
imp 687 89
imp 673 688
imp 689 89
imp 683 690
imp 666 691
all 692
all 693
imp 694 89
imp 662 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 472 700
imp 655 701
imp 286 702
all 703
all 704
all 705
all 706
imp 402 534
all 708
all 709
all 710
all 711
s 535
= 349 713
imp 714 89
all 715
imp 716 89
* 348 5
+ 718 112
= 719 535
* 348 1
+ 721 17
= 722 535
imp 723 204
imp 720 724
imp 717 725
all 726
all 727
all 728
all 729
all 730
all 731
= 169 243
imp 733 89
all 734
imp 735 89
+ 248 17
= 737 127
imp 738 89
all 739
imp 740 89
imp 741 89
imp 736 742
imp 743 89
= 249 127
imp 745 89
all 746
imp 747 89
imp 748 89
imp 247 749
imp 750 89
imp 751 104
imp 744 752
all 753
all 754
all 755
all 756
imp 402 499
all 758
all 759
all 760
all 761
= 7 587
imp 763 89
all 764
imp 765 89
+ 620 5
= 535 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 766 772
imp 773 89
imp 774 104
imp 628 775
all 776
all 777
all 778
all 779
all 780
= 128 5
imp 782 89
all 783
imp 784 89
* 168 127
s 786
= 7 787
imp 788 89
all 789
imp 790 89
* 1 787
+ 792 5
= 112 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 791 798
imp 799 89
imp 683 800
imp 666 801
all 802
all 803
imp 804 89
all 805
imp 806 89
imp 785 807
imp 479 808
imp 235 809
all 810
all 811
all 812
all 813
+ 243 1
s 718
= 815 816
imp 817 89
all 818
imp 819 89
* 1 816
+ 821 112
= 17 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 820 827
imp 828 89
= 169 667
imp 830 89
all 831
imp 832 89
* 168 674
s 834
= 7 835
imp 836 89
all 837
imp 838 89
v n8
* 1 835
+ 841 5
= 840 842
imp 843 89
all 844
imp 845 89
imp 846 89
imp 839 847
imp 848 89
imp 849 402
imp 833 850
all 851
all 852
imp 853 89
imp 829 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
all 862
all 863
all 864
all 865
* 168 840
s 867
= 7 868
imp 869 89
all 870
imp 871 89
v n9
* 1 868
+ 874 5
= 873 875
imp 876 89
all 877
imp 878 89
imp 879 89
imp 872 880
imp 881 89
imp 882 683
imp 666 883
all 884
all 885
= 169 112
imp 887 89
all 888
imp 889 89
= 535 793
imp 891 89
all 892
imp 893 89
imp 894 89
imp 791 895
imp 896 89
imp 897 683
imp 890 898
imp 886 899
all 900
all 901
all 902
all 903
all 904
all 905
all 906
imp 833 422
all 908
all 909
imp 829 89
imp 910 911
imp 912 89
imp 913 89
imp 383 914
imp 915 89
imp 916 89
all 917
imp 918 89
imp 919 89
all 920
imp 921 89
s 667
= 169 923
imp 924 89
all 925
imp 926 89
imp 927 422
all 928
all 929
* 348 112
s 931
+ 932 1
s 348
* 934 5
s 935
= 933 936
imp 937 89
all 938
imp 939 89
* 1 936
+ 941 931
= 17 942
imp 943 89
all 944
imp 945 89
imp 946 89
imp 940 947
imp 948 89
imp 949 89
imp 930 950
imp 951 89
imp 952 89
imp 383 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
all 959
imp 960 89
imp 922 961
all 962
all 963
imp 922 89
all 965
imp 966 89
all 967
= 815 370
imp 969 89
all 970
imp 971 89
+ 375 112
= 17 973
imp 974 89
all 975
imp 976 89
imp 977 89
imp 972 978
imp 979 89
imp 980 89
imp 425 981
imp 982 89
imp 983 89
imp 383 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 1 51
imp 992 993
all 994
= 815 936
imp 996 89
all 997
imp 998 89
+ 941 112
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 999 1005
imp 1006 89
imp 1007 89
imp 930 1008
imp 1009 89
imp 1010 89
imp 383 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
= 169 674
imp 1020 89
all 1021
imp 1022 89
imp 1023 422
all 1024
all 1025
* 713 5
s 1027
= 815 1028
imp 1029 89
all 1030
imp 1031 89
* 1 1028
+ 1033 112
= 17 1034
imp 1035 89
all 1036
imp 1037 89
imp 1038 89
imp 1032 1039
imp 1040 89
imp 1041 89
imp 1026 1042
imp 1043 89
imp 1044 89
imp 383 1045
imp 1046 89
imp 1047 89
all 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
* 168 1
= 5 1054
imp 1055 89
imp 1053 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1019 1061
all 1062
all 1063
imp 922 235
all 1065
all 1066
= 349 1028
imp 1068 89
all 1069
imp 1070 89
+ 1033 127
= 17 1072
imp 1073 89
all 1074
imp 1075 89
imp 1076 89
imp 1071 1077
imp 1078 89
imp 1079 89
imp 1026 1080
imp 1081 89
imp 1082 89
imp 383 1083
imp 1084 89
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
all 1089
imp 1090 89
imp 1053 104
imp 1091 1092
all 1093
all 1094
all 1095
s 674
+ 1097 1
= 1098 667
imp 1099 89
all 1100
imp 1101 89
= 127 0
imp 1102 1103
+ 667 1
= 1105 674
imp 1106 89
all 1107
imp 1108 89
+ 873 112
v n10
= 1110 1111
v n15
= 169 1113
imp 1114 89
all 1115
imp 1116 89
imp 1117 422
all 1118
all 1119
+ 713 1
v n13
s 1122
* 1123 5
s 1124
= 1121 1125
imp 1126 89
all 1127
imp 1128 89
* 1 1125
+ 1130 535
= 17 1131
imp 1132 89
all 1133
imp 1134 89
imp 1135 89
imp 1129 1136
imp 1137 89
imp 1138 89
imp 1120 1139
imp 1140 89
imp 1141 89
imp 383 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
v n14
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 422
all 1156
all 1157
v n12
s 1159
* 1160 5
s 1161
= 349 1162
imp 1163 89
all 1164
imp 1165 89
* 1 1162
+ 1167 127
= 17 1168
imp 1169 89
all 1170
imp 1171 89
imp 1172 89
imp 1166 1173
imp 1174 89
imp 1175 89
imp 1158 1176
imp 1177 89
imp 1178 89
imp 383 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
= 169 840
imp 1188 89
all 1189
imp 1190 89
imp 1191 422
all 1192
all 1193
* 923 5
s 1195
= 815 1196
imp 1197 89
all 1198
imp 1199 89
* 1 1196
+ 1201 112
= 17 1202
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
imp 1200 1207
imp 1208 89
imp 1209 89
imp 1194 1210
imp 1211 89
imp 1212 89
imp 383 1213
imp 1214 89
imp 1215 89
all 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
* 59 840
= 1222 17
imp 1223 89
imp 1221 1224
imp 1225 89
imp 1226 89
imp 1187 1227
imp 1228 89
imp 1229 89
imp 1150 1230
imp 1231 89
imp 1232 89
imp 1112 1233
imp 1234 89
imp 1235 89
all 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1109 1247
imp 1248 89
imp 1104 1249
imp 1250 89
+ 535 112
= 1252 667
v n11
= 169 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 422
all 1259
all 1260
s 873
* 1262 5
s 1263
= 1121 1264
imp 1265 89
all 1266
imp 1267 89
* 1 1264
+ 1269 535
= 17 1270
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
imp 1268 1275
imp 1276 89
imp 1277 89
imp 1261 1278
imp 1279 89
imp 1280 89
imp 383 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
= 169 1111
imp 1290 89
all 1291
imp 1292 89
imp 1293 422
all 1294
all 1295
s 840
* 1297 5
s 1298
= 349 1299
imp 1300 89
all 1301
imp 1302 89
* 1 1299
+ 1304 127
= 17 1305
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
imp 1303 1310
imp 1311 89
imp 1312 89
imp 1296 1313
imp 1314 89
imp 1315 89
imp 383 1316
imp 1317 89
imp 1318 89
all 1319
imp 1320 89
imp 1321 89
all 1322
imp 1323 89
* 59 127
= 1325 17
imp 1221 1326
imp 1324 1327
imp 1289 1328
imp 1253 1329
imp 1251 1330
all 1331
all 1332
all 1333
all 1334
all 1335
all 1336
all 1337
= 815 17
imp 1339 89
all 1340
imp 1341 89
imp 1342 191
imp 1326 89
imp 1221 1344
imp 1345 89
imp 1346 89
imp 1324 1347
imp 1348 89
imp 1349 89
imp 1289 1350
imp 1351 89
imp 1352 89
imp 1253 1353
imp 1354 89
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 326 1367
imp 1368 89
imp 1343 1369
imp 1370 89
imp 1371 191
imp 1342 1372
all 1373
all 1374
all 1375
imp 353 281
= 113 127
imp 1378 89
all 1379
imp 1380 89
+ 667 112
= 1382 674
= 169 1159
imp 1384 89
all 1385
imp 1386 89
imp 1387 422
all 1388
all 1389
s 1111
* 1391 5
s 1392
= 1121 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 535
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1390 1407
imp 1408 89
imp 1409 89
imp 383 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
= 349 1264
imp 1419 89
all 1420
imp 1421 89
+ 1269 127
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1261 1431
imp 1432 89
imp 1433 89
imp 383 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
* 59 535
= 1443 17
imp 1444 89
imp 1221 1445
imp 1446 89
imp 1447 89
imp 1442 1448
imp 1449 89
imp 1450 89
imp 1418 1451
imp 1452 89
imp 1453 89
imp 1383 1454
imp 1455 89
imp 1456 89
all 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
imp 1381 1468
imp 1469 89
imp 1377 1470
imp 1471 89
+ 934 1
= 1473 243
imp 1474 89
all 1475
imp 1476 89
imp 1477 191
= 815 348
imp 1479 89
all 1480
imp 1481 89
+ 923 112
= 1483 1097
= 169 1160
imp 1485 89
all 1486
imp 1487 89
imp 1488 422
all 1489
all 1490
s 1391
* 1492 5
s 1493
= 1121 1494
imp 1495 89
all 1496
imp 1497 89
* 1 1494
+ 1499 535
= 17 1500
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
imp 1498 1505
imp 1506 89
imp 1507 89
imp 1491 1508
imp 1509 89
imp 1510 89
imp 383 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
s 1254
= 169 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 422
all 1525
all 1526
s 1262
* 1528 5
s 1529
= 349 1530
imp 1531 89
all 1532
imp 1533 89
* 1 1530
+ 1535 127
= 17 1536
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
imp 1534 1541
imp 1542 89
imp 1543 89
imp 1527 1544
imp 1545 89
imp 1546 89
imp 383 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 1347
imp 1556 89
imp 1557 89
imp 1519 1558
imp 1559 89
imp 1560 89
imp 1484 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1482 1575
imp 1576 89
imp 1478 1577
imp 1578 89
* 243 5
* 1 168
= 1580 1581
imp 1579 1582
imp 1472 1583
all 1584
all 1585
all 1586
all 1587
imp 1326 1251
imp 1221 1589
imp 1324 1590
imp 1289 1591
imp 1253 1592
all 1593
all 1594
all 1595
all 1596
all 1597
all 1598
all 1599
+ 243 17
= 1601 127
= 1121 127
imp 1603 89
all 1604
imp 1605 89
imp 1606 281
= 128 535
imp 1608 89
all 1609
imp 1610 89
+ 674 112
= 1612 840
= 169 1122
imp 1614 89
all 1615
imp 1616 89
imp 1617 422
all 1618
all 1619
* 1520 5
s 1621
= 1121 1622
imp 1623 89
all 1624
imp 1625 89
* 1 1622
+ 1627 535
= 17 1628
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
imp 1626 1633
imp 1634 89
imp 1635 89
imp 1620 1636
imp 1637 89
imp 1638 89
imp 383 1639
imp 1640 89
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
= 349 1393
imp 1648 89
all 1649
imp 1650 89
+ 1398 127
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1651 1657
imp 1658 89
imp 1659 89
imp 1390 1660
imp 1661 89
imp 1662 89
imp 383 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 1448
imp 1672 89
imp 1673 89
imp 1647 1674
imp 1675 89
imp 1676 89
imp 1613 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
imp 1611 1691
imp 1692 89
imp 1607 1693
imp 1694 89
= 1121 348
imp 1696 89
all 1697
imp 1698 89
imp 1699 191
= 349 535
imp 1701 89
all 1702
imp 1703 89
+ 1097 112
= 1705 840
= 349 1494
imp 1707 89
all 1708
imp 1709 89
+ 1499 127
= 17 1711
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
imp 1710 1716
imp 1717 89
imp 1718 89
imp 1491 1719
imp 1720 89
imp 1721 89
imp 383 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 1347
imp 1731 89
imp 1732 89
imp 1647 1733
imp 1734 89
imp 1735 89
imp 1706 1736
imp 1737 89
imp 1738 89
all 1739
imp 1740 89
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
all 1748
imp 1749 89
imp 1704 1750
imp 1751 89
imp 1700 1752
imp 1753 89
s 713
+ 1755 1
= 1756 348
imp 1757 89
all 1758
imp 1759 89
imp 1760 216
= 1705 1297
= 169 1123
imp 1763 89
all 1764
imp 1765 89
imp 1766 422
all 1767
all 1768
s 1520
* 1770 5
s 1771
= 1121 1772
imp 1773 89
all 1774
imp 1775 89
* 1 1772
+ 1777 535
= 17 1778
imp 1779 89
all 1780
imp 1781 89
imp 1782 89
imp 1776 1783
imp 1784 89
imp 1785 89
imp 1769 1786
imp 1787 89
imp 1788 89
imp 383 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
+ 535 127
* 59 1798
= 1799 17
imp 1800 89
imp 1221 1801
imp 1802 89
imp 1803 89
imp 1730 1804
imp 1805 89
imp 1806 89
imp 1797 1807
imp 1808 89
imp 1809 89
imp 1762 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 717 1824
imp 1825 89
imp 1761 1826
imp 1827 89
imp 1754 1828
imp 1695 1829
imp 1602 1830
all 1831
all 1832
all 1833
all 1834
all 1835
imp 353 191
imp 1442 1347
imp 1838 89
imp 1839 89
imp 1418 1840
imp 1841 89
imp 1842 89
imp 1383 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1381 1857
imp 1858 89
imp 1837 1859
imp 1860 89
imp 1861 104
imp 1472 1862
all 1863
all 1864
all 1865
all 1866
= 51 0
imp 180 1868
+ 127 112
= 1870 127
= 169 873
imp 1872 89
all 1873
imp 1874 89
imp 1875 422
all 1876
all 1877
* 1097 5
s 1879
= 1121 1880
imp 1881 89
all 1882
imp 1883 89
* 1 1880
+ 1885 535
= 17 1886
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
imp 1884 1891
imp 1892 89
imp 1893 89
imp 1878 1894
imp 1895 89
imp 1896 89
imp 383 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
= 349 1880
imp 1906 89
all 1907
imp 1908 89
+ 1885 127
= 17 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1909 1915
imp 1916 89
imp 1917 89
imp 1878 1918
imp 1919 89
imp 1920 89
imp 383 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
* 59 51
= 1930 17
imp 1931 89
imp 1221 1932
imp 1933 89
imp 1934 89
imp 1929 1935
imp 1936 89
imp 1937 89
imp 1905 1938
imp 1939 89
imp 1940 89
imp 1871 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 92 1955
imp 1956 89
imp 1869 1957
imp 1958 89
all 1959
= 0 0
imp 186 1961
= 1870 535
= 1121 1299
imp 1964 89
all 1965
imp 1966 89
+ 1304 535
= 17 1968
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
imp 1967 1973
imp 1974 89
imp 1975 89
imp 1296 1976
imp 1977 89
imp 1978 89
imp 383 1979
imp 1980 89
imp 1981 89
all 1982
imp 1983 89
imp 1984 89
all 1985
imp 1986 89
* 59 0
= 1988 17
imp 1989 89
imp 1221 1990
imp 1991 89
imp 1992 89
imp 1929 1993
imp 1994 89
imp 1995 89
imp 1987 1996
imp 1997 89
imp 1998 89
imp 1963 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 204 2013
imp 2014 89
imp 1962 2015
imp 2016 89
imp 186 2017
all 2018
all 2019
= 349 243
imp 2021 89
all 2022
imp 2023 89
imp 2024 191
= 815 127
imp 2026 89
all 2027
imp 2028 89
= 1483 674
imp 1418 1558
imp 2031 89
imp 2032 89
imp 2030 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2029 2047
imp 2048 89
imp 2025 2049
imp 2050 89
imp 1477 216
imp 1555 1804
imp 2053 89
imp 2054 89
imp 1519 2055
imp 2056 89
imp 2057 89
imp 1484 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 1482 2072
imp 2073 89
imp 2052 2074
imp 2075 89
imp 2051 2076
imp 1472 2077
all 2078
all 2079
all 2080
all 2081
imp 1606 280
* 59 667
= 2084 17
imp 2085 89
imp 1221 2086
imp 2087 89
imp 2088 89
imp 1671 2089
imp 2090 89
imp 2091 89
imp 1647 2092
imp 2093 89
imp 2094 89
imp 1613 2095
imp 2096 89
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 1611 2109
imp 2110 89
imp 2083 2111
imp 2112 89
imp 1699 281
imp 1730 1448
imp 2115 89
imp 2116 89
imp 1647 2117
imp 2118 89
imp 2119 89
imp 1706 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 1704 2134
imp 2135 89
imp 2114 2136
imp 2137 89
imp 1611 1378
+ 535 1
= 2140 127
imp 2141 89
all 2142
imp 2143 89
imp 2144 191
imp 2145 89
imp 2139 2146
imp 2147 89
* 5 243
= 2149 70
imp 2148 2150
imp 2138 2151
imp 2113 2152
all 2153
all 2154
all 2155
all 2156
all 2157
= 1 112
imp 280 2159
+ 446 5
= 2161 127
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
imp 265 2166
imp 2167 89
imp 286 2168
imp 2169 89
imp 2160 2170
imp 2171 89
imp 270 2172
all 2173
all 2174
all 2175
all 2176
= 1 17
imp 281 2178
+ 70 5
= 2180 112
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 340 2185
imp 2186 89
imp 313 2187
imp 2188 89
imp 2179 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
all 2194
all 2195
= 815 535
imp 2197 89
all 2198
imp 2199 89
* 127 112
+ 2201 17
= 2202 535
imp 2203 89
imp 2200 2204
imp 2205 89
= 7 535
imp 2207 89
all 2208
imp 2209 89
* 127 5
+ 2211 1
= 2212 535
imp 2213 89
imp 2210 2214
imp 2215 89
= 112 5
= 17 1
imp 2218 89
imp 2217 2219
imp 2220 89
imp 2216 2221
imp 2206 2222
all 2223
all 2224
all 2225
all 2226
all 2227
all 2228
imp 2172 270
imp 303 2230
imp 286 2231
all 2232
all 2233
all 2234
all 2235
imp 2172 267
imp 303 2237
all 2238
all 2239
all 2240
all 2241
all 268
imp 2243 89
imp 317 2244
all 2245
all 2246
all 2247
= 367 0
imp 2249 280
= 231 367
imp 2251 89
all 2252
imp 2253 89
= 7 367
imp 2255 89
all 2256
imp 2257 89
* 367 112
+ 2259 1
= 2260 535
imp 2261 89
imp 2258 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2254 2267
imp 2268 89
imp 2250 2269
imp 2270 89
imp 1754 108
imp 1695 2272
imp 353 2273
imp 2271 2274
all 2275
all 2276
all 2277
all 2278
all 2279
imp 2249 191
* 367 5
+ 2282 1
= 2283 127
imp 2284 89
imp 2258 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2254 2290
imp 2291 89
imp 2281 2292
imp 2293 89
imp 2294 89
all 2295
= 266 535
imp 2297 89
imp 265 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 313 2303
imp 2304 89
imp 309 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
hyp
spec 321 17 2311
spec 2310 367 2312
imp 717 281
+ 1297 112
= 2315 674
= 349 1772
imp 2317 89
all 2318
imp 2319 89
+ 1777 127
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2320 2326
imp 2327 89
imp 2328 89
imp 1769 2329
imp 2330 89
imp 2331 89
imp 383 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 2340 1448
imp 2341 89
imp 2342 89
imp 1418 2343
imp 2344 89
imp 2345 89
imp 2316 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 1606 2360
imp 2361 89
imp 2314 2362
imp 2363 89
imp 1704 280
+ 840 112
= 2366 674
= 349 1622
imp 2368 89
all 2369
imp 2370 89
+ 1627 127
= 17 2372
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
imp 2371 2377
imp 2378 89
imp 2379 89
imp 1620 2380
imp 2381 89
imp 2382 89
imp 383 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 2089
imp 2392 89
imp 2393 89
imp 1418 2394
imp 2395 89
imp 2396 89
imp 2367 2397
imp 2398 89
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
all 2403
imp 2404 89
imp 2405 89
all 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2144 2411
imp 2412 89
imp 2365 2413
imp 2414 89
= 1121 5
imp 2416 89
all 2417
imp 2418 89
imp 2249 281
* 367 17
+ 2421 1
= 2422 535
imp 2423 89
imp 2258 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
imp 2254 2429
imp 2430 89
imp 2420 2431
imp 2432 89
+ 923 1
= 2434 17
imp 2435 89
all 2436
imp 2437 89
= 1121 667
imp 2439 89
all 2440
imp 2441 89
= 112 0
imp 2442 2443
= 1105 535
imp 2445 89
all 2446
imp 2447 89
= 1110 840
* 59 674
= 2450 17
imp 2451 89
imp 1221 2452
imp 2453 89
imp 2454 89
imp 1187 2455
imp 2456 89
imp 2457 89
imp 1647 2458
imp 2459 89
imp 2460 89
imp 2449 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2448 2475
imp 2476 89
imp 2444 2477
imp 2478 89
= 1121 923
imp 2480 89
all 2481
imp 2482 89
imp 2483 191
= 2434 535
imp 2485 89
all 2486
imp 2487 89
+ 1262 112
= 2489 840
s 1151
= 169 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 422
all 2496
all 2497
s 1160
* 2499 5
s 2500
= 349 2501
imp 2502 89
all 2503
imp 2504 89
* 1 2501
+ 2506 127
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2505 2512
imp 2513 89
imp 2514 89
imp 2498 2515
imp 2516 89
imp 2517 89
imp 383 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
imp 2526 1347
imp 2527 89
imp 2528 89
imp 1647 2529
imp 2530 89
imp 2531 89
imp 2490 2532
imp 2533 89
imp 2534 89
all 2535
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
imp 2488 2546
imp 2547 89
imp 2484 2548
imp 2549 89
imp 2550 785
imp 2479 2551
imp 2438 2552
imp 2433 2553
= 2260 667
imp 2555 89
imp 2258 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2254 2561
imp 2562 89
imp 2250 2563
imp 2564 89
= 1098 112
imp 2566 89
all 2567
imp 2568 89
= 2434 674
imp 2570 89
all 2571
imp 2572 89
imp 2573 281
+ 674 1
= 2575 667
imp 2576 89
all 2577
imp 2578 89
+ 1111 112
= 2580 873
= 1121 1162
imp 2582 89
all 2583
imp 2584 89
+ 1167 535
= 17 2586
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
imp 1158 2594
imp 2595 89
imp 2596 89
imp 383 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
= 349 1125
imp 2606 89
all 2607
imp 2608 89
+ 1130 127
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2617 89
imp 1120 2618
imp 2619 89
imp 2620 89
imp 383 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 1448
imp 2630 89
imp 2631 89
imp 2605 2632
imp 2633 89
imp 2634 89
imp 2581 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2579 2649
imp 2650 89
imp 2574 2651
imp 2652 89
= 2434 1097
imp 2654 89
all 2655
imp 2656 89
imp 2657 191
+ 1391 112
= 2659 873
s 1113
= 169 2661
imp 2662 89
all 2663
imp 2664 89
imp 2665 422
all 2666
all 2667
s 1123
* 2669 5
s 2670
= 349 2671
imp 2672 89
all 2673
imp 2674 89
* 1 2671
+ 2676 127
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2675 2682
imp 2683 89
imp 2684 89
imp 2668 2685
imp 2686 89
imp 2687 89
imp 383 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 2696 1347
imp 2697 89
imp 2698 89
imp 2605 2699
imp 2700 89
imp 2701 89
imp 2660 2702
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
imp 1102 2716
imp 2717 89
imp 2658 2718
imp 2719 89
imp 2720 108
imp 2653 2721
imp 2569 2722
imp 2565 2723
all 2724
= 2260 674
imp 2726 89
imp 2258 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2254 2732
imp 2733 89
imp 2250 2734
imp 2735 89
+ 1297 1
= 2737 112
imp 2738 89
all 2739
imp 2740 89
= 1098 840
imp 2742 89
all 2743
imp 2744 89
imp 2745 281
+ 840 1
= 2747 674
imp 2748 89
all 2749
imp 2750 89
+ 1254 112
= 2752 1111
v n16
= 169 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 422
all 2759
all 2760
* 2491 5
s 2762
= 349 2763
imp 2764 89
all 2765
imp 2766 89
* 1 2763
+ 2768 127
= 17 2769
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
imp 2767 2774
imp 2775 89
imp 2776 89
imp 2761 2777
imp 2778 89
imp 2779 89
imp 383 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 1448
imp 2789 89
imp 2790 89
imp 1150 2791
imp 2792 89
imp 2793 89
imp 2753 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
imp 2751 2808
imp 2809 89
imp 2746 2810
imp 2811 89
= 1098 1297
imp 2813 89
all 2814
imp 2815 89
imp 2816 191
= 2737 674
imp 2818 89
all 2819
imp 2820 89
+ 1520 112
= 2822 1111
s 2754
= 169 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 422
all 2829
all 2830
s 2491
* 2832 5
s 2833
= 349 2834
imp 2835 89
all 2836
imp 2837 89
* 1 2834
+ 2839 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2838 2845
imp 2846 89
imp 2847 89
imp 2831 2848
imp 2849 89
imp 2850 89
imp 383 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 1347
imp 2860 89
imp 2861 89
imp 1150 2862
imp 2863 89
imp 2864 89
imp 2823 2865
imp 2866 89
imp 2867 89
all 2868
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
imp 2821 2879
imp 2880 89
imp 2817 2881
imp 2882 89
imp 2883 108
imp 2812 2884
imp 2741 2885
imp 2736 2886
all 2887
all 2888
= 2260 840
imp 2890 89
imp 2258 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2254 2896
imp 2897 89
imp 2250 2898
imp 2899 89
= 2737 127
imp 2901 89
all 2902
imp 2903 89
imp 2904 281
= 128 840
imp 2906 89
all 2907
imp 2908 89
= 1612 1254
= 1121 2763
imp 2911 89
all 2912
imp 2913 89
+ 2768 535
= 17 2915
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
imp 2914 2920
imp 2921 89
imp 2922 89
imp 2761 2923
imp 2924 89
imp 2925 89
imp 383 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 1674
imp 2935 89
imp 2936 89
imp 2910 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2909 2951
imp 2952 89
imp 2905 2953
imp 2954 89
= 2737 348
imp 2956 89
all 2957
imp 2958 89
imp 2959 191
= 349 840
imp 2961 89
all 2962
imp 2963 89
= 1705 1254
imp 2934 1733
imp 2966 89
imp 2967 89
imp 2965 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2976 89
all 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2964 2982
imp 2983 89
imp 2960 2984
imp 2985 89
imp 2986 108
imp 2955 2987
imp 353 2988
imp 2900 2989
all 2990
all 2991
all 2992
spec 2279 112 2311
spec 2993 127 2994
spec 2889 1 2995
spec 2725 17 2996
spec 2554 5 2997
mp 2294 2998 2311
= 2283 535
imp 3000 89
imp 2258 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2254 3006
imp 3007 89
imp 2281 3008
imp 3009 89
= 2434 5
imp 3011 89
all 3012
imp 3013 89
imp 3010 3014
spec 3015 1 2311
mp 2294 3016 2311
mp 2419 2999 3017
mp 2415 3018 2311
imp 2419 280
= 8 535
imp 3021 89
all 3022
imp 3023 89
= 1870 840
imp 1929 2089
imp 3026 89
imp 3027 89
imp 1647 3028
imp 3029 89
imp 3030 89
imp 3025 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3024 3045
imp 3046 89
imp 3020 3047
imp 3048 89
+ 127 51
+ 535 51
= 3051 1
+ 51 127
= 1 713
= 713 1
+ 1 535
= 2140 3056
spec 15 127 2311
spec 3057 51 3058
= 1 3051
+ 127 0
s 3061
+ 535 0
s 3063
= 3064 193
add0 127
law 3066
refl 3062
law 3068
subst 3065 3061 127 3067 3069
addS 127 0
law 3071
subst 3052 3062 348 3070 3072
refl 3050
law 3074
subst 3060 3050 348 3073 3075
subst 3055 3050 3053 3059 3076
refl 348
law 3078
subst 3054 348 3053 3077 3079
subst 3052 3053 348 3080 3059
subst 3049 3050 348 3081 2311
mp 2364 3019 3082
mp 117 2311 3083
intro 3084
gen 3085
mp 2296 2313 3086
intro 3087
dne 3088
intro 3089
intro 3090
gen 3091
gen 3092
intro 3093
gen 3094
gen 3095
intro 3096
= 2140 667
imp 3098 89
all 3099
imp 3100 89
imp 3101 1608
imp 2448 191
imp 3103 89
imp 3102 3104
imp 3105 89
imp 3106 89
all 3107
= 25 674
imp 3109 89
all 3110
imp 3111 89
= 8 667
imp 3112 3113
= 2575 17
imp 3115 89
all 3116
imp 3117 89
imp 3118 191
imp 3119 89
imp 3114 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
spec 335 127 2311
spec 3125 112 3126
imp 890 89
= 815 5
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3133 472
spec 346 5 2311
spec 3134 17 3135
* 17 713
s 3137
+ 3138 1
= 3139 3137
imp 3140 89
all 3141
imp 3142 89
* 5 348
spec 181 3144 2311
* 112 713
+ 3146 1
= 3147 3137
imp 3148 89
all 3149
imp 3150 89
= 3139 3146
imp 3152 89
all 3153
imp 3154 89
* 112 923
s 3156
+ 3157 1
* 127 923
= 3158 3159
imp 3160 89
all 3161
imp 3162 89
+ 3159 1
= 3164 5
imp 3165 89
all 3166
imp 3167 89
= 3158 5
imp 3169 89
all 3170
imp 3171 89
imp 3168 3172
imp 3163 3173
* 127 1097
s 3175
+ 3176 1
= 3177 17
imp 3178 89
all 3179
imp 3180 89
= 3177 5
imp 3182 89
all 3183
imp 3184 89
imp 108 3185
imp 3181 3186
all 3187
* 17 348
s 3144
spec 125 3190 2311
spec 3188 3189 3191
spec 3174 3144 3192
= 1121 713
imp 3194 89
all 3195
imp 3196 89
= 231 713
imp 3198 89
all 3199
imp 3200 89
= 231 923
imp 3202 89
all 3203
imp 3204 89
= 3158 2211
imp 3206 89
all 3207
imp 3208 89
imp 3014 3209
imp 3205 3210
imp 2029 3211
* 535 5
= 355 3213
imp 3214 89
all 3215
imp 3216 89
imp 108 3217
imp 313 3218
imp 1704 3219
all 3220
= 1121 112
imp 3222 89
all 3223
imp 3224 89
* 535 17
s 3226
+ 3227 1
= 3228 148
imp 3229 89
all 3230
imp 3231 89
imp 108 3232
imp 313 3233
imp 3225 3234
all 3235
all 3236
spec 365 5 2311
spec 3237 17 3238
spec 3221 348 3239
spec 3212 348 3240
mp 890 3241 2311
spec 241 127 2311
mp 3201 3242 3243
spec 92 348 2311
mp 3197 3244 3245
mp 3155 3193 3246
= 1 3137
= 2434 713
imp 3249 89
all 3250
imp 3251 89
imp 3252 281
= 2315 873
imp 2605 2343
imp 3255 89
imp 3256 89
imp 3254 3257
imp 3258 89
imp 3259 89
all 3260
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
imp 2442 3271
imp 3272 89
imp 3253 3273
imp 3274 89
imp 2488 280
= 2366 873
imp 2605 2394
imp 3278 89
imp 3279 89
imp 3277 3280
imp 3281 89
imp 3282 89
all 3283
imp 3284 89
imp 3285 89
all 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3101 3294
imp 3295 89
imp 3276 3296
imp 3297 89
imp 1102 2443
imp 1150 2458
imp 3300 89
imp 3301 89
imp 1112 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 1109 3316
imp 3317 89
imp 3299 3318
imp 3319 89
= 1098 923
imp 3321 89
all 3322
imp 3323 89
imp 3324 280
= 2489 1111
imp 2526 2089
imp 3327 89
imp 3328 89
imp 1150 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
all 3335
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
imp 2573 3346
imp 3347 89
imp 3325 3348
imp 3349 89
imp 1109 3098
imp 2579 191
imp 3352 89
imp 3351 3353
imp 3354 89
= 3137 446
imp 3355 3356
imp 3350 3357
imp 3320 3358
imp 2821 1103
= 2575 840
imp 3361 89
all 3362
imp 3363 89
= 2580 1254
imp 2629 1227
imp 3366 89
imp 3367 89
imp 2934 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3364 3385
imp 3386 89
imp 3360 3387
imp 3388 89
= 2737 1097
imp 3390 89
all 3391
imp 3392 89
imp 3393 281
= 2659 1254
imp 2696 1448
imp 3396 89
imp 3397 89
imp 2934 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3403 89
all 3404
imp 3405 89
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 2745 3415
imp 3416 89
imp 3394 3417
imp 3418 89
imp 3364 1106
imp 2751 191
imp 3421 89
imp 3420 3422
imp 3423 89
* 5 923
* 127 1
= 3425 3426
imp 3424 3427
imp 3419 3428
imp 3389 3429
all 3430
+ 1262 1
= 3432 840
imp 3433 89
all 3434
imp 3435 89
imp 3436 280
= 2747 873
imp 3438 89
all 3439
imp 3440 89
= 2752 1159
v n17
= 169 3443
imp 3444 89
all 3445
imp 3446 89
imp 3447 422
all 3448
all 3449
* 2661 5
s 3451
= 1121 3452
imp 3453 89
all 3454
imp 3455 89
* 1 3452
+ 3457 535
= 17 3458
imp 3459 89
all 3460
imp 3461 89
imp 3462 89
imp 3456 3463
imp 3464 89
imp 3465 89
imp 3450 3466
imp 3467 89
imp 3468 89
imp 383 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 2788 2089
imp 3478 89
imp 3479 89
imp 3477 3480
imp 3481 89
imp 3482 89
imp 3442 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3441 3497
imp 3498 89
imp 3437 3499
imp 3500 89
= 3432 1297
imp 3502 89
all 3503
imp 3504 89
imp 3505 281
= 2737 873
imp 3507 89
all 3508
imp 3509 89
= 2822 1159
imp 2859 1448
imp 3512 89
imp 3513 89
imp 3477 3514
imp 3515 89
imp 3516 89
imp 3511 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3522 89
all 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3510 3531
imp 3532 89
imp 3506 3533
imp 3534 89
imp 3441 3361
+ 873 1
= 3537 840
imp 3538 89
all 3539
imp 3540 89
imp 3541 191
imp 3542 89
imp 3536 3543
imp 3544 89
* 5 1097
= 3546 70
imp 3545 3547
imp 3535 3548
imp 3501 3549
all 3550
all 3551
+ 1391 1
= 3553 127
imp 3554 89
all 3555
imp 3556 89
imp 3557 280
= 128 1111
imp 3559 89
all 3560
imp 3561 89
= 1612 1122
v n18
= 169 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 422
all 3569
all 3570
* 2824 5
s 3572
= 1121 3573
imp 3574 89
all 3575
imp 3576 89
* 1 3573
+ 3578 535
= 17 3579
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
imp 3577 3584
imp 3585 89
imp 3586 89
imp 3571 3587
imp 3588 89
imp 3589 89
imp 383 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 2092
imp 3599 89
imp 3600 89
imp 3563 3601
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
imp 3612 89
all 3613
imp 3614 89
imp 3562 3615
imp 3616 89
imp 3558 3617
imp 3618 89
= 3553 348
imp 3620 89
all 3621
imp 3622 89
imp 3623 281
= 349 1111
imp 3625 89
all 3626
imp 3627 89
= 1705 1122
imp 3598 2117
imp 3630 89
imp 3631 89
imp 3629 3632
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
imp 3643 89
all 3644
imp 3645 89
imp 3628 3646
imp 3647 89
imp 3624 3648
imp 3649 89
= 113 873
imp 3562 3651
+ 1111 1
= 3653 127
imp 3654 89
all 3655
imp 3656 89
imp 3657 191
imp 3658 89
imp 3652 3659
imp 3660 89
imp 3661 2150
imp 3650 3662
imp 3619 3663
all 3664
all 3665
all 3666
spec 2157 535 2311
spec 3667 127 3668
spec 3552 17 3669
spec 3431 5 3670
spec 3359 1 3671
mp 3298 3672 2311
mp 3275 3673 2311
mp 3106 3674 2311
refl 3144
law 3676
subst 3248 3144 70 3675 3677
= 113 112
imp 3679 89
all 3680
imp 3681 89
= 128 127
imp 3683 89
all 3684
imp 3685 89
= 3164 2211
imp 3687 89
all 3688
imp 3689 89
imp 3014 3690
imp 3686 3691
= 2140 535
imp 3693 89
all 3694
imp 3695 89
+ 3226 1
= 3697 3213
imp 3698 89
all 3699
imp 3700 89
imp 108 3701
imp 3696 3702
all 3703
= 1105 112
imp 3705 89
all 3706
imp 3707 89
* 667 17
+ 3709 1
= 3710 148
imp 3711 89
all 3712
imp 3713 89
imp 108 3714
imp 3708 3715
all 3716
all 3717
spec 157 17 2311
spec 3718 17 3719
spec 3704 348 3720
spec 3692 1 3721
spec 92 17 2311
mp 3682 3722 3723
+ 713 535
+ 3725 1
+ 5 535
= 3726 3727
imp 3728 89
all 3729
imp 3730 89
+ 923 5
+ 3732 1
= 3733 18
imp 3734 89
all 3735
imp 3736 89
imp 3737 2438
+ 1097 5
+ 3739 1
= 3740 18
imp 3741 89
all 3742
imp 3743 89
= 1098 17
imp 3745 89
all 3746
imp 3747 89
imp 3744 3748
all 3749
spec 166 348 2311
spec 3750 1 3751
spec 3738 127 3752
+ 923 667
+ 3754 1
= 3755 5
imp 3756 89
all 3757
imp 3758 89
+ 1 127
= 667 1
spec 3057 1 3058
= 1 634
mp 3102 2311 2311
intro 3764
intro 3765
mp 3105 2311 3766
intro 3767
dne 3768
= 3726 667
imp 3770 89
all 3771
imp 3772 89
= 2140 3725
imp 3774 89
all 3775
imp 3776 89
= 1105 3754
imp 3778 89
all 3779
imp 3780 89
= 1105 5
imp 3782 89
all 3783
imp 3784 89
imp 3759 3785
imp 3781 3786
= 2575 5
imp 3788 89
all 3789
imp 3790 89
imp 108 3791
imp 3118 3792
all 3793
+ 348 127
spec 125 127 2311
spec 3794 3795 3796
spec 3787 535 3797
+ 127 348
= 3799 3795
spec 3775 348 2311
+ 535 713
= 3802 1
+ 127 127
+ 51 3804
= 1 3725
= 3725 1
+ 3053 127
+ 51 535
+ 3809 1
+ 51 2140
= 3810 3811
+ 51 5
+ 3813 1
+ 51 8
= 3814 3815
all 3816
spec 23 51 2311
spec 3817 127 3818
spec 3812 127 3819
= 3725 3056
refl 3795
law 3822
subst 3821 348 3053 3077 3823
subst 3807 3808 3805 3820 3824
subst 3806 3795 3805 3825 3823
+ 127 3053
+ 535 231
= 3828 3811
+ 667 8
+ 5 1105
= 3830 3831
all 3832
spec 34 127 2311
spec 3833 51 3834
spec 3829 127 3835
= 3802 2140
refl 3799
law 3838
subst 3837 348 3053 3077 3839
subst 3803 3827 3805 3836 3840
subst 3803 3805 3795 3826 3841
mp 3800 3801 3842
intro 3843
mp 3777 3798 3844
* 367 127
+ 3846 1
= 3847 667
imp 3848 89
all 3849
imp 3850 89
= 3726 3846
imp 3852 89
all 3853
imp 3854 89
* 367 535
= 3755 3856
imp 3857 89
all 3858
imp 3859 89
+ 3856 1
= 3861 5
imp 3862 89
all 3863
imp 3864 89
imp 3865 3759
imp 3860 3866
+ 1097 674
+ 3868 1
= 3869 17
imp 3870 89
all 3871
imp 3872 89
= 3869 5
imp 3874 89
all 3875
imp 3876 89
imp 108 3877
imp 3873 3878
all 3879
spec 125 3795 2311
spec 3880 2259 3881
spec 3867 535 3882
= 3726 3725
imp 3884 89
all 3885
imp 3886 89
= 3755 3754
imp 3888 89
all 3889
imp 3890 89
imp 3759 3759
imp 3891 3892
spec 3880 3795 3881
spec 3893 2259 3894
= 3795 3795
imp 3807 3759
spec 110 3795 2311
spec 3897 3795 3898
mp 3896 3899 3823
mp 3887 3895 3900
+ 3804 1
= 3902 3846
imp 3903 89
all 3904
imp 3905 89
= 3726 3804
imp 3907 89
all 3908
imp 3909 89
+ 535 535
= 3755 3911
imp 3912 89
all 3913
imp 3914 89
+ 3911 1
= 3916 5
imp 3917 89
all 3918
imp 3919 89
imp 3920 3759
imp 3915 3921
+ 112 112
spec 3880 3923 3881
spec 3922 2259 3924
= 3755 634
imp 3926 89
all 3927
imp 3928 89
imp 3785 3929
imp 2488 3930
+ 1097 17
+ 3932 1
+ 667 5
= 3933 3934
imp 3935 89
all 3936
imp 3937 89
imp 108 3938
imp 1102 3939
all 3940
+ 1297 17
+ 3942 1
= 3943 135
imp 3944 89
all 3945
imp 3946 89
imp 108 3947
imp 2741 3948
all 3949
all 3950
spec 144 348 2311
spec 3951 112 3952
spec 3941 127 3953
spec 3931 112 3954
mp 1606 3955 2311
= 2140 713
imp 3957 89
all 3958
imp 3959 89
= 1105 923
imp 3961 89
all 3962
imp 3963 89
imp 3014 3785
imp 3964 3965
spec 3794 348 3796
spec 3966 112 3967
spec 102 127 2311
mp 3960 3968 3969
mp 1606 3970 2311
mp 2144 3956 3971
mp 3910 3925 3972
= 3923 2259
= 3804 1
imp 3975 3920
spec 110 3923 2311
spec 3976 2259 3977
= 1 3846
= 3846 1
+ 51 51
* 3981 112
* 3981 127
= 3983 1
* 51 112
+ 3985 3985
* 51 127
+ 3987 3987
= 3988 1
+ 112 3985
+ 127 3987
= 3991 128
spec 56 112 2311
refl 3990
law 3994
subst 3992 3985 112 3993 3995
+ 1 3987
= 3988 3997
refl 3986
law 3999
subst 3998 3985 112 3993 4000
subst 3989 3990 3923 3996 4001
* 3981 1
+ 55 55
= 4003 4004
* 3813 1
+ 55 59
= 4006 4007
all 4008
spec 80 51 2311
spec 4009 51 4010
spec 4005 112 4011
subst 3984 3986 3923 4002 4012
* 1 127
= 3846 4014
= 1 3981
= 3981 1
+ 51 0
s 4018
= 4019 193
add0 51
law 4021
refl 4019
law 4023
subst 4020 4018 51 4022 4024
addS 51 0
law 4026
subst 4017 4019 367 4025 4027
refl 3981
law 4029
subst 4016 3981 367 4028 4030
refl 2259
law 4032
subst 4015 367 3981 4031 4033
subst 3980 3982 3923 4013 4034
subst 3979 2259 3923 4035 4033
mp 3974 3978 4036
mp 3906 3973 4037
mp 3855 3901 4038
mp 3855 3883 4039
imp 2249 2443
imp 2258 3849
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 2254 4046
imp 4047 89
imp 4041 4048
imp 4049 89
= 2283 674
imp 4051 89
imp 2258 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 2254 4057
imp 4058 89
imp 2281 4059
imp 4060 89
all 4052
imp 4062 89
imp 4061 4063
= 266 840
imp 4065 89
imp 265 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 313 4071
imp 4072 89
imp 309 4073
imp 4074 89
all 4066
imp 4076 89
imp 4075 4077
all 4078
spec 2247 535 2311
spec 4079 367 4080
spec 4064 112 4081
mp 4050 4082 2311
mp 3851 4040 4083
mp 3773 3845 4084
mp 3101 3769 4085
refl 128
law 4087
subst 3763 128 535 4086 4088
subst 3761 128 3760 3762 4089
subst 3759 535 3760 4090 4084
mp 3731 3753 4091
mp 2419 3724 4092
subst 3168 70 3144 3678 4093
mp 3151 3247 4094
mp 3143 3145 4095
intro 4096
mp 3128 3136 4097
mp 117 2311 4098
intro 4099
gen 4100
mp 3108 3127 4101
intro 4102
dne 4103
intro 4104
intro 4105
intro 4106
intro 4107
gen 4108
gen 4109
gen 4110
gen 4111
gen 4112
mp 2280 3097 4113
intro 4114
imp 2172 89
all 4116
= 1 127
imp 281 4118
= 2180 535
imp 4120 89
all 4121
imp 4122 89
imp 4123 89
imp 340 4124
imp 4125 89
imp 313 4126
imp 4127 89
imp 4119 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
spec 2195 17 2311
spec 4133 5 4134
all 294
imp 4136 89
spec 294 1 2311
imp 2443 280
+ 2201 1
= 4140 535
imp 4141 89
imp 2210 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 530 4147
imp 4148 89
imp 4139 4149
imp 4150 89
imp 2443 4118
+ 3426 5
= 4153 535
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
imp 290 4158
imp 4159 89
imp 530 4160
imp 4161 89
imp 4152 4162
imp 4163 89
imp 4164 293
imp 4151 4165
imp 1103 281
= 231 535
imp 4168 89
all 4169
imp 4170 89
= 7 667
imp 4172 89
all 4173
imp 4174 89
= 3697 667
imp 4176 89
imp 4175 4177
imp 4178 89
imp 4179 89
all 4180
imp 4181 89
imp 4171 4182
imp 4183 89
imp 4167 4184
imp 4185 89
= 1 535
imp 1103 4187
* 535 1
+ 4189 5
= 4190 667
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
imp 2210 4195
imp 4196 89
imp 4171 4197
imp 4198 89
imp 4188 4199
imp 4200 89
imp 4201 2213
imp 4186 4202
all 4203
= 292 674
imp 4205 89
imp 290 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 286 4211
imp 4212 89
imp 282 4213
imp 4214 89
= 1 667
imp 280 4216
= 2161 674
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 265 4222
imp 4223 89
imp 286 4224
imp 4225 89
imp 4217 4226
imp 4227 89
= 266 667
imp 4228 4229
imp 4215 4230
all 4231
all 4232
spec 2241 112 2311
spec 4233 17 4234
spec 4204 5 4235
spec 4166 1 4236
mp 303 4237 2311
mp 2172 4238 2311
mp 267 4138 4239
intro 4240
mp 4137 2311 4241
intro 4242
gen 4243
mp 4117 4135 4244
intro 4245
dne 4246
intro 4247
gen 4248
gen 4249
gen 4250
mp 2248 4115 4251
intro 4252
imp 280 89
imp 4164 296
imp 4151 4255
imp 530 4256
imp 4201 2216
imp 4186 4258
imp 4171 4259
all 4260
imp 4229 89
imp 265 4262
imp 4263 89
imp 4228 4264
imp 4215 4265
imp 286 4266
all 4267
all 4268
spec 2235 112 2311
spec 4269 17 4270
spec 4261 5 4271
spec 4257 1 4272
= 0 17
imp 4274 89
= 2 112
imp 4276 89
all 4277
imp 4278 89
= 0 1
imp 4280 89
imp 4281 235
imp 97 4282
spec 210 0 2311
spec 4283 17 4284
spec 97 17 2311
mp 4279 4285 4286
refl 0
law 4288
subst 191 0 17 2311 4289
mp 280 2311 4290
intro 4291
mp 4275 4287 4292
mp 286 4273 4293
mp 303 4294 2311
mp 2172 4295 2311
mp 267 2311 2311
intro 4297
intro 4298
mp 269 4296 4299
intro 4300
dne 4301
mp 267 2311 4302
intro 4303
= 604 1
mp 2160 2311 2311
intro 4306
intro 4307
mp 2171 2311 4308
intro 4309
dne 4310
mp 280 4311 2311
spec 3 1 2311
= 604 13
= 291 1
* 0 5
spec 49 5 2311
* 1 17
= 291 4318
refl 69
law 4320
subst 4319 17 0 2311 4321
subst 4315 4316 0 4317 4322
refl 266
law 4324
subst 4314 69 0 4323 4325
subst 4305 2 1 4313 4326
subst 4305 1 112 4312 4327
mp 267 2311 4328
intro 4329
mp 4254 4304 4330
intro 4331
dne 4332
intro 4333
intro 4334
gen 4335
gen 4336
gen 4337
gen 4338
mp 2242 4253 4339
intro 4340
mp 300 2311 2311
intro 4342
intro 4343
mp 302 2311 4344
intro 4345
dne 4346
mp 286 4347 2311
= 169 127
imp 4349 89
all 4350
imp 4351 89
= 604 127
imp 4353 89
imp 4352 4354
imp 4355 89
+ 3426 17
= 4357 535
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 4352 4362
imp 4363 89
imp 2200 4359
imp 4365 89
* 535 127
+ 4367 1
= 4368 667
imp 4369 89
imp 4175 4370
imp 4371 89
= 112 1
= 5 17
imp 4374 89
imp 4373 4375
+ 2201 5
= 4377 535
imp 4378 89
imp 666 4379
imp 4380 89
= 815 667
imp 4382 89
all 4383
imp 4384 89
+ 4367 17
= 4386 667
imp 4387 89
imp 4385 4388
imp 4389 89
+ 3213 1
= 4391 667
imp 4392 89
imp 4175 4393
imp 4394 89
= 127 5
imp 4396 2219
imp 4397 89
imp 4395 4398
imp 4390 4399
= 349 674
imp 4401 89
all 4402
imp 4403 89
* 667 535
+ 4405 112
= 4406 674
imp 4407 89
imp 4404 4408
imp 4409 89
= 7 674
imp 4411 89
all 4412
imp 4413 89
* 667 5
+ 4415 1
= 4416 674
imp 4417 89
imp 4414 4418
imp 4419 89
= 535 5
imp 4373 89
imp 4421 4422
imp 4423 89
imp 4420 4424
imp 4410 4425
all 4426
= 815 840
imp 4428 89
all 4429
imp 4430 89
* 674 667
+ 4432 17
= 4433 840
imp 4434 89
imp 4431 4435
imp 4436 89
= 7 840
imp 4438 89
all 4439
imp 4440 89
* 674 5
+ 4442 1
= 4443 840
imp 4444 89
imp 4441 4445
imp 4446 89
= 667 5
imp 4448 2219
imp 4449 89
imp 4447 4450
imp 4437 4451
all 4452
all 4453
= 815 873
imp 4455 89
all 4456
imp 4457 89
* 840 112
+ 4459 17
= 4460 873
imp 4461 89
imp 4458 4462
imp 4463 89
= 7 873
imp 4465 89
all 4466
imp 4467 89
* 840 5
+ 4469 1
= 4470 873
imp 4471 89
imp 4468 4472
imp 4473 89
imp 4474 2221
imp 4464 4475
all 4476
all 4477
all 4478
= 2202 1111
imp 4480 89
imp 2200 4481
imp 4482 89
= 2212 1111
imp 4484 89
imp 2210 4485
imp 4486 89
imp 4487 2221
imp 4483 4488
all 4489
all 4490
all 4491
all 4492
spec 2228 535 2311
spec 4493 127 4494
spec 4479 112 4495
spec 4454 5 4496
spec 4427 1 4497
spec 4400 17 4498
mp 4381 4499 2311
mp 4366 4500 2311
mp 4374 2311 2311
intro 4502
intro 4503
mp 4376 4501 4504
intro 4505
dne 4506
subst 4372 5 17 4507 2311
intro 4508
mp 2200 2311 2311
mp 4358 4510 2311
intro 4511
mp 4366 4509 4512
mp 2206 2311 4513
intro 4514
gen 4515
mp 4360 2311 4516
intro 4517
dne 4518
intro 4519
mp 4361 2311 2311
intro 4521
intro 4522
mp 4363 2311 4523
intro 4524
dne 4525
mp 4361 4520 4526
intro 4527
mp 4352 2311 2311
intro 4529
intro 4530
mp 4363 2311 4531
intro 4532
dne 4533
mp 4352 4528 4534
intro 4535
= 5 127
imp 2443 4537
imp 530 4364
imp 4539 89
imp 4538 4540
mp 4539 2311 2311
intro 4542
intro 4543
mp 4541 2311 4544
intro 4545
dne 4546
mp 530 4547 2311
mp 4364 4536 4548
intro 4549
mp 293 2311 2311
intro 4551
intro 4552
mp 295 2311 4553
intro 4554
dne 4555
mp 293 4550 4556
intro 4557
mp 290 2311 2311
intro 4559
intro 4560
mp 295 2311 4561
intro 4562
dne 4563
mp 290 4558 4564
intro 4565
mp 296 4566 2311
mp 4356 2311 4567
intro 4568
gen 4569
mp 298 4348 4570
intro 4571
dne 4572
intro 4573
intro 4574
intro 4575
gen 4576
gen 4577
gen 4578
gen 4579
mp 2236 4341 4580
intro 4581
= 535 193
imp 4583 89
all 4584
spec 236 127 2311
= 231 243
imp 4587 89
all 4588
imp 4589 89
= 231 348
imp 4591 89
all 4592
imp 4593 89
= 349 5
imp 4595 89
all 4596
imp 4597 89
imp 4598 235
imp 4594 4599
imp 108 235
imp 313 4601
all 4602
spec 125 51 2311
spec 4603 168 4604
spec 4600 127 4605
imp 97 241
spec 175 0 2311
spec 4607 17 4608
mp 4279 4609 4286
mp 4590 4606 4610
intro 4510
intro 4612
mp 2205 2311 4613
intro 4614
dne 4615
mp 2200 4611 4616
mp 4171 4586 4617
= 127 17
imp 2217 89
imp 4619 4620
imp 4621 89
= 349 6
imp 4623 89
all 4624
imp 4625 89
* 193 127
+ 4627 112
= 4628 667
imp 4629 89
imp 4626 4630
imp 4631 89
* 193 17
+ 4633 5
= 4634 667
imp 4635 89
imp 173 4636
imp 4637 89
= 113 535
imp 4639 89
all 4640
imp 4641 89
= 2140 112
imp 4643 89
all 4644
imp 4645 89
imp 3113 89
all 4647
imp 4648 89
= 535 1
imp 4649 4650
imp 3785 4651
spec 214 127 2311
spec 4652 17 4653
= 815 168
imp 4655 89
all 4656
imp 4657 89
* 6 112
+ 4659 17
= 4660 674
+ 58 127
= 4662 674
imp 4663 534
imp 4661 4664
imp 4658 4665
+ 403 112
= 4667 840
+ 1054 535
= 4669 840
imp 4670 204
imp 4668 4671
imp 2024 4672
all 4673
+ 1580 127
= 4675 873
= 737 873
imp 4677 204
imp 4676 4678
imp 1699 4679
all 4680
all 4681
= 719 1111
= 722 1111
imp 4684 204
imp 4683 4685
imp 717 4686
all 4687
all 4688
all 4689
= 719 1254
= 722 1254
imp 4692 204
imp 4691 4693
imp 717 4694
all 4695
all 4696
all 4697
all 4698
spec 731 667 2311
spec 4699 1 4700
spec 4690 5 4701
spec 4682 112 4702
spec 4674 17 4703
spec 4666 127 4704
mp 173 4705 2311
mp 4635 4706 2311
mp 4629 4707 2311
mp 4646 4654 4708
= 1121 168
imp 4710 89
all 4711
imp 4712 89
* 6 535
+ 4714 127
= 4715 674
+ 58 17
= 4717 674
imp 4718 4649
imp 4716 4719
imp 4713 4720
= 2434 243
imp 4722 89
all 4723
imp 4724 89
+ 403 535
= 4726 840
+ 1054 112
= 4728 840
imp 4729 204
imp 4727 4730
imp 4725 4731
all 4732
= 1098 348
imp 4734 89
all 4735
imp 4736 89
+ 1580 667
= 4738 873
imp 4739 4678
imp 4737 4740
all 4741
all 4742
spec 4690 112 4701
spec 4743 5 4744
spec 4733 127 4745
spec 4721 17 4746
mp 4626 4747 2311
mp 4629 4748 2311
mp 4635 4749 2311
mp 4642 4709 4750
mp 4619 2311 4751
+ 4627 5
= 4628 4753
= 3760 42
imp 4755 4619
= 3056 13
imp 4757 4421
all 4758
spec 46 112 2311
spec 4759 5 4760
spec 4756 4627 4761
= 4715 1
= 674 1
= 4660 4717
refl 127
law 4766
subst 4187 127 17 4751 4767
refl 4634
law 4769
subst 4765 17 127 4768 4770
= 1 4660
subst 4772 4634 667 2311 4770
subst 4764 4634 4753 4771 4773
subst 4763 667 4753 4774 2311
mp 4754 4762 4775
mp 2217 4752 4776
intro 4777
intro 4778
mp 4635 2311 2311
intro 4780
intro 4781
mp 4637 2311 4782
intro 4783
dne 4784
mp 4635 4779 4785
intro 4786
mp 173 2311 2311
intro 4788
intro 4789
mp 4637 2311 4790
intro 4791
dne 4792
mp 173 4787 4793
intro 4794
* 1 112
+ 4796 17
= 4797 674
imp 4798 89
imp 3132 4799
imp 4800 89
subst 4801 535 193 2311 2311
mp 4638 4795 4802
intro 4803
mp 4629 2311 2311
intro 4805
intro 4806
mp 4631 2311 4807
intro 4808
dne 4809
mp 4629 4804 4810
intro 4811
mp 4626 2311 2311
intro 4813
intro 4814
mp 4631 2311 4815
intro 4816
dne 4817
mp 4626 4812 4818
intro 4819
* 1 535
+ 4821 127
= 4822 674
imp 4823 89
imp 2419 4824
imp 4825 89
subst 4826 535 193 2311 2311
mp 4632 4820 4827
mp 4622 2311 4828
intro 4829
gen 4830
mp 4585 4618 4831
intro 4832
dne 4833
intro 4834
intro 4835
gen 4836
gen 4837
gen 4838
gen 4839
gen 4840
gen 4841
mp 2229 4582 4842
intro 4843
= 266 127
imp 4845 89
imp 265 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 235 4854
spec 278 5 2311
spec 4855 1 4856
spec 4283 1 4284
spec 97 1 2311
mp 97 4858 4859
subst 191 0 1 2311 4289
mp 191 2311 4861
intro 4862
mp 4281 4860 4863
mp 235 4857 4864
imp 4117 89
imp 4164 89
all 4867
imp 4868 89
spec 4867 1 2311
imp 296 4164
imp 2216 4201
all 4872
imp 4264 4228
all 4874
all 4875
spec 2176 112 2311
spec 4876 17 4877
spec 4873 5 4878
spec 4871 1 4879
mp 270 4880 2311
mp 2172 4870 4881
intro 4882
mp 4869 2311 4883
intro 4884
gen 4885
mp 272 2311 4886
intro 4887
dne 4888
mp 4866 2311 4889
intro 4890
gen 4891
mp 275 4865 4892
intro 4893
dne 4894
mp 2194 2311 4895
intro 4896
= 5 5
imp 191 4898
+ 59 17
= 4900 17
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
imp 186 4905
imp 4906 89
imp 235 4907
imp 4908 89
imp 4899 4909
imp 4910 89
spec 2192 5 2311
refl 5
law 4913
intro 4914
mp 4899 2311 4915
imp 235 4281
spec 189 0 2311
spec 4917 1 4918
mp 235 4919 2311
= 1 5
refl 1
law 4922
subst 4921 1 0 2311 4923
mp 4280 4920 4924
intro 4925
dne 4926
intro 4927
mp 4908 4916 4928
intro 4929
mp 4911 4912 4930
intro 4931
mp 2194 2311 4932
intro 4933
mp 192 4897 4934
intro 4935
dne 4936
gen 4937
gen 4938
mp 2196 4844 4939
intro 4940
spec 4917 17 4918
= 231 168
imp 4943 89
all 4944
imp 4945 89
imp 186 235
imp 4946 4947
spec 4603 193 4604
spec 4948 17 4949
spec 4607 1 4608
mp 97 4951 4859
mp 241 4950 4952
mp 265 2311 2311
intro 4954
intro 4955
mp 269 2311 4956
intro 4957
dne 4958
mp 265 4953 4959
mp 286 4942 4960
refl 17
law 4962
subst 2159 17 0 2311 4963
mp 4274 4961 4964
intro 4965
dne 4966
intro 4967
mp 2160 2311 4968
mp 265 2311 4959
spec 2163 5 2311
mp 269 2311 4299
intro 4972
dne 4973
mp 267 4971 4974
intro 4975
mp 2165 4970 4976
intro 4977
intro 4978
mp 2169 4969 4979
intro 4980
intro 4981
gen 4982
gen 4983
gen 4984
gen 4985
mp 2177 4941 4986
intro 4987
imp 1606 89
* 17 243
+ 2149 4990
+ 70 4990
= 4991 4992
+ 3189 1
+ 148 1
= 4994 4995
= 3189 148
imp 4996 4997
= 3147 8
= 3146 5
imp 4999 5000
all 5001
spec 40 2149 2311
spec 5002 70 5003
spec 4998 4990 5004
* 112 348
+ 3189 5006
= 5007 1
* 18 243
+ 112 17
* 5010 348
= 5011 1
* 348 17
* 193 112
+ 148 5006
= 5014 5015
+ 127 5
= 1 5017
mp 2139 2311 2311
intro 5019
intro 5020
mp 2147 2311 5021
intro 5022
dne 5023
imp 3014 89
imp 5025 4649
spec 346 127 2311
spec 5026 112 5027
mp 4989 5028 2311
mp 1611 5024 5029
refl 113
law 5031
subst 5018 113 127 5030 5032
subst 4187 127 113 5033 4767
s 5017
* 5035 112
= 5036 1
* 17 112
+ 17 5038
+ 4318 5039
= 1 5015
= 5015 1
+ 4318 4990
* 5 112
+ 5044 5006
+ 5044 1
= 5045 5046
= 5006 1
+ 51 112
* 17 5049
* 112 3053
= 5051 1
* 17 51
+ 5053 5038
* 112 51
* 112 127
+ 5055 5056
+ 1 5056
= 5057 5058
spec 53 17 2311
refl 5054
law 5061
subst 5059 5053 17 5060 5062
* 112 231
+ 5055 446
= 5064 5065
* 127 8
+ 2211 3426
= 5067 5068
all 5069
spec 74 17 2311
spec 5070 51 5071
spec 5066 112 5072
subst 5052 5054 5039 5063 5073
= 5006 446
= 348 1
+ 112 51
= 128 3760
spec 15 112 2311
spec 5078 51 5079
= 1 3050
= 3050 1
+ 112 0
s 5083
= 3062 193
add0 112
law 5086
refl 5084
law 5088
subst 5085 5083 112 5087 5089
addS 112 0
law 5091
subst 5082 5084 243 5090 5092
refl 5077
law 5094
subst 5081 5077 243 5093 5095
subst 5076 5077 5049 5080 5096
refl 4990
law 5098
subst 5075 243 5049 5097 5099
subst 5048 5050 5039 5074 5100
refl 5043
law 5102
subst 5047 4990 5039 5101 5103
+ 1 5006
= 5015 5105
= 446 4796
spec 66 17 2311
spec 5107 1 5108
refl 4992
law 5110
subst 5106 70 4318 5109 5111
subst 5042 5043 5040 5104 5112
subst 5041 4992 5040 5113 5111
+ 1 112
+ 51 5115
* 5116 17
+ 5 127
+ 51 5118
* 5119 112
= 5120 1
+ 4318 5038
+ 17 5122
+ 112 5046
+ 5044 113
= 5124 5125
+ 127 8
+ 5 128
= 5127 5128
all 5129
spec 34 17 2311
spec 5130 4318 5131
spec 5126 5038 5132
* 51 17
* 5115 17
+ 5134 5135
* 5118 112
+ 3985 5137
= 5138 1
+ 17 5135
+ 112 5137
= 5141 113
= 5137 1
+ 4318 291
+ 5044 2201
= 5145 5046
= 3426 4014
spec 66 112 2311
spec 5147 17 5148
refl 5144
law 5150
subst 5146 291 5038 5149 5151
* 5118 1
+ 59 3426
= 5153 5154
spec 80 1 2311
spec 79 112 5156
spec 5155 17 5157
subst 5143 5144 5122 5152 5158
refl 5140
law 5160
subst 5142 5135 5122 5159 5161
+ 1 5137
= 5138 5163
spec 56 17 2311
refl 5136
law 5166
subst 5164 5134 17 5165 5167
subst 5139 5140 5123 5162 5168
* 5119 1
+ 55 5153
= 5170 5171
spec 4009 5115 4010
spec 5172 17 5173
subst 5121 5136 5123 5169 5174
subst 5121 5123 5040 5133 5175
= 5036 4796
s 113
= 5035 1
+ 5115 51
+ 5118 51
= 5181 1
+ 1 5049
+ 5 231
= 5184 3815
spec 34 1 2311
spec 33 51 5186
spec 5185 112 5187
+ 1 5077
+ 5 3050
= 5190 8
refl 5189
law 5192
subst 5191 5077 5049 5080 5193
+ 5118 1
= 5195 5128
spec 23 1 2311
spec 22 112 5197
spec 5196 51 5198
subst 5182 5189 5183 5194 5199
subst 5182 5183 5116 5188 5200
s 5115
= 1 5181
+ 5115 0
s 5204
+ 5118 0
s 5206
= 5207 193
add0 5115
law 5209
refl 5205
law 5211
subst 5208 5204 5115 5210 5212
addS 5115 0
law 5214
subst 5182 5205 5202 5213 5215
refl 5180
law 5217
subst 5203 5180 5202 5216 5218
= 5035 193
spec 5078 1 5079
refl 5178
law 5222
subst 5220 113 5115 5221 5223
subst 5179 5202 5180 5219 5224
subst 5179 5180 5116 5201 5225
* 5178 17
refl 5227
law 5228
subst 5177 5178 5116 5226 5229
subst 5037 5117 5040 5176 5230
subst 5037 5040 4992 5114 5231
subst 5016 113 127 5034 5232
* 713 112
= 1 5234
= 18 0
imp 1760 5236
+ 667 535
* 59 5238
= 5239 17
imp 5240 89
imp 1221 5241
imp 5242 89
imp 5243 89
imp 1730 5244
imp 5245 89
imp 5246 89
imp 1797 5247
imp 5248 89
imp 5249 89
imp 1762 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 717 5264
imp 5265 89
imp 5237 5266
imp 5267 89
imp 2488 2443
imp 2391 2455
imp 5270 89
imp 5271 89
imp 2605 5272
imp 5273 89
imp 5274 89
imp 3277 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 5283 89
all 5284
imp 5285 89
imp 5286 89
all 5287
imp 5288 89
imp 3101 5289
imp 5290 89
imp 5269 5291
imp 5292 89
s 923
+ 5294 1
= 5295 713
imp 5296 89
all 5297
imp 5298 89
imp 5299 191
= 2315 1262
= 1121 2501
imp 5302 89
all 5303
imp 5304 89
+ 2506 535
= 17 5306
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
imp 5305 5311
imp 5312 89
imp 5313 89
imp 2498 5314
imp 5315 89
imp 5316 89
imp 383 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 2340 1347
imp 5326 89
imp 5327 89
imp 5325 5328
imp 5329 89
imp 5330 89
imp 5301 5331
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
imp 5342 89
all 5343
imp 5344 89
imp 2483 5345
imp 5346 89
imp 5300 5347
imp 5348 89
* 1 348
= 5234 5350
imp 5349 5351
imp 5293 5352
imp 1102 281
imp 1187 1448
imp 5355 89
imp 5356 89
imp 1150 5357
imp 5358 89
imp 5359 89
imp 1112 5360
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
imp 5371 89
all 5372
imp 5373 89
imp 1109 5374
imp 5375 89
imp 5354 5376
imp 5377 89
s 1097
+ 5379 1
= 5380 923
imp 5381 89
all 5382
imp 5383 89
imp 5384 191
= 2489 1391
= 1121 2671
imp 5387 89
all 5388
imp 5389 89
+ 2676 535
= 17 5391
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
imp 5390 5396
imp 5397 89
imp 5398 89
imp 2668 5399
imp 5400 89
imp 5401 89
imp 383 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 2529
imp 5411 89
imp 5412 89
imp 5386 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 2657 5427
imp 5428 89
imp 5385 5429
imp 5430 89
* 1 713
= 1195 5432
imp 5431 5433
imp 5378 5434
all 5435
imp 2741 281
= 113 840
imp 5438 89
all 5439
imp 5440 89
= 1382 1254
imp 2934 1451
imp 5443 89
imp 5444 89
imp 5442 5445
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
imp 5441 5459
imp 5460 89
imp 5437 5461
imp 5462 89
s 1297
+ 5464 1
= 5465 243
imp 5466 89
all 5467
imp 5468 89
imp 5469 191
= 815 1297
imp 5471 89
all 5472
imp 5473 89
= 1483 1520
= 1121 2834
imp 5476 89
all 5477
imp 5478 89
+ 2839 535
= 17 5480
imp 5481 89
all 5482
imp 5483 89
imp 5484 89
imp 5479 5485
imp 5486 89
imp 5487 89
imp 2831 5488
imp 5489 89
imp 5490 89
imp 383 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 1558
imp 5500 89
imp 5501 89
imp 5475 5502
imp 5503 89
imp 5504 89
all 5505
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
imp 5474 5516
imp 5517 89
imp 5470 5518
imp 5519 89
= 1879 1581
imp 5520 5521
imp 5463 5522
all 5523
all 5524
spec 1587 127 2311
spec 5525 112 5526
spec 5436 17 5527
spec 5353 18 5528
mp 2113 5529 2311
imp 3252 191
imp 2605 5328
imp 5532 89
imp 5533 89
imp 3254 5534
imp 5535 89
imp 5536 89
all 5537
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
imp 2442 5548
imp 5549 89
imp 5531 5550
imp 5551 89
= 113 0
imp 5299 5553
+ 674 127
* 59 5555
= 5556 17
imp 5557 89
imp 1221 5558
imp 5559 89
imp 5560 89
imp 2340 5561
imp 5562 89
imp 5563 89
imp 5325 5564
imp 5565 89
imp 5566 89
imp 5301 5567
imp 5568 89
imp 5569 89
all 5570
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
imp 2483 5581
imp 5582 89
imp 5554 5583
imp 5584 89
imp 5552 5585
imp 5293 5586
imp 3324 191
imp 1150 2529
imp 5589 89
imp 5590 89
imp 3326 5591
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
imp 2573 5605
imp 5606 89
imp 5588 5607
imp 5608 89
imp 5384 216
imp 2526 1804
imp 5611 89
imp 5612 89
imp 5410 5613
imp 5614 89
imp 5615 89
imp 5386 5616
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
imp 2657 5630
imp 5631 89
imp 5610 5632
imp 5633 89
imp 5609 5634
imp 5378 5635
all 5636
= 2737 243
imp 5638 89
all 5639
imp 5640 89
imp 5641 191
= 1483 1254
imp 2934 1558
imp 5644 89
imp 5645 89
imp 5643 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 4431 5660
imp 5661 89
imp 5642 5662
imp 5663 89
imp 5469 216
imp 5499 2055
imp 5666 89
imp 5667 89
imp 5475 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5474 5682
imp 5683 89
imp 5665 5684
imp 5685 89
imp 5664 5686
imp 5463 5687
all 5688
all 5689
spec 2081 127 2311
spec 5690 112 5691
spec 5637 17 5692
spec 5587 5 5693
mp 2113 5694 2311
mp 2138 5695 2311
mp 5268 5530 5696
refl 5013
law 5698
subst 5235 5013 5009 5697 5699
subst 5012 5013 4992 5233 5700
+ 5044 5039
+ 5 5702
= 1 5011
+ 5 17
* 5705 5049
+ 17 112
* 5707 3053
= 5708 1
+ 5 5044
+ 5710 5039
* 17 127
+ 17 5712
+ 5713 1
+ 5712 1
+ 17 5715
= 5714 5716
+ 112 8
= 159 5718
all 5719
spec 23 5 2311
spec 5720 5044 5721
spec 5717 5039 5722
* 5 5049
+ 5724 5050
* 17 3053
+ 5726 5051
= 5727 1
+ 5710 5050
+ 5713 5051
= 5730 5714
refl 5729
law 5732
subst 5731 5050 5039 5074 5733
+ 1 5051
= 5727 5735
= 5726 1
* 5 51
+ 5738 5044
+ 5053 5712
+ 1 5712
= 5740 5741
spec 53 5 2311
refl 5739
law 5744
subst 5742 5738 5 5743 5745
* 17 231
+ 5053 70
= 5747 5748
* 112 8
+ 148 446
= 5750 5751
all 5752
spec 74 5 2311
spec 5753 51 5754
spec 5749 112 5755
subst 5737 5739 5710 5746 5756
refl 5725
law 5758
subst 5736 5724 5710 5757 5759
subst 5728 5729 5711 5734 5760
* 5707 1
+ 70 446
= 5762 5763
* 135 1
+ 446 59
= 5765 5766
all 5767
spec 80 5 2311
spec 5768 17 5769
spec 5764 5049 5770
subst 5709 5725 5711 5761 5771
subst 5709 5711 5703 5723 5772
* 5705 243
* 5707 348
= 5775 5762
refl 5774
law 5777
subst 5776 243 5049 5097 5778
= 5011 5350
= 113 5115
spec 15 17 2311
spec 5781 5 5782
refl 5009
law 5784
subst 5780 18 5705 5783 5785
subst 5012 5774 5706 5779 5786
subst 5012 5706 5703 5773 5787
subst 5704 5009 5703 5788 5785
+ 5710 4990
+ 5713 5006
= 5791 5714
refl 5790
law 5793
subst 5792 4990 5039 5101 5794
= 5007 5105
= 3189 1
= 3189 70
refl 2149
law 5799
subst 5798 243 5049 5097 5800
subst 5797 5724 5710 5757 5801
refl 4991
law 5803
subst 5796 2149 5710 5802 5804
subst 5008 5790 5711 5795 5805
subst 5008 5711 5703 5723 5806
subst 5008 5703 5009 5789 5807
subst 5008 5009 4992 5701 5808
mp 4993 5005 5809
mp 2150 2311 5810
intro 5811
= 3189 64
imp 2488 191
imp 2391 1347
imp 5815 89
imp 5816 89
imp 2605 5817
imp 5818 89
imp 5819 89
imp 3277 5820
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
imp 3101 5834
imp 5835 89
imp 5814 5836
imp 5837 89
imp 5838 191
imp 2488 5839
imp 3748 191
= 1252 1111
imp 1150 1350
imp 5843 89
imp 5844 89
imp 5842 5845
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
imp 3112 5859
imp 5860 89
imp 5841 5861
imp 5862 89
imp 5863 191
imp 3748 5864
all 5865
spec 1375 127 2311
spec 5866 112 5867
spec 5840 17 5868
mp 1606 5869 2311
mp 2113 5870 2311
subst 2159 17 0 5871 4963
= 5350 4316
imp 5552 191
imp 3252 5874
spec 5866 243 5867
spec 5875 5 5876
= 128 348
imp 5878 89
all 5879
imp 5880 89
= 2140 5
imp 5882 89
all 5883
imp 5884 89
imp 5885 3014
imp 2488 5886
= 1098 5
imp 5888 89
all 5889
imp 5890 89
imp 108 5891
imp 3748 5892
all 5893
spec 125 348 2311
spec 5894 112 5895
spec 5887 243 5896
mp 1606 5897 2311
spec 102 112 2311
mp 5881 5898 5899
mp 1699 5877 5900
mp 2138 5901 2311
subst 2178 5 0 5902 4914
* 0 348
= 5904 1
= 1 4316
spec 49 1 2311
refl 48
law 5908
subst 5906 48 0 5907 5909
* 0 5049
spec 49 5049 2311
= 5904 48
* 0 243
refl 5914
law 5915
subst 5913 243 5049 5097 5916
subst 5905 5911 0 5912 5917
subst 5905 0 48 5910 5918
subst 5873 0 5 5903 5919
subst 5813 0 17 5872 5920
mp 2150 2311 5921
intro 5922
mp 4989 5812 5923
intro 5924
dne 5925
intro 5926
intro 5927
intro 5928
gen 5929
gen 5930
gen 5931
gen 5932
gen 5933
mp 2158 4988 5934
intro 5935
imp 353 89
= 112 17
imp 5938 89
= 17 112
imp 5940 89
imp 4422 4598
imp 785 5942
spec 210 17 2311
spec 5943 112 5944
imp 2419 89
imp 5946 3024
spec 346 112 2311
spec 5947 17 5948
mp 5937 5949 2311
mp 1381 5945 5950
subst 2159 17 112 2311 4963
mp 5938 2311 5952
intro 5953
mp 5941 5951 5954
+ 348 5
= 5956 535
imp 5957 5587
+ 713 17
= 5959 667
imp 5960 5636
all 5961
+ 923 17
= 5963 674
imp 2821 281
imp 2934 2632
imp 5966 89
imp 5967 89
imp 3365 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 3364 5982
imp 5983 89
imp 5965 5984
imp 5985 89
imp 3393 191
imp 2934 2699
imp 5988 89
imp 5989 89
imp 3395 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 2745 6004
imp 6005 89
imp 5987 6006
imp 6007 89
= 5465 1097
imp 6009 89
all 6010
imp 6011 89
imp 6012 216
= 2659 1520
imp 2696 1804
imp 6015 89
imp 6016 89
imp 5499 6017
imp 6018 89
imp 6019 89
imp 6014 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
imp 6025 89
all 6026
imp 6027 89
imp 6028 89
all 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 2816 6034
imp 6035 89
imp 6013 6036
imp 6037 89
imp 6008 6038
imp 5986 6039
imp 5964 6040
all 6041
all 6042
= 1601 840
= 3432 127
imp 6045 89
all 6046
imp 6047 89
imp 6048 281
= 128 873
imp 6050 89
all 6051
imp 6052 89
= 1612 1159
imp 3477 1674
imp 6055 89
imp 6056 89
imp 6054 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6053 6071
imp 6072 89
imp 6049 6073
imp 6074 89
= 3432 348
imp 6076 89
all 6077
imp 6078 89
imp 6079 191
= 349 873
imp 6081 89
all 6082
imp 6083 89
= 1705 1159
imp 3477 1733
imp 6086 89
imp 6087 89
imp 6085 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6084 6102
imp 6103 89
imp 6080 6104
imp 6105 89
+ 1528 1
= 6107 348
imp 6108 89
all 6109
imp 6110 89
imp 6111 216
= 349 1262
imp 6113 89
all 6114
imp 6115 89
= 1705 1160
s 3443
= 169 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 422
all 6123
all 6124
s 2661
* 6126 5
s 6127
= 1121 6128
imp 6129 89
all 6130
imp 6131 89
* 1 6128
+ 6133 535
= 17 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6132 6139
imp 6140 89
imp 6141 89
imp 6125 6142
imp 6143 89
imp 6144 89
imp 383 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 1807
imp 6154 89
imp 6155 89
imp 6117 6156
imp 6157 89
imp 6158 89
all 6159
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
imp 6116 6170
imp 6171 89
imp 6112 6172
imp 6173 89
imp 6106 6174
imp 6075 6175
imp 6044 6176
all 6177
all 6178
all 6179
spec 1835 127 2311
spec 6180 112 6181
spec 6043 1 6182
spec 5962 17 6183
spec 5958 5 6184
mp 2026 6185 2311
mp 2113 6186 2311
mp 2138 6187 2311
mp 5268 2311 6188
intro 6189
gen 6190
mp 2028 5955 6191
intro 6192
dne 6193
mp 2076 2311 6194
intro 6195
imp 1760 191
imp 1797 1733
imp 6198 89
imp 6199 89
imp 1762 6200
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
imp 717 6214
imp 6215 89
imp 6197 6216
imp 6217 89
= 1 18
= 13 51
= 815 112
imp 6221 89
all 6222
imp 6223 89
imp 6224 1868
= 1382 667
imp 1442 1935
imp 6227 89
imp 6228 89
imp 1289 6229
imp 6230 89
imp 6231 89
imp 6226 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 89
all 6244
imp 6245 89
imp 3682 6246
imp 6247 89
imp 6225 6248
imp 6249 89
imp 6224 281
imp 1289 1451
imp 6252 89
imp 6253 89
imp 6226 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 3682 6268
imp 6269 89
imp 6251 6270
imp 6271 89
= 349 127
imp 6273 89
all 6274
imp 6275 89
imp 6276 280
= 1612 674
imp 1418 2092
imp 6279 89
imp 6280 89
imp 6278 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
all 6290
imp 6291 89
imp 6292 89
all 6293
imp 6294 89
imp 3686 6295
imp 6296 89
imp 6277 6297
imp 6298 89
imp 6276 191
imp 1671 1347
imp 6301 89
imp 6302 89
imp 1418 6303
imp 6304 89
imp 6305 89
imp 6278 6306
imp 6307 89
imp 6308 89
all 6309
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
imp 3686 6320
imp 6321 89
imp 6300 6322
imp 6323 89
imp 6324 2218
imp 6299 6325
= 1121 535
imp 6327 89
all 6328
imp 6329 89
imp 6330 281
= 2366 840
imp 2391 1448
imp 6333 89
imp 6334 89
imp 1647 6335
imp 6336 89
imp 6337 89
imp 6332 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
all 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 3696 6352
imp 6353 89
imp 6331 6354
imp 6355 89
imp 6330 191
imp 1647 5817
imp 6358 89
imp 6359 89
imp 6332 6360
imp 6361 89
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
all 6372
imp 6373 89
imp 3696 6374
imp 6375 89
imp 6357 6376
imp 6377 89
imp 6378 104
imp 6356 6379
all 6380
= 2434 112
imp 6382 89
all 6383
imp 6384 89
imp 6385 281
= 113 667
imp 6387 89
all 6388
imp 6389 89
= 1382 873
imp 2605 1451
imp 6392 89
imp 6393 89
imp 6391 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6390 6408
imp 6409 89
imp 6386 6410
imp 6411 89
imp 6385 191
imp 2605 1840
imp 6414 89
imp 6415 89
imp 6391 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6390 6430
imp 6431 89
imp 6413 6432
imp 6433 89
imp 6434 104
imp 6412 6435
all 6436
all 6437
spec 1866 17 2311
spec 6438 17 6439
spec 6381 5 6440
spec 6326 51 6441
imp 290 280
= 1612 127
imp 1905 2092
imp 6445 89
imp 6446 89
imp 6444 6447
imp 6448 89
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
all 6459
imp 6460 89
imp 785 6461
imp 6462 89
imp 6443 6463
imp 6464 89
subst 6465 112 17 2311 2311
mp 6272 6442 6466
spec 1959 17 2311
mp 6250 6467 6468
subst 2178 5 51 6469 4914
= 231 51
imp 1754 191
imp 1699 6472
imp 2438 191
= 25 667
imp 6475 89
all 6476
imp 6477 89
= 1252 873
imp 2605 1350
imp 6480 89
imp 6481 89
imp 6479 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
all 6494
imp 6495 89
imp 6478 6496
imp 6497 89
imp 6474 6498
imp 6499 89
imp 6500 191
imp 2438 6501
all 6502
spec 1375 112 2311
spec 6503 168 6504
spec 6473 1 6505
= 7 348
imp 6507 89
all 6508
imp 6509 89
refl 112
law 6511
subst 4118 112 17 2311 6512
spec 92 168 2311
subst 6510 17 112 6513 6514
mp 2024 6506 6515
mp 2051 6516 2311
subst 4921 1 0 6517 4923
subst 6471 0 1 6518 4022
subst 6220 51 5 6470 6519
refl 8
law 6521
subst 6219 8 51 6520 6522
imp 6510 1868
= 1705 127
imp 1730 1935
imp 6526 89
imp 6527 89
imp 1905 6528
imp 6529 89
imp 6530 89
imp 6525 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
all 6537
imp 6538 89
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
all 6543
imp 6544 89
imp 4598 6545
imp 6546 89
imp 6524 6547
imp 6548 89
= 243 193
refl 168
law 6551
subst 6550 17 112 6513 6552
spec 1959 168 2311
subst 6549 168 243 6553 6554
subst 6218 51 8 6523 6555
mp 2076 2311 6556
intro 6557
mp 5939 6196 6558
intro 6559
dne 6560
mp 2076 2311 6561
intro 6562
= 13 0
imp 1606 191
imp 1647 6303
imp 6566 89
imp 6567 89
imp 1613 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
imp 1611 6582
imp 6583 89
imp 6565 6584
imp 6585 89
imp 6586 191
imp 1606 6587
spec 6503 17 6504
spec 6588 5 6589
mp 353 6590 2311
mp 1472 6591 2311
subst 2178 5 0 6592 4914
= 2 0
= 113 243
imp 6595 89
all 6596
imp 6597 89
imp 785 2419
imp 1606 6599
imp 108 3014
imp 2438 6601
all 6602
spec 125 243 2311
spec 6603 17 6604
spec 6600 168 6605
mp 353 6606 2311
spec 102 17 2311
mp 6598 6607 6608
mp 2024 6506 6609
mp 2051 6610 2311
subst 4921 1 0 6611 4923
add0 0
law 6613
subst 6594 0 1 6612 6614
subst 6564 0 5 6593 6615
subst 6219 8 0 6616 6522
= 1756 5
imp 6618 89
all 6619
imp 6620 89
imp 6621 1961
= 8 713
imp 6623 89
all 6624
imp 6625 89
= 1870 1297
imp 1797 1996
imp 6628 89
imp 6629 89
imp 6627 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
all 6642
imp 6643 89
imp 6626 6644
imp 6645 89
imp 6622 6646
imp 6647 89
imp 6621 6648
spec 2019 243 2311
spec 6649 168 6650
= 1756 6
imp 6652 89
all 6653
imp 6654 89
imp 2419 6655
spec 175 243 2311
spec 6656 17 6657
mp 353 6658 2311
mp 1477 6651 6659
subst 6218 0 8 6617 6660
mp 2076 2311 6661
intro 6662
mp 5937 6563 6663
intro 6664
dne 6665
intro 6666
intro 6667
gen 6668
gen 6669
gen 6670
gen 6671
mp 2082 5936 6672
intro 6673
intro 4289
mp 1962 2311 6675
= 169 17
imp 6677 89
all 6678
imp 6679 89
spec 181 5 2311
imp 108 3132
imp 1342 6682
= 349 17
imp 6684 89
all 6685
imp 6686 89
imp 108 4598
imp 6687 6688
all 6689
spec 125 6 2311
spec 6690 1 6691
spec 6683 5 6692
mp 186 6693 2311
mp 204 6694 2311
mp 6680 6681 6695
intro 6696
dne 6697
intro 6698
mp 2014 6676 6699
intro 6700
intro 6701
gen 6702
gen 6703
mp 2020 6674 6704
intro 6705
spec 967 1 2311
imp 6680 1868
= 25 17
imp 6709 89
all 6710
imp 6711 89
= 1252 535
imp 1324 1935
imp 6714 89
imp 6715 89
imp 1987 6716
imp 6717 89
imp 6718 89
imp 6713 6719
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
imp 6730 89
all 6731
imp 6732 89
imp 6712 6733
imp 6734 89
imp 6708 6735
imp 6736 89
* 52 51
= 6738 1
+ 5 0
= 6740 5
+ 17 0
= 6742 17
= 1930 5
imp 6744 6250
imp 992 6745
imp 1091 6746
imp 1091 6747
imp 6743 6748
= 5083 112
= 1121 1196
imp 6751 89
all 6752
imp 6753 89
+ 1201 535
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 1194 6763
imp 6764 89
imp 6765 89
imp 383 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
= 349 1196
imp 6775 89
all 6776
imp 6777 89
+ 1201 127
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 6786 89
imp 1194 6787
imp 6788 89
imp 6789 89
imp 383 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6276 1868
imp 1671 1935
imp 6800 89
imp 6801 89
imp 1418 6802
imp 6803 89
imp 6804 89
imp 6278 6805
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
imp 3686 6819
imp 6820 89
imp 6799 6821
imp 6822 89
imp 1931 6823
imp 992 6824
imp 6798 6825
imp 6774 6826
imp 6750 6827
all 6828
= 3061 127
imp 6330 1868
imp 2391 1935
imp 6832 89
imp 6833 89
imp 1647 6834
imp 6835 89
imp 6836 89
imp 6332 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 3696 6851
imp 6852 89
imp 6831 6853
imp 6854 89
imp 1931 6855
imp 992 6856
imp 1929 6857
imp 1905 6858
imp 6830 6859
all 6860
all 6861
= 2434 667
imp 6863 89
all 6864
imp 6865 89
imp 6866 1868
= 1105 667
imp 6868 89
all 6869
imp 6870 89
= 1110 873
imp 1187 1935
imp 6873 89
imp 6874 89
imp 2605 6875
imp 6876 89
imp 6877 89
imp 6872 6878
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
imp 6889 89
all 6890
imp 6891 89
imp 6871 6892
imp 6893 89
imp 6867 6894
imp 6895 89
imp 1931 6896
imp 1221 6897
imp 1324 6898
imp 1987 6899
imp 6713 6900
all 6901
all 6902
all 6903
= 1098 674
imp 6905 89
all 6906
imp 6907 89
imp 6908 1103
= 2575 674
imp 6910 89
all 6911
imp 6912 89
= 2580 1111
imp 1150 3368
imp 6915 89
imp 6916 89
imp 6914 6917
imp 6918 89
imp 6919 89
all 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6913 6931
imp 6932 89
imp 6909 6933
imp 6934 89
imp 1326 6935
imp 1221 6936
imp 1442 6937
imp 1289 6938
imp 6226 6939
all 6940
all 6941
all 6942
all 6943
= 1252 674
= 2737 667
imp 6946 89
all 6947
imp 6948 89
imp 6949 1103
= 1105 840
imp 6951 89
all 6952
imp 6953 89
= 1110 1254
imp 2934 1230
imp 6956 89
imp 6957 89
imp 6955 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6954 6972
imp 6973 89
imp 6950 6974
imp 6975 89
imp 1326 6976
imp 1221 6977
imp 1324 6978
imp 1418 6979
imp 6945 6980
all 6981
all 6982
all 6983
all 6984
all 6985
spec 1599 5 2311
spec 6986 5 6987
spec 6944 51 6988
spec 6904 0 6989
spec 6862 1 6990
spec 6829 1 6991
spec 6749 51 6992
add0 5
law 6994
mp 6741 6993 6995
mp 922 6996 2311
mp 922 6997 2311
mp 437 6998 2311
* 5738 51
= 7000 1
spec 53 1 2311
= 7000 52
refl 6738
law 7004
subst 7003 52 1 7002 7005
subst 7001 52 1 7002 7006
mp 6739 6999 7007
mp 6737 2311 7008
intro 7009
gen 7010
mp 966 6707 7011
intro 7012
dne 7013
gen 7014
mp 1960 6706 7015
intro 7016
= 815 1299
imp 7018 89
all 7019
imp 7020 89
+ 1304 112
= 17 7022
imp 7023 89
all 7024
imp 7025 89
imp 7026 89
imp 7021 7027
imp 7028 89
imp 7029 89
imp 1296 7030
imp 7031 89
imp 7032 89
imp 383 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
all 7042
spec 967 127 2311
= 127 112
imp 1221 89
all 7046
spec 967 17 2311
= 535 127
= 69 193
imp 7050 89
all 7051
= 59 0
imp 7053 89
spec 198 59 2311
= 0 59
spec 4917 59 4918
= 231 148
imp 7058 89
all 7059
imp 7060 89
imp 235 7061
imp 286 7062
spec 444 5 2311
spec 7063 1 7064
= 815 1393
imp 7066 89
all 7067
imp 7068 89
+ 1398 112
= 17 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7069 7075
imp 7076 89
imp 7077 89
imp 1390 7078
imp 7079 89
imp 7080 89
imp 383 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 235
spec 1066 667 2311
spec 7090 5 7091
mp 1442 7092 2311
mp 313 7065 7093
= 815 1880
imp 7095 89
all 7096
imp 7097 89
+ 1885 112
= 17 7099
imp 7100 89
all 7101
imp 7102 89
imp 7103 89
imp 7098 7104
imp 7105 89
imp 7106 89
imp 1878 7107
imp 7108 89
imp 7109 89
imp 383 7110
imp 7111 89
imp 7112 89
all 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 7118 235
spec 1066 112 2311
spec 7119 1 7120
mp 1221 7121 2311
mp 235 7094 7122
mp 441 7057 7123
= 1 69
refl 59
law 7126
subst 7125 59 0 2311 7127
mp 7056 7124 7128
intro 7129
mp 7054 7055 7130
= 667 535
* 667 193
* 535 193
= 7133 7134
* 674 193
= 7136 7133
= 674 667
imp 7137 7138
* 840 193
= 7140 221
= 840 5
imp 7141 7142
all 7143
spec 229 667 2311
spec 7144 535 7145
spec 7139 1 7146
* 674 1
* 667 1
= 7148 7149
* 674 291
= 7151 1
* 69 667
* 535 69
* 291 674
= 7155 1
= 127 1
* 69 535
* 291 667
= 7159 1
* 17 535
* 5 7161
* 667 291
= 1 7163
= 7163 1
* 5 17
* 535 7166
* 667 5038
= 7168 1
* 5 3226
* 667 112
* 17 7171
= 7172 70
* 1 667
= 7149 7174
spec 66 535 2311
spec 7175 17 7176
refl 7170
law 7178
subst 7173 3226 7161 7177 7179
* 5 535
* 7181 17
* 17 667
* 7183 1
* 17 7149
= 7184 7185
* 148 1
* 112 59
= 7187 7188
all 7189
spec 86 5 2311
spec 7190 535 7191
spec 7186 17 7192
* 3213 17
* 3709 112
= 7195 4796
spec 7175 5 7176
refl 7194
law 7198
subst 7196 3213 7181 7197 7199
= 1 7195
* 3709 1
* 667 70
= 7202 7203
* 4442 1
* 674 59
= 7205 7206
all 7207
spec 86 535 2311
spec 7208 5 7209
spec 7204 17 7210
subst 7201 7194 7167 7211 7199
subst 7169 7194 7182 7200 7212
subst 7169 7182 7170 7193 7213
subst 7169 7170 7162 7180 7214
= 7163 7149
spec 5107 5 5108
refl 7154
law 7218
subst 7216 69 7166 7217 7219
subst 7165 7167 7162 7215 7220
subst 7164 7154 7162 7221 7219
* 7166 535
* 5038 1
* 17 446
= 7224 7225
spec 7190 17 7191
spec 7226 535 7227
= 7159 7174
refl 7158
law 7230
subst 7229 69 7166 7217 7231
subst 7160 7223 7162 7228 7232
subst 7160 7162 7154 7222 7233
= 1 7159
= 2434 1622
imp 7236 89
all 7237
imp 7238 89
+ 1627 667
= 17 7240
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7239 7245
imp 7246 89
imp 7247 89
imp 1620 7248
imp 7249 89
imp 7250 89
imp 383 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
all 7257
imp 7258 89
= 5555 840
= 535 0
imp 3436 7261
* 59 873
= 7263 17
imp 7264 89
imp 1221 7265
imp 7266 89
imp 7267 89
imp 2788 7268
imp 7269 89
imp 7270 89
imp 3477 7271
imp 7272 89
imp 7273 89
imp 3442 7274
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
imp 3441 7288
imp 7289 89
imp 7262 7290
imp 7291 89
= 3553 873
imp 7293 89
all 7294
imp 7295 89
= 667 0
imp 7296 7297
= 3537 1111
imp 7299 89
all 7300
imp 7301 89
+ 1159 112
= 7303 1122
= 349 3452
imp 7305 89
all 7306
imp 7307 89
+ 3457 127
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 89
imp 3450 7317
imp 7318 89
imp 7319 89
imp 383 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
* 59 1111
= 7329 17
imp 7330 89
imp 1221 7331
imp 7332 89
imp 7333 89
imp 7328 7334
imp 7335 89
imp 7336 89
imp 3598 7337
imp 7338 89
imp 7339 89
imp 7304 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7302 7354
imp 7355 89
imp 7298 7356
imp 7357 89
+ 840 535
= 7359 873
= 1098 1162
imp 7361 89
all 7362
imp 7363 89
+ 1167 674
= 17 7365
imp 7366 89
all 7367
imp 7368 89
imp 7369 89
imp 7364 7370
imp 7371 89
imp 7372 89
imp 1158 7373
imp 7374 89
imp 7375 89
imp 383 7376
imp 7377 89
imp 7378 89
all 7379
imp 7380 89
imp 7381 89
all 7382
imp 7383 89
* 446 667
= 7385 127
imp 7041 7386
imp 7259 7387
imp 7384 7388
imp 7360 7389
imp 7358 7390
+ 1520 1
= 7392 1111
imp 7393 89
all 7394
imp 7395 89
= 674 0
imp 7396 7397
= 3653 1254
imp 7399 89
all 7400
imp 7401 89
+ 1122 112
= 7403 1151
v n19
= 169 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 422
all 7410
all 7411
* 6118 5
s 7413
= 1121 7414
imp 7415 89
all 7416
imp 7417 89
* 1 7414
+ 7419 535
= 17 7420
imp 7421 89
all 7422
imp 7423 89
imp 7424 89
imp 7418 7425
imp 7426 89
imp 7427 89
imp 7412 7428
imp 7429 89
imp 7430 89
imp 383 7431
imp 7432 89
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
all 7437
imp 7438 89
= 349 3573
imp 7440 89
all 7441
imp 7442 89
+ 3578 127
= 17 7444
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
imp 7443 7449
imp 7450 89
imp 7451 89
imp 3571 7452
imp 7453 89
imp 7454 89
imp 383 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
* 59 1254
= 7464 17
imp 7465 89
imp 1221 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
imp 7439 7472
imp 7473 89
imp 7474 89
imp 7404 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7402 7489
imp 7490 89
imp 7398 7491
imp 7492 89
+ 873 667
= 7494 1111
= 2737 1125
imp 7496 89
all 7497
imp 7498 89
+ 1130 840
= 17 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 89
imp 1120 7508
imp 7509 89
imp 7510 89
imp 383 7511
imp 7512 89
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
all 7517
imp 7518 89
= 815 1264
imp 7520 89
all 7521
imp 7522 89
+ 1269 112
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 89
imp 1261 7532
imp 7533 89
imp 7534 89
imp 383 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
= 2450 535
imp 7543 7544
imp 1187 7545
imp 7519 7546
imp 7495 7547
imp 7493 7548
all 7549
+ 1160 1
= 7551 1254
imp 7552 89
all 7553
imp 7554 89
= 840 0
imp 7555 7556
+ 1254 1
= 7558 1159
imp 7559 89
all 7560
imp 7561 89
+ 1151 112
= 7563 1113
v n20
= 169 7565
imp 7566 89
all 7567
imp 7568 89
imp 7569 422
all 7570
all 7571
s 3564
* 7573 5
s 7574
= 1121 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 535
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
imp 7588 89
imp 7572 7589
imp 7590 89
imp 7591 89
imp 383 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
= 349 7414
imp 7601 89
all 7602
imp 7603 89
+ 7419 127
= 17 7605
imp 7606 89
all 7607
imp 7608 89
imp 7609 89
imp 7604 7610
imp 7611 89
imp 7612 89
imp 7412 7613
imp 7614 89
imp 7615 89
imp 383 7616
imp 7617 89
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
all 7622
imp 7623 89
* 59 1159
= 7625 17
imp 7626 89
imp 1221 7627
imp 7628 89
imp 7629 89
imp 7624 7630
imp 7631 89
imp 7632 89
imp 7600 7633
imp 7634 89
imp 7635 89
imp 7564 7636
imp 7637 89
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
all 7648
imp 7649 89
imp 7562 7650
imp 7651 89
imp 7557 7652
imp 7653 89
+ 1111 674
= 7655 1254
imp 7089 1223
imp 2629 7657
imp 2934 7658
imp 7656 7659
imp 7654 7660
all 7661
all 7662
+ 1123 1
= 7664 1159
imp 7665 89
all 7666
imp 7667 89
= 873 0
imp 7668 7669
+ 1159 1
= 7671 1122
imp 7672 89
all 7673
imp 7674 89
+ 1113 112
= 7676 2754
v n21
= 169 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 422
all 7683
all 7684
s 7405
* 7686 5
s 7687
= 1121 7688
imp 7689 89
all 7690
imp 7691 89
* 1 7688
+ 7693 535
= 17 7694
imp 7695 89
all 7696
imp 7697 89
imp 7698 89
imp 7692 7699
imp 7700 89
imp 7701 89
imp 7685 7702
imp 7703 89
imp 7704 89
imp 383 7705
imp 7706 89
imp 7707 89
all 7708
imp 7709 89
imp 7710 89
all 7711
imp 7712 89
= 349 7575
imp 7714 89
all 7715
imp 7716 89
+ 7580 127
= 17 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
imp 7725 89
imp 7572 7726
imp 7727 89
imp 7728 89
imp 383 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
* 59 1122
= 7738 17
imp 7739 89
imp 1221 7740
imp 7741 89
imp 7742 89
imp 7737 7743
imp 7744 89
imp 7745 89
imp 7713 7746
imp 7747 89
imp 7748 89
imp 7677 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7675 7763
imp 7764 89
imp 7670 7765
imp 7766 89
imp 1221 7264
imp 2788 7768
imp 3477 7769
imp 3442 7770
imp 7767 7771
all 7772
all 7773
all 7774
+ 2491 1
= 7776 1122
imp 7777 89
all 7778
imp 7779 89
imp 7780 1103
+ 1122 1
= 7782 1151
imp 7783 89
all 7784
imp 7785 89
+ 2754 112
= 7787 3443
v n22
= 169 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 422
all 7794
all 7795
s 7565
* 7797 5
s 7798
= 1121 7799
imp 7800 89
all 7801
imp 7802 89
* 1 7799
+ 7804 535
= 17 7805
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7803 7810
imp 7811 89
imp 7812 89
imp 7796 7813
imp 7814 89
imp 7815 89
imp 383 7816
imp 7817 89
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
all 7822
imp 7823 89
= 349 7688
imp 7825 89
all 7826
imp 7827 89
+ 7693 127
= 17 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7828 7834
imp 7835 89
imp 7836 89
imp 7685 7837
imp 7838 89
imp 7839 89
imp 383 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
all 7846
imp 7847 89
imp 7848 1227
imp 7849 89
imp 7850 89
imp 7824 7851
imp 7852 89
imp 7853 89
imp 7788 7854
imp 7855 89
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7786 7868
imp 7869 89
imp 7781 7870
imp 7871 89
imp 7328 1327
imp 3598 7873
imp 7304 7874
imp 7872 7875
all 7876
all 7877
all 7878
all 7879
+ 2661 1
= 7881 667
imp 7882 89
all 7883
imp 7884 89
imp 7885 1103
= 1105 1113
imp 7887 89
all 7888
imp 7889 89
= 1110 3564
v n23
= 169 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 422
all 7897
all 7898
s 7678
* 7900 5
s 7901
= 1121 7902
imp 7903 89
all 7904
imp 7905 89
* 1 7902
+ 7907 535
= 17 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7906 7913
imp 7914 89
imp 7915 89
imp 7899 7916
imp 7917 89
imp 7918 89
imp 383 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 7924 89
all 7925
imp 7926 89
imp 7927 1230
imp 7928 89
imp 7929 89
imp 7891 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
imp 7890 7944
imp 7945 89
imp 7886 7946
imp 7947 89
= 1252 1151
imp 7439 1328
imp 7949 7950
imp 7948 7951
all 7952
all 7953
all 7954
all 7955
all 7956
spec 1337 840 2311
spec 7957 674 7958
spec 7880 535 7959
spec 7775 127 7960
spec 7663 112 7961
spec 7550 17 7962
spec 7391 5 7963
mp 7292 7964 2311
mp 7260 7965 2311
mp 7259 7966 2311
mp 1418 7967 2311
mp 1929 7968 2311
subst 7235 7158 112 7969 7231
subst 7157 7158 7154 7234 7970
imp 3436 7297
imp 2788 7334
imp 7973 89
imp 7974 89
imp 3477 7975
imp 7976 89
imp 7977 89
imp 3442 7978
imp 7979 89
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
all 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 3441 7992
imp 7993 89
imp 7972 7994
imp 7995 89
imp 7296 7397
imp 7328 7469
imp 7998 89
imp 7999 89
imp 3598 8000
imp 8001 89
imp 8002 89
imp 7304 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 89
all 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 7302 8017
imp 8018 89
imp 7997 8019
imp 8020 89
* 446 674
= 8022 127
imp 7041 8023
imp 7259 8024
imp 7384 8025
imp 7360 8026
imp 8021 8027
imp 7396 7556
imp 7463 7630
imp 8030 89
imp 8031 89
imp 7439 8032
imp 8033 89
imp 8034 89
imp 7404 8035
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
imp 8043 89
all 8044
imp 8045 89
imp 8046 89
all 8047
imp 8048 89
imp 7402 8049
imp 8050 89
imp 8029 8051
imp 8052 89
= 1222 535
imp 7543 8054
imp 1187 8055
imp 7519 8056
imp 7495 8057
imp 8053 8058
all 8059
imp 7555 7669
imp 7624 7743
imp 8062 89
imp 8063 89
imp 7600 8064
imp 8065 89
imp 8066 89
imp 7564 8067
imp 8068 89
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
all 8076
imp 8077 89
imp 8078 89
all 8079
imp 8080 89
imp 7562 8081
imp 8082 89
imp 8061 8083
imp 8084 89
imp 7089 7264
imp 2629 8086
imp 2934 8087
imp 7656 8088
imp 8085 8089
all 8090
all 8091
= 1111 0
imp 7668 8093
* 59 1151
= 8095 17
imp 8096 89
imp 1221 8097
imp 8098 89
imp 8099 89
imp 7737 8100
imp 8101 89
imp 8102 89
imp 7713 8103
imp 8104 89
imp 8105 89
imp 7677 8106
imp 8107 89
imp 8108 89
all 8109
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
imp 7675 8120
imp 8121 89
imp 8094 8122
imp 8123 89
imp 1221 7330
imp 2788 8125
imp 3477 8126
imp 3442 8127
imp 8124 8128
all 8129
all 8130
all 8131
spec 7880 667 7959
spec 8132 127 8133
spec 8092 112 8134
spec 8060 17 8135
spec 8028 5 8136
mp 7996 8137 2311
mp 7260 8138 2311
mp 7259 8139 2311
mp 1418 8140 2311
mp 1929 8141 2311
subst 7156 112 7154 7971 8142
* 5 7183
= 1 7155
* 7166 667
spec 7226 667 7227
* 1 674
= 7155 8148
refl 7153
law 8150
subst 8149 69 7166 7217 8151
subst 7156 8146 8144 8147 8152
subst 8145 7153 8144 8153 8151
* 667 7166
* 674 5038
= 8156 1
* 5 3709
* 674 112
* 17 8159
= 8160 70
= 7148 8148
spec 66 667 2311
spec 8162 17 8163
refl 8158
law 8165
subst 8161 3709 7183 8164 8166
* 5 667
* 8168 17
* 17 674
* 8170 1
* 17 7148
= 8171 8172
spec 7190 667 7191
spec 8173 17 8174
* 4415 17
* 674 17
* 8177 112
= 8178 4796
spec 8162 5 8163
refl 8176
law 8181
subst 8179 4415 8168 8180 8182
= 1 8178
* 8177 1
* 674 70
= 8185 8186
* 4469 1
* 840 59
= 8188 8189
all 8190
spec 86 667 2311
spec 8191 5 8192
spec 8187 17 8193
subst 8184 8176 8155 8194 8182
subst 8157 8176 8169 8183 8195
subst 8157 8169 8158 8175 8196
subst 8157 8158 8144 8167 8197
= 7151 7148
* 667 69
refl 8200
law 8201
subst 8199 69 7166 7217 8202
subst 7152 8155 8144 8198 8203
subst 7152 8144 7153 8154 8204
subst 7152 7153 7154 8143 8205
subst 7150 69 193 2311 8206
mp 7135 7147 8207
mp 7132 2311 8208
intro 8209
gen 8210
mp 7052 7131 8211
intro 8212
dne 8213
mp 7049 2311 8214
intro 8215
gen 8216
mp 7047 7048 8217
intro 8218
dne 8219
mp 7045 2311 8220
intro 8221
gen 8222
mp 7043 7044 8223
intro 8224
dne 8225
mp 5938 2311 8226
intro 8227
gen 8228
mp 7043 7044 8229
intro 8230
dne 8231
mp 37 2311 8232
intro 8233
gen 8234
mp 1380 5950 8235
intro 8236
dne 8237
mp 104 2311 8238
intro 8239
spec 6588 1 6589
mp 353 8241 2311
mp 1861 8242 2311
subst 4921 1 0 8243 4923
subst 2218 0 1 8244 6592
mp 104 2311 8245
intro 8246
mp 5937 8240 8247
intro 8248
dne 8249
intro 8250
intro 8251
gen 8252
gen 8253
gen 8254
gen 8255
mp 1867 7017 8256
intro 8257
imp 5299 5236
imp 2340 5244
imp 8260 89
imp 8261 89
imp 5325 8262
imp 8263 89
imp 8264 89
imp 5301 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8273 89
all 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 2483 8279
imp 8280 89
imp 8259 8281
imp 8282 89
= 5010 0
imp 5384 8284
+ 674 667
* 59 8286
= 8287 17
imp 8288 89
imp 1221 8289
imp 8290 89
imp 8291 89
imp 2526 8292
imp 8293 89
imp 8294 89
imp 5410 8295
imp 8296 89
imp 8297 89
imp 5386 8298
imp 8299 89
imp 8300 89
all 8301
imp 8302 89
imp 8303 89
all 8304
imp 8305 89
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
all 8310
imp 8311 89
imp 2657 8312
imp 8313 89
imp 8285 8314
imp 8315 89
= 1870 0
imp 6012 8317
+ 840 674
* 59 8319
= 8320 17
imp 8321 89
imp 1221 8322
imp 8323 89
imp 8324 89
imp 2696 8325
imp 8326 89
imp 8327 89
imp 5499 8328
imp 8329 89
imp 8330 89
imp 6014 8331
imp 8332 89
imp 8333 89
all 8334
imp 8335 89
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 2816 8345
imp 8346 89
imp 8318 8347
imp 8348 89
* 713 1
* 1195 8350
* 8351 1870
* 1097 17
= 8352 8353
= 169 1391
imp 8355 89
all 8356
imp 8357 89
imp 8358 422
all 8359
all 8360
* 1297 112
s 8362
+ 8363 1
* 5464 5
s 8365
= 8364 8366
imp 8367 89
all 8368
imp 8369 89
* 1 8366
+ 8371 8362
= 17 8372
imp 8373 89
all 8374
imp 8375 89
imp 8376 89
imp 8370 8377
imp 8378 89
imp 8379 89
imp 8361 8380
imp 8381 89
imp 8382 89
imp 383 8383
imp 8384 89
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
* 1262 127
s 8392
+ 8393 1
= 8394 1530
imp 8395 89
all 8396
imp 8397 89
+ 1535 8392
= 17 8399
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
imp 8398 8404
imp 8405 89
imp 8406 89
imp 1527 8407
imp 8408 89
imp 8409 89
imp 383 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 8415 89
all 8416
imp 8417 89
* 1391 535
s 8419
+ 8420 1
= 8421 1494
imp 8422 89
all 8423
imp 8424 89
+ 1499 8419
= 17 8426
imp 8427 89
all 8428
imp 8429 89
imp 8430 89
imp 8425 8431
imp 8432 89
imp 8433 89
imp 1491 8434
imp 8435 89
imp 8436 89
imp 383 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
+ 923 713
= 8446 1097
+ 1097 923
= 8448 1297
* 1520 667
s 8450
+ 8451 1
= 8452 1772
imp 8453 89
all 8454
imp 8455 89
+ 1777 8450
= 17 8457
imp 8458 89
all 8459
imp 8460 89
imp 8461 89
imp 8456 8462
imp 8463 89
imp 8464 89
imp 1769 8465
imp 8466 89
imp 8467 89
imp 383 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 8473 89
all 8474
imp 8475 89
= 815 1530
imp 8477 89
all 8478
imp 8479 89
+ 1535 112
= 17 8481
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
imp 8480 8486
imp 8487 89
imp 8488 89
imp 1527 8489
imp 8490 89
imp 8491 89
imp 383 8492
imp 8493 89
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
all 8498
imp 8499 89
* 8353 1
* 8501 1798
= 8502 8362
= 6107 1297
imp 8504 89
all 8505
imp 8506 89
= 1798 0
imp 8507 8508
= 2737 1262
imp 8510 89
all 8511
imp 8512 89
= 2822 1160
+ 873 840
* 59 8515
= 8516 17
imp 8517 89
imp 1221 8518
imp 8519 89
imp 8520 89
imp 2859 8521
imp 8522 89
imp 8523 89
imp 6153 8524
imp 8525 89
imp 8526 89
imp 8514 8527
imp 8528 89
imp 8529 89
all 8530
imp 8531 89
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
all 8539
imp 8540 89
imp 8513 8541
imp 8542 89
imp 8509 8543
imp 8544 89
imp 8503 8545
imp 8500 8546
imp 8445 8547
imp 8476 8548
imp 8449 8549
+ 1297 1097
= 8551 1262
* 1160 674
s 8553
+ 8554 1
= 8555 2501
imp 8556 89
all 8557
imp 8558 89
+ 2506 8553
= 17 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8559 8565
imp 8566 89
imp 8567 89
imp 2498 8568
imp 8569 89
imp 8570 89
imp 383 8571
imp 8572 89
imp 8573 89
all 8574
imp 8575 89
imp 8576 89
all 8577
imp 8578 89
= 815 1494
imp 8580 89
all 8581
imp 8582 89
+ 1499 112
= 17 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
imp 8591 89
imp 1491 8592
imp 8593 89
imp 8594 89
imp 383 8595
imp 8596 89
imp 8597 89
all 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
= 5239 8392
+ 1492 1
= 8605 1262
imp 8606 89
all 8607
imp 8608 89
= 5238 0
imp 8609 8610
= 3432 1391
imp 8612 89
all 8613
imp 8614 89
+ 1160 112
= 8616 1123
= 169 7573
imp 8618 89
all 8619
imp 8620 89
imp 8621 422
all 8622
all 8623
s 2824
* 8625 5
s 8626
= 1121 8627
imp 8628 89
all 8629
imp 8630 89
* 1 8627
+ 8632 535
= 17 8633
imp 8634 89
all 8635
imp 8636 89
imp 8637 89
imp 8631 8638
imp 8639 89
imp 8640 89
imp 8624 8641
imp 8642 89
imp 8643 89
imp 383 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
= 349 6128
imp 8653 89
all 8654
imp 8655 89
+ 6133 127
= 17 8657
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
imp 8656 8662
imp 8663 89
imp 8664 89
imp 6125 8665
imp 8666 89
imp 8667 89
imp 383 8668
imp 8669 89
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
+ 1111 873
* 59 8677
= 8678 17
imp 8679 89
imp 1221 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
imp 8685 89
imp 8652 8686
imp 8687 89
imp 8688 89
imp 8617 8689
imp 8690 89
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
all 8695
imp 8696 89
imp 8697 89
all 8698
imp 8699 89
imp 8700 89
all 8701
imp 8702 89
imp 8615 8703
imp 8704 89
imp 8611 8705
imp 8706 89
imp 8604 8707
imp 8603 8708
imp 2340 8709
imp 8579 8710
imp 8552 8711
all 8712
+ 1262 1297
= 8714 1391
= 815 1772
imp 8716 89
all 8717
imp 8718 89
+ 1777 112
= 17 8720
imp 8721 89
all 8722
imp 8723 89
imp 8724 89
imp 8719 8725
imp 8726 89
imp 8727 89
imp 1769 8728
imp 8729 89
imp 8730 89
imp 383 8731
imp 8732 89
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
all 8737
imp 8738 89
+ 1770 1
= 8740 1391
imp 8741 89
all 8742
imp 8743 89
= 8286 0
imp 8744 8745
= 3553 1520
imp 8747 89
all 8748
imp 8749 89
+ 1123 112
= 8751 2491
= 169 7686
imp 8753 89
all 8754
imp 8755 89
imp 8756 422
all 8757
all 8758
s 6118
* 8760 5
s 8761
= 1121 8762
imp 8763 89
all 8764
imp 8765 89
* 1 8762
+ 8767 535
= 17 8768
imp 8769 89
all 8770
imp 8771 89
imp 8772 89
imp 8766 8773
imp 8774 89
imp 8775 89
imp 8759 8776
imp 8777 89
imp 8778 89
imp 383 8779
imp 8780 89
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
= 349 8627
imp 8788 89
all 8789
imp 8790 89
+ 8632 127
= 17 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8791 8797
imp 8798 89
imp 8799 89
imp 8624 8800
imp 8801 89
imp 8802 89
imp 383 8803
imp 8804 89
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
all 8809
imp 8810 89
+ 1254 1111
* 59 8812
= 8813 17
imp 8814 89
imp 1221 8815
imp 8816 89
imp 8817 89
imp 8811 8818
imp 8819 89
imp 8820 89
imp 8787 8821
imp 8822 89
imp 8823 89
imp 8752 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 8750 8838
imp 8839 89
imp 8746 8840
imp 8841 89
imp 8288 8842
imp 8739 8843
imp 2526 8844
imp 5410 8845
imp 8715 8846
all 8847
all 8848
+ 2499 1
= 8850 1520
imp 8851 89
all 8852
imp 8853 89
= 8319 0
imp 8854 8855
= 7392 1160
imp 8857 89
all 8858
imp 8859 89
+ 2491 112
= 8861 2661
= 169 7797
imp 8863 89
all 8864
imp 8865 89
imp 8866 422
all 8867
all 8868
s 7573
* 8870 5
s 8871
= 1121 8872
imp 8873 89
all 8874
imp 8875 89
* 1 8872
+ 8877 535
= 17 8878
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 8876 8883
imp 8884 89
imp 8885 89
imp 8869 8886
imp 8887 89
imp 8888 89
imp 383 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
all 8895
imp 8896 89
= 349 8762
imp 8898 89
all 8899
imp 8900 89
+ 8767 127
= 17 8902
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
imp 8901 8907
imp 8908 89
imp 8909 89
imp 8759 8910
imp 8911 89
imp 8912 89
imp 383 8913
imp 8914 89
imp 8915 89
all 8916
imp 8917 89
imp 8918 89
all 8919
imp 8920 89
+ 1159 1254
* 59 8922
= 8923 17
imp 8924 89
imp 1221 8925
imp 8926 89
imp 8927 89
imp 8921 8928
imp 8929 89
imp 8930 89
imp 8897 8931
imp 8932 89
imp 8933 89
imp 8862 8934
imp 8935 89
imp 8936 89
all 8937
imp 8938 89
imp 8939 89
all 8940
imp 8941 89
imp 8942 89
all 8943
imp 8944 89
imp 8945 89
all 8946
imp 8947 89
imp 8860 8948
imp 8949 89
imp 8856 8950
imp 8951 89
imp 8321 8952
imp 1221 8953
imp 2696 8954
imp 5499 8955
imp 6014 8956
all 8957
all 8958
all 8959
+ 2669 1
= 8961 1160
imp 8962 89
all 8963
imp 8964 89
imp 8965 1103
= 7551 1123
imp 8967 89
all 8968
imp 8969 89
+ 2661 112
= 8971 2824
= 169 7900
imp 8973 89
all 8974
imp 8975 89
imp 8976 422
all 8977
all 8978
s 7686
* 8980 5
s 8981
= 1121 8982
imp 8983 89
all 8984
imp 8985 89
* 1 8982
+ 8987 535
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
imp 383 8999
imp 9000 89
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
all 9005
imp 9006 89
= 349 8872
imp 9008 89
all 9009
imp 9010 89
+ 8877 127
= 17 9012
imp 9013 89
all 9014
imp 9015 89
imp 9016 89
imp 9011 9017
imp 9018 89
imp 9019 89
imp 8869 9020
imp 9021 89
imp 9022 89
imp 383 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
all 9029
imp 9030 89
imp 9031 1227
imp 9032 89
imp 9033 89
imp 9007 9034
imp 9035 89
imp 9036 89
imp 8972 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
all 9046
imp 9047 89
imp 9048 89
all 9049
imp 9050 89
imp 8970 9051
imp 9052 89
imp 8966 9053
imp 9054 89
imp 1326 9055
imp 1221 9056
imp 2859 9057
imp 6153 9058
imp 8514 9059
all 9060
all 9061
all 9062
all 9063
= 1252 1123
+ 2832 1
= 9066 667
imp 9067 89
all 9068
imp 9069 89
imp 9070 1103
= 1105 2491
imp 9072 89
all 9073
imp 9074 89
= 1110 6118
s 7789
= 169 9077
imp 9078 89
all 9079
imp 9080 89
imp 9081 422
all 9082
all 9083
s 7797
* 9085 5
s 9086
= 1121 9087
imp 9088 89
all 9089
imp 9090 89
* 1 9087
+ 9092 535
= 17 9093
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
imp 9091 9098
imp 9099 89
imp 9100 89
imp 9084 9101
imp 9102 89
imp 9103 89
imp 383 9104
imp 9105 89
imp 9106 89
all 9107
imp 9108 89
imp 9109 89
all 9110
imp 9111 89
imp 9112 1230
imp 9113 89
imp 9114 89
imp 9076 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9075 9129
imp 9130 89
imp 9071 9131
imp 9132 89
imp 1326 9133
imp 1221 9134
imp 1324 9135
imp 8652 9136
imp 9065 9137
all 9138
all 9139
all 9140
all 9141
all 9142
spec 1599 1097 2311
spec 9143 923 9144
spec 9064 1870 9145
spec 8960 713 9146
spec 8849 8353 9147
spec 8713 1195 9148
spec 8550 8350 9149
= 8448 1
+ 923 535
s 9152
+ 1097 667
s 9154
= 9155 193
refl 9153
law 9157
subst 9156 9152 674 2311 9158
+ 535 667
+ 51 9160
+ 51 9161
= 1 9155
= 9155 1
+ 9161 51
+ 667 674
+ 51 9166
+ 9167 51
= 9168 1
+ 9160 51
+ 51 9170
+ 9166 51
+ 51 9172
= 9173 231
= 9172 1
+ 51 667
+ 535 9176
+ 667 231
+ 51 1105
= 9178 9179
+ 674 8
+ 5 2575
= 9181 9182
all 9183
spec 34 535 2311
spec 9184 51 9185
spec 9180 667 9186
+ 667 51
+ 535 9188
+ 674 51
+ 667 9190
= 9191 1105
+ 1 674
= 2575 9193
spec 15 667 2311
spec 9194 51 9195
refl 9189
law 9197
subst 9192 9188 9176 9196 9198
+ 9166 1
+ 667 2575
= 9200 9201
+ 674 5
+ 9203 1
= 9204 9181
all 9205
spec 23 535 2311
spec 9206 667 9207
spec 9202 51 9208
subst 9175 9189 9177 9199 9209
subst 9175 9177 9161 9187 9210
refl 9171
law 9212
subst 9174 9170 9161 9211 9213
+ 9167 1
+ 51 9200
= 9215 9216
spec 3817 9160 3818
spec 9217 51 9218
subst 9169 9171 9162 9214 9219
s 9161
= 1 9168
+ 9161 0
s 9223
+ 9167 0
s 9225
= 9226 193
add0 9161
law 9228
refl 9224
law 9230
subst 9227 9223 9161 9229 9231
addS 9161 0
law 9233
subst 9169 9224 9221 9232 9234
refl 9165
law 9236
subst 9222 9165 9221 9235 9237
= 9154 1
+ 9176 535
+ 51 674
+ 9241 667
= 9242 1
+ 51 5238
+ 51 8286
= 9245 231
spec 9194 535 9195
refl 9244
law 9248
subst 9246 5238 9160 9247 9249
+ 9241 1
+ 51 2575
= 9251 9252
spec 3817 667 3818
spec 9253 535 9254
subst 9243 9244 9161 9250 9255
+ 1 667
= 9154 9257
= 1097 1
= 1 9190
= 9190 1
+ 667 0
s 9262
+ 674 0
s 9264
= 9265 193
add0 667
law 9267
refl 9263
law 9269
subst 9266 9262 667 9268 9270
addS 667 0
law 9272
subst 9261 9263 923 9271 9273
refl 9188
law 9275
subst 9260 9188 923 9274 9276
subst 9259 9188 9176 9196 9277
refl 9152
law 9279
subst 9258 923 9176 9278 9280
subst 9239 9240 9161 9256 9281
subst 9156 9152 9161 9282 9158
subst 9164 9221 9165 9238 9283
subst 9164 9165 9162 9220 9284
subst 9163 9153 9162 9285 9158
+ 9176 3809
+ 9241 9176
= 9288 1
+ 667 3809
+ 51 9290
+ 674 9176
+ 51 9292
= 9293 231
= 9292 1
+ 674 231
= 9296 9252
+ 840 8
+ 5 2747
= 9298 9299
all 9300
spec 34 667 2311
spec 9301 51 9302
spec 9297 535 9303
subst 9295 9244 9161 9250 9304
refl 9291
law 9306
subst 9294 9290 9161 9305 9307
spec 9253 3809 9254
subst 9289 9291 9162 9308 9309
+ 9176 713
+ 9241 923
= 9312 9251
= 923 1
= 1105 9257
spec 15 535 2311
spec 9315 51 9316
= 1 9188
= 9188 1
= 9263 193
add0 535
law 9321
refl 3064
law 9323
subst 9320 3063 535 9322 9324
addS 535 0
law 9326
subst 9319 3064 713 9325 9327
refl 3051
law 9329
subst 9318 3051 713 9328 9330
subst 9314 3051 3809 9317 9331
refl 9311
law 9333
subst 9313 713 3809 9332 9334
+ 1 923
= 8448 9336
refl 8446
law 9338
subst 9337 923 9176 9278 9339
subst 9151 9311 9287 9335 9340
subst 9151 9287 9162 9310 9341
subst 9151 9162 9153 9286 9342
subst 9151 9153 1097 9159 9343
mp 8447 9150 9344
= 815 1622
imp 9346 89
all 9347
imp 9348 89
+ 1627 112
= 17 9350
imp 9351 89
all 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 9357 89
imp 1620 9358
imp 9359 89
imp 9360 89
imp 383 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
* 1520 112
s 9370
+ 9371 1
= 9372 1772
imp 9373 89
all 9374
imp 9375 89
+ 1777 9370
= 17 9377
imp 9378 89
all 9379
imp 9380 89
imp 9381 89
imp 9376 9382
imp 9383 89
imp 9384 89
imp 1769 9385
imp 9386 89
imp 9387 89
imp 383 9388
imp 9389 89
imp 9390 89
all 9391
imp 9392 89
imp 9393 89
all 9394
imp 9395 89
imp 9369 9396
spec 963 674 2311
spec 9397 17 9398
mp 1418 9399 2311
mp 8445 9345 9400
* 1391 112
s 9402
+ 9403 1
= 9404 1494
imp 9405 89
all 9406
imp 9407 89
+ 1499 9402
= 17 9409
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 9408 9414
imp 9415 89
imp 9416 89
imp 1491 9417
imp 9418 89
imp 9419 89
imp 383 9420
imp 9421 89
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
all 9426
imp 9427 89
imp 7089 9428
spec 963 667 2311
spec 9429 5 9430
mp 1442 9431 2311
mp 8418 9401 9432
* 1262 112
s 9434
+ 9435 1
= 9436 1530
imp 9437 89
all 9438
imp 9439 89
+ 1535 9434
= 17 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9440 9446
imp 9447 89
imp 9448 89
imp 1527 9449
imp 9450 89
imp 9451 89
imp 383 9452
imp 9453 89
imp 9454 89
all 9455
imp 9456 89
imp 9457 89
all 9458
imp 9459 89
imp 7543 9460
spec 963 535 2311
spec 9461 1 9462
mp 7041 9463 2311
mp 8391 9433 9464
* 8353 1195
* 9466 1798
= 9467 1
* 5 8350
* 9469 127
* 923 9470
* 1195 1
* 9472 112
* 713 9473
+ 9471 9474
* 17 1195
* 9476 535
* 1097 9477
* 8353 5
* 9479 127
* 923 9480
+ 9478 9481
= 9482 1
* 923 17
* 713 17
+ 9484 9485
* 1097 112
* 923 112
+ 9487 9488
= 9489 5014
= 1 840
= 1 9154
subst 9492 9152 674 2311 9280
refl 674
law 9494
subst 9491 674 9152 9493 9495
= 9489 1
+ 7161 7183
+ 17 9498
+ 17 9499
* 9153 17
* 9155 112
= 1 9502
= 9502 1
* 9162 17
+ 51 9167
* 9506 112
= 9507 1
* 9161 17
+ 5134 9509
* 9167 112
+ 3985 9511
= 9512 1
+ 17 9509
+ 112 9511
= 9515 113
= 9511 1
* 9160 17
+ 5134 9518
* 9166 112
+ 3985 9520
= 9521 1
+ 17 9518
+ 112 9520
= 9524 113
= 9520 1
+ 3226 3709
+ 7171 8159
= 9528 1
+ 7161 3709
* 112 667
+ 9531 8159
+ 9531 1
= 9532 9533
refl 9530
law 9535
subst 9534 3709 7183 8164 9536
+ 1 8159
= 9528 9538
refl 9527
law 9540
subst 9539 3226 7161 7177 9541
subst 9529 9530 9498 9537 9542
* 9166 1
+ 7149 7148
= 9544 9545
* 9203 1
+ 7148 59
= 9547 9548
all 9549
spec 80 535 2311
spec 9550 667 9551
spec 9546 17 9552
subst 9526 9527 9498 9543 9553
refl 9523
law 9555
subst 9525 9518 9498 9554 9556
+ 1 9520
= 9521 9558
refl 9519
law 9560
subst 9559 5134 17 5165 9561
subst 9522 9523 9499 9557 9562
* 9167 1
+ 55 9544
= 9564 9565
spec 4009 9160 4010
spec 9566 17 9567
subst 9517 9519 9499 9563 9568
refl 9514
law 9570
subst 9516 9509 9499 9569 9571
+ 1 9511
= 9512 9573
refl 9510
law 9575
subst 9574 5134 17 5165 9576
subst 9513 9514 9500 9572 9577
* 9506 1
+ 55 9564
= 9579 9580
spec 4009 9161 4010
spec 9581 17 9582
subst 9508 9510 9500 9578 9583
= 9502 4796
refl 9501
law 9586
subst 9585 9153 9162 9285 9587
subst 9504 9505 9500 9584 9588
subst 9503 9501 9500 9589 9587
+ 17 7183
+ 17 7161
+ 9591 9592
* 112 674
+ 112 9594
+ 112 9531
+ 9595 9596
= 9597 1
+ 7183 9592
+ 17 9599
+ 9594 9596
+ 112 9601
= 9602 113
= 9601 1
+ 7183 7161
+ 17 9605
+ 9594 9531
+ 112 9607
= 9608 113
+ 9594 1
+ 1 9594
= 9610 9611
spec 15 7183 2311
spec 9612 7161 9613
refl 9606
law 9615
subst 9609 9605 9498 9614 9616
+ 9594 113
+ 112 9610
= 9618 9619
* 127 840
+ 9621 8
+ 9621 1
+ 5 9623
= 9622 9624
all 9625
spec 34 7183 2311
spec 9626 17 9627
spec 9620 7161 9628
subst 9604 9606 9499 9617 9629
refl 9600
law 9631
subst 9603 9599 9499 9630 9632
+ 9595 1
= 9634 9619
+ 5017 1
= 9636 5127
all 9637
spec 23 17 2311
spec 9638 7183 9639
spec 9635 9592 9640
subst 9598 9600 9500 9633 9641
+ 9591 9485
+ 9595 9488
= 9644 9634
= 9488 1
* 3809 17
* 9176 112
= 9648 1
+ 5134 3226
+ 3985 7171
= 9651 1
+ 17 3226
+ 112 7171
= 9654 113
refl 9653
law 9656
subst 9655 3226 7161 7177 9657
+ 1 7171
= 9651 9659
refl 9650
law 9661
subst 9660 5134 17 5165 9662
subst 9652 9653 9592 9658 9663
* 9176 1
+ 55 7149
= 9665 9666
spec 4009 535 4010
spec 9667 17 9668
subst 9649 9650 9592 9664 9669
= 9488 4796
refl 9485
law 9672
subst 9671 713 3809 9332 9673
subst 9646 9647 9592 9670 9674
refl 9643
law 9676
subst 9645 9485 9592 9675 9677
+ 1 9488
= 9489 9679
= 9487 1
* 9176 17
* 9241 112
= 9683 1
+ 5134 3709
+ 3985 8159
= 9686 1
+ 17 3709
+ 112 8159
= 9689 113
refl 9688
law 9691
subst 9690 3709 7183 8164 9692
= 9686 9538
refl 9685
law 9695
subst 9694 5134 17 5165 9696
subst 9687 9688 9591 9693 9697
* 9241 1
+ 55 7148
= 9699 9700
spec 4009 667 4010
spec 9701 17 9702
subst 9684 9685 9591 9698 9703
= 9487 4796
refl 9484
law 9706
subst 9705 923 9176 9278 9707
subst 9681 9682 9591 9704 9708
refl 9486
law 9710
subst 9680 9484 9591 9709 9711
subst 9497 9643 9593 9678 9712
subst 9497 9593 9500 9642 9713
subst 9497 9500 9501 9590 9714
subst 9490 9152 674 9496 9715
* 1097 1
+ 9717 9481
= 9718 9489
= 1 9477
+ 667 713
= 9721 674
+ 674 923
= 9723 840
* 70 535
= 9725 112
imp 8500 9726
imp 1418 9727
imp 7259 9728
imp 9724 9729
imp 7292 9730
+ 840 1097
= 9732 873
= 2084 127
imp 8603 9734
imp 2391 9735
imp 7384 9736
imp 9733 9737
imp 7358 9738
all 9739
+ 873 1297
= 9741 1111
imp 8739 2451
imp 1187 9743
imp 1150 9744
imp 9742 9745
imp 7493 9746
all 9747
all 9748
imp 1221 1223
imp 2629 9750
imp 2934 9751
imp 3365 9752
imp 7654 9753
all 9754
all 9755
all 9756
imp 7668 1103
imp 7737 1227
imp 9759 89
imp 9760 89
imp 7713 9761
imp 9762 89
imp 9763 89
imp 7677 9764
imp 9765 89
imp 9766 89
all 9767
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
imp 7675 9778
imp 9779 89
imp 9758 9780
imp 9781 89
imp 2788 1327
imp 3477 9783
imp 3442 9784
imp 9782 9785
all 9786
all 9787
all 9788
all 9789
= 7776 667
imp 9791 89
all 9792
imp 9793 89
imp 9794 1103
= 1105 1151
imp 9796 89
all 9797
imp 9798 89
= 1110 3443
imp 7824 1230
imp 9801 89
imp 9802 89
imp 9800 9803
imp 9804 89
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
all 9812
imp 9813 89
imp 9814 89
all 9815
imp 9816 89
imp 9799 9817
imp 9818 89
imp 9795 9819
imp 9820 89
= 1252 1122
imp 3598 1328
imp 9822 9823
imp 9821 9824
all 9825
all 9826
all 9827
all 9828
all 9829
spec 1337 674 2311
spec 9830 667 9831
spec 9790 127 9832
spec 9757 713 9833
spec 9749 17 9834
spec 9740 5 9835
spec 9731 8350 9836
mp 3389 9837 2311
= 9723 1
subst 9492 9152 9161 9282 9280
= 9723 2575
refl 9721
law 9842
subst 9841 713 3809 9332 9843
subst 9839 9290 9161 9305 9844
subst 9839 9161 9152 9840 9845
subst 9839 9152 674 2311 9846
mp 9722 9838 9847
mp 1418 9848 2311
mp 1442 9849 2311
mp 8391 9850 9464
refl 9470
law 9852
subst 9720 9470 17 9851 9853
* 923 1
+ 9487 9855
= 9856 9489
= 1 9480
= 9152 674
imp 3393 2443
imp 2696 2455
imp 9861 89
imp 9862 89
imp 2934 9863
imp 9864 89
imp 9865 89
imp 3395 9866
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
imp 2745 9880
imp 9881 89
imp 9860 9882
imp 9883 89
imp 3505 1103
imp 2859 1227
imp 9886 89
imp 9887 89
imp 3477 9888
imp 9889 89
imp 9890 89
imp 3511 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 3510 9905
imp 9906 89
imp 9885 9907
imp 9908 89
= 9154 840
* 8501 127
= 9911 112
imp 7543 9912
imp 8445 9913
imp 7259 9914
imp 9910 9915
imp 9909 9916
= 3553 1262
imp 9918 89
all 9919
imp 9920 89
imp 9921 7261
= 3432 1111
imp 9923 89
all 9924
imp 9925 89
= 8616 1122
imp 8676 7268
imp 9928 89
imp 9929 89
imp 3598 9930
imp 9931 89
imp 9932 89
imp 9927 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9926 9947
imp 9948 89
imp 9922 9949
imp 9950 89
+ 1297 674
= 9952 873
= 1443 127
imp 7089 9954
imp 2340 9955
imp 7384 9956
imp 9953 9957
imp 9951 9958
all 9959
= 7392 1391
imp 9961 89
all 9962
imp 9963 89
imp 9964 7297
= 3553 1254
imp 9966 89
all 9967
imp 9968 89
= 8751 1151
imp 8811 7334
imp 9971 89
imp 9972 89
imp 7439 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
imp 9969 9990
imp 9991 89
imp 9965 9992
imp 9993 89
+ 1262 840
= 9995 1111
imp 9369 2085
imp 2526 9997
imp 1150 9998
imp 9996 9999
imp 9994 10000
all 10001
all 10002
= 7551 1520
imp 10004 89
all 10005
imp 10006 89
imp 10007 7397
= 7392 1159
imp 10009 89
all 10010
imp 10011 89
= 8861 1113
imp 8921 7469
imp 10014 89
imp 10015 89
imp 7600 10016
imp 10017 89
imp 10018 89
imp 10013 10019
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
imp 10012 10033
imp 10034 89
imp 10008 10035
imp 10036 89
imp 1221 2451
imp 2696 10038
imp 2934 10039
imp 3395 10040
imp 10037 10041
all 10042
all 10043
all 10044
= 7664 1160
imp 10046 89
all 10047
imp 10048 89
imp 10049 1103
= 7551 1122
imp 10051 89
all 10052
imp 10053 89
= 8971 2754
imp 7713 9034
imp 10056 89
imp 10057 89
imp 10055 10058
imp 10059 89
imp 10060 89
all 10061
imp 10062 89
imp 10063 89
all 10064
imp 10065 89
imp 10066 89
all 10067
imp 10068 89
imp 10069 89
all 10070
imp 10071 89
imp 10054 10072
imp 10073 89
imp 10050 10074
imp 10075 89
imp 2859 1327
imp 3477 10077
imp 3511 10078
imp 10076 10079
all 10080
all 10081
all 10082
all 10083
spec 9830 923 9831
spec 10084 112 10085
spec 10045 535 10086
spec 10003 17 10087
spec 9960 1195 10088
spec 9917 1 10089
mp 9884 10090 2311
mp 9859 10091 2311
mp 1418 10092 2311
mp 8418 10093 9432
mp 7041 10094 2311
refl 9473
law 10096
subst 9858 9473 17 10095 10097
subst 9857 17 9473 10098 9711
subst 9719 17 9470 9854 10099
subst 9483 9486 8353 9716 10100
* 1 5044
* 112 535
* 5 10103
* 1 10104
* 535 667
* 112 10106
* 5 10107
* 1 10108
* 5 9531
* 1 10110
* 5 127
* 1 10112
* 127 535
* 5 10114
* 1 10115
* 127 10106
* 5 10117
* 1 10118
* 127 667
* 5 10120
* 1 10121
+ 10119 10122
+ 10116 10123
+ 10113 10124
+ 10111 10125
+ 10109 10126
+ 10105 10127
+ 10102 10128
= 1 9482
+ 10109 10111
+ 10105 10131
+ 10102 10132
+ 10125 10133
* 17 10106
* 5 10135
* 667 674
* 535 10137
* 17 10138
* 5 10139
* 535 674
* 17 10141
* 5 10142
+ 10140 10143
+ 10136 10144
+ 7162 10145
* 5 5712
* 17 10120
* 5 10148
* 127 10137
* 17 10150
* 5 10151
* 127 674
* 17 10153
* 5 10154
+ 10152 10155
+ 10149 10156
+ 10147 10157
+ 10146 10158
= 10159 1
+ 10111 10124
+ 10109 10161
+ 10105 10162
+ 10102 10163
+ 10113 10164
+ 10155 10145
+ 10152 10166
+ 10149 10167
+ 10147 10168
+ 7162 10169
= 10170 1
+ 10113 10163
+ 10102 10172
+ 7162 10168
+ 10147 10174
+ 10147 1
= 10175 10176
= 10174 1
+ 10113 10162
+ 10105 10179
+ 7162 10167
+ 10149 10181
+ 10149 1
= 10182 10183
= 10181 1
+ 10113 10161
+ 10109 10186
+ 7162 10166
+ 10152 10188
+ 10152 1
= 10189 10190
+ 10155 1
+ 7162 10192
+ 7162 1
+ 10155 10194
= 10193 10195
* 17 9531
+ 10197 8
+ 10197 1
+ 5 10199
= 10198 10200
all 10201
spec 34 10113 2311
spec 10202 10111 10203
spec 10196 10124 10204
refl 10187
law 10206
subst 10191 10186 10126 10205 10207
+ 7162 10190
+ 10152 10194
= 10209 10210
spec 10202 10109 10203
spec 10211 10161 10212
subst 10185 10187 10127 10208 10213
refl 10180
law 10215
subst 10184 10179 10127 10214 10216
+ 7162 10183
+ 10149 10194
= 10218 10219
spec 10202 10105 10203
spec 10220 10162 10221
subst 10178 10180 10128 10217 10222
refl 10173
law 10224
subst 10177 10172 10128 10223 10225
+ 7162 10176
+ 10147 10194
= 10227 10228
spec 10202 10102 10203
spec 10229 10163 10230
subst 10171 10173 10129 10226 10231
+ 10124 10133
+ 10113 10233
+ 10145 10158
+ 7162 10235
= 10236 10194
= 10235 1
+ 10111 10123
+ 10109 10239
+ 10105 10240
+ 10102 10241
+ 10116 10242
+ 10155 10144
+ 10152 10244
+ 10149 10245
+ 10147 10246
+ 10136 10247
= 10248 1
+ 10116 10241
+ 10102 10250
+ 10136 10246
+ 10147 10252
= 10253 10176
= 10252 1
+ 10116 10240
+ 10105 10256
+ 10136 10245
+ 10149 10258
= 10259 10183
= 10258 1
+ 10116 10239
+ 10109 10262
+ 10136 10244
+ 10152 10264
= 10265 10190
+ 10136 10192
+ 10136 1
+ 10155 10268
= 10267 10269
* 112 10137
* 17 10271
+ 10272 8
+ 10272 1
+ 5 10274
= 10273 10275
all 10276
spec 34 10116 2311
spec 10277 10111 10278
spec 10270 10123 10279
refl 10263
law 10281
subst 10266 10262 10161 10280 10282
+ 10136 10190
+ 10152 10268
= 10284 10285
spec 10277 10109 10278
spec 10286 10239 10287
subst 10261 10263 10162 10283 10288
refl 10257
law 10290
subst 10260 10256 10162 10289 10291
+ 10136 10183
+ 10149 10268
= 10293 10294
spec 10277 10105 10278
spec 10295 10240 10296
subst 10255 10257 10163 10292 10297
refl 10251
law 10299
subst 10254 10250 10163 10298 10300
+ 10136 10176
+ 10147 10268
= 10302 10303
spec 10277 10102 10278
spec 10304 10241 10305
subst 10249 10251 10164 10301 10306
+ 10123 10133
+ 10116 10308
+ 10144 10158
+ 10136 10310
= 10311 10268
= 10310 1
+ 10111 10122
+ 10109 10314
+ 10105 10315
+ 10102 10316
+ 10119 10317
+ 10155 10143
+ 10152 10319
+ 10149 10320
+ 10147 10321
+ 10140 10322
= 10323 1
+ 10119 10316
+ 10102 10325
+ 10140 10321
+ 10147 10327
= 10328 10176
= 10327 1
+ 10119 10315
+ 10105 10331
+ 10140 10320
+ 10149 10333
= 10334 10183
= 10333 1
+ 10119 10314
+ 10109 10337
+ 10140 10319
+ 10152 10339
= 10340 10190
+ 10140 10192
+ 10140 1
+ 10155 10343
= 10342 10344
* 674 840
* 667 10346
* 112 10347
* 17 10348
+ 10349 8
+ 10349 1
+ 5 10351
= 10350 10352
all 10353
spec 34 10119 2311
spec 10354 10111 10355
spec 10345 10122 10356
refl 10338
law 10358
subst 10341 10337 10239 10357 10359
+ 10140 10190
+ 10152 10343
= 10361 10362
spec 10354 10109 10355
spec 10363 10314 10364
subst 10336 10338 10240 10360 10365
refl 10332
law 10367
subst 10335 10331 10240 10366 10368
+ 10140 10183
+ 10149 10343
= 10370 10371
spec 10354 10105 10355
spec 10372 10315 10373
subst 10330 10332 10241 10369 10374
refl 10326
law 10376
subst 10329 10325 10241 10375 10377
+ 10140 10176
+ 10147 10343
= 10379 10380
spec 10354 10102 10355
spec 10381 10316 10382
subst 10324 10326 10242 10378 10383
+ 10122 10133
+ 10119 10385
+ 10143 10158
+ 10140 10387
= 10388 10343
= 10387 1
+ 10122 10132
+ 10102 10391
+ 10143 10157
+ 10147 10393
= 10394 10176
= 10393 1
+ 10122 10131
+ 10105 10397
+ 10143 10156
+ 10149 10399
= 10400 10183
= 10399 1
+ 10122 10111
+ 10109 10403
+ 10143 10155
+ 10152 10405
= 10406 10190
+ 10143 1
+ 1 10143
= 10408 10409
spec 15 10122 2311
spec 10410 10111 10411
refl 10404
law 10413
subst 10407 10403 10314 10412 10414
+ 10143 10190
+ 10152 10408
= 10416 10417
* 667 840
* 112 10419
* 17 10420
+ 10421 8
+ 10421 1
+ 5 10423
= 10422 10424
all 10425
spec 34 10122 2311
spec 10426 10109 10427
spec 10418 10111 10428
subst 10402 10404 10315 10415 10429
refl 10398
law 10431
subst 10401 10397 10315 10430 10432
+ 10143 10183
+ 10149 10408
= 10434 10435
spec 10426 10105 10427
spec 10436 10131 10437
subst 10396 10398 10316 10433 10438
refl 10392
law 10440
subst 10395 10391 10316 10439 10441
+ 10143 10176
+ 10147 10408
= 10443 10444
spec 10426 10102 10427
spec 10445 10132 10446
subst 10390 10392 10317 10442 10447
refl 10386
law 10449
subst 10389 10385 10317 10448 10450
+ 10144 1
+ 10140 10408
= 10452 10453
+ 10349 5
+ 10455 1
= 10456 10350
all 10457
spec 23 10119 2311
spec 10458 10122 10459
spec 10454 10133 10460
subst 10313 10386 10318 10451 10461
subst 10313 10318 10242 10384 10462
refl 10309
law 10464
subst 10312 10308 10242 10463 10465
+ 10145 1
+ 10136 10452
= 10467 10468
+ 10272 5
+ 10470 1
= 10471 10273
all 10472
spec 23 10116 2311
spec 10473 10123 10474
spec 10469 10133 10475
subst 10238 10309 10243 10466 10476
subst 10238 10243 10164 10307 10477
refl 10234
law 10479
subst 10237 10233 10164 10478 10480
+ 10146 1
+ 7162 10467
= 10482 10483
+ 10197 5
+ 10485 1
= 10486 10198
all 10487
spec 23 10113 2311
spec 10488 10124 10489
spec 10484 10133 10490
subst 10160 10234 10165 10481 10491
subst 10160 10165 10129 10232 10492
+ 10125 9474
+ 10146 9481
= 10495 10482
= 9481 1
+ 10102 10111
* 3809 10498
+ 10147 10155
* 9176 10500
= 10501 1
+ 10105 10109
+ 10498 10503
+ 10149 10152
+ 10500 10505
= 10506 1
+ 10111 10503
+ 10102 10508
+ 10155 10505
+ 10147 10510
= 10511 10176
= 10510 1
+ 10111 10109
+ 10105 10514
+ 10155 10152
+ 10149 10516
= 10517 10183
+ 1 10155
= 10192 10519
spec 15 10111 2311
spec 10520 10109 10521
refl 10515
law 10523
subst 10518 10514 10131 10522 10524
+ 10155 10183
+ 10149 10192
= 10526 10527
* 535 840
* 112 10529
* 17 10530
+ 10531 8
+ 10531 1
+ 5 10533
= 10532 10534
all 10535
spec 34 10111 2311
spec 10536 10105 10537
spec 10528 10109 10538
subst 10513 10515 10132 10525 10539
refl 10509
law 10541
subst 10512 10508 10132 10540 10542
+ 10500 1
+ 10147 10192
= 10544 10545
* 17 10103
+ 10547 5
+ 10548 1
+ 10547 8
= 10549 10550
all 10551
spec 23 10102 2311
spec 10552 10111 10553
spec 10546 10503 10554
subst 10507 10509 10133 10543 10555
* 51 10498
* 535 10498
+ 10557 10558
* 51 10500
* 667 10500
+ 10560 10561
= 10562 1
+ 10498 10558
+ 10500 10561
= 10565 10544
= 10561 1
* 535 10102
* 535 10111
+ 10568 10569
* 667 10147
* 667 10155
+ 10571 10572
= 10573 1
+ 10105 10569
+ 10149 10572
= 10576 10183
= 10572 1
* 535 10110
* 1 10579
* 667 10154
* 5 10581
= 10582 59
= 10581 1
* 535 9531
* 5 10585
* 667 10153
* 17 10587
= 10588 70
= 10587 1
* 10103 667
* 10120 1
* 127 7149
= 10592 10593
* 3213 1
* 535 59
= 10595 10596
all 10597
spec 86 112 2311
spec 10598 535 10599
spec 10594 667 10600
* 535 112
* 10602 667
* 667 127
* 10604 674
= 10605 8148
spec 7175 112 7176
refl 10603
law 10608
subst 10606 10602 10103 10607 10609
= 1 10605
* 10604 1
* 667 3426
= 10612 10613
spec 7208 112 7209
spec 10614 667 10615
subst 10611 10603 10585 10616 10609
subst 10590 10603 10591 10610 10617
subst 10590 10591 10107 10601 10618
refl 10586
law 10620
subst 10589 10585 10107 10619 10621
* 7181 9531
spec 7186 9531 7192
* 3213 9531
* 3709 10153
* 1 10153
= 10626 10627
refl 10625
law 10629
subst 10628 3213 7181 7197 10630
= 1 10626
spec 7204 9531 7210
subst 10632 10625 10579 10633 10630
subst 10584 10625 10623 10631 10634
subst 10584 10623 10586 10624 10635
subst 10584 10586 10108 10622 10636
refl 10580
law 10638
subst 10583 10579 10108 10637 10639
* 4821 10110
* 8168 1
* 5 7149
= 10642 10643
spec 86 1 2311
spec 85 535 10645
spec 10644 10110 10646
* 4189 10110
* 4415 10154
* 1 10154
= 10649 10650
spec 7175 1 7176
refl 10648
law 10653
subst 10651 4189 4821 10652 10654
= 1 10649
* 4415 1
* 667 59
= 10657 10658
spec 7208 1 7209
spec 10659 10110 10660
subst 10656 10648 10569 10661 10654
subst 10578 10648 10641 10655 10662
subst 10578 10641 10580 10647 10663
subst 10578 10580 10109 10640 10664
refl 10575
law 10666
subst 10577 10569 10109 10665 10667
+ 1 10572
= 10573 10669
= 10571 1
* 535 5044
* 1 10672
* 667 5712
* 5 10674
= 10675 59
= 10674 1
* 5 10602
* 17 10604
= 10679 70
refl 10678
law 10681
subst 10680 10602 10103 10607 10682
* 7181 112
spec 7186 112 7192
* 3213 112
* 3709 127
= 10687 4014
refl 10686
law 10689
subst 10688 3213 7181 7197 10690
= 1 10687
spec 7204 112 7210
subst 10692 10686 10672 10693 10690
subst 10677 10686 10684 10691 10694
subst 10677 10684 10678 10685 10695
subst 10677 10678 10104 10683 10696
refl 10673
law 10698
subst 10676 10672 10104 10697 10699
* 4821 5044
spec 10644 5044 10646
* 4189 5044
* 4415 5712
* 1 5712
= 10704 10705
refl 10703
law 10707
subst 10706 4189 4821 10652 10708
= 1 10704
spec 10659 5044 10660
subst 10710 10703 10568 10711 10708
subst 10671 10703 10701 10709 10712
subst 10671 10701 10673 10702 10713
subst 10671 10673 10105 10700 10714
refl 10570
law 10716
subst 10670 10568 10105 10715 10717
subst 10574 10575 10503 10668 10718
* 667 10176
+ 10571 7149
= 10720 10721
* 674 8
+ 4442 7148
= 10723 10724
all 10725
spec 74 535 2311
spec 10726 10102 10727
spec 10722 10111 10728
subst 10567 10570 10503 10719 10729
refl 10564
law 10731
subst 10566 10558 10503 10730 10732
+ 1 10561
= 10562 10734
= 10560 1
* 51 10102
* 51 10111
+ 10737 10738
* 51 10147
* 51 10155
+ 10740 10741
= 10742 1
+ 10102 10738
+ 10147 10741
= 10745 10176
spec 56 10111 2311
refl 10744
law 10748
subst 10746 10738 10111 10747 10749
+ 1 10741
= 10742 10751
spec 56 10102 2311
refl 10739
law 10754
subst 10752 10737 10102 10753 10755
subst 10743 10744 10498 10750 10756
* 51 10176
+ 10740 55
= 10758 10759
* 51 8
+ 369 55
= 10761 10762
all 10763
spec 74 51 2311
spec 10764 10102 10765
spec 10760 10111 10766
subst 10736 10739 10498 10757 10767
refl 10559
law 10769
subst 10735 10557 10498 10768 10770
subst 10563 10564 10504 10733 10771
spec 9667 10498 9668
subst 10502 10559 10504 10772 10773
subst 10502 10504 10133 10556 10774
* 3809 9473
* 9176 9480
= 10777 9665
= 9480 1
* 1 8168
+ 64 10780
* 10781 112
* 5 8170
+ 7166 10783
* 10784 127
= 10785 1
* 64 112
* 10780 112
+ 10787 10788
* 7166 127
* 10783 127
+ 10790 10791
= 10792 1
+ 10102 10788
+ 10147 10791
= 10795 10176
= 10791 1
* 8168 112
* 1 10798
* 8170 127
* 5 10800
= 10801 59
= 10800 1
* 5 7171
* 674 127
* 17 10805
= 10806 70
spec 8162 112 8163
refl 10804
law 10809
subst 10807 7171 9531 10808 10810
spec 8173 112 8174
subst 10803 10804 10110 10811 10812
refl 10799
law 10814
subst 10802 10798 10110 10813 10815
* 10783 1
* 5 8171
= 10817 10818
spec 85 8168 10645
spec 10819 112 10820
subst 10797 10799 10111 10816 10821
refl 10794
law 10823
subst 10796 10788 10111 10822 10824
+ 1 10791
= 10792 10826
* 7166 1
* 5 70
= 10828 10829
spec 85 5 10645
spec 10830 112 10831
refl 10789
law 10833
subst 10827 10787 10102 10832 10834
subst 10793 10794 10498 10825 10835
* 10784 1
+ 10828 10817
= 10837 10838
+ 5038 5
* 10840 1
+ 7224 59
= 10841 10842
all 10843
spec 80 64 2311
spec 10844 10780 10845
spec 10839 112 10846
subst 10786 10789 10498 10836 10847
= 9480 4014
= 9479 1
+ 5 8168
* 10851 1
+ 17 8170
* 10853 5
= 10854 1
+ 59 10642
* 8170 5
+ 69 10857
= 10858 1
+ 64 10642
+ 7166 10857
+ 7166 1
= 10861 10862
= 10857 1
* 5 7174
* 5 674
* 17 10866
= 10867 1
* 64 667
spec 10830 667 10831
* 69 674
= 10871 8148
= 70 4318
spec 66 5 2311
spec 10873 1 10874
refl 2084
law 10876
subst 10872 59 64 10875 10877
= 1 10871
spec 7190 1 7191
spec 84 667 10880
subst 10879 2084 10865 10881 10877
subst 10868 2084 10869 10878 10882
subst 10868 10869 10780 10870 10883
* 17 4442
= 10885 70
spec 8162 1 8163
refl 10643
law 10888
subst 10886 7149 7174 10887 10889
spec 8173 1 8174
subst 10864 10643 10865 10890 10891
subst 10864 10865 10780 10884 10892
refl 10860
law 10894
subst 10863 10642 10780 10893 10895
+ 1 10857
= 10858 10897
refl 10856
law 10899
subst 10898 59 64 10875 10900
subst 10859 10860 10781 10896 10901
* 10853 1
+ 70 8171
= 10903 10904
spec 5768 8168 5769
spec 10905 1 10906
subst 10855 10856 10781 10902 10907
= 9479 64
= 8353 1
* 9176 5
* 9241 17
= 10912 1
+ 369 4415
+ 5134 8177
= 10915 1
+ 5 4415
+ 17 8177
= 10918 25
refl 10917
law 10920
subst 10919 4415 8168 8180 10921
+ 1 8177
= 10915 10923
spec 56 5 2311
refl 10914
law 10926
subst 10924 369 5 10925 10927
subst 10916 10917 10851 10922 10928
spec 9701 5 9702
subst 10913 10914 10851 10929 10930
= 8353 4318
refl 1195
law 10933
subst 10932 923 9176 9278 10934
subst 10910 10911 10851 10931 10935
refl 9472
law 10937
subst 10909 1195 10851 10936 10938
subst 10850 10852 10781 10908 10939
subst 10849 9472 10781 10940 10097
subst 10779 10782 10498 10848 10941
refl 10776
law 10943
subst 10778 9473 10498 10942 10944
* 1 9480
= 9481 10946
refl 9474
law 10948
subst 10947 713 3809 9332 10949
subst 10497 10776 10499 10945 10950
subst 10497 10499 10133 10775 10951
refl 10494
law 10953
subst 10496 9474 10133 10952 10954
+ 1 9481
= 9482 10956
= 9478 1
+ 10113 10116
* 9176 10959
+ 7162 10136
* 9241 10961
= 10962 1
+ 10959 10123
+ 10961 1
+ 7162 10268
= 10965 10966
spec 10488 10116 10489
spec 10967 10123 10968
* 51 10959
* 667 10959
+ 10970 10971
* 51 10961
* 674 10961
+ 10973 10974
= 10975 1
+ 10959 10971
+ 10961 10974
= 10978 10965
= 10974 1
+ 10122 10119
spec 10410 10119 10411
* 667 10113
* 667 10116
+ 10983 10984
* 674 7162
* 674 10136
+ 10986 10987
= 10988 1
+ 10122 10984
+ 10143 10987
= 10991 10408
= 10987 1
* 667 10115
* 1 10994
* 674 10135
* 5 10996
= 10997 59
= 10996 1
* 667 10114
* 5 11000
* 674 10106
* 17 11002
= 11003 70
= 11002 1
* 127 4405
* 535 4432
= 11007 4189
spec 8162 535 8163
refl 11006
law 11010
subst 11008 4405 10106 11009 11011
* 10120 535
* 10141 1
* 535 7148
= 11014 11015
all 10659
spec 86 127 2311
spec 11017 667 11018
spec 11016 535 11019
* 10604 535
* 674 535
* 11022 667
= 11023 7174
spec 8162 127 8163
refl 11021
law 11026
subst 11024 10604 10120 11025 11027
= 1 11023
* 11022 1
* 674 4189
= 11030 11031
spec 8191 127 8192
spec 11032 535 11033
subst 11029 11021 11000 11034 11027
subst 11005 11021 11013 11028 11035
subst 11005 11013 11006 11020 11036
subst 11005 11006 10117 11012 11037
refl 11001
law 11039
subst 11004 11000 10117 11038 11040
* 8168 10114
spec 8173 10114 8174
* 4415 10114
* 8177 10106
* 1 10106
= 11045 11046
refl 11044
law 11048
subst 11047 4415 8168 8180 11049
= 1 11045
spec 8187 10114 8193
subst 11051 11044 10994 11052 11049
subst 10999 11044 11042 11050 11053
subst 10999 11042 11001 11043 11054
subst 10999 11001 10118 11041 11055
refl 10995
law 11057
subst 10998 10994 10118 11056 11058
* 7174 10115
* 10866 1
* 5 7148
= 11061 11062
spec 85 667 10645
spec 11063 10115 11064
* 7149 10115
* 4442 10135
* 1 10135
= 11067 11068
refl 11066
law 11070
subst 11069 7149 7174 10887 11071
= 1 11067
spec 8191 1 8192
spec 7207 10115 11074
subst 11073 11066 10984 11075 11071
subst 10993 11066 11060 11072 11076
subst 10993 11060 10995 11065 11077
subst 10993 10995 10119 11059 11078
refl 10990
law 11080
subst 10992 10984 10119 11079 11081
+ 1 10987
= 10988 11083
= 10986 1
* 667 10112
* 1 11086
* 674 7161
* 5 11088
= 11089 59
= 11088 1
* 5 10604
* 17 11022
= 11093 70
refl 11092
law 11095
subst 11094 10604 10120 11025 11096
* 8168 127
spec 8173 127 8174
* 4415 127
* 8177 535
= 11101 4821
refl 11100
law 11103
subst 11102 4415 8168 8180 11104
= 1 11101
spec 8187 127 8193
subst 11106 11100 11086 11107 11104
subst 11091 11100 11098 11105 11108
subst 11091 11098 11092 11099 11109
subst 11091 11092 10121 11097 11110
refl 11087
law 11112
subst 11090 11086 10121 11111 11113
* 7174 10112
spec 11063 10112 11064
* 7149 10112
* 4442 7161
* 1 7161
= 11118 11119
refl 11117
law 11121
subst 11120 7149 7174 10887 11122
= 1 11118
spec 7207 10112 11074
subst 11124 11117 10983 11125 11122
subst 11085 11117 11115 11123 11126
subst 11085 11115 11087 11116 11127
subst 11085 11087 10122 11114 11128
refl 10985
law 11130
subst 11084 10983 10122 11129 11131
subst 10989 10990 10981 11082 11132
* 674 10194
+ 10986 7148
= 11134 11135
* 840 8
* 840 1
+ 4469 11138
= 11137 11139
all 11140
spec 74 667 2311
spec 11141 10113 11142
spec 11136 10116 11143
subst 10980 10985 10981 11133 11144
subst 10980 10981 10123 10982 11145
refl 10977
law 11147
subst 10979 10971 10123 11146 11148
+ 1 10974
= 10975 11150
= 10973 1
* 51 10113
* 51 10116
+ 11153 11154
* 51 7162
* 51 10136
+ 11156 11157
= 11158 1
+ 10113 11154
+ 7162 11157
= 11161 10194
spec 56 10116 2311
refl 11160
law 11164
subst 11162 11154 10116 11163 11165
+ 1 11157
= 11158 11167
spec 56 10113 2311
refl 11155
law 11170
subst 11168 11153 10113 11169 11171
subst 11159 11160 10959 11166 11172
* 51 10194
+ 11156 55
= 11174 11175
spec 10764 10113 10765
spec 11176 10116 11177
subst 11152 11155 10959 11173 11178
refl 10972
law 11180
subst 11151 10970 10959 11179 11181
subst 10976 10977 10964 11149 11182
spec 9701 10959 9702
subst 10963 10972 10964 11183 11184
subst 10963 10964 10125 10969 11185
* 9176 9470
* 9241 9477
= 11188 9699
= 9477 1
* 1 7181
+ 64 11191
* 11192 127
+ 7166 8144
* 11194 535
= 11195 1
* 64 127
* 11191 127
+ 11197 11198
* 8144 535
+ 7223 11200
= 11201 1
+ 10113 11198
+ 7162 11200
= 11204 10194
= 11200 1
* 7181 127
* 1 11207
* 7183 535
* 5 11209
= 11210 59
= 11209 1
* 5 4367
* 17 4405
= 11214 70
spec 7175 127 7176
refl 11213
law 11217
subst 11215 4367 10114 11216 11218
spec 7186 127 7192
subst 11212 11213 10115 11219 11220
refl 11208
law 11222
subst 11211 11207 10115 11221 11223
* 8144 1
* 5 7184
= 11225 11226
spec 85 7181 10645
spec 11227 127 11228
subst 11206 11208 10116 11224 11229
refl 11203
law 11231
subst 11205 11198 10116 11230 11232
+ 1 11200
= 11201 11234
spec 10830 127 10831
refl 11199
law 11237
subst 11235 11197 10113 11236 11238
subst 11202 11203 10959 11233 11239
* 11194 1
+ 10828 11225
= 11241 11242
spec 10844 11191 10845
spec 11243 127 11244
subst 11196 11199 10959 11240 11245
= 9477 4821
= 9476 1
+ 1 4821
* 5 11249
* 17 10851
= 11251 1
* 5 4821
+ 59 11253
* 17 8168
+ 69 11255
= 11256 1
+ 64 11253
+ 7166 11255
= 11259 10862
= 11255 1
* 64 535
spec 10830 535 10831
= 7153 7174
refl 1443
law 11265
subst 11264 59 64 10875 11266
= 1 7153
spec 84 535 10880
subst 11268 1443 11253 11269 11266
subst 11261 1443 11262 11267 11270
subst 11261 11262 11191 11263 11271
refl 11258
law 11273
subst 11260 11253 11191 11272 11274
+ 1 11255
= 11256 11276
refl 11254
law 11278
subst 11277 59 64 10875 11279
subst 11257 11258 11192 11275 11280
spec 5753 1 5754
spec 72 4821 11282
subst 11252 11254 11192 11281 11283
= 9476 70
= 1195 1
* 3809 1
= 10911 1
+ 55 4189
= 10914 1
+ 1 4189
= 10917 8
refl 11291
law 11293
subst 11292 4189 4821 10652 11294
+ 1 4415
= 10914 11296
spec 56 1 2311
refl 11289
law 11299
subst 11297 55 1 11298 11300
subst 11290 11291 11249 11295 11301
spec 9667 1 9668
subst 11288 11289 11249 11302 11303
= 1195 64
refl 8350
law 11306
subst 11305 713 3809 9332 11307
subst 11286 11287 11249 11304 11308
refl 9469
law 11310
subst 11285 8350 11249 11309 11311
subst 11248 11250 11192 11284 11312
subst 11247 9469 11192 11313 9853
subst 11190 11193 10959 11246 11314
refl 11187
law 11316
subst 11189 9470 10959 11315 11317
* 1 9477
= 9478 11319
refl 9471
law 11321
subst 11320 923 9176 9278 11322
subst 10958 11187 10960 11318 11323
subst 10958 10960 10125 11186 11324
refl 9475
law 11326
subst 10957 9471 10125 11325 11327
subst 9483 10494 10134 10955 11328
subst 9483 10134 10129 10493 11329
subst 10130 9475 10129 11330 11327
* 5 10106
* 1 11332
+ 11333 10780
+ 11191 11334
+ 64 11335
+ 112 127
* 11336 11337
* 17 10137
* 5 11339
+ 11340 10783
+ 8144 11341
+ 7166 11342
+ 127 535
* 11343 11344
= 11345 1
+ 10102 10113
+ 11347 10163
+ 10147 7162
+ 11349 10168
= 11350 1
+ 11349 1
= 11352 10228
spec 10552 10113 10553
spec 11353 10163 11354
subst 11351 10173 10129 10226 11355
* 64 11337
* 11335 11337
+ 11357 11358
* 7166 11344
* 11342 11344
+ 11360 11361
= 11362 1
+ 11347 11358
+ 11349 11361
= 11365 11352
= 11361 1
+ 10105 10116
+ 11368 10240
+ 10149 10136
+ 11370 10245
= 11371 1
+ 11370 1
= 11373 10294
* 112 10141
* 17 11375
+ 11376 5
+ 11377 1
+ 11376 8
= 11378 11379
all 11380
spec 23 10105 2311
spec 11381 10116 11382
spec 11374 10240 11383
subst 11372 10257 10163 10292 11384
* 11191 11337
* 11334 11337
+ 11386 11387
* 8144 11344
* 11341 11344
+ 11389 11390
= 11391 1
+ 11368 11387
+ 11370 11390
= 11394 11373
= 11390 1
+ 10109 10119
+ 11397 10314
+ 10152 10140
+ 11399 10319
= 11400 1
+ 11399 1
= 11402 10362
* 535 10346
* 112 11404
* 17 11405
+ 11406 5
+ 11407 1
+ 11406 8
= 11408 11409
all 11410
spec 23 10109 2311
spec 11411 10119 11412
spec 11403 10314 11413
subst 11401 10338 10240 10360 11414
* 11333 11337
* 10780 11337
+ 11416 11417
* 11340 11344
* 10783 11344
+ 11419 11420
= 11421 1
+ 11397 11417
+ 11399 11420
= 11424 11402
= 11420 1
* 10780 127
+ 10788 11427
* 10783 535
+ 10791 11429
= 11430 1
+ 10111 11427
+ 10155 11429
= 11433 10192
= 11429 1
* 1 11098
* 8170 535
* 5 11437
= 11438 59
= 11437 1
subst 11440 11092 10121 11097 11099
refl 11436
law 11442
subst 11439 11098 10121 11441 11443
spec 10819 127 10820
subst 11435 11436 10122 11444 11445
refl 11432
law 11447
subst 11434 11427 10122 11446 11448
+ 1 11429
= 11430 11450
refl 11428
law 11452
subst 11451 10788 10111 10822 11453
subst 11431 11432 10314 11449 11454
* 10783 128
+ 10791 10817
= 11456 11457
* 112 840
* 17 11459
* 11460 8
* 11460 5
* 11460 1
+ 11462 11463
= 11461 11464
all 11465
spec 74 10780 2311
spec 11466 112 11467
spec 11458 127 11468
subst 11426 11428 10314 11455 11469
refl 11423
law 11471
subst 11425 11417 10314 11470 11472
+ 1 11420
= 11421 11474
= 11419 1
* 11333 112
* 11333 127
+ 11477 11478
* 11340 127
* 11340 535
+ 11480 11481
= 11482 1
+ 10109 11478
+ 10152 11481
= 11485 10190
= 11481 1
* 11332 127
* 1 11488
* 11339 535
* 5 11490
= 11491 59
= 11490 1
* 10106 127
* 5 11494
* 10137 535
* 17 11496
= 11497 70
= 11496 1
* 535 10120
* 667 10141
= 11501 1
* 10114 667
* 10106 1
* 535 7149
= 11504 11505
spec 11017 535 11018
spec 11506 667 11507
* 4367 667
* 4405 674
= 11510 8148
refl 11509
law 11512
subst 11511 4367 10114 11216 11513
= 1 11510
* 4405 1
* 667 4189
= 11516 11517
spec 7208 127 7209
spec 11518 667 11519
subst 11515 11509 11500 11520 11513
subst 11502 11509 11503 11514 11521
subst 11502 11503 10117 11508 11522
* 535 10604
* 667 11022
= 11525 7149
refl 11524
law 11527
subst 11526 10604 10120 11025 11528
* 10137 1
* 667 7148
= 11530 11531
spec 7208 667 7209
spec 11532 127 11533
subst 11499 11524 11500 11529 11534
subst 11499 11500 10117 11523 11535
refl 11495
law 11537
subst 11498 11494 10117 11536 11538
* 11339 1
* 17 11530
= 11540 11541
spec 7190 10106 7191
spec 11542 127 11543
subst 11493 11495 10118 11539 11544
refl 11489
law 11546
subst 11492 11488 10118 11545 11547
* 11340 1
* 5 11540
= 11549 11550
spec 85 11332 10645
spec 11551 127 11552
subst 11487 11489 10119 11548 11553
refl 11484
law 11555
subst 11486 11478 10119 11554 11556
+ 1 11481
= 11482 11558
= 11480 1
* 11332 112
* 1 11561
* 11339 127
* 5 11563
= 11564 59
= 11563 1
* 10106 112
* 5 11567
* 10137 127
* 17 11569
= 11570 70
= 11569 1
* 535 7171
* 667 10805
= 11574 7149
refl 11573
law 11576
subst 11575 7171 9531 10808 11577
spec 11532 112 11533
subst 11572 11573 10585 11578 11579
subst 11572 10585 10107 10619 11580
refl 11568
law 11582
subst 11571 11567 10107 11581 11583
spec 11542 112 11543
subst 11566 11568 10108 11584 11585
refl 11562
law 11587
subst 11565 11561 10108 11586 11588
spec 11551 112 11552
subst 11560 11562 10109 11589 11590
refl 11479
law 11592
subst 11559 11477 10109 11591 11593
subst 11483 11484 11397 11557 11594
* 11340 128
+ 11480 11549
= 11596 11597
* 112 10346
* 17 11599
* 11600 8
* 11600 5
* 11600 1
+ 11602 11603
= 11601 11604
all 11605
spec 74 11333 2311
spec 11606 112 11607
spec 11598 127 11608
subst 11476 11479 11397 11595 11609
refl 11418
law 11611
subst 11475 11416 11397 11610 11612
subst 11422 11423 11398 11473 11613
* 11341 1
+ 11549 10817
= 11615 11616
+ 11600 5
* 11618 1
+ 11603 59
= 11619 11620
all 11621
spec 80 11333 2311
spec 11622 10780 11623
spec 11617 11337 11624
subst 11396 11418 11398 11614 11625
subst 11396 11398 10240 11415 11626
refl 11393
law 11628
subst 11395 11387 10240 11627 11629
+ 1 11390
= 11391 11631
= 11389 1
* 11191 112
+ 11634 11198
* 8144 127
+ 11636 11200
= 11637 1
+ 10105 11198
+ 10149 11200
= 11640 10183
refl 11639
law 11642
subst 11641 11198 10116 11230 11643
= 11637 11234
= 11636 1
* 1 10684
* 7183 127
* 5 11648
= 11649 59
= 11648 1
subst 11651 10678 10104 10683 10685
refl 11647
law 11653
subst 11650 10684 10104 11652 11654
spec 11227 112 11228
subst 11646 11647 10105 11655 11656
refl 11635
law 11658
subst 11645 11634 10105 11657 11659
subst 11638 11639 11368 11644 11660
* 8144 128
+ 11636 11225
= 11662 11663
* 17 9594
* 11665 8
* 11665 5
* 11665 1
+ 11667 11668
= 11666 11669
all 11670
spec 74 11191 2311
spec 11671 112 11672
spec 11664 127 11673
subst 11633 11635 11368 11661 11674
refl 11388
law 11676
subst 11632 11386 11368 11675 11677
subst 11392 11393 11369 11630 11678
* 11342 1
+ 11225 11615
= 11680 11681
+ 11665 5
* 11683 1
+ 11668 59
= 11684 11685
all 11686
spec 80 11191 2311
spec 11687 11334 11688
spec 11682 11337 11689
subst 11367 11388 11369 11679 11690
subst 11367 11369 10163 11385 11691
refl 11364
law 11693
subst 11366 11358 10163 11692 11694
+ 1 11361
= 11362 11696
= 11360 1
+ 10787 11197
+ 10790 7223
= 11700 1
+ 10102 11197
+ 10147 7223
= 11703 10176
refl 11702
law 11705
subst 11704 11197 10113 11236 11706
+ 1 7223
= 11700 11708
refl 11699
law 11710
subst 11709 10787 10102 10832 11711
subst 11701 11702 11347 11707 11712
* 7166 128
+ 10790 10828
= 11714 11715
* 5038 8
* 5038 5
+ 11718 7224
= 11717 11719
all 11720
spec 74 64 2311
spec 11721 112 11722
spec 11716 127 11723
subst 11698 11699 11347 11713 11724
refl 11359
law 11726
subst 11697 11357 11347 11725 11727
subst 11363 11364 11348 11695 11728
* 11343 1
+ 10828 11680
= 11730 11731
spec 10844 11335 10845
spec 11732 11337 11733
subst 11346 11359 11348 11729 11734
subst 11346 11348 10129 11356 11735
* 11336 1870
* 11343 1798
= 11738 11730
spec 3057 112 3058
refl 11737
law 11741
subst 11739 1870 11337 11740 11742
* 1 1798
= 9467 11744
= 9466 1
* 10851 11249
* 10853 10851
= 11748 1
+ 11192 11334
+ 11194 1
+ 8144 1
+ 7166 11752
= 11751 11753
+ 10840 1
+ 5038 8
= 11755 11756
all 11757
spec 23 64 2311
spec 11758 11191 11759
spec 11754 11334 11760
* 8168 11249
+ 11250 11762
* 8170 10851
+ 11251 11764
= 11765 1
+ 11192 11762
+ 11194 11764
= 11768 11751
= 11764 1
+ 10780 11333
+ 10783 1
+ 1 10783
= 11772 11773
spec 15 10780 2311
spec 11774 11333 11775
* 8168 4821
+ 10642 11777
* 8170 8168
+ 10857 11779
= 11780 1
+ 10780 11777
+ 10783 11779
= 11783 11772
= 11779 1
* 5 11046
* 5 10137
* 17 11787
= 11788 1
* 64 10106
spec 10830 10106 10831
* 59 10106
* 69 10137
* 1 10137
= 11793 11794
refl 11792
law 11796
subst 11795 59 64 10875 11797
= 1 11793
spec 84 10106 10880
subst 11799 11792 11786 11800 11797
subst 11789 11792 11790 11798 11801
subst 11789 11790 11333 11791 11802
* 667 4821
* 5 11804
* 674 8168
* 17 11806
= 11807 70
= 11806 1
* 1 4405
* 5 4432
= 11811 59
refl 11810
law 11813
subst 11812 4405 10106 11009 11814
* 7174 535
spec 11063 535 11064
* 7149 535
* 4442 667
= 11819 7174
refl 11818
law 11821
subst 11820 7149 7174 10887 11822
= 1 11819
spec 7207 535 11074
subst 11824 11818 11804 11825 11822
subst 11809 11818 11816 11823 11826
subst 11809 11816 11810 11817 11827
subst 11809 11810 11046 11815 11828
refl 11805
law 11830
subst 11808 11804 11046 11829 11831
spec 8173 4821 8174
subst 11785 11805 11786 11832 11833
subst 11785 11786 11333 11803 11834
refl 11782
law 11836
subst 11784 11777 11333 11835 11837
+ 1 11779
= 11780 11839
refl 11778
law 11841
subst 11840 10642 10780 10893 11842
subst 11781 11782 11771 11838 11843
* 8170 8
+ 10857 8171
= 11845 11846
* 11459 8
* 11459 5
* 11459 1
+ 11849 11850
= 11848 11851
all 11852
spec 74 8168 2311
spec 11853 1 11854
spec 11847 4821 11855
subst 11770 11778 11771 11844 11856
subst 11770 11771 11334 11776 11857
refl 11767
law 11859
subst 11769 11762 11334 11858 11860
+ 1 11764
= 11765 11862
refl 11763
law 11864
subst 11863 11250 11192 11284 11865
subst 11766 11767 11750 11861 11866
spec 10905 11249 10906
subst 11749 11763 11750 11867 11868
subst 11749 11750 11336 11761 11869
* 10851 8350
* 10853 1195
= 11872 10903
refl 11871
law 11874
subst 11873 8350 11249 11309 11875
* 1 1195
= 9466 11877
refl 8351
law 11879
subst 11878 1195 10851 10936 11880
subst 11746 11871 11747 11876 11881
subst 11746 11747 11336 11870 11882
refl 8352
law 11884
subst 11745 8351 11336 11883 11885
subst 9468 11737 11338 11743 11886
subst 9468 11338 10129 11736 11887
subst 9468 10129 9475 11331 11888
subst 9468 9475 8353 10101 11889
mp 8354 9465 11890
mp 8349 2311 11891
intro 11892
gen 11893
mp 7043 7044 11894
intro 11895
dne 11896
mp 8316 2311 11897
intro 11898
gen 11899
mp 7043 7044 11900
intro 11901
dne 11902
mp 8283 2311 11903
intro 11904
gen 11905
mp 7043 7044 11906
intro 11907
dne 11908
intro 11909
intro 11910
intro 11911
gen 11912
gen 11913
gen 11914
gen 11915
gen 11916
mp 1836 8258 11917
intro 11918
spec 181 667 2311
= 2737 5
imp 11921 89
all 11922
imp 11923 89
imp 3791 11924
imp 2821 11925
= 3432 17
imp 11927 89
all 11928
imp 11929 89
= 3432 5
imp 11931 89
all 11932
imp 11933 89
imp 108 11934
imp 11930 11935
all 11936
spec 125 923 2311
spec 11937 535 11938
spec 11926 667 11939
mp 1102 11940 2311
spec 1107 112 2311
mp 1253 11942 2311
intro 11943
mp 1109 11941 11944
mp 6908 11920 11945
intro 11946
dne 11947
intro 11948
mp 1104 2311 11949
+ 840 667
= 11951 873
imp 7543 2452
imp 11953 89
imp 11954 89
imp 2391 11955
imp 11956 89
imp 11957 89
imp 2605 11958
imp 11959 89
imp 11960 89
imp 11952 11961
imp 11962 89
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
spec 1245 112 2311
+ 674 535
= 11974 840
= 1098 1622
imp 11976 89
all 11977
imp 11978 89
+ 1627 674
= 17 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11979 11985
imp 11986 89
imp 11987 89
imp 1620 11988
imp 11989 89
imp 11990 89
imp 383 11991
imp 11992 89
imp 11993 89
all 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 9734 89
imp 7041 12000
imp 12001 89
imp 12002 89
imp 1671 12003
imp 12004 89
imp 12005 89
imp 11999 12006
imp 12007 89
imp 12008 89
imp 11975 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
spec 11970 17 2311
+ 667 127
= 12019 674
= 2434 1393
imp 12021 89
all 12022
imp 12023 89
+ 1398 667
= 17 12025
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 12024 12030
imp 12031 89
imp 12032 89
imp 1390 12033
imp 12034 89
imp 12035 89
imp 383 12036
imp 12037 89
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
all 12042
imp 12043 89
imp 9726 89
imp 7118 12045
imp 12046 89
imp 12047 89
imp 1289 12048
imp 12049 89
imp 12050 89
imp 12044 12051
imp 12052 89
imp 12053 89
imp 12020 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
spec 12015 5 2311
spec 12057 1 2311
mp 1253 2311 2311
mp 1289 2311 2311
mp 1324 2311 2311
mp 1221 2311 2311
mp 1326 12065 2311
intro 12066
mp 1346 12064 12067
intro 12068
mp 1349 12063 12069
intro 12070
mp 1352 12062 12071
intro 12072
mp 1355 12061 12073
intro 12074
mp 12059 12060 12075
intro 12076
mp 12017 12018 12077
intro 12078
mp 11972 11973 12079
intro 12080
intro 12081
mp 1248 11950 12082
intro 12083
intro 12084
intro 12085
intro 12086
intro 12087
intro 12088
gen 12089
gen 12090
gen 12091
gen 12092
gen 12093
gen 12094
gen 12095
mp 1600 11919 12096
intro 12097
= 5013 2149
= 5234 3189
* 923 127
= 12101 3146
* 1097 535
= 12103 3159
* 1297 667
* 535 1097
= 12105 12106
* 12105 193
* 12106 193
= 12108 12109
* 1262 674
* 12111 193
* 667 1297
* 12113 193
= 12112 12114
= 12111 12113
imp 12115 12116
* 1391 840
* 12118 193
= 12119 221
= 12118 5
imp 12120 12121
all 12122
spec 229 12105 2311
spec 12123 12106 12124
spec 12117 1 12125
* 12111 1
* 12113 1
= 12127 12128
* 12111 291
= 12130 1
* 1297 7153
* 12106 69
* 1262 7155
= 12134 1
= 8392 1
* 9479 535
* 8362 17
* 12138 667
= 12139 1
+ 7162 10143
* 12113 291
= 1 12142
= 12142 1
+ 535 10141
* 12145 7166
+ 667 10419
* 12147 5038
= 12148 1
* 10141 7166
+ 7167 12150
* 10419 5038
+ 7168 12152
= 12153 1
+ 7162 12150
+ 10197 12152
= 12156 10199
= 12152 1
* 535 10783
* 667 11460
= 12160 1
* 535 8170
* 5 12162
* 667 11459
* 17 12164
= 12165 70
= 12164 1
* 7161 674
* 9531 1
* 112 7149
= 12169 12170
* 2211 1
* 127 59
= 12172 12173
all 12174
spec 86 17 2311
spec 12175 535 12176
spec 12171 674 12177
* 3226 674
* 7171 840
* 1 840
= 12180 12181
refl 12179
law 12183
subst 12182 3226 7161 7177 12184
= 1 12180
* 7171 1
* 667 446
= 12187 12188
spec 7208 17 7209
spec 12189 674 12190
subst 12186 12179 12162 12191 12184
subst 12167 12179 12168 12185 12192
subst 12167 12168 10142 12178 12193
refl 12163
law 12195
subst 12166 12162 10142 12194 12196
* 7181 8170
spec 7186 8170 7192
* 3213 8170
* 3709 11459
* 1 11459
= 12201 12202
refl 12200
law 12204
subst 12203 3213 7181 7197 12205
= 1 12201
spec 7204 8170 7210
subst 12207 12200 12159 12208 12205
subst 12161 12200 12198 12206 12209
subst 12161 12198 12163 12199 12210
subst 12161 12163 10143 12197 12211
* 674 7166
* 535 12213
* 840 5038
* 667 12215
= 12216 7149
= 12215 1
* 5 8177
* 17 4459
= 12220 70
= 11138 12181
spec 66 674 2311
spec 12222 17 12223
refl 12219
law 12225
subst 12221 8177 8170 12224 12226
* 10866 17
* 17 840
* 12229 1
* 17 11138
= 12230 12231
spec 7190 674 7191
spec 12232 17 12233
* 4442 17
* 840 17
* 12236 112
= 12237 4796
spec 12222 5 12223
refl 12235
law 12240
subst 12238 4442 10866 12239 12241
= 1 12237
* 12236 1
* 840 70
= 12244 12245
* 873 5
* 12247 1
* 873 59
= 12248 12249
all 12250
spec 86 674 2311
spec 12251 5 12252
spec 12246 17 12253
subst 12243 12235 12213 12254 12241
subst 12218 12235 12228 12242 12255
subst 12218 12228 12219 12234 12256
subst 12218 12219 10783 12227 12257
refl 12214
law 12259
subst 12217 12213 10783 12258 12260
* 10419 1
* 667 11138
= 12262 12263
spec 7208 674 7209
spec 12264 7166 12265
subst 12158 12214 12159 12261 12266
subst 12158 12159 10143 12212 12267
refl 12155
law 12269
subst 12157 12150 10143 12268 12270
+ 1 12152
= 12153 12272
refl 12151
law 12274
subst 12273 7167 7162 7215 12275
subst 12154 12155 12141 12271 12276
* 12147 1
+ 7149 12262
= 12278 12279
spec 9550 10141 9551
spec 12280 7166 12281
subst 12149 12151 12141 12277 12282
* 12145 69
* 12147 291
= 12285 12278
refl 12284
law 12287
subst 12286 69 7166 7217 12288
* 1 291
= 12142 12290
= 12113 1
* 535 9241
+ 51 840
* 667 12294
= 12295 1
* 535 51
+ 12297 10141
* 667 51
+ 12299 10419
+ 1 10419
= 12300 12301
spec 53 535 2311
refl 12298
law 12304
subst 12302 12297 535 12303 12305
* 667 231
+ 12299 7149
= 12307 12308
spec 10726 51 10727
spec 12309 674 12310
subst 12296 12298 12145 12306 12311
= 12113 7149
= 1297 1
+ 1 840
= 2747 12315
spec 15 674 2311
spec 12316 51 12317
+ 840 51
= 1 12319
= 12319 1
+ 840 0
s 12322
= 12323 193
add0 674
law 12325
refl 9265
law 12327
subst 12324 9264 674 12326 12328
addS 674 0
law 12330
subst 12321 9265 1097 12329 12331
refl 9190
law 12333
subst 12320 9190 1097 12332 12334
subst 12314 9190 9241 12318 12335
refl 12106
law 12337
subst 12313 1097 9241 12336 12338
subst 12292 12293 12145 12312 12339
refl 12133
law 12341
subst 12291 12106 12145 12340 12342
subst 12144 12284 12146 12289 12343
subst 12144 12146 12141 12283 12344
subst 12143 12133 12141 12345 12342
* 10784 535
+ 5038 11460
* 12348 667
= 12349 1
+ 7223 11429
* 5038 667
* 11460 667
+ 12352 12353
= 12354 1
+ 7162 11429
+ 10197 12353
= 12357 10199
= 12353 1
* 11459 667
* 17 12360
= 12361 70
= 12360 1
* 840 667
* 112 12364
= 12365 446
spec 12222 535 12223
refl 11093
law 12368
subst 12366 11022 10141 12367 12369
* 112 11138
= 11850 12371
spec 12175 674 12176
spec 12372 535 12373
subst 12363 11093 10142 12370 12374
refl 11438
law 12376
subst 12362 11437 10142 12375 12377
* 17 11850
= 11463 12379
spec 7190 8170 7191
spec 12380 535 12381
subst 12359 11438 10143 12378 12382
refl 12356
law 12384
subst 12358 11429 10143 12383 12385
+ 1 12353
= 12354 12387
refl 12351
law 12389
subst 12388 7223 7162 7228 12390
subst 12355 12356 12141 12386 12391
* 12348 1
+ 7224 11463
= 12393 12394
+ 5056 5
* 12396 1
* 5056 1
+ 12398 59
= 12397 12399
all 12400
spec 80 7166 2311
spec 12401 10783 12402
spec 12395 535 12403
subst 12350 12351 12141 12392 12404
= 12139 7174
= 12138 1
+ 112 11459
* 12408 17
= 12409 1
* 11459 17
+ 291 12411
= 12412 1
+ 5038 12411
+ 5038 1
= 12414 12415
= 12411 1
* 112 12229
= 12418 1
* 7166 674
spec 7226 674 7227
* 291 840
= 12422 12181
refl 10871
law 12424
subst 12423 69 7166 7217 12425
= 1 12422
* 291 1
* 112 70
= 12428 12429
spec 12175 5 12176
spec 12430 674 12431
subst 12427 10871 10867 12432 12425
subst 12419 10871 12420 12426 12433
subst 12419 12420 10783 12421 12434
* 112 12236
= 12436 446
refl 10885
law 12438
subst 12437 4442 10866 12239 12439
spec 12372 5 12373
subst 12417 10885 10867 12440 12441
subst 12417 10867 10783 12435 12442
refl 10861
law 12444
subst 12416 10857 10783 12443 12445
+ 1 12411
= 12412 12447
refl 10858
law 12449
subst 12448 69 7166 7217 12450
subst 12413 10861 10784 12446 12451
* 12408 1
+ 446 11850
= 12453 12454
* 5017 1
+ 3426 59
= 12456 12457
all 12458
spec 80 17 2311
spec 12459 8170 12460
spec 12455 5 12461
subst 12410 10858 10784 12452 12462
= 12138 4318
= 8362 1
* 12294 112
= 12466 1
+ 3985 4459
= 12468 1
+ 112 4459
= 12470 113
refl 10918
law 12472
subst 12471 8177 8170 12224 12473
+ 1 4459
= 12468 12475
refl 10915
law 12477
subst 12476 5134 17 5165 12478
subst 12469 10918 10853 12474 12479
* 12294 1
+ 55 11138
= 12481 12482
spec 4009 674 4010
spec 12483 17 12484
subst 12467 10915 10853 12480 12485
= 8362 4796
refl 8353
law 12488
subst 12487 1097 9241 12336 12489
subst 12465 10912 10853 12486 12490
refl 9479
law 12492
subst 12464 8353 10853 12491 12493
subst 12407 10854 10784 12463 12494
refl 12137
law 12496
subst 12406 9479 10784 12495 12497
subst 12140 12347 12141 12405 12498
subst 12140 12141 12133 12346 12499
= 1 12139
+ 1097 127
= 12502 1297
imp 8507 7261
imp 2859 7268
imp 12505 89
imp 12506 89
imp 6153 12507
imp 12508 89
imp 12509 89
imp 8514 12510
imp 12511 89
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
all 12522
imp 12523 89
imp 8513 12524
imp 12525 89
imp 12504 12526
imp 12527 89
imp 8609 7297
imp 8676 7334
imp 12530 89
imp 12531 89
imp 8652 12532
imp 12533 89
imp 12534 89
imp 8617 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
all 12544
imp 12545 89
imp 12546 89
all 12547
imp 12548 89
imp 8615 12549
imp 12550 89
imp 12529 12551
imp 12552 89
+ 1297 535
= 12554 1262
* 8362 1
* 12556 667
= 12557 8392
imp 7041 12558
imp 8476 12559
imp 8579 12560
imp 12555 12561
imp 12553 12562
imp 8744 7397
imp 8811 7469
imp 12565 89
imp 12566 89
imp 8787 12567
imp 12568 89
imp 12569 89
imp 8752 12570
imp 12571 89
imp 12572 89
all 12573
imp 12574 89
imp 12575 89
all 12576
imp 12577 89
imp 12578 89
all 12579
imp 12580 89
imp 12581 89
all 12582
imp 12583 89
imp 8750 12584
imp 12585 89
imp 12564 12586
imp 12587 89
+ 1262 667
= 12589 1391
* 1123 840
s 12591
+ 12592 1
= 12593 2671
imp 12594 89
all 12595
imp 12596 89
+ 2676 12591
= 17 12598
imp 12599 89
all 12600
imp 12601 89
imp 12602 89
imp 12597 12603
imp 12604 89
imp 12605 89
imp 2668 12606
imp 12607 89
imp 12608 89
imp 383 12609
imp 12610 89
imp 12611 89
all 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
= 2450 8419
imp 7543 12618
imp 2526 12619
imp 12617 12620
imp 12590 12621
imp 12588 12622
all 12623
imp 8854 7556
imp 8921 7630
imp 12626 89
imp 12627 89
imp 8897 12628
imp 12629 89
imp 12630 89
imp 8862 12631
imp 12632 89
imp 12633 89
all 12634
imp 12635 89
imp 12636 89
all 12637
imp 12638 89
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
all 12643
imp 12644 89
imp 8860 12645
imp 12646 89
imp 12625 12647
imp 12648 89
+ 1391 674
= 12650 1520
imp 2696 7657
imp 5499 12652
imp 12651 12653
imp 12649 12654
all 12655
all 12656
imp 8965 7669
imp 9031 7743
imp 12659 89
imp 12660 89
imp 9007 12661
imp 12662 89
imp 12663 89
imp 8972 12664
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
imp 8970 12678
imp 12679 89
imp 12658 12680
imp 12681 89
imp 2859 7768
imp 6153 12683
imp 8514 12684
imp 12682 12685
all 12686
all 12687
all 12688
= 9066 1123
imp 12690 89
all 12691
imp 12692 89
imp 12693 1103
= 7664 2491
imp 12695 89
all 12696
imp 12697 89
+ 2824 112
= 12699 6118
= 349 8982
imp 12701 89
all 12702
imp 12703 89
+ 8987 127
= 17 12705
imp 12706 89
all 12707
imp 12708 89
imp 12709 89
imp 12704 12710
imp 12711 89
imp 12712 89
imp 8979 12713
imp 12714 89
imp 12715 89
imp 383 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
imp 12721 89
all 12722
imp 12723 89
imp 12724 1227
imp 12725 89
imp 12726 89
imp 9112 12727
imp 12728 89
imp 12729 89
imp 12700 12730
imp 12731 89
imp 12732 89
all 12733
imp 12734 89
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
all 12739
imp 12740 89
imp 12741 89
all 12742
imp 12743 89
imp 12698 12744
imp 12745 89
imp 12694 12746
imp 12747 89
imp 8676 1327
imp 8652 12749
imp 8617 12750
imp 12748 12751
all 12752
all 12753
all 12754
all 12755
+ 6126 1
= 12757 667
imp 12758 89
all 12759
imp 12760 89
imp 12761 1103
= 1105 2661
imp 12763 89
all 12764
imp 12765 89
= 1110 7573
s 7892
= 169 12768
imp 12769 89
all 12770
imp 12771 89
imp 12772 422
all 12773
all 12774
s 7900
* 12776 5
s 12777
= 1121 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 535
= 17 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 12791 89
imp 12775 12792
imp 12793 89
imp 12794 89
imp 383 12795
imp 12796 89
imp 12797 89
all 12798
imp 12799 89
imp 12800 89
all 12801
imp 12802 89
imp 12803 1230
imp 12804 89
imp 12805 89
imp 12767 12806
imp 12807 89
imp 12808 89
all 12809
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
imp 12766 12820
imp 12821 89
imp 12762 12822
imp 12823 89
= 1252 2491
imp 8787 1328
imp 12825 12826
imp 12824 12827
all 12828
all 12829
all 12830
all 12831
all 12832
spec 1337 1297 2311
spec 12833 1097 12834
spec 12756 535 12835
spec 12689 127 12836
spec 12657 8362 12837
spec 12624 8353 12838
spec 12563 5 12839
mp 12528 12840 2311
= 12554 1
s 5555
s 7359
= 12844 193
refl 12843
law 12846
subst 12845 5555 840 2311 12847
+ 127 674
+ 51 12849
= 1 12844
= 12844 1
+ 12849 51
+ 535 840
+ 12854 51
= 12855 1
+ 127 9241
spec 3829 674 3835
+ 127 9190
+ 535 12319
= 12860 2140
refl 12859
law 12862
subst 12861 9190 9241 12318 12863
+ 12854 1
+ 535 2747
= 12865 12866
+ 3934 1
= 12868 3830
all 12869
spec 23 127 2311
spec 12870 674 12871
spec 12867 51 12872
subst 12856 12859 12857 12864 12873
subst 12856 12857 12850 12858 12874
s 12849
= 1 12855
+ 12849 0
s 12878
+ 12854 0
s 12880
= 12881 193
add0 12849
law 12883
refl 12879
law 12885
subst 12882 12878 12849 12884 12886
addS 12849 0
law 12888
subst 12856 12879 12876 12887 12889
refl 12853
law 12891
subst 12877 12853 12876 12890 12892
spec 12316 127 12317
subst 12845 5555 12849 12894 12847
subst 12852 12876 12853 12893 12895
subst 12852 12853 12850 12875 12896
subst 12851 12843 12850 12897 12847
+ 9241 127
+ 12294 535
= 12900 1
+ 51 5555
+ 51 7359
= 12903 231
refl 12902
law 12905
subst 12904 5555 12849 12894 12906
+ 12294 1
+ 51 2747
= 12908 12909
spec 3817 674 3818
spec 12910 127 12911
subst 12901 12902 12850 12907 12912
= 12554 3056
refl 12502
law 12915
subst 12914 1097 9241 12336 12916
subst 12842 12899 12850 12913 12917
subst 12842 12850 12843 12898 12918
subst 12842 12843 1297 12848 12919
mp 12503 12841 12920
= 815 1162
imp 12922 89
all 12923
imp 12924 89
+ 1167 112
= 17 12926
imp 12927 89
all 12928
imp 12929 89
imp 12930 89
imp 12925 12931
imp 12932 89
imp 12933 89
imp 1158 12934
imp 12935 89
imp 12936 89
imp 383 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
all 12943
imp 12944 89
* 1160 112
s 12946
+ 12947 1
= 12948 2501
imp 12949 89
all 12950
imp 12951 89
+ 2506 12946
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 2498 12961
imp 12962 89
imp 12963 89
imp 383 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12945 12972
spec 963 840 2311
spec 12973 112 12974
mp 7259 12975 2311
mp 8476 12921 12976
mp 8445 12977 9400
mp 1929 12978 2311
subst 12501 12137 8362 12979 12497
subst 12136 12137 12133 12500 12980
* 1262 1
= 12134 12982
refl 12132
law 12984
subst 12983 7153 112 8142 12985
subst 12135 8362 12133 12981 12986
* 17 10419
* 5 12988
+ 8144 12989
= 1 12134
* 12294 8144
+ 51 873
* 12993 11665
= 12994 1
* 51 8144
* 840 8144
+ 12996 12997
* 51 11665
* 873 11665
+ 12999 13000
= 13001 1
+ 8144 12997
+ 11665 13000
+ 11665 1
= 13004 13005
= 13000 1
* 840 7183
* 5 13008
* 873 9594
* 17 13010
= 13011 70
= 13010 1
* 17 12364
* 873 674
* 112 13015
= 13016 446
* 873 1
* 1 873
= 13018 13019
spec 66 840 2311
spec 13020 667 13021
refl 13014
law 13023
subst 13017 12364 10419 13022 13024
* 12229 667
* 112 873
* 13027 1
* 112 13018
= 13028 13029
spec 12175 840 12176
spec 13030 667 13031
* 12236 667
* 873 112
* 13034 674
= 13035 8148
spec 13020 17 13021
refl 13033
law 13038
subst 13036 12236 12229 13037 13039
= 1 13035
* 13034 1
* 873 446
= 13042 13043
* 1111 5
* 13045 1
* 1111 59
= 13046 13047
all 13048
spec 86 840 2311
spec 13049 17 13050
spec 13044 667 13051
subst 13041 13033 13008 13052 13039
subst 13013 13033 13026 13040 13053
subst 13013 13026 13014 13032 13054
subst 13013 13014 12988 13025 13055
refl 13009
law 13057
subst 13012 13008 12988 13056 13058
* 5 840
* 13060 7183
* 17 873
* 13062 1
* 17 13018
= 13063 13064
spec 7190 840 7191
spec 13065 7183 13066
* 4469 7183
* 873 17
* 13069 9594
* 1 9594
= 13070 13071
spec 13020 5 13021
refl 13068
law 13074
subst 13072 4469 13060 13073 13075
= 1 13070
* 13069 1
* 873 70
= 13078 13079
spec 13049 5 13050
spec 13080 7183 13081
subst 13077 13068 12997 13082 13075
subst 13007 13068 13061 13076 13083
subst 13007 13061 13009 13067 13084
subst 13007 13009 12989 13059 13085
refl 13003
law 13087
subst 13006 12997 12989 13086 13088
+ 1 13000
= 13001 13090
spec 56 8144 2311
refl 12998
law 13093
subst 13091 12996 8144 13092 13094
subst 13002 13003 12990 13089 13095
* 12993 1
+ 55 13018
= 13097 13098
spec 4009 840 4010
spec 13099 8144 13100
subst 12995 12998 12990 13096 13101
* 12294 7153
* 12993 7155
= 13104 13097
refl 13103
law 13106
subst 13105 7153 8144 8153 13107
* 1 7155
= 12134 13109
= 1262 1
+ 1 873
= 3537 13112
spec 15 840 2311
spec 13113 51 13114
+ 873 51
= 1 13116
= 13116 1
+ 873 0
s 13119
= 13120 193
add0 840
law 13122
refl 12323
law 13124
subst 13121 12322 840 13123 13125
addS 840 0
law 13127
subst 13118 12323 1297 13126 13128
refl 12319
law 13130
subst 13117 12319 1297 13129 13131
subst 13111 12319 12294 13115 13132
subst 13110 1297 12294 13133 12985
subst 12135 13103 12992 13108 13134
subst 12135 12992 12990 13102 13135
subst 12991 12132 12990 13136 12985
* 12147 7166
* 674 873
+ 674 13139
* 13140 5038
= 13141 1
* 10419 7166
+ 8155 13143
* 13139 5038
+ 8156 13145
= 13146 1
+ 8144 13143
+ 11665 13145
= 13149 13005
= 13145 1
* 5 12229
* 667 13152
* 17 13027
* 674 13154
= 13155 1
* 667 12229
* 5 13157
* 674 13027
* 17 13159
= 13160 70
= 13159 1
* 7183 840
* 9594 1
* 112 7148
= 13164 13165
spec 12175 667 12176
spec 13166 840 13167
* 3709 840
* 8159 873
= 13170 13019
refl 13169
law 13172
subst 13171 3709 7183 8164 13173
= 1 13170
* 8159 1
* 674 446
= 13176 13177
spec 8191 17 8192
spec 13178 840 13179
subst 13175 13169 13157 13180 13173
subst 13162 13169 13163 13174 13181
subst 13162 13163 12988 13168 13182
refl 13158
law 13184
subst 13161 13157 12988 13183 13185
* 8168 12229
spec 8173 12229 8174
* 4415 12229
* 8177 13027
* 1 13027
= 13190 13191
refl 13189
law 13193
subst 13192 4415 8168 8180 13194
= 1 13190
spec 8187 12229 8193
subst 13196 13189 13153 13197 13194
subst 13156 13189 13187 13195 13198
subst 13156 13187 13158 13188 13199
subst 13156 13158 12989 13186 13200
* 840 7166
* 667 13202
* 873 5038
* 674 13204
= 13205 7148
= 13204 1
* 5 12236
* 17 13034
= 13209 70
refl 13208
law 13211
subst 13210 12236 12229 13037 13212
* 13060 17
spec 13065 17 13066
* 4469 17
* 13069 112
= 13217 4796
refl 13216
law 13219
subst 13218 4469 13060 13073 13220
= 1 13217
spec 13080 17 13081
subst 13222 13216 13202 13223 13220
subst 13207 13216 13214 13221 13224
subst 13207 13214 13208 13215 13225
subst 13207 13208 13152 13213 13226
refl 13203
law 13228
subst 13206 13202 13152 13227 13229
* 13139 1
* 674 13018
= 13231 13232
spec 8191 840 8192
spec 13233 7166 13234
subst 13151 13203 13153 13230 13235
subst 13151 13153 12989 13201 13236
refl 13148
law 13238
subst 13150 13143 12989 13237 13239
+ 1 13145
= 13146 13241
refl 13144
law 13243
subst 13242 8155 8144 8198 13244
subst 13147 13148 12990 13240 13245
* 13140 1
+ 7148 13231
= 13247 13248
+ 840 5
* 13250 1
+ 11138 59
= 13251 13252
all 13253
spec 80 667 2311
spec 13254 10419 13255
spec 13249 7166 13256
subst 13142 13144 12990 13246 13257
* 12147 69
* 13140 291
= 13260 13247
refl 13259
law 13262
subst 13261 69 7166 7217 13263
= 12130 12290
= 12111 1
* 12294 667
* 12993 674
= 13268 1
* 51 667
+ 13270 12364
* 51 674
+ 13272 13015
= 13273 1
+ 667 12364
+ 674 13015
= 13276 2575
refl 13275
law 13278
subst 13277 12364 10419 13022 13279
+ 1 13015
= 13273 13281
spec 56 667 2311
refl 13271
law 13284
subst 13282 13270 667 13283 13285
subst 13274 13275 12147 13280 13286
spec 13099 667 13100
subst 13269 13271 12147 13287 13288
= 12111 8148
refl 12105
law 13291
subst 13290 1297 12294 13133 13292
subst 13266 13267 12147 13289 13293
* 12105 69
refl 13295
law 13296
subst 13265 12105 12147 13294 13297
subst 12131 13259 13138 13264 13298
subst 12131 13138 12990 13258 13299
subst 12131 12990 12132 13137 13300
subst 12131 12132 12133 12987 13301
subst 12129 69 193 2311 13302
mp 12110 12126 13303
mp 12107 2311 13304
intro 13305
gen 13306
mp 7052 7131 13307
intro 13308
dne 13309
mp 12104 2311 13310
intro 13311
gen 13312
mp 7047 7048 13313
intro 13314
dne 13315
mp 12102 2311 13316
intro 13317
gen 13318
mp 7043 7044 13319
intro 13320
dne 13321
mp 12100 2311 13322
intro 13323
gen 13324
mp 7043 7044 13325
intro 13326
dne 13327
mp 12099 2311 13328
intro 13329
gen 13330
mp 1380 5950 13331
intro 13332
dne 13333
mp 1582 2311 13334
intro 13335
= 721 2149
* 348 0
* 1 243
= 13338 13339
imp 6218 191
imp 1760 13341
= 5295 17
imp 13343 89
all 13344
imp 13345 89
imp 13346 191
= 25 923
imp 13348 89
all 13349
imp 13350 89
= 1252 1262
imp 5325 1350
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
imp 13373 191
imp 13346 13374
all 13375
spec 1375 243 2311
spec 13376 168 13377
spec 13342 1 13378
mp 1477 13379 6659
mp 1579 13380 2311
subst 4921 1 0 13381 4923
= 13338 1
* 0 168
= 1 5914
= 5914 1
+ 51 17
* 0 13387
spec 49 13387 2311
= 5914 48
= 243 1
+ 17 51
spec 5781 51 5782
= 1 5077
= 5077 1
s 6742
= 5084 193
add0 17
law 13398
refl 13396
law 13400
subst 13397 6742 17 13399 13401
addS 17 0
law 13403
subst 13395 13396 168 13402 13404
refl 13392
law 13406
subst 13394 13392 168 13405 13407
subst 13391 13392 13387 13393 13408
refl 13384
law 13410
subst 13390 168 13387 13409 13411
subst 13386 13388 0 13389 13412
subst 13385 13384 0 13413 13411
* 5049 0
mul0 5049
law 13416
* 1 0
= 13338 13418
* 243 0
refl 13420
law 13421
subst 13419 243 5049 5097 13422
subst 13383 13415 0 13417 13423
subst 13383 0 13384 13414 13424
subst 13340 0 1 13382 13425
subst 13337 0 5 6593 13426
mp 1582 2311 13427
intro 13428
mp 5937 13336 13429
intro 13430
dne 13431
intro 13432
intro 13433
gen 13434
gen 13435
gen 13436
gen 13437
mp 1588 12098 13438
intro 13439
mp 1343 2311 2311
intro 13441
intro 13442
mp 1370 2311 13443
intro 13444
dne 13445
mp 1342 13446 2311
intro 13447
intro 13448
gen 13449
gen 13450
gen 13451
mp 1376 13440 13452
intro 13453
mp 1248 2311 2311
intro 13455
intro 13456
mp 1250 2311 13457
intro 13458
dne 13459
mp 1109 13460 11944
= 7158 112
= 7159 127
* 2201 674
= 13464 535
* 4367 840
= 13466 667
* 4405 873
= 13468 1
= 1 674
= 3432 1125
imp 13471 89
all 13472
imp 13473 89
+ 1130 873
= 17 13475
imp 13476 89
all 13477
imp 13478 89
imp 13479 89
imp 13474 13480
imp 13481 89
imp 13482 89
imp 1120 13483
imp 13484 89
imp 13485 89
imp 383 13486
imp 13487 89
imp 13488 89
all 13489
imp 13490 89
imp 13491 89
all 13492
imp 13493 89
= 3553 2763
imp 13495 89
all 13496
imp 13497 89
+ 2768 1111
= 17 13499
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 13498 13504
imp 13505 89
imp 13506 89
imp 2761 13507
imp 13508 89
imp 13509 89
imp 383 13510
imp 13511 89
imp 13512 89
all 13513
imp 13514 89
imp 13515 89
all 13516
imp 13517 89
= 815 2763
imp 13519 89
all 13520
imp 13521 89
+ 2768 112
= 17 13523
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 13522 13528
imp 13529 89
imp 13530 89
imp 2761 13531
imp 13532 89
imp 13533 89
imp 383 13534
imp 13535 89
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
all 13540
imp 13541 89
imp 13542 4764
imp 13518 13543
= 815 3452
imp 13545 89
all 13546
imp 13547 89
+ 3457 112
= 17 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 13556 89
imp 3450 13557
imp 13558 89
imp 13559 89
imp 383 13560
imp 13561 89
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
all 13566
imp 13567 89
imp 13568 104
imp 7328 13569
all 13570
spec 1095 1111 2311
spec 13571 667 13572
spec 13544 17 13573
mp 13494 13574 2311
mp 1150 13575 2311
refl 667
law 13577
subst 13470 667 17 13576 13578
* 4821 873
= 13580 112
= 2737 1162
imp 13582 89
all 13583
imp 13584 89
+ 1167 840
= 17 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13585 13591
imp 13592 89
imp 13593 89
imp 1158 13594
imp 13595 89
imp 13596 89
imp 383 13597
imp 13598 89
imp 13599 89
all 13600
imp 13601 89
imp 13602 89
all 13603
imp 13604 89
= 815 1125
imp 13606 89
all 13607
imp 13608 89
+ 1130 112
= 17 13610
imp 13611 89
all 13612
imp 13613 89
imp 13614 89
imp 13609 13615
imp 13616 89
imp 13617 89
imp 1120 13618
imp 13619 89
imp 13620 89
imp 383 13621
imp 13622 89
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
all 13627
imp 13628 89
imp 13629 3761
imp 13494 13630
imp 13542 104
imp 2788 13632
all 13633
spec 1095 873 2311
spec 13634 535 13635
spec 13631 5 13636
mp 13605 13637 2311
mp 1187 13638 2311
refl 535
law 13640
subst 4216 535 5 13639 13641
* 70 873
= 13643 112
= 1098 1393
imp 13645 89
all 13646
imp 13647 89
+ 1398 674
= 17 13649
imp 13650 89
all 13651
imp 13652 89
imp 13653 89
imp 13648 13654
imp 13655 89
imp 13656 89
imp 1390 13657
imp 13658 89
imp 13659 89
imp 383 13660
imp 13661 89
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
all 13666
imp 13667 89
= 2737 1622
imp 13669 89
all 13670
imp 13671 89
+ 1627 840
= 17 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 89
imp 1620 13681
imp 13682 89
imp 13683 89
imp 383 13684
imp 13685 89
imp 13686 89
all 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
imp 9369 4650
imp 13692 13693
imp 12945 104
imp 1187 13695
all 13696
spec 1095 674 2311
spec 13697 127 13698
spec 13694 1 13699
mp 13668 13700 2311
imp 666 422
all 13702
all 13703
s 1580
= 349 13705
imp 13706 89
all 13707
imp 13708 89
* 1 13705
+ 13710 127
= 17 13711
imp 13712 89
all 13713
imp 13714 89
imp 13715 89
imp 13709 13716
imp 13717 89
imp 13718 89
imp 13704 13719
imp 13720 89
imp 13721 89
imp 383 13722
imp 13723 89
imp 13724 89
all 13725
imp 13726 89
imp 13727 89
all 13728
imp 13729 89
+ 873 674
= 1110 13731
= 3760 12315
= 127 840
imp 13733 13734
spec 4759 674 4760
spec 13735 873 13736
+ 1111 127
= 13738 1
+ 1111 840
= 1 13740
refl 13731
law 13742
subst 13741 13731 1111 2311 13743
subst 13739 1111 13731 13744 2311
mp 13732 13737 13745
subst 13730 112 674 13746 2311
mp 7089 13701 13747
subst 4187 127 1 13748 4767
subst 13644 1 127 13749 2311
subst 13581 5 535 13642 13750
subst 13469 17 667 13579 13751
intro 13752
mp 1223 2311 2311
intro 13754
intro 13755
mp 1225 2311 13756
intro 13757
dne 13758
mp 1223 13753 13759
intro 13760
intro 12065
intro 13762
mp 1225 2311 13763
intro 13764
dne 13765
mp 1221 13761 13766
intro 13767
mp 1226 2311 2311
intro 13769
intro 13770
mp 1228 2311 13771
intro 13772
dne 13773
mp 1226 13768 13774
intro 13775
mp 1187 2311 2311
intro 13777
intro 13778
mp 1228 2311 13779
intro 13780
dne 13781
mp 1187 13776 13782
intro 13783
mp 1229 2311 2311
intro 13785
intro 13786
mp 1231 2311 13787
intro 13788
dne 13789
mp 1229 13784 13790
intro 13791
mp 1150 2311 2311
intro 13793
intro 13794
mp 1231 2311 13795
intro 13796
dne 13797
mp 1150 13792 13798
intro 13799
mp 1232 2311 2311
intro 13801
intro 13802
mp 1234 2311 13803
intro 13804
dne 13805
mp 1232 13800 13806
intro 13807
mp 1112 2311 2311
intro 13809
intro 13810
mp 1234 2311 13811
intro 13812
dne 13813
mp 1112 13808 13814
intro 13815
mp 1235 13816 2311
mp 13467 2311 13817
intro 13818
gen 13819
mp 1237 2311 13820
intro 13821
dne 13822
mp 13465 2311 13823
intro 13824
gen 13825
mp 1240 2311 13826
intro 13827
dne 13828
mp 13463 2311 13829
intro 13830
gen 13831
mp 1243 2311 13832
intro 13833
dne 13834
mp 13462 2311 13835
intro 13836
gen 13837
mp 1246 13461 13838
intro 13839
dne 13840
intro 13841
intro 13842
intro 13843
intro 13844
intro 13845
gen 13846
gen 13847
gen 13848
gen 13849
gen 13850
gen 13851
gen 13852
mp 1338 13454 13853
intro 13854
= 169 1097
imp 13856 89
all 13857
imp 13858 89
imp 13859 422
all 13860
all 13861
* 1755 5
s 13863
= 349 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 127
= 17 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
imp 13877 89
imp 13862 13878
imp 13879 89
imp 13880 89
imp 383 13881
imp 13882 89
imp 13883 89
all 13884
imp 13885 89
imp 13886 89
all 13887
imp 13888 89
= 815 13864
imp 13890 89
all 13891
imp 13892 89
+ 13869 112
= 17 13894
imp 13895 89
all 13896
imp 13897 89
imp 13898 89
imp 13893 13899
imp 13900 89
imp 13901 89
imp 13862 13902
imp 13903 89
imp 13904 89
imp 383 13905
imp 13906 89
imp 13907 89
all 13908
imp 13909 89
imp 13910 89
all 13911
imp 13912 89
imp 13913 104
imp 13889 13914
all 13915
all 13916
imp 1095 13917
all 13918
= 349 370
imp 13920 89
all 13921
imp 13922 89
+ 375 127
= 17 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 89
imp 425 13932
imp 13933 89
imp 13934 89
imp 383 13935
imp 13936 89
imp 13937 89
all 13938
imp 13939 89
imp 13940 89
all 13941
imp 13942 89
imp 992 104
imp 13943 13944
all 13945
all 13946
ind 1095
spec 994 1 2311
mp 992 13949 2311
subst 4921 1 51 13950 4923
spec 994 5 2311
mp 13943 13952 2311
subst 2218 51 1 13951 13953
intro 13954
intro 13955
gen 13956
gen 13957
mp 13947 13948 13958
= 17 248
imp 13960 89
imp 1221 13961
imp 13962 89
imp 13963 89
all 13964
= 169 1297
imp 13966 89
all 13967
imp 13968 89
imp 13969 422
all 13970
all 13971
* 5294 5
s 13973
= 815 13974
imp 13975 89
all 13976
imp 13977 89
* 1 13974
+ 13979 112
= 17 13980
imp 13981 89
all 13982
imp 13983 89
imp 13984 89
imp 13978 13985
imp 13986 89
imp 13987 89
imp 13972 13988
imp 13989 89
imp 13990 89
imp 383 13991
imp 13992 89
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
all 13997
imp 13998 89
= 5 721
imp 14000 89
imp 7118 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 13999 14006
spec 1063 17 2311
spec 14007 5 14008
mp 13889 14009 2311
= 17 721
imp 14011 89
imp 7118 14012
imp 14013 89
imp 14014 89
all 14015
= 349 13974
imp 14017 89
all 14018
imp 14019 89
+ 13979 127
= 17 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
imp 14028 89
imp 13972 14029
imp 14030 89
imp 14031 89
imp 383 14032
imp 14033 89
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
= 169 1262
imp 14041 89
all 14042
imp 14043 89
imp 14044 422
all 14045
all 14046
* 5379 5
s 14048
= 815 14049
imp 14050 89
all 14051
imp 14052 89
* 1 14049
+ 14054 112
= 17 14055
imp 14056 89
all 14057
imp 14058 89
imp 14059 89
imp 14053 14060
imp 14061 89
imp 14062 89
imp 14047 14063
imp 14064 89
imp 14065 89
imp 383 14066
imp 14067 89
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
all 14072
imp 14073 89
= 5 8350
imp 14075 89
imp 7041 14076
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 14074 14081
spec 1063 112 2311
spec 14082 5 14083
mp 14040 14084 2311
= 9485 1
mp 14011 2311 2311
intro 14087
intro 14088
mp 14013 2311 14089
intro 14090
dne 14091
subst 2159 17 721 14092 4963
= 9485 8350
imp 7041 2218
imp 1987 14095
imp 7543 104
imp 1442 14097
all 14098
spec 14099 5 2311
spec 14096 1 14100
= 112 718
imp 14102 89
imp 1929 14103
mp 1929 2311 2311
intro 14105
intro 14106
mp 14104 2311 14107
intro 14108
dne 14109
mp 1929 14101 14110
mp 7118 2311 2311
intro 14112
intro 14113
mp 14013 2311 14114
intro 14115
dne 14116
mp 7118 14111 14117
refl 718
law 14119
subst 14094 5 1 14118 14120
subst 14086 721 17 14093 14121
mp 14102 2311 2311
intro 14123
intro 14124
mp 14104 2311 14125
intro 14126
dne 14127
subst 7157 718 17 14122 14128
mp 5938 2311 14129
intro 14130
gen 14131
mp 14016 14085 14132
intro 14133
dne 14134
mp 37 2311 14135
intro 14136
gen 14137
mp 13965 14010 14138
intro 14139
dne 14140
intro 14141
intro 14142
gen 14143
gen 14144
intro 14145
gen 14146
mp 13919 13959 14147
mp 1096 13855 14148
intro 14149
imp 1019 235
all 14151
imp 1066 14152
all 14153
imp 992 235
all 14155
ind 1066
spec 241 0 2311
subst 235 51 1 13951 14158
intro 14159
gen 14160
mp 14156 14157 14161
= 5 248
imp 14163 89
imp 1221 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 13913 14169
spec 1063 5 2311
spec 14170 1 14171
mp 1019 14172 2311
subst 2178 5 1054 2311 4914
= 231 718
imp 14175 89
all 14176
imp 14177 89
imp 235 14178
imp 4594 14179
spec 444 168 2311
spec 14180 1 14181
spec 241 17 2311
mp 4590 14182 14183
imp 1221 235
spec 14185 1 2311
mp 1053 14186 2311
mp 235 14184 14187
subst 235 1054 5 14174 14188
intro 14189
mp 1055 2311 2311
intro 14191
intro 14192
mp 1057 2311 14193
intro 14194
dne 14195
mp 1055 14190 14196
intro 14197
mp 1053 2311 2311
intro 14199
intro 14200
mp 1057 2311 14201
intro 14202
dne 14203
mp 1053 14198 14204
intro 14205
mp 1058 14206 2311
mp 313 2311 14207
intro 14208
gen 14209
mp 1060 14173 14210
intro 14211
dne 14212
intro 14213
gen 14214
intro 14215
gen 14216
mp 14154 14162 14217
mp 1067 14150 14218
intro 14219
imp 13965 89
= 112 721
imp 14222 89
imp 7118 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
s 9485
= 7 14229
imp 14230 89
all 14231
imp 14232 89
* 1 14229
+ 14234 5
= 112 14235
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 14233 14240
imp 14241 89
imp 14242 89
all 14243
= 535 395
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 393 14249
imp 14250 89
imp 14251 89
all 14252
imp 14253 89
all 14254
spec 509 5 2311
spec 14255 1 14256
spec 507 112 14257
= 127 8350
imp 14259 89
imp 7041 14260
imp 14261 89
imp 14262 89
all 14263
imp 14264 89
spec 14263 1 2311
= 127 376
imp 14267 89
all 14268
imp 14269 89
imp 14270 89
imp 374 14271
imp 14272 89
= 667 395
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 393 14278
imp 14279 89
= 667 414
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 412 14285
imp 14286 89
imp 14280 14287
imp 1191 14288
all 14289
all 14290
= 169 1196
imp 14292 89
all 14293
imp 14294 89
+ 1201 17
= 127 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 14303 89
imp 14291 14304
imp 14305 89
imp 14306 89
imp 14273 14307
imp 14308 89
imp 14309 89
all 14310
imp 14311 89
spec 7116 17 2311
s 5134
= 368 14314
imp 14315 89
all 14316
imp 14317 89
* 1 14314
+ 14319 51
= 112 14320
imp 14321 89
all 14322
imp 14323 89
imp 14324 89
imp 14318 14325
imp 14326 89
* 406 127
s 14328
= 405 14329
imp 14330 89
all 14331
imp 14332 89
* 1 14329
+ 14334 403
= 535 14335
imp 14336 89
all 14337
imp 14338 89
imp 14339 89
imp 14333 14340
imp 14341 89
imp 897 14342
imp 1023 14343
all 14344
all 14345
imp 14346 14243
imp 14347 89
imp 14348 89
imp 14327 14349
imp 14350 89
spec 14310 5 2311
mp 14327 2311 2311
= 7 547
imp 14354 89
all 14355
imp 14356 89
* 1 547
+ 14358 5
= 667 14359
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 14357 14364
imp 14365 89
+ 13705 1
s 243
* 14368 535
s 14369
= 14367 14370
imp 14371 89
all 14372
imp 14373 89
* 1 14370
+ 14375 1580
= 667 14376
imp 14377 89
all 14378
imp 14379 89
imp 14380 89
imp 14374 14381
imp 14382 89
imp 14366 14383
imp 5474 14384
* 406 667
s 14386
= 405 14387
imp 14388 89
all 14389
imp 14390 89
* 1 14387
+ 14392 403
= 674 14393
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 14391 14398
imp 14399 89
imp 683 14400
imp 14044 14401
all 14402
spec 14403 5 2311
spec 14385 1 14404
= 2575 1097
imp 14406 89
all 14407
imp 14408 89
= 2747 5
imp 14410 89
all 14411
imp 14412 89
imp 14413 3132
imp 4431 14414
spec 6690 667 6691
spec 14415 923 14416
mp 1023 14417 2311
spec 102 667 2311
mp 14409 14418 14419
mp 13859 14405 14420
mp 897 14421 2311
intro 14422
intro 14423
gen 14424
gen 14425
mp 14346 2311 14426
mp 14242 14427 2311
intro 14428
mp 14348 14353 14429
intro 14430
mp 14351 14352 14431
intro 14432
mp 14312 14313 14433
intro 14434
mp 7118 2311 14435
+ 1028 1
* 1755 17
s 14438
= 14437 14439
imp 14440 89
all 14441
imp 14442 89
* 1 14439
+ 14444 1027
= 112 14445
imp 14446 89
all 14447
imp 14448 89
imp 14449 89
imp 14443 14450
imp 14451 89
= 349 14439
imp 14453 89
all 14454
imp 14455 89
+ 14444 127
= 112 14457
imp 14458 89
all 14459
imp 14460 89
imp 14461 89
imp 14456 14462
imp 14463 89
* 5294 112
s 14465
= 1121 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 535
= 127 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
= 7 14466
imp 14480 89
all 14481
imp 14482 89
+ 14471 5
= 127 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14483 14489
imp 14490 89
imp 14491 7157
imp 14479 14492
* 5379 127
s 14494
= 169 14495
imp 14496 89
all 14497
imp 14498 89
* 1 14495
+ 14500 17
= 535 14501
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 14499 14506
imp 14507 89
= 7 14495
imp 14509 89
all 14510
imp 14511 89
+ 14500 5
= 535 14513
imp 14514 89
all 14515
imp 14516 89
imp 14517 89
imp 14512 14518
imp 14519 89
imp 14520 104
imp 14508 14521
all 14522
= 169 547
imp 14524 89
all 14525
imp 14526 89
+ 14358 17
= 667 14528
imp 14529 89
all 14530
imp 14531 89
imp 14532 89
imp 14527 14533
imp 14534 89
imp 14366 104
imp 14535 14536
all 14537
all 14538
= 674 621
imp 14540 89
all 14541
imp 14542 89
imp 14543 89
imp 619 14544
imp 14545 89
= 674 767
imp 14547 89
all 14548
imp 14549 89
imp 14550 89
imp 766 14551
imp 14552 89
imp 14553 104
imp 14546 14554
all 14555
all 14556
all 14557
spec 780 17 2311
spec 14558 5 14559
spec 14539 348 14560
spec 14523 112 14561
spec 14493 721 14562
mp 14464 14563 2311
= 2434 923
imp 14565 89
all 14566
imp 14567 89
s 9488
= 7 14569
imp 14570 89
all 14571
imp 14572 89
* 1 14569
+ 14574 5
= 127 14575
imp 14576 89
all 14577
imp 14578 89
imp 14579 89
imp 14573 14580
imp 14581 89
+ 1196 1
= 14583 14466
imp 14584 89
all 14585
imp 14586 89
+ 14471 1195
= 127 14588
imp 14589 89
all 14590
imp 14591 89
imp 14592 89
imp 14587 14593
imp 14594 89
imp 14582 14595
imp 14568 14596
imp 13859 14343
all 14598
spec 14599 127 2311
spec 14597 1 14600
mp 3197 14601 3245
mp 14242 14602 2311
mp 14452 14564 14603
mp 14222 14436 14604
intro 14605
mp 14225 14266 14606
intro 14607
mp 14265 2311 14608
intro 14609
gen 14610
mp 14244 14258 14611
intro 14612
dne 14613
intro 14614
mp 1007 2311 2311
intro 14616
intro 14617
mp 1009 2311 14618
intro 14619
dne 14620
mp 1007 14615 14621
intro 14622
mp 930 2311 2311
intro 14624
intro 14625
mp 1009 2311 14626
intro 14627
dne 14628
mp 930 14623 14629
intro 14630
mp 1010 2311 2311
intro 14632
intro 14633
mp 1012 2311 14634
intro 14635
dne 14636
mp 1010 14631 14637
intro 14638
mp 383 2311 2311
intro 14640
intro 14641
mp 1012 2311 14642
intro 14643
dne 14644
mp 383 14639 14645
intro 14646
mp 1013 14647 2311
mp 14228 2311 14648
intro 14649
gen 14650
mp 1015 2311 14651
intro 14652
dne 14653
mp 14221 2311 14654
intro 14655
gen 14656
mp 1018 2311 14657
intro 14658
dne 14659
intro 14660
gen 14661
gen 14662
mp 1064 14220 14663
intro 14664
= 5 51
= 17 51
= 349 14314
imp 14668 89
all 14669
imp 14670 89
+ 14319 127
= 112 14672
imp 14673 89
all 14674
imp 14675 89
imp 14676 89
imp 14671 14677
imp 14678 89
= 7 14314
imp 14680 89
all 14681
imp 14682 89
+ 14319 5
= 112 14684
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 14683 14689
imp 14690 89
imp 14691 4373
imp 14679 14692
s 3985
= 169 14694
imp 14695 89
all 14696
imp 14697 89
* 1 14694
+ 14699 17
= 127 14700
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14698 14705
imp 14706 89
= 7 14694
imp 14708 89
all 14709
imp 14710 89
+ 14699 5
= 127 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 104
imp 14707 14720
all 14721
= 667 621
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 619 14727
imp 14728 89
= 667 767
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 766 14734
imp 14735 89
imp 14736 104
imp 14729 14737
all 14738
all 14739
all 14740
spec 780 5 2311
spec 14741 1 14742
spec 778 0 14743
spec 14722 17 14744
spec 14693 51 14745
mp 980 14746 2311
mp 383 14747 2311
intro 14748
mp 980 2311 2311
intro 14750
intro 14751
mp 982 2311 14752
intro 14753
dne 14754
mp 980 14749 14755
intro 14756
mp 425 2311 2311
intro 14758
intro 14759
mp 982 2311 14760
intro 14761
dne 14762
mp 425 14757 14763
intro 14764
mp 983 2311 2311
intro 14766
intro 14767
mp 985 2311 14768
intro 14769
dne 14770
mp 983 14765 14771
intro 14772
mp 985 2311 14642
intro 14774
dne 14775
mp 383 14773 14776
intro 14777
mp 986 14778 2311
mp 14667 2311 14779
intro 14780
gen 14781
mp 988 2311 14782
intro 14783
dne 14784
mp 14666 2311 14785
intro 14786
gen 14787
mp 991 2311 14788
intro 14789
dne 14790
intro 14791
gen 14792
mp 995 14665 14793
intro 14794
imp 1019 89
all 14796
imp 14797 89
imp 967 14798
all 14799
imp 992 89
all 14801
imp 14802 89
ind 967
spec 14801 51 2311
mp 437 14805 2311
intro 14806
mp 14803 14804 14807
imp 13913 89
all 14809
imp 14810 89
spec 14809 58 2311
s 5234
+ 14813 1
= 14814 13864
imp 14815 89
all 14816
imp 14817 89
+ 13869 5234
= 17 14819
imp 14820 89
all 14821
imp 14822 89
imp 14823 89
imp 14818 14824
imp 14825 89
imp 14826 89
imp 13862 14827
imp 14828 89
imp 14829 89
imp 383 14830
imp 14831 89
imp 14832 89
all 14833
imp 14834 89
imp 14835 89
all 14836
imp 14837 89
imp 1053 14838
spec 963 5 2311
spec 14839 1 14840
mp 922 14841 2311
mp 961 14812 14842
intro 14843
mp 14811 2311 14844
intro 14845
gen 14846
mp 966 2311 14847
intro 14848
dne 14849
intro 14850
gen 14851
mp 14800 14808 14852
mp 968 14795 14853
intro 14854
* 713 127
s 14856
+ 14857 1
= 14858 13864
imp 14859 89
all 14860
imp 14861 89
+ 13869 14856
= 17 14863
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14862 14868
imp 14869 89
imp 14870 89
imp 13862 14871
imp 14872 89
imp 14873 89
imp 383 14874
imp 14875 89
imp 14876 89
all 14877
imp 14878 89
imp 14879 89
all 14880
imp 14881 89
* 923 535
s 14883
+ 14884 1
= 14885 13974
imp 14886 89
all 14887
imp 14888 89
+ 13979 14883
= 17 14890
imp 14891 89
all 14892
imp 14893 89
imp 14894 89
imp 14889 14895
imp 14896 89
imp 14897 89
imp 13972 14898
imp 14899 89
imp 14900 89
imp 383 14901
imp 14902 89
imp 14903 89
all 14904
imp 14905 89
imp 14906 89
all 14907
imp 14908 89
= 7 544
imp 14910 89
all 14911
imp 14912 89
* 1 544
+ 14914 5
= 667 14915
imp 14916 89
all 14917
imp 14918 89
imp 14919 89
imp 14913 14920
imp 14921 89
imp 14922 402
imp 13969 14923
all 14924
all 14925
imp 14926 89
imp 14897 14927
imp 14928 89
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
all 14933
imp 683 402
imp 14044 14935
all 14936
all 14937
imp 14938 89
imp 14062 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 14944 89
all 14945
imp 14946 89
* 243 17
= 873 842
imp 14949 89
all 14950
imp 14951 89
imp 14952 89
imp 839 14953
imp 14954 89
imp 14955 402
imp 833 14956
all 14957
all 14958
imp 14959 89
imp 829 14960
imp 14961 89
imp 14962 89
all 14963
imp 14964 89
imp 14965 89
all 14966
imp 14967 89
all 14968
all 14969
spec 865 5 2311
spec 14970 1 14971
spec 863 243 14972
spec 14947 14948 14973
* 1097 667
s 14975
+ 14976 1
= 14977 14049
imp 14978 89
all 14979
imp 14980 89
+ 14054 14975
= 17 14982
imp 14983 89
all 14984
imp 14985 89
imp 14986 89
imp 14981 14987
imp 14988 89
imp 14989 89
imp 14047 14990
imp 14991 89
imp 14992 89
imp 383 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
all 14999
imp 15000 89
* 1297 674
s 15002
+ 15003 1
= 15004 8366
imp 15005 89
all 15006
imp 15007 89
+ 8371 15002
= 17 15009
imp 15010 89
all 15011
imp 15012 89
imp 15013 89
imp 15008 15014
imp 15015 89
imp 15016 89
imp 8361 15017
imp 15018 89
imp 15019 89
imp 383 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
all 15026
imp 15027 89
= 112 376
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
imp 374 15033
imp 15034 89
= 535 414
imp 15036 89
all 15037
imp 15038 89
imp 15039 89
imp 412 15040
imp 15041 89
imp 14251 15042
imp 14044 15043
all 15044
all 15045
= 112 14982
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 14981 15051
imp 15052 89
imp 15053 89
imp 15046 15054
imp 15055 89
imp 15056 89
imp 15035 15057
imp 15058 89
imp 15059 89
all 15060
imp 15061 89
spec 15026 5 2311
spec 15060 1 2311
= 368 14694
imp 15065 89
all 15066
imp 15067 89
+ 14699 51
= 127 15069
imp 15070 89
all 15071
imp 15072 89
imp 15073 89
imp 15068 15074
imp 15075 89
= 231 1097
imp 15077 89
all 15078
imp 15079 89
s 3987
= 7 15081
imp 15082 89
all 15083
imp 15084 89
* 1 15081
+ 15086 5
= 535 15087
imp 15088 89
all 15089
imp 15090 89
imp 15091 89
imp 15085 15092
imp 15093 89
imp 15094 14691
imp 15080 15095
spec 14925 0 2311
spec 15096 51 15097
spec 241 535 2311
mp 3205 15098 15099
mp 15076 15100 2311
mp 383 2311 15101
= 5 674
imp 15103 89
* 406 535
s 15105
= 405 15106
imp 15107 89
all 15108
imp 15109 89
* 1 15106
+ 15111 403
= 667 15112
imp 15113 89
all 15114
imp 15115 89
imp 15116 89
imp 15110 15117
imp 15118 89
+ 406 1
= 15120 1297
imp 15121 89
all 15122
imp 15123 89
+ 14368 1
= 15125 1262
imp 15126 89
all 15127
imp 15128 89
* 14368 667
s 15130
= 7 15131
imp 15132 89
all 15133
imp 15134 89
* 1 15131
+ 15136 5
= 674 15137
imp 15138 89
all 15139
imp 15140 89
imp 15141 89
imp 15135 15142
imp 15143 89
* 14368 127
s 15145
= 7 15146
imp 15147 89
all 15148
imp 15149 89
* 1 15146
+ 15151 5
= 535 15152
imp 15153 89
all 15154
imp 15155 89
imp 15156 89
imp 15150 15157
imp 15158 89
imp 15144 15159
imp 15129 15160
imp 849 14922
imp 8358 15162
all 15163
spec 15164 6 2311
spec 15161 58 15165
= 15125 6
imp 15167 89
all 15168
imp 15169 89
imp 3132 15170
spec 175 6 2311
spec 15171 674 15172
mp 1191 15173 2311
mp 15124 15166 15174
* 243 667
s 15176
= 7 15177
imp 15178 89
all 15179
imp 15180 89
* 1 15177
+ 15182 5
= 674 15183
imp 15184 89
all 15185
imp 15186 89
imp 15187 89
imp 15181 15188
imp 15189 89
= 14367 15131
imp 15191 89
all 15192
imp 15193 89
+ 15136 1580
= 674 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 15194 15200
imp 15201 89
imp 15190 15202
imp 4458 15203
* 406 674
s 15205
= 405 15206
imp 15207 89
all 15208
imp 15209 89
* 1 15206
+ 15211 403
= 840 15212
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
imp 15210 15217
imp 15218 89
imp 849 15219
imp 1293 15220
all 15221
spec 15222 5 2311
spec 15204 1 15223
mp 1191 15224 2311
all 15164
imp 1524 883
all 15227
all 15228
= 815 1262
imp 15230 89
all 15231
imp 15232 89
imp 774 15190
imp 15233 15234
imp 15229 15235
* 168 873
s 15237
= 7 15238
imp 15239 89
all 15240
imp 15241 89
* 1 15238
+ 15243 5
= 1111 15244
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15242 15249
imp 15250 89
imp 15251 849
imp 1488 15252
all 15253
all 15254
imp 14922 849
imp 8358 15256
imp 15255 15257
all 15258
* 168 1111
s 15260
= 7 15261
imp 15262 89
all 15263
imp 15264 89
* 1 15261
+ 15266 5
= 1254 15267
imp 15268 89
all 15269
imp 15270 89
imp 15271 89
imp 15265 15272
imp 15273 89
imp 15274 882
imp 666 15275
all 15276
all 15277
imp 683 882
imp 890 15279
imp 15278 15280
all 15281
all 15282
* 168 1254
s 15284
= 7 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 5
= 1159 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
= 1111 676
imp 15299 89
all 15300
imp 15301 89
imp 15302 89
imp 673 15303
imp 15304 89
imp 15298 15305
imp 666 15306
all 15307
all 15308
= 840 793
imp 15310 89
all 15311
imp 15312 89
imp 15313 89
imp 791 15314
imp 15315 89
imp 15316 15251
imp 890 15317
imp 15309 15318
all 15319
all 15320
all 15321
* 168 1159
s 15323
= 7 15324
imp 15325 89
all 15326
imp 15327 89
* 1 15324
+ 15329 5
= 1122 15330
imp 15331 89
all 15332
imp 15333 89
imp 15334 89
imp 15328 15335
imp 15336 89
imp 15337 683
imp 666 15338
all 15339
all 15340
imp 897 15274
imp 890 15342
imp 15341 15343
all 15344
all 15345
all 15346
all 15347
= 1151 875
imp 15349 89
all 15350
imp 15351 89
imp 15352 89
imp 872 15353
imp 15354 89
imp 15355 683
imp 666 15356
all 15357
all 15358
= 1159 676
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 673 15364
imp 15365 89
imp 897 15366
imp 890 15367
imp 15359 15368
all 15369
all 15370
all 15371
all 15372
all 15373
spec 906 535 2311
spec 15374 127 15375
spec 15348 112 15376
spec 15322 17 15377
spec 15283 1097 15378
spec 15259 5 15379
spec 15236 1 15380
mp 15226 15381 2311
mp 13969 15382 2311
mp 402 15383 2311
mp 14922 15225 15384
mp 15119 15175 15385
intro 15386
= 25 840
imp 15388 89
all 15389
imp 15390 89
imp 2219 3132
imp 121 15392
spec 210 5 2311
spec 15393 674 15394
= 815 6
imp 15396 89
all 15397
imp 15398 89
imp 15399 121
spec 460 5 2311
spec 15400 674 15401
mp 13969 15402 2311
mp 15391 15395 15403
mp 15104 15404 2311
mp 1191 15387 15405
mp 421 2311 15406
intro 15407
* 6 17
s 15409
+ 15410 1
s 6
* 15412 127
s 15413
= 15411 15414
imp 15415 89
all 15416
imp 15417 89
* 1 15414
+ 15419 15409
= 535 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15418 15425
imp 15426 89
subst 2178 5 674 2311 4914
+ 1264 1
* 1528 127
s 15430
= 15429 15431
imp 15432 89
all 15433
imp 15434 89
* 1 15431
+ 15436 1263
= 535 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 15435 15442
imp 15443 89
= 7 8363
imp 15445 89
all 15446
imp 15447 89
* 1 8363
+ 15449 5
= 127 15450
imp 15451 89
all 15452
imp 15453 89
imp 15454 89
imp 15448 15455
imp 15456 89
= 1098 8363
imp 15458 89
all 15459
imp 15460 89
+ 15449 674
= 127 15462
imp 15463 89
all 15464
imp 15465 89
imp 15466 89
imp 15461 15467
imp 15468 89
= 2737 8393
imp 15470 89
all 15471
imp 15472 89
* 1 8393
+ 15474 840
= 535 15475
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
imp 15473 15480
imp 15481 89
= 7 8393
imp 15483 89
all 15484
imp 15485 89
+ 15474 5
= 535 15487
imp 15488 89
all 15489
imp 15490 89
imp 15491 89
imp 15486 15492
imp 15493 89
imp 15494 4764
imp 15482 15495
= 169 8420
imp 15497 89
all 15498
imp 15499 89
* 1 8420
+ 15501 17
= 667 15502
imp 15503 89
all 15504
imp 15505 89
imp 15506 89
imp 15500 15507
imp 15508 89
= 7 8420
imp 15510 89
all 15511
imp 15512 89
+ 15501 5
= 667 15514
imp 15515 89
all 15516
imp 15517 89
imp 15518 89
imp 15513 15519
imp 15520 89
imp 15521 104
imp 15509 15522
all 15523
= 169 15177
imp 15525 89
all 15526
imp 15527 89
+ 15182 17
= 674 15529
imp 15530 89
all 15531
imp 15532 89
imp 15533 89
imp 15528 15534
imp 15535 89
imp 15190 104
imp 15536 15537
all 15538
all 15539
= 840 621
imp 15541 89
all 15542
imp 15543 89
imp 15544 89
imp 619 15545
imp 15546 89
= 840 767
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 766 15552
imp 15553 89
imp 15554 104
imp 15547 15555
all 15556
all 15557
all 15558
spec 780 112 2311
spec 15559 17 15560
spec 15540 674 15561
spec 15524 667 15562
spec 15496 1 15563
* 1297 535
s 15565
= 1098 15566
imp 15567 89
all 15568
imp 15569 89
* 1 15566
+ 15571 674
= 667 15572
imp 15573 89
all 15574
imp 15575 89
imp 15576 89
imp 15570 15577
imp 15578 89
= 2737 1297
imp 15580 89
all 15581
imp 15582 89
= 3432 1262
imp 15584 89
all 15585
imp 15586 89
* 1262 667
s 15588
= 7 15589
imp 15590 89
all 15591
imp 15592 89
* 1 15589
+ 15594 5
= 674 15595
imp 15596 89
all 15597
imp 15598 89
imp 15599 89
imp 15593 15600
imp 15601 89
imp 15602 15494
imp 15587 15603
spec 15164 674 2311
spec 15604 667 15605
spec 92 1097 2311
mp 15583 15606 15607
mp 15579 15608 2311
mp 15469 15564 15609
= 169 584
imp 15611 89
all 15612
imp 15613 89
* 1 584
+ 15615 17
= 535 15616
imp 15617 89
all 15618
imp 15619 89
imp 15620 89
imp 15614 15621
imp 15622 89
subst 15623 5 674 2311 2311
mp 15457 15610 15624
subst 15444 667 1 15625 2311
subst 15427 674 5 15428 15626
mp 421 2311 15627
intro 15628
mp 15104 15408 15629
intro 15630
dne 15631
intro 15632
intro 15633
gen 15634
gen 15635
mp 13972 2311 15636
mp 14897 15637 2311
intro 15638
mp 14900 15102 15639
intro 15640
mp 14903 15064 15641
intro 15642
mp 15062 15063 15643
intro 15644
intro 15645
mp 14926 2311 2311
intro 15647
intro 15648
mp 14928 2311 15649
intro 15650
dne 15651
mp 14926 15646 15652
intro 15653
mp 14897 2311 2311
intro 15655
intro 15656
mp 14928 2311 15657
intro 15658
dne 15659
mp 14897 15654 15660
intro 15661
mp 14929 15662 2311
mp 15028 2311 15663
intro 15664
gen 15665
mp 14931 2311 15666
intro 15667
dne 15668
mp 15001 2311 15669
intro 15670
gen 15671
mp 14934 14974 15672
intro 15673
dne 15674
intro 15675
mp 829 2311 2311
intro 15677
intro 15678
mp 912 2311 15679
intro 15680
dne 15681
mp 829 15676 15682
intro 15683
mp 910 2311 2311
intro 15685
intro 15686
mp 912 2311 15687
intro 15688
dne 15689
mp 910 15684 15690
intro 15691
mp 913 2311 2311
intro 15693
intro 15694
mp 915 2311 15695
intro 15696
dne 15697
mp 913 15692 15698
intro 15699
mp 915 2311 14642
intro 15701
dne 15702
mp 383 15700 15703
intro 15704
mp 916 15705 2311
mp 14909 2311 15706
intro 15707
gen 15708
mp 918 2311 15709
intro 15710
dne 15711
mp 14882 2311 15712
intro 15713
gen 15714
mp 921 2311 15715
intro 15716
dne 15717
intro 15718
gen 15719
gen 15720
mp 964 14855 15721
intro 15722
* 243 674
s 15724
= 7 15725
imp 15726 89
all 15727
imp 15728 89
* 1 15725
+ 15730 5
= 840 15731
imp 15732 89
all 15733
imp 15734 89
imp 15735 89
imp 15729 15736
imp 15737 89
imp 15738 89
all 15739
imp 882 89
all 15741
imp 15742 89
= 1111 395
imp 15744 89
all 15745
imp 15746 89
imp 15747 89
imp 393 15748
imp 15749 89
imp 15750 89
all 15751
imp 15752 89
all 15753
spec 509 667 2311
spec 15754 535 15755
spec 15743 5 15756
= 169 15725
imp 15758 89
all 15759
imp 15760 89
+ 15730 17
= 840 15762
imp 15763 89
all 15764
imp 15765 89
imp 15766 89
imp 15761 15767
imp 15768 89
* 348 840
s 15770
= 7 15771
imp 15772 89
all 15773
imp 15774 89
* 1 15771
+ 15776 5
= 873 15777
imp 15778 89
all 15779
imp 15780 89
imp 15781 89
imp 15775 15782
imp 15783 89
* 348 667
s 15785
= 169 15786
imp 15787 89
all 15788
imp 15789 89
* 1 15786
+ 15791 17
= 674 15792
imp 15793 89
all 15794
imp 15795 89
imp 15796 89
imp 15790 15797
imp 15798 89
= 7 15786
imp 15800 89
all 15801
imp 15802 89
+ 15791 5
= 674 15804
imp 15805 89
all 15806
imp 15807 89
imp 15808 89
imp 15803 15809
imp 15810 89
imp 15811 104
imp 15799 15812
* 713 674
s 15814
= 169 15815
imp 15816 89
all 15817
imp 15818 89
* 1 15815
+ 15820 17
= 840 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15819 15826
imp 15827 89
= 7 15815
imp 15829 89
all 15830
imp 15831 89
+ 15820 5
= 840 15833
imp 15834 89
all 15835
imp 15836 89
imp 15837 89
imp 15832 15838
imp 15839 89
imp 15840 104
imp 15828 15841
all 15842
* 243 840
s 15844
= 169 15845
imp 15846 89
all 15847
imp 15848 89
* 1 15845
+ 15850 17
= 873 15851
imp 15852 89
all 15853
imp 15854 89
imp 15855 89
imp 15849 15856
imp 15857 89
= 7 15845
imp 15859 89
all 15860
imp 15861 89
+ 15850 5
= 873 15863
imp 15864 89
all 15865
imp 15866 89
imp 15867 89
imp 15862 15868
imp 15869 89
imp 15870 104
imp 15858 15871
all 15872
all 15873
= 1111 621
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 619 15879
imp 15880 89
= 1111 767
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 766 15886
imp 15887 89
imp 15888 104
imp 15881 15889
all 15890
all 15891
all 15892
spec 780 535 2311
spec 15893 127 15894
spec 15874 17 15895
spec 15843 1 15896
spec 15813 5 15897
imp 15784 15811
imp 1704 15899
imp 833 15252
all 15901
spec 15902 17 2311
spec 15900 1 15903
mp 2029 15904 2311
mp 15738 15905 2311
mp 14366 15898 15906
mp 14535 15907 2311
subst 15784 1 5 15908 2311
mp 15769 2311 15909
intro 15910
gen 15911
mp 15740 15757 15912
intro 15913
dne 15914
intro 15915
intro 15916
intro 15917
gen 15918
gen 15919
gen 15920
gen 15921
gen 15922
gen 15923
gen 15924
mp 907 15723 15925
intro 15926
imp 534 476
imp 235 15928
all 15929
+ 535 17
+ 15931 1
= 15932 5
imp 15933 89
all 15934
imp 15935 89
imp 15936 89
imp 15930 15937
imp 15938 89
imp 15939 89
imp 235 15940
imp 15941 89
imp 15942 89
all 15943
+ 1382 1
= 15945 5
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 479 15950
imp 15951 89
imp 15952 89
imp 235 15953
imp 15954 89
imp 15955 89
all 15956
imp 15957 89
spec 489 113 2311
spec 15958 5 15959
imp 882 402
imp 1023 15961
all 15962
all 15963
imp 15964 89
imp 1079 15965
imp 15966 89
imp 15967 89
all 15968
imp 15969 89
imp 15970 89
all 15971
imp 15972 89
imp 849 800
imp 833 15974
all 15975
all 15976
imp 15977 89
all 15978
imp 3024 476
imp 235 15980
all 15981
imp 882 800
imp 1023 15983
all 15984
all 15985
imp 15986 89
all 15987
imp 15988 89
imp 3785 15989
imp 15982 15990
imp 235 15991
imp 15251 800
imp 666 15993
all 15994
all 15995
imp 15996 89
all 15997
imp 15998 89
imp 3791 15999
imp 479 16000
imp 235 16001
all 16002
= 1254 676
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 673 16008
imp 16009 89
imp 16010 800
imp 666 16011
all 16012
all 16013
imp 16014 89
all 16015
imp 16016 89
imp 14413 16017
imp 479 16018
imp 235 16019
all 16020
all 16021
spec 813 127 2311
spec 16022 112 16023
spec 16003 17 16024
spec 15992 1 16025
mp 235 16026 2311
mp 15930 16027 2311
= 2140 15931
imp 16029 89
all 16030
imp 16031 89
= 1105 1382
imp 16033 89
all 16034
imp 16035 89
imp 15949 3785
imp 16036 16037
spec 3794 5017 3796
spec 16038 1 16039
= 5017 5017
spec 16030 5 2311
refl 5017
law 16043
mp 16041 16042 16044
intro 16045
mp 16032 16040 16046
mp 15936 16047 2311
mp 5885 16028 16048
imp 15251 402
imp 1191 16050
all 16051
all 16052
imp 16053 89
imp 6762 16054
imp 16055 89
imp 16056 89
all 16057
imp 16058 89
imp 16059 89
all 16060
imp 16061 89
= 349 14813
imp 16063 89
all 16064
imp 16065 89
* 1 14813
+ 16067 127
= 5 16068
imp 16069 89
all 16070
imp 16071 89
imp 16072 89
imp 16066 16073
imp 16074 89
= 127 14915
imp 16076 89
all 16077
imp 16078 89
imp 16079 89
imp 14913 16080
imp 16081 89
= 112 14915
imp 16083 89
all 16084
imp 16085 89
imp 16086 89
imp 14913 16087
imp 16088 89
imp 16082 16089
imp 1023 16090
all 16091
all 16092
imp 16093 89
imp 16075 16094
imp 16095 89
imp 16096 89
all 16097
imp 3024 579
imp 235 16099
all 16100
imp 4649 652
imp 235 16102
all 16103
s 12101
= 169 16105
imp 16106 89
all 16107
imp 16108 89
* 1 16105
+ 16110 17
= 5 16111
imp 16112 89
all 16113
imp 16114 89
imp 16115 89
imp 16109 16116
imp 16117 89
= 535 676
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 673 16123
imp 16124 89
imp 16125 690
imp 1191 16126
all 16127
all 16128
imp 16129 89
imp 16118 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 472 16135
imp 16104 16136
imp 286 16137
imp 472 539
imp 235 16139
all 16140
= 5 14528
imp 16142 89
all 16143
imp 16144 89
imp 16145 89
imp 14527 16146
imp 16147 89
= 667 842
imp 16149 89
all 16150
imp 16151 89
imp 16152 89
imp 839 16153
imp 16154 89
= 112 842
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 839 16160
imp 16161 89
imp 16155 16162
imp 666 16163
all 16164
all 16165
imp 16166 89
imp 16148 16167
imp 16168 89
imp 16169 89
all 16170
imp 16171 89
imp 534 16172
imp 16141 16173
imp 530 16174
all 16175
spec 706 1 2311
spec 705 5 16177
spec 16176 112 16178
spec 16138 17 16179
mp 313 16180 2311
mp 16101 16181 2311
= 15945 17
imp 16183 89
all 16184
imp 16185 89
= 113 1382
imp 16187 89
all 16188
imp 16189 89
= 128 5555
imp 16191 89
all 16192
imp 16193 89
+ 5555 1
= 16195 5
imp 16196 89
all 16197
imp 16198 89
imp 16199 785
imp 16194 16200
= 2140 17
imp 16202 89
all 16203
imp 16204 89
imp 108 5885
imp 16205 16206
all 16207
spec 125 17 2311
spec 16208 15931 16209
spec 16201 5 16210
+ 17 535
= 16212 15931
spec 16188 535 2311
spec 5781 535 5782
mp 16213 16214 16215
intro 16216
mp 16190 16211 16217
mp 16186 16218 2311
mp 117 16182 16219
= 2434 1880
imp 16221 89
all 16222
imp 16223 89
+ 1885 667
= 17 16225
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 16224 16230
imp 16231 89
imp 15274 402
imp 1875 16233
all 16234
all 16235
imp 16236 89
imp 16232 16237
imp 16238 89
imp 16239 89
all 16240
imp 16241 89
imp 16242 89
all 16243
imp 16244 89
spec 16243 1 2311
imp 882 16089
imp 1023 16247
all 16248
all 16249
imp 16250 89
imp 16075 16251
imp 16252 89
spec 16057 17 2311
mp 16075 2311 2311
= 535 15183
imp 16256 89
all 16257
imp 16258 89
imp 16259 89
imp 15181 16260
imp 16261 89
= 127 15183
imp 16263 89
all 16264
imp 16265 89
imp 16266 89
imp 15181 16267
imp 16268 89
imp 16262 16269
imp 4431 16270
= 535 842
imp 16272 89
all 16273
imp 16274 89
imp 16275 89
imp 839 16276
imp 16277 89
imp 16155 16278
imp 1875 16279
all 16280
spec 16281 5 2311
spec 16271 1 16282
mp 1023 16283 2311
* 243 873
s 16285
= 7 16286
imp 16287 89
all 16288
imp 16289 89
* 1 16286
+ 16291 5
= 1111 16292
imp 16293 89
all 16294
imp 16295 89
imp 16296 89
imp 16290 16297
imp 16298 89
imp 16299 16262
imp 4431 16300
imp 15274 16155
imp 1875 16302
all 16303
spec 16304 5 2311
spec 16301 1 16305
mp 1023 16306 2311
mp 882 16307 2311
mp 16082 16284 16308
intro 16309
intro 16310
gen 16311
gen 16312
mp 16250 16255 16313
intro 16314
mp 16253 16254 16315
intro 16316
mp 16059 16246 16317
intro 16318
intro 16319
mp 16093 2311 2311
intro 16321
intro 16322
mp 16095 2311 16323
intro 16324
dne 16325
mp 16093 16320 16326
intro 16327
intro 16255
intro 16329
mp 16095 2311 16330
intro 16331
dne 16332
mp 16075 16328 16333
intro 16334
mp 16096 16335 2311
mp 16245 2311 16336
intro 16337
gen 16338
mp 16098 16220 16339
intro 16340
dne 16341
mp 16062 2311 16342
intro 16343
gen 16344
mp 15979 16049 16345
intro 16346
dne 16347
intro 16348
mp 15936 2311 2311
intro 16350
intro 16351
mp 15938 2311 16352
intro 16353
dne 16354
mp 15936 16349 16355
intro 16356
mp 15930 2311 2311
intro 16358
intro 16359
mp 15938 2311 16360
intro 16361
dne 16362
mp 15930 16357 16363
intro 16364
mp 15939 2311 2311
intro 16366
intro 16367
mp 15941 2311 16368
intro 16369
dne 16370
mp 15939 16365 16371
intro 16372
mp 235 2311 2311
intro 16374
intro 16375
mp 15941 2311 16376
intro 16377
dne 16378
mp 235 16373 16379
intro 16380
mp 15942 16381 2311
mp 15973 2311 16382
intro 16383
gen 16384
mp 15944 15960 16385
intro 16386
dne 16387
gen 16388
gen 16389
gen 16390
gen 16391
mp 866 15927 16392
intro 16393
imp 849 16089
imp 4352 16395
all 16396
all 16397
imp 16398 89
all 16399
imp 16400 89
imp 472 16401
all 16402
spec 16402 5 2311
spec 92 5 2311
mp 6712 16404 16405
intro 16406
= 169 348
imp 16408 89
all 16409
imp 16410 89
imp 16411 16395
all 16412
all 16413
imp 16414 89
all 16415
imp 16416 89
imp 265 16417
imp 16402 16418
all 16419
= 2 17
imp 16421 89
all 16422
imp 16423 89
imp 387 801
all 16425
all 16426
imp 16427 89
all 16428
imp 16429 89
imp 16424 16430
ind 16402
= 0 395
imp 16433 89
all 16434
imp 16435 89
imp 16436 89
imp 393 16437
imp 16438 89
imp 14922 16439
imp 387 16440
all 16441
all 16442
spec 16428 0 2311
= 815 0
imp 16445 89
all 16446
imp 16447 89
imp 97 3132
imp 16448 16449
spec 6690 0 6691
spec 16450 5 16451
mp 387 16452 2311
spec 97 5 2311
mp 16424 16453 16454
mp 6680 6681 16455
intro 16456
dne 16457
intro 16458
intro 16459
gen 16460
gen 16461
mp 16443 16444 16462
intro 16463
intro 16464
mp 16431 16432 16465
mp 472 2311 2311
= 169 713
imp 16468 89
all 16469
imp 16470 89
imp 882 690
imp 16471 16472
all 16473
all 16474
imp 16475 89
all 16476
imp 16477 89
imp 15190 89
all 16479
imp 849 89
all 16481
imp 16482 89
= 873 395
imp 16484 89
all 16485
imp 16486 89
imp 16487 89
imp 393 16488
imp 16489 89
imp 16490 89
all 16491
imp 16492 89
all 16493
spec 509 535 2311
spec 16494 127 16495
spec 16483 5 16496
imp 15251 16162
imp 927 16498
all 16499
all 16500
imp 16501 89
all 16502
imp 16503 89
* 348 535
s 16505
= 169 16506
imp 16507 89
all 16508
imp 16509 89
* 1 16506
+ 16511 17
= 5 16512
imp 16513 89
all 16514
imp 16515 89
imp 16516 89
imp 16510 16517
imp 16518 89
imp 16278 16162
imp 833 16520
all 16521
all 16522
imp 16523 89
imp 16519 16524
imp 16525 89
imp 16526 89
all 16527
= 59 667
imp 16529 89
all 16530
imp 16531 89
imp 3024 16532
imp 235 16533
all 16534
* 713 667
s 16536
= 169 16537
imp 16538 89
all 16539
imp 16540 89
* 1 16537
+ 16542 17
= 5 16543
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 16541 16548
imp 16549 89
= 667 875
imp 16551 89
all 16552
imp 16553 89
imp 16554 89
imp 872 16555
imp 16556 89
= 112 875
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 872 16562
imp 16563 89
imp 16557 16564
imp 1023 16565
all 16566
all 16567
imp 16568 89
imp 16550 16569
imp 16570 89
imp 16571 89
all 16572
imp 16573 89
imp 3024 16574
imp 16535 16575
imp 4171 16576
= 231 667
imp 16578 89
all 16579
imp 16580 89
= 59 674
imp 16582 89
all 16583
imp 16584 89
imp 472 16585
imp 235 16586
all 16587
= 5 15762
imp 16589 89
all 16590
imp 16591 89
imp 16592 89
imp 15761 16593
imp 16594 89
= 674 15244
imp 16596 89
all 16597
imp 16598 89
imp 16599 89
imp 15242 16600
imp 16601 89
= 112 15244
imp 16603 89
all 16604
imp 16605 89
imp 16606 89
imp 15242 16607
imp 16608 89
imp 16602 16609
imp 666 16610
all 16611
all 16612
imp 16613 89
imp 16595 16614
imp 16615 89
imp 16616 89
all 16617
imp 16618 89
imp 4649 16619
imp 16588 16620
imp 16581 16621
all 16622
= 840 676
imp 16624 89
all 16625
imp 16626 89
imp 16627 89
imp 673 16628
imp 16629 89
imp 16630 690
imp 666 16631
all 16632
all 16633
imp 16634 89
imp 662 16635
imp 16636 89
imp 16637 89
all 16638
imp 16639 89
imp 472 16640
imp 655 16641
imp 286 16642
all 16643
all 16644
spec 706 5 2311
spec 16645 112 16646
spec 16623 17 16647
spec 16577 1 16648
mp 530 16649 2311
= 8 674
imp 16651 89
all 16652
imp 16653 89
imp 16654 16532
imp 235 16655
spec 16656 1 2311
mp 235 16657 2311
= 128 667
imp 16659 89
all 16660
imp 16661 89
= 25 535
imp 16663 89
all 16664
imp 16665 89
imp 5885 108
imp 16666 16667
spec 125 1 2311
spec 124 112 16669
spec 16668 535 16670
mp 534 16671 2311
mp 16662 16672 2311
mp 4649 16658 16673
intro 16674
intro 16675
gen 16676
mp 542 16650 16677
= 2575 127
imp 16679 89
all 16680
imp 16681 89
imp 14413 108
imp 15391 16683
spec 124 667 16669
spec 16684 112 16685
* 348 674
s 16687
= 7 16688
imp 16689 89
all 16690
imp 16691 89
* 1 16688
+ 16693 5
= 840 16694
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 16692 16699
imp 16700 89
= 8 840
imp 16702 89
all 16703
imp 16704 89
imp 16701 16705
= 8 873
imp 16707 89
all 16708
imp 16709 89
imp 882 16710
all 16711
= 8 1111
imp 16713 89
all 16714
imp 16715 89
imp 15750 16716
all 16717
all 16718
spec 711 667 2311
spec 16719 535 16720
spec 16712 17 16721
spec 16706 1 16722
mp 15190 16723 2311
mp 16654 16686 16724
mp 16682 16725 2311
mp 534 16678 16726
imp 15274 16564
imp 13859 16728
all 16729
all 16730
imp 16731 89
all 16732
imp 16733 89
spec 16732 1 2311
= 5 535
imp 16736 89
= 815 674
imp 16738 89
all 16739
imp 16740 89
= 667 15863
imp 16742 89
all 16743
imp 16744 89
imp 16745 89
imp 15862 16746
imp 16747 89
= 127 15863
imp 16749 89
all 16750
imp 16751 89
imp 16752 89
imp 15862 16753
imp 16754 89
imp 16748 16755
imp 16741 16756
= 535 15244
imp 16758 89
all 16759
imp 16760 89
imp 16761 89
imp 15242 16762
imp 16763 89
imp 16602 16764
imp 1191 16765
all 16766
spec 16767 5 2311
spec 16757 1 16768
mp 833 16769 2311
* 243 1111
s 16771
= 7 16772
imp 16773 89
all 16774
imp 16775 89
* 1 16772
+ 16777 5
= 1254 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16776 16783
imp 16784 89
imp 16785 16748
imp 16741 16786
imp 15298 16602
imp 1191 16788
all 16789
spec 16790 5 2311
spec 16787 1 16791
mp 833 16792 2311
mp 15251 16793 2311
mp 16278 16770 16794
intro 16795
spec 15393 535 15394
spec 15400 535 15401
mp 927 16798 2311
mp 6478 16797 16799
mp 16737 16800 2311
mp 833 16796 16801
mp 16162 2311 16802
intro 16803
* 6 840
s 16805
= 169 16806
imp 16807 89
all 16808
imp 16809 89
* 1 16806
+ 16811 17
= 127 16812
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 16810 16817
imp 16818 89
subst 2178 5 535 2311 4914
* 923 873
s 16821
= 7 16822
imp 16823 89
all 16824
imp 16825 89
* 1 16822
+ 16827 5
= 1111 16828
imp 16829 89
all 16830
imp 16831 89
imp 16832 89
imp 16826 16833
imp 16834 89
* 1097 840
s 16836
= 7 16837
imp 16838 89
all 16839
imp 16840 89
* 1 16837
+ 16842 5
= 127 16843
imp 16844 89
all 16845
imp 16846 89
imp 16847 89
imp 16841 16848
imp 16849 89
= 349 16822
imp 16851 89
all 16852
imp 16853 89
+ 16827 127
= 1111 16855
imp 16856 89
all 16857
imp 16858 89
imp 16859 89
imp 16854 16860
imp 16861 89
* 1097 1111
s 16863
= 1121 16864
imp 16865 89
all 16866
imp 16867 89
* 1 16864
+ 16869 535
= 1254 16870
imp 16871 89
all 16872
imp 16873 89
imp 16874 89
imp 16868 16875
imp 16876 89
= 7 16864
imp 16878 89
all 16879
imp 16880 89
+ 16869 5
= 1254 16882
imp 16883 89
all 16884
imp 16885 89
imp 16886 89
imp 16881 16887
imp 16888 89
imp 16889 7157
imp 16877 16890
* 1297 1254
s 16892
= 169 16893
imp 16894 89
all 16895
imp 16896 89
* 1 16893
+ 16898 17
= 1159 16899
imp 16900 89
all 16901
imp 16902 89
imp 16903 89
imp 16897 16904
imp 16905 89
= 7 16893
imp 16907 89
all 16908
imp 16909 89
+ 16898 5
= 1159 16911
imp 16912 89
all 16913
imp 16914 89
imp 16915 89
imp 16910 16916
imp 16917 89
imp 16918 104
imp 16906 16919
all 16920
* 243 1159
s 16922
= 169 16923
imp 16924 89
all 16925
imp 16926 89
* 1 16923
+ 16928 17
= 1122 16929
imp 16930 89
all 16931
imp 16932 89
imp 16933 89
imp 16927 16934
imp 16935 89
= 7 16923
imp 16937 89
all 16938
imp 16939 89
+ 16928 5
= 1122 16941
imp 16942 89
all 16943
imp 16944 89
imp 16945 89
imp 16940 16946
imp 16947 89
imp 16948 104
imp 16936 16949
all 16950
all 16951
= 1151 621
imp 16953 89
all 16954
imp 16955 89
imp 16956 89
imp 619 16957
imp 16958 89
= 1151 767
imp 16960 89
all 16961
imp 16962 89
imp 16963 89
imp 766 16964
imp 16965 89
imp 16966 104
imp 16959 16967
all 16968
all 16969
all 16970
spec 780 873 2311
spec 16971 840 16972
spec 16952 535 16973
spec 16921 112 16974
spec 16891 1 16975
mp 16862 16976 2311
mp 16835 16977 2311
subst 16850 112 1 16978 2311
intro 16979
* 6 1111
s 16981
= 169 16982
imp 16983 89
all 16984
imp 16985 89
* 1 16982
+ 16987 17
= 1254 16988
imp 16989 89
all 16990
imp 16991 89
imp 16992 89
imp 16986 16993
imp 16994 89
subst 4216 535 5 16820 13641
subst 16995 5 535 16996 2311
mp 16835 16980 16997
subst 16819 535 5 16820 16998
mp 16162 2311 16999
intro 17000
mp 16737 16804 17001
intro 17002
dne 17003
intro 17004
intro 17005
gen 17006
gen 17007
mp 16501 16735 17008
intro 17009
intro 17010
mp 16523 2311 2311
intro 17012
intro 17013
mp 16525 2311 17014
intro 17015
dne 17016
mp 16523 17011 17017
intro 17018
mp 16519 2311 2311
intro 17020
intro 17021
mp 16525 2311 17022
intro 17023
dne 17024
mp 16519 17019 17025
intro 17026
mp 16526 17027 2311
mp 16734 2311 17028
intro 17029
gen 17030
mp 16528 16727 17031
intro 17032
dne 17033
mp 16504 2311 17034
intro 17035
gen 17036
mp 16480 16497 17037
intro 17038
dne 17039
mp 16478 2311 17040
intro 17041
gen 17042
mp 16400 16467 17043
intro 17044
dne 17045
intro 17046
= 25 168
imp 17048 89
all 17049
imp 17050 89
imp 186 108
imp 17051 17052
spec 124 193 16669
spec 17053 17 17054
spec 102 1 2311
mp 102 17055 17056
mp 265 17057 2311
mp 472 17047 17058
intro 17059
intro 17060
gen 17061
mp 16420 16466 17062
mp 16403 16407 17063
intro 17064
intro 17065
intro 17066
gen 17067
gen 17068
gen 17069
gen 17070
mp 814 16394 17071
intro 17072
+ 629 5
= 17074 535
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 766 17079
imp 17080 89
+ 629 17
= 17082 535
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
imp 619 17087
imp 17088 89
= 815 16506
imp 17090 89
all 17091
imp 17092 89
* 16506 1
+ 17094 112
= 17095 667
imp 17096 89
all 17097
imp 17098 89
imp 17099 89
imp 17093 17100
imp 17101 89
= 7 16506
imp 17103 89
all 17104
imp 17105 89
+ 17094 5
= 17107 667
imp 17108 89
all 17109
imp 17110 89
imp 17111 89
imp 17106 17112
imp 17113 89
imp 17114 2218
imp 17102 17115
* 16537 1
+ 17117 17
= 17118 674
imp 17119 89
all 17120
imp 17121 89
imp 17122 89
imp 16541 17123
imp 17124 89
= 7 16537
imp 17126 89
all 17127
imp 17128 89
+ 17117 5
= 17130 674
imp 17131 89
all 17132
imp 17133 89
imp 17134 89
imp 17129 17135
imp 17136 89
imp 17137 104
imp 17125 17138
all 17139
= 737 840
imp 17141 89
all 17142
imp 17143 89
imp 17144 89
imp 736 17145
imp 17146 89
= 249 840
imp 17148 89
all 17149
imp 17150 89
imp 17151 89
imp 247 17152
imp 17153 89
imp 17154 104
imp 17147 17155
all 17156
all 17157
spec 756 127 2311
spec 17158 388 17159
spec 17140 5 17160
spec 17116 1 17161
+ 16511 5
= 667 17163
imp 17164 89
all 17165
imp 17166 89
imp 17167 89
imp 17106 17168
imp 17169 89
imp 17170 17114
* 669 1
+ 17172 5
= 17173 674
imp 17174 89
all 17175
imp 17176 89
imp 17177 89
imp 673 17178
imp 17179 89
imp 683 17180
all 17181
= 840 395
imp 17183 89
all 17184
imp 17185 89
imp 17186 89
imp 393 17187
imp 17188 89
= 492 840
imp 17190 89
all 17191
imp 17192 89
imp 17193 89
imp 393 17194
imp 17195 89
imp 17189 17196
all 17197
all 17198
spec 761 127 2311
spec 17199 112 17200
spec 17182 17 17201
spec 17171 5 17202
mp 628 17203 2311
mp 17089 17162 17204
spec 17171 1 17202
mp 774 17206 2311
mp 17081 17205 17207
intro 17208
intro 17209
gen 17210
gen 17211
gen 17212
gen 17213
gen 17214
mp 781 17073 17215
intro 17216
mp 393 2311 2311
intro 17218
intro 17219
mp 401 2311 17220
intro 17221
dne 17222
mp 393 2311 17223
mp 399 2311 2311
intro 17225
intro 17226
mp 401 2311 17227
intro 17228
dne 17229
spec 17084 1 2311
* 587 5
+ 17232 17
= 17233 1
subst 4187 127 395 2311 4767
= 17233 42
= 629 620
spec 66 389 2311
spec 17237 1 17238
refl 492
law 17240
subst 17236 491 394 17239 17241
subst 17234 395 127 17235 17242
mp 493 17231 17243
intro 17244
mp 17086 2311 17245
intro 17246
gen 17247
mp 398 17230 17248
intro 17249
dne 17250
mp 496 17224 17251
intro 17252
intro 17253
gen 17254
gen 17255
gen 17256
gen 17257
mp 762 17217 17258
intro 17259
imp 723 89
all 17261
+ 718 17
= 719 17263
= 3760 5115
imp 17265 7045
spec 4759 17 4760
spec 17266 718 17267
+ 9485 127
= 17269 1
+ 8350 112
+ 9485 112
= 17271 17272
imp 472 2218
imp 121 17274
spec 214 5 2311
spec 17275 1 17276
= 815 713
imp 17278 89
all 17279
imp 17280 89
= 349 923
imp 17282 89
all 17283
imp 17284 89
+ 1027 112
= 17286 667
+ 8350 127
= 17288 667
imp 17289 204
imp 17287 17290
imp 17285 17291
= 1121 1097
imp 17293 89
all 17294
imp 17295 89
+ 1195 127
= 17297 674
+ 9855 535
= 17299 674
imp 17300 204
imp 17298 17301
imp 17296 17302
all 17303
= 2434 1297
imp 17305 89
all 17306
imp 17307 89
+ 1879 535
= 17309 840
+ 9717 17
= 17311 840
imp 17312 204
imp 17310 17313
imp 17308 17314
all 17315
all 17316
+ 1298 112
= 17318 873
* 1297 1
+ 17320 17
= 17321 873
imp 17322 204
imp 17319 17323
imp 6116 17324
all 17325
all 17326
all 17327
all 4690
spec 731 535 2311
spec 17329 127 17330
spec 17328 17 17331
spec 17317 112 17332
spec 17304 1 17333
spec 17292 5 17334
mp 17281 17335 2311
mp 723 17336 2311
mp 720 17337 2311
mp 108 17277 17338
= 17269 667
= 17271 667
imp 17341 472
imp 17340 17342
imp 2483 17343
+ 1195 535
= 17345 674
+ 9855 127
= 17347 674
imp 17348 204
imp 17346 17349
imp 2657 17350
all 17351
+ 1879 667
= 17353 840
imp 17354 17313
imp 2816 17355
all 17356
all 17357
spec 17328 112 17331
spec 17358 17 17359
spec 17352 5 17360
spec 17344 1 17361
mp 717 17362 2311
mp 720 17363 2311
mp 723 17364 2311
mp 204 17339 17365
subst 2178 5 1 17366 4914
subst 4921 1 5 17367 4923
refl 17263
law 17369
subst 17273 5 1 17368 17370
= 1 17286
refl 722
law 17373
subst 17372 722 535 2311 17374
subst 3761 722 17263 17371 17375
subst 17270 535 17263 17376 2311
mp 17264 17268 17377
mp 5938 2311 17378
intro 17379
gen 17380
mp 17262 2311 17381
intro 17382
dne 17383
mp 37 2311 17384
intro 17385
gen 17386
mp 740 2311 17387
intro 17388
dne 17389
intro 17390
mp 748 2311 2311
intro 17392
intro 17393
mp 750 2311 17394
intro 17395
dne 17396
mp 748 17391 17397
intro 17398
mp 247 2311 2311
intro 17400
intro 17401
mp 750 2311 17402
intro 17403
dne 17404
mp 247 17399 17405
intro 17406
mp 751 17407 2311
intro 17408
mp 741 2311 2311
intro 17410
intro 17411
mp 743 2311 17412
intro 17413
dne 17414
mp 741 17409 17415
intro 17416
mp 736 2311 2311
intro 17418
intro 17419
mp 743 2311 17420
intro 17421
dne 17422
mp 736 17417 17423
intro 17424
mp 744 17425 2311
intro 17426
intro 17427
gen 17428
gen 17429
gen 17430
gen 17431
mp 757 17260 17432
intro 17433
s 17269
+ 17435 1
= 17436 17269
imp 17437 89
all 17438
imp 17439 89
spec 181 719 2311
+ 17286 1
= 17442 17269
imp 17443 89
all 17444
imp 17445 89
= 17436 17286
imp 17447 89
all 17448
imp 17449 89
+ 9488 535
s 17451
+ 17452 1
+ 9484 127
= 17453 17454
imp 17455 89
all 17456
imp 17457 89
+ 17454 1
= 17459 5
imp 17460 89
all 17461
imp 17462 89
= 17453 5
imp 17464 89
all 17465
imp 17466 89
imp 17463 17467
imp 17458 17468
* 1097 127
+ 17470 667
s 17471
+ 17472 1
= 17473 17
imp 17474 89
all 17475
imp 17476 89
= 17473 5
imp 17478 89
all 17479
imp 17480 89
imp 108 17481
imp 17477 17482
all 17483
s 719
spec 125 17485 2311
spec 17484 722 17486
spec 17469 719 17487
+ 9485 713
+ 17489 1
= 17490 17286
imp 17491 89
all 17492
imp 17493 89
= 17436 17489
imp 17495 89
all 17496
imp 17497 89
+ 9488 923
= 17453 17499
imp 17500 89
all 17501
imp 17502 89
+ 17499 1
= 17504 5
imp 17505 89
all 17506
imp 17507 89
imp 17508 17467
imp 17503 17509
+ 718 348
spec 17484 17511 17486
spec 17510 722 17512
+ 9485 348
+ 17514 1
= 17515 17489
imp 17516 89
all 17517
imp 17518 89
= 17436 17514
imp 17520 89
all 17521
imp 17522 89
+ 9488 713
= 17453 17524
imp 17525 89
all 17526
imp 17527 89
+ 17524 1
= 17529 5
imp 17530 89
all 17531
imp 17532 89
imp 17533 17467
imp 17528 17534
+ 718 243
spec 17484 17536 17486
spec 17535 17511 17537
= 17485 17536
= 17435 1
imp 17540 17467
spec 110 17485 2311
spec 17541 17536 17542
= 1 17514
addS 718 112
law 17545
refl 17536
law 17547
subst 17544 17536 17485 17546 17548
mp 17539 17543 17549
mp 17523 17538 17550
+ 9485 1
= 17552 9485
imp 17553 89
all 17554
imp 17555 89
+ 9488 1
= 17557 9488
imp 17558 89
all 17559
imp 17560 89
+ 9488 5
= 17529 17562
imp 17563 89
all 17564
imp 17565 89
imp 2419 17566
imp 17561 17567
+ 17470 1
= 17569 17470
imp 17570 89
all 17571
imp 17572 89
+ 17470 17
+ 17574 1
+ 17470 5
= 17575 17576
imp 17577 89
all 17578
imp 17579 89
imp 108 17580
imp 17573 17581
all 17582
+ 15565 1
= 17584 112
imp 17585 89
all 17586
imp 17587 89
+ 15565 17
+ 17589 1
= 17590 135
imp 17591 89
all 17592
imp 17593 89
imp 108 17594
imp 17588 17595
all 17596
all 17597
spec 144 718 2311
spec 17598 718 17599
spec 17583 243 17600
spec 17568 348 17601
spec 92 718 2311
mp 17556 17602 17603
mp 717 17604 2311
mp 17519 17551 17605
mp 17498 17513 17606
+ 1027 1
= 17608 17286
imp 17609 89
all 17610
imp 17611 89
= 17490 1027
imp 17613 89
all 17614
imp 17615 89
= 17504 9484
imp 17617 89
all 17618
imp 17619 89
+ 9484 1
= 17621 5
imp 17622 89
all 17623
imp 17624 89
imp 17625 17508
imp 17620 17626
+ 17470 1097
+ 17628 1
= 17629 17
imp 17630 89
all 17631
imp 17632 89
= 17629 5
imp 17634 89
all 17635
imp 17636 89
imp 108 17637
imp 17633 17638
all 17639
spec 125 17511 2311
spec 17640 721 17641
spec 17627 722 17642
* 713 168
+ 17644 1
= 17645 1027
imp 17646 89
all 17647
imp 17648 89
= 17490 17644
imp 17650 89
all 17651
imp 17652 89
* 923 243
= 17504 17654
imp 17655 89
all 17656
imp 17657 89
+ 17654 1
= 17659 5
imp 17660 89
all 17661
imp 17662 89
imp 17663 17508
imp 17658 17664
* 348 6
spec 17640 17666 17641
spec 17665 721 17667
= 17511 17666
= 17489 1
imp 17670 17508
spec 110 17511 2311
spec 17671 17666 17672
= 1 17644
mulS 348 5
law 17675
refl 17666
law 17677
subst 17674 17666 17511 17676 17678
mp 17669 17673 17679
mp 17653 17668 17680
= 17659 1195
imp 17682 89
all 17683
imp 17684 89
imp 3132 17685
imp 14568 17686
= 1098 1097
imp 17688 89
all 17689
imp 17690 89
+ 8353 1
= 17692 1879
imp 17693 89
all 17694
imp 17695 89
imp 108 17696
imp 17691 17697
all 17698
* 1297 17
+ 17700 1
= 17701 148
imp 17702 89
all 17703
imp 17704 89
imp 108 17705
imp 2741 17706
all 17707
all 17708
spec 157 348 2311
spec 17709 348 17710
spec 17699 6 17711
spec 17687 1 17712
mp 3197 17713 3245
mp 186 17714 2311
mp 17649 17681 17715
mp 17616 17643 17716
= 722 722
spec 17610 17 2311
mp 17718 17719 17374
intro 17720
mp 17612 17717 17721
mp 17494 17607 17722
mp 17450 17488 17723
= 722 719
= 17286 1
imp 17726 17463
spec 110 722 2311
spec 17727 719 17728
= 1 17269
refl 719
law 17731
subst 17730 719 535 2311 17732
subst 17726 535 719 17733 2311
mp 17725 17729 17734
mp 17446 17724 17735
mp 17440 17441 17736
intro 17737
imp 204 89
spec 342 1 2311
spec 341 5 17740
mp 17739 17741 2311
mp 186 17738 17742
intro 17743
dne 17744
intro 17745
intro 17746
intro 17747
gen 17748
gen 17749
gen 17750
gen 17751
gen 17752
gen 17753
mp 732 17434 17754
intro 17755
+ 5 394
= 17757 127
spec 16664 394 2311
* 5 587
+ 17 17760
= 17761 1
= 25 42
spec 15 5 2311
spec 17763 394 17764
subst 17762 395 127 17235 17765
mp 17758 17759 17766
intro 17767
mp 16666 2311 17768
intro 17769
gen 17770
mp 398 17230 17771
intro 17772
dne 17773
intro 17774
gen 17775
gen 17776
gen 17777
gen 17778
mp 712 17756 17779
intro 17780
s 4714
* 17782 1
* 16506 17
s 17784
= 17783 17785
imp 17786 89
all 17787
imp 17788 89
imp 290 17789
all 17790
imp 17791 89
all 17792
imp 204 539
imp 235 17794
all 17795
* 6 667
s 17797
* 17798 1
* 15177 17
s 17800
= 17799 17801
imp 17802 89
all 17803
imp 17804 89
imp 265 17805
all 17806
imp 17807 89
all 17808
imp 17809 89
imp 17796 17810
imp 530 17811
spec 601 17 2311
spec 17812 5 17813
mp 286 17814 2311
mp 655 17815 2311
+ 16511 112
= 5 17817
imp 17818 89
all 17819
imp 17820 89
imp 17821 89
imp 17093 17822
imp 17823 89
imp 849 16162
imp 833 17825
all 17826
all 17827
imp 17828 89
imp 17824 17829
imp 17830 89
imp 17831 89
all 17832
imp 17833 89
s 17232
* 586 535
+ 17836 17
* 17835 17837
+ 535 17838
= 17839 621
imp 17840 89
all 17841
imp 17842 89
imp 17843 89
imp 619 17844
imp 17845 89
* 16537 112
s 17847
* 16536 674
+ 17849 127
* 17848 17850
+ 674 17851
= 17852 676
imp 17853 89
all 17854
imp 17855 89
imp 17856 89
imp 673 17857
imp 17858 89
imp 683 17859
imp 666 17860
all 17861
all 17862
imp 17863 89
imp 17846 17864
imp 17865 89
s 491
* 388 127
+ 17868 5
* 17867 17869
+ 127 17870
spec 17832 17871 2311
= 25 586
imp 17873 89
all 17874
imp 17875 89
imp 121 15399
spec 175 5 2311
spec 17877 388 17878
= 128 586
imp 17880 89
all 17881
imp 17882 89
= 25 127
imp 17884 89
all 17885
imp 17886 89
imp 5885 121
imp 4642 17888
= 128 17
imp 17890 89
all 17891
imp 17892 89
imp 108 785
imp 17893 17894
all 17895
spec 125 5 2311
spec 17896 112 17897
spec 17889 388 17898
mp 17887 17899 2311
+ 3987 1
= 17901 586
imp 17902 89
all 17903
imp 17904 89
= 128 3987
imp 17906 89
all 17907
imp 17908 89
* 51 535
= 2140 17910
imp 17911 89
all 17912
imp 17913 89
+ 17910 1
= 17915 5
imp 17916 89
all 17917
imp 17918 89
imp 17919 5885
imp 17914 17920
= 1105 17
imp 17922 89
all 17923
imp 17924 89
imp 108 3785
imp 17925 17926
all 17927
spec 125 112 2311
spec 17928 3985 17929
spec 17921 388 17930
= 112 3985
imp 7157 5885
spec 110 112 2311
spec 17933 3985 17934
= 1 3987
refl 3985
law 17937
subst 17936 3985 112 3993 17938
mp 17932 17935 17939
mp 17909 17931 17940
= 17915 718
imp 17942 89
all 17943
imp 17944 89
imp 5885 17945
imp 4594 17946
+ 5134 1
= 17948 1027
imp 17949 89
all 17950
imp 17951 89
imp 108 17952
imp 3201 17953
all 17954
= 17948 148
imp 17956 89
all 17957
imp 17958 89
imp 108 17959
imp 286 17960
all 17961
all 17962
spec 157 51 2311
spec 17963 168 17964
spec 17955 112 17965
spec 17947 112 17966
mp 4590 17967 14183
spec 92 112 2311
mp 3686 17968 17969
mp 17905 17941 17970
mp 17883 17900 17971
mp 17876 17879 17972
mp 619 2311 17973
* 1 17869
+ 17975 127
* 17976 389
+ 17977 5
= 17871 17978
spec 17841 17976 2311
s 629
* 17981 17837
+ 535 17982
* 1 17837
+ 17984 535
* 17985 587
+ 17986 17
= 17983 17987
s 17094
* 16505 667
+ 17990 5
* 17989 17991
+ 667 17992
* 1 17991
+ 17994 667
* 17995 16506
+ 17996 5
= 17993 17997
all 17998
s 17117
* 16536 17
+ 18001 5
* 18000 18002
+ 17 18003
* 1 18002
+ 18005 17
* 18006 16537
+ 18007 5
= 18004 18008
all 18009
all 18010
spec 614 388 2311
spec 18011 127 18012
spec 17999 5 18013
spec 17988 1 18014
mp 17979 17980 18015
intro 18016
mp 17843 17974 18017
intro 18018
mp 17846 2311 18019
= 17172 17851
imp 18021 89
all 18022
imp 18023 89
* 15725 1
= 18025 5
imp 18026 89
all 18027
imp 18028 89
= 13250 15762
imp 18030 89
all 18031
imp 18032 89
imp 18033 89
imp 15761 18034
imp 18035 89
imp 18029 18036
imp 15769 18037
+ 17990 112
* 17785 18039
= 169 15771
imp 18041 89
all 18042
imp 18043 89
+ 15776 17
= 873 18045
imp 18046 89
all 18047
imp 18048 89
imp 18049 89
imp 18044 18050
imp 18051 89
* 15771 1
= 18053 5
imp 18054 89
all 18055
imp 18056 89
+ 873 5
= 18058 18045
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 18044 18063
imp 18064 89
imp 18057 18065
imp 18052 18066
all 18067
= 169 16286
imp 18069 89
all 18070
imp 18071 89
+ 16291 17
= 1111 18073
imp 18074 89
all 18075
imp 18076 89
imp 18077 89
imp 18072 18078
imp 18079 89
* 16286 1
= 18081 5
imp 18082 89
all 18083
imp 18084 89
+ 1111 5
= 18086 18073
imp 18087 89
all 18088
imp 18089 89
imp 18090 89
imp 18072 18091
imp 18092 89
imp 18085 18093
imp 18080 18094
all 18095
all 18096
= 1254 621
imp 18098 89
all 18099
imp 18100 89
imp 18101 89
imp 619 18102
imp 18103 89
+ 1254 5
= 18105 621
imp 18106 89
all 18107
imp 18108 89
imp 18109 89
imp 619 18110
imp 18111 89
imp 633 18112
imp 18104 18113
all 18114
all 18115
all 18116
spec 647 667 2311
spec 18117 535 18118
spec 18097 5 18119
spec 18068 1 18120
spec 18038 18040 18121
mp 683 18122 2311
= 17172 17848
imp 18124 89
all 18125
imp 18126 89
* 923 674
s 18128
* 18129 127
s 18130
= 18025 18131
imp 18132 89
all 18133
imp 18134 89
* 18131 5
= 18025 18136
imp 18137 89
all 18138
imp 18139 89
imp 18135 18140
= 18053 17
imp 18142 89
all 18143
imp 18144 89
= 18053 69
imp 18146 89
all 18147
imp 18148 89
imp 18145 18149
all 18150
spec 457 17782 2311
spec 18151 17785 18152
spec 18141 18039 18153
* 6 674
s 18155
* 18156 1
= 18157 18131
imp 18158 89
all 18159
imp 18160 89
imp 4175 18161
spec 18162 5 2311
mp 666 18163 2311
mp 18127 18154 18164
mp 18024 18123 18165
intro 18166
intro 18167
gen 18168
gen 18169
mp 17863 18020 18170
intro 18171
mp 17866 17872 18172
intro 18173
mp 17834 2311 18174
intro 18175
gen 18176
mp 17793 17816 18177
intro 18178
dne 18179
intro 18180
intro 18181
intro 18182
gen 18183
gen 18184
gen 18185
gen 18186
mp 707 17781 18187
intro 18188
mp 619 2311 2311
intro 18190
intro 18191
mp 627 2311 18192
intro 18193
dne 18194
mp 619 2311 18195
mp 625 2311 2311
intro 18197
intro 18198
mp 627 2311 18199
intro 18200
dne 18201
+ 667 17
= 18203 17817
imp 18204 89
all 18205
imp 18206 89
= 17094 17
imp 18208 89
all 18209
+ 16542 127
= 1612 18211
imp 18212 89
all 18213
imp 18214 89
* 8 16506
+ 18216 112
= 18203 18217
spec 18213 8 2311
* 18 16537
+ 18220 127
= 5115 18221
* 5 16506
+ 18223 112
subst 13470 667 18224 2311 13578
* 17 16537
+ 18226 127
+ 18227 1
= 18228 18221
* 16537 5
= 1 18230
refl 17094
law 18232
subst 18231 17094 17 2311 18233
subst 2159 17 17094 18234 4963
+ 18227 18230
= 18236 1
* 1 10114
+ 7181 112
+ 10115 18239
+ 5 18240
+ 4821 18241
+ 18238 18242
+ 1 18243
= 1 18221
= 18221 1
+ 10115 7181
+ 5 18247
+ 4821 18248
+ 18238 18249
+ 1 18250
+ 18251 112
+ 10135 7183
+ 17 18253
+ 8168 18254
+ 11332 18255
+ 5 18256
+ 18257 127
= 18258 1
+ 18250 112
+ 1 18260
+ 18256 127
+ 5 18262
= 18263 8
= 18262 1
+ 18249 112
+ 18238 18266
+ 18255 127
+ 11332 18268
+ 11332 1
= 18269 18270
= 18268 1
+ 18248 112
+ 4821 18273
+ 18254 127
+ 8168 18275
+ 8168 1
= 18276 18277
= 18275 1
+ 18247 112
+ 5 18280
+ 18253 127
+ 17 18282
= 18283 25
+ 18253 1
+ 7183 1
+ 10135 18286
= 18285 18287
+ 10271 5
+ 18289 1
+ 10271 8
= 18290 18291
all 18292
spec 23 10115 2311
spec 18293 7181 18294
spec 18288 112 18295
refl 18281
law 18297
subst 18284 18280 18240 18296 18298
+ 18254 1
+ 17 18285
= 18300 18301
spec 5720 18247 5721
spec 18302 112 18303
subst 18279 18281 18241 18299 18304
refl 18274
law 18306
subst 18278 18273 18241 18305 18307
+ 18255 1
+ 8168 18300
= 18309 18310
+ 8170 5
+ 18312 1
+ 8170 8
= 18313 18314
all 18315
spec 23 4821 2311
spec 18316 18248 18317
spec 18311 112 18318
subst 18272 18274 18242 18308 18319
refl 18267
law 18321
subst 18271 18266 18242 18320 18322
+ 18256 1
+ 11332 18309
= 18324 18325
+ 11339 5
+ 18327 1
+ 11339 8
= 18328 18329
all 18330
spec 23 18238 2311
spec 18331 18249 18332
spec 18326 112 18333
subst 18265 18267 18243 18323 18334
refl 18261
law 18336
subst 18264 18260 18243 18335 18337
+ 18257 1
+ 5 18324
= 18339 18340
spec 22 18250 5197
spec 18341 112 18342
subst 18259 18261 18244 18338 18343
= 18221 3760
= 18220 1
+ 10114 535
+ 51 18347
* 13 18348
+ 10106 667
+ 51 18350
* 5705 18351
= 18352 1
+ 18238 4821
+ 1 18354
+ 18355 18248
+ 11332 8168
+ 5 18357
+ 18358 18254
= 18359 1
+ 18354 18248
+ 1 18361
+ 18357 18254
+ 5 18363
= 18364 8
+ 18357 1
+ 11332 18277
= 18366 18367
spec 18331 4821 18332
spec 18368 18248 18369
refl 18362
law 18371
subst 18365 18361 18250 18370 18372
+ 18358 1
+ 5 18366
= 18374 18375
spec 22 18354 5197
spec 18376 18248 18377
subst 18360 18362 18251 18373 18378
* 1 18348
* 5 18348
+ 18380 18381
* 5 18351
* 17 18351
+ 18383 18384
= 18385 1
+ 18355 18381
+ 18358 18384
= 18388 18374
= 18384 1
* 5 18347
+ 5738 18391
* 17 18350
+ 5053 18393
= 18394 1
+ 5 18391
+ 17 18393
= 18397 25
+ 10106 1
* 17 18399
+ 10135 70
= 18400 18401
spec 5753 10114 5754
spec 18402 535 18403
refl 18396
law 18405
subst 18398 18391 18247 18404 18406
+ 1 18393
= 18394 18408
refl 18392
law 18410
subst 18409 5738 5 5743 18411
subst 18395 18396 18248 18407 18412
spec 5749 18347 5755
subst 18390 18392 18248 18413 18414
refl 18387
law 18416
subst 18389 18381 18248 18415 18417
+ 1 18384
= 18385 18419
= 18383 1
* 1 18347
+ 52 18422
* 5 18350
+ 5738 18424
= 18425 1
+ 1 18422
+ 5 18424
= 18428 8
* 5 18399
+ 11332 59
= 18430 18431
spec 74 1 2311
spec 73 10114 18433
spec 18432 535 18434
refl 18427
law 18436
subst 18429 18422 18354 18435 18437
+ 1 18424
= 18425 18439
refl 18423
law 18441
subst 18440 52 1 7002 18442
subst 18426 18427 18355 18438 18443
* 5 231
+ 5738 59
= 18445 18446
spec 73 51 18433
spec 18447 18347 18448
subst 18421 18423 18355 18444 18449
refl 18382
law 18451
subst 18420 18380 18355 18450 18452
subst 18386 18387 18356 18418 18453
* 5705 1
+ 59 70
= 18455 18456
spec 79 5 5156
spec 18457 18348 18458
subst 18353 18382 18356 18454 18459
subst 18353 18356 18251 18379 18460
* 13 16506
* 5705 16537
= 18463 18455
= 16537 1
+ 18347 51
+ 18350 51
= 18467 1
+ 10114 3809
+ 10106 231
+ 51 18399
= 18470 18471
+ 10137 8
+ 10137 1
+ 5 18474
= 18473 18475
all 18476
spec 34 10114 2311
spec 18477 51 18478
spec 18472 535 18479
+ 10114 3051
+ 10106 9188
= 18482 18399
refl 18481
law 18484
subst 18483 3051 3809 9317 18485
+ 18350 1
+ 10106 1105
= 18487 18488
+ 10137 5
+ 18490 1
= 18491 18473
all 18492
spec 23 10114 2311
spec 18493 535 18494
spec 18489 51 18495
subst 18468 18481 18469 18486 18496
subst 18468 18469 18348 18480 18497
s 18347
= 1 18467
+ 18347 0
s 18501
+ 18350 0
s 18503
= 18504 193
add0 18347
law 18506
refl 18502
law 18508
subst 18505 18501 18347 18507 18509
addS 18347 0
law 18511
subst 18468 18502 18499 18510 18512
refl 18466
law 18514
subst 18500 18466 18499 18513 18515
= 16537 193
= 16536 1
* 3053 535
* 3809 667
= 18520 1
+ 535 10114
spec 9315 10114 9316
+ 17910 10114
+ 13270 10106
+ 1 10106
= 18525 18526
spec 56 535 2311
refl 18524
law 18529
subst 18527 17910 535 18528 18530
= 11287 11289
spec 4009 127 4010
spec 18532 535 18533
subst 18521 18524 18522 18531 18534
subst 18521 18522 18347 18523 18535
= 16536 7174
refl 16505
law 18538
subst 18537 348 3053 3077 18539
subst 18518 18519 18347 18536 18540
refl 16506
law 18542
subst 18517 16505 18347 18541 18543
subst 18465 18499 18466 18516 18544
subst 18465 18466 18348 18498 18545
refl 18462
law 18547
subst 18464 16506 18348 18546 18548
= 18220 16542
spec 17763 1 17764
refl 18216
law 18552
subst 18550 8 13 18551 18553
subst 18346 18462 18349 18549 18554
subst 18346 18349 18251 18461 18555
refl 18217
law 18557
subst 18345 18216 18251 18556 18558
subst 18246 18252 18244 18344 18559
subst 18245 18217 18244 18560 18558
+ 18241 18355
+ 7183 127
+ 10135 18563
+ 17 18564
+ 18565 18358
= 18566 1
+ 4821 18240
+ 18238 18568
+ 1 18569
+ 5 18570
+ 8168 18564
+ 11332 18572
+ 5 18573
+ 17 18574
= 18575 1
+ 5 18569
+ 1 18577
+ 17 18573
+ 5 18579
= 18580 8
= 18579 1
+ 5 18568
+ 18238 18583
+ 17 18572
+ 11332 18585
= 18586 18270
+ 17 18277
+ 8168 25
= 18588 18589
+ 5 113
= 5718 18591
all 18592
spec 34 5 2311
spec 18593 4821 18594
spec 18590 18240 18595
refl 18584
law 18597
subst 18587 18583 18242 18596 18598
+ 17 18270
+ 11332 25
= 18600 18601
spec 18593 18238 18594
spec 18602 18568 18603
subst 18582 18584 18243 18599 18604
refl 18578
law 18606
subst 18581 18577 18243 18605 18607
spec 18593 1 18594
spec 32 18569 18609
subst 18576 18578 18244 18608 18610
+ 18240 18355
+ 5 18612
+ 18564 18358
+ 17 18614
= 18615 25
= 18614 1
+ 4821 18239
+ 18238 18618
+ 1 18619
+ 10115 18620
+ 8168 18563
+ 11332 18622
+ 5 18623
+ 10135 18624
= 18625 1
+ 10115 18619
+ 1 18627
+ 10135 18623
+ 5 18629
= 18630 8
= 18629 1
+ 10115 18618
+ 18238 18633
+ 10135 18622
+ 11332 18635
= 18636 18270
+ 10135 18277
+ 10135 1
+ 8168 18639
= 18638 18640
+ 10271 1
+ 5 18642
= 18291 18643
all 18644
spec 34 10115 2311
spec 18645 4821 18646
spec 18641 18239 18647
refl 18634
law 18649
subst 18637 18633 18568 18648 18650
+ 10135 18270
+ 11332 18639
= 18652 18653
spec 18645 18238 18646
spec 18654 18618 18655
subst 18632 18634 18569 18651 18656
refl 18628
law 18658
subst 18631 18627 18569 18657 18659
+ 10135 8
+ 5 18639
= 18661 18662
spec 18645 1 18646
spec 18663 18619 18664
subst 18626 18628 18570 18660 18665
+ 18239 18355
+ 10115 18667
+ 18563 18358
+ 10135 18669
= 18670 18639
= 18669 1
+ 4821 112
+ 18238 18673
+ 1 18674
+ 7181 18675
+ 8168 127
+ 11332 18677
+ 5 18678
+ 7183 18679
= 18680 1
+ 7181 18674
+ 1 18682
+ 7183 18678
+ 5 18684
= 18685 8
= 18684 1
+ 7181 18673
+ 18238 18688
+ 7183 18677
+ 11332 18690
= 18691 18270
+ 7183 18277
+ 8168 18286
= 18693 18694
+ 9594 8
+ 5 9610
= 18696 18697
all 18698
spec 34 7181 2311
spec 18699 4821 18700
spec 18695 112 18701
refl 18689
law 18703
subst 18692 18688 18618 18702 18704
+ 7183 18270
+ 11332 18286
= 18706 18707
spec 18699 18238 18700
spec 18708 18673 18709
subst 18687 18689 18619 18705 18710
refl 18683
law 18712
subst 18686 18682 18619 18711 18713
+ 7183 8
+ 5 18286
= 18715 18716
spec 18699 1 18700
spec 18717 18674 18718
subst 18681 18683 18620 18714 18719
+ 112 18355
+ 7181 18721
+ 127 18358
+ 7183 18723
= 18724 18286
= 18723 1
+ 112 18354
+ 1 18727
+ 127 18357
+ 5 18729
= 18730 8
= 18729 1
+ 112 4821
+ 18238 18733
+ 127 8168
+ 11332 18735
= 18736 18270
spec 5078 4821 5079
refl 18734
law 18739
subst 18737 18733 18673 18738 18740
+ 127 18270
+ 11332 128
= 18742 18743
+ 535 8
+ 5 2140
= 18745 18746
all 18747
spec 34 112 2311
spec 18748 18238 18749
spec 18744 4821 18750
subst 18732 18734 18674 18741 18751
refl 18728
law 18753
subst 18731 18727 18674 18752 18754
spec 18748 1 18749
spec 5129 18354 18756
subst 18726 18728 18675 18755 18757
refl 18722
law 18759
subst 18725 18721 18675 18758 18760
+ 18563 1
+ 7183 128
= 18762 18763
+ 9594 5
+ 18765 1
= 18766 18696
all 18767
spec 23 7181 2311
spec 18768 112 18769
spec 18764 18355 18770
subst 18672 18722 18676 18761 18771
subst 18672 18676 18620 18720 18772
refl 18668
law 18774
subst 18671 18667 18620 18773 18775
+ 18564 1
+ 10135 18762
= 18777 18778
spec 18293 18239 18294
spec 18779 18355 18780
subst 18617 18668 18621 18776 18781
subst 18617 18621 18570 18666 18782
refl 18613
law 18784
subst 18616 18612 18570 18783 18785
+ 18565 1
+ 17 18777
= 18787 18788
spec 5720 18240 5721
spec 18789 18355 18790
subst 18567 18613 18571 18786 18791
subst 18567 18571 18244 18611 18792
+ 18241 17094
+ 18565 18230
= 18795 18787
= 18230 1
* 18348 1
* 18351 5
= 18799 1
* 18347 1
+ 55 18801
* 18350 5
+ 369 18803
= 18804 1
+ 1 18801
+ 5 18803
= 18807 8
= 18803 1
* 10114 1
+ 18810 4189
* 10106 5
+ 18812 4415
= 18813 1
+ 18238 4189
+ 11332 4415
= 18816 18270
refl 18815
law 18818
subst 18817 4189 4821 10652 18819
= 18813 11296
= 18812 1
* 127 4821
* 535 8168
= 18824 1
* 4014 535
* 7181 1
* 5 4189
= 18827 18828
spec 85 127 10645
spec 18829 535 18830
* 3426 535
* 3213 667
= 18833 7174
= 4189 4821
spec 66 127 2311
spec 18835 1 18836
refl 18832
law 18838
subst 18834 3426 4014 18837 18839
= 1 18833
spec 11017 1 11018
spec 10597 535 18842
subst 18841 18832 18823 18843 18839
subst 18825 18832 18826 18840 18844
subst 18825 18826 18238 18831 18845
* 127 4189
* 535 4415
= 18848 4189
refl 18847
law 18850
subst 18849 4189 4821 10652 18851
spec 11506 1 11507
subst 18822 18847 18823 18852 18853
subst 18822 18823 18238 18846 18854
refl 18811
law 18856
subst 18821 18810 18238 18855 18857
subst 18814 18815 18354 18820 18858
* 18350 1
+ 11504 7149
= 18860 18861
* 18490 1
+ 11530 59
= 18863 18864
all 18865
spec 80 10114 2311
spec 18866 535 18867
spec 18862 1 18868
subst 18809 18811 18354 18859 18869
refl 18806
law 18871
subst 18808 18801 18354 18870 18872
+ 1 18803
= 18804 18874
refl 18802
law 18876
subst 18875 55 1 11298 18877
subst 18805 18806 18355 18873 18878
* 18351 1
+ 55 18860
= 18880 18881
spec 4009 18347 4010
spec 18882 1 18883
subst 18800 18802 18355 18879 18884
= 18230 64
subst 18886 16506 18348 18546 18233
subst 18797 18798 18355 18885 18887
refl 18794
law 18889
subst 18796 17094 18355 18888 18890
+ 1 18230
= 18236 18892
= 18227 1
= 18227 3760
= 18226 1
= 18226 70
refl 18223
law 18898
subst 18897 16506 18348 18546 18899
subst 18896 18381 18248 18415 18900
refl 18224
law 18902
subst 18895 18223 18248 18901 18903
subst 18894 18273 18241 18305 18904
+ 18224 17094
refl 18906
law 18907
subst 18893 18224 18241 18905 18908
subst 18237 18794 18562 18891 18909
subst 18237 18562 18244 18793 18910
subst 18237 18244 18217 18561 18911
subst 18229 17094 17 18235 18912
subst 18222 18224 667 18225 18913
mp 18218 18219 18914
intro 18915
mp 18215 2311 18916
intro 18917
gen 18918
mp 18210 2311 18919
intro 18920
dne 18921
mp 18207 2311 18922
intro 18923
gen 18924
mp 624 18202 18925
intro 18926
dne 18927
mp 638 18196 18928
intro 18929
intro 18930
intro 18931
gen 18932
gen 18933
gen 18934
gen 18935
gen 18936
mp 648 18189 18937
intro 18938
* 816 2202
+ 112 18940
= 18941 1
* 1 5038
* 112 112
* 17 18944
* 1 18945
+ 5 5039
+ 18946 18947
+ 18943 18948
+ 10102 18949
+ 64 18950
* 5 2202
+ 18952 112
* 18953 348
+ 18954 17
= 1 18955
= 18955 1
+ 18946 5039
+ 18943 18958
+ 10102 18959
+ 64 18960
+ 18961 5
* 5 5056
* 127 127
* 112 18964
* 5 18965
+ 112 5056
+ 18966 18967
+ 18963 18968
+ 10147 18969
+ 7166 18970
+ 18971 17
= 18972 1
+ 18960 5
+ 64 18974
+ 18970 17
+ 7166 18976
= 18977 10862
= 18976 1
+ 18959 5
+ 10102 18980
+ 18969 17
+ 10147 18982
= 18983 10176
= 18982 1
+ 18958 5
+ 18943 18986
+ 18968 17
+ 18963 18988
+ 18963 1
= 18989 18990
= 18988 1
+ 5039 5
+ 18946 18993
+ 18967 17
+ 18966 18995
+ 18966 1
= 18996 18997
= 18995 1
+ 5 5038
+ 17 19000
+ 112 25
+ 17 113
= 19002 19003
spec 5130 5 5131
spec 19004 5038 19005
+ 17 10840
+ 5056 17
+ 112 19008
= 19009 113
+ 5056 1
= 19011 5058
spec 15 5038 2311
spec 19012 5 19013
refl 19007
law 19015
subst 19010 10840 19000 19014 19016
+ 18967 1
+ 112 19011
= 19018 19019
spec 9638 5038 9639
spec 19020 5 19021
subst 18999 19007 19001 19017 19022
subst 18999 19001 18947 19006 19023
refl 18994
law 19025
subst 18998 18993 18947 19024 19026
+ 18968 1
+ 18966 19018
= 19028 19029
* 535 535
* 127 19031
* 17 19032
+ 19033 5
+ 19034 1
+ 19033 8
= 19035 19036
all 19037
spec 23 18946 2311
spec 19038 5039 19039
spec 19030 5 19040
subst 18992 18994 18948 19027 19041
refl 18987
law 19043
subst 18991 18986 18948 19042 19044
+ 18969 1
+ 18963 19028
= 19046 19047
* 17 10114
+ 19049 5
+ 19050 1
+ 19049 8
= 19051 19052
all 19053
spec 23 18943 2311
spec 19054 18958 19055
spec 19048 5 19056
subst 18985 18987 18949 19045 19057
refl 18981
law 19059
subst 18984 18980 18949 19058 19060
+ 18970 1
+ 10147 19046
= 19062 19063
spec 10552 18959 10553
spec 19064 5 19065
subst 18979 18981 18950 19061 19066
refl 18975
law 19068
subst 18978 18974 18950 19067 19069
+ 18971 1
+ 7166 19062
= 19071 19072
spec 11758 18960 11759
spec 19073 5 19074
subst 18973 18975 18951 19070 19075
= 18955 42
= 18954 1
+ 18943 17
+ 64 19079
* 19080 5049
+ 18963 112
+ 7166 19082
* 19083 3053
= 19084 1
+ 64 10102
+ 19086 18959
+ 7166 10147
+ 19088 1
+ 7166 10176
= 19089 19090
spec 11758 10102 11759
spec 19091 18959 19092
* 64 5049
* 19079 5049
+ 19094 19095
* 7166 3053
* 19082 3053
+ 19097 19098
= 19099 1
+ 19086 19095
+ 19088 19098
= 19102 19089
= 19098 1
+ 18943 18946
+ 19105 5039
+ 18963 18966
+ 19107 1
+ 18963 18997
= 19108 19109
spec 19054 18946 19055
spec 19110 5039 19111
* 18943 5049
+ 19113 5050
* 18963 3053
+ 19115 5051
= 19116 1
+ 19105 5050
+ 19107 5051
= 19119 19108
refl 19118
law 19121
subst 19120 5050 5039 5074 19122
= 19116 5735
= 19115 1
* 18943 51
* 18943 112
+ 19126 19127
* 18963 51
* 18963 127
+ 19129 19130
= 19131 1
+ 18943 19127
+ 18963 19130
= 19134 18990
= 19130 1
* 5038 112
* 1 19137
* 5056 127
* 5 19139
= 19140 59
* 112 3426
= 12398 19142
spec 12175 112 12176
spec 19143 112 19144
refl 19138
law 19146
subst 19141 19137 18945 19145 19147
* 18963 1
* 5 12398
= 19149 19150
spec 85 5038 10645
spec 19151 112 19152
subst 19136 19138 18946 19148 19153
refl 19133
law 19155
subst 19135 19127 18946 19154 19156
+ 1 19130
= 19131 19158
spec 53 18943 2311
refl 19128
law 19161
subst 19159 19126 18943 19160 19162
subst 19132 19133 19105 19157 19163
* 18963 231
+ 19129 19149
= 19165 19166
* 19049 8
* 19049 5
* 19049 1
+ 19169 19170
= 19168 19171
all 19172
spec 74 18943 2311
spec 19173 51 19174
spec 19167 112 19175
subst 19125 19128 19105 19164 19176
refl 19114
law 19178
subst 19124 19113 19105 19177 19179
subst 19117 19118 19106 19123 19180
* 19082 1
+ 19149 446
= 19182 19183
* 19050 1
+ 19170 59
= 19185 19186
all 19187
spec 80 18943 2311
spec 19188 17 19189
spec 19184 5049 19190
subst 19104 19114 19106 19181 19191
subst 19104 19106 18959 19112 19192
refl 19101
law 19194
subst 19103 19095 18959 19193 19195
+ 1 19098
= 19099 19197
= 19097 1
* 64 51
+ 19200 10787
* 7166 51
+ 19202 10790
= 19203 1
+ 64 10787
+ 7166 10790
= 19206 10862
refl 19205
law 19208
subst 19207 10787 10102 10832 19209
+ 1 10790
= 19203 19211
spec 53 64 2311
refl 19201
law 19214
subst 19212 19200 64 19213 19215
subst 19204 19205 19086 19210 19216
* 7166 231
+ 19202 10828
= 19218 19219
spec 11721 51 11722
spec 19220 112 19221
subst 19199 19201 19086 19217 19222
refl 19096
law 19224
subst 19198 19094 19086 19223 19225
subst 19100 19101 19087 19196 19226
* 19083 1
+ 10828 19182
= 19228 19229
spec 10844 19079 10845
spec 19230 5049 19231
subst 19085 19096 19087 19227 19232
subst 19085 19087 18961 19093 19233
* 19080 243
* 19083 348
= 19236 19228
refl 19235
law 19238
subst 19237 243 5049 5097 19239
= 18954 5350
= 18953 1
+ 64 18943
+ 19243 17
+ 7166 18963
+ 19245 1
+ 7166 18990
= 19246 19247
spec 11758 18943 11759
spec 19248 17 19249
= 18953 5115
= 18952 1
* 1 19000
* 5 25
+ 7166 59
= 19254 19255
spec 73 5 18433
spec 19256 5038 19257
= 18952 59
= 2202 1
= 2202 42
refl 604
law 19262
subst 19261 291 5038 5149 19263
subst 19260 10840 19000 19014 19264
refl 607
law 19266
subst 19259 604 19000 19265 19267
subst 19252 19253 19243 19258 19268
refl 608
law 19270
subst 19251 607 19243 19269 19271
subst 19242 19244 19080 19250 19272
refl 609
law 19274
subst 19241 608 19080 19273 19275
subst 19078 19235 19081 19240 19276
subst 19078 19081 18961 19234 19277
refl 610
law 19279
subst 19077 609 18961 19278 19280
subst 18957 18962 18951 19076 19281
subst 18956 610 18951 19282 19280
+ 18946 19000
+ 18943 19284
+ 10102 19285
+ 64 19286
+ 17 19287
+ 17 5056
+ 18966 19289
+ 18963 19290
+ 10147 19291
+ 7166 19292
+ 112 19293
= 19294 1
+ 17 19286
+ 64 19296
+ 112 19292
+ 7166 19298
= 19299 10862
= 19298 1
+ 17 19285
+ 10102 19302
+ 112 19291
+ 10147 19304
= 19305 10176
= 19304 1
+ 17 19284
+ 18943 19308
+ 112 19290
+ 18963 19310
= 19311 18990
= 19310 1
+ 18946 19001
+ 112 19289
+ 18966 19315
= 19316 18997
refl 19314
law 19318
subst 19317 19001 18947 19006 19319
+ 112 18997
+ 18966 113
= 19321 19322
spec 5130 18946 5131
spec 19323 19000 19324
subst 19313 19314 18948 19320 19325
refl 19309
law 19327
subst 19312 19308 18948 19326 19328
+ 112 18990
+ 18963 113
= 19330 19331
spec 5130 18943 5131
spec 19332 19284 19333
subst 19307 19309 18949 19329 19334
refl 19303
law 19336
subst 19306 19302 18949 19335 19337
+ 112 10176
+ 10147 113
= 19339 19340
spec 5130 10102 5131
spec 19341 19285 19342
subst 19301 19303 18950 19338 19343
refl 19297
law 19345
subst 19300 19296 18950 19344 19346
+ 112 10862
+ 7166 113
= 19348 19349
spec 5130 64 5131
spec 19350 19286 19351
subst 19295 19297 18951 19347 19352
= 18941 113
= 18940 1
+ 1 4796
+ 51 19356
* 19357 19000
+ 5 10112
+ 51 19359
* 19360 19289
= 19361 1
+ 10102 19105
+ 64 19363
+ 19000 19364
+ 10147 19107
+ 7166 19366
+ 19289 19367
= 19368 1
+ 18946 5038
+ 18943 19370
+ 10102 19371
+ 64 19372
+ 5 19373
+ 18966 5056
+ 18963 19375
+ 10147 19376
+ 7166 19377
+ 17 19378
= 19379 1
+ 5 19372
+ 64 19381
+ 17 19377
+ 7166 19383
= 19384 10862
= 19383 1
+ 5 19371
+ 10102 19387
+ 17 19376
+ 10147 19389
= 19390 10176
= 19389 1
+ 5 19370
+ 18943 19393
+ 17 19375
+ 18963 19395
= 19396 18990
+ 17 18997
+ 18966 25
= 19398 19399
spec 18593 18946 18594
spec 19400 5038 19401
refl 19394
law 19403
subst 19397 19393 19284 19402 19404
+ 17 18990
+ 18963 25
= 19406 19407
spec 18593 18943 18594
spec 19408 19370 19409
subst 19392 19394 19285 19405 19410
refl 19388
law 19412
subst 19391 19387 19285 19411 19413
+ 17 10176
+ 10147 25
= 19415 19416
spec 18593 10102 18594
spec 19417 19371 19418
subst 19386 19388 19286 19414 19419
refl 19382
law 19421
subst 19385 19381 19286 19420 19422
+ 17 10862
+ 7166 25
= 19424 19425
spec 18593 64 18594
spec 19426 19372 19427
subst 19380 19382 19287 19423 19428
+ 5038 19364
+ 5 19430
+ 5056 19367
+ 17 19432
= 19433 25
= 19432 1
+ 5038 19363
+ 64 19436
+ 5056 19366
+ 7166 19438
= 19439 10862
= 19438 1
+ 5038 19105
+ 10102 19442
+ 5056 19107
+ 10147 19444
= 19445 10176
= 19444 1
+ 5038 18946
+ 18943 19448
+ 5056 18966
+ 18963 19450
= 19451 18990
spec 19012 18946 19013
refl 19449
law 19454
subst 19452 19448 19370 19453 19455
+ 5056 18990
+ 18963 19011
= 19457 19458
+ 10114 8
+ 10114 1
+ 5 19461
= 19460 19462
all 19463
spec 34 5038 2311
spec 19464 18943 19465
spec 19459 18946 19466
subst 19447 19449 19371 19456 19467
refl 19443
law 19469
subst 19446 19442 19371 19468 19470
+ 5056 10176
+ 10147 19011
= 19472 19473
spec 19464 10102 19465
spec 19474 19105 19475
subst 19441 19443 19372 19471 19476
refl 19437
law 19478
subst 19440 19436 19372 19477 19479
+ 5056 10862
+ 7166 19011
= 19481 19482
spec 19464 64 19465
spec 19483 19363 19484
subst 19435 19437 19373 19480 19485
refl 19431
law 19487
subst 19434 19430 19373 19486 19488
+ 19289 1
+ 17 19011
= 19490 19491
spec 5720 5038 5721
spec 19492 19364 19493
subst 19369 19431 19374 19489 19494
subst 19369 19374 19287 19429 19495
* 51 19000
* 19356 19000
+ 19497 19498
* 51 19289
* 19359 19289
+ 19500 19501
= 19502 1
+ 19000 19498
+ 19289 19501
= 19505 19490
= 19501 1
+ 10102 18946
+ 19243 19508
+ 10147 18966
+ 19245 19510
= 19511 1
+ 18943 19508
+ 64 19513
+ 18963 19510
+ 7166 19515
= 19516 10862
+ 18963 10176
+ 10147 18990
= 19518 19519
+ 19049 1
+ 5 19521
= 19052 19522
all 19523
spec 34 18943 2311
spec 19524 10102 19525
spec 19520 18946 19526
refl 19514
law 19528
subst 19517 19513 19363 19527 19529
spec 19248 19508 19249
subst 19512 19514 19364 19530 19531
* 4796 19000
+ 19253 19533
* 5 19289
* 10112 19289
+ 19535 19536
= 19537 1
+ 19243 19533
+ 19245 19536
= 19540 19246
= 19536 1
* 4796 5
* 4796 5038
+ 19543 19544
* 10112 17
* 10112 5056
+ 19546 19547
= 19548 1
+ 10102 19544
+ 10147 19547
= 19551 10176
= 19547 1
* 112 5038
* 1 19554
* 127 5056
* 5 19556
= 19557 59
= 19556 1
* 291 112
* 2201 127
= 19561 4014
refl 19560
law 19563
subst 19562 291 5038 5149 19564
= 1 19561
* 2201 1
* 127 446
= 19567 19568
spec 10598 17 10599
spec 19569 112 19570
subst 19566 19560 19554 19571 19564
subst 19559 19560 19137 19565 19572
subst 19559 19137 18945 19145 19573
refl 19555
law 19575
subst 19558 19554 18945 19574 19576
* 10112 1
* 5 3426
= 19578 19579
spec 85 112 10645
spec 19580 5038 19581
subst 19553 19555 18946 19577 19582
refl 19550
law 19584
subst 19552 19544 18946 19583 19585
+ 1 19547
= 19548 19587
= 19546 1
* 1 148
* 5 146
= 19591 59
spec 5147 5 5148
refl 19590
law 19594
subst 19592 148 5044 19593 19595
spec 19580 5 19581
subst 19589 19590 10102 19596 19597
refl 19545
law 19599
subst 19588 19543 10102 19598 19600
subst 19549 19550 19508 19586 19601
* 10112 25
+ 19546 19578
= 19603 19604
* 7161 8
* 7161 5
* 7161 1
+ 19607 19608
= 19606 19609
all 19610
spec 74 4796 2311
spec 19611 5 19612
spec 19605 5038 19613
subst 19542 19545 19508 19602 19614
refl 19539
law 19616
subst 19541 19533 19508 19615 19617
+ 1 19536
= 19537 19619
refl 19534
law 19621
subst 19620 19253 19243 19258 19622
subst 19538 19539 19509 19618 19623
* 19359 1
+ 59 19578
= 19625 19626
spec 79 4796 5156
spec 19627 19000 19628
subst 19507 19534 19509 19624 19629
subst 19507 19509 19364 19532 19630
refl 19504
law 19632
subst 19506 19498 19364 19631 19633
+ 1 19501
= 19502 19635
= 19500 1
* 51 5038
+ 369 19638
* 51 5056
+ 5134 19640
= 19641 1
+ 5 19638
+ 17 19640
= 19644 25
spec 56 5038 2311
refl 19643
law 19647
subst 19645 19638 5038 19646 19648
+ 1 19640
= 19641 19650
refl 19639
law 19652
subst 19651 369 5 10925 19653
subst 19642 19643 19000 19649 19654
* 51 25
+ 5134 55
= 19656 19657
spec 10764 5 10765
spec 19658 5038 19659
subst 19637 19639 19000 19655 19660
refl 19499
law 19662
subst 19636 19497 19000 19661 19663
subst 19503 19504 19365 19634 19664
* 19360 1
+ 55 19625
= 19666 19667
spec 4009 19356 4010
spec 19668 19000 19669
subst 19362 19499 19365 19665 19670
subst 19362 19365 19287 19496 19671
* 19357 604
* 19360 2202
= 19674 19666
refl 19673
law 19676
subst 19675 604 19000 19265 19677
* 1 2202
= 18940 19679
= 816 1
+ 19356 51
+ 19359 51
= 19683 1
+ 51 4796
+ 1 19685
spec 5185 4796 5187
+ 4796 51
+ 1 19688
+ 10112 51
+ 5 19690
= 19691 8
+ 10112 1
+ 1 10112
= 19693 19694
spec 15 4796 2311
spec 19695 51 19696
refl 19689
law 19698
subst 19692 19688 19685 19697 19699
+ 19359 1
+ 5 19693
= 19701 19702
spec 22 4796 5197
spec 19703 51 19704
subst 19684 19689 19686 19700 19705
subst 19684 19686 19357 19687 19706
s 19356
= 1 19683
+ 19356 0
s 19710
+ 19359 0
s 19712
= 19713 193
add0 19356
law 19715
refl 19711
law 19717
subst 19714 19710 19356 19716 19718
addS 19356 0
law 19720
subst 19684 19711 19708 19719 19721
refl 19682
law 19723
subst 19709 19682 19708 19722 19724
= 816 193
= 718 1
* 5049 1
* 3053 5
= 19729 1
+ 55 446
+ 369 2211
= 19732 1
+ 1 446
+ 5 2211
= 19735 8
spec 5147 1 5148
refl 19734
law 19738
subst 19736 446 4796 19737 19739
+ 1 2211
= 19732 19741
refl 19731
law 19743
subst 19742 55 1 11298 19744
subst 19733 19734 19356 19740 19745
* 3053 1
+ 55 3426
= 19747 19748
spec 4009 112 4010
spec 19749 1 19750
subst 19730 19731 19356 19746 19751
= 718 64
refl 248
law 19754
subst 19753 243 5049 5097 19755
subst 19727 19728 19356 19752 19756
refl 603
law 19758
subst 19726 248 19356 19757 19759
subst 19681 19708 19682 19725 19760
subst 19681 19682 19357 19707 19761
refl 605
law 19763
subst 19680 603 19357 19762 19764
subst 19355 19673 19358 19678 19765
subst 19355 19358 19287 19672 19766
refl 606
law 19768
subst 19354 605 19287 19767 19769
subst 18942 19288 18951 19353 19770
subst 18942 18951 610 19283 19771
gen 19772
gen 19773
gen 19774
gen 19775
mp 615 18939 19776
intro 19777
imp 265 17789
all 19779
imp 19780 89
all 19781
imp 19782 89
imp 204 19783
all 19784
spec 19784 1 2311
spec 92 1 2311
mp 92 19786 19787
intro 19788
imp 247 17789
all 19790
imp 19791 89
all 19792
imp 19793 89
imp 340 19794
imp 19784 19795
all 19796
= 7 0
imp 19798 89
all 19799
imp 19800 89
imp 19801 593
all 19802
imp 19803 89
all 19804
imp 19805 89
imp 97 19806
ind 19784
s 4659
* 19809 1
* 389 0
s 19811
= 19810 19812
imp 19813 89
all 19814
imp 19815 89
imp 19801 19816
all 19817
spec 19804 0 2311
spec 181 1 2311
imp 97 186
imp 387 19821
all 6683
spec 125 193 2311
spec 19823 0 19824
spec 19822 1 19825
mp 19801 19826 2311
mp 97 19827 4859
mp 180 19820 19828
intro 19829
dne 19830
intro 19831
gen 19832
mp 19818 19819 19833
intro 19834
intro 19835
mp 19807 19808 19836
spec 17053 5 17054
mp 102 19838 17056
mp 340 19839 2311
mp 204 2311 19840
* 16537 17
s 19842
= 17799 19843
imp 19844 89
all 19845
imp 19846 89
imp 6510 19847
all 19848
imp 19849 89
all 19850
imp 19851 89
* 547 5
= 19853 17989
imp 19854 89
all 19855
imp 19856 89
imp 19857 89
all 19858
* 669 5
= 19860 18000
imp 19861 89
all 19862
imp 19863 89
imp 19864 89
all 19865
imp 19866 89
imp 290 19867
imp 3686 19868
imp 16535 19869
imp 4171 19870
imp 4649 16585
imp 235 19872
all 19873
* 835 5
s 18025
= 19875 19876
imp 19877 89
all 19878
imp 19879 89
imp 19880 89
all 19881
imp 19882 89
imp 340 19883
imp 16666 19884
imp 19874 19885
imp 16581 19886
all 19887
= 231 674
imp 19889 89
all 19890
imp 19891 89
= 59 840
imp 19893 89
all 19894
imp 19895 89
imp 534 19896
imp 235 19897
all 19898
* 868 5
* 15845 1
s 19901
= 19900 19902
imp 19903 89
all 19904
imp 19905 89
imp 19906 89
all 19907
imp 19908 89
imp 340 19909
imp 326 19910
imp 19899 19911
imp 19892 19912
all 19913
all 19914
spec 563 112 2311
spec 19915 17 19916
spec 19888 17 19917
spec 19871 5 19918
mp 530 19919 2311
mp 542 19920 2311
mp 3682 19921 3723
mp 890 19922 2311
= 7 713
imp 19924 89
all 19925
imp 19926 89
* 18129 17
s 19928
= 18157 19929
imp 19930 89
all 19931
imp 19932 89
imp 19927 19933
all 19934
imp 19935 89
all 19936
imp 19937 89
= 7 923
imp 19939 89
all 19940
imp 19941 89
* 16806 1
* 16837 17
s 19944
= 19943 19945
imp 19946 89
all 19947
imp 19948 89
imp 19942 19949
all 19950
imp 19951 89
all 19952
imp 19953 89
* 127 19929
+ 19955 17
* 18129 19956
s 19957
= 18157 19958
imp 19959 89
all 19960
imp 19961 89
imp 19927 19962
all 19963
* 17 17989
+ 19965 1
spec 19952 19966 2311
* 868 1
= 19968 5
imp 19969 89
all 19970
imp 19971 89
s 18230
* 17848 19973
* 112 19973
+ 19975 5
* 16537 19976
s 19977
= 1 19958
* 18129 1
s 19980
* 127 19981
+ 19982 1
* 18129 19983
s 19984
* 18131 19981
= 19985 19986
* 16837 1
s 19988
* 5 19989
+ 19990 1
* 16837 19991
s 19992
* 16837 5
s 19994
* 19995 19989
= 19993 19996
all 19997
spec 574 16537 2311
spec 19998 112 19999
spec 19987 5 20000
refl 19978
law 20002
subst 19979 19978 19974 20001 20003
imp 4118 89
* 18131 19929
= 18157 20006
imp 20007 89
all 20008
imp 20009 89
* 16837 535
s 20011
= 19968 20012
imp 20013 89
all 20014
imp 20015 89
* 20012 5
= 19968 20017
imp 20018 89
all 20019
imp 20020 89
imp 20016 20021
= 18081 17
imp 20023 89
all 20024
imp 20025 89
= 18081 69
imp 20027 89
all 20028
imp 20029 89
imp 20026 20030
all 20031
* 193 667
s 20033
spec 457 20034 2311
spec 20032 17848 20035
spec 20022 19973 20036
= 19943 20012
imp 20038 89
all 20039
imp 20040 89
imp 4175 20041
spec 20042 1 2311
spec 210 1 2311
spec 209 127 20044
spec 460 1 2311
spec 459 127 20046
mp 19927 20047 2311
mp 3024 20045 20048
mp 20005 20049 2311
mp 2210 20043 20050
mp 18161 20037 20051
mp 20010 2311 20052
intro 20053
* 16837 112
s 20055
* 20012 20056
= 19943 20057
imp 20058 89
all 20059
imp 20060 89
subst 4921 1 127 2311 4923
* 923 840
s 20063
* 20064 1
= 20065 5
imp 20066 89
all 20067
imp 20068 89
* 19973 17848
= 1 20006
* 18131 1
* 1 18131
= 20072 20073
spec 66 17848 2311
spec 20074 19973 20075
refl 19974
law 20077
subst 20071 19974 20070 20076 20078
* 15815 1
= 20080 19929
imp 20081 89
all 20082
imp 20083 89
= 20065 20056
imp 20085 89
all 20086
imp 20087 89
* 20056 5
= 20065 20089
imp 20090 89
all 20091
imp 20092 89
imp 20088 20093
* 1097 873
s 20095
* 20096 1
= 20097 17
imp 20098 89
all 20099
imp 20100 89
= 20097 69
imp 20102 89
all 20103
imp 20104 89
imp 20101 20105
all 20106
spec 457 15786 2311
spec 20107 19973 20108
spec 20094 17848 20109
* 15786 17
= 20111 19973
spec 20082 17 2311
mp 20112 20113 2311
intro 20114
mp 20084 20110 20115
subst 20069 20070 19974 20079 20116
subst 20061 127 1 20062 20117
mp 20010 2311 20118
intro 20119
mp 20005 20054 20120
intro 20121
dne 20122
subst 19972 19974 19978 20004 20123
intro 20124
gen 20125
mp 19964 19967 20126
intro 20127
mp 19954 2311 20128
intro 20129
gen 20130
mp 19856 2311 20131
intro 20132
dne 20133
mp 19938 2311 20134
intro 20135
gen 20136
mp 19859 19923 20137
intro 20138
dne 20139
mp 19852 2311 20140
intro 20141
gen 20142
mp 19782 19841 20143
intro 20144
dne 20145
intro 20146
intro 20147
gen 20148
mp 19797 19837 20149
mp 19785 19789 20150
intro 20151
intro 20152
gen 20153
gen 20154
mp 602 19778 20155
intro 20156
s 148
* 17 20158
+ 20159 5
* 112 20160
s 20161
= 20162 1
* 17 17
* 5 20164
* 1 20165
+ 4318 7166
+ 20166 20167
+ 51 20168
s 291
* 20170 20158
= 1 20171
= 20171 1
+ 51 7166
+ 51 4318
* 20174 20175
+ 51 5038
+ 51 5044
* 20177 20178
= 20179 1
+ 20166 7166
+ 20175 20181
* 5 18945
+ 20183 5038
+ 20178 20184
= 20185 1
+ 4318 20181
+ 51 20187
+ 5044 20184
+ 51 20189
= 20190 231
+ 20183 1
+ 5044 20192
+ 20183 5046
= 20193 20194
+ 5712 8
+ 5 5715
= 20196 20197
all 20198
spec 34 4318 2311
spec 20199 20166 20200
spec 20195 7166 20201
refl 20188
law 20203
subst 20191 20187 20168 20202 20204
+ 20178 1
+ 51 5046
= 20206 20207
spec 3817 4318 3818
spec 20208 20181 20209
subst 20186 20188 20169 20205 20210
* 51 20175
* 7166 20175
+ 20212 20213
* 51 20178
* 5038 20178
+ 20215 20216
= 20217 1
+ 20175 20213
+ 20178 20216
= 20220 20206
= 20216 1
+ 7166 20166
+ 1 5038
= 12415 20224
spec 15 7166 2311
spec 20225 20166 20226
* 7166 4318
+ 19202 20228
* 5038 51
* 5038 5044
+ 20230 20231
= 20232 1
+ 7166 20228
+ 5038 20231
= 20235 12415
= 20231 1
* 1 20164
* 5 20238
* 5 18944
* 17 20240
= 20241 1
* 64 20164
spec 10830 20164 10831
* 59 20164
* 69 18944
* 1 18944
= 20246 20247
refl 20245
law 20249
subst 20248 59 64 10875 20250
= 1 20246
spec 84 20164 10880
subst 20252 20245 20239 20253 20250
subst 20242 20245 20243 20251 20254
subst 20242 20243 20166 20244 20255
* 17 4318
* 5 20257
* 112 5044
* 17 20259
= 20260 70
= 20259 1
* 4318 17
* 5044 1
* 5 446
= 20264 20265
spec 85 17 10645
spec 20266 17 20267
* 70 17
* 148 112
= 20270 4796
refl 20269
law 20272
subst 20271 70 4318 5109 20273
= 1 20270
spec 12175 1 12176
spec 7189 17 20276
subst 20275 20269 20257 20277 20273
subst 20262 20269 20263 20274 20278
subst 20262 20263 20238 20268 20279
refl 20258
law 20281
subst 20261 20257 20238 20280 20282
spec 7226 4318 7227
subst 20237 20258 20239 20283 20284
subst 20237 20239 20166 20256 20285
refl 20234
law 20287
subst 20236 20228 20166 20286 20288
+ 1 20231
= 20232 20290
spec 53 7166 2311
refl 20229
law 20293
subst 20291 19202 7166 20292 20294
subst 20233 20234 20223 20289 20295
* 5038 231
+ 20230 7224
= 20297 20298
* 5056 8
* 5056 5
+ 20301 12398
= 20300 20302
all 20303
spec 74 7166 2311
spec 20304 51 20305
spec 20299 4318 20306
subst 20222 20229 20223 20296 20307
subst 20222 20223 20181 20227 20308
refl 20219
law 20310
subst 20221 20213 20181 20309 20311
+ 1 20216
= 20217 20313
= 20215 1
* 51 51
* 51 4318
+ 20316 20317
* 51 5044
+ 20316 20319
= 20320 1
+ 51 20317
+ 51 20319
= 20323 231
spec 56 4318 2311
refl 20322
law 20326
subst 20324 20317 4318 20325 20327
+ 1 20319
= 20320 20329
spec 56 51 2311
refl 20318
law 20332
subst 20330 20316 51 20331 20333
subst 20321 20322 20175 20328 20334
* 51 231
+ 20316 55
= 20336 20337
spec 10764 51 10765
spec 20338 4318 20339
subst 20315 20318 20175 20335 20340
refl 20214
law 20342
subst 20314 20212 20175 20341 20343
subst 20218 20219 20182 20312 20344
* 20177 1
+ 55 7224
= 20346 20347
spec 4009 7166 4010
spec 20348 20175 20349
subst 20180 20214 20182 20345 20350
subst 20180 20182 20169 20211 20351
* 20174 565
* 20177 20158
= 20354 20346
= 20158 1
+ 4318 51
+ 1 5044
= 5046 20358
spec 15 4318 2311
spec 20359 51 20360
s 4318
+ 5044 51
= 1 20363
= 20363 1
+ 4318 0
s 20366
+ 5044 0
s 20368
= 20369 193
add0 4318
law 20371
refl 20367
law 20373
subst 20370 20366 4318 20372 20374
addS 4318 0
law 20376
subst 20365 20367 20362 20375 20377
refl 20357
law 20379
subst 20364 20357 20362 20378 20380
= 20158 193
refl 565
law 20383
subst 20382 70 4318 5109 20384
subst 20356 20362 20357 20381 20385
subst 20356 20357 20175 20361 20386
refl 20353
law 20388
subst 20355 565 20175 20387 20389
* 1 20158
= 20171 20391
= 20170 1
+ 7166 51
spec 20225 51 20226
s 7166
+ 5038 51
= 1 20397
= 20397 1
+ 7166 0
s 20400
+ 5038 0
s 20402
= 20403 193
add0 7166
law 20405
refl 20401
law 20407
subst 20404 20400 7166 20406 20408
addS 7166 0
law 20410
subst 20399 20401 20396 20409 20411
refl 20394
law 20413
subst 20398 20394 20396 20412 20414
= 20170 193
refl 570
law 20417
subst 20416 69 7166 7217 20418
subst 20393 20396 20394 20415 20419
subst 20393 20394 20174 20395 20420
refl 571
law 20422
subst 20392 570 20174 20421 20423
subst 20173 20353 20176 20390 20424
subst 20173 20176 20169 20352 20425
subst 20172 571 20169 20426 20423
+ 20168 51
+ 5044 5038
+ 20183 20429
+ 20430 51
= 20431 1
+ 51 20167
+ 20166 20433
+ 20183 231
+ 51 20192
= 20435 20436
* 17 18965
+ 20438 8
+ 20438 1
+ 5 20440
= 20439 20441
all 20442
spec 34 20166 2311
spec 20443 51 20444
spec 20437 20167 20445
+ 20167 51
+ 20166 20447
+ 20429 51
+ 20183 20449
= 20450 20192
= 20449 1
+ 4318 20174
+ 5044 231
= 20454 20207
spec 20199 51 20200
spec 20455 7166 20456
+ 4318 20394
+ 5044 20397
= 20459 5046
refl 20458
law 20461
subst 20460 20394 20174 20395 20462
+ 20429 1
+ 5044 12415
= 20464 20465
+ 5712 5
+ 20467 1
= 20468 20196
all 20469
spec 23 4318 2311
spec 20470 7166 20471
spec 20466 51 20472
subst 20452 20458 20453 20463 20473
subst 20452 20453 20433 20457 20474
refl 20448
law 20476
subst 20451 20447 20433 20475 20477
+ 20430 1
+ 20183 20464
= 20479 20480
+ 20438 5
+ 20482 1
= 20483 20439
all 20484
spec 23 20166 2311
spec 20485 20167 20486
spec 20481 51 20487
subst 20432 20448 20434 20478 20488
subst 20432 20434 20169 20446 20489
s 20168
= 1 20431
+ 20168 0
s 20493
+ 20430 0
s 20495
= 20496 193
add0 20168
law 20498
refl 20494
law 20500
subst 20497 20493 20168 20499 20501
addS 20168 0
law 20503
subst 20432 20494 20491 20502 20504
refl 20428
law 20506
subst 20492 20428 20491 20505 20507
= 20162 193
= 20161 1
* 1 7166
+ 20511 5
+ 1 20512
* 17 20513
* 5 5038
+ 20515 17
+ 5 20516
* 112 20517
= 20518 1
* 17 20512
+ 70 20520
* 112 20516
+ 148 20522
= 20523 1
+ 4318 20520
+ 5044 20522
= 20526 5046
= 20522 1
* 17 20511
+ 20529 69
* 112 20515
+ 20531 291
= 20532 1
+ 20166 69
+ 20183 291
= 20535 20192
refl 20534
law 20537
subst 20536 69 7166 7217 20538
+ 1 291
= 20532 20540
= 20531 1
* 17 7166
* 1 20543
* 5 19554
= 20545 59
= 19554 1
* 7166 17
spec 7226 17 7227
* 69 17
= 19560 4796
refl 20550
law 20552
subst 20551 69 7166 7217 20553
= 1 19560
spec 12430 17 12431
subst 20555 20550 20543 20556 20553
subst 20547 20550 20548 20554 20557
subst 20547 20548 20165 20549 20558
refl 20544
law 20560
subst 20546 20543 20165 20559 20561
* 4318 7166
spec 20266 7166 20267
* 70 7166
* 148 5038
= 20566 18943
refl 20565
law 20568
subst 20567 70 4318 5109 20569
= 1 20566
spec 7189 7166 20276
subst 20571 20565 20529 20572 20569
subst 20542 20565 20563 20570 20573
subst 20542 20563 20544 20564 20574
subst 20542 20544 20166 20562 20575
refl 20530
law 20577
subst 20541 20529 20166 20576 20578
subst 20533 20534 20181 20539 20579
+ 20515 1
* 112 20581
+ 20531 446
= 20582 20583
spec 5070 20511 5071
spec 20584 5 20585
subst 20528 20530 20181 20580 20586
refl 20525
law 20588
subst 20527 20520 20181 20587 20589
+ 1 20522
= 20523 20591
refl 20521
law 20593
subst 20592 70 4318 5109 20594
subst 20524 20525 20187 20590 20595
spec 5070 1 5071
spec 5752 20512 20597
subst 20519 20521 20187 20596 20598
subst 20519 20187 20168 20202 20599
= 20161 446
= 20160 1
+ 20512 1
+ 20516 5
= 20604 1
+ 20511 13
+ 20515 8
+ 5 20581
= 20607 20608
* 17 5056
+ 20610 8
+ 20610 1
+ 5 20612
= 20611 20613
all 20614
spec 34 20511 2311
spec 20615 1 20616
spec 20609 5 20617
+ 20511 8
+ 20515 18
= 20620 20581
refl 20619
law 20622
subst 20621 8 13 18551 20623
+ 20516 1
+ 20515 25
= 20625 20626
+ 20610 5
+ 20628 1
= 20629 20611
all 20630
spec 23 20511 2311
spec 20631 5 20632
spec 20627 1 20633
subst 20605 20619 20606 20624 20634
subst 20605 20606 20513 20618 20635
= 20160 13
= 20159 1
* 5 20175
* 17 20178
= 20640 1
+ 5 20511
spec 17763 20511 17764
* 5 4318
+ 5738 20644
* 17 5044
+ 5053 20646
= 20647 1
+ 5 20644
+ 17 20646
= 20650 25
= 20646 1
* 64 17
spec 10830 17 10831
* 59 17
* 69 112
= 20656 4796
refl 20655
law 20658
subst 20657 59 64 10875 20659
= 1 20656
spec 84 17 10880
subst 20661 20655 20644 20662 20659
subst 20652 20655 20653 20660 20663
subst 20652 20653 20511 20654 20664
refl 20649
law 20666
subst 20651 20644 20511 20665 20667
+ 1 20646
= 20647 20669
refl 20645
law 20671
subst 20670 5738 5 5743 20672
subst 20648 20649 20642 20668 20673
spec 5749 4318 5755
subst 20641 20645 20642 20674 20675
subst 20641 20642 20512 20643 20676
= 20159 70
refl 566
law 20679
subst 20678 565 20175 20387 20680
subst 20638 20639 20512 20677 20681
refl 567
law 20683
subst 20637 566 20512 20682 20684
subst 20602 20603 20513 20636 20685
refl 568
law 20687
subst 20601 567 20513 20686 20688
subst 20510 20514 20168 20600 20689
refl 569
law 20691
subst 20509 568 20168 20690 20692
subst 20163 20491 20428 20508 20693
subst 20163 20428 20169 20490 20694
subst 20163 20169 571 20427 20695
gen 20696
gen 20697
gen 20698
mp 575 20157 20699
intro 20700
* 15177 5
* 15786 1
s 20703
= 20702 20704
imp 20705 89
all 20706
imp 20707 89
imp 20708 89
all 20709
imp 20710 89
= 58 535
imp 20712 89
all 20713
spec 16534 193 2311
spec 241 1 2311
mp 241 20715 20716
imp 785 186
imp 4352 20718
spec 19823 17 19824
spec 20719 112 20720
+ 193 5
= 20722 17
spec 263 5 2311
+ 6 17
= 20725 1
+ 51 13
+ 168 5
= 1 20728
= 20728 1
+ 13387 5
= 20731 1
+ 51 18
= 20733 231
refl 3815
law 20735
subst 20734 8 13 18551 20736
+ 13387 1
+ 51 25
= 20738 20739
spec 3817 5 3818
spec 20740 1 20741
subst 20732 3815 20727 20737 20742
= 20728 13
= 168 1
+ 5 51
spec 17763 51 17764
= 1 13392
= 13392 1
s 6740
= 13396 193
refl 20750
law 20752
subst 20751 6740 5 6995 20753
addS 5 0
law 20755
subst 20749 20750 6 20754 20756
refl 20746
law 20758
subst 20748 20746 6 20757 20759
subst 20745 20746 3813 20747 20760
refl 7
law 20762
subst 20744 6 3813 20761 20763
subst 20730 3814 20727 20743 20764
subst 20729 7 20727 20765 20763
+ 231 5
spec 3817 1 3818
spec 3816 5 20768
= 20725 42
= 6 1
+ 1 51
spec 15 1 2311
spec 14 51 20773
= 1 20746
= 20746 1
+ 1 0
s 20777
= 20750 193
add0 1
law 20780
refl 20778
law 20782
subst 20779 20777 1 20781 20783
addS 1 0
law 20785
subst 20776 20778 193 20784 20786
refl 20772
law 20788
subst 20775 20772 193 20787 20789
subst 20771 20772 231 20774 20790
refl 20722
law 20792
subst 20770 193 231 20791 20793
subst 20726 20767 20727 20769 20794
subst 20726 20727 7 20766 20795
subst 20726 7 17 2311 20796
mp 20723 20724 20797
intro 20798
mp 265 20721 20799
mp 1381 20800 2311
mp 290 20717 20801
* 16688 5
s 20080
= 20803 20804
imp 20805 89
all 20806
imp 20807 89
imp 20808 89
all 20809
imp 20810 89
* 15177 1
* 15176 15176
* 15176 20813
s 20814
= 20812 20815
imp 20816 89
all 20817
= 231 15176
imp 20819 89
all 20820
imp 20821 89
spec 518 543 2311
spec 14180 535 14181
mp 4590 20824 14183
mp 16581 20825 2311
mp 20822 20823 20826
* 713 840
s 20828
* 20829 5
s 20065
= 20830 20831
imp 20832 89
all 20833
imp 20834 89
imp 20835 89
all 20836
imp 20837 89
* 348 16687
* 5013 20839
+ 20840 5
* 16688 20841
= 20842 20804
imp 20843 89
all 20844
imp 20845 89
* 243 15176
* 1580 20847
+ 20848 1
spec 20836 20849 2311
* 15177 20849
* 15786 20848
s 20852
= 20851 20853
spec 20844 20848 2311
= 20842 1
* 15177 20848
+ 20857 20812
* 16688 20840
+ 20859 20803
= 20860 1
+ 20857 20815
* 16687 16687
* 16687 20863
s 20864
+ 20859 20865
= 20866 1
* 668 20848
s 20868
+ 20857 20869
* 15724 20840
s 20871
+ 20859 20872
= 20873 1
+ 15177 668
* 20875 20848
s 20876
+ 16688 15724
* 20878 20840
s 20879
* 1 20840
s 20881
= 20880 20882
= 1 15815
= 15815 1
+ 243 168
* 20886 667
s 20887
+ 348 243
* 20889 674
s 20890
= 20891 1
+ 15176 668
s 20893
= 1 20878
+ 16688 1
+ 16687 1
s 20897
= 20896 20898
spec 11 15176 2311
spec 20899 668 20900
refl 20875
law 20902
subst 20895 20875 20894 20901 20903
= 20891 193
* 20889 1
+ 721 248
= 20906 20907
+ 713 5
* 20909 1
+ 8350 59
= 20910 20911
all 20912
spec 80 243 2311
spec 20913 168 20914
spec 20908 667 20915
refl 20888
law 20917
subst 20905 20887 20893 20916 20918
subst 20892 20894 20875 20904 20919
s 8148
= 15815 20921
s 1601
= 1 20889
addS 243 17
law 20925
refl 20886
law 20927
subst 20924 20886 20923 20926 20928
= 713 193
+ 348 112
= 1 20931
refl 1601
law 20933
subst 20932 1601 127 2311 20934
subst 20930 127 1601 20935 3079
subst 3055 20923 20886 20929 20936
refl 15786
law 20938
subst 20922 348 20886 20937 20939
subst 20885 20888 20875 20920 20940
subst 20884 15786 20875 20941 20939
refl 20877
law 20943
subst 20883 20875 15786 20942 20944
+ 20857 20868
s 20946
+ 20859 20871
s 20948
= 20949 193
= 1 20879
* 20878 1
* 16688 1
* 15724 1
+ 20953 20954
= 20952 20955
+ 20829 5
* 20957 1
* 20829 1
+ 20959 59
= 20958 20960
all 20961
spec 80 15177 2311
spec 20962 668 20963
spec 20956 20848 20964
refl 20876
law 20966
subst 20951 20876 20946 20965 20967
refl 20947
law 20969
subst 20950 20946 20876 20968 20970
addS 20857 20868
law 20972
subst 20874 20947 20877 20971 20973
subst 20874 20877 20853 20945 20974
+ 20859 193
= 20866 20976
= 1 20871
= 20871 1
* 168 1580
* 667 20847
* 20980 20981
* 674 20839
* 1 20983
= 20984 20864
* 243 5013
= 1 20986
= 20986 1
* 243 403
* 348 14948
= 20990 721
refl 20989
law 20992
subst 20991 403 667 2311 20993
+ 20515 5044
+ 7166 20995
+ 5 20996
= 1 20990
= 20990 1
+ 5 7166
* 5049 21000
* 3053 5039
= 21002 1
+ 21000 20995
+ 5039 1
+ 17 12415
= 21005 21006
spec 5720 7166 5721
spec 21007 20995 21008
* 51 21000
* 112 21000
+ 21010 21011
* 51 5039
* 127 5039
+ 21013 21014
= 21015 1
+ 21000 21011
+ 5039 21014
= 21018 21005
= 21014 1
+ 5044 20515
= 5715 5741
spec 15 5044 2311
spec 21022 20515 21023
* 112 7166
+ 148 21025
* 127 5038
+ 146 21027
= 21028 1
+ 5044 21025
+ 5712 21027
= 21031 5715
= 21027 1
* 5 291
* 17 2201
= 21035 70
refl 21034
law 21037
subst 21036 291 5038 5149 21038
* 5044 17
* 5712 1
* 17 3426
= 21041 21042
spec 7190 112 7191
spec 21043 17 21044
* 148 17
* 146 112
= 21047 4796
refl 21046
law 21049
subst 21048 148 5044 19593 21050
= 1 21047
* 146 1
* 127 70
= 21053 21054
spec 10598 5 10599
spec 21055 17 21056
subst 21052 21046 21025 21057 21050
subst 21033 21046 21040 21051 21058
subst 21033 21040 21034 21045 21059
subst 21033 21034 20515 21039 21060
refl 21030
law 21062
subst 21032 21025 20515 21061 21063
+ 1 21027
= 21028 21065
refl 21026
law 21067
subst 21066 148 5044 19593 21068
subst 21029 21030 21021 21064 21069
* 127 25
+ 146 3426
= 21071 21072
* 535 8
+ 3213 4189
= 21074 21075
all 21076
spec 74 112 2311
spec 21077 5 21078
spec 21073 7166 21079
subst 21020 21026 21021 21070 21080
subst 21020 21021 20995 21024 21081
refl 21017
law 21083
subst 21019 21011 20995 21082 21084
+ 1 21014
= 21015 21086
= 21013 1
* 51 7166
+ 369 21089
+ 5134 19638
= 21091 1
+ 5 21089
+ 17 19638
= 21094 25
spec 56 7166 2311
refl 21093
law 21097
subst 21095 21089 7166 21096 21098
+ 1 19638
= 21091 21100
refl 21090
law 21102
subst 21101 369 5 10925 21103
subst 21092 21093 21000 21099 21104
spec 19658 7166 19659
subst 21088 21090 21000 21105 21106
refl 21012
law 21108
subst 21087 21010 21000 21107 21109
subst 21016 21017 21004 21085 21110
spec 19749 21000 19750
subst 21003 21012 21004 21111 21112
subst 21003 21004 20997 21009 21113
* 5049 403
* 3053 14948
= 21116 19747
= 14948 1
* 13387 5
* 5049 17
= 21120 1
+ 369 69
+ 5134 291
= 21123 1
+ 5 69
+ 17 291
= 21126 25
refl 21125
law 21128
subst 21127 69 7166 7217 21129
= 21123 20540
refl 21122
law 21132
subst 21131 369 5 10925 21133
subst 21124 21125 21000 21130 21134
= 19728 19731
spec 4009 17 4010
spec 21136 5 21137
subst 21121 21122 21000 21135 21138
= 14948 4318
refl 403
law 21141
subst 21140 168 13387 13409 21142
subst 21118 21119 21000 21139 21143
refl 21115
law 21145
subst 21117 403 21000 21144 21146
* 1 14948
= 20990 21148
subst 21149 243 5049 5097 20993
subst 20999 21115 21001 21147 21150
subst 20999 21001 20997 21114 21151
subst 20998 20989 20997 21152 20993
* 13387 5710
* 5049 5713
= 21155 1
+ 7166 20515
+ 5710 21157
+ 5038 20610
+ 5713 21159
= 21160 1
+ 5044 21157
+ 5 21162
+ 5712 21159
+ 17 21164
= 21165 25
= 21164 1
+ 7166 21021
+ 5712 20610
+ 5038 21169
= 21170 12415
refl 21168
law 21172
subst 21171 21021 20995 21024 21173
+ 5712 12415
+ 5038 5715
= 21175 21176
+ 10103 8
+ 10103 1
+ 5 21179
= 21178 21180
all 21181
spec 34 5044 2311
spec 21182 7166 21183
spec 21177 20515 21184
subst 21167 21168 20996 21174 21185
refl 21163
law 21187
subst 21166 21162 20996 21186 21188
spec 5717 21157 5722
subst 21161 21163 20997 21189 21190
* 51 5710
* 17 5710
+ 21192 21193
* 51 5713
* 112 5713
+ 21195 21196
= 21197 1
+ 5710 21193
+ 5713 21196
= 21200 5714
= 21196 1
+ 69 20646
* 112 5712
+ 291 21204
= 21205 1
+ 7166 20646
+ 5038 21204
= 21208 12415
= 21204 1
* 7166 112
spec 7226 112 7227
* 291 127
= 21213 4014
refl 20656
law 21215
subst 21214 69 7166 7217 21216
= 1 21213
spec 12430 112 12431
subst 21218 20656 20646 21219 21216
subst 21210 20656 21211 21217 21220
subst 21210 21211 20515 21212 21221
refl 21207
law 21223
subst 21209 20646 20515 21222 21224
+ 1 21204
= 21205 21226
refl 21203
law 21228
subst 21227 69 7166 7217 21229
subst 21206 21207 21157 21225 21230
* 112 25
+ 291 446
= 21232 21233
spec 5070 5 5071
spec 21234 5044 21235
subst 21202 21203 21157 21231 21236
refl 21199
law 21238
subst 21201 21193 21157 21237 21239
+ 1 21196
= 21197 21241
= 21195 1
+ 369 20319
* 51 5712
+ 5134 21245
= 21246 1
+ 5 20319
+ 17 21245
= 21249 25
spec 56 5044 2311
refl 21248
law 21252
subst 21250 20319 5044 21251 21253
+ 1 21245
= 21246 21255
refl 21244
law 21257
subst 21256 369 5 10925 21258
subst 21247 21248 5710 21254 21259
spec 19658 5044 19659
subst 21243 21244 5710 21260 21261
refl 21194
law 21263
subst 21242 21192 5710 21262 21264
subst 21198 21199 21158 21240 21265
spec 21136 5710 21137
subst 21156 21194 21158 21266 21267
subst 21156 21158 20997 21191 21268
* 13387 1580
* 5049 5013
= 21271 19728
= 5013 1
* 5049 5
* 3053 17
= 21275 1
+ 369 148
+ 5134 146
= 21278 1
+ 5 148
+ 17 146
= 21281 25
refl 21280
law 21283
subst 21282 148 5044 19593 21284
+ 1 146
= 21278 21286
refl 21277
law 21288
subst 21287 369 5 10925 21289
subst 21279 21280 5710 21285 21290
spec 19749 5 19750
subst 21276 21277 5710 21291 21292
= 5013 4318
refl 1580
law 21295
subst 21294 243 5049 5097 21296
subst 21273 21274 5710 21293 21297
refl 21270
law 21299
subst 21272 1580 5710 21298 21300
* 1 5013
= 20986 21302
refl 20980
law 21304
subst 21303 168 13387 13409 21305
subst 20988 21270 21154 21301 21306
subst 20988 21154 20997 21269 21307
subst 20988 20997 20989 21153 21308
subst 20988 20989 15176 20994 21309
subst 20987 20980 15176 21310 21305
* 16687 1
= 21312 20864
= 1 20983
= 20983 1
* 667 243
* 21316 15176
* 674 348
* 21318 16687
* 1 16687
= 21319 21320
spec 8162 243 8163
refl 21317
law 21323
subst 21321 21316 15176 21322 21324
= 1 21319
* 21318 1
* 674 721
= 21327 21328
spec 8191 243 8192
spec 21329 15176 21330
subst 21326 21317 20981 21331 21324
subst 21315 21317 20813 21325 21332
refl 20981
law 21334
subst 21314 20981 20813 21333 21335
refl 20814
law 21337
subst 21313 20813 20981 21336 21338
subst 20985 15176 20980 21311 21339
* 5013 1
* 15724 21341
* 20986 7148
= 21342 21343
* 15770 59
* 718 11138
= 21345 21346
all 21347
* 9485 59
* 1027 70
= 21349 21350
all 21351
all 21352
spec 525 168 2311
spec 21353 667 21354
spec 21348 1580 21355
spec 21344 20847 21356
subst 20979 20982 20814 21340 21357
refl 20868
law 21359
subst 20978 20868 20814 21358 21360
refl 20862
law 21362
subst 20977 20814 20868 21361 21363
subst 20867 20870 20853 20975 21364
+ 20859 1
= 20860 21366
refl 20858
law 21368
subst 21367 20812 20815 2311 21369
subst 20861 20862 20853 21365 21370
+ 20840 1
* 16688 21372
+ 20859 20953
= 21373 21374
* 20829 8
+ 20830 20959
= 21376 21377
all 21378
spec 74 15177 2311
spec 21379 20848 21380
spec 21375 1 21381
subst 20856 20858 20853 21371 21382
mp 20854 20855 21383
intro 21384
mp 20846 20850 21385
intro 21386
mp 20838 2311 21387
intro 21388
gen 21389
mp 20818 20827 21390
intro 21391
dne 21392
mp 20811 2311 21393
intro 21394
gen 21395
mp 20714 20802 21396
intro 21397
dne 21398
mp 20711 2311 21399
intro 21400
gen 21401
mp 339 2311 21402
intro 21403
dne 21404
intro 21405
intro 21406
intro 21407
intro 21408
gen 21409
gen 21410
gen 21411
gen 21412
mp 564 20701 21413
intro 21414
* 2201 69
= 21416 1
* 112 83
* 112 69
* 127 21419
= 21420 1
* 112 10829
* 146 148
= 1 21423
spec 21055 70 21056
refl 521
law 21426
subst 21424 521 21422 21425 21427
= 21420 3426
= 21419 1
* 17 148
= 1 21431
= 21431 1
= 21431 70
refl 10829
law 21435
subst 21434 70 4318 5109 21436
subst 21433 20644 20511 20665 21437
subst 21432 10829 20511 21438 21436
* 17 64
= 21025 1
* 1 69
= 21034 59
refl 21442
law 21444
subst 21443 69 7166 7217 21445
* 4318 5
spec 20266 5 20267
* 70 5
= 21046 4318
refl 21449
law 21451
subst 21450 70 4318 5109 21452
= 1 21046
spec 7189 5 20276
subst 21454 21449 21440 21455 21452
subst 21441 21449 21447 21453 21456
subst 21441 21447 21442 21448 21457
subst 21441 21442 20511 21446 21458
= 21419 446
refl 83
law 21461
subst 21460 59 64 10875 21462
subst 21430 21440 20511 21459 21463
subst 21430 20511 10829 21439 21464
refl 21418
law 21466
subst 21429 83 10829 21465 21467
subst 21421 21422 521 21428 21468
spec 19569 59 19570
subst 21417 21418 521 21469 21470
gen 21471
gen 21472
gen 21473
gen 21474
mp 526 21415 21475
intro 21476
spec 236 1 2311
mp 235 21478 2311
* 17 20164
s 21480
= 1054 21481
imp 21482 89
all 21483
imp 21484 89
s 59
* 6 21486
= 21487 513
spec 21483 21486 2311
s 64
* 193 21490
* 1 1
* 1 21492
s 21493
= 21491 21494
subst 2178 5 193 2311 4914
* 6 5
s 21497
* 15412 21498
= 21499 1
+ 21492 21493
+ 21492 21501
+ 21492 21502
+ 1 21503
+ 1 21504
+ 1 21505
+ 51 21506
+ 51 21507
* 193 193
* 193 21509
s 21510
* 6 6
* 6 21512
s 21513
= 1 21514
= 21514 1
+ 21507 51
+ 511 512
+ 511 21518
+ 511 21519
+ 5 21520
+ 5 21521
+ 5 21522
+ 51 21523
+ 21524 51
= 21525 1
+ 21506 51
+ 51 21527
+ 21523 51
+ 51 21529
= 21530 231
= 21529 1
+ 51 21505
+ 1 21533
spec 5185 21505 5187
+ 21505 51
+ 1 21536
+ 21522 51
+ 5 21538
= 21539 8
= 21538 1
+ 51 21504
+ 1 21542
spec 5185 21504 5187
+ 21504 51
+ 1 21545
+ 21521 51
+ 5 21547
= 21548 8
= 21547 1
+ 51 21503
+ 1 21551
spec 5185 21503 5187
+ 21503 51
+ 1 21554
+ 21520 51
+ 5 21556
= 21557 8
= 21556 1
+ 51 21502
+ 21492 21560
+ 511 231
+ 511 1
+ 51 21563
= 21562 21564
+ 20164 8
+ 20164 1
+ 5 21567
= 21566 21568
all 21569
spec 34 21492 2311
spec 21570 51 21571
spec 21565 21502 21572
+ 21502 51
+ 21492 21574
+ 21519 51
+ 511 21576
= 21577 21563
= 21576 1
+ 51 21501
+ 21492 21580
spec 21565 21501 21572
+ 21501 51
+ 21492 21583
+ 21518 51
+ 511 21585
= 21586 21563
= 21585 1
+ 51 21493
+ 21492 21589
spec 21565 21493 21572
+ 21493 51
+ 21492 21592
+ 512 51
+ 511 21594
= 21595 21563
+ 512 1
+ 1 512
= 21597 21598
spec 15 21493 2311
spec 21599 51 21600
refl 21593
law 21602
subst 21596 21592 21589 21601 21603
+ 21518 1
+ 511 21597
= 21605 21606
+ 20164 5
+ 21608 1
= 21609 21566
all 21610
spec 23 21492 2311
spec 21611 21493 21612
spec 21607 51 21613
subst 21588 21593 21590 21604 21614
subst 21588 21590 21580 21591 21615
refl 21584
law 21617
subst 21587 21583 21580 21616 21618
+ 21519 1
+ 511 21605
= 21620 21621
spec 21611 21501 21612
spec 21622 51 21623
subst 21579 21584 21581 21619 21624
subst 21579 21581 21560 21582 21625
refl 21575
law 21627
subst 21578 21574 21560 21626 21628
+ 21520 1
+ 511 21620
= 21630 21631
spec 21611 21502 21612
spec 21632 51 21633
subst 21559 21575 21561 21629 21634
subst 21559 21561 21551 21573 21635
refl 21555
law 21637
subst 21558 21554 21551 21636 21638
+ 21521 1
+ 5 21630
= 21640 21641
spec 22 21503 5197
spec 21642 51 21643
subst 21550 21555 21552 21639 21644
subst 21550 21552 21542 21553 21645
refl 21546
law 21647
subst 21549 21545 21542 21646 21648
+ 21522 1
+ 5 21640
= 21650 21651
spec 22 21504 5197
spec 21652 51 21653
subst 21541 21546 21543 21649 21654
subst 21541 21543 21533 21544 21655
refl 21537
law 21657
subst 21540 21536 21533 21656 21658
+ 21523 1
+ 5 21650
= 21660 21661
spec 22 21505 5197
spec 21662 51 21663
subst 21532 21537 21534 21659 21664
subst 21532 21534 21507 21535 21665
refl 21528
law 21667
subst 21531 21527 21507 21666 21668
+ 21524 1
+ 51 21660
= 21670 21671
spec 3817 21506 3818
spec 21672 51 21673
subst 21526 21528 21508 21669 21674
s 21507
= 1 21525
+ 21507 0
s 21678
+ 21524 0
s 21680
= 21681 193
add0 21507
law 21683
refl 21679
law 21685
subst 21682 21678 21507 21684 21686
addS 21507 0
law 21688
subst 21526 21679 21676 21687 21689
refl 21517
law 21691
subst 21677 21517 21676 21690 21692
= 21514 193
= 21513 1
+ 1 21492
+ 1 21696
+ 51 21697
* 231 21698
+ 5 511
+ 5 21700
+ 51 21701
* 3813 21702
= 21703 1
+ 1 21502
+ 21698 21705
+ 5 21519
+ 21702 21707
= 21708 1
+ 21697 21705
+ 51 21710
+ 21701 21707
+ 51 21712
= 21713 231
= 21712 1
+ 21696 21705
+ 1 21716
+ 21700 21707
+ 5 21718
= 21719 8
= 21718 1
+ 21492 21705
+ 1 21722
+ 511 21707
+ 5 21724
= 21725 8
+ 511 8
+ 5 21563
= 21727 21728
spec 21570 1 21571
spec 21729 21502 21730
refl 21723
law 21732
subst 21726 21722 21504 21731 21733
+ 21700 1
= 21735 21728
spec 22 21492 5197
spec 21736 21705 21737
subst 21721 21723 21505 21734 21738
refl 21717
law 21740
subst 21720 21716 21505 21739 21741
+ 21701 1
+ 5 21735
= 21743 21744
spec 22 21696 5197
spec 21745 21705 21746
subst 21715 21717 21506 21742 21747
refl 21711
law 21749
subst 21714 21710 21506 21748 21750
+ 21702 1
+ 51 21743
= 21752 21753
spec 3817 21697 3818
spec 21754 21705 21755
subst 21709 21711 21507 21751 21756
* 51 21698
* 1 21698
+ 21758 21759
* 51 21702
* 5 21702
+ 21761 21762
= 21763 1
+ 21698 21759
+ 21702 21762
= 21766 21752
= 21762 1
* 1 21697
+ 52 21769
* 5 21701
+ 5738 21771
= 21772 1
+ 1 21769
+ 5 21771
= 21775 8
= 21771 1
* 1 21696
+ 21492 21778
* 5 21700
+ 511 21780
= 21781 21563
* 5 8
+ 511 59
= 21783 21784
spec 73 1 18433
spec 21785 21492 21786
refl 21779
law 21788
subst 21782 21778 21501 21787 21789
spec 21785 21696 21786
subst 21777 21779 21502 21790 21791
refl 21774
law 21793
subst 21776 21769 21502 21792 21794
+ 1 21771
= 21772 21796
refl 21770
law 21798
subst 21797 52 1 7002 21799
subst 21773 21774 21705 21795 21800
spec 18447 21697 18448
subst 21768 21770 21705 21801 21802
refl 21765
law 21804
subst 21767 21759 21705 21803 21805
+ 1 21762
= 21763 21807
= 21761 1
* 51 21697
+ 20316 21810
* 51 21701
+ 20316 21812
= 21813 1
+ 51 21810
+ 51 21812
= 21816 231
= 21812 1
* 51 21696
+ 55 21819
* 51 21700
+ 369 21821
= 21822 1
+ 1 21819
+ 5 21821
= 21825 8
= 21821 1
* 51 21492
+ 55 21828
* 51 511
+ 369 21830
= 21831 1
+ 1 21828
+ 5 21830
= 21834 8
spec 56 21492 2311
refl 21833
law 21837
subst 21835 21828 21492 21836 21838
+ 1 21830
= 21831 21840
refl 21829
law 21842
subst 21841 55 1 11298 21843
subst 21832 21833 21696 21839 21844
spec 10764 1 10765
spec 10763 21492 21846
subst 21827 21829 21696 21845 21847
refl 21824
law 21849
subst 21826 21819 21696 21848 21850
+ 1 21821
= 21822 21852
refl 21820
law 21854
subst 21853 55 1 11298 21855
subst 21823 21824 21697 21851 21856
spec 10763 21696 21846
subst 21818 21820 21697 21857 21858
refl 21815
law 21860
subst 21817 21810 21697 21859 21861
+ 1 21812
= 21813 21863
refl 21811
law 21865
subst 21864 20316 51 20331 21866
subst 21814 21815 21698 21862 21867
spec 20338 21697 20339
subst 21809 21811 21698 21868 21869
refl 21760
law 21871
subst 21808 21758 21698 21870 21872
subst 21764 21765 21706 21806 21873
spec 4009 1 4010
spec 4008 21698 21875
subst 21704 21760 21706 21874 21876
subst 21704 21706 21507 21757 21877
* 231 21509
* 3813 21512
= 21880 4006
= 21512 1
* 231 231
* 3813 3813
= 21884 1
+ 231 21696
spec 3816 21696 20768
* 1 231
+ 20336 21888
* 51 3813
* 5 3813
+ 21890 21891
= 21892 1
+ 231 21888
+ 3813 21891
= 21895 3814
= 21891 1
+ 52 21492
+ 5738 511
+ 1 511
= 21899 21900
refl 21898
law 21902
subst 21901 52 1 7002 21903
spec 18447 1 18448
subst 21897 21898 21696 21904 21905
refl 21894
law 21907
subst 21896 21888 21696 21906 21908
+ 1 21891
= 21892 21910
= 21890 1
+ 20316 369
= 21913 1
+ 51 55
+ 51 369
= 21916 231
refl 21915
law 21918
subst 21917 55 1 11298 21919
+ 1 369
= 21913 21921
refl 20337
law 21923
subst 21922 20316 51 20331 21924
subst 21914 21915 231 21920 21925
spec 20338 1 20339
subst 21912 20337 231 21926 21927
refl 21889
law 21929
subst 21911 20336 231 21928 21930
subst 21893 21894 21886 21909 21931
spec 4008 231 21875
subst 21885 21889 21886 21932 21933
subst 21885 21886 21698 21887 21934
* 231 193
* 3813 6
= 21937 4006
refl 21936
law 21939
subst 21938 193 231 20791 21940
* 1 6
= 21512 21942
refl 21509
law 21944
subst 21943 193 231 20791 21945
subst 21882 21936 21883 21941 21946
subst 21882 21883 21698 21935 21947
refl 21879
law 21949
subst 21881 21509 21698 21948 21950
* 1 21512
= 21513 21952
refl 21510
law 21954
subst 21953 193 231 20791 21955
subst 21695 21879 21699 21951 21956
subst 21695 21699 21507 21878 21957
refl 21511
law 21959
subst 21694 21510 21507 21958 21960
subst 21516 21676 21517 21693 21961
subst 21516 21517 21508 21675 21962
subst 21515 21511 21508 21963 21960
+ 51 231
+ 51 21696
* 21965 21966
+ 51 3813
+ 51 21700
* 21968 21969
= 21970 1
+ 1 21705
+ 51 21972
+ 21966 21973
+ 5 21707
+ 51 21975
+ 21969 21976
= 21977 1
+ 21696 21973
+ 51 21979
+ 21700 21976
+ 51 21981
= 21982 231
= 21981 1
+ 21492 21973
+ 1 21985
+ 511 21976
+ 5 21987
= 21988 8
= 21987 1
+ 21492 21972
+ 51 21991
+ 511 21975
+ 51 21993
= 21994 231
= 21993 1
spec 21729 21705 21730
subst 21996 21723 21505 21734 21997
refl 21992
law 21999
subst 21995 21991 21505 21998 22000
spec 21565 21972 21572
subst 21990 21992 21533 22001 22002
refl 21986
law 22004
subst 21989 21985 21533 22003 22005
spec 21736 21973 21737
subst 21984 21986 21534 22006 22007
subst 21984 21534 21507 21535 22008
refl 21980
law 22010
subst 21983 21979 21507 22009 22011
+ 21969 1
+ 51 21735
= 22013 22014
spec 3817 21696 3818
spec 22015 21973 22016
subst 21978 21980 21508 22012 22017
* 51 21966
* 231 21966
+ 22019 22020
* 51 21969
* 3813 21969
+ 22022 22023
= 22024 1
+ 21966 22020
+ 21969 22023
= 22027 22013
= 22023 1
+ 1 21501
+ 21966 22030
+ 5 21518
+ 21969 22032
= 22033 1
+ 21696 22030
+ 51 22035
+ 21700 22032
+ 51 22037
= 22038 231
= 22037 1
+ 21492 22030
+ 1 22041
+ 511 22032
+ 5 22043
= 22044 8
spec 21729 21501 21730
refl 22042
law 22047
subst 22045 22041 21705 22046 22048
spec 21736 22030 21737
subst 22040 22042 21972 22049 22050
refl 22036
law 22052
subst 22039 22035 21972 22051 22053
spec 22015 22030 22016
subst 22034 22036 21973 22054 22055
* 1 21966
+ 22019 22057
* 5 21969
+ 22022 22059
= 22060 1
+ 21966 22057
+ 21969 22059
= 22063 22013
= 22059 1
+ 52 21778
+ 5738 21780
= 22067 1
+ 1 21778
+ 5 21780
= 22070 8
refl 22069
law 22072
subst 22071 21778 21501 21787 22073
+ 1 21780
= 22067 22075
refl 22066
law 22077
subst 22076 52 1 7002 22078
subst 22068 22069 22030 22074 22079
spec 18447 21696 18448
subst 22065 22066 22030 22080 22081
refl 22062
law 22083
subst 22064 22057 22030 22082 22084
+ 1 22059
= 22060 22086
= 22022 1
+ 20316 21819
+ 20316 21821
= 22090 1
+ 51 21819
+ 51 21821
= 22093 231
refl 22092
law 22095
subst 22094 21819 21696 21848 22096
= 22090 21852
refl 22089
law 22099
subst 22098 20316 51 20331 22100
subst 22091 22092 21966 22097 22101
spec 20338 21696 20339
subst 22088 22089 21966 22102 22103
refl 22058
law 22105
subst 22087 22019 21966 22104 22106
subst 22061 22062 22031 22085 22107
spec 4008 21966 21875
subst 22029 22058 22031 22108 22109
subst 22029 22031 21973 22056 22110
refl 22026
law 22112
subst 22028 22020 21973 22111 22113
+ 1 22023
= 22024 22115
refl 22021
law 22117
subst 22116 22019 21966 22104 22118
subst 22025 22026 21974 22114 22119
* 21968 1
+ 55 4006
= 22121 22122
spec 4009 231 4010
spec 22123 21966 22124
subst 21971 22021 21974 22120 22125
subst 21971 21974 21508 22018 22126
* 193 1
s 22128
* 21965 22129
* 21968 21498
= 22131 22121
= 21498 1
+ 21696 51
+ 21700 51
= 22135 1
+ 51 21492
+ 1 22137
spec 5185 21492 5187
+ 21492 51
+ 1 22140
+ 511 51
+ 5 22142
= 22143 8
= 21563 21900
spec 15 21492 2311
spec 22145 51 22146
refl 22141
law 22148
subst 22144 22140 22137 22147 22149
spec 21736 51 21737
subst 22136 22141 22138 22150 22151
subst 22136 22138 21966 22139 22152
s 21696
= 1 22135
+ 21696 0
s 22156
+ 21700 0
s 22158
= 22159 193
add0 21696
law 22161
refl 22157
law 22163
subst 22160 22156 21696 22162 22164
addS 21696 0
law 22166
subst 22136 22157 22154 22165 22167
refl 22134
law 22169
subst 22155 22134 22154 22168 22170
= 21498 193
= 21497 1
* 231 1
* 3813 5
= 22175 1
+ 55 21492
+ 369 511
= 22178 21900
refl 22177
law 22180
subst 22179 55 1 11298 22181
spec 4008 1 21875
subst 22176 22177 21696 22182 22183
= 21497 64
refl 22128
law 22186
subst 22185 193 231 20791 22187
subst 22173 22174 21696 22184 22188
refl 22129
law 22190
subst 22172 22128 21696 22189 22191
subst 22133 22154 22134 22171 22192
subst 22133 22134 21966 22153 22193
refl 22130
law 22195
subst 22132 22129 21966 22194 22196
* 1 21498
= 21499 22198
s 193
= 15412 1
+ 231 51
+ 3813 51
= 22203 1
+ 51 20772
+ 51 20746
= 22206 231
refl 22205
law 22208
subst 22207 20772 231 20774 22209
spec 3816 51 20768
subst 22204 22205 21965 22210 22211
s 231
= 1 22203
+ 231 0
s 22215
+ 3813 0
s 22217
= 22218 193
add0 231
law 22220
refl 22216
law 22222
subst 22219 22215 231 22221 22223
addS 231 0
law 22225
subst 22204 22216 22213 22224 22226
refl 22202
law 22228
subst 22214 22202 22213 22227 22229
= 15412 193
refl 22200
law 22232
subst 22231 193 231 20791 22233
subst 22201 22213 22202 22230 22234
subst 22201 22202 21965 22212 22235
* 22200 22129
refl 22237
law 22238
subst 22199 22200 21965 22236 22239
subst 21500 22130 21967 22197 22240
subst 21500 21967 21508 22127 22241
subst 21500 21508 21511 21964 22242
subst 21495 193 5 21496 22243
mp 21488 21489 22244
intro 22245
mp 21485 2311 22246
intro 22247
gen 22248
mp 196 21479 22249
intro 22250
dne 22251
intro 22252
gen 22253
mp 519 21477 22254
intro 22255
imp 499 89
all 22257
= 17074 17
imp 22259 89
all 22260
imp 22261 89
imp 22262 89
imp 766 22263
imp 22264 89
imp 22265 89
all 22266
imp 22267 89
* 193 5
spec 260 22269 2311
spec 22268 17 22270
imp 774 89
all 22272
imp 22273 89
spec 22272 1 2311
imp 17081 774
* 544 1
+ 22277 5
= 22278 667
imp 22279 89
all 22280
imp 22281 89
imp 22282 89
imp 14913 22283
imp 22284 89
imp 22285 14922
all 22286
= 492 674
imp 22288 89
all 22289
imp 22290 89
imp 22291 89
imp 393 22292
imp 22293 89
= 674 395
imp 22295 89
all 22296
imp 22297 89
imp 22298 89
imp 393 22299
imp 22300 89
imp 22294 22301
all 22302
all 22303
spec 503 112 2311
spec 22304 17 22305
spec 22287 5 22306
spec 22276 1 22307
mp 499 22308 2311
mp 402 22275 22309
intro 22310
mp 22274 2311 22311
intro 22312
gen 22313
mp 22258 22271 22314
intro 22315
dne 22316
gen 22317
gen 22318
gen 22319
mp 510 22256 22320
intro 22321
mp 498 2311 17220
intro 22323
dne 22324
mp 393 2311 22325
mp 496 2311 2311
intro 22327
intro 22328
mp 498 2311 22329
intro 22330
dne 22331
spec 623 1 2311
= 1 17233
subst 22334 492 127 2311 17241
subst 4650 492 395 17242 22335
mp 396 22333 22336
intro 22337
mp 625 2311 22338
intro 22339
gen 22340
mp 495 22332 22341
intro 22342
dne 22343
mp 399 22326 22344
intro 22345
intro 22346
gen 22347
gen 22348
gen 22349
gen 22350
mp 504 22322 22351
intro 22352
= 8 243
imp 22354 89
all 22355
imp 22356 89
imp 22357 476
imp 235 22358
all 22359
imp 22360 480
imp 22361 89
imp 22362 89
imp 235 22363
imp 22364 89
imp 22365 89
all 22366
imp 22367 89
imp 488 22368
all 22369
imp 216 89
all 22371
imp 22372 89
imp 22373 476
imp 235 22374
all 22375
imp 22376 200
imp 22377 89
imp 22378 89
imp 235 22379
imp 22380 89
imp 22381 89
all 22382
imp 22383 89
ind 488
= 59 168
imp 22386 89
all 22387
imp 22388 89
imp 22373 22389
imp 235 22390
all 22391
imp 102 89
imp 22392 22393
imp 22394 89
imp 22395 89
imp 241 22396
imp 22397 89
spec 22382 193 2311
mp 241 2311 20716
= 231 0
imp 22401 89
all 22402
imp 22403 89
spec 181 0 2311
spec 4603 1 4604
spec 4602 0 22406
mp 235 22407 2311
mp 22373 22408 2311
mp 22404 22405 22409
intro 22410
dne 22411
intro 22412
intro 22413
gen 22414
mp 22392 2311 22415
mp 102 22416 17056
intro 22417
mp 22395 22400 22418
intro 22419
mp 22398 22399 22420
intro 22421
mp 22384 22385 22422
= 8 348
imp 22424 89
all 22425
imp 22426 89
imp 22427 476
imp 235 22428
all 22429
imp 785 89
imp 22430 22431
imp 22432 89
imp 22433 89
imp 235 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
* 5 168
= 231 22440
imp 22441 89
all 22442
imp 22443 89
= 59 4990
imp 22445 89
all 22446
imp 22447 89
imp 22357 22448
imp 235 22449
all 22450
= 113 22440
imp 22452 89
all 22453
imp 22454 89
imp 22455 89
imp 22451 22456
imp 22457 89
imp 22458 89
imp 22444 22459
imp 22460 89
spec 22437 21942 2311
spec 444 1 2311
spec 443 6 22463
mp 235 22464 2311
spec 241 5 2311
mp 4946 22465 22466
mp 22444 2311 22467
= 1 168
imp 22469 89
= 70 112
imp 22471 89
all 22472
imp 22473 89
= 70 148
imp 22475 89
all 22476
imp 22477 89
imp 22474 22478
spec 457 1 2311
spec 456 5 22480
spec 22479 168 22481
imp 534 579
imp 235 22483
spec 22484 1 2311
mp 235 22485 2311
spec 459 17 20046
spec 209 168 20044
mp 22357 22488 2311
mp 22470 22489 2311
mp 247 22487 22490
mp 472 22486 22491
mp 476 22482 22492
mp 22448 2311 22493
intro 22494
= 64 22440
spec 22446 5 2311
= 4318 4990
subst 4921 1 168 2311 4923
= 248 13339
spec 66 168 2311
spec 22500 5 22501
subst 22498 168 1 22499 22502
mp 22496 22497 22503
intro 22504
mp 22448 2311 22505
intro 22506
mp 22470 22495 22507
intro 22508
dne 22509
intro 22510
intro 22511
gen 22512
mp 22451 2311 22513
= 8 22440
imp 22515 89
all 22516
imp 22517 89
spec 16208 1 16209
spec 17895 21942 22519
mp 121 22520 2311
spec 467 1 2311
spec 466 6 22522
mp 4946 22523 22466
mp 22518 22521 22524
mp 22455 22514 22525
intro 22526
mp 22458 22468 22527
intro 22528
mp 22461 22462 22529
intro 22530
intro 22531
mp 121 2311 2311
intro 22533
intro 22534
mp 481 2311 22535
intro 22536
dne 22537
mp 121 22532 22538
intro 22539
mp 479 2311 2311
intro 22541
intro 22542
mp 481 2311 22543
intro 22544
dne 22545
mp 479 22540 22546
intro 22547
mp 482 2311 2311
intro 22549
intro 22550
mp 484 2311 22551
intro 22552
dne 22553
mp 482 22548 22554
intro 22555
mp 484 2311 16376
intro 22557
dne 22558
mp 235 22556 22559
intro 22560
mp 485 22561 2311
mp 22439 2311 22562
intro 22563
gen 22564
mp 487 2311 22565
intro 22566
dne 22567
intro 22568
gen 22569
mp 22370 22423 22570
gen 22571
mp 490 22353 22572
intro 22573
+ 5053 1
= 22575 69
imp 22576 89
all 22577
imp 22578 89
= 25 5053
imp 22580 89
all 22581
imp 22582 89
= 113 5055
imp 22584 89
all 22585
imp 22586 89
+ 5055 1
= 22588 5
imp 22589 89
all 22590
imp 22591 89
imp 22592 121
imp 22587 22593
spec 17896 5738 17897
spec 22594 59 22595
= 5 5738
imp 2218 121
spec 110 5 2311
spec 22598 5738 22599
= 1 5053
refl 5738
law 22602
subst 22601 5738 5 5743 22603
mp 22597 22600 22604
mp 22583 22596 22605
= 22588 148
imp 22607 89
all 22608
imp 22609 89
imp 235 22610
imp 3682 22611
= 147 2211
imp 22613 89
all 22614
imp 22615 89
imp 108 22616
imp 3686 22617
all 22618
= 3697 148
imp 22620 89
all 22621
imp 22622 89
imp 108 22623
imp 4646 22624
all 22625
all 22626
spec 157 5 2311
spec 22627 5 22628
spec 22619 51 22629
spec 22612 1 22630
mp 6712 22631 16405
mp 235 22632 2311
mp 22579 22606 22633
intro 22634
gen 22635
gen 22636
mp 468 22574 22637
intro 22638
+ 13392 1
= 22640 20746
imp 22641 89
all 22642
imp 22643 89
= 9636 18
imp 22645 89
all 22646
imp 22647 89
imp 22648 17893
all 22649
spec 166 5 2311
spec 22650 1 22651
spec 164 51 22652
= 169 20746
imp 22654 89
all 22655
imp 22656 89
= 22640 168
imp 22658 89
all 22659
imp 22660 89
+ 5077 1
= 22662 243
imp 22663 89
all 22664
imp 22665 89
= 22662 5
imp 22667 89
all 22668
imp 22669 89
imp 3132 22670
imp 22666 22671
+ 3050 1
= 22673 17
imp 22674 89
all 22675
imp 22676 89
= 22673 5
imp 22678 89
all 22679
imp 22680 89
imp 108 22681
imp 22677 22682
all 22683
spec 125 20746 2311
spec 22684 6 22685
spec 22672 20772 22686
= 20746 6
imp 20749 22670
spec 110 20746 2311
spec 22689 6 22690
refl 6
law 22692
subst 22469 6 3813 20761 22693
subst 20749 3813 6 22694 20747
mp 22688 22691 22695
mp 22661 22687 22696
= 7 20746
imp 22698 89
all 22699
imp 22700 89
imp 186 3132
imp 4658 22702
spec 6690 193 6691
spec 22703 20772 22704
mp 173 22705 2311
= 193 20772
imp 20771 186
spec 110 193 2311
spec 22708 20772 22709
subst 20775 20772 231 20774 20789
subst 20771 231 20772 22711 20791
mp 22707 22710 22712
mp 22701 22706 22713
mp 22657 22697 22714
mp 22644 22653 22715
intro 22716
gen 22717
gen 22718
mp 461 22639 22719
intro 22720
= 3426 291
imp 22722 89
all 22723
imp 22724 89
* 112 64
= 22726 69
spec 22723 64 2311
* 127 7166
= 22729 1
* 446 5
* 2211 17
= 22732 4318
refl 22731
law 22734
subst 22733 446 17 2311 22735
= 1 22732
spec 10598 1 10599
spec 12174 5 22738
subst 22737 22731 22726 22739 22735
subst 22730 22731 69 22736 22740
mp 22727 22728 22741
intro 22742
mp 22725 2311 22743
intro 22744
gen 22745
mp 449 2311 22746
intro 22747
dne 22748
intro 22749
gen 22750
gen 22751
gen 22752
mp 458 22721 22753
intro 22754
+ 20316 1
= 22756 69
imp 22757 89
all 22758
imp 22759 89
= 231 20316
imp 22761 89
all 22762
imp 22763 89
= 22756 5
imp 22765 89
all 22766
imp 22767 89
imp 22768 235
imp 22764 22769
spec 4603 20316 4604
spec 22770 59 22771
= 51 20316
= 51 1
imp 22774 235
spec 110 51 2311
spec 22775 20316 22776
= 1 20316
refl 20316
law 22779
subst 22778 20316 51 20331 22780
mp 22773 22777 22781
mp 22764 22772 22782
= 22756 148
imp 22784 89
all 22785
imp 22786 89
imp 235 22787
imp 286 22788
= 17948 2211
imp 22790 89
all 22791
imp 22792 89
imp 108 22793
imp 530 22794
all 22795
spec 17963 5 17964
spec 22796 51 22797
spec 22789 1 22798
mp 313 22799 2311
mp 235 22800 2311
mp 22760 22783 22801
intro 22802
intro 22803
gen 22804
gen 22805
mp 445 22755 22806
intro 22807
= 51 376
imp 22809 89
all 22810
imp 22811 89
imp 22812 89
imp 374 22813
imp 22814 89
= 51 395
imp 22816 89
all 22817
imp 22818 89
imp 22819 89
imp 393 22820
imp 22821 89
= 51 414
imp 22823 89
all 22824
imp 22825 89
imp 22826 89
imp 412 22827
imp 22828 89
imp 22822 22829
imp 387 22830
all 22831
all 22832
imp 22815 89
imp 22833 22834
imp 22835 89
imp 22836 89
imp 22815 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
spec 435 51 2311
s 20316
= 368 22844
imp 22845 89
all 22846
imp 22847 89
* 1 22844
+ 22849 51
= 51 22850
imp 22851 89
all 22852
imp 22853 89
imp 22854 89
imp 22848 22855
imp 22856 89
* 168 51
s 22858
= 7 22859
imp 22860 89
all 22861
imp 22862 89
* 1 22859
+ 22864 5
= 51 22865
imp 22866 89
all 22867
imp 22868 89
imp 22869 89
imp 22863 22870
imp 22871 89
* 406 51
s 22873
= 405 22874
imp 22875 89
all 22876
imp 22877 89
* 1 22874
+ 22879 403
= 51 22880
imp 22881 89
all 22882
imp 22883 89
imp 22884 89
imp 22878 22885
imp 22886 89
imp 22872 22887
imp 387 22888
all 22889
all 22890
imp 22857 89
imp 22891 22892
imp 22893 89
imp 22894 89
imp 22857 22895
imp 22896 89
spec 22840 51 2311
+ 367 0
= 22899 22844
spec 22846 0 2311
= 22899 1
= 1 22844
= 22844 1
= 22844 193
refl 22844
law 22906
subst 22905 20316 51 20331 22907
subst 22904 367 3981 4031 22908
subst 22903 22844 3981 22909 22907
+ 3981 0
add0 3981
law 22912
= 22899 20777
refl 22899
law 22915
subst 22914 367 3981 4031 22916
subst 22902 22911 3981 22913 22917
subst 22902 3981 22844 22910 22918
mp 22900 22901 22919
intro 22920
mp 22848 2311 22921
* 0 22844
+ 22923 51
= 51 22924
spec 22852 0 2311
= 1 22924
= 22924 1
+ 0 51
spec 3 51 2311
= 22924 20772
= 22923 1
* 0 3981
spec 49 3981 2311
= 22923 48
refl 22923
law 22936
subst 22935 22844 3981 22909 22937
subst 22932 22933 0 22934 22938
refl 22924
law 22940
subst 22931 22923 0 22939 22941
subst 22928 22929 51 22930 22942
subst 22927 22924 51 22943 22941
mp 22925 22926 22944
intro 22945
mp 22854 22922 22946
intro 22947
mp 22857 2311 22948
mp 22891 2311 16462
mp 22857 22950 22948
intro 22951
mp 22894 22949 22952
intro 22953
mp 22897 22898 22954
intro 22955
mp 22842 22843 22956
intro 22957
mp 437 22808 22958
intro 22959
+ 5013 1
= 22961 148
imp 22962 89
all 22963
imp 22964 89
= 355 5013
imp 22966 89
all 22967
imp 22968 89
s 10602
+ 22970 1
= 22971 5234
imp 22972 89
all 22973
imp 22974 89
+ 5234 1
= 22976 5
imp 22977 89
all 22978
imp 22979 89
= 22971 5
imp 22981 89
all 22982
imp 22983 89
imp 22980 22984
imp 22975 22985
s 10604
+ 22987 1
= 22988 17
imp 22989 89
all 22990
imp 22991 89
= 22988 5
imp 22993 89
all 22994
imp 22995 89
imp 108 22996
imp 22992 22997
all 22998
spec 125 20158 2311
spec 22999 1580 23000
spec 22986 70 23001
+ 146 51
+ 23003 1
= 23004 5013
imp 23005 89
all 23006
imp 23007 89
= 355 23003
imp 23009 89
all 23010
imp 23011 89
+ 10602 51
= 22971 23013
imp 23014 89
all 23015
imp 23016 89
+ 23013 1
= 23018 5
imp 23019 89
all 23020
imp 23021 89
imp 23022 22984
imp 23017 23023
+ 148 51
spec 22999 23025 23000
spec 23024 1580 23026
= 20158 23025
= 354 1
imp 23029 22984
spec 110 20158 2311
spec 23030 23025 23031
= 1 23003
= 23003 1
spec 21022 51 21023
= 23003 20772
refl 23025
law 23037
subst 23036 148 5044 19593 23038
subst 23034 20363 20178 23035 23039
subst 23033 23025 20178 23040 23038
s 5044
+ 5712 51
= 1 23043
= 23043 1
+ 5712 0
s 23046
= 23047 193
add0 5044
law 23049
refl 20369
law 23051
subst 23048 20368 5044 23050 23052
addS 5044 0
law 23054
subst 23045 20369 23042 23053 23055
refl 20363
law 23057
subst 23044 20363 23042 23056 23058
= 354 193
refl 20158
law 23061
subst 23060 148 5044 19593 23062
subst 23029 23042 20363 23059 23063
subst 23029 20363 20178 23035 23064
subst 23029 20178 23025 23041 23065
mp 23028 23032 23066
mp 23012 23027 23067
+ 146 17
+ 23069 1
= 23070 5013
imp 23071 89
all 23072
imp 23073 89
= 23004 23069
imp 23075 89
all 23076
imp 23077 89
+ 10602 112
= 23018 23079
imp 23080 89
all 23081
imp 23082 89
+ 23079 1
= 23084 5
imp 23085 89
all 23086
imp 23087 89
imp 23088 23022
imp 23083 23089
+ 10604 51
+ 23091 1
= 23092 17
imp 23093 89
all 23094
imp 23095 89
= 23092 5
imp 23097 89
all 23098
imp 23099 89
imp 108 23100
imp 23096 23101
all 23102
+ 148 5
spec 125 23025 2311
spec 23103 23104 23105
spec 23090 1580 23106
= 147 146
imp 23108 89
all 23109
imp 23110 89
+ 10602 1
= 23112 10602
imp 23113 89
all 23114
imp 23115 89
+ 10602 5
= 23018 23117
imp 23118 89
all 23119
imp 23120 89
imp 235 23121
imp 23116 23122
+ 10604 1
= 23124 10604
imp 23125 89
all 23126
imp 23127 89
+ 10604 17
+ 23129 1
+ 10604 5
= 23130 23131
imp 23132 89
all 23133
imp 23134 89
imp 108 23135
imp 23128 23136
all 23137
+ 11022 1
= 23139 112
imp 23140 89
all 23141
imp 23142 89
+ 11022 17
+ 23144 1
= 23145 135
imp 23146 89
all 23147
imp 23148 89
imp 108 23149
imp 23143 23150
all 23151
all 23152
spec 144 148 2311
spec 23153 148 23154
spec 23138 51 23155
spec 23123 5 23156
spec 92 148 2311
mp 23111 23157 23158
mp 313 23159 2311
mp 23078 23107 23160
= 23104 1580
= 23069 1
imp 23163 23088
spec 110 23104 2311
spec 23164 1580 23165
= 1 5013
subst 23167 1580 5710 21298 21296
+ 5044 5
spec 21022 5 21023
= 23069 42
refl 23104
law 23172
subst 23171 148 5044 19593 23173
subst 23163 23169 5710 23170 23174
subst 23163 5710 1580 23168 23175
mp 23162 23166 23176
mp 23074 23161 23177
mp 23008 23068 23178
mp 22969 23002 23179
= 22976 2211
imp 23181 89
all 23182
imp 23183 89
imp 121 23184
imp 1606 23185
= 17621 3213
imp 23187 89
all 23188
imp 23189 89
imp 108 23190
imp 2488 23191
all 23192
= 17692 148
imp 23194 89
all 23195
imp 23196 89
imp 108 23197
imp 2569 23198
all 23199
all 23200
spec 157 243 2311
spec 23201 17 23202
spec 23193 5 23203
spec 23186 1 23204
mp 353 23205 2311
mp 108 23206 2311
mp 22965 23180 23207
intro 23208
intro 23209
intro 23210
gen 23211
gen 23212
gen 23213
gen 23214
mp 366 22960 23215
intro 23216
mp 186 2311 17742
intro 23218
dne 23219
intro 23220
gen 23221
gen 23222
mp 347 23217 23223
intro 23224
imp 4921 89
spec 209 5 20044
imp 480 472
spec 206 5 2311
spec 23228 1 23229
mp 200 23230 2311
mp 204 23227 23231
spec 22598 1 22599
subst 4921 1 5 2311 4923
mp 104 23233 23234
mp 108 2311 23235
intro 23236
mp 23226 23232 23237
intro 23238
gen 23239
gen 23240
mp 343 23225 23241
intro 23242
imp 1381 323
imp 132 191
imp 23245 89
imp 23244 23246
imp 23247 89
imp 23248 89
all 23249
imp 23250 89
spec 23249 1 2311
intro 2311
mp 327 2311 23253
mp 117 2311 2311
intro 23255
dne 23256
intro 23257
mp 328 23254 23258
intro 23259
mp 331 23252 23260
intro 23261
mp 23251 2311 23262
intro 23263
gen 23264
mp 203 23231 23265
intro 23266
dne 23267
mp 334 2311 23268
intro 23269
= 20777 5
imp 204 23271
imp 108 1961
imp 23273 89
imp 23272 23274
imp 23275 89
spec 332 0 2311
= 6740 1
spec 214 1 2311
spec 213 5 23279
mp 204 23280 2311
mp 108 23281 2311
subst 23278 1 5 23282 20781
intro 23283
mp 23272 2311 23284
mp 23273 23285 6675
intro 23286
mp 23276 23277 23287
intro 23288
mp 334 2311 23289
intro 23290
mp 200 23270 23291
intro 23292
dne 23293
gen 23294
gen 23295
mp 336 23243 23296
intro 23297
imp 280 191
= 4995 127
imp 23300 89
imp 290 23301
imp 23302 89
imp 23303 89
all 23304
imp 23305 89
imp 286 23306
imp 23307 89
imp 23299 23308
imp 23309 89
imp 23310 89
all 23311
imp 23312 89
imp 2443 191
imp 2216 89
all 23315
imp 23316 89
imp 530 23317
imp 23318 89
imp 23314 23319
imp 23320 89
imp 23321 89
all 23322
imp 23323 89
spec 23322 5 2311
imp 296 4151
imp 2216 4186
all 23327
imp 4264 4215
all 23329
all 23330
spec 307 112 2311
spec 23331 17 23332
spec 23328 5 23333
spec 23326 1 23334
mp 270 23335 2311
mp 303 23325 23336
intro 23337
mp 23324 2311 23338
intro 23339
gen 23340
mp 272 2311 23341
intro 23342
dne 23343
mp 23313 2311 23344
intro 23345
gen 23346
mp 275 4865 23347
intro 23348
dne 23349
mp 320 2311 23350
intro 23351
imp 191 1961
* 5 0
+ 23354 1
= 23355 17
imp 23356 89
imp 340 23357
imp 23358 89
imp 23359 89
all 23360
imp 23361 89
imp 235 23362
imp 23363 89
imp 23353 23364
imp 23365 89
spec 318 0 2311
mp 23353 2311 6675
mp 23363 23368 4928
intro 23369
mp 23366 23367 23370
intro 23371
mp 320 2311 23372
intro 23373
mp 192 23352 23374
intro 23375
dne 23376
gen 23377
gen 23378
mp 322 23298 23379
intro 23380
mp 282 2311 4968
spec 297 1 2311
mp 270 23383 2311
intro 23384
intro 23385
mp 300 23382 23386
intro 23387
intro 23388
gen 23389
gen 23390
gen 23391
gen 23392
mp 308 23381 23393
intro 23394
imp 23306 89
all 23396
imp 23397 89
imp 2303 89
all 23399
imp 23400 89
= 7 168
imp 23402 89
all 23403
imp 23404 89
+ 1054 5
= 23406 127
imp 23407 89
all 23408
imp 23409 89
imp 23410 89
imp 23405 23411
imp 23412 89
imp 23413 89
all 23414
spec 260 1 2311
spec 259 17 23416
+ 1580 1
= 23418 535
imp 23419 89
imp 6510 23420
imp 23421 89
imp 23422 89
all 23423
imp 23424 89
imp 23425 89
all 23426
imp 23427 89
+ 718 1
= 23429 667
imp 23430 89
imp 19927 23431
imp 23432 89
imp 23433 89
all 23434
imp 23435 89
imp 23436 89
all 23437
imp 23438 89
spec 23437 1 2311
imp 736 23408
imp 23441 89
spec 23423 5 2311
mp 23407 17418 2311
intro 23444
mp 23442 23443 23445
intro 23446
mp 23425 23440 23447
intro 23448
mp 23439 2311 23449
intro 23450
gen 23451
mp 23409 2311 23452
intro 23453
dne 23454
intro 23455
mp 23410 2311 2311
intro 23457
intro 23458
mp 23412 2311 23459
intro 23460
dne 23461
mp 23410 23456 23462
intro 23463
mp 23405 2311 2311
intro 23465
intro 23466
mp 23412 2311 23467
intro 23468
dne 23469
mp 23405 23464 23470
intro 23471
mp 23413 23472 2311
mp 23428 2311 23473
intro 23474
gen 23475
mp 23415 23417 23476
intro 23477
dne 23478
subst 23401 193 5 21496 23479
mp 23398 2311 23480
intro 23481
gen 23482
mp 196 21479 23483
intro 23484
dne 23485
intro 23486
gen 23487
gen 23488
mp 279 23395 23489
intro 23490
= 249 168
imp 23492 89
all 23493
imp 23494 89
imp 23495 89
imp 247 23496
imp 23497 89
imp 23498 89
all 23499
imp 23500 89
imp 259 23501
all 23502
= 23406 0
imp 23504 89
all 23505
imp 23506 89
imp 23507 89
imp 23405 23508
imp 23509 89
imp 23510 89
all 23511
imp 23512 89
ind 259
+ 58 0
= 23515 0
imp 23516 89
all 23517
imp 23518 89
imp 23519 89
imp 241 23520
imp 23521 89
spec 23511 0 2311
* 193 0
+ 23524 0
= 23525 0
spec 23517 0 2311
* 6 0
+ 23528 0
= 23529 1
mul0 193
law 23531
add0 23524
law 23533
subst 23530 23524 0 23532 23534
mp 23526 23527 23535
intro 23536
mp 23519 22400 23537
intro 23538
mp 23522 23523 23539
intro 23540
mp 23513 23514 23541
+ 721 5
= 23543 243
imp 23544 89
all 23545
imp 23546 89
imp 23547 89
imp 6510 23548
imp 23549 89
imp 23550 89
all 23551
imp 23552 89
mp 253 2311 2311
intro 23554
intro 23555
mp 255 2311 23556
intro 23557
dne 23558
+ 8350 5
= 23560 348
imp 23561 89
all 23562
imp 23563 89
imp 23564 89
imp 19927 23565
imp 23566 89
imp 23567 89
all 23568
imp 23569 89
= 6 243
imp 23571 89
= 15120 348
imp 23573 89
all 23574
imp 23575 89
+ 721 168
= 23577 243
imp 23578 89
all 23579
imp 23580 89
imp 23581 89
imp 23576 23582
imp 23583 89
spec 23568 6 2311
imp 20745 89
= 15125 5
imp 23587 89
all 23588
imp 23589 89
imp 23586 23590
imp 3132 23591
spec 210 6 2311
spec 23592 243 23593
mp 16411 23594 2311
mp 23572 23595 2311
mp 23576 2311 23596
+ 248 6
= 23598 168
spec 23579 1 2311
+ 718 168
= 23601 1
s 249
s 17263
= 23604 193
refl 23603
law 23606
subst 23605 249 17 2311 23607
addS 248 5
law 23609
subst 23602 23603 168 23608 23610
mp 23599 23600 23611
intro 23612
mp 23581 23597 23613
intro 23614
mp 23584 23585 23615
intro 23616
mp 23570 2311 23617
intro 23618
+ 721 0
= 23620 243
imp 23621 89
all 23622
imp 23623 89
imp 23624 89
imp 4594 23625
imp 23626 89
spec 23568 0 2311
spec 241 112 2311
mp 4594 2311 23629
* 243 193
+ 23631 0
= 23632 168
spec 23622 193 2311
+ 17666 0
= 23635 1
+ 248 243
= 17511 1
+ 64 1
+ 64 168
= 23639 23640
= 1 348
subst 22469 6 243 2311 22693
refl 243
law 23644
subst 23642 243 6 23643 23645
+ 58 6
refl 23647
law 23648
subst 23641 6 243 23646 23649
subst 23638 23598 168 23611 23650
mulS 243 1
law 23652
add0 23631
law 23654
subst 23636 23631 23637 23653 23655
subst 23636 23637 168 23651 23656
mp 23633 23634 23657
intro 23658
mp 23624 23630 23659
intro 23660
mp 23627 23628 23661
intro 23662
mp 23570 2311 23663
intro 23664
mp 23572 23619 23665
intro 23666
dne 23667
mp 23570 2311 23668
intro 23669
gen 23670
mp 252 23559 23671
intro 23672
dne 23673
intro 23674
mp 255 2311 17402
intro 23676
dne 23677
mp 247 23675 23678
mp 23553 2311 23679
intro 23680
gen 23681
mp 258 2311 23682
intro 23683
dne 23684
intro 23685
gen 23686
mp 23503 23542 23687
gen 23688
mp 261 23491 23689
intro 23690
gen 4952
mp 242 23691 23692
intro 23693
spec 198 1 2311
mp 192 23695 4926
intro 23696
gen 23697
mp 237 23694 23698
intro 23699
imp 117 89
= 221 220
* 112 193
= 220 23703
imp 23704 5940
imp 1381 23705
= 23703 221
imp 23707 2217
imp 17893 23708
all 23709
spec 226 5 2311
spec 23710 17 23711
spec 23706 1 23712
imp 22431 534
spec 206 17 2311
spec 23714 5 23715
mp 23701 23716 2311
mp 326 23713 23717
* 112 6
= 1 23719
refl 220
law 23721
subst 23720 220 221 2311 23722
mp 23702 23718 23723
subst 2178 5 17 23724 4914
mp 37 2311 23725
intro 23726
= 23703 220
imp 23728 5938
imp 132 23729
* 127 193
= 23731 221
imp 23732 4396
imp 16205 23733
all 23734
spec 226 17 2311
spec 23735 5 23736
spec 23730 1 23737
mp 117 23738 2311
mp 222 23739 2311
mp 37 2311 23740
intro 23741
mp 23701 23727 23742
intro 23743
dne 23744
intro 23745
gen 23746
gen 23747
gen 23748
mp 230 23700 23749
intro 23750
= 21942 0
= 127 128
= 1 3061
refl 5083
law 23755
subst 23754 5083 112 5087 23756
subst 23753 0 1 4924 23757
subst 7157 113 17 2311 23758
intro 23759
= 23639 0
= 10862 0
imp 23762 191
spec 218 64 2311
spec 23763 1 23764
+ 7166 5
= 23766 1
= 1 22440
mulS 1 5
law 23769
refl 21942
law 23771
subst 23768 21942 23639 23770 23772
subst 23767 21942 0 2311 23773
mp 23761 23765 23774
mp 191 23760 23775
intro 23776
+ 23719 21942
+ 23719 0
= 23778 23779
+ 1 22440
= 23781 20777
= 22440 0
imp 23782 23783
+ 1 4990
= 23785 13
= 4990 5
imp 23786 23787
all 23788
spec 46 21942 2311
spec 23789 0 23790
spec 23784 23719 23791
* 127 168
+ 23793 22440
= 23794 1
* 113 6
* 5017 168
= 23797 1
* 17 6
* 112 168
= 23800 1
+ 23793 0
= 1 23802
add0 23719
law 23804
refl 23779
law 23806
subst 23803 23779 23719 23805 23807
= 1 23793
refl 23719
law 23810
subst 23809 23719 23799 2311 23811
subst 23801 23719 23779 23808 23812
= 23797 1581
refl 23796
law 23815
subst 23814 113 17 2311 23816
subst 23798 23799 23779 23813 23817
+ 5044 112
+ 64 23819
+ 1 23820
= 1 23797
* 5115 3813
* 5118 13387
= 23824 1
+ 1 64
+ 23826 23819
+ 21000 1
+ 5 10862
= 23828 23829
spec 22 64 5197
spec 23830 23819 23831
* 1 3813
* 112 3813
+ 23833 23834
* 5 13387
* 127 13387
+ 23836 23837
= 23838 1
+ 23826 23834
+ 21000 23837
= 23841 23828
= 23837 1
+ 112 5044
spec 5078 5044 5079
+ 5055 148
* 127 51
+ 23847 146
= 23848 1
+ 112 148
+ 127 146
= 23851 128
refl 23850
law 23853
subst 23852 148 5044 19593 23854
= 23848 21286
spec 53 112 2311
refl 23846
law 23858
subst 23856 5055 112 23857 23859
subst 23849 23850 23844 23855 23860
* 127 231
+ 23847 3426
= 23862 23863
spec 21077 51 21078
spec 23864 5 23865
subst 23843 23846 23844 23861 23866
subst 23843 23844 23819 23845 23867
refl 23840
law 23869
subst 23842 23834 23819 23868 23870
+ 1 23837
= 23838 23872
= 23836 1
+ 52 64
+ 5738 7166
+ 1 7166
= 23876 23877
refl 23875
law 23879
subst 23878 52 1 7002 23880
spec 18447 5 18448
subst 23874 23875 23826 23881 23882
refl 23835
law 23884
subst 23873 23833 23826 23883 23885
subst 23839 23840 23827 23871 23886
spec 5155 3813 5157
subst 23825 23835 23827 23887 23888
subst 23825 23827 23821 23832 23889
* 5115 6
* 5118 168
= 23892 5153
refl 23891
law 23894
subst 23893 6 3813 20761 23895
subst 23814 113 5115 5221 23816
subst 23798 23891 23823 23896 23897
subst 23798 23823 23821 23890 23898
subst 23822 23796 23821 23899 23816
+ 23819 23826
+ 5712 127
+ 23902 21000
= 23903 1
+ 64 112
+ 1 23905
+ 5044 23906
+ 7166 127
+ 5 23908
+ 5712 23909
= 23910 1
+ 5044 23905
+ 1 23912
+ 5712 23908
+ 5 23914
= 23915 8
+ 5712 10862
+ 7166 5715
= 23917 23918
spec 21182 64 21183
spec 23919 112 23920
refl 23913
law 23922
subst 23916 23912 23820 23921 23923
spec 21182 1 21183
spec 20198 23905 23925
subst 23911 23913 23821 23924 23926
+ 112 23826
+ 5044 23928
+ 127 21000
+ 5712 23930
= 23931 5715
= 23930 1
+ 112 64
+ 1 23934
+ 127 7166
+ 5 23936
= 23937 8
spec 5078 64 5079
refl 23935
law 23940
subst 23938 23934 23905 23939 23941
spec 5129 64 18756
subst 23933 23935 23906 23942 23943
refl 23929
law 23945
subst 23932 23928 23906 23944 23946
+ 23902 1
+ 5712 128
= 23948 23949
+ 10103 5
+ 23951 1
= 23952 21178
all 23953
spec 23 5044 2311
spec 23954 112 23955
spec 23950 23826 23956
subst 23904 23929 23907 23947 23957
subst 23904 23907 23821 23927 23958
+ 23819 21942
+ 23902 22440
= 23961 23948
= 22440 1
= 22440 59
subst 23964 6 3813 20761 23772
subst 23963 23833 23826 23883 23965
refl 23960
law 23967
subst 23962 21942 23826 23966 23968
= 23794 23781
= 23793 1
= 23793 3426
subst 23972 6 3813 20761 23811
subst 23971 23834 23819 23868 23973
refl 23778
law 23975
subst 23970 23719 23819 23974 23976
subst 23795 23960 23901 23969 23977
subst 23795 23901 23821 23959 23978
subst 23795 23821 23796 23900 23979
subst 23795 23796 23779 23818 23980
mp 23780 23792 23981
mp 23752 23777 23982
mp 5938 2311 23983
intro 23984
gen 23985
mp 116 2311 23986
intro 23987
dne 23988
intro 23989
intro 23990
gen 23991
gen 23992
gen 23993
mp 227 23751 23994
intro 23995
+ 5 193
= 23997 0
= 193 0
imp 23998 23999
imp 217 24000
all 24001
= 20777 0
imp 24003 1961
ind 217
mp 24004 24005 6675
= 9 0
nz 8
law 24008
s 18
= 24010 1
+ 17 6
= 1 24012
addS 5 1
law 24014
refl 23997
law 24016
subst 24013 23997 9 24015 24017
subst 24011 23997 0 2311 24018
mp 24007 24009 24019
intro 24020
dne 24021
intro 24022
intro 24023
gen 24024
mp 24002 24006 24025
gen 24026
mp 219 23996 24027
intro 24028
spec 15393 1 15394
mp 108 24030 2311
mp 187 24031 2311
mp 186 6693 24032
mp 204 24033 2311
mp 6680 6681 24034
intro 24035
dne 24036
intro 24037
intro 24038
gen 24039
gen 24040
mp 215 24029 24041
intro 24042
mp 192 23695 2311
spec 351 1 2311
= 5956 1
= 1 133
refl 135
law 24048
subst 24047 135 17 2311 24049
subst 2159 17 135 24050 4963
= 5956 128
+ 112 193
+ 127 6
= 1 24054
= 24054 1
+ 112 231
+ 127 3813
= 24058 1
+ 51 113
+ 51 5017
= 24061 231
refl 24060
law 24063
subst 24062 113 5115 5221 24064
+ 127 231
+ 51 128
= 24066 24067
spec 18748 51 18749
spec 24068 1 24069
subst 24059 24060 5116 24065 24070
= 24054 128
refl 24053
law 24073
subst 24072 193 231 20791 24074
subst 24056 24057 5116 24071 24075
subst 24055 24053 5116 24076 24074
+ 5049 1
+ 3053 5
= 24079 1
+ 3053 1
= 24081 24067
spec 3817 112 3818
spec 24082 1 24083
subst 24080 24060 5116 24065 24084
= 5956 13
refl 815
law 24087
subst 24086 243 5049 5097 24088
subst 24046 24078 5116 24085 24089
subst 24046 5116 24053 24077 24090
subst 24052 193 5 21496 24091
subst 24046 135 17 24051 24092
mp 1339 24045 24093
intro 24094
mp 353 2311 24095
intro 24096
gen 24097
mp 196 24044 24098
intro 24099
dne 24100
mp 1342 2311 24101
intro 24102
= 112 113
= 1 5083
refl 6742
law 24106
subst 24105 6742 17 13399 24107
subst 24104 0 1 4924 24108
subst 4373 25 5 2311 24109
mp 37 2311 24110
intro 24111
dne 24112
mp 1342 2311 24113
intro 24114
mp 192 24103 24115
intro 24116
dne 24117
mp 1342 2311 24118
intro 24119
gen 24120
mp 107 2311 24121
intro 24122
dne 24123
intro 24124
intro 24125
gen 24126
gen 24127
mp 211 24043 24128
intro 24129
= 8 168
imp 24131 89
all 24132
imp 24133 89
imp 344 24134
all 24135
imp 206 24136
all 24137
imp 97 89
imp 24139 22373
all 24140
ind 206
mp 97 2311 4859
intro 24143
dne 24144
intro 24145
gen 24146
mp 24141 24142 24147
= 25 243
imp 24149 89
all 24150
imp 24151 89
spec 175 1 2311
spec 174 17 24153
spec 23714 1 2311
imp 785 4626
spec 175 17 2311
spec 24156 1 24157
mp 121 24158 2311
subst 4598 193 5 21496 24159
mp 1342 2311 24160
intro 24161
mp 480 24155 24162
mp 472 24154 24163
subst 22427 193 5 21496 24164
mp 24152 2311 24165
intro 24166
gen 24167
mp 196 24044 24168
intro 24169
dne 24170
mp 24134 2311 24171
intro 24172
spec 97 6 2311
subst 22357 0 1 4924 24174
mp 24134 2311 24175
intro 24176
mp 192 24173 24177
intro 24178
dne 24179
intro 24180
gen 24181
intro 24182
gen 24183
mp 24138 24148 24184
mp 207 24130 24185
intro 24186
imp 23999 89
= 6 193
imp 24189 89
all 24190
imp 24191 89
imp 24188 24192
imp 198 24193
all 24194
imp 1961 89
= 0 193
imp 24197 89
all 24198
imp 24199 89
imp 24196 24200
ind 198
mp 1961 2311 4289
intro 24203
dne 24204
intro 24205
mp 24201 24202 24206
= 193 193
spec 24190 1 2311
refl 193
law 24210
mp 24208 24209 24211
intro 24212
intro 24213
intro 24214
gen 24215
mp 24195 24207 24216
mp 199 24187 24217
intro 24218
spec 110 1 2311
spec 109 5 24220
subst 2178 5 1 2311 4914
mp 4921 24221 24222
mp 204 6694 24223
mp 6680 6681 24224
intro 24225
intro 24226
gen 24227
gen 24228
mp 190 24219 24229
intro 24230
nz 1
law 24232
= 23997 6740
+ 1 6
= 24235 20777
= 6 0
imp 24236 24237
+ 1 168
= 24239 13
= 168 5
imp 24240 24241
all 24242
spec 46 193 2311
spec 24243 0 24244
spec 24238 5 24245
= 24012 1
= 1 6742
refl 6740
law 24249
subst 24248 6740 5 6995 24250
subst 20730 5 6740 24251 2311
+ 17 3813
= 24253 1
+ 17 231
= 24255 20739
spec 18593 51 18594
spec 24256 1 24257
subst 24254 3815 20727 20737 24258
= 24012 25
subst 24260 193 231 20791 24017
subst 24247 5184 20727 24259 24261
subst 24247 20727 7 20766 24262
subst 24247 7 6740 24252 24263
mp 24234 24246 24264
mp 23999 24233 24265
mp 89 2311 24266
intro 24267
gen 24268
mp 179 2311 24269
intro 24270
dne 24271
intro 24272
gen 24273
mp 182 24231 24274
intro 24275
spec 4656 1 2311
+ 243 5
= 24278 193
= 1 135
refl 25
law 24281
subst 24280 25 5 2311 24282
subst 2178 5 25 24283 4914
= 24278 1
+ 51 42
s 25
s 135
= 1 24288
= 24288 1
+ 42 51
+ 5 112
+ 24292 51
= 24293 1
+ 1 13387
spec 5185 17 5187
+ 1 13392
+ 5 5077
= 24298 8
refl 24297
law 24300
subst 24299 13392 13387 13393 24301
+ 24292 1
= 24303 18591
spec 22 17 5197
spec 24304 51 24305
subst 24294 24297 24295 24302 24306
subst 24294 24295 24286 24296 24307
s 42
= 1 24293
+ 42 0
s 24311
+ 24292 0
s 24313
= 24314 193
add0 42
law 24316
refl 24312
law 24318
subst 24315 24311 42 24317 24319
addS 42 0
law 24321
subst 24294 24312 24309 24320 24322
refl 24291
law 24324
subst 24310 24291 24309 24323 24325
= 24288 193
spec 5781 1 5782
refl 24287
law 24329
subst 24327 25 42 24328 24330
subst 24290 24309 24291 24326 24331
subst 24290 24291 24286 24308 24332
subst 24289 24287 24286 24333 24330
+ 5049 5
= 24335 1
+ 51 135
= 24337 231
refl 20739
law 24339
subst 24338 25 42 24328 24340
= 24078 24060
spec 3817 17 3818
spec 24342 1 24343
subst 24336 20739 24286 24341 24344
= 24278 13
refl 169
law 24347
subst 24346 168 13387 13409 24348
subst 24285 20738 24286 24345 24349
subst 24285 24286 24287 24334 24350
subst 24279 25 5 24284 24351
mp 170 24277 24352
intro 24353
mp 4658 2311 24354
intro 24355
gen 24356
mp 107 2311 24357
intro 24358
dne 24359
intro 24360
gen 24361
gen 24362
mp 176 24276 24363
intro 24364
spec 130 1 2311
+ 113 5
= 24367 18
= 9636 113
= 5017 112
imp 24369 24370
= 15932 8
= 15931 5
imp 24372 24373
all 24374
spec 40 113 2311
spec 24375 17 24376
spec 24371 5 24377
+ 5017 17
= 24379 1
+ 1 24292
+ 133 5
= 1 24382
= 24382 1
+ 17 127
+ 24385 5
= 24386 1
+ 5 5115
spec 32 112 18609
+ 17 5017
= 24390 25
refl 18591
law 24392
subst 24391 113 5115 5221 24393
+ 24385 1
+ 17 128
= 24395 24396
spec 5720 112 5721
spec 24397 1 24398
subst 24387 18591 24388 24394 24399
subst 24387 24388 24381 24389 24400
= 24382 13
spec 5078 5 5079
refl 159
law 24404
subst 24402 135 24292 24403 24405
subst 24384 24303 24381 24401 24406
subst 24383 159 24381 24407 24405
+ 5115 5
+ 5118 17
= 24410 1
+ 1 135
+ 5 133
= 24413 8
refl 24412
law 24415
subst 24414 135 24292 24403 24416
spec 5196 5 5198
subst 24411 24412 24381 24417 24418
= 24379 42
refl 24367
law 24421
subst 24420 113 5115 5221 24422
subst 24380 24409 24381 24419 24423
subst 24380 24381 159 24408 24424
subst 24380 159 18 2311 24425
mp 24368 24378 24426
mp 114 24366 24427
intro 24428
mp 132 2311 24429
intro 24430
gen 24431
mp 162 2311 24432
intro 24433
dne 24434
intro 24435
gen 24436
gen 24437
gen 24438
mp 167 24365 24439
intro 24440
= 23112 146
imp 24442 89
all 24443
imp 24444 89
= 23124 10602
imp 24446 89
all 24447
imp 24448 89
+ 5044 3426
+ 10602 24450
= 24451 146
spec 24447 24450 2311
+ 5712 64
+ 10604 24454
= 24455 4796
= 1 18203
refl 634
law 24458
subst 24457 634 127 2311 24459
subst 4187 127 634 24460 4767
* 18203 5
+ 5712 24462
+ 10604 24463
* 18203 1
= 24464 24465
subst 5018 113 17 2311 5032
subst 2159 17 113 24467 4963
= 24464 1
+ 5044 10103
+ 4821 24470
+ 64 24471
* 634 113
* 18203 5017
= 1 24474
= 24474 1
* 3727 5115
+ 17 667
* 24478 5118
= 24479 1
+ 64 5044
+ 4821 10103
+ 24481 24482
+ 7166 5712
+ 8168 10120
+ 24484 24485
= 24486 1
+ 5044 24482
+ 64 24488
+ 5712 24485
+ 7166 24490
= 24491 10862
+ 5712 18277
+ 8168 5715
= 24493 24494
spec 21182 4821 21183
spec 24495 10103 24496
refl 24489
law 24498
subst 24492 24488 24471 24497 24499
+ 24484 1
= 24501 23918
spec 11758 5044 11759
spec 24502 24482 24503
subst 24487 24489 24472 24500 24504
* 5 5115
* 535 5115
+ 24506 24507
* 17 5118
* 667 5118
+ 24509 24510
= 24511 1
+ 24481 24507
+ 24484 24510
= 24514 24501
= 24510 1
+ 4189 10602
+ 4415 10604
= 24518 1
+ 4821 10602
+ 8168 10604
= 24521 18277
refl 24520
law 24523
subst 24522 10602 10103 10607 24524
+ 1 10604
= 24518 24526
refl 24517
law 24528
subst 24527 4189 4821 10652 24529
subst 24519 24520 24482 24525 24530
* 667 8
+ 4415 7149
= 24532 24533
spec 10726 1 10727
spec 24534 112 24535
subst 24516 24517 24482 24531 24536
refl 24513
law 24538
subst 24515 24507 24482 24537 24539
+ 1 24510
= 24511 24541
= 24509 1
+ 59 5044
+ 69 5712
= 24545 5741
refl 24544
law 24547
subst 24546 59 64 10875 24548
spec 72 112 11282
subst 24543 24544 24481 24549 24550
refl 24508
law 24552
subst 24542 24506 24481 24551 24553
subst 24512 24513 24483 24540 24554
* 24478 1
+ 70 7149
= 24556 24557
spec 5768 535 5769
spec 24558 5115 24559
subst 24480 24508 24483 24555 24560
subst 24480 24483 24472 24505 24561
* 3727 113
* 24478 5017
= 24564 24556
refl 24563
law 24566
subst 24565 113 5115 5221 24567
* 1 5017
= 24474 24569
spec 9315 5 9316
refl 24473
law 24572
subst 24570 634 3727 24571 24573
subst 24476 24563 24477 24568 24574
subst 24476 24477 24472 24562 24575
subst 24475 24473 24472 24576 24573
+ 4821 5044
+ 64 24578
+ 10103 24579
+ 8168 5712
+ 7166 24581
+ 10120 24582
= 24583 1
+ 10103 24578
+ 64 24585
+ 10120 24581
+ 7166 24587
= 24588 10862
= 24587 1
+ 10103 5044
+ 4821 24591
+ 10120 5712
+ 8168 24593
= 24594 18277
+ 10120 1
+ 1 10120
= 24596 24597
spec 15 10103 2311
spec 24598 5044 24599
refl 24592
law 24601
subst 24595 24591 24470 24600 24602
+ 10120 18277
+ 8168 24596
= 24604 24605
+ 10141 8
+ 10141 1
+ 5 24608
= 24607 24609
all 24610
spec 34 10103 2311
spec 24611 4821 24612
spec 24606 5044 24613
subst 24590 24592 24471 24603 24614
refl 24586
law 24616
subst 24589 24585 24471 24615 24617
+ 10120 10862
+ 7166 24596
= 24619 24620
spec 24611 64 24612
spec 24621 24578 24622
subst 24584 24586 24472 24618 24623
* 634 1
+ 5044 24625
+ 10103 24626
+ 10120 24463
= 24628 24596
= 24463 1
+ 64 4821
+ 5044 24631
+ 7166 8168
+ 5712 24633
= 24634 1
+ 5044 4821
+ 64 24636
+ 5712 8168
+ 7166 24638
= 24639 10862
spec 21022 4821 21023
refl 24637
law 24642
subst 24640 24636 24578 24641 24643
spec 23919 4821 23920
subst 24635 24637 24579 24644 24645
= 24463 5715
= 24462 1
* 3727 1
* 24478 5
= 24650 1
+ 59 4189
+ 69 4415
= 24653 1
+ 64 4189
+ 7166 4415
= 24656 10862
refl 24655
law 24658
subst 24657 4189 4821 10652 24659
= 24653 11296
refl 24652
law 24662
subst 24661 59 64 10875 24663
subst 24654 24655 24631 24660 24664
spec 24558 1 24559
subst 24651 24652 24631 24665 24666
= 24462 64
refl 24625
law 24669
subst 24668 634 3727 24571 24670
subst 24648 24649 24631 24667 24671
refl 24626
law 24673
subst 24647 24625 24631 24672 24674
subst 24630 24632 24579 24646 24675
refl 24627
law 24677
subst 24629 24626 24579 24676 24678
+ 1 24463
= 24464 24680
+ 10602 24626
refl 24682
law 24683
subst 24681 10602 10103 10607 24684
subst 24469 24627 24580 24679 24685
subst 24469 24580 24472 24624 24686
subst 24469 24472 24473 24577 24687
subst 24466 113 17 24468 24688
subst 24456 634 127 24461 24689
mp 24452 24453 24690
intro 24691
mp 24449 2311 24692
intro 24693
gen 24694
mp 116 2311 24695
intro 24696
dne 24697
mp 24445 2311 24698
intro 24699
gen 24700
mp 131 2311 24701
intro 24702
dne 24703
intro 24704
intro 24705
gen 24706
gen 24707
gen 24708
gen 24709
mp 158 24441 24710
intro 24711
+ 1252 1
= 24713 133
imp 24714 89
all 24715
imp 24716 89
+ 12019 1
= 24718 1252
imp 24719 89
all 24720
imp 24721 89
+ 1252 8
= 24723 133
spec 24720 8 2311
+ 12019 18
= 24726 5115
+ 18203 1
= 24726 24728
= 24726 1
+ 112 535
+ 5 24731
+ 1 24732
+ 634 113
+ 18203 5017
= 1 24735
= 24735 1
+ 3727 5115
+ 24478 5118
= 24739 1
+ 1 24731
+ 5 24741
spec 32 24731 18609
+ 535 5115
+ 5 24744
+ 667 5118
+ 17 24746
= 24747 25
= 24746 1
+ 1 1252
+ 5 12019
= 24751 8
spec 9315 112 9316
refl 24750
law 24754
subst 24752 1252 24731 24753 24755
spec 9184 1 9185
spec 3832 112 24757
subst 24749 24750 24741 24756 24758
refl 24745
law 24760
subst 24748 24744 24741 24759 24761
+ 24478 1
+ 17 1105
= 24763 24764
spec 5720 535 5721
spec 24765 5115 24766
subst 24740 24745 24742 24762 24767
subst 24740 24742 24733 24743 24768
+ 3727 113
+ 24478 5017
= 24771 24763
refl 24770
law 24773
subst 24772 113 5115 5221 24774
+ 1 5017
= 24735 24776
refl 24734
law 24778
subst 24777 634 3727 24571 24779
subst 24737 24770 24738 24775 24780
subst 24737 24738 24733 24769 24781
subst 24736 24734 24733 24782 24779
+ 24731 13
+ 127 667
+ 24785 5705
= 24786 1
+ 1 3727
+ 112 24788
+ 5 24478
+ 127 24790
= 24791 1
+ 112 3727
+ 1 24793
+ 127 24478
+ 5 24795
= 24796 8
+ 127 25
= 24798 24396
spec 18748 5 18749
spec 24799 535 24800
refl 24794
law 24802
subst 24797 24793 24732 24801 24803
spec 5129 3727 18756
subst 24792 24794 24733 24804 24805
+ 535 13
+ 112 24807
+ 667 5705
+ 127 24809
= 24810 128
= 24809 1
+ 1 634
+ 5 18203
= 24814 8
refl 24813
law 24816
subst 24815 634 3727 24571 24817
spec 3832 5 24757
subst 24812 24813 24788 24818 24819
refl 24808
law 24821
subst 24811 24807 24788 24820 24822
+ 24785 1
+ 127 1105
= 24824 24825
+ 634 1
= 24827 18745
all 24828
spec 23 112 2311
spec 24829 535 24830
spec 24826 13 24831
subst 24787 24808 24789 24823 24832
subst 24787 24789 24733 24806 24833
+ 24731 8
+ 24785 18
= 24836 24824
refl 24835
law 24838
subst 24837 8 13 18551 24839
+ 1 18
= 24726 24841
refl 24723
law 24843
subst 24842 1252 24731 24753 24844
subst 24730 24835 24784 24840 24845
subst 24730 24784 24733 24834 24846
subst 24730 24733 24734 24783 24847
subst 24729 113 17 24468 24848
subst 24727 634 127 24461 24849
mp 24724 24725 24850
intro 24851
mp 24722 2311 24852
intro 24853
gen 24854
mp 116 2311 24855
intro 24856
dne 24857
mp 24717 2311 24858
intro 24859
gen 24860
mp 131 2311 24861
intro 24862
dne 24863
intro 24864
intro 24865
gen 24866
gen 24867
gen 24868
gen 24869
mp 145 24712 24870
intro 24871
= 5127 17
spec 4644 8 2311
+ 535 18
= 24875 1
= 24875 13
= 1 15931
subst 24878 5017 112 2311 16044
subst 4118 112 5017 24879 6512
+ 1 5118
+ 15931 5
= 1 24882
= 24882 1
+ 16212 5
= 24885 1
+ 5 3760
spec 32 127 18609
+ 17 634
= 24889 25
refl 5128
law 24891
subst 24890 128 3760 3762 24892
+ 16212 1
+ 17 2140
= 24894 24895
spec 5720 127 5721
spec 24896 1 24897
subst 24886 5128 24887 24893 24898
subst 24886 24887 24881 24888 24899
= 24882 13
spec 3057 5 3058
refl 9636
law 24903
subst 24901 5017 5118 24902 24904
subst 24884 5195 24881 24900 24905
subst 24883 9636 24881 24906 24904
+ 127 13
+ 535 5705
= 24909 1
+ 5 15931
= 24911 8
refl 24776
law 24913
subst 24912 5017 5118 24902 24914
spec 3833 1 3834
spec 18747 5 24916
subst 24910 24776 24881 24915 24917
= 24875 2140
refl 5127
law 24920
subst 24919 8 13 18551 24921
subst 24876 24908 24881 24918 24922
subst 24876 24881 9636 24907 24923
subst 24877 5017 112 24880 24924
subst 24876 113 17 24468 24925
mp 24873 24874 24926
intro 24927
mp 4646 2311 24928
intro 24929
gen 24930
mp 116 2311 24931
intro 24932
dne 24933
mp 17893 2311 24934
intro 24935
gen 24936
mp 116 2311 24937
intro 24938
dne 24939
intro 24940
intro 24941
gen 24942
gen 24943
gen 24944
mp 126 24872 24945
intro 24946
spec 106 0 2311
= 6742 1
subst 24949 5 1 2311 6995
mp 23278 24948 24950
intro 24951
intro 24952
gen 24953
gen 24954
mp 111 24947 24955
intro 24956
= 20772 193
spec 100 51 2311
= 1 6
subst 24960 193 231 20791 24211
subst 20776 231 193 24961 20774
mp 24958 24959 24962
intro 24963
gen 24964
mp 103 24957 24965
intro 24966
spec 95 1 2311
mp 3 24968 4313
intro 24969
gen 24970
mp 98 24967 24971
intro 24972
= 20777 1
spec 90 0 2311
mp 24974 24975 20781
intro 24976
gen 24977
mp 93 24973 24978
intro 24979
* 69 193
* 17 221
= 24981 24982
imp 84 24983
all 24984
* 5 13418
= 1988 24986
ind 84
* 69 0
= 24989 1
* 17 0
= 24991 70
= 1 23354
mul0 1
law 24994
refl 13418
law 24996
subst 24993 13418 0 24995 24997
refl 23354
law 24999
subst 24992 0 13418 24998 25000
= 1 24991
mul0 5
law 25003
subst 25002 23354 0 25004 25000
subst 4280 23354 24986 25001 25005
mul0 59
law 25007
subst 24990 0 24986 25006 25008
mp 24987 24988 25009
* 291 6
= 25011 1
+ 82 69
* 291 5
+ 25014 291
= 25015 1
+ 83 69
+ 21419 291
= 25018 1
+ 59 5
* 17 25020
+ 69 17
* 112 25022
= 25023 446
= 1 23799
mulS 5 1
law 25026
refl 221
law 25028
subst 25025 221 25020 25027 25029
refl 25021
law 25031
subst 25024 25020 221 25030 25032
= 1 25023
* 112 266
+ 21419 446
= 25035 25036
spec 5070 59 5071
spec 25037 5 25038
subst 25034 25021 25017 25039 25032
subst 25019 25021 24982 25033 25040
= 25015 20540
refl 25013
law 25043
subst 25042 82 83 2311 25044
subst 25016 25017 24982 25041 25045
mulS 69 1
law 25047
subst 25012 25013 24982 25046 25048
intro 25049
gen 25050
mp 24985 25010 25051
gen 25052
gen 25053
mp 87 24980 25054
intro 25055
* 5010 5
= 25057 1
* 1 18
* 5 5010
= 25060 1
+ 4318 64
+ 5044 7166
= 25063 1
+ 70 64
+ 148 7166
= 25066 4995
spec 66 1 2311
spec 65 5 25068
refl 25065
law 25070
subst 25067 64 59 25069 25071
= 25063 23877
spec 65 17 25068
refl 25062
law 25075
subst 25073 4318 70 25074 25076
subst 25064 25065 77 25072 25077
* 5 113
+ 5044 59
= 25079 25080
spec 73 17 18433
spec 25081 5 25082
subst 25061 25062 77 25078 25083
* 5010 1
* 1 5010
= 25085 25086
spec 66 18 2311
spec 25087 1 25088
subst 25058 25059 77 25084 25089
gen 25090
gen 25091
gen 25092
mp 81 25056 25093
intro 25094
* 17 23997
+ 69 220
= 25096 25097
imp 72 25098
all 25099
* 5 20777
+ 59 23354
= 25101 25102
ind 72
* 17 6740
= 25105 1
= 69 1
+ 59 0
+ 69 0
= 25109 266
refl 25108
law 25111
subst 25110 0 23354 25005 25112
= 1 25109
add0 59
law 25115
subst 25114 25108 59 25116 25112
subst 25107 25108 25102 25113 25117
= 25105 70
refl 25101
law 25120
subst 25119 20777 1 20781 25121
subst 25106 59 25102 25118 25122
mp 25103 25104 25123
* 112 24012
= 25125 1
* 17 9
* 112 24010
= 25128 1
+ 68 17
* 112 18
+ 25131 112
= 25132 1
+ 71 17
+ 291 148
+ 25135 112
= 25136 1
+ 70 17
+ 69 25138
+ 148 112
+ 291 25140
= 25141 292
mulS 17 1
law 25143
subst 23720 220 25138 25144 23722
refl 25139
law 25146
subst 25142 25138 220 25145 25147
+ 25135 1
+ 291 4995
= 25149 25150
+ 4377 1
+ 2201 8
= 25152 25153
all 25154
spec 23 69 2311
spec 25155 70 25156
spec 25151 17 25157
subst 25137 25139 25097 25148 25158
= 25132 5115
refl 25130
law 25161
subst 25160 68 71 2311 25162
subst 25133 25134 25097 25159 25163
mulS 17 8
law 25165
subst 25129 25130 25097 25164 25166
= 25125 446
refl 25096
law 25169
subst 25168 23997 9 24015 25170
subst 25126 25127 25097 25167 25171
intro 25172
gen 25173
mp 25100 25124 25174
gen 25175
gen 25176
mp 75 25095 25177
intro 25178
= 221 22269
imp 65 25180
all 25181
= 13418 48
ind 65
= 23354 1
subst 25185 0 48 5910 24995
mp 25183 25184 25186
= 23799 1
= 25022 1
+ 64 5
= 1 15409
spec 62 1 2311
spec 61 5 25192
refl 22269
law 25194
subst 25191 22269 25190 25193 25195
= 25022 42
refl 25020
law 25198
subst 25197 59 64 2311 25199
subst 25189 25190 22269 25196 25200
subst 25188 25020 22269 25201 25027
intro 25202
gen 25203
mp 25182 25187 25204
gen 25205
mp 67 25179 25206
intro 25207
* 6 193
+ 221 193
= 25209 25210
imp 61 25211
all 25212
+ 13418 0
= 23524 25214
ind 61
= 23528 1
+ 23354 0
= 1 25218
add0 13418
law 25220
refl 25214
law 25222
subst 25219 25214 13418 25221 25223
subst 4280 13418 25214 25224 24998
subst 25217 0 25214 25225 23532
mp 25215 25216 25226
* 168 6
= 25228 1
+ 403 168
= 25230 1
+ 60 6
+ 69 5
+ 25233 168
= 25234 1
+ 60 5
s 25236
+ 25233 17
s 25238
= 25239 1
+ 25020 1
s 25241
+ 25022 5
s 25243
= 25244 1
+ 25020 193
+ 25022 6
= 25247 24235
refl 25246
law 25249
subst 25248 25020 221 25030 25250
= 1 25247
addS 25020 1
law 25253
subst 25252 25246 25242 25254 25250
subst 25245 25246 25210 25251 25255
= 25239 193
+ 25233 1
+ 266 5
= 25258 25259
+ 604 1
+ 292 5
= 25261 25262
all 25263
spec 29 59 2311
spec 25264 1 25265
spec 25260 5 25266
refl 25237
law 25268
subst 25257 25236 25241 25267 25269
subst 25240 25242 25210 25256 25270
addS 60 5
law 25272
subst 25235 25237 25210 25271 25273
= 25230 24239
subst 25275 58 60 2311 23649
subst 25231 25232 25210 25274 25276
mulS 6 1
law 25278
subst 25229 23647 25210 25277 25279
intro 25280
gen 25281
mp 25213 25227 25282
gen 25283
mp 63 25208 25284
intro 25285
* 51 193
= 25287 193
imp 56 25288
all 25289
* 51 0
= 25291 0
ind 56
mul0 51
law 25294
mp 25292 25293 25295
* 51 6
= 25297 1
+ 55 51
+ 369 51
= 25300 1
+ 55 0
s 25302
+ 369 0
s 25304
= 25305 1
s 55
= 370 193
refl 25307
law 25309
subst 25308 55 1 2311 25310
= 25305 193
add0 55
law 25313
refl 25303
law 25315
subst 25312 25302 55 25314 25316
subst 25306 25307 193 25311 25317
addS 55 0
law 25319
subst 25301 25303 193 25318 25320
mulS 51 1
law 25322
subst 25298 25299 193 25321 25323
intro 25324
gen 25325
mp 25290 25296 25326
mp 57 25286 25327
intro 25328
= 5738 1
+ 13418 1
+ 23354 5
= 25332 1
= 25332 13
refl 25331
law 25335
subst 25334 13418 0 24995 25336
subst 25333 2 1 4313 25337
mulS 1 0
law 25339
subst 25330 25331 1 25338 25340
gen 25341
mp 54 25329 25342
intro 25343
* 0 193
= 25345 0
imp 49 25346
all 25347
* 0 0
= 25349 0
ind 49
mul0 0
law 25352
mp 25350 25351 25353
* 0 6
= 25355 1
+ 48 0
+ 4316 0
= 25358 1
add0 48
law 25360
subst 25359 48 0 2311 25361
mulS 0 1
law 25363
subst 25356 25357 0 25362 25364
intro 25365
gen 25366
mp 25348 25354 25367
mp 50 25344 25368
intro 25369
= 113 25
imp 25371 5938
= 128 8
imp 25373 4396
all 25374
spec 40 17 2311
spec 25375 5 25376
spec 25372 1 25377
= 135 1
= 24292 1
spec 14 5 20773
subst 25380 13 8 25381 2311
subst 25379 42 8 25382 24328
mp 36 25378 25383
intro 25384
gen 25385
gen 25386
gen 25387
mp 47 25370 25388
intro 25389
+ 17 193
= 25391 23997
imp 25392 37
imp 38 25393
all 25394
= 6740 20777
imp 25396 104
ind 38
subst 24949 20777 1 20781 2311
subst 2218 6740 1 25399 24251
intro 25400
mp 25397 25398 25401
= 24287 9
inj 25 8
law 25404
+ 112 6
= 25406 1
subst 25407 23997 9 24015 2311
= 1 25406
addS 17 1
law 25410
refl 25391
law 25412
subst 25409 25391 24287 25411 25413
subst 24290 25391 9 25408 25414
mp 25403 25405 25415
mp 36 2311 25416
intro 25417
intro 25418
gen 25419
mp 25395 25402 25420
gen 25421
gen 25422
mp 41 25390 25423
intro 25424
+ 112 18
= 25426 1
+ 5010 5
= 25428 1
+ 5705 1
+ 5707 1
= 25431 19003
spec 5720 17 5721
spec 25432 1 25433
= 25428 13
refl 19
law 25436
subst 25435 18 5705 5783 25437
subst 25429 25430 31 25434 25438
= 1 25428
+ 5010 1
= 25441 19002
spec 9638 5 9639
spec 25442 1 25443
subst 25440 19 20 25444 25437
subst 25427 19 31 25439 25445
gen 25446
gen 25447
gen 25448
mp 35 25425 25449
intro 25450
+ 17 13
+ 135 17
= 1 25453
spec 9638 1 9639
spec 5719 5 25455
refl 26
law 25457
subst 25454 26 25452 25456 25458
= 25426 113
refl 20
law 25461
subst 25460 8 13 18551 25462
subst 25427 25452 26 25459 25463
subst 25429 20 26 25464 25444
gen 25465
gen 25466
gen 25467
mp 30 25451 25468
intro 25469
+ 18 193
+ 17 23997
= 25471 25472
imp 21 25473
all 25474
+ 8 0
+ 5 20777
= 25476 25477
ind 21
+ 18 0
= 25480 1
= 18 25
= 1 6740
refl 20777
law 25484
subst 25483 20777 1 20781 25485
subst 25482 1 20777 25486 6522
add0 8
law 25488
subst 25481 8 25477 25487 25489
mp 25478 25479 25490
+ 5010 6
= 25492 1
s 19
s 25428
= 25495 1
s 20
s 25426
= 25498 1
+ 17 9
+ 112 24010
= 25501 113
refl 25500
law 25503
subst 25502 9 23997 24018 25504
= 1 25501
addS 17 8
law 25507
subst 25506 25500 25497 25508 25504
subst 25499 25500 25472 25505 25509
= 25495 193
refl 25494
law 25512
subst 25511 19 20 2311 25513
subst 25496 25497 25472 25510 25514
addS 18 1
law 25516
subst 25493 25494 25472 25515 25517
intro 25518
gen 25519
mp 25475 25491 25520
gen 25521
gen 25522
mp 24 25470 25523
intro 25524
= 23997 20722
imp 14 25526
all 25527
= 20777 2
ind 14
+ 0 5
= 1 25531
refl 2
law 25533
subst 25532 2 1 4313 25534
subst 23278 1 2 25535 20781
mp 25529 25530 25536
s 13
= 1 20725
spec 11 1 2311
spec 10 5 25540
subst 25539 20722 25538 25541 20793
= 24010 193
refl 9
law 25544
subst 25543 8 13 2311 25545
subst 24011 25538 20722 25542 25546
subst 24247 9 20722 25547 24015
intro 25548
gen 25549
mp 25528 25537 25550
gen 25551
mp 16 25525 25552
intro 25553
+ 6 193
s 23997
= 25555 25556
imp 10 25557
all 25558
+ 193 0
= 25560 20778
ind 10
+ 6 0
= 25563 1
subst 24189 1 20777 25486 24211
add0 193
law 25566
subst 25564 193 20778 25565 25567
mp 25561 25562 25568
+ 168 6
= 25570 1
s 7
s 20728
= 25573 1
s 9
s 24010
= 25576 193
refl 25575
law 25578
subst 25577 9 23997 24018 25579
= 25573 193
refl 25572
law 25582
subst 25581 7 9 2311 25583
subst 25574 25575 25556 25580 25584
addS 6 1
law 25586
subst 25571 25572 25556 25585 25587
intro 25588
gen 25589
mp 25559 25569 25590
gen 25591
mp 12 25554 25592
intro 25593
+ 0 193
= 25595 193
imp 3 25596
all 25597
+ 0 0
= 25599 0
ind 3
mp 25600 25601 6614
+ 0 6
= 25603 1
s 2
s 25531
= 25606 193
refl 25605
law 25608
subst 25607 2 1 2311 25609
addS 0 1
law 25611
subst 25604 25605 193 25610 25612
intro 25613
gen 25614
mp 25598 25602 25615
mp 4 25594 25616"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 1
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 5
theorem result14 : part14.passed := by decide +kernel
noncomputable def part15 := take Peanis.Theory.pa part14.rest 6
theorem result15 : part15.passed := by decide +kernel
noncomputable def part16 := take Peanis.Theory.pa part15.rest 1
theorem result16 : part16.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part16.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 2 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 1 result13
    (link Peanis.Theory.pa target part13.rest 5 result14
    (link Peanis.Theory.pa target part14.rest 6 result15
    (link Peanis.Theory.pa target part15.rest 1 result16 bodyOk)))))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((((∀ n4 : Nat, ((((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n2) → False)) → False))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = n1) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n1) + n4) = (n0 + (Nat.succ 0))) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((n0 + (Nat.succ 0)) + n4) = n1) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((((Nat.succ (Nat.succ 0)) = 0) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ 0) + n3) = (Nat.succ (Nat.succ 0)))) → (∃ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ n3) + n4) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n2) + n3) = n1))))) → (∃ n3 : Nat, (((Nat.succ n0) + n3) = n2)))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = n1) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ n1) + n4) = (n0 + (Nat.succ 0)))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((n0 + (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((n0 + (Nat.succ 0)) + n4) = n1) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (∃ n4 : Nat, ((n2 + n4) = n3))))))))) :=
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
