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
v n0
+ 2 3
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
v n4
s 17
+ 18 3
v n3
= 19 20
imp 21 7
all 22
imp 23 7
= 5 0
imp 24 25
+ 20 3
= 27 17
imp 28 7
all 29
imp 30 7
v n6
+ 32 20
v n7
= 33 34
* 1 5
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 12 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 12
+ 51 3
v n12
= 52 53
imp 54 7
all 55
imp 56 7
s 5
+ 58 3
* 51 20
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 5
= 17 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
* 51 5
s 75
+ 76 3
s 51
* 78 20
s 79
= 77 80
imp 81 7
all 82
imp 83 7
* 3 80
+ 85 75
= 17 86
imp 87 7
all 88
imp 89 7
imp 90 7
imp 84 91
imp 92 7
imp 74 93
imp 57 94
all 95
all 96
v n5
s 98
+ 99 3
v n10
s 101
* 102 5
s 103
= 100 104
imp 105 7
all 106
imp 107 7
* 3 104
+ 109 98
= 12 110
imp 111 7
all 112
imp 113 7
imp 114 7
imp 108 115
imp 116 7
imp 117 7
imp 97 118
imp 119 7
imp 120 7
imp 50 121
imp 122 7
imp 123 7
all 124
imp 125 7
imp 126 7
all 127
imp 128 7
v n11
= 52 130
imp 131 7
all 132
imp 133 7
imp 134 94
all 135
all 136
v n9
s 138
* 139 5
s 140
= 19 141
imp 142 7
all 143
imp 144 7
* 3 141
+ 146 17
= 12 147
imp 148 7
all 149
imp 150 7
imp 151 7
imp 145 152
imp 153 7
imp 154 7
imp 137 155
imp 156 7
imp 157 7
imp 50 158
imp 159 7
imp 160 7
all 161
imp 162 7
imp 163 7
all 164
imp 165 7
v n8
= 52 167
imp 168 7
all 169
imp 170 7
imp 171 94
all 172
all 173
s 20
+ 175 3
s 32
* 177 5
s 178
= 176 179
imp 180 7
all 181
imp 182 7
* 3 179
+ 184 20
= 12 185
imp 186 7
all 187
imp 188 7
imp 189 7
imp 183 190
imp 191 7
imp 192 7
imp 174 193
imp 194 7
imp 195 7
imp 50 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 201 7
all 202
imp 203 7
* 5 3
* 205 98
= 206 12
imp 207 7
imp 204 208
imp 209 7
imp 210 7
imp 166 211
imp 212 7
imp 213 7
imp 129 214
imp 215 7
imp 216 7
imp 35 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
imp 31 231
imp 232 7
imp 26 233
imp 234 7
= 52 138
imp 236 7
all 237
imp 238 7
imp 239 94
all 240
all 241
s 34
* 243 5
s 244
= 19 245
imp 246 7
all 247
imp 248 7
* 3 245
+ 250 17
= 12 251
imp 252 7
all 253
imp 254 7
imp 255 7
imp 249 256
imp 257 7
imp 258 7
imp 242 259
imp 260 7
imp 261 7
imp 50 262
imp 263 7
imp 264 7
all 265
imp 266 7
imp 267 7
all 268
imp 269 7
+ 177 3
= 271 98
imp 272 7
all 273
imp 274 7
= 3 0
imp 275 276
+ 98 3
= 278 32
imp 279 7
all 280
imp 281 7
+ 167 20
= 283 138
v n14
= 52 285
imp 286 7
all 287
imp 288 7
imp 289 94
all 290
all 291
s 53
* 293 5
s 294
= 100 295
imp 296 7
all 297
imp 298 7
* 3 295
+ 300 98
= 12 301
imp 302 7
all 303
imp 304 7
imp 305 7
imp 299 306
imp 307 7
imp 308 7
imp 292 309
imp 310 7
imp 311 7
imp 50 312
imp 313 7
imp 314 7
all 315
imp 316 7
imp 317 7
all 318
imp 319 7
v n13
= 52 321
imp 322 7
all 323
imp 324 7
imp 325 94
all 326
all 327
s 130
* 329 5
s 330
= 19 331
imp 332 7
all 333
imp 334 7
* 3 331
+ 336 17
= 12 337
imp 338 7
all 339
imp 340 7
imp 341 7
imp 335 342
imp 343 7
imp 344 7
imp 328 345
imp 346 7
imp 347 7
imp 50 348
imp 349 7
imp 350 7
all 351
imp 352 7
imp 353 7
all 354
imp 355 7
* 205 17
= 357 12
imp 358 7
imp 204 359
imp 360 7
imp 361 7
imp 356 362
imp 363 7
imp 364 7
imp 320 365
imp 366 7
imp 367 7
imp 284 368
imp 369 7
imp 370 7
all 371
imp 372 7
imp 373 7
all 374
imp 375 7
imp 376 7
all 377
imp 378 7
imp 379 7
all 380
imp 381 7
imp 282 382
imp 383 7
imp 277 384
imp 385 7
= 12 205
imp 387 7
imp 386 388
imp 389 7
imp 390 7
imp 270 391
imp 392 7
imp 393 7
all 394
imp 395 7
imp 396 7
all 397
imp 398 7
= 52 5
imp 400 7
all 401
imp 402 7
imp 399 403
imp 235 404
all 405
all 406
imp 16 407
imp 10 408
all 409
all 410"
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
= 633 112
imp 890 89
all 891
imp 892 89
s 146
+ 894 1
= 895 148
imp 896 89
all 897
imp 898 89
imp 108 899
imp 311 900
imp 893 901
all 902
all 903
all 904
all 905
= 70 5
imp 907 89
all 908
imp 909 89
imp 192 108
imp 910 911
all 912
all 913
= 736 857
imp 915 89
all 916
imp 917 89
+ 862 112
= 17 919
imp 920 89
all 921
imp 922 89
imp 923 89
imp 918 924
imp 925 89
imp 926 89
imp 851 927
imp 928 89
imp 929 89
imp 247 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
= 169 590
imp 939 89
all 940
imp 941 89
imp 942 286
all 943
all 944
* 634 5
s 946
= 736 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 112
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
imp 960 89
imp 945 961
imp 962 89
imp 963 89
imp 247 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 969 89
all 970
imp 971 89
* 168 1
= 5 973
imp 974 89
imp 972 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 938 980
all 981
all 982
imp 843 910
imp 311 984
all 985
all 986
= 736 234
imp 988 89
all 989
imp 990 89
+ 239 112
= 17 992
imp 993 89
all 994
imp 995 89
imp 996 89
imp 991 997
imp 998 89
imp 999 89
imp 289 1000
imp 1001 89
imp 1002 89
imp 247 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
= 1 51
imp 1011 1012
all 1013
imp 843 315
all 1015
all 1016
imp 843 108
all 1018
all 1019
= 633 947
imp 1021 89
all 1022
imp 1023 89
+ 952 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 1032 89
imp 945 1033
imp 1034 89
imp 1035 89
imp 247 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 972 104
imp 1044 1045
all 1046
all 1047
all 1048
s 590
+ 1050 1
= 1051 583
imp 1052 89
all 1053
imp 1054 89
= 127 0
imp 1055 1056
+ 583 1
= 1058 590
imp 1059 89
all 1060
imp 1061 89
+ 794 112
v n10
= 1063 1064
v n15
= 169 1066
imp 1067 89
all 1068
imp 1069 89
imp 1070 286
all 1071
all 1072
+ 634 1
v n13
s 1075
* 1076 5
s 1077
= 1074 1078
imp 1079 89
all 1080
imp 1081 89
* 1 1078
+ 1083 435
= 17 1084
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1082 1089
imp 1090 89
imp 1091 89
imp 1073 1092
imp 1093 89
imp 1094 89
imp 247 1095
imp 1096 89
imp 1097 89
all 1098
imp 1099 89
imp 1100 89
all 1101
imp 1102 89
v n14
= 169 1104
imp 1105 89
all 1106
imp 1107 89
imp 1108 286
all 1109
all 1110
v n12
s 1112
* 1113 5
s 1114
= 633 1115
imp 1116 89
all 1117
imp 1118 89
* 1 1115
+ 1120 127
= 17 1121
imp 1122 89
all 1123
imp 1124 89
imp 1125 89
imp 1119 1126
imp 1127 89
imp 1128 89
imp 1111 1129
imp 1130 89
imp 1131 89
imp 247 1132
imp 1133 89
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
all 1138
imp 1139 89
= 169 761
imp 1141 89
all 1142
imp 1143 89
imp 1144 286
all 1145
all 1146
* 844 5
s 1148
= 736 1149
imp 1150 89
all 1151
imp 1152 89
* 1 1149
+ 1154 112
= 17 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 89
imp 1153 1160
imp 1161 89
imp 1162 89
imp 1147 1163
imp 1164 89
imp 1165 89
imp 247 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
* 59 761
= 1175 17
imp 1176 89
imp 1174 1177
imp 1178 89
imp 1179 89
imp 1140 1180
imp 1181 89
imp 1182 89
imp 1103 1183
imp 1184 89
imp 1185 89
imp 1065 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 1194 89
all 1195
imp 1196 89
imp 1197 89
all 1198
imp 1199 89
imp 1062 1200
imp 1201 89
imp 1057 1202
imp 1203 89
+ 435 112
= 1205 583
v n11
= 169 1207
imp 1208 89
all 1209
imp 1210 89
imp 1211 286
all 1212
all 1213
s 794
* 1215 5
s 1216
= 1074 1217
imp 1218 89
all 1219
imp 1220 89
* 1 1217
+ 1222 435
= 17 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
imp 1221 1228
imp 1229 89
imp 1230 89
imp 1214 1231
imp 1232 89
imp 1233 89
imp 247 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
= 169 1064
imp 1243 89
all 1244
imp 1245 89
imp 1246 286
all 1247
all 1248
s 761
* 1250 5
s 1251
= 633 1252
imp 1253 89
all 1254
imp 1255 89
* 1 1252
+ 1257 127
= 17 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
imp 1256 1263
imp 1264 89
imp 1265 89
imp 1249 1266
imp 1267 89
imp 1268 89
imp 247 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 89
all 1275
imp 1276 89
* 59 127
= 1278 17
imp 1174 1279
imp 1277 1280
imp 1242 1281
imp 1206 1282
imp 1204 1283
all 1284
all 1285
all 1286
all 1287
all 1288
all 1289
all 1290
= 736 17
imp 1292 89
all 1293
imp 1294 89
imp 1295 191
imp 1279 89
imp 1174 1297
imp 1298 89
imp 1299 89
imp 1277 1300
imp 1301 89
imp 1302 89
imp 1242 1303
imp 1304 89
imp 1305 89
imp 1206 1306
imp 1307 89
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
all 1312
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 446 1320
imp 1321 89
imp 1296 1322
imp 1323 89
imp 1324 315
imp 446 1325
all 1326
all 1327
all 1328
imp 186 89
imp 1330 204
all 1331
all 1332
imp 1324 191
imp 1295 1334
all 1335
all 1336
all 1337
= 5 0
imp 893 1339
= 113 127
imp 1341 89
all 1342
imp 1343 89
+ 583 112
= 1345 590
= 169 1112
imp 1347 89
all 1348
imp 1349 89
imp 1350 286
all 1351
all 1352
s 1064
* 1354 5
s 1355
= 1074 1356
imp 1357 89
all 1358
imp 1359 89
* 1 1356
+ 1361 435
= 17 1362
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
imp 1360 1367
imp 1368 89
imp 1369 89
imp 1353 1370
imp 1371 89
imp 1372 89
imp 247 1373
imp 1374 89
imp 1375 89
all 1376
imp 1377 89
imp 1378 89
all 1379
imp 1380 89
= 633 1217
imp 1382 89
all 1383
imp 1384 89
+ 1222 127
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1385 1391
imp 1392 89
imp 1393 89
imp 1214 1394
imp 1395 89
imp 1396 89
imp 247 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
* 59 435
= 1406 17
imp 1407 89
imp 1174 1408
imp 1409 89
imp 1410 89
imp 1405 1411
imp 1412 89
imp 1413 89
imp 1381 1414
imp 1415 89
imp 1416 89
imp 1346 1417
imp 1418 89
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1344 1431
imp 1432 89
imp 1340 1433
imp 1434 89
imp 893 191
imp 1405 1300
imp 1437 89
imp 1438 89
imp 1381 1439
imp 1440 89
imp 1441 89
imp 1346 1442
imp 1443 89
imp 1444 89
all 1445
imp 1446 89
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
all 1454
imp 1455 89
imp 1344 1456
imp 1457 89
imp 1436 1458
imp 1459 89
imp 1460 104
imp 1435 1461
all 1462
all 1463
all 1464
all 1465
imp 1055 191
imp 1140 1300
imp 1468 89
imp 1469 89
imp 1103 1470
imp 1471 89
imp 1472 89
imp 1065 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1062 1487
imp 1488 89
imp 1467 1489
imp 1490 89
= 127 59
imp 1492 89
imp 1491 1493
imp 1494 89
imp 1495 89
imp 1277 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
= 633 1149
imp 1505 89
all 1506
imp 1507 89
+ 1154 127
= 17 1509
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
imp 1508 1514
imp 1515 89
imp 1516 89
imp 1147 1517
imp 1518 89
imp 1519 89
imp 247 1520
imp 1521 89
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
= 1074 127
imp 1529 89
all 1530
imp 1531 89
imp 1532 191
= 128 435
imp 1534 89
all 1535
imp 1536 89
+ 590 112
= 1538 761
= 169 1075
imp 1540 89
all 1541
imp 1542 89
imp 1543 286
all 1544
all 1545
s 1207
* 1547 5
s 1548
= 1074 1549
imp 1550 89
all 1551
imp 1552 89
* 1 1549
+ 1554 435
= 17 1555
imp 1556 89
all 1557
imp 1558 89
imp 1559 89
imp 1553 1560
imp 1561 89
imp 1562 89
imp 1546 1563
imp 1564 89
imp 1565 89
imp 247 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
= 633 1356
imp 1575 89
all 1576
imp 1577 89
+ 1361 127
= 17 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 1586 89
imp 1353 1587
imp 1588 89
imp 1589 89
imp 247 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 1300
imp 1599 89
imp 1600 89
imp 1574 1601
imp 1602 89
imp 1603 89
imp 1539 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1537 1618
imp 1619 89
imp 1533 1620
imp 1621 89
= 17 59
imp 1622 1623
imp 1528 1624
imp 1504 1625
all 1626
all 1627
all 1628
all 1629
all 1630
imp 1174 89
all 1632
hyp
spec 888 17 1634
* 51 112
s 1636
+ 1637 1
= 1638 17
imp 1639 89
all 1640
imp 1641 89
= 736 1637
imp 1643 89
all 1644
imp 1645 89
* 51 127
s 1647
= 633 1648
imp 1649 89
all 1650
imp 1651 89
+ 1648 1
= 1653 5
imp 1654 89
all 1655
imp 1656 89
= 633 5
imp 1658 89
all 1659
imp 1660 89
imp 1657 1661
imp 1652 1662
= 1074 17
imp 1664 89
all 1665
imp 1666 89
= 1074 5
imp 1668 89
all 1669
imp 1670 89
imp 108 1671
imp 1667 1672
all 1673
* 51 17
s 1675
spec 125 168 1634
spec 1674 1676 1677
spec 1663 5 1678
= 168 1676
= 369 1
imp 1681 1661
spec 110 168 1634
spec 1682 1676 1683
+ 51 17
= 1 1637
= 1637 1
+ 17 51
+ 1 112
= 113 1689
spec 15 17 1634
spec 1690 51 1691
+ 112 51
= 1 1693
= 1693 1
+ 17 0
s 1696
+ 112 0
s 1698
= 1699 193
add0 17
law 1701
refl 1697
law 1703
subst 1700 1696 17 1702 1704
addS 17 0
law 1706
subst 1695 1697 168 1705 1707
refl 1688
law 1709
subst 1694 1688 168 1708 1710
= 1637 193
spec 56 17 1634
refl 1676
law 1714
subst 1712 1675 17 1713 1715
subst 1687 168 1688 1711 1716
subst 1687 1688 1685 1692 1717
subst 1686 1676 1685 1718 1715
subst 1681 1688 1685 1692 1711
subst 1681 1685 1676 1719 1720
mp 1680 1684 1721
mp 1646 1679 1722
* 5 112
+ 1724 1
= 1725 17
imp 1726 89
all 1727
imp 1728 89
= 1638 1724
imp 1730 89
all 1731
imp 1732 89
* 17 127
= 1653 1734
imp 1735 89
all 1736
imp 1737 89
+ 1734 1
= 1739 5
imp 1740 89
all 1741
imp 1742 89
imp 1743 1657
imp 1738 1744
* 51 435
s 1746
+ 1747 1
= 1748 17
imp 1749 89
all 1750
imp 1751 89
= 1748 5
imp 1753 89
all 1754
imp 1755 89
imp 108 1756
imp 1752 1757
all 1758
* 1 17
spec 125 1676 1634
spec 1759 1760 1761
spec 1745 5 1762
= 113 112
imp 1764 89
all 1765
imp 1766 89
= 232 5
imp 1768 89
all 1769
imp 1770 89
= 232 17
imp 1772 89
all 1773
imp 1774 89
= 1653 69
imp 1776 89
all 1777
imp 1778 89
imp 706 1779
imp 430 1780
imp 1775 1781
= 232 112
imp 1783 89
all 1784
imp 1785 89
+ 1676 1
= 1787 148
imp 1788 89
all 1789
imp 1790 89
imp 108 1791
imp 311 1792
imp 1786 1793
all 1794
all 1795
spec 905 51 1634
spec 1796 1 1797
spec 1795 17 1798
spec 1782 17 1799
= 232 127
imp 1801 89
all 1802
imp 1803 89
= 232 435
imp 1805 89
all 1806
imp 1807 89
+ 435 1
= 1809 5
imp 1810 89
all 1811
imp 1812 89
imp 1813 1771
imp 1808 1814
imp 108 1771
imp 1775 1816
all 1817
spec 125 231 1634
spec 1818 112 1819
spec 1815 1 1820
mp 1804 1821 1634
= 169 794
imp 1823 89
all 1824
imp 1825 89
imp 1826 286
all 1827
all 1828
* 1050 5
s 1830
= 736 1831
imp 1832 89
all 1833
imp 1834 89
* 1 1831
+ 1836 112
= 17 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1835 1842
imp 1843 89
imp 1844 89
imp 1829 1845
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
imp 1856 1813
spec 1019 112 1634
spec 1857 1 1858
mp 1174 1859 1634
mp 706 1822 1860
mp 1771 1800 1861
= 17 0
imp 1532 1863
* 59 583
= 1865 17
imp 1866 89
imp 1174 1867
imp 1868 89
imp 1869 89
imp 1598 1870
imp 1871 89
imp 1872 89
imp 1574 1873
imp 1874 89
imp 1875 89
imp 1539 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1537 1890
imp 1891 89
imp 1864 1892
imp 1893 89
= 1809 583
imp 1895 89
all 1896
imp 1897 89
+ 844 1
= 1899 435
imp 1900 89
all 1901
imp 1902 89
imp 1903 191
+ 761 112
= 1905 794
= 1074 1115
imp 1907 89
all 1908
imp 1909 89
+ 1120 435
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1910 1916
imp 1917 89
imp 1918 89
imp 1111 1919
imp 1920 89
imp 1921 89
imp 247 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
= 633 1549
imp 1931 89
all 1932
imp 1933 89
+ 1554 127
= 17 1935
imp 1936 89
all 1937
imp 1938 89
imp 1939 89
imp 1934 1940
imp 1941 89
imp 1942 89
imp 1546 1943
imp 1944 89
imp 1945 89
imp 247 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 1300
imp 1955 89
imp 1956 89
imp 1930 1957
imp 1958 89
imp 1959 89
imp 1906 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1898 1974
imp 1975 89
imp 1904 1976
imp 1977 89
imp 1978 315
imp 1898 1979
= 25 590
imp 1981 89
all 1982
imp 1983 89
= 1051 17
imp 1985 89
all 1986
imp 1987 89
imp 1988 191
= 1205 1064
imp 1103 1303
imp 1991 89
imp 1992 89
imp 1990 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
all 2005
imp 2006 89
imp 1984 2007
imp 2008 89
imp 1989 2009
imp 2010 89
imp 2011 315
imp 1984 2012
all 2013
spec 1328 127 1634
spec 2014 112 2015
spec 1980 17 2016
mp 1537 2017 1634
mp 1894 2018 1634
mp 564 1862 2019
spec 92 17 1634
mp 1767 2020 2021
mp 1733 1763 2022
= 1760 5
= 1724 1
imp 2025 1743
spec 110 1760 1634
spec 2026 5 2027
= 1 17
= 112 59
imp 2030 89
imp 1491 2031
imp 2032 89
imp 2033 89
imp 1277 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
+ 1250 1
= 2043 590
imp 2044 89
all 2045
imp 2046 89
imp 2047 191
+ 590 1
= 2049 761
imp 2050 89
all 2051
imp 2052 89
+ 1064 112
= 2054 1207
v n16
= 169 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 286
all 2061
all 2062
s 1104
* 2064 5
s 2065
= 1074 2066
imp 2067 89
all 2068
imp 2069 89
* 1 2066
+ 2071 435
= 17 2072
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
imp 2070 2077
imp 2078 89
imp 2079 89
imp 2063 2080
imp 2081 89
imp 2082 89
imp 247 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
= 633 1078
imp 2092 89
all 2093
imp 2094 89
+ 1083 127
= 17 2096
imp 2097 89
all 2098
imp 2099 89
imp 2100 89
imp 2095 2101
imp 2102 89
imp 2103 89
imp 1073 2104
imp 2105 89
imp 2106 89
imp 247 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 1300
imp 2116 89
imp 2117 89
imp 2091 2118
imp 2119 89
imp 2120 89
imp 2055 2121
imp 2122 89
imp 2123 89
all 2124
imp 2125 89
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2053 2135
imp 2136 89
imp 2048 2137
imp 2138 89
imp 2139 1493
imp 2140 89
imp 2141 89
imp 1405 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 633 1831
imp 2151 89
all 2152
imp 2153 89
+ 1836 127
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 1829 2163
imp 2164 89
imp 2165 89
imp 247 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 1978 1623
imp 2174 2175
imp 2150 2176
+ 1215 1
= 2178 761
imp 2179 89
all 2180
imp 2181 89
imp 2182 191
+ 761 1
= 2184 794
imp 2185 89
all 2186
imp 2187 89
+ 1207 112
= 2189 1112
v n17
= 169 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 286
all 2196
all 2197
s 1066
* 2199 5
s 2200
= 1074 2201
imp 2202 89
all 2203
imp 2204 89
* 1 2201
+ 2206 435
= 17 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2205 2212
imp 2213 89
imp 2214 89
imp 2198 2215
imp 2216 89
imp 2217 89
imp 247 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
= 633 2066
imp 2227 89
all 2228
imp 2229 89
+ 2071 127
= 17 2231
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 2230 2236
imp 2237 89
imp 2238 89
imp 2063 2239
imp 2240 89
imp 2241 89
imp 247 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 1300
imp 2251 89
imp 2252 89
imp 2226 2253
imp 2254 89
imp 2255 89
imp 2190 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2188 2270
imp 2271 89
imp 2183 2272
imp 2273 89
= 435 59
imp 2275 89
imp 2274 2276
imp 2277 89
imp 2278 89
imp 1598 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 1491 2030
imp 1277 2288
imp 2287 2289
all 2290
+ 1354 1
= 2292 794
imp 2293 89
all 2294
imp 2295 89
imp 2296 191
+ 794 1
= 2298 1064
imp 2299 89
all 2300
imp 2301 89
+ 1112 112
= 2303 1075
v n18
= 169 2305
imp 2306 89
all 2307
imp 2308 89
imp 2309 286
all 2310
all 2311
s 2056
* 2313 5
s 2314
= 1074 2315
imp 2316 89
all 2317
imp 2318 89
* 1 2315
+ 2320 435
= 17 2321
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
imp 2319 2326
imp 2327 89
imp 2328 89
imp 2312 2329
imp 2330 89
imp 2331 89
imp 247 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
= 633 2201
imp 2341 89
all 2342
imp 2343 89
+ 2206 127
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2344 2350
imp 2351 89
imp 2352 89
imp 2198 2353
imp 2354 89
imp 2355 89
imp 247 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 1300
imp 2365 89
imp 2366 89
imp 2340 2367
imp 2368 89
imp 2369 89
imp 2304 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2302 2384
imp 2385 89
imp 2297 2386
imp 2387 89
imp 2388 1493
imp 2389 89
imp 2390 89
imp 1954 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2139 1623
imp 1405 2400
imp 2399 2401
all 2402
all 2403
+ 1547 1
= 2405 583
imp 2406 89
all 2407
imp 2408 89
imp 2409 191
= 1058 1207
imp 2411 89
all 2412
imp 2413 89
= 1063 1104
v n19
= 169 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 286
all 2421
all 2422
s 2191
* 2424 5
s 2425
= 1074 2426
imp 2427 89
all 2428
imp 2429 89
* 1 2426
+ 2431 435
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2430 2437
imp 2438 89
imp 2439 89
imp 2423 2440
imp 2441 89
imp 2442 89
imp 247 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2451 1470
imp 2452 89
imp 2453 89
imp 2415 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2414 2468
imp 2469 89
imp 2410 2470
imp 2471 89
imp 2472 1493
imp 2473 89
imp 2474 89
imp 1277 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
= 2178 127
imp 2484 89
all 2485
imp 2486 89
imp 2487 191
= 128 794
imp 2489 89
all 2490
imp 2491 89
= 1538 1112
imp 2226 1601
imp 2494 89
imp 2495 89
imp 2493 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2492 2510
imp 2511 89
imp 2488 2512
imp 2513 89
imp 2514 1623
imp 1528 2515
imp 2483 2516
all 2517
all 2518
all 2519
spec 1630 127 1634
spec 2520 112 2521
spec 2404 5 2522
spec 2291 1 2523
spec 2177 17 2524
mp 2042 2525 1634
mp 1174 2526 1634
mp 1894 2527 1634
refl 5
law 2529
subst 2029 5 1760 2528 2530
mp 2024 2028 2531
mp 1729 2023 2532
mp 1642 1723 2533
mp 1295 1634 2534
intro 2535
gen 2536
mp 1633 1635 2537
intro 2538
dne 2539
intro 2540
intro 2541
gen 2542
gen 2543
intro 2544
intro 2545
gen 2546
gen 2547
intro 2548
= 112 69
= 127 419
= 435 1
* 127 112
= 64 2553
= 1899 1252
imp 2555 89
all 2556
imp 2557 89
+ 1257 583
= 17 2559
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
imp 2558 2564
imp 2565 89
imp 2566 89
imp 1249 2567
imp 2568 89
imp 2569 89
imp 247 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
= 736 1217
imp 2579 89
all 2580
imp 2581 89
+ 1222 112
= 17 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
imp 2582 2588
imp 2589 89
imp 2590 89
imp 1214 2591
imp 2592 89
imp 2593 89
imp 247 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
= 17 1
imp 2602 2603
imp 1242 2604
= 736 1356
imp 2606 89
all 2607
imp 2608 89
+ 1361 112
= 17 2610
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
imp 2609 2615
imp 2616 89
imp 2617 89
imp 1353 2618
imp 2619 89
imp 2620 89
imp 247 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 104
imp 1598 2630
all 2631
spec 1048 435 1634
spec 2632 5 2633
spec 2605 112 2634
mp 1277 2635 1634
mp 2578 2636 1634
subst 2029 5 112 2637 2530
* 127 1
= 2639 2553
= 1 5
imp 1055 1863
imp 1140 1870
imp 2643 89
imp 2644 89
imp 1103 2645
imp 2646 89
imp 2647 89
imp 1065 2648
imp 2649 89
imp 2650 89
all 2651
imp 2652 89
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
all 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 1062 2662
imp 2663 89
imp 2642 2664
imp 2665 89
imp 2047 1339
imp 2115 1411
imp 2668 89
imp 2669 89
imp 2091 2670
imp 2671 89
imp 2672 89
imp 2055 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2053 2687
imp 2688 89
imp 2667 2689
imp 2690 89
imp 2139 104
imp 2691 2692
imp 2182 1339
imp 2250 1411
imp 2695 89
imp 2696 89
imp 2226 2697
imp 2698 89
imp 2699 89
imp 2190 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2188 2714
imp 2715 89
imp 2694 2716
imp 2717 89
imp 2274 104
imp 2718 2719
all 2720
= 2292 112
imp 2722 89
all 2723
imp 2724 89
imp 2725 1339
= 113 1064
imp 2727 89
all 2728
imp 2729 89
= 1345 1075
imp 2340 1414
imp 2732 89
imp 2733 89
imp 2731 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 89
all 2746
imp 2747 89
imp 2730 2748
imp 2749 89
imp 2726 2750
imp 2751 89
imp 2725 191
imp 2340 1439
imp 2754 89
imp 2755 89
imp 2731 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2730 2770
imp 2771 89
imp 2753 2772
imp 2773 89
imp 2774 104
imp 2752 2775
all 2776
all 2777
spec 1465 583 1634
spec 2778 435 2779
spec 2721 1 2780
spec 2693 17 2781
mp 1491 2782 1634
mp 2666 2783 1634
refl 1
law 2785
subst 2641 1 17 2784 2786
refl 419
law 2788
subst 2640 17 1 2787 2789
subst 2554 112 5 2638 2790
subst 2552 59 419 2791 1634
intro 2792
mp 1492 1634 1634
intro 2794
intro 2795
mp 1494 1634 2796
intro 2797
dne 2798
mp 1492 2793 2799
intro 2800
mp 1491 1634 1634
intro 2802
intro 2803
mp 1494 1634 2804
intro 2805
dne 2806
mp 1491 2801 2807
intro 2808
mp 1495 1634 1634
intro 2810
intro 2811
mp 1497 1634 2812
intro 2813
dne 2814
mp 1495 2809 2815
intro 2816
mp 1277 1634 1634
intro 2818
intro 2819
mp 1497 1634 2820
intro 2821
dne 2822
mp 1277 2817 2823
intro 2824
mp 1498 2825 1634
mp 2551 1634 2826
intro 2827
gen 2828
mp 1500 1634 2829
intro 2830
dne 2831
mp 2550 1634 2832
intro 2833
gen 2834
mp 1503 1634 2835
intro 2836
dne 2837
intro 2838
intro 2839
intro 2840
gen 2841
gen 2842
gen 2843
gen 2844
gen 2845
mp 1631 2549 2846
intro 2847
imp 893 89
imp 1671 89
= 8 435
imp 2851 89
all 2852
imp 2853 89
imp 2850 2854
spec 1332 112 1634
spec 2855 17 2856
mp 2849 2857 1634
= 736 1252
imp 2859 89
all 2860
imp 2861 89
+ 1257 112
= 17 2863
imp 2864 89
all 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 1249 2871
imp 2872 89
imp 2873 89
imp 247 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
all 2883
spec 888 127 1634
= 112 17
= 127 112
= 435 127
= 69 193
imp 2889 89
all 2890
= 59 0
imp 2892 89
spec 198 59 1634
= 0 59
= 0 1
imp 2896 89
imp 315 2897
spec 189 0 1634
spec 2898 59 2899
= 302 148
imp 2901 89
all 2902
imp 2903 89
imp 315 2904
imp 564 2905
spec 322 5 1634
spec 2906 1 2907
imp 2629 315
spec 1016 583 1634
spec 2909 5 2910
mp 1405 2911 1634
mp 311 2908 2912
imp 1856 315
spec 1016 112 1634
spec 2914 1 2915
mp 1174 2916 1634
mp 315 2913 2917
mp 319 2900 2918
= 1 69
refl 59
law 2921
subst 2920 59 0 1634 2922
mp 2895 2919 2923
intro 2924
mp 2893 2894 2925
= 583 435
* 583 193
* 435 193
= 2928 2929
* 590 193
= 2931 2928
= 590 583
imp 2932 2933
* 761 193
= 2935 221
= 761 5
imp 2936 2937
all 2938
spec 229 583 1634
spec 2939 435 2940
spec 2934 1 2941
* 590 1
* 583 1
= 2943 2944
* 590 419
= 2946 1
* 69 583
* 435 69
* 419 590
= 2950 1
= 127 1
* 69 435
* 419 583
= 2954 1
* 17 435
* 5 2956
* 583 419
= 1 2958
= 2958 1
* 5 17
* 435 2961
* 17 112
* 583 2963
= 2964 1
* 435 17
* 5 2966
* 583 112
* 17 2968
= 2969 70
* 1 583
= 2944 2971
spec 66 435 1634
spec 2972 17 2973
refl 2967
law 2975
subst 2970 2966 2956 2974 2976
* 5 435
* 2978 17
* 17 583
* 2980 1
* 17 2944
= 2981 2982
* 148 1
* 112 59
= 2984 2985
all 2986
spec 86 5 1634
spec 2987 435 2988
spec 2983 17 2989
* 435 5
* 2991 17
* 583 17
* 2993 112
* 1 112
= 2994 2995
spec 2972 5 2973
refl 2992
law 2998
subst 2996 2991 2978 2997 2999
= 1 2994
* 2993 1
* 583 70
= 3002 3003
* 590 5
* 3005 1
* 590 59
= 3006 3007
all 3008
spec 86 435 1634
spec 3009 5 3010
spec 3004 17 3011
subst 3001 2992 2962 3012 2999
subst 2965 2992 2979 3000 3013
subst 2965 2979 2967 2990 3014
subst 2965 2967 2957 2977 3015
= 2958 2944
= 324 2995
spec 66 17 1634
spec 3018 5 3019
refl 2949
law 3021
subst 3017 69 2961 3020 3022
subst 2960 2962 2957 3016 3023
subst 2959 2949 2957 3024 3022
* 2961 435
* 2963 1
* 17 324
= 3027 3028
spec 2987 17 2988
spec 3029 435 3030
= 2954 2971
refl 2953
law 3033
subst 3032 69 2961 3020 3034
subst 2955 3026 2957 3031 3035
subst 2955 2957 2949 3025 3036
= 1 2954
= 1899 1549
imp 3039 89
all 3040
imp 3041 89
+ 1554 583
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 1546 3051
imp 3052 89
imp 3053 89
imp 247 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
+ 590 127
= 3063 761
= 435 0
imp 2182 3065
* 59 794
= 3067 17
imp 3068 89
imp 1174 3069
imp 3070 89
imp 3071 89
imp 2250 3072
imp 3073 89
imp 3074 89
imp 2226 3075
imp 3076 89
imp 3077 89
imp 2190 3078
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
imp 3089 89
all 3090
imp 3091 89
imp 2188 3092
imp 3093 89
imp 3066 3094
imp 3095 89
= 583 0
imp 2296 3097
* 59 1064
= 3099 17
imp 3100 89
imp 1174 3101
imp 3102 89
imp 3103 89
imp 2364 3104
imp 3105 89
imp 3106 89
imp 2340 3107
imp 3108 89
imp 3109 89
imp 2304 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 2302 3124
imp 3125 89
imp 3098 3126
imp 3127 89
+ 761 435
= 3129 794
= 1051 1115
imp 3131 89
all 3132
imp 3133 89
+ 1120 590
= 17 3135
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
imp 3134 3140
imp 3141 89
imp 3142 89
imp 1111 3143
imp 3144 89
imp 3145 89
imp 247 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
* 324 583
= 3155 127
imp 2882 3156
imp 3062 3157
imp 3154 3158
imp 3130 3159
imp 3128 3160
= 2405 1064
imp 3162 89
all 3163
imp 3164 89
= 590 0
imp 3165 3166
+ 1064 1
= 3168 1207
imp 3169 89
all 3170
imp 3171 89
+ 1075 112
= 3173 1104
= 633 2315
imp 3175 89
all 3176
imp 3177 89
+ 2320 127
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 2312 3187
imp 3188 89
imp 3189 89
imp 247 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
* 59 1207
= 3199 17
imp 3200 89
imp 1174 3201
imp 3202 89
imp 3203 89
imp 3198 3204
imp 3205 89
imp 3206 89
imp 2451 3207
imp 3208 89
imp 3209 89
imp 3174 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3172 3224
imp 3225 89
imp 3167 3226
imp 3227 89
+ 794 583
= 3229 1064
= 2043 1078
imp 3231 89
all 3232
imp 3233 89
+ 1083 761
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 1073 3243
imp 3244 89
imp 3245 89
imp 247 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
* 59 590
= 3255 435
imp 2602 3256
imp 1140 3257
imp 3254 3258
imp 3230 3259
imp 3228 3260
all 3261
+ 1113 1
= 3263 1207
imp 3264 89
all 3265
imp 3266 89
= 761 0
imp 3267 3268
+ 1207 1
= 3270 1112
imp 3271 89
all 3272
imp 3273 89
+ 1104 112
= 3275 1066
v n20
= 169 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 286
all 3282
all 3283
s 2305
* 3285 5
s 3286
= 1074 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 435
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3284 3301
imp 3302 89
imp 3303 89
imp 247 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
= 633 2426
imp 3313 89
all 3314
imp 3315 89
+ 2431 127
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
imp 3324 89
imp 2423 3325
imp 3326 89
imp 3327 89
imp 247 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 59 1112
= 3337 17
imp 3338 89
imp 1174 3339
imp 3340 89
imp 3341 89
imp 3336 3342
imp 3343 89
imp 3344 89
imp 3312 3345
imp 3346 89
imp 3347 89
imp 3276 3348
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
imp 3274 3362
imp 3363 89
imp 3269 3364
imp 3365 89
+ 1064 590
= 3367 1207
imp 2629 1176
imp 2115 3369
imp 2091 3370
imp 3368 3371
imp 3366 3372
all 3373
all 3374
+ 1076 1
= 3376 1112
imp 3377 89
all 3378
imp 3379 89
= 794 0
imp 3380 3381
+ 1112 1
= 3383 1075
imp 3384 89
all 3385
imp 3386 89
+ 1066 112
= 3388 2056
v n21
= 169 3390
imp 3391 89
all 3392
imp 3393 89
imp 3394 286
all 3395
all 3396
s 2416
* 3398 5
s 3399
= 1074 3400
imp 3401 89
all 3402
imp 3403 89
* 1 3400
+ 3405 435
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3404 3411
imp 3412 89
imp 3413 89
imp 3397 3414
imp 3415 89
imp 3416 89
imp 247 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
= 633 3287
imp 3426 89
all 3427
imp 3428 89
+ 3292 127
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3429 3435
imp 3436 89
imp 3437 89
imp 3284 3438
imp 3439 89
imp 3440 89
imp 247 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
* 59 1075
= 3450 17
imp 3451 89
imp 1174 3452
imp 3453 89
imp 3454 89
imp 3449 3455
imp 3456 89
imp 3457 89
imp 3425 3458
imp 3459 89
imp 3460 89
imp 3389 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3387 3475
imp 3476 89
imp 3382 3477
imp 3478 89
imp 1174 3068
imp 2250 3480
imp 2226 3481
imp 2190 3482
imp 3479 3483
all 3484
all 3485
all 3486
+ 2064 1
= 3488 1075
imp 3489 89
all 3490
imp 3491 89
imp 3492 1056
+ 1075 1
= 3494 1104
imp 3495 89
all 3496
imp 3497 89
+ 2056 112
= 3499 2191
v n22
= 169 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 286
all 3506
all 3507
s 3277
* 3509 5
s 3510
= 1074 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 435
= 17 3517
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
imp 3515 3522
imp 3523 89
imp 3524 89
imp 3508 3525
imp 3526 89
imp 3527 89
imp 247 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
= 633 3400
imp 3537 89
all 3538
imp 3539 89
+ 3405 127
= 17 3541
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
imp 3540 3546
imp 3547 89
imp 3548 89
imp 3397 3549
imp 3550 89
imp 3551 89
imp 247 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3560 1180
imp 3561 89
imp 3562 89
imp 3536 3563
imp 3564 89
imp 3565 89
imp 3500 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
all 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3498 3580
imp 3581 89
imp 3493 3582
imp 3583 89
imp 2364 1280
imp 2340 3585
imp 2304 3586
imp 3584 3587
all 3588
all 3589
all 3590
all 3591
+ 2199 1
= 3593 583
imp 3594 89
all 3595
imp 3596 89
imp 3597 1056
= 1058 1066
imp 3599 89
all 3600
imp 3601 89
= 1063 2305
v n23
= 169 3604
imp 3605 89
all 3606
imp 3607 89
imp 3608 286
all 3609
all 3610
s 3390
* 3612 5
s 3613
= 1074 3614
imp 3615 89
all 3616
imp 3617 89
* 1 3614
+ 3619 435
= 17 3620
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
imp 3618 3625
imp 3626 89
imp 3627 89
imp 3611 3628
imp 3629 89
imp 3630 89
imp 247 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
all 3637
imp 3638 89
imp 3639 1183
imp 3640 89
imp 3641 89
imp 3603 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3602 3656
imp 3657 89
imp 3598 3658
imp 3659 89
= 1205 1104
imp 2451 1281
imp 3661 3662
imp 3660 3663
all 3664
all 3665
all 3666
all 3667
all 3668
spec 1290 761 1634
spec 3669 590 3670
spec 3592 435 3671
spec 3487 127 3672
spec 3375 112 3673
spec 3262 17 3674
spec 3161 5 3675
mp 3096 3676 1634
mp 3064 3677 1634
mp 3062 3678 1634
mp 1381 3679 1634
mp 2174 3680 1634
subst 3038 2953 112 3681 3034
subst 2952 2953 2949 3037 3682
imp 2182 3097
imp 2250 3104
imp 3685 89
imp 3686 89
imp 2226 3687
imp 3688 89
imp 3689 89
imp 2190 3690
imp 3691 89
imp 3692 89
all 3693
imp 3694 89
imp 3695 89
all 3696
imp 3697 89
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 2188 3704
imp 3705 89
imp 3684 3706
imp 3707 89
imp 2296 3166
imp 2364 3204
imp 3710 89
imp 3711 89
imp 2340 3712
imp 3713 89
imp 3714 89
imp 2304 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 2302 3729
imp 3730 89
imp 3709 3731
imp 3732 89
* 324 590
= 3734 127
imp 2882 3735
imp 3062 3736
imp 3154 3737
imp 3130 3738
imp 3733 3739
imp 3165 3268
imp 3198 3342
imp 3742 89
imp 3743 89
imp 2451 3744
imp 3745 89
imp 3746 89
imp 3174 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3172 3761
imp 3762 89
imp 3741 3763
imp 3764 89
= 1175 435
imp 2602 3766
imp 1140 3767
imp 3254 3768
imp 3230 3769
imp 3765 3770
all 3771
imp 3267 3381
imp 3336 3455
imp 3774 89
imp 3775 89
imp 3312 3776
imp 3777 89
imp 3778 89
imp 3276 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3274 3793
imp 3794 89
imp 3773 3795
imp 3796 89
imp 2629 3068
imp 2115 3798
imp 2091 3799
imp 3368 3800
imp 3797 3801
all 3802
all 3803
= 1064 0
imp 3380 3805
* 59 1104
= 3807 17
imp 3808 89
imp 1174 3809
imp 3810 89
imp 3811 89
imp 3449 3812
imp 3813 89
imp 3814 89
imp 3425 3815
imp 3816 89
imp 3817 89
imp 3389 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3387 3832
imp 3833 89
imp 3806 3834
imp 3835 89
imp 1174 3100
imp 2250 3837
imp 2226 3838
imp 2190 3839
imp 3836 3840
all 3841
all 3842
all 3843
spec 3592 583 3671
spec 3844 127 3845
spec 3804 112 3846
spec 3772 17 3847
spec 3740 5 3848
mp 3708 3849 1634
mp 3064 3850 1634
mp 3062 3851 1634
mp 1381 3852 1634
mp 2174 3853 1634
subst 2951 112 2949 3683 3854
* 5 2980
= 1 2950
* 2961 583
spec 3029 583 3030
* 1 590
= 2950 3860
refl 2948
law 3862
subst 3861 69 2961 3020 3863
subst 2951 3858 3856 3859 3864
subst 3857 2948 3856 3865 3863
* 583 2961
* 590 2963
= 3868 1
* 5 2993
* 590 112
* 17 3871
= 3872 70
= 2943 3860
spec 66 583 1634
spec 3874 17 3875
refl 3870
law 3877
subst 3873 2993 2980 3876 3878
* 5 583
* 3880 17
* 17 590
* 3882 1
* 17 2943
= 3883 3884
spec 2987 583 2988
spec 3885 17 3886
* 583 5
* 3888 17
* 590 17
* 3890 112
= 3891 2995
spec 3874 5 3875
refl 3889
law 3894
subst 3892 3888 3880 3893 3895
= 1 3891
* 3890 1
* 590 70
= 3898 3899
* 761 5
* 3901 1
* 761 59
= 3902 3903
all 3904
spec 86 583 1634
spec 3905 5 3906
spec 3900 17 3907
subst 3897 3889 3867 3908 3895
subst 3869 3889 3881 3896 3909
subst 3869 3881 3870 3887 3910
subst 3869 3870 3856 3879 3911
= 2946 2943
* 583 69
refl 3914
law 3915
subst 3913 69 2961 3020 3916
subst 2947 3867 3856 3912 3917
subst 2947 3856 2948 3866 3918
subst 2947 2948 2949 3855 3919
subst 2945 69 193 1634 3920
mp 2930 2942 3921
mp 2927 1634 3922
intro 3923
gen 3924
mp 2891 2926 3925
intro 3926
dne 3927
mp 2888 1634 3928
intro 3929
gen 3930
mp 1633 1635 3931
intro 3932
dne 3933
mp 2887 1634 3934
intro 3935
gen 3936
mp 2884 2885 3937
intro 3938
dne 3939
mp 2886 1634 3940
intro 3941
gen 3942
mp 2884 2885 3943
intro 3944
dne 3945
mp 37 1634 3946
intro 3947
gen 3948
mp 1343 2858 3949
intro 3950
dne 3951
mp 104 1634 3952
intro 3953
imp 1622 191
imp 1532 3955
= 1899 17
imp 3957 89
all 3958
imp 3959 89
imp 3960 191
= 25 583
imp 3962 89
all 3963
imp 3964 89
= 1205 794
imp 1930 1303
imp 3967 89
imp 3968 89
imp 3966 3969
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
imp 3980 89
all 3981
imp 3982 89
imp 3965 3983
imp 3984 89
imp 3961 3985
imp 3986 89
imp 3987 191
imp 3960 3988
all 3989
spec 1337 112 1634
spec 3990 17 3991
spec 3956 1 3992
mp 893 3993 1634
mp 1460 3994 1634
subst 2641 1 0 3995 2786
spec 3956 5 3992
mp 893 3997 1634
mp 1435 3998 1634
subst 2603 0 1 3996 3999
mp 104 1634 4000
intro 4001
mp 2849 3954 4002
intro 4003
dne 4004
intro 4005
intro 4006
gen 4007
gen 4008
gen 4009
gen 4010
mp 1466 2848 4011
intro 4012
mp 1296 1634 1634
intro 4014
intro 4015
mp 1323 1634 4016
intro 4017
dne 4018
mp 1295 4019 1634
intro 4020
intro 4021
gen 4022
gen 4023
gen 4024
mp 1338 4013 4025
intro 4026
imp 204 89
spec 630 1 1634
spec 629 5 4029
mp 4028 4030 1634
mp 186 1634 4031
intro 4032
dne 4033
intro 4034
gen 4035
gen 4036
mp 1333 4027 4037
intro 4038
imp 1856 89
all 4040
spec 888 112 1634
= 302 435
imp 4043 89
all 4044
imp 4045 89
= 0 127
imp 4047 89
= 2 435
imp 4049 89
all 4050
imp 4051 89
imp 2897 315
imp 97 4053
spec 210 0 1634
spec 4054 127 4055
spec 97 127 1634
mp 4052 4056 4057
= 0 17
spec 2898 17 2899
spec 2909 17 2910
mp 1242 4061 1634
mp 564 4060 4062
= 1 112
refl 17
law 4065
subst 4064 17 0 1634 4066
mp 4059 4063 4067
intro 4068
= 112 1
= 82 0
= 1 435
refl 127
law 4073
subst 4072 127 0 1634 4074
* 69 0
= 4076 1
* 64 0
mul0 64
law 4079
* 1 0
= 4076 4081
= 70 1760
spec 66 5 1634
spec 4083 1 4084
* 59 0
refl 4086
law 4087
subst 4082 59 64 4085 4088
subst 4077 4078 0 4080 4089
subst 4071 0 127 4075 4090
= 1 2953
imp 2047 3065
imp 2115 3072
imp 4094 89
imp 4095 89
imp 2091 4096
imp 4097 89
imp 4098 89
imp 2055 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 2053 4113
imp 4114 89
imp 4093 4115
imp 4116 89
+ 583 127
= 4118 590
= 1899 1356
imp 4120 89
all 4121
imp 4122 89
+ 1361 583
= 17 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
imp 4123 4129
imp 4130 89
imp 4131 89
imp 1353 4132
imp 4133 89
imp 4134 89
imp 247 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
* 70 435
= 4144 112
imp 1856 4145
imp 1242 4146
imp 4143 4147
imp 4119 4148
imp 4117 4149
+ 590 435
= 4151 761
= 1051 1549
imp 4153 89
all 4154
imp 4155 89
+ 1554 590
= 17 4157
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
imp 4156 4162
imp 4163 89
imp 4164 89
imp 1546 4165
imp 4166 89
imp 4167 89
imp 247 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
= 1865 127
imp 2882 4177
imp 1598 4178
imp 4176 4179
imp 4152 4180
imp 3708 4181
all 4182
+ 761 583
= 4184 794
= 3255 17
imp 2602 4186
imp 1954 4187
imp 1930 4188
imp 4185 4189
imp 3733 4190
all 4191
all 4192
imp 1174 1176
imp 1140 4194
imp 1103 4195
imp 1065 4196
imp 3765 4197
all 4198
all 4199
all 4200
imp 3267 1056
imp 3336 1180
imp 4203 89
imp 4204 89
imp 3312 4205
imp 4206 89
imp 4207 89
imp 3276 4208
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
imp 4219 89
all 4220
imp 4221 89
imp 3274 4222
imp 4223 89
imp 4202 4224
imp 4225 89
imp 2115 1280
imp 2091 4227
imp 2055 4228
imp 4226 4229
all 4230
all 4231
all 4232
all 4233
= 3376 583
imp 4235 89
all 4236
imp 4237 89
imp 4238 1056
= 1058 1075
imp 4240 89
all 4241
imp 4242 89
= 1063 2056
imp 3425 1183
imp 4245 89
imp 4246 89
imp 4244 4247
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
imp 4243 4261
imp 4262 89
imp 4239 4263
imp 4264 89
= 1205 1112
imp 2226 1281
imp 4266 4267
imp 4265 4268
all 4269
all 4270
all 4271
all 4272
all 4273
spec 1290 583 1634
spec 4274 435 4275
spec 4234 127 4276
spec 4201 112 4277
spec 4193 17 4278
spec 4183 5 4279
spec 4150 1 4280
mp 1204 4281 1634
mp 1206 4282 1634
mp 1242 4283 1634
mp 1277 4284 1634
mp 1174 4285 1634
refl 1278
law 4287
subst 4092 1278 17 4286 4288
subst 4070 1278 0 4091 4289
mp 1863 4069 4290
intro 4291
refl 0
law 4293
subst 191 0 127 1634 4294
mp 1056 4292 4295
intro 4296
mp 4048 4058 4297
mp 4046 1634 4298
intro 4299
gen 4300
mp 1633 1635 4301
intro 4302
dne 4303
mp 430 1634 4304
intro 4305
gen 4306
mp 4041 4042 4307
intro 4308
dne 4309
mp 564 1634 4310
intro 4311
gen 4312
mp 4041 4042 4313
intro 4314
dne 4315
mp 311 1634 4316
intro 4317
gen 4318
mp 445 1634 4319
intro 4320
dne 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
mp 1329 4039 4327
intro 4328
mp 1201 1634 1634
intro 4330
intro 4331
mp 1203 1634 4332
intro 4333
dne 4334
spec 1060 112 1634
mp 1206 4336 1634
intro 4337
mp 1062 4335 4338
= 2953 112
= 2954 127
* 2553 590
= 4342 435
* 435 127
* 4344 761
= 4345 583
* 583 435
* 4347 794
= 4348 1
= 1 590
= 2178 1078
imp 4351 89
all 4352
imp 4353 89
+ 1083 794
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 1073 4363
imp 4364 89
imp 4365 89
imp 247 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
= 2292 2066
imp 4375 89
all 4376
imp 4377 89
+ 2071 1064
= 17 4379
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
imp 2063 4387
imp 4388 89
imp 4389 89
imp 247 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
= 736 2066
imp 4399 89
all 4400
imp 4401 89
+ 2071 112
= 17 4403
imp 4404 89
all 4405
imp 4406 89
imp 4407 89
imp 4402 4408
imp 4409 89
imp 4410 89
imp 2063 4411
imp 4412 89
imp 4413 89
imp 247 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
= 590 1
imp 4422 4423
imp 4398 4424
= 736 2201
imp 4426 89
all 4427
imp 4428 89
+ 2206 112
= 17 4430
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
imp 4429 4435
imp 4436 89
imp 4437 89
imp 2198 4438
imp 4439 89
imp 4440 89
imp 247 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 104
imp 2364 4450
all 4451
spec 1048 1064 1634
spec 4452 583 4453
spec 4425 17 4454
mp 4374 4455 1634
mp 1103 4456 1634
refl 583
law 4458
subst 4350 583 17 4457 4459
* 1 435
* 4461 794
= 4462 112
= 1 583
= 2043 1115
imp 4465 89
all 4466
imp 4467 89
+ 1120 761
= 17 4469
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
imp 4468 4474
imp 4475 89
imp 4476 89
imp 1111 4477
imp 4478 89
imp 4479 89
imp 247 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
all 4486
imp 4487 89
= 736 1078
imp 4489 89
all 4490
imp 4491 89
+ 1083 112
= 17 4493
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
imp 4492 4498
imp 4499 89
imp 4500 89
imp 1073 4501
imp 4502 89
imp 4503 89
imp 247 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
= 583 1
imp 4512 4513
imp 4374 4514
imp 4422 104
imp 2250 4516
all 4517
spec 1048 794 1634
spec 4518 435 4519
spec 4515 5 4520
mp 4488 4521 1634
mp 1140 4522 1634
refl 435
law 4524
subst 4464 435 5 4523 4525
* 70 794
= 4527 112
= 1051 1356
imp 4529 89
all 4530
imp 4531 89
+ 1361 590
= 17 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 89
imp 1353 4541
imp 4542 89
imp 4543 89
imp 247 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
= 2043 1549
imp 4553 89
all 4554
imp 4555 89
+ 1554 761
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 1546 4565
imp 4566 89
imp 4567 89
imp 247 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
= 736 1549
imp 4577 89
all 4578
imp 4579 89
+ 1554 112
= 17 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4580 4586
imp 4587 89
imp 4588 89
imp 1546 4589
imp 4590 89
imp 4591 89
imp 247 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4597 89
all 4598
imp 4599 89
imp 4600 2552
imp 4576 4601
= 736 1115
imp 4603 89
all 4604
imp 4605 89
+ 1120 112
= 17 4607
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
imp 4606 4612
imp 4613 89
imp 4614 89
imp 1111 4615
imp 4616 89
imp 4617 89
imp 247 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
all 4624
imp 4625 89
imp 4626 104
imp 1140 4627
all 4628
spec 1048 590 1634
spec 4629 127 4630
spec 4602 1 4631
mp 4552 4632 1634
imp 582 286
all 4634
all 4635
* 369 5
s 4637
= 633 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 127
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4636 4652
imp 4653 89
imp 4654 89
imp 247 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
+ 794 590
= 1063 4664
+ 1 127
+ 1 761
= 4666 4667
= 127 761
imp 4668 4669
+ 1 435
= 4671 13
= 435 5
imp 4672 4673
all 4674
spec 46 112 1634
spec 4675 590 4676
spec 4670 794 4677
+ 1064 127
= 4679 1
+ 1064 761
= 1 4681
refl 4664
law 4683
subst 4682 4664 1064 1634 4684
subst 4680 1064 4664 4685 1634
mp 4665 4678 4686
subst 4663 112 590 4687 1634
mp 2629 4633 4688
subst 4072 127 1 4689 4074
subst 4528 1 127 4690 1634
subst 4463 5 435 4526 4691
subst 4349 17 583 4460 4692
intro 4693
mp 1176 1634 1634
intro 4695
intro 4696
mp 1178 1634 4697
intro 4698
dne 4699
mp 1176 4694 4700
intro 4701
mp 1174 1634 1634
intro 4703
intro 4704
mp 1178 1634 4705
intro 4706
dne 4707
mp 1174 4702 4708
intro 4709
mp 1179 1634 1634
intro 4711
intro 4712
mp 1181 1634 4713
intro 4714
dne 4715
mp 1179 4710 4716
intro 4717
mp 1140 1634 1634
intro 4719
intro 4720
mp 1181 1634 4721
intro 4722
dne 4723
mp 1140 4718 4724
intro 4725
mp 1182 1634 1634
intro 4727
intro 4728
mp 1184 1634 4729
intro 4730
dne 4731
mp 1182 4726 4732
intro 4733
mp 1103 1634 1634
intro 4735
intro 4736
mp 1184 1634 4737
intro 4738
dne 4739
mp 1103 4734 4740
intro 4741
mp 1185 1634 1634
intro 4743
intro 4744
mp 1187 1634 4745
intro 4746
dne 4747
mp 1185 4742 4748
intro 4749
mp 1065 1634 1634
intro 4751
intro 4752
mp 1187 1634 4753
intro 4754
dne 4755
mp 1065 4750 4756
intro 4757
mp 1188 4758 1634
mp 4346 1634 4759
intro 4760
gen 4761
mp 1190 1634 4762
intro 4763
dne 4764
mp 4343 1634 4765
intro 4766
gen 4767
mp 1193 1634 4768
intro 4769
dne 4770
mp 4341 1634 4771
intro 4772
gen 4773
mp 1196 1634 4774
intro 4775
dne 4776
mp 4340 1634 4777
intro 4778
gen 4779
mp 1199 4339 4780
intro 4781
dne 4782
intro 4783
intro 4784
intro 4785
intro 4786
intro 4787
gen 4788
gen 4789
gen 4790
gen 4791
gen 4792
gen 4793
gen 4794
mp 1291 4329 4795
intro 4796
= 169 1050
imp 4798 89
all 4799
imp 4800 89
imp 4801 286
all 4802
all 4803
s 634
* 4805 5
s 4806
= 633 4807
imp 4808 89
all 4809
imp 4810 89
* 1 4807
+ 4812 127
= 17 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
imp 4820 89
imp 4804 4821
imp 4822 89
imp 4823 89
imp 247 4824
imp 4825 89
imp 4826 89
all 4827
imp 4828 89
imp 4829 89
all 4830
imp 4831 89
= 736 4807
imp 4833 89
all 4834
imp 4835 89
+ 4812 112
= 17 4837
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
imp 4836 4842
imp 4843 89
imp 4844 89
imp 4804 4845
imp 4846 89
imp 4847 89
imp 247 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 104
imp 4832 4857
all 4858
all 4859
imp 1048 4860
all 4861
= 633 234
imp 4863 89
all 4864
imp 4865 89
+ 239 127
= 17 4867
imp 4868 89
all 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 89
imp 289 4875
imp 4876 89
imp 4877 89
imp 247 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 1011 104
imp 4886 4887
all 4888
all 4889
ind 1048
spec 1013 1 1634
mp 1011 4892 1634
subst 2641 1 51 4893 2786
spec 1013 5 1634
mp 4886 4895 1634
subst 2603 51 1 4894 4896
intro 4897
intro 4898
gen 4899
gen 4900
mp 4890 4891 4901
= 17 374
imp 4903 89
imp 1174 4904
imp 4905 89
imp 4906 89
all 4907
= 169 1250
imp 4909 89
all 4910
imp 4911 89
imp 4912 286
all 4913
all 4914
s 844
* 4916 5
s 4917
= 736 4918
imp 4919 89
all 4920
imp 4921 89
* 1 4918
+ 4923 112
= 17 4924
imp 4925 89
all 4926
imp 4927 89
imp 4928 89
imp 4922 4929
imp 4930 89
imp 4931 89
imp 4915 4932
imp 4933 89
imp 4934 89
imp 247 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
all 4941
imp 4942 89
= 5 642
imp 4944 89
imp 1856 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4943 4950
spec 982 17 1634
spec 4951 5 4952
mp 4832 4953 1634
= 17 642
imp 4955 89
imp 1856 4956
imp 4957 89
imp 4958 89
all 4959
= 633 4918
imp 4961 89
all 4962
imp 4963 89
+ 4923 127
= 17 4965
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
imp 4964 4970
imp 4971 89
imp 4972 89
imp 4915 4973
imp 4974 89
imp 4975 89
imp 247 4976
imp 4977 89
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
= 169 1215
imp 4985 89
all 4986
imp 4987 89
imp 4988 286
all 4989
all 4990
s 1050
* 4992 5
s 4993
= 736 4994
imp 4995 89
all 4996
imp 4997 89
* 1 4994
+ 4999 112
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4998 5005
imp 5006 89
imp 5007 89
imp 4991 5008
imp 5009 89
imp 5010 89
imp 247 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
* 634 1
= 5 5020
imp 5021 89
imp 2882 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5019 5027
spec 982 112 1634
spec 5028 5 5029
mp 4984 5030 1634
* 634 17
= 5032 1
mp 4955 1634 1634
intro 5034
intro 5035
mp 4957 1634 5036
intro 5037
dne 5038
subst 4064 17 642 5039 4066
= 5032 5020
= 1074 1252
imp 5042 89
all 5043
imp 5044 89
+ 1257 435
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5045 5051
imp 5052 89
imp 5053 89
imp 1249 5054
imp 5055 89
imp 5056 89
imp 247 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 2882 2603
imp 5065 5066
imp 2602 104
imp 1405 5068
all 5069
spec 5070 5 1634
spec 5067 1 5071
= 112 639
imp 5073 89
imp 2174 5074
mp 2174 1634 1634
intro 5076
intro 5077
mp 5075 1634 5078
intro 5079
dne 5080
mp 2174 5072 5081
mp 1856 1634 1634
intro 5083
intro 5084
mp 4957 1634 5085
intro 5086
dne 5087
mp 1856 5082 5088
refl 639
law 5090
subst 5041 5 1 5089 5091
subst 5033 642 17 5040 5092
mp 5073 1634 1634
intro 5094
intro 5095
mp 5075 1634 5096
intro 5097
dne 5098
subst 2952 639 17 5093 5099
mp 2886 1634 5100
intro 5101
gen 5102
mp 4960 5031 5103
intro 5104
dne 5105
mp 37 1634 5106
intro 5107
gen 5108
mp 4908 4954 5109
intro 5110
dne 5111
intro 5112
intro 5113
gen 5114
gen 5115
intro 5116
gen 5117
mp 4862 4902 5118
mp 1049 4797 5119
intro 5120
imp 1339 89
= 324 5
imp 5123 89
all 5124
imp 5125 89
imp 192 121
imp 5126 5127
spec 913 5 1634
spec 5128 1 5129
imp 972 5126
imp 564 5131
spec 986 5 1634
spec 5132 1 5133
= 0 5
imp 5135 89
= 2 17
imp 5137 89
all 5138
imp 5139 89
spec 4054 5 4055
spec 97 5 1634
mp 5140 5141 5142
subst 191 0 5 1634 4294
mp 1339 1634 5144
intro 5145
mp 5136 5143 5146
mp 311 5134 5147
mp 843 5148 1634
mp 910 5130 5149
spec 2898 1 2899
imp 972 315
spec 1016 5 1634
spec 5152 1 5153
mp 843 5154 1634
mp 315 5151 5155
subst 2641 1 0 1634 2786
mp 2896 5156 5157
intro 5158
mp 192 5150 5159
mp 108 1634 5160
intro 5161
subst 2029 5 0 1634 2530
spec 97 1 1634
subst 204 0 5 5163 5164
mp 108 1634 5165
intro 5166
mp 5122 5162 5167
intro 5168
dne 5169
intro 5170
gen 5171
gen 5172
mp 1020 5121 5173
intro 5174
imp 938 315
all 5176
imp 1016 5177
all 5178
imp 1011 315
all 5180
ind 1016
spec 306 0 1634
subst 315 51 1 4894 5183
intro 5184
gen 5185
mp 5181 5182 5186
= 5 374
imp 5188 89
imp 1174 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 4856 5194
spec 982 5 1634
spec 5195 1 5196
mp 938 5197 1634
subst 2029 5 973 1634 2530
= 302 369
imp 5200 89
all 5201
imp 5202 89
= 302 632
imp 5204 89
all 5205
imp 5206 89
= 302 639
imp 5208 89
all 5209
imp 5210 89
imp 315 5211
imp 5207 5212
spec 322 168 1634
spec 5213 1 5214
spec 306 17 1634
mp 5203 5215 5216
imp 1174 315
spec 5218 1 1634
mp 972 5219 1634
mp 315 5217 5220
subst 315 973 5 5199 5221
intro 5222
mp 974 1634 1634
intro 5224
intro 5225
mp 976 1634 5226
intro 5227
dne 5228
mp 974 5223 5229
intro 5230
mp 972 1634 1634
intro 5232
intro 5233
mp 976 1634 5234
intro 5235
dne 5236
mp 972 5231 5237
intro 5238
mp 977 5239 1634
mp 311 1634 5240
intro 5241
gen 5242
mp 979 5198 5243
intro 5244
dne 5245
intro 5246
gen 5247
intro 5248
gen 5249
mp 5179 5187 5250
mp 1017 5175 5251
intro 5252
= 5 51
= 17 51
= 633 1676
imp 5256 89
all 5257
imp 5258 89
* 1 1676
+ 5260 127
= 112 5261
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
imp 5259 5266
imp 5267 89
= 7 1676
imp 5269 89
all 5270
imp 5271 89
+ 5260 5
= 112 5273
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
imp 5272 5278
imp 5279 89
imp 5280 4070
imp 5268 5281
= 169 1637
imp 5283 89
all 5284
imp 5285 89
* 1 1637
+ 5287 17
= 127 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
= 7 1637
imp 5296 89
all 5297
imp 5298 89
+ 5287 5
= 127 5300
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 5299 5305
imp 5306 89
imp 5307 104
imp 5295 5308
all 5309
= 583 533
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
imp 531 5315
imp 5316 89
= 583 688
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 687 5322
imp 5323 89
imp 5324 104
imp 5317 5325
all 5326
all 5327
all 5328
spec 701 5 1634
spec 5329 1 5330
spec 699 0 5331
spec 5310 17 5332
spec 5282 51 5333
mp 999 5334 1634
mp 247 5335 1634
intro 5336
mp 999 1634 1634
intro 5338
intro 5339
mp 1001 1634 5340
intro 5341
dne 5342
mp 999 5337 5343
intro 5344
mp 289 1634 1634
intro 5346
intro 5347
mp 1001 1634 5348
intro 5349
dne 5350
mp 289 5345 5351
intro 5352
mp 1002 1634 1634
intro 5354
intro 5355
mp 1004 1634 5356
intro 5357
dne 5358
mp 1002 5353 5359
intro 5360
mp 247 1634 1634
intro 5362
intro 5363
mp 1004 1634 5364
intro 5365
dne 5366
mp 247 5361 5367
intro 5368
mp 1005 5369 1634
mp 5255 1634 5370
intro 5371
gen 5372
mp 1007 1634 5373
intro 5374
dne 5375
mp 5254 1634 5376
intro 5377
gen 5378
mp 1010 1634 5379
intro 5380
dne 5381
intro 5382
gen 5383
mp 1014 5253 5384
intro 5385
= 17 193
imp 5387 89
all 5388
spec 408 5 1634
mp 311 5390 1634
= 17 58
imp 5392 89
imp 843 5393
imp 5394 89
imp 5395 89
all 5396
= 169 634
imp 5398 89
all 5399
imp 5400 89
imp 5401 286
all 5402
all 5403
s 369
* 5405 5
s 5406
= 633 5407
imp 5408 89
all 5409
imp 5410 89
* 1 5407
+ 5412 127
= 17 5413
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 5411 5418
imp 5419 89
imp 5420 89
imp 5404 5421
imp 5422 89
imp 5423 89
imp 247 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
spec 982 1 1634
spec 981 5 5433
= 1074 4638
imp 5435 89
all 5436
imp 5437 89
+ 4643 435
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 4636 5447
imp 5448 89
imp 5449 89
imp 247 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
subst 5458 17 193 1634 1634
mp 5432 5434 5459
= 2639 112
imp 5461 89
all 5462
imp 5463 89
spec 5462 1 1634
* 127 5
= 5466 1
subst 4064 17 58 1634 4066
= 5466 64
refl 324
law 5470
subst 5469 112 6 1634 5471
subst 5467 58 17 5468 5472
mp 325 5465 5473
intro 5474
intro 5475
mp 5392 1634 1634
intro 5477
intro 5478
mp 5394 1634 5479
intro 5480
dne 5481
mp 5392 5476 5482
intro 5483
mp 843 1634 1634
intro 5485
intro 5486
mp 5394 1634 5487
intro 5488
dne 5489
mp 843 5484 5490
intro 5491
mp 5395 5492 1634
mp 5464 1634 5493
intro 5494
gen 5495
mp 5397 5460 5496
intro 5497
dne 5498
mp 328 1634 5499
intro 5500
gen 5501
mp 5389 5391 5502
intro 5503
dne 5504
intro 5505
intro 5506
gen 5507
gen 5508
mp 987 5386 5509
intro 5510
imp 4908 89
= 112 642
imp 5513 89
imp 1856 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
s 5032
= 7 5520
imp 5521 89
all 5522
imp 5523 89
* 1 5520
+ 5525 5
= 112 5526
imp 5527 89
all 5528
imp 5529 89
imp 5530 89
imp 5524 5531
imp 5532 89
imp 5533 89
all 5534
= 435 259
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 257 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
all 5545
spec 406 5 1634
spec 5546 1 5547
spec 404 112 5548
= 127 5020
imp 5550 89
imp 2882 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
spec 5554 1 1634
= 127 240
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 238 5562
imp 5563 89
= 583 259
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 257 5569
imp 5570 89
= 583 278
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 276 5576
imp 5577 89
imp 5571 5578
imp 1144 5579
all 5580
all 5581
= 169 1149
imp 5583 89
all 5584
imp 5585 89
+ 1154 17
= 127 5587
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
imp 5586 5592
imp 5593 89
imp 5594 89
imp 5582 5595
imp 5596 89
imp 5597 89
imp 5564 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
spec 1854 17 1634
= 232 1676
imp 5605 89
all 5606
imp 5607 89
+ 5260 51
= 112 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5608 5614
imp 5615 89
* 270 127
s 5617
= 269 5618
imp 5619 89
all 5620
imp 5621 89
* 1 5618
+ 5623 267
= 435 5624
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
imp 5622 5629
imp 5630 89
imp 818 5631
imp 942 5632
all 5633
all 5634
imp 5635 5534
imp 5636 89
imp 5637 89
imp 5616 5638
imp 5639 89
spec 5601 5 1634
mp 5616 1634 1634
= 736 1250
imp 5643 89
all 5644
imp 5645 89
= 7 455
imp 5647 89
all 5648
imp 5649 89
* 1 455
+ 5651 5
= 583 5652
imp 5653 89
all 5654
imp 5655 89
imp 5656 89
imp 5650 5657
imp 5658 89
+ 4638 1
* 5405 435
s 5661
= 5660 5662
imp 5663 89
all 5664
imp 5665 89
* 1 5662
+ 5667 4637
= 583 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5666 5673
imp 5674 89
imp 5659 5675
imp 5646 5676
* 270 583
s 5678
= 269 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 267
= 590 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
imp 599 5692
imp 4988 5693
all 5694
spec 5695 5 1634
spec 5677 1 5696
= 2049 1050
imp 5698 89
all 5699
imp 5700 89
= 736 761
imp 5702 89
all 5703
imp 5704 89
= 2184 5
imp 5706 89
all 5707
imp 5708 89
= 736 5
imp 5710 89
all 5711
imp 5712 89
imp 5709 5713
imp 5705 5714
= 633 17
imp 5716 89
all 5717
imp 5718 89
imp 108 1661
imp 5719 5720
all 5721
spec 125 6 1634
spec 5722 583 5723
spec 5715 844 5724
mp 942 5725 1634
spec 102 583 1634
mp 5701 5726 5727
mp 4801 5697 5728
mp 818 5729 1634
intro 5730
intro 5731
gen 5732
gen 5733
mp 5635 1634 5734
mp 5533 5735 1634
intro 5736
mp 5637 5642 5737
intro 5738
mp 5640 5641 5739
intro 5740
mp 5603 5604 5741
intro 5742
mp 1856 1634 5743
+ 947 1
* 4805 17
s 5746
= 5745 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 946
= 112 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
= 633 5747
imp 5761 89
all 5762
imp 5763 89
+ 5752 127
= 112 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5764 5770
imp 5771 89
* 4916 112
s 5773
= 1074 5774
imp 5775 89
all 5776
imp 5777 89
* 1 5774
+ 5779 435
= 127 5780
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 5778 5785
imp 5786 89
= 7 5774
imp 5788 89
all 5789
imp 5790 89
+ 5779 5
= 127 5792
imp 5793 89
all 5794
imp 5795 89
imp 5796 89
imp 5791 5797
imp 5798 89
imp 5799 2952
imp 5787 5800
* 4992 127
s 5802
= 169 5803
imp 5804 89
all 5805
imp 5806 89
* 1 5803
+ 5808 17
= 435 5809
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
imp 5807 5814
imp 5815 89
= 7 5803
imp 5817 89
all 5818
imp 5819 89
+ 5808 5
= 435 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5820 5826
imp 5827 89
imp 5828 104
imp 5816 5829
all 5830
= 169 455
imp 5832 89
all 5833
imp 5834 89
+ 5651 17
= 583 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5835 5841
imp 5842 89
imp 5659 104
imp 5843 5844
all 5845
all 5846
= 590 533
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 531 5852
imp 5853 89
= 590 688
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
imp 687 5859
imp 5860 89
imp 5861 104
imp 5854 5862
all 5863
all 5864
all 5865
spec 701 17 1634
spec 5866 5 5867
spec 5847 632 5868
spec 5831 112 5869
spec 5801 642 5870
mp 5772 5871 1634
= 1074 634
imp 5873 89
all 5874
imp 5875 89
= 1899 844
imp 5877 89
all 5878
imp 5879 89
* 844 112
s 5881
= 7 5882
imp 5883 89
all 5884
imp 5885 89
* 1 5882
+ 5887 5
= 127 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5886 5893
imp 5894 89
+ 1149 1
= 5896 5774
imp 5897 89
all 5898
imp 5899 89
+ 5779 1148
= 127 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5900 5906
imp 5907 89
imp 5895 5908
imp 5880 5909
imp 4801 5632
all 5911
spec 5912 127 1634
spec 5910 1 5913
spec 92 632 1634
mp 5876 5914 5915
mp 5533 5916 1634
mp 5760 5872 5917
mp 5513 5744 5918
intro 5919
mp 5516 5557 5920
intro 5921
mp 5556 1634 5922
intro 5923
gen 5924
mp 5535 5549 5925
intro 5926
dne 5927
intro 5928
mp 926 1634 1634
intro 5930
intro 5931
mp 928 1634 5932
intro 5933
dne 5934
mp 926 5929 5935
intro 5936
mp 851 1634 1634
intro 5938
intro 5939
mp 928 1634 5940
intro 5941
dne 5942
mp 851 5937 5943
intro 5944
mp 929 1634 1634
intro 5946
intro 5947
mp 931 1634 5948
intro 5949
dne 5950
mp 929 5945 5951
intro 5952
mp 931 1634 5364
intro 5954
dne 5955
mp 247 5953 5956
intro 5957
mp 932 5958 1634
mp 5519 1634 5959
intro 5960
gen 5961
mp 934 1634 5962
intro 5963
dne 5964
mp 5512 1634 5965
intro 5966
gen 5967
mp 937 1634 5968
intro 5969
dne 5970
intro 5971
gen 5972
gen 5973
mp 983 5511 5974
intro 5975
+ 148 1
= 5977 17
imp 5978 89
all 5979
imp 5980 89
= 113 148
imp 5982 89
all 5983
imp 5984 89
= 128 146
imp 5986 89
all 5987
imp 5988 89
= 147 5
imp 5990 89
all 5991
imp 5992 89
imp 5993 706
imp 5989 5994
= 1809 17
imp 5996 89
all 5997
imp 5998 89
imp 108 1813
imp 5999 6000
all 6001
spec 125 17 1634
spec 6002 70 6003
spec 5995 5 6004
= 128 5466
imp 6006 89
all 6007
imp 6008 89
imp 315 6009
spec 345 17 1634
spec 6010 1 6011
spec 4054 1 4055
mp 97 6013 5164
subst 191 0 1 1634 4294
mp 191 1634 6015
intro 6016
mp 2897 6014 6017
mp 315 6012 6018
mp 5985 6005 6019
= 148 1
imp 6021 5993
spec 110 70 1634
spec 6022 5 6023
mp 907 6024 1634
mp 5981 6020 6025
intro 6026
* 17 0
mul0 17
law 6029
= 148 324
refl 70
law 6032
subst 6031 1 0 1634 6033
subst 6021 6028 0 6030 6034
= 1 148
subst 6036 70 5 1634 6033
subst 2603 70 0 6035 6037
mp 1339 1634 6038
intro 6039
mp 192 6027 6040
mp 117 1634 6041
intro 6042
gen 6043
mp 909 1634 6044
intro 6045
dne 6046
intro 6047
intro 6048
gen 6049
gen 6050
mp 914 5976 6051
intro 6052
* 632 17
+ 6054 1
= 6055 148
imp 6056 89
all 6057
imp 6058 89
= 895 6054
imp 6060 89
all 6061
imp 6062 89
* 435 112
s 6064
+ 6065 1
* 634 112
= 6066 6067
imp 6068 89
all 6069
imp 6070 89
+ 6067 1
= 6072 5
imp 6073 89
all 6074
imp 6075 89
= 6066 5
imp 6077 89
all 6078
imp 6079 89
imp 6076 6080
imp 6071 6081
* 583 127
s 6083
+ 6084 1
= 6085 17
imp 6086 89
all 6087
imp 6088 89
= 6085 5
imp 6090 89
all 6091
imp 6092 89
imp 108 6093
imp 6089 6094
all 6095
s 148
spec 125 6097 1634
spec 6096 4637 6098
spec 6082 70 6099
+ 146 51
+ 6101 1
= 6102 6054
imp 6103 89
all 6104
imp 6105 89
= 895 6101
imp 6107 89
all 6108
imp 6109 89
+ 6064 51
= 6066 6111
imp 6112 89
all 6113
imp 6114 89
+ 6111 1
= 6116 5
imp 6117 89
all 6118
imp 6119 89
imp 6120 6080
imp 6115 6121
+ 148 51
spec 6096 6123 6098
spec 6122 4637 6124
= 6097 6123
= 894 1
imp 6127 6080
spec 110 6097 1634
spec 6128 6123 6129
+ 51 1724
= 1 6101
= 6101 1
+ 1724 51
+ 1 1734
= 1739 6135
spec 15 1724 1634
spec 6136 51 6137
+ 1 51
= 6101 6139
* 1 127
= 2639 6141
spec 66 112 1634
spec 6142 5 6143
refl 6123
law 6145
subst 6140 148 1724 6144 6146
subst 6133 6134 6131 6138 6147
subst 6132 6123 6131 6148 6146
s 1724
+ 1734 51
= 1 6151
= 6151 1
+ 1724 0
s 6154
+ 1734 0
s 6156
= 6157 193
add0 1724
law 6159
refl 6155
law 6161
subst 6158 6154 1724 6160 6162
addS 1724 0
law 6164
subst 6153 6155 6150 6163 6165
refl 6134
law 6167
subst 6152 6134 6150 6166 6168
= 894 193
refl 6097
law 6171
subst 6170 148 1724 6144 6172
subst 6127 6150 6134 6169 6173
subst 6127 6134 6131 6138 6174
subst 6127 6131 6123 6149 6175
mp 6126 6130 6176
mp 6110 6125 6177
+ 146 17
+ 6179 1
= 6180 6054
imp 6181 89
all 6182
imp 6183 89
= 6102 6179
imp 6185 89
all 6186
imp 6187 89
+ 6064 112
= 6116 6189
imp 6190 89
all 6191
imp 6192 89
+ 6189 1
= 6194 5
imp 6195 89
all 6196
imp 6197 89
imp 6198 6120
imp 6193 6199
+ 6083 51
+ 6201 1
= 6202 17
imp 6203 89
all 6204
imp 6205 89
= 6202 5
imp 6207 89
all 6208
imp 6209 89
imp 108 6210
imp 6206 6211
all 6212
+ 148 5
spec 125 6123 1634
spec 6213 6214 6215
spec 6200 4637 6216
= 147 146
imp 6218 89
all 6219
imp 6220 89
+ 6064 1
= 6222 6064
imp 6223 89
all 6224
imp 6225 89
+ 6064 5
= 6116 6227
imp 6228 89
all 6229
imp 6230 89
imp 315 6231
imp 6226 6232
+ 6083 1
= 6234 6083
imp 6235 89
all 6236
imp 6237 89
+ 6083 17
+ 6239 1
+ 6083 5
= 6240 6241
imp 6242 89
all 6243
imp 6244 89
imp 108 6245
imp 6238 6246
all 6247
* 590 435
+ 6249 1
= 6250 112
imp 6251 89
all 6252
imp 6253 89
+ 6249 17
+ 6255 1
= 6256 135
imp 6257 89
all 6258
imp 6259 89
imp 108 6260
imp 6254 6261
all 6262
all 6263
spec 144 148 1634
spec 6264 148 6265
spec 6248 51 6266
spec 6233 5 6267
spec 92 148 1634
mp 6221 6268 6269
mp 311 6270 1634
mp 6188 6217 6271
= 6214 4637
= 6179 1
imp 6274 6198
spec 110 6214 1634
spec 6275 4637 6276
+ 5 1724
= 1 6054
= 6054 1
+ 51 112
* 6281 5
+ 51 127
* 6283 17
= 6284 1
+ 233 148
+ 1675 146
= 6287 1
+ 5 148
+ 17 146
= 6290 25
refl 6289
law 6292
subst 6291 148 1724 6144 6293
+ 1 146
= 6287 6295
spec 56 5 1634
refl 6286
law 6298
subst 6296 233 5 6297 6299
subst 6288 6289 6278 6294 6300
* 6283 1
+ 55 2639
= 6302 6303
+ 51 5
* 6305 1
+ 55 59
= 6306 6307
all 6308
spec 80 51 1634
spec 6309 112 6310
spec 6304 5 6311
subst 6285 6286 6278 6301 6312
= 6054 1760
= 632 1
= 128 4666
spec 15 112 1634
spec 6316 51 6317
+ 127 51
= 1 6319
= 6319 1
+ 127 0
s 6322
= 6323 193
add0 112
law 6325
refl 1699
law 6327
subst 6324 1698 112 6326 6328
addS 112 0
law 6330
subst 6321 1699 369 6329 6331
refl 1693
law 6333
subst 6320 1693 369 6332 6334
subst 6315 1693 6281 6318 6335
refl 4637
law 6337
subst 6314 369 6281 6336 6338
subst 6280 6282 6278 6313 6339
subst 6279 4637 6278 6340 6338
+ 1724 5
spec 6136 5 6137
= 6179 42
refl 6214
law 6345
subst 6344 148 1724 6144 6346
subst 6274 6342 6278 6343 6347
subst 6274 6278 4637 6341 6348
mp 6273 6277 6349
mp 6184 6272 6350
mp 6106 6178 6351
mp 6063 6100 6352
= 6072 5466
imp 6354 89
all 6355
imp 6356 89
imp 121 6357
imp 1532 6358
* 844 17
+ 6360 1
= 6361 2991
imp 6362 89
all 6363
imp 6364 89
imp 108 6365
imp 1903 6366
all 6367
= 1051 112
imp 6369 89
all 6370
imp 6371 89
* 1050 17
+ 6373 1
= 6374 148
imp 6375 89
all 6376
imp 6377 89
imp 108 6378
imp 6372 6379
all 6380
all 6381
spec 157 369 1634
spec 6382 17 6383
spec 6368 5 6384
spec 6359 1 6385
mp 893 6386 1634
mp 108 6387 1634
mp 6059 6353 6388
intro 6389
intro 6390
intro 6391
gen 6392
gen 6393
gen 6394
gen 6395
mp 906 6053 6396
intro 6397
imp 938 89
all 6399
imp 6400 89
imp 888 6401
all 6402
imp 1011 89
all 6404
imp 6405 89
ind 888
spec 6404 51 1634
mp 301 6408 1634
intro 6409
mp 6406 6407 6410
imp 4856 89
all 6412
imp 6413 89
spec 6412 58 1634
s 6067
+ 6416 1
= 6417 4807
imp 6418 89
all 6419
imp 6420 89
+ 4812 6067
= 17 6422
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 6421 6427
imp 6428 89
imp 6429 89
imp 4804 6430
imp 6431 89
imp 6432 89
imp 247 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
all 6439
imp 6440 89
imp 972 6441
spec 884 5 1634
spec 6442 1 6443
mp 843 6444 1634
mp 882 6415 6445
intro 6446
mp 6414 1634 6447
intro 6448
gen 6449
mp 887 1634 6450
intro 6451
dne 6452
intro 6453
gen 6454
mp 6403 6411 6455
mp 889 6398 6456
intro 6457
* 634 127
s 6459
+ 6460 1
= 6461 4807
imp 6462 89
all 6463
imp 6464 89
+ 4812 6459
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 89
imp 4804 6474
imp 6475 89
imp 6476 89
imp 247 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
* 844 435
s 6486
+ 6487 1
= 6488 4918
imp 6489 89
all 6490
imp 6491 89
+ 4923 6486
= 17 6493
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 6492 6498
imp 6499 89
imp 6500 89
imp 4915 6501
imp 6502 89
imp 6503 89
imp 247 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6509 89
all 6510
imp 6511 89
= 7 452
imp 6513 89
all 6514
imp 6515 89
* 1 452
+ 6517 5
= 583 6518
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
imp 6516 6523
imp 6524 89
imp 6525 266
imp 4912 6526
all 6527
all 6528
imp 6529 89
imp 6500 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
imp 6535 89
all 6536
imp 599 266
imp 4988 6538
all 6539
all 6540
imp 6541 89
imp 5007 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
* 369 17
= 794 763
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
imp 760 6556
imp 6557 89
imp 6558 266
imp 754 6559
all 6560
all 6561
imp 6562 89
imp 750 6563
imp 6564 89
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
all 6571
all 6572
spec 786 5 1634
spec 6573 1 6574
spec 784 369 6575
spec 6550 6551 6576
* 1050 583
s 6578
+ 6579 1
= 6580 4994
imp 6581 89
all 6582
imp 6583 89
+ 4999 6578
= 17 6585
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 6584 6590
imp 6591 89
imp 6592 89
imp 4991 6593
imp 6594 89
imp 6595 89
imp 247 6596
imp 6597 89
imp 6598 89
all 6599
imp 6600 89
imp 6601 89
all 6602
imp 6603 89
= 169 1354
imp 6605 89
all 6606
imp 6607 89
imp 6608 286
all 6609
all 6610
* 1250 590
s 6612
+ 6613 1
s 1250
* 6615 5
s 6616
= 6614 6617
imp 6618 89
all 6619
imp 6620 89
* 1 6617
+ 6622 6612
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6621 6628
imp 6629 89
imp 6630 89
imp 6611 6631
imp 6632 89
imp 6633 89
imp 247 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
= 112 240
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
imp 238 6647
imp 6648 89
= 435 278
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 276 6654
imp 6655 89
imp 5542 6656
imp 4988 6657
all 6658
all 6659
= 112 6585
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
imp 6584 6665
imp 6666 89
imp 6667 89
imp 6660 6668
imp 6669 89
imp 6670 89
imp 6649 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
spec 6640 5 1634
spec 6674 1 1634
= 232 1637
imp 6679 89
all 6680
imp 6681 89
+ 5287 51
= 127 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6682 6688
imp 6689 89
= 302 844
imp 6691 89
all 6692
imp 6693 89
= 302 1050
imp 6695 89
all 6696
imp 6697 89
= 7 1648
imp 6699 89
all 6700
imp 6701 89
* 1 1648
+ 6703 5
= 435 6704
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
imp 6702 6709
imp 6710 89
imp 6711 5280
imp 6698 6712
spec 6528 0 1634
spec 6713 51 6714
spec 306 435 1634
mp 6694 6715 6716
mp 6690 6717 1634
mp 247 1634 6718
= 5 590
imp 6720 89
* 270 435
s 6722
= 269 6723
imp 6724 89
all 6725
imp 6726 89
* 1 6723
+ 6728 267
= 583 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6727 6734
imp 6735 89
+ 270 1
= 6737 1250
imp 6738 89
all 6739
imp 6740 89
+ 5405 1
= 6742 1215
imp 6743 89
all 6744
imp 6745 89
* 5405 583
s 6747
= 7 6748
imp 6749 89
all 6750
imp 6751 89
* 1 6748
+ 6753 5
= 590 6754
imp 6755 89
all 6756
imp 6757 89
imp 6758 89
imp 6752 6759
imp 6760 89
* 5405 127
s 6762
= 7 6763
imp 6764 89
all 6765
imp 6766 89
* 1 6763
+ 6768 5
= 435 6769
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 6767 6774
imp 6775 89
imp 6761 6776
imp 6746 6777
imp 770 6525
imp 6608 6779
all 6780
spec 6781 6 1634
spec 6778 58 6782
= 6742 6
imp 6784 89
all 6785
imp 6786 89
imp 5713 6787
spec 175 6 1634
spec 6788 590 6789
mp 1144 6790 1634
mp 6741 6783 6791
= 736 794
imp 6793 89
all 6794
imp 6795 89
* 369 583
s 6797
= 7 6798
imp 6799 89
all 6800
imp 6801 89
* 1 6798
+ 6803 5
= 590 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6802 6809
imp 6810 89
= 5660 6748
imp 6812 89
all 6813
imp 6814 89
+ 6753 4637
= 590 6816
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
imp 6815 6821
imp 6822 89
imp 6811 6823
imp 6796 6824
* 270 590
s 6826
= 269 6827
imp 6828 89
all 6829
imp 6830 89
* 1 6827
+ 6832 267
= 761 6833
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 6831 6838
imp 6839 89
imp 770 6840
imp 1246 6841
all 6842
spec 6843 5 1634
spec 6825 1 6844
mp 1144 6845 1634
all 6781
= 169 1547
imp 6848 89
all 6849
imp 6850 89
imp 6851 804
all 6852
all 6853
= 736 1215
imp 6855 89
all 6856
imp 6857 89
imp 695 6811
imp 6858 6859
imp 6854 6860
= 169 1113
imp 6862 89
all 6863
imp 6864 89
* 168 794
s 6866
= 7 6867
imp 6868 89
all 6869
imp 6870 89
* 1 6867
+ 6872 5
= 1064 6873
imp 6874 89
all 6875
imp 6876 89
imp 6877 89
imp 6871 6878
imp 6879 89
imp 6880 770
imp 6865 6881
all 6882
all 6883
imp 6525 770
imp 6608 6885
imp 6884 6886
all 6887
* 168 1064
s 6889
= 7 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 5
= 1207 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
imp 6903 803
imp 582 6904
all 6905
all 6906
imp 599 803
imp 811 6908
imp 6907 6909
all 6910
all 6911
* 168 1207
s 6913
= 7 6914
imp 6915 89
all 6916
imp 6917 89
* 1 6914
+ 6919 5
= 1112 6920
imp 6921 89
all 6922
imp 6923 89
imp 6924 89
imp 6918 6925
imp 6926 89
= 1064 592
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 589 6932
imp 6933 89
imp 6927 6934
imp 582 6935
all 6936
all 6937
= 761 714
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
imp 712 6943
imp 6944 89
imp 6945 6880
imp 811 6946
imp 6938 6947
all 6948
all 6949
all 6950
* 168 1112
s 6952
= 7 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 5
= 1075 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
imp 6966 599
imp 582 6967
all 6968
all 6969
imp 818 6903
imp 811 6971
imp 6970 6972
all 6973
all 6974
all 6975
all 6976
= 1104 796
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
imp 793 6982
imp 6983 89
imp 6984 599
imp 582 6985
all 6986
all 6987
= 1112 592
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 589 6993
imp 6994 89
imp 818 6995
imp 811 6996
imp 6988 6997
all 6998
all 6999
all 7000
all 7001
all 7002
spec 827 435 1634
spec 7003 127 7004
spec 6977 112 7005
spec 6951 17 7006
spec 6912 1050 7007
spec 6888 5 7008
spec 6861 1 7009
mp 6847 7010 1634
mp 4912 7011 1634
mp 266 7012 1634
mp 6525 6846 7013
mp 6736 6792 7014
intro 7015
= 25 761
imp 7017 89
all 7018
imp 7019 89
imp 2603 89
imp 7021 5713
imp 121 7022
spec 210 5 1634
spec 7023 590 7024
= 736 6
imp 7026 89
all 7027
imp 7028 89
imp 7029 121
spec 338 5 1634
spec 7030 590 7031
mp 4912 7032 1634
mp 7020 7025 7033
mp 6721 7034 1634
mp 1144 7016 7035
mp 285 1634 7036
intro 7037
* 6 17
s 7039
+ 7040 1
s 6
* 7042 127
s 7043
= 7041 7044
imp 7045 89
all 7046
imp 7047 89
* 1 7044
+ 7049 7039
= 435 7050
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
imp 7048 7055
imp 7056 89
subst 2029 5 590 1634 2530
+ 1217 1
s 1215
* 7060 127
s 7061
= 7059 7062
imp 7063 89
all 7064
imp 7065 89
* 1 7062
+ 7067 1216
= 435 7068
imp 7069 89
all 7070
imp 7071 89
imp 7072 89
imp 7066 7073
imp 7074 89
* 1250 112
s 7076
= 7 7077
imp 7078 89
all 7079
imp 7080 89
* 1 7077
+ 7082 5
= 127 7083
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
imp 7081 7088
imp 7089 89
= 1051 7077
imp 7091 89
all 7092
imp 7093 89
+ 7082 590
= 127 7095
imp 7096 89
all 7097
imp 7098 89
imp 7099 89
imp 7094 7100
imp 7101 89
* 1215 127
s 7103
= 2043 7104
imp 7105 89
all 7106
imp 7107 89
* 1 7104
+ 7109 761
= 435 7110
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 7108 7115
imp 7116 89
= 7 7104
imp 7118 89
all 7119
imp 7120 89
+ 7109 5
= 435 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 4423
imp 7117 7130
* 1354 435
s 7132
= 169 7133
imp 7134 89
all 7135
imp 7136 89
* 1 7133
+ 7138 17
= 583 7139
imp 7140 89
all 7141
imp 7142 89
imp 7143 89
imp 7137 7144
imp 7145 89
= 7 7133
imp 7147 89
all 7148
imp 7149 89
+ 7138 5
= 583 7151
imp 7152 89
all 7153
imp 7154 89
imp 7155 89
imp 7150 7156
imp 7157 89
imp 7158 104
imp 7146 7159
all 7160
= 169 6798
imp 7162 89
all 7163
imp 7164 89
+ 6803 17
= 590 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7165 7171
imp 7172 89
imp 6811 104
imp 7173 7174
all 7175
all 7176
= 761 533
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 531 7182
imp 7183 89
= 761 688
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 687 7189
imp 7190 89
imp 7191 104
imp 7184 7192
all 7193
all 7194
all 7195
spec 701 112 1634
spec 7196 17 7197
spec 7177 590 7198
spec 7161 583 7199
spec 7131 1 7200
* 1250 435
s 7202
= 1051 7203
imp 7204 89
all 7205
imp 7206 89
* 1 7203
+ 7208 590
= 583 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7207 7214
imp 7215 89
= 2043 1250
imp 7217 89
all 7218
imp 7219 89
= 2178 1215
imp 7221 89
all 7222
imp 7223 89
* 1215 583
s 7225
= 7 7226
imp 7227 89
all 7228
imp 7229 89
* 1 7226
+ 7231 5
= 590 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7230 7237
imp 7238 89
imp 7239 7129
imp 7224 7240
spec 6781 590 1634
spec 7241 583 7242
spec 92 1050 1634
mp 7220 7243 7244
mp 7216 7245 1634
mp 7102 7201 7246
= 169 496
imp 7248 89
all 7249
imp 7250 89
* 1 496
+ 7252 17
= 435 7253
imp 7254 89
all 7255
imp 7256 89
imp 7257 89
imp 7251 7258
imp 7259 89
subst 7260 5 590 1634 1634
mp 7090 7247 7261
subst 7075 583 1 7262 1634
subst 7057 590 5 7058 7263
mp 285 1634 7264
intro 7265
mp 6721 7038 7266
intro 7267
dne 7268
intro 7269
intro 7270
gen 7271
gen 7272
mp 4915 1634 7273
mp 6500 7274 1634
intro 7275
mp 6503 6719 7276
intro 7277
mp 6506 6678 7278
intro 7279
mp 6676 6677 7280
intro 7281
intro 7282
mp 6529 1634 1634
intro 7284
intro 7285
mp 6531 1634 7286
intro 7287
dne 7288
mp 6529 7283 7289
intro 7290
mp 6500 1634 1634
intro 7292
intro 7293
mp 6531 1634 7294
intro 7295
dne 7296
mp 6500 7291 7297
intro 7298
mp 6532 7299 1634
mp 6642 1634 7300
intro 7301
gen 7302
mp 6534 1634 7303
intro 7304
dne 7305
mp 6604 1634 7306
intro 7307
gen 7308
mp 6537 6577 7309
intro 7310
dne 7311
intro 7312
mp 750 1634 1634
intro 7314
intro 7315
mp 833 1634 7316
intro 7317
dne 7318
mp 750 7313 7319
intro 7320
mp 831 1634 1634
intro 7322
intro 7323
mp 833 1634 7324
intro 7325
dne 7326
mp 831 7321 7327
intro 7328
mp 834 1634 1634
intro 7330
intro 7331
mp 836 1634 7332
intro 7333
dne 7334
mp 834 7329 7335
intro 7336
mp 836 1634 5364
intro 7338
dne 7339
mp 247 7337 7340
intro 7341
mp 837 7342 1634
mp 6512 1634 7343
intro 7344
gen 7345
mp 839 1634 7346
intro 7347
dne 7348
mp 6485 1634 7349
intro 7350
gen 7351
mp 842 1634 7352
intro 7353
dne 7354
intro 7355
gen 7356
gen 7357
mp 885 6458 7358
intro 7359
* 369 590
s 7361
= 7 7362
imp 7363 89
all 7364
imp 7365 89
* 1 7362
+ 7367 5
= 761 7368
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 7366 7373
imp 7374 89
imp 7375 89
all 7376
imp 803 89
all 7378
imp 7379 89
= 1064 259
imp 7381 89
all 7382
imp 7383 89
imp 7384 89
imp 257 7385
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
all 7390
spec 406 583 1634
spec 7391 435 7392
spec 7380 5 7393
= 169 7362
imp 7395 89
all 7396
imp 7397 89
+ 7367 17
= 761 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7398 7404
imp 7405 89
* 632 761
s 7407
= 7 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 5
= 794 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
* 632 583
s 7422
= 169 7423
imp 7424 89
all 7425
imp 7426 89
* 1 7423
+ 7428 17
= 590 7429
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 7427 7434
imp 7435 89
= 7 7423
imp 7437 89
all 7438
imp 7439 89
+ 7428 5
= 590 7441
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7440 7446
imp 7447 89
imp 7448 104
imp 7436 7449
* 634 590
s 7451
= 169 7452
imp 7453 89
all 7454
imp 7455 89
* 1 7452
+ 7457 17
= 761 7458
imp 7459 89
all 7460
imp 7461 89
imp 7462 89
imp 7456 7463
imp 7464 89
= 7 7452
imp 7466 89
all 7467
imp 7468 89
+ 7457 5
= 761 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7469 7475
imp 7476 89
imp 7477 104
imp 7465 7478
all 7479
* 369 761
s 7481
= 169 7482
imp 7483 89
all 7484
imp 7485 89
* 1 7482
+ 7487 17
= 794 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7486 7493
imp 7494 89
= 7 7482
imp 7496 89
all 7497
imp 7498 89
+ 7487 5
= 794 7500
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 7499 7505
imp 7506 89
imp 7507 104
imp 7495 7508
all 7509
all 7510
= 1064 533
imp 7512 89
all 7513
imp 7514 89
imp 7515 89
imp 531 7516
imp 7517 89
= 1064 688
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 687 7523
imp 7524 89
imp 7525 104
imp 7518 7526
all 7527
all 7528
all 7529
spec 701 435 1634
spec 7530 127 7531
spec 7511 17 7532
spec 7480 1 7533
spec 7450 5 7534
= 736 127
imp 7536 89
all 7537
imp 7538 89
= 633 435
imp 7540 89
all 7541
imp 7542 89
imp 7421 7448
imp 7543 7544
imp 754 6881
all 7546
spec 7547 17 1634
spec 7545 1 7548
mp 7539 7549 1634
mp 7375 7550 1634
mp 5659 7535 7551
mp 5843 7552 1634
subst 7421 1 5 7553 1634
mp 7406 1634 7554
intro 7555
gen 7556
mp 7377 7394 7557
intro 7558
dne 7559
intro 7560
intro 7561
intro 7562
gen 7563
gen 7564
gen 7565
gen 7566
gen 7567
gen 7568
gen 7569
mp 828 7360 7570
intro 7571
imp 434 354
imp 315 7573
all 7574
+ 435 17
+ 7576 1
= 7577 5
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7575 7582
imp 7583 89
imp 7584 89
imp 315 7585
imp 7586 89
imp 7587 89
all 7588
+ 1345 1
= 7590 5
imp 7591 89
all 7592
imp 7593 89
imp 7594 89
imp 357 7595
imp 7596 89
imp 7597 89
imp 315 7598
imp 7599 89
imp 7600 89
all 7601
imp 7602 89
spec 367 113 1634
spec 7603 5 7604
imp 803 266
imp 942 7606
all 7607
all 7608
imp 7609 89
imp 1032 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
all 7616
imp 7617 89
imp 770 721
imp 754 7619
all 7620
all 7621
imp 7622 89
all 7623
imp 2854 354
imp 315 7625
all 7626
= 1058 5
imp 7628 89
all 7629
imp 7630 89
imp 803 721
imp 942 7632
all 7633
all 7634
imp 7635 89
all 7636
imp 7637 89
imp 7631 7638
imp 7627 7639
imp 315 7640
= 2049 5
imp 7642 89
all 7643
imp 7644 89
imp 6880 721
imp 582 7646
all 7647
all 7648
imp 7649 89
all 7650
imp 7651 89
imp 7645 7652
imp 357 7653
imp 315 7654
all 7655
= 1207 592
imp 7657 89
all 7658
imp 7659 89
imp 7660 89
imp 589 7661
imp 7662 89
imp 7663 721
imp 582 7664
all 7665
all 7666
imp 7667 89
all 7668
imp 7669 89
imp 5709 7670
imp 357 7671
imp 315 7672
all 7673
all 7674
spec 734 127 1634
spec 7675 112 7676
spec 7656 17 7677
spec 7641 1 7678
mp 315 7679 1634
mp 7575 7680 1634
= 1809 7576
imp 7682 89
all 7683
imp 7684 89
= 1058 1345
imp 7686 89
all 7687
imp 7688 89
imp 7594 7631
imp 7689 7690
= 2049 17
imp 7692 89
all 7693
imp 7694 89
imp 108 7645
imp 7695 7696
all 7697
+ 127 5
spec 125 127 1634
spec 7698 7699 7700
spec 7691 1 7701
= 7699 7699
spec 7683 5 1634
refl 7699
law 7705
mp 7703 7704 7706
intro 7707
mp 7685 7702 7708
mp 7581 7709 1634
mp 1813 7681 7710
= 1074 1149
imp 7712 89
all 7713
imp 7714 89
+ 1154 435
= 17 7716
imp 7717 89
all 7718
imp 7719 89
imp 7720 89
imp 7715 7721
imp 7722 89
imp 6880 266
imp 1144 7724
all 7725
all 7726
imp 7727 89
imp 7723 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
= 633 6416
imp 7737 89
all 7738
imp 7739 89
* 1 6416
+ 7741 127
= 5 7742
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
imp 7740 7747
imp 7748 89
= 127 6518
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 6516 7754
imp 7755 89
= 112 6518
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
imp 6516 7761
imp 7762 89
imp 7756 7763
imp 942 7764
all 7765
all 7766
imp 7767 89
imp 7749 7768
imp 7769 89
imp 7770 89
all 7771
imp 2854 487
imp 315 7773
all 7774
= 8 583
imp 7776 89
all 7777
imp 7778 89
imp 7779 568
imp 315 7780
all 7781
* 844 127
s 7783
= 169 7784
imp 7785 89
all 7786
imp 7787 89
* 1 7784
+ 7789 17
= 5 7790
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 7788 7795
imp 7796 89
= 435 592
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 589 7802
imp 7803 89
imp 7804 606
imp 1144 7805
all 7806
all 7807
imp 7808 89
imp 7797 7809
imp 7810 89
imp 7811 89
all 7812
imp 7813 89
imp 350 7814
imp 7782 7815
imp 564 7816
imp 350 439
imp 315 7818
all 7819
= 5 5836
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 5835 7825
imp 7826 89
= 583 763
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
imp 760 7832
imp 7833 89
= 112 763
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 760 7839
imp 7840 89
imp 7834 7841
imp 582 7842
all 7843
all 7844
imp 7845 89
imp 7827 7846
imp 7847 89
imp 7848 89
all 7849
imp 7850 89
imp 434 7851
imp 7820 7852
imp 430 7853
all 7854
spec 622 1 1634
spec 621 5 7856
spec 7855 112 7857
spec 7817 17 7858
mp 311 7859 1634
mp 7775 7860 1634
= 7590 17
imp 7862 89
all 7863
imp 7864 89
= 113 1345
imp 7866 89
all 7867
imp 7868 89
= 128 3063
imp 7870 89
all 7871
imp 7872 89
+ 3063 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
imp 7878 706
imp 7873 7879
spec 6002 7576 6003
spec 7880 5 7881
+ 17 435
= 7883 7576
spec 7867 435 1634
spec 1690 435 1691
mp 7884 7885 7886
intro 7887
mp 7869 7882 7888
mp 7865 7889 1634
mp 117 7861 7890
= 1899 1831
imp 7892 89
all 7893
imp 7894 89
+ 1836 583
= 17 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7895 7901
imp 7902 89
imp 6903 266
imp 1826 7904
all 7905
all 7906
imp 7907 89
imp 7903 7908
imp 7909 89
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
spec 7914 1 1634
imp 803 7763
imp 942 7918
all 7919
all 7920
imp 7921 89
imp 7749 7922
imp 7923 89
spec 7731 17 1634
mp 7749 1634 1634
= 435 6804
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 6802 7931
imp 7932 89
= 127 6804
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
imp 6802 7938
imp 7939 89
imp 7933 7940
imp 5705 7941
= 435 763
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 760 7947
imp 7948 89
imp 7834 7949
imp 1826 7950
all 7951
spec 7952 5 1634
spec 7942 1 7953
mp 942 7954 1634
* 369 794
s 7956
= 7 7957
imp 7958 89
all 7959
imp 7960 89
* 1 7957
+ 7962 5
= 1064 7963
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
imp 7961 7968
imp 7969 89
imp 7970 7933
imp 5705 7971
imp 6903 7834
imp 1826 7973
all 7974
spec 7975 5 1634
spec 7972 1 7976
mp 942 7977 1634
mp 803 7978 1634
mp 7756 7955 7979
intro 7980
intro 7981
gen 7982
gen 7983
mp 7921 7926 7984
intro 7985
mp 7924 7925 7986
intro 7987
mp 7733 7917 7988
intro 7989
intro 7990
mp 7767 1634 1634
intro 7992
intro 7993
mp 7769 1634 7994
intro 7995
dne 7996
mp 7767 7991 7997
intro 7998
intro 7926
intro 8000
mp 7769 1634 8001
intro 8002
dne 8003
mp 7749 7999 8004
intro 8005
mp 7770 8006 1634
mp 7916 1634 8007
intro 8008
gen 8009
mp 7772 7891 8010
intro 8011
dne 8012
mp 7736 1634 8013
intro 8014
gen 8015
mp 7624 7711 8016
intro 8017
dne 8018
intro 8019
mp 7581 1634 1634
intro 8021
intro 8022
mp 7583 1634 8023
intro 8024
dne 8025
mp 7581 8020 8026
intro 8027
mp 7575 1634 1634
intro 8029
intro 8030
mp 7583 1634 8031
intro 8032
dne 8033
mp 7575 8028 8034
intro 8035
mp 7584 1634 1634
intro 8037
intro 8038
mp 7586 1634 8039
intro 8040
dne 8041
mp 7584 8036 8042
intro 8043
mp 315 1634 1634
intro 8045
intro 8046
mp 7586 1634 8047
intro 8048
dne 8049
mp 315 8044 8050
intro 8051
mp 7587 8052 1634
mp 7618 1634 8053
intro 8054
gen 8055
mp 7589 7605 8056
intro 8057
dne 8058
gen 8059
gen 8060
gen 8061
gen 8062
mp 787 7572 8063
intro 8064
= 169 127
imp 8066 89
all 8067
imp 8068 89
imp 770 7763
imp 8069 8070
all 8071
all 8072
imp 8073 89
all 8074
imp 8075 89
imp 350 8076
all 8077
= 25 17
imp 8079 89
all 8080
imp 8081 89
spec 8077 5 1634
spec 92 5 1634
mp 8082 8083 8084
intro 8085
= 169 632
imp 8087 89
all 8088
imp 8089 89
imp 8090 8070
all 8091
all 8092
imp 8093 89
all 8094
imp 8095 89
imp 494 8096
imp 8077 8097
all 8098
imp 251 722
all 8100
all 8101
imp 8102 89
all 8103
imp 8104 89
imp 5140 8105
ind 8077
= 0 259
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
imp 257 8112
imp 8113 89
imp 6525 8114
imp 251 8115
all 8116
all 8117
spec 8103 0 1634
= 169 17
imp 8120 89
all 8121
imp 8122 89
spec 181 5 1634
= 736 0
imp 8125 89
all 8126
imp 8127 89
imp 97 5713
imp 8128 8129
spec 5722 0 5723
spec 8130 5 8131
mp 251 8132 1634
mp 5140 8133 5142
mp 8123 8124 8134
intro 8135
dne 8136
intro 8137
intro 8138
gen 8139
gen 8140
mp 8118 8119 8141
intro 8142
intro 8143
mp 8106 8107 8144
mp 350 1634 1634
imp 803 606
imp 5401 8147
all 8148
all 8149
imp 8150 89
all 8151
imp 8152 89
imp 6811 89
all 8154
imp 770 89
all 8156
imp 8157 89
= 794 259
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 257 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
all 8168
spec 406 435 1634
spec 8169 127 8170
spec 8158 5 8171
imp 6880 7841
imp 848 8173
all 8174
all 8175
imp 8176 89
all 8177
imp 8178 89
* 632 435
s 8180
= 169 8181
imp 8182 89
all 8183
imp 8184 89
* 1 8181
+ 8186 17
= 5 8187
imp 8188 89
all 8189
imp 8190 89
imp 8191 89
imp 8185 8192
imp 8193 89
imp 7949 7841
imp 754 8195
all 8196
all 8197
imp 8198 89
imp 8194 8199
imp 8200 89
imp 8201 89
all 8202
= 59 583
imp 8204 89
all 8205
imp 8206 89
imp 2854 8207
imp 315 8208
all 8209
* 634 583
s 8211
= 169 8212
imp 8213 89
all 8214
imp 8215 89
* 1 8212
+ 8217 17
= 5 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8216 8223
imp 8224 89
= 583 796
imp 8226 89
all 8227
imp 8228 89
imp 8229 89
imp 793 8230
imp 8231 89
= 112 796
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 793 8237
imp 8238 89
imp 8232 8239
imp 942 8240
all 8241
all 8242
imp 8243 89
imp 8225 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 2854 8249
imp 8210 8250
imp 4046 8251
= 302 583
imp 8253 89
all 8254
imp 8255 89
= 59 590
imp 8257 89
all 8258
imp 8259 89
imp 350 8260
imp 315 8261
all 8262
= 5 7399
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 7398 8268
imp 8269 89
= 590 6873
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 6871 8275
imp 8276 89
= 112 6873
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 6871 8282
imp 8283 89
imp 8277 8284
imp 582 8285
all 8286
all 8287
imp 8288 89
imp 8270 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 7779 8294
imp 8263 8295
imp 8256 8296
all 8297
= 761 592
imp 8299 89
all 8300
imp 8301 89
imp 8302 89
imp 589 8303
imp 8304 89
imp 8305 606
imp 582 8306
all 8307
all 8308
imp 8309 89
imp 578 8310
imp 8311 89
imp 8312 89
all 8313
imp 8314 89
imp 350 8315
imp 571 8316
imp 564 8317
all 8318
all 8319
spec 622 5 1634
spec 8320 112 8321
spec 8298 17 8322
spec 8252 1 8323
mp 430 8324 1634
= 8 590
imp 8326 89
all 8327
imp 8328 89
imp 8329 8207
imp 315 8330
spec 8331 1 1634
mp 315 8332 1634
= 128 583
imp 8334 89
all 8335
imp 8336 89
= 25 435
imp 8338 89
all 8339
imp 8340 89
imp 1813 108
imp 8341 8342
spec 125 1 1634
spec 124 112 8344
spec 8343 435 8345
mp 434 8346 1634
mp 8337 8347 1634
mp 7779 8333 8348
intro 8349
intro 8350
gen 8351
mp 442 8325 8352
= 2049 127
imp 8354 89
all 8355
imp 8356 89
imp 5709 108
imp 7020 8358
spec 124 583 8344
spec 8359 112 8360
* 632 590
s 8362
= 7 8363
imp 8364 89
all 8365
imp 8366 89
* 1 8363
+ 8368 5
= 761 8369
imp 8370 89
all 8371
imp 8372 89
imp 8373 89
imp 8367 8374
imp 8375 89
= 8 761
imp 8377 89
all 8378
imp 8379 89
imp 8376 8380
= 8 794
imp 8382 89
all 8383
imp 8384 89
imp 803 8385
all 8386
= 8 1064
imp 8388 89
all 8389
imp 8390 89
imp 7387 8391
all 8392
all 8393
spec 627 583 1634
spec 8394 435 8395
spec 8387 17 8396
spec 8381 1 8397
mp 6811 8398 1634
mp 8329 8361 8399
mp 8357 8400 1634
mp 434 8353 8401
imp 6903 8239
imp 4801 8403
all 8404
all 8405
imp 8406 89
all 8407
imp 8408 89
spec 8407 1 1634
= 5 435
imp 8411 89
= 736 590
imp 8413 89
all 8414
imp 8415 89
= 583 7500
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 7499 8421
imp 8422 89
= 127 7500
imp 8424 89
all 8425
imp 8426 89
imp 8427 89
imp 7499 8428
imp 8429 89
imp 8423 8430
imp 8416 8431
= 435 6873
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
imp 6871 8437
imp 8438 89
imp 8277 8439
imp 1144 8440
all 8441
spec 8442 5 1634
spec 8432 1 8443
mp 754 8444 1634
* 369 1064
s 8446
= 7 8447
imp 8448 89
all 8449
imp 8450 89
* 1 8447
+ 8452 5
= 1207 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8451 8458
imp 8459 89
imp 8460 8423
imp 8416 8461
imp 6927 8277
imp 1144 8463
all 8464
spec 8465 5 1634
spec 8462 1 8466
mp 754 8467 1634
mp 6880 8468 1634
mp 7949 8445 8469
intro 8470
spec 7023 435 7024
spec 7030 435 7031
mp 848 8473 1634
mp 3965 8472 8474
mp 8412 8475 1634
mp 754 8471 8476
mp 7841 1634 8477
intro 8478
* 6 761
s 8480
= 169 8481
imp 8482 89
all 8483
imp 8484 89
* 1 8481
+ 8486 17
= 127 8487
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
imp 8485 8492
imp 8493 89
subst 2029 5 435 1634 2530
* 844 794
s 8496
= 7 8497
imp 8498 89
all 8499
imp 8500 89
* 1 8497
+ 8502 5
= 1064 8503
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 8501 8508
imp 8509 89
* 1050 761
s 8511
= 7 8512
imp 8513 89
all 8514
imp 8515 89
* 1 8512
+ 8517 5
= 127 8518
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
imp 8516 8523
imp 8524 89
= 633 8497
imp 8526 89
all 8527
imp 8528 89
+ 8502 127
= 1064 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8529 8535
imp 8536 89
* 1050 1064
s 8538
= 1074 8539
imp 8540 89
all 8541
imp 8542 89
* 1 8539
+ 8544 435
= 1207 8545
imp 8546 89
all 8547
imp 8548 89
imp 8549 89
imp 8543 8550
imp 8551 89
= 7 8539
imp 8553 89
all 8554
imp 8555 89
+ 8544 5
= 1207 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 8556 8562
imp 8563 89
imp 8564 2952
imp 8552 8565
* 1250 1207
s 8567
= 169 8568
imp 8569 89
all 8570
imp 8571 89
* 1 8568
+ 8573 17
= 1112 8574
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 8572 8579
imp 8580 89
= 7 8568
imp 8582 89
all 8583
imp 8584 89
+ 8573 5
= 1112 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8593 104
imp 8581 8594
all 8595
* 369 1112
s 8597
= 169 8598
imp 8599 89
all 8600
imp 8601 89
* 1 8598
+ 8603 17
= 1075 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8602 8609
imp 8610 89
= 7 8598
imp 8612 89
all 8613
imp 8614 89
+ 8603 5
= 1075 8616
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 8615 8621
imp 8622 89
imp 8623 104
imp 8611 8624
all 8625
all 8626
= 1104 533
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
imp 531 8632
imp 8633 89
= 1104 688
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 687 8639
imp 8640 89
imp 8641 104
imp 8634 8642
all 8643
all 8644
all 8645
spec 701 794 1634
spec 8646 761 8647
spec 8627 435 8648
spec 8596 112 8649
spec 8566 1 8650
mp 8537 8651 1634
mp 8510 8652 1634
subst 8525 112 1 8653 1634
intro 8654
* 6 1064
s 8656
= 169 8657
imp 8658 89
all 8659
imp 8660 89
* 1 8657
+ 8662 17
= 1207 8663
imp 8664 89
all 8665
imp 8666 89
imp 8667 89
imp 8661 8668
imp 8669 89
subst 4464 435 5 8495 4525
subst 8670 5 435 8671 1634
mp 8510 8655 8672
subst 8494 435 5 8495 8673
mp 7841 1634 8674
intro 8675
mp 8412 8479 8676
intro 8677
dne 8678
intro 8679
intro 8680
gen 8681
gen 8682
mp 8176 8410 8683
intro 8684
intro 8685
mp 8198 1634 1634
intro 8687
intro 8688
mp 8200 1634 8689
intro 8690
dne 8691
mp 8198 8686 8692
intro 8693
mp 8194 1634 1634
intro 8695
intro 8696
mp 8200 1634 8697
intro 8698
dne 8699
mp 8194 8694 8700
intro 8701
mp 8201 8702 1634
mp 8409 1634 8703
intro 8704
gen 8705
mp 8203 8402 8706
intro 8707
dne 8708
mp 8179 1634 8709
intro 8710
gen 8711
mp 8155 8172 8712
intro 8713
dne 8714
mp 8153 1634 8715
intro 8716
gen 8717
mp 8075 8146 8718
intro 8719
dne 8720
intro 8721
= 25 168
imp 8723 89
all 8724
imp 8725 89
imp 186 108
imp 8726 8727
spec 124 193 8344
spec 8728 17 8729
spec 102 1 1634
mp 102 8730 8731
mp 494 8732 1634
mp 350 8722 8733
intro 8734
intro 8735
gen 8736
mp 8099 8145 8737
mp 8078 8086 8738
intro 8739
intro 8740
intro 8741
gen 8742
gen 8743
gen 8744
gen 8745
mp 735 8065 8746
intro 8747
+ 541 5
= 8749 435
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 687 8754
imp 8755 89
+ 541 17
= 8757 435
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
imp 531 8762
imp 8763 89
= 736 8181
imp 8765 89
all 8766
imp 8767 89
* 8181 1
+ 8769 112
= 8770 583
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 8768 8775
imp 8776 89
= 7 8181
imp 8778 89
all 8779
imp 8780 89
+ 8769 5
= 8782 583
imp 8783 89
all 8784
imp 8785 89
imp 8786 89
imp 8781 8787
imp 8788 89
imp 8789 2603
imp 8777 8790
* 8212 1
+ 8792 17
= 8793 590
imp 8794 89
all 8795
imp 8796 89
imp 8797 89
imp 8216 8798
imp 8799 89
= 7 8212
imp 8801 89
all 8802
imp 8803 89
+ 8792 5
= 8805 590
imp 8806 89
all 8807
imp 8808 89
imp 8809 89
imp 8804 8810
imp 8811 89
imp 8812 104
imp 8800 8813
all 8814
= 658 761
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 657 8820
imp 8821 89
= 375 761
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
imp 373 8827
imp 8828 89
imp 8829 104
imp 8822 8830
all 8831
all 8832
spec 677 127 1634
spec 8833 252 8834
spec 8815 5 8835
spec 8791 1 8836
+ 8186 5
= 583 8838
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 8781 8843
imp 8844 89
imp 8845 8789
* 585 1
+ 8847 5
= 8848 590
imp 8849 89
all 8850
imp 8851 89
imp 8852 89
imp 589 8853
imp 8854 89
imp 599 8855
all 8856
= 761 259
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 257 8862
imp 8863 89
= 389 761
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
imp 257 8869
imp 8870 89
imp 8864 8871
all 8872
all 8873
spec 682 127 1634
spec 8874 112 8875
spec 8857 17 8876
spec 8846 5 8877
mp 540 8878 1634
mp 8764 8837 8879
spec 8846 1 8877
mp 695 8881 1634
mp 8756 8880 8882
intro 8883
intro 8884
gen 8885
gen 8886
gen 8887
gen 8888
gen 8889
mp 702 8748 8890
intro 8891
mp 257 1634 1634
intro 8893
intro 8894
mp 265 1634 8895
intro 8896
dne 8897
mp 257 1634 8898
mp 263 1634 1634
intro 8900
intro 8901
mp 265 1634 8902
intro 8903
dne 8904
spec 8759 1 1634
* 499 5
+ 8907 17
= 8908 1
subst 4072 127 259 1634 4074
= 8908 42
= 541 532
spec 66 253 1634
spec 8912 1 8913
refl 389
law 8915
subst 8911 388 258 8914 8916
subst 8909 259 127 8910 8917
mp 390 8906 8918
intro 8919
mp 8761 1634 8920
intro 8921
gen 8922
mp 262 8905 8923
intro 8924
dne 8925
mp 393 8899 8926
intro 8927
intro 8928
gen 8929
gen 8930
gen 8931
gen 8932
mp 683 8892 8933
intro 8934
imp 644 89
all 8936
+ 639 17
= 640 8938
= 4666 1689
imp 8940 2887
spec 4675 17 4676
spec 8941 639 8942
+ 5032 127
= 8944 1
+ 5020 112
+ 5032 112
= 8946 8947
imp 350 2603
imp 121 8949
spec 214 5 1634
spec 8950 1 8951
= 736 634
imp 8953 89
all 8954
imp 8955 89
= 633 844
imp 8957 89
all 8958
imp 8959 89
+ 946 112
= 8961 583
+ 5020 127
= 8963 583
imp 8964 204
imp 8962 8965
imp 8960 8966
= 1074 1050
imp 8968 89
all 8969
imp 8970 89
+ 1148 127
= 8972 590
* 844 1
+ 8974 435
= 8975 590
imp 8976 204
imp 8973 8977
imp 8971 8978
all 8979
= 1899 1250
imp 8981 89
all 8982
imp 8983 89
+ 1830 435
= 8985 761
* 1050 1
+ 8987 17
= 8988 761
imp 8989 204
imp 8986 8990
imp 8984 8991
all 8992
all 8993
= 633 1215
imp 8995 89
all 8996
imp 8997 89
+ 1251 112
= 8999 794
* 1250 1
+ 9001 17
= 9002 794
imp 9003 204
imp 9000 9004
imp 8998 9005
all 9006
all 9007
all 9008
= 640 1064
= 643 1064
imp 9011 204
imp 9010 9012
imp 638 9013
all 9014
all 9015
all 9016
all 9017
spec 652 435 1634
spec 9018 127 9019
spec 9009 17 9020
spec 8994 112 9021
spec 8980 1 9022
spec 8967 5 9023
mp 8956 9024 1634
mp 644 9025 1634
mp 641 9026 1634
mp 108 8952 9027
= 1074 844
imp 9029 89
all 9030
imp 9031 89
= 8944 583
= 8946 583
imp 9034 350
imp 9033 9035
imp 9032 9036
= 1899 1050
imp 9038 89
all 9039
imp 9040 89
+ 1148 435
= 9042 590
+ 8974 127
= 9044 590
imp 9045 204
imp 9043 9046
imp 9041 9047
all 9048
= 1051 1250
imp 9050 89
all 9051
imp 9052 89
+ 1830 583
= 9054 761
imp 9055 8990
imp 9053 9056
all 9057
all 9058
spec 9009 112 9020
spec 9059 17 9060
spec 9049 5 9061
spec 9037 1 9062
mp 638 9063 1634
mp 641 9064 1634
mp 644 9065 1634
mp 204 9028 9066
subst 2029 5 1 9067 2530
subst 2641 1 5 9068 2786
refl 8938
law 9070
subst 8948 5 1 9069 9071
= 1 8961
refl 643
law 9074
subst 9073 643 435 1634 9075
subst 4513 643 8938 9072 9076
subst 8945 435 8938 9077 1634
mp 8939 8943 9078
mp 2886 1634 9079
intro 9080
gen 9081
mp 8937 1634 9082
intro 9083
dne 9084
mp 37 1634 9085
intro 9086
gen 9087
mp 661 1634 9088
intro 9089
dne 9090
intro 9091
mp 669 1634 1634
intro 9093
intro 9094
mp 671 1634 9095
intro 9096
dne 9097
mp 669 9092 9098
intro 9099
mp 373 1634 1634
intro 9101
intro 9102
mp 671 1634 9103
intro 9104
dne 9105
mp 373 9100 9106
intro 9107
mp 672 9108 1634
intro 9109
mp 662 1634 1634
intro 9111
intro 9112
mp 664 1634 9113
intro 9114
dne 9115
mp 662 9110 9116
intro 9117
mp 657 1634 1634
intro 9119
intro 9120
mp 664 1634 9121
intro 9122
dne 9123
mp 657 9118 9124
intro 9125
mp 665 9126 1634
intro 9127
intro 9128
gen 9129
gen 9130
gen 9131
gen 9132
mp 678 8935 9133
intro 9134
s 8944
+ 9136 1
= 9137 8944
imp 9138 89
all 9139
imp 9140 89
spec 181 640 1634
+ 8961 1
= 9143 8944
imp 9144 89
all 9145
imp 9146 89
= 9137 8961
imp 9148 89
all 9149
imp 9150 89
+ 5881 435
s 9152
+ 9153 1
+ 6360 127
= 9154 9155
imp 9156 89
all 9157
imp 9158 89
+ 9155 1
= 9160 5
imp 9161 89
all 9162
imp 9163 89
= 9154 5
imp 9165 89
all 9166
imp 9167 89
imp 9164 9168
imp 9159 9169
* 1050 127
+ 9171 583
s 9172
+ 9173 1
= 9174 17
imp 9175 89
all 9176
imp 9177 89
= 9174 5
imp 9179 89
all 9180
imp 9181 89
imp 108 9182
imp 9178 9183
all 9184
s 640
spec 125 9186 1634
spec 9185 643 9187
spec 9170 640 9188
+ 5032 634
+ 9190 1
= 9191 8961
imp 9192 89
all 9193
imp 9194 89
= 9137 9190
imp 9196 89
all 9197
imp 9198 89
+ 5881 844
= 9154 9200
imp 9201 89
all 9202
imp 9203 89
+ 9200 1
= 9205 5
imp 9206 89
all 9207
imp 9208 89
imp 9209 9168
imp 9204 9210
+ 639 632
spec 9185 9212 9187
spec 9211 643 9213
+ 5032 632
+ 9215 1
= 9216 9190
imp 9217 89
all 9218
imp 9219 89
= 9137 9215
imp 9221 89
all 9222
imp 9223 89
+ 5881 634
= 9154 9225
imp 9226 89
all 9227
imp 9228 89
+ 9225 1
= 9230 5
imp 9231 89
all 9232
imp 9233 89
imp 9234 9168
imp 9229 9235
+ 639 369
spec 9185 9237 9187
spec 9236 9212 9238
= 9186 9237
= 9136 1
imp 9241 9168
spec 110 9186 1634
spec 9242 9237 9243
= 1 9215
addS 639 112
law 9246
refl 9237
law 9248
subst 9245 9237 9186 9247 9249
mp 9240 9244 9250
mp 9224 9239 9251
+ 5032 1
= 9253 5032
imp 9254 89
all 9255
imp 9256 89
+ 5881 1
= 9258 5881
imp 9259 89
all 9260
imp 9261 89
+ 5881 5
= 9230 9263
imp 9264 89
all 9265
imp 9266 89
imp 1671 9267
imp 9262 9268
+ 9171 1
= 9270 9171
imp 9271 89
all 9272
imp 9273 89
+ 9171 17
+ 9275 1
+ 9171 5
= 9276 9277
imp 9278 89
all 9279
imp 9280 89
imp 108 9281
imp 9274 9282
all 9283
+ 7202 1
= 9285 112
imp 9286 89
all 9287
imp 9288 89
+ 7202 17
+ 9290 1
= 9291 135
imp 9292 89
all 9293
imp 9294 89
imp 108 9295
imp 9289 9296
all 9297
all 9298
spec 144 639 1634
spec 9299 639 9300
spec 9284 369 9301
spec 9269 632 9302
spec 92 639 1634
mp 9257 9303 9304
mp 638 9305 1634
mp 9220 9252 9306
mp 9199 9214 9307
+ 946 1
= 9309 8961
imp 9310 89
all 9311
imp 9312 89
= 9191 946
imp 9314 89
all 9315
imp 9316 89
= 9205 6360
imp 9318 89
all 9319
imp 9320 89
= 6361 5
imp 9322 89
all 9323
imp 9324 89
imp 9325 9209
imp 9321 9326
+ 9171 1050
+ 9328 1
= 9329 17
imp 9330 89
all 9331
imp 9332 89
= 9329 5
imp 9334 89
all 9335
imp 9336 89
imp 108 9337
imp 9333 9338
all 9339
spec 125 9212 1634
spec 9340 642 9341
spec 9327 643 9342
* 634 168
+ 9344 1
= 9345 946
imp 9346 89
all 9347
imp 9348 89
= 9191 9344
imp 9350 89
all 9351
imp 9352 89
* 844 369
= 9205 9354
imp 9355 89
all 9356
imp 9357 89
+ 9354 1
= 9359 5
imp 9360 89
all 9361
imp 9362 89
imp 9363 9209
imp 9358 9364
* 632 6
spec 9340 9366 9341
spec 9365 642 9367
= 9212 9366
= 9190 1
imp 9370 9209
spec 110 9212 1634
spec 9371 9366 9372
= 1 9344
mulS 632 5
law 9375
refl 9366
law 9377
subst 9374 9366 9212 9376 9378
mp 9369 9373 9379
mp 9353 9368 9380
= 9359 1148
imp 9382 89
all 9383
imp 9384 89
imp 5713 9385
imp 5880 9386
= 1051 1050
imp 9388 89
all 9389
imp 9390 89
= 6374 1830
imp 9392 89
all 9393
imp 9394 89
imp 108 9395
imp 9391 9396
all 9397
= 2043 112
imp 9399 89
all 9400
imp 9401 89
* 1250 17
+ 9403 1
= 9404 148
imp 9405 89
all 9406
imp 9407 89
imp 108 9408
imp 9402 9409
all 9410
all 9411
spec 157 632 1634
spec 9412 632 9413
spec 9398 6 9414
spec 9387 1 9415
mp 5876 9416 5915
mp 186 9417 1634
mp 9349 9381 9418
mp 9317 9343 9419
= 643 643
spec 9311 17 1634
mp 9421 9422 9075
intro 9423
mp 9313 9420 9424
mp 9195 9308 9425
mp 9151 9189 9426
= 643 640
= 8961 1
imp 9429 9164
spec 110 643 1634
spec 9430 640 9431
= 1 8944
refl 640
law 9434
subst 9433 640 435 1634 9435
subst 9429 435 640 9436 1634
mp 9428 9432 9437
mp 9147 9427 9438
mp 9141 9142 9439
intro 9440
mp 186 9441 4031
intro 9442
dne 9443
intro 9444
intro 9445
intro 9446
gen 9447
gen 9448
gen 9449
gen 9450
gen 9451
gen 9452
mp 653 9135 9453
intro 9454
imp 2641 89
spec 210 1 1634
spec 209 5 9457
imp 358 350
spec 206 5 1634
spec 9459 1 9460
mp 200 9461 1634
mp 204 9458 9462
imp 2603 121
spec 110 5 1634
spec 9464 1 9465
subst 2641 1 5 1634 2786
mp 104 9466 9467
mp 108 1634 9468
intro 9469
mp 9456 9463 9470
intro 9471
gen 9472
gen 9473
mp 631 9455 9474
intro 9475
+ 5 258
= 9477 127
spec 8339 258 1634
* 5 499
+ 17 9480
= 9481 1
= 25 42
spec 15 5 1634
spec 9483 258 9484
subst 9482 259 127 8910 9485
mp 9478 9479 9486
intro 9487
mp 8341 1634 9488
intro 9489
gen 9490
mp 262 8905 9491
intro 9492
dne 9493
intro 9494
gen 9495
gen 9496
gen 9497
gen 9498
mp 628 9476 9499
intro 9500
= 7 127
imp 9502 89
all 9503
imp 9504 89
* 6 435
s 9506
* 9507 1
* 8181 17
s 9509
= 9508 9510
imp 9511 89
all 9512
imp 9513 89
imp 9505 9514
all 9515
imp 9516 89
all 9517
imp 204 439
imp 315 9519
all 9520
* 6 583
s 9522
* 9523 1
* 6798 17
s 9525
= 9524 9526
imp 9527 89
all 9528
imp 9529 89
imp 494 9530
all 9531
imp 9532 89
all 9533
imp 9534 89
imp 9521 9535
imp 430 9536
spec 513 17 1634
spec 9537 5 9538
mp 564 9539 1634
mp 571 9540 1634
+ 8186 112
= 5 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 8768 9547
imp 9548 89
imp 770 7841
imp 754 9550
all 9551
all 9552
imp 9553 89
imp 9549 9554
imp 9555 89
imp 9556 89
all 9557
imp 9558 89
s 8907
* 498 435
+ 9561 17
* 9560 9562
+ 435 9563
= 9564 533
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 531 9569
imp 9570 89
* 8212 112
s 9572
* 8211 590
+ 9574 127
* 9573 9575
+ 590 9576
= 9577 592
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
imp 589 9582
imp 9583 89
imp 599 9584
imp 582 9585
all 9586
all 9587
imp 9588 89
imp 9571 9589
imp 9590 89
s 388
* 252 127
+ 9593 5
* 9592 9594
+ 127 9595
spec 9557 9596 1634
= 25 498
imp 9598 89
all 9599
imp 9600 89
imp 121 7029
spec 175 5 1634
spec 9602 252 9603
= 128 498
imp 9605 89
all 9606
imp 9607 89
= 25 127
imp 9609 89
all 9610
imp 9611 89
= 113 435
imp 9613 89
all 9614
imp 9615 89
imp 1813 121
imp 9616 9617
= 128 17
imp 9619 89
all 9620
imp 9621 89
imp 108 706
imp 9622 9623
all 9624
spec 125 5 1634
spec 9625 112 9626
spec 9618 252 9627
mp 9612 9628 1634
+ 1647 1
= 9630 498
imp 9631 89
all 9632
imp 9633 89
= 128 1647
imp 9635 89
all 9636
imp 9637 89
= 1809 1746
imp 9639 89
all 9640
imp 9641 89
+ 1746 1
= 9643 5
imp 9644 89
all 9645
imp 9646 89
imp 9647 1813
imp 9642 9648
= 1058 17
imp 9650 89
all 9651
imp 9652 89
imp 108 7631
imp 9653 9654
all 9655
spec 125 112 1634
spec 9656 1636 9657
spec 9649 252 9658
= 112 1636
imp 2952 1813
spec 110 112 1634
spec 9661 1636 9662
= 1 1647
spec 56 112 1634
refl 1636
law 9666
subst 9664 1636 112 9665 9667
mp 9660 9663 9668
mp 9638 9659 9669
= 128 127
imp 9671 89
all 9672
imp 9673 89
= 9643 639
imp 9675 89
all 9676
imp 9677 89
imp 1813 9678
imp 5207 9679
= 302 634
imp 9681 89
all 9682
imp 9683 89
+ 1675 1
= 9685 946
imp 9686 89
all 9687
imp 9688 89
imp 108 9689
imp 9684 9690
all 9691
= 9685 148
imp 9693 89
all 9694
imp 9695 89
imp 108 9696
imp 564 9697
all 9698
all 9699
spec 157 51 1634
spec 9700 168 9701
spec 9692 112 9702
spec 9680 112 9703
mp 5203 9704 5216
spec 92 112 1634
mp 9674 9705 9706
mp 9634 9670 9707
mp 9608 9629 9708
mp 9601 9604 9709
mp 531 1634 9710
* 1 9594
+ 9712 127
* 9713 253
+ 9714 5
= 9596 9715
spec 9566 9713 1634
s 541
* 9718 9562
+ 435 9719
* 1 9562
+ 9721 435
* 9722 499
+ 9723 17
= 9720 9724
s 8769
* 8180 583
+ 9727 5
* 9726 9728
+ 583 9729
* 1 9728
+ 9731 583
* 9732 8181
+ 9733 5
= 9730 9734
all 9735
s 8792
* 8211 17
+ 9738 5
* 9737 9739
+ 17 9740
* 1 9739
+ 9742 17
* 9743 8212
+ 9744 5
= 9741 9745
all 9746
all 9747
spec 526 252 1634
spec 9748 127 9749
spec 9736 5 9750
spec 9725 1 9751
mp 9716 9717 9752
intro 9753
mp 9568 9711 9754
intro 9755
mp 9571 1634 9756
= 8847 9576
imp 9758 89
all 9759
imp 9760 89
* 7362 1
= 9762 5
imp 9763 89
all 9764
imp 9765 89
+ 761 5
= 9767 7399
imp 9768 89
all 9769
imp 9770 89
imp 9771 89
imp 7398 9772
imp 9773 89
imp 9766 9774
imp 7406 9775
+ 9727 112
* 9510 9777
= 169 7408
imp 9779 89
all 9780
imp 9781 89
+ 7413 17
= 794 9783
imp 9784 89
all 9785
imp 9786 89
imp 9787 89
imp 9782 9788
imp 9789 89
* 7408 1
= 9791 5
imp 9792 89
all 9793
imp 9794 89
+ 794 5
= 9796 9783
imp 9797 89
all 9798
imp 9799 89
imp 9800 89
imp 9782 9801
imp 9802 89
imp 9795 9803
imp 9790 9804
all 9805
= 169 7957
imp 9807 89
all 9808
imp 9809 89
+ 7962 17
= 1064 9811
imp 9812 89
all 9813
imp 9814 89
imp 9815 89
imp 9810 9816
imp 9817 89
* 7957 1
= 9819 5
imp 9820 89
all 9821
imp 9822 89
+ 1064 5
= 9824 9811
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9810 9829
imp 9830 89
imp 9823 9831
imp 9818 9832
all 9833
all 9834
= 1207 533
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 531 9840
imp 9841 89
+ 1207 5
= 9843 533
imp 9844 89
all 9845
imp 9846 89
imp 9847 89
imp 531 9848
imp 9849 89
imp 545 9850
imp 9842 9851
all 9852
all 9853
all 9854
spec 559 583 1634
spec 9855 435 9856
spec 9835 5 9857
spec 9806 1 9858
spec 9776 9778 9859
mp 599 9860 1634
= 8847 9573
imp 9862 89
all 9863
imp 9864 89
* 844 590
s 9866
* 9867 127
s 9868
= 9762 9869
imp 9870 89
all 9871
imp 9872 89
* 9869 5
= 9762 9874
imp 9875 89
all 9876
imp 9877 89
imp 9873 9878
= 9791 17
imp 9880 89
all 9881
imp 9882 89
= 9791 69
imp 9884 89
all 9885
imp 9886 89
imp 9883 9887
all 9888
spec 335 9507 1634
spec 9889 9510 9890
spec 9879 9777 9891
= 7 583
imp 9893 89
all 9894
imp 9895 89
* 6 590
s 9897
* 9898 1
= 9899 9869
imp 9900 89
all 9901
imp 9902 89
imp 9896 9903
spec 9904 5 1634
mp 582 9905 1634
mp 9865 9892 9906
mp 9761 9861 9907
intro 9908
intro 9909
gen 9910
gen 9911
mp 9588 9757 9912
intro 9913
mp 9591 9597 9914
intro 9915
mp 9559 1634 9916
intro 9917
gen 9918
mp 9518 9541 9919
intro 9920
dne 9921
intro 9922
intro 9923
intro 9924
gen 9925
gen 9926
gen 9927
gen 9928
mp 623 9501 9929
intro 9930
mp 531 1634 1634
intro 9932
intro 9933
mp 539 1634 9934
intro 9935
dne 9936
mp 531 1634 9937
mp 537 1634 1634
intro 9939
intro 9940
mp 539 1634 9941
intro 9942
dne 9943
+ 583 17
= 9945 9542
imp 9946 89
all 9947
imp 9948 89
= 8769 17
imp 9950 89
all 9951
+ 8217 127
= 1538 9953
imp 9954 89
all 9955
imp 9956 89
* 8 8181
+ 9958 112
= 9945 9959
spec 9955 8 1634
* 18 8212
+ 9962 127
= 1689 9963
* 5 8181
+ 9965 112
subst 4350 583 9966 1634 4459
* 17 8212
+ 9968 127
+ 9969 1
= 9970 9963
* 8212 5
= 1 9972
refl 8769
law 9974
subst 9973 8769 17 1634 9975
subst 4064 17 8769 9976 4066
+ 9969 9972
= 9978 1
* 127 435
* 1 9980
* 5 9980
+ 2978 112
+ 9982 9983
+ 5 9984
+ 4461 9985
+ 9981 9986
+ 1 9987
= 1 9963
= 9963 1
+ 9982 2978
+ 5 9991
+ 4461 9992
+ 9981 9993
+ 1 9994
+ 9995 112
* 435 583
* 5 9997
* 17 9997
+ 9999 2980
+ 17 10000
+ 3880 10001
+ 9998 10002
+ 5 10003
+ 10004 127
= 10005 1
+ 9994 112
+ 1 10007
+ 10003 127
+ 5 10009
= 10010 8
= 10009 1
+ 9993 112
+ 9981 10013
+ 10002 127
+ 9998 10015
+ 9998 1
= 10016 10017
= 10015 1
+ 9992 112
+ 4461 10020
+ 10001 127
+ 3880 10022
+ 3880 1
= 10023 10024
= 10022 1
+ 9991 112
+ 5 10027
+ 10000 127
+ 17 10029
= 10030 25
+ 10000 1
+ 2980 1
+ 9999 10033
= 10032 10034
* 583 590
* 112 10036
+ 10037 5
+ 10038 1
+ 10037 8
= 10039 10040
all 10041
spec 23 9982 1634
spec 10042 2978 10043
spec 10035 112 10044
refl 10028
law 10046
subst 10031 10027 9984 10045 10047
+ 10001 1
+ 17 10032
= 10049 10050
+ 112 8
= 159 10052
all 10053
spec 23 5 1634
spec 10054 9991 10055
spec 10051 112 10056
subst 10026 10028 9985 10048 10057
refl 10021
law 10059
subst 10025 10020 9985 10058 10060
+ 10002 1
+ 3880 10049
= 10062 10063
+ 3882 5
+ 10065 1
+ 3882 8
= 10066 10067
all 10068
spec 23 4461 1634
spec 10069 9992 10070
spec 10064 112 10071
subst 10019 10021 9986 10061 10072
refl 10014
law 10074
subst 10018 10013 9986 10073 10075
+ 10003 1
+ 9998 10062
= 10077 10078
* 17 10036
+ 10080 5
+ 10081 1
+ 10080 8
= 10082 10083
all 10084
spec 23 9981 1634
spec 10085 9993 10086
spec 10079 112 10087
subst 10012 10014 9987 10076 10088
refl 10008
law 10090
subst 10011 10007 9987 10089 10091
+ 10004 1
+ 5 10077
= 10093 10094
spec 23 1 1634
spec 22 9994 10096
spec 10095 112 10097
subst 10006 10008 9988 10092 10098
= 9963 4666
= 9962 1
+ 9980 435
+ 51 10102
* 13 10103
+ 5 17
+ 9997 583
+ 51 10106
* 10105 10107
= 10108 1
+ 9981 4461
+ 1 10110
+ 10111 9992
+ 9998 3880
+ 5 10113
+ 10114 10001
= 10115 1
+ 10110 9992
+ 1 10117
+ 10113 10001
+ 5 10119
= 10120 8
+ 10113 1
+ 9998 10024
= 10122 10123
spec 10085 4461 10086
spec 10124 9992 10125
refl 10118
law 10127
subst 10121 10117 9994 10126 10128
+ 10114 1
+ 5 10122
= 10130 10131
spec 22 10110 10096
spec 10132 9992 10133
subst 10116 10118 9995 10129 10134
* 1 10103
* 5 10103
+ 10136 10137
* 5 10107
* 17 10107
+ 10139 10140
= 10141 1
+ 10111 10137
+ 10114 10140
= 10144 10130
= 10140 1
* 5 51
* 5 10102
+ 10147 10148
* 17 51
* 17 10106
+ 10150 10151
= 10152 1
+ 5 10148
+ 17 10151
= 10155 25
+ 9997 1
* 17 10157
+ 9999 70
= 10158 10159
* 112 8
+ 148 324
= 10161 10162
all 10163
spec 74 5 1634
spec 10164 9980 10165
spec 10160 435 10166
refl 10154
law 10168
subst 10156 10148 9991 10167 10169
+ 1 10151
= 10152 10171
spec 53 5 1634
refl 10149
law 10174
subst 10172 10147 5 10173 10175
subst 10153 10154 9992 10170 10176
* 17 302
+ 10150 70
= 10178 10179
spec 10164 51 10165
spec 10180 10102 10181
subst 10146 10149 9992 10177 10182
refl 10143
law 10184
subst 10145 10137 9992 10183 10185
+ 1 10140
= 10141 10187
= 10139 1
* 1 10102
+ 52 10190
* 5 10106
+ 10147 10192
= 10193 1
+ 1 10190
+ 5 10192
= 10196 8
* 5 10157
+ 9998 59
= 10198 10199
spec 74 1 1634
spec 73 9980 10201
spec 10200 435 10202
refl 10195
law 10204
subst 10197 10190 10110 10203 10205
+ 1 10192
= 10193 10207
spec 53 1 1634
refl 10191
law 10210
subst 10208 52 1 10209 10211
subst 10194 10195 10111 10206 10212
* 5 302
+ 10147 59
= 10214 10215
spec 73 51 10201
spec 10216 10102 10217
subst 10189 10191 10111 10213 10218
refl 10138
law 10220
subst 10188 10136 10111 10219 10221
subst 10142 10143 10112 10186 10222
* 10105 1
+ 59 70
= 10224 10225
spec 80 1 1634
spec 79 5 10227
spec 10226 10103 10228
subst 10109 10138 10112 10223 10229
subst 10109 10112 9995 10135 10230
* 13 8181
* 10105 8212
= 10233 10224
= 8212 1
+ 10102 51
+ 10106 51
= 10237 1
+ 51 435
+ 9980 10239
+ 9997 302
+ 51 10157
= 10241 10242
+ 10036 8
+ 10036 1
+ 5 10245
= 10244 10246
all 10247
spec 34 9980 1634
spec 10248 51 10249
spec 10243 435 10250
+ 435 51
+ 9980 10252
+ 583 51
+ 9997 10254
= 10255 10157
+ 1 583
= 1058 10257
spec 15 435 1634
spec 10258 51 10259
refl 10253
law 10261
subst 10256 10252 10239 10260 10262
+ 10106 1
+ 9997 1058
= 10264 10265
+ 10036 5
+ 10267 1
= 10268 10244
all 10269
spec 23 9980 1634
spec 10270 435 10271
spec 10266 51 10272
subst 10238 10253 10240 10263 10273
subst 10238 10240 10103 10251 10274
s 10102
= 1 10237
+ 10102 0
s 10278
+ 10106 0
s 10280
= 10281 193
add0 10102
law 10283
refl 10279
law 10285
subst 10282 10278 10102 10284 10286
addS 10102 0
law 10288
subst 10238 10279 10276 10287 10289
refl 10236
law 10291
subst 10277 10236 10276 10290 10292
= 8212 193
= 8211 1
* 6283 435
* 10239 583
= 10297 1
+ 435 9980
spec 10258 9980 10259
+ 1746 9980
* 51 583
+ 10302 9997
+ 1 9997
= 10303 10304
spec 56 435 1634
refl 10301
law 10307
subst 10305 1746 435 10306 10308
* 10239 1
* 435 1
+ 55 10311
= 10310 10312
spec 6309 127 6310
spec 10313 435 10314
subst 10298 10301 10299 10309 10315
subst 10298 10299 10102 10300 10316
= 8211 2971
= 634 1
= 1809 4671
spec 15 127 1634
spec 10320 51 10321
= 1 10252
= 10252 1
+ 435 0
s 10325
= 10326 193
add0 127
law 10328
refl 6323
law 10330
subst 10327 6322 127 10329 10331
addS 127 0
law 10333
subst 10324 6323 632 10332 10334
refl 6319
law 10336
subst 10323 6319 632 10335 10337
subst 10319 6319 6283 10322 10338
refl 8180
law 10340
subst 10318 632 6283 10339 10341
subst 10295 10296 10102 10317 10342
refl 8181
law 10344
subst 10294 8180 10102 10343 10345
subst 10235 10276 10236 10293 10346
subst 10235 10236 10103 10275 10347
refl 10232
law 10349
subst 10234 8181 10103 10348 10350
= 9962 8217
spec 9483 1 9484
refl 9958
law 10354
subst 10352 8 13 10353 10355
subst 10101 10232 10104 10351 10356
subst 10101 10104 9995 10231 10357
refl 9959
law 10359
subst 10100 9958 9995 10358 10360
subst 9990 9996 9988 10099 10361
subst 9989 9959 9988 10362 10360
+ 9985 10111
+ 2980 127
+ 9999 10365
+ 17 10366
+ 10367 10114
= 10368 1
+ 4461 9984
+ 9981 10370
+ 1 10371
+ 5 10372
+ 3880 10366
+ 9998 10374
+ 5 10375
+ 17 10376
= 10377 1
+ 5 10371
+ 1 10379
+ 17 10375
+ 5 10381
= 10382 8
= 10381 1
+ 5 10370
+ 9981 10385
+ 17 10374
+ 9998 10387
= 10388 10017
+ 17 10024
+ 3880 25
= 10390 10391
+ 5 113
= 10052 10393
all 10394
spec 34 5 1634
spec 10395 4461 10396
spec 10392 9984 10397
refl 10386
law 10399
subst 10389 10385 9986 10398 10400
+ 17 10017
+ 9998 25
= 10402 10403
spec 10395 9981 10396
spec 10404 10370 10405
subst 10384 10386 9987 10401 10406
refl 10380
law 10408
subst 10383 10379 9987 10407 10409
spec 10395 1 10396
spec 32 10371 10411
subst 10378 10380 9988 10410 10412
+ 9984 10111
+ 5 10414
+ 10366 10114
+ 17 10416
= 10417 25
= 10416 1
+ 4461 9983
+ 9981 10420
+ 1 10421
+ 9982 10422
+ 3880 10365
+ 9998 10424
+ 5 10425
+ 9999 10426
= 10427 1
+ 9982 10421
+ 1 10429
+ 9999 10425
+ 5 10431
= 10432 8
= 10431 1
+ 9982 10420
+ 9981 10435
+ 9999 10424
+ 9998 10437
= 10438 10017
+ 9999 10024
+ 9999 1
+ 3880 10441
= 10440 10442
+ 10037 1
+ 5 10444
= 10040 10445
all 10446
spec 34 9982 1634
spec 10447 4461 10448
spec 10443 9983 10449
refl 10436
law 10451
subst 10439 10435 10370 10450 10452
+ 9999 10017
+ 9998 10441
= 10454 10455
spec 10447 9981 10448
spec 10456 10420 10457
subst 10434 10436 10371 10453 10458
refl 10430
law 10460
subst 10433 10429 10371 10459 10461
+ 9999 8
+ 5 10441
= 10463 10464
spec 10447 1 10448
spec 10465 10421 10466
subst 10428 10430 10372 10462 10467
+ 9983 10111
+ 9982 10469
+ 10365 10114
+ 9999 10471
= 10472 10441
= 10471 1
+ 4461 112
+ 9981 10475
+ 1 10476
+ 2978 10477
+ 3880 127
+ 9998 10479
+ 5 10480
+ 2980 10481
= 10482 1
+ 2978 10476
+ 1 10484
+ 2980 10480
+ 5 10486
= 10487 8
= 10486 1
+ 2978 10475
+ 9981 10490
+ 2980 10479
+ 9998 10492
= 10493 10017
+ 2980 10024
+ 3880 10033
= 10495 10496
* 112 590
+ 10498 8
+ 10498 1
+ 5 10500
= 10499 10501
all 10502
spec 34 2978 1634
spec 10503 4461 10504
spec 10497 112 10505
refl 10491
law 10507
subst 10494 10490 10420 10506 10508
+ 2980 10017
+ 9998 10033
= 10510 10511
spec 10503 9981 10504
spec 10512 10475 10513
subst 10489 10491 10421 10509 10514
refl 10485
law 10516
subst 10488 10484 10421 10515 10517
+ 2980 8
+ 5 10033
= 10519 10520
spec 10503 1 10504
spec 10521 10476 10522
subst 10483 10485 10422 10518 10523
+ 112 10111
+ 2978 10525
+ 127 10114
+ 2980 10527
= 10528 10033
= 10527 1
+ 112 10110
+ 1 10531
+ 127 10113
+ 5 10533
= 10534 8
= 10533 1
+ 112 4461
+ 9981 10537
+ 127 3880
+ 9998 10539
= 10540 10017
spec 6316 4461 6317
refl 10538
law 10543
subst 10541 10537 10475 10542 10544
+ 127 10017
+ 9998 128
= 10546 10547
+ 435 8
+ 5 1809
= 10549 10550
all 10551
spec 34 112 1634
spec 10552 9981 10553
spec 10548 4461 10554
subst 10536 10538 10476 10545 10555
refl 10532
law 10557
subst 10535 10531 10476 10556 10558
+ 127 8
+ 5 128
= 10560 10561
spec 10552 1 10553
spec 10562 10110 10563
subst 10530 10532 10477 10559 10564
refl 10526
law 10566
subst 10529 10525 10477 10565 10567
+ 10365 1
+ 2980 128
= 10569 10570
+ 10498 5
+ 10572 1
= 10573 10499
all 10574
spec 23 2978 1634
spec 10575 112 10576
spec 10571 10111 10577
subst 10474 10526 10478 10568 10578
subst 10474 10478 10422 10524 10579
refl 10470
law 10581
subst 10473 10469 10422 10580 10582
+ 10366 1
+ 9999 10569
= 10584 10585
spec 10042 9983 10043
spec 10586 10111 10587
subst 10419 10470 10423 10583 10588
subst 10419 10423 10372 10468 10589
refl 10415
law 10591
subst 10418 10414 10372 10590 10592
+ 10367 1
+ 17 10584
= 10594 10595
spec 10054 9984 10055
spec 10596 10111 10597
subst 10369 10415 10373 10593 10598
subst 10369 10373 9988 10413 10599
+ 9985 8769
+ 10367 9972
= 10602 10594
= 9972 1
* 10103 1
* 10107 5
= 10606 1
* 10102 1
+ 55 10608
* 10106 5
+ 233 10610
= 10611 1
+ 1 10608
+ 5 10610
= 10614 8
= 10610 1
* 9980 1
+ 10617 10311
* 9997 5
+ 10619 3888
= 10620 1
+ 9981 10311
+ 9998 3888
= 10623 10017
spec 2972 1 2973
refl 10622
law 10626
subst 10624 10311 4461 10625 10627
+ 1 3888
= 10620 10629
= 10619 1
* 127 4461
* 435 3880
= 10633 1
* 6141 435
* 2978 1
* 5 10311
= 10636 10637
spec 86 1 1634
spec 85 127 10639
spec 10638 435 10640
* 2639 435
* 2991 583
= 10643 2971
= 10311 4461
spec 66 127 1634
spec 10645 1 10646
refl 10642
law 10648
subst 10644 2639 6141 10647 10649
= 1 10643
* 2991 1
* 435 59
= 10652 10653
* 3888 1
* 583 59
= 10655 10656
all 10657
spec 86 127 1634
spec 10658 1 10659
spec 10654 435 10660
subst 10651 10642 10632 10661 10649
subst 10634 10642 10635 10650 10662
subst 10634 10635 9981 10641 10663
* 127 10311
* 435 3888
= 10666 10311
refl 10665
law 10668
subst 10667 10311 4461 10625 10669
* 9997 1
* 435 2944
= 10671 10672
spec 10658 435 10659
spec 10673 1 10674
subst 10631 10665 10632 10670 10675
subst 10631 10632 9981 10664 10676
refl 10618
law 10678
subst 10630 10617 9981 10677 10679
subst 10621 10622 10110 10628 10680
* 10106 1
+ 10671 2944
= 10682 10683
* 10267 1
* 10036 1
+ 10686 59
= 10685 10687
all 10688
spec 80 9980 1634
spec 10689 435 10690
spec 10684 1 10691
subst 10616 10618 10110 10681 10692
refl 10613
law 10694
subst 10615 10608 10110 10693 10695
+ 1 10610
= 10611 10697
spec 56 1 1634
refl 10609
law 10700
subst 10698 55 1 10699 10701
subst 10612 10613 10111 10696 10702
* 10107 1
+ 55 10682
= 10704 10705
spec 6309 10102 6310
spec 10706 1 10707
subst 10607 10609 10111 10703 10708
= 9972 64
subst 10710 8181 10103 10348 9975
subst 10604 10605 10111 10709 10711
refl 10601
law 10713
subst 10603 8769 10111 10712 10714
+ 1 9972
= 9978 10716
= 9969 1
= 9969 4666
= 9968 1
= 9968 70
refl 9965
law 10722
subst 10721 8181 10103 10348 10723
subst 10720 10137 9992 10183 10724
refl 9966
law 10726
subst 10719 9965 9992 10725 10727
subst 10718 10020 9985 10058 10728
+ 9966 8769
refl 10730
law 10731
subst 10717 9966 9985 10729 10732
subst 9979 10601 10364 10715 10733
subst 9979 10364 9988 10600 10734
subst 9979 9988 9959 10363 10735
subst 9971 8769 17 9977 10736
subst 9964 9966 583 9967 10737
mp 9960 9961 10738
intro 10739
mp 9957 1634 10740
intro 10741
gen 10742
mp 9952 1634 10743
intro 10744
dne 10745
mp 9949 1634 10746
intro 10747
gen 10748
mp 536 9944 10749
intro 10750
dne 10751
mp 550 9938 10752
intro 10753
intro 10754
intro 10755
gen 10756
gen 10757
gen 10758
gen 10759
gen 10760
mp 560 9931 10761
intro 10762
+ 2553 17
* 737 10764
+ 112 10765
= 10766 1
* 1 1724
* 1 2963
* 112 112
* 17 10770
* 1 10771
+ 17 2963
+ 5 10773
+ 10772 10774
+ 10769 10775
+ 10768 10776
+ 64 10777
* 5 10764
+ 10779 112
* 10780 632
+ 10781 17
= 1 10782
= 10782 1
+ 10772 10773
+ 10769 10785
+ 10768 10786
+ 64 10787
+ 10788 5
* 5 1734
* 112 127
* 5 10791
* 127 127
* 112 10793
* 5 10794
+ 112 10791
+ 10795 10796
+ 10792 10797
+ 10790 10798
+ 2961 10799
+ 10800 17
= 10801 1
+ 10787 5
+ 64 10803
+ 10799 17
+ 2961 10805
+ 2961 1
= 10806 10807
= 10805 1
+ 10786 5
+ 10768 10810
+ 10798 17
+ 10790 10812
+ 10790 1
= 10813 10814
= 10812 1
+ 10785 5
+ 10769 10817
+ 10797 17
+ 10792 10819
+ 10792 1
= 10820 10821
= 10819 1
+ 10773 5
+ 10772 10824
+ 10796 17
+ 10795 10826
+ 10795 1
= 10827 10828
= 10826 1
+ 5 2963
+ 17 10831
+ 112 25
+ 17 113
= 10833 10834
all 10562
spec 34 17 1634
spec 10836 5 10837
spec 10835 2963 10838
+ 2963 5
+ 17 10840
+ 10791 17
+ 112 10842
= 10843 113
+ 10791 1
+ 1 10791
= 10845 10846
spec 15 2963 1634
spec 10847 5 10848
refl 10841
law 10850
subst 10844 10840 10831 10849 10851
+ 10796 1
+ 112 10845
= 10853 10854
+ 7699 1
= 10856 10560
all 10857
spec 23 17 1634
spec 10858 2963 10859
spec 10855 5 10860
subst 10830 10841 10832 10852 10861
subst 10830 10832 10774 10839 10862
refl 10825
law 10864
subst 10829 10824 10774 10863 10865
+ 10797 1
+ 10795 10853
= 10867 10868
* 435 435
* 127 10870
* 17 10871
+ 10872 5
+ 10873 1
+ 10872 8
= 10874 10875
all 10876
spec 23 10772 1634
spec 10877 10773 10878
spec 10869 5 10879
subst 10823 10825 10775 10866 10880
refl 10818
law 10882
subst 10822 10817 10775 10881 10883
+ 10798 1
+ 10792 10867
= 10885 10886
* 17 9980
+ 10888 5
+ 10889 1
+ 10888 8
= 10890 10891
all 10892
spec 23 10769 1634
spec 10893 10785 10894
spec 10887 5 10895
subst 10816 10818 10776 10884 10896
refl 10811
law 10898
subst 10815 10810 10776 10897 10899
+ 10799 1
+ 10790 10885
= 10901 10902
* 112 435
* 17 10904
+ 10905 5
+ 10906 1
+ 10905 8
= 10907 10908
all 10909
spec 23 10768 1634
spec 10910 10786 10911
spec 10903 5 10912
subst 10809 10811 10777 10900 10913
refl 10804
law 10915
subst 10808 10803 10777 10914 10916
+ 10800 1
+ 2961 10901
= 10918 10919
+ 10840 1
+ 2963 8
= 10921 10922
all 10923
spec 23 64 1634
spec 10924 10787 10925
spec 10920 5 10926
subst 10802 10804 10778 10917 10927
= 10782 42
= 10781 1
+ 10769 17
+ 64 10931
* 10932 6281
+ 10792 112
+ 2961 10934
* 10935 6283
= 10936 1
+ 64 10768
+ 10938 10786
+ 2961 10790
+ 10940 1
+ 2961 10814
= 10941 10942
spec 10924 10768 10925
spec 10943 10786 10944
* 64 6281
* 10931 6281
+ 10946 10947
* 2961 6283
* 10934 6283
+ 10949 10950
= 10951 1
+ 10938 10947
+ 10940 10950
= 10954 10941
= 10950 1
+ 10769 10772
+ 10957 10773
+ 10792 10795
+ 10959 1
+ 10792 10828
= 10960 10961
spec 10893 10772 10894
spec 10962 10773 10963
* 10769 6281
* 17 6281
+ 10965 10966
* 10792 6283
* 112 6283
+ 10968 10969
= 10970 1
+ 10957 10966
+ 10959 10969
= 10973 10960
= 10969 1
+ 10150 2963
* 112 51
+ 10977 10791
= 10978 10846
spec 53 17 1634
refl 10976
law 10981
subst 10979 10150 17 10980 10982
* 112 302
+ 10977 324
= 10984 10985
* 127 8
+ 5466 2639
= 10987 10988
all 10989
spec 74 17 1634
spec 10990 51 10991
spec 10986 112 10992
subst 10975 10976 10773 10983 10993
refl 10972
law 10995
subst 10974 10966 10773 10994 10996
+ 1 10969
= 10970 10998
= 10968 1
* 10769 51
* 10769 112
+ 11001 11002
* 10792 51
* 10792 127
+ 11004 11005
= 11006 1
+ 10769 11002
+ 10792 11005
= 11009 10821
= 11005 1
* 2963 112
* 1 11012
* 10791 127
* 5 11014
= 11015 59
* 10791 1
* 112 2639
= 11017 11018
* 5466 1
* 127 59
= 11020 11021
all 11022
spec 86 17 1634
spec 11023 112 11024
spec 11019 112 11025
refl 11013
law 11027
subst 11016 11012 10771 11026 11028
* 10792 1
* 5 11017
= 11030 11031
spec 85 2963 10639
spec 11032 112 11033
subst 11011 11013 10772 11029 11034
refl 11008
law 11036
subst 11010 11002 10772 11035 11037
+ 1 11005
= 11006 11039
spec 53 10769 1634
refl 11003
law 11042
subst 11040 11001 10769 11041 11043
subst 11007 11008 10957 11038 11044
* 10792 302
+ 11004 11030
= 11046 11047
* 10888 8
* 10888 5
* 10888 1
+ 11050 11051
= 11049 11052
all 11053
spec 74 10769 1634
spec 11054 51 11055
spec 11048 112 11056
subst 11000 11003 10957 11045 11057
refl 10967
law 11059
subst 10999 10965 10957 11058 11060
subst 10971 10972 10958 10997 11061
* 10934 1
+ 11030 324
= 11063 11064
* 10889 1
+ 11051 59
= 11066 11067
all 11068
spec 80 10769 1634
spec 11069 17 11070
spec 11065 6281 11071
subst 10956 10967 10958 11062 11072
subst 10956 10958 10786 10964 11073
refl 10953
law 11075
subst 10955 10947 10786 11074 11076
+ 1 10950
= 10951 11078
= 10949 1
* 64 51
* 64 112
+ 11081 11082
* 2961 51
* 2961 127
+ 11084 11085
= 11086 1
+ 64 11082
+ 2961 11085
= 11089 10807
* 2961 1
* 5 70
= 11091 11092
spec 85 5 10639
spec 11093 112 11094
refl 11088
law 11096
subst 11090 11082 10768 11095 11097
+ 1 11085
= 11086 11099
spec 53 64 1634
refl 11083
law 11102
subst 11100 11081 64 11101 11103
subst 11087 11088 10938 11098 11104
* 2961 302
+ 11084 11091
= 11106 11107
* 2963 8
* 2963 5
+ 11110 3027
= 11109 11111
all 11112
spec 74 64 1634
spec 11113 51 11114
spec 11108 112 11115
subst 11080 11083 10938 11105 11116
refl 10948
law 11118
subst 11079 10946 10938 11117 11119
subst 10952 10953 10939 11077 11120
* 10935 1
+ 11091 11063
= 11122 11123
* 10840 1
+ 3027 59
= 11125 11126
all 11127
spec 80 64 1634
spec 11128 10931 11129
spec 11124 6281 11130
subst 10937 10948 10939 11121 11131
subst 10937 10939 10788 10945 11132
* 10932 369
* 10935 632
= 11135 11122
refl 11134
law 11137
subst 11136 369 6281 6336 11138
* 1 632
= 10781 11140
= 10780 1
+ 64 10769
+ 11143 17
+ 2961 10792
+ 11145 1
+ 2961 10821
= 11146 11147
spec 10924 10769 10925
spec 11148 17 11149
= 10780 1689
= 10779 1
* 1 10831
* 5 25
+ 2961 59
= 11154 11155
spec 73 5 10201
spec 11156 2963 11157
= 10779 59
= 10764 1
= 10764 42
spec 6142 17 6143
refl 516
law 11163
subst 11161 419 2963 11162 11164
subst 11160 10840 10831 10849 11165
refl 519
law 11167
subst 11159 516 10831 11166 11168
subst 11152 11153 11143 11158 11169
refl 520
law 11171
subst 11151 519 11143 11170 11172
subst 11142 11144 10932 11150 11173
refl 521
law 11175
subst 11141 520 10932 11174 11176
subst 10930 11134 10933 11139 11177
subst 10930 10933 10788 11133 11178
refl 522
law 11180
subst 10929 521 10788 11179 11181
subst 10784 10789 10778 10928 11182
subst 10783 522 10778 11183 11181
+ 10772 10831
+ 10769 11185
+ 10768 11186
+ 64 11187
+ 17 11188
+ 17 10791
+ 10795 11190
+ 10792 11191
+ 10790 11192
+ 2961 11193
+ 112 11194
= 11195 1
+ 17 11187
+ 64 11197
+ 112 11193
+ 2961 11199
= 11200 10807
= 11199 1
+ 17 11186
+ 10768 11203
+ 112 11192
+ 10790 11205
= 11206 10814
= 11205 1
+ 17 11185
+ 10769 11209
+ 112 11191
+ 10792 11211
= 11212 10821
= 11211 1
+ 10772 10832
+ 112 11190
+ 10795 11216
= 11217 10828
refl 11215
law 11219
subst 11218 10832 10774 10839 11220
+ 112 10828
+ 10795 113
= 11222 11223
spec 10836 10772 10837
spec 11224 10831 11225
subst 11214 11215 10775 11221 11226
refl 11210
law 11228
subst 11213 11209 10775 11227 11229
+ 112 10821
+ 10792 113
= 11231 11232
spec 10836 10769 10837
spec 11233 11185 11234
subst 11208 11210 10776 11230 11235
refl 11204
law 11237
subst 11207 11203 10776 11236 11238
+ 112 10814
+ 10790 113
= 11240 11241
spec 10836 10768 10837
spec 11242 11186 11243
subst 11202 11204 10777 11239 11244
refl 11198
law 11246
subst 11201 11197 10777 11245 11247
+ 112 10807
+ 2961 113
= 11249 11250
spec 10836 64 10837
spec 11251 11187 11252
subst 11196 11198 10778 11248 11253
= 10766 113
= 10765 1
+ 1 2995
+ 51 11257
* 11258 10831
* 5 127
+ 5 11260
+ 51 11261
* 11262 11190
= 11263 1
+ 10768 10957
+ 64 11265
+ 10831 11266
+ 10790 10959
+ 2961 11268
+ 11190 11269
= 11270 1
+ 10772 2963
+ 10769 11272
+ 10768 11273
+ 64 11274
+ 5 11275
+ 10795 10791
+ 10792 11277
+ 10790 11278
+ 2961 11279
+ 17 11280
= 11281 1
+ 5 11274
+ 64 11283
+ 17 11279
+ 2961 11285
= 11286 10807
= 11285 1
+ 5 11273
+ 10768 11289
+ 17 11278
+ 10790 11291
= 11292 10814
= 11291 1
+ 5 11272
+ 10769 11295
+ 17 11277
+ 10792 11297
= 11298 10821
+ 17 10828
+ 10795 25
= 11300 11301
spec 10395 10772 10396
spec 11302 2963 11303
refl 11296
law 11305
subst 11299 11295 11185 11304 11306
+ 17 10821
+ 10792 25
= 11308 11309
spec 10395 10769 10396
spec 11310 11272 11311
subst 11294 11296 11186 11307 11312
refl 11290
law 11314
subst 11293 11289 11186 11313 11315
+ 17 10814
+ 10790 25
= 11317 11318
spec 10395 10768 10396
spec 11319 11273 11320
subst 11288 11290 11187 11316 11321
refl 11284
law 11323
subst 11287 11283 11187 11322 11324
+ 17 10807
+ 2961 25
= 11326 11327
spec 10395 64 10396
spec 11328 11274 11329
subst 11282 11284 11188 11325 11330
+ 2963 11266
+ 5 11332
+ 10791 11269
+ 17 11334
= 11335 25
= 11334 1
+ 2963 11265
+ 64 11338
+ 10791 11268
+ 2961 11340
= 11341 10807
= 11340 1
+ 2963 10957
+ 10768 11344
+ 10791 10959
+ 10790 11346
= 11347 10814
= 11346 1
+ 2963 10772
+ 10769 11350
+ 10791 10795
+ 10792 11352
= 11353 10821
spec 10847 10772 10848
refl 11351
law 11356
subst 11354 11350 11272 11355 11357
+ 10791 10821
+ 10792 10845
= 11359 11360
+ 9980 8
+ 9980 1
+ 5 11363
= 11362 11364
all 11365
spec 34 2963 1634
spec 11366 10769 11367
spec 11361 10772 11368
subst 11349 11351 11273 11358 11369
refl 11345
law 11371
subst 11348 11344 11273 11370 11372
+ 10791 10814
+ 10790 10845
= 11374 11375
spec 11366 10768 11367
spec 11376 10957 11377
subst 11343 11345 11274 11373 11378
refl 11339
law 11380
subst 11342 11338 11274 11379 11381
+ 10791 10807
+ 2961 10845
= 11383 11384
spec 11366 64 11367
spec 11385 11265 11386
subst 11337 11339 11275 11382 11387
refl 11333
law 11389
subst 11336 11332 11275 11388 11390
+ 11190 1
+ 17 10845
= 11392 11393
spec 10054 2963 10055
spec 11394 11266 11395
subst 11271 11333 11276 11391 11396
subst 11271 11276 11188 11331 11397
* 51 10831
* 11257 10831
+ 11399 11400
* 51 11190
* 11261 11190
+ 11402 11403
= 11404 1
+ 10831 11400
+ 11190 11403
= 11407 11392
= 11403 1
+ 10768 10772
+ 11143 11410
+ 10790 10795
+ 11145 11412
= 11413 1
+ 10769 11410
+ 64 11415
+ 10792 11412
+ 2961 11417
= 11418 10807
+ 10792 10814
+ 10790 10821
= 11420 11421
+ 10888 1
+ 5 11423
= 10891 11424
all 11425
spec 34 10769 1634
spec 11426 10768 11427
spec 11422 10772 11428
refl 11416
law 11430
subst 11419 11415 11265 11429 11431
spec 11148 11410 11149
subst 11414 11416 11266 11432 11433
* 2995 10831
+ 11153 11435
* 5 11190
* 11260 11190
+ 11437 11438
= 11439 1
+ 11143 11435
+ 11145 11438
= 11442 11146
= 11438 1
* 2995 5
* 2995 2963
+ 11445 11446
* 11260 17
* 11260 10791
+ 11448 11449
= 11450 1
+ 10768 11446
+ 10790 11449
= 11453 10814
= 11449 1
* 112 2963
* 1 11456
* 127 10791
* 5 11458
= 11459 59
= 11458 1
* 419 112
* 2553 127
= 11463 6141
refl 11462
law 11465
subst 11464 419 2963 11162 11466
= 1 11463
* 2553 1
* 127 324
= 11469 11470
all 10654
spec 86 112 1634
spec 11472 17 11473
spec 11471 112 11474
subst 11468 11462 11456 11475 11466
subst 11461 11462 11012 11467 11476
subst 11461 11012 10771 11026 11477
refl 11457
law 11479
subst 11460 11456 10771 11478 11480
* 11260 1
* 5 2639
= 11482 11483
spec 85 112 10639
spec 11484 2963 11485
subst 11455 11457 10772 11481 11486
refl 11452
law 11488
subst 11454 11446 10772 11487 11489
+ 1 11449
= 11450 11491
= 11448 1
* 1 148
* 5 146
= 11495 59
refl 11494
law 11497
subst 11496 148 1724 6144 11498
spec 11484 5 11485
subst 11493 11494 10768 11499 11500
refl 11447
law 11502
subst 11492 11445 10768 11501 11503
subst 11451 11452 11410 11490 11504
* 11260 25
+ 11448 11482
= 11506 11507
* 2956 8
* 2956 5
* 2956 1
+ 11510 11511
= 11509 11512
all 11513
spec 74 2995 1634
spec 11514 5 11515
spec 11508 2963 11516
subst 11444 11447 11410 11505 11517
refl 11441
law 11519
subst 11443 11435 11410 11518 11520
+ 1 11438
= 11439 11522
refl 11436
law 11524
subst 11523 11153 11143 11158 11525
subst 11440 11441 11411 11521 11526
* 11261 1
+ 59 11482
= 11528 11529
spec 79 2995 10227
spec 11530 10831 11531
subst 11409 11436 11411 11527 11532
subst 11409 11411 11266 11434 11533
refl 11406
law 11535
subst 11408 11400 11266 11534 11536
+ 1 11403
= 11404 11538
= 11402 1
* 51 2963
+ 233 11541
* 51 10791
+ 1675 11543
= 11544 1
+ 5 11541
+ 17 11543
= 11547 25
spec 56 2963 1634
refl 11546
law 11550
subst 11548 11541 2963 11549 11551
+ 1 11543
= 11544 11553
refl 11542
law 11555
subst 11554 233 5 6297 11556
subst 11545 11546 10831 11552 11557
* 51 25
+ 1675 55
= 11559 11560
* 51 8
+ 233 55
= 11562 11563
all 11564
spec 74 51 1634
spec 11565 5 11566
spec 11561 2963 11567
subst 11540 11542 10831 11558 11568
refl 11401
law 11570
subst 11539 11399 10831 11569 11571
subst 11405 11406 11267 11537 11572
* 11262 1
+ 55 11528
= 11574 11575
spec 6309 11257 6310
spec 11576 10831 11577
subst 11264 11401 11267 11573 11578
subst 11264 11267 11188 11398 11579
* 11258 516
* 11262 10764
= 11582 11574
refl 11581
law 11584
subst 11583 516 10831 11166 11585
* 1 10764
= 10765 11587
= 737 1
+ 11257 51
+ 11261 51
= 11591 1
+ 51 2995
+ 1 11593
+ 5 302
+ 51 8
= 11595 11596
spec 34 1 1634
spec 33 51 11598
spec 11597 2995 11599
+ 2995 51
+ 1 11601
+ 11260 51
+ 5 11603
= 11604 8
+ 11260 1
+ 1 11260
= 11606 11607
spec 15 2995 1634
spec 11608 51 11609
refl 11602
law 11611
subst 11605 11601 11593 11610 11612
+ 11261 1
+ 5 11606
= 11614 11615
spec 22 2995 10096
spec 11616 51 11617
subst 11592 11602 11594 11613 11618
subst 11592 11594 11258 11600 11619
s 11257
= 1 11591
+ 11257 0
s 11623
+ 11261 0
s 11625
= 11626 193
add0 11257
law 11628
refl 11624
law 11630
subst 11627 11623 11257 11629 11631
addS 11257 0
law 11633
subst 11592 11624 11621 11632 11634
refl 11590
law 11636
subst 11622 11590 11621 11635 11637
= 737 193
= 639 1
* 6281 1
* 6283 5
= 11642 1
+ 55 324
+ 233 5466
= 11645 1
+ 1 324
+ 5 5466
= 11648 8
spec 6142 1 6143
refl 11647
law 11651
subst 11649 324 2995 11650 11652
+ 1 5466
= 11645 11654
refl 11644
law 11656
subst 11655 55 1 10699 11657
subst 11646 11647 11257 11653 11658
spec 6304 1 6311
subst 11643 11644 11257 11659 11660
= 639 64
refl 374
law 11663
subst 11662 369 6281 6336 11664
subst 11640 11641 11257 11661 11665
refl 515
law 11667
subst 11639 374 11257 11666 11668
subst 11589 11621 11590 11638 11669
subst 11589 11590 11258 11620 11670
refl 517
law 11672
subst 11588 515 11258 11671 11673
subst 11256 11581 11259 11586 11674
subst 11256 11259 11188 11580 11675
refl 518
law 11677
subst 11255 517 11188 11676 11678
subst 10767 11189 10778 11254 11679
subst 10767 10778 522 11184 11680
gen 11681
gen 11682
gen 11683
gen 11684
mp 527 10763 11685
intro 11686
imp 494 9514
all 11688
imp 11689 89
all 11690
imp 11691 89
imp 204 11692
all 11693
spec 11693 1 1634
spec 92 1 1634
mp 92 11695 11696
intro 11697
imp 373 9514
all 11699
imp 11700 89
all 11701
imp 11702 89
imp 450 11703
imp 11693 11704
all 11705
= 7 0
imp 11707 89
all 11708
imp 11709 89
imp 11710 505
all 11711
imp 11712 89
all 11713
imp 11714 89
imp 97 11715
ind 11693
* 6 112
s 11718
* 11719 1
* 253 0
s 11721
= 11720 11722
imp 11723 89
all 11724
imp 11725 89
imp 11710 11726
all 11727
spec 11713 0 1634
spec 181 1 1634
imp 97 186
imp 251 11731
imp 108 5713
imp 1295 11733
all 11734
spec 125 193 1634
spec 11735 0 11736
spec 11732 1 11737
mp 11710 11738 1634
mp 97 11739 5164
mp 180 11730 11740
intro 11741
dne 11742
intro 11743
gen 11744
mp 11728 11729 11745
intro 11746
intro 11747
mp 11716 11717 11748
spec 8728 5 8729
mp 102 11750 8731
mp 450 11751 1634
mp 204 1634 11752
= 7 632
imp 11754 89
all 11755
imp 11756 89
* 8212 17
s 11758
= 9524 11759
imp 11760 89
all 11761
imp 11762 89
imp 11757 11763
all 11764
imp 11765 89
all 11766
imp 11767 89
* 455 5
= 11769 9726
imp 11770 89
all 11771
imp 11772 89
imp 11773 89
all 11774
* 585 5
= 11776 9737
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 9505 11783
imp 9674 11784
imp 8210 11785
imp 4046 11786
imp 7779 8260
imp 315 11788
all 11789
* 756 5
s 9762
= 11791 11792
imp 11793 89
all 11794
imp 11795 89
imp 11796 89
all 11797
imp 11798 89
imp 450 11799
imp 8341 11800
imp 11790 11801
imp 8256 11802
all 11803
= 302 590
imp 11805 89
all 11806
imp 11807 89
= 59 761
imp 11809 89
all 11810
imp 11811 89
imp 434 11812
imp 315 11813
all 11814
* 789 5
* 7482 1
s 11817
= 11816 11818
imp 11819 89
all 11820
imp 11821 89
imp 11822 89
all 11823
imp 11824 89
imp 450 11825
imp 446 11826
imp 11815 11827
imp 11808 11828
all 11829
all 11830
spec 471 112 1634
spec 11831 17 11832
spec 11804 17 11833
spec 11787 5 11834
mp 430 11835 1634
mp 442 11836 1634
mp 1767 11837 2021
mp 811 11838 1634
= 7 634
imp 11840 89
all 11841
imp 11842 89
* 9867 17
s 11844
= 9899 11845
imp 11846 89
all 11847
imp 11848 89
imp 11843 11849
all 11850
imp 11851 89
all 11852
imp 11853 89
= 7 844
imp 11855 89
all 11856
imp 11857 89
* 8481 1
* 8512 17
s 11860
= 11859 11861
imp 11862 89
all 11863
imp 11864 89
imp 11858 11865
all 11866
imp 11867 89
all 11868
imp 11869 89
* 127 11845
+ 11871 17
* 9867 11872
s 11873
= 9899 11874
imp 11875 89
all 11876
imp 11877 89
imp 11843 11878
all 11879
* 17 9726
+ 11881 1
spec 11868 11882 1634
* 789 1
= 11884 5
imp 11885 89
all 11886
imp 11887 89
s 9972
* 9573 11889
* 112 11889
+ 11891 5
* 8212 11892
s 11893
= 1 11874
* 9867 1
s 11896
* 127 11897
+ 11898 1
* 9867 11899
s 11900
* 9869 11897
= 11901 11902
* 8512 1
s 11904
* 5 11905
+ 11906 1
* 8512 11907
s 11908
* 8512 5
s 11910
* 11911 11905
= 11909 11912
all 11913
spec 482 8212 1634
spec 11914 112 11915
spec 11903 5 11916
refl 11894
law 11918
subst 11895 11894 11890 11917 11919
= 1 127
imp 11921 89
* 9869 11845
= 9899 11923
imp 11924 89
all 11925
imp 11926 89
* 8512 435
s 11928
= 11884 11929
imp 11930 89
all 11931
imp 11932 89
* 11929 5
= 11884 11934
imp 11935 89
all 11936
imp 11937 89
imp 11933 11938
= 9819 17
imp 11940 89
all 11941
imp 11942 89
= 9819 69
imp 11944 89
all 11945
imp 11946 89
imp 11943 11947
all 11948
* 193 583
s 11950
spec 335 11951 1634
spec 11949 9573 11952
spec 11939 11889 11953
= 7 435
imp 11955 89
all 11956
imp 11957 89
= 11859 11929
imp 11959 89
all 11960
imp 11961 89
imp 9896 11962
spec 11963 1 1634
spec 209 127 9457
spec 338 1 1634
spec 337 127 11966
mp 11843 11967 1634
mp 2854 11965 11968
mp 11922 11969 1634
mp 11958 11964 11970
mp 9903 11954 11971
mp 11927 1634 11972
intro 11973
* 8512 112
s 11975
* 11929 11976
= 11859 11977
imp 11978 89
all 11979
imp 11980 89
subst 2641 1 127 1634 2786
* 844 761
s 11983
* 11984 1
= 11985 5
imp 11986 89
all 11987
imp 11988 89
* 11889 9573
= 1 11923
* 9869 1
* 1 9869
= 11992 11993
spec 66 9573 1634
spec 11994 11889 11995
refl 11890
law 11997
subst 11991 11890 11990 11996 11998
* 7452 1
= 12000 11845
imp 12001 89
all 12002
imp 12003 89
= 11985 11976
imp 12005 89
all 12006
imp 12007 89
* 11976 5
= 11985 12009
imp 12010 89
all 12011
imp 12012 89
imp 12008 12013
* 1050 794
s 12015
* 12016 1
= 12017 17
imp 12018 89
all 12019
imp 12020 89
= 12017 69
imp 12022 89
all 12023
imp 12024 89
imp 12021 12025
all 12026
spec 335 7423 1634
spec 12027 11889 12028
spec 12014 9573 12029
* 7423 17
= 12031 11889
spec 12002 17 1634
mp 12032 12033 1634
intro 12034
mp 12004 12030 12035
subst 11989 11990 11890 11999 12036
subst 11981 127 1 11982 12037
mp 11927 1634 12038
intro 12039
mp 11922 11974 12040
intro 12041
dne 12042
subst 11888 11890 11894 11920 12043
intro 12044
gen 12045
mp 11880 11883 12046
intro 12047
mp 11870 1634 12048
intro 12049
gen 12050
mp 11772 1634 12051
intro 12052
dne 12053
mp 11854 1634 12054
intro 12055
gen 12056
mp 11775 11839 12057
intro 12058
dne 12059
mp 11768 1634 12060
intro 12061
gen 12062
mp 11691 11753 12063
intro 12064
dne 12065
intro 12066
intro 12067
gen 12068
mp 11706 11749 12069
mp 11694 11698 12070
intro 12071
intro 12072
gen 12073
gen 12074
mp 514 11687 12075
intro 12076
* 17 6097
+ 12078 5
* 112 12079
s 12080
= 12081 1
* 17 17
* 5 12083
* 1 12084
+ 1760 2961
+ 12085 12086
+ 51 12087
s 419
* 12089 6097
= 1 12090
= 12090 1
+ 51 2961
+ 51 1760
* 12093 12094
+ 51 2963
* 12096 6131
= 12097 1
+ 12085 2961
+ 12094 12099
* 5 10771
+ 12101 2963
+ 6131 12102
= 12103 1
+ 1760 12099
+ 51 12105
+ 1724 12102
+ 51 12107
= 12108 302
+ 12101 1
+ 1724 12110
+ 12101 1725
= 12111 12112
+ 1734 8
+ 5 1739
= 12114 12115
all 12116
spec 34 1760 1634
spec 12117 12085 12118
spec 12113 2961 12119
refl 12106
law 12121
subst 12109 12105 12087 12120 12122
+ 6131 1
+ 51 1725
= 12124 12125
+ 6305 1
= 12127 11596
all 12128
spec 23 51 1634
spec 12129 1760 12130
spec 12126 12099 12131
subst 12104 12106 12088 12123 12132
* 51 12094
* 2961 12094
+ 12134 12135
* 51 6131
* 2963 6131
+ 12137 12138
= 12139 1
+ 12094 12135
+ 6131 12138
= 12142 12124
= 12138 1
+ 2961 12085
+ 2963 1
+ 1 2963
= 12146 12147
spec 15 2961 1634
spec 12148 12085 12149
* 2961 1760
+ 11084 12151
* 2963 51
* 2963 1724
+ 12153 12154
= 12155 1
+ 2961 12151
+ 2963 12154
= 12158 12146
= 12154 1
* 1 12083
* 5 12161
* 5 10770
* 17 12163
= 12164 1
* 64 12083
spec 11093 12083 11094
* 59 12083
* 69 10770
* 1 10770
= 12169 12170
refl 12168
law 12172
subst 12171 59 64 4085 12173
= 1 12169
spec 2987 1 2988
spec 84 12083 12176
subst 12175 12168 12162 12177 12173
subst 12165 12168 12166 12174 12178
subst 12165 12166 12085 12167 12179
* 17 1760
* 5 12181
* 112 1724
* 17 12183
= 12184 70
= 12183 1
* 1760 17
* 1724 1
* 5 324
= 12188 12189
spec 85 17 10639
spec 12190 17 12191
* 70 17
* 148 112
= 12194 2995
spec 3018 1 3019
refl 12193
law 12197
subst 12195 70 1760 12196 12198
= 1 12194
spec 11023 1 11024
spec 2986 17 12201
subst 12200 12193 12181 12202 12198
subst 12186 12193 12187 12199 12203
subst 12186 12187 12161 12192 12204
refl 12182
law 12206
subst 12185 12181 12161 12205 12207
spec 3029 1760 3030
subst 12160 12182 12162 12208 12209
subst 12160 12162 12085 12180 12210
refl 12157
law 12212
subst 12159 12151 12085 12211 12213
+ 1 12154
= 12155 12215
spec 53 2961 1634
refl 12152
law 12218
subst 12216 11084 2961 12217 12219
subst 12156 12157 12145 12214 12220
* 2963 302
+ 12153 3027
= 12222 12223
* 10791 8
* 10791 5
+ 12226 11017
= 12225 12227
all 12228
spec 74 2961 1634
spec 12229 51 12230
spec 12224 1760 12231
subst 12144 12152 12145 12221 12232
subst 12144 12145 12099 12150 12233
refl 12141
law 12235
subst 12143 12135 12099 12234 12236
+ 1 12138
= 12139 12238
= 12137 1
* 51 51
* 51 1760
+ 12241 12242
* 51 1724
+ 12241 12244
= 12245 1
+ 51 12242
+ 51 12244
= 12248 302
spec 56 1760 1634
refl 12247
law 12251
subst 12249 12242 1760 12250 12252
+ 1 12244
= 12245 12254
spec 56 51 1634
refl 12243
law 12257
subst 12255 12241 51 12256 12258
subst 12246 12247 12094 12253 12259
* 51 302
+ 12241 55
= 12261 12262
spec 11565 51 11566
spec 12263 1760 12264
subst 12240 12243 12094 12260 12265
refl 12136
law 12267
subst 12239 12134 12094 12266 12268
subst 12140 12141 12100 12237 12269
* 12096 1
+ 55 3027
= 12271 12272
spec 6309 2961 6310
spec 12273 12094 12274
subst 12098 12136 12100 12270 12275
subst 12098 12100 12088 12133 12276
* 12093 473
* 12096 6097
= 12279 12271
= 6097 1
+ 1760 51
+ 1 1724
= 1725 12283
spec 15 1760 1634
spec 12284 51 12285
s 1760
= 1 6134
= 6134 1
+ 1760 0
s 12290
= 6155 193
add0 1760
law 12293
refl 12291
law 12295
subst 12292 12290 1760 12294 12296
addS 1760 0
law 12298
subst 12289 12291 12287 12297 12299
refl 12282
law 12301
subst 12288 12282 12287 12300 12302
= 6097 193
refl 473
law 12305
subst 12304 70 1760 12196 12306
subst 12281 12287 12282 12303 12307
subst 12281 12282 12094 12286 12308
refl 12278
law 12310
subst 12280 473 12094 12309 12311
* 1 6097
= 12090 12313
= 12089 1
+ 2961 51
spec 12148 51 12149
s 2961
+ 2963 51
= 1 12319
= 12319 1
+ 2961 0
s 12322
+ 2963 0
s 12324
= 12325 193
add0 2961
law 12327
refl 12323
law 12329
subst 12326 12322 2961 12328 12330
addS 2961 0
law 12332
subst 12321 12323 12318 12331 12333
refl 12316
law 12335
subst 12320 12316 12318 12334 12336
= 12089 193
refl 478
law 12339
subst 12338 69 2961 3020 12340
subst 12315 12318 12316 12337 12341
subst 12315 12316 12093 12317 12342
refl 479
law 12344
subst 12314 478 12093 12343 12345
subst 12092 12278 12095 12312 12346
subst 12092 12095 12088 12277 12347
subst 12091 479 12088 12348 12345
+ 12087 51
+ 1724 2963
+ 12101 12351
+ 12352 51
= 12353 1
+ 51 12086
+ 12085 12355
+ 12101 302
+ 51 12110
= 12357 12358
* 17 10794
+ 12360 8
+ 12360 1
+ 5 12362
= 12361 12363
all 12364
spec 34 12085 1634
spec 12365 51 12366
spec 12359 12086 12367
+ 12086 51
+ 12085 12369
+ 12351 51
+ 12101 12371
= 12372 12110
= 12371 1
+ 1760 12093
+ 1724 302
= 12376 12125
spec 12117 51 12118
spec 12377 2961 12378
+ 1760 12316
+ 1724 12319
= 12381 1725
refl 12380
law 12383
subst 12382 12316 12093 12317 12384
+ 12351 1
+ 1724 12146
= 12386 12387
+ 1734 5
+ 12389 1
= 12390 12114
all 12391
spec 23 1760 1634
spec 12392 2961 12393
spec 12388 51 12394
subst 12374 12380 12375 12385 12395
subst 12374 12375 12355 12379 12396
refl 12370
law 12398
subst 12373 12369 12355 12397 12399
+ 12352 1
+ 12101 12386
= 12401 12402
+ 12360 5
+ 12404 1
= 12405 12361
all 12406
spec 23 12085 1634
spec 12407 12086 12408
spec 12403 51 12409
subst 12354 12370 12356 12400 12410
subst 12354 12356 12088 12368 12411
s 12087
= 1 12353
+ 12087 0
s 12415
+ 12352 0
s 12417
= 12418 193
add0 12087
law 12420
refl 12416
law 12422
subst 12419 12415 12087 12421 12423
addS 12087 0
law 12425
subst 12354 12416 12413 12424 12426
refl 12350
law 12428
subst 12414 12350 12413 12427 12429
= 12081 193
= 12080 1
* 1 2961
+ 12433 5
+ 1 12434
* 17 12435
* 5 2963
+ 12437 17
+ 5 12438
* 112 12439
= 12440 1
* 17 12434
+ 70 12442
* 112 12438
+ 148 12444
= 12445 1
+ 1760 12442
+ 1724 12444
= 12448 1725
= 12444 1
* 17 12433
+ 12451 69
* 112 12437
+ 12453 419
= 12454 1
+ 12085 69
+ 12101 419
= 12457 12110
refl 12456
law 12459
subst 12458 69 2961 3020 12460
+ 1 419
= 12454 12462
= 12453 1
* 17 2961
* 1 12465
* 5 11456
= 12467 59
= 11456 1
* 2961 17
spec 3029 17 3030
* 69 17
= 11462 2995
refl 12472
law 12474
subst 12473 69 2961 3020 12475
= 1 11462
* 419 1
* 112 70
= 12478 12479
spec 11023 5 11024
spec 12480 17 12481
subst 12477 12472 12465 12482 12475
subst 12469 12472 12470 12476 12483
subst 12469 12470 12084 12471 12484
refl 12466
law 12486
subst 12468 12465 12084 12485 12487
* 1760 2961
spec 12190 2961 12191
* 70 2961
* 148 2963
= 12492 10769
refl 12491
law 12494
subst 12493 70 1760 12196 12495
= 1 12492
spec 2986 2961 12201
subst 12497 12491 12451 12498 12495
subst 12464 12491 12489 12496 12499
subst 12464 12489 12466 12490 12500
subst 12464 12466 12085 12488 12501
refl 12452
law 12503
subst 12463 12451 12085 12502 12504
subst 12455 12456 12099 12461 12505
+ 12437 1
* 112 12507
+ 12453 324
= 12508 12509
spec 10990 12433 10991
spec 12510 5 12511
subst 12450 12452 12099 12506 12512
refl 12447
law 12514
subst 12449 12442 12099 12513 12515
+ 1 12444
= 12445 12517
refl 12443
law 12519
subst 12518 70 1760 12196 12520
subst 12446 12447 12105 12516 12521
spec 10990 1 10991
spec 10163 12434 12523
subst 12441 12443 12105 12522 12524
subst 12441 12105 12087 12120 12525
= 12080 324
= 12079 1
+ 12434 1
+ 12438 5
= 12530 1
+ 12433 13
+ 12437 8
+ 5 12507
= 12533 12534
* 17 10791
+ 12536 8
+ 12536 1
+ 5 12538
= 12537 12539
all 12540
spec 34 12433 1634
spec 12541 1 12542
spec 12535 5 12543
+ 12433 8
+ 12437 18
= 12546 12507
refl 12545
law 12548
subst 12547 8 13 10353 12549
+ 12438 1
+ 12437 25
= 12551 12552
+ 12536 5
+ 12554 1
= 12555 12537
all 12556
spec 23 12433 1634
spec 12557 5 12558
spec 12553 1 12559
subst 12531 12545 12532 12550 12560
subst 12531 12532 12435 12544 12561
= 12079 13
= 12078 1
* 5 12094
* 17 6131
= 12566 1
+ 5 12433
spec 9483 12433 9484
* 5 1760
+ 10147 12570
* 17 1724
+ 10150 12572
= 12573 1
+ 5 12570
+ 17 12572
= 12576 25
= 12572 1
* 64 17
spec 11093 17 11094
* 59 17
* 69 112
= 12582 2995
refl 12581
law 12584
subst 12583 59 64 4085 12585
= 1 12582
spec 84 17 12176
subst 12587 12581 12570 12588 12585
subst 12578 12581 12579 12586 12589
subst 12578 12579 12433 12580 12590
refl 12575
law 12592
subst 12577 12570 12433 12591 12593
+ 1 12572
= 12573 12595
refl 12571
law 12597
subst 12596 10147 5 10173 12598
subst 12574 12575 12568 12594 12599
spec 10180 1760 10181
subst 12567 12571 12568 12600 12601
subst 12567 12568 12434 12569 12602
= 12078 70
refl 474
law 12605
subst 12604 473 12094 12309 12606
subst 12564 12565 12434 12603 12607
refl 475
law 12609
subst 12563 474 12434 12608 12610
subst 12528 12529 12435 12562 12611
refl 476
law 12613
subst 12527 475 12435 12612 12614
subst 12432 12436 12087 12526 12615
refl 477
law 12617
subst 12431 476 12087 12616 12618
subst 12082 12413 12350 12430 12619
subst 12082 12350 12088 12412 12620
subst 12082 12088 479 12349 12621
gen 12622
gen 12623
gen 12624
mp 483 12077 12625
intro 12626
* 6798 5
* 7423 1
s 12629
= 12628 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
all 12635
imp 12636 89
= 58 435
imp 12638 89
all 12639
spec 8209 193 1634
spec 306 1 1634
mp 306 12641 12642
imp 706 186
imp 8069 12644
spec 11735 17 11736
spec 12645 112 12646
+ 193 5
= 12648 17
spec 492 5 1634
+ 6 17
= 12651 1
+ 51 13
+ 168 5
= 1 12654
= 12654 1
+ 1685 5
= 12657 1
+ 51 18
= 12659 302
refl 11596
law 12661
subst 12660 8 13 10353 12662
+ 1685 1
+ 51 25
= 12664 12665
spec 12129 5 12130
spec 12666 1 12667
subst 12658 11596 12653 12663 12668
= 12654 13
= 168 1
+ 5 51
spec 9483 51 9484
= 1 1688
= 1688 1
+ 5 0
s 12676
= 1697 193
add0 5
law 12679
refl 12677
law 12681
subst 12678 12676 5 12680 12682
addS 5 0
law 12684
subst 12675 12677 6 12683 12685
refl 12672
law 12687
subst 12674 12672 6 12686 12688
subst 12671 12672 6305 12673 12689
refl 7
law 12691
subst 12670 6 6305 12690 12692
subst 12656 12127 12653 12669 12693
subst 12655 7 12653 12694 12692
+ 302 5
spec 12129 1 12130
spec 12128 5 12697
= 12651 42
= 6 1
spec 15 1 1634
spec 14 51 12701
= 1 12672
= 12672 1
+ 1 0
s 12705
= 12677 193
add0 1
law 12708
refl 12706
law 12710
subst 12707 12705 1 12709 12711
addS 1 0
law 12713
subst 12704 12706 193 12712 12714
refl 6139
law 12716
subst 12703 6139 193 12715 12717
subst 12700 6139 302 12702 12718
refl 12648
law 12720
subst 12699 193 302 12719 12721
subst 12652 12696 12653 12698 12722
subst 12652 12653 7 12695 12723
subst 12652 7 17 1634 12724
mp 12649 12650 12725
intro 12726
mp 494 12647 12727
mp 1344 12728 1634
mp 9505 12643 12729
* 8363 5
s 12000
= 12731 12732
imp 12733 89
all 12734
imp 12735 89
imp 12736 89
all 12737
imp 12738 89
* 6798 1
* 6797 6797
* 6797 12741
s 12742
= 12740 12743
imp 12744 89
all 12745
= 302 6797
imp 12747 89
all 12748
imp 12749 89
spec 417 451 1634
spec 5213 435 5214
mp 5203 12752 5216
mp 8256 12753 1634
mp 12750 12751 12754
* 634 761
s 12756
* 12757 5
s 11985
= 12758 12759
imp 12760 89
all 12761
imp 12762 89
imp 12763 89
all 12764
imp 12765 89
* 632 8362
* 6054 12767
+ 12768 5
* 8363 12769
= 12770 12732
imp 12771 89
all 12772
imp 12773 89
* 369 6797
* 4637 12775
+ 12776 1
spec 12764 12777 1634
* 6798 12777
* 7423 12776
s 12780
= 12779 12781
spec 12772 12776 1634
= 12770 1
* 6798 12776
+ 12785 12740
* 8363 12768
+ 12787 12731
= 12788 1
+ 12785 12743
* 8362 8362
* 8362 12791
s 12792
+ 12787 12793
= 12794 1
* 584 12776
s 12796
+ 12785 12797
* 7361 12768
s 12799
+ 12787 12800
= 12801 1
+ 6798 584
* 12803 12776
s 12804
+ 8363 7361
* 12806 12768
s 12807
* 1 12768
s 12809
= 12808 12810
= 1 7452
= 7452 1
+ 369 168
* 12814 583
s 12815
+ 632 369
* 12817 590
s 12818
= 12819 1
+ 6797 584
s 12821
= 1 12806
+ 8363 1
+ 8362 1
s 12825
= 12824 12826
spec 11 6797 1634
spec 12827 584 12828
refl 12803
law 12830
subst 12823 12803 12822 12829 12831
= 12819 193
* 12817 1
+ 642 374
= 12834 12835
+ 634 5
* 12837 1
+ 5020 59
= 12838 12839
all 12840
spec 80 369 1634
spec 12841 168 12842
spec 12836 583 12843
refl 12816
law 12845
subst 12833 12815 12821 12844 12846
subst 12820 12822 12803 12832 12847
s 3860
= 7452 12849
+ 369 17
s 12851
= 1 12817
addS 369 17
law 12854
refl 12814
law 12856
subst 12853 12814 12852 12855 12857
= 634 193
+ 632 112
= 1 12860
refl 12851
law 12862
subst 12861 12851 127 1634 12863
refl 632
law 12865
subst 12859 127 12851 12864 12866
subst 10319 12852 12814 12858 12867
refl 7423
law 12869
subst 12850 632 12814 12868 12870
subst 12813 12816 12803 12848 12871
subst 12812 7423 12803 12872 12870
refl 12805
law 12874
subst 12811 12803 7423 12873 12875
+ 12785 12796
s 12877
+ 12787 12799
s 12879
= 12880 193
= 1 12807
* 12806 1
* 8363 1
* 7361 1
+ 12884 12885
= 12883 12886
+ 12757 5
* 12888 1
* 12757 1
+ 12890 59
= 12889 12891
all 12892
spec 80 6798 1634
spec 12893 584 12894
spec 12887 12776 12895
refl 12804
law 12897
subst 12882 12804 12877 12896 12898
refl 12878
law 12900
subst 12881 12877 12804 12899 12901
addS 12785 12796
law 12903
subst 12802 12878 12805 12902 12904
subst 12802 12805 12781 12876 12905
+ 12787 193
= 12794 12907
= 1 12799
= 12799 1
* 168 4637
* 583 12775
* 12911 12912
* 590 12767
* 1 12914
= 12915 12792
* 369 6054
= 1 12917
= 12917 1
* 369 267
* 632 6551
= 12921 642
refl 12920
law 12923
subst 12922 267 583 1634 12924
+ 12437 1724
+ 2961 12926
+ 5 12927
= 1 12921
= 12921 1
+ 5 2961
* 6281 12931
* 6283 10773
= 12933 1
+ 12931 12926
+ 10773 1
+ 17 12146
= 12936 12937
spec 10054 2961 10055
spec 12938 12926 12939
* 51 12931
* 112 12931
+ 12941 12942
* 51 10773
* 127 10773
+ 12944 12945
= 12946 1
+ 12931 12942
+ 10773 12945
= 12949 12936
= 12945 1
+ 1724 12437
spec 6136 12437 6137
* 112 2961
+ 148 12954
* 127 2963
+ 146 12956
= 12957 1
+ 1724 12954
+ 1734 12956
= 12960 1739
= 12956 1
* 5 419
* 17 2553
= 12964 70
refl 12963
law 12966
subst 12965 419 2963 11162 12967
* 1724 17
* 1734 1
* 17 2639
= 12970 12971
spec 2987 112 2988
spec 12972 17 12973
* 148 17
* 146 112
= 12976 2995
refl 12975
law 12978
subst 12977 148 1724 6144 12979
= 1 12976
* 146 1
* 127 70
= 12982 12983
spec 11472 5 11473
spec 12984 17 12985
subst 12981 12975 12954 12986 12979
subst 12962 12975 12969 12980 12987
subst 12962 12969 12963 12974 12988
subst 12962 12963 12437 12968 12989
refl 12959
law 12991
subst 12961 12954 12437 12990 12992
+ 1 12956
= 12957 12994
refl 12955
law 12996
subst 12995 148 1724 6144 12997
subst 12958 12959 12952 12993 12998
* 127 25
+ 146 2639
= 13000 13001
* 435 8
+ 2991 10311
= 13003 13004
all 13005
spec 74 112 1634
spec 13006 5 13007
spec 13002 2961 13008
subst 12951 12955 12952 12999 13009
subst 12951 12952 12926 12953 13010
refl 12948
law 13012
subst 12950 12942 12926 13011 13013
+ 1 12945
= 12946 13015
= 12944 1
* 51 2961
+ 233 13018
+ 1675 11541
= 13020 1
+ 5 13018
+ 17 11541
= 13023 25
spec 56 2961 1634
refl 13022
law 13026
subst 13024 13018 2961 13025 13027
+ 1 11541
= 13020 13029
refl 13019
law 13031
subst 13030 233 5 6297 13032
subst 13021 13022 12931 13028 13033
spec 11561 2961 11567
subst 13017 13019 12931 13034 13035
refl 12943
law 13037
subst 13016 12941 12931 13036 13038
subst 12947 12948 12935 13014 13039
spec 6304 12931 6311
subst 12934 12943 12935 13040 13041
subst 12934 12935 12928 12940 13042
* 6281 267
* 6283 6551
= 13045 6302
= 6551 1
* 1685 5
* 6281 17
= 13049 1
+ 233 69
+ 1675 419
= 13052 1
+ 5 69
+ 17 419
= 13055 25
refl 13054
law 13057
subst 13056 69 2961 3020 13058
= 13052 12462
refl 13051
law 13061
subst 13060 233 5 6297 13062
subst 13053 13054 12931 13059 13063
= 11641 11644
spec 6309 17 6310
spec 13065 5 13066
subst 13050 13051 12931 13064 13067
= 6551 1760
refl 267
law 13070
subst 13069 168 1685 1720 13071
subst 13047 13048 12931 13068 13072
refl 13044
law 13074
subst 13046 267 12931 13073 13075
* 1 6551
= 12921 13077
subst 13078 369 6281 6336 12924
subst 12930 13044 12932 13076 13079
subst 12930 12932 12928 13043 13080
subst 12929 12920 12928 13081 12924
* 1685 6278
+ 17 1734
* 6281 13084
= 13085 1
+ 2961 12437
+ 6278 13087
+ 2963 12536
+ 13084 13089
= 13090 1
+ 1724 13087
+ 5 13092
+ 1734 13089
+ 17 13094
= 13095 25
= 13094 1
+ 2961 12952
+ 1734 12536
+ 2963 13099
= 13100 12146
refl 13098
law 13102
subst 13101 12952 12926 12953 13103
+ 1734 12146
+ 2963 1739
= 13105 13106
+ 10904 8
+ 10904 1
+ 5 13109
= 13108 13110
all 13111
spec 34 1724 1634
spec 13112 2961 13113
spec 13107 12437 13114
subst 13097 13098 12927 13104 13115
refl 13093
law 13117
subst 13096 13092 12927 13116 13118
+ 13084 1
+ 17 1739
= 13120 13121
spec 10054 1724 10055
spec 13122 13087 13123
subst 13091 13093 12928 13119 13124
* 51 6278
* 17 6278
+ 13126 13127
* 51 13084
* 112 13084
+ 13129 13130
= 13131 1
+ 6278 13127
+ 13084 13130
= 13134 13120
= 13130 1
+ 69 12572
* 112 1734
+ 419 13138
= 13139 1
+ 2961 12572
+ 2963 13138
= 13142 12146
= 13138 1
* 2961 112
spec 3029 112 3030
* 419 127
= 13147 6141
refl 12582
law 13149
subst 13148 69 2961 3020 13150
= 1 13147
spec 12480 112 12481
subst 13152 12582 12572 13153 13150
subst 13144 12582 13145 13151 13154
subst 13144 13145 12437 13146 13155
refl 13141
law 13157
subst 13143 12572 12437 13156 13158
+ 1 13138
= 13139 13160
refl 13137
law 13162
subst 13161 69 2961 3020 13163
subst 13140 13141 13087 13159 13164
* 112 25
+ 419 324
= 13166 13167
spec 10990 5 10991
spec 13168 1724 13169
subst 13136 13137 13087 13165 13170
refl 13133
law 13172
subst 13135 13127 13087 13171 13173
+ 1 13130
= 13131 13175
= 13129 1
+ 233 12244
* 51 1734
+ 1675 13179
= 13180 1
+ 5 12244
+ 17 13179
= 13183 25
spec 56 1724 1634
refl 13182
law 13186
subst 13184 12244 1724 13185 13187
+ 1 13179
= 13180 13189
refl 13178
law 13191
subst 13190 233 5 6297 13192
subst 13181 13182 6278 13188 13193
spec 11561 1724 11567
subst 13177 13178 6278 13194 13195
refl 13128
law 13197
subst 13176 13126 6278 13196 13198
subst 13132 13133 13088 13174 13199
spec 13065 6278 13066
subst 13086 13128 13088 13200 13201
subst 13086 13088 12928 13125 13202
* 1685 4637
* 6281 6054
= 13205 11641
refl 13204
law 13207
subst 13206 4637 6278 6340 13208
* 1 6054
= 12917 13210
refl 12911
law 13212
subst 13211 168 1685 1720 13213
subst 12919 13204 13083 13209 13214
subst 12919 13083 12928 13203 13215
subst 12919 12928 12920 13082 13216
subst 12919 12920 6797 12925 13217
subst 12918 12911 6797 13218 13213
* 8362 1
= 13220 12792
= 1 12914
= 12914 1
* 583 369
* 13224 6797
* 590 632
* 13226 8362
* 1 8362
= 13227 13228
spec 3874 369 3875
refl 13225
law 13231
subst 13229 13224 6797 13230 13232
= 1 13227
* 13226 1
* 590 642
= 13235 13236
spec 3905 369 3906
spec 13237 6797 13238
subst 13234 13225 12912 13239 13232
subst 13223 13225 12741 13233 13240
refl 12912
law 13242
subst 13222 12912 12741 13241 13243
refl 12742
law 13245
subst 13221 12741 12912 13244 13246
subst 12916 6797 12911 13219 13247
* 6054 1
* 7361 13249
* 12917 2943
= 13250 13251
* 7407 59
* 761 1
* 639 13254
= 13253 13255
all 13256
* 5032 59
* 946 70
= 13258 13259
all 13260
all 13261
spec 425 168 1634
spec 13262 583 13263
spec 13257 4637 13264
spec 13252 12775 13265
subst 12910 12913 12742 13248 13266
refl 12796
law 13268
subst 12909 12796 12742 13267 13269
refl 12790
law 13271
subst 12908 12742 12796 13270 13272
subst 12795 12798 12781 12906 13273
+ 12787 1
= 12788 13275
refl 12786
law 13277
subst 13276 12740 12743 1634 13278
subst 12789 12790 12781 13274 13279
+ 12768 1
* 8363 13281
+ 12787 12884
= 13282 13283
* 12757 8
+ 12758 12890
= 13285 13286
all 13287
spec 74 6798 1634
spec 13288 12776 13289
spec 13284 1 13290
subst 12784 12786 12781 13280 13291
mp 12782 12783 13292
intro 13293
mp 12774 12778 13294
intro 13295
mp 12766 1634 13296
intro 13297
gen 13298
mp 12746 12755 13299
intro 13300
dne 13301
mp 12739 1634 13302
intro 13303
gen 13304
mp 12640 12730 13305
intro 13306
dne 13307
mp 12637 1634 13308
intro 13309
gen 13310
mp 449 1634 13311
intro 13312
dne 13313
intro 13314
intro 13315
intro 13316
intro 13317
gen 13318
gen 13319
gen 13320
gen 13321
mp 472 12627 13322
intro 13323
* 2553 69
= 13325 1
* 112 83
* 112 69
* 127 13328
= 13329 1
* 112 11092
* 146 148
= 1 13332
spec 12984 70 12985
refl 421
law 13335
subst 13333 421 13331 13334 13336
= 13329 2639
= 13328 1
* 17 148
= 1 13340
= 13340 1
= 13340 70
refl 11092
law 13344
subst 13343 70 1760 12196 13345
subst 13342 12570 12433 12591 13346
subst 13341 11092 12433 13347 13345
* 17 64
= 12954 1
* 1 69
= 12963 59
refl 13351
law 13353
subst 13352 69 2961 3020 13354
* 1760 5
spec 12190 5 12191
* 70 5
= 12975 1760
refl 13358
law 13360
subst 13359 70 1760 12196 13361
= 1 12975
spec 2986 5 12201
subst 13363 13358 13349 13364 13361
subst 13350 13358 13356 13362 13365
subst 13350 13356 13351 13357 13366
subst 13350 13351 12433 13355 13367
= 13328 324
refl 83
law 13370
subst 13369 59 64 4085 13371
subst 13339 13349 12433 13368 13372
subst 13339 12433 11092 13348 13373
refl 13327
law 13375
subst 13338 83 11092 13374 13376
subst 13330 13331 421 13337 13377
spec 11471 59 11474
subst 13326 13327 421 13378 13379
gen 13380
gen 13381
gen 13382
gen 13383
mp 426 13324 13384
intro 13385
spec 408 1 1634
mp 315 13387 1634
* 17 12083
s 13389
= 973 13390
imp 13391 89
all 13392
imp 13393 89
s 59
* 6 13395
= 13396 412
spec 13392 13395 1634
s 64
* 193 13399
* 1 1
* 1 13401
s 13402
= 13400 13403
subst 2029 5 193 1634 2530
* 6 5
s 13406
* 7042 13407
= 13408 1
+ 13401 13402
+ 13401 13410
+ 13401 13411
+ 1 13412
+ 1 13413
+ 1 13414
+ 51 13415
+ 51 13416
* 193 193
* 193 13418
s 13419
* 6 6
* 6 13421
s 13422
= 1 13423
= 13423 1
+ 13416 51
+ 410 411
+ 410 13427
+ 410 13428
+ 5 13429
+ 5 13430
+ 5 13431
+ 51 13432
+ 13433 51
= 13434 1
+ 13415 51
+ 51 13436
+ 13432 51
+ 51 13438
= 13439 302
= 13438 1
+ 51 13414
+ 1 13442
spec 11597 13414 11599
+ 13414 51
+ 1 13445
+ 13431 51
+ 5 13447
= 13448 8
= 13447 1
+ 51 13413
+ 1 13451
spec 11597 13413 11599
+ 13413 51
+ 1 13454
+ 13430 51
+ 5 13456
= 13457 8
= 13456 1
+ 51 13412
+ 1 13460
spec 11597 13412 11599
+ 13412 51
+ 1 13463
+ 13429 51
+ 5 13465
= 13466 8
= 13465 1
+ 51 13411
+ 13401 13469
+ 410 302
+ 410 1
+ 51 13472
= 13471 13473
+ 12083 8
+ 12083 1
+ 5 13476
= 13475 13477
all 13478
spec 34 13401 1634
spec 13479 51 13480
spec 13474 13411 13481
+ 13411 51
+ 13401 13483
+ 13428 51
+ 410 13485
= 13486 13472
= 13485 1
+ 51 13410
+ 13401 13489
spec 13474 13410 13481
+ 13410 51
+ 13401 13492
+ 13427 51
+ 410 13494
= 13495 13472
= 13494 1
+ 51 13402
+ 13401 13498
spec 13474 13402 13481
+ 13402 51
+ 13401 13501
+ 411 51
+ 410 13503
= 13504 13472
+ 411 1
+ 1 411
= 13506 13507
spec 15 13402 1634
spec 13508 51 13509
refl 13502
law 13511
subst 13505 13501 13498 13510 13512
+ 13427 1
+ 410 13506
= 13514 13515
+ 12083 5
+ 13517 1
= 13518 13475
all 13519
spec 23 13401 1634
spec 13520 13402 13521
spec 13516 51 13522
subst 13497 13502 13499 13513 13523
subst 13497 13499 13489 13500 13524
refl 13493
law 13526
subst 13496 13492 13489 13525 13527
+ 13428 1
+ 410 13514
= 13529 13530
spec 13520 13410 13521
spec 13531 51 13532
subst 13488 13493 13490 13528 13533
subst 13488 13490 13469 13491 13534
refl 13484
law 13536
subst 13487 13483 13469 13535 13537
+ 13429 1
+ 410 13529
= 13539 13540
spec 13520 13411 13521
spec 13541 51 13542
subst 13468 13484 13470 13538 13543
subst 13468 13470 13460 13482 13544
refl 13464
law 13546
subst 13467 13463 13460 13545 13547
+ 13430 1
+ 5 13539
= 13549 13550
spec 22 13412 10096
spec 13551 51 13552
subst 13459 13464 13461 13548 13553
subst 13459 13461 13451 13462 13554
refl 13455
law 13556
subst 13458 13454 13451 13555 13557
+ 13431 1
+ 5 13549
= 13559 13560
spec 22 13413 10096
spec 13561 51 13562
subst 13450 13455 13452 13558 13563
subst 13450 13452 13442 13453 13564
refl 13446
law 13566
subst 13449 13445 13442 13565 13567
+ 13432 1
+ 5 13559
= 13569 13570
spec 22 13414 10096
spec 13571 51 13572
subst 13441 13446 13443 13568 13573
subst 13441 13443 13416 13444 13574
refl 13437
law 13576
subst 13440 13436 13416 13575 13577
+ 13433 1
+ 51 13569
= 13579 13580
spec 12129 13415 12130
spec 13581 51 13582
subst 13435 13437 13417 13578 13583
s 13416
= 1 13434
+ 13416 0
s 13587
+ 13433 0
s 13589
= 13590 193
add0 13416
law 13592
refl 13588
law 13594
subst 13591 13587 13416 13593 13595
addS 13416 0
law 13597
subst 13435 13588 13585 13596 13598
refl 13426
law 13600
subst 13586 13426 13585 13599 13601
= 13423 193
= 13422 1
+ 1 13401
+ 1 13605
+ 51 13606
* 302 13607
+ 5 410
+ 5 13609
+ 51 13610
* 6305 13611
= 13612 1
+ 1 13411
+ 13607 13614
+ 5 13428
+ 13611 13616
= 13617 1
+ 13606 13614
+ 51 13619
+ 13610 13616
+ 51 13621
= 13622 302
= 13621 1
+ 13605 13614
+ 1 13625
+ 13609 13616
+ 5 13627
= 13628 8
= 13627 1
+ 13401 13614
+ 1 13631
+ 410 13616
+ 5 13633
= 13634 8
+ 410 8
+ 5 13472
= 13636 13637
spec 13479 1 13480
spec 13638 13411 13639
refl 13632
law 13641
subst 13635 13631 13413 13640 13642
+ 13609 1
= 13644 13637
spec 22 13401 10096
spec 13645 13614 13646
subst 13630 13632 13414 13643 13647
refl 13626
law 13649
subst 13629 13625 13414 13648 13650
+ 13610 1
+ 5 13644
= 13652 13653
spec 22 13605 10096
spec 13654 13614 13655
subst 13624 13626 13415 13651 13656
refl 13620
law 13658
subst 13623 13619 13415 13657 13659
+ 13611 1
+ 51 13652
= 13661 13662
spec 12129 13606 12130
spec 13663 13614 13664
subst 13618 13620 13416 13660 13665
* 51 13607
* 1 13607
+ 13667 13668
* 51 13611
* 5 13611
+ 13670 13671
= 13672 1
+ 13607 13668
+ 13611 13671
= 13675 13661
= 13671 1
* 1 13606
+ 52 13678
* 5 13610
+ 10147 13680
= 13681 1
+ 1 13678
+ 5 13680
= 13684 8
= 13680 1
* 1 13605
+ 13401 13687
* 5 13609
+ 410 13689
= 13690 13472
* 5 8
+ 410 59
= 13692 13693
spec 73 1 10201
spec 13694 13401 13695
refl 13688
law 13697
subst 13691 13687 13410 13696 13698
spec 13694 13605 13695
subst 13686 13688 13411 13699 13700
refl 13683
law 13702
subst 13685 13678 13411 13701 13703
+ 1 13680
= 13681 13705
refl 13679
law 13707
subst 13706 52 1 10209 13708
subst 13682 13683 13614 13704 13709
spec 10216 13606 10217
subst 13677 13679 13614 13710 13711
refl 13674
law 13713
subst 13676 13668 13614 13712 13714
+ 1 13671
= 13672 13716
= 13670 1
* 51 13606
+ 12241 13719
* 51 13610
+ 12241 13721
= 13722 1
+ 51 13719
+ 51 13721
= 13725 302
= 13721 1
* 51 13605
+ 55 13728
* 51 13609
+ 233 13730
= 13731 1
+ 1 13728
+ 5 13730
= 13734 8
= 13730 1
* 51 13401
+ 55 13737
* 51 410
+ 233 13739
= 13740 1
+ 1 13737
+ 5 13739
= 13743 8
spec 56 13401 1634
refl 13742
law 13746
subst 13744 13737 13401 13745 13747
+ 1 13739
= 13740 13749
refl 13738
law 13751
subst 13750 55 1 10699 13752
subst 13741 13742 13605 13748 13753
spec 11565 1 11566
spec 11564 13401 13755
subst 13736 13738 13605 13754 13756
refl 13733
law 13758
subst 13735 13728 13605 13757 13759
+ 1 13730
= 13731 13761
refl 13729
law 13763
subst 13762 55 1 10699 13764
subst 13732 13733 13606 13760 13765
spec 11564 13605 13755
subst 13727 13729 13606 13766 13767
refl 13724
law 13769
subst 13726 13719 13606 13768 13770
+ 1 13721
= 13722 13772
refl 13720
law 13774
subst 13773 12241 51 12256 13775
subst 13723 13724 13607 13771 13776
spec 12263 13606 12264
subst 13718 13720 13607 13777 13778
refl 13669
law 13780
subst 13717 13667 13607 13779 13781
subst 13673 13674 13615 13715 13782
spec 6309 1 6310
spec 6308 13607 13784
subst 13613 13669 13615 13783 13785
subst 13613 13615 13416 13666 13786
* 302 13418
* 6305 13421
= 13789 6306
= 13421 1
* 302 302
* 6305 6305
= 13793 1
+ 302 13605
spec 12128 13605 12697
* 1 302
+ 12261 13797
* 51 6305
* 5 6305
+ 13799 13800
= 13801 1
+ 302 13797
+ 6305 13800
= 13804 12127
= 13800 1
+ 52 13401
+ 10147 410
+ 1 410
= 13808 13809
refl 13807
law 13811
subst 13810 52 1 10209 13812
spec 10216 1 10217
subst 13806 13807 13605 13813 13814
refl 13803
law 13816
subst 13805 13797 13605 13815 13817
+ 1 13800
= 13801 13819
= 13799 1
+ 12241 233
= 13822 1
+ 51 55
+ 51 233
= 13825 302
refl 13824
law 13827
subst 13826 55 1 10699 13828
+ 1 233
= 13822 13830
refl 12262
law 13832
subst 13831 12241 51 12256 13833
subst 13823 13824 302 13829 13834
spec 12263 1 12264
subst 13821 12262 302 13835 13836
refl 13798
law 13838
subst 13820 12261 302 13837 13839
subst 13802 13803 13795 13818 13840
spec 6308 302 13784
subst 13794 13798 13795 13841 13842
subst 13794 13795 13607 13796 13843
* 302 193
* 6305 6
= 13846 6306
refl 13845
law 13848
subst 13847 193 302 12719 13849
* 1 6
= 13421 13851
refl 13418
law 13853
subst 13852 193 302 12719 13854
subst 13791 13845 13792 13850 13855
subst 13791 13792 13607 13844 13856
refl 13788
law 13858
subst 13790 13418 13607 13857 13859
* 1 13421
= 13422 13861
refl 13419
law 13863
subst 13862 193 302 12719 13864
subst 13604 13788 13608 13860 13865
subst 13604 13608 13416 13787 13866
refl 13420
law 13868
subst 13603 13419 13416 13867 13869
subst 13425 13585 13426 13602 13870
subst 13425 13426 13417 13584 13871
subst 13424 13420 13417 13872 13869
+ 51 302
+ 51 13605
* 13874 13875
+ 51 6305
+ 51 13609
* 13877 13878
= 13879 1
+ 1 13614
+ 51 13881
+ 13875 13882
+ 5 13616
+ 51 13884
+ 13878 13885
= 13886 1
+ 13605 13882
+ 51 13888
+ 13609 13885
+ 51 13890
= 13891 302
= 13890 1
+ 13401 13882
+ 1 13894
+ 410 13885
+ 5 13896
= 13897 8
= 13896 1
+ 13401 13881
+ 51 13900
+ 410 13884
+ 51 13902
= 13903 302
= 13902 1
spec 13638 13614 13639
subst 13905 13632 13414 13643 13906
refl 13901
law 13908
subst 13904 13900 13414 13907 13909
spec 13474 13881 13481
subst 13899 13901 13442 13910 13911
refl 13895
law 13913
subst 13898 13894 13442 13912 13914
spec 13645 13882 13646
subst 13893 13895 13443 13915 13916
subst 13893 13443 13416 13444 13917
refl 13889
law 13919
subst 13892 13888 13416 13918 13920
+ 13878 1
+ 51 13644
= 13922 13923
spec 12129 13605 12130
spec 13924 13882 13925
subst 13887 13889 13417 13921 13926
* 51 13875
* 302 13875
+ 13928 13929
* 51 13878
* 6305 13878
+ 13931 13932
= 13933 1
+ 13875 13929
+ 13878 13932
= 13936 13922
= 13932 1
+ 1 13410
+ 13875 13939
+ 5 13427
+ 13878 13941
= 13942 1
+ 13605 13939
+ 51 13944
+ 13609 13941
+ 51 13946
= 13947 302
= 13946 1
+ 13401 13939
+ 1 13950
+ 410 13941
+ 5 13952
= 13953 8
spec 13638 13410 13639
refl 13951
law 13956
subst 13954 13950 13614 13955 13957
spec 13645 13939 13646
subst 13949 13951 13881 13958 13959
refl 13945
law 13961
subst 13948 13944 13881 13960 13962
spec 13924 13939 13925
subst 13943 13945 13882 13963 13964
* 1 13875
+ 13928 13966
* 5 13878
+ 13931 13968
= 13969 1
+ 13875 13966
+ 13878 13968
= 13972 13922
= 13968 1
+ 52 13687
+ 10147 13689
= 13976 1
+ 1 13687
+ 5 13689
= 13979 8
refl 13978
law 13981
subst 13980 13687 13410 13696 13982
+ 1 13689
= 13976 13984
refl 13975
law 13986
subst 13985 52 1 10209 13987
subst 13977 13978 13939 13983 13988
spec 10216 13605 10217
subst 13974 13975 13939 13989 13990
refl 13971
law 13992
subst 13973 13966 13939 13991 13993
+ 1 13968
= 13969 13995
= 13931 1
+ 12241 13728
+ 12241 13730
= 13999 1
+ 51 13728
+ 51 13730
= 14002 302
refl 14001
law 14004
subst 14003 13728 13605 13757 14005
= 13999 13761
refl 13998
law 14008
subst 14007 12241 51 12256 14009
subst 14000 14001 13875 14006 14010
spec 12263 13605 12264
subst 13997 13998 13875 14011 14012
refl 13967
law 14014
subst 13996 13928 13875 14013 14015
subst 13970 13971 13940 13994 14016
spec 6308 13875 13784
subst 13938 13967 13940 14017 14018
subst 13938 13940 13882 13965 14019
refl 13935
law 14021
subst 13937 13929 13882 14020 14022
+ 1 13932
= 13933 14024
refl 13930
law 14026
subst 14025 13928 13875 14013 14027
subst 13934 13935 13883 14023 14028
* 13877 1
+ 55 6306
= 14030 14031
spec 6309 302 6310
spec 14032 13875 14033
subst 13880 13930 13883 14029 14034
subst 13880 13883 13417 13927 14035
* 193 1
s 14037
* 13874 14038
* 13877 13407
= 14040 14030
= 13407 1
+ 13605 51
+ 13609 51
= 14044 1
+ 51 13401
+ 1 14046
spec 11597 13401 11599
+ 13401 51
+ 1 14049
+ 410 51
+ 5 14051
= 14052 8
= 13472 13809
spec 15 13401 1634
spec 14054 51 14055
refl 14050
law 14057
subst 14053 14049 14046 14056 14058
spec 13645 51 13646
subst 14045 14050 14047 14059 14060
subst 14045 14047 13875 14048 14061
s 13605
= 1 14044
+ 13605 0
s 14065
+ 13609 0
s 14067
= 14068 193
add0 13605
law 14070
refl 14066
law 14072
subst 14069 14065 13605 14071 14073
addS 13605 0
law 14075
subst 14045 14066 14063 14074 14076
refl 14043
law 14078
subst 14064 14043 14063 14077 14079
= 13407 193
= 13406 1
* 302 1
* 6305 5
= 14084 1
+ 55 13401
+ 233 410
= 14087 13809
refl 14086
law 14089
subst 14088 55 1 10699 14090
spec 6308 1 13784
subst 14085 14086 13605 14091 14092
= 13406 64
refl 14037
law 14095
subst 14094 193 302 12719 14096
subst 14082 14083 13605 14093 14097
refl 14038
law 14099
subst 14081 14037 13605 14098 14100
subst 14042 14063 14043 14080 14101
subst 14042 14043 13875 14062 14102
refl 14039
law 14104
subst 14041 14038 13875 14103 14105
* 1 13407
= 13408 14107
s 193
= 7042 1
+ 302 51
+ 6305 51
= 14112 1
+ 51 6139
+ 51 12672
= 14115 302
refl 14114
law 14117
subst 14116 6139 302 12702 14118
spec 12128 51 12697
subst 14113 14114 13874 14119 14120
s 302
= 1 14112
+ 302 0
s 14124
+ 6305 0
s 14126
= 14127 193
add0 302
law 14129
refl 14125
law 14131
subst 14128 14124 302 14130 14132
addS 302 0
law 14134
subst 14113 14125 14122 14133 14135
refl 14111
law 14137
subst 14123 14111 14122 14136 14138
= 7042 193
refl 14109
law 14141
subst 14140 193 302 12719 14142
subst 14110 14122 14111 14139 14143
subst 14110 14111 13874 14121 14144
* 14109 14038
refl 14146
law 14147
subst 14108 14109 13874 14145 14148
subst 13409 14039 13876 14106 14149
subst 13409 13876 13417 14036 14150
subst 13409 13417 13420 13873 14151
subst 13404 193 5 13405 14152
mp 13397 13398 14153
intro 14154
mp 13394 1634 14155
intro 14156
gen 14157
mp 196 13388 14158
intro 14159
dne 14160
intro 14161
gen 14162
mp 418 13386 14163
intro 14164
spec 198 1 1634
mp 315 5151 1634
mp 2896 14167 5157
intro 14168
mp 192 14166 14169
intro 14170
gen 14171
mp 409 14165 14172
intro 14173
imp 396 89
all 14175
= 8749 17
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 687 14181
imp 14182 89
imp 14183 89
all 14184
imp 14185 89
* 193 5
spec 386 14187 1634
spec 14186 17 14188
imp 695 89
all 14190
imp 14191 89
spec 14190 1 1634
imp 8756 695
* 452 1
+ 14195 5
= 14196 583
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 6516 14201
imp 14202 89
imp 14203 6525
all 14204
= 389 590
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 257 14210
imp 14211 89
= 590 259
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 257 14217
imp 14218 89
imp 14212 14219
all 14220
all 14221
spec 400 112 1634
spec 14222 17 14223
spec 14205 5 14224
spec 14194 1 14225
mp 396 14226 1634
mp 266 14193 14227
intro 14228
mp 14192 1634 14229
intro 14230
gen 14231
mp 14176 14189 14232
intro 14233
dne 14234
gen 14235
gen 14236
gen 14237
mp 407 14174 14238
intro 14239
mp 395 1634 8895
intro 14241
dne 14242
mp 257 1634 14243
mp 393 1634 1634
intro 14245
intro 14246
mp 395 1634 14247
intro 14248
dne 14249
spec 535 1 1634
= 1 8908
subst 14252 389 127 1634 8916
subst 2552 389 259 8917 14253
mp 260 14251 14254
intro 14255
mp 537 1634 14256
intro 14257
gen 14258
mp 392 14250 14259
intro 14260
dne 14261
mp 263 14244 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
gen 14268
mp 401 14240 14269
intro 14270
= 375 168
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 373 14276
imp 14277 89
imp 14278 89
all 14279
imp 14280 89
imp 385 14281
all 14282
= 7 168
imp 14284 89
all 14285
imp 14286 89
+ 973 5
= 14288 0
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 14287 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
ind 385
+ 58 0
= 14300 0
imp 14301 89
all 14302
imp 14303 89
imp 14304 89
imp 306 14305
imp 14306 89
spec 14296 0 1634
mp 306 1634 12642
* 193 0
+ 14310 0
= 14311 0
spec 14302 0 1634
* 6 0
+ 14314 0
= 14315 1
mul0 193
law 14317
add0 14310
law 14319
subst 14316 14310 0 14318 14320
mp 14312 14313 14321
intro 14322
mp 14304 14309 14323
intro 14324
mp 14307 14308 14325
intro 14326
mp 14298 14299 14327
+ 642 5
= 14329 369
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 11757 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
mp 379 1634 1634
intro 14340
intro 14341
mp 381 1634 14342
intro 14343
dne 14344
+ 5020 5
= 14346 632
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 11843 14351
imp 14352 89
imp 14353 89
all 14354
imp 14355 89
= 6 369
imp 14357 89
= 6737 632
imp 14359 89
all 14360
imp 14361 89
+ 642 168
= 14363 369
imp 14364 89
all 14365
imp 14366 89
imp 14367 89
imp 14362 14368
imp 14369 89
spec 14354 6 1634
imp 12671 89
= 6742 5
imp 14373 89
all 14374
imp 14375 89
imp 14372 14376
imp 5713 14377
spec 210 6 1634
spec 14378 369 14379
mp 8090 14380 1634
mp 14358 14381 1634
mp 14362 1634 14382
+ 374 6
= 14384 168
spec 14365 1 1634
+ 639 168
= 14387 1
s 375
s 8938
= 14390 193
refl 14389
law 14392
subst 14391 375 17 1634 14393
addS 374 5
law 14395
subst 14388 14389 168 14394 14396
mp 14385 14386 14397
intro 14398
mp 14367 14383 14399
intro 14400
mp 14370 14371 14401
intro 14402
mp 14356 1634 14403
intro 14404
+ 642 0
= 14406 369
imp 14407 89
all 14408
imp 14409 89
imp 14410 89
imp 5207 14411
imp 14412 89
spec 14354 0 1634
spec 306 112 1634
mp 5207 1634 14415
* 369 193
+ 14417 0
= 14418 168
spec 14408 193 1634
+ 9366 0
= 14421 1
+ 374 369
= 9212 1
+ 64 1
+ 64 168
= 14425 14426
= 1 632
= 1 168
refl 6
law 14430
subst 14429 6 369 1634 14431
refl 369
law 14433
subst 14428 369 6 14432 14434
+ 58 6
refl 14436
law 14437
subst 14427 6 369 14435 14438
subst 14424 14384 168 14397 14439
mulS 369 1
law 14441
add0 14417
law 14443
subst 14422 14417 14423 14442 14444
subst 14422 14423 168 14440 14445
mp 14419 14420 14446
intro 14447
mp 14410 14416 14448
intro 14449
mp 14413 14414 14450
intro 14451
mp 14356 1634 14452
intro 14453
mp 14358 14405 14454
intro 14455
dne 14456
mp 14356 1634 14457
intro 14458
gen 14459
mp 378 14345 14460
intro 14461
dne 14462
intro 14463
mp 381 1634 9103
intro 14465
dne 14466
mp 373 14464 14467
mp 14339 1634 14468
intro 14469
gen 14470
mp 384 1634 14471
intro 14472
dne 14473
intro 14474
gen 14475
mp 14283 14328 14476
gen 14477
mp 387 14271 14478
intro 14479
= 8 369
imp 14481 89
all 14482
imp 14483 89
imp 14484 354
imp 315 14485
all 14486
imp 14487 358
imp 14488 89
imp 14489 89
imp 315 14490
imp 14491 89
imp 14492 89
all 14493
imp 14494 89
imp 366 14495
all 14496
imp 216 89
all 14498
imp 14499 89
imp 14500 354
imp 315 14501
all 14502
imp 14503 200
imp 14504 89
imp 14505 89
imp 315 14506
imp 14507 89
imp 14508 89
all 14509
imp 14510 89
ind 366
= 59 168
imp 14513 89
all 14514
imp 14515 89
imp 14500 14516
imp 315 14517
all 14518
imp 102 89
imp 14519 14520
imp 14521 89
imp 14522 89
imp 306 14523
imp 14524 89
spec 14509 193 1634
= 302 0
imp 14527 89
all 14528
imp 14529 89
spec 181 0 1634
imp 108 315
imp 311 14532
all 14533
spec 125 51 1634
spec 14534 1 14535
spec 14533 0 14536
mp 315 14537 1634
mp 14500 14538 1634
mp 14530 14531 14539
intro 14540
dne 14541
intro 14542
intro 14543
gen 14544
mp 14519 1634 14545
mp 102 14546 8731
intro 14547
mp 14522 14309 14548
intro 14549
mp 14525 14526 14550
intro 14551
mp 14511 14512 14552
= 8 632
imp 14554 89
all 14555
imp 14556 89
imp 14557 354
imp 315 14558
all 14559
imp 706 89
imp 14560 14561
imp 14562 89
imp 14563 89
imp 315 14564
imp 14565 89
imp 14566 89
all 14567
imp 14568 89
* 5 168
= 302 14570
imp 14571 89
all 14572
imp 14573 89
* 17 369
= 59 14575
imp 14576 89
all 14577
imp 14578 89
imp 14484 14579
imp 315 14580
all 14581
= 113 14570
imp 14583 89
all 14584
imp 14585 89
imp 14586 89
imp 14582 14587
imp 14588 89
imp 14589 89
imp 14574 14590
imp 14591 89
spec 14567 13851 1634
= 302 168
imp 14594 89
all 14595
imp 14596 89
spec 322 1 1634
spec 321 6 14598
mp 315 14599 1634
spec 306 5 1634
mp 14597 14600 14601
mp 14574 1634 14602
imp 14429 89
= 70 112
imp 14605 89
all 14606
imp 14607 89
= 70 148
imp 14609 89
all 14610
imp 14611 89
imp 14608 14612
spec 335 1 1634
spec 334 5 14614
spec 14613 168 14615
imp 434 487
imp 315 14617
spec 14618 1 1634
mp 315 14619 1634
spec 337 17 11966
spec 209 168 9457
mp 14484 14622 1634
mp 14604 14623 1634
mp 373 14621 14624
mp 350 14620 14625
mp 354 14616 14626
mp 14579 1634 14627
intro 14628
= 64 14570
spec 14577 5 1634
= 1760 14575
subst 2641 1 168 1634 2786
* 1 369
= 374 14634
spec 66 168 1634
spec 14635 5 14636
subst 14632 168 1 14633 14637
mp 14630 14631 14638
intro 14639
mp 14579 1634 14640
intro 14641
mp 14604 14629 14642
intro 14643
dne 14644
intro 14645
intro 14646
gen 14647
mp 14582 1634 14648
= 8 14570
imp 14650 89
all 14651
imp 14652 89
spec 6002 1 6003
spec 9624 13851 14654
mp 121 14655 1634
spec 345 1 1634
spec 344 6 14657
mp 14597 14658 14601
mp 14653 14656 14659
mp 14586 14649 14660
intro 14661
mp 14589 14603 14662
intro 14663
mp 14592 14593 14664
intro 14665
intro 14666
mp 121 1634 1634
intro 14668
intro 14669
mp 359 1634 14670
intro 14671
dne 14672
mp 121 14667 14673
intro 14674
mp 357 1634 1634
intro 14676
intro 14677
mp 359 1634 14678
intro 14679
dne 14680
mp 357 14675 14681
intro 14682
mp 360 1634 1634
intro 14684
intro 14685
mp 362 1634 14686
intro 14687
dne 14688
mp 360 14683 14689
intro 14690
mp 362 1634 8047
intro 14692
dne 14693
mp 315 14691 14694
intro 14695
mp 363 14696 1634
mp 14569 1634 14697
intro 14698
gen 14699
mp 365 1634 14700
intro 14701
dne 14702
intro 14703
gen 14704
mp 14497 14553 14705
gen 14706
mp 368 14480 14707
intro 14708
+ 10150 1
= 14710 69
imp 14711 89
all 14712
imp 14713 89
= 25 10150
imp 14715 89
all 14716
imp 14717 89
= 113 10977
imp 14719 89
all 14720
imp 14721 89
+ 10977 1
= 14723 5
imp 14724 89
all 14725
imp 14726 89
imp 14727 121
imp 14722 14728
spec 9625 10147 9626
spec 14729 59 14730
= 5 10147
spec 9464 10147 9465
= 1 10150
refl 10147
law 14735
subst 14734 10147 5 10173 14736
mp 14732 14733 14737
mp 14718 14731 14738
= 14723 148
imp 14740 89
all 14741
imp 14742 89
imp 315 14743
imp 1767 14744
= 147 5466
imp 14746 89
all 14747
imp 14748 89
imp 108 14749
imp 9674 14750
all 14751
= 1809 112
imp 14753 89
all 14754
imp 14755 89
+ 2966 1
= 14757 148
imp 14758 89
all 14759
imp 14760 89
imp 108 14761
imp 14756 14762
all 14763
all 14764
spec 157 5 1634
spec 14765 5 14766
spec 14752 51 14767
spec 14745 1 14768
mp 8082 14769 8084
mp 315 14770 1634
mp 14714 14739 14771
intro 14772
gen 14773
gen 14774
mp 346 14709 14775
intro 14776
+ 1688 1
= 14778 12672
imp 14779 89
all 14780
imp 14781 89
= 10856 18
imp 14783 89
all 14784
imp 14785 89
imp 14786 9622
all 14787
spec 166 5 1634
spec 14788 1 14789
spec 164 51 14790
= 169 12672
imp 14792 89
all 14793
imp 14794 89
= 14778 168
imp 14796 89
all 14797
imp 14798 89
+ 1693 1
= 14800 369
imp 14801 89
all 14802
imp 14803 89
= 14800 5
imp 14805 89
all 14806
imp 14807 89
imp 5713 14808
imp 14804 14809
+ 6319 1
= 14811 17
imp 14812 89
all 14813
imp 14814 89
= 14811 5
imp 14816 89
all 14817
imp 14818 89
imp 108 14819
imp 14815 14820
all 14821
spec 125 12672 1634
spec 14822 6 14823
spec 14810 6139 14824
= 12672 6
imp 12675 14808
spec 110 12672 1634
spec 14827 6 14828
subst 14429 6 6305 12690 14431
subst 12675 6305 6 14830 12673
mp 14826 14829 14831
mp 14799 14825 14832
= 7 12672
imp 14834 89
all 14835
imp 14836 89
= 736 168
imp 14838 89
all 14839
imp 14840 89
imp 186 5713
imp 14841 14842
spec 5722 193 5723
spec 14843 6139 14844
mp 173 14845 1634
= 193 6139
imp 12700 186
spec 110 193 1634
spec 14848 6139 14849
subst 12703 6139 302 12702 12717
subst 12700 302 6139 14851 12719
mp 14847 14850 14852
mp 14837 14846 14853
mp 14795 14833 14854
mp 14782 14791 14855
intro 14856
gen 14857
gen 14858
mp 339 14777 14859
intro 14860
= 2639 419
imp 14862 89
all 14863
imp 14864 89
* 112 64
= 14866 69
spec 14863 64 1634
* 127 2961
= 14869 1
* 324 5
* 5466 17
= 14872 1760
refl 14871
law 14874
subst 14873 324 17 1634 14875
= 1 14872
spec 11472 1 11473
spec 11022 5 14878
subst 14877 14871 14866 14879 14875
subst 14870 14871 69 14876 14880
mp 14867 14868 14881
intro 14882
mp 14865 1634 14883
intro 14884
gen 14885
mp 327 1634 14886
intro 14887
dne 14888
intro 14889
gen 14890
gen 14891
gen 14892
mp 336 14861 14893
intro 14894
+ 12241 1
= 14896 69
imp 14897 89
all 14898
imp 14899 89
= 302 12241
imp 14901 89
all 14902
imp 14903 89
= 14896 5
imp 14905 89
all 14906
imp 14907 89
imp 14908 315
imp 14904 14909
spec 14534 12241 14535
spec 14910 59 14911
= 51 12241
= 51 1
imp 14914 315
spec 110 51 1634
spec 14915 12241 14916
= 1 12241
refl 12241
law 14919
subst 14918 12241 51 12256 14920
mp 14913 14917 14921
mp 14904 14912 14922
= 14896 148
imp 14924 89
all 14925
imp 14926 89
imp 315 14927
imp 564 14928
= 9685 5466
imp 14930 89
all 14931
imp 14932 89
imp 108 14933
imp 430 14934
all 14935
spec 9700 5 9701
spec 14936 51 14937
spec 14929 1 14938
mp 311 14939 1634
mp 315 14940 1634
mp 14900 14923 14941
intro 14942
intro 14943
gen 14944
gen 14945
mp 323 14895 14946
intro 14947
imp 97 306
spec 175 0 1634
spec 14949 1 14950
mp 97 14951 5164
gen 14952
mp 307 14948 14953
intro 14954
= 51 240
imp 14956 89
all 14957
imp 14958 89
imp 14959 89
imp 238 14960
imp 14961 89
= 51 259
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
imp 257 14967
imp 14968 89
= 51 278
imp 14970 89
all 14971
imp 14972 89
imp 14973 89
imp 276 14974
imp 14975 89
imp 14969 14976
imp 251 14977
all 14978
all 14979
imp 14962 89
imp 14980 14981
imp 14982 89
imp 14983 89
imp 14962 14984
imp 14985 89
imp 14986 89
all 14987
imp 14988 89
spec 299 51 1634
s 12241
= 232 14991
imp 14992 89
all 14993
imp 14994 89
* 1 14991
+ 14996 51
= 51 14997
imp 14998 89
all 14999
imp 15000 89
imp 15001 89
imp 14995 15002
imp 15003 89
* 168 51
s 15005
= 7 15006
imp 15007 89
all 15008
imp 15009 89
* 1 15006
+ 15011 5
= 51 15012
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 15010 15017
imp 15018 89
* 270 51
s 15020
= 269 15021
imp 15022 89
all 15023
imp 15024 89
* 1 15021
+ 15026 267
= 51 15027
imp 15028 89
all 15029
imp 15030 89
imp 15031 89
imp 15025 15032
imp 15033 89
imp 15019 15034
imp 251 15035
all 15036
all 15037
imp 15004 89
imp 15038 15039
imp 15040 89
imp 15041 89
imp 15004 15042
imp 15043 89
spec 14987 51 1634
+ 231 0
= 15046 14991
spec 14993 0 1634
= 15046 1
+ 51 51
= 1 14991
= 14991 1
= 1 15050
= 15050 1
+ 51 0
s 15055
= 15056 193
add0 51
law 15058
refl 15056
law 15060
subst 15057 15055 51 15059 15061
addS 51 0
law 15063
subst 15054 15056 231 15062 15064
refl 15050
law 15066
subst 15053 15050 231 15065 15067
= 14991 193
refl 14991
law 15070
subst 15069 12241 51 12256 15071
subst 15052 231 15050 15068 15072
subst 15051 14991 15050 15073 15071
+ 15050 0
add0 15050
law 15076
= 15046 12705
refl 15046
law 15079
subst 15078 231 15050 15068 15080
subst 15049 15075 15050 15077 15081
subst 15049 15050 14991 15074 15082
mp 15047 15048 15083
intro 15084
mp 14995 1634 15085
* 0 14991
+ 15087 51
= 51 15088
spec 14999 0 1634
= 1 15088
= 15088 1
+ 0 51
spec 3 51 1634
= 15088 6139
= 15087 1
* 0 15050
spec 49 15050 1634
= 15087 48
refl 15087
law 15100
subst 15099 14991 15050 15073 15101
subst 15096 15097 0 15098 15102
refl 15088
law 15104
subst 15095 15087 0 15103 15105
subst 15092 15093 51 15094 15106
subst 15091 15088 51 15107 15105
mp 15089 15090 15108
intro 15109
mp 15001 15086 15110
intro 15111
mp 15004 1634 15112
mp 15038 1634 8141
mp 15004 15114 15112
intro 15115
mp 15041 15113 15116
intro 15117
mp 15044 15045 15118
intro 15119
mp 14989 14990 15120
intro 15121
mp 301 14955 15122
intro 15123
imp 117 89
= 221 220
* 112 193
= 220 15127
= 17 112
imp 15128 15129
imp 1344 15130
= 15127 221
= 112 5
imp 15132 15133
imp 9622 15134
all 15135
spec 226 5 1634
spec 15136 17 15137
spec 15131 1 15138
imp 14561 434
spec 206 17 1634
spec 15140 5 15141
mp 15125 15142 1634
mp 446 15139 15143
* 112 6
= 1 15145
refl 220
law 15147
subst 15146 220 221 1634 15148
mp 15126 15144 15149
subst 2029 5 17 15150 2530
mp 37 1634 15151
intro 15152
= 15127 220
imp 15154 2886
imp 132 15155
* 127 193
= 15157 221
= 127 5
imp 15158 15159
imp 5999 15160
all 15161
spec 226 17 1634
spec 15162 5 15163
spec 15156 1 15164
mp 117 15165 1634
mp 222 15166 1634
mp 37 1634 15167
intro 15168
mp 15125 15153 15169
intro 15170
dne 15171
intro 15172
gen 15173
gen 15174
gen 15175
mp 230 15124 15176
intro 15177
= 13851 0
= 127 128
= 1 6322
refl 1698
law 15182
subst 15181 1698 112 6326 15183
subst 15180 0 1 5157 15184
subst 2952 113 17 1634 15185
intro 15186
= 14425 0
= 10807 0
imp 15189 191
spec 218 64 1634
spec 15190 1 15191
+ 2961 5
= 15193 1
= 1 14570
mulS 1 5
law 15196
refl 13851
law 15198
subst 15195 13851 14425 15197 15199
subst 15194 13851 0 1634 15200
mp 15188 15192 15201
mp 191 15187 15202
intro 15203
+ 15145 13851
+ 15145 0
= 15205 15206
+ 1 14570
= 15208 12705
= 14570 0
imp 15209 15210
+ 1 14575
= 15212 13
= 14575 5
imp 15213 15214
all 15215
spec 46 13851 1634
spec 15216 0 15217
spec 15211 15145 15218
* 127 168
+ 15220 14570
= 15221 1
* 113 6
* 7699 168
= 15224 1
* 17 6
* 112 168
= 15227 1
+ 15220 0
= 1 15229
add0 15145
law 15231
refl 15206
law 15233
subst 15230 15206 15145 15232 15234
= 1 15220
refl 15145
law 15237
subst 15236 15145 15226 1634 15238
subst 15228 15145 15206 15235 15239
* 1 168
= 15224 15241
refl 15223
law 15243
subst 15242 113 17 1634 15244
subst 15225 15226 15206 15240 15245
+ 1724 112
+ 64 15247
+ 1 15248
= 1 15224
* 1689 6305
+ 5 127
* 15252 1685
= 15253 1
+ 1 64
+ 15255 15247
+ 12931 1
+ 5 10807
= 15257 15258
spec 22 64 10096
spec 15259 15247 15260
* 1 6305
* 112 6305
+ 15262 15263
* 5 1685
* 127 1685
+ 15265 15266
= 15267 1
+ 15255 15263
+ 12931 15266
= 15270 15257
= 15266 1
+ 112 1724
spec 6316 1724 6317
+ 10977 148
* 127 51
+ 15276 146
= 15277 1
+ 112 148
+ 127 146
= 15280 128
refl 15279
law 15282
subst 15281 148 1724 6144 15283
= 15277 6295
spec 53 112 1634
refl 15275
law 15287
subst 15285 10977 112 15286 15288
subst 15278 15279 15273 15284 15289
* 127 302
+ 15276 2639
= 15291 15292
spec 13006 51 13007
spec 15293 5 15294
subst 15272 15275 15273 15290 15295
subst 15272 15273 15247 15274 15296
refl 15269
law 15298
subst 15271 15263 15247 15297 15299
+ 1 15266
= 15267 15301
= 15265 1
+ 52 64
+ 10147 2961
+ 1 2961
= 15305 15306
refl 15304
law 15308
subst 15307 52 1 10209 15309
spec 10216 5 10217
subst 15303 15304 15255 15310 15311
refl 15264
law 15313
subst 15302 15262 15255 15312 15314
subst 15268 15269 15256 15300 15315
* 15252 1
+ 59 2639
= 15317 15318
spec 79 112 10227
spec 15319 6305 15320
subst 15254 15264 15256 15316 15321
subst 15254 15256 15249 15261 15322
* 1689 6
* 15252 168
= 15325 15317
refl 15324
law 15327
subst 15326 6 6305 12690 15328
spec 6316 1 6317
subst 15242 113 1689 15330 15244
subst 15225 15324 15251 15329 15331
subst 15225 15251 15249 15323 15332
subst 15250 15223 15249 15333 15244
+ 15247 15255
+ 1734 127
+ 15336 12931
= 15337 1
+ 64 112
+ 1 15339
+ 1724 15340
+ 2961 127
+ 5 15342
+ 1734 15343
= 15344 1
+ 1724 15339
+ 1 15346
+ 1734 15342
+ 5 15348
= 15349 8
+ 1734 10807
+ 2961 1739
= 15351 15352
spec 13112 64 13113
spec 15353 112 15354
refl 15347
law 15356
subst 15350 15346 15248 15355 15357
spec 13112 1 13113
spec 12116 15339 15359
subst 15345 15347 15249 15358 15360
+ 112 15255
+ 1724 15362
+ 127 12931
+ 1734 15364
= 15365 1739
= 15364 1
+ 112 64
+ 1 15368
+ 127 2961
+ 5 15370
= 15371 8
spec 6316 64 6317
refl 15369
law 15374
subst 15372 15368 15339 15373 15375
spec 10562 64 10563
subst 15367 15369 15340 15376 15377
refl 15363
law 15379
subst 15366 15362 15340 15378 15380
+ 15336 1
+ 1734 128
= 15382 15383
+ 10904 5
+ 15385 1
= 15386 13108
all 15387
spec 23 1724 1634
spec 15388 112 15389
spec 15384 15255 15390
subst 15338 15363 15341 15381 15391
subst 15338 15341 15249 15361 15392
+ 15247 13851
+ 15336 14570
= 15395 15382
= 14570 1
= 14570 59
subst 15398 6 6305 12690 15199
subst 15397 15262 15255 15312 15399
refl 15394
law 15401
subst 15396 13851 15255 15400 15402
= 15221 15208
= 15220 1
= 15220 2639
subst 15406 6 6305 12690 15238
subst 15405 15263 15247 15297 15407
refl 15205
law 15409
subst 15404 15145 15247 15408 15410
subst 15222 15394 15335 15403 15411
subst 15222 15335 15249 15393 15412
subst 15222 15249 15223 15334 15413
subst 15222 15223 15206 15246 15414
mp 15207 15219 15415
mp 15179 15204 15416
mp 2886 1634 15417
intro 15418
gen 15419
mp 116 1634 15420
intro 15421
dne 15422
intro 15423
intro 15424
gen 15425
gen 15426
gen 15427
mp 227 15178 15428
intro 15429
+ 5 193
= 15431 0
= 193 0
imp 15432 15433
imp 217 15434
all 15435
= 12705 0
= 0 0
imp 15437 15438
ind 217
intro 4294
mp 15439 15440 15441
= 9 0
nz 8
law 15444
s 18
= 15446 1
+ 17 6
= 1 15448
addS 5 1
law 15450
refl 15431
law 15452
subst 15449 15431 9 15451 15453
subst 15447 15431 0 1634 15454
mp 15443 15445 15455
intro 15456
dne 15457
intro 15458
intro 15459
gen 15460
mp 15436 15442 15461
gen 15462
mp 219 15430 15463
intro 15464
spec 5722 1 5723
spec 11734 5 15466
spec 7023 1 7024
mp 108 15468 1634
mp 187 15469 1634
mp 186 15467 15470
mp 204 15471 1634
mp 8123 8124 15472
intro 15473
dne 15474
intro 15475
intro 15476
gen 15477
gen 15478
mp 215 15465 15479
intro 15480
mp 192 14166 1634
spec 891 1 1634
+ 632 5
= 15484 1
= 1 133
refl 135
law 15487
subst 15486 135 17 1634 15488
subst 4064 17 135 15489 4066
= 15484 128
+ 51 1689
+ 112 193
+ 127 6
= 1 15494
= 15494 1
+ 112 302
+ 127 6305
= 15498 1
+ 51 113
+ 51 7699
= 15501 302
refl 15500
law 15503
subst 15502 113 1689 15330 15504
+ 127 302
+ 51 128
= 15506 15507
spec 10552 51 10553
spec 15508 1 15509
subst 15499 15500 15492 15505 15510
= 15494 128
refl 15493
law 15513
subst 15512 193 302 12719 15514
subst 15496 15497 15492 15511 15515
subst 15495 15493 15492 15516 15514
+ 6281 1
+ 6283 5
= 15519 1
+ 6283 1
= 15521 15507
spec 12129 112 12130
spec 15522 1 15523
subst 15520 15500 15492 15505 15524
= 15484 13
refl 736
law 15527
subst 15526 369 6281 6336 15528
subst 15485 15518 15492 15525 15529
subst 15485 15492 15493 15517 15530
subst 15491 193 5 13405 15531
subst 15485 135 17 15490 15532
mp 1292 15483 15533
intro 15534
mp 893 1634 15535
intro 15536
gen 15537
mp 196 15482 15538
intro 15539
dne 15540
mp 1295 1634 15541
intro 15542
= 112 113
= 1 1698
refl 1696
law 15546
subst 15545 1696 17 1702 15547
subst 15544 0 1 5157 15548
subst 4070 25 5 1634 15549
mp 37 1634 15550
intro 15551
dne 15552
mp 1295 1634 15553
intro 15554
mp 192 15543 15555
intro 15556
dne 15557
mp 1295 1634 15558
intro 15559
gen 15560
mp 107 1634 15561
intro 15562
dne 15563
intro 15564
intro 15565
gen 15566
gen 15567
mp 211 15481 15568
intro 15569
= 8 168
imp 15571 89
all 15572
imp 15573 89
imp 1330 15574
all 15575
imp 206 15576
all 15577
imp 97 89
imp 15579 14500
all 15580
ind 206
mp 97 1634 5164
intro 15583
dne 15584
intro 15585
gen 15586
mp 15581 15582 15587
= 25 369
imp 15589 89
all 15590
imp 15591 89
spec 175 1 1634
spec 174 17 15593
spec 15140 1 1634
= 633 6
imp 15596 89
all 15597
imp 15598 89
imp 706 15599
spec 175 17 1634
spec 15600 1 15601
mp 121 15602 1634
subst 1661 193 5 13405 15603
mp 1295 1634 15604
intro 15605
mp 358 15595 15606
mp 350 15594 15607
subst 14557 193 5 13405 15608
mp 15592 1634 15609
intro 15610
gen 15611
mp 196 15482 15612
intro 15613
dne 15614
mp 15574 1634 15615
intro 15616
spec 97 6 1634
subst 14484 0 1 5157 15618
mp 15574 1634 15619
intro 15620
mp 192 15617 15621
intro 15622
dne 15623
intro 15624
gen 15625
intro 15626
gen 15627
mp 15578 15588 15628
mp 207 15570 15629
intro 15630
imp 15433 89
= 6 193
imp 15633 89
all 15634
imp 15635 89
imp 15632 15636
imp 198 15637
all 15638
imp 15438 89
= 0 193
imp 15641 89
all 15642
imp 15643 89
imp 15640 15644
ind 198
mp 15438 1634 4294
intro 15647
dne 15648
intro 15649
mp 15645 15646 15650
= 193 193
spec 15634 1 1634
refl 193
law 15654
mp 15652 15653 15655
intro 15656
intro 15657
intro 15658
gen 15659
mp 15639 15651 15660
mp 199 15631 15661
intro 15662
mp 186 15467 1634
spec 110 1 1634
spec 109 5 15665
subst 2029 5 1 1634 2530
mp 2641 15666 15667
mp 204 15664 15668
mp 8123 8124 15669
intro 15670
intro 15671
gen 15672
gen 15673
mp 190 15663 15674
intro 15675
nz 1
law 15677
= 15431 12676
+ 1 6
= 15680 12705
= 6 0
imp 15681 15682
+ 1 168
= 15684 13
= 168 5
imp 15685 15686
all 15687
spec 46 193 1634
spec 15688 0 15689
spec 15683 5 15690
= 15448 1
= 1 1696
refl 12676
law 15694
subst 15693 12676 5 12680 15695
subst 12656 5 12676 15696 1634
+ 17 6305
= 15698 1
+ 17 302
= 15700 12665
spec 10395 51 10396
spec 15701 1 15702
subst 15699 11596 12653 12663 15703
= 15448 25
subst 15705 193 302 12719 15453
subst 15692 11595 12653 15704 15706
subst 15692 12653 7 12695 15707
subst 15692 7 12676 15697 15708
mp 15679 15691 15709
mp 15433 15678 15710
mp 89 1634 15711
intro 15712
gen 15713
mp 179 1634 15714
intro 15715
dne 15716
intro 15717
gen 15718
mp 182 15676 15719
intro 15720
spec 14839 1 1634
+ 369 5
= 15723 193
= 1 135
refl 25
law 15726
subst 15725 25 5 1634 15727
subst 2029 5 25 15728 2530
= 15723 1
+ 51 42
s 25
s 135
= 1 15733
= 15733 1
+ 42 51
+ 5 112
+ 15737 51
= 15738 1
+ 1 1685
spec 11597 17 11599
+ 1 1688
+ 5 1693
= 15743 8
refl 15742
law 15745
subst 15744 1688 1685 1692 15746
+ 15737 1
= 15748 10393
spec 22 17 10096
spec 15749 51 15750
subst 15739 15742 15740 15747 15751
subst 15739 15740 15731 15741 15752
s 42
= 1 15738
+ 42 0
s 15756
+ 15737 0
s 15758
= 15759 193
add0 42
law 15761
refl 15757
law 15763
subst 15760 15756 42 15762 15764
addS 42 0
law 15766
subst 15739 15757 15754 15765 15767
refl 15736
law 15769
subst 15755 15736 15754 15768 15770
= 15733 193
spec 1690 1 1691
refl 15732
law 15774
subst 15772 25 42 15773 15775
subst 15735 15754 15736 15771 15776
subst 15735 15736 15731 15753 15777
subst 15734 15732 15731 15778 15775
+ 6281 5
= 15780 1
+ 51 135
= 15782 302
refl 12665
law 15784
subst 15783 25 42 15773 15785
= 15518 15500
spec 12129 17 12130
spec 15787 1 15788
subst 15781 12665 15731 15786 15789
= 15723 13
refl 169
law 15792
subst 15791 168 1685 1720 15793
subst 15730 12664 15731 15790 15794
subst 15730 15731 15732 15779 15795
subst 15724 25 5 15729 15796
mp 170 15722 15797
intro 15798
mp 14841 1634 15799
intro 15800
gen 15801
mp 107 1634 15802
intro 15803
dne 15804
intro 15805
gen 15806
gen 15807
mp 176 15721 15808
intro 15809
spec 130 1 1634
+ 113 5
= 15812 18
= 10856 113
= 7699 112
imp 15814 15815
= 7577 8
= 7576 5
imp 15817 15818
all 15819
spec 40 113 1634
spec 15820 17 15821
spec 15816 5 15822
+ 7699 17
= 15824 1
+ 1 15737
+ 133 5
= 1 15827
= 15827 1
+ 17 127
+ 15830 5
= 15831 1
+ 5 1689
spec 32 112 10411
+ 17 7699
= 15835 25
refl 10393
law 15837
subst 15836 113 1689 15330 15838
+ 15830 1
+ 17 128
= 15840 15841
spec 10054 112 10055
spec 15842 1 15843
subst 15832 10393 15833 15839 15844
subst 15832 15833 15826 15834 15845
= 15827 13
spec 6316 5 6317
refl 159
law 15849
subst 15847 135 15737 15848 15850
subst 15829 15748 15826 15846 15851
subst 15828 159 15826 15852 15850
+ 1689 5
+ 15252 17
= 15855 1
+ 1 135
+ 5 133
= 15858 8
refl 15857
law 15860
subst 15859 135 15737 15848 15861
+ 15252 1
= 15863 10561
spec 22 112 10096
spec 15864 5 15865
subst 15856 15857 15826 15862 15866
= 15824 42
refl 15812
law 15869
subst 15868 113 1689 15330 15870
subst 15825 15854 15826 15867 15871
subst 15825 15826 159 15853 15872
subst 15825 159 18 1634 15873
mp 15813 15823 15874
mp 114 15811 15875
intro 15876
mp 132 1634 15877
intro 15878
gen 15879
mp 162 1634 15880
intro 15881
dne 15882
intro 15883
gen 15884
gen 15885
gen 15886
mp 167 15810 15887
intro 15888
= 6222 146
imp 15890 89
all 15891
imp 15892 89
= 6234 6064
imp 15894 89
all 15895
imp 15896 89
+ 1724 2639
+ 6064 15898
= 15899 146
spec 15895 15898 1634
+ 1734 64
+ 6083 15902
= 15903 2995
= 1 9945
refl 546
law 15906
subst 15905 546 127 1634 15907
subst 4072 127 546 15908 4074
* 9945 5
+ 1734 15910
+ 6083 15911
* 9945 1
= 15912 15913
= 1 7699
refl 113
law 15916
subst 15915 113 17 1634 15917
subst 4064 17 113 15918 4066
= 15912 1
+ 1724 10904
+ 4461 15921
+ 64 15922
* 546 113
* 9945 7699
= 1 15925
= 15925 1
+ 5 435
* 15928 1689
+ 17 583
* 15930 15252
= 15931 1
+ 64 1724
+ 4461 10904
+ 15933 15934
+ 2961 1734
* 127 583
+ 3880 15937
+ 15936 15938
= 15939 1
+ 1724 15934
+ 64 15941
+ 1734 15938
+ 2961 15943
= 15944 10807
+ 1734 10024
+ 3880 1739
= 15946 15947
spec 13112 4461 13113
spec 15948 10904 15949
refl 15942
law 15951
subst 15945 15941 15922 15950 15952
+ 15936 1
= 15954 15352
spec 10924 1724 10925
spec 15955 15934 15956
subst 15940 15942 15923 15953 15957
* 5 1689
* 435 1689
+ 15959 15960
* 17 15252
* 583 15252
+ 15962 15963
= 15964 1
+ 15933 15960
+ 15936 15963
= 15967 15954
= 15963 1
+ 10311 6064
+ 3888 6083
= 15971 1
+ 4461 6064
+ 3880 6083
= 15974 10024
spec 2972 112 2973
refl 15973
law 15977
subst 15975 6064 10904 15976 15978
+ 1 6083
= 15971 15980
refl 15970
law 15982
subst 15981 10311 4461 10625 15983
subst 15972 15973 15934 15979 15984
* 583 8
+ 3888 2944
= 15986 15987
* 590 8
+ 3005 2943
= 15989 15990
all 15991
spec 74 435 1634
spec 15992 1 15993
spec 15988 112 15994
subst 15969 15970 15934 15985 15995
refl 15966
law 15997
subst 15968 15960 15934 15996 15998
+ 1 15963
= 15964 16000
= 15962 1
+ 59 1724
+ 69 1734
= 16004 6135
refl 16003
law 16006
subst 16005 59 64 4085 16007
spec 10164 1 10165
spec 72 112 16009
subst 16002 16003 15933 16008 16010
refl 15961
law 16012
subst 16001 15959 15933 16011 16013
subst 15965 15966 15935 15999 16014
* 15930 1
+ 70 2944
= 16016 16017
* 135 1
+ 324 59
= 16019 16020
all 16021
spec 80 5 1634
spec 16022 435 16023
spec 16018 1689 16024
subst 15932 15961 15935 16015 16025
subst 15932 15935 15923 15958 16026
* 15928 113
* 15930 7699
= 16029 16016
refl 16028
law 16031
subst 16030 113 1689 15330 16032
* 1 7699
= 15925 16034
spec 10258 5 10259
refl 15924
law 16037
subst 16035 546 15928 16036 16038
subst 15927 16028 15929 16033 16039
subst 15927 15929 15923 16027 16040
subst 15926 15924 15923 16041 16038
+ 4461 1724
+ 64 16043
+ 10904 16044
+ 3880 1734
+ 2961 16046
+ 15937 16047
= 16048 1
+ 10904 16043
+ 64 16050
+ 15937 16046
+ 2961 16052
= 16053 10807
= 16052 1
+ 10904 1724
+ 4461 16056
+ 15937 1734
+ 3880 16058
= 16059 10024
+ 15937 1
+ 1 15937
= 16061 16062
spec 15 10904 1634
spec 16063 1724 16064
refl 16057
law 16066
subst 16060 16056 15921 16065 16067
+ 15937 10024
+ 3880 16061
= 16069 16070
* 435 590
+ 16072 8
+ 16072 1
+ 5 16074
= 16073 16075
all 16076
spec 34 10904 1634
spec 16077 4461 16078
spec 16071 1724 16079
subst 16055 16057 15922 16068 16080
refl 16051
law 16082
subst 16054 16050 15922 16081 16083
+ 15937 10807
+ 2961 16061
= 16085 16086
spec 16077 64 16078
spec 16087 16043 16088
subst 16049 16051 15923 16084 16089
* 546 1
+ 1724 16091
+ 10904 16092
+ 15937 15911
= 16094 16061
= 15911 1
+ 64 4461
+ 1724 16097
+ 2961 3880
+ 1734 16099
= 16100 1
+ 1724 4461
+ 64 16102
+ 1734 3880
+ 2961 16104
= 16105 10807
spec 6136 4461 6137
refl 16103
law 16108
subst 16106 16102 16043 16107 16109
spec 15353 4461 15354
subst 16101 16103 16044 16110 16111
= 15911 1739
= 15910 1
* 15928 1
* 15930 5
= 16116 1
+ 59 10311
+ 69 3888
= 16119 1
+ 64 10311
+ 2961 3888
= 16122 10807
refl 16121
law 16124
subst 16123 10311 4461 10625 16125
= 16119 10629
refl 16118
law 16128
subst 16127 59 64 4085 16129
subst 16120 16121 16097 16126 16130
spec 16018 1 16024
subst 16117 16118 16097 16131 16132
= 15910 64
refl 16091
law 16135
subst 16134 546 15928 16036 16136
subst 16114 16115 16097 16133 16137
refl 16092
law 16139
subst 16113 16091 16097 16138 16140
subst 16096 16098 16044 16112 16141
refl 16093
law 16143
subst 16095 16092 16044 16142 16144
+ 1 15911
= 15912 16146
+ 6064 16092
refl 16148
law 16149
subst 16147 6064 10904 15976 16150
subst 15920 16093 16045 16145 16151
subst 15920 16045 15923 16090 16152
subst 15920 15923 15924 16042 16153
subst 15914 113 17 15919 16154
subst 15904 546 127 15909 16155
mp 15900 15901 16156
intro 16157
mp 15897 1634 16158
intro 16159
gen 16160
mp 116 1634 16161
intro 16162
dne 16163
mp 15893 1634 16164
intro 16165
gen 16166
mp 131 1634 16167
intro 16168
dne 16169
intro 16170
intro 16171
gen 16172
gen 16173
gen 16174
gen 16175
mp 158 15889 16176
intro 16177
+ 1205 1
= 16179 133
imp 16180 89
all 16181
imp 16182 89
+ 4118 1
= 16184 1205
imp 16185 89
all 16186
imp 16187 89
+ 1205 8
= 16189 133
spec 16186 8 1634
+ 4118 18
= 16192 1689
+ 9945 1
= 16192 16194
= 16192 1
+ 112 435
+ 5 16197
+ 1 16198
+ 546 113
+ 9945 7699
= 1 16201
= 16201 1
+ 15928 1689
+ 15930 15252
= 16205 1
+ 1 16197
+ 5 16207
spec 32 16197 10411
+ 435 1689
+ 5 16210
+ 583 15252
+ 17 16212
= 16213 25
= 16212 1
+ 1 1205
+ 5 4118
= 16217 8
spec 10258 112 10259
refl 16216
law 16220
subst 16218 1205 16197 16219 16221
+ 583 8
+ 5 1058
= 16223 16224
+ 590 8
+ 5 2049
= 16226 16227
all 16228
spec 34 435 1634
spec 16229 1 16230
spec 16225 112 16231
subst 16215 16216 16207 16222 16232
refl 16211
law 16234
subst 16214 16210 16207 16233 16235
+ 15930 1
+ 17 1058
= 16237 16238
spec 10054 435 10055
spec 16239 1689 16240
subst 16206 16211 16208 16236 16241
subst 16206 16208 16199 16209 16242
+ 15928 113
+ 15930 7699
= 16245 16237
refl 16244
law 16247
subst 16246 113 1689 15330 16248
+ 1 7699
= 16201 16250
refl 16200
law 16252
subst 16251 546 15928 16036 16253
subst 16203 16244 16204 16249 16254
subst 16203 16204 16199 16243 16255
subst 16202 16200 16199 16256 16253
+ 16197 13
+ 127 583
+ 16259 10105
= 16260 1
+ 1 15928
+ 112 16262
+ 5 15930
+ 127 16264
= 16265 1
+ 112 15928
+ 1 16267
+ 127 15930
+ 5 16269
= 16270 8
+ 127 25
= 16272 15841
spec 10552 5 10553
spec 16273 435 16274
refl 16268
law 16276
subst 16271 16267 16198 16275 16277
spec 10562 15928 10563
subst 16266 16268 16199 16278 16279
+ 435 13
+ 112 16281
+ 583 10105
+ 127 16283
= 16284 128
= 16283 1
+ 1 546
+ 5 9945
= 16288 8
refl 16287
law 16290
subst 16289 546 15928 16036 16291
spec 16225 5 16231
subst 16286 16287 16262 16292 16293
refl 16282
law 16295
subst 16285 16281 16262 16294 16296
+ 16259 1
+ 127 1058
= 16298 16299
+ 546 1
= 16301 10549
all 16302
spec 23 112 1634
spec 16303 435 16304
spec 16300 13 16305
subst 16261 16282 16263 16297 16306
subst 16261 16263 16199 16280 16307
+ 16197 8
+ 16259 18
= 16310 16298
refl 16309
law 16312
subst 16311 8 13 10353 16313
+ 1 18
= 16192 16315
refl 16189
law 16317
subst 16316 1205 16197 16219 16318
subst 16196 16309 16258 16314 16319
subst 16196 16258 16199 16308 16320
subst 16196 16199 16200 16257 16321
subst 16195 113 17 15919 16322
subst 16193 546 127 15909 16323
mp 16190 16191 16324
intro 16325
mp 16188 1634 16326
intro 16327
gen 16328
mp 116 1634 16329
intro 16330
dne 16331
mp 16183 1634 16332
intro 16333
gen 16334
mp 131 1634 16335
intro 16336
dne 16337
intro 16338
intro 16339
gen 16340
gen 16341
gen 16342
gen 16343
mp 145 16178 16344
intro 16345
= 10560 17
spec 14754 8 1634
+ 435 18
= 16349 1
= 16349 13
= 1 7576
subst 16352 7699 112 1634 7706
refl 112
law 16354
subst 11921 112 7699 16353 16355
+ 1 15252
+ 7576 5
= 1 16358
= 16358 1
+ 7883 5
= 16361 1
+ 5 4666
spec 32 127 10411
+ 17 546
= 16365 25
spec 10320 1 10321
refl 10561
law 16368
subst 16366 128 4666 16367 16369
+ 7883 1
+ 17 1809
= 16371 16372
spec 10054 127 10055
spec 16373 1 16374
subst 16362 10561 16363 16370 16375
subst 16362 16363 16357 16364 16376
= 16358 13
spec 10320 5 10321
refl 10856
law 16380
subst 16378 7699 15252 16379 16381
subst 16360 15863 16357 16377 16382
subst 16359 10856 16357 16383 16381
+ 127 13
+ 435 10105
= 16386 1
+ 5 7576
= 16388 8
refl 16250
law 16390
subst 16389 7699 15252 16379 16391
all 16225
spec 34 127 1634
spec 16393 1 16394
spec 10551 5 16395
subst 16387 16250 16357 16392 16396
= 16349 1809
refl 10560
law 16399
subst 16398 8 13 10353 16400
subst 16350 16385 16357 16397 16401
subst 16350 16357 10856 16384 16402
subst 16351 7699 112 16356 16403
subst 16350 113 17 15919 16404
mp 16347 16348 16405
intro 16406
mp 14756 1634 16407
intro 16408
gen 16409
mp 116 1634 16410
intro 16411
dne 16412
mp 9622 1634 16413
intro 16414
gen 16415
mp 116 1634 16416
intro 16417
dne 16418
intro 16419
intro 16420
gen 16421
gen 16422
gen 16423
mp 126 16346 16424
intro 16425
= 12676 1
spec 106 0 1634
= 1696 1
subst 16429 5 1 1634 12680
mp 16427 16428 16430
intro 16431
intro 16432
gen 16433
gen 16434
mp 111 16426 16435
intro 16436
= 6139 193
spec 100 51 1634
= 1 6
subst 16440 193 302 12719 15655
subst 12704 302 193 16441 12702
mp 16438 16439 16442
intro 16443
gen 16444
mp 103 16437 16445
intro 16446
spec 95 1 1634
spec 3 1 1634
mp 3 16448 16449
intro 16450
gen 16451
mp 98 16447 16452
intro 16453
= 12705 1
spec 90 0 1634
mp 16455 16456 12709
intro 16457
gen 16458
mp 93 16454 16459
intro 16460
* 69 193
* 17 221
= 16462 16463
imp 84 16464
all 16465
* 5 4081
= 4086 16467
ind 84
* 5 0
= 6028 70
= 1 16470
mul0 1
law 16473
refl 4081
law 16475
subst 16472 4081 0 16474 16476
refl 16470
law 16478
subst 16471 0 4081 16477 16479
= 1 6028
mul0 5
law 16482
subst 16481 16470 0 16483 16479
subst 2896 16470 16467 16480 16484
mul0 59
law 16486
subst 4077 0 16467 16485 16487
mp 16468 16469 16488
* 419 6
= 16490 1
+ 82 69
* 419 5
+ 16493 419
= 16494 1
+ 83 69
+ 13328 419
= 16497 1
+ 59 5
* 17 16499
+ 69 17
* 112 16501
= 16502 324
= 1 15226
mulS 5 1
law 16505
refl 221
law 16507
subst 16504 221 16499 16506 16508
refl 16500
law 16510
subst 16503 16499 221 16509 16511
= 1 16502
+ 69 1
* 112 16514
+ 13328 324
= 16515 16516
spec 10990 59 10991
spec 16517 5 16518
subst 16513 16500 16496 16519 16511
subst 16498 16500 16463 16512 16520
= 16494 12462
refl 16492
law 16523
subst 16522 82 83 1634 16524
subst 16495 16496 16463 16521 16525
mulS 69 1
law 16527
subst 16491 16492 16463 16526 16528
intro 16529
gen 16530
mp 16466 16489 16531
gen 16532
gen 16533
mp 87 16461 16534
intro 16535
+ 112 17
* 16537 5
= 16538 1
* 1 18
* 5 16537
= 16541 1
+ 1760 64
+ 1724 2961
= 16544 1
+ 70 64
+ 148 2961
= 16547 5977
spec 66 1 1634
spec 65 5 16549
refl 16546
law 16551
subst 16548 64 59 16550 16552
= 16544 15306
spec 65 17 16549
refl 16543
law 16556
subst 16554 1760 70 16555 16557
subst 16545 16546 77 16553 16558
* 5 113
+ 1724 59
= 16560 16561
spec 73 17 10201
spec 16562 5 16563
subst 16542 16543 77 16559 16564
* 16537 1
* 1 16537
= 16566 16567
spec 66 18 1634
spec 16568 1 16569
subst 16539 16540 77 16565 16570
gen 16571
gen 16572
gen 16573
mp 81 16536 16574
intro 16575
* 17 15431
+ 69 220
= 16577 16578
imp 72 16579
all 16580
* 5 12705
+ 59 16470
= 16582 16583
ind 72
* 17 12676
= 16586 1
= 69 1
+ 59 0
+ 69 0
= 16590 16514
refl 16589
law 16592
subst 16591 0 16470 16484 16593
= 1 16590
add0 59
law 16596
subst 16595 16589 59 16597 16593
subst 16588 16589 16583 16594 16598
= 16586 70
refl 16582
law 16601
subst 16600 12705 1 12709 16602
subst 16587 59 16583 16599 16603
mp 16584 16585 16604
* 112 15448
= 16606 1
* 17 9
* 112 15446
= 16609 1
+ 68 17
* 112 18
+ 16612 112
= 16613 1
+ 71 17
+ 419 148
+ 16616 112
= 16617 1
+ 70 17
+ 69 16619
+ 148 112
+ 419 16621
+ 419 1
= 16622 16623
mulS 17 1
law 16625
subst 15146 220 16619 16626 15148
refl 16620
law 16628
subst 16624 16619 220 16627 16629
+ 16616 1
+ 419 5977
= 16631 16632
+ 2553 5
+ 16634 1
+ 2553 8
= 16635 16636
all 16637
spec 23 69 1634
spec 16638 70 16639
spec 16633 17 16640
subst 16618 16620 16578 16630 16641
= 16613 1689
refl 16611
law 16644
subst 16643 68 71 1634 16645
subst 16614 16615 16578 16642 16646
mulS 17 8
law 16648
subst 16610 16611 16578 16647 16649
= 16606 324
refl 16577
law 16652
subst 16651 15431 9 15451 16653
subst 16607 16608 16578 16650 16654
intro 16655
gen 16656
mp 16581 16605 16657
gen 16658
gen 16659
mp 75 16576 16660
intro 16661
= 221 14187
imp 65 16663
all 16664
= 4081 48
ind 65
= 16470 1
* 0 5
= 1 16669
spec 49 1 1634
refl 48
law 16672
subst 16670 48 0 16671 16673
subst 16668 0 48 16674 16474
mp 16666 16667 16675
= 15226 1
= 16501 1
+ 64 5
= 1 7039
spec 62 1 1634
spec 61 5 16681
refl 14187
law 16683
subst 16680 14187 16679 16682 16684
= 16501 42
refl 16499
law 16687
subst 16686 59 64 1634 16688
subst 16678 16679 14187 16685 16689
subst 16677 16499 14187 16690 16506
intro 16691
gen 16692
mp 16665 16676 16693
gen 16694
mp 67 16662 16695
intro 16696
* 6 193
+ 221 193
= 16698 16699
imp 61 16700
all 16701
+ 4081 0
= 14310 16703
ind 61
= 14314 1
+ 16470 0
= 1 16707
add0 4081
law 16709
refl 16703
law 16711
subst 16708 16703 4081 16710 16712
subst 2896 4081 16703 16713 16477
subst 16706 0 16703 16714 14318
mp 16704 16705 16715
* 168 6
= 16717 1
+ 267 168
= 16719 1
+ 60 6
+ 69 5
+ 16722 168
= 16723 1
+ 60 5
s 16725
+ 16722 17
s 16727
= 16728 1
+ 16499 1
s 16730
+ 16501 5
s 16732
= 16733 1
+ 16499 193
+ 16501 6
= 16736 15680
refl 16735
law 16738
subst 16737 16499 221 16509 16739
= 1 16736
addS 16499 1
law 16742
subst 16741 16735 16731 16743 16739
subst 16734 16735 16699 16740 16744
= 16728 193
+ 16722 1
+ 16514 5
= 16747 16748
+ 516 1
+ 16623 5
= 16750 16751
all 16752
spec 29 59 1634
spec 16753 1 16754
spec 16749 5 16755
refl 16726
law 16757
subst 16746 16725 16730 16756 16758
subst 16729 16731 16699 16745 16759
addS 60 5
law 16761
subst 16724 16726 16699 16760 16762
= 16719 15684
subst 16764 58 60 1634 14438
subst 16720 16721 16699 16763 16765
mulS 6 1
law 16767
subst 16718 14436 16699 16766 16768
intro 16769
gen 16770
mp 16702 16716 16771
gen 16772
mp 63 16697 16773
intro 16774
* 51 193
= 16776 193
imp 56 16777
all 16778
* 51 0
= 16780 0
ind 56
mul0 51
law 16783
mp 16781 16782 16784
* 51 6
= 16786 1
+ 55 51
+ 233 51
= 16789 1
+ 55 0
s 16791
+ 233 0
s 16793
= 16794 1
s 55
= 234 193
refl 16796
law 16798
subst 16797 55 1 1634 16799
= 16794 193
add0 55
law 16802
refl 16792
law 16804
subst 16801 16791 55 16803 16805
subst 16795 16796 193 16800 16806
addS 55 0
law 16808
subst 16790 16792 193 16807 16809
mulS 51 1
law 16811
subst 16787 16788 193 16810 16812
intro 16813
gen 16814
mp 16779 16785 16815
mp 57 16775 16816
intro 16817
= 10147 1
+ 4081 1
+ 16470 5
= 16821 1
= 16821 13
refl 16820
law 16824
subst 16823 4081 0 16474 16825
subst 16822 2 1 16449 16826
mulS 1 0
law 16828
subst 16819 16820 1 16827 16829
gen 16830
mp 54 16818 16831
intro 16832
* 0 193
= 16834 0
imp 49 16835
all 16836
* 0 0
= 16838 0
ind 49
mul0 0
law 16841
mp 16839 16840 16842
* 0 6
= 16844 1
+ 48 0
+ 16669 0
= 16847 1
add0 48
law 16849
subst 16848 48 0 1634 16850
mulS 0 1
law 16852
subst 16845 16846 0 16851 16853
intro 16854
gen 16855
mp 16837 16843 16856
mp 50 16833 16857
intro 16858
= 113 25
imp 16860 2886
= 128 8
imp 16862 15159
all 16863
spec 40 17 1634
spec 16864 5 16865
spec 16861 1 16866
= 135 1
= 15737 1
spec 14 5 12701
subst 16869 13 8 16870 1634
subst 16868 42 8 16871 15773
mp 36 16867 16872
intro 16873
gen 16874
gen 16875
gen 16876
mp 47 16859 16877
intro 16878
+ 17 193
= 16880 15431
imp 16881 37
imp 38 16882
all 16883
= 12676 12705
imp 16885 104
ind 38
subst 16429 12705 1 12709 1634
subst 2603 12676 1 16888 15696
intro 16889
mp 16886 16887 16890
= 15732 9
inj 25 8
law 16893
+ 112 6
= 16895 1
subst 16896 15431 9 15451 1634
= 1 16895
addS 17 1
law 16899
refl 16880
law 16901
subst 16898 16880 15732 16900 16902
subst 15735 16880 9 16897 16903
mp 16892 16894 16904
mp 36 1634 16905
intro 16906
intro 16907
gen 16908
mp 16884 16891 16909
gen 16910
gen 16911
mp 41 16879 16912
intro 16913
+ 112 18
= 16915 1
+ 16537 5
= 16917 1
+ 10105 1
+ 17 112
+ 16920 1
= 16921 10834
spec 10054 17 10055
spec 16922 1 16923
= 16917 13
spec 1690 5 1691
refl 19
law 16927
subst 16925 18 10105 16926 16928
subst 16918 16919 31 16924 16929
= 1 16917
+ 16537 1
= 16932 10833
spec 10858 5 10859
spec 16933 1 16934
subst 16931 19 20 16935 16928
subst 16916 19 31 16930 16936
gen 16937
gen 16938
gen 16939
mp 35 16914 16940
intro 16941
+ 17 13
+ 135 17
= 1 16944
spec 10858 1 10859
spec 10053 5 16946
refl 26
law 16948
subst 16945 26 16943 16947 16949
= 16915 113
refl 20
law 16952
subst 16951 8 13 10353 16953
subst 16916 16943 26 16950 16954
subst 16918 20 26 16955 16935
gen 16956
gen 16957
gen 16958
mp 30 16942 16959
intro 16960
+ 18 193
+ 17 15431
= 16962 16963
imp 21 16964
all 16965
+ 8 0
+ 5 12705
= 16967 16968
ind 21
+ 18 0
= 16971 1
= 18 25
= 1 12676
refl 12705
law 16975
subst 16974 12705 1 12709 16976
refl 8
law 16978
subst 16973 1 12705 16977 16979
add0 8
law 16981
subst 16972 8 16968 16980 16982
mp 16969 16970 16983
+ 16537 6
= 16985 1
s 19
s 16917
= 16988 1
s 20
s 16915
= 16991 1
+ 17 9
+ 112 15446
= 16994 113
refl 16993
law 16996
subst 16995 9 15431 15454 16997
= 1 16994
addS 17 8
law 17000
subst 16999 16993 16990 17001 16997
subst 16992 16993 16963 16998 17002
= 16988 193
refl 16987
law 17005
subst 17004 19 20 1634 17006
subst 16989 16990 16963 17003 17007
addS 18 1
law 17009
subst 16986 16987 16963 17008 17010
intro 17011
gen 17012
mp 16966 16984 17013
gen 17014
gen 17015
mp 24 16961 17016
intro 17017
= 15431 12648
imp 14 17019
all 17020
= 12705 2
ind 14
+ 0 5
= 1 17024
refl 2
law 17026
subst 17025 2 1 16449 17027
subst 16427 1 2 17028 12709
mp 17022 17023 17029
s 13
= 1 12651
spec 11 1 1634
spec 10 5 17033
subst 17032 12648 17031 17034 12721
= 15446 193
refl 9
law 17037
subst 17036 8 13 1634 17038
subst 15447 17031 12648 17035 17039
subst 15692 9 12648 17040 15451
intro 17041
gen 17042
mp 17021 17030 17043
gen 17044
mp 16 17018 17045
intro 17046
+ 6 193
s 15431
= 17048 17049
imp 10 17050
all 17051
+ 193 0
= 17053 12706
ind 10
+ 6 0
= 17056 1
subst 15633 1 12705 16977 15655
add0 193
law 17059
subst 17057 193 12706 17058 17060
mp 17054 17055 17061
+ 168 6
= 17063 1
s 7
s 12654
= 17066 1
s 9
s 15446
= 17069 193
refl 17068
law 17071
subst 17070 9 15431 15454 17072
= 17066 193
refl 17065
law 17075
subst 17074 7 9 1634 17076
subst 17067 17068 17049 17073 17077
addS 6 1
law 17079
subst 17064 17065 17049 17078 17080
intro 17081
gen 17082
mp 17052 17062 17083
gen 17084
mp 12 17047 17085
intro 17086
+ 0 193
= 17088 193
imp 3 17089
all 17090
+ 0 0
= 17092 0
ind 3
add0 0
law 17095
mp 17093 17094 17096
+ 0 6
= 17098 1
s 2
s 17024
= 17101 193
refl 17100
law 17103
subst 17102 2 1 1634 17104
addS 0 1
law 17106
subst 17099 17100 193 17105 17107
intro 17108
gen 17109
mp 17091 17097 17110
mp 4 17087 17111"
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 7
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 7 result9
    (link Peanis.Theory.pa target part9.rest 1 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n1) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n1)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n1) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n1) * n7))) + n4)))))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n3 = (n4 * n5)))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))))))) :=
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
