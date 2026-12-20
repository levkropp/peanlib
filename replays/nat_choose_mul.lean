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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n9
s 9
+ 10 1
v n8
= 11 12
imp 13 5
all 14
imp 15 5
v n5
z
= 17 18
imp 16 19
+ 12 1
= 21 9
imp 22 5
all 23
imp 24 5
v n11
v n3
+ 26 27
v n12
= 28 29
s 18
s 31
+ 32 1
* 31 0
s 34
= 33 35
imp 36 5
all 37
imp 38 5
* 1 35
+ 40 31
= 3 41
imp 42 5
all 43
imp 44 5
imp 45 5
imp 39 46
imp 47 5
s 3
+ 49 1
v n17
= 50 51
imp 52 5
all 53
imp 54 5
s 0
+ 56 1
* 49 27
s 58
= 57 59
imp 60 5
all 61
imp 62 5
v n4
* 1 59
+ 65 0
= 64 66
imp 67 5
all 68
imp 69 5
imp 70 5
imp 63 71
imp 72 5
* 49 0
s 74
+ 75 1
s 49
* 77 27
s 78
= 76 79
imp 80 5
all 81
imp 82 5
* 1 79
+ 84 74
= 64 85
imp 86 5
all 87
imp 88 5
imp 89 5
imp 83 90
imp 91 5
imp 73 92
imp 55 93
all 94
all 95
s 17
+ 97 1
v n15
s 99
* 100 0
s 101
= 98 102
imp 103 5
all 104
imp 105 5
* 1 102
+ 107 17
= 3 108
imp 109 5
all 110
imp 111 5
imp 112 5
imp 106 113
imp 114 5
imp 115 5
imp 96 116
imp 117 5
imp 118 5
imp 48 119
imp 120 5
imp 121 5
all 122
imp 123 5
imp 124 5
all 125
imp 126 5
v n16
= 50 128
imp 129 5
all 130
imp 131 5
imp 132 93
all 133
all 134
s 64
+ 136 1
v n14
s 138
* 139 0
s 140
= 137 141
imp 142 5
all 143
imp 144 5
* 1 141
+ 146 64
= 3 147
imp 148 5
all 149
imp 150 5
imp 151 5
imp 145 152
imp 153 5
imp 154 5
imp 135 155
imp 156 5
imp 157 5
imp 48 158
imp 159 5
imp 160 5
all 161
imp 162 5
imp 163 5
all 164
imp 165 5
= 50 12
imp 167 5
all 168
imp 169 5
imp 170 93
all 171
all 172
s 27
+ 174 1
v n6
s 176
* 177 0
s 178
= 175 179
imp 180 5
all 181
imp 182 5
* 1 179
+ 184 27
= 3 185
imp 186 5
all 187
imp 188 5
imp 189 5
imp 183 190
imp 191 5
imp 192 5
imp 173 193
imp 194 5
imp 195 5
imp 48 196
imp 197 5
imp 198 5
all 199
imp 200 5
imp 201 5
all 202
imp 203 5
* 0 1
* 205 9
= 206 3
imp 207 5
imp 204 208
imp 209 5
imp 210 5
imp 166 211
imp 212 5
imp 213 5
imp 127 214
imp 215 5
imp 216 5
imp 30 217
imp 218 5
imp 219 5
all 220
imp 221 5
imp 222 5
all 223
imp 224 5
imp 225 5
all 226
imp 227 5
imp 228 5
all 229
imp 230 5
imp 25 231
imp 232 5
imp 20 233
imp 234 5
s 12
+ 236 1
v n7
= 237 238
imp 239 5
all 240
imp 241 5
= 64 18
imp 242 243
+ 238 1
= 245 12
imp 246 5
all 247
imp 248 5
v n10
+ 250 27
= 251 26
= 98 141
imp 253 5
all 254
imp 255 5
+ 146 17
= 3 257
imp 258 5
all 259
imp 260 5
imp 261 5
imp 256 262
imp 263 5
imp 264 5
imp 135 265
imp 266 5
imp 267 5
imp 48 268
imp 269 5
imp 270 5
all 271
imp 272 5
imp 273 5
all 274
imp 275 5
= 50 99
imp 277 5
all 278
imp 279 5
imp 280 93
all 281
all 282
v n13
s 284
* 285 0
s 286
= 137 287
imp 288 5
all 289
imp 290 5
* 1 287
+ 292 64
= 3 293
imp 294 5
all 295
imp 296 5
imp 297 5
imp 291 298
imp 299 5
imp 300 5
imp 283 301
imp 302 5
imp 303 5
imp 48 304
imp 305 5
imp 306 5
all 307
imp 308 5
imp 309 5
all 310
imp 311 5
* 205 12
= 313 3
imp 314 5
imp 204 315
imp 316 5
imp 317 5
imp 312 318
imp 319 5
imp 320 5
imp 276 321
imp 322 5
imp 323 5
imp 252 324
imp 325 5
imp 326 5
all 327
imp 328 5
imp 329 5
all 330
imp 331 5
imp 332 5
all 333
imp 334 5
imp 335 5
all 336
imp 337 5
imp 249 338
imp 339 5
imp 244 340
imp 341 5
= 11 238
imp 343 5
all 344
imp 345 5
= 27 18
imp 346 347
= 245 9
imp 349 5
all 350
imp 351 5
= 251 29
* 205 238
= 354 3
imp 355 5
imp 204 356
imp 357 5
imp 358 5
imp 312 359
imp 360 5
imp 361 5
imp 127 362
imp 363 5
imp 364 5
imp 353 365
imp 366 5
imp 367 5
all 368
imp 369 5
imp 370 5
all 371
imp 372 5
imp 373 5
all 374
imp 375 5
imp 376 5
all 377
imp 378 5
imp 352 379
imp 380 5
imp 348 381
imp 382 5
+ 176 3
= 384 12
imp 352 385
+ 9 1
= 387 238
imp 388 5
all 389
imp 390 5
= 3 18
imp 391 392
imp 393 5
imp 386 394
imp 395 5
+ 176 0
= 397 238
imp 249 398
= 21 238
imp 400 5
all 401
imp 402 5
= 0 18
imp 403 404
imp 405 5
imp 399 406
imp 407 5
= 175 3
imp 409 5
all 410
imp 411 5
= 1 18
imp 412 413
+ 3 1
= 415 27
imp 416 5
all 417
imp 418 5
+ 17 27
= 420 176
= 50 26
imp 422 5
all 423
imp 424 5
imp 425 93
all 426
all 427
* 10 0
s 429
= 98 430
imp 431 5
all 432
imp 433 5
* 1 430
+ 435 17
= 3 436
imp 437 5
all 438
imp 439 5
imp 440 5
imp 434 441
imp 442 5
imp 443 5
imp 428 444
imp 445 5
imp 446 5
imp 48 447
imp 448 5
imp 449 5
all 450
imp 451 5
imp 452 5
all 453
imp 454 5
= 50 250
imp 456 5
all 457
imp 458 5
imp 459 93
all 460
all 461
* 236 0
s 463
= 137 464
imp 465 5
all 466
imp 467 5
* 1 464
+ 469 64
= 3 470
imp 471 5
all 472
imp 473 5
imp 474 5
imp 468 475
imp 476 5
imp 477 5
imp 462 478
imp 479 5
imp 480 5
imp 48 481
imp 482 5
imp 483 5
all 484
imp 485 5
imp 486 5
all 487
imp 488 5
* 205 64
= 490 3
imp 491 5
imp 204 492
imp 493 5
imp 494 5
imp 489 495
imp 496 5
imp 497 5
imp 455 498
imp 499 5
imp 500 5
imp 421 501
imp 502 5
imp 503 5
all 504
imp 505 5
imp 506 5
all 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 419 515
imp 516 5
imp 414 517
imp 518 5
* 17 64
* 27 1
= 520 521
imp 519 522
imp 408 523
imp 396 524
imp 383 525
imp 342 526
imp 235 527
all 528
all 529
all 530
all 531
all 532
all 533
imp 8 534
all 535
all 536
all 537"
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
s 112
+ 238 1
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 191
= 25 112
imp 245 89
all 246
imp 247 89
v n5
+ 249 112
v n6
= 250 251
s 51
+ 253 1
* 51 5
s 255
= 254 256
imp 257 89
all 258
imp 259 89
* 1 256
+ 261 51
= 17 262
imp 263 89
all 264
imp 265 89
imp 266 89
imp 260 267
imp 268 89
v n11
= 169 270
imp 271 89
all 272
imp 273 89
* 168 112
s 275
= 7 276
imp 277 89
all 278
imp 279 89
* 1 276
+ 281 5
= 127 282
imp 283 89
all 284
imp 285 89
imp 286 89
imp 280 287
imp 288 89
* 168 5
s 290
+ 291 1
s 168
* 293 112
s 294
= 292 295
imp 296 89
all 297
imp 298 89
* 1 295
+ 300 290
= 127 301
imp 302 89
all 303
imp 304 89
imp 305 89
imp 299 306
imp 307 89
imp 289 308
imp 274 309
all 310
all 311
s 249
+ 313 1
v n9
s 315
* 316 5
s 317
= 314 318
imp 319 89
all 320
imp 321 89
* 1 318
+ 323 249
= 17 324
imp 325 89
all 326
imp 327 89
imp 328 89
imp 322 329
imp 330 89
imp 331 89
imp 312 332
imp 333 89
imp 334 89
imp 269 335
imp 336 89
imp 337 89
all 338
imp 339 89
imp 340 89
all 341
imp 342 89
v n10
= 169 344
imp 345 89
all 346
imp 347 89
imp 348 309
all 349
all 350
s 127
+ 352 1
v n8
s 354
* 355 5
s 356
= 353 357
imp 358 89
all 359
imp 360 89
* 1 357
+ 362 127
= 17 363
imp 364 89
all 365
imp 366 89
imp 367 89
imp 361 368
imp 369 89
imp 370 89
imp 351 371
imp 372 89
imp 373 89
imp 269 374
imp 375 89
imp 376 89
all 377
imp 378 89
imp 379 89
all 380
imp 381 89
= 169 354
imp 383 89
all 384
imp 385 89
imp 386 309
all 387
all 388
s 251
* 390 5
s 391
= 239 392
imp 393 89
all 394
imp 395 89
* 1 392
+ 397 112
= 17 398
imp 399 89
all 400
imp 401 89
imp 402 89
imp 396 403
imp 404 89
imp 405 89
imp 389 406
imp 407 89
imp 408 89
imp 269 409
imp 410 89
imp 411 89
all 412
imp 413 89
imp 414 89
all 415
imp 416 89
* 59 127
= 418 17
imp 419 89
imp 417 420
imp 421 89
imp 422 89
imp 382 423
imp 424 89
imp 425 89
imp 343 426
imp 427 89
imp 428 89
imp 252 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 434 89
all 435
imp 436 89
imp 437 89
all 438
imp 439 89
imp 440 89
all 441
imp 442 89
imp 248 443
imp 444 89
imp 244 445
imp 446 89
imp 447 191
imp 243 448
all 449
all 450
all 451
imp 186 89
imp 453 204
all 454
all 455
= 169 0
imp 457 89
all 458
imp 459 89
imp 460 309
all 461
all 462
imp 269 89
imp 463 464
imp 465 89
imp 466 89
imp 269 467
imp 468 89
imp 469 89
all 470
imp 471 89
imp 472 89
all 473
imp 474 89
+ 51 1
= 476 6
imp 477 89
all 478
imp 479 89
all 480
= 476 17
imp 482 89
all 483
imp 484 89
= 476 5
imp 486 89
all 487
imp 488 89
= 476 69
imp 490 89
all 491
imp 492 89
imp 489 493
imp 485 494
all 495
all 496
* 112 1
= 498 17
imp 499 89
all 500
imp 501 89
= 498 69
imp 503 89
all 504
imp 505 89
imp 502 506
all 507
all 508
all 509
imp 173 108
all 511
all 512
= 25 69
imp 514 89
all 515
imp 516 89
imp 489 517
all 518
all 519
= 8 112
imp 521 89
all 522
imp 523 89
= 59 17
imp 525 89
all 526
imp 527 89
imp 524 528
imp 489 529
all 530
imp 121 89
imp 531 532
imp 533 89
imp 534 89
imp 489 535
imp 536 89
imp 537 89
all 538
imp 539 89
all 540
all 541
= 7 238
imp 543 89
all 544
imp 545 89
* 238 1
+ 547 5
= 548 17
imp 549 89
all 550
imp 551 89
imp 552 89
imp 546 553
imp 554 89
imp 555 89
all 556
imp 557 89
all 558
all 559
* 276 1
+ 561 5
= 562 127
imp 563 89
all 564
imp 565 89
imp 566 89
imp 280 567
imp 568 89
imp 569 289
all 570
all 571
all 572
all 573
imp 289 89
all 575
imp 576 89
all 577
all 578
all 579
imp 489 197
all 581
* 5 5
* 5 583
s 584
= 58 585
imp 586 89
all 587
imp 588 89
imp 489 589
all 590
* 112 17
* 592 59
* 148 70
= 593 594
all 595
all 596
all 597
all 598
= 476 127
imp 600 89
all 601
imp 602 89
= 8 127
imp 604 89
all 605
imp 606 89
= 59 249
imp 608 89
all 609
imp 610 89
imp 607 611
imp 489 612
all 613
* 168 249
s 615
* 616 5
* 238 249
s 618
* 619 1
s 620
= 617 621
imp 622 89
all 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 234 628
imp 248 629
imp 614 630
imp 603 631
all 632
all 633
all 634
all 635
s 70
* 5 637
+ 638 1
* 17 639
s 640
s 69
* 642 637
= 641 643
all 644
all 645
all 646
= 59 112
imp 648 89
all 649
imp 650 89
imp 204 651
imp 489 652
all 653
= 7 112
imp 655 89
all 656
imp 657 89
* 6 127
s 659
* 660 1
* 238 127
s 662
* 663 17
s 664
= 661 665
imp 666 89
all 667
imp 668 89
imp 658 669
all 670
imp 671 89
all 672
imp 673 89
imp 654 674
imp 485 675
all 676
all 677
s 547
+ 592 5
* 679 680
+ 17 681
* 1 680
+ 683 17
* 684 238
+ 685 5
= 682 686
all 687
all 688
all 689
all 690
= 169 663
imp 692 89
all 693
imp 694 89
* 1 663
+ 696 17
= 249 697
imp 698 89
all 699
imp 700 89
imp 701 89
imp 695 702
imp 703 89
* 663 1
= 705 5
imp 706 89
all 707
imp 708 89
+ 249 5
= 710 697
imp 711 89
all 712
imp 713 89
imp 714 89
imp 695 715
imp 716 89
imp 709 717
imp 704 718
all 719
all 720
all 721
all 722
all 723
= 476 112
imp 725 89
all 726
imp 727 89
= 59 127
imp 729 89
all 730
imp 731 89
imp 524 732
imp 489 733
all 734
= 5 697
imp 736 89
all 737
imp 738 89
imp 739 89
imp 695 740
imp 741 89
= 169 249
imp 743 89
all 744
imp 745 89
* 168 251
s 747
= 7 748
imp 749 89
all 750
imp 751 89
v n7
* 1 748
+ 754 5
= 753 755
imp 756 89
all 757
imp 758 89
imp 759 89
imp 752 760
imp 761 89
= 112 755
imp 763 89
all 764
imp 765 89
imp 766 89
imp 752 767
imp 768 89
imp 762 769
imp 746 770
all 771
all 772
imp 773 89
imp 742 774
imp 775 89
imp 776 89
all 777
imp 778 89
imp 524 779
imp 735 780
imp 728 781
all 782
all 783
all 784
all 785
imp 289 607
all 787
all 788
all 789
all 790
= 353 313
imp 792 89
all 793
imp 794 89
* 352 5
+ 796 112
= 797 249
* 352 1
+ 799 17
= 800 249
imp 801 204
imp 798 802
imp 795 803
all 804
all 805
all 806
all 807
all 808
all 809
= 169 238
imp 811 89
all 812
imp 813 89
+ 547 17
= 815 127
imp 816 89
all 817
imp 818 89
imp 819 89
imp 814 820
imp 821 89
= 548 127
imp 823 89
all 824
imp 825 89
imp 826 89
imp 546 827
imp 828 89
imp 829 104
imp 822 830
all 831
all 832
all 833
all 834
imp 289 569
all 836
all 837
all 838
all 839
= 7 663
imp 841 89
all 842
imp 843 89
+ 696 5
= 249 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 844 850
imp 851 89
imp 852 104
imp 704 853
all 854
all 855
all 856
all 857
all 858
= 128 5
imp 860 89
all 861
imp 862 89
* 168 127
s 864
= 7 865
imp 866 89
all 867
imp 868 89
* 1 865
+ 870 5
= 112 871
imp 872 89
all 873
imp 874 89
imp 875 89
imp 869 876
imp 877 89
imp 762 878
imp 746 879
all 880
all 881
imp 882 89
all 883
imp 884 89
imp 863 885
imp 531 886
imp 489 887
all 888
all 889
all 890
all 891
s 796
= 239 893
imp 894 89
all 895
imp 896 89
* 1 893
+ 898 112
= 17 899
imp 900 89
all 901
imp 902 89
imp 903 89
imp 897 904
imp 905 89
= 169 251
imp 907 89
all 908
imp 909 89
* 168 753
s 911
= 7 912
imp 913 89
all 914
imp 915 89
* 1 912
+ 917 5
= 354 918
imp 919 89
all 920
imp 921 89
imp 922 89
imp 916 923
imp 924 89
imp 925 289
imp 910 926
all 927
all 928
imp 929 89
imp 906 930
imp 931 89
imp 932 89
all 933
imp 934 89
imp 935 89
all 936
imp 937 89
all 938
all 939
all 940
all 941
* 168 354
s 943
= 7 944
imp 945 89
all 946
imp 947 89
* 1 944
+ 949 5
= 315 950
imp 951 89
all 952
imp 953 89
imp 954 89
imp 948 955
imp 956 89
imp 957 762
imp 746 958
all 959
all 960
= 169 112
imp 962 89
all 963
imp 964 89
= 249 871
imp 966 89
all 967
imp 968 89
imp 969 89
imp 869 970
imp 971 89
imp 972 762
imp 965 973
imp 961 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
imp 910 309
all 983
all 984
imp 906 89
imp 985 986
imp 987 89
imp 988 89
imp 269 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
= 169 390
imp 998 89
all 999
imp 1000 89
imp 1001 309
all 1002
all 1003
* 352 112
s 1005
+ 1006 1
s 352
* 1008 5
s 1009
= 1007 1010
imp 1011 89
all 1012
imp 1013 89
* 1 1010
+ 1015 1005
= 17 1016
imp 1017 89
all 1018
imp 1019 89
imp 1020 89
imp 1014 1021
imp 1022 89
imp 1023 89
imp 1004 1024
imp 1025 89
imp 1026 89
imp 269 1027
imp 1028 89
imp 1029 89
all 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 997 1035
all 1036
all 1037
imp 997 89
all 1039
imp 1040 89
all 1041
= 239 256
imp 1043 89
all 1044
imp 1045 89
+ 261 112
= 17 1047
imp 1048 89
all 1049
imp 1050 89
imp 1051 89
imp 1046 1052
imp 1053 89
imp 1054 89
imp 463 1055
imp 1056 89
imp 1057 89
imp 269 1058
imp 1059 89
imp 1060 89
all 1061
imp 1062 89
imp 1063 89
all 1064
imp 1065 89
= 1 51
imp 1066 1067
all 1068
= 239 1010
imp 1070 89
all 1071
imp 1072 89
+ 1015 112
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 1081 89
imp 1004 1082
imp 1083 89
imp 1084 89
imp 269 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
= 169 753
imp 1094 89
all 1095
imp 1096 89
imp 1097 309
all 1098
all 1099
* 313 5
s 1101
= 239 1102
imp 1103 89
all 1104
imp 1105 89
* 1 1102
+ 1107 112
= 17 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
imp 1106 1113
imp 1114 89
imp 1115 89
imp 1100 1116
imp 1117 89
imp 1118 89
imp 269 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
* 168 1
= 5 1128
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1093 1135
all 1136
all 1137
imp 997 489
all 1139
all 1140
= 353 1102
imp 1142 89
all 1143
imp 1144 89
+ 1107 127
= 17 1146
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
imp 1145 1151
imp 1152 89
imp 1153 89
imp 1100 1154
imp 1155 89
imp 1156 89
imp 269 1157
imp 1158 89
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
all 1163
imp 1164 89
imp 1127 104
imp 1165 1166
all 1167
all 1168
all 1169
s 753
+ 1171 1
= 1172 251
imp 1173 89
all 1174
imp 1175 89
= 127 0
imp 1176 1177
+ 251 1
= 1179 753
imp 1180 89
all 1181
imp 1182 89
+ 315 112
= 1184 344
v n15
= 169 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 309
all 1191
all 1192
v n13
s 1194
* 1195 5
s 1196
= 314 1197
imp 1198 89
all 1199
imp 1200 89
* 1 1197
+ 1202 249
= 17 1203
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
imp 1201 1208
imp 1209 89
imp 1210 89
imp 1193 1211
imp 1212 89
imp 1213 89
imp 269 1214
imp 1215 89
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
v n14
= 169 1223
imp 1224 89
all 1225
imp 1226 89
imp 1227 309
all 1228
all 1229
v n12
s 1231
* 1232 5
s 1233
= 353 1234
imp 1235 89
all 1236
imp 1237 89
* 1 1234
+ 1239 127
= 17 1240
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
imp 1238 1245
imp 1246 89
imp 1247 89
imp 1230 1248
imp 1249 89
imp 1250 89
imp 269 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
* 59 354
= 1260 17
imp 1261 89
imp 417 1262
imp 1263 89
imp 1264 89
imp 1259 1265
imp 1266 89
imp 1267 89
imp 1222 1268
imp 1269 89
imp 1270 89
imp 1185 1271
imp 1272 89
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
all 1277
imp 1278 89
imp 1279 89
all 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1183 1285
imp 1286 89
imp 1178 1287
imp 1288 89
imp 417 419
imp 382 1290
imp 343 1291
imp 252 1292
imp 1289 1293
all 1294
all 1295
all 1296
all 1297
all 1298
all 1299
all 1300
+ 354 1
= 1302 315
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
* 249 127
= 1308 498
hyp
+ 316 1
= 1311 354
imp 1312 89
all 1313
imp 1314 89
= 1311 753
imp 1316 89
all 1317
imp 1318 89
imp 1319 89
* 1 249
* 127 5
= 1321 1322
= 1 251
= 249 0
imp 1315 1325
+ 270 112
= 1327 1231
v n17
= 169 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 309
all 1334
all 1335
s 1186
* 1337 5
s 1338
= 314 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 249
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
imp 1352 89
imp 1336 1353
imp 1354 89
imp 1355 89
imp 269 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
v n16
= 169 1365
imp 1366 89
all 1367
imp 1368 89
imp 1369 309
all 1370
all 1371
s 1223
* 1373 5
s 1374
= 353 1375
imp 1376 89
all 1377
imp 1378 89
* 1 1375
+ 1380 127
= 17 1381
imp 1382 89
all 1383
imp 1384 89
imp 1385 89
imp 1379 1386
imp 1387 89
imp 1388 89
imp 1372 1389
imp 1390 89
imp 1391 89
imp 269 1392
imp 1393 89
imp 1394 89
all 1395
imp 1396 89
imp 1397 89
all 1398
imp 1399 89
* 59 315
= 1401 17
imp 1402 89
imp 417 1403
imp 1404 89
imp 1405 89
imp 1400 1406
imp 1407 89
imp 1408 89
imp 1364 1409
imp 1410 89
imp 1411 89
imp 1328 1412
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
imp 1423 89
all 1424
imp 1425 89
imp 1306 1426
imp 1427 89
imp 1326 1428
imp 1429 89
s 344
+ 1431 1
= 1432 315
imp 1433 89
all 1434
imp 1435 89
imp 1436 191
+ 315 1
= 1438 344
imp 1439 89
all 1440
imp 1441 89
+ 1231 112
= 1443 1194
v n18
= 169 1445
imp 1446 89
all 1447
imp 1448 89
imp 1449 309
all 1450
all 1451
s 1365
* 1453 5
s 1454
= 314 1455
imp 1456 89
all 1457
imp 1458 89
* 1 1455
+ 1460 249
= 17 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1459 1466
imp 1467 89
imp 1468 89
imp 1452 1469
imp 1470 89
imp 1471 89
imp 269 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
= 353 1339
imp 1481 89
all 1482
imp 1483 89
+ 1344 127
= 17 1485
imp 1486 89
all 1487
imp 1488 89
imp 1489 89
imp 1484 1490
imp 1491 89
imp 1492 89
imp 1336 1493
imp 1494 89
imp 1495 89
imp 269 1496
imp 1497 89
imp 1498 89
all 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 423
imp 1505 89
imp 1506 89
imp 1480 1507
imp 1508 89
imp 1509 89
imp 1444 1510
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
imp 1521 89
all 1522
imp 1523 89
imp 1442 1524
imp 1525 89
imp 1437 1526
imp 1527 89
imp 1528 191
imp 1436 1529
s 270
+ 1531 1
= 1532 17
imp 1533 89
all 1534
imp 1535 89
imp 1536 191
= 25 270
imp 1538 89
all 1539
imp 1540 89
= 250 1223
v n19
= 169 1543
imp 1544 89
all 1545
imp 1546 89
imp 1547 309
all 1548
all 1549
s 1329
* 1551 5
s 1552
= 314 1553
imp 1554 89
all 1555
imp 1556 89
* 1 1553
+ 1558 249
= 17 1559
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
imp 1557 1564
imp 1565 89
imp 1566 89
imp 1550 1567
imp 1568 89
imp 1569 89
imp 269 1570
imp 1571 89
imp 1572 89
all 1573
imp 1574 89
imp 1575 89
all 1576
imp 1577 89
imp 1578 426
imp 1579 89
imp 1580 89
imp 1542 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1541 1595
imp 1596 89
imp 1537 1597
imp 1598 89
imp 1599 191
imp 1536 1600
all 1601
spec 451 354 1310
spec 1602 753 1603
spec 1530 249 1604
= 1438 5
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
= 7 315
imp 1611 89
all 1612
imp 1613 89
imp 1610 1614
spec 236 753 1310
spec 1615 354 1616
mp 1307 1617 1310
mp 1315 1605 1618
mp 1430 1619 1310
refl 249
law 1621
subst 1324 249 0 1620 1622
* 0 249
* 127 1
= 1624 1625
= 1 5
= 353 112
imp 1628 89
all 1629
imp 1630 89
imp 1631 191
= 113 127
imp 1633 89
all 1634
imp 1635 89
+ 251 112
= 1637 753
= 169 1231
imp 1639 89
all 1640
imp 1641 89
imp 1642 309
all 1643
all 1644
* 1431 5
s 1646
= 314 1647
imp 1648 89
all 1649
imp 1650 89
* 1 1647
+ 1652 249
= 17 1653
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
imp 1651 1658
imp 1659 89
imp 1660 89
imp 1645 1661
imp 1662 89
imp 1663 89
imp 269 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
= 353 318
imp 1673 89
all 1674
imp 1675 89
+ 323 127
= 17 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 1684 89
imp 312 1685
imp 1686 89
imp 1687 89
imp 269 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 423
imp 1697 89
imp 1698 89
imp 1672 1699
imp 1700 89
imp 1701 89
imp 1638 1702
imp 1703 89
imp 1704 89
all 1705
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
imp 1636 1716
imp 1717 89
imp 1632 1718
imp 1719 89
imp 1720 191
imp 1631 1721
= 314 17
imp 1723 89
all 1724
imp 1725 89
imp 1726 191
= 25 249
imp 1728 89
all 1729
imp 1730 89
= 250 354
= 169 1194
imp 1733 89
all 1734
imp 1735 89
imp 1736 309
all 1737
all 1738
* 1531 5
s 1740
= 314 1741
imp 1742 89
all 1743
imp 1744 89
* 1 1741
+ 1746 249
= 17 1747
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
imp 1745 1752
imp 1753 89
imp 1754 89
imp 1739 1755
imp 1756 89
imp 1757 89
imp 269 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 426
imp 1767 89
imp 1768 89
imp 1732 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1731 1783
imp 1784 89
imp 1727 1785
imp 1786 89
imp 1787 191
imp 1726 1788
all 1789
spec 451 17 1310
spec 1790 5 1791
spec 1722 1 1792
imp 248 89
imp 532 658
spec 236 5 1310
spec 1795 17 1796
= 1311 315
imp 1798 89
all 1799
imp 1800 89
spec 181 354 1310
= 1432 5
imp 1803 89
all 1804
imp 1805 89
imp 1609 1806
imp 1436 1807
= 1532 5
imp 1809 89
all 1810
imp 1811 89
imp 108 1812
imp 1536 1813
all 1814
spec 125 355 1310
spec 1815 753 1816
spec 1808 354 1817
mp 1315 1818 1310
+ 753 17
+ 1820 1
= 1821 315
imp 1822 89
all 1823
imp 1824 89
= 1302 1820
imp 1826 89
all 1827
imp 1828 89
+ 354 112
= 1438 1830
imp 1831 89
all 1832
imp 1833 89
+ 1830 1
= 1835 5
imp 1836 89
all 1837
imp 1838 89
imp 1839 1609
imp 1834 1840
+ 344 1
= 1842 17
imp 1843 89
all 1844
imp 1845 89
= 1842 5
imp 1847 89
all 1848
imp 1849 89
imp 108 1850
imp 1846 1851
all 1852
+ 251 5
spec 125 753 1310
spec 1853 1854 1855
spec 1841 354 1856
= 753 1854
= 354 1
imp 1859 1609
spec 110 753 1310
spec 1860 1854 1861
= 1 1820
+ 753 1
= 1864 354
imp 1865 89
all 1866
imp 1867 89
= 1854 753
imp 1868 1869
= 1302 753
imp 1871 89
all 1872
imp 1873 89
= 5 0
imp 1874 1875
imp 1876 89
imp 1870 1877
mp 1870 1310 1310
intro 1879
intro 1880
mp 1878 1310 1881
intro 1882
dne 1883
mp 1868 1884 1310
refl 1854
law 1886
subst 1863 1854 753 1885 1887
mp 1858 1862 1888
mp 1829 1857 1889
+ 753 112
+ 1891 1
= 1892 315
imp 1893 89
all 1894
imp 1895 89
= 1821 1891
imp 1897 89
all 1898
imp 1899 89
+ 354 127
= 1835 1901
imp 1902 89
all 1903
imp 1904 89
+ 1901 1
= 1906 5
imp 1907 89
all 1908
imp 1909 89
imp 1910 1839
imp 1905 1911
+ 315 127
+ 1913 1
= 1914 17
imp 1915 89
all 1916
imp 1917 89
= 1914 5
imp 1919 89
all 1920
imp 1921 89
imp 108 1922
imp 1918 1923
all 1924
+ 251 17
spec 125 1854 1310
spec 1925 1926 1927
spec 1912 354 1928
= 1864 753
imp 1930 89
all 1931
imp 1932 89
= 1302 354
imp 1934 89
all 1935
imp 1936 89
+ 354 5
= 1835 1938
imp 1939 89
all 1940
imp 1941 89
imp 121 1942
imp 1937 1943
= 1438 315
imp 1945 89
all 1946
imp 1947 89
+ 315 17
+ 1949 1
+ 315 5
= 1950 1951
imp 1952 89
all 1953
imp 1954 89
imp 108 1955
imp 1948 1956
all 1957
= 1842 112
imp 1959 89
all 1960
imp 1961 89
+ 344 17
+ 1963 1
= 1964 135
imp 1965 89
all 1966
imp 1967 89
imp 108 1968
imp 1962 1969
all 1970
all 1971
spec 144 251 1310
spec 1972 251 1973
spec 1958 5 1974
spec 1944 17 1975
spec 92 251 1310
mp 1933 1976 1977
mp 248 1978 1310
mp 1900 1929 1979
= 1926 354
= 1891 1
imp 1982 1910
spec 110 1926 1310
spec 1983 354 1984
= 1864 315
imp 1986 89
all 1987
imp 1988 89
imp 1989 1981
= 1438 753
imp 1991 89
all 1992
imp 1993 89
= 17 0
imp 1994 1995
imp 1996 89
imp 1990 1997
mp 1990 1310 1310
intro 1999
intro 2000
mp 1998 1310 2001
intro 2002
dne 2003
imp 1806 89
= 8 344
imp 2006 89
all 2007
imp 2008 89
imp 2005 2009
spec 455 354 1310
spec 2010 251 2011
mp 1320 2012 1310
mp 1989 2004 2013
mp 1981 1985 2014
mp 1896 1980 2015
mp 1825 1890 2016
mp 1306 1819 2017
mp 1801 1802 2018
intro 2019
mp 1794 1797 2020
mp 243 1793 2021
mp 447 2022 1310
refl 1
law 2024
subst 1627 1 0 2023 2025
= 1624 1
* 112 0
* 127 0
= 1 2029
mul0 112
law 2031
refl 2028
law 2033
subst 2030 2028 0 2032 2034
spec 49 127 1310
subst 2027 0 2028 2035 2036
subst 1626 0 1 2026 2037
subst 1323 0 249 1623 2038
mp 1309 1310 2039
intro 2040
= 1624 64
= 1 127
= 112 0
imp 1319 2044
+ 344 112
= 2046 1231
= 353 1197
imp 2048 89
all 2049
imp 2050 89
+ 1202 127
= 17 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
imp 2051 2057
imp 2058 89
imp 2059 89
imp 1193 2060
imp 2061 89
imp 2062 89
imp 269 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
* 59 753
= 2072 17
imp 2073 89
imp 417 2074
imp 2075 89
imp 2076 89
imp 2071 2077
imp 2078 89
imp 2079 89
imp 1364 2080
imp 2081 89
imp 2082 89
imp 2047 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
imp 1989 2097
imp 2098 89
imp 2045 2099
imp 2100 89
= 1432 354
imp 2102 89
all 2103
imp 2104 89
imp 2105 191
= 1302 344
imp 2107 89
all 2108
imp 2109 89
= 1327 1194
imp 1400 423
imp 2112 89
imp 2113 89
imp 1480 2114
imp 2115 89
imp 2116 89
imp 2111 2117
imp 2118 89
imp 2119 89
all 2120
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
imp 2110 2131
imp 2132 89
imp 2106 2133
imp 2134 89
imp 2135 191
imp 2105 2136
spec 1602 251 1603
spec 2137 112 2138
mp 1319 2139 1310
mp 2101 2140 1310
refl 112
law 2142
subst 2043 112 0 2141 2143
* 0 5
= 1 2145
spec 49 1 1310
refl 48
law 2148
subst 2146 48 0 2147 2149
subst 2027 0 48 2150 2036
subst 2042 0 112 2144 2151
subst 1323 0 249 1623 2152
mp 1309 1310 2153
intro 2154
mp 1320 2041 2155
intro 2156
dne 2157
intro 2158
mp 1315 2159 1618
mp 1309 1310 2160
intro 2161
* 251 249
= 2163 1322
= 239 1197
imp 2165 89
all 2166
imp 2167 89
+ 1202 112
= 17 2169
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
imp 2168 2174
imp 2175 89
imp 2176 89
imp 1193 2177
imp 2178 89
imp 2179 89
imp 269 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
spec 1041 315 1310
* 753 251
* 249 17
= 2192 2193
* 354 753
* 251 112
= 2195 2196
* 315 354
* 753 127
= 2198 2199
= 239 1647
imp 2201 89
all 2202
imp 2203 89
+ 1652 112
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
imp 2212 89
imp 1645 2213
imp 2214 89
imp 2215 89
imp 269 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
spec 1041 251 1310
* 344 315
* 354 249
= 2228 2229
* 270 344
* 315 251
= 2231 2232
= 239 318
imp 2234 89
all 2235
imp 2236 89
+ 323 112
= 17 2238
imp 2239 89
all 2240
imp 2241 89
imp 2242 89
imp 2237 2243
imp 2244 89
imp 2245 89
imp 312 2246
imp 2247 89
imp 2248 89
imp 269 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
spec 1041 249 1310
* 1231 270
* 344 753
= 2261 2262
* 146 5
= 2264 193
imp 2265 89
all 2266
* 148 1
= 2268 0
imp 2269 89
spec 198 2268 1310
= 0 2268
= 476 2264
imp 2273 89
all 2274
imp 2275 89
= 0 1
imp 2277 89
imp 489 2278
spec 189 0 1310
spec 2279 2268 2280
= 476 146
imp 2282 89
all 2283
imp 2284 89
* 249 112
= 476 2286
imp 2287 89
all 2288
imp 2289 89
* 2286 5
= 476 2291
imp 2292 89
all 2293
imp 2294 89
imp 489 2295
imp 2290 2296
spec 496 148 1310
spec 2297 1 2298
= 476 249
imp 2300 89
all 2301
imp 2302 89
* 249 5
= 476 2304
imp 2305 89
all 2306
imp 2307 89
imp 489 2308
imp 2303 2309
spec 496 112 1310
spec 2310 5 2311
+ 390 1
= 2313 1455
imp 2314 89
all 2315
imp 2316 89
+ 1460 251
= 17 2318
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
imp 2317 2323
imp 2324 89
imp 2325 89
imp 1452 2326
imp 2327 89
imp 2328 89
imp 269 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
= 239 1553
imp 2338 89
all 2339
imp 2340 89
+ 1558 112
= 17 2342
imp 2343 89
all 2344
imp 2345 89
imp 2346 89
imp 2341 2347
imp 2348 89
imp 2349 89
imp 1550 2350
imp 2351 89
imp 2352 89
imp 269 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 489
spec 1140 1194 1310
spec 2362 112 2363
mp 2337 2364 1310
mp 603 2312 2365
= 353 1741
imp 2367 89
all 2368
imp 2369 89
+ 1746 127
= 17 2371
imp 2372 89
all 2373
imp 2374 89
imp 2375 89
imp 2370 2376
imp 2377 89
imp 2378 89
imp 1739 2379
imp 2380 89
imp 2381 89
imp 269 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
= 239 1234
imp 2391 89
all 2392
imp 2393 89
+ 1239 112
= 17 2395
imp 2396 89
all 2397
imp 2398 89
imp 2399 89
imp 2394 2400
imp 2401 89
imp 2402 89
imp 1230 2403
imp 2404 89
imp 2405 89
imp 269 2406
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 489
spec 1140 354 1310
spec 2415 5 2416
mp 2390 2417 1310
mp 485 2366 2418
mp 2285 2299 2419
imp 2224 489
spec 1140 251 1310
spec 2421 1 2422
mp 2257 2423 1310
mp 489 2420 2424
mp 2276 2281 2425
= 1 2264
refl 2268
law 2428
subst 2427 2268 0 1310 2429
mp 2272 2426 2430
intro 2431
mp 2270 2271 2432
* 1194 1231
* 270 354
= 2434 2435
* 2434 193
* 2435 193
= 2437 2438
* 1223 1194
* 2440 193
* 1231 315
* 2442 193
= 2441 2443
= 2440 2442
imp 2444 2445
* 1186 1223
* 2447 193
= 2448 221
= 2447 5
imp 2449 2450
all 2451
spec 229 2434 1310
spec 2452 2435 2453
spec 2446 1 2454
* 2440 1
* 2442 1
= 2456 2457
* 2286 17
* 2440 2459
= 2460 1
* 2435 2264
* 2442 2459
= 1 2463
= 2463 1
* 69 354
* 127 2466
* 2467 270
* 592 315
* 249 2469
* 2470 1231
= 2471 1
* 127 112
* 2473 270
= 2313 1197
imp 2475 89
all 2476
imp 2477 89
+ 1202 251
= 17 2479
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
imp 2478 2484
imp 2485 89
imp 2486 89
imp 1193 2487
imp 2488 89
imp 2489 89
imp 269 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
= 1172 1553
imp 2499 89
all 2500
imp 2501 89
+ 1558 753
= 17 2503
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
imp 2502 2508
imp 2509 89
imp 2510 89
imp 1550 2511
imp 2512 89
imp 2513 89
imp 269 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
v n21
= 169 2523
imp 2524 89
all 2525
imp 2526 89
imp 2527 309
all 2528
all 2529
s 1543
* 2531 5
s 2532
= 1311 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 315
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2530 2547
imp 2548 89
imp 2549 89
imp 269 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
+ 1223 344
= 2559 1365
+ 1551 1
= 2561 1186
imp 2562 89
all 2563
imp 2564 89
= 270 0
imp 2565 2566
+ 1186 1
= 2568 1329
imp 2569 89
all 2570
imp 2571 89
+ 1445 112
v n20
= 2573 2574
v n25
= 169 2576
imp 2577 89
all 2578
imp 2579 89
imp 2580 309
all 2581
all 2582
v n23
s 2584
* 2585 5
s 2586
= 314 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 249
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2583 2601
imp 2602 89
imp 2603 89
imp 269 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
= 169 2584
imp 2613 89
all 2614
imp 2615 89
imp 2616 309
all 2617
all 2618
s 2523
* 2620 5
s 2621
= 353 2622
imp 2623 89
all 2624
imp 2625 89
* 1 2622
+ 2627 127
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
imp 269 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
* 59 1186
= 2648 17
imp 2649 89
imp 417 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 2612 2656
imp 2657 89
imp 2658 89
imp 2575 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
imp 2667 89
all 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2572 2673
imp 2674 89
imp 2567 2675
imp 2676 89
s 1445
+ 2678 1
= 2679 1365
imp 2680 89
all 2681
imp 2682 89
= 1231 0
imp 2683 2684
+ 1365 1
= 2686 1445
imp 2687 89
all 2688
imp 2689 89
+ 1543 112
= 2691 2523
v n26
= 169 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 309
all 2698
all 2699
v n24
s 2701
* 2702 5
s 2703
= 314 2704
imp 2705 89
all 2706
imp 2707 89
* 1 2704
+ 2709 249
= 17 2710
imp 2711 89
all 2712
imp 2713 89
imp 2714 89
imp 2708 2715
imp 2716 89
imp 2717 89
imp 2700 2718
imp 2719 89
imp 2720 89
imp 269 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
= 169 2701
imp 2730 89
all 2731
imp 2732 89
imp 2733 309
all 2734
all 2735
v n22
s 2737
* 2738 5
s 2739
= 353 2740
imp 2741 89
all 2742
imp 2743 89
* 1 2740
+ 2745 127
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2744 2751
imp 2752 89
imp 2753 89
imp 2736 2754
imp 2755 89
imp 2756 89
imp 269 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
* 59 1365
= 2766 17
imp 2767 89
imp 417 2768
imp 2769 89
imp 2770 89
imp 2765 2771
imp 2772 89
imp 2773 89
imp 2729 2774
imp 2775 89
imp 2776 89
imp 2692 2777
imp 2778 89
imp 2779 89
all 2780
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
imp 2690 2791
imp 2792 89
imp 2685 2793
imp 2794 89
+ 1186 270
= 2796 1329
= 169 2737
imp 2798 89
all 2799
imp 2800 89
imp 2801 309
all 2802
all 2803
s 2574
* 2805 5
s 2806
= 1432 2807
imp 2808 89
all 2809
imp 2810 89
* 1 2807
+ 2812 344
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2811 2818
imp 2819 89
imp 2820 89
imp 2804 2821
imp 2822 89
imp 2823 89
imp 269 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
= 169 2574
imp 2833 89
all 2834
imp 2835 89
imp 2836 309
all 2837
all 2838
+ 355 1
* 2678 5
s 2841
= 2840 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 354
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2839 2856
imp 2857 89
imp 2858 89
imp 269 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
= 239 1375
imp 2868 89
all 2869
imp 2870 89
+ 1380 112
= 17 2872
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
imp 2871 2877
imp 2878 89
imp 2879 89
imp 1372 2880
imp 2881 89
imp 2882 89
imp 269 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 2888 89
all 2889
imp 2890 89
* 249 1
* 2892 1231
= 2893 753
imp 2891 2894
imp 2867 2895
imp 2832 2896
imp 2797 2897
imp 2795 2898
+ 2531 1
= 2900 1329
imp 2901 89
all 2902
imp 2903 89
= 1194 0
imp 2904 2905
+ 1329 1
= 2907 1543
imp 2908 89
all 2909
imp 2910 89
+ 2574 112
= 2912 2737
v n27
= 169 2914
imp 2915 89
all 2916
imp 2917 89
imp 2918 309
all 2919
all 2920
s 2576
* 2922 5
s 2923
= 314 2924
imp 2925 89
all 2926
imp 2927 89
* 1 2924
+ 2929 249
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2928 2935
imp 2936 89
imp 2937 89
imp 2921 2938
imp 2939 89
imp 2940 89
imp 269 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 353 2587
imp 2950 89
all 2951
imp 2952 89
+ 2592 127
= 17 2954
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
imp 2953 2959
imp 2960 89
imp 2961 89
imp 2583 2962
imp 2963 89
imp 2964 89
imp 269 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
* 59 1329
= 2974 17
imp 2975 89
imp 417 2976
imp 2977 89
imp 2978 89
imp 2973 2979
imp 2980 89
imp 2981 89
imp 2949 2982
imp 2983 89
imp 2984 89
imp 2913 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2911 2999
imp 3000 89
imp 2906 3001
imp 3002 89
+ 1365 1231
= 3004 1445
= 1532 2622
imp 3006 89
all 3007
imp 3008 89
+ 2627 270
= 17 3010
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
imp 3009 3015
imp 3016 89
imp 3017 89
imp 2619 3018
imp 3019 89
imp 3020 89
imp 269 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
= 353 2533
imp 3030 89
all 3031
imp 3032 89
+ 2538 127
= 17 3034
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
imp 3033 3039
imp 3040 89
imp 3041 89
imp 2530 3042
imp 3043 89
imp 3044 89
imp 269 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
= 239 1339
imp 3054 89
all 3055
imp 3056 89
+ 1344 112
= 17 3058
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
imp 3057 3063
imp 3064 89
imp 3065 89
imp 1336 3066
imp 3067 89
imp 3068 89
imp 269 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
* 59 1194
= 3078 354
imp 3077 3079
imp 3053 3080
imp 3029 3081
imp 3005 3082
imp 3003 3083
all 3084
+ 2805 1
= 3086 1445
imp 3087 89
all 3088
imp 3089 89
= 1223 0
imp 3090 3091
+ 1445 1
= 3093 2574
imp 3094 89
all 3095
imp 3096 89
+ 2523 112
= 3098 2584
v n28
= 169 3100
imp 3101 89
all 3102
imp 3103 89
imp 3104 309
all 3105
all 3106
s 2693
* 3108 5
s 3109
= 314 3110
imp 3111 89
all 3112
imp 3113 89
* 1 3110
+ 3115 249
= 17 3116
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
imp 3114 3121
imp 3122 89
imp 3123 89
imp 3107 3124
imp 3125 89
imp 3126 89
imp 269 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
all 3133
imp 3134 89
= 353 2704
imp 3136 89
all 3137
imp 3138 89
+ 2709 127
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 3147 89
imp 2700 3148
imp 3149 89
imp 3150 89
imp 269 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
* 59 1445
= 3160 17
imp 3161 89
imp 417 3162
imp 3163 89
imp 3164 89
imp 3159 3165
imp 3166 89
imp 3167 89
imp 3135 3168
imp 3169 89
imp 3170 89
imp 3099 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3097 3185
imp 3186 89
imp 3092 3187
imp 3188 89
+ 1329 1194
= 3190 1543
= 314 2740
imp 3192 89
all 3193
imp 3194 89
+ 2745 249
= 17 3196
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
imp 3195 3201
imp 3202 89
imp 3203 89
imp 2736 3204
imp 3205 89
imp 3206 89
imp 269 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
= 353 2807
imp 3216 89
all 3217
imp 3218 89
+ 2812 127
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 2804 3228
imp 3229 89
imp 3230 89
imp 269 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
= 239 1455
imp 3240 89
all 3241
imp 3242 89
+ 1460 112
= 17 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3243 3249
imp 3250 89
imp 3251 89
imp 1452 3252
imp 3253 89
imp 3254 89
imp 269 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
* 59 1223
= 3264 17
imp 3263 3265
imp 3239 3266
imp 3215 3267
imp 3191 3268
imp 3189 3269
all 3270
all 3271
+ 2620 1
= 3273 1543
imp 3274 89
all 3275
imp 3276 89
= 1186 0
imp 3277 3278
+ 1543 1
= 3280 2523
imp 3281 89
all 3282
imp 3283 89
+ 2737 112
= 3285 2701
v n29
= 169 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 309
all 3292
all 3293
s 2914
* 3295 5
s 3296
= 314 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 249
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3294 3311
imp 3312 89
imp 3313 89
imp 269 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
= 353 2924
imp 3323 89
all 3324
imp 3325 89
+ 2929 127
= 17 3327
imp 3328 89
all 3329
imp 3330 89
imp 3331 89
imp 3326 3332
imp 3333 89
imp 3334 89
imp 2921 3335
imp 3336 89
imp 3337 89
imp 269 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
* 59 1543
= 3347 17
imp 3348 89
imp 417 3349
imp 3350 89
imp 3351 89
imp 3346 3352
imp 3353 89
imp 3354 89
imp 3322 3355
imp 3356 89
imp 3357 89
imp 3286 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3284 3372
imp 3373 89
imp 3279 3374
imp 3375 89
imp 417 2649
imp 2647 3377
imp 2612 3378
imp 2575 3379
imp 3376 3380
all 3381
all 3382
all 3383
+ 2738 1
= 3385 2574
imp 3386 89
all 3387
imp 3388 89
imp 3389 1177
+ 2574 1
= 3391 2737
imp 3392 89
all 3393
imp 3394 89
+ 2584 112
= 3396 2576
v n30
= 169 3398
imp 3399 89
all 3400
imp 3401 89
imp 3402 309
all 3403
all 3404
s 3100
* 3406 5
s 3407
= 314 3408
imp 3409 89
all 3410
imp 3411 89
* 1 3408
+ 3413 249
= 17 3414
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
imp 3412 3419
imp 3420 89
imp 3421 89
imp 3405 3422
imp 3423 89
imp 3424 89
imp 269 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
= 353 3110
imp 3434 89
all 3435
imp 3436 89
+ 3115 127
= 17 3438
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
imp 3437 3443
imp 3444 89
imp 3445 89
imp 3107 3446
imp 3447 89
imp 3448 89
imp 269 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 1265
imp 3458 89
imp 3459 89
imp 3433 3460
imp 3461 89
imp 3462 89
imp 3397 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3395 3477
imp 3478 89
imp 3390 3479
imp 3480 89
imp 2765 1290
imp 2729 3482
imp 2692 3483
imp 3481 3484
all 3485
all 3486
all 3487
all 3488
+ 2585 1
= 3490 251
imp 3491 89
all 3492
imp 3493 89
imp 3494 1177
= 1179 2584
imp 3496 89
all 3497
imp 3498 89
= 1184 2693
v n31
= 169 3501
imp 3502 89
all 3503
imp 3504 89
imp 3505 309
all 3506
all 3507
s 3287
* 3509 5
s 3510
= 314 3511
imp 3512 89
all 3513
imp 3514 89
* 1 3511
+ 3516 249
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
imp 269 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 1268
imp 3537 89
imp 3538 89
imp 3500 3539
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
imp 3550 89
all 3551
imp 3552 89
imp 3499 3553
imp 3554 89
imp 3495 3555
imp 3556 89
= 250 2737
imp 2949 1291
imp 3558 3559
imp 3557 3560
all 3561
all 3562
all 3563
all 3564
all 3565
spec 1300 1365 1310
spec 3566 1223 3567
spec 3489 270 3568
spec 3384 344 3569
spec 3272 251 3570
spec 3085 127 3571
spec 2899 112 3572
mp 2677 3573 1310
imp 2572 2560
= 2907 1186
imp 3576 89
all 3577
imp 3578 89
= 344 0
imp 3579 3580
imp 3581 89
imp 3575 3582
mp 3575 1310 1310
intro 3584
intro 3585
mp 3583 1310 3586
intro 3587
dne 3588
= 2686 1329
imp 3590 89
all 3591
imp 3592 89
= 2568 1365
imp 3594 89
all 3595
imp 3596 89
= 2907 5
imp 3598 89
all 3599
imp 3600 89
= 2686 5
imp 3602 89
all 3603
imp 3604 89
imp 3601 3605
imp 3593 3606
= 2907 17
imp 3608 89
all 3609
imp 3610 89
imp 108 3601
imp 3611 3612
all 3613
spec 125 1223 1310
spec 3614 1186 3615
spec 3607 1365 3616
mp 3597 3617 1310
mp 3593 3618 1310
mp 2572 3589 3619
mp 2560 3574 3620
mp 2558 3621 1310
mp 2522 3622 1310
mp 2498 3623 1310
= 2471 2893
= 353 1647
imp 3626 89
all 3627
imp 3628 89
+ 1652 127
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 1645 3638
imp 3639 89
imp 3640 89
imp 269 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
= 314 1234
imp 3650 89
all 3651
imp 3652 89
+ 1239 249
= 17 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3653 3659
imp 3660 89
imp 3661 89
imp 1230 3662
imp 3663 89
imp 3664 89
imp 269 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
+ 315 753
= 3674 344
= 1532 344
imp 3676 89
all 3677
imp 3678 89
= 354 0
imp 3679 3680
= 1842 270
imp 3682 89
all 3683
imp 3684 89
+ 1194 112
= 3686 1223
= 353 1455
imp 3688 89
all 3689
imp 3690 89
+ 1460 127
= 17 3692
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3691 3697
imp 3698 89
imp 3699 89
imp 1452 3700
imp 3701 89
imp 3702 89
imp 269 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
* 59 1231
= 3712 17
imp 3713 89
imp 417 3714
imp 3715 89
imp 3716 89
imp 3711 3717
imp 3718 89
imp 3719 89
imp 1578 3720
imp 3721 89
imp 3722 89
imp 3687 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3685 3737
imp 3738 89
imp 3681 3739
imp 3740 89
+ 1232 1
= 3742 270
imp 3743 89
all 3744
imp 3745 89
= 315 0
imp 3746 3747
+ 270 1
= 3749 1231
imp 3750 89
all 3751
imp 3752 89
+ 1223 112
= 3754 1186
= 314 2842
imp 3756 89
all 3757
imp 3758 89
+ 2847 249
= 17 3760
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
imp 3759 3765
imp 3766 89
imp 3767 89
imp 2839 3768
imp 3769 89
imp 3770 89
imp 269 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3776 89
all 3777
imp 3778 89
= 353 1553
imp 3780 89
all 3781
imp 3782 89
+ 1558 127
= 17 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
imp 3783 3789
imp 3790 89
imp 3791 89
imp 1550 3792
imp 3793 89
imp 3794 89
imp 269 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
= 3078 17
imp 3804 89
imp 417 3805
imp 3806 89
imp 3807 89
imp 3803 3808
imp 3809 89
imp 3810 89
imp 3779 3811
imp 3812 89
imp 3813 89
imp 3755 3814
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
imp 3753 3828
imp 3829 89
imp 3748 3830
imp 3831 89
+ 344 354
= 3833 270
= 1172 1375
imp 3835 89
all 3836
imp 3837 89
+ 1380 753
= 17 3839
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
imp 3838 3844
imp 3845 89
imp 3846 89
imp 1372 3847
imp 3848 89
imp 3849 89
imp 269 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
= 239 1741
imp 3859 89
all 3860
imp 3861 89
+ 1746 112
= 17 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
imp 3862 3868
imp 3869 89
imp 3870 89
imp 1739 3871
imp 3872 89
imp 3873 89
imp 269 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
* 498 315
= 3883 127
imp 3882 3884
imp 2498 3885
imp 3858 3886
imp 3834 3887
imp 3832 3888
+ 1195 1
= 3890 1231
imp 3891 89
all 3892
imp 3893 89
imp 3894 3580
+ 1231 1
= 3896 1194
imp 3897 89
all 3898
imp 3899 89
+ 1186 112
= 3901 1365
= 314 2533
imp 3903 89
all 3904
imp 3905 89
+ 2538 249
= 17 3907
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
imp 3906 3912
imp 3913 89
imp 3914 89
imp 2530 3915
imp 3916 89
imp 3917 89
imp 269 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
= 353 2842
imp 3927 89
all 3928
imp 3929 89
+ 2847 127
= 17 3931
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
imp 3930 3936
imp 3937 89
imp 3938 89
imp 2839 3939
imp 3940 89
imp 3941 89
imp 269 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3265 89
imp 417 3951
imp 3952 89
imp 3953 89
imp 3950 3954
imp 3955 89
imp 3956 89
imp 3926 3957
imp 3958 89
imp 3959 89
imp 3902 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3900 3974
imp 3975 89
imp 3895 3976
imp 3977 89
+ 270 315
= 3979 1231
= 2840 1339
imp 3981 89
all 3982
imp 3983 89
+ 1344 354
= 17 3985
imp 3986 89
all 3987
imp 3988 89
imp 3989 89
imp 3984 3990
imp 3991 89
imp 3992 89
imp 1336 3993
imp 3994 89
imp 3995 89
imp 269 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
* 59 344
= 4005 249
imp 2414 4006
imp 1400 4007
imp 4004 4008
imp 3980 4009
imp 3978 4010
all 4011
+ 1373 1
= 4013 1194
imp 4014 89
all 4015
imp 4016 89
imp 4017 2566
+ 1194 1
= 4019 1223
imp 4020 89
all 4021
imp 4022 89
+ 1365 112
= 4024 1329
= 314 2807
imp 4026 89
all 4027
imp 4028 89
+ 2812 249
= 17 4030
imp 4031 89
all 4032
imp 4033 89
imp 4034 89
imp 4029 4035
imp 4036 89
imp 4037 89
imp 2804 4038
imp 4039 89
imp 4040 89
imp 269 4041
imp 4042 89
imp 4043 89
all 4044
imp 4045 89
imp 4046 89
all 4047
imp 4048 89
imp 3053 2653
imp 4050 89
imp 4051 89
imp 4049 4052
imp 4053 89
imp 4054 89
imp 4025 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4023 4069
imp 4070 89
imp 4018 4071
imp 4072 89
+ 1231 344
= 4074 1194
* 59 270
= 4076 17
imp 2188 4077
imp 1504 4078
imp 1480 4079
imp 4075 4080
imp 4073 4081
all 4082
all 4083
+ 1337 1
= 4085 1223
imp 4086 89
all 4087
imp 4088 89
imp 4089 2684
+ 1223 1
= 4091 1186
imp 4092 89
all 4093
imp 4094 89
+ 1329 112
= 4096 1445
= 314 2622
imp 4098 89
all 4099
imp 4100 89
+ 2627 249
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 2619 4110
imp 4111 89
imp 4112 89
imp 269 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 3239 2771
imp 4122 89
imp 4123 89
imp 4121 4124
imp 4125 89
imp 4126 89
imp 4097 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4095 4141
imp 4142 89
imp 4090 4143
imp 4144 89
imp 417 3713
imp 3711 4146
imp 1578 4147
imp 3687 4148
imp 4145 4149
all 4150
all 4151
all 4152
+ 1453 1
= 4154 1186
imp 4155 89
all 4156
imp 4157 89
imp 4158 1177
= 2573 1543
imp 2647 1265
imp 4161 89
imp 4162 89
imp 3215 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 3597 4180
imp 4181 89
imp 4159 4182
imp 4183 89
imp 3803 1290
imp 3779 4185
imp 3755 4186
imp 4184 4187
all 4188
all 4189
all 4190
all 4191
= 2561 251
imp 4193 89
all 4194
imp 4195 89
imp 4196 1177
= 1179 1329
imp 4198 89
all 4199
imp 4200 89
= 1184 2574
imp 2612 1268
imp 4203 89
imp 4204 89
imp 4202 4205
imp 4206 89
imp 4207 89
all 4208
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
imp 4201 4219
imp 4220 89
imp 4197 4221
imp 4222 89
= 250 1365
imp 3926 1291
imp 4224 4225
imp 4223 4226
all 4227
all 4228
all 4229
all 4230
all 4231
spec 1300 344 1310
spec 4232 315 4233
spec 4192 354 4234
spec 4153 753 4235
spec 4084 112 4236
spec 4012 17 4237
spec 3889 5 4238
mp 3741 4239 1310
= 1 270
+ 1223 3674
= 2559 4242
+ 1 270
+ 1 3833
= 4244 4245
= 270 3833
imp 4246 4247
+ 1 1231
= 4249 13
= 1231 5
imp 4250 4251
all 4252
spec 46 344 1310
spec 4253 3674 4254
spec 4248 1223 4255
= 2796 1
= 1329 1
+ 1186 753
+ 1 354
+ 1186 3833
= 4260 4261
+ 1223 315
= 1 1365
+ 1186 344
= 1 4265
= 4263 1186
imp 3597 4267
= 2686 1186
imp 4269 89
all 4270
imp 4271 89
imp 4272 3747
imp 4273 89
imp 4268 4274
mp 4268 1310 1310
intro 4276
intro 4277
mp 4275 1310 4278
intro 4279
dne 4280
mp 3597 4281 1310
refl 4263
law 4283
subst 4266 4263 1186 4282 4284
refl 1186
law 4286
subst 4264 1186 4263 4285 4287
+ 4265 354
= 4289 1
+ 315 1223
+ 753 4291
= 1 4261
= 4261 1
+ 753 315
+ 1223 4295
+ 354 344
+ 1186 4297
= 4298 1
+ 753 4263
+ 354 4265
= 4301 1302
+ 1 1186
= 2568 4303
spec 15 1223 1310
spec 4304 315 4305
refl 4300
law 4307
subst 4302 4263 4291 4306 4308
+ 1186 1302
+ 354 2568
= 4310 4311
+ 1365 8
+ 5 2686
= 4313 4314
all 4315
spec 34 1223 1310
spec 4316 753 4317
spec 4312 315 4318
subst 4299 4300 4292 4309 4319
= 4261 2568
+ 1 344
= 1842 4322
spec 15 315 1310
spec 4323 753 4324
refl 4242
law 4326
subst 4321 3674 4295 4325 4327
subst 4294 4296 4292 4320 4328
subst 4293 4242 4292 4329 4327
+ 4291 753
+ 344 1186
+ 4332 354
= 4333 1
+ 753 1223
+ 315 4335
+ 344 1302
+ 354 1842
= 4337 4338
+ 270 8
+ 5 3749
= 4340 4341
all 4342
spec 34 315 1310
spec 4343 753 4344
spec 4339 1223 4345
+ 1223 753
+ 315 4347
+ 1186 354
+ 344 4349
= 4350 1842
spec 4304 753 4305
refl 4348
law 4353
subst 4351 4347 4335 4352 4354
+ 4332 1
+ 344 2568
= 4356 4357
+ 270 5
+ 4359 1
= 4360 4340
all 4361
spec 23 315 1310
spec 4362 1223 4363
spec 4358 753 4364
subst 4334 4348 4336 4355 4365
subst 4334 4336 4292 4346 4366
= 4289 4260
+ 4263 753
refl 4369
law 4370
subst 4368 4263 4291 4306 4371
subst 4290 4331 4292 4367 4372
subst 4290 4292 4242 4330 4373
subst 4262 4263 1186 4288 4374
+ 1365 354
= 1 4376
refl 4259
law 4378
subst 4377 4259 1365 1310 4379
subst 4258 4259 4242 4375 4380
subst 4257 1365 4242 4381 3620
mp 4243 4256 4382
refl 344
law 4384
subst 4241 344 3674 4383 4385
mp 3675 4240 4386
mp 2498 4387 1310
mp 3673 4388 1310
mp 3649 4389 1310
refl 2468
law 4391
subst 3625 2466 112 4390 4392
subst 2472 2474 251 3624 4393
* 354 270
* 127 4395
* 17 4396
* 5 4397
= 1 2471
* 127 354
* 17 4400
* 5 4401
* 4402 270
* 249 315
* 112 4404
* 17 4405
* 4406 1231
= 4407 1
* 4401 270
* 5 4409
* 4405 1231
* 17 4411
= 4412 70
= 4411 1
* 4400 270
* 17 4415
* 4404 1231
* 112 4417
= 4418 498
* 4404 1
* 315 1
* 249 4421
= 4420 4422
* 251 5
* 4424 1
* 251 59
= 4425 4426
all 4427
spec 86 127 1310
spec 4428 354 4429
spec 4423 270 4430
refl 4416
law 4432
subst 4419 4415 4396 4431 4433
* 4405 1
* 112 4420
= 4435 4436
* 1322 1
* 127 59
= 4438 4439
all 4440
spec 86 17 1310
spec 4441 4400 4442
spec 4437 270 4443
subst 4414 4416 4397 4434 4444
refl 4410
law 4446
subst 4413 4409 4397 4445 4447
* 4406 1
* 17 4435
= 4449 4450
* 112 59
= 2268 4452
all 4453
spec 86 5 1310
spec 4454 4401 4455
spec 4451 270 4456
subst 4408 4410 4398 4448 4457
* 1 1231
= 2471 4459
= 2470 1
* 17 354
* 5 4462
* 127 4463
* 112 315
* 17 4465
* 249 4466
= 4467 1
* 127 4462
* 5 4469
* 249 4465
* 17 4471
= 4472 70
= 4471 1
* 17 127
* 4475 354
* 112 249
* 4477 1
* 112 2892
= 4478 4479
spec 4441 127 4442
spec 4480 354 4481
* 146 354
* 2286 315
* 1 315
= 4484 4485
= 2892 1321
spec 66 127 1310
spec 4487 17 4488
refl 4483
law 4490
subst 4486 146 4475 4489 4491
= 1 4484
* 2286 1
* 249 498
= 4494 4495
spec 4428 17 4429
spec 4496 354 4497
subst 4493 4483 4469 4498 4491
subst 4474 4483 4476 4492 4499
subst 4474 4476 4401 4482 4500
refl 4470
law 4502
subst 4473 4469 4401 4501 4503
* 5 127
* 4505 4462
* 17 249
* 4507 1
* 17 2892
= 4508 4509
spec 4454 127 4455
spec 4510 4462 4511
* 1322 4462
* 2193 4465
* 1 4465
= 4514 4515
spec 4487 5 4488
refl 4513
law 4518
subst 4516 1322 4505 4517 4519
= 1 4514
* 2193 1
* 249 70
= 4522 4523
spec 4428 5 4429
spec 4524 4462 4525
subst 4521 4513 4464 4526 4519
subst 4468 4513 4506 4520 4527
subst 4468 4506 4470 4512 4528
subst 4468 4470 4402 4504 4529
= 2470 2892
= 2469 1
* 5 17
* 4533 354
* 17 112
* 4535 1
* 17 498
= 4536 4537
spec 4454 17 4455
spec 4538 354 4539
= 2469 4485
* 1 112
= 498 4542
spec 66 17 1310
spec 4543 5 4544
refl 2466
law 4546
subst 4541 69 4533 4545 4547
subst 4532 4534 4463 4540 4548
refl 2467
law 4550
subst 4531 2466 4463 4549 4551
subst 4461 4464 4402 4530 4552
subst 4460 2467 4402 4553 4392
subst 2472 4403 4398 4458 4554
subst 4399 2468 4398 4555 4392
* 5 4475
* 4395 4557
* 315 1231
* 17 4477
* 4559 4560
= 4561 1
* 127 270
* 17 4563
* 5 4564
* 354 4565
* 249 1231
* 112 4567
* 17 4568
* 315 4569
= 4570 1
* 354 4564
* 5 4572
* 315 4568
* 17 4574
= 4575 70
= 4574 1
* 354 4563
* 17 4578
* 315 4567
* 112 4580
= 4581 498
= 4580 1
* 354 127
* 4584 270
* 315 249
* 4586 1231
= 4587 4459
= 4421 4485
spec 66 354 1310
spec 4589 127 4590
refl 4585
law 4592
subst 4588 4584 4400 4591 4593
= 1 4587
* 4586 1
* 315 2892
= 4596 4597
* 344 5
* 4599 1
* 344 59
= 4600 4601
all 4602
spec 86 354 1310
spec 4603 127 4604
spec 4598 270 4605
subst 4595 4585 4578 4606 4593
subst 4583 4585 4415 4594 4607
subst 4583 4415 4396 4431 4608
refl 4579
law 4610
subst 4582 4578 4396 4609 4611
* 4462 4563
* 4465 1
* 112 4421
= 4614 4615
spec 4441 354 4442
spec 4616 4563 4617
* 354 17
* 4619 4563
* 315 112
* 4621 4567
* 1 4567
= 4622 4623
spec 4589 17 4590
refl 4620
law 4626
subst 4624 4619 4462 4625 4627
= 1 4622
* 4621 1
* 315 498
= 4630 4631
spec 4603 17 4604
spec 4632 4563 4633
subst 4629 4620 4572 4634 4627
subst 4577 4620 4613 4628 4635
subst 4577 4613 4579 4618 4636
subst 4577 4579 4397 4612 4637
refl 4573
law 4639
subst 4576 4572 4397 4638 4640
* 5 354
* 4642 4564
* 17 315
* 4644 1
* 17 4421
= 4645 4646
spec 4454 354 4455
spec 4647 4564 4648
* 354 5
* 4650 4564
* 315 17
* 4652 4568
* 1 4568
= 4653 4654
spec 4589 5 4590
refl 4651
law 4657
subst 4655 4650 4642 4656 4658
= 1 4653
* 4652 1
* 315 70
= 4661 4662
spec 4603 5 4604
spec 4663 4564 4664
subst 4660 4651 4566 4665 4658
subst 4571 4651 4643 4659 4666
subst 4571 4643 4573 4649 4667
subst 4571 4573 4398 4641 4668
* 270 4557
* 354 4670
* 1231 4560
* 315 4672
= 4673 4421
= 4672 1
* 270 4475
* 5 4676
* 1231 4477
* 17 4678
= 4679 70
= 4678 1
* 270 127
* 17 4682
* 1231 249
* 112 4684
= 4685 498
* 1231 1
= 4687 4459
spec 66 270 1310
spec 4688 127 4689
refl 4683
law 4691
subst 4686 4682 4563 4690 4692
* 17 270
* 4694 127
* 112 1231
* 4696 1
* 112 4687
= 4697 4698
spec 4441 270 4442
spec 4699 127 4700
* 270 17
* 4702 127
* 1231 112
* 4704 249
= 4705 1321
spec 4688 17 4689
refl 4703
law 4708
subst 4706 4702 4694 4707 4709
= 1 4705
* 4704 1
* 1231 498
= 4712 4713
* 1194 5
* 4715 1
* 1194 59
= 4716 4717
all 4718
spec 86 270 1310
spec 4719 17 4720
spec 4714 127 4721
subst 4711 4703 4676 4722 4709
subst 4681 4703 4695 4710 4723
subst 4681 4695 4683 4701 4724
subst 4681 4683 4564 4693 4725
refl 4677
law 4727
subst 4680 4676 4564 4726 4728
* 5 270
* 4730 4475
* 17 1231
* 4732 1
* 17 4687
= 4733 4734
spec 4454 270 4455
spec 4735 4475 4736
* 270 5
* 4738 4475
* 1231 17
* 4740 4477
* 1 4477
= 4741 4742
spec 4688 5 4689
refl 4739
law 4745
subst 4743 4738 4730 4744 4746
= 1 4741
* 4740 1
* 1231 70
= 4749 4750
spec 4719 5 4720
spec 4751 4475 4752
subst 4748 4739 4670 4753 4746
subst 4675 4739 4731 4747 4754
subst 4675 4731 4677 4737 4755
subst 4675 4677 4565 4729 4756
refl 4671
law 4758
subst 4674 4670 4565 4757 4759
* 4559 1
* 315 4687
= 4761 4762
spec 4603 270 4604
spec 4763 4557 4764
subst 4562 4671 4566 4760 4765
subst 4562 4566 4398 4669 4766
* 4395 2264
* 4559 2459
= 4769 4761
= 2459 1
* 4475 5
* 4477 17
= 4773 1
* 17 4505
* 112 4507
= 4776 1
* 4533 127
spec 4538 127 4539
* 69 127
* 592 249
= 4781 1321
refl 4780
law 4783
subst 4782 69 4533 4545 4784
= 1 4781
* 592 1
* 112 70
= 4787 4788
spec 4441 5 4442
spec 4789 127 4790
subst 4786 4780 4775 4791 4784
subst 4777 4780 4778 4785 4792
subst 4777 4778 4557 4779 4793
* 17 1322
* 112 2193
= 4796 498
refl 4795
law 4798
subst 4797 1322 4505 4517 4799
spec 4480 5 4481
subst 4774 4795 4775 4800 4801
subst 4774 4775 4557 4794 4802
* 1 17
= 2459 4804
refl 2264
law 4806
subst 4805 146 4475 4489 4807
subst 4771 4772 4557 4803 4808
refl 4768
law 4810
subst 4770 2264 4557 4809 4811
* 1 2459
= 2463 4813
spec 4688 354 4689
refl 2462
law 4816
subst 4814 2435 4395 4815 4817
subst 2465 4768 4558 4812 4818
subst 2465 4558 4398 4767 4819
subst 2465 4398 2468 4556 4820
subst 2465 2468 251 4394 4821
subst 2464 2462 251 4822 4817
* 146 1231
* 4824 5
* 4825 1194
* 2286 1194
* 4827 17
* 4828 1223
= 4829 1
* 2304 1194
= 4259 1365
= 2561 1365
imp 4833 89
all 4834
imp 4835 89
imp 4836 2905
= 2691 2574
imp 2765 2979
imp 4839 89
imp 4840 89
imp 2612 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 3593 4858
imp 4859 89
imp 4837 4860
imp 4861 89
= 2679 1329
imp 4863 89
all 4864
imp 4865 89
imp 4866 3091
= 2907 1445
imp 4868 89
all 4869
imp 4870 89
= 2912 2523
imp 2973 3165
imp 4873 89
imp 4874 89
imp 2729 4875
imp 4876 89
imp 4877 89
imp 4872 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4871 4892
imp 4893 89
imp 4867 4894
imp 4895 89
= 4376 1329
* 251 1
* 4898 1223
= 4899 753
imp 3882 4900
imp 2558 4901
imp 2832 4902
imp 4897 4903
imp 4896 4904
= 2900 1445
imp 4906 89
all 4907
imp 4908 89
imp 4909 3278
= 3093 1543
imp 4911 89
all 4912
imp 4913 89
= 3098 2737
imp 3159 3352
imp 4916 89
imp 4917 89
imp 2949 4918
imp 4919 89
imp 4920 89
imp 4915 4921
imp 4922 89
imp 4923 89
all 4924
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
imp 4914 4935
imp 4936 89
imp 4910 4937
imp 4938 89
+ 1329 315
= 4940 1445
= 2648 354
imp 2414 4942
imp 3239 4943
imp 3029 4944
imp 4941 4945
imp 4939 4946
all 4947
= 3086 1543
imp 4949 89
all 4950
imp 4951 89
= 1365 0
imp 4952 4953
= 3280 2574
imp 4955 89
all 4956
imp 4957 89
= 3285 2584
* 59 2574
= 4960 17
imp 4961 89
imp 417 4962
imp 4963 89
imp 4964 89
imp 3346 4965
imp 4966 89
imp 4967 89
imp 3135 4968
imp 4969 89
imp 4970 89
imp 4959 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
all 4983
imp 4984 89
imp 4958 4985
imp 4986 89
imp 4954 4987
imp 4988 89
+ 1445 344
= 4990 1543
imp 2188 2767
imp 2647 4992
imp 3215 4993
imp 4991 4994
imp 4989 4995
all 4996
all 4997
= 3273 2574
imp 4999 89
all 5000
imp 5001 89
= 1329 0
imp 5002 5003
= 3391 2523
imp 5005 89
all 5006
imp 5007 89
= 3396 2701
* 59 2523
= 5010 17
imp 5011 89
imp 417 5012
imp 5013 89
imp 5014 89
imp 3457 5015
imp 5016 89
imp 5017 89
imp 3322 5018
imp 5019 89
imp 5020 89
imp 5009 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5008 5035
imp 5036 89
imp 5004 5037
imp 5038 89
imp 417 2975
imp 2765 5040
imp 2612 5041
imp 4838 5042
imp 5039 5043
all 5044
all 5045
all 5046
= 3385 2523
imp 5048 89
all 5049
imp 5050 89
imp 5051 1177
+ 2523 1
= 5053 2737
imp 5054 89
all 5055
imp 5056 89
+ 2701 112
= 5058 2576
= 353 3297
imp 5060 89
all 5061
imp 5062 89
+ 3302 127
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 3294 5072
imp 5073 89
imp 5074 89
imp 269 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 1265
imp 5084 89
imp 5085 89
imp 3433 5086
imp 5087 89
imp 5088 89
imp 5059 5089
imp 5090 89
imp 5091 89
all 5092
imp 5093 89
imp 5094 89
all 5095
imp 5096 89
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
all 5101
imp 5102 89
imp 5057 5103
imp 5104 89
imp 5052 5105
imp 5106 89
imp 2973 1290
imp 2729 5108
imp 4872 5109
imp 5107 5110
all 5111
all 5112
all 5113
all 5114
spec 3566 1186 3567
spec 5115 1194 5116
spec 5047 753 5117
spec 4998 251 5118
spec 4948 249 5119
spec 4905 5 5120
mp 4862 5121 1310
mp 4832 5122 1310
mp 2558 5123 1310
mp 2867 5124 1310
mp 3649 5125 1310
* 4804 1223
= 4829 5127
imp 4158 2684
imp 2647 2771
imp 5130 89
imp 5131 89
imp 3215 5132
imp 5133 89
imp 5134 89
imp 4160 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 3597 5149
imp 5150 89
imp 5129 5151
imp 5152 89
= 4265 1365
* 2892 1194
= 5155 251
imp 2188 5156
imp 2867 5157
imp 2558 5158
imp 5154 5159
imp 4862 5160
+ 1365 270
= 5162 1329
= 3264 753
imp 2891 5164
imp 3053 5165
imp 2832 5166
imp 5163 5167
imp 4896 5168
all 5169
+ 1329 1231
= 5171 1445
imp 3077 2649
imp 3239 5173
imp 4121 5174
imp 5172 5175
imp 4939 5176
all 5177
all 5178
imp 417 2767
imp 2647 5180
imp 3215 5181
imp 4160 5182
imp 4989 5183
all 5184
all 5185
all 5186
imp 5002 1177
imp 3322 3460
imp 5189 89
imp 5190 89
imp 5009 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5008 5205
imp 5206 89
imp 5188 5207
imp 5208 89
imp 2612 3482
imp 4838 5210
imp 5209 5211
all 5212
all 5213
all 5214
all 5215
= 3385 251
imp 5217 89
all 5218
imp 5219 89
imp 5220 1177
= 1179 2737
imp 5222 89
all 5223
imp 5224 89
= 1184 2576
imp 3433 1268
imp 5227 89
imp 5228 89
imp 5226 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5225 5243
imp 5244 89
imp 5221 5245
imp 5246 89
= 250 2523
imp 2729 1291
imp 5248 5249
imp 5247 5250
all 5251
all 5252
all 5253
all 5254
all 5255
spec 1300 1186 1310
spec 5256 1223 5257
spec 5216 1231 5258
spec 5187 315 5259
spec 5179 249 5260
spec 5170 127 5261
spec 5161 17 5262
mp 5153 5263 1310
mp 4267 5264 4282
mp 2867 5265 1310
mp 2522 5266 1310
mp 3673 5267 1310
refl 4826
law 5269
subst 5128 4824 249 5268 5270
subst 4830 4831 251 5126 5271
* 1231 1194
* 127 5273
* 17 5274
* 5 5275
= 1 4829
* 127 1231
* 17 5278
* 5 5279
* 5280 1194
* 249 1194
* 112 5282
* 17 5283
* 5284 1223
= 5285 1
* 5279 1194
* 5 5287
* 5283 1223
* 17 5289
= 5290 70
= 5289 1
* 5278 1194
* 17 5293
* 5282 1223
* 112 5295
= 5296 498
* 5282 1
* 1194 1
* 249 5299
= 5298 5300
spec 4428 1231 4429
spec 5301 1194 5302
refl 5294
law 5304
subst 5297 5293 5274 5303 5305
* 5283 1
* 112 5298
= 5307 5308
spec 4441 5278 4442
spec 5309 1194 5310
subst 5292 5294 5275 5306 5311
refl 5288
law 5313
subst 5291 5287 5275 5312 5314
* 5284 1
* 17 5307
= 5316 5317
spec 4454 5279 4455
spec 5318 1194 5319
subst 5286 5288 5276 5315 5320
* 1 1223
= 4829 5322
= 4828 1
* 5279 5
* 5283 17
= 5326 1
* 5 5278
* 17 5328
* 17 5282
* 112 5330
= 5331 1
* 4533 5278
spec 4538 5278 4539
* 69 5278
* 592 5282
* 1 5282
= 5336 5337
refl 5335
law 5339
subst 5338 69 4533 4545 5340
= 1 5336
spec 4789 5278 4790
subst 5342 5335 5329 5343 5340
subst 5332 5335 5333 5341 5344
subst 5332 5333 5280 5334 5345
* 5278 5
* 17 5347
* 5282 17
* 112 5349
= 5350 498
= 5349 1
* 5 1231
* 127 5353
* 17 1194
* 249 5355
= 5356 1
* 4505 1231
spec 4510 1231 4511
* 1322 1231
* 2193 1194
* 1 1194
= 5361 5362
refl 5360
law 5364
subst 5363 1322 4505 4517 5365
= 1 5361
spec 4524 1231 4525
subst 5367 5360 5354 5368 5365
subst 5357 5360 5358 5366 5369
subst 5357 5358 5328 5359 5370
* 1231 5
* 127 5372
* 1194 17
* 249 5374
= 5375 2892
= 5299 5362
spec 66 1231 1310
spec 5377 5 5378
refl 5373
law 5380
subst 5376 5372 5353 5379 5381
spec 5301 5 5302
subst 5352 5373 5354 5382 5383
subst 5352 5354 5328 5371 5384
refl 5348
law 5386
subst 5351 5347 5328 5385 5387
spec 5309 5 5310
subst 5327 5348 5329 5388 5389
subst 5327 5329 5280 5346 5390
= 4828 4804
= 4827 1
* 4475 1231
spec 4480 1231 4481
= 4827 5362
refl 4824
law 5397
subst 5396 146 4475 4489 5398
subst 5393 5394 5279 5395 5399
refl 4825
law 5401
subst 5392 4824 5279 5400 5402
subst 5324 5325 5280 5391 5403
subst 5323 4825 5280 5404 5270
subst 4830 5281 5276 5321 5405
subst 5277 4826 5276 5406 5270
* 5273 4557
* 1194 1223
* 5409 4560
= 5410 1
* 127 1194
* 17 5412
* 5 5413
* 1231 5414
* 249 1223
* 112 5416
* 17 5417
* 1194 5418
= 5419 1
* 1231 5413
* 5 5421
* 1194 5417
* 17 5423
= 5424 70
= 5423 1
* 1231 5412
* 17 5427
* 1194 5416
* 112 5429
= 5430 498
= 5429 1
* 1231 127
* 5433 1194
* 1194 249
* 5435 1223
= 5436 5322
spec 5377 127 5378
refl 5434
law 5439
subst 5437 5433 5278 5438 5440
= 1 5436
* 5435 1
* 1194 2892
= 5443 5444
* 1223 5
* 5446 1
* 1223 59
= 5447 5448
all 5449
spec 86 1231 1310
spec 5450 127 5451
spec 5445 1194 5452
subst 5442 5434 5427 5453 5440
subst 5432 5434 5293 5441 5454
subst 5432 5293 5274 5303 5455
refl 5428
law 5457
subst 5431 5427 5274 5456 5458
* 4732 5412
* 112 1194
* 5461 1
* 112 5299
= 5462 5463
spec 4441 1231 4442
spec 5464 5412 5465
* 4740 5412
* 1194 112
* 5468 5416
* 1 5416
= 5469 5470
spec 5377 17 5378
refl 5467
law 5473
subst 5471 4740 4732 5472 5474
= 1 5469
* 5468 1
* 1194 498
= 5477 5478
spec 5450 17 5451
spec 5479 5412 5480
subst 5476 5467 5421 5481 5474
subst 5426 5467 5460 5475 5482
subst 5426 5460 5428 5466 5483
subst 5426 5428 5275 5459 5484
refl 5422
law 5486
subst 5425 5421 5275 5485 5487
* 5353 5413
* 5355 1
* 17 5299
= 5490 5491
spec 4454 1231 4455
spec 5492 5413 5493
* 5372 5413
* 5374 5417
* 1 5417
= 5496 5497
refl 5495
law 5499
subst 5498 5372 5353 5379 5500
= 1 5496
* 5374 1
* 1194 70
= 5503 5504
spec 5450 5 5451
spec 5505 5413 5506
subst 5502 5495 5415 5507 5500
subst 5420 5495 5489 5501 5508
subst 5420 5489 5422 5494 5509
subst 5420 5422 5276 5488 5510
* 1194 4557
* 1231 5512
* 1223 4560
* 1194 5514
= 5515 5299
= 5514 1
* 1194 4475
* 5 5518
* 1223 4477
* 17 5520
= 5521 70
= 5520 1
* 1194 127
* 17 5524
* 1223 249
* 112 5526
= 5527 498
* 1223 1
= 5529 5322
spec 66 1194 1310
spec 5530 127 5531
refl 5525
law 5533
subst 5528 5524 5412 5532 5534
* 5355 127
* 112 1223
* 5537 1
* 112 5529
= 5538 5539
spec 4441 1194 4442
spec 5540 127 5541
* 5374 127
* 1223 112
* 5544 249
= 5545 1321
spec 5530 17 5531
refl 5543
law 5548
subst 5546 5374 5355 5547 5549
= 1 5545
* 5544 1
* 1223 498
= 5552 5553
* 1186 5
* 5555 1
* 1186 59
= 5556 5557
all 5558
spec 86 1194 1310
spec 5559 17 5560
spec 5554 127 5561
subst 5551 5543 5518 5562 5549
subst 5523 5543 5536 5550 5563
subst 5523 5536 5525 5542 5564
subst 5523 5525 5413 5535 5565
refl 5519
law 5567
subst 5522 5518 5413 5566 5568
* 5 1194
* 5570 4475
* 17 1223
* 5572 1
* 17 5529
= 5573 5574
spec 4454 1194 4455
spec 5575 4475 5576
* 4715 4475
* 1223 17
* 5579 4477
= 5580 4742
spec 5530 5 5531
refl 5578
law 5583
subst 5581 4715 5570 5582 5584
= 1 5580
* 5579 1
* 1223 70
= 5587 5588
spec 5559 5 5560
spec 5589 4475 5590
subst 5586 5578 5512 5591 5584
subst 5517 5578 5571 5585 5592
subst 5517 5571 5519 5577 5593
subst 5517 5519 5414 5569 5594
refl 5513
law 5596
subst 5516 5512 5414 5595 5597
* 5409 1
* 1194 5529
= 5599 5600
spec 5450 1194 5451
spec 5601 4557 5602
subst 5411 5513 5415 5598 5603
subst 5411 5415 5276 5511 5604
* 5273 2264
* 5409 2459
= 5607 5599
refl 5606
law 5609
subst 5608 2264 4557 4809 5610
= 2460 4813
spec 5530 1231 5531
* 2434 2264
refl 5614
law 5615
subst 5612 2434 5273 5613 5616
subst 2461 5606 5408 5611 5617
subst 2461 5408 5276 5605 5618
subst 2461 5276 4826 5407 5619
subst 2461 4826 251 5272 5620
subst 2461 251 2462 4823 5621
subst 2458 2264 193 1310 5622
mp 2439 2455 5623
mp 2436 1310 5624
intro 5625
gen 5626
mp 2267 2433 5627
intro 5628
dne 5629
mp 2263 1310 5630
intro 5631
gen 5632
mp 2259 2260 5633
intro 5634
dne 5635
mp 2233 1310 5636
intro 5637
gen 5638
mp 2226 2227 5639
intro 5640
dne 5641
mp 2230 1310 5642
intro 5643
gen 5644
mp 2226 2227 5645
intro 5646
dne 5647
mp 2200 1310 5648
intro 5649
gen 5650
mp 2190 2191 5651
intro 5652
dne 5653
mp 2197 1310 5654
intro 5655
gen 5656
mp 2190 2191 5657
intro 5658
dne 5659
mp 2194 1310 5660
intro 5661
gen 5662
mp 2190 2191 5663
intro 5664
dne 5665
mp 2164 1310 5666
intro 5667
gen 5668
mp 1305 1310 5669
intro 5670
dne 5671
mp 1309 1310 5672
intro 5673
mp 1307 2162 5674
intro 5675
dne 5676
intro 5677
intro 5678
intro 5679
intro 5680
intro 5681
intro 5682
gen 5683
gen 5684
gen 5685
gen 5686
gen 5687
gen 5688
intro 5689
gen 5690
gen 5691
gen 5692
intro 5693
mp 1286 1310 1310
intro 5695
intro 5696
mp 1288 1310 5697
intro 5698
dne 5699
spec 1181 112 1310
mp 252 5701 1310
intro 5702
mp 1183 5700 5703
* 69 249
= 5705 112
* 592 251
= 5707 127
* 2473 753
= 5709 249
* 1308 354
= 5711 251
* 2163 315
= 5713 1
= 1 753
= 1311 1197
imp 5716 89
all 5717
imp 5718 89
+ 1202 315
= 17 5720
imp 5721 89
all 5722
imp 5723 89
imp 5724 89
imp 5719 5725
imp 5726 89
imp 5727 89
imp 1193 5728
imp 5729 89
imp 5730 89
imp 269 5731
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
= 1432 1375
imp 5740 89
all 5741
imp 5742 89
+ 1380 344
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
imp 1372 5752
imp 5753 89
imp 5754 89
imp 269 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
= 753 1
imp 2891 5764
imp 5763 5765
imp 3077 104
imp 1504 5767
all 5768
spec 1169 344 1310
spec 5769 251 5770
spec 5766 17 5771
mp 5739 5772 1310
mp 1222 5773 1310
refl 251
law 5775
subst 5715 251 17 5774 5776
* 1321 315
= 5778 112
= 2840 1234
imp 5780 89
all 5781
imp 5782 89
+ 1239 354
= 17 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5783 5789
imp 5790 89
imp 5791 89
imp 1230 5792
imp 5793 89
imp 5794 89
imp 269 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
all 5801
imp 5802 89
= 251 1
imp 2188 5804
imp 5739 5805
imp 2891 104
imp 1400 5807
all 5808
spec 1169 315 1310
spec 5809 249 5810
spec 5806 5 5811
mp 5803 5812 1310
mp 1259 5813 1310
subst 1324 249 5 5814 1622
* 70 315
= 5816 112
= 1 249
= 1172 1647
imp 5819 89
all 5820
imp 5821 89
+ 1652 753
= 17 5823
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
imp 5822 5828
imp 5829 89
imp 5830 89
imp 1645 5831
imp 5832 89
imp 5833 89
imp 269 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
= 2840 1741
imp 5843 89
all 5844
imp 5845 89
+ 1746 354
= 17 5847
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
imp 5846 5852
imp 5853 89
imp 5854 89
imp 1739 5855
imp 5856 89
imp 5857 89
imp 269 5858
imp 5859 89
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
= 249 1
imp 3882 5867
imp 5866 5868
imp 2414 104
imp 1259 5870
all 5871
spec 1169 753 1310
spec 5872 127 5873
spec 5869 1 5874
mp 5842 5875 1310
imp 746 309
all 5877
all 5878
* 238 5
s 5880
= 353 5881
imp 5882 89
all 5883
imp 5884 89
* 1 5881
+ 5886 127
= 17 5887
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
imp 5885 5892
imp 5893 89
imp 5894 89
imp 5879 5895
imp 5896 89
imp 5897 89
imp 269 5898
imp 5899 89
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
= 1184 3674
+ 1 127
= 5908 4260
= 127 354
imp 5909 5910
+ 1 249
= 5912 13
= 249 5
imp 5913 5914
all 5915
spec 46 112 1310
spec 5916 753 5917
spec 5911 315 5918
+ 344 127
= 5920 1
= 1 3833
refl 3674
law 5923
subst 5922 3674 344 1310 5924
subst 5921 344 3674 5925 1310
mp 5907 5919 5926
subst 5906 112 753 5927 1310
mp 2224 5876 5928
refl 127
law 5930
subst 5818 127 1 5929 5931
subst 5817 1 127 5932 1310
subst 5779 5 249 5815 5933
subst 5714 17 251 5777 5934
intro 5935
mp 1261 1310 1310
intro 5937
intro 5938
mp 1263 1310 5939
intro 5940
dne 5941
mp 1261 5936 5942
intro 5943
mp 417 1310 1310
intro 5945
intro 5946
mp 1263 1310 5947
intro 5948
dne 5949
mp 417 5944 5950
intro 5951
mp 1264 1310 1310
intro 5953
intro 5954
mp 1266 1310 5955
intro 5956
dne 5957
mp 1264 5952 5958
intro 5959
mp 1259 1310 1310
intro 5961
intro 5962
mp 1266 1310 5963
intro 5964
dne 5965
mp 1259 5960 5966
intro 5967
mp 1267 1310 1310
intro 5969
intro 5970
mp 1269 1310 5971
intro 5972
dne 5973
mp 1267 5968 5974
intro 5975
mp 1222 1310 1310
intro 5977
intro 5978
mp 1269 1310 5979
intro 5980
dne 5981
mp 1222 5976 5982
intro 5983
mp 1270 1310 1310
intro 5985
intro 5986
mp 1272 1310 5987
intro 5988
dne 5989
mp 1270 5984 5990
intro 5991
mp 1185 1310 1310
intro 5993
intro 5994
mp 1272 1310 5995
intro 5996
dne 5997
mp 1185 5992 5998
intro 5999
mp 1273 6000 1310
mp 5712 1310 6001
intro 6002
gen 6003
mp 1275 1310 6004
intro 6005
dne 6006
mp 5710 1310 6007
intro 6008
gen 6009
mp 1278 1310 6010
intro 6011
dne 6012
mp 5708 1310 6013
intro 6014
gen 6015
mp 1281 1310 6016
intro 6017
dne 6018
mp 5706 1310 6019
intro 6020
gen 6021
mp 1284 5704 6022
intro 6023
dne 6024
intro 6025
intro 6026
intro 6027
intro 6028
intro 6029
gen 6030
gen 6031
gen 6032
gen 6033
gen 6034
gen 6035
gen 6036
mp 1301 5694 6037
intro 6038
= 169 1171
imp 6040 89
all 6041
imp 6042 89
imp 6043 309
all 6044
all 6045
s 313
* 6047 5
s 6048
= 353 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 127
= 17 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
imp 6062 89
imp 6046 6063
imp 6064 89
imp 6065 89
imp 269 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
= 239 6049
imp 6075 89
all 6076
imp 6077 89
+ 6054 112
= 17 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6078 6084
imp 6085 89
imp 6086 89
imp 6046 6087
imp 6088 89
imp 6089 89
imp 269 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 104
imp 6074 6099
all 6100
all 6101
imp 1169 6102
all 6103
= 353 256
imp 6105 89
all 6106
imp 6107 89
+ 261 127
= 17 6109
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
imp 6108 6114
imp 6115 89
imp 6116 89
imp 463 6117
imp 6118 89
imp 6119 89
imp 269 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
imp 6125 89
all 6126
imp 6127 89
imp 1066 104
imp 6128 6129
all 6130
all 6131
ind 1169
= 17 1
spec 1068 1 1310
mp 1066 6135 1310
subst 1627 1 51 6136 2025
spec 1068 5 1310
mp 6128 6138 1310
subst 6134 51 1 6137 6139
intro 6140
intro 6141
gen 6142
gen 6143
mp 6132 6133 6144
= 17 547
imp 6146 89
imp 417 6147
imp 6148 89
imp 6149 89
all 6150
= 169 355
imp 6152 89
all 6153
imp 6154 89
imp 6155 309
all 6156
all 6157
s 390
* 6159 5
s 6160
= 239 6161
imp 6162 89
all 6163
imp 6164 89
* 1 6161
+ 6166 112
= 17 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6165 6172
imp 6173 89
imp 6174 89
imp 6158 6175
imp 6176 89
imp 6177 89
imp 269 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
all 6184
imp 6185 89
= 169 315
imp 6187 89
all 6188
imp 6189 89
imp 6190 309
all 6191
all 6192
* 1171 5
s 6194
= 239 6195
imp 6196 89
all 6197
imp 6198 89
* 1 6195
+ 6200 112
= 17 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6199 6206
imp 6207 89
imp 6208 89
imp 6193 6209
imp 6210 89
imp 6211 89
imp 269 6212
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
= 5 799
imp 6221 89
imp 6220 6222
imp 6223 89
imp 6224 89
all 6225
imp 6226 89
imp 6186 6227
spec 1137 17 1310
spec 6228 5 6229
mp 6074 6230 1310
= 17 799
imp 6232 89
imp 6220 6233
imp 6234 89
imp 6235 89
all 6236
= 353 6161
imp 6238 89
all 6239
imp 6240 89
+ 6166 127
= 17 6242
imp 6243 89
all 6244
imp 6245 89
imp 6246 89
imp 6241 6247
imp 6248 89
imp 6249 89
imp 6158 6250
imp 6251 89
imp 6252 89
imp 269 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
= 169 316
imp 6262 89
all 6263
imp 6264 89
imp 6265 309
all 6266
all 6267
s 1171
* 6269 5
s 6270
= 239 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 112
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
imp 6284 89
imp 6268 6285
imp 6286 89
imp 6287 89
imp 269 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 239 357
imp 6297 89
all 6298
imp 6299 89
+ 362 112
= 17 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 89
imp 351 6309
imp 6310 89
imp 6311 89
imp 269 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
* 313 1
= 5 6321
imp 6322 89
imp 6320 6323
imp 6324 89
imp 6325 89
all 6326
imp 6327 89
imp 6296 6328
spec 1137 112 1310
spec 6329 5 6330
mp 6261 6331 1310
= 112 17
= 127 1
* 313 17
= 6335 1
= 1 112
mp 6232 1310 1310
intro 6338
intro 6339
mp 6234 1310 6340
intro 6341
dne 6342
refl 17
law 6344
subst 6337 17 799 6343 6345
= 6335 6321
= 353 6195
imp 6348 89
all 6349
imp 6350 89
+ 6200 127
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 6193 6360
imp 6361 89
imp 6362 89
imp 269 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
= 314 357
imp 6372 89
all 6373
imp 6374 89
+ 362 249
= 17 6376
imp 6377 89
all 6378
imp 6379 89
imp 6380 89
imp 6375 6381
imp 6382 89
imp 6383 89
imp 351 6384
imp 6385 89
imp 6386 89
imp 269 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6320 6134
imp 6395 6396
imp 2257 104
imp 1696 6398
all 6399
spec 6400 5 1310
spec 6397 1 6401
= 112 796
imp 6403 89
imp 6371 6404
mp 6371 1310 1310
intro 6406
intro 6407
mp 6405 1310 6408
intro 6409
dne 6410
mp 6371 6402 6411
mp 6220 1310 1310
intro 6413
intro 6414
mp 6234 1310 6415
intro 6416
dne 6417
mp 6220 6412 6418
refl 796
law 6420
subst 6347 5 1 6419 6421
subst 6336 799 17 6346 6422
mp 6403 1310 1310
intro 6424
intro 6425
mp 6405 1310 6426
intro 6427
dne 6428
subst 6334 796 17 6423 6429
mp 6333 1310 6430
intro 6431
gen 6432
mp 6237 6332 6433
intro 6434
dne 6435
mp 37 1310 6436
intro 6437
gen 6438
mp 6151 6231 6439
intro 6440
dne 6441
intro 6442
intro 6443
gen 6444
gen 6445
intro 6446
gen 6447
mp 6104 6145 6448
mp 1170 6039 6449
intro 6450
imp 1093 489
all 6452
imp 1140 6453
all 6454
imp 1066 489
all 6456
ind 1140
spec 480 0 1310
subst 489 51 1 6137 6459
intro 6460
gen 6461
mp 6457 6458 6462
= 5 547
imp 6464 89
imp 417 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6098 6470
spec 1137 5 1310
spec 6471 1 6472
mp 1093 6473 1310
= 1 17
refl 5
law 6476
subst 6475 5 1128 1310 6477
= 476 238
imp 6479 89
all 6480
imp 6481 89
= 476 352
imp 6483 89
all 6484
imp 6485 89
= 476 796
imp 6487 89
all 6488
imp 6489 89
imp 489 6490
imp 6486 6491
spec 496 168 1310
spec 6492 1 6493
spec 480 17 1310
mp 6482 6494 6495
imp 417 489
spec 6497 1 1310
mp 1127 6498 1310
mp 489 6496 6499
subst 489 1128 5 6478 6500
intro 6501
mp 1129 1310 1310
intro 6503
intro 6504
mp 1131 1310 6505
intro 6506
dne 6507
mp 1129 6502 6508
intro 6509
mp 1127 1310 1310
intro 6511
intro 6512
mp 1131 1310 6513
intro 6514
dne 6515
mp 1127 6510 6516
intro 6517
mp 1132 6518 1310
mp 485 1310 6519
intro 6520
gen 6521
mp 1134 6474 6522
intro 6523
dne 6524
intro 6525
gen 6526
intro 6527
gen 6528
mp 6455 6463 6529
mp 1141 6451 6530
intro 6531
imp 6151 89
= 112 799
imp 6534 89
imp 6220 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
s 6335
= 7 6541
imp 6542 89
all 6543
imp 6544 89
* 1 6541
+ 6546 5
= 112 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6545 6552
imp 6553 89
imp 6554 89
all 6555
= 249 282
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
imp 280 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
all 6566
spec 579 5 1310
spec 6567 1 6568
spec 577 112 6569
= 127 6321
imp 6571 89
imp 6320 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
spec 6575 1 1310
= 127 262
imp 6579 89
all 6580
imp 6581 89
imp 6582 89
imp 260 6583
imp 6584 89
= 251 282
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 280 6590
imp 6591 89
= 251 301
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 299 6597
imp 6598 89
imp 6592 6599
imp 386 6600
all 6601
all 6602
= 169 392
imp 6604 89
all 6605
imp 6606 89
+ 397 17
= 127 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6607 6613
imp 6614 89
imp 6615 89
imp 6603 6616
imp 6617 89
imp 6618 89
imp 6585 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
spec 6218 17 1310
* 51 17
s 6626
= 254 6627
imp 6628 89
all 6629
imp 6630 89
* 1 6627
+ 6632 51
= 112 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6631 6638
imp 6639 89
* 293 127
s 6641
= 292 6642
imp 6643 89
all 6644
imp 6645 89
* 1 6642
+ 6647 290
= 249 6648
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
imp 6646 6653
imp 6654 89
imp 972 6655
imp 1097 6656
all 6657
all 6658
imp 6659 6555
imp 6660 89
imp 6661 89
imp 6640 6662
imp 6663 89
spec 6622 5 1310
mp 6640 1310 1310
= 239 355
imp 6667 89
all 6668
imp 6669 89
= 7 619
imp 6671 89
all 6672
imp 6673 89
* 1 619
+ 6675 5
= 251 6676
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 6674 6681
imp 6682 89
+ 5881 1
s 238
* 6685 249
s 6686
= 6684 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 5880
= 251 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
imp 6683 6700
imp 6670 6701
* 293 251
s 6703
= 292 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 290
= 753 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 762 6717
imp 6265 6718
all 6719
spec 6720 5 1310
spec 6702 1 6721
= 1864 1171
imp 6723 89
all 6724
imp 6725 89
= 239 354
imp 6727 89
all 6728
imp 6729 89
= 1302 5
imp 6731 89
all 6732
imp 6733 89
= 239 5
imp 6735 89
all 6736
imp 6737 89
imp 6734 6738
imp 6730 6739
= 353 17
imp 6741 89
all 6742
imp 6743 89
= 353 5
imp 6745 89
all 6746
imp 6747 89
imp 108 6748
imp 6744 6749
all 6750
spec 125 6 1310
spec 6751 251 6752
spec 6740 390 6753
mp 1097 6754 1310
spec 102 251 1310
mp 6726 6755 6756
mp 6043 6722 6757
mp 972 6758 1310
intro 6759
intro 6760
gen 6761
gen 6762
mp 6659 1310 6763
mp 6554 6764 1310
intro 6765
mp 6661 6666 6766
intro 6767
mp 6664 6665 6768
intro 6769
mp 6624 6625 6770
intro 6771
mp 6220 1310 6772
+ 1102 1
* 6047 17
s 6775
= 6774 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 1101
= 112 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
= 353 6776
imp 6790 89
all 6791
imp 6792 89
+ 6781 127
= 112 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
* 6159 112
s 6802
= 314 6803
imp 6804 89
all 6805
imp 6806 89
* 1 6803
+ 6808 249
= 127 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6807 6814
imp 6815 89
= 7 6803
imp 6817 89
all 6818
imp 6819 89
+ 6808 5
= 127 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6820 6826
imp 6827 89
imp 6828 6334
imp 6816 6829
* 6269 127
s 6831
= 169 6832
imp 6833 89
all 6834
imp 6835 89
* 1 6832
+ 6837 17
= 249 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6836 6843
imp 6844 89
= 7 6832
imp 6846 89
all 6847
imp 6848 89
+ 6837 5
= 249 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6849 6855
imp 6856 89
imp 6857 104
imp 6845 6858
all 6859
= 169 619
imp 6861 89
all 6862
imp 6863 89
+ 6675 17
= 251 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6864 6870
imp 6871 89
imp 6683 104
imp 6872 6873
all 6874
all 6875
= 753 697
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 695 6881
imp 6882 89
= 753 845
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 844 6888
imp 6889 89
imp 6890 104
imp 6883 6891
all 6892
all 6893
all 6894
spec 858 17 1310
spec 6895 5 6896
spec 6876 352 6897
spec 6860 112 6898
spec 6830 799 6899
mp 6801 6900 1310
= 314 313
imp 6902 89
all 6903
imp 6904 89
= 2313 390
imp 6906 89
all 6907
imp 6908 89
* 390 112
s 6910
= 7 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 5
= 127 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
+ 392 1
= 6925 6803
imp 6926 89
all 6927
imp 6928 89
+ 6808 391
= 127 6930
imp 6931 89
all 6932
imp 6933 89
imp 6934 89
imp 6929 6935
imp 6936 89
imp 6924 6937
imp 6909 6938
imp 6043 6656
all 6940
spec 6941 127 1310
spec 6939 1 6942
spec 92 352 1310
mp 6905 6943 6944
mp 6554 6945 1310
mp 6789 6901 6946
mp 6534 6773 6947
intro 6948
mp 6537 6578 6949
intro 6950
mp 6577 1310 6951
intro 6952
gen 6953
mp 6556 6570 6954
intro 6955
dne 6956
intro 6957
mp 1081 1310 1310
intro 6959
intro 6960
mp 1083 1310 6961
intro 6962
dne 6963
mp 1081 6958 6964
intro 6965
mp 1004 1310 1310
intro 6967
intro 6968
mp 1083 1310 6969
intro 6970
dne 6971
mp 1004 6966 6972
intro 6973
mp 1084 1310 1310
intro 6975
intro 6976
mp 1086 1310 6977
intro 6978
dne 6979
mp 1084 6974 6980
intro 6981
mp 269 1310 1310
intro 6983
intro 6984
mp 1086 1310 6985
intro 6986
dne 6987
mp 269 6982 6988
intro 6989
mp 1087 6990 1310
mp 6540 1310 6991
intro 6992
gen 6993
mp 1089 1310 6994
intro 6995
dne 6996
mp 6533 1310 6997
intro 6998
gen 6999
mp 1092 1310 7000
intro 7001
dne 7002
intro 7003
gen 7004
gen 7005
mp 1138 6532 7006
intro 7007
= 5 51
= 17 51
= 353 6627
imp 7011 89
all 7012
imp 7013 89
+ 6632 127
= 112 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7014 7020
imp 7021 89
= 7 6627
imp 7023 89
all 7024
imp 7025 89
+ 6632 5
= 112 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
= 112 1
imp 7034 7035
imp 7022 7036
* 51 112
s 7038
= 169 7039
imp 7040 89
all 7041
imp 7042 89
* 1 7039
+ 7044 17
= 127 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7043 7050
imp 7051 89
= 7 7039
imp 7053 89
all 7054
imp 7055 89
+ 7044 5
= 127 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7056 7062
imp 7063 89
imp 7064 104
imp 7052 7065
all 7066
= 251 697
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 695 7072
imp 7073 89
= 251 845
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 844 7079
imp 7080 89
imp 7081 104
imp 7074 7082
all 7083
all 7084
all 7085
spec 858 5 1310
spec 7086 1 7087
spec 856 0 7088
spec 7067 17 7089
spec 7037 51 7090
mp 1054 7091 1310
mp 269 7092 1310
intro 7093
mp 1054 1310 1310
intro 7095
intro 7096
mp 1056 1310 7097
intro 7098
dne 7099
mp 1054 7094 7100
intro 7101
mp 463 1310 1310
intro 7103
intro 7104
mp 1056 1310 7105
intro 7106
dne 7107
mp 463 7102 7108
intro 7109
mp 1057 1310 1310
intro 7111
intro 7112
mp 1059 1310 7113
intro 7114
dne 7115
mp 1057 7110 7116
intro 7117
mp 1059 1310 6985
intro 7119
dne 7120
mp 269 7118 7121
intro 7122
mp 1060 7123 1310
mp 7010 1310 7124
intro 7125
gen 7126
mp 1062 1310 7127
intro 7128
dne 7129
mp 7009 1310 7130
intro 7131
gen 7132
mp 1065 1310 7133
intro 7134
dne 7135
intro 7136
gen 7137
mp 1069 7008 7138
intro 7139
imp 1093 89
all 7141
imp 7142 89
imp 1041 7143
all 7144
imp 1066 89
all 7146
imp 7147 89
ind 1041
spec 7146 51 1310
mp 475 7150 1310
intro 7151
mp 7148 7149 7152
imp 6098 89
all 7154
imp 7155 89
spec 7154 58 1310
* 313 112
s 7158
+ 7159 1
= 7160 6049
imp 7161 89
all 7162
imp 7163 89
+ 6054 7158
= 17 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7164 7170
imp 7171 89
imp 7172 89
imp 6046 7173
imp 7174 89
imp 7175 89
imp 269 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 1127 7184
spec 1037 5 1310
spec 7185 1 7186
mp 997 7187 1310
mp 1035 7157 7188
intro 7189
mp 7156 1310 7190
intro 7191
gen 7192
mp 1040 1310 7193
intro 7194
dne 7195
intro 7196
gen 7197
mp 7145 7153 7198
mp 1042 7140 7199
intro 7200
* 313 127
s 7202
+ 7203 1
= 7204 6049
imp 7205 89
all 7206
imp 7207 89
+ 6054 7202
= 17 7209
imp 7210 89
all 7211
imp 7212 89
imp 7213 89
imp 7208 7214
imp 7215 89
imp 7216 89
imp 6046 7217
imp 7218 89
imp 7219 89
imp 269 7220
imp 7221 89
imp 7222 89
all 7223
imp 7224 89
imp 7225 89
all 7226
imp 7227 89
* 390 249
s 7229
+ 7230 1
= 7231 6161
imp 7232 89
all 7233
imp 7234 89
+ 6166 7229
= 17 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7235 7241
imp 7242 89
imp 7243 89
imp 6158 7244
imp 7245 89
imp 7246 89
imp 269 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
= 7 616
imp 7256 89
all 7257
imp 7258 89
* 1 616
+ 7260 5
= 251 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
imp 7268 289
imp 6155 7269
all 7270
all 7271
imp 7272 89
imp 7243 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 762 289
imp 6265 7281
all 7282
all 7283
imp 7284 89
imp 6284 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
* 238 17
= 315 918
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 916 7299
imp 7300 89
imp 7301 289
imp 910 7302
all 7303
all 7304
imp 7305 89
imp 906 7306
imp 7307 89
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
all 7314
all 7315
spec 941 5 1310
spec 7316 1 7317
spec 939 238 7318
spec 7293 7294 7319
* 1171 251
s 7321
+ 7322 1
= 7323 6271
imp 7324 89
all 7325
imp 7326 89
+ 6276 7321
= 17 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 7335 89
imp 6268 7336
imp 7337 89
imp 7338 89
imp 269 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
= 169 1431
imp 7348 89
all 7349
imp 7350 89
imp 7351 309
all 7352
all 7353
* 355 753
s 7355
+ 7356 1
s 355
* 7358 5
s 7359
= 7357 7360
imp 7361 89
all 7362
imp 7363 89
* 1 7360
+ 7365 7355
= 17 7366
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
imp 7364 7371
imp 7372 89
imp 7373 89
imp 7354 7374
imp 7375 89
imp 7376 89
imp 269 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
= 112 262
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 260 7390
imp 7391 89
= 249 301
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 299 7397
imp 7398 89
imp 6563 7399
imp 6265 7400
all 7401
all 7402
= 112 7328
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 7327 7408
imp 7409 89
imp 7410 89
imp 7403 7411
imp 7412 89
imp 7413 89
imp 7392 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
spec 7383 5 1310
spec 7417 1 1310
= 254 7039
imp 7422 89
all 7423
imp 7424 89
+ 7044 51
= 127 7426
imp 7427 89
all 7428
imp 7429 89
imp 7430 89
imp 7425 7431
imp 7432 89
= 476 390
imp 7434 89
all 7435
imp 7436 89
= 476 1171
imp 7438 89
all 7439
imp 7440 89
* 51 127
s 7442
= 7 7443
imp 7444 89
all 7445
imp 7446 89
* 1 7443
+ 7448 5
= 249 7449
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
imp 7447 7454
imp 7455 89
imp 7456 7034
imp 7441 7457
spec 7271 0 1310
spec 7458 51 7459
spec 480 249 1310
mp 7437 7460 7461
mp 7433 7462 1310
mp 269 1310 7463
= 5 753
imp 7465 89
* 293 249
s 7467
= 292 7468
imp 7469 89
all 7470
imp 7471 89
* 1 7468
+ 7473 290
= 251 7474
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
imp 7472 7479
imp 7480 89
+ 293 1
= 7482 355
imp 7483 89
all 7484
imp 7485 89
+ 6685 1
= 7487 316
imp 7488 89
all 7489
imp 7490 89
* 6685 251
s 7492
= 7 7493
imp 7494 89
all 7495
imp 7496 89
* 1 7493
+ 7498 5
= 753 7499
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
imp 7497 7504
imp 7505 89
* 6685 127
s 7507
= 7 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 5
= 249 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
imp 7506 7521
imp 7491 7522
imp 925 7268
imp 7351 7524
all 7525
spec 7526 6 1310
spec 7523 58 7527
= 7487 6
imp 7529 89
all 7530
imp 7531 89
imp 6738 7532
spec 175 6 1310
spec 7533 753 7534
mp 386 7535 1310
mp 7486 7528 7536
= 239 315
imp 7538 89
all 7539
imp 7540 89
* 238 251
s 7542
= 7 7543
imp 7544 89
all 7545
imp 7546 89
* 1 7543
+ 7548 5
= 753 7549
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 7547 7554
imp 7555 89
= 6684 7493
imp 7557 89
all 7558
imp 7559 89
+ 7498 5880
= 753 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7560 7566
imp 7567 89
imp 7556 7568
imp 7541 7569
* 293 753
s 7571
= 292 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 290
= 354 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
imp 925 7585
imp 348 7586
all 7587
spec 7588 5 1310
spec 7570 1 7589
mp 386 7590 1310
all 7526
= 169 1531
imp 7593 89
all 7594
imp 7595 89
imp 7596 958
all 7597
all 7598
= 239 316
imp 7600 89
all 7601
imp 7602 89
imp 852 7556
imp 7603 7604
imp 7599 7605
= 169 1232
imp 7607 89
all 7608
imp 7609 89
* 168 315
s 7611
= 7 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 5
= 344 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 925
imp 7610 7626
all 7627
all 7628
imp 7268 925
imp 7351 7630
imp 7629 7631
all 7632
* 168 344
s 7634
= 7 7635
imp 7636 89
all 7637
imp 7638 89
* 1 7635
+ 7640 5
= 270 7641
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 7639 7646
imp 7647 89
imp 7648 957
imp 746 7649
all 7650
all 7651
imp 762 957
imp 965 7653
imp 7652 7654
all 7655
all 7656
* 168 270
s 7658
= 7 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 5
= 1231 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
= 344 755
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 752 7677
imp 7678 89
imp 7672 7679
imp 746 7680
all 7681
all 7682
= 354 871
imp 7684 89
all 7685
imp 7686 89
imp 7687 89
imp 869 7688
imp 7689 89
imp 7690 7625
imp 965 7691
imp 7683 7692
all 7693
all 7694
all 7695
* 168 1231
s 7697
= 7 7698
imp 7699 89
all 7700
imp 7701 89
* 1 7698
+ 7703 5
= 1194 7704
imp 7705 89
all 7706
imp 7707 89
imp 7708 89
imp 7702 7709
imp 7710 89
imp 7711 762
imp 746 7712
all 7713
all 7714
imp 972 7648
imp 965 7716
imp 7715 7717
all 7718
all 7719
all 7720
all 7721
= 1223 950
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 948 7727
imp 7728 89
imp 7729 762
imp 746 7730
all 7731
all 7732
= 1231 755
imp 7734 89
all 7735
imp 7736 89
imp 7737 89
imp 752 7738
imp 7739 89
imp 972 7740
imp 965 7741
imp 7733 7742
all 7743
all 7744
all 7745
all 7746
all 7747
spec 981 249 1310
spec 7748 127 7749
spec 7722 112 7750
spec 7696 17 7751
spec 7657 1171 7752
spec 7633 5 7753
spec 7606 1 7754
mp 7592 7755 1310
mp 6155 7756 1310
mp 289 7757 1310
mp 7268 7591 7758
mp 7481 7537 7759
intro 7760
= 25 354
imp 7762 89
all 7763
imp 7764 89
imp 6134 89
imp 7766 6738
imp 121 7767
spec 210 5 1310
spec 7768 753 7769
= 239 6
imp 7771 89
all 7772
imp 7773 89
imp 7774 121
spec 512 5 1310
spec 7775 753 7776
mp 6155 7777 1310
mp 7765 7770 7778
mp 7466 7779 1310
mp 386 7761 7780
mp 308 1310 7781
intro 7782
* 6 17
s 7784
+ 7785 1
s 6
* 7787 127
s 7788
= 7786 7789
imp 7790 89
all 7791
imp 7792 89
* 1 7789
+ 7794 7784
= 249 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 89
imp 7793 7800
imp 7801 89
subst 6475 5 753 1310 6477
+ 318 1
s 316
* 7805 127
s 7806
= 7804 7807
imp 7808 89
all 7809
imp 7810 89
* 1 7807
+ 7812 317
= 249 7813
imp 7814 89
all 7815
imp 7816 89
imp 7817 89
imp 7811 7818
imp 7819 89
* 355 112
s 7821
= 7 7822
imp 7823 89
all 7824
imp 7825 89
* 1 7822
+ 7827 5
= 127 7828
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 7826 7833
imp 7834 89
= 1172 7822
imp 7836 89
all 7837
imp 7838 89
+ 7827 753
= 127 7840
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
imp 7839 7845
imp 7846 89
* 316 127
s 7848
= 2840 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 354
= 249 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
= 7 7849
imp 7863 89
all 7864
imp 7865 89
+ 7854 5
= 249 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7866 7872
imp 7873 89
imp 7874 5764
imp 7862 7875
* 1431 249
s 7877
= 169 7878
imp 7879 89
all 7880
imp 7881 89
* 1 7878
+ 7883 17
= 251 7884
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 7882 7889
imp 7890 89
= 7 7878
imp 7892 89
all 7893
imp 7894 89
+ 7883 5
= 251 7896
imp 7897 89
all 7898
imp 7899 89
imp 7900 89
imp 7895 7901
imp 7902 89
imp 7903 104
imp 7891 7904
all 7905
= 169 7543
imp 7907 89
all 7908
imp 7909 89
+ 7548 17
= 753 7911
imp 7912 89
all 7913
imp 7914 89
imp 7915 89
imp 7910 7916
imp 7917 89
imp 7556 104
imp 7918 7919
all 7920
all 7921
= 354 697
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
imp 695 7927
imp 7928 89
= 354 845
imp 7930 89
all 7931
imp 7932 89
imp 7933 89
imp 844 7934
imp 7935 89
imp 7936 104
imp 7929 7937
all 7938
all 7939
all 7940
spec 858 112 1310
spec 7941 17 7942
spec 7922 753 7943
spec 7906 251 7944
spec 7876 1 7945
* 355 249
s 7947
= 1172 7948
imp 7949 89
all 7950
imp 7951 89
* 1 7948
+ 7953 753
= 251 7954
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
imp 7952 7959
imp 7960 89
= 2840 355
imp 7962 89
all 7963
imp 7964 89
= 1311 316
imp 7966 89
all 7967
imp 7968 89
* 316 251
s 7970
= 7 7971
imp 7972 89
all 7973
imp 7974 89
* 1 7971
+ 7976 5
= 753 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 7874
imp 7969 7985
spec 7526 753 1310
spec 7986 251 7987
spec 92 1171 1310
mp 7965 7988 7989
mp 7961 7990 1310
mp 7847 7946 7991
= 169 660
imp 7993 89
all 7994
imp 7995 89
* 1 660
+ 7997 17
= 249 7998
imp 7999 89
all 8000
imp 8001 89
imp 8002 89
imp 7996 8003
imp 8004 89
subst 8005 5 753 1310 1310
mp 7835 7992 8006
subst 7820 251 1 8007 1310
subst 7802 753 5 7803 8008
mp 308 1310 8009
intro 8010
mp 7466 7783 8011
intro 8012
dne 8013
intro 8014
intro 8015
gen 8016
gen 8017
mp 6158 1310 8018
mp 7243 8019 1310
intro 8020
mp 7246 7464 8021
intro 8022
mp 7249 7421 8023
intro 8024
mp 7419 7420 8025
intro 8026
intro 8027
mp 7272 1310 1310
intro 8029
intro 8030
mp 7274 1310 8031
intro 8032
dne 8033
mp 7272 8028 8034
intro 8035
mp 7243 1310 1310
intro 8037
intro 8038
mp 7274 1310 8039
intro 8040
dne 8041
mp 7243 8036 8042
intro 8043
mp 7275 8044 1310
mp 7385 1310 8045
intro 8046
gen 8047
mp 7277 1310 8048
intro 8049
dne 8050
mp 7347 1310 8051
intro 8052
gen 8053
mp 7280 7320 8054
intro 8055
dne 8056
intro 8057
mp 906 1310 1310
intro 8059
intro 8060
mp 987 1310 8061
intro 8062
dne 8063
mp 906 8058 8064
intro 8065
mp 985 1310 1310
intro 8067
intro 8068
mp 987 1310 8069
intro 8070
dne 8071
mp 985 8066 8072
intro 8073
mp 988 1310 1310
intro 8075
intro 8076
mp 990 1310 8077
intro 8078
dne 8079
mp 988 8074 8080
intro 8081
mp 990 1310 6985
intro 8083
dne 8084
mp 269 8082 8085
intro 8086
mp 991 8087 1310
mp 7255 1310 8088
intro 8089
gen 8090
mp 993 1310 8091
intro 8092
dne 8093
mp 7228 1310 8094
intro 8095
gen 8096
mp 996 1310 8097
intro 8098
dne 8099
intro 8100
gen 8101
gen 8102
mp 1038 7201 8103
intro 8104
* 238 753
s 8106
= 7 8107
imp 8108 89
all 8109
imp 8110 89
* 1 8107
+ 8112 5
= 354 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8111 8118
imp 8119 89
imp 8120 89
all 8121
imp 957 89
all 8123
imp 8124 89
= 344 282
imp 8126 89
all 8127
imp 8128 89
imp 8129 89
imp 280 8130
imp 8131 89
imp 8132 89
all 8133
imp 8134 89
all 8135
spec 579 251 1310
spec 8136 249 8137
spec 8125 5 8138
= 169 8107
imp 8140 89
all 8141
imp 8142 89
+ 8112 17
= 354 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
* 352 354
s 8152
= 7 8153
imp 8154 89
all 8155
imp 8156 89
* 1 8153
+ 8158 5
= 315 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8157 8164
imp 8165 89
* 352 251
s 8167
= 169 8168
imp 8169 89
all 8170
imp 8171 89
* 1 8168
+ 8173 17
= 753 8174
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
imp 8172 8179
imp 8180 89
= 7 8168
imp 8182 89
all 8183
imp 8184 89
+ 8173 5
= 753 8186
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
imp 8185 8191
imp 8192 89
imp 8193 104
imp 8181 8194
* 313 753
s 8196
= 169 8197
imp 8198 89
all 8199
imp 8200 89
* 1 8197
+ 8202 17
= 354 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8201 8208
imp 8209 89
= 7 8197
imp 8211 89
all 8212
imp 8213 89
+ 8202 5
= 354 8215
imp 8216 89
all 8217
imp 8218 89
imp 8219 89
imp 8214 8220
imp 8221 89
imp 8222 104
imp 8210 8223
all 8224
* 238 354
s 8226
= 169 8227
imp 8228 89
all 8229
imp 8230 89
* 1 8227
+ 8232 17
= 315 8233
imp 8234 89
all 8235
imp 8236 89
imp 8237 89
imp 8231 8238
imp 8239 89
= 7 8227
imp 8241 89
all 8242
imp 8243 89
+ 8232 5
= 315 8245
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
imp 8244 8250
imp 8251 89
imp 8252 104
imp 8240 8253
all 8254
all 8255
= 344 697
imp 8257 89
all 8258
imp 8259 89
imp 8260 89
imp 695 8261
imp 8262 89
= 344 845
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 844 8268
imp 8269 89
imp 8270 104
imp 8263 8271
all 8272
all 8273
all 8274
spec 858 249 1310
spec 8275 127 8276
spec 8256 17 8277
spec 8225 1 8278
spec 8195 5 8279
= 239 127
imp 8281 89
all 8282
imp 8283 89
= 353 249
imp 8285 89
all 8286
imp 8287 89
imp 8166 8193
imp 8288 8289
imp 910 7626
all 8291
spec 8292 17 1310
spec 8290 1 8293
mp 8284 8294 1310
mp 8120 8295 1310
mp 6683 8280 8296
mp 6872 8297 1310
subst 8166 1 5 8298 1310
mp 8151 1310 8299
intro 8300
gen 8301
mp 8122 8139 8302
intro 8303
dne 8304
intro 8305
intro 8306
intro 8307
gen 8308
gen 8309
gen 8310
gen 8311
gen 8312
gen 8313
gen 8314
mp 982 8105 8315
intro 8316
imp 607 528
imp 489 8318
all 8319
+ 249 17
+ 8321 1
= 8322 5
imp 8323 89
all 8324
imp 8325 89
imp 8326 89
imp 8320 8327
imp 8328 89
imp 8329 89
imp 489 8330
imp 8331 89
imp 8332 89
all 8333
+ 1637 1
= 8335 5
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 531 8340
imp 8341 89
imp 8342 89
imp 489 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
spec 541 113 1310
spec 8348 5 8349
imp 957 289
imp 1097 8351
all 8352
all 8353
imp 8354 89
imp 1153 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 925 878
imp 910 8364
all 8365
all 8366
imp 8367 89
all 8368
+ 249 1
= 8370 5
imp 8371 89
all 8372
imp 8373 89
= 8 249
imp 8375 89
all 8376
imp 8377 89
imp 8378 528
imp 489 8379
all 8380
= 1179 5
imp 8382 89
all 8383
imp 8384 89
imp 957 878
imp 1097 8386
all 8387
all 8388
imp 8389 89
all 8390
imp 8391 89
imp 8385 8392
imp 8381 8393
imp 489 8394
= 1864 5
imp 8396 89
all 8397
imp 8398 89
imp 7625 878
imp 746 8400
all 8401
all 8402
imp 8403 89
all 8404
imp 8405 89
imp 8399 8406
imp 531 8407
imp 489 8408
all 8409
= 270 755
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 752 8415
imp 8416 89
imp 8417 878
imp 746 8418
all 8419
all 8420
imp 8421 89
all 8422
imp 8423 89
imp 6734 8424
imp 531 8425
imp 489 8426
all 8427
all 8428
spec 891 127 1310
spec 8429 112 8430
spec 8410 17 8431
spec 8395 1 8432
mp 489 8433 1310
mp 8320 8434 1310
= 8370 8321
imp 8436 89
all 8437
imp 8438 89
= 1179 1637
imp 8440 89
all 8441
imp 8442 89
imp 8339 8385
imp 8443 8444
= 1864 17
imp 8446 89
all 8447
imp 8448 89
imp 108 8399
imp 8449 8450
all 8451
+ 127 5
spec 125 127 1310
spec 8452 8453 8454
spec 8445 1 8455
= 8453 8453
spec 8437 5 1310
refl 8453
law 8459
mp 8457 8458 8460
intro 8461
mp 8439 8456 8462
mp 8326 8463 1310
mp 8374 8435 8464
= 314 392
imp 8466 89
all 8467
imp 8468 89
+ 397 249
= 17 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8469 8475
imp 8476 89
imp 7625 289
imp 386 8478
all 8479
all 8480
imp 8481 89
imp 8477 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
all 8488
imp 8489 89
= 353 7159
imp 8491 89
all 8492
imp 8493 89
* 1 7159
+ 8495 127
= 5 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 127 7261
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
imp 7259 8508
imp 8509 89
= 112 7261
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
imp 7259 8515
imp 8516 89
imp 8510 8517
imp 1097 8518
all 8519
all 8520
imp 8521 89
imp 8503 8522
imp 8523 89
imp 8524 89
all 8525
imp 8378 651
imp 489 8527
all 8528
= 8 251
imp 8530 89
all 8531
imp 8532 89
imp 8533 732
imp 489 8534
all 8535
* 390 127
s 8537
= 169 8538
imp 8539 89
all 8540
imp 8541 89
* 1 8538
+ 8543 17
= 5 8544
imp 8545 89
all 8546
imp 8547 89
imp 8548 89
imp 8542 8549
imp 8550 89
= 249 755
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 752 8556
imp 8557 89
imp 8558 769
imp 386 8559
all 8560
all 8561
imp 8562 89
imp 8551 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 524 8568
imp 8536 8569
imp 728 8570
imp 524 611
imp 489 8572
all 8573
= 5 6865
imp 8575 89
all 8576
imp 8577 89
imp 8578 89
imp 6864 8579
imp 8580 89
= 251 918
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 916 8586
imp 8587 89
= 112 918
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 916 8593
imp 8594 89
imp 8588 8595
imp 746 8596
all 8597
all 8598
imp 8599 89
imp 8581 8600
imp 8601 89
imp 8602 89
all 8603
imp 8604 89
imp 607 8605
imp 8574 8606
imp 603 8607
all 8608
spec 785 1 1310
spec 784 5 8610
spec 8609 112 8611
spec 8571 17 8612
mp 485 8613 1310
mp 8529 8614 1310
= 8335 17
imp 8616 89
all 8617
imp 8618 89
= 113 1637
imp 8620 89
all 8621
imp 8622 89
+ 753 127
= 128 8624
imp 8625 89
all 8626
imp 8627 89
+ 8624 1
= 8629 5
imp 8630 89
all 8631
imp 8632 89
imp 8633 863
imp 8628 8634
= 8370 17
imp 8636 89
all 8637
imp 8638 89
imp 108 8374
imp 8639 8640
all 8641
spec 125 17 1310
spec 8642 8321 8643
spec 8635 5 8644
+ 17 249
= 8646 8321
spec 8621 249 1310
+ 1 112
= 113 8649
spec 15 17 1310
spec 8650 249 8651
mp 8647 8648 8652
intro 8653
mp 8623 8645 8654
mp 8619 8655 1310
mp 117 8615 8656
= 2313 6195
imp 8658 89
all 8659
imp 8660 89
+ 6200 251
= 17 8662
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8661 8667
imp 8668 89
imp 7648 289
imp 6190 8670
all 8671
all 8672
imp 8673 89
imp 8669 8674
imp 8675 89
imp 8676 89
all 8677
imp 8678 89
imp 8679 89
all 8680
imp 8681 89
spec 8680 1 1310
imp 957 8517
imp 1097 8684
all 8685
all 8686
imp 8687 89
imp 8503 8688
imp 8689 89
spec 8485 17 1310
mp 8503 1310 1310
= 249 7549
imp 8693 89
all 8694
imp 8695 89
imp 8696 89
imp 7547 8697
imp 8698 89
= 127 7549
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 7547 8704
imp 8705 89
imp 8699 8706
imp 6730 8707
= 249 918
imp 8709 89
all 8710
imp 8711 89
imp 8712 89
imp 916 8713
imp 8714 89
imp 8588 8715
imp 6190 8716
all 8717
spec 8718 5 1310
spec 8708 1 8719
mp 1097 8720 1310
* 238 315
s 8722
= 7 8723
imp 8724 89
all 8725
imp 8726 89
* 1 8723
+ 8728 5
= 344 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8727 8734
imp 8735 89
imp 8736 8699
imp 6730 8737
imp 7648 8588
imp 6190 8739
all 8740
spec 8741 5 1310
spec 8738 1 8742
mp 1097 8743 1310
mp 957 8744 1310
mp 8510 8721 8745
intro 8746
intro 8747
gen 8748
gen 8749
mp 8687 8692 8750
intro 8751
mp 8690 8691 8752
intro 8753
mp 8487 8683 8754
intro 8755
intro 8756
mp 8521 1310 1310
intro 8758
intro 8759
mp 8523 1310 8760
intro 8761
dne 8762
mp 8521 8757 8763
intro 8764
intro 8692
intro 8766
mp 8523 1310 8767
intro 8768
dne 8769
mp 8503 8765 8770
intro 8771
mp 8524 8772 1310
mp 8682 1310 8773
intro 8774
gen 8775
mp 8526 8657 8776
intro 8777
dne 8778
mp 8490 1310 8779
intro 8780
gen 8781
mp 8369 8465 8782
intro 8783
dne 8784
intro 8785
mp 8326 1310 1310
intro 8787
intro 8788
mp 8328 1310 8789
intro 8790
dne 8791
mp 8326 8786 8792
intro 8793
mp 8320 1310 1310
intro 8795
intro 8796
mp 8328 1310 8797
intro 8798
dne 8799
mp 8320 8794 8800
intro 8801
mp 8329 1310 1310
intro 8803
intro 8804
mp 8331 1310 8805
intro 8806
dne 8807
mp 8329 8802 8808
intro 8809
mp 489 1310 1310
intro 8811
intro 8812
mp 8331 1310 8813
intro 8814
dne 8815
mp 489 8810 8816
intro 8817
mp 8332 8818 1310
mp 8363 1310 8819
intro 8820
gen 8821
mp 8334 8350 8822
intro 8823
dne 8824
gen 8825
gen 8826
gen 8827
gen 8828
mp 942 8317 8829
intro 8830
= 169 127
imp 8832 89
all 8833
imp 8834 89
imp 925 8517
imp 8835 8836
all 8837
all 8838
imp 8839 89
all 8840
imp 8841 89
imp 524 8842
all 8843
= 25 17
imp 8845 89
all 8846
imp 8847 89
spec 8843 5 1310
spec 92 5 1310
mp 8848 8849 8850
intro 8851
= 169 352
imp 8853 89
all 8854
imp 8855 89
imp 8856 8836
all 8857
all 8858
imp 8859 89
all 8860
imp 8861 89
imp 658 8862
imp 8843 8863
all 8864
= 2 17
imp 8866 89
all 8867
imp 8868 89
imp 460 879
all 8870
all 8871
imp 8872 89
all 8873
imp 8874 89
imp 8869 8875
ind 8843
= 0 282
imp 8878 89
all 8879
imp 8880 89
imp 8881 89
imp 280 8882
imp 8883 89
imp 7268 8884
imp 460 8885
all 8886
all 8887
spec 8873 0 1310
= 169 17
imp 8890 89
all 8891
imp 8892 89
spec 181 5 1310
= 239 0
imp 8895 89
all 8896
imp 8897 89
imp 97 6738
imp 8898 8899
spec 6751 0 6752
spec 8900 5 8901
mp 460 8902 1310
spec 97 5 1310
mp 8869 8903 8904
mp 8893 8894 8905
intro 8906
dne 8907
intro 8908
intro 8909
gen 8910
gen 8911
mp 8888 8889 8912
intro 8913
intro 8914
mp 8876 8877 8915
mp 524 1310 1310
= 169 313
imp 8918 89
all 8919
imp 8920 89
imp 957 769
imp 8921 8922
all 8923
all 8924
imp 8925 89
all 8926
imp 8927 89
imp 7556 89
all 8929
imp 925 89
all 8931
imp 8932 89
= 315 282
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
imp 280 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
all 8943
spec 579 249 1310
spec 8944 127 8945
spec 8933 5 8946
imp 7625 8595
imp 1001 8948
all 8949
all 8950
imp 8951 89
all 8952
imp 8953 89
* 352 249
s 8955
= 169 8956
imp 8957 89
all 8958
imp 8959 89
* 1 8956
+ 8961 17
= 5 8962
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
imp 8960 8967
imp 8968 89
imp 8715 8595
imp 910 8970
all 8971
all 8972
imp 8973 89
imp 8969 8974
imp 8975 89
imp 8976 89
all 8977
= 59 251
imp 8979 89
all 8980
imp 8981 89
imp 8378 8982
imp 489 8983
all 8984
* 313 251
s 8986
= 169 8987
imp 8988 89
all 8989
imp 8990 89
* 1 8987
+ 8992 17
= 5 8993
imp 8994 89
all 8995
imp 8996 89
imp 8997 89
imp 8991 8998
imp 8999 89
= 251 950
imp 9001 89
all 9002
imp 9003 89
imp 9004 89
imp 948 9005
imp 9006 89
= 112 950
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 948 9012
imp 9013 89
imp 9007 9014
imp 1097 9015
all 9016
all 9017
imp 9018 89
imp 9000 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 8378 9024
imp 8985 9025
imp 2303 9026
= 476 251
imp 9028 89
all 9029
imp 9030 89
= 59 753
imp 9032 89
all 9033
imp 9034 89
imp 524 9035
imp 489 9036
all 9037
= 5 8144
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
imp 8143 9043
imp 9044 89
= 753 7618
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
imp 7616 9050
imp 9051 89
= 112 7618
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
imp 7616 9057
imp 9058 89
imp 9052 9059
imp 746 9060
all 9061
all 9062
imp 9063 89
imp 9045 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 8533 9069
imp 9038 9070
imp 9031 9071
all 9072
= 354 755
imp 9074 89
all 9075
imp 9076 89
imp 9077 89
imp 752 9078
imp 9079 89
imp 9080 769
imp 746 9081
all 9082
all 9083
imp 9084 89
imp 742 9085
imp 9086 89
imp 9087 89
all 9088
imp 9089 89
imp 524 9090
imp 735 9091
imp 728 9092
all 9093
all 9094
spec 785 5 1310
spec 9095 112 9096
spec 9073 17 9097
spec 9027 1 9098
mp 603 9099 1310
= 8 753
imp 9101 89
all 9102
imp 9103 89
imp 9104 8982
imp 489 9105
spec 9106 1 1310
mp 489 9107 1310
= 128 251
imp 9109 89
all 9110
imp 9111 89
imp 8374 108
imp 1731 9113
spec 125 1 1310
spec 124 112 9115
spec 9114 249 9116
mp 607 9117 1310
mp 9112 9118 1310
mp 8533 9108 9119
intro 9120
intro 9121
gen 9122
mp 614 9100 9123
= 1864 127
imp 9125 89
all 9126
imp 9127 89
imp 6734 108
imp 7765 9129
spec 124 251 9115
spec 9130 112 9131
* 352 753
s 9133
= 7 9134
imp 9135 89
all 9136
imp 9137 89
* 1 9134
+ 9139 5
= 354 9140
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
imp 9138 9145
imp 9146 89
= 8 354
imp 9148 89
all 9149
imp 9150 89
imp 9147 9151
= 8 315
imp 9153 89
all 9154
imp 9155 89
imp 957 9156
all 9157
imp 8132 2009
all 9159
all 9160
spec 790 251 1310
spec 9161 249 9162
spec 9158 17 9163
spec 9152 1 9164
mp 7556 9165 1310
mp 9104 9132 9166
mp 9128 9167 1310
mp 607 9124 9168
imp 7648 9014
imp 6043 9170
all 9171
all 9172
imp 9173 89
all 9174
imp 9175 89
spec 9174 1 1310
= 5 249
imp 9178 89
= 239 753
imp 9180 89
all 9181
imp 9182 89
= 251 8245
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 8244 9188
imp 9189 89
= 127 8245
imp 9191 89
all 9192
imp 9193 89
imp 9194 89
imp 8244 9195
imp 9196 89
imp 9190 9197
imp 9183 9198
= 249 7618
imp 9200 89
all 9201
imp 9202 89
imp 9203 89
imp 7616 9204
imp 9205 89
imp 9052 9206
imp 386 9207
all 9208
spec 9209 5 1310
spec 9199 1 9210
mp 910 9211 1310
* 238 344
s 9213
= 7 9214
imp 9215 89
all 9216
imp 9217 89
* 1 9214
+ 9219 5
= 270 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9218 9225
imp 9226 89
imp 9227 9190
imp 9183 9228
imp 7672 9052
imp 386 9230
all 9231
spec 9232 5 1310
spec 9229 1 9233
mp 910 9234 1310
mp 7625 9235 1310
mp 8715 9212 9236
intro 9237
= 25 251
imp 9239 89
all 9240
imp 9241 89
spec 7768 249 7769
spec 7775 249 7776
mp 1001 9244 1310
mp 9242 9243 9245
mp 9179 9246 1310
mp 910 9238 9247
mp 8595 1310 9248
intro 9249
* 6 354
s 9251
= 169 9252
imp 9253 89
all 9254
imp 9255 89
* 1 9252
+ 9257 17
= 127 9258
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 9256 9263
imp 9264 89
subst 6475 5 249 1310 6477
* 390 315
s 9267
= 7 9268
imp 9269 89
all 9270
imp 9271 89
* 1 9268
+ 9273 5
= 344 9274
imp 9275 89
all 9276
imp 9277 89
imp 9278 89
imp 9272 9279
imp 9280 89
* 1171 354
s 9282
= 7 9283
imp 9284 89
all 9285
imp 9286 89
* 1 9283
+ 9288 5
= 127 9289
imp 9290 89
all 9291
imp 9292 89
imp 9293 89
imp 9287 9294
imp 9295 89
= 353 9268
imp 9297 89
all 9298
imp 9299 89
+ 9273 127
= 344 9301
imp 9302 89
all 9303
imp 9304 89
imp 9305 89
imp 9300 9306
imp 9307 89
* 1171 344
s 9309
= 314 9310
imp 9311 89
all 9312
imp 9313 89
* 1 9310
+ 9315 249
= 270 9316
imp 9317 89
all 9318
imp 9319 89
imp 9320 89
imp 9314 9321
imp 9322 89
= 7 9310
imp 9324 89
all 9325
imp 9326 89
+ 9315 5
= 270 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9327 9333
imp 9334 89
imp 9335 6334
imp 9323 9336
* 355 270
s 9338
= 169 9339
imp 9340 89
all 9341
imp 9342 89
* 1 9339
+ 9344 17
= 1231 9345
imp 9346 89
all 9347
imp 9348 89
imp 9349 89
imp 9343 9350
imp 9351 89
= 7 9339
imp 9353 89
all 9354
imp 9355 89
+ 9344 5
= 1231 9357
imp 9358 89
all 9359
imp 9360 89
imp 9361 89
imp 9356 9362
imp 9363 89
imp 9364 104
imp 9352 9365
all 9366
* 238 1231
s 9368
= 169 9369
imp 9370 89
all 9371
imp 9372 89
* 1 9369
+ 9374 17
= 1194 9375
imp 9376 89
all 9377
imp 9378 89
imp 9379 89
imp 9373 9380
imp 9381 89
= 7 9369
imp 9383 89
all 9384
imp 9385 89
+ 9374 5
= 1194 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 104
imp 9382 9395
all 9396
all 9397
= 1223 697
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 695 9403
imp 9404 89
= 1223 845
imp 9406 89
all 9407
imp 9408 89
imp 9409 89
imp 844 9410
imp 9411 89
imp 9412 104
imp 9405 9413
all 9414
all 9415
all 9416
spec 858 315 1310
spec 9417 354 9418
spec 9398 249 9419
spec 9367 112 9420
spec 9337 1 9421
mp 9308 9422 1310
mp 9281 9423 1310
subst 9296 112 1 9424 1310
intro 9425
* 6 344
s 9427
= 169 9428
imp 9429 89
all 9430
imp 9431 89
* 1 9428
+ 9433 17
= 270 9434
imp 9435 89
all 9436
imp 9437 89
imp 9438 89
imp 9432 9439
imp 9440 89
subst 1324 249 5 9266 1622
subst 9441 5 249 9442 1310
mp 9281 9426 9443
subst 9265 249 5 9266 9444
mp 8595 1310 9445
intro 9446
mp 9179 9250 9447
intro 9448
dne 9449
intro 9450
intro 9451
gen 9452
gen 9453
mp 8951 9177 9454
intro 9455
intro 9456
mp 8973 1310 1310
intro 9458
intro 9459
mp 8975 1310 9460
intro 9461
dne 9462
mp 8973 9457 9463
intro 9464
mp 8969 1310 1310
intro 9466
intro 9467
mp 8975 1310 9468
intro 9469
dne 9470
mp 8969 9465 9471
intro 9472
mp 8976 9473 1310
mp 9176 1310 9474
intro 9475
gen 9476
mp 8978 9169 9477
intro 9478
dne 9479
mp 8954 1310 9480
intro 9481
gen 9482
mp 8930 8947 9483
intro 9484
dne 9485
mp 8928 1310 9486
intro 9487
gen 9488
mp 8841 8917 9489
intro 9490
dne 9491
intro 9492
= 25 168
imp 9494 89
all 9495
imp 9496 89
imp 186 108
imp 9497 9498
spec 124 193 9115
spec 9499 17 9500
spec 102 1 1310
mp 102 9501 9502
mp 658 9503 1310
mp 524 9493 9504
intro 9505
intro 9506
gen 9507
mp 8865 8916 9508
mp 8844 8852 9509
intro 9510
intro 9511
intro 9512
gen 9513
gen 9514
gen 9515
gen 9516
mp 892 8831 9517
intro 9518
+ 705 5
= 9520 249
imp 9521 89
all 9522
imp 9523 89
imp 9524 89
imp 844 9525
imp 9526 89
+ 705 17
= 9528 249
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 695 9533
imp 9534 89
= 239 8956
imp 9536 89
all 9537
imp 9538 89
* 8956 1
+ 9540 112
= 9541 251
imp 9542 89
all 9543
imp 9544 89
imp 9545 89
imp 9539 9546
imp 9547 89
= 7 8956
imp 9549 89
all 9550
imp 9551 89
+ 9540 5
= 9553 251
imp 9554 89
all 9555
imp 9556 89
imp 9557 89
imp 9552 9558
imp 9559 89
imp 9560 6134
imp 9548 9561
* 8987 1
+ 9563 17
= 9564 753
imp 9565 89
all 9566
imp 9567 89
imp 9568 89
imp 8991 9569
imp 9570 89
= 7 8987
imp 9572 89
all 9573
imp 9574 89
+ 9563 5
= 9576 753
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9575 9581
imp 9582 89
imp 9583 104
imp 9571 9584
all 9585
= 815 354
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 814 9591
imp 9592 89
= 548 354
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 546 9598
imp 9599 89
imp 9600 104
imp 9593 9601
all 9602
all 9603
spec 834 127 1310
spec 9604 275 9605
spec 9586 5 9606
spec 9562 1 9607
+ 8961 5
= 251 9609
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9552 9614
imp 9615 89
imp 9616 9560
* 748 1
+ 9618 5
= 9619 753
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 752 9624
imp 9625 89
imp 762 9626
all 9627
= 354 282
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 280 9633
imp 9634 89
= 562 354
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 280 9640
imp 9641 89
imp 9635 9642
all 9643
all 9644
spec 839 127 1310
spec 9645 112 9646
spec 9628 17 9647
spec 9617 5 9648
mp 704 9649 1310
mp 9535 9608 9650
spec 9617 1 9648
mp 852 9652 1310
mp 9527 9651 9653
intro 9654
intro 9655
gen 9656
gen 9657
gen 9658
gen 9659
gen 9660
mp 859 9519 9661
intro 9662
mp 280 1310 1310
intro 9664
intro 9665
mp 288 1310 9666
intro 9667
dne 9668
mp 280 1310 9669
mp 286 1310 1310
intro 9671
intro 9672
mp 288 1310 9673
intro 9674
dne 9675
spec 9530 1 1310
* 663 5
+ 9678 17
= 9679 1
subst 5818 127 282 1310 5931
= 9679 42
= 705 696
spec 66 276 1310
spec 9683 1 9684
refl 562
law 9686
subst 9682 561 281 9685 9687
subst 9680 282 127 9681 9688
mp 563 9677 9689
intro 9690
mp 9532 1310 9691
intro 9692
gen 9693
mp 285 9676 9694
intro 9695
dne 9696
mp 566 9670 9697
intro 9698
intro 9699
gen 9700
gen 9701
gen 9702
gen 9703
mp 840 9663 9704
intro 9705
imp 801 89
all 9707
+ 796 17
= 797 9709
= 5908 8649
= 127 112
imp 9711 9712
spec 5916 17 5917
spec 9713 796 9714
+ 6335 127
= 9716 1
+ 6321 112
+ 6335 112
= 9718 9719
imp 524 6134
imp 121 9721
spec 214 5 1310
spec 9722 1 9723
= 239 313
imp 9725 89
all 9726
imp 9727 89
= 353 390
imp 9729 89
all 9730
imp 9731 89
+ 1101 112
= 9733 251
+ 6321 127
= 9735 251
imp 9736 204
imp 9734 9737
imp 9732 9738
= 314 1171
imp 9740 89
all 9741
imp 9742 89
+ 391 127
= 9744 753
* 390 1
+ 9746 249
= 9747 753
imp 9748 204
imp 9745 9749
imp 9743 9750
all 9751
= 2313 355
imp 9753 89
all 9754
imp 9755 89
+ 6194 249
= 9757 354
* 1171 1
+ 9759 17
= 9760 354
imp 9761 204
imp 9758 9762
imp 9756 9763
all 9764
all 9765
= 353 316
imp 9767 89
all 9768
imp 9769 89
+ 356 112
= 9771 315
* 355 1
+ 9773 17
= 9774 315
imp 9775 204
imp 9772 9776
imp 9770 9777
all 9778
all 9779
all 9780
= 797 344
= 800 344
imp 9783 204
imp 9782 9784
imp 795 9785
all 9786
all 9787
all 9788
all 9789
spec 809 249 1310
spec 9790 127 9791
spec 9781 17 9792
spec 9766 112 9793
spec 9752 1 9794
spec 9739 5 9795
mp 9728 9796 1310
mp 801 9797 1310
mp 798 9798 1310
mp 108 9724 9799
= 314 390
imp 9801 89
all 9802
imp 9803 89
= 9716 251
= 9718 251
imp 9806 524
imp 9805 9807
imp 9804 9808
= 2313 1171
imp 9810 89
all 9811
imp 9812 89
+ 391 249
= 9814 753
+ 9746 127
= 9816 753
imp 9817 204
imp 9815 9818
imp 9813 9819
all 9820
= 1172 355
imp 9822 89
all 9823
imp 9824 89
+ 6194 251
= 9826 354
imp 9827 9762
imp 9825 9828
all 9829
all 9830
spec 9781 112 9792
spec 9831 17 9832
spec 9821 5 9833
spec 9809 1 9834
mp 795 9835 1310
mp 798 9836 1310
mp 801 9837 1310
mp 204 9800 9838
subst 6475 5 1 9839 6477
subst 1627 1 5 9840 2025
refl 9709
law 9842
subst 9720 5 1 9841 9843
= 1 9733
refl 800
law 9846
subst 9845 800 249 1310 9847
subst 5804 800 9709 9844 9848
subst 9717 249 9709 9849 1310
mp 9710 9715 9850
mp 6333 1310 9851
intro 9852
gen 9853
mp 9708 1310 9854
intro 9855
dne 9856
mp 37 1310 9857
intro 9858
gen 9859
mp 818 1310 9860
intro 9861
dne 9862
intro 9863
mp 826 1310 1310
intro 9865
intro 9866
mp 828 1310 9867
intro 9868
dne 9869
mp 826 9864 9870
intro 9871
mp 546 1310 1310
intro 9873
intro 9874
mp 828 1310 9875
intro 9876
dne 9877
mp 546 9872 9878
intro 9879
mp 829 9880 1310
intro 9881
mp 819 1310 1310
intro 9883
intro 9884
mp 821 1310 9885
intro 9886
dne 9887
mp 819 9882 9888
intro 9889
mp 814 1310 1310
intro 9891
intro 9892
mp 821 1310 9893
intro 9894
dne 9895
mp 814 9890 9896
intro 9897
mp 822 9898 1310
intro 9899
intro 9900
gen 9901
gen 9902
gen 9903
gen 9904
mp 835 9706 9905
intro 9906
s 9716
+ 9908 1
= 9909 9716
imp 9910 89
all 9911
imp 9912 89
spec 181 797 1310
+ 9733 1
= 9915 9716
imp 9916 89
all 9917
imp 9918 89
= 9909 9733
imp 9920 89
all 9921
imp 9922 89
+ 6910 249
s 9924
+ 9925 1
* 390 17
+ 9927 127
= 9926 9928
imp 9929 89
all 9930
imp 9931 89
+ 9928 1
= 9933 5
imp 9934 89
all 9935
imp 9936 89
= 9926 5
imp 9938 89
all 9939
imp 9940 89
imp 9937 9941
imp 9932 9942
* 1171 127
+ 9944 251
s 9945
+ 9946 1
= 9947 17
imp 9948 89
all 9949
imp 9950 89
= 9947 5
imp 9952 89
all 9953
imp 9954 89
imp 108 9955
imp 9951 9956
all 9957
s 797
spec 125 9959 1310
spec 9958 800 9960
spec 9943 797 9961
+ 6335 313
+ 9963 1
= 9964 9733
imp 9965 89
all 9966
imp 9967 89
= 9909 9963
imp 9969 89
all 9970
imp 9971 89
+ 6910 390
= 9926 9973
imp 9974 89
all 9975
imp 9976 89
+ 9973 1
= 9978 5
imp 9979 89
all 9980
imp 9981 89
imp 9982 9941
imp 9977 9983
+ 796 352
spec 9958 9985 9960
spec 9984 800 9986
+ 6335 352
+ 9988 1
= 9989 9963
imp 9990 89
all 9991
imp 9992 89
= 9909 9988
imp 9994 89
all 9995
imp 9996 89
+ 6910 313
= 9926 9998
imp 9999 89
all 10000
imp 10001 89
+ 9998 1
= 10003 5
imp 10004 89
all 10005
imp 10006 89
imp 10007 9941
imp 10002 10008
+ 796 238
spec 9958 10010 9960
spec 10009 9985 10011
= 9959 10010
= 9908 1
imp 10014 9941
spec 110 9959 1310
spec 10015 10010 10016
= 1 9988
addS 796 112
law 10019
refl 10010
law 10021
subst 10018 10010 9959 10020 10022
mp 10013 10017 10023
mp 9997 10012 10024
+ 6335 1
= 10026 6335
imp 10027 89
all 10028
imp 10029 89
+ 6910 1
= 10031 6910
imp 10032 89
all 10033
imp 10034 89
= 314 5
imp 10036 89
all 10037
imp 10038 89
+ 6910 5
= 10003 10040
imp 10041 89
all 10042
imp 10043 89
imp 10039 10044
imp 10035 10045
+ 9944 1
= 10047 9944
imp 10048 89
all 10049
imp 10050 89
+ 9944 17
+ 10052 1
+ 9944 5
= 10053 10054
imp 10055 89
all 10056
imp 10057 89
imp 108 10058
imp 10051 10059
all 10060
+ 7947 1
= 10062 112
imp 10063 89
all 10064
imp 10065 89
+ 7947 17
+ 10067 1
= 10068 135
imp 10069 89
all 10070
imp 10071 89
imp 108 10072
imp 10066 10073
all 10074
all 10075
spec 144 796 1310
spec 10076 796 10077
spec 10061 238 10078
spec 10046 352 10079
spec 92 796 1310
mp 10030 10080 10081
mp 795 10082 1310
mp 9993 10025 10083
mp 9972 9987 10084
+ 1101 1
= 10086 9733
imp 10087 89
all 10088
imp 10089 89
= 9964 1101
imp 10091 89
all 10092
imp 10093 89
= 9978 9927
imp 10095 89
all 10096
imp 10097 89
+ 9927 1
= 10099 5
imp 10100 89
all 10101
imp 10102 89
imp 10103 9982
imp 10098 10104
+ 9944 1171
+ 10106 1
= 10107 17
imp 10108 89
all 10109
imp 10110 89
= 10107 5
imp 10112 89
all 10113
imp 10114 89
imp 108 10115
imp 10111 10116
all 10117
spec 125 9985 1310
spec 10118 799 10119
spec 10105 800 10120
* 313 168
+ 10122 1
= 10123 1101
imp 10124 89
all 10125
imp 10126 89
= 9964 10122
imp 10128 89
all 10129
imp 10130 89
* 390 238
= 9978 10132
imp 10133 89
all 10134
imp 10135 89
+ 10132 1
= 10137 5
imp 10138 89
all 10139
imp 10140 89
imp 10141 9982
imp 10136 10142
* 352 6
spec 10118 10144 10119
spec 10143 799 10145
= 9985 10144
= 9963 1
imp 10148 9982
spec 110 9985 1310
spec 10149 10144 10150
= 1 10122
mulS 352 5
law 10153
refl 10144
law 10155
subst 10152 10144 9985 10154 10156
mp 10147 10151 10157
mp 10131 10146 10158
= 10137 391
imp 10160 89
all 10161
imp 10162 89
imp 6738 10163
imp 6909 10164
= 1172 1171
imp 10166 89
all 10167
imp 10168 89
* 1171 17
+ 10170 1
= 10171 6194
imp 10172 89
all 10173
imp 10174 89
imp 108 10175
imp 10169 10176
all 10177
= 2840 112
imp 10179 89
all 10180
imp 10181 89
* 355 17
+ 10183 1
= 10184 148
imp 10185 89
all 10186
imp 10187 89
imp 108 10188
imp 10182 10189
all 10190
all 10191
spec 157 352 1310
spec 10192 352 10193
spec 10178 6 10194
spec 10165 1 10195
mp 6905 10196 6944
mp 186 10197 1310
mp 10127 10159 10198
mp 10094 10121 10199
= 800 800
spec 10088 17 1310
mp 10201 10202 9847
intro 10203
mp 10090 10200 10204
mp 9968 10085 10205
mp 9923 9962 10206
= 800 797
= 9733 1
imp 10209 9937
spec 110 800 1310
spec 10210 797 10211
= 1 9716
refl 797
law 10214
subst 10213 797 249 1310 10215
subst 10209 249 797 10216 1310
mp 10208 10212 10217
mp 9919 10207 10218
mp 9913 9914 10219
intro 10220
imp 204 89
spec 236 1 1310
spec 235 5 10223
mp 10222 10224 1310
mp 186 10221 10225
intro 10226
dne 10227
intro 10228
intro 10229
intro 10230
gen 10231
gen 10232
gen 10233
gen 10234
gen 10235
gen 10236
mp 810 9907 10237
intro 10238
+ 5 281
= 10240 127
spec 1729 281 1310
* 5 663
+ 17 10243
= 10244 1
= 25 42
spec 15 5 1310
spec 10246 281 10247
subst 10245 282 127 9681 10248
mp 10241 10242 10249
intro 10250
mp 1731 1310 10251
intro 10252
gen 10253
mp 285 9676 10254
intro 10255
dne 10256
intro 10257
gen 10258
gen 10259
gen 10260
gen 10261
mp 791 10239 10262
intro 10263
= 7 127
imp 10265 89
all 10266
imp 10267 89
* 6 249
s 10269
* 10270 1
* 8956 17
s 10272
= 10271 10273
imp 10274 89
all 10275
imp 10276 89
imp 10268 10277
all 10278
imp 10279 89
all 10280
imp 204 611
imp 489 10282
all 10283
* 6 251
s 10285
* 10286 1
* 7543 17
s 10288
= 10287 10289
imp 10290 89
all 10291
imp 10292 89
imp 658 10293
all 10294
imp 10295 89
all 10296
imp 10297 89
imp 10284 10298
imp 603 10299
spec 677 17 1310
spec 10300 5 10301
mp 728 10302 1310
mp 735 10303 1310
+ 8961 112
= 5 10305
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 9539 10310
imp 10311 89
imp 925 8595
imp 910 10313
all 10314
all 10315
imp 10316 89
imp 10312 10317
imp 10318 89
imp 10319 89
all 10320
imp 10321 89
s 9678
* 662 249
+ 10324 17
* 10323 10325
+ 249 10326
= 10327 697
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 695 10332
imp 10333 89
* 8987 112
s 10335
* 8986 753
+ 10337 127
* 10336 10338
+ 753 10339
= 10340 755
imp 10341 89
all 10342
imp 10343 89
imp 10344 89
imp 752 10345
imp 10346 89
imp 762 10347
imp 746 10348
all 10349
all 10350
imp 10351 89
imp 10334 10352
imp 10353 89
s 561
* 275 127
+ 10356 5
* 10355 10357
+ 127 10358
spec 10320 10359 1310
= 25 662
imp 10361 89
all 10362
imp 10363 89
imp 121 7774
spec 175 5 1310
spec 10365 275 10366
= 128 662
imp 10368 89
all 10369
imp 10370 89
= 25 127
imp 10372 89
all 10373
imp 10374 89
= 113 249
imp 10376 89
all 10377
imp 10378 89
imp 8374 121
imp 10379 10380
= 128 17
imp 10382 89
all 10383
imp 10384 89
imp 108 863
imp 10385 10386
all 10387
spec 125 5 1310
spec 10388 112 10389
spec 10381 275 10390
mp 10375 10391 1310
+ 7442 1
= 10393 662
imp 10394 89
all 10395
imp 10396 89
= 128 7442
imp 10398 89
all 10399
imp 10400 89
* 51 249
= 8370 10402
imp 10403 89
all 10404
imp 10405 89
+ 10402 1
= 10407 5
imp 10408 89
all 10409
imp 10410 89
imp 10411 8374
imp 10406 10412
= 1179 17
imp 10414 89
all 10415
imp 10416 89
imp 108 8385
imp 10417 10418
all 10419
spec 125 112 1310
spec 10420 7038 10421
spec 10413 275 10422
= 112 7038
imp 6334 8374
spec 110 112 1310
spec 10425 7038 10426
= 1 7442
spec 56 112 1310
refl 7038
law 10430
subst 10428 7038 112 10429 10431
mp 10424 10427 10432
mp 10401 10423 10433
= 128 127
imp 10435 89
all 10436
imp 10437 89
= 10407 796
imp 10439 89
all 10440
imp 10441 89
imp 8374 10442
imp 6486 10443
= 476 313
imp 10445 89
all 10446
imp 10447 89
+ 6626 1
= 10449 1101
imp 10450 89
all 10451
imp 10452 89
imp 108 10453
imp 10448 10454
all 10455
= 10449 148
imp 10457 89
all 10458
imp 10459 89
imp 108 10460
imp 728 10461
all 10462
all 10463
spec 157 51 1310
spec 10464 168 10465
spec 10456 112 10466
spec 10444 112 10467
mp 6482 10468 6495
spec 92 112 1310
mp 10438 10469 10470
mp 10397 10434 10471
mp 10371 10392 10472
mp 10364 10367 10473
mp 695 1310 10474
* 1 10357
+ 10476 127
* 10477 276
+ 10478 5
= 10359 10479
spec 10329 10477 1310
s 705
* 10482 10325
+ 249 10483
* 1 10325
+ 10485 249
* 10486 663
+ 10487 17
= 10484 10488
s 9540
* 8955 251
+ 10491 5
* 10490 10492
+ 251 10493
* 1 10492
+ 10495 251
* 10496 8956
+ 10497 5
= 10494 10498
all 10499
s 9563
* 8986 17
+ 10502 5
* 10501 10503
+ 17 10504
* 1 10503
+ 10506 17
* 10507 8987
+ 10508 5
= 10505 10509
all 10510
all 10511
spec 690 275 1310
spec 10512 127 10513
spec 10500 5 10514
spec 10489 1 10515
mp 10480 10481 10516
intro 10517
mp 10331 10475 10518
intro 10519
mp 10334 1310 10520
= 9618 10339
imp 10522 89
all 10523
imp 10524 89
* 8107 1
= 10526 5
imp 10527 89
all 10528
imp 10529 89
= 1938 8144
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 8143 10535
imp 10536 89
imp 10530 10537
imp 8151 10538
+ 10491 112
* 10273 10540
= 169 8153
imp 10542 89
all 10543
imp 10544 89
+ 8158 17
= 315 10546
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
imp 10545 10551
imp 10552 89
* 8153 1
= 10554 5
imp 10555 89
all 10556
imp 10557 89
= 1951 10546
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
imp 10545 10563
imp 10564 89
imp 10558 10565
imp 10553 10566
all 10567
= 169 8723
imp 10569 89
all 10570
imp 10571 89
+ 8728 17
= 344 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
* 8723 1
= 10581 5
imp 10582 89
all 10583
imp 10584 89
+ 344 5
= 10586 10573
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10572 10591
imp 10592 89
imp 10585 10593
imp 10580 10594
all 10595
all 10596
= 270 697
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
imp 695 10602
imp 10603 89
= 4359 697
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
imp 695 10609
imp 10610 89
imp 709 10611
imp 10604 10612
all 10613
all 10614
all 10615
spec 723 251 1310
spec 10616 249 10617
spec 10597 5 10618
spec 10568 1 10619
spec 10539 10541 10620
mp 762 10621 1310
= 9618 10336
imp 10623 89
all 10624
imp 10625 89
* 390 753
s 10627
* 10628 127
s 10629
= 10526 10630
imp 10631 89
all 10632
imp 10633 89
* 10630 5
= 10526 10635
imp 10636 89
all 10637
imp 10638 89
imp 10634 10639
= 10554 17
imp 10641 89
all 10642
imp 10643 89
= 10554 69
imp 10645 89
all 10646
imp 10647 89
imp 10644 10648
all 10649
spec 509 10270 1310
spec 10650 10273 10651
spec 10640 10540 10652
= 7 251
imp 10654 89
all 10655
imp 10656 89
* 6 753
s 10658
* 10659 1
= 10660 10630
imp 10661 89
all 10662
imp 10663 89
imp 10657 10664
spec 10665 5 1310
mp 746 10666 1310
mp 10626 10653 10667
mp 10525 10622 10668
intro 10669
intro 10670
gen 10671
gen 10672
mp 10351 10521 10673
intro 10674
mp 10354 10360 10675
intro 10676
mp 10322 1310 10677
intro 10678
gen 10679
mp 10281 10304 10680
intro 10681
dne 10682
intro 10683
intro 10684
intro 10685
gen 10686
gen 10687
gen 10688
gen 10689
mp 786 10264 10690
intro 10691
mp 695 1310 1310
intro 10693
intro 10694
mp 703 1310 10695
intro 10696
dne 10697
mp 695 1310 10698
mp 701 1310 1310
intro 10700
intro 10701
mp 703 1310 10702
intro 10703
dne 10704
= 1926 10305
imp 10706 89
all 10707
imp 10708 89
= 9540 17
imp 10710 89
all 10711
+ 8992 127
= 1891 10713
imp 10714 89
all 10715
imp 10716 89
* 8 8956
+ 10718 112
= 1926 10719
spec 10715 8 1310
* 18 8987
+ 10722 127
= 8649 10723
* 5 8956
+ 10725 112
subst 5715 251 10726 1310 5776
* 17 8987
+ 10728 127
+ 10729 1
= 10730 10723
* 8987 5
= 1 10732
refl 9540
law 10734
subst 10733 9540 17 1310 10735
subst 6337 17 9540 10736 6345
+ 10729 10732
= 10738 1
* 127 249
* 1 10740
* 5 10740
* 5 249
+ 10743 112
+ 10742 10744
+ 5 10745
+ 1321 10746
+ 10741 10747
+ 1 10748
= 1 10723
= 10723 1
+ 10742 10743
+ 5 10752
+ 1321 10753
+ 10741 10754
+ 1 10755
+ 10756 112
* 249 251
* 5 10758
* 5 251
* 17 10758
* 17 251
+ 10761 10762
+ 17 10763
+ 10760 10764
+ 10759 10765
+ 5 10766
+ 10767 127
= 10768 1
+ 10755 112
+ 1 10770
+ 10766 127
+ 5 10772
= 10773 8
= 10772 1
+ 10754 112
+ 10741 10776
+ 10765 127
+ 10759 10778
+ 10759 1
= 10779 10780
= 10778 1
+ 10753 112
+ 1321 10783
+ 10764 127
+ 10760 10785
+ 10760 1
= 10786 10787
= 10785 1
+ 10752 112
+ 5 10790
+ 10763 127
+ 17 10792
= 10793 25
+ 10763 1
+ 10762 1
+ 10761 10796
= 10795 10797
* 251 753
* 112 10799
+ 10800 5
+ 10801 1
+ 10800 8
= 10802 10803
all 10804
spec 23 10742 1310
spec 10805 10743 10806
spec 10798 112 10807
refl 10791
law 10809
subst 10794 10790 10745 10808 10810
+ 10764 1
+ 17 10795
= 10812 10813
+ 112 8
= 159 10815
all 10816
spec 23 5 1310
spec 10817 10752 10818
spec 10814 112 10819
subst 10789 10791 10746 10811 10820
refl 10784
law 10822
subst 10788 10783 10746 10821 10823
+ 10765 1
+ 10760 10812
= 10825 10826
* 17 753
+ 10828 5
+ 10829 1
+ 10828 8
= 10830 10831
all 10832
spec 23 1321 1310
spec 10833 10753 10834
spec 10827 112 10835
subst 10782 10784 10747 10824 10836
refl 10777
law 10838
subst 10781 10776 10747 10837 10839
+ 10766 1
+ 10759 10825
= 10841 10842
* 17 10799
+ 10844 5
+ 10845 1
+ 10844 8
= 10846 10847
all 10848
spec 23 10741 1310
spec 10849 10754 10850
spec 10843 112 10851
subst 10775 10777 10748 10840 10852
refl 10771
law 10854
subst 10774 10770 10748 10853 10855
+ 10767 1
+ 5 10841
= 10857 10858
spec 23 1 1310
spec 22 10755 10860
spec 10859 112 10861
subst 10769 10771 10749 10856 10862
= 10723 5908
= 10722 1
+ 10740 249
+ 51 10866
* 13 10867
+ 5 17
+ 10758 251
+ 51 10870
* 10869 10871
= 10872 1
+ 10741 1321
+ 1 10874
+ 10875 10753
+ 10759 10760
+ 5 10877
+ 10878 10764
= 10879 1
+ 10874 10753
+ 1 10881
+ 10877 10764
+ 5 10883
= 10884 8
+ 10877 1
+ 10759 10787
= 10886 10887
spec 10849 1321 10850
spec 10888 10753 10889
refl 10882
law 10891
subst 10885 10881 10755 10890 10892
+ 10878 1
+ 5 10886
= 10894 10895
spec 22 10874 10860
spec 10896 10753 10897
subst 10880 10882 10756 10893 10898
* 1 10867
* 5 10867
+ 10900 10901
* 5 10871
* 17 10871
+ 10903 10904
= 10905 1
+ 10875 10901
+ 10878 10904
= 10908 10894
= 10904 1
* 5 51
* 5 10866
+ 10911 10912
* 17 51
* 17 10870
+ 10914 10915
= 10916 1
+ 5 10912
+ 17 10915
= 10919 25
+ 10758 1
* 17 10921
+ 10761 70
= 10922 10923
* 112 8
+ 148 498
= 10925 10926
all 10927
spec 74 5 1310
spec 10928 10740 10929
spec 10924 249 10930
refl 10918
law 10932
subst 10920 10912 10752 10931 10933
+ 1 10915
= 10916 10935
spec 53 5 1310
refl 10913
law 10938
subst 10936 10911 5 10937 10939
subst 10917 10918 10753 10934 10940
* 17 476
+ 10914 70
= 10942 10943
spec 10928 51 10929
spec 10944 10866 10945
subst 10910 10913 10753 10941 10946
refl 10907
law 10948
subst 10909 10901 10753 10947 10949
+ 1 10904
= 10905 10951
= 10903 1
* 1 10866
+ 52 10954
* 5 10870
+ 10911 10956
= 10957 1
+ 1 10954
+ 5 10956
= 10960 8
* 5 10921
+ 10759 59
= 10962 10963
spec 74 1 1310
spec 73 10740 10965
spec 10964 249 10966
refl 10959
law 10968
subst 10961 10954 10874 10967 10969
+ 1 10956
= 10957 10971
spec 53 1 1310
refl 10955
law 10974
subst 10972 52 1 10973 10975
subst 10958 10959 10875 10970 10976
* 5 476
+ 10911 59
= 10978 10979
spec 73 51 10965
spec 10980 10866 10981
subst 10953 10955 10875 10977 10982
refl 10902
law 10984
subst 10952 10900 10875 10983 10985
subst 10906 10907 10876 10950 10986
* 10869 1
+ 59 70
= 10988 10989
spec 80 1 1310
spec 79 5 10991
spec 10990 10867 10992
subst 10873 10902 10876 10987 10993
subst 10873 10876 10756 10899 10994
* 13 8956
* 10869 8987
= 10997 10988
= 8987 1
+ 10866 51
+ 10870 51
= 11001 1
+ 51 249
+ 10740 11003
+ 10758 476
+ 51 10921
= 11005 11006
+ 10799 8
+ 10799 1
+ 5 11009
= 11008 11010
all 11011
spec 34 10740 1310
spec 11012 51 11013
spec 11007 249 11014
+ 249 51
+ 10740 11016
+ 251 51
+ 10758 11018
= 11019 10921
+ 1 251
= 1179 11021
spec 15 249 1310
spec 11022 51 11023
refl 11017
law 11025
subst 11020 11016 11003 11024 11026
+ 10870 1
+ 10758 1179
= 11028 11029
+ 10799 5
+ 11031 1
= 11032 11008
all 11033
spec 23 10740 1310
spec 11034 249 11035
spec 11030 51 11036
subst 11002 11017 11004 11027 11037
subst 11002 11004 10867 11015 11038
s 10866
= 1 11001
+ 10866 0
s 11042
+ 10870 0
s 11044
= 11045 193
add0 10866
law 11047
refl 11043
law 11049
subst 11046 11042 10866 11048 11050
addS 10866 0
law 11052
subst 11002 11043 11040 11051 11053
refl 11000
law 11055
subst 11041 11000 11040 11054 11056
= 8987 193
= 8986 1
+ 51 127
* 11060 249
* 11003 251
= 11062 1
+ 249 10740
spec 11022 10740 11023
+ 10402 10740
* 51 251
+ 11067 10758
+ 1 10758
= 11068 11069
spec 56 249 1310
refl 11066
law 11072
subst 11070 10402 249 11071 11073
* 11003 1
+ 55 2892
= 11075 11076
+ 51 5
* 11078 1
+ 55 59
= 11079 11080
all 11081
spec 80 51 1310
spec 11082 127 11083
spec 11077 249 11084
subst 11063 11066 11064 11074 11085
subst 11063 11064 10866 11065 11086
* 1 251
= 8986 11088
= 313 1
+ 127 51
= 8370 5912
spec 15 127 1310
spec 11092 51 11093
= 1 11016
= 11016 1
+ 127 0
s 11097
+ 249 0
s 11099
= 11100 193
add0 127
law 11102
refl 11098
law 11104
subst 11101 11097 127 11103 11105
addS 127 0
law 11107
subst 11096 11098 352 11106 11108
refl 11091
law 11110
subst 11095 11091 352 11109 11111
subst 11090 11091 11060 11094 11112
refl 8955
law 11114
subst 11089 352 11060 11113 11115
subst 11059 11061 10866 11087 11116
refl 8956
law 11118
subst 11058 8955 10866 11117 11119
subst 10999 11040 11000 11057 11120
subst 10999 11000 10867 11039 11121
refl 10996
law 11123
subst 10998 8956 10867 11122 11124
= 10722 8992
spec 10246 1 10247
refl 10718
law 11128
subst 11126 8 13 11127 11129
subst 10865 10996 10868 11125 11130
subst 10865 10868 10756 10995 11131
refl 10719
law 11133
subst 10864 10718 10756 11132 11134
subst 10751 10757 10749 10863 11135
subst 10750 10719 10749 11136 11134
+ 10746 10875
+ 10762 127
+ 10761 11139
+ 17 11140
+ 11141 10878
= 11142 1
+ 1321 10745
+ 10741 11144
+ 1 11145
+ 5 11146
+ 10760 11140
+ 10759 11148
+ 5 11149
+ 17 11150
= 11151 1
+ 5 11145
+ 1 11153
+ 17 11149
+ 5 11155
= 11156 8
= 11155 1
+ 5 11144
+ 10741 11159
+ 17 11148
+ 10759 11161
= 11162 10780
+ 17 10787
+ 10760 25
= 11164 11165
+ 5 113
= 10815 11167
all 11168
spec 34 5 1310
spec 11169 1321 11170
spec 11166 10745 11171
refl 11160
law 11173
subst 11163 11159 10747 11172 11174
+ 17 10780
+ 10759 25
= 11176 11177
spec 11169 10741 11170
spec 11178 11144 11179
subst 11158 11160 10748 11175 11180
refl 11154
law 11182
subst 11157 11153 10748 11181 11183
spec 11169 1 11170
spec 32 11145 11185
subst 11152 11154 10749 11184 11186
+ 10745 10875
+ 5 11188
+ 11140 10878
+ 17 11190
= 11191 25
= 11190 1
+ 1321 10744
+ 10741 11194
+ 1 11195
+ 10742 11196
+ 10760 11139
+ 10759 11198
+ 5 11199
+ 10761 11200
= 11201 1
+ 10742 11195
+ 1 11203
+ 10761 11199
+ 5 11205
= 11206 8
= 11205 1
+ 10742 11194
+ 10741 11209
+ 10761 11198
+ 10759 11211
= 11212 10780
+ 10761 10787
+ 10761 1
+ 10760 11215
= 11214 11216
+ 10800 1
+ 5 11218
= 10803 11219
all 11220
spec 34 10742 1310
spec 11221 1321 11222
spec 11217 10744 11223
refl 11210
law 11225
subst 11213 11209 11144 11224 11226
+ 10761 10780
+ 10759 11215
= 11228 11229
spec 11221 10741 11222
spec 11230 11194 11231
subst 11208 11210 11145 11227 11232
refl 11204
law 11234
subst 11207 11203 11145 11233 11235
+ 10761 8
+ 5 11215
= 11237 11238
spec 11221 1 11222
spec 11239 11195 11240
subst 11202 11204 11146 11236 11241
+ 10744 10875
+ 10742 11243
+ 11139 10878
+ 10761 11245
= 11246 11215
= 11245 1
+ 1321 112
+ 10741 11249
+ 1 11250
+ 10743 11251
+ 10760 127
+ 10759 11253
+ 5 11254
+ 10762 11255
= 11256 1
+ 10743 11250
+ 1 11258
+ 10762 11254
+ 5 11260
= 11261 8
= 11260 1
+ 10743 11249
+ 10741 11264
+ 10762 11253
+ 10759 11266
= 11267 10780
+ 10762 10787
+ 10760 10796
= 11269 11270
* 112 753
+ 11272 8
+ 11272 1
+ 5 11274
= 11273 11275
all 11276
spec 34 10743 1310
spec 11277 1321 11278
spec 11271 112 11279
refl 11265
law 11281
subst 11268 11264 11194 11280 11282
+ 10762 10780
+ 10759 10796
= 11284 11285
spec 11277 10741 11278
spec 11286 11249 11287
subst 11263 11265 11195 11283 11288
refl 11259
law 11290
subst 11262 11258 11195 11289 11291
+ 10762 8
+ 5 10796
= 11293 11294
spec 11277 1 11278
spec 11295 11250 11296
subst 11257 11259 11196 11292 11297
+ 112 10875
+ 10743 11299
+ 127 10878
+ 10762 11301
= 11302 10796
= 11301 1
+ 112 10874
+ 1 11305
+ 127 10877
+ 5 11307
= 11308 8
= 11307 1
+ 112 1321
+ 10741 11311
+ 127 10760
+ 10759 11313
= 11314 10780
= 128 5908
spec 15 112 1310
spec 11316 1321 11317
refl 11312
law 11319
subst 11315 11311 11249 11318 11320
+ 127 10780
+ 10759 128
= 11322 11323
+ 249 8
+ 5 8370
= 11325 11326
all 11327
spec 34 112 1310
spec 11328 10741 11329
spec 11324 1321 11330
subst 11310 11312 11250 11321 11331
refl 11306
law 11333
subst 11309 11305 11250 11332 11334
+ 127 8
+ 5 128
= 11336 11337
spec 11328 1 11329
spec 11338 10874 11339
subst 11304 11306 11251 11335 11340
refl 11300
law 11342
subst 11303 11299 11251 11341 11343
+ 11139 1
+ 10762 128
= 11345 11346
+ 11272 5
+ 11348 1
= 11349 11273
all 11350
spec 23 10743 1310
spec 11351 112 11352
spec 11347 10875 11353
subst 11248 11300 11252 11344 11354
subst 11248 11252 11196 11298 11355
refl 11244
law 11357
subst 11247 11243 11196 11356 11358
+ 11140 1
+ 10761 11345
= 11360 11361
spec 10805 10744 10806
spec 11362 10875 11363
subst 11193 11244 11197 11359 11364
subst 11193 11197 11146 11242 11365
refl 11189
law 11367
subst 11192 11188 11146 11366 11368
+ 11141 1
+ 17 11360
= 11370 11371
spec 10817 10745 10818
spec 11372 10875 11373
subst 11143 11189 11147 11369 11374
subst 11143 11147 10749 11187 11375
+ 10746 9540
+ 11141 10732
= 11378 11370
= 10732 1
* 10867 1
* 10871 5
= 11382 1
* 10866 1
+ 55 11384
* 10870 5
+ 255 11386
= 11387 1
+ 1 11384
+ 5 11386
= 11390 8
= 11386 1
* 10740 1
+ 11393 2892
* 10758 5
+ 11395 4424
= 11396 1
+ 10741 2892
+ 10759 4424
= 11399 10780
= 4898 11088
spec 66 249 1310
spec 11401 1 11402
refl 11398
law 11404
subst 11400 2892 1321 11403 11405
+ 1 4424
= 11396 11407
= 11395 1
* 127 1321
* 249 10760
= 11411 1
* 1 127
* 11413 249
* 10743 1
* 5 2892
= 11415 11416
spec 86 1 1310
spec 85 127 11418
spec 11417 249 11419
* 1625 249
* 2304 251
= 11422 11088
spec 4487 1 4488
refl 11421
law 11425
subst 11423 1625 11413 11424 11426
= 1 11422
* 2304 1
* 249 59
= 11429 11430
spec 4428 1 4429
spec 11431 249 11432
subst 11428 11421 11410 11433 11426
subst 11412 11421 11414 11427 11434
subst 11412 11414 10741 11420 11435
* 127 2892
* 249 4424
= 11438 2892
refl 11437
law 11440
subst 11439 2892 1321 11403 11441
* 10758 1
* 249 4898
= 11443 11444
spec 4428 249 4429
spec 11445 1 11446
subst 11409 11437 11410 11442 11447
subst 11409 11410 10741 11436 11448
refl 11394
law 11450
subst 11408 11393 10741 11449 11451
subst 11397 11398 10874 11406 11452
* 10870 1
+ 11443 4898
= 11454 11455
* 11031 1
* 10799 1
+ 11458 59
= 11457 11459
all 11460
spec 80 10740 1310
spec 11461 249 11462
spec 11456 1 11463
subst 11392 11394 10874 11453 11464
refl 11389
law 11466
subst 11391 11384 10874 11465 11467
+ 1 11386
= 11387 11469
spec 56 1 1310
refl 11385
law 11472
subst 11470 55 1 11471 11473
subst 11388 11389 10875 11468 11474
* 10871 1
+ 55 11454
= 11476 11477
spec 11082 10866 11083
spec 11478 1 11479
subst 11383 11385 10875 11475 11480
= 10732 64
subst 11482 8956 10867 11122 10735
subst 11380 11381 10875 11481 11483
refl 11377
law 11485
subst 11379 9540 10875 11484 11486
+ 1 10732
= 10738 11488
= 10729 1
= 10729 5908
= 10728 1
= 10728 70
refl 10725
law 11494
subst 11493 8956 10867 11122 11495
subst 11492 10901 10753 10947 11496
refl 10726
law 11498
subst 11491 10725 10753 11497 11499
subst 11490 10783 10746 10821 11500
+ 10726 9540
refl 11502
law 11503
subst 11489 10726 10746 11501 11504
subst 10739 11377 11138 11487 11505
subst 10739 11138 10749 11376 11506
subst 10739 10749 10719 11137 11507
subst 10731 9540 17 10737 11508
subst 10724 10726 251 10727 11509
mp 10720 10721 11510
intro 11511
mp 10717 1310 11512
intro 11513
gen 11514
mp 10712 1310 11515
intro 11516
dne 11517
mp 10709 1310 11518
intro 11519
gen 11520
mp 700 10705 11521
intro 11522
dne 11523
mp 714 10699 11524
intro 11525
intro 11526
intro 11527
gen 11528
gen 11529
gen 11530
gen 11531
gen 11532
mp 724 10692 11533
intro 11534
+ 2473 17
* 893 11536
+ 112 11537
= 11538 1
* 5 112
* 1 11540
* 1 4535
* 112 112
* 17 11543
* 1 11544
+ 17 4535
+ 5 11546
+ 11545 11547
+ 11542 11548
+ 11541 11549
+ 64 11550
* 5 11536
+ 11552 112
* 11553 352
+ 11554 17
= 1 11555
= 11555 1
+ 11545 11546
+ 11542 11558
+ 11541 11559
+ 64 11560
+ 11561 5
* 112 127
* 5 11563
* 127 127
* 112 11565
* 5 11566
+ 112 11563
+ 11567 11568
+ 11564 11569
+ 4557 11570
+ 4533 11571
+ 11572 17
= 11573 1
+ 11560 5
+ 64 11575
+ 11571 17
+ 4533 11577
+ 4533 1
= 11578 11579
= 11577 1
+ 11559 5
+ 11541 11582
+ 11570 17
+ 4557 11584
+ 4557 1
= 11585 11586
= 11584 1
+ 11558 5
+ 11542 11589
+ 11569 17
+ 11564 11591
+ 11564 1
= 11592 11593
= 11591 1
+ 11546 5
+ 11545 11596
+ 11568 17
+ 11567 11598
+ 11567 1
= 11599 11600
= 11598 1
+ 5 4535
+ 17 11603
+ 112 25
+ 17 113
= 11605 11606
all 11338
spec 34 17 1310
spec 11608 5 11609
spec 11607 4535 11610
+ 4535 5
+ 17 11612
+ 11563 17
+ 112 11614
= 11615 113
+ 11563 1
+ 1 11563
= 11617 11618
spec 15 4535 1310
spec 11619 5 11620
refl 11613
law 11622
subst 11616 11612 11603 11621 11623
+ 11568 1
+ 112 11617
= 11625 11626
+ 8453 1
= 11628 11336
all 11629
spec 23 17 1310
spec 11630 4535 11631
spec 11627 5 11632
subst 11602 11613 11604 11624 11633
subst 11602 11604 11547 11611 11634
refl 11597
law 11636
subst 11601 11596 11547 11635 11637
+ 11569 1
+ 11567 11625
= 11639 11640
* 249 249
* 127 11642
* 17 11643
+ 11644 5
+ 11645 1
+ 11644 8
= 11646 11647
all 11648
spec 23 11545 1310
spec 11649 11546 11650
spec 11641 5 11651
subst 11595 11597 11548 11638 11652
refl 11590
law 11654
subst 11594 11589 11548 11653 11655
+ 11570 1
+ 11564 11639
= 11657 11658
* 17 10740
+ 11660 5
+ 11661 1
+ 11660 8
= 11662 11663
all 11664
spec 23 11542 1310
spec 11665 11558 11666
spec 11659 5 11667
subst 11588 11590 11549 11656 11668
refl 11583
law 11670
subst 11587 11582 11549 11669 11671
+ 11571 1
+ 4557 11657
= 11673 11674
+ 4560 5
+ 11676 1
+ 4560 8
= 11677 11678
all 11679
spec 23 11541 1310
spec 11680 11559 11681
spec 11675 5 11682
subst 11581 11583 11550 11672 11683
refl 11576
law 11685
subst 11580 11575 11550 11684 11686
+ 11572 1
+ 4533 11673
= 11688 11689
+ 11612 1
+ 4535 8
= 11691 11692
all 11693
spec 23 64 1310
spec 11694 11560 11695
spec 11690 5 11696
subst 11574 11576 11551 11687 11697
= 11555 42
= 11554 1
+ 11542 17
+ 64 11701
+ 51 112
* 11702 11703
+ 11564 112
+ 4533 11705
* 11706 11060
= 11707 1
+ 64 11541
+ 11709 11559
+ 4533 4557
+ 11711 1
+ 4533 11586
= 11712 11713
spec 11694 11541 11695
spec 11714 11559 11715
* 64 11703
* 11701 11703
+ 11717 11718
* 4533 11060
* 11705 11060
+ 11720 11721
= 11722 1
+ 11709 11718
+ 11711 11721
= 11725 11712
= 11721 1
+ 11542 11545
+ 11728 11546
+ 11564 11567
+ 11730 1
+ 11564 11600
= 11731 11732
spec 11665 11545 11666
spec 11733 11546 11734
* 11542 11703
* 17 11703
+ 11736 11737
* 11564 11060
* 112 11060
+ 11739 11740
= 11741 1
+ 11728 11737
+ 11730 11740
= 11744 11731
= 11740 1
+ 10914 4535
* 112 51
+ 11748 11563
= 11749 11618
spec 53 17 1310
refl 11747
law 11752
subst 11750 10914 17 11751 11753
* 112 476
+ 11748 498
= 11755 11756
* 127 8
+ 1322 1625
= 11758 11759
all 11760
spec 74 17 1310
spec 11761 51 11762
spec 11757 112 11763
subst 11746 11747 11546 11754 11764
refl 11743
law 11766
subst 11745 11737 11546 11765 11767
+ 1 11740
= 11741 11769
= 11739 1
* 11542 51
* 11542 112
+ 11772 11773
* 11564 51
* 11564 127
+ 11775 11776
= 11777 1
+ 11542 11773
+ 11564 11776
= 11780 11593
= 11776 1
* 4535 112
* 1 11783
* 11563 127
* 5 11785
= 11786 59
* 11563 1
* 112 1625
= 11788 11789
spec 4441 112 4442
spec 11790 112 11791
refl 11784
law 11793
subst 11787 11783 11544 11792 11794
* 11564 1
* 5 11788
= 11796 11797
spec 85 4535 11418
spec 11798 112 11799
subst 11782 11784 11545 11795 11800
refl 11779
law 11802
subst 11781 11773 11545 11801 11803
+ 1 11776
= 11777 11805
spec 53 11542 1310
refl 11774
law 11808
subst 11806 11772 11542 11807 11809
subst 11778 11779 11728 11804 11810
* 11564 476
+ 11775 11796
= 11812 11813
* 11660 8
* 11660 5
* 11660 1
+ 11816 11817
= 11815 11818
all 11819
spec 74 11542 1310
spec 11820 51 11821
spec 11814 112 11822
subst 11771 11774 11728 11811 11823
refl 11738
law 11825
subst 11770 11736 11728 11824 11826
subst 11742 11743 11729 11768 11827
* 11705 1
+ 11796 498
= 11829 11830
* 11661 1
+ 11817 59
= 11832 11833
all 11834
spec 80 11542 1310
spec 11835 17 11836
spec 11831 11703 11837
subst 11727 11738 11729 11828 11838
subst 11727 11729 11559 11735 11839
refl 11724
law 11841
subst 11726 11718 11559 11840 11842
+ 1 11721
= 11722 11844
= 11720 1
* 64 51
* 64 112
+ 11847 11848
* 4533 51
+ 11850 4778
= 11851 1
+ 64 11848
+ 4533 4778
= 11854 11579
* 4533 1
* 5 70
= 11856 11857
spec 85 5 11418
spec 11858 112 11859
refl 11853
law 11861
subst 11855 11848 11541 11860 11862
+ 1 4778
= 11851 11864
spec 53 64 1310
refl 11849
law 11867
subst 11865 11847 64 11866 11868
subst 11852 11853 11709 11863 11869
* 4533 476
+ 11850 11856
= 11871 11872
* 4535 8
* 4535 5
+ 11875 4536
= 11874 11876
all 11877
spec 74 64 1310
spec 11878 51 11879
spec 11873 112 11880
subst 11846 11849 11709 11870 11881
refl 11719
law 11883
subst 11845 11717 11709 11882 11884
subst 11723 11724 11710 11843 11885
* 11706 1
+ 11856 11829
= 11887 11888
* 11612 1
+ 4536 59
= 11890 11891
all 11892
spec 80 64 1310
spec 11893 11701 11894
spec 11889 11703 11895
subst 11708 11719 11710 11886 11896
subst 11708 11710 11561 11716 11897
* 11702 238
* 11706 352
= 11900 11887
= 352 1
+ 112 51
spec 11316 51 11317
= 1 11091
= 11091 1
+ 112 0
s 11907
= 11098 193
add0 112
law 11910
refl 11908
law 11912
subst 11909 11907 112 11911 11913
addS 112 0
law 11915
subst 11906 11908 238 11914 11916
refl 11903
law 11918
subst 11905 11903 238 11917 11919
subst 11902 11903 11703 11904 11920
refl 11899
law 11922
subst 11901 238 11703 11921 11923
* 1 352
= 11554 11925
= 11553 1
+ 64 11542
+ 11928 17
+ 4533 11564
+ 11930 1
+ 4533 11593
= 11931 11932
spec 11694 11542 11695
spec 11933 17 11934
= 11553 8649
= 11552 1
* 1 11603
* 5 25
+ 4533 59
= 11939 11940
spec 73 5 10965
spec 11941 4535 11942
= 11552 59
= 11536 1
= 11536 42
= 1625 11413
spec 66 112 1310
spec 11947 17 11948
refl 680
law 11950
subst 11946 592 4535 11949 11951
subst 11945 11612 11603 11621 11952
refl 683
law 11954
subst 11944 680 11603 11953 11955
subst 11937 11938 11928 11943 11956
refl 684
law 11958
subst 11936 683 11928 11957 11959
subst 11927 11929 11702 11935 11960
refl 685
law 11962
subst 11926 684 11702 11961 11963
subst 11700 11899 11704 11924 11964
subst 11700 11704 11561 11898 11965
refl 686
law 11967
subst 11699 685 11561 11966 11968
subst 11557 11562 11551 11698 11969
subst 11556 686 11551 11970 11968
+ 11545 11603
+ 11542 11972
+ 11541 11973
+ 64 11974
+ 17 11975
+ 17 11563
+ 11567 11977
+ 11564 11978
+ 4557 11979
+ 4533 11980
+ 112 11981
= 11982 1
+ 17 11974
+ 64 11984
+ 112 11980
+ 4533 11986
= 11987 11579
= 11986 1
+ 17 11973
+ 11541 11990
+ 112 11979
+ 4557 11992
= 11993 11586
= 11992 1
+ 17 11972
+ 11542 11996
+ 112 11978
+ 11564 11998
= 11999 11593
= 11998 1
+ 11545 11604
+ 112 11977
+ 11567 12003
= 12004 11600
refl 12002
law 12006
subst 12005 11604 11547 11611 12007
+ 112 11600
+ 11567 113
= 12009 12010
spec 11608 11545 11609
spec 12011 11603 12012
subst 12001 12002 11548 12008 12013
refl 11997
law 12015
subst 12000 11996 11548 12014 12016
+ 112 11593
+ 11564 113
= 12018 12019
spec 11608 11542 11609
spec 12020 11972 12021
subst 11995 11997 11549 12017 12022
refl 11991
law 12024
subst 11994 11990 11549 12023 12025
+ 112 11586
+ 4557 113
= 12027 12028
spec 11608 11541 11609
spec 12029 11973 12030
subst 11989 11991 11550 12026 12031
refl 11985
law 12033
subst 11988 11984 11550 12032 12034
+ 112 11579
+ 4533 113
= 12036 12037
spec 11608 64 11609
spec 12038 11974 12039
subst 11983 11985 11551 12035 12040
= 11538 113
= 11537 1
+ 1 4542
+ 51 12044
* 12045 11603
+ 5 4505
+ 51 12047
* 12048 11977
= 12049 1
+ 11541 11728
+ 64 12051
+ 11603 12052
+ 4557 11730
+ 4533 12054
+ 11977 12055
= 12056 1
+ 11545 4535
+ 11542 12058
+ 11541 12059
+ 64 12060
+ 5 12061
+ 11567 11563
+ 11564 12063
+ 4557 12064
+ 4533 12065
+ 17 12066
= 12067 1
+ 5 12060
+ 64 12069
+ 17 12065
+ 4533 12071
= 12072 11579
= 12071 1
+ 5 12059
+ 11541 12075
+ 17 12064
+ 4557 12077
= 12078 11586
= 12077 1
+ 5 12058
+ 11542 12081
+ 17 12063
+ 11564 12083
= 12084 11593
+ 17 11600
+ 11567 25
= 12086 12087
spec 11169 11545 11170
spec 12088 4535 12089
refl 12082
law 12091
subst 12085 12081 11972 12090 12092
+ 17 11593
+ 11564 25
= 12094 12095
spec 11169 11542 11170
spec 12096 12058 12097
subst 12080 12082 11973 12093 12098
refl 12076
law 12100
subst 12079 12075 11973 12099 12101
+ 17 11586
+ 4557 25
= 12103 12104
spec 11169 11541 11170
spec 12105 12059 12106
subst 12074 12076 11974 12102 12107
refl 12070
law 12109
subst 12073 12069 11974 12108 12110
+ 17 11579
+ 4533 25
= 12112 12113
spec 11169 64 11170
spec 12114 12060 12115
subst 12068 12070 11975 12111 12116
+ 4535 12052
+ 5 12118
+ 11563 12055
+ 17 12120
= 12121 25
= 12120 1
+ 4535 12051
+ 64 12124
+ 11563 12054
+ 4533 12126
= 12127 11579
= 12126 1
+ 4535 11728
+ 11541 12130
+ 11563 11730
+ 4557 12132
= 12133 11586
= 12132 1
+ 4535 11545
+ 11542 12136
+ 11563 11567
+ 11564 12138
= 12139 11593
spec 11619 11545 11620
refl 12137
law 12142
subst 12140 12136 12058 12141 12143
+ 11563 11593
+ 11564 11617
= 12145 12146
+ 10740 8
+ 10740 1
+ 5 12149
= 12148 12150
all 12151
spec 34 4535 1310
spec 12152 11542 12153
spec 12147 11545 12154
subst 12135 12137 12059 12144 12155
refl 12131
law 12157
subst 12134 12130 12059 12156 12158
+ 11563 11586
+ 4557 11617
= 12160 12161
spec 12152 11541 12153
spec 12162 11728 12163
subst 12129 12131 12060 12159 12164
refl 12125
law 12166
subst 12128 12124 12060 12165 12167
+ 11563 11579
+ 4533 11617
= 12169 12170
spec 12152 64 12153
spec 12171 12051 12172
subst 12123 12125 12061 12168 12173
refl 12119
law 12175
subst 12122 12118 12061 12174 12176
+ 11977 1
+ 17 11617
= 12178 12179
spec 10817 4535 10818
spec 12180 12052 12181
subst 12057 12119 12062 12177 12182
subst 12057 12062 11975 12117 12183
* 51 11603
* 12044 11603
+ 12185 12186
* 51 11977
* 12047 11977
+ 12188 12189
= 12190 1
+ 11603 12186
+ 11977 12189
= 12193 12178
= 12189 1
+ 11541 11545
+ 11928 12196
+ 4557 11567
+ 11930 12198
= 12199 1
+ 11542 12196
+ 64 12201
+ 11564 12198
+ 4533 12203
= 12204 11579
+ 11564 11586
+ 4557 11593
= 12206 12207
+ 11660 1
+ 5 12209
= 11663 12210
all 12211
spec 34 11542 1310
spec 12212 11541 12213
spec 12208 11545 12214
refl 12202
law 12216
subst 12205 12201 12051 12215 12217
spec 11933 12196 11934
subst 12200 12202 12052 12218 12219
* 4542 11603
+ 11938 12221
* 5 11977
* 4505 11977
+ 12223 12224
= 12225 1
+ 11928 12221
+ 11930 12224
= 12228 11931
= 12224 1
* 4542 5
* 4542 4535
+ 12231 12232
* 4505 17
* 4505 11563
+ 12234 12235
= 12236 1
+ 11541 12232
+ 4557 12235
= 12239 11586
= 12235 1
* 112 4535
* 1 12242
* 127 11563
* 5 12244
= 12245 59
= 12244 1
* 592 112
* 2473 127
= 12249 11413
refl 12248
law 12251
subst 12250 592 4535 11949 12252
= 1 12249
* 2473 1
* 127 498
= 12255 12256
all 11431
spec 86 112 1310
spec 12258 17 12259
spec 12257 112 12260
subst 12254 12248 12242 12261 12252
subst 12247 12248 11783 12253 12262
subst 12247 11783 11544 11792 12263
refl 12243
law 12265
subst 12246 12242 11544 12264 12266
* 4505 1
* 5 1625
= 12268 12269
spec 85 112 11418
spec 12270 4535 12271
subst 12241 12243 11545 12267 12272
refl 12238
law 12274
subst 12240 12232 11545 12273 12275
+ 1 12235
= 12236 12277
= 12234 1
* 1 148
* 5 146
= 12281 59
spec 11947 5 11948
refl 12280
law 12284
subst 12282 148 11540 12283 12285
spec 12270 5 12271
subst 12279 12280 11541 12286 12287
refl 12233
law 12289
subst 12278 12231 11541 12288 12290
subst 12237 12238 12196 12276 12291
* 4505 25
+ 12234 12268
= 12293 12294
* 4507 8
* 4507 5
+ 12297 4508
= 12296 12298
all 12299
spec 74 4542 1310
spec 12300 5 12301
spec 12295 4535 12302
subst 12230 12233 12196 12292 12303
refl 12227
law 12305
subst 12229 12221 12196 12304 12306
+ 1 12224
= 12225 12308
refl 12222
law 12310
subst 12309 11938 11928 11943 12311
subst 12226 12227 12197 12307 12312
* 12047 1
+ 59 12268
= 12314 12315
spec 79 4542 10991
spec 12316 11603 12317
subst 12195 12222 12197 12313 12318
subst 12195 12197 12052 12220 12319
refl 12192
law 12321
subst 12194 12186 12052 12320 12322
+ 1 12189
= 12190 12324
= 12188 1
* 51 4535
+ 255 12327
* 51 11563
+ 6626 12329
= 12330 1
+ 5 12327
+ 17 12329
= 12333 25
spec 56 4535 1310
refl 12332
law 12336
subst 12334 12327 4535 12335 12337
+ 1 12329
= 12330 12339
spec 56 5 1310
refl 12328
law 12342
subst 12340 255 5 12341 12343
subst 12331 12332 11603 12338 12344
* 51 25
+ 6626 55
= 12346 12347
* 51 8
+ 255 55
= 12349 12350
all 12351
spec 74 51 1310
spec 12352 5 12353
spec 12348 4535 12354
subst 12326 12328 11603 12345 12355
refl 12187
law 12357
subst 12325 12185 11603 12356 12358
subst 12191 12192 12053 12323 12359
* 12048 1
+ 55 12314
= 12361 12362
spec 11082 12044 11083
spec 12363 11603 12364
subst 12050 12187 12053 12360 12365
subst 12050 12053 11975 12184 12366
* 12045 680
* 12048 11536
= 12369 12361
refl 12368
law 12371
subst 12370 680 11603 11953 12372
* 1 11536
= 11537 12374
= 893 1
+ 12044 51
+ 12047 51
= 12378 1
+ 51 4542
+ 1 12380
+ 5 476
+ 51 8
= 12382 12383
spec 34 1 1310
spec 33 51 12385
spec 12384 4542 12386
+ 4542 51
+ 1 12388
+ 4505 51
+ 5 12390
= 12391 8
+ 4505 1
+ 1 4505
= 12393 12394
spec 15 4542 1310
spec 12395 51 12396
refl 12389
law 12398
subst 12392 12388 12380 12397 12399
+ 12047 1
+ 5 12393
= 12401 12402
spec 22 4542 10860
spec 12403 51 12404
subst 12379 12389 12381 12400 12405
subst 12379 12381 12045 12387 12406
s 12044
= 1 12378
+ 12044 0
s 12410
+ 12047 0
s 12412
= 12413 193
add0 12044
law 12415
refl 12411
law 12417
subst 12414 12410 12044 12416 12418
addS 12044 0
law 12420
subst 12379 12411 12408 12419 12421
refl 12377
law 12423
subst 12409 12377 12408 12422 12424
= 893 193
= 796 1
* 11703 1
* 11060 5
= 12429 1
+ 55 498
+ 255 1322
= 12432 1
+ 1 498
+ 5 1322
= 12435 8
spec 11947 1 11948
refl 12434
law 12438
subst 12436 498 4542 12437 12439
+ 1 1322
= 12432 12441
refl 12431
law 12443
subst 12442 55 1 11471 12444
subst 12433 12434 12044 12440 12445
* 11060 1
+ 55 1625
= 12447 12448
spec 11082 112 11083
spec 12449 1 12450
subst 12430 12431 12044 12446 12451
= 796 64
refl 547
law 12454
subst 12453 238 11703 11921 12455
subst 12427 12428 12044 12452 12456
refl 679
law 12458
subst 12426 547 12044 12457 12459
subst 12376 12408 12377 12425 12460
subst 12376 12377 12045 12407 12461
refl 681
law 12463
subst 12375 679 12045 12462 12464
subst 12043 12368 12046 12373 12465
subst 12043 12046 11975 12367 12466
refl 682
law 12468
subst 12042 681 11975 12467 12469
subst 11539 11976 11551 12041 12470
subst 11539 11551 686 11971 12471
gen 12472
gen 12473
gen 12474
gen 12475
mp 691 11535 12476
intro 12477
imp 658 10277
all 12479
imp 12480 89
all 12481
imp 12482 89
imp 204 12483
all 12484
spec 12484 1 1310
spec 92 1 1310
mp 92 12486 12487
intro 12488
imp 546 10277
all 12490
imp 12491 89
all 12492
imp 12493 89
imp 234 12494
imp 12484 12495
all 12496
= 7 0
imp 12498 89
all 12499
imp 12500 89
imp 12501 669
all 12502
imp 12503 89
all 12504
imp 12505 89
imp 97 12506
ind 12484
* 6 112
s 12509
* 12510 1
* 276 0
s 12512
= 12511 12513
imp 12514 89
all 12515
imp 12516 89
imp 12501 12517
all 12518
spec 12504 0 1310
spec 181 1 1310
imp 97 186
imp 460 12522
imp 108 6738
imp 243 12524
all 12525
spec 125 193 1310
spec 12526 0 12527
spec 12523 1 12528
mp 12501 12529 1310
spec 97 1 1310
mp 97 12530 12531
mp 180 12521 12532
intro 12533
dne 12534
intro 12535
gen 12536
mp 12519 12520 12537
intro 12538
intro 12539
mp 12507 12508 12540
spec 9499 5 9500
mp 102 12542 9502
mp 234 12543 1310
mp 204 1310 12544
= 7 352
imp 12546 89
all 12547
imp 12548 89
* 8987 17
s 12550
= 10287 12551
imp 12552 89
all 12553
imp 12554 89
imp 12549 12555
all 12556
imp 12557 89
all 12558
imp 12559 89
* 619 5
= 12561 10490
imp 12562 89
all 12563
imp 12564 89
imp 12565 89
all 12566
= 113 112
imp 12568 89
all 12569
imp 12570 89
* 748 5
= 12572 10501
imp 12573 89
all 12574
imp 12575 89
imp 12576 89
all 12577
imp 12578 89
imp 10268 12579
imp 10438 12580
imp 8985 12581
imp 2303 12582
imp 8533 9035
imp 489 12584
all 12585
* 912 5
s 10526
= 12587 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
all 12593
imp 12594 89
imp 234 12595
imp 1731 12596
imp 12586 12597
imp 9031 12598
all 12599
= 476 753
imp 12601 89
all 12602
imp 12603 89
= 59 354
imp 12605 89
all 12606
imp 12607 89
imp 607 12608
imp 489 12609
all 12610
* 944 5
* 8227 1
s 12613
= 12612 12614
imp 12615 89
all 12616
imp 12617 89
imp 12618 89
all 12619
imp 12620 89
imp 234 12621
imp 248 12622
imp 12611 12623
imp 12604 12624
all 12625
all 12626
spec 635 112 1310
spec 12627 17 12628
spec 12600 17 12629
spec 12583 5 12630
mp 603 12631 1310
mp 614 12632 1310
spec 92 17 1310
mp 12571 12633 12634
mp 965 12635 1310
= 7 313
imp 12637 89
all 12638
imp 12639 89
* 10628 17
s 12641
= 10660 12642
imp 12643 89
all 12644
imp 12645 89
imp 12640 12646
all 12647
imp 12648 89
all 12649
imp 12650 89
= 7 390
imp 12652 89
all 12653
imp 12654 89
* 9252 1
* 9283 17
s 12657
= 12656 12658
imp 12659 89
all 12660
imp 12661 89
imp 12655 12662
all 12663
imp 12664 89
all 12665
imp 12666 89
* 127 12642
+ 12668 17
* 10628 12669
s 12670
= 10660 12671
imp 12672 89
all 12673
imp 12674 89
imp 12640 12675
all 12676
* 17 10490
+ 12678 1
spec 12665 12679 1310
* 944 1
= 12681 5
imp 12682 89
all 12683
imp 12684 89
s 10732
* 10336 12686
* 112 12686
+ 12688 5
* 8987 12689
s 12690
= 1 12671
* 10628 1
s 12693
* 127 12694
+ 12695 1
* 10628 12696
s 12697
* 10630 12694
= 12698 12699
* 9283 1
s 12701
* 5 12702
+ 12703 1
* 9283 12704
s 12705
* 9283 5
s 12707
* 12708 12702
= 12706 12709
all 12710
spec 646 8987 1310
spec 12711 112 12712
spec 12700 5 12713
refl 12691
law 12715
subst 12692 12691 12687 12714 12716
imp 2043 89
* 10630 12642
= 10660 12719
imp 12720 89
all 12721
imp 12722 89
* 9283 249
s 12724
= 12681 12725
imp 12726 89
all 12727
imp 12728 89
* 12725 5
= 12681 12730
imp 12731 89
all 12732
imp 12733 89
imp 12729 12734
= 10581 17
imp 12736 89
all 12737
imp 12738 89
= 10581 69
imp 12740 89
all 12741
imp 12742 89
imp 12739 12743
all 12744
* 193 251
s 12746
spec 509 12747 1310
spec 12745 10336 12748
spec 12735 12686 12749
= 7 249
imp 12751 89
all 12752
imp 12753 89
= 12656 12725
imp 12755 89
all 12756
imp 12757 89
imp 10657 12758
spec 12759 1 1310
spec 210 1 1310
spec 209 127 12761
spec 512 1 1310
spec 511 127 12763
mp 12640 12764 1310
mp 8378 12762 12765
mp 12718 12766 1310
mp 12754 12760 12767
mp 10664 12750 12768
mp 12723 1310 12769
intro 12770
* 9283 112
s 12772
* 12725 12773
= 12656 12774
imp 12775 89
all 12776
imp 12777 89
subst 1627 1 127 1310 2025
* 390 354
s 12780
* 12781 1
= 12782 5
imp 12783 89
all 12784
imp 12785 89
* 12686 10336
= 1 12719
* 10630 1
* 1 10630
= 12789 12790
spec 66 10336 1310
spec 12791 12686 12792
refl 12687
law 12794
subst 12788 12687 12787 12793 12795
* 8197 1
= 12797 12642
imp 12798 89
all 12799
imp 12800 89
= 12782 12773
imp 12802 89
all 12803
imp 12804 89
* 12773 5
= 12782 12806
imp 12807 89
all 12808
imp 12809 89
imp 12805 12810
* 1171 315
s 12812
* 12813 1
= 12814 17
imp 12815 89
all 12816
imp 12817 89
= 12814 69
imp 12819 89
all 12820
imp 12821 89
imp 12818 12822
all 12823
spec 509 8168 1310
spec 12824 12686 12825
spec 12811 10336 12826
* 8168 17
= 12828 12686
spec 12799 17 1310
mp 12829 12830 1310
intro 12831
mp 12801 12827 12832
subst 12786 12787 12687 12796 12833
subst 12778 127 1 12779 12834
mp 12723 1310 12835
intro 12836
mp 12718 12771 12837
intro 12838
dne 12839
subst 12685 12687 12691 12717 12840
intro 12841
gen 12842
mp 12677 12680 12843
intro 12844
mp 12667 1310 12845
intro 12846
gen 12847
mp 12564 1310 12848
intro 12849
dne 12850
mp 12651 1310 12851
intro 12852
gen 12853
mp 12567 12636 12854
intro 12855
dne 12856
mp 12560 1310 12857
intro 12858
gen 12859
mp 12482 12545 12860
intro 12861
dne 12862
intro 12863
intro 12864
gen 12865
mp 12497 12541 12866
mp 12485 12489 12867
intro 12868
intro 12869
gen 12870
gen 12871
mp 678 12478 12872
intro 12873
s 148
* 17 12875
+ 12876 5
* 112 12877
s 12878
= 12879 1
* 17 17
* 5 12881
* 1 12882
+ 4804 4533
+ 12883 12884
+ 51 12885
s 592
* 12887 12875
= 1 12888
= 12888 1
+ 51 4533
+ 51 4804
* 12891 12892
+ 51 4535
+ 51 11540
* 12894 12895
= 12896 1
+ 12883 4533
+ 12892 12898
* 5 11544
+ 12900 4535
+ 12895 12901
= 12902 1
+ 4804 12898
+ 51 12904
+ 11540 12901
+ 51 12906
= 12907 476
+ 12900 1
+ 11540 12909
+ 11540 1
+ 12900 12911
= 12910 12912
+ 4475 8
+ 4475 1
+ 5 12915
= 12914 12916
all 12917
spec 34 4804 1310
spec 12918 12883 12919
spec 12913 4533 12920
refl 12905
law 12922
subst 12908 12904 12885 12921 12923
+ 12895 1
+ 51 12911
= 12925 12926
+ 11078 1
= 12928 12383
all 12929
spec 23 51 1310
spec 12930 4804 12931
spec 12927 12898 12932
subst 12903 12905 12886 12924 12933
* 51 12892
* 4533 12892
+ 12935 12936
* 51 12895
* 4535 12895
+ 12938 12939
= 12940 1
+ 12892 12936
+ 12895 12939
= 12943 12925
= 12939 1
+ 4533 12883
+ 4535 1
+ 1 4535
= 12947 12948
spec 15 4533 1310
spec 12949 12883 12950
* 4533 4804
+ 11850 12952
* 4535 51
* 4535 11540
+ 12954 12955
= 12956 1
+ 4533 12952
+ 4535 12955
= 12959 12947
= 12955 1
* 1 12881
* 5 12962
* 5 11543
* 17 12964
= 12965 1
* 64 12881
spec 11858 12881 11859
* 59 12881
* 69 11543
* 1 11543
= 12970 12971
= 70 4804
spec 66 5 1310
spec 12973 1 12974
refl 12969
law 12976
subst 12972 59 64 12975 12977
= 1 12970
spec 4454 1 4455
spec 84 12881 12980
subst 12979 12969 12963 12981 12977
subst 12966 12969 12967 12978 12982
subst 12966 12967 12883 12968 12983
* 17 4804
* 5 12985
* 112 11540
* 17 12987
= 12988 70
= 12987 1
* 4804 17
* 11540 1
* 5 498
= 12992 12993
spec 85 17 11418
spec 12994 17 12995
* 70 17
* 148 112
= 12998 4542
spec 4543 1 4544
refl 12997
law 13001
subst 12999 70 4804 13000 13002
= 1 12998
spec 4441 1 4442
spec 4453 17 13005
subst 13004 12997 12985 13006 13002
subst 12990 12997 12991 13003 13007
subst 12990 12991 12962 12996 13008
refl 12986
law 13010
subst 12989 12985 12962 13009 13011
spec 4538 4804 4539
subst 12961 12986 12963 13012 13013
subst 12961 12963 12883 12984 13014
refl 12958
law 13016
subst 12960 12952 12883 13015 13017
+ 1 12955
= 12956 13019
spec 53 4533 1310
refl 12953
law 13022
subst 13020 11850 4533 13021 13023
subst 12957 12958 12946 13018 13024
* 4535 476
+ 12954 4536
= 13026 13027
* 11563 8
* 11563 5
+ 13030 11788
= 13029 13031
all 13032
spec 74 4533 1310
spec 13033 51 13034
spec 13028 4804 13035
subst 12945 12953 12946 13025 13036
subst 12945 12946 12898 12951 13037
refl 12942
law 13039
subst 12944 12936 12898 13038 13040
+ 1 12939
= 12940 13042
= 12938 1
* 51 51
* 51 4804
+ 13045 13046
* 51 11540
+ 13045 13048
= 13049 1
+ 51 13046
+ 51 13048
= 13052 476
spec 56 4804 1310
refl 13051
law 13055
subst 13053 13046 4804 13054 13056
+ 1 13048
= 13049 13058
spec 56 51 1310
refl 13047
law 13061
subst 13059 13045 51 13060 13062
subst 13050 13051 12892 13057 13063
* 51 476
+ 13045 55
= 13065 13066
spec 12352 51 12353
spec 13067 4804 13068
subst 13044 13047 12892 13064 13069
refl 12937
law 13071
subst 13043 12935 12892 13070 13072
subst 12941 12942 12899 13041 13073
* 12894 1
+ 55 4536
= 13075 13076
spec 11082 4533 11083
spec 13077 12892 13078
subst 12897 12937 12899 13074 13079
subst 12897 12899 12886 12934 13080
* 12891 637
* 12894 12875
= 13083 13075
= 12875 1
+ 4804 51
+ 1 11540
= 12911 13087
spec 15 4804 1310
spec 13088 51 13089
s 4804
+ 11540 51
= 1 13092
= 13092 1
+ 4804 0
s 13095
+ 11540 0
s 13097
= 13098 193
add0 4804
law 13100
refl 13096
law 13102
subst 13099 13095 4804 13101 13103
addS 4804 0
law 13105
subst 13094 13096 13091 13104 13106
refl 13086
law 13108
subst 13093 13086 13091 13107 13109
= 12875 193
refl 637
law 13112
subst 13111 70 4804 13000 13113
subst 13085 13091 13086 13110 13114
subst 13085 13086 12892 13090 13115
refl 13082
law 13117
subst 13084 637 12892 13116 13118
* 1 12875
= 12888 13120
= 12887 1
+ 4533 51
spec 12949 51 12950
s 4533
+ 4535 51
= 1 13126
= 13126 1
+ 4533 0
s 13129
+ 4535 0
s 13131
= 13132 193
add0 4533
law 13134
refl 13130
law 13136
subst 13133 13129 4533 13135 13137
addS 4533 0
law 13139
subst 13128 13130 13125 13138 13140
refl 13123
law 13142
subst 13127 13123 13125 13141 13143
= 12887 193
refl 642
law 13146
subst 13145 69 4533 4545 13147
subst 13122 13125 13123 13144 13148
subst 13122 13123 12891 13124 13149
refl 643
law 13151
subst 13121 642 12891 13150 13152
subst 12890 13082 12893 13119 13153
subst 12890 12893 12886 13081 13154
subst 12889 643 12886 13155 13152
+ 12885 51
+ 11540 4535
+ 12900 13158
+ 13159 51
= 13160 1
+ 51 12884
+ 12883 13162
+ 12900 476
+ 51 12909
= 13164 13165
* 17 11566
+ 13167 8
+ 13167 1
+ 5 13169
= 13168 13170
all 13171
spec 34 12883 1310
spec 13172 51 13173
spec 13166 12884 13174
+ 12884 51
+ 12883 13176
+ 13158 51
+ 12900 13178
= 13179 12909
= 13178 1
+ 4804 12891
+ 11540 476
= 13183 12926
spec 12918 51 12919
spec 13184 4533 13185
+ 4804 13123
+ 11540 13126
= 13188 12911
refl 13187
law 13190
subst 13189 13123 12891 13124 13191
+ 13158 1
+ 11540 12947
= 13193 13194
+ 4475 5
+ 13196 1
= 13197 12914
all 13198
spec 23 4804 1310
spec 13199 4533 13200
spec 13195 51 13201
subst 13181 13187 13182 13192 13202
subst 13181 13182 13162 13186 13203
refl 13177
law 13205
subst 13180 13176 13162 13204 13206
+ 13159 1
+ 12900 13193
= 13208 13209
+ 13167 5
+ 13211 1
= 13212 13168
all 13213
spec 23 12883 1310
spec 13214 12884 13215
spec 13210 51 13216
subst 13161 13177 13163 13207 13217
subst 13161 13163 12886 13175 13218
s 12885
= 1 13160
+ 12885 0
s 13222
+ 13159 0
s 13224
= 13225 193
add0 12885
law 13227
refl 13223
law 13229
subst 13226 13222 12885 13228 13230
addS 12885 0
law 13232
subst 13161 13223 13220 13231 13233
refl 13157
law 13235
subst 13221 13157 13220 13234 13236
= 12879 193
= 12878 1
* 1 4533
+ 13240 5
+ 1 13241
* 17 13242
* 5 4535
+ 13244 17
+ 5 13245
* 112 13246
= 13247 1
* 17 13241
+ 70 13249
* 112 13245
+ 148 13251
= 13252 1
+ 4804 13249
+ 11540 13251
= 13255 12911
= 13251 1
* 17 13240
+ 13258 69
* 112 13244
+ 13260 592
= 13261 1
+ 12883 69
+ 12900 592
= 13264 12909
refl 13263
law 13266
subst 13265 69 4533 4545 13267
+ 1 592
= 13261 13269
= 13260 1
* 17 4533
* 1 13272
* 5 12242
= 13274 59
= 12242 1
* 4533 17
spec 4538 17 4539
* 69 17
= 12248 4542
refl 13279
law 13281
subst 13280 69 4533 4545 13282
= 1 12248
spec 4789 17 4790
subst 13284 13279 13272 13285 13282
subst 13276 13279 13277 13283 13286
subst 13276 13277 12882 13278 13287
refl 13273
law 13289
subst 13275 13272 12882 13288 13290
* 4804 4533
spec 12994 4533 12995
* 70 4533
* 148 4535
= 13295 11542
refl 13294
law 13297
subst 13296 70 4804 13000 13298
= 1 13295
spec 4453 4533 13005
subst 13300 13294 13258 13301 13298
subst 13271 13294 13292 13299 13302
subst 13271 13292 13273 13293 13303
subst 13271 13273 12883 13291 13304
refl 13259
law 13306
subst 13270 13258 12883 13305 13307
subst 13262 13263 12898 13268 13308
+ 13244 1
* 112 13310
+ 13260 498
= 13311 13312
spec 11761 13240 11762
spec 13313 5 13314
subst 13257 13259 12898 13309 13315
refl 13254
law 13317
subst 13256 13249 12898 13316 13318
+ 1 13251
= 13252 13320
refl 13250
law 13322
subst 13321 70 4804 13000 13323
subst 13253 13254 12904 13319 13324
spec 11761 1 11762
spec 10927 13241 13326
subst 13248 13250 12904 13325 13327
subst 13248 12904 12885 12921 13328
= 12878 498
= 12877 1
+ 13241 1
+ 13245 5
= 13333 1
+ 13240 13
+ 13244 8
+ 5 13310
= 13336 13337
* 17 11563
+ 13339 8
+ 13339 1
+ 5 13341
= 13340 13342
all 13343
spec 34 13240 1310
spec 13344 1 13345
spec 13338 5 13346
+ 13240 8
+ 13244 18
= 13349 13310
refl 13348
law 13351
subst 13350 8 13 11127 13352
+ 13245 1
+ 13244 25
= 13354 13355
+ 13339 5
+ 13357 1
= 13358 13340
all 13359
spec 23 13240 1310
spec 13360 5 13361
spec 13356 1 13362
subst 13334 13348 13335 13353 13363
subst 13334 13335 13242 13347 13364
= 12877 13
= 12876 1
* 5 12892
* 17 12895
= 13369 1
+ 5 13240
spec 10246 13240 10247
* 5 4804
+ 10911 13373
* 17 11540
+ 10914 13375
= 13376 1
+ 5 13373
+ 17 13375
= 13379 25
= 13375 1
* 64 17
spec 11858 17 11859
* 59 17
* 69 112
= 13385 4542
refl 13384
law 13387
subst 13386 59 64 12975 13388
= 1 13385
spec 84 17 12980
subst 13390 13384 13373 13391 13388
subst 13381 13384 13382 13389 13392
subst 13381 13382 13240 13383 13393
refl 13378
law 13395
subst 13380 13373 13240 13394 13396
+ 1 13375
= 13376 13398
refl 13374
law 13400
subst 13399 10911 5 10937 13401
subst 13377 13378 13371 13397 13402
spec 10944 4804 10945
subst 13370 13374 13371 13403 13404
subst 13370 13371 13241 13372 13405
= 12876 70
refl 638
law 13408
subst 13407 637 12892 13116 13409
subst 13367 13368 13241 13406 13410
refl 639
law 13412
subst 13366 638 13241 13411 13413
subst 13331 13332 13242 13365 13414
refl 640
law 13416
subst 13330 639 13242 13415 13417
subst 13239 13243 12885 13329 13418
refl 641
law 13420
subst 13238 640 12885 13419 13421
subst 12880 13220 13157 13237 13422
subst 12880 13157 12886 13219 13423
subst 12880 12886 643 13156 13424
gen 13425
gen 13426
gen 13427
mp 647 12874 13428
intro 13429
* 7543 5
* 8168 1
s 13432
= 13431 13433
imp 13434 89
all 13435
imp 13436 89
imp 13437 89
all 13438
imp 13439 89
= 58 249
imp 13441 89
all 13442
spec 8984 193 1310
spec 480 1 1310
mp 480 13444 13445
imp 863 186
imp 8835 13447
spec 12526 17 12527
spec 13448 112 13449
+ 193 5
= 13451 17
spec 656 5 1310
+ 6 17
= 13454 1
+ 51 13
+ 168 5
= 1 13457
= 13457 1
+ 51 17
+ 13460 5
= 13461 1
+ 51 18
= 13463 476
refl 12383
law 13465
subst 13464 8 13 11127 13466
+ 13460 1
+ 51 25
= 13468 13469
spec 12930 5 12931
spec 13470 1 13471
subst 13462 12383 13456 13467 13472
= 13457 13
= 168 1
+ 5 51
spec 10246 51 10247
+ 17 51
= 1 13478
= 13478 1
+ 5 0
s 13481
+ 17 0
s 13483
= 13484 193
add0 5
law 13486
refl 13482
law 13488
subst 13485 13481 5 13487 13489
addS 5 0
law 13491
subst 13480 13482 6 13490 13492
refl 13476
law 13494
subst 13479 13476 6 13493 13495
subst 13475 13476 11078 13477 13496
refl 7
law 13498
subst 13474 6 11078 13497 13499
subst 13459 12928 13456 13473 13500
subst 13458 7 13456 13501 13499
+ 476 5
spec 12930 1 12931
spec 12929 5 13504
= 13454 42
= 6 1
+ 1 51
spec 15 1 1310
spec 14 51 13509
= 1 13476
= 13476 1
+ 1 0
s 13513
= 13482 193
add0 1
law 13516
refl 13514
law 13518
subst 13515 13513 1 13517 13519
addS 1 0
law 13521
subst 13512 13514 193 13520 13522
refl 13508
law 13524
subst 13511 13508 193 13523 13525
subst 13507 13508 476 13510 13526
refl 13451
law 13528
subst 13506 193 476 13527 13529
subst 13455 13503 13456 13505 13530
subst 13455 13456 7 13502 13531
subst 13455 7 17 1310 13532
mp 13452 13453 13533
intro 13534
mp 658 13450 13535
mp 1636 13536 1310
mp 10268 13446 13537
* 9134 5
s 12797
= 13539 13540
imp 13541 89
all 13542
imp 13543 89
imp 13544 89
all 13545
imp 13546 89
* 7543 1
* 7542 7542
* 7542 13549
s 13550
= 13548 13551
imp 13552 89
all 13553
= 476 7542
imp 13555 89
all 13556
imp 13557 89
spec 590 615 1310
spec 6492 249 6493
mp 6482 13560 6495
mp 9031 13561 1310
mp 13558 13559 13562
* 313 354
s 13564
* 13565 5
s 12782
= 13566 13567
imp 13568 89
all 13569
imp 13570 89
imp 13571 89
all 13572
imp 13573 89
* 352 17
* 352 9133
* 13575 13576
+ 13577 5
* 9134 13578
= 13579 13540
imp 13580 89
all 13581
imp 13582 89
* 238 7542
* 5880 13584
+ 13585 1
spec 13572 13586 1310
* 7543 13586
* 8168 13585
s 13589
= 13588 13590
spec 13581 13585 1310
= 13579 1
* 7543 13585
+ 13594 13548
* 9134 13577
+ 13596 13539
= 13597 1
+ 13594 13551
* 9133 9133
* 9133 13600
s 13601
+ 13596 13602
= 13603 1
* 747 13585
s 13605
+ 13594 13606
* 8106 13577
s 13608
+ 13596 13609
= 13610 1
+ 7543 747
* 13612 13585
s 13613
+ 9134 8106
* 13615 13577
s 13616
* 1 13577
s 13618
= 13617 13619
= 1 8197
= 8197 1
+ 238 168
* 13623 251
s 13624
+ 352 238
* 13626 753
s 13627
= 13628 1
+ 7542 747
s 13630
= 1 13615
+ 9134 1
+ 9133 1
s 13634
= 13633 13635
spec 11 7542 1310
spec 13636 747 13637
refl 13612
law 13639
subst 13632 13612 13631 13638 13640
= 13628 193
* 13626 1
+ 799 547
= 13643 13644
+ 313 5
* 13646 1
+ 6321 59
= 13647 13648
all 13649
spec 80 238 1310
spec 13650 168 13651
spec 13645 251 13652
refl 13625
law 13654
subst 13642 13624 13630 13653 13655
subst 13629 13631 13612 13641 13656
* 1 753
s 13658
= 8197 13659
+ 238 17
s 13661
= 1 13626
addS 238 17
law 13664
refl 13623
law 13666
subst 13663 13623 13662 13665 13667
= 313 193
+ 352 112
= 1 13670
refl 13661
law 13672
subst 13671 13661 127 1310 13673
refl 352
law 13675
subst 13669 127 13661 13674 13676
subst 11090 13662 13623 13668 13677
refl 8168
law 13679
subst 13660 352 13623 13678 13680
subst 13622 13625 13612 13657 13681
subst 13621 8168 13612 13682 13680
refl 13614
law 13684
subst 13620 13612 8168 13683 13685
+ 13594 13605
s 13687
+ 13596 13608
s 13689
= 13690 193
= 1 13616
* 13615 1
* 9134 1
* 8106 1
+ 13694 13695
= 13693 13696
+ 13565 5
* 13698 1
* 13565 1
+ 13700 59
= 13699 13701
all 13702
spec 80 7543 1310
spec 13703 747 13704
spec 13697 13585 13705
refl 13613
law 13707
subst 13692 13613 13687 13706 13708
refl 13688
law 13710
subst 13691 13687 13613 13709 13711
addS 13594 13605
law 13713
subst 13611 13688 13614 13712 13714
subst 13611 13614 13590 13686 13715
+ 13596 193
= 13603 13717
= 1 13608
= 13608 1
* 168 5880
* 251 13584
* 13721 13722
* 753 13576
* 1 13724
= 13725 13601
* 238 13575
= 1 13727
= 13727 1
* 238 290
* 352 7294
= 13731 799
refl 13730
law 13733
subst 13732 290 251 1310 13734
+ 13244 11540
+ 4533 13736
+ 5 13737
= 1 13731
= 13731 1
+ 5 4533
* 11703 13741
* 11060 11546
= 13743 1
+ 13741 13736
+ 11546 1
+ 17 12947
= 13746 13747
spec 10817 4533 10818
spec 13748 13736 13749
* 51 13741
* 112 13741
+ 13751 13752
* 51 11546
* 127 11546
+ 13754 13755
= 13756 1
+ 13741 13752
+ 11546 13755
= 13759 13746
= 13755 1
+ 11540 13244
+ 1 4475
= 12915 13763
spec 15 11540 1310
spec 13764 13244 13765
* 112 4533
+ 148 13767
* 127 4535
+ 146 13769
= 13770 1
+ 11540 13767
+ 4475 13769
= 13773 12915
= 13769 1
* 5 592
* 17 2473
= 13777 70
refl 13776
law 13779
subst 13778 592 4535 11949 13780
* 11540 17
* 4475 1
* 17 1625
= 13783 13784
spec 4454 112 4455
spec 13785 17 13786
* 148 17
* 146 112
= 13789 4542
refl 13788
law 13791
subst 13790 148 11540 12283 13792
= 1 13789
* 146 1
* 127 70
= 13795 13796
spec 12258 5 12259
spec 13797 17 13798
subst 13794 13788 13767 13799 13792
subst 13775 13788 13782 13793 13800
subst 13775 13782 13776 13787 13801
subst 13775 13776 13244 13781 13802
refl 13772
law 13804
subst 13774 13767 13244 13803 13805
+ 1 13769
= 13770 13807
refl 13768
law 13809
subst 13808 148 11540 12283 13810
subst 13771 13772 13762 13806 13811
* 127 25
+ 146 1625
= 13813 13814
* 249 8
+ 2304 2892
= 13816 13817
all 13818
spec 74 112 1310
spec 13819 5 13820
spec 13815 4533 13821
subst 13761 13768 13762 13812 13822
subst 13761 13762 13736 13766 13823
refl 13758
law 13825
subst 13760 13752 13736 13824 13826
+ 1 13755
= 13756 13828
= 13754 1
* 51 4533
+ 255 13831
+ 6626 12327
= 13833 1
+ 5 13831
+ 17 12327
= 13836 25
spec 56 4533 1310
refl 13835
law 13839
subst 13837 13831 4533 13838 13840
+ 1 12327
= 13833 13842
refl 13832
law 13844
subst 13843 255 5 12341 13845
subst 13834 13835 13741 13841 13846
spec 12348 4533 12354
subst 13830 13832 13741 13847 13848
refl 13753
law 13850
subst 13829 13751 13741 13849 13851
subst 13757 13758 13745 13827 13852
spec 12449 13741 12450
subst 13744 13753 13745 13853 13854
subst 13744 13745 13738 13750 13855
* 11703 290
* 11060 7294
= 13858 12447
= 7294 1
* 13460 5
* 11703 17
= 13862 1
+ 255 69
+ 6626 592
= 13865 1
+ 5 69
+ 17 592
= 13868 25
refl 13867
law 13870
subst 13869 69 4533 4545 13871
= 13865 13269
refl 13864
law 13874
subst 13873 255 5 12341 13875
subst 13866 13867 13741 13872 13876
= 12428 12431
spec 11082 17 11083
spec 13878 5 13879
subst 13863 13864 13741 13877 13880
= 7294 4804
= 238 1
spec 8650 51 8651
= 1 11903
= 11903 1
= 11908 193
add0 17
law 13888
refl 13484
law 13890
subst 13887 13483 17 13889 13891
addS 17 0
law 13893
subst 13886 13484 168 13892 13894
refl 13478
law 13896
subst 13885 13478 168 13895 13897
subst 13883 13478 13460 13884 13898
refl 290
law 13900
subst 13882 168 13460 13899 13901
subst 13860 13861 13741 13881 13902
refl 13857
law 13904
subst 13859 290 13741 13903 13905
* 1 7294
= 13731 13907
subst 13908 238 11703 11921 13734
subst 13740 13857 13742 13906 13909
subst 13740 13742 13738 13856 13910
subst 13739 13730 13738 13911 13734
+ 5 11540
* 13460 13913
+ 17 4475
* 11703 13915
= 13916 1
+ 4533 13244
+ 13913 13918
+ 4535 13339
+ 13915 13920
= 13921 1
+ 11540 13918
+ 5 13923
+ 4475 13920
+ 17 13925
= 13926 25
= 13925 1
+ 4533 13762
+ 4475 13339
+ 4535 13930
= 13931 12947
refl 13929
law 13933
subst 13932 13762 13736 13766 13934
+ 4475 12947
+ 4535 12915
= 13936 13937
+ 4477 8
+ 4477 1
+ 5 13940
= 13939 13941
all 13942
spec 34 11540 1310
spec 13943 4533 13944
spec 13938 13244 13945
subst 13928 13929 13737 13935 13946
refl 13924
law 13948
subst 13927 13923 13737 13947 13949
+ 13915 1
+ 17 12915
= 13951 13952
spec 10817 11540 10818
spec 13953 13918 13954
subst 13922 13924 13738 13950 13955
* 51 13913
* 17 13913
+ 13957 13958
* 51 13915
* 112 13915
+ 13960 13961
= 13962 1
+ 13913 13958
+ 13915 13961
= 13965 13951
= 13961 1
+ 69 13375
* 112 4475
+ 592 13969
= 13970 1
+ 4533 13375
+ 4535 13969
= 13973 12947
= 13969 1
* 4533 112
spec 4538 112 4539
* 592 127
= 13978 11413
refl 13385
law 13980
subst 13979 69 4533 4545 13981
= 1 13978
spec 4789 112 4790
subst 13983 13385 13375 13984 13981
subst 13975 13385 13976 13982 13985
subst 13975 13976 13244 13977 13986
refl 13972
law 13988
subst 13974 13375 13244 13987 13989
+ 1 13969
= 13970 13991
refl 13968
law 13993
subst 13992 69 4533 4545 13994
subst 13971 13972 13918 13990 13995
* 112 25
+ 592 498
= 13997 13998
spec 11761 5 11762
spec 13999 11540 14000
subst 13967 13968 13918 13996 14001
refl 13964
law 14003
subst 13966 13958 13918 14002 14004
+ 1 13961
= 13962 14006
= 13960 1
+ 255 13048
* 51 4475
+ 6626 14010
= 14011 1
+ 5 13048
+ 17 14010
= 14014 25
spec 56 11540 1310
refl 14013
law 14017
subst 14015 13048 11540 14016 14018
+ 1 14010
= 14011 14020
refl 14009
law 14022
subst 14021 255 5 12341 14023
subst 14012 14013 13913 14019 14024
spec 12348 11540 12354
subst 14008 14009 13913 14025 14026
refl 13959
law 14028
subst 14007 13957 13913 14027 14029
subst 13963 13964 13919 14005 14030
spec 13878 13913 13879
subst 13917 13959 13919 14031 14032
subst 13917 13919 13738 13956 14033
* 13460 5880
* 11703 13575
= 14036 12428
= 13575 1
* 11703 5
* 11060 17
= 14040 1
+ 255 148
+ 6626 146
= 14043 1
+ 5 148
+ 17 146
= 14046 25
refl 14045
law 14048
subst 14047 148 11540 12283 14049
+ 1 146
= 14043 14051
refl 14042
law 14053
subst 14052 255 5 12341 14054
subst 14044 14045 13913 14050 14055
spec 12449 5 12450
subst 14041 14042 13913 14056 14057
= 13575 4804
refl 5880
law 14060
subst 14059 238 11703 11921 14061
subst 14038 14039 13913 14058 14062
refl 14035
law 14064
subst 14037 5880 13913 14063 14065
* 1 13575
= 13727 14067
refl 13721
law 14069
subst 14068 168 13460 13899 14070
subst 13729 14035 13914 14066 14071
subst 13729 13914 13738 14034 14072
subst 13729 13738 13730 13912 14073
subst 13729 13730 7542 13735 14074
subst 13728 13721 7542 14075 14070
* 9133 1
= 14077 13601
= 1 13724
= 13724 1
* 251 238
* 14081 7542
* 753 352
* 14083 9133
* 1 9133
= 14084 14085
* 753 1
= 14087 13658
spec 66 251 1310
spec 14088 238 14089
refl 14082
law 14091
subst 14086 14081 7542 14090 14092
= 1 14084
* 14083 1
* 753 799
= 14095 14096
* 4650 1
* 354 59
= 14098 14099
all 14100
spec 86 251 1310
spec 14101 238 14102
spec 14097 7542 14103
subst 14094 14082 13722 14104 14092
subst 14080 14082 13549 14093 14105
refl 13722
law 14107
subst 14079 13722 13549 14106 14108
refl 13550
law 14110
subst 14078 13549 13722 14109 14111
subst 13726 7542 13721 14076 14112
* 13575 1
* 8106 14114
* 13727 14087
= 14115 14116
* 8152 59
* 354 1
* 796 14119
= 14118 14120
all 14121
* 6335 59
* 1101 70
= 14123 14124
all 14125
all 14126
spec 598 168 1310
spec 14127 251 14128
spec 14122 5880 14129
spec 14117 13584 14130
subst 13720 13723 13550 14113 14131
refl 13605
law 14133
subst 13719 13605 13550 14132 14134
refl 13599
law 14136
subst 13718 13550 13605 14135 14137
subst 13604 13607 13590 13716 14138
+ 13596 1
= 13597 14140
refl 13595
law 14142
subst 14141 13548 13551 1310 14143
subst 13598 13599 13590 14139 14144
+ 13577 1
* 9134 14146
+ 13596 13694
= 14147 14148
* 13565 8
+ 13566 13700
= 14150 14151
all 14152
spec 74 7543 1310
spec 14153 13585 14154
spec 14149 1 14155
subst 13593 13595 13590 14145 14156
mp 13591 13592 14157
intro 14158
mp 13583 13587 14159
intro 14160
mp 13574 1310 14161
intro 14162
gen 14163
mp 13554 13563 14164
intro 14165
dne 14166
mp 13547 1310 14167
intro 14168
gen 14169
mp 13443 13538 14170
intro 14171
dne 14172
mp 13440 1310 14173
intro 14174
gen 14175
mp 233 1310 14176
intro 14177
dne 14178
intro 14179
intro 14180
intro 14181
intro 14182
gen 14183
gen 14184
gen 14185
gen 14186
mp 636 13430 14187
intro 14188
* 2473 69
= 14190 1
* 112 83
* 112 69
* 127 14193
= 14194 1
* 112 11857
* 146 148
= 1 14197
spec 13797 70 13798
refl 594
law 14200
subst 14198 594 14196 14199 14201
= 14194 1625
= 14193 1
* 17 148
= 1 14205
= 14205 1
= 14205 70
refl 11857
law 14209
subst 14208 70 4804 13000 14210
subst 14207 13373 13240 13394 14211
subst 14206 11857 13240 14212 14210
* 17 64
= 13767 1
* 1 69
= 13776 59
refl 14216
law 14218
subst 14217 69 4533 4545 14219
* 4804 5
spec 12994 5 12995
* 70 5
= 13788 4804
refl 14223
law 14225
subst 14224 70 4804 13000 14226
= 1 13788
spec 4453 5 13005
subst 14228 14223 14214 14229 14226
subst 14215 14223 14221 14227 14230
subst 14215 14221 14216 14222 14231
subst 14215 14216 13240 14220 14232
= 14193 498
refl 83
law 14235
subst 14234 59 64 12975 14236
subst 14204 14214 13240 14233 14237
subst 14204 13240 11857 14213 14238
refl 14192
law 14240
subst 14203 83 11857 14239 14241
subst 14195 14196 594 14202 14242
spec 12257 59 12260
subst 14191 14192 594 14243 14244
gen 14245
gen 14246
gen 14247
gen 14248
mp 599 14189 14249
intro 14250
spec 581 1 1310
mp 489 14252 1310
* 17 12881
s 14254
= 1128 14255
imp 14256 89
all 14257
imp 14258 89
s 59
* 6 14260
= 14261 585
spec 14257 14260 1310
s 64
* 193 14264
* 1 1
* 1 14266
s 14267
= 14265 14268
subst 6475 5 193 1310 6477
* 6 5
s 14271
* 7787 14272
= 14273 1
+ 14266 14267
+ 14266 14275
+ 14266 14276
+ 1 14277
+ 1 14278
+ 1 14279
+ 51 14280
+ 51 14281
* 193 193
* 193 14283
s 14284
* 6 6
* 6 14286
s 14287
= 1 14288
= 14288 1
+ 14281 51
+ 583 584
+ 583 14292
+ 583 14293
+ 5 14294
+ 5 14295
+ 5 14296
+ 51 14297
+ 14298 51
= 14299 1
+ 14280 51
+ 51 14301
+ 14297 51
+ 51 14303
= 14304 476
= 14303 1
+ 51 14279
+ 1 14307
spec 12384 14279 12386
+ 14279 51
+ 1 14310
+ 14296 51
+ 5 14312
= 14313 8
= 14312 1
+ 51 14278
+ 1 14316
spec 12384 14278 12386
+ 14278 51
+ 1 14319
+ 14295 51
+ 5 14321
= 14322 8
= 14321 1
+ 51 14277
+ 1 14325
spec 12384 14277 12386
+ 14277 51
+ 1 14328
+ 14294 51
+ 5 14330
= 14331 8
= 14330 1
+ 51 14276
+ 14266 14334
+ 583 476
+ 583 1
+ 51 14337
= 14336 14338
+ 12881 8
+ 12881 1
+ 5 14341
= 14340 14342
all 14343
spec 34 14266 1310
spec 14344 51 14345
spec 14339 14276 14346
+ 14276 51
+ 14266 14348
+ 14293 51
+ 583 14350
= 14351 14337
= 14350 1
+ 51 14275
+ 14266 14354
spec 14339 14275 14346
+ 14275 51
+ 14266 14357
+ 14292 51
+ 583 14359
= 14360 14337
= 14359 1
+ 51 14267
+ 14266 14363
spec 14339 14267 14346
+ 14267 51
+ 14266 14366
+ 584 51
+ 583 14368
= 14369 14337
+ 584 1
+ 1 584
= 14371 14372
spec 15 14267 1310
spec 14373 51 14374
refl 14367
law 14376
subst 14370 14366 14363 14375 14377
+ 14292 1
+ 583 14371
= 14379 14380
+ 12881 5
+ 14382 1
= 14383 14340
all 14384
spec 23 14266 1310
spec 14385 14267 14386
spec 14381 51 14387
subst 14362 14367 14364 14378 14388
subst 14362 14364 14354 14365 14389
refl 14358
law 14391
subst 14361 14357 14354 14390 14392
+ 14293 1
+ 583 14379
= 14394 14395
spec 14385 14275 14386
spec 14396 51 14397
subst 14353 14358 14355 14393 14398
subst 14353 14355 14334 14356 14399
refl 14349
law 14401
subst 14352 14348 14334 14400 14402
+ 14294 1
+ 583 14394
= 14404 14405
spec 14385 14276 14386
spec 14406 51 14407
subst 14333 14349 14335 14403 14408
subst 14333 14335 14325 14347 14409
refl 14329
law 14411
subst 14332 14328 14325 14410 14412
+ 14295 1
+ 5 14404
= 14414 14415
spec 22 14277 10860
spec 14416 51 14417
subst 14324 14329 14326 14413 14418
subst 14324 14326 14316 14327 14419
refl 14320
law 14421
subst 14323 14319 14316 14420 14422
+ 14296 1
+ 5 14414
= 14424 14425
spec 22 14278 10860
spec 14426 51 14427
subst 14315 14320 14317 14423 14428
subst 14315 14317 14307 14318 14429
refl 14311
law 14431
subst 14314 14310 14307 14430 14432
+ 14297 1
+ 5 14424
= 14434 14435
spec 22 14279 10860
spec 14436 51 14437
subst 14306 14311 14308 14433 14438
subst 14306 14308 14281 14309 14439
refl 14302
law 14441
subst 14305 14301 14281 14440 14442
+ 14298 1
+ 51 14434
= 14444 14445
spec 12930 14280 12931
spec 14446 51 14447
subst 14300 14302 14282 14443 14448
s 14281
= 1 14299
+ 14281 0
s 14452
+ 14298 0
s 14454
= 14455 193
add0 14281
law 14457
refl 14453
law 14459
subst 14456 14452 14281 14458 14460
addS 14281 0
law 14462
subst 14300 14453 14450 14461 14463
refl 14291
law 14465
subst 14451 14291 14450 14464 14466
= 14288 193
= 14287 1
+ 1 14266
+ 1 14470
+ 51 14471
* 476 14472
+ 5 583
+ 5 14474
+ 51 14475
* 11078 14476
= 14477 1
+ 1 14276
+ 14472 14479
+ 5 14293
+ 14476 14481
= 14482 1
+ 14471 14479
+ 51 14484
+ 14475 14481
+ 51 14486
= 14487 476
= 14486 1
+ 14470 14479
+ 1 14490
+ 14474 14481
+ 5 14492
= 14493 8
= 14492 1
+ 14266 14479
+ 1 14496
+ 583 14481
+ 5 14498
= 14499 8
+ 583 8
+ 5 14337
= 14501 14502
spec 14344 1 14345
spec 14503 14276 14504
refl 14497
law 14506
subst 14500 14496 14278 14505 14507
+ 14474 1
= 14509 14502
spec 22 14266 10860
spec 14510 14479 14511
subst 14495 14497 14279 14508 14512
refl 14491
law 14514
subst 14494 14490 14279 14513 14515
+ 14475 1
+ 5 14509
= 14517 14518
spec 22 14470 10860
spec 14519 14479 14520
subst 14489 14491 14280 14516 14521
refl 14485
law 14523
subst 14488 14484 14280 14522 14524
+ 14476 1
+ 51 14517
= 14526 14527
spec 12930 14471 12931
spec 14528 14479 14529
subst 14483 14485 14281 14525 14530
* 51 14472
* 1 14472
+ 14532 14533
* 51 14476
* 5 14476
+ 14535 14536
= 14537 1
+ 14472 14533
+ 14476 14536
= 14540 14526
= 14536 1
* 1 14471
+ 52 14543
* 5 14475
+ 10911 14545
= 14546 1
+ 1 14543
+ 5 14545
= 14549 8
= 14545 1
* 1 14470
+ 14266 14552
* 5 14474
+ 583 14554
= 14555 14337
* 5 8
+ 583 59
= 14557 14558
spec 73 1 10965
spec 14559 14266 14560
refl 14553
law 14562
subst 14556 14552 14275 14561 14563
spec 14559 14470 14560
subst 14551 14553 14276 14564 14565
refl 14548
law 14567
subst 14550 14543 14276 14566 14568
+ 1 14545
= 14546 14570
refl 14544
law 14572
subst 14571 52 1 10973 14573
subst 14547 14548 14479 14569 14574
spec 10980 14471 10981
subst 14542 14544 14479 14575 14576
refl 14539
law 14578
subst 14541 14533 14479 14577 14579
+ 1 14536
= 14537 14581
= 14535 1
* 51 14471
+ 13045 14584
* 51 14475
+ 13045 14586
= 14587 1
+ 51 14584
+ 51 14586
= 14590 476
= 14586 1
* 51 14470
+ 55 14593
* 51 14474
+ 255 14595
= 14596 1
+ 1 14593
+ 5 14595
= 14599 8
= 14595 1
* 51 14266
+ 55 14602
* 51 583
+ 255 14604
= 14605 1
+ 1 14602
+ 5 14604
= 14608 8
spec 56 14266 1310
refl 14607
law 14611
subst 14609 14602 14266 14610 14612
+ 1 14604
= 14605 14614
refl 14603
law 14616
subst 14615 55 1 11471 14617
subst 14606 14607 14470 14613 14618
spec 12352 1 12353
spec 12351 14266 14620
subst 14601 14603 14470 14619 14621
refl 14598
law 14623
subst 14600 14593 14470 14622 14624
+ 1 14595
= 14596 14626
refl 14594
law 14628
subst 14627 55 1 11471 14629
subst 14597 14598 14471 14625 14630
spec 12351 14470 14620
subst 14592 14594 14471 14631 14632
refl 14589
law 14634
subst 14591 14584 14471 14633 14635
+ 1 14586
= 14587 14637
refl 14585
law 14639
subst 14638 13045 51 13060 14640
subst 14588 14589 14472 14636 14641
spec 13067 14471 13068
subst 14583 14585 14472 14642 14643
refl 14534
law 14645
subst 14582 14532 14472 14644 14646
subst 14538 14539 14480 14580 14647
spec 11082 1 11083
spec 11081 14472 14649
subst 14478 14534 14480 14648 14650
subst 14478 14480 14281 14531 14651
* 476 14283
* 11078 14286
= 14654 11079
= 14286 1
* 476 476
* 11078 11078
= 14658 1
+ 476 14470
spec 12929 14470 13504
* 1 476
+ 13065 14662
* 51 11078
* 5 11078
+ 14664 14665
= 14666 1
+ 476 14662
+ 11078 14665
= 14669 12928
= 14665 1
+ 52 14266
+ 10911 583
+ 1 583
= 14673 14674
refl 14672
law 14676
subst 14675 52 1 10973 14677
spec 10980 1 10981
subst 14671 14672 14470 14678 14679
refl 14668
law 14681
subst 14670 14662 14470 14680 14682
+ 1 14665
= 14666 14684
= 14664 1
+ 13045 255
= 14687 1
+ 51 55
+ 51 255
= 14690 476
refl 14689
law 14692
subst 14691 55 1 11471 14693
+ 1 255
= 14687 14695
refl 13066
law 14697
subst 14696 13045 51 13060 14698
subst 14688 14689 476 14694 14699
spec 13067 1 13068
subst 14686 13066 476 14700 14701
refl 14663
law 14703
subst 14685 13065 476 14702 14704
subst 14667 14668 14660 14683 14705
spec 11081 476 14649
subst 14659 14663 14660 14706 14707
subst 14659 14660 14472 14661 14708
* 476 193
* 11078 6
= 14711 11079
refl 14710
law 14713
subst 14712 193 476 13527 14714
* 1 6
= 14286 14716
refl 14283
law 14718
subst 14717 193 476 13527 14719
subst 14656 14710 14657 14715 14720
subst 14656 14657 14472 14709 14721
refl 14653
law 14723
subst 14655 14283 14472 14722 14724
* 1 14286
= 14287 14726
refl 14284
law 14728
subst 14727 193 476 13527 14729
subst 14469 14653 14473 14725 14730
subst 14469 14473 14281 14652 14731
refl 14285
law 14733
subst 14468 14284 14281 14732 14734
subst 14290 14450 14291 14467 14735
subst 14290 14291 14282 14449 14736
subst 14289 14285 14282 14737 14734
+ 51 476
+ 51 14470
* 14739 14740
+ 51 11078
+ 51 14474
* 14742 14743
= 14744 1
+ 1 14479
+ 51 14746
+ 14740 14747
+ 5 14481
+ 51 14749
+ 14743 14750
= 14751 1
+ 14470 14747
+ 51 14753
+ 14474 14750
+ 51 14755
= 14756 476
= 14755 1
+ 14266 14747
+ 1 14759
+ 583 14750
+ 5 14761
= 14762 8
= 14761 1
+ 14266 14746
+ 51 14765
+ 583 14749
+ 51 14767
= 14768 476
= 14767 1
spec 14503 14479 14504
subst 14770 14497 14279 14508 14771
refl 14766
law 14773
subst 14769 14765 14279 14772 14774
spec 14339 14746 14346
subst 14764 14766 14307 14775 14776
refl 14760
law 14778
subst 14763 14759 14307 14777 14779
spec 14510 14747 14511
subst 14758 14760 14308 14780 14781
subst 14758 14308 14281 14309 14782
refl 14754
law 14784
subst 14757 14753 14281 14783 14785
+ 14743 1
+ 51 14509
= 14787 14788
spec 12930 14470 12931
spec 14789 14747 14790
subst 14752 14754 14282 14786 14791
* 51 14740
* 476 14740
+ 14793 14794
* 51 14743
* 11078 14743
+ 14796 14797
= 14798 1
+ 14740 14794
+ 14743 14797
= 14801 14787
= 14797 1
+ 1 14275
+ 14740 14804
+ 5 14292
+ 14743 14806
= 14807 1
+ 14470 14804
+ 51 14809
+ 14474 14806
+ 51 14811
= 14812 476
= 14811 1
+ 14266 14804
+ 1 14815
+ 583 14806
+ 5 14817
= 14818 8
spec 14503 14275 14504
refl 14816
law 14821
subst 14819 14815 14479 14820 14822
spec 14510 14804 14511
subst 14814 14816 14746 14823 14824
refl 14810
law 14826
subst 14813 14809 14746 14825 14827
spec 14789 14804 14790
subst 14808 14810 14747 14828 14829
* 1 14740
+ 14793 14831
* 5 14743
+ 14796 14833
= 14834 1
+ 14740 14831
+ 14743 14833
= 14837 14787
= 14833 1
+ 52 14552
+ 10911 14554
= 14841 1
+ 1 14552
+ 5 14554
= 14844 8
refl 14843
law 14846
subst 14845 14552 14275 14561 14847
+ 1 14554
= 14841 14849
refl 14840
law 14851
subst 14850 52 1 10973 14852
subst 14842 14843 14804 14848 14853
spec 10980 14470 10981
subst 14839 14840 14804 14854 14855
refl 14836
law 14857
subst 14838 14831 14804 14856 14858
+ 1 14833
= 14834 14860
= 14796 1
+ 13045 14593
+ 13045 14595
= 14864 1
+ 51 14593
+ 51 14595
= 14867 476
refl 14866
law 14869
subst 14868 14593 14470 14622 14870
= 14864 14626
refl 14863
law 14873
subst 14872 13045 51 13060 14874
subst 14865 14866 14740 14871 14875
spec 13067 14470 13068
subst 14862 14863 14740 14876 14877
refl 14832
law 14879
subst 14861 14793 14740 14878 14880
subst 14835 14836 14805 14859 14881
spec 11081 14740 14649
subst 14803 14832 14805 14882 14883
subst 14803 14805 14747 14830 14884
refl 14800
law 14886
subst 14802 14794 14747 14885 14887
+ 1 14797
= 14798 14889
refl 14795
law 14891
subst 14890 14793 14740 14878 14892
subst 14799 14800 14748 14888 14893
* 14742 1
+ 55 11079
= 14895 14896
spec 11082 476 11083
spec 14897 14740 14898
subst 14745 14795 14748 14894 14899
subst 14745 14748 14282 14792 14900
* 193 1
s 14902
* 14739 14903
* 14742 14272
= 14905 14895
= 14272 1
+ 14470 51
+ 14474 51
= 14909 1
+ 51 14266
+ 1 14911
spec 12384 14266 12386
+ 14266 51
+ 1 14914
+ 583 51
+ 5 14916
= 14917 8
= 14337 14674
spec 15 14266 1310
spec 14919 51 14920
refl 14915
law 14922
subst 14918 14914 14911 14921 14923
spec 14510 51 14511
subst 14910 14915 14912 14924 14925
subst 14910 14912 14740 14913 14926
s 14470
= 1 14909
+ 14470 0
s 14930
+ 14474 0
s 14932
= 14933 193
add0 14470
law 14935
refl 14931
law 14937
subst 14934 14930 14470 14936 14938
addS 14470 0
law 14940
subst 14910 14931 14928 14939 14941
refl 14908
law 14943
subst 14929 14908 14928 14942 14944
= 14272 193
= 14271 1
* 476 1
* 11078 5
= 14949 1
+ 55 14266
+ 255 583
= 14952 14674
refl 14951
law 14954
subst 14953 55 1 11471 14955
spec 11081 1 14649
subst 14950 14951 14470 14956 14957
= 14271 64
refl 14902
law 14960
subst 14959 193 476 13527 14961
subst 14947 14948 14470 14958 14962
refl 14903
law 14964
subst 14946 14902 14470 14963 14965
subst 14907 14928 14908 14945 14966
subst 14907 14908 14740 14927 14967
refl 14904
law 14969
subst 14906 14903 14740 14968 14970
* 1 14272
= 14273 14972
s 193
= 7787 1
+ 476 51
+ 11078 51
= 14977 1
+ 51 13508
+ 51 13476
= 14980 476
refl 14979
law 14982
subst 14981 13508 476 13510 14983
spec 12929 51 13504
subst 14978 14979 14739 14984 14985
s 476
= 1 14977
+ 476 0
s 14989
+ 11078 0
s 14991
= 14992 193
add0 476
law 14994
refl 14990
law 14996
subst 14993 14989 476 14995 14997
addS 476 0
law 14999
subst 14978 14990 14987 14998 15000
refl 14976
law 15002
subst 14988 14976 14987 15001 15003
= 7787 193
refl 14974
law 15006
subst 15005 193 476 13527 15007
subst 14975 14987 14976 15004 15008
subst 14975 14976 14739 14986 15009
* 14974 14903
refl 15011
law 15012
subst 14973 14974 14739 15010 15013
subst 14274 14904 14741 14971 15014
subst 14274 14741 14282 14901 15015
subst 14274 14282 14285 14738 15016
subst 14269 193 5 14270 15017
mp 14262 14263 15018
intro 15019
mp 14259 1310 15020
intro 15021
gen 15022
mp 196 14253 15023
intro 15024
dne 15025
intro 15026
gen 15027
mp 591 14251 15028
intro 15029
spec 198 1 1310
spec 2279 1 2280
mp 489 15032 1310
subst 1627 1 0 1310 2025
mp 2277 15033 15034
intro 15035
mp 192 15031 15036
intro 15037
gen 15038
mp 582 15030 15039
intro 15040
imp 569 89
all 15042
= 9520 17
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 844 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
* 193 5
spec 559 15054 1310
spec 15053 17 15055
imp 852 89
all 15057
imp 15058 89
spec 15057 1 1310
imp 9527 852
* 616 1
+ 15062 5
= 15063 251
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 7259 15068
imp 15069 89
imp 15070 7268
all 15071
= 562 753
imp 15073 89
all 15074
imp 15075 89
imp 15076 89
imp 280 15077
imp 15078 89
= 753 282
imp 15080 89
all 15081
imp 15082 89
imp 15083 89
imp 280 15084
imp 15085 89
imp 15079 15086
all 15087
all 15088
spec 573 112 1310
spec 15089 17 15090
spec 15072 5 15091
spec 15061 1 15092
mp 569 15093 1310
mp 289 15060 15094
intro 15095
mp 15059 1310 15096
intro 15097
gen 15098
mp 15043 15056 15099
intro 15100
dne 15101
gen 15102
gen 15103
gen 15104
mp 580 15041 15105
intro 15106
mp 568 1310 9666
intro 15108
dne 15109
mp 280 1310 15110
mp 566 1310 1310
intro 15112
intro 15113
mp 568 1310 15114
intro 15115
dne 15116
spec 699 1 1310
= 1 9679
subst 15119 562 127 1310 9687
subst 5867 562 282 9688 15120
mp 283 15118 15121
intro 15122
mp 701 1310 15123
intro 15124
gen 15125
mp 565 15117 15126
intro 15127
dne 15128
mp 286 15111 15129
intro 15130
intro 15131
gen 15132
gen 15133
gen 15134
gen 15135
mp 574 15107 15136
intro 15137
= 548 168
imp 15139 89
all 15140
imp 15141 89
imp 15142 89
imp 546 15143
imp 15144 89
imp 15145 89
all 15146
imp 15147 89
imp 558 15148
all 15149
= 7 168
imp 15151 89
all 15152
imp 15153 89
+ 1128 5
= 15155 0
imp 15156 89
all 15157
imp 15158 89
imp 15159 89
imp 15154 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
ind 558
+ 58 0
= 15167 0
imp 15168 89
all 15169
imp 15170 89
imp 15171 89
imp 480 15172
imp 15173 89
spec 15163 0 1310
mp 480 1310 13445
* 193 0
+ 15177 0
= 15178 0
spec 15169 0 1310
* 6 0
+ 15181 0
= 15182 1
mul0 193
law 15184
add0 15177
law 15186
subst 15183 15177 0 15185 15187
mp 15179 15180 15188
intro 15189
mp 15171 15176 15190
intro 15191
mp 15174 15175 15192
intro 15193
mp 15165 15166 15194
+ 799 5
= 15196 238
imp 15197 89
all 15198
imp 15199 89
imp 15200 89
imp 12549 15201
imp 15202 89
imp 15203 89
all 15204
imp 15205 89
mp 552 1310 1310
intro 15207
intro 15208
mp 554 1310 15209
intro 15210
dne 15211
+ 6321 5
= 15213 352
imp 15214 89
all 15215
imp 15216 89
imp 15217 89
imp 12640 15218
imp 15219 89
imp 15220 89
all 15221
imp 15222 89
= 6 238
imp 15224 89
= 7482 352
imp 15226 89
all 15227
imp 15228 89
+ 799 168
= 15230 238
imp 15231 89
all 15232
imp 15233 89
imp 15234 89
imp 15229 15235
imp 15236 89
spec 15221 6 1310
imp 13475 89
= 7487 5
imp 15240 89
all 15241
imp 15242 89
imp 15239 15243
imp 6738 15244
spec 210 6 1310
spec 15245 238 15246
mp 8856 15247 1310
mp 15225 15248 1310
mp 15229 1310 15249
+ 547 6
= 15251 168
spec 15232 1 1310
+ 796 168
= 15254 1
s 548
s 9709
= 15257 193
refl 15256
law 15259
subst 15258 548 17 1310 15260
addS 547 5
law 15262
subst 15255 15256 168 15261 15263
mp 15252 15253 15264
intro 15265
mp 15234 15250 15266
intro 15267
mp 15237 15238 15268
intro 15269
mp 15223 1310 15270
intro 15271
+ 799 0
= 15273 238
imp 15274 89
all 15275
imp 15276 89
imp 15277 89
imp 6486 15278
imp 15279 89
spec 15221 0 1310
spec 480 112 1310
mp 6486 1310 15282
* 238 193
+ 15284 0
= 15285 168
spec 15275 193 1310
+ 10144 0
= 15288 1
+ 547 238
= 9985 1
+ 64 1
+ 64 168
= 15292 15293
= 1 352
= 1 168
refl 6
law 15297
subst 15296 6 238 1310 15298
refl 238
law 15300
subst 15295 238 6 15299 15301
+ 58 6
refl 15303
law 15304
subst 15294 6 238 15302 15305
subst 15291 15251 168 15264 15306
mulS 238 1
law 15308
add0 15284
law 15310
subst 15289 15284 15290 15309 15311
subst 15289 15290 168 15307 15312
mp 15286 15287 15313
intro 15314
mp 15277 15283 15315
intro 15316
mp 15280 15281 15317
intro 15318
mp 15223 1310 15319
intro 15320
mp 15225 15272 15321
intro 15322
dne 15323
mp 15223 1310 15324
intro 15325
gen 15326
mp 551 15212 15327
intro 15328
dne 15329
intro 15330
mp 554 1310 9875
intro 15332
dne 15333
mp 546 15331 15334
mp 15206 1310 15335
intro 15336
gen 15337
mp 557 1310 15338
intro 15339
dne 15340
intro 15341
gen 15342
mp 15150 15195 15343
gen 15344
mp 560 15138 15345
intro 15346
= 8 238
imp 15348 89
all 15349
imp 15350 89
imp 15351 528
imp 489 15352
all 15353
imp 15354 532
imp 15355 89
imp 15356 89
imp 489 15357
imp 15358 89
imp 15359 89
all 15360
imp 15361 89
imp 540 15362
all 15363
imp 216 89
all 15365
imp 15366 89
imp 15367 528
imp 489 15368
all 15369
imp 15370 200
imp 15371 89
imp 15372 89
imp 489 15373
imp 15374 89
imp 15375 89
all 15376
imp 15377 89
ind 540
= 59 168
imp 15380 89
all 15381
imp 15382 89
imp 15367 15383
imp 489 15384
all 15385
imp 102 89
imp 15386 15387
imp 15388 89
imp 15389 89
imp 480 15390
imp 15391 89
spec 15376 193 1310
= 476 0
imp 15394 89
all 15395
imp 15396 89
spec 181 0 1310
imp 108 489
imp 485 15399
all 15400
spec 125 51 1310
spec 15401 1 15402
spec 15400 0 15403
mp 489 15404 1310
mp 15367 15405 1310
mp 15397 15398 15406
intro 15407
dne 15408
intro 15409
intro 15410
gen 15411
mp 15386 1310 15412
mp 102 15413 9502
intro 15414
mp 15389 15176 15415
intro 15416
mp 15392 15393 15417
intro 15418
mp 15378 15379 15419
= 8 352
imp 15421 89
all 15422
imp 15423 89
imp 15424 528
imp 489 15425
all 15426
imp 863 89
imp 15427 15428
imp 15429 89
imp 15430 89
imp 489 15431
imp 15432 89
imp 15433 89
all 15434
imp 15435 89
* 5 168
= 476 15437
imp 15438 89
all 15439
imp 15440 89
* 17 238
= 59 15442
imp 15443 89
all 15444
imp 15445 89
imp 15351 15446
imp 489 15447
all 15448
= 113 15437
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 15449 15454
imp 15455 89
imp 15456 89
imp 15441 15457
imp 15458 89
spec 15434 14716 1310
= 476 168
imp 15461 89
all 15462
imp 15463 89
spec 496 1 1310
spec 495 6 15465
mp 489 15466 1310
spec 480 5 1310
mp 15464 15467 15468
mp 15441 1310 15469
imp 15296 89
= 70 112
imp 15472 89
all 15473
imp 15474 89
= 70 148
imp 15476 89
all 15477
imp 15478 89
imp 15475 15479
spec 509 1 1310
spec 508 5 15481
spec 15480 168 15482
imp 607 651
imp 489 15484
spec 15485 1 1310
mp 489 15486 1310
spec 511 17 12763
spec 209 168 12761
mp 15351 15489 1310
mp 15471 15490 1310
mp 546 15488 15491
mp 524 15487 15492
mp 528 15483 15493
mp 15446 1310 15494
intro 15495
= 64 15437
spec 15444 5 1310
= 4804 15442
subst 1627 1 168 1310 2025
* 1 238
= 547 15501
spec 66 168 1310
spec 15502 5 15503
subst 15499 168 1 15500 15504
mp 15497 15498 15505
intro 15506
mp 15446 1310 15507
intro 15508
mp 15471 15496 15509
intro 15510
dne 15511
intro 15512
intro 15513
gen 15514
mp 15449 1310 15515
= 8 15437
imp 15517 89
all 15518
imp 15519 89
spec 8642 1 8643
spec 10387 14716 15521
mp 121 15522 1310
spec 519 1 1310
spec 518 6 15524
mp 15464 15525 15468
mp 15520 15523 15526
mp 15453 15516 15527
intro 15528
mp 15456 15470 15529
intro 15530
mp 15459 15460 15531
intro 15532
intro 15533
mp 121 1310 1310
intro 15535
intro 15536
mp 533 1310 15537
intro 15538
dne 15539
mp 121 15534 15540
intro 15541
mp 531 1310 1310
intro 15543
intro 15544
mp 533 1310 15545
intro 15546
dne 15547
mp 531 15542 15548
intro 15549
mp 534 1310 1310
intro 15551
intro 15552
mp 536 1310 15553
intro 15554
dne 15555
mp 534 15550 15556
intro 15557
mp 536 1310 8813
intro 15559
dne 15560
mp 489 15558 15561
intro 15562
mp 537 15563 1310
mp 15436 1310 15564
intro 15565
gen 15566
mp 539 1310 15567
intro 15568
dne 15569
intro 15570
gen 15571
mp 15364 15420 15572
gen 15573
mp 542 15347 15574
intro 15575
+ 10914 1
= 15577 69
imp 15578 89
all 15579
imp 15580 89
= 25 10914
imp 15582 89
all 15583
imp 15584 89
= 113 11748
imp 15586 89
all 15587
imp 15588 89
+ 11748 1
= 15590 5
imp 15591 89
all 15592
imp 15593 89
imp 15594 121
imp 15589 15595
spec 10388 10911 10389
spec 15596 59 15597
= 5 10911
imp 6134 121
spec 110 5 1310
spec 15600 10911 15601
= 1 10914
refl 10911
law 15604
subst 15603 10911 5 10937 15605
mp 15599 15602 15606
mp 15585 15598 15607
= 15590 148
imp 15609 89
all 15610
imp 15611 89
imp 489 15612
imp 12571 15613
= 147 1322
imp 15615 89
all 15616
imp 15617 89
imp 108 15618
imp 10438 15619
all 15620
= 8370 112
imp 15622 89
all 15623
imp 15624 89
+ 2193 1
= 15626 148
imp 15627 89
all 15628
imp 15629 89
imp 108 15630
imp 15625 15631
all 15632
all 15633
spec 157 5 1310
spec 15634 5 15635
spec 15621 51 15636
spec 15614 1 15637
mp 8848 15638 8850
mp 489 15639 1310
mp 15581 15608 15640
intro 15641
gen 15642
gen 15643
mp 520 15576 15644
intro 15645
+ 13478 1
= 15647 13476
imp 15648 89
all 15649
imp 15650 89
= 11628 18
imp 15652 89
all 15653
imp 15654 89
imp 15655 10385
all 15656
spec 166 5 1310
spec 15657 1 15658
spec 164 51 15659
= 169 13476
imp 15661 89
all 15662
imp 15663 89
= 15647 168
imp 15665 89
all 15666
imp 15667 89
+ 11903 1
= 15669 238
imp 15670 89
all 15671
imp 15672 89
= 15669 5
imp 15674 89
all 15675
imp 15676 89
imp 6738 15677
imp 15673 15678
+ 11091 1
= 15680 17
imp 15681 89
all 15682
imp 15683 89
= 15680 5
imp 15685 89
all 15686
imp 15687 89
imp 108 15688
imp 15684 15689
all 15690
spec 125 13476 1310
spec 15691 6 15692
spec 15679 13508 15693
= 13476 6
imp 13480 15677
spec 110 13476 1310
spec 15696 6 15697
subst 15296 6 11078 13497 15298
subst 13480 11078 6 15699 13477
mp 15695 15698 15700
mp 15668 15694 15701
= 7 13476
imp 15703 89
all 15704
imp 15705 89
= 239 168
imp 15707 89
all 15708
imp 15709 89
imp 186 6738
imp 15710 15711
spec 6751 193 6752
spec 15712 13508 15713
mp 173 15714 1310
= 193 13508
imp 13507 186
spec 110 193 1310
spec 15717 13508 15718
subst 13511 13508 476 13510 13525
subst 13507 476 13508 15720 13527
mp 15716 15719 15721
mp 15706 15715 15722
mp 15664 15702 15723
mp 15651 15660 15724
intro 15725
gen 15726
gen 15727
mp 513 15646 15728
intro 15729
= 1625 592
imp 15731 89
all 15732
imp 15733 89
* 112 64
= 15735 69
spec 15732 64 1310
* 127 4533
= 15738 1
* 498 5
* 1322 17
= 15741 4804
refl 15740
law 15743
subst 15742 498 17 1310 15744
= 1 15741
spec 12258 1 12259
spec 4440 5 15747
subst 15746 15740 15735 15748 15744
subst 15739 15740 69 15745 15749
mp 15736 15737 15750
intro 15751
mp 15734 1310 15752
intro 15753
gen 15754
mp 501 1310 15755
intro 15756
dne 15757
intro 15758
gen 15759
gen 15760
gen 15761
mp 510 15730 15762
intro 15763
+ 13045 1
= 15765 69
imp 15766 89
all 15767
imp 15768 89
= 476 13045
imp 15770 89
all 15771
imp 15772 89
= 15765 5
imp 15774 89
all 15775
imp 15776 89
imp 15777 489
imp 15773 15778
spec 15401 13045 15402
spec 15779 59 15780
= 51 13045
= 51 1
imp 15783 489
spec 110 51 1310
spec 15784 13045 15785
= 1 13045
refl 13045
law 15788
subst 15787 13045 51 13060 15789
mp 15782 15786 15790
mp 15773 15781 15791
= 15765 148
imp 15793 89
all 15794
imp 15795 89
imp 489 15796
imp 728 15797
= 10449 1322
imp 15799 89
all 15800
imp 15801 89
imp 108 15802
imp 603 15803
all 15804
spec 10464 5 10465
spec 15805 51 15806
spec 15798 1 15807
mp 485 15808 1310
mp 489 15809 1310
mp 15769 15792 15810
intro 15811
intro 15812
gen 15813
gen 15814
mp 497 15764 15815
intro 15816
imp 97 480
spec 175 0 1310
spec 15818 1 15819
mp 97 15820 12531
gen 15821
mp 481 15817 15822
intro 15823
= 51 262
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 260 15829
imp 15830 89
= 51 282
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 280 15836
imp 15837 89
= 51 301
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 299 15843
imp 15844 89
imp 15838 15845
imp 460 15846
all 15847
all 15848
imp 15831 89
imp 15849 15850
imp 15851 89
imp 15852 89
imp 15831 15853
imp 15854 89
imp 15855 89
all 15856
imp 15857 89
spec 473 51 1310
s 13045
= 254 15860
imp 15861 89
all 15862
imp 15863 89
* 1 15860
+ 15865 51
= 51 15866
imp 15867 89
all 15868
imp 15869 89
imp 15870 89
imp 15864 15871
imp 15872 89
* 168 51
s 15874
= 7 15875
imp 15876 89
all 15877
imp 15878 89
* 1 15875
+ 15880 5
= 51 15881
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 15879 15886
imp 15887 89
* 293 51
s 15889
= 292 15890
imp 15891 89
all 15892
imp 15893 89
* 1 15890
+ 15895 290
= 51 15896
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 15894 15901
imp 15902 89
imp 15888 15903
imp 460 15904
all 15905
all 15906
imp 15873 89
imp 15907 15908
imp 15909 89
imp 15910 89
imp 15873 15911
imp 15912 89
spec 15856 51 1310
+ 253 0
= 15915 15860
spec 15862 0 1310
= 15915 1
+ 51 51
= 1 15860
= 15860 1
= 1 15919
= 15919 1
+ 51 0
s 15924
= 15925 193
add0 51
law 15927
refl 15925
law 15929
subst 15926 15924 51 15928 15930
addS 51 0
law 15932
subst 15923 15925 253 15931 15933
refl 15919
law 15935
subst 15922 15919 253 15934 15936
= 15860 193
refl 15860
law 15939
subst 15938 13045 51 13060 15940
subst 15921 253 15919 15937 15941
subst 15920 15860 15919 15942 15940
+ 15919 0
add0 15919
law 15945
= 15915 13513
refl 15915
law 15948
subst 15947 253 15919 15937 15949
subst 15918 15944 15919 15946 15950
subst 15918 15919 15860 15943 15951
mp 15916 15917 15952
intro 15953
mp 15864 1310 15954
* 0 15860
+ 15956 51
= 51 15957
spec 15868 0 1310
= 1 15957
= 15957 1
+ 0 51
spec 3 51 1310
= 15957 13508
= 15956 1
* 0 15919
spec 49 15919 1310
= 15956 48
refl 15956
law 15969
subst 15968 15860 15919 15942 15970
subst 15965 15966 0 15967 15971
refl 15957
law 15973
subst 15964 15956 0 15972 15974
subst 15961 15962 51 15963 15975
subst 15960 15957 51 15976 15974
mp 15958 15959 15977
intro 15978
mp 15870 15955 15979
intro 15980
mp 15873 1310 15981
mp 15907 1310 8912
mp 15873 15983 15981
intro 15984
mp 15910 15982 15985
intro 15986
mp 15913 15914 15987
intro 15988
mp 15858 15859 15989
intro 15990
mp 475 15824 15991
intro 15992
mp 186 1310 10225
intro 15994
dne 15995
intro 15996
gen 15997
gen 15998
mp 456 15993 15999
intro 16000
mp 244 1310 1310
intro 16002
intro 16003
mp 446 1310 16004
intro 16005
dne 16006
mp 243 16007 1310
intro 16008
intro 16009
gen 16010
gen 16011
gen 16012
mp 452 16001 16013
intro 16014
imp 1627 89
spec 209 5 12761
imp 532 524
spec 206 5 1310
spec 16018 1 16019
mp 200 16020 1310
mp 204 16017 16021
spec 15600 1 15601
subst 1627 1 5 1310 2025
mp 104 16023 16024
mp 108 1310 16025
intro 16026
mp 16016 16022 16027
intro 16028
gen 16029
gen 16030
mp 237 16015 16031
intro 16032
imp 117 89
= 221 220
* 112 193
= 220 16036
= 17 112
imp 16037 16038
imp 1636 16039
= 16036 221
= 112 5
imp 16041 16042
imp 10385 16043
all 16044
spec 226 5 1310
spec 16045 17 16046
spec 16040 1 16047
imp 15428 607
spec 206 17 1310
spec 16049 5 16050
mp 16034 16051 1310
mp 248 16048 16052
* 112 6
= 1 16054
refl 220
law 16056
subst 16055 220 221 1310 16057
mp 16035 16053 16058
subst 6475 5 17 16059 6477
mp 37 1310 16060
intro 16061
= 16036 220
imp 16063 6333
imp 132 16064
* 127 193
= 16066 221
= 127 5
imp 16067 16068
imp 8639 16069
all 16070
spec 226 17 1310
spec 16071 5 16072
spec 16065 1 16073
mp 117 16074 1310
mp 222 16075 1310
mp 37 1310 16076
intro 16077
mp 16034 16062 16078
intro 16079
dne 16080
intro 16081
gen 16082
gen 16083
gen 16084
mp 230 16033 16085
intro 16086
= 14716 0
= 127 128
= 1 11097
refl 11907
law 16091
subst 16090 11907 112 11911 16092
subst 16089 0 1 15034 16093
subst 6334 113 17 1310 16094
intro 16095
= 15292 0
= 11579 0
imp 16098 191
spec 218 64 1310
spec 16099 1 16100
+ 4533 5
= 16102 1
= 1 15437
mulS 1 5
law 16105
refl 14716
law 16107
subst 16104 14716 15292 16106 16108
subst 16103 14716 0 1310 16109
mp 16097 16101 16110
mp 191 16096 16111
intro 16112
+ 16054 14716
+ 16054 0
= 16114 16115
+ 1 15437
= 16117 13513
= 15437 0
imp 16118 16119
+ 1 15442
= 16121 13
= 15442 5
imp 16122 16123
all 16124
spec 46 14716 1310
spec 16125 0 16126
spec 16120 16054 16127
* 127 168
+ 16129 15437
= 16130 1
* 113 6
* 8453 168
= 16133 1
* 17 6
* 112 168
= 16136 1
+ 16129 0
= 1 16138
add0 16054
law 16140
refl 16115
law 16142
subst 16139 16115 16054 16141 16143
= 1 16129
refl 16054
law 16146
subst 16145 16054 16135 1310 16147
subst 16137 16054 16115 16144 16148
* 1 168
= 16133 16150
refl 16132
law 16152
subst 16151 113 17 1310 16153
subst 16134 16135 16115 16149 16154
+ 11540 112
+ 64 16156
+ 1 16157
= 1 16133
* 8649 11078
+ 5 127
* 16161 13460
= 16162 1
+ 1 64
+ 16164 16156
+ 13741 1
+ 5 11579
= 16166 16167
spec 22 64 10860
spec 16168 16156 16169
* 1 11078
* 112 11078
+ 16171 16172
* 5 13460
* 127 13460
+ 16174 16175
= 16176 1
+ 16164 16172
+ 13741 16175
= 16179 16166
= 16175 1
+ 112 11540
spec 11316 11540 11317
+ 11748 148
* 127 51
+ 16185 146
= 16186 1
+ 112 148
+ 127 146
= 16189 128
refl 16188
law 16191
subst 16190 148 11540 12283 16192
= 16186 14051
spec 53 112 1310
refl 16184
law 16196
subst 16194 11748 112 16195 16197
subst 16187 16188 16182 16193 16198
* 127 476
+ 16185 1625
= 16200 16201
spec 13819 51 13820
spec 16202 5 16203
subst 16181 16184 16182 16199 16204
subst 16181 16182 16156 16183 16205
refl 16178
law 16207
subst 16180 16172 16156 16206 16208
+ 1 16175
= 16176 16210
= 16174 1
+ 52 64
+ 10911 4533
+ 1 4533
= 16214 16215
refl 16213
law 16217
subst 16216 52 1 10973 16218
spec 10980 5 10981
subst 16212 16213 16164 16219 16220
refl 16173
law 16222
subst 16211 16171 16164 16221 16223
subst 16177 16178 16165 16209 16224
* 16161 1
+ 59 1625
= 16226 16227
spec 79 112 10991
spec 16228 11078 16229
subst 16163 16173 16165 16225 16230
subst 16163 16165 16158 16170 16231
* 8649 6
* 16161 168
= 16234 16226
refl 16233
law 16236
subst 16235 6 11078 13497 16237
spec 11316 1 11317
subst 16151 113 8649 16239 16153
subst 16134 16233 16160 16238 16240
subst 16134 16160 16158 16232 16241
subst 16159 16132 16158 16242 16153
+ 16156 16164
+ 4475 127
+ 16245 13741
= 16246 1
+ 64 112
+ 1 16248
+ 11540 16249
+ 4533 127
+ 5 16251
+ 4475 16252
= 16253 1
+ 11540 16248
+ 1 16255
+ 4475 16251
+ 5 16257
= 16258 8
+ 4475 11579
+ 4533 12915
= 16260 16261
spec 13943 64 13944
spec 16262 112 16263
refl 16256
law 16265
subst 16259 16255 16157 16264 16266
spec 13943 1 13944
spec 12917 16248 16268
subst 16254 16256 16158 16267 16269
+ 112 16164
+ 11540 16271
+ 127 13741
+ 4475 16273
= 16274 12915
= 16273 1
+ 112 64
+ 1 16277
+ 127 4533
+ 5 16279
= 16280 8
spec 11316 64 11317
refl 16278
law 16283
subst 16281 16277 16248 16282 16284
spec 11338 64 11339
subst 16276 16278 16249 16285 16286
refl 16272
law 16288
subst 16275 16271 16249 16287 16289
+ 16245 1
+ 4475 128
= 16291 16292
+ 4477 5
+ 16294 1
= 16295 13939
all 16296
spec 23 11540 1310
spec 16297 112 16298
spec 16293 16164 16299
subst 16247 16272 16250 16290 16300
subst 16247 16250 16158 16270 16301
+ 16156 14716
+ 16245 15437
= 16304 16291
= 15437 1
= 15437 59
subst 16307 6 11078 13497 16108
subst 16306 16171 16164 16221 16308
refl 16303
law 16310
subst 16305 14716 16164 16309 16311
= 16130 16117
= 16129 1
= 16129 1625
subst 16315 6 11078 13497 16147
subst 16314 16172 16156 16206 16316
refl 16114
law 16318
subst 16313 16054 16156 16317 16319
subst 16131 16303 16244 16312 16320
subst 16131 16244 16158 16302 16321
subst 16131 16158 16132 16243 16322
subst 16131 16132 16115 16155 16323
mp 16116 16128 16324
mp 16088 16113 16325
mp 6333 1310 16326
intro 16327
gen 16328
mp 116 1310 16329
intro 16330
dne 16331
intro 16332
intro 16333
gen 16334
gen 16335
gen 16336
mp 227 16087 16337
intro 16338
+ 5 193
= 16340 0
= 193 0
imp 16341 16342
imp 217 16343
all 16344
= 13513 0
= 0 0
imp 16346 16347
ind 217
refl 0
law 16350
intro 16351
mp 16348 16349 16352
= 9 0
nz 8
law 16355
s 18
= 16357 1
+ 17 6
= 1 16359
addS 5 1
law 16361
refl 16340
law 16363
subst 16360 16340 9 16362 16364
subst 16358 16340 0 1310 16365
mp 16354 16356 16366
intro 16367
dne 16368
intro 16369
intro 16370
gen 16371
mp 16345 16353 16372
gen 16373
mp 219 16339 16374
intro 16375
spec 6751 1 6752
spec 12525 5 16377
spec 7768 1 7769
mp 108 16379 1310
mp 187 16380 1310
mp 186 16378 16381
mp 204 16382 1310
mp 8893 8894 16383
intro 16384
dne 16385
intro 16386
intro 16387
gen 16388
gen 16389
mp 215 16376 16390
intro 16391
mp 192 15031 1310
spec 1629 1 1310
+ 352 5
= 16395 1
= 1 133
refl 135
law 16398
subst 16397 135 17 1310 16399
subst 6337 17 135 16400 6345
= 16395 128
+ 51 8649
+ 112 193
+ 127 6
= 1 16405
= 16405 1
+ 112 476
+ 127 11078
= 16409 1
+ 51 113
+ 51 8453
= 16412 476
refl 16411
law 16414
subst 16413 113 8649 16239 16415
+ 127 476
+ 51 128
= 16417 16418
spec 11328 51 11329
spec 16419 1 16420
subst 16410 16411 16403 16416 16421
= 16405 128
refl 16404
law 16424
subst 16423 193 476 13527 16425
subst 16407 16408 16403 16422 16426
subst 16406 16404 16403 16427 16425
+ 11703 1
+ 11060 5
= 16430 1
+ 11060 1
= 16432 16418
spec 12930 112 12931
spec 16433 1 16434
subst 16431 16411 16403 16416 16435
= 16395 13
refl 239
law 16438
subst 16437 238 11703 11921 16439
subst 16396 16429 16403 16436 16440
subst 16396 16403 16404 16428 16441
subst 16402 193 5 14270 16442
subst 16396 135 17 16401 16443
mp 240 16394 16444
intro 16445
mp 1631 1310 16446
intro 16447
gen 16448
mp 196 16393 16449
intro 16450
dne 16451
mp 243 1310 16452
intro 16453
= 112 113
= 1 11907
refl 13483
law 16457
subst 16456 13483 17 13889 16458
subst 16455 0 1 15034 16459
subst 7035 25 5 1310 16460
mp 37 1310 16461
intro 16462
dne 16463
mp 243 1310 16464
intro 16465
mp 192 16454 16466
intro 16467
dne 16468
mp 243 1310 16469
intro 16470
gen 16471
mp 107 1310 16472
intro 16473
dne 16474
intro 16475
intro 16476
gen 16477
gen 16478
mp 211 16392 16479
intro 16480
= 8 168
imp 16482 89
all 16483
imp 16484 89
imp 453 16485
all 16486
imp 206 16487
all 16488
imp 97 89
imp 16490 15367
all 16491
ind 206
mp 97 1310 12531
intro 16494
dne 16495
intro 16496
gen 16497
mp 16492 16493 16498
= 25 238
imp 16500 89
all 16501
imp 16502 89
spec 175 1 1310
spec 174 17 16504
spec 16049 1 1310
= 353 6
imp 16507 89
all 16508
imp 16509 89
imp 863 16510
spec 175 17 1310
spec 16511 1 16512
mp 121 16513 1310
subst 6748 193 5 14270 16514
mp 243 1310 16515
intro 16516
mp 532 16506 16517
mp 524 16505 16518
subst 15424 193 5 14270 16519
mp 16503 1310 16520
intro 16521
gen 16522
mp 196 16393 16523
intro 16524
dne 16525
mp 16485 1310 16526
intro 16527
spec 97 6 1310
subst 15351 0 1 15034 16529
mp 16485 1310 16530
intro 16531
mp 192 16528 16532
intro 16533
dne 16534
intro 16535
gen 16536
intro 16537
gen 16538
mp 16489 16499 16539
mp 207 16481 16540
intro 16541
imp 16342 89
= 6 193
imp 16544 89
all 16545
imp 16546 89
imp 16543 16547
imp 198 16548
all 16549
imp 16347 89
= 0 193
imp 16552 89
all 16553
imp 16554 89
imp 16551 16555
ind 198
mp 16347 1310 16351
intro 16558
dne 16559
intro 16560
mp 16556 16557 16561
= 193 193
spec 16545 1 1310
refl 193
law 16565
mp 16563 16564 16566
intro 16567
intro 16568
intro 16569
gen 16570
mp 16550 16562 16571
mp 199 16542 16572
intro 16573
mp 186 16378 1310
spec 110 1 1310
spec 109 5 16576
subst 6475 5 1 1310 6477
mp 1627 16577 16578
mp 204 16575 16579
mp 8893 8894 16580
intro 16581
intro 16582
gen 16583
gen 16584
mp 190 16574 16585
intro 16586
nz 1
law 16588
= 16340 13481
+ 1 6
= 16591 13513
= 6 0
imp 16592 16593
+ 1 168
= 16595 13
= 168 5
imp 16596 16597
all 16598
spec 46 193 1310
spec 16599 0 16600
spec 16594 5 16601
= 16359 1
= 1 13483
refl 13481
law 16605
subst 16604 13481 5 13487 16606
subst 13459 5 13481 16607 1310
+ 17 11078
= 16609 1
+ 17 476
= 16611 13469
spec 11169 51 11170
spec 16612 1 16613
subst 16610 12383 13456 13467 16614
= 16359 25
subst 16616 193 476 13527 16364
subst 16603 12382 13456 16615 16617
subst 16603 13456 7 13502 16618
subst 16603 7 13481 16608 16619
mp 16590 16602 16620
mp 16342 16589 16621
mp 89 1310 16622
intro 16623
gen 16624
mp 179 1310 16625
intro 16626
dne 16627
intro 16628
gen 16629
mp 182 16587 16630
intro 16631
spec 15708 1 1310
+ 238 5
= 16634 193
= 1 135
refl 25
law 16637
subst 16636 25 5 1310 16638
subst 6475 5 25 16639 6477
= 16634 1
+ 51 42
s 25
s 135
= 1 16644
= 16644 1
+ 42 51
+ 5 112
+ 16648 51
= 16649 1
+ 1 13460
spec 12384 17 12386
+ 1 13478
+ 5 11903
= 16654 8
refl 16653
law 16656
subst 16655 13478 13460 13884 16657
+ 16648 1
= 16659 11167
spec 22 17 10860
spec 16660 51 16661
subst 16650 16653 16651 16658 16662
subst 16650 16651 16642 16652 16663
s 42
= 1 16649
+ 42 0
s 16667
+ 16648 0
s 16669
= 16670 193
add0 42
law 16672
refl 16668
law 16674
subst 16671 16667 42 16673 16675
addS 42 0
law 16677
subst 16650 16668 16665 16676 16678
refl 16647
law 16680
subst 16666 16647 16665 16679 16681
= 16644 193
spec 8650 1 8651
refl 16643
law 16685
subst 16683 25 42 16684 16686
subst 16646 16665 16647 16682 16687
subst 16646 16647 16642 16664 16688
subst 16645 16643 16642 16689 16686
+ 11703 5
= 16691 1
+ 51 135
= 16693 476
refl 13469
law 16695
subst 16694 25 42 16684 16696
= 16429 16411
spec 12930 17 12931
spec 16698 1 16699
subst 16692 13469 16642 16697 16700
= 16634 13
refl 169
law 16703
subst 16702 168 13460 13899 16704
subst 16641 13468 16642 16701 16705
subst 16641 16642 16643 16690 16706
subst 16635 25 5 16640 16707
mp 170 16633 16708
intro 16709
mp 15710 1310 16710
intro 16711
gen 16712
mp 107 1310 16713
intro 16714
dne 16715
intro 16716
gen 16717
gen 16718
mp 176 16632 16719
intro 16720
spec 130 1 1310
+ 113 5
= 16723 18
= 11628 113
= 8453 112
imp 16725 16726
= 8322 8
= 8321 5
imp 16728 16729
all 16730
spec 40 113 1310
spec 16731 17 16732
spec 16727 5 16733
+ 8453 17
= 16735 1
+ 1 16648
+ 133 5
= 1 16738
= 16738 1
+ 17 127
+ 16741 5
= 16742 1
+ 5 8649
spec 32 112 11185
+ 17 8453
= 16746 25
refl 11167
law 16748
subst 16747 113 8649 16239 16749
+ 16741 1
+ 17 128
= 16751 16752
spec 10817 112 10818
spec 16753 1 16754
subst 16743 11167 16744 16750 16755
subst 16743 16744 16737 16745 16756
= 16738 13
spec 11316 5 11317
refl 159
law 16760
subst 16758 135 16648 16759 16761
subst 16740 16659 16737 16757 16762
subst 16739 159 16737 16763 16761
+ 8649 5
+ 16161 17
= 16766 1
+ 1 135
+ 5 133
= 16769 8
refl 16768
law 16771
subst 16770 135 16648 16759 16772
+ 16161 1
= 16774 11337
spec 22 112 10860
spec 16775 5 16776
subst 16767 16768 16737 16773 16777
= 16735 42
refl 16723
law 16780
subst 16779 113 8649 16239 16781
subst 16736 16765 16737 16778 16782
subst 16736 16737 159 16764 16783
subst 16736 159 18 1310 16784
mp 16724 16734 16785
mp 114 16722 16786
intro 16787
mp 132 1310 16788
intro 16789
gen 16790
mp 162 1310 16791
intro 16792
dne 16793
intro 16794
gen 16795
gen 16796
gen 16797
mp 167 16721 16798
intro 16799
+ 2286 1
= 16801 146
imp 16802 89
all 16803
imp 16804 89
* 251 127
+ 16806 1
= 16807 2286
imp 16808 89
all 16809
imp 16810 89
+ 11540 1625
+ 2286 16812
= 16813 146
spec 16809 16812 1310
+ 4475 64
+ 16806 16816
= 16817 4542
= 1 1926
refl 710
law 16820
subst 16819 710 127 1310 16821
subst 5818 127 710 16822 5931
* 1926 5
+ 4475 16824
+ 16806 16825
* 1926 1
= 16826 16827
= 1 8453
refl 113
law 16830
subst 16829 113 17 1310 16831
subst 6337 17 113 16832 6345
= 16826 1
+ 11540 4477
+ 1321 16835
+ 64 16836
* 710 113
* 1926 8453
= 1 16839
= 16839 1
+ 5 249
* 16842 8649
+ 17 251
* 16844 16161
= 16845 1
+ 64 11540
+ 1321 4477
+ 16847 16848
+ 4533 4475
* 127 251
+ 10760 16851
+ 16850 16852
= 16853 1
+ 11540 16848
+ 64 16855
+ 4475 16852
+ 4533 16857
= 16858 11579
+ 4475 10787
+ 10760 12915
= 16860 16861
spec 13943 1321 13944
spec 16862 4477 16863
refl 16856
law 16865
subst 16859 16855 16836 16864 16866
+ 16850 1
= 16868 16261
spec 11694 11540 11695
spec 16869 16848 16870
subst 16854 16856 16837 16867 16871
* 5 8649
* 249 8649
+ 16873 16874
* 17 16161
* 251 16161
+ 16876 16877
= 16878 1
+ 16847 16874
+ 16850 16877
= 16881 16868
= 16877 1
+ 2892 2286
+ 4424 16806
= 16885 1
+ 1321 2286
+ 10760 16806
= 16888 10787
spec 11401 112 11402
refl 16887
law 16891
subst 16889 2286 4477 16890 16892
+ 1 16806
= 16885 16894
refl 16884
law 16896
subst 16895 2892 1321 11403 16897
subst 16886 16887 16848 16893 16898
* 251 8
+ 4424 4898
= 16900 16901
* 753 8
* 753 5
+ 16904 14087
= 16903 16905
all 16906
spec 74 249 1310
spec 16907 1 16908
spec 16902 112 16909
subst 16883 16884 16848 16899 16910
refl 16880
law 16912
subst 16882 16874 16848 16911 16913
+ 1 16877
= 16878 16915
= 16876 1
+ 59 11540
+ 69 4475
= 16919 13763
refl 16918
law 16921
subst 16920 59 64 12975 16922
spec 10928 1 10929
spec 72 112 16924
subst 16917 16918 16847 16923 16925
refl 16875
law 16927
subst 16916 16873 16847 16926 16928
subst 16879 16880 16849 16914 16929
* 16844 1
+ 70 4898
= 16931 16932
* 135 1
+ 498 59
= 16934 16935
all 16936
spec 80 5 1310
spec 16937 249 16938
spec 16933 8649 16939
subst 16846 16875 16849 16930 16940
subst 16846 16849 16837 16872 16941
* 16842 113
* 16844 8453
= 16944 16931
refl 16943
law 16946
subst 16945 113 8649 16239 16947
* 1 8453
= 16839 16949
spec 11022 5 11023
refl 16838
law 16952
subst 16950 710 16842 16951 16953
subst 16841 16943 16843 16948 16954
subst 16841 16843 16837 16942 16955
subst 16840 16838 16837 16956 16953
+ 1321 11540
+ 64 16958
+ 4477 16959
+ 10760 4475
+ 4533 16961
+ 16851 16962
= 16963 1
+ 4477 16958
+ 64 16965
+ 16851 16961
+ 4533 16967
= 16968 11579
= 16967 1
+ 4477 11540
+ 1321 16971
+ 16851 4475
+ 10760 16973
= 16974 10787
+ 16851 1
+ 1 16851
= 16976 16977
spec 15 4477 1310
spec 16978 11540 16979
refl 16972
law 16981
subst 16975 16971 16835 16980 16982
+ 16851 10787
+ 10760 16976
= 16984 16985
* 249 753
+ 16987 8
+ 16987 1
+ 5 16989
= 16988 16990
all 16991
spec 34 4477 1310
spec 16992 1321 16993
spec 16986 11540 16994
subst 16970 16972 16836 16983 16995
refl 16966
law 16997
subst 16969 16965 16836 16996 16998
+ 16851 11579
+ 4533 16976
= 17000 17001
spec 16992 64 16993
spec 17002 16958 17003
subst 16964 16966 16837 16999 17004
* 710 1
+ 11540 17006
+ 4477 17007
+ 16851 16825
= 17009 16976
= 16825 1
+ 64 1321
+ 11540 17012
+ 4533 10760
+ 4475 17014
= 17015 1
+ 11540 1321
+ 64 17017
+ 4475 10760
+ 4533 17019
= 17020 11579
spec 13764 1321 13765
refl 17018
law 17023
subst 17021 17017 16958 17022 17024
spec 16262 1321 16263
subst 17016 17018 16959 17025 17026
= 16825 12915
= 16824 1
* 16842 1
* 16844 5
= 17031 1
+ 59 2892
+ 69 4424
= 17034 1
+ 64 2892
+ 4533 4424
= 17037 11579
refl 17036
law 17039
subst 17038 2892 1321 11403 17040
= 17034 11407
refl 17033
law 17043
subst 17042 59 64 12975 17044
subst 17035 17036 17012 17041 17045
spec 16933 1 16939
subst 17032 17033 17012 17046 17047
= 16824 64
refl 17006
law 17050
subst 17049 710 16842 16951 17051
subst 17029 17030 17012 17048 17052
refl 17007
law 17054
subst 17028 17006 17012 17053 17055
subst 17011 17013 16959 17027 17056
refl 17008
law 17058
subst 17010 17007 16959 17057 17059
+ 1 16825
= 16826 17061
+ 2286 17007
refl 17063
law 17064
subst 17062 2286 4477 16890 17065
subst 16834 17008 16960 17060 17066
subst 16834 16960 16837 17005 17067
subst 16834 16837 16838 16957 17068
subst 16828 113 17 16833 17069
subst 16818 710 127 16823 17070
mp 16814 16815 17071
intro 17072
mp 16811 1310 17073
intro 17074
gen 17075
mp 116 1310 17076
intro 17077
dne 17078
mp 16805 1310 17079
intro 17080
gen 17081
mp 131 1310 17082
intro 17083
dne 17084
intro 17085
intro 17086
gen 17087
gen 17088
gen 17089
gen 17090
mp 158 16800 17091
intro 17092
+ 250 1
= 17094 133
imp 17095 89
all 17096
imp 17097 89
+ 251 127
+ 17099 1
= 17100 250
imp 17101 89
all 17102
imp 17103 89
+ 250 8
= 17105 133
spec 17102 8 1310
+ 17099 18
= 17108 8649
+ 1926 1
= 17108 17110
= 17108 1
+ 112 249
+ 5 17113
+ 1 17114
+ 710 113
+ 1926 8453
= 1 17117
= 17117 1
+ 16842 8649
+ 16844 16161
= 17121 1
+ 1 17113
+ 5 17123
spec 32 17113 11185
+ 249 8649
+ 5 17126
+ 251 16161
+ 17 17128
= 17129 25
= 17128 1
+ 1 250
+ 5 17099
= 17133 8
spec 11022 112 11023
refl 17132
law 17136
subst 17134 250 17113 17135 17137
+ 251 8
+ 5 1179
= 17139 17140
+ 753 8
+ 5 1864
= 17142 17143
all 17144
spec 34 249 1310
spec 17145 1 17146
spec 17141 112 17147
subst 17131 17132 17123 17138 17148
refl 17127
law 17150
subst 17130 17126 17123 17149 17151
+ 16844 1
+ 17 1179
= 17153 17154
spec 10817 249 10818
spec 17155 8649 17156
subst 17122 17127 17124 17152 17157
subst 17122 17124 17115 17125 17158
+ 16842 113
+ 16844 8453
= 17161 17153
refl 17160
law 17163
subst 17162 113 8649 16239 17164
+ 1 8453
= 17117 17166
refl 17116
law 17168
subst 17167 710 16842 16951 17169
subst 17119 17160 17120 17165 17170
subst 17119 17120 17115 17159 17171
subst 17118 17116 17115 17172 17169
+ 17113 13
+ 127 251
+ 17175 10869
= 17176 1
+ 1 16842
+ 112 17178
+ 5 16844
+ 127 17180
= 17181 1
+ 112 16842
+ 1 17183
+ 127 16844
+ 5 17185
= 17186 8
+ 127 25
= 17188 16752
spec 11328 5 11329
spec 17189 249 17190
refl 17184
law 17192
subst 17187 17183 17114 17191 17193
spec 11338 16842 11339
subst 17182 17184 17115 17194 17195
+ 249 13
+ 112 17197
+ 251 10869
+ 127 17199
= 17200 128
= 17199 1
+ 1 710
+ 5 1926
= 17204 8
refl 17203
law 17206
subst 17205 710 16842 16951 17207
spec 17141 5 17147
subst 17202 17203 17178 17208 17209
refl 17198
law 17211
subst 17201 17197 17178 17210 17212
+ 17175 1
+ 127 1179
= 17214 17215
+ 710 1
= 17217 11325
all 17218
spec 23 112 1310
spec 17219 249 17220
spec 17216 13 17221
subst 17177 17198 17179 17213 17222
subst 17177 17179 17115 17196 17223
+ 17113 8
+ 17175 18
= 17226 17214
refl 17225
law 17228
subst 17227 8 13 11127 17229
+ 1 18
= 17108 17231
refl 17105
law 17233
subst 17232 250 17113 17135 17234
subst 17112 17225 17174 17230 17235
subst 17112 17174 17115 17224 17236
subst 17112 17115 17116 17173 17237
subst 17111 113 17 16833 17238
subst 17109 710 127 16823 17239
mp 17106 17107 17240
intro 17241
mp 17104 1310 17242
intro 17243
gen 17244
mp 116 1310 17245
intro 17246
dne 17247
mp 17098 1310 17248
intro 17249
gen 17250
mp 131 1310 17251
intro 17252
dne 17253
intro 17254
intro 17255
gen 17256
gen 17257
gen 17258
gen 17259
mp 145 17093 17260
intro 17261
= 11336 17
spec 15623 8 1310
+ 249 18
= 17265 1
= 17265 13
= 1 8321
subst 17268 8453 112 1310 8460
subst 2043 112 8453 17269 2143
+ 1 16161
+ 8321 5
= 1 17272
= 17272 1
+ 8646 5
= 17275 1
+ 5 5908
spec 32 127 11185
+ 17 710
= 17279 25
spec 11092 1 11093
refl 11337
law 17282
subst 17280 128 5908 17281 17283
+ 8646 1
+ 17 8370
= 17285 17286
spec 10817 127 10818
spec 17287 1 17288
subst 17276 11337 17277 17284 17289
subst 17276 17277 17271 17278 17290
= 17272 13
spec 11092 5 11093
refl 11628
law 17294
subst 17292 8453 16161 17293 17295
subst 17274 16774 17271 17291 17296
subst 17273 11628 17271 17297 17295
+ 127 13
+ 249 10869
= 17300 1
+ 5 8321
= 17302 8
refl 17166
law 17304
subst 17303 8453 16161 17293 17305
all 17141
spec 34 127 1310
spec 17307 1 17308
spec 11327 5 17309
subst 17301 17166 17271 17306 17310
= 17265 8370
refl 11336
law 17313
subst 17312 8 13 11127 17314
subst 17266 17299 17271 17311 17315
subst 17266 17271 11628 17298 17316
subst 17267 8453 112 17270 17317
subst 17266 113 17 16833 17318
mp 17263 17264 17319
intro 17320
mp 15625 1310 17321
intro 17322
gen 17323
mp 116 1310 17324
intro 17325
dne 17326
mp 10385 1310 17327
intro 17328
gen 17329
mp 116 1310 17330
intro 17331
dne 17332
intro 17333
intro 17334
gen 17335
gen 17336
gen 17337
mp 126 17262 17338
intro 17339
= 13481 1
spec 106 0 1310
= 13483 1
subst 17343 5 1 1310 13487
mp 17341 17342 17344
intro 17345
intro 17346
gen 17347
gen 17348
mp 111 17340 17349
intro 17350
= 13508 193
spec 100 51 1310
= 1 6
subst 17354 193 476 13527 16566
subst 13512 476 193 17355 13510
mp 17352 17353 17356
intro 17357
gen 17358
mp 103 17351 17359
intro 17360
spec 95 1 1310
spec 3 1 1310
mp 3 17362 17363
intro 17364
gen 17365
mp 98 17361 17366
intro 17367
= 13513 1
spec 90 0 1310
mp 17369 17370 13517
intro 17371
gen 17372
mp 93 17368 17373
intro 17374
* 69 193
* 17 221
= 17376 17377
imp 84 17378
all 17379
* 59 0
* 1 0
* 5 17382
= 17381 17383
ind 84
* 69 0
= 17386 1
* 5 0
* 17 0
= 17389 70
= 1 17388
mul0 1
law 17392
refl 17382
law 17394
subst 17391 17382 0 17393 17395
refl 17388
law 17397
subst 17390 0 17382 17396 17398
= 1 17389
mul0 5
law 17401
subst 17400 17388 0 17402 17398
subst 2277 17388 17383 17399 17403
mul0 59
law 17405
subst 17387 0 17383 17404 17406
mp 17384 17385 17407
* 592 6
= 17409 1
+ 82 69
* 592 5
+ 17412 592
= 17413 1
+ 83 69
+ 14193 592
= 17416 1
+ 59 5
* 17 17418
+ 69 17
* 112 17420
= 17421 498
= 1 16135
mulS 5 1
law 17424
refl 221
law 17426
subst 17423 221 17418 17425 17427
refl 17419
law 17429
subst 17422 17418 221 17428 17430
= 1 17421
+ 69 1
* 112 17433
+ 14193 498
= 17434 17435
spec 11761 59 11762
spec 17436 5 17437
subst 17432 17419 17415 17438 17430
subst 17417 17419 17377 17431 17439
= 17413 13269
refl 17411
law 17442
subst 17441 82 83 1310 17443
subst 17414 17415 17377 17440 17444
mulS 69 1
law 17446
subst 17410 17411 17377 17445 17447
intro 17448
gen 17449
mp 17380 17408 17450
gen 17451
gen 17452
mp 87 17375 17453
intro 17454
+ 112 17
* 17456 5
= 17457 1
* 1 18
* 5 17456
= 17460 1
+ 4804 64
+ 11540 4533
= 17463 1
+ 70 64
+ 148 4533
+ 148 1
= 17466 17467
spec 66 1 1310
spec 65 5 17469
refl 17465
law 17471
subst 17468 64 59 17470 17472
= 17463 16215
spec 65 17 17469
refl 17462
law 17476
subst 17474 4804 70 17475 17477
subst 17464 17465 77 17473 17478
* 5 113
+ 11540 59
= 17480 17481
spec 73 17 10965
spec 17482 5 17483
subst 17461 17462 77 17479 17484
* 17456 1
* 1 17456
= 17486 17487
spec 66 18 1310
spec 17488 1 17489
subst 17458 17459 77 17485 17490
gen 17491
gen 17492
gen 17493
mp 81 17455 17494
intro 17495
* 17 16340
+ 69 220
= 17497 17498
imp 72 17499
all 17500
* 5 13513
+ 59 17388
= 17502 17503
ind 72
* 17 13481
= 17506 1
= 69 1
+ 59 0
+ 69 0
= 17510 17433
refl 17509
law 17512
subst 17511 0 17388 17403 17513
= 1 17510
add0 59
law 17516
subst 17515 17509 59 17517 17513
subst 17508 17509 17503 17514 17518
= 17506 70
refl 17502
law 17521
subst 17520 13513 1 13517 17522
subst 17507 59 17503 17519 17523
mp 17504 17505 17524
* 112 16359
= 17526 1
* 17 9
* 112 16357
= 17529 1
+ 68 17
* 112 18
+ 17532 112
= 17533 1
+ 71 17
+ 592 148
+ 17536 112
= 17537 1
+ 70 17
+ 69 17539
+ 148 112
+ 592 17541
+ 592 1
= 17542 17543
mulS 17 1
law 17545
subst 16055 220 17539 17546 16057
refl 17540
law 17548
subst 17544 17539 220 17547 17549
+ 17536 1
+ 592 17467
= 17551 17552
+ 2473 5
+ 17554 1
+ 2473 8
= 17555 17556
all 17557
spec 23 69 1310
spec 17558 70 17559
spec 17553 17 17560
subst 17538 17540 17498 17550 17561
= 17533 8649
refl 17531
law 17564
subst 17563 68 71 1310 17565
subst 17534 17535 17498 17562 17566
mulS 17 8
law 17568
subst 17530 17531 17498 17567 17569
= 17526 498
refl 17497
law 17572
subst 17571 16340 9 16362 17573
subst 17527 17528 17498 17570 17574
intro 17575
gen 17576
mp 17501 17525 17577
gen 17578
gen 17579
mp 75 17496 17580
intro 17581
= 221 15054
imp 65 17583
all 17584
= 17382 48
ind 65
= 17388 1
subst 17588 0 48 2150 17393
mp 17586 17587 17589
= 16135 1
= 17420 1
+ 64 5
= 1 7784
spec 62 1 1310
spec 61 5 17595
refl 15054
law 17597
subst 17594 15054 17593 17596 17598
= 17420 42
refl 17418
law 17601
subst 17600 59 64 1310 17602
subst 17592 17593 15054 17599 17603
subst 17591 17418 15054 17604 17425
intro 17605
gen 17606
mp 17585 17590 17607
gen 17608
mp 67 17582 17609
intro 17610
* 6 193
+ 221 193
= 17612 17613
imp 61 17614
all 17615
+ 17382 0
= 15177 17617
ind 61
= 15181 1
+ 17388 0
= 1 17621
add0 17382
law 17623
refl 17617
law 17625
subst 17622 17617 17382 17624 17626
subst 2277 17382 17617 17627 17396
subst 17620 0 17617 17628 15185
mp 17618 17619 17629
* 168 6
= 17631 1
+ 290 168
= 17633 1
+ 60 6
+ 69 5
+ 17636 168
= 17637 1
+ 60 5
s 17639
+ 17636 17
s 17641
= 17642 1
+ 17418 1
s 17644
+ 17420 5
s 17646
= 17647 1
+ 17418 193
+ 17420 6
= 17650 16591
refl 17649
law 17652
subst 17651 17418 221 17428 17653
= 1 17650
addS 17418 1
law 17656
subst 17655 17649 17645 17657 17653
subst 17648 17649 17613 17654 17658
= 17642 193
+ 17636 1
+ 17433 5
= 17661 17662
+ 680 1
+ 17543 5
= 17664 17665
all 17666
spec 29 59 1310
spec 17667 1 17668
spec 17663 5 17669
refl 17640
law 17671
subst 17660 17639 17644 17670 17672
subst 17643 17645 17613 17659 17673
addS 60 5
law 17675
subst 17638 17640 17613 17674 17676
= 17633 16595
subst 17678 58 60 1310 15305
subst 17634 17635 17613 17677 17679
mulS 6 1
law 17681
subst 17632 15303 17613 17680 17682
intro 17683
gen 17684
mp 17616 17630 17685
gen 17686
mp 63 17611 17687
intro 17688
* 51 193
= 17690 193
imp 56 17691
all 17692
* 51 0
= 17694 0
ind 56
mul0 51
law 17697
mp 17695 17696 17698
* 51 6
= 17700 1
+ 55 51
+ 255 51
= 17703 1
+ 55 0
s 17705
+ 255 0
s 17707
= 17708 1
s 55
= 256 193
refl 17710
law 17712
subst 17711 55 1 1310 17713
= 17708 193
add0 55
law 17716
refl 17706
law 17718
subst 17715 17705 55 17717 17719
subst 17709 17710 193 17714 17720
addS 55 0
law 17722
subst 17704 17706 193 17721 17723
mulS 51 1
law 17725
subst 17701 17702 193 17724 17726
intro 17727
gen 17728
mp 17693 17699 17729
mp 57 17689 17730
intro 17731
= 10911 1
+ 17382 1
+ 17388 5
= 17735 1
= 17735 13
refl 17734
law 17738
subst 17737 17382 0 17393 17739
subst 17736 2 1 17363 17740
mulS 1 0
law 17742
subst 17733 17734 1 17741 17743
gen 17744
mp 54 17732 17745
intro 17746
* 0 193
= 17748 0
imp 49 17749
all 17750
* 0 0
= 17752 0
ind 49
mul0 0
law 17755
mp 17753 17754 17756
* 0 6
= 17758 1
+ 48 0
+ 2145 0
= 17761 1
add0 48
law 17763
subst 17762 48 0 1310 17764
mulS 0 1
law 17766
subst 17759 17760 0 17765 17767
intro 17768
gen 17769
mp 17751 17757 17770
mp 50 17747 17771
intro 17772
= 113 25
imp 17774 6333
= 128 8
imp 17776 16068
all 17777
spec 40 17 1310
spec 17778 5 17779
spec 17775 1 17780
= 135 1
= 16648 1
spec 14 5 13509
subst 17783 13 8 17784 1310
subst 17782 42 8 17785 16684
mp 36 17781 17786
intro 17787
gen 17788
gen 17789
gen 17790
mp 47 17773 17791
intro 17792
+ 17 193
= 17794 16340
imp 17795 37
imp 38 17796
all 17797
= 13481 13513
imp 17799 104
ind 38
subst 17343 13513 1 13517 1310
subst 6134 13481 1 17802 16607
intro 17803
mp 17800 17801 17804
= 16643 9
inj 25 8
law 17807
+ 112 6
= 17809 1
subst 17810 16340 9 16362 1310
= 1 17809
addS 17 1
law 17813
refl 17794
law 17815
subst 17812 17794 16643 17814 17816
subst 16646 17794 9 17811 17817
mp 17806 17808 17818
mp 36 1310 17819
intro 17820
intro 17821
gen 17822
mp 17798 17805 17823
gen 17824
gen 17825
mp 41 17793 17826
intro 17827
+ 112 18
= 17829 1
+ 17456 5
= 17831 1
+ 10869 1
+ 17 112
+ 17834 1
= 17835 11606
spec 10817 17 10818
spec 17836 1 17837
= 17831 13
spec 8650 5 8651
refl 19
law 17841
subst 17839 18 10869 17840 17842
subst 17832 17833 31 17838 17843
= 1 17831
+ 17456 1
= 17846 11605
spec 11630 5 11631
spec 17847 1 17848
subst 17845 19 20 17849 17842
subst 17830 19 31 17844 17850
gen 17851
gen 17852
gen 17853
mp 35 17828 17854
intro 17855
+ 17 13
+ 135 17
= 1 17858
spec 11630 1 11631
spec 10816 5 17860
refl 26
law 17862
subst 17859 26 17857 17861 17863
= 17829 113
refl 20
law 17866
subst 17865 8 13 11127 17867
subst 17830 17857 26 17864 17868
subst 17832 20 26 17869 17849
gen 17870
gen 17871
gen 17872
mp 30 17856 17873
intro 17874
+ 18 193
+ 17 16340
= 17876 17877
imp 21 17878
all 17879
+ 8 0
+ 5 13513
= 17881 17882
ind 21
+ 18 0
= 17885 1
= 18 25
= 1 13481
refl 13513
law 17889
subst 17888 13513 1 13517 17890
refl 8
law 17892
subst 17887 1 13513 17891 17893
add0 8
law 17895
subst 17886 8 17882 17894 17896
mp 17883 17884 17897
+ 17456 6
= 17899 1
s 19
s 17831
= 17902 1
s 20
s 17829
= 17905 1
+ 17 9
+ 112 16357
= 17908 113
refl 17907
law 17910
subst 17909 9 16340 16365 17911
= 1 17908
addS 17 8
law 17914
subst 17913 17907 17904 17915 17911
subst 17906 17907 17877 17912 17916
= 17902 193
refl 17901
law 17919
subst 17918 19 20 1310 17920
subst 17903 17904 17877 17917 17921
addS 18 1
law 17923
subst 17900 17901 17877 17922 17924
intro 17925
gen 17926
mp 17880 17898 17927
gen 17928
gen 17929
mp 24 17875 17930
intro 17931
= 16340 13451
imp 14 17933
all 17934
= 13513 2
ind 14
+ 0 5
= 1 17938
refl 2
law 17940
subst 17939 2 1 17363 17941
subst 17341 1 2 17942 13517
mp 17936 17937 17943
s 13
= 1 13454
spec 11 1 1310
spec 10 5 17947
subst 17946 13451 17945 17948 13529
= 16357 193
refl 9
law 17951
subst 17950 8 13 1310 17952
subst 16358 17945 13451 17949 17953
subst 16603 9 13451 17954 16362
intro 17955
gen 17956
mp 17935 17944 17957
gen 17958
mp 16 17932 17959
intro 17960
+ 6 193
s 16340
= 17962 17963
imp 10 17964
all 17965
+ 193 0
= 17967 13514
ind 10
+ 6 0
= 17970 1
subst 16544 1 13513 17891 16566
add0 193
law 17973
subst 17971 193 13514 17972 17974
mp 17968 17969 17975
+ 168 6
= 17977 1
s 7
s 13457
= 17980 1
s 9
s 16357
= 17983 193
refl 17982
law 17985
subst 17984 9 16340 16365 17986
= 17980 193
refl 17979
law 17989
subst 17988 7 9 1310 17990
subst 17981 17982 17963 17987 17991
addS 6 1
law 17993
subst 17978 17979 17963 17992 17994
intro 17995
gen 17996
mp 17966 17976 17997
gen 17998
mp 12 17961 17999
intro 18000
+ 0 193
= 18002 193
imp 3 18003
all 18004
+ 0 0
= 18006 0
ind 3
add0 0
law 18009
mp 18007 18008 18010
+ 0 6
= 18012 1
s 2
s 17938
= 18015 193
refl 18014
law 18017
subst 18016 2 1 1310 18018
addS 0 1
law 18020
subst 18013 18014 193 18019 18021
intro 18022
gen 18023
mp 18005 18011 18024
mp 4 18001 18025"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 1 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = n0) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n3) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n1) + n9) = n2) → False)) → False) → (n4 = 0)) → ((((∀ n9 : Nat, (((n2 + n9) = n1) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n2 + n9) = n1) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n4) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n0) + n9) = n2) → False)) → False) → (n5 = 0)) → ((((∀ n9 : Nat, (((n2 + n9) = n0) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n2 + n9) = n0) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n0) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n5) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = n0) → False)) → False) → ((n2 + n6) = n0)) → ((((∀ n9 : Nat, (((n0 + n9) = n2) → False)) → False) → (n6 = 0)) → False)) → False) → ((((((∀ n9 : Nat, (((n2 + n9) = n1) → False)) → False) → ((n2 + n7) = n1)) → ((((∀ n9 : Nat, (((n1 + n9) = n2) → False)) → False) → (n7 = 0)) → False)) → False) → ((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = n7) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n7 + n9) = n6) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n7 + n9) = n6) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n6) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n6) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n7) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n4) = (n5 * n8)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((((∃ n9 : Nat, (((Nat.succ n0) + n9) = n1)) → (n3 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n0)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = n0) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n3) = n10))))))))))) → ((((∃ n9 : Nat, (((Nat.succ n1) + n9) = n2)) → (n4 = 0)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n1)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n2 + n9) = n1) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n4) = n10))))))))))) → ((((∃ n9 : Nat, (((Nat.succ n0) + n9) = n2)) → (n5 = 0)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n0)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n2 + n9) = n0) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n0)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n0) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n5) = n10))))))))))) → ((((∃ n9 : Nat, ((n2 + n9) = n0)) → ((n2 + n6) = n0)) ∧ ((∃ n9 : Nat, ((n0 + n9) = n2)) → (n6 = 0))) → ((((∃ n9 : Nat, ((n2 + n9) = n1)) → ((n2 + n7) = n1)) ∧ ((∃ n9 : Nat, ((n1 + n9) = n2)) → (n7 = 0))) → ((((∃ n9 : Nat, (((Nat.succ n6) + n9) = n7)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n7 + n9) = n6)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n7 + n9) = n6) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n6)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n6) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n6) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n7)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n7) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n7) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) → ((n3 * n4) = (n5 * n8)))))))))))))))))) :=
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
