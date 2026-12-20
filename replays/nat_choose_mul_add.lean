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
  peanis_table% "v n0
z
= 0 1
bot
imp 2 3
v n6
v n5
* 5 6
+ 7 6
s 8
+ 9 0
= 10 6
imp 11 3
all 12
imp 13 3
v n3
= 15 1
imp 14 16
+ 6 0
= 18 8
imp 19 3
all 20
imp 21 3
v n8
+ 23 15
v n9
* 25 23
+ 26 23
= 24 27
s 1
s 29
+ 30 0
v n1
* 29 32
s 33
= 31 34
imp 35 3
all 36
imp 37 3
v n2
* 0 34
+ 40 29
= 39 41
imp 42 3
all 43
imp 44 3
imp 45 3
imp 38 46
imp 47 3
s 39
+ 49 0
v n14
v n13
* 51 52
+ 53 52
= 50 54
imp 55 3
all 56
imp 57 3
s 32
+ 59 0
* 49 15
s 61
= 60 62
imp 63 3
all 64
imp 65 3
v n4
* 0 62
+ 68 32
= 67 69
imp 70 3
all 71
imp 72 3
imp 73 3
imp 66 74
imp 75 3
* 49 32
s 77
+ 78 0
s 49
* 80 15
s 81
= 79 82
imp 83 3
all 84
imp 85 3
* 0 82
+ 87 77
= 67 88
imp 89 3
all 90
imp 91 3
imp 92 3
imp 86 93
imp 94 3
imp 76 95
imp 58 96
all 97
all 98
s 6
+ 100 0
v n12
v n11
* 102 103
+ 104 103
s 105
* 106 32
s 107
= 101 108
imp 109 3
all 110
imp 111 3
* 0 108
+ 113 6
= 39 114
imp 115 3
all 116
imp 117 3
imp 118 3
imp 112 119
imp 120 3
imp 121 3
imp 99 122
imp 123 3
imp 124 3
imp 48 125
imp 126 3
imp 127 3
all 128
imp 129 3
imp 130 3
all 131
imp 132 3
= 50 52
imp 134 3
all 135
imp 136 3
imp 137 96
all 138
all 139
s 67
+ 141 0
s 103
* 143 32
s 144
= 142 145
imp 146 3
all 147
imp 148 3
* 0 145
+ 150 67
= 39 151
imp 152 3
all 153
imp 154 3
imp 155 3
imp 149 156
imp 157 3
imp 158 3
imp 140 159
imp 160 3
imp 161 3
imp 48 162
imp 163 3
imp 164 3
all 165
imp 166 3
imp 167 3
all 168
imp 169 3
= 50 23
imp 171 3
all 172
imp 173 3
imp 174 96
all 175
all 176
s 15
+ 178 0
s 5
* 180 32
s 181
= 179 182
imp 183 3
all 184
imp 185 3
* 0 182
+ 187 15
= 39 188
imp 189 3
all 190
imp 191 3
imp 192 3
imp 186 193
imp 194 3
imp 195 3
imp 177 196
imp 197 3
imp 198 3
imp 48 199
imp 200 3
imp 201 3
all 202
imp 203 3
imp 204 3
all 205
imp 206 3
* 32 0
v n7
* 208 209
= 210 39
imp 211 3
imp 207 212
imp 213 3
imp 214 3
imp 170 215
imp 216 3
imp 217 3
imp 133 218
imp 219 3
imp 220 3
imp 28 221
imp 222 3
imp 223 3
all 224
imp 225 3
imp 226 3
all 227
imp 228 3
imp 229 3
all 230
imp 231 3
imp 232 3
all 233
imp 234 3
imp 22 235
imp 236 3
imp 17 237
imp 238 3
+ 29 0
= 240 8
imp 241 3
all 242
imp 243 3
+ 29 39
* 6 67
+ 246 67
= 245 247
imp 244 248
+ 8 0
= 250 29
imp 251 3
all 252
imp 253 3
= 39 1
imp 254 255
imp 256 3
imp 249 257
imp 258 3
= 240 6
imp 260 3
all 261
imp 262 3
+ 29 32
= 264 67
imp 263 265
= 18 29
imp 267 3
all 268
imp 269 3
= 32 1
imp 270 271
imp 272 3
imp 266 273
imp 274 3
= 179 39
imp 276 3
all 277
imp 278 3
imp 279 2
+ 39 0
= 281 15
imp 282 3
all 283
imp 284 3
+ 6 15
= 286 5
= 50 103
imp 288 3
all 289
imp 290 3
imp 291 96
all 292
all 293
s 25
* 295 32
s 296
= 101 297
imp 298 3
all 299
imp 300 3
* 0 297
+ 302 6
= 39 303
imp 304 3
all 305
imp 306 3
imp 307 3
imp 301 308
imp 309 3
imp 310 3
imp 294 311
imp 312 3
imp 313 3
imp 48 314
imp 315 3
imp 316 3
all 317
imp 318 3
imp 319 3
all 320
imp 321 3
v n10
= 50 323
imp 324 3
all 325
imp 326 3
imp 327 96
all 328
all 329
s 23
* 331 32
s 332
= 142 333
imp 334 3
all 335
imp 336 3
* 0 333
+ 338 67
= 39 339
imp 340 3
all 341
imp 342 3
imp 343 3
imp 337 344
imp 345 3
imp 346 3
imp 330 347
imp 348 3
imp 349 3
imp 48 350
imp 351 3
imp 352 3
all 353
imp 354 3
imp 355 3
all 356
imp 357 3
* 208 67
= 359 39
imp 360 3
imp 207 361
imp 362 3
imp 363 3
imp 358 364
imp 365 3
imp 366 3
imp 322 367
imp 368 3
imp 369 3
imp 287 370
imp 371 3
imp 372 3
all 373
imp 374 3
imp 375 3
all 376
imp 377 3
imp 378 3
all 379
imp 380 3
imp 381 3
all 382
imp 383 3
imp 285 384
imp 385 3
imp 280 386
imp 387 3
+ 6 29
* 389 0
= 15 390
imp 388 391
imp 275 392
imp 259 393
imp 239 394
all 395
all 396
all 397
all 398
imp 4 399
all 400
all 401"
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
+ 859 1
= 1403 380
imp 1404 89
all 1405
imp 1406 89
imp 1407 191
= 740 636
imp 1409 89
all 1410
imp 1411 89
+ 848 112
= 1413 1022
= 169 1085
imp 1415 89
all 1416
imp 1417 89
imp 1418 297
all 1419
all 1420
s 1321
* 1422 5
s 1423
= 1046 1424
imp 1425 89
all 1426
imp 1427 89
* 1 1424
+ 1429 446
= 17 1430
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
imp 1428 1435
imp 1436 89
imp 1437 89
imp 1421 1438
imp 1439 89
imp 1440 89
imp 258 1441
imp 1442 89
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
s 1179
= 169 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 297
all 1455
all 1456
s 1187
* 1458 5
s 1459
= 637 1460
imp 1461 89
all 1462
imp 1463 89
* 1 1460
+ 1465 127
= 17 1466
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
imp 1464 1471
imp 1472 89
imp 1473 89
imp 1457 1474
imp 1475 89
imp 1476 89
imp 258 1477
imp 1478 89
imp 1479 89
all 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 1272
imp 1486 89
imp 1487 89
imp 1449 1488
imp 1489 89
imp 1490 89
imp 1414 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1412 1505
imp 1506 89
imp 1408 1507
imp 1508 89
* 380 5
* 1 168
= 1510 1511
imp 1509 1512
imp 1402 1513
all 1514
all 1515
all 1516
all 1517
imp 1028 89
* 590 446
s 1520
+ 1521 1
= 1522 446
imp 1523 89
all 1524
imp 1525 89
= 112 0
imp 1526 1527
+ 446 1
= 1529 1520
imp 1530 89
all 1531
imp 1532 89
+ 765 112
* 798 765
= 1534 1535
* 1076 1047
= 169 1537
imp 1538 89
all 1539
imp 1540 89
imp 1541 297
all 1542
all 1543
* 1084 1179
s 1545
* 1546 5
s 1547
= 1046 1548
imp 1549 89
all 1550
imp 1551 89
* 1 1548
+ 1553 446
= 17 1554
imp 1555 89
all 1556
imp 1557 89
imp 1558 89
imp 1552 1559
imp 1560 89
imp 1561 89
imp 1544 1562
imp 1563 89
imp 1564 89
imp 258 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
= 169 1047
imp 1574 89
all 1575
imp 1576 89
imp 1577 297
all 1578
all 1579
* 1450 5
s 1581
= 637 1582
imp 1583 89
all 1584
imp 1585 89
* 1 1582
+ 1587 127
= 17 1588
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1586 1593
imp 1594 89
imp 1595 89
imp 1580 1596
imp 1597 89
imp 1598 89
imp 258 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
* 59 597
= 1608 17
imp 1609 89
imp 1146 1610
imp 1611 89
imp 1612 89
imp 1607 1613
imp 1614 89
imp 1615 89
imp 1573 1616
imp 1617 89
imp 1618 89
imp 1536 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1630 89
all 1631
imp 1632 89
imp 1533 1633
imp 1634 89
imp 1528 1635
imp 1636 89
= 313 1520
imp 1638 89
all 1639
imp 1640 89
+ 51 17
* 446 127
= 1642 1643
imp 1641 1644
+ 1520 1
= 1646 51
imp 1647 89
all 1648
imp 1649 89
= 17 0
imp 1650 1651
imp 1652 89
imp 1645 1653
imp 1654 89
= 313 446
imp 1656 89
all 1657
imp 1658 89
+ 51 5
= 1660 127
imp 1659 1661
= 1529 51
imp 1663 89
all 1664
imp 1665 89
imp 1666 1306
imp 1667 89
imp 1662 1668
imp 1669 89
* 446 1
= 112 1671
imp 1296 1672
imp 1670 1673
imp 1655 1674
imp 1637 1675
imp 1519 1676
all 1677
all 1678
all 1679
all 1680
all 1681
all 1682
+ 590 51
* 1684 446
= 313 1685
imp 1686 89
all 1687
imp 1688 89
+ 446 51
* 1690 127
= 1642 1691
imp 1689 1692
+ 1685 1
= 1694 51
imp 1695 89
all 1696
imp 1697 89
imp 1698 1651
imp 1699 89
imp 1693 1700
imp 1701 89
s 1685
+ 1703 1
= 1704 446
imp 1705 89
all 1706
imp 1707 89
imp 1708 1527
= 1529 1685
imp 1710 89
all 1711
imp 1712 89
+ 798 51
* 1714 765
= 1534 1715
+ 1076 51
* 1717 1047
= 169 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 297
all 1723
all 1724
+ 1084 51
* 1726 1179
s 1727
* 1728 5
s 1729
= 1046 1730
imp 1731 89
all 1732
imp 1733 89
* 1 1730
+ 1735 446
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1734 1741
imp 1742 89
imp 1743 89
imp 1725 1744
imp 1745 89
imp 1746 89
imp 258 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 1616
imp 1756 89
imp 1757 89
imp 1716 1758
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1713 1772
imp 1773 89
imp 1709 1774
imp 1775 89
= 446 0
imp 1777 89
+ 597 51
* 1779 590
s 1780
+ 1781 1
= 1782 590
imp 1783 89
all 1784
imp 1785 89
imp 1786 1028
= 1030 1780
imp 1788 89
all 1789
imp 1790 89
+ 1036 51
* 1792 798
= 1035 1793
+ 1038 51
* 1795 1076
= 169 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 297
all 1801
all 1802
+ 1047 51
* 1804 1084
s 1805
* 1806 5
s 1807
= 1046 1808
imp 1809 89
all 1810
imp 1811 89
* 1 1808
+ 1813 446
= 17 1814
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
imp 1812 1819
imp 1820 89
imp 1821 89
imp 1803 1822
imp 1823 89
imp 1824 89
imp 258 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 1155
imp 1834 89
imp 1835 89
imp 1794 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1791 1850
imp 1851 89
imp 1787 1852
imp 1853 89
= 313 1780
imp 1855 89
all 1856
imp 1857 89
+ 51 112
= 1859 1685
imp 1858 1860
+ 1780 1
= 1862 51
imp 1863 89
all 1864
imp 1865 89
imp 1866 1527
imp 1867 89
imp 1861 1868
imp 1869 89
= 313 590
imp 1871 89
all 1872
imp 1873 89
= 1642 446
imp 1874 1875
= 1030 51
imp 1877 89
all 1878
imp 1879 89
imp 1880 1651
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1305 191
imp 1372 1272
imp 1886 89
imp 1887 89
imp 1348 1888
imp 1889 89
imp 1890 89
imp 1313 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1311 1905
imp 1906 89
imp 1885 1907
imp 1908 89
* 1684 1
= 127 1910
imp 1909 1911
imp 1884 1912
imp 1870 1913
imp 1854 1914
imp 1778 1915
= 590 0
imp 1917 89
+ 765 51
* 1919 597
s 1920
+ 1921 1
= 1922 597
imp 1923 89
all 1924
imp 1925 89
imp 1926 1777
+ 597 1
= 1928 1920
imp 1929 89
all 1930
imp 1931 89
+ 1036 112
+ 1179 51
* 1934 1036
= 1933 1935
v n16
+ 1937 51
* 1938 1038
= 169 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 297
all 1944
all 1945
s 1718
* 1947 5
s 1948
= 1046 1949
imp 1950 89
all 1951
imp 1952 89
* 1 1949
+ 1954 446
= 17 1955
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
imp 1953 1960
imp 1961 89
imp 1962 89
imp 1946 1963
imp 1964 89
imp 1965 89
imp 258 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
= 637 1050
imp 1975 89
all 1976
imp 1977 89
+ 1055 127
= 17 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 1986 89
imp 1045 1987
imp 1988 89
imp 1989 89
imp 258 1990
imp 1991 89
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
* 59 798
= 1999 17
imp 2000 89
imp 1146 2001
imp 2002 89
imp 2003 89
imp 1998 2004
imp 2005 89
imp 2006 89
imp 1974 2007
imp 2008 89
imp 2009 89
imp 1936 2010
imp 2011 89
imp 2012 89
all 2013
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
imp 1932 2024
imp 2025 89
imp 1927 2026
imp 2027 89
= 313 1920
imp 2029 89
all 2030
imp 2031 89
+ 51 127
= 2033 1780
imp 2032 2034
+ 1920 1
= 2036 51
imp 2037 89
all 2038
imp 2039 89
imp 2040 1028
imp 2041 89
imp 2035 2042
imp 2043 89
= 313 597
imp 2045 89
all 2046
imp 2047 89
= 1660 590
imp 2048 2049
= 1928 51
imp 2051 89
all 2052
imp 2053 89
imp 2054 1306
imp 2055 89
imp 2050 2056
imp 2057 89
= 1046 17
imp 2059 89
all 2060
imp 2061 89
imp 2062 191
= 25 446
imp 2064 89
all 2065
imp 2066 89
= 1177 765
= 1046 1582
imp 2069 89
all 2070
imp 2071 89
+ 1587 446
= 17 2073
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
imp 2072 2078
imp 2079 89
imp 2080 89
imp 1580 2081
imp 2082 89
imp 2083 89
imp 258 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 1275
imp 2093 89
imp 2094 89
imp 2068 2095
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
imp 2067 2109
imp 2110 89
imp 2063 2111
imp 2112 89
* 1779 1
= 446 2114
imp 2113 2115
imp 2058 2116
imp 2044 2117
imp 2028 2118
imp 1918 2119
all 2120
= 597 0
imp 2122 89
s 1715
+ 2124 1
= 2125 765
imp 2126 89
all 2127
imp 2128 89
imp 2129 1917
+ 765 1
= 2131 1715
imp 2132 89
all 2133
imp 2134 89
+ 1179 112
= 2136 1727
v n17
+ 2138 51
* 2139 1937
= 169 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 297
all 2145
all 2146
s 1796
* 2148 5
s 2149
= 1046 2150
imp 2151 89
all 2152
imp 2153 89
* 1 2150
+ 2155 446
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2154 2161
imp 2162 89
imp 2163 89
imp 2147 2164
imp 2165 89
imp 2166 89
imp 258 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
= 169 1937
imp 2176 89
all 2177
imp 2178 89
imp 2179 297
all 2180
all 2181
s 1076
* 2183 5
s 2184
= 637 2185
imp 2186 89
all 2187
imp 2188 89
* 1 2185
+ 2190 127
= 17 2191
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
imp 2189 2196
imp 2197 89
imp 2198 89
imp 2182 2199
imp 2200 89
imp 2201 89
imp 258 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
* 59 1036
= 2211 17
imp 2212 89
imp 1146 2213
imp 2214 89
imp 2215 89
imp 2210 2216
imp 2217 89
imp 2218 89
imp 2175 2219
imp 2220 89
imp 2221 89
imp 2137 2222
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
imp 2233 89
all 2234
imp 2235 89
imp 2135 2236
imp 2237 89
imp 2130 2238
imp 2239 89
= 313 1715
imp 2241 89
all 2242
imp 2243 89
= 1642 1920
imp 2244 2245
+ 1715 1
= 2247 51
imp 2248 89
all 2249
imp 2250 89
imp 2251 1651
imp 2252 89
imp 2246 2253
imp 2254 89
= 313 765
imp 2256 89
all 2257
imp 2258 89
= 1660 597
imp 2259 2260
= 2131 51
imp 2262 89
all 2263
imp 2264 89
imp 2265 1306
imp 2266 89
imp 2261 2267
imp 2268 89
* 1919 1
= 590 2270
imp 1296 2271
imp 2269 2272
imp 2255 2273
imp 2240 2274
imp 2123 2275
all 2276
all 2277
= 765 0
imp 2279 89
s 1793
+ 2281 1
= 2282 798
imp 2283 89
all 2284
imp 2285 89
imp 2286 1527
+ 798 1
= 2288 1793
imp 2289 89
all 2290
imp 2291 89
+ 1084 112
= 2293 1805
v n18
+ 2295 51
* 2296 2138
= 169 2297
imp 2298 89
all 2299
imp 2300 89
imp 2301 297
all 2302
all 2303
s 1939
* 2305 5
s 2306
= 1046 2307
imp 2308 89
all 2309
imp 2310 89
* 1 2307
+ 2312 446
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2311 2318
imp 2319 89
imp 2320 89
imp 2304 2321
imp 2322 89
imp 2323 89
imp 258 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
= 169 2138
imp 2333 89
all 2334
imp 2335 89
imp 2336 297
all 2337
all 2338
s 1038
* 2340 5
s 2341
= 637 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 127
= 17 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2346 2353
imp 2354 89
imp 2355 89
imp 2339 2356
imp 2357 89
imp 2358 89
imp 258 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 1613
imp 2368 89
imp 2369 89
imp 2332 2370
imp 2371 89
imp 2372 89
imp 2294 2373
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
imp 2384 89
all 2385
imp 2386 89
imp 2292 2387
imp 2388 89
imp 2287 2389
imp 2390 89
= 313 1793
imp 2392 89
all 2393
imp 2394 89
= 1642 1715
imp 2395 2396
+ 1793 1
= 2398 51
imp 2399 89
all 2400
imp 2401 89
imp 2402 1651
imp 2403 89
imp 2397 2404
imp 2405 89
= 313 798
imp 2407 89
all 2408
imp 2409 89
= 1660 765
imp 2410 2411
= 2288 51
imp 2413 89
all 2414
imp 2415 89
imp 2416 1306
imp 2417 89
imp 2412 2418
imp 2419 89
* 1714 1
= 112 2421
imp 1296 2422
imp 2420 2423
imp 2406 2424
imp 2391 2425
imp 2280 2426
all 2427
all 2428
all 2429
* 1934 446
s 2431
+ 2432 1
= 2433 446
imp 2434 89
all 2435
imp 2436 89
imp 2437 1527
= 1529 2431
imp 2439 89
all 2440
imp 2441 89
* 1717 765
= 1534 2443
v n19
+ 2445 51
* 2446 1047
= 169 2447
imp 2448 89
all 2449
imp 2450 89
imp 2451 297
all 2452
all 2453
* 2139 1179
s 2455
* 2456 5
s 2457
= 1046 2458
imp 2459 89
all 2460
imp 2461 89
* 1 2458
+ 2463 446
= 17 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2462 2469
imp 2470 89
imp 2471 89
imp 2454 2472
imp 2473 89
imp 2474 89
imp 258 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 1616
imp 2484 89
imp 2485 89
imp 2444 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2442 2500
imp 2501 89
imp 2438 2502
imp 2503 89
= 313 2431
imp 2505 89
all 2506
imp 2507 89
* 1792 127
= 1642 2509
imp 2508 2510
+ 2431 1
= 2512 51
imp 2513 89
all 2514
imp 2515 89
imp 2516 1651
imp 2517 89
imp 2511 2518
imp 2519 89
* 1792 1
= 112 2521
imp 1296 2522
imp 1670 2523
imp 2520 2524
imp 2504 2525
imp 1519 2526
all 2527
all 2528
all 2529
all 2530
hyp
spec 1682 1690 2532
spec 2531 127 2533
spec 2430 112 2534
spec 2278 17 2535
spec 2121 5 2536
spec 1916 1 2537
mp 1519 2538 2532
= 7 590
imp 2540 89
all 2541
imp 2542 89
imp 2543 1028
= 1030 5
imp 2545 89
all 2546
imp 2547 89
= 1035 127
= 169 798
imp 2550 89
all 2551
imp 2552 89
imp 2553 297
all 2554
all 2555
* 1022 5
s 2557
= 1046 2558
imp 2559 89
all 2560
imp 2561 89
* 1 2558
+ 2563 446
= 17 2564
imp 2565 89
all 2566
imp 2567 89
imp 2568 89
imp 2562 2569
imp 2570 89
imp 2571 89
imp 2556 2572
imp 2573 89
imp 2574 89
imp 258 2575
imp 2576 89
imp 2577 89
all 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 1155
imp 2584 89
imp 2585 89
imp 2549 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2548 2600
imp 2601 89
imp 2544 2602
imp 2603 89
+ 1643 127
+ 1520 446
= 2606 1
* 127 446
+ 127 2608
= 1 1685
= 1685 1
+ 51 446
* 2612 127
+ 51 590
* 2614 446
= 2615 1
* 51 127
+ 2617 1643
* 51 446
+ 2619 1520
= 2620 1
+ 127 1643
+ 446 1520
= 2623 1529
* 590 1
* 1 590
= 2625 2626
spec 66 446 2532
spec 2627 127 2628
refl 2622
law 2630
subst 2624 1643 2608 2629 2631
+ 1 1520
= 2620 2633
spec 56 127 2532
refl 2618
law 2636
subst 2634 2617 127 2635 2637
subst 2621 2622 2609 2632 2638
* 2614 1
+ 55 2625
= 2640 2641
* 1660 1
+ 55 59
= 2643 2644
all 2645
spec 80 51 2532
spec 2646 446 2647
spec 2642 127 2648
subst 2616 2618 2609 2639 2649
* 1 446
= 1685 2651
+ 1 590
= 1030 2653
spec 15 446 2532
spec 2654 51 2655
refl 1691
law 2657
subst 2652 1690 2612 2656 2658
subst 2611 2613 2609 2650 2659
subst 2610 1691 2609 2660 2658
+ 2608 127
* 446 590
+ 2663 1
+ 1 2663
= 2664 2665
spec 15 2608 2532
spec 2666 127 2667
+ 1 446
= 2606 2669
refl 2605
law 2671
subst 2670 1643 2608 2629 2672
subst 2607 2662 2609 2668 2673
subst 2607 2609 1691 2661 2674
subst 2604 2605 1691 2675 2532
mp 1776 2539 2676
= 1859 1
imp 326 2678
= 8 51
imp 2680 89
all 2681
imp 2682 89
imp 2683 1527
imp 2684 89
imp 2679 2685
imp 2686 89
subst 2687 2605 1691 2675 2532
mp 1702 2677 2688
mp 1670 2689 2532
mp 1296 2690 2532
intro 2691
intro 2692
intro 2693
intro 2694
gen 2695
gen 2696
gen 2697
gen 2698
intro 2699
gen 2700
gen 2701
intro 2702
= 446 193
imp 2704 89
all 2705
spec 198 127 2532
mp 1519 2707 2532
* 590 5
= 127 2709
* 127 193
* 2709 193
= 2711 2712
* 446 193
* 597 17
* 2715 193
= 2714 2716
= 446 2715
imp 2717 2718
* 590 193
= 2720 221
= 590 5
imp 2721 2722
all 2723
spec 229 127 2532
spec 2724 2709 2725
spec 2719 1 2726
* 2715 1
= 1671 2728
= 2663 1
* 127 168
* 2709 446
* 446 380
= 2733 1
* 1 17
* 2715 590
= 2735 2736
= 1 636
= 636 1
* 597 590
= 313 2740
imp 2741 89
all 2742
imp 2743 89
= 1859 1520
imp 2744 2745
+ 2740 1
= 2747 51
imp 2748 89
all 2749
imp 2750 89
imp 2751 1527
imp 2752 89
imp 2746 2753
mp 2746 2532 2532
intro 2755
intro 2756
mp 2754 2532 2757
intro 2758
dne 2759
* 765 5
= 313 2761
imp 2762 89
all 2763
imp 2764 89
imp 326 2765
imp 2259 2766
spec 333 590 2532
spec 2767 446 2768
= 0 590
imp 2770 89
= 2 597
imp 2772 89
all 2773
imp 2774 89
= 0 1
imp 2776 89
imp 2777 326
imp 97 2778
spec 210 0 2532
spec 2779 590 2780
spec 97 590 2532
mp 2775 2781 2782
refl 0
law 2784
subst 191 0 590 2532 2785
mp 1917 2532 2786
intro 2787
mp 2771 2783 2788
mp 2048 2769 2789
= 0 446
imp 2791 89
= 2 590
imp 2793 89
all 2794
imp 2795 89
spec 2779 446 2780
spec 97 446 2532
mp 2796 2797 2798
subst 191 0 446 2532 2785
mp 1777 2532 2800
intro 2801
mp 2792 2799 2802
mp 1874 2790 2803
mp 2744 2760 2804
+ 112 51
+ 1 127
= 128 2807
spec 15 112 2532
spec 2808 51 2809
+ 127 51
= 1 2811
= 2811 1
+ 112 0
s 2814
+ 127 0
s 2816
= 2817 193
add0 112
law 2819
refl 2815
law 2821
subst 2818 2814 112 2820 2822
addS 112 0
law 2824
subst 2813 2815 380 2823 2825
refl 2806
law 2827
subst 2812 2806 380 2826 2828
subst 2739 2806 1859 2810 2829
subst 2739 1859 1520 2805 2830
refl 380
law 2832
subst 2738 380 1520 2831 2833
* 2740 17
= 2835 1
* 5 2663
= 1 2736
= 2736 1
* 5 590
* 2840 446
* 17 597
* 2842 590
= 2843 1
* 5 1520
* 17 2740
= 2846 70
* 597 1
* 1 597
= 2848 2849
spec 66 590 2532
spec 2850 446 2851
refl 2845
law 2853
subst 2847 1520 2663 2852 2854
* 2842 1
* 17 2848
= 2856 2857
* 148 1
* 112 59
= 2859 2860
all 2861
spec 86 5 2532
spec 2862 590 2863
spec 2858 446 2864
subst 2844 2845 2837 2855 2865
= 2736 2626
spec 2850 5 2851
refl 2732
law 2869
subst 2867 2709 2840 2868 2870
subst 2839 2841 2837 2866 2871
subst 2838 2732 2837 2872 2870
* 2663 5
* 590 597
* 2875 17
= 2876 1
* 446 2840
* 590 2842
= 2879 1
* 5 446
* 2881 590
* 17 590
* 2883 1
* 17 2625
= 2884 2885
spec 2862 446 2863
spec 2886 590 2887
* 446 5
* 2889 590
* 590 17
* 2891 597
= 2892 2849
spec 2627 5 2628
refl 2890
law 2895
subst 2893 2889 2881 2894 2896
= 1 2892
* 2891 1
* 590 70
= 2899 2900
* 597 5
* 2902 1
* 597 59
= 2903 2904
all 2905
spec 86 446 2532
spec 2906 5 2907
spec 2901 590 2908
subst 2898 2890 2878 2909 2896
subst 2880 2890 2882 2897 2910
subst 2880 2882 2837 2888 2911
* 446 2709
* 590 2715
= 2914 2625
refl 2913
law 2916
subst 2915 2709 2840 2868 2917
* 2875 1
* 590 2848
= 2919 2920
spec 2906 590 2907
spec 2921 5 2922
subst 2877 2913 2878 2918 2923
subst 2877 2878 2837 2912 2924
= 2835 2735
* 1520 5
refl 2927
law 2928
subst 2926 1520 2663 2852 2929
subst 2836 2874 2837 2925 2930
subst 2836 2837 2732 2873 2931
subst 2737 1520 380 2834 2932
* 636 17
= 1 2934
imp 1407 1028
imp 1485 1152
imp 2937 89
imp 2938 89
imp 1449 2939
imp 2940 89
imp 2941 89
imp 1414 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 1412 2956
imp 2957 89
imp 2936 2958
imp 2959 89
= 1046 127
imp 2961 89
all 2962
imp 2963 89
imp 2964 1651
= 128 446
imp 2966 89
all 2967
imp 2968 89
+ 597 112
= 2970 765
= 637 1323
imp 2972 89
all 2973
imp 2974 89
+ 1328 127
= 17 2976
imp 2977 89
all 2978
imp 2979 89
imp 2980 89
imp 2975 2981
imp 2982 89
imp 2983 89
imp 1320 2984
imp 2985 89
imp 2986 89
imp 258 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
* 59 590
= 2996 17
imp 2997 89
imp 1146 2998
imp 2999 89
imp 3000 89
imp 2995 3001
imp 3002 89
imp 3003 89
imp 2092 3004
imp 3005 89
imp 3006 89
imp 2971 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
all 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 2969 3021
imp 3022 89
imp 2965 3023
imp 3024 89
s 638
+ 3026 1
= 3027 636
imp 3028 89
all 3029
imp 3030 89
imp 3031 191
+ 1022 112
= 3033 1222
= 169 1048
imp 3035 89
all 3036
imp 3037 89
imp 3038 297
all 3039
all 3040
s 1450
* 3042 5
s 3043
= 1046 3044
imp 3045 89
all 3046
imp 3047 89
* 1 3044
+ 3049 446
= 17 3050
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
imp 3048 3055
imp 3056 89
imp 3057 89
imp 3041 3058
imp 3059 89
imp 3060 89
imp 258 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
= 637 1424
imp 3070 89
all 3071
imp 3072 89
+ 1429 127
= 17 3074
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
imp 3073 3079
imp 3080 89
imp 3081 89
imp 1421 3082
imp 3083 89
imp 3084 89
imp 258 3085
imp 3086 89
imp 3087 89
all 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 1272
imp 3094 89
imp 3095 89
imp 3069 3096
imp 3097 89
imp 3098 89
imp 3034 3099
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
imp 642 3113
imp 3114 89
imp 3032 3115
imp 3116 89
* 1 380
= 2934 3118
imp 3117 3119
imp 3025 3120
+ 848 1
= 3122 446
imp 3123 89
all 3124
imp 3125 89
imp 3126 1306
= 1529 590
imp 3128 89
all 3129
imp 3130 89
= 1534 798
= 1046 1087
imp 3133 89
all 3134
imp 3135 89
+ 1092 446
= 17 3137
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
imp 3136 3142
imp 3143 89
imp 3144 89
imp 1083 3145
imp 3146 89
imp 3147 89
imp 258 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 1607 1378
imp 3157 89
imp 3158 89
imp 3156 3159
imp 3160 89
imp 3161 89
imp 3132 3162
imp 3163 89
imp 3164 89
all 3165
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
imp 3131 3176
imp 3177 89
imp 3127 3178
imp 3179 89
s 848
+ 3181 1
= 3182 638
imp 3183 89
all 3184
imp 3185 89
imp 3186 191
= 1046 848
imp 3188 89
all 3189
imp 3190 89
+ 1222 112
= 3192 1187
= 169 2183
imp 3194 89
all 3195
imp 3196 89
imp 3197 297
all 3198
all 3199
s 1085
* 3201 5
s 3202
= 1046 3203
imp 3204 89
all 3205
imp 3206 89
* 1 3203
+ 3208 446
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3207 3214
imp 3215 89
imp 3216 89
imp 3200 3217
imp 3218 89
imp 3219 89
imp 258 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
= 637 3044
imp 3229 89
all 3230
imp 3231 89
+ 3049 127
= 17 3233
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3240 89
imp 3041 3241
imp 3242 89
imp 3243 89
imp 258 3244
imp 3245 89
imp 3246 89
all 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 1272
imp 3253 89
imp 3254 89
imp 3228 3255
imp 3256 89
imp 3257 89
imp 3193 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3269 89
all 3270
imp 3271 89
imp 3191 3272
imp 3273 89
imp 3187 3274
imp 3275 89
* 1 636
= 952 3277
imp 3276 3278
imp 3180 3279
all 3280
= 1023 112
imp 3282 89
all 3283
imp 3284 89
imp 3285 1306
= 113 597
imp 3287 89
all 3288
imp 3289 89
= 1312 1036
imp 1075 1381
imp 3292 89
imp 3293 89
imp 3291 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
imp 3299 89
all 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3290 3308
imp 3309 89
imp 3286 3310
imp 3311 89
s 1022
+ 3313 1
= 3314 380
imp 3315 89
all 3316
imp 3317 89
imp 3318 191
= 740 1022
imp 3320 89
all 3321
imp 3322 89
= 1413 1321
= 169 2340
imp 3325 89
all 3326
imp 3327 89
imp 3328 297
all 3329
all 3330
s 1048
* 3332 5
s 3333
= 1046 3334
imp 3335 89
all 3336
imp 3337 89
* 1 3334
+ 3339 446
= 17 3340
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
imp 3338 3345
imp 3346 89
imp 3347 89
imp 3331 3348
imp 3349 89
imp 3350 89
imp 258 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 1488
imp 3360 89
imp 3361 89
imp 3324 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3323 3376
imp 3377 89
imp 3319 3378
imp 3379 89
= 1120 1511
imp 3380 3381
imp 3312 3382
all 3383
all 3384
spec 1517 112 2532
spec 3385 17 3386
spec 3281 5 3387
spec 3121 127 3388
mp 1402 3389 2532
= 3027 5
imp 3391 89
all 3392
imp 3393 89
imp 3394 1777
= 8 638
imp 3396 89
all 3397
imp 3398 89
+ 127 112
= 3400 1222
= 637 2558
imp 3402 89
all 3403
imp 3404 89
+ 2563 127
= 17 3406
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
imp 3405 3411
imp 3412 89
imp 3413 89
imp 2556 3414
imp 3415 89
imp 3416 89
imp 258 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 2004
imp 3426 89
imp 3427 89
imp 3069 3428
imp 3429 89
imp 3430 89
imp 3401 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3399 3445
imp 3446 89
imp 3395 3447
imp 3448 89
= 1 380
= 380 1
mp 1876 2532 2532
intro 3452
intro 3453
mp 1883 2532 3454
intro 3455
dne 3456
mp 1874 3457 2803
+ 17 51
+ 1 112
= 113 3460
spec 15 17 2532
spec 3461 51 3462
= 1 2806
= 2806 1
+ 17 0
s 3466
= 2815 193
add0 17
law 3469
refl 3467
law 3471
subst 3468 3466 17 3470 3472
addS 17 0
law 3474
subst 3465 3467 168 3473 3475
refl 3459
law 3477
subst 3464 3459 168 3476 3478
subst 3451 3459 1642 3463 3479
subst 3451 1642 446 3458 3480
refl 168
law 3482
subst 3450 168 446 3481 3483
= 7 597
imp 3485 89
all 3486
imp 3487 89
imp 3488 1777
= 1928 5
imp 3490 89
all 3491
imp 3492 89
= 1933 127
imp 2583 2007
imp 3495 89
imp 3496 89
imp 3494 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 89
all 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3493 3511
imp 3512 89
imp 3489 3513
imp 3514 89
subst 3515 1520 380 2834 2532
subst 3449 446 168 3484 3516
mp 2960 3390 3517
refl 1510
law 3519
subst 2935 1510 2731 3518 3520
subst 2734 1510 2732 2933 3521
= 2663 1671
refl 2608
law 3524
subst 3523 446 168 3484 3525
subst 2730 2731 2732 3522 3526
subst 2729 446 193 2532 3527
mp 2713 2727 3528
mp 2710 2532 3529
intro 3530
gen 3531
mp 2706 2708 3532
intro 3533
dne 3534
mp 1672 2532 3535
intro 3536
= 127 1
= 0 64
= 1 590
refl 446
law 3541
subst 3540 446 0 2532 3542
* 0 5
= 1 3544
spec 49 1 2532
refl 48
law 3547
subst 3545 48 0 3546 3548
subst 3539 0 446 3543 3549
s 2740
+ 3551 1
= 3552 590
imp 3553 89
all 3554
imp 3555 89
imp 3556 191
= 1030 2740
imp 3558 89
all 3559
imp 3560 89
* 1036 798
= 1035 3562
* 1038 1076
= 169 3564
imp 3565 89
all 3566
imp 3567 89
imp 3568 297
all 3569
all 3570
* 1047 1084
s 3572
* 3573 5
s 3574
= 1046 3575
imp 3576 89
all 3577
imp 3578 89
* 1 3575
+ 3580 446
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3579 3586
imp 3587 89
imp 3588 89
imp 3571 3589
imp 3590 89
imp 3591 89
imp 258 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 1112 1272
imp 3601 89
imp 3602 89
imp 3600 3603
imp 3604 89
imp 3605 89
imp 3563 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3561 3620
imp 3621 89
imp 3557 3622
imp 3623 89
imp 3624 191
imp 3556 3625
* 765 597
s 3627
+ 3628 1
= 3629 17
imp 3630 89
all 3631
imp 3632 89
imp 3633 191
= 25 3627
imp 3635 89
all 3636
imp 3637 89
* 1179 1036
= 1177 3639
* 1937 1038
= 169 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 297
all 3646
all 3647
s 1537
* 3649 5
s 3650
= 1046 3651
imp 3652 89
all 3653
imp 3654 89
* 1 3651
+ 3656 446
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3655 3662
imp 3663 89
imp 3664 89
imp 3648 3665
imp 3666 89
imp 3667 89
imp 258 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 1275
imp 3677 89
imp 3678 89
imp 3640 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3638 3693
imp 3694 89
imp 3634 3695
imp 3696 89
imp 3697 191
imp 3633 3698
all 3699
spec 1300 1643 2532
spec 3700 127 3701
spec 3626 112 3702
= 1 1520
= 2651 0
spec 49 127 2532
subst 3705 0 446 3543 3706
refl 1643
law 3708
subst 3704 1643 0 3707 3709
= 0 127
imp 3711 89
= 2 446
imp 3713 89
all 3714
imp 3715 89
spec 2779 127 2780
spec 97 127 2532
mp 3716 3717 3718
subst 191 0 127 2532 2785
mp 1028 2532 3720
intro 3721
mp 3712 3719 3722
subst 2543 0 1643 3710 3723
mp 1526 3703 3724
mp 1637 3725 2532
subst 3538 0 1671 3550 3726
mp 1672 2532 3727
intro 3728
mp 1778 3537 3729
intro 3730
dne 3731
intro 3732
intro 3733
intro 3734
intro 3735
intro 3736
gen 3737
gen 3738
gen 3739
gen 3740
gen 3741
gen 3742
mp 1683 2703 3743
intro 3744
imp 1305 89
= 1046 5
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
= 8 446
imp 3752 89
all 3753
imp 3754 89
imp 3751 3755
spec 240 112 2532
spec 3756 17 3757
mp 3746 3758 2532
* 5 380
= 2934 3760
= 740 1224
imp 3762 89
all 3763
imp 3764 89
+ 1229 112
= 17 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
imp 3765 3771
imp 3772 89
imp 3773 89
imp 1221 3774
imp 3775 89
imp 3776 89
imp 258 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
spec 892 127 2532
* 638 112
* 17 636
= 3789 3790
* 848 127
* 112 638
= 3792 3793
imp 1146 89
all 3795
spec 892 17 2532
* 1022 446
* 127 848
= 3798 3799
= 69 193
imp 3801 89
all 3802
= 59 0
imp 3804 89
spec 198 59 2532
= 0 59
imp 326 2777
spec 189 0 2532
spec 3808 59 3809
= 313 148
imp 3811 89
all 3812
imp 3813 89
imp 326 3814
imp 571 3815
spec 333 5 2532
spec 3816 1 3817
= 740 1323
imp 3819 89
all 3820
imp 3821 89
+ 1328 112
= 17 3823
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
imp 3822 3828
imp 3829 89
imp 3830 89
imp 1320 3831
imp 3832 89
imp 3833 89
imp 258 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3839 89
all 3840
imp 3841 89
imp 3842 326
spec 991 590 2532
spec 3843 5 3844
mp 1372 3845 2532
mp 322 3818 3846
= 740 2558
imp 3848 89
all 3849
imp 3850 89
+ 2563 112
= 17 3852
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
imp 3851 3857
imp 3858 89
imp 3859 89
imp 2556 3860
imp 3861 89
imp 3862 89
imp 258 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 326
spec 991 112 2532
spec 3872 1 3873
mp 1146 3874 2532
mp 326 3847 3875
mp 330 3810 3876
= 1 69
refl 59
law 3879
subst 3878 59 0 2532 3880
mp 3807 3877 3881
intro 3882
mp 3805 3806 3883
* 1222 590
* 446 1022
= 3885 3886
* 3885 193
* 3886 193
= 3888 3889
* 1187 597
* 3891 193
* 590 1222
* 3893 193
= 3892 3894
= 3891 3893
imp 3895 3896
* 1321 765
* 3898 193
= 3899 221
= 3898 5
imp 3900 3901
all 3902
spec 229 3885 2532
spec 3903 3886 3904
spec 3897 1 3905
* 3891 1
* 3893 1
= 3907 3908
* 3891 430
= 3910 1
* 69 590
* 1222 3912
* 3886 69
* 430 597
* 1187 3915
= 3916 1
* 1222 112
* 1187 127
= 3919 1
* 1022 17
* 3921 5
* 3922 446
* 3918 17
* 3924 590
= 3925 1
* 17 446
* 5 3927
* 446 597
* 17 3929
* 5 3930
+ 3928 3931
* 3893 430
= 1 3933
= 3933 1
+ 446 3929
* 5 17
* 3936 3937
* 590 765
+ 590 3939
* 17 112
* 3940 3941
= 3942 1
* 446 3937
* 3929 3937
+ 3944 3945
* 590 3941
* 3939 3941
+ 3947 3948
= 3949 1
+ 3928 3945
* 112 590
* 17 3952
+ 3953 3948
+ 3953 1
= 3954 3955
= 3948 1
* 5 2842
* 446 3958
* 112 765
* 17 3960
* 590 3961
= 3962 1
* 446 2842
* 5 3964
* 590 3960
* 17 3966
= 3967 70
= 3966 1
* 3927 597
* 3952 1
* 112 2625
= 3971 3972
* 127 5
* 3974 1
* 127 59
= 3975 3976
all 3977
spec 86 17 2532
spec 3978 446 3979
spec 3973 597 3980
* 446 17
* 3982 597
* 590 112
* 3984 765
* 1 765
= 3985 3986
spec 2627 17 2628
refl 3983
law 3989
subst 3987 3982 3927 3988 3990
= 1 3985
* 3984 1
* 590 335
= 3993 3994
spec 2906 17 2907
spec 3995 597 3996
subst 3992 3983 3964 3997 3990
subst 3969 3983 3970 3991 3998
subst 3969 3970 3930 3981 3999
refl 3965
law 4001
subst 3968 3964 3930 4000 4002
* 2881 2842
spec 2886 2842 2887
* 2889 2842
* 2891 3960
* 1 3960
= 4007 4008
refl 4006
law 4010
subst 4009 2889 2881 2894 4011
= 1 4007
spec 2901 2842 2908
subst 4013 4006 3959 4014 4011
subst 3963 4006 4004 4012 4015
subst 3963 4004 3965 4005 4016
subst 3963 3965 3931 4003 4017
* 597 3937
* 446 4019
* 765 3941
* 590 4021
= 4022 2625
= 4021 1
* 5 2715
* 765 112
* 17 4026
= 4027 70
* 765 1
= 4029 3986
spec 66 597 2532
spec 4030 17 4031
refl 4025
law 4033
subst 4028 2715 2842 4032 4034
* 5 597
* 4036 17
* 17 765
* 4038 1
* 17 4029
= 4039 4040
spec 2862 597 2863
spec 4041 17 4042
* 2902 17
* 765 17
* 4045 112
* 1 112
= 4046 4047
spec 4030 5 4031
refl 4044
law 4050
subst 4048 2902 4036 4049 4051
= 1 4046
* 4045 1
* 765 70
= 4054 4055
* 798 5
* 4057 1
* 798 59
= 4058 4059
all 4060
spec 86 597 2532
spec 4061 5 4062
spec 4056 17 4063
subst 4053 4044 4019 4064 4051
subst 4024 4044 4037 4052 4065
subst 4024 4037 4025 4043 4066
subst 4024 4025 3958 4035 4067
refl 4020
law 4069
subst 4023 4019 3958 4068 4070
* 3939 1
* 590 4029
= 4072 4073
spec 2906 597 2907
spec 4074 3937 4075
subst 3957 4020 3959 4071 4076
subst 3957 3959 3931 4018 4077
refl 3951
law 4079
subst 3956 3945 3931 4078 4080
+ 1 3948
= 3949 4082
= 3947 1
* 5 3982
* 17 3984
= 4086 70
refl 4085
law 4088
subst 4087 3982 3927 3988 4089
* 2881 17
spec 2886 17 2887
* 2889 17
* 2891 112
= 4094 4047
refl 4093
law 4096
subst 4095 2889 2881 2894 4097
= 1 4094
spec 2901 17 2908
subst 4099 4093 3944 4100 4097
subst 4084 4093 4091 4098 4101
subst 4084 4091 4085 4092 4102
subst 4084 4085 3928 4090 4103
refl 3946
law 4105
subst 4083 3944 3928 4104 4106
subst 3950 3951 3932 4081 4107
* 3940 1
+ 2625 4072
= 4109 4110
+ 597 5
* 4112 1
+ 2848 59
= 4113 4114
all 4115
spec 80 446 2532
spec 4116 3929 4117
spec 4111 3937 4118
subst 3943 3946 3932 4108 4119
* 3936 69
* 3940 430
= 4122 4109
= 335 4047
spec 66 17 2532
spec 4124 5 4125
refl 4121
law 4127
subst 4123 69 3937 4126 4128
* 1 430
= 3933 4130
= 3893 1
+ 51 597
* 446 4133
+ 51 765
* 590 4135
= 4136 1
* 446 51
+ 4138 3929
* 590 51
+ 4140 3939
+ 1 3939
= 4141 4142
spec 53 446 2532
refl 4139
law 4145
subst 4143 4138 446 4144 4146
* 590 313
+ 4140 2625
= 4148 4149
* 597 8
+ 2902 2848
= 4151 4152
all 4153
spec 74 446 2532
spec 4154 51 4155
spec 4150 597 4156
subst 4137 4139 3936 4147 4157
= 3893 2625
= 1222 1
+ 1 765
= 2131 4161
spec 15 597 2532
spec 4162 51 4163
= 1 1919
= 1919 1
+ 597 0
s 4167
+ 765 0
s 4169
= 4170 193
add0 597
law 4172
refl 4168
law 4174
subst 4171 4167 597 4173 4175
addS 597 0
law 4177
subst 4166 4168 1022 4176 4178
refl 1779
law 4180
subst 4165 1779 1022 4179 4181
subst 4160 1779 4133 4164 4182
refl 3886
law 4184
subst 4159 1022 4133 4183 4185
subst 4132 4134 3936 4158 4186
refl 3914
law 4188
subst 4131 3886 3936 4187 4189
subst 3935 4121 3938 4129 4190
subst 3935 3938 3932 4120 4191
subst 3934 3914 3932 4192 4189
+ 3937 3958
* 4194 446
+ 3941 3961
* 4196 590
= 4197 1
* 3937 446
* 3958 446
+ 4199 4200
* 3941 590
* 3961 590
+ 4202 4203
= 4204 1
+ 3928 4200
+ 3953 4203
= 4207 3955
= 4203 1
* 2842 446
* 5 4210
* 3960 590
* 17 4212
= 4213 70
= 4212 1
* 597 446
* 17 4216
* 765 590
* 112 4218
= 4219 335
spec 4030 446 4031
refl 4217
law 4222
subst 4220 4216 3929 4221 4223
* 3960 1
* 112 4029
= 4225 4226
spec 3978 597 3979
spec 4227 446 4228
subst 4215 4217 3930 4224 4229
refl 4211
law 4231
subst 4214 4210 3930 4230 4232
* 3961 1
* 17 4225
= 4234 4235
spec 2862 2842 2863
spec 4236 446 4237
subst 4209 4211 3931 4233 4238
refl 4206
law 4240
subst 4208 4200 3931 4239 4241
+ 1 4203
= 4204 4243
* 3941 1
* 17 335
= 4245 4246
spec 2862 17 2863
spec 4247 446 4248
refl 4201
law 4250
subst 4244 4199 3928 4249 4251
subst 4205 4206 3932 4242 4252
* 4196 1
+ 4245 4234
= 4254 4255
* 112 127
+ 4257 5
* 4258 1
* 4257 1
+ 4260 59
= 4259 4261
all 4262
spec 80 3937 2532
spec 4263 3958 4264
spec 4256 446 4265
subst 4198 4201 3932 4253 4266
= 3925 2626
= 3924 1
+ 17 2842
* 4270 5
+ 112 3960
* 4272 17
= 4273 1
* 2842 5
+ 69 4275
* 3960 17
+ 430 4277
= 4278 1
+ 3937 4275
+ 3941 4277
+ 3941 1
= 4281 4282
= 4277 1
* 17 4036
* 112 4038
= 4286 1
* 3937 597
spec 4247 597 4248
* 69 597
* 430 765
= 4291 3986
refl 4290
law 4293
subst 4292 69 3937 4126 4294
= 1 4291
* 430 1
* 112 70
= 4297 4298
spec 3978 5 3979
spec 4299 597 4300
subst 4296 4290 4285 4301 4294
subst 4287 4290 4288 4295 4302
subst 4287 4288 3958 4289 4303
* 17 2902
* 112 4045
= 4306 335
refl 4305
law 4308
subst 4307 2902 4036 4049 4309
spec 4227 5 4228
subst 4284 4305 4285 4310 4311
subst 4284 4285 3958 4304 4312
refl 4280
law 4314
subst 4283 4275 3958 4313 4315
+ 1 4277
= 4278 4317
refl 4276
law 4319
subst 4318 69 3937 4126 4320
subst 4279 4280 4194 4316 4321
* 4272 1
+ 335 4225
= 4323 4324
+ 127 5
* 4326 1
* 127 1
+ 4328 59
= 4327 4329
all 4330
spec 80 17 2532
spec 4331 2842 4332
spec 4325 5 4333
subst 4274 4276 4194 4322 4334
= 3924 2735
= 3918 1
* 4133 17
* 4135 112
= 4339 1
* 51 17
+ 4341 2715
* 51 112
+ 4343 4026
= 4344 1
+ 17 2715
+ 112 4026
= 4347 113
refl 4346
law 4349
subst 4348 2715 2842 4032 4350
+ 1 4026
= 4344 4352
spec 56 17 2532
refl 4342
law 4355
subst 4353 4341 17 4354 4356
subst 4345 4346 4270 4351 4357
* 4135 1
+ 55 4029
= 4359 4360
spec 2646 597 2647
spec 4361 17 4362
subst 4340 4342 4270 4358 4363
= 3918 4047
refl 3921
law 4366
subst 4365 1022 4133 4183 4367
subst 4337 4338 4270 4364 4368
refl 3922
law 4370
subst 4336 3921 4270 4369 4371
subst 4269 4271 4194 4335 4372
refl 3923
law 4374
subst 4268 3922 4194 4373 4375
subst 3926 4195 3932 4267 4376
subst 3926 3932 3914 4193 4377
= 1 3925
* 1321 446
s 4380
+ 4381 1
= 4382 1424
imp 4383 89
all 4384
imp 4385 89
+ 1429 4380
= 17 4387
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
imp 4386 4392
imp 4393 89
imp 4394 89
imp 1421 4395
imp 4396 89
imp 4397 89
imp 258 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4403 89
all 4404
imp 4405 89
* 1450 590
s 4407
+ 4408 1
= 4409 3044
imp 4410 89
all 4411
imp 4412 89
+ 3049 4407
= 17 4414
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
imp 4413 4419
imp 4420 89
imp 4421 89
imp 3041 4422
imp 4423 89
imp 4424 89
imp 258 4425
imp 4426 89
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
all 4431
imp 4432 89
+ 1022 127
= 4434 1222
+ 1458 1
= 4436 1222
imp 4437 89
all 4438
imp 4439 89
imp 4440 1777
+ 1222 1
= 4442 1187
imp 4443 89
all 4444
imp 4445 89
+ 1450 112
= 4447 1085
s 2138
= 169 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 297
all 4454
all 4455
s 2340
* 4457 5
s 4458
= 1046 4459
imp 4460 89
all 4461
imp 4462 89
* 1 4459
+ 4464 446
= 17 4465
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
imp 4463 4470
imp 4471 89
imp 4472 89
imp 4456 4473
imp 4474 89
imp 4475 89
imp 258 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
s 1937
= 169 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 297
all 4490
all 4491
s 2183
* 4493 5
s 4494
= 637 4495
imp 4496 89
all 4497
imp 4498 89
* 1 4495
+ 4500 127
= 17 4501
imp 4502 89
all 4503
imp 4504 89
imp 4505 89
imp 4499 4506
imp 4507 89
imp 4508 89
imp 4492 4509
imp 4510 89
imp 4511 89
imp 258 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 2004
imp 4521 89
imp 4522 89
imp 4484 4523
imp 4524 89
imp 4525 89
imp 4448 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
imp 4446 4540
imp 4541 89
imp 4441 4542
imp 4543 89
+ 1422 1
= 4545 1187
imp 4546 89
all 4547
imp 4548 89
imp 4549 1917
+ 1187 1
= 4551 1321
imp 4552 89
all 4553
imp 4554 89
+ 1085 112
= 4556 1048
s 2295
= 169 4558
imp 4559 89
all 4560
imp 4561 89
imp 4562 297
all 4563
all 4564
s 4485
* 4566 5
s 4567
= 1046 4568
imp 4569 89
all 4570
imp 4571 89
* 1 4568
+ 4573 446
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4572 4579
imp 4580 89
imp 4581 89
imp 4565 4582
imp 4583 89
imp 4584 89
imp 258 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 637 4459
imp 4594 89
all 4595
imp 4596 89
+ 4464 127
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 4456 4606
imp 4607 89
imp 4608 89
imp 258 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 2216
imp 4618 89
imp 4619 89
imp 4593 4620
imp 4621 89
imp 4622 89
imp 4557 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 4631 89
all 4632
imp 4633 89
imp 4634 89
all 4635
imp 4636 89
imp 4555 4637
imp 4638 89
imp 4550 4639
imp 4640 89
+ 1222 446
= 4642 1187
* 1085 597
s 4644
+ 4645 1
= 4646 3203
imp 4647 89
all 4648
imp 4649 89
+ 3208 4644
= 17 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
imp 4650 4656
imp 4657 89
imp 4658 89
imp 3200 4659
imp 4660 89
imp 4661 89
imp 258 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
* 3918 1
* 4671 590
= 4672 3919
imp 3785 4673
imp 4433 4674
imp 4670 4675
imp 4643 4676
imp 4641 4677
+ 3042 1
= 4679 1321
imp 4680 89
all 4681
imp 4682 89
imp 4683 2122
+ 1321 1
= 4685 1450
imp 4686 89
all 4687
imp 4688 89
+ 1048 112
= 4690 2183
s 2445
= 169 4692
imp 4693 89
all 4694
imp 4695 89
imp 4696 297
all 4697
all 4698
s 4449
* 4700 5
s 4701
= 1046 4702
imp 4703 89
all 4704
imp 4705 89
* 1 4702
+ 4707 446
= 17 4708
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
imp 4706 4713
imp 4714 89
imp 4715 89
imp 4699 4716
imp 4717 89
imp 4718 89
imp 258 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
= 637 4568
imp 4728 89
all 4729
imp 4730 89
+ 4573 127
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4731 4737
imp 4738 89
imp 4739 89
imp 4565 4740
imp 4741 89
imp 4742 89
imp 258 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
* 59 1179
= 4752 17
imp 4753 89
imp 1146 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4759 89
imp 4727 4760
imp 4761 89
imp 4762 89
imp 4691 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
imp 4776 89
imp 4689 4777
imp 4778 89
imp 4684 4779
imp 4780 89
+ 1187 590
= 4782 1321
* 1048 765
s 4784
+ 4785 1
= 4786 3334
imp 4787 89
all 4788
imp 4789 89
+ 3339 4784
= 17 4791
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
imp 4790 4796
imp 4797 89
imp 4798 89
imp 3331 4799
imp 4800 89
imp 4801 89
imp 258 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
= 637 3203
imp 4811 89
all 4812
imp 4813 89
+ 3208 127
= 17 4815
imp 4816 89
all 4817
imp 4818 89
imp 4819 89
imp 4814 4820
imp 4821 89
imp 4822 89
imp 3200 4823
imp 4824 89
imp 4825 89
imp 258 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
= 740 1189
imp 4835 89
all 4836
imp 4837 89
+ 1194 112
= 17 4839
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
imp 4838 4844
imp 4845 89
imp 4846 89
imp 1186 4847
imp 4848 89
imp 4849 89
imp 258 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
= 1608 4380
imp 4858 4859
imp 4834 4860
imp 4810 4861
imp 4783 4862
imp 4781 4863
all 4864
+ 3201 1
= 4866 1450
imp 4867 89
all 4868
imp 4869 89
imp 4870 2279
+ 1450 1
= 4872 1085
imp 4873 89
all 4874
imp 4875 89
+ 2183 112
= 4877 2340
v n20
s 4879
= 169 4880
imp 4881 89
all 4882
imp 4883 89
imp 4884 297
all 4885
all 4886
s 4558
* 4888 5
s 4889
= 1046 4890
imp 4891 89
all 4892
imp 4893 89
* 1 4890
+ 4895 446
= 17 4896
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4894 4901
imp 4902 89
imp 4903 89
imp 4887 4904
imp 4905 89
imp 4906 89
imp 258 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
= 637 4702
imp 4916 89
all 4917
imp 4918 89
+ 4707 127
= 17 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
imp 4927 89
imp 4699 4928
imp 4929 89
imp 4930 89
imp 258 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
* 59 1084
= 4940 17
imp 4941 89
imp 1146 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 4915 4948
imp 4949 89
imp 4950 89
imp 4878 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
all 4960
imp 4961 89
imp 4962 89
all 4963
imp 4964 89
imp 4876 4965
imp 4966 89
imp 4871 4967
imp 4968 89
+ 1321 597
= 4970 1450
= 1046 4495
imp 4972 89
all 4973
imp 4974 89
+ 4500 446
= 17 4976
imp 4977 89
all 4978
imp 4979 89
imp 4980 89
imp 4975 4981
imp 4982 89
imp 4983 89
imp 4492 4984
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
= 637 3334
imp 4996 89
all 4997
imp 4998 89
+ 3339 127
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 3331 5008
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
imp 3842 1148
imp 5019 5020
imp 4995 5021
imp 4971 5022
imp 4969 5023
all 5024
all 5025
+ 3332 1
= 5027 1085
imp 5028 89
all 5029
imp 5030 89
= 798 0
imp 5031 5032
+ 1085 1
= 5034 1048
imp 5035 89
all 5036
imp 5037 89
+ 2340 112
= 5039 4485
v n21
s 5041
= 169 5042
imp 5043 89
all 5044
imp 5045 89
imp 5046 297
all 5047
all 5048
s 4692
* 5050 5
s 5051
= 1046 5052
imp 5053 89
all 5054
imp 5055 89
* 1 5052
+ 5057 446
= 17 5058
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
imp 5056 5063
imp 5064 89
imp 5065 89
imp 5049 5066
imp 5067 89
imp 5068 89
imp 258 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
= 637 4890
imp 5078 89
all 5079
imp 5080 89
+ 4895 127
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 4887 5090
imp 5091 89
imp 5092 89
imp 258 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
* 59 1047
= 5102 17
imp 5103 89
imp 1146 5104
imp 5105 89
imp 5106 89
imp 5101 5107
imp 5108 89
imp 5109 89
imp 5077 5110
imp 5111 89
imp 5112 89
imp 5040 5113
imp 5114 89
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
imp 5038 5127
imp 5128 89
imp 5033 5129
imp 5130 89
imp 1146 2000
imp 4520 5132
imp 4484 5133
imp 4448 5134
imp 5131 5135
all 5136
all 5137
all 5138
+ 4493 1
= 5140 1048
imp 5141 89
all 5142
imp 5143 89
imp 5144 1028
+ 1048 1
= 5146 2183
imp 5147 89
all 5148
imp 5149 89
+ 4485 112
= 5151 4449
v n22
s 5153
= 169 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 297
all 5159
all 5160
s 4880
* 5162 5
s 5163
= 1046 5164
imp 5165 89
all 5166
imp 5167 89
* 1 5164
+ 5169 446
= 17 5170
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 5168 5175
imp 5176 89
imp 5177 89
imp 5161 5178
imp 5179 89
imp 5180 89
imp 258 5181
imp 5182 89
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
all 5187
imp 5188 89
= 637 5052
imp 5190 89
all 5191
imp 5192 89
+ 5057 127
= 17 5194
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
imp 5193 5199
imp 5200 89
imp 5201 89
imp 5049 5202
imp 5203 89
imp 5204 89
imp 258 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 89
all 5211
imp 5212 89
imp 5213 1152
imp 5214 89
imp 5215 89
imp 5189 5216
imp 5217 89
imp 5218 89
imp 5152 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
imp 5150 5233
imp 5234 89
imp 5145 5235
imp 5236 89
imp 4617 1252
imp 4593 5238
imp 4557 5239
imp 5237 5240
all 5241
all 5242
all 5243
all 5244
+ 4457 1
= 5246 590
imp 5247 89
all 5248
imp 5249 89
imp 5250 1028
= 1030 2340
imp 5252 89
all 5253
imp 5254 89
= 1035 4558
v n23
s 5257
= 169 5258
imp 5259 89
all 5260
imp 5261 89
imp 5262 297
all 5263
all 5264
s 5042
* 5266 5
s 5267
= 1046 5268
imp 5269 89
all 5270
imp 5271 89
* 1 5268
+ 5273 446
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5272 5279
imp 5280 89
imp 5281 89
imp 5265 5282
imp 5283 89
imp 5284 89
imp 258 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 1155
imp 5294 89
imp 5295 89
imp 5256 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5255 5310
imp 5311 89
imp 5251 5312
imp 5313 89
= 1177 2183
imp 4727 1253
imp 5315 5316
imp 5314 5317
all 5318
all 5319
all 5320
all 5321
all 5322
spec 1262 1222 2532
spec 5323 1022 5324
spec 5245 446 5325
spec 5139 127 5326
spec 5026 3918 5327
spec 4865 3921 5328
spec 4678 5 5329
mp 4544 5330 2532
= 4642 1
+ 597 127
s 5333
+ 765 446
s 5335
= 5336 193
refl 5334
law 5338
subst 5337 5333 765 2532 5339
+ 127 597
+ 51 5341
= 1 5336
= 5336 1
+ 5341 51
+ 446 765
+ 5346 51
= 5347 1
+ 127 4133
+ 446 313
+ 51 1529
= 5350 5351
+ 590 8
+ 5 1030
= 5353 5354
all 5355
spec 34 127 2532
spec 5356 51 5357
spec 5352 597 5358
+ 127 1779
+ 446 1919
= 5361 1529
refl 5360
law 5363
subst 5362 1779 4133 4164 5364
+ 5346 1
+ 446 2131
= 5366 5367
+ 590 5
+ 5369 1
= 5370 5353
all 5371
spec 23 127 2532
spec 5372 597 5373
spec 5368 51 5374
subst 5348 5360 5349 5365 5375
subst 5348 5349 5342 5359 5376
s 5341
= 1 5347
+ 5341 0
s 5380
+ 5346 0
s 5382
= 5383 193
add0 5341
law 5385
refl 5381
law 5387
subst 5384 5380 5341 5386 5388
addS 5341 0
law 5390
subst 5348 5381 5378 5389 5391
refl 5345
law 5393
subst 5379 5345 5378 5392 5394
spec 4162 127 4163
subst 5337 5333 5341 5396 5339
subst 5344 5378 5345 5395 5397
subst 5344 5345 5342 5377 5398
subst 5343 5334 5342 5399 5339
+ 4133 127
+ 4135 446
= 5402 1
+ 51 5333
+ 51 5335
= 5405 313
refl 5404
law 5407
subst 5406 5333 5341 5396 5408
+ 4135 1
+ 51 2131
= 5410 5411
+ 1660 1
+ 51 8
= 5413 5414
all 5415
spec 23 51 2532
spec 5416 597 5417
spec 5412 127 5418
subst 5403 5404 5342 5409 5419
= 4642 2669
refl 4434
law 5422
subst 5421 1022 4133 4183 5423
subst 5332 5401 5342 5420 5424
subst 5332 5342 5334 5400 5425
subst 5332 5334 1222 5340 5426
mp 4435 5331 5427
= 3122 1582
imp 5429 89
all 5430
imp 5431 89
+ 1587 590
= 17 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
imp 5440 89
imp 1580 5441
imp 5442 89
imp 5443 89
imp 258 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
= 740 1087
imp 5453 89
all 5454
imp 5455 89
+ 1092 112
= 17 5457
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
imp 5456 5462
imp 5463 89
imp 5464 89
imp 1083 5465
imp 5466 89
imp 5467 89
imp 258 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
* 1085 112
s 5477
+ 5478 1
= 5479 3203
imp 5480 89
all 5481
imp 5482 89
+ 3208 5477
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 3200 5492
imp 5493 89
imp 5494 89
imp 258 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
imp 5476 5503
spec 888 765 2532
spec 5504 112 5505
mp 5452 5506 2532
mp 4433 5428 5507
= 740 1582
imp 5509 89
all 5510
imp 5511 89
+ 1587 112
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 5520 89
imp 1580 5521
imp 5522 89
imp 5523 89
imp 258 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
* 1450 112
s 5533
+ 5534 1
= 5535 3044
imp 5536 89
all 5537
imp 5538 89
+ 3049 5533
= 17 5540
imp 5541 89
all 5542
imp 5543 89
imp 5544 89
imp 5539 5545
imp 5546 89
imp 5547 89
imp 3041 5548
imp 5549 89
imp 5550 89
imp 258 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5532 5559
spec 888 597 2532
spec 5560 17 5561
mp 1348 5562 2532
mp 4406 5508 5563
mp 3425 5564 2532
subst 4379 3923 3918 5565 4375
subst 3920 3923 3914 4378 5566
* 1187 1
= 3916 5568
= 5333 765
= 4551 765
imp 5571 89
all 5572
imp 5573 89
imp 5574 1917
= 2131 798
imp 5576 89
all 5577
imp 5578 89
= 2136 1084
= 1046 2342
imp 5581 89
all 5582
imp 5583 89
+ 2347 446
= 17 5585
imp 5586 89
all 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 2339 5593
imp 5594 89
imp 5595 89
imp 258 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 2219
imp 5605 89
imp 5606 89
imp 5580 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
all 5619
imp 5620 89
imp 5579 5621
imp 5622 89
imp 5575 5623
imp 5624 89
= 4685 798
imp 5626 89
all 5627
imp 5628 89
imp 5629 2122
= 2288 1036
imp 5631 89
all 5632
imp 5633 89
= 2293 1047
= 169 2295
imp 5636 89
all 5637
imp 5638 89
imp 5639 297
all 5640
all 5641
* 4485 5
s 5643
= 1046 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 446
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5642 5658
imp 5659 89
imp 5660 89
imp 258 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 2367 4757
imp 5670 89
imp 5671 89
imp 5669 5672
imp 5673 89
imp 5674 89
imp 5635 5675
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
imp 5686 89
all 5687
imp 5688 89
imp 5634 5689
imp 5690 89
imp 5630 5691
imp 5692 89
= 5335 798
= 1023 1087
imp 5695 89
all 5696
imp 5697 89
+ 1092 597
= 17 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5698 5704
imp 5705 89
imp 5706 89
imp 1083 5707
imp 5708 89
imp 5709 89
imp 258 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
* 335 597
= 5719 127
imp 3785 5720
imp 5452 5721
imp 5718 5722
imp 5694 5723
imp 5693 5724
= 4872 1036
imp 5726 89
all 5727
imp 5728 89
imp 5729 2279
+ 1036 1
= 5731 1179
imp 5732 89
all 5733
imp 5734 89
+ 1047 112
= 5736 1076
= 169 2445
imp 5738 89
all 5739
imp 5740 89
imp 5741 297
all 5742
all 5743
* 4449 5
s 5745
= 1046 5746
imp 5747 89
all 5748
imp 5749 89
* 1 5746
+ 5751 446
= 17 5752
imp 5753 89
all 5754
imp 5755 89
imp 5756 89
imp 5750 5757
imp 5758 89
imp 5759 89
imp 5744 5760
imp 5761 89
imp 5762 89
imp 258 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
= 637 5644
imp 5772 89
all 5773
imp 5774 89
+ 5649 127
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 5642 5784
imp 5785 89
imp 5786 89
imp 258 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5795 4945
imp 5796 89
imp 5797 89
imp 5771 5798
imp 5799 89
imp 5800 89
imp 5737 5801
imp 5802 89
imp 5803 89
all 5804
imp 5805 89
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
imp 5735 5815
imp 5816 89
imp 5730 5817
imp 5818 89
+ 798 590
= 5820 1036
= 4442 1050
imp 5822 89
all 5823
imp 5824 89
+ 1055 765
= 17 5826
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
imp 5825 5831
imp 5832 89
imp 5833 89
imp 1045 5834
imp 5835 89
imp 5836 89
imp 258 5837
imp 5838 89
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
all 5843
imp 5844 89
= 1147 446
imp 4858 5846
imp 1112 5847
imp 5845 5848
imp 5821 5849
imp 5819 5850
all 5851
= 5034 1179
imp 5853 89
all 5854
imp 5855 89
imp 5856 5032
+ 1179 1
= 5858 1084
imp 5859 89
all 5860
imp 5861 89
+ 1076 112
= 5863 1038
= 169 4879
imp 5865 89
all 5866
imp 5867 89
imp 5868 297
all 5869
all 5870
* 4558 5
s 5872
= 1046 5873
imp 5874 89
all 5875
imp 5876 89
* 1 5873
+ 5878 446
= 17 5879
imp 5880 89
all 5881
imp 5882 89
imp 5883 89
imp 5877 5884
imp 5885 89
imp 5886 89
imp 5871 5887
imp 5888 89
imp 5889 89
imp 258 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
= 637 5746
imp 5899 89
all 5900
imp 5901 89
+ 5751 127
= 17 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5902 5908
imp 5909 89
imp 5910 89
imp 5744 5911
imp 5912 89
imp 5913 89
imp 258 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 5107
imp 5923 89
imp 5924 89
imp 5898 5925
imp 5926 89
imp 5927 89
imp 5864 5928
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
imp 5939 89
all 5940
imp 5941 89
imp 5862 5942
imp 5943 89
imp 5857 5944
imp 5945 89
+ 1036 597
= 5947 1179
= 1046 2185
imp 5949 89
all 5950
imp 5951 89
+ 2190 446
= 17 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 89
imp 2182 5961
imp 5962 89
imp 5963 89
imp 258 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 3842 2000
imp 1998 5973
imp 5972 5974
imp 5948 5975
imp 5946 5976
all 5977
all 5978
= 5146 1084
imp 5980 89
all 5981
imp 5982 89
= 1036 0
imp 5983 5984
+ 1084 1
= 5986 1047
imp 5987 89
all 5988
imp 5989 89
+ 1038 112
= 5991 1937
= 169 5041
imp 5993 89
all 5994
imp 5995 89
imp 5996 297
all 5997
all 5998
* 4692 5
s 6000
= 1046 6001
imp 6002 89
all 6003
imp 6004 89
* 1 6001
+ 6006 446
= 17 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
imp 6014 89
imp 5999 6015
imp 6016 89
imp 6017 89
imp 258 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
imp 6023 89
all 6024
imp 6025 89
= 637 5873
imp 6027 89
all 6028
imp 6029 89
+ 5878 127
= 17 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 6038 89
imp 5871 6039
imp 6040 89
imp 6041 89
imp 258 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
all 6048
imp 6049 89
* 59 1076
= 6051 17
imp 6052 89
imp 1146 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 6026 6059
imp 6060 89
imp 6061 89
imp 5992 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 5990 6076
imp 6077 89
imp 5985 6078
imp 6079 89
imp 1146 2212
imp 2210 6081
imp 5604 6082
imp 5580 6083
imp 6080 6084
all 6085
all 6086
all 6087
+ 2183 1
= 6089 1047
imp 6090 89
all 6091
imp 6092 89
imp 6093 1028
+ 1047 1
= 6095 1076
imp 6096 89
all 6097
imp 6098 89
+ 1937 112
= 6100 2138
= 169 5153
imp 6102 89
all 6103
imp 6104 89
imp 6105 297
all 6106
all 6107
* 4880 5
s 6109
= 1046 6110
imp 6111 89
all 6112
imp 6113 89
* 1 6110
+ 6115 446
= 17 6116
imp 6117 89
all 6118
imp 6119 89
imp 6120 89
imp 6114 6121
imp 6122 89
imp 6123 89
imp 6108 6124
imp 6125 89
imp 6126 89
imp 258 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
all 6133
imp 6134 89
= 637 6001
imp 6136 89
all 6137
imp 6138 89
+ 6006 127
= 17 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
imp 6147 89
imp 5999 6148
imp 6149 89
imp 6150 89
imp 258 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 1152
imp 6160 89
imp 6161 89
imp 6135 6162
imp 6163 89
imp 6164 89
imp 6101 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
imp 6099 6179
imp 6180 89
imp 6094 6181
imp 6182 89
imp 2367 1252
imp 5669 6184
imp 5635 6185
imp 6183 6186
all 6187
all 6188
all 6189
all 6190
+ 2340 1
= 6192 590
imp 6193 89
all 6194
imp 6195 89
imp 6196 1028
= 1030 1038
imp 6198 89
all 6199
imp 6200 89
= 1035 2295
= 169 5257
imp 6203 89
all 6204
imp 6205 89
imp 6206 297
all 6207
all 6208
* 5042 5
s 6210
= 1046 6211
imp 6212 89
all 6213
imp 6214 89
* 1 6211
+ 6216 446
= 17 6217
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 6215 6222
imp 6223 89
imp 6224 89
imp 6209 6225
imp 6226 89
imp 6227 89
imp 258 6228
imp 6229 89
imp 6230 89
all 6231
imp 6232 89
imp 6233 89
all 6234
imp 6235 89
imp 6236 1155
imp 6237 89
imp 6238 89
imp 6202 6239
imp 6240 89
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
imp 6201 6253
imp 6254 89
imp 6197 6255
imp 6256 89
= 1177 1076
imp 5771 1253
imp 6258 6259
imp 6257 6260
all 6261
all 6262
all 6263
all 6264
all 6265
spec 1262 765 2532
spec 6266 597 6267
spec 6191 590 6268
spec 6088 127 6269
spec 5979 112 6270
spec 5852 17 6271
spec 5725 5 6272
mp 5625 6273 2532
mp 5570 6274 2532
mp 5452 6275 2532
mp 1348 6276 2532
mp 3425 6277 2532
refl 3913
law 6279
subst 5569 3912 112 6278 6280
subst 3917 3918 3914 5567 6281
* 5 2883
* 17 3939
* 5 6284
+ 6283 6285
= 1 3916
* 4135 6283
+ 51 798
* 112 597
* 17 6290
* 6289 6291
= 6292 1
* 51 6283
* 765 6283
+ 6294 6295
* 51 6291
* 798 6291
+ 6297 6298
= 6299 1
+ 6283 6295
+ 6291 6298
+ 6291 1
= 6302 6303
= 6298 1
* 765 2883
* 5 6306
* 798 6290
* 17 6308
= 6309 70
= 6308 1
* 17 4218
* 798 597
* 112 6313
= 6314 335
* 798 1
* 1 798
= 6316 6317
spec 66 765 2532
spec 6318 590 6319
refl 6312
law 6321
subst 6315 4218 3939 6320 6322
* 4038 590
* 112 798
* 6325 1
* 112 6316
= 6326 6327
spec 3978 765 3979
spec 6328 590 6329
* 4045 590
* 798 112
* 6332 597
= 6333 2849
spec 6318 17 6319
refl 6331
law 6336
subst 6334 4045 4038 6335 6337
= 1 6333
* 6332 1
* 798 335
= 6340 6341
* 1036 5
* 6343 1
* 1036 59
= 6344 6345
all 6346
spec 86 765 2532
spec 6347 17 6348
spec 6342 590 6349
subst 6339 6331 6306 6350 6337
subst 6311 6331 6324 6338 6351
subst 6311 6324 6312 6330 6352
subst 6311 6312 6284 6323 6353
refl 6307
law 6355
subst 6310 6306 6284 6354 6356
* 5 765
* 6358 2883
* 17 798
* 6360 1
* 17 6316
= 6361 6362
spec 2862 765 2863
spec 6363 2883 6364
* 2761 2883
* 798 17
* 6367 6290
* 1 6290
= 6368 6369
spec 6318 5 6319
refl 6366
law 6372
subst 6370 2761 6358 6371 6373
= 1 6368
* 6367 1
* 798 70
= 6376 6377
spec 6347 5 6348
spec 6378 2883 6379
subst 6375 6366 6295 6380 6373
subst 6305 6366 6359 6374 6381
subst 6305 6359 6307 6365 6382
subst 6305 6307 6285 6357 6383
refl 6301
law 6385
subst 6304 6295 6285 6384 6386
+ 1 6298
= 6299 6388
spec 56 6283 2532
refl 6296
law 6391
subst 6389 6294 6283 6390 6392
subst 6300 6301 6286 6387 6393
* 6289 1
+ 55 6316
= 6395 6396
spec 2646 765 2647
spec 6397 6283 6398
subst 6293 6296 6286 6394 6399
* 4135 3912
* 6289 3915
= 6402 6395
= 3915 1
* 3937 590
spec 4247 590 4248
= 3915 2849
refl 3912
law 6408
subst 6407 69 3937 4126 6409
subst 6404 6405 6283 6406 6410
refl 6401
law 6412
subst 6403 3912 6283 6411 6413
* 1 3915
= 3916 6415
= 1187 1
+ 1 798
= 2288 6418
spec 15 765 2532
spec 6419 51 6420
= 1 1714
= 1714 1
+ 798 0
s 6424
= 6425 193
add0 765
law 6427
refl 4170
law 6429
subst 6426 4169 765 6428 6430
addS 765 0
law 6432
subst 6423 4170 1222 6431 6433
refl 1919
law 6435
subst 6422 1919 1222 6434 6436
subst 6417 1919 4135 6421 6437
subst 6416 1222 4135 6438 6280
subst 3917 6401 6288 6414 6439
subst 3917 6288 6286 6400 6440
subst 6287 3913 6286 6441 6280
* 3940 3937
* 597 798
+ 597 6444
* 6445 3941
= 6446 1
* 590 3937
* 3939 3937
+ 6448 6449
* 597 3941
* 6444 3941
+ 6451 6452
= 6453 1
+ 6283 6449
+ 6291 6452
= 6456 6303
= 6452 1
* 5 4038
* 590 6459
* 17 6325
* 597 6461
= 6462 1
* 590 4038
* 5 6464
* 597 6325
* 17 6466
= 6467 70
= 6466 1
* 2883 765
* 6290 1
* 112 2848
= 6471 6472
spec 3978 590 3979
spec 6473 765 6474
* 2891 765
* 597 112
* 6477 798
= 6478 6317
spec 2850 17 2851
refl 6476
law 6481
subst 6479 2891 2883 6480 6482
= 1 6478
* 6477 1
* 597 335
= 6485 6486
* 2761 1
* 765 59
= 6488 6489
all 6490
spec 86 590 2532
spec 6491 17 6492
spec 6487 765 6493
subst 6484 6476 6464 6494 6482
subst 6469 6476 6470 6483 6495
subst 6469 6470 6284 6475 6496
refl 6465
law 6498
subst 6468 6464 6284 6497 6499
* 2840 4038
spec 2858 4038 2864
* 2709 4038
* 2715 6325
* 1 6325
= 6504 6505
refl 6503
law 6507
subst 6506 2709 2840 2868 6508
= 1 6504
* 597 70
= 2728 6511
spec 6491 5 6492
spec 6512 4038 6513
subst 6510 6503 6460 6514 6508
subst 6463 6503 6501 6509 6515
subst 6463 6501 6465 6502 6516
subst 6463 6465 6285 6500 6517
* 765 3937
* 590 6519
* 798 3941
* 597 6521
= 6522 2848
= 6521 1
* 5 4045
* 17 6332
= 6526 70
refl 6525
law 6528
subst 6527 4045 4038 6335 6529
* 6358 17
spec 6363 17 6364
* 2761 17
* 6367 112
= 6534 4047
refl 6533
law 6536
subst 6535 2761 6358 6371 6537
= 1 6534
spec 6378 17 6379
subst 6539 6533 6519 6540 6537
subst 6524 6533 6531 6538 6541
subst 6524 6531 6525 6532 6542
subst 6524 6525 6459 6530 6543
refl 6520
law 6545
subst 6523 6519 6459 6544 6546
* 6444 1
* 597 6316
= 6548 6549
spec 6491 765 6492
spec 6550 3937 6551
subst 6458 6520 6460 6547 6552
subst 6458 6460 6285 6518 6553
refl 6455
law 6555
subst 6457 6449 6285 6554 6556
+ 1 6452
= 6453 6558
= 6451 1
* 5 2891
* 17 6477
= 6562 70
refl 6561
law 6564
subst 6563 2891 2883 6480 6565
* 2840 17
spec 2858 17 2864
* 2709 17
* 2715 112
= 6570 4047
refl 6569
law 6572
subst 6571 2709 2840 2868 6573
= 1 6570
spec 6512 17 6513
subst 6575 6569 6448 6576 6573
subst 6560 6569 6567 6574 6577
subst 6560 6567 6561 6568 6578
subst 6560 6561 6283 6566 6579
refl 6450
law 6581
subst 6559 6448 6283 6580 6582
subst 6454 6455 6286 6557 6583
* 6445 1
+ 2848 6548
= 6585 6586
+ 765 5
* 6588 1
+ 4029 59
= 6589 6590
all 6591
spec 80 590 2532
spec 6592 3939 6593
spec 6587 3937 6594
subst 6447 6450 6286 6584 6595
* 3940 69
* 6445 430
= 6598 6585
refl 6597
law 6600
subst 6599 69 3937 4126 6601
= 3910 4130
= 3891 1
* 4135 590
* 6289 597
= 6606 1
* 51 590
+ 6608 4218
* 51 597
+ 6610 6313
= 6611 1
+ 590 4218
+ 597 6313
= 6614 1928
refl 6613
law 6616
subst 6615 4218 3939 6320 6617
+ 1 6313
= 6611 6619
spec 56 590 2532
refl 6609
law 6622
subst 6620 6608 590 6621 6623
subst 6612 6613 3940 6618 6624
spec 6397 590 6398
subst 6607 6609 3940 6625 6626
= 3891 2849
refl 3885
law 6629
subst 6628 1222 4135 6438 6630
subst 6604 6605 3940 6627 6631
* 3885 69
refl 6633
law 6634
subst 6603 3885 3940 6632 6635
subst 3911 6597 6443 6602 6636
subst 3911 6443 6286 6596 6637
subst 3911 6286 3913 6442 6638
subst 3911 3913 3914 6282 6639
subst 3909 69 193 2532 6640
mp 3890 3906 6641
mp 3887 2532 6642
intro 6643
gen 6644
mp 3803 3884 6645
intro 6646
dne 6647
mp 3800 2532 6648
intro 6649
gen 6650
mp 3796 3797 6651
intro 6652
dne 6653
mp 3794 2532 6654
intro 6655
gen 6656
mp 3787 3788 6657
intro 6658
dne 6659
mp 3791 2532 6660
intro 6661
gen 6662
mp 3787 3788 6663
intro 6664
dne 6665
mp 3761 2532 6666
intro 6667
gen 6668
mp 1310 3759 6669
intro 6670
dne 6671
mp 1512 2532 6672
intro 6673
= 646 3760
= 1 17
imp 2964 191
imp 2995 1272
imp 6678 89
imp 6679 89
imp 2092 6680
imp 6681 89
imp 6682 89
imp 2971 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 2969 6697
imp 6698 89
imp 6677 6699
imp 6700 89
imp 6701 191
imp 2964 6702
= 3122 17
imp 6704 89
all 6705
imp 6706 89
imp 6707 191
= 25 590
imp 6709 89
all 6710
imp 6711 89
= 1177 798
imp 3156 1275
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
imp 6734 191
imp 6707 6735
all 6736
spec 1300 112 2532
spec 6737 17 6738
spec 6703 5 6739
mp 1305 6740 2532
mp 1402 6741 2532
refl 5
law 6743
subst 6676 5 0 6742 6744
* 636 0
= 6746 3118
= 1 5
imp 3117 191
imp 3031 6749
= 3182 17
imp 6751 89
all 6752
imp 6753 89
imp 6754 191
= 25 848
imp 6756 89
all 6757
imp 6758 89
= 1177 1187
imp 3228 1275
imp 6761 89
imp 6762 89
imp 6760 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 89
all 6775
imp 6776 89
imp 6759 6777
imp 6778 89
imp 6755 6779
imp 6780 89
imp 6781 191
imp 6754 6782
all 6783
spec 1300 380 2532
spec 6784 168 6785
spec 6750 1 6786
= 3027 6
imp 6788 89
all 6789
imp 6790 89
imp 3750 6791
spec 175 380 2532
spec 6792 17 6793
mp 1305 6794 2532
mp 1407 6787 6795
mp 1509 6796 2532
refl 1
law 6798
subst 6748 1 0 6797 6799
= 6746 1
* 0 168
* 0 380
= 1 6803
= 6803 1
* 0 1642
spec 49 1642 2532
= 6803 48
refl 6802
law 6809
subst 6808 168 1642 3480 6810
subst 6805 6806 0 6807 6811
subst 6804 6802 0 6812 6810
* 1859 0
mul0 1859
law 6815
* 1 0
= 6746 6817
* 380 0
refl 6819
law 6820
subst 6818 380 1859 2830 6821
subst 6801 6814 0 6816 6822
subst 6801 0 6802 6813 6823
subst 6747 0 1 6800 6824
subst 6675 0 5 6745 6825
mp 1512 2532 6826
intro 6827
mp 3746 6674 6828
intro 6829
dne 6830
intro 6831
intro 6832
gen 6833
gen 6834
gen 6835
gen 6836
mp 1518 3745 6837
intro 6838
mp 1268 2532 2532
intro 6840
intro 6841
mp 1295 2532 6842
intro 6843
dne 6844
mp 1267 6845 2532
intro 6846
intro 6847
gen 6848
gen 6849
gen 6850
mp 1301 6839 6851
intro 6852
mp 1173 2532 2532
intro 6854
intro 6855
mp 1175 2532 6856
intro 6857
dne 6858
spec 1032 112 2532
mp 1178 6860 2532
intro 6861
mp 1034 6859 6862
* 69 446
= 6864 112
* 430 590
= 6866 127
* 127 112
* 6868 597
= 6869 446
* 1643 765
= 6871 590
* 1520 798
= 6873 1
= 1 597
= 4551 1050
imp 6876 89
all 6877
imp 6878 89
+ 1055 798
= 17 6880
imp 6881 89
all 6882
imp 6883 89
imp 6884 89
imp 6879 6885
imp 6886 89
imp 6887 89
imp 1045 6888
imp 6889 89
imp 6890 89
imp 258 6891
imp 6892 89
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
= 4685 2185
imp 6900 89
all 6901
imp 6902 89
+ 2190 1036
= 17 6904
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
imp 6903 6909
imp 6910 89
imp 6911 89
imp 2182 6912
imp 6913 89
imp 6914 89
imp 258 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
all 6921
imp 6922 89
= 740 2185
imp 6924 89
all 6925
imp 6926 89
+ 2190 112
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 2182 6936
imp 6937 89
imp 6938 89
imp 258 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
= 597 1
imp 6947 6948
imp 6923 6949
= 740 2342
imp 6951 89
all 6952
imp 6953 89
+ 2347 112
= 17 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6954 6960
imp 6961 89
imp 6962 89
imp 2339 6963
imp 6964 89
imp 6965 89
imp 258 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 104
imp 2367 6975
all 6976
spec 1020 1036 2532
spec 6977 590 6978
spec 6950 17 6979
mp 6899 6980 2532
mp 1075 6981 2532
refl 590
law 6983
subst 6875 590 17 6982 6984
* 2651 798
= 6986 112
= 4442 1087
imp 6988 89
all 6989
imp 6990 89
+ 1092 765
= 17 6992
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6991 6997
imp 6998 89
imp 6999 89
imp 1083 7000
imp 7001 89
imp 7002 89
imp 258 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
all 7009
imp 7010 89
= 740 1050
imp 7012 89
all 7013
imp 7014 89
+ 1055 112
= 17 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 7015 7021
imp 7022 89
imp 7023 89
imp 1045 7024
imp 7025 89
imp 7026 89
imp 258 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
= 590 1
imp 7035 7036
imp 6899 7037
imp 6947 104
imp 2210 7039
all 7040
spec 1020 798 2532
spec 7041 446 7042
spec 7038 5 7043
mp 7011 7044 2532
mp 1112 7045 2532
subst 3540 446 5 7046 3542
* 70 798
= 7048 112
= 1 446
= 1023 1323
imp 7051 89
all 7052
imp 7053 89
+ 1328 597
= 17 7055
imp 7056 89
all 7057
imp 7058 89
imp 7059 89
imp 7054 7060
imp 7061 89
imp 7062 89
imp 1320 7063
imp 7064 89
imp 7065 89
imp 258 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
= 4442 1582
imp 7075 89
all 7076
imp 7077 89
+ 1587 765
= 17 7079
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
imp 7078 7084
imp 7085 89
imp 7086 89
imp 1580 7087
imp 7088 89
imp 7089 89
imp 258 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
= 446 1
imp 5532 7099
imp 7098 7100
imp 5476 104
imp 1112 7102
all 7103
spec 1020 597 2532
spec 7104 127 7105
spec 7101 1 7106
mp 7074 7107 2532
imp 589 297
all 7109
all 7110
s 1510
= 637 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 127
= 17 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
imp 7125 89
imp 7111 7126
imp 7127 89
imp 7128 89
imp 258 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
+ 798 597
= 1035 7138
= 2807 4161
= 127 765
imp 7140 7141
= 2669 13
= 446 5
imp 7143 7144
all 7145
spec 46 112 2532
spec 7146 597 7147
spec 7142 798 7148
+ 1036 127
= 7150 1
+ 1036 765
= 1 7152
refl 7138
law 7154
subst 7153 7138 1036 2532 7155
subst 7151 1036 7138 7156 2532
mp 7139 7149 7157
subst 7137 112 597 7158 2532
mp 3842 7108 7159
refl 127
law 7161
subst 7050 127 1 7160 7162
subst 7049 1 127 7163 2532
subst 6987 5 446 7047 7164
subst 6874 17 590 6985 7165
intro 7166
mp 1148 2532 2532
intro 7168
intro 7169
mp 1150 2532 7170
intro 7171
dne 7172
mp 1148 7167 7173
intro 7174
mp 1146 2532 2532
intro 7176
intro 7177
mp 1150 2532 7178
intro 7179
dne 7180
mp 1146 7175 7181
intro 7182
mp 1151 2532 2532
intro 7184
intro 7185
mp 1153 2532 7186
intro 7187
dne 7188
mp 1151 7183 7189
intro 7190
mp 1112 2532 2532
intro 7192
intro 7193
mp 1153 2532 7194
intro 7195
dne 7196
mp 1112 7191 7197
intro 7198
mp 1154 2532 2532
intro 7200
intro 7201
mp 1156 2532 7202
intro 7203
dne 7204
mp 1154 7199 7205
intro 7206
mp 1075 2532 2532
intro 7208
intro 7209
mp 1156 2532 7210
intro 7211
dne 7212
mp 1075 7207 7213
intro 7214
mp 1157 2532 2532
intro 7216
intro 7217
mp 1159 2532 7218
intro 7219
dne 7220
mp 1157 7215 7221
intro 7222
mp 1037 2532 2532
intro 7224
intro 7225
mp 1159 2532 7226
intro 7227
dne 7228
mp 1037 7223 7229
intro 7230
mp 1160 7231 2532
mp 6872 2532 7232
intro 7233
gen 7234
mp 1162 2532 7235
intro 7236
dne 7237
mp 6870 2532 7238
intro 7239
gen 7240
mp 1165 2532 7241
intro 7242
dne 7243
mp 6867 2532 7244
intro 7245
gen 7246
mp 1168 2532 7247
intro 7248
dne 7249
mp 6865 2532 7250
intro 7251
gen 7252
mp 1171 6863 7253
intro 7254
dne 7255
intro 7256
intro 7257
intro 7258
intro 7259
intro 7260
gen 7261
gen 7262
gen 7263
gen 7264
gen 7265
gen 7266
gen 7267
mp 1263 6853 7268
intro 7269
= 169 1022
imp 7271 89
all 7272
imp 7273 89
imp 7274 297
all 7275
all 7276
* 3026 5
s 7278
= 637 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 127
= 17 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
imp 7292 89
imp 7277 7293
imp 7294 89
imp 7295 89
imp 258 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
all 7302
imp 7303 89
= 740 7279
imp 7305 89
all 7306
imp 7307 89
+ 7284 112
= 17 7309
imp 7310 89
all 7311
imp 7312 89
imp 7313 89
imp 7308 7314
imp 7315 89
imp 7316 89
imp 7277 7317
imp 7318 89
imp 7319 89
imp 258 7320
imp 7321 89
imp 7322 89
all 7323
imp 7324 89
imp 7325 89
all 7326
imp 7327 89
imp 7328 104
imp 7304 7329
all 7330
all 7331
imp 1020 7332
all 7333
= 637 245
imp 7335 89
all 7336
imp 7337 89
+ 250 127
= 17 7339
imp 7340 89
all 7341
imp 7342 89
imp 7343 89
imp 7338 7344
imp 7345 89
imp 7346 89
imp 300 7347
imp 7348 89
imp 7349 89
imp 258 7350
imp 7351 89
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
all 7356
imp 7357 89
imp 917 104
imp 7358 7359
all 7360
all 7361
ind 1020
= 17 1
spec 919 1 2532
mp 917 7365 2532
subst 6748 1 51 7366 6799
spec 919 5 2532
mp 7358 7368 2532
subst 7364 51 1 7367 7369
intro 7370
intro 7371
gen 7372
gen 7373
mp 7362 7363 7374
= 17 385
imp 7376 89
imp 1146 7377
imp 7378 89
imp 7379 89
all 7380
= 169 1222
imp 7382 89
all 7383
imp 7384 89
imp 7385 297
all 7386
all 7387
* 3181 5
s 7389
= 740 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 112
= 17 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
imp 7403 89
imp 7388 7404
imp 7405 89
imp 7406 89
imp 258 7407
imp 7408 89
imp 7409 89
all 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
= 5 646
imp 7416 89
imp 3871 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7415 7422
spec 988 17 2532
spec 7423 5 7424
mp 7304 7425 2532
= 17 646
imp 7427 89
imp 3871 7428
imp 7429 89
imp 7430 89
all 7431
= 637 7390
imp 7433 89
all 7434
imp 7435 89
+ 7395 127
= 17 7437
imp 7438 89
all 7439
imp 7440 89
imp 7441 89
imp 7436 7442
imp 7443 89
imp 7444 89
imp 7388 7445
imp 7446 89
imp 7447 89
imp 258 7448
imp 7449 89
imp 7450 89
all 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
= 169 1187
imp 7457 89
all 7458
imp 7459 89
imp 7460 297
all 7461
all 7462
* 3313 5
s 7464
= 740 7465
imp 7466 89
all 7467
imp 7468 89
* 1 7465
+ 7470 112
= 17 7471
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 7469 7476
imp 7477 89
imp 7478 89
imp 7463 7479
imp 7480 89
imp 7481 89
imp 258 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
* 638 1
= 5 7491
imp 7492 89
imp 3785 7493
imp 7494 89
imp 7495 89
all 7496
imp 7497 89
imp 7490 7498
spec 988 112 2532
spec 7499 5 7500
mp 7456 7501 2532
= 112 17
* 638 17
= 7504 1
= 1 112
mp 7427 2532 2532
intro 7507
intro 7508
mp 7429 2532 7509
intro 7510
dne 7511
refl 17
law 7513
subst 7506 17 646 7512 7514
= 7504 7491
= 1046 1224
imp 7517 89
all 7518
imp 7519 89
+ 1229 446
= 17 7521
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 7520 7526
imp 7527 89
imp 7528 89
imp 1221 7529
imp 7530 89
imp 7531 89
imp 258 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 3785 7364
imp 7540 7541
imp 4858 104
imp 1372 7543
all 7544
spec 7545 5 2532
spec 7542 1 7546
= 112 643
imp 7548 89
imp 3425 7549
mp 3425 2532 2532
intro 7551
intro 7552
mp 7550 2532 7553
intro 7554
dne 7555
mp 3425 7547 7556
mp 3871 2532 2532
intro 7558
intro 7559
mp 7429 2532 7560
intro 7561
dne 7562
mp 3871 7557 7563
refl 643
law 7565
subst 7516 5 1 7564 7566
subst 7505 646 17 7515 7567
mp 7548 2532 2532
intro 7569
intro 7570
mp 7550 2532 7571
intro 7572
dne 7573
subst 3538 643 17 7568 7574
mp 7503 2532 7575
intro 7576
gen 7577
mp 7432 7502 7578
intro 7579
dne 7580
mp 37 2532 7581
intro 7582
gen 7583
mp 7381 7426 7584
intro 7585
dne 7586
intro 7587
intro 7588
gen 7589
gen 7590
intro 7591
gen 7592
mp 7334 7375 7593
mp 1021 7270 7594
intro 7595
imp 944 326
all 7597
imp 991 7598
all 7599
imp 917 326
all 7601
ind 991
spec 317 0 2532
subst 326 51 1 7367 7604
intro 7605
gen 7606
mp 7602 7603 7607
= 5 385
imp 7609 89
imp 1146 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
imp 7328 7615
spec 988 5 2532
spec 7616 1 7617
mp 944 7618 2532
subst 6676 5 979 2532 6744
= 313 380
imp 7621 89
all 7622
imp 7623 89
= 313 636
imp 7625 89
all 7626
imp 7627 89
= 313 643
imp 7629 89
all 7630
imp 7631 89
imp 326 7632
imp 7628 7633
spec 333 168 2532
spec 7634 1 7635
spec 317 17 2532
mp 7624 7636 7637
imp 1146 326
spec 7639 1 2532
mp 978 7640 2532
mp 326 7638 7641
subst 326 979 5 7620 7642
intro 7643
mp 980 2532 2532
intro 7645
intro 7646
mp 982 2532 7647
intro 7648
dne 7649
mp 980 7644 7650
intro 7651
mp 978 2532 2532
intro 7653
intro 7654
mp 982 2532 7655
intro 7656
dne 7657
mp 978 7652 7658
intro 7659
mp 983 7660 2532
mp 322 2532 7661
intro 7662
gen 7663
mp 985 7619 7664
intro 7665
dne 7666
intro 7667
gen 7668
intro 7669
gen 7670
mp 7600 7608 7671
mp 992 7596 7672
intro 7673
imp 7381 89
= 112 646
imp 7676 89
imp 3871 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
s 7504
= 7 7683
imp 7684 89
all 7685
imp 7686 89
* 1 7683
+ 7688 5
= 112 7689
imp 7690 89
all 7691
imp 7692 89
imp 7693 89
imp 7687 7694
imp 7695 89
imp 7696 89
all 7697
= 446 270
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
imp 268 7703
imp 7704 89
imp 7705 89
all 7706
imp 7707 89
all 7708
spec 417 5 2532
spec 7709 1 7710
spec 415 112 7711
= 127 7491
imp 7713 89
imp 3785 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
spec 7717 1 2532
= 127 251
imp 7721 89
all 7722
imp 7723 89
imp 7724 89
imp 249 7725
imp 7726 89
= 590 270
imp 7728 89
all 7729
imp 7730 89
imp 7731 89
imp 268 7732
imp 7733 89
= 590 289
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 287 7739
imp 7740 89
imp 7734 7741
imp 1116 7742
all 7743
all 7744
= 169 1121
imp 7746 89
all 7747
imp 7748 89
+ 1126 17
= 127 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 7757 89
imp 7745 7758
imp 7759 89
imp 7760 89
imp 7727 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
spec 3869 17 2532
s 4341
= 243 7768
imp 7769 89
all 7770
imp 7771 89
* 1 7768
+ 7773 51
= 112 7774
imp 7775 89
all 7776
imp 7777 89
imp 7778 89
imp 7772 7779
imp 7780 89
* 281 127
s 7782
= 280 7783
imp 7784 89
all 7785
imp 7786 89
* 1 7783
+ 7788 278
= 446 7789
imp 7790 89
all 7791
imp 7792 89
imp 7793 89
imp 7787 7794
imp 7795 89
imp 822 7796
imp 948 7797
all 7798
all 7799
imp 7800 7697
imp 7801 89
imp 7802 89
imp 7781 7803
imp 7804 89
spec 7764 5 2532
mp 7781 2532 2532
= 740 1222
imp 7808 89
all 7809
imp 7810 89
= 7 462
imp 7812 89
all 7813
imp 7814 89
* 1 462
+ 7816 5
= 590 7817
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 7815 7822
imp 7823 89
+ 7112 1
s 380
* 7826 446
s 7827
= 7825 7828
imp 7829 89
all 7830
imp 7831 89
* 1 7828
+ 7833 1510
= 590 7834
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
imp 7832 7839
imp 7840 89
imp 7824 7841
imp 7811 7842
* 281 590
s 7844
= 280 7845
imp 7846 89
all 7847
imp 7848 89
* 1 7845
+ 7850 278
= 597 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7849 7856
imp 7857 89
imp 606 7858
imp 7460 7859
all 7860
spec 7861 5 2532
spec 7843 1 7862
= 1928 1022
imp 7864 89
all 7865
imp 7866 89
= 740 765
imp 7868 89
all 7869
imp 7870 89
= 2131 5
imp 7872 89
all 7873
imp 7874 89
= 740 5
imp 7876 89
all 7877
imp 7878 89
imp 7875 7879
imp 7871 7880
= 637 17
imp 7882 89
all 7883
imp 7884 89
= 637 5
imp 7886 89
all 7887
imp 7888 89
imp 108 7889
imp 7885 7890
all 7891
spec 125 6 2532
spec 7892 590 7893
spec 7881 848 7894
mp 948 7895 2532
spec 102 590 2532
mp 7867 7896 7897
mp 7274 7863 7898
mp 822 7899 2532
intro 7900
intro 7901
gen 7902
gen 7903
mp 7800 2532 7904
mp 7696 7905 2532
intro 7906
mp 7802 7807 7907
intro 7908
mp 7805 7806 7909
intro 7910
mp 7766 7767 7911
intro 7912
mp 3871 2532 7913
+ 953 1
* 3026 17
s 7916
= 7915 7917
imp 7918 89
all 7919
imp 7920 89
* 1 7917
+ 7922 952
= 112 7923
imp 7924 89
all 7925
imp 7926 89
imp 7927 89
imp 7921 7928
imp 7929 89
= 637 7917
imp 7931 89
all 7932
imp 7933 89
+ 7922 127
= 112 7935
imp 7936 89
all 7937
imp 7938 89
imp 7939 89
imp 7934 7940
imp 7941 89
* 3181 112
s 7943
= 1046 7944
imp 7945 89
all 7946
imp 7947 89
* 1 7944
+ 7949 446
= 127 7950
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 7948 7955
imp 7956 89
= 7 7944
imp 7958 89
all 7959
imp 7960 89
+ 7949 5
= 127 7962
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7961 7967
imp 7968 89
imp 7969 3538
imp 7957 7970
* 3313 127
s 7972
= 169 7973
imp 7974 89
all 7975
imp 7976 89
* 1 7973
+ 7978 17
= 446 7979
imp 7980 89
all 7981
imp 7982 89
imp 7983 89
imp 7977 7984
imp 7985 89
= 7 7973
imp 7987 89
all 7988
imp 7989 89
+ 7978 5
= 446 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7990 7996
imp 7997 89
imp 7998 104
imp 7986 7999
all 8000
= 169 462
imp 8002 89
all 8003
imp 8004 89
+ 7816 17
= 590 8006
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
imp 8005 8011
imp 8012 89
imp 7824 104
imp 8013 8014
all 8015
all 8016
= 597 540
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 538 8022
imp 8023 89
= 597 692
imp 8025 89
all 8026
imp 8027 89
imp 8028 89
imp 691 8029
imp 8030 89
imp 8031 104
imp 8024 8032
all 8033
all 8034
all 8035
spec 705 17 2532
spec 8036 5 8037
spec 8017 636 8038
spec 8001 112 8039
spec 7971 646 8040
mp 7942 8041 2532
= 1046 638
imp 8043 89
all 8044
imp 8045 89
= 3122 848
imp 8047 89
all 8048
imp 8049 89
* 848 112
s 8051
= 7 8052
imp 8053 89
all 8054
imp 8055 89
* 1 8052
+ 8057 5
= 127 8058
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
imp 8056 8063
imp 8064 89
+ 1121 1
= 8066 7944
imp 8067 89
all 8068
imp 8069 89
+ 7949 1120
= 127 8071
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8070 8076
imp 8077 89
imp 8065 8078
imp 8050 8079
imp 7274 7797
all 8081
spec 8082 127 2532
spec 8080 1 8083
spec 92 636 2532
mp 8046 8084 8085
mp 7696 8086 2532
mp 7930 8042 8087
mp 7676 7914 8088
intro 8089
mp 7679 7720 8090
intro 8091
mp 7719 2532 8092
intro 8093
gen 8094
mp 7698 7712 8095
intro 8096
dne 8097
intro 8098
mp 932 2532 2532
intro 8100
intro 8101
mp 934 2532 8102
intro 8103
dne 8104
mp 932 8099 8105
intro 8106
mp 855 2532 2532
intro 8108
intro 8109
mp 934 2532 8110
intro 8111
dne 8112
mp 855 8107 8113
intro 8114
mp 935 2532 2532
intro 8116
intro 8117
mp 937 2532 8118
intro 8119
dne 8120
mp 935 8115 8121
intro 8122
mp 258 2532 2532
intro 8124
intro 8125
mp 937 2532 8126
intro 8127
dne 8128
mp 258 8123 8129
intro 8130
mp 938 8131 2532
mp 7682 2532 8132
intro 8133
gen 8134
mp 940 2532 8135
intro 8136
dne 8137
mp 7675 2532 8138
intro 8139
gen 8140
mp 943 2532 8141
intro 8142
dne 8143
intro 8144
gen 8145
gen 8146
mp 989 7674 8147
intro 8148
= 5 51
= 17 51
= 637 7768
imp 8152 89
all 8153
imp 8154 89
+ 7773 127
= 112 8156
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 8155 8161
imp 8162 89
= 7 7768
imp 8164 89
all 8165
imp 8166 89
+ 7773 5
= 112 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8167 8173
imp 8174 89
= 112 1
imp 8175 8176
imp 8163 8177
s 4343
= 169 8179
imp 8180 89
all 8181
imp 8182 89
* 1 8179
+ 8184 17
= 127 8185
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 8183 8190
imp 8191 89
= 7 8179
imp 8193 89
all 8194
imp 8195 89
+ 8184 5
= 127 8197
imp 8198 89
all 8199
imp 8200 89
imp 8201 89
imp 8196 8202
imp 8203 89
imp 8204 104
imp 8192 8205
all 8206
= 590 540
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 538 8212
imp 8213 89
= 590 692
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 691 8219
imp 8220 89
imp 8221 104
imp 8214 8222
all 8223
all 8224
all 8225
spec 705 5 2532
spec 8226 1 8227
spec 703 0 8228
spec 8207 17 8229
spec 8178 51 8230
mp 905 8231 2532
mp 258 8232 2532
intro 8233
mp 905 2532 2532
intro 8235
intro 8236
mp 907 2532 8237
intro 8238
dne 8239
mp 905 8234 8240
intro 8241
mp 300 2532 2532
intro 8243
intro 8244
mp 907 2532 8245
intro 8246
dne 8247
mp 300 8242 8248
intro 8249
mp 908 2532 2532
intro 8251
intro 8252
mp 910 2532 8253
intro 8254
dne 8255
mp 908 8250 8256
intro 8257
mp 910 2532 8126
intro 8259
dne 8260
mp 258 8258 8261
intro 8262
mp 911 8263 2532
mp 8151 2532 8264
intro 8265
gen 8266
mp 913 2532 8267
intro 8268
dne 8269
mp 8150 2532 8270
intro 8271
gen 8272
mp 916 2532 8273
intro 8274
dne 8275
intro 8276
gen 8277
mp 920 8149 8278
intro 8279
imp 944 89
all 8281
imp 8282 89
imp 892 8283
all 8284
imp 917 89
all 8286
imp 8287 89
ind 892
spec 8286 51 2532
mp 312 8290 2532
intro 8291
mp 8288 8289 8292
imp 7328 89
all 8294
imp 8295 89
spec 8294 58 2532
s 3789
+ 8298 1
= 8299 7279
imp 8300 89
all 8301
imp 8302 89
+ 7284 3789
= 17 8304
imp 8305 89
all 8306
imp 8307 89
imp 8308 89
imp 8303 8309
imp 8310 89
imp 8311 89
imp 7277 8312
imp 8313 89
imp 8314 89
imp 258 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 978 8323
spec 888 5 2532
spec 8324 1 8325
mp 847 8326 2532
mp 886 8297 8327
intro 8328
mp 8296 2532 8329
intro 8330
gen 8331
mp 891 2532 8332
intro 8333
dne 8334
intro 8335
gen 8336
mp 8285 8293 8337
mp 893 8280 8338
intro 8339
* 638 127
s 8341
+ 8342 1
= 8343 7279
imp 8344 89
all 8345
imp 8346 89
+ 7284 8341
= 17 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8347 8353
imp 8354 89
imp 8355 89
imp 7277 8356
imp 8357 89
imp 8358 89
imp 258 8359
imp 8360 89
imp 8361 89
all 8362
imp 8363 89
imp 8364 89
all 8365
imp 8366 89
* 848 446
s 8368
+ 8369 1
= 8370 7390
imp 8371 89
all 8372
imp 8373 89
+ 7395 8368
= 17 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8374 8380
imp 8381 89
imp 8382 89
imp 7388 8383
imp 8384 89
imp 8385 89
imp 258 8386
imp 8387 89
imp 8388 89
all 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
= 7 459
imp 8395 89
all 8396
imp 8397 89
* 1 459
+ 8399 5
= 590 8400
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
imp 8398 8405
imp 8406 89
imp 8407 277
imp 7385 8408
all 8409
all 8410
imp 8411 89
imp 8382 8412
imp 8413 89
imp 8414 89
all 8415
imp 8416 89
imp 8417 89
all 8418
imp 606 277
imp 7460 8420
all 8421
all 8422
imp 8423 89
imp 7478 8424
imp 8425 89
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
all 8430
imp 8431 89
* 380 17
= 798 767
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 764 8438
imp 8439 89
imp 8440 277
imp 758 8441
all 8442
all 8443
imp 8444 89
imp 754 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
all 8451
imp 8452 89
all 8453
all 8454
spec 790 5 2532
spec 8455 1 8456
spec 788 380 8457
spec 8432 8433 8458
* 1022 590
s 8460
+ 8461 1
= 8462 7465
imp 8463 89
all 8464
imp 8465 89
+ 7470 8460
= 17 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8466 8472
imp 8473 89
imp 8474 89
imp 7463 8475
imp 8476 89
imp 8477 89
imp 258 8478
imp 8479 89
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
all 8484
imp 8485 89
= 169 1321
imp 8487 89
all 8488
imp 8489 89
imp 8490 297
all 8491
all 8492
* 1222 597
s 8494
+ 8495 1
s 1222
* 8497 5
s 8498
= 8496 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 8494
= 17 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
imp 8512 89
imp 8493 8513
imp 8514 89
imp 8515 89
imp 258 8516
imp 8517 89
imp 8518 89
all 8519
imp 8520 89
imp 8521 89
all 8522
imp 8523 89
= 112 251
imp 8525 89
all 8526
imp 8527 89
imp 8528 89
imp 249 8529
imp 8530 89
= 446 289
imp 8532 89
all 8533
imp 8534 89
imp 8535 89
imp 287 8536
imp 8537 89
imp 7705 8538
imp 7460 8539
all 8540
all 8541
= 112 8467
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8466 8547
imp 8548 89
imp 8549 89
imp 8542 8550
imp 8551 89
imp 8552 89
imp 8531 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
spec 8522 5 2532
spec 8556 1 2532
= 243 8179
imp 8561 89
all 8562
imp 8563 89
+ 8184 51
= 127 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8564 8570
imp 8571 89
= 313 848
imp 8573 89
all 8574
imp 8575 89
= 313 1022
imp 8577 89
all 8578
imp 8579 89
s 2617
= 7 8581
imp 8582 89
all 8583
imp 8584 89
* 1 8581
+ 8586 5
= 446 8587
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 8585 8592
imp 8593 89
imp 8594 8175
imp 8580 8595
spec 8410 0 2532
spec 8596 51 8597
spec 317 446 2532
mp 8576 8598 8599
mp 8572 8600 2532
mp 258 2532 8601
= 5 597
imp 8603 89
* 281 446
s 8605
= 280 8606
imp 8607 89
all 8608
imp 8609 89
* 1 8606
+ 8611 278
= 590 8612
imp 8613 89
all 8614
imp 8615 89
imp 8616 89
imp 8610 8617
imp 8618 89
+ 281 1
= 8620 1222
imp 8621 89
all 8622
imp 8623 89
+ 7826 1
= 8625 1187
imp 8626 89
all 8627
imp 8628 89
* 7826 590
s 8630
= 7 8631
imp 8632 89
all 8633
imp 8634 89
* 1 8631
+ 8636 5
= 597 8637
imp 8638 89
all 8639
imp 8640 89
imp 8641 89
imp 8635 8642
imp 8643 89
* 7826 127
s 8645
= 7 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 5
= 446 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
imp 8644 8659
imp 8629 8660
imp 774 8407
imp 8490 8662
all 8663
spec 8664 6 2532
spec 8661 58 8665
= 8625 6
imp 8667 89
all 8668
imp 8669 89
imp 7879 8670
spec 175 6 2532
spec 8671 597 8672
mp 1116 8673 2532
mp 8624 8666 8674
= 740 798
imp 8676 89
all 8677
imp 8678 89
* 380 590
s 8680
= 7 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 5
= 597 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
= 7825 8631
imp 8695 89
all 8696
imp 8697 89
+ 8636 1510
= 597 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8698 8704
imp 8705 89
imp 8694 8706
imp 8679 8707
* 281 597
s 8709
= 280 8710
imp 8711 89
all 8712
imp 8713 89
* 1 8710
+ 8715 278
= 765 8716
imp 8717 89
all 8718
imp 8719 89
imp 8720 89
imp 8714 8721
imp 8722 89
imp 774 8723
imp 1218 8724
all 8725
spec 8726 5 2532
spec 8708 1 8727
mp 1116 8728 2532
all 8664
imp 1454 808
all 8731
all 8732
= 740 1187
imp 8734 89
all 8735
imp 8736 89
imp 699 8694
imp 8737 8738
imp 8733 8739
* 168 798
s 8741
= 7 8742
imp 8743 89
all 8744
imp 8745 89
* 1 8742
+ 8747 5
= 1036 8748
imp 8749 89
all 8750
imp 8751 89
imp 8752 89
imp 8746 8753
imp 8754 89
imp 8755 774
imp 1418 8756
all 8757
all 8758
imp 8407 774
imp 8490 8760
imp 8759 8761
all 8762
* 168 1036
s 8764
= 7 8765
imp 8766 89
all 8767
imp 8768 89
* 1 8765
+ 8770 5
= 1179 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8769 8776
imp 8777 89
imp 8778 807
imp 589 8779
all 8780
all 8781
imp 606 807
imp 815 8783
imp 8782 8784
all 8785
all 8786
* 168 1179
s 8788
= 7 8789
imp 8790 89
all 8791
imp 8792 89
* 1 8789
+ 8794 5
= 1084 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8793 8800
imp 8801 89
= 1036 599
imp 8803 89
all 8804
imp 8805 89
imp 8806 89
imp 596 8807
imp 8808 89
imp 8802 8809
imp 589 8810
all 8811
all 8812
= 765 718
imp 8814 89
all 8815
imp 8816 89
imp 8817 89
imp 716 8818
imp 8819 89
imp 8820 8755
imp 815 8821
imp 8813 8822
all 8823
all 8824
all 8825
* 168 1084
s 8827
= 7 8828
imp 8829 89
all 8830
imp 8831 89
* 1 8828
+ 8833 5
= 1047 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8832 8839
imp 8840 89
imp 8841 606
imp 589 8842
all 8843
all 8844
imp 822 8778
imp 815 8846
imp 8845 8847
all 8848
all 8849
all 8850
all 8851
= 1076 800
imp 8853 89
all 8854
imp 8855 89
imp 8856 89
imp 797 8857
imp 8858 89
imp 8859 606
imp 589 8860
all 8861
all 8862
= 1084 599
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 596 8868
imp 8869 89
imp 822 8870
imp 815 8871
imp 8863 8872
all 8873
all 8874
all 8875
all 8876
all 8877
spec 831 446 2532
spec 8878 127 8879
spec 8852 112 8880
spec 8826 17 8881
spec 8787 1022 8882
spec 8763 5 8883
spec 8740 1 8884
mp 8730 8885 2532
mp 7385 8886 2532
mp 277 8887 2532
mp 8407 8729 8888
mp 8619 8675 8889
intro 8890
= 25 765
imp 8892 89
all 8893
imp 8894 89
imp 7364 89
imp 8896 7879
imp 121 8897
spec 210 5 2532
spec 8898 597 8899
= 740 6
imp 8901 89
all 8902
imp 8903 89
imp 8904 121
spec 349 5 2532
spec 8905 597 8906
mp 7385 8907 2532
mp 8895 8900 8908
mp 8604 8909 2532
mp 1116 8891 8910
mp 296 2532 8911
intro 8912
* 6 17
s 8914
+ 8915 1
s 6
* 8917 127
s 8918
= 8916 8919
imp 8920 89
all 8921
imp 8922 89
* 1 8919
+ 8924 8914
= 446 8925
imp 8926 89
all 8927
imp 8928 89
imp 8929 89
imp 8923 8930
imp 8931 89
subst 6676 5 597 2532 6744
+ 1189 1
* 1458 127
s 8935
= 8934 8936
imp 8937 89
all 8938
imp 8939 89
* 1 8936
+ 8941 1188
= 446 8942
imp 8943 89
all 8944
imp 8945 89
imp 8946 89
imp 8940 8947
imp 8948 89
s 3918
= 7 8950
imp 8951 89
all 8952
imp 8953 89
* 1 8950
+ 8955 5
= 127 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8954 8961
imp 8962 89
= 1023 8950
imp 8964 89
all 8965
imp 8966 89
+ 8955 597
= 127 8968
imp 8969 89
all 8970
imp 8971 89
imp 8972 89
imp 8967 8973
imp 8974 89
s 3919
= 4442 8976
imp 8977 89
all 8978
imp 8979 89
* 1 8976
+ 8981 765
= 446 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8980 8987
imp 8988 89
= 7 8976
imp 8990 89
all 8991
imp 8992 89
+ 8981 5
= 446 8994
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
imp 8993 8999
imp 9000 89
imp 9001 6948
imp 8989 9002
= 169 4381
imp 9004 89
all 9005
imp 9006 89
* 1 4381
+ 9008 17
= 590 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9007 9014
imp 9015 89
= 7 4381
imp 9017 89
all 9018
imp 9019 89
+ 9008 5
= 590 9021
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 9020 9026
imp 9027 89
imp 9028 104
imp 9016 9029
all 9030
= 169 8681
imp 9032 89
all 9033
imp 9034 89
+ 8686 17
= 597 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 8694 104
imp 9043 9044
all 9045
all 9046
= 765 540
imp 9048 89
all 9049
imp 9050 89
imp 9051 89
imp 538 9052
imp 9053 89
= 765 692
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 691 9059
imp 9060 89
imp 9061 104
imp 9054 9062
all 9063
all 9064
all 9065
spec 705 112 2532
spec 9066 17 9067
spec 9047 597 9068
spec 9031 590 9069
spec 9003 1 9070
* 1222 446
s 9072
= 1023 9073
imp 9074 89
all 9075
imp 9076 89
* 1 9073
+ 9078 597
= 590 9079
imp 9080 89
all 9081
imp 9082 89
imp 9083 89
imp 9077 9084
imp 9085 89
= 4442 1222
imp 9087 89
all 9088
imp 9089 89
= 4551 1187
imp 9091 89
all 9092
imp 9093 89
* 1187 590
s 9095
= 7 9096
imp 9097 89
all 9098
imp 9099 89
* 1 9096
+ 9101 5
= 597 9102
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 9100 9107
imp 9108 89
imp 9109 9001
imp 9094 9110
spec 8664 597 2532
spec 9111 590 9112
spec 92 1022 2532
mp 9090 9113 9114
mp 9086 9115 2532
mp 8975 9071 9116
= 169 503
imp 9118 89
all 9119
imp 9120 89
* 1 503
+ 9122 17
= 446 9123
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
imp 9121 9128
imp 9129 89
subst 9130 5 597 2532 2532
mp 8963 9117 9131
subst 8949 590 1 9132 2532
subst 8932 597 5 8933 9133
mp 296 2532 9134
intro 9135
mp 8604 8913 9136
intro 9137
dne 9138
intro 9139
intro 9140
gen 9141
gen 9142
mp 7388 2532 9143
mp 8382 9144 2532
intro 9145
mp 8385 8602 9146
intro 9147
mp 8388 8560 9148
intro 9149
mp 8558 8559 9150
intro 9151
intro 9152
mp 8411 2532 2532
intro 9154
intro 9155
mp 8413 2532 9156
intro 9157
dne 9158
mp 8411 9153 9159
intro 9160
mp 8382 2532 2532
intro 9162
intro 9163
mp 8413 2532 9164
intro 9165
dne 9166
mp 8382 9161 9167
intro 9168
mp 8414 9169 2532
mp 8524 2532 9170
intro 9171
gen 9172
mp 8416 2532 9173
intro 9174
dne 9175
mp 8486 2532 9176
intro 9177
gen 9178
mp 8419 8459 9179
intro 9180
dne 9181
intro 9182
mp 754 2532 2532
intro 9184
intro 9185
mp 837 2532 9186
intro 9187
dne 9188
mp 754 9183 9189
intro 9190
mp 835 2532 2532
intro 9192
intro 9193
mp 837 2532 9194
intro 9195
dne 9196
mp 835 9191 9197
intro 9198
mp 838 2532 2532
intro 9200
intro 9201
mp 840 2532 9202
intro 9203
dne 9204
mp 838 9199 9205
intro 9206
mp 840 2532 8126
intro 9208
dne 9209
mp 258 9207 9210
intro 9211
mp 841 9212 2532
mp 8394 2532 9213
intro 9214
gen 9215
mp 843 2532 9216
intro 9217
dne 9218
mp 8367 2532 9219
intro 9220
gen 9221
mp 846 2532 9222
intro 9223
dne 9224
intro 9225
gen 9226
gen 9227
mp 889 8340 9228
intro 9229
* 380 597
s 9231
= 7 9232
imp 9233 89
all 9234
imp 9235 89
* 1 9232
+ 9237 5
= 765 9238
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
imp 9236 9243
imp 9244 89
imp 9245 89
all 9246
imp 807 89
all 9248
imp 9249 89
= 1036 270
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
imp 268 9255
imp 9256 89
imp 9257 89
all 9258
imp 9259 89
all 9260
spec 417 590 2532
spec 9261 446 9262
spec 9250 5 9263
= 169 9232
imp 9265 89
all 9266
imp 9267 89
+ 9237 17
= 765 9269
imp 9270 89
all 9271
imp 9272 89
imp 9273 89
imp 9268 9274
imp 9275 89
* 636 765
s 9277
= 7 9278
imp 9279 89
all 9280
imp 9281 89
* 1 9278
+ 9283 5
= 798 9284
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
imp 9282 9289
imp 9290 89
* 636 590
s 9292
= 169 9293
imp 9294 89
all 9295
imp 9296 89
* 1 9293
+ 9298 17
= 597 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9297 9304
imp 9305 89
= 7 9293
imp 9307 89
all 9308
imp 9309 89
+ 9298 5
= 597 9311
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
imp 9310 9316
imp 9317 89
imp 9318 104
imp 9306 9319
* 638 597
s 9321
= 169 9322
imp 9323 89
all 9324
imp 9325 89
* 1 9322
+ 9327 17
= 765 9328
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
imp 9326 9333
imp 9334 89
= 7 9322
imp 9336 89
all 9337
imp 9338 89
+ 9327 5
= 765 9340
imp 9341 89
all 9342
imp 9343 89
imp 9344 89
imp 9339 9345
imp 9346 89
imp 9347 104
imp 9335 9348
all 9349
* 380 765
s 9351
= 169 9352
imp 9353 89
all 9354
imp 9355 89
* 1 9352
+ 9357 17
= 798 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9356 9363
imp 9364 89
= 7 9352
imp 9366 89
all 9367
imp 9368 89
+ 9357 5
= 798 9370
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
imp 9369 9375
imp 9376 89
imp 9377 104
imp 9365 9378
all 9379
all 9380
= 1036 540
imp 9382 89
all 9383
imp 9384 89
imp 9385 89
imp 538 9386
imp 9387 89
= 1036 692
imp 9389 89
all 9390
imp 9391 89
imp 9392 89
imp 691 9393
imp 9394 89
imp 9395 104
imp 9388 9396
all 9397
all 9398
all 9399
spec 705 446 2532
spec 9400 127 9401
spec 9381 17 9402
spec 9350 1 9403
spec 9320 5 9404
= 740 127
imp 9406 89
all 9407
imp 9408 89
= 637 446
imp 9410 89
all 9411
imp 9412 89
imp 9291 9318
imp 9413 9414
imp 758 8756
all 9416
spec 9417 17 2532
spec 9415 1 9418
mp 9409 9419 2532
mp 9245 9420 2532
mp 7824 9405 9421
mp 8013 9422 2532
subst 9291 1 5 9423 2532
mp 9276 2532 9424
intro 9425
gen 9426
mp 9247 9264 9427
intro 9428
dne 9429
intro 9430
intro 9431
intro 9432
gen 9433
gen 9434
gen 9435
gen 9436
gen 9437
gen 9438
gen 9439
mp 832 9230 9440
intro 9441
imp 445 365
imp 326 9443
all 9444
+ 446 17
+ 9446 1
= 9447 5
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
imp 9454 89
imp 326 9455
imp 9456 89
imp 9457 89
all 9458
+ 1312 1
= 9460 5
imp 9461 89
all 9462
imp 9463 89
imp 9464 89
imp 368 9465
imp 9466 89
imp 9467 89
imp 326 9468
imp 9469 89
imp 9470 89
all 9471
imp 9472 89
spec 378 113 2532
spec 9473 5 9474
imp 807 277
imp 948 9476
all 9477
all 9478
imp 9479 89
imp 1004 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
imp 774 725
imp 758 9489
all 9490
all 9491
imp 9492 89
all 9493
= 1529 5
imp 9495 89
all 9496
imp 9497 89
imp 3755 365
imp 326 9499
all 9500
imp 807 725
imp 948 9502
all 9503
all 9504
imp 9505 89
all 9506
imp 9507 89
imp 2548 9508
imp 9501 9509
imp 326 9510
imp 8755 725
imp 589 9512
all 9513
all 9514
imp 9515 89
all 9516
imp 9517 89
imp 3493 9518
imp 368 9519
imp 326 9520
all 9521
= 1179 599
imp 9523 89
all 9524
imp 9525 89
imp 9526 89
imp 596 9527
imp 9528 89
imp 9529 725
imp 589 9530
all 9531
all 9532
imp 9533 89
all 9534
imp 9535 89
imp 7875 9536
imp 368 9537
imp 326 9538
all 9539
all 9540
spec 738 127 2532
spec 9541 112 9542
spec 9522 17 9543
spec 9511 1 9544
mp 326 9545 2532
mp 9445 9546 2532
= 1529 9446
imp 9548 89
all 9549
imp 9550 89
= 1030 1312
imp 9552 89
all 9553
imp 9554 89
imp 9464 2548
imp 9555 9556
= 1928 17
imp 9558 89
all 9559
imp 9560 89
imp 108 3493
imp 9561 9562
all 9563
spec 125 127 2532
spec 9564 4326 9565
spec 9557 1 9566
= 4326 4326
spec 9549 5 2532
refl 4326
law 9570
mp 9568 9569 9571
intro 9572
mp 9551 9567 9573
mp 9451 9574 2532
mp 9498 9547 9575
= 1046 1121
imp 9577 89
all 9578
imp 9579 89
+ 1126 446
= 17 9581
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9580 9586
imp 9587 89
imp 8755 277
imp 1116 9589
all 9590
all 9591
imp 9592 89
imp 9588 9593
imp 9594 89
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
all 9599
imp 9600 89
= 637 8298
imp 9602 89
all 9603
imp 9604 89
* 1 8298
+ 9606 127
= 5 9607
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 9605 9612
imp 9613 89
= 127 8400
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 8398 9619
imp 9620 89
= 112 8400
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
imp 8398 9626
imp 9627 89
imp 9621 9628
imp 948 9629
all 9630
all 9631
imp 9632 89
imp 9614 9633
imp 9634 89
imp 9635 89
all 9636
imp 3755 494
imp 326 9638
all 9639
= 8 590
imp 9641 89
all 9642
imp 9643 89
imp 9644 575
imp 326 9645
all 9646
s 3792
= 169 9648
imp 9649 89
all 9650
imp 9651 89
* 1 9648
+ 9653 17
= 5 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 89
imp 9652 9659
imp 9660 89
= 446 599
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 596 9666
imp 9667 89
imp 9668 613
imp 1116 9669
all 9670
all 9671
imp 9672 89
imp 9661 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 361 9678
imp 9647 9679
imp 571 9680
imp 361 450
imp 326 9682
all 9683
= 5 8006
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
imp 8005 9689
imp 9690 89
= 590 767
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 764 9696
imp 9697 89
= 112 767
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 764 9703
imp 9704 89
imp 9698 9705
imp 589 9706
all 9707
all 9708
imp 9709 89
imp 9691 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 445 9715
imp 9684 9716
imp 441 9717
all 9718
spec 629 1 2532
spec 628 5 9720
spec 9719 112 9721
spec 9681 17 9722
mp 322 9723 2532
mp 9640 9724 2532
= 9460 17
imp 9726 89
all 9727
imp 9728 89
= 113 1312
imp 9730 89
all 9731
imp 9732 89
= 128 5333
imp 9734 89
all 9735
imp 9736 89
+ 5333 1
= 9738 5
imp 9739 89
all 9740
imp 9741 89
imp 9742 710
imp 9737 9743
= 1529 17
imp 9745 89
all 9746
imp 9747 89
imp 108 9498
imp 9748 9749
all 9750
spec 125 17 2532
spec 9751 9446 9752
spec 9744 5 9753
+ 17 446
= 9755 9446
spec 9731 446 2532
spec 3461 446 3462
mp 9756 9757 9758
intro 9759
mp 9733 9754 9760
mp 9729 9761 2532
mp 117 9725 9762
= 3122 2558
imp 9764 89
all 9765
imp 9766 89
+ 2563 590
= 17 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9767 9773
imp 9774 89
imp 8778 277
imp 2553 9776
all 9777
all 9778
imp 9779 89
imp 9775 9780
imp 9781 89
imp 9782 89
all 9783
imp 9784 89
imp 9785 89
all 9786
imp 9787 89
spec 9786 1 2532
imp 807 9628
imp 948 9790
all 9791
all 9792
imp 9793 89
imp 9614 9794
imp 9795 89
spec 9596 17 2532
mp 9614 2532 2532
= 446 8687
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
imp 8685 9803
imp 9804 89
= 127 8687
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 8685 9810
imp 9811 89
imp 9805 9812
imp 7871 9813
= 446 767
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 764 9819
imp 9820 89
imp 9698 9821
imp 2553 9822
all 9823
spec 9824 5 2532
spec 9814 1 9825
mp 948 9826 2532
* 380 798
s 9828
= 7 9829
imp 9830 89
all 9831
imp 9832 89
* 1 9829
+ 9834 5
= 1036 9835
imp 9836 89
all 9837
imp 9838 89
imp 9839 89
imp 9833 9840
imp 9841 89
imp 9842 9805
imp 7871 9843
imp 8778 9698
imp 2553 9845
all 9846
spec 9847 5 2532
spec 9844 1 9848
mp 948 9849 2532
mp 807 9850 2532
mp 9621 9827 9851
intro 9852
intro 9853
gen 9854
gen 9855
mp 9793 9798 9856
intro 9857
mp 9796 9797 9858
intro 9859
mp 9598 9789 9860
intro 9861
intro 9862
mp 9632 2532 2532
intro 9864
intro 9865
mp 9634 2532 9866
intro 9867
dne 9868
mp 9632 9863 9869
intro 9870
intro 9798
intro 9872
mp 9634 2532 9873
intro 9874
dne 9875
mp 9614 9871 9876
intro 9877
mp 9635 9878 2532
mp 9788 2532 9879
intro 9880
gen 9881
mp 9637 9763 9882
intro 9883
dne 9884
mp 9601 2532 9885
intro 9886
gen 9887
mp 9494 9576 9888
intro 9889
dne 9890
intro 9891
mp 9451 2532 2532
intro 9893
intro 9894
mp 9453 2532 9895
intro 9896
dne 9897
mp 9451 9892 9898
intro 9899
mp 9445 2532 2532
intro 9901
intro 9902
mp 9453 2532 9903
intro 9904
dne 9905
mp 9445 9900 9906
intro 9907
mp 9454 2532 2532
intro 9909
intro 9910
mp 9456 2532 9911
intro 9912
dne 9913
mp 9454 9908 9914
intro 9915
mp 326 2532 2532
intro 9917
intro 9918
mp 9456 2532 9919
intro 9920
dne 9921
mp 326 9916 9922
intro 9923
mp 9457 9924 2532
mp 9488 2532 9925
intro 9926
gen 9927
mp 9459 9475 9928
intro 9929
dne 9930
gen 9931
gen 9932
gen 9933
gen 9934
mp 791 9442 9935
intro 9936
= 169 127
imp 9938 89
all 9939
imp 9940 89
imp 774 9628
imp 9941 9942
all 9943
all 9944
imp 9945 89
all 9946
imp 9947 89
imp 361 9948
all 9949
= 25 17
imp 9951 89
all 9952
imp 9953 89
spec 9949 5 2532
spec 92 5 2532
mp 9954 9955 9956
intro 9957
= 169 636
imp 9959 89
all 9960
imp 9961 89
imp 9962 9942
all 9963
all 9964
imp 9965 89
all 9966
imp 9967 89
imp 501 9968
imp 9949 9969
all 9970
= 2 17
imp 9972 89
all 9973
imp 9974 89
imp 262 726
all 9976
all 9977
imp 9978 89
all 9979
imp 9980 89
imp 9975 9981
ind 9949
= 0 270
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
imp 268 9988
imp 9989 89
imp 8407 9990
imp 262 9991
all 9992
all 9993
spec 9979 0 2532
= 169 17
imp 9996 89
all 9997
imp 9998 89
spec 181 5 2532
= 740 0
imp 10001 89
all 10002
imp 10003 89
imp 97 7879
imp 10004 10005
spec 7892 0 7893
spec 10006 5 10007
mp 262 10008 2532
spec 97 5 2532
mp 9975 10009 10010
mp 9999 10000 10011
intro 10012
dne 10013
intro 10014
intro 10015
gen 10016
gen 10017
mp 9994 9995 10018
intro 10019
intro 10020
mp 9982 9983 10021
mp 361 2532 2532
= 169 638
imp 10024 89
all 10025
imp 10026 89
imp 807 613
imp 10027 10028
all 10029
all 10030
imp 10031 89
all 10032
imp 10033 89
imp 8694 89
all 10035
imp 774 89
all 10037
imp 10038 89
= 798 270
imp 10040 89
all 10041
imp 10042 89
imp 10043 89
imp 268 10044
imp 10045 89
imp 10046 89
all 10047
imp 10048 89
all 10049
spec 417 446 2532
spec 10050 127 10051
spec 10039 5 10052
imp 8755 9705
imp 852 10054
all 10055
all 10056
imp 10057 89
all 10058
imp 10059 89
* 636 446
s 10061
= 169 10062
imp 10063 89
all 10064
imp 10065 89
* 1 10062
+ 10067 17
= 5 10068
imp 10069 89
all 10070
imp 10071 89
imp 10072 89
imp 10066 10073
imp 10074 89
imp 9821 9705
imp 758 10076
all 10077
all 10078
imp 10079 89
imp 10075 10080
imp 10081 89
imp 10082 89
all 10083
= 59 590
imp 10085 89
all 10086
imp 10087 89
imp 3755 10088
imp 326 10089
all 10090
* 638 590
s 10092
= 169 10093
imp 10094 89
all 10095
imp 10096 89
* 1 10093
+ 10098 17
= 5 10099
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 10097 10104
imp 10105 89
= 590 800
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 797 10111
imp 10112 89
= 112 800
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 797 10118
imp 10119 89
imp 10113 10120
imp 948 10121
all 10122
all 10123
imp 10124 89
imp 10106 10125
imp 10126 89
imp 10127 89
all 10128
imp 10129 89
imp 3755 10130
imp 10091 10131
imp 1659 10132
= 59 597
imp 10134 89
all 10135
imp 10136 89
imp 361 10137
imp 326 10138
all 10139
= 5 9269
imp 10141 89
all 10142
imp 10143 89
imp 10144 89
imp 9268 10145
imp 10146 89
= 597 8748
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 8746 10152
imp 10153 89
= 112 8748
imp 10155 89
all 10156
imp 10157 89
imp 10158 89
imp 8746 10159
imp 10160 89
imp 10154 10161
imp 589 10162
all 10163
all 10164
imp 10165 89
imp 10147 10166
imp 10167 89
imp 10168 89
all 10169
imp 10170 89
imp 9644 10171
imp 10140 10172
imp 1874 10173
all 10174
= 765 599
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
imp 596 10180
imp 10181 89
imp 10182 613
imp 589 10183
all 10184
all 10185
imp 10186 89
imp 585 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
imp 361 10192
imp 578 10193
imp 571 10194
all 10195
all 10196
spec 629 5 2532
spec 10197 112 10198
spec 10175 17 10199
spec 10133 1 10200
mp 441 10201 2532
= 8 597
imp 10203 89
all 10204
imp 10205 89
imp 10206 10088
imp 326 10207
spec 10208 1 2532
mp 326 10209 2532
= 128 590
imp 10211 89
all 10212
imp 10213 89
imp 9498 108
imp 2067 10215
spec 125 1 2532
spec 124 112 10217
spec 10216 446 10218
mp 445 10219 2532
mp 10214 10220 2532
mp 9644 10210 10221
intro 10222
intro 10223
gen 10224
mp 453 10202 10225
= 1928 127
imp 10227 89
all 10228
imp 10229 89
imp 7875 108
imp 8895 10231
spec 124 590 10217
spec 10232 112 10233
* 636 597
s 10235
= 7 10236
imp 10237 89
all 10238
imp 10239 89
* 1 10236
+ 10241 5
= 765 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10240 10247
imp 10248 89
= 8 765
imp 10250 89
all 10251
imp 10252 89
imp 10249 10253
= 8 798
imp 10255 89
all 10256
imp 10257 89
imp 807 10258
all 10259
= 8 1036
imp 10261 89
all 10262
imp 10263 89
imp 9257 10264
all 10265
all 10266
spec 634 590 2532
spec 10267 446 10268
spec 10260 17 10269
spec 10254 1 10270
mp 8694 10271 2532
mp 10206 10234 10272
mp 10230 10273 2532
mp 445 10226 10274
imp 8778 10120
imp 7274 10276
all 10277
all 10278
imp 10279 89
all 10280
imp 10281 89
spec 10280 1 2532
= 5 446
imp 10284 89
= 740 597
imp 10286 89
all 10287
imp 10288 89
= 590 9370
imp 10290 89
all 10291
imp 10292 89
imp 10293 89
imp 9369 10294
imp 10295 89
= 127 9370
imp 10297 89
all 10298
imp 10299 89
imp 10300 89
imp 9369 10301
imp 10302 89
imp 10296 10303
imp 10289 10304
= 446 8748
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 8746 10310
imp 10311 89
imp 10154 10312
imp 1116 10313
all 10314
spec 10315 5 2532
spec 10305 1 10316
mp 758 10317 2532
* 380 1036
s 10319
= 7 10320
imp 10321 89
all 10322
imp 10323 89
* 1 10320
+ 10325 5
= 1179 10326
imp 10327 89
all 10328
imp 10329 89
imp 10330 89
imp 10324 10331
imp 10332 89
imp 10333 10296
imp 10289 10334
imp 8802 10154
imp 1116 10336
all 10337
spec 10338 5 2532
spec 10335 1 10339
mp 758 10340 2532
mp 8755 10341 2532
mp 9821 10318 10342
intro 10343
spec 8898 446 8899
spec 8905 446 8906
mp 852 10346 2532
mp 6712 10345 10347
mp 10285 10348 2532
mp 758 10344 10349
mp 9705 2532 10350
intro 10351
* 6 765
s 10353
= 169 10354
imp 10355 89
all 10356
imp 10357 89
* 1 10354
+ 10359 17
= 127 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10358 10365
imp 10366 89
subst 6676 5 446 2532 6744
* 848 798
s 10369
= 7 10370
imp 10371 89
all 10372
imp 10373 89
* 1 10370
+ 10375 5
= 1036 10376
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
imp 10374 10381
imp 10382 89
* 1022 765
s 10384
= 7 10385
imp 10386 89
all 10387
imp 10388 89
* 1 10385
+ 10390 5
= 127 10391
imp 10392 89
all 10393
imp 10394 89
imp 10395 89
imp 10389 10396
imp 10397 89
= 637 10370
imp 10399 89
all 10400
imp 10401 89
+ 10375 127
= 1036 10403
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 10402 10408
imp 10409 89
* 1022 1036
s 10411
= 1046 10412
imp 10413 89
all 10414
imp 10415 89
* 1 10412
+ 10417 446
= 1179 10418
imp 10419 89
all 10420
imp 10421 89
imp 10422 89
imp 10416 10423
imp 10424 89
= 7 10412
imp 10426 89
all 10427
imp 10428 89
+ 10417 5
= 1179 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10429 10435
imp 10436 89
imp 10437 3538
imp 10425 10438
* 1222 1179
s 10440
= 169 10441
imp 10442 89
all 10443
imp 10444 89
* 1 10441
+ 10446 17
= 1084 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10445 10452
imp 10453 89
= 7 10441
imp 10455 89
all 10456
imp 10457 89
+ 10446 5
= 1084 10459
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
imp 10458 10464
imp 10465 89
imp 10466 104
imp 10454 10467
all 10468
* 380 1084
s 10470
= 169 10471
imp 10472 89
all 10473
imp 10474 89
* 1 10471
+ 10476 17
= 1047 10477
imp 10478 89
all 10479
imp 10480 89
imp 10481 89
imp 10475 10482
imp 10483 89
= 7 10471
imp 10485 89
all 10486
imp 10487 89
+ 10476 5
= 1047 10489
imp 10490 89
all 10491
imp 10492 89
imp 10493 89
imp 10488 10494
imp 10495 89
imp 10496 104
imp 10484 10497
all 10498
all 10499
= 1076 540
imp 10501 89
all 10502
imp 10503 89
imp 10504 89
imp 538 10505
imp 10506 89
= 1076 692
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
imp 691 10512
imp 10513 89
imp 10514 104
imp 10507 10515
all 10516
all 10517
all 10518
spec 705 798 2532
spec 10519 765 10520
spec 10500 446 10521
spec 10469 112 10522
spec 10439 1 10523
mp 10410 10524 2532
mp 10383 10525 2532
subst 10398 112 1 10526 2532
intro 10527
* 6 1036
s 10529
= 169 10530
imp 10531 89
all 10532
imp 10533 89
* 1 10530
+ 10535 17
= 1179 10536
imp 10537 89
all 10538
imp 10539 89
imp 10540 89
imp 10534 10541
imp 10542 89
subst 3540 446 5 10368 3542
subst 10543 5 446 10544 2532
mp 10383 10528 10545
subst 10367 446 5 10368 10546
mp 9705 2532 10547
intro 10548
mp 10285 10352 10549
intro 10550
dne 10551
intro 10552
intro 10553
gen 10554
gen 10555
mp 10057 10283 10556
intro 10557
intro 10558
mp 10079 2532 2532
intro 10560
intro 10561
mp 10081 2532 10562
intro 10563
dne 10564
mp 10079 10559 10565
intro 10566
mp 10075 2532 2532
intro 10568
intro 10569
mp 10081 2532 10570
intro 10571
dne 10572
mp 10075 10567 10573
intro 10574
mp 10082 10575 2532
mp 10282 2532 10576
intro 10577
gen 10578
mp 10084 10275 10579
intro 10580
dne 10581
mp 10060 2532 10582
intro 10583
gen 10584
mp 10036 10053 10585
intro 10586
dne 10587
mp 10034 2532 10588
intro 10589
gen 10590
mp 9947 10023 10591
intro 10592
dne 10593
intro 10594
= 25 168
imp 10596 89
all 10597
imp 10598 89
imp 186 108
imp 10599 10600
spec 124 193 10217
spec 10601 17 10602
spec 102 1 2532
mp 102 10603 10604
mp 501 10605 2532
mp 361 10595 10606
intro 10607
intro 10608
gen 10609
mp 9971 10022 10610
mp 9950 9958 10611
intro 10612
intro 10613
intro 10614
gen 10615
gen 10616
gen 10617
gen 10618
mp 739 9937 10619
intro 10620
+ 548 5
= 10622 446
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 691 10627
imp 10628 89
+ 548 17
= 10630 446
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
imp 538 10635
imp 10636 89
= 740 10062
imp 10638 89
all 10639
imp 10640 89
* 10062 1
+ 10642 112
= 10643 590
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 10641 10648
imp 10649 89
= 7 10062
imp 10651 89
all 10652
imp 10653 89
+ 10642 5
= 10655 590
imp 10656 89
all 10657
imp 10658 89
imp 10659 89
imp 10654 10660
imp 10661 89
imp 10662 7364
imp 10650 10663
* 10093 1
+ 10665 17
= 10666 597
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10097 10671
imp 10672 89
= 7 10093
imp 10674 89
all 10675
imp 10676 89
+ 10665 5
= 10678 597
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
imp 10685 104
imp 10673 10686
all 10687
= 662 765
imp 10689 89
all 10690
imp 10691 89
imp 10692 89
imp 661 10693
imp 10694 89
= 386 765
imp 10696 89
all 10697
imp 10698 89
imp 10699 89
imp 384 10700
imp 10701 89
imp 10702 104
imp 10695 10703
all 10704
all 10705
spec 681 127 2532
spec 10706 263 10707
spec 10688 5 10708
spec 10664 1 10709
+ 10067 5
= 590 10711
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
imp 10654 10716
imp 10717 89
imp 10718 10662
* 592 1
+ 10720 5
= 10721 597
imp 10722 89
all 10723
imp 10724 89
imp 10725 89
imp 596 10726
imp 10727 89
imp 606 10728
all 10729
= 765 270
imp 10731 89
all 10732
imp 10733 89
imp 10734 89
imp 268 10735
imp 10736 89
= 400 765
imp 10738 89
all 10739
imp 10740 89
imp 10741 89
imp 268 10742
imp 10743 89
imp 10737 10744
all 10745
all 10746
spec 686 127 2532
spec 10747 112 10748
spec 10730 17 10749
spec 10719 5 10750
mp 547 10751 2532
mp 10637 10710 10752
spec 10719 1 10750
mp 699 10754 2532
mp 10629 10753 10755
intro 10756
intro 10757
gen 10758
gen 10759
gen 10760
gen 10761
gen 10762
mp 706 10621 10763
intro 10764
mp 268 2532 2532
intro 10766
intro 10767
mp 276 2532 10768
intro 10769
dne 10770
mp 268 2532 10771
mp 274 2532 2532
intro 10773
intro 10774
mp 276 2532 10775
intro 10776
dne 10777
spec 10632 1 2532
* 506 5
+ 10780 17
= 10781 1
subst 7050 127 270 2532 7162
= 10781 42
= 548 539
spec 66 264 2532
spec 10785 1 10786
refl 400
law 10788
subst 10784 399 269 10787 10789
subst 10782 270 127 10783 10790
mp 401 10779 10791
intro 10792
mp 10634 2532 10793
intro 10794
gen 10795
mp 273 10778 10796
intro 10797
dne 10798
mp 404 10772 10799
intro 10800
intro 10801
gen 10802
gen 10803
gen 10804
gen 10805
mp 687 10765 10806
intro 10807
imp 648 89
all 10809
+ 643 17
= 644 10811
= 2807 3460
= 127 112
imp 10813 10814
spec 7146 17 7147
spec 10815 643 10816
+ 7504 127
= 10818 1
+ 7491 112
+ 7504 112
= 10820 10821
imp 361 7364
imp 121 10823
spec 214 5 2532
spec 10824 1 10825
= 740 638
imp 10827 89
all 10828
imp 10829 89
= 637 848
imp 10831 89
all 10832
imp 10833 89
+ 952 112
= 10835 590
+ 7491 127
= 10837 590
imp 10838 204
imp 10836 10839
imp 10834 10840
= 1046 1022
imp 10842 89
all 10843
imp 10844 89
+ 1120 127
= 10846 597
* 848 1
+ 10848 446
= 10849 597
imp 10850 204
imp 10847 10851
imp 10845 10852
all 10853
= 3122 1222
imp 10855 89
all 10856
imp 10857 89
+ 2557 446
= 10859 765
* 1022 1
+ 10861 17
= 10862 765
imp 10863 204
imp 10860 10864
imp 10858 10865
all 10866
all 10867
= 637 1187
imp 10869 89
all 10870
imp 10871 89
+ 1223 112
= 10873 798
* 1222 1
+ 10875 17
= 10876 798
imp 10877 204
imp 10874 10878
imp 10872 10879
all 10880
all 10881
all 10882
= 644 1036
= 647 1036
imp 10885 204
imp 10884 10886
imp 642 10887
all 10888
all 10889
all 10890
all 10891
spec 656 446 2532
spec 10892 127 10893
spec 10883 17 10894
spec 10868 112 10895
spec 10854 1 10896
spec 10841 5 10897
mp 10830 10898 2532
mp 648 10899 2532
mp 645 10900 2532
mp 108 10826 10901
= 10818 590
= 10820 590
imp 10904 361
imp 10903 10905
imp 3191 10906
= 3122 1022
imp 10908 89
all 10909
imp 10910 89
+ 1120 446
= 10912 597
+ 10848 127
= 10914 597
imp 10915 204
imp 10913 10916
imp 10911 10917
all 10918
= 1023 1222
imp 10920 89
all 10921
imp 10922 89
+ 2557 590
= 10924 765
imp 10925 10864
imp 10923 10926
all 10927
all 10928
spec 10883 112 10894
spec 10929 17 10930
spec 10919 5 10931
spec 10907 1 10932
mp 642 10933 2532
mp 645 10934 2532
mp 648 10935 2532
mp 204 10902 10936
subst 6676 5 1 10937 6744
subst 6748 1 5 10938 6799
refl 10811
law 10940
subst 10822 5 1 10939 10941
= 1 10835
refl 647
law 10944
subst 10943 647 446 2532 10945
subst 7036 647 10811 10942 10946
subst 10819 446 10811 10947 2532
mp 10812 10817 10948
mp 7503 2532 10949
intro 10950
gen 10951
mp 10810 2532 10952
intro 10953
dne 10954
mp 37 2532 10955
intro 10956
gen 10957
mp 665 2532 10958
intro 10959
dne 10960
intro 10961
mp 673 2532 2532
intro 10963
intro 10964
mp 675 2532 10965
intro 10966
dne 10967
mp 673 10962 10968
intro 10969
mp 384 2532 2532
intro 10971
intro 10972
mp 675 2532 10973
intro 10974
dne 10975
mp 384 10970 10976
intro 10977
mp 676 10978 2532
intro 10979
mp 666 2532 2532
intro 10981
intro 10982
mp 668 2532 10983
intro 10984
dne 10985
mp 666 10980 10986
intro 10987
mp 661 2532 2532
intro 10989
intro 10990
mp 668 2532 10991
intro 10992
dne 10993
mp 661 10988 10994
intro 10995
mp 669 10996 2532
intro 10997
intro 10998
gen 10999
gen 11000
gen 11001
gen 11002
mp 682 10808 11003
intro 11004
s 10818
+ 11006 1
= 11007 10818
imp 11008 89
all 11009
imp 11010 89
spec 181 644 2532
+ 10835 1
= 11013 10818
imp 11014 89
all 11015
imp 11016 89
= 11007 10835
imp 11018 89
all 11019
imp 11020 89
+ 8051 446
s 11022
+ 11023 1
* 848 17
+ 11025 127
= 11024 11026
imp 11027 89
all 11028
imp 11029 89
+ 11026 1
= 11031 5
imp 11032 89
all 11033
imp 11034 89
= 11024 5
imp 11036 89
all 11037
imp 11038 89
imp 11035 11039
imp 11030 11040
* 1022 127
+ 11042 590
s 11043
+ 11044 1
= 11045 17
imp 11046 89
all 11047
imp 11048 89
= 11045 5
imp 11050 89
all 11051
imp 11052 89
imp 108 11053
imp 11049 11054
all 11055
s 644
spec 125 11057 2532
spec 11056 647 11058
spec 11041 644 11059
+ 7504 638
+ 11061 1
= 11062 10835
imp 11063 89
all 11064
imp 11065 89
= 11007 11061
imp 11067 89
all 11068
imp 11069 89
+ 8051 848
= 11024 11071
imp 11072 89
all 11073
imp 11074 89
+ 11071 1
= 11076 5
imp 11077 89
all 11078
imp 11079 89
imp 11080 11039
imp 11075 11081
+ 643 636
spec 11056 11083 11058
spec 11082 647 11084
+ 7504 636
+ 11086 1
= 11087 11061
imp 11088 89
all 11089
imp 11090 89
= 11007 11086
imp 11092 89
all 11093
imp 11094 89
+ 8051 638
= 11024 11096
imp 11097 89
all 11098
imp 11099 89
+ 11096 1
= 11101 5
imp 11102 89
all 11103
imp 11104 89
imp 11105 11039
imp 11100 11106
+ 643 380
spec 11056 11108 11058
spec 11107 11083 11109
= 11057 11108
= 11006 1
imp 11112 11039
spec 110 11057 2532
spec 11113 11108 11114
= 1 11086
addS 643 112
law 11117
refl 11108
law 11119
subst 11116 11108 11057 11118 11120
mp 11111 11115 11121
mp 11095 11110 11122
+ 7504 1
= 11124 7504
imp 11125 89
all 11126
imp 11127 89
+ 8051 1
= 11129 8051
imp 11130 89
all 11131
imp 11132 89
+ 8051 5
= 11101 11134
imp 11135 89
all 11136
imp 11137 89
imp 3750 11138
imp 11133 11139
+ 11042 1
= 11141 11042
imp 11142 89
all 11143
imp 11144 89
+ 11042 17
+ 11146 1
+ 11042 5
= 11147 11148
imp 11149 89
all 11150
imp 11151 89
imp 108 11152
imp 11145 11153
all 11154
+ 9072 1
= 11156 112
imp 11157 89
all 11158
imp 11159 89
+ 9072 17
+ 11161 1
= 11162 135
imp 11163 89
all 11164
imp 11165 89
imp 108 11166
imp 11160 11167
all 11168
all 11169
spec 144 643 2532
spec 11170 643 11171
spec 11155 380 11172
spec 11140 636 11173
spec 92 643 2532
mp 11128 11174 11175
mp 642 11176 2532
mp 11091 11123 11177
mp 11070 11085 11178
+ 952 1
= 11180 10835
imp 11181 89
all 11182
imp 11183 89
= 11062 952
imp 11185 89
all 11186
imp 11187 89
= 11076 11025
imp 11189 89
all 11190
imp 11191 89
+ 11025 1
= 11193 5
imp 11194 89
all 11195
imp 11196 89
imp 11197 11080
imp 11192 11198
+ 11042 1022
+ 11200 1
= 11201 17
imp 11202 89
all 11203
imp 11204 89
= 11201 5
imp 11206 89
all 11207
imp 11208 89
imp 108 11209
imp 11205 11210
all 11211
spec 125 11083 2532
spec 11212 646 11213
spec 11199 647 11214
* 638 168
+ 11216 1
= 11217 952
imp 11218 89
all 11219
imp 11220 89
= 11062 11216
imp 11222 89
all 11223
imp 11224 89
* 848 380
= 11076 11226
imp 11227 89
all 11228
imp 11229 89
+ 11226 1
= 11231 5
imp 11232 89
all 11233
imp 11234 89
imp 11235 11080
imp 11230 11236
* 636 6
spec 11212 11238 11213
spec 11237 646 11239
= 11083 11238
= 11061 1
imp 11242 11080
spec 110 11083 2532
spec 11243 11238 11244
= 1 11216
mulS 636 5
law 11247
refl 11238
law 11249
subst 11246 11238 11083 11248 11250
mp 11241 11245 11251
mp 11225 11240 11252
= 11231 1120
imp 11254 89
all 11255
imp 11256 89
imp 7879 11257
imp 8050 11258
= 1023 1022
imp 11260 89
all 11261
imp 11262 89
+ 3921 1
= 11264 2557
imp 11265 89
all 11266
imp 11267 89
imp 108 11268
imp 11263 11269
all 11270
= 4442 112
imp 11272 89
all 11273
imp 11274 89
* 1222 17
+ 11276 1
= 11277 148
imp 11278 89
all 11279
imp 11280 89
imp 108 11281
imp 11275 11282
all 11283
all 11284
spec 157 636 2532
spec 11285 636 11286
spec 11271 6 11287
spec 11259 1 11288
mp 8046 11289 8085
mp 186 11290 2532
mp 11221 11253 11291
mp 11188 11215 11292
= 647 647
spec 11182 17 2532
mp 11294 11295 10945
intro 11296
mp 11184 11293 11297
mp 11066 11179 11298
mp 11021 11060 11299
= 647 644
= 10835 1
imp 11302 11035
spec 110 647 2532
spec 11303 644 11304
= 1 10818
refl 644
law 11307
subst 11306 644 446 2532 11308
subst 11302 446 644 11309 2532
mp 11301 11305 11310
mp 11017 11300 11311
mp 11011 11012 11312
intro 11313
imp 204 89
spec 236 1 2532
spec 235 5 11316
mp 11315 11317 2532
mp 186 11314 11318
intro 11319
dne 11320
intro 11321
intro 11322
intro 11323
gen 11324
gen 11325
gen 11326
gen 11327
gen 11328
gen 11329
mp 657 11005 11330
intro 11331
+ 5 269
= 11333 127
spec 2065 269 2532
* 5 506
+ 17 11336
= 11337 1
= 25 42
spec 15 5 2532
spec 11339 269 11340
subst 11338 270 127 10783 11341
mp 11334 11335 11342
intro 11343
mp 2067 2532 11344
intro 11345
gen 11346
mp 273 10778 11347
intro 11348
dne 11349
intro 11350
gen 11351
gen 11352
gen 11353
gen 11354
mp 635 11332 11355
intro 11356
= 7 127
imp 11358 89
all 11359
imp 11360 89
* 6 446
s 11362
* 11363 1
* 10062 17
s 11365
= 11364 11366
imp 11367 89
all 11368
imp 11369 89
imp 11361 11370
all 11371
imp 11372 89
all 11373
imp 204 450
imp 326 11375
all 11376
* 6 590
s 11378
* 11379 1
* 8681 17
s 11381
= 11380 11382
imp 11383 89
all 11384
imp 11385 89
imp 501 11386
all 11387
imp 11388 89
all 11389
imp 11390 89
imp 11377 11391
imp 441 11392
spec 520 17 2532
spec 11393 5 11394
mp 571 11395 2532
mp 578 11396 2532
+ 10067 112
= 5 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 10641 11403
imp 11404 89
imp 774 9705
imp 758 11406
all 11407
all 11408
imp 11409 89
imp 11405 11410
imp 11411 89
imp 11412 89
all 11413
imp 11414 89
s 10780
* 505 446
+ 11417 17
* 11416 11418
+ 446 11419
= 11420 540
imp 11421 89
all 11422
imp 11423 89
imp 11424 89
imp 538 11425
imp 11426 89
* 10093 112
s 11428
* 10092 597
+ 11430 127
* 11429 11431
+ 597 11432
= 11433 599
imp 11434 89
all 11435
imp 11436 89
imp 11437 89
imp 596 11438
imp 11439 89
imp 606 11440
imp 589 11441
all 11442
all 11443
imp 11444 89
imp 11427 11445
imp 11446 89
s 399
* 263 127
+ 11449 5
* 11448 11450
+ 127 11451
spec 11413 11452 2532
= 25 505
imp 11454 89
all 11455
imp 11456 89
imp 121 8904
spec 175 5 2532
spec 11458 263 11459
= 128 505
imp 11461 89
all 11462
imp 11463 89
= 25 127
imp 11465 89
all 11466
imp 11467 89
= 113 446
imp 11469 89
all 11470
imp 11471 89
imp 9498 121
imp 11472 11473
= 128 17
imp 11475 89
all 11476
imp 11477 89
imp 108 710
imp 11478 11479
all 11480
spec 125 5 2532
spec 11481 112 11482
spec 11474 263 11483
mp 11468 11484 2532
+ 2617 1
= 11486 505
imp 11487 89
all 11488
imp 11489 89
= 128 2617
imp 11491 89
all 11492
imp 11493 89
= 1529 2619
imp 11495 89
all 11496
imp 11497 89
+ 2619 1
= 11499 5
imp 11500 89
all 11501
imp 11502 89
imp 11503 9498
imp 11498 11504
= 1030 17
imp 11506 89
all 11507
imp 11508 89
imp 108 2548
imp 11509 11510
all 11511
spec 125 112 2532
spec 11512 4343 11513
spec 11505 263 11514
= 112 4343
imp 3538 9498
spec 110 112 2532
spec 11517 4343 11518
= 1 2617
spec 56 112 2532
refl 4343
law 11522
subst 11520 4343 112 11521 11523
mp 11516 11519 11524
mp 11494 11515 11525
= 128 127
imp 11527 89
all 11528
imp 11529 89
= 11499 643
imp 11531 89
all 11532
imp 11533 89
imp 9498 11534
imp 7628 11535
= 313 638
imp 11537 89
all 11538
imp 11539 89
+ 4341 1
= 11541 952
imp 11542 89
all 11543
imp 11544 89
imp 108 11545
imp 11540 11546
all 11547
= 11541 148
imp 11549 89
all 11550
imp 11551 89
imp 108 11552
imp 571 11553
all 11554
all 11555
spec 157 51 2532
spec 11556 168 11557
spec 11548 112 11558
spec 11536 112 11559
mp 7624 11560 7637
spec 92 112 2532
mp 11530 11561 11562
mp 11490 11526 11563
mp 11464 11485 11564
mp 11457 11460 11565
mp 538 2532 11566
* 1 11450
+ 11568 127
* 11569 264
+ 11570 5
= 11452 11571
spec 11422 11569 2532
s 548
* 11574 11418
+ 446 11575
* 1 11418
+ 11577 446
* 11578 506
+ 11579 17
= 11576 11580
s 10642
* 10061 590
+ 11583 5
* 11582 11584
+ 590 11585
* 1 11584
+ 11587 590
* 11588 10062
+ 11589 5
= 11586 11590
all 11591
s 10665
* 10092 17
+ 11594 5
* 11593 11595
+ 17 11596
* 1 11595
+ 11598 17
* 11599 10093
+ 11600 5
= 11597 11601
all 11602
all 11603
spec 533 263 2532
spec 11604 127 11605
spec 11592 5 11606
spec 11581 1 11607
mp 11572 11573 11608
intro 11609
mp 11424 11567 11610
intro 11611
mp 11427 2532 11612
= 10720 11432
imp 11614 89
all 11615
imp 11616 89
* 9232 1
= 11618 5
imp 11619 89
all 11620
imp 11621 89
= 6588 9269
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 9268 11627
imp 11628 89
imp 11622 11629
imp 9276 11630
+ 11583 112
* 11366 11632
= 169 9278
imp 11634 89
all 11635
imp 11636 89
+ 9283 17
= 798 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
* 9278 1
= 11646 5
imp 11647 89
all 11648
imp 11649 89
+ 798 5
= 11651 11638
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11637 11656
imp 11657 89
imp 11650 11658
imp 11645 11659
all 11660
= 169 9829
imp 11662 89
all 11663
imp 11664 89
+ 9834 17
= 1036 11666
imp 11667 89
all 11668
imp 11669 89
imp 11670 89
imp 11665 11671
imp 11672 89
* 9829 1
= 11674 5
imp 11675 89
all 11676
imp 11677 89
+ 1036 5
= 11679 11666
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 11665 11684
imp 11685 89
imp 11678 11686
imp 11673 11687
all 11688
all 11689
= 1179 540
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
imp 538 11695
imp 11696 89
+ 1179 5
= 11698 540
imp 11699 89
all 11700
imp 11701 89
imp 11702 89
imp 538 11703
imp 11704 89
imp 552 11705
imp 11697 11706
all 11707
all 11708
all 11709
spec 566 590 2532
spec 11710 446 11711
spec 11690 5 11712
spec 11661 1 11713
spec 11631 11633 11714
mp 606 11715 2532
= 10720 11429
imp 11717 89
all 11718
imp 11719 89
* 848 597
s 11721
* 11722 127
s 11723
= 11618 11724
imp 11725 89
all 11726
imp 11727 89
* 11724 5
= 11618 11729
imp 11730 89
all 11731
imp 11732 89
imp 11728 11733
= 11646 17
imp 11735 89
all 11736
imp 11737 89
= 11646 69
imp 11739 89
all 11740
imp 11741 89
imp 11738 11742
all 11743
spec 346 11363 2532
spec 11744 11366 11745
spec 11734 11632 11746
* 6 597
s 11748
* 11749 1
= 11750 11724
imp 11751 89
all 11752
imp 11753 89
imp 2543 11754
spec 11755 5 2532
mp 589 11756 2532
mp 11720 11747 11757
mp 11617 11716 11758
intro 11759
intro 11760
gen 11761
gen 11762
mp 11444 11613 11763
intro 11764
mp 11447 11453 11765
intro 11766
mp 11415 2532 11767
intro 11768
gen 11769
mp 11374 11397 11770
intro 11771
dne 11772
intro 11773
intro 11774
intro 11775
gen 11776
gen 11777
gen 11778
gen 11779
mp 630 11357 11780
intro 11781
mp 538 2532 2532
intro 11783
intro 11784
mp 546 2532 11785
intro 11786
dne 11787
mp 538 2532 11788
mp 544 2532 2532
intro 11790
intro 11791
mp 546 2532 11792
intro 11793
dne 11794
+ 590 17
= 11796 11398
imp 11797 89
all 11798
imp 11799 89
= 10642 17
imp 11801 89
all 11802
+ 10098 127
= 2970 11804
imp 11805 89
all 11806
imp 11807 89
* 8 10062
+ 11809 112
= 11796 11810
spec 11806 8 2532
* 18 10093
+ 11813 127
= 3460 11814
* 5 10062
+ 11816 112
subst 6875 590 11817 2532 6984
* 17 10093
+ 11819 127
+ 11820 1
= 11821 11814
* 10093 5
= 1 11823
refl 10642
law 11825
subst 11824 10642 17 2532 11826
subst 7506 17 10642 11827 7514
+ 11820 11823
= 11829 1
* 1 2608
* 5 2608
+ 2881 112
+ 11832 11833
+ 5 11834
+ 2651 11835
+ 11831 11836
+ 1 11837
= 1 11814
= 11814 1
+ 11832 2881
+ 5 11841
+ 2651 11842
+ 11831 11843
+ 1 11844
+ 11845 112
* 17 2663
+ 11847 2883
+ 17 11848
+ 2840 11849
+ 2837 11850
+ 5 11851
+ 11852 127
= 11853 1
+ 11844 112
+ 1 11855
+ 11851 127
+ 5 11857
= 11858 8
= 11857 1
+ 11843 112
+ 11831 11861
+ 11850 127
+ 2837 11863
+ 2837 1
= 11864 11865
= 11863 1
+ 11842 112
+ 2651 11868
+ 11849 127
+ 2840 11870
+ 2840 1
= 11871 11872
= 11870 1
+ 11841 112
+ 5 11875
+ 11848 127
+ 17 11877
= 11878 25
+ 11848 1
+ 2883 1
+ 11847 11881
= 11880 11882
* 112 2875
+ 11884 5
+ 11885 1
+ 11884 8
= 11886 11887
all 11888
spec 23 11832 2532
spec 11889 2881 11890
spec 11883 112 11891
refl 11876
law 11893
subst 11879 11875 11834 11892 11894
+ 11849 1
+ 17 11880
= 11896 11897
+ 112 8
= 159 11899
all 11900
spec 23 5 2532
spec 11901 11841 11902
spec 11898 112 11903
subst 11874 11876 11835 11895 11904
refl 11869
law 11906
subst 11873 11868 11835 11905 11907
+ 11850 1
+ 2840 11896
= 11909 11910
+ 2842 5
+ 11912 1
+ 2842 8
= 11913 11914
all 11915
spec 23 2651 2532
spec 11916 11842 11917
spec 11911 112 11918
subst 11867 11869 11836 11908 11919
refl 11862
law 11921
subst 11866 11861 11836 11920 11922
+ 11851 1
+ 2837 11909
= 11924 11925
* 17 2875
+ 11927 5
+ 11928 1
+ 11927 8
= 11929 11930
all 11931
spec 23 11831 2532
spec 11932 11843 11933
spec 11926 112 11934
subst 11860 11862 11837 11923 11935
refl 11856
law 11937
subst 11859 11855 11837 11936 11938
+ 11852 1
+ 5 11924
= 11940 11941
spec 23 1 2532
spec 22 11844 11943
spec 11942 112 11944
subst 11854 11856 11838 11939 11945
= 11814 2807
= 11813 1
+ 2608 446
+ 51 11949
* 13 11950
+ 5 17
+ 2663 590
+ 51 11953
* 11952 11954
= 11955 1
+ 11831 2651
+ 1 11957
+ 11958 11842
+ 2837 2840
+ 5 11960
+ 11961 11849
= 11962 1
+ 11957 11842
+ 1 11964
+ 11960 11849
+ 5 11966
= 11967 8
+ 11960 1
+ 2837 11872
= 11969 11970
spec 11932 2651 11933
spec 11971 11842 11972
refl 11965
law 11974
subst 11968 11964 11844 11973 11975
+ 11961 1
+ 5 11969
= 11977 11978
spec 22 11957 11943
spec 11979 11842 11980
subst 11963 11965 11845 11976 11981
* 1 11950
* 5 11950
+ 11983 11984
* 5 11954
* 17 11954
+ 11986 11987
= 11988 1
+ 11958 11984
+ 11961 11987
= 11991 11977
= 11987 1
* 5 51
* 5 11949
+ 11994 11995
* 17 51
* 17 11953
+ 11997 11998
= 11999 1
+ 5 11995
+ 17 11998
= 12002 25
* 17 2664
+ 11847 70
= 12004 12005
* 112 8
+ 148 335
= 12007 12008
all 12009
spec 74 5 2532
spec 12010 2608 12011
spec 12006 446 12012
refl 12001
law 12014
subst 12003 11995 11841 12013 12015
+ 1 11998
= 11999 12017
spec 53 5 2532
refl 11996
law 12020
subst 12018 11994 5 12019 12021
subst 12000 12001 11842 12016 12022
* 17 313
+ 11997 70
= 12024 12025
spec 12010 51 12011
spec 12026 11949 12027
subst 11993 11996 11842 12023 12028
refl 11990
law 12030
subst 11992 11984 11842 12029 12031
+ 1 11987
= 11988 12033
= 11986 1
* 1 11949
+ 52 12036
* 5 11953
+ 11994 12038
= 12039 1
+ 1 12036
+ 5 12038
= 12042 8
* 5 2664
+ 2837 59
= 12044 12045
spec 74 1 2532
spec 73 2608 12047
spec 12046 446 12048
refl 12041
law 12050
subst 12043 12036 11957 12049 12051
+ 1 12038
= 12039 12053
spec 53 1 2532
refl 12037
law 12056
subst 12054 52 1 12055 12057
subst 12040 12041 11958 12052 12058
* 5 313
+ 11994 59
= 12060 12061
spec 73 51 12047
spec 12062 11949 12063
subst 12035 12037 11958 12059 12064
refl 11985
law 12066
subst 12034 11983 11958 12065 12067
subst 11989 11990 11959 12032 12068
* 11952 1
+ 59 70
= 12070 12071
spec 80 1 2532
spec 79 5 12073
spec 12072 11950 12074
subst 11956 11985 11959 12069 12075
subst 11956 11959 11845 11982 12076
* 13 10062
* 11952 10093
= 12079 12070
= 10093 1
+ 11949 51
+ 11953 51
= 12083 1
+ 2608 2612
+ 2663 313
+ 51 2664
= 12086 12087
+ 2875 8
+ 2875 1
+ 5 12090
= 12089 12091
all 12092
spec 34 2608 2532
spec 12093 51 12094
spec 12088 446 12095
+ 2608 1690
+ 2663 1684
= 12098 2664
refl 12097
law 12100
subst 12099 1690 2612 2656 12101
+ 11953 1
+ 2663 1030
= 12103 12104
+ 2875 5
+ 12106 1
= 12107 12089
all 12108
spec 23 2608 2532
spec 12109 446 12110
spec 12105 51 12111
subst 12084 12097 12085 12102 12112
subst 12084 12085 11950 12096 12113
s 11949
= 1 12083
+ 11949 0
s 12117
+ 11953 0
s 12119
= 12120 193
add0 11949
law 12122
refl 12118
law 12124
subst 12121 12117 11949 12123 12125
addS 11949 0
law 12127
subst 12084 12118 12115 12126 12128
refl 12082
law 12130
subst 12116 12082 12115 12129 12131
= 10093 193
= 10092 1
* 2033 446
* 2612 590
= 12136 1
+ 446 2608
spec 2654 2608 2655
+ 2619 2608
+ 6608 2663
= 12141 2665
spec 56 446 2532
refl 12140
law 12144
subst 12142 2619 446 12143 12145
* 2612 1
+ 55 1671
= 12147 12148
spec 2646 127 2647
spec 12149 446 12150
subst 12137 12140 12138 12146 12151
subst 12137 12138 11949 12139 12152
= 10092 2626
= 638 1
= 1529 2669
spec 15 127 2532
spec 12156 51 12157
= 1 1690
= 1690 1
+ 446 0
s 12161
= 12162 193
add0 127
law 12164
refl 2817
law 12166
subst 12163 2816 127 12165 12167
addS 127 0
law 12169
subst 12160 2817 636 12168 12170
refl 2811
law 12172
subst 12159 2811 636 12171 12173
subst 12155 2811 2033 12158 12174
refl 10061
law 12176
subst 12154 636 2033 12175 12177
subst 12134 12135 11949 12153 12178
refl 10062
law 12180
subst 12133 10061 11949 12179 12181
subst 12081 12115 12082 12132 12182
subst 12081 12082 11950 12114 12183
refl 12078
law 12185
subst 12080 10062 11950 12184 12186
= 11813 10098
spec 11339 1 11340
refl 11809
law 12190
subst 12188 8 13 12189 12191
subst 11948 12078 11951 12187 12192
subst 11948 11951 11845 12077 12193
refl 11810
law 12195
subst 11947 11809 11845 12194 12196
subst 11840 11846 11838 11946 12197
subst 11839 11810 11838 12198 12196
+ 11835 11958
+ 2883 127
+ 11847 12201
+ 17 12202
+ 12203 11961
= 12204 1
+ 2651 11834
+ 11831 12206
+ 1 12207
+ 5 12208
+ 2840 12202
+ 2837 12210
+ 5 12211
+ 17 12212
= 12213 1
+ 5 12207
+ 1 12215
+ 17 12211
+ 5 12217
= 12218 8
= 12217 1
+ 5 12206
+ 11831 12221
+ 17 12210
+ 2837 12223
= 12224 11865
+ 17 11872
+ 2840 25
= 12226 12227
+ 5 113
= 11899 12229
all 12230
spec 34 5 2532
spec 12231 2651 12232
spec 12228 11834 12233
refl 12222
law 12235
subst 12225 12221 11836 12234 12236
+ 17 11865
+ 2837 25
= 12238 12239
spec 12231 11831 12232
spec 12240 12206 12241
subst 12220 12222 11837 12237 12242
refl 12216
law 12244
subst 12219 12215 11837 12243 12245
spec 12231 1 12232
spec 32 12207 12247
subst 12214 12216 11838 12246 12248
+ 11834 11958
+ 5 12250
+ 12202 11961
+ 17 12252
= 12253 25
= 12252 1
+ 2651 11833
+ 11831 12256
+ 1 12257
+ 11832 12258
+ 2840 12201
+ 2837 12260
+ 5 12261
+ 11847 12262
= 12263 1
+ 11832 12257
+ 1 12265
+ 11847 12261
+ 5 12267
= 12268 8
= 12267 1
+ 11832 12256
+ 11831 12271
+ 11847 12260
+ 2837 12273
= 12274 11865
+ 11847 11872
+ 11847 1
+ 2840 12277
= 12276 12278
+ 11884 1
+ 5 12280
= 11887 12281
all 12282
spec 34 11832 2532
spec 12283 2651 12284
spec 12279 11833 12285
refl 12272
law 12287
subst 12275 12271 12206 12286 12288
+ 11847 11865
+ 2837 12277
= 12290 12291
spec 12283 11831 12284
spec 12292 12256 12293
subst 12270 12272 12207 12289 12294
refl 12266
law 12296
subst 12269 12265 12207 12295 12297
+ 11847 8
+ 5 12277
= 12299 12300
spec 12283 1 12284
spec 12301 12257 12302
subst 12264 12266 12208 12298 12303
+ 11833 11958
+ 11832 12305
+ 12201 11961
+ 11847 12307
= 12308 12277
= 12307 1
+ 2651 112
+ 11831 12311
+ 1 12312
+ 2881 12313
+ 2840 127
+ 2837 12315
+ 5 12316
+ 2883 12317
= 12318 1
+ 2881 12312
+ 1 12320
+ 2883 12316
+ 5 12322
= 12323 8
= 12322 1
+ 2881 12311
+ 11831 12326
+ 2883 12315
+ 2837 12328
= 12329 11865
+ 2883 11872
+ 2840 11881
= 12331 12332
+ 6290 8
+ 6290 1
+ 5 12335
= 12334 12336
all 12337
spec 34 2881 2532
spec 12338 2651 12339
spec 12333 112 12340
refl 12327
law 12342
subst 12330 12326 12256 12341 12343
+ 2883 11865
+ 2837 11881
= 12345 12346
spec 12338 11831 12339
spec 12347 12311 12348
subst 12325 12327 12257 12344 12349
refl 12321
law 12351
subst 12324 12320 12257 12350 12352
+ 2883 8
+ 5 11881
= 12354 12355
spec 12338 1 12339
spec 12356 12312 12357
subst 12319 12321 12258 12353 12358
+ 112 11958
+ 2881 12360
+ 127 11961
+ 2883 12362
= 12363 11881
= 12362 1
+ 112 11957
+ 1 12366
+ 127 11960
+ 5 12368
= 12369 8
= 12368 1
+ 112 2651
+ 11831 12372
+ 127 2840
+ 2837 12374
= 12375 11865
spec 2808 2651 2809
refl 12373
law 12378
subst 12376 12372 12311 12377 12379
+ 127 11865
+ 2837 128
= 12381 12382
+ 446 8
+ 5 1529
= 12384 12385
all 12386
spec 34 112 2532
spec 12387 11831 12388
spec 12383 2651 12389
subst 12371 12373 12312 12380 12390
refl 12367
law 12392
subst 12370 12366 12312 12391 12393
+ 127 8
+ 5 128
= 12395 12396
spec 12387 1 12388
spec 12397 11957 12398
subst 12365 12367 12313 12394 12399
refl 12361
law 12401
subst 12364 12360 12313 12400 12402
+ 12201 1
+ 2883 128
= 12404 12405
+ 6290 5
+ 12407 1
= 12408 12334
all 12409
spec 23 2881 2532
spec 12410 112 12411
spec 12406 11958 12412
subst 12310 12361 12314 12403 12413
subst 12310 12314 12258 12359 12414
refl 12306
law 12416
subst 12309 12305 12258 12415 12417
+ 12202 1
+ 11847 12404
= 12419 12420
spec 11889 11833 11890
spec 12421 11958 12422
subst 12255 12306 12259 12418 12423
subst 12255 12259 12208 12304 12424
refl 12251
law 12426
subst 12254 12250 12208 12425 12427
+ 12203 1
+ 17 12419
= 12429 12430
spec 11901 11834 11902
spec 12431 11958 12432
subst 12205 12251 12209 12428 12433
subst 12205 12209 11838 12249 12434
+ 11835 10642
+ 12203 11823
= 12437 12429
= 11823 1
* 11950 1
* 11954 5
= 12441 1
* 11949 1
+ 55 12443
* 11953 5
+ 244 12445
= 12446 1
+ 1 12443
+ 5 12445
= 12449 8
= 12445 1
* 2608 1
+ 12452 1671
+ 2874 2709
= 12454 1
+ 11831 1671
+ 2837 2709
= 12457 11865
spec 2627 1 2628
refl 12456
law 12460
subst 12458 1671 2651 12459 12461
+ 1 2709
= 12454 12463
= 2874 1
* 127 2651
= 2878 1
* 1 127
* 12468 446
* 2881 1
* 5 1671
= 12470 12471
spec 86 1 2532
spec 85 127 12473
spec 12472 446 12474
* 4328 446
= 2890 2626
= 1671 2651
spec 66 127 2532
spec 12478 1 12479
refl 12476
law 12481
subst 12477 4328 12468 12480 12482
= 1 2890
* 2889 1
* 446 59
= 12485 12486
* 2709 1
* 590 59
= 12488 12489
all 12490
spec 86 127 2532
spec 12491 1 12492
spec 12487 446 12493
subst 12484 12476 12466 12494 12482
subst 12467 12476 12469 12483 12495
subst 12467 12469 11831 12475 12496
* 127 1671
= 2913 1671
refl 12498
law 12500
subst 12499 1671 2651 12459 12501
* 2663 1
* 446 2625
= 12503 12504
spec 12491 446 12492
spec 12505 1 12506
subst 12465 12498 12466 12502 12507
subst 12465 12466 11831 12497 12508
refl 12453
law 12510
subst 12464 12452 11831 12509 12511
subst 12455 12456 11957 12462 12512
* 11953 1
+ 12503 2625
= 12514 12515
* 12106 1
+ 2919 59
= 12517 12518
all 12519
spec 80 2608 2532
spec 12520 446 12521
spec 12516 1 12522
subst 12451 12453 11957 12513 12523
refl 12448
law 12525
subst 12450 12443 11957 12524 12526
+ 1 12445
= 12446 12528
spec 56 1 2532
refl 12444
law 12531
subst 12529 55 1 12530 12532
subst 12447 12448 11958 12527 12533
* 11954 1
+ 55 12514
= 12535 12536
spec 2646 11949 2647
spec 12537 1 12538
subst 12442 12444 11958 12534 12539
= 11823 64
subst 12541 10062 11950 12184 11826
subst 12439 12440 11958 12540 12542
refl 12436
law 12544
subst 12438 10642 11958 12543 12545
+ 1 11823
= 11829 12547
= 11820 1
= 11820 2807
= 11819 1
= 11819 70
refl 11816
law 12553
subst 12552 10062 11950 12184 12554
subst 12551 11984 11842 12029 12555
refl 11817
law 12557
subst 12550 11816 11842 12556 12558
subst 12549 11868 11835 11905 12559
+ 11817 10642
refl 12561
law 12562
subst 12548 11817 11835 12560 12563
subst 11830 12436 12200 12546 12564
subst 11830 12200 11838 12435 12565
subst 11830 11838 11810 12199 12566
subst 11822 10642 17 11828 12567
subst 11815 11817 590 11818 12568
mp 11811 11812 12569
intro 12570
mp 11808 2532 12571
intro 12572
gen 12573
mp 11803 2532 12574
intro 12575
dne 12576
mp 11800 2532 12577
intro 12578
gen 12579
mp 543 11795 12580
intro 12581
dne 12582
mp 557 11789 12583
intro 12584
intro 12585
intro 12586
gen 12587
gen 12588
gen 12589
gen 12590
gen 12591
mp 567 11782 12592
intro 12593
+ 6868 17
* 741 12595
+ 112 12596
= 12597 1
* 5 112
* 1 12599
* 1 3941
* 112 112
* 17 12602
* 1 12603
+ 17 3941
+ 5 12605
+ 12604 12606
+ 12601 12607
+ 12600 12608
+ 64 12609
* 5 12595
+ 12611 112
* 12612 636
+ 12613 17
= 1 12614
= 12614 1
+ 12604 12605
+ 12601 12617
+ 12600 12618
+ 64 12619
+ 12620 5
* 17 127
* 5 12622
* 5 4257
* 127 127
* 112 12625
* 5 12626
+ 112 4257
+ 12627 12628
+ 12624 12629
+ 12623 12630
+ 3937 12631
+ 12632 17
= 12633 1
+ 12619 5
+ 64 12635
+ 12631 17
+ 3937 12637
+ 3937 1
= 12638 12639
= 12637 1
+ 12618 5
+ 12600 12642
+ 12630 17
+ 12623 12644
+ 12623 1
= 12645 12646
= 12644 1
+ 12617 5
+ 12601 12649
+ 12629 17
+ 12624 12651
+ 12624 1
= 12652 12653
= 12651 1
+ 12605 5
+ 12604 12656
+ 12628 17
+ 12627 12658
+ 12627 1
= 12659 12660
= 12658 1
+ 5 3941
+ 17 12663
+ 112 25
+ 17 113
= 12665 12666
all 12397
spec 34 17 2532
spec 12668 5 12669
spec 12667 3941 12670
+ 3941 5
+ 17 12672
+ 4257 17
+ 112 12674
= 12675 113
+ 4257 1
+ 1 4257
= 12677 12678
spec 15 3941 2532
spec 12679 5 12680
refl 12673
law 12682
subst 12676 12672 12663 12681 12683
+ 12628 1
+ 112 12677
= 12685 12686
+ 4326 1
= 12688 12395
all 12689
spec 23 17 2532
spec 12690 3941 12691
spec 12687 5 12692
subst 12662 12673 12664 12684 12693
subst 12662 12664 12606 12671 12694
refl 12657
law 12696
subst 12661 12656 12606 12695 12697
+ 12629 1
+ 12627 12685
= 12699 12700
* 446 446
* 127 12702
* 17 12703
+ 12704 5
+ 12705 1
+ 12704 8
= 12706 12707
all 12708
spec 23 12604 2532
spec 12709 12605 12710
spec 12701 5 12711
subst 12655 12657 12607 12698 12712
refl 12650
law 12714
subst 12654 12649 12607 12713 12715
+ 12630 1
+ 12624 12699
= 12717 12718
* 17 2608
+ 12720 5
+ 12721 1
+ 12720 8
= 12722 12723
all 12724
spec 23 12601 2532
spec 12725 12617 12726
spec 12719 5 12727
subst 12648 12650 12608 12716 12728
refl 12643
law 12730
subst 12647 12642 12608 12729 12731
+ 12631 1
+ 12623 12717
= 12733 12734
* 112 446
* 17 12736
+ 12737 5
+ 12738 1
+ 12737 8
= 12739 12740
all 12741
spec 23 12600 2532
spec 12742 12618 12743
spec 12735 5 12744
subst 12641 12643 12609 12732 12745
refl 12636
law 12747
subst 12640 12635 12609 12746 12748
+ 12632 1
+ 3937 12733
= 12750 12751
+ 12672 1
+ 3941 8
= 12753 12754
all 12755
spec 23 64 2532
spec 12756 12619 12757
spec 12752 5 12758
subst 12634 12636 12610 12749 12759
= 12614 42
= 12613 1
+ 12601 17
+ 64 12763
* 12764 1859
+ 12624 112
+ 3937 12766
* 12767 2033
= 12768 1
+ 64 12600
+ 12770 12618
+ 3937 12623
+ 12772 1
+ 3937 12646
= 12773 12774
spec 12756 12600 12757
spec 12775 12618 12776
* 64 1859
* 12763 1859
+ 12778 12779
* 3937 2033
* 12766 2033
+ 12781 12782
= 12783 1
+ 12770 12779
+ 12772 12782
= 12786 12773
= 12782 1
+ 12601 12604
+ 12789 12605
+ 12624 12627
+ 12791 1
+ 12624 12660
= 12792 12793
spec 12725 12604 12726
spec 12794 12605 12795
* 12601 1859
* 17 1859
+ 12797 12798
* 12624 2033
* 112 2033
+ 12800 12801
= 12802 1
+ 12789 12798
+ 12791 12801
= 12805 12792
= 12801 1
+ 11997 3941
* 112 51
+ 12809 4257
= 12810 12678
spec 53 17 2532
refl 12808
law 12813
subst 12811 11997 17 12812 12814
* 112 313
+ 12809 335
= 12816 12817
* 127 8
+ 3974 4328
= 12819 12820
all 12821
spec 74 17 2532
spec 12822 51 12823
spec 12818 112 12824
subst 12807 12808 12605 12815 12825
refl 12804
law 12827
subst 12806 12798 12605 12826 12828
+ 1 12801
= 12802 12830
= 12800 1
* 12601 51
* 12601 112
+ 12833 12834
* 12624 51
* 12624 127
+ 12836 12837
= 12838 1
+ 12601 12834
+ 12624 12837
= 12841 12653
= 12837 1
* 3941 112
* 1 12844
* 4257 127
* 5 12846
= 12847 59
* 112 4328
= 4260 12849
spec 3978 112 3979
spec 12850 112 12851
refl 12845
law 12853
subst 12848 12844 12603 12852 12854
* 12624 1
* 5 4260
= 12856 12857
spec 85 3941 12473
spec 12858 112 12859
subst 12843 12845 12604 12855 12860
refl 12840
law 12862
subst 12842 12834 12604 12861 12863
+ 1 12837
= 12838 12865
spec 53 12601 2532
refl 12835
law 12868
subst 12866 12833 12601 12867 12869
subst 12839 12840 12789 12864 12870
* 12624 313
+ 12836 12856
= 12872 12873
* 12720 8
* 12720 5
* 12720 1
+ 12876 12877
= 12875 12878
all 12879
spec 74 12601 2532
spec 12880 51 12881
spec 12874 112 12882
subst 12832 12835 12789 12871 12883
refl 12799
law 12885
subst 12831 12797 12789 12884 12886
subst 12803 12804 12790 12829 12887
* 12766 1
+ 12856 335
= 12889 12890
* 12721 1
+ 12877 59
= 12892 12893
all 12894
spec 80 12601 2532
spec 12895 17 12896
spec 12891 1859 12897
subst 12788 12799 12790 12888 12898
subst 12788 12790 12618 12796 12899
refl 12785
law 12901
subst 12787 12779 12618 12900 12902
+ 1 12782
= 12783 12904
= 12781 1
* 64 51
* 64 112
+ 12907 12908
* 3937 51
* 3937 127
+ 12910 12911
= 12912 1
+ 64 12908
+ 3937 12911
= 12915 12639
* 3937 1
* 5 70
= 12917 12918
spec 85 5 12473
spec 12919 112 12920
refl 12914
law 12922
subst 12916 12908 12600 12921 12923
+ 1 12911
= 12912 12925
spec 53 64 2532
refl 12909
law 12928
subst 12926 12907 64 12927 12929
subst 12913 12914 12770 12924 12930
* 3937 313
+ 12910 12917
= 12932 12933
* 3941 8
* 3941 5
+ 12936 4245
= 12935 12937
all 12938
spec 74 64 2532
spec 12939 51 12940
spec 12934 112 12941
subst 12906 12909 12770 12931 12942
refl 12780
law 12944
subst 12905 12778 12770 12943 12945
subst 12784 12785 12771 12903 12946
* 12767 1
+ 12917 12889
= 12948 12949
* 12672 1
+ 4245 59
= 12951 12952
all 12953
spec 80 64 2532
spec 12954 12763 12955
spec 12950 1859 12956
subst 12769 12780 12771 12947 12957
subst 12769 12771 12620 12777 12958
* 12764 380
* 12767 636
= 12961 12948
refl 12960
law 12963
subst 12962 380 1859 2830 12964
= 12613 3277
= 12612 1
+ 64 12601
+ 12968 17
+ 3937 12624
+ 12970 1
+ 3937 12653
= 12971 12972
spec 12756 12601 12757
spec 12973 17 12974
= 12612 3460
= 12611 1
* 1 12663
* 5 25
+ 3937 59
= 12979 12980
spec 73 5 12047
spec 12981 3941 12982
= 12611 59
= 12595 1
= 12595 42
= 4328 12468
spec 66 112 2532
spec 12987 17 12988
refl 523
law 12990
subst 12986 430 3941 12989 12991
subst 12985 12672 12663 12681 12992
refl 526
law 12994
subst 12984 523 12663 12993 12995
subst 12977 12978 12968 12983 12996
refl 527
law 12998
subst 12976 526 12968 12997 12999
subst 12967 12969 12764 12975 13000
refl 528
law 13002
subst 12966 527 12764 13001 13003
subst 12762 12960 12765 12965 13004
subst 12762 12765 12620 12959 13005
refl 529
law 13007
subst 12761 528 12620 13006 13008
subst 12616 12621 12610 12760 13009
subst 12615 529 12610 13010 13008
+ 12604 12663
+ 12601 13012
+ 12600 13013
+ 64 13014
+ 17 13015
+ 17 4257
+ 12627 13017
+ 12624 13018
+ 12623 13019
+ 3937 13020
+ 112 13021
= 13022 1
+ 17 13014
+ 64 13024
+ 112 13020
+ 3937 13026
= 13027 12639
= 13026 1
+ 17 13013
+ 12600 13030
+ 112 13019
+ 12623 13032
= 13033 12646
= 13032 1
+ 17 13012
+ 12601 13036
+ 112 13018
+ 12624 13038
= 13039 12653
= 13038 1
+ 12604 12664
+ 112 13017
+ 12627 13043
= 13044 12660
refl 13042
law 13046
subst 13045 12664 12606 12671 13047
+ 112 12660
+ 12627 113
= 13049 13050
spec 12668 12604 12669
spec 13051 12663 13052
subst 13041 13042 12607 13048 13053
refl 13037
law 13055
subst 13040 13036 12607 13054 13056
+ 112 12653
+ 12624 113
= 13058 13059
spec 12668 12601 12669
spec 13060 13012 13061
subst 13035 13037 12608 13057 13062
refl 13031
law 13064
subst 13034 13030 12608 13063 13065
+ 112 12646
+ 12623 113
= 13067 13068
spec 12668 12600 12669
spec 13069 13013 13070
subst 13029 13031 12609 13066 13071
refl 13025
law 13073
subst 13028 13024 12609 13072 13074
+ 112 12639
+ 3937 113
= 13076 13077
spec 12668 64 12669
spec 13078 13014 13079
subst 13023 13025 12610 13075 13080
= 12597 113
= 12596 1
+ 1 4047
+ 51 13084
* 13085 12663
* 5 127
+ 5 13087
+ 51 13088
* 13089 13017
= 13090 1
+ 12600 12789
+ 64 13092
+ 12663 13093
+ 12623 12791
+ 3937 13095
+ 13017 13096
= 13097 1
+ 12604 3941
+ 12601 13099
+ 12600 13100
+ 64 13101
+ 5 13102
+ 12627 4257
+ 12624 13104
+ 12623 13105
+ 3937 13106
+ 17 13107
= 13108 1
+ 5 13101
+ 64 13110
+ 17 13106
+ 3937 13112
= 13113 12639
= 13112 1
+ 5 13100
+ 12600 13116
+ 17 13105
+ 12623 13118
= 13119 12646
= 13118 1
+ 5 13099
+ 12601 13122
+ 17 13104
+ 12624 13124
= 13125 12653
+ 17 12660
+ 12627 25
= 13127 13128
spec 12231 12604 12232
spec 13129 3941 13130
refl 13123
law 13132
subst 13126 13122 13012 13131 13133
+ 17 12653
+ 12624 25
= 13135 13136
spec 12231 12601 12232
spec 13137 13099 13138
subst 13121 13123 13013 13134 13139
refl 13117
law 13141
subst 13120 13116 13013 13140 13142
+ 17 12646
+ 12623 25
= 13144 13145
spec 12231 12600 12232
spec 13146 13100 13147
subst 13115 13117 13014 13143 13148
refl 13111
law 13150
subst 13114 13110 13014 13149 13151
+ 17 12639
+ 3937 25
= 13153 13154
spec 12231 64 12232
spec 13155 13101 13156
subst 13109 13111 13015 13152 13157
+ 3941 13093
+ 5 13159
+ 4257 13096
+ 17 13161
= 13162 25
= 13161 1
+ 3941 13092
+ 64 13165
+ 4257 13095
+ 3937 13167
= 13168 12639
= 13167 1
+ 3941 12789
+ 12600 13171
+ 4257 12791
+ 12623 13173
= 13174 12646
= 13173 1
+ 3941 12604
+ 12601 13177
+ 4257 12627
+ 12624 13179
= 13180 12653
spec 12679 12604 12680
refl 13178
law 13183
subst 13181 13177 13099 13182 13184
+ 4257 12653
+ 12624 12677
= 13186 13187
+ 2608 8
+ 2608 1
+ 5 13190
= 13189 13191
all 13192
spec 34 3941 2532
spec 13193 12601 13194
spec 13188 12604 13195
subst 13176 13178 13100 13185 13196
refl 13172
law 13198
subst 13175 13171 13100 13197 13199
+ 4257 12646
+ 12623 12677
= 13201 13202
spec 13193 12600 13194
spec 13203 12789 13204
subst 13170 13172 13101 13200 13205
refl 13166
law 13207
subst 13169 13165 13101 13206 13208
+ 4257 12639
+ 3937 12677
= 13210 13211
spec 13193 64 13194
spec 13212 13092 13213
subst 13164 13166 13102 13209 13214
refl 13160
law 13216
subst 13163 13159 13102 13215 13217
+ 13017 1
+ 17 12677
= 13219 13220
spec 11901 3941 11902
spec 13221 13093 13222
subst 13098 13160 13103 13218 13223
subst 13098 13103 13015 13158 13224
* 51 12663
* 13084 12663
+ 13226 13227
* 51 13017
* 13088 13017
+ 13229 13230
= 13231 1
+ 12663 13227
+ 13017 13230
= 13234 13219
= 13230 1
+ 12600 12604
+ 12968 13237
+ 12623 12627
+ 12970 13239
= 13240 1
+ 12601 13237
+ 64 13242
+ 12624 13239
+ 3937 13244
= 13245 12639
+ 12624 12646
+ 12623 12653
= 13247 13248
+ 12720 1
+ 5 13250
= 12723 13251
all 13252
spec 34 12601 2532
spec 13253 12600 13254
spec 13249 12604 13255
refl 13243
law 13257
subst 13246 13242 13092 13256 13258
spec 12973 13237 12974
subst 13241 13243 13093 13259 13260
* 4047 12663
+ 12978 13262
* 5 13017
* 13087 13017
+ 13264 13265
= 13266 1
+ 12968 13262
+ 12970 13265
= 13269 12971
= 13265 1
* 4047 5
* 4047 3941
+ 13272 13273
* 13087 17
* 13087 4257
+ 13275 13276
= 13277 1
+ 12600 13273
+ 12623 13276
= 13280 12646
= 13276 1
* 112 3941
* 1 13283
* 127 4257
* 5 13285
= 13286 59
= 13285 1
* 430 112
* 6868 127
= 13290 12468
refl 13289
law 13292
subst 13291 430 3941 12989 13293
= 1 13290
* 6868 1
* 127 335
= 13296 13297
all 12487
spec 86 112 2532
spec 13299 17 13300
spec 13298 112 13301
subst 13295 13289 13283 13302 13293
subst 13288 13289 12844 13294 13303
subst 13288 12844 12603 12852 13304
refl 13284
law 13306
subst 13287 13283 12603 13305 13307
* 13087 1
* 5 4328
= 13309 13310
spec 85 112 12473
spec 13311 3941 13312
subst 13282 13284 12604 13308 13313
refl 13279
law 13315
subst 13281 13273 12604 13314 13316
+ 1 13276
= 13277 13318
= 13275 1
* 1 148
* 5 146
= 13322 59
spec 12987 5 12988
refl 13321
law 13325
subst 13323 148 12599 13324 13326
spec 13311 5 13312
subst 13320 13321 12600 13327 13328
refl 13274
law 13330
subst 13319 13272 12600 13329 13331
subst 13278 13279 13237 13317 13332
* 13087 25
+ 13275 13309
= 13334 13335
* 3927 8
* 3927 5
* 3927 1
+ 13338 13339
= 13337 13340
all 13341
spec 74 4047 2532
spec 13342 5 13343
spec 13336 3941 13344
subst 13271 13274 13237 13333 13345
refl 13268
law 13347
subst 13270 13262 13237 13346 13348
+ 1 13265
= 13266 13350
refl 13263
law 13352
subst 13351 12978 12968 12983 13353
subst 13267 13268 13238 13349 13354
* 13088 1
+ 59 13309
= 13356 13357
spec 79 4047 12073
spec 13358 12663 13359
subst 13236 13263 13238 13355 13360
subst 13236 13238 13093 13261 13361
refl 13233
law 13363
subst 13235 13227 13093 13362 13364
+ 1 13230
= 13231 13366
= 13229 1
* 51 3941
+ 244 13369
* 51 4257
+ 4341 13371
= 13372 1
+ 5 13369
+ 17 13371
= 13375 25
spec 56 3941 2532
refl 13374
law 13378
subst 13376 13369 3941 13377 13379
+ 1 13371
= 13372 13381
spec 56 5 2532
refl 13370
law 13384
subst 13382 244 5 13383 13385
subst 13373 13374 12663 13380 13386
* 51 25
+ 4341 55
= 13388 13389
* 51 8
+ 244 55
= 13391 13392
all 13393
spec 74 51 2532
spec 13394 5 13395
spec 13390 3941 13396
subst 13368 13370 12663 13387 13397
refl 13228
law 13399
subst 13367 13226 12663 13398 13400
subst 13232 13233 13094 13365 13401
* 13089 1
+ 55 13356
= 13403 13404
spec 2646 13084 2647
spec 13405 12663 13406
subst 13091 13228 13094 13402 13407
subst 13091 13094 13015 13225 13408
* 13085 523
* 13089 12595
= 13411 13403
refl 13410
law 13413
subst 13412 523 12663 12993 13414
* 1 12595
= 12596 13416
= 741 1
+ 13084 51
+ 13088 51
= 13420 1
+ 51 4047
+ 1 13422
+ 5 313
= 13424 5414
spec 34 1 2532
spec 33 51 13426
spec 13425 4047 13427
+ 4047 51
+ 1 13429
+ 13087 51
+ 5 13431
= 13432 8
+ 13087 1
+ 1 13087
= 13434 13435
spec 15 4047 2532
spec 13436 51 13437
refl 13430
law 13439
subst 13433 13429 13422 13438 13440
+ 13088 1
+ 5 13434
= 13442 13443
spec 22 4047 11943
spec 13444 51 13445
subst 13421 13430 13423 13441 13446
subst 13421 13423 13085 13428 13447
s 13084
= 1 13420
+ 13084 0
s 13451
+ 13088 0
s 13453
= 13454 193
add0 13084
law 13456
refl 13452
law 13458
subst 13455 13451 13084 13457 13459
addS 13084 0
law 13461
subst 13421 13452 13449 13460 13462
refl 13419
law 13464
subst 13450 13419 13449 13463 13465
= 741 193
= 643 1
* 1859 1
* 2033 5
= 13470 1
+ 55 335
+ 244 3974
= 13473 1
+ 1 335
+ 5 3974
= 13476 8
spec 12987 1 12988
refl 13475
law 13479
subst 13477 335 4047 13478 13480
+ 1 3974
= 13473 13482
refl 13472
law 13484
subst 13483 55 1 12530 13485
subst 13474 13475 13084 13481 13486
* 2033 1
+ 55 4328
= 13488 13489
spec 2646 112 2647
spec 13490 1 13491
subst 13471 13472 13084 13487 13492
= 643 64
refl 385
law 13495
subst 13494 380 1859 2830 13496
subst 13468 13469 13084 13493 13497
refl 522
law 13499
subst 13467 385 13084 13498 13500
subst 13418 13449 13419 13466 13501
subst 13418 13419 13085 13448 13502
refl 524
law 13504
subst 13417 522 13085 13503 13505
subst 13083 13410 13086 13415 13506
subst 13083 13086 13015 13409 13507
refl 525
law 13509
subst 13082 524 13015 13508 13510
subst 12598 13016 12610 13081 13511
subst 12598 12610 529 13011 13512
gen 13513
gen 13514
gen 13515
gen 13516
mp 534 12594 13517
intro 13518
imp 501 11370
all 13520
imp 13521 89
all 13522
imp 13523 89
imp 204 13524
all 13525
spec 13525 1 2532
spec 92 1 2532
mp 92 13527 13528
intro 13529
imp 384 11370
all 13531
imp 13532 89
all 13533
imp 13534 89
imp 234 13535
imp 13525 13536
all 13537
= 7 0
imp 13539 89
all 13540
imp 13541 89
imp 13542 512
all 13543
imp 13544 89
all 13545
imp 13546 89
imp 97 13547
ind 13525
* 6 112
s 13550
* 13551 1
* 264 0
s 13553
= 13552 13554
imp 13555 89
all 13556
imp 13557 89
imp 13542 13558
all 13559
spec 13545 0 2532
spec 181 1 2532
imp 97 186
imp 262 13563
imp 108 7879
imp 1267 13565
all 13566
spec 125 193 2532
spec 13567 0 13568
spec 13564 1 13569
mp 13542 13570 2532
spec 97 1 2532
mp 97 13571 13572
mp 180 13562 13573
intro 13574
dne 13575
intro 13576
gen 13577
mp 13560 13561 13578
intro 13579
intro 13580
mp 13548 13549 13581
spec 10601 5 10602
mp 102 13583 10604
mp 234 13584 2532
mp 204 2532 13585
= 7 636
imp 13587 89
all 13588
imp 13589 89
* 10093 17
s 13591
= 11380 13592
imp 13593 89
all 13594
imp 13595 89
imp 13590 13596
all 13597
imp 13598 89
all 13599
imp 13600 89
* 462 5
= 13602 11582
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
all 13607
= 113 112
imp 13609 89
all 13610
imp 13611 89
* 592 5
= 13613 11593
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
all 13618
imp 13619 89
imp 11361 13620
imp 11530 13621
imp 10091 13622
imp 1659 13623
imp 9644 10137
imp 326 13625
all 13626
* 760 5
s 11618
= 13628 13629
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
all 13634
imp 13635 89
imp 234 13636
imp 2067 13637
imp 13627 13638
imp 1874 13639
all 13640
= 59 765
imp 13642 89
all 13643
imp 13644 89
imp 445 13645
imp 326 13646
all 13647
* 793 5
* 9352 1
s 13650
= 13649 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
all 13656
imp 13657 89
imp 234 13658
imp 457 13659
imp 13648 13660
imp 2048 13661
all 13662
all 13663
spec 478 112 2532
spec 13664 17 13665
spec 13641 17 13666
spec 13624 5 13667
mp 441 13668 2532
mp 453 13669 2532
spec 92 17 2532
mp 13612 13670 13671
mp 815 13672 2532
= 7 638
imp 13674 89
all 13675
imp 13676 89
* 11722 17
s 13678
= 11750 13679
imp 13680 89
all 13681
imp 13682 89
imp 13677 13683
all 13684
imp 13685 89
all 13686
imp 13687 89
= 7 848
imp 13689 89
all 13690
imp 13691 89
* 10354 1
* 10385 17
s 13694
= 13693 13695
imp 13696 89
all 13697
imp 13698 89
imp 13692 13699
all 13700
imp 13701 89
all 13702
imp 13703 89
* 127 13679
+ 13705 17
* 11722 13706
s 13707
= 11750 13708
imp 13709 89
all 13710
imp 13711 89
imp 13677 13712
all 13713
* 17 11582
+ 13715 1
spec 13702 13716 2532
* 793 1
= 13718 5
imp 13719 89
all 13720
imp 13721 89
s 11823
* 11429 13723
* 112 13723
+ 13725 5
* 10093 13726
s 13727
= 1 13708
* 11722 1
s 13730
* 127 13731
+ 13732 1
* 11722 13733
s 13734
* 11724 13731
= 13735 13736
* 10385 1
s 13738
* 5 13739
+ 13740 1
* 10385 13741
s 13742
* 10385 5
s 13744
* 13745 13739
= 13743 13746
all 13747
spec 489 10093 2532
spec 13748 112 13749
spec 13737 5 13750
refl 13728
law 13752
subst 13729 13728 13724 13751 13753
= 1 127
imp 13755 89
* 11724 13679
= 11750 13757
imp 13758 89
all 13759
imp 13760 89
* 10385 446
s 13762
= 13718 13763
imp 13764 89
all 13765
imp 13766 89
* 13763 5
= 13718 13768
imp 13769 89
all 13770
imp 13771 89
imp 13767 13772
= 11674 17
imp 13774 89
all 13775
imp 13776 89
= 11674 69
imp 13778 89
all 13779
imp 13780 89
imp 13777 13781
all 13782
* 193 590
s 13784
spec 346 13785 2532
spec 13783 11429 13786
spec 13773 13723 13787
= 7 446
imp 13789 89
all 13790
imp 13791 89
= 13693 13763
imp 13793 89
all 13794
imp 13795 89
imp 2543 13796
spec 13797 1 2532
spec 210 1 2532
spec 209 127 13799
spec 349 1 2532
spec 348 127 13801
mp 13677 13802 2532
mp 3755 13800 13803
mp 13756 13804 2532
mp 13792 13798 13805
mp 11754 13788 13806
mp 13761 2532 13807
intro 13808
* 10385 112
s 13810
* 13763 13811
= 13693 13812
imp 13813 89
all 13814
imp 13815 89
subst 6748 1 127 2532 6799
* 848 765
s 13818
* 13819 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
* 13723 11429
= 1 13757
* 11724 1
* 1 11724
= 13827 13828
spec 66 11429 2532
spec 13829 13723 13830
refl 13724
law 13832
subst 13826 13724 13825 13831 13833
* 9322 1
= 13835 13679
imp 13836 89
all 13837
imp 13838 89
= 13820 13811
imp 13840 89
all 13841
imp 13842 89
* 13811 5
= 13820 13844
imp 13845 89
all 13846
imp 13847 89
imp 13843 13848
* 1022 798
s 13850
* 13851 1
= 13852 17
imp 13853 89
all 13854
imp 13855 89
= 13852 69
imp 13857 89
all 13858
imp 13859 89
imp 13856 13860
all 13861
spec 346 9293 2532
spec 13862 13723 13863
spec 13849 11429 13864
* 9293 17
= 13866 13723
spec 13837 17 2532
mp 13867 13868 2532
intro 13869
mp 13839 13865 13870
subst 13824 13825 13724 13834 13871
subst 13816 127 1 13817 13872
mp 13761 2532 13873
intro 13874
mp 13756 13809 13875
intro 13876
dne 13877
subst 13722 13724 13728 13754 13878
intro 13879
gen 13880
mp 13714 13717 13881
intro 13882
mp 13704 2532 13883
intro 13884
gen 13885
mp 13605 2532 13886
intro 13887
dne 13888
mp 13688 2532 13889
intro 13890
gen 13891
mp 13608 13673 13892
intro 13893
dne 13894
mp 13601 2532 13895
intro 13896
gen 13897
mp 13523 13586 13898
intro 13899
dne 13900
intro 13901
intro 13902
gen 13903
mp 13538 13582 13904
mp 13526 13530 13905
intro 13906
intro 13907
gen 13908
gen 13909
mp 521 13519 13910
intro 13911
s 148
* 17 13913
+ 13914 5
* 112 13915
s 13916
= 13917 1
* 17 17
* 5 13919
* 1 13920
+ 2735 3937
+ 13921 13922
+ 51 13923
s 430
* 13925 13913
= 1 13926
= 13926 1
+ 51 3937
+ 51 2735
* 13929 13930
+ 51 3941
+ 51 12599
* 13932 13933
= 13934 1
+ 13921 3937
+ 13930 13936
* 5 12603
+ 13938 3941
+ 13933 13939
= 13940 1
+ 2735 13936
+ 51 13942
+ 12599 13939
+ 51 13944
= 13945 313
+ 13938 1
+ 12599 13947
+ 12599 1
+ 13938 13949
= 13948 13950
+ 12622 8
+ 12622 1
+ 5 13953
= 13952 13954
all 13955
spec 34 2735 2532
spec 13956 13921 13957
spec 13951 3937 13958
refl 13943
law 13960
subst 13946 13942 13923 13959 13961
+ 13933 1
+ 51 13949
= 13963 13964
spec 5416 2735 5417
spec 13965 13936 13966
subst 13941 13943 13924 13962 13967
* 51 13930
* 3937 13930
+ 13969 13970
* 51 13933
* 3941 13933
+ 13972 13973
= 13974 1
+ 13930 13970
+ 13933 13973
= 13977 13963
= 13973 1
+ 3937 13921
+ 1 3941
= 4282 13981
spec 15 3937 2532
spec 13982 13921 13983
* 3937 2735
+ 12910 13985
* 3941 51
* 3941 12599
+ 13987 13988
= 13989 1
+ 3937 13985
+ 3941 13988
= 13992 4282
= 13988 1
* 1 13919
* 5 13995
* 5 12602
* 17 13997
= 13998 1
* 64 13919
spec 12919 13919 12920
* 59 13919
* 69 12602
* 1 12602
= 14003 14004
= 70 2735
spec 66 5 2532
spec 14006 1 14007
refl 14002
law 14009
subst 14005 59 64 14008 14010
= 1 14003
spec 2862 1 2863
spec 84 13919 14013
subst 14012 14002 13996 14014 14010
subst 13999 14002 14000 14011 14015
subst 13999 14000 13921 14001 14016
* 17 2735
* 5 14018
* 112 12599
* 17 14020
= 14021 70
= 14020 1
* 2735 17
* 12599 1
* 5 335
= 14025 14026
spec 85 17 12473
spec 14027 17 14028
* 70 17
* 148 112
= 14031 4047
spec 4124 1 4125
refl 14030
law 14034
subst 14032 70 2735 14033 14035
= 1 14031
spec 3978 1 3979
spec 2861 17 14038
subst 14037 14030 14018 14039 14035
subst 14023 14030 14024 14036 14040
subst 14023 14024 13995 14029 14041
refl 14019
law 14043
subst 14022 14018 13995 14042 14044
spec 4247 2735 4248
subst 13994 14019 13996 14045 14046
subst 13994 13996 13921 14017 14047
refl 13991
law 14049
subst 13993 13985 13921 14048 14050
+ 1 13988
= 13989 14052
spec 53 3937 2532
refl 13986
law 14055
subst 14053 12910 3937 14054 14056
subst 13990 13991 13980 14051 14057
* 3941 313
+ 13987 4245
= 14059 14060
* 4257 8
* 4257 5
+ 14063 4260
= 14062 14064
all 14065
spec 74 3937 2532
spec 14066 51 14067
spec 14061 2735 14068
subst 13979 13986 13980 14058 14069
subst 13979 13980 13936 13984 14070
refl 13976
law 14072
subst 13978 13970 13936 14071 14073
+ 1 13973
= 13974 14075
= 13972 1
* 51 51
* 51 2735
+ 14078 14079
* 51 12599
+ 14078 14081
= 14082 1
+ 51 14079
+ 51 14081
= 14085 313
spec 56 2735 2532
refl 14084
law 14088
subst 14086 14079 2735 14087 14089
+ 1 14081
= 14082 14091
spec 56 51 2532
refl 14080
law 14094
subst 14092 14078 51 14093 14095
subst 14083 14084 13930 14090 14096
* 51 313
+ 14078 55
= 14098 14099
spec 13394 51 13395
spec 14100 2735 14101
subst 14077 14080 13930 14097 14102
refl 13971
law 14104
subst 14076 13969 13930 14103 14105
subst 13975 13976 13937 14074 14106
* 13932 1
+ 55 4245
= 14108 14109
spec 2646 3937 2647
spec 14110 13930 14111
subst 13935 13971 13937 14107 14112
subst 13935 13937 13924 13968 14113
* 13929 480
* 13932 13913
= 14116 14108
= 13913 1
+ 2735 51
+ 1 12599
= 13949 14120
spec 15 2735 2532
spec 14121 51 14122
s 2735
+ 12599 51
= 1 14125
= 14125 1
+ 2735 0
s 14128
+ 12599 0
s 14130
= 14131 193
add0 2735
law 14133
refl 14129
law 14135
subst 14132 14128 2735 14134 14136
addS 2735 0
law 14138
subst 14127 14129 14124 14137 14139
refl 14119
law 14141
subst 14126 14119 14124 14140 14142
= 13913 193
refl 480
law 14145
subst 14144 70 2735 14033 14146
subst 14118 14124 14119 14143 14147
subst 14118 14119 13930 14123 14148
refl 14115
law 14150
subst 14117 480 13930 14149 14151
* 1 13913
= 13926 14153
= 13925 1
+ 3937 51
spec 13982 51 13983
s 3937
+ 3941 51
= 1 14159
= 14159 1
+ 3937 0
s 14162
+ 3941 0
s 14164
= 14165 193
add0 3937
law 14167
refl 14163
law 14169
subst 14166 14162 3937 14168 14170
addS 3937 0
law 14172
subst 14161 14163 14158 14171 14173
refl 14156
law 14175
subst 14160 14156 14158 14174 14176
= 13925 193
refl 485
law 14179
subst 14178 69 3937 4126 14180
subst 14155 14158 14156 14177 14181
subst 14155 14156 13929 14157 14182
refl 486
law 14184
subst 14154 485 13929 14183 14185
subst 13928 14115 13931 14152 14186
subst 13928 13931 13924 14114 14187
subst 13927 486 13924 14188 14185
+ 13923 51
+ 12599 3941
+ 13938 14191
+ 14192 51
= 14193 1
+ 51 13922
+ 13921 14195
+ 13938 313
+ 51 13947
= 14197 14198
* 17 12626
+ 14200 8
+ 14200 1
+ 5 14202
= 14201 14203
all 14204
spec 34 13921 2532
spec 14205 51 14206
spec 14199 13922 14207
+ 13922 51
+ 13921 14209
+ 14191 51
+ 13938 14211
= 14212 13947
= 14211 1
+ 2735 13929
+ 12599 313
= 14216 13964
spec 13956 51 13957
spec 14217 3937 14218
+ 2735 14156
+ 12599 14159
= 14221 13949
refl 14220
law 14223
subst 14222 14156 13929 14157 14224
+ 14191 1
+ 12599 4282
= 14226 14227
+ 12622 5
+ 14229 1
= 14230 13952
all 14231
spec 23 2735 2532
spec 14232 3937 14233
spec 14228 51 14234
subst 14214 14220 14215 14225 14235
subst 14214 14215 14195 14219 14236
refl 14210
law 14238
subst 14213 14209 14195 14237 14239
+ 14192 1
+ 13938 14226
= 14241 14242
+ 14200 5
+ 14244 1
= 14245 14201
all 14246
spec 23 13921 2532
spec 14247 13922 14248
spec 14243 51 14249
subst 14194 14210 14196 14240 14250
subst 14194 14196 13924 14208 14251
s 13923
= 1 14193
+ 13923 0
s 14255
+ 14192 0
s 14257
= 14258 193
add0 13923
law 14260
refl 14256
law 14262
subst 14259 14255 13923 14261 14263
addS 13923 0
law 14265
subst 14194 14256 14253 14264 14266
refl 14190
law 14268
subst 14254 14190 14253 14267 14269
= 13917 193
= 13916 1
* 1 3937
+ 14273 5
+ 1 14274
* 17 14275
* 5 3941
+ 14277 17
+ 5 14278
* 112 14279
= 14280 1
* 17 14274
+ 70 14282
* 112 14278
+ 148 14284
= 14285 1
+ 2735 14282
+ 12599 14284
= 14288 13949
= 14284 1
* 17 14273
+ 14291 69
* 112 14277
+ 14293 430
= 14294 1
+ 13921 69
+ 13938 430
= 14297 13947
refl 14296
law 14299
subst 14298 69 3937 4126 14300
+ 1 430
= 14294 14302
= 14293 1
* 17 3937
* 1 14305
* 5 13283
= 14307 59
= 13283 1
* 3937 17
spec 4247 17 4248
* 69 17
= 13289 4047
refl 14312
law 14314
subst 14313 69 3937 4126 14315
= 1 13289
spec 4299 17 4300
subst 14317 14312 14305 14318 14315
subst 14309 14312 14310 14316 14319
subst 14309 14310 13920 14311 14320
refl 14306
law 14322
subst 14308 14305 13920 14321 14323
* 2735 3937
spec 14027 3937 14028
* 70 3937
* 148 3941
= 14328 12601
refl 14327
law 14330
subst 14329 70 2735 14033 14331
= 1 14328
spec 2861 3937 14038
subst 14333 14327 14291 14334 14331
subst 14304 14327 14325 14332 14335
subst 14304 14325 14306 14326 14336
subst 14304 14306 13921 14324 14337
refl 14292
law 14339
subst 14303 14291 13921 14338 14340
subst 14295 14296 13936 14301 14341
+ 14277 1
* 112 14343
+ 14293 335
= 14344 14345
spec 12822 14273 12823
spec 14346 5 14347
subst 14290 14292 13936 14342 14348
refl 14287
law 14350
subst 14289 14282 13936 14349 14351
+ 1 14284
= 14285 14353
refl 14283
law 14355
subst 14354 70 2735 14033 14356
subst 14286 14287 13942 14352 14357
spec 12822 1 12823
spec 12009 14274 14359
subst 14281 14283 13942 14358 14360
subst 14281 13942 13923 13959 14361
= 13916 335
= 13915 1
+ 14274 1
+ 14278 5
= 14366 1
+ 14273 13
+ 14277 8
+ 5 14343
= 14369 14370
* 17 4257
+ 14372 8
+ 14372 1
+ 5 14374
= 14373 14375
all 14376
spec 34 14273 2532
spec 14377 1 14378
spec 14371 5 14379
+ 14273 8
+ 14277 18
= 14382 14343
refl 14381
law 14384
subst 14383 8 13 12189 14385
+ 14278 1
+ 14277 25
= 14387 14388
+ 14372 5
+ 14390 1
= 14391 14373
all 14392
spec 23 14273 2532
spec 14393 5 14394
spec 14389 1 14395
subst 14367 14381 14368 14386 14396
subst 14367 14368 14275 14380 14397
= 13915 13
= 13914 1
* 5 13930
* 17 13933
= 14402 1
+ 5 14273
spec 11339 14273 11340
* 5 2735
+ 11994 14406
* 17 12599
+ 11997 14408
= 14409 1
+ 5 14406
+ 17 14408
= 14412 25
= 14408 1
* 64 17
spec 12919 17 12920
* 59 17
* 69 112
= 14418 4047
refl 14417
law 14420
subst 14419 59 64 14008 14421
= 1 14418
spec 84 17 14013
subst 14423 14417 14406 14424 14421
subst 14414 14417 14415 14422 14425
subst 14414 14415 14273 14416 14426
refl 14411
law 14428
subst 14413 14406 14273 14427 14429
+ 1 14408
= 14409 14431
refl 14407
law 14433
subst 14432 11994 5 12019 14434
subst 14410 14411 14404 14430 14435
spec 12026 2735 12027
subst 14403 14407 14404 14436 14437
subst 14403 14404 14274 14405 14438
= 13914 70
refl 481
law 14441
subst 14440 480 13930 14149 14442
subst 14400 14401 14274 14439 14443
refl 482
law 14445
subst 14399 481 14274 14444 14446
subst 14364 14365 14275 14398 14447
refl 483
law 14449
subst 14363 482 14275 14448 14450
subst 14272 14276 13923 14362 14451
refl 484
law 14453
subst 14271 483 13923 14452 14454
subst 13918 14253 14190 14270 14455
subst 13918 14190 13924 14252 14456
subst 13918 13924 486 14189 14457
gen 14458
gen 14459
gen 14460
mp 490 13912 14461
intro 14462
* 8681 5
* 9293 1
s 14465
= 14464 14466
imp 14467 89
all 14468
imp 14469 89
imp 14470 89
all 14471
imp 14472 89
= 58 446
imp 14474 89
all 14475
spec 10090 193 2532
spec 317 1 2532
mp 317 14477 14478
imp 710 186
imp 9941 14480
spec 13567 17 13568
spec 14481 112 14482
+ 193 5
= 14484 17
spec 499 5 2532
+ 6 17
= 14487 1
+ 51 13
+ 168 5
= 1 14490
= 14490 1
+ 1642 5
= 14493 1
+ 51 18
= 14495 313
refl 5414
law 14497
subst 14496 8 13 12189 14498
+ 1642 1
+ 51 25
= 14500 14501
spec 5416 5 5417
spec 14502 1 14503
subst 14494 5414 14489 14499 14504
= 14490 13
= 168 1
+ 5 51
spec 11339 51 11340
= 1 3459
= 3459 1
+ 5 0
s 14512
= 3467 193
add0 5
law 14515
refl 14513
law 14517
subst 14514 14512 5 14516 14518
addS 5 0
law 14520
subst 14511 14513 6 14519 14521
refl 14508
law 14523
subst 14510 14508 6 14522 14524
subst 14507 14508 1660 14509 14525
refl 7
law 14527
subst 14506 6 1660 14526 14528
subst 14492 5413 14489 14505 14529
subst 14491 7 14489 14530 14528
+ 313 5
spec 5416 1 5417
spec 5415 5 14533
= 14487 42
= 6 1
+ 1 51
spec 15 1 2532
spec 14 51 14538
= 1 14508
= 14508 1
+ 1 0
s 14542
= 14513 193
add0 1
law 14545
refl 14543
law 14547
subst 14544 14542 1 14546 14548
addS 1 0
law 14550
subst 14541 14543 193 14549 14551
refl 14537
law 14553
subst 14540 14537 193 14552 14554
subst 14536 14537 313 14539 14555
refl 14484
law 14557
subst 14535 193 313 14556 14558
subst 14488 14532 14489 14534 14559
subst 14488 14489 7 14531 14560
subst 14488 7 17 2532 14561
mp 14485 14486 14562
intro 14563
mp 501 14483 14564
mp 1311 14565 2532
mp 11361 14479 14566
* 10236 5
s 13835
= 14568 14569
imp 14570 89
all 14571
imp 14572 89
imp 14573 89
all 14574
imp 14575 89
* 8681 1
* 8680 8680
* 8680 14578
s 14579
= 14577 14580
imp 14581 89
all 14582
= 313 8680
imp 14584 89
all 14585
imp 14586 89
spec 428 458 2532
spec 7634 446 7635
mp 7624 14589 7637
mp 1874 14590 2532
mp 14587 14588 14591
* 638 765
s 14593
* 14594 5
s 13820
= 14595 14596
imp 14597 89
all 14598
imp 14599 89
imp 14600 89
all 14601
imp 14602 89
* 636 10235
* 2934 14604
+ 14605 5
* 10236 14606
= 14607 14569
imp 14608 89
all 14609
imp 14610 89
* 380 8680
* 1510 14612
+ 14613 1
spec 14601 14614 2532
* 8681 14614
* 9293 14613
s 14617
= 14616 14618
spec 14609 14613 2532
= 14607 1
* 8681 14613
+ 14622 14577
* 10236 14605
+ 14624 14568
= 14625 1
+ 14622 14580
* 10235 10235
* 10235 14628
s 14629
+ 14624 14630
= 14631 1
* 591 14613
s 14633
+ 14622 14634
* 9231 14605
s 14636
+ 14624 14637
= 14638 1
+ 8681 591
* 14640 14613
s 14641
+ 10236 9231
* 14643 14605
s 14644
* 1 14605
s 14646
= 14645 14647
= 1 9322
= 9322 1
+ 380 168
* 14651 590
s 14652
+ 636 380
* 14654 597
s 14655
= 14656 1
+ 8680 591
s 14658
= 1 14643
+ 10236 1
+ 10235 1
s 14662
= 14661 14663
spec 11 8680 2532
spec 14664 591 14665
refl 14640
law 14667
subst 14660 14640 14659 14666 14668
= 14656 193
* 14654 1
+ 646 385
= 14671 14672
+ 638 5
* 14674 1
+ 7491 59
= 14675 14676
all 14677
spec 80 380 2532
spec 14678 168 14679
spec 14673 590 14680
refl 14653
law 14682
subst 14670 14652 14658 14681 14683
subst 14657 14659 14640 14669 14684
s 2849
= 9322 14686
+ 380 17
s 14688
= 1 14654
addS 380 17
law 14691
refl 14651
law 14693
subst 14690 14651 14689 14692 14694
= 638 193
+ 636 112
= 1 14697
refl 14688
law 14699
subst 14698 14688 127 2532 14700
refl 636
law 14702
subst 14696 127 14688 14701 14703
subst 12155 14689 14651 14695 14704
refl 9293
law 14706
subst 14687 636 14651 14705 14707
subst 14650 14653 14640 14685 14708
subst 14649 9293 14640 14709 14707
refl 14642
law 14711
subst 14648 14640 9293 14710 14712
+ 14622 14633
s 14714
+ 14624 14636
s 14716
= 14717 193
= 1 14644
* 14643 1
* 10236 1
* 9231 1
+ 14721 14722
= 14720 14723
+ 14594 5
* 14725 1
* 14594 1
+ 14727 59
= 14726 14728
all 14729
spec 80 8681 2532
spec 14730 591 14731
spec 14724 14613 14732
refl 14641
law 14734
subst 14719 14641 14714 14733 14735
refl 14715
law 14737
subst 14718 14714 14641 14736 14738
addS 14622 14633
law 14740
subst 14639 14715 14642 14739 14741
subst 14639 14642 14618 14713 14742
+ 14624 193
= 14631 14744
= 1 14636
= 14636 1
* 168 1510
* 590 14612
* 14748 14749
* 597 14604
* 1 14751
= 14752 14629
* 380 2934
= 1 14754
= 14754 1
* 380 278
* 636 8433
= 14758 646
refl 14757
law 14760
subst 14759 278 590 2532 14761
+ 14277 12599
+ 3937 14763
+ 5 14764
= 1 14758
= 14758 1
+ 5 3937
* 1859 14768
* 2033 12605
= 14770 1
+ 14768 14763
+ 12605 1
+ 17 4282
= 14773 14774
spec 11901 3937 11902
spec 14775 14763 14776
* 51 14768
* 112 14768
+ 14778 14779
* 51 12605
* 127 12605
+ 14781 14782
= 14783 1
+ 14768 14779
+ 12605 14782
= 14786 14773
= 14782 1
+ 12599 14277
+ 1 12622
= 13953 14790
spec 15 12599 2532
spec 14791 14277 14792
* 112 3937
+ 148 14794
* 127 3941
+ 146 14796
= 14797 1
+ 12599 14794
+ 12622 14796
= 14800 13953
= 14796 1
* 5 430
* 17 6868
= 14804 70
refl 14803
law 14806
subst 14805 430 3941 12989 14807
* 12599 17
* 12622 1
* 17 4328
= 14810 14811
spec 2862 112 2863
spec 14812 17 14813
* 148 17
* 146 112
= 14816 4047
refl 14815
law 14818
subst 14817 148 12599 13324 14819
= 1 14816
* 146 1
* 127 70
= 14822 14823
spec 13299 5 13300
spec 14824 17 14825
subst 14821 14815 14794 14826 14819
subst 14802 14815 14809 14820 14827
subst 14802 14809 14803 14814 14828
subst 14802 14803 14277 14808 14829
refl 14799
law 14831
subst 14801 14794 14277 14830 14832
+ 1 14796
= 14797 14834
refl 14795
law 14836
subst 14835 148 12599 13324 14837
subst 14798 14799 14789 14833 14838
* 127 25
+ 146 4328
= 14840 14841
* 446 8
+ 2889 1671
= 14843 14844
all 14845
spec 74 112 2532
spec 14846 5 14847
spec 14842 3937 14848
subst 14788 14795 14789 14839 14849
subst 14788 14789 14763 14793 14850
refl 14785
law 14852
subst 14787 14779 14763 14851 14853
+ 1 14782
= 14783 14855
= 14781 1
* 51 3937
+ 244 14858
+ 4341 13369
= 14860 1
+ 5 14858
+ 17 13369
= 14863 25
spec 56 3937 2532
refl 14862
law 14866
subst 14864 14858 3937 14865 14867
+ 1 13369
= 14860 14869
refl 14859
law 14871
subst 14870 244 5 13383 14872
subst 14861 14862 14768 14868 14873
spec 13390 3937 13396
subst 14857 14859 14768 14874 14875
refl 14780
law 14877
subst 14856 14778 14768 14876 14878
subst 14784 14785 14772 14854 14879
spec 13490 14768 13491
subst 14771 14780 14772 14880 14881
subst 14771 14772 14765 14777 14882
* 1859 278
* 2033 8433
= 14885 13488
= 8433 1
* 1642 5
* 1859 17
= 14889 1
+ 244 69
+ 4341 430
= 14892 1
+ 5 69
+ 17 430
= 14895 25
refl 14894
law 14897
subst 14896 69 3937 4126 14898
= 14892 14302
refl 14891
law 14901
subst 14900 244 5 13383 14902
subst 14893 14894 14768 14899 14903
= 13469 13472
spec 2646 17 2647
spec 14905 5 14906
subst 14890 14891 14768 14904 14907
= 8433 2735
refl 278
law 14910
subst 14909 168 1642 3480 14911
subst 14887 14888 14768 14908 14912
refl 14884
law 14914
subst 14886 278 14768 14913 14915
* 1 8433
= 14758 14917
subst 14918 380 1859 2830 14761
subst 14767 14884 14769 14916 14919
subst 14767 14769 14765 14883 14920
subst 14766 14757 14765 14921 14761
+ 5 12599
* 1642 14923
+ 17 12622
* 1859 14925
= 14926 1
+ 3937 14277
+ 14923 14928
+ 3941 14372
+ 14925 14930
= 14931 1
+ 12599 14928
+ 5 14933
+ 12622 14930
+ 17 14935
= 14936 25
= 14935 1
+ 3937 14789
+ 12622 14372
+ 3941 14940
= 14941 4282
refl 14939
law 14943
subst 14942 14789 14763 14793 14944
+ 12622 4282
+ 3941 13953
= 14946 14947
+ 12736 8
+ 12736 1
+ 5 14950
= 14949 14951
all 14952
spec 34 12599 2532
spec 14953 3937 14954
spec 14948 14277 14955
subst 14938 14939 14764 14945 14956
refl 14934
law 14958
subst 14937 14933 14764 14957 14959
+ 14925 1
+ 17 13953
= 14961 14962
spec 11901 12599 11902
spec 14963 14928 14964
subst 14932 14934 14765 14960 14965
* 51 14923
* 17 14923
+ 14967 14968
* 51 14925
* 112 14925
+ 14970 14971
= 14972 1
+ 14923 14968
+ 14925 14971
= 14975 14961
= 14971 1
+ 69 14408
* 112 12622
+ 430 14979
= 14980 1
+ 3937 14408
+ 3941 14979
= 14983 4282
= 14979 1
* 3937 112
spec 4247 112 4248
* 430 127
= 14988 12468
refl 14418
law 14990
subst 14989 69 3937 4126 14991
= 1 14988
spec 4299 112 4300
subst 14993 14418 14408 14994 14991
subst 14985 14418 14986 14992 14995
subst 14985 14986 14277 14987 14996
refl 14982
law 14998
subst 14984 14408 14277 14997 14999
+ 1 14979
= 14980 15001
refl 14978
law 15003
subst 15002 69 3937 4126 15004
subst 14981 14982 14928 15000 15005
* 112 25
+ 430 335
= 15007 15008
spec 12822 5 12823
spec 15009 12599 15010
subst 14977 14978 14928 15006 15011
refl 14974
law 15013
subst 14976 14968 14928 15012 15014
+ 1 14971
= 14972 15016
= 14970 1
+ 244 14081
* 51 12622
+ 4341 15020
= 15021 1
+ 5 14081
+ 17 15020
= 15024 25
spec 56 12599 2532
refl 15023
law 15027
subst 15025 14081 12599 15026 15028
+ 1 15020
= 15021 15030
refl 15019
law 15032
subst 15031 244 5 13383 15033
subst 15022 15023 14923 15029 15034
spec 13390 12599 13396
subst 15018 15019 14923 15035 15036
refl 14969
law 15038
subst 15017 14967 14923 15037 15039
subst 14973 14974 14929 15015 15040
spec 14905 14923 14906
subst 14927 14969 14929 15041 15042
subst 14927 14929 14765 14966 15043
* 1642 1510
* 1859 2934
= 15046 13469
= 2934 1
* 1859 5
* 2033 17
= 15050 1
+ 244 148
+ 4341 146
= 15053 1
+ 5 148
+ 17 146
= 15056 25
refl 15055
law 15058
subst 15057 148 12599 13324 15059
+ 1 146
= 15053 15061
refl 15052
law 15063
subst 15062 244 5 13383 15064
subst 15054 15055 14923 15060 15065
spec 13490 5 13491
subst 15051 15052 14923 15066 15067
= 2934 2735
subst 15069 380 1859 2830 3520
subst 15048 15049 14923 15068 15070
refl 15045
law 15072
subst 15047 1510 14923 15071 15073
* 1 2934
= 14754 15075
refl 14748
law 15077
subst 15076 168 1642 3480 15078
subst 14756 15045 14924 15074 15079
subst 14756 14924 14765 15044 15080
subst 14756 14765 14757 14922 15081
subst 14756 14757 8680 14762 15082
subst 14755 14748 8680 15083 15078
* 10235 1
= 15085 14629
= 1 14751
= 14751 1
* 590 380
* 15089 8680
* 597 636
* 15091 10235
* 1 10235
= 15092 15093
spec 2850 380 2851
refl 15090
law 15096
subst 15094 15089 8680 15095 15097
= 1 15092
* 15091 1
* 597 646
= 15100 15101
spec 6491 380 6492
spec 15102 8680 15103
subst 15099 15090 14749 15104 15097
subst 15088 15090 14578 15098 15105
refl 14749
law 15107
subst 15087 14749 14578 15106 15108
refl 14579
law 15110
subst 15086 14578 14749 15109 15111
subst 14753 8680 14748 15084 15112
* 2934 1
* 9231 15114
* 14754 2848
= 15115 15116
* 9277 59
* 643 4029
= 15118 15119
all 15120
* 7504 59
* 952 70
= 15122 15123
all 15124
all 15125
spec 436 168 2532
spec 15126 590 15127
spec 15121 1510 15128
spec 15117 14612 15129
subst 14747 14750 14579 15113 15130
refl 14633
law 15132
subst 14746 14633 14579 15131 15133
refl 14627
law 15135
subst 14745 14579 14633 15134 15136
subst 14632 14635 14618 14743 15137
+ 14624 1
= 14625 15139
refl 14623
law 15141
subst 15140 14577 14580 2532 15142
subst 14626 14627 14618 15138 15143
+ 14605 1
* 10236 15145
+ 14624 14721
= 15146 15147
* 14594 8
+ 14595 14727
= 15149 15150
all 15151
spec 74 8681 2532
spec 15152 14613 15153
spec 15148 1 15154
subst 14621 14623 14618 15144 15155
mp 14619 14620 15156
intro 15157
mp 14611 14615 15158
intro 15159
mp 14603 2532 15160
intro 15161
gen 15162
mp 14583 14592 15163
intro 15164
dne 15165
mp 14576 2532 15166
intro 15167
gen 15168
mp 14476 14567 15169
intro 15170
dne 15171
mp 14473 2532 15172
intro 15173
gen 15174
mp 233 2532 15175
intro 15176
dne 15177
intro 15178
intro 15179
intro 15180
intro 15181
gen 15182
gen 15183
gen 15184
gen 15185
mp 479 14463 15186
intro 15187
* 6868 69
= 15189 1
* 112 83
* 112 69
* 127 15192
= 15193 1
* 112 12918
* 146 148
= 1 15196
spec 14824 70 14825
refl 432
law 15199
subst 15197 432 15195 15198 15200
= 15193 4328
= 15192 1
* 17 148
= 1 15204
= 15204 1
= 15204 70
refl 12918
law 15208
subst 15207 70 2735 14033 15209
subst 15206 14406 14273 14427 15210
subst 15205 12918 14273 15211 15209
* 17 64
= 14794 1
* 1 69
= 14803 59
refl 15215
law 15217
subst 15216 69 3937 4126 15218
* 2735 5
spec 14027 5 14028
* 70 5
= 14815 2735
refl 15222
law 15224
subst 15223 70 2735 14033 15225
= 1 14815
spec 2861 5 14038
subst 15227 15222 15213 15228 15225
subst 15214 15222 15220 15226 15229
subst 15214 15220 15215 15221 15230
subst 15214 15215 14273 15219 15231
= 15192 335
refl 83
law 15234
subst 15233 59 64 14008 15235
subst 15203 15213 14273 15232 15236
subst 15203 14273 12918 15212 15237
refl 15191
law 15239
subst 15202 83 12918 15238 15240
subst 15194 15195 432 15201 15241
spec 13298 59 13301
subst 15190 15191 432 15242 15243
gen 15244
gen 15245
gen 15246
gen 15247
mp 437 15188 15248
intro 15249
spec 419 1 2532
mp 326 15251 2532
* 17 13919
s 15253
= 979 15254
imp 15255 89
all 15256
imp 15257 89
s 59
* 6 15259
= 15260 423
spec 15256 15259 2532
s 64
* 193 15263
* 1 1
* 1 15265
s 15266
= 15264 15267
subst 6676 5 193 2532 6744
* 6 5
s 15270
* 8917 15271
= 15272 1
+ 15265 15266
+ 15265 15274
+ 15265 15275
+ 1 15276
+ 1 15277
+ 1 15278
+ 51 15279
+ 51 15280
* 193 193
* 193 15282
s 15283
* 6 6
* 6 15285
s 15286
= 1 15287
= 15287 1
+ 15280 51
+ 421 422
+ 421 15291
+ 421 15292
+ 5 15293
+ 5 15294
+ 5 15295
+ 51 15296
+ 15297 51
= 15298 1
+ 15279 51
+ 51 15300
+ 15296 51
+ 51 15302
= 15303 313
= 15302 1
+ 51 15278
+ 1 15306
spec 13425 15278 13427
+ 15278 51
+ 1 15309
+ 15295 51
+ 5 15311
= 15312 8
= 15311 1
+ 51 15277
+ 1 15315
spec 13425 15277 13427
+ 15277 51
+ 1 15318
+ 15294 51
+ 5 15320
= 15321 8
= 15320 1
+ 51 15276
+ 1 15324
spec 13425 15276 13427
+ 15276 51
+ 1 15327
+ 15293 51
+ 5 15329
= 15330 8
= 15329 1
+ 51 15275
+ 15265 15333
+ 421 313
+ 421 1
+ 51 15336
= 15335 15337
+ 13919 8
+ 13919 1
+ 5 15340
= 15339 15341
all 15342
spec 34 15265 2532
spec 15343 51 15344
spec 15338 15275 15345
+ 15275 51
+ 15265 15347
+ 15292 51
+ 421 15349
= 15350 15336
= 15349 1
+ 51 15274
+ 15265 15353
spec 15338 15274 15345
+ 15274 51
+ 15265 15356
+ 15291 51
+ 421 15358
= 15359 15336
= 15358 1
+ 51 15266
+ 15265 15362
spec 15338 15266 15345
+ 15266 51
+ 15265 15365
+ 422 51
+ 421 15367
= 15368 15336
+ 422 1
+ 1 422
= 15370 15371
spec 15 15266 2532
spec 15372 51 15373
refl 15366
law 15375
subst 15369 15365 15362 15374 15376
+ 15291 1
+ 421 15370
= 15378 15379
+ 13919 5
+ 15381 1
= 15382 15339
all 15383
spec 23 15265 2532
spec 15384 15266 15385
spec 15380 51 15386
subst 15361 15366 15363 15377 15387
subst 15361 15363 15353 15364 15388
refl 15357
law 15390
subst 15360 15356 15353 15389 15391
+ 15292 1
+ 421 15378
= 15393 15394
spec 15384 15274 15385
spec 15395 51 15396
subst 15352 15357 15354 15392 15397
subst 15352 15354 15333 15355 15398
refl 15348
law 15400
subst 15351 15347 15333 15399 15401
+ 15293 1
+ 421 15393
= 15403 15404
spec 15384 15275 15385
spec 15405 51 15406
subst 15332 15348 15334 15402 15407
subst 15332 15334 15324 15346 15408
refl 15328
law 15410
subst 15331 15327 15324 15409 15411
+ 15294 1
+ 5 15403
= 15413 15414
spec 22 15276 11943
spec 15415 51 15416
subst 15323 15328 15325 15412 15417
subst 15323 15325 15315 15326 15418
refl 15319
law 15420
subst 15322 15318 15315 15419 15421
+ 15295 1
+ 5 15413
= 15423 15424
spec 22 15277 11943
spec 15425 51 15426
subst 15314 15319 15316 15422 15427
subst 15314 15316 15306 15317 15428
refl 15310
law 15430
subst 15313 15309 15306 15429 15431
+ 15296 1
+ 5 15423
= 15433 15434
spec 22 15278 11943
spec 15435 51 15436
subst 15305 15310 15307 15432 15437
subst 15305 15307 15280 15308 15438
refl 15301
law 15440
subst 15304 15300 15280 15439 15441
+ 15297 1
+ 51 15433
= 15443 15444
spec 5416 15279 5417
spec 15445 51 15446
subst 15299 15301 15281 15442 15447
s 15280
= 1 15298
+ 15280 0
s 15451
+ 15297 0
s 15453
= 15454 193
add0 15280
law 15456
refl 15452
law 15458
subst 15455 15451 15280 15457 15459
addS 15280 0
law 15461
subst 15299 15452 15449 15460 15462
refl 15290
law 15464
subst 15450 15290 15449 15463 15465
= 15287 193
= 15286 1
+ 1 15265
+ 1 15469
+ 51 15470
* 313 15471
+ 5 421
+ 5 15473
+ 51 15474
* 1660 15475
= 15476 1
+ 1 15275
+ 15471 15478
+ 5 15292
+ 15475 15480
= 15481 1
+ 15470 15478
+ 51 15483
+ 15474 15480
+ 51 15485
= 15486 313
= 15485 1
+ 15469 15478
+ 1 15489
+ 15473 15480
+ 5 15491
= 15492 8
= 15491 1
+ 15265 15478
+ 1 15495
+ 421 15480
+ 5 15497
= 15498 8
+ 421 8
+ 5 15336
= 15500 15501
spec 15343 1 15344
spec 15502 15275 15503
refl 15496
law 15505
subst 15499 15495 15277 15504 15506
+ 15473 1
= 15508 15501
spec 22 15265 11943
spec 15509 15478 15510
subst 15494 15496 15278 15507 15511
refl 15490
law 15513
subst 15493 15489 15278 15512 15514
+ 15474 1
+ 5 15508
= 15516 15517
spec 22 15469 11943
spec 15518 15478 15519
subst 15488 15490 15279 15515 15520
refl 15484
law 15522
subst 15487 15483 15279 15521 15523
+ 15475 1
+ 51 15516
= 15525 15526
spec 5416 15470 5417
spec 15527 15478 15528
subst 15482 15484 15280 15524 15529
* 51 15471
* 1 15471
+ 15531 15532
* 51 15475
* 5 15475
+ 15534 15535
= 15536 1
+ 15471 15532
+ 15475 15535
= 15539 15525
= 15535 1
* 1 15470
+ 52 15542
* 5 15474
+ 11994 15544
= 15545 1
+ 1 15542
+ 5 15544
= 15548 8
= 15544 1
* 1 15469
+ 15265 15551
* 5 15473
+ 421 15553
= 15554 15336
* 5 8
+ 421 59
= 15556 15557
spec 73 1 12047
spec 15558 15265 15559
refl 15552
law 15561
subst 15555 15551 15274 15560 15562
spec 15558 15469 15559
subst 15550 15552 15275 15563 15564
refl 15547
law 15566
subst 15549 15542 15275 15565 15567
+ 1 15544
= 15545 15569
refl 15543
law 15571
subst 15570 52 1 12055 15572
subst 15546 15547 15478 15568 15573
spec 12062 15470 12063
subst 15541 15543 15478 15574 15575
refl 15538
law 15577
subst 15540 15532 15478 15576 15578
+ 1 15535
= 15536 15580
= 15534 1
* 51 15470
+ 14078 15583
* 51 15474
+ 14078 15585
= 15586 1
+ 51 15583
+ 51 15585
= 15589 313
= 15585 1
* 51 15469
+ 55 15592
* 51 15473
+ 244 15594
= 15595 1
+ 1 15592
+ 5 15594
= 15598 8
= 15594 1
* 51 15265
+ 55 15601
* 51 421
+ 244 15603
= 15604 1
+ 1 15601
+ 5 15603
= 15607 8
spec 56 15265 2532
refl 15606
law 15610
subst 15608 15601 15265 15609 15611
+ 1 15603
= 15604 15613
refl 15602
law 15615
subst 15614 55 1 12530 15616
subst 15605 15606 15469 15612 15617
spec 13394 1 13395
spec 13393 15265 15619
subst 15600 15602 15469 15618 15620
refl 15597
law 15622
subst 15599 15592 15469 15621 15623
+ 1 15594
= 15595 15625
refl 15593
law 15627
subst 15626 55 1 12530 15628
subst 15596 15597 15470 15624 15629
spec 13393 15469 15619
subst 15591 15593 15470 15630 15631
refl 15588
law 15633
subst 15590 15583 15470 15632 15634
+ 1 15585
= 15586 15636
refl 15584
law 15638
subst 15637 14078 51 14093 15639
subst 15587 15588 15471 15635 15640
spec 14100 15470 14101
subst 15582 15584 15471 15641 15642
refl 15533
law 15644
subst 15581 15531 15471 15643 15645
subst 15537 15538 15479 15579 15646
spec 2646 1 2647
spec 2645 15471 15648
subst 15477 15533 15479 15647 15649
subst 15477 15479 15280 15530 15650
* 313 15282
* 1660 15285
= 15653 2643
= 15285 1
* 313 313
* 1660 1660
= 15657 1
+ 313 15469
spec 5415 15469 14533
* 1 313
+ 14098 15661
* 51 1660
* 5 1660
+ 15663 15664
= 15665 1
+ 313 15661
+ 1660 15664
= 15668 5413
= 15664 1
+ 52 15265
+ 11994 421
+ 1 421
= 15672 15673
refl 15671
law 15675
subst 15674 52 1 12055 15676
spec 12062 1 12063
subst 15670 15671 15469 15677 15678
refl 15667
law 15680
subst 15669 15661 15469 15679 15681
+ 1 15664
= 15665 15683
= 15663 1
+ 14078 244
= 15686 1
+ 51 55
+ 51 244
= 15689 313
refl 15688
law 15691
subst 15690 55 1 12530 15692
+ 1 244
= 15686 15694
refl 14099
law 15696
subst 15695 14078 51 14093 15697
subst 15687 15688 313 15693 15698
spec 14100 1 14101
subst 15685 14099 313 15699 15700
refl 15662
law 15702
subst 15684 14098 313 15701 15703
subst 15666 15667 15659 15682 15704
spec 2645 313 15648
subst 15658 15662 15659 15705 15706
subst 15658 15659 15471 15660 15707
* 313 193
* 1660 6
= 15710 2643
refl 15709
law 15712
subst 15711 193 313 14556 15713
* 1 6
= 15285 15715
refl 15282
law 15717
subst 15716 193 313 14556 15718
subst 15655 15709 15656 15714 15719
subst 15655 15656 15471 15708 15720
refl 15652
law 15722
subst 15654 15282 15471 15721 15723
* 1 15285
= 15286 15725
refl 15283
law 15727
subst 15726 193 313 14556 15728
subst 15468 15652 15472 15724 15729
subst 15468 15472 15280 15651 15730
refl 15284
law 15732
subst 15467 15283 15280 15731 15733
subst 15289 15449 15290 15466 15734
subst 15289 15290 15281 15448 15735
subst 15288 15284 15281 15736 15733
+ 51 313
+ 51 15469
* 15738 15739
+ 51 1660
+ 51 15473
* 15741 15742
= 15743 1
+ 1 15478
+ 51 15745
+ 15739 15746
+ 5 15480
+ 51 15748
+ 15742 15749
= 15750 1
+ 15469 15746
+ 51 15752
+ 15473 15749
+ 51 15754
= 15755 313
= 15754 1
+ 15265 15746
+ 1 15758
+ 421 15749
+ 5 15760
= 15761 8
= 15760 1
+ 15265 15745
+ 51 15764
+ 421 15748
+ 51 15766
= 15767 313
= 15766 1
spec 15502 15478 15503
subst 15769 15496 15278 15507 15770
refl 15765
law 15772
subst 15768 15764 15278 15771 15773
spec 15338 15745 15345
subst 15763 15765 15306 15774 15775
refl 15759
law 15777
subst 15762 15758 15306 15776 15778
spec 15509 15746 15510
subst 15757 15759 15307 15779 15780
subst 15757 15307 15280 15308 15781
refl 15753
law 15783
subst 15756 15752 15280 15782 15784
+ 15742 1
+ 51 15508
= 15786 15787
spec 5416 15469 5417
spec 15788 15746 15789
subst 15751 15753 15281 15785 15790
* 51 15739
* 313 15739
+ 15792 15793
* 51 15742
* 1660 15742
+ 15795 15796
= 15797 1
+ 15739 15793
+ 15742 15796
= 15800 15786
= 15796 1
+ 1 15274
+ 15739 15803
+ 5 15291
+ 15742 15805
= 15806 1
+ 15469 15803
+ 51 15808
+ 15473 15805
+ 51 15810
= 15811 313
= 15810 1
+ 15265 15803
+ 1 15814
+ 421 15805
+ 5 15816
= 15817 8
spec 15502 15274 15503
refl 15815
law 15820
subst 15818 15814 15478 15819 15821
spec 15509 15803 15510
subst 15813 15815 15745 15822 15823
refl 15809
law 15825
subst 15812 15808 15745 15824 15826
spec 15788 15803 15789
subst 15807 15809 15746 15827 15828
* 1 15739
+ 15792 15830
* 5 15742
+ 15795 15832
= 15833 1
+ 15739 15830
+ 15742 15832
= 15836 15786
= 15832 1
+ 52 15551
+ 11994 15553
= 15840 1
+ 1 15551
+ 5 15553
= 15843 8
refl 15842
law 15845
subst 15844 15551 15274 15560 15846
+ 1 15553
= 15840 15848
refl 15839
law 15850
subst 15849 52 1 12055 15851
subst 15841 15842 15803 15847 15852
spec 12062 15469 12063
subst 15838 15839 15803 15853 15854
refl 15835
law 15856
subst 15837 15830 15803 15855 15857
+ 1 15832
= 15833 15859
= 15795 1
+ 14078 15592
+ 14078 15594
= 15863 1
+ 51 15592
+ 51 15594
= 15866 313
refl 15865
law 15868
subst 15867 15592 15469 15621 15869
= 15863 15625
refl 15862
law 15872
subst 15871 14078 51 14093 15873
subst 15864 15865 15739 15870 15874
spec 14100 15469 14101
subst 15861 15862 15739 15875 15876
refl 15831
law 15878
subst 15860 15792 15739 15877 15879
subst 15834 15835 15804 15858 15880
spec 2645 15739 15648
subst 15802 15831 15804 15881 15882
subst 15802 15804 15746 15829 15883
refl 15799
law 15885
subst 15801 15793 15746 15884 15886
+ 1 15796
= 15797 15888
refl 15794
law 15890
subst 15889 15792 15739 15877 15891
subst 15798 15799 15747 15887 15892
* 15741 1
+ 55 2643
= 15894 15895
spec 2646 313 2647
spec 15896 15739 15897
subst 15744 15794 15747 15893 15898
subst 15744 15747 15281 15791 15899
* 193 1
s 15901
* 15738 15902
* 15741 15271
= 15904 15894
= 15271 1
+ 15469 51
+ 15473 51
= 15908 1
+ 51 15265
+ 1 15910
spec 13425 15265 13427
+ 15265 51
+ 1 15913
+ 421 51
+ 5 15915
= 15916 8
= 15336 15673
spec 15 15265 2532
spec 15918 51 15919
refl 15914
law 15921
subst 15917 15913 15910 15920 15922
spec 15509 51 15510
subst 15909 15914 15911 15923 15924
subst 15909 15911 15739 15912 15925
s 15469
= 1 15908
+ 15469 0
s 15929
+ 15473 0
s 15931
= 15932 193
add0 15469
law 15934
refl 15930
law 15936
subst 15933 15929 15469 15935 15937
addS 15469 0
law 15939
subst 15909 15930 15927 15938 15940
refl 15907
law 15942
subst 15928 15907 15927 15941 15943
= 15271 193
= 15270 1
* 313 1
* 1660 5
= 15948 1
+ 55 15265
+ 244 421
= 15951 15673
refl 15950
law 15953
subst 15952 55 1 12530 15954
spec 2645 1 15648
subst 15949 15950 15469 15955 15956
= 15270 64
refl 15901
law 15959
subst 15958 193 313 14556 15960
subst 15946 15947 15469 15957 15961
refl 15902
law 15963
subst 15945 15901 15469 15962 15964
subst 15906 15927 15907 15944 15965
subst 15906 15907 15739 15926 15966
refl 15903
law 15968
subst 15905 15902 15739 15967 15969
* 1 15271
= 15272 15971
s 193
= 8917 1
+ 313 51
+ 1660 51
= 15976 1
+ 51 14537
+ 51 14508
= 15979 313
refl 15978
law 15981
subst 15980 14537 313 14539 15982
spec 5415 51 14533
subst 15977 15978 15738 15983 15984
s 313
= 1 15976
+ 313 0
s 15988
+ 1660 0
s 15990
= 15991 193
add0 313
law 15993
refl 15989
law 15995
subst 15992 15988 313 15994 15996
addS 313 0
law 15998
subst 15977 15989 15986 15997 15999
refl 15975
law 16001
subst 15987 15975 15986 16000 16002
= 8917 193
refl 15973
law 16005
subst 16004 193 313 14556 16006
subst 15974 15986 15975 16003 16007
subst 15974 15975 15738 15985 16008
* 15973 15902
refl 16010
law 16011
subst 15972 15973 15738 16009 16012
subst 15273 15903 15740 15970 16013
subst 15273 15740 15281 15900 16014
subst 15273 15281 15284 15737 16015
subst 15268 193 5 15269 16016
mp 15261 15262 16017
intro 16018
mp 15258 2532 16019
intro 16020
gen 16021
mp 196 15252 16022
intro 16023
dne 16024
intro 16025
gen 16026
mp 429 15250 16027
intro 16028
spec 198 1 2532
spec 3808 1 3809
mp 326 16031 2532
subst 6748 1 0 2532 6799
mp 2776 16032 16033
intro 16034
mp 192 16030 16035
intro 16036
gen 16037
mp 420 16029 16038
intro 16039
imp 407 89
all 16041
= 10622 17
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 691 16047
imp 16048 89
imp 16049 89
all 16050
imp 16051 89
* 193 5
spec 397 16053 2532
spec 16052 17 16054
imp 699 89
all 16056
imp 16057 89
spec 16056 1 2532
imp 10629 699
* 459 1
+ 16061 5
= 16062 590
imp 16063 89
all 16064
imp 16065 89
imp 16066 89
imp 8398 16067
imp 16068 89
imp 16069 8407
all 16070
= 400 597
imp 16072 89
all 16073
imp 16074 89
imp 16075 89
imp 268 16076
imp 16077 89
= 597 270
imp 16079 89
all 16080
imp 16081 89
imp 16082 89
imp 268 16083
imp 16084 89
imp 16078 16085
all 16086
all 16087
spec 411 112 2532
spec 16088 17 16089
spec 16071 5 16090
spec 16060 1 16091
mp 407 16092 2532
mp 277 16059 16093
intro 16094
mp 16058 2532 16095
intro 16096
gen 16097
mp 16042 16055 16098
intro 16099
dne 16100
gen 16101
gen 16102
gen 16103
mp 418 16040 16104
intro 16105
mp 406 2532 10768
intro 16107
dne 16108
mp 268 2532 16109
mp 404 2532 2532
intro 16111
intro 16112
mp 406 2532 16113
intro 16114
dne 16115
spec 542 1 2532
= 1 10781
subst 16118 400 127 2532 10789
subst 7099 400 270 10790 16119
mp 271 16117 16120
intro 16121
mp 544 2532 16122
intro 16123
gen 16124
mp 403 16116 16125
intro 16126
dne 16127
mp 274 16110 16128
intro 16129
intro 16130
gen 16131
gen 16132
gen 16133
gen 16134
mp 412 16106 16135
intro 16136
= 386 168
imp 16138 89
all 16139
imp 16140 89
imp 16141 89
imp 384 16142
imp 16143 89
imp 16144 89
all 16145
imp 16146 89
imp 396 16147
all 16148
= 7 168
imp 16150 89
all 16151
imp 16152 89
+ 979 5
= 16154 0
imp 16155 89
all 16156
imp 16157 89
imp 16158 89
imp 16153 16159
imp 16160 89
imp 16161 89
all 16162
imp 16163 89
ind 396
+ 58 0
= 16166 0
imp 16167 89
all 16168
imp 16169 89
imp 16170 89
imp 317 16171
imp 16172 89
spec 16162 0 2532
mp 317 2532 14478
* 193 0
+ 16176 0
= 16177 0
spec 16168 0 2532
* 6 0
+ 16180 0
= 16181 1
mul0 193
law 16183
add0 16176
law 16185
subst 16182 16176 0 16184 16186
mp 16178 16179 16187
intro 16188
mp 16170 16175 16189
intro 16190
mp 16173 16174 16191
intro 16192
mp 16164 16165 16193
+ 646 5
= 16195 380
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 13590 16200
imp 16201 89
imp 16202 89
all 16203
imp 16204 89
mp 390 2532 2532
intro 16206
intro 16207
mp 392 2532 16208
intro 16209
dne 16210
+ 7491 5
= 16212 636
imp 16213 89
all 16214
imp 16215 89
imp 16216 89
imp 13677 16217
imp 16218 89
imp 16219 89
all 16220
imp 16221 89
= 6 380
imp 16223 89
= 8620 636
imp 16225 89
all 16226
imp 16227 89
+ 646 168
= 16229 380
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16228 16234
imp 16235 89
spec 16220 6 2532
imp 14507 89
= 8625 5
imp 16239 89
all 16240
imp 16241 89
imp 16238 16242
imp 7879 16243
spec 210 6 2532
spec 16244 380 16245
mp 9962 16246 2532
mp 16224 16247 2532
mp 16228 2532 16248
+ 385 6
= 16250 168
spec 16231 1 2532
+ 643 168
= 16253 1
s 386
s 10811
= 16256 193
refl 16255
law 16258
subst 16257 386 17 2532 16259
addS 385 5
law 16261
subst 16254 16255 168 16260 16262
mp 16251 16252 16263
intro 16264
mp 16233 16249 16265
intro 16266
mp 16236 16237 16267
intro 16268
mp 16222 2532 16269
intro 16270
+ 646 0
= 16272 380
imp 16273 89
all 16274
imp 16275 89
imp 16276 89
imp 7628 16277
imp 16278 89
spec 16220 0 2532
spec 317 112 2532
mp 7628 2532 16281
* 380 193
+ 16283 0
= 16284 168
spec 16274 193 2532
+ 11238 0
= 16287 1
+ 385 380
= 11083 1
+ 64 1
+ 64 168
= 16291 16292
= 1 168
refl 6
law 16295
subst 16294 6 380 2532 16296
subst 2738 380 6 16297 2833
+ 58 6
refl 16299
law 16300
subst 16293 6 380 16298 16301
subst 16290 16250 168 16263 16302
mulS 380 1
law 16304
add0 16283
law 16306
subst 16288 16283 16289 16305 16307
subst 16288 16289 168 16303 16308
mp 16285 16286 16309
intro 16310
mp 16276 16282 16311
intro 16312
mp 16279 16280 16313
intro 16314
mp 16222 2532 16315
intro 16316
mp 16224 16271 16317
intro 16318
dne 16319
mp 16222 2532 16320
intro 16321
gen 16322
mp 389 16211 16323
intro 16324
dne 16325
intro 16326
mp 392 2532 10973
intro 16328
dne 16329
mp 384 16327 16330
mp 16205 2532 16331
intro 16332
gen 16333
mp 395 2532 16334
intro 16335
dne 16336
intro 16337
gen 16338
mp 16149 16194 16339
gen 16340
mp 398 16137 16341
intro 16342
= 8 380
imp 16344 89
all 16345
imp 16346 89
imp 16347 365
imp 326 16348
all 16349
imp 16350 369
imp 16351 89
imp 16352 89
imp 326 16353
imp 16354 89
imp 16355 89
all 16356
imp 16357 89
imp 377 16358
all 16359
imp 216 89
all 16361
imp 16362 89
imp 16363 365
imp 326 16364
all 16365
imp 16366 200
imp 16367 89
imp 16368 89
imp 326 16369
imp 16370 89
imp 16371 89
all 16372
imp 16373 89
ind 377
= 59 168
imp 16376 89
all 16377
imp 16378 89
imp 16363 16379
imp 326 16380
all 16381
imp 102 89
imp 16382 16383
imp 16384 89
imp 16385 89
imp 317 16386
imp 16387 89
spec 16372 193 2532
= 313 0
imp 16390 89
all 16391
imp 16392 89
spec 181 0 2532
imp 108 326
imp 322 16395
all 16396
spec 125 51 2532
spec 16397 1 16398
spec 16396 0 16399
mp 326 16400 2532
mp 16363 16401 2532
mp 16393 16394 16402
intro 16403
dne 16404
intro 16405
intro 16406
gen 16407
mp 16382 2532 16408
mp 102 16409 10604
intro 16410
mp 16385 16175 16411
intro 16412
mp 16388 16389 16413
intro 16414
mp 16374 16375 16415
= 8 636
imp 16417 89
all 16418
imp 16419 89
imp 16420 365
imp 326 16421
all 16422
imp 710 89
imp 16423 16424
imp 16425 89
imp 16426 89
imp 326 16427
imp 16428 89
imp 16429 89
all 16430
imp 16431 89
* 5 168
= 313 16433
imp 16434 89
all 16435
imp 16436 89
* 17 380
= 59 16438
imp 16439 89
all 16440
imp 16441 89
imp 16347 16442
imp 326 16443
all 16444
= 113 16433
imp 16446 89
all 16447
imp 16448 89
imp 16449 89
imp 16445 16450
imp 16451 89
imp 16452 89
imp 16437 16453
imp 16454 89
spec 16430 15715 2532
= 313 168
imp 16457 89
all 16458
imp 16459 89
spec 333 1 2532
spec 332 6 16461
mp 326 16462 2532
spec 317 5 2532
mp 16460 16463 16464
mp 16437 2532 16465
imp 16294 89
= 70 112
imp 16468 89
all 16469
imp 16470 89
= 70 148
imp 16472 89
all 16473
imp 16474 89
imp 16471 16475
spec 346 1 2532
spec 345 5 16477
spec 16476 168 16478
imp 445 494
imp 326 16480
spec 16481 1 2532
mp 326 16482 2532
spec 348 17 13801
spec 209 168 13799
mp 16347 16485 2532
mp 16467 16486 2532
mp 384 16484 16487
mp 361 16483 16488
mp 365 16479 16489
mp 16442 2532 16490
intro 16491
= 64 16433
spec 16440 5 2532
= 2735 16438
subst 6748 1 168 2532 6799
= 385 3118
spec 66 168 2532
spec 16497 5 16498
subst 16495 168 1 16496 16499
mp 16493 16494 16500
intro 16501
mp 16442 2532 16502
intro 16503
mp 16467 16492 16504
intro 16505
dne 16506
intro 16507
intro 16508
gen 16509
mp 16445 2532 16510
= 8 16433
imp 16512 89
all 16513
imp 16514 89
spec 9751 1 9752
spec 11480 15715 16516
mp 121 16517 2532
spec 356 1 2532
spec 355 6 16519
mp 16460 16520 16464
mp 16515 16518 16521
mp 16449 16511 16522
intro 16523
mp 16452 16466 16524
intro 16525
mp 16455 16456 16526
intro 16527
intro 16528
mp 121 2532 2532
intro 16530
intro 16531
mp 370 2532 16532
intro 16533
dne 16534
mp 121 16529 16535
intro 16536
mp 368 2532 2532
intro 16538
intro 16539
mp 370 2532 16540
intro 16541
dne 16542
mp 368 16537 16543
intro 16544
mp 371 2532 2532
intro 16546
intro 16547
mp 373 2532 16548
intro 16549
dne 16550
mp 371 16545 16551
intro 16552
mp 373 2532 9919
intro 16554
dne 16555
mp 326 16553 16556
intro 16557
mp 374 16558 2532
mp 16432 2532 16559
intro 16560
gen 16561
mp 376 2532 16562
intro 16563
dne 16564
intro 16565
gen 16566
mp 16360 16416 16567
gen 16568
mp 379 16343 16569
intro 16570
+ 11997 1
= 16572 69
imp 16573 89
all 16574
imp 16575 89
= 25 11997
imp 16577 89
all 16578
imp 16579 89
= 113 12809
imp 16581 89
all 16582
imp 16583 89
+ 12809 1
= 16585 5
imp 16586 89
all 16587
imp 16588 89
imp 16589 121
imp 16584 16590
spec 11481 11994 11482
spec 16591 59 16592
= 5 11994
imp 7364 121
spec 110 5 2532
spec 16595 11994 16596
= 1 11997
refl 11994
law 16599
subst 16598 11994 5 12019 16600
mp 16594 16597 16601
mp 16580 16593 16602
= 16585 148
imp 16604 89
all 16605
imp 16606 89
imp 326 16607
imp 13612 16608
= 147 3974
imp 16610 89
all 16611
imp 16612 89
imp 108 16613
imp 11530 16614
all 16615
= 1529 112
imp 16617 89
all 16618
imp 16619 89
+ 3982 1
= 16621 148
imp 16622 89
all 16623
imp 16624 89
imp 108 16625
imp 16620 16626
all 16627
all 16628
spec 157 5 2532
spec 16629 5 16630
spec 16616 51 16631
spec 16609 1 16632
mp 9954 16633 9956
mp 326 16634 2532
mp 16576 16603 16635
intro 16636
gen 16637
gen 16638
mp 357 16571 16639
intro 16640
+ 3459 1
= 16642 14508
imp 16643 89
all 16644
imp 16645 89
= 12688 18
imp 16647 89
all 16648
imp 16649 89
imp 16650 11478
all 16651
spec 166 5 2532
spec 16652 1 16653
spec 164 51 16654
= 169 14508
imp 16656 89
all 16657
imp 16658 89
= 16642 168
imp 16660 89
all 16661
imp 16662 89
+ 2806 1
= 16664 380
imp 16665 89
all 16666
imp 16667 89
= 16664 5
imp 16669 89
all 16670
imp 16671 89
imp 7879 16672
imp 16668 16673
+ 2811 1
= 16675 17
imp 16676 89
all 16677
imp 16678 89
= 16675 5
imp 16680 89
all 16681
imp 16682 89
imp 108 16683
imp 16679 16684
all 16685
spec 125 14508 2532
spec 16686 6 16687
spec 16674 14537 16688
= 14508 6
imp 14511 16672
spec 110 14508 2532
spec 16691 6 16692
subst 16294 6 1660 14526 16296
subst 14511 1660 6 16694 14509
mp 16690 16693 16695
mp 16663 16689 16696
= 7 14508
imp 16698 89
all 16699
imp 16700 89
= 740 168
imp 16702 89
all 16703
imp 16704 89
imp 186 7879
imp 16705 16706
spec 7892 193 7893
spec 16707 14537 16708
mp 173 16709 2532
= 193 14537
imp 14536 186
spec 110 193 2532
spec 16712 14537 16713
subst 14540 14537 313 14539 14554
subst 14536 313 14537 16715 14556
mp 16711 16714 16716
mp 16701 16710 16717
mp 16659 16697 16718
mp 16646 16655 16719
intro 16720
gen 16721
gen 16722
mp 350 16641 16723
intro 16724
= 4328 430
imp 16726 89
all 16727
imp 16728 89
* 112 64
= 16730 69
spec 16727 64 2532
* 127 3937
= 16733 1
* 335 5
* 3974 17
= 16736 2735
refl 16735
law 16738
subst 16737 335 17 2532 16739
= 1 16736
spec 13299 1 13300
spec 3977 5 16742
subst 16741 16735 16730 16743 16739
subst 16734 16735 69 16740 16744
mp 16731 16732 16745
intro 16746
mp 16729 2532 16747
intro 16748
gen 16749
mp 338 2532 16750
intro 16751
dne 16752
intro 16753
gen 16754
gen 16755
gen 16756
mp 347 16725 16757
intro 16758
+ 14078 1
= 16760 69
imp 16761 89
all 16762
imp 16763 89
= 313 14078
imp 16765 89
all 16766
imp 16767 89
= 16760 5
imp 16769 89
all 16770
imp 16771 89
imp 16772 326
imp 16768 16773
spec 16397 14078 16398
spec 16774 59 16775
= 51 14078
= 51 1
imp 16778 326
spec 110 51 2532
spec 16779 14078 16780
= 1 14078
refl 14078
law 16783
subst 16782 14078 51 14093 16784
mp 16777 16781 16785
mp 16768 16776 16786
= 16760 148
imp 16788 89
all 16789
imp 16790 89
imp 326 16791
imp 571 16792
= 11541 3974
imp 16794 89
all 16795
imp 16796 89
imp 108 16797
imp 441 16798
all 16799
spec 11556 5 11557
spec 16800 51 16801
spec 16793 1 16802
mp 322 16803 2532
mp 326 16804 2532
mp 16764 16787 16805
intro 16806
intro 16807
gen 16808
gen 16809
mp 334 16759 16810
intro 16811
imp 97 317
spec 175 0 2532
spec 16813 1 16814
mp 97 16815 13572
gen 16816
mp 318 16812 16817
intro 16818
= 51 251
imp 16820 89
all 16821
imp 16822 89
imp 16823 89
imp 249 16824
imp 16825 89
= 51 270
imp 16827 89
all 16828
imp 16829 89
imp 16830 89
imp 268 16831
imp 16832 89
= 51 289
imp 16834 89
all 16835
imp 16836 89
imp 16837 89
imp 287 16838
imp 16839 89
imp 16833 16840
imp 262 16841
all 16842
all 16843
imp 16826 89
imp 16844 16845
imp 16846 89
imp 16847 89
imp 16826 16848
imp 16849 89
imp 16850 89
all 16851
imp 16852 89
spec 310 51 2532
s 14078
= 243 16855
imp 16856 89
all 16857
imp 16858 89
* 1 16855
+ 16860 51
= 51 16861
imp 16862 89
all 16863
imp 16864 89
imp 16865 89
imp 16859 16866
imp 16867 89
* 168 51
s 16869
= 7 16870
imp 16871 89
all 16872
imp 16873 89
* 1 16870
+ 16875 5
= 51 16876
imp 16877 89
all 16878
imp 16879 89
imp 16880 89
imp 16874 16881
imp 16882 89
* 281 51
s 16884
= 280 16885
imp 16886 89
all 16887
imp 16888 89
* 1 16885
+ 16890 278
= 51 16891
imp 16892 89
all 16893
imp 16894 89
imp 16895 89
imp 16889 16896
imp 16897 89
imp 16883 16898
imp 262 16899
all 16900
all 16901
imp 16868 89
imp 16902 16903
imp 16904 89
imp 16905 89
imp 16868 16906
imp 16907 89
spec 16851 51 2532
+ 242 0
= 16910 16855
spec 16857 0 2532
= 16910 1
+ 51 51
= 1 16855
= 16855 1
= 1 16914
= 16914 1
+ 51 0
s 16919
= 16920 193
add0 51
law 16922
refl 16920
law 16924
subst 16921 16919 51 16923 16925
addS 51 0
law 16927
subst 16918 16920 242 16926 16928
refl 16914
law 16930
subst 16917 16914 242 16929 16931
= 16855 193
refl 16855
law 16934
subst 16933 14078 51 14093 16935
subst 16916 242 16914 16932 16936
subst 16915 16855 16914 16937 16935
+ 16914 0
add0 16914
law 16940
= 16910 14542
refl 16910
law 16943
subst 16942 242 16914 16932 16944
subst 16913 16939 16914 16941 16945
subst 16913 16914 16855 16938 16946
mp 16911 16912 16947
intro 16948
mp 16859 2532 16949
* 0 16855
+ 16951 51
= 51 16952
spec 16863 0 2532
= 1 16952
= 16952 1
+ 0 51
spec 3 51 2532
= 16952 14537
= 16951 1
* 0 16914
spec 49 16914 2532
= 16951 48
refl 16951
law 16964
subst 16963 16855 16914 16937 16965
subst 16960 16961 0 16962 16966
refl 16952
law 16968
subst 16959 16951 0 16967 16969
subst 16956 16957 51 16958 16970
subst 16955 16952 51 16971 16969
mp 16953 16954 16972
intro 16973
mp 16865 16950 16974
intro 16975
mp 16868 2532 16976
mp 16902 2532 10018
mp 16868 16978 16976
intro 16979
mp 16905 16977 16980
intro 16981
mp 16908 16909 16982
intro 16983
mp 16853 16854 16984
intro 16985
mp 312 16819 16986
intro 16987
mp 186 2532 11318
intro 16989
dne 16990
intro 16991
gen 16992
gen 16993
mp 241 16988 16994
intro 16995
imp 6748 89
spec 209 5 13799
imp 369 361
spec 206 5 2532
spec 16999 1 17000
mp 200 17001 2532
mp 204 16998 17002
spec 16595 1 16596
subst 6748 1 5 2532 6799
mp 104 17004 17005
mp 108 2532 17006
intro 17007
mp 16997 17003 17008
intro 17009
gen 17010
gen 17011
mp 237 16996 17012
intro 17013
imp 117 89
= 221 220
* 112 193
= 220 17017
= 17 112
imp 17018 17019
imp 1311 17020
= 17017 221
= 112 5
imp 17022 17023
imp 11478 17024
all 17025
spec 226 5 2532
spec 17026 17 17027
spec 17021 1 17028
imp 16424 445
spec 206 17 2532
spec 17030 5 17031
mp 17015 17032 2532
mp 457 17029 17033
* 112 6
= 1 17035
refl 220
law 17037
subst 17036 220 221 2532 17038
mp 17016 17034 17039
subst 6676 5 17 17040 6744
mp 37 2532 17041
intro 17042
= 17017 220
imp 17044 7503
imp 132 17045
= 2711 221
= 127 5
imp 17047 17048
imp 9748 17049
all 17050
spec 226 17 2532
spec 17051 5 17052
spec 17046 1 17053
mp 117 17054 2532
mp 222 17055 2532
mp 37 2532 17056
intro 17057
mp 17015 17043 17058
intro 17059
dne 17060
intro 17061
gen 17062
gen 17063
gen 17064
mp 230 17014 17065
intro 17066
= 15715 0
= 127 128
= 1 2816
refl 2814
law 17071
subst 17070 2814 112 2820 17072
subst 17069 0 1 16033 17073
subst 3538 113 17 2532 17074
intro 17075
= 16291 0
= 12639 0
imp 17078 191
spec 218 64 2532
spec 17079 1 17080
+ 3937 5
= 17082 1
= 1 16433
mulS 1 5
law 17085
refl 15715
law 17087
subst 17084 15715 16291 17086 17088
subst 17083 15715 0 2532 17089
mp 17077 17081 17090
mp 191 17076 17091
intro 17092
+ 17035 15715
+ 17035 0
= 17094 17095
+ 1 16433
= 17097 14542
= 16433 0
imp 17098 17099
+ 1 16438
= 17101 13
= 16438 5
imp 17102 17103
all 17104
spec 46 15715 2532
spec 17105 0 17106
spec 17100 17035 17107
+ 2731 16433
= 17109 1
* 113 6
* 4326 168
= 17112 1
* 17 6
* 112 168
= 17115 1
+ 2731 0
= 1 17117
add0 17035
law 17119
refl 17095
law 17121
subst 17118 17095 17035 17120 17122
= 1 2731
refl 17035
law 17125
subst 17124 17035 17114 2532 17126
subst 17116 17035 17095 17123 17127
= 17112 1511
refl 17111
law 17130
subst 17129 113 17 2532 17131
subst 17113 17114 17095 17128 17132
+ 12599 112
+ 64 17134
+ 1 17135
= 1 17112
* 3460 1660
+ 5 127
* 17139 1642
= 17140 1
+ 1 64
+ 17142 17134
+ 14768 1
+ 5 12639
= 17144 17145
spec 22 64 11943
spec 17146 17134 17147
* 1 1660
* 112 1660
+ 17149 17150
* 5 1642
* 127 1642
+ 17152 17153
= 17154 1
+ 17142 17150
+ 14768 17153
= 17157 17144
= 17153 1
+ 112 12599
spec 2808 12599 2809
+ 12809 148
* 127 51
+ 17163 146
= 17164 1
+ 112 148
+ 127 146
= 17167 128
refl 17166
law 17169
subst 17168 148 12599 13324 17170
= 17164 15061
spec 53 112 2532
refl 17162
law 17174
subst 17172 12809 112 17173 17175
subst 17165 17166 17160 17171 17176
* 127 313
+ 17163 4328
= 17178 17179
spec 14846 51 14847
spec 17180 5 17181
subst 17159 17162 17160 17177 17182
subst 17159 17160 17134 17161 17183
refl 17156
law 17185
subst 17158 17150 17134 17184 17186
+ 1 17153
= 17154 17188
= 17152 1
+ 52 64
+ 11994 3937
+ 1 3937
= 17192 17193
refl 17191
law 17195
subst 17194 52 1 12055 17196
spec 12062 5 12063
subst 17190 17191 17142 17197 17198
refl 17151
law 17200
subst 17189 17149 17142 17199 17201
subst 17155 17156 17143 17187 17202
* 17139 1
+ 59 4328
= 17204 17205
spec 79 112 12073
spec 17206 1660 17207
subst 17141 17151 17143 17203 17208
subst 17141 17143 17136 17148 17209
* 3460 6
* 17139 168
= 17212 17204
refl 17211
law 17214
subst 17213 6 1660 14526 17215
spec 2808 1 2809
subst 17129 113 3460 17217 17131
subst 17113 17211 17138 17216 17218
subst 17113 17138 17136 17210 17219
subst 17137 17111 17136 17220 17131
+ 17134 17142
+ 12622 127
+ 17223 14768
= 17224 1
+ 64 112
+ 1 17226
+ 12599 17227
+ 3937 127
+ 5 17229
+ 12622 17230
= 17231 1
+ 12599 17226
+ 1 17233
+ 12622 17229
+ 5 17235
= 17236 8
+ 12622 12639
+ 3937 13953
= 17238 17239
spec 14953 64 14954
spec 17240 112 17241
refl 17234
law 17243
subst 17237 17233 17135 17242 17244
spec 14953 1 14954
spec 13955 17226 17246
subst 17232 17234 17136 17245 17247
+ 112 17142
+ 12599 17249
+ 127 14768
+ 12622 17251
= 17252 13953
= 17251 1
+ 112 64
+ 1 17255
+ 127 3937
+ 5 17257
= 17258 8
spec 2808 64 2809
refl 17256
law 17261
subst 17259 17255 17226 17260 17262
spec 12397 64 12398
subst 17254 17256 17227 17263 17264
refl 17250
law 17266
subst 17253 17249 17227 17265 17267
+ 17223 1
+ 12622 128
= 17269 17270
+ 12736 5
+ 17272 1
= 17273 14949
all 17274
spec 23 12599 2532
spec 17275 112 17276
spec 17271 17142 17277
subst 17225 17250 17228 17268 17278
subst 17225 17228 17136 17248 17279
+ 17134 15715
+ 17223 16433
= 17282 17269
= 16433 1
= 16433 59
subst 17285 6 1660 14526 17088
subst 17284 17149 17142 17199 17286
refl 17281
law 17288
subst 17283 15715 17142 17287 17289
= 17109 17097
= 2731 1
= 2731 4328
subst 17293 6 1660 14526 17126
subst 17292 17150 17134 17184 17294
refl 17094
law 17296
subst 17291 17035 17134 17295 17297
subst 17110 17281 17222 17290 17298
subst 17110 17222 17136 17280 17299
subst 17110 17136 17111 17221 17300
subst 17110 17111 17095 17133 17301
mp 17096 17108 17302
mp 17068 17093 17303
mp 7503 2532 17304
intro 17305
gen 17306
mp 116 2532 17307
intro 17308
dne 17309
intro 17310
intro 17311
gen 17312
gen 17313
gen 17314
mp 227 17067 17315
intro 17316
+ 5 193
= 17318 0
= 193 0
imp 17319 17320
imp 217 17321
all 17322
= 14542 0
= 0 0
imp 17324 17325
ind 217
intro 2785
mp 17326 17327 17328
= 9 0
nz 8
law 17331
s 18
= 17333 1
+ 17 6
= 1 17335
addS 5 1
law 17337
refl 17318
law 17339
subst 17336 17318 9 17338 17340
subst 17334 17318 0 2532 17341
mp 17330 17332 17342
intro 17343
dne 17344
intro 17345
intro 17346
gen 17347
mp 17323 17329 17348
gen 17349
mp 219 17317 17350
intro 17351
spec 7892 1 7893
spec 13566 5 17353
spec 8898 1 8899
mp 108 17355 2532
mp 187 17356 2532
mp 186 17354 17357
mp 204 17358 2532
mp 9999 10000 17359
intro 17360
dne 17361
intro 17362
intro 17363
gen 17364
gen 17365
mp 215 17352 17366
intro 17367
mp 192 16030 2532
spec 1303 1 2532
+ 636 5
= 17371 1
= 1 133
refl 135
law 17374
subst 17373 135 17 2532 17375
subst 7506 17 135 17376 7514
= 17371 128
+ 51 3460
+ 112 193
+ 127 6
= 1 17381
= 17381 1
+ 112 313
+ 127 1660
= 17385 1
+ 51 113
+ 51 4326
= 17388 313
refl 17387
law 17390
subst 17389 113 3460 17217 17391
+ 127 313
+ 51 128
= 17393 17394
spec 12387 51 12388
spec 17395 1 17396
subst 17386 17387 17379 17392 17397
= 17381 128
refl 17380
law 17400
subst 17399 193 313 14556 17401
subst 17383 17384 17379 17398 17402
subst 17382 17380 17379 17403 17401
+ 1859 1
+ 2033 5
= 17406 1
+ 2033 1
= 17408 17394
spec 5416 112 5417
spec 17409 1 17410
subst 17407 17387 17379 17392 17411
= 17371 13
refl 740
law 17414
subst 17413 380 1859 2830 17415
subst 17372 17405 17379 17412 17416
subst 17372 17379 17380 17404 17417
subst 17378 193 5 15269 17418
subst 17372 135 17 17377 17419
mp 1264 17370 17420
intro 17421
mp 1305 2532 17422
intro 17423
gen 17424
mp 196 17369 17425
intro 17426
dne 17427
mp 1267 2532 17428
intro 17429
= 112 113
= 1 2814
refl 3466
law 17433
subst 17432 3466 17 3470 17434
subst 17431 0 1 16033 17435
subst 8176 25 5 2532 17436
mp 37 2532 17437
intro 17438
dne 17439
mp 1267 2532 17440
intro 17441
mp 192 17430 17442
intro 17443
dne 17444
mp 1267 2532 17445
intro 17446
gen 17447
mp 107 2532 17448
intro 17449
dne 17450
intro 17451
intro 17452
gen 17453
gen 17454
mp 211 17368 17455
intro 17456
= 8 168
imp 17458 89
all 17459
imp 17460 89
imp 238 17461
all 17462
imp 206 17463
all 17464
imp 97 89
imp 17466 16363
all 17467
ind 206
mp 97 2532 13572
intro 17470
dne 17471
intro 17472
gen 17473
mp 17468 17469 17474
= 25 380
imp 17476 89
all 17477
imp 17478 89
spec 175 1 2532
spec 174 17 17480
spec 17030 1 2532
= 637 6
imp 17483 89
all 17484
imp 17485 89
imp 710 17486
spec 175 17 2532
spec 17487 1 17488
mp 121 17489 2532
subst 7889 193 5 15269 17490
mp 1267 2532 17491
intro 17492
mp 369 17482 17493
mp 361 17481 17494
subst 16420 193 5 15269 17495
mp 17479 2532 17496
intro 17497
gen 17498
mp 196 17369 17499
intro 17500
dne 17501
mp 17461 2532 17502
intro 17503
spec 97 6 2532
subst 16347 0 1 16033 17505
mp 17461 2532 17506
intro 17507
mp 192 17504 17508
intro 17509
dne 17510
intro 17511
gen 17512
intro 17513
gen 17514
mp 17465 17475 17515
mp 207 17457 17516
intro 17517
imp 17320 89
= 6 193
imp 17520 89
all 17521
imp 17522 89
imp 17519 17523
imp 198 17524
all 17525
imp 17325 89
= 0 193
imp 17528 89
all 17529
imp 17530 89
imp 17527 17531
ind 198
mp 17325 2532 2785
intro 17534
dne 17535
intro 17536
mp 17532 17533 17537
= 193 193
spec 17521 1 2532
refl 193
law 17541
mp 17539 17540 17542
intro 17543
intro 17544
intro 17545
gen 17546
mp 17526 17538 17547
mp 199 17518 17548
intro 17549
mp 186 17354 2532
spec 110 1 2532
spec 109 5 17552
subst 6676 5 1 2532 6744
mp 6748 17553 17554
mp 204 17551 17555
mp 9999 10000 17556
intro 17557
intro 17558
gen 17559
gen 17560
mp 190 17550 17561
intro 17562
nz 1
law 17564
= 17318 14512
+ 1 6
= 17567 14542
= 6 0
imp 17568 17569
+ 1 168
= 17571 13
= 168 5
imp 17572 17573
all 17574
spec 46 193 2532
spec 17575 0 17576
spec 17570 5 17577
= 17335 1
= 1 3466
refl 14512
law 17581
subst 17580 14512 5 14516 17582
subst 14492 5 14512 17583 2532
+ 17 1660
= 17585 1
+ 17 313
= 17587 14501
spec 12231 51 12232
spec 17588 1 17589
subst 17586 5414 14489 14499 17590
= 17335 25
subst 17592 193 313 14556 17340
subst 17579 13424 14489 17591 17593
subst 17579 14489 7 14531 17594
subst 17579 7 14512 17584 17595
mp 17566 17578 17596
mp 17320 17565 17597
mp 89 2532 17598
intro 17599
gen 17600
mp 179 2532 17601
intro 17602
dne 17603
intro 17604
gen 17605
mp 182 17563 17606
intro 17607
spec 16703 1 2532
+ 380 5
= 17610 193
= 1 135
refl 25
law 17613
subst 17612 25 5 2532 17614
subst 6676 5 25 17615 6744
= 17610 1
+ 51 42
s 25
s 135
= 1 17620
= 17620 1
+ 42 51
+ 5 112
+ 17624 51
= 17625 1
+ 1 1642
spec 13425 17 13427
+ 1 3459
+ 5 2806
= 17630 8
refl 17629
law 17632
subst 17631 3459 1642 3463 17633
+ 17624 1
= 17635 12229
spec 22 17 11943
spec 17636 51 17637
subst 17626 17629 17627 17634 17638
subst 17626 17627 17618 17628 17639
s 42
= 1 17625
+ 42 0
s 17643
+ 17624 0
s 17645
= 17646 193
add0 42
law 17648
refl 17644
law 17650
subst 17647 17643 42 17649 17651
addS 42 0
law 17653
subst 17626 17644 17641 17652 17654
refl 17623
law 17656
subst 17642 17623 17641 17655 17657
= 17620 193
spec 3461 1 3462
refl 17619
law 17661
subst 17659 25 42 17660 17662
subst 17622 17641 17623 17658 17663
subst 17622 17623 17618 17640 17664
subst 17621 17619 17618 17665 17662
+ 1859 5
= 17667 1
+ 51 135
= 17669 313
refl 14501
law 17671
subst 17670 25 42 17660 17672
= 17405 17387
spec 5416 17 5417
spec 17674 1 17675
subst 17668 14501 17618 17673 17676
= 17610 13
refl 169
law 17679
subst 17678 168 1642 3480 17680
subst 17617 14500 17618 17677 17681
subst 17617 17618 17619 17666 17682
subst 17611 25 5 17616 17683
mp 170 17609 17684
intro 17685
mp 16705 2532 17686
intro 17687
gen 17688
mp 107 2532 17689
intro 17690
dne 17691
intro 17692
gen 17693
gen 17694
mp 176 17608 17695
intro 17696
spec 130 1 2532
+ 113 5
= 17699 18
= 12688 113
= 4326 112
imp 17701 17702
= 9447 8
= 9446 5
imp 17704 17705
all 17706
spec 40 113 2532
spec 17707 17 17708
spec 17703 5 17709
+ 4326 17
= 17711 1
+ 1 17624
+ 133 5
= 1 17714
= 17714 1
+ 17 127
+ 17717 5
= 17718 1
+ 5 3460
spec 32 112 12247
+ 17 4326
= 17722 25
refl 12229
law 17724
subst 17723 113 3460 17217 17725
+ 17717 1
+ 17 128
= 17727 17728
spec 11901 112 11902
spec 17729 1 17730
subst 17719 12229 17720 17726 17731
subst 17719 17720 17713 17721 17732
= 17714 13
spec 2808 5 2809
refl 159
law 17736
subst 17734 135 17624 17735 17737
subst 17716 17635 17713 17733 17738
subst 17715 159 17713 17739 17737
+ 3460 5
+ 17139 17
= 17742 1
+ 1 135
+ 5 133
= 17745 8
refl 17744
law 17747
subst 17746 135 17624 17735 17748
+ 17139 1
= 17750 12396
spec 22 112 11943
spec 17751 5 17752
subst 17743 17744 17713 17749 17753
= 17711 42
refl 17699
law 17756
subst 17755 113 3460 17217 17757
subst 17712 17741 17713 17754 17758
subst 17712 17713 159 17740 17759
subst 17712 159 18 2532 17760
mp 17700 17710 17761
mp 114 17698 17762
intro 17763
mp 132 2532 17764
intro 17765
gen 17766
mp 162 2532 17767
intro 17768
dne 17769
intro 17770
gen 17771
gen 17772
gen 17773
mp 167 17697 17774
intro 17775
* 446 112
+ 17777 1
= 17778 146
imp 17779 89
all 17780
imp 17781 89
* 590 127
+ 17783 1
= 17784 17777
imp 17785 89
all 17786
imp 17787 89
+ 12599 4328
+ 17777 17789
= 17790 146
spec 17786 17789 2532
+ 12622 64
+ 17783 17793
= 17794 4047
= 1 11796
refl 553
law 17797
subst 17796 553 127 2532 17798
subst 7050 127 553 17799 7162
* 11796 5
+ 12622 17801
+ 17783 17802
* 11796 1
= 17803 17804
= 1 4326
refl 113
law 17807
subst 17806 113 17 2532 17808
subst 7506 17 113 17809 7514
= 17803 1
+ 12599 12736
+ 2651 17812
+ 64 17813
* 553 113
* 11796 4326
= 1 17816
= 17816 1
+ 5 446
* 17819 3460
+ 17 590
* 17821 17139
= 17822 1
+ 64 12599
+ 2651 12736
+ 17824 17825
+ 3937 12622
* 127 590
+ 2840 17828
+ 17827 17829
= 17830 1
+ 12599 17825
+ 64 17832
+ 12622 17829
+ 3937 17834
= 17835 12639
+ 12622 11872
+ 2840 13953
= 17837 17838
spec 14953 2651 14954
spec 17839 12736 17840
refl 17833
law 17842
subst 17836 17832 17813 17841 17843
+ 17827 1
= 17845 17239
spec 12756 12599 12757
spec 17846 17825 17847
subst 17831 17833 17814 17844 17848
* 5 3460
* 446 3460
+ 17850 17851
* 17 17139
* 590 17139
+ 17853 17854
= 17855 1
+ 17824 17851
+ 17827 17854
= 17858 17845
= 17854 1
+ 1671 17777
+ 2709 17783
= 17862 1
+ 2651 17777
+ 2840 17783
= 17865 11872
spec 2627 112 2628
refl 17864
law 17868
subst 17866 17777 12736 17867 17869
+ 1 17783
= 17862 17871
refl 17861
law 17873
subst 17872 1671 2651 12459 17874
subst 17863 17864 17825 17870 17875
* 590 8
+ 2709 2625
= 17877 17878
spec 4154 1 4155
spec 17879 112 17880
subst 17860 17861 17825 17876 17881
refl 17857
law 17883
subst 17859 17851 17825 17882 17884
+ 1 17854
= 17855 17886
= 17853 1
+ 59 12599
+ 69 12622
= 17890 14790
refl 17889
law 17892
subst 17891 59 64 14008 17893
spec 12010 1 12011
spec 72 112 17895
subst 17888 17889 17824 17894 17896
refl 17852
law 17898
subst 17887 17850 17824 17897 17899
subst 17856 17857 17826 17885 17900
* 17821 1
+ 70 2625
= 17902 17903
* 135 1
+ 335 59
= 17905 17906
all 17907
spec 80 5 2532
spec 17908 446 17909
spec 17904 3460 17910
subst 17823 17852 17826 17901 17911
subst 17823 17826 17814 17849 17912
* 17819 113
* 17821 4326
= 17915 17902
refl 17914
law 17917
subst 17916 113 3460 17217 17918
* 1 4326
= 17816 17920
spec 2654 5 2655
refl 17815
law 17923
subst 17921 553 17819 17922 17924
subst 17818 17914 17820 17919 17925
subst 17818 17820 17814 17913 17926
subst 17817 17815 17814 17927 17924
+ 2651 12599
+ 64 17929
+ 12736 17930
+ 2840 12622
+ 3937 17932
+ 17828 17933
= 17934 1
+ 12736 17929
+ 64 17936
+ 17828 17932
+ 3937 17938
= 17939 12639
= 17938 1
+ 12736 12599
+ 2651 17942
+ 17828 12622
+ 2840 17944
= 17945 11872
+ 17828 1
+ 1 17828
= 17947 17948
spec 15 12736 2532
spec 17949 12599 17950
refl 17943
law 17952
subst 17946 17942 17812 17951 17953
+ 17828 11872
+ 2840 17947
= 17955 17956
+ 3929 8
+ 3929 1
+ 5 17959
= 17958 17960
all 17961
spec 34 12736 2532
spec 17962 2651 17963
spec 17957 12599 17964
subst 17941 17943 17813 17954 17965
refl 17937
law 17967
subst 17940 17936 17813 17966 17968
+ 17828 12639
+ 3937 17947
= 17970 17971
spec 17962 64 17963
spec 17972 17929 17973
subst 17935 17937 17814 17969 17974
* 553 1
+ 12599 17976
+ 12736 17977
+ 17828 17802
= 17979 17947
= 17802 1
+ 64 2651
+ 12599 17982
+ 3937 2840
+ 12622 17984
= 17985 1
+ 12599 2651
+ 64 17987
+ 12622 2840
+ 3937 17989
= 17990 12639
spec 14791 2651 14792
refl 17988
law 17993
subst 17991 17987 17929 17992 17994
spec 17240 2651 17241
subst 17986 17988 17930 17995 17996
= 17802 13953
= 17801 1
* 17819 1
* 17821 5
= 18001 1
+ 59 1671
+ 69 2709
= 18004 1
+ 64 1671
+ 3937 2709
= 18007 12639
refl 18006
law 18009
subst 18008 1671 2651 12459 18010
= 18004 12463
refl 18003
law 18013
subst 18012 59 64 14008 18014
subst 18005 18006 17982 18011 18015
spec 17904 1 17910
subst 18002 18003 17982 18016 18017
= 17801 64
refl 17976
law 18020
subst 18019 553 17819 17922 18021
subst 17999 18000 17982 18018 18022
refl 17977
law 18024
subst 17998 17976 17982 18023 18025
subst 17981 17983 17930 17997 18026
refl 17978
law 18028
subst 17980 17977 17930 18027 18029
+ 1 17802
= 17803 18031
+ 17777 17977
refl 18033
law 18034
subst 18032 17777 12736 17867 18035
subst 17811 17978 17931 18030 18036
subst 17811 17931 17814 17975 18037
subst 17811 17814 17815 17928 18038
subst 17805 113 17 17810 18039
subst 17795 553 127 17800 18040
mp 17791 17792 18041
intro 18042
mp 17788 2532 18043
intro 18044
gen 18045
mp 116 2532 18046
intro 18047
dne 18048
mp 17782 2532 18049
intro 18050
gen 18051
mp 131 2532 18052
intro 18053
dne 18054
intro 18055
intro 18056
gen 18057
gen 18058
gen 18059
gen 18060
mp 158 17776 18061
intro 18062
+ 1177 1
= 18064 133
imp 18065 89
all 18066
imp 18067 89
+ 590 127
+ 18069 1
= 18070 1177
imp 18071 89
all 18072
imp 18073 89
+ 1177 8
= 18075 133
spec 18072 8 2532
+ 18069 18
= 18078 3460
+ 11796 1
= 18078 18080
= 18078 1
+ 112 446
+ 5 18083
+ 1 18084
+ 553 113
+ 11796 4326
= 1 18087
= 18087 1
+ 17819 3460
+ 17821 17139
= 18091 1
+ 1 18083
+ 5 18093
spec 32 18083 12247
+ 446 3460
+ 5 18096
+ 590 17139
+ 17 18098
= 18099 25
= 18098 1
+ 1 1177
+ 5 18069
= 18103 8
spec 2654 112 2655
refl 18102
law 18106
subst 18104 1177 18083 18105 18107
+ 597 8
+ 5 1928
= 18109 18110
all 18111
spec 34 446 2532
spec 18112 1 18113
spec 5355 112 18114
subst 18101 18102 18093 18108 18115
refl 18097
law 18117
subst 18100 18096 18093 18116 18118
+ 17821 1
+ 17 1030
= 18120 18121
spec 11901 446 11902
spec 18122 3460 18123
subst 18092 18097 18094 18119 18124
subst 18092 18094 18085 18095 18125
+ 17819 113
+ 17821 4326
= 18128 18120
refl 18127
law 18130
subst 18129 113 3460 17217 18131
+ 1 4326
= 18087 18133
refl 18086
law 18135
subst 18134 553 17819 17922 18136
subst 18089 18127 18090 18132 18137
subst 18089 18090 18085 18126 18138
subst 18088 18086 18085 18139 18136
+ 18083 13
+ 127 590
+ 18142 11952
= 18143 1
+ 1 17819
+ 112 18145
+ 5 17821
+ 127 18147
= 18148 1
+ 112 17819
+ 1 18150
+ 127 17821
+ 5 18152
= 18153 8
+ 127 25
= 18155 17728
spec 12387 5 12388
spec 18156 446 18157
refl 18151
law 18159
subst 18154 18150 18084 18158 18160
spec 12397 17819 12398
subst 18149 18151 18085 18161 18162
+ 446 13
+ 112 18164
+ 590 11952
+ 127 18166
= 18167 128
= 18166 1
+ 1 553
+ 5 11796
= 18171 8
refl 18170
law 18173
subst 18172 553 17819 17922 18174
spec 5355 5 18114
subst 18169 18170 18145 18175 18176
refl 18165
law 18178
subst 18168 18164 18145 18177 18179
+ 18142 1
+ 127 1030
= 18181 18182
+ 553 1
= 18184 12384
all 18185
spec 23 112 2532
spec 18186 446 18187
spec 18183 13 18188
subst 18144 18165 18146 18180 18189
subst 18144 18146 18085 18163 18190
+ 18083 8
+ 18142 18
= 18193 18181
refl 18192
law 18195
subst 18194 8 13 12189 18196
+ 1 18
= 18078 18198
refl 18075
law 18200
subst 18199 1177 18083 18105 18201
subst 18082 18192 18141 18197 18202
subst 18082 18141 18085 18191 18203
subst 18082 18085 18086 18140 18204
subst 18081 113 17 17810 18205
subst 18079 553 127 17800 18206
mp 18076 18077 18207
intro 18208
mp 18074 2532 18209
intro 18210
gen 18211
mp 116 2532 18212
intro 18213
dne 18214
mp 18068 2532 18215
intro 18216
gen 18217
mp 131 2532 18218
intro 18219
dne 18220
intro 18221
intro 18222
gen 18223
gen 18224
gen 18225
gen 18226
mp 145 18063 18227
intro 18228
= 12395 17
spec 16618 8 2532
+ 446 18
= 18232 1
= 18232 13
= 1 9446
subst 18235 4326 112 2532 9571
refl 112
law 18237
subst 13755 112 4326 18236 18238
+ 1 17139
+ 9446 5
= 1 18241
= 18241 1
+ 9755 5
= 18244 1
+ 5 2807
spec 32 127 12247
+ 17 553
= 18248 25
spec 12156 1 12157
refl 12396
law 18251
subst 18249 128 2807 18250 18252
+ 9755 1
+ 17 1529
= 18254 18255
spec 11901 127 11902
spec 18256 1 18257
subst 18245 12396 18246 18253 18258
subst 18245 18246 18240 18247 18259
= 18241 13
spec 12156 5 12157
refl 12688
law 18263
subst 18261 4326 17139 18262 18264
subst 18243 17750 18240 18260 18265
subst 18242 12688 18240 18266 18264
+ 127 13
+ 446 11952
= 18269 1
+ 5 9446
= 18271 8
refl 18133
law 18273
subst 18272 4326 17139 18262 18274
spec 5356 1 5357
spec 12386 5 18276
subst 18270 18133 18240 18275 18277
= 18232 1529
refl 12395
law 18280
subst 18279 8 13 12189 18281
subst 18233 18268 18240 18278 18282
subst 18233 18240 12688 18267 18283
subst 18234 4326 112 18239 18284
subst 18233 113 17 17810 18285
mp 18230 18231 18286
intro 18287
mp 16620 2532 18288
intro 18289
gen 18290
mp 116 2532 18291
intro 18292
dne 18293
mp 11478 2532 18294
intro 18295
gen 18296
mp 116 2532 18297
intro 18298
dne 18299
intro 18300
intro 18301
gen 18302
gen 18303
gen 18304
mp 126 18229 18305
intro 18306
= 14512 1
spec 106 0 2532
= 3466 1
subst 18310 5 1 2532 14516
mp 18308 18309 18311
intro 18312
intro 18313
gen 18314
gen 18315
mp 111 18307 18316
intro 18317
= 14537 193
spec 100 51 2532
= 1 6
subst 18321 193 313 14556 17542
subst 14541 313 193 18322 14539
mp 18319 18320 18323
intro 18324
gen 18325
mp 103 18318 18326
intro 18327
spec 95 1 2532
spec 3 1 2532
mp 3 18329 18330
intro 18331
gen 18332
mp 98 18328 18333
intro 18334
= 14542 1
spec 90 0 2532
mp 18336 18337 14546
intro 18338
gen 18339
mp 93 18335 18340
intro 18341
* 69 193
* 17 221
= 18343 18344
imp 84 18345
all 18346
* 59 0
* 5 6817
= 18348 18349
ind 84
* 69 0
= 18352 1
* 5 0
* 17 0
= 18355 70
= 1 18354
mul0 1
law 18358
refl 6817
law 18360
subst 18357 6817 0 18359 18361
refl 18354
law 18363
subst 18356 0 6817 18362 18364
= 1 18355
mul0 5
law 18367
subst 18366 18354 0 18368 18364
subst 2776 18354 18349 18365 18369
mul0 59
law 18371
subst 18353 0 18349 18370 18372
mp 18350 18351 18373
* 430 6
= 18375 1
+ 82 69
* 430 5
+ 18378 430
= 18379 1
+ 83 69
+ 15192 430
= 18382 1
+ 59 5
* 17 18384
+ 69 17
* 112 18386
= 18387 335
= 1 17114
mulS 5 1
law 18390
refl 221
law 18392
subst 18389 221 18384 18391 18393
refl 18385
law 18395
subst 18388 18384 221 18394 18396
= 1 18387
+ 69 1
* 112 18399
+ 15192 335
= 18400 18401
spec 12822 59 12823
spec 18402 5 18403
subst 18398 18385 18381 18404 18396
subst 18383 18385 18344 18397 18405
= 18379 14302
refl 18377
law 18408
subst 18407 82 83 2532 18409
subst 18380 18381 18344 18406 18410
mulS 69 1
law 18412
subst 18376 18377 18344 18411 18413
intro 18414
gen 18415
mp 18347 18374 18416
gen 18417
gen 18418
mp 87 18342 18419
intro 18420
+ 112 17
* 18422 5
= 18423 1
* 1 18
* 5 18422
= 18426 1
+ 2735 64
+ 12599 3937
= 18429 1
+ 70 64
+ 148 3937
+ 148 1
= 18432 18433
spec 66 1 2532
spec 65 5 18435
refl 18431
law 18437
subst 18434 64 59 18436 18438
= 18429 17193
spec 65 17 18435
refl 18428
law 18442
subst 18440 2735 70 18441 18443
subst 18430 18431 77 18439 18444
* 5 113
+ 12599 59
= 18446 18447
spec 73 17 12047
spec 18448 5 18449
subst 18427 18428 77 18445 18450
* 18422 1
* 1 18422
= 18452 18453
spec 66 18 2532
spec 18454 1 18455
subst 18424 18425 77 18451 18456
gen 18457
gen 18458
gen 18459
mp 81 18421 18460
intro 18461
* 17 17318
+ 69 220
= 18463 18464
imp 72 18465
all 18466
* 5 14542
+ 59 18354
= 18468 18469
ind 72
* 17 14512
= 18472 1
= 69 1
+ 59 0
+ 69 0
= 18476 18399
refl 18475
law 18478
subst 18477 0 18354 18369 18479
= 1 18476
add0 59
law 18482
subst 18481 18475 59 18483 18479
subst 18474 18475 18469 18480 18484
= 18472 70
refl 18468
law 18487
subst 18486 14542 1 14546 18488
subst 18473 59 18469 18485 18489
mp 18470 18471 18490
* 112 17335
= 18492 1
* 17 9
* 112 17333
= 18495 1
+ 68 17
* 112 18
+ 18498 112
= 18499 1
+ 71 17
+ 430 148
+ 18502 112
= 18503 1
+ 70 17
+ 69 18505
+ 148 112
+ 430 18507
+ 430 1
= 18508 18509
mulS 17 1
law 18511
subst 17036 220 18505 18512 17038
refl 18506
law 18514
subst 18510 18505 220 18513 18515
+ 18502 1
+ 430 18433
= 18517 18518
+ 6868 5
+ 18520 1
+ 6868 8
= 18521 18522
all 18523
spec 23 69 2532
spec 18524 70 18525
spec 18519 17 18526
subst 18504 18506 18464 18516 18527
= 18499 3460
refl 18497
law 18530
subst 18529 68 71 2532 18531
subst 18500 18501 18464 18528 18532
mulS 17 8
law 18534
subst 18496 18497 18464 18533 18535
= 18492 335
refl 18463
law 18538
subst 18537 17318 9 17338 18539
subst 18493 18494 18464 18536 18540
intro 18541
gen 18542
mp 18467 18491 18543
gen 18544
gen 18545
mp 75 18462 18546
intro 18547
= 221 16053
imp 65 18549
all 18550
= 6817 48
ind 65
= 18354 1
subst 18554 0 48 3549 18359
mp 18552 18553 18555
= 17114 1
= 18386 1
+ 64 5
= 1 8914
spec 62 1 2532
spec 61 5 18561
refl 16053
law 18563
subst 18560 16053 18559 18562 18564
= 18386 42
refl 18384
law 18567
subst 18566 59 64 2532 18568
subst 18558 18559 16053 18565 18569
subst 18557 18384 16053 18570 18391
intro 18571
gen 18572
mp 18551 18556 18573
gen 18574
mp 67 18548 18575
intro 18576
* 6 193
+ 221 193
= 18578 18579
imp 61 18580
all 18581
+ 6817 0
= 16176 18583
ind 61
= 16180 1
+ 18354 0
= 1 18587
add0 6817
law 18589
refl 18583
law 18591
subst 18588 18583 6817 18590 18592
subst 2776 6817 18583 18593 18362
subst 18586 0 18583 18594 16184
mp 18584 18585 18595
* 168 6
= 18597 1
+ 278 168
= 18599 1
+ 60 6
+ 69 5
+ 18602 168
= 18603 1
+ 60 5
s 18605
+ 18602 17
s 18607
= 18608 1
+ 18384 1
s 18610
+ 18386 5
s 18612
= 18613 1
+ 18384 193
+ 18386 6
= 18616 17567
refl 18615
law 18618
subst 18617 18384 221 18394 18619
= 1 18616
addS 18384 1
law 18622
subst 18621 18615 18611 18623 18619
subst 18614 18615 18579 18620 18624
= 18608 193
+ 18602 1
+ 18399 5
= 18627 18628
+ 523 1
+ 18509 5
= 18630 18631
all 18632
spec 29 59 2532
spec 18633 1 18634
spec 18629 5 18635
refl 18606
law 18637
subst 18626 18605 18610 18636 18638
subst 18609 18611 18579 18625 18639
addS 60 5
law 18641
subst 18604 18606 18579 18640 18642
= 18599 17571
subst 18644 58 60 2532 16301
subst 18600 18601 18579 18643 18645
mulS 6 1
law 18647
subst 18598 16299 18579 18646 18648
intro 18649
gen 18650
mp 18582 18596 18651
gen 18652
mp 63 18577 18653
intro 18654
* 51 193
= 18656 193
imp 56 18657
all 18658
* 51 0
= 18660 0
ind 56
mul0 51
law 18663
mp 18661 18662 18664
* 51 6
= 18666 1
+ 55 51
+ 244 51
= 18669 1
+ 55 0
s 18671
+ 244 0
s 18673
= 18674 1
s 55
= 245 193
refl 18676
law 18678
subst 18677 55 1 2532 18679
= 18674 193
add0 55
law 18682
refl 18672
law 18684
subst 18681 18671 55 18683 18685
subst 18675 18676 193 18680 18686
addS 55 0
law 18688
subst 18670 18672 193 18687 18689
mulS 51 1
law 18691
subst 18667 18668 193 18690 18692
intro 18693
gen 18694
mp 18659 18665 18695
mp 57 18655 18696
intro 18697
= 11994 1
+ 6817 1
+ 18354 5
= 18701 1
= 18701 13
refl 18700
law 18704
subst 18703 6817 0 18359 18705
subst 18702 2 1 18330 18706
mulS 1 0
law 18708
subst 18699 18700 1 18707 18709
gen 18710
mp 54 18698 18711
intro 18712
* 0 193
= 18714 0
imp 49 18715
all 18716
* 0 0
= 18718 0
ind 49
mul0 0
law 18721
mp 18719 18720 18722
* 0 6
= 18724 1
+ 48 0
+ 3544 0
= 18727 1
add0 48
law 18729
subst 18728 48 0 2532 18730
mulS 0 1
law 18732
subst 18725 18726 0 18731 18733
intro 18734
gen 18735
mp 18717 18723 18736
mp 50 18713 18737
intro 18738
= 113 25
imp 18740 7503
= 128 8
imp 18742 17048
all 18743
spec 40 17 2532
spec 18744 5 18745
spec 18741 1 18746
= 135 1
= 17624 1
spec 14 5 14538
subst 18749 13 8 18750 2532
subst 18748 42 8 18751 17660
mp 36 18747 18752
intro 18753
gen 18754
gen 18755
gen 18756
mp 47 18739 18757
intro 18758
+ 17 193
= 18760 17318
imp 18761 37
imp 38 18762
all 18763
= 14512 14542
imp 18765 104
ind 38
subst 18310 14542 1 14546 2532
subst 7364 14512 1 18768 17583
intro 18769
mp 18766 18767 18770
= 17619 9
inj 25 8
law 18773
+ 112 6
= 18775 1
subst 18776 17318 9 17338 2532
= 1 18775
addS 17 1
law 18779
refl 18760
law 18781
subst 18778 18760 17619 18780 18782
subst 17622 18760 9 18777 18783
mp 18772 18774 18784
mp 36 2532 18785
intro 18786
intro 18787
gen 18788
mp 18764 18771 18789
gen 18790
gen 18791
mp 41 18759 18792
intro 18793
+ 112 18
= 18795 1
+ 18422 5
= 18797 1
+ 11952 1
+ 17 112
+ 18800 1
= 18801 12666
spec 11901 17 11902
spec 18802 1 18803
= 18797 13
spec 3461 5 3462
refl 19
law 18807
subst 18805 18 11952 18806 18808
subst 18798 18799 31 18804 18809
= 1 18797
+ 18422 1
= 18812 12665
spec 12690 5 12691
spec 18813 1 18814
subst 18811 19 20 18815 18808
subst 18796 19 31 18810 18816
gen 18817
gen 18818
gen 18819
mp 35 18794 18820
intro 18821
+ 17 13
+ 135 17
= 1 18824
spec 12690 1 12691
spec 11900 5 18826
refl 26
law 18828
subst 18825 26 18823 18827 18829
= 18795 113
refl 20
law 18832
subst 18831 8 13 12189 18833
subst 18796 18823 26 18830 18834
subst 18798 20 26 18835 18815
gen 18836
gen 18837
gen 18838
mp 30 18822 18839
intro 18840
+ 18 193
+ 17 17318
= 18842 18843
imp 21 18844
all 18845
+ 8 0
+ 5 14542
= 18847 18848
ind 21
+ 18 0
= 18851 1
= 18 25
= 1 14512
refl 14542
law 18855
subst 18854 14542 1 14546 18856
refl 8
law 18858
subst 18853 1 14542 18857 18859
add0 8
law 18861
subst 18852 8 18848 18860 18862
mp 18849 18850 18863
+ 18422 6
= 18865 1
s 19
s 18797
= 18868 1
s 20
s 18795
= 18871 1
+ 17 9
+ 112 17333
= 18874 113
refl 18873
law 18876
subst 18875 9 17318 17341 18877
= 1 18874
addS 17 8
law 18880
subst 18879 18873 18870 18881 18877
subst 18872 18873 18843 18878 18882
= 18868 193
refl 18867
law 18885
subst 18884 19 20 2532 18886
subst 18869 18870 18843 18883 18887
addS 18 1
law 18889
subst 18866 18867 18843 18888 18890
intro 18891
gen 18892
mp 18846 18864 18893
gen 18894
gen 18895
mp 24 18841 18896
intro 18897
= 17318 14484
imp 14 18899
all 18900
= 14542 2
ind 14
+ 0 5
= 1 18904
refl 2
law 18906
subst 18905 2 1 18330 18907
subst 18308 1 2 18908 14546
mp 18902 18903 18909
s 13
= 1 14487
spec 11 1 2532
spec 10 5 18913
subst 18912 14484 18911 18914 14558
= 17333 193
refl 9
law 18917
subst 18916 8 13 2532 18918
subst 17334 18911 14484 18915 18919
subst 17579 9 14484 18920 17338
intro 18921
gen 18922
mp 18901 18910 18923
gen 18924
mp 16 18898 18925
intro 18926
+ 6 193
s 17318
= 18928 18929
imp 10 18930
all 18931
+ 193 0
= 18933 14543
ind 10
+ 6 0
= 18936 1
subst 17520 1 14542 18857 17542
add0 193
law 18939
subst 18937 193 14543 18938 18940
mp 18934 18935 18941
+ 168 6
= 18943 1
s 7
s 14490
= 18946 1
s 9
s 17333
= 18949 193
refl 18948
law 18951
subst 18950 9 17318 17341 18952
= 18946 193
refl 18945
law 18955
subst 18954 7 9 2532 18956
subst 18947 18948 18929 18953 18957
addS 6 1
law 18959
subst 18944 18945 18929 18958 18960
intro 18961
gen 18962
mp 18932 18942 18963
gen 18964
mp 12 18927 18965
intro 18966
+ 0 193
= 18968 193
imp 3 18969
all 18970
+ 0 0
= 18972 0
ind 3
add0 0
law 18975
mp 18973 18974 18976
+ 0 6
= 18978 1
s 2
s 18904
= 18981 193
refl 18980
law 18983
subst 18982 2 1 2532 18984
addS 0 1
law 18986
subst 18979 18980 193 18985 18987
intro 18988
gen 18989
mp 18971 18977 18990
mp 4 18967 18991"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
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
    (link Peanis.Theory.pa target part8.rest 2 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ ((n0 * n1) + n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = ((n0 * n1) + n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = ((n0 * n1) + n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = ((n0 * n1) + n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ ((n0 * n1) + n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ ((n0 * n1) + n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = ((n0 * n1) + n1)) → False)) → False) → (((Nat.succ 0) + n3) = ((n0 * n1) + n1))) → ((((∀ n6 : Nat, (((((n0 * n1) + n1) + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n4) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n4 + n6) = n3) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = ((n0 + (Nat.succ 0)) * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ ((n0 * n1) + n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = ((n0 * n1) + n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = ((n0 * n1) + n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = ((n0 * n1) + n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ ((n0 * n1) + n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ ((n0 * n1) + n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = ((n0 * n1) + n1))) → (((Nat.succ 0) + n3) = ((n0 * n1) + n1))) ∧ ((∃ n6 : Nat, ((((n0 * n1) + n1) + n6) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n4)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) = n3) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (n2 = ((n0 + (Nat.succ 0)) * n5))))))))))))) :=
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
