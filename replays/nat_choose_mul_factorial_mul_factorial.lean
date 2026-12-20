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
v n7
s 9
+ 10 1
v n6
= 11 12
imp 13 5
all 14
imp 15 5
v n4
z
= 17 18
imp 16 19
+ 12 1
= 21 9
imp 22 5
all 23
imp 24 5
v n9
v n3
+ 26 27
v n10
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
v n15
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
* 1 59
+ 64 0
= 17 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
* 49 0
s 73
+ 74 1
s 49
* 76 27
s 77
= 75 78
imp 79 5
all 80
imp 81 5
* 1 78
+ 83 73
= 17 84
imp 85 5
all 86
imp 87 5
imp 88 5
imp 82 89
imp 90 5
imp 72 91
imp 55 92
all 93
all 94
v n5
s 96
+ 97 1
v n13
s 99
* 100 0
s 101
= 98 102
imp 103 5
all 104
imp 105 5
* 1 102
+ 107 96
= 3 108
imp 109 5
all 110
imp 111 5
imp 112 5
imp 106 113
imp 114 5
imp 115 5
imp 95 116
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
v n14
= 50 128
imp 129 5
all 130
imp 131 5
imp 132 92
all 133
all 134
s 17
+ 136 1
v n12
s 138
* 139 0
s 140
= 137 141
imp 142 5
all 143
imp 144 5
* 1 141
+ 146 17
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
v n8
= 50 167
imp 168 5
all 169
imp 170 5
imp 171 92
all 172
all 173
s 27
+ 175 1
s 12
* 177 0
s 178
= 176 179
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
imp 174 193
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
* 205 167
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
= 50 29
imp 236 5
all 237
imp 238 5
imp 239 92
all 240
all 241
+ 177 1
s 167
* 244 0
s 245
= 243 246
imp 247 5
all 248
imp 249 5
* 1 246
+ 251 12
= 3 252
imp 253 5
all 254
imp 255 5
imp 256 5
imp 250 257
imp 258 5
imp 259 5
imp 242 260
imp 261 5
imp 262 5
imp 48 263
imp 264 5
imp 265 5
all 266
imp 267 5
imp 268 5
all 269
imp 270 5
+ 96 3
= 272 12
imp 25 273
+ 9 1
= 275 12
imp 276 5
all 277
imp 278 5
= 3 18
imp 279 280
imp 281 5
imp 274 282
imp 283 5
= 50 9
imp 285 5
all 286
imp 287 5
imp 288 92
all 289
all 290
* 97 0
s 292
= 137 293
imp 294 5
all 295
imp 296 5
* 1 293
+ 298 17
= 3 299
imp 300 5
all 301
imp 302 5
imp 303 5
imp 297 304
imp 305 5
imp 306 5
imp 291 307
imp 308 5
imp 309 5
imp 48 310
imp 311 5
imp 312 5
all 313
imp 314 5
imp 315 5
all 316
imp 317 5
v n11
= 50 319
imp 320 5
all 321
imp 322 5
imp 323 92
all 324
all 325
s 26
* 327 0
s 328
= 176 329
imp 330 5
all 331
imp 332 5
* 1 329
+ 334 27
= 3 335
imp 336 5
all 337
imp 338 5
imp 339 5
imp 333 340
imp 341 5
imp 342 5
imp 326 343
imp 344 5
imp 345 5
imp 48 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
* 17 27
* 355 0
= 356 1
imp 354 357
imp 318 358
imp 284 359
imp 271 360
imp 235 361
all 362
all 363
all 364
all 365
all 366
imp 8 367
all 368
all 369"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 8 5
bot
imp 81 82
all 83
imp 84 82
all 85
= 2 5
imp 87 82
all 88
imp 89 82
all 90
= 8 6
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
+ 120 17
+ 126 1
+ 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
* 120 17
+ 139 1
* 105 5
= 140 141
imp 142 82
all 143
imp 144 82
imp 101 145
imp 125 146
all 147
all 148
all 149
all 150
s 17
+ 152 1
= 153 6
imp 154 82
all 155
imp 156 82
imp 101 157
all 158
all 159
= 7 5
imp 161 82
all 162
imp 163 82
imp 164 82
all 165
= 1 0
imp 167 82
s 1
= 5 169
imp 170 82
all 171
imp 172 82
imp 168 173
all 174
imp 101 82
= 8 17
imp 177 82
all 178
imp 179 82
imp 176 180
all 181
all 182
imp 97 82
= 153 5
imp 185 82
all 186
imp 187 82
imp 184 188
imp 101 189
all 190
all 191
imp 180 97
imp 101 193
all 194
all 195
= 7 17
imp 197 82
all 198
imp 199 82
imp 176 200
all 201
all 202
s 120
+ 204 1
v n5
s 206
= 205 207
imp 208 82
all 209
imp 210 82
* 204 5
+ 212 105
= 213 206
* 204 1
+ 215 17
= 216 206
imp 217 180
imp 214 218
imp 211 219
all 220
all 221
all 222
all 223
all 224
all 225
s 105
= 153 227
imp 228 82
all 229
imp 230 82
* 227 1
+ 232 17
= 233 120
imp 234 82
all 235
imp 236 82
imp 237 82
imp 231 238
imp 239 82
= 7 227
imp 241 82
all 242
imp 243 82
+ 232 5
= 245 120
imp 246 82
all 247
imp 248 82
imp 249 82
imp 244 250
imp 251 82
imp 252 97
imp 240 253
all 254
all 255
all 256
all 257
* 152 105
s 259
= 7 260
imp 261 82
all 262
imp 263 82
* 1 260
+ 265 5
= 120 266
imp 267 82
all 268
imp 269 82
imp 270 82
imp 264 271
imp 272 82
* 260 1
+ 274 5
= 275 120
imp 276 82
all 277
imp 278 82
imp 279 82
imp 264 280
imp 281 82
imp 273 282
all 283
all 284
all 285
all 286
* 227 120
s 288
= 153 289
imp 290 82
all 291
imp 292 82
* 1 289
+ 294 17
= 206 295
imp 296 82
all 297
imp 298 82
imp 299 82
imp 293 300
imp 301 82
= 7 289
imp 303 82
all 304
imp 305 82
+ 294 5
= 206 307
imp 308 82
all 309
imp 310 82
imp 311 82
imp 306 312
imp 313 82
imp 314 97
imp 302 315
all 316
all 317
all 318
all 319
all 320
s 0
s 322
+ 323 1
* 322 5
s 325
= 324 326
imp 327 82
all 328
imp 329 82
* 1 326
+ 331 322
= 17 332
imp 333 82
all 334
imp 335 82
imp 336 82
imp 330 337
imp 338 82
= 153 0
imp 340 82
all 341
imp 342 82
* 152 5
s 344
+ 345 1
s 152
* 347 105
s 348
= 346 349
imp 350 82
all 351
imp 352 82
* 1 349
+ 354 344
= 120 355
imp 356 82
all 357
imp 358 82
imp 359 82
imp 353 360
imp 361 82
imp 273 362
imp 343 363
all 364
all 365
+ 227 1
= 367 326
imp 368 82
all 369
imp 370 82
+ 331 105
= 17 372
imp 373 82
all 374
imp 375 82
imp 376 82
imp 371 377
imp 378 82
imp 379 82
imp 366 380
imp 381 82
imp 382 82
imp 339 383
imp 384 82
imp 385 82
all 386
imp 387 82
imp 388 82
all 389
imp 390 82
= 1 322
imp 391 392
all 393
+ 322 1
= 395 6
imp 396 82
all 397
imp 398 82
all 399
= 245 17
imp 401 82
all 402
imp 403 82
imp 404 82
imp 244 405
imp 406 82
imp 407 82
all 408
imp 409 82
all 410
all 411
imp 282 273
all 413
all 414
all 415
all 416
imp 273 82
all 418
imp 419 82
all 420
all 421
all 422
v n6
s 424
= 153 425
imp 426 82
all 427
imp 428 82
imp 429 363
all 430
all 431
s 204
* 433 5
s 434
= 367 435
imp 436 82
all 437
imp 438 82
* 1 435
+ 440 105
= 17 441
imp 442 82
all 443
imp 444 82
imp 445 82
imp 439 446
imp 447 82
imp 448 82
imp 432 449
imp 450 82
imp 451 82
imp 339 452
imp 453 82
imp 454 82
all 455
imp 456 82
imp 457 82
all 458
imp 459 82
v n7
= 153 461
imp 462 82
all 463
imp 464 82
imp 465 363
all 466
all 467
* 207 5
s 469
= 367 470
imp 471 82
all 472
imp 473 82
* 1 470
+ 475 105
= 17 476
imp 477 82
all 478
imp 479 82
imp 480 82
imp 474 481
imp 482 82
imp 483 82
imp 468 484
imp 485 82
imp 486 82
imp 339 487
imp 488 82
imp 489 82
all 490
imp 491 82
imp 492 82
all 493
imp 494 82
* 152 1
= 5 496
imp 497 82
imp 495 498
imp 499 82
imp 500 82
all 501
imp 502 82
imp 460 503
all 504
all 505
= 205 470
imp 507 82
all 508
imp 509 82
+ 475 120
= 17 511
imp 512 82
all 513
imp 514 82
imp 515 82
imp 510 516
imp 517 82
imp 518 82
imp 468 519
imp 520 82
imp 521 82
imp 339 522
imp 523 82
imp 524 82
all 525
imp 526 82
imp 527 82
all 528
imp 529 82
imp 495 97
imp 530 531
all 532
all 533
all 534
s 461
+ 536 1
= 537 424
imp 538 82
all 539
imp 540 82
= 120 0
imp 541 542
+ 424 1
= 544 461
imp 545 82
all 546
imp 547 82
v n9
+ 549 105
v n10
= 550 551
v n15
= 153 553
imp 554 82
all 555
imp 556 82
imp 557 363
all 558
all 559
+ 207 1
v n13
s 562
* 563 5
s 564
= 561 565
imp 566 82
all 567
imp 568 82
* 1 565
+ 570 206
= 17 571
imp 572 82
all 573
imp 574 82
imp 575 82
imp 569 576
imp 577 82
imp 578 82
imp 560 579
imp 580 82
imp 581 82
imp 339 582
imp 583 82
imp 584 82
all 585
imp 586 82
imp 587 82
all 588
imp 589 82
v n14
= 153 591
imp 592 82
all 593
imp 594 82
imp 595 363
all 596
all 597
v n12
s 599
* 600 5
s 601
= 205 602
imp 603 82
all 604
imp 605 82
* 1 602
+ 607 120
= 17 608
imp 609 82
all 610
imp 611 82
imp 612 82
imp 606 613
imp 614 82
imp 615 82
imp 598 616
imp 617 82
imp 618 82
imp 339 619
imp 620 82
imp 621 82
all 622
imp 623 82
imp 624 82
all 625
imp 626 82
v n8
= 153 628
imp 629 82
all 630
imp 631 82
imp 632 363
all 633
all 634
* 425 5
s 636
= 367 637
imp 638 82
all 639
imp 640 82
* 1 637
+ 642 105
= 17 643
imp 644 82
all 645
imp 646 82
imp 647 82
imp 641 648
imp 649 82
imp 650 82
imp 635 651
imp 652 82
imp 653 82
imp 339 654
imp 655 82
imp 656 82
all 657
imp 658 82
imp 659 82
all 660
imp 661 82
* 52 628
= 663 17
imp 664 82
imp 662 665
imp 666 82
imp 667 82
imp 627 668
imp 669 82
imp 670 82
imp 590 671
imp 672 82
imp 673 82
imp 552 674
imp 675 82
imp 676 82
all 677
imp 678 82
imp 679 82
all 680
imp 681 82
imp 682 82
all 683
imp 684 82
imp 685 82
all 686
imp 687 82
imp 548 688
imp 689 82
imp 543 690
imp 691 82
+ 206 105
= 693 424
v n11
= 153 695
imp 696 82
all 697
imp 698 82
imp 699 363
all 700
all 701
s 549
* 703 5
s 704
= 561 705
imp 706 82
all 707
imp 708 82
* 1 705
+ 710 206
= 17 711
imp 712 82
all 713
imp 714 82
imp 715 82
imp 709 716
imp 717 82
imp 718 82
imp 702 719
imp 720 82
imp 721 82
imp 339 722
imp 723 82
imp 724 82
all 725
imp 726 82
imp 727 82
all 728
imp 729 82
= 153 551
imp 731 82
all 732
imp 733 82
imp 734 363
all 735
all 736
s 628
* 738 5
s 739
= 205 740
imp 741 82
all 742
imp 743 82
* 1 740
+ 745 120
= 17 746
imp 747 82
all 748
imp 749 82
imp 750 82
imp 744 751
imp 752 82
imp 753 82
imp 737 754
imp 755 82
imp 756 82
imp 339 757
imp 758 82
imp 759 82
all 760
imp 761 82
imp 762 82
all 763
imp 764 82
* 52 120
= 766 17
imp 662 767
imp 765 768
imp 730 769
imp 694 770
imp 692 771
all 772
all 773
all 774
all 775
all 776
all 777
all 778
* 206 120
* 780 17
= 781 1
* 141 120
+ 425 1
= 784 740
imp 785 82
all 786
imp 787 82
+ 745 424
= 17 789
imp 790 82
all 791
imp 792 82
imp 793 82
imp 788 794
imp 795 82
imp 796 82
imp 737 797
imp 798 82
imp 799 82
imp 339 800
imp 801 82
imp 802 82
all 803
imp 804 82
imp 805 82
all 806
imp 807 82
= 367 705
imp 809 82
all 810
imp 811 82
+ 710 105
= 17 813
imp 814 82
all 815
imp 816 82
imp 817 82
imp 812 818
imp 819 82
imp 820 82
imp 702 821
imp 822 82
imp 823 82
imp 339 824
imp 825 82
imp 826 82
all 827
imp 828 82
imp 829 82
all 830
imp 831 82
+ 206 17
= 833 424
+ 738 1
= 835 461
imp 836 82
all 837
imp 838 82
= 206 0
imp 839 840
+ 461 1
= 842 628
imp 843 82
all 844
imp 845 82
+ 551 105
= 847 695
v n16
= 153 849
imp 850 82
all 851
imp 852 82
imp 853 363
all 854
all 855
s 591
* 857 5
s 858
= 561 859
imp 860 82
all 861
imp 862 82
* 1 859
+ 864 206
= 17 865
imp 866 82
all 867
imp 868 82
imp 869 82
imp 863 870
imp 871 82
imp 872 82
imp 856 873
imp 874 82
imp 875 82
imp 339 876
imp 877 82
imp 878 82
all 879
imp 880 82
imp 881 82
all 882
imp 883 82
= 205 565
imp 885 82
all 886
imp 887 82
+ 570 120
= 17 889
imp 890 82
all 891
imp 892 82
imp 893 82
imp 888 894
imp 895 82
imp 896 82
imp 560 897
imp 898 82
imp 899 82
imp 339 900
imp 901 82
imp 902 82
all 903
imp 904 82
imp 905 82
all 906
imp 907 82
* 52 549
= 909 17
imp 910 82
imp 662 911
imp 912 82
imp 913 82
imp 908 914
imp 915 82
imp 916 82
imp 884 917
imp 918 82
imp 919 82
imp 848 920
imp 921 82
imp 922 82
all 923
imp 924 82
imp 925 82
all 926
imp 927 82
imp 928 82
all 929
imp 930 82
imp 931 82
all 932
imp 933 82
imp 846 934
imp 935 82
imp 841 936
imp 937 82
+ 424 105
= 939 461
= 153 599
imp 941 82
all 942
imp 943 82
imp 944 363
all 945
all 946
s 551
* 948 5
s 949
= 205 950
imp 951 82
all 952
imp 953 82
* 1 950
+ 955 120
= 17 956
imp 957 82
all 958
imp 959 82
imp 960 82
imp 954 961
imp 962 82
imp 963 82
imp 947 964
imp 965 82
imp 966 82
imp 339 967
imp 968 82
imp 969 82
all 970
imp 971 82
imp 972 82
all 973
imp 974 82
= 537 705
imp 976 82
all 977
imp 978 82
+ 710 461
= 17 980
imp 981 82
all 982
imp 983 82
imp 984 82
imp 979 985
imp 986 82
imp 987 82
imp 702 988
imp 989 82
imp 990 82
imp 339 991
imp 992 82
imp 993 82
all 994
imp 995 82
imp 996 82
all 997
imp 998 82
* 120 1
* 1000 206
= 1001 5
imp 662 1002
imp 999 1003
imp 975 1004
imp 940 1005
imp 938 1006
+ 703 1
= 1008 628
imp 1009 82
all 1010
imp 1011 82
= 424 0
imp 1012 1013
+ 628 1
= 1015 549
imp 1016 82
all 1017
imp 1018 82
+ 695 105
= 1020 599
v n17
= 153 1022
imp 1023 82
all 1024
imp 1025 82
imp 1026 363
all 1027
all 1028
s 553
* 1030 5
s 1031
= 561 1032
imp 1033 82
all 1034
imp 1035 82
* 1 1032
+ 1037 206
= 17 1038
imp 1039 82
all 1040
imp 1041 82
imp 1042 82
imp 1036 1043
imp 1044 82
imp 1045 82
imp 1029 1046
imp 1047 82
imp 1048 82
imp 339 1049
imp 1050 82
imp 1051 82
all 1052
imp 1053 82
imp 1054 82
all 1055
imp 1056 82
= 205 859
imp 1058 82
all 1059
imp 1060 82
+ 864 120
= 17 1062
imp 1063 82
all 1064
imp 1065 82
imp 1066 82
imp 1061 1067
imp 1068 82
imp 1069 82
imp 856 1070
imp 1071 82
imp 1072 82
imp 339 1073
imp 1074 82
imp 1075 82
all 1076
imp 1077 82
imp 1078 82
all 1079
imp 1080 82
* 52 551
= 1082 17
imp 1083 82
imp 662 1084
imp 1085 82
imp 1086 82
imp 1081 1087
imp 1088 82
imp 1089 82
imp 1057 1090
imp 1091 82
imp 1092 82
imp 1021 1093
imp 1094 82
imp 1095 82
all 1096
imp 1097 82
imp 1098 82
all 1099
imp 1100 82
imp 1101 82
all 1102
imp 1103 82
imp 1104 82
all 1105
imp 1106 82
imp 1019 1107
imp 1108 82
imp 1014 1109
imp 1110 82
+ 461 120
= 1112 628
= 153 562
imp 1114 82
all 1115
imp 1116 82
imp 1117 363
all 1118
all 1119
s 695
* 1121 5
s 1122
= 561 1123
imp 1124 82
all 1125
imp 1126 82
* 1 1123
+ 1128 206
= 17 1129
imp 1130 82
all 1131
imp 1132 82
imp 1133 82
imp 1127 1134
imp 1135 82
imp 1136 82
imp 1120 1137
imp 1138 82
imp 1139 82
imp 339 1140
imp 1141 82
imp 1142 82
all 1143
imp 1144 82
imp 1145 82
all 1146
imp 1147 82
= 153 549
imp 1149 82
all 1150
imp 1151 82
imp 1152 363
all 1153
all 1154
* 536 5
s 1156
= 367 1157
imp 1158 82
all 1159
imp 1160 82
* 1 1157
+ 1162 105
= 17 1163
imp 1164 82
all 1165
imp 1166 82
imp 1167 82
imp 1161 1168
imp 1169 82
imp 1170 82
imp 1155 1171
imp 1172 82
imp 1173 82
imp 339 1174
imp 1175 82
imp 1176 82
all 1177
imp 1178 82
imp 1179 82
all 1180
imp 1181 82
* 52 424
= 1183 17
imp 1182 1184
imp 975 1185
imp 1148 1186
imp 1113 1187
imp 1111 1188
all 1189
+ 948 1
= 1191 549
imp 1192 82
all 1193
imp 1194 82
= 461 0
imp 1195 1196
+ 549 1
= 1198 551
imp 1199 82
all 1200
imp 1201 82
+ 599 105
= 1203 562
v n18
= 153 1205
imp 1206 82
all 1207
imp 1208 82
imp 1209 363
all 1210
all 1211
s 849
* 1213 5
s 1214
= 561 1215
imp 1216 82
all 1217
imp 1218 82
* 1 1215
+ 1220 206
= 17 1221
imp 1222 82
all 1223
imp 1224 82
imp 1225 82
imp 1219 1226
imp 1227 82
imp 1228 82
imp 1212 1229
imp 1230 82
imp 1231 82
imp 339 1232
imp 1233 82
imp 1234 82
all 1235
imp 1236 82
imp 1237 82
all 1238
imp 1239 82
= 205 1032
imp 1241 82
all 1242
imp 1243 82
+ 1037 120
= 17 1245
imp 1246 82
all 1247
imp 1248 82
imp 1249 82
imp 1244 1250
imp 1251 82
imp 1252 82
imp 1029 1253
imp 1254 82
imp 1255 82
imp 339 1256
imp 1257 82
imp 1258 82
all 1259
imp 1260 82
imp 1261 82
all 1262
imp 1263 82
* 52 695
= 1265 17
imp 1266 82
imp 662 1267
imp 1268 82
imp 1269 82
imp 1264 1270
imp 1271 82
imp 1272 82
imp 1240 1273
imp 1274 82
imp 1275 82
imp 1204 1276
imp 1277 82
imp 1278 82
all 1279
imp 1280 82
imp 1281 82
all 1282
imp 1283 82
imp 1284 82
all 1285
imp 1286 82
imp 1287 82
all 1288
imp 1289 82
imp 1202 1290
imp 1291 82
imp 1197 1292
imp 1293 82
+ 628 206
= 1295 549
= 561 602
imp 1297 82
all 1298
imp 1299 82
+ 607 206
= 17 1301
imp 1302 82
all 1303
imp 1304 82
imp 1305 82
imp 1300 1306
imp 1307 82
imp 1308 82
imp 598 1309
imp 1310 82
imp 1311 82
imp 339 1312
imp 1313 82
imp 1314 82
all 1315
imp 1316 82
imp 1317 82
all 1318
imp 1319 82
= 205 1123
imp 1321 82
all 1322
imp 1323 82
+ 1128 120
= 17 1325
imp 1326 82
all 1327
imp 1328 82
imp 1329 82
imp 1324 1330
imp 1331 82
imp 1332 82
imp 1120 1333
imp 1334 82
imp 1335 82
imp 339 1336
imp 1337 82
imp 1338 82
all 1339
imp 1340 82
imp 1341 82
all 1342
imp 1343 82
= 367 740
imp 1345 82
all 1346
imp 1347 82
+ 745 105
= 17 1349
imp 1350 82
all 1351
imp 1352 82
imp 1353 82
imp 1348 1354
imp 1355 82
imp 1356 82
imp 737 1357
imp 1358 82
imp 1359 82
imp 339 1360
imp 1361 82
imp 1362 82
all 1363
imp 1364 82
imp 1365 82
all 1366
imp 1367 82
* 52 461
= 1369 17
imp 1368 1370
imp 1344 1371
imp 1320 1372
imp 1296 1373
imp 1294 1374
all 1375
all 1376
+ 1121 1
= 1378 551
imp 1379 82
all 1380
imp 1381 82
= 628 0
imp 1382 1383
+ 551 1
= 1385 695
imp 1386 82
all 1387
imp 1388 82
+ 562 105
= 1390 591
v n19
= 153 1392
imp 1393 82
all 1394
imp 1395 82
imp 1396 363
all 1397
all 1398
s 1022
* 1400 5
s 1401
= 561 1402
imp 1403 82
all 1404
imp 1405 82
* 1 1402
+ 1407 206
= 17 1408
imp 1409 82
all 1410
imp 1411 82
imp 1412 82
imp 1406 1413
imp 1414 82
imp 1415 82
imp 1399 1416
imp 1417 82
imp 1418 82
imp 339 1419
imp 1420 82
imp 1421 82
all 1422
imp 1423 82
imp 1424 82
all 1425
imp 1426 82
= 205 1215
imp 1428 82
all 1429
imp 1430 82
+ 1220 120
= 17 1432
imp 1433 82
all 1434
imp 1435 82
imp 1436 82
imp 1431 1437
imp 1438 82
imp 1439 82
imp 1212 1440
imp 1441 82
imp 1442 82
imp 339 1443
imp 1444 82
imp 1445 82
all 1446
imp 1447 82
imp 1448 82
all 1449
imp 1450 82
* 52 599
= 1452 17
imp 1453 82
imp 662 1454
imp 1455 82
imp 1456 82
imp 1451 1457
imp 1458 82
imp 1459 82
imp 1427 1460
imp 1461 82
imp 1462 82
imp 1391 1463
imp 1464 82
imp 1465 82
all 1466
imp 1467 82
imp 1468 82
all 1469
imp 1470 82
imp 1471 82
all 1472
imp 1473 82
imp 1474 82
all 1475
imp 1476 82
imp 1389 1477
imp 1478 82
imp 1384 1479
imp 1480 82
imp 662 664
imp 627 1482
imp 590 1483
imp 552 1484
imp 1481 1485
all 1486
all 1487
all 1488
+ 600 1
= 1490 695
imp 1491 82
all 1492
imp 1493 82
imp 1494 542
+ 695 1
= 1496 599
imp 1497 82
all 1498
imp 1499 82
+ 591 105
= 1501 553
v n20
= 153 1503
imp 1504 82
all 1505
imp 1506 82
imp 1507 363
all 1508
all 1509
s 1205
* 1511 5
s 1512
= 561 1513
imp 1514 82
all 1515
imp 1516 82
* 1 1513
+ 1518 206
= 17 1519
imp 1520 82
all 1521
imp 1522 82
imp 1523 82
imp 1517 1524
imp 1525 82
imp 1526 82
imp 1510 1527
imp 1528 82
imp 1529 82
imp 339 1530
imp 1531 82
imp 1532 82
all 1533
imp 1534 82
imp 1535 82
all 1536
imp 1537 82
= 205 1402
imp 1539 82
all 1540
imp 1541 82
+ 1407 120
= 17 1543
imp 1544 82
all 1545
imp 1546 82
imp 1547 82
imp 1542 1548
imp 1549 82
imp 1550 82
imp 1399 1551
imp 1552 82
imp 1553 82
imp 339 1554
imp 1555 82
imp 1556 82
all 1557
imp 1558 82
imp 1559 82
all 1560
imp 1561 82
imp 1562 668
imp 1563 82
imp 1564 82
imp 1538 1565
imp 1566 82
imp 1567 82
imp 1502 1568
imp 1569 82
imp 1570 82
all 1571
imp 1572 82
imp 1573 82
all 1574
imp 1575 82
imp 1576 82
all 1577
imp 1578 82
imp 1579 82
all 1580
imp 1581 82
imp 1500 1582
imp 1583 82
imp 1495 1584
imp 1585 82
imp 908 768
imp 884 1587
imp 848 1588
imp 1586 1589
all 1590
all 1591
all 1592
all 1593
+ 563 1
= 1595 424
imp 1596 82
all 1597
imp 1598 82
imp 1599 542
= 544 562
imp 1601 82
all 1602
imp 1603 82
= 550 849
v n21
= 153 1606
imp 1607 82
all 1608
imp 1609 82
imp 1610 363
all 1611
all 1612
s 1392
* 1614 5
s 1615
= 561 1616
imp 1617 82
all 1618
imp 1619 82
* 1 1616
+ 1621 206
= 17 1622
imp 1623 82
all 1624
imp 1625 82
imp 1626 82
imp 1620 1627
imp 1628 82
imp 1629 82
imp 1613 1630
imp 1631 82
imp 1632 82
imp 339 1633
imp 1634 82
imp 1635 82
all 1636
imp 1637 82
imp 1638 82
all 1639
imp 1640 82
imp 1641 671
imp 1642 82
imp 1643 82
imp 1605 1644
imp 1645 82
imp 1646 82
all 1647
imp 1648 82
imp 1649 82
all 1650
imp 1651 82
imp 1652 82
all 1653
imp 1654 82
imp 1655 82
all 1656
imp 1657 82
imp 1604 1658
imp 1659 82
imp 1600 1660
imp 1661 82
= 693 599
imp 1057 769
imp 1663 1664
imp 1662 1665
all 1666
all 1667
all 1668
all 1669
all 1670
hyp
spec 778 424 1672
spec 1671 206 1673
spec 1594 120 1674
spec 1489 17 1675
spec 1377 1 1676
spec 1190 105 1677
spec 1007 5 1678
mp 692 1679 1672
imp 548 834
= 842 424
imp 1682 82
all 1683
imp 1684 82
= 17 0
imp 1685 1686
imp 1687 82
imp 1681 1688
mp 1681 1672 1672
intro 1690
intro 1691
mp 1689 1672 1692
intro 1693
dne 1694
mp 548 1695 1672
mp 834 1680 1696
mp 832 1697 1672
mp 808 1698 1672
mp 530 1699 1672
* 105 120
* 5 1701
* 139 206
= 1 1703
= 1703 1
* 5 105
* 1706 120
* 17 120
* 1708 1
* 17 1000
= 1709 1710
* 141 1
* 105 52
= 1712 1713
all 1714
spec 79 5 1672
spec 1715 105 1716
spec 1711 120 1717
* 1 206
= 1703 1719
* 1 120
= 1000 1721
spec 59 105 1672
spec 1722 5 1723
refl 783
law 1725
subst 1720 141 1706 1724 1726
subst 1705 1707 1702 1718 1727
subst 1704 783 1702 1728 1726
* 1701 5
* 120 206
* 1731 17
= 1732 1
* 5 120
* 105 1734
* 17 206
* 120 1736
= 1737 1
* 139 1
* 120 63
= 1739 1740
* 206 5
* 1742 1
* 206 52
= 1743 1744
all 1745
spec 79 105 1672
spec 1746 5 1747
spec 1741 120 1748
subst 1704 783 1735 1749 1726
subst 1738 783 1707 1727 1750
subst 1738 1707 1702 1718 1751
* 120 5
* 105 1753
* 206 17
* 120 1755
= 1756 1000
* 206 1
= 1758 1719
spec 59 120 1672
spec 1759 5 1760
refl 1754
law 1762
subst 1757 1753 1734 1761 1763
* 1731 1
* 120 1758
= 1765 1766
spec 1746 120 1747
spec 1767 5 1768
subst 1733 1754 1735 1764 1769
subst 1733 1735 1702 1752 1770
* 1 17
= 781 1772
* 120 105
spec 1759 105 1760
* 1774 5
refl 1776
law 1777
subst 1773 1774 1701 1775 1778
subst 782 1730 1702 1771 1779
subst 782 1702 783 1729 1780
subst 782 783 1 1700 1781
intro 1782
intro 1783
intro 1784
intro 1785
intro 1786
gen 1787
gen 1788
gen 1789
gen 1790
gen 1791
intro 1792
gen 1793
gen 1794
intro 1795
mp 689 1672 1672
intro 1797
intro 1798
mp 691 1672 1799
intro 1800
dne 1801
spec 546 105 1672
mp 694 1803 1672
intro 1804
mp 548 1802 1805
* 62 206
= 1807 105
* 105 17
* 1809 424
= 1810 120
* 1774 461
= 1812 206
* 780 628
= 1814 424
* 424 206
* 1816 549
= 1817 1
= 1 461
= 1008 565
imp 1820 82
all 1821
imp 1822 82
+ 570 549
= 17 1824
imp 1825 82
all 1826
imp 1827 82
imp 1828 82
imp 1823 1829
imp 1830 82
imp 1831 82
imp 560 1832
imp 1833 82
imp 1834 82
imp 339 1835
imp 1836 82
imp 1837 82
all 1838
imp 1839 82
imp 1840 82
all 1841
imp 1842 82
= 1191 859
imp 1844 82
all 1845
imp 1846 82
+ 864 551
= 17 1848
imp 1849 82
all 1850
imp 1851 82
imp 1852 82
imp 1847 1853
imp 1854 82
imp 1855 82
imp 856 1856
imp 1857 82
imp 1858 82
imp 339 1859
imp 1860 82
imp 1861 82
all 1862
imp 1863 82
imp 1864 82
all 1865
imp 1866 82
= 367 859
imp 1868 82
all 1869
imp 1870 82
+ 864 105
= 17 1872
imp 1873 82
all 1874
imp 1875 82
imp 1876 82
imp 1871 1877
imp 1878 82
imp 1879 82
imp 856 1880
imp 1881 82
imp 1882 82
imp 339 1883
imp 1884 82
imp 1885 82
all 1886
imp 1887 82
imp 1888 82
all 1889
imp 1890 82
= 461 1
imp 1891 1892
imp 1867 1893
= 367 1032
imp 1895 82
all 1896
imp 1897 82
+ 1037 105
= 17 1899
imp 1900 82
all 1901
imp 1902 82
imp 1903 82
imp 1898 1904
imp 1905 82
imp 1906 82
imp 1029 1907
imp 1908 82
imp 1909 82
imp 339 1910
imp 1911 82
imp 1912 82
all 1913
imp 1914 82
imp 1915 82
all 1916
imp 1917 82
imp 1918 97
imp 1264 1919
all 1920
spec 534 551 1672
spec 1921 424 1922
spec 1894 17 1923
mp 1843 1924 1672
mp 590 1925 1672
refl 424
law 1927
subst 1819 424 17 1926 1928
* 1719 549
= 1930 105
= 1 424
= 835 602
imp 1933 82
all 1934
imp 1935 82
+ 607 628
= 17 1937
imp 1938 82
all 1939
imp 1940 82
imp 1941 82
imp 1936 1942
imp 1943 82
imp 1944 82
imp 598 1945
imp 1946 82
imp 1947 82
imp 339 1948
imp 1949 82
imp 1950 82
all 1951
imp 1952 82
imp 1953 82
all 1954
imp 1955 82
= 367 565
imp 1957 82
all 1958
imp 1959 82
+ 570 105
= 17 1961
imp 1962 82
all 1963
imp 1964 82
imp 1965 82
imp 1960 1966
imp 1967 82
imp 1968 82
imp 560 1969
imp 1970 82
imp 1971 82
imp 339 1972
imp 1973 82
imp 1974 82
all 1975
imp 1976 82
imp 1977 82
all 1978
imp 1979 82
= 424 1
imp 1980 1981
imp 1843 1982
imp 1891 97
imp 1081 1984
all 1985
spec 534 549 1672
spec 1986 206 1987
spec 1983 5 1988
mp 1956 1989 1672
mp 627 1990 1672
refl 206
law 1992
subst 1932 206 5 1991 1993
* 63 549
= 1995 105
= 1 206
= 367 950
imp 1998 82
all 1999
imp 2000 82
+ 955 105
= 17 2002
imp 2003 82
all 2004
imp 2005 82
imp 2006 82
imp 2001 2007
imp 2008 82
imp 2009 82
imp 947 2010
imp 2011 82
imp 2012 82
imp 339 2013
imp 2014 82
imp 2015 82
all 2016
imp 2017 82
imp 2018 82
all 2019
imp 2020 82
= 537 950
imp 2022 82
all 2023
imp 2024 82
+ 955 461
= 17 2026
imp 2027 82
all 2028
imp 2029 82
imp 2030 82
imp 2025 2031
imp 2032 82
imp 2033 82
imp 947 2034
imp 2035 82
imp 2036 82
imp 339 2037
imp 2038 82
imp 2039 82
all 2040
imp 2041 82
imp 2042 82
all 2043
imp 2044 82
= 835 1123
imp 2046 82
all 2047
imp 2048 82
+ 1128 628
= 17 2050
imp 2051 82
all 2052
imp 2053 82
imp 2054 82
imp 2049 2055
imp 2056 82
imp 2057 82
imp 1120 2058
imp 2059 82
imp 2060 82
imp 339 2061
imp 2062 82
imp 2063 82
all 2064
imp 2065 82
imp 2066 82
all 2067
imp 2068 82
= 367 1123
imp 2070 82
all 2071
imp 2072 82
+ 1128 105
= 17 2074
imp 2075 82
all 2076
imp 2077 82
imp 2078 82
imp 2073 2079
imp 2080 82
imp 2081 82
imp 1120 2082
imp 2083 82
imp 2084 82
imp 339 2085
imp 2086 82
imp 2087 82
all 2088
imp 2089 82
imp 2090 82
all 2091
imp 2092 82
= 206 1
imp 2093 2094
imp 2069 2095
= 367 602
imp 2097 82
all 2098
imp 2099 82
+ 607 105
= 17 2101
imp 2102 82
all 2103
imp 2104 82
imp 2105 82
imp 2100 2106
imp 2107 82
imp 2108 82
imp 598 2109
imp 2110 82
imp 2111 82
imp 339 2112
imp 2113 82
imp 2114 82
all 2115
imp 2116 82
imp 2117 82
all 2118
imp 2119 82
imp 2120 97
imp 627 2121
all 2122
spec 534 461 1672
spec 2123 120 2124
spec 2096 1 2125
mp 2045 2126 1672
= 153 206
imp 2128 82
all 2129
imp 2130 82
imp 2131 363
all 2132
all 2133
* 227 5
s 2135
= 205 2136
imp 2137 82
all 2138
imp 2139 82
* 1 2136
+ 2141 120
= 17 2142
imp 2143 82
all 2144
imp 2145 82
imp 2146 82
imp 2140 2147
imp 2148 82
imp 2149 82
imp 2134 2150
imp 2151 82
imp 2152 82
imp 339 2153
imp 2154 82
imp 2155 82
all 2156
imp 2157 82
imp 2158 82
all 2159
imp 2160 82
+ 549 461
= 550 2162
+ 1 120
+ 1 628
= 2164 2165
= 120 628
imp 2166 2167
+ 1 206
= 2169 13
= 206 5
imp 2170 2171
all 2172
spec 46 105 1672
spec 2173 461 2174
spec 2168 549 2175
+ 551 120
= 2177 1
+ 551 628
= 1 2179
refl 2162
law 2181
subst 2180 2162 551 1672 2182
subst 2178 551 2162 2183 1672
mp 2163 2176 2184
subst 2161 105 461 2185 1672
mp 2021 2127 2186
refl 120
law 2188
subst 1997 120 1 2187 2189
subst 1996 1 120 2190 1672
subst 1931 5 206 1994 2191
subst 1818 17 424 1929 2192
intro 2193
mp 664 1672 1672
intro 2195
intro 2196
mp 666 1672 2197
intro 2198
dne 2199
mp 664 2194 2200
intro 2201
mp 662 1672 1672
intro 2203
intro 2204
mp 666 1672 2205
intro 2206
dne 2207
mp 662 2202 2208
intro 2209
mp 667 1672 1672
intro 2211
intro 2212
mp 669 1672 2213
intro 2214
dne 2215
mp 667 2210 2216
intro 2217
mp 627 1672 1672
intro 2219
intro 2220
mp 669 1672 2221
intro 2222
dne 2223
mp 627 2218 2224
intro 2225
mp 670 1672 1672
intro 2227
intro 2228
mp 672 1672 2229
intro 2230
dne 2231
mp 670 2226 2232
intro 2233
mp 590 1672 1672
intro 2235
intro 2236
mp 672 1672 2237
intro 2238
dne 2239
mp 590 2234 2240
intro 2241
mp 673 1672 1672
intro 2243
intro 2244
mp 675 1672 2245
intro 2246
dne 2247
mp 673 2242 2248
intro 2249
mp 552 1672 1672
intro 2251
intro 2252
mp 675 1672 2253
intro 2254
dne 2255
mp 552 2250 2256
intro 2257
mp 676 2258 1672
mp 1815 1672 2259
intro 2260
gen 2261
mp 678 1672 2262
intro 2263
dne 2264
mp 1813 1672 2265
intro 2266
gen 2267
mp 681 1672 2268
intro 2269
dne 2270
mp 1811 1672 2271
intro 2272
gen 2273
mp 684 1672 2274
intro 2275
dne 2276
mp 1808 1672 2277
intro 2278
gen 2279
mp 687 1806 2280
intro 2281
dne 2282
intro 2283
intro 2284
intro 2285
intro 2286
intro 2287
gen 2288
gen 2289
gen 2290
gen 2291
gen 2292
gen 2293
gen 2294
mp 779 1796 2295
intro 2296
= 153 536
imp 2298 82
all 2299
imp 2300 82
imp 2301 363
all 2302
all 2303
s 207
* 2305 5
s 2306
= 205 2307
imp 2308 82
all 2309
imp 2310 82
* 1 2307
+ 2312 120
= 17 2313
imp 2314 82
all 2315
imp 2316 82
imp 2317 82
imp 2311 2318
imp 2319 82
imp 2320 82
imp 2304 2321
imp 2322 82
imp 2323 82
imp 339 2324
imp 2325 82
imp 2326 82
all 2327
imp 2328 82
imp 2329 82
all 2330
imp 2331 82
= 367 2307
imp 2333 82
all 2334
imp 2335 82
+ 2312 105
= 17 2337
imp 2338 82
all 2339
imp 2340 82
imp 2341 82
imp 2336 2342
imp 2343 82
imp 2344 82
imp 2304 2345
imp 2346 82
imp 2347 82
imp 339 2348
imp 2349 82
imp 2350 82
all 2351
imp 2352 82
imp 2353 82
all 2354
imp 2355 82
imp 2356 97
imp 2332 2357
all 2358
all 2359
imp 534 2360
all 2361
= 205 326
imp 2363 82
all 2364
imp 2365 82
+ 331 120
= 17 2367
imp 2368 82
all 2369
imp 2370 82
imp 2371 82
imp 2366 2372
imp 2373 82
imp 2374 82
imp 366 2375
imp 2376 82
imp 2377 82
imp 339 2378
imp 2379 82
imp 2380 82
all 2381
imp 2382 82
imp 2383 82
all 2384
imp 2385 82
imp 391 97
imp 2386 2387
all 2388
all 2389
ind 534
= 17 1
= 1 5
spec 393 1 1672
mp 391 2394 1672
refl 1
law 2396
subst 2393 1 322 2395 2397
spec 393 5 1672
mp 2386 2399 1672
subst 2392 322 1 2398 2400
intro 2401
intro 2402
gen 2403
gen 2404
mp 2390 2391 2405
= 17 232
imp 2407 82
imp 662 2408
imp 2409 82
imp 2410 82
all 2411
= 153 738
imp 2413 82
all 2414
imp 2415 82
imp 2416 363
all 2417
all 2418
s 425
* 2420 5
s 2421
= 367 2422
imp 2423 82
all 2424
imp 2425 82
* 1 2422
+ 2427 105
= 17 2428
imp 2429 82
all 2430
imp 2431 82
imp 2432 82
imp 2426 2433
imp 2434 82
imp 2435 82
imp 2419 2436
imp 2437 82
imp 2438 82
imp 339 2439
imp 2440 82
imp 2441 82
all 2442
imp 2443 82
imp 2444 82
all 2445
imp 2446 82
= 5 215
imp 2448 82
imp 1182 2449
imp 2450 82
imp 2451 82
all 2452
imp 2453 82
imp 2447 2454
spec 505 17 1672
spec 2455 5 2456
mp 2332 2457 1672
= 17 215
imp 2459 82
imp 1182 2460
imp 2461 82
imp 2462 82
all 2463
= 205 2422
imp 2465 82
all 2466
imp 2467 82
+ 2427 120
= 17 2469
imp 2470 82
all 2471
imp 2472 82
imp 2473 82
imp 2468 2474
imp 2475 82
imp 2476 82
imp 2419 2477
imp 2478 82
imp 2479 82
imp 339 2480
imp 2481 82
imp 2482 82
all 2483
imp 2484 82
imp 2485 82
all 2486
imp 2487 82
= 153 703
imp 2489 82
all 2490
imp 2491 82
imp 2492 363
all 2493
all 2494
s 536
* 2496 5
s 2497
= 367 2498
imp 2499 82
all 2500
imp 2501 82
* 1 2498
+ 2503 105
= 17 2504
imp 2505 82
all 2506
imp 2507 82
imp 2508 82
imp 2502 2509
imp 2510 82
imp 2511 82
imp 2495 2512
imp 2513 82
imp 2514 82
imp 339 2515
imp 2516 82
imp 2517 82
all 2518
imp 2519 82
imp 2520 82
all 2521
imp 2522 82
* 207 1
= 5 2524
imp 2525 82
imp 1368 2526
imp 2527 82
imp 2528 82
all 2529
imp 2530 82
imp 2523 2531
spec 505 105 1672
spec 2532 5 2533
mp 2488 2534 1672
= 105 17
= 120 1
* 207 17
= 2538 1
= 1 105
mp 2459 1672 1672
intro 2541
intro 2542
mp 2461 1672 2543
intro 2544
dne 2545
refl 17
law 2547
subst 2540 17 215 2546 2548
= 2538 2524
= 205 1157
imp 2551 82
all 2552
imp 2553 82
+ 1162 120
= 17 2555
imp 2556 82
all 2557
imp 2558 82
imp 2559 82
imp 2554 2560
imp 2561 82
imp 2562 82
imp 1155 2563
imp 2564 82
imp 2565 82
imp 339 2566
imp 2567 82
imp 2568 82
all 2569
imp 2570 82
imp 2571 82
all 2572
imp 2573 82
= 561 740
imp 2575 82
all 2576
imp 2577 82
+ 745 206
= 17 2579
imp 2580 82
all 2581
imp 2582 82
imp 2583 82
imp 2578 2584
imp 2585 82
imp 2586 82
imp 737 2587
imp 2588 82
imp 2589 82
imp 339 2590
imp 2591 82
imp 2592 82
all 2593
imp 2594 82
imp 2595 82
all 2596
imp 2597 82
imp 1368 2392
imp 2598 2599
= 205 705
imp 2601 82
all 2602
imp 2603 82
+ 710 120
= 17 2605
imp 2606 82
all 2607
imp 2608 82
imp 2609 82
imp 2604 2610
imp 2611 82
imp 2612 82
imp 702 2613
imp 2614 82
imp 2615 82
imp 339 2616
imp 2617 82
imp 2618 82
all 2619
imp 2620 82
imp 2621 82
all 2622
imp 2623 82
imp 832 97
imp 2624 2625
all 2626
spec 2627 5 1672
spec 2600 1 2628
= 105 212
imp 2630 82
imp 2574 2631
mp 2574 1672 1672
intro 2633
intro 2634
mp 2632 1672 2635
intro 2636
dne 2637
mp 2574 2629 2638
mp 1182 1672 1672
intro 2640
intro 2641
mp 2461 1672 2642
intro 2643
dne 2644
mp 1182 2639 2645
refl 212
law 2647
subst 2550 5 1 2646 2648
subst 2539 215 17 2549 2649
mp 2630 1672 1672
intro 2651
intro 2652
mp 2632 1672 2653
intro 2654
dne 2655
subst 2537 212 17 2650 2656
mp 2536 1672 2657
intro 2658
gen 2659
mp 2464 2535 2660
intro 2661
dne 2662
mp 37 1672 2663
intro 2664
gen 2665
mp 2412 2458 2666
intro 2667
dne 2668
intro 2669
intro 2670
gen 2671
gen 2672
intro 2673
gen 2674
mp 2362 2406 2675
mp 535 2297 2676
intro 2677
imp 2412 82
= 105 215
imp 2680 82
imp 1182 2681
imp 2682 82
imp 2683 82
all 2684
imp 2685 82
s 2538
= 7 2687
imp 2688 82
all 2689
imp 2690 82
* 1 2687
+ 2692 5
= 105 2693
imp 2694 82
all 2695
imp 2696 82
imp 2697 82
imp 2691 2698
imp 2699 82
imp 2700 82
all 2701
= 206 266
imp 2703 82
all 2704
imp 2705 82
imp 2706 82
imp 264 2707
imp 2708 82
imp 2709 82
all 2710
imp 2711 82
all 2712
spec 422 5 1672
spec 2713 1 2714
spec 420 105 2715
= 120 2524
imp 2717 82
imp 1368 2718
imp 2719 82
imp 2720 82
all 2721
imp 2722 82
spec 2721 1 1672
= 120 332
imp 2725 82
all 2726
imp 2727 82
imp 2728 82
imp 330 2729
imp 2730 82
= 424 266
imp 2732 82
all 2733
imp 2734 82
imp 2735 82
imp 264 2736
imp 2737 82
= 424 355
imp 2739 82
all 2740
imp 2741 82
imp 2742 82
imp 353 2743
imp 2744 82
imp 2738 2745
imp 632 2746
all 2747
all 2748
= 153 637
imp 2750 82
all 2751
imp 2752 82
+ 642 17
= 120 2754
imp 2755 82
all 2756
imp 2757 82
imp 2758 82
imp 2753 2759
imp 2760 82
imp 2761 82
imp 2749 2762
imp 2763 82
imp 2764 82
imp 2731 2765
imp 2766 82
imp 2767 82
all 2768
imp 2769 82
spec 1180 17 1672
* 322 17
s 2772
= 324 2773
imp 2774 82
all 2775
imp 2776 82
* 1 2773
+ 2778 322
= 105 2779
imp 2780 82
all 2781
imp 2782 82
imp 2783 82
imp 2777 2784
imp 2785 82
* 152 120
s 2787
= 7 2788
imp 2789 82
all 2790
imp 2791 82
* 1 2788
+ 2793 5
= 206 2794
imp 2795 82
all 2796
imp 2797 82
imp 2798 82
imp 2792 2799
imp 2800 82
* 347 120
s 2802
= 346 2803
imp 2804 82
all 2805
imp 2806 82
* 1 2803
+ 2808 344
= 206 2809
imp 2810 82
all 2811
imp 2812 82
imp 2813 82
imp 2807 2814
imp 2815 82
imp 2801 2816
imp 465 2817
all 2818
all 2819
imp 2820 2701
imp 2821 82
imp 2822 82
imp 2786 2823
imp 2824 82
spec 2768 5 1672
mp 2786 1672 1672
= 367 738
imp 2828 82
all 2829
imp 2830 82
* 227 206
s 2832
= 7 2833
imp 2834 82
all 2835
imp 2836 82
* 1 2833
+ 2838 5
= 424 2839
imp 2840 82
all 2841
imp 2842 82
imp 2843 82
imp 2837 2844
imp 2845 82
+ 2136 1
s 227
* 2848 206
s 2849
= 2847 2850
imp 2851 82
all 2852
imp 2853 82
* 1 2850
+ 2855 2135
= 424 2856
imp 2857 82
all 2858
imp 2859 82
imp 2860 82
imp 2854 2861
imp 2862 82
imp 2846 2863
imp 2831 2864
* 152 424
s 2866
= 7 2867
imp 2868 82
all 2869
imp 2870 82
* 1 2867
+ 2872 5
= 461 2873
imp 2874 82
all 2875
imp 2876 82
imp 2877 82
imp 2871 2878
imp 2879 82
* 347 424
s 2881
= 346 2882
imp 2883 82
all 2884
imp 2885 82
* 1 2882
+ 2887 344
= 461 2888
imp 2889 82
all 2890
imp 2891 82
imp 2892 82
imp 2886 2893
imp 2894 82
imp 2880 2895
imp 2492 2896
all 2897
spec 2898 5 1672
spec 2865 1 2899
= 842 536
imp 2901 82
all 2902
imp 2903 82
= 367 628
imp 2905 82
all 2906
imp 2907 82
= 1015 5
imp 2909 82
all 2910
imp 2911 82
= 367 5
imp 2913 82
all 2914
imp 2915 82
imp 2912 2916
imp 2908 2917
= 205 17
imp 2919 82
all 2920
imp 2921 82
= 205 5
imp 2923 82
all 2924
imp 2925 82
imp 101 2926
imp 2922 2927
all 2928
spec 118 6 1672
spec 2929 424 2930
spec 2918 425 2931
mp 465 2932 1672
spec 95 424 1672
mp 2904 2933 2934
mp 2301 2900 2935
mp 2801 2936 1672
intro 2937
intro 2938
gen 2939
gen 2940
mp 2820 1672 2941
mp 2700 2942 1672
intro 2943
mp 2822 2827 2944
intro 2945
mp 2825 2826 2946
intro 2947
mp 2770 2771 2948
intro 2949
mp 1182 1672 2950
+ 470 1
* 2305 17
s 2953
= 2952 2954
imp 2955 82
all 2956
imp 2957 82
* 1 2954
+ 2959 469
= 105 2960
imp 2961 82
all 2962
imp 2963 82
imp 2964 82
imp 2958 2965
imp 2966 82
= 205 2954
imp 2968 82
all 2969
imp 2970 82
+ 2959 120
= 105 2972
imp 2973 82
all 2974
imp 2975 82
imp 2976 82
imp 2971 2977
imp 2978 82
* 2420 105
s 2980
= 561 2981
imp 2982 82
all 2983
imp 2984 82
* 1 2981
+ 2986 206
= 120 2987
imp 2988 82
all 2989
imp 2990 82
imp 2991 82
imp 2985 2992
imp 2993 82
= 7 2981
imp 2995 82
all 2996
imp 2997 82
+ 2986 5
= 120 2999
imp 3000 82
all 3001
imp 3002 82
imp 3003 82
imp 2998 3004
imp 3005 82
imp 3006 2537
imp 2994 3007
* 2496 120
s 3009
= 153 3010
imp 3011 82
all 3012
imp 3013 82
* 1 3010
+ 3015 17
= 206 3016
imp 3017 82
all 3018
imp 3019 82
imp 3020 82
imp 3014 3021
imp 3022 82
= 7 3010
imp 3024 82
all 3025
imp 3026 82
+ 3015 5
= 206 3028
imp 3029 82
all 3030
imp 3031 82
imp 3032 82
imp 3027 3033
imp 3034 82
imp 3035 97
imp 3023 3036
all 3037
= 153 2833
imp 3039 82
all 3040
imp 3041 82
+ 2838 17
= 424 3043
imp 3044 82
all 3045
imp 3046 82
imp 3047 82
imp 3042 3048
imp 3049 82
imp 2846 97
imp 3050 3051
all 3052
all 3053
= 461 295
imp 3055 82
all 3056
imp 3057 82
imp 3058 82
imp 293 3059
imp 3060 82
= 461 307
imp 3062 82
all 3063
imp 3064 82
imp 3065 82
imp 306 3066
imp 3067 82
imp 3068 97
imp 3061 3069
all 3070
all 3071
all 3072
spec 320 17 1672
spec 3073 5 3074
spec 3054 204 3075
spec 3038 105 3076
spec 3008 215 3077
mp 2979 3078 1672
= 561 207
imp 3080 82
all 3081
imp 3082 82
= 784 425
imp 3084 82
all 3085
imp 3086 82
* 425 105
s 3088
= 7 3089
imp 3090 82
all 3091
imp 3092 82
* 1 3089
+ 3094 5
= 120 3095
imp 3096 82
all 3097
imp 3098 82
imp 3099 82
imp 3093 3100
imp 3101 82
+ 637 1
= 3103 2981
imp 3104 82
all 3105
imp 3106 82
+ 2986 636
= 120 3108
imp 3109 82
all 3110
imp 3111 82
imp 3112 82
imp 3107 3113
imp 3114 82
imp 3102 3115
imp 3087 3116
imp 2301 2817
all 3118
spec 3119 120 1672
spec 3117 1 3120
spec 85 204 1672
mp 3083 3121 3122
mp 2700 3123 1672
mp 2967 3079 3124
mp 2680 2951 3125
intro 3126
mp 2683 2724 3127
intro 3128
mp 2723 1672 3129
intro 3130
gen 3131
mp 2702 2716 3132
intro 3133
dne 3134
intro 3135
mp 448 1672 1672
intro 3137
intro 3138
mp 450 1672 3139
intro 3140
dne 3141
mp 448 3136 3142
intro 3143
mp 432 1672 1672
intro 3145
intro 3146
mp 450 1672 3147
intro 3148
dne 3149
mp 432 3144 3150
intro 3151
mp 451 1672 1672
intro 3153
intro 3154
mp 453 1672 3155
intro 3156
dne 3157
mp 451 3152 3158
intro 3159
mp 339 1672 1672
intro 3161
intro 3162
mp 453 1672 3163
intro 3164
dne 3165
mp 339 3160 3166
intro 3167
mp 454 3168 1672
mp 2686 1672 3169
intro 3170
gen 3171
mp 456 1672 3172
intro 3173
dne 3174
mp 2679 1672 3175
intro 3176
gen 3177
mp 459 1672 3178
intro 3179
dne 3180
intro 3181
gen 3182
gen 3183
mp 506 2678 3184
intro 3185
imp 282 82
all 3187
* 289 1
+ 3189 5
= 3190 17
imp 3191 82
all 3192
imp 3193 82
imp 3194 82
imp 306 3195
imp 3196 82
imp 3197 82
all 3198
imp 3199 82
* 169 5
spec 411 3201 1672
spec 3200 17 3202
imp 314 82
all 3204
imp 3205 82
spec 3204 1 1672
= 3190 206
imp 3208 82
all 3209
imp 3210 82
imp 3211 82
imp 306 3212
imp 3213 82
imp 3214 314
* 152 206
s 3216
= 7 3217
imp 3218 82
all 3219
imp 3220 82
* 3217 1
+ 3222 5
= 3223 424
imp 3224 82
all 3225
imp 3226 82
imp 3227 82
imp 3221 3228
imp 3229 82
* 1 3217
+ 3231 5
= 424 3232
imp 3233 82
all 3234
imp 3235 82
imp 3236 82
imp 3221 3237
imp 3238 82
imp 3230 3239
all 3240
= 275 461
imp 3242 82
all 3243
imp 3244 82
imp 3245 82
imp 264 3246
imp 3247 82
= 461 266
imp 3249 82
all 3250
imp 3251 82
imp 3252 82
imp 264 3253
imp 3254 82
imp 3248 3255
all 3256
all 3257
spec 416 105 1672
spec 3258 17 3259
spec 3241 5 3260
spec 3215 1 3261
mp 282 3262 1672
mp 273 3207 3263
intro 3264
mp 3206 1672 3265
intro 3266
gen 3267
mp 3188 3203 3268
intro 3269
dne 3270
gen 3271
gen 3272
gen 3273
mp 423 3186 3274
intro 3275
mp 264 1672 1672
intro 3277
intro 3278
mp 281 1672 3279
intro 3280
dne 3281
mp 264 1672 3282
mp 279 1672 1672
intro 3284
intro 3285
mp 281 1672 3286
intro 3287
dne 3288
spec 297 1 1672
* 289 5
+ 3291 17
= 3292 42
= 3189 294
spec 59 260 1672
spec 3294 1 3295
refl 275
law 3297
subst 3293 274 265 3296 3298
= 1 3292
subst 3300 275 120 1672 3298
subst 2094 275 266 3299 3301
mp 267 3290 3302
intro 3303
mp 299 1672 3304
intro 3305
gen 3306
mp 278 3289 3307
intro 3308
dne 3309
mp 270 3283 3310
intro 3311
intro 3312
gen 3313
gen 3314
gen 3315
gen 3316
mp 417 3276 3317
intro 3318
= 245 152
imp 3320 82
all 3321
imp 3322 82
imp 3323 82
imp 244 3324
imp 3325 82
imp 3326 82
all 3327
imp 3328 82
imp 410 3329
all 3330
= 7 152
imp 3332 82
all 3333
imp 3334 82
+ 496 5
= 3336 0
imp 3337 82
all 3338
imp 3339 82
imp 3340 82
imp 3335 3341
imp 3342 82
imp 3343 82
all 3344
imp 3345 82
ind 410
+ 51 0
= 3348 0
imp 3349 82
all 3350
imp 3351 82
imp 3352 82
imp 399 3353
imp 3354 82
spec 3344 0 1672
spec 399 1 1672
mp 399 1672 3357
* 169 0
+ 3359 0
= 3360 0
spec 3350 0 1672
* 6 0
+ 3363 0
= 3364 1
mul0 169
law 3366
add0 3359
law 3368
subst 3365 3359 0 3367 3369
mp 3361 3362 3370
intro 3371
mp 3352 3358 3372
intro 3373
mp 3355 3356 3374
intro 3375
mp 3346 3347 3376
= 7 204
imp 3378 82
all 3379
imp 3380 82
+ 215 5
= 3382 227
imp 3383 82
all 3384
imp 3385 82
imp 3386 82
imp 3381 3387
imp 3388 82
imp 3389 82
all 3390
imp 3391 82
mp 404 1672 1672
intro 3393
intro 3394
mp 406 1672 3395
intro 3396
dne 3397
= 7 207
imp 3399 82
all 3400
imp 3401 82
+ 2524 5
= 3403 204
imp 3404 82
all 3405
imp 3406 82
imp 3407 82
imp 3402 3408
imp 3409 82
imp 3410 82
all 3411
imp 3412 82
= 6 227
imp 3414 82
+ 347 1
= 3416 204
imp 3417 82
all 3418
imp 3419 82
+ 215 152
= 3421 227
imp 3422 82
all 3423
imp 3424 82
imp 3425 82
imp 3420 3426
imp 3427 82
spec 3411 6 1672
= 153 204
imp 3430 82
all 3431
imp 3432 82
= 152 1
imp 3434 82
+ 2848 1
= 3436 5
imp 3437 82
all 3438
imp 3439 82
imp 3435 3440
imp 2916 3441
spec 191 6 1672
spec 3442 227 3443
mp 3433 3444 1672
mp 3415 3445 1672
mp 3420 1672 3446
+ 232 6
= 3448 152
spec 3423 1 1672
+ 212 152
= 3451 1
s 245
+ 212 17
s 3454
= 3455 169
refl 3453
law 3457
subst 3456 245 17 1672 3458
addS 232 5
law 3460
subst 3452 3453 152 3459 3461
mp 3449 3450 3462
intro 3463
mp 3425 3447 3464
intro 3465
mp 3428 3429 3466
intro 3467
mp 3413 1672 3468
intro 3469
= 395 204
imp 3471 82
all 3472
imp 3473 82
+ 215 0
= 3475 227
imp 3476 82
all 3477
imp 3478 82
imp 3479 82
imp 3474 3480
imp 3481 82
spec 3411 0 1672
spec 399 105 1672
mp 3474 1672 3484
* 227 169
+ 3486 0
= 3487 152
spec 3477 169 1672
* 204 6
+ 3490 0
= 3491 1
+ 232 227
+ 212 204
= 3494 1
+ 57 1
+ 57 152
= 3496 3497
= 1 204
= 1 152
refl 6
law 3501
subst 3500 6 227 1672 3502
refl 227
law 3504
subst 3499 227 6 3503 3505
+ 51 6
refl 3507
law 3508
subst 3498 6 227 3506 3509
subst 3495 3448 152 3462 3510
mulS 227 1
law 3512
add0 3486
law 3514
subst 3492 3486 3493 3513 3515
subst 3492 3493 152 3511 3516
mp 3488 3489 3517
intro 3518
mp 3479 3485 3519
intro 3520
mp 3482 3483 3521
intro 3522
mp 3413 1672 3523
intro 3524
mp 3415 3470 3525
intro 3526
dne 3527
mp 3413 1672 3528
intro 3529
gen 3530
mp 403 3398 3531
intro 3532
dne 3533
intro 3534
mp 244 1672 1672
intro 3536
intro 3537
mp 406 1672 3538
intro 3539
dne 3540
mp 244 3535 3541
mp 3392 1672 3542
intro 3543
gen 3544
mp 409 1672 3545
intro 3546
dne 3547
intro 3548
gen 3549
mp 3331 3377 3550
gen 3551
mp 412 3319 3552
intro 3553
imp 90 399
spec 159 0 1672
spec 3555 1 3556
spec 90 1 1672
mp 90 3557 3558
gen 3559
mp 400 3554 3560
intro 3561
= 5 322
= 17 322
= 205 2773
imp 3565 82
all 3566
imp 3567 82
+ 2778 120
= 105 3569
imp 3570 82
all 3571
imp 3572 82
imp 3573 82
imp 3568 3574
imp 3575 82
= 7 2773
imp 3577 82
all 3578
imp 3579 82
+ 2778 5
= 105 3581
imp 3582 82
all 3583
imp 3584 82
imp 3585 82
imp 3580 3586
imp 3587 82
= 105 1
imp 3588 3589
imp 3576 3590
* 322 105
s 3592
= 153 3593
imp 3594 82
all 3595
imp 3596 82
* 1 3593
+ 3598 17
= 120 3599
imp 3600 82
all 3601
imp 3602 82
imp 3603 82
imp 3597 3604
imp 3605 82
= 7 3593
imp 3607 82
all 3608
imp 3609 82
+ 3598 5
= 120 3611
imp 3612 82
all 3613
imp 3614 82
imp 3615 82
imp 3610 3616
imp 3617 82
imp 3618 97
imp 3606 3619
all 3620
= 424 295
imp 3622 82
all 3623
imp 3624 82
imp 3625 82
imp 293 3626
imp 3627 82
= 424 307
imp 3629 82
all 3630
imp 3631 82
imp 3632 82
imp 306 3633
imp 3634 82
imp 3635 97
imp 3628 3636
all 3637
all 3638
all 3639
spec 320 5 1672
spec 3640 1 3641
spec 318 0 3642
spec 3621 17 3643
spec 3591 322 3644
mp 379 3645 1672
mp 339 3646 1672
intro 3647
mp 379 1672 1672
intro 3649
intro 3650
mp 381 1672 3651
intro 3652
dne 3653
mp 379 3648 3654
intro 3655
mp 366 1672 1672
intro 3657
intro 3658
mp 381 1672 3659
intro 3660
dne 3661
mp 366 3656 3662
intro 3663
mp 382 1672 1672
intro 3665
intro 3666
mp 384 1672 3667
intro 3668
dne 3669
mp 382 3664 3670
intro 3671
mp 384 1672 3163
intro 3673
dne 3674
mp 339 3672 3675
intro 3676
mp 385 3677 1672
mp 3564 1672 3678
intro 3679
gen 3680
mp 387 1672 3681
intro 3682
dne 3683
mp 3563 1672 3684
intro 3685
gen 3686
mp 390 1672 3687
intro 3688
dne 3689
intro 3690
gen 3691
mp 394 3562 3692
intro 3693
+ 3189 17
= 3695 206
imp 3696 82
all 3697
imp 3698 82
imp 3699 82
imp 293 3700
imp 3701 82
* 204 206
s 3703
= 367 3704
imp 3705 82
all 3706
imp 3707 82
* 3704 1
+ 3709 105
= 3710 424
imp 3711 82
all 3712
imp 3713 82
imp 3714 82
imp 3708 3715
imp 3716 82
= 7 3704
imp 3718 82
all 3719
imp 3720 82
+ 3709 5
= 3722 424
imp 3723 82
all 3724
imp 3725 82
imp 3726 82
imp 3721 3727
imp 3728 82
imp 3729 2392
imp 3717 3730
* 207 424
s 3732
= 153 3733
imp 3734 82
all 3735
imp 3736 82
* 3733 1
+ 3738 17
= 3739 461
imp 3740 82
all 3741
imp 3742 82
imp 3743 82
imp 3737 3744
imp 3745 82
= 7 3733
imp 3747 82
all 3748
imp 3749 82
+ 3738 5
= 3751 461
imp 3752 82
all 3753
imp 3754 82
imp 3755 82
imp 3750 3756
imp 3757 82
imp 3758 97
imp 3746 3759
all 3760
= 233 628
imp 3762 82
all 3763
imp 3764 82
imp 3765 82
imp 231 3766
imp 3767 82
= 245 628
imp 3769 82
all 3770
imp 3771 82
imp 3772 82
imp 244 3773
imp 3774 82
imp 3775 97
imp 3768 3776
all 3777
all 3778
spec 257 120 1672
spec 3779 259 3780
spec 3761 5 3781
spec 3731 1 3782
* 1 3704
+ 3784 5
= 424 3785
imp 3786 82
all 3787
imp 3788 82
imp 3789 82
imp 3721 3790
imp 3791 82
imp 3792 3729
* 2867 1
+ 3794 5
= 3795 461
imp 3796 82
all 3797
imp 3798 82
imp 3799 82
imp 2871 3800
imp 3801 82
imp 2880 3802
all 3803
= 628 266
imp 3805 82
all 3806
imp 3807 82
imp 3808 82
imp 264 3809
imp 3810 82
= 275 628
imp 3812 82
all 3813
imp 3814 82
imp 3815 82
imp 264 3816
imp 3817 82
imp 3811 3818
all 3819
all 3820
spec 286 120 1672
spec 3821 105 3822
spec 3804 17 3823
spec 3793 5 3824
mp 302 3825 1672
mp 3702 3783 3826
spec 3793 1 3824
mp 314 3828 1672
mp 3214 3827 3829
intro 3830
intro 3831
gen 3832
gen 3833
gen 3834
gen 3835
gen 3836
mp 321 3694 3837
intro 3838
mp 272 1672 3279
intro 3840
dne 3841
mp 264 1672 3842
mp 270 1672 1672
intro 3844
intro 3845
mp 272 1672 3846
intro 3847
dne 3848
spec 3697 1 1672
= 3292 1
subst 1997 120 266 1672 2189
subst 3851 266 120 3852 3299
mp 276 3850 3853
intro 3854
mp 3699 1672 3855
intro 3856
gen 3857
mp 269 3849 3858
intro 3859
dne 3860
mp 279 3843 3861
intro 3862
intro 3863
gen 3864
gen 3865
gen 3866
gen 3867
mp 287 3839 3868
intro 3869
imp 217 82
all 3871
= 213 3454
+ 1 105
= 2164 3874
= 120 105
imp 3875 3876
spec 2173 17 2174
spec 3877 212 3878
+ 2538 120
= 3880 1
+ 2524 105
+ 2538 105
= 3882 3883
= 1 17
= 8 105
imp 3886 82
all 3887
imp 3888 82
imp 3889 2392
imp 114 3890
spec 195 5 1672
spec 3891 1 3892
= 367 207
imp 3894 82
all 3895
imp 3896 82
= 205 425
imp 3898 82
all 3899
imp 3900 82
+ 469 105
= 3902 424
+ 2524 120
= 3904 424
imp 3905 180
imp 3903 3906
imp 3901 3907
= 561 536
imp 3909 82
all 3910
imp 3911 82
+ 636 120
= 3913 461
* 425 1
+ 3915 206
= 3916 461
imp 3917 180
imp 3914 3918
imp 3912 3919
all 3920
= 784 738
imp 3922 82
all 3923
imp 3924 82
+ 1156 206
= 3926 628
* 536 1
+ 3928 17
= 3929 628
imp 3930 180
imp 3927 3931
imp 3925 3932
all 3933
all 3934
= 205 703
imp 3936 82
all 3937
imp 3938 82
+ 739 105
= 3940 549
* 738 1
+ 3942 17
= 3943 549
imp 3944 180
imp 3941 3945
imp 3939 3946
all 3947
all 3948
all 3949
= 213 551
= 216 551
imp 3952 180
imp 3951 3953
imp 211 3954
all 3955
all 3956
all 3957
all 3958
spec 225 206 1672
spec 3959 120 3960
spec 3950 17 3961
spec 3935 105 3962
spec 3921 1 3963
spec 3908 5 3964
mp 3897 3965 1672
mp 217 3966 1672
mp 214 3967 1672
mp 101 3893 3968
= 561 425
imp 3970 82
all 3971
imp 3972 82
= 3880 424
= 3882 424
imp 3975 3889
imp 3974 3976
imp 3973 3977
= 784 536
imp 3979 82
all 3980
imp 3981 82
+ 636 206
= 3983 461
+ 3915 120
= 3985 461
imp 3986 180
imp 3984 3987
imp 3982 3988
all 3989
= 537 738
imp 3991 82
all 3992
imp 3993 82
+ 1156 424
= 3995 628
imp 3996 3931
imp 3994 3997
all 3998
all 3999
spec 3950 105 3961
spec 4000 17 4001
spec 3990 5 4002
spec 3978 1 4003
mp 211 4004 1672
mp 214 4005 1672
mp 217 4006 1672
mp 180 3969 4007
refl 5
law 4009
subst 3885 5 1 4008 4010
subst 2393 1 5 4011 2397
refl 3454
law 4013
subst 3884 5 1 4012 4014
= 1 3902
refl 216
law 4017
subst 4016 216 206 1672 4018
subst 1981 216 3454 4015 4019
subst 3881 206 3454 4020 1672
mp 3873 3879 4021
mp 2536 1672 4022
intro 4023
gen 4024
mp 3872 1672 4025
intro 4026
dne 4027
mp 37 1672 4028
intro 4029
gen 4030
mp 236 1672 4031
intro 4032
dne 4033
intro 4034
mp 249 1672 1672
intro 4036
intro 4037
mp 251 1672 4038
intro 4039
dne 4040
mp 249 4035 4041
intro 4042
mp 251 1672 3538
intro 4044
dne 4045
mp 244 4043 4046
intro 4047
mp 252 4048 1672
intro 4049
mp 237 1672 1672
intro 4051
intro 4052
mp 239 1672 4053
intro 4054
dne 4055
mp 237 4050 4056
intro 4057
mp 231 1672 1672
intro 4059
intro 4060
mp 239 1672 4061
intro 4062
dne 4063
mp 231 4058 4064
intro 4065
mp 240 4066 1672
intro 4067
intro 4068
gen 4069
gen 4070
gen 4071
gen 4072
mp 258 3870 4073
intro 4074
s 3880
+ 4076 1
= 4077 3880
imp 4078 82
all 4079
imp 4080 82
spec 165 213 1672
+ 3902 1
= 4083 3880
imp 4084 82
all 4085
imp 4086 82
= 4077 3902
imp 4088 82
all 4089
imp 4090 82
+ 3088 206
s 4092
+ 4093 1
* 425 17
+ 4095 120
= 4094 4096
imp 4097 82
all 4098
imp 4099 82
+ 4096 1
= 4101 5
imp 4102 82
all 4103
imp 4104 82
= 4094 5
imp 4106 82
all 4107
imp 4108 82
imp 4105 4109
imp 4100 4110
* 536 120
+ 4112 424
s 4113
+ 4114 1
= 4115 17
imp 4116 82
all 4117
imp 4118 82
= 4115 5
imp 4120 82
all 4121
imp 4122 82
imp 101 4123
imp 4119 4124
all 4125
s 213
spec 118 4127 1672
spec 4126 216 4128
spec 4111 213 4129
+ 2538 207
+ 4131 1
= 4132 3902
imp 4133 82
all 4134
imp 4135 82
= 4077 4131
imp 4137 82
all 4138
imp 4139 82
+ 3088 425
= 4094 4141
imp 4142 82
all 4143
imp 4144 82
+ 4141 1
= 4146 5
imp 4147 82
all 4148
imp 4149 82
imp 4150 4109
imp 4145 4151
spec 4126 3494 4128
spec 4152 216 4153
+ 2538 204
+ 4155 1
= 4156 4131
imp 4157 82
all 4158
imp 4159 82
= 4077 4155
imp 4161 82
all 4162
imp 4163 82
+ 3088 207
= 4094 4165
imp 4166 82
all 4167
imp 4168 82
+ 4165 1
= 4170 5
imp 4171 82
all 4172
imp 4173 82
imp 4174 4109
imp 4169 4175
+ 212 227
spec 4126 4177 4128
spec 4176 3494 4178
= 4127 4177
= 4076 1
imp 4181 4109
spec 103 4127 1672
spec 4182 4177 4183
= 1 4155
addS 212 105
law 4186
refl 4177
law 4188
subst 4185 4177 4127 4187 4189
mp 4180 4184 4190
mp 4164 4179 4191
+ 2538 1
= 4193 2538
imp 4194 82
all 4195
imp 4196 82
+ 3088 1
= 4198 3088
imp 4199 82
all 4200
imp 4201 82
= 561 5
imp 4203 82
all 4204
imp 4205 82
+ 3088 5
= 4170 4207
imp 4208 82
all 4209
imp 4210 82
imp 4206 4211
imp 4202 4212
+ 4112 1
= 4214 4112
imp 4215 82
all 4216
imp 4217 82
+ 4112 17
+ 4219 1
+ 4112 5
= 4220 4221
imp 4222 82
all 4223
imp 4224 82
imp 101 4225
imp 4218 4226
all 4227
* 738 206
+ 4229 1
= 4230 105
imp 4231 82
all 4232
imp 4233 82
+ 4229 17
+ 4235 1
= 4236 128
imp 4237 82
all 4238
imp 4239 82
imp 101 4240
imp 4234 4241
all 4242
all 4243
spec 137 212 1672
spec 4244 212 4245
spec 4228 227 4246
spec 4213 204 4247
spec 85 212 1672
mp 4197 4248 4249
mp 211 4250 1672
mp 4160 4192 4251
mp 4140 4154 4252
+ 469 1
= 4254 3902
imp 4255 82
all 4256
imp 4257 82
= 4132 469
imp 4259 82
all 4260
imp 4261 82
= 4146 4095
imp 4263 82
all 4264
imp 4265 82
+ 4095 1
= 4267 5
imp 4268 82
all 4269
imp 4270 82
imp 4271 4150
imp 4266 4272
+ 4112 536
+ 4274 1
= 4275 17
imp 4276 82
all 4277
imp 4278 82
= 4275 5
imp 4280 82
all 4281
imp 4282 82
imp 101 4283
imp 4279 4284
all 4285
spec 118 3494 1672
spec 4286 215 4287
spec 4273 216 4288
* 207 152
+ 4290 1
= 4291 469
imp 4292 82
all 4293
imp 4294 82
= 4132 4290
imp 4296 82
all 4297
imp 4298 82
* 425 227
= 4146 4300
imp 4301 82
all 4302
imp 4303 82
+ 4300 1
= 4305 5
imp 4306 82
all 4307
imp 4308 82
imp 4309 4150
imp 4304 4310
spec 4286 3490 4287
spec 4311 215 4312
= 3494 3490
= 4131 1
imp 4315 4150
spec 103 3494 1672
spec 4316 3490 4317
= 1 4290
mulS 204 5
law 4320
refl 3490
law 4322
subst 4319 3490 3494 4321 4323
mp 4314 4318 4324
mp 4299 4313 4325
= 4305 636
imp 4327 82
all 4328
imp 4329 82
imp 2916 4330
imp 3087 4331
= 537 536
imp 4333 82
all 4334
imp 4335 82
* 536 17
+ 4337 1
= 4338 1156
imp 4339 82
all 4340
imp 4341 82
imp 101 4342
imp 4336 4343
all 4344
= 835 105
imp 4346 82
all 4347
imp 4348 82
* 738 17
+ 4350 1
= 4351 141
imp 4352 82
all 4353
imp 4354 82
imp 101 4355
imp 4349 4356
all 4357
all 4358
spec 150 204 1672
spec 4359 204 4360
spec 4345 6 4361
spec 4332 1 4362
mp 3083 4363 3122
mp 188 4364 1672
mp 4295 4326 4365
mp 4262 4289 4366
= 216 216
spec 4256 17 1672
mp 4368 4369 4018
intro 4370
mp 4258 4367 4371
mp 4136 4253 4372
mp 4091 4130 4373
= 216 213
= 3902 1
imp 4376 4105
spec 103 216 1672
spec 4377 213 4378
= 1 3880
refl 213
law 4381
subst 4380 213 206 1672 4382
subst 4376 206 213 4383 1672
mp 4375 4379 4384
mp 4087 4374 4385
mp 4081 4082 4386
intro 4387
imp 180 82
spec 202 1 1672
spec 201 5 4390
mp 4389 4391 1672
mp 188 4388 4392
intro 4393
dne 4394
intro 4395
intro 4396
intro 4397
gen 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
mp 226 4075 4404
intro 4405
imp 2393 82
spec 191 1 1672
spec 190 5 4408
imp 114 82
imp 4410 3889
spec 182 5 1672
spec 4411 1 4412
mp 176 4413 1672
mp 180 4409 4414
imp 2392 114
spec 103 5 1672
spec 4416 1 4417
subst 2393 1 5 1672 2397
mp 97 4418 4419
mp 101 1672 4420
intro 4421
mp 4407 4415 4422
intro 4423
gen 4424
gen 4425
mp 203 4406 4426
intro 4427
= 153 17
imp 4429 82
all 4430
imp 4431 82
spec 165 5 1672
= 367 17
imp 4434 82
all 4435
imp 4436 82
imp 101 2916
imp 4437 4438
spec 2929 1 2930
spec 4439 5 4440
imp 2392 82
imp 4442 2916
imp 114 4443
spec 191 5 1672
spec 4444 1 4445
mp 101 4446 1672
mp 184 4447 1672
mp 188 4441 4448
mp 180 4449 1672
mp 4432 4433 4450
intro 4451
dne 4452
intro 4453
intro 4454
gen 4455
gen 4456
mp 196 4428 4457
intro 4458
spec 174 1 1672
mp 168 4460 1672
= 205 105
imp 4462 82
all 4463
imp 4464 82
spec 4463 1 1672
+ 204 5
= 4467 1
= 1 126
refl 128
law 4470
subst 4469 128 17 1672 4471
subst 2540 17 128 4472 2548
= 4467 121
subst 3885 5 169 1672 4010
+ 322 3874
+ 105 169
+ 120 6
= 1 4478
= 4478 1
+ 105 395
+ 322 5
+ 120 4482
= 4483 1
+ 322 106
+ 120 5
+ 322 4486
= 4487 395
= 121 2164
spec 15 105 1672
spec 4489 1 4490
refl 4485
law 4492
subst 4488 106 3874 4491 4493
+ 120 395
+ 322 121
= 4495 4496
+ 206 8
+ 206 1
+ 5 4499
= 4498 4500
all 4501
spec 34 105 1672
spec 4502 322 4503
spec 4497 1 4504
subst 4484 4485 4476 4494 4505
= 4478 121
= 6 1
+ 1 322
spec 15 1 1672
spec 14 322 4510
+ 5 322
= 1 4512
= 4512 1
+ 1 0
s 4515
+ 5 0
s 4517
= 4518 169
add0 1
law 4520
refl 4516
law 4522
subst 4519 4515 1 4521 4523
addS 1 0
law 4525
subst 4514 4516 169 4524 4526
refl 4509
law 4528
subst 4513 4509 169 4527 4529
subst 4508 4509 395 4511 4530
refl 4477
law 4532
subst 4507 169 395 4531 4533
subst 4480 4481 4476 4506 4534
subst 4479 4477 4476 4535 4533
+ 322 105
+ 4537 1
+ 322 120
+ 4539 5
= 4540 1
+ 4539 1
= 4542 4496
+ 4482 1
+ 322 8
= 4544 4545
all 4546
spec 23 322 1672
spec 4547 105 4548
spec 4543 1 4549
subst 4541 4485 4476 4494 4550
= 4467 13
= 204 1
+ 105 322
spec 4489 322 4490
+ 120 322
= 1 4556
= 4556 1
+ 105 0
s 4559
+ 120 0
s 4561
= 4562 169
add0 105
law 4564
refl 4560
law 4566
subst 4563 4559 105 4565 4567
addS 105 0
law 4569
subst 4558 4560 227 4568 4570
refl 4554
law 4572
subst 4557 4554 227 4571 4573
subst 4553 4554 4537 4555 4574
refl 367
law 4576
subst 4552 227 4537 4575 4577
subst 4468 4538 4476 4551 4578
subst 4468 4476 4477 4536 4579
subst 4474 169 5 4475 4580
subst 4468 128 17 4473 4581
mp 4434 4466 4582
intro 4583
mp 4465 1672 4584
intro 4585
gen 4586
mp 172 4461 4587
intro 4588
dne 4589
mp 4437 1672 4590
intro 4591
= 105 106
subst 2393 1 0 1672 2397
= 1 4559
+ 17 0
add0 17
law 4597
refl 4596
law 4599
subst 4595 4596 17 4598 4600
subst 4593 0 1 4594 4601
subst 3589 25 5 1672 4602
mp 37 1672 4603
intro 4604
dne 4605
mp 4437 1672 4606
intro 4607
mp 168 4592 4608
intro 4609
dne 4610
mp 4437 1672 4611
intro 4612
gen 4613
mp 100 1672 4614
intro 4615
dne 4616
intro 4617
intro 4618
gen 4619
gen 4620
mp 192 4459 4621
intro 4622
imp 188 82
= 8 152
imp 4625 82
all 4626
imp 4627 82
imp 4624 4628
all 4629
imp 182 4630
all 4631
imp 90 82
= 8 0
imp 4634 82
all 4635
imp 4636 82
imp 4633 4637
all 4638
ind 182
mp 90 1672 3558
intro 4641
dne 4642
intro 4643
gen 4644
mp 4639 4640 4645
= 25 227
imp 4647 82
all 4648
imp 4649 82
= 8 204
imp 4651 82
all 4652
imp 4653 82
spec 159 1 1672
spec 158 17 4655
= 121 5
imp 4657 82
all 4658
imp 4659 82
imp 4660 82
= 8 120
imp 4662 82
all 4663
imp 4664 82
imp 4661 4665
spec 4666 1 1672
= 205 6
imp 4668 82
all 4669
imp 4670 82
imp 4660 4671
spec 159 17 1672
spec 4672 1 4673
mp 114 4674 1672
subst 2926 169 5 4475 4675
mp 4437 1672 4676
intro 4677
mp 4410 4667 4678
mp 3889 4656 4679
subst 4654 169 5 4475 4680
mp 4650 1672 4681
intro 4682
gen 4683
mp 172 4461 4684
intro 4685
dne 4686
mp 4628 1672 4687
intro 4688
= 8 227
imp 4690 82
all 4691
imp 4692 82
spec 90 6 1672
subst 4693 0 1 4594 4694
mp 4628 1672 4695
intro 4696
mp 168 4689 4697
intro 4698
dne 4699
intro 4700
gen 4701
intro 4702
gen 4703
mp 4632 4646 4704
mp 183 4623 4705
intro 4706
= 169 0
imp 4708 82
= 6 169
imp 4710 82
all 4711
imp 4712 82
imp 4709 4713
imp 174 4714
all 4715
= 0 0
imp 4717 82
= 0 169
imp 4719 82
all 4720
imp 4721 82
imp 4718 4722
ind 174
refl 0
law 4725
mp 4717 1672 4726
intro 4727
dne 4728
intro 4729
mp 4723 4724 4730
= 169 169
spec 4711 1 1672
refl 169
law 4734
mp 4732 4733 4735
intro 4736
intro 4737
intro 4738
gen 4739
mp 4716 4731 4740
mp 175 4707 4741
intro 4742
nz 1
law 4744
+ 5 169
= 4746 4517
+ 1 6
= 4748 4515
= 6 0
imp 4749 4750
+ 1 152
= 4752 13
= 152 5
imp 4753 4754
all 4755
spec 46 169 1672
spec 4756 0 4757
spec 4751 5 4758
+ 17 6
= 4760 1
+ 152 5
= 4762 1
= 1 4596
add0 5
law 4765
refl 4517
law 4767
subst 4764 4517 5 4766 4768
subst 4763 5 4517 4769 1672
+ 322 13
= 1 4762
+ 322 17
+ 4773 5
= 4774 1
+ 322 18
= 4776 395
= 25 42
spec 15 5 1672
spec 4778 1 4779
refl 4545
law 4781
subst 4777 8 13 4780 4782
+ 4773 1
+ 322 25
= 4784 4785
spec 4547 5 4548
spec 4786 1 4787
subst 4775 4545 4771 4783 4788
= 4762 13
spec 4778 322 4779
+ 17 322
= 1 4792
= 4792 1
s 4596
= 4795 169
refl 4518
law 4797
subst 4796 4517 5 4766 4798
addS 5 0
law 4800
subst 4794 4518 6 4799 4801
refl 4512
law 4803
subst 4793 4512 6 4802 4804
subst 3434 4512 4482 4791 4805
refl 7
law 4807
subst 4790 6 4482 4806 4808
subst 4763 4544 4771 4789 4809
subst 4772 7 4771 4810 4808
+ 5 395
+ 17 4482
= 4813 1
+ 17 395
= 4815 4785
+ 105 8
+ 5 106
= 4817 4818
all 4819
spec 34 5 1672
spec 4820 322 4821
spec 4816 1 4822
subst 4814 4545 4771 4783 4823
= 4760 25
refl 4746
law 4826
subst 4825 169 395 4531 4827
subst 4761 4812 4771 4824 4828
subst 4761 4771 7 4811 4829
subst 4761 7 4517 4770 4830
mp 4747 4759 4831
mp 4708 4745 4832
mp 82 1672 4833
intro 4834
gen 4835
mp 163 1672 4836
intro 4837
dne 4838
intro 4839
gen 4840
mp 166 4743 4841
intro 4842
= 367 152
imp 4844 82
all 4845
imp 4846 82
spec 4845 1 1672
+ 227 5
= 4849 169
= 1 128
refl 25
law 4852
subst 4851 25 5 1672 4853
subst 3885 5 25 4854 4010
= 4849 1
+ 322 42
s 25
s 128
= 1 4859
= 4859 1
+ 42 322
+ 5 105
+ 4863 322
= 4864 1
+ 1 4773
= 4812 4545
spec 34 1 1672
spec 33 322 4868
spec 4867 17 4869
+ 1 4792
+ 5 4554
= 4872 8
= 106 3874
spec 15 17 1672
spec 4874 322 4875
refl 4871
law 4877
subst 4873 4792 4773 4876 4878
+ 4863 1
= 4880 4818
spec 23 1 1672
spec 22 17 4882
spec 4881 322 4883
subst 4865 4871 4866 4879 4884
subst 4865 4866 4857 4870 4885
s 42
= 1 4864
+ 42 0
s 4889
+ 4863 0
s 4891
= 4892 169
add0 42
law 4894
refl 4890
law 4896
subst 4893 4889 42 4895 4897
addS 42 0
law 4899
subst 4865 4890 4887 4898 4900
refl 4862
law 4902
subst 4888 4862 4887 4901 4903
= 4859 169
spec 4874 1 4875
refl 4858
law 4907
subst 4905 25 42 4906 4908
subst 4861 4887 4862 4904 4909
subst 4861 4862 4857 4886 4910
subst 4860 4858 4857 4911 4908
+ 4537 5
= 4913 1
+ 322 128
= 4915 395
refl 4785
law 4917
subst 4916 25 42 4906 4918
= 4538 4485
spec 4547 17 4548
spec 4920 1 4921
subst 4914 4785 4857 4919 4922
= 4849 13
= 227 1
= 1 4554
= 4554 1
= 4560 169
refl 4795
law 4929
subst 4928 4596 17 4598 4930
addS 17 0
law 4932
subst 4927 4795 152 4931 4933
refl 4792
law 4935
subst 4926 4792 152 4934 4936
subst 4925 4792 4773 4876 4937
refl 153
law 4939
subst 4924 152 4773 4938 4940
subst 4856 4784 4857 4923 4941
subst 4856 4857 4858 4912 4942
subst 4850 25 5 4855 4943
mp 154 4848 4944
intro 4945
mp 4847 1672 4946
intro 4947
gen 4948
mp 100 1672 4949
intro 4950
dne 4951
intro 4952
gen 4953
gen 4954
mp 160 4843 4955
intro 4956
* 206 105
+ 4958 1
= 4959 139
imp 4960 82
all 4961
imp 4962 82
* 424 120
+ 4964 1
= 4965 4958
imp 4966 82
all 4967
imp 4968 82
+ 1706 1000
+ 4958 4970
= 4971 139
spec 4967 4970 1672
+ 1708 57
+ 4964 4974
* 1 105
= 4975 4976
+ 206 5
+ 424 17
= 1 4979
refl 4978
law 4981
subst 4980 4978 120 1672 4982
subst 1997 120 4978 4983 2189
* 4979 5
+ 1708 4985
+ 4964 4986
* 4979 1
= 4987 4988
= 1 4486
refl 106
law 4991
subst 4990 106 17 1672 4992
subst 2540 17 106 4993 2548
= 4987 1
* 105 206
+ 1706 4996
+ 1719 4997
+ 57 4998
* 4978 106
* 4979 4486
= 1 5001
= 5001 1
+ 5 206
* 5004 3874
+ 17 424
+ 5 120
* 5006 5007
= 5008 1
+ 57 1706
+ 1719 4996
+ 5010 5011
* 5 17
+ 5013 1708
* 5 424
* 120 424
+ 5015 5016
+ 5014 5017
= 5018 1
+ 1706 5011
+ 57 5020
+ 1708 5017
+ 5013 5022
+ 5013 1
= 5023 5024
+ 5015 1
+ 1708 5026
+ 1708 1
+ 5015 5028
= 5027 5029
+ 4996 8
+ 4996 1
+ 5 5032
= 5031 5033
all 5034
spec 34 1706 1672
spec 5035 1719 5036
spec 5030 4996 5037
refl 5021
law 5039
subst 5025 5020 4998 5038 5040
+ 5014 1
+ 5013 5028
= 5042 5043
* 17 105
+ 5045 5
+ 5046 1
+ 5045 8
= 5047 5048
all 5049
spec 23 57 1672
spec 5050 1706 5051
spec 5044 5011 5052
subst 5019 5021 4999 5041 5053
* 5 3874
* 206 3874
+ 5055 5056
* 17 5007
* 424 5007
+ 5058 5059
= 5060 1
+ 5010 5056
+ 5014 5059
= 5063 5042
= 5059 1
+ 1758 4958
* 424 5
+ 5067 4964
= 5068 1
+ 1719 4958
+ 5015 4964
= 5071 5026
* 424 1
* 1 424
= 5073 5074
spec 59 206 1672
spec 5075 105 5076
refl 5070
law 5078
subst 5072 4958 4996 5077 5079
+ 1 4964
= 5068 5081
spec 5075 1 5076
refl 5066
law 5084
subst 5082 1758 1719 5083 5085
subst 5069 5070 5011 5080 5086
* 424 8
+ 5067 5073
= 5088 5089
* 461 8
* 461 5
* 461 1
+ 5092 5093
= 5091 5094
all 5095
spec 67 206 1672
spec 5096 1 5097
spec 5090 105 5098
subst 5065 5066 5011 5087 5099
refl 5062
law 5101
subst 5064 5056 5011 5100 5102
+ 1 5059
= 5060 5104
= 5058 1
+ 52 1706
+ 62 1708
+ 1 1708
= 5108 5109
= 63 1772
spec 59 5 1672
spec 5111 1 5112
refl 5107
law 5114
subst 5110 52 57 5113 5115
* 105 8
* 105 1
+ 141 5118
= 5117 5119
all 5120
spec 67 5 1672
spec 5121 1 5122
spec 65 105 5123
subst 5106 5107 5010 5116 5124
refl 5057
law 5126
subst 5105 5055 5010 5125 5127
subst 5061 5062 5012 5103 5128
* 5006 1
+ 63 5073
= 5130 5131
* 128 1
+ 5118 52
= 5133 5134
all 5135
spec 73 5 1672
spec 5136 206 5137
spec 5132 3874 5138
subst 5009 5057 5012 5129 5139
subst 5009 5012 4999 5054 5140
* 5004 106
* 5006 4486
= 5143 5130
refl 5142
law 5145
subst 5144 106 3874 4491 5146
* 1 4486
= 5001 5148
+ 1 424
= 544 5150
spec 15 206 1672
spec 5151 5 5152
refl 5000
law 5154
subst 5149 4978 5004 5153 5155
subst 5003 5142 5005 5147 5156
subst 5003 5005 4999 5141 5157
subst 5002 5000 4999 5158 5155
+ 1719 1706
+ 57 5160
+ 4996 5161
+ 5015 1708
+ 5013 5163
+ 5016 5164
= 5165 1
+ 4996 5160
+ 57 5167
+ 5016 5163
+ 5013 5169
= 5170 5024
= 5169 1
+ 4996 1706
+ 1719 5173
+ 5016 1708
+ 5015 5175
= 5176 5026
+ 5016 1
+ 1 5016
= 5178 5179
spec 15 4996 1672
spec 5180 1706 5181
refl 5174
law 5183
subst 5177 5173 4997 5182 5184
+ 5016 5026
+ 5015 5178
= 5186 5187
* 206 461
+ 5189 8
+ 5189 1
+ 5 5191
= 5190 5192
all 5193
spec 34 4996 1672
spec 5194 1719 5195
spec 5188 1706 5196
subst 5172 5174 4998 5185 5197
refl 5168
law 5199
subst 5171 5167 4998 5198 5200
+ 5016 5024
+ 5013 5178
= 5202 5203
spec 5194 57 5195
spec 5204 5160 5205
subst 5166 5168 4999 5201 5206
* 4978 1
+ 1706 5208
+ 4996 5209
+ 5016 4986
= 5211 5178
= 4986 1
+ 57 1719
+ 1706 5214
+ 5013 5015
+ 1708 5216
= 5217 1
+ 1706 1719
+ 57 5219
+ 1708 5015
+ 5013 5221
= 5222 5024
= 5028 5109
spec 15 1706 1672
spec 5224 1719 5225
refl 5220
law 5227
subst 5223 5219 5160 5226 5228
+ 1708 5024
= 5230 5043
spec 5035 57 5036
spec 5231 1719 5232
subst 5218 5220 5161 5229 5233
= 4986 5028
= 4985 1
* 5004 1
* 5006 5
= 5238 1
+ 52 1758
+ 62 5067
= 5241 1
+ 57 1758
+ 5013 5067
= 5244 5024
refl 5243
law 5246
subst 5245 1758 1719 5083 5247
+ 1 5067
= 5241 5249
refl 5240
law 5251
subst 5250 52 57 5113 5252
subst 5242 5243 5214 5248 5253
spec 5132 1 5138
subst 5239 5240 5214 5254 5255
= 4985 57
refl 5208
law 5258
subst 5257 4978 5004 5153 5259
subst 5236 5237 5214 5256 5260
refl 5209
law 5262
subst 5235 5208 5214 5261 5263
subst 5213 5215 5161 5234 5264
refl 5210
law 5266
subst 5212 5209 5161 5265 5267
+ 1 4986
= 4987 5269
+ 4958 5209
refl 5271
law 5272
subst 5270 4958 4996 5077 5273
subst 4995 5210 5162 5268 5274
subst 4995 5162 4999 5207 5275
subst 4995 4999 5000 5159 5276
subst 4989 106 17 4994 5277
subst 4977 4978 120 4984 5278
mp 4972 4973 5279
intro 5280
mp 4969 1672 5281
intro 5282
gen 5283
mp 109 1672 5284
intro 5285
dne 5286
mp 4963 1672 5287
intro 5288
gen 5289
mp 124 1672 5290
intro 5291
dne 5292
intro 5293
intro 5294
gen 5295
gen 5296
gen 5297
gen 5298
mp 151 4957 5299
intro 5300
+ 693 1
= 5302 126
imp 5303 82
all 5304
imp 5305 82
+ 424 120
+ 5307 1
= 5308 693
imp 5309 82
all 5310
imp 5311 82
+ 693 8
= 5313 126
spec 5310 8 1672
+ 5307 18
= 5316 3874
+ 4979 1
= 5316 5318
= 5316 1
+ 105 206
+ 5 5321
+ 1 5322
+ 4978 106
+ 4979 4486
= 1 5325
= 5325 1
+ 5004 3874
+ 5006 5007
= 5329 1
+ 1 5321
+ 5 5331
spec 4820 1 4821
spec 32 5321 5333
+ 206 3874
+ 5 5335
+ 424 5007
+ 17 5337
= 5338 25
= 5337 1
+ 1 693
+ 5 5307
= 5342 8
spec 5151 105 5152
refl 5341
law 5345
subst 5343 693 5321 5344 5346
+ 424 8
+ 5 544
= 5348 5349
+ 461 8
+ 5 842
= 5351 5352
all 5353
spec 34 206 1672
spec 5354 1 5355
spec 5350 105 5356
subst 5340 5341 5331 5347 5357
refl 5336
law 5359
subst 5339 5335 5331 5358 5360
+ 5006 1
+ 17 544
= 5362 5363
+ 128 1
= 5365 4817
all 5366
spec 23 5 1672
spec 5367 206 5368
spec 5364 3874 5369
subst 5330 5336 5332 5361 5370
subst 5330 5332 5323 5334 5371
+ 5004 106
+ 5006 4486
= 5374 5362
refl 5373
law 5376
subst 5375 106 3874 4491 5377
+ 1 4486
= 5325 5379
refl 5324
law 5381
subst 5380 4978 5004 5153 5382
subst 5327 5373 5328 5378 5383
subst 5327 5328 5323 5372 5384
subst 5326 5324 5323 5385 5382
+ 5321 13
+ 120 424
+ 5 17
+ 5388 5389
= 5390 1
+ 1 5004
+ 105 5392
+ 5 5006
+ 120 5394
= 5395 1
+ 105 5004
+ 1 5397
+ 120 5006
+ 5 5399
= 5400 8
+ 120 25
+ 17 121
= 5402 5403
spec 4502 5 4503
spec 5404 206 5405
refl 5398
law 5407
subst 5401 5397 5322 5406 5408
+ 120 8
+ 5 121
= 5410 5411
spec 4502 1 4503
spec 5412 5004 5413
subst 5396 5398 5323 5409 5414
+ 206 13
+ 105 5416
+ 424 5389
+ 120 5418
= 5419 121
= 5418 1
+ 1 4978
+ 5 4979
= 5423 8
refl 5422
law 5425
subst 5424 4978 5004 5153 5426
spec 5350 5 5356
subst 5421 5422 5392 5427 5428
refl 5417
law 5430
subst 5420 5416 5392 5429 5431
+ 5388 1
+ 120 544
= 5433 5434
+ 4978 1
= 5436 4498
all 5437
spec 23 105 1672
spec 5438 206 5439
spec 5435 13 5440
subst 5391 5417 5393 5432 5441
subst 5391 5393 5323 5415 5442
+ 5321 8
+ 5388 18
= 5445 5433
refl 5444
law 5447
subst 5446 8 13 4780 5448
+ 1 18
= 5316 5450
refl 5313
law 5452
subst 5451 693 5321 5344 5453
subst 5320 5444 5387 5449 5454
subst 5320 5387 5323 5443 5455
subst 5320 5323 5324 5386 5456
subst 5319 106 17 4994 5457
subst 5317 4978 120 4984 5458
mp 5314 5315 5459
intro 5460
mp 5312 1672 5461
intro 5462
gen 5463
mp 109 1672 5464
intro 5465
dne 5466
mp 5306 1672 5467
intro 5468
gen 5469
mp 124 1672 5470
intro 5471
dne 5472
intro 5473
intro 5474
gen 5475
gen 5476
gen 5477
gen 5478
mp 138 5301 5479
intro 5480
= 121 17
imp 5482 82
all 5483
imp 5484 82
= 4499 105
imp 5486 82
all 5487
imp 5488 82
= 5410 17
spec 5487 8 1672
+ 206 18
= 5492 1
= 5492 13
= 1 120
= 1 833
refl 4486
law 5497
subst 5496 4486 105 1672 5498
refl 105
law 5500
subst 5495 105 4486 5499 5501
+ 1 5007
+ 4486 1
+ 833 5
= 1 5505
= 5505 1
+ 5007 1
+ 17 206
+ 5509 5
= 5510 1
+ 5 2164
spec 32 120 5333
+ 17 4978
= 5514 25
= 4499 2169
spec 15 120 1672
spec 5516 1 5517
refl 5411
law 5519
subst 5515 121 2164 5518 5520
+ 5509 1
+ 17 4499
= 5522 5523
spec 5367 120 5368
spec 5524 1 5525
subst 5511 5411 5512 5521 5526
subst 5511 5512 5503 5513 5527
= 5505 13
spec 5516 5 5517
refl 5504
law 5531
subst 5529 4486 5007 5530 5532
subst 5507 5508 5503 5528 5533
subst 5506 5504 5503 5534 5532
+ 120 13
+ 206 5389
= 5537 1
+ 5 833
= 5539 8
refl 5379
law 5541
subst 5540 4486 5007 5530 5542
all 5350
spec 34 120 1672
spec 5544 1 5545
spec 4501 5 5546
subst 5538 5379 5503 5543 5547
= 5492 4499
refl 5410
law 5550
subst 5549 8 13 4780 5551
subst 5493 5536 5503 5548 5552
subst 5493 5503 5504 5535 5553
subst 5494 4486 105 5502 5554
subst 5493 106 17 4994 5555
mp 5490 5491 5556
intro 5557
mp 5489 1672 5558
intro 5559
gen 5560
mp 109 1672 5561
intro 5562
dne 5563
mp 5485 1672 5564
intro 5565
gen 5566
mp 109 1672 5567
intro 5568
dne 5569
intro 5570
intro 5571
gen 5572
gen 5573
gen 5574
mp 119 5481 5575
intro 5576
= 4517 1
spec 99 0 1672
= 4596 1
subst 5580 5 1 1672 4766
mp 5578 5579 5581
intro 5582
intro 5583
gen 5584
gen 5585
mp 104 5577 5586
intro 5587
= 4509 169
spec 93 322 1672
= 1 6
subst 5591 169 395 4531 4735
subst 4514 395 169 5592 4511
mp 5589 5590 5593
intro 5594
gen 5595
mp 96 5588 5596
intro 5597
spec 88 1 1672
spec 3 1 1672
mp 3 5599 5600
intro 5601
gen 5602
mp 91 5598 5603
intro 5604
= 4515 1
spec 83 0 1672
mp 5606 5607 4521
intro 5608
gen 5609
mp 86 5605 5610
intro 5611
* 62 169
* 5 169
* 17 5614
= 5613 5615
imp 77 5616
all 5617
* 52 0
* 1 0
* 5 5620
= 5619 5621
ind 77
* 62 0
= 5624 1
= 0 1
* 5 0
* 17 0
= 5628 63
= 1 5627
mul0 1
law 5631
refl 5620
law 5633
subst 5630 5620 0 5632 5634
refl 5627
law 5636
subst 5629 0 5620 5635 5637
= 1 5628
mul0 5
law 5640
subst 5639 5627 0 5641 5637
subst 5626 5627 5621 5638 5642
mul0 52
law 5644
subst 5625 0 5621 5643 5645
mp 5622 5623 5646
* 1809 6
= 5648 1
+ 75 62
* 1809 5
+ 5651 1809
= 5652 1
+ 76 62
* 105 62
+ 5655 1809
= 5656 1
+ 52 5
* 17 5658
+ 62 17
* 105 5660
= 5661 5118
* 17 6
= 1 5663
mulS 5 1
law 5665
refl 5614
law 5667
subst 5664 5614 5658 5666 5668
refl 5659
law 5670
subst 5662 5658 5614 5669 5671
= 1 5661
+ 62 1
* 105 5674
+ 5655 5118
= 5675 5676
* 120 8
+ 1753 1000
= 5678 5679
all 5680
spec 67 17 1672
spec 5681 52 5682
spec 5677 5 5683
subst 5673 5659 5654 5684 5671
subst 5657 5659 5615 5672 5685
+ 1 1809
= 5652 5687
refl 5650
law 5689
subst 5688 75 76 1672 5690
subst 5653 5654 5615 5686 5691
mulS 62 1
law 5693
subst 5649 5650 5615 5692 5694
intro 5695
gen 5696
mp 5618 5647 5697
gen 5698
gen 5699
mp 80 5612 5700
intro 5701
+ 105 17
* 5703 5
= 5704 1
* 1 18
* 5 5703
= 5707 1
+ 1772 57
+ 1706 5013
= 5710 1
+ 63 57
+ 141 5013
+ 141 1
= 5713 5714
spec 59 1 1672
spec 58 5 5716
refl 5712
law 5718
subst 5715 57 52 5717 5719
+ 1 5013
= 5710 5721
spec 58 17 5716
refl 5709
law 5724
subst 5722 1772 63 5723 5725
subst 5711 5712 70 5720 5726
* 5 106
+ 1706 52
= 5728 5729
spec 67 1 1672
spec 66 17 5731
spec 5730 5 5732
subst 5708 5709 70 5727 5733
* 5703 1
* 1 5703
= 5735 5736
spec 59 18 1672
spec 5737 1 5738
subst 5705 5706 70 5734 5739
gen 5740
gen 5741
gen 5742
mp 74 5702 5743
intro 5744
* 17 4746
* 17 169
+ 62 5747
= 5746 5748
imp 65 5749
all 5750
* 5 4515
+ 52 5627
= 5752 5753
ind 65
* 17 4517
= 5756 1
= 62 1
+ 52 0
+ 62 0
= 5760 5674
refl 5759
law 5762
subst 5761 0 5627 5642 5763
= 1 5760
add0 52
law 5766
subst 5765 5759 52 5767 5763
subst 5758 5759 5753 5764 5768
= 5756 63
refl 5752
law 5771
subst 5770 4515 1 4521 5772
subst 5757 52 5753 5769 5773
mp 5754 5755 5774
* 105 4760
= 5776 1
* 17 9
s 18
* 105 5779
= 5780 1
+ 61 17
* 105 18
+ 5783 105
= 5784 1
+ 64 17
+ 1809 141
+ 5787 105
= 5788 1
+ 63 17
+ 62 5790
+ 141 105
+ 1809 5792
+ 1809 1
= 5793 5794
* 105 6
= 1 5796
mulS 17 1
law 5798
refl 5747
law 5800
subst 5797 5747 5790 5799 5801
refl 5791
law 5803
subst 5795 5790 5747 5802 5804
+ 5787 1
+ 1809 5714
= 5806 5807
+ 1774 5
+ 5809 1
+ 1774 8
= 5810 5811
all 5812
spec 23 62 1672
spec 5813 63 5814
spec 5808 17 5815
subst 5789 5791 5748 5805 5816
= 5784 3874
refl 5782
law 5819
subst 5818 61 64 1672 5820
subst 5785 5786 5748 5817 5821
mulS 17 8
law 5823
subst 5781 5782 5748 5822 5824
= 5776 5118
addS 5 1
law 5827
refl 5746
law 5829
subst 5826 4746 9 5828 5830
subst 5777 5778 5748 5825 5831
intro 5832
gen 5833
mp 5751 5775 5834
gen 5835
gen 5836
mp 68 5745 5837
intro 5838
= 5614 3201
imp 58 5840
all 5841
= 5620 48
ind 58
= 5627 1
* 0 5
= 1 5846
spec 49 1 1672
refl 48
law 5849
subst 5847 48 0 5848 5850
subst 5845 0 48 5851 5632
mp 5843 5844 5852
= 5663 1
= 5660 1
+ 57 5
* 6 17
= 1 5857
spec 55 1 1672
spec 54 5 5859
refl 3201
law 5861
subst 5858 3201 5856 5860 5862
= 5660 42
refl 5658
law 5865
subst 5864 52 57 1672 5866
subst 5855 5856 3201 5863 5867
subst 5854 5658 3201 5868 5666
intro 5869
gen 5870
mp 5842 5853 5871
gen 5872
mp 60 5839 5873
intro 5874
* 6 169
+ 5614 169
= 5876 5877
imp 54 5878
all 5879
+ 5620 0
= 3359 5881
ind 54
= 3363 1
+ 5627 0
= 1 5885
add0 5620
law 5887
refl 5881
law 5889
subst 5886 5881 5620 5888 5890
subst 5626 5620 5881 5891 5635
subst 5884 0 5881 5892 3367
mp 5882 5883 5893
* 152 6
= 5895 1
+ 344 152
= 5897 1
+ 53 6
+ 62 5
+ 5900 152
= 5901 1
+ 53 5
s 5903
+ 5900 17
s 5905
= 5906 1
+ 5658 1
s 5908
+ 5660 5
s 5910
= 5911 1
+ 5658 169
+ 5660 6
= 5914 4748
refl 5913
law 5916
subst 5915 5658 5614 5669 5917
= 1 5914
addS 5658 1
law 5920
subst 5919 5913 5909 5921 5917
subst 5912 5913 5877 5918 5922
= 5906 169
+ 5900 1
+ 5674 5
= 5925 5926
+ 1809 5
+ 5928 1
+ 5794 5
= 5929 5930
all 5931
spec 29 52 1672
spec 5932 1 5933
spec 5927 5 5934
refl 5904
law 5936
subst 5924 5903 5908 5935 5937
subst 5907 5909 5877 5923 5938
addS 53 5
law 5940
subst 5902 5904 5877 5939 5941
= 5897 4752
subst 5943 51 53 1672 3509
subst 5898 5899 5877 5942 5944
mulS 6 1
law 5946
subst 5896 3507 5877 5945 5947
intro 5948
gen 5949
mp 5880 5894 5950
gen 5951
mp 56 5875 5952
intro 5953
* 0 169
= 5955 0
imp 49 5956
all 5957
* 0 0
= 5959 0
ind 49
mul0 0
law 5962
mp 5960 5961 5963
* 0 6
= 5965 1
+ 48 0
+ 5846 0
= 5968 1
add0 48
law 5970
subst 5969 48 0 1672 5971
mulS 0 1
law 5973
subst 5966 5967 0 5972 5974
intro 5975
gen 5976
mp 5958 5964 5977
mp 50 5954 5978
intro 5979
= 106 25
imp 5981 2536
= 121 8
= 120 5
imp 5983 5984
all 5985
spec 40 17 1672
spec 5986 5 5987
spec 5982 1 5988
= 128 1
= 4863 1
spec 14 5 4510
subst 5991 13 8 5992 1672
subst 5990 42 8 5993 4906
mp 36 5989 5994
intro 5995
gen 5996
gen 5997
gen 5998
mp 47 5980 5999
intro 6000
+ 17 169
= 6002 4746
imp 6003 37
imp 38 6004
all 6005
= 4517 4515
imp 6007 97
ind 38
subst 5580 4515 1 4521 1672
subst 2392 4517 1 6010 4769
intro 6011
mp 6008 6009 6012
= 4858 9
inj 25 8
law 6015
+ 105 6
= 6017 1
subst 6018 4746 9 5828 1672
= 1 6017
addS 17 1
law 6021
refl 6002
law 6023
subst 6020 6002 4858 6022 6024
subst 4861 6002 9 6019 6025
mp 6014 6016 6026
mp 36 1672 6027
intro 6028
intro 6029
gen 6030
mp 6006 6013 6031
gen 6032
gen 6033
mp 41 6001 6034
intro 6035
+ 105 18
= 6037 1
+ 5703 5
= 6039 1
+ 5389 1
+ 17 105
+ 6042 1
+ 17 106
= 6043 6044
spec 5367 17 5368
spec 6045 1 6046
= 6039 13
spec 4874 5 4875
refl 19
law 6050
subst 6048 18 5389 6049 6051
subst 6040 6041 31 6047 6052
= 1 6039
+ 5703 1
+ 105 25
= 6055 6056
= 5504 5410
all 6058
spec 23 17 1672
spec 6059 5 6060
spec 6057 1 6061
subst 6054 19 20 6062 6051
subst 6038 19 31 6053 6063
gen 6064
gen 6065
gen 6066
mp 35 6036 6067
intro 6068
+ 17 13
+ 128 17
= 1 6071
spec 6059 1 6060
spec 5366 5 6073
refl 26
law 6075
subst 6072 26 6070 6074 6076
= 6037 106
refl 20
law 6079
subst 6078 8 13 4780 6080
subst 6038 6070 26 6077 6081
subst 6040 20 26 6082 6062
gen 6083
gen 6084
gen 6085
mp 30 6069 6086
intro 6087
+ 18 169
+ 17 4746
= 6089 6090
imp 21 6091
all 6092
+ 8 0
+ 5 4515
= 6094 6095
ind 21
+ 18 0
= 6098 1
= 18 25
= 1 4517
refl 4515
law 6102
subst 6101 4515 1 4521 6103
refl 8
law 6105
subst 6100 1 4515 6104 6106
add0 8
law 6108
subst 6099 8 6095 6107 6109
mp 6096 6097 6110
+ 5703 6
= 6112 1
s 19
s 6039
= 6115 1
s 20
s 6037
= 6118 1
+ 17 9
+ 105 5779
= 6121 106
= 1 4760
subst 6123 4746 9 5828 4827
refl 6120
law 6125
subst 6122 9 4746 6124 6126
= 1 6121
addS 17 8
law 6129
subst 6128 6120 6117 6130 6126
subst 6119 6120 6090 6127 6131
= 6115 169
refl 6114
law 6134
subst 6133 19 20 1672 6135
subst 6116 6117 6090 6132 6136
addS 18 1
law 6138
subst 6113 6114 6090 6137 6139
intro 6140
gen 6141
mp 6093 6111 6142
gen 6143
gen 6144
mp 24 6088 6145
intro 6146
+ 169 5
= 4746 6148
imp 14 6149
all 6150
= 4515 2
ind 14
+ 0 5
= 1 6154
refl 2
law 6156
subst 6155 2 1 5600 6157
subst 5578 1 2 6158 4521
mp 6152 6153 6159
= 5779 1
s 13
+ 6 17
= 1 6163
spec 11 1 1672
spec 10 5 6165
refl 6148
law 6167
subst 6164 6148 6162 6166 6168
= 5779 169
refl 9
law 6171
subst 6170 8 13 1672 6172
subst 6161 6162 6148 6169 6173
subst 4761 9 6148 6174 5828
intro 6175
gen 6176
mp 6151 6160 6177
gen 6178
mp 16 6147 6179
intro 6180
+ 6 169
s 4746
= 6182 6183
imp 10 6184
all 6185
+ 169 0
= 6187 4516
ind 10
+ 6 0
= 6190 1
subst 4710 1 4515 6104 4735
add0 169
law 6193
subst 6191 169 4516 6192 6194
mp 6188 6189 6195
+ 152 6
= 6197 1
s 7
s 4762
= 6200 1
s 9
s 5779
= 6203 169
refl 6202
law 6205
subst 6204 9 4746 6124 6206
= 6200 169
refl 6199
law 6209
subst 6208 7 9 1672 6210
subst 6201 6202 6183 6207 6211
addS 6 1
law 6213
subst 6198 6199 6183 6212 6214
intro 6215
gen 6216
mp 6186 6196 6217
gen 6218
mp 12 6181 6219
intro 6220
+ 0 169
= 6222 169
imp 3 6223
all 6224
+ 0 0
= 6226 0
ind 3
add0 0
law 6229
mp 6227 6228 6230
+ 0 6
= 6232 1
s 2
s 6154
= 6235 169
refl 6234
law 6237
subst 6236 2 1 1672 6238
addS 0 1
law 6240
subst 6233 6234 169 6239 6241
intro 6242
gen 6243
mp 6225 6231 6244
mp 4 6221 6245"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 21
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 21 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 6 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n2) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n4) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((n2 * n3) * n5) = n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n2 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n2) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n3) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n3)))))))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n4 = 0))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n4)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n4) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n4) * n8))) + n5)))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n6)))))))) → (((n2 * n3) * n5) = n6)))))))))))))) :=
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
