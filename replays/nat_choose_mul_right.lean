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
s 7
+ 8 0
= 9 6
imp 10 3
all 11
imp 12 3
v n3
= 14 1
imp 13 15
+ 6 0
= 17 7
imp 18 3
all 19
imp 20 3
v n8
+ 22 14
v n9
* 24 22
= 23 25
s 1
s 27
+ 28 0
v n1
* 27 30
s 31
= 29 32
imp 33 3
all 34
imp 35 3
v n2
* 0 32
+ 38 27
= 37 39
imp 40 3
all 41
imp 42 3
imp 43 3
imp 36 44
imp 45 3
s 37
+ 47 0
v n14
v n13
* 49 50
= 48 51
imp 52 3
all 53
imp 54 3
s 30
+ 56 0
* 47 14
s 58
= 57 59
imp 60 3
all 61
imp 62 3
v n4
* 0 59
+ 65 30
= 64 66
imp 67 3
all 68
imp 69 3
imp 70 3
imp 63 71
imp 72 3
* 47 30
s 74
+ 75 0
s 47
* 77 14
s 78
= 76 79
imp 80 3
all 81
imp 82 3
* 0 79
+ 84 74
= 64 85
imp 86 3
all 87
imp 88 3
imp 89 3
imp 83 90
imp 91 3
imp 73 92
imp 55 93
all 94
all 95
s 6
+ 97 0
v n12
v n11
* 99 100
s 101
* 102 30
s 103
= 98 104
imp 105 3
all 106
imp 107 3
* 0 104
+ 109 6
= 37 110
imp 111 3
all 112
imp 113 3
imp 114 3
imp 108 115
imp 116 3
imp 117 3
imp 96 118
imp 119 3
imp 120 3
imp 46 121
imp 122 3
imp 123 3
all 124
imp 125 3
imp 126 3
all 127
imp 128 3
= 48 50
imp 130 3
all 131
imp 132 3
imp 133 93
all 134
all 135
s 64
+ 137 0
s 100
* 139 30
s 140
= 138 141
imp 142 3
all 143
imp 144 3
* 0 141
+ 146 64
= 37 147
imp 148 3
all 149
imp 150 3
imp 151 3
imp 145 152
imp 153 3
imp 154 3
imp 136 155
imp 156 3
imp 157 3
imp 46 158
imp 159 3
imp 160 3
all 161
imp 162 3
imp 163 3
all 164
imp 165 3
= 48 22
imp 167 3
all 168
imp 169 3
imp 170 93
all 171
all 172
s 14
+ 174 0
s 5
* 176 30
s 177
= 175 178
imp 179 3
all 180
imp 181 3
* 0 178
+ 183 14
= 37 184
imp 185 3
all 186
imp 187 3
imp 188 3
imp 182 189
imp 190 3
imp 191 3
imp 173 192
imp 193 3
imp 194 3
imp 46 195
imp 196 3
imp 197 3
all 198
imp 199 3
imp 200 3
all 201
imp 202 3
* 30 0
v n7
* 204 205
= 206 37
imp 207 3
imp 203 208
imp 209 3
imp 210 3
imp 166 211
imp 212 3
imp 213 3
imp 129 214
imp 215 3
imp 216 3
imp 26 217
imp 218 3
imp 219 3
all 220
imp 221 3
imp 222 3
all 223
imp 224 3
imp 225 3
all 226
imp 227 3
imp 228 3
all 229
imp 230 3
imp 21 231
imp 232 3
imp 16 233
imp 234 3
+ 27 0
= 236 7
imp 237 3
all 238
imp 239 3
+ 27 37
* 6 64
= 241 242
imp 240 243
+ 7 0
= 245 27
imp 246 3
all 247
imp 248 3
= 37 1
imp 249 250
imp 251 3
imp 244 252
imp 253 3
= 236 6
imp 255 3
all 256
imp 257 3
+ 27 30
= 259 64
imp 258 260
= 17 27
imp 262 3
all 263
imp 264 3
= 30 1
imp 265 266
imp 267 3
imp 261 268
imp 269 3
= 175 37
imp 271 3
all 272
imp 273 3
imp 274 2
+ 37 0
= 276 14
imp 277 3
all 278
imp 279 3
+ 6 14
= 281 5
= 48 100
imp 283 3
all 284
imp 285 3
imp 286 93
all 287
all 288
s 24
* 290 30
s 291
= 98 292
imp 293 3
all 294
imp 295 3
* 0 292
+ 297 6
= 37 298
imp 299 3
all 300
imp 301 3
imp 302 3
imp 296 303
imp 304 3
imp 305 3
imp 289 306
imp 307 3
imp 308 3
imp 46 309
imp 310 3
imp 311 3
all 312
imp 313 3
imp 314 3
all 315
imp 316 3
v n10
= 48 318
imp 319 3
all 320
imp 321 3
imp 322 93
all 323
all 324
s 22
* 326 30
s 327
= 138 328
imp 329 3
all 330
imp 331 3
* 0 328
+ 333 64
= 37 334
imp 335 3
all 336
imp 337 3
imp 338 3
imp 332 339
imp 340 3
imp 341 3
imp 325 342
imp 343 3
imp 344 3
imp 46 345
imp 346 3
imp 347 3
all 348
imp 349 3
imp 350 3
all 351
imp 352 3
* 204 64
= 354 37
imp 355 3
imp 203 356
imp 357 3
imp 358 3
imp 353 359
imp 360 3
imp 361 3
imp 317 362
imp 363 3
imp 364 3
imp 282 365
imp 366 3
imp 367 3
all 368
imp 369 3
imp 370 3
all 371
imp 372 3
imp 373 3
all 374
imp 375 3
imp 376 3
all 377
imp 378 3
imp 280 379
imp 380 3
imp 275 381
imp 382 3
* 6 0
= 14 384
imp 383 385
imp 270 386
imp 254 387
imp 235 388
all 389
all 390
all 391
all 392
imp 4 393
all 394
all 395"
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
= 446 0
imp 1684 89
* 597 590
s 1686
+ 1687 1
= 1688 590
imp 1689 89
all 1690
imp 1691 89
imp 1692 1028
= 1030 1686
imp 1694 89
all 1695
imp 1696 89
* 1036 798
= 1035 1698
* 1038 1076
= 169 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 297
all 1705
all 1706
* 1047 1084
s 1708
* 1709 5
s 1710
= 1046 1711
imp 1712 89
all 1713
imp 1714 89
* 1 1711
+ 1716 446
= 17 1717
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
imp 1715 1722
imp 1723 89
imp 1724 89
imp 1707 1725
imp 1726 89
imp 1727 89
imp 258 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 1155
imp 1737 89
imp 1738 89
imp 1699 1739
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
imp 1750 89
all 1751
imp 1752 89
imp 1697 1753
imp 1754 89
imp 1693 1755
imp 1756 89
= 313 1686
imp 1758 89
all 1759
imp 1760 89
+ 51 112
= 1762 1520
imp 1761 1763
+ 1686 1
= 1765 51
imp 1766 89
all 1767
imp 1768 89
imp 1769 1527
imp 1770 89
imp 1764 1771
imp 1772 89
= 313 590
imp 1774 89
all 1775
imp 1776 89
= 1642 446
imp 1777 1778
= 1030 51
imp 1780 89
all 1781
imp 1782 89
imp 1783 1651
imp 1784 89
imp 1779 1785
imp 1786 89
imp 1305 191
imp 1372 1272
imp 1789 89
imp 1790 89
imp 1348 1791
imp 1792 89
imp 1793 89
imp 1313 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1311 1808
imp 1809 89
imp 1788 1810
imp 1811 89
* 590 1
= 127 1813
imp 1812 1814
imp 1787 1815
imp 1773 1816
imp 1757 1817
imp 1685 1818
= 590 0
imp 1820 89
* 765 597
s 1822
+ 1823 1
= 1824 597
imp 1825 89
all 1826
imp 1827 89
imp 1828 1684
+ 597 1
= 1830 1822
imp 1831 89
all 1832
imp 1833 89
+ 1036 112
* 1179 1036
= 1835 1836
v n16
* 1838 1038
= 169 1839
imp 1840 89
all 1841
imp 1842 89
imp 1843 297
all 1844
all 1845
s 1537
* 1847 5
s 1848
= 1046 1849
imp 1850 89
all 1851
imp 1852 89
* 1 1849
+ 1854 446
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1853 1860
imp 1861 89
imp 1862 89
imp 1846 1863
imp 1864 89
imp 1865 89
imp 258 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
= 637 1050
imp 1875 89
all 1876
imp 1877 89
+ 1055 127
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1045 1887
imp 1888 89
imp 1889 89
imp 258 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
* 59 798
= 1899 17
imp 1900 89
imp 1146 1901
imp 1902 89
imp 1903 89
imp 1898 1904
imp 1905 89
imp 1906 89
imp 1874 1907
imp 1908 89
imp 1909 89
imp 1837 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1834 1924
imp 1925 89
imp 1829 1926
imp 1927 89
= 313 1822
imp 1929 89
all 1930
imp 1931 89
+ 51 127
= 1933 1686
imp 1932 1934
+ 1822 1
= 1936 51
imp 1937 89
all 1938
imp 1939 89
imp 1940 1028
imp 1941 89
imp 1935 1942
imp 1943 89
= 313 597
imp 1945 89
all 1946
imp 1947 89
= 1660 590
imp 1948 1949
= 1830 51
imp 1951 89
all 1952
imp 1953 89
imp 1954 1306
imp 1955 89
imp 1950 1956
imp 1957 89
= 1046 17
imp 1959 89
all 1960
imp 1961 89
imp 1962 191
= 25 446
imp 1964 89
all 1965
imp 1966 89
= 1177 765
= 1046 1582
imp 1969 89
all 1970
imp 1971 89
+ 1587 446
= 17 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
imp 1972 1978
imp 1979 89
imp 1980 89
imp 1580 1981
imp 1982 89
imp 1983 89
imp 258 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
all 1990
imp 1991 89
imp 1992 1275
imp 1993 89
imp 1994 89
imp 1968 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 1967 2009
imp 2010 89
imp 1963 2011
imp 2012 89
* 597 1
= 446 2014
imp 2013 2015
imp 1958 2016
imp 1944 2017
imp 1928 2018
imp 1821 2019
all 2020
= 597 0
imp 2022 89
s 1535
+ 2024 1
= 2025 765
imp 2026 89
all 2027
imp 2028 89
imp 2029 1820
+ 765 1
= 2031 1535
imp 2032 89
all 2033
imp 2034 89
+ 1179 112
= 2036 1545
v n17
* 2038 1838
= 169 2039
imp 2040 89
all 2041
imp 2042 89
imp 2043 297
all 2044
all 2045
s 1700
* 2047 5
s 2048
= 1046 2049
imp 2050 89
all 2051
imp 2052 89
* 1 2049
+ 2054 446
= 17 2055
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
imp 2053 2060
imp 2061 89
imp 2062 89
imp 2046 2063
imp 2064 89
imp 2065 89
imp 258 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
= 169 1838
imp 2075 89
all 2076
imp 2077 89
imp 2078 297
all 2079
all 2080
s 1076
* 2082 5
s 2083
= 637 2084
imp 2085 89
all 2086
imp 2087 89
* 1 2084
+ 2089 127
= 17 2090
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
imp 2088 2095
imp 2096 89
imp 2097 89
imp 2081 2098
imp 2099 89
imp 2100 89
imp 258 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
* 59 1036
= 2110 17
imp 2111 89
imp 1146 2112
imp 2113 89
imp 2114 89
imp 2109 2115
imp 2116 89
imp 2117 89
imp 2074 2118
imp 2119 89
imp 2120 89
imp 2037 2121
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
imp 2035 2135
imp 2136 89
imp 2030 2137
imp 2138 89
= 313 1535
imp 2140 89
all 2141
imp 2142 89
= 1642 1822
imp 2143 2144
+ 1535 1
= 2146 51
imp 2147 89
all 2148
imp 2149 89
imp 2150 1651
imp 2151 89
imp 2145 2152
imp 2153 89
= 313 765
imp 2155 89
all 2156
imp 2157 89
= 1660 597
imp 2158 2159
= 2031 51
imp 2161 89
all 2162
imp 2163 89
imp 2164 1306
imp 2165 89
imp 2160 2166
imp 2167 89
* 765 1
= 590 2169
imp 1296 2170
imp 2168 2171
imp 2154 2172
imp 2139 2173
imp 2023 2174
all 2175
all 2176
= 765 0
imp 2178 89
s 1698
+ 2180 1
= 2181 798
imp 2182 89
all 2183
imp 2184 89
imp 2185 1527
+ 798 1
= 2187 1698
imp 2188 89
all 2189
imp 2190 89
+ 1084 112
= 2192 1708
v n18
* 2194 2038
= 169 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 297
all 2200
all 2201
s 1839
* 2203 5
s 2204
= 1046 2205
imp 2206 89
all 2207
imp 2208 89
* 1 2205
+ 2210 446
= 17 2211
imp 2212 89
all 2213
imp 2214 89
imp 2215 89
imp 2209 2216
imp 2217 89
imp 2218 89
imp 2202 2219
imp 2220 89
imp 2221 89
imp 258 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 169 2038
imp 2231 89
all 2232
imp 2233 89
imp 2234 297
all 2235
all 2236
s 1038
* 2238 5
s 2239
= 637 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 127
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2237 2254
imp 2255 89
imp 2256 89
imp 258 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 1613
imp 2266 89
imp 2267 89
imp 2230 2268
imp 2269 89
imp 2270 89
imp 2193 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2191 2285
imp 2286 89
imp 2186 2287
imp 2288 89
= 313 1698
imp 2290 89
all 2291
imp 2292 89
= 1642 1535
imp 2293 2294
+ 1698 1
= 2296 51
imp 2297 89
all 2298
imp 2299 89
imp 2300 1651
imp 2301 89
imp 2295 2302
imp 2303 89
= 313 798
imp 2305 89
all 2306
imp 2307 89
= 1660 765
imp 2308 2309
= 2187 51
imp 2311 89
all 2312
imp 2313 89
imp 2314 1306
imp 2315 89
imp 2310 2316
imp 2317 89
* 798 1
= 112 2319
imp 1296 2320
imp 2318 2321
imp 2304 2322
imp 2289 2323
imp 2179 2324
all 2325
all 2326
all 2327
* 1179 446
s 2329
+ 2330 1
= 2331 446
imp 2332 89
all 2333
imp 2334 89
imp 2335 1527
= 1529 2329
imp 2337 89
all 2338
imp 2339 89
* 1076 765
= 1534 2341
v n19
* 2343 1047
= 169 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 297
all 2349
all 2350
* 2038 1179
s 2352
* 2353 5
s 2354
= 1046 2355
imp 2356 89
all 2357
imp 2358 89
* 1 2355
+ 2360 446
= 17 2361
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2359 2366
imp 2367 89
imp 2368 89
imp 2351 2369
imp 2370 89
imp 2371 89
imp 258 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 2380 1616
imp 2381 89
imp 2382 89
imp 2342 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2340 2397
imp 2398 89
imp 2336 2399
imp 2400 89
= 313 2329
imp 2402 89
all 2403
imp 2404 89
* 1036 127
= 1642 2406
imp 2405 2407
+ 2329 1
= 2409 51
imp 2410 89
all 2411
imp 2412 89
imp 2413 1651
imp 2414 89
imp 2408 2415
imp 2416 89
* 1036 1
= 112 2418
imp 1296 2419
imp 1670 2420
imp 2417 2421
imp 2401 2422
imp 1519 2423
all 2424
all 2425
all 2426
all 2427
hyp
spec 1682 446 2429
spec 2428 127 2430
spec 2328 112 2431
spec 2177 17 2432
spec 2021 5 2433
spec 1819 1 2434
mp 1519 2435 2429
mp 1637 2436 2429
mp 1655 2437 2429
mp 1670 2438 2429
mp 1296 2439 2429
intro 2440
intro 2441
intro 2442
intro 2443
gen 2444
gen 2445
gen 2446
gen 2447
intro 2448
gen 2449
gen 2450
intro 2451
= 446 193
imp 2453 89
all 2454
spec 198 127 2429
mp 1519 2456 2429
* 590 5
= 127 2458
* 127 193
* 2458 193
= 2460 2461
* 446 193
* 597 17
* 2464 193
= 2463 2465
= 446 2464
imp 2466 2467
* 590 193
= 2469 221
= 590 5
imp 2470 2471
all 2472
spec 229 127 2429
spec 2473 2458 2474
spec 2468 1 2475
* 2464 1
= 1671 2477
* 446 590
= 2479 1
* 127 168
* 2458 446
* 446 380
= 2483 1
* 1 17
* 2464 590
= 2485 2486
= 1 636
= 636 1
mp 1764 2429 2429
intro 2490
intro 2491
mp 1772 2429 2492
intro 2493
dne 2494
* 765 5
= 313 2496
imp 2497 89
all 2498
imp 2499 89
imp 326 2500
imp 2158 2501
spec 333 590 2429
spec 2502 446 2503
= 0 590
imp 2505 89
= 2 597
imp 2507 89
all 2508
imp 2509 89
= 0 1
imp 2511 89
imp 2512 326
imp 97 2513
spec 210 0 2429
spec 2514 590 2515
spec 97 590 2429
mp 2510 2516 2517
refl 0
law 2519
subst 191 0 590 2429 2520
mp 1820 2429 2521
intro 2522
mp 2506 2518 2523
mp 1948 2504 2524
= 0 446
imp 2526 89
= 2 590
imp 2528 89
all 2529
imp 2530 89
spec 2514 446 2515
spec 97 446 2429
mp 2531 2532 2533
subst 191 0 446 2429 2520
mp 1684 2429 2535
intro 2536
mp 2527 2534 2537
mp 1777 2525 2538
mp 1761 2495 2539
+ 112 51
+ 1 127
= 128 2542
spec 15 112 2429
spec 2543 51 2544
+ 127 51
= 1 2546
= 2546 1
+ 112 0
s 2549
+ 127 0
s 2551
= 2552 193
add0 112
law 2554
refl 2550
law 2556
subst 2553 2549 112 2555 2557
addS 112 0
law 2559
subst 2548 2550 380 2558 2560
refl 2541
law 2562
subst 2547 2541 380 2561 2563
subst 2489 2541 1762 2545 2564
subst 2489 1762 1520 2540 2565
refl 380
law 2567
subst 2488 380 1520 2566 2568
* 1686 17
= 2570 1
* 5 2479
= 1 2486
= 2486 1
* 5 590
* 2575 446
* 17 597
* 2577 590
= 2578 1
* 5 1520
* 17 1686
= 2581 70
* 1 597
= 2014 2583
spec 66 590 2429
spec 2584 446 2585
refl 2580
law 2587
subst 2582 1520 2479 2586 2588
* 2577 1
* 17 2014
= 2590 2591
* 148 1
* 112 59
= 2593 2594
all 2595
spec 86 5 2429
spec 2596 590 2597
spec 2592 446 2598
subst 2579 2580 2572 2589 2599
* 1 590
= 2486 2601
spec 2584 5 2585
refl 2482
law 2604
subst 2602 2458 2575 2603 2605
subst 2574 2576 2572 2600 2606
subst 2573 2482 2572 2607 2605
* 2479 5
* 590 597
* 2610 17
= 2611 1
* 446 2575
* 590 2577
= 2614 1
* 5 446
* 2616 590
* 17 590
* 2618 1
* 17 1813
= 2619 2620
spec 2596 446 2597
spec 2621 590 2622
* 446 5
* 2624 590
* 590 17
* 2626 597
= 2627 2583
= 1813 2601
spec 66 446 2429
spec 2629 5 2630
refl 2625
law 2632
subst 2628 2624 2616 2631 2633
= 1 2627
* 2626 1
* 590 70
= 2636 2637
* 597 5
* 2639 1
* 597 59
= 2640 2641
all 2642
spec 86 446 2429
spec 2643 5 2644
spec 2638 590 2645
subst 2635 2625 2613 2646 2633
subst 2615 2625 2617 2634 2647
subst 2615 2617 2572 2623 2648
* 446 2458
* 590 2464
= 2651 1813
refl 2650
law 2653
subst 2652 2458 2575 2603 2654
* 2610 1
* 590 2014
= 2656 2657
spec 2643 590 2644
spec 2658 5 2659
subst 2612 2650 2613 2655 2660
subst 2612 2613 2572 2649 2661
= 2570 2485
* 1520 5
refl 2664
law 2665
subst 2663 1520 2479 2586 2666
subst 2571 2609 2572 2662 2667
subst 2571 2572 2482 2608 2668
subst 2487 1520 380 2569 2669
* 636 17
= 1 2671
imp 1407 1028
imp 1485 1152
imp 2674 89
imp 2675 89
imp 1449 2676
imp 2677 89
imp 2678 89
imp 1414 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 1412 2693
imp 2694 89
imp 2673 2695
imp 2696 89
= 1046 127
imp 2698 89
all 2699
imp 2700 89
imp 2701 1651
= 128 446
imp 2703 89
all 2704
imp 2705 89
+ 597 112
= 2707 765
= 637 1323
imp 2709 89
all 2710
imp 2711 89
+ 1328 127
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 1320 2721
imp 2722 89
imp 2723 89
imp 258 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
* 59 590
= 2733 17
imp 2734 89
imp 1146 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1992 2741
imp 2742 89
imp 2743 89
imp 2708 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2706 2758
imp 2759 89
imp 2702 2760
imp 2761 89
s 638
+ 2763 1
= 2764 636
imp 2765 89
all 2766
imp 2767 89
imp 2768 191
+ 1022 112
= 2770 1222
= 169 1048
imp 2772 89
all 2773
imp 2774 89
imp 2775 297
all 2776
all 2777
s 1450
* 2779 5
s 2780
= 1046 2781
imp 2782 89
all 2783
imp 2784 89
* 1 2781
+ 2786 446
= 17 2787
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
imp 2785 2792
imp 2793 89
imp 2794 89
imp 2778 2795
imp 2796 89
imp 2797 89
imp 258 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
= 637 1424
imp 2807 89
all 2808
imp 2809 89
+ 1429 127
= 17 2811
imp 2812 89
all 2813
imp 2814 89
imp 2815 89
imp 2810 2816
imp 2817 89
imp 2818 89
imp 1421 2819
imp 2820 89
imp 2821 89
imp 258 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2830 1272
imp 2831 89
imp 2832 89
imp 2806 2833
imp 2834 89
imp 2835 89
imp 2771 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 642 2850
imp 2851 89
imp 2769 2852
imp 2853 89
* 1 380
= 2671 2855
imp 2854 2856
imp 2762 2857
+ 848 1
= 2859 446
imp 2860 89
all 2861
imp 2862 89
imp 2863 1306
= 1529 590
imp 2865 89
all 2866
imp 2867 89
= 1534 798
= 1046 1087
imp 2870 89
all 2871
imp 2872 89
+ 1092 446
= 17 2874
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
imp 2873 2879
imp 2880 89
imp 2881 89
imp 1083 2882
imp 2883 89
imp 2884 89
imp 258 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 1607 1378
imp 2894 89
imp 2895 89
imp 2893 2896
imp 2897 89
imp 2898 89
imp 2869 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2868 2913
imp 2914 89
imp 2864 2915
imp 2916 89
s 848
+ 2918 1
= 2919 638
imp 2920 89
all 2921
imp 2922 89
imp 2923 191
= 1046 848
imp 2925 89
all 2926
imp 2927 89
+ 1222 112
= 2929 1187
= 169 2082
imp 2931 89
all 2932
imp 2933 89
imp 2934 297
all 2935
all 2936
s 1085
* 2938 5
s 2939
= 1046 2940
imp 2941 89
all 2942
imp 2943 89
* 1 2940
+ 2945 446
= 17 2946
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
imp 2944 2951
imp 2952 89
imp 2953 89
imp 2937 2954
imp 2955 89
imp 2956 89
imp 258 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
= 637 2781
imp 2966 89
all 2967
imp 2968 89
+ 2786 127
= 17 2970
imp 2971 89
all 2972
imp 2973 89
imp 2974 89
imp 2969 2975
imp 2976 89
imp 2977 89
imp 2778 2978
imp 2979 89
imp 2980 89
imp 258 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 1272
imp 2990 89
imp 2991 89
imp 2965 2992
imp 2993 89
imp 2994 89
imp 2930 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 2928 3009
imp 3010 89
imp 2924 3011
imp 3012 89
* 1 636
= 952 3014
imp 3013 3015
imp 2917 3016
all 3017
= 1023 112
imp 3019 89
all 3020
imp 3021 89
imp 3022 1306
= 113 597
imp 3024 89
all 3025
imp 3026 89
= 1312 1036
imp 1075 1381
imp 3029 89
imp 3030 89
imp 3028 3031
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
imp 3027 3045
imp 3046 89
imp 3023 3047
imp 3048 89
s 1022
+ 3050 1
= 3051 380
imp 3052 89
all 3053
imp 3054 89
imp 3055 191
= 740 1022
imp 3057 89
all 3058
imp 3059 89
= 1413 1321
= 169 2238
imp 3062 89
all 3063
imp 3064 89
imp 3065 297
all 3066
all 3067
s 1048
* 3069 5
s 3070
= 1046 3071
imp 3072 89
all 3073
imp 3074 89
* 1 3071
+ 3076 446
= 17 3077
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
imp 3075 3082
imp 3083 89
imp 3084 89
imp 3068 3085
imp 3086 89
imp 3087 89
imp 258 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 1488
imp 3097 89
imp 3098 89
imp 3061 3099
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
imp 3060 3113
imp 3114 89
imp 3056 3115
imp 3116 89
= 1120 1511
imp 3117 3118
imp 3049 3119
all 3120
all 3121
spec 1517 112 2429
spec 3122 17 3123
spec 3018 5 3124
spec 2858 127 3125
mp 1402 3126 2429
= 2764 5
imp 3128 89
all 3129
imp 3130 89
imp 3131 1684
= 8 638
imp 3133 89
all 3134
imp 3135 89
+ 127 112
= 3137 1222
= 169 798
imp 3139 89
all 3140
imp 3141 89
imp 3142 297
all 3143
all 3144
* 1022 5
s 3146
= 637 3147
imp 3148 89
all 3149
imp 3150 89
* 1 3147
+ 3152 127
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3151 3158
imp 3159 89
imp 3160 89
imp 3145 3161
imp 3162 89
imp 3163 89
imp 258 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 1904
imp 3173 89
imp 3174 89
imp 2806 3175
imp 3176 89
imp 3177 89
imp 3138 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3136 3192
imp 3193 89
imp 3132 3194
imp 3195 89
= 1 380
= 380 1
mp 1779 2429 2429
intro 3199
intro 3200
mp 1786 2429 3201
intro 3202
dne 3203
mp 1777 3204 2538
+ 17 51
+ 1 112
= 113 3207
spec 15 17 2429
spec 3208 51 3209
= 1 2541
= 2541 1
+ 17 0
s 3213
= 2550 193
add0 17
law 3216
refl 3214
law 3218
subst 3215 3213 17 3217 3219
addS 17 0
law 3221
subst 3212 3214 168 3220 3222
refl 3206
law 3224
subst 3211 3206 168 3223 3225
subst 3198 3206 1642 3210 3226
subst 3198 1642 446 3205 3227
refl 168
law 3229
subst 3197 168 446 3228 3230
= 7 597
imp 3232 89
all 3233
imp 3234 89
imp 3235 1684
= 1830 5
imp 3237 89
all 3238
imp 3239 89
= 1835 127
= 1046 3147
imp 3242 89
all 3243
imp 3244 89
+ 3152 446
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3245 3251
imp 3252 89
imp 3253 89
imp 3145 3254
imp 3255 89
imp 3256 89
imp 258 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3265 1907
imp 3266 89
imp 3267 89
imp 3241 3268
imp 3269 89
imp 3270 89
all 3271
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
imp 3240 3282
imp 3283 89
imp 3236 3284
imp 3285 89
subst 3286 1520 380 2569 2429
subst 3196 446 168 3231 3287
mp 2697 3127 3288
refl 1510
law 3290
subst 2672 1510 2481 3289 3291
subst 2484 1510 2482 2670 3292
= 2479 1671
* 127 446
refl 3295
law 3296
subst 3294 446 168 3231 3297
subst 2480 2481 2482 3293 3298
subst 2478 446 193 2429 3299
mp 2462 2476 3300
mp 2459 2429 3301
intro 3302
gen 3303
mp 2455 2457 3304
intro 3305
dne 3306
mp 1672 2429 3307
intro 3308
= 127 1
= 0 64
= 1 590
refl 446
law 3313
subst 3312 446 0 2429 3314
* 0 5
= 1 3316
spec 49 1 2429
refl 48
law 3319
subst 3317 48 0 3318 3320
subst 3311 0 446 3315 3321
imp 1692 191
imp 1112 1272
imp 3324 89
imp 3325 89
imp 1736 3326
imp 3327 89
imp 3328 89
imp 1699 3329
imp 3330 89
imp 3331 89
all 3332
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
imp 1697 3343
imp 3344 89
imp 3323 3345
imp 3346 89
imp 3347 191
imp 1692 3348
= 1824 17
imp 3350 89
all 3351
imp 3352 89
imp 3353 191
= 25 1822
imp 3355 89
all 3356
imp 3357 89
= 1177 1836
imp 1874 1275
imp 3360 89
imp 3361 89
imp 3359 3362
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
imp 3358 3376
imp 3377 89
imp 3354 3378
imp 3379 89
imp 3380 191
imp 3353 3381
all 3382
spec 1300 1643 2429
spec 3383 127 3384
spec 3349 112 3385
= 7 590
imp 3387 89
all 3388
imp 3389 89
= 1 1520
* 1 446
= 3392 0
spec 49 127 2429
subst 3393 0 446 3315 3394
refl 1643
law 3396
subst 3391 1643 0 3395 3397
= 0 127
imp 3399 89
= 2 446
imp 3401 89
all 3402
imp 3403 89
spec 2514 127 2515
spec 97 127 2429
mp 3404 3405 3406
subst 191 0 127 2429 2520
mp 1028 2429 3408
intro 3409
mp 3400 3407 3410
subst 3390 0 1643 3398 3411
mp 1526 3386 3412
mp 1637 3413 2429
subst 3310 0 1671 3322 3414
mp 1672 2429 3415
intro 3416
mp 1685 3309 3417
intro 3418
dne 3419
intro 3420
intro 3421
intro 3422
intro 3423
intro 3424
gen 3425
gen 3426
gen 3427
gen 3428
gen 3429
gen 3430
mp 1683 2452 3431
intro 3432
imp 1305 89
= 1046 5
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
= 8 446
imp 3440 89
all 3441
imp 3442 89
imp 3439 3443
spec 240 112 2429
spec 3444 17 3445
mp 3434 3446 2429
* 5 380
= 2671 3448
= 740 1224
imp 3450 89
all 3451
imp 3452 89
+ 1229 112
= 17 3454
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
imp 3453 3459
imp 3460 89
imp 3461 89
imp 1221 3462
imp 3463 89
imp 3464 89
imp 258 3465
imp 3466 89
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
all 3474
spec 892 127 2429
* 638 112
* 17 636
= 3477 3478
* 848 127
* 112 638
= 3480 3481
imp 1146 89
all 3483
spec 892 17 2429
* 1022 446
* 127 848
= 3486 3487
= 69 193
imp 3489 89
all 3490
= 59 0
imp 3492 89
spec 198 59 2429
= 0 59
imp 326 2512
spec 189 0 2429
spec 3496 59 3497
= 313 148
imp 3499 89
all 3500
imp 3501 89
imp 326 3502
imp 571 3503
spec 333 5 2429
spec 3504 1 3505
= 740 1323
imp 3507 89
all 3508
imp 3509 89
+ 1328 112
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
imp 1320 3519
imp 3520 89
imp 3521 89
imp 258 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3530 326
spec 991 590 2429
spec 3531 5 3532
mp 1372 3533 2429
mp 322 3506 3534
= 740 3147
imp 3536 89
all 3537
imp 3538 89
+ 3152 112
= 17 3540
imp 3541 89
all 3542
imp 3543 89
imp 3544 89
imp 3539 3545
imp 3546 89
imp 3547 89
imp 3145 3548
imp 3549 89
imp 3550 89
imp 258 3551
imp 3552 89
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
all 3557
imp 3558 89
imp 3559 326
spec 991 112 2429
spec 3560 1 3561
mp 1146 3562 2429
mp 326 3535 3563
mp 330 3498 3564
= 1 69
refl 59
law 3567
subst 3566 59 0 2429 3568
mp 3495 3565 3569
intro 3570
mp 3493 3494 3571
* 1222 590
* 446 1022
= 3573 3574
* 3573 193
* 3574 193
= 3576 3577
* 1187 597
* 3579 193
* 590 1222
* 3581 193
= 3580 3582
= 3579 3581
imp 3583 3584
* 1321 765
* 3586 193
= 3587 221
= 3586 5
imp 3588 3589
all 3590
spec 229 3573 2429
spec 3591 3574 3592
spec 3585 1 3593
* 3579 1
* 3581 1
= 3595 3596
* 3579 430
= 3598 1
* 69 590
* 1222 3600
* 3574 69
* 430 597
* 1187 3603
= 3604 1
* 1222 112
* 1187 127
= 3607 1
* 1022 17
* 3609 5
* 3610 446
* 3606 17
* 3612 590
= 3613 1
* 17 446
* 5 3615
* 446 597
* 17 3617
* 5 3618
+ 3616 3619
* 3581 430
= 1 3621
= 3621 1
+ 446 3617
* 5 17
* 3624 3625
* 590 765
+ 590 3627
* 17 112
* 3628 3629
= 3630 1
* 446 3625
* 3617 3625
+ 3632 3633
* 590 3629
* 3627 3629
+ 3635 3636
= 3637 1
+ 3616 3633
* 112 590
* 17 3640
+ 3641 3636
+ 3641 1
= 3642 3643
= 3636 1
* 5 2577
* 446 3646
* 112 765
* 17 3648
* 590 3649
= 3650 1
* 446 2577
* 5 3652
* 590 3648
* 17 3654
= 3655 70
= 3654 1
* 3615 597
* 3640 1
* 112 1813
= 3659 3660
* 127 5
* 3662 1
* 127 59
= 3663 3664
all 3665
spec 86 17 2429
spec 3666 446 3667
spec 3661 597 3668
* 446 17
* 3670 597
* 590 112
* 3672 765
* 1 765
= 3673 3674
spec 2629 17 2630
refl 3671
law 3677
subst 3675 3670 3615 3676 3678
= 1 3673
* 3672 1
* 590 335
= 3681 3682
spec 2643 17 2644
spec 3683 597 3684
subst 3680 3671 3652 3685 3678
subst 3657 3671 3658 3679 3686
subst 3657 3658 3618 3669 3687
refl 3653
law 3689
subst 3656 3652 3618 3688 3690
* 2616 2577
spec 2621 2577 2622
* 2624 2577
* 2626 3648
* 1 3648
= 3695 3696
refl 3694
law 3698
subst 3697 2624 2616 2631 3699
= 1 3695
spec 2638 2577 2645
subst 3701 3694 3647 3702 3699
subst 3651 3694 3692 3700 3703
subst 3651 3692 3653 3693 3704
subst 3651 3653 3619 3691 3705
* 597 3625
* 446 3707
* 765 3629
* 590 3709
= 3710 1813
= 3709 1
* 5 2464
* 765 112
* 17 3714
= 3715 70
= 2169 3674
spec 66 597 2429
spec 3717 17 3718
refl 3713
law 3720
subst 3716 2464 2577 3719 3721
* 5 597
* 3723 17
* 17 765
* 3725 1
* 17 2169
= 3726 3727
spec 2596 597 2597
spec 3728 17 3729
* 2639 17
* 765 17
* 3732 112
* 1 112
= 3733 3734
spec 3717 5 3718
refl 3731
law 3737
subst 3735 2639 3723 3736 3738
= 1 3733
* 3732 1
* 765 70
= 3741 3742
* 798 5
* 3744 1
* 798 59
= 3745 3746
all 3747
spec 86 597 2429
spec 3748 5 3749
spec 3743 17 3750
subst 3740 3731 3707 3751 3738
subst 3712 3731 3724 3739 3752
subst 3712 3724 3713 3730 3753
subst 3712 3713 3646 3722 3754
refl 3708
law 3756
subst 3711 3707 3646 3755 3757
* 3627 1
* 590 2169
= 3759 3760
spec 2643 597 2644
spec 3761 3625 3762
subst 3645 3708 3647 3758 3763
subst 3645 3647 3619 3706 3764
refl 3639
law 3766
subst 3644 3633 3619 3765 3767
+ 1 3636
= 3637 3769
= 3635 1
* 5 3670
* 17 3672
= 3773 70
refl 3772
law 3775
subst 3774 3670 3615 3676 3776
* 2616 17
spec 2621 17 2622
* 2624 17
* 2626 112
= 3781 3734
refl 3780
law 3783
subst 3782 2624 2616 2631 3784
= 1 3781
spec 2638 17 2645
subst 3786 3780 3632 3787 3784
subst 3771 3780 3778 3785 3788
subst 3771 3778 3772 3779 3789
subst 3771 3772 3616 3777 3790
refl 3634
law 3792
subst 3770 3632 3616 3791 3793
subst 3638 3639 3620 3768 3794
* 3628 1
+ 1813 3759
= 3796 3797
+ 597 5
* 3799 1
+ 2014 59
= 3800 3801
all 3802
spec 80 446 2429
spec 3803 3617 3804
spec 3798 3625 3805
subst 3631 3634 3620 3795 3806
* 3624 69
* 3628 430
= 3809 3796
= 335 3734
spec 66 17 2429
spec 3811 5 3812
refl 3808
law 3814
subst 3810 69 3625 3813 3815
* 1 430
= 3621 3817
= 3581 1
+ 51 597
* 446 3820
+ 51 765
* 590 3822
= 3823 1
* 446 51
+ 3825 3617
* 590 51
+ 3827 3627
+ 1 3627
= 3828 3829
spec 53 446 2429
refl 3826
law 3832
subst 3830 3825 446 3831 3833
* 590 313
+ 3827 1813
= 3835 3836
* 597 8
+ 2639 2014
= 3838 3839
all 3840
spec 74 446 2429
spec 3841 51 3842
spec 3837 597 3843
subst 3824 3826 3624 3834 3844
= 3581 1813
= 1222 1
+ 597 51
+ 1 765
= 2031 3849
spec 15 597 2429
spec 3850 51 3851
+ 765 51
= 1 3853
= 3853 1
+ 597 0
s 3856
+ 765 0
s 3858
= 3859 193
add0 597
law 3861
refl 3857
law 3863
subst 3860 3856 597 3862 3864
addS 597 0
law 3866
subst 3855 3857 1022 3865 3867
refl 3848
law 3869
subst 3854 3848 1022 3868 3870
subst 3847 3848 3820 3852 3871
refl 3574
law 3873
subst 3846 1022 3820 3872 3874
subst 3819 3821 3624 3845 3875
refl 3602
law 3877
subst 3818 3574 3624 3876 3878
subst 3623 3808 3626 3816 3879
subst 3623 3626 3620 3807 3880
subst 3622 3602 3620 3881 3878
+ 3625 3646
* 3883 446
+ 3629 3649
* 3885 590
= 3886 1
* 3625 446
* 3646 446
+ 3888 3889
* 3629 590
* 3649 590
+ 3891 3892
= 3893 1
+ 3616 3889
+ 3641 3892
= 3896 3643
= 3892 1
* 2577 446
* 5 3899
* 3648 590
* 17 3901
= 3902 70
= 3901 1
* 597 446
* 17 3905
* 765 590
* 112 3907
= 3908 335
spec 3717 446 3718
refl 3906
law 3911
subst 3909 3905 3617 3910 3912
* 3648 1
* 112 2169
= 3914 3915
spec 3666 597 3667
spec 3916 446 3917
subst 3904 3906 3618 3913 3918
refl 3900
law 3920
subst 3903 3899 3618 3919 3921
* 3649 1
* 17 3914
= 3923 3924
spec 2596 2577 2597
spec 3925 446 3926
subst 3898 3900 3619 3922 3927
refl 3895
law 3929
subst 3897 3889 3619 3928 3930
+ 1 3892
= 3893 3932
* 3629 1
* 17 335
= 3934 3935
spec 2596 17 2597
spec 3936 446 3937
refl 3890
law 3939
subst 3933 3888 3616 3938 3940
subst 3894 3895 3620 3931 3941
* 3885 1
+ 3934 3923
= 3943 3944
* 112 127
+ 3946 5
* 3947 1
* 3946 1
+ 3949 59
= 3948 3950
all 3951
spec 80 3625 2429
spec 3952 3646 3953
spec 3945 446 3954
subst 3887 3890 3620 3942 3955
= 3613 2601
= 3612 1
+ 17 2577
* 3959 5
+ 112 3648
* 3961 17
= 3962 1
* 2577 5
+ 69 3964
* 3648 17
+ 430 3966
= 3967 1
+ 3625 3964
+ 3629 3966
+ 3629 1
= 3970 3971
= 3966 1
* 17 3723
* 112 3725
= 3975 1
* 3625 597
spec 3936 597 3937
* 69 597
* 430 765
= 3980 3674
refl 3979
law 3982
subst 3981 69 3625 3813 3983
= 1 3980
* 430 1
* 112 70
= 3986 3987
spec 3666 5 3667
spec 3988 597 3989
subst 3985 3979 3974 3990 3983
subst 3976 3979 3977 3984 3991
subst 3976 3977 3646 3978 3992
* 17 2639
* 112 3732
= 3995 335
refl 3994
law 3997
subst 3996 2639 3723 3736 3998
spec 3916 5 3917
subst 3973 3994 3974 3999 4000
subst 3973 3974 3646 3993 4001
refl 3969
law 4003
subst 3972 3964 3646 4002 4004
+ 1 3966
= 3967 4006
refl 3965
law 4008
subst 4007 69 3625 3813 4009
subst 3968 3969 3883 4005 4010
* 3961 1
+ 335 3914
= 4012 4013
+ 127 5
* 4015 1
* 127 1
+ 4017 59
= 4016 4018
all 4019
spec 80 17 2429
spec 4020 2577 4021
spec 4014 5 4022
subst 3963 3965 3883 4011 4023
= 3612 2485
= 3606 1
* 3820 17
* 3822 112
= 4028 1
* 51 17
+ 4030 2464
* 51 112
+ 4032 3714
= 4033 1
+ 17 2464
+ 112 3714
= 4036 113
refl 4035
law 4038
subst 4037 2464 2577 3719 4039
+ 1 3714
= 4033 4041
spec 56 17 2429
refl 4031
law 4044
subst 4042 4030 17 4043 4045
subst 4034 4035 3959 4040 4046
* 3822 1
+ 55 2169
= 4048 4049
* 1660 1
+ 55 59
= 4051 4052
all 4053
spec 80 51 2429
spec 4054 597 4055
spec 4050 17 4056
subst 4029 4031 3959 4047 4057
= 3606 3734
refl 3609
law 4060
subst 4059 1022 3820 3872 4061
subst 4026 4027 3959 4058 4062
refl 3610
law 4064
subst 4025 3609 3959 4063 4065
subst 3958 3960 3883 4024 4066
refl 3611
law 4068
subst 3957 3610 3883 4067 4069
subst 3614 3884 3620 3956 4070
subst 3614 3620 3602 3882 4071
= 1 3613
* 1321 446
s 4074
+ 4075 1
= 4076 1424
imp 4077 89
all 4078
imp 4079 89
+ 1429 4074
= 17 4081
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
imp 4080 4086
imp 4087 89
imp 4088 89
imp 1421 4089
imp 4090 89
imp 4091 89
imp 258 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
* 1450 590
s 4101
+ 4102 1
= 4103 2781
imp 4104 89
all 4105
imp 4106 89
+ 2786 4101
= 17 4108
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
imp 4107 4113
imp 4114 89
imp 4115 89
imp 2778 4116
imp 4117 89
imp 4118 89
imp 258 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
+ 1022 127
= 4128 1222
+ 1458 1
= 4130 1222
imp 4131 89
all 4132
imp 4133 89
imp 4134 1684
+ 1222 1
= 4136 1187
imp 4137 89
all 4138
imp 4139 89
+ 1450 112
= 4141 1085
s 2038
= 169 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 297
all 4148
all 4149
s 2238
* 4151 5
s 4152
= 1046 4153
imp 4154 89
all 4155
imp 4156 89
* 1 4153
+ 4158 446
= 17 4159
imp 4160 89
all 4161
imp 4162 89
imp 4163 89
imp 4157 4164
imp 4165 89
imp 4166 89
imp 4150 4167
imp 4168 89
imp 4169 89
imp 258 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
s 1838
= 169 4179
imp 4180 89
all 4181
imp 4182 89
imp 4183 297
all 4184
all 4185
s 2082
* 4187 5
s 4188
= 637 4189
imp 4190 89
all 4191
imp 4192 89
* 1 4189
+ 4194 127
= 17 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
imp 4193 4200
imp 4201 89
imp 4202 89
imp 4186 4203
imp 4204 89
imp 4205 89
imp 258 4206
imp 4207 89
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 1904
imp 4215 89
imp 4216 89
imp 4178 4217
imp 4218 89
imp 4219 89
imp 4142 4220
imp 4221 89
imp 4222 89
all 4223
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
imp 4140 4234
imp 4235 89
imp 4135 4236
imp 4237 89
+ 1422 1
= 4239 1187
imp 4240 89
all 4241
imp 4242 89
imp 4243 1820
+ 1187 1
= 4245 1321
imp 4246 89
all 4247
imp 4248 89
+ 1085 112
= 4250 1048
s 2194
= 169 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 297
all 4257
all 4258
s 4179
* 4260 5
s 4261
= 1046 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 446
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 4259 4276
imp 4277 89
imp 4278 89
imp 258 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
= 637 4153
imp 4288 89
all 4289
imp 4290 89
+ 4158 127
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4291 4297
imp 4298 89
imp 4299 89
imp 4150 4300
imp 4301 89
imp 4302 89
imp 258 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 2115
imp 4312 89
imp 4313 89
imp 4287 4314
imp 4315 89
imp 4316 89
imp 4251 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4322 89
all 4323
imp 4324 89
imp 4325 89
all 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4249 4331
imp 4332 89
imp 4244 4333
imp 4334 89
+ 1222 446
= 4336 1187
* 1085 597
s 4338
+ 4339 1
= 4340 2940
imp 4341 89
all 4342
imp 4343 89
+ 2945 4338
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 2937 4353
imp 4354 89
imp 4355 89
imp 258 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
* 3606 1
* 4365 590
= 4366 3607
imp 3473 4367
imp 4127 4368
imp 4364 4369
imp 4337 4370
imp 4335 4371
+ 2779 1
= 4373 1321
imp 4374 89
all 4375
imp 4376 89
imp 4377 2022
+ 1321 1
= 4379 1450
imp 4380 89
all 4381
imp 4382 89
+ 1048 112
= 4384 2082
s 2343
= 169 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 297
all 4391
all 4392
s 4143
* 4394 5
s 4395
= 1046 4396
imp 4397 89
all 4398
imp 4399 89
* 1 4396
+ 4401 446
= 17 4402
imp 4403 89
all 4404
imp 4405 89
imp 4406 89
imp 4400 4407
imp 4408 89
imp 4409 89
imp 4393 4410
imp 4411 89
imp 4412 89
imp 258 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
= 637 4262
imp 4422 89
all 4423
imp 4424 89
+ 4267 127
= 17 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4425 4431
imp 4432 89
imp 4433 89
imp 4259 4434
imp 4435 89
imp 4436 89
imp 258 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
* 59 1179
= 4446 17
imp 4447 89
imp 1146 4448
imp 4449 89
imp 4450 89
imp 4445 4451
imp 4452 89
imp 4453 89
imp 4421 4454
imp 4455 89
imp 4456 89
imp 4385 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4383 4471
imp 4472 89
imp 4378 4473
imp 4474 89
+ 1187 590
= 4476 1321
* 1048 765
s 4478
+ 4479 1
= 4480 3071
imp 4481 89
all 4482
imp 4483 89
+ 3076 4478
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 3068 4493
imp 4494 89
imp 4495 89
imp 258 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
= 637 2940
imp 4505 89
all 4506
imp 4507 89
+ 2945 127
= 17 4509
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
imp 4508 4514
imp 4515 89
imp 4516 89
imp 2937 4517
imp 4518 89
imp 4519 89
imp 258 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
= 740 1189
imp 4529 89
all 4530
imp 4531 89
+ 1194 112
= 17 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4532 4538
imp 4539 89
imp 4540 89
imp 1186 4541
imp 4542 89
imp 4543 89
imp 258 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
= 1608 4074
imp 4552 4553
imp 4528 4554
imp 4504 4555
imp 4477 4556
imp 4475 4557
all 4558
+ 2938 1
= 4560 1450
imp 4561 89
all 4562
imp 4563 89
imp 4564 2178
+ 1450 1
= 4566 1085
imp 4567 89
all 4568
imp 4569 89
+ 2082 112
= 4571 2238
v n20
s 4573
= 169 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 297
all 4579
all 4580
s 4252
* 4582 5
s 4583
= 1046 4584
imp 4585 89
all 4586
imp 4587 89
* 1 4584
+ 4589 446
= 17 4590
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
imp 4588 4595
imp 4596 89
imp 4597 89
imp 4581 4598
imp 4599 89
imp 4600 89
imp 258 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
= 637 4396
imp 4610 89
all 4611
imp 4612 89
+ 4401 127
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4613 4619
imp 4620 89
imp 4621 89
imp 4393 4622
imp 4623 89
imp 4624 89
imp 258 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 59 1084
= 4634 17
imp 4635 89
imp 1146 4636
imp 4637 89
imp 4638 89
imp 4633 4639
imp 4640 89
imp 4641 89
imp 4609 4642
imp 4643 89
imp 4644 89
imp 4572 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4570 4659
imp 4660 89
imp 4565 4661
imp 4662 89
+ 1321 597
= 4664 1450
= 1046 4189
imp 4666 89
all 4667
imp 4668 89
+ 4194 446
= 17 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4669 4675
imp 4676 89
imp 4677 89
imp 4186 4678
imp 4679 89
imp 4680 89
imp 258 4681
imp 4682 89
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
= 637 3071
imp 4690 89
all 4691
imp 4692 89
+ 3076 127
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4693 4699
imp 4700 89
imp 4701 89
imp 3068 4702
imp 4703 89
imp 4704 89
imp 258 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 3530 1148
imp 4713 4714
imp 4689 4715
imp 4665 4716
imp 4663 4717
all 4718
all 4719
+ 3069 1
= 4721 1085
imp 4722 89
all 4723
imp 4724 89
= 798 0
imp 4725 4726
+ 1085 1
= 4728 1048
imp 4729 89
all 4730
imp 4731 89
+ 2238 112
= 4733 4179
v n21
s 4735
= 169 4736
imp 4737 89
all 4738
imp 4739 89
imp 4740 297
all 4741
all 4742
s 4386
* 4744 5
s 4745
= 1046 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 446
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
imp 4743 4760
imp 4761 89
imp 4762 89
imp 258 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
= 637 4584
imp 4772 89
all 4773
imp 4774 89
+ 4589 127
= 17 4776
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
imp 4775 4781
imp 4782 89
imp 4783 89
imp 4581 4784
imp 4785 89
imp 4786 89
imp 258 4787
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
* 59 1047
= 4796 17
imp 4797 89
imp 1146 4798
imp 4799 89
imp 4800 89
imp 4795 4801
imp 4802 89
imp 4803 89
imp 4771 4804
imp 4805 89
imp 4806 89
imp 4734 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4732 4821
imp 4822 89
imp 4727 4823
imp 4824 89
imp 1146 1900
imp 4214 4826
imp 4178 4827
imp 4142 4828
imp 4825 4829
all 4830
all 4831
all 4832
+ 4187 1
= 4834 1048
imp 4835 89
all 4836
imp 4837 89
imp 4838 1028
+ 1048 1
= 4840 2082
imp 4841 89
all 4842
imp 4843 89
+ 4179 112
= 4845 4143
v n22
s 4847
= 169 4848
imp 4849 89
all 4850
imp 4851 89
imp 4852 297
all 4853
all 4854
s 4574
* 4856 5
s 4857
= 1046 4858
imp 4859 89
all 4860
imp 4861 89
* 1 4858
+ 4863 446
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4862 4869
imp 4870 89
imp 4871 89
imp 4855 4872
imp 4873 89
imp 4874 89
imp 258 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 637 4746
imp 4884 89
all 4885
imp 4886 89
+ 4751 127
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 89
imp 4743 4896
imp 4897 89
imp 4898 89
imp 258 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 1152
imp 4908 89
imp 4909 89
imp 4883 4910
imp 4911 89
imp 4912 89
imp 4846 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4844 4927
imp 4928 89
imp 4839 4929
imp 4930 89
imp 4311 1252
imp 4287 4932
imp 4251 4933
imp 4931 4934
all 4935
all 4936
all 4937
all 4938
+ 4151 1
= 4940 590
imp 4941 89
all 4942
imp 4943 89
imp 4944 1028
= 1030 2238
imp 4946 89
all 4947
imp 4948 89
= 1035 4252
v n23
s 4951
= 169 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 297
all 4957
all 4958
s 4736
* 4960 5
s 4961
= 1046 4962
imp 4963 89
all 4964
imp 4965 89
* 1 4962
+ 4967 446
= 17 4968
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4966 4973
imp 4974 89
imp 4975 89
imp 4959 4976
imp 4977 89
imp 4978 89
imp 258 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 1155
imp 4988 89
imp 4989 89
imp 4950 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 4949 5004
imp 5005 89
imp 4945 5006
imp 5007 89
= 1177 2082
imp 4421 1253
imp 5009 5010
imp 5008 5011
all 5012
all 5013
all 5014
all 5015
all 5016
spec 1262 1222 2429
spec 5017 1022 5018
spec 4939 446 5019
spec 4833 127 5020
spec 4720 3606 5021
spec 4559 3609 5022
spec 4372 5 5023
mp 4238 5024 2429
= 4336 1
+ 597 127
s 5027
+ 765 446
s 5029
= 5030 193
refl 5028
law 5032
subst 5031 5027 765 2429 5033
+ 127 597
+ 51 5035
= 1 5030
= 5030 1
+ 5035 51
+ 446 765
+ 5040 51
= 5041 1
+ 127 3820
+ 446 313
+ 51 1529
= 5044 5045
+ 590 8
+ 5 1030
= 5047 5048
all 5049
spec 34 127 2429
spec 5050 51 5051
spec 5046 597 5052
+ 127 3848
+ 446 3853
= 5055 1529
refl 5054
law 5057
subst 5056 3848 3820 3852 5058
+ 5040 1
+ 446 2031
= 5060 5061
+ 590 5
+ 5063 1
= 5064 5047
all 5065
spec 23 127 2429
spec 5066 597 5067
spec 5062 51 5068
subst 5042 5054 5043 5059 5069
subst 5042 5043 5036 5053 5070
s 5035
= 1 5041
+ 5035 0
s 5074
+ 5040 0
s 5076
= 5077 193
add0 5035
law 5079
refl 5075
law 5081
subst 5078 5074 5035 5080 5082
addS 5035 0
law 5084
subst 5042 5075 5072 5083 5085
refl 5039
law 5087
subst 5073 5039 5072 5086 5088
spec 3850 127 3851
subst 5031 5027 5035 5090 5033
subst 5038 5072 5039 5089 5091
subst 5038 5039 5036 5071 5092
subst 5037 5028 5036 5093 5033
+ 3820 127
+ 3822 446
= 5096 1
+ 51 5027
+ 51 5029
= 5099 313
refl 5098
law 5101
subst 5100 5027 5035 5090 5102
+ 3822 1
+ 51 2031
= 5104 5105
+ 1660 1
+ 51 8
= 5107 5108
all 5109
spec 23 51 2429
spec 5110 597 5111
spec 5106 127 5112
subst 5097 5098 5036 5103 5113
+ 1 446
= 4336 5115
refl 4128
law 5117
subst 5116 1022 3820 3872 5118
subst 5026 5095 5036 5114 5119
subst 5026 5036 5028 5094 5120
subst 5026 5028 1222 5034 5121
mp 4129 5025 5122
= 2859 1582
imp 5124 89
all 5125
imp 5126 89
+ 1587 590
= 17 5128
imp 5129 89
all 5130
imp 5131 89
imp 5132 89
imp 5127 5133
imp 5134 89
imp 5135 89
imp 1580 5136
imp 5137 89
imp 5138 89
imp 258 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
= 740 1087
imp 5148 89
all 5149
imp 5150 89
+ 1092 112
= 17 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
imp 5159 89
imp 1083 5160
imp 5161 89
imp 5162 89
imp 258 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
* 1085 112
s 5172
+ 5173 1
= 5174 2940
imp 5175 89
all 5176
imp 5177 89
+ 2945 5172
= 17 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5178 5184
imp 5185 89
imp 5186 89
imp 2937 5187
imp 5188 89
imp 5189 89
imp 258 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5171 5198
spec 888 765 2429
spec 5199 112 5200
mp 5147 5201 2429
mp 4127 5123 5202
= 740 1582
imp 5204 89
all 5205
imp 5206 89
+ 1587 112
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 89
imp 1580 5216
imp 5217 89
imp 5218 89
imp 258 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
* 1450 112
s 5228
+ 5229 1
= 5230 2781
imp 5231 89
all 5232
imp 5233 89
+ 2786 5228
= 17 5235
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
imp 5234 5240
imp 5241 89
imp 5242 89
imp 2778 5243
imp 5244 89
imp 5245 89
imp 258 5246
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
all 5252
imp 5253 89
imp 5227 5254
spec 888 597 2429
spec 5255 17 5256
mp 1348 5257 2429
mp 4100 5203 5258
mp 3172 5259 2429
subst 4073 3611 3606 5260 4069
subst 3608 3611 3602 4072 5261
* 1187 1
= 3604 5263
= 5027 765
= 4245 765
imp 5266 89
all 5267
imp 5268 89
imp 5269 1820
= 2031 798
imp 5271 89
all 5272
imp 5273 89
= 2036 1084
= 1046 2240
imp 5276 89
all 5277
imp 5278 89
+ 2245 446
= 17 5280
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
imp 5279 5285
imp 5286 89
imp 5287 89
imp 2237 5288
imp 5289 89
imp 5290 89
imp 258 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 2118
imp 5300 89
imp 5301 89
imp 5275 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 5274 5316
imp 5317 89
imp 5270 5318
imp 5319 89
= 4379 798
imp 5321 89
all 5322
imp 5323 89
imp 5324 2022
= 2187 1036
imp 5326 89
all 5327
imp 5328 89
= 2192 1047
= 169 2194
imp 5331 89
all 5332
imp 5333 89
imp 5334 297
all 5335
all 5336
* 4179 5
s 5338
= 1046 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 446
= 17 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
imp 5352 89
imp 5337 5353
imp 5354 89
imp 5355 89
imp 258 5356
imp 5357 89
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 2265 4451
imp 5365 89
imp 5366 89
imp 5364 5367
imp 5368 89
imp 5369 89
imp 5330 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5329 5384
imp 5385 89
imp 5325 5386
imp 5387 89
= 5029 798
= 1023 1087
imp 5390 89
all 5391
imp 5392 89
+ 1092 597
= 17 5394
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
imp 5393 5399
imp 5400 89
imp 5401 89
imp 1083 5402
imp 5403 89
imp 5404 89
imp 258 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
* 335 597
= 5414 127
imp 3473 5415
imp 5147 5416
imp 5413 5417
imp 5389 5418
imp 5388 5419
= 4566 1036
imp 5421 89
all 5422
imp 5423 89
imp 5424 2178
+ 1036 1
= 5426 1179
imp 5427 89
all 5428
imp 5429 89
+ 1047 112
= 5431 1076
= 169 2343
imp 5433 89
all 5434
imp 5435 89
imp 5436 297
all 5437
all 5438
* 4143 5
s 5440
= 1046 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 446
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5439 5455
imp 5456 89
imp 5457 89
imp 258 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
= 637 5339
imp 5467 89
all 5468
imp 5469 89
+ 5344 127
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 5337 5479
imp 5480 89
imp 5481 89
imp 258 5482
imp 5483 89
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 4639
imp 5491 89
imp 5492 89
imp 5466 5493
imp 5494 89
imp 5495 89
imp 5432 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
all 5505
imp 5506 89
imp 5507 89
all 5508
imp 5509 89
imp 5430 5510
imp 5511 89
imp 5425 5512
imp 5513 89
+ 798 590
= 5515 1036
= 4136 1050
imp 5517 89
all 5518
imp 5519 89
+ 1055 765
= 17 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5520 5526
imp 5527 89
imp 5528 89
imp 1045 5529
imp 5530 89
imp 5531 89
imp 258 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
= 1147 446
imp 4552 5541
imp 1112 5542
imp 5540 5543
imp 5516 5544
imp 5514 5545
all 5546
= 4728 1179
imp 5548 89
all 5549
imp 5550 89
imp 5551 4726
+ 1179 1
= 5553 1084
imp 5554 89
all 5555
imp 5556 89
+ 1076 112
= 5558 1038
= 169 4573
imp 5560 89
all 5561
imp 5562 89
imp 5563 297
all 5564
all 5565
* 4252 5
s 5567
= 1046 5568
imp 5569 89
all 5570
imp 5571 89
* 1 5568
+ 5573 446
= 17 5574
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 5572 5579
imp 5580 89
imp 5581 89
imp 5566 5582
imp 5583 89
imp 5584 89
imp 258 5585
imp 5586 89
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
= 637 5441
imp 5594 89
all 5595
imp 5596 89
+ 5446 127
= 17 5598
imp 5599 89
all 5600
imp 5601 89
imp 5602 89
imp 5597 5603
imp 5604 89
imp 5605 89
imp 5439 5606
imp 5607 89
imp 5608 89
imp 258 5609
imp 5610 89
imp 5611 89
all 5612
imp 5613 89
imp 5614 89
all 5615
imp 5616 89
imp 5617 4801
imp 5618 89
imp 5619 89
imp 5593 5620
imp 5621 89
imp 5622 89
imp 5559 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
imp 5634 89
all 5635
imp 5636 89
imp 5557 5637
imp 5638 89
imp 5552 5639
imp 5640 89
+ 1036 597
= 5642 1179
= 1046 2084
imp 5644 89
all 5645
imp 5646 89
+ 2089 446
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
imp 5655 89
imp 2081 5656
imp 5657 89
imp 5658 89
imp 258 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 3530 1900
imp 1898 5668
imp 5667 5669
imp 5643 5670
imp 5641 5671
all 5672
all 5673
= 4840 1084
imp 5675 89
all 5676
imp 5677 89
= 1036 0
imp 5678 5679
+ 1084 1
= 5681 1047
imp 5682 89
all 5683
imp 5684 89
+ 1038 112
= 5686 1838
= 169 4735
imp 5688 89
all 5689
imp 5690 89
imp 5691 297
all 5692
all 5693
* 4386 5
s 5695
= 1046 5696
imp 5697 89
all 5698
imp 5699 89
* 1 5696
+ 5701 446
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5700 5707
imp 5708 89
imp 5709 89
imp 5694 5710
imp 5711 89
imp 5712 89
imp 258 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
= 637 5568
imp 5722 89
all 5723
imp 5724 89
+ 5573 127
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 5733 89
imp 5566 5734
imp 5735 89
imp 5736 89
imp 258 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
* 59 1076
= 5746 17
imp 5747 89
imp 1146 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5753 89
imp 5721 5754
imp 5755 89
imp 5756 89
imp 5687 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5685 5771
imp 5772 89
imp 5680 5773
imp 5774 89
imp 1146 2111
imp 2109 5776
imp 5299 5777
imp 5275 5778
imp 5775 5779
all 5780
all 5781
all 5782
+ 2082 1
= 5784 1047
imp 5785 89
all 5786
imp 5787 89
imp 5788 1028
+ 1047 1
= 5790 1076
imp 5791 89
all 5792
imp 5793 89
+ 1838 112
= 5795 2038
= 169 4847
imp 5797 89
all 5798
imp 5799 89
imp 5800 297
all 5801
all 5802
* 4574 5
s 5804
= 1046 5805
imp 5806 89
all 5807
imp 5808 89
* 1 5805
+ 5810 446
= 17 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5809 5816
imp 5817 89
imp 5818 89
imp 5803 5819
imp 5820 89
imp 5821 89
imp 258 5822
imp 5823 89
imp 5824 89
all 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
= 637 5696
imp 5831 89
all 5832
imp 5833 89
+ 5701 127
= 17 5835
imp 5836 89
all 5837
imp 5838 89
imp 5839 89
imp 5834 5840
imp 5841 89
imp 5842 89
imp 5694 5843
imp 5844 89
imp 5845 89
imp 258 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 1152
imp 5855 89
imp 5856 89
imp 5830 5857
imp 5858 89
imp 5859 89
imp 5796 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 5794 5874
imp 5875 89
imp 5789 5876
imp 5877 89
imp 2265 1252
imp 5364 5879
imp 5330 5880
imp 5878 5881
all 5882
all 5883
all 5884
all 5885
+ 2238 1
= 5887 590
imp 5888 89
all 5889
imp 5890 89
imp 5891 1028
= 1030 1038
imp 5893 89
all 5894
imp 5895 89
= 1035 2194
= 169 4951
imp 5898 89
all 5899
imp 5900 89
imp 5901 297
all 5902
all 5903
* 4736 5
s 5905
= 1046 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 446
= 17 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
imp 5919 89
imp 5904 5920
imp 5921 89
imp 5922 89
imp 258 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 5931 1155
imp 5932 89
imp 5933 89
imp 5897 5934
imp 5935 89
imp 5936 89
all 5937
imp 5938 89
imp 5939 89
all 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
all 5946
imp 5947 89
imp 5896 5948
imp 5949 89
imp 5892 5950
imp 5951 89
= 1177 1076
imp 5466 1253
imp 5953 5954
imp 5952 5955
all 5956
all 5957
all 5958
all 5959
all 5960
spec 1262 765 2429
spec 5961 597 5962
spec 5886 590 5963
spec 5783 127 5964
spec 5674 112 5965
spec 5547 17 5966
spec 5420 5 5967
mp 5320 5968 2429
mp 5265 5969 2429
mp 5147 5970 2429
mp 1348 5971 2429
mp 3172 5972 2429
refl 3601
law 5974
subst 5264 3600 112 5973 5975
subst 3605 3606 3602 5262 5976
* 5 2618
* 17 3627
* 5 5979
+ 5978 5980
= 1 3604
* 3822 5978
+ 51 798
* 112 597
* 17 5985
* 5984 5986
= 5987 1
* 51 5978
* 765 5978
+ 5989 5990
* 51 5986
* 798 5986
+ 5992 5993
= 5994 1
+ 5978 5990
+ 5986 5993
+ 5986 1
= 5997 5998
= 5993 1
* 765 2618
* 5 6001
* 798 5985
* 17 6003
= 6004 70
= 6003 1
* 17 3907
* 798 597
* 112 6008
= 6009 335
* 1 798
= 2319 6011
spec 66 765 2429
spec 6012 590 6013
refl 6007
law 6015
subst 6010 3907 3627 6014 6016
* 3725 590
* 112 798
* 6019 1
* 112 2319
= 6020 6021
spec 3666 765 3667
spec 6022 590 6023
* 3732 590
* 798 112
* 6026 597
= 6027 2583
spec 6012 17 6013
refl 6025
law 6030
subst 6028 3732 3725 6029 6031
= 1 6027
* 6026 1
* 798 335
= 6034 6035
* 1036 5
* 6037 1
* 1036 59
= 6038 6039
all 6040
spec 86 765 2429
spec 6041 17 6042
spec 6036 590 6043
subst 6033 6025 6001 6044 6031
subst 6006 6025 6018 6032 6045
subst 6006 6018 6007 6024 6046
subst 6006 6007 5979 6017 6047
refl 6002
law 6049
subst 6005 6001 5979 6048 6050
* 5 765
* 6052 2618
* 17 798
* 6054 1
* 17 2319
= 6055 6056
spec 2596 765 2597
spec 6057 2618 6058
* 2496 2618
* 798 17
* 6061 5985
* 1 5985
= 6062 6063
spec 6012 5 6013
refl 6060
law 6066
subst 6064 2496 6052 6065 6067
= 1 6062
* 6061 1
* 798 70
= 6070 6071
spec 6041 5 6042
spec 6072 2618 6073
subst 6069 6060 5990 6074 6067
subst 6000 6060 6053 6068 6075
subst 6000 6053 6002 6059 6076
subst 6000 6002 5980 6051 6077
refl 5996
law 6079
subst 5999 5990 5980 6078 6080
+ 1 5993
= 5994 6082
spec 56 5978 2429
refl 5991
law 6085
subst 6083 5989 5978 6084 6086
subst 5995 5996 5981 6081 6087
* 5984 1
+ 55 2319
= 6089 6090
spec 4054 765 4055
spec 6091 5978 6092
subst 5988 5991 5981 6088 6093
* 3822 3600
* 5984 3603
= 6096 6089
= 3603 1
* 3625 590
spec 3936 590 3937
= 3603 2583
refl 3600
law 6102
subst 6101 69 3625 3813 6103
subst 6098 6099 5978 6100 6104
refl 6095
law 6106
subst 6097 3600 5978 6105 6107
* 1 3603
= 3604 6109
= 1187 1
+ 1 798
= 2187 6112
spec 15 765 2429
spec 6113 51 6114
+ 798 51
= 1 6116
= 6116 1
+ 798 0
s 6119
= 6120 193
add0 765
law 6122
refl 3859
law 6124
subst 6121 3858 765 6123 6125
addS 765 0
law 6127
subst 6118 3859 1222 6126 6128
refl 3853
law 6130
subst 6117 3853 1222 6129 6131
subst 6111 3853 3822 6115 6132
subst 6110 1222 3822 6133 5975
subst 3605 6095 5983 6108 6134
subst 3605 5983 5981 6094 6135
subst 5982 3601 5981 6136 5975
* 3628 3625
* 597 798
+ 597 6139
* 6140 3629
= 6141 1
* 590 3625
* 3627 3625
+ 6143 6144
* 597 3629
* 6139 3629
+ 6146 6147
= 6148 1
+ 5978 6144
+ 5986 6147
= 6151 5998
= 6147 1
* 5 3725
* 590 6154
* 17 6019
* 597 6156
= 6157 1
* 590 3725
* 5 6159
* 597 6019
* 17 6161
= 6162 70
= 6161 1
* 2618 765
* 5985 1
* 112 2014
= 6166 6167
spec 3666 590 3667
spec 6168 765 6169
* 2626 765
* 597 112
* 6172 798
= 6173 6011
spec 2584 17 2585
refl 6171
law 6176
subst 6174 2626 2618 6175 6177
= 1 6173
* 6172 1
* 597 335
= 6180 6181
* 2496 1
* 765 59
= 6183 6184
all 6185
spec 86 590 2429
spec 6186 17 6187
spec 6182 765 6188
subst 6179 6171 6159 6189 6177
subst 6164 6171 6165 6178 6190
subst 6164 6165 5979 6170 6191
refl 6160
law 6193
subst 6163 6159 5979 6192 6194
* 2575 3725
spec 2592 3725 2598
* 2458 3725
* 2464 6019
* 1 6019
= 6199 6200
refl 6198
law 6202
subst 6201 2458 2575 2603 6203
= 1 6199
* 597 70
= 2477 6206
spec 6186 5 6187
spec 6207 3725 6208
subst 6205 6198 6155 6209 6203
subst 6158 6198 6196 6204 6210
subst 6158 6196 6160 6197 6211
subst 6158 6160 5980 6195 6212
* 765 3625
* 590 6214
* 798 3629
* 597 6216
= 6217 2014
= 6216 1
* 5 3732
* 17 6026
= 6221 70
refl 6220
law 6223
subst 6222 3732 3725 6029 6224
* 6052 17
spec 6057 17 6058
* 2496 17
* 6061 112
= 6229 3734
refl 6228
law 6231
subst 6230 2496 6052 6065 6232
= 1 6229
spec 6072 17 6073
subst 6234 6228 6214 6235 6232
subst 6219 6228 6226 6233 6236
subst 6219 6226 6220 6227 6237
subst 6219 6220 6154 6225 6238
refl 6215
law 6240
subst 6218 6214 6154 6239 6241
* 6139 1
* 597 2319
= 6243 6244
spec 6186 765 6187
spec 6245 3625 6246
subst 6153 6215 6155 6242 6247
subst 6153 6155 5980 6213 6248
refl 6150
law 6250
subst 6152 6144 5980 6249 6251
+ 1 6147
= 6148 6253
= 6146 1
* 5 2626
* 17 6172
= 6257 70
refl 6256
law 6259
subst 6258 2626 2618 6175 6260
* 2575 17
spec 2592 17 2598
* 2458 17
* 2464 112
= 6265 3734
refl 6264
law 6267
subst 6266 2458 2575 2603 6268
= 1 6265
spec 6207 17 6208
subst 6270 6264 6143 6271 6268
subst 6255 6264 6262 6269 6272
subst 6255 6262 6256 6263 6273
subst 6255 6256 5978 6261 6274
refl 6145
law 6276
subst 6254 6143 5978 6275 6277
subst 6149 6150 5981 6252 6278
* 6140 1
+ 2014 6243
= 6280 6281
+ 765 5
* 6283 1
+ 2169 59
= 6284 6285
all 6286
spec 80 590 2429
spec 6287 3627 6288
spec 6282 3625 6289
subst 6142 6145 5981 6279 6290
* 3628 69
* 6140 430
= 6293 6280
refl 6292
law 6295
subst 6294 69 3625 3813 6296
= 3598 3817
= 3579 1
* 3822 590
* 5984 597
= 6301 1
* 51 590
+ 6303 3907
* 51 597
+ 6305 6008
= 6306 1
+ 590 3907
+ 597 6008
= 6309 1830
refl 6308
law 6311
subst 6310 3907 3627 6014 6312
+ 1 6008
= 6306 6314
spec 56 590 2429
refl 6304
law 6317
subst 6315 6303 590 6316 6318
subst 6307 6308 3628 6313 6319
spec 6091 590 6092
subst 6302 6304 3628 6320 6321
= 3579 2583
refl 3573
law 6324
subst 6323 1222 3822 6133 6325
subst 6299 6300 3628 6322 6326
* 3573 69
refl 6328
law 6329
subst 6298 3573 3628 6327 6330
subst 3599 6292 6138 6297 6331
subst 3599 6138 5981 6291 6332
subst 3599 5981 3601 6137 6333
subst 3599 3601 3602 5977 6334
subst 3597 69 193 2429 6335
mp 3578 3594 6336
mp 3575 2429 6337
intro 6338
gen 6339
mp 3491 3572 6340
intro 6341
dne 6342
mp 3488 2429 6343
intro 6344
gen 6345
mp 3484 3485 6346
intro 6347
dne 6348
mp 3482 2429 6349
intro 6350
gen 6351
mp 3475 3476 6352
intro 6353
dne 6354
mp 3479 2429 6355
intro 6356
gen 6357
mp 3475 3476 6358
intro 6359
dne 6360
mp 3449 2429 6361
intro 6362
gen 6363
mp 1310 3447 6364
intro 6365
dne 6366
mp 1512 2429 6367
intro 6368
= 646 3448
= 1 17
imp 2701 191
imp 2732 1272
imp 6373 89
imp 6374 89
imp 1992 6375
imp 6376 89
imp 6377 89
imp 2708 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 2706 6392
imp 6393 89
imp 6372 6394
imp 6395 89
imp 6396 191
imp 2701 6397
= 2859 17
imp 6399 89
all 6400
imp 6401 89
imp 6402 191
= 25 590
imp 6404 89
all 6405
imp 6406 89
= 1177 798
imp 2893 1275
imp 6409 89
imp 6410 89
imp 6408 6411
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
imp 6422 89
all 6423
imp 6424 89
imp 6407 6425
imp 6426 89
imp 6403 6427
imp 6428 89
imp 6429 191
imp 6402 6430
all 6431
spec 1300 112 2429
spec 6432 17 6433
spec 6398 5 6434
mp 1305 6435 2429
mp 1402 6436 2429
refl 5
law 6438
subst 6371 5 0 6437 6439
* 636 0
= 6441 2855
= 1 5
imp 2854 191
imp 2768 6444
= 2919 17
imp 6446 89
all 6447
imp 6448 89
imp 6449 191
= 25 848
imp 6451 89
all 6452
imp 6453 89
= 1177 1187
imp 2965 1275
imp 6456 89
imp 6457 89
imp 6455 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
all 6470
imp 6471 89
imp 6454 6472
imp 6473 89
imp 6450 6474
imp 6475 89
imp 6476 191
imp 6449 6477
all 6478
spec 1300 380 2429
spec 6479 168 6480
spec 6445 1 6481
= 2764 6
imp 6483 89
all 6484
imp 6485 89
imp 3438 6486
spec 175 380 2429
spec 6487 17 6488
mp 1305 6489 2429
mp 1407 6482 6490
mp 1509 6491 2429
refl 1
law 6493
subst 6443 1 0 6492 6494
= 6441 1
* 0 168
* 0 380
= 1 6498
= 6498 1
* 0 1642
spec 49 1642 2429
= 6498 48
refl 6497
law 6504
subst 6503 168 1642 3227 6505
subst 6500 6501 0 6502 6506
subst 6499 6497 0 6507 6505
* 1762 0
mul0 1762
law 6510
* 1 0
= 6441 6512
* 380 0
refl 6514
law 6515
subst 6513 380 1762 2565 6516
subst 6496 6509 0 6511 6517
subst 6496 0 6497 6508 6518
subst 6442 0 1 6495 6519
subst 6370 0 5 6440 6520
mp 1512 2429 6521
intro 6522
mp 3434 6369 6523
intro 6524
dne 6525
intro 6526
intro 6527
gen 6528
gen 6529
gen 6530
gen 6531
mp 1518 3433 6532
intro 6533
mp 1268 2429 2429
intro 6535
intro 6536
mp 1295 2429 6537
intro 6538
dne 6539
mp 1267 6540 2429
intro 6541
intro 6542
gen 6543
gen 6544
gen 6545
mp 1301 6534 6546
intro 6547
mp 1173 2429 2429
intro 6549
intro 6550
mp 1175 2429 6551
intro 6552
dne 6553
spec 1032 112 2429
mp 1178 6555 2429
intro 6556
mp 1034 6554 6557
* 69 446
= 6559 112
* 430 590
= 6561 127
* 127 112
* 6563 597
= 6564 446
* 1643 765
= 6566 590
* 1520 798
= 6568 1
= 1 597
= 4245 1050
imp 6571 89
all 6572
imp 6573 89
+ 1055 798
= 17 6575
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 6574 6580
imp 6581 89
imp 6582 89
imp 1045 6583
imp 6584 89
imp 6585 89
imp 258 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
= 4379 2084
imp 6595 89
all 6596
imp 6597 89
+ 2089 1036
= 17 6599
imp 6600 89
all 6601
imp 6602 89
imp 6603 89
imp 6598 6604
imp 6605 89
imp 6606 89
imp 2081 6607
imp 6608 89
imp 6609 89
imp 258 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
= 740 2084
imp 6619 89
all 6620
imp 6621 89
+ 2089 112
= 17 6623
imp 6624 89
all 6625
imp 6626 89
imp 6627 89
imp 6622 6628
imp 6629 89
imp 6630 89
imp 2081 6631
imp 6632 89
imp 6633 89
imp 258 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
= 597 1
imp 6642 6643
imp 6618 6644
= 740 2240
imp 6646 89
all 6647
imp 6648 89
+ 2245 112
= 17 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 2237 6658
imp 6659 89
imp 6660 89
imp 258 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 104
imp 2265 6670
all 6671
spec 1020 1036 2429
spec 6672 590 6673
spec 6645 17 6674
mp 6594 6675 2429
mp 1075 6676 2429
refl 590
law 6678
subst 6570 590 17 6677 6679
* 3392 798
= 6681 112
= 4136 1087
imp 6683 89
all 6684
imp 6685 89
+ 1092 765
= 17 6687
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
imp 6686 6692
imp 6693 89
imp 6694 89
imp 1083 6695
imp 6696 89
imp 6697 89
imp 258 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
= 740 1050
imp 6707 89
all 6708
imp 6709 89
+ 1055 112
= 17 6711
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6710 6716
imp 6717 89
imp 6718 89
imp 1045 6719
imp 6720 89
imp 6721 89
imp 258 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
= 590 1
imp 6730 6731
imp 6594 6732
imp 6642 104
imp 2109 6734
all 6735
spec 1020 798 2429
spec 6736 446 6737
spec 6733 5 6738
mp 6706 6739 2429
mp 1112 6740 2429
subst 3312 446 5 6741 3314
* 70 798
= 6743 112
= 1 446
= 1023 1323
imp 6746 89
all 6747
imp 6748 89
+ 1328 597
= 17 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6757 89
imp 1320 6758
imp 6759 89
imp 6760 89
imp 258 6761
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
all 6767
imp 6768 89
= 4136 1582
imp 6770 89
all 6771
imp 6772 89
+ 1587 765
= 17 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6773 6779
imp 6780 89
imp 6781 89
imp 1580 6782
imp 6783 89
imp 6784 89
imp 258 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
= 446 1
imp 5227 6794
imp 6793 6795
imp 5171 104
imp 1112 6797
all 6798
spec 1020 597 2429
spec 6799 127 6800
spec 6796 1 6801
mp 6769 6802 2429
imp 589 297
all 6804
all 6805
s 1510
= 637 6807
imp 6808 89
all 6809
imp 6810 89
* 1 6807
+ 6812 127
= 17 6813
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
imp 6811 6818
imp 6819 89
imp 6820 89
imp 6806 6821
imp 6822 89
imp 6823 89
imp 258 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
+ 798 597
= 1035 6833
= 2542 3849
= 127 765
imp 6835 6836
= 5115 13
= 446 5
imp 6838 6839
all 6840
spec 46 112 2429
spec 6841 597 6842
spec 6837 798 6843
+ 1036 127
= 6845 1
+ 1036 765
= 1 6847
refl 6833
law 6849
subst 6848 6833 1036 2429 6850
subst 6846 1036 6833 6851 2429
mp 6834 6844 6852
subst 6832 112 597 6853 2429
mp 3530 6803 6854
refl 127
law 6856
subst 6745 127 1 6855 6857
subst 6744 1 127 6858 2429
subst 6682 5 446 6742 6859
subst 6569 17 590 6680 6860
intro 6861
mp 1148 2429 2429
intro 6863
intro 6864
mp 1150 2429 6865
intro 6866
dne 6867
mp 1148 6862 6868
intro 6869
mp 1146 2429 2429
intro 6871
intro 6872
mp 1150 2429 6873
intro 6874
dne 6875
mp 1146 6870 6876
intro 6877
mp 1151 2429 2429
intro 6879
intro 6880
mp 1153 2429 6881
intro 6882
dne 6883
mp 1151 6878 6884
intro 6885
mp 1112 2429 2429
intro 6887
intro 6888
mp 1153 2429 6889
intro 6890
dne 6891
mp 1112 6886 6892
intro 6893
mp 1154 2429 2429
intro 6895
intro 6896
mp 1156 2429 6897
intro 6898
dne 6899
mp 1154 6894 6900
intro 6901
mp 1075 2429 2429
intro 6903
intro 6904
mp 1156 2429 6905
intro 6906
dne 6907
mp 1075 6902 6908
intro 6909
mp 1157 2429 2429
intro 6911
intro 6912
mp 1159 2429 6913
intro 6914
dne 6915
mp 1157 6910 6916
intro 6917
mp 1037 2429 2429
intro 6919
intro 6920
mp 1159 2429 6921
intro 6922
dne 6923
mp 1037 6918 6924
intro 6925
mp 1160 6926 2429
mp 6567 2429 6927
intro 6928
gen 6929
mp 1162 2429 6930
intro 6931
dne 6932
mp 6565 2429 6933
intro 6934
gen 6935
mp 1165 2429 6936
intro 6937
dne 6938
mp 6562 2429 6939
intro 6940
gen 6941
mp 1168 2429 6942
intro 6943
dne 6944
mp 6560 2429 6945
intro 6946
gen 6947
mp 1171 6558 6948
intro 6949
dne 6950
intro 6951
intro 6952
intro 6953
intro 6954
intro 6955
gen 6956
gen 6957
gen 6958
gen 6959
gen 6960
gen 6961
gen 6962
mp 1263 6548 6963
intro 6964
= 169 1022
imp 6966 89
all 6967
imp 6968 89
imp 6969 297
all 6970
all 6971
* 2763 5
s 6973
= 637 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 127
= 17 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
imp 6987 89
imp 6972 6988
imp 6989 89
imp 6990 89
imp 258 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
= 740 6974
imp 7000 89
all 7001
imp 7002 89
+ 6979 112
= 17 7004
imp 7005 89
all 7006
imp 7007 89
imp 7008 89
imp 7003 7009
imp 7010 89
imp 7011 89
imp 6972 7012
imp 7013 89
imp 7014 89
imp 258 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 104
imp 6999 7024
all 7025
all 7026
imp 1020 7027
all 7028
= 637 245
imp 7030 89
all 7031
imp 7032 89
+ 250 127
= 17 7034
imp 7035 89
all 7036
imp 7037 89
imp 7038 89
imp 7033 7039
imp 7040 89
imp 7041 89
imp 300 7042
imp 7043 89
imp 7044 89
imp 258 7045
imp 7046 89
imp 7047 89
all 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 917 104
imp 7053 7054
all 7055
all 7056
ind 1020
= 17 1
spec 919 1 2429
mp 917 7060 2429
subst 6443 1 51 7061 6494
spec 919 5 2429
mp 7053 7063 2429
subst 7059 51 1 7062 7064
intro 7065
intro 7066
gen 7067
gen 7068
mp 7057 7058 7069
= 17 385
imp 7071 89
imp 1146 7072
imp 7073 89
imp 7074 89
all 7075
= 169 1222
imp 7077 89
all 7078
imp 7079 89
imp 7080 297
all 7081
all 7082
* 2918 5
s 7084
= 740 7085
imp 7086 89
all 7087
imp 7088 89
* 1 7085
+ 7090 112
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7089 7096
imp 7097 89
imp 7098 89
imp 7083 7099
imp 7100 89
imp 7101 89
imp 258 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
= 5 646
imp 7111 89
imp 3559 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7110 7117
spec 988 17 2429
spec 7118 5 7119
mp 6999 7120 2429
= 17 646
imp 7122 89
imp 3559 7123
imp 7124 89
imp 7125 89
all 7126
= 637 7085
imp 7128 89
all 7129
imp 7130 89
+ 7090 127
= 17 7132
imp 7133 89
all 7134
imp 7135 89
imp 7136 89
imp 7131 7137
imp 7138 89
imp 7139 89
imp 7083 7140
imp 7141 89
imp 7142 89
imp 258 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
= 169 1187
imp 7152 89
all 7153
imp 7154 89
imp 7155 297
all 7156
all 7157
* 3050 5
s 7159
= 740 7160
imp 7161 89
all 7162
imp 7163 89
* 1 7160
+ 7165 112
= 17 7166
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
imp 7164 7171
imp 7172 89
imp 7173 89
imp 7158 7174
imp 7175 89
imp 7176 89
imp 258 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
* 638 1
= 5 7186
imp 7187 89
imp 3473 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7185 7193
spec 988 112 2429
spec 7194 5 7195
mp 7151 7196 2429
= 112 17
* 638 17
= 7199 1
= 1 112
mp 7122 2429 2429
intro 7202
intro 7203
mp 7124 2429 7204
intro 7205
dne 7206
refl 17
law 7208
subst 7201 17 646 7207 7209
= 7199 7186
= 1046 1224
imp 7212 89
all 7213
imp 7214 89
+ 1229 446
= 17 7216
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 89
imp 1221 7224
imp 7225 89
imp 7226 89
imp 258 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 3473 7059
imp 7235 7236
imp 4552 104
imp 1372 7238
all 7239
spec 7240 5 2429
spec 7237 1 7241
= 112 643
imp 7243 89
imp 3172 7244
mp 3172 2429 2429
intro 7246
intro 7247
mp 7245 2429 7248
intro 7249
dne 7250
mp 3172 7242 7251
mp 3559 2429 2429
intro 7253
intro 7254
mp 7124 2429 7255
intro 7256
dne 7257
mp 3559 7252 7258
refl 643
law 7260
subst 7211 5 1 7259 7261
subst 7200 646 17 7210 7262
mp 7243 2429 2429
intro 7264
intro 7265
mp 7245 2429 7266
intro 7267
dne 7268
subst 3310 643 17 7263 7269
mp 7198 2429 7270
intro 7271
gen 7272
mp 7127 7197 7273
intro 7274
dne 7275
mp 37 2429 7276
intro 7277
gen 7278
mp 7076 7121 7279
intro 7280
dne 7281
intro 7282
intro 7283
gen 7284
gen 7285
intro 7286
gen 7287
mp 7029 7070 7288
mp 1021 6965 7289
intro 7290
imp 944 326
all 7292
imp 991 7293
all 7294
imp 917 326
all 7296
ind 991
spec 317 0 2429
subst 326 51 1 7062 7299
intro 7300
gen 7301
mp 7297 7298 7302
= 5 385
imp 7304 89
imp 1146 7305
imp 7306 89
imp 7307 89
all 7308
imp 7309 89
imp 7023 7310
spec 988 5 2429
spec 7311 1 7312
mp 944 7313 2429
subst 6371 5 979 2429 6439
= 313 380
imp 7316 89
all 7317
imp 7318 89
= 313 636
imp 7320 89
all 7321
imp 7322 89
= 313 643
imp 7324 89
all 7325
imp 7326 89
imp 326 7327
imp 7323 7328
spec 333 168 2429
spec 7329 1 7330
spec 317 17 2429
mp 7319 7331 7332
imp 1146 326
spec 7334 1 2429
mp 978 7335 2429
mp 326 7333 7336
subst 326 979 5 7315 7337
intro 7338
mp 980 2429 2429
intro 7340
intro 7341
mp 982 2429 7342
intro 7343
dne 7344
mp 980 7339 7345
intro 7346
mp 978 2429 2429
intro 7348
intro 7349
mp 982 2429 7350
intro 7351
dne 7352
mp 978 7347 7353
intro 7354
mp 983 7355 2429
mp 322 2429 7356
intro 7357
gen 7358
mp 985 7314 7359
intro 7360
dne 7361
intro 7362
gen 7363
intro 7364
gen 7365
mp 7295 7303 7366
mp 992 7291 7367
intro 7368
imp 7076 89
= 112 646
imp 7371 89
imp 3559 7372
imp 7373 89
imp 7374 89
all 7375
imp 7376 89
s 7199
= 7 7378
imp 7379 89
all 7380
imp 7381 89
* 1 7378
+ 7383 5
= 112 7384
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
imp 7382 7389
imp 7390 89
imp 7391 89
all 7392
= 446 270
imp 7394 89
all 7395
imp 7396 89
imp 7397 89
imp 268 7398
imp 7399 89
imp 7400 89
all 7401
imp 7402 89
all 7403
spec 417 5 2429
spec 7404 1 7405
spec 415 112 7406
= 127 7186
imp 7408 89
imp 3473 7409
imp 7410 89
imp 7411 89
all 7412
imp 7413 89
spec 7412 1 2429
= 127 251
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 249 7420
imp 7421 89
= 590 270
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 268 7427
imp 7428 89
= 590 289
imp 7430 89
all 7431
imp 7432 89
imp 7433 89
imp 287 7434
imp 7435 89
imp 7429 7436
imp 1116 7437
all 7438
all 7439
= 169 1121
imp 7441 89
all 7442
imp 7443 89
+ 1126 17
= 127 7445
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 7444 7450
imp 7451 89
imp 7452 89
imp 7440 7453
imp 7454 89
imp 7455 89
imp 7422 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
spec 3557 17 2429
s 4030
= 243 7463
imp 7464 89
all 7465
imp 7466 89
* 1 7463
+ 7468 51
= 112 7469
imp 7470 89
all 7471
imp 7472 89
imp 7473 89
imp 7467 7474
imp 7475 89
* 281 127
s 7477
= 280 7478
imp 7479 89
all 7480
imp 7481 89
* 1 7478
+ 7483 278
= 446 7484
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 7482 7489
imp 7490 89
imp 822 7491
imp 948 7492
all 7493
all 7494
imp 7495 7392
imp 7496 89
imp 7497 89
imp 7476 7498
imp 7499 89
spec 7459 5 2429
mp 7476 2429 2429
= 740 1222
imp 7503 89
all 7504
imp 7505 89
= 7 462
imp 7507 89
all 7508
imp 7509 89
* 1 462
+ 7511 5
= 590 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
+ 6807 1
s 380
* 7521 446
s 7522
= 7520 7523
imp 7524 89
all 7525
imp 7526 89
* 1 7523
+ 7528 1510
= 590 7529
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 7527 7534
imp 7535 89
imp 7519 7536
imp 7506 7537
* 281 590
s 7539
= 280 7540
imp 7541 89
all 7542
imp 7543 89
* 1 7540
+ 7545 278
= 597 7546
imp 7547 89
all 7548
imp 7549 89
imp 7550 89
imp 7544 7551
imp 7552 89
imp 606 7553
imp 7155 7554
all 7555
spec 7556 5 2429
spec 7538 1 7557
= 1830 1022
imp 7559 89
all 7560
imp 7561 89
= 740 765
imp 7563 89
all 7564
imp 7565 89
= 2031 5
imp 7567 89
all 7568
imp 7569 89
= 740 5
imp 7571 89
all 7572
imp 7573 89
imp 7570 7574
imp 7566 7575
= 637 17
imp 7577 89
all 7578
imp 7579 89
= 637 5
imp 7581 89
all 7582
imp 7583 89
imp 108 7584
imp 7580 7585
all 7586
spec 125 6 2429
spec 7587 590 7588
spec 7576 848 7589
mp 948 7590 2429
spec 102 590 2429
mp 7562 7591 7592
mp 6969 7558 7593
mp 822 7594 2429
intro 7595
intro 7596
gen 7597
gen 7598
mp 7495 2429 7599
mp 7391 7600 2429
intro 7601
mp 7497 7502 7602
intro 7603
mp 7500 7501 7604
intro 7605
mp 7461 7462 7606
intro 7607
mp 3559 2429 7608
+ 953 1
* 2763 17
s 7611
= 7610 7612
imp 7613 89
all 7614
imp 7615 89
* 1 7612
+ 7617 952
= 112 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
= 637 7612
imp 7626 89
all 7627
imp 7628 89
+ 7617 127
= 112 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7629 7635
imp 7636 89
* 2918 112
s 7638
= 1046 7639
imp 7640 89
all 7641
imp 7642 89
* 1 7639
+ 7644 446
= 127 7645
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 7643 7650
imp 7651 89
= 7 7639
imp 7653 89
all 7654
imp 7655 89
+ 7644 5
= 127 7657
imp 7658 89
all 7659
imp 7660 89
imp 7661 89
imp 7656 7662
imp 7663 89
imp 7664 3310
imp 7652 7665
* 3050 127
s 7667
= 169 7668
imp 7669 89
all 7670
imp 7671 89
* 1 7668
+ 7673 17
= 446 7674
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 7672 7679
imp 7680 89
= 7 7668
imp 7682 89
all 7683
imp 7684 89
+ 7673 5
= 446 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 104
imp 7681 7694
all 7695
= 169 462
imp 7697 89
all 7698
imp 7699 89
+ 7511 17
= 590 7701
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 7700 7706
imp 7707 89
imp 7519 104
imp 7708 7709
all 7710
all 7711
= 597 540
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 538 7717
imp 7718 89
= 597 692
imp 7720 89
all 7721
imp 7722 89
imp 7723 89
imp 691 7724
imp 7725 89
imp 7726 104
imp 7719 7727
all 7728
all 7729
all 7730
spec 705 17 2429
spec 7731 5 7732
spec 7712 636 7733
spec 7696 112 7734
spec 7666 646 7735
mp 7637 7736 2429
= 1046 638
imp 7738 89
all 7739
imp 7740 89
= 2859 848
imp 7742 89
all 7743
imp 7744 89
* 848 112
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 5
= 127 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
+ 1121 1
= 7761 7639
imp 7762 89
all 7763
imp 7764 89
+ 7644 1120
= 127 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7760 7773
imp 7745 7774
imp 6969 7492
all 7776
spec 7777 127 2429
spec 7775 1 7778
spec 92 636 2429
mp 7741 7779 7780
mp 7391 7781 2429
mp 7625 7737 7782
mp 7371 7609 7783
intro 7784
mp 7374 7415 7785
intro 7786
mp 7414 2429 7787
intro 7788
gen 7789
mp 7393 7407 7790
intro 7791
dne 7792
intro 7793
mp 932 2429 2429
intro 7795
intro 7796
mp 934 2429 7797
intro 7798
dne 7799
mp 932 7794 7800
intro 7801
mp 855 2429 2429
intro 7803
intro 7804
mp 934 2429 7805
intro 7806
dne 7807
mp 855 7802 7808
intro 7809
mp 935 2429 2429
intro 7811
intro 7812
mp 937 2429 7813
intro 7814
dne 7815
mp 935 7810 7816
intro 7817
mp 258 2429 2429
intro 7819
intro 7820
mp 937 2429 7821
intro 7822
dne 7823
mp 258 7818 7824
intro 7825
mp 938 7826 2429
mp 7377 2429 7827
intro 7828
gen 7829
mp 940 2429 7830
intro 7831
dne 7832
mp 7370 2429 7833
intro 7834
gen 7835
mp 943 2429 7836
intro 7837
dne 7838
intro 7839
gen 7840
gen 7841
mp 989 7369 7842
intro 7843
= 5 51
= 17 51
= 637 7463
imp 7847 89
all 7848
imp 7849 89
+ 7468 127
= 112 7851
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7850 7856
imp 7857 89
= 7 7463
imp 7859 89
all 7860
imp 7861 89
+ 7468 5
= 112 7863
imp 7864 89
all 7865
imp 7866 89
imp 7867 89
imp 7862 7868
imp 7869 89
= 112 1
imp 7870 7871
imp 7858 7872
s 4032
= 169 7874
imp 7875 89
all 7876
imp 7877 89
* 1 7874
+ 7879 17
= 127 7880
imp 7881 89
all 7882
imp 7883 89
imp 7884 89
imp 7878 7885
imp 7886 89
= 7 7874
imp 7888 89
all 7889
imp 7890 89
+ 7879 5
= 127 7892
imp 7893 89
all 7894
imp 7895 89
imp 7896 89
imp 7891 7897
imp 7898 89
imp 7899 104
imp 7887 7900
all 7901
= 590 540
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
imp 538 7907
imp 7908 89
= 590 692
imp 7910 89
all 7911
imp 7912 89
imp 7913 89
imp 691 7914
imp 7915 89
imp 7916 104
imp 7909 7917
all 7918
all 7919
all 7920
spec 705 5 2429
spec 7921 1 7922
spec 703 0 7923
spec 7902 17 7924
spec 7873 51 7925
mp 905 7926 2429
mp 258 7927 2429
intro 7928
mp 905 2429 2429
intro 7930
intro 7931
mp 907 2429 7932
intro 7933
dne 7934
mp 905 7929 7935
intro 7936
mp 300 2429 2429
intro 7938
intro 7939
mp 907 2429 7940
intro 7941
dne 7942
mp 300 7937 7943
intro 7944
mp 908 2429 2429
intro 7946
intro 7947
mp 910 2429 7948
intro 7949
dne 7950
mp 908 7945 7951
intro 7952
mp 910 2429 7821
intro 7954
dne 7955
mp 258 7953 7956
intro 7957
mp 911 7958 2429
mp 7846 2429 7959
intro 7960
gen 7961
mp 913 2429 7962
intro 7963
dne 7964
mp 7845 2429 7965
intro 7966
gen 7967
mp 916 2429 7968
intro 7969
dne 7970
intro 7971
gen 7972
mp 920 7844 7973
intro 7974
imp 944 89
all 7976
imp 7977 89
imp 892 7978
all 7979
imp 917 89
all 7981
imp 7982 89
ind 892
spec 7981 51 2429
mp 312 7985 2429
intro 7986
mp 7983 7984 7987
imp 7023 89
all 7989
imp 7990 89
spec 7989 58 2429
s 3477
+ 7993 1
= 7994 6974
imp 7995 89
all 7996
imp 7997 89
+ 6979 3477
= 17 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 89
imp 6972 8007
imp 8008 89
imp 8009 89
imp 258 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 978 8018
spec 888 5 2429
spec 8019 1 8020
mp 847 8021 2429
mp 886 7992 8022
intro 8023
mp 7991 2429 8024
intro 8025
gen 8026
mp 891 2429 8027
intro 8028
dne 8029
intro 8030
gen 8031
mp 7980 7988 8032
mp 893 7975 8033
intro 8034
* 638 127
s 8036
+ 8037 1
= 8038 6974
imp 8039 89
all 8040
imp 8041 89
+ 6979 8036
= 17 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8042 8048
imp 8049 89
imp 8050 89
imp 6972 8051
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
* 848 446
s 8063
+ 8064 1
= 8065 7085
imp 8066 89
all 8067
imp 8068 89
+ 7090 8063
= 17 8070
imp 8071 89
all 8072
imp 8073 89
imp 8074 89
imp 8069 8075
imp 8076 89
imp 8077 89
imp 7083 8078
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
= 7 459
imp 8090 89
all 8091
imp 8092 89
* 1 459
+ 8094 5
= 590 8095
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
imp 8093 8100
imp 8101 89
imp 8102 277
imp 7080 8103
all 8104
all 8105
imp 8106 89
imp 8077 8107
imp 8108 89
imp 8109 89
all 8110
imp 8111 89
imp 8112 89
all 8113
imp 606 277
imp 7155 8115
all 8116
all 8117
imp 8118 89
imp 7173 8119
imp 8120 89
imp 8121 89
all 8122
imp 8123 89
imp 8124 89
all 8125
imp 8126 89
* 380 17
= 798 767
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 764 8133
imp 8134 89
imp 8135 277
imp 758 8136
all 8137
all 8138
imp 8139 89
imp 754 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 8145 89
all 8146
imp 8147 89
all 8148
all 8149
spec 790 5 2429
spec 8150 1 8151
spec 788 380 8152
spec 8127 8128 8153
* 1022 590
s 8155
+ 8156 1
= 8157 7160
imp 8158 89
all 8159
imp 8160 89
+ 7165 8155
= 17 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
imp 8169 89
imp 7158 8170
imp 8171 89
imp 8172 89
imp 258 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
= 169 1321
imp 8182 89
all 8183
imp 8184 89
imp 8185 297
all 8186
all 8187
* 1222 597
s 8189
+ 8190 1
s 1222
* 8192 5
s 8193
= 8191 8194
imp 8195 89
all 8196
imp 8197 89
* 1 8194
+ 8199 8189
= 17 8200
imp 8201 89
all 8202
imp 8203 89
imp 8204 89
imp 8198 8205
imp 8206 89
imp 8207 89
imp 8188 8208
imp 8209 89
imp 8210 89
imp 258 8211
imp 8212 89
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
all 8217
imp 8218 89
= 112 251
imp 8220 89
all 8221
imp 8222 89
imp 8223 89
imp 249 8224
imp 8225 89
= 446 289
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 287 8231
imp 8232 89
imp 7400 8233
imp 7155 8234
all 8235
all 8236
= 112 8162
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8161 8242
imp 8243 89
imp 8244 89
imp 8237 8245
imp 8246 89
imp 8247 89
imp 8226 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
spec 8217 5 2429
spec 8251 1 2429
= 243 7874
imp 8256 89
all 8257
imp 8258 89
+ 7879 51
= 127 8260
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
imp 8259 8265
imp 8266 89
= 313 848
imp 8268 89
all 8269
imp 8270 89
= 313 1022
imp 8272 89
all 8273
imp 8274 89
* 51 127
s 8276
= 7 8277
imp 8278 89
all 8279
imp 8280 89
* 1 8277
+ 8282 5
= 446 8283
imp 8284 89
all 8285
imp 8286 89
imp 8287 89
imp 8281 8288
imp 8289 89
imp 8290 7870
imp 8275 8291
spec 8105 0 2429
spec 8292 51 8293
spec 317 446 2429
mp 8271 8294 8295
mp 8267 8296 2429
mp 258 2429 8297
= 5 597
imp 8299 89
* 281 446
s 8301
= 280 8302
imp 8303 89
all 8304
imp 8305 89
* 1 8302
+ 8307 278
= 590 8308
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 8306 8313
imp 8314 89
+ 281 1
= 8316 1222
imp 8317 89
all 8318
imp 8319 89
+ 7521 1
= 8321 1187
imp 8322 89
all 8323
imp 8324 89
* 7521 590
s 8326
= 7 8327
imp 8328 89
all 8329
imp 8330 89
* 1 8327
+ 8332 5
= 597 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
imp 8331 8338
imp 8339 89
* 7521 127
s 8341
= 7 8342
imp 8343 89
all 8344
imp 8345 89
* 1 8342
+ 8347 5
= 446 8348
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 8346 8353
imp 8354 89
imp 8340 8355
imp 8325 8356
imp 774 8102
imp 8185 8358
all 8359
spec 8360 6 2429
spec 8357 58 8361
= 8321 6
imp 8363 89
all 8364
imp 8365 89
imp 7574 8366
spec 175 6 2429
spec 8367 597 8368
mp 1116 8369 2429
mp 8320 8362 8370
= 740 798
imp 8372 89
all 8373
imp 8374 89
* 380 590
s 8376
= 7 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 5
= 597 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 7520 8327
imp 8391 89
all 8392
imp 8393 89
+ 8332 1510
= 597 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8394 8400
imp 8401 89
imp 8390 8402
imp 8375 8403
* 281 597
s 8405
= 280 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 278
= 765 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
imp 774 8419
imp 1218 8420
all 8421
spec 8422 5 2429
spec 8404 1 8423
mp 1116 8424 2429
all 8360
imp 1454 808
all 8427
all 8428
= 740 1187
imp 8430 89
all 8431
imp 8432 89
imp 699 8390
imp 8433 8434
imp 8429 8435
* 168 798
s 8437
= 7 8438
imp 8439 89
all 8440
imp 8441 89
* 1 8438
+ 8443 5
= 1036 8444
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
imp 8442 8449
imp 8450 89
imp 8451 774
imp 1418 8452
all 8453
all 8454
imp 8102 774
imp 8185 8456
imp 8455 8457
all 8458
* 168 1036
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 1179 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8474 807
imp 589 8475
all 8476
all 8477
imp 606 807
imp 815 8479
imp 8478 8480
all 8481
all 8482
* 168 1179
s 8484
= 7 8485
imp 8486 89
all 8487
imp 8488 89
* 1 8485
+ 8490 5
= 1084 8491
imp 8492 89
all 8493
imp 8494 89
imp 8495 89
imp 8489 8496
imp 8497 89
= 1036 599
imp 8499 89
all 8500
imp 8501 89
imp 8502 89
imp 596 8503
imp 8504 89
imp 8498 8505
imp 589 8506
all 8507
all 8508
= 765 718
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 716 8514
imp 8515 89
imp 8516 8451
imp 815 8517
imp 8509 8518
all 8519
all 8520
all 8521
* 168 1084
s 8523
= 7 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 5
= 1047 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
imp 8537 606
imp 589 8538
all 8539
all 8540
imp 822 8474
imp 815 8542
imp 8541 8543
all 8544
all 8545
all 8546
all 8547
= 1076 800
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 797 8553
imp 8554 89
imp 8555 606
imp 589 8556
all 8557
all 8558
= 1084 599
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
imp 596 8564
imp 8565 89
imp 822 8566
imp 815 8567
imp 8559 8568
all 8569
all 8570
all 8571
all 8572
all 8573
spec 831 446 2429
spec 8574 127 8575
spec 8548 112 8576
spec 8522 17 8577
spec 8483 1022 8578
spec 8459 5 8579
spec 8436 1 8580
mp 8426 8581 2429
mp 7080 8582 2429
mp 277 8583 2429
mp 8102 8425 8584
mp 8315 8371 8585
intro 8586
= 25 765
imp 8588 89
all 8589
imp 8590 89
imp 7059 89
imp 8592 7574
imp 121 8593
spec 210 5 2429
spec 8594 597 8595
= 740 6
imp 8597 89
all 8598
imp 8599 89
imp 8600 121
spec 349 5 2429
spec 8601 597 8602
mp 7080 8603 2429
mp 8591 8596 8604
mp 8300 8605 2429
mp 1116 8587 8606
mp 296 2429 8607
intro 8608
* 6 17
s 8610
+ 8611 1
s 6
* 8613 127
s 8614
= 8612 8615
imp 8616 89
all 8617
imp 8618 89
* 1 8615
+ 8620 8610
= 446 8621
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
imp 8619 8626
imp 8627 89
subst 6371 5 597 2429 6439
+ 1189 1
* 1458 127
s 8631
= 8630 8632
imp 8633 89
all 8634
imp 8635 89
* 1 8632
+ 8637 1188
= 446 8638
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
imp 8636 8643
imp 8644 89
s 3606
= 7 8646
imp 8647 89
all 8648
imp 8649 89
* 1 8646
+ 8651 5
= 127 8652
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 8650 8657
imp 8658 89
= 1023 8646
imp 8660 89
all 8661
imp 8662 89
+ 8651 597
= 127 8664
imp 8665 89
all 8666
imp 8667 89
imp 8668 89
imp 8663 8669
imp 8670 89
s 3607
= 4136 8672
imp 8673 89
all 8674
imp 8675 89
* 1 8672
+ 8677 765
= 446 8678
imp 8679 89
all 8680
imp 8681 89
imp 8682 89
imp 8676 8683
imp 8684 89
= 7 8672
imp 8686 89
all 8687
imp 8688 89
+ 8677 5
= 446 8690
imp 8691 89
all 8692
imp 8693 89
imp 8694 89
imp 8689 8695
imp 8696 89
imp 8697 6643
imp 8685 8698
= 169 4075
imp 8700 89
all 8701
imp 8702 89
* 1 4075
+ 8704 17
= 590 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8703 8710
imp 8711 89
= 7 4075
imp 8713 89
all 8714
imp 8715 89
+ 8704 5
= 590 8717
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
imp 8716 8722
imp 8723 89
imp 8724 104
imp 8712 8725
all 8726
= 169 8377
imp 8728 89
all 8729
imp 8730 89
+ 8382 17
= 597 8732
imp 8733 89
all 8734
imp 8735 89
imp 8736 89
imp 8731 8737
imp 8738 89
imp 8390 104
imp 8739 8740
all 8741
all 8742
= 765 540
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 538 8748
imp 8749 89
= 765 692
imp 8751 89
all 8752
imp 8753 89
imp 8754 89
imp 691 8755
imp 8756 89
imp 8757 104
imp 8750 8758
all 8759
all 8760
all 8761
spec 705 112 2429
spec 8762 17 8763
spec 8743 597 8764
spec 8727 590 8765
spec 8699 1 8766
* 1222 446
s 8768
= 1023 8769
imp 8770 89
all 8771
imp 8772 89
* 1 8769
+ 8774 597
= 590 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8773 8780
imp 8781 89
= 4136 1222
imp 8783 89
all 8784
imp 8785 89
= 4245 1187
imp 8787 89
all 8788
imp 8789 89
* 1187 590
s 8791
= 7 8792
imp 8793 89
all 8794
imp 8795 89
* 1 8792
+ 8797 5
= 597 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8796 8803
imp 8804 89
imp 8805 8697
imp 8790 8806
spec 8360 597 2429
spec 8807 590 8808
spec 92 1022 2429
mp 8786 8809 8810
mp 8782 8811 2429
mp 8671 8767 8812
= 169 503
imp 8814 89
all 8815
imp 8816 89
* 1 503
+ 8818 17
= 446 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8817 8824
imp 8825 89
subst 8826 5 597 2429 2429
mp 8659 8813 8827
subst 8645 590 1 8828 2429
subst 8628 597 5 8629 8829
mp 296 2429 8830
intro 8831
mp 8300 8609 8832
intro 8833
dne 8834
intro 8835
intro 8836
gen 8837
gen 8838
mp 7083 2429 8839
mp 8077 8840 2429
intro 8841
mp 8080 8298 8842
intro 8843
mp 8083 8255 8844
intro 8845
mp 8253 8254 8846
intro 8847
intro 8848
mp 8106 2429 2429
intro 8850
intro 8851
mp 8108 2429 8852
intro 8853
dne 8854
mp 8106 8849 8855
intro 8856
mp 8077 2429 2429
intro 8858
intro 8859
mp 8108 2429 8860
intro 8861
dne 8862
mp 8077 8857 8863
intro 8864
mp 8109 8865 2429
mp 8219 2429 8866
intro 8867
gen 8868
mp 8111 2429 8869
intro 8870
dne 8871
mp 8181 2429 8872
intro 8873
gen 8874
mp 8114 8154 8875
intro 8876
dne 8877
intro 8878
mp 754 2429 2429
intro 8880
intro 8881
mp 837 2429 8882
intro 8883
dne 8884
mp 754 8879 8885
intro 8886
mp 835 2429 2429
intro 8888
intro 8889
mp 837 2429 8890
intro 8891
dne 8892
mp 835 8887 8893
intro 8894
mp 838 2429 2429
intro 8896
intro 8897
mp 840 2429 8898
intro 8899
dne 8900
mp 838 8895 8901
intro 8902
mp 840 2429 7821
intro 8904
dne 8905
mp 258 8903 8906
intro 8907
mp 841 8908 2429
mp 8089 2429 8909
intro 8910
gen 8911
mp 843 2429 8912
intro 8913
dne 8914
mp 8062 2429 8915
intro 8916
gen 8917
mp 846 2429 8918
intro 8919
dne 8920
intro 8921
gen 8922
gen 8923
mp 889 8035 8924
intro 8925
* 380 597
s 8927
= 7 8928
imp 8929 89
all 8930
imp 8931 89
* 1 8928
+ 8933 5
= 765 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8932 8939
imp 8940 89
imp 8941 89
all 8942
imp 807 89
all 8944
imp 8945 89
= 1036 270
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
imp 268 8951
imp 8952 89
imp 8953 89
all 8954
imp 8955 89
all 8956
spec 417 590 2429
spec 8957 446 8958
spec 8946 5 8959
= 169 8928
imp 8961 89
all 8962
imp 8963 89
+ 8933 17
= 765 8965
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
imp 8964 8970
imp 8971 89
* 636 765
s 8973
= 7 8974
imp 8975 89
all 8976
imp 8977 89
* 1 8974
+ 8979 5
= 798 8980
imp 8981 89
all 8982
imp 8983 89
imp 8984 89
imp 8978 8985
imp 8986 89
* 636 590
s 8988
= 169 8989
imp 8990 89
all 8991
imp 8992 89
* 1 8989
+ 8994 17
= 597 8995
imp 8996 89
all 8997
imp 8998 89
imp 8999 89
imp 8993 9000
imp 9001 89
= 7 8989
imp 9003 89
all 9004
imp 9005 89
+ 8994 5
= 597 9007
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
imp 9006 9012
imp 9013 89
imp 9014 104
imp 9002 9015
* 638 597
s 9017
= 169 9018
imp 9019 89
all 9020
imp 9021 89
* 1 9018
+ 9023 17
= 765 9024
imp 9025 89
all 9026
imp 9027 89
imp 9028 89
imp 9022 9029
imp 9030 89
= 7 9018
imp 9032 89
all 9033
imp 9034 89
+ 9023 5
= 765 9036
imp 9037 89
all 9038
imp 9039 89
imp 9040 89
imp 9035 9041
imp 9042 89
imp 9043 104
imp 9031 9044
all 9045
* 380 765
s 9047
= 169 9048
imp 9049 89
all 9050
imp 9051 89
* 1 9048
+ 9053 17
= 798 9054
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
imp 9052 9059
imp 9060 89
= 7 9048
imp 9062 89
all 9063
imp 9064 89
+ 9053 5
= 798 9066
imp 9067 89
all 9068
imp 9069 89
imp 9070 89
imp 9065 9071
imp 9072 89
imp 9073 104
imp 9061 9074
all 9075
all 9076
= 1036 540
imp 9078 89
all 9079
imp 9080 89
imp 9081 89
imp 538 9082
imp 9083 89
= 1036 692
imp 9085 89
all 9086
imp 9087 89
imp 9088 89
imp 691 9089
imp 9090 89
imp 9091 104
imp 9084 9092
all 9093
all 9094
all 9095
spec 705 446 2429
spec 9096 127 9097
spec 9077 17 9098
spec 9046 1 9099
spec 9016 5 9100
= 740 127
imp 9102 89
all 9103
imp 9104 89
= 637 446
imp 9106 89
all 9107
imp 9108 89
imp 8987 9014
imp 9109 9110
imp 758 8452
all 9112
spec 9113 17 2429
spec 9111 1 9114
mp 9105 9115 2429
mp 8941 9116 2429
mp 7519 9101 9117
mp 7708 9118 2429
subst 8987 1 5 9119 2429
mp 8972 2429 9120
intro 9121
gen 9122
mp 8943 8960 9123
intro 9124
dne 9125
intro 9126
intro 9127
intro 9128
gen 9129
gen 9130
gen 9131
gen 9132
gen 9133
gen 9134
gen 9135
mp 832 8926 9136
intro 9137
imp 445 365
imp 326 9139
all 9140
+ 446 17
+ 9142 1
= 9143 5
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
imp 9141 9148
imp 9149 89
imp 9150 89
imp 326 9151
imp 9152 89
imp 9153 89
all 9154
+ 1312 1
= 9156 5
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 368 9161
imp 9162 89
imp 9163 89
imp 326 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
spec 378 113 2429
spec 9169 5 9170
imp 807 277
imp 948 9172
all 9173
all 9174
imp 9175 89
imp 1004 9176
imp 9177 89
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 774 725
imp 758 9185
all 9186
all 9187
imp 9188 89
all 9189
= 1529 5
imp 9191 89
all 9192
imp 9193 89
imp 3443 365
imp 326 9195
all 9196
= 1030 5
imp 9198 89
all 9199
imp 9200 89
imp 807 725
imp 948 9202
all 9203
all 9204
imp 9205 89
all 9206
imp 9207 89
imp 9201 9208
imp 9197 9209
imp 326 9210
imp 8451 725
imp 589 9212
all 9213
all 9214
imp 9215 89
all 9216
imp 9217 89
imp 3240 9218
imp 368 9219
imp 326 9220
all 9221
= 1179 599
imp 9223 89
all 9224
imp 9225 89
imp 9226 89
imp 596 9227
imp 9228 89
imp 9229 725
imp 589 9230
all 9231
all 9232
imp 9233 89
all 9234
imp 9235 89
imp 7570 9236
imp 368 9237
imp 326 9238
all 9239
all 9240
spec 738 127 2429
spec 9241 112 9242
spec 9222 17 9243
spec 9211 1 9244
mp 326 9245 2429
mp 9141 9246 2429
= 1529 9142
imp 9248 89
all 9249
imp 9250 89
= 1030 1312
imp 9252 89
all 9253
imp 9254 89
imp 9160 9201
imp 9255 9256
= 1830 17
imp 9258 89
all 9259
imp 9260 89
imp 108 3240
imp 9261 9262
all 9263
spec 125 127 2429
spec 9264 4015 9265
spec 9257 1 9266
= 4015 4015
spec 9249 5 2429
refl 4015
law 9270
mp 9268 9269 9271
intro 9272
mp 9251 9267 9273
mp 9147 9274 2429
mp 9194 9247 9275
= 1046 1121
imp 9277 89
all 9278
imp 9279 89
+ 1126 446
= 17 9281
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
imp 9280 9286
imp 9287 89
imp 8451 277
imp 1116 9289
all 9290
all 9291
imp 9292 89
imp 9288 9293
imp 9294 89
imp 9295 89
all 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
= 637 7993
imp 9302 89
all 9303
imp 9304 89
* 1 7993
+ 9306 127
= 5 9307
imp 9308 89
all 9309
imp 9310 89
imp 9311 89
imp 9305 9312
imp 9313 89
= 127 8095
imp 9315 89
all 9316
imp 9317 89
imp 9318 89
imp 8093 9319
imp 9320 89
= 112 8095
imp 9322 89
all 9323
imp 9324 89
imp 9325 89
imp 8093 9326
imp 9327 89
imp 9321 9328
imp 948 9329
all 9330
all 9331
imp 9332 89
imp 9314 9333
imp 9334 89
imp 9335 89
all 9336
imp 3443 494
imp 326 9338
all 9339
= 8 590
imp 9341 89
all 9342
imp 9343 89
imp 9344 575
imp 326 9345
all 9346
s 3480
= 169 9348
imp 9349 89
all 9350
imp 9351 89
* 1 9348
+ 9353 17
= 5 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9352 9359
imp 9360 89
= 446 599
imp 9362 89
all 9363
imp 9364 89
imp 9365 89
imp 596 9366
imp 9367 89
imp 9368 613
imp 1116 9369
all 9370
all 9371
imp 9372 89
imp 9361 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 361 9378
imp 9347 9379
imp 571 9380
imp 361 450
imp 326 9382
all 9383
= 5 7701
imp 9385 89
all 9386
imp 9387 89
imp 9388 89
imp 7700 9389
imp 9390 89
= 590 767
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 764 9396
imp 9397 89
= 112 767
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 764 9403
imp 9404 89
imp 9398 9405
imp 589 9406
all 9407
all 9408
imp 9409 89
imp 9391 9410
imp 9411 89
imp 9412 89
all 9413
imp 9414 89
imp 445 9415
imp 9384 9416
imp 441 9417
all 9418
spec 629 1 2429
spec 628 5 9420
spec 9419 112 9421
spec 9381 17 9422
mp 322 9423 2429
mp 9340 9424 2429
= 9156 17
imp 9426 89
all 9427
imp 9428 89
= 113 1312
imp 9430 89
all 9431
imp 9432 89
= 128 5027
imp 9434 89
all 9435
imp 9436 89
+ 5027 1
= 9438 5
imp 9439 89
all 9440
imp 9441 89
imp 9442 710
imp 9437 9443
= 1529 17
imp 9445 89
all 9446
imp 9447 89
imp 108 9194
imp 9448 9449
all 9450
spec 125 17 2429
spec 9451 9142 9452
spec 9444 5 9453
+ 17 446
= 9455 9142
spec 9431 446 2429
spec 3208 446 3209
mp 9456 9457 9458
intro 9459
mp 9433 9454 9460
mp 9429 9461 2429
mp 117 9425 9462
= 2859 3147
imp 9464 89
all 9465
imp 9466 89
+ 3152 590
= 17 9468
imp 9469 89
all 9470
imp 9471 89
imp 9472 89
imp 9467 9473
imp 9474 89
imp 8474 277
imp 3142 9476
all 9477
all 9478
imp 9479 89
imp 9475 9480
imp 9481 89
imp 9482 89
all 9483
imp 9484 89
imp 9485 89
all 9486
imp 9487 89
spec 9486 1 2429
imp 807 9328
imp 948 9490
all 9491
all 9492
imp 9493 89
imp 9314 9494
imp 9495 89
spec 9296 17 2429
mp 9314 2429 2429
= 446 8383
imp 9499 89
all 9500
imp 9501 89
imp 9502 89
imp 8381 9503
imp 9504 89
= 127 8383
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 8381 9510
imp 9511 89
imp 9505 9512
imp 7566 9513
= 446 767
imp 9515 89
all 9516
imp 9517 89
imp 9518 89
imp 764 9519
imp 9520 89
imp 9398 9521
imp 3142 9522
all 9523
spec 9524 5 2429
spec 9514 1 9525
mp 948 9526 2429
* 380 798
s 9528
= 7 9529
imp 9530 89
all 9531
imp 9532 89
* 1 9529
+ 9534 5
= 1036 9535
imp 9536 89
all 9537
imp 9538 89
imp 9539 89
imp 9533 9540
imp 9541 89
imp 9542 9505
imp 7566 9543
imp 8474 9398
imp 3142 9545
all 9546
spec 9547 5 2429
spec 9544 1 9548
mp 948 9549 2429
mp 807 9550 2429
mp 9321 9527 9551
intro 9552
intro 9553
gen 9554
gen 9555
mp 9493 9498 9556
intro 9557
mp 9496 9497 9558
intro 9559
mp 9298 9489 9560
intro 9561
intro 9562
mp 9332 2429 2429
intro 9564
intro 9565
mp 9334 2429 9566
intro 9567
dne 9568
mp 9332 9563 9569
intro 9570
intro 9498
intro 9572
mp 9334 2429 9573
intro 9574
dne 9575
mp 9314 9571 9576
intro 9577
mp 9335 9578 2429
mp 9488 2429 9579
intro 9580
gen 9581
mp 9337 9463 9582
intro 9583
dne 9584
mp 9301 2429 9585
intro 9586
gen 9587
mp 9190 9276 9588
intro 9589
dne 9590
intro 9591
mp 9147 2429 2429
intro 9593
intro 9594
mp 9149 2429 9595
intro 9596
dne 9597
mp 9147 9592 9598
intro 9599
mp 9141 2429 2429
intro 9601
intro 9602
mp 9149 2429 9603
intro 9604
dne 9605
mp 9141 9600 9606
intro 9607
mp 9150 2429 2429
intro 9609
intro 9610
mp 9152 2429 9611
intro 9612
dne 9613
mp 9150 9608 9614
intro 9615
mp 326 2429 2429
intro 9617
intro 9618
mp 9152 2429 9619
intro 9620
dne 9621
mp 326 9616 9622
intro 9623
mp 9153 9624 2429
mp 9184 2429 9625
intro 9626
gen 9627
mp 9155 9171 9628
intro 9629
dne 9630
gen 9631
gen 9632
gen 9633
gen 9634
mp 791 9138 9635
intro 9636
= 169 127
imp 9638 89
all 9639
imp 9640 89
imp 774 9328
imp 9641 9642
all 9643
all 9644
imp 9645 89
all 9646
imp 9647 89
imp 361 9648
all 9649
= 25 17
imp 9651 89
all 9652
imp 9653 89
spec 9649 5 2429
spec 92 5 2429
mp 9654 9655 9656
intro 9657
= 169 636
imp 9659 89
all 9660
imp 9661 89
imp 9662 9642
all 9663
all 9664
imp 9665 89
all 9666
imp 9667 89
imp 501 9668
imp 9649 9669
all 9670
= 2 17
imp 9672 89
all 9673
imp 9674 89
imp 262 726
all 9676
all 9677
imp 9678 89
all 9679
imp 9680 89
imp 9675 9681
ind 9649
= 0 270
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 268 9688
imp 9689 89
imp 8102 9690
imp 262 9691
all 9692
all 9693
spec 9679 0 2429
= 169 17
imp 9696 89
all 9697
imp 9698 89
spec 181 5 2429
= 740 0
imp 9701 89
all 9702
imp 9703 89
imp 97 7574
imp 9704 9705
spec 7587 0 7588
spec 9706 5 9707
mp 262 9708 2429
spec 97 5 2429
mp 9675 9709 9710
mp 9699 9700 9711
intro 9712
dne 9713
intro 9714
intro 9715
gen 9716
gen 9717
mp 9694 9695 9718
intro 9719
intro 9720
mp 9682 9683 9721
mp 361 2429 2429
= 169 638
imp 9724 89
all 9725
imp 9726 89
imp 807 613
imp 9727 9728
all 9729
all 9730
imp 9731 89
all 9732
imp 9733 89
imp 8390 89
all 9735
imp 774 89
all 9737
imp 9738 89
= 798 270
imp 9740 89
all 9741
imp 9742 89
imp 9743 89
imp 268 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
all 9749
spec 417 446 2429
spec 9750 127 9751
spec 9739 5 9752
imp 8451 9405
imp 852 9754
all 9755
all 9756
imp 9757 89
all 9758
imp 9759 89
* 636 446
s 9761
= 169 9762
imp 9763 89
all 9764
imp 9765 89
* 1 9762
+ 9767 17
= 5 9768
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
imp 9766 9773
imp 9774 89
imp 9521 9405
imp 758 9776
all 9777
all 9778
imp 9779 89
imp 9775 9780
imp 9781 89
imp 9782 89
all 9783
= 59 590
imp 9785 89
all 9786
imp 9787 89
imp 3443 9788
imp 326 9789
all 9790
* 638 590
s 9792
= 169 9793
imp 9794 89
all 9795
imp 9796 89
* 1 9793
+ 9798 17
= 5 9799
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9797 9804
imp 9805 89
= 590 800
imp 9807 89
all 9808
imp 9809 89
imp 9810 89
imp 797 9811
imp 9812 89
= 112 800
imp 9814 89
all 9815
imp 9816 89
imp 9817 89
imp 797 9818
imp 9819 89
imp 9813 9820
imp 948 9821
all 9822
all 9823
imp 9824 89
imp 9806 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 3443 9830
imp 9791 9831
imp 1659 9832
= 59 597
imp 9834 89
all 9835
imp 9836 89
imp 361 9837
imp 326 9838
all 9839
= 5 8965
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
imp 8964 9845
imp 9846 89
= 597 8444
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
imp 8442 9852
imp 9853 89
= 112 8444
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 8442 9859
imp 9860 89
imp 9854 9861
imp 589 9862
all 9863
all 9864
imp 9865 89
imp 9847 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9344 9871
imp 9840 9872
imp 1777 9873
all 9874
= 765 599
imp 9876 89
all 9877
imp 9878 89
imp 9879 89
imp 596 9880
imp 9881 89
imp 9882 613
imp 589 9883
all 9884
all 9885
imp 9886 89
imp 585 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 361 9892
imp 578 9893
imp 571 9894
all 9895
all 9896
spec 629 5 2429
spec 9897 112 9898
spec 9875 17 9899
spec 9833 1 9900
mp 441 9901 2429
= 8 597
imp 9903 89
all 9904
imp 9905 89
imp 9906 9788
imp 326 9907
spec 9908 1 2429
mp 326 9909 2429
= 128 590
imp 9911 89
all 9912
imp 9913 89
imp 9194 108
imp 1967 9915
spec 125 1 2429
spec 124 112 9917
spec 9916 446 9918
mp 445 9919 2429
mp 9914 9920 2429
mp 9344 9910 9921
intro 9922
intro 9923
gen 9924
mp 453 9902 9925
= 1830 127
imp 9927 89
all 9928
imp 9929 89
imp 7570 108
imp 8591 9931
spec 124 590 9917
spec 9932 112 9933
* 636 597
s 9935
= 7 9936
imp 9937 89
all 9938
imp 9939 89
* 1 9936
+ 9941 5
= 765 9942
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9940 9947
imp 9948 89
= 8 765
imp 9950 89
all 9951
imp 9952 89
imp 9949 9953
= 8 798
imp 9955 89
all 9956
imp 9957 89
imp 807 9958
all 9959
= 8 1036
imp 9961 89
all 9962
imp 9963 89
imp 8953 9964
all 9965
all 9966
spec 634 590 2429
spec 9967 446 9968
spec 9960 17 9969
spec 9954 1 9970
mp 8390 9971 2429
mp 9906 9934 9972
mp 9930 9973 2429
mp 445 9926 9974
imp 8474 9820
imp 6969 9976
all 9977
all 9978
imp 9979 89
all 9980
imp 9981 89
spec 9980 1 2429
= 5 446
imp 9984 89
= 740 597
imp 9986 89
all 9987
imp 9988 89
= 590 9066
imp 9990 89
all 9991
imp 9992 89
imp 9993 89
imp 9065 9994
imp 9995 89
= 127 9066
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9065 10001
imp 10002 89
imp 9996 10003
imp 9989 10004
= 446 8444
imp 10006 89
all 10007
imp 10008 89
imp 10009 89
imp 8442 10010
imp 10011 89
imp 9854 10012
imp 1116 10013
all 10014
spec 10015 5 2429
spec 10005 1 10016
mp 758 10017 2429
* 380 1036
s 10019
= 7 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 5
= 1179 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
imp 10033 9996
imp 9989 10034
imp 8498 9854
imp 1116 10036
all 10037
spec 10038 5 2429
spec 10035 1 10039
mp 758 10040 2429
mp 8451 10041 2429
mp 9521 10018 10042
intro 10043
spec 8594 446 8595
spec 8601 446 8602
mp 852 10046 2429
mp 6407 10045 10047
mp 9985 10048 2429
mp 758 10044 10049
mp 9405 2429 10050
intro 10051
* 6 765
s 10053
= 169 10054
imp 10055 89
all 10056
imp 10057 89
* 1 10054
+ 10059 17
= 127 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10058 10065
imp 10066 89
subst 6371 5 446 2429 6439
* 848 798
s 10069
= 7 10070
imp 10071 89
all 10072
imp 10073 89
* 1 10070
+ 10075 5
= 1036 10076
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
imp 10074 10081
imp 10082 89
* 1022 765
s 10084
= 7 10085
imp 10086 89
all 10087
imp 10088 89
* 1 10085
+ 10090 5
= 127 10091
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
imp 10089 10096
imp 10097 89
= 637 10070
imp 10099 89
all 10100
imp 10101 89
+ 10075 127
= 1036 10103
imp 10104 89
all 10105
imp 10106 89
imp 10107 89
imp 10102 10108
imp 10109 89
* 1022 1036
s 10111
= 1046 10112
imp 10113 89
all 10114
imp 10115 89
* 1 10112
+ 10117 446
= 1179 10118
imp 10119 89
all 10120
imp 10121 89
imp 10122 89
imp 10116 10123
imp 10124 89
= 7 10112
imp 10126 89
all 10127
imp 10128 89
+ 10117 5
= 1179 10130
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
imp 10129 10135
imp 10136 89
imp 10137 3310
imp 10125 10138
* 1222 1179
s 10140
= 169 10141
imp 10142 89
all 10143
imp 10144 89
* 1 10141
+ 10146 17
= 1084 10147
imp 10148 89
all 10149
imp 10150 89
imp 10151 89
imp 10145 10152
imp 10153 89
= 7 10141
imp 10155 89
all 10156
imp 10157 89
+ 10146 5
= 1084 10159
imp 10160 89
all 10161
imp 10162 89
imp 10163 89
imp 10158 10164
imp 10165 89
imp 10166 104
imp 10154 10167
all 10168
* 380 1084
s 10170
= 169 10171
imp 10172 89
all 10173
imp 10174 89
* 1 10171
+ 10176 17
= 1047 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
imp 10175 10182
imp 10183 89
= 7 10171
imp 10185 89
all 10186
imp 10187 89
+ 10176 5
= 1047 10189
imp 10190 89
all 10191
imp 10192 89
imp 10193 89
imp 10188 10194
imp 10195 89
imp 10196 104
imp 10184 10197
all 10198
all 10199
= 1076 540
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 538 10205
imp 10206 89
= 1076 692
imp 10208 89
all 10209
imp 10210 89
imp 10211 89
imp 691 10212
imp 10213 89
imp 10214 104
imp 10207 10215
all 10216
all 10217
all 10218
spec 705 798 2429
spec 10219 765 10220
spec 10200 446 10221
spec 10169 112 10222
spec 10139 1 10223
mp 10110 10224 2429
mp 10083 10225 2429
subst 10098 112 1 10226 2429
intro 10227
* 6 1036
s 10229
= 169 10230
imp 10231 89
all 10232
imp 10233 89
* 1 10230
+ 10235 17
= 1179 10236
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
imp 10234 10241
imp 10242 89
subst 3312 446 5 10068 3314
subst 10243 5 446 10244 2429
mp 10083 10228 10245
subst 10067 446 5 10068 10246
mp 9405 2429 10247
intro 10248
mp 9985 10052 10249
intro 10250
dne 10251
intro 10252
intro 10253
gen 10254
gen 10255
mp 9757 9983 10256
intro 10257
intro 10258
mp 9779 2429 2429
intro 10260
intro 10261
mp 9781 2429 10262
intro 10263
dne 10264
mp 9779 10259 10265
intro 10266
mp 9775 2429 2429
intro 10268
intro 10269
mp 9781 2429 10270
intro 10271
dne 10272
mp 9775 10267 10273
intro 10274
mp 9782 10275 2429
mp 9982 2429 10276
intro 10277
gen 10278
mp 9784 9975 10279
intro 10280
dne 10281
mp 9760 2429 10282
intro 10283
gen 10284
mp 9736 9753 10285
intro 10286
dne 10287
mp 9734 2429 10288
intro 10289
gen 10290
mp 9647 9723 10291
intro 10292
dne 10293
intro 10294
= 25 168
imp 10296 89
all 10297
imp 10298 89
imp 186 108
imp 10299 10300
spec 124 193 9917
spec 10301 17 10302
spec 102 1 2429
mp 102 10303 10304
mp 501 10305 2429
mp 361 10295 10306
intro 10307
intro 10308
gen 10309
mp 9671 9722 10310
mp 9650 9658 10311
intro 10312
intro 10313
intro 10314
gen 10315
gen 10316
gen 10317
gen 10318
mp 739 9637 10319
intro 10320
+ 548 5
= 10322 446
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
imp 691 10327
imp 10328 89
+ 548 17
= 10330 446
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
imp 538 10335
imp 10336 89
= 740 9762
imp 10338 89
all 10339
imp 10340 89
* 9762 1
+ 10342 112
= 10343 590
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 10341 10348
imp 10349 89
= 7 9762
imp 10351 89
all 10352
imp 10353 89
+ 10342 5
= 10355 590
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 10354 10360
imp 10361 89
imp 10362 7059
imp 10350 10363
* 9793 1
+ 10365 17
= 10366 597
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 9797 10371
imp 10372 89
= 7 9793
imp 10374 89
all 10375
imp 10376 89
+ 10365 5
= 10378 597
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
imp 10385 104
imp 10373 10386
all 10387
= 662 765
imp 10389 89
all 10390
imp 10391 89
imp 10392 89
imp 661 10393
imp 10394 89
= 386 765
imp 10396 89
all 10397
imp 10398 89
imp 10399 89
imp 384 10400
imp 10401 89
imp 10402 104
imp 10395 10403
all 10404
all 10405
spec 681 127 2429
spec 10406 263 10407
spec 10388 5 10408
spec 10364 1 10409
+ 9767 5
= 590 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10354 10416
imp 10417 89
imp 10418 10362
* 592 1
+ 10420 5
= 10421 597
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 596 10426
imp 10427 89
imp 606 10428
all 10429
= 765 270
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 268 10435
imp 10436 89
= 400 765
imp 10438 89
all 10439
imp 10440 89
imp 10441 89
imp 268 10442
imp 10443 89
imp 10437 10444
all 10445
all 10446
spec 686 127 2429
spec 10447 112 10448
spec 10430 17 10449
spec 10419 5 10450
mp 547 10451 2429
mp 10337 10410 10452
spec 10419 1 10450
mp 699 10454 2429
mp 10329 10453 10455
intro 10456
intro 10457
gen 10458
gen 10459
gen 10460
gen 10461
gen 10462
mp 706 10321 10463
intro 10464
mp 268 2429 2429
intro 10466
intro 10467
mp 276 2429 10468
intro 10469
dne 10470
mp 268 2429 10471
mp 274 2429 2429
intro 10473
intro 10474
mp 276 2429 10475
intro 10476
dne 10477
spec 10332 1 2429
* 506 5
+ 10480 17
= 10481 1
subst 6745 127 270 2429 6857
= 10481 42
= 548 539
spec 66 264 2429
spec 10485 1 10486
refl 400
law 10488
subst 10484 399 269 10487 10489
subst 10482 270 127 10483 10490
mp 401 10479 10491
intro 10492
mp 10334 2429 10493
intro 10494
gen 10495
mp 273 10478 10496
intro 10497
dne 10498
mp 404 10472 10499
intro 10500
intro 10501
gen 10502
gen 10503
gen 10504
gen 10505
mp 687 10465 10506
intro 10507
imp 648 89
all 10509
+ 643 17
= 644 10511
= 2542 3207
= 127 112
imp 10513 10514
spec 6841 17 6842
spec 10515 643 10516
+ 7199 127
= 10518 1
+ 7186 112
+ 7199 112
= 10520 10521
imp 361 7059
imp 121 10523
spec 214 5 2429
spec 10524 1 10525
= 740 638
imp 10527 89
all 10528
imp 10529 89
= 637 848
imp 10531 89
all 10532
imp 10533 89
+ 952 112
= 10535 590
+ 7186 127
= 10537 590
imp 10538 204
imp 10536 10539
imp 10534 10540
= 1046 1022
imp 10542 89
all 10543
imp 10544 89
+ 1120 127
= 10546 597
* 848 1
+ 10548 446
= 10549 597
imp 10550 204
imp 10547 10551
imp 10545 10552
all 10553
= 2859 1222
imp 10555 89
all 10556
imp 10557 89
+ 3146 446
= 10559 765
* 1022 1
+ 10561 17
= 10562 765
imp 10563 204
imp 10560 10564
imp 10558 10565
all 10566
all 10567
= 637 1187
imp 10569 89
all 10570
imp 10571 89
+ 1223 112
= 10573 798
* 1222 1
+ 10575 17
= 10576 798
imp 10577 204
imp 10574 10578
imp 10572 10579
all 10580
all 10581
all 10582
= 644 1036
= 647 1036
imp 10585 204
imp 10584 10586
imp 642 10587
all 10588
all 10589
all 10590
all 10591
spec 656 446 2429
spec 10592 127 10593
spec 10583 17 10594
spec 10568 112 10595
spec 10554 1 10596
spec 10541 5 10597
mp 10530 10598 2429
mp 648 10599 2429
mp 645 10600 2429
mp 108 10526 10601
= 10518 590
= 10520 590
imp 10604 361
imp 10603 10605
imp 2928 10606
= 2859 1022
imp 10608 89
all 10609
imp 10610 89
+ 1120 446
= 10612 597
+ 10548 127
= 10614 597
imp 10615 204
imp 10613 10616
imp 10611 10617
all 10618
= 1023 1222
imp 10620 89
all 10621
imp 10622 89
+ 3146 590
= 10624 765
imp 10625 10564
imp 10623 10626
all 10627
all 10628
spec 10583 112 10594
spec 10629 17 10630
spec 10619 5 10631
spec 10607 1 10632
mp 642 10633 2429
mp 645 10634 2429
mp 648 10635 2429
mp 204 10602 10636
subst 6371 5 1 10637 6439
subst 6443 1 5 10638 6494
refl 10511
law 10640
subst 10522 5 1 10639 10641
= 1 10535
refl 647
law 10644
subst 10643 647 446 2429 10645
subst 6731 647 10511 10642 10646
subst 10519 446 10511 10647 2429
mp 10512 10517 10648
mp 7198 2429 10649
intro 10650
gen 10651
mp 10510 2429 10652
intro 10653
dne 10654
mp 37 2429 10655
intro 10656
gen 10657
mp 665 2429 10658
intro 10659
dne 10660
intro 10661
mp 673 2429 2429
intro 10663
intro 10664
mp 675 2429 10665
intro 10666
dne 10667
mp 673 10662 10668
intro 10669
mp 384 2429 2429
intro 10671
intro 10672
mp 675 2429 10673
intro 10674
dne 10675
mp 384 10670 10676
intro 10677
mp 676 10678 2429
intro 10679
mp 666 2429 2429
intro 10681
intro 10682
mp 668 2429 10683
intro 10684
dne 10685
mp 666 10680 10686
intro 10687
mp 661 2429 2429
intro 10689
intro 10690
mp 668 2429 10691
intro 10692
dne 10693
mp 661 10688 10694
intro 10695
mp 669 10696 2429
intro 10697
intro 10698
gen 10699
gen 10700
gen 10701
gen 10702
mp 682 10508 10703
intro 10704
s 10518
+ 10706 1
= 10707 10518
imp 10708 89
all 10709
imp 10710 89
spec 181 644 2429
+ 10535 1
= 10713 10518
imp 10714 89
all 10715
imp 10716 89
= 10707 10535
imp 10718 89
all 10719
imp 10720 89
+ 7746 446
s 10722
+ 10723 1
* 848 17
+ 10725 127
= 10724 10726
imp 10727 89
all 10728
imp 10729 89
+ 10726 1
= 10731 5
imp 10732 89
all 10733
imp 10734 89
= 10724 5
imp 10736 89
all 10737
imp 10738 89
imp 10735 10739
imp 10730 10740
* 1022 127
+ 10742 590
s 10743
+ 10744 1
= 10745 17
imp 10746 89
all 10747
imp 10748 89
= 10745 5
imp 10750 89
all 10751
imp 10752 89
imp 108 10753
imp 10749 10754
all 10755
s 644
spec 125 10757 2429
spec 10756 647 10758
spec 10741 644 10759
+ 7199 638
+ 10761 1
= 10762 10535
imp 10763 89
all 10764
imp 10765 89
= 10707 10761
imp 10767 89
all 10768
imp 10769 89
+ 7746 848
= 10724 10771
imp 10772 89
all 10773
imp 10774 89
+ 10771 1
= 10776 5
imp 10777 89
all 10778
imp 10779 89
imp 10780 10739
imp 10775 10781
+ 643 636
spec 10756 10783 10758
spec 10782 647 10784
+ 7199 636
+ 10786 1
= 10787 10761
imp 10788 89
all 10789
imp 10790 89
= 10707 10786
imp 10792 89
all 10793
imp 10794 89
+ 7746 638
= 10724 10796
imp 10797 89
all 10798
imp 10799 89
+ 10796 1
= 10801 5
imp 10802 89
all 10803
imp 10804 89
imp 10805 10739
imp 10800 10806
+ 643 380
spec 10756 10808 10758
spec 10807 10783 10809
= 10757 10808
= 10706 1
imp 10812 10739
spec 110 10757 2429
spec 10813 10808 10814
= 1 10786
addS 643 112
law 10817
refl 10808
law 10819
subst 10816 10808 10757 10818 10820
mp 10811 10815 10821
mp 10795 10810 10822
+ 7199 1
= 10824 7199
imp 10825 89
all 10826
imp 10827 89
+ 7746 1
= 10829 7746
imp 10830 89
all 10831
imp 10832 89
+ 7746 5
= 10801 10834
imp 10835 89
all 10836
imp 10837 89
imp 3438 10838
imp 10833 10839
+ 10742 1
= 10841 10742
imp 10842 89
all 10843
imp 10844 89
+ 10742 17
+ 10846 1
+ 10742 5
= 10847 10848
imp 10849 89
all 10850
imp 10851 89
imp 108 10852
imp 10845 10853
all 10854
+ 8768 1
= 10856 112
imp 10857 89
all 10858
imp 10859 89
+ 8768 17
+ 10861 1
= 10862 135
imp 10863 89
all 10864
imp 10865 89
imp 108 10866
imp 10860 10867
all 10868
all 10869
spec 144 643 2429
spec 10870 643 10871
spec 10855 380 10872
spec 10840 636 10873
spec 92 643 2429
mp 10828 10874 10875
mp 642 10876 2429
mp 10791 10823 10877
mp 10770 10785 10878
+ 952 1
= 10880 10535
imp 10881 89
all 10882
imp 10883 89
= 10762 952
imp 10885 89
all 10886
imp 10887 89
= 10776 10725
imp 10889 89
all 10890
imp 10891 89
+ 10725 1
= 10893 5
imp 10894 89
all 10895
imp 10896 89
imp 10897 10780
imp 10892 10898
+ 10742 1022
+ 10900 1
= 10901 17
imp 10902 89
all 10903
imp 10904 89
= 10901 5
imp 10906 89
all 10907
imp 10908 89
imp 108 10909
imp 10905 10910
all 10911
spec 125 10783 2429
spec 10912 646 10913
spec 10899 647 10914
* 638 168
+ 10916 1
= 10917 952
imp 10918 89
all 10919
imp 10920 89
= 10762 10916
imp 10922 89
all 10923
imp 10924 89
* 848 380
= 10776 10926
imp 10927 89
all 10928
imp 10929 89
+ 10926 1
= 10931 5
imp 10932 89
all 10933
imp 10934 89
imp 10935 10780
imp 10930 10936
* 636 6
spec 10912 10938 10913
spec 10937 646 10939
= 10783 10938
= 10761 1
imp 10942 10780
spec 110 10783 2429
spec 10943 10938 10944
= 1 10916
mulS 636 5
law 10947
refl 10938
law 10949
subst 10946 10938 10783 10948 10950
mp 10941 10945 10951
mp 10925 10940 10952
= 10931 1120
imp 10954 89
all 10955
imp 10956 89
imp 7574 10957
imp 7745 10958
= 1023 1022
imp 10960 89
all 10961
imp 10962 89
+ 3609 1
= 10964 3146
imp 10965 89
all 10966
imp 10967 89
imp 108 10968
imp 10963 10969
all 10970
= 4136 112
imp 10972 89
all 10973
imp 10974 89
* 1222 17
+ 10976 1
= 10977 148
imp 10978 89
all 10979
imp 10980 89
imp 108 10981
imp 10975 10982
all 10983
all 10984
spec 157 636 2429
spec 10985 636 10986
spec 10971 6 10987
spec 10959 1 10988
mp 7741 10989 7780
mp 186 10990 2429
mp 10921 10953 10991
mp 10888 10915 10992
= 647 647
spec 10882 17 2429
mp 10994 10995 10645
intro 10996
mp 10884 10993 10997
mp 10766 10879 10998
mp 10721 10760 10999
= 647 644
= 10535 1
imp 11002 10735
spec 110 647 2429
spec 11003 644 11004
= 1 10518
refl 644
law 11007
subst 11006 644 446 2429 11008
subst 11002 446 644 11009 2429
mp 11001 11005 11010
mp 10717 11000 11011
mp 10711 10712 11012
intro 11013
imp 204 89
spec 236 1 2429
spec 235 5 11016
mp 11015 11017 2429
mp 186 11014 11018
intro 11019
dne 11020
intro 11021
intro 11022
intro 11023
gen 11024
gen 11025
gen 11026
gen 11027
gen 11028
gen 11029
mp 657 10705 11030
intro 11031
+ 5 269
= 11033 127
spec 1965 269 2429
* 5 506
+ 17 11036
= 11037 1
= 25 42
spec 15 5 2429
spec 11039 269 11040
subst 11038 270 127 10483 11041
mp 11034 11035 11042
intro 11043
mp 1967 2429 11044
intro 11045
gen 11046
mp 273 10478 11047
intro 11048
dne 11049
intro 11050
gen 11051
gen 11052
gen 11053
gen 11054
mp 635 11032 11055
intro 11056
= 7 127
imp 11058 89
all 11059
imp 11060 89
* 6 446
s 11062
* 11063 1
* 9762 17
s 11065
= 11064 11066
imp 11067 89
all 11068
imp 11069 89
imp 11061 11070
all 11071
imp 11072 89
all 11073
imp 204 450
imp 326 11075
all 11076
* 6 590
s 11078
* 11079 1
* 8377 17
s 11081
= 11080 11082
imp 11083 89
all 11084
imp 11085 89
imp 501 11086
all 11087
imp 11088 89
all 11089
imp 11090 89
imp 11077 11091
imp 441 11092
spec 520 17 2429
spec 11093 5 11094
mp 571 11095 2429
mp 578 11096 2429
+ 9767 112
= 5 11098
imp 11099 89
all 11100
imp 11101 89
imp 11102 89
imp 10341 11103
imp 11104 89
imp 774 9405
imp 758 11106
all 11107
all 11108
imp 11109 89
imp 11105 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
s 10480
* 505 446
+ 11117 17
* 11116 11118
+ 446 11119
= 11120 540
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 538 11125
imp 11126 89
* 9793 112
s 11128
* 9792 597
+ 11130 127
* 11129 11131
+ 597 11132
= 11133 599
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 596 11138
imp 11139 89
imp 606 11140
imp 589 11141
all 11142
all 11143
imp 11144 89
imp 11127 11145
imp 11146 89
s 399
* 263 127
+ 11149 5
* 11148 11150
+ 127 11151
spec 11113 11152 2429
= 25 505
imp 11154 89
all 11155
imp 11156 89
imp 121 8600
spec 175 5 2429
spec 11158 263 11159
= 128 505
imp 11161 89
all 11162
imp 11163 89
= 25 127
imp 11165 89
all 11166
imp 11167 89
= 113 446
imp 11169 89
all 11170
imp 11171 89
imp 9194 121
imp 11172 11173
= 128 17
imp 11175 89
all 11176
imp 11177 89
imp 108 710
imp 11178 11179
all 11180
spec 125 5 2429
spec 11181 112 11182
spec 11174 263 11183
mp 11168 11184 2429
+ 8276 1
= 11186 505
imp 11187 89
all 11188
imp 11189 89
= 128 8276
imp 11191 89
all 11192
imp 11193 89
* 51 446
= 1529 11195
imp 11196 89
all 11197
imp 11198 89
+ 11195 1
= 11200 5
imp 11201 89
all 11202
imp 11203 89
imp 11204 9194
imp 11199 11205
= 1030 17
imp 11207 89
all 11208
imp 11209 89
imp 108 9201
imp 11210 11211
all 11212
spec 125 112 2429
spec 11213 4032 11214
spec 11206 263 11215
= 112 4032
imp 3310 9194
spec 110 112 2429
spec 11218 4032 11219
= 1 8276
spec 56 112 2429
refl 4032
law 11223
subst 11221 4032 112 11222 11224
mp 11217 11220 11225
mp 11194 11216 11226
= 128 127
imp 11228 89
all 11229
imp 11230 89
= 11200 643
imp 11232 89
all 11233
imp 11234 89
imp 9194 11235
imp 7323 11236
= 313 638
imp 11238 89
all 11239
imp 11240 89
+ 4030 1
= 11242 952
imp 11243 89
all 11244
imp 11245 89
imp 108 11246
imp 11241 11247
all 11248
= 11242 148
imp 11250 89
all 11251
imp 11252 89
imp 108 11253
imp 571 11254
all 11255
all 11256
spec 157 51 2429
spec 11257 168 11258
spec 11249 112 11259
spec 11237 112 11260
mp 7319 11261 7332
spec 92 112 2429
mp 11231 11262 11263
mp 11190 11227 11264
mp 11164 11185 11265
mp 11157 11160 11266
mp 538 2429 11267
* 1 11150
+ 11269 127
* 11270 264
+ 11271 5
= 11152 11272
spec 11122 11270 2429
s 548
* 11275 11118
+ 446 11276
* 1 11118
+ 11278 446
* 11279 506
+ 11280 17
= 11277 11281
s 10342
* 9761 590
+ 11284 5
* 11283 11285
+ 590 11286
* 1 11285
+ 11288 590
* 11289 9762
+ 11290 5
= 11287 11291
all 11292
s 10365
* 9792 17
+ 11295 5
* 11294 11296
+ 17 11297
* 1 11296
+ 11299 17
* 11300 9793
+ 11301 5
= 11298 11302
all 11303
all 11304
spec 533 263 2429
spec 11305 127 11306
spec 11293 5 11307
spec 11282 1 11308
mp 11273 11274 11309
intro 11310
mp 11124 11268 11311
intro 11312
mp 11127 2429 11313
= 10420 11132
imp 11315 89
all 11316
imp 11317 89
* 8928 1
= 11319 5
imp 11320 89
all 11321
imp 11322 89
= 6283 8965
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 8964 11328
imp 11329 89
imp 11323 11330
imp 8972 11331
+ 11284 112
* 11066 11333
= 169 8974
imp 11335 89
all 11336
imp 11337 89
+ 8979 17
= 798 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11338 11344
imp 11345 89
* 8974 1
= 11347 5
imp 11348 89
all 11349
imp 11350 89
+ 798 5
= 11352 11339
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 11338 11357
imp 11358 89
imp 11351 11359
imp 11346 11360
all 11361
= 169 9529
imp 11363 89
all 11364
imp 11365 89
+ 9534 17
= 1036 11367
imp 11368 89
all 11369
imp 11370 89
imp 11371 89
imp 11366 11372
imp 11373 89
* 9529 1
= 11375 5
imp 11376 89
all 11377
imp 11378 89
+ 1036 5
= 11380 11367
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
imp 11366 11385
imp 11386 89
imp 11379 11387
imp 11374 11388
all 11389
all 11390
= 1179 540
imp 11392 89
all 11393
imp 11394 89
imp 11395 89
imp 538 11396
imp 11397 89
+ 1179 5
= 11399 540
imp 11400 89
all 11401
imp 11402 89
imp 11403 89
imp 538 11404
imp 11405 89
imp 552 11406
imp 11398 11407
all 11408
all 11409
all 11410
spec 566 590 2429
spec 11411 446 11412
spec 11391 5 11413
spec 11362 1 11414
spec 11332 11334 11415
mp 606 11416 2429
= 10420 11129
imp 11418 89
all 11419
imp 11420 89
* 848 597
s 11422
* 11423 127
s 11424
= 11319 11425
imp 11426 89
all 11427
imp 11428 89
* 11425 5
= 11319 11430
imp 11431 89
all 11432
imp 11433 89
imp 11429 11434
= 11347 17
imp 11436 89
all 11437
imp 11438 89
= 11347 69
imp 11440 89
all 11441
imp 11442 89
imp 11439 11443
all 11444
spec 346 11063 2429
spec 11445 11066 11446
spec 11435 11333 11447
* 6 597
s 11449
* 11450 1
= 11451 11425
imp 11452 89
all 11453
imp 11454 89
imp 3390 11455
spec 11456 5 2429
mp 589 11457 2429
mp 11421 11448 11458
mp 11318 11417 11459
intro 11460
intro 11461
gen 11462
gen 11463
mp 11144 11314 11464
intro 11465
mp 11147 11153 11466
intro 11467
mp 11115 2429 11468
intro 11469
gen 11470
mp 11074 11097 11471
intro 11472
dne 11473
intro 11474
intro 11475
intro 11476
gen 11477
gen 11478
gen 11479
gen 11480
mp 630 11057 11481
intro 11482
mp 538 2429 2429
intro 11484
intro 11485
mp 546 2429 11486
intro 11487
dne 11488
mp 538 2429 11489
mp 544 2429 2429
intro 11491
intro 11492
mp 546 2429 11493
intro 11494
dne 11495
+ 590 17
= 11497 11098
imp 11498 89
all 11499
imp 11500 89
= 10342 17
imp 11502 89
all 11503
+ 9798 127
= 2707 11505
imp 11506 89
all 11507
imp 11508 89
* 8 9762
+ 11510 112
= 11497 11511
spec 11507 8 2429
* 18 9793
+ 11514 127
= 3207 11515
* 5 9762
+ 11517 112
subst 6570 590 11518 2429 6679
* 17 9793
+ 11520 127
+ 11521 1
= 11522 11515
* 9793 5
= 1 11524
refl 10342
law 11526
subst 11525 10342 17 2429 11527
subst 7201 17 10342 11528 7209
+ 11521 11524
= 11530 1
* 1 3295
* 5 3295
+ 2616 112
+ 11533 11534
+ 5 11535
+ 3392 11536
+ 11532 11537
+ 1 11538
= 1 11515
= 11515 1
+ 11533 2616
+ 5 11542
+ 3392 11543
+ 11532 11544
+ 1 11545
+ 11546 112
* 17 2479
+ 11548 2618
+ 17 11549
+ 2575 11550
+ 2572 11551
+ 5 11552
+ 11553 127
= 11554 1
+ 11545 112
+ 1 11556
+ 11552 127
+ 5 11558
= 11559 8
= 11558 1
+ 11544 112
+ 11532 11562
+ 11551 127
+ 2572 11564
+ 2572 1
= 11565 11566
= 11564 1
+ 11543 112
+ 3392 11569
+ 11550 127
+ 2575 11571
+ 2575 1
= 11572 11573
= 11571 1
+ 11542 112
+ 5 11576
+ 11549 127
+ 17 11578
= 11579 25
+ 11549 1
+ 2618 1
+ 11548 11582
= 11581 11583
* 112 2610
+ 11585 5
+ 11586 1
+ 11585 8
= 11587 11588
all 11589
spec 23 11533 2429
spec 11590 2616 11591
spec 11584 112 11592
refl 11577
law 11594
subst 11580 11576 11535 11593 11595
+ 11550 1
+ 17 11581
= 11597 11598
+ 112 8
= 159 11600
all 11601
spec 23 5 2429
spec 11602 11542 11603
spec 11599 112 11604
subst 11575 11577 11536 11596 11605
refl 11570
law 11607
subst 11574 11569 11536 11606 11608
+ 11551 1
+ 2575 11597
= 11610 11611
+ 2577 5
+ 11613 1
+ 2577 8
= 11614 11615
all 11616
spec 23 3392 2429
spec 11617 11543 11618
spec 11612 112 11619
subst 11568 11570 11537 11609 11620
refl 11563
law 11622
subst 11567 11562 11537 11621 11623
+ 11552 1
+ 2572 11610
= 11625 11626
* 17 2610
+ 11628 5
+ 11629 1
+ 11628 8
= 11630 11631
all 11632
spec 23 11532 2429
spec 11633 11544 11634
spec 11627 112 11635
subst 11561 11563 11538 11624 11636
refl 11557
law 11638
subst 11560 11556 11538 11637 11639
+ 11553 1
+ 5 11625
= 11641 11642
spec 23 1 2429
spec 22 11545 11644
spec 11643 112 11645
subst 11555 11557 11539 11640 11646
= 11515 2542
= 11514 1
+ 3295 446
+ 51 11650
* 13 11651
+ 5 17
+ 2479 590
+ 51 11654
* 11653 11655
= 11656 1
+ 11532 3392
+ 1 11658
+ 11659 11543
+ 2572 2575
+ 5 11661
+ 11662 11550
= 11663 1
+ 11658 11543
+ 1 11665
+ 11661 11550
+ 5 11667
= 11668 8
+ 11661 1
+ 2572 11573
= 11670 11671
spec 11633 3392 11634
spec 11672 11543 11673
refl 11666
law 11675
subst 11669 11665 11545 11674 11676
+ 11662 1
+ 5 11670
= 11678 11679
spec 22 11658 11644
spec 11680 11543 11681
subst 11664 11666 11546 11677 11682
* 1 11651
* 5 11651
+ 11684 11685
* 5 11655
* 17 11655
+ 11687 11688
= 11689 1
+ 11659 11685
+ 11662 11688
= 11692 11678
= 11688 1
* 5 51
* 5 11650
+ 11695 11696
* 17 51
* 17 11654
+ 11698 11699
= 11700 1
+ 5 11696
+ 17 11699
= 11703 25
+ 2479 1
* 17 11705
+ 11548 70
= 11706 11707
* 112 8
+ 148 335
= 11709 11710
all 11711
spec 74 5 2429
spec 11712 3295 11713
spec 11708 446 11714
refl 11702
law 11716
subst 11704 11696 11542 11715 11717
+ 1 11699
= 11700 11719
spec 53 5 2429
refl 11697
law 11722
subst 11720 11695 5 11721 11723
subst 11701 11702 11543 11718 11724
* 17 313
+ 11698 70
= 11726 11727
spec 11712 51 11713
spec 11728 11650 11729
subst 11694 11697 11543 11725 11730
refl 11691
law 11732
subst 11693 11685 11543 11731 11733
+ 1 11688
= 11689 11735
= 11687 1
* 1 11650
+ 52 11738
* 5 11654
+ 11695 11740
= 11741 1
+ 1 11738
+ 5 11740
= 11744 8
* 5 11705
+ 2572 59
= 11746 11747
spec 74 1 2429
spec 73 3295 11749
spec 11748 446 11750
refl 11743
law 11752
subst 11745 11738 11658 11751 11753
+ 1 11740
= 11741 11755
spec 53 1 2429
refl 11739
law 11758
subst 11756 52 1 11757 11759
subst 11742 11743 11659 11754 11760
* 5 313
+ 11695 59
= 11762 11763
spec 73 51 11749
spec 11764 11650 11765
subst 11737 11739 11659 11761 11766
refl 11686
law 11768
subst 11736 11684 11659 11767 11769
subst 11690 11691 11660 11734 11770
* 11653 1
+ 59 70
= 11772 11773
spec 80 1 2429
spec 79 5 11775
spec 11774 11651 11776
subst 11657 11686 11660 11771 11777
subst 11657 11660 11546 11683 11778
* 13 9762
* 11653 9793
= 11781 11772
= 9793 1
+ 11650 51
+ 11654 51
= 11785 1
+ 51 446
+ 3295 11787
+ 2479 313
+ 51 11705
= 11789 11790
+ 2610 8
+ 2610 1
+ 5 11793
= 11792 11794
all 11795
spec 34 3295 2429
spec 11796 51 11797
spec 11791 446 11798
+ 446 51
+ 3295 11800
+ 590 51
+ 2479 11802
= 11803 11705
+ 1 590
= 1030 11805
spec 15 446 2429
spec 11806 51 11807
refl 11801
law 11809
subst 11804 11800 11787 11808 11810
+ 11654 1
+ 2479 1030
= 11812 11813
+ 2610 5
+ 11815 1
= 11816 11792
all 11817
spec 23 3295 2429
spec 11818 446 11819
spec 11814 51 11820
subst 11786 11801 11788 11811 11821
subst 11786 11788 11651 11799 11822
s 11650
= 1 11785
+ 11650 0
s 11826
+ 11654 0
s 11828
= 11829 193
add0 11650
law 11831
refl 11827
law 11833
subst 11830 11826 11650 11832 11834
addS 11650 0
law 11836
subst 11786 11827 11824 11835 11837
refl 11784
law 11839
subst 11825 11784 11824 11838 11840
= 9793 193
= 9792 1
* 1933 446
* 11787 590
= 11845 1
+ 446 3295
spec 11806 3295 11807
+ 11195 3295
+ 6303 2479
+ 1 2479
= 11850 11851
spec 56 446 2429
refl 11849
law 11854
subst 11852 11195 446 11853 11855
* 11787 1
+ 55 1671
= 11857 11858
spec 4054 127 4055
spec 11859 446 11860
subst 11846 11849 11847 11856 11861
subst 11846 11847 11650 11848 11862
= 9792 2601
= 638 1
= 1529 5115
spec 15 127 2429
spec 11866 51 11867
= 1 11800
= 11800 1
+ 446 0
s 11871
= 11872 193
add0 127
law 11874
refl 2552
law 11876
subst 11873 2551 127 11875 11877
addS 127 0
law 11879
subst 11870 2552 636 11878 11880
refl 2546
law 11882
subst 11869 2546 636 11881 11883
subst 11865 2546 1933 11868 11884
refl 9761
law 11886
subst 11864 636 1933 11885 11887
subst 11843 11844 11650 11863 11888
refl 9762
law 11890
subst 11842 9761 11650 11889 11891
subst 11783 11824 11784 11841 11892
subst 11783 11784 11651 11823 11893
refl 11780
law 11895
subst 11782 9762 11651 11894 11896
= 11514 9798
spec 11039 1 11040
refl 11510
law 11900
subst 11898 8 13 11899 11901
subst 11649 11780 11652 11897 11902
subst 11649 11652 11546 11779 11903
refl 11511
law 11905
subst 11648 11510 11546 11904 11906
subst 11541 11547 11539 11647 11907
subst 11540 11511 11539 11908 11906
+ 11536 11659
+ 2618 127
+ 11548 11911
+ 17 11912
+ 11913 11662
= 11914 1
+ 3392 11535
+ 11532 11916
+ 1 11917
+ 5 11918
+ 2575 11912
+ 2572 11920
+ 5 11921
+ 17 11922
= 11923 1
+ 5 11917
+ 1 11925
+ 17 11921
+ 5 11927
= 11928 8
= 11927 1
+ 5 11916
+ 11532 11931
+ 17 11920
+ 2572 11933
= 11934 11566
+ 17 11573
+ 2575 25
= 11936 11937
+ 5 113
= 11600 11939
all 11940
spec 34 5 2429
spec 11941 3392 11942
spec 11938 11535 11943
refl 11932
law 11945
subst 11935 11931 11537 11944 11946
+ 17 11566
+ 2572 25
= 11948 11949
spec 11941 11532 11942
spec 11950 11916 11951
subst 11930 11932 11538 11947 11952
refl 11926
law 11954
subst 11929 11925 11538 11953 11955
spec 11941 1 11942
spec 32 11917 11957
subst 11924 11926 11539 11956 11958
+ 11535 11659
+ 5 11960
+ 11912 11662
+ 17 11962
= 11963 25
= 11962 1
+ 3392 11534
+ 11532 11966
+ 1 11967
+ 11533 11968
+ 2575 11911
+ 2572 11970
+ 5 11971
+ 11548 11972
= 11973 1
+ 11533 11967
+ 1 11975
+ 11548 11971
+ 5 11977
= 11978 8
= 11977 1
+ 11533 11966
+ 11532 11981
+ 11548 11970
+ 2572 11983
= 11984 11566
+ 11548 11573
+ 11548 1
+ 2575 11987
= 11986 11988
+ 11585 1
+ 5 11990
= 11588 11991
all 11992
spec 34 11533 2429
spec 11993 3392 11994
spec 11989 11534 11995
refl 11982
law 11997
subst 11985 11981 11916 11996 11998
+ 11548 11566
+ 2572 11987
= 12000 12001
spec 11993 11532 11994
spec 12002 11966 12003
subst 11980 11982 11917 11999 12004
refl 11976
law 12006
subst 11979 11975 11917 12005 12007
+ 11548 8
+ 5 11987
= 12009 12010
spec 11993 1 11994
spec 12011 11967 12012
subst 11974 11976 11918 12008 12013
+ 11534 11659
+ 11533 12015
+ 11911 11662
+ 11548 12017
= 12018 11987
= 12017 1
+ 3392 112
+ 11532 12021
+ 1 12022
+ 2616 12023
+ 2575 127
+ 2572 12025
+ 5 12026
+ 2618 12027
= 12028 1
+ 2616 12022
+ 1 12030
+ 2618 12026
+ 5 12032
= 12033 8
= 12032 1
+ 2616 12021
+ 11532 12036
+ 2618 12025
+ 2572 12038
= 12039 11566
+ 2618 11573
+ 2575 11582
= 12041 12042
+ 5985 8
+ 5985 1
+ 5 12045
= 12044 12046
all 12047
spec 34 2616 2429
spec 12048 3392 12049
spec 12043 112 12050
refl 12037
law 12052
subst 12040 12036 11966 12051 12053
+ 2618 11566
+ 2572 11582
= 12055 12056
spec 12048 11532 12049
spec 12057 12021 12058
subst 12035 12037 11967 12054 12059
refl 12031
law 12061
subst 12034 12030 11967 12060 12062
+ 2618 8
+ 5 11582
= 12064 12065
spec 12048 1 12049
spec 12066 12022 12067
subst 12029 12031 11968 12063 12068
+ 112 11659
+ 2616 12070
+ 127 11662
+ 2618 12072
= 12073 11582
= 12072 1
+ 112 11658
+ 1 12076
+ 127 11661
+ 5 12078
= 12079 8
= 12078 1
+ 112 3392
+ 11532 12082
+ 127 2575
+ 2572 12084
= 12085 11566
spec 2543 3392 2544
refl 12083
law 12088
subst 12086 12082 12021 12087 12089
+ 127 11566
+ 2572 128
= 12091 12092
+ 446 8
+ 5 1529
= 12094 12095
all 12096
spec 34 112 2429
spec 12097 11532 12098
spec 12093 3392 12099
subst 12081 12083 12022 12090 12100
refl 12077
law 12102
subst 12080 12076 12022 12101 12103
+ 127 8
+ 5 128
= 12105 12106
spec 12097 1 12098
spec 12107 11658 12108
subst 12075 12077 12023 12104 12109
refl 12071
law 12111
subst 12074 12070 12023 12110 12112
+ 11911 1
+ 2618 128
= 12114 12115
+ 5985 5
+ 12117 1
= 12118 12044
all 12119
spec 23 2616 2429
spec 12120 112 12121
spec 12116 11659 12122
subst 12020 12071 12024 12113 12123
subst 12020 12024 11968 12069 12124
refl 12016
law 12126
subst 12019 12015 11968 12125 12127
+ 11912 1
+ 11548 12114
= 12129 12130
spec 11590 11534 11591
spec 12131 11659 12132
subst 11965 12016 11969 12128 12133
subst 11965 11969 11918 12014 12134
refl 11961
law 12136
subst 11964 11960 11918 12135 12137
+ 11913 1
+ 17 12129
= 12139 12140
spec 11602 11535 11603
spec 12141 11659 12142
subst 11915 11961 11919 12138 12143
subst 11915 11919 11539 11959 12144
+ 11536 10342
+ 11913 11524
= 12147 12139
= 11524 1
* 11651 1
* 11655 5
= 12151 1
* 11650 1
+ 55 12153
* 11654 5
+ 244 12155
= 12156 1
+ 1 12153
+ 5 12155
= 12159 8
= 12155 1
* 3295 1
+ 12162 1671
+ 2609 2458
= 12164 1
+ 11532 1671
+ 2572 2458
= 12167 11566
spec 2629 1 2630
refl 12166
law 12170
subst 12168 1671 3392 12169 12171
+ 1 2458
= 12164 12173
= 2609 1
* 127 3392
= 2613 1
* 1 127
* 12178 446
* 2616 1
* 5 1671
= 12180 12181
spec 86 1 2429
spec 85 127 12183
spec 12182 446 12184
* 4017 446
= 2625 2601
= 1671 3392
spec 66 127 2429
spec 12188 1 12189
refl 12186
law 12191
subst 12187 4017 12178 12190 12192
= 1 2625
* 2624 1
* 446 59
= 12195 12196
* 2458 1
* 590 59
= 12198 12199
all 12200
spec 86 127 2429
spec 12201 1 12202
spec 12197 446 12203
subst 12194 12186 12176 12204 12192
subst 12177 12186 12179 12193 12205
subst 12177 12179 11532 12185 12206
* 127 1671
= 2650 1671
refl 12208
law 12210
subst 12209 1671 3392 12169 12211
* 2479 1
* 446 1813
= 12213 12214
spec 12201 446 12202
spec 12215 1 12216
subst 12175 12208 12176 12212 12217
subst 12175 12176 11532 12207 12218
refl 12163
law 12220
subst 12174 12162 11532 12219 12221
subst 12165 12166 11658 12172 12222
* 11654 1
+ 12213 1813
= 12224 12225
* 11815 1
+ 2656 59
= 12227 12228
all 12229
spec 80 3295 2429
spec 12230 446 12231
spec 12226 1 12232
subst 12161 12163 11658 12223 12233
refl 12158
law 12235
subst 12160 12153 11658 12234 12236
+ 1 12155
= 12156 12238
spec 56 1 2429
refl 12154
law 12241
subst 12239 55 1 12240 12242
subst 12157 12158 11659 12237 12243
* 11655 1
+ 55 12224
= 12245 12246
spec 4054 11650 4055
spec 12247 1 12248
subst 12152 12154 11659 12244 12249
= 11524 64
subst 12251 9762 11651 11894 11527
subst 12149 12150 11659 12250 12252
refl 12146
law 12254
subst 12148 10342 11659 12253 12255
+ 1 11524
= 11530 12257
= 11521 1
= 11521 2542
= 11520 1
= 11520 70
refl 11517
law 12263
subst 12262 9762 11651 11894 12264
subst 12261 11685 11543 11731 12265
refl 11518
law 12267
subst 12260 11517 11543 12266 12268
subst 12259 11569 11536 11606 12269
+ 11518 10342
refl 12271
law 12272
subst 12258 11518 11536 12270 12273
subst 11531 12146 11910 12256 12274
subst 11531 11910 11539 12145 12275
subst 11531 11539 11511 11909 12276
subst 11523 10342 17 11529 12277
subst 11516 11518 590 11519 12278
mp 11512 11513 12279
intro 12280
mp 11509 2429 12281
intro 12282
gen 12283
mp 11504 2429 12284
intro 12285
dne 12286
mp 11501 2429 12287
intro 12288
gen 12289
mp 543 11496 12290
intro 12291
dne 12292
mp 557 11490 12293
intro 12294
intro 12295
intro 12296
gen 12297
gen 12298
gen 12299
gen 12300
gen 12301
mp 567 11483 12302
intro 12303
+ 6563 17
* 741 12305
+ 112 12306
= 12307 1
* 5 112
* 1 12309
* 1 3629
* 112 112
* 17 12312
* 1 12313
+ 17 3629
+ 5 12315
+ 12314 12316
+ 12311 12317
+ 12310 12318
+ 64 12319
* 5 12305
+ 12321 112
* 12322 636
+ 12323 17
= 1 12324
= 12324 1
+ 12314 12315
+ 12311 12327
+ 12310 12328
+ 64 12329
+ 12330 5
* 17 127
* 5 12332
* 5 3946
* 127 127
* 112 12335
* 5 12336
+ 112 3946
+ 12337 12338
+ 12334 12339
+ 12333 12340
+ 3625 12341
+ 12342 17
= 12343 1
+ 12329 5
+ 64 12345
+ 12341 17
+ 3625 12347
+ 3625 1
= 12348 12349
= 12347 1
+ 12328 5
+ 12310 12352
+ 12340 17
+ 12333 12354
+ 12333 1
= 12355 12356
= 12354 1
+ 12327 5
+ 12311 12359
+ 12339 17
+ 12334 12361
+ 12334 1
= 12362 12363
= 12361 1
+ 12315 5
+ 12314 12366
+ 12338 17
+ 12337 12368
+ 12337 1
= 12369 12370
= 12368 1
+ 5 3629
+ 17 12373
+ 112 25
+ 17 113
= 12375 12376
all 12107
spec 34 17 2429
spec 12378 5 12379
spec 12377 3629 12380
+ 3629 5
+ 17 12382
+ 3946 17
+ 112 12384
= 12385 113
+ 3946 1
+ 1 3946
= 12387 12388
spec 15 3629 2429
spec 12389 5 12390
refl 12383
law 12392
subst 12386 12382 12373 12391 12393
+ 12338 1
+ 112 12387
= 12395 12396
+ 4015 1
= 12398 12105
all 12399
spec 23 17 2429
spec 12400 3629 12401
spec 12397 5 12402
subst 12372 12383 12374 12394 12403
subst 12372 12374 12316 12381 12404
refl 12367
law 12406
subst 12371 12366 12316 12405 12407
+ 12339 1
+ 12337 12395
= 12409 12410
* 446 446
* 127 12412
* 17 12413
+ 12414 5
+ 12415 1
+ 12414 8
= 12416 12417
all 12418
spec 23 12314 2429
spec 12419 12315 12420
spec 12411 5 12421
subst 12365 12367 12317 12408 12422
refl 12360
law 12424
subst 12364 12359 12317 12423 12425
+ 12340 1
+ 12334 12409
= 12427 12428
* 17 3295
+ 12430 5
+ 12431 1
+ 12430 8
= 12432 12433
all 12434
spec 23 12311 2429
spec 12435 12327 12436
spec 12429 5 12437
subst 12358 12360 12318 12426 12438
refl 12353
law 12440
subst 12357 12352 12318 12439 12441
+ 12341 1
+ 12333 12427
= 12443 12444
* 112 446
* 17 12446
+ 12447 5
+ 12448 1
+ 12447 8
= 12449 12450
all 12451
spec 23 12310 2429
spec 12452 12328 12453
spec 12445 5 12454
subst 12351 12353 12319 12442 12455
refl 12346
law 12457
subst 12350 12345 12319 12456 12458
+ 12342 1
+ 3625 12443
= 12460 12461
+ 12382 1
+ 3629 8
= 12463 12464
all 12465
spec 23 64 2429
spec 12466 12329 12467
spec 12462 5 12468
subst 12344 12346 12320 12459 12469
= 12324 42
= 12323 1
+ 12311 17
+ 64 12473
* 12474 1762
+ 12334 112
+ 3625 12476
* 12477 1933
= 12478 1
+ 64 12310
+ 12480 12328
+ 3625 12333
+ 12482 1
+ 3625 12356
= 12483 12484
spec 12466 12310 12467
spec 12485 12328 12486
* 64 1762
* 12473 1762
+ 12488 12489
* 3625 1933
* 12476 1933
+ 12491 12492
= 12493 1
+ 12480 12489
+ 12482 12492
= 12496 12483
= 12492 1
+ 12311 12314
+ 12499 12315
+ 12334 12337
+ 12501 1
+ 12334 12370
= 12502 12503
spec 12435 12314 12436
spec 12504 12315 12505
* 12311 1762
* 17 1762
+ 12507 12508
* 12334 1933
* 112 1933
+ 12510 12511
= 12512 1
+ 12499 12508
+ 12501 12511
= 12515 12502
= 12511 1
+ 11698 3629
* 112 51
+ 12519 3946
= 12520 12388
spec 53 17 2429
refl 12518
law 12523
subst 12521 11698 17 12522 12524
* 112 313
+ 12519 335
= 12526 12527
* 127 8
+ 3662 4017
= 12529 12530
all 12531
spec 74 17 2429
spec 12532 51 12533
spec 12528 112 12534
subst 12517 12518 12315 12525 12535
refl 12514
law 12537
subst 12516 12508 12315 12536 12538
+ 1 12511
= 12512 12540
= 12510 1
* 12311 51
* 12311 112
+ 12543 12544
* 12334 51
* 12334 127
+ 12546 12547
= 12548 1
+ 12311 12544
+ 12334 12547
= 12551 12363
= 12547 1
* 3629 112
* 1 12554
* 3946 127
* 5 12556
= 12557 59
* 112 4017
= 3949 12559
spec 3666 112 3667
spec 12560 112 12561
refl 12555
law 12563
subst 12558 12554 12313 12562 12564
* 12334 1
* 5 3949
= 12566 12567
spec 85 3629 12183
spec 12568 112 12569
subst 12553 12555 12314 12565 12570
refl 12550
law 12572
subst 12552 12544 12314 12571 12573
+ 1 12547
= 12548 12575
spec 53 12311 2429
refl 12545
law 12578
subst 12576 12543 12311 12577 12579
subst 12549 12550 12499 12574 12580
* 12334 313
+ 12546 12566
= 12582 12583
* 12430 8
* 12430 5
* 12430 1
+ 12586 12587
= 12585 12588
all 12589
spec 74 12311 2429
spec 12590 51 12591
spec 12584 112 12592
subst 12542 12545 12499 12581 12593
refl 12509
law 12595
subst 12541 12507 12499 12594 12596
subst 12513 12514 12500 12539 12597
* 12476 1
+ 12566 335
= 12599 12600
* 12431 1
+ 12587 59
= 12602 12603
all 12604
spec 80 12311 2429
spec 12605 17 12606
spec 12601 1762 12607
subst 12498 12509 12500 12598 12608
subst 12498 12500 12328 12506 12609
refl 12495
law 12611
subst 12497 12489 12328 12610 12612
+ 1 12492
= 12493 12614
= 12491 1
* 64 51
* 64 112
+ 12617 12618
* 3625 51
* 3625 127
+ 12620 12621
= 12622 1
+ 64 12618
+ 3625 12621
= 12625 12349
* 3625 1
* 5 70
= 12627 12628
spec 85 5 12183
spec 12629 112 12630
refl 12624
law 12632
subst 12626 12618 12310 12631 12633
+ 1 12621
= 12622 12635
spec 53 64 2429
refl 12619
law 12638
subst 12636 12617 64 12637 12639
subst 12623 12624 12480 12634 12640
* 3625 313
+ 12620 12627
= 12642 12643
* 3629 8
* 3629 5
+ 12646 3934
= 12645 12647
all 12648
spec 74 64 2429
spec 12649 51 12650
spec 12644 112 12651
subst 12616 12619 12480 12641 12652
refl 12490
law 12654
subst 12615 12488 12480 12653 12655
subst 12494 12495 12481 12613 12656
* 12477 1
+ 12627 12599
= 12658 12659
* 12382 1
+ 3934 59
= 12661 12662
all 12663
spec 80 64 2429
spec 12664 12473 12665
spec 12660 1762 12666
subst 12479 12490 12481 12657 12667
subst 12479 12481 12330 12487 12668
* 12474 380
* 12477 636
= 12671 12658
refl 12670
law 12673
subst 12672 380 1762 2565 12674
= 12323 3014
= 12322 1
+ 64 12311
+ 12678 17
+ 3625 12334
+ 12680 1
+ 3625 12363
= 12681 12682
spec 12466 12311 12467
spec 12683 17 12684
= 12322 3207
= 12321 1
* 1 12373
* 5 25
+ 3625 59
= 12689 12690
spec 73 5 11749
spec 12691 3629 12692
= 12321 59
= 12305 1
= 12305 42
= 4017 12178
spec 66 112 2429
spec 12697 17 12698
refl 523
law 12700
subst 12696 430 3629 12699 12701
subst 12695 12382 12373 12391 12702
refl 526
law 12704
subst 12694 523 12373 12703 12705
subst 12687 12688 12678 12693 12706
refl 527
law 12708
subst 12686 526 12678 12707 12709
subst 12677 12679 12474 12685 12710
refl 528
law 12712
subst 12676 527 12474 12711 12713
subst 12472 12670 12475 12675 12714
subst 12472 12475 12330 12669 12715
refl 529
law 12717
subst 12471 528 12330 12716 12718
subst 12326 12331 12320 12470 12719
subst 12325 529 12320 12720 12718
+ 12314 12373
+ 12311 12722
+ 12310 12723
+ 64 12724
+ 17 12725
+ 17 3946
+ 12337 12727
+ 12334 12728
+ 12333 12729
+ 3625 12730
+ 112 12731
= 12732 1
+ 17 12724
+ 64 12734
+ 112 12730
+ 3625 12736
= 12737 12349
= 12736 1
+ 17 12723
+ 12310 12740
+ 112 12729
+ 12333 12742
= 12743 12356
= 12742 1
+ 17 12722
+ 12311 12746
+ 112 12728
+ 12334 12748
= 12749 12363
= 12748 1
+ 12314 12374
+ 112 12727
+ 12337 12753
= 12754 12370
refl 12752
law 12756
subst 12755 12374 12316 12381 12757
+ 112 12370
+ 12337 113
= 12759 12760
spec 12378 12314 12379
spec 12761 12373 12762
subst 12751 12752 12317 12758 12763
refl 12747
law 12765
subst 12750 12746 12317 12764 12766
+ 112 12363
+ 12334 113
= 12768 12769
spec 12378 12311 12379
spec 12770 12722 12771
subst 12745 12747 12318 12767 12772
refl 12741
law 12774
subst 12744 12740 12318 12773 12775
+ 112 12356
+ 12333 113
= 12777 12778
spec 12378 12310 12379
spec 12779 12723 12780
subst 12739 12741 12319 12776 12781
refl 12735
law 12783
subst 12738 12734 12319 12782 12784
+ 112 12349
+ 3625 113
= 12786 12787
spec 12378 64 12379
spec 12788 12724 12789
subst 12733 12735 12320 12785 12790
= 12307 113
= 12306 1
+ 1 3734
+ 51 12794
* 12795 12373
* 5 127
+ 5 12797
+ 51 12798
* 12799 12727
= 12800 1
+ 12310 12499
+ 64 12802
+ 12373 12803
+ 12333 12501
+ 3625 12805
+ 12727 12806
= 12807 1
+ 12314 3629
+ 12311 12809
+ 12310 12810
+ 64 12811
+ 5 12812
+ 12337 3946
+ 12334 12814
+ 12333 12815
+ 3625 12816
+ 17 12817
= 12818 1
+ 5 12811
+ 64 12820
+ 17 12816
+ 3625 12822
= 12823 12349
= 12822 1
+ 5 12810
+ 12310 12826
+ 17 12815
+ 12333 12828
= 12829 12356
= 12828 1
+ 5 12809
+ 12311 12832
+ 17 12814
+ 12334 12834
= 12835 12363
+ 17 12370
+ 12337 25
= 12837 12838
spec 11941 12314 11942
spec 12839 3629 12840
refl 12833
law 12842
subst 12836 12832 12722 12841 12843
+ 17 12363
+ 12334 25
= 12845 12846
spec 11941 12311 11942
spec 12847 12809 12848
subst 12831 12833 12723 12844 12849
refl 12827
law 12851
subst 12830 12826 12723 12850 12852
+ 17 12356
+ 12333 25
= 12854 12855
spec 11941 12310 11942
spec 12856 12810 12857
subst 12825 12827 12724 12853 12858
refl 12821
law 12860
subst 12824 12820 12724 12859 12861
+ 17 12349
+ 3625 25
= 12863 12864
spec 11941 64 11942
spec 12865 12811 12866
subst 12819 12821 12725 12862 12867
+ 3629 12803
+ 5 12869
+ 3946 12806
+ 17 12871
= 12872 25
= 12871 1
+ 3629 12802
+ 64 12875
+ 3946 12805
+ 3625 12877
= 12878 12349
= 12877 1
+ 3629 12499
+ 12310 12881
+ 3946 12501
+ 12333 12883
= 12884 12356
= 12883 1
+ 3629 12314
+ 12311 12887
+ 3946 12337
+ 12334 12889
= 12890 12363
spec 12389 12314 12390
refl 12888
law 12893
subst 12891 12887 12809 12892 12894
+ 3946 12363
+ 12334 12387
= 12896 12897
+ 3295 8
+ 3295 1
+ 5 12900
= 12899 12901
all 12902
spec 34 3629 2429
spec 12903 12311 12904
spec 12898 12314 12905
subst 12886 12888 12810 12895 12906
refl 12882
law 12908
subst 12885 12881 12810 12907 12909
+ 3946 12356
+ 12333 12387
= 12911 12912
spec 12903 12310 12904
spec 12913 12499 12914
subst 12880 12882 12811 12910 12915
refl 12876
law 12917
subst 12879 12875 12811 12916 12918
+ 3946 12349
+ 3625 12387
= 12920 12921
spec 12903 64 12904
spec 12922 12802 12923
subst 12874 12876 12812 12919 12924
refl 12870
law 12926
subst 12873 12869 12812 12925 12927
+ 12727 1
+ 17 12387
= 12929 12930
spec 11602 3629 11603
spec 12931 12803 12932
subst 12808 12870 12813 12928 12933
subst 12808 12813 12725 12868 12934
* 51 12373
* 12794 12373
+ 12936 12937
* 51 12727
* 12798 12727
+ 12939 12940
= 12941 1
+ 12373 12937
+ 12727 12940
= 12944 12929
= 12940 1
+ 12310 12314
+ 12678 12947
+ 12333 12337
+ 12680 12949
= 12950 1
+ 12311 12947
+ 64 12952
+ 12334 12949
+ 3625 12954
= 12955 12349
+ 12334 12356
+ 12333 12363
= 12957 12958
+ 12430 1
+ 5 12960
= 12433 12961
all 12962
spec 34 12311 2429
spec 12963 12310 12964
spec 12959 12314 12965
refl 12953
law 12967
subst 12956 12952 12802 12966 12968
spec 12683 12947 12684
subst 12951 12953 12803 12969 12970
* 3734 12373
+ 12688 12972
* 5 12727
* 12797 12727
+ 12974 12975
= 12976 1
+ 12678 12972
+ 12680 12975
= 12979 12681
= 12975 1
* 3734 5
* 3734 3629
+ 12982 12983
* 12797 17
* 12797 3946
+ 12985 12986
= 12987 1
+ 12310 12983
+ 12333 12986
= 12990 12356
= 12986 1
* 112 3629
* 1 12993
* 127 3946
* 5 12995
= 12996 59
= 12995 1
* 430 112
* 6563 127
= 13000 12178
refl 12999
law 13002
subst 13001 430 3629 12699 13003
= 1 13000
* 6563 1
* 127 335
= 13006 13007
all 12197
spec 86 112 2429
spec 13009 17 13010
spec 13008 112 13011
subst 13005 12999 12993 13012 13003
subst 12998 12999 12554 13004 13013
subst 12998 12554 12313 12562 13014
refl 12994
law 13016
subst 12997 12993 12313 13015 13017
* 12797 1
* 5 4017
= 13019 13020
spec 85 112 12183
spec 13021 3629 13022
subst 12992 12994 12314 13018 13023
refl 12989
law 13025
subst 12991 12983 12314 13024 13026
+ 1 12986
= 12987 13028
= 12985 1
* 1 148
* 5 146
= 13032 59
spec 12697 5 12698
refl 13031
law 13035
subst 13033 148 12309 13034 13036
spec 13021 5 13022
subst 13030 13031 12310 13037 13038
refl 12984
law 13040
subst 13029 12982 12310 13039 13041
subst 12988 12989 12947 13027 13042
* 12797 25
+ 12985 13019
= 13044 13045
* 3615 8
* 3615 5
* 3615 1
+ 13048 13049
= 13047 13050
all 13051
spec 74 3734 2429
spec 13052 5 13053
spec 13046 3629 13054
subst 12981 12984 12947 13043 13055
refl 12978
law 13057
subst 12980 12972 12947 13056 13058
+ 1 12975
= 12976 13060
refl 12973
law 13062
subst 13061 12688 12678 12693 13063
subst 12977 12978 12948 13059 13064
* 12798 1
+ 59 13019
= 13066 13067
spec 79 3734 11775
spec 13068 12373 13069
subst 12946 12973 12948 13065 13070
subst 12946 12948 12803 12971 13071
refl 12943
law 13073
subst 12945 12937 12803 13072 13074
+ 1 12940
= 12941 13076
= 12939 1
* 51 3629
+ 244 13079
* 51 3946
+ 4030 13081
= 13082 1
+ 5 13079
+ 17 13081
= 13085 25
spec 56 3629 2429
refl 13084
law 13088
subst 13086 13079 3629 13087 13089
+ 1 13081
= 13082 13091
spec 56 5 2429
refl 13080
law 13094
subst 13092 244 5 13093 13095
subst 13083 13084 12373 13090 13096
* 51 25
+ 4030 55
= 13098 13099
* 51 8
+ 244 55
= 13101 13102
all 13103
spec 74 51 2429
spec 13104 5 13105
spec 13100 3629 13106
subst 13078 13080 12373 13097 13107
refl 12938
law 13109
subst 13077 12936 12373 13108 13110
subst 12942 12943 12804 13075 13111
* 12799 1
+ 55 13066
= 13113 13114
spec 4054 12794 4055
spec 13115 12373 13116
subst 12801 12938 12804 13112 13117
subst 12801 12804 12725 12935 13118
* 12795 523
* 12799 12305
= 13121 13113
refl 13120
law 13123
subst 13122 523 12373 12703 13124
* 1 12305
= 12306 13126
= 741 1
+ 12794 51
+ 12798 51
= 13130 1
+ 51 3734
+ 1 13132
+ 5 313
= 13134 5108
spec 34 1 2429
spec 33 51 13136
spec 13135 3734 13137
+ 3734 51
+ 1 13139
+ 12797 51
+ 5 13141
= 13142 8
+ 12797 1
+ 1 12797
= 13144 13145
spec 15 3734 2429
spec 13146 51 13147
refl 13140
law 13149
subst 13143 13139 13132 13148 13150
+ 12798 1
+ 5 13144
= 13152 13153
spec 22 3734 11644
spec 13154 51 13155
subst 13131 13140 13133 13151 13156
subst 13131 13133 12795 13138 13157
s 12794
= 1 13130
+ 12794 0
s 13161
+ 12798 0
s 13163
= 13164 193
add0 12794
law 13166
refl 13162
law 13168
subst 13165 13161 12794 13167 13169
addS 12794 0
law 13171
subst 13131 13162 13159 13170 13172
refl 13129
law 13174
subst 13160 13129 13159 13173 13175
= 741 193
= 643 1
* 1762 1
* 1933 5
= 13180 1
+ 55 335
+ 244 3662
= 13183 1
+ 1 335
+ 5 3662
= 13186 8
spec 12697 1 12698
refl 13185
law 13189
subst 13187 335 3734 13188 13190
+ 1 3662
= 13183 13192
refl 13182
law 13194
subst 13193 55 1 12240 13195
subst 13184 13185 12794 13191 13196
* 1933 1
+ 55 4017
= 13198 13199
spec 4054 112 4055
spec 13200 1 13201
subst 13181 13182 12794 13197 13202
= 643 64
refl 385
law 13205
subst 13204 380 1762 2565 13206
subst 13178 13179 12794 13203 13207
refl 522
law 13209
subst 13177 385 12794 13208 13210
subst 13128 13159 13129 13176 13211
subst 13128 13129 12795 13158 13212
refl 524
law 13214
subst 13127 522 12795 13213 13215
subst 12793 13120 12796 13125 13216
subst 12793 12796 12725 13119 13217
refl 525
law 13219
subst 12792 524 12725 13218 13220
subst 12308 12726 12320 12791 13221
subst 12308 12320 529 12721 13222
gen 13223
gen 13224
gen 13225
gen 13226
mp 534 12304 13227
intro 13228
imp 501 11070
all 13230
imp 13231 89
all 13232
imp 13233 89
imp 204 13234
all 13235
spec 13235 1 2429
spec 92 1 2429
mp 92 13237 13238
intro 13239
imp 384 11070
all 13241
imp 13242 89
all 13243
imp 13244 89
imp 234 13245
imp 13235 13246
all 13247
= 7 0
imp 13249 89
all 13250
imp 13251 89
imp 13252 512
all 13253
imp 13254 89
all 13255
imp 13256 89
imp 97 13257
ind 13235
* 6 112
s 13260
* 13261 1
* 264 0
s 13263
= 13262 13264
imp 13265 89
all 13266
imp 13267 89
imp 13252 13268
all 13269
spec 13255 0 2429
spec 181 1 2429
imp 97 186
imp 262 13273
imp 108 7574
imp 1267 13275
all 13276
spec 125 193 2429
spec 13277 0 13278
spec 13274 1 13279
mp 13252 13280 2429
spec 97 1 2429
mp 97 13281 13282
mp 180 13272 13283
intro 13284
dne 13285
intro 13286
gen 13287
mp 13270 13271 13288
intro 13289
intro 13290
mp 13258 13259 13291
spec 10301 5 10302
mp 102 13293 10304
mp 234 13294 2429
mp 204 2429 13295
= 7 636
imp 13297 89
all 13298
imp 13299 89
* 9793 17
s 13301
= 11080 13302
imp 13303 89
all 13304
imp 13305 89
imp 13300 13306
all 13307
imp 13308 89
all 13309
imp 13310 89
* 462 5
= 13312 11283
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
all 13317
= 113 112
imp 13319 89
all 13320
imp 13321 89
* 592 5
= 13323 11294
imp 13324 89
all 13325
imp 13326 89
imp 13327 89
all 13328
imp 13329 89
imp 11061 13330
imp 11231 13331
imp 9791 13332
imp 1659 13333
imp 9344 9837
imp 326 13335
all 13336
* 760 5
s 11319
= 13338 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 234 13346
imp 1967 13347
imp 13337 13348
imp 1777 13349
all 13350
= 59 765
imp 13352 89
all 13353
imp 13354 89
imp 445 13355
imp 326 13356
all 13357
* 793 5
* 9048 1
s 13360
= 13359 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
all 13366
imp 13367 89
imp 234 13368
imp 457 13369
imp 13358 13370
imp 1948 13371
all 13372
all 13373
spec 478 112 2429
spec 13374 17 13375
spec 13351 17 13376
spec 13334 5 13377
mp 441 13378 2429
mp 453 13379 2429
spec 92 17 2429
mp 13322 13380 13381
mp 815 13382 2429
= 7 638
imp 13384 89
all 13385
imp 13386 89
* 11423 17
s 13388
= 11451 13389
imp 13390 89
all 13391
imp 13392 89
imp 13387 13393
all 13394
imp 13395 89
all 13396
imp 13397 89
= 7 848
imp 13399 89
all 13400
imp 13401 89
* 10054 1
* 10085 17
s 13404
= 13403 13405
imp 13406 89
all 13407
imp 13408 89
imp 13402 13409
all 13410
imp 13411 89
all 13412
imp 13413 89
* 127 13389
+ 13415 17
* 11423 13416
s 13417
= 11451 13418
imp 13419 89
all 13420
imp 13421 89
imp 13387 13422
all 13423
* 17 11283
+ 13425 1
spec 13412 13426 2429
* 793 1
= 13428 5
imp 13429 89
all 13430
imp 13431 89
s 11524
* 11129 13433
* 112 13433
+ 13435 5
* 9793 13436
s 13437
= 1 13418
* 11423 1
s 13440
* 127 13441
+ 13442 1
* 11423 13443
s 13444
* 11425 13441
= 13445 13446
* 10085 1
s 13448
* 5 13449
+ 13450 1
* 10085 13451
s 13452
* 10085 5
s 13454
* 13455 13449
= 13453 13456
all 13457
spec 489 9793 2429
spec 13458 112 13459
spec 13447 5 13460
refl 13438
law 13462
subst 13439 13438 13434 13461 13463
= 1 127
imp 13465 89
* 11425 13389
= 11451 13467
imp 13468 89
all 13469
imp 13470 89
* 10085 446
s 13472
= 13428 13473
imp 13474 89
all 13475
imp 13476 89
* 13473 5
= 13428 13478
imp 13479 89
all 13480
imp 13481 89
imp 13477 13482
= 11375 17
imp 13484 89
all 13485
imp 13486 89
= 11375 69
imp 13488 89
all 13489
imp 13490 89
imp 13487 13491
all 13492
* 193 590
s 13494
spec 346 13495 2429
spec 13493 11129 13496
spec 13483 13433 13497
= 7 446
imp 13499 89
all 13500
imp 13501 89
= 13403 13473
imp 13503 89
all 13504
imp 13505 89
imp 3390 13506
spec 13507 1 2429
spec 210 1 2429
spec 209 127 13509
spec 349 1 2429
spec 348 127 13511
mp 13387 13512 2429
mp 3443 13510 13513
mp 13466 13514 2429
mp 13502 13508 13515
mp 11455 13498 13516
mp 13471 2429 13517
intro 13518
* 10085 112
s 13520
* 13473 13521
= 13403 13522
imp 13523 89
all 13524
imp 13525 89
subst 6443 1 127 2429 6494
* 848 765
s 13528
* 13529 1
= 13530 5
imp 13531 89
all 13532
imp 13533 89
* 13433 11129
= 1 13467
* 11425 1
* 1 11425
= 13537 13538
spec 66 11129 2429
spec 13539 13433 13540
refl 13434
law 13542
subst 13536 13434 13535 13541 13543
* 9018 1
= 13545 13389
imp 13546 89
all 13547
imp 13548 89
= 13530 13521
imp 13550 89
all 13551
imp 13552 89
* 13521 5
= 13530 13554
imp 13555 89
all 13556
imp 13557 89
imp 13553 13558
* 1022 798
s 13560
* 13561 1
= 13562 17
imp 13563 89
all 13564
imp 13565 89
= 13562 69
imp 13567 89
all 13568
imp 13569 89
imp 13566 13570
all 13571
spec 346 8989 2429
spec 13572 13433 13573
spec 13559 11129 13574
* 8989 17
= 13576 13433
spec 13547 17 2429
mp 13577 13578 2429
intro 13579
mp 13549 13575 13580
subst 13534 13535 13434 13544 13581
subst 13526 127 1 13527 13582
mp 13471 2429 13583
intro 13584
mp 13466 13519 13585
intro 13586
dne 13587
subst 13432 13434 13438 13464 13588
intro 13589
gen 13590
mp 13424 13427 13591
intro 13592
mp 13414 2429 13593
intro 13594
gen 13595
mp 13315 2429 13596
intro 13597
dne 13598
mp 13398 2429 13599
intro 13600
gen 13601
mp 13318 13383 13602
intro 13603
dne 13604
mp 13311 2429 13605
intro 13606
gen 13607
mp 13233 13296 13608
intro 13609
dne 13610
intro 13611
intro 13612
gen 13613
mp 13248 13292 13614
mp 13236 13240 13615
intro 13616
intro 13617
gen 13618
gen 13619
mp 521 13229 13620
intro 13621
s 148
* 17 13623
+ 13624 5
* 112 13625
s 13626
= 13627 1
* 17 17
* 5 13629
* 1 13630
+ 2485 3625
+ 13631 13632
+ 51 13633
s 430
* 13635 13623
= 1 13636
= 13636 1
+ 51 3625
+ 51 2485
* 13639 13640
+ 51 3629
+ 51 12309
* 13642 13643
= 13644 1
+ 13631 3625
+ 13640 13646
* 5 12313
+ 13648 3629
+ 13643 13649
= 13650 1
+ 2485 13646
+ 51 13652
+ 12309 13649
+ 51 13654
= 13655 313
+ 13648 1
+ 12309 13657
+ 12309 1
+ 13648 13659
= 13658 13660
+ 12332 8
+ 12332 1
+ 5 13663
= 13662 13664
all 13665
spec 34 2485 2429
spec 13666 13631 13667
spec 13661 3625 13668
refl 13653
law 13670
subst 13656 13652 13633 13669 13671
+ 13643 1
+ 51 13659
= 13673 13674
spec 5110 2485 5111
spec 13675 13646 13676
subst 13651 13653 13634 13672 13677
* 51 13640
* 3625 13640
+ 13679 13680
* 51 13643
* 3629 13643
+ 13682 13683
= 13684 1
+ 13640 13680
+ 13643 13683
= 13687 13673
= 13683 1
+ 3625 13631
+ 1 3629
= 3971 13691
spec 15 3625 2429
spec 13692 13631 13693
* 3625 2485
+ 12620 13695
* 3629 51
* 3629 12309
+ 13697 13698
= 13699 1
+ 3625 13695
+ 3629 13698
= 13702 3971
= 13698 1
* 1 13629
* 5 13705
* 5 12312
* 17 13707
= 13708 1
* 64 13629
spec 12629 13629 12630
* 59 13629
* 69 12312
* 1 12312
= 13713 13714
= 70 2485
spec 66 5 2429
spec 13716 1 13717
refl 13712
law 13719
subst 13715 59 64 13718 13720
= 1 13713
spec 2596 1 2597
spec 84 13629 13723
subst 13722 13712 13706 13724 13720
subst 13709 13712 13710 13721 13725
subst 13709 13710 13631 13711 13726
* 17 2485
* 5 13728
* 112 12309
* 17 13730
= 13731 70
= 13730 1
* 2485 17
* 12309 1
* 5 335
= 13735 13736
spec 85 17 12183
spec 13737 17 13738
* 70 17
* 148 112
= 13741 3734
spec 3811 1 3812
refl 13740
law 13744
subst 13742 70 2485 13743 13745
= 1 13741
spec 3666 1 3667
spec 2595 17 13748
subst 13747 13740 13728 13749 13745
subst 13733 13740 13734 13746 13750
subst 13733 13734 13705 13739 13751
refl 13729
law 13753
subst 13732 13728 13705 13752 13754
spec 3936 2485 3937
subst 13704 13729 13706 13755 13756
subst 13704 13706 13631 13727 13757
refl 13701
law 13759
subst 13703 13695 13631 13758 13760
+ 1 13698
= 13699 13762
spec 53 3625 2429
refl 13696
law 13765
subst 13763 12620 3625 13764 13766
subst 13700 13701 13690 13761 13767
* 3629 313
+ 13697 3934
= 13769 13770
* 3946 8
* 3946 5
+ 13773 3949
= 13772 13774
all 13775
spec 74 3625 2429
spec 13776 51 13777
spec 13771 2485 13778
subst 13689 13696 13690 13768 13779
subst 13689 13690 13646 13694 13780
refl 13686
law 13782
subst 13688 13680 13646 13781 13783
+ 1 13683
= 13684 13785
= 13682 1
* 51 51
* 51 2485
+ 13788 13789
* 51 12309
+ 13788 13791
= 13792 1
+ 51 13789
+ 51 13791
= 13795 313
spec 56 2485 2429
refl 13794
law 13798
subst 13796 13789 2485 13797 13799
+ 1 13791
= 13792 13801
spec 56 51 2429
refl 13790
law 13804
subst 13802 13788 51 13803 13805
subst 13793 13794 13640 13800 13806
* 51 313
+ 13788 55
= 13808 13809
spec 13104 51 13105
spec 13810 2485 13811
subst 13787 13790 13640 13807 13812
refl 13681
law 13814
subst 13786 13679 13640 13813 13815
subst 13685 13686 13647 13784 13816
* 13642 1
+ 55 3934
= 13818 13819
spec 4054 3625 4055
spec 13820 13640 13821
subst 13645 13681 13647 13817 13822
subst 13645 13647 13634 13678 13823
* 13639 480
* 13642 13623
= 13826 13818
= 13623 1
+ 2485 51
+ 1 12309
= 13659 13830
spec 15 2485 2429
spec 13831 51 13832
s 2485
+ 12309 51
= 1 13835
= 13835 1
+ 2485 0
s 13838
+ 12309 0
s 13840
= 13841 193
add0 2485
law 13843
refl 13839
law 13845
subst 13842 13838 2485 13844 13846
addS 2485 0
law 13848
subst 13837 13839 13834 13847 13849
refl 13829
law 13851
subst 13836 13829 13834 13850 13852
= 13623 193
refl 480
law 13855
subst 13854 70 2485 13743 13856
subst 13828 13834 13829 13853 13857
subst 13828 13829 13640 13833 13858
refl 13825
law 13860
subst 13827 480 13640 13859 13861
* 1 13623
= 13636 13863
= 13635 1
+ 3625 51
spec 13692 51 13693
s 3625
+ 3629 51
= 1 13869
= 13869 1
+ 3625 0
s 13872
+ 3629 0
s 13874
= 13875 193
add0 3625
law 13877
refl 13873
law 13879
subst 13876 13872 3625 13878 13880
addS 3625 0
law 13882
subst 13871 13873 13868 13881 13883
refl 13866
law 13885
subst 13870 13866 13868 13884 13886
= 13635 193
refl 485
law 13889
subst 13888 69 3625 3813 13890
subst 13865 13868 13866 13887 13891
subst 13865 13866 13639 13867 13892
refl 486
law 13894
subst 13864 485 13639 13893 13895
subst 13638 13825 13641 13862 13896
subst 13638 13641 13634 13824 13897
subst 13637 486 13634 13898 13895
+ 13633 51
+ 12309 3629
+ 13648 13901
+ 13902 51
= 13903 1
+ 51 13632
+ 13631 13905
+ 13648 313
+ 51 13657
= 13907 13908
* 17 12336
+ 13910 8
+ 13910 1
+ 5 13912
= 13911 13913
all 13914
spec 34 13631 2429
spec 13915 51 13916
spec 13909 13632 13917
+ 13632 51
+ 13631 13919
+ 13901 51
+ 13648 13921
= 13922 13657
= 13921 1
+ 2485 13639
+ 12309 313
= 13926 13674
spec 13666 51 13667
spec 13927 3625 13928
+ 2485 13866
+ 12309 13869
= 13931 13659
refl 13930
law 13933
subst 13932 13866 13639 13867 13934
+ 13901 1
+ 12309 3971
= 13936 13937
+ 12332 5
+ 13939 1
= 13940 13662
all 13941
spec 23 2485 2429
spec 13942 3625 13943
spec 13938 51 13944
subst 13924 13930 13925 13935 13945
subst 13924 13925 13905 13929 13946
refl 13920
law 13948
subst 13923 13919 13905 13947 13949
+ 13902 1
+ 13648 13936
= 13951 13952
+ 13910 5
+ 13954 1
= 13955 13911
all 13956
spec 23 13631 2429
spec 13957 13632 13958
spec 13953 51 13959
subst 13904 13920 13906 13950 13960
subst 13904 13906 13634 13918 13961
s 13633
= 1 13903
+ 13633 0
s 13965
+ 13902 0
s 13967
= 13968 193
add0 13633
law 13970
refl 13966
law 13972
subst 13969 13965 13633 13971 13973
addS 13633 0
law 13975
subst 13904 13966 13963 13974 13976
refl 13900
law 13978
subst 13964 13900 13963 13977 13979
= 13627 193
= 13626 1
* 1 3625
+ 13983 5
+ 1 13984
* 17 13985
* 5 3629
+ 13987 17
+ 5 13988
* 112 13989
= 13990 1
* 17 13984
+ 70 13992
* 112 13988
+ 148 13994
= 13995 1
+ 2485 13992
+ 12309 13994
= 13998 13659
= 13994 1
* 17 13983
+ 14001 69
* 112 13987
+ 14003 430
= 14004 1
+ 13631 69
+ 13648 430
= 14007 13657
refl 14006
law 14009
subst 14008 69 3625 3813 14010
+ 1 430
= 14004 14012
= 14003 1
* 17 3625
* 1 14015
* 5 12993
= 14017 59
= 12993 1
* 3625 17
spec 3936 17 3937
* 69 17
= 12999 3734
refl 14022
law 14024
subst 14023 69 3625 3813 14025
= 1 12999
spec 3988 17 3989
subst 14027 14022 14015 14028 14025
subst 14019 14022 14020 14026 14029
subst 14019 14020 13630 14021 14030
refl 14016
law 14032
subst 14018 14015 13630 14031 14033
* 2485 3625
spec 13737 3625 13738
* 70 3625
* 148 3629
= 14038 12311
refl 14037
law 14040
subst 14039 70 2485 13743 14041
= 1 14038
spec 2595 3625 13748
subst 14043 14037 14001 14044 14041
subst 14014 14037 14035 14042 14045
subst 14014 14035 14016 14036 14046
subst 14014 14016 13631 14034 14047
refl 14002
law 14049
subst 14013 14001 13631 14048 14050
subst 14005 14006 13646 14011 14051
+ 13987 1
* 112 14053
+ 14003 335
= 14054 14055
spec 12532 13983 12533
spec 14056 5 14057
subst 14000 14002 13646 14052 14058
refl 13997
law 14060
subst 13999 13992 13646 14059 14061
+ 1 13994
= 13995 14063
refl 13993
law 14065
subst 14064 70 2485 13743 14066
subst 13996 13997 13652 14062 14067
spec 12532 1 12533
spec 11711 13984 14069
subst 13991 13993 13652 14068 14070
subst 13991 13652 13633 13669 14071
= 13626 335
= 13625 1
+ 13984 1
+ 13988 5
= 14076 1
+ 13983 13
+ 13987 8
+ 5 14053
= 14079 14080
* 17 3946
+ 14082 8
+ 14082 1
+ 5 14084
= 14083 14085
all 14086
spec 34 13983 2429
spec 14087 1 14088
spec 14081 5 14089
+ 13983 8
+ 13987 18
= 14092 14053
refl 14091
law 14094
subst 14093 8 13 11899 14095
+ 13988 1
+ 13987 25
= 14097 14098
+ 14082 5
+ 14100 1
= 14101 14083
all 14102
spec 23 13983 2429
spec 14103 5 14104
spec 14099 1 14105
subst 14077 14091 14078 14096 14106
subst 14077 14078 13985 14090 14107
= 13625 13
= 13624 1
* 5 13640
* 17 13643
= 14112 1
+ 5 13983
spec 11039 13983 11040
* 5 2485
+ 11695 14116
* 17 12309
+ 11698 14118
= 14119 1
+ 5 14116
+ 17 14118
= 14122 25
= 14118 1
* 64 17
spec 12629 17 12630
* 59 17
* 69 112
= 14128 3734
refl 14127
law 14130
subst 14129 59 64 13718 14131
= 1 14128
spec 84 17 13723
subst 14133 14127 14116 14134 14131
subst 14124 14127 14125 14132 14135
subst 14124 14125 13983 14126 14136
refl 14121
law 14138
subst 14123 14116 13983 14137 14139
+ 1 14118
= 14119 14141
refl 14117
law 14143
subst 14142 11695 5 11721 14144
subst 14120 14121 14114 14140 14145
spec 11728 2485 11729
subst 14113 14117 14114 14146 14147
subst 14113 14114 13984 14115 14148
= 13624 70
refl 481
law 14151
subst 14150 480 13640 13859 14152
subst 14110 14111 13984 14149 14153
refl 482
law 14155
subst 14109 481 13984 14154 14156
subst 14074 14075 13985 14108 14157
refl 483
law 14159
subst 14073 482 13985 14158 14160
subst 13982 13986 13633 14072 14161
refl 484
law 14163
subst 13981 483 13633 14162 14164
subst 13628 13963 13900 13980 14165
subst 13628 13900 13634 13962 14166
subst 13628 13634 486 13899 14167
gen 14168
gen 14169
gen 14170
mp 490 13622 14171
intro 14172
* 8377 5
* 8989 1
s 14175
= 14174 14176
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
all 14181
imp 14182 89
= 58 446
imp 14184 89
all 14185
spec 9790 193 2429
spec 317 1 2429
mp 317 14187 14188
imp 710 186
imp 9641 14190
spec 13277 17 13278
spec 14191 112 14192
+ 193 5
= 14194 17
spec 499 5 2429
+ 6 17
= 14197 1
+ 51 13
+ 168 5
= 1 14200
= 14200 1
+ 1642 5
= 14203 1
+ 51 18
= 14205 313
refl 5108
law 14207
subst 14206 8 13 11899 14208
+ 1642 1
+ 51 25
= 14210 14211
spec 5110 5 5111
spec 14212 1 14213
subst 14204 5108 14199 14209 14214
= 14200 13
= 168 1
+ 5 51
spec 11039 51 11040
= 1 3206
= 3206 1
+ 5 0
s 14222
= 3214 193
add0 5
law 14225
refl 14223
law 14227
subst 14224 14222 5 14226 14228
addS 5 0
law 14230
subst 14221 14223 6 14229 14231
refl 14218
law 14233
subst 14220 14218 6 14232 14234
subst 14217 14218 1660 14219 14235
refl 7
law 14237
subst 14216 6 1660 14236 14238
subst 14202 5107 14199 14215 14239
subst 14201 7 14199 14240 14238
+ 313 5
spec 5110 1 5111
spec 5109 5 14243
= 14197 42
= 6 1
+ 1 51
spec 15 1 2429
spec 14 51 14248
= 1 14218
= 14218 1
+ 1 0
s 14252
= 14223 193
add0 1
law 14255
refl 14253
law 14257
subst 14254 14252 1 14256 14258
addS 1 0
law 14260
subst 14251 14253 193 14259 14261
refl 14247
law 14263
subst 14250 14247 193 14262 14264
subst 14246 14247 313 14249 14265
refl 14194
law 14267
subst 14245 193 313 14266 14268
subst 14198 14242 14199 14244 14269
subst 14198 14199 7 14241 14270
subst 14198 7 17 2429 14271
mp 14195 14196 14272
intro 14273
mp 501 14193 14274
mp 1311 14275 2429
mp 11061 14189 14276
* 9936 5
s 13545
= 14278 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
all 14284
imp 14285 89
* 8377 1
* 8376 8376
* 8376 14288
s 14289
= 14287 14290
imp 14291 89
all 14292
= 313 8376
imp 14294 89
all 14295
imp 14296 89
spec 428 458 2429
spec 7329 446 7330
mp 7319 14299 7332
mp 1777 14300 2429
mp 14297 14298 14301
* 638 765
s 14303
* 14304 5
s 13530
= 14305 14306
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
all 14311
imp 14312 89
* 636 9935
* 2671 14314
+ 14315 5
* 9936 14316
= 14317 14279
imp 14318 89
all 14319
imp 14320 89
* 380 8376
* 1510 14322
+ 14323 1
spec 14311 14324 2429
* 8377 14324
* 8989 14323
s 14327
= 14326 14328
spec 14319 14323 2429
= 14317 1
* 8377 14323
+ 14332 14287
* 9936 14315
+ 14334 14278
= 14335 1
+ 14332 14290
* 9935 9935
* 9935 14338
s 14339
+ 14334 14340
= 14341 1
* 591 14323
s 14343
+ 14332 14344
* 8927 14315
s 14346
+ 14334 14347
= 14348 1
+ 8377 591
* 14350 14323
s 14351
+ 9936 8927
* 14353 14315
s 14354
* 1 14315
s 14356
= 14355 14357
= 1 9018
= 9018 1
+ 380 168
* 14361 590
s 14362
+ 636 380
* 14364 597
s 14365
= 14366 1
+ 8376 591
s 14368
= 1 14353
+ 9936 1
+ 9935 1
s 14372
= 14371 14373
spec 11 8376 2429
spec 14374 591 14375
refl 14350
law 14377
subst 14370 14350 14369 14376 14378
= 14366 193
* 14364 1
+ 646 385
= 14381 14382
+ 638 5
* 14384 1
+ 7186 59
= 14385 14386
all 14387
spec 80 380 2429
spec 14388 168 14389
spec 14383 590 14390
refl 14363
law 14392
subst 14380 14362 14368 14391 14393
subst 14367 14369 14350 14379 14394
s 2583
= 9018 14396
+ 380 17
s 14398
= 1 14364
addS 380 17
law 14401
refl 14361
law 14403
subst 14400 14361 14399 14402 14404
= 638 193
+ 636 112
= 1 14407
refl 14398
law 14409
subst 14408 14398 127 2429 14410
refl 636
law 14412
subst 14406 127 14398 14411 14413
subst 11865 14399 14361 14405 14414
refl 8989
law 14416
subst 14397 636 14361 14415 14417
subst 14360 14363 14350 14395 14418
subst 14359 8989 14350 14419 14417
refl 14352
law 14421
subst 14358 14350 8989 14420 14422
+ 14332 14343
s 14424
+ 14334 14346
s 14426
= 14427 193
= 1 14354
* 14353 1
* 9936 1
* 8927 1
+ 14431 14432
= 14430 14433
+ 14304 5
* 14435 1
* 14304 1
+ 14437 59
= 14436 14438
all 14439
spec 80 8377 2429
spec 14440 591 14441
spec 14434 14323 14442
refl 14351
law 14444
subst 14429 14351 14424 14443 14445
refl 14425
law 14447
subst 14428 14424 14351 14446 14448
addS 14332 14343
law 14450
subst 14349 14425 14352 14449 14451
subst 14349 14352 14328 14423 14452
+ 14334 193
= 14341 14454
= 1 14346
= 14346 1
* 168 1510
* 590 14322
* 14458 14459
* 597 14314
* 1 14461
= 14462 14339
* 380 2671
= 1 14464
= 14464 1
* 380 278
* 636 8128
= 14468 646
refl 14467
law 14470
subst 14469 278 590 2429 14471
+ 13987 12309
+ 3625 14473
+ 5 14474
= 1 14468
= 14468 1
+ 5 3625
* 1762 14478
* 1933 12315
= 14480 1
+ 14478 14473
+ 12315 1
+ 17 3971
= 14483 14484
spec 11602 3625 11603
spec 14485 14473 14486
* 51 14478
* 112 14478
+ 14488 14489
* 51 12315
* 127 12315
+ 14491 14492
= 14493 1
+ 14478 14489
+ 12315 14492
= 14496 14483
= 14492 1
+ 12309 13987
+ 1 12332
= 13663 14500
spec 15 12309 2429
spec 14501 13987 14502
* 112 3625
+ 148 14504
* 127 3629
+ 146 14506
= 14507 1
+ 12309 14504
+ 12332 14506
= 14510 13663
= 14506 1
* 5 430
* 17 6563
= 14514 70
refl 14513
law 14516
subst 14515 430 3629 12699 14517
* 12309 17
* 12332 1
* 17 4017
= 14520 14521
spec 2596 112 2597
spec 14522 17 14523
* 148 17
* 146 112
= 14526 3734
refl 14525
law 14528
subst 14527 148 12309 13034 14529
= 1 14526
* 146 1
* 127 70
= 14532 14533
spec 13009 5 13010
spec 14534 17 14535
subst 14531 14525 14504 14536 14529
subst 14512 14525 14519 14530 14537
subst 14512 14519 14513 14524 14538
subst 14512 14513 13987 14518 14539
refl 14509
law 14541
subst 14511 14504 13987 14540 14542
+ 1 14506
= 14507 14544
refl 14505
law 14546
subst 14545 148 12309 13034 14547
subst 14508 14509 14499 14543 14548
* 127 25
+ 146 4017
= 14550 14551
* 446 8
+ 2624 1671
= 14553 14554
all 14555
spec 74 112 2429
spec 14556 5 14557
spec 14552 3625 14558
subst 14498 14505 14499 14549 14559
subst 14498 14499 14473 14503 14560
refl 14495
law 14562
subst 14497 14489 14473 14561 14563
+ 1 14492
= 14493 14565
= 14491 1
* 51 3625
+ 244 14568
+ 4030 13079
= 14570 1
+ 5 14568
+ 17 13079
= 14573 25
spec 56 3625 2429
refl 14572
law 14576
subst 14574 14568 3625 14575 14577
+ 1 13079
= 14570 14579
refl 14569
law 14581
subst 14580 244 5 13093 14582
subst 14571 14572 14478 14578 14583
spec 13100 3625 13106
subst 14567 14569 14478 14584 14585
refl 14490
law 14587
subst 14566 14488 14478 14586 14588
subst 14494 14495 14482 14564 14589
spec 13200 14478 13201
subst 14481 14490 14482 14590 14591
subst 14481 14482 14475 14487 14592
* 1762 278
* 1933 8128
= 14595 13198
= 8128 1
* 1642 5
* 1762 17
= 14599 1
+ 244 69
+ 4030 430
= 14602 1
+ 5 69
+ 17 430
= 14605 25
refl 14604
law 14607
subst 14606 69 3625 3813 14608
= 14602 14012
refl 14601
law 14611
subst 14610 244 5 13093 14612
subst 14603 14604 14478 14609 14613
= 13179 13182
spec 4054 17 4055
spec 14615 5 14616
subst 14600 14601 14478 14614 14617
= 8128 2485
refl 278
law 14620
subst 14619 168 1642 3227 14621
subst 14597 14598 14478 14618 14622
refl 14594
law 14624
subst 14596 278 14478 14623 14625
* 1 8128
= 14468 14627
subst 14628 380 1762 2565 14471
subst 14477 14594 14479 14626 14629
subst 14477 14479 14475 14593 14630
subst 14476 14467 14475 14631 14471
+ 5 12309
* 1642 14633
+ 17 12332
* 1762 14635
= 14636 1
+ 3625 13987
+ 14633 14638
+ 3629 14082
+ 14635 14640
= 14641 1
+ 12309 14638
+ 5 14643
+ 12332 14640
+ 17 14645
= 14646 25
= 14645 1
+ 3625 14499
+ 12332 14082
+ 3629 14650
= 14651 3971
refl 14649
law 14653
subst 14652 14499 14473 14503 14654
+ 12332 3971
+ 3629 13663
= 14656 14657
+ 12446 8
+ 12446 1
+ 5 14660
= 14659 14661
all 14662
spec 34 12309 2429
spec 14663 3625 14664
spec 14658 13987 14665
subst 14648 14649 14474 14655 14666
refl 14644
law 14668
subst 14647 14643 14474 14667 14669
+ 14635 1
+ 17 13663
= 14671 14672
spec 11602 12309 11603
spec 14673 14638 14674
subst 14642 14644 14475 14670 14675
* 51 14633
* 17 14633
+ 14677 14678
* 51 14635
* 112 14635
+ 14680 14681
= 14682 1
+ 14633 14678
+ 14635 14681
= 14685 14671
= 14681 1
+ 69 14118
* 112 12332
+ 430 14689
= 14690 1
+ 3625 14118
+ 3629 14689
= 14693 3971
= 14689 1
* 3625 112
spec 3936 112 3937
* 430 127
= 14698 12178
refl 14128
law 14700
subst 14699 69 3625 3813 14701
= 1 14698
spec 3988 112 3989
subst 14703 14128 14118 14704 14701
subst 14695 14128 14696 14702 14705
subst 14695 14696 13987 14697 14706
refl 14692
law 14708
subst 14694 14118 13987 14707 14709
+ 1 14689
= 14690 14711
refl 14688
law 14713
subst 14712 69 3625 3813 14714
subst 14691 14692 14638 14710 14715
* 112 25
+ 430 335
= 14717 14718
spec 12532 5 12533
spec 14719 12309 14720
subst 14687 14688 14638 14716 14721
refl 14684
law 14723
subst 14686 14678 14638 14722 14724
+ 1 14681
= 14682 14726
= 14680 1
+ 244 13791
* 51 12332
+ 4030 14730
= 14731 1
+ 5 13791
+ 17 14730
= 14734 25
spec 56 12309 2429
refl 14733
law 14737
subst 14735 13791 12309 14736 14738
+ 1 14730
= 14731 14740
refl 14729
law 14742
subst 14741 244 5 13093 14743
subst 14732 14733 14633 14739 14744
spec 13100 12309 13106
subst 14728 14729 14633 14745 14746
refl 14679
law 14748
subst 14727 14677 14633 14747 14749
subst 14683 14684 14639 14725 14750
spec 14615 14633 14616
subst 14637 14679 14639 14751 14752
subst 14637 14639 14475 14676 14753
* 1642 1510
* 1762 2671
= 14756 13179
= 2671 1
* 1762 5
* 1933 17
= 14760 1
+ 244 148
+ 4030 146
= 14763 1
+ 5 148
+ 17 146
= 14766 25
refl 14765
law 14768
subst 14767 148 12309 13034 14769
+ 1 146
= 14763 14771
refl 14762
law 14773
subst 14772 244 5 13093 14774
subst 14764 14765 14633 14770 14775
spec 13200 5 13201
subst 14761 14762 14633 14776 14777
= 2671 2485
subst 14779 380 1762 2565 3291
subst 14758 14759 14633 14778 14780
refl 14755
law 14782
subst 14757 1510 14633 14781 14783
* 1 2671
= 14464 14785
refl 14458
law 14787
subst 14786 168 1642 3227 14788
subst 14466 14755 14634 14784 14789
subst 14466 14634 14475 14754 14790
subst 14466 14475 14467 14632 14791
subst 14466 14467 8376 14472 14792
subst 14465 14458 8376 14793 14788
* 9935 1
= 14795 14339
= 1 14461
= 14461 1
* 590 380
* 14799 8376
* 597 636
* 14801 9935
* 1 9935
= 14802 14803
spec 2584 380 2585
refl 14800
law 14806
subst 14804 14799 8376 14805 14807
= 1 14802
* 14801 1
* 597 646
= 14810 14811
spec 6186 380 6187
spec 14812 8376 14813
subst 14809 14800 14459 14814 14807
subst 14798 14800 14288 14808 14815
refl 14459
law 14817
subst 14797 14459 14288 14816 14818
refl 14289
law 14820
subst 14796 14288 14459 14819 14821
subst 14463 8376 14458 14794 14822
* 2671 1
* 8927 14824
* 14464 2014
= 14825 14826
* 8973 59
* 643 2169
= 14828 14829
all 14830
* 7199 59
* 952 70
= 14832 14833
all 14834
all 14835
spec 436 168 2429
spec 14836 590 14837
spec 14831 1510 14838
spec 14827 14322 14839
subst 14457 14460 14289 14823 14840
refl 14343
law 14842
subst 14456 14343 14289 14841 14843
refl 14337
law 14845
subst 14455 14289 14343 14844 14846
subst 14342 14345 14328 14453 14847
+ 14334 1
= 14335 14849
refl 14333
law 14851
subst 14850 14287 14290 2429 14852
subst 14336 14337 14328 14848 14853
+ 14315 1
* 9936 14855
+ 14334 14431
= 14856 14857
* 14304 8
+ 14305 14437
= 14859 14860
all 14861
spec 74 8377 2429
spec 14862 14323 14863
spec 14858 1 14864
subst 14331 14333 14328 14854 14865
mp 14329 14330 14866
intro 14867
mp 14321 14325 14868
intro 14869
mp 14313 2429 14870
intro 14871
gen 14872
mp 14293 14302 14873
intro 14874
dne 14875
mp 14286 2429 14876
intro 14877
gen 14878
mp 14186 14277 14879
intro 14880
dne 14881
mp 14183 2429 14882
intro 14883
gen 14884
mp 233 2429 14885
intro 14886
dne 14887
intro 14888
intro 14889
intro 14890
intro 14891
gen 14892
gen 14893
gen 14894
gen 14895
mp 479 14173 14896
intro 14897
* 6563 69
= 14899 1
* 112 83
* 112 69
* 127 14902
= 14903 1
* 112 12628
* 146 148
= 1 14906
spec 14534 70 14535
refl 432
law 14909
subst 14907 432 14905 14908 14910
= 14903 4017
= 14902 1
* 17 148
= 1 14914
= 14914 1
= 14914 70
refl 12628
law 14918
subst 14917 70 2485 13743 14919
subst 14916 14116 13983 14137 14920
subst 14915 12628 13983 14921 14919
* 17 64
= 14504 1
* 1 69
= 14513 59
refl 14925
law 14927
subst 14926 69 3625 3813 14928
* 2485 5
spec 13737 5 13738
* 70 5
= 14525 2485
refl 14932
law 14934
subst 14933 70 2485 13743 14935
= 1 14525
spec 2595 5 13748
subst 14937 14932 14923 14938 14935
subst 14924 14932 14930 14936 14939
subst 14924 14930 14925 14931 14940
subst 14924 14925 13983 14929 14941
= 14902 335
refl 83
law 14944
subst 14943 59 64 13718 14945
subst 14913 14923 13983 14942 14946
subst 14913 13983 12628 14922 14947
refl 14901
law 14949
subst 14912 83 12628 14948 14950
subst 14904 14905 432 14911 14951
spec 13008 59 13011
subst 14900 14901 432 14952 14953
gen 14954
gen 14955
gen 14956
gen 14957
mp 437 14898 14958
intro 14959
spec 419 1 2429
mp 326 14961 2429
* 17 13629
s 14963
= 979 14964
imp 14965 89
all 14966
imp 14967 89
s 59
* 6 14969
= 14970 423
spec 14966 14969 2429
s 64
* 193 14973
* 1 1
* 1 14975
s 14976
= 14974 14977
subst 6371 5 193 2429 6439
* 6 5
s 14980
* 8613 14981
= 14982 1
+ 14975 14976
+ 14975 14984
+ 14975 14985
+ 1 14986
+ 1 14987
+ 1 14988
+ 51 14989
+ 51 14990
* 193 193
* 193 14992
s 14993
* 6 6
* 6 14995
s 14996
= 1 14997
= 14997 1
+ 14990 51
+ 421 422
+ 421 15001
+ 421 15002
+ 5 15003
+ 5 15004
+ 5 15005
+ 51 15006
+ 15007 51
= 15008 1
+ 14989 51
+ 51 15010
+ 15006 51
+ 51 15012
= 15013 313
= 15012 1
+ 51 14988
+ 1 15016
spec 13135 14988 13137
+ 14988 51
+ 1 15019
+ 15005 51
+ 5 15021
= 15022 8
= 15021 1
+ 51 14987
+ 1 15025
spec 13135 14987 13137
+ 14987 51
+ 1 15028
+ 15004 51
+ 5 15030
= 15031 8
= 15030 1
+ 51 14986
+ 1 15034
spec 13135 14986 13137
+ 14986 51
+ 1 15037
+ 15003 51
+ 5 15039
= 15040 8
= 15039 1
+ 51 14985
+ 14975 15043
+ 421 313
+ 421 1
+ 51 15046
= 15045 15047
+ 13629 8
+ 13629 1
+ 5 15050
= 15049 15051
all 15052
spec 34 14975 2429
spec 15053 51 15054
spec 15048 14985 15055
+ 14985 51
+ 14975 15057
+ 15002 51
+ 421 15059
= 15060 15046
= 15059 1
+ 51 14984
+ 14975 15063
spec 15048 14984 15055
+ 14984 51
+ 14975 15066
+ 15001 51
+ 421 15068
= 15069 15046
= 15068 1
+ 51 14976
+ 14975 15072
spec 15048 14976 15055
+ 14976 51
+ 14975 15075
+ 422 51
+ 421 15077
= 15078 15046
+ 422 1
+ 1 422
= 15080 15081
spec 15 14976 2429
spec 15082 51 15083
refl 15076
law 15085
subst 15079 15075 15072 15084 15086
+ 15001 1
+ 421 15080
= 15088 15089
+ 13629 5
+ 15091 1
= 15092 15049
all 15093
spec 23 14975 2429
spec 15094 14976 15095
spec 15090 51 15096
subst 15071 15076 15073 15087 15097
subst 15071 15073 15063 15074 15098
refl 15067
law 15100
subst 15070 15066 15063 15099 15101
+ 15002 1
+ 421 15088
= 15103 15104
spec 15094 14984 15095
spec 15105 51 15106
subst 15062 15067 15064 15102 15107
subst 15062 15064 15043 15065 15108
refl 15058
law 15110
subst 15061 15057 15043 15109 15111
+ 15003 1
+ 421 15103
= 15113 15114
spec 15094 14985 15095
spec 15115 51 15116
subst 15042 15058 15044 15112 15117
subst 15042 15044 15034 15056 15118
refl 15038
law 15120
subst 15041 15037 15034 15119 15121
+ 15004 1
+ 5 15113
= 15123 15124
spec 22 14986 11644
spec 15125 51 15126
subst 15033 15038 15035 15122 15127
subst 15033 15035 15025 15036 15128
refl 15029
law 15130
subst 15032 15028 15025 15129 15131
+ 15005 1
+ 5 15123
= 15133 15134
spec 22 14987 11644
spec 15135 51 15136
subst 15024 15029 15026 15132 15137
subst 15024 15026 15016 15027 15138
refl 15020
law 15140
subst 15023 15019 15016 15139 15141
+ 15006 1
+ 5 15133
= 15143 15144
spec 22 14988 11644
spec 15145 51 15146
subst 15015 15020 15017 15142 15147
subst 15015 15017 14990 15018 15148
refl 15011
law 15150
subst 15014 15010 14990 15149 15151
+ 15007 1
+ 51 15143
= 15153 15154
spec 5110 14989 5111
spec 15155 51 15156
subst 15009 15011 14991 15152 15157
s 14990
= 1 15008
+ 14990 0
s 15161
+ 15007 0
s 15163
= 15164 193
add0 14990
law 15166
refl 15162
law 15168
subst 15165 15161 14990 15167 15169
addS 14990 0
law 15171
subst 15009 15162 15159 15170 15172
refl 15000
law 15174
subst 15160 15000 15159 15173 15175
= 14997 193
= 14996 1
+ 1 14975
+ 1 15179
+ 51 15180
* 313 15181
+ 5 421
+ 5 15183
+ 51 15184
* 1660 15185
= 15186 1
+ 1 14985
+ 15181 15188
+ 5 15002
+ 15185 15190
= 15191 1
+ 15180 15188
+ 51 15193
+ 15184 15190
+ 51 15195
= 15196 313
= 15195 1
+ 15179 15188
+ 1 15199
+ 15183 15190
+ 5 15201
= 15202 8
= 15201 1
+ 14975 15188
+ 1 15205
+ 421 15190
+ 5 15207
= 15208 8
+ 421 8
+ 5 15046
= 15210 15211
spec 15053 1 15054
spec 15212 14985 15213
refl 15206
law 15215
subst 15209 15205 14987 15214 15216
+ 15183 1
= 15218 15211
spec 22 14975 11644
spec 15219 15188 15220
subst 15204 15206 14988 15217 15221
refl 15200
law 15223
subst 15203 15199 14988 15222 15224
+ 15184 1
+ 5 15218
= 15226 15227
spec 22 15179 11644
spec 15228 15188 15229
subst 15198 15200 14989 15225 15230
refl 15194
law 15232
subst 15197 15193 14989 15231 15233
+ 15185 1
+ 51 15226
= 15235 15236
spec 5110 15180 5111
spec 15237 15188 15238
subst 15192 15194 14990 15234 15239
* 51 15181
* 1 15181
+ 15241 15242
* 51 15185
* 5 15185
+ 15244 15245
= 15246 1
+ 15181 15242
+ 15185 15245
= 15249 15235
= 15245 1
* 1 15180
+ 52 15252
* 5 15184
+ 11695 15254
= 15255 1
+ 1 15252
+ 5 15254
= 15258 8
= 15254 1
* 1 15179
+ 14975 15261
* 5 15183
+ 421 15263
= 15264 15046
* 5 8
+ 421 59
= 15266 15267
spec 73 1 11749
spec 15268 14975 15269
refl 15262
law 15271
subst 15265 15261 14984 15270 15272
spec 15268 15179 15269
subst 15260 15262 14985 15273 15274
refl 15257
law 15276
subst 15259 15252 14985 15275 15277
+ 1 15254
= 15255 15279
refl 15253
law 15281
subst 15280 52 1 11757 15282
subst 15256 15257 15188 15278 15283
spec 11764 15180 11765
subst 15251 15253 15188 15284 15285
refl 15248
law 15287
subst 15250 15242 15188 15286 15288
+ 1 15245
= 15246 15290
= 15244 1
* 51 15180
+ 13788 15293
* 51 15184
+ 13788 15295
= 15296 1
+ 51 15293
+ 51 15295
= 15299 313
= 15295 1
* 51 15179
+ 55 15302
* 51 15183
+ 244 15304
= 15305 1
+ 1 15302
+ 5 15304
= 15308 8
= 15304 1
* 51 14975
+ 55 15311
* 51 421
+ 244 15313
= 15314 1
+ 1 15311
+ 5 15313
= 15317 8
spec 56 14975 2429
refl 15316
law 15320
subst 15318 15311 14975 15319 15321
+ 1 15313
= 15314 15323
refl 15312
law 15325
subst 15324 55 1 12240 15326
subst 15315 15316 15179 15322 15327
spec 13104 1 13105
spec 13103 14975 15329
subst 15310 15312 15179 15328 15330
refl 15307
law 15332
subst 15309 15302 15179 15331 15333
+ 1 15304
= 15305 15335
refl 15303
law 15337
subst 15336 55 1 12240 15338
subst 15306 15307 15180 15334 15339
spec 13103 15179 15329
subst 15301 15303 15180 15340 15341
refl 15298
law 15343
subst 15300 15293 15180 15342 15344
+ 1 15295
= 15296 15346
refl 15294
law 15348
subst 15347 13788 51 13803 15349
subst 15297 15298 15181 15345 15350
spec 13810 15180 13811
subst 15292 15294 15181 15351 15352
refl 15243
law 15354
subst 15291 15241 15181 15353 15355
subst 15247 15248 15189 15289 15356
spec 4054 1 4055
spec 4053 15181 15358
subst 15187 15243 15189 15357 15359
subst 15187 15189 14990 15240 15360
* 313 14992
* 1660 14995
= 15363 4051
= 14995 1
* 313 313
* 1660 1660
= 15367 1
+ 313 15179
spec 5109 15179 14243
* 1 313
+ 13808 15371
* 51 1660
* 5 1660
+ 15373 15374
= 15375 1
+ 313 15371
+ 1660 15374
= 15378 5107
= 15374 1
+ 52 14975
+ 11695 421
+ 1 421
= 15382 15383
refl 15381
law 15385
subst 15384 52 1 11757 15386
spec 11764 1 11765
subst 15380 15381 15179 15387 15388
refl 15377
law 15390
subst 15379 15371 15179 15389 15391
+ 1 15374
= 15375 15393
= 15373 1
+ 13788 244
= 15396 1
+ 51 55
+ 51 244
= 15399 313
refl 15398
law 15401
subst 15400 55 1 12240 15402
+ 1 244
= 15396 15404
refl 13809
law 15406
subst 15405 13788 51 13803 15407
subst 15397 15398 313 15403 15408
spec 13810 1 13811
subst 15395 13809 313 15409 15410
refl 15372
law 15412
subst 15394 13808 313 15411 15413
subst 15376 15377 15369 15392 15414
spec 4053 313 15358
subst 15368 15372 15369 15415 15416
subst 15368 15369 15181 15370 15417
* 313 193
* 1660 6
= 15420 4051
refl 15419
law 15422
subst 15421 193 313 14266 15423
* 1 6
= 14995 15425
refl 14992
law 15427
subst 15426 193 313 14266 15428
subst 15365 15419 15366 15424 15429
subst 15365 15366 15181 15418 15430
refl 15362
law 15432
subst 15364 14992 15181 15431 15433
* 1 14995
= 14996 15435
refl 14993
law 15437
subst 15436 193 313 14266 15438
subst 15178 15362 15182 15434 15439
subst 15178 15182 14990 15361 15440
refl 14994
law 15442
subst 15177 14993 14990 15441 15443
subst 14999 15159 15000 15176 15444
subst 14999 15000 14991 15158 15445
subst 14998 14994 14991 15446 15443
+ 51 313
+ 51 15179
* 15448 15449
+ 51 1660
+ 51 15183
* 15451 15452
= 15453 1
+ 1 15188
+ 51 15455
+ 15449 15456
+ 5 15190
+ 51 15458
+ 15452 15459
= 15460 1
+ 15179 15456
+ 51 15462
+ 15183 15459
+ 51 15464
= 15465 313
= 15464 1
+ 14975 15456
+ 1 15468
+ 421 15459
+ 5 15470
= 15471 8
= 15470 1
+ 14975 15455
+ 51 15474
+ 421 15458
+ 51 15476
= 15477 313
= 15476 1
spec 15212 15188 15213
subst 15479 15206 14988 15217 15480
refl 15475
law 15482
subst 15478 15474 14988 15481 15483
spec 15048 15455 15055
subst 15473 15475 15016 15484 15485
refl 15469
law 15487
subst 15472 15468 15016 15486 15488
spec 15219 15456 15220
subst 15467 15469 15017 15489 15490
subst 15467 15017 14990 15018 15491
refl 15463
law 15493
subst 15466 15462 14990 15492 15494
+ 15452 1
+ 51 15218
= 15496 15497
spec 5110 15179 5111
spec 15498 15456 15499
subst 15461 15463 14991 15495 15500
* 51 15449
* 313 15449
+ 15502 15503
* 51 15452
* 1660 15452
+ 15505 15506
= 15507 1
+ 15449 15503
+ 15452 15506
= 15510 15496
= 15506 1
+ 1 14984
+ 15449 15513
+ 5 15001
+ 15452 15515
= 15516 1
+ 15179 15513
+ 51 15518
+ 15183 15515
+ 51 15520
= 15521 313
= 15520 1
+ 14975 15513
+ 1 15524
+ 421 15515
+ 5 15526
= 15527 8
spec 15212 14984 15213
refl 15525
law 15530
subst 15528 15524 15188 15529 15531
spec 15219 15513 15220
subst 15523 15525 15455 15532 15533
refl 15519
law 15535
subst 15522 15518 15455 15534 15536
spec 15498 15513 15499
subst 15517 15519 15456 15537 15538
* 1 15449
+ 15502 15540
* 5 15452
+ 15505 15542
= 15543 1
+ 15449 15540
+ 15452 15542
= 15546 15496
= 15542 1
+ 52 15261
+ 11695 15263
= 15550 1
+ 1 15261
+ 5 15263
= 15553 8
refl 15552
law 15555
subst 15554 15261 14984 15270 15556
+ 1 15263
= 15550 15558
refl 15549
law 15560
subst 15559 52 1 11757 15561
subst 15551 15552 15513 15557 15562
spec 11764 15179 11765
subst 15548 15549 15513 15563 15564
refl 15545
law 15566
subst 15547 15540 15513 15565 15567
+ 1 15542
= 15543 15569
= 15505 1
+ 13788 15302
+ 13788 15304
= 15573 1
+ 51 15302
+ 51 15304
= 15576 313
refl 15575
law 15578
subst 15577 15302 15179 15331 15579
= 15573 15335
refl 15572
law 15582
subst 15581 13788 51 13803 15583
subst 15574 15575 15449 15580 15584
spec 13810 15179 13811
subst 15571 15572 15449 15585 15586
refl 15541
law 15588
subst 15570 15502 15449 15587 15589
subst 15544 15545 15514 15568 15590
spec 4053 15449 15358
subst 15512 15541 15514 15591 15592
subst 15512 15514 15456 15539 15593
refl 15509
law 15595
subst 15511 15503 15456 15594 15596
+ 1 15506
= 15507 15598
refl 15504
law 15600
subst 15599 15502 15449 15587 15601
subst 15508 15509 15457 15597 15602
* 15451 1
+ 55 4051
= 15604 15605
spec 4054 313 4055
spec 15606 15449 15607
subst 15454 15504 15457 15603 15608
subst 15454 15457 14991 15501 15609
* 193 1
s 15611
* 15448 15612
* 15451 14981
= 15614 15604
= 14981 1
+ 15179 51
+ 15183 51
= 15618 1
+ 51 14975
+ 1 15620
spec 13135 14975 13137
+ 14975 51
+ 1 15623
+ 421 51
+ 5 15625
= 15626 8
= 15046 15383
spec 15 14975 2429
spec 15628 51 15629
refl 15624
law 15631
subst 15627 15623 15620 15630 15632
spec 15219 51 15220
subst 15619 15624 15621 15633 15634
subst 15619 15621 15449 15622 15635
s 15179
= 1 15618
+ 15179 0
s 15639
+ 15183 0
s 15641
= 15642 193
add0 15179
law 15644
refl 15640
law 15646
subst 15643 15639 15179 15645 15647
addS 15179 0
law 15649
subst 15619 15640 15637 15648 15650
refl 15617
law 15652
subst 15638 15617 15637 15651 15653
= 14981 193
= 14980 1
* 313 1
* 1660 5
= 15658 1
+ 55 14975
+ 244 421
= 15661 15383
refl 15660
law 15663
subst 15662 55 1 12240 15664
spec 4053 1 15358
subst 15659 15660 15179 15665 15666
= 14980 64
refl 15611
law 15669
subst 15668 193 313 14266 15670
subst 15656 15657 15179 15667 15671
refl 15612
law 15673
subst 15655 15611 15179 15672 15674
subst 15616 15637 15617 15654 15675
subst 15616 15617 15449 15636 15676
refl 15613
law 15678
subst 15615 15612 15449 15677 15679
* 1 14981
= 14982 15681
s 193
= 8613 1
+ 313 51
+ 1660 51
= 15686 1
+ 51 14247
+ 51 14218
= 15689 313
refl 15688
law 15691
subst 15690 14247 313 14249 15692
spec 5109 51 14243
subst 15687 15688 15448 15693 15694
s 313
= 1 15686
+ 313 0
s 15698
+ 1660 0
s 15700
= 15701 193
add0 313
law 15703
refl 15699
law 15705
subst 15702 15698 313 15704 15706
addS 313 0
law 15708
subst 15687 15699 15696 15707 15709
refl 15685
law 15711
subst 15697 15685 15696 15710 15712
= 8613 193
refl 15683
law 15715
subst 15714 193 313 14266 15716
subst 15684 15696 15685 15713 15717
subst 15684 15685 15448 15695 15718
* 15683 15612
refl 15720
law 15721
subst 15682 15683 15448 15719 15722
subst 14983 15613 15450 15680 15723
subst 14983 15450 14991 15610 15724
subst 14983 14991 14994 15447 15725
subst 14978 193 5 14979 15726
mp 14971 14972 15727
intro 15728
mp 14968 2429 15729
intro 15730
gen 15731
mp 196 14962 15732
intro 15733
dne 15734
intro 15735
gen 15736
mp 429 14960 15737
intro 15738
spec 198 1 2429
spec 3496 1 3497
mp 326 15741 2429
subst 6443 1 0 2429 6494
mp 2511 15742 15743
intro 15744
mp 192 15740 15745
intro 15746
gen 15747
mp 420 15739 15748
intro 15749
imp 407 89
all 15751
= 10322 17
imp 15753 89
all 15754
imp 15755 89
imp 15756 89
imp 691 15757
imp 15758 89
imp 15759 89
all 15760
imp 15761 89
* 193 5
spec 397 15763 2429
spec 15762 17 15764
imp 699 89
all 15766
imp 15767 89
spec 15766 1 2429
imp 10329 699
* 459 1
+ 15771 5
= 15772 590
imp 15773 89
all 15774
imp 15775 89
imp 15776 89
imp 8093 15777
imp 15778 89
imp 15779 8102
all 15780
= 400 597
imp 15782 89
all 15783
imp 15784 89
imp 15785 89
imp 268 15786
imp 15787 89
= 597 270
imp 15789 89
all 15790
imp 15791 89
imp 15792 89
imp 268 15793
imp 15794 89
imp 15788 15795
all 15796
all 15797
spec 411 112 2429
spec 15798 17 15799
spec 15781 5 15800
spec 15770 1 15801
mp 407 15802 2429
mp 277 15769 15803
intro 15804
mp 15768 2429 15805
intro 15806
gen 15807
mp 15752 15765 15808
intro 15809
dne 15810
gen 15811
gen 15812
gen 15813
mp 418 15750 15814
intro 15815
mp 406 2429 10468
intro 15817
dne 15818
mp 268 2429 15819
mp 404 2429 2429
intro 15821
intro 15822
mp 406 2429 15823
intro 15824
dne 15825
spec 542 1 2429
= 1 10481
subst 15828 400 127 2429 10489
subst 6794 400 270 10490 15829
mp 271 15827 15830
intro 15831
mp 544 2429 15832
intro 15833
gen 15834
mp 403 15826 15835
intro 15836
dne 15837
mp 274 15820 15838
intro 15839
intro 15840
gen 15841
gen 15842
gen 15843
gen 15844
mp 412 15816 15845
intro 15846
= 386 168
imp 15848 89
all 15849
imp 15850 89
imp 15851 89
imp 384 15852
imp 15853 89
imp 15854 89
all 15855
imp 15856 89
imp 396 15857
all 15858
= 7 168
imp 15860 89
all 15861
imp 15862 89
+ 979 5
= 15864 0
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15863 15869
imp 15870 89
imp 15871 89
all 15872
imp 15873 89
ind 396
+ 58 0
= 15876 0
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 317 15881
imp 15882 89
spec 15872 0 2429
mp 317 2429 14188
* 193 0
+ 15886 0
= 15887 0
spec 15878 0 2429
* 6 0
+ 15890 0
= 15891 1
mul0 193
law 15893
add0 15886
law 15895
subst 15892 15886 0 15894 15896
mp 15888 15889 15897
intro 15898
mp 15880 15885 15899
intro 15900
mp 15883 15884 15901
intro 15902
mp 15874 15875 15903
+ 646 5
= 15905 380
imp 15906 89
all 15907
imp 15908 89
imp 15909 89
imp 13300 15910
imp 15911 89
imp 15912 89
all 15913
imp 15914 89
mp 390 2429 2429
intro 15916
intro 15917
mp 392 2429 15918
intro 15919
dne 15920
+ 7186 5
= 15922 636
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 13387 15927
imp 15928 89
imp 15929 89
all 15930
imp 15931 89
= 6 380
imp 15933 89
= 8316 636
imp 15935 89
all 15936
imp 15937 89
+ 646 168
= 15939 380
imp 15940 89
all 15941
imp 15942 89
imp 15943 89
imp 15938 15944
imp 15945 89
spec 15930 6 2429
imp 14217 89
= 8321 5
imp 15949 89
all 15950
imp 15951 89
imp 15948 15952
imp 7574 15953
spec 210 6 2429
spec 15954 380 15955
mp 9662 15956 2429
mp 15934 15957 2429
mp 15938 2429 15958
+ 385 6
= 15960 168
spec 15941 1 2429
+ 643 168
= 15963 1
s 386
s 10511
= 15966 193
refl 15965
law 15968
subst 15967 386 17 2429 15969
addS 385 5
law 15971
subst 15964 15965 168 15970 15972
mp 15961 15962 15973
intro 15974
mp 15943 15959 15975
intro 15976
mp 15946 15947 15977
intro 15978
mp 15932 2429 15979
intro 15980
+ 646 0
= 15982 380
imp 15983 89
all 15984
imp 15985 89
imp 15986 89
imp 7323 15987
imp 15988 89
spec 15930 0 2429
spec 317 112 2429
mp 7323 2429 15991
* 380 193
+ 15993 0
= 15994 168
spec 15984 193 2429
+ 10938 0
= 15997 1
+ 385 380
= 10783 1
+ 64 1
+ 64 168
= 16001 16002
= 1 168
refl 6
law 16005
subst 16004 6 380 2429 16006
subst 2488 380 6 16007 2568
+ 58 6
refl 16009
law 16010
subst 16003 6 380 16008 16011
subst 16000 15960 168 15973 16012
mulS 380 1
law 16014
add0 15993
law 16016
subst 15998 15993 15999 16015 16017
subst 15998 15999 168 16013 16018
mp 15995 15996 16019
intro 16020
mp 15986 15992 16021
intro 16022
mp 15989 15990 16023
intro 16024
mp 15932 2429 16025
intro 16026
mp 15934 15981 16027
intro 16028
dne 16029
mp 15932 2429 16030
intro 16031
gen 16032
mp 389 15921 16033
intro 16034
dne 16035
intro 16036
mp 392 2429 10673
intro 16038
dne 16039
mp 384 16037 16040
mp 15915 2429 16041
intro 16042
gen 16043
mp 395 2429 16044
intro 16045
dne 16046
intro 16047
gen 16048
mp 15859 15904 16049
gen 16050
mp 398 15847 16051
intro 16052
= 8 380
imp 16054 89
all 16055
imp 16056 89
imp 16057 365
imp 326 16058
all 16059
imp 16060 369
imp 16061 89
imp 16062 89
imp 326 16063
imp 16064 89
imp 16065 89
all 16066
imp 16067 89
imp 377 16068
all 16069
imp 216 89
all 16071
imp 16072 89
imp 16073 365
imp 326 16074
all 16075
imp 16076 200
imp 16077 89
imp 16078 89
imp 326 16079
imp 16080 89
imp 16081 89
all 16082
imp 16083 89
ind 377
= 59 168
imp 16086 89
all 16087
imp 16088 89
imp 16073 16089
imp 326 16090
all 16091
imp 102 89
imp 16092 16093
imp 16094 89
imp 16095 89
imp 317 16096
imp 16097 89
spec 16082 193 2429
= 313 0
imp 16100 89
all 16101
imp 16102 89
spec 181 0 2429
imp 108 326
imp 322 16105
all 16106
spec 125 51 2429
spec 16107 1 16108
spec 16106 0 16109
mp 326 16110 2429
mp 16073 16111 2429
mp 16103 16104 16112
intro 16113
dne 16114
intro 16115
intro 16116
gen 16117
mp 16092 2429 16118
mp 102 16119 10304
intro 16120
mp 16095 15885 16121
intro 16122
mp 16098 16099 16123
intro 16124
mp 16084 16085 16125
= 8 636
imp 16127 89
all 16128
imp 16129 89
imp 16130 365
imp 326 16131
all 16132
imp 710 89
imp 16133 16134
imp 16135 89
imp 16136 89
imp 326 16137
imp 16138 89
imp 16139 89
all 16140
imp 16141 89
* 5 168
= 313 16143
imp 16144 89
all 16145
imp 16146 89
* 17 380
= 59 16148
imp 16149 89
all 16150
imp 16151 89
imp 16057 16152
imp 326 16153
all 16154
= 113 16143
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16155 16160
imp 16161 89
imp 16162 89
imp 16147 16163
imp 16164 89
spec 16140 15425 2429
= 313 168
imp 16167 89
all 16168
imp 16169 89
spec 333 1 2429
spec 332 6 16171
mp 326 16172 2429
spec 317 5 2429
mp 16170 16173 16174
mp 16147 2429 16175
imp 16004 89
= 70 112
imp 16178 89
all 16179
imp 16180 89
= 70 148
imp 16182 89
all 16183
imp 16184 89
imp 16181 16185
spec 346 1 2429
spec 345 5 16187
spec 16186 168 16188
imp 445 494
imp 326 16190
spec 16191 1 2429
mp 326 16192 2429
spec 348 17 13511
spec 209 168 13509
mp 16057 16195 2429
mp 16177 16196 2429
mp 384 16194 16197
mp 361 16193 16198
mp 365 16189 16199
mp 16152 2429 16200
intro 16201
= 64 16143
spec 16150 5 2429
= 2485 16148
subst 6443 1 168 2429 6494
= 385 2855
spec 66 168 2429
spec 16207 5 16208
subst 16205 168 1 16206 16209
mp 16203 16204 16210
intro 16211
mp 16152 2429 16212
intro 16213
mp 16177 16202 16214
intro 16215
dne 16216
intro 16217
intro 16218
gen 16219
mp 16155 2429 16220
= 8 16143
imp 16222 89
all 16223
imp 16224 89
spec 9451 1 9452
spec 11180 15425 16226
mp 121 16227 2429
spec 356 1 2429
spec 355 6 16229
mp 16170 16230 16174
mp 16225 16228 16231
mp 16159 16221 16232
intro 16233
mp 16162 16176 16234
intro 16235
mp 16165 16166 16236
intro 16237
intro 16238
mp 121 2429 2429
intro 16240
intro 16241
mp 370 2429 16242
intro 16243
dne 16244
mp 121 16239 16245
intro 16246
mp 368 2429 2429
intro 16248
intro 16249
mp 370 2429 16250
intro 16251
dne 16252
mp 368 16247 16253
intro 16254
mp 371 2429 2429
intro 16256
intro 16257
mp 373 2429 16258
intro 16259
dne 16260
mp 371 16255 16261
intro 16262
mp 373 2429 9619
intro 16264
dne 16265
mp 326 16263 16266
intro 16267
mp 374 16268 2429
mp 16142 2429 16269
intro 16270
gen 16271
mp 376 2429 16272
intro 16273
dne 16274
intro 16275
gen 16276
mp 16070 16126 16277
gen 16278
mp 379 16053 16279
intro 16280
+ 11698 1
= 16282 69
imp 16283 89
all 16284
imp 16285 89
= 25 11698
imp 16287 89
all 16288
imp 16289 89
= 113 12519
imp 16291 89
all 16292
imp 16293 89
+ 12519 1
= 16295 5
imp 16296 89
all 16297
imp 16298 89
imp 16299 121
imp 16294 16300
spec 11181 11695 11182
spec 16301 59 16302
= 5 11695
imp 7059 121
spec 110 5 2429
spec 16305 11695 16306
= 1 11698
refl 11695
law 16309
subst 16308 11695 5 11721 16310
mp 16304 16307 16311
mp 16290 16303 16312
= 16295 148
imp 16314 89
all 16315
imp 16316 89
imp 326 16317
imp 13322 16318
= 147 3662
imp 16320 89
all 16321
imp 16322 89
imp 108 16323
imp 11231 16324
all 16325
= 1529 112
imp 16327 89
all 16328
imp 16329 89
+ 3670 1
= 16331 148
imp 16332 89
all 16333
imp 16334 89
imp 108 16335
imp 16330 16336
all 16337
all 16338
spec 157 5 2429
spec 16339 5 16340
spec 16326 51 16341
spec 16319 1 16342
mp 9654 16343 9656
mp 326 16344 2429
mp 16286 16313 16345
intro 16346
gen 16347
gen 16348
mp 357 16281 16349
intro 16350
+ 3206 1
= 16352 14218
imp 16353 89
all 16354
imp 16355 89
= 12398 18
imp 16357 89
all 16358
imp 16359 89
imp 16360 11178
all 16361
spec 166 5 2429
spec 16362 1 16363
spec 164 51 16364
= 169 14218
imp 16366 89
all 16367
imp 16368 89
= 16352 168
imp 16370 89
all 16371
imp 16372 89
+ 2541 1
= 16374 380
imp 16375 89
all 16376
imp 16377 89
= 16374 5
imp 16379 89
all 16380
imp 16381 89
imp 7574 16382
imp 16378 16383
+ 2546 1
= 16385 17
imp 16386 89
all 16387
imp 16388 89
= 16385 5
imp 16390 89
all 16391
imp 16392 89
imp 108 16393
imp 16389 16394
all 16395
spec 125 14218 2429
spec 16396 6 16397
spec 16384 14247 16398
= 14218 6
imp 14221 16382
spec 110 14218 2429
spec 16401 6 16402
subst 16004 6 1660 14236 16006
subst 14221 1660 6 16404 14219
mp 16400 16403 16405
mp 16373 16399 16406
= 7 14218
imp 16408 89
all 16409
imp 16410 89
= 740 168
imp 16412 89
all 16413
imp 16414 89
imp 186 7574
imp 16415 16416
spec 7587 193 7588
spec 16417 14247 16418
mp 173 16419 2429
= 193 14247
imp 14246 186
spec 110 193 2429
spec 16422 14247 16423
subst 14250 14247 313 14249 14264
subst 14246 313 14247 16425 14266
mp 16421 16424 16426
mp 16411 16420 16427
mp 16369 16407 16428
mp 16356 16365 16429
intro 16430
gen 16431
gen 16432
mp 350 16351 16433
intro 16434
= 4017 430
imp 16436 89
all 16437
imp 16438 89
* 112 64
= 16440 69
spec 16437 64 2429
* 127 3625
= 16443 1
* 335 5
* 3662 17
= 16446 2485
refl 16445
law 16448
subst 16447 335 17 2429 16449
= 1 16446
spec 13009 1 13010
spec 3665 5 16452
subst 16451 16445 16440 16453 16449
subst 16444 16445 69 16450 16454
mp 16441 16442 16455
intro 16456
mp 16439 2429 16457
intro 16458
gen 16459
mp 338 2429 16460
intro 16461
dne 16462
intro 16463
gen 16464
gen 16465
gen 16466
mp 347 16435 16467
intro 16468
+ 13788 1
= 16470 69
imp 16471 89
all 16472
imp 16473 89
= 313 13788
imp 16475 89
all 16476
imp 16477 89
= 16470 5
imp 16479 89
all 16480
imp 16481 89
imp 16482 326
imp 16478 16483
spec 16107 13788 16108
spec 16484 59 16485
= 51 13788
= 51 1
imp 16488 326
spec 110 51 2429
spec 16489 13788 16490
= 1 13788
refl 13788
law 16493
subst 16492 13788 51 13803 16494
mp 16487 16491 16495
mp 16478 16486 16496
= 16470 148
imp 16498 89
all 16499
imp 16500 89
imp 326 16501
imp 571 16502
= 11242 3662
imp 16504 89
all 16505
imp 16506 89
imp 108 16507
imp 441 16508
all 16509
spec 11257 5 11258
spec 16510 51 16511
spec 16503 1 16512
mp 322 16513 2429
mp 326 16514 2429
mp 16474 16497 16515
intro 16516
intro 16517
gen 16518
gen 16519
mp 334 16469 16520
intro 16521
imp 97 317
spec 175 0 2429
spec 16523 1 16524
mp 97 16525 13282
gen 16526
mp 318 16522 16527
intro 16528
= 51 251
imp 16530 89
all 16531
imp 16532 89
imp 16533 89
imp 249 16534
imp 16535 89
= 51 270
imp 16537 89
all 16538
imp 16539 89
imp 16540 89
imp 268 16541
imp 16542 89
= 51 289
imp 16544 89
all 16545
imp 16546 89
imp 16547 89
imp 287 16548
imp 16549 89
imp 16543 16550
imp 262 16551
all 16552
all 16553
imp 16536 89
imp 16554 16555
imp 16556 89
imp 16557 89
imp 16536 16558
imp 16559 89
imp 16560 89
all 16561
imp 16562 89
spec 310 51 2429
s 13788
= 243 16565
imp 16566 89
all 16567
imp 16568 89
* 1 16565
+ 16570 51
= 51 16571
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16569 16576
imp 16577 89
* 168 51
s 16579
= 7 16580
imp 16581 89
all 16582
imp 16583 89
* 1 16580
+ 16585 5
= 51 16586
imp 16587 89
all 16588
imp 16589 89
imp 16590 89
imp 16584 16591
imp 16592 89
* 281 51
s 16594
= 280 16595
imp 16596 89
all 16597
imp 16598 89
* 1 16595
+ 16600 278
= 51 16601
imp 16602 89
all 16603
imp 16604 89
imp 16605 89
imp 16599 16606
imp 16607 89
imp 16593 16608
imp 262 16609
all 16610
all 16611
imp 16578 89
imp 16612 16613
imp 16614 89
imp 16615 89
imp 16578 16616
imp 16617 89
spec 16561 51 2429
+ 242 0
= 16620 16565
spec 16567 0 2429
= 16620 1
+ 51 51
= 1 16565
= 16565 1
= 1 16624
= 16624 1
+ 51 0
s 16629
= 16630 193
add0 51
law 16632
refl 16630
law 16634
subst 16631 16629 51 16633 16635
addS 51 0
law 16637
subst 16628 16630 242 16636 16638
refl 16624
law 16640
subst 16627 16624 242 16639 16641
= 16565 193
refl 16565
law 16644
subst 16643 13788 51 13803 16645
subst 16626 242 16624 16642 16646
subst 16625 16565 16624 16647 16645
+ 16624 0
add0 16624
law 16650
= 16620 14252
refl 16620
law 16653
subst 16652 242 16624 16642 16654
subst 16623 16649 16624 16651 16655
subst 16623 16624 16565 16648 16656
mp 16621 16622 16657
intro 16658
mp 16569 2429 16659
* 0 16565
+ 16661 51
= 51 16662
spec 16573 0 2429
= 1 16662
= 16662 1
+ 0 51
spec 3 51 2429
= 16662 14247
= 16661 1
* 0 16624
spec 49 16624 2429
= 16661 48
refl 16661
law 16674
subst 16673 16565 16624 16647 16675
subst 16670 16671 0 16672 16676
refl 16662
law 16678
subst 16669 16661 0 16677 16679
subst 16666 16667 51 16668 16680
subst 16665 16662 51 16681 16679
mp 16663 16664 16682
intro 16683
mp 16575 16660 16684
intro 16685
mp 16578 2429 16686
mp 16612 2429 9718
mp 16578 16688 16686
intro 16689
mp 16615 16687 16690
intro 16691
mp 16618 16619 16692
intro 16693
mp 16563 16564 16694
intro 16695
mp 312 16529 16696
intro 16697
mp 186 2429 11018
intro 16699
dne 16700
intro 16701
gen 16702
gen 16703
mp 241 16698 16704
intro 16705
imp 6443 89
spec 209 5 13509
imp 369 361
spec 206 5 2429
spec 16709 1 16710
mp 200 16711 2429
mp 204 16708 16712
spec 16305 1 16306
subst 6443 1 5 2429 6494
mp 104 16714 16715
mp 108 2429 16716
intro 16717
mp 16707 16713 16718
intro 16719
gen 16720
gen 16721
mp 237 16706 16722
intro 16723
imp 117 89
= 221 220
* 112 193
= 220 16727
= 17 112
imp 16728 16729
imp 1311 16730
= 16727 221
= 112 5
imp 16732 16733
imp 11178 16734
all 16735
spec 226 5 2429
spec 16736 17 16737
spec 16731 1 16738
imp 16134 445
spec 206 17 2429
spec 16740 5 16741
mp 16725 16742 2429
mp 457 16739 16743
* 112 6
= 1 16745
refl 220
law 16747
subst 16746 220 221 2429 16748
mp 16726 16744 16749
subst 6371 5 17 16750 6439
mp 37 2429 16751
intro 16752
= 16727 220
imp 16754 7198
imp 132 16755
= 2460 221
= 127 5
imp 16757 16758
imp 9448 16759
all 16760
spec 226 17 2429
spec 16761 5 16762
spec 16756 1 16763
mp 117 16764 2429
mp 222 16765 2429
mp 37 2429 16766
intro 16767
mp 16725 16753 16768
intro 16769
dne 16770
intro 16771
gen 16772
gen 16773
gen 16774
mp 230 16724 16775
intro 16776
= 15425 0
= 127 128
= 1 2551
refl 2549
law 16781
subst 16780 2549 112 2555 16782
subst 16779 0 1 15743 16783
subst 3310 113 17 2429 16784
intro 16785
= 16001 0
= 12349 0
imp 16788 191
spec 218 64 2429
spec 16789 1 16790
+ 3625 5
= 16792 1
= 1 16143
mulS 1 5
law 16795
refl 15425
law 16797
subst 16794 15425 16001 16796 16798
subst 16793 15425 0 2429 16799
mp 16787 16791 16800
mp 191 16786 16801
intro 16802
+ 16745 15425
+ 16745 0
= 16804 16805
+ 1 16143
= 16807 14252
= 16143 0
imp 16808 16809
+ 1 16148
= 16811 13
= 16148 5
imp 16812 16813
all 16814
spec 46 15425 2429
spec 16815 0 16816
spec 16810 16745 16817
+ 2481 16143
= 16819 1
* 113 6
* 4015 168
= 16822 1
* 17 6
* 112 168
= 16825 1
+ 2481 0
= 1 16827
add0 16745
law 16829
refl 16805
law 16831
subst 16828 16805 16745 16830 16832
= 1 2481
refl 16745
law 16835
subst 16834 16745 16824 2429 16836
subst 16826 16745 16805 16833 16837
= 16822 1511
refl 16821
law 16840
subst 16839 113 17 2429 16841
subst 16823 16824 16805 16838 16842
+ 12309 112
+ 64 16844
+ 1 16845
= 1 16822
* 3207 1660
+ 5 127
* 16849 1642
= 16850 1
+ 1 64
+ 16852 16844
+ 14478 1
+ 5 12349
= 16854 16855
spec 22 64 11644
spec 16856 16844 16857
* 1 1660
* 112 1660
+ 16859 16860
* 5 1642
* 127 1642
+ 16862 16863
= 16864 1
+ 16852 16860
+ 14478 16863
= 16867 16854
= 16863 1
+ 112 12309
spec 2543 12309 2544
+ 12519 148
* 127 51
+ 16873 146
= 16874 1
+ 112 148
+ 127 146
= 16877 128
refl 16876
law 16879
subst 16878 148 12309 13034 16880
= 16874 14771
spec 53 112 2429
refl 16872
law 16884
subst 16882 12519 112 16883 16885
subst 16875 16876 16870 16881 16886
* 127 313
+ 16873 4017
= 16888 16889
spec 14556 51 14557
spec 16890 5 16891
subst 16869 16872 16870 16887 16892
subst 16869 16870 16844 16871 16893
refl 16866
law 16895
subst 16868 16860 16844 16894 16896
+ 1 16863
= 16864 16898
= 16862 1
+ 52 64
+ 11695 3625
+ 1 3625
= 16902 16903
refl 16901
law 16905
subst 16904 52 1 11757 16906
spec 11764 5 11765
subst 16900 16901 16852 16907 16908
refl 16861
law 16910
subst 16899 16859 16852 16909 16911
subst 16865 16866 16853 16897 16912
* 16849 1
+ 59 4017
= 16914 16915
spec 79 112 11775
spec 16916 1660 16917
subst 16851 16861 16853 16913 16918
subst 16851 16853 16846 16858 16919
* 3207 6
* 16849 168
= 16922 16914
refl 16921
law 16924
subst 16923 6 1660 14236 16925
spec 2543 1 2544
subst 16839 113 3207 16927 16841
subst 16823 16921 16848 16926 16928
subst 16823 16848 16846 16920 16929
subst 16847 16821 16846 16930 16841
+ 16844 16852
+ 12332 127
+ 16933 14478
= 16934 1
+ 64 112
+ 1 16936
+ 12309 16937
+ 3625 127
+ 5 16939
+ 12332 16940
= 16941 1
+ 12309 16936
+ 1 16943
+ 12332 16939
+ 5 16945
= 16946 8
+ 12332 12349
+ 3625 13663
= 16948 16949
spec 14663 64 14664
spec 16950 112 16951
refl 16944
law 16953
subst 16947 16943 16845 16952 16954
spec 14663 1 14664
spec 13665 16936 16956
subst 16942 16944 16846 16955 16957
+ 112 16852
+ 12309 16959
+ 127 14478
+ 12332 16961
= 16962 13663
= 16961 1
+ 112 64
+ 1 16965
+ 127 3625
+ 5 16967
= 16968 8
spec 2543 64 2544
refl 16966
law 16971
subst 16969 16965 16936 16970 16972
spec 12107 64 12108
subst 16964 16966 16937 16973 16974
refl 16960
law 16976
subst 16963 16959 16937 16975 16977
+ 16933 1
+ 12332 128
= 16979 16980
+ 12446 5
+ 16982 1
= 16983 14659
all 16984
spec 23 12309 2429
spec 16985 112 16986
spec 16981 16852 16987
subst 16935 16960 16938 16978 16988
subst 16935 16938 16846 16958 16989
+ 16844 15425
+ 16933 16143
= 16992 16979
= 16143 1
= 16143 59
subst 16995 6 1660 14236 16798
subst 16994 16859 16852 16909 16996
refl 16991
law 16998
subst 16993 15425 16852 16997 16999
= 16819 16807
= 2481 1
= 2481 4017
subst 17003 6 1660 14236 16836
subst 17002 16860 16844 16894 17004
refl 16804
law 17006
subst 17001 16745 16844 17005 17007
subst 16820 16991 16932 17000 17008
subst 16820 16932 16846 16990 17009
subst 16820 16846 16821 16931 17010
subst 16820 16821 16805 16843 17011
mp 16806 16818 17012
mp 16778 16803 17013
mp 7198 2429 17014
intro 17015
gen 17016
mp 116 2429 17017
intro 17018
dne 17019
intro 17020
intro 17021
gen 17022
gen 17023
gen 17024
mp 227 16777 17025
intro 17026
+ 5 193
= 17028 0
= 193 0
imp 17029 17030
imp 217 17031
all 17032
= 14252 0
= 0 0
imp 17034 17035
ind 217
intro 2520
mp 17036 17037 17038
= 9 0
nz 8
law 17041
s 18
= 17043 1
+ 17 6
= 1 17045
addS 5 1
law 17047
refl 17028
law 17049
subst 17046 17028 9 17048 17050
subst 17044 17028 0 2429 17051
mp 17040 17042 17052
intro 17053
dne 17054
intro 17055
intro 17056
gen 17057
mp 17033 17039 17058
gen 17059
mp 219 17027 17060
intro 17061
spec 7587 1 7588
spec 13276 5 17063
spec 8594 1 8595
mp 108 17065 2429
mp 187 17066 2429
mp 186 17064 17067
mp 204 17068 2429
mp 9699 9700 17069
intro 17070
dne 17071
intro 17072
intro 17073
gen 17074
gen 17075
mp 215 17062 17076
intro 17077
mp 192 15740 2429
spec 1303 1 2429
+ 636 5
= 17081 1
= 1 133
refl 135
law 17084
subst 17083 135 17 2429 17085
subst 7201 17 135 17086 7209
= 17081 128
+ 51 3207
+ 112 193
+ 127 6
= 1 17091
= 17091 1
+ 112 313
+ 127 1660
= 17095 1
+ 51 113
+ 51 4015
= 17098 313
refl 17097
law 17100
subst 17099 113 3207 16927 17101
+ 127 313
+ 51 128
= 17103 17104
spec 12097 51 12098
spec 17105 1 17106
subst 17096 17097 17089 17102 17107
= 17091 128
refl 17090
law 17110
subst 17109 193 313 14266 17111
subst 17093 17094 17089 17108 17112
subst 17092 17090 17089 17113 17111
+ 1762 1
+ 1933 5
= 17116 1
+ 1933 1
= 17118 17104
spec 5110 112 5111
spec 17119 1 17120
subst 17117 17097 17089 17102 17121
= 17081 13
refl 740
law 17124
subst 17123 380 1762 2565 17125
subst 17082 17115 17089 17122 17126
subst 17082 17089 17090 17114 17127
subst 17088 193 5 14979 17128
subst 17082 135 17 17087 17129
mp 1264 17080 17130
intro 17131
mp 1305 2429 17132
intro 17133
gen 17134
mp 196 17079 17135
intro 17136
dne 17137
mp 1267 2429 17138
intro 17139
= 112 113
= 1 2549
refl 3213
law 17143
subst 17142 3213 17 3217 17144
subst 17141 0 1 15743 17145
subst 7871 25 5 2429 17146
mp 37 2429 17147
intro 17148
dne 17149
mp 1267 2429 17150
intro 17151
mp 192 17140 17152
intro 17153
dne 17154
mp 1267 2429 17155
intro 17156
gen 17157
mp 107 2429 17158
intro 17159
dne 17160
intro 17161
intro 17162
gen 17163
gen 17164
mp 211 17078 17165
intro 17166
= 8 168
imp 17168 89
all 17169
imp 17170 89
imp 238 17171
all 17172
imp 206 17173
all 17174
imp 97 89
imp 17176 16073
all 17177
ind 206
mp 97 2429 13282
intro 17180
dne 17181
intro 17182
gen 17183
mp 17178 17179 17184
= 25 380
imp 17186 89
all 17187
imp 17188 89
spec 175 1 2429
spec 174 17 17190
spec 16740 1 2429
= 637 6
imp 17193 89
all 17194
imp 17195 89
imp 710 17196
spec 175 17 2429
spec 17197 1 17198
mp 121 17199 2429
subst 7584 193 5 14979 17200
mp 1267 2429 17201
intro 17202
mp 369 17192 17203
mp 361 17191 17204
subst 16130 193 5 14979 17205
mp 17189 2429 17206
intro 17207
gen 17208
mp 196 17079 17209
intro 17210
dne 17211
mp 17171 2429 17212
intro 17213
spec 97 6 2429
subst 16057 0 1 15743 17215
mp 17171 2429 17216
intro 17217
mp 192 17214 17218
intro 17219
dne 17220
intro 17221
gen 17222
intro 17223
gen 17224
mp 17175 17185 17225
mp 207 17167 17226
intro 17227
imp 17030 89
= 6 193
imp 17230 89
all 17231
imp 17232 89
imp 17229 17233
imp 198 17234
all 17235
imp 17035 89
= 0 193
imp 17238 89
all 17239
imp 17240 89
imp 17237 17241
ind 198
mp 17035 2429 2520
intro 17244
dne 17245
intro 17246
mp 17242 17243 17247
= 193 193
spec 17231 1 2429
refl 193
law 17251
mp 17249 17250 17252
intro 17253
intro 17254
intro 17255
gen 17256
mp 17236 17248 17257
mp 199 17228 17258
intro 17259
mp 186 17064 2429
spec 110 1 2429
spec 109 5 17262
subst 6371 5 1 2429 6439
mp 6443 17263 17264
mp 204 17261 17265
mp 9699 9700 17266
intro 17267
intro 17268
gen 17269
gen 17270
mp 190 17260 17271
intro 17272
nz 1
law 17274
= 17028 14222
+ 1 6
= 17277 14252
= 6 0
imp 17278 17279
+ 1 168
= 17281 13
= 168 5
imp 17282 17283
all 17284
spec 46 193 2429
spec 17285 0 17286
spec 17280 5 17287
= 17045 1
= 1 3213
refl 14222
law 17291
subst 17290 14222 5 14226 17292
subst 14202 5 14222 17293 2429
+ 17 1660
= 17295 1
+ 17 313
= 17297 14211
spec 11941 51 11942
spec 17298 1 17299
subst 17296 5108 14199 14209 17300
= 17045 25
subst 17302 193 313 14266 17050
subst 17289 13134 14199 17301 17303
subst 17289 14199 7 14241 17304
subst 17289 7 14222 17294 17305
mp 17276 17288 17306
mp 17030 17275 17307
mp 89 2429 17308
intro 17309
gen 17310
mp 179 2429 17311
intro 17312
dne 17313
intro 17314
gen 17315
mp 182 17273 17316
intro 17317
spec 16413 1 2429
+ 380 5
= 17320 193
= 1 135
refl 25
law 17323
subst 17322 25 5 2429 17324
subst 6371 5 25 17325 6439
= 17320 1
+ 51 42
s 25
s 135
= 1 17330
= 17330 1
+ 42 51
+ 5 112
+ 17334 51
= 17335 1
+ 1 1642
spec 13135 17 13137
+ 1 3206
+ 5 2541
= 17340 8
refl 17339
law 17342
subst 17341 3206 1642 3210 17343
+ 17334 1
= 17345 11939
spec 22 17 11644
spec 17346 51 17347
subst 17336 17339 17337 17344 17348
subst 17336 17337 17328 17338 17349
s 42
= 1 17335
+ 42 0
s 17353
+ 17334 0
s 17355
= 17356 193
add0 42
law 17358
refl 17354
law 17360
subst 17357 17353 42 17359 17361
addS 42 0
law 17363
subst 17336 17354 17351 17362 17364
refl 17333
law 17366
subst 17352 17333 17351 17365 17367
= 17330 193
spec 3208 1 3209
refl 17329
law 17371
subst 17369 25 42 17370 17372
subst 17332 17351 17333 17368 17373
subst 17332 17333 17328 17350 17374
subst 17331 17329 17328 17375 17372
+ 1762 5
= 17377 1
+ 51 135
= 17379 313
refl 14211
law 17381
subst 17380 25 42 17370 17382
= 17115 17097
spec 5110 17 5111
spec 17384 1 17385
subst 17378 14211 17328 17383 17386
= 17320 13
refl 169
law 17389
subst 17388 168 1642 3227 17390
subst 17327 14210 17328 17387 17391
subst 17327 17328 17329 17376 17392
subst 17321 25 5 17326 17393
mp 170 17319 17394
intro 17395
mp 16415 2429 17396
intro 17397
gen 17398
mp 107 2429 17399
intro 17400
dne 17401
intro 17402
gen 17403
gen 17404
mp 176 17318 17405
intro 17406
spec 130 1 2429
+ 113 5
= 17409 18
= 12398 113
= 4015 112
imp 17411 17412
= 9143 8
= 9142 5
imp 17414 17415
all 17416
spec 40 113 2429
spec 17417 17 17418
spec 17413 5 17419
+ 4015 17
= 17421 1
+ 1 17334
+ 133 5
= 1 17424
= 17424 1
+ 17 127
+ 17427 5
= 17428 1
+ 5 3207
spec 32 112 11957
+ 17 4015
= 17432 25
refl 11939
law 17434
subst 17433 113 3207 16927 17435
+ 17427 1
+ 17 128
= 17437 17438
spec 11602 112 11603
spec 17439 1 17440
subst 17429 11939 17430 17436 17441
subst 17429 17430 17423 17431 17442
= 17424 13
spec 2543 5 2544
refl 159
law 17446
subst 17444 135 17334 17445 17447
subst 17426 17345 17423 17443 17448
subst 17425 159 17423 17449 17447
+ 3207 5
+ 16849 17
= 17452 1
+ 1 135
+ 5 133
= 17455 8
refl 17454
law 17457
subst 17456 135 17334 17445 17458
+ 16849 1
= 17460 12106
spec 22 112 11644
spec 17461 5 17462
subst 17453 17454 17423 17459 17463
= 17421 42
refl 17409
law 17466
subst 17465 113 3207 16927 17467
subst 17422 17451 17423 17464 17468
subst 17422 17423 159 17450 17469
subst 17422 159 18 2429 17470
mp 17410 17420 17471
mp 114 17408 17472
intro 17473
mp 132 2429 17474
intro 17475
gen 17476
mp 162 2429 17477
intro 17478
dne 17479
intro 17480
gen 17481
gen 17482
gen 17483
mp 167 17407 17484
intro 17485
* 446 112
+ 17487 1
= 17488 146
imp 17489 89
all 17490
imp 17491 89
* 590 127
+ 17493 1
= 17494 17487
imp 17495 89
all 17496
imp 17497 89
+ 12309 4017
+ 17487 17499
= 17500 146
spec 17496 17499 2429
+ 12332 64
+ 17493 17503
= 17504 3734
= 1 11497
refl 553
law 17507
subst 17506 553 127 2429 17508
subst 6745 127 553 17509 6857
* 11497 5
+ 12332 17511
+ 17493 17512
* 11497 1
= 17513 17514
= 1 4015
refl 113
law 17517
subst 17516 113 17 2429 17518
subst 7201 17 113 17519 7209
= 17513 1
+ 12309 12446
+ 3392 17522
+ 64 17523
* 553 113
* 11497 4015
= 1 17526
= 17526 1
+ 5 446
* 17529 3207
+ 17 590
* 17531 16849
= 17532 1
+ 64 12309
+ 3392 12446
+ 17534 17535
+ 3625 12332
* 127 590
+ 2575 17538
+ 17537 17539
= 17540 1
+ 12309 17535
+ 64 17542
+ 12332 17539
+ 3625 17544
= 17545 12349
+ 12332 11573
+ 2575 13663
= 17547 17548
spec 14663 3392 14664
spec 17549 12446 17550
refl 17543
law 17552
subst 17546 17542 17523 17551 17553
+ 17537 1
= 17555 16949
spec 12466 12309 12467
spec 17556 17535 17557
subst 17541 17543 17524 17554 17558
* 5 3207
* 446 3207
+ 17560 17561
* 17 16849
* 590 16849
+ 17563 17564
= 17565 1
+ 17534 17561
+ 17537 17564
= 17568 17555
= 17564 1
+ 1671 17487
+ 2458 17493
= 17572 1
+ 3392 17487
+ 2575 17493
= 17575 11573
spec 2629 112 2630
refl 17574
law 17578
subst 17576 17487 12446 17577 17579
+ 1 17493
= 17572 17581
refl 17571
law 17583
subst 17582 1671 3392 12169 17584
subst 17573 17574 17535 17580 17585
* 590 8
+ 2458 1813
= 17587 17588
spec 3841 1 3842
spec 17589 112 17590
subst 17570 17571 17535 17586 17591
refl 17567
law 17593
subst 17569 17561 17535 17592 17594
+ 1 17564
= 17565 17596
= 17563 1
+ 59 12309
+ 69 12332
= 17600 14500
refl 17599
law 17602
subst 17601 59 64 13718 17603
spec 11712 1 11713
spec 72 112 17605
subst 17598 17599 17534 17604 17606
refl 17562
law 17608
subst 17597 17560 17534 17607 17609
subst 17566 17567 17536 17595 17610
* 17531 1
+ 70 1813
= 17612 17613
* 135 1
+ 335 59
= 17615 17616
all 17617
spec 80 5 2429
spec 17618 446 17619
spec 17614 3207 17620
subst 17533 17562 17536 17611 17621
subst 17533 17536 17524 17559 17622
* 17529 113
* 17531 4015
= 17625 17612
refl 17624
law 17627
subst 17626 113 3207 16927 17628
* 1 4015
= 17526 17630
spec 11806 5 11807
refl 17525
law 17633
subst 17631 553 17529 17632 17634
subst 17528 17624 17530 17629 17635
subst 17528 17530 17524 17623 17636
subst 17527 17525 17524 17637 17634
+ 3392 12309
+ 64 17639
+ 12446 17640
+ 2575 12332
+ 3625 17642
+ 17538 17643
= 17644 1
+ 12446 17639
+ 64 17646
+ 17538 17642
+ 3625 17648
= 17649 12349
= 17648 1
+ 12446 12309
+ 3392 17652
+ 17538 12332
+ 2575 17654
= 17655 11573
+ 17538 1
+ 1 17538
= 17657 17658
spec 15 12446 2429
spec 17659 12309 17660
refl 17653
law 17662
subst 17656 17652 17522 17661 17663
+ 17538 11573
+ 2575 17657
= 17665 17666
+ 3617 8
+ 3617 1
+ 5 17669
= 17668 17670
all 17671
spec 34 12446 2429
spec 17672 3392 17673
spec 17667 12309 17674
subst 17651 17653 17523 17664 17675
refl 17647
law 17677
subst 17650 17646 17523 17676 17678
+ 17538 12349
+ 3625 17657
= 17680 17681
spec 17672 64 17673
spec 17682 17639 17683
subst 17645 17647 17524 17679 17684
* 553 1
+ 12309 17686
+ 12446 17687
+ 17538 17512
= 17689 17657
= 17512 1
+ 64 3392
+ 12309 17692
+ 3625 2575
+ 12332 17694
= 17695 1
+ 12309 3392
+ 64 17697
+ 12332 2575
+ 3625 17699
= 17700 12349
spec 14501 3392 14502
refl 17698
law 17703
subst 17701 17697 17639 17702 17704
spec 16950 3392 16951
subst 17696 17698 17640 17705 17706
= 17512 13663
= 17511 1
* 17529 1
* 17531 5
= 17711 1
+ 59 1671
+ 69 2458
= 17714 1
+ 64 1671
+ 3625 2458
= 17717 12349
refl 17716
law 17719
subst 17718 1671 3392 12169 17720
= 17714 12173
refl 17713
law 17723
subst 17722 59 64 13718 17724
subst 17715 17716 17692 17721 17725
spec 17614 1 17620
subst 17712 17713 17692 17726 17727
= 17511 64
refl 17686
law 17730
subst 17729 553 17529 17632 17731
subst 17709 17710 17692 17728 17732
refl 17687
law 17734
subst 17708 17686 17692 17733 17735
subst 17691 17693 17640 17707 17736
refl 17688
law 17738
subst 17690 17687 17640 17737 17739
+ 1 17512
= 17513 17741
+ 17487 17687
refl 17743
law 17744
subst 17742 17487 12446 17577 17745
subst 17521 17688 17641 17740 17746
subst 17521 17641 17524 17685 17747
subst 17521 17524 17525 17638 17748
subst 17515 113 17 17520 17749
subst 17505 553 127 17510 17750
mp 17501 17502 17751
intro 17752
mp 17498 2429 17753
intro 17754
gen 17755
mp 116 2429 17756
intro 17757
dne 17758
mp 17492 2429 17759
intro 17760
gen 17761
mp 131 2429 17762
intro 17763
dne 17764
intro 17765
intro 17766
gen 17767
gen 17768
gen 17769
gen 17770
mp 158 17486 17771
intro 17772
+ 1177 1
= 17774 133
imp 17775 89
all 17776
imp 17777 89
+ 590 127
+ 17779 1
= 17780 1177
imp 17781 89
all 17782
imp 17783 89
+ 1177 8
= 17785 133
spec 17782 8 2429
+ 17779 18
= 17788 3207
+ 11497 1
= 17788 17790
= 17788 1
+ 112 446
+ 5 17793
+ 1 17794
+ 553 113
+ 11497 4015
= 1 17797
= 17797 1
+ 17529 3207
+ 17531 16849
= 17801 1
+ 1 17793
+ 5 17803
spec 32 17793 11957
+ 446 3207
+ 5 17806
+ 590 16849
+ 17 17808
= 17809 25
= 17808 1
+ 1 1177
+ 5 17779
= 17813 8
spec 11806 112 11807
refl 17812
law 17816
subst 17814 1177 17793 17815 17817
+ 597 8
+ 5 1830
= 17819 17820
all 17821
spec 34 446 2429
spec 17822 1 17823
spec 5049 112 17824
subst 17811 17812 17803 17818 17825
refl 17807
law 17827
subst 17810 17806 17803 17826 17828
+ 17531 1
+ 17 1030
= 17830 17831
spec 11602 446 11603
spec 17832 3207 17833
subst 17802 17807 17804 17829 17834
subst 17802 17804 17795 17805 17835
+ 17529 113
+ 17531 4015
= 17838 17830
refl 17837
law 17840
subst 17839 113 3207 16927 17841
+ 1 4015
= 17797 17843
refl 17796
law 17845
subst 17844 553 17529 17632 17846
subst 17799 17837 17800 17842 17847
subst 17799 17800 17795 17836 17848
subst 17798 17796 17795 17849 17846
+ 17793 13
+ 127 590
+ 17852 11653
= 17853 1
+ 1 17529
+ 112 17855
+ 5 17531
+ 127 17857
= 17858 1
+ 112 17529
+ 1 17860
+ 127 17531
+ 5 17862
= 17863 8
+ 127 25
= 17865 17438
spec 12097 5 12098
spec 17866 446 17867
refl 17861
law 17869
subst 17864 17860 17794 17868 17870
spec 12107 17529 12108
subst 17859 17861 17795 17871 17872
+ 446 13
+ 112 17874
+ 590 11653
+ 127 17876
= 17877 128
= 17876 1
+ 1 553
+ 5 11497
= 17881 8
refl 17880
law 17883
subst 17882 553 17529 17632 17884
spec 5049 5 17824
subst 17879 17880 17855 17885 17886
refl 17875
law 17888
subst 17878 17874 17855 17887 17889
+ 17852 1
+ 127 1030
= 17891 17892
+ 553 1
= 17894 12094
all 17895
spec 23 112 2429
spec 17896 446 17897
spec 17893 13 17898
subst 17854 17875 17856 17890 17899
subst 17854 17856 17795 17873 17900
+ 17793 8
+ 17852 18
= 17903 17891
refl 17902
law 17905
subst 17904 8 13 11899 17906
+ 1 18
= 17788 17908
refl 17785
law 17910
subst 17909 1177 17793 17815 17911
subst 17792 17902 17851 17907 17912
subst 17792 17851 17795 17901 17913
subst 17792 17795 17796 17850 17914
subst 17791 113 17 17520 17915
subst 17789 553 127 17510 17916
mp 17786 17787 17917
intro 17918
mp 17784 2429 17919
intro 17920
gen 17921
mp 116 2429 17922
intro 17923
dne 17924
mp 17778 2429 17925
intro 17926
gen 17927
mp 131 2429 17928
intro 17929
dne 17930
intro 17931
intro 17932
gen 17933
gen 17934
gen 17935
gen 17936
mp 145 17773 17937
intro 17938
= 12105 17
spec 16328 8 2429
+ 446 18
= 17942 1
= 17942 13
= 1 9142
subst 17945 4015 112 2429 9271
refl 112
law 17947
subst 13465 112 4015 17946 17948
+ 1 16849
+ 9142 5
= 1 17951
= 17951 1
+ 9455 5
= 17954 1
+ 5 2542
spec 32 127 11957
+ 17 553
= 17958 25
spec 11866 1 11867
refl 12106
law 17961
subst 17959 128 2542 17960 17962
+ 9455 1
+ 17 1529
= 17964 17965
spec 11602 127 11603
spec 17966 1 17967
subst 17955 12106 17956 17963 17968
subst 17955 17956 17950 17957 17969
= 17951 13
spec 11866 5 11867
refl 12398
law 17973
subst 17971 4015 16849 17972 17974
subst 17953 17460 17950 17970 17975
subst 17952 12398 17950 17976 17974
+ 127 13
+ 446 11653
= 17979 1
+ 5 9142
= 17981 8
refl 17843
law 17983
subst 17982 4015 16849 17972 17984
spec 5050 1 5051
spec 12096 5 17986
subst 17980 17843 17950 17985 17987
= 17942 1529
refl 12105
law 17990
subst 17989 8 13 11899 17991
subst 17943 17978 17950 17988 17992
subst 17943 17950 12398 17977 17993
subst 17944 4015 112 17949 17994
subst 17943 113 17 17520 17995
mp 17940 17941 17996
intro 17997
mp 16330 2429 17998
intro 17999
gen 18000
mp 116 2429 18001
intro 18002
dne 18003
mp 11178 2429 18004
intro 18005
gen 18006
mp 116 2429 18007
intro 18008
dne 18009
intro 18010
intro 18011
gen 18012
gen 18013
gen 18014
mp 126 17939 18015
intro 18016
= 14222 1
spec 106 0 2429
= 3213 1
subst 18020 5 1 2429 14226
mp 18018 18019 18021
intro 18022
intro 18023
gen 18024
gen 18025
mp 111 18017 18026
intro 18027
= 14247 193
spec 100 51 2429
= 1 6
subst 18031 193 313 14266 17252
subst 14251 313 193 18032 14249
mp 18029 18030 18033
intro 18034
gen 18035
mp 103 18028 18036
intro 18037
spec 95 1 2429
spec 3 1 2429
mp 3 18039 18040
intro 18041
gen 18042
mp 98 18038 18043
intro 18044
= 14252 1
spec 90 0 2429
mp 18046 18047 14256
intro 18048
gen 18049
mp 93 18045 18050
intro 18051
* 69 193
* 17 221
= 18053 18054
imp 84 18055
all 18056
* 59 0
* 5 6512
= 18058 18059
ind 84
* 69 0
= 18062 1
* 5 0
* 17 0
= 18065 70
= 1 18064
mul0 1
law 18068
refl 6512
law 18070
subst 18067 6512 0 18069 18071
refl 18064
law 18073
subst 18066 0 6512 18072 18074
= 1 18065
mul0 5
law 18077
subst 18076 18064 0 18078 18074
subst 2511 18064 18059 18075 18079
mul0 59
law 18081
subst 18063 0 18059 18080 18082
mp 18060 18061 18083
* 430 6
= 18085 1
+ 82 69
* 430 5
+ 18088 430
= 18089 1
+ 83 69
+ 14902 430
= 18092 1
+ 59 5
* 17 18094
+ 69 17
* 112 18096
= 18097 335
= 1 16824
mulS 5 1
law 18100
refl 221
law 18102
subst 18099 221 18094 18101 18103
refl 18095
law 18105
subst 18098 18094 221 18104 18106
= 1 18097
+ 69 1
* 112 18109
+ 14902 335
= 18110 18111
spec 12532 59 12533
spec 18112 5 18113
subst 18108 18095 18091 18114 18106
subst 18093 18095 18054 18107 18115
= 18089 14012
refl 18087
law 18118
subst 18117 82 83 2429 18119
subst 18090 18091 18054 18116 18120
mulS 69 1
law 18122
subst 18086 18087 18054 18121 18123
intro 18124
gen 18125
mp 18057 18084 18126
gen 18127
gen 18128
mp 87 18052 18129
intro 18130
+ 112 17
* 18132 5
= 18133 1
* 1 18
* 5 18132
= 18136 1
+ 2485 64
+ 12309 3625
= 18139 1
+ 70 64
+ 148 3625
+ 148 1
= 18142 18143
spec 66 1 2429
spec 65 5 18145
refl 18141
law 18147
subst 18144 64 59 18146 18148
= 18139 16903
spec 65 17 18145
refl 18138
law 18152
subst 18150 2485 70 18151 18153
subst 18140 18141 77 18149 18154
* 5 113
+ 12309 59
= 18156 18157
spec 73 17 11749
spec 18158 5 18159
subst 18137 18138 77 18155 18160
* 18132 1
* 1 18132
= 18162 18163
spec 66 18 2429
spec 18164 1 18165
subst 18134 18135 77 18161 18166
gen 18167
gen 18168
gen 18169
mp 81 18131 18170
intro 18171
* 17 17028
+ 69 220
= 18173 18174
imp 72 18175
all 18176
* 5 14252
+ 59 18064
= 18178 18179
ind 72
* 17 14222
= 18182 1
= 69 1
+ 59 0
+ 69 0
= 18186 18109
refl 18185
law 18188
subst 18187 0 18064 18079 18189
= 1 18186
add0 59
law 18192
subst 18191 18185 59 18193 18189
subst 18184 18185 18179 18190 18194
= 18182 70
refl 18178
law 18197
subst 18196 14252 1 14256 18198
subst 18183 59 18179 18195 18199
mp 18180 18181 18200
* 112 17045
= 18202 1
* 17 9
* 112 17043
= 18205 1
+ 68 17
* 112 18
+ 18208 112
= 18209 1
+ 71 17
+ 430 148
+ 18212 112
= 18213 1
+ 70 17
+ 69 18215
+ 148 112
+ 430 18217
+ 430 1
= 18218 18219
mulS 17 1
law 18221
subst 16746 220 18215 18222 16748
refl 18216
law 18224
subst 18220 18215 220 18223 18225
+ 18212 1
+ 430 18143
= 18227 18228
+ 6563 5
+ 18230 1
+ 6563 8
= 18231 18232
all 18233
spec 23 69 2429
spec 18234 70 18235
spec 18229 17 18236
subst 18214 18216 18174 18226 18237
= 18209 3207
refl 18207
law 18240
subst 18239 68 71 2429 18241
subst 18210 18211 18174 18238 18242
mulS 17 8
law 18244
subst 18206 18207 18174 18243 18245
= 18202 335
refl 18173
law 18248
subst 18247 17028 9 17048 18249
subst 18203 18204 18174 18246 18250
intro 18251
gen 18252
mp 18177 18201 18253
gen 18254
gen 18255
mp 75 18172 18256
intro 18257
= 221 15763
imp 65 18259
all 18260
= 6512 48
ind 65
= 18064 1
subst 18264 0 48 3321 18069
mp 18262 18263 18265
= 16824 1
= 18096 1
+ 64 5
= 1 8610
spec 62 1 2429
spec 61 5 18271
refl 15763
law 18273
subst 18270 15763 18269 18272 18274
= 18096 42
refl 18094
law 18277
subst 18276 59 64 2429 18278
subst 18268 18269 15763 18275 18279
subst 18267 18094 15763 18280 18101
intro 18281
gen 18282
mp 18261 18266 18283
gen 18284
mp 67 18258 18285
intro 18286
* 6 193
+ 221 193
= 18288 18289
imp 61 18290
all 18291
+ 6512 0
= 15886 18293
ind 61
= 15890 1
+ 18064 0
= 1 18297
add0 6512
law 18299
refl 18293
law 18301
subst 18298 18293 6512 18300 18302
subst 2511 6512 18293 18303 18072
subst 18296 0 18293 18304 15894
mp 18294 18295 18305
* 168 6
= 18307 1
+ 278 168
= 18309 1
+ 60 6
+ 69 5
+ 18312 168
= 18313 1
+ 60 5
s 18315
+ 18312 17
s 18317
= 18318 1
+ 18094 1
s 18320
+ 18096 5
s 18322
= 18323 1
+ 18094 193
+ 18096 6
= 18326 17277
refl 18325
law 18328
subst 18327 18094 221 18104 18329
= 1 18326
addS 18094 1
law 18332
subst 18331 18325 18321 18333 18329
subst 18324 18325 18289 18330 18334
= 18318 193
+ 18312 1
+ 18109 5
= 18337 18338
+ 523 1
+ 18219 5
= 18340 18341
all 18342
spec 29 59 2429
spec 18343 1 18344
spec 18339 5 18345
refl 18316
law 18347
subst 18336 18315 18320 18346 18348
subst 18319 18321 18289 18335 18349
addS 60 5
law 18351
subst 18314 18316 18289 18350 18352
= 18309 17281
subst 18354 58 60 2429 16011
subst 18310 18311 18289 18353 18355
mulS 6 1
law 18357
subst 18308 16009 18289 18356 18358
intro 18359
gen 18360
mp 18292 18306 18361
gen 18362
mp 63 18287 18363
intro 18364
* 51 193
= 18366 193
imp 56 18367
all 18368
* 51 0
= 18370 0
ind 56
mul0 51
law 18373
mp 18371 18372 18374
* 51 6
= 18376 1
+ 55 51
+ 244 51
= 18379 1
+ 55 0
s 18381
+ 244 0
s 18383
= 18384 1
s 55
= 245 193
refl 18386
law 18388
subst 18387 55 1 2429 18389
= 18384 193
add0 55
law 18392
refl 18382
law 18394
subst 18391 18381 55 18393 18395
subst 18385 18386 193 18390 18396
addS 55 0
law 18398
subst 18380 18382 193 18397 18399
mulS 51 1
law 18401
subst 18377 18378 193 18400 18402
intro 18403
gen 18404
mp 18369 18375 18405
mp 57 18365 18406
intro 18407
= 11695 1
+ 6512 1
+ 18064 5
= 18411 1
= 18411 13
refl 18410
law 18414
subst 18413 6512 0 18069 18415
subst 18412 2 1 18040 18416
mulS 1 0
law 18418
subst 18409 18410 1 18417 18419
gen 18420
mp 54 18408 18421
intro 18422
* 0 193
= 18424 0
imp 49 18425
all 18426
* 0 0
= 18428 0
ind 49
mul0 0
law 18431
mp 18429 18430 18432
* 0 6
= 18434 1
+ 48 0
+ 3316 0
= 18437 1
add0 48
law 18439
subst 18438 48 0 2429 18440
mulS 0 1
law 18442
subst 18435 18436 0 18441 18443
intro 18444
gen 18445
mp 18427 18433 18446
mp 50 18423 18447
intro 18448
= 113 25
imp 18450 7198
= 128 8
imp 18452 16758
all 18453
spec 40 17 2429
spec 18454 5 18455
spec 18451 1 18456
= 135 1
= 17334 1
spec 14 5 14248
subst 18459 13 8 18460 2429
subst 18458 42 8 18461 17370
mp 36 18457 18462
intro 18463
gen 18464
gen 18465
gen 18466
mp 47 18449 18467
intro 18468
+ 17 193
= 18470 17028
imp 18471 37
imp 38 18472
all 18473
= 14222 14252
imp 18475 104
ind 38
subst 18020 14252 1 14256 2429
subst 7059 14222 1 18478 17293
intro 18479
mp 18476 18477 18480
= 17329 9
inj 25 8
law 18483
+ 112 6
= 18485 1
subst 18486 17028 9 17048 2429
= 1 18485
addS 17 1
law 18489
refl 18470
law 18491
subst 18488 18470 17329 18490 18492
subst 17332 18470 9 18487 18493
mp 18482 18484 18494
mp 36 2429 18495
intro 18496
intro 18497
gen 18498
mp 18474 18481 18499
gen 18500
gen 18501
mp 41 18469 18502
intro 18503
+ 112 18
= 18505 1
+ 18132 5
= 18507 1
+ 11653 1
+ 17 112
+ 18510 1
= 18511 12376
spec 11602 17 11603
spec 18512 1 18513
= 18507 13
spec 3208 5 3209
refl 19
law 18517
subst 18515 18 11653 18516 18518
subst 18508 18509 31 18514 18519
= 1 18507
+ 18132 1
= 18522 12375
spec 12400 5 12401
spec 18523 1 18524
subst 18521 19 20 18525 18518
subst 18506 19 31 18520 18526
gen 18527
gen 18528
gen 18529
mp 35 18504 18530
intro 18531
+ 17 13
+ 135 17
= 1 18534
spec 12400 1 12401
spec 11601 5 18536
refl 26
law 18538
subst 18535 26 18533 18537 18539
= 18505 113
refl 20
law 18542
subst 18541 8 13 11899 18543
subst 18506 18533 26 18540 18544
subst 18508 20 26 18545 18525
gen 18546
gen 18547
gen 18548
mp 30 18532 18549
intro 18550
+ 18 193
+ 17 17028
= 18552 18553
imp 21 18554
all 18555
+ 8 0
+ 5 14252
= 18557 18558
ind 21
+ 18 0
= 18561 1
= 18 25
= 1 14222
refl 14252
law 18565
subst 18564 14252 1 14256 18566
refl 8
law 18568
subst 18563 1 14252 18567 18569
add0 8
law 18571
subst 18562 8 18558 18570 18572
mp 18559 18560 18573
+ 18132 6
= 18575 1
s 19
s 18507
= 18578 1
s 20
s 18505
= 18581 1
+ 17 9
+ 112 17043
= 18584 113
refl 18583
law 18586
subst 18585 9 17028 17051 18587
= 1 18584
addS 17 8
law 18590
subst 18589 18583 18580 18591 18587
subst 18582 18583 18553 18588 18592
= 18578 193
refl 18577
law 18595
subst 18594 19 20 2429 18596
subst 18579 18580 18553 18593 18597
addS 18 1
law 18599
subst 18576 18577 18553 18598 18600
intro 18601
gen 18602
mp 18556 18574 18603
gen 18604
gen 18605
mp 24 18551 18606
intro 18607
= 17028 14194
imp 14 18609
all 18610
= 14252 2
ind 14
+ 0 5
= 1 18614
refl 2
law 18616
subst 18615 2 1 18040 18617
subst 18018 1 2 18618 14256
mp 18612 18613 18619
s 13
= 1 14197
spec 11 1 2429
spec 10 5 18623
subst 18622 14194 18621 18624 14268
= 17043 193
refl 9
law 18627
subst 18626 8 13 2429 18628
subst 17044 18621 14194 18625 18629
subst 17289 9 14194 18630 17048
intro 18631
gen 18632
mp 18611 18620 18633
gen 18634
mp 16 18608 18635
intro 18636
+ 6 193
s 17028
= 18638 18639
imp 10 18640
all 18641
+ 193 0
= 18643 14253
ind 10
+ 6 0
= 18646 1
subst 17230 1 14252 18567 17252
add0 193
law 18649
subst 18647 193 14253 18648 18650
mp 18644 18645 18651
+ 168 6
= 18653 1
s 7
s 14200
= 18656 1
s 9
s 17043
= 18659 193
refl 18658
law 18661
subst 18660 9 17028 17051 18662
= 18656 193
refl 18655
law 18665
subst 18664 7 9 2429 18666
subst 18657 18658 18639 18663 18667
addS 6 1
law 18669
subst 18654 18655 18639 18668 18670
intro 18671
gen 18672
mp 18642 18652 18673
gen 18674
mp 12 18637 18675
intro 18676
+ 0 193
= 18678 193
imp 3 18679
all 18680
+ 0 0
= 18682 0
ind 3
add0 0
law 18685
mp 18683 18684 18686
+ 0 6
= 18688 1
s 2
s 18614
= 18691 193
refl 18690
law 18693
subst 18692 2 1 2429 18694
addS 0 1
law 18696
subst 18689 18690 193 18695 18697
intro 18698
gen 18699
mp 18681 18687 18700
mp 4 18677 18701"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 * n1)) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 * n1)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 * n1)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 * n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 * n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 * n1)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n0 * n1)) → False)) → False) → (((Nat.succ 0) + n3) = (n0 * n1))) → ((((∀ n6 : Nat, ((((n0 * n1) + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n4) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = n4) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n4 + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n4 + n6) = n3) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n4) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n0 * n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((n1 = 0) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 * n1)) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 * n1))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 * n1)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 * n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 * n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 * n1)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n0 * n1))) → (((Nat.succ 0) + n3) = (n0 * n1))) ∧ ((∃ n6 : Nat, (((n0 * n1) + n6) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n4) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n4 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n3) + n6) = n4)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n4 + n6) = n3)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n4 + n6) = n3) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n4)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n4) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n4) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (n2 = (n0 * n5))))))))))))) :=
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
