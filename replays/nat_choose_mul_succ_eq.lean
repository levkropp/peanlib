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
  peanis_table% "v n5
s 0
v n0
+ 1 2
v n4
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
v n7
v n3
+ 19 20
v n8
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
v n13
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
= 4 59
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
= 4 78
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
v n11
s 90
* 91 27
s 92
= 3 93
imp 94 6
all 95
imp 96 6
* 2 93
+ 98 0
= 10 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 97 104
imp 105 6
imp 106 6
imp 89 107
imp 108 6
imp 109 6
imp 42 110
imp 111 6
imp 112 6
all 113
imp 114 6
imp 115 6
all 116
imp 117 6
v n12
= 44 119
imp 120 6
all 121
imp 122 6
imp 123 86
all 124
all 125
s 4
+ 127 2
v n10
s 129
* 130 27
s 131
= 128 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 4
= 10 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 145 6
imp 126 146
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
= 44 22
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
imp 118 205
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
+ 0 24
s 227
+ 228 2
= 229 4
imp 230 6
all 231
imp 232 6
= 27 11
imp 233 234
= 14 227
imp 236 6
all 237
imp 238 6
+ 22 24
= 21 240
+ 45 24
= 44 242
imp 243 6
all 244
imp 245 6
imp 246 86
all 247
all 248
+ 90 24
s 250
* 251 27
s 252
= 3 253
imp 254 6
all 255
imp 256 6
* 2 253
+ 258 0
= 10 259
imp 260 6
all 261
imp 262 6
imp 263 6
imp 257 264
imp 265 6
imp 266 6
imp 249 267
imp 268 6
imp 269 6
imp 42 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
* 196 0
= 279 10
imp 280 6
imp 195 281
imp 282 6
imp 283 6
imp 157 284
imp 285 6
imp 286 6
imp 278 287
imp 288 6
imp 289 6
imp 241 290
imp 291 6
imp 292 6
all 293
imp 294 6
imp 295 6
all 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 239 304
imp 305 6
imp 235 306
imp 307 6
+ 20 2
+ 4 24
= 309 310
imp 239 311
+ 227 2
= 313 4
imp 314 6
all 315
imp 316 6
= 2 11
imp 317 318
imp 319 6
imp 312 320
imp 321 6
* 10 310
= 323 196
imp 322 324
imp 308 325
imp 226 326
all 327
all 328
all 329
all 330
all 331"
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
imp 1251 1176
imp 1146 1519
imp 1249 1520
imp 1214 1521
imp 1178 1522
all 1523
all 1524
all 1525
all 1526
all 1527
all 1528
all 1529
= 18 112
imp 1305 191
imp 1372 1272
imp 1533 89
imp 1534 89
imp 1348 1535
imp 1536 89
imp 1537 89
imp 1313 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1311 1552
imp 1553 89
imp 1532 1554
imp 1555 89
= 637 17
imp 1557 89
all 1558
imp 1559 89
imp 1560 191
= 25 127
imp 1562 89
all 1563
imp 1564 89
= 1177 597
imp 1348 1275
imp 1567 89
imp 1568 89
imp 1566 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1565 1583
imp 1584 89
imp 1561 1585
imp 1586 89
imp 1556 1587
imp 1531 1588
all 1589
all 1590
all 1591
all 1592
= 1046 127
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
+ 127 51
* 17 1599
= 1600 59
hyp
= 128 446
imp 1603 89
all 1604
+ 848 1
= 1606 5
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
= 8 590
imp 1612 89
all 1613
imp 1614 89
imp 1611 1615
spec 240 127 1602
spec 1616 112 1617
mp 1598 1618 1602
+ 446 51
* 112 1620
= 1621 69
+ 590 51
* 127 1623
= 1624 1
* 638 112
* 848 127
= 1627 1
* 112 6
= 1629 335
+ 127 193
+ 127 5
= 1631 1632
+ 1 6
= 1634 42
= 6 17
imp 1635 1636
+ 1 168
= 1638 13
= 168 5
imp 1639 1640
all 1641
spec 46 193 1602
spec 1642 5 1643
spec 1637 127 1644
+ 446 6
= 1646 1
+ 446 17
= 1 1648
+ 446 1
= 1650 1623
imp 1651 89
all 1652
imp 1653 89
= 1632 1620
imp 1654 1655
+ 1623 1
= 1657 446
imp 1658 89
all 1659
imp 1660 89
imp 1661 1306
imp 1662 89
imp 1656 1663
mp 1656 1602 1602
intro 1665
intro 1666
mp 1664 1602 1667
intro 1668
dne 1669
= 1030 1623
imp 1671 89
all 1672
imp 1673 89
= 1650 590
imp 1675 89
all 1676
imp 1677 89
+ 597 1
= 1679 5
imp 1680 89
all 1681
imp 1682 89
= 1030 5
imp 1684 89
all 1685
imp 1686 89
imp 1683 1687
imp 1034 1688
= 1679 17
imp 1690 89
all 1691
imp 1692 89
imp 108 1683
imp 1693 1694
all 1695
spec 125 127 1602
spec 1696 446 1697
spec 1689 1620 1698
= 1606 446
imp 1700 89
all 1701
imp 1702 89
imp 1703 89
= 1023 5
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
= 8 597
imp 1710 89
all 1711
imp 1712 89
imp 1709 1713
spec 240 446 1602
spec 1714 127 1715
mp 1704 1716 1602
mp 1678 1699 1717
= 1620 1620
spec 1672 51 1602
refl 1620
law 1721
mp 1719 1720 1722
intro 1723
mp 1674 1718 1724
mp 1654 1670 1725
refl 1632
law 1727
subst 1649 1632 1620 1726 1728
+ 1 51
= 1646 1730
= 1 590
= 1 553
refl 128
law 1734
subst 1733 128 446 1602 1735
refl 446
law 1737
subst 1732 446 128 1736 1738
+ 1 127
+ 51 1740
+ 128 51
+ 553 51
= 1 1743
= 1743 1
+ 1740 51
+ 5 446
+ 1747 51
= 1748 1
+ 51 127
+ 1 1750
+ 5 313
+ 51 8
= 1752 1753
spec 34 1 1602
spec 33 51 1755
spec 1754 127 1756
+ 1 1599
+ 5 1620
= 1759 8
+ 1 446
= 1650 1761
spec 15 127 1602
spec 1762 51 1763
refl 1758
law 1765
subst 1760 1599 1750 1764 1766
+ 1747 1
+ 5 1650
= 1768 1769
spec 23 1 1602
spec 22 127 1771
spec 1770 51 1772
subst 1749 1758 1751 1767 1773
subst 1749 1751 1741 1757 1774
= 1743 1730
spec 1762 1 1763
refl 1742
law 1778
subst 1776 128 1740 1777 1779
subst 1745 1746 1741 1775 1780
subst 1744 1742 1741 1781 1779
+ 127 313
+ 51 5
+ 446 1784
= 1785 1
+ 51 128
+ 51 553
= 1788 313
refl 1787
law 1790
subst 1789 128 1740 1777 1791
+ 446 313
+ 51 1650
= 1793 1794
+ 590 8
+ 5 1030
= 1796 1797
all 1798
spec 34 127 1602
spec 1799 51 1800
spec 1795 1 1801
subst 1786 1787 1741 1792 1802
= 1646 1650
= 6 1
spec 15 1 1602
spec 14 51 1806
+ 5 51
= 1 1808
= 1808 1
+ 1 0
s 1811
+ 5 0
s 1813
= 1814 193
add0 1
law 1816
refl 1812
law 1818
subst 1815 1811 1 1817 1819
addS 1 0
law 1821
subst 1810 1812 193 1820 1822
refl 1730
law 1824
subst 1809 1730 193 1823 1825
subst 1805 1730 313 1807 1826
refl 1631
law 1828
subst 1804 193 313 1827 1829
subst 1647 1783 1741 1803 1830
subst 1647 1741 1742 1782 1831
subst 1731 128 446 1739 1832
subst 1647 1620 1632 1729 1833
mp 1633 1645 1834
refl 220
law 1836
subst 1630 193 5 1835 1837
s 848
+ 1839 1
= 1840 6
imp 1841 89
all 1842
imp 1843 89
= 17 0
imp 1844 1845
= 7 848
imp 1847 89
all 1848
imp 1849 89
+ 636 112
= 1851 1187
s 1076
= 169 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 297
all 1858
all 1859
s 1085
* 1861 5
s 1862
= 1046 1863
imp 1864 89
all 1865
imp 1866 89
* 1 1863
+ 1868 446
= 17 1869
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
imp 1867 1874
imp 1875 89
imp 1876 89
imp 1860 1877
imp 1878 89
imp 1879 89
imp 258 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
= 169 1187
imp 1889 89
all 1890
imp 1891 89
imp 1892 297
all 1893
all 1894
s 1022
* 1896 5
s 1897
= 637 1898
imp 1899 89
all 1900
imp 1901 89
* 1 1898
+ 1903 127
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1902 1909
imp 1910 89
imp 1911 89
imp 1895 1912
imp 1913 89
imp 1914 89
imp 258 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
* 59 590
= 1924 17
imp 1925 89
imp 1146 1926
imp 1927 89
imp 1928 89
imp 1923 1929
imp 1930 89
imp 1931 89
imp 1888 1932
imp 1933 89
imp 1934 89
imp 1852 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1850 1949
imp 1950 89
imp 1846 1951
imp 1952 89
= 112 0
imp 1610 1954
+ 127 112
= 1956 798
= 1046 1087
imp 1958 89
all 1959
imp 1960 89
+ 1092 446
= 17 1962
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
imp 1961 1967
imp 1968 89
imp 1969 89
imp 1083 1970
imp 1971 89
imp 1972 89
imp 258 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1978 89
all 1979
imp 1980 89
= 169 798
imp 1982 89
all 1983
imp 1984 89
imp 1985 297
all 1986
all 1987
* 1022 5
s 1989
= 637 1990
imp 1991 89
all 1992
imp 1993 89
* 1 1990
+ 1995 127
= 17 1996
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
imp 1994 2001
imp 2002 89
imp 2003 89
imp 1988 2004
imp 2005 89
imp 2006 89
imp 258 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
* 59 597
= 2016 17
imp 2017 89
imp 1146 2018
imp 2019 89
imp 2020 89
imp 2015 2021
imp 2022 89
imp 2023 89
imp 1981 2024
imp 2025 89
imp 2026 89
imp 1957 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
imp 1615 2041
imp 2042 89
imp 1955 2043
imp 2044 89
= 1023 17
imp 2046 89
all 2047
imp 2048 89
imp 2049 1028
= 25 597
imp 2051 89
all 2052
imp 2053 89
= 1177 1036
imp 1249 1152
imp 2056 89
imp 2057 89
imp 1075 2058
imp 2059 89
imp 2060 89
imp 2055 2061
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
imp 2072 89
all 2073
imp 2074 89
imp 2054 2075
imp 2076 89
imp 2050 2077
imp 2078 89
+ 1896 1
= 2080 168
imp 2081 89
all 2082
imp 2083 89
imp 2084 191
= 169 1022
imp 2086 89
all 2087
imp 2088 89
+ 638 112
= 2090 1321
s 1038
= 169 2092
imp 2093 89
all 2094
imp 2095 89
imp 2096 297
all 2097
all 2098
s 1048
* 2100 5
s 2101
= 1046 2102
imp 2103 89
all 2104
imp 2105 89
* 1 2102
+ 2107 446
= 17 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
imp 2106 2113
imp 2114 89
imp 2115 89
imp 2099 2116
imp 2117 89
imp 2118 89
imp 258 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
= 169 1321
imp 2128 89
all 2129
imp 2130 89
imp 2131 297
all 2132
all 2133
s 1222
* 2135 5
s 2136
= 637 2137
imp 2138 89
all 2139
imp 2140 89
* 1 2137
+ 2142 127
= 17 2143
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
imp 2141 2148
imp 2149 89
imp 2150 89
imp 2134 2151
imp 2152 89
imp 2153 89
imp 258 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 1272
imp 2163 89
imp 2164 89
imp 2127 2165
imp 2166 89
imp 2167 89
imp 2091 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2173 89
all 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 2089 2182
imp 2183 89
imp 2085 2184
imp 2185 89
* 1 6
= 1627 2187
imp 2186 2188
imp 2079 2189
+ 1222 1
= 2191 112
imp 2192 89
all 2193
imp 2194 89
imp 2195 1306
= 113 765
imp 2197 89
all 2198
imp 2199 89
= 1312 1179
v n16
= 169 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 297
all 2207
all 2208
* 1853 5
s 2210
= 1046 2211
imp 2212 89
all 2213
imp 2214 89
* 1 2211
+ 2216 446
= 17 2217
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
imp 2215 2222
imp 2223 89
imp 2224 89
imp 2209 2225
imp 2226 89
imp 2227 89
imp 258 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 1381
imp 2237 89
imp 2238 89
imp 2201 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 2200 2253
imp 2254 89
imp 2196 2255
imp 2256 89
+ 2135 1
= 2258 380
imp 2259 89
all 2260
imp 2261 89
imp 2262 191
= 740 1222
imp 2264 89
all 2265
imp 2266 89
= 1413 1450
s 2202
= 169 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 297
all 2274
all 2275
s 1853
* 2277 5
s 2278
= 1046 2279
imp 2280 89
all 2281
imp 2282 89
* 1 2279
+ 2284 446
= 17 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2283 2290
imp 2291 89
imp 2292 89
imp 2276 2293
imp 2294 89
imp 2295 89
imp 258 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 1488
imp 2305 89
imp 2306 89
imp 2268 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2267 2321
imp 2322 89
imp 2263 2323
imp 2324 89
= 1989 1511
imp 2325 2326
imp 2257 2327
all 2328
+ 1187 1
= 2330 112
imp 2331 89
all 2332
imp 2333 89
imp 2334 1306
= 113 798
imp 2336 89
all 2337
imp 2338 89
= 1312 1084
v n17
= 169 2341
imp 2342 89
all 2343
imp 2344 89
imp 2345 297
all 2346
all 2347
* 2092 5
s 2349
= 1046 2350
imp 2351 89
all 2352
imp 2353 89
* 1 2350
+ 2355 446
= 17 2356
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
imp 2354 2361
imp 2362 89
imp 2363 89
imp 2348 2364
imp 2365 89
imp 2366 89
imp 258 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
all 2373
imp 2374 89
imp 2375 1381
imp 2376 89
imp 2377 89
imp 2340 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2339 2392
imp 2393 89
imp 2335 2394
imp 2395 89
+ 1458 1
= 2397 380
imp 2398 89
all 2399
imp 2400 89
imp 2401 191
= 740 1187
imp 2403 89
all 2404
imp 2405 89
= 1413 1085
s 2341
= 169 2408
imp 2409 89
all 2410
imp 2411 89
imp 2412 297
all 2413
all 2414
s 2092
* 2416 5
s 2417
= 1046 2418
imp 2419 89
all 2420
imp 2421 89
* 1 2418
+ 2423 446
= 17 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2422 2429
imp 2430 89
imp 2431 89
imp 2415 2432
imp 2433 89
imp 2434 89
imp 258 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 1488
imp 2444 89
imp 2445 89
imp 2407 2446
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
imp 2406 2460
imp 2461 89
imp 2402 2462
imp 2463 89
= 1223 1511
imp 2464 2465
imp 2396 2466
all 2467
all 2468
spec 1517 446 1602
spec 2469 1 2470
spec 2329 112 2471
spec 2190 17 2472
imp 1703 1954
+ 765 112
= 2475 798
= 169 1047
imp 2477 89
all 2478
imp 2479 89
imp 2480 297
all 2481
all 2482
* 1450 5
s 2484
= 637 2485
imp 2486 89
all 2487
imp 2488 89
* 1 2485
+ 2490 127
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2489 2496
imp 2497 89
imp 2498 89
imp 2483 2499
imp 2500 89
imp 2501 89
imp 258 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 2021
imp 2511 89
imp 2512 89
imp 1981 2513
imp 2514 89
imp 2515 89
imp 2476 2516
imp 2517 89
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
all 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 1678 2530
imp 2531 89
imp 2474 2532
imp 2533 89
= 553 590
imp 1027 191
imp 1112 1272
imp 2537 89
imp 2538 89
imp 1075 2539
imp 2540 89
imp 2541 89
imp 1037 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
all 2554
imp 2555 89
imp 1034 2556
imp 2557 89
imp 2536 2558
imp 2559 89
imp 2049 191
imp 1075 1275
imp 2562 89
imp 2563 89
imp 2055 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
all 2576
imp 2577 89
imp 2054 2578
imp 2579 89
imp 2561 2580
imp 2581 89
imp 2560 2582
imp 2535 2583
+ 590 5
= 2585 597
= 2191 597
imp 2587 89
all 2588
imp 2589 89
imp 2590 191
= 1679 765
imp 2592 89
all 2593
imp 2594 89
+ 1036 112
= 2596 1179
= 637 1050
imp 2598 89
all 2599
imp 2600 89
+ 1055 127
= 17 2602
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
imp 2601 2607
imp 2608 89
imp 2609 89
imp 1045 2610
imp 2611 89
imp 2612 89
imp 258 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
all 2619
imp 2620 89
imp 2621 1272
imp 2622 89
imp 2623 89
imp 2236 2624
imp 2625 89
imp 2626 89
imp 2597 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2595 2641
imp 2642 89
imp 2591 2643
imp 2644 89
= 2191 17
imp 2646 89
all 2647
imp 2648 89
imp 2649 191
= 25 765
imp 2651 89
all 2652
imp 2653 89
= 1177 1179
imp 2236 1275
imp 2656 89
imp 2657 89
imp 2655 2658
imp 2659 89
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2654 2672
imp 2673 89
imp 2650 2674
imp 2675 89
imp 2645 2676
imp 2586 2677
all 2678
= 18 765
imp 2334 191
imp 2375 1535
imp 2682 89
imp 2683 89
imp 2340 2684
imp 2685 89
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
all 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2339 2698
imp 2699 89
imp 2681 2700
imp 2701 89
= 2330 17
imp 2703 89
all 2704
imp 2705 89
imp 2706 191
= 25 798
imp 2708 89
all 2709
imp 2710 89
= 1177 1084
imp 2375 1275
imp 2713 89
imp 2714 89
imp 2712 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2711 2729
imp 2730 89
imp 2707 2731
imp 2732 89
imp 2702 2733
imp 2680 2734
all 2735
all 2736
spec 1592 446 1602
spec 2737 127 2738
spec 2679 1 2739
spec 2584 112 2740
mp 1603 2741 1602
mp 2534 2742 1602
mp 2045 2473 2743
= 1840 446
imp 2745 89
all 2746
imp 2747 89
imp 2748 1845
= 1650 848
imp 2750 89
all 2751
imp 2752 89
= 2475 1187
imp 2510 1929
imp 2755 89
imp 2756 89
imp 1888 2757
imp 2758 89
imp 2759 89
imp 2754 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2753 2774
imp 2775 89
imp 2749 2776
imp 2777 89
= 1631 638
= 1646 848
= 2080 590
imp 2781 89
all 2782
imp 2783 89
imp 2784 191
= 1030 1022
imp 2786 89
all 2787
imp 2788 89
= 1035 1321
imp 2127 2539
imp 2791 89
imp 2792 89
imp 2790 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
all 2805
imp 2806 89
imp 2789 2807
imp 2808 89
imp 2785 2809
imp 2810 89
imp 2811 2186
imp 2780 2812
= 2585 1022
= 2258 597
imp 2815 89
all 2816
imp 2817 89
imp 2818 191
= 1679 1222
imp 2820 89
all 2821
imp 2822 89
= 2596 1450
imp 2304 2624
imp 2825 89
imp 2826 89
imp 2824 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2823 2841
imp 2842 89
imp 2819 2843
imp 2844 89
= 2258 17
imp 2846 89
all 2847
imp 2848 89
imp 2849 191
= 25 1222
imp 2851 89
all 2852
imp 2853 89
= 1177 1450
imp 2304 1275
imp 2856 89
imp 2857 89
imp 2855 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2854 2872
imp 2873 89
imp 2850 2874
imp 2875 89
imp 2845 2876
imp 2814 2877
all 2878
= 18 1222
= 2397 112
imp 2881 89
all 2882
imp 2883 89
imp 2884 191
= 113 1187
imp 2886 89
all 2887
imp 2888 89
= 1312 1085
imp 2443 1535
imp 2891 89
imp 2892 89
imp 2890 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2889 2907
imp 2908 89
imp 2885 2909
imp 2910 89
= 2397 17
imp 2912 89
all 2913
imp 2914 89
imp 2915 191
= 25 1187
imp 2917 89
all 2918
imp 2919 89
= 1177 1085
imp 2443 1275
imp 2922 89
imp 2923 89
imp 2921 2924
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
imp 2920 2938
imp 2939 89
imp 2916 2940
imp 2941 89
imp 2911 2942
imp 2880 2943
all 2944
all 2945
spec 1592 638 1602
spec 2946 127 2947
spec 2879 193 2948
spec 2813 17 2949
s 128
s 553
= 2952 193
refl 2951
law 2954
subst 2953 128 446 1602 2955
= 1 2952
= 2952 1
s 1740
= 1 1748
+ 1740 0
s 2961
+ 1747 0
s 2963
= 2964 193
add0 1740
law 2966
refl 2962
law 2968
subst 2965 2961 1740 2967 2969
addS 1740 0
law 2971
subst 1749 2962 2959 2970 2972
refl 1746
law 2974
subst 2960 1746 2959 2973 2975
subst 2953 128 1740 1777 2955
subst 2958 2959 1746 2976 2977
subst 2958 1746 1741 1775 2978
subst 2957 2951 1741 2979 2955
subst 1647 1741 2951 2980 1831
subst 1647 2951 638 2956 2981
mp 2779 2950 2982
= 7 590
imp 2984 89
all 2985
imp 2986 89
imp 2987 1954
= 1035 127
= 1046 1990
imp 2990 89
all 2991
imp 2992 89
+ 1995 446
= 17 2994
imp 2995 89
all 2996
imp 2997 89
imp 2998 89
imp 2993 2999
imp 3000 89
imp 3001 89
imp 1988 3002
imp 3003 89
imp 3004 89
imp 258 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 1112 2021
imp 3014 89
imp 3015 89
imp 3013 3016
imp 3017 89
imp 3018 89
imp 2989 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 1687 3033
imp 3034 89
imp 2988 3035
imp 3036 89
= 1623 1
+ 51 446
= 1 848
= 848 1
+ 1 590
= 1030 3042
spec 15 446 1602
spec 3043 51 3044
= 1 1623
+ 446 0
s 3047
+ 590 0
s 3049
= 3050 193
add0 446
law 3052
refl 3048
law 3054
subst 3051 3047 446 3053 3055
addS 446 0
law 3057
subst 3038 3048 638 3056 3058
subst 3046 1620 638 3059 1722
subst 3041 1620 3039 3045 3060
refl 638
law 3062
subst 3040 638 3039 3061 3063
subst 3038 3039 638 3064 3045
subst 3037 1620 638 3065 1602
mp 2778 2983 3066
mp 1953 2744 3067
subst 1628 220 69 1838 3068
* 112 446
+ 112 3070
= 1 1627
* 3039 112
+ 51 590
* 3074 127
= 3075 1
* 51 112
* 446 112
+ 3077 3078
* 51 127
* 590 127
+ 3080 3081
= 3082 1
+ 112 3078
+ 127 3081
= 3085 128
* 590 1
* 1 590
= 3087 3088
spec 66 446 1602
spec 3089 112 3090
refl 3084
law 3092
subst 3086 3078 3070 3091 3093
+ 1 3081
= 3082 3095
spec 56 112 1602
refl 3079
law 3098
subst 3096 3077 112 3097 3099
subst 3083 3084 3071 3094 3100
* 3074 1
+ 55 3087
= 3102 3103
* 1784 1
+ 55 59
= 3105 3106
all 3107
spec 80 51 1602
spec 3108 446 3109
spec 3104 112 3110
subst 3076 3079 3071 3101 3111
* 1 127
= 1627 3113
refl 1626
law 3115
subst 3114 638 3039 3061 3116
subst 1628 3073 3071 3112 3117
subst 3072 1626 3071 3118 3116
* 112 3039
* 127 3074
= 3121 1
* 112 51
+ 3123 3070
* 127 51
* 127 590
+ 3125 3126
+ 1 3126
= 3127 3128
spec 53 112 1602
refl 3124
law 3131
subst 3129 3123 112 3130 3132
* 127 313
* 127 1
+ 3125 3135
= 3134 3136
* 446 8
* 446 5
* 446 1
+ 3139 3140
= 3138 3141
all 3142
spec 74 112 1602
spec 3143 51 3144
spec 3137 446 3145
subst 3122 3124 3071 3133 3146
= 1624 3135
refl 1621
law 3149
subst 3148 1620 3039 3045 3150
subst 1625 3120 3071 3147 3151
subst 1625 3071 1626 3119 3152
subst 1625 1626 69 3069 3153
mp 1622 1602 3154
intro 3155
gen 3156
mp 1605 1619 3157
intro 3158
dne 3159
mp 1601 1602 3160
intro 3161
* 1 1620
= 3163 69
= 1 112
imp 1597 1845
imp 1605 89
+ 597 112
= 3168 765
= 1046 2485
imp 3170 89
all 3171
imp 3172 89
+ 2490 446
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3173 3179
imp 3180 89
imp 3181 89
imp 2483 3182
imp 3183 89
imp 3184 89
imp 258 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
= 637 1323
imp 3194 89
all 3195
imp 3196 89
+ 1328 127
= 17 3198
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
imp 3197 3203
imp 3204 89
imp 3205 89
imp 1320 3206
imp 3207 89
imp 3208 89
imp 258 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 1929
imp 3218 89
imp 3219 89
imp 3193 3220
imp 3221 89
imp 3222 89
imp 3169 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3167 3237
imp 3238 89
imp 3166 3239
imp 3240 89
imp 1703 191
imp 2510 1272
imp 3243 89
imp 3244 89
imp 1981 3245
imp 3246 89
imp 3247 89
imp 2476 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 1678 3262
imp 3263 89
imp 3242 3264
imp 3265 89
imp 3266 191
imp 1703 3267
imp 2582 191
imp 2049 3269
all 3270
spec 1300 127 1602
spec 3271 112 3272
spec 3268 17 3273
mp 1597 3274 1602
mp 3241 3275 1602
refl 17
law 3277
subst 3165 17 0 3276 3278
* 0 1620
= 3280 70
= 1 5
+ 1620 1
= 3283 127
imp 3284 89
all 3285
imp 3286 89
= 128 1620
imp 3288 89
all 3289
imp 3290 89
= 113 1599
imp 3291 3292
imp 3287 191
imp 3294 89
imp 3293 3295
mp 3294 1602 1602
intro 3297
intro 3298
mp 3296 1602 3299
intro 3300
dne 3301
= 8 446
imp 3303 89
all 3304
imp 3305 89
= 638 1
= 1 1620
refl 1599
law 3309
subst 3308 1599 1750 1764 3310
= 1620 1
+ 127 0
s 3313
= 3048 193
add0 127
law 3316
refl 3314
law 3318
subst 3315 3313 127 3317 3319
addS 127 0
law 3321
subst 3312 3314 636 3320 3322
subst 3308 1599 636 3323 3310
subst 3307 1599 1750 1764 3324
subst 3307 1750 1599 3311 3325
subst 3306 636 1599 3326 1602
mp 3287 3302 3327
refl 1
law 3329
subst 3282 1 0 3328 3330
= 3280 1
* 5 0
* 17 0
= 1 3334
mul0 5
law 3336
refl 3333
law 3338
subst 3335 3333 0 3337 3339
* 0 1750
spec 49 1750 1602
= 3280 48
* 0 1599
refl 3344
law 3345
subst 3343 1599 1750 1764 3346
subst 3332 3341 0 3342 3347
subst 3332 0 3333 3340 3348
subst 3281 0 1 3331 3349
subst 3164 0 17 3279 3350
mp 1601 1602 3351
intro 3352
mp 1598 3162 3353
intro 3354
dne 3355
intro 3356
intro 3357
intro 3358
gen 3359
gen 3360
gen 3361
gen 3362
gen 3363
intro 3364
= 740 1990
imp 3366 89
all 3367
imp 3368 89
+ 1995 112
= 17 3370
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
imp 3369 3375
imp 3376 89
imp 3377 89
imp 1988 3378
imp 3379 89
imp 3380 89
imp 258 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
spec 892 112 1602
= 1046 112
imp 3393 89
all 3394
imp 3395 89
imp 3396 1306
= 113 446
imp 3398 89
all 3399
imp 3400 89
= 1312 765
imp 3193 1381
imp 3403 89
imp 3404 89
imp 3402 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3401 3419
imp 3420 89
imp 3397 3421
imp 3422 89
= 1606 127
imp 3424 89
all 3425
imp 3426 89
imp 3427 1845
= 128 590
imp 3429 89
all 3430
imp 3431 89
= 3168 798
imp 1981 3220
imp 3434 89
imp 3435 89
imp 3433 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3432 3450
imp 3451 89
imp 3428 3452
imp 3453 89
= 1023 446
imp 3455 89
all 3456
imp 3457 89
imp 3458 1954
= 1650 597
imp 3460 89
all 3461
imp 3462 89
= 2475 1036
imp 1075 2513
imp 3465 89
imp 3466 89
imp 3464 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3463 3481
imp 3482 89
imp 3459 3483
imp 3484 89
* 64 112
= 3486 17
+ 127 446
= 3488 590
+ 446 590
= 3490 597
= 1606 1323
imp 3492 89
all 3493
imp 3494 89
+ 1328 590
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3495 3501
imp 3502 89
imp 3503 89
imp 1320 3504
imp 3505 89
imp 3506 89
imp 258 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
= 740 1189
imp 3516 89
all 3517
imp 3518 89
+ 1194 112
= 17 3520
imp 3521 89
all 3522
imp 3523 89
imp 3524 89
imp 3519 3525
imp 3526 89
imp 3527 89
imp 1186 3528
imp 3529 89
imp 3530 89
imp 258 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
= 1250 112
= 2191 590
imp 3541 89
all 3542
imp 3543 89
imp 3544 1028
= 1030 765
imp 3546 89
all 3547
imp 3548 89
= 1035 1179
imp 2236 1155
imp 3551 89
imp 3552 89
imp 3550 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
all 3562
imp 3563 89
imp 3564 89
all 3565
imp 3566 89
imp 3549 3567
imp 3568 89
imp 3545 3569
imp 3570 89
imp 3540 3571
imp 3539 3572
imp 1249 3573
imp 3515 3574
imp 3491 3575
+ 590 597
= 3577 765
= 1023 2485
imp 3579 89
all 3580
imp 3581 89
+ 2490 597
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3582 3588
imp 3589 89
imp 3590 89
imp 2483 3591
imp 3592 89
imp 3593 89
imp 258 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
= 740 1323
imp 3603 89
all 3604
imp 3605 89
+ 1328 112
= 17 3607
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
imp 3606 3612
imp 3613 89
imp 3614 89
imp 1320 3615
imp 3616 89
imp 3617 89
imp 258 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
= 1373 127
= 2330 597
imp 3628 89
all 3629
imp 3630 89
= 446 0
imp 3631 3632
= 1679 798
imp 3634 89
all 3635
imp 3636 89
= 2596 1084
* 59 798
= 3639 17
imp 3640 89
imp 1146 3641
imp 3642 89
imp 3643 89
imp 2621 3644
imp 3645 89
imp 3646 89
imp 2375 3647
imp 3648 89
imp 3649 89
imp 3638 3650
imp 3651 89
imp 3652 89
all 3653
imp 3654 89
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
all 3662
imp 3663 89
imp 3637 3664
imp 3665 89
imp 3633 3666
imp 3667 89
imp 3627 3668
imp 3626 3669
imp 1372 3670
imp 3602 3671
imp 3578 3672
all 3673
+ 597 765
= 3675 798
= 740 2485
imp 3677 89
all 3678
imp 3679 89
+ 2490 112
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 89
imp 2483 3689
imp 3690 89
imp 3691 89
imp 258 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
+ 1321 1
= 3701 765
imp 3702 89
all 3703
imp 3704 89
= 590 0
imp 3705 3706
+ 765 1
= 3708 1036
imp 3709 89
all 3710
imp 3711 89
+ 1179 112
= 3713 1047
v n18
= 169 3715
imp 3716 89
all 3717
imp 3718 89
imp 3719 297
all 3720
all 3721
* 2269 5
s 3723
= 1046 3724
imp 3725 89
all 3726
imp 3727 89
* 1 3724
+ 3729 446
= 17 3730
imp 3731 89
all 3732
imp 3733 89
imp 3734 89
imp 3728 3735
imp 3736 89
imp 3737 89
imp 3722 3738
imp 3739 89
imp 3740 89
imp 258 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
= 637 2211
imp 3750 89
all 3751
imp 3752 89
+ 2216 127
= 17 3754
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
imp 3753 3759
imp 3760 89
imp 3761 89
imp 2209 3762
imp 3763 89
imp 3764 89
imp 258 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
* 59 1036
= 3774 17
imp 3775 89
imp 1146 3776
imp 3777 89
imp 3778 89
imp 3773 3779
imp 3780 89
imp 3781 89
imp 3749 3782
imp 3783 89
imp 3784 89
imp 3714 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3712 3799
imp 3800 89
imp 3707 3801
imp 3802 89
imp 1925 3803
imp 3700 3804
imp 3217 3805
imp 1981 3806
imp 3676 3807
all 3808
all 3809
+ 1450 1
= 3811 798
imp 3812 89
all 3813
imp 3814 89
= 597 0
imp 3815 3816
+ 798 1
= 3818 1179
imp 3819 89
all 3820
imp 3821 89
+ 1084 112
= 3823 1076
v n19
= 169 3825
imp 3826 89
all 3827
imp 3828 89
imp 3829 297
all 3830
all 3831
* 2408 5
s 3833
= 1046 3834
imp 3835 89
all 3836
imp 3837 89
* 1 3834
+ 3839 446
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3838 3845
imp 3846 89
imp 3847 89
imp 3832 3848
imp 3849 89
imp 3850 89
imp 258 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 637 2350
imp 3860 89
all 3861
imp 3862 89
+ 2355 127
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 89
imp 2348 3872
imp 3873 89
imp 3874 89
imp 258 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
* 59 1179
= 3884 17
imp 3885 89
imp 1146 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 3859 3892
imp 3893 89
imp 3894 89
imp 3824 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3822 3909
imp 3910 89
imp 3817 3911
imp 3912 89
imp 2017 3913
imp 1146 3914
imp 2510 3915
imp 1075 3916
imp 3464 3917
all 3918
all 3919
all 3920
+ 1085 1
= 3922 1036
imp 3923 89
all 3924
imp 3925 89
imp 3926 1028
+ 1036 1
= 3928 1084
imp 3929 89
all 3930
imp 3931 89
+ 1047 112
= 3933 1038
v n20
= 169 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 297
all 3940
all 3941
s 3715
* 3943 5
s 3944
= 1046 3945
imp 3946 89
all 3947
imp 3948 89
* 1 3945
+ 3950 446
= 17 3951
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3949 3956
imp 3957 89
imp 3958 89
imp 3942 3959
imp 3960 89
imp 3961 89
imp 258 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
= 637 3724
imp 3971 89
all 3972
imp 3973 89
+ 3729 127
= 17 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 3974 3980
imp 3981 89
imp 3982 89
imp 3722 3983
imp 3984 89
imp 3985 89
imp 258 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 1152
imp 3995 89
imp 3996 89
imp 3970 3997
imp 3998 89
imp 3999 89
imp 3934 4000
imp 4001 89
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 3932 4014
imp 4015 89
imp 3927 4016
imp 4017 89
imp 1251 4018
imp 1146 4019
imp 1112 4020
imp 2236 4021
imp 3550 4022
all 4023
all 4024
all 4025
all 4026
+ 1048 1
= 4028 590
imp 4029 89
all 4030
imp 4031 89
imp 4032 1028
= 1030 1047
imp 4034 89
all 4035
imp 4036 89
= 1035 2202
v n21
= 169 4039
imp 4040 89
all 4041
imp 4042 89
imp 4043 297
all 4044
all 4045
s 3825
* 4047 5
s 4048
= 1046 4049
imp 4050 89
all 4051
imp 4052 89
* 1 4049
+ 4054 446
= 17 4055
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
imp 4053 4060
imp 4061 89
imp 4062 89
imp 4046 4063
imp 4064 89
imp 4065 89
imp 258 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 1155
imp 4075 89
imp 4076 89
imp 4038 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4037 4091
imp 4092 89
imp 4033 4093
imp 4094 89
imp 1251 4095
imp 1146 4096
imp 1249 4097
imp 2375 4098
imp 2712 4099
all 4100
all 4101
all 4102
all 4103
all 4104
spec 1529 590 1602
spec 4105 127 4106
spec 4027 112 4107
spec 3921 446 4108
spec 3810 17 4109
spec 3674 1 4110
spec 3576 5 4111
= 3490 1
+ 446 127
+ 590 446
= 1 4115
spec 3043 127 3044
refl 4114
law 4118
subst 4116 4114 3488 4117 4119
subst 4113 4114 590 1602 4120
mp 3489 4112 4121
mp 1214 4122 1602
mp 3389 4123 1602
mp 1249 4124 1602
* 5 17
* 4126 127
= 4127 1
* 59 112
= 4114 590
imp 1027 1954
imp 1075 3016
imp 4132 89
imp 4133 89
imp 1037 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 1034 4148
imp 4149 89
imp 4131 4150
imp 4151 89
imp 2590 1028
imp 2621 1152
imp 4154 89
imp 4155 89
imp 2236 4156
imp 4157 89
imp 4158 89
imp 2597 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 2595 4173
imp 4174 89
imp 4153 4175
imp 4176 89
= 4115 597
= 740 1224
imp 4179 89
all 4180
imp 4181 89
+ 1229 112
= 17 4183
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
imp 4182 4188
imp 4189 89
imp 4190 89
imp 1221 4191
imp 4192 89
imp 4193 89
imp 258 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
* 70 127
= 4203 112
imp 4202 4204
imp 1214 4205
imp 3515 4206
imp 4178 4207
imp 4177 4208
= 2330 765
imp 4210 89
all 4211
imp 4212 89
imp 4213 3632
= 3708 798
imp 4215 89
all 4216
imp 4217 89
= 3713 1084
imp 3773 3644
imp 4220 89
imp 4221 89
imp 2375 4222
imp 4223 89
imp 4224 89
imp 4219 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
all 4237
imp 4238 89
imp 4218 4239
imp 4240 89
imp 4214 4241
imp 4242 89
+ 597 590
= 4244 765
imp 3539 3627
imp 3217 4246
imp 3602 4247
imp 4245 4248
imp 4243 4249
all 4250
= 3701 798
imp 4252 89
all 4253
imp 4254 89
imp 4255 3706
= 3818 1036
imp 4257 89
all 4258
imp 4259 89
= 3823 1047
imp 3883 3779
imp 4262 89
imp 4263 89
imp 3749 4264
imp 4265 89
imp 4266 89
imp 4261 4267
imp 4268 89
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4260 4281
imp 4282 89
imp 4256 4283
imp 4284 89
+ 765 597
= 4286 798
imp 3626 1925
imp 2510 4288
imp 1981 4289
imp 4287 4290
imp 4285 4291
all 4292
all 4293
= 3811 1036
imp 4295 89
all 4296
imp 4297 89
imp 4298 3816
= 3928 1179
imp 4300 89
all 4301
imp 4302 89
= 3933 1076
imp 3994 3889
imp 4305 89
imp 4306 89
imp 3859 4307
imp 4308 89
imp 4309 89
imp 4304 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4303 4324
imp 4325 89
imp 4299 4326
imp 4327 89
imp 1146 2017
imp 1112 4329
imp 1075 4330
imp 1037 4331
imp 4328 4332
all 4333
all 4334
all 4335
= 3922 1179
imp 4337 89
all 4338
imp 4339 89
imp 4340 1028
+ 1179 1
= 4342 1084
imp 4343 89
all 4344
imp 4345 89
+ 1076 112
= 4347 1038
= 637 3834
imp 4349 89
all 4350
imp 4351 89
+ 3839 127
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4352 4358
imp 4359 89
imp 4360 89
imp 3832 4361
imp 4362 89
imp 4363 89
imp 258 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 1152
imp 4373 89
imp 4374 89
imp 3970 4375
imp 4376 89
imp 4377 89
imp 4348 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4346 4392
imp 4393 89
imp 4341 4394
imp 4395 89
imp 2621 1252
imp 2236 4397
imp 2597 4398
imp 4396 4399
all 4400
all 4401
all 4402
all 4403
imp 2375 1253
imp 2712 4405
imp 4095 4406
all 4407
all 4408
all 4409
all 4410
all 4411
spec 1262 590 1602
spec 4412 446 4413
spec 4404 112 4414
spec 4336 127 4415
spec 4294 17 4416
spec 4251 5 4417
spec 4209 1 4418
mp 4152 4419 1602
mp 4130 4420 1602
mp 1214 4421 1602
mp 1249 4422 1602
mp 3389 4423 1602
* 5 112
* 1 4425
* 69 127
= 1 4427
= 4427 1
* 4126 1
* 5 70
= 4430 4431
spec 86 1 1602
spec 85 5 4433
spec 4432 112 4434
= 4427 3113
* 1 17
= 70 4437
spec 66 5 1602
spec 4438 1 4439
refl 4129
law 4441
subst 4436 59 64 4440 4442
subst 4429 3486 4426 4435 4443
subst 4428 4129 4426 4444 4442
subst 4128 4426 4129 4445 4435
subst 4128 4129 17 4424 4446
mp 3487 4125 4447
mp 3485 1602 4448
intro 4449
gen 4450
mp 3391 3392 4451
intro 4452
dne 4453
mp 3454 1602 4454
intro 4455
gen 4456
mp 3391 3392 4457
intro 4458
dne 4459
mp 3423 1602 4460
intro 4461
gen 4462
mp 3391 3392 4463
intro 4464
dne 4465
intro 4466
intro 4467
gen 4468
gen 4469
gen 4470
gen 4471
mp 1593 3365 4472
intro 4473
= 1023 597
imp 4475 89
all 4476
imp 4477 89
spec 181 590 1602
= 2191 5
imp 4480 89
all 4481
imp 4482 89
imp 1683 4483
imp 2590 4484
= 2330 5
imp 4486 89
all 4487
imp 4488 89
imp 108 4489
imp 2706 4490
all 4491
spec 125 848 1602
spec 4492 446 4493
spec 4485 590 4494
mp 1027 4495 1602
spec 1032 112 1602
mp 1178 4497 1602
intro 4498
mp 1034 4496 4499
mp 4478 4479 4500
intro 4501
dne 4502
intro 4503
mp 1029 1602 4504
+ 765 590
= 4506 798
imp 3539 2018
imp 4508 89
imp 4509 89
imp 2510 4510
imp 4511 89
imp 4512 89
imp 1981 4513
imp 4514 89
imp 4515 89
imp 4507 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
spec 1170 112 1602
+ 597 446
= 4529 765
= 1924 127
imp 4531 89
imp 4202 4532
imp 4533 89
imp 4534 89
imp 3217 4535
imp 4536 89
imp 4537 89
imp 3602 4538
imp 4539 89
imp 4540 89
imp 4530 4541
imp 4542 89
imp 4543 89
all 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
spec 4525 17 1602
+ 590 127
= 4551 597
* 70 446
= 4553 112
imp 4554 89
imp 3389 4555
imp 4556 89
imp 4557 89
imp 1214 4558
imp 4559 89
imp 4560 89
imp 3515 4561
imp 4562 89
imp 4563 89
imp 4552 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
spec 4547 5 1602
spec 4567 1 1602
mp 1178 1602 1602
mp 1214 1602 1602
mp 1249 1602 1602
mp 1146 1602 1602
mp 1251 4575 1602
intro 4576
mp 1271 4574 4577
intro 4578
mp 1274 4573 4579
intro 4580
mp 1277 4572 4581
intro 4582
mp 1280 4571 4583
intro 4584
mp 4569 4570 4585
intro 4586
mp 4549 4550 4587
intro 4588
mp 4527 4528 4589
intro 4590
intro 4591
mp 1173 4505 4592
intro 4593
intro 4594
intro 4595
intro 4596
intro 4597
intro 4598
gen 4599
gen 4600
gen 4601
gen 4602
gen 4603
gen 4604
gen 4605
mp 1530 4474 4606
intro 4607
imp 1305 89
= 1046 5
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
imp 4614 3306
spec 240 112 1602
spec 4615 17 4616
mp 4609 4617 1602
* 636 17
* 5 380
= 4619 4620
imp 4202 89
all 4622
spec 892 127 1602
* 17 636
= 1626 4625
* 112 638
= 1627 4627
imp 1146 89
all 4629
spec 892 17 1602
* 1022 446
* 127 848
= 4632 4633
= 69 193
imp 4635 89
all 4636
= 59 0
imp 4638 89
spec 198 59 1602
= 0 59
= 0 1
imp 4642 89
imp 326 4643
spec 189 0 1602
spec 4644 59 4645
= 313 148
imp 4647 89
all 4648
imp 4649 89
imp 326 4650
imp 571 4651
spec 333 5 1602
spec 4652 1 4653
imp 3626 326
spec 991 590 1602
spec 4655 5 4656
mp 1372 4657 1602
mp 322 4654 4658
imp 3389 326
spec 991 112 1602
spec 4660 1 4661
mp 1146 4662 1602
mp 326 4659 4663
mp 330 4646 4664
= 1 69
refl 59
law 4667
subst 4666 59 0 1602 4668
mp 4641 4665 4669
intro 4670
mp 4639 4640 4671
* 1222 590
* 446 1022
= 4673 4674
* 4673 193
* 4674 193
= 4676 4677
* 1187 597
* 4679 193
* 590 1222
* 4681 193
= 4680 4682
= 4679 4681
imp 4683 4684
* 1321 765
* 4686 193
= 4687 221
= 4686 5
imp 4688 4689
all 4690
spec 229 4673 1602
spec 4691 4674 4692
spec 4685 1 4693
* 4679 1
* 4681 1
= 4695 4696
* 4679 430
= 4698 1
* 69 590
* 1222 4700
* 4674 69
* 430 597
* 1187 4703
= 4704 1
* 1222 112
* 1187 127
= 4707 1
* 1022 17
* 4709 5
* 4710 446
* 4706 17
* 4712 590
= 4713 1
* 17 446
* 5 4715
* 446 597
* 17 4717
* 5 4718
+ 4716 4719
* 4681 430
= 1 4721
= 4721 1
+ 446 4717
* 4724 4126
* 590 765
+ 590 4726
* 17 112
* 4727 4728
= 4729 1
* 446 4126
* 4717 4126
+ 4731 4732
* 590 4728
* 4726 4728
+ 4734 4735
= 4736 1
+ 4716 4732
* 112 590
* 17 4739
+ 4740 4735
+ 4740 1
= 4741 4742
= 4735 1
* 17 597
* 5 4745
* 446 4746
* 112 765
* 17 4748
* 590 4749
= 4750 1
* 446 4745
* 5 4752
* 590 4748
* 17 4754
= 4755 70
= 4754 1
* 4715 597
* 4739 1
* 112 3087
= 4759 4760
* 127 5
* 4762 1
* 127 59
= 4763 4764
all 4765
spec 86 17 1602
spec 4766 446 4767
spec 4761 597 4768
* 446 17
* 4770 597
* 590 112
* 4772 765
* 1 765
= 4773 4774
spec 3089 17 3090
refl 4771
law 4777
subst 4775 4770 4715 4776 4778
= 1 4773
* 4772 1
* 590 335
= 4781 4782
* 597 5
* 4784 1
* 597 59
= 4785 4786
all 4787
spec 86 446 1602
spec 4788 17 4789
spec 4783 597 4790
subst 4780 4771 4752 4791 4778
subst 4757 4771 4758 4779 4792
subst 4757 4758 4718 4769 4793
refl 4753
law 4795
subst 4756 4752 4718 4794 4796
* 5 446
* 4798 4745
* 17 590
* 4800 1
* 17 3087
= 4801 4802
* 148 1
* 112 59
= 4804 4805
all 4806
spec 86 5 1602
spec 4807 446 4808
spec 4803 4745 4809
* 3139 4745
* 590 17
* 4812 4748
* 1 4748
= 4813 4814
spec 3089 5 3090
refl 4811
law 4817
subst 4815 3139 4798 4816 4818
= 1 4813
* 4812 1
* 590 70
= 4821 4822
spec 4788 5 4789
spec 4823 4745 4824
subst 4820 4811 4747 4825 4818
subst 4751 4811 4799 4819 4826
subst 4751 4799 4753 4810 4827
subst 4751 4753 4719 4797 4828
* 597 4126
* 446 4830
* 765 4728
* 590 4832
= 4833 3087
= 4832 1
* 597 17
* 5 4836
* 765 112
* 17 4838
= 4839 70
* 765 1
= 4841 4774
spec 66 597 1602
spec 4842 17 4843
refl 4837
law 4845
subst 4840 4836 4745 4844 4846
* 5 597
* 4848 17
* 17 765
* 4850 1
* 17 4841
= 4851 4852
spec 4807 597 4808
spec 4853 17 4854
* 4784 17
* 765 17
* 4857 112
* 1 112
= 4858 4859
spec 4842 5 4843
refl 4856
law 4862
subst 4860 4784 4848 4861 4863
= 1 4858
* 4857 1
* 765 70
= 4866 4867
* 798 5
* 4869 1
* 798 59
= 4870 4871
all 4872
spec 86 597 1602
spec 4873 5 4874
spec 4868 17 4875
subst 4865 4856 4830 4876 4863
subst 4835 4856 4849 4864 4877
subst 4835 4849 4837 4855 4878
subst 4835 4837 4746 4847 4879
refl 4831
law 4881
subst 4834 4830 4746 4880 4882
* 4726 1
* 590 4841
= 4884 4885
spec 4788 597 4789
spec 4886 4126 4887
subst 4744 4831 4747 4883 4888
subst 4744 4747 4719 4829 4889
refl 4738
law 4891
subst 4743 4732 4719 4890 4892
+ 1 4735
= 4736 4894
= 4734 1
* 5 4770
* 17 4772
= 4898 70
refl 4897
law 4900
subst 4899 4770 4715 4776 4901
* 4798 17
spec 4803 17 4809
* 3139 17
* 4812 112
= 4906 4859
refl 4905
law 4908
subst 4907 3139 4798 4816 4909
= 1 4906
spec 4823 17 4824
subst 4911 4905 4731 4912 4909
subst 4896 4905 4903 4910 4913
subst 4896 4903 4897 4904 4914
subst 4896 4897 4716 4902 4915
refl 4733
law 4917
subst 4895 4731 4716 4916 4918
subst 4737 4738 4720 4893 4919
* 4727 1
+ 3087 4884
= 4921 4922
+ 597 5
* 4924 1
* 597 1
+ 4926 59
= 4925 4927
all 4928
spec 80 446 1602
spec 4929 4717 4930
spec 4923 4126 4931
subst 4730 4733 4720 4920 4932
* 4724 69
* 4727 430
= 4935 4921
= 335 4859
spec 66 17 1602
spec 4937 5 4938
refl 4934
law 4940
subst 4936 69 4126 4939 4941
* 1 430
= 4721 4943
= 4681 1
+ 51 597
* 446 4946
+ 51 765
* 590 4948
= 4949 1
* 446 51
+ 4951 4717
* 590 51
+ 4953 4726
+ 1 4726
= 4954 4955
spec 53 446 1602
refl 4952
law 4958
subst 4956 4951 446 4957 4959
* 590 313
+ 4953 3087
= 4961 4962
* 597 8
+ 4784 4926
= 4964 4965
all 4966
spec 74 446 1602
spec 4967 51 4968
spec 4963 597 4969
subst 4950 4952 4724 4960 4970
= 4681 3087
= 1222 1
+ 597 51
+ 1 765
= 3708 4975
spec 15 597 1602
spec 4976 51 4977
+ 765 51
= 1 4979
= 4979 1
+ 597 0
s 4982
+ 765 0
s 4984
= 4985 193
add0 597
law 4987
refl 4983
law 4989
subst 4986 4982 597 4988 4990
addS 597 0
law 4992
subst 4981 4983 1022 4991 4993
refl 4974
law 4995
subst 4980 4974 1022 4994 4996
subst 4973 4974 4946 4978 4997
refl 4674
law 4999
subst 4972 1022 4946 4998 5000
subst 4945 4947 4724 4971 5001
refl 4702
law 5003
subst 4944 4674 4724 5002 5004
subst 4723 4934 4725 4942 5005
subst 4723 4725 4720 4933 5006
subst 4722 4702 4720 5007 5004
+ 4126 4746
* 5009 446
+ 4728 4749
* 5011 590
= 5012 1
* 4126 446
* 4746 446
+ 5014 5015
* 4728 590
* 4749 590
+ 5017 5018
= 5019 1
+ 4716 5015
+ 4740 5018
= 5022 4742
= 5018 1
* 4745 446
* 5 5025
* 4748 590
* 17 5027
= 5028 70
= 5027 1
* 597 446
* 17 5031
* 765 590
* 112 5033
= 5034 335
spec 4842 446 4843
refl 5032
law 5037
subst 5035 5031 4717 5036 5038
* 4748 1
* 112 4841
= 5040 5041
spec 4766 597 4767
spec 5042 446 5043
subst 5030 5032 4718 5039 5044
refl 5026
law 5046
subst 5029 5025 4718 5045 5047
* 4749 1
* 17 5040
= 5049 5050
spec 4807 4745 4808
spec 5051 446 5052
subst 5024 5026 4719 5048 5053
refl 5021
law 5055
subst 5023 5015 4719 5054 5056
+ 1 5018
= 5019 5058
* 4728 1
* 17 335
= 5060 5061
spec 4807 17 4808
spec 5062 446 5063
refl 5016
law 5065
subst 5059 5014 4716 5064 5066
subst 5020 5021 4720 5057 5067
* 5011 1
+ 5060 5049
= 5069 5070
* 112 127
+ 5072 5
* 5073 1
* 5072 1
+ 5075 59
= 5074 5076
all 5077
spec 80 4126 1602
spec 5078 4746 5079
spec 5071 446 5080
subst 5013 5016 4720 5068 5081
= 4713 3088
= 4712 1
+ 17 4745
* 5085 5
+ 112 4748
* 5087 17
= 5088 1
* 4745 5
+ 69 5090
* 4748 17
+ 430 5092
= 5093 1
+ 4126 5090
+ 4728 5092
+ 4728 1
= 5096 5097
= 5092 1
* 17 4848
* 112 4850
= 5101 1
* 4126 597
spec 5062 597 5063
* 69 597
* 430 765
= 5106 4774
refl 5105
law 5108
subst 5107 69 4126 4939 5109
= 1 5106
* 430 1
* 112 70
= 5112 5113
spec 4766 5 4767
spec 5114 597 5115
subst 5111 5105 5100 5116 5109
subst 5102 5105 5103 5110 5117
subst 5102 5103 4746 5104 5118
* 17 4784
* 112 4857
= 5121 335
refl 5120
law 5123
subst 5122 4784 4848 4861 5124
spec 5042 5 5043
subst 5099 5120 5100 5125 5126
subst 5099 5100 4746 5119 5127
refl 5095
law 5129
subst 5098 5090 4746 5128 5130
+ 1 5092
= 5093 5132
refl 5091
law 5134
subst 5133 69 4126 4939 5135
subst 5094 5095 5009 5131 5136
* 5087 1
+ 335 5040
= 5138 5139
* 1632 1
+ 3135 59
= 5141 5142
all 5143
spec 80 17 1602
spec 5144 4745 5145
spec 5140 5 5146
subst 5089 5091 5009 5137 5147
= 4712 4437
= 4706 1
* 4946 17
* 4948 112
= 5152 1
* 51 17
+ 5154 4836
+ 3077 4838
= 5156 1
+ 17 4836
+ 112 4838
= 5159 113
refl 5158
law 5161
subst 5160 4836 4745 4844 5162
+ 1 4838
= 5156 5164
spec 56 17 1602
refl 5155
law 5167
subst 5165 5154 17 5166 5168
subst 5157 5158 5085 5163 5169
* 4948 1
+ 55 4841
= 5171 5172
spec 3108 597 3109
spec 5173 17 5174
subst 5153 5155 5085 5170 5175
= 4706 4859
refl 4709
law 5178
subst 5177 1022 4946 4998 5179
subst 5150 5151 5085 5176 5180
refl 4710
law 5182
subst 5149 4709 5085 5181 5183
subst 5084 5086 5009 5148 5184
refl 4711
law 5186
subst 5083 4710 5009 5185 5187
subst 4714 5010 4720 5082 5188
subst 4714 4720 4702 5008 5189
= 1 4713
* 1321 446
s 5192
+ 5193 1
= 5194 1424
imp 5195 89
all 5196
imp 5197 89
+ 1429 5192
= 17 5199
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 5198 5204
imp 5205 89
imp 5206 89
imp 1421 5207
imp 5208 89
imp 5209 89
imp 258 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
= 169 1048
imp 5219 89
all 5220
imp 5221 89
imp 5222 297
all 5223
all 5224
* 1450 590
s 5226
+ 5227 1
s 1450
* 5229 5
s 5230
= 5228 5231
imp 5232 89
all 5233
imp 5234 89
* 1 5231
+ 5236 5226
= 17 5237
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
imp 5235 5242
imp 5243 89
imp 5244 89
imp 5225 5245
imp 5246 89
imp 5247 89
imp 258 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
+ 1022 127
= 5257 1222
= 2397 1222
imp 5259 89
all 5260
imp 5261 89
imp 5262 3632
= 2191 1187
imp 5264 89
all 5265
imp 5266 89
+ 1450 112
= 5268 1085
= 637 2279
imp 5270 89
all 5271
imp 5272 89
+ 2284 127
= 17 5274
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
imp 5273 5279
imp 5280 89
imp 5281 89
imp 2276 5282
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
imp 5293 3644
imp 5294 89
imp 5295 89
imp 2443 5296
imp 5297 89
imp 5298 89
imp 5269 5299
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
imp 5310 89
all 5311
imp 5312 89
imp 5267 5313
imp 5314 89
imp 5263 5315
imp 5316 89
+ 1422 1
= 5318 1187
imp 5319 89
all 5320
imp 5321 89
imp 5322 3706
= 2330 1321
imp 5324 89
all 5325
imp 5326 89
+ 1085 112
= 5328 1048
= 169 3943
imp 5330 89
all 5331
imp 5332 89
imp 5333 297
all 5334
all 5335
s 2269
* 5337 5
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
imp 5336 5353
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
= 637 2418
imp 5365 89
all 5366
imp 5367 89
+ 2423 127
= 17 5369
imp 5370 89
all 5371
imp 5372 89
imp 5373 89
imp 5368 5374
imp 5375 89
imp 5376 89
imp 2415 5377
imp 5378 89
imp 5379 89
imp 258 5380
imp 5381 89
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 3779
imp 5389 89
imp 5390 89
imp 5364 5391
imp 5392 89
imp 5393 89
imp 5329 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
imp 5327 5408
imp 5409 89
imp 5323 5410
imp 5411 89
+ 1222 446
= 5413 1187
* 1085 597
s 5415
+ 5416 1
= 5417 1863
imp 5418 89
all 5419
imp 5420 89
+ 1868 5415
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
imp 5429 89
imp 1860 5430
imp 5431 89
imp 5432 89
imp 258 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
* 4706 1
* 5442 590
= 5443 4707
imp 4202 5444
imp 5256 5445
imp 5441 5446
imp 5414 5447
imp 5412 5448
+ 5229 1
= 5450 1321
imp 5451 89
all 5452
imp 5453 89
imp 5454 3816
= 3701 1450
imp 5456 89
all 5457
imp 5458 89
+ 1048 112
= 5460 1853
= 169 4047
imp 5462 89
all 5463
imp 5464 89
imp 5465 297
all 5466
all 5467
s 2408
* 5469 5
s 5470
= 1046 5471
imp 5472 89
all 5473
imp 5474 89
* 1 5471
+ 5476 446
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5475 5482
imp 5483 89
imp 5484 89
imp 5468 5485
imp 5486 89
imp 5487 89
imp 258 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
= 637 5339
imp 5497 89
all 5498
imp 5499 89
+ 5344 127
= 17 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5500 5506
imp 5507 89
imp 5508 89
imp 5336 5509
imp 5510 89
imp 5511 89
imp 258 5512
imp 5513 89
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 3889
imp 5521 89
imp 5522 89
imp 5496 5523
imp 5524 89
imp 5525 89
imp 5461 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5459 5540
imp 5541 89
imp 5455 5542
imp 5543 89
+ 1187 590
= 5545 1321
* 1048 765
s 5547
+ 5548 1
= 5549 2102
imp 5550 89
all 5551
imp 5552 89
+ 2107 5547
= 17 5554
imp 5555 89
all 5556
imp 5557 89
imp 5558 89
imp 5553 5559
imp 5560 89
imp 5561 89
imp 2099 5562
imp 5563 89
imp 5564 89
imp 258 5565
imp 5566 89
imp 5567 89
all 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
= 637 1863
imp 5574 89
all 5575
imp 5576 89
+ 1868 127
= 17 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 89
imp 1860 5586
imp 5587 89
imp 5588 89
imp 258 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 2016 5192
imp 3539 5598
imp 5597 5599
imp 5573 5600
imp 5546 5601
imp 5544 5602
all 5603
+ 1861 1
= 5605 1450
imp 5606 89
all 5607
imp 5608 89
= 765 0
imp 5609 5610
= 3811 1085
imp 5612 89
all 5613
imp 5614 89
+ 1853 112
= 5616 2092
s 3935
= 169 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 297
all 5623
all 5624
s 3943
* 5626 5
s 5627
= 1046 5628
imp 5629 89
all 5630
imp 5631 89
* 1 5628
+ 5633 446
= 17 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
imp 5632 5639
imp 5640 89
imp 5641 89
imp 5625 5642
imp 5643 89
imp 5644 89
imp 258 5645
imp 5646 89
imp 5647 89
all 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
= 637 5471
imp 5654 89
all 5655
imp 5656 89
+ 5476 127
= 17 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 89
imp 5657 5663
imp 5664 89
imp 5665 89
imp 5468 5666
imp 5667 89
imp 5668 89
imp 258 5669
imp 5670 89
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
* 59 1084
= 5678 17
imp 5679 89
imp 1146 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
imp 5653 5686
imp 5687 89
imp 5688 89
imp 5617 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5615 5703
imp 5704 89
imp 5611 5705
imp 5706 89
+ 1321 597
= 5708 1450
= 637 2102
imp 5710 89
all 5711
imp 5712 89
+ 2107 127
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5713 5719
imp 5720 89
imp 5721 89
imp 2099 5722
imp 5723 89
imp 5724 89
imp 258 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
imp 3626 1148
imp 5733 5734
imp 2304 5735
imp 5709 5736
imp 5707 5737
all 5738
all 5739
+ 2100 1
= 5741 1085
imp 5742 89
all 5743
imp 5744 89
= 798 0
imp 5745 5746
= 3922 1048
imp 5748 89
all 5749
imp 5750 89
+ 2092 112
= 5752 2269
s 4039
= 169 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 297
all 5759
all 5760
s 4047
* 5762 5
s 5763
= 1046 5764
imp 5765 89
all 5766
imp 5767 89
* 1 5764
+ 5769 446
= 17 5770
imp 5771 89
all 5772
imp 5773 89
imp 5774 89
imp 5768 5775
imp 5776 89
imp 5777 89
imp 5761 5778
imp 5779 89
imp 5780 89
imp 258 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
= 637 5628
imp 5790 89
all 5791
imp 5792 89
+ 5633 127
= 17 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
imp 5793 5799
imp 5800 89
imp 5801 89
imp 5625 5802
imp 5803 89
imp 5804 89
imp 258 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
* 59 1047
= 5814 17
imp 5815 89
imp 1146 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5821 89
imp 5789 5822
imp 5823 89
imp 5824 89
imp 5753 5825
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
imp 5751 5839
imp 5840 89
imp 5747 5841
imp 5842 89
imp 1146 3640
imp 5293 5844
imp 2443 5845
imp 5269 5846
imp 5843 5847
all 5848
all 5849
all 5850
+ 2277 1
= 5852 1048
imp 5853 89
all 5854
imp 5855 89
imp 5856 1028
= 4028 1853
imp 5858 89
all 5859
imp 5860 89
+ 2269 112
= 5862 2408
v n22
s 5864
= 169 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 297
all 5870
all 5871
s 5618
* 5873 5
s 5874
= 1046 5875
imp 5876 89
all 5877
imp 5878 89
* 1 5875
+ 5880 446
= 17 5881
imp 5882 89
all 5883
imp 5884 89
imp 5885 89
imp 5879 5886
imp 5887 89
imp 5888 89
imp 5872 5889
imp 5890 89
imp 5891 89
imp 258 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 5897 89
all 5898
imp 5899 89
= 637 5764
imp 5901 89
all 5902
imp 5903 89
+ 5769 127
= 17 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5904 5910
imp 5911 89
imp 5912 89
imp 5761 5913
imp 5914 89
imp 5915 89
imp 258 5916
imp 5917 89
imp 5918 89
all 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 1152
imp 5925 89
imp 5926 89
imp 5900 5927
imp 5928 89
imp 5929 89
imp 5863 5930
imp 5931 89
imp 5932 89
all 5933
imp 5934 89
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
imp 5861 5944
imp 5945 89
imp 5857 5946
imp 5947 89
imp 5388 1252
imp 5364 5949
imp 5329 5950
imp 5948 5951
all 5952
all 5953
all 5954
all 5955
+ 2416 1
= 5957 590
imp 5958 89
all 5959
imp 5960 89
imp 5961 1028
= 1030 2092
imp 5963 89
all 5964
imp 5965 89
= 1035 3943
v n23
s 5968
= 169 5969
imp 5970 89
all 5971
imp 5972 89
imp 5973 297
all 5974
all 5975
s 5754
* 5977 5
s 5978
= 1046 5979
imp 5980 89
all 5981
imp 5982 89
* 1 5979
+ 5984 446
= 17 5985
imp 5986 89
all 5987
imp 5988 89
imp 5989 89
imp 5983 5990
imp 5991 89
imp 5992 89
imp 5976 5993
imp 5994 89
imp 5995 89
imp 258 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 1155
imp 6005 89
imp 6006 89
imp 5967 6007
imp 6008 89
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
imp 5966 6021
imp 6022 89
imp 5962 6023
imp 6024 89
= 1177 1853
imp 5496 1253
imp 6026 6027
imp 6025 6028
all 6029
all 6030
all 6031
all 6032
all 6033
spec 1262 1222 1602
spec 6034 1022 6035
spec 5956 446 6036
spec 5851 127 6037
spec 5740 4706 6038
spec 5604 4709 6039
spec 5449 5 6040
mp 5317 6041 1602
= 5413 1
+ 597 127
s 6044
+ 765 446
s 6046
= 6047 193
refl 6045
law 6049
subst 6048 6044 765 1602 6050
+ 127 597
+ 51 6052
= 1 6047
= 6047 1
+ 6052 51
+ 446 765
+ 6057 51
= 6058 1
+ 127 4946
spec 1795 597 1801
+ 127 4974
+ 446 4979
= 6063 1650
refl 6062
law 6065
subst 6064 4974 4946 4978 6066
+ 6057 1
+ 446 3708
= 6068 6069
+ 2585 1
= 6071 1796
all 6072
spec 23 127 1602
spec 6073 597 6074
spec 6070 51 6075
subst 6059 6062 6060 6067 6076
subst 6059 6060 6053 6061 6077
s 6052
= 1 6058
+ 6052 0
s 6081
+ 6057 0
s 6083
= 6084 193
add0 6052
law 6086
refl 6082
law 6088
subst 6085 6081 6052 6087 6089
addS 6052 0
law 6091
subst 6059 6082 6079 6090 6092
refl 6056
law 6094
subst 6080 6056 6079 6093 6095
spec 4976 127 4977
subst 6048 6044 6052 6097 6050
subst 6055 6079 6056 6096 6098
subst 6055 6056 6053 6078 6099
subst 6054 6045 6053 6100 6050
+ 4946 127
+ 4948 446
= 6103 1
+ 51 6044
+ 51 6046
= 6106 313
refl 6105
law 6108
subst 6107 6044 6052 6097 6109
+ 4948 1
+ 51 3708
= 6111 6112
+ 1784 1
= 6114 1753
all 6115
spec 23 51 1602
spec 6116 597 6117
spec 6113 127 6118
subst 6104 6105 6053 6110 6119
= 5413 1761
refl 5257
law 6122
subst 6121 1022 4946 4998 6123
subst 6043 6102 6053 6120 6124
subst 6043 6053 6045 6101 6125
subst 6043 6045 1222 6051 6126
mp 5258 6042 6127
= 1606 2485
imp 6129 89
all 6130
imp 6131 89
+ 2490 590
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
imp 2483 6141
imp 6142 89
imp 6143 89
imp 258 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
= 740 1087
imp 6153 89
all 6154
imp 6155 89
+ 1092 112
= 17 6157
imp 6158 89
all 6159
imp 6160 89
imp 6161 89
imp 6156 6162
imp 6163 89
imp 6164 89
imp 1083 6165
imp 6166 89
imp 6167 89
imp 258 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
all 6174
imp 6175 89
* 1085 112
s 6177
+ 6178 1
= 6179 1863
imp 6180 89
all 6181
imp 6182 89
+ 1868 6177
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 1860 6192
imp 6193 89
imp 6194 89
imp 258 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6176 6203
spec 888 765 1602
spec 6204 112 6205
mp 6152 6206 1602
mp 5256 6128 6207
* 1450 112
s 6209
+ 6210 1
= 6211 5231
imp 6212 89
all 6213
imp 6214 89
+ 5236 6209
= 17 6216
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 6215 6221
imp 6222 89
imp 6223 89
imp 5225 6224
imp 6225 89
imp 6226 89
imp 258 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 3700 6235
spec 888 597 1602
spec 6236 17 6237
mp 1348 6238 1602
mp 5218 6208 6239
mp 2015 6240 1602
subst 5191 4711 4706 6241 5187
subst 4708 4711 4702 5190 6242
* 1187 1
= 4704 6244
= 6044 765
imp 4213 3706
imp 2375 3782
imp 6248 89
imp 6249 89
imp 4219 6250
imp 6251 89
imp 6252 89
all 6253
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 6258 89
all 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 4218 6264
imp 6265 89
imp 6247 6266
imp 6267 89
imp 4255 3816
imp 3749 3892
imp 6270 89
imp 6271 89
imp 4261 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 4260 6286
imp 6287 89
imp 6269 6288
imp 6289 89
= 6046 798
= 1023 1087
imp 6292 89
all 6293
imp 6294 89
+ 1092 597
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 1083 6304
imp 6305 89
imp 6306 89
imp 258 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
* 335 597
= 6316 127
imp 4202 6317
imp 6152 6318
imp 6315 6319
imp 6291 6320
imp 6290 6321
imp 4298 5610
imp 3994 5683
imp 6324 89
imp 6325 89
imp 3859 6326
imp 6327 89
imp 6328 89
imp 4304 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 4303 6343
imp 6344 89
imp 6323 6345
imp 6346 89
+ 798 590
= 6348 1036
= 2191 1050
imp 6350 89
all 6351
imp 6352 89
+ 1055 765
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 1045 6362
imp 6363 89
imp 6364 89
imp 258 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
= 1147 446
imp 3539 6374
imp 1112 6375
imp 6373 6376
imp 6349 6377
imp 6347 6378
all 6379
imp 4340 5746
imp 4372 5819
imp 6382 89
imp 6383 89
imp 3970 6384
imp 6385 89
imp 6386 89
imp 4348 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 4346 6401
imp 6402 89
imp 6381 6403
imp 6404 89
+ 1036 597
= 6406 1179
imp 3626 3640
imp 2621 6408
imp 2236 6409
imp 6407 6410
imp 6405 6411
all 6412
all 6413
= 4028 1084
imp 6415 89
all 6416
imp 6417 89
= 1036 0
imp 6418 6419
+ 1084 1
= 6421 1047
imp 6422 89
all 6423
imp 6424 89
+ 1038 112
= 6426 2202
= 637 3945
imp 6428 89
all 6429
imp 6430 89
+ 3950 127
= 17 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 89
imp 6431 6437
imp 6438 89
imp 6439 89
imp 3942 6440
imp 6441 89
imp 6442 89
imp 258 6443
imp 6444 89
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
* 59 1076
= 6452 17
imp 6453 89
imp 1146 6454
imp 6455 89
imp 6456 89
imp 6451 6457
imp 6458 89
imp 6459 89
imp 4074 6460
imp 6461 89
imp 6462 89
imp 6427 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6425 6477
imp 6478 89
imp 6420 6479
imp 6480 89
imp 1146 3775
imp 3773 6482
imp 2375 6483
imp 4219 6484
imp 6481 6485
all 6486
all 6487
all 6488
+ 1853 1
= 6490 1047
imp 6491 89
all 6492
imp 6493 89
imp 6494 1028
+ 1047 1
= 6496 1076
imp 6497 89
all 6498
imp 6499 89
+ 2202 112
= 6501 2341
= 169 5864
imp 6503 89
all 6504
imp 6505 89
imp 6506 297
all 6507
all 6508
* 5618 5
s 6510
= 1046 6511
imp 6512 89
all 6513
imp 6514 89
* 1 6511
+ 6516 446
= 17 6517
imp 6518 89
all 6519
imp 6520 89
imp 6521 89
imp 6515 6522
imp 6523 89
imp 6524 89
imp 6509 6525
imp 6526 89
imp 6527 89
imp 258 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
all 6534
imp 6535 89
= 637 4049
imp 6537 89
all 6538
imp 6539 89
+ 4054 127
= 17 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6540 6546
imp 6547 89
imp 6548 89
imp 4046 6549
imp 6550 89
imp 6551 89
imp 258 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 1152
imp 6561 89
imp 6562 89
imp 6536 6563
imp 6564 89
imp 6565 89
imp 6502 6566
imp 6567 89
imp 6568 89
all 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6500 6580
imp 6581 89
imp 6495 6582
imp 6583 89
imp 3883 1252
imp 3749 6585
imp 4261 6586
imp 6584 6587
all 6588
all 6589
all 6590
all 6591
+ 2092 1
= 6593 590
imp 6594 89
all 6595
imp 6596 89
imp 6597 1028
= 1030 1038
imp 6599 89
all 6600
imp 6601 89
= 1035 3715
= 169 5968
imp 6604 89
all 6605
imp 6606 89
imp 6607 297
all 6608
all 6609
* 5754 5
s 6611
= 1046 6612
imp 6613 89
all 6614
imp 6615 89
* 1 6612
+ 6617 446
= 17 6618
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
imp 6616 6623
imp 6624 89
imp 6625 89
imp 6610 6626
imp 6627 89
imp 6628 89
imp 258 6629
imp 6630 89
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 1155
imp 6638 89
imp 6639 89
imp 6603 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
imp 6602 6654
imp 6655 89
imp 6598 6656
imp 6657 89
= 1177 1076
imp 3859 1253
imp 6659 6660
imp 6658 6661
all 6662
all 6663
all 6664
all 6665
all 6666
spec 1262 765 1602
spec 6667 597 6668
spec 6592 590 6669
spec 6489 127 6670
spec 6414 112 6671
spec 6380 17 6672
spec 6322 5 6673
mp 6268 6674 1602
mp 6246 6675 1602
mp 6152 6676 1602
mp 1348 6677 1602
mp 2015 6678 1602
refl 4701
law 6680
subst 6245 4700 112 6679 6681
subst 4705 4706 4702 6243 6682
* 5 4800
* 17 4726
* 5 6685
+ 6684 6686
= 1 4704
* 4948 6684
+ 51 798
* 112 597
* 17 6691
* 6690 6692
= 6693 1
* 51 6684
* 765 6684
+ 6695 6696
* 51 6692
* 798 6692
+ 6698 6699
= 6700 1
+ 6684 6696
+ 6692 6699
+ 6692 1
= 6703 6704
= 6699 1
* 765 4800
* 5 6707
* 798 6691
* 17 6709
= 6710 70
= 6709 1
* 17 5033
* 798 597
* 112 6714
= 6715 335
* 798 1
* 1 798
= 6717 6718
spec 66 765 1602
spec 6719 590 6720
refl 6713
law 6722
subst 6716 5033 4726 6721 6723
* 4850 590
* 112 798
* 6726 1
* 112 6717
= 6727 6728
spec 4766 765 4767
spec 6729 590 6730
* 4857 590
* 798 112
* 6733 597
* 1 597
= 6734 6735
spec 6719 17 6720
refl 6732
law 6738
subst 6736 4857 4850 6737 6739
= 1 6734
* 6733 1
* 798 335
= 6742 6743
* 1036 5
* 6745 1
* 1036 59
= 6746 6747
all 6748
spec 86 765 1602
spec 6749 17 6750
spec 6744 590 6751
subst 6741 6732 6707 6752 6739
subst 6712 6732 6725 6740 6753
subst 6712 6725 6713 6731 6754
subst 6712 6713 6685 6724 6755
refl 6708
law 6757
subst 6711 6707 6685 6756 6758
* 5 765
* 6760 4800
* 17 798
* 6762 1
* 17 6717
= 6763 6764
spec 4807 765 4808
spec 6765 4800 6766
* 765 5
* 6768 4800
* 798 17
* 6770 6691
* 1 6691
= 6771 6772
spec 6719 5 6720
refl 6769
law 6775
subst 6773 6768 6760 6774 6776
= 1 6771
* 6770 1
* 798 70
= 6779 6780
spec 6749 5 6750
spec 6781 4800 6782
subst 6778 6769 6696 6783 6776
subst 6706 6769 6761 6777 6784
subst 6706 6761 6708 6767 6785
subst 6706 6708 6686 6759 6786
refl 6702
law 6788
subst 6705 6696 6686 6787 6789
+ 1 6699
= 6700 6791
spec 56 6684 1602
refl 6697
law 6794
subst 6792 6695 6684 6793 6795
subst 6701 6702 6687 6790 6796
* 6690 1
+ 55 6717
= 6798 6799
spec 3108 765 3109
spec 6800 6684 6801
subst 6694 6697 6687 6797 6802
* 4948 4700
* 6690 4703
= 6805 6798
= 4703 1
* 4126 590
spec 5062 590 5063
= 4703 6735
refl 4700
law 6811
subst 6810 69 4126 4939 6812
subst 6807 6808 6684 6809 6813
refl 6804
law 6815
subst 6806 4700 6684 6814 6816
* 1 4703
= 4704 6818
= 1187 1
+ 1 798
= 3818 6821
spec 15 765 1602
spec 6822 51 6823
+ 798 51
= 1 6825
= 6825 1
+ 798 0
s 6828
= 6829 193
add0 765
law 6831
refl 4985
law 6833
subst 6830 4984 765 6832 6834
addS 765 0
law 6836
subst 6827 4985 1222 6835 6837
refl 4979
law 6839
subst 6826 4979 1222 6838 6840
subst 6820 4979 4948 6824 6841
subst 6819 1222 4948 6842 6681
subst 4705 6804 6689 6817 6843
subst 4705 6689 6687 6803 6844
subst 6688 4701 6687 6845 6681
* 4727 4126
* 597 798
+ 597 6848
* 6849 4728
= 6850 1
* 590 4126
* 4726 4126
+ 6852 6853
* 597 4728
* 6848 4728
+ 6855 6856
= 6857 1
+ 6684 6853
+ 6692 6856
= 6860 6704
= 6856 1
* 5 4850
* 590 6863
* 17 6726
* 597 6865
= 6866 1
* 590 4850
* 5 6868
* 597 6726
* 17 6870
= 6871 70
= 6870 1
* 4800 765
* 6691 1
* 112 4926
= 6875 6876
spec 4766 590 4767
spec 6877 765 6878
* 4812 765
* 597 112
* 6881 798
= 6882 6718
= 4926 6735
spec 66 590 1602
spec 6884 17 6885
refl 6880
law 6887
subst 6883 4812 4800 6886 6888
= 1 6882
* 6881 1
* 597 335
= 6891 6892
* 6768 1
* 765 59
= 6894 6895
all 6896
spec 86 590 1602
spec 6897 17 6898
spec 6893 765 6899
subst 6890 6880 6868 6900 6888
subst 6873 6880 6874 6889 6901
subst 6873 6874 6685 6879 6902
refl 6869
law 6904
subst 6872 6868 6685 6903 6905
* 5 590
* 6907 4850
* 4745 1
* 17 4926
= 6909 6910
spec 4807 590 4808
spec 6911 4850 6912
* 590 5
* 6914 4850
* 4836 6726
* 1 6726
= 6916 6917
spec 6884 5 6885
refl 6915
law 6920
subst 6918 6914 6907 6919 6921
= 1 6916
* 4836 1
* 597 70
= 6924 6925
spec 6897 5 6898
spec 6926 4850 6927
subst 6923 6915 6864 6928 6921
subst 6867 6915 6908 6922 6929
subst 6867 6908 6869 6913 6930
subst 6867 6869 6686 6906 6931
* 765 4126
* 590 6933
* 798 4728
* 597 6935
= 6936 4926
= 6935 1
* 5 4857
* 17 6733
= 6940 70
refl 6939
law 6942
subst 6941 4857 4850 6737 6943
* 6760 17
spec 6765 17 6766
* 6768 17
* 6770 112
= 6948 4859
refl 6947
law 6950
subst 6949 6768 6760 6774 6951
= 1 6948
spec 6781 17 6782
subst 6953 6947 6933 6954 6951
subst 6938 6947 6945 6952 6955
subst 6938 6945 6939 6946 6956
subst 6938 6939 6863 6944 6957
refl 6934
law 6959
subst 6937 6933 6863 6958 6960
* 6848 1
* 597 6717
= 6962 6963
spec 6897 765 6898
spec 6964 4126 6965
subst 6862 6934 6864 6961 6966
subst 6862 6864 6686 6932 6967
refl 6859
law 6969
subst 6861 6853 6686 6968 6970
+ 1 6856
= 6857 6972
= 6855 1
* 5 4812
* 17 6881
= 6976 70
refl 6975
law 6978
subst 6977 4812 4800 6886 6979
* 6907 17
spec 6911 17 6912
* 6914 17
* 4836 112
= 6984 4859
refl 6983
law 6986
subst 6985 6914 6907 6919 6987
= 1 6984
spec 6926 17 6927
subst 6989 6983 6852 6990 6987
subst 6974 6983 6981 6988 6991
subst 6974 6981 6975 6982 6992
subst 6974 6975 6684 6980 6993
refl 6854
law 6995
subst 6973 6852 6684 6994 6996
subst 6858 6859 6687 6971 6997
* 6849 1
+ 4926 6962
= 6999 7000
+ 765 5
* 7002 1
+ 4841 59
= 7003 7004
all 7005
spec 80 590 1602
spec 7006 4726 7007
spec 7001 4126 7008
subst 6851 6854 6687 6998 7009
* 4727 69
* 6849 430
= 7012 6999
refl 7011
law 7014
subst 7013 69 4126 4939 7015
= 4698 4943
= 4679 1
* 4948 590
* 6690 597
= 7020 1
* 51 590
+ 7022 5033
* 51 597
+ 7024 6714
= 7025 1
+ 590 5033
+ 597 6714
= 7028 1679
refl 7027
law 7030
subst 7029 5033 4726 6721 7031
+ 1 6714
= 7025 7033
spec 56 590 1602
refl 7023
law 7036
subst 7034 7022 590 7035 7037
subst 7026 7027 4727 7032 7038
spec 6800 590 6801
subst 7021 7023 4727 7039 7040
= 4679 6735
refl 4673
law 7043
subst 7042 1222 4948 6842 7044
subst 7018 7019 4727 7041 7045
* 4673 69
refl 7047
law 7048
subst 7017 4673 4727 7046 7049
subst 4699 7011 6847 7016 7050
subst 4699 6847 6687 7010 7051
subst 4699 6687 4701 6846 7052
subst 4699 4701 4702 6683 7053
subst 4697 69 193 1602 7054
mp 4678 4694 7055
mp 4675 1602 7056
intro 7057
gen 7058
mp 4637 4672 7059
intro 7060
dne 7061
mp 4634 1602 7062
intro 7063
gen 7064
mp 4630 4631 7065
intro 7066
dne 7067
mp 4628 1602 7068
intro 7069
gen 7070
mp 4623 4624 7071
intro 7072
dne 7073
mp 4626 1602 7074
intro 7075
gen 7076
mp 4623 4624 7077
intro 7078
dne 7079
mp 4621 1602 7080
intro 7081
gen 7082
mp 1310 4618 7083
intro 7084
dne 7085
mp 1512 1602 7086
intro 7087
= 646 4620
= 1 17
imp 1597 191
imp 3217 1272
imp 7092 89
imp 7093 89
imp 3193 7094
imp 7095 89
imp 7096 89
imp 3169 7097
imp 7098 89
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 3167 7111
imp 7112 89
imp 7091 7113
imp 7114 89
imp 7115 191
imp 1597 7116
= 1606 17
imp 7118 89
all 7119
imp 7120 89
imp 7121 191
= 25 590
imp 7123 89
all 7124
imp 7125 89
= 1177 798
imp 1981 1275
imp 7128 89
imp 7129 89
imp 7127 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7126 7144
imp 7145 89
imp 7122 7146
imp 7147 89
imp 7148 191
imp 7121 7149
all 7150
spec 1300 112 1602
spec 7151 17 7152
spec 7117 5 7153
mp 1305 7154 1602
mp 1402 7155 1602
refl 5
law 7157
subst 7090 5 0 7156 7158
* 636 0
* 1 380
= 7160 7161
s 638
+ 7163 1
= 7164 636
imp 7165 89
all 7166
imp 7167 89
imp 7168 191
+ 1022 112
= 7170 1222
= 1046 5231
imp 7172 89
all 7173
imp 7174 89
+ 5236 446
= 17 7176
imp 7177 89
all 7178
imp 7179 89
imp 7180 89
imp 7175 7181
imp 7182 89
imp 7183 89
imp 5225 7184
imp 7185 89
imp 7186 89
imp 258 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
= 637 1424
imp 7196 89
all 7197
imp 7198 89
+ 1429 127
= 17 7200
imp 7201 89
all 7202
imp 7203 89
imp 7204 89
imp 7199 7205
imp 7206 89
imp 7207 89
imp 1421 7208
imp 7209 89
imp 7210 89
imp 258 7211
imp 7212 89
imp 7213 89
all 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 1272
imp 7220 89
imp 7221 89
imp 7195 7222
imp 7223 89
imp 7224 89
imp 7171 7225
imp 7226 89
imp 7227 89
all 7228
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
imp 642 7239
imp 7240 89
imp 7169 7241
imp 7242 89
imp 7243 191
imp 7168 7244
= 1840 17
imp 7246 89
all 7247
imp 7248 89
imp 7249 191
= 25 848
imp 7251 89
all 7252
imp 7253 89
= 1177 1187
imp 1888 1275
imp 7256 89
imp 7257 89
imp 7255 7258
imp 7259 89
imp 7260 89
all 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7254 7272
imp 7273 89
imp 7250 7274
imp 7275 89
imp 7276 191
imp 7249 7277
all 7278
spec 1300 380 1602
spec 7279 168 7280
spec 7245 1 7281
= 7164 6
imp 7283 89
all 7284
imp 7285 89
imp 4613 7286
spec 175 380 1602
spec 7287 17 7288
mp 1305 7289 1602
mp 1407 7282 7290
mp 1509 7291 1602
subst 3282 1 0 7292 3330
= 7160 1
* 0 168
* 0 380
= 1 7296
= 7296 1
+ 51 17
* 0 7299
spec 49 7299 1602
= 7296 48
= 380 1
+ 17 51
+ 1 112
= 113 7305
spec 15 17 1602
spec 7306 51 7307
+ 112 51
= 1 7309
= 7309 1
+ 17 0
s 7312
+ 112 0
s 7314
= 7315 193
add0 17
law 7317
refl 7313
law 7319
subst 7316 7312 17 7318 7320
addS 17 0
law 7322
subst 7311 7313 168 7321 7323
refl 7304
law 7325
subst 7310 7304 168 7324 7326
subst 7303 7304 7299 7308 7327
refl 7295
law 7329
subst 7302 168 7299 7328 7330
subst 7298 7300 0 7301 7331
subst 7297 7295 0 7332 7330
+ 51 112
* 7334 0
mul0 7334
law 7336
* 1 0
= 7160 7338
= 636 1
= 128 1740
spec 15 112 1602
spec 7341 51 7342
= 1 1599
= 1599 1
= 3314 193
add0 112
law 7347
refl 7315
law 7349
subst 7346 7314 112 7348 7350
addS 112 0
law 7352
subst 7345 7315 380 7351 7353
refl 7309
law 7355
subst 7344 7309 380 7354 7356
subst 7340 7309 7334 7343 7357
* 380 0
refl 7359
law 7360
subst 7339 380 7334 7358 7361
subst 7294 7335 0 7337 7362
subst 7294 0 7295 7333 7363
subst 7162 0 1 7293 7364
subst 7089 0 5 7159 7365
mp 1512 1602 7366
intro 7367
mp 4609 7088 7368
intro 7369
dne 7370
intro 7371
intro 7372
gen 7373
gen 7374
gen 7375
gen 7376
mp 1518 4608 7377
intro 7378
mp 1268 1602 1602
intro 7380
intro 7381
mp 1295 1602 7382
intro 7383
dne 7384
mp 1267 7385 1602
intro 7386
intro 7387
gen 7388
gen 7389
gen 7390
mp 1301 7379 7391
intro 7392
mp 1173 1602 1602
intro 7394
intro 7395
mp 1175 1602 7396
intro 7397
dne 7398
mp 1034 7399 4499
* 69 446
= 7401 112
* 430 590
= 7403 127
* 127 112
* 7405 597
= 7406 446
* 446 127
* 7408 765
= 7409 590
* 590 446
* 7411 798
= 7412 1
= 1 597
= 2330 1050
imp 7415 89
all 7416
imp 7417 89
+ 1055 798
= 17 7419
imp 7420 89
all 7421
imp 7422 89
imp 7423 89
imp 7418 7424
imp 7425 89
imp 7426 89
imp 1045 7427
imp 7428 89
imp 7429 89
imp 258 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
= 3701 2211
imp 7439 89
all 7440
imp 7441 89
+ 2216 1036
= 17 7443
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7442 7448
imp 7449 89
imp 7450 89
imp 2209 7451
imp 7452 89
imp 7453 89
imp 258 7454
imp 7455 89
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
all 7460
imp 7461 89
= 740 2211
imp 7463 89
all 7464
imp 7465 89
+ 2216 112
= 17 7467
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
imp 7466 7472
imp 7473 89
imp 7474 89
imp 2209 7475
imp 7476 89
imp 7477 89
imp 258 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7483 89
all 7484
imp 7485 89
= 597 1
imp 7486 7487
imp 7462 7488
= 740 2350
imp 7490 89
all 7491
imp 7492 89
+ 2355 112
= 17 7494
imp 7495 89
all 7496
imp 7497 89
imp 7498 89
imp 7493 7499
imp 7500 89
imp 7501 89
imp 2348 7502
imp 7503 89
imp 7504 89
imp 258 7505
imp 7506 89
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
all 7511
imp 7512 89
imp 7513 104
imp 3883 7514
all 7515
spec 1020 1036 1602
spec 7516 590 7517
spec 7489 17 7518
mp 7438 7519 1602
mp 1075 7520 1602
refl 590
law 7522
subst 7414 590 17 7521 7523
* 1 446
* 7525 798
= 7526 112
= 2191 1087
imp 7528 89
all 7529
imp 7530 89
+ 1092 765
= 17 7532
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 7531 7537
imp 7538 89
imp 7539 89
imp 1083 7540
imp 7541 89
imp 7542 89
imp 258 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
= 740 1050
imp 7552 89
all 7553
imp 7554 89
+ 1055 112
= 17 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
imp 7563 89
imp 1045 7564
imp 7565 89
imp 7566 89
imp 258 7567
imp 7568 89
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
all 7573
imp 7574 89
= 590 1
imp 7575 7576
imp 7438 7577
imp 7486 104
imp 3773 7579
all 7580
spec 1020 798 1602
spec 7581 446 7582
spec 7578 5 7583
mp 7551 7584 1602
mp 1112 7585 1602
subst 1732 446 5 7586 1738
* 70 798
= 7588 112
= 1 446
= 1023 1323
imp 7591 89
all 7592
imp 7593 89
+ 1328 597
= 17 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 89
imp 1320 7603
imp 7604 89
imp 7605 89
imp 258 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
= 2191 2485
imp 7615 89
all 7616
imp 7617 89
+ 2490 765
= 17 7619
imp 7620 89
all 7621
imp 7622 89
imp 7623 89
imp 7618 7624
imp 7625 89
imp 7626 89
imp 2483 7627
imp 7628 89
imp 7629 89
imp 258 7630
imp 7631 89
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
all 7636
imp 7637 89
= 446 1
imp 3700 7639
imp 7638 7640
imp 6176 104
imp 1112 7642
all 7643
spec 1020 597 1602
spec 7644 127 7645
spec 7641 1 7646
mp 7614 7647 1602
imp 589 297
all 7649
all 7650
s 1510
= 637 7652
imp 7653 89
all 7654
imp 7655 89
* 1 7652
+ 7657 127
= 17 7658
imp 7659 89
all 7660
imp 7661 89
imp 7662 89
imp 7656 7663
imp 7664 89
imp 7665 89
imp 7651 7666
imp 7667 89
imp 7668 89
imp 258 7669
imp 7670 89
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
all 7675
imp 7676 89
+ 798 597
= 1035 7678
= 1740 4975
= 127 765
imp 7680 7681
= 1761 13
= 446 5
imp 7683 7684
all 7685
spec 46 112 1602
spec 7686 597 7687
spec 7682 798 7688
+ 1036 127
= 7690 1
+ 1036 765
= 1 7692
refl 7678
law 7694
subst 7693 7678 1036 1602 7695
subst 7691 1036 7678 7696 1602
mp 7679 7689 7697
subst 7677 112 597 7698 1602
mp 3626 7648 7699
refl 127
law 7701
subst 7590 127 1 7700 7702
subst 7589 1 127 7703 1602
subst 7527 5 446 7587 7704
subst 7413 17 590 7524 7705
intro 7706
mp 1148 1602 1602
intro 7708
intro 7709
mp 1150 1602 7710
intro 7711
dne 7712
mp 1148 7707 7713
intro 7714
intro 4575
intro 7716
mp 1150 1602 7717
intro 7718
dne 7719
mp 1146 7715 7720
intro 7721
mp 1151 1602 1602
intro 7723
intro 7724
mp 1153 1602 7725
intro 7726
dne 7727
mp 1151 7722 7728
intro 7729
mp 1112 1602 1602
intro 7731
intro 7732
mp 1153 1602 7733
intro 7734
dne 7735
mp 1112 7730 7736
intro 7737
mp 1154 1602 1602
intro 7739
intro 7740
mp 1156 1602 7741
intro 7742
dne 7743
mp 1154 7738 7744
intro 7745
mp 1075 1602 1602
intro 7747
intro 7748
mp 1156 1602 7749
intro 7750
dne 7751
mp 1075 7746 7752
intro 7753
mp 1157 1602 1602
intro 7755
intro 7756
mp 1159 1602 7757
intro 7758
dne 7759
mp 1157 7754 7760
intro 7761
mp 1037 1602 1602
intro 7763
intro 7764
mp 1159 1602 7765
intro 7766
dne 7767
mp 1037 7762 7768
intro 7769
mp 1160 7770 1602
mp 7410 1602 7771
intro 7772
gen 7773
mp 1162 1602 7774
intro 7775
dne 7776
mp 7407 1602 7777
intro 7778
gen 7779
mp 1165 1602 7780
intro 7781
dne 7782
mp 7404 1602 7783
intro 7784
gen 7785
mp 1168 1602 7786
intro 7787
dne 7788
mp 7402 1602 7789
intro 7790
gen 7791
mp 1171 7400 7792
intro 7793
dne 7794
intro 7795
intro 7796
intro 7797
intro 7798
intro 7799
gen 7800
gen 7801
gen 7802
gen 7803
gen 7804
gen 7805
gen 7806
mp 1263 7393 7807
intro 7808
imp 2089 297
all 7810
all 7811
* 7163 5
s 7813
= 637 7814
imp 7815 89
all 7816
imp 7817 89
* 1 7814
+ 7819 127
= 17 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7818 7825
imp 7826 89
imp 7827 89
imp 7812 7828
imp 7829 89
imp 7830 89
imp 258 7831
imp 7832 89
imp 7833 89
all 7834
imp 7835 89
imp 7836 89
all 7837
imp 7838 89
= 740 7814
imp 7840 89
all 7841
imp 7842 89
+ 7819 112
= 17 7844
imp 7845 89
all 7846
imp 7847 89
imp 7848 89
imp 7843 7849
imp 7850 89
imp 7851 89
imp 7812 7852
imp 7853 89
imp 7854 89
imp 258 7855
imp 7856 89
imp 7857 89
all 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 104
imp 7839 7864
all 7865
all 7866
imp 1020 7867
all 7868
= 637 245
imp 7870 89
all 7871
imp 7872 89
+ 250 127
= 17 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7873 7879
imp 7880 89
imp 7881 89
imp 300 7882
imp 7883 89
imp 7884 89
imp 258 7885
imp 7886 89
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
all 7891
imp 7892 89
imp 917 104
imp 7893 7894
all 7895
all 7896
ind 1020
= 17 1
spec 919 1 1602
mp 917 7900 1602
subst 3282 1 51 7901 3330
spec 919 5 1602
mp 7893 7903 1602
subst 7899 51 1 7902 7904
intro 7905
intro 7906
gen 7907
gen 7908
mp 7897 7898 7909
= 17 385
imp 7911 89
imp 1146 7912
imp 7913 89
imp 7914 89
all 7915
= 169 1222
imp 7917 89
all 7918
imp 7919 89
imp 7920 297
all 7921
all 7922
* 1839 5
s 7924
= 740 7925
imp 7926 89
all 7927
imp 7928 89
* 1 7925
+ 7930 112
= 17 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7929 7936
imp 7937 89
imp 7938 89
imp 7923 7939
imp 7940 89
imp 7941 89
imp 258 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
all 7948
imp 7949 89
= 5 646
imp 7951 89
imp 3389 7952
imp 7953 89
imp 7954 89
all 7955
imp 7956 89
imp 7950 7957
spec 988 17 1602
spec 7958 5 7959
mp 7839 7960 1602
= 17 646
imp 7962 89
imp 3389 7963
imp 7964 89
imp 7965 89
all 7966
= 637 7925
imp 7968 89
all 7969
imp 7970 89
+ 7930 127
= 17 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7971 7977
imp 7978 89
imp 7979 89
imp 7923 7980
imp 7981 89
imp 7982 89
imp 258 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
all 7989
imp 7990 89
= 740 1898
imp 7992 89
all 7993
imp 7994 89
+ 1903 112
= 17 7996
imp 7997 89
all 7998
imp 7999 89
imp 8000 89
imp 7995 8001
imp 8002 89
imp 8003 89
imp 1895 8004
imp 8005 89
imp 8006 89
imp 258 8007
imp 8008 89
imp 8009 89
all 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
* 638 1
= 5 8016
imp 8017 89
imp 4202 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 8015 8023
spec 988 112 1602
spec 8024 5 8025
mp 7991 8026 1602
= 112 17
= 127 1
* 638 17
= 8030 1
mp 7962 1602 1602
intro 8032
intro 8033
mp 7964 1602 8034
intro 8035
dne 8036
subst 3165 17 646 8037 3278
= 8030 8016
= 1046 1224
imp 8040 89
all 8041
imp 8042 89
+ 1229 446
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 8051 89
imp 1221 8052
imp 8053 89
imp 8054 89
imp 258 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
imp 4202 7899
imp 8063 8064
imp 3539 104
imp 1372 8066
all 8067
spec 8068 5 1602
spec 8065 1 8069
= 112 643
imp 8071 89
imp 2015 8072
mp 2015 1602 1602
intro 8074
intro 8075
mp 8073 1602 8076
intro 8077
dne 8078
mp 2015 8070 8079
mp 3389 1602 1602
intro 8081
intro 8082
mp 7964 1602 8083
intro 8084
dne 8085
mp 3389 8080 8086
refl 643
law 8088
subst 8039 5 1 8087 8089
subst 8031 646 17 8038 8090
mp 8071 1602 1602
intro 8092
intro 8093
mp 8073 1602 8094
intro 8095
dne 8096
subst 8029 643 17 8091 8097
mp 8028 1602 8098
intro 8099
gen 8100
mp 7967 8027 8101
intro 8102
dne 8103
mp 37 1602 8104
intro 8105
gen 8106
mp 7916 7961 8107
intro 8108
dne 8109
intro 8110
intro 8111
gen 8112
gen 8113
intro 8114
gen 8115
mp 7869 7910 8116
mp 1021 7809 8117
intro 8118
imp 944 326
all 8120
imp 991 8121
all 8122
imp 917 326
all 8124
ind 991
spec 317 0 1602
subst 326 51 1 7902 8127
intro 8128
gen 8129
mp 8125 8126 8130
= 5 385
imp 8132 89
imp 1146 8133
imp 8134 89
imp 8135 89
all 8136
imp 8137 89
imp 7863 8138
spec 988 5 1602
spec 8139 1 8140
mp 944 8141 1602
subst 7090 5 979 1602 7158
= 313 380
imp 8144 89
all 8145
imp 8146 89
= 313 636
imp 8148 89
all 8149
imp 8150 89
= 313 643
imp 8152 89
all 8153
imp 8154 89
imp 326 8155
imp 8151 8156
spec 333 168 1602
spec 8157 1 8158
spec 317 17 1602
mp 8147 8159 8160
imp 1146 326
spec 8162 1 1602
mp 978 8163 1602
mp 326 8161 8164
subst 326 979 5 8143 8165
intro 8166
mp 980 1602 1602
intro 8168
intro 8169
mp 982 1602 8170
intro 8171
dne 8172
mp 980 8167 8173
intro 8174
mp 978 1602 1602
intro 8176
intro 8177
mp 982 1602 8178
intro 8179
dne 8180
mp 978 8175 8181
intro 8182
mp 983 8183 1602
mp 322 1602 8184
intro 8185
gen 8186
mp 985 8142 8187
intro 8188
dne 8189
intro 8190
gen 8191
intro 8192
gen 8193
mp 8123 8131 8194
mp 992 8119 8195
intro 8196
imp 7916 89
= 112 646
imp 8199 89
imp 3389 8200
imp 8201 89
imp 8202 89
all 8203
imp 8204 89
s 8030
= 7 8206
imp 8207 89
all 8208
imp 8209 89
* 1 8206
+ 8211 5
= 112 8212
imp 8213 89
all 8214
imp 8215 89
imp 8216 89
imp 8210 8217
imp 8218 89
imp 8219 89
all 8220
= 446 270
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 268 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
all 8231
spec 417 5 1602
spec 8232 1 8233
spec 415 112 8234
= 127 8016
imp 8236 89
imp 4202 8237
imp 8238 89
imp 8239 89
all 8240
imp 8241 89
spec 8240 1 1602
= 127 251
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 249 8248
imp 8249 89
= 590 270
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 268 8255
imp 8256 89
= 590 289
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 287 8262
imp 8263 89
imp 8257 8264
imp 1116 8265
all 8266
all 8267
= 169 1121
imp 8269 89
all 8270
imp 8271 89
+ 1126 17
= 127 8273
imp 8274 89
all 8275
imp 8276 89
imp 8277 89
imp 8272 8278
imp 8279 89
imp 8280 89
imp 8268 8281
imp 8282 89
imp 8283 89
imp 8250 8284
imp 8285 89
imp 8286 89
all 8287
imp 8288 89
spec 3387 17 1602
s 5154
= 243 8291
imp 8292 89
all 8293
imp 8294 89
* 1 8291
+ 8296 51
= 112 8297
imp 8298 89
all 8299
imp 8300 89
imp 8301 89
imp 8295 8302
imp 8303 89
* 281 127
s 8305
= 280 8306
imp 8307 89
all 8308
imp 8309 89
* 1 8306
+ 8311 278
= 446 8312
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 8310 8317
imp 8318 89
imp 822 8319
imp 948 8320
all 8321
all 8322
imp 8323 8220
imp 8324 89
imp 8325 89
imp 8304 8326
imp 8327 89
spec 8287 5 1602
mp 8304 1602 1602
= 7 462
imp 8331 89
all 8332
imp 8333 89
* 1 462
+ 8335 5
= 590 8336
imp 8337 89
all 8338
imp 8339 89
imp 8340 89
imp 8334 8341
imp 8342 89
+ 7652 1
s 380
* 8345 446
s 8346
= 8344 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 1510
= 590 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
imp 8343 8360
imp 2267 8361
* 281 590
s 8363
= 280 8364
imp 8365 89
all 8366
imp 8367 89
* 1 8364
+ 8369 278
= 597 8370
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
imp 8368 8375
imp 8376 89
imp 606 8377
imp 1892 8378
all 8379
spec 8380 5 1602
spec 8362 1 8381
= 1679 1022
imp 8383 89
all 8384
imp 8385 89
= 740 765
imp 8387 89
all 8388
imp 8389 89
= 3708 5
imp 8391 89
all 8392
imp 8393 89
= 740 5
imp 8395 89
all 8396
imp 8397 89
imp 8394 8398
imp 8390 8399
= 637 5
imp 8401 89
all 8402
imp 8403 89
imp 108 8404
imp 1560 8405
all 8406
spec 125 6 1602
spec 8407 590 8408
spec 8400 848 8409
mp 948 8410 1602
spec 102 590 1602
mp 8386 8411 8412
mp 2089 8382 8413
mp 822 8414 1602
intro 8415
intro 8416
gen 8417
gen 8418
mp 8323 1602 8419
mp 8219 8420 1602
intro 8421
mp 8325 8330 8422
intro 8423
mp 8328 8329 8424
intro 8425
mp 8289 8290 8426
intro 8427
mp 3389 1602 8428
+ 953 1
* 7163 17
s 8431
= 8430 8432
imp 8433 89
all 8434
imp 8435 89
* 1 8432
+ 8437 952
= 112 8438
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
imp 8436 8443
imp 8444 89
= 637 8432
imp 8446 89
all 8447
imp 8448 89
+ 8437 127
= 112 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8449 8455
imp 8456 89
* 1839 112
s 8458
= 1046 8459
imp 8460 89
all 8461
imp 8462 89
* 1 8459
+ 8464 446
= 127 8465
imp 8466 89
all 8467
imp 8468 89
imp 8469 89
imp 8463 8470
imp 8471 89
= 7 8459
imp 8473 89
all 8474
imp 8475 89
+ 8464 5
= 127 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
imp 8484 8029
imp 8472 8485
* 1896 127
s 8487
= 169 8488
imp 8489 89
all 8490
imp 8491 89
* 1 8488
+ 8493 17
= 446 8494
imp 8495 89
all 8496
imp 8497 89
imp 8498 89
imp 8492 8499
imp 8500 89
= 7 8488
imp 8502 89
all 8503
imp 8504 89
+ 8493 5
= 446 8506
imp 8507 89
all 8508
imp 8509 89
imp 8510 89
imp 8505 8511
imp 8512 89
imp 8513 104
imp 8501 8514
all 8515
= 169 462
imp 8517 89
all 8518
imp 8519 89
+ 8335 17
= 590 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8520 8526
imp 8527 89
imp 8343 104
imp 8528 8529
all 8530
all 8531
= 597 540
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 538 8537
imp 8538 89
= 597 692
imp 8540 89
all 8541
imp 8542 89
imp 8543 89
imp 691 8544
imp 8545 89
imp 8546 104
imp 8539 8547
all 8548
all 8549
all 8550
spec 705 17 1602
spec 8551 5 8552
spec 8532 636 8553
spec 8516 112 8554
spec 8486 646 8555
mp 8457 8556 1602
= 1046 638
imp 8558 89
all 8559
imp 8560 89
= 1606 848
imp 8562 89
all 8563
imp 8564 89
* 848 112
s 8566
= 7 8567
imp 8568 89
all 8569
imp 8570 89
* 1 8567
+ 8572 5
= 127 8573
imp 8574 89
all 8575
imp 8576 89
imp 8577 89
imp 8571 8578
imp 8579 89
+ 1121 1
= 8581 8459
imp 8582 89
all 8583
imp 8584 89
+ 8464 1120
= 127 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8585 8591
imp 8592 89
imp 8580 8593
imp 8565 8594
imp 2089 8320
all 8596
spec 8597 127 1602
spec 8595 1 8598
spec 92 636 1602
mp 8561 8599 8600
mp 8219 8601 1602
mp 8445 8557 8602
mp 8199 8429 8603
intro 8604
mp 8202 8243 8605
intro 8606
mp 8242 1602 8607
intro 8608
gen 8609
mp 8221 8235 8610
intro 8611
dne 8612
intro 8613
mp 932 1602 1602
intro 8615
intro 8616
mp 934 1602 8617
intro 8618
dne 8619
mp 932 8614 8620
intro 8621
mp 855 1602 1602
intro 8623
intro 8624
mp 934 1602 8625
intro 8626
dne 8627
mp 855 8622 8628
intro 8629
mp 935 1602 1602
intro 8631
intro 8632
mp 937 1602 8633
intro 8634
dne 8635
mp 935 8630 8636
intro 8637
mp 258 1602 1602
intro 8639
intro 8640
mp 937 1602 8641
intro 8642
dne 8643
mp 258 8638 8644
intro 8645
mp 938 8646 1602
mp 8205 1602 8647
intro 8648
gen 8649
mp 940 1602 8650
intro 8651
dne 8652
mp 8198 1602 8653
intro 8654
gen 8655
mp 943 1602 8656
intro 8657
dne 8658
intro 8659
gen 8660
gen 8661
mp 989 8197 8662
intro 8663
= 5 51
= 17 51
= 637 8291
imp 8667 89
all 8668
imp 8669 89
+ 8296 127
= 112 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8670 8676
imp 8677 89
= 7 8291
imp 8679 89
all 8680
imp 8681 89
+ 8296 5
= 112 8683
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
imp 8682 8688
imp 8689 89
= 112 1
imp 8690 8691
imp 8678 8692
s 3077
= 169 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 17
= 127 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
= 7 8694
imp 8708 89
all 8709
imp 8710 89
+ 8699 5
= 127 8712
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 8711 8717
imp 8718 89
imp 8719 104
imp 8707 8720
all 8721
= 590 540
imp 8723 89
all 8724
imp 8725 89
imp 8726 89
imp 538 8727
imp 8728 89
= 590 692
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 691 8734
imp 8735 89
imp 8736 104
imp 8729 8737
all 8738
all 8739
all 8740
spec 705 5 1602
spec 8741 1 8742
spec 703 0 8743
spec 8722 17 8744
spec 8693 51 8745
mp 905 8746 1602
mp 258 8747 1602
intro 8748
mp 905 1602 1602
intro 8750
intro 8751
mp 907 1602 8752
intro 8753
dne 8754
mp 905 8749 8755
intro 8756
mp 300 1602 1602
intro 8758
intro 8759
mp 907 1602 8760
intro 8761
dne 8762
mp 300 8757 8763
intro 8764
mp 908 1602 1602
intro 8766
intro 8767
mp 910 1602 8768
intro 8769
dne 8770
mp 908 8765 8771
intro 8772
mp 910 1602 8641
intro 8774
dne 8775
mp 258 8773 8776
intro 8777
mp 911 8778 1602
mp 8666 1602 8779
intro 8780
gen 8781
mp 913 1602 8782
intro 8783
dne 8784
mp 8665 1602 8785
intro 8786
gen 8787
mp 916 1602 8788
intro 8789
dne 8790
intro 8791
gen 8792
mp 920 8664 8793
intro 8794
imp 944 89
all 8796
imp 8797 89
imp 892 8798
all 8799
imp 917 89
all 8801
imp 8802 89
ind 892
spec 8801 51 1602
mp 312 8805 1602
intro 8806
mp 8803 8804 8807
imp 7863 89
all 8809
imp 8810 89
spec 8809 58 1602
s 1626
+ 8813 1
= 8814 7814
imp 8815 89
all 8816
imp 8817 89
+ 7819 1626
= 17 8819
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 8818 8824
imp 8825 89
imp 8826 89
imp 7812 8827
imp 8828 89
imp 8829 89
imp 258 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8835 89
all 8836
imp 8837 89
imp 978 8838
spec 888 5 1602
spec 8839 1 8840
mp 847 8841 1602
mp 886 8812 8842
intro 8843
mp 8811 1602 8844
intro 8845
gen 8846
mp 891 1602 8847
intro 8848
dne 8849
intro 8850
gen 8851
mp 8800 8808 8852
mp 893 8795 8853
intro 8854
* 638 127
s 8856
+ 8857 1
= 8858 7814
imp 8859 89
all 8860
imp 8861 89
+ 7819 8856
= 17 8863
imp 8864 89
all 8865
imp 8866 89
imp 8867 89
imp 8862 8868
imp 8869 89
imp 8870 89
imp 7812 8871
imp 8872 89
imp 8873 89
imp 258 8874
imp 8875 89
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
all 8880
imp 8881 89
* 848 446
s 8883
+ 8884 1
= 8885 7925
imp 8886 89
all 8887
imp 8888 89
+ 7930 8883
= 17 8890
imp 8891 89
all 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 89
imp 7923 8898
imp 8899 89
imp 8900 89
imp 258 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
= 7 459
imp 8910 89
all 8911
imp 8912 89
* 1 459
+ 8914 5
= 590 8915
imp 8916 89
all 8917
imp 8918 89
imp 8919 89
imp 8913 8920
imp 8921 89
imp 8922 277
imp 7920 8923
all 8924
all 8925
imp 8926 89
imp 8897 8927
imp 8928 89
imp 8929 89
all 8930
imp 8931 89
imp 8932 89
all 8933
imp 606 277
imp 1892 8935
all 8936
all 8937
imp 8938 89
imp 8003 8939
imp 8940 89
imp 8941 89
all 8942
imp 8943 89
imp 8944 89
all 8945
imp 8946 89
* 380 17
= 798 767
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 764 8953
imp 8954 89
imp 8955 277
imp 758 8956
all 8957
all 8958
imp 8959 89
imp 754 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
all 8968
all 8969
spec 790 5 1602
spec 8970 1 8971
spec 788 380 8972
spec 8947 8948 8973
* 1022 590
s 8975
+ 8976 1
= 8977 1898
imp 8978 89
all 8979
imp 8980 89
+ 1903 8975
= 17 8982
imp 8983 89
all 8984
imp 8985 89
imp 8986 89
imp 8981 8987
imp 8988 89
imp 8989 89
imp 1895 8990
imp 8991 89
imp 8992 89
imp 258 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 89
all 8999
imp 9000 89
* 1222 597
s 9002
+ 9003 1
= 9004 2137
imp 9005 89
all 9006
imp 9007 89
+ 2142 9002
= 17 9009
imp 9010 89
all 9011
imp 9012 89
imp 9013 89
imp 9008 9014
imp 9015 89
imp 9016 89
imp 2134 9017
imp 9018 89
imp 9019 89
imp 258 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
all 9026
imp 9027 89
= 112 251
imp 9029 89
all 9030
imp 9031 89
imp 9032 89
imp 249 9033
imp 9034 89
= 446 289
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
imp 287 9040
imp 9041 89
imp 8228 9042
imp 1892 9043
all 9044
all 9045
= 112 8982
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
imp 8981 9051
imp 9052 89
imp 9053 89
imp 9046 9054
imp 9055 89
imp 9056 89
imp 9035 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
spec 9026 5 1602
spec 9060 1 1602
= 243 8694
imp 9065 89
all 9066
imp 9067 89
+ 8699 51
= 127 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9068 9074
imp 9075 89
= 313 848
imp 9077 89
all 9078
imp 9079 89
= 313 1022
imp 9081 89
all 9082
imp 9083 89
s 3080
= 7 9085
imp 9086 89
all 9087
imp 9088 89
* 1 9085
+ 9090 5
= 446 9091
imp 9092 89
all 9093
imp 9094 89
imp 9095 89
imp 9089 9096
imp 9097 89
imp 9098 8690
imp 9084 9099
spec 8925 0 1602
spec 9100 51 9101
spec 317 446 1602
mp 9080 9102 9103
mp 9076 9104 1602
mp 258 1602 9105
= 5 597
imp 9107 89
* 281 446
s 9109
= 280 9110
imp 9111 89
all 9112
imp 9113 89
* 1 9110
+ 9115 278
= 590 9116
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
imp 9114 9121
imp 9122 89
+ 281 1
= 9124 1222
imp 9125 89
all 9126
imp 9127 89
+ 8345 1
= 9129 1187
imp 9130 89
all 9131
imp 9132 89
* 8345 590
s 9134
= 7 9135
imp 9136 89
all 9137
imp 9138 89
* 1 9135
+ 9140 5
= 597 9141
imp 9142 89
all 9143
imp 9144 89
imp 9145 89
imp 9139 9146
imp 9147 89
* 8345 127
s 9149
= 7 9150
imp 9151 89
all 9152
imp 9153 89
* 1 9150
+ 9155 5
= 446 9156
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
imp 9154 9161
imp 9162 89
imp 9148 9163
imp 9133 9164
imp 774 8922
imp 2131 9166
all 9167
spec 9168 6 1602
spec 9165 58 9169
= 9129 6
imp 9171 89
all 9172
imp 9173 89
imp 8398 9174
spec 175 6 1602
spec 9175 597 9176
mp 1116 9177 1602
mp 9128 9170 9178
= 740 798
imp 9180 89
all 9181
imp 9182 89
* 380 590
s 9184
= 7 9185
imp 9186 89
all 9187
imp 9188 89
* 1 9185
+ 9190 5
= 597 9191
imp 9192 89
all 9193
imp 9194 89
imp 9195 89
imp 9189 9196
imp 9197 89
= 8344 9135
imp 9199 89
all 9200
imp 9201 89
+ 9140 1510
= 597 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9202 9208
imp 9209 89
imp 9198 9210
imp 9183 9211
* 281 597
s 9213
= 280 9214
imp 9215 89
all 9216
imp 9217 89
* 1 9214
+ 9219 278
= 765 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9218 9225
imp 9226 89
imp 774 9227
imp 1218 9228
all 9229
spec 9230 5 1602
spec 9212 1 9231
mp 1116 9232 1602
all 9168
imp 1454 808
all 9235
all 9236
imp 699 9198
imp 2406 9238
imp 9237 9239
* 168 798
s 9241
= 7 9242
imp 9243 89
all 9244
imp 9245 89
* 1 9242
+ 9247 5
= 1036 9248
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 9246 9253
imp 9254 89
imp 9255 774
imp 1418 9256
all 9257
all 9258
imp 8922 774
imp 2131 9260
imp 9259 9261
all 9262
* 168 1036
s 9264
= 7 9265
imp 9266 89
all 9267
imp 9268 89
* 1 9265
+ 9270 5
= 1179 9271
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
imp 9269 9276
imp 9277 89
imp 9278 807
imp 589 9279
all 9280
all 9281
imp 606 807
imp 815 9283
imp 9282 9284
all 9285
all 9286
* 168 1179
s 9288
= 7 9289
imp 9290 89
all 9291
imp 9292 89
* 1 9289
+ 9294 5
= 1084 9295
imp 9296 89
all 9297
imp 9298 89
imp 9299 89
imp 9293 9300
imp 9301 89
= 1036 599
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 596 9307
imp 9308 89
imp 9302 9309
imp 589 9310
all 9311
all 9312
= 765 718
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
imp 716 9318
imp 9319 89
imp 9320 9255
imp 815 9321
imp 9313 9322
all 9323
all 9324
all 9325
* 168 1084
s 9327
= 7 9328
imp 9329 89
all 9330
imp 9331 89
* 1 9328
+ 9333 5
= 1047 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9332 9339
imp 9340 89
imp 9341 606
imp 589 9342
all 9343
all 9344
imp 822 9278
imp 815 9346
imp 9345 9347
all 9348
all 9349
all 9350
all 9351
= 1076 800
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 797 9357
imp 9358 89
imp 9359 606
imp 589 9360
all 9361
all 9362
= 1084 599
imp 9364 89
all 9365
imp 9366 89
imp 9367 89
imp 596 9368
imp 9369 89
imp 822 9370
imp 815 9371
imp 9363 9372
all 9373
all 9374
all 9375
all 9376
all 9377
spec 831 446 1602
spec 9378 127 9379
spec 9352 112 9380
spec 9326 17 9381
spec 9287 1022 9382
spec 9263 5 9383
spec 9240 1 9384
mp 9234 9385 1602
mp 7920 9386 1602
mp 277 9387 1602
mp 8922 9233 9388
mp 9123 9179 9389
intro 9390
imp 7899 89
imp 9392 8398
imp 121 9393
spec 210 5 1602
spec 9394 597 9395
= 740 6
imp 9397 89
all 9398
imp 9399 89
imp 9400 121
spec 349 5 1602
spec 9401 597 9402
mp 7920 9403 1602
mp 2654 9396 9404
mp 9108 9405 1602
mp 1116 9391 9406
mp 296 1602 9407
intro 9408
* 6 17
s 9410
+ 9411 1
s 6
* 9413 127
s 9414
= 9412 9415
imp 9416 89
all 9417
imp 9418 89
* 1 9415
+ 9420 9410
= 446 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 9419 9426
imp 9427 89
subst 7090 5 597 1602 7158
+ 1189 1
* 1458 127
s 9431
= 9430 9432
imp 9433 89
all 9434
imp 9435 89
* 1 9432
+ 9437 1188
= 446 9438
imp 9439 89
all 9440
imp 9441 89
imp 9442 89
imp 9436 9443
imp 9444 89
s 4706
= 7 9446
imp 9447 89
all 9448
imp 9449 89
* 1 9446
+ 9451 5
= 127 9452
imp 9453 89
all 9454
imp 9455 89
imp 9456 89
imp 9450 9457
imp 9458 89
= 1023 9446
imp 9460 89
all 9461
imp 9462 89
+ 9451 597
= 127 9464
imp 9465 89
all 9466
imp 9467 89
imp 9468 89
imp 9463 9469
imp 9470 89
s 4707
= 2191 9472
imp 9473 89
all 9474
imp 9475 89
* 1 9472
+ 9477 765
= 446 9478
imp 9479 89
all 9480
imp 9481 89
imp 9482 89
imp 9476 9483
imp 9484 89
= 7 9472
imp 9486 89
all 9487
imp 9488 89
+ 9477 5
= 446 9490
imp 9491 89
all 9492
imp 9493 89
imp 9494 89
imp 9489 9495
imp 9496 89
imp 9497 7487
imp 9485 9498
= 169 5193
imp 9500 89
all 9501
imp 9502 89
* 1 5193
+ 9504 17
= 590 9505
imp 9506 89
all 9507
imp 9508 89
imp 9509 89
imp 9503 9510
imp 9511 89
= 7 5193
imp 9513 89
all 9514
imp 9515 89
+ 9504 5
= 590 9517
imp 9518 89
all 9519
imp 9520 89
imp 9521 89
imp 9516 9522
imp 9523 89
imp 9524 104
imp 9512 9525
all 9526
= 169 9185
imp 9528 89
all 9529
imp 9530 89
+ 9190 17
= 597 9532
imp 9533 89
all 9534
imp 9535 89
imp 9536 89
imp 9531 9537
imp 9538 89
imp 9198 104
imp 9539 9540
all 9541
all 9542
= 765 540
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 538 9548
imp 9549 89
= 765 692
imp 9551 89
all 9552
imp 9553 89
imp 9554 89
imp 691 9555
imp 9556 89
imp 9557 104
imp 9550 9558
all 9559
all 9560
all 9561
spec 705 112 1602
spec 9562 17 9563
spec 9543 597 9564
spec 9527 590 9565
spec 9499 1 9566
* 1222 446
s 9568
= 1023 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 597
= 590 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
= 2191 1222
imp 9583 89
all 9584
imp 9585 89
= 2330 1187
imp 9587 89
all 9588
imp 9589 89
* 1187 590
s 9591
= 7 9592
imp 9593 89
all 9594
imp 9595 89
* 1 9592
+ 9597 5
= 597 9598
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
imp 9596 9603
imp 9604 89
imp 9605 9497
imp 9590 9606
spec 9168 597 1602
spec 9607 590 9608
spec 92 1022 1602
mp 9586 9609 9610
mp 9582 9611 1602
mp 9471 9567 9612
= 169 503
imp 9614 89
all 9615
imp 9616 89
* 1 503
+ 9618 17
= 446 9619
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
imp 9617 9624
imp 9625 89
subst 9626 5 597 1602 1602
mp 9459 9613 9627
subst 9445 590 1 9628 1602
subst 9428 597 5 9429 9629
mp 296 1602 9630
intro 9631
mp 9108 9409 9632
intro 9633
dne 9634
intro 9635
intro 9636
gen 9637
gen 9638
mp 7923 1602 9639
mp 8897 9640 1602
intro 9641
mp 8900 9106 9642
intro 9643
mp 8903 9064 9644
intro 9645
mp 9062 9063 9646
intro 9647
intro 9648
mp 8926 1602 1602
intro 9650
intro 9651
mp 8928 1602 9652
intro 9653
dne 9654
mp 8926 9649 9655
intro 9656
mp 8897 1602 1602
intro 9658
intro 9659
mp 8928 1602 9660
intro 9661
dne 9662
mp 8897 9657 9663
intro 9664
mp 8929 9665 1602
mp 9028 1602 9666
intro 9667
gen 9668
mp 8931 1602 9669
intro 9670
dne 9671
mp 9001 1602 9672
intro 9673
gen 9674
mp 8934 8974 9675
intro 9676
dne 9677
intro 9678
mp 754 1602 1602
intro 9680
intro 9681
mp 837 1602 9682
intro 9683
dne 9684
mp 754 9679 9685
intro 9686
mp 835 1602 1602
intro 9688
intro 9689
mp 837 1602 9690
intro 9691
dne 9692
mp 835 9687 9693
intro 9694
mp 838 1602 1602
intro 9696
intro 9697
mp 840 1602 9698
intro 9699
dne 9700
mp 838 9695 9701
intro 9702
mp 840 1602 8641
intro 9704
dne 9705
mp 258 9703 9706
intro 9707
mp 841 9708 1602
mp 8909 1602 9709
intro 9710
gen 9711
mp 843 1602 9712
intro 9713
dne 9714
mp 8882 1602 9715
intro 9716
gen 9717
mp 846 1602 9718
intro 9719
dne 9720
intro 9721
gen 9722
gen 9723
mp 889 8855 9724
intro 9725
* 380 597
s 9727
= 7 9728
imp 9729 89
all 9730
imp 9731 89
* 1 9728
+ 9733 5
= 765 9734
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 9732 9739
imp 9740 89
imp 9741 89
all 9742
imp 807 89
all 9744
imp 9745 89
= 1036 270
imp 9747 89
all 9748
imp 9749 89
imp 9750 89
imp 268 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
all 9756
spec 417 590 1602
spec 9757 446 9758
spec 9746 5 9759
= 169 9728
imp 9761 89
all 9762
imp 9763 89
+ 9733 17
= 765 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9764 9770
imp 9771 89
* 636 765
s 9773
= 7 9774
imp 9775 89
all 9776
imp 9777 89
* 1 9774
+ 9779 5
= 798 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9778 9785
imp 9786 89
* 636 590
s 9788
= 169 9789
imp 9790 89
all 9791
imp 9792 89
* 1 9789
+ 9794 17
= 597 9795
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 9793 9800
imp 9801 89
= 7 9789
imp 9803 89
all 9804
imp 9805 89
+ 9794 5
= 597 9807
imp 9808 89
all 9809
imp 9810 89
imp 9811 89
imp 9806 9812
imp 9813 89
imp 9814 104
imp 9802 9815
* 638 597
s 9817
= 169 9818
imp 9819 89
all 9820
imp 9821 89
* 1 9818
+ 9823 17
= 765 9824
imp 9825 89
all 9826
imp 9827 89
imp 9828 89
imp 9822 9829
imp 9830 89
= 7 9818
imp 9832 89
all 9833
imp 9834 89
+ 9823 5
= 765 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9835 9841
imp 9842 89
imp 9843 104
imp 9831 9844
all 9845
* 380 765
s 9847
= 169 9848
imp 9849 89
all 9850
imp 9851 89
* 1 9848
+ 9853 17
= 798 9854
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
imp 9852 9859
imp 9860 89
= 7 9848
imp 9862 89
all 9863
imp 9864 89
+ 9853 5
= 798 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9865 9871
imp 9872 89
imp 9873 104
imp 9861 9874
all 9875
all 9876
= 1036 540
imp 9878 89
all 9879
imp 9880 89
imp 9881 89
imp 538 9882
imp 9883 89
= 1036 692
imp 9885 89
all 9886
imp 9887 89
imp 9888 89
imp 691 9889
imp 9890 89
imp 9891 104
imp 9884 9892
all 9893
all 9894
all 9895
spec 705 446 1602
spec 9896 127 9897
spec 9877 17 9898
spec 9846 1 9899
spec 9816 5 9900
= 740 127
imp 9902 89
all 9903
imp 9904 89
= 637 446
imp 9906 89
all 9907
imp 9908 89
imp 9787 9814
imp 9909 9910
imp 758 9256
all 9912
spec 9913 17 1602
spec 9911 1 9914
mp 9905 9915 1602
mp 9741 9916 1602
mp 8343 9901 9917
mp 8528 9918 1602
subst 9787 1 5 9919 1602
mp 9772 1602 9920
intro 9921
gen 9922
mp 9743 9760 9923
intro 9924
dne 9925
intro 9926
intro 9927
intro 9928
gen 9929
gen 9930
gen 9931
gen 9932
gen 9933
gen 9934
gen 9935
mp 832 9726 9936
intro 9937
imp 445 365
imp 326 9939
all 9940
+ 1648 1
= 9942 5
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
imp 9941 9947
imp 9948 89
imp 9949 89
imp 326 9950
imp 9951 89
imp 9952 89
all 9953
+ 1312 1
= 9955 5
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 368 9960
imp 9961 89
imp 9962 89
imp 326 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
spec 378 113 1602
spec 9968 5 9969
imp 807 277
imp 948 9971
all 9972
all 9973
imp 9974 89
imp 1004 9975
imp 9976 89
imp 9977 89
all 9978
imp 9979 89
imp 9980 89
all 9981
imp 9982 89
imp 774 725
imp 758 9984
all 9985
all 9986
imp 9987 89
all 9988
= 1650 5
imp 9990 89
all 9991
imp 9992 89
imp 3306 365
imp 326 9994
all 9995
imp 807 725
imp 948 9997
all 9998
all 9999
imp 10000 89
all 10001
imp 10002 89
imp 1687 10003
imp 9996 10004
imp 326 10005
imp 9255 725
imp 589 10007
all 10008
all 10009
imp 10010 89
all 10011
imp 10012 89
imp 1683 10013
imp 368 10014
imp 326 10015
all 10016
= 1179 599
imp 10018 89
all 10019
imp 10020 89
imp 10021 89
imp 596 10022
imp 10023 89
imp 10024 725
imp 589 10025
all 10026
all 10027
imp 10028 89
all 10029
imp 10030 89
imp 8394 10031
imp 368 10032
imp 326 10033
all 10034
all 10035
spec 738 127 1602
spec 10036 112 10037
spec 10017 17 10038
spec 10006 1 10039
mp 326 10040 1602
mp 9941 10041 1602
= 1650 1648
imp 10043 89
all 10044
imp 10045 89
= 1030 1312
imp 10047 89
all 10048
imp 10049 89
imp 9959 1687
imp 10050 10051
spec 1696 1632 1697
spec 10052 1 10053
= 1632 1632
spec 10044 5 1602
mp 10055 10056 1728
intro 10057
mp 10046 10054 10058
mp 9946 10059 1602
mp 9993 10042 10060
= 1046 1121
imp 10062 89
all 10063
imp 10064 89
+ 1126 446
= 17 10066
imp 10067 89
all 10068
imp 10069 89
imp 10070 89
imp 10065 10071
imp 10072 89
imp 9255 277
imp 1116 10074
all 10075
all 10076
imp 10077 89
imp 10073 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
= 637 8813
imp 10087 89
all 10088
imp 10089 89
* 1 8813
+ 10091 127
= 5 10092
imp 10093 89
all 10094
imp 10095 89
imp 10096 89
imp 10090 10097
imp 10098 89
= 127 8915
imp 10100 89
all 10101
imp 10102 89
imp 10103 89
imp 8913 10104
imp 10105 89
= 112 8915
imp 10107 89
all 10108
imp 10109 89
imp 10110 89
imp 8913 10111
imp 10112 89
imp 10106 10113
imp 948 10114
all 10115
all 10116
imp 10117 89
imp 10099 10118
imp 10119 89
imp 10120 89
all 10121
imp 3306 494
imp 326 10123
all 10124
imp 1615 575
imp 326 10126
all 10127
s 1627
= 169 10129
imp 10130 89
all 10131
imp 10132 89
* 1 10129
+ 10134 17
= 5 10135
imp 10136 89
all 10137
imp 10138 89
imp 10139 89
imp 10133 10140
imp 10141 89
= 446 599
imp 10143 89
all 10144
imp 10145 89
imp 10146 89
imp 596 10147
imp 10148 89
imp 10149 613
imp 1116 10150
all 10151
all 10152
imp 10153 89
imp 10142 10154
imp 10155 89
imp 10156 89
all 10157
imp 10158 89
imp 361 10159
imp 10128 10160
imp 571 10161
imp 361 450
imp 326 10163
all 10164
= 5 8521
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
imp 8520 10170
imp 10171 89
= 590 767
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
imp 764 10177
imp 10178 89
= 112 767
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 764 10184
imp 10185 89
imp 10179 10186
imp 589 10187
all 10188
all 10189
imp 10190 89
imp 10172 10191
imp 10192 89
imp 10193 89
all 10194
imp 10195 89
imp 445 10196
imp 10165 10197
imp 441 10198
all 10199
spec 629 1 1602
spec 628 5 10201
spec 10200 112 10202
spec 10162 17 10203
mp 322 10204 1602
mp 10125 10205 1602
= 9955 17
imp 10207 89
all 10208
imp 10209 89
= 113 1312
imp 10211 89
all 10212
imp 10213 89
= 128 6044
imp 10215 89
all 10216
imp 10217 89
+ 6044 1
= 10219 5
imp 10220 89
all 10221
imp 10222 89
imp 10223 710
imp 10218 10224
= 1650 17
imp 10226 89
all 10227
imp 10228 89
imp 108 9993
imp 10229 10230
all 10231
spec 125 17 1602
spec 10232 1648 10233
spec 10225 5 10234
+ 17 446
= 10236 1648
spec 10212 446 1602
spec 7306 446 7307
mp 10237 10238 10239
intro 10240
mp 10214 10235 10241
mp 10210 10242 1602
mp 117 10206 10243
= 1606 1990
imp 10245 89
all 10246
imp 10247 89
+ 1995 590
= 17 10249
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
imp 10248 10254
imp 10255 89
imp 9278 277
imp 1985 10257
all 10258
all 10259
imp 10260 89
imp 10256 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
spec 10267 1 1602
imp 807 10113
imp 948 10271
all 10272
all 10273
imp 10274 89
imp 10099 10275
imp 10276 89
spec 10081 17 1602
mp 10099 1602 1602
= 446 9191
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
imp 9189 10284
imp 10285 89
= 127 9191
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 9189 10291
imp 10292 89
imp 10286 10293
imp 8390 10294
= 446 767
imp 10296 89
all 10297
imp 10298 89
imp 10299 89
imp 764 10300
imp 10301 89
imp 10179 10302
imp 1985 10303
all 10304
spec 10305 5 1602
spec 10295 1 10306
mp 948 10307 1602
* 380 798
s 10309
= 7 10310
imp 10311 89
all 10312
imp 10313 89
* 1 10310
+ 10315 5
= 1036 10316
imp 10317 89
all 10318
imp 10319 89
imp 10320 89
imp 10314 10321
imp 10322 89
imp 10323 10286
imp 8390 10324
imp 9278 10179
imp 1985 10326
all 10327
spec 10328 5 1602
spec 10325 1 10329
mp 948 10330 1602
mp 807 10331 1602
mp 10106 10308 10332
intro 10333
intro 10334
gen 10335
gen 10336
mp 10274 10279 10337
intro 10338
mp 10277 10278 10339
intro 10340
mp 10083 10270 10341
intro 10342
intro 10343
mp 10117 1602 1602
intro 10345
intro 10346
mp 10119 1602 10347
intro 10348
dne 10349
mp 10117 10344 10350
intro 10351
intro 10279
intro 10353
mp 10119 1602 10354
intro 10355
dne 10356
mp 10099 10352 10357
intro 10358
mp 10120 10359 1602
mp 10269 1602 10360
intro 10361
gen 10362
mp 10122 10244 10363
intro 10364
dne 10365
mp 10086 1602 10366
intro 10367
gen 10368
mp 9989 10061 10369
intro 10370
dne 10371
intro 10372
mp 9946 1602 1602
intro 10374
intro 10375
mp 9948 1602 10376
intro 10377
dne 10378
mp 9946 10373 10379
intro 10380
mp 9941 1602 1602
intro 10382
intro 10383
mp 9948 1602 10384
intro 10385
dne 10386
mp 9941 10381 10387
intro 10388
mp 9949 1602 1602
intro 10390
intro 10391
mp 9951 1602 10392
intro 10393
dne 10394
mp 9949 10389 10395
intro 10396
mp 326 1602 1602
intro 10398
intro 10399
mp 9951 1602 10400
intro 10401
dne 10402
mp 326 10397 10403
intro 10404
mp 9952 10405 1602
mp 9983 1602 10406
intro 10407
gen 10408
mp 9954 9970 10409
intro 10410
dne 10411
gen 10412
gen 10413
gen 10414
gen 10415
mp 791 9938 10416
intro 10417
= 169 127
imp 10419 89
all 10420
imp 10421 89
imp 774 10113
imp 10422 10423
all 10424
all 10425
imp 10426 89
all 10427
imp 10428 89
imp 361 10429
all 10430
= 25 17
imp 10432 89
all 10433
imp 10434 89
spec 10430 5 1602
spec 92 5 1602
mp 10435 10436 10437
intro 10438
= 169 636
imp 10440 89
all 10441
imp 10442 89
imp 10443 10423
all 10444
all 10445
imp 10446 89
all 10447
imp 10448 89
imp 501 10449
imp 10430 10450
all 10451
= 2 17
imp 10453 89
all 10454
imp 10455 89
imp 262 726
all 10457
all 10458
imp 10459 89
all 10460
imp 10461 89
imp 10456 10462
ind 10430
= 0 270
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
imp 268 10469
imp 10470 89
imp 8922 10471
imp 262 10472
all 10473
all 10474
spec 10460 0 1602
= 169 17
imp 10477 89
all 10478
imp 10479 89
spec 181 5 1602
= 740 0
imp 10482 89
all 10483
imp 10484 89
imp 97 8398
imp 10485 10486
spec 8407 0 8408
spec 10487 5 10488
mp 262 10489 1602
spec 97 5 1602
mp 10456 10490 10491
mp 10480 10481 10492
intro 10493
dne 10494
intro 10495
intro 10496
gen 10497
gen 10498
mp 10475 10476 10499
intro 10500
intro 10501
mp 10463 10464 10502
mp 361 1602 1602
= 169 638
imp 10505 89
all 10506
imp 10507 89
imp 807 613
imp 10508 10509
all 10510
all 10511
imp 10512 89
all 10513
imp 10514 89
imp 9198 89
all 10516
imp 774 89
all 10518
imp 10519 89
= 798 270
imp 10521 89
all 10522
imp 10523 89
imp 10524 89
imp 268 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
all 10530
spec 417 446 1602
spec 10531 127 10532
spec 10520 5 10533
imp 9255 10186
imp 852 10535
all 10536
all 10537
imp 10538 89
all 10539
imp 10540 89
* 636 446
s 10542
= 169 10543
imp 10544 89
all 10545
imp 10546 89
* 1 10543
+ 10548 17
= 5 10549
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
imp 10547 10554
imp 10555 89
imp 10302 10186
imp 758 10557
all 10558
all 10559
imp 10560 89
imp 10556 10561
imp 10562 89
imp 10563 89
all 10564
= 313 446
imp 10566 89
all 10567
imp 10568 89
= 59 590
imp 10570 89
all 10571
imp 10572 89
imp 3306 10573
imp 326 10574
all 10575
* 638 590
s 10577
= 169 10578
imp 10579 89
all 10580
imp 10581 89
* 1 10578
+ 10583 17
= 5 10584
imp 10585 89
all 10586
imp 10587 89
imp 10588 89
imp 10582 10589
imp 10590 89
= 590 800
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 797 10596
imp 10597 89
= 112 800
imp 10599 89
all 10600
imp 10601 89
imp 10602 89
imp 797 10603
imp 10604 89
imp 10598 10605
imp 948 10606
all 10607
all 10608
imp 10609 89
imp 10591 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 3306 10615
imp 10576 10616
imp 10569 10617
= 313 590
imp 10619 89
all 10620
imp 10621 89
= 59 597
imp 10623 89
all 10624
imp 10625 89
imp 361 10626
imp 326 10627
all 10628
= 5 9765
imp 10630 89
all 10631
imp 10632 89
imp 10633 89
imp 9764 10634
imp 10635 89
= 597 9248
imp 10637 89
all 10638
imp 10639 89
imp 10640 89
imp 9246 10641
imp 10642 89
= 112 9248
imp 10644 89
all 10645
imp 10646 89
imp 10647 89
imp 9246 10648
imp 10649 89
imp 10643 10650
imp 589 10651
all 10652
all 10653
imp 10654 89
imp 10636 10655
imp 10656 89
imp 10657 89
all 10658
imp 10659 89
imp 1615 10660
imp 10629 10661
imp 10622 10662
all 10663
= 765 599
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 596 10669
imp 10670 89
imp 10671 613
imp 589 10672
all 10673
all 10674
imp 10675 89
imp 585 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 361 10681
imp 578 10682
imp 571 10683
all 10684
all 10685
spec 629 5 1602
spec 10686 112 10687
spec 10664 17 10688
spec 10618 1 10689
mp 441 10690 1602
imp 1713 10573
imp 326 10692
spec 10693 1 1602
mp 326 10694 1602
= 25 446
imp 10696 89
all 10697
imp 10698 89
imp 9993 108
imp 10699 10700
spec 125 1 1602
spec 124 112 10702
spec 10701 446 10703
mp 445 10704 1602
mp 3432 10705 1602
mp 1615 10695 10706
intro 10707
intro 10708
gen 10709
mp 453 10691 10710
= 1679 127
imp 10712 89
all 10713
imp 10714 89
imp 8394 108
imp 2654 10716
spec 124 590 10702
spec 10717 112 10718
* 636 597
s 10720
= 7 10721
imp 10722 89
all 10723
imp 10724 89
* 1 10721
+ 10726 5
= 765 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10725 10732
imp 10733 89
= 8 765
imp 10735 89
all 10736
imp 10737 89
imp 10734 10738
= 8 798
imp 10740 89
all 10741
imp 10742 89
imp 807 10743
all 10744
= 8 1036
imp 10746 89
all 10747
imp 10748 89
imp 9753 10749
all 10750
all 10751
spec 634 590 1602
spec 10752 446 10753
spec 10745 17 10754
spec 10739 1 10755
mp 9198 10756 1602
mp 1713 10719 10757
mp 10715 10758 1602
mp 445 10711 10759
imp 9278 10605
imp 2089 10761
all 10762
all 10763
imp 10764 89
all 10765
imp 10766 89
spec 10765 1 1602
= 5 446
imp 10769 89
= 740 597
imp 10771 89
all 10772
imp 10773 89
= 590 9866
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
imp 9865 10779
imp 10780 89
= 127 9866
imp 10782 89
all 10783
imp 10784 89
imp 10785 89
imp 9865 10786
imp 10787 89
imp 10781 10788
imp 10774 10789
= 446 9248
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
imp 9246 10795
imp 10796 89
imp 10643 10797
imp 1116 10798
all 10799
spec 10800 5 1602
spec 10790 1 10801
mp 758 10802 1602
* 380 1036
s 10804
= 7 10805
imp 10806 89
all 10807
imp 10808 89
* 1 10805
+ 10810 5
= 1179 10811
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
imp 10809 10816
imp 10817 89
imp 10818 10781
imp 10774 10819
imp 9302 10643
imp 1116 10821
all 10822
spec 10823 5 1602
spec 10820 1 10824
mp 758 10825 1602
mp 9255 10826 1602
mp 10302 10803 10827
intro 10828
spec 9394 446 9395
spec 9401 446 9402
mp 852 10831 1602
mp 7126 10830 10832
mp 10770 10833 1602
mp 758 10829 10834
mp 10186 1602 10835
intro 10836
* 6 765
s 10838
= 169 10839
imp 10840 89
all 10841
imp 10842 89
* 1 10839
+ 10844 17
= 127 10845
imp 10846 89
all 10847
imp 10848 89
imp 10849 89
imp 10843 10850
imp 10851 89
subst 7090 5 446 1602 7158
* 848 798
s 10854
= 7 10855
imp 10856 89
all 10857
imp 10858 89
* 1 10855
+ 10860 5
= 1036 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
imp 10859 10866
imp 10867 89
* 1022 765
s 10869
= 7 10870
imp 10871 89
all 10872
imp 10873 89
* 1 10870
+ 10875 5
= 127 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10874 10881
imp 10882 89
= 637 10855
imp 10884 89
all 10885
imp 10886 89
+ 10860 127
= 1036 10888
imp 10889 89
all 10890
imp 10891 89
imp 10892 89
imp 10887 10893
imp 10894 89
* 1022 1036
s 10896
= 1046 10897
imp 10898 89
all 10899
imp 10900 89
* 1 10897
+ 10902 446
= 1179 10903
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 10901 10908
imp 10909 89
= 7 10897
imp 10911 89
all 10912
imp 10913 89
+ 10902 5
= 1179 10915
imp 10916 89
all 10917
imp 10918 89
imp 10919 89
imp 10914 10920
imp 10921 89
imp 10922 8029
imp 10910 10923
* 1222 1179
s 10925
= 169 10926
imp 10927 89
all 10928
imp 10929 89
* 1 10926
+ 10931 17
= 1084 10932
imp 10933 89
all 10934
imp 10935 89
imp 10936 89
imp 10930 10937
imp 10938 89
= 7 10926
imp 10940 89
all 10941
imp 10942 89
+ 10931 5
= 1084 10944
imp 10945 89
all 10946
imp 10947 89
imp 10948 89
imp 10943 10949
imp 10950 89
imp 10951 104
imp 10939 10952
all 10953
* 380 1084
s 10955
= 169 10956
imp 10957 89
all 10958
imp 10959 89
* 1 10956
+ 10961 17
= 1047 10962
imp 10963 89
all 10964
imp 10965 89
imp 10966 89
imp 10960 10967
imp 10968 89
= 7 10956
imp 10970 89
all 10971
imp 10972 89
+ 10961 5
= 1047 10974
imp 10975 89
all 10976
imp 10977 89
imp 10978 89
imp 10973 10979
imp 10980 89
imp 10981 104
imp 10969 10982
all 10983
all 10984
= 1076 540
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 538 10990
imp 10991 89
= 1076 692
imp 10993 89
all 10994
imp 10995 89
imp 10996 89
imp 691 10997
imp 10998 89
imp 10999 104
imp 10992 11000
all 11001
all 11002
all 11003
spec 705 798 1602
spec 11004 765 11005
spec 10985 446 11006
spec 10954 112 11007
spec 10924 1 11008
mp 10895 11009 1602
mp 10868 11010 1602
subst 10883 112 1 11011 1602
intro 11012
* 6 1036
s 11014
= 169 11015
imp 11016 89
all 11017
imp 11018 89
* 1 11015
+ 11020 17
= 1179 11021
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 11019 11026
imp 11027 89
subst 1732 446 5 10853 1738
subst 11028 5 446 11029 1602
mp 10868 11013 11030
subst 10852 446 5 10853 11031
mp 10186 1602 11032
intro 11033
mp 10770 10837 11034
intro 11035
dne 11036
intro 11037
intro 11038
gen 11039
gen 11040
mp 10538 10768 11041
intro 11042
intro 11043
mp 10560 1602 1602
intro 11045
intro 11046
mp 10562 1602 11047
intro 11048
dne 11049
mp 10560 11044 11050
intro 11051
mp 10556 1602 1602
intro 11053
intro 11054
mp 10562 1602 11055
intro 11056
dne 11057
mp 10556 11052 11058
intro 11059
mp 10563 11060 1602
mp 10767 1602 11061
intro 11062
gen 11063
mp 10565 10760 11064
intro 11065
dne 11066
mp 10541 1602 11067
intro 11068
gen 11069
mp 10517 10534 11070
intro 11071
dne 11072
mp 10515 1602 11073
intro 11074
gen 11075
mp 10428 10504 11076
intro 11077
dne 11078
intro 11079
= 25 168
imp 11081 89
all 11082
imp 11083 89
imp 186 108
imp 11084 11085
spec 124 193 10702
spec 11086 17 11087
spec 102 1 1602
mp 102 11088 11089
mp 501 11090 1602
mp 361 11080 11091
intro 11092
intro 11093
gen 11094
mp 10452 10503 11095
mp 10431 10439 11096
intro 11097
intro 11098
intro 11099
gen 11100
gen 11101
gen 11102
gen 11103
mp 739 10418 11104
intro 11105
+ 548 5
= 11107 446
imp 11108 89
all 11109
imp 11110 89
imp 11111 89
imp 691 11112
imp 11113 89
+ 548 17
= 11115 446
imp 11116 89
all 11117
imp 11118 89
imp 11119 89
imp 538 11120
imp 11121 89
= 740 10543
imp 11123 89
all 11124
imp 11125 89
* 10543 1
+ 11127 112
= 11128 590
imp 11129 89
all 11130
imp 11131 89
imp 11132 89
imp 11126 11133
imp 11134 89
= 7 10543
imp 11136 89
all 11137
imp 11138 89
+ 11127 5
= 11140 590
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11139 11145
imp 11146 89
imp 11147 7899
imp 11135 11148
* 10578 1
+ 11150 17
= 11151 597
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
imp 10582 11156
imp 11157 89
= 7 10578
imp 11159 89
all 11160
imp 11161 89
+ 11150 5
= 11163 597
imp 11164 89
all 11165
imp 11166 89
imp 11167 89
imp 11162 11168
imp 11169 89
imp 11170 104
imp 11158 11171
all 11172
= 662 765
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 661 11178
imp 11179 89
= 386 765
imp 11181 89
all 11182
imp 11183 89
imp 11184 89
imp 384 11185
imp 11186 89
imp 11187 104
imp 11180 11188
all 11189
all 11190
spec 681 127 1602
spec 11191 263 11192
spec 11173 5 11193
spec 11149 1 11194
+ 10548 5
= 590 11196
imp 11197 89
all 11198
imp 11199 89
imp 11200 89
imp 11139 11201
imp 11202 89
imp 11203 11147
* 592 1
+ 11205 5
= 11206 597
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
imp 596 11211
imp 11212 89
imp 606 11213
all 11214
= 765 270
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 268 11220
imp 11221 89
= 400 765
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 268 11227
imp 11228 89
imp 11222 11229
all 11230
all 11231
spec 686 127 1602
spec 11232 112 11233
spec 11215 17 11234
spec 11204 5 11235
mp 547 11236 1602
mp 11122 11195 11237
spec 11204 1 11235
mp 699 11239 1602
mp 11114 11238 11240
intro 11241
intro 11242
gen 11243
gen 11244
gen 11245
gen 11246
gen 11247
mp 706 11106 11248
intro 11249
mp 268 1602 1602
intro 11251
intro 11252
mp 276 1602 11253
intro 11254
dne 11255
mp 268 1602 11256
mp 274 1602 1602
intro 11258
intro 11259
mp 276 1602 11260
intro 11261
dne 11262
spec 11117 1 1602
* 506 5
+ 11265 17
= 11266 1
subst 7590 127 270 1602 7702
= 11266 42
= 548 539
spec 66 264 1602
spec 11270 1 11271
refl 400
law 11273
subst 11269 399 269 11272 11274
subst 11267 270 127 11268 11275
mp 401 11264 11276
intro 11277
mp 11119 1602 11278
intro 11279
gen 11280
mp 273 11263 11281
intro 11282
dne 11283
mp 404 11257 11284
intro 11285
intro 11286
gen 11287
gen 11288
gen 11289
gen 11290
mp 687 11250 11291
intro 11292
imp 648 89
all 11294
+ 643 17
= 644 11296
= 1740 7305
= 127 112
imp 11298 11299
spec 7686 17 7687
spec 11300 643 11301
+ 8030 127
= 11303 1
+ 8016 112
+ 8030 112
= 11305 11306
imp 361 7899
imp 121 11308
spec 214 5 1602
spec 11309 1 11310
= 740 638
imp 11312 89
all 11313
imp 11314 89
= 637 848
imp 11316 89
all 11317
imp 11318 89
+ 952 112
= 11320 590
+ 8016 127
= 11322 590
imp 11323 204
imp 11321 11324
imp 11319 11325
= 1046 1022
imp 11327 89
all 11328
imp 11329 89
+ 1120 127
= 11331 597
* 848 1
+ 11333 446
= 11334 597
imp 11335 204
imp 11332 11336
imp 11330 11337
all 11338
= 1606 1222
imp 11340 89
all 11341
imp 11342 89
+ 1989 446
= 11344 765
* 1022 1
+ 11346 17
= 11347 765
imp 11348 204
imp 11345 11349
imp 11343 11350
all 11351
all 11352
= 637 1187
imp 11354 89
all 11355
imp 11356 89
+ 1223 112
= 11358 798
* 1222 1
+ 11360 17
= 11361 798
imp 11362 204
imp 11359 11363
imp 11357 11364
all 11365
all 11366
all 11367
= 644 1036
= 647 1036
imp 11370 204
imp 11369 11371
imp 642 11372
all 11373
all 11374
all 11375
all 11376
spec 656 446 1602
spec 11377 127 11378
spec 11368 17 11379
spec 11353 112 11380
spec 11339 1 11381
spec 11326 5 11382
mp 11315 11383 1602
mp 648 11384 1602
mp 645 11385 1602
mp 108 11311 11386
= 1046 848
imp 11388 89
all 11389
imp 11390 89
= 11303 590
= 11305 590
imp 11393 361
imp 11392 11394
imp 11391 11395
= 1606 1022
imp 11397 89
all 11398
imp 11399 89
+ 1120 446
= 11401 597
+ 11333 127
= 11403 597
imp 11404 204
imp 11402 11405
imp 11400 11406
all 11407
= 1023 1222
imp 11409 89
all 11410
imp 11411 89
+ 1989 590
= 11413 765
imp 11414 11349
imp 11412 11415
all 11416
all 11417
spec 11368 112 11379
spec 11418 17 11419
spec 11408 5 11420
spec 11396 1 11421
mp 642 11422 1602
mp 645 11423 1602
mp 648 11424 1602
mp 204 11387 11425
subst 7090 5 1 11426 7158
subst 3282 1 5 11427 3330
refl 11296
law 11429
subst 11307 5 1 11428 11430
= 1 11320
refl 647
law 11433
subst 11432 647 446 1602 11434
subst 7576 647 11296 11431 11435
subst 11304 446 11296 11436 1602
mp 11297 11302 11437
mp 8028 1602 11438
intro 11439
gen 11440
mp 11295 1602 11441
intro 11442
dne 11443
mp 37 1602 11444
intro 11445
gen 11446
mp 665 1602 11447
intro 11448
dne 11449
intro 11450
mp 673 1602 1602
intro 11452
intro 11453
mp 675 1602 11454
intro 11455
dne 11456
mp 673 11451 11457
intro 11458
mp 384 1602 1602
intro 11460
intro 11461
mp 675 1602 11462
intro 11463
dne 11464
mp 384 11459 11465
intro 11466
mp 676 11467 1602
intro 11468
mp 666 1602 1602
intro 11470
intro 11471
mp 668 1602 11472
intro 11473
dne 11474
mp 666 11469 11475
intro 11476
mp 661 1602 1602
intro 11478
intro 11479
mp 668 1602 11480
intro 11481
dne 11482
mp 661 11477 11483
intro 11484
mp 669 11485 1602
intro 11486
intro 11487
gen 11488
gen 11489
gen 11490
gen 11491
mp 682 11293 11492
intro 11493
s 11303
+ 11495 1
= 11496 11303
imp 11497 89
all 11498
imp 11499 89
spec 181 644 1602
+ 11320 1
= 11502 11303
imp 11503 89
all 11504
imp 11505 89
= 11496 11320
imp 11507 89
all 11508
imp 11509 89
+ 8566 446
s 11511
+ 11512 1
* 848 17
+ 11514 127
= 11513 11515
imp 11516 89
all 11517
imp 11518 89
+ 11515 1
= 11520 5
imp 11521 89
all 11522
imp 11523 89
= 11513 5
imp 11525 89
all 11526
imp 11527 89
imp 11524 11528
imp 11519 11529
* 1022 127
+ 11531 590
s 11532
+ 11533 1
= 11534 17
imp 11535 89
all 11536
imp 11537 89
= 11534 5
imp 11539 89
all 11540
imp 11541 89
imp 108 11542
imp 11538 11543
all 11544
s 644
spec 125 11546 1602
spec 11545 647 11547
spec 11530 644 11548
+ 8030 638
+ 11550 1
= 11551 11320
imp 11552 89
all 11553
imp 11554 89
= 11496 11550
imp 11556 89
all 11557
imp 11558 89
+ 8566 848
= 11513 11560
imp 11561 89
all 11562
imp 11563 89
+ 11560 1
= 11565 5
imp 11566 89
all 11567
imp 11568 89
imp 11569 11528
imp 11564 11570
+ 643 636
spec 11545 11572 11547
spec 11571 647 11573
+ 8030 636
+ 11575 1
= 11576 11550
imp 11577 89
all 11578
imp 11579 89
= 11496 11575
imp 11581 89
all 11582
imp 11583 89
+ 8566 638
= 11513 11585
imp 11586 89
all 11587
imp 11588 89
+ 11585 1
= 11590 5
imp 11591 89
all 11592
imp 11593 89
imp 11594 11528
imp 11589 11595
+ 643 380
spec 11545 11597 11547
spec 11596 11572 11598
= 11546 11597
= 11495 1
imp 11601 11528
spec 110 11546 1602
spec 11602 11597 11603
= 1 11575
addS 643 112
law 11606
refl 11597
law 11608
subst 11605 11597 11546 11607 11609
mp 11600 11604 11610
mp 11584 11599 11611
+ 8030 1
= 11613 8030
imp 11614 89
all 11615
imp 11616 89
+ 8566 1
= 11618 8566
imp 11619 89
all 11620
imp 11621 89
+ 8566 5
= 11590 11623
imp 11624 89
all 11625
imp 11626 89
imp 4613 11627
imp 11622 11628
+ 11531 1
= 11630 11531
imp 11631 89
all 11632
imp 11633 89
+ 11531 17
+ 11635 1
+ 11531 5
= 11636 11637
imp 11638 89
all 11639
imp 11640 89
imp 108 11641
imp 11634 11642
all 11643
+ 9568 1
= 11645 112
imp 11646 89
all 11647
imp 11648 89
+ 9568 17
+ 11650 1
= 11651 135
imp 11652 89
all 11653
imp 11654 89
imp 108 11655
imp 11649 11656
all 11657
all 11658
spec 144 643 1602
spec 11659 643 11660
spec 11644 380 11661
spec 11629 636 11662
spec 92 643 1602
mp 11617 11663 11664
mp 642 11665 1602
mp 11580 11612 11666
mp 11559 11574 11667
+ 952 1
= 11669 11320
imp 11670 89
all 11671
imp 11672 89
= 11551 952
imp 11674 89
all 11675
imp 11676 89
= 11565 11514
imp 11678 89
all 11679
imp 11680 89
+ 11514 1
= 11682 5
imp 11683 89
all 11684
imp 11685 89
imp 11686 11569
imp 11681 11687
+ 11531 1022
+ 11689 1
= 11690 17
imp 11691 89
all 11692
imp 11693 89
= 11690 5
imp 11695 89
all 11696
imp 11697 89
imp 108 11698
imp 11694 11699
all 11700
spec 125 11572 1602
spec 11701 646 11702
spec 11688 647 11703
* 638 168
+ 11705 1
= 11706 952
imp 11707 89
all 11708
imp 11709 89
= 11551 11705
imp 11711 89
all 11712
imp 11713 89
* 848 380
= 11565 11715
imp 11716 89
all 11717
imp 11718 89
+ 11715 1
= 11720 5
imp 11721 89
all 11722
imp 11723 89
imp 11724 11569
imp 11719 11725
* 636 6
spec 11701 11727 11702
spec 11726 646 11728
= 11572 11727
= 11550 1
imp 11731 11569
spec 110 11572 1602
spec 11732 11727 11733
= 1 11705
mulS 636 5
law 11736
refl 11727
law 11738
subst 11735 11727 11572 11737 11739
mp 11730 11734 11740
mp 11714 11729 11741
= 11720 1120
imp 11743 89
all 11744
imp 11745 89
imp 8398 11746
imp 8565 11747
= 1023 1022
imp 11749 89
all 11750
imp 11751 89
+ 4709 1
= 11753 1989
imp 11754 89
all 11755
imp 11756 89
imp 108 11757
imp 11752 11758
all 11759
* 1222 17
+ 11761 1
= 11762 148
imp 11763 89
all 11764
imp 11765 89
imp 108 11766
imp 2195 11767
all 11768
all 11769
spec 157 636 1602
spec 11770 636 11771
spec 11760 6 11772
spec 11748 1 11773
mp 8561 11774 8600
mp 186 11775 1602
mp 11710 11742 11776
mp 11677 11704 11777
= 647 647
spec 11671 17 1602
mp 11779 11780 11434
intro 11781
mp 11673 11778 11782
mp 11555 11668 11783
mp 11510 11549 11784
= 647 644
= 11320 1
imp 11787 11524
spec 110 647 1602
spec 11788 644 11789
= 1 11303
refl 644
law 11792
subst 11791 644 446 1602 11793
subst 11787 446 644 11794 1602
mp 11786 11790 11795
mp 11506 11785 11796
mp 11500 11501 11797
intro 11798
imp 204 89
spec 236 1 1602
spec 235 5 11801
mp 11800 11802 1602
mp 186 11799 11803
intro 11804
dne 11805
intro 11806
intro 11807
intro 11808
gen 11809
gen 11810
gen 11811
gen 11812
gen 11813
gen 11814
mp 657 11494 11815
intro 11816
+ 5 269
= 11818 127
spec 10697 269 1602
* 5 506
+ 17 11821
= 11822 1
= 25 42
spec 15 5 1602
spec 11824 269 11825
subst 11823 270 127 11268 11826
mp 11819 11820 11827
intro 11828
mp 10699 1602 11829
intro 11830
gen 11831
mp 273 11263 11832
intro 11833
dne 11834
intro 11835
gen 11836
gen 11837
gen 11838
gen 11839
mp 635 11817 11840
intro 11841
= 7 127
imp 11843 89
all 11844
imp 11845 89
* 6 446
s 11847
* 11848 1
* 10543 17
s 11850
= 11849 11851
imp 11852 89
all 11853
imp 11854 89
imp 11846 11855
all 11856
imp 11857 89
all 11858
imp 204 450
imp 326 11860
all 11861
* 6 590
s 11863
* 11864 1
* 9185 17
s 11866
= 11865 11867
imp 11868 89
all 11869
imp 11870 89
imp 501 11871
all 11872
imp 11873 89
all 11874
imp 11875 89
imp 11862 11876
imp 441 11877
spec 520 17 1602
spec 11878 5 11879
mp 571 11880 1602
mp 578 11881 1602
+ 10548 112
= 5 11883
imp 11884 89
all 11885
imp 11886 89
imp 11887 89
imp 11126 11888
imp 11889 89
imp 774 10186
imp 758 11891
all 11892
all 11893
imp 11894 89
imp 11890 11895
imp 11896 89
imp 11897 89
all 11898
imp 11899 89
s 11265
* 505 446
+ 11902 17
* 11901 11903
+ 446 11904
= 11905 540
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 538 11910
imp 11911 89
* 10578 112
s 11913
* 10577 597
+ 11915 127
* 11914 11916
+ 597 11917
= 11918 599
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 596 11923
imp 11924 89
imp 606 11925
imp 589 11926
all 11927
all 11928
imp 11929 89
imp 11912 11930
imp 11931 89
s 399
* 263 127
+ 11934 5
* 11933 11935
+ 127 11936
spec 11898 11937 1602
= 25 505
imp 11939 89
all 11940
imp 11941 89
imp 121 9400
spec 175 5 1602
spec 11943 263 11944
= 128 505
imp 11946 89
all 11947
imp 11948 89
imp 9993 121
imp 3401 11950
= 128 17
imp 11952 89
all 11953
imp 11954 89
imp 108 710
imp 11955 11956
all 11957
spec 125 5 1602
spec 11958 112 11959
spec 11951 263 11960
mp 1565 11961 1602
+ 3080 1
= 11963 505
imp 11964 89
all 11965
imp 11966 89
= 128 3080
imp 11968 89
all 11969
imp 11970 89
* 51 446
= 1650 11972
imp 11973 89
all 11974
imp 11975 89
+ 11972 1
= 11977 5
imp 11978 89
all 11979
imp 11980 89
imp 11981 9993
imp 11976 11982
= 1030 17
imp 11984 89
all 11985
imp 11986 89
imp 108 1687
imp 11987 11988
all 11989
spec 125 112 1602
spec 11990 3077 11991
spec 11983 263 11992
= 112 3077
imp 8029 9993
spec 110 112 1602
spec 11995 3077 11996
= 1 3080
refl 3077
law 11999
subst 11998 3077 112 3097 12000
mp 11994 11997 12001
mp 11971 11993 12002
= 128 127
imp 12004 89
all 12005
imp 12006 89
= 11977 643
imp 12008 89
all 12009
imp 12010 89
imp 9993 12011
imp 8151 12012
= 313 638
imp 12014 89
all 12015
imp 12016 89
+ 5154 1
= 12018 952
imp 12019 89
all 12020
imp 12021 89
imp 108 12022
imp 12017 12023
all 12024
= 12018 148
imp 12026 89
all 12027
imp 12028 89
imp 108 12029
imp 571 12030
all 12031
all 12032
spec 157 51 1602
spec 12033 168 12034
spec 12025 112 12035
spec 12013 112 12036
mp 8147 12037 8160
spec 92 112 1602
mp 12007 12038 12039
mp 11967 12003 12040
mp 11949 11962 12041
mp 11942 11945 12042
mp 538 1602 12043
* 1 11935
+ 12045 127
* 12046 264
+ 12047 5
= 11937 12048
spec 11907 12046 1602
s 548
* 12051 11903
+ 446 12052
* 1 11903
+ 12054 446
* 12055 506
+ 12056 17
= 12053 12057
s 11127
* 10542 590
+ 12060 5
* 12059 12061
+ 590 12062
* 1 12061
+ 12064 590
* 12065 10543
+ 12066 5
= 12063 12067
all 12068
s 11150
* 10577 17
+ 12071 5
* 12070 12072
+ 17 12073
* 1 12072
+ 12075 17
* 12076 10578
+ 12077 5
= 12074 12078
all 12079
all 12080
spec 533 263 1602
spec 12081 127 12082
spec 12069 5 12083
spec 12058 1 12084
mp 12049 12050 12085
intro 12086
mp 11909 12044 12087
intro 12088
mp 11912 1602 12089
= 11205 11917
imp 12091 89
all 12092
imp 12093 89
* 9728 1
= 12095 5
imp 12096 89
all 12097
imp 12098 89
= 7002 9765
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 9764 12104
imp 12105 89
imp 12099 12106
imp 9772 12107
+ 12060 112
* 11851 12109
= 169 9774
imp 12111 89
all 12112
imp 12113 89
+ 9779 17
= 798 12115
imp 12116 89
all 12117
imp 12118 89
imp 12119 89
imp 12114 12120
imp 12121 89
* 9774 1
= 12123 5
imp 12124 89
all 12125
imp 12126 89
+ 798 5
= 12128 12115
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12114 12133
imp 12134 89
imp 12127 12135
imp 12122 12136
all 12137
= 169 10310
imp 12139 89
all 12140
imp 12141 89
+ 10315 17
= 1036 12143
imp 12144 89
all 12145
imp 12146 89
imp 12147 89
imp 12142 12148
imp 12149 89
* 10310 1
= 12151 5
imp 12152 89
all 12153
imp 12154 89
+ 1036 5
= 12156 12143
imp 12157 89
all 12158
imp 12159 89
imp 12160 89
imp 12142 12161
imp 12162 89
imp 12155 12163
imp 12150 12164
all 12165
all 12166
= 1179 540
imp 12168 89
all 12169
imp 12170 89
imp 12171 89
imp 538 12172
imp 12173 89
+ 1179 5
= 12175 540
imp 12176 89
all 12177
imp 12178 89
imp 12179 89
imp 538 12180
imp 12181 89
imp 552 12182
imp 12174 12183
all 12184
all 12185
all 12186
spec 566 590 1602
spec 12187 446 12188
spec 12167 5 12189
spec 12138 1 12190
spec 12108 12110 12191
mp 606 12192 1602
= 11205 11914
imp 12194 89
all 12195
imp 12196 89
* 848 597
s 12198
* 12199 127
s 12200
= 12095 12201
imp 12202 89
all 12203
imp 12204 89
* 12201 5
= 12095 12206
imp 12207 89
all 12208
imp 12209 89
imp 12205 12210
= 12123 17
imp 12212 89
all 12213
imp 12214 89
= 12123 69
imp 12216 89
all 12217
imp 12218 89
imp 12215 12219
all 12220
spec 346 11848 1602
spec 12221 11851 12222
spec 12211 12109 12223
* 6 597
s 12225
* 12226 1
= 12227 12201
imp 12228 89
all 12229
imp 12230 89
imp 2987 12231
spec 12232 5 1602
mp 589 12233 1602
mp 12197 12224 12234
mp 12094 12193 12235
intro 12236
intro 12237
gen 12238
gen 12239
mp 11929 12090 12240
intro 12241
mp 11932 11938 12242
intro 12243
mp 11900 1602 12244
intro 12245
gen 12246
mp 11859 11882 12247
intro 12248
dne 12249
intro 12250
intro 12251
intro 12252
gen 12253
gen 12254
gen 12255
gen 12256
mp 630 11842 12257
intro 12258
mp 538 1602 1602
intro 12260
intro 12261
mp 546 1602 12262
intro 12263
dne 12264
mp 538 1602 12265
mp 544 1602 1602
intro 12267
intro 12268
mp 546 1602 12269
intro 12270
dne 12271
+ 590 17
= 12273 11883
imp 12274 89
all 12275
imp 12276 89
= 11127 17
imp 12278 89
all 12279
+ 10583 127
= 3168 12281
imp 12282 89
all 12283
imp 12284 89
* 8 10543
+ 12286 112
= 12273 12287
spec 12283 8 1602
* 18 10578
+ 12290 127
= 7305 12291
* 5 10543
+ 12293 112
subst 7414 590 12294 1602 7523
* 17 10578
+ 12296 127
+ 12297 1
= 12298 12291
* 10578 5
= 1 12300
refl 11127
law 12302
subst 12301 11127 17 1602 12303
subst 3165 17 11127 12304 3278
+ 12297 12300
= 12306 1
* 127 446
* 1 12308
* 5 12308
+ 4798 112
+ 12310 12311
+ 5 12312
+ 7525 12313
+ 12309 12314
+ 1 12315
= 1 12291
= 12291 1
+ 12310 4798
+ 5 12319
+ 7525 12320
+ 12309 12321
+ 1 12322
+ 12323 112
* 446 590
* 5 12325
* 17 12325
+ 12327 4800
+ 17 12328
+ 6907 12329
+ 12326 12330
+ 5 12331
+ 12332 127
= 12333 1
+ 12322 112
+ 1 12335
+ 12331 127
+ 5 12337
= 12338 8
= 12337 1
+ 12321 112
+ 12309 12341
+ 12330 127
+ 12326 12343
+ 12326 1
= 12344 12345
= 12343 1
+ 12320 112
+ 7525 12348
+ 12329 127
+ 6907 12350
+ 6907 1
= 12351 12352
= 12350 1
+ 12319 112
+ 5 12355
+ 12328 127
+ 17 12357
= 12358 25
+ 12328 1
+ 4800 1
+ 12327 12361
= 12360 12362
* 590 597
* 112 12364
+ 12365 5
+ 12366 1
+ 12365 8
= 12367 12368
all 12369
spec 23 12310 1602
spec 12370 4798 12371
spec 12363 112 12372
refl 12356
law 12374
subst 12359 12355 12312 12373 12375
+ 12329 1
+ 17 12360
= 12377 12378
+ 112 8
= 159 12380
all 12381
spec 23 5 1602
spec 12382 12319 12383
spec 12379 112 12384
subst 12354 12356 12313 12376 12385
refl 12349
law 12387
subst 12353 12348 12313 12386 12388
+ 12330 1
+ 6907 12377
= 12390 12391
+ 4745 5
+ 12393 1
+ 4745 8
= 12394 12395
all 12396
spec 23 7525 1602
spec 12397 12320 12398
spec 12392 112 12399
subst 12347 12349 12314 12389 12400
refl 12342
law 12402
subst 12346 12341 12314 12401 12403
+ 12331 1
+ 12326 12390
= 12405 12406
* 17 12364
+ 12408 5
+ 12409 1
+ 12408 8
= 12410 12411
all 12412
spec 23 12309 1602
spec 12413 12321 12414
spec 12407 112 12415
subst 12340 12342 12315 12404 12416
refl 12336
law 12418
subst 12339 12335 12315 12417 12419
+ 12332 1
+ 5 12405
= 12421 12422
spec 22 12322 1771
spec 12423 112 12424
subst 12334 12336 12316 12420 12425
= 12291 1740
= 12290 1
+ 12308 446
+ 51 12429
* 13 12430
+ 5 17
+ 12325 590
+ 51 12433
* 12432 12434
= 12435 1
+ 12309 7525
+ 1 12437
+ 12438 12320
+ 12326 6907
+ 5 12440
+ 12441 12329
= 12442 1
+ 12437 12320
+ 1 12444
+ 12440 12329
+ 5 12446
= 12447 8
+ 12440 1
+ 12326 12352
= 12449 12450
spec 12413 7525 12414
spec 12451 12320 12452
refl 12445
law 12454
subst 12448 12444 12322 12453 12455
+ 12441 1
+ 5 12449
= 12457 12458
spec 22 12437 1771
spec 12459 12320 12460
subst 12443 12445 12323 12456 12461
* 1 12430
* 5 12430
+ 12463 12464
* 5 12434
* 17 12434
+ 12466 12467
= 12468 1
+ 12438 12464
+ 12441 12467
= 12471 12457
= 12467 1
* 5 51
* 5 12429
+ 12474 12475
* 17 51
* 17 12433
+ 12477 12478
= 12479 1
+ 5 12475
+ 17 12478
= 12482 25
+ 12325 1
* 17 12484
+ 12327 70
= 12485 12486
* 112 8
+ 148 335
= 12488 12489
all 12490
spec 74 5 1602
spec 12491 12308 12492
spec 12487 446 12493
refl 12481
law 12495
subst 12483 12475 12319 12494 12496
+ 1 12478
= 12479 12498
spec 53 5 1602
refl 12476
law 12501
subst 12499 12474 5 12500 12502
subst 12480 12481 12320 12497 12503
* 17 313
+ 12477 70
= 12505 12506
spec 12491 51 12492
spec 12507 12429 12508
subst 12473 12476 12320 12504 12509
refl 12470
law 12511
subst 12472 12464 12320 12510 12512
+ 1 12467
= 12468 12514
= 12466 1
* 1 12429
+ 52 12517
* 5 12433
+ 12474 12519
= 12520 1
+ 1 12517
+ 5 12519
= 12523 8
* 5 12484
+ 12326 59
= 12525 12526
spec 74 1 1602
spec 73 12308 12528
spec 12527 446 12529
refl 12522
law 12531
subst 12524 12517 12437 12530 12532
+ 1 12519
= 12520 12534
spec 53 1 1602
refl 12518
law 12537
subst 12535 52 1 12536 12538
subst 12521 12522 12438 12533 12539
* 5 313
+ 12474 59
= 12541 12542
spec 73 51 12528
spec 12543 12429 12544
subst 12516 12518 12438 12540 12545
refl 12465
law 12547
subst 12515 12463 12438 12546 12548
subst 12469 12470 12439 12513 12549
* 12432 1
+ 59 70
= 12551 12552
spec 80 1 1602
spec 79 5 12554
spec 12553 12430 12555
subst 12436 12465 12439 12550 12556
subst 12436 12439 12323 12462 12557
* 13 10543
* 12432 10578
= 12560 12551
= 10578 1
+ 12429 51
+ 12433 51
= 12564 1
+ 12308 3039
+ 12325 313
+ 51 12484
= 12567 12568
+ 12364 8
+ 12364 1
+ 5 12571
= 12570 12572
all 12573
spec 34 12308 1602
spec 12574 51 12575
spec 12569 446 12576
+ 12308 1620
+ 12325 1623
= 12579 12484
refl 12578
law 12581
subst 12580 1620 3039 3045 12582
+ 12433 1
+ 12325 1030
= 12584 12585
+ 12364 5
+ 12587 1
= 12588 12570
all 12589
spec 23 12308 1602
spec 12590 446 12591
spec 12586 51 12592
subst 12565 12578 12566 12583 12593
subst 12565 12566 12430 12577 12594
s 12429
= 1 12564
+ 12429 0
s 12598
+ 12433 0
s 12600
= 12601 193
add0 12429
law 12603
refl 12599
law 12605
subst 12602 12598 12429 12604 12606
addS 12429 0
law 12608
subst 12565 12599 12596 12607 12609
refl 12563
law 12611
subst 12597 12563 12596 12610 12612
= 10578 193
= 10577 1
* 1750 446
* 3039 590
= 12617 1
+ 446 12308
spec 3043 12308 3044
+ 11972 12308
+ 7022 12325
+ 1 12325
= 12622 12623
spec 56 446 1602
refl 12621
law 12626
subst 12624 11972 446 12625 12627
* 3039 1
+ 55 3140
= 12629 12630
spec 3108 127 3109
spec 12631 446 12632
subst 12618 12621 12619 12628 12633
subst 12618 12619 12429 12620 12634
= 10577 3088
refl 10542
law 12637
subst 12636 636 1750 3325 12638
subst 12615 12616 12429 12635 12639
refl 10543
law 12641
subst 12614 10542 12429 12640 12642
subst 12562 12596 12563 12613 12643
subst 12562 12563 12430 12595 12644
refl 12559
law 12646
subst 12561 10543 12430 12645 12647
= 12290 10583
spec 11824 1 11825
refl 12286
law 12651
subst 12649 8 13 12650 12652
subst 12428 12559 12431 12648 12653
subst 12428 12431 12323 12558 12654
refl 12287
law 12656
subst 12427 12286 12323 12655 12657
subst 12318 12324 12316 12426 12658
subst 12317 12287 12316 12659 12657
+ 12313 12438
+ 4800 127
+ 12327 12662
+ 17 12663
+ 12664 12441
= 12665 1
+ 7525 12312
+ 12309 12667
+ 1 12668
+ 5 12669
+ 6907 12663
+ 12326 12671
+ 5 12672
+ 17 12673
= 12674 1
+ 5 12668
+ 1 12676
+ 17 12672
+ 5 12678
= 12679 8
= 12678 1
+ 5 12667
+ 12309 12682
+ 17 12671
+ 12326 12684
= 12685 12345
+ 17 12352
+ 6907 25
= 12687 12688
+ 5 113
= 12380 12690
all 12691
spec 34 5 1602
spec 12692 7525 12693
spec 12689 12312 12694
refl 12683
law 12696
subst 12686 12682 12314 12695 12697
+ 17 12345
+ 12326 25
= 12699 12700
spec 12692 12309 12693
spec 12701 12667 12702
subst 12681 12683 12315 12698 12703
refl 12677
law 12705
subst 12680 12676 12315 12704 12706
spec 12692 1 12693
spec 32 12668 12708
subst 12675 12677 12316 12707 12709
+ 12312 12438
+ 5 12711
+ 12663 12441
+ 17 12713
= 12714 25
= 12713 1
+ 7525 12311
+ 12309 12717
+ 1 12718
+ 12310 12719
+ 6907 12662
+ 12326 12721
+ 5 12722
+ 12327 12723
= 12724 1
+ 12310 12718
+ 1 12726
+ 12327 12722
+ 5 12728
= 12729 8
= 12728 1
+ 12310 12717
+ 12309 12732
+ 12327 12721
+ 12326 12734
= 12735 12345
+ 12327 12352
+ 12327 1
+ 6907 12738
= 12737 12739
+ 12365 1
+ 5 12741
= 12368 12742
all 12743
spec 34 12310 1602
spec 12744 7525 12745
spec 12740 12311 12746
refl 12733
law 12748
subst 12736 12732 12667 12747 12749
+ 12327 12345
+ 12326 12738
= 12751 12752
spec 12744 12309 12745
spec 12753 12717 12754
subst 12731 12733 12668 12750 12755
refl 12727
law 12757
subst 12730 12726 12668 12756 12758
+ 12327 8
+ 5 12738
= 12760 12761
spec 12744 1 12745
spec 12762 12718 12763
subst 12725 12727 12669 12759 12764
+ 12311 12438
+ 12310 12766
+ 12662 12441
+ 12327 12768
= 12769 12738
= 12768 1
+ 7525 112
+ 12309 12772
+ 1 12773
+ 4798 12774
+ 6907 127
+ 12326 12776
+ 5 12777
+ 4800 12778
= 12779 1
+ 4798 12773
+ 1 12781
+ 4800 12777
+ 5 12783
= 12784 8
= 12783 1
+ 4798 12772
+ 12309 12787
+ 4800 12776
+ 12326 12789
= 12790 12345
+ 4800 12352
+ 6907 12361
= 12792 12793
+ 6691 8
+ 6691 1
+ 5 12796
= 12795 12797
all 12798
spec 34 4798 1602
spec 12799 7525 12800
spec 12794 112 12801
refl 12788
law 12803
subst 12791 12787 12717 12802 12804
+ 4800 12345
+ 12326 12361
= 12806 12807
spec 12799 12309 12800
spec 12808 12772 12809
subst 12786 12788 12718 12805 12810
refl 12782
law 12812
subst 12785 12781 12718 12811 12813
+ 4800 8
+ 5 12361
= 12815 12816
spec 12799 1 12800
spec 12817 12773 12818
subst 12780 12782 12719 12814 12819
+ 112 12438
+ 4798 12821
+ 127 12441
+ 4800 12823
= 12824 12361
= 12823 1
+ 112 12437
+ 1 12827
+ 127 12440
+ 5 12829
= 12830 8
= 12829 1
+ 112 7525
+ 12309 12833
+ 127 6907
+ 12326 12835
= 12836 12345
spec 7341 7525 7342
refl 12834
law 12839
subst 12837 12833 12772 12838 12840
+ 127 12345
+ 12326 128
= 12842 12843
+ 446 8
= 12845 1769
all 12846
spec 34 112 1602
spec 12847 12309 12848
spec 12844 7525 12849
subst 12832 12834 12773 12841 12850
refl 12828
law 12852
subst 12831 12827 12773 12851 12853
+ 127 8
+ 5 128
= 12855 12856
spec 12847 1 12848
spec 12857 12437 12858
subst 12826 12828 12774 12854 12859
refl 12822
law 12861
subst 12825 12821 12774 12860 12862
+ 12662 1
+ 4800 128
= 12864 12865
+ 6691 5
+ 12867 1
= 12868 12795
all 12869
spec 23 4798 1602
spec 12870 112 12871
spec 12866 12438 12872
subst 12771 12822 12775 12863 12873
subst 12771 12775 12719 12820 12874
refl 12767
law 12876
subst 12770 12766 12719 12875 12877
+ 12663 1
+ 12327 12864
= 12879 12880
spec 12370 12311 12371
spec 12881 12438 12882
subst 12716 12767 12720 12878 12883
subst 12716 12720 12669 12765 12884
refl 12712
law 12886
subst 12715 12711 12669 12885 12887
+ 12664 1
+ 17 12879
= 12889 12890
spec 12382 12312 12383
spec 12891 12438 12892
subst 12666 12712 12670 12888 12893
subst 12666 12670 12316 12710 12894
+ 12313 11127
+ 12664 12300
= 12897 12889
= 12300 1
* 12430 1
* 12434 5
= 12901 1
* 12429 1
+ 55 12903
* 12433 5
+ 244 12905
= 12906 1
+ 1 12903
+ 5 12905
= 12909 8
= 12905 1
* 12308 1
+ 12912 3140
* 12325 5
+ 12914 6914
= 12915 1
+ 12309 3140
+ 12326 6914
= 12918 12345
spec 3089 1 3090
refl 12917
law 12921
subst 12919 3140 7525 12920 12922
+ 1 6914
= 12915 12924
= 12914 1
* 127 7525
* 446 6907
= 12928 1
* 3113 446
* 4798 1
* 5 3140
= 12931 12932
spec 85 127 4433
spec 12933 446 12934
* 3135 446
* 3139 590
= 12937 3088
= 3140 7525
spec 66 127 1602
spec 12939 1 12940
refl 12936
law 12942
subst 12938 3135 3113 12941 12943
= 1 12937
* 3139 1
* 446 59
= 12946 12947
* 6914 1
* 590 59
= 12949 12950
all 12951
spec 86 127 1602
spec 12952 1 12953
spec 12948 446 12954
subst 12945 12936 12927 12955 12943
subst 12929 12936 12930 12944 12956
subst 12929 12930 12309 12935 12957
* 127 3140
* 446 6914
= 12960 3140
refl 12959
law 12962
subst 12961 3140 7525 12920 12963
* 12325 1
* 446 3087
= 12965 12966
spec 12952 446 12953
spec 12967 1 12968
subst 12926 12959 12927 12964 12969
subst 12926 12927 12309 12958 12970
refl 12913
law 12972
subst 12925 12912 12309 12971 12973
subst 12916 12917 12437 12923 12974
* 12433 1
+ 12965 3087
= 12976 12977
* 12587 1
* 12364 1
+ 12980 59
= 12979 12981
all 12982
spec 80 12308 1602
spec 12983 446 12984
spec 12978 1 12985
subst 12911 12913 12437 12975 12986
refl 12908
law 12988
subst 12910 12903 12437 12987 12989
+ 1 12905
= 12906 12991
spec 56 1 1602
refl 12904
law 12994
subst 12992 55 1 12993 12995
subst 12907 12908 12438 12990 12996
* 12434 1
+ 55 12976
= 12998 12999
spec 3108 12429 3109
spec 13000 1 13001
subst 12902 12904 12438 12997 13002
= 12300 64
subst 13004 10543 12430 12645 12303
subst 12899 12900 12438 13003 13005
refl 12896
law 13007
subst 12898 11127 12438 13006 13008
+ 1 12300
= 12306 13010
= 12297 1
= 12297 1740
= 12296 1
= 12296 70
refl 12293
law 13016
subst 13015 10543 12430 12645 13017
subst 13014 12464 12320 12510 13018
refl 12294
law 13020
subst 13013 12293 12320 13019 13021
subst 13012 12348 12313 12386 13022
+ 12294 11127
refl 13024
law 13025
subst 13011 12294 12313 13023 13026
subst 12307 12896 12661 13009 13027
subst 12307 12661 12316 12895 13028
subst 12307 12316 12287 12660 13029
subst 12299 11127 17 12305 13030
subst 12292 12294 590 12295 13031
mp 12288 12289 13032
intro 13033
mp 12285 1602 13034
intro 13035
gen 13036
mp 12280 1602 13037
intro 13038
dne 13039
mp 12277 1602 13040
intro 13041
gen 13042
mp 543 12272 13043
intro 13044
dne 13045
mp 557 12266 13046
intro 13047
intro 13048
intro 13049
gen 13050
gen 13051
gen 13052
gen 13053
gen 13054
mp 567 12259 13055
intro 13056
+ 7405 17
* 741 13058
+ 112 13059
= 13060 1
* 1 4728
* 112 112
* 17 13063
* 1 13064
+ 17 4728
+ 5 13066
+ 13065 13067
+ 13062 13068
+ 4426 13069
+ 64 13070
* 5 13058
+ 13072 112
* 13073 636
+ 13074 17
= 1 13075
= 13075 1
+ 13065 13066
+ 13062 13078
+ 4426 13079
+ 64 13080
+ 13081 5
* 17 127
* 5 13083
* 5 5072
* 127 127
* 112 13086
* 5 13087
+ 112 5072
+ 13088 13089
+ 13085 13090
+ 13084 13091
+ 4126 13092
+ 13093 17
= 13094 1
+ 13080 5
+ 64 13096
+ 13092 17
+ 4126 13098
+ 4126 1
= 13099 13100
= 13098 1
+ 13079 5
+ 4426 13103
+ 13091 17
+ 13084 13105
+ 13084 1
= 13106 13107
= 13105 1
+ 13078 5
+ 13062 13110
+ 13090 17
+ 13085 13112
+ 13085 1
= 13113 13114
= 13112 1
+ 13066 5
+ 13065 13117
+ 13089 17
+ 13088 13119
+ 13088 1
= 13120 13121
= 13119 1
+ 5 4728
+ 17 13124
+ 112 25
+ 17 113
= 13126 13127
all 12857
spec 34 17 1602
spec 13129 5 13130
spec 13128 4728 13131
+ 4728 5
+ 17 13133
+ 5072 17
+ 112 13135
= 13136 113
+ 5072 1
+ 1 5072
= 13138 13139
spec 15 4728 1602
spec 13140 5 13141
refl 13134
law 13143
subst 13137 13133 13124 13142 13144
+ 13089 1
+ 112 13138
= 13146 13147
+ 1632 1
= 13149 12855
all 13150
spec 23 17 1602
spec 13151 4728 13152
spec 13148 5 13153
subst 13123 13134 13125 13145 13154
subst 13123 13125 13067 13132 13155
refl 13118
law 13157
subst 13122 13117 13067 13156 13158
+ 13090 1
+ 13088 13146
= 13160 13161
* 446 446
* 127 13163
* 17 13164
+ 13165 5
+ 13166 1
+ 13165 8
= 13167 13168
all 13169
spec 23 13065 1602
spec 13170 13066 13171
spec 13162 5 13172
subst 13116 13118 13068 13159 13173
refl 13111
law 13175
subst 13115 13110 13068 13174 13176
+ 13091 1
+ 13085 13160
= 13178 13179
* 17 12308
+ 13181 5
+ 13182 1
+ 13181 8
= 13183 13184
all 13185
spec 23 13062 1602
spec 13186 13078 13187
spec 13180 5 13188
subst 13109 13111 13069 13177 13189
refl 13104
law 13191
subst 13108 13103 13069 13190 13192
+ 13092 1
+ 13084 13178
= 13194 13195
* 17 3070
+ 13197 5
+ 13198 1
+ 13197 8
= 13199 13200
all 13201
spec 23 4426 1602
spec 13202 13079 13203
spec 13196 5 13204
subst 13102 13104 13070 13193 13205
refl 13097
law 13207
subst 13101 13096 13070 13206 13208
+ 13093 1
+ 4126 13194
= 13210 13211
+ 13133 1
+ 4728 8
= 13213 13214
all 13215
spec 23 64 1602
spec 13216 13080 13217
spec 13212 5 13218
subst 13095 13097 13071 13209 13219
= 13075 42
= 13074 1
+ 13062 17
+ 64 13223
* 13224 7334
+ 13085 112
+ 4126 13226
* 13227 1750
= 13228 1
+ 64 4426
+ 13230 13079
+ 4126 13084
+ 13232 1
+ 4126 13107
= 13233 13234
spec 13216 4426 13217
spec 13235 13079 13236
* 64 7334
* 13223 7334
+ 13238 13239
* 4126 1750
* 13226 1750
+ 13241 13242
= 13243 1
+ 13230 13239
+ 13232 13242
= 13246 13233
= 13242 1
+ 13062 13065
+ 13249 13066
+ 13085 13088
+ 13251 1
+ 13085 13121
= 13252 13253
spec 13186 13065 13187
spec 13254 13066 13255
* 13062 7334
* 17 7334
+ 13257 13258
* 13085 1750
* 112 1750
+ 13260 13261
= 13262 1
+ 13249 13258
+ 13251 13261
= 13265 13252
= 13261 1
+ 12477 4728
+ 3123 5072
= 13269 13139
spec 53 17 1602
refl 13268
law 13272
subst 13270 12477 17 13271 13273
* 112 313
+ 3123 335
= 13275 13276
* 127 8
+ 4762 3135
= 13278 13279
all 13280
spec 74 17 1602
spec 13281 51 13282
spec 13277 112 13283
subst 13267 13268 13066 13274 13284
refl 13264
law 13286
subst 13266 13258 13066 13285 13287
+ 1 13261
= 13262 13289
= 13260 1
* 13062 51
* 13062 112
+ 13292 13293
* 13085 51
* 13085 127
+ 13295 13296
= 13297 1
+ 13062 13293
+ 13085 13296
= 13300 13114
= 13296 1
* 4728 112
* 1 13303
* 5072 127
* 5 13305
= 13306 59
* 112 3135
= 5075 13308
spec 4766 112 4767
spec 13309 112 13310
refl 13304
law 13312
subst 13307 13303 13064 13311 13313
* 13085 1
* 5 5075
= 13315 13316
spec 85 4728 4433
spec 13317 112 13318
subst 13302 13304 13065 13314 13319
refl 13299
law 13321
subst 13301 13293 13065 13320 13322
+ 1 13296
= 13297 13324
spec 53 13062 1602
refl 13294
law 13327
subst 13325 13292 13062 13326 13328
subst 13298 13299 13249 13323 13329
* 13085 313
+ 13295 13315
= 13331 13332
* 13181 8
* 13181 5
* 13181 1
+ 13335 13336
= 13334 13337
all 13338
spec 74 13062 1602
spec 13339 51 13340
spec 13333 112 13341
subst 13291 13294 13249 13330 13342
refl 13259
law 13344
subst 13290 13257 13249 13343 13345
subst 13263 13264 13250 13288 13346
* 13226 1
+ 13315 335
= 13348 13349
* 13182 1
+ 13336 59
= 13351 13352
all 13353
spec 80 13062 1602
spec 13354 17 13355
spec 13350 7334 13356
subst 13248 13259 13250 13347 13357
subst 13248 13250 13079 13256 13358
refl 13245
law 13360
subst 13247 13239 13079 13359 13361
+ 1 13242
= 13243 13363
= 13241 1
* 64 51
+ 13366 3486
* 4126 51
+ 13368 4127
= 13369 1
+ 64 3486
+ 4126 4127
= 13372 13100
refl 13371
law 13374
subst 13373 3486 4426 4435 13375
+ 1 4127
= 13369 13377
spec 53 64 1602
refl 13367
law 13380
subst 13378 13366 64 13379 13381
subst 13370 13371 13230 13376 13382
* 4126 313
+ 13368 4430
= 13384 13385
* 4728 8
* 4728 5
+ 13388 5060
= 13387 13389
all 13390
spec 74 64 1602
spec 13391 51 13392
spec 13386 112 13393
subst 13365 13367 13230 13383 13394
refl 13240
law 13396
subst 13364 13238 13230 13395 13397
subst 13244 13245 13231 13362 13398
* 13227 1
+ 4430 13348
= 13400 13401
* 13133 1
+ 5060 59
= 13403 13404
all 13405
spec 80 64 1602
spec 13406 13223 13407
spec 13402 7334 13408
subst 13229 13240 13231 13399 13409
subst 13229 13231 13081 13237 13410
* 13224 380
* 13227 636
= 13413 13400
refl 13412
law 13415
subst 13414 380 7334 7358 13416
* 1 636
= 13074 13418
= 13073 1
+ 64 13062
+ 13421 17
+ 4126 13085
+ 13423 1
+ 4126 13114
= 13424 13425
spec 13216 13062 13217
spec 13426 17 13427
= 13073 7305
= 13072 1
* 1 13124
* 5 25
+ 4126 59
= 13432 13433
spec 73 5 12528
spec 13434 4728 13435
= 13072 59
= 13058 1
= 13058 42
= 3135 3113
spec 66 112 1602
spec 13440 17 13441
refl 523
law 13443
subst 13439 430 4728 13442 13444
subst 13438 13133 13124 13142 13445
refl 526
law 13447
subst 13437 523 13124 13446 13448
subst 13430 13431 13421 13436 13449
refl 527
law 13451
subst 13429 526 13421 13450 13452
subst 13420 13422 13224 13428 13453
refl 528
law 13455
subst 13419 527 13224 13454 13456
subst 13222 13412 13225 13417 13457
subst 13222 13225 13081 13411 13458
refl 529
law 13460
subst 13221 528 13081 13459 13461
subst 13077 13082 13071 13220 13462
subst 13076 529 13071 13463 13461
+ 13065 13124
+ 13062 13465
+ 4426 13466
+ 64 13467
+ 17 13468
+ 17 5072
+ 13088 13470
+ 13085 13471
+ 13084 13472
+ 4126 13473
+ 112 13474
= 13475 1
+ 17 13467
+ 64 13477
+ 112 13473
+ 4126 13479
= 13480 13100
= 13479 1
+ 17 13466
+ 4426 13483
+ 112 13472
+ 13084 13485
= 13486 13107
= 13485 1
+ 17 13465
+ 13062 13489
+ 112 13471
+ 13085 13491
= 13492 13114
= 13491 1
+ 13065 13125
+ 112 13470
+ 13088 13496
= 13497 13121
refl 13495
law 13499
subst 13498 13125 13067 13132 13500
+ 112 13121
+ 13088 113
= 13502 13503
spec 13129 13065 13130
spec 13504 13124 13505
subst 13494 13495 13068 13501 13506
refl 13490
law 13508
subst 13493 13489 13068 13507 13509
+ 112 13114
+ 13085 113
= 13511 13512
spec 13129 13062 13130
spec 13513 13465 13514
subst 13488 13490 13069 13510 13515
refl 13484
law 13517
subst 13487 13483 13069 13516 13518
+ 112 13107
+ 13084 113
= 13520 13521
spec 13129 4426 13130
spec 13522 13466 13523
subst 13482 13484 13070 13519 13524
refl 13478
law 13526
subst 13481 13477 13070 13525 13527
+ 112 13100
+ 4126 113
= 13529 13530
spec 13129 64 13130
spec 13531 13467 13532
subst 13476 13478 13071 13528 13533
= 13060 113
= 13059 1
+ 1 4859
+ 51 13537
* 13538 13124
* 5 127
+ 5 13540
+ 51 13541
* 13542 13470
= 13543 1
+ 4426 13249
+ 64 13545
+ 13124 13546
+ 13084 13251
+ 4126 13548
+ 13470 13549
= 13550 1
+ 13065 4728
+ 13062 13552
+ 4426 13553
+ 64 13554
+ 5 13555
+ 13088 5072
+ 13085 13557
+ 13084 13558
+ 4126 13559
+ 17 13560
= 13561 1
+ 5 13554
+ 64 13563
+ 17 13559
+ 4126 13565
= 13566 13100
= 13565 1
+ 5 13553
+ 4426 13569
+ 17 13558
+ 13084 13571
= 13572 13107
= 13571 1
+ 5 13552
+ 13062 13575
+ 17 13557
+ 13085 13577
= 13578 13114
+ 17 13121
+ 13088 25
= 13580 13581
spec 12692 13065 12693
spec 13582 4728 13583
refl 13576
law 13585
subst 13579 13575 13465 13584 13586
+ 17 13114
+ 13085 25
= 13588 13589
spec 12692 13062 12693
spec 13590 13552 13591
subst 13574 13576 13466 13587 13592
refl 13570
law 13594
subst 13573 13569 13466 13593 13595
+ 17 13107
+ 13084 25
= 13597 13598
spec 12692 4426 12693
spec 13599 13553 13600
subst 13568 13570 13467 13596 13601
refl 13564
law 13603
subst 13567 13563 13467 13602 13604
+ 17 13100
+ 4126 25
= 13606 13607
spec 12692 64 12693
spec 13608 13554 13609
subst 13562 13564 13468 13605 13610
+ 4728 13546
+ 5 13612
+ 5072 13549
+ 17 13614
= 13615 25
= 13614 1
+ 4728 13545
+ 64 13618
+ 5072 13548
+ 4126 13620
= 13621 13100
= 13620 1
+ 4728 13249
+ 4426 13624
+ 5072 13251
+ 13084 13626
= 13627 13107
= 13626 1
+ 4728 13065
+ 13062 13630
+ 5072 13088
+ 13085 13632
= 13633 13114
spec 13140 13065 13141
refl 13631
law 13636
subst 13634 13630 13552 13635 13637
+ 5072 13114
+ 13085 13138
= 13639 13640
+ 12308 8
+ 12308 1
+ 5 13643
= 13642 13644
all 13645
spec 34 4728 1602
spec 13646 13062 13647
spec 13641 13065 13648
subst 13629 13631 13553 13638 13649
refl 13625
law 13651
subst 13628 13624 13553 13650 13652
+ 5072 13107
+ 13084 13138
= 13654 13655
spec 13646 4426 13647
spec 13656 13249 13657
subst 13623 13625 13554 13653 13658
refl 13619
law 13660
subst 13622 13618 13554 13659 13661
+ 5072 13100
+ 4126 13138
= 13663 13664
spec 13646 64 13647
spec 13665 13545 13666
subst 13617 13619 13555 13662 13667
refl 13613
law 13669
subst 13616 13612 13555 13668 13670
+ 13470 1
+ 17 13138
= 13672 13673
spec 12382 4728 12383
spec 13674 13546 13675
subst 13551 13613 13556 13671 13676
subst 13551 13556 13468 13611 13677
* 51 13124
* 13537 13124
+ 13679 13680
* 51 13470
* 13541 13470
+ 13682 13683
= 13684 1
+ 13124 13680
+ 13470 13683
= 13687 13672
= 13683 1
+ 4426 13065
+ 13421 13690
+ 13084 13088
+ 13423 13692
= 13693 1
+ 13062 13690
+ 64 13695
+ 13085 13692
+ 4126 13697
= 13698 13100
+ 13085 13107
+ 13084 13114
= 13700 13701
+ 13181 1
+ 5 13703
= 13184 13704
all 13705
spec 34 13062 1602
spec 13706 4426 13707
spec 13702 13065 13708
refl 13696
law 13710
subst 13699 13695 13545 13709 13711
spec 13426 13690 13427
subst 13694 13696 13546 13712 13713
* 4859 13124
+ 13431 13715
* 5 13470
* 13540 13470
+ 13717 13718
= 13719 1
+ 13421 13715
+ 13423 13718
= 13722 13424
= 13718 1
* 4859 5
* 4859 4728
+ 13725 13726
* 13540 17
* 13540 5072
+ 13728 13729
= 13730 1
+ 4426 13726
+ 13084 13729
= 13733 13107
= 13729 1
* 112 4728
* 1 13736
* 127 5072
* 5 13738
= 13739 59
= 13738 1
* 430 112
* 7405 127
= 13743 3113
refl 13742
law 13745
subst 13744 430 4728 13442 13746
= 1 13743
* 7405 1
* 127 335
= 13749 13750
all 12948
spec 86 112 1602
spec 13752 17 13753
spec 13751 112 13754
subst 13748 13742 13736 13755 13746
subst 13741 13742 13303 13747 13756
subst 13741 13303 13064 13311 13757
refl 13737
law 13759
subst 13740 13736 13064 13758 13760
* 13540 1
* 5 3135
= 13762 13763
spec 85 112 4433
spec 13764 4728 13765
subst 13735 13737 13065 13761 13766
refl 13732
law 13768
subst 13734 13726 13065 13767 13769
+ 1 13729
= 13730 13771
= 13728 1
* 1 148
* 5 146
= 13775 59
spec 13440 5 13441
refl 13774
law 13778
subst 13776 148 4425 13777 13779
spec 13764 5 13765
subst 13773 13774 4426 13780 13781
refl 13727
law 13783
subst 13772 13725 4426 13782 13784
subst 13731 13732 13690 13770 13785
* 13540 25
+ 13728 13762
= 13787 13788
* 4715 8
* 4715 5
* 4715 1
+ 13791 13792
= 13790 13793
all 13794
spec 74 4859 1602
spec 13795 5 13796
spec 13789 4728 13797
subst 13724 13727 13690 13786 13798
refl 13721
law 13800
subst 13723 13715 13690 13799 13801
+ 1 13718
= 13719 13803
refl 13716
law 13805
subst 13804 13431 13421 13436 13806
subst 13720 13721 13691 13802 13807
* 13541 1
+ 59 13762
= 13809 13810
spec 79 4859 12554
spec 13811 13124 13812
subst 13689 13716 13691 13808 13813
subst 13689 13691 13546 13714 13814
refl 13686
law 13816
subst 13688 13680 13546 13815 13817
+ 1 13683
= 13684 13819
= 13682 1
* 51 4728
+ 244 13822
* 51 5072
+ 5154 13824
= 13825 1
+ 5 13822
+ 17 13824
= 13828 25
spec 56 4728 1602
refl 13827
law 13831
subst 13829 13822 4728 13830 13832
+ 1 13824
= 13825 13834
spec 56 5 1602
refl 13823
law 13837
subst 13835 244 5 13836 13838
subst 13826 13827 13124 13833 13839
* 51 25
+ 5154 55
= 13841 13842
* 51 8
+ 244 55
= 13844 13845
all 13846
spec 74 51 1602
spec 13847 5 13848
spec 13843 4728 13849
subst 13821 13823 13124 13840 13850
refl 13681
law 13852
subst 13820 13679 13124 13851 13853
subst 13685 13686 13547 13818 13854
* 13542 1
+ 55 13809
= 13856 13857
spec 3108 13537 3109
spec 13858 13124 13859
subst 13544 13681 13547 13855 13860
subst 13544 13547 13468 13678 13861
* 13538 523
* 13542 13058
= 13864 13856
refl 13863
law 13866
subst 13865 523 13124 13446 13867
* 1 13058
= 13059 13869
= 741 1
+ 13537 51
+ 13541 51
= 13873 1
+ 51 4859
+ 1 13875
spec 1754 4859 1756
+ 4859 51
+ 1 13878
+ 13540 51
+ 5 13880
= 13881 8
+ 13540 1
+ 1 13540
= 13883 13884
spec 15 4859 1602
spec 13885 51 13886
refl 13879
law 13888
subst 13882 13878 13875 13887 13889
+ 13541 1
+ 5 13883
= 13891 13892
spec 22 4859 1771
spec 13893 51 13894
subst 13874 13879 13876 13890 13895
subst 13874 13876 13538 13877 13896
s 13537
= 1 13873
+ 13537 0
s 13900
+ 13541 0
s 13902
= 13903 193
add0 13537
law 13905
refl 13901
law 13907
subst 13904 13900 13537 13906 13908
addS 13537 0
law 13910
subst 13874 13901 13898 13909 13911
refl 13872
law 13913
subst 13899 13872 13898 13912 13914
= 741 193
= 643 1
* 7334 1
* 1750 5
= 13919 1
+ 55 335
+ 244 4762
= 13922 1
+ 1 335
+ 5 4762
= 13925 8
spec 13440 1 13441
refl 13924
law 13928
subst 13926 335 4859 13927 13929
+ 1 4762
= 13922 13931
refl 13921
law 13933
subst 13932 55 1 12993 13934
subst 13923 13924 13537 13930 13935
* 1750 1
+ 55 3135
= 13937 13938
spec 3108 112 3109
spec 13939 1 13940
subst 13920 13921 13537 13936 13941
= 643 64
refl 385
law 13944
subst 13943 380 7334 7358 13945
subst 13917 13918 13537 13942 13946
refl 522
law 13948
subst 13916 385 13537 13947 13949
subst 13871 13898 13872 13915 13950
subst 13871 13872 13538 13897 13951
refl 524
law 13953
subst 13870 522 13538 13952 13954
subst 13536 13863 13539 13868 13955
subst 13536 13539 13468 13862 13956
refl 525
law 13958
subst 13535 524 13468 13957 13959
subst 13061 13469 13071 13534 13960
subst 13061 13071 529 13464 13961
gen 13962
gen 13963
gen 13964
gen 13965
mp 534 13057 13966
intro 13967
imp 501 11855
all 13969
imp 13970 89
all 13971
imp 13972 89
imp 204 13973
all 13974
spec 13974 1 1602
spec 92 1 1602
mp 92 13976 13977
intro 13978
imp 384 11855
all 13980
imp 13981 89
all 13982
imp 13983 89
imp 234 13984
imp 13974 13985
all 13986
= 7 0
imp 13988 89
all 13989
imp 13990 89
imp 13991 512
all 13992
imp 13993 89
all 13994
imp 13995 89
imp 97 13996
ind 13974
* 6 112
s 13999
* 14000 1
* 264 0
s 14002
= 14001 14003
imp 14004 89
all 14005
imp 14006 89
imp 13991 14007
all 14008
spec 13994 0 1602
spec 181 1 1602
imp 97 186
imp 262 14012
imp 108 8398
imp 1267 14014
all 14015
spec 125 193 1602
spec 14016 0 14017
spec 14013 1 14018
mp 13991 14019 1602
spec 97 1 1602
mp 97 14020 14021
mp 180 14011 14022
intro 14023
dne 14024
intro 14025
gen 14026
mp 14009 14010 14027
intro 14028
intro 14029
mp 13997 13998 14030
spec 11086 5 11087
mp 102 14032 11089
mp 234 14033 1602
mp 204 1602 14034
= 7 636
imp 14036 89
all 14037
imp 14038 89
* 10578 17
s 14040
= 11865 14041
imp 14042 89
all 14043
imp 14044 89
imp 14039 14045
all 14046
imp 14047 89
all 14048
imp 14049 89
* 462 5
= 14051 12059
imp 14052 89
all 14053
imp 14054 89
imp 14055 89
all 14056
= 113 112
imp 14058 89
all 14059
imp 14060 89
* 592 5
= 14062 12070
imp 14063 89
all 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
imp 11846 14069
imp 12007 14070
imp 10576 14071
imp 10569 14072
imp 1615 10626
imp 326 14074
all 14075
* 760 5
s 12095
= 14077 14078
imp 14079 89
all 14080
imp 14081 89
imp 14082 89
all 14083
imp 14084 89
imp 234 14085
imp 10699 14086
imp 14076 14087
imp 10622 14088
all 14089
= 313 597
imp 14091 89
all 14092
imp 14093 89
= 59 765
imp 14095 89
all 14096
imp 14097 89
imp 445 14098
imp 326 14099
all 14100
* 793 5
* 9848 1
s 14103
= 14102 14104
imp 14105 89
all 14106
imp 14107 89
imp 14108 89
all 14109
imp 14110 89
imp 234 14111
imp 457 14112
imp 14101 14113
imp 14094 14114
all 14115
all 14116
spec 478 112 1602
spec 14117 17 14118
spec 14090 17 14119
spec 14073 5 14120
mp 441 14121 1602
mp 453 14122 1602
spec 92 17 1602
mp 14061 14123 14124
mp 815 14125 1602
= 7 638
imp 14127 89
all 14128
imp 14129 89
* 12199 17
s 14131
= 12227 14132
imp 14133 89
all 14134
imp 14135 89
imp 14130 14136
all 14137
imp 14138 89
all 14139
imp 14140 89
* 10839 1
* 10870 17
s 14143
= 14142 14144
imp 14145 89
all 14146
imp 14147 89
imp 1850 14148
all 14149
imp 14150 89
all 14151
imp 14152 89
* 127 14132
+ 14154 17
* 12199 14155
s 14156
= 12227 14157
imp 14158 89
all 14159
imp 14160 89
imp 14130 14161
all 14162
* 17 12059
+ 14164 1
spec 14151 14165 1602
* 793 1
= 14167 5
imp 14168 89
all 14169
imp 14170 89
s 12300
* 11914 14172
* 112 14172
+ 14174 5
* 10578 14175
s 14176
= 1 14157
* 12199 1
s 14179
* 127 14180
+ 14181 1
* 12199 14182
s 14183
* 12201 14180
= 14184 14185
* 10870 1
s 14187
* 5 14188
+ 14189 1
* 10870 14190
s 14191
* 10870 5
s 14193
* 14194 14188
= 14192 14195
all 14196
spec 489 10578 1602
spec 14197 112 14198
spec 14186 5 14199
refl 14177
law 14201
subst 14178 14177 14173 14200 14202
= 1 127
imp 14204 89
* 12201 14132
= 12227 14206
imp 14207 89
all 14208
imp 14209 89
* 10870 446
s 14211
= 14167 14212
imp 14213 89
all 14214
imp 14215 89
* 14212 5
= 14167 14217
imp 14218 89
all 14219
imp 14220 89
imp 14216 14221
= 12151 17
imp 14223 89
all 14224
imp 14225 89
= 12151 69
imp 14227 89
all 14228
imp 14229 89
imp 14226 14230
all 14231
* 193 590
s 14233
spec 346 14234 1602
spec 14232 11914 14235
spec 14222 14172 14236
= 7 446
imp 14238 89
all 14239
imp 14240 89
= 14142 14212
imp 14242 89
all 14243
imp 14244 89
imp 2987 14245
spec 14246 1 1602
spec 210 1 1602
spec 209 127 14248
spec 349 1 1602
spec 348 127 14250
mp 14130 14251 1602
mp 3306 14249 14252
mp 14205 14253 1602
mp 14241 14247 14254
mp 12231 14237 14255
mp 14210 1602 14256
intro 14257
* 10870 112
s 14259
* 14212 14260
= 14142 14261
imp 14262 89
all 14263
imp 14264 89
subst 3282 1 127 1602 3330
* 848 765
s 14267
* 14268 1
= 14269 5
imp 14270 89
all 14271
imp 14272 89
* 14172 11914
= 1 14206
* 12201 1
* 1 12201
= 14276 14277
spec 66 11914 1602
spec 14278 14172 14279
refl 14173
law 14281
subst 14275 14173 14274 14280 14282
* 9818 1
= 14284 14132
imp 14285 89
all 14286
imp 14287 89
= 14269 14260
imp 14289 89
all 14290
imp 14291 89
* 14260 5
= 14269 14293
imp 14294 89
all 14295
imp 14296 89
imp 14292 14297
* 1022 798
s 14299
* 14300 1
= 14301 17
imp 14302 89
all 14303
imp 14304 89
= 14301 69
imp 14306 89
all 14307
imp 14308 89
imp 14305 14309
all 14310
spec 346 9789 1602
spec 14311 14172 14312
spec 14298 11914 14313
* 9789 17
= 14315 14172
spec 14286 17 1602
mp 14316 14317 1602
intro 14318
mp 14288 14314 14319
subst 14273 14274 14173 14283 14320
subst 14265 127 1 14266 14321
mp 14210 1602 14322
intro 14323
mp 14205 14258 14324
intro 14325
dne 14326
subst 14171 14173 14177 14203 14327
intro 14328
gen 14329
mp 14163 14166 14330
intro 14331
mp 14153 1602 14332
intro 14333
gen 14334
mp 14054 1602 14335
intro 14336
dne 14337
mp 14141 1602 14338
intro 14339
gen 14340
mp 14057 14126 14341
intro 14342
dne 14343
mp 14050 1602 14344
intro 14345
gen 14346
mp 13972 14035 14347
intro 14348
dne 14349
intro 14350
intro 14351
gen 14352
mp 13987 14031 14353
mp 13975 13979 14354
intro 14355
intro 14356
gen 14357
gen 14358
mp 521 13968 14359
intro 14360
s 148
* 17 14362
+ 14363 5
* 112 14364
s 14365
= 14366 1
* 17 17
* 5 14368
* 1 14369
+ 4437 4126
+ 14370 14371
+ 51 14372
s 430
* 14374 14362
= 1 14375
= 14375 1
+ 51 4126
+ 51 4437
* 14378 14379
+ 51 4728
+ 51 4425
* 14381 14382
= 14383 1
+ 14370 4126
+ 14379 14385
* 5 13064
+ 14387 4728
+ 14382 14388
= 14389 1
+ 4437 14385
+ 51 14391
+ 4425 14388
+ 51 14393
= 14394 313
+ 14387 1
+ 4425 14396
+ 4425 1
+ 14387 14398
= 14397 14399
+ 13083 8
+ 13083 1
+ 5 14402
= 14401 14403
all 14404
spec 34 4437 1602
spec 14405 14370 14406
spec 14400 4126 14407
refl 14392
law 14409
subst 14395 14391 14372 14408 14410
+ 14382 1
+ 51 14398
= 14412 14413
spec 6116 4437 6117
spec 14414 14385 14415
subst 14390 14392 14373 14411 14416
* 51 14379
* 4126 14379
+ 14418 14419
* 51 14382
* 4728 14382
+ 14421 14422
= 14423 1
+ 14379 14419
+ 14382 14422
= 14426 14412
= 14422 1
+ 4126 14370
+ 1 4728
= 5097 14430
spec 15 4126 1602
spec 14431 14370 14432
* 4126 4437
+ 13368 14434
* 4728 51
* 4728 4425
+ 14436 14437
= 14438 1
+ 4126 14434
+ 4728 14437
= 14441 5097
= 14437 1
* 1 14368
* 5 14444
* 5 13063
* 17 14446
= 14447 1
* 64 14368
spec 4432 14368 4434
* 59 14368
* 69 13063
* 1 13063
= 14452 14453
refl 14451
law 14455
subst 14454 59 64 4440 14456
= 1 14452
spec 4807 1 4808
spec 84 14368 14459
subst 14458 14451 14445 14460 14456
subst 14448 14451 14449 14457 14461
subst 14448 14449 14370 14450 14462
* 17 4437
* 5 14464
* 112 4425
* 17 14466
= 14467 70
= 14466 1
* 4437 17
* 4425 1
* 5 335
= 14471 14472
spec 85 17 4433
spec 14473 17 14474
* 70 17
* 148 112
= 14477 4859
spec 4937 1 4938
refl 14476
law 14480
subst 14478 70 4437 14479 14481
= 1 14477
spec 4766 1 4767
spec 4806 17 14484
subst 14483 14476 14464 14485 14481
subst 14469 14476 14470 14482 14486
subst 14469 14470 14444 14475 14487
refl 14465
law 14489
subst 14468 14464 14444 14488 14490
spec 5062 4437 5063
subst 14443 14465 14445 14491 14492
subst 14443 14445 14370 14463 14493
refl 14440
law 14495
subst 14442 14434 14370 14494 14496
+ 1 14437
= 14438 14498
spec 53 4126 1602
refl 14435
law 14501
subst 14499 13368 4126 14500 14502
subst 14439 14440 14429 14497 14503
* 4728 313
+ 14436 5060
= 14505 14506
* 5072 8
* 5072 5
+ 14509 5075
= 14508 14510
all 14511
spec 74 4126 1602
spec 14512 51 14513
spec 14507 4437 14514
subst 14428 14435 14429 14504 14515
subst 14428 14429 14385 14433 14516
refl 14425
law 14518
subst 14427 14419 14385 14517 14519
+ 1 14422
= 14423 14521
= 14421 1
* 51 51
* 51 4437
+ 14524 14525
* 51 4425
+ 14524 14527
= 14528 1
+ 51 14525
+ 51 14527
= 14531 313
spec 56 4437 1602
refl 14530
law 14534
subst 14532 14525 4437 14533 14535
+ 1 14527
= 14528 14537
spec 56 51 1602
refl 14526
law 14540
subst 14538 14524 51 14539 14541
subst 14529 14530 14379 14536 14542
* 51 313
+ 14524 55
= 14544 14545
spec 13847 51 13848
spec 14546 4437 14547
subst 14523 14526 14379 14543 14548
refl 14420
law 14550
subst 14522 14418 14379 14549 14551
subst 14424 14425 14386 14520 14552
* 14381 1
+ 55 5060
= 14554 14555
spec 3108 4126 3109
spec 14556 14379 14557
subst 14384 14420 14386 14553 14558
subst 14384 14386 14373 14417 14559
* 14378 480
* 14381 14362
= 14562 14554
= 14362 1
+ 4437 51
+ 1 4425
= 14398 14566
spec 15 4437 1602
spec 14567 51 14568
s 4437
+ 4425 51
= 1 14571
= 14571 1
+ 4437 0
s 14574
+ 4425 0
s 14576
= 14577 193
add0 4437
law 14579
refl 14575
law 14581
subst 14578 14574 4437 14580 14582
addS 4437 0
law 14584
subst 14573 14575 14570 14583 14585
refl 14565
law 14587
subst 14572 14565 14570 14586 14588
= 14362 193
refl 480
law 14591
subst 14590 70 4437 14479 14592
subst 14564 14570 14565 14589 14593
subst 14564 14565 14379 14569 14594
refl 14561
law 14596
subst 14563 480 14379 14595 14597
* 1 14362
= 14375 14599
= 14374 1
+ 4126 51
spec 14431 51 14432
s 4126
+ 4728 51
= 1 14605
= 14605 1
+ 4126 0
s 14608
+ 4728 0
s 14610
= 14611 193
add0 4126
law 14613
refl 14609
law 14615
subst 14612 14608 4126 14614 14616
addS 4126 0
law 14618
subst 14607 14609 14604 14617 14619
refl 14602
law 14621
subst 14606 14602 14604 14620 14622
= 14374 193
refl 485
law 14625
subst 14624 69 4126 4939 14626
subst 14601 14604 14602 14623 14627
subst 14601 14602 14378 14603 14628
refl 486
law 14630
subst 14600 485 14378 14629 14631
subst 14377 14561 14380 14598 14632
subst 14377 14380 14373 14560 14633
subst 14376 486 14373 14634 14631
+ 14372 51
+ 4425 4728
+ 14387 14637
+ 14638 51
= 14639 1
+ 51 14371
+ 14370 14641
+ 14387 313
+ 51 14396
= 14643 14644
* 17 13087
+ 14646 8
+ 14646 1
+ 5 14648
= 14647 14649
all 14650
spec 34 14370 1602
spec 14651 51 14652
spec 14645 14371 14653
+ 14371 51
+ 14370 14655
+ 14637 51
+ 14387 14657
= 14658 14396
= 14657 1
+ 4437 14378
+ 4425 313
= 14662 14413
spec 14405 51 14406
spec 14663 4126 14664
+ 4437 14602
+ 4425 14605
= 14667 14398
refl 14666
law 14669
subst 14668 14602 14378 14603 14670
+ 14637 1
+ 4425 5097
= 14672 14673
+ 13083 5
+ 14675 1
= 14676 14401
all 14677
spec 23 4437 1602
spec 14678 4126 14679
spec 14674 51 14680
subst 14660 14666 14661 14671 14681
subst 14660 14661 14641 14665 14682
refl 14656
law 14684
subst 14659 14655 14641 14683 14685
+ 14638 1
+ 14387 14672
= 14687 14688
+ 14646 5
+ 14690 1
= 14691 14647
all 14692
spec 23 14370 1602
spec 14693 14371 14694
spec 14689 51 14695
subst 14640 14656 14642 14686 14696
subst 14640 14642 14373 14654 14697
s 14372
= 1 14639
+ 14372 0
s 14701
+ 14638 0
s 14703
= 14704 193
add0 14372
law 14706
refl 14702
law 14708
subst 14705 14701 14372 14707 14709
addS 14372 0
law 14711
subst 14640 14702 14699 14710 14712
refl 14636
law 14714
subst 14700 14636 14699 14713 14715
= 14366 193
= 14365 1
* 1 4126
+ 14719 5
+ 1 14720
* 17 14721
* 5 4728
+ 14723 17
+ 5 14724
* 112 14725
= 14726 1
* 17 14720
+ 70 14728
* 112 14724
+ 148 14730
= 14731 1
+ 4437 14728
+ 4425 14730
= 14734 14398
= 14730 1
* 17 14719
+ 14737 69
* 112 14723
+ 14739 430
= 14740 1
+ 14370 69
+ 14387 430
= 14743 14396
refl 14742
law 14745
subst 14744 69 4126 4939 14746
+ 1 430
= 14740 14748
= 14739 1
* 17 4126
* 1 14751
* 5 13736
= 14753 59
= 13736 1
* 4126 17
spec 5062 17 5063
* 69 17
= 13742 4859
refl 14758
law 14760
subst 14759 69 4126 4939 14761
= 1 13742
spec 5114 17 5115
subst 14763 14758 14751 14764 14761
subst 14755 14758 14756 14762 14765
subst 14755 14756 14369 14757 14766
refl 14752
law 14768
subst 14754 14751 14369 14767 14769
* 4437 4126
spec 14473 4126 14474
* 70 4126
* 148 4728
= 14774 13062
refl 14773
law 14776
subst 14775 70 4437 14479 14777
= 1 14774
spec 4806 4126 14484
subst 14779 14773 14737 14780 14777
subst 14750 14773 14771 14778 14781
subst 14750 14771 14752 14772 14782
subst 14750 14752 14370 14770 14783
refl 14738
law 14785
subst 14749 14737 14370 14784 14786
subst 14741 14742 14385 14747 14787
+ 14723 1
* 112 14789
+ 14739 335
= 14790 14791
spec 13281 14719 13282
spec 14792 5 14793
subst 14736 14738 14385 14788 14794
refl 14733
law 14796
subst 14735 14728 14385 14795 14797
+ 1 14730
= 14731 14799
refl 14729
law 14801
subst 14800 70 4437 14479 14802
subst 14732 14733 14391 14798 14803
spec 13281 1 13282
spec 12490 14720 14805
subst 14727 14729 14391 14804 14806
subst 14727 14391 14372 14408 14807
= 14365 335
= 14364 1
+ 14720 1
+ 14724 5
= 14812 1
+ 14719 13
+ 14723 8
+ 5 14789
= 14815 14816
* 17 5072
+ 14818 8
+ 14818 1
+ 5 14820
= 14819 14821
all 14822
spec 34 14719 1602
spec 14823 1 14824
spec 14817 5 14825
+ 14719 8
+ 14723 18
= 14828 14789
refl 14827
law 14830
subst 14829 8 13 12650 14831
+ 14724 1
+ 14723 25
= 14833 14834
+ 14818 5
+ 14836 1
= 14837 14819
all 14838
spec 23 14719 1602
spec 14839 5 14840
spec 14835 1 14841
subst 14813 14827 14814 14832 14842
subst 14813 14814 14721 14826 14843
= 14364 13
= 14363 1
* 5 14379
* 17 14382
= 14848 1
+ 5 14719
spec 11824 14719 11825
* 5 4437
+ 12474 14852
* 17 4425
+ 12477 14854
= 14855 1
+ 5 14852
+ 17 14854
= 14858 25
= 14854 1
* 64 17
spec 4432 17 4434
* 59 17
* 69 112
= 14864 4859
refl 14863
law 14866
subst 14865 59 64 4440 14867
= 1 14864
spec 84 17 14459
subst 14869 14863 14852 14870 14867
subst 14860 14863 14861 14868 14871
subst 14860 14861 14719 14862 14872
refl 14857
law 14874
subst 14859 14852 14719 14873 14875
+ 1 14854
= 14855 14877
refl 14853
law 14879
subst 14878 12474 5 12500 14880
subst 14856 14857 14850 14876 14881
spec 12507 4437 12508
subst 14849 14853 14850 14882 14883
subst 14849 14850 14720 14851 14884
= 14363 70
refl 481
law 14887
subst 14886 480 14379 14595 14888
subst 14846 14847 14720 14885 14889
refl 482
law 14891
subst 14845 481 14720 14890 14892
subst 14810 14811 14721 14844 14893
refl 483
law 14895
subst 14809 482 14721 14894 14896
subst 14718 14722 14372 14808 14897
refl 484
law 14899
subst 14717 483 14372 14898 14900
subst 14367 14699 14636 14716 14901
subst 14367 14636 14373 14698 14902
subst 14367 14373 486 14635 14903
gen 14904
gen 14905
gen 14906
mp 490 14361 14907
intro 14908
* 9185 5
* 9789 1
s 14911
= 14910 14912
imp 14913 89
all 14914
imp 14915 89
imp 14916 89
all 14917
imp 14918 89
= 58 446
imp 14920 89
all 14921
spec 10575 193 1602
spec 317 1 1602
mp 317 14923 14924
imp 710 186
imp 10422 14926
spec 14016 17 14017
spec 14927 112 14928
+ 193 5
= 14930 17
spec 499 5 1602
+ 6 17
= 14933 1
+ 51 13
+ 168 5
= 1 14936
= 14936 1
+ 7299 5
= 14939 1
+ 51 18
= 14941 313
refl 1753
law 14943
subst 14942 8 13 12650 14944
+ 7299 1
+ 51 25
= 14946 14947
spec 6116 5 6117
spec 14948 1 14949
subst 14940 1753 14935 14945 14950
= 14936 13
= 168 1
spec 11824 51 11825
= 1 7304
= 7304 1
= 7313 193
add0 5
law 14958
refl 1814
law 14960
subst 14957 1813 5 14959 14961
addS 5 0
law 14963
subst 14956 1814 6 14962 14964
refl 1808
law 14966
subst 14955 1808 6 14965 14967
subst 14953 1808 1784 14954 14968
refl 7
law 14970
subst 14952 6 1784 14969 14971
subst 14938 6114 14935 14951 14972
subst 14937 7 14935 14973 14971
+ 313 5
spec 6116 1 6117
spec 6115 5 14976
= 14933 42
refl 14930
law 14979
subst 14978 193 313 1827 14980
subst 14934 14975 14935 14977 14981
subst 14934 14935 7 14974 14982
subst 14934 7 17 1602 14983
mp 14931 14932 14984
intro 14985
mp 501 14929 14986
mp 1311 14987 1602
mp 11846 14925 14988
* 10721 5
s 14284
= 14990 14991
imp 14992 89
all 14993
imp 14994 89
imp 14995 89
all 14996
imp 14997 89
* 9185 1
* 9184 9184
* 9184 15000
s 15001
= 14999 15002
imp 15003 89
all 15004
= 313 9184
imp 15006 89
all 15007
imp 15008 89
spec 428 458 1602
spec 8157 446 8158
mp 8147 15011 8160
mp 10622 15012 1602
mp 15009 15010 15013
* 638 765
s 15015
* 15016 5
s 14269
= 15017 15018
imp 15019 89
all 15020
imp 15021 89
imp 15022 89
all 15023
imp 15024 89
* 636 10720
* 4619 15026
+ 15027 5
* 10721 15028
= 15029 14991
imp 15030 89
all 15031
imp 15032 89
* 380 9184
* 1510 15034
+ 15035 1
spec 15023 15036 1602
* 9185 15036
* 9789 15035
s 15039
= 15038 15040
spec 15031 15035 1602
= 15029 1
* 9185 15035
+ 15044 14999
* 10721 15027
+ 15046 14990
= 15047 1
+ 15044 15002
* 10720 10720
* 10720 15050
s 15051
+ 15046 15052
= 15053 1
* 591 15035
s 15055
+ 15044 15056
* 9727 15027
s 15058
+ 15046 15059
= 15060 1
+ 9185 591
* 15062 15035
s 15063
+ 10721 9727
* 15065 15027
s 15066
* 1 15027
s 15068
= 15067 15069
= 1 9818
= 9818 1
+ 380 168
* 15073 590
s 15074
+ 636 380
* 15076 597
s 15077
= 15078 1
+ 9184 591
s 15080
= 1 15065
+ 10721 1
+ 10720 1
s 15084
= 15083 15085
spec 11 9184 1602
spec 15086 591 15087
refl 15062
law 15089
subst 15082 15062 15081 15088 15090
= 15078 193
* 15076 1
+ 646 385
= 15093 15094
+ 638 5
* 15096 1
+ 8016 59
= 15097 15098
all 15099
spec 80 380 1602
spec 15100 168 15101
spec 15095 590 15102
refl 15075
law 15104
subst 15092 15074 15080 15103 15105
subst 15079 15081 15062 15091 15106
s 6735
= 9818 15108
+ 380 17
s 15110
= 1 15076
addS 380 17
law 15113
refl 15073
law 15115
subst 15112 15073 15111 15114 15116
= 638 193
= 1 1851
refl 15110
law 15120
subst 15119 15110 127 1602 15121
refl 636
law 15123
subst 15118 127 15110 15122 15124
subst 3307 15111 15073 15117 15125
refl 9789
law 15127
subst 15109 636 15073 15126 15128
subst 15072 15075 15062 15107 15129
subst 15071 9789 15062 15130 15128
refl 15064
law 15132
subst 15070 15062 9789 15131 15133
+ 15044 15055
s 15135
+ 15046 15058
s 15137
= 15138 193
= 1 15066
* 15065 1
* 10721 1
* 9727 1
+ 15142 15143
= 15141 15144
+ 15016 5
* 15146 1
* 15016 1
+ 15148 59
= 15147 15149
all 15150
spec 80 9185 1602
spec 15151 591 15152
spec 15145 15035 15153
refl 15063
law 15155
subst 15140 15063 15135 15154 15156
refl 15136
law 15158
subst 15139 15135 15063 15157 15159
addS 15044 15055
law 15161
subst 15061 15136 15064 15160 15162
subst 15061 15064 15040 15134 15163
+ 15046 193
= 15053 15165
= 1 15058
= 15058 1
* 168 1510
* 590 15034
* 15169 15170
* 597 15026
* 1 15172
= 15173 15051
* 380 4619
= 1 15175
= 15175 1
* 380 278
* 636 8948
= 15179 646
refl 15178
law 15181
subst 15180 278 590 1602 15182
+ 14723 4425
+ 4126 15184
+ 5 15185
= 1 15179
= 15179 1
+ 5 4126
* 7334 15189
* 1750 13066
= 15191 1
+ 15189 15184
+ 13066 1
+ 17 5097
= 15194 15195
spec 12382 4126 12383
spec 15196 15184 15197
* 51 15189
* 112 15189
+ 15199 15200
* 51 13066
* 127 13066
+ 15202 15203
= 15204 1
+ 15189 15200
+ 13066 15203
= 15207 15194
= 15203 1
+ 4425 14723
+ 1 13083
= 14402 15211
spec 15 4425 1602
spec 15212 14723 15213
* 112 4126
+ 148 15215
* 127 4728
+ 146 15217
= 15218 1
+ 4425 15215
+ 13083 15217
= 15221 14402
= 15217 1
* 5 430
* 17 7405
= 15225 70
refl 15224
law 15227
subst 15226 430 4728 13442 15228
* 4425 17
* 13083 1
* 17 3135
= 15231 15232
spec 4807 112 4808
spec 15233 17 15234
* 148 17
* 146 112
= 15237 4859
refl 15236
law 15239
subst 15238 148 4425 13777 15240
= 1 15237
* 146 1
* 127 70
= 15243 15244
spec 13752 5 13753
spec 15245 17 15246
subst 15242 15236 15215 15247 15240
subst 15223 15236 15230 15241 15248
subst 15223 15230 15224 15235 15249
subst 15223 15224 14723 15229 15250
refl 15220
law 15252
subst 15222 15215 14723 15251 15253
+ 1 15217
= 15218 15255
refl 15216
law 15257
subst 15256 148 4425 13777 15258
subst 15219 15220 15210 15254 15259
* 127 25
+ 146 3135
= 15261 15262
spec 3143 5 3144
spec 15263 4126 15264
subst 15209 15216 15210 15260 15265
subst 15209 15210 15184 15214 15266
refl 15206
law 15268
subst 15208 15200 15184 15267 15269
+ 1 15203
= 15204 15271
= 15202 1
* 51 4126
+ 244 15274
+ 5154 13822
= 15276 1
+ 5 15274
+ 17 13822
= 15279 25
spec 56 4126 1602
refl 15278
law 15282
subst 15280 15274 4126 15281 15283
+ 1 13822
= 15276 15285
refl 15275
law 15287
subst 15286 244 5 13836 15288
subst 15277 15278 15189 15284 15289
spec 13843 4126 13849
subst 15273 15275 15189 15290 15291
refl 15201
law 15293
subst 15272 15199 15189 15292 15294
subst 15205 15206 15193 15270 15295
spec 13939 15189 13940
subst 15192 15201 15193 15296 15297
subst 15192 15193 15186 15198 15298
* 7334 278
* 1750 8948
= 15301 13937
= 8948 1
* 7299 5
* 7334 17
= 15305 1
+ 244 69
+ 5154 430
= 15308 1
+ 5 69
+ 17 430
= 15311 25
refl 15310
law 15313
subst 15312 69 4126 4939 15314
= 15308 14748
refl 15307
law 15317
subst 15316 244 5 13836 15318
subst 15309 15310 15189 15315 15319
= 13918 13921
spec 3108 17 3109
spec 15321 5 15322
subst 15306 15307 15189 15320 15323
= 8948 4437
refl 278
law 15326
subst 15325 168 7299 7328 15327
subst 15303 15304 15189 15324 15328
refl 15300
law 15330
subst 15302 278 15189 15329 15331
* 1 8948
= 15179 15333
subst 15334 380 7334 7358 15182
subst 15188 15300 15190 15332 15335
subst 15188 15190 15186 15299 15336
subst 15187 15178 15186 15337 15182
+ 5 4425
* 7299 15339
+ 17 13083
* 7334 15341
= 15342 1
+ 4126 14723
+ 15339 15344
+ 4728 14818
+ 15341 15346
= 15347 1
+ 4425 15344
+ 5 15349
+ 13083 15346
+ 17 15351
= 15352 25
= 15351 1
+ 4126 15210
+ 13083 14818
+ 4728 15356
= 15357 5097
refl 15355
law 15359
subst 15358 15210 15184 15214 15360
+ 13083 5097
+ 4728 14402
= 15362 15363
+ 3070 8
+ 3070 1
+ 5 15366
= 15365 15367
all 15368
spec 34 4425 1602
spec 15369 4126 15370
spec 15364 14723 15371
subst 15354 15355 15185 15361 15372
refl 15350
law 15374
subst 15353 15349 15185 15373 15375
+ 15341 1
+ 17 14402
= 15377 15378
spec 12382 4425 12383
spec 15379 15344 15380
subst 15348 15350 15186 15376 15381
* 51 15339
* 17 15339
+ 15383 15384
* 51 15341
* 112 15341
+ 15386 15387
= 15388 1
+ 15339 15384
+ 15341 15387
= 15391 15377
= 15387 1
+ 69 14854
* 112 13083
+ 430 15395
= 15396 1
+ 4126 14854
+ 4728 15395
= 15399 5097
= 15395 1
* 4126 112
spec 5062 112 5063
* 430 127
= 15404 3113
refl 14864
law 15406
subst 15405 69 4126 4939 15407
= 1 15404
spec 5114 112 5115
subst 15409 14864 14854 15410 15407
subst 15401 14864 15402 15408 15411
subst 15401 15402 14723 15403 15412
refl 15398
law 15414
subst 15400 14854 14723 15413 15415
+ 1 15395
= 15396 15417
refl 15394
law 15419
subst 15418 69 4126 4939 15420
subst 15397 15398 15344 15416 15421
* 112 25
+ 430 335
= 15423 15424
spec 13281 5 13282
spec 15425 4425 15426
subst 15393 15394 15344 15422 15427
refl 15390
law 15429
subst 15392 15384 15344 15428 15430
+ 1 15387
= 15388 15432
= 15386 1
+ 244 14527
* 51 13083
+ 5154 15436
= 15437 1
+ 5 14527
+ 17 15436
= 15440 25
spec 56 4425 1602
refl 15439
law 15443
subst 15441 14527 4425 15442 15444
+ 1 15436
= 15437 15446
refl 15435
law 15448
subst 15447 244 5 13836 15449
subst 15438 15439 15339 15445 15450
spec 13843 4425 13849
subst 15434 15435 15339 15451 15452
refl 15385
law 15454
subst 15433 15383 15339 15453 15455
subst 15389 15390 15345 15431 15456
spec 15321 15339 15322
subst 15343 15385 15345 15457 15458
subst 15343 15345 15186 15382 15459
* 7299 1510
* 7334 4619
= 15462 13918
= 4619 1
* 7334 5
* 1750 17
= 15466 1
+ 244 148
+ 5154 146
= 15469 1
+ 5 148
+ 17 146
= 15472 25
refl 15471
law 15474
subst 15473 148 4425 13777 15475
+ 1 146
= 15469 15477
refl 15468
law 15479
subst 15478 244 5 13836 15480
subst 15470 15471 15339 15476 15481
spec 13939 5 13940
subst 15467 15468 15339 15482 15483
= 4619 4437
refl 1510
law 15486
subst 15485 380 7334 7358 15487
subst 15464 15465 15339 15484 15488
refl 15461
law 15490
subst 15463 1510 15339 15489 15491
* 1 4619
= 15175 15493
refl 15169
law 15495
subst 15494 168 7299 7328 15496
subst 15177 15461 15340 15492 15497
subst 15177 15340 15186 15460 15498
subst 15177 15186 15178 15338 15499
subst 15177 15178 9184 15183 15500
subst 15176 15169 9184 15501 15496
* 10720 1
= 15503 15051
= 1 15172
= 15172 1
* 590 380
* 15507 9184
* 597 636
* 15509 10720
* 1 10720
= 15510 15511
spec 6884 380 6885
refl 15508
law 15514
subst 15512 15507 9184 15513 15515
= 1 15510
* 15509 1
* 597 646
= 15518 15519
spec 6897 380 6898
spec 15520 9184 15521
subst 15517 15508 15170 15522 15515
subst 15506 15508 15000 15516 15523
refl 15170
law 15525
subst 15505 15170 15000 15524 15526
refl 15001
law 15528
subst 15504 15000 15170 15527 15529
subst 15174 9184 15169 15502 15530
* 4619 1
* 9727 15532
* 15175 4926
= 15533 15534
* 9773 59
* 643 4841
= 15536 15537
all 15538
* 8030 59
* 952 70
= 15540 15541
all 15542
all 15543
spec 436 168 1602
spec 15544 590 15545
spec 15539 1510 15546
spec 15535 15034 15547
subst 15168 15171 15001 15531 15548
refl 15055
law 15550
subst 15167 15055 15001 15549 15551
refl 15049
law 15553
subst 15166 15001 15055 15552 15554
subst 15054 15057 15040 15164 15555
+ 15046 1
= 15047 15557
refl 15045
law 15559
subst 15558 14999 15002 1602 15560
subst 15048 15049 15040 15556 15561
+ 15027 1
* 10721 15563
+ 15046 15142
= 15564 15565
* 15016 8
+ 15017 15148
= 15567 15568
all 15569
spec 74 9185 1602
spec 15570 15035 15571
spec 15566 1 15572
subst 15043 15045 15040 15562 15573
mp 15041 15042 15574
intro 15575
mp 15033 15037 15576
intro 15577
mp 15025 1602 15578
intro 15579
gen 15580
mp 15005 15014 15581
intro 15582
dne 15583
mp 14998 1602 15584
intro 15585
gen 15586
mp 14922 14989 15587
intro 15588
dne 15589
mp 14919 1602 15590
intro 15591
gen 15592
mp 233 1602 15593
intro 15594
dne 15595
intro 15596
intro 15597
intro 15598
intro 15599
gen 15600
gen 15601
gen 15602
gen 15603
mp 479 14909 15604
intro 15605
* 7405 69
= 15607 1
* 112 83
* 112 69
* 127 15610
= 15611 1
* 112 4431
* 146 148
= 1 15614
spec 15245 70 15246
refl 432
law 15617
subst 15615 432 15613 15616 15618
= 15611 3135
= 15610 1
* 17 148
= 1 15622
= 15622 1
= 15622 70
refl 4431
law 15626
subst 15625 70 4437 14479 15627
subst 15624 14852 14719 14873 15628
subst 15623 4431 14719 15629 15627
* 17 64
= 15215 1
* 1 69
= 15224 59
refl 15633
law 15635
subst 15634 69 4126 4939 15636
* 4437 5
spec 14473 5 14474
* 70 5
= 15236 4437
refl 15640
law 15642
subst 15641 70 4437 14479 15643
= 1 15236
spec 4806 5 14484
subst 15645 15640 15631 15646 15643
subst 15632 15640 15638 15644 15647
subst 15632 15638 15633 15639 15648
subst 15632 15633 14719 15637 15649
= 15610 335
refl 83
law 15652
subst 15651 59 64 4440 15653
subst 15621 15631 14719 15650 15654
subst 15621 14719 4431 15630 15655
refl 15609
law 15657
subst 15620 83 4431 15656 15658
subst 15612 15613 432 15619 15659
spec 13751 59 13754
subst 15608 15609 432 15660 15661
gen 15662
gen 15663
gen 15664
gen 15665
mp 437 15606 15666
intro 15667
spec 419 1 1602
mp 326 15669 1602
* 17 14368
s 15671
= 979 15672
imp 15673 89
all 15674
imp 15675 89
s 59
* 6 15677
= 15678 423
spec 15674 15677 1602
s 64
* 193 15681
* 1 1
* 1 15683
s 15684
= 15682 15685
subst 7090 5 193 1602 7158
* 6 5
s 15688
* 9413 15689
= 15690 1
+ 15683 15684
+ 15683 15692
+ 15683 15693
+ 1 15694
+ 1 15695
+ 1 15696
+ 51 15697
+ 51 15698
* 193 193
* 193 15700
s 15701
* 6 6
* 6 15703
s 15704
= 1 15705
= 15705 1
+ 15698 51
+ 421 422
+ 421 15709
+ 421 15710
+ 5 15711
+ 5 15712
+ 5 15713
+ 51 15714
+ 15715 51
= 15716 1
+ 15697 51
+ 51 15718
+ 15714 51
+ 51 15720
= 15721 313
= 15720 1
+ 51 15696
+ 1 15724
spec 1754 15696 1756
+ 15696 51
+ 1 15727
+ 15713 51
+ 5 15729
= 15730 8
= 15729 1
+ 51 15695
+ 1 15733
spec 1754 15695 1756
+ 15695 51
+ 1 15736
+ 15712 51
+ 5 15738
= 15739 8
= 15738 1
+ 51 15694
+ 1 15742
spec 1754 15694 1756
+ 15694 51
+ 1 15745
+ 15711 51
+ 5 15747
= 15748 8
= 15747 1
+ 51 15693
+ 15683 15751
+ 421 313
+ 421 1
+ 51 15754
= 15753 15755
+ 14368 8
+ 14368 1
+ 5 15758
= 15757 15759
all 15760
spec 34 15683 1602
spec 15761 51 15762
spec 15756 15693 15763
+ 15693 51
+ 15683 15765
+ 15710 51
+ 421 15767
= 15768 15754
= 15767 1
+ 51 15692
+ 15683 15771
spec 15756 15692 15763
+ 15692 51
+ 15683 15774
+ 15709 51
+ 421 15776
= 15777 15754
= 15776 1
+ 51 15684
+ 15683 15780
spec 15756 15684 15763
+ 15684 51
+ 15683 15783
+ 422 51
+ 421 15785
= 15786 15754
+ 422 1
+ 1 422
= 15788 15789
spec 15 15684 1602
spec 15790 51 15791
refl 15784
law 15793
subst 15787 15783 15780 15792 15794
+ 15709 1
+ 421 15788
= 15796 15797
+ 14368 5
+ 15799 1
= 15800 15757
all 15801
spec 23 15683 1602
spec 15802 15684 15803
spec 15798 51 15804
subst 15779 15784 15781 15795 15805
subst 15779 15781 15771 15782 15806
refl 15775
law 15808
subst 15778 15774 15771 15807 15809
+ 15710 1
+ 421 15796
= 15811 15812
spec 15802 15692 15803
spec 15813 51 15814
subst 15770 15775 15772 15810 15815
subst 15770 15772 15751 15773 15816
refl 15766
law 15818
subst 15769 15765 15751 15817 15819
+ 15711 1
+ 421 15811
= 15821 15822
spec 15802 15693 15803
spec 15823 51 15824
subst 15750 15766 15752 15820 15825
subst 15750 15752 15742 15764 15826
refl 15746
law 15828
subst 15749 15745 15742 15827 15829
+ 15712 1
+ 5 15821
= 15831 15832
spec 22 15694 1771
spec 15833 51 15834
subst 15741 15746 15743 15830 15835
subst 15741 15743 15733 15744 15836
refl 15737
law 15838
subst 15740 15736 15733 15837 15839
+ 15713 1
+ 5 15831
= 15841 15842
spec 22 15695 1771
spec 15843 51 15844
subst 15732 15737 15734 15840 15845
subst 15732 15734 15724 15735 15846
refl 15728
law 15848
subst 15731 15727 15724 15847 15849
+ 15714 1
+ 5 15841
= 15851 15852
spec 22 15696 1771
spec 15853 51 15854
subst 15723 15728 15725 15850 15855
subst 15723 15725 15698 15726 15856
refl 15719
law 15858
subst 15722 15718 15698 15857 15859
+ 15715 1
+ 51 15851
= 15861 15862
spec 6116 15697 6117
spec 15863 51 15864
subst 15717 15719 15699 15860 15865
s 15698
= 1 15716
+ 15698 0
s 15869
+ 15715 0
s 15871
= 15872 193
add0 15698
law 15874
refl 15870
law 15876
subst 15873 15869 15698 15875 15877
addS 15698 0
law 15879
subst 15717 15870 15867 15878 15880
refl 15708
law 15882
subst 15868 15708 15867 15881 15883
= 15705 193
= 15704 1
+ 1 15683
+ 1 15887
+ 51 15888
* 313 15889
+ 5 421
+ 5 15891
+ 51 15892
* 1784 15893
= 15894 1
+ 1 15693
+ 15889 15896
+ 5 15710
+ 15893 15898
= 15899 1
+ 15888 15896
+ 51 15901
+ 15892 15898
+ 51 15903
= 15904 313
= 15903 1
+ 15887 15896
+ 1 15907
+ 15891 15898
+ 5 15909
= 15910 8
= 15909 1
+ 15683 15896
+ 1 15913
+ 421 15898
+ 5 15915
= 15916 8
+ 421 8
+ 5 15754
= 15918 15919
spec 15761 1 15762
spec 15920 15693 15921
refl 15914
law 15923
subst 15917 15913 15695 15922 15924
+ 15891 1
= 15926 15919
spec 22 15683 1771
spec 15927 15896 15928
subst 15912 15914 15696 15925 15929
refl 15908
law 15931
subst 15911 15907 15696 15930 15932
+ 15892 1
+ 5 15926
= 15934 15935
spec 22 15887 1771
spec 15936 15896 15937
subst 15906 15908 15697 15933 15938
refl 15902
law 15940
subst 15905 15901 15697 15939 15941
+ 15893 1
+ 51 15934
= 15943 15944
spec 6116 15888 6117
spec 15945 15896 15946
subst 15900 15902 15698 15942 15947
* 51 15889
* 1 15889
+ 15949 15950
* 51 15893
* 5 15893
+ 15952 15953
= 15954 1
+ 15889 15950
+ 15893 15953
= 15957 15943
= 15953 1
* 1 15888
+ 52 15960
* 5 15892
+ 12474 15962
= 15963 1
+ 1 15960
+ 5 15962
= 15966 8
= 15962 1
* 1 15887
+ 15683 15969
* 5 15891
+ 421 15971
= 15972 15754
* 5 8
+ 421 59
= 15974 15975
spec 73 1 12528
spec 15976 15683 15977
refl 15970
law 15979
subst 15973 15969 15692 15978 15980
spec 15976 15887 15977
subst 15968 15970 15693 15981 15982
refl 15965
law 15984
subst 15967 15960 15693 15983 15985
+ 1 15962
= 15963 15987
refl 15961
law 15989
subst 15988 52 1 12536 15990
subst 15964 15965 15896 15986 15991
spec 12543 15888 12544
subst 15959 15961 15896 15992 15993
refl 15956
law 15995
subst 15958 15950 15896 15994 15996
+ 1 15953
= 15954 15998
= 15952 1
* 51 15888
+ 14524 16001
* 51 15892
+ 14524 16003
= 16004 1
+ 51 16001
+ 51 16003
= 16007 313
= 16003 1
* 51 15887
+ 55 16010
* 51 15891
+ 244 16012
= 16013 1
+ 1 16010
+ 5 16012
= 16016 8
= 16012 1
* 51 15683
+ 55 16019
* 51 421
+ 244 16021
= 16022 1
+ 1 16019
+ 5 16021
= 16025 8
spec 56 15683 1602
refl 16024
law 16028
subst 16026 16019 15683 16027 16029
+ 1 16021
= 16022 16031
refl 16020
law 16033
subst 16032 55 1 12993 16034
subst 16023 16024 15887 16030 16035
spec 13847 1 13848
spec 13846 15683 16037
subst 16018 16020 15887 16036 16038
refl 16015
law 16040
subst 16017 16010 15887 16039 16041
+ 1 16012
= 16013 16043
refl 16011
law 16045
subst 16044 55 1 12993 16046
subst 16014 16015 15888 16042 16047
spec 13846 15887 16037
subst 16009 16011 15888 16048 16049
refl 16006
law 16051
subst 16008 16001 15888 16050 16052
+ 1 16003
= 16004 16054
refl 16002
law 16056
subst 16055 14524 51 14539 16057
subst 16005 16006 15889 16053 16058
spec 14546 15888 14547
subst 16000 16002 15889 16059 16060
refl 15951
law 16062
subst 15999 15949 15889 16061 16063
subst 15955 15956 15897 15997 16064
spec 3108 1 3109
spec 3107 15889 16066
subst 15895 15951 15897 16065 16067
subst 15895 15897 15698 15948 16068
* 313 15700
* 1784 15703
= 16071 3105
= 15703 1
* 313 313
* 1784 1784
= 16075 1
+ 313 15887
spec 6115 15887 14976
* 1 313
+ 14544 16079
* 51 1784
* 5 1784
+ 16081 16082
= 16083 1
+ 313 16079
+ 1784 16082
= 16086 6114
= 16082 1
+ 52 15683
+ 12474 421
+ 1 421
= 16090 16091
refl 16089
law 16093
subst 16092 52 1 12536 16094
spec 12543 1 12544
subst 16088 16089 15887 16095 16096
refl 16085
law 16098
subst 16087 16079 15887 16097 16099
+ 1 16082
= 16083 16101
= 16081 1
+ 14524 244
= 16104 1
+ 51 55
+ 51 244
= 16107 313
refl 16106
law 16109
subst 16108 55 1 12993 16110
+ 1 244
= 16104 16112
refl 14545
law 16114
subst 16113 14524 51 14539 16115
subst 16105 16106 313 16111 16116
spec 14546 1 14547
subst 16103 14545 313 16117 16118
refl 16080
law 16120
subst 16102 14544 313 16119 16121
subst 16084 16085 16077 16100 16122
spec 3107 313 16066
subst 16076 16080 16077 16123 16124
subst 16076 16077 15889 16078 16125
* 313 193
* 1784 6
= 16128 3105
refl 16127
law 16130
subst 16129 193 313 1827 16131
= 15703 2187
refl 15700
law 16134
subst 16133 193 313 1827 16135
subst 16073 16127 16074 16132 16136
subst 16073 16074 15889 16126 16137
refl 16070
law 16139
subst 16072 15700 15889 16138 16140
* 1 15703
= 15704 16142
refl 15701
law 16144
subst 16143 193 313 1827 16145
subst 15886 16070 15890 16141 16146
subst 15886 15890 15698 16069 16147
refl 15702
law 16149
subst 15885 15701 15698 16148 16150
subst 15707 15867 15708 15884 16151
subst 15707 15708 15699 15866 16152
subst 15706 15702 15699 16153 16150
+ 51 313
+ 51 15887
* 16155 16156
+ 51 1784
+ 51 15891
* 16158 16159
= 16160 1
+ 1 15896
+ 51 16162
+ 16156 16163
+ 5 15898
+ 51 16165
+ 16159 16166
= 16167 1
+ 15887 16163
+ 51 16169
+ 15891 16166
+ 51 16171
= 16172 313
= 16171 1
+ 15683 16163
+ 1 16175
+ 421 16166
+ 5 16177
= 16178 8
= 16177 1
+ 15683 16162
+ 51 16181
+ 421 16165
+ 51 16183
= 16184 313
= 16183 1
spec 15920 15896 15921
subst 16186 15914 15696 15925 16187
refl 16182
law 16189
subst 16185 16181 15696 16188 16190
spec 15756 16162 15763
subst 16180 16182 15724 16191 16192
refl 16176
law 16194
subst 16179 16175 15724 16193 16195
spec 15927 16163 15928
subst 16174 16176 15725 16196 16197
subst 16174 15725 15698 15726 16198
refl 16170
law 16200
subst 16173 16169 15698 16199 16201
+ 16159 1
+ 51 15926
= 16203 16204
spec 6116 15887 6117
spec 16205 16163 16206
subst 16168 16170 15699 16202 16207
* 51 16156
* 313 16156
+ 16209 16210
* 51 16159
* 1784 16159
+ 16212 16213
= 16214 1
+ 16156 16210
+ 16159 16213
= 16217 16203
= 16213 1
+ 1 15692
+ 16156 16220
+ 5 15709
+ 16159 16222
= 16223 1
+ 15887 16220
+ 51 16225
+ 15891 16222
+ 51 16227
= 16228 313
= 16227 1
+ 15683 16220
+ 1 16231
+ 421 16222
+ 5 16233
= 16234 8
spec 15920 15692 15921
refl 16232
law 16237
subst 16235 16231 15896 16236 16238
spec 15927 16220 15928
subst 16230 16232 16162 16239 16240
refl 16226
law 16242
subst 16229 16225 16162 16241 16243
spec 16205 16220 16206
subst 16224 16226 16163 16244 16245
* 1 16156
+ 16209 16247
* 5 16159
+ 16212 16249
= 16250 1
+ 16156 16247
+ 16159 16249
= 16253 16203
= 16249 1
+ 52 15969
+ 12474 15971
= 16257 1
+ 1 15969
+ 5 15971
= 16260 8
refl 16259
law 16262
subst 16261 15969 15692 15978 16263
+ 1 15971
= 16257 16265
refl 16256
law 16267
subst 16266 52 1 12536 16268
subst 16258 16259 16220 16264 16269
spec 12543 15887 12544
subst 16255 16256 16220 16270 16271
refl 16252
law 16273
subst 16254 16247 16220 16272 16274
+ 1 16249
= 16250 16276
= 16212 1
+ 14524 16010
+ 14524 16012
= 16280 1
+ 51 16010
+ 51 16012
= 16283 313
refl 16282
law 16285
subst 16284 16010 15887 16039 16286
= 16280 16043
refl 16279
law 16289
subst 16288 14524 51 14539 16290
subst 16281 16282 16156 16287 16291
spec 14546 15887 14547
subst 16278 16279 16156 16292 16293
refl 16248
law 16295
subst 16277 16209 16156 16294 16296
subst 16251 16252 16221 16275 16297
spec 3107 16156 16066
subst 16219 16248 16221 16298 16299
subst 16219 16221 16163 16246 16300
refl 16216
law 16302
subst 16218 16210 16163 16301 16303
+ 1 16213
= 16214 16305
refl 16211
law 16307
subst 16306 16209 16156 16294 16308
subst 16215 16216 16164 16304 16309
* 16158 1
+ 55 3105
= 16311 16312
spec 3108 313 3109
spec 16313 16156 16314
subst 16161 16211 16164 16310 16315
subst 16161 16164 15699 16208 16316
* 193 1
s 16318
* 16155 16319
* 16158 15689
= 16321 16311
= 15689 1
+ 15887 51
+ 15891 51
= 16325 1
+ 51 15683
+ 1 16327
spec 1754 15683 1756
+ 15683 51
+ 1 16330
+ 421 51
+ 5 16332
= 16333 8
= 15754 16091
spec 15 15683 1602
spec 16335 51 16336
refl 16331
law 16338
subst 16334 16330 16327 16337 16339
spec 15927 51 15928
subst 16326 16331 16328 16340 16341
subst 16326 16328 16156 16329 16342
s 15887
= 1 16325
+ 15887 0
s 16346
+ 15891 0
s 16348
= 16349 193
add0 15887
law 16351
refl 16347
law 16353
subst 16350 16346 15887 16352 16354
addS 15887 0
law 16356
subst 16326 16347 16344 16355 16357
refl 16324
law 16359
subst 16345 16324 16344 16358 16360
= 15689 193
= 15688 1
* 313 1
* 1784 5
= 16365 1
+ 55 15683
+ 244 421
= 16368 16091
refl 16367
law 16370
subst 16369 55 1 12993 16371
spec 3107 1 16066
subst 16366 16367 15887 16372 16373
= 15688 64
refl 16318
law 16376
subst 16375 193 313 1827 16377
subst 16363 16364 15887 16374 16378
refl 16319
law 16380
subst 16362 16318 15887 16379 16381
subst 16323 16344 16324 16361 16382
subst 16323 16324 16156 16343 16383
refl 16320
law 16385
subst 16322 16319 16156 16384 16386
* 1 15689
= 15690 16388
s 193
= 9413 1
+ 313 51
+ 1784 51
= 16393 1
+ 51 1730
+ 51 1808
= 16396 313
refl 16395
law 16398
subst 16397 1730 313 1807 16399
spec 6115 51 14976
subst 16394 16395 16155 16400 16401
s 313
= 1 16393
+ 313 0
s 16405
+ 1784 0
s 16407
= 16408 193
add0 313
law 16410
refl 16406
law 16412
subst 16409 16405 313 16411 16413
addS 313 0
law 16415
subst 16394 16406 16403 16414 16416
refl 16392
law 16418
subst 16404 16392 16403 16417 16419
= 9413 193
refl 16390
law 16422
subst 16421 193 313 1827 16423
subst 16391 16403 16392 16420 16424
subst 16391 16392 16155 16402 16425
* 16390 16319
refl 16427
law 16428
subst 16389 16390 16155 16426 16429
subst 15691 16320 16157 16387 16430
subst 15691 16157 15699 16317 16431
subst 15691 15699 15702 16154 16432
subst 15686 193 5 15687 16433
mp 15679 15680 16434
intro 16435
mp 15676 1602 16436
intro 16437
gen 16438
mp 196 15670 16439
intro 16440
dne 16441
intro 16442
gen 16443
mp 429 15668 16444
intro 16445
spec 198 1 1602
spec 4644 1 4645
mp 326 16448 1602
subst 3282 1 0 1602 3330
mp 4642 16449 16450
intro 16451
mp 192 16447 16452
intro 16453
gen 16454
mp 420 16446 16455
intro 16456
imp 407 89
all 16458
= 11107 17
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 691 16464
imp 16465 89
imp 16466 89
all 16467
imp 16468 89
* 193 5
spec 397 16470 1602
spec 16469 17 16471
imp 699 89
all 16473
imp 16474 89
spec 16473 1 1602
imp 11114 699
* 459 1
+ 16478 5
= 16479 590
imp 16480 89
all 16481
imp 16482 89
imp 16483 89
imp 8913 16484
imp 16485 89
imp 16486 8922
all 16487
= 400 597
imp 16489 89
all 16490
imp 16491 89
imp 16492 89
imp 268 16493
imp 16494 89
= 597 270
imp 16496 89
all 16497
imp 16498 89
imp 16499 89
imp 268 16500
imp 16501 89
imp 16495 16502
all 16503
all 16504
spec 411 112 1602
spec 16505 17 16506
spec 16488 5 16507
spec 16477 1 16508
mp 407 16509 1602
mp 277 16476 16510
intro 16511
mp 16475 1602 16512
intro 16513
gen 16514
mp 16459 16472 16515
intro 16516
dne 16517
gen 16518
gen 16519
gen 16520
mp 418 16457 16521
intro 16522
mp 406 1602 11253
intro 16524
dne 16525
mp 268 1602 16526
mp 404 1602 1602
intro 16528
intro 16529
mp 406 1602 16530
intro 16531
dne 16532
spec 542 1 1602
= 1 11266
subst 16535 400 127 1602 11274
subst 7639 400 270 11275 16536
mp 271 16534 16537
intro 16538
mp 544 1602 16539
intro 16540
gen 16541
mp 403 16533 16542
intro 16543
dne 16544
mp 274 16527 16545
intro 16546
intro 16547
gen 16548
gen 16549
gen 16550
gen 16551
mp 412 16523 16552
intro 16553
= 386 168
imp 16555 89
all 16556
imp 16557 89
imp 16558 89
imp 384 16559
imp 16560 89
imp 16561 89
all 16562
imp 16563 89
imp 396 16564
all 16565
= 7 168
imp 16567 89
all 16568
imp 16569 89
+ 979 5
= 16571 0
imp 16572 89
all 16573
imp 16574 89
imp 16575 89
imp 16570 16576
imp 16577 89
imp 16578 89
all 16579
imp 16580 89
ind 396
+ 58 0
= 16583 0
imp 16584 89
all 16585
imp 16586 89
imp 16587 89
imp 317 16588
imp 16589 89
spec 16579 0 1602
mp 317 1602 14924
* 193 0
+ 16593 0
= 16594 0
spec 16585 0 1602
* 6 0
+ 16597 0
= 16598 1
mul0 193
law 16600
add0 16593
law 16602
subst 16599 16593 0 16601 16603
mp 16595 16596 16604
intro 16605
mp 16587 16592 16606
intro 16607
mp 16590 16591 16608
intro 16609
mp 16581 16582 16610
+ 646 5
= 16612 380
imp 16613 89
all 16614
imp 16615 89
imp 16616 89
imp 14039 16617
imp 16618 89
imp 16619 89
all 16620
imp 16621 89
mp 390 1602 1602
intro 16623
intro 16624
mp 392 1602 16625
intro 16626
dne 16627
+ 8016 5
= 16629 636
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 14130 16634
imp 16635 89
imp 16636 89
all 16637
imp 16638 89
= 6 380
imp 16640 89
= 9124 636
imp 16642 89
all 16643
imp 16644 89
+ 646 168
= 16646 380
imp 16647 89
all 16648
imp 16649 89
imp 16650 89
imp 16645 16651
imp 16652 89
spec 16637 6 1602
imp 14953 89
= 9129 5
imp 16656 89
all 16657
imp 16658 89
imp 16655 16659
imp 8398 16660
spec 210 6 1602
spec 16661 380 16662
mp 10443 16663 1602
mp 16641 16664 1602
mp 16645 1602 16665
+ 385 6
= 16667 168
spec 16648 1 1602
+ 643 168
= 16670 1
s 386
s 11296
= 16673 193
refl 16672
law 16675
subst 16674 386 17 1602 16676
addS 385 5
law 16678
subst 16671 16672 168 16677 16679
mp 16668 16669 16680
intro 16681
mp 16650 16666 16682
intro 16683
mp 16653 16654 16684
intro 16685
mp 16639 1602 16686
intro 16687
+ 646 0
= 16689 380
imp 16690 89
all 16691
imp 16692 89
imp 16693 89
imp 8151 16694
imp 16695 89
spec 16637 0 1602
spec 317 112 1602
mp 8151 1602 16698
* 380 193
+ 16700 0
= 16701 168
spec 16691 193 1602
+ 11727 0
= 16704 1
+ 385 380
= 11572 1
+ 64 1
+ 64 168
= 16708 16709
= 1 636
= 1 168
refl 6
law 16713
subst 16712 6 380 1602 16714
refl 380
law 16716
subst 16711 380 6 16715 16717
+ 58 6
refl 16719
law 16720
subst 16710 6 380 16718 16721
subst 16707 16667 168 16680 16722
mulS 380 1
law 16724
add0 16700
law 16726
subst 16705 16700 16706 16725 16727
subst 16705 16706 168 16723 16728
mp 16702 16703 16729
intro 16730
mp 16693 16699 16731
intro 16732
mp 16696 16697 16733
intro 16734
mp 16639 1602 16735
intro 16736
mp 16641 16688 16737
intro 16738
dne 16739
mp 16639 1602 16740
intro 16741
gen 16742
mp 389 16628 16743
intro 16744
dne 16745
intro 16746
mp 392 1602 11462
intro 16748
dne 16749
mp 384 16747 16750
mp 16622 1602 16751
intro 16752
gen 16753
mp 395 1602 16754
intro 16755
dne 16756
intro 16757
gen 16758
mp 16566 16611 16759
gen 16760
mp 398 16554 16761
intro 16762
= 8 380
imp 16764 89
all 16765
imp 16766 89
imp 16767 365
imp 326 16768
all 16769
imp 16770 369
imp 16771 89
imp 16772 89
imp 326 16773
imp 16774 89
imp 16775 89
all 16776
imp 16777 89
imp 377 16778
all 16779
imp 216 89
all 16781
imp 16782 89
imp 16783 365
imp 326 16784
all 16785
imp 16786 200
imp 16787 89
imp 16788 89
imp 326 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
ind 377
= 59 168
imp 16796 89
all 16797
imp 16798 89
imp 16783 16799
imp 326 16800
all 16801
imp 102 89
imp 16802 16803
imp 16804 89
imp 16805 89
imp 317 16806
imp 16807 89
spec 16792 193 1602
= 313 0
imp 16810 89
all 16811
imp 16812 89
spec 181 0 1602
imp 108 326
imp 322 16815
all 16816
spec 125 51 1602
spec 16817 1 16818
spec 16816 0 16819
mp 326 16820 1602
mp 16783 16821 1602
mp 16813 16814 16822
intro 16823
dne 16824
intro 16825
intro 16826
gen 16827
mp 16802 1602 16828
mp 102 16829 11089
intro 16830
mp 16805 16592 16831
intro 16832
mp 16808 16809 16833
intro 16834
mp 16794 16795 16835
= 8 636
imp 16837 89
all 16838
imp 16839 89
imp 16840 365
imp 326 16841
all 16842
imp 710 89
imp 16843 16844
imp 16845 89
imp 16846 89
imp 326 16847
imp 16848 89
imp 16849 89
all 16850
imp 16851 89
* 5 168
= 313 16853
imp 16854 89
all 16855
imp 16856 89
* 17 380
= 59 16858
imp 16859 89
all 16860
imp 16861 89
imp 16767 16862
imp 326 16863
all 16864
= 113 16853
imp 16866 89
all 16867
imp 16868 89
imp 16869 89
imp 16865 16870
imp 16871 89
imp 16872 89
imp 16857 16873
imp 16874 89
spec 16850 2187 1602
= 313 168
imp 16877 89
all 16878
imp 16879 89
spec 333 1 1602
spec 332 6 16881
mp 326 16882 1602
spec 317 5 1602
mp 16880 16883 16884
mp 16857 1602 16885
imp 16712 89
= 70 112
imp 16888 89
all 16889
imp 16890 89
= 70 148
imp 16892 89
all 16893
imp 16894 89
imp 16891 16895
spec 346 1 1602
spec 345 5 16897
spec 16896 168 16898
imp 445 494
imp 326 16900
spec 16901 1 1602
mp 326 16902 1602
spec 348 17 14250
spec 209 168 14248
mp 16767 16905 1602
mp 16887 16906 1602
mp 384 16904 16907
mp 361 16903 16908
mp 365 16899 16909
mp 16862 1602 16910
intro 16911
= 64 16853
spec 16860 5 1602
= 4437 16858
subst 3282 1 168 1602 3330
= 385 7161
spec 66 168 1602
spec 16917 5 16918
subst 16915 168 1 16916 16919
mp 16913 16914 16920
intro 16921
mp 16862 1602 16922
intro 16923
mp 16887 16912 16924
intro 16925
dne 16926
intro 16927
intro 16928
gen 16929
mp 16865 1602 16930
= 8 16853
imp 16932 89
all 16933
imp 16934 89
spec 10232 1 10233
spec 11957 2187 16936
mp 121 16937 1602
spec 356 1 1602
spec 355 6 16939
mp 16880 16940 16884
mp 16935 16938 16941
mp 16869 16931 16942
intro 16943
mp 16872 16886 16944
intro 16945
mp 16875 16876 16946
intro 16947
intro 16948
mp 121 1602 1602
intro 16950
intro 16951
mp 370 1602 16952
intro 16953
dne 16954
mp 121 16949 16955
intro 16956
mp 368 1602 1602
intro 16958
intro 16959
mp 370 1602 16960
intro 16961
dne 16962
mp 368 16957 16963
intro 16964
mp 371 1602 1602
intro 16966
intro 16967
mp 373 1602 16968
intro 16969
dne 16970
mp 371 16965 16971
intro 16972
mp 373 1602 10400
intro 16974
dne 16975
mp 326 16973 16976
intro 16977
mp 374 16978 1602
mp 16852 1602 16979
intro 16980
gen 16981
mp 376 1602 16982
intro 16983
dne 16984
intro 16985
gen 16986
mp 16780 16836 16987
gen 16988
mp 379 16763 16989
intro 16990
+ 12477 1
= 16992 69
imp 16993 89
all 16994
imp 16995 89
= 25 12477
imp 16997 89
all 16998
imp 16999 89
= 113 3123
imp 17001 89
all 17002
imp 17003 89
+ 3123 1
= 17005 5
imp 17006 89
all 17007
imp 17008 89
imp 17009 121
imp 17004 17010
spec 11958 12474 11959
spec 17011 59 17012
= 5 12474
imp 7899 121
spec 110 5 1602
spec 17015 12474 17016
= 1 12477
refl 12474
law 17019
subst 17018 12474 5 12500 17020
mp 17014 17017 17021
mp 17000 17013 17022
= 17005 148
imp 17024 89
all 17025
imp 17026 89
imp 326 17027
imp 14061 17028
= 147 4762
imp 17030 89
all 17031
imp 17032 89
imp 108 17033
imp 12007 17034
all 17035
= 1650 112
imp 17037 89
all 17038
imp 17039 89
+ 4770 1
= 17041 148
imp 17042 89
all 17043
imp 17044 89
imp 108 17045
imp 17040 17046
all 17047
all 17048
spec 157 5 1602
spec 17049 5 17050
spec 17036 51 17051
spec 17029 1 17052
mp 10435 17053 10437
mp 326 17054 1602
mp 16996 17023 17055
intro 17056
gen 17057
gen 17058
mp 357 16991 17059
intro 17060
+ 7304 1
= 17062 1808
imp 17063 89
all 17064
imp 17065 89
= 13149 18
imp 17067 89
all 17068
imp 17069 89
imp 17070 11955
all 17071
spec 166 5 1602
spec 17072 1 17073
spec 164 51 17074
= 169 1808
imp 17076 89
all 17077
imp 17078 89
= 17062 168
imp 17080 89
all 17081
imp 17082 89
+ 7309 1
= 17084 380
imp 17085 89
all 17086
imp 17087 89
= 17084 5
imp 17089 89
all 17090
imp 17091 89
imp 8398 17092
imp 17088 17093
+ 1599 1
= 17095 17
imp 17096 89
all 17097
imp 17098 89
= 17095 5
imp 17100 89
all 17101
imp 17102 89
imp 108 17103
imp 17099 17104
all 17105
spec 125 1808 1602
spec 17106 6 17107
spec 17094 1730 17108
= 1808 6
imp 14956 17092
spec 110 1808 1602
spec 17111 6 17112
subst 16712 6 1784 14969 16714
subst 14956 1784 6 17114 14954
mp 17110 17113 17115
mp 17083 17109 17116
= 7 1808
imp 17118 89
all 17119
imp 17120 89
= 740 168
imp 17122 89
all 17123
imp 17124 89
imp 186 8398
imp 17125 17126
spec 8407 193 8408
spec 17127 1730 17128
mp 173 17129 1602
= 193 1730
imp 1805 186
spec 110 193 1602
spec 17132 1730 17133
subst 1809 1730 313 1807 1825
subst 1805 313 1730 17135 1827
mp 17131 17134 17136
mp 17121 17130 17137
mp 17079 17117 17138
mp 17066 17075 17139
intro 17140
gen 17141
gen 17142
mp 350 17061 17143
intro 17144
= 3135 430
imp 17146 89
all 17147
imp 17148 89
* 112 64
= 17150 69
spec 17147 64 1602
* 127 4126
= 17153 1
* 335 5
* 4762 17
= 17156 4437
refl 17155
law 17158
subst 17157 335 17 1602 17159
= 1 17156
spec 13752 1 13753
spec 4765 5 17162
subst 17161 17155 17150 17163 17159
subst 17154 17155 69 17160 17164
mp 17151 17152 17165
intro 17166
mp 17149 1602 17167
intro 17168
gen 17169
mp 338 1602 17170
intro 17171
dne 17172
intro 17173
gen 17174
gen 17175
gen 17176
mp 347 17145 17177
intro 17178
+ 14524 1
= 17180 69
imp 17181 89
all 17182
imp 17183 89
= 313 14524
imp 17185 89
all 17186
imp 17187 89
= 17180 5
imp 17189 89
all 17190
imp 17191 89
imp 17192 326
imp 17188 17193
spec 16817 14524 16818
spec 17194 59 17195
= 51 14524
= 51 1
imp 17198 326
spec 110 51 1602
spec 17199 14524 17200
= 1 14524
refl 14524
law 17203
subst 17202 14524 51 14539 17204
mp 17197 17201 17205
mp 17188 17196 17206
= 17180 148
imp 17208 89
all 17209
imp 17210 89
imp 326 17211
imp 571 17212
= 12018 4762
imp 17214 89
all 17215
imp 17216 89
imp 108 17217
imp 441 17218
all 17219
spec 12033 5 12034
spec 17220 51 17221
spec 17213 1 17222
mp 322 17223 1602
mp 326 17224 1602
mp 17184 17207 17225
intro 17226
intro 17227
gen 17228
gen 17229
mp 334 17179 17230
intro 17231
imp 97 317
spec 175 0 1602
spec 17233 1 17234
mp 97 17235 14021
gen 17236
mp 318 17232 17237
intro 17238
= 51 251
imp 17240 89
all 17241
imp 17242 89
imp 17243 89
imp 249 17244
imp 17245 89
= 51 270
imp 17247 89
all 17248
imp 17249 89
imp 17250 89
imp 268 17251
imp 17252 89
= 51 289
imp 17254 89
all 17255
imp 17256 89
imp 17257 89
imp 287 17258
imp 17259 89
imp 17253 17260
imp 262 17261
all 17262
all 17263
imp 17246 89
imp 17264 17265
imp 17266 89
imp 17267 89
imp 17246 17268
imp 17269 89
imp 17270 89
all 17271
imp 17272 89
spec 310 51 1602
s 14524
= 243 17275
imp 17276 89
all 17277
imp 17278 89
* 1 17275
+ 17280 51
= 51 17281
imp 17282 89
all 17283
imp 17284 89
imp 17285 89
imp 17279 17286
imp 17287 89
* 168 51
s 17289
= 7 17290
imp 17291 89
all 17292
imp 17293 89
* 1 17290
+ 17295 5
= 51 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17294 17301
imp 17302 89
* 281 51
s 17304
= 280 17305
imp 17306 89
all 17307
imp 17308 89
* 1 17305
+ 17310 278
= 51 17311
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 17309 17316
imp 17317 89
imp 17303 17318
imp 262 17319
all 17320
all 17321
imp 17288 89
imp 17322 17323
imp 17324 89
imp 17325 89
imp 17288 17326
imp 17327 89
spec 17271 51 1602
+ 242 0
= 17330 17275
spec 17277 0 1602
= 17330 1
+ 51 51
= 1 17275
= 17275 1
= 1 17334
= 17334 1
+ 51 0
s 17339
= 17340 193
add0 51
law 17342
refl 17340
law 17344
subst 17341 17339 51 17343 17345
addS 51 0
law 17347
subst 17338 17340 242 17346 17348
refl 17334
law 17350
subst 17337 17334 242 17349 17351
= 17275 193
refl 17275
law 17354
subst 17353 14524 51 14539 17355
subst 17336 242 17334 17352 17356
subst 17335 17275 17334 17357 17355
+ 17334 0
add0 17334
law 17360
= 17330 1811
refl 17330
law 17363
subst 17362 242 17334 17352 17364
subst 17333 17359 17334 17361 17365
subst 17333 17334 17275 17358 17366
mp 17331 17332 17367
intro 17368
mp 17279 1602 17369
* 0 17275
+ 17371 51
= 51 17372
spec 17283 0 1602
= 1 17372
= 17372 1
+ 0 51
spec 3 51 1602
= 17372 1730
= 17371 1
* 0 17334
spec 49 17334 1602
= 17371 48
refl 17371
law 17384
subst 17383 17275 17334 17357 17385
subst 17380 17381 0 17382 17386
refl 17372
law 17388
subst 17379 17371 0 17387 17389
subst 17376 17377 51 17378 17390
subst 17375 17372 51 17391 17389
mp 17373 17374 17392
intro 17393
mp 17285 17370 17394
intro 17395
mp 17288 1602 17396
mp 17322 1602 10499
mp 17288 17398 17396
intro 17399
mp 17325 17397 17400
intro 17401
mp 17328 17329 17402
intro 17403
mp 17273 17274 17404
intro 17405
mp 312 17239 17406
intro 17407
mp 186 1602 11803
intro 17409
dne 17410
intro 17411
gen 17412
gen 17413
mp 241 17408 17414
intro 17415
imp 3282 89
spec 209 5 14248
imp 369 361
spec 206 5 1602
spec 17419 1 17420
mp 200 17421 1602
mp 204 17418 17422
spec 17015 1 17016
subst 3282 1 5 1602 3330
mp 104 17424 17425
mp 108 1602 17426
intro 17427
mp 17417 17423 17428
intro 17429
gen 17430
gen 17431
mp 237 17416 17432
intro 17433
imp 117 89
= 221 220
* 112 193
= 220 17437
= 17 112
imp 17438 17439
imp 1311 17440
= 17437 221
= 112 5
imp 17442 17443
imp 11955 17444
all 17445
spec 226 5 1602
spec 17446 17 17447
spec 17441 1 17448
imp 16844 445
spec 206 17 1602
spec 17450 5 17451
mp 17435 17452 1602
mp 457 17449 17453
= 1 1629
subst 17455 220 221 1602 1837
mp 17436 17454 17456
subst 7090 5 17 17457 7158
mp 37 1602 17458
intro 17459
= 17437 220
imp 17461 8028
imp 132 17462
* 127 193
= 17464 221
= 127 5
imp 17465 17466
imp 10229 17467
all 17468
spec 226 17 1602
spec 17469 5 17470
spec 17463 1 17471
mp 117 17472 1602
mp 222 17473 1602
mp 37 1602 17474
intro 17475
mp 17435 17460 17476
intro 17477
dne 17478
intro 17479
gen 17480
gen 17481
gen 17482
mp 230 17434 17483
intro 17484
= 2187 0
= 127 128
= 1 3313
refl 7314
law 17489
subst 17488 7314 112 7348 17490
subst 17487 0 1 16450 17491
subst 8029 113 17 1602 17492
intro 17493
= 16708 0
= 13100 0
imp 17496 191
spec 218 64 1602
spec 17497 1 17498
+ 4126 5
= 17500 1
= 1 16853
mulS 1 5
law 17503
refl 2187
law 17505
subst 17502 2187 16708 17504 17506
subst 17501 2187 0 1602 17507
mp 17495 17499 17508
mp 191 17494 17509
intro 17510
+ 1629 2187
+ 1629 0
= 17512 17513
+ 1 16853
= 17515 1811
= 16853 0
imp 17516 17517
+ 1 16858
= 17519 13
= 16858 5
imp 17520 17521
all 17522
spec 46 2187 1602
spec 17523 0 17524
spec 17518 1629 17525
* 127 168
+ 17527 16853
= 17528 1
* 113 6
* 1632 168
= 17531 1
* 17 6
* 112 168
= 17534 1
+ 17527 0
= 1 17536
add0 1629
law 17538
refl 17513
law 17540
subst 17537 17513 1629 17539 17541
= 1 17527
refl 1629
law 17544
subst 17543 1629 17533 1602 17545
subst 17535 1629 17513 17542 17546
= 17531 1511
refl 17530
law 17549
subst 17548 113 17 1602 17550
subst 17532 17533 17513 17547 17551
+ 4425 112
+ 64 17553
+ 1 17554
= 1 17531
* 7305 1784
+ 5 127
* 17558 7299
= 17559 1
+ 1 64
+ 17561 17553
+ 15189 1
+ 5 13100
= 17563 17564
spec 22 64 1771
spec 17565 17553 17566
* 1 1784
* 112 1784
+ 17568 17569
* 5 7299
* 127 7299
+ 17571 17572
= 17573 1
+ 17561 17569
+ 15189 17572
= 17576 17563
= 17572 1
+ 112 4425
spec 7341 4425 7342
+ 3123 148
+ 3125 146
= 17582 1
+ 112 148
+ 127 146
= 17585 128
refl 17584
law 17587
subst 17586 148 4425 13777 17588
= 17582 15477
refl 17581
law 17591
subst 17590 3123 112 3130 17592
subst 17583 17584 17579 17589 17593
spec 3137 5 3145
subst 17578 17581 17579 17594 17595
subst 17578 17579 17553 17580 17596
refl 17575
law 17598
subst 17577 17569 17553 17597 17599
+ 1 17572
= 17573 17601
= 17571 1
+ 52 64
+ 12474 4126
+ 1 4126
= 17605 17606
refl 17604
law 17608
subst 17607 52 1 12536 17609
spec 12543 5 12544
subst 17603 17604 17561 17610 17611
refl 17570
law 17613
subst 17602 17568 17561 17612 17614
subst 17574 17575 17562 17600 17615
* 17558 1
+ 59 3135
= 17617 17618
spec 79 112 12554
spec 17619 1784 17620
subst 17560 17570 17562 17616 17621
subst 17560 17562 17555 17567 17622
* 7305 6
* 17558 168
= 17625 17617
refl 17624
law 17627
subst 17626 6 1784 14969 17628
spec 7341 1 7342
subst 17548 113 7305 17630 17550
subst 17532 17624 17557 17629 17631
subst 17532 17557 17555 17623 17632
subst 17556 17530 17555 17633 17550
+ 17553 17561
+ 13083 127
+ 17636 15189
= 17637 1
+ 64 112
+ 1 17639
+ 4425 17640
+ 4126 127
+ 5 17642
+ 13083 17643
= 17644 1
+ 4425 17639
+ 1 17646
+ 13083 17642
+ 5 17648
= 17649 8
+ 13083 13100
+ 4126 14402
= 17651 17652
spec 15369 64 15370
spec 17653 112 17654
refl 17647
law 17656
subst 17650 17646 17554 17655 17657
spec 15369 1 15370
spec 14404 17639 17659
subst 17645 17647 17555 17658 17660
+ 112 17561
+ 4425 17662
+ 127 15189
+ 13083 17664
= 17665 14402
= 17664 1
+ 112 64
+ 1 17668
+ 127 4126
+ 5 17670
= 17671 8
spec 7341 64 7342
refl 17669
law 17674
subst 17672 17668 17639 17673 17675
spec 12857 64 12858
subst 17667 17669 17640 17676 17677
refl 17663
law 17679
subst 17666 17662 17640 17678 17680
+ 17636 1
+ 13083 128
= 17682 17683
+ 3070 5
+ 17685 1
= 17686 15365
all 17687
spec 23 4425 1602
spec 17688 112 17689
spec 17684 17561 17690
subst 17638 17663 17641 17681 17691
subst 17638 17641 17555 17661 17692
+ 17553 2187
+ 17636 16853
= 17695 17682
= 16853 1
= 16853 59
subst 17698 6 1784 14969 17506
subst 17697 17568 17561 17612 17699
refl 17694
law 17701
subst 17696 2187 17561 17700 17702
= 17528 17515
= 17527 1
= 17527 3135
subst 17706 6 1784 14969 17545
subst 17705 17569 17553 17597 17707
refl 17512
law 17709
subst 17704 1629 17553 17708 17710
subst 17529 17694 17635 17703 17711
subst 17529 17635 17555 17693 17712
subst 17529 17555 17530 17634 17713
subst 17529 17530 17513 17552 17714
mp 17514 17526 17715
mp 17486 17511 17716
mp 8028 1602 17717
intro 17718
gen 17719
mp 116 1602 17720
intro 17721
dne 17722
intro 17723
intro 17724
gen 17725
gen 17726
gen 17727
mp 227 17485 17728
intro 17729
+ 5 193
= 17731 0
= 193 0
imp 17732 17733
imp 217 17734
all 17735
= 1811 0
= 0 0
imp 17737 17738
ind 217
refl 0
law 17741
intro 17742
mp 17739 17740 17743
= 9 0
nz 8
law 17746
s 18
= 17748 1
+ 17 6
= 1 17750
addS 5 1
law 17752
refl 17731
law 17754
subst 17751 17731 9 17753 17755
subst 17749 17731 0 1602 17756
mp 17745 17747 17757
intro 17758
dne 17759
intro 17760
intro 17761
gen 17762
mp 17736 17744 17763
gen 17764
mp 219 17730 17765
intro 17766
spec 8407 1 8408
spec 14015 5 17768
spec 9394 1 9395
mp 108 17770 1602
mp 187 17771 1602
mp 186 17769 17772
mp 204 17773 1602
mp 10480 10481 17774
intro 17775
dne 17776
intro 17777
intro 17778
gen 17779
gen 17780
mp 215 17767 17781
intro 17782
mp 192 16447 1602
spec 1303 1 1602
+ 636 5
= 17786 1
= 1 133
refl 135
law 17789
subst 17788 135 17 1602 17790
subst 3165 17 135 17791 3278
= 17786 128
+ 51 7305
+ 112 193
+ 127 6
= 1 17796
= 17796 1
+ 112 313
+ 127 1784
= 17800 1
+ 51 113
+ 51 1632
= 17803 313
refl 17802
law 17805
subst 17804 113 7305 17630 17806
= 1783 1787
spec 12847 51 12848
spec 17808 1 17809
subst 17801 17802 17794 17807 17810
= 17796 128
refl 17795
law 17813
subst 17812 193 313 1827 17814
subst 17798 17799 17794 17811 17815
subst 17797 17795 17794 17816 17814
+ 7334 1
+ 1750 5
= 17819 1
+ 1750 1
= 17821 1787
spec 6116 112 6117
spec 17822 1 17823
subst 17820 17802 17794 17807 17824
= 17786 13
refl 740
law 17827
subst 17826 380 7334 7358 17828
subst 17787 17818 17794 17825 17829
subst 17787 17794 17795 17817 17830
subst 17793 193 5 15687 17831
subst 17787 135 17 17792 17832
mp 1264 17785 17833
intro 17834
mp 1305 1602 17835
intro 17836
gen 17837
mp 196 17784 17838
intro 17839
dne 17840
mp 1267 1602 17841
intro 17842
= 112 113
= 1 7314
refl 7312
law 17846
subst 17845 7312 17 7318 17847
subst 17844 0 1 16450 17848
subst 8691 25 5 1602 17849
mp 37 1602 17850
intro 17851
dne 17852
mp 1267 1602 17853
intro 17854
mp 192 17843 17855
intro 17856
dne 17857
mp 1267 1602 17858
intro 17859
gen 17860
mp 107 1602 17861
intro 17862
dne 17863
intro 17864
intro 17865
gen 17866
gen 17867
mp 211 17783 17868
intro 17869
= 8 168
imp 17871 89
all 17872
imp 17873 89
imp 238 17874
all 17875
imp 206 17876
all 17877
imp 97 89
imp 17879 16783
all 17880
ind 206
mp 97 1602 14021
intro 17883
dne 17884
intro 17885
gen 17886
mp 17881 17882 17887
= 25 380
imp 17889 89
all 17890
imp 17891 89
spec 175 1 1602
spec 174 17 17893
spec 17450 1 1602
= 637 6
imp 17896 89
all 17897
imp 17898 89
imp 710 17899
spec 175 17 1602
spec 17900 1 17901
mp 121 17902 1602
subst 8404 193 5 15687 17903
mp 1267 1602 17904
intro 17905
mp 369 17895 17906
mp 361 17894 17907
subst 16840 193 5 15687 17908
mp 17892 1602 17909
intro 17910
gen 17911
mp 196 17784 17912
intro 17913
dne 17914
mp 17874 1602 17915
intro 17916
spec 97 6 1602
subst 16767 0 1 16450 17918
mp 17874 1602 17919
intro 17920
mp 192 17917 17921
intro 17922
dne 17923
intro 17924
gen 17925
intro 17926
gen 17927
mp 17878 17888 17928
mp 207 17870 17929
intro 17930
imp 17733 89
= 6 193
imp 17933 89
all 17934
imp 17935 89
imp 17932 17936
imp 198 17937
all 17938
imp 17738 89
= 0 193
imp 17941 89
all 17942
imp 17943 89
imp 17940 17944
ind 198
mp 17738 1602 17742
intro 17947
dne 17948
intro 17949
mp 17945 17946 17950
= 193 193
spec 17934 1 1602
refl 193
law 17954
mp 17952 17953 17955
intro 17956
intro 17957
intro 17958
gen 17959
mp 17939 17951 17960
mp 199 17931 17961
intro 17962
mp 186 17769 1602
spec 110 1 1602
spec 109 5 17965
subst 7090 5 1 1602 7158
mp 3282 17966 17967
mp 204 17964 17968
mp 10480 10481 17969
intro 17970
intro 17971
gen 17972
gen 17973
mp 190 17963 17974
intro 17975
nz 1
law 17977
= 17731 1813
= 1634 1811
= 6 0
imp 17980 17981
spec 1642 0 1643
spec 17982 5 17983
= 17750 1
= 1 7312
refl 1813
law 17987
subst 17986 1813 5 14959 17988
subst 14938 5 1813 17989 1602
+ 17 1784
= 17991 1
+ 17 313
= 17993 14947
spec 12692 51 12693
spec 17994 1 17995
subst 17992 1753 14935 14945 17996
= 17750 25
subst 17998 193 313 1827 17755
subst 17985 1752 14935 17997 17999
subst 17985 14935 7 14974 18000
subst 17985 7 1813 17990 18001
mp 17979 17984 18002
mp 17733 17978 18003
mp 89 1602 18004
intro 18005
gen 18006
mp 179 1602 18007
intro 18008
dne 18009
intro 18010
gen 18011
mp 182 17976 18012
intro 18013
spec 17123 1 1602
+ 380 5
= 18016 193
= 1 135
refl 25
law 18019
subst 18018 25 5 1602 18020
subst 7090 5 25 18021 7158
= 18016 1
+ 51 42
s 25
s 135
= 1 18026
= 18026 1
+ 42 51
+ 5 112
+ 18030 51
= 18031 1
+ 1 7299
spec 1754 17 1756
+ 1 7304
+ 5 7309
= 18036 8
refl 18035
law 18038
subst 18037 7304 7299 7308 18039
+ 18030 1
= 18041 12690
spec 22 17 1771
spec 18042 51 18043
subst 18032 18035 18033 18040 18044
subst 18032 18033 18024 18034 18045
s 42
= 1 18031
+ 42 0
s 18049
+ 18030 0
s 18051
= 18052 193
add0 42
law 18054
refl 18050
law 18056
subst 18053 18049 42 18055 18057
addS 42 0
law 18059
subst 18032 18050 18047 18058 18060
refl 18029
law 18062
subst 18048 18029 18047 18061 18063
= 18026 193
spec 7306 1 7307
refl 18025
law 18067
subst 18065 25 42 18066 18068
subst 18028 18047 18029 18064 18069
subst 18028 18029 18024 18046 18070
subst 18027 18025 18024 18071 18068
+ 7334 5
= 18073 1
+ 51 135
= 18075 313
refl 14947
law 18077
subst 18076 25 42 18066 18078
= 17818 17802
spec 6116 17 6117
spec 18080 1 18081
subst 18074 14947 18024 18079 18082
= 18016 13
refl 169
law 18085
subst 18084 168 7299 7328 18086
subst 18023 14946 18024 18083 18087
subst 18023 18024 18025 18072 18088
subst 18017 25 5 18022 18089
mp 170 18015 18090
intro 18091
mp 17125 1602 18092
intro 18093
gen 18094
mp 107 1602 18095
intro 18096
dne 18097
intro 18098
gen 18099
gen 18100
mp 176 18014 18101
intro 18102
spec 130 1 1602
+ 113 5
= 18105 18
= 13149 113
= 1632 112
imp 18107 18108
= 9942 8
= 1648 5
imp 18110 18111
all 18112
spec 40 113 1602
spec 18113 17 18114
spec 18109 5 18115
+ 1632 17
= 18117 1
+ 1 18030
+ 133 5
= 1 18120
= 18120 1
+ 17 127
+ 18123 5
= 18124 1
+ 5 7305
spec 32 112 12708
+ 17 1632
= 18128 25
refl 12690
law 18130
subst 18129 113 7305 17630 18131
+ 18123 1
+ 17 128
= 18133 18134
spec 12382 112 12383
spec 18135 1 18136
subst 18125 12690 18126 18132 18137
subst 18125 18126 18119 18127 18138
= 18120 13
spec 7341 5 7342
refl 159
law 18142
subst 18140 135 18030 18141 18143
subst 18122 18041 18119 18139 18144
subst 18121 159 18119 18145 18143
+ 7305 5
+ 17558 17
= 18148 1
+ 1 135
+ 5 133
= 18151 8
refl 18150
law 18153
subst 18152 135 18030 18141 18154
+ 17558 1
= 18156 12856
spec 22 112 1771
spec 18157 5 18158
subst 18149 18150 18119 18155 18159
= 18117 42
refl 18105
law 18162
subst 18161 113 7305 17630 18163
subst 18118 18147 18119 18160 18164
subst 18118 18119 159 18146 18165
subst 18118 159 18 1602 18166
mp 18106 18116 18167
mp 114 18104 18168
intro 18169
mp 132 1602 18170
intro 18171
gen 18172
mp 162 1602 18173
intro 18174
dne 18175
intro 18176
gen 18177
gen 18178
gen 18179
mp 167 18103 18180
intro 18181
+ 3078 1
= 18183 146
imp 18184 89
all 18185
imp 18186 89
+ 3081 1
= 18188 3078
imp 18189 89
all 18190
imp 18191 89
+ 4425 3135
+ 3078 18193
= 18194 146
spec 18190 18193 1602
+ 13083 64
+ 3081 18197
= 18198 4859
= 1 12273
refl 553
law 18201
subst 18200 553 127 1602 18202
subst 7590 127 553 18203 7702
* 12273 5
+ 13083 18205
+ 3081 18206
* 12273 1
= 18207 18208
= 1 1632
refl 113
law 18211
subst 18210 113 17 1602 18212
subst 3165 17 113 18213 3278
= 18207 1
+ 4425 3070
+ 7525 18216
+ 64 18217
* 553 113
* 12273 1632
= 1 18220
= 18220 1
* 1747 7305
+ 17 590
* 18224 17558
= 18225 1
+ 64 4425
+ 7525 3070
+ 18227 18228
+ 4126 13083
+ 6907 3126
+ 18230 18231
= 18232 1
+ 4425 18228
+ 64 18234
+ 13083 18231
+ 4126 18236
= 18237 13100
+ 13083 12352
+ 6907 14402
= 18239 18240
spec 15369 7525 15370
spec 18241 3070 18242
refl 18235
law 18244
subst 18238 18234 18217 18243 18245
+ 18230 1
= 18247 17652
spec 13216 4425 13217
spec 18248 18228 18249
subst 18233 18235 18218 18246 18250
* 5 7305
* 446 7305
+ 18252 18253
* 17 17558
* 590 17558
+ 18255 18256
= 18257 1
+ 18227 18253
+ 18230 18256
= 18260 18247
= 18256 1
+ 3140 3078
+ 6914 3081
= 18264 1
+ 7525 3078
+ 6907 3081
= 18267 12352
refl 18266
law 18269
subst 18268 3078 3070 3091 18270
= 18264 3095
refl 18263
law 18273
subst 18272 3140 7525 12920 18274
subst 18265 18266 18228 18271 18275
* 590 8
+ 6914 3087
= 18277 18278
spec 4967 1 4968
spec 18279 112 18280
subst 18262 18263 18228 18276 18281
refl 18259
law 18283
subst 18261 18253 18228 18282 18284
+ 1 18256
= 18257 18286
= 18255 1
+ 59 4425
+ 69 13083
= 18290 15211
refl 18289
law 18292
subst 18291 59 64 4440 18293
spec 12491 1 12492
spec 72 112 18295
subst 18288 18289 18227 18294 18296
refl 18254
law 18298
subst 18287 18252 18227 18297 18299
subst 18258 18259 18229 18285 18300
* 18224 1
+ 70 3087
= 18302 18303
* 135 1
+ 335 59
= 18305 18306
all 18307
spec 80 5 1602
spec 18308 446 18309
spec 18304 7305 18310
subst 18226 18254 18229 18301 18311
subst 18226 18229 18218 18251 18312
* 1747 113
* 18224 1632
= 18315 18302
refl 18314
law 18317
subst 18316 113 7305 17630 18318
* 1 1632
= 18220 18320
spec 3043 5 3044
refl 18219
law 18323
subst 18321 553 1747 18322 18324
subst 18222 18314 18223 18319 18325
subst 18222 18223 18218 18313 18326
subst 18221 18219 18218 18327 18324
+ 7525 4425
+ 64 18329
+ 3070 18330
+ 6907 13083
+ 4126 18332
+ 3126 18333
= 18334 1
+ 3070 18329
+ 64 18336
+ 3126 18332
+ 4126 18338
= 18339 13100
= 18338 1
+ 3070 4425
+ 7525 18342
+ 3126 13083
+ 6907 18344
= 18345 12352
+ 3126 1
= 18347 3128
spec 15 3070 1602
spec 18348 4425 18349
refl 18343
law 18351
subst 18346 18342 18216 18350 18352
+ 3126 12352
+ 6907 18347
= 18354 18355
+ 4717 8
+ 4717 1
+ 5 18358
= 18357 18359
all 18360
spec 34 3070 1602
spec 18361 7525 18362
spec 18356 4425 18363
subst 18341 18343 18217 18353 18364
refl 18337
law 18366
subst 18340 18336 18217 18365 18367
+ 3126 13100
+ 4126 18347
= 18369 18370
spec 18361 64 18362
spec 18371 18329 18372
subst 18335 18337 18218 18368 18373
* 553 1
+ 4425 18375
+ 3070 18376
+ 3126 18206
= 18378 18347
= 18206 1
+ 64 7525
+ 4425 18381
+ 4126 6907
+ 13083 18383
= 18384 1
+ 4425 7525
+ 64 18386
+ 13083 6907
+ 4126 18388
= 18389 13100
spec 15212 7525 15213
refl 18387
law 18392
subst 18390 18386 18329 18391 18393
spec 17653 7525 17654
subst 18385 18387 18330 18394 18395
= 18206 14402
= 18205 1
* 1747 1
* 18224 5
= 18400 1
+ 59 3140
+ 69 6914
= 18403 1
+ 64 3140
+ 4126 6914
= 18406 13100
refl 18405
law 18408
subst 18407 3140 7525 12920 18409
= 18403 12924
refl 18402
law 18412
subst 18411 59 64 4440 18413
subst 18404 18405 18381 18410 18414
spec 18304 1 18310
subst 18401 18402 18381 18415 18416
= 18205 64
refl 18375
law 18419
subst 18418 553 1747 18322 18420
subst 18398 18399 18381 18417 18421
refl 18376
law 18423
subst 18397 18375 18381 18422 18424
subst 18380 18382 18330 18396 18425
refl 18377
law 18427
subst 18379 18376 18330 18426 18428
+ 1 18206
= 18207 18430
+ 3078 18376
refl 18432
law 18433
subst 18431 3078 3070 3091 18434
subst 18215 18377 18331 18429 18435
subst 18215 18331 18218 18374 18436
subst 18215 18218 18219 18328 18437
subst 18209 113 17 18214 18438
subst 18199 553 127 18204 18439
mp 18195 18196 18440
intro 18441
mp 18192 1602 18442
intro 18443
gen 18444
mp 116 1602 18445
intro 18446
dne 18447
mp 18187 1602 18448
intro 18449
gen 18450
mp 131 1602 18451
intro 18452
dne 18453
intro 18454
intro 18455
gen 18456
gen 18457
gen 18458
gen 18459
mp 158 18182 18460
intro 18461
+ 1177 1
= 18463 133
imp 18464 89
all 18465
imp 18466 89
+ 4551 1
= 18468 1177
imp 18469 89
all 18470
imp 18471 89
+ 1177 8
= 18473 133
spec 18470 8 1602
+ 4551 18
= 18476 7305
+ 12273 1
= 18476 18478
= 18476 1
+ 112 446
+ 5 18481
+ 1 18482
+ 553 113
+ 12273 1632
= 1 18485
= 18485 1
+ 1747 7305
+ 18224 17558
= 18489 1
+ 1 18481
+ 5 18491
spec 32 18481 12708
+ 446 7305
+ 5 18494
+ 590 17558
+ 17 18496
= 18497 25
= 18496 1
+ 1 1177
+ 5 4551
= 18501 8
spec 3043 112 3044
refl 18500
law 18504
subst 18502 1177 18481 18503 18505
+ 597 8
+ 5 1679
= 18507 18508
all 18509
spec 34 446 1602
spec 18510 1 18511
spec 1798 112 18512
subst 18499 18500 18491 18506 18513
refl 18495
law 18515
subst 18498 18494 18491 18514 18516
+ 18224 1
+ 17 1030
= 18518 18519
spec 12382 446 12383
spec 18520 7305 18521
subst 18490 18495 18492 18517 18522
subst 18490 18492 18483 18493 18523
+ 1747 113
+ 18224 1632
= 18526 18518
refl 18525
law 18528
subst 18527 113 7305 17630 18529
+ 1 1632
= 18485 18531
refl 18484
law 18533
subst 18532 553 1747 18322 18534
subst 18487 18525 18488 18530 18535
subst 18487 18488 18483 18524 18536
subst 18486 18484 18483 18537 18534
+ 18481 13
+ 127 590
+ 18540 12432
= 18541 1
+ 1 1747
+ 112 18543
+ 5 18224
+ 127 18545
= 18546 1
+ 112 1747
+ 1 18548
+ 127 18224
+ 5 18550
= 18551 8
+ 127 25
= 18553 18134
spec 12847 5 12848
spec 18554 446 18555
refl 18549
law 18557
subst 18552 18548 18482 18556 18558
spec 12857 1747 12858
subst 18547 18549 18483 18559 18560
+ 446 13
+ 112 18562
+ 590 12432
+ 127 18564
= 18565 128
= 18564 1
+ 1 553
+ 5 12273
= 18569 8
refl 18568
law 18571
subst 18570 553 1747 18322 18572
spec 1798 5 18512
subst 18567 18568 18543 18573 18574
refl 18563
law 18576
subst 18566 18562 18543 18575 18577
+ 18540 1
+ 127 1030
= 18579 18580
+ 553 1
= 18582 12845
all 18583
spec 23 112 1602
spec 18584 446 18585
spec 18581 13 18586
subst 18542 18563 18544 18578 18587
subst 18542 18544 18483 18561 18588
+ 18481 8
+ 18540 18
= 18591 18579
refl 18590
law 18593
subst 18592 8 13 12650 18594
+ 1 18
= 18476 18596
refl 18473
law 18598
subst 18597 1177 18481 18503 18599
subst 18480 18590 18539 18595 18600
subst 18480 18539 18483 18589 18601
subst 18480 18483 18484 18538 18602
subst 18479 113 17 18214 18603
subst 18477 553 127 18204 18604
mp 18474 18475 18605
intro 18606
mp 18472 1602 18607
intro 18608
gen 18609
mp 116 1602 18610
intro 18611
dne 18612
mp 18467 1602 18613
intro 18614
gen 18615
mp 131 1602 18616
intro 18617
dne 18618
intro 18619
intro 18620
gen 18621
gen 18622
gen 18623
gen 18624
mp 145 18462 18625
intro 18626
= 12855 17
spec 17038 8 1602
+ 446 18
= 18630 1
= 18630 13
subst 1649 1632 112 1602 1728
refl 112
law 18634
subst 14204 112 1632 18633 18635
+ 1 17558
+ 1648 5
= 1 18638
= 18638 1
+ 10236 5
= 18641 1
+ 5 1740
spec 32 127 12708
+ 17 553
= 18645 25
refl 12856
law 18647
subst 18646 128 1740 1777 18648
+ 10236 1
+ 17 1650
= 18650 18651
spec 12382 127 12383
spec 18652 1 18653
subst 18642 12856 18643 18649 18654
subst 18642 18643 18637 18644 18655
= 18638 13
spec 1762 5 1763
refl 13149
law 18659
subst 18657 1632 17558 18658 18660
subst 18640 18156 18637 18656 18661
subst 18639 13149 18637 18662 18660
+ 127 13
+ 446 12432
= 18665 1
+ 5 1648
= 18667 8
refl 18531
law 18669
subst 18668 1632 17558 18658 18670
spec 1799 1 1800
spec 12846 5 18672
subst 18666 18531 18637 18671 18673
= 18630 1650
refl 12855
law 18676
subst 18675 8 13 12650 18677
subst 18631 18664 18637 18674 18678
subst 18631 18637 13149 18663 18679
subst 18632 1632 112 18636 18680
subst 18631 113 17 18214 18681
mp 18628 18629 18682
intro 18683
mp 17040 1602 18684
intro 18685
gen 18686
mp 116 1602 18687
intro 18688
dne 18689
mp 11955 1602 18690
intro 18691
gen 18692
mp 116 1602 18693
intro 18694
dne 18695
intro 18696
intro 18697
gen 18698
gen 18699
gen 18700
mp 126 18627 18701
intro 18702
= 1813 1
spec 106 0 1602
= 7312 1
subst 18706 5 1 1602 14959
mp 18704 18705 18707
intro 18708
intro 18709
gen 18710
gen 18711
mp 111 18703 18712
intro 18713
= 1730 193
spec 100 51 1602
= 1 6
subst 18717 193 313 1827 17955
subst 1810 313 193 18718 1807
mp 18715 18716 18719
intro 18720
gen 18721
mp 103 18714 18722
intro 18723
spec 95 1 1602
spec 3 1 1602
mp 3 18725 18726
intro 18727
gen 18728
mp 98 18724 18729
intro 18730
= 1811 1
spec 90 0 1602
mp 18732 18733 1817
intro 18734
gen 18735
mp 93 18731 18736
intro 18737
* 69 193
* 17 221
= 18739 18740
imp 84 18741
all 18742
* 59 0
* 5 7338
= 18744 18745
ind 84
* 69 0
= 18748 1
= 3334 70
= 1 3333
mul0 1
law 18752
refl 7338
law 18754
subst 18751 7338 0 18753 18755
subst 18750 0 7338 18756 3339
subst 4642 3333 18745 18757 3340
mul0 59
law 18759
subst 18749 0 18745 18758 18760
mp 18746 18747 18761
* 430 6
= 18763 1
+ 82 69
* 430 5
+ 18766 430
= 18767 1
+ 83 69
+ 15610 430
= 18770 1
+ 59 5
* 17 18772
+ 69 17
* 112 18774
= 18775 335
= 1 17533
mulS 5 1
law 18778
refl 221
law 18780
subst 18777 221 18772 18779 18781
refl 18773
law 18783
subst 18776 18772 221 18782 18784
= 1 18775
+ 69 1
* 112 18787
+ 15610 335
= 18788 18789
spec 13281 59 13282
spec 18790 5 18791
subst 18786 18773 18769 18792 18784
subst 18771 18773 18740 18785 18793
= 18767 14748
refl 18765
law 18796
subst 18795 82 83 1602 18797
subst 18768 18769 18740 18794 18798
mulS 69 1
law 18800
subst 18764 18765 18740 18799 18801
intro 18802
gen 18803
mp 18743 18762 18804
gen 18805
gen 18806
mp 87 18738 18807
intro 18808
+ 112 17
* 18810 5
= 18811 1
* 1 18
* 5 18810
= 18814 1
+ 4437 64
+ 4425 4126
= 18817 1
+ 70 64
+ 148 4126
+ 148 1
= 18820 18821
spec 66 1 1602
spec 65 5 18823
refl 18819
law 18825
subst 18822 64 59 18824 18826
= 18817 17606
spec 65 17 18823
refl 18816
law 18830
subst 18828 4437 70 18829 18831
subst 18818 18819 77 18827 18832
* 5 113
+ 4425 59
= 18834 18835
spec 73 17 12528
spec 18836 5 18837
subst 18815 18816 77 18833 18838
* 18810 1
* 1 18810
= 18840 18841
spec 66 18 1602
spec 18842 1 18843
subst 18812 18813 77 18839 18844
gen 18845
gen 18846
gen 18847
mp 81 18809 18848
intro 18849
* 17 17731
+ 69 220
= 18851 18852
imp 72 18853
all 18854
* 5 1811
+ 59 3333
= 18856 18857
ind 72
* 17 1813
= 18860 1
= 69 1
+ 59 0
+ 69 0
= 18864 18787
refl 18863
law 18866
subst 18865 0 3333 3340 18867
= 1 18864
add0 59
law 18870
subst 18869 18863 59 18871 18867
subst 18862 18863 18857 18868 18872
= 18860 70
refl 18856
law 18875
subst 18874 1811 1 1817 18876
subst 18861 59 18857 18873 18877
mp 18858 18859 18878
* 112 17750
= 18880 1
* 17 9
* 112 17748
= 18883 1
+ 68 17
* 112 18
+ 18886 112
= 18887 1
+ 71 17
+ 430 148
+ 18890 112
= 18891 1
+ 70 17
+ 69 18893
+ 148 112
+ 430 18895
+ 430 1
= 18896 18897
mulS 17 1
law 18899
subst 17455 220 18893 18900 1837
refl 18894
law 18902
subst 18898 18893 220 18901 18903
+ 18890 1
+ 430 18821
= 18905 18906
+ 7405 5
+ 18908 1
+ 7405 8
= 18909 18910
all 18911
spec 23 69 1602
spec 18912 70 18913
spec 18907 17 18914
subst 18892 18894 18852 18904 18915
= 18887 7305
refl 18885
law 18918
subst 18917 68 71 1602 18919
subst 18888 18889 18852 18916 18920
mulS 17 8
law 18922
subst 18884 18885 18852 18921 18923
= 18880 335
refl 18851
law 18926
subst 18925 17731 9 17753 18927
subst 18881 18882 18852 18924 18928
intro 18929
gen 18930
mp 18855 18879 18931
gen 18932
gen 18933
mp 75 18850 18934
intro 18935
= 221 16470
imp 65 18937
all 18938
= 7338 48
ind 65
= 3333 1
* 0 5
= 1 18943
spec 49 1 1602
refl 48
law 18946
subst 18944 48 0 18945 18947
subst 18942 0 48 18948 18753
mp 18940 18941 18949
= 17533 1
= 18774 1
+ 64 5
= 1 9410
spec 62 1 1602
spec 61 5 18955
refl 16470
law 18957
subst 18954 16470 18953 18956 18958
= 18774 42
refl 18772
law 18961
subst 18960 59 64 1602 18962
subst 18952 18953 16470 18959 18963
subst 18951 18772 16470 18964 18779
intro 18965
gen 18966
mp 18939 18950 18967
gen 18968
mp 67 18936 18969
intro 18970
* 6 193
+ 221 193
= 18972 18973
imp 61 18974
all 18975
+ 7338 0
= 16593 18977
ind 61
= 16597 1
+ 3333 0
= 1 18981
add0 7338
law 18983
refl 18977
law 18985
subst 18982 18977 7338 18984 18986
subst 4642 7338 18977 18987 18756
subst 18980 0 18977 18988 16601
mp 18978 18979 18989
* 168 6
= 18991 1
+ 278 168
= 18993 1
+ 60 6
+ 69 5
+ 18996 168
= 18997 1
+ 60 5
s 18999
+ 18996 17
s 19001
= 19002 1
+ 18772 1
s 19004
+ 18774 5
s 19006
= 19007 1
+ 18772 193
+ 18774 6
= 19010 1634
refl 19009
law 19012
subst 19011 18772 221 18782 19013
= 1 19010
addS 18772 1
law 19016
subst 19015 19009 19005 19017 19013
subst 19008 19009 18973 19014 19018
= 19002 193
+ 18996 1
+ 18787 5
= 19021 19022
+ 523 1
+ 18897 5
= 19024 19025
all 19026
spec 29 59 1602
spec 19027 1 19028
spec 19023 5 19029
refl 19000
law 19031
subst 19020 18999 19004 19030 19032
subst 19003 19005 18973 19019 19033
addS 60 5
law 19035
subst 18998 19000 18973 19034 19036
= 18993 1638
subst 19038 58 60 1602 16721
subst 18994 18995 18973 19037 19039
mulS 6 1
law 19041
subst 18992 16719 18973 19040 19042
intro 19043
gen 19044
mp 18976 18990 19045
gen 19046
mp 63 18971 19047
intro 19048
* 51 193
= 19050 193
imp 56 19051
all 19052
* 51 0
= 19054 0
ind 56
mul0 51
law 19057
mp 19055 19056 19058
* 51 6
= 19060 1
+ 55 51
+ 244 51
= 19063 1
+ 55 0
s 19065
+ 244 0
s 19067
= 19068 1
s 55
= 245 193
refl 19070
law 19072
subst 19071 55 1 1602 19073
= 19068 193
add0 55
law 19076
refl 19066
law 19078
subst 19075 19065 55 19077 19079
subst 19069 19070 193 19074 19080
addS 55 0
law 19082
subst 19064 19066 193 19081 19083
mulS 51 1
law 19085
subst 19061 19062 193 19084 19086
intro 19087
gen 19088
mp 19053 19059 19089
mp 57 19049 19090
intro 19091
= 12474 1
+ 7338 1
+ 3333 5
= 19095 1
= 19095 13
refl 19094
law 19098
subst 19097 7338 0 18753 19099
subst 19096 2 1 18726 19100
mulS 1 0
law 19102
subst 19093 19094 1 19101 19103
gen 19104
mp 54 19092 19105
intro 19106
* 0 193
= 19108 0
imp 49 19109
all 19110
* 0 0
= 19112 0
ind 49
mul0 0
law 19115
mp 19113 19114 19116
* 0 6
= 19118 1
+ 48 0
+ 18943 0
= 19121 1
add0 48
law 19123
subst 19122 48 0 1602 19124
mulS 0 1
law 19126
subst 19119 19120 0 19125 19127
intro 19128
gen 19129
mp 19111 19117 19130
mp 50 19107 19131
intro 19132
= 113 25
imp 19134 8028
= 128 8
imp 19136 17466
all 19137
spec 40 17 1602
spec 19138 5 19139
spec 19135 1 19140
= 135 1
= 18030 1
spec 14 5 1806
subst 19143 13 8 19144 1602
subst 19142 42 8 19145 18066
mp 36 19141 19146
intro 19147
gen 19148
gen 19149
gen 19150
mp 47 19133 19151
intro 19152
+ 17 193
= 19154 17731
imp 19155 37
imp 38 19156
all 19157
= 1813 1811
imp 19159 104
ind 38
subst 18706 1811 1 1817 1602
subst 7899 1813 1 19162 17989
intro 19163
mp 19160 19161 19164
= 18025 9
inj 25 8
law 19167
+ 112 6
= 19169 1
subst 19170 17731 9 17753 1602
= 1 19169
addS 17 1
law 19173
refl 19154
law 19175
subst 19172 19154 18025 19174 19176
subst 18028 19154 9 19171 19177
mp 19166 19168 19178
mp 36 1602 19179
intro 19180
intro 19181
gen 19182
mp 19158 19165 19183
gen 19184
gen 19185
mp 41 19153 19186
intro 19187
+ 112 18
= 19189 1
+ 18810 5
= 19191 1
+ 12432 1
+ 17 112
+ 19194 1
= 19195 13127
spec 12382 17 12383
spec 19196 1 19197
= 19191 13
spec 7306 5 7307
refl 19
law 19201
subst 19199 18 12432 19200 19202
subst 19192 19193 31 19198 19203
= 1 19191
+ 18810 1
= 19206 13126
spec 13151 5 13152
spec 19207 1 19208
subst 19205 19 20 19209 19202
subst 19190 19 31 19204 19210
gen 19211
gen 19212
gen 19213
mp 35 19188 19214
intro 19215
+ 17 13
+ 135 17
= 1 19218
spec 13151 1 13152
spec 12381 5 19220
refl 26
law 19222
subst 19219 26 19217 19221 19223
= 19189 113
refl 20
law 19226
subst 19225 8 13 12650 19227
subst 19190 19217 26 19224 19228
subst 19192 20 26 19229 19209
gen 19230
gen 19231
gen 19232
mp 30 19216 19233
intro 19234
+ 18 193
+ 17 17731
= 19236 19237
imp 21 19238
all 19239
+ 8 0
+ 5 1811
= 19241 19242
ind 21
+ 18 0
= 19245 1
= 18 25
= 1 1813
refl 1811
law 19249
subst 19248 1811 1 1817 19250
refl 8
law 19252
subst 19247 1 1811 19251 19253
add0 8
law 19255
subst 19246 8 19242 19254 19256
mp 19243 19244 19257
+ 18810 6
= 19259 1
s 19
s 19191
= 19262 1
s 20
s 19189
= 19265 1
+ 17 9
+ 112 17748
= 19268 113
refl 19267
law 19270
subst 19269 9 17731 17756 19271
= 1 19268
addS 17 8
law 19274
subst 19273 19267 19264 19275 19271
subst 19266 19267 19237 19272 19276
= 19262 193
refl 19261
law 19279
subst 19278 19 20 1602 19280
subst 19263 19264 19237 19277 19281
addS 18 1
law 19283
subst 19260 19261 19237 19282 19284
intro 19285
gen 19286
mp 19240 19258 19287
gen 19288
gen 19289
mp 24 19235 19290
intro 19291
= 17731 14930
imp 14 19293
all 19294
= 1811 2
ind 14
+ 0 5
= 1 19298
refl 2
law 19300
subst 19299 2 1 18726 19301
subst 18704 1 2 19302 1817
mp 19296 19297 19303
s 13
= 1 14933
spec 11 1 1602
spec 10 5 19307
subst 19306 14930 19305 19308 14980
= 17748 193
refl 9
law 19311
subst 19310 8 13 1602 19312
subst 17749 19305 14930 19309 19313
subst 17985 9 14930 19314 17753
intro 19315
gen 19316
mp 19295 19304 19317
gen 19318
mp 16 19292 19319
intro 19320
+ 6 193
s 17731
= 19322 19323
imp 10 19324
all 19325
+ 193 0
= 19327 1812
ind 10
+ 6 0
= 19330 1
subst 17933 1 1811 19251 17955
add0 193
law 19333
subst 19331 193 1812 19332 19334
mp 19328 19329 19335
+ 168 6
= 19337 1
s 7
s 14936
= 19340 1
s 9
s 17748
= 19343 193
refl 19342
law 19345
subst 19344 9 17731 17756 19346
= 19340 193
refl 19339
law 19349
subst 19348 7 9 1602 19350
subst 19341 19342 19323 19347 19351
addS 6 1
law 19353
subst 19338 19339 19323 19352 19354
intro 19355
gen 19356
mp 19326 19336 19357
gen 19358
mp 12 19321 19359
intro 19360
+ 0 193
= 19362 193
imp 3 19363
all 19364
+ 0 0
= 19366 0
ind 3
add0 0
law 19369
mp 19367 19368 19370
+ 0 6
= 19372 1
s 2
s 19298
= 19375 193
refl 19374
law 19377
subst 19376 2 1 1602 19378
addS 0 1
law 19380
subst 19373 19374 193 19379 19381
intro 19382
gen 19383
mp 19365 19371 19384
mp 4 19361 19385"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = (n0 + (Nat.succ 0))) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((n1 + n4) = (n0 + (Nat.succ 0)))) → ((((∀ n5 : Nat, ((((n0 + (Nat.succ 0)) + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((n2 * (n0 + (Nat.succ 0))) = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n2 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = (n0 + (Nat.succ 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (n0 + (Nat.succ 0)))) → ((n1 + n4) = (n0 + (Nat.succ 0)))) ∧ ((∃ n5 : Nat, (((n0 + (Nat.succ 0)) + n5) = n1)) → (n4 = 0))) → ((n2 * (n0 + (Nat.succ 0))) = (n3 * n4)))))))))) :=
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
