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
v n3
s 9
+ 10 1
= 11 3
imp 12 5
all 13
imp 14 5
z
= 1 16
imp 15 17
+ 3 1
= 19 9
imp 20 5
all 21
imp 22 5
v n5
+ 24 9
v n6
= 25 26
s 16
s 28
+ 29 1
* 28 0
s 31
= 30 32
imp 33 5
all 34
imp 35 5
* 1 32
+ 37 28
= 3 38
imp 39 5
all 40
imp 41 5
imp 42 5
imp 36 43
imp 44 5
s 3
+ 46 1
v n11
= 47 48
imp 49 5
all 50
imp 51 5
s 0
+ 53 1
* 46 9
s 55
= 54 56
imp 57 5
all 58
imp 59 5
v n4
* 1 56
+ 62 0
= 61 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 60 68
imp 69 5
* 46 0
s 71
+ 72 1
s 46
* 74 9
s 75
= 73 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 71
= 61 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
imp 70 89
imp 52 90
all 91
all 92
s 24
+ 94 1
v n9
s 96
* 97 0
s 98
= 95 99
imp 100 5
all 101
imp 102 5
* 1 99
+ 104 24
= 3 105
imp 106 5
all 107
imp 108 5
imp 109 5
imp 103 110
imp 111 5
imp 112 5
imp 93 113
imp 114 5
imp 115 5
imp 45 116
imp 117 5
imp 118 5
all 119
imp 120 5
imp 121 5
all 122
imp 123 5
v n10
= 47 125
imp 126 5
all 127
imp 128 5
imp 129 90
all 130
all 131
s 61
+ 133 1
v n8
s 135
* 136 0
s 137
= 134 138
imp 139 5
all 140
imp 141 5
* 1 138
+ 143 61
= 3 144
imp 145 5
all 146
imp 147 5
imp 148 5
imp 142 149
imp 150 5
imp 151 5
imp 132 152
imp 153 5
imp 154 5
imp 45 155
imp 156 5
imp 157 5
all 158
imp 159 5
imp 160 5
all 161
imp 162 5
= 47 135
imp 164 5
all 165
imp 166 5
imp 167 90
all 168
all 169
s 26
* 171 0
s 172
= 11 173
imp 174 5
all 175
imp 176 5
* 1 173
+ 178 9
= 3 179
imp 180 5
all 181
imp 182 5
imp 183 5
imp 177 184
imp 185 5
imp 186 5
imp 170 187
imp 188 5
imp 189 5
imp 45 190
imp 191 5
imp 192 5
all 193
imp 194 5
imp 195 5
all 196
imp 197 5
* 0 1
* 199 61
= 200 3
imp 201 5
imp 198 202
imp 203 5
imp 204 5
imp 163 205
imp 206 5
imp 207 5
imp 124 208
imp 209 5
imp 210 5
imp 27 211
imp 212 5
imp 213 5
all 214
imp 215 5
imp 216 5
all 217
imp 218 5
imp 219 5
all 220
imp 221 5
imp 222 5
all 223
imp 224 5
imp 23 225
imp 226 5
imp 18 227
imp 228 5
imp 229 17
all 230
imp 231 5
imp 8 232
all 233
all 234"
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
imp 1756 469
imp 598 2043
all 2044
all 2045
all 2046
= 336 17
imp 2048 89
all 2049
imp 2050 89
imp 2051 191
= 25 127
imp 2053 89
all 2054
imp 2055 89
= 1033 337
imp 1796 1735
imp 2058 89
imp 2059 89
imp 2057 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
all 2066
imp 2067 89
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2056 2074
imp 2075 89
imp 2052 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
hyp
spec 2041 5 2082
spec 2081 1 2083
= 0 1
imp 2085 89
imp 469 2086
spec 189 0 2082
spec 2087 1 2088
imp 1869 469
imp 1770 2090
= 25 234
imp 2092 89
all 2093
imp 2094 89
= 297 17
imp 2096 89
all 2097
imp 2098 89
imp 2099 191
= 1033 298
imp 1503 1735
imp 2102 89
imp 2103 89
imp 2101 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2095 2118
imp 2119 89
imp 2100 2120
imp 2121 89
imp 2122 469
imp 2095 2123
all 2124
spec 2046 17 2082
spec 2125 5 2126
spec 2091 1 2127
mp 598 2128 2082
mp 1756 2129 2082
mp 469 2089 2130
= 1 5
imp 1869 191
spec 2133 1 2082
mp 1756 2134 2082
refl 1
law 2136
subst 2132 1 0 2135 2137
mp 2085 2131 2138
mp 89 2082 2139
intro 2140
gen 2141
mp 2039 2084 2142
intro 2143
dne 2144
intro 2145
intro 2146
gen 2147
gen 2148
intro 2149
= 374 340
imp 2151 89
all 2152
imp 2153 89
+ 345 112
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2154 2160
imp 2161 89
imp 2162 89
imp 334 2163
imp 2164 89
imp 2165 89
imp 252 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
spec 1031 112 2082
imp 403 89
all 2178
spec 1031 17 2082
= 456 234
imp 2181 89
all 2182
imp 2183 89
= 0 127
imp 2185 89
= 2 234
imp 2187 89
all 2188
imp 2189 89
imp 2086 469
imp 97 2191
spec 210 0 2082
spec 2192 127 2193
spec 97 127 2082
mp 2190 2194 2195
= 17 0
= 0 17
spec 2087 17 2088
= 374 1513
imp 2200 89
all 2201
imp 2202 89
+ 1518 112
= 17 2204
imp 2205 89
all 2206
imp 2207 89
imp 2208 89
imp 2203 2209
imp 2210 89
imp 2211 89
imp 1510 2212
imp 2213 89
imp 2214 89
imp 252 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2220 89
all 2221
imp 2222 89
imp 2223 469
spec 1726 375 2082
spec 2224 17 2225
mp 1070 2226 2082
mp 716 2199 2227
= 1 112
refl 17
law 2230
subst 2229 17 0 2082 2231
mp 2198 2228 2232
intro 2233
= 112 1
= 82 0
= 1 234
refl 127
law 2238
subst 2237 127 0 2082 2239
* 69 0
= 2241 1
* 64 0
mul0 64
law 2244
* 1 0
= 2241 2246
* 1 17
= 70 2248
spec 66 5 2082
spec 2249 1 2250
refl 404
law 2252
subst 2247 59 64 2251 2253
subst 2242 2243 0 2245 2254
subst 2236 0 127 2240 2255
* 69 234
= 1 2257
+ 299 1
= 2259 337
imp 2260 89
all 2261
imp 2262 89
= 234 0
imp 2263 2264
+ 337 1
= 2266 298
imp 2267 89
all 2268
imp 2269 89
+ 253 112
= 2271 1035
v n16
= 169 2273
imp 2274 89
all 2275
imp 2276 89
imp 2277 292
all 2278
all 2279
s 1148
* 2281 5
s 2282
= 297 2283
imp 2284 89
all 2285
imp 2286 89
* 1 2283
+ 2288 234
= 17 2289
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
imp 2287 2294
imp 2295 89
imp 2296 89
imp 2280 2297
imp 2298 89
imp 2299 89
imp 252 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
= 336 1122
imp 2309 89
all 2310
imp 2311 89
+ 1127 127
= 17 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 1118 2321
imp 2322 89
imp 2323 89
imp 252 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
* 59 327
= 2333 17
imp 2334 89
imp 403 2335
imp 2336 89
imp 2337 89
imp 2332 2338
imp 2339 89
imp 2340 89
imp 2308 2341
imp 2342 89
imp 2343 89
imp 2272 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2270 2358
imp 2359 89
imp 2265 2360
imp 2361 89
+ 375 127
= 2363 337
+ 376 1
= 2365 1513
imp 2366 89
all 2367
imp 2368 89
+ 1518 375
= 17 2370
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 2369 2375
imp 2376 89
imp 2377 89
imp 1510 2378
imp 2379 89
imp 2380 89
imp 252 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
* 70 234
= 2390 112
imp 2174 2391
imp 1070 2392
imp 2389 2393
imp 2364 2394
imp 2362 2395
+ 1043 1
= 2397 298
imp 2398 89
all 2399
imp 2400 89
= 375 0
imp 2401 2402
+ 298 1
= 2404 327
imp 2405 89
all 2406
imp 2407 89
+ 1035 112
= 2409 1156
v n17
= 169 2411
imp 2412 89
all 2413
imp 2414 89
imp 2415 292
all 2416
all 2417
s 1111
* 2419 5
s 2420
= 297 2421
imp 2422 89
all 2423
imp 2424 89
* 1 2421
+ 2426 234
= 17 2427
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
imp 2425 2432
imp 2433 89
imp 2434 89
imp 2418 2435
imp 2436 89
imp 2437 89
imp 252 2438
imp 2439 89
imp 2440 89
all 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
= 336 2283
imp 2447 89
all 2448
imp 2449 89
+ 2288 127
= 17 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
imp 2450 2456
imp 2457 89
imp 2458 89
imp 2280 2459
imp 2460 89
imp 2461 89
imp 252 2462
imp 2463 89
imp 2464 89
all 2465
imp 2466 89
imp 2467 89
all 2468
imp 2469 89
* 59 253
= 2471 17
imp 2472 89
imp 403 2473
imp 2474 89
imp 2475 89
imp 2470 2476
imp 2477 89
imp 2478 89
imp 2446 2479
imp 2480 89
imp 2481 89
imp 2410 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2408 2496
imp 2497 89
imp 2403 2498
imp 2499 89
+ 337 234
= 2501 298
= 1097 1478
imp 2503 89
all 2504
imp 2505 89
+ 1483 337
= 17 2507
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
imp 2506 2512
imp 2513 89
imp 2514 89
imp 1475 2515
imp 2516 89
imp 2517 89
imp 252 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
= 374 301
imp 2527 89
all 2528
imp 2529 89
+ 306 112
= 17 2531
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
imp 2530 2536
imp 2537 89
imp 2538 89
imp 295 2539
imp 2540 89
imp 2541 89
imp 252 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
* 59 375
= 2551 127
imp 2550 2552
imp 1538 2553
imp 2526 2554
imp 2502 2555
imp 2500 2556
all 2557
+ 1511 1
= 2559 327
imp 2560 89
all 2561
imp 2562 89
= 337 0
imp 2563 2564
+ 327 1
= 2566 253
imp 2567 89
all 2568
imp 2569 89
+ 1156 112
= 2571 1119
v n18
= 169 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 292
all 2578
all 2579
s 2273
* 2581 5
s 2582
= 297 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 234
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 252 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 336 2421
imp 2609 89
all 2610
imp 2611 89
+ 2426 127
= 17 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
imp 2612 2618
imp 2619 89
imp 2620 89
imp 2418 2621
imp 2622 89
imp 2623 89
imp 252 2624
imp 2625 89
imp 2626 89
all 2627
imp 2628 89
imp 2629 89
all 2630
imp 2631 89
* 59 1035
= 2633 17
imp 2634 89
imp 403 2635
imp 2636 89
imp 2637 89
imp 2632 2638
imp 2639 89
imp 2640 89
imp 2608 2641
imp 2642 89
imp 2643 89
imp 2572 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2570 2658
imp 2659 89
imp 2565 2660
imp 2661 89
+ 298 375
= 2663 327
= 297 1159
imp 2665 89
all 2666
imp 2667 89
+ 1164 234
= 17 2669
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
imp 2668 2674
imp 2675 89
imp 2676 89
imp 1155 2677
imp 2678 89
imp 2679 89
imp 252 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
= 336 1478
imp 2689 89
all 2690
imp 2691 89
+ 1483 127
= 17 2693
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
imp 2692 2698
imp 2699 89
imp 2700 89
imp 1475 2701
imp 2702 89
imp 2703 89
imp 252 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
= 374 1045
imp 2713 89
all 2714
imp 2715 89
+ 1050 112
= 17 2717
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
imp 2716 2722
imp 2723 89
imp 2724 89
imp 1042 2725
imp 2726 89
imp 2727 89
imp 252 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
* 59 337
= 2737 17
imp 2736 2738
imp 2712 2739
imp 2688 2740
imp 2664 2741
imp 2662 2742
all 2743
all 2744
+ 1476 1
= 2746 253
imp 2747 89
all 2748
imp 2749 89
= 298 0
imp 2750 2751
+ 253 1
= 2753 1035
imp 2754 89
all 2755
imp 2756 89
+ 1119 112
= 2758 1148
v n19
= 169 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 292
all 2765
all 2766
s 2411
* 2768 5
s 2769
= 297 2770
imp 2771 89
all 2772
imp 2773 89
* 1 2770
+ 2775 234
= 17 2776
imp 2777 89
all 2778
imp 2779 89
imp 2780 89
imp 2774 2781
imp 2782 89
imp 2783 89
imp 2767 2784
imp 2785 89
imp 2786 89
imp 252 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
= 336 2583
imp 2796 89
all 2797
imp 2798 89
+ 2588 127
= 17 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 89
imp 2799 2805
imp 2806 89
imp 2807 89
imp 2580 2808
imp 2809 89
imp 2810 89
imp 252 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
* 59 1156
= 2820 17
imp 2821 89
imp 403 2822
imp 2823 89
imp 2824 89
imp 2819 2825
imp 2826 89
imp 2827 89
imp 2795 2828
imp 2829 89
imp 2830 89
imp 2759 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 89
all 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2757 2845
imp 2846 89
imp 2752 2847
imp 2848 89
imp 403 1186
imp 1184 2850
imp 1147 2851
imp 1110 2852
imp 2849 2853
all 2854
all 2855
all 2856
+ 1157 1
= 2858 1035
imp 2859 89
all 2860
imp 2861 89
imp 2862 1102
+ 1035 1
= 2864 1156
imp 2865 89
all 2866
imp 2867 89
+ 1148 112
= 2869 1111
v n20
= 169 2871
imp 2872 89
all 2873
imp 2874 89
imp 2875 292
all 2876
all 2877
s 2573
* 2879 5
s 2880
= 297 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 234
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
imp 2894 89
imp 2878 2895
imp 2896 89
imp 2897 89
imp 252 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
= 336 2770
imp 2907 89
all 2908
imp 2909 89
+ 2775 127
= 17 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 89
imp 2910 2916
imp 2917 89
imp 2918 89
imp 2767 2919
imp 2920 89
imp 2921 89
imp 252 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
all 2928
imp 2929 89
imp 2930 1190
imp 2931 89
imp 2932 89
imp 2906 2933
imp 2934 89
imp 2935 89
imp 2870 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
all 2942
imp 2943 89
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2868 2950
imp 2951 89
imp 2863 2952
imp 2953 89
imp 2332 1443
imp 2308 2955
imp 2272 2956
imp 2954 2957
all 2958
all 2959
all 2960
all 2961
+ 1120 1
= 2963 375
imp 2964 89
all 2965
imp 2966 89
imp 2967 1102
= 1104 1119
imp 2969 89
all 2970
imp 2971 89
= 1109 2273
v n21
= 169 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 292
all 2979
all 2980
s 2760
* 2982 5
s 2983
= 297 2984
imp 2985 89
all 2986
imp 2987 89
* 1 2984
+ 2989 234
= 17 2990
imp 2991 89
all 2992
imp 2993 89
imp 2994 89
imp 2988 2995
imp 2996 89
imp 2997 89
imp 2981 2998
imp 2999 89
imp 3000 89
imp 252 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 1193
imp 3010 89
imp 3011 89
imp 2973 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
all 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 2972 3026
imp 3027 89
imp 2968 3028
imp 3029 89
= 1033 1156
imp 2446 1444
imp 3031 3032
imp 3030 3033
all 3034
all 3035
all 3036
all 3037
all 3038
spec 1453 375 2082
spec 3039 234 3040
spec 2962 127 3041
spec 2857 112 3042
spec 2745 17 3043
spec 2558 5 3044
spec 2396 1 3045
mp 1214 3046 2082
mp 1034 3047 2082
mp 1070 3048 2082
mp 1094 3049 2082
mp 403 3050 2082
refl 1095
law 3052
subst 2258 1095 17 3051 3053
subst 2235 1095 0 2256 3054
mp 2197 2234 3055
intro 3056
refl 0
law 3058
subst 191 0 127 2082 3059
mp 1102 3057 3060
intro 3061
mp 2186 2196 3062
mp 2184 2082 3063
intro 3064
gen 3065
mp 2179 2180 3066
intro 3067
dne 3068
mp 583 2082 3069
intro 3070
gen 3071
mp 2176 2177 3072
intro 3073
dne 3074
mp 716 2082 3075
intro 3076
gen 3077
mp 2176 2177 3078
intro 3079
dne 3080
mp 465 2082 3081
intro 3082
gen 3083
mp 597 2082 3084
intro 3085
dne 3086
intro 3087
intro 3088
gen 3089
gen 3090
gen 3091
mp 2047 2150 3092
intro 3093
s 373
+ 3095 1
= 3096 17
imp 3097 89
all 3098
imp 3099 89
imp 3100 191
= 25 373
imp 3102 89
all 3103
imp 3104 89
= 1033 376
= 297 1923
imp 3107 89
all 3108
imp 3109 89
+ 1928 234
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 1920 3119
imp 3120 89
imp 3121 89
imp 252 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 1735
imp 3131 89
imp 3132 89
imp 3106 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3105 3147
imp 3148 89
imp 3101 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
all 3154
imp 2041 3155
all 3156
imp 465 191
= 25 0
imp 3159 89
all 3160
imp 3161 89
= 1033 0
= 297 239
imp 3164 89
all 3165
imp 3166 89
+ 244 234
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
imp 443 3176
imp 3177 89
imp 3178 89
imp 252 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 1735
imp 3188 89
imp 3189 89
imp 3163 3190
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
imp 3162 3204
imp 3205 89
imp 3158 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
all 3211
ind 2041
imp 469 231
imp 216 89
all 3215
imp 3216 89
= 233 0
imp 3187 412
imp 3219 89
imp 3220 89
imp 3218 3221
imp 3222 89
imp 3223 89
all 3224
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
imp 3217 3235
imp 3236 89
imp 3214 3237
imp 3238 89
spec 3209 0 2082
imp 469 3239
spec 435 0 2082
spec 3241 1 3242
spec 2192 1 2193
spec 97 1 2082
mp 97 3244 3245
subst 191 0 1 2082 3059
mp 191 2082 3247
intro 3248
mp 2086 3246 3249
mp 469 3243 3250
mp 3239 3240 3251
intro 3252
mp 3211 2082 3253
intro 3254
imp 469 1231
imp 3187 1880
imp 3257 89
imp 3258 89
imp 3218 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3217 3273
imp 3274 89
imp 3256 3275
imp 3276 89
spec 3209 51 2082
subst 2132 1 0 2082 2137
spec 1312 0 2082
subst 3277 0 1 3279 3280
mp 3277 3278 3281
intro 3282
mp 3211 2082 3283
intro 3284
mp 192 3255 3285
intro 3286
dne 3287
gen 3288
mp 3212 3213 3289
spec 198 1 2082
mp 192 3291 2082
= 1973 112
imp 3293 89
all 3294
imp 3295 89
imp 3296 191
= 113 335
imp 3298 89
all 3299
imp 3300 89
= 1771 338
imp 2007 1848
imp 3303 89
imp 3304 89
imp 3302 3305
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
imp 3316 89
all 3317
imp 3318 89
imp 3301 3319
imp 3320 89
imp 3297 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 2122 89
all 3327
imp 3328 89
spec 3329 1 2082
= 1644 127
imp 3331 89
all 3332
imp 3333 89
imp 3334 191
= 128 296
imp 3336 89
all 3337
imp 3338 89
= 1467 299
imp 1538 1618
imp 3341 89
imp 3342 89
imp 1685 3343
imp 3344 89
imp 3345 89
imp 3340 3346
imp 3347 89
imp 3348 89
all 3349
imp 3350 89
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3339 3360
imp 3361 89
imp 3335 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
= 297 373
imp 3368 89
all 3369
imp 3370 89
imp 3371 191
= 374 234
imp 3373 89
all 3374
imp 3375 89
= 1912 298
imp 1503 1951
imp 3378 89
imp 3379 89
imp 3377 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3376 3394
imp 3395 89
imp 3372 3396
imp 3397 89
imp 3398 89
all 3399
= 2365 17
imp 3401 89
all 3402
imp 3403 89
imp 3404 191
= 25 375
imp 3406 89
all 3407
imp 3408 89
= 1033 327
imp 2688 1735
imp 3411 89
imp 3412 89
imp 3410 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3409 3427
imp 3428 89
imp 3405 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
spec 3434 6 2082
s 376
+ 3436 1
= 3437 234
imp 3438 89
all 3439
imp 3440 89
imp 3441 191
+ 234 1
= 3443 376
imp 3444 89
all 3445
imp 3446 89
+ 298 112
= 3448 1043
= 169 2281
imp 3450 89
all 3451
imp 3452 89
imp 3453 292
all 3454
all 3455
s 1157
* 3457 5
s 3458
= 297 3459
imp 3460 89
all 3461
imp 3462 89
* 1 3459
+ 3464 234
= 17 3465
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
imp 3463 3470
imp 3471 89
imp 3472 89
imp 3456 3473
imp 3474 89
imp 3475 89
imp 252 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 2712 1618
imp 3485 89
imp 3486 89
imp 3484 3487
imp 3488 89
imp 3489 89
imp 3449 3490
imp 3491 89
imp 3492 89
all 3493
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
imp 3447 3504
imp 3505 89
imp 3442 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3334 216
imp 1538 1692
imp 3513 89
imp 3514 89
imp 1685 3515
imp 3516 89
imp 3517 89
imp 3340 3518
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
imp 3529 89
all 3530
imp 3531 89
imp 3339 3532
imp 3533 89
imp 3512 3534
imp 3535 89
spec 3509 8 2082
= 3437 5
imp 3538 89
all 3539
imp 3540 89
= 18 0
imp 3541 3542
= 8 376
imp 3544 89
all 3545
imp 3546 89
= 233 1043
+ 375 234
* 59 3549
= 3550 17
imp 3551 89
imp 403 3552
imp 3553 89
imp 3554 89
imp 365 3555
imp 3556 89
imp 3557 89
imp 3484 3558
imp 3559 89
imp 3560 89
imp 3548 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3547 3575
imp 3576 89
imp 3543 3577
imp 3578 89
= 1 127
refl 112
law 3581
subst 3580 112 168 2082 3582
= 297 112
imp 3584 89
all 3585
imp 3586 89
imp 3587 1461
= 113 234
imp 3589 89
all 3590
imp 3591 89
= 1771 298
imp 1503 1823
imp 3594 89
imp 3595 89
imp 3593 3596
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
imp 3592 3610
imp 3611 89
imp 3588 3612
imp 3613 89
= 2365 127
imp 3615 89
all 3616
imp 3617 89
imp 3618 2197
= 128 375
imp 3620 89
all 3621
imp 3622 89
= 1467 327
= 2551 17
imp 3625 89
imp 403 3626
imp 3627 89
imp 3628 89
imp 1538 3629
imp 3630 89
imp 3631 89
imp 2688 3632
imp 3633 89
imp 3634 89
imp 3624 3635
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
imp 3646 89
all 3647
imp 3648 89
imp 3623 3649
imp 3650 89
imp 3619 3651
imp 3652 89
= 2365 335
imp 3654 89
all 3655
imp 3656 89
imp 3657 191
= 336 375
imp 3659 89
all 3660
imp 3661 89
= 1578 327
imp 2688 1621
imp 3664 89
imp 3665 89
imp 3663 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3662 3680
imp 3681 89
imp 3658 3682
imp 3683 89
= 3437 335
imp 3685 89
all 3686
imp 3687 89
imp 3688 3159
= 336 376
imp 3690 89
all 3691
imp 3692 89
= 1578 1043
* 59 2363
= 3695 17
imp 3696 89
imp 403 3697
imp 3698 89
imp 3699 89
imp 1614 3700
imp 3701 89
imp 3702 89
imp 3484 3703
imp 3704 89
imp 3705 89
imp 3694 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3693 3720
imp 3721 89
imp 3689 3722
imp 3723 89
imp 3684 3724
imp 3653 3725
= 1097 234
imp 3727 89
all 3728
imp 3729 89
imp 3730 1461
= 3443 337
imp 3732 89
all 3733
imp 3734 89
= 3448 253
imp 2712 1544
imp 3737 89
imp 3738 89
imp 1147 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3735 3756
imp 3757 89
imp 3731 3758
imp 3759 89
= 1097 296
imp 3761 89
all 3762
imp 3763 89
imp 3764 191
= 297 337
imp 3766 89
all 3767
imp 3768 89
+ 299 112
= 3770 253
= 336 1660
imp 3772 89
all 3773
imp 3774 89
+ 1665 127
= 17 3776
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
imp 3775 3781
imp 3782 89
imp 3783 89
imp 1657 3784
imp 3785 89
imp 3786 89
imp 252 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 1618
imp 3796 89
imp 3797 89
imp 1147 3798
imp 3799 89
imp 3800 89
imp 3771 3801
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
imp 3812 89
all 3813
imp 3814 89
imp 3769 3815
imp 3816 89
imp 3765 3817
imp 3818 89
s 338
+ 3820 1
= 3821 296
imp 3822 89
all 3823
imp 3824 89
imp 3825 216
= 297 338
imp 3827 89
all 3828
imp 3829 89
= 3770 1511
= 169 2419
imp 3832 89
all 3833
imp 3834 89
imp 3835 292
all 3836
all 3837
s 1120
* 3839 5
s 3840
= 297 3841
imp 3842 89
all 3843
imp 3844 89
* 1 3841
+ 3846 234
= 17 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
imp 3845 3852
imp 3853 89
imp 3854 89
imp 3838 3855
imp 3856 89
imp 3857 89
imp 252 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3795 1692
imp 3867 89
imp 3868 89
imp 3866 3869
imp 3870 89
imp 3871 89
imp 3831 3872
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
imp 3883 89
all 3884
imp 3885 89
imp 3830 3886
imp 3887 89
imp 3826 3888
imp 3889 89
imp 3819 3890
imp 3760 3891
all 3892
= 2259 112
imp 3894 89
all 3895
imp 3896 89
imp 3897 1461
= 113 298
imp 3899 89
all 3900
imp 3901 89
= 1771 1035
imp 2308 1823
imp 3904 89
imp 3905 89
imp 3903 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3902 3920
imp 3921 89
imp 3898 3922
imp 3923 89
= 2259 373
imp 3925 89
all 3926
imp 3927 89
imp 3928 191
= 374 298
imp 3930 89
all 3931
imp 3932 89
= 1912 1035
imp 2308 1951
imp 3935 89
imp 3936 89
imp 3934 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3933 3951
imp 3952 89
imp 3929 3953
imp 3954 89
s 299
+ 3956 1
= 3957 373
imp 3958 89
all 3959
imp 3960 89
imp 3961 216
= 374 299
imp 3963 89
all 3964
imp 3965 89
= 1912 1476
= 169 2581
imp 3968 89
all 3969
imp 3970 89
imp 3971 292
all 3972
all 3973
s 2281
* 3975 5
s 3976
= 297 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 234
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3974 3991
imp 3992 89
imp 3993 89
imp 252 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 4002 2010
imp 4003 89
imp 4004 89
imp 3967 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 3966 4019
imp 4020 89
imp 3962 4021
imp 4022 89
imp 3955 4023
imp 3924 4024
all 4025
all 4026
spec 2036 127 2082
spec 4027 17 4028
spec 3893 5 4029
spec 3726 1 4030
mp 3614 4031 2082
mp 3398 4032 2082
subst 3579 168 112 3583 4033
mp 3536 3537 4034
intro 4035
mp 3511 2082 4036
intro 4037
gen 4038
mp 3400 3435 4039
intro 4040
dne 4041
mp 3367 2082 4042
intro 4043
gen 4044
mp 2080 3330 4045
intro 4046
dne 4047
mp 3326 2082 4048
intro 4049
gen 4050
mp 196 3292 4051
intro 4052
dne 4053
mp 3154 2082 4054
intro 4055
+ 276 1
= 4057 5
imp 4058 89
all 4059
imp 4060 89
imp 4061 1231
= 8 168
imp 4063 89
all 4064
imp 4065 89
= 233 296
= 169 1511
imp 4068 89
all 4069
imp 4070 89
imp 4071 292
all 4072
all 4073
* 3956 5
s 4075
= 297 4076
imp 4077 89
all 4078
imp 4079 89
* 1 4076
+ 4081 234
= 17 4082
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
imp 4080 4087
imp 4088 89
imp 4089 89
imp 4074 4090
imp 4091 89
imp 4092 89
imp 252 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 1880
imp 4102 89
imp 4103 89
imp 4067 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4066 4118
imp 4119 89
imp 4062 4120
imp 4121 89
spec 3152 51 2082
= 3096 5
imp 4124 89
all 4125
imp 4126 89
imp 4127 1231
= 8 373
imp 4129 89
all 4130
imp 4131 89
= 233 376
imp 3130 1880
imp 4134 89
imp 4135 89
imp 4133 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4132 4150
imp 4151 89
imp 4128 4152
imp 4153 89
spec 1312 6 2082
subst 4154 0 1 3279 4155
mp 4122 4123 4156
intro 4157
mp 3154 2082 4158
intro 4159
mp 192 4056 4160
intro 4161
dne 4162
gen 4163
intro 4164
gen 4165
mp 3157 3290 4166
mp 2042 3094 4167
intro 4168
imp 1765 89
= 112 17
imp 4171 89
= 17 112
imp 4173 89
imp 2235 89
= 336 5
imp 4176 89
all 4177
imp 4178 89
imp 4175 4179
imp 853 4180
spec 210 17 2082
spec 4181 112 4182
= 297 5
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
= 8 234
imp 4189 89
all 4190
imp 4191 89
imp 4188 4192
spec 1316 112 2082
spec 4193 17 4194
mp 4170 4195 2082
mp 1770 4183 4196
subst 2229 17 112 2082 2231
mp 4171 2082 4198
intro 4199
mp 4174 4197 4200
imp 1648 3542
imp 1614 3555
imp 4203 89
imp 4204 89
imp 1685 4205
imp 4206 89
imp 4207 89
imp 1650 4208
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
imp 785 4222
imp 4223 89
imp 4202 4224
imp 4225 89
imp 1572 1461
imp 1614 1544
imp 4228 89
imp 4229 89
imp 1503 4230
imp 4231 89
imp 4232 89
imp 1579 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 1577 4247
imp 4248 89
imp 4227 4249
imp 4250 89
imp 1460 2197
imp 1503 3632
imp 4253 89
imp 4254 89
imp 1468 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
all 4264
imp 4265 89
imp 4266 89
all 4267
imp 4268 89
imp 1466 4269
imp 4270 89
imp 4252 4271
imp 4272 89
+ 335 5
= 4274 234
= 2365 234
imp 4276 89
all 4277
imp 4278 89
= 112 0
imp 4279 4280
= 3443 375
imp 4282 89
all 4283
imp 4284 89
= 3448 327
imp 2738 89
imp 403 4287
imp 4288 89
imp 4289 89
imp 2712 4290
imp 4291 89
imp 4292 89
imp 2688 4293
imp 4294 89
imp 4295 89
imp 4286 4296
imp 4297 89
imp 4298 89
all 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4285 4310
imp 4311 89
imp 4281 4312
imp 4313 89
= 2365 296
imp 4315 89
all 4316
imp 4317 89
imp 4318 191
= 297 375
imp 4320 89
all 4321
imp 4322 89
= 3770 327
imp 2688 3798
imp 4325 89
imp 4326 89
imp 4324 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4323 4341
imp 4342 89
imp 4319 4343
imp 4344 89
= 3437 296
imp 4346 89
all 4347
imp 4348 89
= 113 0
imp 4349 4350
= 297 376
imp 4352 89
all 4353
imp 4354 89
= 3770 1043
+ 337 127
* 59 4357
= 4358 17
imp 4359 89
imp 403 4360
imp 4361 89
imp 4362 89
imp 3795 4363
imp 4364 89
imp 4365 89
imp 3484 4366
imp 4367 89
imp 4368 89
imp 4356 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
all 4381
imp 4382 89
imp 4355 4383
imp 4384 89
imp 4351 4385
imp 4386 89
imp 4345 4387
imp 4314 4388
imp 4275 4389
+ 296 17
= 4391 375
imp 1101 1461
imp 1184 1544
imp 4394 89
imp 4395 89
imp 1147 4396
imp 4397 89
imp 4398 89
imp 1110 4399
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
imp 4410 89
all 4411
imp 4412 89
imp 1108 4413
imp 4414 89
imp 4393 4415
imp 4416 89
= 1097 376
imp 4418 89
all 4419
imp 4420 89
imp 4421 191
= 2365 337
imp 4423 89
all 4424
imp 4425 89
+ 1043 112
= 4427 253
= 336 3459
imp 4429 89
all 4430
imp 4431 89
+ 3464 127
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 3456 4441
imp 4442 89
imp 4443 89
imp 252 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
imp 4452 1618
imp 4453 89
imp 4454 89
imp 1147 4455
imp 4456 89
imp 4457 89
imp 4428 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
all 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4426 4472
imp 4473 89
imp 4422 4474
imp 4475 89
= 3821 376
imp 4477 89
all 4478
imp 4479 89
imp 4480 216
= 2365 338
imp 4482 89
all 4483
imp 4484 89
= 4427 1511
imp 4452 1692
imp 4487 89
imp 4488 89
imp 3866 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
imp 4503 89
all 4504
imp 4505 89
imp 4485 4506
imp 4507 89
imp 4481 4508
imp 4509 89
imp 4476 4510
imp 4417 4511
imp 4392 4512
all 4513
+ 376 17
= 4515 337
imp 2263 1461
imp 2332 1544
imp 4518 89
imp 4519 89
imp 2308 4520
imp 4521 89
imp 4522 89
imp 2272 4523
imp 4524 89
imp 4525 89
all 4526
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
imp 2270 4537
imp 4538 89
imp 4517 4539
imp 4540 89
= 2259 338
imp 4542 89
all 4543
imp 4544 89
imp 4545 191
= 1097 298
imp 4547 89
all 4548
imp 4549 89
+ 1511 112
= 4551 1035
= 336 3841
imp 4553 89
all 4554
imp 4555 89
+ 3846 127
= 17 4557
imp 4558 89
all 4559
imp 4560 89
imp 4561 89
imp 4556 4562
imp 4563 89
imp 4564 89
imp 3838 4565
imp 4566 89
imp 4567 89
imp 252 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 1618
imp 4577 89
imp 4578 89
imp 2308 4579
imp 4580 89
imp 4581 89
imp 4552 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4550 4596
imp 4597 89
imp 4546 4598
imp 4599 89
= 3957 338
imp 4601 89
all 4602
imp 4603 89
imp 4604 216
= 1097 299
imp 4606 89
all 4607
imp 4608 89
= 4551 1476
imp 4576 1692
imp 4611 89
imp 4612 89
imp 4002 4613
imp 4614 89
imp 4615 89
imp 4610 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4609 4630
imp 4631 89
imp 4605 4632
imp 4633 89
imp 4600 4634
imp 4541 4635
imp 4516 4636
all 4637
all 4638
= 1455 298
= 2397 127
imp 4641 89
all 4642
imp 4643 89
imp 4644 1461
= 128 327
imp 4646 89
all 4647
imp 4648 89
= 1467 1156
imp 2446 1547
imp 4651 89
imp 4652 89
imp 4650 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4649 4667
imp 4668 89
imp 4645 4669
imp 4670 89
= 2397 335
imp 4672 89
all 4673
imp 4674 89
imp 4675 191
= 336 327
imp 4677 89
all 4678
imp 4679 89
= 1578 1156
imp 2446 1621
imp 4682 89
imp 4683 89
imp 4681 4684
imp 4685 89
imp 4686 89
all 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4680 4698
imp 4699 89
imp 4676 4700
imp 4701 89
+ 1921 1
= 4703 335
imp 4704 89
all 4705
imp 4706 89
imp 4707 216
= 336 1043
imp 4709 89
all 4710
imp 4711 89
= 1578 1157
= 169 2768
imp 4714 89
all 4715
imp 4716 89
imp 4717 292
all 4718
all 4719
s 2419
* 4721 5
s 4722
= 297 4723
imp 4724 89
all 4725
imp 4726 89
* 1 4723
+ 4728 234
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4727 4734
imp 4735 89
imp 4736 89
imp 4720 4737
imp 4738 89
imp 4739 89
imp 252 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 1695
imp 4749 89
imp 4750 89
imp 4713 4751
imp 4752 89
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
imp 4712 4765
imp 4766 89
imp 4708 4767
imp 4768 89
imp 4702 4769
imp 4671 4770
imp 4640 4771
all 4772
all 4773
all 4774
spec 1723 127 2082
spec 4775 112 4776
spec 4639 1 4777
spec 4514 17 4778
spec 4390 5 4779
mp 1908 4780 2082
mp 4273 4781 2082
mp 4251 4782 2082
mp 4226 2082 4783
intro 4784
gen 4785
mp 1910 4201 4786
intro 4787
dne 4788
mp 2031 2082 4789
intro 4790
imp 1648 191
imp 1685 1621
imp 4793 89
imp 4794 89
imp 1650 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 785 4809
imp 4810 89
imp 4792 4811
imp 4812 89
= 1 18
= 13 51
= 1 17
= 374 112
imp 4817 89
all 4818
imp 4819 89
imp 4820 1231
= 113 112
imp 4822 89
all 4823
imp 4824 89
= 1771 375
imp 1820 1288
imp 4827 89
imp 4828 89
imp 1070 4829
imp 4830 89
imp 4831 89
imp 4826 4832
imp 4833 89
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4825 4846
imp 4847 89
imp 4821 4848
imp 4849 89
imp 4820 1461
imp 1070 1823
imp 4852 89
imp 4853 89
imp 4826 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4825 4868
imp 4869 89
imp 4851 4870
imp 4871 89
= 336 127
imp 4873 89
all 4874
imp 4875 89
imp 4876 2197
= 128 127
imp 4878 89
all 4879
imp 4880 89
= 1467 337
imp 1796 3632
imp 4883 89
imp 4884 89
imp 4882 4885
imp 4886 89
imp 4887 89
all 4888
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
imp 4881 4899
imp 4900 89
imp 4877 4901
imp 4902 89
imp 4876 191
imp 1796 3343
imp 4905 89
imp 4906 89
imp 4882 4907
imp 4908 89
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
all 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4881 4921
imp 4922 89
imp 4904 4923
imp 4924 89
= 17 1
imp 4925 4926
imp 4903 4927
= 297 234
imp 4929 89
all 4930
imp 4931 89
imp 4932 1461
= 3443 234
imp 4934 89
all 4935
imp 4936 89
= 3448 298
imp 1503 3739
imp 4939 89
imp 4940 89
imp 4938 4941
imp 4942 89
imp 4943 89
all 4944
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4937 4955
imp 4956 89
imp 4933 4957
imp 4958 89
imp 4932 191
imp 1503 3487
imp 4961 89
imp 4962 89
imp 4938 4963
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
imp 4937 4977
imp 4978 89
imp 4960 4979
imp 4980 89
imp 4981 104
imp 4959 4982
all 4983
= 2365 112
imp 4985 89
all 4986
imp 4987 89
imp 4988 1461
= 113 375
imp 4990 89
all 4991
imp 4992 89
= 1771 327
imp 2688 1823
imp 4995 89
imp 4996 89
imp 4994 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 4993 5011
imp 5012 89
imp 4989 5013
imp 5014 89
imp 4988 191
imp 2688 1848
imp 5017 89
imp 5018 89
imp 4994 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 4993 5033
imp 5034 89
imp 5016 5035
imp 5036 89
imp 5037 104
imp 5015 5038
all 5039
all 5040
spec 1874 17 2082
spec 5041 17 5042
spec 4984 5 5043
spec 4928 51 5044
= 7 127
imp 5046 89
all 5047
imp 5048 89
imp 5049 2197
= 1467 127
imp 1258 3632
imp 5052 89
imp 5053 89
imp 5051 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
imp 853 5068
imp 5069 89
imp 5050 5070
imp 5071 89
subst 5072 112 17 2082 2082
mp 4872 5045 5073
spec 1901 17 2082
mp 4850 5074 5075
refl 5
law 5077
subst 4816 5 51 5076 5078
= 456 51
imp 1642 191
imp 1572 5081
imp 3431 191
imp 3404 5083
all 5084
spec 1760 112 2082
spec 5085 168 5086
spec 5082 1 5087
= 7 335
imp 5089 89
all 5090
imp 5091 89
subst 3580 112 17 2082 3582
spec 92 168 2082
subst 5092 17 112 5093 5094
mp 1906 5088 5095
mp 1972 5096 2082
subst 2132 1 0 5097 2137
add0 51
law 5099
subst 5080 0 1 5098 5100
subst 4815 51 5 5079 5101
refl 8
law 5103
subst 4814 8 51 5102 5104
imp 5092 1231
= 1578 127
imp 1614 1288
imp 5108 89
imp 5109 89
imp 1258 5110
imp 5111 89
imp 5112 89
imp 5107 5113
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
imp 4179 5127
imp 5128 89
imp 5106 5129
imp 5130 89
= 373 193
refl 168
law 5133
subst 5132 17 112 5093 5134
spec 1901 168 2082
subst 5131 168 373 5135 5136
subst 4813 51 8 5105 5137
mp 2031 2082 5138
intro 5139
mp 4172 4791 5140
intro 5141
dne 5142
mp 2031 2082 5143
intro 5144
= 13 0
imp 1460 191
imp 1503 3343
imp 5148 89
imp 5149 89
imp 1468 5150
imp 5151 89
imp 5152 89
all 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 1466 5164
imp 5165 89
imp 5147 5166
imp 5167 89
imp 5168 191
imp 1460 5169
spec 5085 17 5086
spec 5170 5 5171
mp 1765 5172 2082
mp 1844 5173 2082
subst 4816 5 0 5174 5078
= 2 0
= 113 373
imp 5177 89
all 5178
imp 5179 89
imp 853 4187
imp 1460 5181
= 2365 5
imp 5183 89
all 5184
imp 5185 89
imp 108 5186
imp 3404 5187
all 5188
spec 125 373 2082
spec 5189 17 5190
spec 5182 168 5191
mp 1765 5192 2082
spec 102 17 2082
mp 5180 5193 5194
mp 1906 5088 5195
mp 1972 5196 2082
subst 2132 1 0 5197 2137
add0 0
law 5199
subst 5176 0 1 5198 5200
subst 5146 0 5 5175 5201
subst 4814 8 0 5202 5104
= 1644 5
imp 5204 89
all 5205
imp 5206 89
imp 5207 231
= 8 296
imp 5209 89
all 5210
imp 5211 89
= 233 299
imp 1685 412
imp 5214 89
imp 5215 89
imp 5213 5216
imp 5217 89
imp 5218 89
all 5219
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
imp 5212 5230
imp 5231 89
imp 5208 5232
imp 5233 89
imp 5207 5234
spec 435 373 2082
spec 5235 168 5236
= 1644 6
imp 5238 89
all 5239
imp 5240 89
imp 4187 5241
spec 175 373 2082
spec 5242 17 5243
mp 1765 5244 2082
mp 1977 5237 5245
subst 4813 0 8 5203 5246
mp 2031 2082 5247
intro 5248
mp 4170 5145 5249
intro 5250
dne 5251
intro 5252
intro 5253
gen 5254
gen 5255
gen 5256
gen 5257
mp 2037 4169 5258
intro 5259
spec 1031 1 2082
= 169 17
imp 5262 89
all 5263
imp 5264 89
imp 5265 1231
= 25 17
imp 5267 89
all 5268
imp 5269 89
= 1033 234
imp 1094 1288
imp 5272 89
imp 5273 89
imp 326 5274
imp 5275 89
imp 5276 89
imp 5271 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
imp 5270 5291
imp 5292 89
imp 5266 5293
imp 5294 89
* 52 51
= 5296 1
+ 5 0
= 5298 5
+ 17 0
= 5300 17
= 1283 5
imp 5302 4850
imp 1341 5303
imp 1437 5304
imp 1437 5305
imp 5301 5306
+ 112 0
= 5308 112
= 297 378
imp 5310 89
all 5311
imp 5312 89
+ 383 234
= 17 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
imp 5321 89
imp 372 5322
imp 5323 89
imp 5324 89
imp 252 5325
imp 5326 89
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
all 5331
imp 5332 89
= 336 378
imp 5334 89
all 5335
imp 5336 89
+ 383 127
= 17 5338
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
imp 5337 5343
imp 5344 89
imp 5345 89
imp 372 5346
imp 5347 89
imp 5348 89
imp 252 5349
imp 5350 89
imp 5351 89
all 5352
imp 5353 89
imp 5354 89
all 5355
imp 5356 89
imp 4876 1231
imp 1538 1288
imp 5359 89
imp 5360 89
imp 1796 5361
imp 5362 89
imp 5363 89
imp 4882 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
all 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 4881 5378
imp 5379 89
imp 5358 5380
imp 5381 89
imp 1284 5382
imp 1341 5383
imp 5357 5384
imp 5333 5385
imp 5309 5386
all 5387
+ 127 0
= 5389 127
imp 4932 1231
imp 2712 1288
imp 5392 89
imp 5393 89
imp 1503 5394
imp 5395 89
imp 5396 89
imp 4938 5397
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
imp 5408 89
all 5409
imp 5410 89
imp 4937 5411
imp 5412 89
imp 5391 5413
imp 5414 89
imp 1284 5415
imp 1341 5416
imp 365 5417
imp 1258 5418
imp 5390 5419
all 5420
all 5421
= 2365 375
imp 5423 89
all 5424
imp 5425 89
imp 5426 1231
= 1104 375
imp 5428 89
all 5429
imp 5430 89
= 1109 327
imp 1184 1288
imp 5433 89
imp 5434 89
imp 2688 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
all 5444
imp 5445 89
imp 5446 89
all 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5431 5452
imp 5453 89
imp 5427 5454
imp 5455 89
imp 1284 5456
imp 403 5457
imp 1094 5458
imp 326 5459
imp 5271 5460
all 5461
all 5462
all 5463
= 1097 337
imp 5465 89
all 5466
imp 5467 89
imp 5468 1102
= 2266 337
imp 5470 89
all 5471
imp 5472 89
= 2271 253
imp 2332 1190
imp 5475 89
imp 5476 89
imp 1147 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5473 5494
imp 5495 89
imp 5469 5496
imp 5497 89
imp 1096 5498
imp 403 5499
imp 1820 5500
imp 1070 5501
imp 4826 5502
all 5503
all 5504
all 5505
all 5506
= 2259 375
imp 5508 89
all 5509
imp 5510 89
imp 5511 1102
= 1104 298
imp 5513 89
all 5514
imp 5515 89
= 1109 1035
imp 2308 1193
imp 5518 89
imp 5519 89
imp 5517 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
all 5532
imp 5533 89
imp 5516 5534
imp 5535 89
imp 5512 5536
imp 5537 89
imp 1096 5538
imp 403 5539
imp 1094 5540
imp 1796 5541
imp 2057 5542
all 5543
all 5544
all 5545
all 5546
all 5547
spec 1225 5 2082
spec 5548 5 5549
spec 5507 51 5550
spec 5464 0 5551
spec 5422 1 5552
spec 5388 1 5553
spec 5307 51 5554
add0 5
law 5556
mp 5299 5555 5557
mp 987 5558 2082
mp 987 5559 2082
mp 455 5560 2082
* 5 51
* 5562 51
= 5563 1
spec 53 1 2082
= 5563 52
refl 5296
law 5567
subst 5566 52 1 5565 5568
subst 5564 52 1 5565 5569
mp 5297 5561 5570
mp 5295 2082 5571
intro 5572
gen 5573
mp 1030 5261 5574
intro 5575
dne 5576
gen 5577
mp 1902 5260 5578
intro 5579
imp 2550 89
all 5581
spec 1031 127 2082
= 127 112
= 234 127
= 69 193
imp 5586 89
all 5587
= 59 0
imp 5589 89
spec 198 59 2082
= 0 59
spec 2087 59 2088
= 456 148
imp 5594 89
all 5595
imp 5596 89
imp 469 5597
imp 716 5598
spec 476 5 2082
spec 5599 1 5600
spec 2224 5 2225
mp 1820 5602 2082
mp 465 5601 5603
imp 2174 469
spec 1726 112 2082
spec 5605 1 5606
mp 403 5607 2082
mp 469 5604 5608
mp 473 5593 5609
= 1 69
refl 59
law 5612
subst 5611 59 0 2082 5613
mp 5592 5610 5614
intro 5615
mp 5590 5591 5616
= 375 234
* 375 193
* 234 193
= 5619 5620
* 337 193
= 5622 5619
= 337 375
imp 5623 5624
* 298 193
= 5626 221
= 298 5
imp 5627 5628
all 5629
spec 229 375 2082
spec 5630 234 5631
spec 5625 1 5632
* 337 1
* 375 1
= 5634 5635
* 337 572
= 5637 1
* 69 375
* 234 69
* 572 337
= 5641 1
= 127 1
* 572 375
= 5644 1
* 17 234
* 5 5646
* 375 572
= 1 5648
= 5648 1
* 5 17
* 234 5651
* 17 112
* 375 5653
= 5654 1
* 234 17
* 5 5656
* 375 112
* 17 5658
= 5659 70
* 1 375
= 5635 5661
spec 66 234 2082
spec 5662 17 5663
refl 5657
law 5665
subst 5660 5656 5646 5664 5666
* 5 234
* 5668 17
* 17 375
* 5670 1
* 17 5635
= 5671 5672
* 148 1
* 112 59
= 5674 5675
all 5676
spec 86 5 2082
spec 5677 234 5678
spec 5673 17 5679
* 234 5
* 5681 17
* 375 17
* 5683 112
* 1 112
= 5684 5685
spec 5662 5 5663
refl 5682
law 5688
subst 5686 5681 5668 5687 5689
= 1 5684
* 5683 1
* 375 70
= 5692 5693
* 337 5
* 5695 1
* 337 59
= 5696 5697
all 5698
spec 86 234 2082
spec 5699 5 5700
spec 5694 17 5701
subst 5691 5682 5652 5702 5689
subst 5655 5682 5669 5690 5703
subst 5655 5669 5657 5680 5704
subst 5655 5657 5647 5667 5705
= 5648 5635
= 478 5685
spec 66 17 2082
spec 5708 5 5709
refl 5640
law 5711
subst 5707 69 5651 5710 5712
subst 5650 5652 5647 5706 5713
subst 5649 5640 5647 5714 5712
* 5651 234
* 5653 1
* 17 478
= 5717 5718
spec 5677 17 5678
spec 5719 234 5720
= 5644 5661
refl 2257
law 5723
subst 5722 69 5651 5710 5724
subst 5645 5716 5647 5721 5725
subst 5645 5647 5640 5715 5726
= 1 5644
= 2365 1478
imp 5729 89
all 5730
imp 5731 89
+ 1483 375
= 17 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5732 5738
imp 5739 89
imp 5740 89
imp 1475 5741
imp 5742 89
imp 5743 89
imp 252 5744
imp 5745 89
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
all 5750
imp 5751 89
= 4357 298
imp 2401 2264
imp 2470 2338
imp 5755 89
imp 5756 89
imp 2446 5757
imp 5758 89
imp 5759 89
imp 2410 5760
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
imp 5771 89
all 5772
imp 5773 89
imp 2408 5774
imp 5775 89
imp 5754 5776
imp 5777 89
imp 2563 2402
imp 2632 2476
imp 5780 89
imp 5781 89
imp 2608 5782
imp 5783 89
imp 5784 89
imp 2572 5785
imp 5786 89
imp 5787 89
all 5788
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
imp 2570 5799
imp 5800 89
imp 5779 5801
imp 5802 89
+ 298 234
= 5804 327
= 1097 1159
imp 5806 89
all 5807
imp 5808 89
+ 1164 337
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5809 5815
imp 5816 89
imp 5817 89
imp 1155 5818
imp 5819 89
imp 5820 89
imp 252 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
* 478 375
= 5830 127
imp 2550 5831
imp 5752 5832
imp 5829 5833
imp 5805 5834
imp 5803 5835
imp 2750 2564
imp 2819 2638
imp 5838 89
imp 5839 89
imp 2795 5840
imp 5841 89
imp 5842 89
imp 2759 5843
imp 5844 89
imp 5845 89
all 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 2757 5857
imp 5858 89
imp 5837 5859
imp 5860 89
+ 327 375
= 5862 253
= 2259 1122
imp 5864 89
all 5865
imp 5866 89
+ 1127 298
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 1118 5876
imp 5877 89
imp 5878 89
imp 252 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
= 2737 234
imp 2736 5888
imp 1184 5889
imp 5887 5890
imp 5863 5891
imp 5861 5892
all 5893
imp 2862 2751
imp 2930 2825
imp 5896 89
imp 5897 89
imp 2906 5898
imp 5899 89
imp 5900 89
imp 2870 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 2868 5915
imp 5916 89
imp 5895 5917
imp 5918 89
+ 253 337
= 5920 1035
imp 2223 1186
imp 2332 5922
imp 2308 5923
imp 5921 5924
imp 5919 5925
all 5926
all 5927
= 2963 1156
imp 5929 89
all 5930
imp 5931 89
= 327 0
imp 5932 5933
+ 1156 1
= 5935 1119
imp 5936 89
all 5937
imp 5938 89
+ 1111 112
= 5940 2273
= 336 2881
imp 5942 89
all 5943
imp 5944 89
+ 2886 127
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5945 5951
imp 5952 89
imp 5953 89
imp 2878 5954
imp 5955 89
imp 5956 89
imp 252 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
* 59 1119
= 5966 17
imp 5967 89
imp 403 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
imp 5973 89
imp 3009 5974
imp 5975 89
imp 5976 89
imp 5941 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 89
all 5986
imp 5987 89
imp 5988 89
all 5989
imp 5990 89
imp 5939 5991
imp 5992 89
imp 5934 5993
imp 5994 89
imp 403 2334
imp 2470 5996
imp 2446 5997
imp 2410 5998
imp 5995 5999
all 6000
all 6001
all 6002
+ 2281 1
= 6004 1119
imp 6005 89
all 6006
imp 6007 89
imp 6008 1102
+ 1119 1
= 6010 1148
imp 6011 89
all 6012
imp 6013 89
+ 2273 112
= 6015 2411
v n22
= 169 6017
imp 6018 89
all 6019
imp 6020 89
imp 6021 292
all 6022
all 6023
s 2871
* 6025 5
s 6026
= 297 6027
imp 6028 89
all 6029
imp 6030 89
* 1 6027
+ 6032 234
= 17 6033
imp 6034 89
all 6035
imp 6036 89
imp 6037 89
imp 6031 6038
imp 6039 89
imp 6040 89
imp 6024 6041
imp 6042 89
imp 6043 89
imp 252 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
= 336 2984
imp 6053 89
all 6054
imp 6055 89
+ 2989 127
= 17 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 89
imp 6056 6062
imp 6063 89
imp 6064 89
imp 2981 6065
imp 6066 89
imp 6067 89
imp 252 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
all 6074
imp 6075 89
imp 6076 1190
imp 6077 89
imp 6078 89
imp 6052 6079
imp 6080 89
imp 6081 89
imp 6016 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6014 6096
imp 6097 89
imp 6009 6098
imp 6099 89
imp 2632 1443
imp 2608 6101
imp 2572 6102
imp 6100 6103
all 6104
all 6105
all 6106
all 6107
+ 2419 1
= 6109 375
imp 6110 89
all 6111
imp 6112 89
imp 6113 1102
= 1104 1111
imp 6115 89
all 6116
imp 6117 89
= 1109 2573
v n23
= 169 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 292
all 6125
all 6126
s 2974
* 6128 5
s 6129
= 297 6130
imp 6131 89
all 6132
imp 6133 89
* 1 6130
+ 6135 234
= 17 6136
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
imp 6134 6141
imp 6142 89
imp 6143 89
imp 6127 6144
imp 6145 89
imp 6146 89
imp 252 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6155 1193
imp 6156 89
imp 6157 89
imp 6119 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6118 6172
imp 6173 89
imp 6114 6174
imp 6175 89
= 1033 1148
imp 2795 1444
imp 6177 6178
imp 6176 6179
all 6180
all 6181
all 6182
all 6183
all 6184
spec 1453 298 2082
spec 6185 337 6186
spec 6108 234 6187
spec 6003 127 6188
spec 5928 112 6189
spec 5894 17 6190
spec 5836 5 6191
mp 5778 6192 2082
mp 5753 6193 2082
mp 5752 6194 2082
mp 1796 6195 2082
mp 365 6196 2082
subst 5728 2257 112 6197 5724
subst 5643 2257 5640 5727 6198
* 478 337
= 6200 127
imp 2550 6201
imp 5752 6202
imp 5829 6203
imp 5805 6204
imp 2662 6205
= 1185 234
imp 2736 6207
imp 1184 6208
imp 5887 6209
imp 5863 6210
imp 2849 6211
all 6212
imp 2862 5933
imp 2930 5971
imp 6215 89
imp 6216 89
imp 2906 6217
imp 6218 89
imp 6219 89
imp 2870 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 2868 6234
imp 6235 89
imp 6214 6236
imp 6237 89
imp 2223 2334
imp 2332 6239
imp 2308 6240
imp 5921 6241
imp 6238 6242
all 6243
all 6244
= 253 0
imp 5932 6246
* 59 1148
= 6248 17
imp 6249 89
imp 403 6250
imp 6251 89
imp 6252 89
imp 5965 6253
imp 6254 89
imp 6255 89
imp 3009 6256
imp 6257 89
imp 6258 89
imp 5941 6259
imp 6260 89
imp 6261 89
all 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 5939 6273
imp 6274 89
imp 6247 6275
imp 6276 89
imp 403 2472
imp 2470 6278
imp 2446 6279
imp 2410 6280
imp 6277 6281
all 6282
all 6283
all 6284
spec 6108 375 6187
spec 6285 127 6286
spec 6245 112 6287
spec 6213 17 6288
spec 6206 5 6289
mp 2500 6290 2082
mp 5753 6291 2082
mp 5752 6292 2082
mp 1796 6293 2082
mp 365 6294 2082
subst 5642 112 5640 6199 6295
* 5 5670
= 1 5641
* 5651 375
spec 5719 375 5720
* 1 337
= 5641 6301
refl 5639
law 6303
subst 6302 69 5651 5710 6304
subst 5642 6299 6297 6300 6305
subst 6298 5639 6297 6306 6304
* 375 5651
* 337 5653
= 6309 1
* 5 5683
* 337 112
* 17 6312
= 6313 70
= 5634 6301
spec 66 375 2082
spec 6315 17 6316
refl 6311
law 6318
subst 6314 5683 5670 6317 6319
* 5 375
* 6321 17
* 17 337
* 6323 1
* 17 5634
= 6324 6325
spec 5677 375 5678
spec 6326 17 6327
* 375 5
* 6329 17
* 337 17
* 6331 112
= 6332 5685
spec 6315 5 6316
refl 6330
law 6335
subst 6333 6329 6321 6334 6336
= 1 6332
* 6331 1
* 337 70
= 6339 6340
* 298 5
* 6342 1
* 298 59
= 6343 6344
all 6345
spec 86 375 2082
spec 6346 5 6347
spec 6341 17 6348
subst 6338 6330 6308 6349 6336
subst 6310 6330 6322 6337 6350
subst 6310 6322 6311 6328 6351
subst 6310 6311 6297 6320 6352
= 5637 5634
* 375 69
refl 6355
law 6356
subst 6354 69 5651 5710 6357
subst 5638 6308 6297 6353 6358
subst 5638 6297 5639 6307 6359
subst 5638 5639 5640 6296 6360
subst 5636 69 193 2082 6361
mp 5621 5633 6362
mp 5618 2082 6363
intro 6364
gen 6365
mp 5588 5617 6366
intro 6367
dne 6368
mp 5585 2082 6369
intro 6370
gen 6371
mp 2179 2180 6372
intro 6373
dne 6374
mp 5584 2082 6375
intro 6376
gen 6377
mp 5582 5583 6378
intro 6379
dne 6380
mp 4171 2082 6381
intro 6382
gen 6383
mp 5582 5583 6384
intro 6385
dne 6386
mp 37 2082 6387
intro 6388
gen 6389
mp 1769 4196 6390
intro 6391
dne 6392
mp 104 2082 6393
intro 6394
spec 5170 1 5171
mp 1765 6396 2082
mp 1869 6397 2082
subst 2132 1 0 6398 2137
subst 4926 0 1 6399 5174
mp 104 2082 6400
intro 6401
mp 4170 6395 6402
intro 6403
dne 6404
intro 6405
intro 6406
gen 6407
gen 6408
gen 6409
gen 6410
mp 1875 5580 6411
intro 6412
mp 1732 2082 2082
intro 6414
intro 6415
mp 1755 2082 6416
intro 6417
dne 6418
mp 1731 6419 2082
intro 6420
intro 6421
gen 6422
gen 6423
gen 6424
mp 1761 6413 6425
intro 6426
imp 1368 469
all 6428
imp 1726 6429
all 6430
imp 1341 469
all 6432
ind 1726
spec 1343 1 2082
mp 1341 6435 2082
subst 2132 1 51 6436 2137
spec 460 0 2082
subst 469 51 1 6437 6438
intro 6439
gen 6440
mp 6433 6434 6441
= 169 338
imp 6443 89
all 6444
imp 6445 89
imp 6446 292
all 6447
all 6448
* 1643 5
s 6450
= 374 6451
imp 6452 89
all 6453
imp 6454 89
* 1 6451
+ 6456 112
= 17 6457
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
imp 6449 6465
imp 6466 89
imp 6467 89
imp 252 6468
imp 6469 89
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
all 6474
imp 6475 89
= 5 527
imp 6477 89
imp 403 6478
imp 6479 89
imp 6480 89
all 6481
imp 6482 89
imp 6476 6483
spec 1412 5 2082
spec 6484 1 6485
mp 1368 6486 2082
subst 4816 5 1403 2082 5078
= 456 373
imp 6489 89
all 6490
imp 6491 89
= 456 335
imp 6493 89
all 6494
imp 6495 89
= 456 786
imp 6497 89
all 6498
imp 6499 89
imp 469 6500
imp 6496 6501
spec 476 168 2082
spec 6502 1 6503
spec 460 17 2082
mp 6492 6504 6505
imp 403 469
spec 6507 1 2082
mp 1402 6508 2082
mp 469 6506 6509
subst 469 1403 5 6488 6510
intro 6511
mp 1404 2082 2082
intro 6513
intro 6514
mp 1406 2082 6515
intro 6516
dne 6517
mp 1404 6512 6518
intro 6519
mp 1402 2082 2082
intro 6521
intro 6522
mp 1406 2082 6523
intro 6524
dne 6525
mp 1402 6520 6526
intro 6527
mp 1407 6528 2082
mp 465 2082 6529
intro 6530
gen 6531
mp 1409 6487 6532
intro 6533
dne 6534
intro 6535
gen 6536
intro 6537
gen 6538
mp 6431 6442 6539
mp 1727 6427 6540
intro 6541
imp 4349 3542
imp 3795 3555
imp 6544 89
imp 6545 89
imp 3484 6546
imp 6547 89
imp 6548 89
imp 4356 6549
imp 6550 89
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
all 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 4355 6563
imp 6564 89
imp 6543 6565
imp 6566 89
+ 112 17
= 6568 0
imp 4480 6569
+ 337 375
* 59 6571
= 6572 17
imp 6573 89
imp 403 6574
imp 6575 89
imp 6576 89
imp 4452 6577
imp 6578 89
imp 6579 89
imp 3866 6580
imp 6581 89
imp 6582 89
imp 4486 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 4485 6597
imp 6598 89
imp 6570 6599
imp 6600 89
imp 4604 3218
+ 298 337
* 59 6603
= 6604 17
imp 6605 89
imp 403 6606
imp 6607 89
imp 6608 89
imp 4576 6609
imp 6610 89
imp 6611 89
imp 4002 6612
imp 6613 89
imp 6614 89
imp 4610 6615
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
imp 4609 6629
imp 6630 89
imp 6602 6631
imp 6632 89
* 296 1
* 377 6634
* 6635 233
* 338 17
= 6636 6637
* 299 112
s 6639
+ 6640 1
= 6641 4076
imp 6642 89
all 6643
imp 6644 89
+ 4081 6639
= 17 6646
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
imp 6645 6651
imp 6652 89
imp 6653 89
imp 4074 6654
imp 6655 89
imp 6656 89
imp 252 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
all 6663
imp 6664 89
* 1043 127
s 6666
+ 6667 1
= 6668 1923
imp 6669 89
all 6670
imp 6671 89
+ 1928 6666
= 17 6673
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 6672 6678
imp 6679 89
imp 6680 89
imp 1920 6681
imp 6682 89
imp 6683 89
imp 252 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
* 1511 234
s 6693
+ 6694 1
= 6695 1589
imp 6696 89
all 6697
imp 6698 89
+ 1594 6693
= 17 6700
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 6699 6705
imp 6706 89
imp 6707 89
imp 1586 6708
imp 6709 89
imp 6710 89
imp 252 6711
imp 6712 89
imp 6713 89
all 6714
imp 6715 89
imp 6716 89
all 6717
imp 6718 89
+ 376 296
= 6720 338
+ 338 376
= 6722 299
* 1476 375
s 6724
+ 6725 1
= 6726 1660
imp 6727 89
all 6728
imp 6729 89
+ 1665 6724
= 17 6731
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 6730 6736
imp 6737 89
imp 6738 89
imp 1657 6739
imp 6740 89
imp 6741 89
imp 252 6742
imp 6743 89
imp 6744 89
all 6745
imp 6746 89
imp 6747 89
all 6748
imp 6749 89
= 374 1923
imp 6751 89
all 6752
imp 6753 89
+ 1928 112
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 1920 6763
imp 6764 89
imp 6765 89
imp 252 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
* 6637 1
* 6775 1686
= 6776 6639
= 4703 299
imp 6778 89
all 6779
imp 6780 89
= 1686 0
imp 6781 6782
= 2259 1043
imp 6784 89
all 6785
imp 6786 89
+ 1476 112
= 6788 1157
= 336 3977
imp 6790 89
all 6791
imp 6792 89
+ 3982 127
= 17 6794
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
imp 6793 6799
imp 6800 89
imp 6801 89
imp 3974 6802
imp 6803 89
imp 6804 89
imp 252 6805
imp 6806 89
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
+ 327 298
* 59 6814
= 6815 17
imp 6816 89
imp 403 6817
imp 6818 89
imp 6819 89
imp 6813 6820
imp 6821 89
imp 6822 89
imp 4748 6823
imp 6824 89
imp 6825 89
imp 6789 6826
imp 6827 89
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6787 6840
imp 6841 89
imp 6783 6842
imp 6843 89
imp 6777 6844
imp 6774 6845
imp 6719 6846
imp 6750 6847
imp 6723 6848
+ 299 338
= 6850 1043
* 1157 337
s 6852
+ 6853 1
= 6854 3459
imp 6855 89
all 6856
imp 6857 89
+ 3464 6852
= 17 6859
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
imp 6858 6864
imp 6865 89
imp 6866 89
imp 3456 6867
imp 6868 89
imp 6869 89
imp 252 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
= 374 1589
imp 6879 89
all 6880
imp 6881 89
+ 1594 112
= 17 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6882 6888
imp 6889 89
imp 6890 89
imp 1586 6891
imp 6892 89
imp 6893 89
imp 252 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
= 3550 6666
+ 1587 1
= 6904 1043
imp 6905 89
all 6906
imp 6907 89
= 3549 0
imp 6908 6909
= 2397 1511
imp 6911 89
all 6912
imp 6913 89
+ 1157 112
= 6915 1120
= 169 2879
imp 6917 89
all 6918
imp 6919 89
imp 6920 292
all 6921
all 6922
s 2581
* 6924 5
s 6925
= 297 6926
imp 6927 89
all 6928
imp 6929 89
* 1 6926
+ 6931 234
= 17 6932
imp 6933 89
all 6934
imp 6935 89
imp 6936 89
imp 6930 6937
imp 6938 89
imp 6939 89
imp 6923 6940
imp 6941 89
imp 6942 89
imp 252 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
= 336 4723
imp 6952 89
all 6953
imp 6954 89
+ 4728 127
= 17 6956
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
imp 6955 6961
imp 6962 89
imp 6963 89
imp 4720 6964
imp 6965 89
imp 6966 89
imp 252 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
+ 253 327
* 59 6976
= 6977 17
imp 6978 89
imp 403 6979
imp 6980 89
imp 6981 89
imp 6975 6982
imp 6983 89
imp 6984 89
imp 6951 6985
imp 6986 89
imp 6987 89
imp 6916 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 6914 7002
imp 7003 89
imp 6910 7004
imp 7005 89
imp 6903 7006
imp 6902 7007
imp 3795 7008
imp 6878 7009
imp 6851 7010
all 7011
+ 1043 299
= 7013 1511
= 374 1660
imp 7015 89
all 7016
imp 7017 89
+ 1665 112
= 17 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
imp 7018 7024
imp 7025 89
imp 7026 89
imp 1657 7027
imp 7028 89
imp 7029 89
imp 252 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
+ 1658 1
= 7039 1511
imp 7040 89
all 7041
imp 7042 89
= 6571 0
imp 7043 7044
= 2559 1476
imp 7046 89
all 7047
imp 7048 89
+ 1120 112
= 7050 2281
= 169 2982
imp 7052 89
all 7053
imp 7054 89
imp 7055 292
all 7056
all 7057
s 2768
* 7059 5
s 7060
= 297 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 234
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
imp 7074 89
imp 7058 7075
imp 7076 89
imp 7077 89
imp 252 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
= 336 6926
imp 7087 89
all 7088
imp 7089 89
+ 6931 127
= 17 7091
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
imp 7090 7096
imp 7097 89
imp 7098 89
imp 6923 7099
imp 7100 89
imp 7101 89
imp 252 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
+ 1035 253
* 59 7111
= 7112 17
imp 7113 89
imp 403 7114
imp 7115 89
imp 7116 89
imp 7110 7117
imp 7118 89
imp 7119 89
imp 7086 7120
imp 7121 89
imp 7122 89
imp 7051 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7049 7137
imp 7138 89
imp 7045 7139
imp 7140 89
imp 6573 7141
imp 7038 7142
imp 4452 7143
imp 3866 7144
imp 7014 7145
all 7146
all 7147
+ 3457 1
= 7149 1476
imp 7150 89
all 7151
imp 7152 89
= 6603 0
imp 7153 7154
= 2746 1157
imp 7156 89
all 7157
imp 7158 89
+ 2281 112
= 7160 2419
= 169 6025
imp 7162 89
all 7163
imp 7164 89
imp 7165 292
all 7166
all 7167
s 2879
* 7169 5
s 7170
= 297 7171
imp 7172 89
all 7173
imp 7174 89
* 1 7171
+ 7176 234
= 17 7177
imp 7178 89
all 7179
imp 7180 89
imp 7181 89
imp 7175 7182
imp 7183 89
imp 7184 89
imp 7168 7185
imp 7186 89
imp 7187 89
imp 252 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
all 7194
imp 7195 89
= 336 7061
imp 7197 89
all 7198
imp 7199 89
+ 7066 127
= 17 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 7200 7206
imp 7207 89
imp 7208 89
imp 7058 7209
imp 7210 89
imp 7211 89
imp 252 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
+ 1156 1035
* 59 7221
= 7222 17
imp 7223 89
imp 403 7224
imp 7225 89
imp 7226 89
imp 7220 7227
imp 7228 89
imp 7229 89
imp 7196 7230
imp 7231 89
imp 7232 89
imp 7161 7233
imp 7234 89
imp 7235 89
all 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7159 7247
imp 7248 89
imp 7155 7249
imp 7250 89
imp 6605 7251
imp 403 7252
imp 4576 7253
imp 4002 7254
imp 4610 7255
all 7256
all 7257
all 7258
+ 3839 1
= 7260 1157
imp 7261 89
all 7262
imp 7263 89
imp 7264 1102
= 2858 1120
imp 7266 89
all 7267
imp 7268 89
+ 2419 112
= 7270 2581
= 169 6128
imp 7272 89
all 7273
imp 7274 89
imp 7275 292
all 7276
all 7277
s 2982
* 7279 5
s 7280
= 297 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 234
= 17 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
imp 7294 89
imp 7278 7295
imp 7296 89
imp 7297 89
imp 252 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
all 7304
imp 7305 89
= 336 7171
imp 7307 89
all 7308
imp 7309 89
+ 7176 127
= 17 7311
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7310 7316
imp 7317 89
imp 7318 89
imp 7168 7319
imp 7320 89
imp 7321 89
imp 252 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 7330 1190
imp 7331 89
imp 7332 89
imp 7306 7333
imp 7334 89
imp 7335 89
imp 7271 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
all 7348
imp 7349 89
imp 7269 7350
imp 7351 89
imp 7265 7352
imp 7353 89
imp 1096 7354
imp 403 7355
imp 6813 7356
imp 4748 7357
imp 6789 7358
all 7359
all 7360
all 7361
all 7362
= 1033 1120
+ 3975 1
= 7365 375
imp 7366 89
all 7367
imp 7368 89
imp 7369 1102
= 1104 2281
imp 7371 89
all 7372
imp 7373 89
= 1109 2768
s 6017
= 169 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 292
all 7381
all 7382
s 6025
* 7384 5
s 7385
= 297 7386
imp 7387 89
all 7388
imp 7389 89
* 1 7386
+ 7391 234
= 17 7392
imp 7393 89
all 7394
imp 7395 89
imp 7396 89
imp 7390 7397
imp 7398 89
imp 7399 89
imp 7383 7400
imp 7401 89
imp 7402 89
imp 252 7403
imp 7404 89
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
all 7409
imp 7410 89
imp 7411 1193
imp 7412 89
imp 7413 89
imp 7375 7414
imp 7415 89
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
all 7426
imp 7427 89
imp 7374 7428
imp 7429 89
imp 7370 7430
imp 7431 89
imp 1096 7432
imp 403 7433
imp 1094 7434
imp 6951 7435
imp 7364 7436
all 7437
all 7438
all 7439
all 7440
all 7441
spec 1225 338 2082
spec 7442 376 7443
spec 7363 233 7444
spec 7259 296 7445
spec 7148 6637 7446
spec 7012 377 7447
spec 6849 6634 7448
= 6722 1
+ 376 234
s 7451
+ 338 375
s 7453
= 7454 193
refl 7452
law 7456
subst 7455 7451 337 2082 7457
+ 234 375
+ 51 7459
+ 51 7460
= 1 7454
= 7454 1
+ 7460 51
+ 375 337
+ 51 7465
+ 7466 51
= 7467 1
+ 7459 51
+ 51 7469
+ 7465 51
+ 51 7471
= 7472 456
= 7471 1
+ 51 375
+ 234 7475
+ 375 456
+ 51 1104
= 7477 7478
+ 337 8
+ 5 2266
= 7480 7481
all 7482
spec 34 234 2082
spec 7483 51 7484
spec 7479 375 7485
+ 375 51
+ 234 7487
+ 337 51
+ 375 7489
= 7490 1104
+ 1 337
= 2266 7492
spec 15 375 2082
spec 7493 51 7494
refl 7488
law 7496
subst 7491 7487 7475 7495 7497
+ 7465 1
+ 375 2266
= 7499 7500
+ 337 5
+ 7502 1
= 7503 7480
all 7504
spec 23 234 2082
spec 7505 375 7506
spec 7501 51 7507
subst 7474 7488 7476 7498 7508
subst 7474 7476 7460 7486 7509
refl 7470
law 7511
subst 7473 7469 7460 7510 7512
+ 7466 1
+ 51 7499
= 7514 7515
+ 51 5
+ 7517 1
+ 51 8
= 7518 7519
all 7520
spec 23 51 2082
spec 7521 7459 7522
spec 7516 51 7523
subst 7468 7470 7461 7513 7524
s 7460
= 1 7467
+ 7460 0
s 7528
+ 7466 0
s 7530
= 7531 193
add0 7460
law 7533
refl 7529
law 7535
subst 7532 7528 7460 7534 7536
addS 7460 0
law 7538
subst 7468 7529 7526 7537 7539
refl 7464
law 7541
subst 7527 7464 7526 7540 7542
= 7453 1
+ 7475 234
+ 51 337
+ 7546 375
= 7547 1
+ 51 3549
+ 51 6571
= 7550 456
spec 7493 234 7494
refl 7549
law 7553
subst 7551 3549 7459 7552 7554
+ 7546 1
+ 51 2266
= 7556 7557
spec 7521 375 7522
spec 7558 234 7559
subst 7548 7549 7460 7555 7560
+ 1 375
= 7453 7562
= 338 1
= 1 7489
= 7489 1
+ 375 0
s 7567
+ 337 0
s 7569
= 7570 193
add0 375
law 7572
refl 7568
law 7574
subst 7571 7567 375 7573 7575
addS 375 0
law 7577
subst 7566 7568 376 7576 7578
refl 7487
law 7580
subst 7565 7487 376 7579 7581
subst 7564 7487 7475 7495 7582
refl 7451
law 7584
subst 7563 376 7475 7583 7585
subst 7544 7545 7460 7561 7586
subst 7455 7451 7460 7587 7457
subst 7463 7526 7464 7543 7588
subst 7463 7464 7461 7525 7589
subst 7462 7452 7461 7590 7457
+ 51 234
+ 7475 7592
+ 7546 7475
= 7594 1
+ 375 7592
+ 51 7596
+ 337 7475
+ 51 7598
= 7599 456
= 7598 1
+ 337 456
= 7602 7557
+ 298 8
+ 5 2404
= 7604 7605
all 7606
spec 34 375 2082
spec 7607 51 7608
spec 7603 234 7609
subst 7601 7549 7460 7555 7610
refl 7597
law 7612
subst 7600 7596 7460 7611 7613
spec 7558 7592 7559
subst 7595 7597 7461 7614 7615
+ 7475 296
+ 7546 376
= 7618 7556
= 376 1
+ 234 51
= 1104 7562
spec 15 234 2082
spec 7622 51 7623
= 1 7487
= 7487 1
+ 234 0
s 7627
= 7568 193
add0 234
law 7630
refl 7628
law 7632
subst 7629 7627 234 7631 7633
addS 234 0
law 7635
subst 7626 7628 296 7634 7636
refl 7621
law 7638
subst 7625 7621 296 7637 7639
subst 7620 7621 7592 7624 7640
refl 7617
law 7642
subst 7619 296 7592 7641 7643
+ 1 376
= 6722 7645
refl 6720
law 7647
subst 7646 376 7475 7583 7648
subst 7450 7617 7593 7644 7649
subst 7450 7593 7461 7616 7650
subst 7450 7461 7452 7591 7651
subst 7450 7452 338 7458 7652
mp 6721 7449 7653
= 374 1478
imp 7655 89
all 7656
imp 7657 89
+ 1483 112
= 17 7659
imp 7660 89
all 7661
imp 7662 89
imp 7663 89
imp 7658 7664
imp 7665 89
imp 7666 89
imp 1475 7667
imp 7668 89
imp 7669 89
imp 252 7670
imp 7671 89
imp 7672 89
all 7673
imp 7674 89
imp 7675 89
all 7676
imp 7677 89
* 1476 112
s 7679
+ 7680 1
= 7681 1660
imp 7682 89
all 7683
imp 7684 89
+ 1665 7679
= 17 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
imp 7693 89
imp 1657 7694
imp 7695 89
imp 7696 89
imp 252 7697
imp 7698 89
imp 7699 89
all 7700
imp 7701 89
imp 7702 89
all 7703
imp 7704 89
imp 7678 7705
spec 1027 337 2082
spec 7706 17 7707
mp 1796 7708 2082
mp 6719 7654 7709
* 1511 112
s 7711
+ 7712 1
= 7713 1589
imp 7714 89
all 7715
imp 7716 89
+ 1594 7711
= 17 7718
imp 7719 89
all 7720
imp 7721 89
imp 7722 89
imp 7717 7723
imp 7724 89
imp 7725 89
imp 1586 7726
imp 7727 89
imp 7728 89
imp 252 7729
imp 7730 89
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 2223 7737
spec 1027 375 2082
spec 7738 5 7739
mp 1820 7740 2082
mp 6692 7710 7741
* 1043 112
s 7743
+ 7744 1
= 7745 1923
imp 7746 89
all 7747
imp 7748 89
+ 1928 7743
= 17 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7749 7755
imp 7756 89
imp 7757 89
imp 1920 7758
imp 7759 89
imp 7760 89
imp 252 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
imp 7766 89
all 7767
imp 7768 89
imp 2736 7769
spec 1027 234 2082
spec 7770 1 7771
mp 2550 7772 2082
mp 6665 7742 7773
* 6637 377
* 7775 1686
= 7776 1
* 5 6634
* 7778 127
* 376 7779
* 377 1
* 7781 112
* 296 7782
+ 7780 7783
* 17 377
* 7785 234
* 338 7786
* 6637 5
* 7788 127
* 376 7789
+ 7787 7790
= 7791 1
* 376 17
* 296 17
+ 7793 7794
* 338 112
* 376 112
+ 7796 7797
* 193 112
= 7798 7799
= 1 298
= 1 7453
subst 7802 7451 337 2082 7585
refl 337
law 7804
subst 7801 337 7451 7803 7805
= 7798 1
+ 5646 5670
+ 17 7808
+ 17 7809
* 7452 17
* 7454 112
= 1 7812
= 7812 1
* 7461 17
+ 51 7466
* 7816 112
= 7817 1
* 51 17
* 7460 17
+ 7819 7820
* 51 112
* 7466 112
+ 7822 7823
= 7824 1
+ 17 7820
+ 112 7823
= 7827 113
= 7823 1
* 7459 17
+ 7819 7830
* 7465 112
+ 7822 7832
= 7833 1
+ 17 7830
+ 112 7832
= 7836 113
= 7832 1
+ 5656 5683
+ 5658 6312
= 7840 1
+ 5646 5683
* 112 375
+ 7843 6312
+ 7843 1
= 7844 7845
refl 7842
law 7847
subst 7846 5683 5670 6317 7848
+ 1 6312
= 7840 7850
refl 7839
law 7852
subst 7851 5656 5646 5664 7853
subst 7841 7842 7808 7849 7854
* 7465 1
+ 5635 5634
= 7856 7857
* 7502 1
+ 5634 59
= 7859 7860
all 7861
spec 80 234 2082
spec 7862 375 7863
spec 7858 17 7864
subst 7838 7839 7808 7855 7865
refl 7835
law 7867
subst 7837 7830 7808 7866 7868
+ 1 7832
= 7833 7870
spec 56 17 2082
refl 7831
law 7873
subst 7871 7819 17 7872 7874
subst 7834 7835 7809 7869 7875
* 7466 1
+ 55 7856
= 7877 7878
* 7517 1
+ 55 59
= 7880 7881
all 7882
spec 80 51 2082
spec 7883 7459 7884
spec 7879 17 7885
subst 7829 7831 7809 7876 7886
refl 7826
law 7888
subst 7828 7820 7809 7887 7889
+ 1 7823
= 7824 7891
refl 7821
law 7893
subst 7892 7819 17 7872 7894
subst 7825 7826 7810 7890 7895
* 7816 1
+ 55 7877
= 7897 7898
spec 7883 7460 7884
spec 7899 17 7900
subst 7818 7821 7810 7896 7901
= 7812 5685
refl 7811
law 7904
subst 7903 7452 7461 7590 7905
subst 7814 7815 7810 7902 7906
subst 7813 7811 7810 7907 7905
+ 17 5670
+ 17 5646
+ 7909 7910
* 112 337
+ 112 7912
+ 112 7843
+ 7913 7914
= 7915 1
+ 5670 7910
+ 17 7917
+ 7912 7914
+ 112 7919
= 7920 113
= 7919 1
+ 5670 5646
+ 17 7923
+ 7912 7843
+ 112 7925
= 7926 113
+ 7912 1
+ 1 7912
= 7928 7929
spec 15 5670 2082
spec 7930 5646 7931
refl 7924
law 7933
subst 7927 7923 7808 7932 7934
+ 7912 113
+ 112 7928
= 7936 7937
* 127 298
+ 7939 8
+ 7939 1
+ 5 7941
= 7940 7942
all 7943
spec 34 5670 2082
spec 7944 17 7945
spec 7938 5646 7946
subst 7922 7924 7809 7935 7947
refl 7918
law 7949
subst 7921 7917 7809 7948 7950
+ 7913 1
= 7952 7937
+ 127 5
+ 7954 1
+ 127 8
= 7955 7956
all 7957
spec 23 17 2082
spec 7958 5670 7959
spec 7953 7910 7960
subst 7916 7918 7810 7951 7961
+ 7909 7794
+ 7913 7797
= 7964 7952
= 7797 1
* 7592 17
* 7475 112
= 7968 1
+ 7819 5656
+ 7822 5658
= 7971 1
+ 17 5656
+ 112 5658
= 7974 113
refl 7973
law 7976
subst 7975 5656 5646 5664 7977
+ 1 5658
= 7971 7979
refl 7970
law 7981
subst 7980 7819 17 7872 7982
subst 7972 7973 7910 7978 7983
* 7475 1
+ 55 5635
= 7985 7986
spec 7883 234 7884
spec 7987 17 7988
subst 7969 7970 7910 7984 7989
= 7797 5685
refl 7794
law 7992
subst 7991 296 7592 7641 7993
subst 7966 7967 7910 7990 7994
refl 7963
law 7996
subst 7965 7794 7910 7995 7997
+ 1 7797
= 7798 7999
= 7796 1
* 7475 17
* 7546 112
= 8003 1
+ 7819 5683
+ 7822 6312
= 8006 1
+ 17 5683
+ 112 6312
= 8009 113
refl 8008
law 8011
subst 8010 5683 5670 6317 8012
= 8006 7850
refl 8005
law 8015
subst 8014 7819 17 7872 8016
subst 8007 8008 7909 8013 8017
* 7546 1
+ 55 5634
= 8019 8020
spec 7883 375 7884
spec 8021 17 8022
subst 8004 8005 7909 8018 8023
= 7796 5685
refl 7793
law 8026
subst 8025 376 7475 7583 8027
subst 8001 8002 7909 8024 8028
refl 7795
law 8030
subst 8000 7793 7909 8029 8031
subst 7807 7963 7911 7998 8032
subst 7807 7911 7810 7962 8033
subst 7807 7810 7811 7908 8034
subst 7800 7451 337 7806 8035
* 338 1
+ 8037 7790
= 8038 7798
= 1 7786
+ 375 296
= 8041 337
imp 2263 1102
imp 2308 5477
imp 8044 89
imp 8045 89
imp 2272 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 2270 8060
imp 8061 89
imp 8043 8062
imp 8063 89
+ 337 376
= 8065 298
imp 6774 2391
imp 1796 8067
imp 5752 8068
imp 8066 8069
imp 5778 8070
+ 298 338
= 8072 327
imp 6902 2552
imp 2712 8074
imp 5829 8075
imp 8073 8076
imp 5803 8077
all 8078
+ 327 299
= 8080 253
imp 7038 2738
imp 1184 8082
imp 1147 8083
imp 8081 8084
imp 5861 8085
all 8086
all 8087
imp 2332 2850
imp 2308 8089
imp 2272 8090
imp 5919 8091
all 8092
all 8093
all 8094
imp 5932 1102
imp 5965 1190
imp 8097 89
imp 8098 89
imp 3009 8099
imp 8100 89
imp 8101 89
imp 5941 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 5939 8116
imp 8117 89
imp 8096 8118
imp 8119 89
imp 2470 1443
imp 2446 8121
imp 2410 8122
imp 8120 8123
all 8124
all 8125
all 8126
all 8127
= 6004 375
imp 8129 89
all 8130
imp 8131 89
imp 8132 1102
= 1104 1148
imp 8134 89
all 8135
imp 8136 89
= 1109 2411
imp 6052 1193
imp 8139 89
imp 8140 89
imp 8138 8141
imp 8142 89
imp 8143 89
all 8144
imp 8145 89
imp 8146 89
all 8147
imp 8148 89
imp 8149 89
all 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8137 8155
imp 8156 89
imp 8133 8157
imp 8158 89
= 1033 1119
imp 2608 1444
imp 8160 8161
imp 8159 8162
all 8163
all 8164
all 8165
all 8166
all 8167
spec 1453 337 2082
spec 8168 375 8169
spec 8128 127 8170
spec 8095 296 8171
spec 8088 17 8172
spec 8079 5 8173
spec 8071 6634 8174
mp 8064 8175 2082
= 8065 1
subst 7802 7451 7460 7587 7585
= 8065 2266
refl 8041
law 8180
subst 8179 296 7592 7641 8181
subst 8177 7596 7460 7611 8182
subst 8177 7460 7451 8178 8183
subst 8177 7451 337 2082 8184
mp 8042 8176 8185
mp 1796 8186 2082
mp 1820 8187 2082
mp 6665 8188 7773
refl 7779
law 8190
subst 8040 7779 17 8189 8191
* 376 1
+ 7796 8193
= 8194 7798
= 1 7789
= 7451 337
imp 4545 4280
imp 4576 4290
imp 8199 89
imp 8200 89
imp 2308 8201
imp 8202 89
imp 8203 89
imp 4552 8204
imp 8205 89
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
all 8210
imp 8211 89
imp 8212 89
all 8213
imp 8214 89
imp 8215 89
all 8216
imp 8217 89
imp 4550 8218
imp 8219 89
imp 8198 8220
imp 8221 89
= 2397 299
imp 8223 89
all 8224
imp 8225 89
imp 8226 1102
= 2259 327
imp 8228 89
all 8229
imp 8230 89
= 6788 1156
imp 6813 1190
imp 8233 89
imp 8234 89
imp 2446 8235
imp 8236 89
imp 8237 89
imp 8232 8238
imp 8239 89
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
all 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8231 8252
imp 8253 89
imp 8227 8254
imp 8255 89
= 7453 298
* 6775 127
= 8258 112
imp 2736 8259
imp 6719 8260
imp 5752 8261
imp 8257 8262
imp 8256 8263
= 2559 1043
imp 8265 89
all 8266
imp 8267 89
imp 8268 2264
= 2397 253
imp 8270 89
all 8271
imp 8272 89
= 6915 1119
imp 6975 2338
imp 8275 89
imp 8276 89
imp 2608 8277
imp 8278 89
imp 8279 89
imp 8274 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8273 8294
imp 8295 89
imp 8269 8296
imp 8297 89
+ 299 337
= 8299 327
= 1539 127
imp 2223 8301
imp 3795 8302
imp 5829 8303
imp 8300 8304
imp 8298 8305
all 8306
= 2746 1511
imp 8308 89
all 8309
imp 8310 89
imp 8311 2402
= 2559 1035
imp 8313 89
all 8314
imp 8315 89
= 7050 1148
imp 7110 2476
imp 8318 89
imp 8319 89
imp 2795 8320
imp 8321 89
imp 8322 89
imp 8317 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
all 8335
imp 8336 89
imp 8316 8337
imp 8338 89
imp 8312 8339
imp 8340 89
+ 1043 298
= 8342 253
imp 7678 3625
imp 4452 8344
imp 1147 8345
imp 8343 8346
imp 8341 8347
all 8348
all 8349
= 2858 1476
imp 8351 89
all 8352
imp 8353 89
imp 8354 2564
= 2746 1156
imp 8356 89
all 8357
imp 8358 89
= 7160 1111
imp 7220 2638
imp 8361 89
imp 8362 89
imp 2906 8363
imp 8364 89
imp 8365 89
imp 8360 8366
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 89
all 8372
imp 8373 89
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
imp 8359 8380
imp 8381 89
imp 8355 8382
imp 8383 89
imp 403 2738
imp 4576 8385
imp 2308 8386
imp 4552 8387
imp 8384 8388
all 8389
all 8390
all 8391
= 2963 1157
imp 8393 89
all 8394
imp 8395 89
imp 8396 1102
= 2858 1119
imp 8398 89
all 8399
imp 8400 89
= 7270 2273
imp 3009 7333
imp 8403 89
imp 8404 89
imp 8402 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8401 8419
imp 8420 89
imp 8397 8421
imp 8422 89
imp 6813 1443
imp 2446 8424
imp 8232 8425
imp 8423 8426
all 8427
all 8428
all 8429
all 8430
spec 8168 376 8169
spec 8431 112 8432
spec 8392 234 8433
spec 8350 17 8434
spec 8307 377 8435
spec 8264 1 8436
mp 8222 8437 2082
mp 8197 8438 2082
mp 1796 8439 2082
mp 6692 8440 7741
mp 2550 8441 2082
refl 7782
law 8443
subst 8196 7782 17 8442 8444
subst 8195 17 7782 8445 8031
subst 8039 17 7779 8192 8446
subst 7792 7795 6637 8036 8447
* 5 112
* 1 8449
* 112 234
* 5 8451
* 1 8452
* 234 375
* 112 8454
* 5 8455
* 1 8456
* 5 7843
* 1 8458
* 5 127
* 1 8460
* 127 234
* 5 8462
* 1 8463
* 127 8454
* 5 8465
* 1 8466
* 127 375
* 5 8468
* 1 8469
+ 8467 8470
+ 8464 8471
+ 8461 8472
+ 8459 8473
+ 8457 8474
+ 8453 8475
+ 8450 8476
= 1 7791
+ 8457 8459
+ 8453 8479
+ 8450 8480
+ 8473 8481
* 17 8454
* 5 8483
* 375 337
* 234 8485
* 17 8486
* 5 8487
* 234 337
* 17 8489
* 5 8490
+ 8488 8491
+ 8484 8492
+ 5647 8493
* 17 127
* 5 8495
* 17 8468
* 5 8497
* 127 8485
* 17 8499
* 5 8500
* 127 337
* 17 8502
* 5 8503
+ 8501 8504
+ 8498 8505
+ 8496 8506
+ 8494 8507
= 8508 1
+ 8459 8472
+ 8457 8510
+ 8453 8511
+ 8450 8512
+ 8461 8513
+ 8504 8493
+ 8501 8515
+ 8498 8516
+ 8496 8517
+ 5647 8518
= 8519 1
+ 8461 8512
+ 8450 8521
+ 5647 8517
+ 8496 8523
+ 8496 1
= 8524 8525
= 8523 1
+ 8461 8511
+ 8453 8528
+ 5647 8516
+ 8498 8530
+ 8498 1
= 8531 8532
= 8530 1
+ 8461 8510
+ 8457 8535
+ 5647 8515
+ 8501 8537
+ 8501 1
= 8538 8539
+ 8504 1
+ 5647 8541
+ 5647 1
+ 8504 8543
= 8542 8544
* 17 7843
+ 8546 8
+ 8546 1
+ 5 8548
= 8547 8549
all 8550
spec 34 8461 2082
spec 8551 8459 8552
spec 8545 8472 8553
refl 8536
law 8555
subst 8540 8535 8474 8554 8556
+ 5647 8539
+ 8501 8543
= 8558 8559
spec 8551 8457 8552
spec 8560 8510 8561
subst 8534 8536 8475 8557 8562
refl 8529
law 8564
subst 8533 8528 8475 8563 8565
+ 5647 8532
+ 8498 8543
= 8567 8568
spec 8551 8453 8552
spec 8569 8511 8570
subst 8527 8529 8476 8566 8571
refl 8522
law 8573
subst 8526 8521 8476 8572 8574
+ 5647 8525
+ 8496 8543
= 8576 8577
spec 8551 8450 8552
spec 8578 8512 8579
subst 8520 8522 8477 8575 8580
+ 8472 8481
+ 8461 8582
+ 8493 8507
+ 5647 8584
= 8585 8543
= 8584 1
+ 8459 8471
+ 8457 8588
+ 8453 8589
+ 8450 8590
+ 8464 8591
+ 8504 8492
+ 8501 8593
+ 8498 8594
+ 8496 8595
+ 8484 8596
= 8597 1
+ 8464 8590
+ 8450 8599
+ 8484 8595
+ 8496 8601
= 8602 8525
= 8601 1
+ 8464 8589
+ 8453 8605
+ 8484 8594
+ 8498 8607
= 8608 8532
= 8607 1
+ 8464 8588
+ 8457 8611
+ 8484 8593
+ 8501 8613
= 8614 8539
+ 8484 8541
+ 8484 1
+ 8504 8617
= 8616 8618
* 112 8485
* 17 8620
+ 8621 8
+ 8621 1
+ 5 8623
= 8622 8624
all 8625
spec 34 8464 2082
spec 8626 8459 8627
spec 8619 8471 8628
refl 8612
law 8630
subst 8615 8611 8510 8629 8631
+ 8484 8539
+ 8501 8617
= 8633 8634
spec 8626 8457 8627
spec 8635 8588 8636
subst 8610 8612 8511 8632 8637
refl 8606
law 8639
subst 8609 8605 8511 8638 8640
+ 8484 8532
+ 8498 8617
= 8642 8643
spec 8626 8453 8627
spec 8644 8589 8645
subst 8604 8606 8512 8641 8646
refl 8600
law 8648
subst 8603 8599 8512 8647 8649
+ 8484 8525
+ 8496 8617
= 8651 8652
spec 8626 8450 8627
spec 8653 8590 8654
subst 8598 8600 8513 8650 8655
+ 8471 8481
+ 8464 8657
+ 8492 8507
+ 8484 8659
= 8660 8617
= 8659 1
+ 8459 8470
+ 8457 8663
+ 8453 8664
+ 8450 8665
+ 8467 8666
+ 8504 8491
+ 8501 8668
+ 8498 8669
+ 8496 8670
+ 8488 8671
= 8672 1
+ 8467 8665
+ 8450 8674
+ 8488 8670
+ 8496 8676
= 8677 8525
= 8676 1
+ 8467 8664
+ 8453 8680
+ 8488 8669
+ 8498 8682
= 8683 8532
= 8682 1
+ 8467 8663
+ 8457 8686
+ 8488 8668
+ 8501 8688
= 8689 8539
+ 8488 8541
+ 8488 1
+ 8504 8692
= 8691 8693
* 337 298
* 375 8695
* 112 8696
* 17 8697
+ 8698 8
+ 8698 1
+ 5 8700
= 8699 8701
all 8702
spec 34 8467 2082
spec 8703 8459 8704
spec 8694 8470 8705
refl 8687
law 8707
subst 8690 8686 8588 8706 8708
+ 8488 8539
+ 8501 8692
= 8710 8711
spec 8703 8457 8704
spec 8712 8663 8713
subst 8685 8687 8589 8709 8714
refl 8681
law 8716
subst 8684 8680 8589 8715 8717
+ 8488 8532
+ 8498 8692
= 8719 8720
spec 8703 8453 8704
spec 8721 8664 8722
subst 8679 8681 8590 8718 8723
refl 8675
law 8725
subst 8678 8674 8590 8724 8726
+ 8488 8525
+ 8496 8692
= 8728 8729
spec 8703 8450 8704
spec 8730 8665 8731
subst 8673 8675 8591 8727 8732
+ 8470 8481
+ 8467 8734
+ 8491 8507
+ 8488 8736
= 8737 8692
= 8736 1
+ 8470 8480
+ 8450 8740
+ 8491 8506
+ 8496 8742
= 8743 8525
= 8742 1
+ 8470 8479
+ 8453 8746
+ 8491 8505
+ 8498 8748
= 8749 8532
= 8748 1
+ 8470 8459
+ 8457 8752
+ 8491 8504
+ 8501 8754
= 8755 8539
+ 8491 1
+ 1 8491
= 8757 8758
spec 15 8470 2082
spec 8759 8459 8760
refl 8753
law 8762
subst 8756 8752 8663 8761 8763
+ 8491 8539
+ 8501 8757
= 8765 8766
* 375 298
* 112 8768
* 17 8769
+ 8770 8
+ 8770 1
+ 5 8772
= 8771 8773
all 8774
spec 34 8470 2082
spec 8775 8457 8776
spec 8767 8459 8777
subst 8751 8753 8664 8764 8778
refl 8747
law 8780
subst 8750 8746 8664 8779 8781
+ 8491 8532
+ 8498 8757
= 8783 8784
spec 8775 8453 8776
spec 8785 8479 8786
subst 8745 8747 8665 8782 8787
refl 8741
law 8789
subst 8744 8740 8665 8788 8790
+ 8491 8525
+ 8496 8757
= 8792 8793
spec 8775 8450 8776
spec 8794 8480 8795
subst 8739 8741 8666 8791 8796
refl 8735
law 8798
subst 8738 8734 8666 8797 8799
+ 8492 1
+ 8488 8757
= 8801 8802
+ 8698 5
+ 8804 1
= 8805 8699
all 8806
spec 23 8467 2082
spec 8807 8470 8808
spec 8803 8481 8809
subst 8662 8735 8667 8800 8810
subst 8662 8667 8591 8733 8811
refl 8658
law 8813
subst 8661 8657 8591 8812 8814
+ 8493 1
+ 8484 8801
= 8816 8817
+ 8621 5
+ 8819 1
= 8820 8622
all 8821
spec 23 8464 2082
spec 8822 8471 8823
spec 8818 8481 8824
subst 8587 8658 8592 8815 8825
subst 8587 8592 8513 8656 8826
refl 8583
law 8828
subst 8586 8582 8513 8827 8829
+ 8494 1
+ 5647 8816
= 8831 8832
+ 8546 5
+ 8834 1
= 8835 8547
all 8836
spec 23 8461 2082
spec 8837 8472 8838
spec 8833 8481 8839
subst 8509 8583 8514 8830 8840
subst 8509 8514 8477 8581 8841
+ 8473 7783
+ 8494 7790
= 8844 8831
= 7790 1
+ 8450 8459
* 7592 8847
+ 8496 8504
* 7475 8849
= 8850 1
+ 8453 8457
+ 8847 8852
+ 8498 8501
+ 8849 8854
= 8855 1
+ 8459 8852
+ 8450 8857
+ 8504 8854
+ 8496 8859
= 8860 8525
= 8859 1
+ 8459 8457
+ 8453 8863
+ 8504 8501
+ 8498 8865
= 8866 8532
+ 1 8504
= 8541 8868
spec 15 8459 2082
spec 8869 8457 8870
refl 8864
law 8872
subst 8867 8863 8479 8871 8873
+ 8504 8532
+ 8498 8541
= 8875 8876
* 234 298
* 112 8878
* 17 8879
+ 8880 8
+ 8880 1
+ 5 8882
= 8881 8883
all 8884
spec 34 8459 2082
spec 8885 8453 8886
spec 8877 8457 8887
subst 8862 8864 8480 8874 8888
refl 8858
law 8890
subst 8861 8857 8480 8889 8891
+ 8849 1
+ 8496 8541
= 8893 8894
* 17 8451
+ 8896 5
+ 8897 1
+ 8896 8
= 8898 8899
all 8900
spec 23 8450 2082
spec 8901 8459 8902
spec 8895 8852 8903
subst 8856 8858 8481 8892 8904
* 51 8847
* 234 8847
+ 8906 8907
* 51 8849
* 375 8849
+ 8909 8910
= 8911 1
+ 8847 8907
+ 8849 8910
= 8914 8893
= 8910 1
* 234 8450
* 234 8459
+ 8917 8918
* 375 8496
* 375 8504
+ 8920 8921
= 8922 1
+ 8453 8918
+ 8498 8921
= 8925 8532
= 8921 1
* 234 8458
* 1 8928
* 375 8503
* 5 8930
= 8931 59
= 8930 1
* 234 7843
* 5 8934
* 375 8502
* 17 8936
= 8937 70
= 8936 1
* 8451 375
* 8468 1
* 127 5635
= 8941 8942
* 5681 1
* 234 59
= 8944 8945
all 8946
spec 86 112 2082
spec 8947 234 8948
spec 8943 375 8949
* 234 112
* 8951 375
* 375 127
* 8953 337
= 8954 6301
spec 5662 112 5663
refl 8952
law 8957
subst 8955 8951 8451 8956 8958
= 1 8954
* 8953 1
* 127 1
* 375 8962
= 8961 8963
spec 5699 112 5700
spec 8964 375 8965
subst 8960 8952 8934 8966 8958
subst 8939 8952 8940 8959 8967
subst 8939 8940 8455 8950 8968
refl 8935
law 8970
subst 8938 8934 8455 8969 8971
* 5668 7843
spec 5673 7843 5679
* 5681 7843
* 5683 8502
* 1 8502
= 8976 8977
refl 8975
law 8979
subst 8978 5681 5668 5687 8980
= 1 8976
spec 5694 7843 5701
subst 8982 8975 8928 8983 8980
subst 8933 8975 8973 8981 8984
subst 8933 8973 8935 8974 8985
subst 8933 8935 8456 8972 8986
refl 8929
law 8988
subst 8932 8928 8456 8987 8989
* 1 234
* 8991 8458
* 6321 1
* 5 5635
= 8993 8994
spec 86 1 2082
spec 85 234 8996
spec 8995 8458 8997
* 234 1
* 8999 8458
* 6329 8503
* 1 8503
= 9001 9002
spec 5662 1 5663
refl 9000
law 9005
subst 9003 8999 8991 9004 9006
= 1 9001
* 6329 1
* 375 59
= 9009 9010
spec 5699 1 5700
spec 9011 8458 9012
subst 9008 9000 8918 9013 9006
subst 8927 9000 8992 9007 9014
subst 8927 8992 8929 8998 9015
subst 8927 8929 8457 8990 9016
refl 8924
law 9018
subst 8926 8918 8457 9017 9019
+ 1 8921
= 8922 9021
= 8920 1
* 234 8449
* 1 9024
* 375 8495
* 5 9026
= 9027 59
= 9026 1
* 5 8951
* 17 8953
= 9031 70
refl 9030
law 9033
subst 9032 8951 8451 8956 9034
* 5668 112
spec 5673 112 5679
* 5681 112
* 5683 127
* 1 127
= 9039 9040
refl 9038
law 9042
subst 9041 5681 5668 5687 9043
= 1 9039
spec 5694 112 5701
subst 9045 9038 9024 9046 9043
subst 9029 9038 9036 9044 9047
subst 9029 9036 9030 9037 9048
subst 9029 9030 8452 9035 9049
refl 9025
law 9051
subst 9028 9024 8452 9050 9052
* 8991 8449
spec 8995 8449 8997
* 8999 8449
* 6329 8495
* 1 8495
= 9057 9058
refl 9056
law 9060
subst 9059 8999 8991 9004 9061
= 1 9057
spec 9011 8449 9012
subst 9063 9056 8917 9064 9061
subst 9023 9056 9054 9062 9065
subst 9023 9054 9025 9055 9066
subst 9023 9025 8453 9053 9067
refl 8919
law 9069
subst 9022 8917 8453 9068 9070
subst 8923 8924 8852 9020 9071
* 375 8525
+ 8920 5635
= 9073 9074
* 337 8
+ 5695 5634
= 9076 9077
all 9078
spec 74 234 2082
spec 9079 8450 9080
spec 9075 8459 9081
subst 8916 8919 8852 9072 9082
refl 8913
law 9084
subst 8915 8907 8852 9083 9085
+ 1 8910
= 8911 9087
= 8909 1
* 51 8450
* 51 8459
+ 9090 9091
* 51 8496
* 51 8504
+ 9093 9094
= 9095 1
+ 8450 9091
+ 8496 9094
= 9098 8525
spec 56 8459 2082
refl 9097
law 9101
subst 9099 9091 8459 9100 9102
+ 1 9094
= 9095 9104
spec 56 8450 2082
refl 9092
law 9107
subst 9105 9090 8450 9106 9108
subst 9096 9097 8847 9103 9109
* 51 8525
+ 9093 55
= 9111 9112
* 51 8
+ 238 55
= 9114 9115
all 9116
spec 74 51 2082
spec 9117 8450 9118
spec 9113 8459 9119
subst 9089 9092 8847 9110 9120
refl 8908
law 9122
subst 9088 8906 8847 9121 9123
subst 8912 8913 8853 9086 9124
spec 7987 8847 7988
subst 8851 8908 8853 9125 9126
subst 8851 8853 8481 8905 9127
* 7592 7782
* 7475 7789
= 9130 7985
= 7789 1
* 1 6321
+ 64 9133
* 9134 112
* 5 6323
+ 5651 9136
* 9137 127
= 9138 1
* 64 112
* 9133 112
+ 9140 9141
* 5651 127
* 9136 127
+ 9143 9144
= 9145 1
+ 8450 9141
+ 8496 9144
= 9148 8525
= 9144 1
* 6321 112
* 1 9151
* 6323 127
* 5 9153
= 9154 59
= 9153 1
* 5 5658
* 337 127
* 17 9158
= 9159 70
spec 6315 112 6316
refl 9157
law 9162
subst 9160 5658 7843 9161 9163
spec 6326 112 6327
subst 9156 9157 8458 9164 9165
refl 9152
law 9167
subst 9155 9151 8458 9166 9168
* 9136 1
* 5 6324
= 9170 9171
spec 85 6321 8996
spec 9172 112 9173
subst 9150 9152 8459 9169 9174
refl 9147
law 9176
subst 9149 9141 8459 9175 9177
+ 1 9144
= 9145 9179
* 5651 1
* 5 70
= 9181 9182
spec 85 5 8996
spec 9183 112 9184
refl 9142
law 9186
subst 9180 9140 8450 9185 9187
subst 9146 9147 8847 9178 9188
* 9137 1
+ 9181 9170
= 9190 9191
+ 5653 5
* 9193 1
+ 5717 59
= 9194 9195
all 9196
spec 80 64 2082
spec 9197 9133 9198
spec 9192 112 9199
subst 9139 9142 8847 9189 9200
= 7789 9040
= 7788 1
+ 5 6321
* 9204 1
+ 17 6323
* 9206 5
= 9207 1
+ 59 8993
* 6323 5
+ 69 9210
= 9211 1
+ 64 8993
+ 5651 9210
+ 5651 1
= 9214 9215
= 9210 1
* 5 5661
* 5 337
* 17 9219
= 9220 1
* 64 375
spec 9183 375 9184
* 69 337
= 9224 6301
refl 2551
law 9226
subst 9225 59 64 2251 9227
= 1 9224
spec 5677 1 5678
spec 84 375 9230
subst 9229 2551 9218 9231 9227
subst 9221 2551 9222 9228 9232
subst 9221 9222 9133 9223 9233
* 17 5695
= 9235 70
spec 6315 1 6316
refl 8994
law 9238
subst 9236 5635 5661 9237 9239
spec 6326 1 6327
subst 9217 8994 9218 9240 9241
subst 9217 9218 9133 9234 9242
refl 9213
law 9244
subst 9216 8993 9133 9243 9245
+ 1 9210
= 9211 9247
refl 9209
law 9249
subst 9248 59 64 2251 9250
subst 9212 9213 9134 9246 9251
* 9206 1
+ 70 6324
= 9253 9254
* 135 1
+ 478 59
= 9256 9257
all 9258
spec 80 5 2082
spec 9259 6321 9260
spec 9255 1 9261
subst 9208 9209 9134 9252 9262
= 7788 64
= 6637 1
* 7475 5
* 7546 17
= 9267 1
+ 238 6329
+ 7819 6331
= 9270 1
+ 5 6329
+ 17 6331
= 9273 25
refl 9272
law 9275
subst 9274 6329 6321 6334 9276
+ 1 6331
= 9270 9278
spec 56 5 2082
refl 9269
law 9281
subst 9279 238 5 9280 9282
subst 9271 9272 9204 9277 9283
spec 8021 5 8022
subst 9268 9269 9204 9284 9285
= 6637 2248
refl 377
law 9288
subst 9287 376 7475 7583 9289
subst 9265 9266 9204 9286 9290
refl 7781
law 9292
subst 9264 377 9204 9291 9293
subst 9203 9205 9134 9263 9294
subst 9202 7781 9134 9295 8444
subst 9132 9135 8847 9201 9296
refl 9129
law 9298
subst 9131 7782 8847 9297 9299
* 1 7789
= 7790 9301
refl 7783
law 9303
subst 9302 296 7592 7641 9304
subst 8846 9129 8848 9300 9305
subst 8846 8848 8481 9128 9306
refl 8843
law 9308
subst 8845 7783 8481 9307 9309
+ 1 7790
= 7791 9311
= 7787 1
+ 8461 8464
* 7475 9314
+ 5647 8484
* 7546 9316
= 9317 1
+ 9314 8471
+ 9316 1
+ 5647 8617
= 9320 9321
spec 8837 8464 8838
spec 9322 8471 9323
* 51 9314
* 375 9314
+ 9325 9326
* 51 9316
* 337 9316
+ 9328 9329
= 9330 1
+ 9314 9326
+ 9316 9329
= 9333 9320
= 9329 1
+ 8470 8467
spec 8759 8467 8760
* 375 8461
* 375 8464
+ 9338 9339
* 337 5647
* 337 8484
+ 9341 9342
= 9343 1
+ 8470 9339
+ 8491 9342
= 9346 8757
= 9342 1
* 375 8463
* 1 9349
* 337 8483
* 5 9351
= 9352 59
= 9351 1
* 375 8462
* 5 9355
* 337 8454
* 17 9357
= 9358 70
= 9357 1
* 375 234
* 127 9361
* 337 375
* 234 9363
= 9364 8999
spec 6315 234 6316
refl 9362
law 9367
subst 9365 9361 8454 9366 9368
* 8468 234
* 8489 1
* 234 5634
= 9371 9372
all 9011
spec 86 127 2082
spec 9374 375 9375
spec 9373 234 9376
* 8953 234
* 337 234
* 9379 375
= 9380 5661
spec 6315 127 6316
refl 9378
law 9383
subst 9381 8953 8468 9382 9384
= 1 9380
* 9379 1
* 337 8999
= 9387 9388
spec 6346 127 6347
spec 9389 234 9390
subst 9386 9378 9355 9391 9384
subst 9360 9378 9370 9385 9392
subst 9360 9370 9362 9377 9393
subst 9360 9362 8465 9369 9394
refl 9356
law 9396
subst 9359 9355 8465 9395 9397
* 6321 8462
spec 6326 8462 6327
* 6329 8462
* 6331 8454
* 1 8454
= 9402 9403
refl 9401
law 9405
subst 9404 6329 6321 6334 9406
= 1 9402
spec 6341 8462 6348
subst 9408 9401 9349 9409 9406
subst 9354 9401 9399 9407 9410
subst 9354 9399 9356 9400 9411
subst 9354 9356 8466 9398 9412
refl 9350
law 9414
subst 9353 9349 8466 9413 9415
* 5661 8463
* 9219 1
* 5 5634
= 9418 9419
spec 85 375 8996
spec 9420 8463 9421
* 5635 8463
* 5695 8483
* 1 8483
= 9424 9425
refl 9423
law 9427
subst 9426 5635 5661 9237 9428
= 1 9424
spec 6346 1 6347
spec 5698 8463 9431
subst 9430 9423 9339 9432 9428
subst 9348 9423 9417 9429 9433
subst 9348 9417 9350 9422 9434
subst 9348 9350 8467 9416 9435
refl 9345
law 9437
subst 9347 9339 8467 9436 9438
+ 1 9342
= 9343 9440
= 9341 1
* 375 8460
* 1 9443
* 337 5646
* 5 9445
= 9446 59
= 9445 1
* 5 8953
* 17 9379
= 9450 70
refl 9449
law 9452
subst 9451 8953 8468 9382 9453
* 6321 127
spec 6326 127 6327
* 6329 127
* 6331 234
= 9458 8991
refl 9457
law 9460
subst 9459 6329 6321 6334 9461
= 1 9458
spec 6341 127 6348
subst 9463 9457 9443 9464 9461
subst 9448 9457 9455 9462 9465
subst 9448 9455 9449 9456 9466
subst 9448 9449 8469 9454 9467
refl 9444
law 9469
subst 9447 9443 8469 9468 9470
* 5661 8460
spec 9420 8460 9421
* 5635 8460
* 5695 5646
* 1 5646
= 9475 9476
refl 9474
law 9478
subst 9477 5635 5661 9237 9479
= 1 9475
spec 5698 8460 9431
subst 9481 9474 9338 9482 9479
subst 9442 9474 9472 9480 9483
subst 9442 9472 9444 9473 9484
subst 9442 9444 8470 9471 9485
refl 9340
law 9487
subst 9441 9338 8470 9486 9488
subst 9344 9345 9336 9439 9489
* 337 8543
+ 9341 5634
= 9491 9492
* 298 8
* 298 1
+ 6342 9495
= 9494 9496
all 9497
spec 74 375 2082
spec 9498 8461 9499
spec 9493 8464 9500
subst 9335 9340 9336 9490 9501
subst 9335 9336 8471 9337 9502
refl 9332
law 9504
subst 9334 9326 8471 9503 9505
+ 1 9329
= 9330 9507
= 9328 1
* 51 8461
* 51 8464
+ 9510 9511
* 51 5647
* 51 8484
+ 9513 9514
= 9515 1
+ 8461 9511
+ 5647 9514
= 9518 8543
spec 56 8464 2082
refl 9517
law 9521
subst 9519 9511 8464 9520 9522
+ 1 9514
= 9515 9524
spec 56 8461 2082
refl 9512
law 9527
subst 9525 9510 8461 9526 9528
subst 9516 9517 9314 9523 9529
* 51 8543
+ 9513 55
= 9531 9532
spec 9117 8461 9118
spec 9533 8464 9534
subst 9509 9512 9314 9530 9535
refl 9327
law 9537
subst 9508 9325 9314 9536 9538
subst 9331 9332 9319 9506 9539
spec 8021 9314 8022
subst 9318 9327 9319 9540 9541
subst 9318 9319 8473 9324 9542
* 7475 7779
* 7546 7786
= 9545 8019
= 7786 1
* 1 5668
+ 64 9548
* 9549 127
+ 5651 6297
* 9551 234
= 9552 1
* 64 127
* 9548 127
+ 9554 9555
* 6297 234
+ 5716 9557
= 9558 1
+ 8461 9555
+ 5647 9557
= 9561 8543
= 9557 1
* 5668 127
* 1 9564
* 5670 234
* 5 9566
= 9567 59
= 9566 1
* 234 127
* 5 9570
* 17 9361
= 9572 70
spec 5662 127 5663
refl 9571
law 9575
subst 9573 9570 8462 9574 9576
spec 5673 127 5679
subst 9569 9571 8463 9577 9578
refl 9565
law 9580
subst 9568 9564 8463 9579 9581
* 6297 1
* 5 5671
= 9583 9584
spec 85 5668 8996
spec 9585 127 9586
subst 9563 9565 8464 9582 9587
refl 9560
law 9589
subst 9562 9555 8464 9588 9590
+ 1 9557
= 9558 9592
spec 9183 127 9184
refl 9556
law 9595
subst 9593 9554 8461 9594 9596
subst 9559 9560 9314 9591 9597
* 9551 1
+ 9181 9583
= 9599 9600
spec 9197 9548 9198
spec 9601 127 9602
subst 9553 9556 9314 9598 9603
= 7786 8991
= 7785 1
+ 1 8991
* 5 9607
* 17 9204
= 9609 1
* 5 8991
+ 59 9611
* 17 6321
+ 69 9613
= 9614 1
+ 64 9611
+ 5651 9613
= 9617 9215
= 9613 1
* 64 234
spec 9183 234 9184
= 5639 5661
refl 1539
law 9623
subst 9622 59 64 2251 9624
= 1 5639
spec 84 234 9230
subst 9626 1539 9611 9627 9624
subst 9619 1539 9620 9625 9628
subst 9619 9620 9548 9621 9629
refl 9616
law 9631
subst 9618 9611 9548 9630 9632
+ 1 9613
= 9614 9634
refl 9612
law 9636
subst 9635 59 64 2251 9637
subst 9615 9616 9549 9633 9638
* 112 8
+ 148 478
= 9640 9641
all 9642
spec 74 5 2082
spec 9643 1 9644
spec 72 8991 9645
subst 9610 9612 9549 9639 9646
= 7785 70
= 377 1
* 7592 1
= 9266 1
+ 55 8999
= 9269 1
+ 1 8999
= 9272 8
refl 9654
law 9656
subst 9655 8999 8991 9004 9657
+ 1 6329
= 9269 9659
spec 56 1 2082
refl 9652
law 9662
subst 9660 55 1 9661 9663
subst 9653 9654 9607 9658 9664
spec 7987 1 7988
subst 9651 9652 9607 9665 9666
= 377 64
refl 6634
law 9669
subst 9668 296 7592 7641 9670
subst 9649 9650 9607 9667 9671
refl 7778
law 9673
subst 9648 6634 9607 9672 9674
subst 9606 9608 9549 9647 9675
subst 9605 7778 9549 9676 8191
subst 9547 9550 9314 9604 9677
refl 9544
law 9679
subst 9546 7779 9314 9678 9680
* 1 7786
= 7787 9682
refl 7780
law 9684
subst 9683 376 7475 7583 9685
subst 9313 9544 9315 9681 9686
subst 9313 9315 8473 9543 9687
refl 7784
law 9689
subst 9312 7780 8473 9688 9690
subst 7792 8843 8482 9310 9691
subst 7792 8482 8477 8842 9692
subst 8478 7784 8477 9693 9690
* 5 8454
* 1 9695
+ 9696 9133
+ 9548 9697
+ 64 9698
+ 112 127
* 9699 9700
* 17 8485
* 5 9702
+ 9703 9136
+ 6297 9704
+ 5651 9705
+ 127 234
* 9706 9707
= 9708 1
+ 8450 8461
+ 9710 8512
+ 8496 5647
+ 9712 8517
= 9713 1
+ 9712 1
= 9715 8577
spec 8901 8461 8902
spec 9716 8512 9717
subst 9714 8522 8477 8575 9718
* 64 9700
* 9698 9700
+ 9720 9721
* 5651 9707
* 9705 9707
+ 9723 9724
= 9725 1
+ 9710 9721
+ 9712 9724
= 9728 9715
= 9724 1
+ 8453 8464
+ 9731 8589
+ 8498 8484
+ 9733 8594
= 9734 1
+ 9733 1
= 9736 8643
* 112 8489
* 17 9738
+ 9739 5
+ 9740 1
+ 9739 8
= 9741 9742
all 9743
spec 23 8453 2082
spec 9744 8464 9745
spec 9737 8589 9746
subst 9735 8606 8512 8641 9747
* 9548 9700
* 9697 9700
+ 9749 9750
* 6297 9707
* 9704 9707
+ 9752 9753
= 9754 1
+ 9731 9750
+ 9733 9753
= 9757 9736
= 9753 1
+ 8457 8467
+ 9760 8663
+ 8501 8488
+ 9762 8668
= 9763 1
+ 9762 1
= 9765 8711
* 234 8695
* 112 9767
* 17 9768
+ 9769 5
+ 9770 1
+ 9769 8
= 9771 9772
all 9773
spec 23 8457 2082
spec 9774 8467 9775
spec 9766 8663 9776
subst 9764 8687 8589 8709 9777
* 9696 9700
* 9133 9700
+ 9779 9780
* 9703 9707
* 9136 9707
+ 9782 9783
= 9784 1
+ 9760 9780
+ 9762 9783
= 9787 9765
= 9783 1
* 9133 127
+ 9141 9790
* 9136 234
+ 9144 9792
= 9793 1
+ 8459 9790
+ 8504 9792
= 9796 8541
= 9792 1
* 1 9455
* 6323 234
* 5 9800
= 9801 59
= 9800 1
subst 9803 9449 8469 9454 9456
refl 9799
law 9805
subst 9802 9455 8469 9804 9806
spec 9172 127 9173
subst 9798 9799 8470 9807 9808
refl 9795
law 9810
subst 9797 9790 8470 9809 9811
+ 1 9792
= 9793 9813
refl 9791
law 9815
subst 9814 9141 8459 9175 9816
subst 9794 9795 8663 9812 9817
* 9136 128
+ 9144 9170
= 9819 9820
* 112 298
* 17 9822
* 9823 8
* 9823 5
* 9823 1
+ 9825 9826
= 9824 9827
all 9828
spec 74 9133 2082
spec 9829 112 9830
spec 9821 127 9831
subst 9789 9791 8663 9818 9832
refl 9786
law 9834
subst 9788 9780 8663 9833 9835
+ 1 9783
= 9784 9837
= 9782 1
* 9696 112
* 9696 127
+ 9840 9841
* 9703 127
* 9703 234
+ 9843 9844
= 9845 1
+ 8457 9841
+ 8501 9844
= 9848 8539
= 9844 1
* 9695 127
* 1 9851
* 9702 234
* 5 9853
= 9854 59
= 9853 1
* 8454 127
* 5 9857
* 8485 234
* 17 9859
= 9860 70
= 9859 1
* 234 8468
* 375 8489
= 9864 1
* 8462 375
* 8454 1
* 234 5635
= 9867 9868
spec 9374 234 9375
spec 9869 375 9870
* 9570 375
* 9361 337
= 9873 6301
refl 9872
law 9875
subst 9874 9570 8462 9574 9876
= 1 9873
* 9361 1
* 375 8999
= 9879 9880
spec 5699 127 5700
spec 9881 375 9882
subst 9878 9872 9863 9883 9876
subst 9865 9872 9866 9877 9884
subst 9865 9866 8465 9871 9885
* 234 8953
* 375 9379
= 9888 5635
refl 9887
law 9890
subst 9889 8953 8468 9382 9891
* 8485 1
* 375 5634
= 9893 9894
spec 5699 375 5700
spec 9895 127 9896
subst 9862 9887 9863 9892 9897
subst 9862 9863 8465 9886 9898
refl 9858
law 9900
subst 9861 9857 8465 9899 9901
* 9702 1
* 17 9893
= 9903 9904
spec 5677 8454 5678
spec 9905 127 9906
subst 9856 9858 8466 9902 9907
refl 9852
law 9909
subst 9855 9851 8466 9908 9910
* 9703 1
* 5 9903
= 9912 9913
spec 85 9695 8996
spec 9914 127 9915
subst 9850 9852 8467 9911 9916
refl 9847
law 9918
subst 9849 9841 8467 9917 9919
+ 1 9844
= 9845 9921
= 9843 1
* 9695 112
* 1 9924
* 9702 127
* 5 9926
= 9927 59
= 9926 1
* 8454 112
* 5 9930
* 8485 127
* 17 9932
= 9933 70
= 9932 1
* 234 5658
* 375 9158
= 9937 5635
refl 9936
law 9939
subst 9938 5658 7843 9161 9940
spec 9895 112 9896
subst 9935 9936 8934 9941 9942
subst 9935 8934 8455 8969 9943
refl 9931
law 9945
subst 9934 9930 8455 9944 9946
spec 9905 112 9906
subst 9929 9931 8456 9947 9948
refl 9925
law 9950
subst 9928 9924 8456 9949 9951
spec 9914 112 9915
subst 9923 9925 8457 9952 9953
refl 9842
law 9955
subst 9922 9840 8457 9954 9956
subst 9846 9847 9760 9920 9957
* 9703 128
+ 9843 9912
= 9959 9960
* 112 8695
* 17 9962
* 9963 8
* 9963 5
* 9963 1
+ 9965 9966
= 9964 9967
all 9968
spec 74 9696 2082
spec 9969 112 9970
spec 9961 127 9971
subst 9839 9842 9760 9958 9972
refl 9781
law 9974
subst 9838 9779 9760 9973 9975
subst 9785 9786 9761 9836 9976
* 9704 1
+ 9912 9170
= 9978 9979
+ 9963 5
* 9981 1
+ 9966 59
= 9982 9983
all 9984
spec 80 9696 2082
spec 9985 9133 9986
spec 9980 9700 9987
subst 9759 9781 9761 9977 9988
subst 9759 9761 8589 9778 9989
refl 9756
law 9991
subst 9758 9750 8589 9990 9992
+ 1 9753
= 9754 9994
= 9752 1
* 9548 112
+ 9997 9555
* 6297 127
+ 9999 9557
= 10000 1
+ 8453 9555
+ 8498 9557
= 10003 8532
refl 10002
law 10005
subst 10004 9555 8464 9588 10006
= 10000 9592
= 9999 1
* 1 9036
* 5670 127
* 5 10011
= 10012 59
= 10011 1
subst 10014 9030 8452 9035 9037
refl 10010
law 10016
subst 10013 9036 8452 10015 10017
spec 9585 112 9586
subst 10009 10010 8453 10018 10019
refl 9998
law 10021
subst 10008 9997 8453 10020 10022
subst 10001 10002 9731 10007 10023
* 6297 128
+ 9999 9583
= 10025 10026
* 17 7912
* 10028 8
* 10028 5
* 10028 1
+ 10030 10031
= 10029 10032
all 10033
spec 74 9548 2082
spec 10034 112 10035
spec 10027 127 10036
subst 9996 9998 9731 10024 10037
refl 9751
law 10039
subst 9995 9749 9731 10038 10040
subst 9755 9756 9732 9993 10041
* 9705 1
+ 9583 9978
= 10043 10044
+ 10028 5
* 10046 1
+ 10031 59
= 10047 10048
all 10049
spec 80 9548 2082
spec 10050 9697 10051
spec 10045 9700 10052
subst 9730 9751 9732 10042 10053
subst 9730 9732 8512 9748 10054
refl 9727
law 10056
subst 9729 9721 8512 10055 10057
+ 1 9724
= 9725 10059
= 9723 1
+ 9140 9554
+ 9143 5716
= 10063 1
+ 8450 9554
+ 8496 5716
= 10066 8525
refl 10065
law 10068
subst 10067 9554 8461 9594 10069
+ 1 5716
= 10063 10071
refl 10062
law 10073
subst 10072 9140 8450 9185 10074
subst 10064 10065 9710 10070 10075
* 5651 128
+ 9143 9181
= 10077 10078
* 5653 8
* 5653 5
+ 10081 5717
= 10080 10082
all 10083
spec 74 64 2082
spec 10084 112 10085
spec 10079 127 10086
subst 10061 10062 9710 10076 10087
refl 9722
law 10089
subst 10060 9720 9710 10088 10090
subst 9726 9727 9711 10058 10091
* 9706 1
+ 9181 10043
= 10093 10094
spec 9197 9698 9198
spec 10095 9700 10096
subst 9709 9722 9711 10092 10097
subst 9709 9711 8477 9719 10098
* 9699 233
* 9706 1686
= 10101 10093
+ 1 234
= 3443 10103
spec 15 127 2082
spec 10104 112 10105
refl 10100
law 10107
subst 10102 233 9700 10106 10108
* 1 1686
= 7776 10110
= 7775 1
* 9204 9607
* 9206 9204
= 10114 1
+ 9549 9697
+ 9551 1
+ 6297 1
+ 5651 10118
= 10117 10119
+ 9193 1
+ 5653 8
= 10121 10122
all 10123
spec 23 64 2082
spec 10124 9548 10125
spec 10120 9697 10126
* 6321 9607
+ 9608 10128
* 6323 9204
+ 9609 10130
= 10131 1
+ 9549 10128
+ 9551 10130
= 10134 10117
= 10130 1
+ 9133 9696
+ 9136 1
+ 1 9136
= 10138 10139
spec 15 9133 2082
spec 10140 9696 10141
* 6321 8991
+ 8993 10143
* 6323 6321
+ 9210 10145
= 10146 1
+ 9133 10143
+ 9136 10145
= 10149 10138
= 10145 1
* 5 9403
* 5 8485
* 17 10153
= 10154 1
* 64 8454
spec 9183 8454 9184
* 59 8454
* 69 8485
* 1 8485
= 10159 10160
refl 10158
law 10162
subst 10161 59 64 2251 10163
= 1 10159
spec 84 8454 9230
subst 10165 10158 10152 10166 10163
subst 10155 10158 10156 10164 10167
subst 10155 10156 9696 10157 10168
* 375 8991
* 5 10170
* 337 6321
* 17 10172
= 10173 70
= 10172 1
* 1 9361
* 5 9363
= 10177 59
refl 10176
law 10179
subst 10178 9361 8454 9366 10180
* 5661 234
spec 9420 234 9421
* 5635 234
* 5695 375
= 10185 5661
refl 10184
law 10187
subst 10186 5635 5661 9237 10188
= 1 10185
spec 5698 234 9431
subst 10190 10184 10170 10191 10188
subst 10175 10184 10182 10189 10192
subst 10175 10182 10176 10183 10193
subst 10175 10176 9403 10181 10194
refl 10171
law 10196
subst 10174 10170 9403 10195 10197
spec 6326 8991 6327
subst 10151 10171 10152 10198 10199
subst 10151 10152 9696 10169 10200
refl 10148
law 10202
subst 10150 10143 9696 10201 10203
+ 1 10145
= 10146 10205
refl 10144
law 10207
subst 10206 8993 9133 9243 10208
subst 10147 10148 10137 10204 10209
* 6323 8
+ 9210 6324
= 10211 10212
* 9822 8
* 9822 5
* 9822 1
+ 10215 10216
= 10214 10217
all 10218
spec 74 6321 2082
spec 10219 1 10220
spec 10213 8991 10221
subst 10136 10144 10137 10210 10222
subst 10136 10137 9697 10142 10223
refl 10133
law 10225
subst 10135 10128 9697 10224 10226
+ 1 10130
= 10131 10228
refl 10129
law 10230
subst 10229 9608 9549 9647 10231
subst 10132 10133 10116 10227 10232
spec 9255 9607 9261
subst 10115 10129 10116 10233 10234
subst 10115 10116 9699 10127 10235
* 9204 6634
* 9206 377
= 10238 9253
refl 10237
law 10240
subst 10239 6634 9607 9672 10241
* 1 377
= 7775 10243
refl 6635
law 10245
subst 10244 377 9204 9291 10246
subst 10112 10237 10113 10242 10247
subst 10112 10113 9699 10236 10248
refl 6636
law 10250
subst 10111 6635 9699 10249 10251
subst 7777 10100 9701 10109 10252
subst 7777 9701 8477 10099 10253
subst 7777 8477 7784 9694 10254
subst 7777 7784 6637 8448 10255
mp 6638 7774 10256
mp 6633 2082 10257
intro 10258
gen 10259
mp 5582 5583 10260
intro 10261
dne 10262
mp 6601 2082 10263
intro 10264
gen 10265
mp 5582 5583 10266
intro 10267
dne 10268
mp 6567 2082 10269
intro 10270
gen 10271
mp 5582 5583 10272
intro 10273
dne 10274
intro 10275
intro 10276
intro 10277
gen 10278
gen 10279
gen 10280
gen 10281
gen 10282
mp 1724 6542 10283
intro 10284
mp 1211 2082 2082
intro 10286
intro 10287
mp 1213 2082 10288
intro 10289
dne 10290
spec 1106 112 2082
mp 1034 10292 2082
intro 10293
mp 1108 10291 10294
= 2257 112
= 5644 127
* 127 112
* 10298 337
= 10299 234
* 9570 298
= 10301 375
* 9361 327
= 10303 1
= 1 337
= 2397 1122
imp 10306 89
all 10307
imp 10308 89
+ 1127 327
= 17 10310
imp 10311 89
all 10312
imp 10313 89
imp 10314 89
imp 10309 10315
imp 10316 89
imp 10317 89
imp 1118 10318
imp 10319 89
imp 10320 89
imp 252 10321
imp 10322 89
imp 10323 89
all 10324
imp 10325 89
imp 10326 89
all 10327
imp 10328 89
= 2559 2283
imp 10330 89
all 10331
imp 10332 89
+ 2288 253
= 17 10334
imp 10335 89
all 10336
imp 10337 89
imp 10338 89
imp 10333 10339
imp 10340 89
imp 10341 89
imp 2280 10342
imp 10343 89
imp 10344 89
imp 252 10345
imp 10346 89
imp 10347 89
all 10348
imp 10349 89
imp 10350 89
all 10351
imp 10352 89
= 374 2283
imp 10354 89
all 10355
imp 10356 89
+ 2288 112
= 17 10358
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 10357 10363
imp 10364 89
imp 10365 89
imp 2280 10366
imp 10367 89
imp 10368 89
imp 252 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
imp 10374 89
all 10375
imp 10376 89
= 337 1
imp 10377 10378
imp 10353 10379
= 374 2421
imp 10381 89
all 10382
imp 10383 89
+ 2426 112
= 17 10385
imp 10386 89
all 10387
imp 10388 89
imp 10389 89
imp 10384 10390
imp 10391 89
imp 10392 89
imp 2418 10393
imp 10394 89
imp 10395 89
imp 252 10396
imp 10397 89
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
all 10402
imp 10403 89
imp 10404 104
imp 2632 10405
all 10406
spec 1441 253 2082
spec 10407 375 10408
spec 10380 17 10409
mp 10329 10410 2082
mp 1147 10411 2082
refl 375
law 10413
subst 10305 375 17 10412 10414
* 8991 327
= 10416 112
= 1 375
= 2259 1159
imp 10419 89
all 10420
imp 10421 89
+ 1164 298
= 17 10423
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
imp 10422 10428
imp 10429 89
imp 10430 89
imp 1155 10431
imp 10432 89
imp 10433 89
imp 252 10434
imp 10435 89
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
= 374 1122
imp 10443 89
all 10444
imp 10445 89
+ 1127 112
= 17 10447
imp 10448 89
all 10449
imp 10450 89
imp 10451 89
imp 10446 10452
imp 10453 89
imp 10454 89
imp 1118 10455
imp 10456 89
imp 10457 89
imp 252 10458
imp 10459 89
imp 10460 89
all 10461
imp 10462 89
imp 10463 89
all 10464
imp 10465 89
= 375 1
imp 10466 10467
imp 10329 10468
imp 10377 104
imp 2470 10470
all 10471
spec 1441 327 2082
spec 10472 234 10473
spec 10469 5 10474
mp 10442 10475 2082
mp 1184 10476 2082
refl 234
law 10478
subst 10418 234 5 10477 10479
* 70 327
= 10481 112
= 1097 1513
imp 10483 89
all 10484
imp 10485 89
+ 1518 337
= 17 10487
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
imp 10486 10492
imp 10493 89
imp 10494 89
imp 1510 10495
imp 10496 89
imp 10497 89
imp 252 10498
imp 10499 89
imp 10500 89
all 10501
imp 10502 89
imp 10503 89
all 10504
imp 10505 89
= 2259 1478
imp 10507 89
all 10508
imp 10509 89
+ 1483 298
= 17 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10510 10516
imp 10517 89
imp 10518 89
imp 1475 10519
imp 10520 89
imp 10521 89
imp 252 10522
imp 10523 89
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
= 234 1
imp 7678 10531
imp 10530 10532
= 374 1159
imp 10534 89
all 10535
imp 10536 89
+ 1164 112
= 17 10538
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
imp 10537 10543
imp 10544 89
imp 10545 89
imp 1155 10546
imp 10547 89
imp 10548 89
imp 252 10549
imp 10550 89
imp 10551 89
all 10552
imp 10553 89
imp 10554 89
all 10555
imp 10556 89
imp 10557 104
imp 1184 10558
all 10559
spec 1441 337 2082
spec 10560 127 10561
spec 10533 1 10562
mp 10506 10563 2082
imp 734 292
all 10565
all 10566
* 373 5
s 10568
= 336 10569
imp 10570 89
all 10571
imp 10572 89
* 1 10569
+ 10574 127
= 17 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10573 10580
imp 10581 89
imp 10582 89
imp 10567 10583
imp 10584 89
imp 10585 89
imp 252 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
+ 327 337
= 1109 10595
+ 1 127
+ 1 298
= 10597 10598
= 127 298
imp 10599 10600
= 10103 13
= 234 5
imp 10602 10603
all 10604
spec 46 112 2082
spec 10605 337 10606
spec 10601 327 10607
+ 253 127
= 10609 1
+ 253 298
= 1 10611
refl 10595
law 10613
subst 10612 10595 253 2082 10614
subst 10610 253 10595 10615 2082
mp 10596 10608 10616
subst 10594 112 337 10617 2082
mp 2223 10564 10618
subst 2237 127 1 10619 2239
subst 10482 1 127 10620 2082
subst 10417 5 234 10480 10621
subst 10304 17 375 10415 10622
intro 10623
mp 1186 2082 2082
intro 10625
intro 10626
mp 1188 2082 10627
intro 10628
dne 10629
mp 1186 10624 10630
intro 10631
mp 403 2082 2082
intro 10633
intro 10634
mp 1188 2082 10635
intro 10636
dne 10637
mp 403 10632 10638
intro 10639
mp 1189 2082 2082
intro 10641
intro 10642
mp 1191 2082 10643
intro 10644
dne 10645
mp 1189 10640 10646
intro 10647
mp 1184 2082 2082
intro 10649
intro 10650
mp 1191 2082 10651
intro 10652
dne 10653
mp 1184 10648 10654
intro 10655
mp 1192 2082 2082
intro 10657
intro 10658
mp 1194 2082 10659
intro 10660
dne 10661
mp 1192 10656 10662
intro 10663
mp 1147 2082 2082
intro 10665
intro 10666
mp 1194 2082 10667
intro 10668
dne 10669
mp 1147 10664 10670
intro 10671
mp 1195 2082 2082
intro 10673
intro 10674
mp 1197 2082 10675
intro 10676
dne 10677
mp 1195 10672 10678
intro 10679
mp 1110 2082 2082
intro 10681
intro 10682
mp 1197 2082 10683
intro 10684
dne 10685
mp 1110 10680 10686
intro 10687
mp 1198 10688 2082
mp 10302 2082 10689
intro 10690
gen 10691
mp 1200 2082 10692
intro 10693
dne 10694
mp 10300 2082 10695
intro 10696
gen 10697
mp 1203 2082 10698
intro 10699
dne 10700
mp 10297 2082 10701
intro 10702
gen 10703
mp 1206 2082 10704
intro 10705
dne 10706
mp 10296 2082 10707
intro 10708
gen 10709
mp 1209 10295 10710
intro 10711
dne 10712
intro 10713
intro 10714
intro 10715
intro 10716
intro 10717
gen 10718
gen 10719
gen 10720
gen 10721
gen 10722
gen 10723
gen 10724
mp 1454 10285 10725
intro 10726
= 336 6451
imp 10728 89
all 10729
imp 10730 89
+ 6456 127
= 17 10732
imp 10733 89
all 10734
imp 10735 89
imp 10736 89
imp 10731 10737
imp 10738 89
imp 10739 89
imp 6449 10740
imp 10741 89
imp 10742 89
imp 252 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 6476 104
imp 10751 10752
all 10753
all 10754
imp 1441 10755
all 10756
imp 1341 104
imp 1282 10758
all 10759
all 10760
ind 1441
spec 1343 5 2082
mp 1282 10763 2082
subst 4926 51 1 6437 10764
intro 10765
intro 10766
gen 10767
gen 10768
mp 10761 10762 10769
= 17 527
imp 10771 89
imp 403 10772
imp 10773 89
imp 10774 89
all 10775
= 169 299
imp 10777 89
all 10778
imp 10779 89
imp 10780 292
all 10781
all 10782
* 3436 5
s 10784
= 374 10785
imp 10786 89
all 10787
imp 10788 89
* 1 10785
+ 10790 112
= 17 10791
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 10789 10796
imp 10797 89
imp 10798 89
imp 10783 10799
imp 10800 89
imp 10801 89
imp 252 10802
imp 10803 89
imp 10804 89
all 10805
imp 10806 89
imp 10807 89
all 10808
imp 10809 89
= 5 789
imp 10811 89
imp 2174 10812
imp 10813 89
imp 10814 89
all 10815
imp 10816 89
imp 10810 10817
spec 1412 17 2082
spec 10818 5 10819
mp 10751 10820 2082
= 17 789
imp 10822 89
imp 2174 10823
imp 10824 89
imp 10825 89
all 10826
= 336 10785
imp 10828 89
all 10829
imp 10830 89
+ 10790 127
= 17 10832
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 10831 10837
imp 10838 89
imp 10839 89
imp 10783 10840
imp 10841 89
imp 10842 89
imp 252 10843
imp 10844 89
imp 10845 89
all 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
= 169 1043
imp 10852 89
all 10853
imp 10854 89
imp 10855 292
all 10856
all 10857
* 3820 5
s 10859
= 374 10860
imp 10861 89
all 10862
imp 10863 89
* 1 10860
+ 10865 112
= 17 10866
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
imp 10864 10871
imp 10872 89
imp 10873 89
imp 10858 10874
imp 10875 89
imp 10876 89
imp 252 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10882 89
all 10883
imp 10884 89
= 5 6634
imp 10886 89
imp 2550 10887
imp 10888 89
imp 10889 89
all 10890
imp 10891 89
imp 10885 10892
spec 1412 112 2082
spec 10893 5 10894
mp 10851 10895 2082
= 7794 1
mp 10822 2082 2082
intro 10898
intro 10899
mp 10824 2082 10900
intro 10901
dne 10902
subst 2229 17 789 10903 2231
= 7794 6634
imp 2550 4926
imp 326 10906
imp 2736 104
imp 1820 10908
all 10909
spec 10910 5 2082
spec 10907 1 10911
= 112 786
imp 10913 89
imp 365 10914
mp 365 2082 2082
intro 10916
intro 10917
mp 10915 2082 10918
intro 10919
dne 10920
mp 365 10912 10921
mp 2174 2082 2082
intro 10923
intro 10924
mp 10824 2082 10925
intro 10926
dne 10927
mp 2174 10922 10928
refl 786
law 10930
subst 10905 5 1 10929 10931
subst 10897 789 17 10904 10932
mp 10913 2082 2082
intro 10934
intro 10935
mp 10915 2082 10936
intro 10937
dne 10938
subst 5643 786 17 10933 10939
mp 4171 2082 10940
intro 10941
gen 10942
mp 10827 10896 10943
intro 10944
dne 10945
mp 37 2082 10946
intro 10947
gen 10948
mp 10776 10821 10949
intro 10950
dne 10951
intro 10952
intro 10953
gen 10954
gen 10955
intro 10956
gen 10957
mp 10757 10770 10958
mp 1442 10727 10959
intro 10960
imp 10776 89
= 112 789
imp 10963 89
imp 2174 10964
imp 10965 89
imp 10966 89
all 10967
imp 10968 89
s 7794
= 7 10970
imp 10971 89
all 10972
imp 10973 89
* 1 10970
+ 10975 5
= 112 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10974 10981
imp 10982 89
imp 10983 89
all 10984
= 234 265
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 263 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
all 10995
spec 559 5 2082
spec 10996 1 10997
spec 557 112 10998
= 127 6634
imp 11000 89
imp 2550 11001
imp 11002 89
imp 11003 89
all 11004
imp 11005 89
spec 11004 1 2082
= 127 245
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 243 11012
imp 11013 89
= 375 265
imp 11015 89
all 11016
imp 11017 89
imp 11018 89
imp 263 11019
imp 11020 89
= 375 284
imp 11022 89
all 11023
imp 11024 89
imp 11025 89
imp 282 11026
imp 11027 89
imp 11021 11028
imp 369 11029
all 11030
all 11031
= 169 378
imp 11033 89
all 11034
imp 11035 89
+ 383 17
= 127 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 89
imp 11032 11045
imp 11046 89
imp 11047 89
imp 11014 11048
imp 11049 89
imp 11050 89
all 11051
imp 11052 89
spec 2172 17 2082
s 7819
= 237 11055
imp 11056 89
all 11057
imp 11058 89
* 1 11055
+ 11060 51
= 112 11061
imp 11062 89
all 11063
imp 11064 89
imp 11065 89
imp 11059 11066
imp 11067 89
* 276 127
s 11069
= 275 11070
imp 11071 89
all 11072
imp 11073 89
* 1 11070
+ 11075 273
= 234 11076
imp 11077 89
all 11078
imp 11079 89
imp 11080 89
imp 11074 11081
imp 11082 89
imp 962 11083
imp 1372 11084
all 11085
all 11086
imp 11087 10984
imp 11088 89
imp 11089 89
imp 11068 11090
imp 11091 89
spec 11051 5 2082
mp 11068 2082 2082
= 7 607
imp 11095 89
all 11096
imp 11097 89
* 1 607
+ 11099 5
= 375 11100
imp 11101 89
all 11102
imp 11103 89
imp 11104 89
imp 11098 11105
imp 11106 89
+ 10569 1
* 3095 234
s 11109
= 11108 11110
imp 11111 89
all 11112
imp 11113 89
* 1 11110
+ 11115 10568
= 375 11116
imp 11117 89
all 11118
imp 11119 89
imp 11120 89
imp 11114 11121
imp 11122 89
imp 11107 11123
imp 3966 11124
* 276 375
s 11126
= 275 11127
imp 11128 89
all 11129
imp 11130 89
* 1 11127
+ 11132 273
= 337 11133
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
imp 11131 11138
imp 11139 89
imp 749 11140
imp 10855 11141
all 11142
spec 11143 5 2082
spec 11125 1 11144
= 2266 338
imp 11146 89
all 11147
imp 11148 89
= 2404 5
imp 11150 89
all 11151
imp 11152 89
= 374 5
imp 11154 89
all 11155
imp 11156 89
imp 11153 11157
imp 3933 11158
imp 108 4179
imp 2051 11160
all 11161
spec 125 6 2082
spec 11162 375 11163
spec 11159 376 11164
mp 1372 11165 2082
spec 102 375 2082
mp 11149 11166 11167
mp 6446 11145 11168
mp 962 11169 2082
intro 11170
intro 11171
gen 11172
gen 11173
mp 11087 2082 11174
mp 10983 11175 2082
intro 11176
mp 11089 11094 11177
intro 11178
mp 11092 11093 11179
intro 11180
mp 11053 11054 11181
intro 11182
mp 2174 2082 11183
+ 1377 1
* 1643 17
s 11186
= 11185 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 1376
= 112 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
= 336 11187
imp 11201 89
all 11202
imp 11203 89
+ 11192 127
= 112 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
* 3436 112
s 11213
= 297 11214
imp 11215 89
all 11216
imp 11217 89
* 1 11214
+ 11219 234
= 127 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11218 11225
imp 11226 89
= 7 11214
imp 11228 89
all 11229
imp 11230 89
+ 11219 5
= 127 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
imp 11231 11237
imp 11238 89
imp 11239 5643
imp 11227 11240
* 3820 127
s 11242
= 169 11243
imp 11244 89
all 11245
imp 11246 89
* 1 11243
+ 11248 17
= 234 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11247 11254
imp 11255 89
= 7 11243
imp 11257 89
all 11258
imp 11259 89
+ 11248 5
= 234 11261
imp 11262 89
all 11263
imp 11264 89
imp 11265 89
imp 11260 11266
imp 11267 89
imp 11268 104
imp 11256 11269
all 11270
= 169 607
imp 11272 89
all 11273
imp 11274 89
+ 11099 17
= 375 11276
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
imp 11275 11281
imp 11282 89
imp 11107 104
imp 11283 11284
all 11285
all 11286
= 337 685
imp 11288 89
all 11289
imp 11290 89
imp 11291 89
imp 683 11292
imp 11293 89
= 337 835
imp 11295 89
all 11296
imp 11297 89
imp 11298 89
imp 834 11299
imp 11300 89
imp 11301 104
imp 11294 11302
all 11303
all 11304
all 11305
spec 848 17 2082
spec 11306 5 11307
spec 11287 335 11308
spec 11271 112 11309
spec 11241 789 11310
mp 11212 11311 2082
= 297 296
imp 11313 89
all 11314
imp 11315 89
= 2365 376
imp 11317 89
all 11318
imp 11319 89
s 7797
= 7 11321
imp 11322 89
all 11323
imp 11324 89
* 1 11321
+ 11326 5
= 127 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
+ 378 1
= 11335 11214
imp 11336 89
all 11337
imp 11338 89
+ 11219 377
= 127 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
imp 11339 11345
imp 11346 89
imp 11334 11347
imp 11320 11348
imp 6446 11084
all 11350
spec 11351 127 2082
spec 11349 1 11352
spec 92 335 2082
mp 11316 11353 11354
mp 10983 11355 2082
mp 11200 11312 11356
mp 10963 11184 11357
intro 11358
mp 10966 11007 11359
intro 11360
mp 11006 2082 11361
intro 11362
gen 11363
mp 10985 10999 11364
intro 11365
dne 11366
intro 11367
mp 1356 2082 2082
intro 11369
intro 11370
mp 1358 2082 11371
intro 11372
dne 11373
mp 1356 11368 11374
intro 11375
mp 994 2082 2082
intro 11377
intro 11378
mp 1358 2082 11379
intro 11380
dne 11381
mp 994 11376 11382
intro 11383
mp 1359 2082 2082
intro 11385
intro 11386
mp 1361 2082 11387
intro 11388
dne 11389
mp 1359 11384 11390
intro 11391
mp 252 2082 2082
intro 11393
intro 11394
mp 1361 2082 11395
intro 11396
dne 11397
mp 252 11392 11398
intro 11399
mp 1362 11400 2082
mp 10969 2082 11401
intro 11402
gen 11403
mp 1364 2082 11404
intro 11405
dne 11406
mp 10962 2082 11407
intro 11408
gen 11409
mp 1367 2082 11410
intro 11411
dne 11412
intro 11413
gen 11414
gen 11415
mp 1413 10961 11416
intro 11417
= 5 51
= 17 51
= 336 11055
imp 11421 89
all 11422
imp 11423 89
+ 11060 127
= 112 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
= 7 11055
imp 11433 89
all 11434
imp 11435 89
+ 11060 5
= 112 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11436 11442
imp 11443 89
imp 11444 2235
imp 11432 11445
s 7822
= 169 11447
imp 11448 89
all 11449
imp 11450 89
* 1 11447
+ 11452 17
= 127 11453
imp 11454 89
all 11455
imp 11456 89
imp 11457 89
imp 11451 11458
imp 11459 89
= 7 11447
imp 11461 89
all 11462
imp 11463 89
+ 11452 5
= 127 11465
imp 11466 89
all 11467
imp 11468 89
imp 11469 89
imp 11464 11470
imp 11471 89
imp 11472 104
imp 11460 11473
all 11474
= 375 685
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 683 11480
imp 11481 89
= 375 835
imp 11483 89
all 11484
imp 11485 89
imp 11486 89
imp 834 11487
imp 11488 89
imp 11489 104
imp 11482 11490
all 11491
all 11492
all 11493
spec 848 5 2082
spec 11494 1 11495
spec 846 0 11496
spec 11475 17 11497
spec 11446 51 11498
mp 1329 11499 2082
mp 252 11500 2082
intro 11501
mp 1329 2082 2082
intro 11503
intro 11504
mp 1331 2082 11505
intro 11506
dne 11507
mp 1329 11502 11508
intro 11509
mp 443 2082 2082
intro 11511
intro 11512
mp 1331 2082 11513
intro 11514
dne 11515
mp 443 11510 11516
intro 11517
mp 1332 2082 2082
intro 11519
intro 11520
mp 1334 2082 11521
intro 11522
dne 11523
mp 1332 11518 11524
intro 11525
mp 1334 2082 11395
intro 11527
dne 11528
mp 252 11526 11529
intro 11530
mp 1335 11531 2082
mp 11420 2082 11532
intro 11533
gen 11534
mp 1337 2082 11535
intro 11536
dne 11537
mp 11419 2082 11538
intro 11539
gen 11540
mp 1340 2082 11541
intro 11542
dne 11543
intro 11544
gen 11545
mp 1344 11418 11546
intro 11547
imp 204 89
spec 780 1 2082
spec 779 5 11550
mp 11549 11551 2082
mp 186 2082 11552
intro 11553
dne 11554
intro 11555
gen 11556
gen 11557
mp 1317 11548 11558
intro 11559
imp 440 1231
= 2 17
imp 11562 89
all 11563
imp 11564 89
= 1233 234
imp 326 1291
imp 11567 89
imp 11568 89
imp 11566 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
imp 11565 11583
imp 11584 89
imp 11561 11585
imp 11586 89
* 55 51
= 11588 1
+ 0 5
= 11590 5
+ 0 17
= 11592 17
= 11588 5
= 374 0
imp 11595 89
all 11596
imp 11597 89
imp 11598 1231
= 2 112
imp 11600 89
all 11601
imp 11602 89
= 1233 375
imp 1070 1291
imp 11605 89
imp 11606 89
imp 11604 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
imp 11618 89
all 11619
imp 11620 89
imp 11603 11621
imp 11622 89
imp 11599 11623
imp 11624 89
imp 11594 11625
imp 1402 11626
imp 455 11627
imp 1437 11628
imp 11593 11629
= 1233 112
= 336 0
imp 11632 89
all 11633
imp 11634 89
imp 11635 1231
= 2 127
imp 11637 89
all 11638
imp 11639 89
= 1233 337
imp 1796 1291
imp 11642 89
imp 11643 89
imp 11641 11644
imp 11645 89
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
all 11650
imp 11651 89
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
all 11656
imp 11657 89
imp 11640 11658
imp 11659 89
imp 11636 11660
imp 11661 89
imp 1284 11662
imp 403 11663
imp 1282 11664
imp 5333 11665
imp 11631 11666
all 11667
+ 0 127
= 11669 127
= 297 0
imp 11671 89
all 11672
imp 11673 89
imp 11674 1231
= 1233 298
imp 1503 1291
imp 11677 89
imp 11678 89
imp 11676 11679
imp 11680 89
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 11687 89
all 11688
imp 11689 89
imp 11690 89
all 11691
imp 11692 89
imp 2190 11693
imp 11694 89
imp 11675 11695
imp 11696 89
imp 1284 11697
imp 2174 11698
imp 1282 11699
imp 1258 11700
imp 11670 11701
all 11702
all 11703
= 2365 0
imp 11705 89
all 11706
imp 11707 89
imp 11708 1231
= 2 375
imp 11710 89
all 11711
imp 11712 89
= 1233 327
imp 2688 1291
imp 11715 89
imp 11716 89
imp 11714 11717
imp 11718 89
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
imp 11728 89
all 11729
imp 11730 89
imp 11713 11731
imp 11732 89
imp 11709 11733
imp 11734 89
imp 1284 11735
imp 403 11736
imp 1282 11737
imp 326 11738
imp 11566 11739
all 11740
all 11741
all 11742
= 1097 0
imp 11744 89
all 11745
imp 11746 89
imp 11747 1102
= 2 337
imp 11749 89
all 11750
imp 11751 89
= 1233 253
imp 1282 1190
imp 11754 89
imp 11755 89
imp 1147 11756
imp 11757 89
imp 11758 89
imp 11753 11759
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
imp 11770 89
all 11771
imp 11772 89
imp 11752 11773
imp 11774 89
imp 11748 11775
imp 11776 89
imp 1096 11777
imp 403 11778
imp 1282 11779
imp 1070 11780
imp 11604 11781
all 11782
all 11783
all 11784
all 11785
spec 5548 0 5549
spec 11786 51 11787
spec 11743 5 11788
spec 11704 1 11789
spec 11668 51 11790
spec 11630 1 11791
spec 3 5 2082
mp 11591 11792 11793
mp 987 11794 2082
mp 455 11795 2082
mp 987 11796 2082
* 238 51
= 11798 1
= 11798 52
refl 11588
law 11801
subst 11800 55 1 9661 11802
subst 11799 52 1 5565 11803
mp 11589 11797 11804
mp 11587 2082 11805
intro 11806
gen 11807
mp 1030 5261 11808
intro 11809
dne 11810
gen 11811
mp 1313 11560 11812
intro 11813
spec 181 375 2082
= 2266 5
imp 11816 89
all 11817
imp 11818 89
= 2259 5
imp 11820 89
all 11821
imp 11822 89
imp 11819 11823
imp 2263 11824
= 2397 17
imp 11826 89
all 11827
imp 11828 89
= 2397 5
imp 11830 89
all 11831
imp 11832 89
imp 108 11833
imp 11829 11834
all 11835
spec 125 376 2082
spec 11836 234 11837
spec 11825 375 11838
mp 1101 11839 2082
mp 1108 11840 10294
mp 5468 11815 11841
intro 11842
dne 11843
intro 11844
mp 1103 2082 11845
imp 2736 4287
imp 11847 89
imp 11848 89
imp 2712 11849
imp 11850 89
imp 11851 89
imp 2688 11852
imp 11853 89
imp 11854 89
imp 2664 11855
imp 11856 89
imp 11857 89
all 11858
imp 11859 89
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
all 11864
imp 11865 89
spec 1208 112 2082
imp 2552 89
imp 2550 11868
imp 11869 89
imp 11870 89
imp 1538 11871
imp 11872 89
imp 11873 89
imp 2526 11874
imp 11875 89
imp 11876 89
imp 2502 11877
imp 11878 89
imp 11879 89
all 11880
imp 11881 89
imp 11882 89
all 11883
imp 11884 89
spec 11864 17 2082
imp 2391 89
imp 2174 11887
imp 11888 89
imp 11889 89
imp 1070 11890
imp 11891 89
imp 11892 89
imp 2389 11893
imp 11894 89
imp 11895 89
imp 2364 11896
imp 11897 89
imp 11898 89
all 11899
imp 11900 89
spec 11883 5 2082
spec 11899 1 2082
mp 1034 2082 2082
mp 1070 2082 2082
mp 1094 2082 2082
mp 1096 10633 2082
intro 11907
mp 1617 11906 11908
intro 11909
mp 1734 11905 11910
intro 11911
mp 1737 11904 11912
intro 11913
mp 1740 11903 11914
intro 11915
mp 11901 11902 11916
intro 11917
mp 11885 11886 11918
intro 11919
mp 11866 11867 11920
intro 11921
intro 11922
mp 1211 11846 11923
intro 11924
intro 11925
intro 11926
intro 11927
intro 11928
intro 11929
gen 11930
gen 11931
gen 11932
gen 11933
gen 11934
gen 11935
gen 11936
mp 1226 11814 11937
intro 11938
imp 1368 89
all 11940
imp 11941 89
imp 1031 11942
all 11943
imp 1341 89
all 11945
imp 11946 89
ind 1031
spec 11945 51 2082
mp 455 11949 2082
intro 11950
mp 11947 11948 11951
imp 6476 89
all 11953
imp 11954 89
spec 11953 58 2082
* 296 112
s 11957
+ 11958 1
= 11959 6451
imp 11960 89
all 11961
imp 11962 89
+ 6456 11957
= 17 11964
imp 11965 89
all 11966
imp 11967 89
imp 11968 89
imp 11963 11969
imp 11970 89
imp 11971 89
imp 6449 11972
imp 11973 89
imp 11974 89
imp 252 11975
imp 11976 89
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
all 11981
imp 11982 89
imp 1402 11983
spec 1027 5 2082
spec 11984 1 11985
mp 987 11986 2082
mp 1025 11956 11987
intro 11988
mp 11955 2082 11989
intro 11990
gen 11991
mp 1030 2082 11992
intro 11993
dne 11994
intro 11995
gen 11996
mp 11944 11952 11997
mp 1032 11939 11998
intro 11999
* 296 127
s 12001
+ 12002 1
= 12003 6451
imp 12004 89
all 12005
imp 12006 89
+ 6456 12001
= 17 12008
imp 12009 89
all 12010
imp 12011 89
imp 12012 89
imp 12007 12013
imp 12014 89
imp 12015 89
imp 6449 12016
imp 12017 89
imp 12018 89
imp 252 12019
imp 12020 89
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
all 12025
imp 12026 89
* 376 234
s 12028
+ 12029 1
= 12030 10785
imp 12031 89
all 12032
imp 12033 89
+ 10790 12028
= 17 12035
imp 12036 89
all 12037
imp 12038 89
imp 12039 89
imp 12034 12040
imp 12041 89
imp 12042 89
imp 10783 12043
imp 12044 89
imp 12045 89
imp 252 12046
imp 12047 89
imp 12048 89
all 12049
imp 12050 89
imp 12051 89
all 12052
imp 12053 89
= 7 604
imp 12055 89
all 12056
imp 12057 89
* 1 604
+ 12059 5
= 375 12060
imp 12061 89
all 12062
imp 12063 89
imp 12064 89
imp 12058 12065
imp 12066 89
imp 12067 272
imp 10780 12068
all 12069
all 12070
imp 12071 89
imp 12042 12072
imp 12073 89
imp 12074 89
all 12075
imp 12076 89
imp 12077 89
all 12078
imp 749 272
imp 10855 12080
all 12081
all 12082
imp 12083 89
imp 10873 12084
imp 12085 89
imp 12086 89
all 12087
imp 12088 89
imp 12089 89
all 12090
imp 12091 89
* 373 17
= 327 908
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 906 12098
imp 12099 89
imp 12100 272
imp 900 12101
all 12102
all 12103
imp 12104 89
imp 896 12105
imp 12106 89
imp 12107 89
all 12108
imp 12109 89
imp 12110 89
all 12111
imp 12112 89
all 12113
all 12114
spec 931 5 2082
spec 12115 1 12116
spec 929 373 12117
spec 12092 12093 12118
* 338 375
s 12120
+ 12121 1
= 12122 10860
imp 12123 89
all 12124
imp 12125 89
+ 10865 12120
= 17 12127
imp 12128 89
all 12129
imp 12130 89
imp 12131 89
imp 12126 12132
imp 12133 89
imp 12134 89
imp 10858 12135
imp 12136 89
imp 12137 89
imp 252 12138
imp 12139 89
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
all 12144
imp 12145 89
* 299 337
s 12147
+ 12148 1
= 12149 4076
imp 12150 89
all 12151
imp 12152 89
+ 4081 12147
= 17 12154
imp 12155 89
all 12156
imp 12157 89
imp 12158 89
imp 12153 12159
imp 12160 89
imp 12161 89
imp 4074 12162
imp 12163 89
imp 12164 89
imp 252 12165
imp 12166 89
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
all 12171
imp 12172 89
= 112 245
imp 12174 89
all 12175
imp 12176 89
imp 12177 89
imp 243 12178
imp 12179 89
= 234 284
imp 12181 89
all 12182
imp 12183 89
imp 12184 89
imp 282 12185
imp 12186 89
imp 10992 12187
imp 10855 12188
all 12189
all 12190
= 112 12127
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12126 12196
imp 12197 89
imp 12198 89
imp 12191 12199
imp 12200 89
imp 12201 89
imp 12180 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
spec 12171 5 2082
spec 12205 1 2082
= 237 11447
imp 12210 89
all 12211
imp 12212 89
+ 11452 51
= 127 12214
imp 12215 89
all 12216
imp 12217 89
imp 12218 89
imp 12213 12219
imp 12220 89
= 456 376
imp 12222 89
all 12223
imp 12224 89
= 456 338
imp 12226 89
all 12227
imp 12228 89
* 51 127
s 12230
= 7 12231
imp 12232 89
all 12233
imp 12234 89
* 1 12231
+ 12236 5
= 234 12237
imp 12238 89
all 12239
imp 12240 89
imp 12241 89
imp 12235 12242
imp 12243 89
imp 12244 11444
imp 12229 12245
spec 12070 0 2082
spec 12246 51 12247
spec 460 234 2082
mp 12225 12248 12249
mp 12221 12250 2082
mp 252 2082 12251
= 5 337
imp 12253 89
* 276 234
s 12255
= 275 12256
imp 12257 89
all 12258
imp 12259 89
* 1 12256
+ 12261 273
= 375 12262
imp 12263 89
all 12264
imp 12265 89
imp 12266 89
imp 12260 12267
imp 12268 89
= 4057 299
imp 12270 89
all 12271
imp 12272 89
= 3096 1043
imp 12274 89
all 12275
imp 12276 89
* 3095 375
s 12278
= 7 12279
imp 12280 89
all 12281
imp 12282 89
* 1 12279
+ 12284 5
= 337 12285
imp 12286 89
all 12287
imp 12288 89
imp 12289 89
imp 12283 12290
imp 12291 89
* 3095 127
s 12293
= 7 12294
imp 12295 89
all 12296
imp 12297 89
* 1 12294
+ 12299 5
= 234 12300
imp 12301 89
all 12302
imp 12303 89
imp 12304 89
imp 12298 12305
imp 12306 89
imp 12292 12307
imp 12277 12308
imp 915 12067
imp 4071 12310
all 12311
spec 12312 6 2082
spec 12309 58 12313
= 3096 6
imp 12315 89
all 12316
imp 12317 89
imp 11157 12318
spec 175 6 2082
spec 12319 337 12320
mp 369 12321 2082
mp 12273 12314 12322
= 374 327
imp 12324 89
all 12325
imp 12326 89
* 373 375
s 12328
= 7 12329
imp 12330 89
all 12331
imp 12332 89
* 1 12329
+ 12334 5
= 337 12335
imp 12336 89
all 12337
imp 12338 89
imp 12339 89
imp 12333 12340
imp 12341 89
= 11108 12279
imp 12343 89
all 12344
imp 12345 89
+ 12284 10568
= 337 12347
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 12346 12352
imp 12353 89
imp 12342 12354
imp 12327 12355
* 276 337
s 12357
= 275 12358
imp 12359 89
all 12360
imp 12361 89
* 1 12358
+ 12363 273
= 298 12364
imp 12365 89
all 12366
imp 12367 89
imp 12368 89
imp 12362 12369
imp 12370 89
imp 915 12371
imp 257 12372
all 12373
spec 12374 5 2082
spec 12356 1 12375
mp 369 12376 2082
all 12312
imp 1917 948
all 12379
all 12380
= 374 1043
imp 12382 89
all 12383
imp 12384 89
imp 842 12342
imp 12385 12386
imp 12381 12387
* 168 327
s 12389
= 7 12390
imp 12391 89
all 12392
imp 12393 89
* 1 12390
+ 12395 5
= 253 12396
imp 12397 89
all 12398
imp 12399 89
imp 12400 89
imp 12394 12401
imp 12402 89
imp 12403 915
imp 1583 12404
all 12405
all 12406
imp 12067 915
imp 4071 12408
imp 12407 12409
all 12410
* 168 253
s 12412
= 7 12413
imp 12414 89
all 12415
imp 12416 89
* 1 12413
+ 12418 5
= 1035 12419
imp 12420 89
all 12421
imp 12422 89
imp 12423 89
imp 12417 12424
imp 12425 89
imp 12426 947
imp 734 12427
all 12428
all 12429
imp 749 947
imp 955 12431
imp 12430 12432
all 12433
all 12434
* 168 1035
s 12436
= 7 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 5
= 1156 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
= 253 742
imp 12451 89
all 12452
imp 12453 89
imp 12454 89
imp 740 12455
imp 12456 89
imp 12450 12457
imp 734 12458
all 12459
all 12460
= 298 861
imp 12462 89
all 12463
imp 12464 89
imp 12465 89
imp 859 12466
imp 12467 89
imp 12468 12403
imp 955 12469
imp 12461 12470
all 12471
all 12472
all 12473
* 168 1156
s 12475
= 7 12476
imp 12477 89
all 12478
imp 12479 89
* 1 12476
+ 12481 5
= 1119 12482
imp 12483 89
all 12484
imp 12485 89
imp 12486 89
imp 12480 12487
imp 12488 89
imp 12489 749
imp 734 12490
all 12491
all 12492
imp 962 12426
imp 955 12494
imp 12493 12495
all 12496
all 12497
all 12498
all 12499
= 1148 940
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 938 12505
imp 12506 89
imp 12507 749
imp 734 12508
all 12509
all 12510
= 1156 742
imp 12512 89
all 12513
imp 12514 89
imp 12515 89
imp 740 12516
imp 12517 89
imp 962 12518
imp 955 12519
imp 12511 12520
all 12521
all 12522
all 12523
all 12524
all 12525
spec 971 234 2082
spec 12526 127 12527
spec 12500 112 12528
spec 12474 17 12529
spec 12435 338 12530
spec 12411 5 12531
spec 12388 1 12532
mp 12378 12533 2082
mp 10780 12534 2082
mp 272 12535 2082
mp 12067 12377 12536
mp 12269 12323 12537
intro 12538
= 25 298
imp 12540 89
all 12541
imp 12542 89
imp 4926 89
imp 12544 11157
imp 121 12545
spec 210 5 2082
spec 12546 337 12547
= 374 6
imp 12549 89
all 12550
imp 12551 89
imp 12552 121
spec 492 5 2082
spec 12553 337 12554
mp 10780 12555 2082
mp 12543 12548 12556
mp 12254 12557 2082
mp 369 12539 12558
mp 291 2082 12559
intro 12560
* 6 17
s 12562
+ 12563 1
s 6
* 12565 127
s 12566
= 12564 12567
imp 12568 89
all 12569
imp 12570 89
* 1 12567
+ 12572 12562
= 234 12573
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 12571 12578
imp 12579 89
subst 4816 5 337 2082 5078
+ 1045 1
* 1921 127
s 12583
= 12582 12584
imp 12585 89
all 12586
imp 12587 89
* 1 12584
+ 12589 1044
= 234 12590
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 12588 12595
imp 12596 89
= 7 6640
imp 12598 89
all 12599
imp 12600 89
* 1 6640
+ 12602 5
= 127 12603
imp 12604 89
all 12605
imp 12606 89
imp 12607 89
imp 12601 12608
imp 12609 89
= 1097 6640
imp 12611 89
all 12612
imp 12613 89
+ 12602 337
= 127 12615
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 12614 12620
imp 12621 89
= 2259 6667
imp 12623 89
all 12624
imp 12625 89
* 1 6667
+ 12627 298
= 234 12628
imp 12629 89
all 12630
imp 12631 89
imp 12632 89
imp 12626 12633
imp 12634 89
= 7 6667
imp 12636 89
all 12637
imp 12638 89
+ 12627 5
= 234 12640
imp 12641 89
all 12642
imp 12643 89
imp 12644 89
imp 12639 12645
imp 12646 89
imp 12647 10378
imp 12635 12648
= 169 6694
imp 12650 89
all 12651
imp 12652 89
* 1 6694
+ 12654 17
= 375 12655
imp 12656 89
all 12657
imp 12658 89
imp 12659 89
imp 12653 12660
imp 12661 89
= 7 6694
imp 12663 89
all 12664
imp 12665 89
+ 12654 5
= 375 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
imp 12666 12672
imp 12673 89
imp 12674 104
imp 12662 12675
all 12676
= 169 12329
imp 12678 89
all 12679
imp 12680 89
+ 12334 17
= 337 12682
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 12681 12687
imp 12688 89
imp 12342 104
imp 12689 12690
all 12691
all 12692
= 298 685
imp 12694 89
all 12695
imp 12696 89
imp 12697 89
imp 683 12698
imp 12699 89
= 298 835
imp 12701 89
all 12702
imp 12703 89
imp 12704 89
imp 834 12705
imp 12706 89
imp 12707 104
imp 12700 12708
all 12709
all 12710
all 12711
spec 848 112 2082
spec 12712 17 12713
spec 12693 337 12714
spec 12677 375 12715
spec 12649 1 12716
* 299 234
s 12718
= 1097 12719
imp 12720 89
all 12721
imp 12722 89
* 1 12719
+ 12724 337
= 375 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
imp 12723 12730
imp 12731 89
= 2259 299
imp 12733 89
all 12734
imp 12735 89
= 2397 1043
imp 12737 89
all 12738
imp 12739 89
* 1043 375
s 12741
= 7 12742
imp 12743 89
all 12744
imp 12745 89
* 1 12742
+ 12747 5
= 337 12748
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 12746 12753
imp 12754 89
imp 12755 12647
imp 12740 12756
spec 12312 337 2082
spec 12757 375 12758
spec 92 338 2082
mp 12736 12759 12760
mp 12732 12761 2082
mp 12622 12717 12762
= 169 648
imp 12764 89
all 12765
imp 12766 89
* 1 648
+ 12768 17
= 234 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
subst 12776 5 337 2082 2082
mp 12610 12763 12777
subst 12597 375 1 12778 2082
subst 12580 337 5 12581 12779
mp 291 2082 12780
intro 12781
mp 12254 12561 12782
intro 12783
dne 12784
intro 12785
intro 12786
gen 12787
gen 12788
mp 10783 2082 12789
mp 12042 12790 2082
intro 12791
mp 12045 12252 12792
intro 12793
mp 12048 12209 12794
intro 12795
mp 12207 12208 12796
intro 12797
intro 12798
mp 12071 2082 2082
intro 12800
intro 12801
mp 12073 2082 12802
intro 12803
dne 12804
mp 12071 12799 12805
intro 12806
mp 12042 2082 2082
intro 12808
intro 12809
mp 12073 2082 12810
intro 12811
dne 12812
mp 12042 12807 12813
intro 12814
mp 12074 12815 2082
mp 12173 2082 12816
intro 12817
gen 12818
mp 12076 2082 12819
intro 12820
dne 12821
mp 12146 2082 12822
intro 12823
gen 12824
mp 12079 12119 12825
intro 12826
dne 12827
intro 12828
mp 896 2082 2082
intro 12830
intro 12831
mp 977 2082 12832
intro 12833
dne 12834
mp 896 12829 12835
intro 12836
mp 975 2082 2082
intro 12838
intro 12839
mp 977 2082 12840
intro 12841
dne 12842
mp 975 12837 12843
intro 12844
mp 978 2082 2082
intro 12846
intro 12847
mp 980 2082 12848
intro 12849
dne 12850
mp 978 12845 12851
intro 12852
mp 980 2082 11395
intro 12854
dne 12855
mp 252 12853 12856
intro 12857
mp 981 12858 2082
mp 12054 2082 12859
intro 12860
gen 12861
mp 983 2082 12862
intro 12863
dne 12864
mp 12027 2082 12865
intro 12866
gen 12867
mp 986 2082 12868
intro 12869
dne 12870
intro 12871
gen 12872
gen 12873
mp 1028 12000 12874
intro 12875
* 373 337
s 12877
= 7 12878
imp 12879 89
all 12880
imp 12881 89
* 1 12878
+ 12883 5
= 298 12884
imp 12885 89
all 12886
imp 12887 89
imp 12888 89
imp 12882 12889
imp 12890 89
imp 12891 89
all 12892
imp 947 89
all 12894
imp 12895 89
= 253 265
imp 12897 89
all 12898
imp 12899 89
imp 12900 89
imp 263 12901
imp 12902 89
imp 12903 89
all 12904
imp 12905 89
all 12906
spec 559 375 2082
spec 12907 234 12908
spec 12896 5 12909
= 169 12878
imp 12911 89
all 12912
imp 12913 89
+ 12883 17
= 298 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12914 12920
imp 12921 89
* 335 298
s 12923
= 7 12924
imp 12925 89
all 12926
imp 12927 89
* 1 12924
+ 12929 5
= 327 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12928 12935
imp 12936 89
* 335 375
s 12938
= 169 12939
imp 12940 89
all 12941
imp 12942 89
* 1 12939
+ 12944 17
= 337 12945
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 12943 12950
imp 12951 89
= 7 12939
imp 12953 89
all 12954
imp 12955 89
+ 12944 5
= 337 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12956 12962
imp 12963 89
imp 12964 104
imp 12952 12965
* 296 337
s 12967
= 169 12968
imp 12969 89
all 12970
imp 12971 89
* 1 12968
+ 12973 17
= 298 12974
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
imp 12972 12979
imp 12980 89
= 7 12968
imp 12982 89
all 12983
imp 12984 89
+ 12973 5
= 298 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12985 12991
imp 12992 89
imp 12993 104
imp 12981 12994
all 12995
* 373 298
s 12997
= 169 12998
imp 12999 89
all 13000
imp 13001 89
* 1 12998
+ 13003 17
= 327 13004
imp 13005 89
all 13006
imp 13007 89
imp 13008 89
imp 13002 13009
imp 13010 89
= 7 12998
imp 13012 89
all 13013
imp 13014 89
+ 13003 5
= 327 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13015 13021
imp 13022 89
imp 13023 104
imp 13011 13024
all 13025
all 13026
= 253 685
imp 13028 89
all 13029
imp 13030 89
imp 13031 89
imp 683 13032
imp 13033 89
= 253 835
imp 13035 89
all 13036
imp 13037 89
imp 13038 89
imp 834 13039
imp 13040 89
imp 13041 104
imp 13034 13042
all 13043
all 13044
all 13045
spec 848 234 2082
spec 13046 127 13047
spec 13027 17 13048
spec 12996 1 13049
spec 12966 5 13050
imp 12937 12964
imp 1577 13052
imp 900 12404
all 13054
spec 13055 17 2082
spec 13053 1 13056
mp 1911 13057 2082
mp 12891 13058 2082
mp 11107 13051 13059
mp 11283 13060 2082
subst 12937 1 5 13061 2082
mp 12922 2082 13062
intro 13063
gen 13064
mp 12893 12910 13065
intro 13066
dne 13067
intro 13068
intro 13069
intro 13070
gen 13071
gen 13072
gen 13073
gen 13074
gen 13075
gen 13076
gen 13077
mp 972 12876 13078
intro 13079
imp 587 508
imp 469 13081
all 13082
+ 234 17
+ 13084 1
= 13085 5
imp 13086 89
all 13087
imp 13088 89
imp 13089 89
imp 13083 13090
imp 13091 89
imp 13092 89
imp 469 13093
imp 13094 89
imp 13095 89
all 13096
+ 1771 1
= 13098 5
imp 13099 89
all 13100
imp 13101 89
imp 13102 89
imp 511 13103
imp 13104 89
imp 13105 89
imp 469 13106
imp 13107 89
imp 13108 89
all 13109
imp 13110 89
spec 521 113 2082
spec 13111 5 13112
imp 947 272
imp 1372 13114
all 13115
all 13116
imp 13117 89
imp 1425 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
imp 915 868
imp 900 13127
all 13128
all 13129
imp 13130 89
all 13131
= 3443 5
imp 13133 89
all 13134
imp 13135 89
imp 4192 508
imp 469 13137
all 13138
= 1104 5
imp 13140 89
all 13141
imp 13142 89
imp 947 868
imp 1372 13144
all 13145
all 13146
imp 13147 89
all 13148
imp 13149 89
imp 13143 13150
imp 13139 13151
imp 469 13152
imp 12403 868
imp 734 13154
all 13155
all 13156
imp 13157 89
all 13158
imp 13159 89
imp 11819 13160
imp 511 13161
imp 469 13162
all 13163
= 1035 742
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 740 13169
imp 13170 89
imp 13171 868
imp 734 13172
all 13173
all 13174
imp 13175 89
all 13176
imp 13177 89
imp 11153 13178
imp 511 13179
imp 469 13180
all 13181
all 13182
spec 881 127 2082
spec 13183 112 13184
spec 13164 17 13185
spec 13153 1 13186
mp 469 13187 2082
mp 13083 13188 2082
= 3443 13084
imp 13190 89
all 13191
imp 13192 89
= 1104 1771
imp 13194 89
all 13195
imp 13196 89
imp 13102 13143
imp 13197 13198
= 2266 17
imp 13200 89
all 13201
imp 13202 89
imp 108 11819
imp 13203 13204
all 13205
spec 125 127 2082
spec 13206 7954 13207
spec 13199 1 13208
= 7954 7954
spec 13191 5 2082
refl 7954
law 13212
mp 13210 13211 13213
intro 13214
mp 13193 13209 13215
mp 13089 13216 2082
mp 13136 13189 13217
imp 12403 272
imp 369 13219
all 13220
all 13221
imp 13222 89
imp 5321 13223
imp 13224 89
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
all 13229
imp 13230 89
= 336 11958
imp 13232 89
all 13233
imp 13234 89
* 1 11958
+ 13236 127
= 5 13237
imp 13238 89
all 13239
imp 13240 89
imp 13241 89
imp 13235 13242
imp 13243 89
= 127 12060
imp 13245 89
all 13246
imp 13247 89
imp 13248 89
imp 12058 13249
imp 13250 89
= 112 12060
imp 13252 89
all 13253
imp 13254 89
imp 13255 89
imp 12058 13256
imp 13257 89
imp 13251 13258
imp 1372 13259
all 13260
all 13261
imp 13262 89
imp 13244 13263
imp 13264 89
imp 13265 89
all 13266
imp 4192 639
imp 469 13268
all 13269
= 8 375
imp 13271 89
all 13272
imp 13273 89
imp 13274 720
imp 469 13275
all 13276
* 376 127
s 13278
= 169 13279
imp 13280 89
all 13281
imp 13282 89
* 1 13279
+ 13284 17
= 5 13285
imp 13286 89
all 13287
imp 13288 89
imp 13289 89
imp 13283 13290
imp 13291 89
= 234 742
imp 13293 89
all 13294
imp 13295 89
imp 13296 89
imp 740 13297
imp 13298 89
imp 13299 756
imp 369 13300
all 13301
all 13302
imp 13303 89
imp 13292 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
imp 504 13309
imp 13277 13310
imp 716 13311
imp 504 591
imp 469 13313
all 13314
= 5 11276
imp 13316 89
all 13317
imp 13318 89
imp 13319 89
imp 11275 13320
imp 13321 89
= 375 908
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
imp 906 13327
imp 13328 89
= 112 908
imp 13330 89
all 13331
imp 13332 89
imp 13333 89
imp 906 13334
imp 13335 89
imp 13329 13336
imp 734 13337
all 13338
all 13339
imp 13340 89
imp 13322 13341
imp 13342 89
imp 13343 89
all 13344
imp 13345 89
imp 587 13346
imp 13315 13347
imp 583 13348
all 13349
spec 772 1 2082
spec 771 5 13351
spec 13350 112 13352
spec 13312 17 13353
mp 465 13354 2082
mp 13270 13355 2082
= 13098 17
imp 13357 89
all 13358
imp 13359 89
= 113 1771
imp 13361 89
all 13362
imp 13363 89
= 128 4357
imp 13365 89
all 13366
imp 13367 89
+ 4357 1
= 13369 5
imp 13370 89
all 13371
imp 13372 89
imp 13373 853
imp 13368 13374
= 3443 17
imp 13376 89
all 13377
imp 13378 89
imp 108 13136
imp 13379 13380
all 13381
spec 125 17 2082
spec 13382 13084 13383
spec 13375 5 13384
+ 17 234
= 13386 13084
spec 13362 234 2082
+ 1 112
= 113 13389
spec 15 17 2082
spec 13390 234 13391
mp 13387 13388 13392
intro 13393
mp 13364 13385 13394
mp 13360 13395 2082
mp 117 13356 13396
= 2365 340
imp 13398 89
all 13399
imp 13400 89
+ 345 375
= 17 13402
imp 13403 89
all 13404
imp 13405 89
imp 13406 89
imp 13401 13407
imp 13408 89
imp 12426 272
imp 331 13410
all 13411
all 13412
imp 13413 89
imp 13409 13414
imp 13415 89
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
all 13420
imp 13421 89
spec 13420 1 2082
imp 947 13258
imp 1372 13424
all 13425
all 13426
imp 13427 89
imp 13244 13428
imp 13429 89
spec 13226 17 2082
mp 13244 2082 2082
= 234 12335
imp 13433 89
all 13434
imp 13435 89
imp 13436 89
imp 12333 13437
imp 13438 89
= 127 12335
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 12333 13444
imp 13445 89
imp 13439 13446
imp 3933 13447
= 234 908
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 906 13453
imp 13454 89
imp 13329 13455
imp 331 13456
all 13457
spec 13458 5 2082
spec 13448 1 13459
mp 1372 13460 2082
* 373 327
s 13462
= 7 13463
imp 13464 89
all 13465
imp 13466 89
* 1 13463
+ 13468 5
= 253 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13467 13474
imp 13475 89
imp 13476 13439
imp 3933 13477
imp 12426 13329
imp 331 13479
all 13480
spec 13481 5 2082
spec 13478 1 13482
mp 1372 13483 2082
mp 947 13484 2082
mp 13251 13461 13485
intro 13486
intro 13487
gen 13488
gen 13489
mp 13427 13432 13490
intro 13491
mp 13430 13431 13492
intro 13493
mp 13228 13423 13494
intro 13495
intro 13496
mp 13262 2082 2082
intro 13498
intro 13499
mp 13264 2082 13500
intro 13501
dne 13502
mp 13262 13497 13503
intro 13504
intro 13432
intro 13506
mp 13264 2082 13507
intro 13508
dne 13509
mp 13244 13505 13510
intro 13511
mp 13265 13512 2082
mp 13422 2082 13513
intro 13514
gen 13515
mp 13267 13397 13516
intro 13517
dne 13518
mp 13231 2082 13519
intro 13520
gen 13521
mp 13132 13218 13522
intro 13523
dne 13524
intro 13525
mp 13089 2082 2082
intro 13527
intro 13528
mp 13091 2082 13529
intro 13530
dne 13531
mp 13089 13526 13532
intro 13533
mp 13083 2082 2082
intro 13535
intro 13536
mp 13091 2082 13537
intro 13538
dne 13539
mp 13083 13534 13540
intro 13541
mp 13092 2082 2082
intro 13543
intro 13544
mp 13094 2082 13545
intro 13546
dne 13547
mp 13092 13542 13548
intro 13549
mp 469 2082 2082
intro 13551
intro 13552
mp 13094 2082 13553
intro 13554
dne 13555
mp 469 13550 13556
intro 13557
mp 13095 13558 2082
mp 13126 2082 13559
intro 13560
gen 13561
mp 13097 13113 13562
intro 13563
dne 13564
gen 13565
gen 13566
gen 13567
gen 13568
mp 932 13080 13569
intro 13570
= 169 127
imp 13572 89
all 13573
imp 13574 89
imp 915 13258
imp 13575 13576
all 13577
all 13578
imp 13579 89
all 13580
imp 13581 89
imp 504 13582
all 13583
spec 13583 5 2082
spec 92 5 2082
mp 5270 13585 13586
intro 13587
= 169 335
imp 13589 89
all 13590
imp 13591 89
imp 13592 13576
all 13593
all 13594
imp 13595 89
all 13596
imp 13597 89
imp 646 13598
imp 13583 13599
all 13600
imp 440 869
all 13602
all 13603
imp 13604 89
all 13605
imp 13606 89
imp 11565 13607
ind 13583
= 0 265
imp 13610 89
all 13611
imp 13612 89
imp 13613 89
imp 263 13614
imp 13615 89
imp 12067 13616
imp 440 13617
all 13618
all 13619
spec 13605 0 2082
spec 181 5 2082
imp 97 11157
imp 11598 13623
spec 11162 0 11163
spec 13624 5 13625
mp 440 13626 2082
spec 97 5 2082
mp 11565 13627 13628
mp 5265 13622 13629
intro 13630
dne 13631
intro 13632
intro 13633
gen 13634
gen 13635
mp 13620 13621 13636
intro 13637
intro 13638
mp 13608 13609 13639
mp 504 2082 2082
= 169 296
imp 13642 89
all 13643
imp 13644 89
imp 947 756
imp 13645 13646
all 13647
all 13648
imp 13649 89
all 13650
imp 13651 89
imp 12342 89
all 13653
imp 915 89
all 13655
imp 13656 89
= 327 265
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 263 13662
imp 13663 89
imp 13664 89
all 13665
imp 13666 89
all 13667
spec 559 234 2082
spec 13668 127 13669
spec 13657 5 13670
imp 12403 13336
imp 991 13672
all 13673
all 13674
imp 13675 89
all 13676
imp 13677 89
* 335 234
s 13679
= 169 13680
imp 13681 89
all 13682
imp 13683 89
* 1 13680
+ 13685 17
= 5 13686
imp 13687 89
all 13688
imp 13689 89
imp 13690 89
imp 13684 13691
imp 13692 89
imp 13455 13336
imp 900 13694
all 13695
all 13696
imp 13697 89
imp 13693 13698
imp 13699 89
imp 13700 89
all 13701
= 59 375
imp 13703 89
all 13704
imp 13705 89
imp 4192 13706
imp 469 13707
all 13708
* 296 375
s 13710
= 169 13711
imp 13712 89
all 13713
imp 13714 89
* 1 13711
+ 13716 17
= 5 13717
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 13715 13722
imp 13723 89
= 375 940
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 938 13729
imp 13730 89
= 112 940
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 938 13736
imp 13737 89
imp 13731 13738
imp 1372 13739
all 13740
all 13741
imp 13742 89
imp 13724 13743
imp 13744 89
imp 13745 89
all 13746
imp 13747 89
imp 4192 13748
imp 13709 13749
imp 2184 13750
= 456 375
imp 13752 89
all 13753
imp 13754 89
= 59 337
imp 13756 89
all 13757
imp 13758 89
imp 504 13759
imp 469 13760
all 13761
= 5 12915
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 12914 13767
imp 13768 89
= 337 12396
imp 13770 89
all 13771
imp 13772 89
imp 13773 89
imp 12394 13774
imp 13775 89
= 112 12396
imp 13777 89
all 13778
imp 13779 89
imp 13780 89
imp 12394 13781
imp 13782 89
imp 13776 13783
imp 734 13784
all 13785
all 13786
imp 13787 89
imp 13769 13788
imp 13789 89
imp 13790 89
all 13791
imp 13792 89
imp 13274 13793
imp 13762 13794
imp 13755 13795
all 13796
= 298 742
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 740 13802
imp 13803 89
imp 13804 756
imp 734 13805
all 13806
all 13807
imp 13808 89
imp 730 13809
imp 13810 89
imp 13811 89
all 13812
imp 13813 89
imp 504 13814
imp 723 13815
imp 716 13816
all 13817
all 13818
spec 772 5 2082
spec 13819 112 13820
spec 13797 17 13821
spec 13751 1 13822
mp 583 13823 2082
= 8 337
imp 13825 89
all 13826
imp 13827 89
imp 13828 13706
imp 469 13829
spec 13830 1 2082
mp 469 13831 2082
imp 13136 108
imp 2095 13833
spec 125 1 2082
spec 124 112 13835
spec 13834 234 13836
mp 587 13837 2082
mp 3623 13838 2082
mp 13274 13832 13839
intro 13840
intro 13841
gen 13842
mp 594 13824 13843
= 2266 127
imp 13845 89
all 13846
imp 13847 89
imp 11153 108
imp 12543 13849
spec 124 375 13835
spec 13850 112 13851
* 335 337
s 13853
= 7 13854
imp 13855 89
all 13856
imp 13857 89
* 1 13854
+ 13859 5
= 298 13860
imp 13861 89
all 13862
imp 13863 89
imp 13864 89
imp 13858 13865
imp 13866 89
= 8 298
imp 13868 89
all 13869
imp 13870 89
imp 13867 13871
= 8 327
imp 13873 89
all 13874
imp 13875 89
imp 947 13876
all 13877
= 8 253
imp 13879 89
all 13880
imp 13881 89
imp 12903 13882
all 13883
all 13884
spec 777 375 2082
spec 13885 234 13886
spec 13878 17 13887
spec 13872 1 13888
mp 12342 13889 2082
mp 13828 13852 13890
mp 13848 13891 2082
mp 587 13844 13892
imp 12426 13738
imp 6446 13894
all 13895
all 13896
imp 13897 89
all 13898
imp 13899 89
spec 13898 1 2082
= 5 234
imp 13902 89
= 374 337
imp 13904 89
all 13905
imp 13906 89
= 375 13016
imp 13908 89
all 13909
imp 13910 89
imp 13911 89
imp 13015 13912
imp 13913 89
= 127 13016
imp 13915 89
all 13916
imp 13917 89
imp 13918 89
imp 13015 13919
imp 13920 89
imp 13914 13921
imp 13907 13922
= 234 12396
imp 13924 89
all 13925
imp 13926 89
imp 13927 89
imp 12394 13928
imp 13929 89
imp 13776 13930
imp 369 13931
all 13932
spec 13933 5 2082
spec 13923 1 13934
mp 900 13935 2082
* 373 253
s 13937
= 7 13938
imp 13939 89
all 13940
imp 13941 89
* 1 13938
+ 13943 5
= 1035 13944
imp 13945 89
all 13946
imp 13947 89
imp 13948 89
imp 13942 13949
imp 13950 89
imp 13951 13914
imp 13907 13952
imp 12450 13776
imp 369 13954
all 13955
spec 13956 5 2082
spec 13953 1 13957
mp 900 13958 2082
mp 12403 13959 2082
mp 13455 13936 13960
intro 13961
spec 12546 234 12547
spec 12553 234 12554
mp 991 13964 2082
mp 3409 13963 13965
mp 13903 13966 2082
mp 900 13962 13967
mp 13336 2082 13968
intro 13969
* 6 298
s 13971
= 169 13972
imp 13973 89
all 13974
imp 13975 89
* 1 13972
+ 13977 17
= 127 13978
imp 13979 89
all 13980
imp 13981 89
imp 13982 89
imp 13976 13983
imp 13984 89
subst 4816 5 234 2082 5078
* 376 327
s 13987
= 7 13988
imp 13989 89
all 13990
imp 13991 89
* 1 13988
+ 13993 5
= 253 13994
imp 13995 89
all 13996
imp 13997 89
imp 13998 89
imp 13992 13999
imp 14000 89
* 338 298
s 14002
= 7 14003
imp 14004 89
all 14005
imp 14006 89
* 1 14003
+ 14008 5
= 127 14009
imp 14010 89
all 14011
imp 14012 89
imp 14013 89
imp 14007 14014
imp 14015 89
= 336 13988
imp 14017 89
all 14018
imp 14019 89
+ 13993 127
= 253 14021
imp 14022 89
all 14023
imp 14024 89
imp 14025 89
imp 14020 14026
imp 14027 89
* 338 253
s 14029
= 297 14030
imp 14031 89
all 14032
imp 14033 89
* 1 14030
+ 14035 234
= 1035 14036
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 14034 14041
imp 14042 89
= 7 14030
imp 14044 89
all 14045
imp 14046 89
+ 14035 5
= 1035 14048
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
imp 14047 14053
imp 14054 89
imp 14055 5643
imp 14043 14056
* 299 1035
s 14058
= 169 14059
imp 14060 89
all 14061
imp 14062 89
* 1 14059
+ 14064 17
= 1156 14065
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 14063 14070
imp 14071 89
= 7 14059
imp 14073 89
all 14074
imp 14075 89
+ 14064 5
= 1156 14077
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14076 14082
imp 14083 89
imp 14084 104
imp 14072 14085
all 14086
* 373 1156
s 14088
= 169 14089
imp 14090 89
all 14091
imp 14092 89
* 1 14089
+ 14094 17
= 1119 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14093 14100
imp 14101 89
= 7 14089
imp 14103 89
all 14104
imp 14105 89
+ 14094 5
= 1119 14107
imp 14108 89
all 14109
imp 14110 89
imp 14111 89
imp 14106 14112
imp 14113 89
imp 14114 104
imp 14102 14115
all 14116
all 14117
= 1148 685
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 683 14123
imp 14124 89
= 1148 835
imp 14126 89
all 14127
imp 14128 89
imp 14129 89
imp 834 14130
imp 14131 89
imp 14132 104
imp 14125 14133
all 14134
all 14135
all 14136
spec 848 327 2082
spec 14137 298 14138
spec 14118 234 14139
spec 14087 112 14140
spec 14057 1 14141
mp 14028 14142 2082
mp 14001 14143 2082
subst 14016 112 1 14144 2082
intro 14145
* 6 253
s 14147
= 169 14148
imp 14149 89
all 14150
imp 14151 89
* 1 14148
+ 14153 17
= 1035 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14152 14159
imp 14160 89
subst 10418 234 5 13986 10479
subst 14161 5 234 14162 2082
mp 14001 14146 14163
subst 13985 234 5 13986 14164
mp 13336 2082 14165
intro 14166
mp 13903 13970 14167
intro 14168
dne 14169
intro 14170
intro 14171
gen 14172
gen 14173
mp 13675 13901 14174
intro 14175
intro 14176
mp 13697 2082 2082
intro 14178
intro 14179
mp 13699 2082 14180
intro 14181
dne 14182
mp 13697 14177 14183
intro 14184
mp 13693 2082 2082
intro 14186
intro 14187
mp 13699 2082 14188
intro 14189
dne 14190
mp 13693 14185 14191
intro 14192
mp 13700 14193 2082
mp 13900 2082 14194
intro 14195
gen 14196
mp 13702 13893 14197
intro 14198
dne 14199
mp 13678 2082 14200
intro 14201
gen 14202
mp 13654 13671 14203
intro 14204
dne 14205
mp 13652 2082 14206
intro 14207
gen 14208
mp 13581 13641 14209
intro 14210
dne 14211
intro 14212
= 25 168
imp 14214 89
all 14215
imp 14216 89
imp 186 108
imp 14217 14218
spec 124 193 13835
spec 14219 17 14220
spec 102 1 2082
mp 102 14221 14222
mp 646 14223 2082
mp 504 14213 14224
intro 14225
intro 14226
gen 14227
mp 13601 13640 14228
mp 13584 13588 14229
intro 14230
intro 14231
intro 14232
gen 14233
gen 14234
gen 14235
gen 14236
mp 882 13571 14237
intro 14238
+ 693 5
= 14240 234
imp 14241 89
all 14242
imp 14243 89
imp 14244 89
imp 834 14245
imp 14246 89
+ 693 17
= 14248 234
imp 14249 89
all 14250
imp 14251 89
imp 14252 89
imp 683 14253
imp 14254 89
= 374 13680
imp 14256 89
all 14257
imp 14258 89
* 13680 1
+ 14260 112
= 14261 375
imp 14262 89
all 14263
imp 14264 89
imp 14265 89
imp 14259 14266
imp 14267 89
= 7 13680
imp 14269 89
all 14270
imp 14271 89
+ 14260 5
= 14273 375
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 14272 14278
imp 14279 89
imp 14280 4926
imp 14268 14281
* 13711 1
+ 14283 17
= 14284 337
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
imp 13715 14289
imp 14290 89
= 7 13711
imp 14292 89
all 14293
imp 14294 89
+ 14283 5
= 14296 337
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14295 14301
imp 14302 89
imp 14303 104
imp 14291 14304
all 14305
= 805 298
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 804 14311
imp 14312 89
= 528 298
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 526 14318
imp 14319 89
imp 14320 104
imp 14313 14321
all 14322
all 14323
spec 824 127 2082
spec 14324 258 14325
spec 14306 5 14326
spec 14282 1 14327
+ 13685 5
= 375 14329
imp 14330 89
all 14331
imp 14332 89
imp 14333 89
imp 14272 14334
imp 14335 89
imp 14336 14280
* 736 1
+ 14338 5
= 14339 337
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 740 14344
imp 14345 89
imp 749 14346
all 14347
= 298 265
imp 14349 89
all 14350
imp 14351 89
imp 14352 89
imp 263 14353
imp 14354 89
= 542 298
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 263 14360
imp 14361 89
imp 14355 14362
all 14363
all 14364
spec 829 127 2082
spec 14365 112 14366
spec 14348 17 14367
spec 14337 5 14368
mp 692 14369 2082
mp 14255 14328 14370
spec 14337 1 14368
mp 842 14372 2082
mp 14247 14371 14373
intro 14374
intro 14375
gen 14376
gen 14377
gen 14378
gen 14379
gen 14380
mp 849 14239 14381
intro 14382
mp 263 2082 2082
intro 14384
intro 14385
mp 271 2082 14386
intro 14387
dne 14388
mp 263 2082 14389
mp 269 2082 2082
intro 14391
intro 14392
mp 271 2082 14393
intro 14394
dne 14395
spec 14250 1 2082
* 651 5
+ 14398 17
= 14399 1
subst 2237 127 265 2082 2239
= 14399 42
= 693 684
spec 66 259 2082
spec 14403 1 14404
refl 542
law 14406
subst 14402 541 264 14405 14407
subst 14400 265 127 14401 14408
mp 543 14397 14409
intro 14410
mp 14252 2082 14411
intro 14412
gen 14413
mp 268 14396 14414
intro 14415
dne 14416
mp 546 14390 14417
intro 14418
intro 14419
gen 14420
gen 14421
gen 14422
gen 14423
mp 830 14383 14424
intro 14425
imp 791 89
all 14427
+ 786 17
= 787 14429
= 10597 13389
imp 14431 5584
spec 10605 17 10606
spec 14432 786 14433
+ 7794 127
= 14435 1
+ 6634 112
+ 7794 112
= 14437 14438
imp 504 4926
imp 121 14440
spec 214 5 2082
spec 14441 1 14442
= 374 296
imp 14444 89
all 14445
imp 14446 89
+ 1376 112
= 14448 375
+ 6634 127
= 14450 375
imp 14451 204
imp 14449 14452
imp 3693 14453
+ 377 127
= 14455 337
+ 8193 234
= 14457 337
imp 14458 204
imp 14456 14459
imp 3830 14460
all 14461
= 2365 299
imp 14463 89
all 14464
imp 14465 89
+ 339 234
= 14467 298
+ 8037 17
= 14469 298
imp 14470 204
imp 14468 14471
imp 14466 14472
all 14473
all 14474
+ 300 112
= 14476 327
* 299 1
+ 14478 17
= 14479 327
imp 14480 204
imp 14477 14481
imp 4712 14482
all 14483
all 14484
all 14485
= 787 253
= 790 253
imp 14488 204
imp 14487 14489
imp 785 14490
all 14491
all 14492
all 14493
all 14494
spec 799 234 2082
spec 14495 127 14496
spec 14486 17 14497
spec 14475 112 14498
spec 14462 1 14499
spec 14454 5 14500
mp 14447 14501 2082
mp 791 14502 2082
mp 788 14503 2082
mp 108 14443 14504
= 14435 375
= 14437 375
imp 14507 504
imp 14506 14508
imp 4355 14509
+ 377 234
= 14511 337
+ 8193 127
= 14513 337
imp 14514 204
imp 14512 14515
imp 4485 14516
all 14517
+ 339 375
= 14519 298
imp 14520 14471
imp 4609 14521
all 14522
all 14523
spec 14486 112 14497
spec 14524 17 14525
spec 14518 5 14526
spec 14510 1 14527
mp 785 14528 2082
mp 788 14529 2082
mp 791 14530 2082
mp 204 14505 14531
subst 4816 5 1 14532 5078
subst 2132 1 5 14533 2137
refl 14429
law 14535
subst 14439 5 1 14534 14536
= 1 14448
refl 790
law 14539
subst 14538 790 234 2082 14540
subst 10467 790 14429 14537 14541
subst 14436 234 14429 14542 2082
mp 14430 14434 14543
mp 4171 2082 14544
intro 14545
gen 14546
mp 14428 2082 14547
intro 14548
dne 14549
mp 37 2082 14550
intro 14551
gen 14552
mp 808 2082 14553
intro 14554
dne 14555
intro 14556
mp 816 2082 2082
intro 14558
intro 14559
mp 818 2082 14560
intro 14561
dne 14562
mp 816 14557 14563
intro 14564
mp 526 2082 2082
intro 14566
intro 14567
mp 818 2082 14568
intro 14569
dne 14570
mp 526 14565 14571
intro 14572
mp 819 14573 2082
intro 14574
mp 809 2082 2082
intro 14576
intro 14577
mp 811 2082 14578
intro 14579
dne 14580
mp 809 14575 14581
intro 14582
mp 804 2082 2082
intro 14584
intro 14585
mp 811 2082 14586
intro 14587
dne 14588
mp 804 14583 14589
intro 14590
mp 812 14591 2082
intro 14592
intro 14593
gen 14594
gen 14595
gen 14596
gen 14597
mp 825 14426 14598
intro 14599
s 14435
+ 14601 1
= 14602 14435
imp 14603 89
all 14604
imp 14605 89
spec 181 787 2082
+ 14448 1
= 14608 14435
imp 14609 89
all 14610
imp 14611 89
= 14602 14448
imp 14613 89
all 14614
imp 14615 89
+ 7797 234
s 14617
+ 14618 1
+ 7793 127
= 14619 14620
imp 14621 89
all 14622
imp 14623 89
+ 14620 1
= 14625 5
imp 14626 89
all 14627
imp 14628 89
= 14619 5
imp 14630 89
all 14631
imp 14632 89
imp 14629 14633
imp 14624 14634
* 338 127
+ 14636 375
s 14637
+ 14638 1
= 14639 17
imp 14640 89
all 14641
imp 14642 89
= 14639 5
imp 14644 89
all 14645
imp 14646 89
imp 108 14647
imp 14643 14648
all 14649
s 787
spec 125 14651 2082
spec 14650 790 14652
spec 14635 787 14653
+ 7794 296
+ 14655 1
= 14656 14448
imp 14657 89
all 14658
imp 14659 89
= 14602 14655
imp 14661 89
all 14662
imp 14663 89
+ 7797 376
= 14619 14665
imp 14666 89
all 14667
imp 14668 89
+ 14665 1
= 14670 5
imp 14671 89
all 14672
imp 14673 89
imp 14674 14633
imp 14669 14675
+ 786 335
spec 14650 14677 14652
spec 14676 790 14678
+ 7794 335
+ 14680 1
= 14681 14655
imp 14682 89
all 14683
imp 14684 89
= 14602 14680
imp 14686 89
all 14687
imp 14688 89
+ 7797 296
= 14619 14690
imp 14691 89
all 14692
imp 14693 89
+ 14690 1
= 14695 5
imp 14696 89
all 14697
imp 14698 89
imp 14699 14633
imp 14694 14700
+ 786 373
spec 14650 14702 14652
spec 14701 14677 14703
= 14651 14702
= 14601 1
imp 14706 14633
spec 110 14651 2082
spec 14707 14702 14708
= 1 14680
addS 786 112
law 14711
refl 14702
law 14713
subst 14710 14702 14651 14712 14714
mp 14705 14709 14715
mp 14689 14704 14716
+ 7794 1
= 14718 7794
imp 14719 89
all 14720
imp 14721 89
+ 7797 1
= 14723 7797
imp 14724 89
all 14725
imp 14726 89
+ 7797 5
= 14695 14728
imp 14729 89
all 14730
imp 14731 89
imp 4187 14732
imp 14727 14733
+ 14636 1
= 14735 14636
imp 14736 89
all 14737
imp 14738 89
+ 14636 17
+ 14740 1
+ 14636 5
= 14741 14742
imp 14743 89
all 14744
imp 14745 89
imp 108 14746
imp 14739 14747
all 14748
+ 12718 1
= 14750 112
imp 14751 89
all 14752
imp 14753 89
+ 12718 17
+ 14755 1
= 14756 135
imp 14757 89
all 14758
imp 14759 89
imp 108 14760
imp 14754 14761
all 14762
all 14763
spec 144 786 2082
spec 14764 786 14765
spec 14749 373 14766
spec 14734 335 14767
spec 92 786 2082
mp 14722 14768 14769
mp 785 14770 2082
mp 14685 14717 14771
mp 14664 14679 14772
+ 1376 1
= 14774 14448
imp 14775 89
all 14776
imp 14777 89
= 14656 1376
imp 14779 89
all 14780
imp 14781 89
= 14670 7793
imp 14783 89
all 14784
imp 14785 89
+ 7793 1
= 14787 5
imp 14788 89
all 14789
imp 14790 89
imp 14791 14674
imp 14786 14792
+ 14636 338
+ 14794 1
= 14795 17
imp 14796 89
all 14797
imp 14798 89
= 14795 5
imp 14800 89
all 14801
imp 14802 89
imp 108 14803
imp 14799 14804
all 14805
spec 125 14677 2082
spec 14806 789 14807
spec 14793 790 14808
* 296 168
+ 14810 1
= 14811 1376
imp 14812 89
all 14813
imp 14814 89
= 14656 14810
imp 14816 89
all 14817
imp 14818 89
* 376 373
= 14670 14820
imp 14821 89
all 14822
imp 14823 89
+ 14820 1
= 14825 5
imp 14826 89
all 14827
imp 14828 89
imp 14829 14674
imp 14824 14830
* 335 6
spec 14806 14832 14807
spec 14831 789 14833
= 14677 14832
= 14655 1
imp 14836 14674
spec 110 14677 2082
spec 14837 14832 14838
= 1 14810
mulS 335 5
law 14841
refl 14832
law 14843
subst 14840 14832 14677 14842 14844
mp 14835 14839 14845
mp 14819 14834 14846
= 14825 377
imp 14848 89
all 14849
imp 14850 89
imp 11157 14851
imp 11320 14852
= 1097 338
imp 14854 89
all 14855
imp 14856 89
+ 6637 1
= 14858 339
imp 14859 89
all 14860
imp 14861 89
imp 108 14862
imp 14857 14863
all 14864
* 299 17
+ 14866 1
= 14867 148
imp 14868 89
all 14869
imp 14870 89
imp 108 14871
imp 3897 14872
all 14873
all 14874
spec 157 335 2082
spec 14875 335 14876
spec 14865 6 14877
spec 14853 1 14878
mp 11316 14879 11354
mp 186 14880 2082
mp 14815 14847 14881
mp 14782 14809 14882
= 790 790
spec 14776 17 2082
mp 14884 14885 14540
intro 14886
mp 14778 14883 14887
mp 14660 14773 14888
mp 14616 14654 14889
= 790 787
= 14448 1
imp 14892 14629
spec 110 790 2082
spec 14893 787 14894
= 1 14435
refl 787
law 14897
subst 14896 787 234 2082 14898
subst 14892 234 787 14899 2082
mp 14891 14895 14900
mp 14612 14890 14901
mp 14606 14607 14902
intro 14903
mp 186 14904 11552
intro 14905
dne 14906
intro 14907
intro 14908
intro 14909
gen 14910
gen 14911
gen 14912
gen 14913
gen 14914
gen 14915
mp 800 14600 14916
intro 14917
imp 2132 89
spec 210 1 2082
spec 209 5 14920
imp 512 504
spec 206 5 2082
spec 14922 1 14923
mp 200 14924 2082
mp 204 14921 14925
imp 4926 121
spec 110 5 2082
spec 14927 1 14928
subst 2132 1 5 2082 2137
mp 104 14929 14930
mp 108 2082 14931
intro 14932
mp 14919 14926 14933
intro 14934
gen 14935
gen 14936
mp 781 14918 14937
intro 14938
+ 5 264
= 14940 127
spec 2093 264 2082
* 5 651
+ 17 14943
= 14944 1
= 25 42
spec 15 5 2082
spec 14946 264 14947
subst 14945 265 127 14401 14948
mp 14941 14942 14949
intro 14950
mp 2095 2082 14951
intro 14952
gen 14953
mp 268 14396 14954
intro 14955
dne 14956
intro 14957
gen 14958
gen 14959
gen 14960
gen 14961
mp 778 14939 14962
intro 14963
* 6 234
s 14965
* 14966 1
* 13680 17
s 14968
= 14967 14969
imp 14970 89
all 14971
imp 14972 89
imp 5049 14973
all 14974
imp 14975 89
all 14976
imp 204 591
imp 469 14978
all 14979
* 6 375
s 14981
* 14982 1
* 12329 17
s 14984
= 14983 14985
imp 14986 89
all 14987
imp 14988 89
imp 646 14989
all 14990
imp 14991 89
all 14992
imp 14993 89
imp 14980 14994
imp 583 14995
spec 665 17 2082
spec 14996 5 14997
mp 716 14998 2082
mp 723 14999 2082
+ 13685 112
= 5 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14259 15006
imp 15007 89
imp 915 13336
imp 900 15009
all 15010
all 15011
imp 15012 89
imp 15008 15013
imp 15014 89
imp 15015 89
all 15016
imp 15017 89
s 14398
* 650 234
+ 15020 17
* 15019 15021
+ 234 15022
= 15023 685
imp 15024 89
all 15025
imp 15026 89
imp 15027 89
imp 683 15028
imp 15029 89
* 13711 112
s 15031
* 13710 337
+ 15033 127
* 15032 15034
+ 337 15035
= 15036 742
imp 15037 89
all 15038
imp 15039 89
imp 15040 89
imp 740 15041
imp 15042 89
imp 749 15043
imp 734 15044
all 15045
all 15046
imp 15047 89
imp 15030 15048
imp 15049 89
s 541
* 258 127
+ 15052 5
* 15051 15053
+ 127 15054
spec 15016 15055 2082
= 25 650
imp 15057 89
all 15058
imp 15059 89
imp 121 12552
spec 175 5 2082
spec 15061 258 15062
= 128 650
imp 15064 89
all 15065
imp 15066 89
imp 13136 121
imp 3592 15068
= 128 17
imp 15070 89
all 15071
imp 15072 89
imp 108 853
imp 15073 15074
all 15075
spec 125 5 2082
spec 15076 112 15077
spec 15069 258 15078
mp 2056 15079 2082
+ 12230 1
= 15081 650
imp 15082 89
all 15083
imp 15084 89
= 128 12230
imp 15086 89
all 15087
imp 15088 89
* 51 234
= 3443 15090
imp 15091 89
all 15092
imp 15093 89
+ 15090 1
= 15095 5
imp 15096 89
all 15097
imp 15098 89
imp 15099 13136
imp 15094 15100
= 1104 17
imp 15102 89
all 15103
imp 15104 89
imp 108 13143
imp 15105 15106
all 15107
spec 125 112 2082
spec 15108 7822 15109
spec 15101 258 15110
= 112 7822
imp 5643 13136
spec 110 112 2082
spec 15113 7822 15114
= 1 12230
spec 56 112 2082
refl 7822
law 15118
subst 15116 7822 112 15117 15119
mp 15112 15115 15120
mp 15089 15111 15121
= 15095 786
imp 15123 89
all 15124
imp 15125 89
imp 13136 15126
imp 6496 15127
= 456 296
imp 15129 89
all 15130
imp 15131 89
+ 7819 1
= 15133 1376
imp 15134 89
all 15135
imp 15136 89
imp 108 15137
imp 15132 15138
all 15139
= 15133 148
imp 15141 89
all 15142
imp 15143 89
imp 108 15144
imp 716 15145
all 15146
all 15147
spec 157 51 2082
spec 15148 168 15149
spec 15140 112 15150
spec 15128 112 15151
mp 6492 15152 6505
spec 92 112 2082
mp 4881 15153 15154
mp 15085 15122 15155
mp 15067 15080 15156
mp 15060 15063 15157
mp 683 2082 15158
* 1 15053
+ 15160 127
* 15161 259
+ 15162 5
= 15055 15163
spec 15025 15161 2082
s 693
* 15166 15021
+ 234 15167
* 1 15021
+ 15169 234
* 15170 651
+ 15171 17
= 15168 15172
s 14260
* 13679 375
+ 15175 5
* 15174 15176
+ 375 15177
* 1 15176
+ 15179 375
* 15180 13680
+ 15181 5
= 15178 15182
all 15183
s 14283
* 13710 17
+ 15186 5
* 15185 15187
+ 17 15188
* 1 15187
+ 15190 17
* 15191 13711
+ 15192 5
= 15189 15193
all 15194
all 15195
spec 678 258 2082
spec 15196 127 15197
spec 15184 5 15198
spec 15173 1 15199
mp 15164 15165 15200
intro 15201
mp 15027 15159 15202
intro 15203
mp 15030 2082 15204
= 14338 15035
imp 15206 89
all 15207
imp 15208 89
* 12878 1
= 15210 5
imp 15211 89
all 15212
imp 15213 89
+ 298 5
= 15215 12915
imp 15216 89
all 15217
imp 15218 89
imp 15219 89
imp 12914 15220
imp 15221 89
imp 15214 15222
imp 12922 15223
+ 15175 112
* 14969 15225
= 169 12924
imp 15227 89
all 15228
imp 15229 89
+ 12929 17
= 327 15231
imp 15232 89
all 15233
imp 15234 89
imp 15235 89
imp 15230 15236
imp 15237 89
* 12924 1
= 15239 5
imp 15240 89
all 15241
imp 15242 89
+ 327 5
= 15244 15231
imp 15245 89
all 15246
imp 15247 89
imp 15248 89
imp 15230 15249
imp 15250 89
imp 15243 15251
imp 15238 15252
all 15253
= 169 13463
imp 15255 89
all 15256
imp 15257 89
+ 13468 17
= 253 15259
imp 15260 89
all 15261
imp 15262 89
imp 15263 89
imp 15258 15264
imp 15265 89
* 13463 1
= 15267 5
imp 15268 89
all 15269
imp 15270 89
+ 253 5
= 15272 15259
imp 15273 89
all 15274
imp 15275 89
imp 15276 89
imp 15258 15277
imp 15278 89
imp 15271 15279
imp 15266 15280
all 15281
all 15282
= 1035 685
imp 15284 89
all 15285
imp 15286 89
imp 15287 89
imp 683 15288
imp 15289 89
+ 1035 5
= 15291 685
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 683 15296
imp 15297 89
imp 697 15298
imp 15290 15299
all 15300
all 15301
all 15302
spec 711 375 2082
spec 15303 234 15304
spec 15283 5 15305
spec 15254 1 15306
spec 15224 15226 15307
mp 749 15308 2082
= 14338 15032
imp 15310 89
all 15311
imp 15312 89
* 376 337
s 15314
* 15315 127
s 15316
= 15210 15317
imp 15318 89
all 15319
imp 15320 89
* 15317 5
= 15210 15322
imp 15323 89
all 15324
imp 15325 89
imp 15321 15326
= 15239 17
imp 15328 89
all 15329
imp 15330 89
= 15239 69
imp 15332 89
all 15333
imp 15334 89
imp 15331 15335
all 15336
spec 489 14966 2082
spec 15337 14969 15338
spec 15327 15225 15339
= 7 375
imp 15341 89
all 15342
imp 15343 89
* 6 337
s 15345
* 15346 1
= 15347 15317
imp 15348 89
all 15349
imp 15350 89
imp 15344 15351
spec 15352 5 2082
mp 734 15353 2082
mp 15313 15340 15354
mp 15209 15309 15355
intro 15356
intro 15357
gen 15358
gen 15359
mp 15047 15205 15360
intro 15361
mp 15050 15056 15362
intro 15363
mp 15018 2082 15364
intro 15365
gen 15366
mp 14977 15000 15367
intro 15368
dne 15369
intro 15370
intro 15371
intro 15372
gen 15373
gen 15374
gen 15375
gen 15376
mp 773 14964 15377
intro 15378
mp 683 2082 2082
intro 15380
intro 15381
mp 691 2082 15382
intro 15383
dne 15384
mp 683 2082 15385
mp 689 2082 2082
intro 15387
intro 15388
mp 691 2082 15389
intro 15390
dne 15391
+ 375 17
= 15393 15001
imp 15394 89
all 15395
imp 15396 89
= 14260 17
imp 15398 89
all 15399
+ 13716 127
= 1467 15401
imp 15402 89
all 15403
imp 15404 89
* 8 13680
+ 15406 112
= 15393 15407
spec 15403 8 2082
* 18 13711
+ 15410 127
= 13389 15411
* 5 13680
+ 15413 112
subst 10305 375 15414 2082 10414
* 17 13711
+ 15416 127
+ 15417 1
= 15418 15411
* 13711 5
= 1 15420
refl 14260
law 15422
subst 15421 14260 17 2082 15423
subst 2229 17 14260 15424 2231
+ 15417 15420
= 15426 1
* 1 8462
+ 5668 112
+ 8463 15429
+ 5 15430
+ 8991 15431
+ 15428 15432
+ 1 15433
= 1 15411
= 15411 1
+ 8463 5668
+ 5 15437
+ 8991 15438
+ 15428 15439
+ 1 15440
+ 15441 112
+ 8483 5670
+ 17 15443
+ 6321 15444
+ 9695 15445
+ 5 15446
+ 15447 127
= 15448 1
+ 15440 112
+ 1 15450
+ 15446 127
+ 5 15452
= 15453 8
= 15452 1
+ 15439 112
+ 15428 15456
+ 15445 127
+ 9695 15458
+ 9695 1
= 15459 15460
= 15458 1
+ 15438 112
+ 8991 15463
+ 15444 127
+ 6321 15465
+ 6321 1
= 15466 15467
= 15465 1
+ 15437 112
+ 5 15470
+ 15443 127
+ 17 15472
= 15473 25
+ 15443 1
+ 5670 1
+ 8483 15476
= 15475 15477
+ 8620 5
+ 15479 1
+ 8620 8
= 15480 15481
all 15482
spec 23 8463 2082
spec 15483 5668 15484
spec 15478 112 15485
refl 15471
law 15487
subst 15474 15470 15430 15486 15488
+ 15444 1
+ 17 15475
= 15490 15491
+ 112 8
= 159 15493
all 15494
spec 23 5 2082
spec 15495 15437 15496
spec 15492 112 15497
subst 15469 15471 15431 15489 15498
refl 15464
law 15500
subst 15468 15463 15431 15499 15501
+ 15445 1
+ 6321 15490
= 15503 15504
+ 6323 5
+ 15506 1
+ 6323 8
= 15507 15508
all 15509
spec 23 8991 2082
spec 15510 15438 15511
spec 15505 112 15512
subst 15462 15464 15432 15502 15513
refl 15457
law 15515
subst 15461 15456 15432 15514 15516
+ 15446 1
+ 9695 15503
= 15518 15519
+ 9702 5
+ 15521 1
+ 9702 8
= 15522 15523
all 15524
spec 23 15428 2082
spec 15525 15439 15526
spec 15520 112 15527
subst 15455 15457 15433 15517 15528
refl 15451
law 15530
subst 15454 15450 15433 15529 15531
+ 15447 1
+ 5 15518
= 15533 15534
spec 23 1 2082
spec 22 15440 15536
spec 15535 112 15537
subst 15449 15451 15434 15532 15538
= 15411 10597
= 15410 1
+ 8462 234
+ 51 15542
* 13 15543
+ 5 17
+ 8454 375
+ 51 15546
* 15545 15547
= 15548 1
+ 15428 8991
+ 1 15550
+ 15551 15438
+ 9695 6321
+ 5 15553
+ 15554 15444
= 15555 1
+ 15550 15438
+ 1 15557
+ 15553 15444
+ 5 15559
= 15560 8
+ 15553 1
+ 9695 15467
= 15562 15563
spec 15525 8991 15526
spec 15564 15438 15565
refl 15558
law 15567
subst 15561 15557 15440 15566 15568
+ 15554 1
+ 5 15562
= 15570 15571
spec 22 15550 15536
spec 15572 15438 15573
subst 15556 15558 15441 15569 15574
* 1 15543
* 5 15543
+ 15576 15577
* 5 15547
* 17 15547
+ 15579 15580
= 15581 1
+ 15551 15577
+ 15554 15580
= 15584 15570
= 15580 1
* 5 15542
+ 5562 15587
* 17 51
* 17 15546
+ 15589 15590
= 15591 1
+ 5 15587
+ 17 15590
= 15594 25
+ 8454 1
* 17 15596
+ 8483 70
= 15597 15598
spec 9643 8462 9644
spec 15599 234 15600
refl 15593
law 15602
subst 15595 15587 15437 15601 15603
+ 1 15590
= 15591 15605
spec 53 5 2082
refl 15588
law 15608
subst 15606 5562 5 15607 15609
subst 15592 15593 15438 15604 15610
* 17 456
+ 15589 70
= 15612 15613
spec 9643 51 9644
spec 15614 15542 15615
subst 15586 15588 15438 15611 15616
refl 15583
law 15618
subst 15585 15577 15438 15617 15619
+ 1 15580
= 15581 15621
= 15579 1
* 1 15542
+ 52 15624
* 5 15546
+ 5562 15626
= 15627 1
+ 1 15624
+ 5 15626
= 15630 8
* 5 15596
+ 9695 59
= 15632 15633
spec 74 1 2082
spec 73 8462 15635
spec 15634 234 15636
refl 15629
law 15638
subst 15631 15624 15550 15637 15639
+ 1 15626
= 15627 15641
refl 15625
law 15643
subst 15642 52 1 5565 15644
subst 15628 15629 15551 15640 15645
* 5 456
+ 5562 59
= 15647 15648
spec 73 51 15635
spec 15649 15542 15650
subst 15623 15625 15551 15646 15651
refl 15578
law 15653
subst 15622 15576 15551 15652 15654
subst 15582 15583 15552 15620 15655
* 15545 1
+ 59 70
= 15657 15658
spec 80 1 2082
spec 79 5 15660
spec 15659 15543 15661
subst 15549 15578 15552 15656 15662
subst 15549 15552 15441 15575 15663
* 13 13680
* 15545 13711
= 15666 15657
= 13711 1
+ 15542 51
+ 15546 51
= 15670 1
+ 8462 7592
+ 8454 456
+ 51 15596
= 15673 15674
+ 8485 8
+ 8485 1
+ 5 15677
= 15676 15678
all 15679
spec 34 8462 2082
spec 15680 51 15681
spec 15675 234 15682
+ 8462 7621
+ 8454 7487
= 15685 15596
refl 15684
law 15687
subst 15686 7621 7592 7624 15688
+ 15546 1
+ 8454 1104
= 15690 15691
+ 8485 5
+ 15693 1
= 15694 15676
all 15695
spec 23 8462 2082
spec 15696 234 15697
spec 15692 51 15698
subst 15671 15684 15672 15689 15699
subst 15671 15672 15543 15683 15700
s 15542
= 1 15670
+ 15542 0
s 15704
+ 15546 0
s 15706
= 15707 193
add0 15542
law 15709
refl 15705
law 15711
subst 15708 15704 15542 15710 15712
addS 15542 0
law 15714
subst 15671 15705 15702 15713 15715
refl 15669
law 15717
subst 15703 15669 15702 15716 15718
= 13711 193
= 13710 1
+ 51 127
* 15722 234
* 7592 375
= 15724 1
+ 234 8462
spec 7622 8462 7623
+ 15090 8462
* 51 375
+ 15729 8454
+ 1 8454
= 15730 15731
spec 56 234 2082
refl 15728
law 15734
subst 15732 15090 234 15733 15735
= 9650 9652
spec 7883 127 7884
spec 15737 234 15738
subst 15725 15728 15726 15736 15739
subst 15725 15726 15542 15727 15740
= 13710 5661
= 296 1
+ 127 51
spec 10104 51 10105
= 1 7621
= 7621 1
s 5389
= 7628 193
add0 127
law 15750
refl 15748
law 15752
subst 15749 5389 127 15751 15753
addS 127 0
law 15755
subst 15747 15748 335 15754 15756
refl 15744
law 15758
subst 15746 15744 335 15757 15759
subst 15743 15744 15722 15745 15760
refl 13679
law 15762
subst 15742 335 15722 15761 15763
subst 15721 15723 15542 15741 15764
refl 13680
law 15766
subst 15720 13679 15542 15765 15767
subst 15668 15702 15669 15719 15768
subst 15668 15669 15543 15701 15769
refl 15665
law 15771
subst 15667 13680 15543 15770 15772
= 15410 13716
spec 14946 1 14947
refl 15406
law 15776
subst 15774 8 13 15775 15777
subst 15541 15665 15544 15773 15778
subst 15541 15544 15441 15664 15779
refl 15407
law 15781
subst 15540 15406 15441 15780 15782
subst 15436 15442 15434 15539 15783
subst 15435 15407 15434 15784 15782
+ 15431 15551
+ 5670 127
+ 8483 15787
+ 17 15788
+ 15789 15554
= 15790 1
+ 8991 15430
+ 15428 15792
+ 1 15793
+ 5 15794
+ 6321 15788
+ 9695 15796
+ 5 15797
+ 17 15798
= 15799 1
+ 5 15793
+ 1 15801
+ 17 15797
+ 5 15803
= 15804 8
= 15803 1
+ 5 15792
+ 15428 15807
+ 17 15796
+ 9695 15809
= 15810 15460
+ 17 15467
+ 6321 25
= 15812 15813
+ 5 113
= 15493 15815
all 15816
spec 34 5 2082
spec 15817 8991 15818
spec 15814 15430 15819
refl 15808
law 15821
subst 15811 15807 15432 15820 15822
+ 17 15460
+ 9695 25
= 15824 15825
spec 15817 15428 15818
spec 15826 15792 15827
subst 15806 15808 15433 15823 15828
refl 15802
law 15830
subst 15805 15801 15433 15829 15831
spec 15817 1 15818
spec 32 15793 15833
subst 15800 15802 15434 15832 15834
+ 15430 15551
+ 5 15836
+ 15788 15554
+ 17 15838
= 15839 25
= 15838 1
+ 8991 15429
+ 15428 15842
+ 1 15843
+ 8463 15844
+ 6321 15787
+ 9695 15846
+ 5 15847
+ 8483 15848
= 15849 1
+ 8463 15843
+ 1 15851
+ 8483 15847
+ 5 15853
= 15854 8
= 15853 1
+ 8463 15842
+ 15428 15857
+ 8483 15846
+ 9695 15859
= 15860 15460
+ 8483 15467
+ 8483 1
+ 6321 15863
= 15862 15864
+ 8620 1
+ 5 15866
= 15481 15867
all 15868
spec 34 8463 2082
spec 15869 8991 15870
spec 15865 15429 15871
refl 15858
law 15873
subst 15861 15857 15792 15872 15874
+ 8483 15460
+ 9695 15863
= 15876 15877
spec 15869 15428 15870
spec 15878 15842 15879
subst 15856 15858 15793 15875 15880
refl 15852
law 15882
subst 15855 15851 15793 15881 15883
+ 8483 8
+ 5 15863
= 15885 15886
spec 15869 1 15870
spec 15887 15843 15888
subst 15850 15852 15794 15884 15889
+ 15429 15551
+ 8463 15891
+ 15787 15554
+ 8483 15893
= 15894 15863
= 15893 1
+ 8991 112
+ 15428 15897
+ 1 15898
+ 5668 15899
+ 6321 127
+ 9695 15901
+ 5 15902
+ 5670 15903
= 15904 1
+ 5668 15898
+ 1 15906
+ 5670 15902
+ 5 15908
= 15909 8
= 15908 1
+ 5668 15897
+ 15428 15912
+ 5670 15901
+ 9695 15914
= 15915 15460
+ 5670 15467
+ 6321 15476
= 15917 15918
+ 7912 8
+ 5 7928
= 15920 15921
all 15922
spec 34 5668 2082
spec 15923 8991 15924
spec 15919 112 15925
refl 15913
law 15927
subst 15916 15912 15842 15926 15928
+ 5670 15460
+ 9695 15476
= 15930 15931
spec 15923 15428 15924
spec 15932 15897 15933
subst 15911 15913 15843 15929 15934
refl 15907
law 15936
subst 15910 15906 15843 15935 15937
+ 5670 8
+ 5 15476
= 15939 15940
spec 15923 1 15924
spec 15941 15898 15942
subst 15905 15907 15844 15938 15943
+ 112 15551
+ 5668 15945
+ 127 15554
+ 5670 15947
= 15948 15476
= 15947 1
+ 112 15550
+ 1 15951
+ 127 15553
+ 5 15953
= 15954 8
= 15953 1
+ 112 8991
+ 15428 15957
+ 127 6321
+ 9695 15959
= 15960 15460
= 128 10597
spec 15 112 2082
spec 15962 8991 15963
refl 15958
law 15965
subst 15961 15957 15897 15964 15966
+ 127 15460
+ 9695 128
= 15968 15969
+ 234 8
+ 5 3443
= 15971 15972
all 15973
spec 34 112 2082
spec 15974 15428 15975
spec 15970 8991 15976
subst 15956 15958 15898 15967 15977
refl 15952
law 15979
subst 15955 15951 15898 15978 15980
+ 5 128
= 7956 15982
spec 15974 1 15975
spec 15983 15550 15984
subst 15950 15952 15899 15981 15985
refl 15946
law 15987
subst 15949 15945 15899 15986 15988
+ 15787 1
+ 5670 128
= 15990 15991
+ 7912 5
+ 15993 1
= 15994 15920
all 15995
spec 23 5668 2082
spec 15996 112 15997
spec 15992 15551 15998
subst 15896 15946 15900 15989 15999
subst 15896 15900 15844 15944 16000
refl 15892
law 16002
subst 15895 15891 15844 16001 16003
+ 15788 1
+ 8483 15990
= 16005 16006
spec 15483 15429 15484
spec 16007 15551 16008
subst 15841 15892 15845 16004 16009
subst 15841 15845 15794 15890 16010
refl 15837
law 16012
subst 15840 15836 15794 16011 16013
+ 15789 1
+ 17 16005
= 16015 16016
spec 15495 15430 15496
spec 16017 15551 16018
subst 15791 15837 15795 16014 16019
subst 15791 15795 15434 15835 16020
+ 15431 14260
+ 15789 15420
= 16023 16015
= 15420 1
* 15543 1
* 15547 5
= 16027 1
* 15542 1
+ 55 16029
* 15546 5
+ 238 16031
= 16032 1
+ 1 16029
+ 5 16031
= 16035 8
= 16031 1
* 8462 1
+ 16038 8999
* 8454 5
+ 16040 6329
= 16041 1
+ 15428 8999
+ 9695 6329
= 16044 15460
refl 16043
law 16046
subst 16045 8999 8991 9004 16047
= 16041 9659
= 16040 1
* 127 8991
* 234 6321
= 16052 1
* 9040 234
* 5668 1
* 5 8999
= 16055 16056
spec 85 127 8996
spec 16057 234 16058
* 8962 234
* 5681 375
= 16061 5661
= 8999 8991
spec 66 127 2082
spec 16063 1 16064
refl 16060
law 16066
subst 16062 8962 9040 16065 16067
= 1 16061
spec 9374 1 9375
spec 8946 234 16070
subst 16069 16060 16051 16071 16067
subst 16053 16060 16054 16068 16072
subst 16053 16054 15428 16059 16073
* 127 8999
* 234 6329
= 16076 8999
refl 16075
law 16078
subst 16077 8999 8991 9004 16079
spec 9869 1 9870
subst 16050 16075 16051 16080 16081
subst 16050 16051 15428 16074 16082
refl 16039
law 16084
subst 16049 16038 15428 16083 16085
subst 16042 16043 15550 16048 16086
* 15546 1
+ 9867 5635
= 16088 16089
* 15693 1
+ 9893 59
= 16091 16092
all 16093
spec 80 8462 2082
spec 16094 234 16095
spec 16090 1 16096
subst 16037 16039 15550 16087 16097
refl 16034
law 16099
subst 16036 16029 15550 16098 16100
+ 1 16031
= 16032 16102
refl 16030
law 16104
subst 16103 55 1 9661 16105
subst 16033 16034 15551 16101 16106
* 15547 1
+ 55 16088
= 16108 16109
spec 7883 15542 7884
spec 16110 1 16111
subst 16028 16030 15551 16107 16112
= 15420 64
subst 16114 13680 15543 15770 15423
subst 16025 16026 15551 16113 16115
refl 16022
law 16117
subst 16024 14260 15551 16116 16118
+ 1 15420
= 15426 16120
= 15417 1
= 15417 10597
= 15416 1
= 15416 70
refl 15413
law 16126
subst 16125 13680 15543 15770 16127
subst 16124 15577 15438 15617 16128
refl 15414
law 16130
subst 16123 15413 15438 16129 16131
subst 16122 15463 15431 15499 16132
+ 15414 14260
refl 16134
law 16135
subst 16121 15414 15431 16133 16136
subst 15427 16022 15786 16119 16137
subst 15427 15786 15434 16021 16138
subst 15427 15434 15407 15785 16139
subst 15419 14260 17 15425 16140
subst 15412 15414 375 15415 16141
mp 15408 15409 16142
intro 16143
mp 15405 2082 16144
intro 16145
gen 16146
mp 15400 2082 16147
intro 16148
dne 16149
mp 15397 2082 16150
intro 16151
gen 16152
mp 688 15392 16153
intro 16154
dne 16155
mp 702 15386 16156
intro 16157
intro 16158
intro 16159
gen 16160
gen 16161
gen 16162
gen 16163
gen 16164
mp 712 15379 16165
intro 16166
+ 10298 17
* 883 16168
+ 112 16169
= 16170 1
* 1 5653
* 112 112
* 17 16173
* 1 16174
+ 17 5653
+ 5 16176
+ 16175 16177
+ 16172 16178
+ 8450 16179
+ 64 16180
* 5 16168
+ 16182 112
* 16183 335
+ 16184 17
= 1 16185
= 16185 1
+ 16175 16176
+ 16172 16188
+ 8450 16189
+ 64 16190
+ 16191 5
* 112 127
* 5 16193
* 127 127
* 112 16195
* 5 16196
+ 112 16193
+ 16197 16198
+ 16194 16199
+ 8496 16200
+ 5651 16201
+ 16202 17
= 16203 1
+ 16190 5
+ 64 16205
+ 16201 17
+ 5651 16207
= 16208 9215
= 16207 1
+ 16189 5
+ 8450 16211
+ 16200 17
+ 8496 16213
= 16214 8525
= 16213 1
+ 16188 5
+ 16172 16217
+ 16199 17
+ 16194 16219
+ 16194 1
= 16220 16221
= 16219 1
+ 16176 5
+ 16175 16224
+ 16198 17
+ 16197 16226
+ 16197 1
= 16227 16228
= 16226 1
+ 5 5653
+ 17 16231
+ 112 25
+ 17 113
= 16233 16234
all 15983
spec 34 17 2082
spec 16236 5 16237
spec 16235 5653 16238
+ 17 9193
+ 16193 17
+ 112 16241
= 16242 113
+ 16193 1
+ 1 16193
= 16244 16245
spec 15 5653 2082
spec 16246 5 16247
refl 16240
law 16249
subst 16243 9193 16231 16248 16250
+ 16198 1
+ 112 16244
= 16252 16253
spec 7958 5653 7959
spec 16254 5 16255
subst 16230 16240 16232 16251 16256
subst 16230 16232 16177 16239 16257
refl 16225
law 16259
subst 16229 16224 16177 16258 16260
+ 16199 1
+ 16197 16252
= 16262 16263
* 234 234
* 127 16265
* 17 16266
+ 16267 5
+ 16268 1
+ 16267 8
= 16269 16270
all 16271
spec 23 16175 2082
spec 16272 16176 16273
spec 16264 5 16274
subst 16223 16225 16178 16261 16275
refl 16218
law 16277
subst 16222 16217 16178 16276 16278
+ 16200 1
+ 16194 16262
= 16280 16281
* 17 8462
+ 16283 5
+ 16284 1
+ 16283 8
= 16285 16286
all 16287
spec 23 16172 2082
spec 16288 16188 16289
spec 16282 5 16290
subst 16216 16218 16179 16279 16291
refl 16212
law 16293
subst 16215 16211 16179 16292 16294
+ 16201 1
+ 8496 16280
= 16296 16297
spec 8901 16189 8902
spec 16298 5 16299
subst 16210 16212 16180 16295 16300
refl 16206
law 16302
subst 16209 16205 16180 16301 16303
+ 16202 1
+ 5651 16296
= 16305 16306
spec 10124 16190 10125
spec 16307 5 16308
subst 16204 16206 16181 16304 16309
= 16185 42
= 16184 1
+ 16172 17
+ 64 16313
+ 51 112
* 16314 16315
+ 16194 112
+ 5651 16317
* 16318 15722
= 16319 1
+ 64 8450
+ 16321 16189
+ 5651 8496
+ 16323 1
+ 5651 8525
= 16324 16325
spec 10124 8450 10125
spec 16326 16189 16327
* 64 16315
* 16313 16315
+ 16329 16330
* 5651 15722
* 16317 15722
+ 16332 16333
= 16334 1
+ 16321 16330
+ 16323 16333
= 16337 16324
= 16333 1
+ 16172 16175
+ 16340 16176
+ 16194 16197
+ 16342 1
+ 16194 16228
= 16343 16344
spec 16288 16175 16289
spec 16345 16176 16346
* 16172 16315
* 17 16315
+ 16348 16349
* 16194 15722
* 112 15722
+ 16351 16352
= 16353 1
+ 16340 16349
+ 16342 16352
= 16356 16343
= 16352 1
+ 15589 5653
* 112 51
+ 16360 16193
= 16361 16245
spec 53 17 2082
refl 16359
law 16364
subst 16362 15589 17 16363 16365
* 112 456
+ 16360 478
= 16367 16368
* 127 8
* 127 5
+ 16371 8962
= 16370 16372
all 16373
spec 74 17 2082
spec 16374 51 16375
spec 16369 112 16376
subst 16358 16359 16176 16366 16377
refl 16355
law 16379
subst 16357 16349 16176 16378 16380
+ 1 16352
= 16353 16382
= 16351 1
* 16172 51
* 16172 112
+ 16385 16386
* 16194 51
* 16194 127
+ 16388 16389
= 16390 1
+ 16172 16386
+ 16194 16389
= 16393 16221
= 16389 1
* 5653 112
* 1 16396
* 16193 127
* 5 16398
= 16399 59
* 16193 1
* 112 8962
= 16401 16402
* 16371 1
* 127 59
= 16404 16405
all 16406
spec 86 17 2082
spec 16407 112 16408
spec 16403 112 16409
refl 16397
law 16411
subst 16400 16396 16174 16410 16412
* 16194 1
* 5 16401
= 16414 16415
spec 85 5653 8996
spec 16416 112 16417
subst 16395 16397 16175 16413 16418
refl 16392
law 16420
subst 16394 16386 16175 16419 16421
+ 1 16389
= 16390 16423
spec 53 16172 2082
refl 16387
law 16426
subst 16424 16385 16172 16425 16427
subst 16391 16392 16340 16422 16428
* 16194 456
+ 16388 16414
= 16430 16431
* 16283 8
* 16283 5
* 16283 1
+ 16434 16435
= 16433 16436
all 16437
spec 74 16172 2082
spec 16438 51 16439
spec 16432 112 16440
subst 16384 16387 16340 16429 16441
refl 16350
law 16443
subst 16383 16348 16340 16442 16444
subst 16354 16355 16341 16381 16445
* 16317 1
+ 16414 478
= 16447 16448
* 16284 1
+ 16435 59
= 16450 16451
all 16452
spec 80 16172 2082
spec 16453 17 16454
spec 16449 16315 16455
subst 16339 16350 16341 16446 16456
subst 16339 16341 16189 16347 16457
refl 16336
law 16459
subst 16338 16330 16189 16458 16460
+ 1 16333
= 16334 16462
= 16332 1
* 64 51
+ 16465 9140
* 5651 51
+ 16467 9143
= 16468 1
+ 64 9140
+ 5651 9143
= 16471 9215
refl 16470
law 16473
subst 16472 9140 8450 9185 16474
+ 1 9143
= 16468 16476
spec 53 64 2082
refl 16466
law 16479
subst 16477 16465 64 16478 16480
subst 16469 16470 16321 16475 16481
* 5651 456
+ 16467 9181
= 16483 16484
spec 10084 51 10085
spec 16485 112 16486
subst 16464 16466 16321 16482 16487
refl 16331
law 16489
subst 16463 16329 16321 16488 16490
subst 16335 16336 16322 16461 16491
* 16318 1
+ 9181 16447
= 16493 16494
spec 9197 16313 9198
spec 16495 16315 16496
subst 16320 16331 16322 16492 16497
subst 16320 16322 16191 16328 16498
* 16314 373
* 16318 335
= 16501 16493
= 335 1
+ 112 51
spec 15962 51 15963
= 1 15744
= 15744 1
s 5308
= 15748 193
add0 112
law 16510
refl 16508
law 16512
subst 16509 5308 112 16511 16513
addS 112 0
law 16515
subst 16507 16508 373 16514 16516
refl 16504
law 16518
subst 16506 16504 373 16517 16519
subst 16503 16504 16315 16505 16520
refl 16500
law 16522
subst 16502 373 16315 16521 16523
* 1 335
= 16184 16525
= 16183 1
+ 64 16172
+ 16528 17
+ 5651 16194
+ 16530 1
+ 5651 16221
= 16531 16532
spec 10124 16172 10125
spec 16533 17 16534
= 16183 13389
= 16182 1
* 1 16231
* 5 25
+ 5651 59
= 16539 16540
spec 73 5 15635
spec 16541 5653 16542
= 16182 59
= 16168 1
= 16168 42
= 8962 9040
spec 66 112 2082
spec 16547 17 16548
refl 668
law 16550
subst 16546 572 5653 16549 16551
subst 16545 9193 16231 16248 16552
refl 671
law 16554
subst 16544 668 16231 16553 16555
subst 16537 16538 16528 16543 16556
refl 672
law 16558
subst 16536 671 16528 16557 16559
subst 16527 16529 16314 16535 16560
refl 673
law 16562
subst 16526 672 16314 16561 16563
subst 16312 16500 16316 16524 16564
subst 16312 16316 16191 16499 16565
refl 674
law 16567
subst 16311 673 16191 16566 16568
subst 16187 16192 16181 16310 16569
subst 16186 674 16181 16570 16568
+ 16175 16231
+ 16172 16572
+ 8450 16573
+ 64 16574
+ 17 16575
+ 17 16193
+ 16197 16577
+ 16194 16578
+ 8496 16579
+ 5651 16580
+ 112 16581
= 16582 1
+ 17 16574
+ 64 16584
+ 112 16580
+ 5651 16586
= 16587 9215
= 16586 1
+ 17 16573
+ 8450 16590
+ 112 16579
+ 8496 16592
= 16593 8525
= 16592 1
+ 17 16572
+ 16172 16596
+ 112 16578
+ 16194 16598
= 16599 16221
= 16598 1
+ 16175 16232
+ 112 16577
+ 16197 16603
= 16604 16228
refl 16602
law 16606
subst 16605 16232 16177 16239 16607
+ 112 16228
+ 16197 113
= 16609 16610
spec 16236 16175 16237
spec 16611 16231 16612
subst 16601 16602 16178 16608 16613
refl 16597
law 16615
subst 16600 16596 16178 16614 16616
+ 112 16221
+ 16194 113
= 16618 16619
spec 16236 16172 16237
spec 16620 16572 16621
subst 16595 16597 16179 16617 16622
refl 16591
law 16624
subst 16594 16590 16179 16623 16625
+ 112 8525
+ 8496 113
= 16627 16628
spec 16236 8450 16237
spec 16629 16573 16630
subst 16589 16591 16180 16626 16631
refl 16585
law 16633
subst 16588 16584 16180 16632 16634
+ 112 9215
+ 5651 113
= 16636 16637
spec 16236 64 16237
spec 16638 16574 16639
subst 16583 16585 16181 16635 16640
= 16170 113
= 16169 1
+ 1 5685
+ 51 16644
* 16645 16231
+ 5 8460
+ 51 16647
* 16648 16577
= 16649 1
+ 8450 16340
+ 64 16651
+ 16231 16652
+ 8496 16342
+ 5651 16654
+ 16577 16655
= 16656 1
+ 16175 5653
+ 16172 16658
+ 8450 16659
+ 64 16660
+ 5 16661
+ 16197 16193
+ 16194 16663
+ 8496 16664
+ 5651 16665
+ 17 16666
= 16667 1
+ 5 16660
+ 64 16669
+ 17 16665
+ 5651 16671
= 16672 9215
= 16671 1
+ 5 16659
+ 8450 16675
+ 17 16664
+ 8496 16677
= 16678 8525
= 16677 1
+ 5 16658
+ 16172 16681
+ 17 16663
+ 16194 16683
= 16684 16221
+ 17 16228
+ 16197 25
= 16686 16687
spec 15817 16175 15818
spec 16688 5653 16689
refl 16682
law 16691
subst 16685 16681 16572 16690 16692
+ 17 16221
+ 16194 25
= 16694 16695
spec 15817 16172 15818
spec 16696 16658 16697
subst 16680 16682 16573 16693 16698
refl 16676
law 16700
subst 16679 16675 16573 16699 16701
+ 17 8525
+ 8496 25
= 16703 16704
spec 15817 8450 15818
spec 16705 16659 16706
subst 16674 16676 16574 16702 16707
refl 16670
law 16709
subst 16673 16669 16574 16708 16710
+ 17 9215
+ 5651 25
= 16712 16713
spec 15817 64 15818
spec 16714 16660 16715
subst 16668 16670 16575 16711 16716
+ 5653 16652
+ 5 16718
+ 16193 16655
+ 17 16720
= 16721 25
= 16720 1
+ 5653 16651
+ 64 16724
+ 16193 16654
+ 5651 16726
= 16727 9215
= 16726 1
+ 5653 16340
+ 8450 16730
+ 16193 16342
+ 8496 16732
= 16733 8525
= 16732 1
+ 5653 16175
+ 16172 16736
+ 16193 16197
+ 16194 16738
= 16739 16221
spec 16246 16175 16247
refl 16737
law 16742
subst 16740 16736 16658 16741 16743
+ 16193 16221
+ 16194 16244
= 16745 16746
+ 8462 8
+ 8462 1
+ 5 16749
= 16748 16750
all 16751
spec 34 5653 2082
spec 16752 16172 16753
spec 16747 16175 16754
subst 16735 16737 16659 16744 16755
refl 16731
law 16757
subst 16734 16730 16659 16756 16758
+ 16193 8525
+ 8496 16244
= 16760 16761
spec 16752 8450 16753
spec 16762 16340 16763
subst 16729 16731 16660 16759 16764
refl 16725
law 16766
subst 16728 16724 16660 16765 16767
+ 16193 9215
+ 5651 16244
= 16769 16770
spec 16752 64 16753
spec 16771 16651 16772
subst 16723 16725 16661 16768 16773
refl 16719
law 16775
subst 16722 16718 16661 16774 16776
+ 16577 1
+ 17 16244
= 16778 16779
spec 15495 5653 15496
spec 16780 16652 16781
subst 16657 16719 16662 16777 16782
subst 16657 16662 16575 16717 16783
* 51 16231
* 16644 16231
+ 16785 16786
* 51 16577
* 16647 16577
+ 16788 16789
= 16790 1
+ 16231 16786
+ 16577 16789
= 16793 16778
= 16789 1
+ 8450 16175
+ 16528 16796
+ 8496 16197
+ 16530 16798
= 16799 1
+ 16172 16796
+ 64 16801
+ 16194 16798
+ 5651 16803
= 16804 9215
+ 16194 8525
+ 8496 16221
= 16806 16807
+ 16283 1
+ 5 16809
= 16286 16810
all 16811
spec 34 16172 2082
spec 16812 8450 16813
spec 16808 16175 16814
refl 16802
law 16816
subst 16805 16801 16651 16815 16817
spec 16533 16796 16534
subst 16800 16802 16652 16818 16819
* 5685 16231
+ 16538 16821
* 5 16577
* 8460 16577
+ 16823 16824
= 16825 1
+ 16528 16821
+ 16530 16824
= 16828 16531
= 16824 1
* 5685 5
* 5685 5653
+ 16831 16832
* 8460 17
* 8460 16193
+ 16834 16835
= 16836 1
+ 8450 16832
+ 8496 16835
= 16839 8525
= 16835 1
* 112 5653
* 1 16842
* 127 16193
* 5 16844
= 16845 59
= 16844 1
* 572 112
* 10298 127
= 16849 9040
refl 16848
law 16851
subst 16850 572 5653 16549 16852
= 1 16849
* 10298 1
* 127 478
= 16855 16856
spec 8947 17 8948
spec 16857 112 16858
subst 16854 16848 16842 16859 16852
subst 16847 16848 16396 16853 16860
subst 16847 16396 16174 16410 16861
refl 16843
law 16863
subst 16846 16842 16174 16862 16864
* 8460 1
* 5 8962
= 16866 16867
spec 85 112 8996
spec 16868 5653 16869
subst 16841 16843 16175 16865 16870
refl 16838
law 16872
subst 16840 16832 16175 16871 16873
+ 1 16835
= 16836 16875
= 16834 1
* 1 148
* 5 146
= 16879 59
spec 16547 5 16548
refl 16878
law 16882
subst 16880 148 8449 16881 16883
spec 16868 5 16869
subst 16877 16878 8450 16884 16885
refl 16833
law 16887
subst 16876 16831 8450 16886 16888
subst 16837 16838 16796 16874 16889
* 8460 25
+ 16834 16866
= 16891 16892
* 5646 8
* 5646 5
* 5646 1
+ 16895 16896
= 16894 16897
all 16898
spec 74 5685 2082
spec 16899 5 16900
spec 16893 5653 16901
subst 16830 16833 16796 16890 16902
refl 16827
law 16904
subst 16829 16821 16796 16903 16905
+ 1 16824
= 16825 16907
refl 16822
law 16909
subst 16908 16538 16528 16543 16910
subst 16826 16827 16797 16906 16911
* 16647 1
+ 59 16866
= 16913 16914
spec 79 5685 15660
spec 16915 16231 16916
subst 16795 16822 16797 16912 16917
subst 16795 16797 16652 16820 16918
refl 16792
law 16920
subst 16794 16786 16652 16919 16921
+ 1 16789
= 16790 16923
= 16788 1
* 51 5653
+ 238 16926
* 51 16193
+ 7819 16928
= 16929 1
+ 5 16926
+ 17 16928
= 16932 25
spec 56 5653 2082
refl 16931
law 16935
subst 16933 16926 5653 16934 16936
+ 1 16928
= 16929 16938
refl 16927
law 16940
subst 16939 238 5 9280 16941
subst 16930 16931 16231 16937 16942
* 51 25
+ 7819 55
= 16944 16945
spec 9117 5 9118
spec 16946 5653 16947
subst 16925 16927 16231 16943 16948
refl 16787
law 16950
subst 16924 16785 16231 16949 16951
subst 16791 16792 16653 16922 16952
* 16648 1
+ 55 16913
= 16954 16955
spec 7883 16644 7884
spec 16956 16231 16957
subst 16650 16787 16653 16953 16958
subst 16650 16653 16575 16784 16959
* 16645 668
* 16648 16168
= 16962 16954
refl 16961
law 16964
subst 16963 668 16231 16553 16965
* 1 16168
= 16169 16967
= 883 1
+ 16644 51
+ 16647 51
= 16971 1
+ 51 5685
+ 1 16973
+ 5 456
= 16975 7519
spec 34 1 2082
spec 33 51 16977
spec 16976 5685 16978
+ 5685 51
+ 1 16980
+ 8460 51
+ 5 16982
= 16983 8
+ 8460 1
+ 1 8460
= 16985 16986
spec 15 5685 2082
spec 16987 51 16988
refl 16981
law 16990
subst 16984 16980 16973 16989 16991
+ 16647 1
+ 5 16985
= 16993 16994
spec 22 5685 15536
spec 16995 51 16996
subst 16972 16981 16974 16992 16997
subst 16972 16974 16645 16979 16998
s 16644
= 1 16971
+ 16644 0
s 17002
+ 16647 0
s 17004
= 17005 193
add0 16644
law 17007
refl 17003
law 17009
subst 17006 17002 16644 17008 17010
addS 16644 0
law 17012
subst 16972 17003 17000 17011 17013
refl 16970
law 17015
subst 17001 16970 17000 17014 17016
= 883 193
= 786 1
* 16315 1
* 15722 5
= 17021 1
+ 55 478
+ 238 16371
= 17024 1
+ 1 478
+ 5 16371
= 17027 8
spec 16547 1 16548
refl 17026
law 17030
subst 17028 478 5685 17029 17031
+ 1 16371
= 17024 17033
refl 17023
law 17035
subst 17034 55 1 9661 17036
subst 17025 17026 16644 17032 17037
* 15722 1
+ 55 8962
= 17039 17040
spec 7883 112 7884
spec 17041 1 17042
subst 17022 17023 16644 17038 17043
= 786 64
refl 527
law 17046
subst 17045 373 16315 16521 17047
subst 17019 17020 16644 17044 17048
refl 667
law 17050
subst 17018 527 16644 17049 17051
subst 16969 17000 16970 17017 17052
subst 16969 16970 16645 16999 17053
refl 669
law 17055
subst 16968 667 16645 17054 17056
subst 16643 16961 16646 16966 17057
subst 16643 16646 16575 16960 17058
refl 670
law 17060
subst 16642 669 16575 17059 17061
subst 16171 16576 16181 16641 17062
subst 16171 16181 674 16571 17063
gen 17064
gen 17065
gen 17066
gen 17067
mp 679 16167 17068
intro 17069
imp 646 14973
all 17071
imp 17072 89
all 17073
imp 17074 89
imp 204 17075
all 17076
spec 17076 1 2082
spec 92 1 2082
mp 92 17078 17079
intro 17080
imp 526 14973
all 17082
imp 17083 89
all 17084
imp 17085 89
imp 602 17086
imp 17076 17087
all 17088
imp 1230 657
all 17090
imp 17091 89
all 17092
imp 17093 89
imp 97 17094
ind 17076
* 6 112
s 17097
* 17098 1
* 259 0
s 17100
= 17099 17101
imp 17102 89
all 17103
imp 17104 89
imp 1230 17105
all 17106
spec 17092 0 2082
spec 181 1 2082
imp 97 186
imp 440 17110
imp 108 11157
imp 1731 17112
all 17113
spec 125 193 2082
spec 17114 0 17115
spec 17111 1 17116
mp 1230 17117 2082
mp 97 17118 3245
mp 180 17109 17119
intro 17120
dne 17121
intro 17122
gen 17123
mp 17107 17108 17124
intro 17125
intro 17126
mp 17095 17096 17127
spec 14219 5 14220
mp 102 17129 14222
mp 602 17130 2082
mp 204 2082 17131
* 13711 17
s 17133
= 14983 17134
imp 17135 89
all 17136
imp 17137 89
imp 5092 17138
all 17139
imp 17140 89
all 17141
imp 17142 89
* 607 5
= 17144 15174
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
* 736 5
= 17151 15185
imp 17152 89
all 17153
imp 17154 89
imp 17155 89
all 17156
imp 17157 89
imp 5049 17158
imp 4881 17159
imp 13709 17160
imp 2184 17161
imp 13274 13759
imp 469 17163
all 17164
* 902 5
s 15210
= 17166 17167
imp 17168 89
all 17169
imp 17170 89
imp 17171 89
all 17172
imp 17173 89
imp 602 17174
imp 2095 17175
imp 17165 17176
imp 13755 17177
all 17178
= 456 337
imp 17180 89
all 17181
imp 17182 89
= 59 298
imp 17184 89
all 17185
imp 17186 89
imp 587 17187
imp 469 17188
all 17189
* 934 5
* 12998 1
s 17192
= 17191 17193
imp 17194 89
all 17195
imp 17196 89
imp 17197 89
all 17198
imp 17199 89
imp 602 17200
imp 598 17201
imp 17190 17202
imp 17183 17203
all 17204
all 17205
spec 623 112 2082
spec 17206 17 17207
spec 17179 17 17208
spec 17162 5 17209
mp 583 17210 2082
mp 594 17211 2082
spec 92 17 2082
mp 4825 17212 17213
mp 955 17214 2082
= 7 296
imp 17216 89
all 17217
imp 17218 89
* 15315 17
s 17220
= 15347 17221
imp 17222 89
all 17223
imp 17224 89
imp 17219 17225
all 17226
imp 17227 89
all 17228
imp 17229 89
= 7 376
imp 17231 89
all 17232
imp 17233 89
* 13972 1
* 14003 17
s 17236
= 17235 17237
imp 17238 89
all 17239
imp 17240 89
imp 17234 17241
all 17242
imp 17243 89
all 17244
imp 17245 89
* 127 17221
+ 17247 17
* 15315 17248
s 17249
= 15347 17250
imp 17251 89
all 17252
imp 17253 89
imp 17219 17254
all 17255
* 17 15174
+ 17257 1
spec 17244 17258 2082
* 934 1
= 17260 5
imp 17261 89
all 17262
imp 17263 89
s 15420
* 15032 17265
* 112 17265
+ 17267 5
* 13711 17268
s 17269
= 1 17250
* 15315 1
s 17272
* 127 17273
+ 17274 1
* 15315 17275
s 17276
* 15317 17273
= 17277 17278
* 14003 1
s 17280
* 5 17281
+ 17282 1
* 14003 17283
s 17284
* 14003 5
s 17286
* 17287 17281
= 17285 17288
all 17289
spec 634 13711 2082
spec 17290 112 17291
spec 17279 5 17292
refl 17270
law 17294
subst 17271 17270 17266 17293 17295
imp 3580 89
* 15317 17221
= 15347 17298
imp 17299 89
all 17300
imp 17301 89
* 14003 234
s 17303
= 17260 17304
imp 17305 89
all 17306
imp 17307 89
* 17304 5
= 17260 17309
imp 17310 89
all 17311
imp 17312 89
imp 17308 17313
= 15267 17
imp 17315 89
all 17316
imp 17317 89
= 15267 69
imp 17319 89
all 17320
imp 17321 89
imp 17318 17322
all 17323
* 193 375
s 17325
spec 489 17326 2082
spec 17324 15032 17327
spec 17314 17265 17328
= 7 234
imp 17330 89
all 17331
imp 17332 89
= 17235 17304
imp 17334 89
all 17335
imp 17336 89
imp 15344 17337
spec 17338 1 2082
spec 209 127 14920
spec 492 1 2082
spec 491 127 17341
mp 17219 17342 2082
mp 4192 17340 17343
mp 17297 17344 2082
mp 17333 17339 17345
mp 15351 17329 17346
mp 17302 2082 17347
intro 17348
* 14003 112
s 17350
* 17304 17351
= 17235 17352
imp 17353 89
all 17354
imp 17355 89
subst 2132 1 127 2082 2137
* 376 298
s 17358
* 17359 1
= 17360 5
imp 17361 89
all 17362
imp 17363 89
* 17265 15032
= 1 17298
* 15317 1
* 1 15317
= 17367 17368
spec 66 15032 2082
spec 17369 17265 17370
refl 17266
law 17372
subst 17366 17266 17365 17371 17373
* 12968 1
= 17375 17221
imp 17376 89
all 17377
imp 17378 89
= 17360 17351
imp 17380 89
all 17381
imp 17382 89
* 17351 5
= 17360 17384
imp 17385 89
all 17386
imp 17387 89
imp 17383 17388
* 338 327
s 17390
* 17391 1
= 17392 17
imp 17393 89
all 17394
imp 17395 89
= 17392 69
imp 17397 89
all 17398
imp 17399 89
imp 17396 17400
all 17401
spec 489 12939 2082
spec 17402 17265 17403
spec 17389 15032 17404
* 12939 17
= 17406 17265
spec 17377 17 2082
mp 17407 17408 2082
intro 17409
mp 17379 17405 17410
subst 17364 17365 17266 17374 17411
subst 17356 127 1 17357 17412
mp 17302 2082 17413
intro 17414
mp 17297 17349 17415
intro 17416
dne 17417
subst 17264 17266 17270 17296 17418
intro 17419
gen 17420
mp 17256 17259 17421
intro 17422
mp 17246 2082 17423
intro 17424
gen 17425
mp 17147 2082 17426
intro 17427
dne 17428
mp 17230 2082 17429
intro 17430
gen 17431
mp 17150 17215 17432
intro 17433
dne 17434
mp 17143 2082 17435
intro 17436
gen 17437
mp 17074 17132 17438
intro 17439
dne 17440
intro 17441
intro 17442
gen 17443
mp 17089 17128 17444
mp 17077 17081 17445
intro 17446
intro 17447
gen 17448
gen 17449
mp 666 17070 17450
intro 17451
s 148
* 17 17453
+ 17454 5
* 112 17455
s 17456
= 17457 1
* 17 17
* 5 17459
* 1 17460
+ 2248 5651
+ 17461 17462
+ 51 17463
s 572
* 17465 17453
= 1 17466
= 17466 1
+ 51 5651
+ 51 2248
* 17469 17470
+ 51 5653
+ 51 8449
* 17472 17473
= 17474 1
+ 17461 5651
+ 17470 17476
* 5 16174
+ 17478 5653
+ 17473 17479
= 17480 1
+ 2248 17476
+ 51 17482
+ 8449 17479
+ 51 17484
= 17485 456
+ 17478 1
+ 8449 17487
+ 8449 1
+ 17478 17489
= 17488 17490
+ 8495 8
+ 8495 1
+ 5 17493
= 17492 17494
all 17495
spec 34 2248 2082
spec 17496 17461 17497
spec 17491 5651 17498
refl 17483
law 17500
subst 17486 17482 17463 17499 17501
+ 17473 1
+ 51 17489
= 17503 17504
spec 7521 2248 7522
spec 17505 17476 17506
subst 17481 17483 17464 17502 17507
* 51 17470
* 5651 17470
+ 17509 17510
* 51 17473
* 5653 17473
+ 17512 17513
= 17514 1
+ 17470 17510
+ 17473 17513
= 17517 17503
= 17513 1
+ 5651 17461
+ 5653 1
+ 1 5653
= 17521 17522
spec 15 5651 2082
spec 17523 17461 17524
* 5651 2248
+ 16467 17526
* 5653 51
* 5653 8449
+ 17528 17529
= 17530 1
+ 5651 17526
+ 5653 17529
= 17533 17521
= 17529 1
* 1 17459
* 5 17536
* 5 16173
* 17 17538
= 17539 1
* 64 17459
spec 9183 17459 9184
* 59 17459
* 69 16173
* 1 16173
= 17544 17545
refl 17543
law 17547
subst 17546 59 64 2251 17548
= 1 17544
spec 84 17459 9230
subst 17550 17543 17537 17551 17548
subst 17540 17543 17541 17549 17552
subst 17540 17541 17461 17542 17553
* 17 2248
* 5 17555
* 112 8449
* 17 17557
= 17558 70
= 17557 1
* 2248 17
* 8449 1
* 5 478
= 17562 17563
spec 85 17 8996
spec 17564 17 17565
* 70 17
* 148 112
= 17568 5685
spec 5708 1 5709
refl 17567
law 17571
subst 17569 70 2248 17570 17572
= 1 17568
spec 16407 1 16408
spec 5676 17 17575
subst 17574 17567 17555 17576 17572
subst 17560 17567 17561 17573 17577
subst 17560 17561 17536 17566 17578
refl 17556
law 17580
subst 17559 17555 17536 17579 17581
spec 5719 2248 5720
subst 17535 17556 17537 17582 17583
subst 17535 17537 17461 17554 17584
refl 17532
law 17586
subst 17534 17526 17461 17585 17587
+ 1 17529
= 17530 17589
spec 53 5651 2082
refl 17527
law 17592
subst 17590 16467 5651 17591 17593
subst 17531 17532 17520 17588 17594
* 5653 456
+ 17528 5717
= 17596 17597
* 16193 8
* 16193 5
+ 17600 16401
= 17599 17601
all 17602
spec 74 5651 2082
spec 17603 51 17604
spec 17598 2248 17605
subst 17519 17527 17520 17595 17606
subst 17519 17520 17476 17525 17607
refl 17516
law 17609
subst 17518 17510 17476 17608 17610
+ 1 17513
= 17514 17612
= 17512 1
* 51 51
* 51 2248
+ 17615 17616
* 51 8449
+ 17615 17618
= 17619 1
+ 51 17616
+ 51 17618
= 17622 456
spec 56 2248 2082
refl 17621
law 17625
subst 17623 17616 2248 17624 17626
+ 1 17618
= 17619 17628
spec 56 51 2082
refl 17617
law 17631
subst 17629 17615 51 17630 17632
subst 17620 17621 17470 17627 17633
* 51 456
+ 17615 55
= 17635 17636
spec 9117 51 9118
spec 17637 2248 17638
subst 17614 17617 17470 17634 17639
refl 17511
law 17641
subst 17613 17509 17470 17640 17642
subst 17515 17516 17477 17611 17643
* 17472 1
+ 55 5717
= 17645 17646
spec 7883 5651 7884
spec 17647 17470 17648
subst 17475 17511 17477 17644 17649
subst 17475 17477 17464 17508 17650
* 17469 625
* 17472 17453
= 17653 17645
= 17453 1
+ 2248 51
+ 1 8449
= 17489 17657
spec 15 2248 2082
spec 17658 51 17659
s 2248
+ 8449 51
= 1 17662
= 17662 1
+ 2248 0
s 17665
+ 8449 0
s 17667
= 17668 193
add0 2248
law 17670
refl 17666
law 17672
subst 17669 17665 2248 17671 17673
addS 2248 0
law 17675
subst 17664 17666 17661 17674 17676
refl 17656
law 17678
subst 17663 17656 17661 17677 17679
= 17453 193
refl 625
law 17682
subst 17681 70 2248 17570 17683
subst 17655 17661 17656 17680 17684
subst 17655 17656 17470 17660 17685
refl 17652
law 17687
subst 17654 625 17470 17686 17688
* 1 17453
= 17466 17690
= 17465 1
+ 5651 51
spec 17523 51 17524
s 5651
+ 5653 51
= 1 17696
= 17696 1
+ 5651 0
s 17699
+ 5653 0
s 17701
= 17702 193
add0 5651
law 17704
refl 17700
law 17706
subst 17703 17699 5651 17705 17707
addS 5651 0
law 17709
subst 17698 17700 17695 17708 17710
refl 17693
law 17712
subst 17697 17693 17695 17711 17713
= 17465 193
refl 630
law 17716
subst 17715 69 5651 5710 17717
subst 17692 17695 17693 17714 17718
subst 17692 17693 17469 17694 17719
refl 631
law 17721
subst 17691 630 17469 17720 17722
subst 17468 17652 17471 17689 17723
subst 17468 17471 17464 17651 17724
subst 17467 631 17464 17725 17722
+ 17463 51
+ 8449 5653
+ 17478 17728
+ 17729 51
= 17730 1
+ 51 17462
+ 17461 17732
+ 17478 456
+ 51 17487
= 17734 17735
* 17 16196
+ 17737 8
+ 17737 1
+ 5 17739
= 17738 17740
all 17741
spec 34 17461 2082
spec 17742 51 17743
spec 17736 17462 17744
+ 17462 51
+ 17461 17746
+ 17728 51
+ 17478 17748
= 17749 17487
= 17748 1
+ 2248 17469
+ 8449 456
= 17753 17504
spec 17496 51 17497
spec 17754 5651 17755
+ 2248 17693
+ 8449 17696
= 17758 17489
refl 17757
law 17760
subst 17759 17693 17469 17694 17761
+ 17728 1
+ 8449 17521
= 17763 17764
+ 8495 5
+ 17766 1
= 17767 17492
all 17768
spec 23 2248 2082
spec 17769 5651 17770
spec 17765 51 17771
subst 17751 17757 17752 17762 17772
subst 17751 17752 17732 17756 17773
refl 17747
law 17775
subst 17750 17746 17732 17774 17776
+ 17729 1
+ 17478 17763
= 17778 17779
+ 17737 5
+ 17781 1
= 17782 17738
all 17783
spec 23 17461 2082
spec 17784 17462 17785
spec 17780 51 17786
subst 17731 17747 17733 17777 17787
subst 17731 17733 17464 17745 17788
s 17463
= 1 17730
+ 17463 0
s 17792
+ 17729 0
s 17794
= 17795 193
add0 17463
law 17797
refl 17793
law 17799
subst 17796 17792 17463 17798 17800
addS 17463 0
law 17802
subst 17731 17793 17790 17801 17803
refl 17727
law 17805
subst 17791 17727 17790 17804 17806
= 17457 193
= 17456 1
* 1 5651
+ 17810 5
+ 1 17811
* 17 17812
* 5 5653
+ 17814 17
+ 5 17815
* 112 17816
= 17817 1
* 17 17811
+ 70 17819
* 112 17815
+ 148 17821
= 17822 1
+ 2248 17819
+ 8449 17821
= 17825 17489
= 17821 1
* 17 17810
+ 17828 69
* 112 17814
+ 17830 572
= 17831 1
+ 17461 69
+ 17478 572
= 17834 17487
refl 17833
law 17836
subst 17835 69 5651 5710 17837
+ 1 572
= 17831 17839
= 17830 1
* 17 5651
* 1 17842
* 5 16842
= 17844 59
= 16842 1
* 5651 17
spec 5719 17 5720
* 69 17
= 16848 5685
refl 17849
law 17851
subst 17850 69 5651 5710 17852
= 1 16848
* 572 1
* 112 70
= 17855 17856
spec 16407 5 16408
spec 17857 17 17858
subst 17854 17849 17842 17859 17852
subst 17846 17849 17847 17853 17860
subst 17846 17847 17460 17848 17861
refl 17843
law 17863
subst 17845 17842 17460 17862 17864
* 2248 5651
spec 17564 5651 17565
* 70 5651
* 148 5653
= 17869 16172
refl 17868
law 17871
subst 17870 70 2248 17570 17872
= 1 17869
spec 5676 5651 17575
subst 17874 17868 17828 17875 17872
subst 17841 17868 17866 17873 17876
subst 17841 17866 17843 17867 17877
subst 17841 17843 17461 17865 17878
refl 17829
law 17880
subst 17840 17828 17461 17879 17881
subst 17832 17833 17476 17838 17882
+ 17814 1
* 112 17884
+ 17830 478
= 17885 17886
spec 16374 17810 16375
spec 17887 5 17888
subst 17827 17829 17476 17883 17889
refl 17824
law 17891
subst 17826 17819 17476 17890 17892
+ 1 17821
= 17822 17894
refl 17820
law 17896
subst 17895 70 2248 17570 17897
subst 17823 17824 17482 17893 17898
spec 16374 1 16375
spec 9642 17811 17900
subst 17818 17820 17482 17899 17901
subst 17818 17482 17463 17499 17902
= 17456 478
= 17455 1
+ 17811 1
+ 17815 5
= 17907 1
+ 17810 13
+ 17814 8
+ 5 17884
= 17910 17911
* 17 16193
+ 17913 8
+ 17913 1
+ 5 17915
= 17914 17916
all 17917
spec 34 17810 2082
spec 17918 1 17919
spec 17912 5 17920
+ 17810 8
+ 17814 18
= 17923 17884
refl 17922
law 17925
subst 17924 8 13 15775 17926
+ 17815 1
+ 17814 25
= 17928 17929
+ 17913 5
+ 17931 1
= 17932 17914
all 17933
spec 23 17810 2082
spec 17934 5 17935
spec 17930 1 17936
subst 17908 17922 17909 17927 17937
subst 17908 17909 17812 17921 17938
= 17455 13
= 17454 1
* 5 17470
* 17 17473
= 17943 1
+ 5 17810
spec 14946 17810 14947
* 5 2248
+ 5562 17947
* 17 8449
+ 15589 17949
= 17950 1
+ 5 17947
+ 17 17949
= 17953 25
= 17949 1
* 64 17
spec 9183 17 9184
* 59 17
* 69 112
= 17959 5685
refl 17958
law 17961
subst 17960 59 64 2251 17962
= 1 17959
spec 84 17 9230
subst 17964 17958 17947 17965 17962
subst 17955 17958 17956 17963 17966
subst 17955 17956 17810 17957 17967
refl 17952
law 17969
subst 17954 17947 17810 17968 17970
+ 1 17949
= 17950 17972
refl 17948
law 17974
subst 17973 5562 5 15607 17975
subst 17951 17952 17945 17971 17976
spec 15614 2248 15615
subst 17944 17948 17945 17977 17978
subst 17944 17945 17811 17946 17979
= 17454 70
refl 626
law 17982
subst 17981 625 17470 17686 17983
subst 17941 17942 17811 17980 17984
refl 627
law 17986
subst 17940 626 17811 17985 17987
subst 17905 17906 17812 17939 17988
refl 628
law 17990
subst 17904 627 17812 17989 17991
subst 17809 17813 17463 17903 17992
refl 629
law 17994
subst 17808 628 17463 17993 17995
subst 17458 17790 17727 17807 17996
subst 17458 17727 17464 17789 17997
subst 17458 17464 631 17726 17998
gen 17999
gen 18000
gen 18001
mp 635 17452 18002
intro 18003
* 12329 5
* 12939 1
s 18006
= 18005 18007
imp 18008 89
all 18009
imp 18010 89
imp 18011 89
all 18012
imp 18013 89
= 58 234
imp 18015 89
all 18016
spec 13708 193 2082
spec 460 1 2082
mp 460 18018 18019
imp 853 186
imp 13575 18021
spec 17114 17 17115
spec 18022 112 18023
+ 193 5
= 18025 17
spec 644 5 2082
+ 6 17
= 18028 1
+ 51 13
+ 168 5
= 1 18031
= 18031 1
+ 51 17
+ 18034 5
= 18035 1
+ 51 18
= 18037 456
refl 7519
law 18039
subst 18038 8 13 15775 18040
+ 18034 1
+ 51 25
= 18042 18043
spec 7521 5 7522
spec 18044 1 18045
subst 18036 7519 18030 18041 18046
= 18031 13
= 168 1
+ 5 51
spec 14946 51 14947
+ 17 51
= 1 18052
= 18052 1
s 5298
s 5300
= 18056 193
refl 18055
law 18058
subst 18057 5298 5 5557 18059
addS 5 0
law 18061
subst 18054 18055 6 18060 18062
refl 18050
law 18064
subst 18053 18050 6 18063 18065
subst 18049 18050 7517 18051 18066
refl 7
law 18068
subst 18048 6 7517 18067 18069
subst 18033 7518 18030 18047 18070
subst 18032 7 18030 18071 18069
+ 456 5
spec 7521 1 7522
spec 7520 5 18074
= 18028 42
= 6 1
+ 1 51
spec 15 1 2082
spec 14 51 18079
= 1 18050
= 18050 1
+ 1 0
s 18083
= 18055 193
add0 1
law 18086
refl 18084
law 18088
subst 18085 18083 1 18087 18089
addS 1 0
law 18091
subst 18082 18084 193 18090 18092
refl 18078
law 18094
subst 18081 18078 193 18093 18095
subst 18077 18078 456 18080 18096
refl 18025
law 18098
subst 18076 193 456 18097 18099
subst 18029 18073 18030 18075 18100
subst 18029 18030 7 18072 18101
subst 18029 7 17 2082 18102
mp 18026 18027 18103
intro 18104
mp 646 18024 18105
mp 1770 18106 2082
mp 5049 18020 18107
* 13854 5
s 17375
= 18109 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
all 18115
imp 18116 89
* 12329 1
* 12328 12328
* 12328 18119
s 18120
= 18118 18121
imp 18122 89
all 18123
= 456 12328
imp 18125 89
all 18126
imp 18127 89
spec 570 603 2082
spec 6502 234 6503
mp 6492 18130 6505
mp 13755 18131 2082
mp 18128 18129 18132
* 296 298
s 18134
* 18135 5
s 17360
= 18136 18137
imp 18138 89
all 18139
imp 18140 89
imp 18141 89
all 18142
imp 18143 89
* 335 17
* 335 13853
* 18145 18146
+ 18147 5
* 13854 18148
= 18149 18110
imp 18150 89
all 18151
imp 18152 89
* 373 12328
* 10568 18154
+ 18155 1
spec 18142 18156 2082
* 12329 18156
* 12939 18155
s 18159
= 18158 18160
spec 18151 18155 2082
= 18149 1
* 12329 18155
+ 18164 18118
* 13854 18147
+ 18166 18109
= 18167 1
+ 18164 18121
* 13853 13853
* 13853 18170
s 18171
+ 18166 18172
= 18173 1
* 735 18155
s 18175
+ 18164 18176
* 12877 18147
s 18178
+ 18166 18179
= 18180 1
+ 12329 735
* 18182 18155
s 18183
+ 13854 12877
* 18185 18147
s 18186
* 1 18147
s 18188
= 18187 18189
= 1 12968
= 12968 1
+ 373 168
* 18193 375
s 18194
+ 335 373
* 18196 337
s 18197
= 18198 1
+ 12328 735
s 18200
= 1 18185
+ 13854 1
+ 13853 1
s 18204
= 18203 18205
spec 11 12328 2082
spec 18206 735 18207
refl 18182
law 18209
subst 18202 18182 18201 18208 18210
= 18198 193
* 18196 1
+ 789 527
= 18213 18214
+ 296 5
* 18216 1
+ 6634 59
= 18217 18218
all 18219
spec 80 373 2082
spec 18220 168 18221
spec 18215 375 18222
refl 18195
law 18224
subst 18212 18194 18200 18223 18225
subst 18199 18201 18182 18211 18226
s 6301
= 12968 18228
s 1455
= 1 18196
addS 373 17
law 18232
refl 18193
law 18234
subst 18231 18193 18230 18233 18235
= 296 193
+ 335 112
= 1 18238
refl 1455
law 18240
subst 18239 1455 127 2082 18241
refl 335
law 18243
subst 18237 127 1455 18242 18244
subst 15743 18230 18193 18236 18245
refl 12939
law 18247
subst 18229 335 18193 18246 18248
subst 18192 18195 18182 18227 18249
subst 18191 12939 18182 18250 18248
refl 18184
law 18252
subst 18190 18182 12939 18251 18253
+ 18164 18175
s 18255
+ 18166 18178
s 18257
= 18258 193
= 1 18186
* 18185 1
* 13854 1
* 12877 1
+ 18262 18263
= 18261 18264
+ 18135 5
* 18266 1
* 18135 1
+ 18268 59
= 18267 18269
all 18270
spec 80 12329 2082
spec 18271 735 18272
spec 18265 18155 18273
refl 18183
law 18275
subst 18260 18183 18255 18274 18276
refl 18256
law 18278
subst 18259 18255 18183 18277 18279
addS 18164 18175
law 18281
subst 18181 18256 18184 18280 18282
subst 18181 18184 18160 18254 18283
+ 18166 193
= 18173 18285
= 1 18178
= 18178 1
* 168 10568
* 375 18154
* 18289 18290
* 337 18146
* 1 18292
= 18293 18171
* 373 18145
= 1 18295
= 18295 1
* 373 273
* 335 12093
= 18299 789
refl 18298
law 18301
subst 18300 273 375 2082 18302
+ 17814 8449
+ 5651 18304
+ 5 18305
= 1 18299
= 18299 1
+ 5 5651
* 16315 18309
* 15722 16176
= 18311 1
+ 18309 18304
+ 16176 1
+ 17 17521
= 18314 18315
spec 15495 5651 15496
spec 18316 18304 18317
* 51 18309
* 112 18309
+ 18319 18320
* 51 16176
* 127 16176
+ 18322 18323
= 18324 1
+ 18309 18320
+ 16176 18323
= 18327 18314
= 18323 1
+ 8449 17814
+ 1 8495
= 17493 18331
spec 15 8449 2082
spec 18332 17814 18333
* 112 5651
+ 148 18335
* 127 5653
+ 146 18337
= 18338 1
+ 8449 18335
+ 8495 18337
= 18341 17493
= 18337 1
* 5 572
* 17 10298
= 18345 70
refl 18344
law 18347
subst 18346 572 5653 16549 18348
* 8449 17
* 8495 1
* 17 8962
= 18351 18352
spec 5677 112 5678
spec 18353 17 18354
* 148 17
* 146 112
= 18357 5685
refl 18356
law 18359
subst 18358 148 8449 16881 18360
= 1 18357
* 146 1
* 127 70
= 18363 18364
spec 8947 5 8948
spec 18365 17 18366
subst 18362 18356 18335 18367 18360
subst 18343 18356 18350 18361 18368
subst 18343 18350 18344 18355 18369
subst 18343 18344 17814 18349 18370
refl 18340
law 18372
subst 18342 18335 17814 18371 18373
+ 1 18337
= 18338 18375
refl 18336
law 18377
subst 18376 148 8449 16881 18378
subst 18339 18340 18330 18374 18379
* 127 25
+ 146 8962
= 18381 18382
* 234 8
+ 5681 8999
= 18384 18385
all 18386
spec 74 112 2082
spec 18387 5 18388
spec 18383 5651 18389
subst 18329 18336 18330 18380 18390
subst 18329 18330 18304 18334 18391
refl 18326
law 18393
subst 18328 18320 18304 18392 18394
+ 1 18323
= 18324 18396
= 18322 1
* 51 5651
+ 238 18399
+ 7819 16926
= 18401 1
+ 5 18399
+ 17 16926
= 18404 25
spec 56 5651 2082
refl 18403
law 18407
subst 18405 18399 5651 18406 18408
+ 1 16926
= 18401 18410
refl 18400
law 18412
subst 18411 238 5 9280 18413
subst 18402 18403 18309 18409 18414
spec 16946 5651 16947
subst 18398 18400 18309 18415 18416
refl 18321
law 18418
subst 18397 18319 18309 18417 18419
subst 18325 18326 18313 18395 18420
spec 17041 18309 17042
subst 18312 18321 18313 18421 18422
subst 18312 18313 18306 18318 18423
* 16315 273
* 15722 12093
= 18426 17039
= 12093 1
* 18034 5
* 16315 17
= 18430 1
+ 238 69
+ 7819 572
= 18433 1
+ 5 69
+ 17 572
= 18436 25
refl 18435
law 18438
subst 18437 69 5651 5710 18439
= 18433 17839
refl 18432
law 18442
subst 18441 238 5 9280 18443
subst 18434 18435 18309 18440 18444
= 17020 17023
spec 7883 17 7884
spec 18446 5 18447
subst 18431 18432 18309 18445 18448
= 12093 2248
= 373 1
spec 13390 51 13391
= 1 16504
= 16504 1
= 16508 193
add0 17
law 18456
refl 18056
law 18458
subst 18455 5300 17 18457 18459
addS 17 0
law 18461
subst 18454 18056 168 18460 18462
refl 18052
law 18464
subst 18453 18052 168 18463 18465
subst 18451 18052 18034 18452 18466
refl 273
law 18468
subst 18450 168 18034 18467 18469
subst 18428 18429 18309 18449 18470
refl 18425
law 18472
subst 18427 273 18309 18471 18473
* 1 12093
= 18299 18475
subst 18476 373 16315 16521 18302
subst 18308 18425 18310 18474 18477
subst 18308 18310 18306 18424 18478
subst 18307 18298 18306 18479 18302
+ 5 8449
* 18034 18481
+ 17 8495
* 16315 18483
= 18484 1
+ 5651 17814
+ 18481 18486
+ 5653 17913
+ 18483 18488
= 18489 1
+ 8449 18486
+ 5 18491
+ 8495 18488
+ 17 18493
= 18494 25
= 18493 1
+ 5651 18330
+ 8495 17913
+ 5653 18498
= 18499 17521
refl 18497
law 18501
subst 18500 18330 18304 18334 18502
+ 8495 17521
+ 5653 17493
= 18504 18505
+ 8451 8
+ 8451 1
+ 5 18508
= 18507 18509
all 18510
spec 34 8449 2082
spec 18511 5651 18512
spec 18506 17814 18513
subst 18496 18497 18305 18503 18514
refl 18492
law 18516
subst 18495 18491 18305 18515 18517
+ 18483 1
+ 17 17493
= 18519 18520
spec 15495 8449 15496
spec 18521 18486 18522
subst 18490 18492 18306 18518 18523
* 51 18481
* 17 18481
+ 18525 18526
* 51 18483
* 112 18483
+ 18528 18529
= 18530 1
+ 18481 18526
+ 18483 18529
= 18533 18519
= 18529 1
+ 69 17949
* 112 8495
+ 572 18537
= 18538 1
+ 5651 17949
+ 5653 18537
= 18541 17521
= 18537 1
* 5651 112
spec 5719 112 5720
* 572 127
= 18546 9040
refl 17959
law 18548
subst 18547 69 5651 5710 18549
= 1 18546
spec 17857 112 17858
subst 18551 17959 17949 18552 18549
subst 18543 17959 18544 18550 18553
subst 18543 18544 17814 18545 18554
refl 18540
law 18556
subst 18542 17949 17814 18555 18557
+ 1 18537
= 18538 18559
refl 18536
law 18561
subst 18560 69 5651 5710 18562
subst 18539 18540 18486 18558 18563
* 112 25
+ 572 478
= 18565 18566
spec 16374 5 16375
spec 18567 8449 18568
subst 18535 18536 18486 18564 18569
refl 18532
law 18571
subst 18534 18526 18486 18570 18572
+ 1 18529
= 18530 18574
= 18528 1
+ 238 17618
* 51 8495
+ 7819 18578
= 18579 1
+ 5 17618
+ 17 18578
= 18582 25
spec 56 8449 2082
refl 18581
law 18585
subst 18583 17618 8449 18584 18586
+ 1 18578
= 18579 18588
refl 18577
law 18590
subst 18589 238 5 9280 18591
subst 18580 18581 18481 18587 18592
spec 16946 8449 16947
subst 18576 18577 18481 18593 18594
refl 18527
law 18596
subst 18575 18525 18481 18595 18597
subst 18531 18532 18487 18573 18598
spec 18446 18481 18447
subst 18485 18527 18487 18599 18600
subst 18485 18487 18306 18524 18601
* 18034 10568
* 16315 18145
= 18604 17020
= 18145 1
* 16315 5
* 15722 17
= 18608 1
+ 238 148
+ 7819 146
= 18611 1
+ 5 148
+ 17 146
= 18614 25
refl 18613
law 18616
subst 18615 148 8449 16881 18617
+ 1 146
= 18611 18619
refl 18610
law 18621
subst 18620 238 5 9280 18622
subst 18612 18613 18481 18618 18623
spec 17041 5 17042
subst 18609 18610 18481 18624 18625
= 18145 2248
refl 10568
law 18628
subst 18627 373 16315 16521 18629
subst 18606 18607 18481 18626 18630
refl 18603
law 18632
subst 18605 10568 18481 18631 18633
* 1 18145
= 18295 18635
refl 18289
law 18637
subst 18636 168 18034 18467 18638
subst 18297 18603 18482 18634 18639
subst 18297 18482 18306 18602 18640
subst 18297 18306 18298 18480 18641
subst 18297 18298 12328 18303 18642
subst 18296 18289 12328 18643 18638
* 13853 1
= 18645 18171
= 1 18292
= 18292 1
* 375 373
* 18649 12328
* 337 335
* 18651 13853
* 1 13853
= 18652 18653
spec 6315 373 6316
refl 18650
law 18656
subst 18654 18649 12328 18655 18657
= 1 18652
* 18651 1
* 337 789
= 18660 18661
spec 6346 373 6347
spec 18662 12328 18663
subst 18659 18650 18290 18664 18657
subst 18648 18650 18119 18658 18665
refl 18290
law 18667
subst 18647 18290 18119 18666 18668
refl 18120
law 18670
subst 18646 18119 18290 18669 18671
subst 18294 12328 18289 18644 18672
* 18145 1
* 12877 18674
* 18295 5634
= 18675 18676
* 12923 59
* 786 9495
= 18678 18679
all 18680
* 7794 59
* 1376 70
= 18682 18683
all 18684
all 18685
spec 578 168 2082
spec 18686 375 18687
spec 18681 10568 18688
spec 18677 18154 18689
subst 18288 18291 18120 18673 18690
refl 18175
law 18692
subst 18287 18175 18120 18691 18693
refl 18169
law 18695
subst 18286 18120 18175 18694 18696
subst 18174 18177 18160 18284 18697
+ 18166 1
= 18167 18699
refl 18165
law 18701
subst 18700 18118 18121 2082 18702
subst 18168 18169 18160 18698 18703
+ 18147 1
* 13854 18705
+ 18166 18262
= 18706 18707
* 18135 8
+ 18136 18268
= 18709 18710
all 18711
spec 74 12329 2082
spec 18712 18155 18713
spec 18708 1 18714
subst 18163 18165 18160 18704 18715
mp 18161 18162 18716
intro 18717
mp 18153 18157 18718
intro 18719
mp 18144 2082 18720
intro 18721
gen 18722
mp 18124 18133 18723
intro 18724
dne 18725
mp 18117 2082 18726
intro 18727
gen 18728
mp 18017 18108 18729
intro 18730
dne 18731
mp 18014 2082 18732
intro 18733
gen 18734
mp 601 2082 18735
intro 18736
dne 18737
intro 18738
intro 18739
intro 18740
intro 18741
gen 18742
gen 18743
gen 18744
gen 18745
mp 624 18004 18746
intro 18747
* 10298 69
= 18749 1
* 112 83
* 112 69
* 127 18752
= 18753 1
* 112 9182
* 146 148
= 1 18756
spec 18365 70 18366
refl 574
law 18759
subst 18757 574 18755 18758 18760
= 18753 8962
= 18752 1
* 17 148
= 1 18764
= 18764 1
= 18764 70
refl 9182
law 18768
subst 18767 70 2248 17570 18769
subst 18766 17947 17810 17968 18770
subst 18765 9182 17810 18771 18769
* 17 64
= 18335 1
* 1 69
= 18344 59
refl 18775
law 18777
subst 18776 69 5651 5710 18778
* 2248 5
spec 17564 5 17565
* 70 5
= 18356 2248
refl 18782
law 18784
subst 18783 70 2248 17570 18785
= 1 18356
spec 5676 5 17575
subst 18787 18782 18773 18788 18785
subst 18774 18782 18780 18786 18789
subst 18774 18780 18775 18781 18790
subst 18774 18775 17810 18779 18791
= 18752 478
refl 83
law 18794
subst 18793 59 64 2251 18795
subst 18763 18773 17810 18792 18796
subst 18763 17810 9182 18772 18797
refl 18751
law 18799
subst 18762 83 9182 18798 18800
subst 18754 18755 574 18761 18801
spec 16857 59 16858
subst 18750 18751 574 18802 18803
gen 18804
gen 18805
gen 18806
gen 18807
mp 579 18748 18808
intro 18809
spec 561 1 2082
mp 469 18811 2082
* 17 17459
s 18813
= 1403 18814
imp 18815 89
all 18816
imp 18817 89
s 59
* 6 18819
= 18820 565
spec 18816 18819 2082
s 64
* 193 18823
* 1 1
* 1 18825
s 18826
= 18824 18827
subst 4816 5 193 2082 5078
* 6 5
s 18830
* 12565 18831
= 18832 1
+ 18825 18826
+ 18825 18834
+ 18825 18835
+ 1 18836
+ 1 18837
+ 1 18838
+ 51 18839
+ 51 18840
* 193 193
* 193 18842
s 18843
* 6 6
* 6 18845
s 18846
= 1 18847
= 18847 1
+ 18840 51
+ 563 564
+ 563 18851
+ 563 18852
+ 5 18853
+ 5 18854
+ 5 18855
+ 51 18856
+ 18857 51
= 18858 1
+ 18839 51
+ 51 18860
+ 18856 51
+ 51 18862
= 18863 456
= 18862 1
+ 51 18838
+ 1 18866
spec 16976 18838 16978
+ 18838 51
+ 1 18869
+ 18855 51
+ 5 18871
= 18872 8
= 18871 1
+ 51 18837
+ 1 18875
spec 16976 18837 16978
+ 18837 51
+ 1 18878
+ 18854 51
+ 5 18880
= 18881 8
= 18880 1
+ 51 18836
+ 1 18884
spec 16976 18836 16978
+ 18836 51
+ 1 18887
+ 18853 51
+ 5 18889
= 18890 8
= 18889 1
+ 51 18835
+ 18825 18893
+ 563 456
+ 563 1
+ 51 18896
= 18895 18897
+ 17459 8
+ 17459 1
+ 5 18900
= 18899 18901
all 18902
spec 34 18825 2082
spec 18903 51 18904
spec 18898 18835 18905
+ 18835 51
+ 18825 18907
+ 18852 51
+ 563 18909
= 18910 18896
= 18909 1
+ 51 18834
+ 18825 18913
spec 18898 18834 18905
+ 18834 51
+ 18825 18916
+ 18851 51
+ 563 18918
= 18919 18896
= 18918 1
+ 51 18826
+ 18825 18922
spec 18898 18826 18905
+ 18826 51
+ 18825 18925
+ 564 51
+ 563 18927
= 18928 18896
+ 564 1
+ 1 564
= 18930 18931
spec 15 18826 2082
spec 18932 51 18933
refl 18926
law 18935
subst 18929 18925 18922 18934 18936
+ 18851 1
+ 563 18930
= 18938 18939
+ 17459 5
+ 18941 1
= 18942 18899
all 18943
spec 23 18825 2082
spec 18944 18826 18945
spec 18940 51 18946
subst 18921 18926 18923 18937 18947
subst 18921 18923 18913 18924 18948
refl 18917
law 18950
subst 18920 18916 18913 18949 18951
+ 18852 1
+ 563 18938
= 18953 18954
spec 18944 18834 18945
spec 18955 51 18956
subst 18912 18917 18914 18952 18957
subst 18912 18914 18893 18915 18958
refl 18908
law 18960
subst 18911 18907 18893 18959 18961
+ 18853 1
+ 563 18953
= 18963 18964
spec 18944 18835 18945
spec 18965 51 18966
subst 18892 18908 18894 18962 18967
subst 18892 18894 18884 18906 18968
refl 18888
law 18970
subst 18891 18887 18884 18969 18971
+ 18854 1
+ 5 18963
= 18973 18974
spec 22 18836 15536
spec 18975 51 18976
subst 18883 18888 18885 18972 18977
subst 18883 18885 18875 18886 18978
refl 18879
law 18980
subst 18882 18878 18875 18979 18981
+ 18855 1
+ 5 18973
= 18983 18984
spec 22 18837 15536
spec 18985 51 18986
subst 18874 18879 18876 18982 18987
subst 18874 18876 18866 18877 18988
refl 18870
law 18990
subst 18873 18869 18866 18989 18991
+ 18856 1
+ 5 18983
= 18993 18994
spec 22 18838 15536
spec 18995 51 18996
subst 18865 18870 18867 18992 18997
subst 18865 18867 18840 18868 18998
refl 18861
law 19000
subst 18864 18860 18840 18999 19001
+ 18857 1
+ 51 18993
= 19003 19004
spec 7521 18839 7522
spec 19005 51 19006
subst 18859 18861 18841 19002 19007
s 18840
= 1 18858
+ 18840 0
s 19011
+ 18857 0
s 19013
= 19014 193
add0 18840
law 19016
refl 19012
law 19018
subst 19015 19011 18840 19017 19019
addS 18840 0
law 19021
subst 18859 19012 19009 19020 19022
refl 18850
law 19024
subst 19010 18850 19009 19023 19025
= 18847 193
= 18846 1
+ 1 18825
+ 1 19029
+ 51 19030
* 456 19031
+ 5 563
+ 5 19033
+ 51 19034
* 7517 19035
= 19036 1
+ 1 18835
+ 19031 19038
+ 5 18852
+ 19035 19040
= 19041 1
+ 19030 19038
+ 51 19043
+ 19034 19040
+ 51 19045
= 19046 456
= 19045 1
+ 19029 19038
+ 1 19049
+ 19033 19040
+ 5 19051
= 19052 8
= 19051 1
+ 18825 19038
+ 1 19055
+ 563 19040
+ 5 19057
= 19058 8
+ 563 8
+ 5 18896
= 19060 19061
spec 18903 1 18904
spec 19062 18835 19063
refl 19056
law 19065
subst 19059 19055 18837 19064 19066
+ 19033 1
= 19068 19061
spec 22 18825 15536
spec 19069 19038 19070
subst 19054 19056 18838 19067 19071
refl 19050
law 19073
subst 19053 19049 18838 19072 19074
+ 19034 1
+ 5 19068
= 19076 19077
spec 22 19029 15536
spec 19078 19038 19079
subst 19048 19050 18839 19075 19080
refl 19044
law 19082
subst 19047 19043 18839 19081 19083
+ 19035 1
+ 51 19076
= 19085 19086
spec 7521 19030 7522
spec 19087 19038 19088
subst 19042 19044 18840 19084 19089
* 51 19031
* 1 19031
+ 19091 19092
* 51 19035
* 5 19035
+ 19094 19095
= 19096 1
+ 19031 19092
+ 19035 19095
= 19099 19085
= 19095 1
* 1 19030
+ 52 19102
* 5 19034
+ 5562 19104
= 19105 1
+ 1 19102
+ 5 19104
= 19108 8
= 19104 1
* 1 19029
+ 18825 19111
* 5 19033
+ 563 19113
= 19114 18896
* 5 8
+ 563 59
= 19116 19117
spec 73 1 15635
spec 19118 18825 19119
refl 19112
law 19121
subst 19115 19111 18834 19120 19122
spec 19118 19029 19119
subst 19110 19112 18835 19123 19124
refl 19107
law 19126
subst 19109 19102 18835 19125 19127
+ 1 19104
= 19105 19129
refl 19103
law 19131
subst 19130 52 1 5565 19132
subst 19106 19107 19038 19128 19133
spec 15649 19030 15650
subst 19101 19103 19038 19134 19135
refl 19098
law 19137
subst 19100 19092 19038 19136 19138
+ 1 19095
= 19096 19140
= 19094 1
* 51 19030
+ 17615 19143
* 51 19034
+ 17615 19145
= 19146 1
+ 51 19143
+ 51 19145
= 19149 456
= 19145 1
* 51 19029
+ 55 19152
* 51 19033
+ 238 19154
= 19155 1
+ 1 19152
+ 5 19154
= 19158 8
= 19154 1
* 51 18825
+ 55 19161
* 51 563
+ 238 19163
= 19164 1
+ 1 19161
+ 5 19163
= 19167 8
spec 56 18825 2082
refl 19166
law 19170
subst 19168 19161 18825 19169 19171
+ 1 19163
= 19164 19173
refl 19162
law 19175
subst 19174 55 1 9661 19176
subst 19165 19166 19029 19172 19177
spec 9117 1 9118
spec 9116 18825 19179
subst 19160 19162 19029 19178 19180
refl 19157
law 19182
subst 19159 19152 19029 19181 19183
+ 1 19154
= 19155 19185
refl 19153
law 19187
subst 19186 55 1 9661 19188
subst 19156 19157 19030 19184 19189
spec 9116 19029 19179
subst 19151 19153 19030 19190 19191
refl 19148
law 19193
subst 19150 19143 19030 19192 19194
+ 1 19145
= 19146 19196
refl 19144
law 19198
subst 19197 17615 51 17630 19199
subst 19147 19148 19031 19195 19200
spec 17637 19030 17638
subst 19142 19144 19031 19201 19202
refl 19093
law 19204
subst 19141 19091 19031 19203 19205
subst 19097 19098 19039 19139 19206
spec 7883 1 7884
spec 7882 19031 19208
subst 19037 19093 19039 19207 19209
subst 19037 19039 18840 19090 19210
* 456 18842
* 7517 18845
= 19213 7880
= 18845 1
* 456 456
* 7517 7517
= 19217 1
+ 456 19029
spec 7520 19029 18074
* 1 456
+ 17635 19221
* 51 7517
* 5 7517
+ 19223 19224
= 19225 1
+ 456 19221
+ 7517 19224
= 19228 7518
= 19224 1
+ 52 18825
+ 5562 563
+ 1 563
= 19232 19233
refl 19231
law 19235
subst 19234 52 1 5565 19236
spec 15649 1 15650
subst 19230 19231 19029 19237 19238
refl 19227
law 19240
subst 19229 19221 19029 19239 19241
+ 1 19224
= 19225 19243
= 19223 1
+ 17615 238
= 19246 1
+ 51 55
+ 51 238
= 19249 456
refl 19248
law 19251
subst 19250 55 1 9661 19252
+ 1 238
= 19246 19254
refl 17636
law 19256
subst 19255 17615 51 17630 19257
subst 19247 19248 456 19253 19258
spec 17637 1 17638
subst 19245 17636 456 19259 19260
refl 19222
law 19262
subst 19244 17635 456 19261 19263
subst 19226 19227 19219 19242 19264
spec 7882 456 19208
subst 19218 19222 19219 19265 19266
subst 19218 19219 19031 19220 19267
* 456 193
* 7517 6
= 19270 7880
refl 19269
law 19272
subst 19271 193 456 18097 19273
* 1 6
= 18845 19275
refl 18842
law 19277
subst 19276 193 456 18097 19278
subst 19215 19269 19216 19274 19279
subst 19215 19216 19031 19268 19280
refl 19212
law 19282
subst 19214 18842 19031 19281 19283
* 1 18845
= 18846 19285
refl 18843
law 19287
subst 19286 193 456 18097 19288
subst 19028 19212 19032 19284 19289
subst 19028 19032 18840 19211 19290
refl 18844
law 19292
subst 19027 18843 18840 19291 19293
subst 18849 19009 18850 19026 19294
subst 18849 18850 18841 19008 19295
subst 18848 18844 18841 19296 19293
+ 51 456
+ 51 19029
* 19298 19299
+ 51 7517
+ 51 19033
* 19301 19302
= 19303 1
+ 1 19038
+ 51 19305
+ 19299 19306
+ 5 19040
+ 51 19308
+ 19302 19309
= 19310 1
+ 19029 19306
+ 51 19312
+ 19033 19309
+ 51 19314
= 19315 456
= 19314 1
+ 18825 19306
+ 1 19318
+ 563 19309
+ 5 19320
= 19321 8
= 19320 1
+ 18825 19305
+ 51 19324
+ 563 19308
+ 51 19326
= 19327 456
= 19326 1
spec 19062 19038 19063
subst 19329 19056 18838 19067 19330
refl 19325
law 19332
subst 19328 19324 18838 19331 19333
spec 18898 19305 18905
subst 19323 19325 18866 19334 19335
refl 19319
law 19337
subst 19322 19318 18866 19336 19338
spec 19069 19306 19070
subst 19317 19319 18867 19339 19340
subst 19317 18867 18840 18868 19341
refl 19313
law 19343
subst 19316 19312 18840 19342 19344
+ 19302 1
+ 51 19068
= 19346 19347
spec 7521 19029 7522
spec 19348 19306 19349
subst 19311 19313 18841 19345 19350
* 51 19299
* 456 19299
+ 19352 19353
* 51 19302
* 7517 19302
+ 19355 19356
= 19357 1
+ 19299 19353
+ 19302 19356
= 19360 19346
= 19356 1
+ 1 18834
+ 19299 19363
+ 5 18851
+ 19302 19365
= 19366 1
+ 19029 19363
+ 51 19368
+ 19033 19365
+ 51 19370
= 19371 456
= 19370 1
+ 18825 19363
+ 1 19374
+ 563 19365
+ 5 19376
= 19377 8
spec 19062 18834 19063
refl 19375
law 19380
subst 19378 19374 19038 19379 19381
spec 19069 19363 19070
subst 19373 19375 19305 19382 19383
refl 19369
law 19385
subst 19372 19368 19305 19384 19386
spec 19348 19363 19349
subst 19367 19369 19306 19387 19388
* 1 19299
+ 19352 19390
* 5 19302
+ 19355 19392
= 19393 1
+ 19299 19390
+ 19302 19392
= 19396 19346
= 19392 1
+ 52 19111
+ 5562 19113
= 19400 1
+ 1 19111
+ 5 19113
= 19403 8
refl 19402
law 19405
subst 19404 19111 18834 19120 19406
+ 1 19113
= 19400 19408
refl 19399
law 19410
subst 19409 52 1 5565 19411
subst 19401 19402 19363 19407 19412
spec 15649 19029 15650
subst 19398 19399 19363 19413 19414
refl 19395
law 19416
subst 19397 19390 19363 19415 19417
+ 1 19392
= 19393 19419
= 19355 1
+ 17615 19152
+ 17615 19154
= 19423 1
+ 51 19152
+ 51 19154
= 19426 456
refl 19425
law 19428
subst 19427 19152 19029 19181 19429
= 19423 19185
refl 19422
law 19432
subst 19431 17615 51 17630 19433
subst 19424 19425 19299 19430 19434
spec 17637 19029 17638
subst 19421 19422 19299 19435 19436
refl 19391
law 19438
subst 19420 19352 19299 19437 19439
subst 19394 19395 19364 19418 19440
spec 7882 19299 19208
subst 19362 19391 19364 19441 19442
subst 19362 19364 19306 19389 19443
refl 19359
law 19445
subst 19361 19353 19306 19444 19446
+ 1 19356
= 19357 19448
refl 19354
law 19450
subst 19449 19352 19299 19437 19451
subst 19358 19359 19307 19447 19452
* 19301 1
+ 55 7880
= 19454 19455
spec 7883 456 7884
spec 19456 19299 19457
subst 19304 19354 19307 19453 19458
subst 19304 19307 18841 19351 19459
* 193 1
s 19461
* 19298 19462
* 19301 18831
= 19464 19454
= 18831 1
+ 19029 51
+ 19033 51
= 19468 1
+ 51 18825
+ 1 19470
spec 16976 18825 16978
+ 18825 51
+ 1 19473
+ 563 51
+ 5 19475
= 19476 8
= 18896 19233
spec 15 18825 2082
spec 19478 51 19479
refl 19474
law 19481
subst 19477 19473 19470 19480 19482
spec 19069 51 19070
subst 19469 19474 19471 19483 19484
subst 19469 19471 19299 19472 19485
s 19029
= 1 19468
+ 19029 0
s 19489
+ 19033 0
s 19491
= 19492 193
add0 19029
law 19494
refl 19490
law 19496
subst 19493 19489 19029 19495 19497
addS 19029 0
law 19499
subst 19469 19490 19487 19498 19500
refl 19467
law 19502
subst 19488 19467 19487 19501 19503
= 18831 193
= 18830 1
* 456 1
* 7517 5
= 19508 1
+ 55 18825
+ 238 563
= 19511 19233
refl 19510
law 19513
subst 19512 55 1 9661 19514
spec 7882 1 19208
subst 19509 19510 19029 19515 19516
= 18830 64
refl 19461
law 19519
subst 19518 193 456 18097 19520
subst 19506 19507 19029 19517 19521
refl 19462
law 19523
subst 19505 19461 19029 19522 19524
subst 19466 19487 19467 19504 19525
subst 19466 19467 19299 19486 19526
refl 19463
law 19528
subst 19465 19462 19299 19527 19529
* 1 18831
= 18832 19531
s 193
= 12565 1
+ 456 51
+ 7517 51
= 19536 1
+ 51 18078
+ 51 18050
= 19539 456
refl 19538
law 19541
subst 19540 18078 456 18080 19542
spec 7520 51 18074
subst 19537 19538 19298 19543 19544
s 456
= 1 19536
+ 456 0
s 19548
+ 7517 0
s 19550
= 19551 193
add0 456
law 19553
refl 19549
law 19555
subst 19552 19548 456 19554 19556
addS 456 0
law 19558
subst 19537 19549 19546 19557 19559
refl 19535
law 19561
subst 19547 19535 19546 19560 19562
= 12565 193
refl 19533
law 19565
subst 19564 193 456 18097 19566
subst 19534 19546 19535 19563 19567
subst 19534 19535 19298 19545 19568
* 19533 19462
refl 19570
law 19571
subst 19532 19533 19298 19569 19572
subst 18833 19463 19300 19530 19573
subst 18833 19300 18841 19460 19574
subst 18833 18841 18844 19297 19575
subst 18828 193 5 18829 19576
mp 18821 18822 19577
intro 19578
mp 18818 2082 19579
intro 19580
gen 19581
mp 196 18812 19582
intro 19583
dne 19584
intro 19585
gen 19586
mp 571 18810 19587
intro 19588
mp 469 2089 2082
mp 2085 19590 3279
intro 19591
mp 192 3291 19592
intro 19593
gen 19594
mp 562 19589 19595
intro 19596
imp 549 89
all 19598
= 14240 17
imp 19600 89
all 19601
imp 19602 89
imp 19603 89
imp 834 19604
imp 19605 89
imp 19606 89
all 19607
imp 19608 89
* 193 5
spec 539 19610 2082
spec 19609 17 19611
imp 842 89
all 19613
imp 19614 89
spec 19613 1 2082
imp 14247 842
* 604 1
+ 19618 5
= 19619 375
imp 19620 89
all 19621
imp 19622 89
imp 19623 89
imp 12058 19624
imp 19625 89
imp 19626 12067
all 19627
= 542 337
imp 19629 89
all 19630
imp 19631 89
imp 19632 89
imp 263 19633
imp 19634 89
= 337 265
imp 19636 89
all 19637
imp 19638 89
imp 19639 89
imp 263 19640
imp 19641 89
imp 19635 19642
all 19643
all 19644
spec 553 112 2082
spec 19645 17 19646
spec 19628 5 19647
spec 19617 1 19648
mp 549 19649 2082
mp 272 19616 19650
intro 19651
mp 19615 2082 19652
intro 19653
gen 19654
mp 19599 19612 19655
intro 19656
dne 19657
gen 19658
gen 19659
gen 19660
mp 560 19597 19661
intro 19662
mp 548 2082 14386
intro 19664
dne 19665
mp 263 2082 19666
mp 546 2082 2082
intro 19668
intro 19669
mp 548 2082 19670
intro 19671
dne 19672
spec 687 1 2082
= 1 14399
subst 19675 542 127 2082 14407
subst 10531 542 265 14408 19676
mp 266 19674 19677
intro 19678
mp 689 2082 19679
intro 19680
gen 19681
mp 545 19673 19682
intro 19683
dne 19684
mp 269 19667 19685
intro 19686
intro 19687
gen 19688
gen 19689
gen 19690
gen 19691
mp 554 19663 19692
intro 19693
= 528 168
imp 19695 89
all 19696
imp 19697 89
imp 19698 89
imp 526 19699
imp 19700 89
imp 19701 89
all 19702
imp 19703 89
imp 538 19704
all 19705
= 7 168
imp 19707 89
all 19708
imp 19709 89
+ 1403 5
= 19711 0
imp 19712 89
all 19713
imp 19714 89
imp 19715 89
imp 19710 19716
imp 19717 89
imp 19718 89
all 19719
imp 19720 89
ind 538
+ 58 0
= 19723 0
imp 19724 89
all 19725
imp 19726 89
imp 19727 89
imp 460 19728
imp 19729 89
spec 19719 0 2082
mp 460 2082 18019
* 193 0
+ 19733 0
= 19734 0
spec 19725 0 2082
* 6 0
+ 19737 0
= 19738 1
mul0 193
law 19740
add0 19733
law 19742
subst 19739 19733 0 19741 19743
mp 19735 19736 19744
intro 19745
mp 19727 19732 19746
intro 19747
mp 19730 19731 19748
intro 19749
mp 19721 19722 19750
+ 789 5
= 19752 373
imp 19753 89
all 19754
imp 19755 89
imp 19756 89
imp 5092 19757
imp 19758 89
imp 19759 89
all 19760
imp 19761 89
mp 532 2082 2082
intro 19763
intro 19764
mp 534 2082 19765
intro 19766
dne 19767
+ 6634 5
= 19769 335
imp 19770 89
all 19771
imp 19772 89
imp 19773 89
imp 17219 19774
imp 19775 89
imp 19776 89
all 19777
imp 19778 89
= 6 373
imp 19780 89
= 4057 335
imp 19782 89
all 19783
imp 19784 89
+ 789 168
= 19786 373
imp 19787 89
all 19788
imp 19789 89
imp 19790 89
imp 19785 19791
imp 19792 89
spec 19777 6 2082
imp 18049 89
imp 19795 4127
imp 11157 19796
spec 210 6 2082
spec 19797 373 19798
mp 13592 19799 2082
mp 19781 19800 2082
mp 19785 2082 19801
+ 527 6
= 19803 168
spec 19788 1 2082
+ 786 168
= 19806 1
s 528
s 14429
= 19809 193
refl 19808
law 19811
subst 19810 528 17 2082 19812
addS 527 5
law 19814
subst 19807 19808 168 19813 19815
mp 19804 19805 19816
intro 19817
mp 19790 19802 19818
intro 19819
mp 19793 19794 19820
intro 19821
mp 19779 2082 19822
intro 19823
+ 789 0
= 19825 373
imp 19826 89
all 19827
imp 19828 89
imp 19829 89
imp 6496 19830
imp 19831 89
spec 19777 0 2082
spec 460 112 2082
mp 6496 2082 19834
* 373 193
+ 19836 0
= 19837 168
spec 19827 193 2082
+ 14832 0
= 19840 1
+ 527 373
= 14677 1
+ 64 1
+ 64 168
= 19844 19845
= 1 335
= 1 168
refl 6
law 19849
subst 19848 6 373 2082 19850
refl 373
law 19852
subst 19847 373 6 19851 19853
+ 58 6
refl 19855
law 19856
subst 19846 6 373 19854 19857
subst 19843 19803 168 19816 19858
mulS 373 1
law 19860
add0 19836
law 19862
subst 19841 19836 19842 19861 19863
subst 19841 19842 168 19859 19864
mp 19838 19839 19865
intro 19866
mp 19829 19835 19867
intro 19868
mp 19832 19833 19869
intro 19870
mp 19779 2082 19871
intro 19872
mp 19781 19824 19873
intro 19874
dne 19875
mp 19779 2082 19876
intro 19877
gen 19878
mp 531 19768 19879
intro 19880
dne 19881
intro 19882
mp 534 2082 14568
intro 19884
dne 19885
mp 526 19883 19886
mp 19762 2082 19887
intro 19888
gen 19889
mp 537 2082 19890
intro 19891
dne 19892
intro 19893
gen 19894
mp 19706 19751 19895
gen 19896
mp 540 19694 19897
intro 19898
imp 4132 508
imp 469 19900
all 19901
imp 19902 512
imp 19903 89
imp 19904 89
imp 469 19905
imp 19906 89
imp 19907 89
all 19908
imp 19909 89
imp 520 19910
all 19911
imp 3217 508
imp 469 19913
all 19914
imp 19915 200
imp 19916 89
imp 19917 89
imp 469 19918
imp 19919 89
imp 19920 89
all 19921
imp 19922 89
ind 520
= 59 168
imp 19925 89
all 19926
imp 19927 89
imp 3217 19928
imp 469 19929
all 19930
imp 102 89
imp 19931 19932
imp 19933 89
imp 19934 89
imp 460 19935
imp 19936 89
spec 19921 193 2082
= 456 0
imp 19939 89
all 19940
imp 19941 89
spec 181 0 2082
imp 108 469
imp 465 19944
all 19945
spec 125 51 2082
spec 19946 1 19947
spec 19945 0 19948
mp 469 19949 2082
mp 3217 19950 2082
mp 19942 19943 19951
intro 19952
dne 19953
intro 19954
intro 19955
gen 19956
mp 19931 2082 19957
mp 102 19958 14222
intro 19959
mp 19934 19732 19960
intro 19961
mp 19937 19938 19962
intro 19963
mp 19923 19924 19964
= 8 335
imp 19966 89
all 19967
imp 19968 89
imp 19969 508
imp 469 19970
all 19971
imp 853 89
imp 19972 19973
imp 19974 89
imp 19975 89
imp 469 19976
imp 19977 89
imp 19978 89
all 19979
imp 19980 89
* 5 168
= 456 19982
imp 19983 89
all 19984
imp 19985 89
* 17 373
= 59 19987
imp 19988 89
all 19989
imp 19990 89
imp 4132 19991
imp 469 19992
all 19993
= 113 19982
imp 19995 89
all 19996
imp 19997 89
imp 19998 89
imp 19994 19999
imp 20000 89
imp 20001 89
imp 19986 20002
imp 20003 89
spec 19979 19275 2082
= 456 168
imp 20006 89
all 20007
imp 20008 89
spec 476 1 2082
spec 475 6 20010
mp 469 20011 2082
spec 460 5 2082
mp 20009 20012 20013
mp 19986 2082 20014
imp 19848 89
= 70 112
imp 20017 89
all 20018
imp 20019 89
= 70 148
imp 20021 89
all 20022
imp 20023 89
imp 20020 20024
spec 489 1 2082
spec 488 5 20026
spec 20025 168 20027
imp 587 639
imp 469 20029
spec 20030 1 2082
mp 469 20031 2082
spec 491 17 17341
spec 209 168 14920
mp 4132 20034 2082
mp 20016 20035 2082
mp 526 20033 20036
mp 504 20032 20037
mp 508 20028 20038
mp 19991 2082 20039
intro 20040
= 64 19982
spec 19989 5 2082
= 2248 19987
subst 2132 1 168 2082 2137
* 1 373
= 527 20046
spec 66 168 2082
spec 20047 5 20048
subst 20044 168 1 20045 20049
mp 20042 20043 20050
intro 20051
mp 19991 2082 20052
intro 20053
mp 20016 20041 20054
intro 20055
dne 20056
intro 20057
intro 20058
gen 20059
mp 19994 2082 20060
= 8 19982
imp 20062 89
all 20063
imp 20064 89
spec 13382 1 13383
spec 15075 19275 20066
mp 121 20067 2082
spec 499 1 2082
spec 498 6 20069
mp 20009 20070 20013
mp 20065 20068 20071
mp 19998 20061 20072
intro 20073
mp 20001 20015 20074
intro 20075
mp 20004 20005 20076
intro 20077
intro 20078
mp 121 2082 2082
intro 20080
intro 20081
mp 513 2082 20082
intro 20083
dne 20084
mp 121 20079 20085
intro 20086
mp 511 2082 2082
intro 20088
intro 20089
mp 513 2082 20090
intro 20091
dne 20092
mp 511 20087 20093
intro 20094
mp 514 2082 2082
intro 20096
intro 20097
mp 516 2082 20098
intro 20099
dne 20100
mp 514 20095 20101
intro 20102
mp 516 2082 13553
intro 20104
dne 20105
mp 469 20103 20106
intro 20107
mp 517 20108 2082
mp 19981 2082 20109
intro 20110
gen 20111
mp 519 2082 20112
intro 20113
dne 20114
intro 20115
gen 20116
mp 19912 19965 20117
gen 20118
mp 522 19899 20119
intro 20120
+ 15589 1
= 20122 69
imp 20123 89
all 20124
imp 20125 89
= 25 15589
imp 20127 89
all 20128
imp 20129 89
= 113 16360
imp 20131 89
all 20132
imp 20133 89
+ 16360 1
= 20135 5
imp 20136 89
all 20137
imp 20138 89
imp 20139 121
imp 20134 20140
spec 15076 5562 15077
spec 20141 59 20142
= 5 5562
spec 14927 5562 14928
= 1 15589
refl 5562
law 20147
subst 20146 5562 5 15607 20148
mp 20144 20145 20149
mp 20130 20143 20150
= 20135 148
imp 20152 89
all 20153
imp 20154 89
imp 469 20155
imp 4825 20156
= 147 16371
imp 20158 89
all 20159
imp 20160 89
imp 108 20161
imp 4881 20162
all 20163
= 3443 112
imp 20165 89
all 20166
imp 20167 89
+ 5656 1
= 20169 148
imp 20170 89
all 20171
imp 20172 89
imp 108 20173
imp 20168 20174
all 20175
all 20176
spec 157 5 2082
spec 20177 5 20178
spec 20164 51 20179
spec 20157 1 20180
mp 5270 20181 13586
mp 469 20182 2082
mp 20126 20151 20183
intro 20184
gen 20185
gen 20186
mp 500 20121 20187
intro 20188
+ 18052 1
= 20190 18050
imp 20191 89
all 20192
imp 20193 89
= 7955 18
imp 20195 89
all 20196
imp 20197 89
imp 20198 15073
all 20199
spec 166 5 2082
spec 20200 1 20201
spec 164 51 20202
= 169 18050
imp 20204 89
all 20205
imp 20206 89
= 20190 168
imp 20208 89
all 20209
imp 20210 89
+ 16504 1
= 20212 373
imp 20213 89
all 20214
imp 20215 89
= 20212 5
imp 20217 89
all 20218
imp 20219 89
imp 11157 20220
imp 20216 20221
+ 15744 1
= 20223 17
imp 20224 89
all 20225
imp 20226 89
= 20223 5
imp 20228 89
all 20229
imp 20230 89
imp 108 20231
imp 20227 20232
all 20233
spec 125 18050 2082
spec 20234 6 20235
spec 20222 18078 20236
= 18050 6
imp 18054 20220
spec 110 18050 2082
spec 20239 6 20240
subst 19848 6 7517 18067 19850
subst 18054 7517 6 20242 18051
mp 20238 20241 20243
mp 20211 20237 20244
= 7 18050
imp 20246 89
all 20247
imp 20248 89
= 374 168
imp 20250 89
all 20251
imp 20252 89
imp 186 11157
imp 20253 20254
spec 11162 193 11163
spec 20255 18078 20256
mp 173 20257 2082
= 193 18078
imp 18077 186
spec 110 193 2082
spec 20260 18078 20261
subst 18081 18078 456 18080 18095
subst 18077 456 18078 20263 18097
mp 20259 20262 20264
mp 20249 20258 20265
mp 20207 20245 20266
mp 20194 20203 20267
intro 20268
gen 20269
gen 20270
mp 493 20189 20271
intro 20272
= 8962 572
imp 20274 89
all 20275
imp 20276 89
* 112 64
= 20278 69
spec 20275 64 2082
* 127 5651
= 20281 1
* 478 5
* 16371 17
= 20284 2248
refl 20283
law 20286
subst 20285 478 17 2082 20287
= 1 20284
spec 8947 1 8948
spec 16406 5 20290
subst 20289 20283 20278 20291 20287
subst 20282 20283 69 20288 20292
mp 20279 20280 20293
intro 20294
mp 20277 2082 20295
intro 20296
gen 20297
mp 481 2082 20298
intro 20299
dne 20300
intro 20301
gen 20302
gen 20303
gen 20304
mp 490 20273 20305
intro 20306
+ 17615 1
= 20308 69
imp 20309 89
all 20310
imp 20311 89
= 456 17615
imp 20313 89
all 20314
imp 20315 89
= 20308 5
imp 20317 89
all 20318
imp 20319 89
imp 20320 469
imp 20316 20321
spec 19946 17615 19947
spec 20322 59 20323
= 51 17615
= 51 1
imp 20326 469
spec 110 51 2082
spec 20327 17615 20328
= 1 17615
refl 17615
law 20331
subst 20330 17615 51 17630 20332
mp 20325 20329 20333
mp 20316 20324 20334
= 20308 148
imp 20336 89
all 20337
imp 20338 89
imp 469 20339
imp 716 20340
= 15133 16371
imp 20342 89
all 20343
imp 20344 89
imp 108 20345
imp 583 20346
all 20347
spec 15148 5 15149
spec 20348 51 20349
spec 20341 1 20350
mp 465 20351 2082
mp 469 20352 2082
mp 20312 20335 20353
intro 20354
intro 20355
gen 20356
gen 20357
mp 477 20307 20358
intro 20359
imp 97 460
spec 175 0 2082
spec 20361 1 20362
mp 97 20363 3245
gen 20364
mp 461 20360 20365
intro 20366
= 51 245
imp 20368 89
all 20369
imp 20370 89
imp 20371 89
imp 243 20372
imp 20373 89
= 51 265
imp 20375 89
all 20376
imp 20377 89
imp 20378 89
imp 263 20379
imp 20380 89
= 51 284
imp 20382 89
all 20383
imp 20384 89
imp 20385 89
imp 282 20386
imp 20387 89
imp 20381 20388
imp 440 20389
all 20390
all 20391
imp 20374 89
imp 20392 20393
imp 20394 89
imp 20395 89
imp 20374 20396
imp 20397 89
imp 20398 89
all 20399
imp 20400 89
spec 453 51 2082
s 17615
= 237 20403
imp 20404 89
all 20405
imp 20406 89
* 1 20403
+ 20408 51
= 51 20409
imp 20410 89
all 20411
imp 20412 89
imp 20413 89
imp 20407 20414
imp 20415 89
* 168 51
s 20417
= 7 20418
imp 20419 89
all 20420
imp 20421 89
* 1 20418
+ 20423 5
= 51 20424
imp 20425 89
all 20426
imp 20427 89
imp 20428 89
imp 20422 20429
imp 20430 89
* 276 51
s 20432
= 275 20433
imp 20434 89
all 20435
imp 20436 89
* 1 20433
+ 20438 273
= 51 20439
imp 20440 89
all 20441
imp 20442 89
imp 20443 89
imp 20437 20444
imp 20445 89
imp 20431 20446
imp 440 20447
all 20448
all 20449
imp 20416 89
imp 20450 20451
imp 20452 89
imp 20453 89
imp 20416 20454
imp 20455 89
spec 20399 51 2082
+ 236 0
= 20458 20403
spec 20405 0 2082
= 20458 1
+ 51 51
= 1 20403
= 20403 1
= 1 20462
= 20462 1
+ 51 0
s 20467
= 20468 193
refl 20468
law 20470
subst 20469 20467 51 5100 20471
addS 51 0
law 20473
subst 20466 20468 236 20472 20474
refl 20462
law 20476
subst 20465 20462 236 20475 20477
= 20403 193
refl 20403
law 20480
subst 20479 17615 51 17630 20481
subst 20464 236 20462 20478 20482
subst 20463 20403 20462 20483 20481
+ 20462 0
add0 20462
law 20486
= 20458 18083
refl 20458
law 20489
subst 20488 236 20462 20478 20490
subst 20461 20485 20462 20487 20491
subst 20461 20462 20403 20484 20492
mp 20459 20460 20493
intro 20494
mp 20407 2082 20495
* 0 20403
+ 20497 51
= 51 20498
spec 20411 0 2082
= 1 20498
= 20498 1
+ 0 51
spec 3 51 2082
= 20498 18078
= 20497 1
* 0 20462
spec 49 20462 2082
= 20497 48
refl 20497
law 20510
subst 20509 20403 20462 20483 20511
subst 20506 20507 0 20508 20512
refl 20498
law 20514
subst 20505 20497 0 20513 20515
subst 20502 20503 51 20504 20516
subst 20501 20498 51 20517 20515
mp 20499 20500 20518
intro 20519
mp 20413 20496 20520
intro 20521
mp 20416 2082 20522
mp 20450 2082 13636
mp 20416 20524 20522
intro 20525
mp 20453 20523 20526
intro 20527
mp 20456 20457 20528
intro 20529
mp 20401 20402 20530
intro 20531
mp 455 20367 20532
intro 20533
intro 3059
mp 232 2082 20535
spec 11162 1 11163
spec 17113 5 20537
mp 186 20538 2082
mp 204 20539 2082
mp 5265 13622 20540
intro 20541
dne 20542
intro 20543
mp 430 20536 20544
intro 20545
intro 20546
gen 20547
gen 20548
mp 436 20534 20549
intro 20550
imp 117 89
= 221 220
* 112 193
= 220 20554
imp 20555 4173
imp 1770 20556
= 20554 221
= 112 5
imp 20558 20559
imp 15073 20560
all 20561
spec 226 5 2082
spec 20562 17 20563
spec 20557 1 20564
imp 19973 587
spec 206 17 2082
spec 20566 5 20567
mp 20552 20568 2082
mp 598 20565 20569
* 112 6
= 1 20571
refl 220
law 20573
subst 20572 220 221 2082 20574
mp 20553 20570 20575
subst 4816 5 17 20576 5078
mp 37 2082 20577
intro 20578
= 20554 220
imp 20580 4171
imp 132 20581
* 127 193
= 20583 221
= 127 5
imp 20584 20585
imp 13379 20586
all 20587
spec 226 17 2082
spec 20588 5 20589
spec 20582 1 20590
mp 117 20591 2082
mp 222 20592 2082
mp 37 2082 20593
intro 20594
mp 20552 20579 20595
intro 20596
dne 20597
intro 20598
gen 20599
gen 20600
gen 20601
mp 230 20551 20602
intro 20603
= 19275 0
= 127 128
= 1 5389
refl 5308
law 20608
subst 20607 5308 112 16511 20609
subst 20606 0 1 3279 20610
subst 5643 113 17 2082 20611
intro 20612
= 19844 0
= 9215 0
imp 20615 191
spec 218 64 2082
spec 20616 1 20617
+ 5651 5
= 20619 1
= 1 19982
mulS 1 5
law 20622
refl 19275
law 20624
subst 20621 19275 19844 20623 20625
subst 20620 19275 0 2082 20626
mp 20614 20618 20627
mp 191 20613 20628
intro 20629
+ 20571 19275
+ 20571 0
= 20631 20632
+ 1 19982
= 20634 18083
= 19982 0
imp 20635 20636
+ 1 19987
= 20638 13
= 19987 5
imp 20639 20640
all 20641
spec 46 19275 2082
spec 20642 0 20643
spec 20637 20571 20644
* 127 168
+ 20646 19982
= 20647 1
* 113 6
* 7954 168
= 20650 1
* 17 6
* 112 168
= 20653 1
+ 20646 0
= 1 20655
add0 20571
law 20657
refl 20632
law 20659
subst 20656 20632 20571 20658 20660
= 1 20646
refl 20571
law 20663
subst 20662 20571 20652 2082 20664
subst 20654 20571 20632 20661 20665
* 1 168
= 20650 20667
refl 20649
law 20669
subst 20668 113 17 2082 20670
subst 20651 20652 20632 20666 20671
+ 8449 112
+ 64 20673
+ 1 20674
= 1 20650
* 13389 7517
+ 5 127
* 20678 18034
= 20679 1
+ 1 64
+ 20681 20673
+ 18309 1
+ 5 9215
= 20683 20684
spec 22 64 15536
spec 20685 20673 20686
* 1 7517
* 112 7517
+ 20688 20689
* 5 18034
* 127 18034
+ 20691 20692
= 20693 1
+ 20681 20689
+ 18309 20692
= 20696 20683
= 20692 1
+ 112 8449
spec 15962 8449 15963
+ 16360 148
* 127 51
+ 20702 146
= 20703 1
+ 112 148
+ 127 146
= 20706 128
refl 20705
law 20708
subst 20707 148 8449 16881 20709
= 20703 18619
spec 53 112 2082
refl 20701
law 20713
subst 20711 16360 112 20712 20714
subst 20704 20705 20699 20710 20715
* 127 456
+ 20702 8962
= 20717 20718
spec 18387 51 18388
spec 20719 5 20720
subst 20698 20701 20699 20716 20721
subst 20698 20699 20673 20700 20722
refl 20695
law 20724
subst 20697 20689 20673 20723 20725
+ 1 20692
= 20693 20727
= 20691 1
+ 52 64
+ 5562 5651
+ 1 5651
= 20731 20732
refl 20730
law 20734
subst 20733 52 1 5565 20735
spec 15649 5 15650
subst 20729 20730 20681 20736 20737
refl 20690
law 20739
subst 20728 20688 20681 20738 20740
subst 20694 20695 20682 20726 20741
* 20678 1
+ 59 8962
= 20743 20744
spec 79 112 15660
spec 20745 7517 20746
subst 20680 20690 20682 20742 20747
subst 20680 20682 20675 20687 20748
* 13389 6
* 20678 168
= 20751 20743
refl 20750
law 20753
subst 20752 6 7517 18067 20754
spec 15962 1 15963
subst 20668 113 13389 20756 20670
subst 20651 20750 20677 20755 20757
subst 20651 20677 20675 20749 20758
subst 20676 20649 20675 20759 20670
+ 20673 20681
+ 8495 127
+ 20762 18309
= 20763 1
+ 64 112
+ 1 20765
+ 8449 20766
+ 5651 127
+ 5 20768
+ 8495 20769
= 20770 1
+ 8449 20765
+ 1 20772
+ 8495 20768
+ 5 20774
= 20775 8
+ 8495 9215
+ 5651 17493
= 20777 20778
spec 18511 64 18512
spec 20779 112 20780
refl 20773
law 20782
subst 20776 20772 20674 20781 20783
spec 18511 1 18512
spec 17495 20765 20785
subst 20771 20773 20675 20784 20786
+ 112 20681
+ 8449 20788
+ 127 18309
+ 8495 20790
= 20791 17493
= 20790 1
+ 112 64
+ 1 20794
+ 127 5651
+ 5 20796
= 20797 8
spec 15962 64 15963
refl 20795
law 20800
subst 20798 20794 20765 20799 20801
spec 15983 64 15984
subst 20793 20795 20766 20802 20803
refl 20789
law 20805
subst 20792 20788 20766 20804 20806
+ 20762 1
+ 8495 128
= 20808 20809
+ 8451 5
+ 20811 1
= 20812 18507
all 20813
spec 23 8449 2082
spec 20814 112 20815
spec 20810 20681 20816
subst 20764 20789 20767 20807 20817
subst 20764 20767 20675 20787 20818
+ 20673 19275
+ 20762 19982
= 20821 20808
= 19982 1
= 19982 59
subst 20824 6 7517 18067 20625
subst 20823 20688 20681 20738 20825
refl 20820
law 20827
subst 20822 19275 20681 20826 20828
= 20647 20634
= 20646 1
= 20646 8962
subst 20832 6 7517 18067 20664
subst 20831 20689 20673 20723 20833
refl 20631
law 20835
subst 20830 20571 20673 20834 20836
subst 20648 20820 20761 20829 20837
subst 20648 20761 20675 20819 20838
subst 20648 20675 20649 20760 20839
subst 20648 20649 20632 20672 20840
mp 20633 20645 20841
mp 20605 20630 20842
mp 4171 2082 20843
intro 20844
gen 20845
mp 116 2082 20846
intro 20847
dne 20848
intro 20849
intro 20850
gen 20851
gen 20852
gen 20853
mp 227 20604 20854
intro 20855
+ 5 193
= 20857 0
= 193 0
imp 20858 20859
imp 217 20860
all 20861
= 18083 0
imp 20863 231
ind 217
mp 20864 20865 20535
= 9 0
nz 8
law 20868
s 18
= 20870 1
+ 17 6
= 1 20872
addS 5 1
law 20874
refl 20857
law 20876
subst 20873 20857 9 20875 20877
subst 20871 20857 0 2082 20878
mp 20867 20869 20879
intro 20880
dne 20881
intro 20882
intro 20883
gen 20884
mp 20862 20866 20885
gen 20886
mp 219 20856 20887
intro 20888
spec 12546 1 12547
mp 108 20890 2082
mp 187 20891 2082
mp 186 20538 20892
mp 204 20893 2082
mp 5265 13622 20894
intro 20895
dne 20896
intro 20897
intro 20898
gen 20899
gen 20900
mp 215 20889 20901
intro 20902
spec 1763 1 2082
= 4274 1
= 1 133
refl 135
law 20907
subst 20906 135 17 2082 20908
subst 2229 17 135 20909 2231
= 4274 128
+ 51 13389
+ 112 193
+ 127 6
= 1 20914
= 20914 1
+ 112 456
+ 127 7517
= 20918 1
+ 51 113
+ 51 7954
= 20921 456
refl 20920
law 20923
subst 20922 113 13389 20756 20924
+ 127 456
+ 51 128
= 20926 20927
spec 15974 51 15975
spec 20928 1 20929
subst 20919 20920 20912 20925 20930
= 20914 128
refl 20913
law 20933
subst 20932 193 456 18097 20934
subst 20916 20917 20912 20931 20935
subst 20915 20913 20912 20936 20934
+ 16315 1
+ 15722 5
= 20939 1
+ 15722 1
= 20941 20927
spec 7521 112 7522
spec 20942 1 20943
subst 20940 20920 20912 20925 20944
= 4274 13
refl 374
law 20947
subst 20946 373 16315 16521 20948
subst 20905 20938 20912 20945 20949
subst 20905 20912 20913 20937 20950
subst 20911 193 5 18829 20951
subst 20905 135 17 20910 20952
mp 1728 20904 20953
intro 20954
mp 1765 2082 20955
intro 20956
gen 20957
mp 196 3292 20958
intro 20959
dne 20960
mp 1731 2082 20961
intro 20962
= 112 113
= 1 5308
refl 5300
law 20966
subst 20965 5300 17 18457 20967
subst 20964 0 1 3279 20968
subst 2235 25 5 2082 20969
mp 37 2082 20970
intro 20971
dne 20972
mp 1731 2082 20973
intro 20974
mp 192 20963 20975
intro 20976
dne 20977
mp 1731 2082 20978
intro 20979
gen 20980
mp 107 2082 20981
intro 20982
dne 20983
intro 20984
intro 20985
gen 20986
gen 20987
mp 211 20903 20988
intro 20989
imp 1314 4066
all 20991
imp 206 20992
all 20993
imp 97 89
imp 20995 3217
all 20996
ind 206
mp 97 2082 3245
intro 20999
dne 21000
intro 21001
gen 21002
mp 20997 20998 21003
spec 175 1 2082
spec 174 17 21005
spec 20566 1 2082
= 336 6
imp 21008 89
all 21009
imp 21010 89
imp 853 21011
spec 175 17 2082
spec 21012 1 21013
mp 121 21014 2082
subst 4179 193 5 18829 21015
mp 1731 2082 21016
intro 21017
mp 512 21007 21018
mp 504 21006 21019
subst 19969 193 5 18829 21020
mp 3105 2082 21021
intro 21022
gen 21023
mp 196 3292 21024
intro 21025
dne 21026
mp 4066 2082 21027
intro 21028
spec 97 6 2082
subst 4132 0 1 3279 21030
mp 4066 2082 21031
intro 21032
mp 192 21029 21033
intro 21034
dne 21035
intro 21036
gen 21037
intro 21038
gen 21039
mp 20994 21004 21040
mp 207 20990 21041
intro 21042
imp 20859 89
= 6 193
imp 21045 89
all 21046
imp 21047 89
imp 21044 21048
imp 198 21049
all 21050
imp 231 89
= 0 193
imp 21053 89
all 21054
imp 21055 89
imp 21052 21056
ind 198
mp 231 2082 3059
intro 21059
dne 21060
intro 21061
mp 21057 21058 21062
= 193 193
spec 21046 1 2082
refl 193
law 21066
mp 21064 21065 21067
intro 21068
intro 21069
intro 21070
gen 21071
mp 21051 21063 21072
mp 199 21043 21073
intro 21074
spec 110 1 2082
spec 109 5 21076
subst 4816 5 1 2082 5078
mp 2132 21077 21078
mp 204 20539 21079
mp 5265 13622 21080
intro 21081
intro 21082
gen 21083
gen 21084
mp 190 21075 21085
intro 21086
nz 1
law 21088
= 20857 5298
+ 1 6
= 21091 18083
= 6 0
imp 21092 21093
+ 1 168
= 21095 13
= 168 5
imp 21096 21097
all 21098
spec 46 193 2082
spec 21099 0 21100
spec 21094 5 21101
= 20872 1
= 1 5300
refl 5298
law 21105
subst 21104 5298 5 5557 21106
subst 18033 5 5298 21107 2082
+ 17 7517
= 21109 1
+ 17 456
= 21111 18043
spec 15817 51 15818
spec 21112 1 21113
subst 21110 7519 18030 18041 21114
= 20872 25
subst 21116 193 456 18097 20877
subst 21103 16975 18030 21115 21117
subst 21103 18030 7 18072 21118
subst 21103 7 5298 21108 21119
mp 21090 21102 21120
mp 20859 21089 21121
mp 89 2082 21122
intro 21123
gen 21124
mp 179 2082 21125
intro 21126
dne 21127
intro 21128
gen 21129
mp 182 21087 21130
intro 21131
spec 20251 1 2082
+ 373 5
= 21134 193
= 1 135
refl 25
law 21137
subst 21136 25 5 2082 21138
subst 4816 5 25 21139 5078
= 21134 1
+ 51 42
s 25
s 135
= 1 21144
= 21144 1
+ 42 51
+ 5 112
+ 21148 51
= 21149 1
+ 1 18034
spec 16976 17 16978
+ 1 18052
+ 5 16504
= 21154 8
refl 21153
law 21156
subst 21155 18052 18034 18452 21157
+ 21148 1
= 21159 15815
spec 22 17 15536
spec 21160 51 21161
subst 21150 21153 21151 21158 21162
subst 21150 21151 21142 21152 21163
s 42
= 1 21149
+ 42 0
s 21167
+ 21148 0
s 21169
= 21170 193
add0 42
law 21172
refl 21168
law 21174
subst 21171 21167 42 21173 21175
addS 42 0
law 21177
subst 21150 21168 21165 21176 21178
refl 21147
law 21180
subst 21166 21147 21165 21179 21181
= 21144 193
spec 13390 1 13391
refl 21143
law 21185
subst 21183 25 42 21184 21186
subst 21146 21165 21147 21182 21187
subst 21146 21147 21142 21164 21188
subst 21145 21143 21142 21189 21186
+ 16315 5
= 21191 1
+ 51 135
= 21193 456
refl 18043
law 21195
subst 21194 25 42 21184 21196
= 20938 20920
spec 7521 17 7522
spec 21198 1 21199
subst 21192 18043 21142 21197 21200
= 21134 13
refl 169
law 21203
subst 21202 168 18034 18467 21204
subst 21141 18042 21142 21201 21205
subst 21141 21142 21143 21190 21206
subst 21135 25 5 21140 21207
mp 170 21133 21208
intro 21209
mp 20253 2082 21210
intro 21211
gen 21212
mp 107 2082 21213
intro 21214
dne 21215
intro 21216
gen 21217
gen 21218
mp 176 21132 21219
intro 21220
spec 130 1 2082
+ 113 5
= 21223 18
= 7955 113
= 7954 112
imp 21225 21226
= 13085 8
= 13084 5
imp 21228 21229
all 21230
spec 40 113 2082
spec 21231 17 21232
spec 21227 5 21233
+ 7954 17
= 21235 1
+ 1 21148
+ 133 5
= 1 21238
= 21238 1
+ 17 127
+ 21241 5
= 21242 1
+ 5 13389
spec 32 112 15833
+ 17 7954
= 21246 25
refl 15815
law 21248
subst 21247 113 13389 20756 21249
+ 21241 1
+ 17 128
= 21251 21252
spec 15495 112 15496
spec 21253 1 21254
subst 21243 15815 21244 21250 21255
subst 21243 21244 21237 21245 21256
= 21238 13
spec 15962 5 15963
refl 159
law 21260
subst 21258 135 21148 21259 21261
subst 21240 21159 21237 21257 21262
subst 21239 159 21237 21263 21261
+ 13389 5
+ 20678 17
= 21266 1
+ 1 135
+ 5 133
= 21269 8
refl 21268
law 21271
subst 21270 135 21148 21259 21272
+ 20678 1
= 21274 15982
spec 22 112 15536
spec 21275 5 21276
subst 21267 21268 21237 21273 21277
= 21235 42
refl 21223
law 21280
subst 21279 113 13389 20756 21281
subst 21236 21265 21237 21278 21282
subst 21236 21237 159 21264 21283
subst 21236 159 18 2082 21284
mp 21224 21234 21285
mp 114 21222 21286
intro 21287
mp 132 2082 21288
intro 21289
gen 21290
mp 162 2082 21291
intro 21292
dne 21293
intro 21294
gen 21295
gen 21296
gen 21297
mp 167 21221 21298
intro 21299
+ 8951 1
= 21301 146
imp 21302 89
all 21303
imp 21304 89
+ 8953 1
= 21306 8951
imp 21307 89
all 21308
imp 21309 89
+ 8449 8962
+ 8951 21311
= 21312 146
spec 21308 21311 2082
+ 8495 64
+ 8953 21315
= 21316 5685
= 1 15393
refl 698
law 21319
subst 21318 698 127 2082 21320
subst 2237 127 698 21321 2239
* 15393 5
+ 8495 21323
+ 8953 21324
* 15393 1
= 21325 21326
= 1 7954
refl 113
law 21329
subst 21328 113 17 2082 21330
subst 2229 17 113 21331 2231
= 21325 1
+ 8449 8451
+ 8991 21334
+ 64 21335
* 698 113
* 15393 7954
= 1 21338
= 21338 1
+ 5 234
* 21341 13389
+ 17 375
* 21343 20678
= 21344 1
+ 64 8449
+ 8991 8451
+ 21346 21347
+ 5651 8495
+ 6321 8468
+ 21349 21350
= 21351 1
+ 8449 21347
+ 64 21353
+ 8495 21350
+ 5651 21355
= 21356 9215
+ 8495 15467
+ 6321 17493
= 21358 21359
spec 18511 8991 18512
spec 21360 8451 21361
refl 21354
law 21363
subst 21357 21353 21335 21362 21364
+ 21349 1
= 21366 20778
spec 10124 8449 10125
spec 21367 21347 21368
subst 21352 21354 21336 21365 21369
* 5 13389
* 234 13389
+ 21371 21372
* 17 20678
* 375 20678
+ 21374 21375
= 21376 1
+ 21346 21372
+ 21349 21375
= 21379 21366
= 21375 1
+ 8999 8951
+ 6329 8953
= 21383 1
+ 8991 8951
+ 6321 8953
= 21386 15467
refl 21385
law 21388
subst 21387 8951 8451 8956 21389
+ 1 8953
= 21383 21391
refl 21382
law 21393
subst 21392 8999 8991 9004 21394
subst 21384 21385 21347 21390 21395
* 375 8
+ 6329 5635
= 21397 21398
spec 9079 1 9080
spec 21399 112 21400
subst 21381 21382 21347 21396 21401
refl 21378
law 21403
subst 21380 21372 21347 21402 21404
+ 1 21375
= 21376 21406
= 21374 1
+ 59 8449
+ 69 8495
= 21410 18331
refl 21409
law 21412
subst 21411 59 64 2251 21413
spec 72 112 9645
subst 21408 21409 21346 21414 21415
refl 21373
law 21417
subst 21407 21371 21346 21416 21418
subst 21377 21378 21348 21405 21419
* 21343 1
+ 70 5635
= 21421 21422
spec 9259 234 9260
spec 21423 13389 21424
subst 21345 21373 21348 21420 21425
subst 21345 21348 21336 21370 21426
* 21341 113
* 21343 7954
= 21429 21421
refl 21428
law 21431
subst 21430 113 13389 20756 21432
* 1 7954
= 21338 21434
spec 7622 5 7623
refl 21337
law 21437
subst 21435 698 21341 21436 21438
subst 21340 21428 21342 21433 21439
subst 21340 21342 21336 21427 21440
subst 21339 21337 21336 21441 21438
+ 8991 8449
+ 64 21443
+ 8451 21444
+ 6321 8495
+ 5651 21446
+ 8468 21447
= 21448 1
+ 8451 21443
+ 64 21450
+ 8468 21446
+ 5651 21452
= 21453 9215
= 21452 1
+ 8451 8449
+ 8991 21456
+ 8468 8495
+ 6321 21458
= 21459 15467
+ 8468 1
+ 1 8468
= 21461 21462
spec 15 8451 2082
spec 21463 8449 21464
refl 21457
law 21466
subst 21460 21456 21334 21465 21467
+ 8468 15467
+ 6321 21461
= 21469 21470
+ 8489 8
+ 8489 1
+ 5 21473
= 21472 21474
all 21475
spec 34 8451 2082
spec 21476 8991 21477
spec 21471 8449 21478
subst 21455 21457 21335 21468 21479
refl 21451
law 21481
subst 21454 21450 21335 21480 21482
+ 8468 9215
+ 5651 21461
= 21484 21485
spec 21476 64 21477
spec 21486 21443 21487
subst 21449 21451 21336 21483 21488
* 698 1
+ 8449 21490
+ 8451 21491
+ 8468 21324
= 21493 21461
= 21324 1
+ 64 8991
+ 8449 21496
+ 5651 6321
+ 8495 21498
= 21499 1
+ 8449 8991
+ 64 21501
+ 8495 6321
+ 5651 21503
= 21504 9215
spec 18332 8991 18333
refl 21502
law 21507
subst 21505 21501 21443 21506 21508
spec 20779 8991 20780
subst 21500 21502 21444 21509 21510
= 21324 17493
= 21323 1
* 21341 1
* 21343 5
= 21515 1
+ 59 8999
+ 69 6329
= 21518 1
+ 64 8999
+ 5651 6329
= 21521 9215
refl 21520
law 21523
subst 21522 8999 8991 9004 21524
= 21518 9659
refl 21517
law 21527
subst 21526 59 64 2251 21528
subst 21519 21520 21496 21525 21529
spec 21423 1 21424
subst 21516 21517 21496 21530 21531
= 21323 64
refl 21490
law 21534
subst 21533 698 21341 21436 21535
subst 21513 21514 21496 21532 21536
refl 21491
law 21538
subst 21512 21490 21496 21537 21539
subst 21495 21497 21444 21511 21540
refl 21492
law 21542
subst 21494 21491 21444 21541 21543
+ 1 21324
= 21325 21545
+ 8951 21491
refl 21547
law 21548
subst 21546 8951 8451 8956 21549
subst 21333 21492 21445 21544 21550
subst 21333 21445 21336 21489 21551
subst 21333 21336 21337 21442 21552
subst 21327 113 17 21332 21553
subst 21317 698 127 21322 21554
mp 21313 21314 21555
intro 21556
mp 21310 2082 21557
intro 21558
gen 21559
mp 116 2082 21560
intro 21561
dne 21562
mp 21305 2082 21563
intro 21564
gen 21565
mp 131 2082 21566
intro 21567
dne 21568
intro 21569
intro 21570
gen 21571
gen 21572
gen 21573
gen 21574
mp 158 21300 21575
intro 21576
+ 1033 1
= 21578 133
imp 21579 89
all 21580
imp 21581 89
+ 2363 1
= 21583 1033
imp 21584 89
all 21585
imp 21586 89
+ 1033 8
= 21588 133
spec 21585 8 2082
+ 2363 18
= 21591 13389
+ 15393 1
= 21591 21593
= 21591 1
+ 112 234
+ 5 21596
+ 1 21597
+ 698 113
+ 15393 7954
= 1 21600
= 21600 1
+ 21341 13389
+ 21343 20678
= 21604 1
+ 1 21596
+ 5 21606
spec 32 21596 15833
+ 234 13389
+ 5 21609
+ 375 20678
+ 17 21611
= 21612 25
= 21611 1
+ 1 1033
+ 5 2363
= 21616 8
spec 7622 112 7623
refl 21615
law 21619
subst 21617 1033 21596 21618 21620
+ 375 8
+ 5 1104
= 21622 21623
spec 7483 1 7484
spec 21624 112 21625
subst 21614 21615 21606 21621 21626
refl 21610
law 21628
subst 21613 21609 21606 21627 21629
+ 21343 1
+ 17 1104
= 21631 21632
spec 15495 234 15496
spec 21633 13389 21634
subst 21605 21610 21607 21630 21635
subst 21605 21607 21598 21608 21636
+ 21341 113
+ 21343 7954
= 21639 21631
refl 21638
law 21641
subst 21640 113 13389 20756 21642
+ 1 7954
= 21600 21644
refl 21599
law 21646
subst 21645 698 21341 21436 21647
subst 21602 21638 21603 21643 21648
subst 21602 21603 21598 21637 21649
subst 21601 21599 21598 21650 21647
+ 21596 13
+ 127 375
+ 21653 15545
= 21654 1
+ 1 21341
+ 112 21656
+ 5 21343
+ 127 21658
= 21659 1
+ 112 21341
+ 1 21661
+ 127 21343
+ 5 21663
= 21664 8
+ 127 25
= 21666 21252
spec 15974 5 15975
spec 21667 234 21668
refl 21662
law 21670
subst 21665 21661 21597 21669 21671
spec 15983 21341 15984
subst 21660 21662 21598 21672 21673
+ 234 13
+ 112 21675
+ 375 15545
+ 127 21677
= 21678 128
= 21677 1
+ 1 698
+ 5 15393
= 21682 8
refl 21681
law 21684
subst 21683 698 21341 21436 21685
spec 21624 5 21625
subst 21680 21681 21656 21686 21687
refl 21676
law 21689
subst 21679 21675 21656 21688 21690
+ 21653 1
+ 127 1104
= 21692 21693
+ 698 1
= 21695 15971
all 21696
spec 23 112 2082
spec 21697 234 21698
spec 21694 13 21699
subst 21655 21676 21657 21691 21700
subst 21655 21657 21598 21674 21701
+ 21596 8
+ 21653 18
= 21704 21692
refl 21703
law 21706
subst 21705 8 13 15775 21707
+ 1 18
= 21591 21709
refl 21588
law 21711
subst 21710 1033 21596 21618 21712
subst 21595 21703 21652 21708 21713
subst 21595 21652 21598 21702 21714
subst 21595 21598 21599 21651 21715
subst 21594 113 17 21332 21716
subst 21592 698 127 21322 21717
mp 21589 21590 21718
intro 21719
mp 21587 2082 21720
intro 21721
gen 21722
mp 116 2082 21723
intro 21724
dne 21725
mp 21582 2082 21726
intro 21727
gen 21728
mp 131 2082 21729
intro 21730
dne 21731
intro 21732
intro 21733
gen 21734
gen 21735
gen 21736
gen 21737
mp 145 21577 21738
intro 21739
= 7956 17
spec 20166 8 2082
+ 234 18
= 21743 1
= 21743 13
= 1 13084
subst 21746 7954 112 2082 13213
subst 3580 112 7954 21747 3582
+ 1 20678
+ 13084 5
= 1 21750
= 21750 1
+ 13386 5
= 21753 1
+ 5 10597
spec 32 127 15833
+ 17 698
= 21757 25
spec 10104 1 10105
refl 15982
law 21760
subst 21758 128 10597 21759 21761
+ 13386 1
+ 17 3443
= 21763 21764
spec 15495 127 15496
spec 21765 1 21766
subst 21754 15982 21755 21762 21767
subst 21754 21755 21749 21756 21768
= 21750 13
spec 10104 5 10105
refl 7955
law 21772
subst 21770 7954 20678 21771 21773
subst 21752 21274 21749 21769 21774
subst 21751 7955 21749 21775 21773
+ 127 13
+ 234 15545
= 21778 1
+ 5 13084
= 21780 8
refl 21644
law 21782
subst 21781 7954 20678 21771 21783
all 21624
spec 34 127 2082
spec 21785 1 21786
spec 15973 5 21787
subst 21779 21644 21749 21784 21788
= 21743 3443
refl 7956
law 21791
subst 21790 8 13 15775 21792
subst 21744 21777 21749 21789 21793
subst 21744 21749 7955 21776 21794
subst 21745 7954 112 21748 21795
subst 21744 113 17 21332 21796
mp 21741 21742 21797
intro 21798
mp 20168 2082 21799
intro 21800
gen 21801
mp 116 2082 21802
intro 21803
dne 21804
mp 15073 2082 21805
intro 21806
gen 21807
mp 116 2082 21808
intro 21809
dne 21810
intro 21811
intro 21812
gen 21813
gen 21814
gen 21815
mp 126 21740 21816
intro 21817
= 5298 1
spec 106 0 2082
= 5300 1
subst 21821 5 1 2082 5557
mp 21819 21820 21822
intro 21823
intro 21824
gen 21825
gen 21826
mp 111 21818 21827
intro 21828
= 18078 193
spec 100 51 2082
= 1 6
subst 21832 193 456 18097 21067
subst 18082 456 193 21833 18080
mp 21830 21831 21834
intro 21835
gen 21836
mp 103 21829 21837
intro 21838
spec 95 1 2082
spec 3 1 2082
mp 3 21840 21841
intro 21842
gen 21843
mp 98 21839 21844
intro 21845
= 18083 1
spec 90 0 2082
mp 21847 21848 18087
intro 21849
gen 21850
mp 93 21846 21851
intro 21852
* 69 193
* 17 221
= 21854 21855
imp 84 21856
all 21857
* 5 2246
= 404 21859
ind 84
* 5 0
* 17 0
= 21863 70
= 1 21862
mul0 1
law 21866
refl 2246
law 21868
subst 21865 2246 0 21867 21869
refl 21862
law 21871
subst 21864 0 2246 21870 21872
= 1 21863
mul0 5
law 21875
subst 21874 21862 0 21876 21872
subst 2085 21862 21859 21873 21877
mul0 59
law 21879
subst 2242 0 21859 21878 21880
mp 21860 21861 21881
* 572 6
= 21883 1
+ 82 69
* 572 5
+ 21886 572
= 21887 1
+ 83 69
+ 18752 572
= 21890 1
+ 59 5
* 17 21892
+ 69 17
* 112 21894
= 21895 478
= 1 20652
mulS 5 1
law 21898
refl 221
law 21900
subst 21897 221 21892 21899 21901
refl 21893
law 21903
subst 21896 21892 221 21902 21904
= 1 21895
+ 69 1
* 112 21907
+ 18752 478
= 21908 21909
spec 16374 59 16375
spec 21910 5 21911
subst 21906 21893 21889 21912 21904
subst 21891 21893 21855 21905 21913
= 21887 17839
refl 21885
law 21916
subst 21915 82 83 2082 21917
subst 21888 21889 21855 21914 21918
mulS 69 1
law 21920
subst 21884 21885 21855 21919 21921
intro 21922
gen 21923
mp 21858 21882 21924
gen 21925
gen 21926
mp 87 21853 21927
intro 21928
* 6568 5
= 21930 1
* 1 18
* 5 6568
= 21933 1
+ 2248 64
+ 8449 5651
= 21936 1
+ 70 64
+ 148 5651
+ 148 1
= 21939 21940
spec 66 1 2082
spec 65 5 21942
refl 21938
law 21944
subst 21941 64 59 21943 21945
= 21936 20732
spec 65 17 21942
refl 21935
law 21949
subst 21947 2248 70 21948 21950
subst 21937 21938 77 21946 21951
* 5 113
+ 8449 59
= 21953 21954
spec 73 17 15635
spec 21955 5 21956
subst 21934 21935 77 21952 21957
* 6568 1
* 1 6568
= 21959 21960
spec 66 18 2082
spec 21961 1 21962
subst 21931 21932 77 21958 21963
gen 21964
gen 21965
gen 21966
mp 81 21929 21967
intro 21968
* 17 20857
+ 69 220
= 21970 21971
imp 72 21972
all 21973
* 5 18083
+ 59 21862
= 21975 21976
ind 72
* 17 5298
= 21979 1
= 69 1
+ 59 0
+ 69 0
= 21983 21907
refl 21982
law 21985
subst 21984 0 21862 21877 21986
= 1 21983
add0 59
law 21989
subst 21988 21982 59 21990 21986
subst 21981 21982 21976 21987 21991
= 21979 70
refl 21975
law 21994
subst 21993 18083 1 18087 21995
subst 21980 59 21976 21992 21996
mp 21977 21978 21997
* 112 20872
= 21999 1
* 17 9
* 112 20870
= 22002 1
+ 68 17
* 112 18
+ 22005 112
= 22006 1
+ 71 17
+ 572 148
+ 22009 112
= 22010 1
+ 70 17
+ 69 22012
+ 148 112
+ 572 22014
+ 572 1
= 22015 22016
mulS 17 1
law 22018
subst 20572 220 22012 22019 20574
refl 22013
law 22021
subst 22017 22012 220 22020 22022
+ 22009 1
+ 572 21940
= 22024 22025
+ 10298 5
+ 22027 1
+ 10298 8
= 22028 22029
all 22030
spec 23 69 2082
spec 22031 70 22032
spec 22026 17 22033
subst 22011 22013 21971 22023 22034
= 22006 13389
refl 22004
law 22037
subst 22036 68 71 2082 22038
subst 22007 22008 21971 22035 22039
mulS 17 8
law 22041
subst 22003 22004 21971 22040 22042
= 21999 478
refl 21970
law 22045
subst 22044 20857 9 20875 22046
subst 22000 22001 21971 22043 22047
intro 22048
gen 22049
mp 21974 21998 22050
gen 22051
gen 22052
mp 75 21969 22053
intro 22054
= 221 19610
imp 65 22056
all 22057
= 2246 48
ind 65
= 21862 1
* 0 5
= 1 22062
spec 49 1 2082
refl 48
law 22065
subst 22063 48 0 22064 22066
subst 22061 0 48 22067 21867
mp 22059 22060 22068
= 20652 1
= 21894 1
+ 64 5
= 1 12562
spec 62 1 2082
spec 61 5 22074
refl 19610
law 22076
subst 22073 19610 22072 22075 22077
= 21894 42
refl 21892
law 22080
subst 22079 59 64 2082 22081
subst 22071 22072 19610 22078 22082
subst 22070 21892 19610 22083 21899
intro 22084
gen 22085
mp 22058 22069 22086
gen 22087
mp 67 22055 22088
intro 22089
* 6 193
+ 221 193
= 22091 22092
imp 61 22093
all 22094
+ 2246 0
= 19733 22096
ind 61
= 19737 1
+ 21862 0
= 1 22100
add0 2246
law 22102
refl 22096
law 22104
subst 22101 22096 2246 22103 22105
subst 2085 2246 22096 22106 21870
subst 22099 0 22096 22107 19741
mp 22097 22098 22108
* 168 6
= 22110 1
+ 273 168
= 22112 1
+ 60 6
+ 69 5
+ 22115 168
= 22116 1
+ 60 5
s 22118
+ 22115 17
s 22120
= 22121 1
+ 21892 1
s 22123
+ 21894 5
s 22125
= 22126 1
+ 21892 193
+ 21894 6
= 22129 21091
refl 22128
law 22131
subst 22130 21892 221 21902 22132
= 1 22129
addS 21892 1
law 22135
subst 22134 22128 22124 22136 22132
subst 22127 22128 22092 22133 22137
= 22121 193
+ 22115 1
+ 21907 5
= 22140 22141
+ 668 1
+ 22016 5
= 22143 22144
all 22145
spec 29 59 2082
spec 22146 1 22147
spec 22142 5 22148
refl 22119
law 22150
subst 22139 22118 22123 22149 22151
subst 22122 22124 22092 22138 22152
addS 60 5
law 22154
subst 22117 22119 22092 22153 22155
= 22112 21095
subst 22157 58 60 2082 19857
subst 22113 22114 22092 22156 22158
mulS 6 1
law 22160
subst 22111 19855 22092 22159 22161
intro 22162
gen 22163
mp 22095 22109 22164
gen 22165
mp 63 22090 22166
intro 22167
* 51 193
= 22169 193
imp 56 22170
all 22171
* 51 0
= 22173 0
ind 56
mul0 51
law 22176
mp 22174 22175 22177
* 51 6
= 22179 1
+ 55 51
+ 238 51
= 22182 1
+ 55 0
s 22184
+ 238 0
s 22186
= 22187 1
s 55
= 239 193
refl 22189
law 22191
subst 22190 55 1 2082 22192
= 22187 193
add0 55
law 22195
refl 22185
law 22197
subst 22194 22184 55 22196 22198
subst 22188 22189 193 22193 22199
addS 55 0
law 22201
subst 22183 22185 193 22200 22202
mulS 51 1
law 22204
subst 22180 22181 193 22203 22205
intro 22206
gen 22207
mp 22172 22178 22208
mp 57 22168 22209
intro 22210
= 5562 1
+ 2246 1
+ 21862 5
= 22214 1
= 22214 13
refl 22213
law 22217
subst 22216 2246 0 21867 22218
subst 22215 2 1 21841 22219
mulS 1 0
law 22221
subst 22212 22213 1 22220 22222
gen 22223
mp 54 22211 22224
intro 22225
* 0 193
= 22227 0
imp 49 22228
all 22229
* 0 0
= 22231 0
ind 49
mul0 0
law 22234
mp 22232 22233 22235
* 0 6
= 22237 1
+ 48 0
+ 22062 0
= 22240 1
add0 48
law 22242
subst 22241 48 0 2082 22243
mulS 0 1
law 22245
subst 22238 22239 0 22244 22246
intro 22247
gen 22248
mp 22230 22236 22249
mp 50 22226 22250
intro 22251
= 113 25
imp 22253 4171
= 128 8
imp 22255 20585
all 22256
spec 40 17 2082
spec 22257 5 22258
spec 22254 1 22259
= 135 1
= 21148 1
spec 14 5 18079
subst 22262 13 8 22263 2082
subst 22261 42 8 22264 21184
mp 36 22260 22265
intro 22266
gen 22267
gen 22268
gen 22269
mp 47 22252 22270
intro 22271
+ 17 193
= 22273 20857
imp 22274 37
imp 38 22275
all 22276
= 5298 18083
imp 22278 104
ind 38
subst 21821 18083 1 18087 2082
subst 4926 5298 1 22281 21107
intro 22282
mp 22279 22280 22283
= 21143 9
inj 25 8
law 22286
+ 112 6
= 22288 1
subst 22289 20857 9 20875 2082
= 1 22288
addS 17 1
law 22292
refl 22273
law 22294
subst 22291 22273 21143 22293 22295
subst 21146 22273 9 22290 22296
mp 22285 22287 22297
mp 36 2082 22298
intro 22299
intro 22300
gen 22301
mp 22277 22284 22302
gen 22303
gen 22304
mp 41 22272 22305
intro 22306
+ 112 18
= 22308 1
+ 6568 5
= 22310 1
+ 15545 1
+ 17 112
+ 22313 1
= 22314 16234
spec 15495 17 15496
spec 22315 1 22316
= 22310 13
spec 13390 5 13391
refl 19
law 22320
subst 22318 18 15545 22319 22321
subst 22311 22312 31 22317 22322
= 1 22310
+ 6568 1
= 22325 16233
spec 7958 5 7959
spec 22326 1 22327
subst 22324 19 20 22328 22321
subst 22309 19 31 22323 22329
gen 22330
gen 22331
gen 22332
mp 35 22307 22333
intro 22334
+ 17 13
+ 135 17
= 1 22337
spec 7958 1 7959
spec 15494 5 22339
refl 26
law 22341
subst 22338 26 22336 22340 22342
= 22308 113
refl 20
law 22345
subst 22344 8 13 15775 22346
subst 22309 22336 26 22343 22347
subst 22311 20 26 22348 22328
gen 22349
gen 22350
gen 22351
mp 30 22335 22352
intro 22353
+ 18 193
+ 17 20857
= 22355 22356
imp 21 22357
all 22358
+ 8 0
+ 5 18083
= 22360 22361
ind 21
+ 18 0
= 22364 1
= 18 25
= 1 5298
refl 18083
law 22368
subst 22367 18083 1 18087 22369
subst 22366 1 18083 22370 5104
add0 8
law 22372
subst 22365 8 22361 22371 22373
mp 22362 22363 22374
+ 6568 6
= 22376 1
s 19
s 22310
= 22379 1
s 20
s 22308
= 22382 1
+ 17 9
+ 112 20870
= 22385 113
refl 22384
law 22387
subst 22386 9 20857 20878 22388
= 1 22385
addS 17 8
law 22391
subst 22390 22384 22381 22392 22388
subst 22383 22384 22356 22389 22393
= 22379 193
refl 22378
law 22396
subst 22395 19 20 2082 22397
subst 22380 22381 22356 22394 22398
addS 18 1
law 22400
subst 22377 22378 22356 22399 22401
intro 22402
gen 22403
mp 22359 22375 22404
gen 22405
gen 22406
mp 24 22354 22407
intro 22408
= 20857 18025
imp 14 22410
all 22411
= 18083 2
ind 14
= 1 11590
refl 2
law 22416
subst 22415 2 1 21841 22417
subst 21819 1 2 22418 18087
mp 22413 22414 22419
s 13
= 1 18028
spec 11 1 2082
spec 10 5 22423
subst 22422 18025 22421 22424 18099
= 20870 193
refl 9
law 22427
subst 22426 8 13 2082 22428
subst 20871 22421 18025 22425 22429
subst 21103 9 18025 22430 20875
intro 22431
gen 22432
mp 22412 22420 22433
gen 22434
mp 16 22409 22435
intro 22436
+ 6 193
s 20857
= 22438 22439
imp 10 22440
all 22441
+ 193 0
= 22443 18084
ind 10
+ 6 0
= 22446 1
subst 21045 1 18083 22370 21067
add0 193
law 22449
subst 22447 193 18084 22448 22450
mp 22444 22445 22451
+ 168 6
= 22453 1
s 7
s 18031
= 22456 1
s 9
s 20870
= 22459 193
refl 22458
law 22461
subst 22460 9 20857 20878 22462
= 22456 193
refl 22455
law 22465
subst 22464 7 9 2082 22466
subst 22457 22458 22439 22463 22467
addS 6 1
law 22469
subst 22454 22455 22439 22468 22470
intro 22471
gen 22472
mp 22442 22452 22473
gen 22474
mp 12 22437 22475
intro 22476
+ 0 193
= 22478 193
imp 3 22479
all 22480
+ 0 0
= 22482 0
ind 3
mp 22483 22484 5200
+ 0 6
= 22486 1
s 2
s 11590
= 22489 193
refl 22488
law 22491
subst 22490 2 1 2082 22492
addS 0 1
law 22494
subst 22487 22488 193 22493 22495
intro 22496
gen 22497
mp 22481 22485 22498
mp 4 22477 22499"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → ((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = 0))) → False)))) :=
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
