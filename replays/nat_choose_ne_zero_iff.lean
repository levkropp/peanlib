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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n5
+ 18 0
v n6
= 19 20
s 10
s 22
+ 23 2
v n1
* 22 25
s 26
= 24 27
imp 28 6
all 29
imp 30 6
* 2 27
+ 32 22
= 4 33
imp 34 6
all 35
imp 36 6
imp 37 6
imp 31 38
imp 39 6
s 4
+ 41 2
v n11
= 42 43
imp 44 6
all 45
imp 46 6
s 25
+ 48 2
* 41 0
s 50
= 49 51
imp 52 6
all 53
imp 54 6
v n4
* 2 51
+ 57 25
= 56 58
imp 59 6
all 60
imp 61 6
imp 62 6
imp 55 63
imp 64 6
* 41 25
s 66
+ 67 2
s 41
* 69 0
s 70
= 68 71
imp 72 6
all 73
imp 74 6
* 2 71
+ 76 66
= 56 77
imp 78 6
all 79
imp 80 6
imp 81 6
imp 75 82
imp 83 6
imp 65 84
imp 47 85
all 86
all 87
s 18
+ 89 2
v n9
s 91
* 92 25
s 93
= 90 94
imp 95 6
all 96
imp 97 6
* 2 94
+ 99 18
= 4 100
imp 101 6
all 102
imp 103 6
imp 104 6
imp 98 105
imp 106 6
imp 107 6
imp 88 108
imp 109 6
imp 110 6
imp 40 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 116 6
all 117
imp 118 6
v n10
= 42 120
imp 121 6
all 122
imp 123 6
imp 124 85
all 125
all 126
s 56
+ 128 2
v n8
s 130
* 131 25
s 132
= 129 133
imp 134 6
all 135
imp 136 6
* 2 133
+ 138 56
= 4 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 146 6
imp 127 147
imp 148 6
imp 149 6
imp 40 150
imp 151 6
imp 152 6
all 153
imp 154 6
imp 155 6
all 156
imp 157 6
= 42 130
imp 159 6
all 160
imp 161 6
imp 162 85
all 163
all 164
s 20
* 166 25
s 167
= 3 168
imp 169 6
all 170
imp 171 6
* 2 168
+ 173 0
= 4 174
imp 175 6
all 176
imp 177 6
imp 178 6
imp 172 179
imp 180 6
imp 181 6
imp 165 182
imp 183 6
imp 184 6
imp 40 185
imp 186 6
imp 187 6
all 188
imp 189 6
imp 190 6
all 191
imp 192 6
* 25 2
* 194 56
= 195 4
imp 196 6
imp 193 197
imp 198 6
imp 199 6
imp 158 200
imp 201 6
imp 202 6
imp 119 203
imp 204 6
imp 205 6
imp 21 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
imp 17 220
imp 221 6
imp 12 222
imp 223 6
imp 224 11
all 225
imp 226 6
+ 25 2
= 228 4
imp 229 6
all 230
imp 231 6
imp 227 232
imp 232 227
imp 234 6
imp 233 235
imp 236 6
all 237
all 238"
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
s 112
+ 242 1
= 243 17
imp 244 89
all 245
imp 246 89
imp 247 191
= 25 112
imp 249 89
all 250
imp 251 89
v n5
+ 253 112
v n6
= 254 255
s 51
+ 257 1
* 51 5
s 259
= 258 260
imp 261 89
all 262
imp 263 89
* 1 260
+ 265 51
= 17 266
imp 267 89
all 268
imp 269 89
imp 270 89
imp 264 271
imp 272 89
v n11
= 169 274
imp 275 89
all 276
imp 277 89
* 168 112
s 279
= 7 280
imp 281 89
all 282
imp 283 89
* 1 280
+ 285 5
= 127 286
imp 287 89
all 288
imp 289 89
imp 290 89
imp 284 291
imp 292 89
* 168 5
s 294
+ 295 1
s 168
* 297 112
s 298
= 296 299
imp 300 89
all 301
imp 302 89
* 1 299
+ 304 294
= 127 305
imp 306 89
all 307
imp 308 89
imp 309 89
imp 303 310
imp 311 89
imp 293 312
imp 278 313
all 314
all 315
s 253
+ 317 1
v n9
s 319
* 320 5
s 321
= 318 322
imp 323 89
all 324
imp 325 89
* 1 322
+ 327 253
= 17 328
imp 329 89
all 330
imp 331 89
imp 332 89
imp 326 333
imp 334 89
imp 335 89
imp 316 336
imp 337 89
imp 338 89
imp 273 339
imp 340 89
imp 341 89
all 342
imp 343 89
imp 344 89
all 345
imp 346 89
v n10
= 169 348
imp 349 89
all 350
imp 351 89
imp 352 313
all 353
all 354
s 127
+ 356 1
v n8
s 358
* 359 5
s 360
= 357 361
imp 362 89
all 363
imp 364 89
* 1 361
+ 366 127
= 17 367
imp 368 89
all 369
imp 370 89
imp 371 89
imp 365 372
imp 373 89
imp 374 89
imp 355 375
imp 376 89
imp 377 89
imp 273 378
imp 379 89
imp 380 89
all 381
imp 382 89
imp 383 89
all 384
imp 385 89
= 169 358
imp 387 89
all 388
imp 389 89
imp 390 313
all 391
all 392
s 255
* 394 5
s 395
= 243 396
imp 397 89
all 398
imp 399 89
* 1 396
+ 401 112
= 17 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 400 407
imp 408 89
imp 409 89
imp 393 410
imp 411 89
imp 412 89
imp 273 413
imp 414 89
imp 415 89
all 416
imp 417 89
imp 418 89
all 419
imp 420 89
* 59 127
= 422 17
imp 423 89
imp 421 424
imp 425 89
imp 426 89
imp 386 427
imp 428 89
imp 429 89
imp 347 430
imp 431 89
imp 432 89
imp 256 433
imp 434 89
imp 435 89
all 436
imp 437 89
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
imp 444 89
all 445
imp 446 89
imp 252 447
imp 448 89
imp 248 449
imp 450 89
imp 451 191
imp 247 452
all 453
all 454
all 455
all 452
imp 186 457
all 458
all 459
= 0 0
imp 186 461
+ 127 112
= 463 253
= 318 361
imp 465 89
all 466
imp 467 89
+ 366 253
= 17 469
imp 470 89
all 471
imp 472 89
imp 473 89
imp 468 474
imp 475 89
imp 476 89
imp 355 477
imp 478 89
imp 479 89
imp 273 480
imp 481 89
imp 482 89
all 483
imp 484 89
imp 485 89
all 486
imp 487 89
= 169 319
imp 489 89
all 490
imp 491 89
imp 492 313
all 493
all 494
v n7
s 496
* 497 5
s 498
= 357 499
imp 500 89
all 501
imp 502 89
* 1 499
+ 504 127
= 17 505
imp 506 89
all 507
imp 508 89
imp 509 89
imp 503 510
imp 511 89
imp 512 89
imp 495 513
imp 514 89
imp 515 89
imp 273 516
imp 517 89
imp 518 89
all 519
imp 520 89
imp 521 89
all 522
imp 523 89
* 59 0
= 525 17
imp 526 89
imp 421 527
imp 528 89
imp 529 89
imp 524 530
imp 531 89
imp 532 89
imp 488 533
imp 534 89
imp 535 89
imp 464 536
imp 537 89
imp 538 89
all 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 544 89
all 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 204 550
imp 551 89
imp 462 552
imp 553 89
imp 186 554
all 555
all 556
= 169 0
imp 558 89
all 559
imp 560 89
imp 561 313
all 562
all 563
imp 273 89
imp 564 565
imp 566 89
imp 567 89
imp 273 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
+ 51 1
= 577 6
imp 578 89
all 579
imp 580 89
all 581
= 577 17
imp 583 89
all 584
imp 585 89
= 577 5
imp 587 89
all 588
imp 589 89
= 577 69
imp 591 89
all 592
imp 593 89
imp 590 594
imp 586 595
all 596
all 597
* 112 1
= 599 17
imp 600 89
all 601
imp 602 89
= 599 69
imp 604 89
all 605
imp 606 89
imp 603 607
all 608
all 609
all 610
imp 173 108
all 612
all 613
= 25 69
imp 615 89
all 616
imp 617 89
imp 590 618
all 619
all 620
= 8 112
imp 622 89
all 623
imp 624 89
= 59 17
imp 626 89
all 627
imp 628 89
imp 625 629
imp 590 630
all 631
imp 121 89
imp 632 633
imp 634 89
imp 635 89
imp 590 636
imp 637 89
imp 638 89
all 639
imp 640 89
all 641
all 642
= 7 242
imp 644 89
all 645
imp 646 89
* 242 1
+ 648 5
= 649 17
imp 650 89
all 651
imp 652 89
imp 653 89
imp 647 654
imp 655 89
imp 656 89
all 657
imp 658 89
all 659
all 660
* 280 1
+ 662 5
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 284 668
imp 669 89
imp 670 293
all 671
all 672
all 673
all 674
imp 293 89
all 676
imp 677 89
all 678
all 679
all 680
imp 590 197
all 682
* 5 5
* 5 684
s 685
= 58 686
imp 687 89
all 688
imp 689 89
imp 590 690
all 691
* 112 17
* 693 59
* 148 70
= 694 695
all 696
all 697
all 698
all 699
= 577 127
imp 701 89
all 702
imp 703 89
= 8 127
imp 705 89
all 706
imp 707 89
= 59 253
imp 709 89
all 710
imp 711 89
imp 708 712
imp 590 713
all 714
* 168 253
s 716
* 717 5
* 242 253
s 719
* 720 1
s 721
= 718 722
imp 723 89
all 724
imp 725 89
imp 726 89
all 727
imp 728 89
imp 234 729
imp 252 730
imp 715 731
imp 704 732
all 733
all 734
all 735
all 736
s 70
* 5 738
+ 739 1
* 17 740
s 741
s 69
* 743 738
= 742 744
all 745
all 746
all 747
= 59 112
imp 749 89
all 750
imp 751 89
imp 204 752
imp 590 753
all 754
= 7 112
imp 756 89
all 757
imp 758 89
* 6 127
s 760
* 761 1
* 242 127
s 763
* 764 17
s 765
= 762 766
imp 767 89
all 768
imp 769 89
imp 759 770
all 771
imp 772 89
all 773
imp 774 89
imp 755 775
imp 586 776
all 777
all 778
s 648
+ 693 5
* 780 781
+ 17 782
* 1 781
+ 784 17
* 785 242
+ 786 5
= 783 787
all 788
all 789
all 790
all 791
= 169 764
imp 793 89
all 794
imp 795 89
* 1 764
+ 797 17
= 253 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
* 764 1
= 806 5
imp 807 89
all 808
imp 809 89
+ 253 5
= 811 798
imp 812 89
all 813
imp 814 89
imp 815 89
imp 796 816
imp 817 89
imp 810 818
imp 805 819
all 820
all 821
all 822
all 823
all 824
= 577 112
imp 826 89
all 827
imp 828 89
= 59 127
imp 830 89
all 831
imp 832 89
imp 625 833
imp 590 834
all 835
= 5 798
imp 837 89
all 838
imp 839 89
imp 840 89
imp 796 841
imp 842 89
= 169 253
imp 844 89
all 845
imp 846 89
* 168 255
s 848
= 7 849
imp 850 89
all 851
imp 852 89
* 1 849
+ 854 5
= 496 855
imp 856 89
all 857
imp 858 89
imp 859 89
imp 853 860
imp 861 89
= 112 855
imp 863 89
all 864
imp 865 89
imp 866 89
imp 853 867
imp 868 89
imp 862 869
imp 847 870
all 871
all 872
imp 873 89
imp 843 874
imp 875 89
imp 876 89
all 877
imp 878 89
imp 625 879
imp 836 880
imp 829 881
all 882
all 883
all 884
all 885
imp 293 708
all 887
all 888
all 889
all 890
= 357 317
imp 892 89
all 893
imp 894 89
* 356 5
+ 896 112
= 897 253
* 356 1
+ 899 17
= 900 253
imp 901 204
imp 898 902
imp 895 903
all 904
all 905
all 906
all 907
all 908
all 909
= 169 242
imp 911 89
all 912
imp 913 89
+ 648 17
= 915 127
imp 916 89
all 917
imp 918 89
imp 919 89
imp 914 920
imp 921 89
= 649 127
imp 923 89
all 924
imp 925 89
imp 926 89
imp 647 927
imp 928 89
imp 929 104
imp 922 930
all 931
all 932
all 933
all 934
imp 293 670
all 936
all 937
all 938
all 939
= 7 764
imp 941 89
all 942
imp 943 89
+ 797 5
= 253 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 944 950
imp 951 89
imp 952 104
imp 805 953
all 954
all 955
all 956
all 957
all 958
= 128 5
imp 960 89
all 961
imp 962 89
* 168 127
s 964
= 7 965
imp 966 89
all 967
imp 968 89
* 1 965
+ 970 5
= 112 971
imp 972 89
all 973
imp 974 89
imp 975 89
imp 969 976
imp 977 89
imp 862 978
imp 847 979
all 980
all 981
imp 982 89
all 983
imp 984 89
imp 963 985
imp 632 986
imp 590 987
all 988
all 989
all 990
all 991
s 896
= 243 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 112
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
= 169 255
imp 1007 89
all 1008
imp 1009 89
* 168 496
s 1011
= 7 1012
imp 1013 89
all 1014
imp 1015 89
* 1 1012
+ 1017 5
= 358 1018
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
imp 1016 1023
imp 1024 89
imp 1025 293
imp 1010 1026
all 1027
all 1028
imp 1029 89
imp 1006 1030
imp 1031 89
imp 1032 89
all 1033
imp 1034 89
imp 1035 89
all 1036
imp 1037 89
all 1038
all 1039
all 1040
all 1041
* 168 358
s 1043
= 7 1044
imp 1045 89
all 1046
imp 1047 89
* 1 1044
+ 1049 5
= 319 1050
imp 1051 89
all 1052
imp 1053 89
imp 1054 89
imp 1048 1055
imp 1056 89
imp 1057 862
imp 847 1058
all 1059
all 1060
= 169 112
imp 1062 89
all 1063
imp 1064 89
= 253 971
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
imp 969 1070
imp 1071 89
imp 1072 862
imp 1065 1073
imp 1061 1074
all 1075
all 1076
all 1077
all 1078
all 1079
all 1080
all 1081
imp 1010 313
all 1083
all 1084
imp 1006 89
imp 1085 1086
imp 1087 89
imp 1088 89
imp 273 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
= 169 394
imp 1098 89
all 1099
imp 1100 89
imp 1101 313
all 1102
all 1103
* 356 112
s 1105
+ 1106 1
s 356
* 1108 5
s 1109
= 1107 1110
imp 1111 89
all 1112
imp 1113 89
* 1 1110
+ 1115 1105
= 17 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 89
imp 1114 1121
imp 1122 89
imp 1123 89
imp 1104 1124
imp 1125 89
imp 1126 89
imp 273 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 1097 1135
all 1136
all 1137
imp 1097 89
all 1139
imp 1140 89
all 1141
+ 497 1
= 1143 255
imp 1144 89
all 1145
imp 1146 89
= 127 0
imp 1147 1148
+ 255 1
= 1150 496
imp 1151 89
all 1152
imp 1153 89
+ 319 112
= 1155 348
v n15
= 169 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 313
all 1162
all 1163
v n13
s 1165
* 1166 5
s 1167
= 318 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 253
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1164 1182
imp 1183 89
imp 1184 89
imp 273 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
v n14
= 169 1194
imp 1195 89
all 1196
imp 1197 89
imp 1198 313
all 1199
all 1200
v n12
s 1202
* 1203 5
s 1204
= 357 1205
imp 1206 89
all 1207
imp 1208 89
* 1 1205
+ 1210 127
= 17 1211
imp 1212 89
all 1213
imp 1214 89
imp 1215 89
imp 1209 1216
imp 1217 89
imp 1218 89
imp 1201 1219
imp 1220 89
imp 1221 89
imp 273 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 59 358
= 1231 17
imp 1232 89
imp 421 1233
imp 1234 89
imp 1235 89
imp 1230 1236
imp 1237 89
imp 1238 89
imp 1193 1239
imp 1240 89
imp 1241 89
imp 1156 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1154 1256
imp 1257 89
imp 1149 1258
imp 1259 89
imp 423 1260
imp 421 1261
imp 386 1262
imp 347 1263
imp 256 1264
all 1265
all 1266
all 1267
all 1268
all 1269
all 1270
all 1271
= 7 0
imp 1273 89
all 1274
imp 1275 89
= 51 0
imp 1276 1277
+ 0 112
= 1279 127
= 318 499
imp 1281 89
all 1282
imp 1283 89
+ 504 253
= 17 1285
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
imp 1284 1290
imp 1291 89
imp 1292 89
imp 495 1293
imp 1294 89
imp 1295 89
imp 273 1296
imp 1297 89
imp 1298 89
all 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
= 357 260
imp 1305 89
all 1306
imp 1307 89
+ 265 127
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1308 1314
imp 1315 89
imp 1316 89
imp 564 1317
imp 1318 89
imp 1319 89
imp 273 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
* 59 51
= 1329 17
imp 1330 89
imp 421 1331
imp 1332 89
imp 1333 89
imp 1328 1334
imp 1335 89
imp 1336 89
imp 1304 1337
imp 1338 89
imp 1339 89
imp 1280 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
imp 1348 89
all 1349
imp 1350 89
imp 1351 89
all 1352
imp 1353 89
imp 97 1354
imp 1355 89
imp 1278 1356
imp 1357 89
all 1358
= 243 260
imp 1360 89
all 1361
imp 1362 89
+ 265 112
= 17 1364
imp 1365 89
all 1366
imp 1367 89
imp 1368 89
imp 1363 1369
imp 1370 89
imp 1371 89
imp 564 1372
imp 1373 89
imp 1374 89
imp 273 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
= 1 51
imp 1383 1384
all 1385
= 243 1110
imp 1387 89
all 1388
imp 1389 89
+ 1115 112
= 17 1391
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
imp 1390 1396
imp 1397 89
imp 1398 89
imp 1104 1399
imp 1400 89
imp 1401 89
imp 273 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
= 169 496
imp 1411 89
all 1412
imp 1413 89
imp 1414 313
all 1415
all 1416
* 317 5
s 1418
= 243 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 112
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1417 1433
imp 1434 89
imp 1435 89
imp 273 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
* 168 1
= 5 1445
imp 1446 89
imp 1444 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
imp 1410 1452
all 1453
all 1454
= 357 1419
imp 1456 89
all 1457
imp 1458 89
+ 1424 127
= 17 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
imp 1459 1465
imp 1466 89
imp 1467 89
imp 1417 1468
imp 1469 89
imp 1470 89
imp 273 1471
imp 1472 89
imp 1473 89
all 1474
imp 1475 89
imp 1476 89
all 1477
imp 1478 89
imp 1444 104
imp 1479 1480
all 1481
all 1482
all 1483
imp 421 423
imp 386 1485
imp 347 1486
imp 256 1487
imp 1260 1488
all 1489
all 1490
all 1491
all 1492
all 1493
all 1494
all 1495
+ 242 17
= 1497 127
= 318 127
imp 1499 89
all 1500
imp 1501 89
= 5 0
imp 1502 1503
= 128 253
imp 1505 89
all 1506
imp 1507 89
+ 496 112
= 1509 358
= 169 1165
imp 1511 89
all 1512
imp 1513 89
imp 1514 313
all 1515
all 1516
s 274
* 1518 5
s 1519
= 318 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 253
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1517 1534
imp 1535 89
imp 1536 89
imp 273 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
= 169 1202
imp 1546 89
all 1547
imp 1548 89
imp 1549 313
all 1550
all 1551
s 348
* 1553 5
s 1554
= 357 1555
imp 1556 89
all 1557
imp 1558 89
* 1 1555
+ 1560 127
= 17 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1559 1566
imp 1567 89
imp 1568 89
imp 1552 1569
imp 1570 89
imp 1571 89
imp 273 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
* 59 253
= 1581 17
imp 1582 89
imp 421 1583
imp 1584 89
imp 1585 89
imp 1580 1586
imp 1587 89
imp 1588 89
imp 1545 1589
imp 1590 89
imp 1591 89
imp 1510 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1508 1606
imp 1607 89
imp 1504 1608
imp 1609 89
= 318 356
imp 1611 89
all 1612
imp 1613 89
imp 1614 191
= 357 253
imp 1616 89
all 1617
imp 1618 89
+ 497 112
= 1620 358
= 169 1203
imp 1622 89
all 1623
imp 1624 89
imp 1625 313
all 1626
all 1627
s 1553
* 1629 5
s 1630
= 357 1631
imp 1632 89
all 1633
imp 1634 89
* 1 1631
+ 1636 127
= 17 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1635 1642
imp 1643 89
imp 1644 89
imp 1628 1645
imp 1646 89
imp 1647 89
imp 273 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 427
imp 1657 89
imp 1658 89
imp 1545 1659
imp 1660 89
imp 1661 89
imp 1621 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1619 1676
imp 1677 89
imp 1615 1678
imp 1679 89
s 317
+ 1681 1
= 1682 356
imp 1683 89
all 1684
imp 1685 89
imp 1686 216
= 1620 359
= 169 1166
imp 1689 89
all 1690
imp 1691 89
imp 1692 313
all 1693
all 1694
s 1518
* 1696 5
s 1697
= 318 1698
imp 1699 89
all 1700
imp 1701 89
* 1 1698
+ 1703 253
= 17 1704
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1702 1709
imp 1710 89
imp 1711 89
imp 1695 1712
imp 1713 89
imp 1714 89
imp 273 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
+ 253 127
* 59 1724
= 1725 17
imp 1726 89
imp 421 1727
imp 1728 89
imp 1729 89
imp 1656 1730
imp 1731 89
imp 1732 89
imp 1723 1733
imp 1734 89
imp 1735 89
imp 1688 1736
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
imp 895 1750
imp 1751 89
imp 1687 1752
imp 1753 89
imp 1680 1754
imp 1610 1755
imp 1498 1756
all 1757
all 1758
all 1759
all 1760
all 1761
imp 1097 590
all 1763
all 1764
= 357 112
imp 1766 89
all 1767
imp 1768 89
imp 1769 1503
= 113 127
imp 1771 89
all 1772
imp 1773 89
+ 255 112
= 1775 496
= 318 1555
imp 1777 89
all 1778
imp 1779 89
+ 1560 253
= 17 1781
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1780 1786
imp 1787 89
imp 1788 89
imp 1552 1789
imp 1790 89
imp 1791 89
imp 273 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
= 357 322
imp 1801 89
all 1802
imp 1803 89
+ 327 127
= 17 1805
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
imp 1804 1810
imp 1811 89
imp 1812 89
imp 316 1813
imp 1814 89
imp 1815 89
imp 273 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 1586
imp 1825 89
imp 1826 89
imp 1800 1827
imp 1828 89
imp 1829 89
imp 1776 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 1774 1844
imp 1845 89
imp 1770 1846
imp 1847 89
imp 1769 191
imp 1824 427
imp 1850 89
imp 1851 89
imp 1800 1852
imp 1853 89
imp 1854 89
imp 1776 1855
imp 1856 89
imp 1857 89
all 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1774 1869
imp 1870 89
imp 1849 1871
imp 1872 89
imp 1873 104
imp 1848 1874
all 1875
all 1876
all 1877
all 1878
imp 180 1277
= 463 127
imp 524 1334
imp 1882 89
imp 1883 89
imp 1304 1884
imp 1885 89
imp 1886 89
imp 1881 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 92 1901
imp 1902 89
imp 1880 1903
imp 1904 89
all 1905
= 357 242
imp 1907 89
all 1908
imp 1909 89
imp 1910 191
= 243 127
imp 1912 89
all 1913
imp 1914 89
+ 394 112
= 1916 496
= 169 1518
imp 1918 89
all 1919
imp 1920 89
imp 1921 313
all 1922
all 1923
s 320
* 1925 5
s 1926
= 357 1927
imp 1928 89
all 1929
imp 1930 89
* 1 1927
+ 1932 127
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1931 1938
imp 1939 89
imp 1940 89
imp 1924 1941
imp 1942 89
imp 1943 89
imp 273 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 427
imp 1953 89
imp 1954 89
imp 1800 1955
imp 1956 89
imp 1957 89
imp 1917 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1915 1972
imp 1973 89
imp 1911 1974
imp 1975 89
+ 1108 1
= 1977 242
imp 1978 89
all 1979
imp 1980 89
imp 1981 216
= 243 356
imp 1983 89
all 1984
imp 1985 89
= 1916 497
= 318 1631
imp 1988 89
all 1989
imp 1990 89
+ 1636 253
= 17 1992
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
imp 1991 1997
imp 1998 89
imp 1999 89
imp 1628 2000
imp 2001 89
imp 2002 89
imp 273 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
all 2009
imp 2010 89
imp 1952 1730
imp 2012 89
imp 2013 89
imp 2011 2014
imp 2015 89
imp 2016 89
imp 1987 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 1986 2031
imp 2032 89
imp 1982 2033
imp 2034 89
imp 1976 2035
imp 1848 2036
all 2037
all 2038
all 2039
all 2040
imp 451 89
all 2042
imp 2043 89
all 2044
all 2045
imp 451 590
imp 252 2047
all 2048
all 2049
all 2050
imp 457 89
imp 204 2052
all 2053
all 2054
imp 2052 204
hyp
= 243 5
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
imp 2062 625
spec 240 5 2057
spec 2063 1 2064
= 357 17
imp 2066 89
all 2067
imp 2068 89
imp 2069 191
= 25 127
imp 2071 89
all 2072
imp 2073 89
= 254 496
imp 1800 430
imp 2076 89
imp 2077 89
imp 2075 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2074 2092
imp 2093 89
imp 2070 2094
imp 2095 89
imp 2096 191
all 2097
imp 2061 2098
spec 459 5 2057
spec 2099 1 2100
mp 186 2101 2057
mp 457 2057 2102
intro 2103
mp 238 2065 2104
intro 2105
mp 2056 2057 2106
imp 2098 89
imp 625 2108
spec 2054 5 2057
spec 2109 1 2110
mp 204 2111 2057
intro 2112
mp 2053 2107 2113
intro 2114
gen 2115
gen 2116
intro 2117
imp 2096 89
all 2119
imp 2120 89
spec 2045 5 2057
spec 2121 1 2122
= 0 1
imp 2124 89
imp 590 2125
spec 189 0 2057
spec 2126 1 2127
imp 1873 590
imp 1774 2129
= 25 253
imp 2131 89
all 2132
imp 2133 89
= 318 17
imp 2135 89
all 2136
imp 2137 89
imp 2138 191
= 254 358
imp 1545 430
imp 2141 89
imp 2142 89
imp 2140 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2134 2157
imp 2158 89
imp 2139 2159
imp 2160 89
imp 2161 590
imp 2134 2162
all 2163
spec 2050 17 2057
spec 2164 5 2165
spec 2130 1 2166
mp 252 2167 2057
mp 451 2168 2057
mp 590 2128 2169
= 1 5
imp 1873 191
spec 2172 1 2057
mp 451 2173 2057
refl 1
law 2175
subst 2171 1 0 2174 2176
mp 2124 2170 2177
mp 89 2057 2178
intro 2179
gen 2180
mp 2043 2123 2181
intro 2182
dne 2183
intro 2184
intro 2185
gen 2186
gen 2187
mp 2055 2118 2188
intro 2189
= 243 499
imp 2191 89
all 2192
imp 2193 89
+ 504 112
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 495 2203
imp 2204 89
imp 2205 89
imp 273 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
spec 1141 112 2057
imp 421 89
all 2218
spec 1141 17 2057
= 577 253
imp 2221 89
all 2222
imp 2223 89
= 0 127
imp 2225 89
= 2 253
imp 2227 89
all 2228
imp 2229 89
imp 2125 590
imp 97 2231
spec 210 0 2057
spec 2232 127 2233
spec 97 127 2057
mp 2230 2234 2235
= 17 0
= 0 17
spec 2126 17 2127
= 243 1555
imp 2240 89
all 2241
imp 2242 89
+ 1560 112
= 17 2244
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
imp 2243 2249
imp 2250 89
imp 2251 89
imp 1552 2252
imp 2253 89
imp 2254 89
imp 273 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2260 89
all 2261
imp 2262 89
imp 2263 590
spec 1764 255 2057
spec 2264 17 2265
mp 347 2266 2057
mp 829 2239 2267
= 1 112
refl 17
law 2270
subst 2269 17 0 2057 2271
mp 2238 2268 2272
intro 2273
= 112 1
= 82 0
= 1 253
refl 127
law 2278
subst 2277 127 0 2057 2279
* 69 0
= 2281 1
* 64 0
mul0 64
law 2284
* 1 0
= 2281 2286
* 1 17
= 70 2288
spec 66 5 2057
spec 2289 1 2290
refl 525
law 2292
subst 2287 59 64 2291 2293
subst 2282 2283 0 2285 2294
subst 2276 0 127 2280 2295
* 69 253
= 1 2297
+ 359 1
= 2299 496
imp 2300 89
all 2301
imp 2302 89
= 253 0
imp 2303 2304
+ 496 1
= 2306 358
imp 2307 89
all 2308
imp 2309 89
+ 348 112
= 2311 274
v n16
= 169 2313
imp 2314 89
all 2315
imp 2316 89
imp 2317 313
all 2318
all 2319
s 1194
* 2321 5
s 2322
= 318 2323
imp 2324 89
all 2325
imp 2326 89
* 1 2323
+ 2328 253
= 17 2329
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
imp 2327 2334
imp 2335 89
imp 2336 89
imp 2320 2337
imp 2338 89
imp 2339 89
imp 273 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
= 357 1168
imp 2349 89
all 2350
imp 2351 89
+ 1173 127
= 17 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2352 2358
imp 2359 89
imp 2360 89
imp 1164 2361
imp 2362 89
imp 2363 89
imp 273 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
* 59 319
= 2373 17
imp 2374 89
imp 421 2375
imp 2376 89
imp 2377 89
imp 2372 2378
imp 2379 89
imp 2380 89
imp 2348 2381
imp 2382 89
imp 2383 89
imp 2312 2384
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
imp 2310 2398
imp 2399 89
imp 2305 2400
imp 2401 89
+ 255 127
= 2403 496
+ 394 1
= 2405 1555
imp 2406 89
all 2407
imp 2408 89
+ 1560 255
= 17 2410
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
imp 2409 2415
imp 2416 89
imp 2417 89
imp 1552 2418
imp 2419 89
imp 2420 89
imp 273 2421
imp 2422 89
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
all 2427
imp 2428 89
* 70 253
= 2430 112
imp 2214 2431
imp 347 2432
imp 2429 2433
imp 2404 2434
imp 2402 2435
+ 320 1
= 2437 358
imp 2438 89
all 2439
imp 2440 89
= 255 0
imp 2441 2442
+ 358 1
= 2444 319
imp 2445 89
all 2446
imp 2447 89
+ 274 112
= 2449 1202
v n17
= 169 2451
imp 2452 89
all 2453
imp 2454 89
imp 2455 313
all 2456
all 2457
s 1157
* 2459 5
s 2460
= 318 2461
imp 2462 89
all 2463
imp 2464 89
* 1 2461
+ 2466 253
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2465 2472
imp 2473 89
imp 2474 89
imp 2458 2475
imp 2476 89
imp 2477 89
imp 273 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 357 2323
imp 2487 89
all 2488
imp 2489 89
+ 2328 127
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 2320 2499
imp 2500 89
imp 2501 89
imp 273 2502
imp 2503 89
imp 2504 89
all 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
* 59 348
= 2511 17
imp 2512 89
imp 421 2513
imp 2514 89
imp 2515 89
imp 2510 2516
imp 2517 89
imp 2518 89
imp 2486 2519
imp 2520 89
imp 2521 89
imp 2450 2522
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
imp 2448 2536
imp 2537 89
imp 2443 2538
imp 2539 89
+ 496 253
= 2541 358
= 1143 1520
imp 2543 89
all 2544
imp 2545 89
+ 1525 496
= 17 2547
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
imp 2546 2552
imp 2553 89
imp 2554 89
imp 1517 2555
imp 2556 89
imp 2557 89
imp 273 2558
imp 2559 89
imp 2560 89
all 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
= 243 361
imp 2567 89
all 2568
imp 2569 89
+ 366 112
= 17 2571
imp 2572 89
all 2573
imp 2574 89
imp 2575 89
imp 2570 2576
imp 2577 89
imp 2578 89
imp 355 2579
imp 2580 89
imp 2581 89
imp 273 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
* 59 255
= 2591 127
imp 2590 2592
imp 1580 2593
imp 2566 2594
imp 2542 2595
imp 2540 2596
all 2597
+ 1553 1
= 2599 319
imp 2600 89
all 2601
imp 2602 89
= 496 0
imp 2603 2604
+ 319 1
= 2606 348
imp 2607 89
all 2608
imp 2609 89
+ 1202 112
= 2611 1165
v n18
= 169 2613
imp 2614 89
all 2615
imp 2616 89
imp 2617 313
all 2618
all 2619
s 2313
* 2621 5
s 2622
= 318 2623
imp 2624 89
all 2625
imp 2626 89
* 1 2623
+ 2628 253
= 17 2629
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
imp 2627 2634
imp 2635 89
imp 2636 89
imp 2620 2637
imp 2638 89
imp 2639 89
imp 273 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
= 357 2461
imp 2649 89
all 2650
imp 2651 89
+ 2466 127
= 17 2653
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
imp 2652 2658
imp 2659 89
imp 2660 89
imp 2458 2661
imp 2662 89
imp 2663 89
imp 273 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
* 59 274
= 2673 17
imp 2674 89
imp 421 2675
imp 2676 89
imp 2677 89
imp 2672 2678
imp 2679 89
imp 2680 89
imp 2648 2681
imp 2682 89
imp 2683 89
imp 2612 2684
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
imp 2610 2698
imp 2699 89
imp 2605 2700
imp 2701 89
+ 358 255
= 2703 319
= 318 1205
imp 2705 89
all 2706
imp 2707 89
+ 1210 253
= 17 2709
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
imp 2708 2714
imp 2715 89
imp 2716 89
imp 1201 2717
imp 2718 89
imp 2719 89
imp 273 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
= 357 1520
imp 2729 89
all 2730
imp 2731 89
+ 1525 127
= 17 2733
imp 2734 89
all 2735
imp 2736 89
imp 2737 89
imp 2732 2738
imp 2739 89
imp 2740 89
imp 1517 2741
imp 2742 89
imp 2743 89
imp 273 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
= 243 322
imp 2753 89
all 2754
imp 2755 89
+ 327 112
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2756 2762
imp 2763 89
imp 2764 89
imp 316 2765
imp 2766 89
imp 2767 89
imp 273 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
* 59 496
= 2777 17
imp 2776 2778
imp 2752 2779
imp 2728 2780
imp 2704 2781
imp 2702 2782
all 2783
all 2784
+ 1518 1
= 2786 348
imp 2787 89
all 2788
imp 2789 89
= 358 0
imp 2790 2791
+ 348 1
= 2793 274
imp 2794 89
all 2795
imp 2796 89
+ 1165 112
= 2798 1194
v n19
= 169 2800
imp 2801 89
all 2802
imp 2803 89
imp 2804 313
all 2805
all 2806
s 2451
* 2808 5
s 2809
= 318 2810
imp 2811 89
all 2812
imp 2813 89
* 1 2810
+ 2815 253
= 17 2816
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
imp 2814 2821
imp 2822 89
imp 2823 89
imp 2807 2824
imp 2825 89
imp 2826 89
imp 273 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
= 357 2623
imp 2836 89
all 2837
imp 2838 89
+ 2628 127
= 17 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
imp 2839 2845
imp 2846 89
imp 2847 89
imp 2620 2848
imp 2849 89
imp 2850 89
imp 273 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
* 59 1202
= 2860 17
imp 2861 89
imp 421 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
imp 2835 2868
imp 2869 89
imp 2870 89
imp 2799 2871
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
imp 2882 89
all 2883
imp 2884 89
imp 2797 2885
imp 2886 89
imp 2792 2887
imp 2888 89
imp 421 1232
imp 1230 2890
imp 1193 2891
imp 1156 2892
imp 2889 2893
all 2894
all 2895
all 2896
+ 1203 1
= 2898 274
imp 2899 89
all 2900
imp 2901 89
imp 2902 1148
+ 274 1
= 2904 1202
imp 2905 89
all 2906
imp 2907 89
+ 1194 112
= 2909 1157
v n20
= 169 2911
imp 2912 89
all 2913
imp 2914 89
imp 2915 313
all 2916
all 2917
s 2613
* 2919 5
s 2920
= 318 2921
imp 2922 89
all 2923
imp 2924 89
* 1 2921
+ 2926 253
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2925 2932
imp 2933 89
imp 2934 89
imp 2918 2935
imp 2936 89
imp 2937 89
imp 273 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 357 2810
imp 2947 89
all 2948
imp 2949 89
+ 2815 127
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2807 2959
imp 2960 89
imp 2961 89
imp 273 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 1236
imp 2971 89
imp 2972 89
imp 2946 2973
imp 2974 89
imp 2975 89
imp 2910 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2908 2990
imp 2991 89
imp 2903 2992
imp 2993 89
imp 2372 1485
imp 2348 2995
imp 2312 2996
imp 2994 2997
all 2998
all 2999
all 3000
all 3001
+ 1166 1
= 3003 255
imp 3004 89
all 3005
imp 3006 89
imp 3007 1148
= 1150 1165
imp 3009 89
all 3010
imp 3011 89
= 1155 2313
v n21
= 169 3014
imp 3015 89
all 3016
imp 3017 89
imp 3018 313
all 3019
all 3020
s 2800
* 3022 5
s 3023
= 318 3024
imp 3025 89
all 3026
imp 3027 89
* 1 3024
+ 3029 253
= 17 3030
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
imp 3028 3035
imp 3036 89
imp 3037 89
imp 3021 3038
imp 3039 89
imp 3040 89
imp 273 3041
imp 3042 89
imp 3043 89
all 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 1239
imp 3050 89
imp 3051 89
imp 3013 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3012 3066
imp 3067 89
imp 3008 3068
imp 3069 89
= 254 1202
imp 2486 1486
imp 3071 3072
imp 3070 3073
all 3074
all 3075
all 3076
all 3077
all 3078
spec 1495 255 2057
spec 3079 253 3080
spec 3002 127 3081
spec 2897 112 3082
spec 2785 17 3083
spec 2598 5 3084
spec 2436 1 3085
mp 1260 3086 2057
mp 256 3087 2057
mp 347 3088 2057
mp 386 3089 2057
mp 421 3090 2057
refl 422
law 3092
subst 2298 422 17 3091 3093
subst 2275 422 0 2296 3094
mp 2237 2274 3095
intro 3096
refl 0
law 3098
subst 191 0 127 2057 3099
mp 1148 3097 3100
intro 3101
mp 2226 2236 3102
mp 2224 2057 3103
intro 3104
gen 3105
mp 2219 2220 3106
intro 3107
dne 3108
mp 704 2057 3109
intro 3110
gen 3111
mp 2216 2217 3112
intro 3113
dne 3114
mp 829 2057 3115
intro 3116
gen 3117
mp 2216 2217 3118
intro 3119
dne 3120
mp 586 2057 3121
intro 3122
gen 3123
mp 251 2057 3124
intro 3125
dne 3126
intro 3127
intro 3128
gen 3129
gen 3130
gen 3131
mp 2051 2190 3132
intro 3133
s 242
+ 3135 1
= 3136 17
imp 3137 89
all 3138
imp 3139 89
imp 3140 191
= 25 242
imp 3142 89
all 3143
imp 3144 89
= 254 394
= 318 1927
imp 3147 89
all 3148
imp 3149 89
+ 1932 253
= 17 3151
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
imp 3150 3156
imp 3157 89
imp 3158 89
imp 1924 3159
imp 3160 89
imp 3161 89
imp 273 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 430
imp 3171 89
imp 3172 89
imp 3146 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3145 3187
imp 3188 89
imp 3141 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
all 3194
imp 2045 3195
all 3196
imp 586 191
= 25 0
imp 3199 89
all 3200
imp 3201 89
= 254 0
= 318 260
imp 3204 89
all 3205
imp 3206 89
+ 265 253
= 17 3208
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
imp 3207 3213
imp 3214 89
imp 3215 89
imp 564 3216
imp 3217 89
imp 3218 89
imp 273 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 430
imp 3228 89
imp 3229 89
imp 3203 3230
imp 3231 89
imp 3232 89
all 3233
imp 3234 89
imp 3235 89
all 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3202 3244
imp 3245 89
imp 3198 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
all 3251
ind 2045
imp 590 461
imp 216 89
all 3255
imp 3256 89
= 463 0
imp 3227 533
imp 3259 89
imp 3260 89
imp 3258 3261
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
imp 3272 89
all 3273
imp 3274 89
imp 3257 3275
imp 3276 89
imp 3254 3277
imp 3278 89
spec 3249 0 2057
imp 590 3279
spec 556 0 2057
spec 3281 1 3282
spec 2232 1 2233
spec 97 1 2057
mp 97 3284 3285
subst 191 0 1 2057 3099
mp 191 2057 3287
intro 3288
mp 2125 3286 3289
mp 590 3283 3290
mp 3279 3280 3291
intro 3292
mp 3251 2057 3293
intro 3294
imp 590 1277
imp 3227 1884
imp 3297 89
imp 3298 89
imp 3258 3299
imp 3300 89
imp 3301 89
all 3302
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
imp 3257 3313
imp 3314 89
imp 3296 3315
imp 3316 89
spec 3249 51 2057
subst 2171 1 0 2057 2176
spec 1358 0 2057
subst 3317 0 1 3319 3320
mp 3317 3318 3321
intro 3322
mp 3251 2057 3323
intro 3324
mp 192 3295 3325
intro 3326
dne 3327
gen 3328
mp 3252 3253 3329
spec 198 1 2057
mp 192 3331 2057
= 1977 112
imp 3333 89
all 3334
imp 3335 89
imp 3336 191
= 113 356
imp 3338 89
all 3339
imp 3340 89
= 1775 497
imp 2011 1852
imp 3343 89
imp 3344 89
imp 3342 3345
imp 3346 89
imp 3347 89
all 3348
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
imp 3341 3359
imp 3360 89
imp 3337 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 2161 89
all 3367
imp 3368 89
spec 3369 1 2057
= 1682 127
imp 3371 89
all 3372
imp 3373 89
imp 3374 191
= 128 317
imp 3376 89
all 3377
imp 3378 89
= 1509 359
imp 1580 427
imp 3381 89
imp 3382 89
imp 1723 3383
imp 3384 89
imp 3385 89
imp 3380 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 89
all 3392
imp 3393 89
imp 3394 89
all 3395
imp 3396 89
imp 3397 89
all 3398
imp 3399 89
imp 3379 3400
imp 3401 89
imp 3375 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
= 318 242
imp 3408 89
all 3409
imp 3410 89
imp 3411 191
= 243 253
imp 3413 89
all 3414
imp 3415 89
= 1916 358
imp 1545 1955
imp 3418 89
imp 3419 89
imp 3417 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3416 3434
imp 3435 89
imp 3412 3436
imp 3437 89
imp 3438 89
all 3439
= 2405 17
imp 3441 89
all 3442
imp 3443 89
imp 3444 191
= 25 255
imp 3446 89
all 3447
imp 3448 89
= 254 319
imp 2728 430
imp 3451 89
imp 3452 89
imp 3450 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 3449 3467
imp 3468 89
imp 3445 3469
imp 3470 89
imp 3471 89
all 3472
imp 3473 89
spec 3474 6 2057
s 394
+ 3476 1
= 3477 253
imp 3478 89
all 3479
imp 3480 89
imp 3481 191
+ 253 1
= 3483 394
imp 3484 89
all 3485
imp 3486 89
+ 358 112
= 3488 320
= 169 2321
imp 3490 89
all 3491
imp 3492 89
imp 3493 313
all 3494
all 3495
s 1203
* 3497 5
s 3498
= 318 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 253
= 17 3505
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
imp 3503 3510
imp 3511 89
imp 3512 89
imp 3496 3513
imp 3514 89
imp 3515 89
imp 273 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 2752 427
imp 3525 89
imp 3526 89
imp 3524 3527
imp 3528 89
imp 3529 89
imp 3489 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3487 3544
imp 3545 89
imp 3482 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3374 216
imp 1580 1730
imp 3553 89
imp 3554 89
imp 1723 3555
imp 3556 89
imp 3557 89
imp 3380 3558
imp 3559 89
imp 3560 89
all 3561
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
imp 3379 3572
imp 3573 89
imp 3552 3574
imp 3575 89
spec 3549 8 2057
= 3477 5
imp 3578 89
all 3579
imp 3580 89
= 18 0
imp 3581 3582
= 8 394
imp 3584 89
all 3585
imp 3586 89
= 463 320
+ 255 253
* 59 3589
= 3590 17
imp 3591 89
imp 421 3592
imp 3593 89
imp 3594 89
imp 524 3595
imp 3596 89
imp 3597 89
imp 3524 3598
imp 3599 89
imp 3600 89
imp 3588 3601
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
imp 3587 3615
imp 3616 89
imp 3583 3617
imp 3618 89
= 1 127
refl 112
law 3621
subst 3620 112 168 2057 3622
= 318 112
imp 3624 89
all 3625
imp 3626 89
imp 3627 1503
= 113 253
imp 3629 89
all 3630
imp 3631 89
= 1775 358
imp 1545 1827
imp 3634 89
imp 3635 89
imp 3633 3636
imp 3637 89
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3632 3650
imp 3651 89
imp 3628 3652
imp 3653 89
= 2405 127
imp 3655 89
all 3656
imp 3657 89
imp 3658 2237
= 128 255
imp 3660 89
all 3661
imp 3662 89
= 1509 319
= 2591 17
imp 3665 89
imp 421 3666
imp 3667 89
imp 3668 89
imp 1580 3669
imp 3670 89
imp 3671 89
imp 2728 3672
imp 3673 89
imp 3674 89
imp 3664 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3663 3689
imp 3690 89
imp 3659 3691
imp 3692 89
= 2405 356
imp 3694 89
all 3695
imp 3696 89
imp 3697 191
= 357 255
imp 3699 89
all 3700
imp 3701 89
= 1620 319
imp 2728 1659
imp 3704 89
imp 3705 89
imp 3703 3706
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
imp 3702 3720
imp 3721 89
imp 3698 3722
imp 3723 89
= 3477 356
imp 3725 89
all 3726
imp 3727 89
imp 3728 3199
= 357 394
imp 3730 89
all 3731
imp 3732 89
= 1620 320
* 59 2403
= 3735 17
imp 3736 89
imp 421 3737
imp 3738 89
imp 3739 89
imp 1656 3740
imp 3741 89
imp 3742 89
imp 3524 3743
imp 3744 89
imp 3745 89
imp 3734 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3733 3760
imp 3761 89
imp 3729 3762
imp 3763 89
imp 3724 3764
imp 3693 3765
= 1143 253
imp 3767 89
all 3768
imp 3769 89
imp 3770 1503
= 3483 496
imp 3772 89
all 3773
imp 3774 89
= 3488 348
imp 2752 1586
imp 3777 89
imp 3778 89
imp 1193 3779
imp 3780 89
imp 3781 89
imp 3776 3782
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
imp 3793 89
all 3794
imp 3795 89
imp 3775 3796
imp 3797 89
imp 3771 3798
imp 3799 89
= 1143 317
imp 3801 89
all 3802
imp 3803 89
imp 3804 191
= 318 496
imp 3806 89
all 3807
imp 3808 89
+ 359 112
= 3810 348
= 357 1698
imp 3812 89
all 3813
imp 3814 89
+ 1703 127
= 17 3816
imp 3817 89
all 3818
imp 3819 89
imp 3820 89
imp 3815 3821
imp 3822 89
imp 3823 89
imp 1695 3824
imp 3825 89
imp 3826 89
imp 273 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3835 427
imp 3836 89
imp 3837 89
imp 1193 3838
imp 3839 89
imp 3840 89
imp 3811 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 3809 3855
imp 3856 89
imp 3805 3857
imp 3858 89
s 497
+ 3860 1
= 3861 317
imp 3862 89
all 3863
imp 3864 89
imp 3865 216
= 318 497
imp 3867 89
all 3868
imp 3869 89
= 3810 1553
= 169 2459
imp 3872 89
all 3873
imp 3874 89
imp 3875 313
all 3876
all 3877
s 1166
* 3879 5
s 3880
= 318 3881
imp 3882 89
all 3883
imp 3884 89
* 1 3881
+ 3886 253
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3885 3892
imp 3893 89
imp 3894 89
imp 3878 3895
imp 3896 89
imp 3897 89
imp 273 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3835 1730
imp 3907 89
imp 3908 89
imp 3906 3909
imp 3910 89
imp 3911 89
imp 3871 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3923 89
all 3924
imp 3925 89
imp 3870 3926
imp 3927 89
imp 3866 3928
imp 3929 89
imp 3859 3930
imp 3800 3931
all 3932
= 2299 112
imp 3934 89
all 3935
imp 3936 89
imp 3937 1503
= 113 358
imp 3939 89
all 3940
imp 3941 89
= 1775 274
imp 2348 1827
imp 3944 89
imp 3945 89
imp 3943 3946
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
imp 3942 3960
imp 3961 89
imp 3938 3962
imp 3963 89
= 2299 242
imp 3965 89
all 3966
imp 3967 89
imp 3968 191
= 243 358
imp 3970 89
all 3971
imp 3972 89
= 1916 274
imp 2348 1955
imp 3975 89
imp 3976 89
imp 3974 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3973 3991
imp 3992 89
imp 3969 3993
imp 3994 89
s 359
+ 3996 1
= 3997 242
imp 3998 89
all 3999
imp 4000 89
imp 4001 216
= 243 359
imp 4003 89
all 4004
imp 4005 89
= 1916 1518
= 169 2621
imp 4008 89
all 4009
imp 4010 89
imp 4011 313
all 4012
all 4013
s 2321
* 4015 5
s 4016
= 318 4017
imp 4018 89
all 4019
imp 4020 89
* 1 4017
+ 4022 253
= 17 4023
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
imp 4021 4028
imp 4029 89
imp 4030 89
imp 4014 4031
imp 4032 89
imp 4033 89
imp 273 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
all 4040
imp 4041 89
imp 4042 2014
imp 4043 89
imp 4044 89
imp 4007 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4006 4059
imp 4060 89
imp 4002 4061
imp 4062 89
imp 3995 4063
imp 3964 4064
all 4065
all 4066
spec 2040 127 2057
spec 4067 17 4068
spec 3933 5 4069
spec 3766 1 4070
mp 3654 4071 2057
mp 3438 4072 2057
subst 3619 168 112 3623 4073
mp 3576 3577 4074
intro 4075
mp 3551 2057 4076
intro 4077
gen 4078
mp 3440 3475 4079
intro 4080
dne 4081
mp 3407 2057 4082
intro 4083
gen 4084
mp 2120 3370 4085
intro 4086
dne 4087
mp 3366 2057 4088
intro 4089
gen 4090
mp 196 3332 4091
intro 4092
dne 4093
mp 3194 2057 4094
intro 4095
+ 297 1
= 4097 5
imp 4098 89
all 4099
imp 4100 89
imp 4101 1277
= 8 168
imp 4103 89
all 4104
imp 4105 89
= 463 317
= 169 1553
imp 4108 89
all 4109
imp 4110 89
imp 4111 313
all 4112
all 4113
* 3996 5
s 4115
= 318 4116
imp 4117 89
all 4118
imp 4119 89
* 1 4116
+ 4121 253
= 17 4122
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 4120 4127
imp 4128 89
imp 4129 89
imp 4114 4130
imp 4131 89
imp 4132 89
imp 273 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4141 1884
imp 4142 89
imp 4143 89
imp 4107 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
all 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4106 4158
imp 4159 89
imp 4102 4160
imp 4161 89
spec 3192 51 2057
= 3136 5
imp 4164 89
all 4165
imp 4166 89
imp 4167 1277
= 8 242
imp 4169 89
all 4170
imp 4171 89
= 463 394
imp 3170 1884
imp 4174 89
imp 4175 89
imp 4173 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4172 4190
imp 4191 89
imp 4168 4192
imp 4193 89
spec 1358 6 2057
subst 4194 0 1 3319 4195
mp 4162 4163 4196
intro 4197
mp 3194 2057 4198
intro 4199
mp 192 4096 4200
intro 4201
dne 4202
gen 4203
intro 4204
gen 4205
mp 3197 3330 4206
mp 2046 3134 4207
intro 4208
imp 1769 89
= 112 17
imp 4211 89
= 17 112
imp 4213 89
imp 2275 89
= 357 5
imp 4216 89
all 4217
imp 4218 89
imp 4215 4219
imp 963 4220
spec 210 17 2057
spec 4221 112 4222
= 318 5
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
= 8 253
imp 4229 89
all 4230
imp 4231 89
imp 4228 4232
spec 240 112 2057
spec 4233 17 4234
mp 4210 4235 2057
mp 1774 4223 4236
subst 2269 17 112 2057 2271
mp 4211 2057 4238
intro 4239
mp 4214 4237 4240
imp 1686 3582
imp 1656 3595
imp 4243 89
imp 4244 89
imp 1723 4245
imp 4246 89
imp 4247 89
imp 1688 4248
imp 4249 89
imp 4250 89
all 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 895 4262
imp 4263 89
imp 4242 4264
imp 4265 89
imp 1614 1503
imp 1656 1586
imp 4268 89
imp 4269 89
imp 1545 4270
imp 4271 89
imp 4272 89
imp 1621 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 1619 4287
imp 4288 89
imp 4267 4289
imp 4290 89
imp 1502 2237
imp 1545 3672
imp 4293 89
imp 4294 89
imp 1510 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
all 4307
imp 4308 89
imp 1508 4309
imp 4310 89
imp 4292 4311
imp 4312 89
+ 356 5
= 4314 253
= 2405 253
imp 4316 89
all 4317
imp 4318 89
= 112 0
imp 4319 4320
= 3483 255
imp 4322 89
all 4323
imp 4324 89
= 3488 319
imp 2778 89
imp 421 4327
imp 4328 89
imp 4329 89
imp 2752 4330
imp 4331 89
imp 4332 89
imp 2728 4333
imp 4334 89
imp 4335 89
imp 4326 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4325 4350
imp 4351 89
imp 4321 4352
imp 4353 89
= 2405 317
imp 4355 89
all 4356
imp 4357 89
imp 4358 191
= 318 255
imp 4360 89
all 4361
imp 4362 89
= 3810 319
imp 2728 3838
imp 4365 89
imp 4366 89
imp 4364 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4363 4381
imp 4382 89
imp 4359 4383
imp 4384 89
= 3477 317
imp 4386 89
all 4387
imp 4388 89
= 113 0
imp 4389 4390
= 318 394
imp 4392 89
all 4393
imp 4394 89
= 3810 320
+ 496 127
* 59 4397
= 4398 17
imp 4399 89
imp 421 4400
imp 4401 89
imp 4402 89
imp 3835 4403
imp 4404 89
imp 4405 89
imp 3524 4406
imp 4407 89
imp 4408 89
imp 4396 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4395 4423
imp 4424 89
imp 4391 4425
imp 4426 89
imp 4385 4427
imp 4354 4428
imp 4315 4429
+ 317 17
= 4431 255
imp 1147 1503
imp 1230 1586
imp 4434 89
imp 4435 89
imp 1193 4436
imp 4437 89
imp 4438 89
imp 1156 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4450 89
all 4451
imp 4452 89
imp 1154 4453
imp 4454 89
imp 4433 4455
imp 4456 89
= 1143 394
imp 4458 89
all 4459
imp 4460 89
imp 4461 191
= 2405 496
imp 4463 89
all 4464
imp 4465 89
+ 320 112
= 4467 348
= 357 3499
imp 4469 89
all 4470
imp 4471 89
+ 3504 127
= 17 4473
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
imp 4472 4478
imp 4479 89
imp 4480 89
imp 3496 4481
imp 4482 89
imp 4483 89
imp 273 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 427
imp 4493 89
imp 4494 89
imp 1193 4495
imp 4496 89
imp 4497 89
imp 4468 4498
imp 4499 89
imp 4500 89
all 4501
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
imp 4466 4512
imp 4513 89
imp 4462 4514
imp 4515 89
= 3861 394
imp 4517 89
all 4518
imp 4519 89
imp 4520 216
= 2405 497
imp 4522 89
all 4523
imp 4524 89
= 4467 1553
imp 4492 1730
imp 4527 89
imp 4528 89
imp 3906 4529
imp 4530 89
imp 4531 89
imp 4526 4532
imp 4533 89
imp 4534 89
all 4535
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
imp 4525 4546
imp 4547 89
imp 4521 4548
imp 4549 89
imp 4516 4550
imp 4457 4551
imp 4432 4552
all 4553
+ 394 17
= 4555 496
imp 2303 1503
imp 2372 1586
imp 4558 89
imp 4559 89
imp 2348 4560
imp 4561 89
imp 4562 89
imp 2312 4563
imp 4564 89
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 2310 4577
imp 4578 89
imp 4557 4579
imp 4580 89
= 2299 497
imp 4582 89
all 4583
imp 4584 89
imp 4585 191
= 1143 358
imp 4587 89
all 4588
imp 4589 89
+ 1553 112
= 4591 274
= 357 3881
imp 4593 89
all 4594
imp 4595 89
+ 3886 127
= 17 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4596 4602
imp 4603 89
imp 4604 89
imp 3878 4605
imp 4606 89
imp 4607 89
imp 273 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 427
imp 4617 89
imp 4618 89
imp 2348 4619
imp 4620 89
imp 4621 89
imp 4592 4622
imp 4623 89
imp 4624 89
all 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4590 4636
imp 4637 89
imp 4586 4638
imp 4639 89
= 3997 497
imp 4641 89
all 4642
imp 4643 89
imp 4644 216
= 1143 359
imp 4646 89
all 4647
imp 4648 89
= 4591 1518
imp 4616 1730
imp 4651 89
imp 4652 89
imp 4042 4653
imp 4654 89
imp 4655 89
imp 4650 4656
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
imp 4667 89
all 4668
imp 4669 89
imp 4649 4670
imp 4671 89
imp 4645 4672
imp 4673 89
imp 4640 4674
imp 4581 4675
imp 4556 4676
all 4677
all 4678
= 1497 358
= 2437 127
imp 4681 89
all 4682
imp 4683 89
imp 4684 1503
= 128 319
imp 4686 89
all 4687
imp 4688 89
= 1509 1202
imp 2486 1589
imp 4691 89
imp 4692 89
imp 4690 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
imp 4689 4707
imp 4708 89
imp 4685 4709
imp 4710 89
= 2437 356
imp 4712 89
all 4713
imp 4714 89
imp 4715 191
= 357 319
imp 4717 89
all 4718
imp 4719 89
= 1620 1202
imp 2486 1659
imp 4722 89
imp 4723 89
imp 4721 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4720 4738
imp 4739 89
imp 4716 4740
imp 4741 89
+ 1925 1
= 4743 356
imp 4744 89
all 4745
imp 4746 89
imp 4747 216
= 357 320
imp 4749 89
all 4750
imp 4751 89
= 1620 1203
= 169 2808
imp 4754 89
all 4755
imp 4756 89
imp 4757 313
all 4758
all 4759
s 2459
* 4761 5
s 4762
= 318 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 253
= 17 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
imp 4776 89
imp 4760 4777
imp 4778 89
imp 4779 89
imp 273 4780
imp 4781 89
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 1733
imp 4789 89
imp 4790 89
imp 4753 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
all 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4752 4805
imp 4806 89
imp 4748 4807
imp 4808 89
imp 4742 4809
imp 4711 4810
imp 4680 4811
all 4812
all 4813
all 4814
spec 1761 127 2057
spec 4815 112 4816
spec 4679 1 4817
spec 4554 17 4818
spec 4430 5 4819
mp 1912 4820 2057
mp 4313 4821 2057
mp 4291 4822 2057
mp 4266 2057 4823
intro 4824
gen 4825
mp 1914 4241 4826
intro 4827
dne 4828
mp 2035 2057 4829
intro 4830
imp 1686 191
imp 1723 1659
imp 4833 89
imp 4834 89
imp 1688 4835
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
imp 4846 89
all 4847
imp 4848 89
imp 895 4849
imp 4850 89
imp 4832 4851
imp 4852 89
= 1 18
= 13 51
= 1 17
= 243 112
imp 4857 89
all 4858
imp 4859 89
imp 4860 1277
= 113 112
imp 4862 89
all 4863
imp 4864 89
= 1775 255
imp 1824 1334
imp 4867 89
imp 4868 89
imp 347 4869
imp 4870 89
imp 4871 89
imp 4866 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4865 4886
imp 4887 89
imp 4861 4888
imp 4889 89
imp 4860 1503
imp 347 1827
imp 4892 89
imp 4893 89
imp 4866 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
all 4903
imp 4904 89
imp 4905 89
all 4906
imp 4907 89
imp 4865 4908
imp 4909 89
imp 4891 4910
imp 4911 89
= 357 127
imp 4913 89
all 4914
imp 4915 89
imp 4916 2237
= 128 127
imp 4918 89
all 4919
imp 4920 89
= 1509 496
imp 1800 3672
imp 4923 89
imp 4924 89
imp 4922 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4921 4939
imp 4940 89
imp 4917 4941
imp 4942 89
imp 4916 191
imp 1800 3383
imp 4945 89
imp 4946 89
imp 4922 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4921 4961
imp 4962 89
imp 4944 4963
imp 4964 89
= 17 1
imp 4965 4966
imp 4943 4967
= 318 253
imp 4969 89
all 4970
imp 4971 89
imp 4972 1503
= 3483 253
imp 4974 89
all 4975
imp 4976 89
= 3488 358
imp 1545 3779
imp 4979 89
imp 4980 89
imp 4978 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
all 4993
imp 4994 89
imp 4977 4995
imp 4996 89
imp 4973 4997
imp 4998 89
imp 4972 191
imp 1545 3527
imp 5001 89
imp 5002 89
imp 4978 5003
imp 5004 89
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 4977 5017
imp 5018 89
imp 5000 5019
imp 5020 89
imp 5021 104
imp 4999 5022
all 5023
= 2405 112
imp 5025 89
all 5026
imp 5027 89
imp 5028 1503
= 113 255
imp 5030 89
all 5031
imp 5032 89
= 1775 319
imp 2728 1827
imp 5035 89
imp 5036 89
imp 5034 5037
imp 5038 89
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5033 5051
imp 5052 89
imp 5029 5053
imp 5054 89
imp 5028 191
imp 2728 1852
imp 5057 89
imp 5058 89
imp 5034 5059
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
imp 5033 5073
imp 5074 89
imp 5056 5075
imp 5076 89
imp 5077 104
imp 5055 5078
all 5079
all 5080
spec 1878 17 2057
spec 5081 17 5082
spec 5024 5 5083
spec 4968 51 5084
= 7 127
imp 5086 89
all 5087
imp 5088 89
imp 5089 2237
= 1509 127
imp 1304 3672
imp 5092 89
imp 5093 89
imp 5091 5094
imp 5095 89
imp 5096 89
all 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
imp 5105 89
all 5106
imp 5107 89
imp 963 5108
imp 5109 89
imp 5090 5110
imp 5111 89
subst 5112 112 17 2057 2057
mp 4912 5085 5113
spec 1905 17 2057
mp 4890 5114 5115
refl 5
law 5117
subst 4856 5 51 5116 5118
= 577 51
imp 1680 191
imp 1614 5121
imp 3471 191
imp 3444 5123
all 5124
spec 455 112 2057
spec 5125 168 5126
spec 5122 1 5127
= 7 356
imp 5129 89
all 5130
imp 5131 89
subst 3620 112 17 2057 3622
spec 92 168 2057
subst 5132 17 112 5133 5134
mp 1910 5128 5135
mp 1976 5136 2057
subst 2171 1 0 5137 2176
add0 51
law 5139
subst 5120 0 1 5138 5140
subst 4855 51 5 5119 5141
refl 8
law 5143
subst 4854 8 51 5142 5144
imp 5132 1277
= 1620 127
imp 1656 1334
imp 5148 89
imp 5149 89
imp 1304 5150
imp 5151 89
imp 5152 89
imp 5147 5153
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
imp 5164 89
all 5165
imp 5166 89
imp 4219 5167
imp 5168 89
imp 5146 5169
imp 5170 89
= 242 193
refl 168
law 5173
subst 5172 17 112 5133 5174
spec 1905 168 2057
subst 5171 168 242 5175 5176
subst 4853 51 8 5145 5177
mp 2035 2057 5178
intro 5179
mp 4212 4831 5180
intro 5181
dne 5182
mp 2035 2057 5183
intro 5184
= 13 0
imp 1502 191
imp 1545 3383
imp 5188 89
imp 5189 89
imp 1510 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5201 89
all 5202
imp 5203 89
imp 1508 5204
imp 5205 89
imp 5187 5206
imp 5207 89
imp 5208 191
imp 1502 5209
spec 5125 17 5126
spec 5210 5 5211
mp 1769 5212 2057
mp 1848 5213 2057
subst 4856 5 0 5214 5118
= 2 0
= 113 242
imp 5217 89
all 5218
imp 5219 89
imp 963 4227
imp 1502 5221
= 2405 5
imp 5223 89
all 5224
imp 5225 89
imp 108 5226
imp 3444 5227
all 5228
spec 125 242 2057
spec 5229 17 5230
spec 5222 168 5231
mp 1769 5232 2057
spec 102 17 2057
mp 5220 5233 5234
mp 1910 5128 5235
mp 1976 5236 2057
subst 2171 1 0 5237 2176
add0 0
law 5239
subst 5216 0 1 5238 5240
subst 5186 0 5 5215 5241
subst 4854 8 0 5242 5144
= 1682 5
imp 5244 89
all 5245
imp 5246 89
imp 5247 461
= 8 317
imp 5249 89
all 5250
imp 5251 89
= 463 359
imp 1723 533
imp 5254 89
imp 5255 89
imp 5253 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5252 5270
imp 5271 89
imp 5248 5272
imp 5273 89
imp 5247 5274
spec 556 242 2057
spec 5275 168 5276
= 1682 6
imp 5278 89
all 5279
imp 5280 89
imp 4227 5281
spec 175 242 2057
spec 5282 17 5283
mp 1769 5284 2057
mp 1981 5277 5285
subst 4853 0 8 5243 5286
mp 2035 2057 5287
intro 5288
mp 4210 5185 5289
intro 5290
dne 5291
intro 5292
intro 5293
gen 5294
gen 5295
gen 5296
gen 5297
mp 2041 4209 5298
intro 5299
spec 1141 1 2057
= 169 17
imp 5302 89
all 5303
imp 5304 89
imp 5305 1277
= 25 17
imp 5307 89
all 5308
imp 5309 89
= 254 253
imp 386 1334
imp 5312 89
imp 5313 89
imp 488 5314
imp 5315 89
imp 5316 89
imp 5311 5317
imp 5318 89
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5310 5331
imp 5332 89
imp 5306 5333
imp 5334 89
* 52 51
= 5336 1
+ 5 0
= 5338 5
+ 17 0
= 5340 17
= 1329 5
imp 5342 4890
imp 1383 5343
imp 1479 5344
imp 1479 5345
imp 5341 5346
+ 112 0
= 5348 112
= 318 396
imp 5350 89
all 5351
imp 5352 89
+ 401 253
= 17 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
imp 393 5362
imp 5363 89
imp 5364 89
imp 273 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
= 357 396
imp 5374 89
all 5375
imp 5376 89
+ 401 127
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5377 5383
imp 5384 89
imp 5385 89
imp 393 5386
imp 5387 89
imp 5388 89
imp 273 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 4916 1277
imp 1580 1334
imp 5399 89
imp 5400 89
imp 1800 5401
imp 5402 89
imp 5403 89
imp 4922 5404
imp 5405 89
imp 5406 89
all 5407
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
imp 4921 5418
imp 5419 89
imp 5398 5420
imp 5421 89
imp 1330 5422
imp 1383 5423
imp 5397 5424
imp 5373 5425
imp 5349 5426
all 5427
+ 127 0
= 5429 127
imp 4972 1277
imp 2752 1334
imp 5432 89
imp 5433 89
imp 1545 5434
imp 5435 89
imp 5436 89
imp 4978 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 89
all 5449
imp 5450 89
imp 4977 5451
imp 5452 89
imp 5431 5453
imp 5454 89
imp 1330 5455
imp 1383 5456
imp 524 5457
imp 1304 5458
imp 5430 5459
all 5460
all 5461
= 2405 255
imp 5463 89
all 5464
imp 5465 89
imp 5466 1277
= 1150 255
imp 5468 89
all 5469
imp 5470 89
= 1155 319
imp 1230 1334
imp 5473 89
imp 5474 89
imp 2728 5475
imp 5476 89
imp 5477 89
imp 5472 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5471 5492
imp 5493 89
imp 5467 5494
imp 5495 89
imp 1330 5496
imp 421 5497
imp 386 5498
imp 488 5499
imp 5311 5500
all 5501
all 5502
all 5503
= 1143 496
imp 5505 89
all 5506
imp 5507 89
imp 5508 1148
= 2306 496
imp 5510 89
all 5511
imp 5512 89
= 2311 348
imp 2372 1236
imp 5515 89
imp 5516 89
imp 1193 5517
imp 5518 89
imp 5519 89
imp 5514 5520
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
imp 5513 5534
imp 5535 89
imp 5509 5536
imp 5537 89
imp 423 5538
imp 421 5539
imp 1824 5540
imp 347 5541
imp 4866 5542
all 5543
all 5544
all 5545
all 5546
= 2299 255
imp 5548 89
all 5549
imp 5550 89
imp 5551 1148
= 1150 358
imp 5553 89
all 5554
imp 5555 89
= 1155 274
imp 2348 1239
imp 5558 89
imp 5559 89
imp 5557 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
all 5569
imp 5570 89
imp 5571 89
all 5572
imp 5573 89
imp 5556 5574
imp 5575 89
imp 5552 5576
imp 5577 89
imp 423 5578
imp 421 5579
imp 386 5580
imp 1800 5581
imp 2075 5582
all 5583
all 5584
all 5585
all 5586
all 5587
spec 1271 5 2057
spec 5588 5 5589
spec 5547 51 5590
spec 5504 0 5591
spec 5462 1 5592
spec 5428 1 5593
spec 5347 51 5594
add0 5
law 5596
mp 5339 5595 5597
mp 1097 5598 2057
mp 1097 5599 2057
mp 576 5600 2057
* 5 51
* 5602 51
= 5603 1
spec 53 1 2057
= 5603 52
refl 5336
law 5607
subst 5606 52 1 5605 5608
subst 5604 52 1 5605 5609
mp 5337 5601 5610
mp 5335 2057 5611
intro 5612
gen 5613
mp 1140 5301 5614
intro 5615
dne 5616
gen 5617
mp 1906 5300 5618
intro 5619
imp 2590 89
all 5621
spec 1141 127 2057
= 127 112
= 253 127
= 69 193
imp 5626 89
all 5627
= 59 0
imp 5629 89
spec 198 59 2057
= 0 59
spec 2126 59 2127
= 577 148
imp 5634 89
all 5635
imp 5636 89
imp 590 5637
imp 829 5638
spec 597 5 2057
spec 5639 1 5640
spec 2264 5 2265
mp 1824 5642 2057
mp 586 5641 5643
imp 2214 590
spec 1764 112 2057
spec 5645 1 5646
mp 421 5647 2057
mp 590 5644 5648
mp 594 5633 5649
= 1 69
refl 59
law 5652
subst 5651 59 0 2057 5653
mp 5632 5650 5654
intro 5655
mp 5630 5631 5656
= 255 253
* 255 193
* 253 193
= 5659 5660
* 496 193
= 5662 5659
= 496 255
imp 5663 5664
* 358 193
= 5666 221
= 358 5
imp 5667 5668
all 5669
spec 229 255 2057
spec 5670 253 5671
spec 5665 1 5672
* 496 1
* 255 1
= 5674 5675
* 496 693
= 5677 1
* 69 255
* 253 69
* 693 496
= 5681 1
= 127 1
* 693 255
= 5684 1
* 17 253
* 5 5686
* 255 693
= 1 5688
= 5688 1
* 5 17
* 253 5691
* 17 112
* 255 5693
= 5694 1
* 253 17
* 5 5696
* 255 112
* 17 5698
= 5699 70
* 1 255
= 5675 5701
spec 66 253 2057
spec 5702 17 5703
refl 5697
law 5705
subst 5700 5696 5686 5704 5706
* 5 253
* 5708 17
* 17 255
* 5710 1
* 17 5675
= 5711 5712
* 148 1
* 112 59
= 5714 5715
all 5716
spec 86 5 2057
spec 5717 253 5718
spec 5713 17 5719
* 253 5
* 5721 17
* 255 17
* 5723 112
* 1 112
= 5724 5725
spec 5702 5 5703
refl 5722
law 5728
subst 5726 5721 5708 5727 5729
= 1 5724
* 5723 1
* 255 70
= 5732 5733
* 496 5
* 5735 1
* 496 59
= 5736 5737
all 5738
spec 86 253 2057
spec 5739 5 5740
spec 5734 17 5741
subst 5731 5722 5692 5742 5729
subst 5695 5722 5709 5730 5743
subst 5695 5709 5697 5720 5744
subst 5695 5697 5687 5707 5745
= 5688 5675
= 599 5725
spec 66 17 2057
spec 5748 5 5749
refl 5680
law 5751
subst 5747 69 5691 5750 5752
subst 5690 5692 5687 5746 5753
subst 5689 5680 5687 5754 5752
* 5691 253
* 5693 1
* 17 599
= 5757 5758
spec 5717 17 5718
spec 5759 253 5760
= 5684 5701
refl 2297
law 5763
subst 5762 69 5691 5750 5764
subst 5685 5756 5687 5761 5765
subst 5685 5687 5680 5755 5766
= 1 5684
= 2405 1520
imp 5769 89
all 5770
imp 5771 89
+ 1525 255
= 17 5773
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 5772 5778
imp 5779 89
imp 5780 89
imp 1517 5781
imp 5782 89
imp 5783 89
imp 273 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
= 4397 358
imp 2441 2304
imp 2510 2378
imp 5795 89
imp 5796 89
imp 2486 5797
imp 5798 89
imp 5799 89
imp 2450 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 89
all 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 2448 5814
imp 5815 89
imp 5794 5816
imp 5817 89
imp 2603 2442
imp 2672 2516
imp 5820 89
imp 5821 89
imp 2648 5822
imp 5823 89
imp 5824 89
imp 2612 5825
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
imp 2610 5839
imp 5840 89
imp 5819 5841
imp 5842 89
+ 358 253
= 5844 319
= 1143 1205
imp 5846 89
all 5847
imp 5848 89
+ 1210 496
= 17 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
imp 5849 5855
imp 5856 89
imp 5857 89
imp 1201 5858
imp 5859 89
imp 5860 89
imp 273 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
* 599 255
= 5870 127
imp 2590 5871
imp 5792 5872
imp 5869 5873
imp 5845 5874
imp 5843 5875
imp 2790 2604
imp 2859 2678
imp 5878 89
imp 5879 89
imp 2835 5880
imp 5881 89
imp 5882 89
imp 2799 5883
imp 5884 89
imp 5885 89
all 5886
imp 5887 89
imp 5888 89
all 5889
imp 5890 89
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
all 5895
imp 5896 89
imp 2797 5897
imp 5898 89
imp 5877 5899
imp 5900 89
+ 319 255
= 5902 348
= 2299 1168
imp 5904 89
all 5905
imp 5906 89
+ 1173 358
= 17 5908
imp 5909 89
all 5910
imp 5911 89
imp 5912 89
imp 5907 5913
imp 5914 89
imp 5915 89
imp 1164 5916
imp 5917 89
imp 5918 89
imp 273 5919
imp 5920 89
imp 5921 89
all 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
= 2777 253
imp 2776 5928
imp 1230 5929
imp 5927 5930
imp 5903 5931
imp 5901 5932
all 5933
imp 2902 2791
imp 2970 2865
imp 5936 89
imp 5937 89
imp 2946 5938
imp 5939 89
imp 5940 89
imp 2910 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 2908 5955
imp 5956 89
imp 5935 5957
imp 5958 89
+ 348 496
= 5960 274
imp 2263 1232
imp 2372 5962
imp 2348 5963
imp 5961 5964
imp 5959 5965
all 5966
all 5967
= 3003 1202
imp 5969 89
all 5970
imp 5971 89
= 319 0
imp 5972 5973
+ 1202 1
= 5975 1165
imp 5976 89
all 5977
imp 5978 89
+ 1157 112
= 5980 2313
= 357 2921
imp 5982 89
all 5983
imp 5984 89
+ 2926 127
= 17 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5985 5991
imp 5992 89
imp 5993 89
imp 2918 5994
imp 5995 89
imp 5996 89
imp 273 5997
imp 5998 89
imp 5999 89
all 6000
imp 6001 89
imp 6002 89
all 6003
imp 6004 89
* 59 1165
= 6006 17
imp 6007 89
imp 421 6008
imp 6009 89
imp 6010 89
imp 6005 6011
imp 6012 89
imp 6013 89
imp 3049 6014
imp 6015 89
imp 6016 89
imp 5981 6017
imp 6018 89
imp 6019 89
all 6020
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
imp 5979 6031
imp 6032 89
imp 5974 6033
imp 6034 89
imp 421 2374
imp 2510 6036
imp 2486 6037
imp 2450 6038
imp 6035 6039
all 6040
all 6041
all 6042
+ 2321 1
= 6044 1165
imp 6045 89
all 6046
imp 6047 89
imp 6048 1148
+ 1165 1
= 6050 1194
imp 6051 89
all 6052
imp 6053 89
+ 2313 112
= 6055 2451
v n22
= 169 6057
imp 6058 89
all 6059
imp 6060 89
imp 6061 313
all 6062
all 6063
s 2911
* 6065 5
s 6066
= 318 6067
imp 6068 89
all 6069
imp 6070 89
* 1 6067
+ 6072 253
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6071 6078
imp 6079 89
imp 6080 89
imp 6064 6081
imp 6082 89
imp 6083 89
imp 273 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
= 357 3024
imp 6093 89
all 6094
imp 6095 89
+ 3029 127
= 17 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6104 89
imp 3021 6105
imp 6106 89
imp 6107 89
imp 273 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 1236
imp 6117 89
imp 6118 89
imp 6092 6119
imp 6120 89
imp 6121 89
imp 6056 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
imp 6130 89
all 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6054 6136
imp 6137 89
imp 6049 6138
imp 6139 89
imp 2672 1485
imp 2648 6141
imp 2612 6142
imp 6140 6143
all 6144
all 6145
all 6146
all 6147
+ 2459 1
= 6149 255
imp 6150 89
all 6151
imp 6152 89
imp 6153 1148
= 1150 1157
imp 6155 89
all 6156
imp 6157 89
= 1155 2613
v n23
= 169 6160
imp 6161 89
all 6162
imp 6163 89
imp 6164 313
all 6165
all 6166
s 3014
* 6168 5
s 6169
= 318 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 253
= 17 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
imp 6183 89
imp 6167 6184
imp 6185 89
imp 6186 89
imp 273 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 1239
imp 6196 89
imp 6197 89
imp 6159 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 6158 6212
imp 6213 89
imp 6154 6214
imp 6215 89
= 254 1194
imp 2835 1486
imp 6217 6218
imp 6216 6219
all 6220
all 6221
all 6222
all 6223
all 6224
spec 1495 358 2057
spec 6225 496 6226
spec 6148 253 6227
spec 6043 127 6228
spec 5968 112 6229
spec 5934 17 6230
spec 5876 5 6231
mp 5818 6232 2057
mp 5793 6233 2057
mp 5792 6234 2057
mp 1800 6235 2057
mp 524 6236 2057
subst 5768 2297 112 6237 5764
subst 5683 2297 5680 5767 6238
* 599 496
= 6240 127
imp 2590 6241
imp 5792 6242
imp 5869 6243
imp 5845 6244
imp 2702 6245
= 1231 253
imp 2776 6247
imp 1230 6248
imp 5927 6249
imp 5903 6250
imp 2889 6251
all 6252
imp 2902 5973
imp 2970 6011
imp 6255 89
imp 6256 89
imp 2946 6257
imp 6258 89
imp 6259 89
imp 2910 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
imp 2908 6274
imp 6275 89
imp 6254 6276
imp 6277 89
imp 2263 2374
imp 2372 6279
imp 2348 6280
imp 5961 6281
imp 6278 6282
all 6283
all 6284
= 348 0
imp 5972 6286
* 59 1194
= 6288 17
imp 6289 89
imp 421 6290
imp 6291 89
imp 6292 89
imp 6005 6293
imp 6294 89
imp 6295 89
imp 3049 6296
imp 6297 89
imp 6298 89
imp 5981 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 6307 89
all 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 5979 6313
imp 6314 89
imp 6287 6315
imp 6316 89
imp 421 2512
imp 2510 6318
imp 2486 6319
imp 2450 6320
imp 6317 6321
all 6322
all 6323
all 6324
spec 6148 255 6227
spec 6325 127 6326
spec 6285 112 6327
spec 6253 17 6328
spec 6246 5 6329
mp 2540 6330 2057
mp 5793 6331 2057
mp 5792 6332 2057
mp 1800 6333 2057
mp 524 6334 2057
subst 5682 112 5680 6239 6335
* 5 5710
= 1 5681
* 5691 255
spec 5759 255 5760
* 1 496
= 5681 6341
refl 5679
law 6343
subst 6342 69 5691 5750 6344
subst 5682 6339 6337 6340 6345
subst 6338 5679 6337 6346 6344
* 255 5691
* 496 5693
= 6349 1
* 5 5723
* 496 112
* 17 6352
= 6353 70
= 5674 6341
spec 66 255 2057
spec 6355 17 6356
refl 6351
law 6358
subst 6354 5723 5710 6357 6359
* 5 255
* 6361 17
* 17 496
* 6363 1
* 17 5674
= 6364 6365
spec 5717 255 5718
spec 6366 17 6367
* 255 5
* 6369 17
* 496 17
* 6371 112
= 6372 5725
spec 6355 5 6356
refl 6370
law 6375
subst 6373 6369 6361 6374 6376
= 1 6372
* 6371 1
* 496 70
= 6379 6380
* 358 5
* 6382 1
* 358 59
= 6383 6384
all 6385
spec 86 255 2057
spec 6386 5 6387
spec 6381 17 6388
subst 6378 6370 6348 6389 6376
subst 6350 6370 6362 6377 6390
subst 6350 6362 6351 6368 6391
subst 6350 6351 6337 6360 6392
= 5677 5674
* 255 69
refl 6395
law 6396
subst 6394 69 5691 5750 6397
subst 5678 6348 6337 6393 6398
subst 5678 6337 5679 6347 6399
subst 5678 5679 5680 6336 6400
subst 5676 69 193 2057 6401
mp 5661 5673 6402
mp 5658 2057 6403
intro 6404
gen 6405
mp 5628 5657 6406
intro 6407
dne 6408
mp 5625 2057 6409
intro 6410
gen 6411
mp 2219 2220 6412
intro 6413
dne 6414
mp 5624 2057 6415
intro 6416
gen 6417
mp 5622 5623 6418
intro 6419
dne 6420
mp 4211 2057 6421
intro 6422
gen 6423
mp 5622 5623 6424
intro 6425
dne 6426
mp 37 2057 6427
intro 6428
gen 6429
mp 1773 4236 6430
intro 6431
dne 6432
mp 104 2057 6433
intro 6434
spec 5210 1 5211
mp 1769 6436 2057
mp 1873 6437 2057
subst 2171 1 0 6438 2176
subst 4966 0 1 6439 5214
mp 104 2057 6440
intro 6441
mp 4210 6435 6442
intro 6443
dne 6444
intro 6445
intro 6446
gen 6447
gen 6448
gen 6449
gen 6450
mp 1879 5620 6451
intro 6452
imp 1410 590
all 6454
imp 1764 6455
all 6456
imp 1383 590
all 6458
ind 1764
spec 1385 1 2057
mp 1383 6461 2057
subst 2171 1 51 6462 2176
spec 581 0 2057
subst 590 51 1 6463 6464
intro 6465
gen 6466
mp 6459 6460 6467
= 169 497
imp 6469 89
all 6470
imp 6471 89
imp 6472 313
all 6473
all 6474
* 1681 5
s 6476
= 243 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 112
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 89
imp 6475 6491
imp 6492 89
imp 6493 89
imp 273 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 5 648
imp 6503 89
imp 421 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
imp 6502 6509
spec 1454 5 2057
spec 6510 1 6511
mp 1410 6512 2057
subst 4856 5 1445 2057 5118
= 577 242
imp 6515 89
all 6516
imp 6517 89
= 577 356
imp 6519 89
all 6520
imp 6521 89
= 577 896
imp 6523 89
all 6524
imp 6525 89
imp 590 6526
imp 6522 6527
spec 597 168 2057
spec 6528 1 6529
spec 581 17 2057
mp 6518 6530 6531
imp 421 590
spec 6533 1 2057
mp 1444 6534 2057
mp 590 6532 6535
subst 590 1445 5 6514 6536
intro 6537
mp 1446 2057 2057
intro 6539
intro 6540
mp 1448 2057 6541
intro 6542
dne 6543
mp 1446 6538 6544
intro 6545
mp 1444 2057 2057
intro 6547
intro 6548
mp 1448 2057 6549
intro 6550
dne 6551
mp 1444 6546 6552
intro 6553
mp 1449 6554 2057
mp 586 2057 6555
intro 6556
gen 6557
mp 1451 6513 6558
intro 6559
dne 6560
intro 6561
gen 6562
intro 6563
gen 6564
mp 6457 6468 6565
mp 1765 6453 6566
intro 6567
imp 4389 3582
imp 3835 3595
imp 6570 89
imp 6571 89
imp 3524 6572
imp 6573 89
imp 6574 89
imp 4396 6575
imp 6576 89
imp 6577 89
all 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
imp 4395 6589
imp 6590 89
imp 6569 6591
imp 6592 89
+ 112 17
= 6594 0
imp 4520 6595
+ 496 255
* 59 6597
= 6598 17
imp 6599 89
imp 421 6600
imp 6601 89
imp 6602 89
imp 4492 6603
imp 6604 89
imp 6605 89
imp 3906 6606
imp 6607 89
imp 6608 89
imp 4526 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
imp 4525 6623
imp 6624 89
imp 6596 6625
imp 6626 89
imp 4644 3258
+ 358 496
* 59 6629
= 6630 17
imp 6631 89
imp 421 6632
imp 6633 89
imp 6634 89
imp 4616 6635
imp 6636 89
imp 6637 89
imp 4042 6638
imp 6639 89
imp 6640 89
imp 4650 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 4649 6655
imp 6656 89
imp 6628 6657
imp 6658 89
* 317 1
* 395 6660
* 6661 463
* 497 17
= 6662 6663
* 359 112
s 6665
+ 6666 1
= 6667 4116
imp 6668 89
all 6669
imp 6670 89
+ 4121 6665
= 17 6672
imp 6673 89
all 6674
imp 6675 89
imp 6676 89
imp 6671 6677
imp 6678 89
imp 6679 89
imp 4114 6680
imp 6681 89
imp 6682 89
imp 273 6683
imp 6684 89
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
* 320 127
s 6692
+ 6693 1
= 6694 1927
imp 6695 89
all 6696
imp 6697 89
+ 1932 6692
= 17 6699
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
imp 6698 6704
imp 6705 89
imp 6706 89
imp 1924 6707
imp 6708 89
imp 6709 89
imp 273 6710
imp 6711 89
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
all 6716
imp 6717 89
* 1553 253
s 6719
+ 6720 1
= 6721 1631
imp 6722 89
all 6723
imp 6724 89
+ 1636 6719
= 17 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6725 6731
imp 6732 89
imp 6733 89
imp 1628 6734
imp 6735 89
imp 6736 89
imp 273 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
+ 394 317
= 6746 497
+ 497 394
= 6748 359
* 1518 255
s 6750
+ 6751 1
= 6752 1698
imp 6753 89
all 6754
imp 6755 89
+ 1703 6750
= 17 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6756 6762
imp 6763 89
imp 6764 89
imp 1695 6765
imp 6766 89
imp 6767 89
imp 273 6768
imp 6769 89
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
all 6774
imp 6775 89
= 243 1927
imp 6777 89
all 6778
imp 6779 89
+ 1932 112
= 17 6781
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 6780 6786
imp 6787 89
imp 6788 89
imp 1924 6789
imp 6790 89
imp 6791 89
imp 273 6792
imp 6793 89
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
* 6663 1
* 6801 1724
= 6802 6665
= 4743 359
imp 6804 89
all 6805
imp 6806 89
= 1724 0
imp 6807 6808
= 2299 320
imp 6810 89
all 6811
imp 6812 89
+ 1518 112
= 6814 1203
= 357 4017
imp 6816 89
all 6817
imp 6818 89
+ 4022 127
= 17 6820
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
imp 6819 6825
imp 6826 89
imp 6827 89
imp 4014 6828
imp 6829 89
imp 6830 89
imp 273 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
+ 319 358
* 59 6840
= 6841 17
imp 6842 89
imp 421 6843
imp 6844 89
imp 6845 89
imp 6839 6846
imp 6847 89
imp 6848 89
imp 4788 6849
imp 6850 89
imp 6851 89
imp 6815 6852
imp 6853 89
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
all 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6813 6866
imp 6867 89
imp 6809 6868
imp 6869 89
imp 6803 6870
imp 6800 6871
imp 6745 6872
imp 6776 6873
imp 6749 6874
+ 359 497
= 6876 320
* 1203 496
s 6878
+ 6879 1
= 6880 3499
imp 6881 89
all 6882
imp 6883 89
+ 3504 6878
= 17 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6884 6890
imp 6891 89
imp 6892 89
imp 3496 6893
imp 6894 89
imp 6895 89
imp 273 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
= 243 1631
imp 6905 89
all 6906
imp 6907 89
+ 1636 112
= 17 6909
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
imp 6908 6914
imp 6915 89
imp 6916 89
imp 1628 6917
imp 6918 89
imp 6919 89
imp 273 6920
imp 6921 89
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
all 6926
imp 6927 89
= 3590 6692
+ 1629 1
= 6930 320
imp 6931 89
all 6932
imp 6933 89
= 3589 0
imp 6934 6935
= 2437 1553
imp 6937 89
all 6938
imp 6939 89
+ 1203 112
= 6941 1166
= 169 2919
imp 6943 89
all 6944
imp 6945 89
imp 6946 313
all 6947
all 6948
s 2621
* 6950 5
s 6951
= 318 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 253
= 17 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 6949 6966
imp 6967 89
imp 6968 89
imp 273 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
= 357 4763
imp 6978 89
all 6979
imp 6980 89
+ 4768 127
= 17 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6981 6987
imp 6988 89
imp 6989 89
imp 4760 6990
imp 6991 89
imp 6992 89
imp 273 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
+ 348 319
* 59 7002
= 7003 17
imp 7004 89
imp 421 7005
imp 7006 89
imp 7007 89
imp 7001 7008
imp 7009 89
imp 7010 89
imp 6977 7011
imp 7012 89
imp 7013 89
imp 6942 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 6940 7028
imp 7029 89
imp 6936 7030
imp 7031 89
imp 6929 7032
imp 6928 7033
imp 3835 7034
imp 6904 7035
imp 6877 7036
all 7037
+ 320 359
= 7039 1553
= 243 1698
imp 7041 89
all 7042
imp 7043 89
+ 1703 112
= 17 7045
imp 7046 89
all 7047
imp 7048 89
imp 7049 89
imp 7044 7050
imp 7051 89
imp 7052 89
imp 1695 7053
imp 7054 89
imp 7055 89
imp 273 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
+ 1696 1
= 7065 1553
imp 7066 89
all 7067
imp 7068 89
= 6597 0
imp 7069 7070
= 2599 1518
imp 7072 89
all 7073
imp 7074 89
+ 1166 112
= 7076 2321
= 169 3022
imp 7078 89
all 7079
imp 7080 89
imp 7081 313
all 7082
all 7083
s 2808
* 7085 5
s 7086
= 318 7087
imp 7088 89
all 7089
imp 7090 89
* 1 7087
+ 7092 253
= 17 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 89
imp 7091 7098
imp 7099 89
imp 7100 89
imp 7084 7101
imp 7102 89
imp 7103 89
imp 273 7104
imp 7105 89
imp 7106 89
all 7107
imp 7108 89
imp 7109 89
all 7110
imp 7111 89
= 357 6952
imp 7113 89
all 7114
imp 7115 89
+ 6957 127
= 17 7117
imp 7118 89
all 7119
imp 7120 89
imp 7121 89
imp 7116 7122
imp 7123 89
imp 7124 89
imp 6949 7125
imp 7126 89
imp 7127 89
imp 273 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
all 7134
imp 7135 89
+ 274 348
* 59 7137
= 7138 17
imp 7139 89
imp 421 7140
imp 7141 89
imp 7142 89
imp 7136 7143
imp 7144 89
imp 7145 89
imp 7112 7146
imp 7147 89
imp 7148 89
imp 7077 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 7154 89
all 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
imp 7075 7163
imp 7164 89
imp 7071 7165
imp 7166 89
imp 6599 7167
imp 7064 7168
imp 4492 7169
imp 3906 7170
imp 7040 7171
all 7172
all 7173
+ 3497 1
= 7175 1518
imp 7176 89
all 7177
imp 7178 89
= 6629 0
imp 7179 7180
= 2786 1203
imp 7182 89
all 7183
imp 7184 89
+ 2321 112
= 7186 2459
= 169 6065
imp 7188 89
all 7189
imp 7190 89
imp 7191 313
all 7192
all 7193
s 2919
* 7195 5
s 7196
= 318 7197
imp 7198 89
all 7199
imp 7200 89
* 1 7197
+ 7202 253
= 17 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7201 7208
imp 7209 89
imp 7210 89
imp 7194 7211
imp 7212 89
imp 7213 89
imp 273 7214
imp 7215 89
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
all 7220
imp 7221 89
= 357 7087
imp 7223 89
all 7224
imp 7225 89
+ 7092 127
= 17 7227
imp 7228 89
all 7229
imp 7230 89
imp 7231 89
imp 7226 7232
imp 7233 89
imp 7234 89
imp 7084 7235
imp 7236 89
imp 7237 89
imp 273 7238
imp 7239 89
imp 7240 89
all 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
+ 1202 274
* 59 7247
= 7248 17
imp 7249 89
imp 421 7250
imp 7251 89
imp 7252 89
imp 7246 7253
imp 7254 89
imp 7255 89
imp 7222 7256
imp 7257 89
imp 7258 89
imp 7187 7259
imp 7260 89
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
all 7268
imp 7269 89
imp 7270 89
all 7271
imp 7272 89
imp 7185 7273
imp 7274 89
imp 7181 7275
imp 7276 89
imp 6631 7277
imp 421 7278
imp 4616 7279
imp 4042 7280
imp 4650 7281
all 7282
all 7283
all 7284
+ 3879 1
= 7286 1203
imp 7287 89
all 7288
imp 7289 89
imp 7290 1148
= 2898 1166
imp 7292 89
all 7293
imp 7294 89
+ 2459 112
= 7296 2621
= 169 6168
imp 7298 89
all 7299
imp 7300 89
imp 7301 313
all 7302
all 7303
s 3022
* 7305 5
s 7306
= 318 7307
imp 7308 89
all 7309
imp 7310 89
* 1 7307
+ 7312 253
= 17 7313
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 7311 7318
imp 7319 89
imp 7320 89
imp 7304 7321
imp 7322 89
imp 7323 89
imp 273 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 357 7197
imp 7333 89
all 7334
imp 7335 89
+ 7202 127
= 17 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7336 7342
imp 7343 89
imp 7344 89
imp 7194 7345
imp 7346 89
imp 7347 89
imp 273 7348
imp 7349 89
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7356 1236
imp 7357 89
imp 7358 89
imp 7332 7359
imp 7360 89
imp 7361 89
imp 7297 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
all 7374
imp 7375 89
imp 7295 7376
imp 7377 89
imp 7291 7378
imp 7379 89
imp 423 7380
imp 421 7381
imp 6839 7382
imp 4788 7383
imp 6815 7384
all 7385
all 7386
all 7387
all 7388
= 254 1166
+ 4015 1
= 7391 255
imp 7392 89
all 7393
imp 7394 89
imp 7395 1148
= 1150 2321
imp 7397 89
all 7398
imp 7399 89
= 1155 2808
s 6057
= 169 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 313
all 7407
all 7408
s 6065
* 7410 5
s 7411
= 318 7412
imp 7413 89
all 7414
imp 7415 89
* 1 7412
+ 7417 253
= 17 7418
imp 7419 89
all 7420
imp 7421 89
imp 7422 89
imp 7416 7423
imp 7424 89
imp 7425 89
imp 7409 7426
imp 7427 89
imp 7428 89
imp 273 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
all 7435
imp 7436 89
imp 7437 1239
imp 7438 89
imp 7439 89
imp 7401 7440
imp 7441 89
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
all 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
imp 7400 7454
imp 7455 89
imp 7396 7456
imp 7457 89
imp 423 7458
imp 421 7459
imp 386 7460
imp 6977 7461
imp 7390 7462
all 7463
all 7464
all 7465
all 7466
all 7467
spec 1271 497 2057
spec 7468 394 7469
spec 7389 463 7470
spec 7285 317 7471
spec 7174 6663 7472
spec 7038 395 7473
spec 6875 6660 7474
= 6748 1
+ 394 253
s 7477
+ 497 255
s 7479
= 7480 193
refl 7478
law 7482
subst 7481 7477 496 2057 7483
+ 253 255
+ 51 7485
+ 51 7486
= 1 7480
= 7480 1
+ 7486 51
+ 255 496
+ 51 7491
+ 7492 51
= 7493 1
+ 7485 51
+ 51 7495
+ 7491 51
+ 51 7497
= 7498 577
= 7497 1
+ 51 255
+ 253 7501
+ 255 577
+ 51 1150
= 7503 7504
+ 496 8
+ 5 2306
= 7506 7507
all 7508
spec 34 253 2057
spec 7509 51 7510
spec 7505 255 7511
+ 255 51
+ 253 7513
+ 496 51
+ 255 7515
= 7516 1150
+ 1 496
= 2306 7518
spec 15 255 2057
spec 7519 51 7520
refl 7514
law 7522
subst 7517 7513 7501 7521 7523
+ 7491 1
+ 255 2306
= 7525 7526
+ 496 5
+ 7528 1
= 7529 7506
all 7530
spec 23 253 2057
spec 7531 255 7532
spec 7527 51 7533
subst 7500 7514 7502 7524 7534
subst 7500 7502 7486 7512 7535
refl 7496
law 7537
subst 7499 7495 7486 7536 7538
+ 7492 1
+ 51 7525
= 7540 7541
+ 51 5
+ 7543 1
+ 51 8
= 7544 7545
all 7546
spec 23 51 2057
spec 7547 7485 7548
spec 7542 51 7549
subst 7494 7496 7487 7539 7550
s 7486
= 1 7493
+ 7486 0
s 7554
+ 7492 0
s 7556
= 7557 193
add0 7486
law 7559
refl 7555
law 7561
subst 7558 7554 7486 7560 7562
addS 7486 0
law 7564
subst 7494 7555 7552 7563 7565
refl 7490
law 7567
subst 7553 7490 7552 7566 7568
= 7479 1
+ 7501 253
+ 51 496
+ 7572 255
= 7573 1
+ 51 3589
+ 51 6597
= 7576 577
spec 7519 253 7520
refl 7575
law 7579
subst 7577 3589 7485 7578 7580
+ 7572 1
+ 51 2306
= 7582 7583
spec 7547 255 7548
spec 7584 253 7585
subst 7574 7575 7486 7581 7586
+ 1 255
= 7479 7588
= 497 1
= 1 7515
= 7515 1
+ 255 0
s 7593
+ 496 0
s 7595
= 7596 193
add0 255
law 7598
refl 7594
law 7600
subst 7597 7593 255 7599 7601
addS 255 0
law 7603
subst 7592 7594 394 7602 7604
refl 7513
law 7606
subst 7591 7513 394 7605 7607
subst 7590 7513 7501 7521 7608
refl 7477
law 7610
subst 7589 394 7501 7609 7611
subst 7570 7571 7486 7587 7612
subst 7481 7477 7486 7613 7483
subst 7489 7552 7490 7569 7614
subst 7489 7490 7487 7551 7615
subst 7488 7478 7487 7616 7483
+ 51 253
+ 7501 7618
+ 7572 7501
= 7620 1
+ 255 7618
+ 51 7622
+ 496 7501
+ 51 7624
= 7625 577
= 7624 1
+ 496 577
= 7628 7583
+ 358 8
+ 5 2444
= 7630 7631
all 7632
spec 34 255 2057
spec 7633 51 7634
spec 7629 253 7635
subst 7627 7575 7486 7581 7636
refl 7623
law 7638
subst 7626 7622 7486 7637 7639
spec 7584 7618 7585
subst 7621 7623 7487 7640 7641
+ 7501 317
+ 7572 394
= 7644 7582
= 394 1
+ 253 51
= 1150 7588
spec 15 253 2057
spec 7648 51 7649
= 1 7513
= 7513 1
+ 253 0
s 7653
= 7594 193
add0 253
law 7656
refl 7654
law 7658
subst 7655 7653 253 7657 7659
addS 253 0
law 7661
subst 7652 7654 317 7660 7662
refl 7647
law 7664
subst 7651 7647 317 7663 7665
subst 7646 7647 7618 7650 7666
refl 7643
law 7668
subst 7645 317 7618 7667 7669
+ 1 394
= 6748 7671
refl 6746
law 7673
subst 7672 394 7501 7609 7674
subst 7476 7643 7619 7670 7675
subst 7476 7619 7487 7642 7676
subst 7476 7487 7478 7617 7677
subst 7476 7478 497 7484 7678
mp 6747 7475 7679
= 243 1520
imp 7681 89
all 7682
imp 7683 89
+ 1525 112
= 17 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7684 7690
imp 7691 89
imp 7692 89
imp 1517 7693
imp 7694 89
imp 7695 89
imp 273 7696
imp 7697 89
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
all 7702
imp 7703 89
* 1518 112
s 7705
+ 7706 1
= 7707 1698
imp 7708 89
all 7709
imp 7710 89
+ 1703 7705
= 17 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7711 7717
imp 7718 89
imp 7719 89
imp 1695 7720
imp 7721 89
imp 7722 89
imp 273 7723
imp 7724 89
imp 7725 89
all 7726
imp 7727 89
imp 7728 89
all 7729
imp 7730 89
imp 7704 7731
spec 1137 496 2057
spec 7732 17 7733
mp 1800 7734 2057
mp 6745 7680 7735
* 1553 112
s 7737
+ 7738 1
= 7739 1631
imp 7740 89
all 7741
imp 7742 89
+ 1636 7737
= 17 7744
imp 7745 89
all 7746
imp 7747 89
imp 7748 89
imp 7743 7749
imp 7750 89
imp 7751 89
imp 1628 7752
imp 7753 89
imp 7754 89
imp 273 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 2263 7763
spec 1137 255 2057
spec 7764 5 7765
mp 1824 7766 2057
mp 6718 7736 7767
* 320 112
s 7769
+ 7770 1
= 7771 1927
imp 7772 89
all 7773
imp 7774 89
+ 1932 7769
= 17 7776
imp 7777 89
all 7778
imp 7779 89
imp 7780 89
imp 7775 7781
imp 7782 89
imp 7783 89
imp 1924 7784
imp 7785 89
imp 7786 89
imp 273 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 2776 7795
spec 1137 253 2057
spec 7796 1 7797
mp 2590 7798 2057
mp 6691 7768 7799
* 6663 395
* 7801 1724
= 7802 1
* 5 6660
* 7804 127
* 394 7805
* 395 1
* 7807 112
* 317 7808
+ 7806 7809
* 17 395
* 7811 253
* 497 7812
* 6663 5
* 7814 127
* 394 7815
+ 7813 7816
= 7817 1
* 394 17
* 317 17
+ 7819 7820
* 497 112
* 394 112
+ 7822 7823
* 193 112
= 7824 7825
= 1 358
= 1 7479
subst 7828 7477 496 2057 7611
refl 496
law 7830
subst 7827 496 7477 7829 7831
= 7824 1
+ 5686 5710
+ 17 7834
+ 17 7835
* 7478 17
* 7480 112
= 1 7838
= 7838 1
* 7487 17
+ 51 7492
* 7842 112
= 7843 1
* 51 17
* 7486 17
+ 7845 7846
* 51 112
* 7492 112
+ 7848 7849
= 7850 1
+ 17 7846
+ 112 7849
= 7853 113
= 7849 1
* 7485 17
+ 7845 7856
* 7491 112
+ 7848 7858
= 7859 1
+ 17 7856
+ 112 7858
= 7862 113
= 7858 1
+ 5696 5723
+ 5698 6352
= 7866 1
+ 5686 5723
* 112 255
+ 7869 6352
+ 7869 1
= 7870 7871
refl 7868
law 7873
subst 7872 5723 5710 6357 7874
+ 1 6352
= 7866 7876
refl 7865
law 7878
subst 7877 5696 5686 5704 7879
subst 7867 7868 7834 7875 7880
* 7491 1
+ 5675 5674
= 7882 7883
* 7528 1
+ 5674 59
= 7885 7886
all 7887
spec 80 253 2057
spec 7888 255 7889
spec 7884 17 7890
subst 7864 7865 7834 7881 7891
refl 7861
law 7893
subst 7863 7856 7834 7892 7894
+ 1 7858
= 7859 7896
spec 56 17 2057
refl 7857
law 7899
subst 7897 7845 17 7898 7900
subst 7860 7861 7835 7895 7901
* 7492 1
+ 55 7882
= 7903 7904
* 7543 1
+ 55 59
= 7906 7907
all 7908
spec 80 51 2057
spec 7909 7485 7910
spec 7905 17 7911
subst 7855 7857 7835 7902 7912
refl 7852
law 7914
subst 7854 7846 7835 7913 7915
+ 1 7849
= 7850 7917
refl 7847
law 7919
subst 7918 7845 17 7898 7920
subst 7851 7852 7836 7916 7921
* 7842 1
+ 55 7903
= 7923 7924
spec 7909 7486 7910
spec 7925 17 7926
subst 7844 7847 7836 7922 7927
= 7838 5725
refl 7837
law 7930
subst 7929 7478 7487 7616 7931
subst 7840 7841 7836 7928 7932
subst 7839 7837 7836 7933 7931
+ 17 5710
+ 17 5686
+ 7935 7936
* 112 496
+ 112 7938
+ 112 7869
+ 7939 7940
= 7941 1
+ 5710 7936
+ 17 7943
+ 7938 7940
+ 112 7945
= 7946 113
= 7945 1
+ 5710 5686
+ 17 7949
+ 7938 7869
+ 112 7951
= 7952 113
+ 7938 1
+ 1 7938
= 7954 7955
spec 15 5710 2057
spec 7956 5686 7957
refl 7950
law 7959
subst 7953 7949 7834 7958 7960
+ 7938 113
+ 112 7954
= 7962 7963
* 127 358
+ 7965 8
+ 7965 1
+ 5 7967
= 7966 7968
all 7969
spec 34 5710 2057
spec 7970 17 7971
spec 7964 5686 7972
subst 7948 7950 7835 7961 7973
refl 7944
law 7975
subst 7947 7943 7835 7974 7976
+ 7939 1
= 7978 7963
+ 127 5
+ 7980 1
+ 127 8
= 7981 7982
all 7983
spec 23 17 2057
spec 7984 5710 7985
spec 7979 7936 7986
subst 7942 7944 7836 7977 7987
+ 7935 7820
+ 7939 7823
= 7990 7978
= 7823 1
* 7618 17
* 7501 112
= 7994 1
+ 7845 5696
+ 7848 5698
= 7997 1
+ 17 5696
+ 112 5698
= 8000 113
refl 7999
law 8002
subst 8001 5696 5686 5704 8003
+ 1 5698
= 7997 8005
refl 7996
law 8007
subst 8006 7845 17 7898 8008
subst 7998 7999 7936 8004 8009
* 7501 1
+ 55 5675
= 8011 8012
spec 7909 253 7910
spec 8013 17 8014
subst 7995 7996 7936 8010 8015
= 7823 5725
refl 7820
law 8018
subst 8017 317 7618 7667 8019
subst 7992 7993 7936 8016 8020
refl 7989
law 8022
subst 7991 7820 7936 8021 8023
+ 1 7823
= 7824 8025
= 7822 1
* 7501 17
* 7572 112
= 8029 1
+ 7845 5723
+ 7848 6352
= 8032 1
+ 17 5723
+ 112 6352
= 8035 113
refl 8034
law 8037
subst 8036 5723 5710 6357 8038
= 8032 7876
refl 8031
law 8041
subst 8040 7845 17 7898 8042
subst 8033 8034 7935 8039 8043
* 7572 1
+ 55 5674
= 8045 8046
spec 7909 255 7910
spec 8047 17 8048
subst 8030 8031 7935 8044 8049
= 7822 5725
refl 7819
law 8052
subst 8051 394 7501 7609 8053
subst 8027 8028 7935 8050 8054
refl 7821
law 8056
subst 8026 7819 7935 8055 8057
subst 7833 7989 7937 8024 8058
subst 7833 7937 7836 7988 8059
subst 7833 7836 7837 7934 8060
subst 7826 7477 496 7832 8061
* 497 1
+ 8063 7816
= 8064 7824
= 1 7812
+ 255 317
= 8067 496
imp 2303 1148
imp 2348 5517
imp 8070 89
imp 8071 89
imp 2312 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
all 8084
imp 8085 89
imp 2310 8086
imp 8087 89
imp 8069 8088
imp 8089 89
+ 496 394
= 8091 358
imp 6800 2431
imp 1800 8093
imp 5792 8094
imp 8092 8095
imp 5818 8096
+ 358 497
= 8098 319
imp 6928 2592
imp 2752 8100
imp 5869 8101
imp 8099 8102
imp 5843 8103
all 8104
+ 319 359
= 8106 348
imp 7064 2778
imp 1230 8108
imp 1193 8109
imp 8107 8110
imp 5901 8111
all 8112
all 8113
imp 2372 2890
imp 2348 8115
imp 2312 8116
imp 5959 8117
all 8118
all 8119
all 8120
imp 5972 1148
imp 6005 1236
imp 8123 89
imp 8124 89
imp 3049 8125
imp 8126 89
imp 8127 89
imp 5981 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 5979 8142
imp 8143 89
imp 8122 8144
imp 8145 89
imp 2510 1485
imp 2486 8147
imp 2450 8148
imp 8146 8149
all 8150
all 8151
all 8152
all 8153
= 6044 255
imp 8155 89
all 8156
imp 8157 89
imp 8158 1148
= 1150 1194
imp 8160 89
all 8161
imp 8162 89
= 1155 2451
imp 6092 1239
imp 8165 89
imp 8166 89
imp 8164 8167
imp 8168 89
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
all 8176
imp 8177 89
imp 8178 89
all 8179
imp 8180 89
imp 8163 8181
imp 8182 89
imp 8159 8183
imp 8184 89
= 254 1165
imp 2648 1486
imp 8186 8187
imp 8185 8188
all 8189
all 8190
all 8191
all 8192
all 8193
spec 1495 496 2057
spec 8194 255 8195
spec 8154 127 8196
spec 8121 317 8197
spec 8114 17 8198
spec 8105 5 8199
spec 8097 6660 8200
mp 8090 8201 2057
= 8091 1
subst 7828 7477 7486 7613 7611
= 8091 2306
refl 8067
law 8206
subst 8205 317 7618 7667 8207
subst 8203 7622 7486 7637 8208
subst 8203 7486 7477 8204 8209
subst 8203 7477 496 2057 8210
mp 8068 8202 8211
mp 1800 8212 2057
mp 1824 8213 2057
mp 6691 8214 7799
refl 7805
law 8216
subst 8066 7805 17 8215 8217
* 394 1
+ 7822 8219
= 8220 7824
= 1 7815
= 7477 496
imp 4585 4320
imp 4616 4330
imp 8225 89
imp 8226 89
imp 2348 8227
imp 8228 89
imp 8229 89
imp 4592 8230
imp 8231 89
imp 8232 89
all 8233
imp 8234 89
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
all 8242
imp 8243 89
imp 4590 8244
imp 8245 89
imp 8224 8246
imp 8247 89
= 2437 359
imp 8249 89
all 8250
imp 8251 89
imp 8252 1148
= 2299 319
imp 8254 89
all 8255
imp 8256 89
= 6814 1202
imp 6839 1236
imp 8259 89
imp 8260 89
imp 2486 8261
imp 8262 89
imp 8263 89
imp 8258 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
all 8273
imp 8274 89
imp 8275 89
all 8276
imp 8277 89
imp 8257 8278
imp 8279 89
imp 8253 8280
imp 8281 89
= 7479 358
* 6801 127
= 8284 112
imp 2776 8285
imp 6745 8286
imp 5792 8287
imp 8283 8288
imp 8282 8289
= 2599 320
imp 8291 89
all 8292
imp 8293 89
imp 8294 2304
= 2437 348
imp 8296 89
all 8297
imp 8298 89
= 6941 1165
imp 7001 2378
imp 8301 89
imp 8302 89
imp 2648 8303
imp 8304 89
imp 8305 89
imp 8300 8306
imp 8307 89
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
all 8312
imp 8313 89
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
all 8318
imp 8319 89
imp 8299 8320
imp 8321 89
imp 8295 8322
imp 8323 89
+ 359 496
= 8325 319
= 1581 127
imp 2263 8327
imp 3835 8328
imp 5869 8329
imp 8326 8330
imp 8324 8331
all 8332
= 2786 1553
imp 8334 89
all 8335
imp 8336 89
imp 8337 2442
= 2599 274
imp 8339 89
all 8340
imp 8341 89
= 7076 1194
imp 7136 2516
imp 8344 89
imp 8345 89
imp 2835 8346
imp 8347 89
imp 8348 89
imp 8343 8349
imp 8350 89
imp 8351 89
all 8352
imp 8353 89
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
all 8358
imp 8359 89
imp 8360 89
all 8361
imp 8362 89
imp 8342 8363
imp 8364 89
imp 8338 8365
imp 8366 89
+ 320 358
= 8368 348
imp 7704 3665
imp 4492 8370
imp 1193 8371
imp 8369 8372
imp 8367 8373
all 8374
all 8375
= 2898 1518
imp 8377 89
all 8378
imp 8379 89
imp 8380 2604
= 2786 1202
imp 8382 89
all 8383
imp 8384 89
= 7186 1157
imp 7246 2678
imp 8387 89
imp 8388 89
imp 2946 8389
imp 8390 89
imp 8391 89
imp 8386 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
imp 8400 89
all 8401
imp 8402 89
imp 8403 89
all 8404
imp 8405 89
imp 8385 8406
imp 8407 89
imp 8381 8408
imp 8409 89
imp 421 2778
imp 4616 8411
imp 2348 8412
imp 4592 8413
imp 8410 8414
all 8415
all 8416
all 8417
= 3003 1203
imp 8419 89
all 8420
imp 8421 89
imp 8422 1148
= 2898 1165
imp 8424 89
all 8425
imp 8426 89
= 7296 2313
imp 3049 7359
imp 8429 89
imp 8430 89
imp 8428 8431
imp 8432 89
imp 8433 89
all 8434
imp 8435 89
imp 8436 89
all 8437
imp 8438 89
imp 8439 89
all 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8427 8445
imp 8446 89
imp 8423 8447
imp 8448 89
imp 6839 1485
imp 2486 8450
imp 8258 8451
imp 8449 8452
all 8453
all 8454
all 8455
all 8456
spec 8194 394 8195
spec 8457 112 8458
spec 8418 253 8459
spec 8376 17 8460
spec 8333 395 8461
spec 8290 1 8462
mp 8248 8463 2057
mp 8223 8464 2057
mp 1800 8465 2057
mp 6718 8466 7767
mp 2590 8467 2057
refl 7808
law 8469
subst 8222 7808 17 8468 8470
subst 8221 17 7808 8471 8057
subst 8065 17 7805 8218 8472
subst 7818 7821 6663 8062 8473
* 5 112
* 1 8475
* 112 253
* 5 8477
* 1 8478
* 253 255
* 112 8480
* 5 8481
* 1 8482
* 5 7869
* 1 8484
* 5 127
* 1 8486
* 127 253
* 5 8488
* 1 8489
* 127 8480
* 5 8491
* 1 8492
* 127 255
* 5 8494
* 1 8495
+ 8493 8496
+ 8490 8497
+ 8487 8498
+ 8485 8499
+ 8483 8500
+ 8479 8501
+ 8476 8502
= 1 7817
+ 8483 8485
+ 8479 8505
+ 8476 8506
+ 8499 8507
* 17 8480
* 5 8509
* 255 496
* 253 8511
* 17 8512
* 5 8513
* 253 496
* 17 8515
* 5 8516
+ 8514 8517
+ 8510 8518
+ 5687 8519
* 17 127
* 5 8521
* 17 8494
* 5 8523
* 127 8511
* 17 8525
* 5 8526
* 127 496
* 17 8528
* 5 8529
+ 8527 8530
+ 8524 8531
+ 8522 8532
+ 8520 8533
= 8534 1
+ 8485 8498
+ 8483 8536
+ 8479 8537
+ 8476 8538
+ 8487 8539
+ 8530 8519
+ 8527 8541
+ 8524 8542
+ 8522 8543
+ 5687 8544
= 8545 1
+ 8487 8538
+ 8476 8547
+ 5687 8543
+ 8522 8549
+ 8522 1
= 8550 8551
= 8549 1
+ 8487 8537
+ 8479 8554
+ 5687 8542
+ 8524 8556
+ 8524 1
= 8557 8558
= 8556 1
+ 8487 8536
+ 8483 8561
+ 5687 8541
+ 8527 8563
+ 8527 1
= 8564 8565
+ 8530 1
+ 5687 8567
+ 5687 1
+ 8530 8569
= 8568 8570
* 17 7869
+ 8572 8
+ 8572 1
+ 5 8574
= 8573 8575
all 8576
spec 34 8487 2057
spec 8577 8485 8578
spec 8571 8498 8579
refl 8562
law 8581
subst 8566 8561 8500 8580 8582
+ 5687 8565
+ 8527 8569
= 8584 8585
spec 8577 8483 8578
spec 8586 8536 8587
subst 8560 8562 8501 8583 8588
refl 8555
law 8590
subst 8559 8554 8501 8589 8591
+ 5687 8558
+ 8524 8569
= 8593 8594
spec 8577 8479 8578
spec 8595 8537 8596
subst 8553 8555 8502 8592 8597
refl 8548
law 8599
subst 8552 8547 8502 8598 8600
+ 5687 8551
+ 8522 8569
= 8602 8603
spec 8577 8476 8578
spec 8604 8538 8605
subst 8546 8548 8503 8601 8606
+ 8498 8507
+ 8487 8608
+ 8519 8533
+ 5687 8610
= 8611 8569
= 8610 1
+ 8485 8497
+ 8483 8614
+ 8479 8615
+ 8476 8616
+ 8490 8617
+ 8530 8518
+ 8527 8619
+ 8524 8620
+ 8522 8621
+ 8510 8622
= 8623 1
+ 8490 8616
+ 8476 8625
+ 8510 8621
+ 8522 8627
= 8628 8551
= 8627 1
+ 8490 8615
+ 8479 8631
+ 8510 8620
+ 8524 8633
= 8634 8558
= 8633 1
+ 8490 8614
+ 8483 8637
+ 8510 8619
+ 8527 8639
= 8640 8565
+ 8510 8567
+ 8510 1
+ 8530 8643
= 8642 8644
* 112 8511
* 17 8646
+ 8647 8
+ 8647 1
+ 5 8649
= 8648 8650
all 8651
spec 34 8490 2057
spec 8652 8485 8653
spec 8645 8497 8654
refl 8638
law 8656
subst 8641 8637 8536 8655 8657
+ 8510 8565
+ 8527 8643
= 8659 8660
spec 8652 8483 8653
spec 8661 8614 8662
subst 8636 8638 8537 8658 8663
refl 8632
law 8665
subst 8635 8631 8537 8664 8666
+ 8510 8558
+ 8524 8643
= 8668 8669
spec 8652 8479 8653
spec 8670 8615 8671
subst 8630 8632 8538 8667 8672
refl 8626
law 8674
subst 8629 8625 8538 8673 8675
+ 8510 8551
+ 8522 8643
= 8677 8678
spec 8652 8476 8653
spec 8679 8616 8680
subst 8624 8626 8539 8676 8681
+ 8497 8507
+ 8490 8683
+ 8518 8533
+ 8510 8685
= 8686 8643
= 8685 1
+ 8485 8496
+ 8483 8689
+ 8479 8690
+ 8476 8691
+ 8493 8692
+ 8530 8517
+ 8527 8694
+ 8524 8695
+ 8522 8696
+ 8514 8697
= 8698 1
+ 8493 8691
+ 8476 8700
+ 8514 8696
+ 8522 8702
= 8703 8551
= 8702 1
+ 8493 8690
+ 8479 8706
+ 8514 8695
+ 8524 8708
= 8709 8558
= 8708 1
+ 8493 8689
+ 8483 8712
+ 8514 8694
+ 8527 8714
= 8715 8565
+ 8514 8567
+ 8514 1
+ 8530 8718
= 8717 8719
* 496 358
* 255 8721
* 112 8722
* 17 8723
+ 8724 8
+ 8724 1
+ 5 8726
= 8725 8727
all 8728
spec 34 8493 2057
spec 8729 8485 8730
spec 8720 8496 8731
refl 8713
law 8733
subst 8716 8712 8614 8732 8734
+ 8514 8565
+ 8527 8718
= 8736 8737
spec 8729 8483 8730
spec 8738 8689 8739
subst 8711 8713 8615 8735 8740
refl 8707
law 8742
subst 8710 8706 8615 8741 8743
+ 8514 8558
+ 8524 8718
= 8745 8746
spec 8729 8479 8730
spec 8747 8690 8748
subst 8705 8707 8616 8744 8749
refl 8701
law 8751
subst 8704 8700 8616 8750 8752
+ 8514 8551
+ 8522 8718
= 8754 8755
spec 8729 8476 8730
spec 8756 8691 8757
subst 8699 8701 8617 8753 8758
+ 8496 8507
+ 8493 8760
+ 8517 8533
+ 8514 8762
= 8763 8718
= 8762 1
+ 8496 8506
+ 8476 8766
+ 8517 8532
+ 8522 8768
= 8769 8551
= 8768 1
+ 8496 8505
+ 8479 8772
+ 8517 8531
+ 8524 8774
= 8775 8558
= 8774 1
+ 8496 8485
+ 8483 8778
+ 8517 8530
+ 8527 8780
= 8781 8565
+ 8517 1
+ 1 8517
= 8783 8784
spec 15 8496 2057
spec 8785 8485 8786
refl 8779
law 8788
subst 8782 8778 8689 8787 8789
+ 8517 8565
+ 8527 8783
= 8791 8792
* 255 358
* 112 8794
* 17 8795
+ 8796 8
+ 8796 1
+ 5 8798
= 8797 8799
all 8800
spec 34 8496 2057
spec 8801 8483 8802
spec 8793 8485 8803
subst 8777 8779 8690 8790 8804
refl 8773
law 8806
subst 8776 8772 8690 8805 8807
+ 8517 8558
+ 8524 8783
= 8809 8810
spec 8801 8479 8802
spec 8811 8505 8812
subst 8771 8773 8691 8808 8813
refl 8767
law 8815
subst 8770 8766 8691 8814 8816
+ 8517 8551
+ 8522 8783
= 8818 8819
spec 8801 8476 8802
spec 8820 8506 8821
subst 8765 8767 8692 8817 8822
refl 8761
law 8824
subst 8764 8760 8692 8823 8825
+ 8518 1
+ 8514 8783
= 8827 8828
+ 8724 5
+ 8830 1
= 8831 8725
all 8832
spec 23 8493 2057
spec 8833 8496 8834
spec 8829 8507 8835
subst 8688 8761 8693 8826 8836
subst 8688 8693 8617 8759 8837
refl 8684
law 8839
subst 8687 8683 8617 8838 8840
+ 8519 1
+ 8510 8827
= 8842 8843
+ 8647 5
+ 8845 1
= 8846 8648
all 8847
spec 23 8490 2057
spec 8848 8497 8849
spec 8844 8507 8850
subst 8613 8684 8618 8841 8851
subst 8613 8618 8539 8682 8852
refl 8609
law 8854
subst 8612 8608 8539 8853 8855
+ 8520 1
+ 5687 8842
= 8857 8858
+ 8572 5
+ 8860 1
= 8861 8573
all 8862
spec 23 8487 2057
spec 8863 8498 8864
spec 8859 8507 8865
subst 8535 8609 8540 8856 8866
subst 8535 8540 8503 8607 8867
+ 8499 7809
+ 8520 7816
= 8870 8857
= 7816 1
+ 8476 8485
* 7618 8873
+ 8522 8530
* 7501 8875
= 8876 1
+ 8479 8483
+ 8873 8878
+ 8524 8527
+ 8875 8880
= 8881 1
+ 8485 8878
+ 8476 8883
+ 8530 8880
+ 8522 8885
= 8886 8551
= 8885 1
+ 8485 8483
+ 8479 8889
+ 8530 8527
+ 8524 8891
= 8892 8558
+ 1 8530
= 8567 8894
spec 15 8485 2057
spec 8895 8483 8896
refl 8890
law 8898
subst 8893 8889 8505 8897 8899
+ 8530 8558
+ 8524 8567
= 8901 8902
* 253 358
* 112 8904
* 17 8905
+ 8906 8
+ 8906 1
+ 5 8908
= 8907 8909
all 8910
spec 34 8485 2057
spec 8911 8479 8912
spec 8903 8483 8913
subst 8888 8890 8506 8900 8914
refl 8884
law 8916
subst 8887 8883 8506 8915 8917
+ 8875 1
+ 8522 8567
= 8919 8920
* 17 8477
+ 8922 5
+ 8923 1
+ 8922 8
= 8924 8925
all 8926
spec 23 8476 2057
spec 8927 8485 8928
spec 8921 8878 8929
subst 8882 8884 8507 8918 8930
* 51 8873
* 253 8873
+ 8932 8933
* 51 8875
* 255 8875
+ 8935 8936
= 8937 1
+ 8873 8933
+ 8875 8936
= 8940 8919
= 8936 1
* 253 8476
* 253 8485
+ 8943 8944
* 255 8522
* 255 8530
+ 8946 8947
= 8948 1
+ 8479 8944
+ 8524 8947
= 8951 8558
= 8947 1
* 253 8484
* 1 8954
* 255 8529
* 5 8956
= 8957 59
= 8956 1
* 253 7869
* 5 8960
* 255 8528
* 17 8962
= 8963 70
= 8962 1
* 8477 255
* 8494 1
* 127 5675
= 8967 8968
* 5721 1
* 253 59
= 8970 8971
all 8972
spec 86 112 2057
spec 8973 253 8974
spec 8969 255 8975
* 253 112
* 8977 255
* 255 127
* 8979 496
= 8980 6341
spec 5702 112 5703
refl 8978
law 8983
subst 8981 8977 8477 8982 8984
= 1 8980
* 8979 1
* 127 1
* 255 8988
= 8987 8989
spec 5739 112 5740
spec 8990 255 8991
subst 8986 8978 8960 8992 8984
subst 8965 8978 8966 8985 8993
subst 8965 8966 8481 8976 8994
refl 8961
law 8996
subst 8964 8960 8481 8995 8997
* 5708 7869
spec 5713 7869 5719
* 5721 7869
* 5723 8528
* 1 8528
= 9002 9003
refl 9001
law 9005
subst 9004 5721 5708 5727 9006
= 1 9002
spec 5734 7869 5741
subst 9008 9001 8954 9009 9006
subst 8959 9001 8999 9007 9010
subst 8959 8999 8961 9000 9011
subst 8959 8961 8482 8998 9012
refl 8955
law 9014
subst 8958 8954 8482 9013 9015
* 1 253
* 9017 8484
* 6361 1
* 5 5675
= 9019 9020
spec 86 1 2057
spec 85 253 9022
spec 9021 8484 9023
* 253 1
* 9025 8484
* 6369 8529
* 1 8529
= 9027 9028
spec 5702 1 5703
refl 9026
law 9031
subst 9029 9025 9017 9030 9032
= 1 9027
* 6369 1
* 255 59
= 9035 9036
spec 5739 1 5740
spec 9037 8484 9038
subst 9034 9026 8944 9039 9032
subst 8953 9026 9018 9033 9040
subst 8953 9018 8955 9024 9041
subst 8953 8955 8483 9016 9042
refl 8950
law 9044
subst 8952 8944 8483 9043 9045
+ 1 8947
= 8948 9047
= 8946 1
* 253 8475
* 1 9050
* 255 8521
* 5 9052
= 9053 59
= 9052 1
* 5 8977
* 17 8979
= 9057 70
refl 9056
law 9059
subst 9058 8977 8477 8982 9060
* 5708 112
spec 5713 112 5719
* 5721 112
* 5723 127
* 1 127
= 9065 9066
refl 9064
law 9068
subst 9067 5721 5708 5727 9069
= 1 9065
spec 5734 112 5741
subst 9071 9064 9050 9072 9069
subst 9055 9064 9062 9070 9073
subst 9055 9062 9056 9063 9074
subst 9055 9056 8478 9061 9075
refl 9051
law 9077
subst 9054 9050 8478 9076 9078
* 9017 8475
spec 9021 8475 9023
* 9025 8475
* 6369 8521
* 1 8521
= 9083 9084
refl 9082
law 9086
subst 9085 9025 9017 9030 9087
= 1 9083
spec 9037 8475 9038
subst 9089 9082 8943 9090 9087
subst 9049 9082 9080 9088 9091
subst 9049 9080 9051 9081 9092
subst 9049 9051 8479 9079 9093
refl 8945
law 9095
subst 9048 8943 8479 9094 9096
subst 8949 8950 8878 9046 9097
* 255 8551
+ 8946 5675
= 9099 9100
* 496 8
+ 5735 5674
= 9102 9103
all 9104
spec 74 253 2057
spec 9105 8476 9106
spec 9101 8485 9107
subst 8942 8945 8878 9098 9108
refl 8939
law 9110
subst 8941 8933 8878 9109 9111
+ 1 8936
= 8937 9113
= 8935 1
* 51 8476
* 51 8485
+ 9116 9117
* 51 8522
* 51 8530
+ 9119 9120
= 9121 1
+ 8476 9117
+ 8522 9120
= 9124 8551
spec 56 8485 2057
refl 9123
law 9127
subst 9125 9117 8485 9126 9128
+ 1 9120
= 9121 9130
spec 56 8476 2057
refl 9118
law 9133
subst 9131 9116 8476 9132 9134
subst 9122 9123 8873 9129 9135
* 51 8551
+ 9119 55
= 9137 9138
* 51 8
+ 259 55
= 9140 9141
all 9142
spec 74 51 2057
spec 9143 8476 9144
spec 9139 8485 9145
subst 9115 9118 8873 9136 9146
refl 8934
law 9148
subst 9114 8932 8873 9147 9149
subst 8938 8939 8879 9112 9150
spec 8013 8873 8014
subst 8877 8934 8879 9151 9152
subst 8877 8879 8507 8931 9153
* 7618 7808
* 7501 7815
= 9156 8011
= 7815 1
* 1 6361
+ 64 9159
* 9160 112
* 5 6363
+ 5691 9162
* 9163 127
= 9164 1
* 64 112
* 9159 112
+ 9166 9167
* 5691 127
* 9162 127
+ 9169 9170
= 9171 1
+ 8476 9167
+ 8522 9170
= 9174 8551
= 9170 1
* 6361 112
* 1 9177
* 6363 127
* 5 9179
= 9180 59
= 9179 1
* 5 5698
* 496 127
* 17 9184
= 9185 70
spec 6355 112 6356
refl 9183
law 9188
subst 9186 5698 7869 9187 9189
spec 6366 112 6367
subst 9182 9183 8484 9190 9191
refl 9178
law 9193
subst 9181 9177 8484 9192 9194
* 9162 1
* 5 6364
= 9196 9197
spec 85 6361 9022
spec 9198 112 9199
subst 9176 9178 8485 9195 9200
refl 9173
law 9202
subst 9175 9167 8485 9201 9203
+ 1 9170
= 9171 9205
* 5691 1
* 5 70
= 9207 9208
spec 85 5 9022
spec 9209 112 9210
refl 9168
law 9212
subst 9206 9166 8476 9211 9213
subst 9172 9173 8873 9204 9214
* 9163 1
+ 9207 9196
= 9216 9217
+ 5693 5
* 9219 1
+ 5757 59
= 9220 9221
all 9222
spec 80 64 2057
spec 9223 9159 9224
spec 9218 112 9225
subst 9165 9168 8873 9215 9226
= 7815 9066
= 7814 1
+ 5 6361
* 9230 1
+ 17 6363
* 9232 5
= 9233 1
+ 59 9019
* 6363 5
+ 69 9236
= 9237 1
+ 64 9019
+ 5691 9236
+ 5691 1
= 9240 9241
= 9236 1
* 5 5701
* 5 496
* 17 9245
= 9246 1
* 64 255
spec 9209 255 9210
* 69 496
= 9250 6341
refl 2591
law 9252
subst 9251 59 64 2291 9253
= 1 9250
spec 5717 1 5718
spec 84 255 9256
subst 9255 2591 9244 9257 9253
subst 9247 2591 9248 9254 9258
subst 9247 9248 9159 9249 9259
* 17 5735
= 9261 70
spec 6355 1 6356
refl 9020
law 9264
subst 9262 5675 5701 9263 9265
spec 6366 1 6367
subst 9243 9020 9244 9266 9267
subst 9243 9244 9159 9260 9268
refl 9239
law 9270
subst 9242 9019 9159 9269 9271
+ 1 9236
= 9237 9273
refl 9235
law 9275
subst 9274 59 64 2291 9276
subst 9238 9239 9160 9272 9277
* 9232 1
+ 70 6364
= 9279 9280
* 135 1
+ 599 59
= 9282 9283
all 9284
spec 80 5 2057
spec 9285 6361 9286
spec 9281 1 9287
subst 9234 9235 9160 9278 9288
= 7814 64
= 6663 1
* 7501 5
* 7572 17
= 9293 1
+ 259 6369
+ 7845 6371
= 9296 1
+ 5 6369
+ 17 6371
= 9299 25
refl 9298
law 9301
subst 9300 6369 6361 6374 9302
+ 1 6371
= 9296 9304
spec 56 5 2057
refl 9295
law 9307
subst 9305 259 5 9306 9308
subst 9297 9298 9230 9303 9309
spec 8047 5 8048
subst 9294 9295 9230 9310 9311
= 6663 2288
refl 395
law 9314
subst 9313 394 7501 7609 9315
subst 9291 9292 9230 9312 9316
refl 7807
law 9318
subst 9290 395 9230 9317 9319
subst 9229 9231 9160 9289 9320
subst 9228 7807 9160 9321 8470
subst 9158 9161 8873 9227 9322
refl 9155
law 9324
subst 9157 7808 8873 9323 9325
* 1 7815
= 7816 9327
refl 7809
law 9329
subst 9328 317 7618 7667 9330
subst 8872 9155 8874 9326 9331
subst 8872 8874 8507 9154 9332
refl 8869
law 9334
subst 8871 7809 8507 9333 9335
+ 1 7816
= 7817 9337
= 7813 1
+ 8487 8490
* 7501 9340
+ 5687 8510
* 7572 9342
= 9343 1
+ 9340 8497
+ 9342 1
+ 5687 8643
= 9346 9347
spec 8863 8490 8864
spec 9348 8497 9349
* 51 9340
* 255 9340
+ 9351 9352
* 51 9342
* 496 9342
+ 9354 9355
= 9356 1
+ 9340 9352
+ 9342 9355
= 9359 9346
= 9355 1
+ 8496 8493
spec 8785 8493 8786
* 255 8487
* 255 8490
+ 9364 9365
* 496 5687
* 496 8510
+ 9367 9368
= 9369 1
+ 8496 9365
+ 8517 9368
= 9372 8783
= 9368 1
* 255 8489
* 1 9375
* 496 8509
* 5 9377
= 9378 59
= 9377 1
* 255 8488
* 5 9381
* 496 8480
* 17 9383
= 9384 70
= 9383 1
* 255 253
* 127 9387
* 496 255
* 253 9389
= 9390 9025
spec 6355 253 6356
refl 9388
law 9393
subst 9391 9387 8480 9392 9394
* 8494 253
* 8515 1
* 253 5674
= 9397 9398
all 9037
spec 86 127 2057
spec 9400 255 9401
spec 9399 253 9402
* 8979 253
* 496 253
* 9405 255
= 9406 5701
spec 6355 127 6356
refl 9404
law 9409
subst 9407 8979 8494 9408 9410
= 1 9406
* 9405 1
* 496 9025
= 9413 9414
spec 6386 127 6387
spec 9415 253 9416
subst 9412 9404 9381 9417 9410
subst 9386 9404 9396 9411 9418
subst 9386 9396 9388 9403 9419
subst 9386 9388 8491 9395 9420
refl 9382
law 9422
subst 9385 9381 8491 9421 9423
* 6361 8488
spec 6366 8488 6367
* 6369 8488
* 6371 8480
* 1 8480
= 9428 9429
refl 9427
law 9431
subst 9430 6369 6361 6374 9432
= 1 9428
spec 6381 8488 6388
subst 9434 9427 9375 9435 9432
subst 9380 9427 9425 9433 9436
subst 9380 9425 9382 9426 9437
subst 9380 9382 8492 9424 9438
refl 9376
law 9440
subst 9379 9375 8492 9439 9441
* 5701 8489
* 9245 1
* 5 5674
= 9444 9445
spec 85 255 9022
spec 9446 8489 9447
* 5675 8489
* 5735 8509
* 1 8509
= 9450 9451
refl 9449
law 9453
subst 9452 5675 5701 9263 9454
= 1 9450
spec 6386 1 6387
spec 5738 8489 9457
subst 9456 9449 9365 9458 9454
subst 9374 9449 9443 9455 9459
subst 9374 9443 9376 9448 9460
subst 9374 9376 8493 9442 9461
refl 9371
law 9463
subst 9373 9365 8493 9462 9464
+ 1 9368
= 9369 9466
= 9367 1
* 255 8486
* 1 9469
* 496 5686
* 5 9471
= 9472 59
= 9471 1
* 5 8979
* 17 9405
= 9476 70
refl 9475
law 9478
subst 9477 8979 8494 9408 9479
* 6361 127
spec 6366 127 6367
* 6369 127
* 6371 253
= 9484 9017
refl 9483
law 9486
subst 9485 6369 6361 6374 9487
= 1 9484
spec 6381 127 6388
subst 9489 9483 9469 9490 9487
subst 9474 9483 9481 9488 9491
subst 9474 9481 9475 9482 9492
subst 9474 9475 8495 9480 9493
refl 9470
law 9495
subst 9473 9469 8495 9494 9496
* 5701 8486
spec 9446 8486 9447
* 5675 8486
* 5735 5686
* 1 5686
= 9501 9502
refl 9500
law 9504
subst 9503 5675 5701 9263 9505
= 1 9501
spec 5738 8486 9457
subst 9507 9500 9364 9508 9505
subst 9468 9500 9498 9506 9509
subst 9468 9498 9470 9499 9510
subst 9468 9470 8496 9497 9511
refl 9366
law 9513
subst 9467 9364 8496 9512 9514
subst 9370 9371 9362 9465 9515
* 496 8569
+ 9367 5674
= 9517 9518
* 358 8
* 358 1
+ 6382 9521
= 9520 9522
all 9523
spec 74 255 2057
spec 9524 8487 9525
spec 9519 8490 9526
subst 9361 9366 9362 9516 9527
subst 9361 9362 8497 9363 9528
refl 9358
law 9530
subst 9360 9352 8497 9529 9531
+ 1 9355
= 9356 9533
= 9354 1
* 51 8487
* 51 8490
+ 9536 9537
* 51 5687
* 51 8510
+ 9539 9540
= 9541 1
+ 8487 9537
+ 5687 9540
= 9544 8569
spec 56 8490 2057
refl 9543
law 9547
subst 9545 9537 8490 9546 9548
+ 1 9540
= 9541 9550
spec 56 8487 2057
refl 9538
law 9553
subst 9551 9536 8487 9552 9554
subst 9542 9543 9340 9549 9555
* 51 8569
+ 9539 55
= 9557 9558
spec 9143 8487 9144
spec 9559 8490 9560
subst 9535 9538 9340 9556 9561
refl 9353
law 9563
subst 9534 9351 9340 9562 9564
subst 9357 9358 9345 9532 9565
spec 8047 9340 8048
subst 9344 9353 9345 9566 9567
subst 9344 9345 8499 9350 9568
* 7501 7805
* 7572 7812
= 9571 8045
= 7812 1
* 1 5708
+ 64 9574
* 9575 127
+ 5691 6337
* 9577 253
= 9578 1
* 64 127
* 9574 127
+ 9580 9581
* 6337 253
+ 5756 9583
= 9584 1
+ 8487 9581
+ 5687 9583
= 9587 8569
= 9583 1
* 5708 127
* 1 9590
* 5710 253
* 5 9592
= 9593 59
= 9592 1
* 253 127
* 5 9596
* 17 9387
= 9598 70
spec 5702 127 5703
refl 9597
law 9601
subst 9599 9596 8488 9600 9602
spec 5713 127 5719
subst 9595 9597 8489 9603 9604
refl 9591
law 9606
subst 9594 9590 8489 9605 9607
* 6337 1
* 5 5711
= 9609 9610
spec 85 5708 9022
spec 9611 127 9612
subst 9589 9591 8490 9608 9613
refl 9586
law 9615
subst 9588 9581 8490 9614 9616
+ 1 9583
= 9584 9618
spec 9209 127 9210
refl 9582
law 9621
subst 9619 9580 8487 9620 9622
subst 9585 9586 9340 9617 9623
* 9577 1
+ 9207 9609
= 9625 9626
spec 9223 9574 9224
spec 9627 127 9628
subst 9579 9582 9340 9624 9629
= 7812 9017
= 7811 1
+ 1 9017
* 5 9633
* 17 9230
= 9635 1
* 5 9017
+ 59 9637
* 17 6361
+ 69 9639
= 9640 1
+ 64 9637
+ 5691 9639
= 9643 9241
= 9639 1
* 64 253
spec 9209 253 9210
= 5679 5701
refl 1581
law 9649
subst 9648 59 64 2291 9650
= 1 5679
spec 84 253 9256
subst 9652 1581 9637 9653 9650
subst 9645 1581 9646 9651 9654
subst 9645 9646 9574 9647 9655
refl 9642
law 9657
subst 9644 9637 9574 9656 9658
+ 1 9639
= 9640 9660
refl 9638
law 9662
subst 9661 59 64 2291 9663
subst 9641 9642 9575 9659 9664
* 112 8
+ 148 599
= 9666 9667
all 9668
spec 74 5 2057
spec 9669 1 9670
spec 72 9017 9671
subst 9636 9638 9575 9665 9672
= 7811 70
= 395 1
* 7618 1
= 9292 1
+ 55 9025
= 9295 1
+ 1 9025
= 9298 8
refl 9680
law 9682
subst 9681 9025 9017 9030 9683
+ 1 6369
= 9295 9685
spec 56 1 2057
refl 9678
law 9688
subst 9686 55 1 9687 9689
subst 9679 9680 9633 9684 9690
spec 8013 1 8014
subst 9677 9678 9633 9691 9692
= 395 64
refl 6660
law 9695
subst 9694 317 7618 7667 9696
subst 9675 9676 9633 9693 9697
refl 7804
law 9699
subst 9674 6660 9633 9698 9700
subst 9632 9634 9575 9673 9701
subst 9631 7804 9575 9702 8217
subst 9573 9576 9340 9630 9703
refl 9570
law 9705
subst 9572 7805 9340 9704 9706
* 1 7812
= 7813 9708
refl 7806
law 9710
subst 9709 394 7501 7609 9711
subst 9339 9570 9341 9707 9712
subst 9339 9341 8499 9569 9713
refl 7810
law 9715
subst 9338 7806 8499 9714 9716
subst 7818 8869 8508 9336 9717
subst 7818 8508 8503 8868 9718
subst 8504 7810 8503 9719 9716
* 5 8480
* 1 9721
+ 9722 9159
+ 9574 9723
+ 64 9724
+ 112 127
* 9725 9726
* 17 8511
* 5 9728
+ 9729 9162
+ 6337 9730
+ 5691 9731
+ 127 253
* 9732 9733
= 9734 1
+ 8476 8487
+ 9736 8538
+ 8522 5687
+ 9738 8543
= 9739 1
+ 9738 1
= 9741 8603
spec 8927 8487 8928
spec 9742 8538 9743
subst 9740 8548 8503 8601 9744
* 64 9726
* 9724 9726
+ 9746 9747
* 5691 9733
* 9731 9733
+ 9749 9750
= 9751 1
+ 9736 9747
+ 9738 9750
= 9754 9741
= 9750 1
+ 8479 8490
+ 9757 8615
+ 8524 8510
+ 9759 8620
= 9760 1
+ 9759 1
= 9762 8669
* 112 8515
* 17 9764
+ 9765 5
+ 9766 1
+ 9765 8
= 9767 9768
all 9769
spec 23 8479 2057
spec 9770 8490 9771
spec 9763 8615 9772
subst 9761 8632 8538 8667 9773
* 9574 9726
* 9723 9726
+ 9775 9776
* 6337 9733
* 9730 9733
+ 9778 9779
= 9780 1
+ 9757 9776
+ 9759 9779
= 9783 9762
= 9779 1
+ 8483 8493
+ 9786 8689
+ 8527 8514
+ 9788 8694
= 9789 1
+ 9788 1
= 9791 8737
* 253 8721
* 112 9793
* 17 9794
+ 9795 5
+ 9796 1
+ 9795 8
= 9797 9798
all 9799
spec 23 8483 2057
spec 9800 8493 9801
spec 9792 8689 9802
subst 9790 8713 8615 8735 9803
* 9722 9726
* 9159 9726
+ 9805 9806
* 9729 9733
* 9162 9733
+ 9808 9809
= 9810 1
+ 9786 9806
+ 9788 9809
= 9813 9791
= 9809 1
* 9159 127
+ 9167 9816
* 9162 253
+ 9170 9818
= 9819 1
+ 8485 9816
+ 8530 9818
= 9822 8567
= 9818 1
* 1 9481
* 6363 253
* 5 9826
= 9827 59
= 9826 1
subst 9829 9475 8495 9480 9482
refl 9825
law 9831
subst 9828 9481 8495 9830 9832
spec 9198 127 9199
subst 9824 9825 8496 9833 9834
refl 9821
law 9836
subst 9823 9816 8496 9835 9837
+ 1 9818
= 9819 9839
refl 9817
law 9841
subst 9840 9167 8485 9201 9842
subst 9820 9821 8689 9838 9843
* 9162 128
+ 9170 9196
= 9845 9846
* 112 358
* 17 9848
* 9849 8
* 9849 5
* 9849 1
+ 9851 9852
= 9850 9853
all 9854
spec 74 9159 2057
spec 9855 112 9856
spec 9847 127 9857
subst 9815 9817 8689 9844 9858
refl 9812
law 9860
subst 9814 9806 8689 9859 9861
+ 1 9809
= 9810 9863
= 9808 1
* 9722 112
* 9722 127
+ 9866 9867
* 9729 127
* 9729 253
+ 9869 9870
= 9871 1
+ 8483 9867
+ 8527 9870
= 9874 8565
= 9870 1
* 9721 127
* 1 9877
* 9728 253
* 5 9879
= 9880 59
= 9879 1
* 8480 127
* 5 9883
* 8511 253
* 17 9885
= 9886 70
= 9885 1
* 253 8494
* 255 8515
= 9890 1
* 8488 255
* 8480 1
* 253 5675
= 9893 9894
spec 9400 253 9401
spec 9895 255 9896
* 9596 255
* 9387 496
= 9899 6341
refl 9898
law 9901
subst 9900 9596 8488 9600 9902
= 1 9899
* 9387 1
* 255 9025
= 9905 9906
spec 5739 127 5740
spec 9907 255 9908
subst 9904 9898 9889 9909 9902
subst 9891 9898 9892 9903 9910
subst 9891 9892 8491 9897 9911
* 253 8979
* 255 9405
= 9914 5675
refl 9913
law 9916
subst 9915 8979 8494 9408 9917
* 8511 1
* 255 5674
= 9919 9920
spec 5739 255 5740
spec 9921 127 9922
subst 9888 9913 9889 9918 9923
subst 9888 9889 8491 9912 9924
refl 9884
law 9926
subst 9887 9883 8491 9925 9927
* 9728 1
* 17 9919
= 9929 9930
spec 5717 8480 5718
spec 9931 127 9932
subst 9882 9884 8492 9928 9933
refl 9878
law 9935
subst 9881 9877 8492 9934 9936
* 9729 1
* 5 9929
= 9938 9939
spec 85 9721 9022
spec 9940 127 9941
subst 9876 9878 8493 9937 9942
refl 9873
law 9944
subst 9875 9867 8493 9943 9945
+ 1 9870
= 9871 9947
= 9869 1
* 9721 112
* 1 9950
* 9728 127
* 5 9952
= 9953 59
= 9952 1
* 8480 112
* 5 9956
* 8511 127
* 17 9958
= 9959 70
= 9958 1
* 253 5698
* 255 9184
= 9963 5675
refl 9962
law 9965
subst 9964 5698 7869 9187 9966
spec 9921 112 9922
subst 9961 9962 8960 9967 9968
subst 9961 8960 8481 8995 9969
refl 9957
law 9971
subst 9960 9956 8481 9970 9972
spec 9931 112 9932
subst 9955 9957 8482 9973 9974
refl 9951
law 9976
subst 9954 9950 8482 9975 9977
spec 9940 112 9941
subst 9949 9951 8483 9978 9979
refl 9868
law 9981
subst 9948 9866 8483 9980 9982
subst 9872 9873 9786 9946 9983
* 9729 128
+ 9869 9938
= 9985 9986
* 112 8721
* 17 9988
* 9989 8
* 9989 5
* 9989 1
+ 9991 9992
= 9990 9993
all 9994
spec 74 9722 2057
spec 9995 112 9996
spec 9987 127 9997
subst 9865 9868 9786 9984 9998
refl 9807
law 10000
subst 9864 9805 9786 9999 10001
subst 9811 9812 9787 9862 10002
* 9730 1
+ 9938 9196
= 10004 10005
+ 9989 5
* 10007 1
+ 9992 59
= 10008 10009
all 10010
spec 80 9722 2057
spec 10011 9159 10012
spec 10006 9726 10013
subst 9785 9807 9787 10003 10014
subst 9785 9787 8615 9804 10015
refl 9782
law 10017
subst 9784 9776 8615 10016 10018
+ 1 9779
= 9780 10020
= 9778 1
* 9574 112
+ 10023 9581
* 6337 127
+ 10025 9583
= 10026 1
+ 8479 9581
+ 8524 9583
= 10029 8558
refl 10028
law 10031
subst 10030 9581 8490 9614 10032
= 10026 9618
= 10025 1
* 1 9062
* 5710 127
* 5 10037
= 10038 59
= 10037 1
subst 10040 9056 8478 9061 9063
refl 10036
law 10042
subst 10039 9062 8478 10041 10043
spec 9611 112 9612
subst 10035 10036 8479 10044 10045
refl 10024
law 10047
subst 10034 10023 8479 10046 10048
subst 10027 10028 9757 10033 10049
* 6337 128
+ 10025 9609
= 10051 10052
* 17 7938
* 10054 8
* 10054 5
* 10054 1
+ 10056 10057
= 10055 10058
all 10059
spec 74 9574 2057
spec 10060 112 10061
spec 10053 127 10062
subst 10022 10024 9757 10050 10063
refl 9777
law 10065
subst 10021 9775 9757 10064 10066
subst 9781 9782 9758 10019 10067
* 9731 1
+ 9609 10004
= 10069 10070
+ 10054 5
* 10072 1
+ 10057 59
= 10073 10074
all 10075
spec 80 9574 2057
spec 10076 9723 10077
spec 10071 9726 10078
subst 9756 9777 9758 10068 10079
subst 9756 9758 8538 9774 10080
refl 9753
law 10082
subst 9755 9747 8538 10081 10083
+ 1 9750
= 9751 10085
= 9749 1
+ 9166 9580
+ 9169 5756
= 10089 1
+ 8476 9580
+ 8522 5756
= 10092 8551
refl 10091
law 10094
subst 10093 9580 8487 9620 10095
+ 1 5756
= 10089 10097
refl 10088
law 10099
subst 10098 9166 8476 9211 10100
subst 10090 10091 9736 10096 10101
* 5691 128
+ 9169 9207
= 10103 10104
* 5693 8
* 5693 5
+ 10107 5757
= 10106 10108
all 10109
spec 74 64 2057
spec 10110 112 10111
spec 10105 127 10112
subst 10087 10088 9736 10102 10113
refl 9748
law 10115
subst 10086 9746 9736 10114 10116
subst 9752 9753 9737 10084 10117
* 9732 1
+ 9207 10069
= 10119 10120
spec 9223 9724 9224
spec 10121 9726 10122
subst 9735 9748 9737 10118 10123
subst 9735 9737 8503 9745 10124
* 9725 463
* 9732 1724
= 10127 10119
+ 1 253
= 3483 10129
spec 15 127 2057
spec 10130 112 10131
refl 10126
law 10133
subst 10128 463 9726 10132 10134
* 1 1724
= 7802 10136
= 7801 1
* 9230 9633
* 9232 9230
= 10140 1
+ 9575 9723
+ 9577 1
+ 6337 1
+ 5691 10144
= 10143 10145
+ 9219 1
+ 5693 8
= 10147 10148
all 10149
spec 23 64 2057
spec 10150 9574 10151
spec 10146 9723 10152
* 6361 9633
+ 9634 10154
* 6363 9230
+ 9635 10156
= 10157 1
+ 9575 10154
+ 9577 10156
= 10160 10143
= 10156 1
+ 9159 9722
+ 9162 1
+ 1 9162
= 10164 10165
spec 15 9159 2057
spec 10166 9722 10167
* 6361 9017
+ 9019 10169
* 6363 6361
+ 9236 10171
= 10172 1
+ 9159 10169
+ 9162 10171
= 10175 10164
= 10171 1
* 5 9429
* 5 8511
* 17 10179
= 10180 1
* 64 8480
spec 9209 8480 9210
* 59 8480
* 69 8511
* 1 8511
= 10185 10186
refl 10184
law 10188
subst 10187 59 64 2291 10189
= 1 10185
spec 84 8480 9256
subst 10191 10184 10178 10192 10189
subst 10181 10184 10182 10190 10193
subst 10181 10182 9722 10183 10194
* 255 9017
* 5 10196
* 496 6361
* 17 10198
= 10199 70
= 10198 1
* 1 9387
* 5 9389
= 10203 59
refl 10202
law 10205
subst 10204 9387 8480 9392 10206
* 5701 253
spec 9446 253 9447
* 5675 253
* 5735 255
= 10211 5701
refl 10210
law 10213
subst 10212 5675 5701 9263 10214
= 1 10211
spec 5738 253 9457
subst 10216 10210 10196 10217 10214
subst 10201 10210 10208 10215 10218
subst 10201 10208 10202 10209 10219
subst 10201 10202 9429 10207 10220
refl 10197
law 10222
subst 10200 10196 9429 10221 10223
spec 6366 9017 6367
subst 10177 10197 10178 10224 10225
subst 10177 10178 9722 10195 10226
refl 10174
law 10228
subst 10176 10169 9722 10227 10229
+ 1 10171
= 10172 10231
refl 10170
law 10233
subst 10232 9019 9159 9269 10234
subst 10173 10174 10163 10230 10235
* 6363 8
+ 9236 6364
= 10237 10238
* 9848 8
* 9848 5
* 9848 1
+ 10241 10242
= 10240 10243
all 10244
spec 74 6361 2057
spec 10245 1 10246
spec 10239 9017 10247
subst 10162 10170 10163 10236 10248
subst 10162 10163 9723 10168 10249
refl 10159
law 10251
subst 10161 10154 9723 10250 10252
+ 1 10156
= 10157 10254
refl 10155
law 10256
subst 10255 9634 9575 9673 10257
subst 10158 10159 10142 10253 10258
spec 9281 9633 9287
subst 10141 10155 10142 10259 10260
subst 10141 10142 9725 10153 10261
* 9230 6660
* 9232 395
= 10264 9279
refl 10263
law 10266
subst 10265 6660 9633 9698 10267
* 1 395
= 7801 10269
refl 6661
law 10271
subst 10270 395 9230 9317 10272
subst 10138 10263 10139 10268 10273
subst 10138 10139 9725 10262 10274
refl 6662
law 10276
subst 10137 6661 9725 10275 10277
subst 7803 10126 9727 10135 10278
subst 7803 9727 8503 10125 10279
subst 7803 8503 7810 9720 10280
subst 7803 7810 6663 8474 10281
mp 6664 7800 10282
mp 6659 2057 10283
intro 10284
gen 10285
mp 5622 5623 10286
intro 10287
dne 10288
mp 6627 2057 10289
intro 10290
gen 10291
mp 5622 5623 10292
intro 10293
dne 10294
mp 6593 2057 10295
intro 10296
gen 10297
mp 5622 5623 10298
intro 10299
dne 10300
intro 10301
intro 10302
intro 10303
gen 10304
gen 10305
gen 10306
gen 10307
gen 10308
mp 1762 6568 10309
intro 10310
mp 1257 2057 2057
intro 10312
intro 10313
mp 1259 2057 10314
intro 10315
dne 10316
spec 1152 112 2057
mp 256 10318 2057
intro 10319
mp 1154 10317 10320
= 2297 112
= 5684 127
* 127 112
* 10324 496
= 10325 253
* 9596 358
= 10327 255
* 9387 319
= 10329 1
= 1 496
= 2437 1168
imp 10332 89
all 10333
imp 10334 89
+ 1173 319
= 17 10336
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10335 10341
imp 10342 89
imp 10343 89
imp 1164 10344
imp 10345 89
imp 10346 89
imp 273 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
= 2599 2323
imp 10356 89
all 10357
imp 10358 89
+ 2328 348
= 17 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
imp 10367 89
imp 2320 10368
imp 10369 89
imp 10370 89
imp 273 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
= 243 2323
imp 10380 89
all 10381
imp 10382 89
+ 2328 112
= 17 10384
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10383 10389
imp 10390 89
imp 10391 89
imp 2320 10392
imp 10393 89
imp 10394 89
imp 273 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
imp 10400 89
all 10401
imp 10402 89
= 496 1
imp 10403 10404
imp 10379 10405
= 243 2461
imp 10407 89
all 10408
imp 10409 89
+ 2466 112
= 17 10411
imp 10412 89
all 10413
imp 10414 89
imp 10415 89
imp 10410 10416
imp 10417 89
imp 10418 89
imp 2458 10419
imp 10420 89
imp 10421 89
imp 273 10422
imp 10423 89
imp 10424 89
all 10425
imp 10426 89
imp 10427 89
all 10428
imp 10429 89
imp 10430 104
imp 2672 10431
all 10432
spec 1483 348 2057
spec 10433 255 10434
spec 10406 17 10435
mp 10355 10436 2057
mp 1193 10437 2057
refl 255
law 10439
subst 10331 255 17 10438 10440
* 9017 319
= 10442 112
= 1 255
= 2299 1205
imp 10445 89
all 10446
imp 10447 89
+ 1210 358
= 17 10449
imp 10450 89
all 10451
imp 10452 89
imp 10453 89
imp 10448 10454
imp 10455 89
imp 10456 89
imp 1201 10457
imp 10458 89
imp 10459 89
imp 273 10460
imp 10461 89
imp 10462 89
all 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
= 243 1168
imp 10469 89
all 10470
imp 10471 89
+ 1173 112
= 17 10473
imp 10474 89
all 10475
imp 10476 89
imp 10477 89
imp 10472 10478
imp 10479 89
imp 10480 89
imp 1164 10481
imp 10482 89
imp 10483 89
imp 273 10484
imp 10485 89
imp 10486 89
all 10487
imp 10488 89
imp 10489 89
all 10490
imp 10491 89
= 255 1
imp 10492 10493
imp 10355 10494
imp 10403 104
imp 2510 10496
all 10497
spec 1483 319 2057
spec 10498 253 10499
spec 10495 5 10500
mp 10468 10501 2057
mp 1230 10502 2057
refl 253
law 10504
subst 10444 253 5 10503 10505
* 70 319
= 10507 112
= 1143 1555
imp 10509 89
all 10510
imp 10511 89
+ 1560 496
= 17 10513
imp 10514 89
all 10515
imp 10516 89
imp 10517 89
imp 10512 10518
imp 10519 89
imp 10520 89
imp 1552 10521
imp 10522 89
imp 10523 89
imp 273 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
imp 10529 89
all 10530
imp 10531 89
= 2299 1520
imp 10533 89
all 10534
imp 10535 89
+ 1525 358
= 17 10537
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
imp 10536 10542
imp 10543 89
imp 10544 89
imp 1517 10545
imp 10546 89
imp 10547 89
imp 273 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
imp 10553 89
all 10554
imp 10555 89
= 253 1
imp 7704 10557
imp 10556 10558
= 243 1205
imp 10560 89
all 10561
imp 10562 89
+ 1210 112
= 17 10564
imp 10565 89
all 10566
imp 10567 89
imp 10568 89
imp 10563 10569
imp 10570 89
imp 10571 89
imp 1201 10572
imp 10573 89
imp 10574 89
imp 273 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 104
imp 1230 10584
all 10585
spec 1483 496 2057
spec 10586 127 10587
spec 10559 1 10588
mp 10532 10589 2057
imp 847 313
all 10591
all 10592
* 242 5
s 10594
= 357 10595
imp 10596 89
all 10597
imp 10598 89
* 1 10595
+ 10600 127
= 17 10601
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
imp 10599 10606
imp 10607 89
imp 10608 89
imp 10593 10609
imp 10610 89
imp 10611 89
imp 273 10612
imp 10613 89
imp 10614 89
all 10615
imp 10616 89
imp 10617 89
all 10618
imp 10619 89
+ 319 496
= 1155 10621
+ 1 127
+ 1 358
= 10623 10624
= 127 358
imp 10625 10626
= 10129 13
= 253 5
imp 10628 10629
all 10630
spec 46 112 2057
spec 10631 496 10632
spec 10627 319 10633
+ 348 127
= 10635 1
+ 348 358
= 1 10637
refl 10621
law 10639
subst 10638 10621 348 2057 10640
subst 10636 348 10621 10641 2057
mp 10622 10634 10642
subst 10620 112 496 10643 2057
mp 2263 10590 10644
subst 2277 127 1 10645 2279
subst 10508 1 127 10646 2057
subst 10443 5 253 10506 10647
subst 10330 17 255 10441 10648
intro 10649
mp 1232 2057 2057
intro 10651
intro 10652
mp 1234 2057 10653
intro 10654
dne 10655
mp 1232 10650 10656
intro 10657
mp 421 2057 2057
intro 10659
intro 10660
mp 1234 2057 10661
intro 10662
dne 10663
mp 421 10658 10664
intro 10665
mp 1235 2057 2057
intro 10667
intro 10668
mp 1237 2057 10669
intro 10670
dne 10671
mp 1235 10666 10672
intro 10673
mp 1230 2057 2057
intro 10675
intro 10676
mp 1237 2057 10677
intro 10678
dne 10679
mp 1230 10674 10680
intro 10681
mp 1238 2057 2057
intro 10683
intro 10684
mp 1240 2057 10685
intro 10686
dne 10687
mp 1238 10682 10688
intro 10689
mp 1193 2057 2057
intro 10691
intro 10692
mp 1240 2057 10693
intro 10694
dne 10695
mp 1193 10690 10696
intro 10697
mp 1241 2057 2057
intro 10699
intro 10700
mp 1243 2057 10701
intro 10702
dne 10703
mp 1241 10698 10704
intro 10705
mp 1156 2057 2057
intro 10707
intro 10708
mp 1243 2057 10709
intro 10710
dne 10711
mp 1156 10706 10712
intro 10713
mp 1244 10714 2057
mp 10328 2057 10715
intro 10716
gen 10717
mp 1246 2057 10718
intro 10719
dne 10720
mp 10326 2057 10721
intro 10722
gen 10723
mp 1249 2057 10724
intro 10725
dne 10726
mp 10323 2057 10727
intro 10728
gen 10729
mp 1252 2057 10730
intro 10731
dne 10732
mp 10322 2057 10733
intro 10734
gen 10735
mp 1255 10321 10736
intro 10737
dne 10738
intro 10739
intro 10740
intro 10741
intro 10742
intro 10743
gen 10744
gen 10745
gen 10746
gen 10747
gen 10748
gen 10749
gen 10750
mp 1496 10311 10751
intro 10752
= 357 6477
imp 10754 89
all 10755
imp 10756 89
+ 6482 127
= 17 10758
imp 10759 89
all 10760
imp 10761 89
imp 10762 89
imp 10757 10763
imp 10764 89
imp 10765 89
imp 6475 10766
imp 10767 89
imp 10768 89
imp 273 10769
imp 10770 89
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 6502 104
imp 10777 10778
all 10779
all 10780
imp 1483 10781
all 10782
imp 1383 104
imp 1328 10784
all 10785
all 10786
ind 1483
spec 1385 5 2057
mp 1328 10789 2057
subst 4966 51 1 6463 10790
intro 10791
intro 10792
gen 10793
gen 10794
mp 10787 10788 10795
= 17 648
imp 10797 89
imp 421 10798
imp 10799 89
imp 10800 89
all 10801
= 169 359
imp 10803 89
all 10804
imp 10805 89
imp 10806 313
all 10807
all 10808
* 3476 5
s 10810
= 243 10811
imp 10812 89
all 10813
imp 10814 89
* 1 10811
+ 10816 112
= 17 10817
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 10815 10822
imp 10823 89
imp 10824 89
imp 10809 10825
imp 10826 89
imp 10827 89
imp 273 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
imp 10833 89
all 10834
imp 10835 89
= 5 899
imp 10837 89
imp 2214 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10836 10843
spec 1454 17 2057
spec 10844 5 10845
mp 10777 10846 2057
= 17 899
imp 10848 89
imp 2214 10849
imp 10850 89
imp 10851 89
all 10852
= 357 10811
imp 10854 89
all 10855
imp 10856 89
+ 10816 127
= 17 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10857 10863
imp 10864 89
imp 10865 89
imp 10809 10866
imp 10867 89
imp 10868 89
imp 273 10869
imp 10870 89
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
= 169 320
imp 10878 89
all 10879
imp 10880 89
imp 10881 313
all 10882
all 10883
* 3860 5
s 10885
= 243 10886
imp 10887 89
all 10888
imp 10889 89
* 1 10886
+ 10891 112
= 17 10892
imp 10893 89
all 10894
imp 10895 89
imp 10896 89
imp 10890 10897
imp 10898 89
imp 10899 89
imp 10884 10900
imp 10901 89
imp 10902 89
imp 273 10903
imp 10904 89
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
all 10909
imp 10910 89
= 5 6660
imp 10912 89
imp 2590 10913
imp 10914 89
imp 10915 89
all 10916
imp 10917 89
imp 10911 10918
spec 1454 112 2057
spec 10919 5 10920
mp 10877 10921 2057
= 7820 1
mp 10848 2057 2057
intro 10924
intro 10925
mp 10850 2057 10926
intro 10927
dne 10928
subst 2269 17 899 10929 2271
= 7820 6660
imp 2590 4966
imp 488 10932
imp 2776 104
imp 1824 10934
all 10935
spec 10936 5 2057
spec 10933 1 10937
= 112 896
imp 10939 89
imp 524 10940
mp 524 2057 2057
intro 10942
intro 10943
mp 10941 2057 10944
intro 10945
dne 10946
mp 524 10938 10947
mp 2214 2057 2057
intro 10949
intro 10950
mp 10850 2057 10951
intro 10952
dne 10953
mp 2214 10948 10954
refl 896
law 10956
subst 10931 5 1 10955 10957
subst 10923 899 17 10930 10958
mp 10939 2057 2057
intro 10960
intro 10961
mp 10941 2057 10962
intro 10963
dne 10964
subst 5683 896 17 10959 10965
mp 4211 2057 10966
intro 10967
gen 10968
mp 10853 10922 10969
intro 10970
dne 10971
mp 37 2057 10972
intro 10973
gen 10974
mp 10802 10847 10975
intro 10976
dne 10977
intro 10978
intro 10979
gen 10980
gen 10981
intro 10982
gen 10983
mp 10783 10796 10984
mp 1484 10753 10985
intro 10986
imp 10802 89
= 112 899
imp 10989 89
imp 2214 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
s 7820
= 7 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 5
= 112 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
imp 11009 89
all 11010
= 253 286
imp 11012 89
all 11013
imp 11014 89
imp 11015 89
imp 284 11016
imp 11017 89
imp 11018 89
all 11019
imp 11020 89
all 11021
spec 680 5 2057
spec 11022 1 11023
spec 678 112 11024
= 127 6660
imp 11026 89
imp 2590 11027
imp 11028 89
imp 11029 89
all 11030
imp 11031 89
spec 11030 1 2057
= 127 266
imp 11034 89
all 11035
imp 11036 89
imp 11037 89
imp 264 11038
imp 11039 89
= 255 286
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 284 11045
imp 11046 89
= 255 305
imp 11048 89
all 11049
imp 11050 89
imp 11051 89
imp 303 11052
imp 11053 89
imp 11047 11054
imp 390 11055
all 11056
all 11057
= 169 396
imp 11059 89
all 11060
imp 11061 89
+ 401 17
= 127 11063
imp 11064 89
all 11065
imp 11066 89
imp 11067 89
imp 11062 11068
imp 11069 89
imp 11070 89
imp 11058 11071
imp 11072 89
imp 11073 89
imp 11040 11074
imp 11075 89
imp 11076 89
all 11077
imp 11078 89
spec 2212 17 2057
s 7845
= 258 11081
imp 11082 89
all 11083
imp 11084 89
* 1 11081
+ 11086 51
= 112 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11085 11092
imp 11093 89
* 297 127
s 11095
= 296 11096
imp 11097 89
all 11098
imp 11099 89
* 1 11096
+ 11101 294
= 253 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11100 11107
imp 11108 89
imp 1072 11109
imp 1414 11110
all 11111
all 11112
imp 11113 11010
imp 11114 89
imp 11115 89
imp 11094 11116
imp 11117 89
spec 11077 5 2057
mp 11094 2057 2057
= 7 720
imp 11121 89
all 11122
imp 11123 89
* 1 720
+ 11125 5
= 255 11126
imp 11127 89
all 11128
imp 11129 89
imp 11130 89
imp 11124 11131
imp 11132 89
+ 10595 1
* 3135 253
s 11135
= 11134 11136
imp 11137 89
all 11138
imp 11139 89
* 1 11136
+ 11141 10594
= 255 11142
imp 11143 89
all 11144
imp 11145 89
imp 11146 89
imp 11140 11147
imp 11148 89
imp 11133 11149
imp 4006 11150
* 297 255
s 11152
= 296 11153
imp 11154 89
all 11155
imp 11156 89
* 1 11153
+ 11158 294
= 496 11159
imp 11160 89
all 11161
imp 11162 89
imp 11163 89
imp 11157 11164
imp 11165 89
imp 862 11166
imp 10881 11167
all 11168
spec 11169 5 2057
spec 11151 1 11170
= 2306 497
imp 11172 89
all 11173
imp 11174 89
= 2444 5
imp 11176 89
all 11177
imp 11178 89
imp 11179 2061
imp 3973 11180
imp 108 4219
imp 2069 11182
all 11183
spec 125 6 2057
spec 11184 255 11185
spec 11181 394 11186
mp 1414 11187 2057
spec 102 255 2057
mp 11175 11188 11189
mp 6472 11171 11190
mp 1072 11191 2057
intro 11192
intro 11193
gen 11194
gen 11195
mp 11113 2057 11196
mp 11009 11197 2057
intro 11198
mp 11115 11120 11199
intro 11200
mp 11118 11119 11201
intro 11202
mp 11079 11080 11203
intro 11204
mp 2214 2057 11205
+ 1419 1
* 1681 17
s 11208
= 11207 11209
imp 11210 89
all 11211
imp 11212 89
* 1 11209
+ 11214 1418
= 112 11215
imp 11216 89
all 11217
imp 11218 89
imp 11219 89
imp 11213 11220
imp 11221 89
= 357 11209
imp 11223 89
all 11224
imp 11225 89
+ 11214 127
= 112 11227
imp 11228 89
all 11229
imp 11230 89
imp 11231 89
imp 11226 11232
imp 11233 89
* 3476 112
s 11235
= 318 11236
imp 11237 89
all 11238
imp 11239 89
* 1 11236
+ 11241 253
= 127 11242
imp 11243 89
all 11244
imp 11245 89
imp 11246 89
imp 11240 11247
imp 11248 89
= 7 11236
imp 11250 89
all 11251
imp 11252 89
+ 11241 5
= 127 11254
imp 11255 89
all 11256
imp 11257 89
imp 11258 89
imp 11253 11259
imp 11260 89
imp 11261 5683
imp 11249 11262
* 3860 127
s 11264
= 169 11265
imp 11266 89
all 11267
imp 11268 89
* 1 11265
+ 11270 17
= 253 11271
imp 11272 89
all 11273
imp 11274 89
imp 11275 89
imp 11269 11276
imp 11277 89
= 7 11265
imp 11279 89
all 11280
imp 11281 89
+ 11270 5
= 253 11283
imp 11284 89
all 11285
imp 11286 89
imp 11287 89
imp 11282 11288
imp 11289 89
imp 11290 104
imp 11278 11291
all 11292
= 169 720
imp 11294 89
all 11295
imp 11296 89
+ 11125 17
= 255 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11297 11303
imp 11304 89
imp 11133 104
imp 11305 11306
all 11307
all 11308
= 496 798
imp 11310 89
all 11311
imp 11312 89
imp 11313 89
imp 796 11314
imp 11315 89
= 496 945
imp 11317 89
all 11318
imp 11319 89
imp 11320 89
imp 944 11321
imp 11322 89
imp 11323 104
imp 11316 11324
all 11325
all 11326
all 11327
spec 958 17 2057
spec 11328 5 11329
spec 11309 356 11330
spec 11293 112 11331
spec 11263 899 11332
mp 11234 11333 2057
= 318 317
imp 11335 89
all 11336
imp 11337 89
= 2405 394
imp 11339 89
all 11340
imp 11341 89
s 7823
= 7 11343
imp 11344 89
all 11345
imp 11346 89
* 1 11343
+ 11348 5
= 127 11349
imp 11350 89
all 11351
imp 11352 89
imp 11353 89
imp 11347 11354
imp 11355 89
+ 396 1
= 11357 11236
imp 11358 89
all 11359
imp 11360 89
+ 11241 395
= 127 11362
imp 11363 89
all 11364
imp 11365 89
imp 11366 89
imp 11361 11367
imp 11368 89
imp 11356 11369
imp 11342 11370
imp 6472 11110
all 11372
spec 11373 127 2057
spec 11371 1 11374
spec 92 356 2057
mp 11338 11375 11376
mp 11009 11377 2057
mp 11222 11334 11378
mp 10989 11206 11379
intro 11380
mp 10992 11033 11381
intro 11382
mp 11032 2057 11383
intro 11384
gen 11385
mp 11011 11025 11386
intro 11387
dne 11388
intro 11389
mp 1398 2057 2057
intro 11391
intro 11392
mp 1400 2057 11393
intro 11394
dne 11395
mp 1398 11390 11396
intro 11397
mp 1104 2057 2057
intro 11399
intro 11400
mp 1400 2057 11401
intro 11402
dne 11403
mp 1104 11398 11404
intro 11405
mp 1401 2057 2057
intro 11407
intro 11408
mp 1403 2057 11409
intro 11410
dne 11411
mp 1401 11406 11412
intro 11413
mp 273 2057 2057
intro 11415
intro 11416
mp 1403 2057 11417
intro 11418
dne 11419
mp 273 11414 11420
intro 11421
mp 1404 11422 2057
mp 10995 2057 11423
intro 11424
gen 11425
mp 1406 2057 11426
intro 11427
dne 11428
mp 10988 2057 11429
intro 11430
gen 11431
mp 1409 2057 11432
intro 11433
dne 11434
intro 11435
gen 11436
gen 11437
mp 1455 10987 11438
intro 11439
= 5 51
= 17 51
= 357 11081
imp 11443 89
all 11444
imp 11445 89
+ 11086 127
= 112 11447
imp 11448 89
all 11449
imp 11450 89
imp 11451 89
imp 11446 11452
imp 11453 89
= 7 11081
imp 11455 89
all 11456
imp 11457 89
+ 11086 5
= 112 11459
imp 11460 89
all 11461
imp 11462 89
imp 11463 89
imp 11458 11464
imp 11465 89
imp 11466 2275
imp 11454 11467
s 7848
= 169 11469
imp 11470 89
all 11471
imp 11472 89
* 1 11469
+ 11474 17
= 127 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11473 11480
imp 11481 89
= 7 11469
imp 11483 89
all 11484
imp 11485 89
+ 11474 5
= 127 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11486 11492
imp 11493 89
imp 11494 104
imp 11482 11495
all 11496
= 255 798
imp 11498 89
all 11499
imp 11500 89
imp 11501 89
imp 796 11502
imp 11503 89
= 255 945
imp 11505 89
all 11506
imp 11507 89
imp 11508 89
imp 944 11509
imp 11510 89
imp 11511 104
imp 11504 11512
all 11513
all 11514
all 11515
spec 958 5 2057
spec 11516 1 11517
spec 956 0 11518
spec 11497 17 11519
spec 11468 51 11520
mp 1371 11521 2057
mp 273 11522 2057
intro 11523
mp 1371 2057 2057
intro 11525
intro 11526
mp 1373 2057 11527
intro 11528
dne 11529
mp 1371 11524 11530
intro 11531
mp 564 2057 2057
intro 11533
intro 11534
mp 1373 2057 11535
intro 11536
dne 11537
mp 564 11532 11538
intro 11539
mp 1374 2057 2057
intro 11541
intro 11542
mp 1376 2057 11543
intro 11544
dne 11545
mp 1374 11540 11546
intro 11547
mp 1376 2057 11417
intro 11549
dne 11550
mp 273 11548 11551
intro 11552
mp 1377 11553 2057
mp 11442 2057 11554
intro 11555
gen 11556
mp 1379 2057 11557
intro 11558
dne 11559
mp 11441 2057 11560
intro 11561
gen 11562
mp 1382 2057 11563
intro 11564
dne 11565
intro 11566
gen 11567
mp 1386 11440 11568
intro 11569
imp 561 1277
= 2 17
imp 11572 89
all 11573
imp 11574 89
= 1279 253
imp 488 1337
imp 11577 89
imp 11578 89
imp 11576 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 11584 89
all 11585
imp 11586 89
imp 11587 89
all 11588
imp 11589 89
imp 11590 89
all 11591
imp 11592 89
imp 11575 11593
imp 11594 89
imp 11571 11595
imp 11596 89
* 55 51
= 11598 1
+ 0 5
= 11600 5
+ 0 17
= 11602 17
= 11598 5
= 243 0
imp 11605 89
all 11606
imp 11607 89
imp 11608 1277
= 2 112
imp 11610 89
all 11611
imp 11612 89
= 1279 255
imp 347 1337
imp 11615 89
imp 11616 89
imp 11614 11617
imp 11618 89
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
all 11623
imp 11624 89
imp 11625 89
all 11626
imp 11627 89
imp 11628 89
all 11629
imp 11630 89
imp 11613 11631
imp 11632 89
imp 11609 11633
imp 11634 89
imp 11604 11635
imp 1444 11636
imp 576 11637
imp 1479 11638
imp 11603 11639
= 1279 112
= 357 0
imp 11642 89
all 11643
imp 11644 89
imp 11645 1277
= 2 127
imp 11647 89
all 11648
imp 11649 89
= 1279 496
imp 1800 1337
imp 11652 89
imp 11653 89
imp 11651 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
imp 11662 89
all 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11650 11668
imp 11669 89
imp 11646 11670
imp 11671 89
imp 1330 11672
imp 421 11673
imp 1328 11674
imp 5373 11675
imp 11641 11676
all 11677
+ 0 127
= 11679 127
= 318 0
imp 11681 89
all 11682
imp 11683 89
imp 11684 1277
= 1279 358
imp 1545 1337
imp 11687 89
imp 11688 89
imp 11686 11689
imp 11690 89
imp 11691 89
all 11692
imp 11693 89
imp 11694 89
all 11695
imp 11696 89
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
all 11701
imp 11702 89
imp 2230 11703
imp 11704 89
imp 11685 11705
imp 11706 89
imp 1330 11707
imp 2214 11708
imp 1328 11709
imp 1304 11710
imp 11680 11711
all 11712
all 11713
= 2405 0
imp 11715 89
all 11716
imp 11717 89
imp 11718 1277
= 2 255
imp 11720 89
all 11721
imp 11722 89
= 1279 319
imp 2728 1337
imp 11725 89
imp 11726 89
imp 11724 11727
imp 11728 89
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
all 11733
imp 11734 89
imp 11735 89
all 11736
imp 11737 89
imp 11738 89
all 11739
imp 11740 89
imp 11723 11741
imp 11742 89
imp 11719 11743
imp 11744 89
imp 1330 11745
imp 421 11746
imp 1328 11747
imp 488 11748
imp 11576 11749
all 11750
all 11751
all 11752
= 1143 0
imp 11754 89
all 11755
imp 11756 89
imp 11757 1148
= 2 496
imp 11759 89
all 11760
imp 11761 89
= 1279 348
imp 1328 1236
imp 11764 89
imp 11765 89
imp 1193 11766
imp 11767 89
imp 11768 89
imp 11763 11769
imp 11770 89
imp 11771 89
all 11772
imp 11773 89
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
all 11781
imp 11782 89
imp 11762 11783
imp 11784 89
imp 11758 11785
imp 11786 89
imp 423 11787
imp 421 11788
imp 1328 11789
imp 347 11790
imp 11614 11791
all 11792
all 11793
all 11794
all 11795
spec 5588 0 5589
spec 11796 51 11797
spec 11753 5 11798
spec 11714 1 11799
spec 11678 51 11800
spec 11640 1 11801
spec 3 5 2057
mp 11601 11802 11803
mp 1097 11804 2057
mp 576 11805 2057
mp 1097 11806 2057
* 259 51
= 11808 1
= 11808 52
refl 11598
law 11811
subst 11810 55 1 9687 11812
subst 11809 52 1 5605 11813
mp 11599 11807 11814
mp 11597 2057 11815
intro 11816
gen 11817
mp 1140 5301 11818
intro 11819
dne 11820
gen 11821
mp 1359 11570 11822
intro 11823
spec 181 255 2057
= 2306 5
imp 11826 89
all 11827
imp 11828 89
= 2299 5
imp 11830 89
all 11831
imp 11832 89
imp 11829 11833
imp 2303 11834
= 2437 17
imp 11836 89
all 11837
imp 11838 89
= 2437 5
imp 11840 89
all 11841
imp 11842 89
imp 108 11843
imp 11839 11844
all 11845
spec 125 394 2057
spec 11846 253 11847
spec 11835 255 11848
mp 1147 11849 2057
mp 1154 11850 10320
mp 5508 11825 11851
intro 11852
dne 11853
intro 11854
mp 1149 2057 11855
imp 2776 4327
imp 11857 89
imp 11858 89
imp 2752 11859
imp 11860 89
imp 11861 89
imp 2728 11862
imp 11863 89
imp 11864 89
imp 2704 11865
imp 11866 89
imp 11867 89
all 11868
imp 11869 89
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
all 11874
imp 11875 89
spec 1254 112 2057
imp 2592 89
imp 2590 11878
imp 11879 89
imp 11880 89
imp 1580 11881
imp 11882 89
imp 11883 89
imp 2566 11884
imp 11885 89
imp 11886 89
imp 2542 11887
imp 11888 89
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
all 11893
imp 11894 89
spec 11874 17 2057
imp 2431 89
imp 2214 11897
imp 11898 89
imp 11899 89
imp 347 11900
imp 11901 89
imp 11902 89
imp 2429 11903
imp 11904 89
imp 11905 89
imp 2404 11906
imp 11907 89
imp 11908 89
all 11909
imp 11910 89
spec 11893 5 2057
spec 11909 1 2057
mp 256 2057 2057
mp 347 2057 2057
mp 386 2057 2057
mp 423 10659 2057
intro 11917
mp 426 11916 11918
intro 11919
mp 429 11915 11920
intro 11921
mp 432 11914 11922
intro 11923
mp 435 11913 11924
intro 11925
mp 11911 11912 11926
intro 11927
mp 11895 11896 11928
intro 11929
mp 11876 11877 11930
intro 11931
intro 11932
mp 1257 11856 11933
intro 11934
intro 11935
intro 11936
intro 11937
intro 11938
intro 11939
gen 11940
gen 11941
gen 11942
gen 11943
gen 11944
gen 11945
gen 11946
mp 1272 11824 11947
intro 11948
imp 1410 89
all 11950
imp 11951 89
imp 1141 11952
all 11953
imp 1383 89
all 11955
imp 11956 89
ind 1141
spec 11955 51 2057
mp 576 11959 2057
intro 11960
mp 11957 11958 11961
imp 6502 89
all 11963
imp 11964 89
spec 11963 58 2057
* 317 112
s 11967
+ 11968 1
= 11969 6477
imp 11970 89
all 11971
imp 11972 89
+ 6482 11967
= 17 11974
imp 11975 89
all 11976
imp 11977 89
imp 11978 89
imp 11973 11979
imp 11980 89
imp 11981 89
imp 6475 11982
imp 11983 89
imp 11984 89
imp 273 11985
imp 11986 89
imp 11987 89
all 11988
imp 11989 89
imp 11990 89
all 11991
imp 11992 89
imp 1444 11993
spec 1137 5 2057
spec 11994 1 11995
mp 1097 11996 2057
mp 1135 11966 11997
intro 11998
mp 11965 2057 11999
intro 12000
gen 12001
mp 1140 2057 12002
intro 12003
dne 12004
intro 12005
gen 12006
mp 11954 11962 12007
mp 1142 11949 12008
intro 12009
* 317 127
s 12011
+ 12012 1
= 12013 6477
imp 12014 89
all 12015
imp 12016 89
+ 6482 12011
= 17 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 12017 12023
imp 12024 89
imp 12025 89
imp 6475 12026
imp 12027 89
imp 12028 89
imp 273 12029
imp 12030 89
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
all 12035
imp 12036 89
* 394 253
s 12038
+ 12039 1
= 12040 10811
imp 12041 89
all 12042
imp 12043 89
+ 10816 12038
= 17 12045
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 12044 12050
imp 12051 89
imp 12052 89
imp 10809 12053
imp 12054 89
imp 12055 89
imp 273 12056
imp 12057 89
imp 12058 89
all 12059
imp 12060 89
imp 12061 89
all 12062
imp 12063 89
= 7 717
imp 12065 89
all 12066
imp 12067 89
* 1 717
+ 12069 5
= 255 12070
imp 12071 89
all 12072
imp 12073 89
imp 12074 89
imp 12068 12075
imp 12076 89
imp 12077 293
imp 10806 12078
all 12079
all 12080
imp 12081 89
imp 12052 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 862 293
imp 10881 12090
all 12091
all 12092
imp 12093 89
imp 10899 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
all 12100
imp 12101 89
* 242 17
= 319 1018
imp 12104 89
all 12105
imp 12106 89
imp 12107 89
imp 1016 12108
imp 12109 89
imp 12110 293
imp 1010 12111
all 12112
all 12113
imp 12114 89
imp 1006 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
all 12121
imp 12122 89
all 12123
all 12124
spec 1041 5 2057
spec 12125 1 12126
spec 1039 242 12127
spec 12102 12103 12128
* 497 255
s 12130
+ 12131 1
= 12132 10886
imp 12133 89
all 12134
imp 12135 89
+ 10891 12130
= 17 12137
imp 12138 89
all 12139
imp 12140 89
imp 12141 89
imp 12136 12142
imp 12143 89
imp 12144 89
imp 10884 12145
imp 12146 89
imp 12147 89
imp 273 12148
imp 12149 89
imp 12150 89
all 12151
imp 12152 89
imp 12153 89
all 12154
imp 12155 89
* 359 496
s 12157
+ 12158 1
= 12159 4116
imp 12160 89
all 12161
imp 12162 89
+ 4121 12157
= 17 12164
imp 12165 89
all 12166
imp 12167 89
imp 12168 89
imp 12163 12169
imp 12170 89
imp 12171 89
imp 4114 12172
imp 12173 89
imp 12174 89
imp 273 12175
imp 12176 89
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
all 12181
imp 12182 89
= 112 266
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 264 12188
imp 12189 89
= 253 305
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 303 12195
imp 12196 89
imp 11018 12197
imp 10881 12198
all 12199
all 12200
= 112 12137
imp 12202 89
all 12203
imp 12204 89
imp 12205 89
imp 12136 12206
imp 12207 89
imp 12208 89
imp 12201 12209
imp 12210 89
imp 12211 89
imp 12190 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
spec 12181 5 2057
spec 12215 1 2057
= 258 11469
imp 12220 89
all 12221
imp 12222 89
+ 11474 51
= 127 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
= 577 394
imp 12232 89
all 12233
imp 12234 89
= 577 497
imp 12236 89
all 12237
imp 12238 89
* 51 127
s 12240
= 7 12241
imp 12242 89
all 12243
imp 12244 89
* 1 12241
+ 12246 5
= 253 12247
imp 12248 89
all 12249
imp 12250 89
imp 12251 89
imp 12245 12252
imp 12253 89
imp 12254 11466
imp 12239 12255
spec 12080 0 2057
spec 12256 51 12257
spec 581 253 2057
mp 12235 12258 12259
mp 12231 12260 2057
mp 273 2057 12261
= 5 496
imp 12263 89
* 297 253
s 12265
= 296 12266
imp 12267 89
all 12268
imp 12269 89
* 1 12266
+ 12271 294
= 255 12272
imp 12273 89
all 12274
imp 12275 89
imp 12276 89
imp 12270 12277
imp 12278 89
= 4097 359
imp 12280 89
all 12281
imp 12282 89
= 3136 320
imp 12284 89
all 12285
imp 12286 89
* 3135 255
s 12288
= 7 12289
imp 12290 89
all 12291
imp 12292 89
* 1 12289
+ 12294 5
= 496 12295
imp 12296 89
all 12297
imp 12298 89
imp 12299 89
imp 12293 12300
imp 12301 89
* 3135 127
s 12303
= 7 12304
imp 12305 89
all 12306
imp 12307 89
* 1 12304
+ 12309 5
= 253 12310
imp 12311 89
all 12312
imp 12313 89
imp 12314 89
imp 12308 12315
imp 12316 89
imp 12302 12317
imp 12287 12318
imp 1025 12077
imp 4111 12320
all 12321
spec 12322 6 2057
spec 12319 58 12323
= 3136 6
imp 12325 89
all 12326
imp 12327 89
imp 2061 12328
spec 175 6 2057
spec 12329 496 12330
mp 390 12331 2057
mp 12283 12324 12332
= 243 319
imp 12334 89
all 12335
imp 12336 89
* 242 255
s 12338
= 7 12339
imp 12340 89
all 12341
imp 12342 89
* 1 12339
+ 12344 5
= 496 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
imp 12343 12350
imp 12351 89
= 11134 12289
imp 12353 89
all 12354
imp 12355 89
+ 12294 10594
= 496 12357
imp 12358 89
all 12359
imp 12360 89
imp 12361 89
imp 12356 12362
imp 12363 89
imp 12352 12364
imp 12337 12365
* 297 496
s 12367
= 296 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 294
= 358 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
imp 1025 12381
imp 352 12382
all 12383
spec 12384 5 2057
spec 12366 1 12385
mp 390 12386 2057
all 12322
imp 1921 1058
all 12389
all 12390
= 243 320
imp 12392 89
all 12393
imp 12394 89
imp 952 12352
imp 12395 12396
imp 12391 12397
* 168 319
s 12399
= 7 12400
imp 12401 89
all 12402
imp 12403 89
* 1 12400
+ 12405 5
= 348 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
imp 12404 12411
imp 12412 89
imp 12413 1025
imp 1625 12414
all 12415
all 12416
imp 12077 1025
imp 4111 12418
imp 12417 12419
all 12420
* 168 348
s 12422
= 7 12423
imp 12424 89
all 12425
imp 12426 89
* 1 12423
+ 12428 5
= 274 12429
imp 12430 89
all 12431
imp 12432 89
imp 12433 89
imp 12427 12434
imp 12435 89
imp 12436 1057
imp 847 12437
all 12438
all 12439
imp 862 1057
imp 1065 12441
imp 12440 12442
all 12443
all 12444
* 168 274
s 12446
= 7 12447
imp 12448 89
all 12449
imp 12450 89
* 1 12447
+ 12452 5
= 1202 12453
imp 12454 89
all 12455
imp 12456 89
imp 12457 89
imp 12451 12458
imp 12459 89
= 348 855
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 853 12465
imp 12466 89
imp 12460 12467
imp 847 12468
all 12469
all 12470
= 358 971
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 969 12476
imp 12477 89
imp 12478 12413
imp 1065 12479
imp 12471 12480
all 12481
all 12482
all 12483
* 168 1202
s 12485
= 7 12486
imp 12487 89
all 12488
imp 12489 89
* 1 12486
+ 12491 5
= 1165 12492
imp 12493 89
all 12494
imp 12495 89
imp 12496 89
imp 12490 12497
imp 12498 89
imp 12499 862
imp 847 12500
all 12501
all 12502
imp 1072 12436
imp 1065 12504
imp 12503 12505
all 12506
all 12507
all 12508
all 12509
= 1194 1050
imp 12511 89
all 12512
imp 12513 89
imp 12514 89
imp 1048 12515
imp 12516 89
imp 12517 862
imp 847 12518
all 12519
all 12520
= 1202 855
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 853 12526
imp 12527 89
imp 1072 12528
imp 1065 12529
imp 12521 12530
all 12531
all 12532
all 12533
all 12534
all 12535
spec 1081 253 2057
spec 12536 127 12537
spec 12510 112 12538
spec 12484 17 12539
spec 12445 497 12540
spec 12421 5 12541
spec 12398 1 12542
mp 12388 12543 2057
mp 10806 12544 2057
mp 293 12545 2057
mp 12077 12387 12546
mp 12279 12333 12547
intro 12548
= 25 358
imp 12550 89
all 12551
imp 12552 89
imp 4966 89
imp 12554 2061
imp 121 12555
spec 210 5 2057
spec 12556 496 12557
= 243 6
imp 12559 89
all 12560
imp 12561 89
imp 12562 121
spec 613 5 2057
spec 12563 496 12564
mp 10806 12565 2057
mp 12553 12558 12566
mp 12264 12567 2057
mp 390 12549 12568
mp 312 2057 12569
intro 12570
* 6 17
s 12572
+ 12573 1
s 6
* 12575 127
s 12576
= 12574 12577
imp 12578 89
all 12579
imp 12580 89
* 1 12577
+ 12582 12572
= 253 12583
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 12581 12588
imp 12589 89
subst 4856 5 496 2057 5118
+ 322 1
* 1925 127
s 12593
= 12592 12594
imp 12595 89
all 12596
imp 12597 89
* 1 12594
+ 12599 321
= 253 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
= 7 6666
imp 12608 89
all 12609
imp 12610 89
* 1 6666
+ 12612 5
= 127 12613
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 12611 12618
imp 12619 89
= 1143 6666
imp 12621 89
all 12622
imp 12623 89
+ 12612 496
= 127 12625
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
imp 12624 12630
imp 12631 89
= 2299 6693
imp 12633 89
all 12634
imp 12635 89
* 1 6693
+ 12637 358
= 253 12638
imp 12639 89
all 12640
imp 12641 89
imp 12642 89
imp 12636 12643
imp 12644 89
= 7 6693
imp 12646 89
all 12647
imp 12648 89
+ 12637 5
= 253 12650
imp 12651 89
all 12652
imp 12653 89
imp 12654 89
imp 12649 12655
imp 12656 89
imp 12657 10404
imp 12645 12658
= 169 6720
imp 12660 89
all 12661
imp 12662 89
* 1 6720
+ 12664 17
= 255 12665
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
imp 12663 12670
imp 12671 89
= 7 6720
imp 12673 89
all 12674
imp 12675 89
+ 12664 5
= 255 12677
imp 12678 89
all 12679
imp 12680 89
imp 12681 89
imp 12676 12682
imp 12683 89
imp 12684 104
imp 12672 12685
all 12686
= 169 12339
imp 12688 89
all 12689
imp 12690 89
+ 12344 17
= 496 12692
imp 12693 89
all 12694
imp 12695 89
imp 12696 89
imp 12691 12697
imp 12698 89
imp 12352 104
imp 12699 12700
all 12701
all 12702
= 358 798
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
imp 796 12708
imp 12709 89
= 358 945
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 944 12715
imp 12716 89
imp 12717 104
imp 12710 12718
all 12719
all 12720
all 12721
spec 958 112 2057
spec 12722 17 12723
spec 12703 496 12724
spec 12687 255 12725
spec 12659 1 12726
* 359 253
s 12728
= 1143 12729
imp 12730 89
all 12731
imp 12732 89
* 1 12729
+ 12734 496
= 255 12735
imp 12736 89
all 12737
imp 12738 89
imp 12739 89
imp 12733 12740
imp 12741 89
= 2299 359
imp 12743 89
all 12744
imp 12745 89
= 2437 320
imp 12747 89
all 12748
imp 12749 89
* 320 255
s 12751
= 7 12752
imp 12753 89
all 12754
imp 12755 89
* 1 12752
+ 12757 5
= 496 12758
imp 12759 89
all 12760
imp 12761 89
imp 12762 89
imp 12756 12763
imp 12764 89
imp 12765 12657
imp 12750 12766
spec 12322 496 2057
spec 12767 255 12768
spec 92 497 2057
mp 12746 12769 12770
mp 12742 12771 2057
mp 12632 12727 12772
= 169 761
imp 12774 89
all 12775
imp 12776 89
* 1 761
+ 12778 17
= 253 12779
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 12777 12784
imp 12785 89
subst 12786 5 496 2057 2057
mp 12620 12773 12787
subst 12607 255 1 12788 2057
subst 12590 496 5 12591 12789
mp 312 2057 12790
intro 12791
mp 12264 12571 12792
intro 12793
dne 12794
intro 12795
intro 12796
gen 12797
gen 12798
mp 10809 2057 12799
mp 12052 12800 2057
intro 12801
mp 12055 12262 12802
intro 12803
mp 12058 12219 12804
intro 12805
mp 12217 12218 12806
intro 12807
intro 12808
mp 12081 2057 2057
intro 12810
intro 12811
mp 12083 2057 12812
intro 12813
dne 12814
mp 12081 12809 12815
intro 12816
mp 12052 2057 2057
intro 12818
intro 12819
mp 12083 2057 12820
intro 12821
dne 12822
mp 12052 12817 12823
intro 12824
mp 12084 12825 2057
mp 12183 2057 12826
intro 12827
gen 12828
mp 12086 2057 12829
intro 12830
dne 12831
mp 12156 2057 12832
intro 12833
gen 12834
mp 12089 12129 12835
intro 12836
dne 12837
intro 12838
mp 1006 2057 2057
intro 12840
intro 12841
mp 1087 2057 12842
intro 12843
dne 12844
mp 1006 12839 12845
intro 12846
mp 1085 2057 2057
intro 12848
intro 12849
mp 1087 2057 12850
intro 12851
dne 12852
mp 1085 12847 12853
intro 12854
mp 1088 2057 2057
intro 12856
intro 12857
mp 1090 2057 12858
intro 12859
dne 12860
mp 1088 12855 12861
intro 12862
mp 1090 2057 11417
intro 12864
dne 12865
mp 273 12863 12866
intro 12867
mp 1091 12868 2057
mp 12064 2057 12869
intro 12870
gen 12871
mp 1093 2057 12872
intro 12873
dne 12874
mp 12037 2057 12875
intro 12876
gen 12877
mp 1096 2057 12878
intro 12879
dne 12880
intro 12881
gen 12882
gen 12883
mp 1138 12010 12884
intro 12885
* 242 496
s 12887
= 7 12888
imp 12889 89
all 12890
imp 12891 89
* 1 12888
+ 12893 5
= 358 12894
imp 12895 89
all 12896
imp 12897 89
imp 12898 89
imp 12892 12899
imp 12900 89
imp 12901 89
all 12902
imp 1057 89
all 12904
imp 12905 89
= 348 286
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 284 12911
imp 12912 89
imp 12913 89
all 12914
imp 12915 89
all 12916
spec 680 255 2057
spec 12917 253 12918
spec 12906 5 12919
= 169 12888
imp 12921 89
all 12922
imp 12923 89
+ 12893 17
= 358 12925
imp 12926 89
all 12927
imp 12928 89
imp 12929 89
imp 12924 12930
imp 12931 89
* 356 358
s 12933
= 7 12934
imp 12935 89
all 12936
imp 12937 89
* 1 12934
+ 12939 5
= 319 12940
imp 12941 89
all 12942
imp 12943 89
imp 12944 89
imp 12938 12945
imp 12946 89
* 356 255
s 12948
= 169 12949
imp 12950 89
all 12951
imp 12952 89
* 1 12949
+ 12954 17
= 496 12955
imp 12956 89
all 12957
imp 12958 89
imp 12959 89
imp 12953 12960
imp 12961 89
= 7 12949
imp 12963 89
all 12964
imp 12965 89
+ 12954 5
= 496 12967
imp 12968 89
all 12969
imp 12970 89
imp 12971 89
imp 12966 12972
imp 12973 89
imp 12974 104
imp 12962 12975
* 317 496
s 12977
= 169 12978
imp 12979 89
all 12980
imp 12981 89
* 1 12978
+ 12983 17
= 358 12984
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 12982 12989
imp 12990 89
= 7 12978
imp 12992 89
all 12993
imp 12994 89
+ 12983 5
= 358 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
imp 13003 104
imp 12991 13004
all 13005
* 242 358
s 13007
= 169 13008
imp 13009 89
all 13010
imp 13011 89
* 1 13008
+ 13013 17
= 319 13014
imp 13015 89
all 13016
imp 13017 89
imp 13018 89
imp 13012 13019
imp 13020 89
= 7 13008
imp 13022 89
all 13023
imp 13024 89
+ 13013 5
= 319 13026
imp 13027 89
all 13028
imp 13029 89
imp 13030 89
imp 13025 13031
imp 13032 89
imp 13033 104
imp 13021 13034
all 13035
all 13036
= 348 798
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 796 13042
imp 13043 89
= 348 945
imp 13045 89
all 13046
imp 13047 89
imp 13048 89
imp 944 13049
imp 13050 89
imp 13051 104
imp 13044 13052
all 13053
all 13054
all 13055
spec 958 253 2057
spec 13056 127 13057
spec 13037 17 13058
spec 13006 1 13059
spec 12976 5 13060
imp 12947 12974
imp 1619 13062
imp 1010 12414
all 13064
spec 13065 17 2057
spec 13063 1 13066
mp 1915 13067 2057
mp 12901 13068 2057
mp 11133 13061 13069
mp 11305 13070 2057
subst 12947 1 5 13071 2057
mp 12932 2057 13072
intro 13073
gen 13074
mp 12903 12920 13075
intro 13076
dne 13077
intro 13078
intro 13079
intro 13080
gen 13081
gen 13082
gen 13083
gen 13084
gen 13085
gen 13086
gen 13087
mp 1082 12886 13088
intro 13089
imp 708 629
imp 590 13091
all 13092
+ 253 17
+ 13094 1
= 13095 5
imp 13096 89
all 13097
imp 13098 89
imp 13099 89
imp 13093 13100
imp 13101 89
imp 13102 89
imp 590 13103
imp 13104 89
imp 13105 89
all 13106
+ 1775 1
= 13108 5
imp 13109 89
all 13110
imp 13111 89
imp 13112 89
imp 632 13113
imp 13114 89
imp 13115 89
imp 590 13116
imp 13117 89
imp 13118 89
all 13119
imp 13120 89
spec 642 113 2057
spec 13121 5 13122
imp 1057 293
imp 1414 13124
all 13125
all 13126
imp 13127 89
imp 1467 13128
imp 13129 89
imp 13130 89
all 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 1025 978
imp 1010 13137
all 13138
all 13139
imp 13140 89
all 13141
= 3483 5
imp 13143 89
all 13144
imp 13145 89
imp 4232 629
imp 590 13147
all 13148
= 1150 5
imp 13150 89
all 13151
imp 13152 89
imp 1057 978
imp 1414 13154
all 13155
all 13156
imp 13157 89
all 13158
imp 13159 89
imp 13153 13160
imp 13149 13161
imp 590 13162
imp 12413 978
imp 847 13164
all 13165
all 13166
imp 13167 89
all 13168
imp 13169 89
imp 11829 13170
imp 632 13171
imp 590 13172
all 13173
= 274 855
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 853 13179
imp 13180 89
imp 13181 978
imp 847 13182
all 13183
all 13184
imp 13185 89
all 13186
imp 13187 89
imp 11179 13188
imp 632 13189
imp 590 13190
all 13191
all 13192
spec 991 127 2057
spec 13193 112 13194
spec 13174 17 13195
spec 13163 1 13196
mp 590 13197 2057
mp 13093 13198 2057
= 3483 13094
imp 13200 89
all 13201
imp 13202 89
= 1150 1775
imp 13204 89
all 13205
imp 13206 89
imp 13112 13153
imp 13207 13208
= 2306 17
imp 13210 89
all 13211
imp 13212 89
imp 108 11829
imp 13213 13214
all 13215
spec 125 127 2057
spec 13216 7980 13217
spec 13209 1 13218
= 7980 7980
spec 13201 5 2057
refl 7980
law 13222
mp 13220 13221 13223
intro 13224
mp 13203 13219 13225
mp 13099 13226 2057
mp 13146 13199 13227
imp 12413 293
imp 390 13229
all 13230
all 13231
imp 13232 89
imp 5361 13233
imp 13234 89
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
= 357 11968
imp 13242 89
all 13243
imp 13244 89
* 1 11968
+ 13246 127
= 5 13247
imp 13248 89
all 13249
imp 13250 89
imp 13251 89
imp 13245 13252
imp 13253 89
= 127 12070
imp 13255 89
all 13256
imp 13257 89
imp 13258 89
imp 12068 13259
imp 13260 89
= 112 12070
imp 13262 89
all 13263
imp 13264 89
imp 13265 89
imp 12068 13266
imp 13267 89
imp 13261 13268
imp 1414 13269
all 13270
all 13271
imp 13272 89
imp 13254 13273
imp 13274 89
imp 13275 89
all 13276
imp 4232 752
imp 590 13278
all 13279
= 8 255
imp 13281 89
all 13282
imp 13283 89
imp 13284 833
imp 590 13285
all 13286
* 394 127
s 13288
= 169 13289
imp 13290 89
all 13291
imp 13292 89
* 1 13289
+ 13294 17
= 5 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13293 13300
imp 13301 89
= 253 855
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 853 13307
imp 13308 89
imp 13309 869
imp 390 13310
all 13311
all 13312
imp 13313 89
imp 13302 13314
imp 13315 89
imp 13316 89
all 13317
imp 13318 89
imp 625 13319
imp 13287 13320
imp 829 13321
imp 625 712
imp 590 13323
all 13324
= 5 11298
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 11297 13330
imp 13331 89
= 255 1018
imp 13333 89
all 13334
imp 13335 89
imp 13336 89
imp 1016 13337
imp 13338 89
= 112 1018
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 1016 13344
imp 13345 89
imp 13339 13346
imp 847 13347
all 13348
all 13349
imp 13350 89
imp 13332 13351
imp 13352 89
imp 13353 89
all 13354
imp 13355 89
imp 708 13356
imp 13325 13357
imp 704 13358
all 13359
spec 885 1 2057
spec 884 5 13361
spec 13360 112 13362
spec 13322 17 13363
mp 586 13364 2057
mp 13280 13365 2057
= 13108 17
imp 13367 89
all 13368
imp 13369 89
= 113 1775
imp 13371 89
all 13372
imp 13373 89
= 128 4397
imp 13375 89
all 13376
imp 13377 89
+ 4397 1
= 13379 5
imp 13380 89
all 13381
imp 13382 89
imp 13383 963
imp 13378 13384
= 3483 17
imp 13386 89
all 13387
imp 13388 89
imp 108 13146
imp 13389 13390
all 13391
spec 125 17 2057
spec 13392 13094 13393
spec 13385 5 13394
+ 17 253
= 13396 13094
spec 13372 253 2057
+ 1 112
= 113 13399
spec 15 17 2057
spec 13400 253 13401
mp 13397 13398 13402
intro 13403
mp 13374 13395 13404
mp 13370 13405 2057
mp 117 13366 13406
= 2405 499
imp 13408 89
all 13409
imp 13410 89
+ 504 255
= 17 13412
imp 13413 89
all 13414
imp 13415 89
imp 13416 89
imp 13411 13417
imp 13418 89
imp 12436 293
imp 492 13420
all 13421
all 13422
imp 13423 89
imp 13419 13424
imp 13425 89
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
all 13430
imp 13431 89
spec 13430 1 2057
imp 1057 13268
imp 1414 13434
all 13435
all 13436
imp 13437 89
imp 13254 13438
imp 13439 89
spec 13236 17 2057
mp 13254 2057 2057
= 253 12345
imp 13443 89
all 13444
imp 13445 89
imp 13446 89
imp 12343 13447
imp 13448 89
= 127 12345
imp 13450 89
all 13451
imp 13452 89
imp 13453 89
imp 12343 13454
imp 13455 89
imp 13449 13456
imp 3973 13457
= 253 1018
imp 13459 89
all 13460
imp 13461 89
imp 13462 89
imp 1016 13463
imp 13464 89
imp 13339 13465
imp 492 13466
all 13467
spec 13468 5 2057
spec 13458 1 13469
mp 1414 13470 2057
* 242 319
s 13472
= 7 13473
imp 13474 89
all 13475
imp 13476 89
* 1 13473
+ 13478 5
= 348 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13477 13484
imp 13485 89
imp 13486 13449
imp 3973 13487
imp 12436 13339
imp 492 13489
all 13490
spec 13491 5 2057
spec 13488 1 13492
mp 1414 13493 2057
mp 1057 13494 2057
mp 13261 13471 13495
intro 13496
intro 13497
gen 13498
gen 13499
mp 13437 13442 13500
intro 13501
mp 13440 13441 13502
intro 13503
mp 13238 13433 13504
intro 13505
intro 13506
mp 13272 2057 2057
intro 13508
intro 13509
mp 13274 2057 13510
intro 13511
dne 13512
mp 13272 13507 13513
intro 13514
intro 13442
intro 13516
mp 13274 2057 13517
intro 13518
dne 13519
mp 13254 13515 13520
intro 13521
mp 13275 13522 2057
mp 13432 2057 13523
intro 13524
gen 13525
mp 13277 13407 13526
intro 13527
dne 13528
mp 13241 2057 13529
intro 13530
gen 13531
mp 13142 13228 13532
intro 13533
dne 13534
intro 13535
mp 13099 2057 2057
intro 13537
intro 13538
mp 13101 2057 13539
intro 13540
dne 13541
mp 13099 13536 13542
intro 13543
mp 13093 2057 2057
intro 13545
intro 13546
mp 13101 2057 13547
intro 13548
dne 13549
mp 13093 13544 13550
intro 13551
mp 13102 2057 2057
intro 13553
intro 13554
mp 13104 2057 13555
intro 13556
dne 13557
mp 13102 13552 13558
intro 13559
mp 590 2057 2057
intro 13561
intro 13562
mp 13104 2057 13563
intro 13564
dne 13565
mp 590 13560 13566
intro 13567
mp 13105 13568 2057
mp 13136 2057 13569
intro 13570
gen 13571
mp 13107 13123 13572
intro 13573
dne 13574
gen 13575
gen 13576
gen 13577
gen 13578
mp 1042 13090 13579
intro 13580
= 169 127
imp 13582 89
all 13583
imp 13584 89
imp 1025 13268
imp 13585 13586
all 13587
all 13588
imp 13589 89
all 13590
imp 13591 89
imp 625 13592
all 13593
spec 13593 5 2057
spec 92 5 2057
mp 5310 13595 13596
intro 13597
= 169 356
imp 13599 89
all 13600
imp 13601 89
imp 13602 13586
all 13603
all 13604
imp 13605 89
all 13606
imp 13607 89
imp 759 13608
imp 13593 13609
all 13610
imp 561 979
all 13612
all 13613
imp 13614 89
all 13615
imp 13616 89
imp 11575 13617
ind 13593
= 0 286
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 284 13624
imp 13625 89
imp 12077 13626
imp 561 13627
all 13628
all 13629
spec 13615 0 2057
spec 181 5 2057
imp 97 2061
imp 11608 13633
spec 11184 0 11185
spec 13634 5 13635
mp 561 13636 2057
spec 97 5 2057
mp 11575 13637 13638
mp 5305 13632 13639
intro 13640
dne 13641
intro 13642
intro 13643
gen 13644
gen 13645
mp 13630 13631 13646
intro 13647
intro 13648
mp 13618 13619 13649
mp 625 2057 2057
= 169 317
imp 13652 89
all 13653
imp 13654 89
imp 1057 869
imp 13655 13656
all 13657
all 13658
imp 13659 89
all 13660
imp 13661 89
imp 12352 89
all 13663
imp 1025 89
all 13665
imp 13666 89
= 319 286
imp 13668 89
all 13669
imp 13670 89
imp 13671 89
imp 284 13672
imp 13673 89
imp 13674 89
all 13675
imp 13676 89
all 13677
spec 680 253 2057
spec 13678 127 13679
spec 13667 5 13680
imp 12413 13346
imp 1101 13682
all 13683
all 13684
imp 13685 89
all 13686
imp 13687 89
* 356 253
s 13689
= 169 13690
imp 13691 89
all 13692
imp 13693 89
* 1 13690
+ 13695 17
= 5 13696
imp 13697 89
all 13698
imp 13699 89
imp 13700 89
imp 13694 13701
imp 13702 89
imp 13465 13346
imp 1010 13704
all 13705
all 13706
imp 13707 89
imp 13703 13708
imp 13709 89
imp 13710 89
all 13711
= 59 255
imp 13713 89
all 13714
imp 13715 89
imp 4232 13716
imp 590 13717
all 13718
* 317 255
s 13720
= 169 13721
imp 13722 89
all 13723
imp 13724 89
* 1 13721
+ 13726 17
= 5 13727
imp 13728 89
all 13729
imp 13730 89
imp 13731 89
imp 13725 13732
imp 13733 89
= 255 1050
imp 13735 89
all 13736
imp 13737 89
imp 13738 89
imp 1048 13739
imp 13740 89
= 112 1050
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 1048 13746
imp 13747 89
imp 13741 13748
imp 1414 13749
all 13750
all 13751
imp 13752 89
imp 13734 13753
imp 13754 89
imp 13755 89
all 13756
imp 13757 89
imp 4232 13758
imp 13719 13759
imp 2224 13760
= 577 255
imp 13762 89
all 13763
imp 13764 89
= 59 496
imp 13766 89
all 13767
imp 13768 89
imp 625 13769
imp 590 13770
all 13771
= 5 12925
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 12924 13777
imp 13778 89
= 496 12406
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 12404 13784
imp 13785 89
= 112 12406
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 12404 13791
imp 13792 89
imp 13786 13793
imp 847 13794
all 13795
all 13796
imp 13797 89
imp 13779 13798
imp 13799 89
imp 13800 89
all 13801
imp 13802 89
imp 13284 13803
imp 13772 13804
imp 13765 13805
all 13806
= 358 855
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 853 13812
imp 13813 89
imp 13814 869
imp 847 13815
all 13816
all 13817
imp 13818 89
imp 843 13819
imp 13820 89
imp 13821 89
all 13822
imp 13823 89
imp 625 13824
imp 836 13825
imp 829 13826
all 13827
all 13828
spec 885 5 2057
spec 13829 112 13830
spec 13807 17 13831
spec 13761 1 13832
mp 704 13833 2057
= 8 496
imp 13835 89
all 13836
imp 13837 89
imp 13838 13716
imp 590 13839
spec 13840 1 2057
mp 590 13841 2057
imp 13146 108
imp 2134 13843
spec 125 1 2057
spec 124 112 13845
spec 13844 253 13846
mp 708 13847 2057
mp 3663 13848 2057
mp 13284 13842 13849
intro 13850
intro 13851
gen 13852
mp 715 13834 13853
= 2306 127
imp 13855 89
all 13856
imp 13857 89
imp 11179 108
imp 12553 13859
spec 124 255 13845
spec 13860 112 13861
* 356 496
s 13863
= 7 13864
imp 13865 89
all 13866
imp 13867 89
* 1 13864
+ 13869 5
= 358 13870
imp 13871 89
all 13872
imp 13873 89
imp 13874 89
imp 13868 13875
imp 13876 89
= 8 358
imp 13878 89
all 13879
imp 13880 89
imp 13877 13881
= 8 319
imp 13883 89
all 13884
imp 13885 89
imp 1057 13886
all 13887
= 8 348
imp 13889 89
all 13890
imp 13891 89
imp 12913 13892
all 13893
all 13894
spec 890 255 2057
spec 13895 253 13896
spec 13888 17 13897
spec 13882 1 13898
mp 12352 13899 2057
mp 13838 13862 13900
mp 13858 13901 2057
mp 708 13854 13902
imp 12436 13748
imp 6472 13904
all 13905
all 13906
imp 13907 89
all 13908
imp 13909 89
spec 13908 1 2057
= 5 253
imp 13912 89
= 243 496
imp 13914 89
all 13915
imp 13916 89
= 255 13026
imp 13918 89
all 13919
imp 13920 89
imp 13921 89
imp 13025 13922
imp 13923 89
= 127 13026
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13025 13929
imp 13930 89
imp 13924 13931
imp 13917 13932
= 253 12406
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 12404 13938
imp 13939 89
imp 13786 13940
imp 390 13941
all 13942
spec 13943 5 2057
spec 13933 1 13944
mp 1010 13945 2057
* 242 348
s 13947
= 7 13948
imp 13949 89
all 13950
imp 13951 89
* 1 13948
+ 13953 5
= 274 13954
imp 13955 89
all 13956
imp 13957 89
imp 13958 89
imp 13952 13959
imp 13960 89
imp 13961 13924
imp 13917 13962
imp 12460 13786
imp 390 13964
all 13965
spec 13966 5 2057
spec 13963 1 13967
mp 1010 13968 2057
mp 12413 13969 2057
mp 13465 13946 13970
intro 13971
spec 12556 253 12557
spec 12563 253 12564
mp 1101 13974 2057
mp 3449 13973 13975
mp 13913 13976 2057
mp 1010 13972 13977
mp 13346 2057 13978
intro 13979
* 6 358
s 13981
= 169 13982
imp 13983 89
all 13984
imp 13985 89
* 1 13982
+ 13987 17
= 127 13988
imp 13989 89
all 13990
imp 13991 89
imp 13992 89
imp 13986 13993
imp 13994 89
subst 4856 5 253 2057 5118
* 394 319
s 13997
= 7 13998
imp 13999 89
all 14000
imp 14001 89
* 1 13998
+ 14003 5
= 348 14004
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 14002 14009
imp 14010 89
* 497 358
s 14012
= 7 14013
imp 14014 89
all 14015
imp 14016 89
* 1 14013
+ 14018 5
= 127 14019
imp 14020 89
all 14021
imp 14022 89
imp 14023 89
imp 14017 14024
imp 14025 89
= 357 13998
imp 14027 89
all 14028
imp 14029 89
+ 14003 127
= 348 14031
imp 14032 89
all 14033
imp 14034 89
imp 14035 89
imp 14030 14036
imp 14037 89
* 497 348
s 14039
= 318 14040
imp 14041 89
all 14042
imp 14043 89
* 1 14040
+ 14045 253
= 274 14046
imp 14047 89
all 14048
imp 14049 89
imp 14050 89
imp 14044 14051
imp 14052 89
= 7 14040
imp 14054 89
all 14055
imp 14056 89
+ 14045 5
= 274 14058
imp 14059 89
all 14060
imp 14061 89
imp 14062 89
imp 14057 14063
imp 14064 89
imp 14065 5683
imp 14053 14066
* 359 274
s 14068
= 169 14069
imp 14070 89
all 14071
imp 14072 89
* 1 14069
+ 14074 17
= 1202 14075
imp 14076 89
all 14077
imp 14078 89
imp 14079 89
imp 14073 14080
imp 14081 89
= 7 14069
imp 14083 89
all 14084
imp 14085 89
+ 14074 5
= 1202 14087
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 14086 14092
imp 14093 89
imp 14094 104
imp 14082 14095
all 14096
* 242 1202
s 14098
= 169 14099
imp 14100 89
all 14101
imp 14102 89
* 1 14099
+ 14104 17
= 1165 14105
imp 14106 89
all 14107
imp 14108 89
imp 14109 89
imp 14103 14110
imp 14111 89
= 7 14099
imp 14113 89
all 14114
imp 14115 89
+ 14104 5
= 1165 14117
imp 14118 89
all 14119
imp 14120 89
imp 14121 89
imp 14116 14122
imp 14123 89
imp 14124 104
imp 14112 14125
all 14126
all 14127
= 1194 798
imp 14129 89
all 14130
imp 14131 89
imp 14132 89
imp 796 14133
imp 14134 89
= 1194 945
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 944 14140
imp 14141 89
imp 14142 104
imp 14135 14143
all 14144
all 14145
all 14146
spec 958 319 2057
spec 14147 358 14148
spec 14128 253 14149
spec 14097 112 14150
spec 14067 1 14151
mp 14038 14152 2057
mp 14011 14153 2057
subst 14026 112 1 14154 2057
intro 14155
* 6 348
s 14157
= 169 14158
imp 14159 89
all 14160
imp 14161 89
* 1 14158
+ 14163 17
= 274 14164
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14162 14169
imp 14170 89
subst 10444 253 5 13996 10505
subst 14171 5 253 14172 2057
mp 14011 14156 14173
subst 13995 253 5 13996 14174
mp 13346 2057 14175
intro 14176
mp 13913 13980 14177
intro 14178
dne 14179
intro 14180
intro 14181
gen 14182
gen 14183
mp 13685 13911 14184
intro 14185
intro 14186
mp 13707 2057 2057
intro 14188
intro 14189
mp 13709 2057 14190
intro 14191
dne 14192
mp 13707 14187 14193
intro 14194
mp 13703 2057 2057
intro 14196
intro 14197
mp 13709 2057 14198
intro 14199
dne 14200
mp 13703 14195 14201
intro 14202
mp 13710 14203 2057
mp 13910 2057 14204
intro 14205
gen 14206
mp 13712 13903 14207
intro 14208
dne 14209
mp 13688 2057 14210
intro 14211
gen 14212
mp 13664 13681 14213
intro 14214
dne 14215
mp 13662 2057 14216
intro 14217
gen 14218
mp 13591 13651 14219
intro 14220
dne 14221
intro 14222
= 25 168
imp 14224 89
all 14225
imp 14226 89
imp 186 108
imp 14227 14228
spec 124 193 13845
spec 14229 17 14230
spec 102 1 2057
mp 102 14231 14232
mp 759 14233 2057
mp 625 14223 14234
intro 14235
intro 14236
gen 14237
mp 13611 13650 14238
mp 13594 13598 14239
intro 14240
intro 14241
intro 14242
gen 14243
gen 14244
gen 14245
gen 14246
mp 992 13581 14247
intro 14248
+ 806 5
= 14250 253
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 944 14255
imp 14256 89
+ 806 17
= 14258 253
imp 14259 89
all 14260
imp 14261 89
imp 14262 89
imp 796 14263
imp 14264 89
= 243 13690
imp 14266 89
all 14267
imp 14268 89
* 13690 1
+ 14270 112
= 14271 255
imp 14272 89
all 14273
imp 14274 89
imp 14275 89
imp 14269 14276
imp 14277 89
= 7 13690
imp 14279 89
all 14280
imp 14281 89
+ 14270 5
= 14283 255
imp 14284 89
all 14285
imp 14286 89
imp 14287 89
imp 14282 14288
imp 14289 89
imp 14290 4966
imp 14278 14291
* 13721 1
+ 14293 17
= 14294 496
imp 14295 89
all 14296
imp 14297 89
imp 14298 89
imp 13725 14299
imp 14300 89
= 7 13721
imp 14302 89
all 14303
imp 14304 89
+ 14293 5
= 14306 496
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 14305 14311
imp 14312 89
imp 14313 104
imp 14301 14314
all 14315
= 915 358
imp 14317 89
all 14318
imp 14319 89
imp 14320 89
imp 914 14321
imp 14322 89
= 649 358
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 647 14328
imp 14329 89
imp 14330 104
imp 14323 14331
all 14332
all 14333
spec 934 127 2057
spec 14334 279 14335
spec 14316 5 14336
spec 14292 1 14337
+ 13695 5
= 255 14339
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 14282 14344
imp 14345 89
imp 14346 14290
* 849 1
+ 14348 5
= 14349 496
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 853 14354
imp 14355 89
imp 862 14356
all 14357
= 358 286
imp 14359 89
all 14360
imp 14361 89
imp 14362 89
imp 284 14363
imp 14364 89
= 663 358
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 284 14370
imp 14371 89
imp 14365 14372
all 14373
all 14374
spec 939 127 2057
spec 14375 112 14376
spec 14358 17 14377
spec 14347 5 14378
mp 805 14379 2057
mp 14265 14338 14380
spec 14347 1 14378
mp 952 14382 2057
mp 14257 14381 14383
intro 14384
intro 14385
gen 14386
gen 14387
gen 14388
gen 14389
gen 14390
mp 959 14249 14391
intro 14392
mp 284 2057 2057
intro 14394
intro 14395
mp 292 2057 14396
intro 14397
dne 14398
mp 284 2057 14399
mp 290 2057 2057
intro 14401
intro 14402
mp 292 2057 14403
intro 14404
dne 14405
spec 14260 1 2057
* 764 5
+ 14408 17
= 14409 1
subst 2277 127 286 2057 2279
= 14409 42
= 806 797
spec 66 280 2057
spec 14413 1 14414
refl 663
law 14416
subst 14412 662 285 14415 14417
subst 14410 286 127 14411 14418
mp 664 14407 14419
intro 14420
mp 14262 2057 14421
intro 14422
gen 14423
mp 289 14406 14424
intro 14425
dne 14426
mp 667 14400 14427
intro 14428
intro 14429
gen 14430
gen 14431
gen 14432
gen 14433
mp 940 14393 14434
intro 14435
imp 901 89
all 14437
+ 896 17
= 897 14439
= 10623 13399
imp 14441 5624
spec 10631 17 10632
spec 14442 896 14443
+ 7820 127
= 14445 1
+ 6660 112
+ 7820 112
= 14447 14448
imp 625 4966
imp 121 14450
spec 214 5 2057
spec 14451 1 14452
= 243 317
imp 14454 89
all 14455
imp 14456 89
+ 1418 112
= 14458 255
+ 6660 127
= 14460 255
imp 14461 204
imp 14459 14462
imp 3733 14463
+ 395 127
= 14465 496
+ 8219 253
= 14467 496
imp 14468 204
imp 14466 14469
imp 3870 14470
all 14471
= 2405 359
imp 14473 89
all 14474
imp 14475 89
+ 498 253
= 14477 358
+ 8063 17
= 14479 358
imp 14480 204
imp 14478 14481
imp 14476 14482
all 14483
all 14484
+ 360 112
= 14486 319
* 359 1
+ 14488 17
= 14489 319
imp 14490 204
imp 14487 14491
imp 4752 14492
all 14493
all 14494
all 14495
= 897 348
= 900 348
imp 14498 204
imp 14497 14499
imp 895 14500
all 14501
all 14502
all 14503
all 14504
spec 909 253 2057
spec 14505 127 14506
spec 14496 17 14507
spec 14485 112 14508
spec 14472 1 14509
spec 14464 5 14510
mp 14457 14511 2057
mp 901 14512 2057
mp 898 14513 2057
mp 108 14453 14514
= 14445 255
= 14447 255
imp 14517 625
imp 14516 14518
imp 4395 14519
+ 395 253
= 14521 496
+ 8219 127
= 14523 496
imp 14524 204
imp 14522 14525
imp 4525 14526
all 14527
+ 498 255
= 14529 358
imp 14530 14481
imp 4649 14531
all 14532
all 14533
spec 14496 112 14507
spec 14534 17 14535
spec 14528 5 14536
spec 14520 1 14537
mp 895 14538 2057
mp 898 14539 2057
mp 901 14540 2057
mp 204 14515 14541
subst 4856 5 1 14542 5118
subst 2171 1 5 14543 2176
refl 14439
law 14545
subst 14449 5 1 14544 14546
= 1 14458
refl 900
law 14549
subst 14548 900 253 2057 14550
subst 10493 900 14439 14547 14551
subst 14446 253 14439 14552 2057
mp 14440 14444 14553
mp 4211 2057 14554
intro 14555
gen 14556
mp 14438 2057 14557
intro 14558
dne 14559
mp 37 2057 14560
intro 14561
gen 14562
mp 918 2057 14563
intro 14564
dne 14565
intro 14566
mp 926 2057 2057
intro 14568
intro 14569
mp 928 2057 14570
intro 14571
dne 14572
mp 926 14567 14573
intro 14574
mp 647 2057 2057
intro 14576
intro 14577
mp 928 2057 14578
intro 14579
dne 14580
mp 647 14575 14581
intro 14582
mp 929 14583 2057
intro 14584
mp 919 2057 2057
intro 14586
intro 14587
mp 921 2057 14588
intro 14589
dne 14590
mp 919 14585 14591
intro 14592
mp 914 2057 2057
intro 14594
intro 14595
mp 921 2057 14596
intro 14597
dne 14598
mp 914 14593 14599
intro 14600
mp 922 14601 2057
intro 14602
intro 14603
gen 14604
gen 14605
gen 14606
gen 14607
mp 935 14436 14608
intro 14609
s 14445
+ 14611 1
= 14612 14445
imp 14613 89
all 14614
imp 14615 89
spec 181 897 2057
+ 14458 1
= 14618 14445
imp 14619 89
all 14620
imp 14621 89
= 14612 14458
imp 14623 89
all 14624
imp 14625 89
+ 7823 253
s 14627
+ 14628 1
+ 7819 127
= 14629 14630
imp 14631 89
all 14632
imp 14633 89
+ 14630 1
= 14635 5
imp 14636 89
all 14637
imp 14638 89
= 14629 5
imp 14640 89
all 14641
imp 14642 89
imp 14639 14643
imp 14634 14644
* 497 127
+ 14646 255
s 14647
+ 14648 1
= 14649 17
imp 14650 89
all 14651
imp 14652 89
= 14649 5
imp 14654 89
all 14655
imp 14656 89
imp 108 14657
imp 14653 14658
all 14659
s 897
spec 125 14661 2057
spec 14660 900 14662
spec 14645 897 14663
+ 7820 317
+ 14665 1
= 14666 14458
imp 14667 89
all 14668
imp 14669 89
= 14612 14665
imp 14671 89
all 14672
imp 14673 89
+ 7823 394
= 14629 14675
imp 14676 89
all 14677
imp 14678 89
+ 14675 1
= 14680 5
imp 14681 89
all 14682
imp 14683 89
imp 14684 14643
imp 14679 14685
+ 896 356
spec 14660 14687 14662
spec 14686 900 14688
+ 7820 356
+ 14690 1
= 14691 14665
imp 14692 89
all 14693
imp 14694 89
= 14612 14690
imp 14696 89
all 14697
imp 14698 89
+ 7823 317
= 14629 14700
imp 14701 89
all 14702
imp 14703 89
+ 14700 1
= 14705 5
imp 14706 89
all 14707
imp 14708 89
imp 14709 14643
imp 14704 14710
+ 896 242
spec 14660 14712 14662
spec 14711 14687 14713
= 14661 14712
= 14611 1
imp 14716 14643
spec 110 14661 2057
spec 14717 14712 14718
= 1 14690
addS 896 112
law 14721
refl 14712
law 14723
subst 14720 14712 14661 14722 14724
mp 14715 14719 14725
mp 14699 14714 14726
+ 7820 1
= 14728 7820
imp 14729 89
all 14730
imp 14731 89
+ 7823 1
= 14733 7823
imp 14734 89
all 14735
imp 14736 89
+ 7823 5
= 14705 14738
imp 14739 89
all 14740
imp 14741 89
imp 4227 14742
imp 14737 14743
+ 14646 1
= 14745 14646
imp 14746 89
all 14747
imp 14748 89
+ 14646 17
+ 14750 1
+ 14646 5
= 14751 14752
imp 14753 89
all 14754
imp 14755 89
imp 108 14756
imp 14749 14757
all 14758
+ 12728 1
= 14760 112
imp 14761 89
all 14762
imp 14763 89
+ 12728 17
+ 14765 1
= 14766 135
imp 14767 89
all 14768
imp 14769 89
imp 108 14770
imp 14764 14771
all 14772
all 14773
spec 144 896 2057
spec 14774 896 14775
spec 14759 242 14776
spec 14744 356 14777
spec 92 896 2057
mp 14732 14778 14779
mp 895 14780 2057
mp 14695 14727 14781
mp 14674 14689 14782
+ 1418 1
= 14784 14458
imp 14785 89
all 14786
imp 14787 89
= 14666 1418
imp 14789 89
all 14790
imp 14791 89
= 14680 7819
imp 14793 89
all 14794
imp 14795 89
+ 7819 1
= 14797 5
imp 14798 89
all 14799
imp 14800 89
imp 14801 14684
imp 14796 14802
+ 14646 497
+ 14804 1
= 14805 17
imp 14806 89
all 14807
imp 14808 89
= 14805 5
imp 14810 89
all 14811
imp 14812 89
imp 108 14813
imp 14809 14814
all 14815
spec 125 14687 2057
spec 14816 899 14817
spec 14803 900 14818
* 317 168
+ 14820 1
= 14821 1418
imp 14822 89
all 14823
imp 14824 89
= 14666 14820
imp 14826 89
all 14827
imp 14828 89
* 394 242
= 14680 14830
imp 14831 89
all 14832
imp 14833 89
+ 14830 1
= 14835 5
imp 14836 89
all 14837
imp 14838 89
imp 14839 14684
imp 14834 14840
* 356 6
spec 14816 14842 14817
spec 14841 899 14843
= 14687 14842
= 14665 1
imp 14846 14684
spec 110 14687 2057
spec 14847 14842 14848
= 1 14820
mulS 356 5
law 14851
refl 14842
law 14853
subst 14850 14842 14687 14852 14854
mp 14845 14849 14855
mp 14829 14844 14856
= 14835 395
imp 14858 89
all 14859
imp 14860 89
imp 2061 14861
imp 11342 14862
= 1143 497
imp 14864 89
all 14865
imp 14866 89
+ 6663 1
= 14868 498
imp 14869 89
all 14870
imp 14871 89
imp 108 14872
imp 14867 14873
all 14874
* 359 17
+ 14876 1
= 14877 148
imp 14878 89
all 14879
imp 14880 89
imp 108 14881
imp 3937 14882
all 14883
all 14884
spec 157 356 2057
spec 14885 356 14886
spec 14875 6 14887
spec 14863 1 14888
mp 11338 14889 11376
mp 186 14890 2057
mp 14825 14857 14891
mp 14792 14819 14892
= 900 900
spec 14786 17 2057
mp 14894 14895 14550
intro 14896
mp 14788 14893 14897
mp 14670 14783 14898
mp 14626 14664 14899
= 900 897
= 14458 1
imp 14902 14639
spec 110 900 2057
spec 14903 897 14904
= 1 14445
refl 897
law 14907
subst 14906 897 253 2057 14908
subst 14902 253 897 14909 2057
mp 14901 14905 14910
mp 14622 14900 14911
mp 14616 14617 14912
intro 14913
imp 204 89
spec 236 1 2057
spec 235 5 14916
mp 14915 14917 2057
mp 186 14914 14918
intro 14919
dne 14920
intro 14921
intro 14922
intro 14923
gen 14924
gen 14925
gen 14926
gen 14927
gen 14928
gen 14929
mp 910 14610 14930
intro 14931
+ 5 285
= 14933 127
spec 2132 285 2057
* 5 764
+ 17 14936
= 14937 1
= 25 42
spec 15 5 2057
spec 14939 285 14940
subst 14938 286 127 14411 14941
mp 14934 14935 14942
intro 14943
mp 2134 2057 14944
intro 14945
gen 14946
mp 289 14406 14947
intro 14948
dne 14949
intro 14950
gen 14951
gen 14952
gen 14953
gen 14954
mp 891 14932 14955
intro 14956
* 6 253
s 14958
* 14959 1
* 13690 17
s 14961
= 14960 14962
imp 14963 89
all 14964
imp 14965 89
imp 5089 14966
all 14967
imp 14968 89
all 14969
imp 204 712
imp 590 14971
all 14972
* 6 255
s 14974
* 14975 1
* 12339 17
s 14977
= 14976 14978
imp 14979 89
all 14980
imp 14981 89
imp 759 14982
all 14983
imp 14984 89
all 14985
imp 14986 89
imp 14973 14987
imp 704 14988
spec 778 17 2057
spec 14989 5 14990
mp 829 14991 2057
mp 836 14992 2057
+ 13695 112
= 5 14994
imp 14995 89
all 14996
imp 14997 89
imp 14998 89
imp 14269 14999
imp 15000 89
imp 1025 13346
imp 1010 15002
all 15003
all 15004
imp 15005 89
imp 15001 15006
imp 15007 89
imp 15008 89
all 15009
imp 15010 89
s 14408
* 763 253
+ 15013 17
* 15012 15014
+ 253 15015
= 15016 798
imp 15017 89
all 15018
imp 15019 89
imp 15020 89
imp 796 15021
imp 15022 89
* 13721 112
s 15024
* 13720 496
+ 15026 127
* 15025 15027
+ 496 15028
= 15029 855
imp 15030 89
all 15031
imp 15032 89
imp 15033 89
imp 853 15034
imp 15035 89
imp 862 15036
imp 847 15037
all 15038
all 15039
imp 15040 89
imp 15023 15041
imp 15042 89
s 662
* 279 127
+ 15045 5
* 15044 15046
+ 127 15047
spec 15009 15048 2057
= 25 763
imp 15050 89
all 15051
imp 15052 89
imp 121 12562
spec 175 5 2057
spec 15054 279 15055
= 128 763
imp 15057 89
all 15058
imp 15059 89
imp 13146 121
imp 3632 15061
= 128 17
imp 15063 89
all 15064
imp 15065 89
imp 108 963
imp 15066 15067
all 15068
spec 125 5 2057
spec 15069 112 15070
spec 15062 279 15071
mp 2074 15072 2057
+ 12240 1
= 15074 763
imp 15075 89
all 15076
imp 15077 89
= 128 12240
imp 15079 89
all 15080
imp 15081 89
* 51 253
= 3483 15083
imp 15084 89
all 15085
imp 15086 89
+ 15083 1
= 15088 5
imp 15089 89
all 15090
imp 15091 89
imp 15092 13146
imp 15087 15093
= 1150 17
imp 15095 89
all 15096
imp 15097 89
imp 108 13153
imp 15098 15099
all 15100
spec 125 112 2057
spec 15101 7848 15102
spec 15094 279 15103
= 112 7848
imp 5683 13146
spec 110 112 2057
spec 15106 7848 15107
= 1 12240
spec 56 112 2057
refl 7848
law 15111
subst 15109 7848 112 15110 15112
mp 15105 15108 15113
mp 15082 15104 15114
= 15088 896
imp 15116 89
all 15117
imp 15118 89
imp 13146 15119
imp 6522 15120
= 577 317
imp 15122 89
all 15123
imp 15124 89
+ 7845 1
= 15126 1418
imp 15127 89
all 15128
imp 15129 89
imp 108 15130
imp 15125 15131
all 15132
= 15126 148
imp 15134 89
all 15135
imp 15136 89
imp 108 15137
imp 829 15138
all 15139
all 15140
spec 157 51 2057
spec 15141 168 15142
spec 15133 112 15143
spec 15121 112 15144
mp 6518 15145 6531
spec 92 112 2057
mp 4921 15146 15147
mp 15078 15115 15148
mp 15060 15073 15149
mp 15053 15056 15150
mp 796 2057 15151
* 1 15046
+ 15153 127
* 15154 280
+ 15155 5
= 15048 15156
spec 15018 15154 2057
s 806
* 15159 15014
+ 253 15160
* 1 15014
+ 15162 253
* 15163 764
+ 15164 17
= 15161 15165
s 14270
* 13689 255
+ 15168 5
* 15167 15169
+ 255 15170
* 1 15169
+ 15172 255
* 15173 13690
+ 15174 5
= 15171 15175
all 15176
s 14293
* 13720 17
+ 15179 5
* 15178 15180
+ 17 15181
* 1 15180
+ 15183 17
* 15184 13721
+ 15185 5
= 15182 15186
all 15187
all 15188
spec 791 279 2057
spec 15189 127 15190
spec 15177 5 15191
spec 15166 1 15192
mp 15157 15158 15193
intro 15194
mp 15020 15152 15195
intro 15196
mp 15023 2057 15197
= 14348 15028
imp 15199 89
all 15200
imp 15201 89
* 12888 1
= 15203 5
imp 15204 89
all 15205
imp 15206 89
+ 358 5
= 15208 12925
imp 15209 89
all 15210
imp 15211 89
imp 15212 89
imp 12924 15213
imp 15214 89
imp 15207 15215
imp 12932 15216
+ 15168 112
* 14962 15218
= 169 12934
imp 15220 89
all 15221
imp 15222 89
+ 12939 17
= 319 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 15223 15229
imp 15230 89
* 12934 1
= 15232 5
imp 15233 89
all 15234
imp 15235 89
+ 319 5
= 15237 15224
imp 15238 89
all 15239
imp 15240 89
imp 15241 89
imp 15223 15242
imp 15243 89
imp 15236 15244
imp 15231 15245
all 15246
= 169 13473
imp 15248 89
all 15249
imp 15250 89
+ 13478 17
= 348 15252
imp 15253 89
all 15254
imp 15255 89
imp 15256 89
imp 15251 15257
imp 15258 89
* 13473 1
= 15260 5
imp 15261 89
all 15262
imp 15263 89
+ 348 5
= 15265 15252
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15251 15270
imp 15271 89
imp 15264 15272
imp 15259 15273
all 15274
all 15275
= 274 798
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 796 15281
imp 15282 89
+ 274 5
= 15284 798
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 796 15289
imp 15290 89
imp 810 15291
imp 15283 15292
all 15293
all 15294
all 15295
spec 824 255 2057
spec 15296 253 15297
spec 15276 5 15298
spec 15247 1 15299
spec 15217 15219 15300
mp 862 15301 2057
= 14348 15025
imp 15303 89
all 15304
imp 15305 89
* 394 496
s 15307
* 15308 127
s 15309
= 15203 15310
imp 15311 89
all 15312
imp 15313 89
* 15310 5
= 15203 15315
imp 15316 89
all 15317
imp 15318 89
imp 15314 15319
= 15232 17
imp 15321 89
all 15322
imp 15323 89
= 15232 69
imp 15325 89
all 15326
imp 15327 89
imp 15324 15328
all 15329
spec 610 14959 2057
spec 15330 14962 15331
spec 15320 15218 15332
= 7 255
imp 15334 89
all 15335
imp 15336 89
* 6 496
s 15338
* 15339 1
= 15340 15310
imp 15341 89
all 15342
imp 15343 89
imp 15337 15344
spec 15345 5 2057
mp 847 15346 2057
mp 15306 15333 15347
mp 15202 15302 15348
intro 15349
intro 15350
gen 15351
gen 15352
mp 15040 15198 15353
intro 15354
mp 15043 15049 15355
intro 15356
mp 15011 2057 15357
intro 15358
gen 15359
mp 14970 14993 15360
intro 15361
dne 15362
intro 15363
intro 15364
intro 15365
gen 15366
gen 15367
gen 15368
gen 15369
mp 886 14957 15370
intro 15371
mp 796 2057 2057
intro 15373
intro 15374
mp 804 2057 15375
intro 15376
dne 15377
mp 796 2057 15378
mp 802 2057 2057
intro 15380
intro 15381
mp 804 2057 15382
intro 15383
dne 15384
+ 255 17
= 15386 14994
imp 15387 89
all 15388
imp 15389 89
= 14270 17
imp 15391 89
all 15392
+ 13726 127
= 1509 15394
imp 15395 89
all 15396
imp 15397 89
* 8 13690
+ 15399 112
= 15386 15400
spec 15396 8 2057
* 18 13721
+ 15403 127
= 13399 15404
* 5 13690
+ 15406 112
subst 10331 255 15407 2057 10440
* 17 13721
+ 15409 127
+ 15410 1
= 15411 15404
* 13721 5
= 1 15413
refl 14270
law 15415
subst 15414 14270 17 2057 15416
subst 2269 17 14270 15417 2271
+ 15410 15413
= 15419 1
* 1 8488
+ 5708 112
+ 8489 15422
+ 5 15423
+ 9017 15424
+ 15421 15425
+ 1 15426
= 1 15404
= 15404 1
+ 8489 5708
+ 5 15430
+ 9017 15431
+ 15421 15432
+ 1 15433
+ 15434 112
+ 8509 5710
+ 17 15436
+ 6361 15437
+ 9721 15438
+ 5 15439
+ 15440 127
= 15441 1
+ 15433 112
+ 1 15443
+ 15439 127
+ 5 15445
= 15446 8
= 15445 1
+ 15432 112
+ 15421 15449
+ 15438 127
+ 9721 15451
+ 9721 1
= 15452 15453
= 15451 1
+ 15431 112
+ 9017 15456
+ 15437 127
+ 6361 15458
+ 6361 1
= 15459 15460
= 15458 1
+ 15430 112
+ 5 15463
+ 15436 127
+ 17 15465
= 15466 25
+ 15436 1
+ 5710 1
+ 8509 15469
= 15468 15470
+ 8646 5
+ 15472 1
+ 8646 8
= 15473 15474
all 15475
spec 23 8489 2057
spec 15476 5708 15477
spec 15471 112 15478
refl 15464
law 15480
subst 15467 15463 15423 15479 15481
+ 15437 1
+ 17 15468
= 15483 15484
+ 112 8
= 159 15486
all 15487
spec 23 5 2057
spec 15488 15430 15489
spec 15485 112 15490
subst 15462 15464 15424 15482 15491
refl 15457
law 15493
subst 15461 15456 15424 15492 15494
+ 15438 1
+ 6361 15483
= 15496 15497
+ 6363 5
+ 15499 1
+ 6363 8
= 15500 15501
all 15502
spec 23 9017 2057
spec 15503 15431 15504
spec 15498 112 15505
subst 15455 15457 15425 15495 15506
refl 15450
law 15508
subst 15454 15449 15425 15507 15509
+ 15439 1
+ 9721 15496
= 15511 15512
+ 9728 5
+ 15514 1
+ 9728 8
= 15515 15516
all 15517
spec 23 15421 2057
spec 15518 15432 15519
spec 15513 112 15520
subst 15448 15450 15426 15510 15521
refl 15444
law 15523
subst 15447 15443 15426 15522 15524
+ 15440 1
+ 5 15511
= 15526 15527
spec 23 1 2057
spec 22 15433 15529
spec 15528 112 15530
subst 15442 15444 15427 15525 15531
= 15404 10623
= 15403 1
+ 8488 253
+ 51 15535
* 13 15536
+ 5 17
+ 8480 255
+ 51 15539
* 15538 15540
= 15541 1
+ 15421 9017
+ 1 15543
+ 15544 15431
+ 9721 6361
+ 5 15546
+ 15547 15437
= 15548 1
+ 15543 15431
+ 1 15550
+ 15546 15437
+ 5 15552
= 15553 8
+ 15546 1
+ 9721 15460
= 15555 15556
spec 15518 9017 15519
spec 15557 15431 15558
refl 15551
law 15560
subst 15554 15550 15433 15559 15561
+ 15547 1
+ 5 15555
= 15563 15564
spec 22 15543 15529
spec 15565 15431 15566
subst 15549 15551 15434 15562 15567
* 1 15536
* 5 15536
+ 15569 15570
* 5 15540
* 17 15540
+ 15572 15573
= 15574 1
+ 15544 15570
+ 15547 15573
= 15577 15563
= 15573 1
* 5 15535
+ 5602 15580
* 17 51
* 17 15539
+ 15582 15583
= 15584 1
+ 5 15580
+ 17 15583
= 15587 25
+ 8480 1
* 17 15589
+ 8509 70
= 15590 15591
spec 9669 8488 9670
spec 15592 253 15593
refl 15586
law 15595
subst 15588 15580 15430 15594 15596
+ 1 15583
= 15584 15598
spec 53 5 2057
refl 15581
law 15601
subst 15599 5602 5 15600 15602
subst 15585 15586 15431 15597 15603
* 17 577
+ 15582 70
= 15605 15606
spec 9669 51 9670
spec 15607 15535 15608
subst 15579 15581 15431 15604 15609
refl 15576
law 15611
subst 15578 15570 15431 15610 15612
+ 1 15573
= 15574 15614
= 15572 1
* 1 15535
+ 52 15617
* 5 15539
+ 5602 15619
= 15620 1
+ 1 15617
+ 5 15619
= 15623 8
* 5 15589
+ 9721 59
= 15625 15626
spec 74 1 2057
spec 73 8488 15628
spec 15627 253 15629
refl 15622
law 15631
subst 15624 15617 15543 15630 15632
+ 1 15619
= 15620 15634
refl 15618
law 15636
subst 15635 52 1 5605 15637
subst 15621 15622 15544 15633 15638
* 5 577
+ 5602 59
= 15640 15641
spec 73 51 15628
spec 15642 15535 15643
subst 15616 15618 15544 15639 15644
refl 15571
law 15646
subst 15615 15569 15544 15645 15647
subst 15575 15576 15545 15613 15648
* 15538 1
+ 59 70
= 15650 15651
spec 80 1 2057
spec 79 5 15653
spec 15652 15536 15654
subst 15542 15571 15545 15649 15655
subst 15542 15545 15434 15568 15656
* 13 13690
* 15538 13721
= 15659 15650
= 13721 1
+ 15535 51
+ 15539 51
= 15663 1
+ 8488 7618
+ 8480 577
+ 51 15589
= 15666 15667
+ 8511 8
+ 8511 1
+ 5 15670
= 15669 15671
all 15672
spec 34 8488 2057
spec 15673 51 15674
spec 15668 253 15675
+ 8488 7647
+ 8480 7513
= 15678 15589
refl 15677
law 15680
subst 15679 7647 7618 7650 15681
+ 15539 1
+ 8480 1150
= 15683 15684
+ 8511 5
+ 15686 1
= 15687 15669
all 15688
spec 23 8488 2057
spec 15689 253 15690
spec 15685 51 15691
subst 15664 15677 15665 15682 15692
subst 15664 15665 15536 15676 15693
s 15535
= 1 15663
+ 15535 0
s 15697
+ 15539 0
s 15699
= 15700 193
add0 15535
law 15702
refl 15698
law 15704
subst 15701 15697 15535 15703 15705
addS 15535 0
law 15707
subst 15664 15698 15695 15706 15708
refl 15662
law 15710
subst 15696 15662 15695 15709 15711
= 13721 193
= 13720 1
+ 51 127
* 15715 253
* 7618 255
= 15717 1
+ 253 8488
spec 7648 8488 7649
+ 15083 8488
* 51 255
+ 15722 8480
+ 1 8480
= 15723 15724
spec 56 253 2057
refl 15721
law 15727
subst 15725 15083 253 15726 15728
= 9676 9678
spec 7909 127 7910
spec 15730 253 15731
subst 15718 15721 15719 15729 15732
subst 15718 15719 15535 15720 15733
= 13720 5701
= 317 1
+ 127 51
spec 10130 51 10131
= 1 7647
= 7647 1
s 5429
= 7654 193
add0 127
law 15743
refl 15741
law 15745
subst 15742 5429 127 15744 15746
addS 127 0
law 15748
subst 15740 15741 356 15747 15749
refl 15737
law 15751
subst 15739 15737 356 15750 15752
subst 15736 15737 15715 15738 15753
refl 13689
law 15755
subst 15735 356 15715 15754 15756
subst 15714 15716 15535 15734 15757
refl 13690
law 15759
subst 15713 13689 15535 15758 15760
subst 15661 15695 15662 15712 15761
subst 15661 15662 15536 15694 15762
refl 15658
law 15764
subst 15660 13690 15536 15763 15765
= 15403 13726
spec 14939 1 14940
refl 15399
law 15769
subst 15767 8 13 15768 15770
subst 15534 15658 15537 15766 15771
subst 15534 15537 15434 15657 15772
refl 15400
law 15774
subst 15533 15399 15434 15773 15775
subst 15429 15435 15427 15532 15776
subst 15428 15400 15427 15777 15775
+ 15424 15544
+ 5710 127
+ 8509 15780
+ 17 15781
+ 15782 15547
= 15783 1
+ 9017 15423
+ 15421 15785
+ 1 15786
+ 5 15787
+ 6361 15781
+ 9721 15789
+ 5 15790
+ 17 15791
= 15792 1
+ 5 15786
+ 1 15794
+ 17 15790
+ 5 15796
= 15797 8
= 15796 1
+ 5 15785
+ 15421 15800
+ 17 15789
+ 9721 15802
= 15803 15453
+ 17 15460
+ 6361 25
= 15805 15806
+ 5 113
= 15486 15808
all 15809
spec 34 5 2057
spec 15810 9017 15811
spec 15807 15423 15812
refl 15801
law 15814
subst 15804 15800 15425 15813 15815
+ 17 15453
+ 9721 25
= 15817 15818
spec 15810 15421 15811
spec 15819 15785 15820
subst 15799 15801 15426 15816 15821
refl 15795
law 15823
subst 15798 15794 15426 15822 15824
spec 15810 1 15811
spec 32 15786 15826
subst 15793 15795 15427 15825 15827
+ 15423 15544
+ 5 15829
+ 15781 15547
+ 17 15831
= 15832 25
= 15831 1
+ 9017 15422
+ 15421 15835
+ 1 15836
+ 8489 15837
+ 6361 15780
+ 9721 15839
+ 5 15840
+ 8509 15841
= 15842 1
+ 8489 15836
+ 1 15844
+ 8509 15840
+ 5 15846
= 15847 8
= 15846 1
+ 8489 15835
+ 15421 15850
+ 8509 15839
+ 9721 15852
= 15853 15453
+ 8509 15460
+ 8509 1
+ 6361 15856
= 15855 15857
+ 8646 1
+ 5 15859
= 15474 15860
all 15861
spec 34 8489 2057
spec 15862 9017 15863
spec 15858 15422 15864
refl 15851
law 15866
subst 15854 15850 15785 15865 15867
+ 8509 15453
+ 9721 15856
= 15869 15870
spec 15862 15421 15863
spec 15871 15835 15872
subst 15849 15851 15786 15868 15873
refl 15845
law 15875
subst 15848 15844 15786 15874 15876
+ 8509 8
+ 5 15856
= 15878 15879
spec 15862 1 15863
spec 15880 15836 15881
subst 15843 15845 15787 15877 15882
+ 15422 15544
+ 8489 15884
+ 15780 15547
+ 8509 15886
= 15887 15856
= 15886 1
+ 9017 112
+ 15421 15890
+ 1 15891
+ 5708 15892
+ 6361 127
+ 9721 15894
+ 5 15895
+ 5710 15896
= 15897 1
+ 5708 15891
+ 1 15899
+ 5710 15895
+ 5 15901
= 15902 8
= 15901 1
+ 5708 15890
+ 15421 15905
+ 5710 15894
+ 9721 15907
= 15908 15453
+ 5710 15460
+ 6361 15469
= 15910 15911
+ 7938 8
+ 5 7954
= 15913 15914
all 15915
spec 34 5708 2057
spec 15916 9017 15917
spec 15912 112 15918
refl 15906
law 15920
subst 15909 15905 15835 15919 15921
+ 5710 15453
+ 9721 15469
= 15923 15924
spec 15916 15421 15917
spec 15925 15890 15926
subst 15904 15906 15836 15922 15927
refl 15900
law 15929
subst 15903 15899 15836 15928 15930
+ 5710 8
+ 5 15469
= 15932 15933
spec 15916 1 15917
spec 15934 15891 15935
subst 15898 15900 15837 15931 15936
+ 112 15544
+ 5708 15938
+ 127 15547
+ 5710 15940
= 15941 15469
= 15940 1
+ 112 15543
+ 1 15944
+ 127 15546
+ 5 15946
= 15947 8
= 15946 1
+ 112 9017
+ 15421 15950
+ 127 6361
+ 9721 15952
= 15953 15453
= 128 10623
spec 15 112 2057
spec 15955 9017 15956
refl 15951
law 15958
subst 15954 15950 15890 15957 15959
+ 127 15453
+ 9721 128
= 15961 15962
+ 253 8
+ 5 3483
= 15964 15965
all 15966
spec 34 112 2057
spec 15967 15421 15968
spec 15963 9017 15969
subst 15949 15951 15891 15960 15970
refl 15945
law 15972
subst 15948 15944 15891 15971 15973
+ 5 128
= 7982 15975
spec 15967 1 15968
spec 15976 15543 15977
subst 15943 15945 15892 15974 15978
refl 15939
law 15980
subst 15942 15938 15892 15979 15981
+ 15780 1
+ 5710 128
= 15983 15984
+ 7938 5
+ 15986 1
= 15987 15913
all 15988
spec 23 5708 2057
spec 15989 112 15990
spec 15985 15544 15991
subst 15889 15939 15893 15982 15992
subst 15889 15893 15837 15937 15993
refl 15885
law 15995
subst 15888 15884 15837 15994 15996
+ 15781 1
+ 8509 15983
= 15998 15999
spec 15476 15422 15477
spec 16000 15544 16001
subst 15834 15885 15838 15997 16002
subst 15834 15838 15787 15883 16003
refl 15830
law 16005
subst 15833 15829 15787 16004 16006
+ 15782 1
+ 17 15998
= 16008 16009
spec 15488 15423 15489
spec 16010 15544 16011
subst 15784 15830 15788 16007 16012
subst 15784 15788 15427 15828 16013
+ 15424 14270
+ 15782 15413
= 16016 16008
= 15413 1
* 15536 1
* 15540 5
= 16020 1
* 15535 1
+ 55 16022
* 15539 5
+ 259 16024
= 16025 1
+ 1 16022
+ 5 16024
= 16028 8
= 16024 1
* 8488 1
+ 16031 9025
* 8480 5
+ 16033 6369
= 16034 1
+ 15421 9025
+ 9721 6369
= 16037 15453
refl 16036
law 16039
subst 16038 9025 9017 9030 16040
= 16034 9685
= 16033 1
* 127 9017
* 253 6361
= 16045 1
* 9066 253
* 5708 1
* 5 9025
= 16048 16049
spec 85 127 9022
spec 16050 253 16051
* 8988 253
* 5721 255
= 16054 5701
= 9025 9017
spec 66 127 2057
spec 16056 1 16057
refl 16053
law 16059
subst 16055 8988 9066 16058 16060
= 1 16054
spec 9400 1 9401
spec 8972 253 16063
subst 16062 16053 16044 16064 16060
subst 16046 16053 16047 16061 16065
subst 16046 16047 15421 16052 16066
* 127 9025
* 253 6369
= 16069 9025
refl 16068
law 16071
subst 16070 9025 9017 9030 16072
spec 9895 1 9896
subst 16043 16068 16044 16073 16074
subst 16043 16044 15421 16067 16075
refl 16032
law 16077
subst 16042 16031 15421 16076 16078
subst 16035 16036 15543 16041 16079
* 15539 1
+ 9893 5675
= 16081 16082
* 15686 1
+ 9919 59
= 16084 16085
all 16086
spec 80 8488 2057
spec 16087 253 16088
spec 16083 1 16089
subst 16030 16032 15543 16080 16090
refl 16027
law 16092
subst 16029 16022 15543 16091 16093
+ 1 16024
= 16025 16095
refl 16023
law 16097
subst 16096 55 1 9687 16098
subst 16026 16027 15544 16094 16099
* 15540 1
+ 55 16081
= 16101 16102
spec 7909 15535 7910
spec 16103 1 16104
subst 16021 16023 15544 16100 16105
= 15413 64
subst 16107 13690 15536 15763 15416
subst 16018 16019 15544 16106 16108
refl 16015
law 16110
subst 16017 14270 15544 16109 16111
+ 1 15413
= 15419 16113
= 15410 1
= 15410 10623
= 15409 1
= 15409 70
refl 15406
law 16119
subst 16118 13690 15536 15763 16120
subst 16117 15570 15431 15610 16121
refl 15407
law 16123
subst 16116 15406 15431 16122 16124
subst 16115 15456 15424 15492 16125
+ 15407 14270
refl 16127
law 16128
subst 16114 15407 15424 16126 16129
subst 15420 16015 15779 16112 16130
subst 15420 15779 15427 16014 16131
subst 15420 15427 15400 15778 16132
subst 15412 14270 17 15418 16133
subst 15405 15407 255 15408 16134
mp 15401 15402 16135
intro 16136
mp 15398 2057 16137
intro 16138
gen 16139
mp 15393 2057 16140
intro 16141
dne 16142
mp 15390 2057 16143
intro 16144
gen 16145
mp 801 15385 16146
intro 16147
dne 16148
mp 815 15379 16149
intro 16150
intro 16151
intro 16152
gen 16153
gen 16154
gen 16155
gen 16156
gen 16157
mp 825 15372 16158
intro 16159
+ 10324 17
* 993 16161
+ 112 16162
= 16163 1
* 1 5693
* 112 112
* 17 16166
* 1 16167
+ 17 5693
+ 5 16169
+ 16168 16170
+ 16165 16171
+ 8476 16172
+ 64 16173
* 5 16161
+ 16175 112
* 16176 356
+ 16177 17
= 1 16178
= 16178 1
+ 16168 16169
+ 16165 16181
+ 8476 16182
+ 64 16183
+ 16184 5
* 112 127
* 5 16186
* 127 127
* 112 16188
* 5 16189
+ 112 16186
+ 16190 16191
+ 16187 16192
+ 8522 16193
+ 5691 16194
+ 16195 17
= 16196 1
+ 16183 5
+ 64 16198
+ 16194 17
+ 5691 16200
= 16201 9241
= 16200 1
+ 16182 5
+ 8476 16204
+ 16193 17
+ 8522 16206
= 16207 8551
= 16206 1
+ 16181 5
+ 16165 16210
+ 16192 17
+ 16187 16212
+ 16187 1
= 16213 16214
= 16212 1
+ 16169 5
+ 16168 16217
+ 16191 17
+ 16190 16219
+ 16190 1
= 16220 16221
= 16219 1
+ 5 5693
+ 17 16224
+ 112 25
+ 17 113
= 16226 16227
all 15976
spec 34 17 2057
spec 16229 5 16230
spec 16228 5693 16231
+ 17 9219
+ 16186 17
+ 112 16234
= 16235 113
+ 16186 1
+ 1 16186
= 16237 16238
spec 15 5693 2057
spec 16239 5 16240
refl 16233
law 16242
subst 16236 9219 16224 16241 16243
+ 16191 1
+ 112 16237
= 16245 16246
spec 7984 5693 7985
spec 16247 5 16248
subst 16223 16233 16225 16244 16249
subst 16223 16225 16170 16232 16250
refl 16218
law 16252
subst 16222 16217 16170 16251 16253
+ 16192 1
+ 16190 16245
= 16255 16256
* 253 253
* 127 16258
* 17 16259
+ 16260 5
+ 16261 1
+ 16260 8
= 16262 16263
all 16264
spec 23 16168 2057
spec 16265 16169 16266
spec 16257 5 16267
subst 16216 16218 16171 16254 16268
refl 16211
law 16270
subst 16215 16210 16171 16269 16271
+ 16193 1
+ 16187 16255
= 16273 16274
* 17 8488
+ 16276 5
+ 16277 1
+ 16276 8
= 16278 16279
all 16280
spec 23 16165 2057
spec 16281 16181 16282
spec 16275 5 16283
subst 16209 16211 16172 16272 16284
refl 16205
law 16286
subst 16208 16204 16172 16285 16287
+ 16194 1
+ 8522 16273
= 16289 16290
spec 8927 16182 8928
spec 16291 5 16292
subst 16203 16205 16173 16288 16293
refl 16199
law 16295
subst 16202 16198 16173 16294 16296
+ 16195 1
+ 5691 16289
= 16298 16299
spec 10150 16183 10151
spec 16300 5 16301
subst 16197 16199 16174 16297 16302
= 16178 42
= 16177 1
+ 16165 17
+ 64 16306
+ 51 112
* 16307 16308
+ 16187 112
+ 5691 16310
* 16311 15715
= 16312 1
+ 64 8476
+ 16314 16182
+ 5691 8522
+ 16316 1
+ 5691 8551
= 16317 16318
spec 10150 8476 10151
spec 16319 16182 16320
* 64 16308
* 16306 16308
+ 16322 16323
* 5691 15715
* 16310 15715
+ 16325 16326
= 16327 1
+ 16314 16323
+ 16316 16326
= 16330 16317
= 16326 1
+ 16165 16168
+ 16333 16169
+ 16187 16190
+ 16335 1
+ 16187 16221
= 16336 16337
spec 16281 16168 16282
spec 16338 16169 16339
* 16165 16308
* 17 16308
+ 16341 16342
* 16187 15715
* 112 15715
+ 16344 16345
= 16346 1
+ 16333 16342
+ 16335 16345
= 16349 16336
= 16345 1
+ 15582 5693
* 112 51
+ 16353 16186
= 16354 16238
spec 53 17 2057
refl 16352
law 16357
subst 16355 15582 17 16356 16358
* 112 577
+ 16353 599
= 16360 16361
* 127 8
* 127 5
+ 16364 8988
= 16363 16365
all 16366
spec 74 17 2057
spec 16367 51 16368
spec 16362 112 16369
subst 16351 16352 16169 16359 16370
refl 16348
law 16372
subst 16350 16342 16169 16371 16373
+ 1 16345
= 16346 16375
= 16344 1
* 16165 51
* 16165 112
+ 16378 16379
* 16187 51
* 16187 127
+ 16381 16382
= 16383 1
+ 16165 16379
+ 16187 16382
= 16386 16214
= 16382 1
* 5693 112
* 1 16389
* 16186 127
* 5 16391
= 16392 59
* 16186 1
* 112 8988
= 16394 16395
* 16364 1
* 127 59
= 16397 16398
all 16399
spec 86 17 2057
spec 16400 112 16401
spec 16396 112 16402
refl 16390
law 16404
subst 16393 16389 16167 16403 16405
* 16187 1
* 5 16394
= 16407 16408
spec 85 5693 9022
spec 16409 112 16410
subst 16388 16390 16168 16406 16411
refl 16385
law 16413
subst 16387 16379 16168 16412 16414
+ 1 16382
= 16383 16416
spec 53 16165 2057
refl 16380
law 16419
subst 16417 16378 16165 16418 16420
subst 16384 16385 16333 16415 16421
* 16187 577
+ 16381 16407
= 16423 16424
* 16276 8
* 16276 5
* 16276 1
+ 16427 16428
= 16426 16429
all 16430
spec 74 16165 2057
spec 16431 51 16432
spec 16425 112 16433
subst 16377 16380 16333 16422 16434
refl 16343
law 16436
subst 16376 16341 16333 16435 16437
subst 16347 16348 16334 16374 16438
* 16310 1
+ 16407 599
= 16440 16441
* 16277 1
+ 16428 59
= 16443 16444
all 16445
spec 80 16165 2057
spec 16446 17 16447
spec 16442 16308 16448
subst 16332 16343 16334 16439 16449
subst 16332 16334 16182 16340 16450
refl 16329
law 16452
subst 16331 16323 16182 16451 16453
+ 1 16326
= 16327 16455
= 16325 1
* 64 51
+ 16458 9166
* 5691 51
+ 16460 9169
= 16461 1
+ 64 9166
+ 5691 9169
= 16464 9241
refl 16463
law 16466
subst 16465 9166 8476 9211 16467
+ 1 9169
= 16461 16469
spec 53 64 2057
refl 16459
law 16472
subst 16470 16458 64 16471 16473
subst 16462 16463 16314 16468 16474
* 5691 577
+ 16460 9207
= 16476 16477
spec 10110 51 10111
spec 16478 112 16479
subst 16457 16459 16314 16475 16480
refl 16324
law 16482
subst 16456 16322 16314 16481 16483
subst 16328 16329 16315 16454 16484
* 16311 1
+ 9207 16440
= 16486 16487
spec 9223 16306 9224
spec 16488 16308 16489
subst 16313 16324 16315 16485 16490
subst 16313 16315 16184 16321 16491
* 16307 242
* 16311 356
= 16494 16486
= 356 1
+ 112 51
spec 15955 51 15956
= 1 15737
= 15737 1
s 5348
= 15741 193
add0 112
law 16503
refl 16501
law 16505
subst 16502 5348 112 16504 16506
addS 112 0
law 16508
subst 16500 16501 242 16507 16509
refl 16497
law 16511
subst 16499 16497 242 16510 16512
subst 16496 16497 16308 16498 16513
refl 16493
law 16515
subst 16495 242 16308 16514 16516
* 1 356
= 16177 16518
= 16176 1
+ 64 16165
+ 16521 17
+ 5691 16187
+ 16523 1
+ 5691 16214
= 16524 16525
spec 10150 16165 10151
spec 16526 17 16527
= 16176 13399
= 16175 1
* 1 16224
* 5 25
+ 5691 59
= 16532 16533
spec 73 5 15628
spec 16534 5693 16535
= 16175 59
= 16161 1
= 16161 42
= 8988 9066
spec 66 112 2057
spec 16540 17 16541
refl 781
law 16543
subst 16539 693 5693 16542 16544
subst 16538 9219 16224 16241 16545
refl 784
law 16547
subst 16537 781 16224 16546 16548
subst 16530 16531 16521 16536 16549
refl 785
law 16551
subst 16529 784 16521 16550 16552
subst 16520 16522 16307 16528 16553
refl 786
law 16555
subst 16519 785 16307 16554 16556
subst 16305 16493 16309 16517 16557
subst 16305 16309 16184 16492 16558
refl 787
law 16560
subst 16304 786 16184 16559 16561
subst 16180 16185 16174 16303 16562
subst 16179 787 16174 16563 16561
+ 16168 16224
+ 16165 16565
+ 8476 16566
+ 64 16567
+ 17 16568
+ 17 16186
+ 16190 16570
+ 16187 16571
+ 8522 16572
+ 5691 16573
+ 112 16574
= 16575 1
+ 17 16567
+ 64 16577
+ 112 16573
+ 5691 16579
= 16580 9241
= 16579 1
+ 17 16566
+ 8476 16583
+ 112 16572
+ 8522 16585
= 16586 8551
= 16585 1
+ 17 16565
+ 16165 16589
+ 112 16571
+ 16187 16591
= 16592 16214
= 16591 1
+ 16168 16225
+ 112 16570
+ 16190 16596
= 16597 16221
refl 16595
law 16599
subst 16598 16225 16170 16232 16600
+ 112 16221
+ 16190 113
= 16602 16603
spec 16229 16168 16230
spec 16604 16224 16605
subst 16594 16595 16171 16601 16606
refl 16590
law 16608
subst 16593 16589 16171 16607 16609
+ 112 16214
+ 16187 113
= 16611 16612
spec 16229 16165 16230
spec 16613 16565 16614
subst 16588 16590 16172 16610 16615
refl 16584
law 16617
subst 16587 16583 16172 16616 16618
+ 112 8551
+ 8522 113
= 16620 16621
spec 16229 8476 16230
spec 16622 16566 16623
subst 16582 16584 16173 16619 16624
refl 16578
law 16626
subst 16581 16577 16173 16625 16627
+ 112 9241
+ 5691 113
= 16629 16630
spec 16229 64 16230
spec 16631 16567 16632
subst 16576 16578 16174 16628 16633
= 16163 113
= 16162 1
+ 1 5725
+ 51 16637
* 16638 16224
+ 5 8486
+ 51 16640
* 16641 16570
= 16642 1
+ 8476 16333
+ 64 16644
+ 16224 16645
+ 8522 16335
+ 5691 16647
+ 16570 16648
= 16649 1
+ 16168 5693
+ 16165 16651
+ 8476 16652
+ 64 16653
+ 5 16654
+ 16190 16186
+ 16187 16656
+ 8522 16657
+ 5691 16658
+ 17 16659
= 16660 1
+ 5 16653
+ 64 16662
+ 17 16658
+ 5691 16664
= 16665 9241
= 16664 1
+ 5 16652
+ 8476 16668
+ 17 16657
+ 8522 16670
= 16671 8551
= 16670 1
+ 5 16651
+ 16165 16674
+ 17 16656
+ 16187 16676
= 16677 16214
+ 17 16221
+ 16190 25
= 16679 16680
spec 15810 16168 15811
spec 16681 5693 16682
refl 16675
law 16684
subst 16678 16674 16565 16683 16685
+ 17 16214
+ 16187 25
= 16687 16688
spec 15810 16165 15811
spec 16689 16651 16690
subst 16673 16675 16566 16686 16691
refl 16669
law 16693
subst 16672 16668 16566 16692 16694
+ 17 8551
+ 8522 25
= 16696 16697
spec 15810 8476 15811
spec 16698 16652 16699
subst 16667 16669 16567 16695 16700
refl 16663
law 16702
subst 16666 16662 16567 16701 16703
+ 17 9241
+ 5691 25
= 16705 16706
spec 15810 64 15811
spec 16707 16653 16708
subst 16661 16663 16568 16704 16709
+ 5693 16645
+ 5 16711
+ 16186 16648
+ 17 16713
= 16714 25
= 16713 1
+ 5693 16644
+ 64 16717
+ 16186 16647
+ 5691 16719
= 16720 9241
= 16719 1
+ 5693 16333
+ 8476 16723
+ 16186 16335
+ 8522 16725
= 16726 8551
= 16725 1
+ 5693 16168
+ 16165 16729
+ 16186 16190
+ 16187 16731
= 16732 16214
spec 16239 16168 16240
refl 16730
law 16735
subst 16733 16729 16651 16734 16736
+ 16186 16214
+ 16187 16237
= 16738 16739
+ 8488 8
+ 8488 1
+ 5 16742
= 16741 16743
all 16744
spec 34 5693 2057
spec 16745 16165 16746
spec 16740 16168 16747
subst 16728 16730 16652 16737 16748
refl 16724
law 16750
subst 16727 16723 16652 16749 16751
+ 16186 8551
+ 8522 16237
= 16753 16754
spec 16745 8476 16746
spec 16755 16333 16756
subst 16722 16724 16653 16752 16757
refl 16718
law 16759
subst 16721 16717 16653 16758 16760
+ 16186 9241
+ 5691 16237
= 16762 16763
spec 16745 64 16746
spec 16764 16644 16765
subst 16716 16718 16654 16761 16766
refl 16712
law 16768
subst 16715 16711 16654 16767 16769
+ 16570 1
+ 17 16237
= 16771 16772
spec 15488 5693 15489
spec 16773 16645 16774
subst 16650 16712 16655 16770 16775
subst 16650 16655 16568 16710 16776
* 51 16224
* 16637 16224
+ 16778 16779
* 51 16570
* 16640 16570
+ 16781 16782
= 16783 1
+ 16224 16779
+ 16570 16782
= 16786 16771
= 16782 1
+ 8476 16168
+ 16521 16789
+ 8522 16190
+ 16523 16791
= 16792 1
+ 16165 16789
+ 64 16794
+ 16187 16791
+ 5691 16796
= 16797 9241
+ 16187 8551
+ 8522 16214
= 16799 16800
+ 16276 1
+ 5 16802
= 16279 16803
all 16804
spec 34 16165 2057
spec 16805 8476 16806
spec 16801 16168 16807
refl 16795
law 16809
subst 16798 16794 16644 16808 16810
spec 16526 16789 16527
subst 16793 16795 16645 16811 16812
* 5725 16224
+ 16531 16814
* 5 16570
* 8486 16570
+ 16816 16817
= 16818 1
+ 16521 16814
+ 16523 16817
= 16821 16524
= 16817 1
* 5725 5
* 5725 5693
+ 16824 16825
* 8486 17
* 8486 16186
+ 16827 16828
= 16829 1
+ 8476 16825
+ 8522 16828
= 16832 8551
= 16828 1
* 112 5693
* 1 16835
* 127 16186
* 5 16837
= 16838 59
= 16837 1
* 693 112
* 10324 127
= 16842 9066
refl 16841
law 16844
subst 16843 693 5693 16542 16845
= 1 16842
* 10324 1
* 127 599
= 16848 16849
spec 8973 17 8974
spec 16850 112 16851
subst 16847 16841 16835 16852 16845
subst 16840 16841 16389 16846 16853
subst 16840 16389 16167 16403 16854
refl 16836
law 16856
subst 16839 16835 16167 16855 16857
* 8486 1
* 5 8988
= 16859 16860
spec 85 112 9022
spec 16861 5693 16862
subst 16834 16836 16168 16858 16863
refl 16831
law 16865
subst 16833 16825 16168 16864 16866
+ 1 16828
= 16829 16868
= 16827 1
* 1 148
* 5 146
= 16872 59
spec 16540 5 16541
refl 16871
law 16875
subst 16873 148 8475 16874 16876
spec 16861 5 16862
subst 16870 16871 8476 16877 16878
refl 16826
law 16880
subst 16869 16824 8476 16879 16881
subst 16830 16831 16789 16867 16882
* 8486 25
+ 16827 16859
= 16884 16885
* 5686 8
* 5686 5
* 5686 1
+ 16888 16889
= 16887 16890
all 16891
spec 74 5725 2057
spec 16892 5 16893
spec 16886 5693 16894
subst 16823 16826 16789 16883 16895
refl 16820
law 16897
subst 16822 16814 16789 16896 16898
+ 1 16817
= 16818 16900
refl 16815
law 16902
subst 16901 16531 16521 16536 16903
subst 16819 16820 16790 16899 16904
* 16640 1
+ 59 16859
= 16906 16907
spec 79 5725 15653
spec 16908 16224 16909
subst 16788 16815 16790 16905 16910
subst 16788 16790 16645 16813 16911
refl 16785
law 16913
subst 16787 16779 16645 16912 16914
+ 1 16782
= 16783 16916
= 16781 1
* 51 5693
+ 259 16919
* 51 16186
+ 7845 16921
= 16922 1
+ 5 16919
+ 17 16921
= 16925 25
spec 56 5693 2057
refl 16924
law 16928
subst 16926 16919 5693 16927 16929
+ 1 16921
= 16922 16931
refl 16920
law 16933
subst 16932 259 5 9306 16934
subst 16923 16924 16224 16930 16935
* 51 25
+ 7845 55
= 16937 16938
spec 9143 5 9144
spec 16939 5693 16940
subst 16918 16920 16224 16936 16941
refl 16780
law 16943
subst 16917 16778 16224 16942 16944
subst 16784 16785 16646 16915 16945
* 16641 1
+ 55 16906
= 16947 16948
spec 7909 16637 7910
spec 16949 16224 16950
subst 16643 16780 16646 16946 16951
subst 16643 16646 16568 16777 16952
* 16638 781
* 16641 16161
= 16955 16947
refl 16954
law 16957
subst 16956 781 16224 16546 16958
* 1 16161
= 16162 16960
= 993 1
+ 16637 51
+ 16640 51
= 16964 1
+ 51 5725
+ 1 16966
+ 5 577
= 16968 7545
spec 34 1 2057
spec 33 51 16970
spec 16969 5725 16971
+ 5725 51
+ 1 16973
+ 8486 51
+ 5 16975
= 16976 8
+ 8486 1
+ 1 8486
= 16978 16979
spec 15 5725 2057
spec 16980 51 16981
refl 16974
law 16983
subst 16977 16973 16966 16982 16984
+ 16640 1
+ 5 16978
= 16986 16987
spec 22 5725 15529
spec 16988 51 16989
subst 16965 16974 16967 16985 16990
subst 16965 16967 16638 16972 16991
s 16637
= 1 16964
+ 16637 0
s 16995
+ 16640 0
s 16997
= 16998 193
add0 16637
law 17000
refl 16996
law 17002
subst 16999 16995 16637 17001 17003
addS 16637 0
law 17005
subst 16965 16996 16993 17004 17006
refl 16963
law 17008
subst 16994 16963 16993 17007 17009
= 993 193
= 896 1
* 16308 1
* 15715 5
= 17014 1
+ 55 599
+ 259 16364
= 17017 1
+ 1 599
+ 5 16364
= 17020 8
spec 16540 1 16541
refl 17019
law 17023
subst 17021 599 5725 17022 17024
+ 1 16364
= 17017 17026
refl 17016
law 17028
subst 17027 55 1 9687 17029
subst 17018 17019 16637 17025 17030
* 15715 1
+ 55 8988
= 17032 17033
spec 7909 112 7910
spec 17034 1 17035
subst 17015 17016 16637 17031 17036
= 896 64
refl 648
law 17039
subst 17038 242 16308 16514 17040
subst 17012 17013 16637 17037 17041
refl 780
law 17043
subst 17011 648 16637 17042 17044
subst 16962 16993 16963 17010 17045
subst 16962 16963 16638 16992 17046
refl 782
law 17048
subst 16961 780 16638 17047 17049
subst 16636 16954 16639 16959 17050
subst 16636 16639 16568 16953 17051
refl 783
law 17053
subst 16635 782 16568 17052 17054
subst 16164 16569 16174 16634 17055
subst 16164 16174 787 16564 17056
gen 17057
gen 17058
gen 17059
gen 17060
mp 792 16160 17061
intro 17062
imp 759 14966
all 17064
imp 17065 89
all 17066
imp 17067 89
imp 204 17068
all 17069
spec 17069 1 2057
spec 92 1 2057
mp 92 17071 17072
intro 17073
imp 647 14966
all 17075
imp 17076 89
all 17077
imp 17078 89
imp 234 17079
imp 17069 17080
all 17081
imp 1276 770
all 17083
imp 17084 89
all 17085
imp 17086 89
imp 97 17087
ind 17069
* 6 112
s 17090
* 17091 1
* 280 0
s 17093
= 17092 17094
imp 17095 89
all 17096
imp 17097 89
imp 1276 17098
all 17099
spec 17085 0 2057
spec 181 1 2057
imp 97 186
imp 561 17103
imp 108 2061
imp 247 17105
all 17106
spec 125 193 2057
spec 17107 0 17108
spec 17104 1 17109
mp 1276 17110 2057
mp 97 17111 3285
mp 180 17102 17112
intro 17113
dne 17114
intro 17115
gen 17116
mp 17100 17101 17117
intro 17118
intro 17119
mp 17088 17089 17120
spec 14229 5 14230
mp 102 17122 14232
mp 234 17123 2057
mp 204 2057 17124
* 13721 17
s 17126
= 14976 17127
imp 17128 89
all 17129
imp 17130 89
imp 5132 17131
all 17132
imp 17133 89
all 17134
imp 17135 89
* 720 5
= 17137 15167
imp 17138 89
all 17139
imp 17140 89
imp 17141 89
all 17142
* 849 5
= 17144 15178
imp 17145 89
all 17146
imp 17147 89
imp 17148 89
all 17149
imp 17150 89
imp 5089 17151
imp 4921 17152
imp 13719 17153
imp 2224 17154
imp 13284 13769
imp 590 17156
all 17157
* 1012 5
s 15203
= 17159 17160
imp 17161 89
all 17162
imp 17163 89
imp 17164 89
all 17165
imp 17166 89
imp 234 17167
imp 2134 17168
imp 17158 17169
imp 13765 17170
all 17171
= 577 496
imp 17173 89
all 17174
imp 17175 89
= 59 358
imp 17177 89
all 17178
imp 17179 89
imp 708 17180
imp 590 17181
all 17182
* 1044 5
* 13008 1
s 17185
= 17184 17186
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
all 17191
imp 17192 89
imp 234 17193
imp 252 17194
imp 17183 17195
imp 17176 17196
all 17197
all 17198
spec 736 112 2057
spec 17199 17 17200
spec 17172 17 17201
spec 17155 5 17202
mp 704 17203 2057
mp 715 17204 2057
spec 92 17 2057
mp 4865 17205 17206
mp 1065 17207 2057
= 7 317
imp 17209 89
all 17210
imp 17211 89
* 15308 17
s 17213
= 15340 17214
imp 17215 89
all 17216
imp 17217 89
imp 17212 17218
all 17219
imp 17220 89
all 17221
imp 17222 89
= 7 394
imp 17224 89
all 17225
imp 17226 89
* 13982 1
* 14013 17
s 17229
= 17228 17230
imp 17231 89
all 17232
imp 17233 89
imp 17227 17234
all 17235
imp 17236 89
all 17237
imp 17238 89
* 127 17214
+ 17240 17
* 15308 17241
s 17242
= 15340 17243
imp 17244 89
all 17245
imp 17246 89
imp 17212 17247
all 17248
* 17 15167
+ 17250 1
spec 17237 17251 2057
* 1044 1
= 17253 5
imp 17254 89
all 17255
imp 17256 89
s 15413
* 15025 17258
* 112 17258
+ 17260 5
* 13721 17261
s 17262
= 1 17243
* 15308 1
s 17265
* 127 17266
+ 17267 1
* 15308 17268
s 17269
* 15310 17266
= 17270 17271
* 14013 1
s 17273
* 5 17274
+ 17275 1
* 14013 17276
s 17277
* 14013 5
s 17279
* 17280 17274
= 17278 17281
all 17282
spec 747 13721 2057
spec 17283 112 17284
spec 17272 5 17285
refl 17263
law 17287
subst 17264 17263 17259 17286 17288
imp 3620 89
* 15310 17214
= 15340 17291
imp 17292 89
all 17293
imp 17294 89
* 14013 253
s 17296
= 17253 17297
imp 17298 89
all 17299
imp 17300 89
* 17297 5
= 17253 17302
imp 17303 89
all 17304
imp 17305 89
imp 17301 17306
= 15260 17
imp 17308 89
all 17309
imp 17310 89
= 15260 69
imp 17312 89
all 17313
imp 17314 89
imp 17311 17315
all 17316
* 193 255
s 17318
spec 610 17319 2057
spec 17317 15025 17320
spec 17307 17258 17321
= 7 253
imp 17323 89
all 17324
imp 17325 89
= 17228 17297
imp 17327 89
all 17328
imp 17329 89
imp 15337 17330
spec 17331 1 2057
spec 210 1 2057
spec 209 127 17333
spec 613 1 2057
spec 612 127 17335
mp 17212 17336 2057
mp 4232 17334 17337
mp 17290 17338 2057
mp 17326 17332 17339
mp 15344 17322 17340
mp 17295 2057 17341
intro 17342
* 14013 112
s 17344
* 17297 17345
= 17228 17346
imp 17347 89
all 17348
imp 17349 89
subst 2171 1 127 2057 2176
* 394 358
s 17352
* 17353 1
= 17354 5
imp 17355 89
all 17356
imp 17357 89
* 17258 15025
= 1 17291
* 15310 1
* 1 15310
= 17361 17362
spec 66 15025 2057
spec 17363 17258 17364
refl 17259
law 17366
subst 17360 17259 17359 17365 17367
* 12978 1
= 17369 17214
imp 17370 89
all 17371
imp 17372 89
= 17354 17345
imp 17374 89
all 17375
imp 17376 89
* 17345 5
= 17354 17378
imp 17379 89
all 17380
imp 17381 89
imp 17377 17382
* 497 319
s 17384
* 17385 1
= 17386 17
imp 17387 89
all 17388
imp 17389 89
= 17386 69
imp 17391 89
all 17392
imp 17393 89
imp 17390 17394
all 17395
spec 610 12949 2057
spec 17396 17258 17397
spec 17383 15025 17398
* 12949 17
= 17400 17258
spec 17371 17 2057
mp 17401 17402 2057
intro 17403
mp 17373 17399 17404
subst 17358 17359 17259 17368 17405
subst 17350 127 1 17351 17406
mp 17295 2057 17407
intro 17408
mp 17290 17343 17409
intro 17410
dne 17411
subst 17257 17259 17263 17289 17412
intro 17413
gen 17414
mp 17249 17252 17415
intro 17416
mp 17239 2057 17417
intro 17418
gen 17419
mp 17140 2057 17420
intro 17421
dne 17422
mp 17223 2057 17423
intro 17424
gen 17425
mp 17143 17208 17426
intro 17427
dne 17428
mp 17136 2057 17429
intro 17430
gen 17431
mp 17067 17125 17432
intro 17433
dne 17434
intro 17435
intro 17436
gen 17437
mp 17082 17121 17438
mp 17070 17074 17439
intro 17440
intro 17441
gen 17442
gen 17443
mp 779 17063 17444
intro 17445
s 148
* 17 17447
+ 17448 5
* 112 17449
s 17450
= 17451 1
* 17 17
* 5 17453
* 1 17454
+ 2288 5691
+ 17455 17456
+ 51 17457
s 693
* 17459 17447
= 1 17460
= 17460 1
+ 51 5691
+ 51 2288
* 17463 17464
+ 51 5693
+ 51 8475
* 17466 17467
= 17468 1
+ 17455 5691
+ 17464 17470
* 5 16167
+ 17472 5693
+ 17467 17473
= 17474 1
+ 2288 17470
+ 51 17476
+ 8475 17473
+ 51 17478
= 17479 577
+ 17472 1
+ 8475 17481
+ 8475 1
+ 17472 17483
= 17482 17484
+ 8521 8
+ 8521 1
+ 5 17487
= 17486 17488
all 17489
spec 34 2288 2057
spec 17490 17455 17491
spec 17485 5691 17492
refl 17477
law 17494
subst 17480 17476 17457 17493 17495
+ 17467 1
+ 51 17483
= 17497 17498
spec 7547 2288 7548
spec 17499 17470 17500
subst 17475 17477 17458 17496 17501
* 51 17464
* 5691 17464
+ 17503 17504
* 51 17467
* 5693 17467
+ 17506 17507
= 17508 1
+ 17464 17504
+ 17467 17507
= 17511 17497
= 17507 1
+ 5691 17455
+ 5693 1
+ 1 5693
= 17515 17516
spec 15 5691 2057
spec 17517 17455 17518
* 5691 2288
+ 16460 17520
* 5693 51
* 5693 8475
+ 17522 17523
= 17524 1
+ 5691 17520
+ 5693 17523
= 17527 17515
= 17523 1
* 1 17453
* 5 17530
* 5 16166
* 17 17532
= 17533 1
* 64 17453
spec 9209 17453 9210
* 59 17453
* 69 16166
* 1 16166
= 17538 17539
refl 17537
law 17541
subst 17540 59 64 2291 17542
= 1 17538
spec 84 17453 9256
subst 17544 17537 17531 17545 17542
subst 17534 17537 17535 17543 17546
subst 17534 17535 17455 17536 17547
* 17 2288
* 5 17549
* 112 8475
* 17 17551
= 17552 70
= 17551 1
* 2288 17
* 8475 1
* 5 599
= 17556 17557
spec 85 17 9022
spec 17558 17 17559
* 70 17
* 148 112
= 17562 5725
spec 5748 1 5749
refl 17561
law 17565
subst 17563 70 2288 17564 17566
= 1 17562
spec 16400 1 16401
spec 5716 17 17569
subst 17568 17561 17549 17570 17566
subst 17554 17561 17555 17567 17571
subst 17554 17555 17530 17560 17572
refl 17550
law 17574
subst 17553 17549 17530 17573 17575
spec 5759 2288 5760
subst 17529 17550 17531 17576 17577
subst 17529 17531 17455 17548 17578
refl 17526
law 17580
subst 17528 17520 17455 17579 17581
+ 1 17523
= 17524 17583
spec 53 5691 2057
refl 17521
law 17586
subst 17584 16460 5691 17585 17587
subst 17525 17526 17514 17582 17588
* 5693 577
+ 17522 5757
= 17590 17591
* 16186 8
* 16186 5
+ 17594 16394
= 17593 17595
all 17596
spec 74 5691 2057
spec 17597 51 17598
spec 17592 2288 17599
subst 17513 17521 17514 17589 17600
subst 17513 17514 17470 17519 17601
refl 17510
law 17603
subst 17512 17504 17470 17602 17604
+ 1 17507
= 17508 17606
= 17506 1
* 51 51
* 51 2288
+ 17609 17610
* 51 8475
+ 17609 17612
= 17613 1
+ 51 17610
+ 51 17612
= 17616 577
spec 56 2288 2057
refl 17615
law 17619
subst 17617 17610 2288 17618 17620
+ 1 17612
= 17613 17622
spec 56 51 2057
refl 17611
law 17625
subst 17623 17609 51 17624 17626
subst 17614 17615 17464 17621 17627
* 51 577
+ 17609 55
= 17629 17630
spec 9143 51 9144
spec 17631 2288 17632
subst 17608 17611 17464 17628 17633
refl 17505
law 17635
subst 17607 17503 17464 17634 17636
subst 17509 17510 17471 17605 17637
* 17466 1
+ 55 5757
= 17639 17640
spec 7909 5691 7910
spec 17641 17464 17642
subst 17469 17505 17471 17638 17643
subst 17469 17471 17458 17502 17644
* 17463 738
* 17466 17447
= 17647 17639
= 17447 1
+ 2288 51
+ 1 8475
= 17483 17651
spec 15 2288 2057
spec 17652 51 17653
s 2288
+ 8475 51
= 1 17656
= 17656 1
+ 2288 0
s 17659
+ 8475 0
s 17661
= 17662 193
add0 2288
law 17664
refl 17660
law 17666
subst 17663 17659 2288 17665 17667
addS 2288 0
law 17669
subst 17658 17660 17655 17668 17670
refl 17650
law 17672
subst 17657 17650 17655 17671 17673
= 17447 193
refl 738
law 17676
subst 17675 70 2288 17564 17677
subst 17649 17655 17650 17674 17678
subst 17649 17650 17464 17654 17679
refl 17646
law 17681
subst 17648 738 17464 17680 17682
* 1 17447
= 17460 17684
= 17459 1
+ 5691 51
spec 17517 51 17518
s 5691
+ 5693 51
= 1 17690
= 17690 1
+ 5691 0
s 17693
+ 5693 0
s 17695
= 17696 193
add0 5691
law 17698
refl 17694
law 17700
subst 17697 17693 5691 17699 17701
addS 5691 0
law 17703
subst 17692 17694 17689 17702 17704
refl 17687
law 17706
subst 17691 17687 17689 17705 17707
= 17459 193
refl 743
law 17710
subst 17709 69 5691 5750 17711
subst 17686 17689 17687 17708 17712
subst 17686 17687 17463 17688 17713
refl 744
law 17715
subst 17685 743 17463 17714 17716
subst 17462 17646 17465 17683 17717
subst 17462 17465 17458 17645 17718
subst 17461 744 17458 17719 17716
+ 17457 51
+ 8475 5693
+ 17472 17722
+ 17723 51
= 17724 1
+ 51 17456
+ 17455 17726
+ 17472 577
+ 51 17481
= 17728 17729
* 17 16189
+ 17731 8
+ 17731 1
+ 5 17733
= 17732 17734
all 17735
spec 34 17455 2057
spec 17736 51 17737
spec 17730 17456 17738
+ 17456 51
+ 17455 17740
+ 17722 51
+ 17472 17742
= 17743 17481
= 17742 1
+ 2288 17463
+ 8475 577
= 17747 17498
spec 17490 51 17491
spec 17748 5691 17749
+ 2288 17687
+ 8475 17690
= 17752 17483
refl 17751
law 17754
subst 17753 17687 17463 17688 17755
+ 17722 1
+ 8475 17515
= 17757 17758
+ 8521 5
+ 17760 1
= 17761 17486
all 17762
spec 23 2288 2057
spec 17763 5691 17764
spec 17759 51 17765
subst 17745 17751 17746 17756 17766
subst 17745 17746 17726 17750 17767
refl 17741
law 17769
subst 17744 17740 17726 17768 17770
+ 17723 1
+ 17472 17757
= 17772 17773
+ 17731 5
+ 17775 1
= 17776 17732
all 17777
spec 23 17455 2057
spec 17778 17456 17779
spec 17774 51 17780
subst 17725 17741 17727 17771 17781
subst 17725 17727 17458 17739 17782
s 17457
= 1 17724
+ 17457 0
s 17786
+ 17723 0
s 17788
= 17789 193
add0 17457
law 17791
refl 17787
law 17793
subst 17790 17786 17457 17792 17794
addS 17457 0
law 17796
subst 17725 17787 17784 17795 17797
refl 17721
law 17799
subst 17785 17721 17784 17798 17800
= 17451 193
= 17450 1
* 1 5691
+ 17804 5
+ 1 17805
* 17 17806
* 5 5693
+ 17808 17
+ 5 17809
* 112 17810
= 17811 1
* 17 17805
+ 70 17813
* 112 17809
+ 148 17815
= 17816 1
+ 2288 17813
+ 8475 17815
= 17819 17483
= 17815 1
* 17 17804
+ 17822 69
* 112 17808
+ 17824 693
= 17825 1
+ 17455 69
+ 17472 693
= 17828 17481
refl 17827
law 17830
subst 17829 69 5691 5750 17831
+ 1 693
= 17825 17833
= 17824 1
* 17 5691
* 1 17836
* 5 16835
= 17838 59
= 16835 1
* 5691 17
spec 5759 17 5760
* 69 17
= 16841 5725
refl 17843
law 17845
subst 17844 69 5691 5750 17846
= 1 16841
* 693 1
* 112 70
= 17849 17850
spec 16400 5 16401
spec 17851 17 17852
subst 17848 17843 17836 17853 17846
subst 17840 17843 17841 17847 17854
subst 17840 17841 17454 17842 17855
refl 17837
law 17857
subst 17839 17836 17454 17856 17858
* 2288 5691
spec 17558 5691 17559
* 70 5691
* 148 5693
= 17863 16165
refl 17862
law 17865
subst 17864 70 2288 17564 17866
= 1 17863
spec 5716 5691 17569
subst 17868 17862 17822 17869 17866
subst 17835 17862 17860 17867 17870
subst 17835 17860 17837 17861 17871
subst 17835 17837 17455 17859 17872
refl 17823
law 17874
subst 17834 17822 17455 17873 17875
subst 17826 17827 17470 17832 17876
+ 17808 1
* 112 17878
+ 17824 599
= 17879 17880
spec 16367 17804 16368
spec 17881 5 17882
subst 17821 17823 17470 17877 17883
refl 17818
law 17885
subst 17820 17813 17470 17884 17886
+ 1 17815
= 17816 17888
refl 17814
law 17890
subst 17889 70 2288 17564 17891
subst 17817 17818 17476 17887 17892
spec 16367 1 16368
spec 9668 17805 17894
subst 17812 17814 17476 17893 17895
subst 17812 17476 17457 17493 17896
= 17450 599
= 17449 1
+ 17805 1
+ 17809 5
= 17901 1
+ 17804 13
+ 17808 8
+ 5 17878
= 17904 17905
* 17 16186
+ 17907 8
+ 17907 1
+ 5 17909
= 17908 17910
all 17911
spec 34 17804 2057
spec 17912 1 17913
spec 17906 5 17914
+ 17804 8
+ 17808 18
= 17917 17878
refl 17916
law 17919
subst 17918 8 13 15768 17920
+ 17809 1
+ 17808 25
= 17922 17923
+ 17907 5
+ 17925 1
= 17926 17908
all 17927
spec 23 17804 2057
spec 17928 5 17929
spec 17924 1 17930
subst 17902 17916 17903 17921 17931
subst 17902 17903 17806 17915 17932
= 17449 13
= 17448 1
* 5 17464
* 17 17467
= 17937 1
+ 5 17804
spec 14939 17804 14940
* 5 2288
+ 5602 17941
* 17 8475
+ 15582 17943
= 17944 1
+ 5 17941
+ 17 17943
= 17947 25
= 17943 1
* 64 17
spec 9209 17 9210
* 59 17
* 69 112
= 17953 5725
refl 17952
law 17955
subst 17954 59 64 2291 17956
= 1 17953
spec 84 17 9256
subst 17958 17952 17941 17959 17956
subst 17949 17952 17950 17957 17960
subst 17949 17950 17804 17951 17961
refl 17946
law 17963
subst 17948 17941 17804 17962 17964
+ 1 17943
= 17944 17966
refl 17942
law 17968
subst 17967 5602 5 15600 17969
subst 17945 17946 17939 17965 17970
spec 15607 2288 15608
subst 17938 17942 17939 17971 17972
subst 17938 17939 17805 17940 17973
= 17448 70
refl 739
law 17976
subst 17975 738 17464 17680 17977
subst 17935 17936 17805 17974 17978
refl 740
law 17980
subst 17934 739 17805 17979 17981
subst 17899 17900 17806 17933 17982
refl 741
law 17984
subst 17898 740 17806 17983 17985
subst 17803 17807 17457 17897 17986
refl 742
law 17988
subst 17802 741 17457 17987 17989
subst 17452 17784 17721 17801 17990
subst 17452 17721 17458 17783 17991
subst 17452 17458 744 17720 17992
gen 17993
gen 17994
gen 17995
mp 748 17446 17996
intro 17997
* 12339 5
* 12949 1
s 18000
= 17999 18001
imp 18002 89
all 18003
imp 18004 89
imp 18005 89
all 18006
imp 18007 89
= 58 253
imp 18009 89
all 18010
spec 13718 193 2057
spec 581 1 2057
mp 581 18012 18013
imp 963 186
imp 13585 18015
spec 17107 17 17108
spec 18016 112 18017
+ 193 5
= 18019 17
spec 757 5 2057
+ 6 17
= 18022 1
+ 51 13
+ 168 5
= 1 18025
= 18025 1
+ 51 17
+ 18028 5
= 18029 1
+ 51 18
= 18031 577
refl 7545
law 18033
subst 18032 8 13 15768 18034
+ 18028 1
+ 51 25
= 18036 18037
spec 7547 5 7548
spec 18038 1 18039
subst 18030 7545 18024 18035 18040
= 18025 13
= 168 1
+ 5 51
spec 14939 51 14940
+ 17 51
= 1 18046
= 18046 1
s 5338
s 5340
= 18050 193
refl 18049
law 18052
subst 18051 5338 5 5597 18053
addS 5 0
law 18055
subst 18048 18049 6 18054 18056
refl 18044
law 18058
subst 18047 18044 6 18057 18059
subst 18043 18044 7543 18045 18060
refl 7
law 18062
subst 18042 6 7543 18061 18063
subst 18027 7544 18024 18041 18064
subst 18026 7 18024 18065 18063
+ 577 5
spec 7547 1 7548
spec 7546 5 18068
= 18022 42
= 6 1
+ 1 51
spec 15 1 2057
spec 14 51 18073
= 1 18044
= 18044 1
+ 1 0
s 18077
= 18049 193
add0 1
law 18080
refl 18078
law 18082
subst 18079 18077 1 18081 18083
addS 1 0
law 18085
subst 18076 18078 193 18084 18086
refl 18072
law 18088
subst 18075 18072 193 18087 18089
subst 18071 18072 577 18074 18090
refl 18019
law 18092
subst 18070 193 577 18091 18093
subst 18023 18067 18024 18069 18094
subst 18023 18024 7 18066 18095
subst 18023 7 17 2057 18096
mp 18020 18021 18097
intro 18098
mp 759 18018 18099
mp 1774 18100 2057
mp 5089 18014 18101
* 13864 5
s 17369
= 18103 18104
imp 18105 89
all 18106
imp 18107 89
imp 18108 89
all 18109
imp 18110 89
* 12339 1
* 12338 12338
* 12338 18113
s 18114
= 18112 18115
imp 18116 89
all 18117
= 577 12338
imp 18119 89
all 18120
imp 18121 89
spec 691 716 2057
spec 6528 253 6529
mp 6518 18124 6531
mp 13765 18125 2057
mp 18122 18123 18126
* 317 358
s 18128
* 18129 5
s 17354
= 18130 18131
imp 18132 89
all 18133
imp 18134 89
imp 18135 89
all 18136
imp 18137 89
* 356 17
* 356 13863
* 18139 18140
+ 18141 5
* 13864 18142
= 18143 18104
imp 18144 89
all 18145
imp 18146 89
* 242 12338
* 10594 18148
+ 18149 1
spec 18136 18150 2057
* 12339 18150
* 12949 18149
s 18153
= 18152 18154
spec 18145 18149 2057
= 18143 1
* 12339 18149
+ 18158 18112
* 13864 18141
+ 18160 18103
= 18161 1
+ 18158 18115
* 13863 13863
* 13863 18164
s 18165
+ 18160 18166
= 18167 1
* 848 18149
s 18169
+ 18158 18170
* 12887 18141
s 18172
+ 18160 18173
= 18174 1
+ 12339 848
* 18176 18149
s 18177
+ 13864 12887
* 18179 18141
s 18180
* 1 18141
s 18182
= 18181 18183
= 1 12978
= 12978 1
+ 242 168
* 18187 255
s 18188
+ 356 242
* 18190 496
s 18191
= 18192 1
+ 12338 848
s 18194
= 1 18179
+ 13864 1
+ 13863 1
s 18198
= 18197 18199
spec 11 12338 2057
spec 18200 848 18201
refl 18176
law 18203
subst 18196 18176 18195 18202 18204
= 18192 193
* 18190 1
+ 899 648
= 18207 18208
+ 317 5
* 18210 1
+ 6660 59
= 18211 18212
all 18213
spec 80 242 2057
spec 18214 168 18215
spec 18209 255 18216
refl 18189
law 18218
subst 18206 18188 18194 18217 18219
subst 18193 18195 18176 18205 18220
s 6341
= 12978 18222
s 1497
= 1 18190
addS 242 17
law 18226
refl 18187
law 18228
subst 18225 18187 18224 18227 18229
= 317 193
+ 356 112
= 1 18232
refl 1497
law 18234
subst 18233 1497 127 2057 18235
refl 356
law 18237
subst 18231 127 1497 18236 18238
subst 15736 18224 18187 18230 18239
refl 12949
law 18241
subst 18223 356 18187 18240 18242
subst 18186 18189 18176 18221 18243
subst 18185 12949 18176 18244 18242
refl 18178
law 18246
subst 18184 18176 12949 18245 18247
+ 18158 18169
s 18249
+ 18160 18172
s 18251
= 18252 193
= 1 18180
* 18179 1
* 13864 1
* 12887 1
+ 18256 18257
= 18255 18258
+ 18129 5
* 18260 1
* 18129 1
+ 18262 59
= 18261 18263
all 18264
spec 80 12339 2057
spec 18265 848 18266
spec 18259 18149 18267
refl 18177
law 18269
subst 18254 18177 18249 18268 18270
refl 18250
law 18272
subst 18253 18249 18177 18271 18273
addS 18158 18169
law 18275
subst 18175 18250 18178 18274 18276
subst 18175 18178 18154 18248 18277
+ 18160 193
= 18167 18279
= 1 18172
= 18172 1
* 168 10594
* 255 18148
* 18283 18284
* 496 18140
* 1 18286
= 18287 18165
* 242 18139
= 1 18289
= 18289 1
* 242 294
* 356 12103
= 18293 899
refl 18292
law 18295
subst 18294 294 255 2057 18296
+ 17808 8475
+ 5691 18298
+ 5 18299
= 1 18293
= 18293 1
+ 5 5691
* 16308 18303
* 15715 16169
= 18305 1
+ 18303 18298
+ 16169 1
+ 17 17515
= 18308 18309
spec 15488 5691 15489
spec 18310 18298 18311
* 51 18303
* 112 18303
+ 18313 18314
* 51 16169
* 127 16169
+ 18316 18317
= 18318 1
+ 18303 18314
+ 16169 18317
= 18321 18308
= 18317 1
+ 8475 17808
+ 1 8521
= 17487 18325
spec 15 8475 2057
spec 18326 17808 18327
* 112 5691
+ 148 18329
* 127 5693
+ 146 18331
= 18332 1
+ 8475 18329
+ 8521 18331
= 18335 17487
= 18331 1
* 5 693
* 17 10324
= 18339 70
refl 18338
law 18341
subst 18340 693 5693 16542 18342
* 8475 17
* 8521 1
* 17 8988
= 18345 18346
spec 5717 112 5718
spec 18347 17 18348
* 148 17
* 146 112
= 18351 5725
refl 18350
law 18353
subst 18352 148 8475 16874 18354
= 1 18351
* 146 1
* 127 70
= 18357 18358
spec 8973 5 8974
spec 18359 17 18360
subst 18356 18350 18329 18361 18354
subst 18337 18350 18344 18355 18362
subst 18337 18344 18338 18349 18363
subst 18337 18338 17808 18343 18364
refl 18334
law 18366
subst 18336 18329 17808 18365 18367
+ 1 18331
= 18332 18369
refl 18330
law 18371
subst 18370 148 8475 16874 18372
subst 18333 18334 18324 18368 18373
* 127 25
+ 146 8988
= 18375 18376
* 253 8
+ 5721 9025
= 18378 18379
all 18380
spec 74 112 2057
spec 18381 5 18382
spec 18377 5691 18383
subst 18323 18330 18324 18374 18384
subst 18323 18324 18298 18328 18385
refl 18320
law 18387
subst 18322 18314 18298 18386 18388
+ 1 18317
= 18318 18390
= 18316 1
* 51 5691
+ 259 18393
+ 7845 16919
= 18395 1
+ 5 18393
+ 17 16919
= 18398 25
spec 56 5691 2057
refl 18397
law 18401
subst 18399 18393 5691 18400 18402
+ 1 16919
= 18395 18404
refl 18394
law 18406
subst 18405 259 5 9306 18407
subst 18396 18397 18303 18403 18408
spec 16939 5691 16940
subst 18392 18394 18303 18409 18410
refl 18315
law 18412
subst 18391 18313 18303 18411 18413
subst 18319 18320 18307 18389 18414
spec 17034 18303 17035
subst 18306 18315 18307 18415 18416
subst 18306 18307 18300 18312 18417
* 16308 294
* 15715 12103
= 18420 17032
= 12103 1
* 18028 5
* 16308 17
= 18424 1
+ 259 69
+ 7845 693
= 18427 1
+ 5 69
+ 17 693
= 18430 25
refl 18429
law 18432
subst 18431 69 5691 5750 18433
= 18427 17833
refl 18426
law 18436
subst 18435 259 5 9306 18437
subst 18428 18429 18303 18434 18438
= 17013 17016
spec 7909 17 7910
spec 18440 5 18441
subst 18425 18426 18303 18439 18442
= 12103 2288
= 242 1
spec 13400 51 13401
= 1 16497
= 16497 1
= 16501 193
add0 17
law 18450
refl 18050
law 18452
subst 18449 5340 17 18451 18453
addS 17 0
law 18455
subst 18448 18050 168 18454 18456
refl 18046
law 18458
subst 18447 18046 168 18457 18459
subst 18445 18046 18028 18446 18460
refl 294
law 18462
subst 18444 168 18028 18461 18463
subst 18422 18423 18303 18443 18464
refl 18419
law 18466
subst 18421 294 18303 18465 18467
* 1 12103
= 18293 18469
subst 18470 242 16308 16514 18296
subst 18302 18419 18304 18468 18471
subst 18302 18304 18300 18418 18472
subst 18301 18292 18300 18473 18296
+ 5 8475
* 18028 18475
+ 17 8521
* 16308 18477
= 18478 1
+ 5691 17808
+ 18475 18480
+ 5693 17907
+ 18477 18482
= 18483 1
+ 8475 18480
+ 5 18485
+ 8521 18482
+ 17 18487
= 18488 25
= 18487 1
+ 5691 18324
+ 8521 17907
+ 5693 18492
= 18493 17515
refl 18491
law 18495
subst 18494 18324 18298 18328 18496
+ 8521 17515
+ 5693 17487
= 18498 18499
+ 8477 8
+ 8477 1
+ 5 18502
= 18501 18503
all 18504
spec 34 8475 2057
spec 18505 5691 18506
spec 18500 17808 18507
subst 18490 18491 18299 18497 18508
refl 18486
law 18510
subst 18489 18485 18299 18509 18511
+ 18477 1
+ 17 17487
= 18513 18514
spec 15488 8475 15489
spec 18515 18480 18516
subst 18484 18486 18300 18512 18517
* 51 18475
* 17 18475
+ 18519 18520
* 51 18477
* 112 18477
+ 18522 18523
= 18524 1
+ 18475 18520
+ 18477 18523
= 18527 18513
= 18523 1
+ 69 17943
* 112 8521
+ 693 18531
= 18532 1
+ 5691 17943
+ 5693 18531
= 18535 17515
= 18531 1
* 5691 112
spec 5759 112 5760
* 693 127
= 18540 9066
refl 17953
law 18542
subst 18541 69 5691 5750 18543
= 1 18540
spec 17851 112 17852
subst 18545 17953 17943 18546 18543
subst 18537 17953 18538 18544 18547
subst 18537 18538 17808 18539 18548
refl 18534
law 18550
subst 18536 17943 17808 18549 18551
+ 1 18531
= 18532 18553
refl 18530
law 18555
subst 18554 69 5691 5750 18556
subst 18533 18534 18480 18552 18557
* 112 25
+ 693 599
= 18559 18560
spec 16367 5 16368
spec 18561 8475 18562
subst 18529 18530 18480 18558 18563
refl 18526
law 18565
subst 18528 18520 18480 18564 18566
+ 1 18523
= 18524 18568
= 18522 1
+ 259 17612
* 51 8521
+ 7845 18572
= 18573 1
+ 5 17612
+ 17 18572
= 18576 25
spec 56 8475 2057
refl 18575
law 18579
subst 18577 17612 8475 18578 18580
+ 1 18572
= 18573 18582
refl 18571
law 18584
subst 18583 259 5 9306 18585
subst 18574 18575 18475 18581 18586
spec 16939 8475 16940
subst 18570 18571 18475 18587 18588
refl 18521
law 18590
subst 18569 18519 18475 18589 18591
subst 18525 18526 18481 18567 18592
spec 18440 18475 18441
subst 18479 18521 18481 18593 18594
subst 18479 18481 18300 18518 18595
* 18028 10594
* 16308 18139
= 18598 17013
= 18139 1
* 16308 5
* 15715 17
= 18602 1
+ 259 148
+ 7845 146
= 18605 1
+ 5 148
+ 17 146
= 18608 25
refl 18607
law 18610
subst 18609 148 8475 16874 18611
+ 1 146
= 18605 18613
refl 18604
law 18615
subst 18614 259 5 9306 18616
subst 18606 18607 18475 18612 18617
spec 17034 5 17035
subst 18603 18604 18475 18618 18619
= 18139 2288
refl 10594
law 18622
subst 18621 242 16308 16514 18623
subst 18600 18601 18475 18620 18624
refl 18597
law 18626
subst 18599 10594 18475 18625 18627
* 1 18139
= 18289 18629
refl 18283
law 18631
subst 18630 168 18028 18461 18632
subst 18291 18597 18476 18628 18633
subst 18291 18476 18300 18596 18634
subst 18291 18300 18292 18474 18635
subst 18291 18292 12338 18297 18636
subst 18290 18283 12338 18637 18632
* 13863 1
= 18639 18165
= 1 18286
= 18286 1
* 255 242
* 18643 12338
* 496 356
* 18645 13863
* 1 13863
= 18646 18647
spec 6355 242 6356
refl 18644
law 18650
subst 18648 18643 12338 18649 18651
= 1 18646
* 18645 1
* 496 899
= 18654 18655
spec 6386 242 6387
spec 18656 12338 18657
subst 18653 18644 18284 18658 18651
subst 18642 18644 18113 18652 18659
refl 18284
law 18661
subst 18641 18284 18113 18660 18662
refl 18114
law 18664
subst 18640 18113 18284 18663 18665
subst 18288 12338 18283 18638 18666
* 18139 1
* 12887 18668
* 18289 5674
= 18669 18670
* 12933 59
* 896 9521
= 18672 18673
all 18674
* 7820 59
* 1418 70
= 18676 18677
all 18678
all 18679
spec 699 168 2057
spec 18680 255 18681
spec 18675 10594 18682
spec 18671 18148 18683
subst 18282 18285 18114 18667 18684
refl 18169
law 18686
subst 18281 18169 18114 18685 18687
refl 18163
law 18689
subst 18280 18114 18169 18688 18690
subst 18168 18171 18154 18278 18691
+ 18160 1
= 18161 18693
refl 18159
law 18695
subst 18694 18112 18115 2057 18696
subst 18162 18163 18154 18692 18697
+ 18141 1
* 13864 18699
+ 18160 18256
= 18700 18701
* 18129 8
+ 18130 18262
= 18703 18704
all 18705
spec 74 12339 2057
spec 18706 18149 18707
spec 18702 1 18708
subst 18157 18159 18154 18698 18709
mp 18155 18156 18710
intro 18711
mp 18147 18151 18712
intro 18713
mp 18138 2057 18714
intro 18715
gen 18716
mp 18118 18127 18717
intro 18718
dne 18719
mp 18111 2057 18720
intro 18721
gen 18722
mp 18011 18102 18723
intro 18724
dne 18725
mp 18008 2057 18726
intro 18727
gen 18728
mp 233 2057 18729
intro 18730
dne 18731
intro 18732
intro 18733
intro 18734
intro 18735
gen 18736
gen 18737
gen 18738
gen 18739
mp 737 17998 18740
intro 18741
* 10324 69
= 18743 1
* 112 83
* 112 69
* 127 18746
= 18747 1
* 112 9208
* 146 148
= 1 18750
spec 18359 70 18360
refl 695
law 18753
subst 18751 695 18749 18752 18754
= 18747 8988
= 18746 1
* 17 148
= 1 18758
= 18758 1
= 18758 70
refl 9208
law 18762
subst 18761 70 2288 17564 18763
subst 18760 17941 17804 17962 18764
subst 18759 9208 17804 18765 18763
* 17 64
= 18329 1
* 1 69
= 18338 59
refl 18769
law 18771
subst 18770 69 5691 5750 18772
* 2288 5
spec 17558 5 17559
* 70 5
= 18350 2288
refl 18776
law 18778
subst 18777 70 2288 17564 18779
= 1 18350
spec 5716 5 17569
subst 18781 18776 18767 18782 18779
subst 18768 18776 18774 18780 18783
subst 18768 18774 18769 18775 18784
subst 18768 18769 17804 18773 18785
= 18746 599
refl 83
law 18788
subst 18787 59 64 2291 18789
subst 18757 18767 17804 18786 18790
subst 18757 17804 9208 18766 18791
refl 18745
law 18793
subst 18756 83 9208 18792 18794
subst 18748 18749 695 18755 18795
spec 16850 59 16851
subst 18744 18745 695 18796 18797
gen 18798
gen 18799
gen 18800
gen 18801
mp 700 18742 18802
intro 18803
spec 682 1 2057
mp 590 18805 2057
* 17 17453
s 18807
= 1445 18808
imp 18809 89
all 18810
imp 18811 89
s 59
* 6 18813
= 18814 686
spec 18810 18813 2057
s 64
* 193 18817
* 1 1
* 1 18819
s 18820
= 18818 18821
subst 4856 5 193 2057 5118
* 6 5
s 18824
* 12575 18825
= 18826 1
+ 18819 18820
+ 18819 18828
+ 18819 18829
+ 1 18830
+ 1 18831
+ 1 18832
+ 51 18833
+ 51 18834
* 193 193
* 193 18836
s 18837
* 6 6
* 6 18839
s 18840
= 1 18841
= 18841 1
+ 18834 51
+ 684 685
+ 684 18845
+ 684 18846
+ 5 18847
+ 5 18848
+ 5 18849
+ 51 18850
+ 18851 51
= 18852 1
+ 18833 51
+ 51 18854
+ 18850 51
+ 51 18856
= 18857 577
= 18856 1
+ 51 18832
+ 1 18860
spec 16969 18832 16971
+ 18832 51
+ 1 18863
+ 18849 51
+ 5 18865
= 18866 8
= 18865 1
+ 51 18831
+ 1 18869
spec 16969 18831 16971
+ 18831 51
+ 1 18872
+ 18848 51
+ 5 18874
= 18875 8
= 18874 1
+ 51 18830
+ 1 18878
spec 16969 18830 16971
+ 18830 51
+ 1 18881
+ 18847 51
+ 5 18883
= 18884 8
= 18883 1
+ 51 18829
+ 18819 18887
+ 684 577
+ 684 1
+ 51 18890
= 18889 18891
+ 17453 8
+ 17453 1
+ 5 18894
= 18893 18895
all 18896
spec 34 18819 2057
spec 18897 51 18898
spec 18892 18829 18899
+ 18829 51
+ 18819 18901
+ 18846 51
+ 684 18903
= 18904 18890
= 18903 1
+ 51 18828
+ 18819 18907
spec 18892 18828 18899
+ 18828 51
+ 18819 18910
+ 18845 51
+ 684 18912
= 18913 18890
= 18912 1
+ 51 18820
+ 18819 18916
spec 18892 18820 18899
+ 18820 51
+ 18819 18919
+ 685 51
+ 684 18921
= 18922 18890
+ 685 1
+ 1 685
= 18924 18925
spec 15 18820 2057
spec 18926 51 18927
refl 18920
law 18929
subst 18923 18919 18916 18928 18930
+ 18845 1
+ 684 18924
= 18932 18933
+ 17453 5
+ 18935 1
= 18936 18893
all 18937
spec 23 18819 2057
spec 18938 18820 18939
spec 18934 51 18940
subst 18915 18920 18917 18931 18941
subst 18915 18917 18907 18918 18942
refl 18911
law 18944
subst 18914 18910 18907 18943 18945
+ 18846 1
+ 684 18932
= 18947 18948
spec 18938 18828 18939
spec 18949 51 18950
subst 18906 18911 18908 18946 18951
subst 18906 18908 18887 18909 18952
refl 18902
law 18954
subst 18905 18901 18887 18953 18955
+ 18847 1
+ 684 18947
= 18957 18958
spec 18938 18829 18939
spec 18959 51 18960
subst 18886 18902 18888 18956 18961
subst 18886 18888 18878 18900 18962
refl 18882
law 18964
subst 18885 18881 18878 18963 18965
+ 18848 1
+ 5 18957
= 18967 18968
spec 22 18830 15529
spec 18969 51 18970
subst 18877 18882 18879 18966 18971
subst 18877 18879 18869 18880 18972
refl 18873
law 18974
subst 18876 18872 18869 18973 18975
+ 18849 1
+ 5 18967
= 18977 18978
spec 22 18831 15529
spec 18979 51 18980
subst 18868 18873 18870 18976 18981
subst 18868 18870 18860 18871 18982
refl 18864
law 18984
subst 18867 18863 18860 18983 18985
+ 18850 1
+ 5 18977
= 18987 18988
spec 22 18832 15529
spec 18989 51 18990
subst 18859 18864 18861 18986 18991
subst 18859 18861 18834 18862 18992
refl 18855
law 18994
subst 18858 18854 18834 18993 18995
+ 18851 1
+ 51 18987
= 18997 18998
spec 7547 18833 7548
spec 18999 51 19000
subst 18853 18855 18835 18996 19001
s 18834
= 1 18852
+ 18834 0
s 19005
+ 18851 0
s 19007
= 19008 193
add0 18834
law 19010
refl 19006
law 19012
subst 19009 19005 18834 19011 19013
addS 18834 0
law 19015
subst 18853 19006 19003 19014 19016
refl 18844
law 19018
subst 19004 18844 19003 19017 19019
= 18841 193
= 18840 1
+ 1 18819
+ 1 19023
+ 51 19024
* 577 19025
+ 5 684
+ 5 19027
+ 51 19028
* 7543 19029
= 19030 1
+ 1 18829
+ 19025 19032
+ 5 18846
+ 19029 19034
= 19035 1
+ 19024 19032
+ 51 19037
+ 19028 19034
+ 51 19039
= 19040 577
= 19039 1
+ 19023 19032
+ 1 19043
+ 19027 19034
+ 5 19045
= 19046 8
= 19045 1
+ 18819 19032
+ 1 19049
+ 684 19034
+ 5 19051
= 19052 8
+ 684 8
+ 5 18890
= 19054 19055
spec 18897 1 18898
spec 19056 18829 19057
refl 19050
law 19059
subst 19053 19049 18831 19058 19060
+ 19027 1
= 19062 19055
spec 22 18819 15529
spec 19063 19032 19064
subst 19048 19050 18832 19061 19065
refl 19044
law 19067
subst 19047 19043 18832 19066 19068
+ 19028 1
+ 5 19062
= 19070 19071
spec 22 19023 15529
spec 19072 19032 19073
subst 19042 19044 18833 19069 19074
refl 19038
law 19076
subst 19041 19037 18833 19075 19077
+ 19029 1
+ 51 19070
= 19079 19080
spec 7547 19024 7548
spec 19081 19032 19082
subst 19036 19038 18834 19078 19083
* 51 19025
* 1 19025
+ 19085 19086
* 51 19029
* 5 19029
+ 19088 19089
= 19090 1
+ 19025 19086
+ 19029 19089
= 19093 19079
= 19089 1
* 1 19024
+ 52 19096
* 5 19028
+ 5602 19098
= 19099 1
+ 1 19096
+ 5 19098
= 19102 8
= 19098 1
* 1 19023
+ 18819 19105
* 5 19027
+ 684 19107
= 19108 18890
* 5 8
+ 684 59
= 19110 19111
spec 73 1 15628
spec 19112 18819 19113
refl 19106
law 19115
subst 19109 19105 18828 19114 19116
spec 19112 19023 19113
subst 19104 19106 18829 19117 19118
refl 19101
law 19120
subst 19103 19096 18829 19119 19121
+ 1 19098
= 19099 19123
refl 19097
law 19125
subst 19124 52 1 5605 19126
subst 19100 19101 19032 19122 19127
spec 15642 19024 15643
subst 19095 19097 19032 19128 19129
refl 19092
law 19131
subst 19094 19086 19032 19130 19132
+ 1 19089
= 19090 19134
= 19088 1
* 51 19024
+ 17609 19137
* 51 19028
+ 17609 19139
= 19140 1
+ 51 19137
+ 51 19139
= 19143 577
= 19139 1
* 51 19023
+ 55 19146
* 51 19027
+ 259 19148
= 19149 1
+ 1 19146
+ 5 19148
= 19152 8
= 19148 1
* 51 18819
+ 55 19155
* 51 684
+ 259 19157
= 19158 1
+ 1 19155
+ 5 19157
= 19161 8
spec 56 18819 2057
refl 19160
law 19164
subst 19162 19155 18819 19163 19165
+ 1 19157
= 19158 19167
refl 19156
law 19169
subst 19168 55 1 9687 19170
subst 19159 19160 19023 19166 19171
spec 9143 1 9144
spec 9142 18819 19173
subst 19154 19156 19023 19172 19174
refl 19151
law 19176
subst 19153 19146 19023 19175 19177
+ 1 19148
= 19149 19179
refl 19147
law 19181
subst 19180 55 1 9687 19182
subst 19150 19151 19024 19178 19183
spec 9142 19023 19173
subst 19145 19147 19024 19184 19185
refl 19142
law 19187
subst 19144 19137 19024 19186 19188
+ 1 19139
= 19140 19190
refl 19138
law 19192
subst 19191 17609 51 17624 19193
subst 19141 19142 19025 19189 19194
spec 17631 19024 17632
subst 19136 19138 19025 19195 19196
refl 19087
law 19198
subst 19135 19085 19025 19197 19199
subst 19091 19092 19033 19133 19200
spec 7909 1 7910
spec 7908 19025 19202
subst 19031 19087 19033 19201 19203
subst 19031 19033 18834 19084 19204
* 577 18836
* 7543 18839
= 19207 7906
= 18839 1
* 577 577
* 7543 7543
= 19211 1
+ 577 19023
spec 7546 19023 18068
* 1 577
+ 17629 19215
* 51 7543
* 5 7543
+ 19217 19218
= 19219 1
+ 577 19215
+ 7543 19218
= 19222 7544
= 19218 1
+ 52 18819
+ 5602 684
+ 1 684
= 19226 19227
refl 19225
law 19229
subst 19228 52 1 5605 19230
spec 15642 1 15643
subst 19224 19225 19023 19231 19232
refl 19221
law 19234
subst 19223 19215 19023 19233 19235
+ 1 19218
= 19219 19237
= 19217 1
+ 17609 259
= 19240 1
+ 51 55
+ 51 259
= 19243 577
refl 19242
law 19245
subst 19244 55 1 9687 19246
+ 1 259
= 19240 19248
refl 17630
law 19250
subst 19249 17609 51 17624 19251
subst 19241 19242 577 19247 19252
spec 17631 1 17632
subst 19239 17630 577 19253 19254
refl 19216
law 19256
subst 19238 17629 577 19255 19257
subst 19220 19221 19213 19236 19258
spec 7908 577 19202
subst 19212 19216 19213 19259 19260
subst 19212 19213 19025 19214 19261
* 577 193
* 7543 6
= 19264 7906
refl 19263
law 19266
subst 19265 193 577 18091 19267
* 1 6
= 18839 19269
refl 18836
law 19271
subst 19270 193 577 18091 19272
subst 19209 19263 19210 19268 19273
subst 19209 19210 19025 19262 19274
refl 19206
law 19276
subst 19208 18836 19025 19275 19277
* 1 18839
= 18840 19279
refl 18837
law 19281
subst 19280 193 577 18091 19282
subst 19022 19206 19026 19278 19283
subst 19022 19026 18834 19205 19284
refl 18838
law 19286
subst 19021 18837 18834 19285 19287
subst 18843 19003 18844 19020 19288
subst 18843 18844 18835 19002 19289
subst 18842 18838 18835 19290 19287
+ 51 577
+ 51 19023
* 19292 19293
+ 51 7543
+ 51 19027
* 19295 19296
= 19297 1
+ 1 19032
+ 51 19299
+ 19293 19300
+ 5 19034
+ 51 19302
+ 19296 19303
= 19304 1
+ 19023 19300
+ 51 19306
+ 19027 19303
+ 51 19308
= 19309 577
= 19308 1
+ 18819 19300
+ 1 19312
+ 684 19303
+ 5 19314
= 19315 8
= 19314 1
+ 18819 19299
+ 51 19318
+ 684 19302
+ 51 19320
= 19321 577
= 19320 1
spec 19056 19032 19057
subst 19323 19050 18832 19061 19324
refl 19319
law 19326
subst 19322 19318 18832 19325 19327
spec 18892 19299 18899
subst 19317 19319 18860 19328 19329
refl 19313
law 19331
subst 19316 19312 18860 19330 19332
spec 19063 19300 19064
subst 19311 19313 18861 19333 19334
subst 19311 18861 18834 18862 19335
refl 19307
law 19337
subst 19310 19306 18834 19336 19338
+ 19296 1
+ 51 19062
= 19340 19341
spec 7547 19023 7548
spec 19342 19300 19343
subst 19305 19307 18835 19339 19344
* 51 19293
* 577 19293
+ 19346 19347
* 51 19296
* 7543 19296
+ 19349 19350
= 19351 1
+ 19293 19347
+ 19296 19350
= 19354 19340
= 19350 1
+ 1 18828
+ 19293 19357
+ 5 18845
+ 19296 19359
= 19360 1
+ 19023 19357
+ 51 19362
+ 19027 19359
+ 51 19364
= 19365 577
= 19364 1
+ 18819 19357
+ 1 19368
+ 684 19359
+ 5 19370
= 19371 8
spec 19056 18828 19057
refl 19369
law 19374
subst 19372 19368 19032 19373 19375
spec 19063 19357 19064
subst 19367 19369 19299 19376 19377
refl 19363
law 19379
subst 19366 19362 19299 19378 19380
spec 19342 19357 19343
subst 19361 19363 19300 19381 19382
* 1 19293
+ 19346 19384
* 5 19296
+ 19349 19386
= 19387 1
+ 19293 19384
+ 19296 19386
= 19390 19340
= 19386 1
+ 52 19105
+ 5602 19107
= 19394 1
+ 1 19105
+ 5 19107
= 19397 8
refl 19396
law 19399
subst 19398 19105 18828 19114 19400
+ 1 19107
= 19394 19402
refl 19393
law 19404
subst 19403 52 1 5605 19405
subst 19395 19396 19357 19401 19406
spec 15642 19023 15643
subst 19392 19393 19357 19407 19408
refl 19389
law 19410
subst 19391 19384 19357 19409 19411
+ 1 19386
= 19387 19413
= 19349 1
+ 17609 19146
+ 17609 19148
= 19417 1
+ 51 19146
+ 51 19148
= 19420 577
refl 19419
law 19422
subst 19421 19146 19023 19175 19423
= 19417 19179
refl 19416
law 19426
subst 19425 17609 51 17624 19427
subst 19418 19419 19293 19424 19428
spec 17631 19023 17632
subst 19415 19416 19293 19429 19430
refl 19385
law 19432
subst 19414 19346 19293 19431 19433
subst 19388 19389 19358 19412 19434
spec 7908 19293 19202
subst 19356 19385 19358 19435 19436
subst 19356 19358 19300 19383 19437
refl 19353
law 19439
subst 19355 19347 19300 19438 19440
+ 1 19350
= 19351 19442
refl 19348
law 19444
subst 19443 19346 19293 19431 19445
subst 19352 19353 19301 19441 19446
* 19295 1
+ 55 7906
= 19448 19449
spec 7909 577 7910
spec 19450 19293 19451
subst 19298 19348 19301 19447 19452
subst 19298 19301 18835 19345 19453
* 193 1
s 19455
* 19292 19456
* 19295 18825
= 19458 19448
= 18825 1
+ 19023 51
+ 19027 51
= 19462 1
+ 51 18819
+ 1 19464
spec 16969 18819 16971
+ 18819 51
+ 1 19467
+ 684 51
+ 5 19469
= 19470 8
= 18890 19227
spec 15 18819 2057
spec 19472 51 19473
refl 19468
law 19475
subst 19471 19467 19464 19474 19476
spec 19063 51 19064
subst 19463 19468 19465 19477 19478
subst 19463 19465 19293 19466 19479
s 19023
= 1 19462
+ 19023 0
s 19483
+ 19027 0
s 19485
= 19486 193
add0 19023
law 19488
refl 19484
law 19490
subst 19487 19483 19023 19489 19491
addS 19023 0
law 19493
subst 19463 19484 19481 19492 19494
refl 19461
law 19496
subst 19482 19461 19481 19495 19497
= 18825 193
= 18824 1
* 577 1
* 7543 5
= 19502 1
+ 55 18819
+ 259 684
= 19505 19227
refl 19504
law 19507
subst 19506 55 1 9687 19508
spec 7908 1 19202
subst 19503 19504 19023 19509 19510
= 18824 64
refl 19455
law 19513
subst 19512 193 577 18091 19514
subst 19500 19501 19023 19511 19515
refl 19456
law 19517
subst 19499 19455 19023 19516 19518
subst 19460 19481 19461 19498 19519
subst 19460 19461 19293 19480 19520
refl 19457
law 19522
subst 19459 19456 19293 19521 19523
* 1 18825
= 18826 19525
s 193
= 12575 1
+ 577 51
+ 7543 51
= 19530 1
+ 51 18072
+ 51 18044
= 19533 577
refl 19532
law 19535
subst 19534 18072 577 18074 19536
spec 7546 51 18068
subst 19531 19532 19292 19537 19538
s 577
= 1 19530
+ 577 0
s 19542
+ 7543 0
s 19544
= 19545 193
add0 577
law 19547
refl 19543
law 19549
subst 19546 19542 577 19548 19550
addS 577 0
law 19552
subst 19531 19543 19540 19551 19553
refl 19529
law 19555
subst 19541 19529 19540 19554 19556
= 12575 193
refl 19527
law 19559
subst 19558 193 577 18091 19560
subst 19528 19540 19529 19557 19561
subst 19528 19529 19292 19539 19562
* 19527 19456
refl 19564
law 19565
subst 19526 19527 19292 19563 19566
subst 18827 19457 19294 19524 19567
subst 18827 19294 18835 19454 19568
subst 18827 18835 18838 19291 19569
subst 18822 193 5 18823 19570
mp 18815 18816 19571
intro 19572
mp 18812 2057 19573
intro 19574
gen 19575
mp 196 18806 19576
intro 19577
dne 19578
intro 19579
gen 19580
mp 692 18804 19581
intro 19582
mp 590 2128 2057
mp 2124 19584 3319
intro 19585
mp 192 3331 19586
intro 19587
gen 19588
mp 683 19583 19589
intro 19590
imp 670 89
all 19592
= 14250 17
imp 19594 89
all 19595
imp 19596 89
imp 19597 89
imp 944 19598
imp 19599 89
imp 19600 89
all 19601
imp 19602 89
* 193 5
spec 660 19604 2057
spec 19603 17 19605
imp 952 89
all 19607
imp 19608 89
spec 19607 1 2057
imp 14257 952
* 717 1
+ 19612 5
= 19613 255
imp 19614 89
all 19615
imp 19616 89
imp 19617 89
imp 12068 19618
imp 19619 89
imp 19620 12077
all 19621
= 663 496
imp 19623 89
all 19624
imp 19625 89
imp 19626 89
imp 284 19627
imp 19628 89
= 496 286
imp 19630 89
all 19631
imp 19632 89
imp 19633 89
imp 284 19634
imp 19635 89
imp 19629 19636
all 19637
all 19638
spec 674 112 2057
spec 19639 17 19640
spec 19622 5 19641
spec 19611 1 19642
mp 670 19643 2057
mp 293 19610 19644
intro 19645
mp 19609 2057 19646
intro 19647
gen 19648
mp 19593 19606 19649
intro 19650
dne 19651
gen 19652
gen 19653
gen 19654
mp 681 19591 19655
intro 19656
mp 669 2057 14396
intro 19658
dne 19659
mp 284 2057 19660
mp 667 2057 2057
intro 19662
intro 19663
mp 669 2057 19664
intro 19665
dne 19666
spec 800 1 2057
= 1 14409
subst 19669 663 127 2057 14417
subst 10557 663 286 14418 19670
mp 287 19668 19671
intro 19672
mp 802 2057 19673
intro 19674
gen 19675
mp 666 19667 19676
intro 19677
dne 19678
mp 290 19661 19679
intro 19680
intro 19681
gen 19682
gen 19683
gen 19684
gen 19685
mp 675 19657 19686
intro 19687
= 649 168
imp 19689 89
all 19690
imp 19691 89
imp 19692 89
imp 647 19693
imp 19694 89
imp 19695 89
all 19696
imp 19697 89
imp 659 19698
all 19699
= 7 168
imp 19701 89
all 19702
imp 19703 89
+ 1445 5
= 19705 0
imp 19706 89
all 19707
imp 19708 89
imp 19709 89
imp 19704 19710
imp 19711 89
imp 19712 89
all 19713
imp 19714 89
ind 659
+ 58 0
= 19717 0
imp 19718 89
all 19719
imp 19720 89
imp 19721 89
imp 581 19722
imp 19723 89
spec 19713 0 2057
mp 581 2057 18013
* 193 0
+ 19727 0
= 19728 0
spec 19719 0 2057
* 6 0
+ 19731 0
= 19732 1
mul0 193
law 19734
add0 19727
law 19736
subst 19733 19727 0 19735 19737
mp 19729 19730 19738
intro 19739
mp 19721 19726 19740
intro 19741
mp 19724 19725 19742
intro 19743
mp 19715 19716 19744
+ 899 5
= 19746 242
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
imp 5132 19751
imp 19752 89
imp 19753 89
all 19754
imp 19755 89
mp 653 2057 2057
intro 19757
intro 19758
mp 655 2057 19759
intro 19760
dne 19761
+ 6660 5
= 19763 356
imp 19764 89
all 19765
imp 19766 89
imp 19767 89
imp 17212 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
= 6 242
imp 19774 89
= 4097 356
imp 19776 89
all 19777
imp 19778 89
+ 899 168
= 19780 242
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 19779 19785
imp 19786 89
spec 19771 6 2057
imp 18043 89
imp 19789 4167
imp 2061 19790
spec 210 6 2057
spec 19791 242 19792
mp 13602 19793 2057
mp 19775 19794 2057
mp 19779 2057 19795
+ 648 6
= 19797 168
spec 19782 1 2057
+ 896 168
= 19800 1
s 649
s 14439
= 19803 193
refl 19802
law 19805
subst 19804 649 17 2057 19806
addS 648 5
law 19808
subst 19801 19802 168 19807 19809
mp 19798 19799 19810
intro 19811
mp 19784 19796 19812
intro 19813
mp 19787 19788 19814
intro 19815
mp 19773 2057 19816
intro 19817
+ 899 0
= 19819 242
imp 19820 89
all 19821
imp 19822 89
imp 19823 89
imp 6522 19824
imp 19825 89
spec 19771 0 2057
spec 581 112 2057
mp 6522 2057 19828
* 242 193
+ 19830 0
= 19831 168
spec 19821 193 2057
+ 14842 0
= 19834 1
+ 648 242
= 14687 1
+ 64 1
+ 64 168
= 19838 19839
= 1 356
= 1 168
refl 6
law 19843
subst 19842 6 242 2057 19844
refl 242
law 19846
subst 19841 242 6 19845 19847
+ 58 6
refl 19849
law 19850
subst 19840 6 242 19848 19851
subst 19837 19797 168 19810 19852
mulS 242 1
law 19854
add0 19830
law 19856
subst 19835 19830 19836 19855 19857
subst 19835 19836 168 19853 19858
mp 19832 19833 19859
intro 19860
mp 19823 19829 19861
intro 19862
mp 19826 19827 19863
intro 19864
mp 19773 2057 19865
intro 19866
mp 19775 19818 19867
intro 19868
dne 19869
mp 19773 2057 19870
intro 19871
gen 19872
mp 652 19762 19873
intro 19874
dne 19875
intro 19876
mp 655 2057 14578
intro 19878
dne 19879
mp 647 19877 19880
mp 19756 2057 19881
intro 19882
gen 19883
mp 658 2057 19884
intro 19885
dne 19886
intro 19887
gen 19888
mp 19700 19745 19889
gen 19890
mp 661 19688 19891
intro 19892
imp 4172 629
imp 590 19894
all 19895
imp 19896 633
imp 19897 89
imp 19898 89
imp 590 19899
imp 19900 89
imp 19901 89
all 19902
imp 19903 89
imp 641 19904
all 19905
imp 3257 629
imp 590 19907
all 19908
imp 19909 200
imp 19910 89
imp 19911 89
imp 590 19912
imp 19913 89
imp 19914 89
all 19915
imp 19916 89
ind 641
= 59 168
imp 19919 89
all 19920
imp 19921 89
imp 3257 19922
imp 590 19923
all 19924
imp 102 89
imp 19925 19926
imp 19927 89
imp 19928 89
imp 581 19929
imp 19930 89
spec 19915 193 2057
= 577 0
imp 19933 89
all 19934
imp 19935 89
spec 181 0 2057
imp 108 590
imp 586 19938
all 19939
spec 125 51 2057
spec 19940 1 19941
spec 19939 0 19942
mp 590 19943 2057
mp 3257 19944 2057
mp 19936 19937 19945
intro 19946
dne 19947
intro 19948
intro 19949
gen 19950
mp 19925 2057 19951
mp 102 19952 14232
intro 19953
mp 19928 19726 19954
intro 19955
mp 19931 19932 19956
intro 19957
mp 19917 19918 19958
= 8 356
imp 19960 89
all 19961
imp 19962 89
imp 19963 629
imp 590 19964
all 19965
imp 963 89
imp 19966 19967
imp 19968 89
imp 19969 89
imp 590 19970
imp 19971 89
imp 19972 89
all 19973
imp 19974 89
* 5 168
= 577 19976
imp 19977 89
all 19978
imp 19979 89
* 17 242
= 59 19981
imp 19982 89
all 19983
imp 19984 89
imp 4172 19985
imp 590 19986
all 19987
= 113 19976
imp 19989 89
all 19990
imp 19991 89
imp 19992 89
imp 19988 19993
imp 19994 89
imp 19995 89
imp 19980 19996
imp 19997 89
spec 19973 19269 2057
= 577 168
imp 20000 89
all 20001
imp 20002 89
spec 597 1 2057
spec 596 6 20004
mp 590 20005 2057
spec 581 5 2057
mp 20003 20006 20007
mp 19980 2057 20008
imp 19842 89
= 70 112
imp 20011 89
all 20012
imp 20013 89
= 70 148
imp 20015 89
all 20016
imp 20017 89
imp 20014 20018
spec 610 1 2057
spec 609 5 20020
spec 20019 168 20021
imp 708 752
imp 590 20023
spec 20024 1 2057
mp 590 20025 2057
spec 612 17 17335
spec 209 168 17333
mp 4172 20028 2057
mp 20010 20029 2057
mp 647 20027 20030
mp 625 20026 20031
mp 629 20022 20032
mp 19985 2057 20033
intro 20034
= 64 19976
spec 19983 5 2057
= 2288 19981
subst 2171 1 168 2057 2176
* 1 242
= 648 20040
spec 66 168 2057
spec 20041 5 20042
subst 20038 168 1 20039 20043
mp 20036 20037 20044
intro 20045
mp 19985 2057 20046
intro 20047
mp 20010 20035 20048
intro 20049
dne 20050
intro 20051
intro 20052
gen 20053
mp 19988 2057 20054
= 8 19976
imp 20056 89
all 20057
imp 20058 89
spec 13392 1 13393
spec 15068 19269 20060
mp 121 20061 2057
spec 620 1 2057
spec 619 6 20063
mp 20003 20064 20007
mp 20059 20062 20065
mp 19992 20055 20066
intro 20067
mp 19995 20009 20068
intro 20069
mp 19998 19999 20070
intro 20071
intro 20072
mp 121 2057 2057
intro 20074
intro 20075
mp 634 2057 20076
intro 20077
dne 20078
mp 121 20073 20079
intro 20080
mp 632 2057 2057
intro 20082
intro 20083
mp 634 2057 20084
intro 20085
dne 20086
mp 632 20081 20087
intro 20088
mp 635 2057 2057
intro 20090
intro 20091
mp 637 2057 20092
intro 20093
dne 20094
mp 635 20089 20095
intro 20096
mp 637 2057 13563
intro 20098
dne 20099
mp 590 20097 20100
intro 20101
mp 638 20102 2057
mp 19975 2057 20103
intro 20104
gen 20105
mp 640 2057 20106
intro 20107
dne 20108
intro 20109
gen 20110
mp 19906 19959 20111
gen 20112
mp 643 19893 20113
intro 20114
+ 15582 1
= 20116 69
imp 20117 89
all 20118
imp 20119 89
= 25 15582
imp 20121 89
all 20122
imp 20123 89
= 113 16353
imp 20125 89
all 20126
imp 20127 89
+ 16353 1
= 20129 5
imp 20130 89
all 20131
imp 20132 89
imp 20133 121
imp 20128 20134
spec 15069 5602 15070
spec 20135 59 20136
= 5 5602
imp 4966 121
spec 110 5 2057
spec 20139 5602 20140
= 1 15582
refl 5602
law 20143
subst 20142 5602 5 15600 20144
mp 20138 20141 20145
mp 20124 20137 20146
= 20129 148
imp 20148 89
all 20149
imp 20150 89
imp 590 20151
imp 4865 20152
= 147 16364
imp 20154 89
all 20155
imp 20156 89
imp 108 20157
imp 4921 20158
all 20159
= 3483 112
imp 20161 89
all 20162
imp 20163 89
+ 5696 1
= 20165 148
imp 20166 89
all 20167
imp 20168 89
imp 108 20169
imp 20164 20170
all 20171
all 20172
spec 157 5 2057
spec 20173 5 20174
spec 20160 51 20175
spec 20153 1 20176
mp 5310 20177 13596
mp 590 20178 2057
mp 20120 20147 20179
intro 20180
gen 20181
gen 20182
mp 621 20115 20183
intro 20184
+ 18046 1
= 20186 18044
imp 20187 89
all 20188
imp 20189 89
= 7981 18
imp 20191 89
all 20192
imp 20193 89
imp 20194 15066
all 20195
spec 166 5 2057
spec 20196 1 20197
spec 164 51 20198
= 169 18044
imp 20200 89
all 20201
imp 20202 89
= 20186 168
imp 20204 89
all 20205
imp 20206 89
+ 16497 1
= 20208 242
imp 20209 89
all 20210
imp 20211 89
= 20208 5
imp 20213 89
all 20214
imp 20215 89
imp 2061 20216
imp 20212 20217
+ 15737 1
= 20219 17
imp 20220 89
all 20221
imp 20222 89
= 20219 5
imp 20224 89
all 20225
imp 20226 89
imp 108 20227
imp 20223 20228
all 20229
spec 125 18044 2057
spec 20230 6 20231
spec 20218 18072 20232
= 18044 6
imp 18048 20216
spec 110 18044 2057
spec 20235 6 20236
subst 19842 6 7543 18061 19844
subst 18048 7543 6 20238 18045
mp 20234 20237 20239
mp 20207 20233 20240
= 7 18044
imp 20242 89
all 20243
imp 20244 89
= 243 168
imp 20246 89
all 20247
imp 20248 89
imp 186 2061
imp 20249 20250
spec 11184 193 11185
spec 20251 18072 20252
mp 173 20253 2057
= 193 18072
imp 18071 186
spec 110 193 2057
spec 20256 18072 20257
subst 18075 18072 577 18074 18089
subst 18071 577 18072 20259 18091
mp 20255 20258 20260
mp 20245 20254 20261
mp 20203 20241 20262
mp 20190 20199 20263
intro 20264
gen 20265
gen 20266
mp 614 20185 20267
intro 20268
= 8988 693
imp 20270 89
all 20271
imp 20272 89
* 112 64
= 20274 69
spec 20271 64 2057
* 127 5691
= 20277 1
* 599 5
* 16364 17
= 20280 2288
refl 20279
law 20282
subst 20281 599 17 2057 20283
= 1 20280
spec 8973 1 8974
spec 16399 5 20286
subst 20285 20279 20274 20287 20283
subst 20278 20279 69 20284 20288
mp 20275 20276 20289
intro 20290
mp 20273 2057 20291
intro 20292
gen 20293
mp 602 2057 20294
intro 20295
dne 20296
intro 20297
gen 20298
gen 20299
gen 20300
mp 611 20269 20301
intro 20302
+ 17609 1
= 20304 69
imp 20305 89
all 20306
imp 20307 89
= 577 17609
imp 20309 89
all 20310
imp 20311 89
= 20304 5
imp 20313 89
all 20314
imp 20315 89
imp 20316 590
imp 20312 20317
spec 19940 17609 19941
spec 20318 59 20319
= 51 17609
= 51 1
imp 20322 590
spec 110 51 2057
spec 20323 17609 20324
= 1 17609
refl 17609
law 20327
subst 20326 17609 51 17624 20328
mp 20321 20325 20329
mp 20312 20320 20330
= 20304 148
imp 20332 89
all 20333
imp 20334 89
imp 590 20335
imp 829 20336
= 15126 16364
imp 20338 89
all 20339
imp 20340 89
imp 108 20341
imp 704 20342
all 20343
spec 15141 5 15142
spec 20344 51 20345
spec 20337 1 20346
mp 586 20347 2057
mp 590 20348 2057
mp 20308 20331 20349
intro 20350
intro 20351
gen 20352
gen 20353
mp 598 20303 20354
intro 20355
imp 97 581
spec 175 0 2057
spec 20357 1 20358
mp 97 20359 3285
gen 20360
mp 582 20356 20361
intro 20362
= 51 266
imp 20364 89
all 20365
imp 20366 89
imp 20367 89
imp 264 20368
imp 20369 89
= 51 286
imp 20371 89
all 20372
imp 20373 89
imp 20374 89
imp 284 20375
imp 20376 89
= 51 305
imp 20378 89
all 20379
imp 20380 89
imp 20381 89
imp 303 20382
imp 20383 89
imp 20377 20384
imp 561 20385
all 20386
all 20387
imp 20370 89
imp 20388 20389
imp 20390 89
imp 20391 89
imp 20370 20392
imp 20393 89
imp 20394 89
all 20395
imp 20396 89
spec 574 51 2057
s 17609
= 258 20399
imp 20400 89
all 20401
imp 20402 89
* 1 20399
+ 20404 51
= 51 20405
imp 20406 89
all 20407
imp 20408 89
imp 20409 89
imp 20403 20410
imp 20411 89
* 168 51
s 20413
= 7 20414
imp 20415 89
all 20416
imp 20417 89
* 1 20414
+ 20419 5
= 51 20420
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 20418 20425
imp 20426 89
* 297 51
s 20428
= 296 20429
imp 20430 89
all 20431
imp 20432 89
* 1 20429
+ 20434 294
= 51 20435
imp 20436 89
all 20437
imp 20438 89
imp 20439 89
imp 20433 20440
imp 20441 89
imp 20427 20442
imp 561 20443
all 20444
all 20445
imp 20412 89
imp 20446 20447
imp 20448 89
imp 20449 89
imp 20412 20450
imp 20451 89
spec 20395 51 2057
+ 257 0
= 20454 20399
spec 20401 0 2057
= 20454 1
+ 51 51
= 1 20399
= 20399 1
= 1 20458
= 20458 1
+ 51 0
s 20463
= 20464 193
refl 20464
law 20466
subst 20465 20463 51 5140 20467
addS 51 0
law 20469
subst 20462 20464 257 20468 20470
refl 20458
law 20472
subst 20461 20458 257 20471 20473
= 20399 193
refl 20399
law 20476
subst 20475 17609 51 17624 20477
subst 20460 257 20458 20474 20478
subst 20459 20399 20458 20479 20477
+ 20458 0
add0 20458
law 20482
= 20454 18077
refl 20454
law 20485
subst 20484 257 20458 20474 20486
subst 20457 20481 20458 20483 20487
subst 20457 20458 20399 20480 20488
mp 20455 20456 20489
intro 20490
mp 20403 2057 20491
* 0 20399
+ 20493 51
= 51 20494
spec 20407 0 2057
= 1 20494
= 20494 1
+ 0 51
spec 3 51 2057
= 20494 18072
= 20493 1
* 0 20458
spec 49 20458 2057
= 20493 48
refl 20493
law 20506
subst 20505 20399 20458 20479 20507
subst 20502 20503 0 20504 20508
refl 20494
law 20510
subst 20501 20493 0 20509 20511
subst 20498 20499 51 20500 20512
subst 20497 20494 51 20513 20511
mp 20495 20496 20514
intro 20515
mp 20409 20492 20516
intro 20517
mp 20412 2057 20518
mp 20446 2057 13646
mp 20412 20520 20518
intro 20521
mp 20449 20519 20522
intro 20523
mp 20452 20453 20524
intro 20525
mp 20397 20398 20526
intro 20527
mp 576 20363 20528
intro 20529
intro 3099
mp 462 2057 20531
spec 11184 1 11185
spec 17106 5 20533
mp 186 20534 2057
mp 204 20535 2057
mp 5305 13632 20536
intro 20537
dne 20538
intro 20539
mp 551 20532 20540
intro 20541
intro 20542
gen 20543
gen 20544
mp 557 20530 20545
intro 20546
imp 1769 2172
imp 2161 191
imp 2138 20549
all 20550
spec 455 17 2057
spec 20551 5 20552
spec 20548 1 20553
mp 247 20554 2057
mp 451 20555 2057
intro 20556
gen 20557
intro 20558
gen 20559
gen 20560
mp 460 20547 20561
intro 20562
mp 248 2057 2057
intro 20564
intro 20565
mp 450 2057 20566
intro 20567
dne 20568
mp 247 20569 2057
intro 20570
intro 20571
gen 20572
gen 20573
gen 20574
mp 456 20563 20575
intro 20576
mp 186 2057 14918
intro 20578
dne 20579
intro 20580
gen 20581
gen 20582
mp 241 20577 20583
intro 20584
imp 2171 89
spec 209 5 17333
imp 633 625
spec 206 5 2057
spec 20588 1 20589
mp 200 20590 2057
mp 204 20587 20591
spec 20139 1 20140
subst 2171 1 5 2057 2176
mp 104 20593 20594
mp 108 2057 20595
intro 20596
mp 20586 20592 20597
intro 20598
gen 20599
gen 20600
mp 237 20585 20601
intro 20602
imp 117 89
= 221 220
* 112 193
= 220 20606
imp 20607 4213
imp 1774 20608
= 20606 221
= 112 5
imp 20610 20611
imp 15066 20612
all 20613
spec 226 5 2057
spec 20614 17 20615
spec 20609 1 20616
imp 19967 708
spec 206 17 2057
spec 20618 5 20619
mp 20604 20620 2057
mp 252 20617 20621
* 112 6
= 1 20623
refl 220
law 20625
subst 20624 220 221 2057 20626
mp 20605 20622 20627
subst 4856 5 17 20628 5118
mp 37 2057 20629
intro 20630
= 20606 220
imp 20632 4211
imp 132 20633
* 127 193
= 20635 221
= 127 5
imp 20636 20637
imp 13389 20638
all 20639
spec 226 17 2057
spec 20640 5 20641
spec 20634 1 20642
mp 117 20643 2057
mp 222 20644 2057
mp 37 2057 20645
intro 20646
mp 20604 20631 20647
intro 20648
dne 20649
intro 20650
gen 20651
gen 20652
gen 20653
mp 230 20603 20654
intro 20655
= 19269 0
= 127 128
= 1 5429
refl 5348
law 20660
subst 20659 5348 112 16504 20661
subst 20658 0 1 3319 20662
subst 5683 113 17 2057 20663
intro 20664
= 19838 0
= 9241 0
imp 20667 191
spec 218 64 2057
spec 20668 1 20669
+ 5691 5
= 20671 1
= 1 19976
mulS 1 5
law 20674
refl 19269
law 20676
subst 20673 19269 19838 20675 20677
subst 20672 19269 0 2057 20678
mp 20666 20670 20679
mp 191 20665 20680
intro 20681
+ 20623 19269
+ 20623 0
= 20683 20684
+ 1 19976
= 20686 18077
= 19976 0
imp 20687 20688
+ 1 19981
= 20690 13
= 19981 5
imp 20691 20692
all 20693
spec 46 19269 2057
spec 20694 0 20695
spec 20689 20623 20696
* 127 168
+ 20698 19976
= 20699 1
* 113 6
* 7980 168
= 20702 1
* 17 6
* 112 168
= 20705 1
+ 20698 0
= 1 20707
add0 20623
law 20709
refl 20684
law 20711
subst 20708 20684 20623 20710 20712
= 1 20698
refl 20623
law 20715
subst 20714 20623 20704 2057 20716
subst 20706 20623 20684 20713 20717
* 1 168
= 20702 20719
refl 20701
law 20721
subst 20720 113 17 2057 20722
subst 20703 20704 20684 20718 20723
+ 8475 112
+ 64 20725
+ 1 20726
= 1 20702
* 13399 7543
+ 5 127
* 20730 18028
= 20731 1
+ 1 64
+ 20733 20725
+ 18303 1
+ 5 9241
= 20735 20736
spec 22 64 15529
spec 20737 20725 20738
* 1 7543
* 112 7543
+ 20740 20741
* 5 18028
* 127 18028
+ 20743 20744
= 20745 1
+ 20733 20741
+ 18303 20744
= 20748 20735
= 20744 1
+ 112 8475
spec 15955 8475 15956
+ 16353 148
* 127 51
+ 20754 146
= 20755 1
+ 112 148
+ 127 146
= 20758 128
refl 20757
law 20760
subst 20759 148 8475 16874 20761
= 20755 18613
spec 53 112 2057
refl 20753
law 20765
subst 20763 16353 112 20764 20766
subst 20756 20757 20751 20762 20767
* 127 577
+ 20754 8988
= 20769 20770
spec 18381 51 18382
spec 20771 5 20772
subst 20750 20753 20751 20768 20773
subst 20750 20751 20725 20752 20774
refl 20747
law 20776
subst 20749 20741 20725 20775 20777
+ 1 20744
= 20745 20779
= 20743 1
+ 52 64
+ 5602 5691
+ 1 5691
= 20783 20784
refl 20782
law 20786
subst 20785 52 1 5605 20787
spec 15642 5 15643
subst 20781 20782 20733 20788 20789
refl 20742
law 20791
subst 20780 20740 20733 20790 20792
subst 20746 20747 20734 20778 20793
* 20730 1
+ 59 8988
= 20795 20796
spec 79 112 15653
spec 20797 7543 20798
subst 20732 20742 20734 20794 20799
subst 20732 20734 20727 20739 20800
* 13399 6
* 20730 168
= 20803 20795
refl 20802
law 20805
subst 20804 6 7543 18061 20806
spec 15955 1 15956
subst 20720 113 13399 20808 20722
subst 20703 20802 20729 20807 20809
subst 20703 20729 20727 20801 20810
subst 20728 20701 20727 20811 20722
+ 20725 20733
+ 8521 127
+ 20814 18303
= 20815 1
+ 64 112
+ 1 20817
+ 8475 20818
+ 5691 127
+ 5 20820
+ 8521 20821
= 20822 1
+ 8475 20817
+ 1 20824
+ 8521 20820
+ 5 20826
= 20827 8
+ 8521 9241
+ 5691 17487
= 20829 20830
spec 18505 64 18506
spec 20831 112 20832
refl 20825
law 20834
subst 20828 20824 20726 20833 20835
spec 18505 1 18506
spec 17489 20817 20837
subst 20823 20825 20727 20836 20838
+ 112 20733
+ 8475 20840
+ 127 18303
+ 8521 20842
= 20843 17487
= 20842 1
+ 112 64
+ 1 20846
+ 127 5691
+ 5 20848
= 20849 8
spec 15955 64 15956
refl 20847
law 20852
subst 20850 20846 20817 20851 20853
spec 15976 64 15977
subst 20845 20847 20818 20854 20855
refl 20841
law 20857
subst 20844 20840 20818 20856 20858
+ 20814 1
+ 8521 128
= 20860 20861
+ 8477 5
+ 20863 1
= 20864 18501
all 20865
spec 23 8475 2057
spec 20866 112 20867
spec 20862 20733 20868
subst 20816 20841 20819 20859 20869
subst 20816 20819 20727 20839 20870
+ 20725 19269
+ 20814 19976
= 20873 20860
= 19976 1
= 19976 59
subst 20876 6 7543 18061 20677
subst 20875 20740 20733 20790 20877
refl 20872
law 20879
subst 20874 19269 20733 20878 20880
= 20699 20686
= 20698 1
= 20698 8988
subst 20884 6 7543 18061 20716
subst 20883 20741 20725 20775 20885
refl 20683
law 20887
subst 20882 20623 20725 20886 20888
subst 20700 20872 20813 20881 20889
subst 20700 20813 20727 20871 20890
subst 20700 20727 20701 20812 20891
subst 20700 20701 20684 20724 20892
mp 20685 20697 20893
mp 20657 20682 20894
mp 4211 2057 20895
intro 20896
gen 20897
mp 116 2057 20898
intro 20899
dne 20900
intro 20901
intro 20902
gen 20903
gen 20904
gen 20905
mp 227 20656 20906
intro 20907
+ 5 193
= 20909 0
= 193 0
imp 20910 20911
imp 217 20912
all 20913
= 18077 0
imp 20915 461
ind 217
mp 20916 20917 20531
= 9 0
nz 8
law 20920
s 18
= 20922 1
+ 17 6
= 1 20924
addS 5 1
law 20926
refl 20909
law 20928
subst 20925 20909 9 20927 20929
subst 20923 20909 0 2057 20930
mp 20919 20921 20931
intro 20932
dne 20933
intro 20934
intro 20935
gen 20936
mp 20914 20918 20937
gen 20938
mp 219 20908 20939
intro 20940
spec 12556 1 12557
mp 108 20942 2057
mp 187 20943 2057
mp 186 20534 20944
mp 204 20945 2057
mp 5305 13632 20946
intro 20947
dne 20948
intro 20949
intro 20950
gen 20951
gen 20952
mp 215 20941 20953
intro 20954
spec 1767 1 2057
= 4314 1
= 1 133
refl 135
law 20959
subst 20958 135 17 2057 20960
subst 2269 17 135 20961 2271
= 4314 128
+ 51 13399
+ 112 193
+ 127 6
= 1 20966
= 20966 1
+ 112 577
+ 127 7543
= 20970 1
+ 51 113
+ 51 7980
= 20973 577
refl 20972
law 20975
subst 20974 113 13399 20808 20976
+ 127 577
+ 51 128
= 20978 20979
spec 15967 51 15968
spec 20980 1 20981
subst 20971 20972 20964 20977 20982
= 20966 128
refl 20965
law 20985
subst 20984 193 577 18091 20986
subst 20968 20969 20964 20983 20987
subst 20967 20965 20964 20988 20986
+ 16308 1
+ 15715 5
= 20991 1
+ 15715 1
= 20993 20979
spec 7547 112 7548
spec 20994 1 20995
subst 20992 20972 20964 20977 20996
= 4314 13
refl 243
law 20999
subst 20998 242 16308 16514 21000
subst 20957 20990 20964 20997 21001
subst 20957 20964 20965 20989 21002
subst 20963 193 5 18823 21003
subst 20957 135 17 20962 21004
mp 244 20956 21005
intro 21006
mp 1769 2057 21007
intro 21008
gen 21009
mp 196 3332 21010
intro 21011
dne 21012
mp 247 2057 21013
intro 21014
= 112 113
= 1 5348
refl 5340
law 21018
subst 21017 5340 17 18451 21019
subst 21016 0 1 3319 21020
subst 2275 25 5 2057 21021
mp 37 2057 21022
intro 21023
dne 21024
mp 247 2057 21025
intro 21026
mp 192 21015 21027
intro 21028
dne 21029
mp 247 2057 21030
intro 21031
gen 21032
mp 107 2057 21033
intro 21034
dne 21035
intro 21036
intro 21037
gen 21038
gen 21039
mp 211 20955 21040
intro 21041
imp 238 4106
all 21043
imp 206 21044
all 21045
imp 97 89
imp 21047 3257
all 21048
ind 206
mp 97 2057 3285
intro 21051
dne 21052
intro 21053
gen 21054
mp 21049 21050 21055
spec 175 1 2057
spec 174 17 21057
spec 20618 1 2057
= 357 6
imp 21060 89
all 21061
imp 21062 89
imp 963 21063
spec 175 17 2057
spec 21064 1 21065
mp 121 21066 2057
subst 4219 193 5 18823 21067
mp 247 2057 21068
intro 21069
mp 633 21059 21070
mp 625 21058 21071
subst 19963 193 5 18823 21072
mp 3145 2057 21073
intro 21074
gen 21075
mp 196 3332 21076
intro 21077
dne 21078
mp 4106 2057 21079
intro 21080
spec 97 6 2057
subst 4172 0 1 3319 21082
mp 4106 2057 21083
intro 21084
mp 192 21081 21085
intro 21086
dne 21087
intro 21088
gen 21089
intro 21090
gen 21091
mp 21046 21056 21092
mp 207 21042 21093
intro 21094
imp 20911 89
= 6 193
imp 21097 89
all 21098
imp 21099 89
imp 21096 21100
imp 198 21101
all 21102
imp 461 89
= 0 193
imp 21105 89
all 21106
imp 21107 89
imp 21104 21108
ind 198
mp 461 2057 3099
intro 21111
dne 21112
intro 21113
mp 21109 21110 21114
= 193 193
spec 21098 1 2057
refl 193
law 21118
mp 21116 21117 21119
intro 21120
intro 21121
intro 21122
gen 21123
mp 21103 21115 21124
mp 199 21095 21125
intro 21126
spec 110 1 2057
spec 109 5 21128
subst 4856 5 1 2057 5118
mp 2171 21129 21130
mp 204 20535 21131
mp 5305 13632 21132
intro 21133
intro 21134
gen 21135
gen 21136
mp 190 21127 21137
intro 21138
nz 1
law 21140
= 20909 5338
+ 1 6
= 21143 18077
= 6 0
imp 21144 21145
+ 1 168
= 21147 13
= 168 5
imp 21148 21149
all 21150
spec 46 193 2057
spec 21151 0 21152
spec 21146 5 21153
= 20924 1
= 1 5340
refl 5338
law 21157
subst 21156 5338 5 5597 21158
subst 18027 5 5338 21159 2057
+ 17 7543
= 21161 1
+ 17 577
= 21163 18037
spec 15810 51 15811
spec 21164 1 21165
subst 21162 7545 18024 18035 21166
= 20924 25
subst 21168 193 577 18091 20929
subst 21155 16968 18024 21167 21169
subst 21155 18024 7 18066 21170
subst 21155 7 5338 21160 21171
mp 21142 21154 21172
mp 20911 21141 21173
mp 89 2057 21174
intro 21175
gen 21176
mp 179 2057 21177
intro 21178
dne 21179
intro 21180
gen 21181
mp 182 21139 21182
intro 21183
spec 20247 1 2057
+ 242 5
= 21186 193
= 1 135
refl 25
law 21189
subst 21188 25 5 2057 21190
subst 4856 5 25 21191 5118
= 21186 1
+ 51 42
s 25
s 135
= 1 21196
= 21196 1
+ 42 51
+ 5 112
+ 21200 51
= 21201 1
+ 1 18028
spec 16969 17 16971
+ 1 18046
+ 5 16497
= 21206 8
refl 21205
law 21208
subst 21207 18046 18028 18446 21209
+ 21200 1
= 21211 15808
spec 22 17 15529
spec 21212 51 21213
subst 21202 21205 21203 21210 21214
subst 21202 21203 21194 21204 21215
s 42
= 1 21201
+ 42 0
s 21219
+ 21200 0
s 21221
= 21222 193
add0 42
law 21224
refl 21220
law 21226
subst 21223 21219 42 21225 21227
addS 42 0
law 21229
subst 21202 21220 21217 21228 21230
refl 21199
law 21232
subst 21218 21199 21217 21231 21233
= 21196 193
spec 13400 1 13401
refl 21195
law 21237
subst 21235 25 42 21236 21238
subst 21198 21217 21199 21234 21239
subst 21198 21199 21194 21216 21240
subst 21197 21195 21194 21241 21238
+ 16308 5
= 21243 1
+ 51 135
= 21245 577
refl 18037
law 21247
subst 21246 25 42 21236 21248
= 20990 20972
spec 7547 17 7548
spec 21250 1 21251
subst 21244 18037 21194 21249 21252
= 21186 13
refl 169
law 21255
subst 21254 168 18028 18461 21256
subst 21193 18036 21194 21253 21257
subst 21193 21194 21195 21242 21258
subst 21187 25 5 21192 21259
mp 170 21185 21260
intro 21261
mp 20249 2057 21262
intro 21263
gen 21264
mp 107 2057 21265
intro 21266
dne 21267
intro 21268
gen 21269
gen 21270
mp 176 21184 21271
intro 21272
spec 130 1 2057
+ 113 5
= 21275 18
= 7981 113
= 7980 112
imp 21277 21278
= 13095 8
= 13094 5
imp 21280 21281
all 21282
spec 40 113 2057
spec 21283 17 21284
spec 21279 5 21285
+ 7980 17
= 21287 1
+ 1 21200
+ 133 5
= 1 21290
= 21290 1
+ 17 127
+ 21293 5
= 21294 1
+ 5 13399
spec 32 112 15826
+ 17 7980
= 21298 25
refl 15808
law 21300
subst 21299 113 13399 20808 21301
+ 21293 1
+ 17 128
= 21303 21304
spec 15488 112 15489
spec 21305 1 21306
subst 21295 15808 21296 21302 21307
subst 21295 21296 21289 21297 21308
= 21290 13
spec 15955 5 15956
refl 159
law 21312
subst 21310 135 21200 21311 21313
subst 21292 21211 21289 21309 21314
subst 21291 159 21289 21315 21313
+ 13399 5
+ 20730 17
= 21318 1
+ 1 135
+ 5 133
= 21321 8
refl 21320
law 21323
subst 21322 135 21200 21311 21324
+ 20730 1
= 21326 15975
spec 22 112 15529
spec 21327 5 21328
subst 21319 21320 21289 21325 21329
= 21287 42
refl 21275
law 21332
subst 21331 113 13399 20808 21333
subst 21288 21317 21289 21330 21334
subst 21288 21289 159 21316 21335
subst 21288 159 18 2057 21336
mp 21276 21286 21337
mp 114 21274 21338
intro 21339
mp 132 2057 21340
intro 21341
gen 21342
mp 162 2057 21343
intro 21344
dne 21345
intro 21346
gen 21347
gen 21348
gen 21349
mp 167 21273 21350
intro 21351
+ 8977 1
= 21353 146
imp 21354 89
all 21355
imp 21356 89
+ 8979 1
= 21358 8977
imp 21359 89
all 21360
imp 21361 89
+ 8475 8988
+ 8977 21363
= 21364 146
spec 21360 21363 2057
+ 8521 64
+ 8979 21367
= 21368 5725
= 1 15386
refl 811
law 21371
subst 21370 811 127 2057 21372
subst 2277 127 811 21373 2279
* 15386 5
+ 8521 21375
+ 8979 21376
* 15386 1
= 21377 21378
= 1 7980
refl 113
law 21381
subst 21380 113 17 2057 21382
subst 2269 17 113 21383 2271
= 21377 1
+ 8475 8477
+ 9017 21386
+ 64 21387
* 811 113
* 15386 7980
= 1 21390
= 21390 1
+ 5 253
* 21393 13399
+ 17 255
* 21395 20730
= 21396 1
+ 64 8475
+ 9017 8477
+ 21398 21399
+ 5691 8521
+ 6361 8494
+ 21401 21402
= 21403 1
+ 8475 21399
+ 64 21405
+ 8521 21402
+ 5691 21407
= 21408 9241
+ 8521 15460
+ 6361 17487
= 21410 21411
spec 18505 9017 18506
spec 21412 8477 21413
refl 21406
law 21415
subst 21409 21405 21387 21414 21416
+ 21401 1
= 21418 20830
spec 10150 8475 10151
spec 21419 21399 21420
subst 21404 21406 21388 21417 21421
* 5 13399
* 253 13399
+ 21423 21424
* 17 20730
* 255 20730
+ 21426 21427
= 21428 1
+ 21398 21424
+ 21401 21427
= 21431 21418
= 21427 1
+ 9025 8977
+ 6369 8979
= 21435 1
+ 9017 8977
+ 6361 8979
= 21438 15460
refl 21437
law 21440
subst 21439 8977 8477 8982 21441
+ 1 8979
= 21435 21443
refl 21434
law 21445
subst 21444 9025 9017 9030 21446
subst 21436 21437 21399 21442 21447
* 255 8
+ 6369 5675
= 21449 21450
spec 9105 1 9106
spec 21451 112 21452
subst 21433 21434 21399 21448 21453
refl 21430
law 21455
subst 21432 21424 21399 21454 21456
+ 1 21427
= 21428 21458
= 21426 1
+ 59 8475
+ 69 8521
= 21462 18325
refl 21461
law 21464
subst 21463 59 64 2291 21465
spec 72 112 9671
subst 21460 21461 21398 21466 21467
refl 21425
law 21469
subst 21459 21423 21398 21468 21470
subst 21429 21430 21400 21457 21471
* 21395 1
+ 70 5675
= 21473 21474
spec 9285 253 9286
spec 21475 13399 21476
subst 21397 21425 21400 21472 21477
subst 21397 21400 21388 21422 21478
* 21393 113
* 21395 7980
= 21481 21473
refl 21480
law 21483
subst 21482 113 13399 20808 21484
* 1 7980
= 21390 21486
spec 7648 5 7649
refl 21389
law 21489
subst 21487 811 21393 21488 21490
subst 21392 21480 21394 21485 21491
subst 21392 21394 21388 21479 21492
subst 21391 21389 21388 21493 21490
+ 9017 8475
+ 64 21495
+ 8477 21496
+ 6361 8521
+ 5691 21498
+ 8494 21499
= 21500 1
+ 8477 21495
+ 64 21502
+ 8494 21498
+ 5691 21504
= 21505 9241
= 21504 1
+ 8477 8475
+ 9017 21508
+ 8494 8521
+ 6361 21510
= 21511 15460
+ 8494 1
+ 1 8494
= 21513 21514
spec 15 8477 2057
spec 21515 8475 21516
refl 21509
law 21518
subst 21512 21508 21386 21517 21519
+ 8494 15460
+ 6361 21513
= 21521 21522
+ 8515 8
+ 8515 1
+ 5 21525
= 21524 21526
all 21527
spec 34 8477 2057
spec 21528 9017 21529
spec 21523 8475 21530
subst 21507 21509 21387 21520 21531
refl 21503
law 21533
subst 21506 21502 21387 21532 21534
+ 8494 9241
+ 5691 21513
= 21536 21537
spec 21528 64 21529
spec 21538 21495 21539
subst 21501 21503 21388 21535 21540
* 811 1
+ 8475 21542
+ 8477 21543
+ 8494 21376
= 21545 21513
= 21376 1
+ 64 9017
+ 8475 21548
+ 5691 6361
+ 8521 21550
= 21551 1
+ 8475 9017
+ 64 21553
+ 8521 6361
+ 5691 21555
= 21556 9241
spec 18326 9017 18327
refl 21554
law 21559
subst 21557 21553 21495 21558 21560
spec 20831 9017 20832
subst 21552 21554 21496 21561 21562
= 21376 17487
= 21375 1
* 21393 1
* 21395 5
= 21567 1
+ 59 9025
+ 69 6369
= 21570 1
+ 64 9025
+ 5691 6369
= 21573 9241
refl 21572
law 21575
subst 21574 9025 9017 9030 21576
= 21570 9685
refl 21569
law 21579
subst 21578 59 64 2291 21580
subst 21571 21572 21548 21577 21581
spec 21475 1 21476
subst 21568 21569 21548 21582 21583
= 21375 64
refl 21542
law 21586
subst 21585 811 21393 21488 21587
subst 21565 21566 21548 21584 21588
refl 21543
law 21590
subst 21564 21542 21548 21589 21591
subst 21547 21549 21496 21563 21592
refl 21544
law 21594
subst 21546 21543 21496 21593 21595
+ 1 21376
= 21377 21597
+ 8977 21543
refl 21599
law 21600
subst 21598 8977 8477 8982 21601
subst 21385 21544 21497 21596 21602
subst 21385 21497 21388 21541 21603
subst 21385 21388 21389 21494 21604
subst 21379 113 17 21384 21605
subst 21369 811 127 21374 21606
mp 21365 21366 21607
intro 21608
mp 21362 2057 21609
intro 21610
gen 21611
mp 116 2057 21612
intro 21613
dne 21614
mp 21357 2057 21615
intro 21616
gen 21617
mp 131 2057 21618
intro 21619
dne 21620
intro 21621
intro 21622
gen 21623
gen 21624
gen 21625
gen 21626
mp 158 21352 21627
intro 21628
+ 254 1
= 21630 133
imp 21631 89
all 21632
imp 21633 89
+ 2403 1
= 21635 254
imp 21636 89
all 21637
imp 21638 89
+ 254 8
= 21640 133
spec 21637 8 2057
+ 2403 18
= 21643 13399
+ 15386 1
= 21643 21645
= 21643 1
+ 112 253
+ 5 21648
+ 1 21649
+ 811 113
+ 15386 7980
= 1 21652
= 21652 1
+ 21393 13399
+ 21395 20730
= 21656 1
+ 1 21648
+ 5 21658
spec 32 21648 15826
+ 253 13399
+ 5 21661
+ 255 20730
+ 17 21663
= 21664 25
= 21663 1
+ 1 254
+ 5 2403
= 21668 8
spec 7648 112 7649
refl 21667
law 21671
subst 21669 254 21648 21670 21672
+ 255 8
+ 5 1150
= 21674 21675
spec 7509 1 7510
spec 21676 112 21677
subst 21666 21667 21658 21673 21678
refl 21662
law 21680
subst 21665 21661 21658 21679 21681
+ 21395 1
+ 17 1150
= 21683 21684
spec 15488 253 15489
spec 21685 13399 21686
subst 21657 21662 21659 21682 21687
subst 21657 21659 21650 21660 21688
+ 21393 113
+ 21395 7980
= 21691 21683
refl 21690
law 21693
subst 21692 113 13399 20808 21694
+ 1 7980
= 21652 21696
refl 21651
law 21698
subst 21697 811 21393 21488 21699
subst 21654 21690 21655 21695 21700
subst 21654 21655 21650 21689 21701
subst 21653 21651 21650 21702 21699
+ 21648 13
+ 127 255
+ 21705 15538
= 21706 1
+ 1 21393
+ 112 21708
+ 5 21395
+ 127 21710
= 21711 1
+ 112 21393
+ 1 21713
+ 127 21395
+ 5 21715
= 21716 8
+ 127 25
= 21718 21304
spec 15967 5 15968
spec 21719 253 21720
refl 21714
law 21722
subst 21717 21713 21649 21721 21723
spec 15976 21393 15977
subst 21712 21714 21650 21724 21725
+ 253 13
+ 112 21727
+ 255 15538
+ 127 21729
= 21730 128
= 21729 1
+ 1 811
+ 5 15386
= 21734 8
refl 21733
law 21736
subst 21735 811 21393 21488 21737
spec 21676 5 21677
subst 21732 21733 21708 21738 21739
refl 21728
law 21741
subst 21731 21727 21708 21740 21742
+ 21705 1
+ 127 1150
= 21744 21745
+ 811 1
= 21747 15964
all 21748
spec 23 112 2057
spec 21749 253 21750
spec 21746 13 21751
subst 21707 21728 21709 21743 21752
subst 21707 21709 21650 21726 21753
+ 21648 8
+ 21705 18
= 21756 21744
refl 21755
law 21758
subst 21757 8 13 15768 21759
+ 1 18
= 21643 21761
refl 21640
law 21763
subst 21762 254 21648 21670 21764
subst 21647 21755 21704 21760 21765
subst 21647 21704 21650 21754 21766
subst 21647 21650 21651 21703 21767
subst 21646 113 17 21384 21768
subst 21644 811 127 21374 21769
mp 21641 21642 21770
intro 21771
mp 21639 2057 21772
intro 21773
gen 21774
mp 116 2057 21775
intro 21776
dne 21777
mp 21634 2057 21778
intro 21779
gen 21780
mp 131 2057 21781
intro 21782
dne 21783
intro 21784
intro 21785
gen 21786
gen 21787
gen 21788
gen 21789
mp 145 21629 21790
intro 21791
= 7982 17
spec 20162 8 2057
+ 253 18
= 21795 1
= 21795 13
= 1 13094
subst 21798 7980 112 2057 13223
subst 3620 112 7980 21799 3622
+ 1 20730
+ 13094 5
= 1 21802
= 21802 1
+ 13396 5
= 21805 1
+ 5 10623
spec 32 127 15826
+ 17 811
= 21809 25
spec 10130 1 10131
refl 15975
law 21812
subst 21810 128 10623 21811 21813
+ 13396 1
+ 17 3483
= 21815 21816
spec 15488 127 15489
spec 21817 1 21818
subst 21806 15975 21807 21814 21819
subst 21806 21807 21801 21808 21820
= 21802 13
spec 10130 5 10131
refl 7981
law 21824
subst 21822 7980 20730 21823 21825
subst 21804 21326 21801 21821 21826
subst 21803 7981 21801 21827 21825
+ 127 13
+ 253 15538
= 21830 1
+ 5 13094
= 21832 8
refl 21696
law 21834
subst 21833 7980 20730 21823 21835
all 21676
spec 34 127 2057
spec 21837 1 21838
spec 15966 5 21839
subst 21831 21696 21801 21836 21840
= 21795 3483
refl 7982
law 21843
subst 21842 8 13 15768 21844
subst 21796 21829 21801 21841 21845
subst 21796 21801 7981 21828 21846
subst 21797 7980 112 21800 21847
subst 21796 113 17 21384 21848
mp 21793 21794 21849
intro 21850
mp 20164 2057 21851
intro 21852
gen 21853
mp 116 2057 21854
intro 21855
dne 21856
mp 15066 2057 21857
intro 21858
gen 21859
mp 116 2057 21860
intro 21861
dne 21862
intro 21863
intro 21864
gen 21865
gen 21866
gen 21867
mp 126 21792 21868
intro 21869
= 5338 1
spec 106 0 2057
= 5340 1
subst 21873 5 1 2057 5597
mp 21871 21872 21874
intro 21875
intro 21876
gen 21877
gen 21878
mp 111 21870 21879
intro 21880
= 18072 193
spec 100 51 2057
= 1 6
subst 21884 193 577 18091 21119
subst 18076 577 193 21885 18074
mp 21882 21883 21886
intro 21887
gen 21888
mp 103 21881 21889
intro 21890
spec 95 1 2057
spec 3 1 2057
mp 3 21892 21893
intro 21894
gen 21895
mp 98 21891 21896
intro 21897
= 18077 1
spec 90 0 2057
mp 21899 21900 18081
intro 21901
gen 21902
mp 93 21898 21903
intro 21904
* 69 193
* 17 221
= 21906 21907
imp 84 21908
all 21909
* 5 2286
= 525 21911
ind 84
* 5 0
* 17 0
= 21915 70
= 1 21914
mul0 1
law 21918
refl 2286
law 21920
subst 21917 2286 0 21919 21921
refl 21914
law 21923
subst 21916 0 2286 21922 21924
= 1 21915
mul0 5
law 21927
subst 21926 21914 0 21928 21924
subst 2124 21914 21911 21925 21929
mul0 59
law 21931
subst 2282 0 21911 21930 21932
mp 21912 21913 21933
* 693 6
= 21935 1
+ 82 69
* 693 5
+ 21938 693
= 21939 1
+ 83 69
+ 18746 693
= 21942 1
+ 59 5
* 17 21944
+ 69 17
* 112 21946
= 21947 599
= 1 20704
mulS 5 1
law 21950
refl 221
law 21952
subst 21949 221 21944 21951 21953
refl 21945
law 21955
subst 21948 21944 221 21954 21956
= 1 21947
+ 69 1
* 112 21959
+ 18746 599
= 21960 21961
spec 16367 59 16368
spec 21962 5 21963
subst 21958 21945 21941 21964 21956
subst 21943 21945 21907 21957 21965
= 21939 17833
refl 21937
law 21968
subst 21967 82 83 2057 21969
subst 21940 21941 21907 21966 21970
mulS 69 1
law 21972
subst 21936 21937 21907 21971 21973
intro 21974
gen 21975
mp 21910 21934 21976
gen 21977
gen 21978
mp 87 21905 21979
intro 21980
* 6594 5
= 21982 1
* 1 18
* 5 6594
= 21985 1
+ 2288 64
+ 8475 5691
= 21988 1
+ 70 64
+ 148 5691
+ 148 1
= 21991 21992
spec 66 1 2057
spec 65 5 21994
refl 21990
law 21996
subst 21993 64 59 21995 21997
= 21988 20784
spec 65 17 21994
refl 21987
law 22001
subst 21999 2288 70 22000 22002
subst 21989 21990 77 21998 22003
* 5 113
+ 8475 59
= 22005 22006
spec 73 17 15628
spec 22007 5 22008
subst 21986 21987 77 22004 22009
* 6594 1
* 1 6594
= 22011 22012
spec 66 18 2057
spec 22013 1 22014
subst 21983 21984 77 22010 22015
gen 22016
gen 22017
gen 22018
mp 81 21981 22019
intro 22020
* 17 20909
+ 69 220
= 22022 22023
imp 72 22024
all 22025
* 5 18077
+ 59 21914
= 22027 22028
ind 72
* 17 5338
= 22031 1
= 69 1
+ 59 0
+ 69 0
= 22035 21959
refl 22034
law 22037
subst 22036 0 21914 21929 22038
= 1 22035
add0 59
law 22041
subst 22040 22034 59 22042 22038
subst 22033 22034 22028 22039 22043
= 22031 70
refl 22027
law 22046
subst 22045 18077 1 18081 22047
subst 22032 59 22028 22044 22048
mp 22029 22030 22049
* 112 20924
= 22051 1
* 17 9
* 112 20922
= 22054 1
+ 68 17
* 112 18
+ 22057 112
= 22058 1
+ 71 17
+ 693 148
+ 22061 112
= 22062 1
+ 70 17
+ 69 22064
+ 148 112
+ 693 22066
+ 693 1
= 22067 22068
mulS 17 1
law 22070
subst 20624 220 22064 22071 20626
refl 22065
law 22073
subst 22069 22064 220 22072 22074
+ 22061 1
+ 693 21992
= 22076 22077
+ 10324 5
+ 22079 1
+ 10324 8
= 22080 22081
all 22082
spec 23 69 2057
spec 22083 70 22084
spec 22078 17 22085
subst 22063 22065 22023 22075 22086
= 22058 13399
refl 22056
law 22089
subst 22088 68 71 2057 22090
subst 22059 22060 22023 22087 22091
mulS 17 8
law 22093
subst 22055 22056 22023 22092 22094
= 22051 599
refl 22022
law 22097
subst 22096 20909 9 20927 22098
subst 22052 22053 22023 22095 22099
intro 22100
gen 22101
mp 22026 22050 22102
gen 22103
gen 22104
mp 75 22021 22105
intro 22106
= 221 19604
imp 65 22108
all 22109
= 2286 48
ind 65
= 21914 1
* 0 5
= 1 22114
spec 49 1 2057
refl 48
law 22117
subst 22115 48 0 22116 22118
subst 22113 0 48 22119 21919
mp 22111 22112 22120
= 20704 1
= 21946 1
+ 64 5
= 1 12572
spec 62 1 2057
spec 61 5 22126
refl 19604
law 22128
subst 22125 19604 22124 22127 22129
= 21946 42
refl 21944
law 22132
subst 22131 59 64 2057 22133
subst 22123 22124 19604 22130 22134
subst 22122 21944 19604 22135 21951
intro 22136
gen 22137
mp 22110 22121 22138
gen 22139
mp 67 22107 22140
intro 22141
* 6 193
+ 221 193
= 22143 22144
imp 61 22145
all 22146
+ 2286 0
= 19727 22148
ind 61
= 19731 1
+ 21914 0
= 1 22152
add0 2286
law 22154
refl 22148
law 22156
subst 22153 22148 2286 22155 22157
subst 2124 2286 22148 22158 21922
subst 22151 0 22148 22159 19735
mp 22149 22150 22160
* 168 6
= 22162 1
+ 294 168
= 22164 1
+ 60 6
+ 69 5
+ 22167 168
= 22168 1
+ 60 5
s 22170
+ 22167 17
s 22172
= 22173 1
+ 21944 1
s 22175
+ 21946 5
s 22177
= 22178 1
+ 21944 193
+ 21946 6
= 22181 21143
refl 22180
law 22183
subst 22182 21944 221 21954 22184
= 1 22181
addS 21944 1
law 22187
subst 22186 22180 22176 22188 22184
subst 22179 22180 22144 22185 22189
= 22173 193
+ 22167 1
+ 21959 5
= 22192 22193
+ 781 1
+ 22068 5
= 22195 22196
all 22197
spec 29 59 2057
spec 22198 1 22199
spec 22194 5 22200
refl 22171
law 22202
subst 22191 22170 22175 22201 22203
subst 22174 22176 22144 22190 22204
addS 60 5
law 22206
subst 22169 22171 22144 22205 22207
= 22164 21147
subst 22209 58 60 2057 19851
subst 22165 22166 22144 22208 22210
mulS 6 1
law 22212
subst 22163 19849 22144 22211 22213
intro 22214
gen 22215
mp 22147 22161 22216
gen 22217
mp 63 22142 22218
intro 22219
* 51 193
= 22221 193
imp 56 22222
all 22223
* 51 0
= 22225 0
ind 56
mul0 51
law 22228
mp 22226 22227 22229
* 51 6
= 22231 1
+ 55 51
+ 259 51
= 22234 1
+ 55 0
s 22236
+ 259 0
s 22238
= 22239 1
s 55
= 260 193
refl 22241
law 22243
subst 22242 55 1 2057 22244
= 22239 193
add0 55
law 22247
refl 22237
law 22249
subst 22246 22236 55 22248 22250
subst 22240 22241 193 22245 22251
addS 55 0
law 22253
subst 22235 22237 193 22252 22254
mulS 51 1
law 22256
subst 22232 22233 193 22255 22257
intro 22258
gen 22259
mp 22224 22230 22260
mp 57 22220 22261
intro 22262
= 5602 1
+ 2286 1
+ 21914 5
= 22266 1
= 22266 13
refl 22265
law 22269
subst 22268 2286 0 21919 22270
subst 22267 2 1 21893 22271
mulS 1 0
law 22273
subst 22264 22265 1 22272 22274
gen 22275
mp 54 22263 22276
intro 22277
* 0 193
= 22279 0
imp 49 22280
all 22281
* 0 0
= 22283 0
ind 49
mul0 0
law 22286
mp 22284 22285 22287
* 0 6
= 22289 1
+ 48 0
+ 22114 0
= 22292 1
add0 48
law 22294
subst 22293 48 0 2057 22295
mulS 0 1
law 22297
subst 22290 22291 0 22296 22298
intro 22299
gen 22300
mp 22282 22288 22301
mp 50 22278 22302
intro 22303
= 113 25
imp 22305 4211
= 128 8
imp 22307 20637
all 22308
spec 40 17 2057
spec 22309 5 22310
spec 22306 1 22311
= 135 1
= 21200 1
spec 14 5 18073
subst 22314 13 8 22315 2057
subst 22313 42 8 22316 21236
mp 36 22312 22317
intro 22318
gen 22319
gen 22320
gen 22321
mp 47 22304 22322
intro 22323
+ 17 193
= 22325 20909
imp 22326 37
imp 38 22327
all 22328
= 5338 18077
imp 22330 104
ind 38
subst 21873 18077 1 18081 2057
subst 4966 5338 1 22333 21159
intro 22334
mp 22331 22332 22335
= 21195 9
inj 25 8
law 22338
+ 112 6
= 22340 1
subst 22341 20909 9 20927 2057
= 1 22340
addS 17 1
law 22344
refl 22325
law 22346
subst 22343 22325 21195 22345 22347
subst 21198 22325 9 22342 22348
mp 22337 22339 22349
mp 36 2057 22350
intro 22351
intro 22352
gen 22353
mp 22329 22336 22354
gen 22355
gen 22356
mp 41 22324 22357
intro 22358
+ 112 18
= 22360 1
+ 6594 5
= 22362 1
+ 15538 1
+ 17 112
+ 22365 1
= 22366 16227
spec 15488 17 15489
spec 22367 1 22368
= 22362 13
spec 13400 5 13401
refl 19
law 22372
subst 22370 18 15538 22371 22373
subst 22363 22364 31 22369 22374
= 1 22362
+ 6594 1
= 22377 16226
spec 7984 5 7985
spec 22378 1 22379
subst 22376 19 20 22380 22373
subst 22361 19 31 22375 22381
gen 22382
gen 22383
gen 22384
mp 35 22359 22385
intro 22386
+ 17 13
+ 135 17
= 1 22389
spec 7984 1 7985
spec 15487 5 22391
refl 26
law 22393
subst 22390 26 22388 22392 22394
= 22360 113
refl 20
law 22397
subst 22396 8 13 15768 22398
subst 22361 22388 26 22395 22399
subst 22363 20 26 22400 22380
gen 22401
gen 22402
gen 22403
mp 30 22387 22404
intro 22405
+ 18 193
+ 17 20909
= 22407 22408
imp 21 22409
all 22410
+ 8 0
+ 5 18077
= 22412 22413
ind 21
+ 18 0
= 22416 1
= 18 25
= 1 5338
refl 18077
law 22420
subst 22419 18077 1 18081 22421
subst 22418 1 18077 22422 5144
add0 8
law 22424
subst 22417 8 22413 22423 22425
mp 22414 22415 22426
+ 6594 6
= 22428 1
s 19
s 22362
= 22431 1
s 20
s 22360
= 22434 1
+ 17 9
+ 112 20922
= 22437 113
refl 22436
law 22439
subst 22438 9 20909 20930 22440
= 1 22437
addS 17 8
law 22443
subst 22442 22436 22433 22444 22440
subst 22435 22436 22408 22441 22445
= 22431 193
refl 22430
law 22448
subst 22447 19 20 2057 22449
subst 22432 22433 22408 22446 22450
addS 18 1
law 22452
subst 22429 22430 22408 22451 22453
intro 22454
gen 22455
mp 22411 22427 22456
gen 22457
gen 22458
mp 24 22406 22459
intro 22460
= 20909 18019
imp 14 22462
all 22463
= 18077 2
ind 14
= 1 11600
refl 2
law 22468
subst 22467 2 1 21893 22469
subst 21871 1 2 22470 18081
mp 22465 22466 22471
s 13
= 1 18022
spec 11 1 2057
spec 10 5 22475
subst 22474 18019 22473 22476 18093
= 20922 193
refl 9
law 22479
subst 22478 8 13 2057 22480
subst 20923 22473 18019 22477 22481
subst 21155 9 18019 22482 20927
intro 22483
gen 22484
mp 22464 22472 22485
gen 22486
mp 16 22461 22487
intro 22488
+ 6 193
s 20909
= 22490 22491
imp 10 22492
all 22493
+ 193 0
= 22495 18078
ind 10
+ 6 0
= 22498 1
subst 21097 1 18077 22422 21119
add0 193
law 22501
subst 22499 193 18078 22500 22502
mp 22496 22497 22503
+ 168 6
= 22505 1
s 7
s 18025
= 22508 1
s 9
s 20922
= 22511 193
refl 22510
law 22513
subst 22512 9 20909 20930 22514
= 22508 193
refl 22507
law 22517
subst 22516 7 9 2057 22518
subst 22509 22510 22491 22515 22519
addS 6 1
law 22521
subst 22506 22507 22491 22520 22522
intro 22523
gen 22524
mp 22494 22504 22525
gen 22526
mp 12 22489 22527
intro 22528
+ 0 193
= 22530 193
imp 3 22531
all 22532
+ 0 0
= 22534 0
ind 3
mp 22535 22536 5240
+ 0 6
= 22538 1
s 2
s 11600
= 22541 193
refl 22540
law 22543
subst 22542 2 1 2057 22544
addS 0 1
law 22546
subst 22539 22540 193 22545 22547
intro 22548
gen 22549
mp 22533 22537 22550
mp 4 22529 22551"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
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
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 1 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 7 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → False) → ((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False)) → ((((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = 0))) → False)) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((((∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = 0))) → False) → (∃ n2 : Nat, ((n1 + n2) = n0))) → ((∃ n2 : Nat, ((n1 + n2) = n0)) ∧ (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n2 = 0))))) → False))) :=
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
