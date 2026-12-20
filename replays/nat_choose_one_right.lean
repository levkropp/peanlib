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
  peanis_table% "v n2
s 0
v n0
+ 1 2
z
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 10 11
+ 5 2
= 13 0
imp 14 7
all 15
imp 16 7
v n3
+ 5 18
v n5
= 19 20
s 5
+ 22 2
v n1
* 5 24
s 25
= 23 26
imp 27 7
all 28
imp 29 7
* 2 26
+ 31 5
= 0 32
imp 33 7
all 34
imp 35 7
imp 36 7
imp 30 37
imp 38 7
v n10
= 3 40
imp 41 7
all 42
imp 43 7
s 24
+ 45 2
* 1 18
s 47
= 46 48
imp 49 7
all 50
imp 51 7
v n4
* 2 48
+ 54 24
= 53 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 52 60
imp 61 7
* 1 24
s 63
+ 64 2
s 1
* 66 18
s 67
= 65 68
imp 69 7
all 70
imp 71 7
* 2 68
+ 73 63
= 53 74
imp 75 7
all 76
imp 77 7
imp 78 7
imp 72 79
imp 80 7
imp 62 81
imp 44 82
all 83
all 84
s 20
+ 86 2
v n8
s 88
* 89 24
s 90
= 87 91
imp 92 7
all 93
imp 94 7
* 2 91
+ 96 20
= 0 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 104 7
imp 85 105
imp 106 7
imp 107 7
imp 39 108
imp 109 7
imp 110 7
all 111
imp 112 7
imp 113 7
all 114
imp 115 7
imp 10 82
all 117
all 118
s 53
+ 120 2
* 22 24
s 122
= 121 123
imp 124 7
all 125
imp 126 7
* 2 123
+ 128 53
= 0 129
imp 130 7
all 131
imp 132 7
imp 133 7
imp 127 134
imp 135 7
imp 136 7
imp 119 137
imp 138 7
imp 139 7
imp 39 140
imp 141 7
imp 142 7
all 143
imp 144 7
imp 145 7
all 146
imp 147 7
= 3 88
imp 149 7
all 150
imp 151 7
imp 152 82
all 153
all 154
s 18
+ 156 2
v n6
s 158
* 159 24
s 160
= 157 161
imp 162 7
all 163
imp 164 7
* 2 161
+ 166 18
= 0 167
imp 168 7
all 169
imp 170 7
imp 171 7
imp 165 172
imp 173 7
imp 174 7
imp 155 175
imp 176 7
imp 177 7
imp 39 178
imp 179 7
imp 180 7
all 181
imp 182 7
imp 183 7
all 184
imp 185 7
* 24 2
* 187 53
= 188 0
imp 189 7
imp 186 190
imp 191 7
imp 192 7
imp 148 193
imp 194 7
imp 195 7
imp 116 196
imp 197 7
imp 198 7
imp 21 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 204 7
all 205
imp 206 7
imp 207 7
all 208
imp 209 7
imp 210 7
all 211
imp 212 7
imp 17 213
imp 214 7
imp 12 215
imp 216 7
= 2 24
imp 217 218
all 219
all 220"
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
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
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
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 0 0
imp 186 1434
+ 127 112
= 1436 446
= 1046 1224
imp 1438 89
all 1439
imp 1440 89
+ 1229 446
= 17 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1441 1447
imp 1448 89
imp 1449 89
imp 1221 1450
imp 1451 89
imp 1452 89
imp 258 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 169 798
imp 1462 89
all 1463
imp 1464 89
imp 1465 297
all 1466
all 1467
* 1022 5
s 1469
= 637 1470
imp 1471 89
all 1472
imp 1473 89
* 1 1470
+ 1475 127
= 17 1476
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
imp 1474 1481
imp 1482 89
imp 1483 89
imp 1468 1484
imp 1485 89
imp 1486 89
imp 258 1487
imp 1488 89
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
* 59 0
= 1496 17
imp 1497 89
imp 1146 1498
imp 1499 89
imp 1500 89
imp 1495 1501
imp 1502 89
imp 1503 89
imp 1461 1504
imp 1505 89
imp 1506 89
imp 1437 1507
imp 1508 89
imp 1509 89
all 1510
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
imp 204 1521
imp 1522 89
imp 1435 1523
imp 1524 89
imp 186 1525
all 1526
all 1527
imp 1251 1176
imp 1146 1529
imp 1249 1530
imp 1214 1531
imp 1178 1532
all 1533
all 1534
all 1535
all 1536
all 1537
all 1538
all 1539
+ 380 17
= 1541 127
= 1046 127
imp 1543 89
all 1544
imp 1545 89
imp 1546 1306
= 128 446
imp 1548 89
all 1549
imp 1550 89
+ 597 112
= 1552 765
= 169 1047
imp 1554 89
all 1555
imp 1556 89
imp 1557 297
all 1558
all 1559
s 1179
* 1561 5
s 1562
= 1046 1563
imp 1564 89
all 1565
imp 1566 89
* 1 1563
+ 1568 446
= 17 1569
imp 1570 89
all 1571
imp 1572 89
imp 1573 89
imp 1567 1574
imp 1575 89
imp 1576 89
imp 1560 1577
imp 1578 89
imp 1579 89
imp 258 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1585 89
all 1586
imp 1587 89
= 637 1323
imp 1589 89
all 1590
imp 1591 89
+ 1328 127
= 17 1593
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 1592 1598
imp 1599 89
imp 1600 89
imp 1320 1601
imp 1602 89
imp 1603 89
imp 258 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 1378
imp 1613 89
imp 1614 89
imp 1588 1615
imp 1616 89
imp 1617 89
imp 1553 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1551 1632
imp 1633 89
imp 1547 1634
imp 1635 89
= 1046 636
imp 1637 89
all 1638
imp 1639 89
imp 1640 191
= 637 446
imp 1642 89
all 1643
imp 1644 89
+ 1022 112
= 1646 765
= 169 1085
imp 1648 89
all 1649
imp 1650 89
imp 1651 297
all 1652
all 1653
s 1321
* 1655 5
s 1656
= 637 1657
imp 1658 89
all 1659
imp 1660 89
* 1 1657
+ 1662 127
= 17 1663
imp 1664 89
all 1665
imp 1666 89
imp 1667 89
imp 1661 1668
imp 1669 89
imp 1670 89
imp 1654 1671
imp 1672 89
imp 1673 89
imp 258 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 1272
imp 1683 89
imp 1684 89
imp 1588 1685
imp 1686 89
imp 1687 89
imp 1647 1688
imp 1689 89
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1645 1702
imp 1703 89
imp 1641 1704
imp 1705 89
s 638
+ 1707 1
= 1708 636
imp 1709 89
all 1710
imp 1711 89
imp 1712 216
= 1646 1222
= 169 1048
imp 1715 89
all 1716
imp 1717 89
imp 1718 297
all 1719
all 1720
s 1561
* 1722 5
s 1723
= 1046 1724
imp 1725 89
all 1726
imp 1727 89
* 1 1724
+ 1729 446
= 17 1730
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
imp 1728 1735
imp 1736 89
imp 1737 89
imp 1721 1738
imp 1739 89
imp 1740 89
imp 258 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
+ 446 127
* 59 1750
= 1751 17
imp 1752 89
imp 1146 1753
imp 1754 89
imp 1755 89
imp 1682 1756
imp 1757 89
imp 1758 89
imp 1749 1759
imp 1760 89
imp 1761 89
imp 1714 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 642 1776
imp 1777 89
imp 1713 1778
imp 1779 89
imp 1706 1780
imp 1636 1781
imp 1542 1782
all 1783
all 1784
all 1785
all 1786
all 1787
= 51 0
imp 180 1789
= 1436 127
= 1046 1470
imp 1792 89
all 1793
imp 1794 89
+ 1475 446
= 17 1796
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
imp 1795 1801
imp 1802 89
imp 1803 89
imp 1468 1804
imp 1805 89
imp 1806 89
imp 258 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
* 59 51
= 1816 17
imp 1817 89
imp 1146 1818
imp 1819 89
imp 1820 89
imp 1495 1821
imp 1822 89
imp 1823 89
imp 1815 1824
imp 1825 89
imp 1826 89
imp 1791 1827
imp 1828 89
imp 1829 89
all 1830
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
imp 92 1841
imp 1842 89
imp 1790 1843
imp 1844 89
all 1845
= 637 380
imp 1847 89
all 1848
imp 1849 89
imp 1850 191
= 740 127
imp 1852 89
all 1853
imp 1854 89
+ 848 112
= 1856 597
= 169 1561
imp 1858 89
all 1859
imp 1860 89
imp 1861 297
all 1862
all 1863
s 1187
* 1865 5
s 1866
= 637 1867
imp 1868 89
all 1869
imp 1870 89
* 1 1867
+ 1872 127
= 17 1873
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
imp 1871 1878
imp 1879 89
imp 1880 89
imp 1864 1881
imp 1882 89
imp 1883 89
imp 258 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 1272
imp 1893 89
imp 1894 89
imp 1348 1895
imp 1896 89
imp 1897 89
imp 1857 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1855 1912
imp 1913 89
imp 1851 1914
imp 1915 89
+ 859 1
= 1917 380
imp 1918 89
all 1919
imp 1920 89
imp 1921 216
= 740 636
imp 1923 89
all 1924
imp 1925 89
= 1856 1022
= 1046 1657
imp 1928 89
all 1929
imp 1930 89
+ 1662 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1654 1940
imp 1941 89
imp 1942 89
imp 258 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1892 1756
imp 1952 89
imp 1953 89
imp 1951 1954
imp 1955 89
imp 1956 89
imp 1927 1957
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
imp 1968 89
all 1969
imp 1970 89
imp 1926 1971
imp 1972 89
imp 1922 1973
imp 1974 89
imp 1916 1975
imp 1402 1976
all 1977
all 1978
all 1979
all 1980
= 7 0
imp 1982 89
all 1983
imp 1984 89
imp 1985 1789
+ 0 112
= 1987 127
= 637 245
imp 1989 89
all 1990
imp 1991 89
+ 250 127
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 300 2001
imp 2002 89
imp 2003 89
imp 258 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 1821
imp 2013 89
imp 2014 89
imp 1815 2015
imp 2016 89
imp 2017 89
imp 1988 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 97 2032
imp 2033 89
imp 1986 2034
imp 2035 89
all 2036
= 7 51
imp 2038 89
all 2039
imp 2040 89
imp 2041 191
+ 51 112
= 2043 127
= 169 51
imp 2045 89
all 2046
imp 2047 89
imp 2048 297
all 2049
all 2050
* 242 5
s 2052
= 637 2053
imp 2054 89
all 2055
imp 2056 89
* 1 2053
+ 2058 127
= 17 2059
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
imp 2057 2064
imp 2065 89
imp 2066 89
imp 2051 2067
imp 2068 89
imp 2069 89
imp 258 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 1272
imp 2079 89
imp 2080 89
imp 1815 2081
imp 2082 89
imp 2083 89
imp 2044 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 326 2098
imp 2099 89
imp 2042 2100
imp 2101 89
all 2102
imp 2048 1306
= 2043 446
imp 2078 1378
imp 2106 89
imp 2107 89
imp 1461 2108
imp 2109 89
imp 2110 89
imp 2105 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 322 2125
imp 2126 89
imp 2104 2127
imp 2128 89
imp 2048 191
imp 1461 2081
imp 2131 89
imp 2132 89
imp 2105 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 322 2147
imp 2148 89
imp 2130 2149
imp 2150 89
= 740 51
imp 2152 89
all 2153
imp 2154 89
imp 2155 1306
= 2043 590
imp 1214 2108
imp 2158 89
imp 2159 89
imp 2157 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 571 2174
imp 2175 89
imp 2156 2176
imp 2177 89
imp 2155 191
imp 1214 2081
imp 2180 89
imp 2181 89
imp 2157 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 571 2196
imp 2197 89
imp 2179 2198
imp 2199 89
imp 2200 104
imp 2178 2201
= 637 51
imp 2203 89
all 2204
imp 2205 89
imp 2206 1306
= 2043 597
imp 1348 2108
imp 2209 89
imp 2210 89
imp 2208 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 441 2225
imp 2226 89
imp 2207 2227
imp 2228 89
imp 2206 191
imp 1348 2081
imp 2231 89
imp 2232 89
imp 2208 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 441 2247
imp 2248 89
imp 2230 2249
imp 2250 89
imp 2251 104
imp 2229 2252
all 2253
= 1046 112
imp 2255 89
all 2256
imp 2257 89
imp 2258 1306
= 113 446
imp 2260 89
all 2261
imp 2262 89
= 1312 765
imp 1588 1381
imp 2265 89
imp 2266 89
imp 2264 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2263 2281
imp 2282 89
imp 2259 2283
imp 2284 89
imp 2258 191
imp 1588 1406
imp 2287 89
imp 2288 89
imp 2264 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2263 2303
imp 2304 89
imp 2286 2305
imp 2306 89
imp 2307 104
imp 2285 2308
all 2309
all 2310
hyp
spec 1432 5 2312
spec 2311 51 2313
spec 2254 1 2314
spec 2202 5 2315
mp 2151 2316 2312
spec 2102 5 2312
mp 2129 2317 2318
intro 2319
gen 2320
gen 2321
intro 2322
s 6
+ 2324 1
= 2325 51
imp 2326 89
all 2327
imp 2328 89
= 193 0
imp 2329 2330
= 2043 636
= 169 1187
imp 2333 89
all 2334
imp 2335 89
imp 2336 297
all 2337
all 2338
s 1022
* 2340 5
s 2341
= 1046 2342
imp 2343 89
all 2344
imp 2345 89
* 1 2342
+ 2347 446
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
* 59 636
= 2368 17
imp 2369 89
imp 1146 2370
imp 2371 89
imp 2372 89
imp 2078 2373
imp 2374 89
imp 2375 89
imp 2367 2376
imp 2377 89
imp 2378 89
imp 2332 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 317 2393
imp 2394 89
imp 2331 2395
imp 2396 89
imp 2102 2397
all 2398
= 313 51
imp 2400 89
all 2401
imp 2402 89
imp 2403 1434
= 313 0
imp 2405 89
all 2406
imp 2407 89
= 2043 0
= 1046 245
imp 2410 89
all 2411
imp 2412 89
+ 250 446
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
imp 300 2422
imp 2423 89
imp 2424 89
imp 258 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
all 2431
imp 2432 89
imp 2078 1501
imp 2434 89
imp 2435 89
imp 2433 2436
imp 2437 89
imp 2438 89
imp 2409 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2408 2453
imp 2454 89
imp 2404 2455
imp 2456 89
ind 2102
imp 326 1434
imp 216 89
all 2460
imp 2461 89
= 1436 0
imp 2433 1504
imp 2464 89
imp 2465 89
imp 2463 2466
imp 2467 89
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 2462 2480
imp 2481 89
imp 2459 2482
imp 2483 89
imp 326 2484
spec 1527 0 2312
spec 2485 51 2486
spec 92 51 2312
mp 2403 2487 2488
mp 2457 2458 2489
+ 281 1
= 2491 51
imp 2492 89
all 2493
imp 2494 89
imp 2495 191
= 313 168
imp 2497 89
all 2498
imp 2499 89
= 2043 638
= 169 1321
imp 2502 89
all 2503
imp 2504 89
imp 2505 297
all 2506
all 2507
s 1222
* 2509 5
s 2510
= 1046 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 446
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
imp 2524 89
imp 2508 2525
imp 2526 89
imp 2527 89
imp 258 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
imp 2536 2081
imp 2537 89
imp 2538 89
imp 2501 2539
imp 2540 89
imp 2541 89
all 2542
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
imp 2500 2553
imp 2554 89
imp 2496 2555
imp 2556 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2312
spec 14 51 2561
+ 5 51
= 1 2563
= 2563 1
+ 1 0
s 2566
+ 5 0
s 2568
= 2569 193
add0 1
law 2571
refl 2567
law 2573
subst 2570 2566 1 2572 2574
addS 1 0
law 2576
subst 2565 2567 193 2575 2577
refl 2560
law 2579
subst 2564 2560 193 2578 2580
subst 2559 2560 313 2562 2581
refl 193
law 2583
subst 2558 193 313 2582 2584
imp 262 1789
= 2 17
imp 2587 89
all 2588
imp 2589 89
= 1987 446
imp 1461 2015
imp 2592 89
imp 2593 89
imp 2591 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
imp 2590 2608
imp 2609 89
imp 2586 2610
imp 2611 89
imp 2495 2405
+ 51 127
* 59 2614
= 2615 17
imp 2616 89
imp 1146 2617
imp 2618 89
imp 2619 89
imp 2078 2620
imp 2621 89
imp 2622 89
imp 2536 2623
imp 2624 89
imp 2625 89
imp 2501 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
all 2638
imp 2639 89
imp 2500 2640
imp 2641 89
imp 2613 2642
imp 2643 89
imp 2151 2644
imp 2612 2645
= 740 0
imp 2647 89
all 2648
imp 2649 89
imp 2650 1306
= 2 112
imp 2652 89
all 2653
imp 2654 89
= 1987 590
imp 2012 1378
imp 2657 89
imp 2658 89
imp 1214 2659
imp 2660 89
imp 2661 89
imp 2656 2662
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
imp 2673 89
all 2674
imp 2675 89
imp 2655 2676
imp 2677 89
imp 2651 2678
imp 2679 89
s 380
+ 2681 1
= 2682 51
imp 2683 89
all 2684
imp 2685 89
imp 2686 216
= 313 380
imp 2688 89
all 2689
imp 2690 89
= 2043 848
= 1046 1867
imp 2693 89
all 2694
imp 2695 89
+ 1872 446
= 17 2697
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
imp 2696 2702
imp 2703 89
imp 2704 89
imp 1864 2705
imp 2706 89
imp 2707 89
imp 258 2708
imp 2709 89
imp 2710 89
all 2711
imp 2712 89
imp 2713 89
all 2714
imp 2715 89
imp 2078 1756
imp 2717 89
imp 2718 89
imp 2716 2719
imp 2720 89
imp 2721 89
imp 2692 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2691 2736
imp 2737 89
imp 2687 2738
imp 2739 89
imp 2200 2740
imp 2680 2741
all 2742
spec 1980 1 2312
spec 1979 0 2744
spec 2743 51 2745
spec 2646 1 2746
spec 2036 1 2312
mp 2036 2747 2748
mp 2102 2749 2312
subst 2557 313 193 2585 2750
intro 2751
gen 2752
mp 2399 2490 2753
mp 2103 2323 2754
intro 2755
spec 892 1 2312
* 55 51
= 2758 1
+ 0 5
= 2760 5
+ 0 17
= 2762 17
= 2758 5
imp 2650 1789
imp 1214 2015
imp 2766 89
imp 2767 89
imp 2656 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2655 2782
imp 2783 89
imp 2765 2784
imp 2785 89
imp 2764 2786
imp 978 2787
imp 312 2788
imp 1016 2789
imp 2763 2790
= 1987 112
= 1046 1121
imp 2793 89
all 2794
imp 2795 89
+ 1126 446
= 17 2797
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
imp 2796 2802
imp 2803 89
imp 2804 89
imp 1119 2805
imp 2806 89
imp 2807 89
imp 258 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
= 637 0
imp 2817 89
all 2818
imp 2819 89
imp 2820 1789
= 2 127
imp 2822 89
all 2823
imp 2824 89
= 1987 597
imp 1348 2015
imp 2827 89
imp 2828 89
imp 2826 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 2825 2843
imp 2844 89
imp 2821 2845
imp 2846 89
imp 1817 2847
imp 1146 2848
imp 2012 2849
imp 2816 2850
imp 2792 2851
all 2852
+ 0 127
= 2854 127
= 740 1470
imp 2856 89
all 2857
imp 2858 89
+ 1475 112
= 17 2860
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
imp 2859 2865
imp 2866 89
imp 2867 89
imp 1468 2868
imp 2869 89
imp 2870 89
imp 258 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 89
all 2877
imp 2878 89
= 1046 0
imp 2880 89
all 2881
imp 2882 89
imp 2883 1789
= 2 446
imp 2885 89
all 2886
imp 2887 89
= 1987 765
imp 1588 2015
imp 2890 89
imp 2891 89
imp 2889 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2888 2906
imp 2907 89
imp 2884 2908
imp 2909 89
imp 1817 2910
imp 2879 2911
imp 2012 2912
imp 1815 2913
imp 2855 2914
all 2915
all 2916
+ 848 1
= 2918 0
imp 2919 89
all 2920
imp 2921 89
imp 2922 1789
= 2 590
imp 2924 89
all 2925
imp 2926 89
= 1987 798
= 1046 1087
imp 2929 89
all 2930
imp 2931 89
+ 1092 446
= 17 2933
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
imp 2932 2938
imp 2939 89
imp 2940 89
imp 1083 2941
imp 2942 89
imp 2943 89
imp 258 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 2015
imp 2953 89
imp 2954 89
imp 2928 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2927 2969
imp 2970 89
imp 2923 2971
imp 2972 89
imp 1817 2973
imp 1146 2974
imp 2012 2975
imp 1461 2976
imp 2591 2977
all 2978
all 2979
all 2980
= 1023 0
imp 2982 89
all 2983
imp 2984 89
imp 2985 1028
= 2 597
imp 2987 89
all 2988
imp 2989 89
= 1987 1036
imp 2012 1152
imp 2992 89
imp 2993 89
imp 1075 2994
imp 2995 89
imp 2996 89
imp 2991 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
all 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
imp 2990 3011
imp 3012 89
imp 2986 3013
imp 3014 89
imp 1251 3015
imp 1146 3016
imp 2012 3017
imp 1214 3018
imp 2656 3019
all 3020
all 3021
all 3022
all 3023
= 1177 597
+ 1222 1
= 3026 590
imp 3027 89
all 3028
imp 3029 89
imp 3030 1028
= 1030 765
imp 3032 89
all 3033
imp 3034 89
= 1035 1179
v n16
= 169 3037
imp 3038 89
all 3039
imp 3040 89
imp 3041 297
all 3042
all 3043
s 1076
* 3045 5
s 3046
= 1046 3047
imp 3048 89
all 3049
imp 3050 89
* 1 3047
+ 3052 446
= 17 3053
imp 3054 89
all 3055
imp 3056 89
imp 3057 89
imp 3051 3058
imp 3059 89
imp 3060 89
imp 3044 3061
imp 3062 89
imp 3063 89
imp 258 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 1155
imp 3073 89
imp 3074 89
imp 3036 3075
imp 3076 89
imp 3077 89
all 3078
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
imp 3035 3089
imp 3090 89
imp 3031 3091
imp 3092 89
imp 1251 3093
imp 1146 3094
imp 1249 3095
imp 1348 3096
imp 3025 3097
all 3098
all 3099
all 3100
all 3101
all 3102
spec 1539 5 2312
spec 3103 0 3104
spec 3024 51 3105
spec 2981 5 3106
spec 2917 1 3107
spec 2853 51 3108
spec 2791 1 3109
spec 3 5 2312
mp 2761 3110 3111
mp 847 3112 2312
mp 312 3113 2312
mp 847 3114 2312
* 244 51
= 3116 1
spec 53 1 2312
= 3116 52
spec 56 1 2312
refl 2758
law 3121
subst 3119 55 1 3120 3122
subst 3117 52 1 3118 3123
mp 2759 3115 3124
mp 2612 2312 3125
intro 3126
gen 3127
mp 891 2757 3128
intro 3129
dne 3130
gen 3131
mp 2037 2756 3132
intro 3133
imp 1305 89
= 112 17
imp 3136 89
= 17 112
imp 3138 89
= 112 1
imp 3140 89
= 637 5
imp 3142 89
all 3143
imp 3144 89
imp 3141 3145
imp 710 3146
spec 210 17 2312
spec 3147 112 3148
= 1046 5
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
= 8 446
imp 3155 89
all 3156
imp 3157 89
imp 3154 3158
spec 240 112 2312
spec 3159 17 3160
mp 3135 3161 2312
mp 1311 3149 3162
= 1 112
refl 17
law 3165
subst 3164 17 112 2312 3166
mp 3136 2312 3167
intro 3168
mp 3139 3163 3169
= 18 0
imp 1712 3171
+ 590 446
* 59 3173
= 3174 17
imp 3175 89
imp 1146 3176
imp 3177 89
imp 3178 89
imp 1682 3179
imp 3180 89
imp 3181 89
imp 1749 3182
imp 3183 89
imp 3184 89
imp 1714 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
imp 642 3199
imp 3200 89
imp 3172 3201
imp 3202 89
imp 1640 1306
imp 1682 1378
imp 3205 89
imp 3206 89
imp 1588 3207
imp 3208 89
imp 3209 89
imp 1647 3210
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
imp 1645 3224
imp 3225 89
imp 3204 3226
imp 3227 89
= 17 0
imp 1546 3229
* 59 590
= 3231 17
imp 3232 89
imp 1146 3233
imp 3234 89
imp 3235 89
imp 1612 3236
imp 3237 89
imp 3238 89
imp 1588 3239
imp 3240 89
imp 3241 89
imp 1553 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
all 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 1551 3256
imp 3257 89
imp 3230 3258
imp 3259 89
+ 636 5
= 3261 446
= 2918 446
imp 3263 89
all 3264
imp 3265 89
= 112 0
imp 3266 3267
+ 446 1
= 3269 590
imp 3270 89
all 3271
imp 3272 89
+ 765 112
= 3274 798
= 637 1563
imp 3276 89
all 3277
imp 3278 89
+ 1568 127
= 17 3280
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
imp 3279 3285
imp 3286 89
imp 3287 89
imp 1560 3288
imp 3289 89
imp 3290 89
imp 258 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
all 3297
imp 3298 89
* 59 597
= 3300 17
imp 3301 89
imp 1146 3302
imp 3303 89
imp 3304 89
imp 3299 3305
imp 3306 89
imp 3307 89
imp 2952 3308
imp 3309 89
imp 3310 89
imp 3275 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3273 3325
imp 3326 89
imp 3268 3327
imp 3328 89
= 2918 638
imp 3330 89
all 3331
imp 3332 89
imp 3333 191
= 1046 590
imp 3335 89
all 3336
imp 3337 89
+ 1222 112
= 3339 798
= 637 1724
imp 3341 89
all 3342
imp 3343 89
+ 1729 127
= 17 3345
imp 3346 89
all 3347
imp 3348 89
imp 3349 89
imp 3344 3350
imp 3351 89
imp 3352 89
imp 1721 3353
imp 3354 89
imp 3355 89
imp 258 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 1272
imp 3365 89
imp 3366 89
imp 2952 3367
imp 3368 89
imp 3369 89
imp 3340 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3338 3384
imp 3385 89
imp 3334 3386
imp 3387 89
s 848
+ 3389 1
= 3390 638
imp 3391 89
all 3392
imp 3393 89
= 113 0
imp 3394 3395
= 1046 848
imp 3397 89
all 3398
imp 3399 89
= 3339 1187
= 169 3045
imp 3402 89
all 3403
imp 3404 89
imp 3405 297
all 3406
all 3407
s 1085
* 3409 5
s 3410
= 1046 3411
imp 3412 89
all 3413
imp 3414 89
* 1 3411
+ 3416 446
= 17 3417
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
imp 3415 3422
imp 3423 89
imp 3424 89
imp 3408 3425
imp 3426 89
imp 3427 89
imp 258 3428
imp 3429 89
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
all 3434
imp 3435 89
+ 597 127
* 59 3437
= 3438 17
imp 3439 89
imp 1146 3440
imp 3441 89
imp 3442 89
imp 3364 3443
imp 3444 89
imp 3445 89
imp 3436 3446
imp 3447 89
imp 3448 89
imp 3401 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3400 3463
imp 3464 89
imp 3396 3465
imp 3466 89
imp 3388 3467
imp 3329 3468
imp 3262 3469
+ 638 17
= 3471 590
imp 1027 1306
imp 1112 1378
imp 3474 89
imp 3475 89
imp 1075 3476
imp 3477 89
imp 3478 89
imp 1037 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 1034 3493
imp 3494 89
imp 3473 3495
imp 3496 89
= 1023 848
imp 3498 89
all 3499
imp 3500 89
imp 3501 191
= 2918 597
imp 3503 89
all 3504
imp 3505 89
+ 1187 112
= 3507 1036
= 637 3411
imp 3509 89
all 3510
imp 3511 89
+ 3416 127
= 17 3513
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
imp 3512 3518
imp 3519 89
imp 3520 89
imp 3408 3521
imp 3522 89
imp 3523 89
imp 258 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 1272
imp 3533 89
imp 3534 89
imp 1075 3535
imp 3536 89
imp 3537 89
imp 3508 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3506 3552
imp 3553 89
imp 3502 3554
imp 3555 89
+ 2340 1
= 3557 848
imp 3558 89
all 3559
imp 3560 89
imp 3561 216
= 2918 1022
imp 3563 89
all 3564
imp 3565 89
= 3507 1321
s 1038
= 169 3568
imp 3569 89
all 3570
imp 3571 89
imp 3572 297
all 3573
all 3574
s 1048
* 3576 5
s 3577
= 1046 3578
imp 3579 89
all 3580
imp 3581 89
* 1 3578
+ 3583 446
= 17 3584
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
imp 3582 3589
imp 3590 89
imp 3591 89
imp 3575 3592
imp 3593 89
imp 3594 89
imp 258 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 89
all 3601
imp 3602 89
imp 3532 1756
imp 3604 89
imp 3605 89
imp 3603 3606
imp 3607 89
imp 3608 89
imp 3567 3609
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
imp 3620 89
all 3621
imp 3622 89
imp 3566 3623
imp 3624 89
imp 3562 3625
imp 3626 89
imp 3556 3627
imp 3497 3628
imp 3472 3629
all 3630
+ 848 17
= 3632 597
= 3026 597
imp 3634 89
all 3635
imp 3636 89
imp 3637 1306
+ 597 1
= 3639 765
imp 3640 89
all 3641
imp 3642 89
+ 1036 112
= 3644 1179
= 637 1050
imp 3646 89
all 3647
imp 3648 89
+ 1055 127
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 1045 3658
imp 3659 89
imp 3660 89
imp 258 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 1378
imp 3670 89
imp 3671 89
imp 3072 3672
imp 3673 89
imp 3674 89
imp 3645 3675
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
imp 3643 3689
imp 3690 89
imp 3638 3691
imp 3692 89
= 3026 1022
imp 3694 89
all 3695
imp 3696 89
imp 3697 191
= 1023 765
imp 3699 89
all 3700
imp 3701 89
+ 1321 112
= 3703 1179
= 637 3578
imp 3705 89
all 3706
imp 3707 89
+ 3583 127
= 17 3709
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
imp 3708 3714
imp 3715 89
imp 3716 89
imp 3575 3717
imp 3718 89
imp 3719 89
imp 258 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 3728 1272
imp 3729 89
imp 3730 89
imp 3072 3731
imp 3732 89
imp 3733 89
imp 3704 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3702 3748
imp 3749 89
imp 3698 3750
imp 3751 89
+ 2509 1
= 3753 1022
imp 3754 89
all 3755
imp 3756 89
imp 3757 216
= 1023 1222
imp 3759 89
all 3760
imp 3761 89
= 3703 1561
s 3037
= 169 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 297
all 3769
all 3770
s 3045
* 3772 5
s 3773
= 1046 3774
imp 3775 89
all 3776
imp 3777 89
* 1 3774
+ 3779 446
= 17 3780
imp 3781 89
all 3782
imp 3783 89
imp 3784 89
imp 3778 3785
imp 3786 89
imp 3787 89
imp 3771 3788
imp 3789 89
imp 3790 89
imp 258 3791
imp 3792 89
imp 3793 89
all 3794
imp 3795 89
imp 3796 89
all 3797
imp 3798 89
imp 3728 1756
imp 3800 89
imp 3801 89
imp 3799 3802
imp 3803 89
imp 3804 89
imp 3763 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3762 3819
imp 3820 89
imp 3758 3821
imp 3822 89
imp 3752 3823
imp 3693 3824
imp 3633 3825
all 3826
all 3827
= 1541 765
+ 1187 1
= 3830 127
imp 3831 89
all 3832
imp 3833 89
imp 3834 1306
= 128 798
imp 3836 89
all 3837
imp 3838 89
= 1552 1084
v n17
= 169 3841
imp 3842 89
all 3843
imp 3844 89
imp 3845 297
all 3846
all 3847
* 3568 5
s 3849
= 1046 3850
imp 3851 89
all 3852
imp 3853 89
* 1 3850
+ 3855 446
= 17 3856
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
imp 3854 3861
imp 3862 89
imp 3863 89
imp 3848 3864
imp 3865 89
imp 3866 89
imp 258 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 1615
imp 3876 89
imp 3877 89
imp 3840 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
all 3887
imp 3888 89
imp 3889 89
all 3890
imp 3891 89
imp 3839 3892
imp 3893 89
imp 3835 3894
imp 3895 89
= 3830 636
imp 3897 89
all 3898
imp 3899 89
imp 3900 191
= 637 798
imp 3902 89
all 3903
imp 3904 89
= 1646 1084
imp 3875 1685
imp 3907 89
imp 3908 89
imp 3906 3909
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
imp 3920 89
all 3921
imp 3922 89
imp 3905 3923
imp 3924 89
imp 3901 3925
imp 3926 89
+ 1865 1
= 3928 636
imp 3929 89
all 3930
imp 3931 89
imp 3932 216
= 637 1187
imp 3934 89
all 3935
imp 3936 89
= 1646 1085
s 3841
= 169 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 297
all 3944
all 3945
s 3568
* 3947 5
s 3948
= 1046 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 446
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
imp 3946 3963
imp 3964 89
imp 3965 89
imp 258 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 1759
imp 3975 89
imp 3976 89
imp 3938 3977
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
imp 3937 3991
imp 3992 89
imp 3933 3993
imp 3994 89
imp 3927 3995
imp 3896 3996
imp 3829 3997
all 3998
all 3999
all 4000
spec 1787 127 2312
spec 4001 112 4002
spec 3828 1 4003
spec 3631 17 4004
spec 3470 5 4005
mp 1852 4006 2312
mp 3260 4007 2312
mp 3228 4008 2312
mp 3203 2312 4009
intro 4010
gen 4011
mp 1854 3170 4012
intro 4013
dne 4014
mp 1975 2312 4015
intro 4016
imp 1712 191
imp 1749 1685
imp 4019 89
imp 4020 89
imp 1714 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 642 4035
imp 4036 89
imp 4018 4037
imp 4038 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 4043 89
all 4044
imp 4045 89
imp 4046 1789
= 113 112
imp 4048 89
all 4049
imp 4050 89
= 1312 590
imp 1372 1821
imp 4053 89
imp 4054 89
imp 1214 4055
imp 4056 89
imp 4057 89
imp 4052 4058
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
imp 4069 89
all 4070
imp 4071 89
imp 4051 4072
imp 4073 89
imp 4047 4074
imp 4075 89
imp 4046 1306
imp 1214 1381
imp 4078 89
imp 4079 89
imp 4052 4080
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
imp 4091 89
all 4092
imp 4093 89
imp 4051 4094
imp 4095 89
imp 4077 4096
imp 4097 89
= 637 127
imp 4099 89
all 4100
imp 4101 89
imp 4102 3229
= 128 127
imp 4104 89
all 4105
imp 4106 89
= 1552 597
imp 1348 3239
imp 4109 89
imp 4110 89
imp 4108 4111
imp 4112 89
imp 4113 89
all 4114
imp 4115 89
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 4107 4125
imp 4126 89
imp 4103 4127
imp 4128 89
imp 4102 191
imp 1612 1272
imp 4131 89
imp 4132 89
imp 1348 4133
imp 4134 89
imp 4135 89
imp 4108 4136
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
imp 4107 4150
imp 4151 89
imp 4130 4152
imp 4153 89
= 17 1
imp 4154 4155
imp 4129 4156
= 1046 446
imp 4158 89
all 4159
imp 4160 89
imp 4161 1306
= 3269 446
imp 4163 89
all 4164
imp 4165 89
= 3274 765
imp 3299 1378
imp 4168 89
imp 4169 89
imp 1588 4170
imp 4171 89
imp 4172 89
imp 4167 4173
imp 4174 89
imp 4175 89
all 4176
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
imp 4166 4187
imp 4188 89
imp 4162 4189
imp 4190 89
imp 4161 191
imp 3299 1272
imp 4193 89
imp 4194 89
imp 1588 4195
imp 4196 89
imp 4197 89
imp 4167 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4166 4212
imp 4213 89
imp 4192 4214
imp 4215 89
imp 4216 104
imp 4191 4217
all 4218
= 2918 112
imp 4220 89
all 4221
imp 4222 89
imp 4223 1306
= 113 590
imp 4225 89
all 4226
imp 4227 89
= 1312 798
imp 2952 1381
imp 4230 89
imp 4231 89
imp 4229 4232
imp 4233 89
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
all 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4228 4246
imp 4247 89
imp 4224 4248
imp 4249 89
imp 4223 191
imp 2952 1406
imp 4252 89
imp 4253 89
imp 4229 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 89
all 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4228 4268
imp 4269 89
imp 4251 4270
imp 4271 89
imp 4272 104
imp 4250 4273
all 4274
all 4275
spec 1432 17 2312
spec 4276 17 4277
spec 4219 5 4278
spec 4157 51 4279
= 7 127
imp 4281 89
all 4282
imp 4283 89
imp 4284 3229
= 1552 127
imp 1815 3239
imp 4287 89
imp 4288 89
imp 4286 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 710 4303
imp 4304 89
imp 4285 4305
imp 4306 89
subst 4307 112 17 2312 2312
mp 4098 4280 4308
spec 1845 17 2312
mp 4076 4309 4310
refl 5
law 4312
subst 4042 5 51 4311 4313
= 1 5
imp 1706 191
imp 1640 4316
= 2918 17
imp 4318 89
all 4319
imp 4320 89
imp 4321 191
= 25 590
imp 4323 89
all 4324
imp 4325 89
= 1177 798
imp 2952 1275
imp 4328 89
imp 4329 89
imp 4327 4330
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
imp 4341 89
all 4342
imp 4343 89
imp 4326 4344
imp 4345 89
imp 4322 4346
imp 4347 89
imp 4348 191
imp 4321 4349
all 4350
spec 1300 112 2312
spec 4351 168 4352
spec 4317 1 4353
= 7 636
imp 4355 89
all 4356
imp 4357 89
= 1 127
refl 112
law 4360
subst 4359 112 17 2312 4361
spec 92 168 2312
subst 4358 17 112 4362 4363
mp 1850 4354 4364
mp 1916 4365 2312
refl 1
law 4367
subst 4315 1 0 4366 4368
add0 51
law 4370
subst 2400 0 1 4369 4371
subst 4041 51 5 4314 4372
refl 8
law 4374
subst 4040 8 51 4373 4375
imp 4358 1789
= 1646 127
imp 1682 1821
imp 4379 89
imp 4380 89
imp 1815 4381
imp 4382 89
imp 4383 89
imp 4378 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 4389 89
all 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 3145 4398
imp 4399 89
imp 4377 4400
imp 4401 89
= 380 193
refl 168
law 4404
subst 4403 17 112 4362 4405
spec 1845 168 2312
subst 4402 168 380 4406 4407
subst 4039 51 8 4376 4408
mp 1975 2312 4409
intro 4410
mp 3137 4017 4411
intro 4412
dne 4413
mp 1975 2312 4414
intro 4415
= 13 0
imp 1546 191
imp 1588 4133
imp 4419 89
imp 4420 89
imp 1553 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 1551 4435
imp 4436 89
imp 4418 4437
imp 4438 89
imp 4439 191
imp 1546 4440
spec 4351 17 4352
spec 4441 5 4442
mp 1305 4443 2312
mp 1402 4444 2312
subst 4042 5 0 4445 4313
= 2 0
= 113 380
imp 4448 89
all 4449
imp 4450 89
imp 710 3153
imp 1546 4452
= 2918 5
imp 4454 89
all 4455
imp 4456 89
imp 108 4457
imp 4321 4458
all 4459
spec 125 380 2312
spec 4460 17 4461
spec 4453 168 4462
mp 1305 4463 2312
spec 102 17 2312
mp 4451 4464 4465
mp 1850 4354 4466
mp 1916 4467 2312
subst 4315 1 0 4468 4368
add0 0
law 4470
subst 4447 0 1 4469 4471
subst 4417 0 5 4446 4472
subst 4040 8 0 4473 4375
= 1708 5
imp 4475 89
all 4476
imp 4477 89
imp 4478 1434
= 8 638
imp 4480 89
all 4481
imp 4482 89
= 1436 1222
imp 1749 1504
imp 4485 89
imp 4486 89
imp 4484 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4483 4501
imp 4502 89
imp 4479 4503
imp 4504 89
imp 4478 4505
spec 1527 380 2312
spec 4506 168 4507
= 1708 6
imp 4509 89
all 4510
imp 4511 89
imp 3153 4512
spec 175 380 2312
spec 4513 17 4514
mp 1305 4515 2312
mp 1921 4508 4516
subst 4039 0 8 4474 4517
mp 1975 2312 4518
intro 4519
mp 3135 4416 4520
intro 4521
dne 4522
intro 4523
intro 4524
gen 4525
gen 4526
gen 4527
gen 4528
mp 1981 3134 4529
intro 4530
= 169 17
imp 4532 89
all 4533
imp 4534 89
imp 4535 1789
= 25 17
imp 4537 89
all 4538
imp 4539 89
= 1177 446
imp 1249 1821
imp 4542 89
imp 4543 89
imp 1461 4544
imp 4545 89
imp 4546 89
imp 4541 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
all 4553
imp 4554 89
imp 4555 89
all 4556
imp 4557 89
imp 4558 89
all 4559
imp 4560 89
imp 4540 4561
imp 4562 89
imp 4536 4563
imp 4564 89
* 52 51
= 4566 1
= 2568 5
+ 17 0
= 4569 17
= 1816 5
imp 4571 4076
imp 917 4572
imp 1016 4573
imp 1016 4574
imp 4570 4575
+ 112 0
= 4577 112
= 637 1121
imp 4579 89
all 4580
imp 4581 89
+ 1126 127
= 17 4583
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
imp 4582 4588
imp 4589 89
imp 4590 89
imp 1119 4591
imp 4592 89
imp 4593 89
imp 258 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4102 1789
imp 1612 1821
imp 4604 89
imp 4605 89
imp 1348 4606
imp 4607 89
imp 4608 89
imp 4108 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
imp 4620 89
all 4621
imp 4622 89
imp 4107 4623
imp 4624 89
imp 4603 4625
imp 4626 89
imp 1817 4627
imp 917 4628
imp 4602 4629
imp 2816 4630
imp 4578 4631
all 4632
+ 127 0
= 4634 127
imp 4161 1789
imp 3299 1821
imp 4637 89
imp 4638 89
imp 1588 4639
imp 4640 89
imp 4641 89
imp 4167 4642
imp 4643 89
imp 4644 89
all 4645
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
imp 4166 4656
imp 4657 89
imp 4636 4658
imp 4659 89
imp 1817 4660
imp 917 4661
imp 1495 4662
imp 1815 4663
imp 4635 4664
all 4665
all 4666
= 2918 590
imp 4668 89
all 4669
imp 4670 89
imp 4671 1789
= 1030 590
imp 4673 89
all 4674
imp 4675 89
= 1035 798
imp 1112 1821
imp 4678 89
imp 4679 89
imp 2952 4680
imp 4681 89
imp 4682 89
imp 4677 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 4676 4697
imp 4698 89
imp 4672 4699
imp 4700 89
imp 1817 4701
imp 1146 4702
imp 1249 4703
imp 1461 4704
imp 4541 4705
all 4706
all 4707
all 4708
= 1023 597
imp 4710 89
all 4711
imp 4712 89
imp 4713 1028
= 3639 597
imp 4715 89
all 4716
imp 4717 89
= 3644 1036
imp 3669 1152
imp 4720 89
imp 4721 89
imp 1075 4722
imp 4723 89
imp 4724 89
imp 4719 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4718 4739
imp 4740 89
imp 4714 4741
imp 4742 89
imp 1251 4743
imp 1146 4744
imp 1372 4745
imp 1214 4746
imp 4052 4747
all 4748
all 4749
all 4750
all 4751
spec 3103 5 3104
spec 4752 51 4753
spec 4709 0 4754
spec 4667 1 4755
spec 4633 1 4756
spec 4576 51 4757
add0 5
law 4759
mp 4568 4758 4760
mp 847 4761 2312
mp 847 4762 2312
mp 312 4763 2312
* 5 51
* 4765 51
= 4766 1
= 4766 52
refl 4566
law 4769
subst 4768 52 1 3118 4770
subst 4767 52 1 3118 4771
mp 4567 4764 4772
mp 4565 2312 4773
intro 4774
gen 4775
mp 891 2757 4776
intro 4777
dne 4778
gen 4779
mp 1846 4531 4780
intro 4781
= 740 1224
imp 4783 89
all 4784
imp 4785 89
+ 1229 112
= 17 4787
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
imp 4786 4792
imp 4793 89
imp 4794 89
imp 1221 4795
imp 4796 89
imp 4797 89
imp 258 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 4806 89
all 4807
spec 892 127 2312
imp 3394 3171
imp 3364 3179
imp 4811 89
imp 4812 89
imp 3436 4813
imp 4814 89
imp 4815 89
imp 3401 4816
imp 4817 89
imp 4818 89
all 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
all 4828
imp 4829 89
imp 3400 4830
imp 4831 89
imp 4810 4832
imp 4833 89
+ 112 17
= 4835 0
imp 3561 4836
+ 597 590
* 59 4838
= 4839 17
imp 4840 89
imp 1146 4841
imp 4842 89
imp 4843 89
imp 3532 4844
imp 4845 89
imp 4846 89
imp 3603 4847
imp 4848 89
imp 4849 89
imp 3567 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
imp 3566 4864
imp 4865 89
imp 4837 4866
imp 4867 89
imp 3757 2463
+ 765 597
* 59 4870
= 4871 17
imp 4872 89
imp 1146 4873
imp 4874 89
imp 4875 89
imp 3728 4876
imp 4877 89
imp 4878 89
imp 3799 4879
imp 4880 89
imp 4881 89
imp 3763 4882
imp 4883 89
imp 4884 89
all 4885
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
imp 3762 4896
imp 4897 89
imp 4869 4898
imp 4899 89
* 638 1
* 1120 4901
* 4902 1436
* 1022 17
= 4903 4904
* 1222 112
s 4906
+ 4907 1
= 4908 2511
imp 4909 89
all 4910
imp 4911 89
+ 2516 4906
= 17 4913
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 4912 4918
imp 4919 89
imp 4920 89
imp 2508 4921
imp 4922 89
imp 4923 89
imp 258 4924
imp 4925 89
imp 4926 89
all 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
* 1187 127
s 4933
+ 4934 1
= 4935 1867
imp 4936 89
all 4937
imp 4938 89
+ 1872 4933
= 17 4940
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 4939 4945
imp 4946 89
imp 4947 89
imp 1864 4948
imp 4949 89
imp 4950 89
imp 258 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
* 1321 446
s 4960
+ 4961 1
= 4962 1657
imp 4963 89
all 4964
imp 4965 89
+ 1662 4960
= 17 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4966 4972
imp 4973 89
imp 4974 89
imp 1654 4975
imp 4976 89
imp 4977 89
imp 258 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
+ 848 638
= 4987 1022
+ 1022 848
= 4989 1222
* 1561 590
s 4991
+ 4992 1
= 4993 1724
imp 4994 89
all 4995
imp 4996 89
+ 1729 4991
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
imp 5005 89
imp 1721 5006
imp 5007 89
imp 5008 89
imp 258 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
= 740 1867
imp 5018 89
all 5019
imp 5020 89
+ 1872 112
= 17 5022
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
imp 5021 5027
imp 5028 89
imp 5029 89
imp 1864 5030
imp 5031 89
imp 5032 89
imp 258 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
* 4904 1
* 5042 1750
= 5043 4906
= 3928 1222
imp 5045 89
all 5046
imp 5047 89
= 1750 0
imp 5048 5049
= 3026 1187
imp 5051 89
all 5052
imp 5053 89
+ 1561 112
= 5055 1085
= 637 3774
imp 5057 89
all 5058
imp 5059 89
+ 3779 127
= 17 5061
imp 5062 89
all 5063
imp 5064 89
imp 5065 89
imp 5060 5066
imp 5067 89
imp 5068 89
imp 3771 5069
imp 5070 89
imp 5071 89
imp 258 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
+ 798 765
* 59 5081
= 5082 17
imp 5083 89
imp 1146 5084
imp 5085 89
imp 5086 89
imp 5080 5087
imp 5088 89
imp 5089 89
imp 3974 5090
imp 5091 89
imp 5092 89
imp 5056 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5054 5107
imp 5108 89
imp 5050 5109
imp 5110 89
imp 5044 5111
imp 5041 5112
imp 4986 5113
imp 5017 5114
imp 4990 5115
+ 1222 1022
= 5117 1187
* 1085 597
s 5119
+ 5120 1
= 5121 3411
imp 5122 89
all 5123
imp 5124 89
+ 3416 5119
= 17 5126
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 5125 5131
imp 5132 89
imp 5133 89
imp 3408 5134
imp 5135 89
imp 5136 89
imp 258 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
= 740 1657
imp 5146 89
all 5147
imp 5148 89
+ 1662 112
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 89
imp 1654 5158
imp 5159 89
imp 5160 89
imp 258 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 3174 4933
+ 1655 1
= 5171 1187
imp 5172 89
all 5173
imp 5174 89
= 3173 0
imp 5175 5176
= 3830 1321
imp 5178 89
all 5179
imp 5180 89
+ 1085 112
= 5182 1048
v n18
s 5184
= 169 5185
imp 5186 89
all 5187
imp 5188 89
imp 5189 297
all 5190
all 5191
s 3764
* 5193 5
s 5194
= 1046 5195
imp 5196 89
all 5197
imp 5198 89
* 1 5195
+ 5200 446
= 17 5201
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
imp 5199 5206
imp 5207 89
imp 5208 89
imp 5192 5209
imp 5210 89
imp 5211 89
imp 258 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
= 637 3949
imp 5221 89
all 5222
imp 5223 89
+ 3954 127
= 17 5225
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 5224 5230
imp 5231 89
imp 5232 89
imp 3946 5233
imp 5234 89
imp 5235 89
imp 258 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
+ 1036 798
* 59 5245
= 5246 17
imp 5247 89
imp 1146 5248
imp 5249 89
imp 5250 89
imp 5244 5251
imp 5252 89
imp 5253 89
imp 5220 5254
imp 5255 89
imp 5256 89
imp 5183 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5181 5271
imp 5272 89
imp 5177 5273
imp 5274 89
imp 5170 5275
imp 5169 5276
imp 3364 5277
imp 5145 5278
imp 5118 5279
all 5280
+ 1187 1222
= 5282 1321
= 740 1724
imp 5284 89
all 5285
imp 5286 89
+ 1729 112
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 89
imp 1721 5296
imp 5297 89
imp 5298 89
imp 258 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
+ 1722 1
= 5308 1321
imp 5309 89
all 5310
imp 5311 89
= 4838 0
imp 5312 5313
+ 1321 1
= 5315 1561
imp 5316 89
all 5317
imp 5318 89
+ 1048 112
= 5320 3045
v n19
s 5322
= 169 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 297
all 5328
all 5329
s 3939
* 5331 5
s 5332
= 1046 5333
imp 5334 89
all 5335
imp 5336 89
* 1 5333
+ 5338 446
= 17 5339
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
imp 5337 5344
imp 5345 89
imp 5346 89
imp 5330 5347
imp 5348 89
imp 5349 89
imp 258 5350
imp 5351 89
imp 5352 89
all 5353
imp 5354 89
imp 5355 89
all 5356
imp 5357 89
= 637 5195
imp 5359 89
all 5360
imp 5361 89
+ 5200 127
= 17 5363
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
imp 5362 5368
imp 5369 89
imp 5370 89
imp 5192 5371
imp 5372 89
imp 5373 89
imp 258 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
all 5380
imp 5381 89
+ 1179 1036
* 59 5383
= 5384 17
imp 5385 89
imp 1146 5386
imp 5387 89
imp 5388 89
imp 5382 5389
imp 5390 89
imp 5391 89
imp 5358 5392
imp 5393 89
imp 5394 89
imp 5321 5395
imp 5396 89
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
imp 5406 89
all 5407
imp 5408 89
imp 5319 5409
imp 5410 89
imp 5314 5411
imp 5412 89
imp 4840 5413
imp 5307 5414
imp 3532 5415
imp 3603 5416
imp 5283 5417
all 5418
all 5419
+ 3409 1
= 5421 1561
imp 5422 89
all 5423
imp 5424 89
= 4870 0
imp 5425 5426
+ 1561 1
= 5428 1085
imp 5429 89
all 5430
imp 5431 89
+ 3045 112
= 5433 3568
v n20
s 5435
= 169 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 297
all 5441
all 5442
s 5185
* 5444 5
s 5445
= 1046 5446
imp 5447 89
all 5448
imp 5449 89
* 1 5446
+ 5451 446
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5450 5457
imp 5458 89
imp 5459 89
imp 5443 5460
imp 5461 89
imp 5462 89
imp 258 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
= 637 5333
imp 5472 89
all 5473
imp 5474 89
+ 5338 127
= 17 5476
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
imp 5475 5481
imp 5482 89
imp 5483 89
imp 5330 5484
imp 5485 89
imp 5486 89
imp 258 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
+ 1084 1179
* 59 5496
= 5497 17
imp 5498 89
imp 1146 5499
imp 5500 89
imp 5501 89
imp 5495 5502
imp 5503 89
imp 5504 89
imp 5471 5505
imp 5506 89
imp 5507 89
imp 5434 5508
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
imp 5432 5522
imp 5523 89
imp 5427 5524
imp 5525 89
imp 4872 5526
imp 1146 5527
imp 3728 5528
imp 3799 5529
imp 3763 5530
all 5531
all 5532
all 5533
+ 3576 1
= 5535 1085
imp 5536 89
all 5537
imp 5538 89
imp 5539 1028
+ 1085 1
= 5541 1048
imp 5542 89
all 5543
imp 5544 89
+ 3568 112
= 5546 3764
v n21
s 5548
= 169 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 297
all 5554
all 5555
s 5323
* 5557 5
s 5558
= 1046 5559
imp 5560 89
all 5561
imp 5562 89
* 1 5559
+ 5564 446
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5563 5570
imp 5571 89
imp 5572 89
imp 5556 5573
imp 5574 89
imp 5575 89
imp 258 5576
imp 5577 89
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
all 5582
imp 5583 89
= 637 5446
imp 5585 89
all 5586
imp 5587 89
+ 5451 127
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 5443 5597
imp 5598 89
imp 5599 89
imp 258 5600
imp 5601 89
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
all 5606
imp 5607 89
imp 5608 1152
imp 5609 89
imp 5610 89
imp 5584 5611
imp 5612 89
imp 5613 89
imp 5547 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
all 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5545 5628
imp 5629 89
imp 5540 5630
imp 5631 89
imp 1251 5632
imp 1146 5633
imp 5080 5634
imp 3974 5635
imp 5056 5636
all 5637
all 5638
all 5639
all 5640
= 1177 1048
+ 3772 1
= 5643 590
imp 5644 89
all 5645
imp 5646 89
imp 5647 1028
= 1030 3045
imp 5649 89
all 5650
imp 5651 89
= 1035 3939
v n22
s 5654
= 169 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 297
all 5660
all 5661
s 5436
* 5663 5
s 5664
= 1046 5665
imp 5666 89
all 5667
imp 5668 89
* 1 5665
+ 5670 446
= 17 5671
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 5669 5676
imp 5677 89
imp 5678 89
imp 5662 5679
imp 5680 89
imp 5681 89
imp 258 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 1155
imp 5691 89
imp 5692 89
imp 5653 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
all 5705
imp 5706 89
imp 5652 5707
imp 5708 89
imp 5648 5709
imp 5710 89
imp 1251 5711
imp 1146 5712
imp 1249 5713
imp 5220 5714
imp 5642 5715
all 5716
all 5717
all 5718
all 5719
all 5720
spec 1539 1022 2312
spec 5721 848 5722
spec 5641 1436 5723
spec 5534 638 5724
spec 5420 4904 5725
spec 5281 1120 5726
spec 5116 4901 5727
= 4989 1
+ 848 446
s 5730
+ 1022 590
s 5732
= 5733 193
refl 5731
law 5735
subst 5734 5730 597 2312 5736
+ 446 590
+ 51 5738
+ 51 5739
= 1 5733
= 5733 1
+ 5739 51
+ 590 597
+ 51 5744
+ 5745 51
= 5746 1
+ 5738 51
+ 51 5748
+ 5744 51
+ 51 5750
= 5751 313
= 5750 1
+ 51 590
+ 446 5754
+ 590 313
+ 51 1030
= 5756 5757
+ 597 8
+ 5 3639
= 5759 5760
all 5761
spec 34 446 2312
spec 5762 51 5763
spec 5758 590 5764
+ 590 51
+ 446 5766
+ 597 51
+ 590 5768
= 5769 1030
+ 1 597
= 3639 5771
spec 15 590 2312
spec 5772 51 5773
refl 5767
law 5775
subst 5770 5766 5754 5774 5776
+ 5744 1
+ 590 3639
= 5778 5779
+ 597 5
+ 5781 1
= 5782 5759
all 5783
spec 23 446 2312
spec 5784 590 5785
spec 5780 51 5786
subst 5753 5767 5755 5777 5787
subst 5753 5755 5739 5765 5788
refl 5749
law 5790
subst 5752 5748 5739 5789 5791
+ 5745 1
+ 51 5778
= 5793 5794
+ 51 5
+ 5796 1
+ 51 8
= 5797 5798
all 5799
spec 23 51 2312
spec 5800 5738 5801
spec 5795 51 5802
subst 5747 5749 5740 5792 5803
s 5739
= 1 5746
+ 5739 0
s 5807
+ 5745 0
s 5809
= 5810 193
add0 5739
law 5812
refl 5808
law 5814
subst 5811 5807 5739 5813 5815
addS 5739 0
law 5817
subst 5747 5808 5805 5816 5818
refl 5743
law 5820
subst 5806 5743 5805 5819 5821
= 5732 1
+ 5754 446
+ 51 597
+ 5825 590
= 5826 1
+ 51 3173
+ 51 4838
= 5829 313
spec 5772 446 5773
refl 5828
law 5832
subst 5830 3173 5738 5831 5833
+ 5825 1
+ 51 3639
= 5835 5836
spec 5800 590 5801
spec 5837 446 5838
subst 5827 5828 5739 5834 5839
+ 1 590
= 5732 5841
= 1022 1
= 1 5768
= 5768 1
+ 590 0
s 5846
+ 597 0
s 5848
= 5849 193
add0 590
law 5851
refl 5847
law 5853
subst 5850 5846 590 5852 5854
addS 590 0
law 5856
subst 5845 5847 848 5855 5857
refl 5766
law 5859
subst 5844 5766 848 5858 5860
subst 5843 5766 5754 5774 5861
refl 5730
law 5863
subst 5842 848 5754 5862 5864
subst 5823 5824 5739 5840 5865
subst 5734 5730 5739 5866 5736
subst 5742 5805 5743 5822 5867
subst 5742 5743 5740 5804 5868
subst 5741 5731 5740 5869 5736
+ 51 446
+ 5754 5871
+ 5825 5754
= 5873 1
+ 590 5871
+ 51 5875
+ 597 5754
+ 51 5877
= 5878 313
= 5877 1
+ 597 313
= 5881 5836
+ 765 8
+ 765 1
+ 5 5884
= 5883 5885
all 5886
spec 34 590 2312
spec 5887 51 5888
spec 5882 446 5889
subst 5880 5828 5739 5834 5890
refl 5876
law 5892
subst 5879 5875 5739 5891 5893
spec 5837 5871 5838
subst 5874 5876 5740 5894 5895
+ 5754 638
+ 5825 848
= 5898 5835
= 848 1
+ 446 51
= 1030 5841
spec 15 446 2312
spec 5902 51 5903
= 1 5766
= 5766 1
+ 446 0
s 5907
= 5847 193
add0 446
law 5910
refl 5908
law 5912
subst 5909 5907 446 5911 5913
addS 446 0
law 5915
subst 5906 5908 638 5914 5916
refl 5901
law 5918
subst 5905 5901 638 5917 5919
subst 5900 5901 5871 5904 5920
refl 5897
law 5922
subst 5899 638 5871 5921 5923
+ 1 848
= 4989 5925
refl 4987
law 5927
subst 5926 848 5754 5862 5928
subst 5729 5897 5872 5924 5929
subst 5729 5872 5740 5896 5930
subst 5729 5740 5731 5870 5931
subst 5729 5731 1022 5737 5932
mp 4988 5728 5933
= 740 1563
imp 5935 89
all 5936
imp 5937 89
+ 1568 112
= 17 5939
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
imp 5938 5944
imp 5945 89
imp 5946 89
imp 1560 5947
imp 5948 89
imp 5949 89
imp 258 5950
imp 5951 89
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
* 1561 112
s 5959
+ 5960 1
= 5961 1724
imp 5962 89
all 5963
imp 5964 89
+ 1729 5959
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
imp 5973 89
imp 1721 5974
imp 5975 89
imp 5976 89
imp 258 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5958 5985
spec 888 597 2312
spec 5986 17 5987
mp 1348 5988 2312
mp 4986 5934 5989
= 740 1323
imp 5991 89
all 5992
imp 5993 89
+ 1328 112
= 17 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5994 6000
imp 6001 89
imp 6002 89
imp 1320 6003
imp 6004 89
imp 6005 89
imp 258 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
* 1321 112
s 6015
+ 6016 1
= 6017 1657
imp 6018 89
all 6019
imp 6020 89
+ 1662 6015
= 17 6022
imp 6023 89
all 6024
imp 6025 89
imp 6026 89
imp 6021 6027
imp 6028 89
imp 6029 89
imp 1654 6030
imp 6031 89
imp 6032 89
imp 258 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6014 6041
spec 888 590 2312
spec 6042 5 6043
mp 1372 6044 2312
mp 4959 5990 6045
= 740 1189
imp 6047 89
all 6048
imp 6049 89
+ 1194 112
= 17 6051
imp 6052 89
all 6053
imp 6054 89
imp 6055 89
imp 6050 6056
imp 6057 89
imp 6058 89
imp 1186 6059
imp 6060 89
imp 6061 89
imp 258 6062
imp 6063 89
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
* 1187 112
s 6071
+ 6072 1
= 6073 1867
imp 6074 89
all 6075
imp 6076 89
+ 1872 6071
= 17 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6077 6083
imp 6084 89
imp 6085 89
imp 1864 6086
imp 6087 89
imp 6088 89
imp 258 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
all 6095
imp 6096 89
imp 6070 6097
spec 888 446 2312
spec 6098 1 6099
mp 4806 6100 2312
mp 4932 6046 6101
* 4904 1120
* 6103 1750
= 6104 1
* 5 4901
* 6106 127
* 848 6107
* 1120 1
* 6109 112
* 638 6110
+ 6108 6111
* 17 1120
* 6113 446
* 1022 6114
* 4904 5
* 6116 127
* 848 6117
+ 6115 6118
= 6119 1
* 848 17
* 638 17
+ 6121 6122
* 1022 112
* 848 112
+ 6124 6125
* 193 112
= 6126 6127
= 1 765
= 1 5732
subst 6130 5730 597 2312 5864
refl 597
law 6132
subst 6129 597 5730 6131 6133
= 6126 1
* 17 446
* 17 590
+ 6136 6137
+ 17 6138
+ 17 6139
* 5731 17
* 5733 112
= 1 6142
= 6142 1
* 5740 17
+ 51 5745
* 6146 112
= 6147 1
* 51 17
* 5739 17
+ 6149 6150
* 51 112
* 5745 112
+ 6152 6153
= 6154 1
+ 17 6150
+ 112 6153
= 6157 113
= 6153 1
* 5738 17
+ 6149 6160
* 5744 112
+ 6152 6162
= 6163 1
+ 17 6160
+ 112 6162
= 6166 113
= 6162 1
* 446 17
* 590 17
+ 6169 6170
* 590 112
* 597 112
+ 6172 6173
= 6174 1
+ 6136 6170
* 112 590
+ 6177 6173
+ 6177 1
= 6178 6179
* 597 1
* 1 597
= 6181 6182
spec 66 590 2312
spec 6183 17 6184
refl 6176
law 6186
subst 6180 6170 6137 6185 6187
+ 1 6173
= 6174 6189
* 590 1
* 1 590
= 6191 6192
spec 66 446 2312
spec 6193 17 6194
refl 6171
law 6196
subst 6190 6169 6136 6195 6197
subst 6175 6176 6138 6188 6198
* 5744 1
+ 6191 6181
= 6200 6201
* 5781 1
+ 6181 59
= 6203 6204
all 6205
spec 80 446 2312
spec 6206 590 6207
spec 6202 17 6208
subst 6168 6171 6138 6199 6209
refl 6165
law 6211
subst 6167 6160 6138 6210 6212
+ 1 6162
= 6163 6214
spec 56 17 2312
refl 6161
law 6217
subst 6215 6149 17 6216 6218
subst 6164 6165 6139 6213 6219
* 5745 1
+ 55 6200
= 6221 6222
* 5796 1
+ 55 59
= 6224 6225
all 6226
spec 80 51 2312
spec 6227 5738 6228
spec 6223 17 6229
subst 6159 6161 6139 6220 6230
refl 6156
law 6232
subst 6158 6150 6139 6231 6233
+ 1 6153
= 6154 6235
refl 6151
law 6237
subst 6236 6149 17 6216 6238
subst 6155 6156 6140 6234 6239
* 6146 1
+ 55 6221
= 6241 6242
spec 6227 5739 6228
spec 6243 17 6244
subst 6148 6151 6140 6240 6245
* 1 112
= 6142 6247
refl 6141
law 6249
subst 6248 5731 5740 5869 6250
subst 6144 6145 6140 6246 6251
subst 6143 6141 6140 6252 6250
+ 17 6137
+ 17 6136
+ 6254 6255
* 112 597
+ 112 6257
+ 112 6177
+ 6258 6259
= 6260 1
+ 6137 6255
+ 17 6262
+ 6257 6259
+ 112 6264
= 6265 113
= 6264 1
+ 6137 6136
+ 17 6268
+ 6257 6177
+ 112 6270
= 6271 113
+ 6257 1
+ 1 6257
= 6273 6274
spec 15 6137 2312
spec 6275 6136 6276
refl 6269
law 6278
subst 6272 6268 6138 6277 6279
+ 6257 113
+ 112 6273
= 6281 6282
* 127 765
+ 6284 8
+ 6284 1
+ 5 6286
= 6285 6287
all 6288
spec 34 6137 2312
spec 6289 17 6290
spec 6283 6136 6291
subst 6267 6269 6139 6280 6292
refl 6263
law 6294
subst 6266 6262 6139 6293 6295
+ 6258 1
= 6297 6282
+ 127 5
+ 6299 1
+ 127 8
= 6300 6301
all 6302
spec 23 17 2312
spec 6303 6137 6304
spec 6298 6255 6305
subst 6261 6263 6140 6296 6306
+ 6254 6122
+ 6258 6125
= 6309 6297
= 6125 1
* 5871 17
* 5754 112
= 6313 1
+ 6149 6169
+ 6152 6172
= 6316 1
+ 17 6169
+ 112 6172
= 6319 113
refl 6318
law 6321
subst 6320 6169 6136 6195 6322
+ 1 6172
= 6316 6324
refl 6315
law 6326
subst 6325 6149 17 6216 6327
subst 6317 6318 6255 6323 6328
* 5754 1
+ 55 6191
= 6330 6331
spec 6227 446 6228
spec 6332 17 6333
subst 6314 6315 6255 6329 6334
= 6125 6247
refl 6122
law 6337
subst 6336 638 5871 5921 6338
subst 6311 6312 6255 6335 6339
refl 6308
law 6341
subst 6310 6122 6255 6340 6342
+ 1 6125
= 6126 6344
= 6124 1
* 5754 17
* 5825 112
= 6348 1
+ 6149 6170
+ 6152 6173
= 6351 1
+ 17 6170
+ 112 6173
= 6354 113
refl 6353
law 6356
subst 6355 6170 6137 6185 6357
= 6351 6189
refl 6350
law 6360
subst 6359 6149 17 6216 6361
subst 6352 6353 6254 6358 6362
* 5825 1
+ 55 6181
= 6364 6365
spec 6227 590 6228
spec 6366 17 6367
subst 6349 6350 6254 6363 6368
= 6124 6247
refl 6121
law 6371
subst 6370 848 5754 5862 6372
subst 6346 6347 6254 6369 6373
refl 6123
law 6375
subst 6345 6121 6254 6374 6376
subst 6135 6308 6256 6343 6377
subst 6135 6256 6140 6307 6378
subst 6135 6140 6141 6253 6379
subst 6128 5730 597 6134 6380
* 1022 1
+ 6382 6118
= 6383 6126
= 1 6114
+ 590 638
= 6386 597
imp 3637 1028
imp 3072 4722
imp 6389 89
imp 6390 89
imp 3645 6391
imp 6392 89
imp 6393 89
all 6394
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
imp 3643 6405
imp 6406 89
imp 6388 6407
imp 6408 89
= 3830 765
imp 6410 89
all 6411
imp 6412 89
= 446 0
imp 6413 6414
= 5884 798
imp 6416 89
all 6417
imp 6418 89
+ 1179 112
= 6420 1084
= 637 3047
imp 6422 89
all 6423
imp 6424 89
+ 3052 127
= 17 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6425 6431
imp 6432 89
imp 6433 89
imp 3044 6434
imp 6435 89
imp 6436 89
imp 258 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
* 59 798
= 6446 17
imp 6447 89
imp 1146 6448
imp 6449 89
imp 6450 89
imp 6445 6451
imp 6452 89
imp 6453 89
imp 3875 6454
imp 6455 89
imp 6456 89
imp 6421 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6419 6471
imp 6472 89
imp 6415 6473
imp 6474 89
+ 597 848
= 6476 765
= 2918 1563
imp 6478 89
all 6479
imp 6480 89
+ 1568 590
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
imp 6489 89
imp 1560 6490
imp 6491 89
imp 6492 89
imp 258 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 6498 89
all 6499
imp 6500 89
* 70 446
= 6502 112
imp 5041 6503
imp 1348 6504
imp 6501 6505
imp 6477 6506
imp 6475 6507
= 5315 798
imp 6509 89
all 6510
imp 6511 89
= 590 0
imp 6512 6513
+ 798 1
= 6515 1036
imp 6516 89
all 6517
imp 6518 89
+ 1084 112
= 6520 1047
= 169 5184
imp 6522 89
all 6523
imp 6524 89
imp 6525 297
all 6526
all 6527
* 3764 5
s 6529
= 1046 6530
imp 6531 89
all 6532
imp 6533 89
* 1 6530
+ 6535 446
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6534 6541
imp 6542 89
imp 6543 89
imp 6528 6544
imp 6545 89
imp 6546 89
imp 258 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
= 637 3850
imp 6556 89
all 6557
imp 6558 89
+ 3855 127
= 17 6560
imp 6561 89
all 6562
imp 6563 89
imp 6564 89
imp 6559 6565
imp 6566 89
imp 6567 89
imp 3848 6568
imp 6569 89
imp 6570 89
imp 258 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
* 59 1036
= 6580 17
imp 6581 89
imp 1146 6582
imp 6583 89
imp 6584 89
imp 6579 6585
imp 6586 89
imp 6587 89
imp 6555 6588
imp 6589 89
imp 6590 89
imp 6521 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
all 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6519 6605
imp 6606 89
imp 6514 6607
imp 6608 89
+ 765 1022
= 6610 798
= 1023 1087
imp 6612 89
all 6613
imp 6614 89
+ 1092 597
= 17 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 1083 6624
imp 6625 89
imp 6626 89
imp 258 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
= 3231 127
imp 5169 6636
imp 3299 6637
imp 6635 6638
imp 6611 6639
imp 6609 6640
all 6641
= 5428 1036
imp 6643 89
all 6644
imp 6645 89
= 597 0
imp 6646 6647
+ 1036 1
= 6649 1179
imp 6650 89
all 6651
imp 6652 89
+ 1047 112
= 6654 1076
= 169 5322
imp 6656 89
all 6657
imp 6658 89
imp 6659 297
all 6660
all 6661
* 3939 5
s 6663
= 1046 6664
imp 6665 89
all 6666
imp 6667 89
* 1 6664
+ 6669 446
= 17 6670
imp 6671 89
all 6672
imp 6673 89
imp 6674 89
imp 6668 6675
imp 6676 89
imp 6677 89
imp 6662 6678
imp 6679 89
imp 6680 89
imp 258 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
= 637 6530
imp 6690 89
all 6691
imp 6692 89
+ 6535 127
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6693 6699
imp 6700 89
imp 6701 89
imp 6528 6702
imp 6703 89
imp 6704 89
imp 258 6705
imp 6706 89
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
all 6711
imp 6712 89
* 59 1179
= 6714 17
imp 6715 89
imp 1146 6716
imp 6717 89
imp 6718 89
imp 6713 6719
imp 6720 89
imp 6721 89
imp 6689 6722
imp 6723 89
imp 6724 89
imp 6655 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
all 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6653 6739
imp 6740 89
imp 6648 6741
imp 6742 89
+ 798 1222
= 6744 1036
imp 5307 3301
imp 1112 6746
imp 1075 6747
imp 6745 6748
imp 6743 6749
all 6750
all 6751
= 5541 1179
imp 6753 89
all 6754
imp 6755 89
= 765 0
imp 6756 6757
+ 1179 1
= 6759 1084
imp 6760 89
all 6761
imp 6762 89
+ 1076 112
= 6764 1038
= 169 5435
imp 6766 89
all 6767
imp 6768 89
imp 6769 297
all 6770
all 6771
* 5185 5
s 6773
= 1046 6774
imp 6775 89
all 6776
imp 6777 89
* 1 6774
+ 6779 446
= 17 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6778 6785
imp 6786 89
imp 6787 89
imp 6772 6788
imp 6789 89
imp 6790 89
imp 258 6791
imp 6792 89
imp 6793 89
all 6794
imp 6795 89
imp 6796 89
all 6797
imp 6798 89
= 637 6664
imp 6800 89
all 6801
imp 6802 89
+ 6669 127
= 17 6804
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
imp 6811 89
imp 6662 6812
imp 6813 89
imp 6814 89
imp 258 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
* 59 1084
= 6824 17
imp 6825 89
imp 1146 6826
imp 6827 89
imp 6828 89
imp 6823 6829
imp 6830 89
imp 6831 89
imp 6799 6832
imp 6833 89
imp 6834 89
imp 6765 6835
imp 6836 89
imp 6837 89
all 6838
imp 6839 89
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6763 6849
imp 6850 89
imp 6758 6851
imp 6852 89
imp 1146 1148
imp 3669 6854
imp 3072 6855
imp 3645 6856
imp 6853 6857
all 6858
all 6859
all 6860
+ 1048 1
= 6862 1084
imp 6863 89
all 6864
imp 6865 89
imp 6866 1028
+ 1084 1
= 6868 1047
imp 6869 89
all 6870
imp 6871 89
+ 1038 112
= 6873 3037
= 169 5548
imp 6875 89
all 6876
imp 6877 89
imp 6878 297
all 6879
all 6880
* 5323 5
s 6882
= 1046 6883
imp 6884 89
all 6885
imp 6886 89
* 1 6883
+ 6888 446
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6887 6894
imp 6895 89
imp 6896 89
imp 6881 6897
imp 6898 89
imp 6899 89
imp 258 6900
imp 6901 89
imp 6902 89
all 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
= 637 6774
imp 6909 89
all 6910
imp 6911 89
+ 6779 127
= 17 6913
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
imp 6912 6918
imp 6919 89
imp 6920 89
imp 6772 6921
imp 6922 89
imp 6923 89
imp 258 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 1152
imp 6933 89
imp 6934 89
imp 6908 6935
imp 6936 89
imp 6937 89
imp 6874 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6872 6952
imp 6953 89
imp 6867 6954
imp 6955 89
imp 6445 1252
imp 3875 6957
imp 6421 6958
imp 6956 6959
all 6960
all 6961
all 6962
all 6963
+ 3045 1
= 6965 590
imp 6966 89
all 6967
imp 6968 89
imp 6969 1028
= 1030 1076
imp 6971 89
all 6972
imp 6973 89
= 1035 3841
= 169 5654
imp 6976 89
all 6977
imp 6978 89
imp 6979 297
all 6980
all 6981
* 5436 5
s 6983
= 1046 6984
imp 6985 89
all 6986
imp 6987 89
* 1 6984
+ 6989 446
= 17 6990
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 6988 6995
imp 6996 89
imp 6997 89
imp 6982 6998
imp 6999 89
imp 7000 89
imp 258 7001
imp 7002 89
imp 7003 89
all 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 1155
imp 7010 89
imp 7011 89
imp 6975 7012
imp 7013 89
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 7025 89
imp 6974 7026
imp 7027 89
imp 6970 7028
imp 7029 89
= 1177 1047
imp 6555 1253
imp 7031 7032
imp 7030 7033
all 7034
all 7035
all 7036
all 7037
all 7038
spec 1262 597 2312
spec 7039 590 7040
spec 6964 127 7041
spec 6861 638 7042
spec 6752 17 7043
spec 6642 5 7044
spec 6508 4901 7045
mp 6409 7046 2312
= 6476 1
subst 6130 5730 5739 5866 5864
= 6476 3639
refl 6386
law 7051
subst 7050 638 5871 5921 7052
subst 7048 5875 5739 5891 7053
subst 7048 5739 5730 7049 7054
subst 7048 5730 597 2312 7055
mp 6387 7047 7056
mp 1348 7057 2312
mp 1372 7058 2312
mp 4932 7059 6101
refl 6107
law 7061
subst 6385 6107 17 7060 7062
* 848 1
+ 6124 7064
= 7065 6126
= 1 6117
= 5730 597
imp 3697 3267
imp 3728 3305
imp 7070 89
imp 7071 89
imp 3072 7072
imp 7073 89
imp 7074 89
imp 3704 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 3702 7089
imp 7090 89
imp 7069 7091
imp 7092 89
= 3830 1222
imp 7094 89
all 7095
imp 7096 89
imp 7097 1028
= 3026 798
imp 7099 89
all 7100
imp 7101 89
= 5055 1084
imp 5080 1152
imp 7104 89
imp 7105 89
imp 3875 7106
imp 7107 89
imp 7108 89
imp 7103 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7102 7123
imp 7124 89
imp 7098 7125
imp 7126 89
= 5732 765
* 5042 127
= 7129 112
imp 6070 7130
imp 4986 7131
imp 6501 7132
imp 7128 7133
imp 7127 7134
= 5315 1187
imp 7136 89
all 7137
imp 7138 89
imp 7139 6414
= 3830 1036
imp 7141 89
all 7142
imp 7143 89
= 5182 1047
imp 5244 6451
imp 7146 89
imp 7147 89
imp 6555 7148
imp 7149 89
imp 7150 89
imp 7145 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
all 7163
imp 7164 89
imp 7144 7165
imp 7166 89
imp 7140 7167
imp 7168 89
+ 1222 597
= 7170 798
= 1373 127
imp 6014 7172
imp 3364 7173
imp 6635 7174
imp 7171 7175
imp 7169 7176
all 7177
= 5428 1321
imp 7179 89
all 7180
imp 7181 89
imp 7182 6513
= 5315 1179
imp 7184 89
all 7185
imp 7186 89
= 5320 1076
imp 5382 6585
imp 7189 89
imp 7190 89
imp 6689 7191
imp 7192 89
imp 7193 89
imp 7188 7194
imp 7195 89
imp 7196 89
all 7197
imp 7198 89
imp 7199 89
all 7200
imp 7201 89
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
imp 7187 7208
imp 7209 89
imp 7183 7210
imp 7211 89
+ 1187 765
= 7213 1036
imp 5958 3232
imp 3532 7215
imp 1075 7216
imp 7214 7217
imp 7212 7218
all 7219
all 7220
= 5541 1561
imp 7222 89
all 7223
imp 7224 89
imp 7225 6647
= 5428 1084
imp 7227 89
all 7228
imp 7229 89
= 5433 1038
imp 5495 6719
imp 7232 89
imp 7233 89
imp 6799 7234
imp 7235 89
imp 7236 89
imp 7231 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
all 7249
imp 7250 89
imp 7230 7251
imp 7252 89
imp 7226 7253
imp 7254 89
imp 1146 3301
imp 3728 7256
imp 3072 7257
imp 3704 7258
imp 7255 7259
all 7260
all 7261
all 7262
= 6862 1085
imp 7264 89
all 7265
imp 7266 89
imp 7267 1028
= 5541 1047
imp 7269 89
all 7270
imp 7271 89
= 5546 3037
imp 6908 5611
imp 7274 89
imp 7275 89
imp 7273 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
imp 7272 7290
imp 7291 89
imp 7268 7292
imp 7293 89
imp 5080 1252
imp 3875 7295
imp 7103 7296
imp 7294 7297
all 7298
all 7299
all 7300
all 7301
spec 7039 848 7040
spec 7302 112 7303
spec 7263 446 7304
spec 7221 17 7305
spec 7178 1120 7306
spec 7135 1 7307
mp 7093 7308 2312
mp 7068 7309 2312
mp 1348 7310 2312
mp 4959 7311 6045
mp 4806 7312 2312
refl 6110
law 7314
subst 7067 6110 17 7313 7315
subst 7066 17 6110 7316 6376
subst 6384 17 6107 7063 7317
subst 6120 6123 4904 6381 7318
* 5 112
* 1 7320
* 112 446
* 5 7322
* 1 7323
* 446 590
* 112 7325
* 5 7326
* 1 7327
* 5 6177
* 1 7329
* 5 127
* 1 7331
* 127 446
* 5 7333
* 1 7334
* 127 7325
* 5 7336
* 1 7337
* 127 590
* 5 7339
* 1 7340
+ 7338 7341
+ 7335 7342
+ 7332 7343
+ 7330 7344
+ 7328 7345
+ 7324 7346
+ 7321 7347
= 1 6119
+ 7328 7330
+ 7324 7350
+ 7321 7351
+ 7344 7352
* 5 6136
* 17 7325
* 5 7355
* 590 597
* 446 7357
* 17 7358
* 5 7359
* 446 597
* 17 7361
* 5 7362
+ 7360 7363
+ 7356 7364
+ 7354 7365
* 17 127
* 5 7367
* 17 7339
* 5 7369
* 127 7357
* 17 7371
* 5 7372
* 127 597
* 17 7374
* 5 7375
+ 7373 7376
+ 7370 7377
+ 7368 7378
+ 7366 7379
= 7380 1
+ 7330 7343
+ 7328 7382
+ 7324 7383
+ 7321 7384
+ 7332 7385
+ 7376 7365
+ 7373 7387
+ 7370 7388
+ 7368 7389
+ 7354 7390
= 7391 1
+ 7332 7384
+ 7321 7393
+ 7354 7389
+ 7368 7395
+ 7368 1
= 7396 7397
= 7395 1
+ 7332 7383
+ 7324 7400
+ 7354 7388
+ 7370 7402
+ 7370 1
= 7403 7404
= 7402 1
+ 7332 7382
+ 7328 7407
+ 7354 7387
+ 7373 7409
+ 7373 1
= 7410 7411
+ 7376 1
+ 7354 7413
+ 7354 1
+ 7376 7415
= 7414 7416
* 17 6177
+ 7418 8
+ 7418 1
+ 5 7420
= 7419 7421
all 7422
spec 34 7332 2312
spec 7423 7330 7424
spec 7417 7343 7425
refl 7408
law 7427
subst 7412 7407 7345 7426 7428
+ 7354 7411
+ 7373 7415
= 7430 7431
spec 7423 7328 7424
spec 7432 7382 7433
subst 7406 7408 7346 7429 7434
refl 7401
law 7436
subst 7405 7400 7346 7435 7437
+ 7354 7404
+ 7370 7415
= 7439 7440
spec 7423 7324 7424
spec 7441 7383 7442
subst 7399 7401 7347 7438 7443
refl 7394
law 7445
subst 7398 7393 7347 7444 7446
+ 7354 7397
+ 7368 7415
= 7448 7449
spec 7423 7321 7424
spec 7450 7384 7451
subst 7392 7394 7348 7447 7452
+ 7343 7352
+ 7332 7454
+ 7365 7379
+ 7354 7456
= 7457 7415
= 7456 1
+ 7330 7342
+ 7328 7460
+ 7324 7461
+ 7321 7462
+ 7335 7463
+ 7376 7364
+ 7373 7465
+ 7370 7466
+ 7368 7467
+ 7356 7468
= 7469 1
+ 7335 7462
+ 7321 7471
+ 7356 7467
+ 7368 7473
= 7474 7397
= 7473 1
+ 7335 7461
+ 7324 7477
+ 7356 7466
+ 7370 7479
= 7480 7404
= 7479 1
+ 7335 7460
+ 7328 7483
+ 7356 7465
+ 7373 7485
= 7486 7411
+ 7356 7413
+ 7356 1
+ 7376 7489
= 7488 7490
* 112 7357
* 17 7492
+ 7493 8
+ 7493 1
+ 5 7495
= 7494 7496
all 7497
spec 34 7335 2312
spec 7498 7330 7499
spec 7491 7342 7500
refl 7484
law 7502
subst 7487 7483 7382 7501 7503
+ 7356 7411
+ 7373 7489
= 7505 7506
spec 7498 7328 7499
spec 7507 7460 7508
subst 7482 7484 7383 7504 7509
refl 7478
law 7511
subst 7481 7477 7383 7510 7512
+ 7356 7404
+ 7370 7489
= 7514 7515
spec 7498 7324 7499
spec 7516 7461 7517
subst 7476 7478 7384 7513 7518
refl 7472
law 7520
subst 7475 7471 7384 7519 7521
+ 7356 7397
+ 7368 7489
= 7523 7524
spec 7498 7321 7499
spec 7525 7462 7526
subst 7470 7472 7385 7522 7527
+ 7342 7352
+ 7335 7529
+ 7364 7379
+ 7356 7531
= 7532 7489
= 7531 1
+ 7330 7341
+ 7328 7535
+ 7324 7536
+ 7321 7537
+ 7338 7538
+ 7376 7363
+ 7373 7540
+ 7370 7541
+ 7368 7542
+ 7360 7543
= 7544 1
+ 7338 7537
+ 7321 7546
+ 7360 7542
+ 7368 7548
= 7549 7397
= 7548 1
+ 7338 7536
+ 7324 7552
+ 7360 7541
+ 7370 7554
= 7555 7404
= 7554 1
+ 7338 7535
+ 7328 7558
+ 7360 7540
+ 7373 7560
= 7561 7411
+ 7360 7413
+ 7360 1
+ 7376 7564
= 7563 7565
* 597 765
* 590 7567
* 112 7568
* 17 7569
+ 7570 8
+ 7570 1
+ 5 7572
= 7571 7573
all 7574
spec 34 7338 2312
spec 7575 7330 7576
spec 7566 7341 7577
refl 7559
law 7579
subst 7562 7558 7460 7578 7580
+ 7360 7411
+ 7373 7564
= 7582 7583
spec 7575 7328 7576
spec 7584 7535 7585
subst 7557 7559 7461 7581 7586
refl 7553
law 7588
subst 7556 7552 7461 7587 7589
+ 7360 7404
+ 7370 7564
= 7591 7592
spec 7575 7324 7576
spec 7593 7536 7594
subst 7551 7553 7462 7590 7595
refl 7547
law 7597
subst 7550 7546 7462 7596 7598
+ 7360 7397
+ 7368 7564
= 7600 7601
spec 7575 7321 7576
spec 7602 7537 7603
subst 7545 7547 7463 7599 7604
+ 7341 7352
+ 7338 7606
+ 7363 7379
+ 7360 7608
= 7609 7564
= 7608 1
+ 7341 7351
+ 7321 7612
+ 7363 7378
+ 7368 7614
= 7615 7397
= 7614 1
+ 7341 7350
+ 7324 7618
+ 7363 7377
+ 7370 7620
= 7621 7404
= 7620 1
+ 7341 7330
+ 7328 7624
+ 7363 7376
+ 7373 7626
= 7627 7411
+ 7363 1
+ 1 7363
= 7629 7630
spec 15 7341 2312
spec 7631 7330 7632
refl 7625
law 7634
subst 7628 7624 7535 7633 7635
+ 7363 7411
+ 7373 7629
= 7637 7638
* 590 765
* 112 7640
* 17 7641
+ 7642 8
+ 7642 1
+ 5 7644
= 7643 7645
all 7646
spec 34 7341 2312
spec 7647 7328 7648
spec 7639 7330 7649
subst 7623 7625 7536 7636 7650
refl 7619
law 7652
subst 7622 7618 7536 7651 7653
+ 7363 7404
+ 7370 7629
= 7655 7656
spec 7647 7324 7648
spec 7657 7350 7658
subst 7617 7619 7537 7654 7659
refl 7613
law 7661
subst 7616 7612 7537 7660 7662
+ 7363 7397
+ 7368 7629
= 7664 7665
spec 7647 7321 7648
spec 7666 7351 7667
subst 7611 7613 7538 7663 7668
refl 7607
law 7670
subst 7610 7606 7538 7669 7671
+ 7364 1
+ 7360 7629
= 7673 7674
+ 7570 5
+ 7676 1
= 7677 7571
all 7678
spec 23 7338 2312
spec 7679 7341 7680
spec 7675 7352 7681
subst 7534 7607 7539 7672 7682
subst 7534 7539 7463 7605 7683
refl 7530
law 7685
subst 7533 7529 7463 7684 7686
+ 7365 1
+ 7356 7673
= 7688 7689
+ 7493 5
+ 7691 1
= 7692 7494
all 7693
spec 23 7335 2312
spec 7694 7342 7695
spec 7690 7352 7696
subst 7459 7530 7464 7687 7697
subst 7459 7464 7385 7528 7698
refl 7455
law 7700
subst 7458 7454 7385 7699 7701
+ 7366 1
+ 7354 7688
= 7703 7704
+ 7418 5
+ 7706 1
= 7707 7419
all 7708
spec 23 7332 2312
spec 7709 7343 7710
spec 7705 7352 7711
subst 7381 7455 7386 7702 7712
subst 7381 7386 7348 7453 7713
+ 7344 6111
+ 7366 6118
= 7716 7703
= 6118 1
+ 7321 7330
* 5871 7719
+ 7368 7376
* 5754 7721
= 7722 1
+ 7324 7328
+ 7719 7724
+ 7370 7373
+ 7721 7726
= 7727 1
+ 7330 7724
+ 7321 7729
+ 7376 7726
+ 7368 7731
= 7732 7397
= 7731 1
+ 7330 7328
+ 7324 7735
+ 7376 7373
+ 7370 7737
= 7738 7404
+ 1 7376
= 7413 7740
spec 15 7330 2312
spec 7741 7328 7742
refl 7736
law 7744
subst 7739 7735 7350 7743 7745
+ 7376 7404
+ 7370 7413
= 7747 7748
* 446 765
* 112 7750
* 17 7751
+ 7752 8
+ 7752 1
+ 5 7754
= 7753 7755
all 7756
spec 34 7330 2312
spec 7757 7324 7758
spec 7749 7328 7759
subst 7734 7736 7351 7746 7760
refl 7730
law 7762
subst 7733 7729 7351 7761 7763
+ 7721 1
+ 7368 7413
= 7765 7766
* 17 7322
+ 7768 5
+ 7769 1
+ 7768 8
= 7770 7771
all 7772
spec 23 7321 2312
spec 7773 7330 7774
spec 7767 7724 7775
subst 7728 7730 7352 7764 7776
* 51 7719
* 446 7719
+ 7778 7779
* 51 7721
* 590 7721
+ 7781 7782
= 7783 1
+ 7719 7779
+ 7721 7782
= 7786 7765
= 7782 1
* 446 7321
* 446 7330
+ 7789 7790
* 590 7368
* 590 7376
+ 7792 7793
= 7794 1
+ 7324 7790
+ 7370 7793
= 7797 7404
= 7793 1
* 446 7329
* 1 7800
* 590 7375
* 5 7802
= 7803 59
= 7802 1
* 446 6177
* 5 7806
* 590 7374
* 17 7808
= 7809 70
= 7808 1
* 7322 590
* 7339 1
* 127 6191
= 7813 7814
* 446 5
* 7816 1
* 446 59
= 7817 7818
all 7819
spec 86 112 2312
spec 7820 446 7821
spec 7815 590 7822
* 446 112
* 7824 590
* 590 127
* 7826 597
= 7827 6182
spec 6193 112 6194
refl 7825
law 7830
subst 7828 7824 7322 7829 7831
= 1 7827
* 7826 1
* 127 1
* 590 7835
= 7834 7836
* 597 5
* 7838 1
* 597 59
= 7839 7840
all 7841
spec 86 446 2312
spec 7842 112 7843
spec 7837 590 7844
subst 7833 7825 7806 7845 7831
subst 7811 7825 7812 7832 7846
subst 7811 7812 7326 7823 7847
refl 7807
law 7849
subst 7810 7806 7326 7848 7850
* 5 446
* 7852 6177
* 6137 1
* 17 6191
= 7854 7855
* 148 1
* 112 59
= 7857 7858
all 7859
spec 86 5 2312
spec 7860 446 7861
spec 7856 6177 7862
* 7816 6177
* 6170 7374
* 1 7374
= 7865 7866
spec 6193 5 6194
refl 7864
law 7869
subst 7867 7816 7852 7868 7870
= 1 7865
* 6170 1
* 590 70
= 7873 7874
spec 7842 5 7843
spec 7875 6177 7876
subst 7872 7864 7800 7877 7870
subst 7805 7864 7853 7871 7878
subst 7805 7853 7807 7863 7879
subst 7805 7807 7327 7851 7880
refl 7801
law 7882
subst 7804 7800 7327 7881 7883
* 1 446
* 7885 7329
* 5 590
* 7887 1
* 5 6191
= 7888 7889
spec 86 1 2312
spec 85 446 7891
spec 7890 7329 7892
* 446 1
* 7894 7329
* 590 5
* 7896 7375
* 1 7375
= 7897 7898
spec 6193 1 6194
refl 7895
law 7901
subst 7899 7894 7885 7900 7902
= 1 7897
* 7896 1
* 590 59
= 7905 7906
spec 7842 1 7843
spec 7907 7329 7908
subst 7904 7895 7790 7909 7902
subst 7799 7895 7886 7903 7910
subst 7799 7886 7801 7893 7911
subst 7799 7801 7328 7884 7912
refl 7796
law 7914
subst 7798 7790 7328 7913 7915
+ 1 7793
= 7794 7917
= 7792 1
* 446 7320
* 1 7920
* 590 7367
* 5 7922
= 7923 59
= 7922 1
* 5 7824
* 17 7826
= 7927 70
refl 7926
law 7929
subst 7928 7824 7322 7829 7930
* 7852 112
spec 7856 112 7862
* 7816 112
* 6170 127
* 1 127
= 7935 7936
refl 7934
law 7938
subst 7937 7816 7852 7868 7939
= 1 7935
spec 7875 112 7876
subst 7941 7934 7920 7942 7939
subst 7925 7934 7932 7940 7943
subst 7925 7932 7926 7933 7944
subst 7925 7926 7323 7931 7945
refl 7921
law 7947
subst 7924 7920 7323 7946 7948
* 7885 7320
spec 7890 7320 7892
* 7894 7320
* 7896 7367
* 1 7367
= 7953 7954
refl 7952
law 7956
subst 7955 7894 7885 7900 7957
= 1 7953
spec 7907 7320 7908
subst 7959 7952 7789 7960 7957
subst 7919 7952 7950 7958 7961
subst 7919 7950 7921 7951 7962
subst 7919 7921 7324 7949 7963
refl 7791
law 7965
subst 7918 7789 7324 7964 7966
subst 7795 7796 7724 7916 7967
* 590 7397
+ 7792 6191
= 7969 7970
* 597 8
+ 7838 6181
= 7972 7973
all 7974
spec 74 446 2312
spec 7975 7321 7976
spec 7971 7330 7977
subst 7788 7791 7724 7968 7978
refl 7785
law 7980
subst 7787 7779 7724 7979 7981
+ 1 7782
= 7783 7983
= 7781 1
* 51 7321
* 51 7330
+ 7986 7987
* 51 7368
* 51 7376
+ 7989 7990
= 7991 1
+ 7321 7987
+ 7368 7990
= 7994 7397
spec 56 7330 2312
refl 7993
law 7997
subst 7995 7987 7330 7996 7998
+ 1 7990
= 7991 8000
spec 56 7321 2312
refl 7988
law 8003
subst 8001 7986 7321 8002 8004
subst 7992 7993 7719 7999 8005
* 51 7397
+ 7989 55
= 8007 8008
* 51 8
+ 244 55
= 8010 8011
all 8012
spec 74 51 2312
spec 8013 7321 8014
spec 8009 7330 8015
subst 7985 7988 7719 8006 8016
refl 7780
law 8018
subst 7984 7778 7719 8017 8019
subst 7784 7785 7725 7982 8020
spec 6332 7719 6333
subst 7723 7780 7725 8021 8022
subst 7723 7725 7352 7777 8023
* 5871 6110
* 5754 6117
= 8026 6330
= 6117 1
* 1 7887
+ 64 8029
* 8030 112
* 5 17
* 17 597
* 5 8033
+ 8032 8034
* 8035 127
= 8036 1
* 64 112
* 8029 112
+ 8038 8039
* 8032 127
* 8034 127
+ 8041 8042
= 8043 1
+ 7321 8039
+ 7368 8042
= 8046 7397
= 8042 1
* 7887 112
* 1 8049
* 8033 127
* 5 8051
= 8052 59
= 8051 1
* 5 6172
* 597 127
* 17 8056
= 8057 70
spec 6183 112 6184
refl 8055
law 8060
subst 8058 6172 6177 8059 8061
* 8033 1
* 17 6181
= 8063 8064
spec 7860 590 7861
spec 8065 112 8066
subst 8054 8055 7329 8062 8067
refl 8050
law 8069
subst 8053 8049 7329 8068 8070
* 8034 1
* 5 8063
= 8072 8073
spec 85 7887 7891
spec 8074 112 8075
subst 8048 8050 7330 8071 8076
refl 8045
law 8078
subst 8047 8039 7330 8077 8079
+ 1 8042
= 8043 8081
* 8032 1
* 5 70
= 8083 8084
spec 85 5 7891
spec 8085 112 8086
refl 8040
law 8088
subst 8082 8038 7321 8087 8089
subst 8044 8045 7719 8080 8090
* 8035 1
+ 8083 8072
= 8092 8093
* 17 112
+ 8095 5
* 8096 1
* 8095 1
+ 8098 59
= 8097 8099
all 8100
spec 80 64 2312
spec 8101 8029 8102
spec 8094 112 8103
subst 8037 8040 7719 8091 8104
= 6117 7936
= 6116 1
+ 5 7887
* 8108 1
+ 17 8033
* 8110 5
= 8111 1
+ 59 7888
* 8033 5
+ 69 8114
= 8115 1
+ 64 7888
+ 8032 8114
+ 8032 1
= 8118 8119
= 8114 1
* 5 6192
* 5 597
* 17 8123
= 8124 1
* 64 590
spec 8085 590 8086
* 69 597
= 8128 6182
* 1 17
= 70 8130
spec 66 5 2312
spec 8131 1 8132
refl 3231
law 8134
subst 8129 59 64 8133 8135
= 1 8128
spec 7860 1 7861
spec 84 590 8138
subst 8137 3231 8122 8139 8135
subst 8125 3231 8126 8136 8140
subst 8125 8126 8029 8127 8141
* 17 7838
= 8143 70
spec 6183 1 6184
refl 7889
law 8146
subst 8144 6191 6192 8145 8147
spec 8065 1 8066
subst 8121 7889 8122 8148 8149
subst 8121 8122 8029 8142 8150
refl 8117
law 8152
subst 8120 7888 8029 8151 8153
+ 1 8114
= 8115 8155
refl 8113
law 8157
subst 8156 59 64 8133 8158
subst 8116 8117 8030 8154 8159
* 8110 1
+ 70 8063
= 8161 8162
* 135 1
+ 335 59
= 8164 8165
all 8166
spec 80 5 2312
spec 8167 7887 8168
spec 8163 1 8169
subst 8112 8113 8030 8160 8170
= 6116 64
= 4904 1
* 5754 5
* 5825 17
= 8175 1
+ 244 7896
* 597 17
+ 6149 8178
= 8179 1
+ 5 7896
+ 17 8178
= 8182 25
spec 6183 5 6184
refl 8181
law 8185
subst 8183 7896 7887 8184 8186
+ 1 8178
= 8179 8188
spec 56 5 2312
refl 8177
law 8191
subst 8189 244 5 8190 8192
subst 8180 8181 8108 8187 8193
spec 6366 5 6367
subst 8176 8177 8108 8194 8195
= 4904 8130
refl 1120
law 8198
subst 8197 848 5754 5862 8199
subst 8173 8174 8108 8196 8200
refl 6109
law 8202
subst 8172 1120 8108 8201 8203
subst 8107 8109 8030 8171 8204
subst 8106 6109 8030 8205 7315
subst 8028 8031 7719 8105 8206
refl 8025
law 8208
subst 8027 6110 7719 8207 8209
* 1 6117
= 6118 8211
refl 6111
law 8213
subst 8212 638 5871 5921 8214
subst 7718 8025 7720 8210 8215
subst 7718 7720 7352 8024 8216
refl 7715
law 8218
subst 7717 6111 7352 8217 8219
+ 1 6118
= 6119 8221
= 6115 1
+ 7332 7335
* 5754 8224
+ 7354 7356
* 5825 8226
= 8227 1
+ 8224 7342
+ 8226 1
+ 7354 7489
= 8230 8231
spec 7709 7335 7710
spec 8232 7342 8233
* 51 8224
* 590 8224
+ 8235 8236
* 51 8226
* 597 8226
+ 8238 8239
= 8240 1
+ 8224 8236
+ 8226 8239
= 8243 8230
= 8239 1
+ 7341 7338
spec 7631 7338 7632
* 590 7332
* 590 7335
+ 8248 8249
* 597 7354
* 597 7356
+ 8251 8252
= 8253 1
+ 7341 8249
+ 7363 8252
= 8256 7629
= 8252 1
* 590 7334
* 1 8259
* 597 7355
* 5 8261
= 8262 59
= 8261 1
* 590 7333
* 5 8265
* 597 7325
* 17 8267
= 8268 70
= 8267 1
* 590 446
* 127 8271
* 597 590
* 446 8273
= 8274 7894
spec 6183 446 6184
refl 8272
law 8277
subst 8275 8271 7325 8276 8278
* 7339 446
* 7361 1
* 446 6181
= 8281 8282
all 7907
spec 86 127 2312
spec 8284 590 8285
spec 8283 446 8286
* 7826 446
* 597 446
* 8289 590
= 8290 6192
spec 6183 127 6184
refl 8288
law 8293
subst 8291 7826 7339 8292 8294
= 1 8290
* 8289 1
* 597 7894
= 8297 8298
* 765 5
* 8300 1
* 765 59
= 8301 8302
all 8303
spec 86 590 2312
spec 8304 127 8305
spec 8299 446 8306
subst 8296 8288 8265 8307 8294
subst 8270 8288 8280 8295 8308
subst 8270 8280 8272 8287 8309
subst 8270 8272 7336 8279 8310
refl 8266
law 8312
subst 8269 8265 7336 8311 8313
* 7887 7333
spec 8065 7333 8066
* 7896 7333
* 8178 7325
* 1 7325
= 8318 8319
refl 8317
law 8321
subst 8320 7896 7887 8184 8322
= 1 8318
* 8178 1
* 597 70
= 8325 8326
spec 8304 5 8305
spec 8327 7333 8328
subst 8324 8317 8259 8329 8322
subst 8264 8317 8315 8323 8330
subst 8264 8315 8266 8316 8331
subst 8264 8266 7337 8314 8332
refl 8260
law 8334
subst 8263 8259 7337 8333 8335
* 6192 7334
* 8123 1
* 5 6181
= 8338 8339
spec 85 590 7891
spec 8340 7334 8341
* 6191 7334
* 7838 7355
* 1 7355
= 8344 8345
refl 8343
law 8347
subst 8346 6191 6192 8145 8348
= 1 8344
spec 8304 1 8305
spec 7841 7334 8351
subst 8350 8343 8249 8352 8348
subst 8258 8343 8337 8349 8353
subst 8258 8337 8260 8342 8354
subst 8258 8260 7338 8336 8355
refl 8255
law 8357
subst 8257 8249 7338 8356 8358
+ 1 8252
= 8253 8360
= 8251 1
* 590 7331
* 1 8363
* 597 6136
* 5 8365
= 8366 59
= 8365 1
* 5 7826
* 17 8289
= 8370 70
refl 8369
law 8372
subst 8371 7826 7339 8292 8373
* 7887 127
spec 8065 127 8066
* 7896 127
* 8178 446
= 8378 7885
refl 8377
law 8380
subst 8379 7896 7887 8184 8381
= 1 8378
spec 8327 127 8328
subst 8383 8377 8363 8384 8381
subst 8368 8377 8375 8382 8385
subst 8368 8375 8369 8376 8386
subst 8368 8369 7340 8374 8387
refl 8364
law 8389
subst 8367 8363 7340 8388 8390
* 6192 7331
spec 8340 7331 8341
* 6191 7331
* 7838 6136
* 1 6136
= 8395 8396
refl 8394
law 8398
subst 8397 6191 6192 8145 8399
= 1 8395
spec 7841 7331 8351
subst 8401 8394 8248 8402 8399
subst 8362 8394 8392 8400 8403
subst 8362 8392 8364 8393 8404
subst 8362 8364 7341 8391 8405
refl 8250
law 8407
subst 8361 8248 7341 8406 8408
subst 8254 8255 8246 8359 8409
* 597 7415
+ 8251 6181
= 8411 8412
* 765 8
* 765 1
+ 8300 8415
= 8414 8416
all 8417
spec 74 590 2312
spec 8418 7332 8419
spec 8413 7335 8420
subst 8245 8250 8246 8410 8421
subst 8245 8246 7342 8247 8422
refl 8242
law 8424
subst 8244 8236 7342 8423 8425
+ 1 8239
= 8240 8427
= 8238 1
* 51 7332
* 51 7335
+ 8430 8431
* 51 7354
* 51 7356
+ 8433 8434
= 8435 1
+ 7332 8431
+ 7354 8434
= 8438 7415
spec 56 7335 2312
refl 8437
law 8441
subst 8439 8431 7335 8440 8442
+ 1 8434
= 8435 8444
spec 56 7332 2312
refl 8432
law 8447
subst 8445 8430 7332 8446 8448
subst 8436 8437 8224 8443 8449
* 51 7415
+ 8433 55
= 8451 8452
spec 8013 7332 8014
spec 8453 7335 8454
subst 8429 8432 8224 8450 8455
refl 8237
law 8457
subst 8428 8235 8224 8456 8458
subst 8241 8242 8229 8426 8459
spec 6366 8224 6367
subst 8228 8237 8229 8460 8461
subst 8228 8229 7344 8234 8462
* 5754 6107
* 5825 6114
= 8465 6364
= 6114 1
* 1 7852
+ 64 8468
* 8469 127
* 5 6137
+ 8032 8471
* 8472 446
= 8473 1
* 64 127
* 8468 127
+ 8475 8476
* 8032 446
* 8471 446
+ 8478 8479
= 8480 1
+ 7332 8476
+ 7354 8479
= 8483 7415
= 8479 1
* 7852 127
* 1 8486
* 6137 446
* 5 8488
= 8489 59
= 8488 1
* 446 127
* 5 8492
* 17 8271
= 8494 70
spec 6193 127 6194
refl 8493
law 8497
subst 8495 8492 7333 8496 8498
spec 7856 127 7862
subst 8491 8493 7334 8499 8500
refl 8487
law 8502
subst 8490 8486 7334 8501 8503
* 8471 1
* 5 7854
= 8505 8506
spec 85 7852 7891
spec 8507 127 8508
subst 8485 8487 7335 8504 8509
refl 8482
law 8511
subst 8484 8476 7335 8510 8512
+ 1 8479
= 8480 8514
spec 8085 127 8086
refl 8477
law 8517
subst 8515 8475 7332 8516 8518
subst 8481 8482 8224 8513 8519
* 8472 1
+ 8083 8505
= 8521 8522
spec 8101 8468 8102
spec 8523 127 8524
subst 8474 8477 8224 8520 8525
= 6114 7885
= 6113 1
+ 1 7885
* 5 8529
* 17 8108
= 8531 1
* 5 7885
+ 59 8533
* 17 7887
+ 69 8535
= 8536 1
+ 64 8533
+ 8032 8535
= 8539 8119
= 8535 1
* 64 446
spec 8085 446 8086
* 69 590
= 8544 6192
refl 1373
law 8546
subst 8545 59 64 8133 8547
= 1 8544
spec 84 446 8138
subst 8549 1373 8533 8550 8547
subst 8541 1373 8542 8548 8551
subst 8541 8542 8468 8543 8552
refl 8538
law 8554
subst 8540 8533 8468 8553 8555
+ 1 8535
= 8536 8557
refl 8534
law 8559
subst 8558 59 64 8133 8560
subst 8537 8538 8469 8556 8561
* 112 8
+ 148 335
= 8563 8564
all 8565
spec 74 5 2312
spec 8566 1 8567
spec 72 7885 8568
subst 8532 8534 8469 8562 8569
= 6113 70
= 1120 1
* 5871 1
= 8174 1
+ 55 7894
= 8177 1
+ 1 7894
= 8181 8
refl 8577
law 8579
subst 8578 7894 7885 7900 8580
+ 1 7896
= 8177 8582
refl 8575
law 8584
subst 8583 55 1 3120 8585
subst 8576 8577 8529 8581 8586
spec 6332 1 6333
subst 8574 8575 8529 8587 8588
= 1120 64
refl 4901
law 8591
subst 8590 638 5871 5921 8592
subst 8572 8573 8529 8589 8593
refl 6106
law 8595
subst 8571 4901 8529 8594 8596
subst 8528 8530 8469 8570 8597
subst 8527 6106 8469 8598 7062
subst 8467 8470 8224 8526 8599
refl 8464
law 8601
subst 8466 6107 8224 8600 8602
* 1 6114
= 6115 8604
refl 6108
law 8606
subst 8605 848 5754 5862 8607
subst 8223 8464 8225 8603 8608
subst 8223 8225 7344 8463 8609
refl 6112
law 8611
subst 8222 6108 7344 8610 8612
subst 6120 7715 7353 8220 8613
subst 6120 7353 7348 7714 8614
subst 7349 6112 7348 8615 8612
* 5 7325
* 1 8617
+ 8618 8029
+ 8468 8619
+ 64 8620
+ 112 127
* 8621 8622
* 17 7357
* 5 8624
+ 8625 8034
+ 8471 8626
+ 8032 8627
+ 127 446
* 8628 8629
= 8630 1
+ 7321 7332
+ 8632 7384
+ 7368 7354
+ 8634 7389
= 8635 1
+ 8634 1
= 8637 7449
spec 7773 7332 7774
spec 8638 7384 8639
subst 8636 7394 7348 7447 8640
* 64 8622
* 8620 8622
+ 8642 8643
* 8032 8629
* 8627 8629
+ 8645 8646
= 8647 1
+ 8632 8643
+ 8634 8646
= 8650 8637
= 8646 1
+ 7324 7335
+ 8653 7461
+ 7370 7356
+ 8655 7466
= 8656 1
+ 8655 1
= 8658 7515
* 112 7361
* 17 8660
+ 8661 5
+ 8662 1
+ 8661 8
= 8663 8664
all 8665
spec 23 7324 2312
spec 8666 7335 8667
spec 8659 7461 8668
subst 8657 7478 7384 7513 8669
* 8468 8622
* 8619 8622
+ 8671 8672
* 8471 8629
* 8626 8629
+ 8674 8675
= 8676 1
+ 8653 8672
+ 8655 8675
= 8679 8658
= 8675 1
+ 7328 7338
+ 8682 7535
+ 7373 7360
+ 8684 7540
= 8685 1
+ 8684 1
= 8687 7583
* 446 7567
* 112 8689
* 17 8690
+ 8691 5
+ 8692 1
+ 8691 8
= 8693 8694
all 8695
spec 23 7328 2312
spec 8696 7338 8697
spec 8688 7535 8698
subst 8686 7559 7461 7581 8699
* 8618 8622
* 8029 8622
+ 8701 8702
* 8625 8629
* 8034 8629
+ 8704 8705
= 8706 1
+ 8682 8702
+ 8684 8705
= 8709 8687
= 8705 1
* 8029 127
+ 8039 8712
* 8034 446
+ 8042 8714
= 8715 1
+ 7330 8712
+ 7376 8714
= 8718 7413
= 8714 1
* 1 8375
* 8033 446
* 5 8722
= 8723 59
= 8722 1
subst 8725 8369 7340 8374 8376
refl 8721
law 8727
subst 8724 8375 7340 8726 8728
spec 8074 127 8075
subst 8720 8721 7341 8729 8730
refl 8717
law 8732
subst 8719 8712 7341 8731 8733
+ 1 8714
= 8715 8735
refl 8713
law 8737
subst 8736 8039 7330 8077 8738
subst 8716 8717 7535 8734 8739
* 8034 128
+ 8042 8072
= 8741 8742
* 112 765
* 17 8744
* 8745 8
* 8745 5
* 8745 1
+ 8747 8748
= 8746 8749
all 8750
spec 74 8029 2312
spec 8751 112 8752
spec 8743 127 8753
subst 8711 8713 7535 8740 8754
refl 8708
law 8756
subst 8710 8702 7535 8755 8757
+ 1 8705
= 8706 8759
= 8704 1
* 8618 112
* 8618 127
+ 8762 8763
* 8625 127
* 8625 446
+ 8765 8766
= 8767 1
+ 7328 8763
+ 7373 8766
= 8770 7411
= 8766 1
* 8617 127
* 1 8773
* 8624 446
* 5 8775
= 8776 59
= 8775 1
* 7325 127
* 5 8779
* 7357 446
* 17 8781
= 8782 70
= 8781 1
* 446 7339
* 590 7361
= 8786 1
* 7333 590
* 7325 1
* 446 6191
= 8789 8790
spec 8284 446 8285
spec 8791 590 8792
* 8492 590
* 8271 597
= 8795 6182
refl 8794
law 8797
subst 8796 8492 7333 8496 8798
= 1 8795
* 8271 1
* 590 7894
= 8801 8802
spec 7842 127 7843
spec 8803 590 8804
subst 8800 8794 8785 8805 8798
subst 8787 8794 8788 8799 8806
subst 8787 8788 7336 8793 8807
* 446 7826
* 590 8289
= 8810 6191
refl 8809
law 8812
subst 8811 7826 7339 8292 8813
* 7357 1
* 590 6181
= 8815 8816
spec 7842 590 7843
spec 8817 127 8818
subst 8784 8809 8785 8814 8819
subst 8784 8785 7336 8808 8820
refl 8780
law 8822
subst 8783 8779 7336 8821 8823
* 8624 1
* 17 8815
= 8825 8826
spec 7860 7325 7861
spec 8827 127 8828
subst 8778 8780 7337 8824 8829
refl 8774
law 8831
subst 8777 8773 7337 8830 8832
* 8625 1
* 5 8825
= 8834 8835
spec 85 8617 7891
spec 8836 127 8837
subst 8772 8774 7338 8833 8838
refl 8769
law 8840
subst 8771 8763 7338 8839 8841
+ 1 8766
= 8767 8843
= 8765 1
* 8617 112
* 1 8846
* 8624 127
* 5 8848
= 8849 59
= 8848 1
* 7325 112
* 5 8852
* 7357 127
* 17 8854
= 8855 70
= 8854 1
* 446 6172
* 590 8056
= 8859 6191
refl 8858
law 8861
subst 8860 6172 6177 8059 8862
spec 8817 112 8818
subst 8857 8858 7806 8863 8864
subst 8857 7806 7326 7848 8865
refl 8853
law 8867
subst 8856 8852 7326 8866 8868
spec 8827 112 8828
subst 8851 8853 7327 8869 8870
refl 8847
law 8872
subst 8850 8846 7327 8871 8873
spec 8836 112 8837
subst 8845 8847 7328 8874 8875
refl 8764
law 8877
subst 8844 8762 7328 8876 8878
subst 8768 8769 8682 8842 8879
* 8625 128
+ 8765 8834
= 8881 8882
* 112 7567
* 17 8884
* 8885 8
* 8885 5
* 8885 1
+ 8887 8888
= 8886 8889
all 8890
spec 74 8618 2312
spec 8891 112 8892
spec 8883 127 8893
subst 8761 8764 8682 8880 8894
refl 8703
law 8896
subst 8760 8701 8682 8895 8897
subst 8707 8708 8683 8758 8898
* 8626 1
+ 8834 8072
= 8900 8901
+ 8885 5
* 8903 1
+ 8888 59
= 8904 8905
all 8906
spec 80 8618 2312
spec 8907 8029 8908
spec 8902 8622 8909
subst 8681 8703 8683 8899 8910
subst 8681 8683 7461 8700 8911
refl 8678
law 8913
subst 8680 8672 7461 8912 8914
+ 1 8675
= 8676 8916
= 8674 1
* 8468 112
+ 8919 8476
* 8471 127
+ 8921 8479
= 8922 1
+ 7324 8476
+ 7370 8479
= 8925 7404
refl 8924
law 8927
subst 8926 8476 7335 8510 8928
= 8922 8514
= 8921 1
* 1 7932
* 6137 127
* 5 8933
= 8934 59
= 8933 1
subst 8936 7926 7323 7931 7933
refl 8932
law 8938
subst 8935 7932 7323 8937 8939
spec 8507 112 8508
subst 8931 8932 7324 8940 8941
refl 8920
law 8943
subst 8930 8919 7324 8942 8944
subst 8923 8924 8653 8929 8945
* 8471 128
+ 8921 8505
= 8947 8948
* 17 6257
* 8950 8
* 8950 5
* 8950 1
+ 8952 8953
= 8951 8954
all 8955
spec 74 8468 2312
spec 8956 112 8957
spec 8949 127 8958
subst 8918 8920 8653 8946 8959
refl 8673
law 8961
subst 8917 8671 8653 8960 8962
subst 8677 8678 8654 8915 8963
* 8627 1
+ 8505 8900
= 8965 8966
+ 8950 5
* 8968 1
+ 8953 59
= 8969 8970
all 8971
spec 80 8468 2312
spec 8972 8619 8973
spec 8967 8622 8974
subst 8652 8673 8654 8964 8975
subst 8652 8654 7384 8670 8976
refl 8649
law 8978
subst 8651 8643 7384 8977 8979
+ 1 8646
= 8647 8981
= 8645 1
+ 8038 8475
+ 8041 8478
= 8985 1
+ 7321 8475
+ 7368 8478
= 8988 7397
refl 8987
law 8990
subst 8989 8475 7332 8516 8991
+ 1 8478
= 8985 8993
refl 8984
law 8995
subst 8994 8038 7321 8087 8996
subst 8986 8987 8632 8992 8997
* 8032 128
+ 8041 8083
= 8999 9000
* 8095 8
* 8095 5
+ 9003 8098
= 9002 9004
all 9005
spec 74 64 2312
spec 9006 112 9007
spec 9001 127 9008
subst 8983 8984 8632 8998 9009
refl 8644
law 9011
subst 8982 8642 8632 9010 9012
subst 8648 8649 8633 8980 9013
* 8628 1
+ 8083 8965
= 9015 9016
spec 8101 8620 8102
spec 9017 8622 9018
subst 8631 8644 8633 9014 9019
subst 8631 8633 7348 8641 9020
* 8621 1436
* 8628 1750
= 9023 9015
+ 1 446
= 3269 9025
spec 15 127 2312
spec 9026 112 9027
refl 9022
law 9029
subst 9024 1436 8622 9028 9030
* 1 1750
= 6104 9032
= 6103 1
* 8108 8529
* 8110 8108
= 9036 1
+ 8469 8619
+ 8472 1
+ 8471 1
+ 8032 9040
= 9039 9041
+ 8096 1
+ 8095 8
= 9043 9044
all 9045
spec 23 64 2312
spec 9046 8468 9047
spec 9042 8619 9048
* 7887 8529
+ 8530 9050
* 8033 8108
+ 8531 9052
= 9053 1
+ 8469 9050
+ 8472 9052
= 9056 9039
= 9052 1
+ 8029 8618
+ 8034 1
+ 1 8034
= 9060 9061
spec 15 8029 2312
spec 9062 8618 9063
* 7887 7885
+ 7888 9065
* 8033 7887
+ 8114 9067
= 9068 1
+ 8029 9065
+ 8034 9067
= 9071 9060
= 9067 1
* 5 8319
* 5 7357
* 17 9075
= 9076 1
* 64 7325
spec 8085 7325 8086
* 59 7325
* 69 7357
* 1 7357
= 9081 9082
refl 9080
law 9084
subst 9083 59 64 8133 9085
= 1 9081
spec 84 7325 8138
subst 9087 9080 9074 9088 9085
subst 9077 9080 9078 9086 9089
subst 9077 9078 8618 9079 9090
* 590 7885
* 5 9092
* 597 7887
* 17 9094
= 9095 70
= 9094 1
* 1 8271
* 5 8273
= 9099 59
refl 9098
law 9101
subst 9100 8271 7325 8276 9102
* 6192 446
spec 8340 446 8341
* 6191 446
* 7838 590
= 9107 6192
refl 9106
law 9109
subst 9108 6191 6192 8145 9110
= 1 9107
spec 7841 446 8351
subst 9112 9106 9092 9113 9110
subst 9097 9106 9104 9111 9114
subst 9097 9104 9098 9105 9115
subst 9097 9098 8319 9103 9116
refl 9093
law 9118
subst 9096 9092 8319 9117 9119
spec 8065 7885 8066
subst 9073 9093 9074 9120 9121
subst 9073 9074 8618 9091 9122
refl 9070
law 9124
subst 9072 9065 8618 9123 9125
+ 1 9067
= 9068 9127
refl 9066
law 9129
subst 9128 7888 8029 8151 9130
subst 9069 9070 9059 9126 9131
* 8033 8
+ 8114 8063
= 9133 9134
* 8744 8
* 8744 5
* 8744 1
+ 9137 9138
= 9136 9139
all 9140
spec 74 7887 2312
spec 9141 1 9142
spec 9135 7885 9143
subst 9058 9066 9059 9132 9144
subst 9058 9059 8619 9064 9145
refl 9055
law 9147
subst 9057 9050 8619 9146 9148
+ 1 9052
= 9053 9150
refl 9051
law 9152
subst 9151 8530 8469 8570 9153
subst 9054 9055 9038 9149 9154
spec 8163 8529 8169
subst 9037 9051 9038 9155 9156
subst 9037 9038 8621 9049 9157
* 8108 4901
* 8110 1120
= 9160 8161
refl 9159
law 9162
subst 9161 4901 8529 8594 9163
* 1 1120
= 6103 9165
refl 4902
law 9167
subst 9166 1120 8108 8201 9168
subst 9034 9159 9035 9164 9169
subst 9034 9035 8621 9158 9170
refl 4903
law 9172
subst 9033 4902 8621 9171 9173
subst 6105 9022 8623 9031 9174
subst 6105 8623 7348 9021 9175
subst 6105 7348 6112 8616 9176
subst 6105 6112 4904 7319 9177
mp 4905 6102 9178
mp 4900 2312 9179
intro 9180
gen 9181
mp 4808 4809 9182
intro 9183
dne 9184
mp 4868 2312 9185
intro 9186
gen 9187
mp 4808 4809 9188
intro 9189
dne 9190
mp 4834 2312 9191
intro 9192
gen 9193
mp 4808 4809 9194
intro 9195
dne 9196
intro 9197
intro 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
gen 9204
mp 1788 4782 9205
intro 9206
spec 181 590 2312
= 3639 5
imp 9209 89
all 9210
imp 9211 89
= 3026 5
imp 9213 89
all 9214
imp 9215 89
imp 9212 9216
imp 3637 9217
= 3830 17
imp 9219 89
all 9220
imp 9221 89
= 3830 5
imp 9223 89
all 9224
imp 9225 89
imp 108 9226
imp 9222 9227
all 9228
spec 125 848 2312
spec 9229 446 9230
spec 9218 590 9231
mp 1027 9232 2312
spec 1032 112 2312
mp 1178 9234 2312
intro 9235
mp 1034 9233 9236
mp 4713 9208 9237
intro 9238
dne 9239
intro 9240
mp 1029 2312 9241
+ 765 590
= 9243 798
imp 6070 3302
imp 9245 89
imp 9246 89
imp 3299 9247
imp 9248 89
imp 9249 89
imp 2952 9250
imp 9251 89
imp 9252 89
imp 9244 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9261 89
all 9262
imp 9263 89
spec 1170 112 2312
+ 597 446
= 9266 765
= 1023 1563
imp 9268 89
all 9269
imp 9270 89
+ 1568 597
= 17 9272
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9271 9277
imp 9278 89
imp 9279 89
imp 1560 9280
imp 9281 89
imp 9282 89
imp 258 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 6636 89
imp 4806 9292
imp 9293 89
imp 9294 89
imp 1612 9295
imp 9296 89
imp 9297 89
imp 9291 9298
imp 9299 89
imp 9300 89
imp 9267 9301
imp 9302 89
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
spec 9262 17 2312
+ 590 127
= 9311 597
= 2918 1323
imp 9313 89
all 9314
imp 9315 89
+ 1328 590
= 17 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 89
imp 9316 9322
imp 9323 89
imp 9324 89
imp 1320 9325
imp 9326 89
imp 9327 89
imp 258 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 6503 89
imp 2879 9337
imp 9338 89
imp 9339 89
imp 1214 9340
imp 9341 89
imp 9342 89
imp 9336 9343
imp 9344 89
imp 9345 89
imp 9312 9346
imp 9347 89
imp 9348 89
all 9349
imp 9350 89
spec 9307 5 2312
spec 9349 1 2312
mp 1178 2312 2312
mp 1214 2312 2312
mp 1249 2312 2312
mp 1146 2312 2312
mp 1251 9357 2312
intro 9358
mp 1271 9356 9359
intro 9360
mp 1274 9355 9361
intro 9362
mp 1277 9354 9363
intro 9364
mp 1280 9353 9365
intro 9366
mp 9351 9352 9367
intro 9368
mp 9309 9310 9369
intro 9370
mp 9264 9265 9371
intro 9372
intro 9373
mp 1173 9242 9374
intro 9375
intro 9376
intro 9377
intro 9378
intro 9379
intro 9380
gen 9381
gen 9382
gen 9383
gen 9384
gen 9385
gen 9386
gen 9387
mp 1540 9207 9388
intro 9389
refl 0
law 9391
intro 9392
mp 1435 2312 9393
spec 181 5 2312
= 740 5
imp 9396 89
all 9397
imp 9398 89
imp 108 9399
imp 1267 9400
= 637 17
imp 9402 89
all 9403
imp 9404 89
imp 108 3145
imp 9405 9406
all 9407
spec 125 6 2312
spec 9408 1 9409
spec 9401 5 9410
mp 186 9411 2312
mp 204 9412 2312
mp 4535 9395 9413
intro 9414
dne 9415
intro 9416
mp 1522 9394 9417
intro 9418
intro 9419
gen 9420
gen 9421
mp 1528 9390 9422
intro 9423
= 127 112
imp 1146 89
all 9426
spec 892 17 2312
= 446 127
= 69 193
imp 9430 89
all 9431
= 59 0
imp 9433 89
spec 198 59 2312
= 0 59
= 0 1
imp 9437 89
imp 326 9438
spec 189 0 2312
spec 9439 59 9440
= 313 148
imp 9442 89
all 9443
imp 9444 89
imp 326 9445
imp 571 9446
spec 333 5 2312
spec 9447 1 9448
imp 6014 326
spec 991 590 2312
spec 9450 5 9451
mp 1372 9452 2312
mp 322 9449 9453
imp 2879 326
spec 991 112 2312
spec 9455 1 9456
mp 1146 9457 2312
mp 326 9454 9458
mp 330 9441 9459
= 1 69
refl 59
law 9462
subst 9461 59 0 2312 9463
mp 9436 9460 9464
intro 9465
mp 9434 9435 9466
= 590 446
* 590 193
* 446 193
= 9469 9470
* 597 193
= 9472 9469
= 597 590
imp 9473 9474
* 765 193
= 9476 221
= 765 5
imp 9477 9478
all 9479
spec 229 590 2312
spec 9480 446 9481
spec 9475 1 9482
= 6181 6191
* 597 430
= 9485 1
* 446 69
* 430 597
= 9488 1
= 127 1
* 69 446
* 430 590
= 9492 1
* 590 430
= 1 9494
= 9494 1
* 446 8032
* 590 8095
= 9498 1
* 5 6169
* 17 6172
= 9501 70
refl 9500
law 9503
subst 9502 6169 6136 6195 9504
* 7852 17
spec 7856 17 7862
* 7816 17
* 6170 112
= 9509 6247
refl 9508
law 9511
subst 9510 7816 7852 7868 9512
= 1 9509
spec 7875 17 7876
subst 9514 9508 9497 9515 9512
subst 9499 9508 9506 9513 9516
subst 9499 9506 9500 9507 9517
subst 9499 9500 7354 9505 9518
= 9494 6191
= 335 6247
spec 66 17 2312
spec 9521 5 9522
refl 9487
law 9524
subst 9520 69 8032 9523 9525
subst 9496 9497 7354 9519 9526
subst 9495 9487 7354 9527 9525
* 17 335
= 8098 9529
spec 7860 17 7861
spec 9530 446 9531
= 9492 6192
refl 9491
law 9534
subst 9533 69 8032 9523 9535
subst 9493 8478 7354 9532 9536
subst 9493 7354 9487 9528 9537
= 1 9492
= 3437 765
+ 765 446
= 9541 798
* 335 590
= 9543 127
imp 4806 9544
imp 6501 9545
imp 6635 9546
imp 9542 9547
imp 6609 9548
+ 798 590
= 9550 1036
= 3026 1050
imp 9552 89
all 9553
imp 9554 89
+ 1055 765
= 17 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
imp 9555 9561
imp 9562 89
imp 9563 89
imp 1045 9564
imp 9565 89
imp 9566 89
imp 258 9567
imp 9568 89
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
all 9573
imp 9574 89
= 3300 446
imp 6070 9576
imp 1112 9577
imp 9575 9578
imp 9551 9579
imp 6743 9580
all 9581
+ 1036 597
= 9583 1179
imp 6014 1148
imp 3669 9585
imp 3072 9586
imp 9584 9587
imp 6853 9588
all 9589
all 9590
= 798 0
imp 6866 9592
* 59 1047
= 9594 17
imp 9595 89
imp 1146 9596
imp 9597 89
imp 9598 89
imp 6932 9599
imp 9600 89
imp 9601 89
imp 6908 9602
imp 9603 89
imp 9604 89
imp 6874 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
all 9614
imp 9615 89
imp 9616 89
all 9617
imp 9618 89
imp 6872 9619
imp 9620 89
imp 9593 9621
imp 9622 89
imp 1146 6447
imp 6445 9624
imp 3875 9625
imp 6421 9626
imp 9623 9627
all 9628
all 9629
all 9630
= 6965 1047
imp 9632 89
all 9633
imp 9634 89
imp 9635 1028
+ 1047 1
= 9637 1076
imp 9638 89
all 9639
imp 9640 89
+ 3037 112
= 9642 3841
= 637 6883
imp 9644 89
all 9645
imp 9646 89
+ 6888 127
= 17 9648
imp 9649 89
all 9650
imp 9651 89
imp 9652 89
imp 9647 9653
imp 9654 89
imp 9655 89
imp 6881 9656
imp 9657 89
imp 9658 89
imp 258 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
imp 9664 89
all 9665
imp 9666 89
imp 9667 1152
imp 9668 89
imp 9669 89
imp 7009 9670
imp 9671 89
imp 9672 89
imp 9643 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
all 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9641 9687
imp 9688 89
imp 9636 9689
imp 9690 89
imp 6579 1252
imp 6555 9692
imp 6521 9693
imp 9691 9694
all 9695
all 9696
all 9697
all 9698
+ 3568 1
= 9700 590
imp 9701 89
all 9702
imp 9703 89
imp 9704 1028
= 1030 1038
imp 9706 89
all 9707
imp 9708 89
= 1035 5184
v n23
= 169 9711
imp 9712 89
all 9713
imp 9714 89
imp 9715 297
all 9716
all 9717
* 5549 5
s 9719
= 1046 9720
imp 9721 89
all 9722
imp 9723 89
* 1 9720
+ 9725 446
= 17 9726
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
imp 9724 9731
imp 9732 89
imp 9733 89
imp 9718 9734
imp 9735 89
imp 9736 89
imp 258 9737
imp 9738 89
imp 9739 89
all 9740
imp 9741 89
imp 9742 89
all 9743
imp 9744 89
imp 9745 1155
imp 9746 89
imp 9747 89
imp 9710 9748
imp 9749 89
imp 9750 89
all 9751
imp 9752 89
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
all 9757
imp 9758 89
imp 9759 89
all 9760
imp 9761 89
imp 9709 9762
imp 9763 89
imp 9705 9764
imp 9765 89
= 1177 1076
imp 6689 1253
imp 9767 9768
imp 9766 9769
all 9770
all 9771
all 9772
all 9773
all 9774
spec 1262 765 2312
spec 9775 597 9776
spec 9699 446 9777
spec 9631 127 9778
spec 9591 112 9779
spec 9582 17 9780
spec 9549 5 9781
mp 6475 9782 2312
mp 9540 9783 2312
mp 6501 9784 2312
mp 1348 9785 2312
mp 1495 9786 2312
subst 9539 9491 112 9787 9535
subst 9490 9491 9487 9538 9788
imp 6413 6513
imp 6445 6585
imp 9791 89
imp 9792 89
imp 3875 9793
imp 9794 89
imp 9795 89
imp 6421 9796
imp 9797 89
imp 9798 89
all 9799
imp 9800 89
imp 9801 89
all 9802
imp 9803 89
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
all 9808
imp 9809 89
imp 6419 9810
imp 9811 89
imp 9790 9812
imp 9813 89
imp 6512 6647
imp 6579 6719
imp 9816 89
imp 9817 89
imp 6555 9818
imp 9819 89
imp 9820 89
imp 6521 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
all 9833
imp 9834 89
imp 6519 9835
imp 9836 89
imp 9815 9837
imp 9838 89
* 335 597
= 9840 127
imp 4806 9841
imp 6501 9842
imp 6635 9843
imp 9542 9844
imp 9839 9845
imp 6646 6757
imp 6713 6829
imp 9848 89
imp 9849 89
imp 6689 9850
imp 9851 89
imp 9852 89
imp 6655 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
all 9862
imp 9863 89
imp 9864 89
all 9865
imp 9866 89
imp 6653 9867
imp 9868 89
imp 9847 9869
imp 9870 89
= 1147 446
imp 6070 9872
imp 1112 9873
imp 9575 9874
imp 9551 9875
imp 9871 9876
all 9877
imp 6756 9592
imp 6823 9599
imp 9880 89
imp 9881 89
imp 6799 9882
imp 9883 89
imp 9884 89
imp 6765 9885
imp 9886 89
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
all 9891
imp 9892 89
imp 9893 89
all 9894
imp 9895 89
imp 9896 89
all 9897
imp 9898 89
imp 6763 9899
imp 9900 89
imp 9879 9901
imp 9902 89
imp 6014 6447
imp 3669 9904
imp 3072 9905
imp 9584 9906
imp 9903 9907
all 9908
all 9909
= 1036 0
imp 6866 9911
* 59 1076
= 9913 17
imp 9914 89
imp 1146 9915
imp 9916 89
imp 9917 89
imp 6932 9918
imp 9919 89
imp 9920 89
imp 6908 9921
imp 9922 89
imp 9923 89
imp 6874 9924
imp 9925 89
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
all 9930
imp 9931 89
imp 9932 89
all 9933
imp 9934 89
imp 9935 89
all 9936
imp 9937 89
imp 6872 9938
imp 9939 89
imp 9912 9940
imp 9941 89
imp 1146 6581
imp 6445 9943
imp 3875 9944
imp 6421 9945
imp 9942 9946
all 9947
all 9948
all 9949
spec 9699 590 9777
spec 9950 127 9951
spec 9910 112 9952
spec 9878 17 9953
spec 9846 5 9954
mp 9814 9955 2312
mp 9540 9956 2312
mp 6501 9957 2312
mp 1348 9958 2312
mp 1495 9959 2312
subst 9489 112 9487 9789 9960
= 1 9488
* 8032 590
spec 9530 590 9531
= 9488 6182
refl 8544
law 9966
subst 9965 69 8032 9523 9967
subst 9489 9963 8471 9964 9968
subst 9962 8544 8471 9969 9967
* 590 8032
* 597 8095
= 9972 1
* 5 6170
* 17 6173
= 9975 70
refl 9974
law 9977
subst 9976 6170 6137 6185 9978
* 7887 17
spec 8065 17 8066
* 7896 17
* 8178 112
= 9983 6247
refl 9982
law 9985
subst 9984 7896 7887 8184 9986
= 1 9983
spec 8327 17 8328
subst 9988 9982 9971 9989 9986
subst 9973 9982 9980 9987 9990
subst 9973 9980 9974 9981 9991
subst 9973 9974 8471 9979 9992
= 9485 6181
* 590 69
refl 9995
law 9996
subst 9994 69 8032 9523 9997
subst 9486 9971 8471 9993 9998
subst 9486 8471 8544 9970 9999
subst 9486 8544 9487 9961 10000
subst 9484 69 193 2312 10001
mp 9471 9483 10002
mp 9468 2312 10003
intro 10004
gen 10005
mp 9432 9467 10006
intro 10007
dne 10008
mp 9429 2312 10009
intro 10010
gen 10011
mp 9427 9428 10012
intro 10013
dne 10014
mp 9425 2312 10015
intro 10016
gen 10017
mp 4808 4809 10018
intro 10019
dne 10020
mp 3136 2312 10021
intro 10022
gen 10023
mp 4808 4809 10024
intro 10025
dne 10026
mp 37 2312 10027
intro 10028
gen 10029
mp 1310 3162 10030
intro 10031
dne 10032
mp 104 2312 10033
intro 10034
spec 4441 1 4442
mp 1305 10036 2312
mp 1427 10037 2312
subst 4315 1 0 10038 4368
subst 4155 0 1 10039 4445
mp 104 2312 10040
intro 10041
mp 3135 10035 10042
intro 10043
dne 10044
intro 10045
intro 10046
gen 10047
gen 10048
gen 10049
gen 10050
mp 1433 9424 10051
intro 10052
mp 1268 2312 2312
intro 10054
intro 10055
mp 1295 2312 10056
intro 10057
dne 10058
mp 1267 10059 2312
intro 10060
intro 10061
gen 10062
gen 10063
gen 10064
mp 1301 10053 10065
intro 10066
mp 1173 2312 2312
intro 10068
intro 10069
mp 1175 2312 10070
intro 10071
dne 10072
mp 1034 10073 9236
= 9491 112
= 9492 127
* 127 112
* 10077 597
= 10078 446
* 8492 765
= 10080 590
* 8271 798
= 10082 1
= 1 597
= 3830 1050
imp 10085 89
all 10086
imp 10087 89
+ 1055 798
= 17 10089
imp 10090 89
all 10091
imp 10092 89
imp 10093 89
imp 10088 10094
imp 10095 89
imp 10096 89
imp 1045 10097
imp 10098 89
imp 10099 89
imp 258 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
all 10106
imp 10107 89
= 5315 3047
imp 10109 89
all 10110
imp 10111 89
+ 3052 1036
= 17 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
imp 10120 89
imp 3044 10121
imp 10122 89
imp 10123 89
imp 258 10124
imp 10125 89
imp 10126 89
all 10127
imp 10128 89
imp 10129 89
all 10130
imp 10131 89
= 740 3047
imp 10133 89
all 10134
imp 10135 89
+ 3052 112
= 17 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10136 10142
imp 10143 89
imp 10144 89
imp 3044 10145
imp 10146 89
imp 10147 89
imp 258 10148
imp 10149 89
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
all 10154
imp 10155 89
= 597 1
imp 10156 10157
imp 10132 10158
= 740 3850
imp 10160 89
all 10161
imp 10162 89
+ 3855 112
= 17 10164
imp 10165 89
all 10166
imp 10167 89
imp 10168 89
imp 10163 10169
imp 10170 89
imp 10171 89
imp 3848 10172
imp 10173 89
imp 10174 89
imp 258 10175
imp 10176 89
imp 10177 89
all 10178
imp 10179 89
imp 10180 89
all 10181
imp 10182 89
imp 10183 104
imp 6579 10184
all 10185
spec 1020 1036 2312
spec 10186 590 10187
spec 10159 17 10188
mp 10108 10189 2312
mp 1075 10190 2312
refl 590
law 10192
subst 10084 590 17 10191 10193
* 7885 798
= 10195 112
= 1 590
= 3026 1087
imp 10198 89
all 10199
imp 10200 89
+ 1092 765
= 17 10202
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
imp 10201 10207
imp 10208 89
imp 10209 89
imp 1083 10210
imp 10211 89
imp 10212 89
imp 258 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 10218 89
all 10219
imp 10220 89
= 740 1050
imp 10222 89
all 10223
imp 10224 89
+ 1055 112
= 17 10226
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
imp 10225 10231
imp 10232 89
imp 10233 89
imp 1045 10234
imp 10235 89
imp 10236 89
imp 258 10237
imp 10238 89
imp 10239 89
all 10240
imp 10241 89
imp 10242 89
all 10243
imp 10244 89
= 590 1
imp 10245 10246
imp 10108 10247
imp 10156 104
imp 6445 10249
all 10250
spec 1020 798 2312
spec 10251 446 10252
spec 10248 5 10253
mp 10221 10254 2312
mp 1112 10255 2312
refl 446
law 10257
subst 10197 446 5 10256 10258
* 70 798
= 10260 112
= 1 446
= 1023 1323
imp 10263 89
all 10264
imp 10265 89
+ 1328 597
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10274 89
imp 1320 10275
imp 10276 89
imp 10277 89
imp 258 10278
imp 10279 89
imp 10280 89
all 10281
imp 10282 89
imp 10283 89
all 10284
imp 10285 89
= 3026 1563
imp 10287 89
all 10288
imp 10289 89
+ 1568 765
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 1560 10299
imp 10300 89
imp 10301 89
imp 258 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
= 446 1
imp 5958 10311
imp 10310 10312
= 740 1087
imp 10314 89
all 10315
imp 10316 89
+ 1092 112
= 17 10318
imp 10319 89
all 10320
imp 10321 89
imp 10322 89
imp 10317 10323
imp 10324 89
imp 10325 89
imp 1083 10326
imp 10327 89
imp 10328 89
imp 258 10329
imp 10330 89
imp 10331 89
all 10332
imp 10333 89
imp 10334 89
all 10335
imp 10336 89
imp 10337 104
imp 1112 10338
all 10339
spec 1020 597 2312
spec 10340 127 10341
spec 10313 1 10342
mp 10286 10343 2312
imp 589 297
all 10345
all 10346
* 380 5
s 10348
= 637 10349
imp 10350 89
all 10351
imp 10352 89
* 1 10349
+ 10354 127
= 17 10355
imp 10356 89
all 10357
imp 10358 89
imp 10359 89
imp 10353 10360
imp 10361 89
imp 10362 89
imp 10347 10363
imp 10364 89
imp 10365 89
imp 258 10366
imp 10367 89
imp 10368 89
all 10369
imp 10370 89
imp 10371 89
all 10372
imp 10373 89
+ 798 597
= 1035 10375
+ 1 127
+ 1 765
= 10377 10378
= 127 765
imp 10379 10380
= 9025 13
= 446 5
imp 10382 10383
all 10384
spec 46 112 2312
spec 10385 597 10386
spec 10381 798 10387
+ 1036 127
= 10389 1
+ 1036 765
= 1 10391
refl 10375
law 10393
subst 10392 10375 1036 2312 10394
subst 10390 1036 10375 10395 2312
mp 10376 10388 10396
subst 10374 112 597 10397 2312
mp 6014 10344 10398
refl 127
law 10400
subst 10262 127 1 10399 10401
subst 10261 1 127 10402 2312
subst 10196 5 446 10259 10403
subst 10083 17 590 10194 10404
intro 10405
mp 1148 2312 2312
intro 10407
intro 10408
mp 1150 2312 10409
intro 10410
dne 10411
mp 1148 10406 10412
intro 10413
intro 9357
intro 10415
mp 1150 2312 10416
intro 10417
dne 10418
mp 1146 10414 10419
intro 10420
mp 1151 2312 2312
intro 10422
intro 10423
mp 1153 2312 10424
intro 10425
dne 10426
mp 1151 10421 10427
intro 10428
mp 1112 2312 2312
intro 10430
intro 10431
mp 1153 2312 10432
intro 10433
dne 10434
mp 1112 10429 10435
intro 10436
mp 1154 2312 2312
intro 10438
intro 10439
mp 1156 2312 10440
intro 10441
dne 10442
mp 1154 10437 10443
intro 10444
mp 1075 2312 2312
intro 10446
intro 10447
mp 1156 2312 10448
intro 10449
dne 10450
mp 1075 10445 10451
intro 10452
mp 1157 2312 2312
intro 10454
intro 10455
mp 1159 2312 10456
intro 10457
dne 10458
mp 1157 10453 10459
intro 10460
mp 1037 2312 2312
intro 10462
intro 10463
mp 1159 2312 10464
intro 10465
dne 10466
mp 1037 10461 10467
intro 10468
mp 1160 10469 2312
mp 10081 2312 10470
intro 10471
gen 10472
mp 1162 2312 10473
intro 10474
dne 10475
mp 10079 2312 10476
intro 10477
gen 10478
mp 1165 2312 10479
intro 10480
dne 10481
mp 10076 2312 10482
intro 10483
gen 10484
mp 1168 2312 10485
intro 10486
dne 10487
mp 10075 2312 10488
intro 10489
gen 10490
mp 1171 10074 10491
intro 10492
dne 10493
intro 10494
intro 10495
intro 10496
intro 10497
intro 10498
gen 10499
gen 10500
gen 10501
gen 10502
gen 10503
gen 10504
gen 10505
mp 1263 10067 10506
intro 10507
= 169 1022
imp 10509 89
all 10510
imp 10511 89
imp 10512 297
all 10513
all 10514
* 1707 5
s 10516
= 637 10517
imp 10518 89
all 10519
imp 10520 89
* 1 10517
+ 10522 127
= 17 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10521 10528
imp 10529 89
imp 10530 89
imp 10515 10531
imp 10532 89
imp 10533 89
imp 258 10534
imp 10535 89
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
= 740 10517
imp 10543 89
all 10544
imp 10545 89
+ 10522 112
= 17 10547
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
imp 10546 10552
imp 10553 89
imp 10554 89
imp 10515 10555
imp 10556 89
imp 10557 89
imp 258 10558
imp 10559 89
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
all 10564
imp 10565 89
imp 10566 104
imp 10542 10567
all 10568
all 10569
imp 1020 10570
all 10571
imp 917 104
imp 2012 10573
all 10574
all 10575
ind 1020
spec 919 1 2312
mp 917 10578 2312
subst 4315 1 51 10579 4368
spec 919 5 2312
mp 2012 10581 2312
subst 4155 51 1 10580 10582
intro 10583
intro 10584
gen 10585
gen 10586
mp 10576 10577 10587
= 17 385
imp 10589 89
imp 1146 10590
imp 10591 89
imp 10592 89
all 10593
= 169 1222
imp 10595 89
all 10596
imp 10597 89
imp 10598 297
all 10599
all 10600
* 3389 5
s 10602
= 740 10603
imp 10604 89
all 10605
imp 10606 89
* 1 10603
+ 10608 112
= 17 10609
imp 10610 89
all 10611
imp 10612 89
imp 10613 89
imp 10607 10614
imp 10615 89
imp 10616 89
imp 10601 10617
imp 10618 89
imp 10619 89
imp 258 10620
imp 10621 89
imp 10622 89
all 10623
imp 10624 89
imp 10625 89
all 10626
imp 10627 89
= 5 646
imp 10629 89
imp 2879 10630
imp 10631 89
imp 10632 89
all 10633
imp 10634 89
imp 10628 10635
spec 988 17 2312
spec 10636 5 10637
mp 10542 10638 2312
= 17 646
imp 10640 89
imp 2879 10641
imp 10642 89
imp 10643 89
all 10644
= 637 10603
imp 10646 89
all 10647
imp 10648 89
+ 10608 127
= 17 10650
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
imp 10649 10655
imp 10656 89
imp 10657 89
imp 10601 10658
imp 10659 89
imp 10660 89
imp 258 10661
imp 10662 89
imp 10663 89
all 10664
imp 10665 89
imp 10666 89
all 10667
imp 10668 89
= 740 2342
imp 10670 89
all 10671
imp 10672 89
+ 2347 112
= 17 10674
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 10673 10679
imp 10680 89
imp 10681 89
imp 2339 10682
imp 10683 89
imp 10684 89
imp 258 10685
imp 10686 89
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
all 10691
imp 10692 89
= 5 4901
imp 10694 89
imp 4806 10695
imp 10696 89
imp 10697 89
all 10698
imp 10699 89
imp 10693 10700
spec 988 112 2312
spec 10701 5 10702
mp 10669 10703 2312
= 6122 1
mp 10640 2312 2312
intro 10706
intro 10707
mp 10642 2312 10708
intro 10709
dne 10710
subst 3164 17 646 10711 3166
= 6122 4901
imp 4806 4155
imp 1461 10714
imp 6070 104
imp 1372 10716
all 10717
spec 10718 5 2312
spec 10715 1 10719
= 112 643
imp 10721 89
imp 1495 10722
mp 1495 2312 2312
intro 10724
intro 10725
mp 10723 2312 10726
intro 10727
dne 10728
mp 1495 10720 10729
mp 2879 2312 2312
intro 10731
intro 10732
mp 10642 2312 10733
intro 10734
dne 10735
mp 2879 10730 10736
refl 643
law 10738
subst 10713 5 1 10737 10739
subst 10705 646 17 10712 10740
mp 10721 2312 2312
intro 10742
intro 10743
mp 10723 2312 10744
intro 10745
dne 10746
subst 9490 643 17 10741 10747
mp 3136 2312 10748
intro 10749
gen 10750
mp 10645 10704 10751
intro 10752
dne 10753
mp 37 2312 10754
intro 10755
gen 10756
mp 10594 10639 10757
intro 10758
dne 10759
intro 10760
intro 10761
gen 10762
gen 10763
intro 10764
gen 10765
mp 10572 10588 10766
mp 1021 10508 10767
intro 10768
imp 944 326
all 10770
imp 991 10771
all 10772
imp 917 326
all 10774
ind 991
spec 317 0 2312
subst 326 51 1 10580 10777
intro 10778
gen 10779
mp 10775 10776 10780
= 5 385
imp 10782 89
imp 1146 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10566 10788
spec 988 5 2312
spec 10789 1 10790
mp 944 10791 2312
subst 4042 5 979 2312 4313
= 313 636
imp 10794 89
all 10795
imp 10796 89
= 313 643
imp 10798 89
all 10799
imp 10800 89
imp 326 10801
imp 10797 10802
spec 333 168 2312
spec 10803 1 10804
spec 317 17 2312
mp 2691 10805 10806
imp 1146 326
spec 10808 1 2312
mp 978 10809 2312
mp 326 10807 10810
subst 326 979 5 10793 10811
intro 10812
mp 980 2312 2312
intro 10814
intro 10815
mp 982 2312 10816
intro 10817
dne 10818
mp 980 10813 10819
intro 10820
mp 978 2312 2312
intro 10822
intro 10823
mp 982 2312 10824
intro 10825
dne 10826
mp 978 10821 10827
intro 10828
mp 983 10829 2312
mp 322 2312 10830
intro 10831
gen 10832
mp 985 10792 10833
intro 10834
dne 10835
intro 10836
gen 10837
intro 10838
gen 10839
mp 10773 10781 10840
mp 992 10769 10841
intro 10842
imp 10594 89
= 112 646
imp 10845 89
imp 2879 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
s 6122
= 7 10852
imp 10853 89
all 10854
imp 10855 89
* 1 10852
+ 10857 5
= 112 10858
imp 10859 89
all 10860
imp 10861 89
imp 10862 89
imp 10856 10863
imp 10864 89
imp 10865 89
all 10866
= 446 270
imp 10868 89
all 10869
imp 10870 89
imp 10871 89
imp 268 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
all 10877
spec 417 5 2312
spec 10878 1 10879
spec 415 112 10880
= 127 4901
imp 10882 89
imp 4806 10883
imp 10884 89
imp 10885 89
all 10886
imp 10887 89
spec 10886 1 2312
= 127 251
imp 10890 89
all 10891
imp 10892 89
imp 10893 89
imp 249 10894
imp 10895 89
= 590 270
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
imp 268 10901
imp 10902 89
= 590 289
imp 10904 89
all 10905
imp 10906 89
imp 10907 89
imp 287 10908
imp 10909 89
imp 10903 10910
imp 1116 10911
all 10912
all 10913
= 169 1121
imp 10915 89
all 10916
imp 10917 89
+ 1126 17
= 127 10919
imp 10920 89
all 10921
imp 10922 89
imp 10923 89
imp 10918 10924
imp 10925 89
imp 10926 89
imp 10914 10927
imp 10928 89
imp 10929 89
imp 10896 10930
imp 10931 89
imp 10932 89
all 10933
imp 10934 89
spec 2877 17 2312
s 6149
= 243 10937
imp 10938 89
all 10939
imp 10940 89
* 1 10937
+ 10942 51
= 112 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10941 10948
imp 10949 89
* 281 127
s 10951
= 280 10952
imp 10953 89
all 10954
imp 10955 89
* 1 10952
+ 10957 278
= 446 10958
imp 10959 89
all 10960
imp 10961 89
imp 10962 89
imp 10956 10963
imp 10964 89
imp 822 10965
imp 948 10966
all 10967
all 10968
imp 10969 10866
imp 10970 89
imp 10971 89
imp 10950 10972
imp 10973 89
spec 10933 5 2312
mp 10950 2312 2312
= 740 1222
imp 10977 89
all 10978
imp 10979 89
= 7 462
imp 10981 89
all 10982
imp 10983 89
* 1 462
+ 10985 5
= 590 10986
imp 10987 89
all 10988
imp 10989 89
imp 10990 89
imp 10984 10991
imp 10992 89
+ 10349 1
* 2681 446
s 10995
= 10994 10996
imp 10997 89
all 10998
imp 10999 89
* 1 10996
+ 11001 10348
= 590 11002
imp 11003 89
all 11004
imp 11005 89
imp 11006 89
imp 11000 11007
imp 11008 89
imp 10993 11009
imp 10980 11010
* 281 590
s 11012
= 280 11013
imp 11014 89
all 11015
imp 11016 89
* 1 11013
+ 11018 278
= 597 11019
imp 11020 89
all 11021
imp 11022 89
imp 11023 89
imp 11017 11024
imp 11025 89
imp 606 11026
imp 2336 11027
all 11028
spec 11029 5 2312
spec 11011 1 11030
= 3639 1022
imp 11032 89
all 11033
imp 11034 89
= 740 765
imp 11036 89
all 11037
imp 11038 89
= 5884 5
imp 11040 89
all 11041
imp 11042 89
imp 11043 9399
imp 11039 11044
spec 9408 590 9409
spec 11045 848 11046
mp 948 11047 2312
spec 102 590 2312
mp 11035 11048 11049
mp 10512 11031 11050
mp 822 11051 2312
intro 11052
intro 11053
gen 11054
gen 11055
mp 10969 2312 11056
mp 10865 11057 2312
intro 11058
mp 10971 10976 11059
intro 11060
mp 10974 10975 11061
intro 11062
mp 10935 10936 11063
intro 11064
mp 2879 2312 11065
+ 953 1
* 1707 17
s 11068
= 11067 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 952
= 112 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
= 637 11069
imp 11083 89
all 11084
imp 11085 89
+ 11074 127
= 112 11087
imp 11088 89
all 11089
imp 11090 89
imp 11091 89
imp 11086 11092
imp 11093 89
* 3389 112
s 11095
= 1046 11096
imp 11097 89
all 11098
imp 11099 89
* 1 11096
+ 11101 446
= 127 11102
imp 11103 89
all 11104
imp 11105 89
imp 11106 89
imp 11100 11107
imp 11108 89
= 7 11096
imp 11110 89
all 11111
imp 11112 89
+ 11101 5
= 127 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
imp 11121 9490
imp 11109 11122
* 2340 127
s 11124
= 169 11125
imp 11126 89
all 11127
imp 11128 89
* 1 11125
+ 11130 17
= 446 11131
imp 11132 89
all 11133
imp 11134 89
imp 11135 89
imp 11129 11136
imp 11137 89
= 7 11125
imp 11139 89
all 11140
imp 11141 89
+ 11130 5
= 446 11143
imp 11144 89
all 11145
imp 11146 89
imp 11147 89
imp 11142 11148
imp 11149 89
imp 11150 104
imp 11138 11151
all 11152
= 169 462
imp 11154 89
all 11155
imp 11156 89
+ 10985 17
= 590 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 11157 11163
imp 11164 89
imp 10993 104
imp 11165 11166
all 11167
all 11168
= 597 540
imp 11170 89
all 11171
imp 11172 89
imp 11173 89
imp 538 11174
imp 11175 89
= 597 692
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 691 11181
imp 11182 89
imp 11183 104
imp 11176 11184
all 11185
all 11186
all 11187
spec 705 17 2312
spec 11188 5 11189
spec 11169 636 11190
spec 11153 112 11191
spec 11123 646 11192
mp 11094 11193 2312
= 1046 638
imp 11195 89
all 11196
imp 11197 89
= 2918 848
imp 11199 89
all 11200
imp 11201 89
s 6125
= 7 11203
imp 11204 89
all 11205
imp 11206 89
* 1 11203
+ 11208 5
= 127 11209
imp 11210 89
all 11211
imp 11212 89
imp 11213 89
imp 11207 11214
imp 11215 89
+ 1121 1
= 11217 11096
imp 11218 89
all 11219
imp 11220 89
+ 11101 1120
= 127 11222
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 11221 11227
imp 11228 89
imp 11216 11229
imp 11202 11230
imp 10512 10966
all 11232
spec 11233 127 2312
spec 11231 1 11234
spec 92 636 2312
mp 11198 11235 11236
mp 10865 11237 2312
mp 11082 11194 11238
mp 10845 11066 11239
intro 11240
mp 10848 10889 11241
intro 11242
mp 10888 2312 11243
intro 11244
gen 11245
mp 10867 10881 11246
intro 11247
dne 11248
intro 11249
mp 932 2312 2312
intro 11251
intro 11252
mp 934 2312 11253
intro 11254
dne 11255
mp 932 11250 11256
intro 11257
mp 855 2312 2312
intro 11259
intro 11260
mp 934 2312 11261
intro 11262
dne 11263
mp 855 11258 11264
intro 11265
mp 935 2312 2312
intro 11267
intro 11268
mp 937 2312 11269
intro 11270
dne 11271
mp 935 11266 11272
intro 11273
mp 258 2312 2312
intro 11275
intro 11276
mp 937 2312 11277
intro 11278
dne 11279
mp 258 11274 11280
intro 11281
mp 938 11282 2312
mp 10851 2312 11283
intro 11284
gen 11285
mp 940 2312 11286
intro 11287
dne 11288
mp 10844 2312 11289
intro 11290
gen 11291
mp 943 2312 11292
intro 11293
dne 11294
intro 11295
gen 11296
gen 11297
mp 989 10843 11298
intro 11299
= 5 51
= 17 51
= 637 10937
imp 11303 89
all 11304
imp 11305 89
+ 10942 127
= 112 11307
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
imp 11306 11312
imp 11313 89
= 7 10937
imp 11315 89
all 11316
imp 11317 89
+ 10942 5
= 112 11319
imp 11320 89
all 11321
imp 11322 89
imp 11323 89
imp 11318 11324
imp 11325 89
imp 11326 3140
imp 11314 11327
s 6152
= 169 11329
imp 11330 89
all 11331
imp 11332 89
* 1 11329
+ 11334 17
= 127 11335
imp 11336 89
all 11337
imp 11338 89
imp 11339 89
imp 11333 11340
imp 11341 89
= 7 11329
imp 11343 89
all 11344
imp 11345 89
+ 11334 5
= 127 11347
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
imp 11346 11352
imp 11353 89
imp 11354 104
imp 11342 11355
all 11356
= 590 540
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 538 11362
imp 11363 89
= 590 692
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 691 11369
imp 11370 89
imp 11371 104
imp 11364 11372
all 11373
all 11374
all 11375
spec 705 5 2312
spec 11376 1 11377
spec 703 0 11378
spec 11357 17 11379
spec 11328 51 11380
mp 905 11381 2312
mp 258 11382 2312
intro 11383
mp 905 2312 2312
intro 11385
intro 11386
mp 907 2312 11387
intro 11388
dne 11389
mp 905 11384 11390
intro 11391
mp 300 2312 2312
intro 11393
intro 11394
mp 907 2312 11395
intro 11396
dne 11397
mp 300 11392 11398
intro 11399
mp 908 2312 2312
intro 11401
intro 11402
mp 910 2312 11403
intro 11404
dne 11405
mp 908 11400 11406
intro 11407
mp 910 2312 11277
intro 11409
dne 11410
mp 258 11408 11411
intro 11412
mp 911 11413 2312
mp 11302 2312 11414
intro 11415
gen 11416
mp 913 2312 11417
intro 11418
dne 11419
mp 11301 2312 11420
intro 11421
gen 11422
mp 916 2312 11423
intro 11424
dne 11425
intro 11426
gen 11427
mp 920 11300 11428
intro 11429
imp 944 89
all 11431
imp 11432 89
imp 892 11433
all 11434
imp 917 89
all 11436
imp 11437 89
ind 892
spec 11436 51 2312
mp 312 11440 2312
intro 11441
mp 11438 11439 11442
imp 10566 89
all 11444
imp 11445 89
spec 11444 58 2312
* 638 112
s 11448
+ 11449 1
= 11450 10517
imp 11451 89
all 11452
imp 11453 89
+ 10522 11448
= 17 11455
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 11454 11460
imp 11461 89
imp 11462 89
imp 10515 11463
imp 11464 89
imp 11465 89
imp 258 11466
imp 11467 89
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 978 11474
spec 888 5 2312
spec 11475 1 11476
mp 847 11477 2312
mp 886 11447 11478
intro 11479
mp 11446 2312 11480
intro 11481
gen 11482
mp 891 2312 11483
intro 11484
dne 11485
intro 11486
gen 11487
mp 11435 11443 11488
mp 893 11430 11489
intro 11490
* 638 127
s 11492
+ 11493 1
= 11494 10517
imp 11495 89
all 11496
imp 11497 89
+ 10522 11492
= 17 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11498 11504
imp 11505 89
imp 11506 89
imp 10515 11507
imp 11508 89
imp 11509 89
imp 258 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
* 848 446
s 11519
+ 11520 1
= 11521 10603
imp 11522 89
all 11523
imp 11524 89
+ 10608 11519
= 17 11526
imp 11527 89
all 11528
imp 11529 89
imp 11530 89
imp 11525 11531
imp 11532 89
imp 11533 89
imp 10601 11534
imp 11535 89
imp 11536 89
imp 258 11537
imp 11538 89
imp 11539 89
all 11540
imp 11541 89
imp 11542 89
all 11543
imp 11544 89
= 7 459
imp 11546 89
all 11547
imp 11548 89
* 1 459
+ 11550 5
= 590 11551
imp 11552 89
all 11553
imp 11554 89
imp 11555 89
imp 11549 11556
imp 11557 89
imp 11558 277
imp 10598 11559
all 11560
all 11561
imp 11562 89
imp 11533 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
imp 11568 89
all 11569
imp 606 277
imp 2336 11571
all 11572
all 11573
imp 11574 89
imp 10681 11575
imp 11576 89
imp 11577 89
all 11578
imp 11579 89
imp 11580 89
all 11581
imp 11582 89
* 380 17
= 798 767
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 764 11589
imp 11590 89
imp 11591 277
imp 758 11592
all 11593
all 11594
imp 11595 89
imp 754 11596
imp 11597 89
imp 11598 89
all 11599
imp 11600 89
imp 11601 89
all 11602
imp 11603 89
all 11604
all 11605
spec 790 5 2312
spec 11606 1 11607
spec 788 380 11608
spec 11583 11584 11609
* 1022 590
s 11611
+ 11612 1
= 11613 2342
imp 11614 89
all 11615
imp 11616 89
+ 2347 11611
= 17 11618
imp 11619 89
all 11620
imp 11621 89
imp 11622 89
imp 11617 11623
imp 11624 89
imp 11625 89
imp 2339 11626
imp 11627 89
imp 11628 89
imp 258 11629
imp 11630 89
imp 11631 89
all 11632
imp 11633 89
imp 11634 89
all 11635
imp 11636 89
* 1222 597
s 11638
+ 11639 1
= 11640 2511
imp 11641 89
all 11642
imp 11643 89
+ 2516 11638
= 17 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
imp 11652 89
imp 2508 11653
imp 11654 89
imp 11655 89
imp 258 11656
imp 11657 89
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
all 11662
imp 11663 89
= 112 251
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 249 11669
imp 11670 89
= 446 289
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 287 11676
imp 11677 89
imp 10874 11678
imp 2336 11679
all 11680
all 11681
= 112 11618
imp 11683 89
all 11684
imp 11685 89
imp 11686 89
imp 11617 11687
imp 11688 89
imp 11689 89
imp 11682 11690
imp 11691 89
imp 11692 89
imp 11671 11693
imp 11694 89
imp 11695 89
all 11696
imp 11697 89
spec 11662 5 2312
spec 11696 1 2312
= 243 11329
imp 11701 89
all 11702
imp 11703 89
+ 11334 51
= 127 11705
imp 11706 89
all 11707
imp 11708 89
imp 11709 89
imp 11704 11710
imp 11711 89
= 313 848
imp 11713 89
all 11714
imp 11715 89
= 313 1022
imp 11717 89
all 11718
imp 11719 89
* 51 127
s 11721
= 7 11722
imp 11723 89
all 11724
imp 11725 89
* 1 11722
+ 11727 5
= 446 11728
imp 11729 89
all 11730
imp 11731 89
imp 11732 89
imp 11726 11733
imp 11734 89
imp 11735 11326
imp 11720 11736
spec 11561 0 2312
spec 11737 51 11738
spec 317 446 2312
mp 11716 11739 11740
mp 11712 11741 2312
mp 258 2312 11742
= 5 597
imp 11744 89
* 281 446
s 11746
= 280 11747
imp 11748 89
all 11749
imp 11750 89
* 1 11747
+ 11752 278
= 590 11753
imp 11754 89
all 11755
imp 11756 89
imp 11757 89
imp 11751 11758
imp 11759 89
= 2491 1222
imp 11761 89
all 11762
imp 11763 89
= 2682 1187
imp 11765 89
all 11766
imp 11767 89
* 2681 590
s 11769
= 7 11770
imp 11771 89
all 11772
imp 11773 89
* 1 11770
+ 11775 5
= 597 11776
imp 11777 89
all 11778
imp 11779 89
imp 11780 89
imp 11774 11781
imp 11782 89
* 2681 127
s 11784
= 7 11785
imp 11786 89
all 11787
imp 11788 89
* 1 11785
+ 11790 5
= 446 11791
imp 11792 89
all 11793
imp 11794 89
imp 11795 89
imp 11789 11796
imp 11797 89
imp 11783 11798
imp 11768 11799
imp 774 11558
imp 2505 11801
all 11802
spec 11803 6 2312
spec 11800 58 11804
= 2682 6
imp 11806 89
all 11807
imp 11808 89
imp 9399 11809
spec 175 6 2312
spec 11810 597 11811
mp 1116 11812 2312
mp 11764 11805 11813
= 740 798
imp 11815 89
all 11816
imp 11817 89
* 380 590
s 11819
= 7 11820
imp 11821 89
all 11822
imp 11823 89
* 1 11820
+ 11825 5
= 597 11826
imp 11827 89
all 11828
imp 11829 89
imp 11830 89
imp 11824 11831
imp 11832 89
= 10994 11770
imp 11834 89
all 11835
imp 11836 89
+ 11775 10348
= 597 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11837 11843
imp 11844 89
imp 11833 11845
imp 11818 11846
* 281 597
s 11848
= 280 11849
imp 11850 89
all 11851
imp 11852 89
* 1 11849
+ 11854 278
= 765 11855
imp 11856 89
all 11857
imp 11858 89
imp 11859 89
imp 11853 11860
imp 11861 89
imp 774 11862
imp 1218 11863
all 11864
spec 11865 5 2312
spec 11847 1 11866
mp 1116 11867 2312
all 11803
imp 1861 808
all 11870
all 11871
= 740 1187
imp 11873 89
all 11874
imp 11875 89
imp 699 11833
imp 11876 11877
imp 11872 11878
* 168 798
s 11880
= 7 11881
imp 11882 89
all 11883
imp 11884 89
* 1 11881
+ 11886 5
= 1036 11887
imp 11888 89
all 11889
imp 11890 89
imp 11891 89
imp 11885 11892
imp 11893 89
imp 11894 774
imp 1651 11895
all 11896
all 11897
imp 11558 774
imp 2505 11899
imp 11898 11900
all 11901
* 168 1036
s 11903
= 7 11904
imp 11905 89
all 11906
imp 11907 89
* 1 11904
+ 11909 5
= 1179 11910
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
imp 11908 11915
imp 11916 89
imp 11917 807
imp 589 11918
all 11919
all 11920
imp 606 807
imp 815 11922
imp 11921 11923
all 11924
all 11925
* 168 1179
s 11927
= 7 11928
imp 11929 89
all 11930
imp 11931 89
* 1 11928
+ 11933 5
= 1084 11934
imp 11935 89
all 11936
imp 11937 89
imp 11938 89
imp 11932 11939
imp 11940 89
= 1036 599
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
imp 596 11946
imp 11947 89
imp 11941 11948
imp 589 11949
all 11950
all 11951
= 765 718
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 716 11957
imp 11958 89
imp 11959 11894
imp 815 11960
imp 11952 11961
all 11962
all 11963
all 11964
* 168 1084
s 11966
= 7 11967
imp 11968 89
all 11969
imp 11970 89
* 1 11967
+ 11972 5
= 1047 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11971 11978
imp 11979 89
imp 11980 606
imp 589 11981
all 11982
all 11983
imp 822 11917
imp 815 11985
imp 11984 11986
all 11987
all 11988
all 11989
all 11990
= 1076 800
imp 11992 89
all 11993
imp 11994 89
imp 11995 89
imp 797 11996
imp 11997 89
imp 11998 606
imp 589 11999
all 12000
all 12001
= 1084 599
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 596 12007
imp 12008 89
imp 822 12009
imp 815 12010
imp 12002 12011
all 12012
all 12013
all 12014
all 12015
all 12016
spec 831 446 2312
spec 12017 127 12018
spec 11991 112 12019
spec 11965 17 12020
spec 11926 1022 12021
spec 11902 5 12022
spec 11879 1 12023
mp 11869 12024 2312
mp 10598 12025 2312
mp 277 12026 2312
mp 11558 11868 12027
mp 11760 11814 12028
intro 12029
= 25 765
imp 12031 89
all 12032
imp 12033 89
imp 4155 89
imp 12035 9399
imp 121 12036
spec 210 5 2312
spec 12037 597 12038
= 740 6
imp 12040 89
all 12041
imp 12042 89
imp 12043 121
spec 349 5 2312
spec 12044 597 12045
mp 10598 12046 2312
mp 12034 12039 12047
mp 11745 12048 2312
mp 1116 12030 12049
mp 296 2312 12050
intro 12051
* 6 17
s 12053
+ 12054 1
* 2324 127
s 12056
= 12055 12057
imp 12058 89
all 12059
imp 12060 89
* 1 12057
+ 12062 12053
= 446 12063
imp 12064 89
all 12065
imp 12066 89
imp 12067 89
imp 12061 12068
imp 12069 89
subst 4042 5 597 2312 4313
+ 1189 1
* 1865 127
s 12073
= 12072 12074
imp 12075 89
all 12076
imp 12077 89
* 1 12074
+ 12079 1188
= 446 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12078 12085
imp 12086 89
= 7 4907
imp 12088 89
all 12089
imp 12090 89
* 1 4907
+ 12092 5
= 127 12093
imp 12094 89
all 12095
imp 12096 89
imp 12097 89
imp 12091 12098
imp 12099 89
= 1023 4907
imp 12101 89
all 12102
imp 12103 89
+ 12092 597
= 127 12105
imp 12106 89
all 12107
imp 12108 89
imp 12109 89
imp 12104 12110
imp 12111 89
= 3026 4934
imp 12113 89
all 12114
imp 12115 89
* 1 4934
+ 12117 765
= 446 12118
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12116 12123
imp 12124 89
= 7 4934
imp 12126 89
all 12127
imp 12128 89
+ 12117 5
= 446 12130
imp 12131 89
all 12132
imp 12133 89
imp 12134 89
imp 12129 12135
imp 12136 89
imp 12137 10157
imp 12125 12138
= 169 4961
imp 12140 89
all 12141
imp 12142 89
* 1 4961
+ 12144 17
= 590 12145
imp 12146 89
all 12147
imp 12148 89
imp 12149 89
imp 12143 12150
imp 12151 89
= 7 4961
imp 12153 89
all 12154
imp 12155 89
+ 12144 5
= 590 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12156 12162
imp 12163 89
imp 12164 104
imp 12152 12165
all 12166
= 169 11820
imp 12168 89
all 12169
imp 12170 89
+ 11825 17
= 597 12172
imp 12173 89
all 12174
imp 12175 89
imp 12176 89
imp 12171 12177
imp 12178 89
imp 11833 104
imp 12179 12180
all 12181
all 12182
= 765 540
imp 12184 89
all 12185
imp 12186 89
imp 12187 89
imp 538 12188
imp 12189 89
= 765 692
imp 12191 89
all 12192
imp 12193 89
imp 12194 89
imp 691 12195
imp 12196 89
imp 12197 104
imp 12190 12198
all 12199
all 12200
all 12201
spec 705 112 2312
spec 12202 17 12203
spec 12183 597 12204
spec 12167 590 12205
spec 12139 1 12206
* 1222 446
s 12208
= 1023 12209
imp 12210 89
all 12211
imp 12212 89
* 1 12209
+ 12214 597
= 590 12215
imp 12216 89
all 12217
imp 12218 89
imp 12219 89
imp 12213 12220
imp 12221 89
= 3026 1222
imp 12223 89
all 12224
imp 12225 89
= 3830 1187
imp 12227 89
all 12228
imp 12229 89
* 1187 590
s 12231
= 7 12232
imp 12233 89
all 12234
imp 12235 89
* 1 12232
+ 12237 5
= 597 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12236 12243
imp 12244 89
imp 12245 12137
imp 12230 12246
spec 11803 597 2312
spec 12247 590 12248
spec 92 1022 2312
mp 12226 12249 12250
mp 12222 12251 2312
mp 12112 12207 12252
= 169 503
imp 12254 89
all 12255
imp 12256 89
* 1 503
+ 12258 17
= 446 12259
imp 12260 89
all 12261
imp 12262 89
imp 12263 89
imp 12257 12264
imp 12265 89
subst 12266 5 597 2312 2312
mp 12100 12253 12267
subst 12087 590 1 12268 2312
subst 12070 597 5 12071 12269
mp 296 2312 12270
intro 12271
mp 11745 12052 12272
intro 12273
dne 12274
intro 12275
intro 12276
gen 12277
gen 12278
mp 10601 2312 12279
mp 11533 12280 2312
intro 12281
mp 11536 11743 12282
intro 12283
mp 11539 11700 12284
intro 12285
mp 11698 11699 12286
intro 12287
intro 12288
mp 11562 2312 2312
intro 12290
intro 12291
mp 11564 2312 12292
intro 12293
dne 12294
mp 11562 12289 12295
intro 12296
mp 11533 2312 2312
intro 12298
intro 12299
mp 11564 2312 12300
intro 12301
dne 12302
mp 11533 12297 12303
intro 12304
mp 11565 12305 2312
mp 11664 2312 12306
intro 12307
gen 12308
mp 11567 2312 12309
intro 12310
dne 12311
mp 11637 2312 12312
intro 12313
gen 12314
mp 11570 11610 12315
intro 12316
dne 12317
intro 12318
mp 754 2312 2312
intro 12320
intro 12321
mp 837 2312 12322
intro 12323
dne 12324
mp 754 12319 12325
intro 12326
mp 835 2312 2312
intro 12328
intro 12329
mp 837 2312 12330
intro 12331
dne 12332
mp 835 12327 12333
intro 12334
mp 838 2312 2312
intro 12336
intro 12337
mp 840 2312 12338
intro 12339
dne 12340
mp 838 12335 12341
intro 12342
mp 840 2312 11277
intro 12344
dne 12345
mp 258 12343 12346
intro 12347
mp 841 12348 2312
mp 11545 2312 12349
intro 12350
gen 12351
mp 843 2312 12352
intro 12353
dne 12354
mp 11518 2312 12355
intro 12356
gen 12357
mp 846 2312 12358
intro 12359
dne 12360
intro 12361
gen 12362
gen 12363
mp 889 11491 12364
intro 12365
* 380 597
s 12367
= 7 12368
imp 12369 89
all 12370
imp 12371 89
* 1 12368
+ 12373 5
= 765 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12372 12379
imp 12380 89
imp 12381 89
all 12382
imp 807 89
all 12384
imp 12385 89
= 1036 270
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
imp 268 12391
imp 12392 89
imp 12393 89
all 12394
imp 12395 89
all 12396
spec 417 590 2312
spec 12397 446 12398
spec 12386 5 12399
= 169 12368
imp 12401 89
all 12402
imp 12403 89
+ 12373 17
= 765 12405
imp 12406 89
all 12407
imp 12408 89
imp 12409 89
imp 12404 12410
imp 12411 89
* 636 765
s 12413
= 7 12414
imp 12415 89
all 12416
imp 12417 89
* 1 12414
+ 12419 5
= 798 12420
imp 12421 89
all 12422
imp 12423 89
imp 12424 89
imp 12418 12425
imp 12426 89
* 636 590
s 12428
= 169 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 17
= 597 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
= 7 12429
imp 12443 89
all 12444
imp 12445 89
+ 12434 5
= 597 12447
imp 12448 89
all 12449
imp 12450 89
imp 12451 89
imp 12446 12452
imp 12453 89
imp 12454 104
imp 12442 12455
* 638 597
s 12457
= 169 12458
imp 12459 89
all 12460
imp 12461 89
* 1 12458
+ 12463 17
= 765 12464
imp 12465 89
all 12466
imp 12467 89
imp 12468 89
imp 12462 12469
imp 12470 89
= 7 12458
imp 12472 89
all 12473
imp 12474 89
+ 12463 5
= 765 12476
imp 12477 89
all 12478
imp 12479 89
imp 12480 89
imp 12475 12481
imp 12482 89
imp 12483 104
imp 12471 12484
all 12485
* 380 765
s 12487
= 169 12488
imp 12489 89
all 12490
imp 12491 89
* 1 12488
+ 12493 17
= 798 12494
imp 12495 89
all 12496
imp 12497 89
imp 12498 89
imp 12492 12499
imp 12500 89
= 7 12488
imp 12502 89
all 12503
imp 12504 89
+ 12493 5
= 798 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
imp 12505 12511
imp 12512 89
imp 12513 104
imp 12501 12514
all 12515
all 12516
= 1036 540
imp 12518 89
all 12519
imp 12520 89
imp 12521 89
imp 538 12522
imp 12523 89
= 1036 692
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 691 12529
imp 12530 89
imp 12531 104
imp 12524 12532
all 12533
all 12534
all 12535
spec 705 446 2312
spec 12536 127 12537
spec 12517 17 12538
spec 12486 1 12539
spec 12456 5 12540
imp 12427 12454
imp 1645 12542
imp 758 11895
all 12544
spec 12545 17 2312
spec 12543 1 12546
mp 1855 12547 2312
mp 12381 12548 2312
mp 10993 12541 12549
mp 11165 12550 2312
subst 12427 1 5 12551 2312
mp 12412 2312 12552
intro 12553
gen 12554
mp 12383 12400 12555
intro 12556
dne 12557
intro 12558
intro 12559
intro 12560
gen 12561
gen 12562
gen 12563
gen 12564
gen 12565
gen 12566
gen 12567
mp 832 12366 12568
intro 12569
imp 445 365
imp 326 12571
all 12572
+ 446 17
+ 12574 1
= 12575 5
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 12573 12580
imp 12581 89
imp 12582 89
imp 326 12583
imp 12584 89
imp 12585 89
all 12586
+ 1312 1
= 12588 5
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 368 12593
imp 12594 89
imp 12595 89
imp 326 12596
imp 12597 89
imp 12598 89
all 12599
imp 12600 89
spec 378 113 2312
spec 12601 5 12602
imp 807 277
imp 948 12604
all 12605
all 12606
imp 12607 89
imp 1004 12608
imp 12609 89
imp 12610 89
all 12611
imp 12612 89
imp 12613 89
all 12614
imp 12615 89
imp 774 725
imp 758 12617
all 12618
all 12619
imp 12620 89
all 12621
= 3269 5
imp 12623 89
all 12624
imp 12625 89
imp 3158 365
imp 326 12627
all 12628
= 1030 5
imp 12630 89
all 12631
imp 12632 89
imp 807 725
imp 948 12634
all 12635
all 12636
imp 12637 89
all 12638
imp 12639 89
imp 12633 12640
imp 12629 12641
imp 326 12642
imp 11894 725
imp 589 12644
all 12645
all 12646
imp 12647 89
all 12648
imp 12649 89
imp 9212 12650
imp 368 12651
imp 326 12652
all 12653
= 1179 599
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
imp 596 12659
imp 12660 89
imp 12661 725
imp 589 12662
all 12663
all 12664
imp 12665 89
all 12666
imp 12667 89
imp 11043 12668
imp 368 12669
imp 326 12670
all 12671
all 12672
spec 738 127 2312
spec 12673 112 12674
spec 12654 17 12675
spec 12643 1 12676
mp 326 12677 2312
mp 12573 12678 2312
= 3269 12574
imp 12680 89
all 12681
imp 12682 89
= 1030 1312
imp 12684 89
all 12685
imp 12686 89
imp 12592 12633
imp 12687 12688
= 3639 17
imp 12690 89
all 12691
imp 12692 89
imp 108 9212
imp 12693 12694
all 12695
spec 125 127 2312
spec 12696 6299 12697
spec 12689 1 12698
= 6299 6299
spec 12681 5 2312
refl 6299
law 12702
mp 12700 12701 12703
intro 12704
mp 12683 12699 12705
mp 12579 12706 2312
mp 12626 12679 12707
imp 11894 277
imp 1116 12709
all 12710
all 12711
imp 12712 89
imp 2804 12713
imp 12714 89
imp 12715 89
all 12716
imp 12717 89
imp 12718 89
all 12719
imp 12720 89
= 637 11449
imp 12722 89
all 12723
imp 12724 89
* 1 11449
+ 12726 127
= 5 12727
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 12725 12732
imp 12733 89
= 127 11551
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 11549 12739
imp 12740 89
= 112 11551
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 11549 12746
imp 12747 89
imp 12741 12748
imp 948 12749
all 12750
all 12751
imp 12752 89
imp 12734 12753
imp 12754 89
imp 12755 89
all 12756
imp 3158 494
imp 326 12758
all 12759
= 8 590
imp 12761 89
all 12762
imp 12763 89
imp 12764 575
imp 326 12765
all 12766
* 848 127
s 12768
= 169 12769
imp 12770 89
all 12771
imp 12772 89
* 1 12769
+ 12774 17
= 5 12775
imp 12776 89
all 12777
imp 12778 89
imp 12779 89
imp 12773 12780
imp 12781 89
= 446 599
imp 12783 89
all 12784
imp 12785 89
imp 12786 89
imp 596 12787
imp 12788 89
imp 12789 613
imp 1116 12790
all 12791
all 12792
imp 12793 89
imp 12782 12794
imp 12795 89
imp 12796 89
all 12797
imp 12798 89
imp 361 12799
imp 12767 12800
imp 571 12801
imp 361 450
imp 326 12803
all 12804
= 5 11158
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 11157 12810
imp 12811 89
= 590 767
imp 12813 89
all 12814
imp 12815 89
imp 12816 89
imp 764 12817
imp 12818 89
= 112 767
imp 12820 89
all 12821
imp 12822 89
imp 12823 89
imp 764 12824
imp 12825 89
imp 12819 12826
imp 589 12827
all 12828
all 12829
imp 12830 89
imp 12812 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
imp 445 12836
imp 12805 12837
imp 441 12838
all 12839
spec 629 1 2312
spec 628 5 12841
spec 12840 112 12842
spec 12802 17 12843
mp 322 12844 2312
mp 12760 12845 2312
= 12588 17
imp 12847 89
all 12848
imp 12849 89
= 113 1312
imp 12851 89
all 12852
imp 12853 89
= 128 3437
imp 12855 89
all 12856
imp 12857 89
+ 3437 1
= 12859 5
imp 12860 89
all 12861
imp 12862 89
imp 12863 710
imp 12858 12864
= 3269 17
imp 12866 89
all 12867
imp 12868 89
imp 108 12626
imp 12869 12870
all 12871
spec 125 17 2312
spec 12872 12574 12873
spec 12865 5 12874
+ 17 446
= 12876 12574
spec 12852 446 2312
+ 1 112
= 113 12879
spec 15 17 2312
spec 12880 446 12881
mp 12877 12878 12882
intro 12883
mp 12854 12875 12884
mp 12850 12885 2312
mp 117 12846 12886
= 2918 1470
imp 12888 89
all 12889
imp 12890 89
+ 1475 590
= 17 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 11917 277
imp 1465 12900
all 12901
all 12902
imp 12903 89
imp 12899 12904
imp 12905 89
imp 12906 89
all 12907
imp 12908 89
imp 12909 89
all 12910
imp 12911 89
spec 12910 1 2312
imp 807 12748
imp 948 12914
all 12915
all 12916
imp 12917 89
imp 12734 12918
imp 12919 89
spec 12716 17 2312
mp 12734 2312 2312
= 446 11826
imp 12923 89
all 12924
imp 12925 89
imp 12926 89
imp 11824 12927
imp 12928 89
= 127 11826
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 11824 12934
imp 12935 89
imp 12929 12936
imp 11039 12937
= 446 767
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 764 12943
imp 12944 89
imp 12819 12945
imp 1465 12946
all 12947
spec 12948 5 2312
spec 12938 1 12949
mp 948 12950 2312
* 380 798
s 12952
= 7 12953
imp 12954 89
all 12955
imp 12956 89
* 1 12953
+ 12958 5
= 1036 12959
imp 12960 89
all 12961
imp 12962 89
imp 12963 89
imp 12957 12964
imp 12965 89
imp 12966 12929
imp 11039 12967
imp 11917 12819
imp 1465 12969
all 12970
spec 12971 5 2312
spec 12968 1 12972
mp 948 12973 2312
mp 807 12974 2312
mp 12741 12951 12975
intro 12976
intro 12977
gen 12978
gen 12979
mp 12917 12922 12980
intro 12981
mp 12920 12921 12982
intro 12983
mp 12718 12913 12984
intro 12985
intro 12986
mp 12752 2312 2312
intro 12988
intro 12989
mp 12754 2312 12990
intro 12991
dne 12992
mp 12752 12987 12993
intro 12994
intro 12922
intro 12996
mp 12754 2312 12997
intro 12998
dne 12999
mp 12734 12995 13000
intro 13001
mp 12755 13002 2312
mp 12912 2312 13003
intro 13004
gen 13005
mp 12757 12887 13006
intro 13007
dne 13008
mp 12721 2312 13009
intro 13010
gen 13011
mp 12622 12708 13012
intro 13013
dne 13014
intro 13015
mp 12579 2312 2312
intro 13017
intro 13018
mp 12581 2312 13019
intro 13020
dne 13021
mp 12579 13016 13022
intro 13023
mp 12573 2312 2312
intro 13025
intro 13026
mp 12581 2312 13027
intro 13028
dne 13029
mp 12573 13024 13030
intro 13031
mp 12582 2312 2312
intro 13033
intro 13034
mp 12584 2312 13035
intro 13036
dne 13037
mp 12582 13032 13038
intro 13039
mp 326 2312 2312
intro 13041
intro 13042
mp 12584 2312 13043
intro 13044
dne 13045
mp 326 13040 13046
intro 13047
mp 12585 13048 2312
mp 12616 2312 13049
intro 13050
gen 13051
mp 12587 12603 13052
intro 13053
dne 13054
gen 13055
gen 13056
gen 13057
gen 13058
mp 791 12570 13059
intro 13060
= 169 127
imp 13062 89
all 13063
imp 13064 89
imp 774 12748
imp 13065 13066
all 13067
all 13068
imp 13069 89
all 13070
imp 13071 89
imp 361 13072
all 13073
spec 13073 5 2312
spec 92 5 2312
mp 4540 13075 13076
intro 13077
= 169 636
imp 13079 89
all 13080
imp 13081 89
imp 13082 13066
all 13083
all 13084
imp 13085 89
all 13086
imp 13087 89
imp 501 13088
imp 13073 13089
all 13090
imp 262 726
all 13092
all 13093
imp 13094 89
all 13095
imp 13096 89
imp 2590 13097
ind 13073
= 0 270
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 268 13104
imp 13105 89
imp 11558 13106
imp 262 13107
all 13108
all 13109
spec 13095 0 2312
imp 97 9399
imp 2650 13112
spec 9408 0 9409
spec 13113 5 13114
mp 262 13115 2312
spec 97 5 2312
mp 2590 13116 13117
mp 4535 9395 13118
intro 13119
dne 13120
intro 13121
intro 13122
gen 13123
gen 13124
mp 13110 13111 13125
intro 13126
intro 13127
mp 13098 13099 13128
mp 361 2312 2312
= 169 638
imp 13131 89
all 13132
imp 13133 89
imp 807 613
imp 13134 13135
all 13136
all 13137
imp 13138 89
all 13139
imp 13140 89
imp 11833 89
all 13142
imp 774 89
all 13144
imp 13145 89
= 798 270
imp 13147 89
all 13148
imp 13149 89
imp 13150 89
imp 268 13151
imp 13152 89
imp 13153 89
all 13154
imp 13155 89
all 13156
spec 417 446 2312
spec 13157 127 13158
spec 13146 5 13159
imp 11894 12826
imp 852 13161
all 13162
all 13163
imp 13164 89
all 13165
imp 13166 89
* 636 446
s 13168
= 169 13169
imp 13170 89
all 13171
imp 13172 89
* 1 13169
+ 13174 17
= 5 13175
imp 13176 89
all 13177
imp 13178 89
imp 13179 89
imp 13173 13180
imp 13181 89
imp 12945 12826
imp 758 13183
all 13184
all 13185
imp 13186 89
imp 13182 13187
imp 13188 89
imp 13189 89
all 13190
= 313 446
imp 13192 89
all 13193
imp 13194 89
= 59 590
imp 13196 89
all 13197
imp 13198 89
imp 3158 13199
imp 326 13200
all 13201
* 638 590
s 13203
= 169 13204
imp 13205 89
all 13206
imp 13207 89
* 1 13204
+ 13209 17
= 5 13210
imp 13211 89
all 13212
imp 13213 89
imp 13214 89
imp 13208 13215
imp 13216 89
= 590 800
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 797 13222
imp 13223 89
= 112 800
imp 13225 89
all 13226
imp 13227 89
imp 13228 89
imp 797 13229
imp 13230 89
imp 13224 13231
imp 948 13232
all 13233
all 13234
imp 13235 89
imp 13217 13236
imp 13237 89
imp 13238 89
all 13239
imp 13240 89
imp 3158 13241
imp 13202 13242
imp 13195 13243
= 313 590
imp 13245 89
all 13246
imp 13247 89
= 59 597
imp 13249 89
all 13250
imp 13251 89
imp 361 13252
imp 326 13253
all 13254
= 5 12405
imp 13256 89
all 13257
imp 13258 89
imp 13259 89
imp 12404 13260
imp 13261 89
= 597 11887
imp 13263 89
all 13264
imp 13265 89
imp 13266 89
imp 11885 13267
imp 13268 89
= 112 11887
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 11885 13274
imp 13275 89
imp 13269 13276
imp 589 13277
all 13278
all 13279
imp 13280 89
imp 13262 13281
imp 13282 89
imp 13283 89
all 13284
imp 13285 89
imp 12764 13286
imp 13255 13287
imp 13248 13288
all 13289
= 765 599
imp 13291 89
all 13292
imp 13293 89
imp 13294 89
imp 596 13295
imp 13296 89
imp 13297 613
imp 589 13298
all 13299
all 13300
imp 13301 89
imp 585 13302
imp 13303 89
imp 13304 89
all 13305
imp 13306 89
imp 361 13307
imp 578 13308
imp 571 13309
all 13310
all 13311
spec 629 5 2312
spec 13312 112 13313
spec 13290 17 13314
spec 13244 1 13315
mp 441 13316 2312
= 8 597
imp 13318 89
all 13319
imp 13320 89
imp 13321 13199
imp 326 13322
spec 13323 1 2312
mp 326 13324 2312
= 128 590
imp 13326 89
all 13327
imp 13328 89
= 25 446
imp 13330 89
all 13331
imp 13332 89
imp 12626 108
imp 13333 13334
spec 125 1 2312
spec 124 112 13336
spec 13335 446 13337
mp 445 13338 2312
mp 13329 13339 2312
mp 12764 13325 13340
intro 13341
intro 13342
gen 13343
mp 453 13317 13344
= 3639 127
imp 13346 89
all 13347
imp 13348 89
imp 11043 108
imp 12034 13350
spec 124 590 13336
spec 13351 112 13352
* 636 597
s 13354
= 7 13355
imp 13356 89
all 13357
imp 13358 89
* 1 13355
+ 13360 5
= 765 13361
imp 13362 89
all 13363
imp 13364 89
imp 13365 89
imp 13359 13366
imp 13367 89
= 8 765
imp 13369 89
all 13370
imp 13371 89
imp 13368 13372
= 8 798
imp 13374 89
all 13375
imp 13376 89
imp 807 13377
all 13378
= 8 1036
imp 13380 89
all 13381
imp 13382 89
imp 12393 13383
all 13384
all 13385
spec 634 590 2312
spec 13386 446 13387
spec 13379 17 13388
spec 13373 1 13389
mp 11833 13390 2312
mp 13321 13353 13391
mp 13349 13392 2312
mp 445 13345 13393
imp 11917 13231
imp 10512 13395
all 13396
all 13397
imp 13398 89
all 13399
imp 13400 89
spec 13399 1 2312
= 5 446
imp 13403 89
= 740 597
imp 13405 89
all 13406
imp 13407 89
= 590 12506
imp 13409 89
all 13410
imp 13411 89
imp 13412 89
imp 12505 13413
imp 13414 89
= 127 12506
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 12505 13420
imp 13421 89
imp 13415 13422
imp 13408 13423
= 446 11887
imp 13425 89
all 13426
imp 13427 89
imp 13428 89
imp 11885 13429
imp 13430 89
imp 13269 13431
imp 1116 13432
all 13433
spec 13434 5 2312
spec 13424 1 13435
mp 758 13436 2312
* 380 1036
s 13438
= 7 13439
imp 13440 89
all 13441
imp 13442 89
* 1 13439
+ 13444 5
= 1179 13445
imp 13446 89
all 13447
imp 13448 89
imp 13449 89
imp 13443 13450
imp 13451 89
imp 13452 13415
imp 13408 13453
imp 11941 13269
imp 1116 13455
all 13456
spec 13457 5 2312
spec 13454 1 13458
mp 758 13459 2312
mp 11894 13460 2312
mp 12945 13437 13461
intro 13462
spec 12037 446 12038
spec 12044 446 12045
mp 852 13465 2312
mp 4326 13464 13466
mp 13404 13467 2312
mp 758 13463 13468
mp 12826 2312 13469
intro 13470
* 6 765
s 13472
= 169 13473
imp 13474 89
all 13475
imp 13476 89
* 1 13473
+ 13478 17
= 127 13479
imp 13480 89
all 13481
imp 13482 89
imp 13483 89
imp 13477 13484
imp 13485 89
subst 4042 5 446 2312 4313
* 848 798
s 13488
= 7 13489
imp 13490 89
all 13491
imp 13492 89
* 1 13489
+ 13494 5
= 1036 13495
imp 13496 89
all 13497
imp 13498 89
imp 13499 89
imp 13493 13500
imp 13501 89
* 1022 765
s 13503
= 7 13504
imp 13505 89
all 13506
imp 13507 89
* 1 13504
+ 13509 5
= 127 13510
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 13508 13515
imp 13516 89
= 637 13489
imp 13518 89
all 13519
imp 13520 89
+ 13494 127
= 1036 13522
imp 13523 89
all 13524
imp 13525 89
imp 13526 89
imp 13521 13527
imp 13528 89
* 1022 1036
s 13530
= 1046 13531
imp 13532 89
all 13533
imp 13534 89
* 1 13531
+ 13536 446
= 1179 13537
imp 13538 89
all 13539
imp 13540 89
imp 13541 89
imp 13535 13542
imp 13543 89
= 7 13531
imp 13545 89
all 13546
imp 13547 89
+ 13536 5
= 1179 13549
imp 13550 89
all 13551
imp 13552 89
imp 13553 89
imp 13548 13554
imp 13555 89
imp 13556 9490
imp 13544 13557
* 1222 1179
s 13559
= 169 13560
imp 13561 89
all 13562
imp 13563 89
* 1 13560
+ 13565 17
= 1084 13566
imp 13567 89
all 13568
imp 13569 89
imp 13570 89
imp 13564 13571
imp 13572 89
= 7 13560
imp 13574 89
all 13575
imp 13576 89
+ 13565 5
= 1084 13578
imp 13579 89
all 13580
imp 13581 89
imp 13582 89
imp 13577 13583
imp 13584 89
imp 13585 104
imp 13573 13586
all 13587
* 380 1084
s 13589
= 169 13590
imp 13591 89
all 13592
imp 13593 89
* 1 13590
+ 13595 17
= 1047 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13594 13601
imp 13602 89
= 7 13590
imp 13604 89
all 13605
imp 13606 89
+ 13595 5
= 1047 13608
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 13607 13613
imp 13614 89
imp 13615 104
imp 13603 13616
all 13617
all 13618
= 1076 540
imp 13620 89
all 13621
imp 13622 89
imp 13623 89
imp 538 13624
imp 13625 89
= 1076 692
imp 13627 89
all 13628
imp 13629 89
imp 13630 89
imp 691 13631
imp 13632 89
imp 13633 104
imp 13626 13634
all 13635
all 13636
all 13637
spec 705 798 2312
spec 13638 765 13639
spec 13619 446 13640
spec 13588 112 13641
spec 13558 1 13642
mp 13529 13643 2312
mp 13502 13644 2312
subst 13517 112 1 13645 2312
intro 13646
* 6 1036
s 13648
= 169 13649
imp 13650 89
all 13651
imp 13652 89
* 1 13649
+ 13654 17
= 1179 13655
imp 13656 89
all 13657
imp 13658 89
imp 13659 89
imp 13653 13660
imp 13661 89
subst 10197 446 5 13487 10258
subst 13662 5 446 13663 2312
mp 13502 13647 13664
subst 13486 446 5 13487 13665
mp 12826 2312 13666
intro 13667
mp 13404 13471 13668
intro 13669
dne 13670
intro 13671
intro 13672
gen 13673
gen 13674
mp 13164 13402 13675
intro 13676
intro 13677
mp 13186 2312 2312
intro 13679
intro 13680
mp 13188 2312 13681
intro 13682
dne 13683
mp 13186 13678 13684
intro 13685
mp 13182 2312 2312
intro 13687
intro 13688
mp 13188 2312 13689
intro 13690
dne 13691
mp 13182 13686 13692
intro 13693
mp 13189 13694 2312
mp 13401 2312 13695
intro 13696
gen 13697
mp 13191 13394 13698
intro 13699
dne 13700
mp 13167 2312 13701
intro 13702
gen 13703
mp 13143 13160 13704
intro 13705
dne 13706
mp 13141 2312 13707
intro 13708
gen 13709
mp 13071 13130 13710
intro 13711
dne 13712
intro 13713
= 25 168
imp 13715 89
all 13716
imp 13717 89
imp 186 108
imp 13718 13719
spec 124 193 13336
spec 13720 17 13721
spec 102 1 2312
mp 102 13722 13723
mp 501 13724 2312
mp 361 13714 13725
intro 13726
intro 13727
gen 13728
mp 13091 13129 13729
mp 13074 13078 13730
intro 13731
intro 13732
intro 13733
gen 13734
gen 13735
gen 13736
gen 13737
mp 739 13061 13738
intro 13739
+ 548 5
= 13741 446
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 691 13746
imp 13747 89
+ 548 17
= 13749 446
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 538 13754
imp 13755 89
= 740 13169
imp 13757 89
all 13758
imp 13759 89
* 13169 1
+ 13761 112
= 13762 590
imp 13763 89
all 13764
imp 13765 89
imp 13766 89
imp 13760 13767
imp 13768 89
= 7 13169
imp 13770 89
all 13771
imp 13772 89
+ 13761 5
= 13774 590
imp 13775 89
all 13776
imp 13777 89
imp 13778 89
imp 13773 13779
imp 13780 89
imp 13781 4155
imp 13769 13782
* 13204 1
+ 13784 17
= 13785 597
imp 13786 89
all 13787
imp 13788 89
imp 13789 89
imp 13208 13790
imp 13791 89
= 7 13204
imp 13793 89
all 13794
imp 13795 89
+ 13784 5
= 13797 597
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 13796 13802
imp 13803 89
imp 13804 104
imp 13792 13805
all 13806
= 662 765
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 661 13812
imp 13813 89
= 386 765
imp 13815 89
all 13816
imp 13817 89
imp 13818 89
imp 384 13819
imp 13820 89
imp 13821 104
imp 13814 13822
all 13823
all 13824
spec 681 127 2312
spec 13825 263 13826
spec 13807 5 13827
spec 13783 1 13828
+ 13174 5
= 590 13830
imp 13831 89
all 13832
imp 13833 89
imp 13834 89
imp 13773 13835
imp 13836 89
imp 13837 13781
* 592 1
+ 13839 5
= 13840 597
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 596 13845
imp 13846 89
imp 606 13847
all 13848
= 765 270
imp 13850 89
all 13851
imp 13852 89
imp 13853 89
imp 268 13854
imp 13855 89
= 400 765
imp 13857 89
all 13858
imp 13859 89
imp 13860 89
imp 268 13861
imp 13862 89
imp 13856 13863
all 13864
all 13865
spec 686 127 2312
spec 13866 112 13867
spec 13849 17 13868
spec 13838 5 13869
mp 547 13870 2312
mp 13756 13829 13871
spec 13838 1 13869
mp 699 13873 2312
mp 13748 13872 13874
intro 13875
intro 13876
gen 13877
gen 13878
gen 13879
gen 13880
gen 13881
mp 706 13740 13882
intro 13883
mp 268 2312 2312
intro 13885
intro 13886
mp 276 2312 13887
intro 13888
dne 13889
mp 268 2312 13890
mp 274 2312 2312
intro 13892
intro 13893
mp 276 2312 13894
intro 13895
dne 13896
spec 13751 1 2312
* 506 5
+ 13899 17
= 13900 1
subst 10262 127 270 2312 10401
= 13900 42
= 548 539
spec 66 264 2312
spec 13904 1 13905
refl 400
law 13907
subst 13903 399 269 13906 13908
subst 13901 270 127 13902 13909
mp 401 13898 13910
intro 13911
mp 13753 2312 13912
intro 13913
gen 13914
mp 273 13897 13915
intro 13916
dne 13917
mp 404 13891 13918
intro 13919
intro 13920
gen 13921
gen 13922
gen 13923
gen 13924
mp 687 13884 13925
intro 13926
imp 648 89
all 13928
+ 643 17
= 644 13930
= 10377 12879
imp 13932 9425
spec 10385 17 10386
spec 13933 643 13934
+ 6122 127
= 13936 1
+ 4901 112
+ 6122 112
= 13938 13939
imp 361 4155
imp 121 13941
spec 214 5 2312
spec 13942 1 13943
= 740 638
imp 13945 89
all 13946
imp 13947 89
= 637 848
imp 13949 89
all 13950
imp 13951 89
+ 952 112
= 13953 590
+ 4901 127
= 13955 590
imp 13956 204
imp 13954 13957
imp 13952 13958
= 1046 1022
imp 13960 89
all 13961
imp 13962 89
+ 1120 127
= 13964 597
+ 7064 446
= 13966 597
imp 13967 204
imp 13965 13968
imp 13963 13969
all 13970
= 2918 1222
imp 13972 89
all 13973
imp 13974 89
+ 1469 446
= 13976 765
+ 6382 17
= 13978 765
imp 13979 204
imp 13977 13980
imp 13975 13981
all 13982
all 13983
+ 1223 112
= 13985 798
* 1222 1
+ 13987 17
= 13988 798
imp 13989 204
imp 13986 13990
imp 3937 13991
all 13992
all 13993
all 13994
= 644 1036
= 647 1036
imp 13997 204
imp 13996 13998
imp 642 13999
all 14000
all 14001
all 14002
all 14003
spec 656 446 2312
spec 14004 127 14005
spec 13995 17 14006
spec 13984 112 14007
spec 13971 1 14008
spec 13959 5 14009
mp 13948 14010 2312
mp 648 14011 2312
mp 645 14012 2312
mp 108 13944 14013
= 13936 590
= 13938 590
imp 14016 361
imp 14015 14017
imp 3400 14018
+ 1120 446
= 14020 597
+ 7064 127
= 14022 597
imp 14023 204
imp 14021 14024
imp 3566 14025
all 14026
+ 1469 590
= 14028 765
imp 14029 13980
imp 3762 14030
all 14031
all 14032
spec 13995 112 14006
spec 14033 17 14034
spec 14027 5 14035
spec 14019 1 14036
mp 642 14037 2312
mp 645 14038 2312
mp 648 14039 2312
mp 204 14014 14040
subst 4042 5 1 14041 4313
subst 4315 1 5 14042 4368
refl 13930
law 14044
subst 13940 5 1 14043 14045
= 1 13953
refl 647
law 14048
subst 14047 647 446 2312 14049
subst 10246 647 13930 14046 14050
subst 13937 446 13930 14051 2312
mp 13931 13935 14052
mp 3136 2312 14053
intro 14054
gen 14055
mp 13929 2312 14056
intro 14057
dne 14058
mp 37 2312 14059
intro 14060
gen 14061
mp 665 2312 14062
intro 14063
dne 14064
intro 14065
mp 673 2312 2312
intro 14067
intro 14068
mp 675 2312 14069
intro 14070
dne 14071
mp 673 14066 14072
intro 14073
mp 384 2312 2312
intro 14075
intro 14076
mp 675 2312 14077
intro 14078
dne 14079
mp 384 14074 14080
intro 14081
mp 676 14082 2312
intro 14083
mp 666 2312 2312
intro 14085
intro 14086
mp 668 2312 14087
intro 14088
dne 14089
mp 666 14084 14090
intro 14091
mp 661 2312 2312
intro 14093
intro 14094
mp 668 2312 14095
intro 14096
dne 14097
mp 661 14092 14098
intro 14099
mp 669 14100 2312
intro 14101
intro 14102
gen 14103
gen 14104
gen 14105
gen 14106
mp 682 13927 14107
intro 14108
s 13936
+ 14110 1
= 14111 13936
imp 14112 89
all 14113
imp 14114 89
spec 181 644 2312
+ 13953 1
= 14117 13936
imp 14118 89
all 14119
imp 14120 89
= 14111 13953
imp 14122 89
all 14123
imp 14124 89
+ 6125 446
s 14126
+ 14127 1
+ 6121 127
= 14128 14129
imp 14130 89
all 14131
imp 14132 89
+ 14129 1
= 14134 5
imp 14135 89
all 14136
imp 14137 89
= 14128 5
imp 14139 89
all 14140
imp 14141 89
imp 14138 14142
imp 14133 14143
* 1022 127
+ 14145 590
s 14146
+ 14147 1
= 14148 17
imp 14149 89
all 14150
imp 14151 89
= 14148 5
imp 14153 89
all 14154
imp 14155 89
imp 108 14156
imp 14152 14157
all 14158
s 644
spec 125 14160 2312
spec 14159 647 14161
spec 14144 644 14162
+ 6122 638
+ 14164 1
= 14165 13953
imp 14166 89
all 14167
imp 14168 89
= 14111 14164
imp 14170 89
all 14171
imp 14172 89
+ 6125 848
= 14128 14174
imp 14175 89
all 14176
imp 14177 89
+ 14174 1
= 14179 5
imp 14180 89
all 14181
imp 14182 89
imp 14183 14142
imp 14178 14184
+ 643 636
spec 14159 14186 14161
spec 14185 647 14187
+ 6122 636
+ 14189 1
= 14190 14164
imp 14191 89
all 14192
imp 14193 89
= 14111 14189
imp 14195 89
all 14196
imp 14197 89
+ 6125 638
= 14128 14199
imp 14200 89
all 14201
imp 14202 89
+ 14199 1
= 14204 5
imp 14205 89
all 14206
imp 14207 89
imp 14208 14142
imp 14203 14209
+ 643 380
spec 14159 14211 14161
spec 14210 14186 14212
= 14160 14211
= 14110 1
imp 14215 14142
spec 110 14160 2312
spec 14216 14211 14217
= 1 14189
addS 643 112
law 14220
refl 14211
law 14222
subst 14219 14211 14160 14221 14223
mp 14214 14218 14224
mp 14198 14213 14225
+ 6122 1
= 14227 6122
imp 14228 89
all 14229
imp 14230 89
+ 6125 1
= 14232 6125
imp 14233 89
all 14234
imp 14235 89
+ 6125 5
= 14204 14237
imp 14238 89
all 14239
imp 14240 89
imp 3153 14241
imp 14236 14242
+ 14145 1
= 14244 14145
imp 14245 89
all 14246
imp 14247 89
+ 14145 17
+ 14249 1
+ 14145 5
= 14250 14251
imp 14252 89
all 14253
imp 14254 89
imp 108 14255
imp 14248 14256
all 14257
+ 12208 1
= 14259 112
imp 14260 89
all 14261
imp 14262 89
+ 12208 17
+ 14264 1
= 14265 135
imp 14266 89
all 14267
imp 14268 89
imp 108 14269
imp 14263 14270
all 14271
all 14272
spec 144 643 2312
spec 14273 643 14274
spec 14258 380 14275
spec 14243 636 14276
spec 92 643 2312
mp 14231 14277 14278
mp 642 14279 2312
mp 14194 14226 14280
mp 14173 14188 14281
+ 952 1
= 14283 13953
imp 14284 89
all 14285
imp 14286 89
= 14165 952
imp 14288 89
all 14289
imp 14290 89
= 14179 6121
imp 14292 89
all 14293
imp 14294 89
+ 6121 1
= 14296 5
imp 14297 89
all 14298
imp 14299 89
imp 14300 14183
imp 14295 14301
+ 14145 1022
+ 14303 1
= 14304 17
imp 14305 89
all 14306
imp 14307 89
= 14304 5
imp 14309 89
all 14310
imp 14311 89
imp 108 14312
imp 14308 14313
all 14314
spec 125 14186 2312
spec 14315 646 14316
spec 14302 647 14317
* 638 168
+ 14319 1
= 14320 952
imp 14321 89
all 14322
imp 14323 89
= 14165 14319
imp 14325 89
all 14326
imp 14327 89
* 848 380
= 14179 14329
imp 14330 89
all 14331
imp 14332 89
+ 14329 1
= 14334 5
imp 14335 89
all 14336
imp 14337 89
imp 14338 14183
imp 14333 14339
* 636 6
spec 14315 14341 14316
spec 14340 646 14342
= 14186 14341
= 14164 1
imp 14345 14183
spec 110 14186 2312
spec 14346 14341 14347
= 1 14319
mulS 636 5
law 14350
refl 14341
law 14352
subst 14349 14341 14186 14351 14353
mp 14344 14348 14354
mp 14328 14343 14355
= 14334 1120
imp 14357 89
all 14358
imp 14359 89
imp 9399 14360
imp 11202 14361
= 1023 1022
imp 14363 89
all 14364
imp 14365 89
+ 4904 1
= 14367 1469
imp 14368 89
all 14369
imp 14370 89
imp 108 14371
imp 14366 14372
all 14373
= 3026 112
imp 14375 89
all 14376
imp 14377 89
* 1222 17
+ 14379 1
= 14380 148
imp 14381 89
all 14382
imp 14383 89
imp 108 14384
imp 14378 14385
all 14386
all 14387
spec 157 636 2312
spec 14388 636 14389
spec 14374 6 14390
spec 14362 1 14391
mp 11198 14392 11236
mp 186 14393 2312
mp 14324 14356 14394
mp 14291 14318 14395
= 647 647
spec 14285 17 2312
mp 14397 14398 14049
intro 14399
mp 14287 14396 14400
mp 14169 14282 14401
mp 14125 14163 14402
= 647 644
= 13953 1
imp 14405 14138
spec 110 647 2312
spec 14406 644 14407
= 1 13936
refl 644
law 14410
subst 14409 644 446 2312 14411
subst 14405 446 644 14412 2312
mp 14404 14408 14413
mp 14121 14403 14414
mp 14115 14116 14415
intro 14416
imp 204 89
spec 236 1 2312
spec 235 5 14419
mp 14418 14420 2312
mp 186 14417 14421
intro 14422
dne 14423
intro 14424
intro 14425
intro 14426
gen 14427
gen 14428
gen 14429
gen 14430
gen 14431
gen 14432
mp 657 14109 14433
intro 14434
+ 5 269
= 14436 127
spec 13331 269 2312
* 5 506
+ 17 14439
= 14440 1
= 25 42
spec 15 5 2312
spec 14442 269 14443
subst 14441 270 127 13902 14444
mp 14437 14438 14445
intro 14446
mp 13333 2312 14447
intro 14448
gen 14449
mp 273 13897 14450
intro 14451
dne 14452
intro 14453
gen 14454
gen 14455
gen 14456
gen 14457
mp 635 14435 14458
intro 14459
* 6 446
s 14461
* 14462 1
* 13169 17
s 14464
= 14463 14465
imp 14466 89
all 14467
imp 14468 89
imp 4284 14469
all 14470
imp 14471 89
all 14472
imp 204 450
imp 326 14474
all 14475
* 6 590
s 14477
* 14478 1
* 11820 17
s 14480
= 14479 14481
imp 14482 89
all 14483
imp 14484 89
imp 501 14485
all 14486
imp 14487 89
all 14488
imp 14489 89
imp 14476 14490
imp 441 14491
spec 520 17 2312
spec 14492 5 14493
mp 571 14494 2312
mp 578 14495 2312
+ 13174 112
= 5 14497
imp 14498 89
all 14499
imp 14500 89
imp 14501 89
imp 13760 14502
imp 14503 89
imp 774 12826
imp 758 14505
all 14506
all 14507
imp 14508 89
imp 14504 14509
imp 14510 89
imp 14511 89
all 14512
imp 14513 89
s 13899
* 505 446
+ 14516 17
* 14515 14517
+ 446 14518
= 14519 540
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 538 14524
imp 14525 89
* 13204 112
s 14527
* 13203 597
+ 14529 127
* 14528 14530
+ 597 14531
= 14532 599
imp 14533 89
all 14534
imp 14535 89
imp 14536 89
imp 596 14537
imp 14538 89
imp 606 14539
imp 589 14540
all 14541
all 14542
imp 14543 89
imp 14526 14544
imp 14545 89
s 399
* 263 127
+ 14548 5
* 14547 14549
+ 127 14550
spec 14512 14551 2312
= 25 505
imp 14553 89
all 14554
imp 14555 89
imp 121 12043
spec 175 5 2312
spec 14557 263 14558
= 128 505
imp 14560 89
all 14561
imp 14562 89
= 25 127
imp 14564 89
all 14565
imp 14566 89
imp 12626 121
imp 2263 14568
= 128 17
imp 14570 89
all 14571
imp 14572 89
imp 108 710
imp 14573 14574
all 14575
spec 125 5 2312
spec 14576 112 14577
spec 14569 263 14578
mp 14567 14579 2312
+ 11721 1
= 14581 505
imp 14582 89
all 14583
imp 14584 89
= 128 11721
imp 14586 89
all 14587
imp 14588 89
* 51 446
= 3269 14590
imp 14591 89
all 14592
imp 14593 89
+ 14590 1
= 14595 5
imp 14596 89
all 14597
imp 14598 89
imp 14599 12626
imp 14594 14600
= 1030 17
imp 14602 89
all 14603
imp 14604 89
imp 108 12633
imp 14605 14606
all 14607
spec 125 112 2312
spec 14608 6152 14609
spec 14601 263 14610
= 112 6152
imp 9490 12626
spec 110 112 2312
spec 14613 6152 14614
= 1 11721
spec 56 112 2312
refl 6152
law 14618
subst 14616 6152 112 14617 14619
mp 14612 14615 14620
mp 14589 14611 14621
= 14595 643
imp 14623 89
all 14624
imp 14625 89
imp 12626 14626
imp 10797 14627
= 313 638
imp 14629 89
all 14630
imp 14631 89
+ 6149 1
= 14633 952
imp 14634 89
all 14635
imp 14636 89
imp 108 14637
imp 14632 14638
all 14639
= 14633 148
imp 14641 89
all 14642
imp 14643 89
imp 108 14644
imp 571 14645
all 14646
all 14647
spec 157 51 2312
spec 14648 168 14649
spec 14640 112 14650
spec 14628 112 14651
mp 2691 14652 10806
spec 92 112 2312
mp 4107 14653 14654
mp 14585 14622 14655
mp 14563 14580 14656
mp 14556 14559 14657
mp 538 2312 14658
* 1 14549
+ 14660 127
* 14661 264
+ 14662 5
= 14551 14663
spec 14521 14661 2312
s 548
* 14666 14517
+ 446 14667
* 1 14517
+ 14669 446
* 14670 506
+ 14671 17
= 14668 14672
s 13761
* 13168 590
+ 14675 5
* 14674 14676
+ 590 14677
* 1 14676
+ 14679 590
* 14680 13169
+ 14681 5
= 14678 14682
all 14683
s 13784
* 13203 17
+ 14686 5
* 14685 14687
+ 17 14688
* 1 14687
+ 14690 17
* 14691 13204
+ 14692 5
= 14689 14693
all 14694
all 14695
spec 533 263 2312
spec 14696 127 14697
spec 14684 5 14698
spec 14673 1 14699
mp 14664 14665 14700
intro 14701
mp 14523 14659 14702
intro 14703
mp 14526 2312 14704
= 13839 14531
imp 14706 89
all 14707
imp 14708 89
* 12368 1
= 14710 5
imp 14711 89
all 14712
imp 14713 89
+ 765 5
= 14715 12405
imp 14716 89
all 14717
imp 14718 89
imp 14719 89
imp 12404 14720
imp 14721 89
imp 14714 14722
imp 12412 14723
+ 14675 112
* 14465 14725
= 169 12414
imp 14727 89
all 14728
imp 14729 89
+ 12419 17
= 798 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14730 14736
imp 14737 89
* 12414 1
= 14739 5
imp 14740 89
all 14741
imp 14742 89
+ 798 5
= 14744 14731
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14730 14749
imp 14750 89
imp 14743 14751
imp 14738 14752
all 14753
= 169 12953
imp 14755 89
all 14756
imp 14757 89
+ 12958 17
= 1036 14759
imp 14760 89
all 14761
imp 14762 89
imp 14763 89
imp 14758 14764
imp 14765 89
* 12953 1
= 14767 5
imp 14768 89
all 14769
imp 14770 89
+ 1036 5
= 14772 14759
imp 14773 89
all 14774
imp 14775 89
imp 14776 89
imp 14758 14777
imp 14778 89
imp 14771 14779
imp 14766 14780
all 14781
all 14782
= 1179 540
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 538 14788
imp 14789 89
+ 1179 5
= 14791 540
imp 14792 89
all 14793
imp 14794 89
imp 14795 89
imp 538 14796
imp 14797 89
imp 552 14798
imp 14790 14799
all 14800
all 14801
all 14802
spec 566 590 2312
spec 14803 446 14804
spec 14783 5 14805
spec 14754 1 14806
spec 14724 14726 14807
mp 606 14808 2312
= 13839 14528
imp 14810 89
all 14811
imp 14812 89
* 848 597
s 14814
* 14815 127
s 14816
= 14710 14817
imp 14818 89
all 14819
imp 14820 89
* 14817 5
= 14710 14822
imp 14823 89
all 14824
imp 14825 89
imp 14821 14826
= 14739 17
imp 14828 89
all 14829
imp 14830 89
= 14739 69
imp 14832 89
all 14833
imp 14834 89
imp 14831 14835
all 14836
spec 346 14462 2312
spec 14837 14465 14838
spec 14827 14725 14839
= 7 590
imp 14841 89
all 14842
imp 14843 89
* 6 597
s 14845
* 14846 1
= 14847 14817
imp 14848 89
all 14849
imp 14850 89
imp 14844 14851
spec 14852 5 2312
mp 589 14853 2312
mp 14813 14840 14854
mp 14709 14809 14855
intro 14856
intro 14857
gen 14858
gen 14859
mp 14543 14705 14860
intro 14861
mp 14546 14552 14862
intro 14863
mp 14514 2312 14864
intro 14865
gen 14866
mp 14473 14496 14867
intro 14868
dne 14869
intro 14870
intro 14871
intro 14872
gen 14873
gen 14874
gen 14875
gen 14876
mp 630 14460 14877
intro 14878
mp 538 2312 2312
intro 14880
intro 14881
mp 546 2312 14882
intro 14883
dne 14884
mp 538 2312 14885
mp 544 2312 2312
intro 14887
intro 14888
mp 546 2312 14889
intro 14890
dne 14891
+ 590 17
= 14893 14497
imp 14894 89
all 14895
imp 14896 89
= 13761 17
imp 14898 89
all 14899
+ 13209 127
= 1552 14901
imp 14902 89
all 14903
imp 14904 89
* 8 13169
+ 14906 112
= 14893 14907
spec 14903 8 2312
* 18 13204
+ 14910 127
= 12879 14911
* 5 13169
+ 14913 112
subst 10084 590 14914 2312 10193
* 17 13204
+ 14916 127
+ 14917 1
= 14918 14911
* 13204 5
= 1 14920
refl 13761
law 14922
subst 14921 13761 17 2312 14923
subst 3164 17 13761 14924 3166
+ 14917 14920
= 14926 1
* 1 7333
+ 7852 112
+ 7334 14929
+ 5 14930
+ 7885 14931
+ 14928 14932
+ 1 14933
= 1 14911
= 14911 1
+ 7334 7852
+ 5 14937
+ 7885 14938
+ 14928 14939
+ 1 14940
+ 14941 112
+ 7355 6137
+ 17 14943
+ 7887 14944
+ 8617 14945
+ 5 14946
+ 14947 127
= 14948 1
+ 14940 112
+ 1 14950
+ 14946 127
+ 5 14952
= 14953 8
= 14952 1
+ 14939 112
+ 14928 14956
+ 14945 127
+ 8617 14958
+ 8617 1
= 14959 14960
= 14958 1
+ 14938 112
+ 7885 14963
+ 14944 127
+ 7887 14965
+ 7887 1
= 14966 14967
= 14965 1
+ 14937 112
+ 5 14970
+ 14943 127
+ 17 14972
= 14973 25
+ 14943 1
+ 6137 1
+ 7355 14976
= 14975 14977
+ 7492 5
+ 14979 1
+ 7492 8
= 14980 14981
all 14982
spec 23 7334 2312
spec 14983 7852 14984
spec 14978 112 14985
refl 14971
law 14987
subst 14974 14970 14930 14986 14988
+ 14944 1
+ 17 14975
= 14990 14991
+ 112 8
= 159 14993
all 14994
spec 23 5 2312
spec 14995 14937 14996
spec 14992 112 14997
subst 14969 14971 14931 14989 14998
refl 14964
law 15000
subst 14968 14963 14931 14999 15001
+ 14945 1
+ 7887 14990
= 15003 15004
+ 8033 5
+ 15006 1
+ 8033 8
= 15007 15008
all 15009
spec 23 7885 2312
spec 15010 14938 15011
spec 15005 112 15012
subst 14962 14964 14932 15002 15013
refl 14957
law 15015
subst 14961 14956 14932 15014 15016
+ 14946 1
+ 8617 15003
= 15018 15019
+ 8624 5
+ 15021 1
+ 8624 8
= 15022 15023
all 15024
spec 23 14928 2312
spec 15025 14939 15026
spec 15020 112 15027
subst 14955 14957 14933 15017 15028
refl 14951
law 15030
subst 14954 14950 14933 15029 15031
+ 14947 1
+ 5 15018
= 15033 15034
spec 23 1 2312
spec 22 14940 15036
spec 15035 112 15037
subst 14949 14951 14934 15032 15038
= 14911 10377
= 14910 1
+ 7333 446
+ 51 15042
* 13 15043
+ 5 17
+ 7325 590
+ 51 15046
* 15045 15047
= 15048 1
+ 14928 7885
+ 1 15050
+ 15051 14938
+ 8617 7887
+ 5 15053
+ 15054 14944
= 15055 1
+ 15050 14938
+ 1 15057
+ 15053 14944
+ 5 15059
= 15060 8
+ 15053 1
+ 8617 14967
= 15062 15063
spec 15025 7885 15026
spec 15064 14938 15065
refl 15058
law 15067
subst 15061 15057 14940 15066 15068
+ 15054 1
+ 5 15062
= 15070 15071
spec 22 15050 15036
spec 15072 14938 15073
subst 15056 15058 14941 15069 15074
* 1 15043
* 5 15043
+ 15076 15077
* 5 15047
* 17 15047
+ 15079 15080
= 15081 1
+ 15051 15077
+ 15054 15080
= 15084 15070
= 15080 1
* 5 15042
+ 4765 15087
* 17 51
* 17 15046
+ 15089 15090
= 15091 1
+ 5 15087
+ 17 15090
= 15094 25
+ 7325 1
* 17 15096
+ 7355 70
= 15097 15098
spec 8566 7333 8567
spec 15099 446 15100
refl 15093
law 15102
subst 15095 15087 14937 15101 15103
+ 1 15090
= 15091 15105
spec 53 5 2312
refl 15088
law 15108
subst 15106 4765 5 15107 15109
subst 15092 15093 14938 15104 15110
* 17 313
+ 15089 70
= 15112 15113
spec 8566 51 8567
spec 15114 15042 15115
subst 15086 15088 14938 15111 15116
refl 15083
law 15118
subst 15085 15077 14938 15117 15119
+ 1 15080
= 15081 15121
= 15079 1
* 1 15042
+ 52 15124
* 5 15046
+ 4765 15126
= 15127 1
+ 1 15124
+ 5 15126
= 15130 8
* 5 15096
+ 8617 59
= 15132 15133
spec 74 1 2312
spec 73 7333 15135
spec 15134 446 15136
refl 15129
law 15138
subst 15131 15124 15050 15137 15139
+ 1 15126
= 15127 15141
refl 15125
law 15143
subst 15142 52 1 3118 15144
subst 15128 15129 15051 15140 15145
* 5 313
+ 4765 59
= 15147 15148
spec 73 51 15135
spec 15149 15042 15150
subst 15123 15125 15051 15146 15151
refl 15078
law 15153
subst 15122 15076 15051 15152 15154
subst 15082 15083 15052 15120 15155
* 15045 1
+ 59 70
= 15157 15158
spec 80 1 2312
spec 79 5 15160
spec 15159 15043 15161
subst 15049 15078 15052 15156 15162
subst 15049 15052 14941 15075 15163
* 13 13169
* 15045 13204
= 15166 15157
= 13204 1
+ 15042 51
+ 15046 51
= 15170 1
+ 7333 5871
+ 7325 313
+ 51 15096
= 15173 15174
+ 7357 8
+ 7357 1
+ 5 15177
= 15176 15178
all 15179
spec 34 7333 2312
spec 15180 51 15181
spec 15175 446 15182
+ 7333 5901
+ 7325 5766
= 15185 15096
refl 15184
law 15187
subst 15186 5901 5871 5904 15188
+ 15046 1
+ 7325 1030
= 15190 15191
+ 7357 5
+ 15193 1
= 15194 15176
all 15195
spec 23 7333 2312
spec 15196 446 15197
spec 15192 51 15198
subst 15171 15184 15172 15189 15199
subst 15171 15172 15043 15183 15200
s 15042
= 1 15170
+ 15042 0
s 15204
+ 15046 0
s 15206
= 15207 193
add0 15042
law 15209
refl 15205
law 15211
subst 15208 15204 15042 15210 15212
addS 15042 0
law 15214
subst 15171 15205 15202 15213 15215
refl 15169
law 15217
subst 15203 15169 15202 15216 15218
= 13204 193
= 13203 1
* 2614 446
* 5871 590
= 15223 1
+ 446 7333
spec 5902 7333 5903
+ 14590 7333
* 51 590
+ 15228 7325
+ 1 7325
= 15229 15230
spec 56 446 2312
refl 15227
law 15233
subst 15231 14590 446 15232 15234
= 8573 8575
spec 6227 127 6228
spec 15236 446 15237
subst 15224 15227 15225 15235 15238
subst 15224 15225 15042 15226 15239
= 13203 6192
= 638 1
+ 127 51
spec 9026 51 9027
= 1 5901
= 5901 1
s 4634
= 5908 193
add0 127
law 15249
refl 15247
law 15251
subst 15248 4634 127 15250 15252
addS 127 0
law 15254
subst 15246 15247 636 15253 15255
refl 15243
law 15257
subst 15245 15243 636 15256 15258
subst 15242 15243 2614 15244 15259
refl 13168
law 15261
subst 15241 636 2614 15260 15262
subst 15221 15222 15042 15240 15263
refl 13169
law 15265
subst 15220 13168 15042 15264 15266
subst 15168 15202 15169 15219 15267
subst 15168 15169 15043 15201 15268
refl 15165
law 15270
subst 15167 13169 15043 15269 15271
= 14910 13209
spec 14442 1 14443
refl 14906
law 15275
subst 15273 8 13 15274 15276
subst 15041 15165 15044 15272 15277
subst 15041 15044 14941 15164 15278
refl 14907
law 15280
subst 15040 14906 14941 15279 15281
subst 14936 14942 14934 15039 15282
subst 14935 14907 14934 15283 15281
+ 14931 15051
+ 6137 127
+ 7355 15286
+ 17 15287
+ 15288 15054
= 15289 1
+ 7885 14930
+ 14928 15291
+ 1 15292
+ 5 15293
+ 7887 15287
+ 8617 15295
+ 5 15296
+ 17 15297
= 15298 1
+ 5 15292
+ 1 15300
+ 17 15296
+ 5 15302
= 15303 8
= 15302 1
+ 5 15291
+ 14928 15306
+ 17 15295
+ 8617 15308
= 15309 14960
+ 17 14967
+ 7887 25
= 15311 15312
+ 5 113
= 14993 15314
all 15315
spec 34 5 2312
spec 15316 7885 15317
spec 15313 14930 15318
refl 15307
law 15320
subst 15310 15306 14932 15319 15321
+ 17 14960
+ 8617 25
= 15323 15324
spec 15316 14928 15317
spec 15325 15291 15326
subst 15305 15307 14933 15322 15327
refl 15301
law 15329
subst 15304 15300 14933 15328 15330
spec 15316 1 15317
spec 32 15292 15332
subst 15299 15301 14934 15331 15333
+ 14930 15051
+ 5 15335
+ 15287 15054
+ 17 15337
= 15338 25
= 15337 1
+ 7885 14929
+ 14928 15341
+ 1 15342
+ 7334 15343
+ 7887 15286
+ 8617 15345
+ 5 15346
+ 7355 15347
= 15348 1
+ 7334 15342
+ 1 15350
+ 7355 15346
+ 5 15352
= 15353 8
= 15352 1
+ 7334 15341
+ 14928 15356
+ 7355 15345
+ 8617 15358
= 15359 14960
+ 7355 14967
+ 7355 1
+ 7887 15362
= 15361 15363
+ 7492 1
+ 5 15365
= 14981 15366
all 15367
spec 34 7334 2312
spec 15368 7885 15369
spec 15364 14929 15370
refl 15357
law 15372
subst 15360 15356 15291 15371 15373
+ 7355 14960
+ 8617 15362
= 15375 15376
spec 15368 14928 15369
spec 15377 15341 15378
subst 15355 15357 15292 15374 15379
refl 15351
law 15381
subst 15354 15350 15292 15380 15382
+ 7355 8
+ 5 15362
= 15384 15385
spec 15368 1 15369
spec 15386 15342 15387
subst 15349 15351 15293 15383 15388
+ 14929 15051
+ 7334 15390
+ 15286 15054
+ 7355 15392
= 15393 15362
= 15392 1
+ 7885 112
+ 14928 15396
+ 1 15397
+ 7852 15398
+ 7887 127
+ 8617 15400
+ 5 15401
+ 6137 15402
= 15403 1
+ 7852 15397
+ 1 15405
+ 6137 15401
+ 5 15407
= 15408 8
= 15407 1
+ 7852 15396
+ 14928 15411
+ 6137 15400
+ 8617 15413
= 15414 14960
+ 6137 14967
+ 7887 14976
= 15416 15417
+ 6257 8
+ 5 6273
= 15419 15420
all 15421
spec 34 7852 2312
spec 15422 7885 15423
spec 15418 112 15424
refl 15412
law 15426
subst 15415 15411 15341 15425 15427
+ 6137 14960
+ 8617 14976
= 15429 15430
spec 15422 14928 15423
spec 15431 15396 15432
subst 15410 15412 15342 15428 15433
refl 15406
law 15435
subst 15409 15405 15342 15434 15436
+ 6137 8
+ 5 14976
= 15438 15439
spec 15422 1 15423
spec 15440 15397 15441
subst 15404 15406 15343 15437 15442
+ 112 15051
+ 7852 15444
+ 127 15054
+ 6137 15446
= 15447 14976
= 15446 1
+ 112 15050
+ 1 15450
+ 127 15053
+ 5 15452
= 15453 8
= 15452 1
+ 112 7885
+ 14928 15456
+ 127 7887
+ 8617 15458
= 15459 14960
= 128 10377
spec 15 112 2312
spec 15461 7885 15462
refl 15457
law 15464
subst 15460 15456 15396 15463 15465
+ 127 14960
+ 8617 128
= 15467 15468
+ 446 8
+ 5 3269
= 15470 15471
all 15472
spec 34 112 2312
spec 15473 14928 15474
spec 15469 7885 15475
subst 15455 15457 15397 15466 15476
refl 15451
law 15478
subst 15454 15450 15397 15477 15479
+ 5 128
= 6301 15481
spec 15473 1 15474
spec 15482 15050 15483
subst 15449 15451 15398 15480 15484
refl 15445
law 15486
subst 15448 15444 15398 15485 15487
+ 15286 1
+ 6137 128
= 15489 15490
+ 6257 5
+ 15492 1
= 15493 15419
all 15494
spec 23 7852 2312
spec 15495 112 15496
spec 15491 15051 15497
subst 15395 15445 15399 15488 15498
subst 15395 15399 15343 15443 15499
refl 15391
law 15501
subst 15394 15390 15343 15500 15502
+ 15287 1
+ 7355 15489
= 15504 15505
spec 14983 14929 14984
spec 15506 15051 15507
subst 15340 15391 15344 15503 15508
subst 15340 15344 15293 15389 15509
refl 15336
law 15511
subst 15339 15335 15293 15510 15512
+ 15288 1
+ 17 15504
= 15514 15515
spec 14995 14930 14996
spec 15516 15051 15517
subst 15290 15336 15294 15513 15518
subst 15290 15294 14934 15334 15519
+ 14931 13761
+ 15288 14920
= 15522 15514
= 14920 1
* 15043 1
* 15047 5
= 15526 1
* 15042 1
+ 55 15528
* 15046 5
+ 244 15530
= 15531 1
+ 1 15528
+ 5 15530
= 15534 8
= 15530 1
* 7333 1
+ 15537 7894
* 7325 5
+ 15539 7896
= 15540 1
+ 14928 7894
+ 8617 7896
= 15543 14960
refl 15542
law 15545
subst 15544 7894 7885 7900 15546
= 15540 8582
= 15539 1
* 127 7885
* 446 7887
= 15551 1
* 7936 446
* 7852 1
* 5 7894
= 15554 15555
spec 85 127 7891
spec 15556 446 15557
* 7835 446
* 7816 590
= 15560 6192
= 7894 7885
spec 66 127 2312
spec 15562 1 15563
refl 15559
law 15565
subst 15561 7835 7936 15564 15566
= 1 15560
spec 8284 1 8285
spec 7819 446 15569
subst 15568 15559 15550 15570 15566
subst 15552 15559 15553 15567 15571
subst 15552 15553 14928 15558 15572
* 127 7894
* 446 7896
= 15575 7894
refl 15574
law 15577
subst 15576 7894 7885 7900 15578
spec 8791 1 8792
subst 15549 15574 15550 15579 15580
subst 15549 15550 14928 15573 15581
refl 15538
law 15583
subst 15548 15537 14928 15582 15584
subst 15541 15542 15050 15547 15585
* 15046 1
+ 8789 6191
= 15587 15588
* 15193 1
+ 8815 59
= 15590 15591
all 15592
spec 80 7333 2312
spec 15593 446 15594
spec 15589 1 15595
subst 15536 15538 15050 15586 15596
refl 15533
law 15598
subst 15535 15528 15050 15597 15599
+ 1 15530
= 15531 15601
refl 15529
law 15603
subst 15602 55 1 3120 15604
subst 15532 15533 15051 15600 15605
* 15047 1
+ 55 15587
= 15607 15608
spec 6227 15042 6228
spec 15609 1 15610
subst 15527 15529 15051 15606 15611
= 14920 64
subst 15613 13169 15043 15269 14923
subst 15524 15525 15051 15612 15614
refl 15521
law 15616
subst 15523 13761 15051 15615 15617
+ 1 14920
= 14926 15619
= 14917 1
= 14917 10377
= 14916 1
= 14916 70
refl 14913
law 15625
subst 15624 13169 15043 15269 15626
subst 15623 15077 14938 15117 15627
refl 14914
law 15629
subst 15622 14913 14938 15628 15630
subst 15621 14963 14931 14999 15631
+ 14914 13761
refl 15633
law 15634
subst 15620 14914 14931 15632 15635
subst 14927 15521 15285 15618 15636
subst 14927 15285 14934 15520 15637
subst 14927 14934 14907 15284 15638
subst 14919 13761 17 14925 15639
subst 14912 14914 590 14915 15640
mp 14908 14909 15641
intro 15642
mp 14905 2312 15643
intro 15644
gen 15645
mp 14900 2312 15646
intro 15647
dne 15648
mp 14897 2312 15649
intro 15650
gen 15651
mp 543 14892 15652
intro 15653
dne 15654
mp 557 14886 15655
intro 15656
intro 15657
intro 15658
gen 15659
gen 15660
gen 15661
gen 15662
gen 15663
mp 567 14879 15664
intro 15665
+ 10077 17
* 741 15667
+ 112 15668
= 15669 1
* 1 8095
* 112 112
* 17 15672
* 1 15673
+ 17 8095
+ 5 15675
+ 15674 15676
+ 15671 15677
+ 7321 15678
+ 64 15679
* 5 15667
+ 15681 112
* 15682 636
+ 15683 17
= 1 15684
= 15684 1
+ 15674 15675
+ 15671 15687
+ 7321 15688
+ 64 15689
+ 15690 5
* 112 127
* 5 15692
* 127 127
* 112 15694
* 5 15695
+ 112 15692
+ 15696 15697
+ 15693 15698
+ 7368 15699
+ 8032 15700
+ 15701 17
= 15702 1
+ 15689 5
+ 64 15704
+ 15700 17
+ 8032 15706
= 15707 8119
= 15706 1
+ 15688 5
+ 7321 15710
+ 15699 17
+ 7368 15712
= 15713 7397
= 15712 1
+ 15687 5
+ 15671 15716
+ 15698 17
+ 15693 15718
+ 15693 1
= 15719 15720
= 15718 1
+ 15675 5
+ 15674 15723
+ 15697 17
+ 15696 15725
+ 15696 1
= 15726 15727
= 15725 1
+ 5 8095
+ 17 15730
+ 112 25
+ 17 113
= 15732 15733
all 15482
spec 34 17 2312
spec 15735 5 15736
spec 15734 8095 15737
+ 17 8096
+ 15692 17
+ 112 15740
= 15741 113
+ 15692 1
+ 1 15692
= 15743 15744
spec 15 8095 2312
spec 15745 5 15746
refl 15739
law 15748
subst 15742 8096 15730 15747 15749
+ 15697 1
+ 112 15743
= 15751 15752
spec 6303 8095 6304
spec 15753 5 15754
subst 15729 15739 15731 15750 15755
subst 15729 15731 15676 15738 15756
refl 15724
law 15758
subst 15728 15723 15676 15757 15759
+ 15698 1
+ 15696 15751
= 15761 15762
* 446 446
* 127 15764
* 17 15765
+ 15766 5
+ 15767 1
+ 15766 8
= 15768 15769
all 15770
spec 23 15674 2312
spec 15771 15675 15772
spec 15763 5 15773
subst 15722 15724 15677 15760 15774
refl 15717
law 15776
subst 15721 15716 15677 15775 15777
+ 15699 1
+ 15693 15761
= 15779 15780
* 17 7333
+ 15782 5
+ 15783 1
+ 15782 8
= 15784 15785
all 15786
spec 23 15671 2312
spec 15787 15687 15788
spec 15781 5 15789
subst 15715 15717 15678 15778 15790
refl 15711
law 15792
subst 15714 15710 15678 15791 15793
+ 15700 1
+ 7368 15779
= 15795 15796
spec 7773 15688 7774
spec 15797 5 15798
subst 15709 15711 15679 15794 15799
refl 15705
law 15801
subst 15708 15704 15679 15800 15802
+ 15701 1
+ 8032 15795
= 15804 15805
spec 9046 15689 9047
spec 15806 5 15807
subst 15703 15705 15680 15803 15808
= 15684 42
= 15683 1
+ 15671 17
+ 64 15812
* 15813 2043
+ 15693 112
+ 8032 15815
* 15816 2614
= 15817 1
+ 64 7321
+ 15819 15688
+ 8032 7368
+ 15821 1
+ 8032 7397
= 15822 15823
spec 9046 7321 9047
spec 15824 15688 15825
* 64 2043
* 15812 2043
+ 15827 15828
* 8032 2614
* 15815 2614
+ 15830 15831
= 15832 1
+ 15819 15828
+ 15821 15831
= 15835 15822
= 15831 1
+ 15671 15674
+ 15838 15675
+ 15693 15696
+ 15840 1
+ 15693 15727
= 15841 15842
spec 15787 15674 15788
spec 15843 15675 15844
* 15671 2043
* 17 2043
+ 15846 15847
* 15693 2614
* 112 2614
+ 15849 15850
= 15851 1
+ 15838 15847
+ 15840 15850
= 15854 15841
= 15850 1
+ 15089 8095
* 112 51
+ 15858 15692
= 15859 15744
spec 53 17 2312
refl 15857
law 15862
subst 15860 15089 17 15861 15863
* 112 313
+ 15858 335
= 15865 15866
* 127 8
* 127 5
+ 15869 7835
= 15868 15870
all 15871
spec 74 17 2312
spec 15872 51 15873
spec 15867 112 15874
subst 15856 15857 15675 15864 15875
refl 15853
law 15877
subst 15855 15847 15675 15876 15878
+ 1 15850
= 15851 15880
= 15849 1
* 15671 51
* 15671 112
+ 15883 15884
* 15693 51
* 15693 127
+ 15886 15887
= 15888 1
+ 15671 15884
+ 15693 15887
= 15891 15720
= 15887 1
* 8095 112
* 1 15894
* 15692 127
* 5 15896
= 15897 59
* 15692 1
* 112 7835
= 15899 15900
* 15869 1
* 127 59
= 15902 15903
all 15904
spec 86 17 2312
spec 15905 112 15906
spec 15901 112 15907
refl 15895
law 15909
subst 15898 15894 15673 15908 15910
* 15693 1
* 5 15899
= 15912 15913
spec 85 8095 7891
spec 15914 112 15915
subst 15893 15895 15674 15911 15916
refl 15890
law 15918
subst 15892 15884 15674 15917 15919
+ 1 15887
= 15888 15921
spec 53 15671 2312
refl 15885
law 15924
subst 15922 15883 15671 15923 15925
subst 15889 15890 15838 15920 15926
* 15693 313
+ 15886 15912
= 15928 15929
* 15782 8
* 15782 5
* 15782 1
+ 15932 15933
= 15931 15934
all 15935
spec 74 15671 2312
spec 15936 51 15937
spec 15930 112 15938
subst 15882 15885 15838 15927 15939
refl 15848
law 15941
subst 15881 15846 15838 15940 15942
subst 15852 15853 15839 15879 15943
* 15815 1
+ 15912 335
= 15945 15946
* 15783 1
+ 15933 59
= 15948 15949
all 15950
spec 80 15671 2312
spec 15951 17 15952
spec 15947 2043 15953
subst 15837 15848 15839 15944 15954
subst 15837 15839 15688 15845 15955
refl 15834
law 15957
subst 15836 15828 15688 15956 15958
+ 1 15831
= 15832 15960
= 15830 1
* 64 51
+ 15963 8038
* 8032 51
+ 15965 8041
= 15966 1
+ 64 8038
+ 8032 8041
= 15969 8119
refl 15968
law 15971
subst 15970 8038 7321 8087 15972
+ 1 8041
= 15966 15974
spec 53 64 2312
refl 15964
law 15977
subst 15975 15963 64 15976 15978
subst 15967 15968 15819 15973 15979
* 8032 313
+ 15965 8083
= 15981 15982
spec 9006 51 9007
spec 15983 112 15984
subst 15962 15964 15819 15980 15985
refl 15829
law 15987
subst 15961 15827 15819 15986 15988
subst 15833 15834 15820 15959 15989
* 15816 1
+ 8083 15945
= 15991 15992
spec 8101 15812 8102
spec 15993 2043 15994
subst 15818 15829 15820 15990 15995
subst 15818 15820 15690 15826 15996
* 15813 380
* 15816 636
= 15999 15991
= 636 1
+ 112 51
spec 15461 51 15462
= 1 15243
= 15243 1
s 4577
= 15247 193
add0 112
law 16008
refl 16006
law 16010
subst 16007 4577 112 16009 16011
addS 112 0
law 16013
subst 16005 16006 380 16012 16014
refl 16002
law 16016
subst 16004 16002 380 16015 16017
subst 16001 16002 2043 16003 16018
refl 15998
law 16020
subst 16000 380 2043 16019 16021
* 1 636
= 15683 16023
= 15682 1
+ 64 15671
+ 16026 17
+ 8032 15693
+ 16028 1
+ 8032 15720
= 16029 16030
spec 9046 15671 9047
spec 16031 17 16032
= 15682 12879
= 15681 1
* 1 15730
* 5 25
+ 8032 59
= 16037 16038
spec 73 5 15135
spec 16039 8095 16040
= 15681 59
= 15667 1
= 15667 42
= 7835 7936
spec 66 112 2312
spec 16045 17 16046
refl 523
law 16048
subst 16044 430 8095 16047 16049
subst 16043 8096 15730 15747 16050
refl 526
law 16052
subst 16042 523 15730 16051 16053
subst 16035 16036 16026 16041 16054
refl 527
law 16056
subst 16034 526 16026 16055 16057
subst 16025 16027 15813 16033 16058
refl 528
law 16060
subst 16024 527 15813 16059 16061
subst 15811 15998 15814 16022 16062
subst 15811 15814 15690 15997 16063
refl 529
law 16065
subst 15810 528 15690 16064 16066
subst 15686 15691 15680 15809 16067
subst 15685 529 15680 16068 16066
+ 15674 15730
+ 15671 16070
+ 7321 16071
+ 64 16072
+ 17 16073
+ 17 15692
+ 15696 16075
+ 15693 16076
+ 7368 16077
+ 8032 16078
+ 112 16079
= 16080 1
+ 17 16072
+ 64 16082
+ 112 16078
+ 8032 16084
= 16085 8119
= 16084 1
+ 17 16071
+ 7321 16088
+ 112 16077
+ 7368 16090
= 16091 7397
= 16090 1
+ 17 16070
+ 15671 16094
+ 112 16076
+ 15693 16096
= 16097 15720
= 16096 1
+ 15674 15731
+ 112 16075
+ 15696 16101
= 16102 15727
refl 16100
law 16104
subst 16103 15731 15676 15738 16105
+ 112 15727
+ 15696 113
= 16107 16108
spec 15735 15674 15736
spec 16109 15730 16110
subst 16099 16100 15677 16106 16111
refl 16095
law 16113
subst 16098 16094 15677 16112 16114
+ 112 15720
+ 15693 113
= 16116 16117
spec 15735 15671 15736
spec 16118 16070 16119
subst 16093 16095 15678 16115 16120
refl 16089
law 16122
subst 16092 16088 15678 16121 16123
+ 112 7397
+ 7368 113
= 16125 16126
spec 15735 7321 15736
spec 16127 16071 16128
subst 16087 16089 15679 16124 16129
refl 16083
law 16131
subst 16086 16082 15679 16130 16132
+ 112 8119
+ 8032 113
= 16134 16135
spec 15735 64 15736
spec 16136 16072 16137
subst 16081 16083 15680 16133 16138
= 15669 113
= 15668 1
+ 1 6247
+ 51 16142
* 16143 15730
+ 5 7331
+ 51 16145
* 16146 16075
= 16147 1
+ 7321 15838
+ 64 16149
+ 15730 16150
+ 7368 15840
+ 8032 16152
+ 16075 16153
= 16154 1
+ 15674 8095
+ 15671 16156
+ 7321 16157
+ 64 16158
+ 5 16159
+ 15696 15692
+ 15693 16161
+ 7368 16162
+ 8032 16163
+ 17 16164
= 16165 1
+ 5 16158
+ 64 16167
+ 17 16163
+ 8032 16169
= 16170 8119
= 16169 1
+ 5 16157
+ 7321 16173
+ 17 16162
+ 7368 16175
= 16176 7397
= 16175 1
+ 5 16156
+ 15671 16179
+ 17 16161
+ 15693 16181
= 16182 15720
+ 17 15727
+ 15696 25
= 16184 16185
spec 15316 15674 15317
spec 16186 8095 16187
refl 16180
law 16189
subst 16183 16179 16070 16188 16190
+ 17 15720
+ 15693 25
= 16192 16193
spec 15316 15671 15317
spec 16194 16156 16195
subst 16178 16180 16071 16191 16196
refl 16174
law 16198
subst 16177 16173 16071 16197 16199
+ 17 7397
+ 7368 25
= 16201 16202
spec 15316 7321 15317
spec 16203 16157 16204
subst 16172 16174 16072 16200 16205
refl 16168
law 16207
subst 16171 16167 16072 16206 16208
+ 17 8119
+ 8032 25
= 16210 16211
spec 15316 64 15317
spec 16212 16158 16213
subst 16166 16168 16073 16209 16214
+ 8095 16150
+ 5 16216
+ 15692 16153
+ 17 16218
= 16219 25
= 16218 1
+ 8095 16149
+ 64 16222
+ 15692 16152
+ 8032 16224
= 16225 8119
= 16224 1
+ 8095 15838
+ 7321 16228
+ 15692 15840
+ 7368 16230
= 16231 7397
= 16230 1
+ 8095 15674
+ 15671 16234
+ 15692 15696
+ 15693 16236
= 16237 15720
spec 15745 15674 15746
refl 16235
law 16240
subst 16238 16234 16156 16239 16241
+ 15692 15720
+ 15693 15743
= 16243 16244
+ 7333 8
+ 7333 1
+ 5 16247
= 16246 16248
all 16249
spec 34 8095 2312
spec 16250 15671 16251
spec 16245 15674 16252
subst 16233 16235 16157 16242 16253
refl 16229
law 16255
subst 16232 16228 16157 16254 16256
+ 15692 7397
+ 7368 15743
= 16258 16259
spec 16250 7321 16251
spec 16260 15838 16261
subst 16227 16229 16158 16257 16262
refl 16223
law 16264
subst 16226 16222 16158 16263 16265
+ 15692 8119
+ 8032 15743
= 16267 16268
spec 16250 64 16251
spec 16269 16149 16270
subst 16221 16223 16159 16266 16271
refl 16217
law 16273
subst 16220 16216 16159 16272 16274
+ 16075 1
+ 17 15743
= 16276 16277
spec 14995 8095 14996
spec 16278 16150 16279
subst 16155 16217 16160 16275 16280
subst 16155 16160 16073 16215 16281
* 51 15730
* 16142 15730
+ 16283 16284
* 51 16075
* 16145 16075
+ 16286 16287
= 16288 1
+ 15730 16284
+ 16075 16287
= 16291 16276
= 16287 1
+ 7321 15674
+ 16026 16294
+ 7368 15696
+ 16028 16296
= 16297 1
+ 15671 16294
+ 64 16299
+ 15693 16296
+ 8032 16301
= 16302 8119
+ 15693 7397
+ 7368 15720
= 16304 16305
+ 15782 1
+ 5 16307
= 15785 16308
all 16309
spec 34 15671 2312
spec 16310 7321 16311
spec 16306 15674 16312
refl 16300
law 16314
subst 16303 16299 16149 16313 16315
spec 16031 16294 16032
subst 16298 16300 16150 16316 16317
* 6247 15730
+ 16036 16319
* 5 16075
* 7331 16075
+ 16321 16322
= 16323 1
+ 16026 16319
+ 16028 16322
= 16326 16029
= 16322 1
* 6247 5
* 6247 8095
+ 16329 16330
* 7331 17
* 7331 15692
+ 16332 16333
= 16334 1
+ 7321 16330
+ 7368 16333
= 16337 7397
= 16333 1
* 112 8095
* 1 16340
* 127 15692
* 5 16342
= 16343 59
= 16342 1
* 430 112
* 10077 127
= 16347 7936
refl 16346
law 16349
subst 16348 430 8095 16047 16350
= 1 16347
* 10077 1
* 127 335
= 16353 16354
spec 7820 17 7821
spec 16355 112 16356
subst 16352 16346 16340 16357 16350
subst 16345 16346 15894 16351 16358
subst 16345 15894 15673 15908 16359
refl 16341
law 16361
subst 16344 16340 15673 16360 16362
* 7331 1
* 5 7835
= 16364 16365
spec 85 112 7891
spec 16366 8095 16367
subst 16339 16341 15674 16363 16368
refl 16336
law 16370
subst 16338 16330 15674 16369 16371
+ 1 16333
= 16334 16373
= 16332 1
* 1 148
* 5 146
= 16377 59
spec 16045 5 16046
refl 16376
law 16380
subst 16378 148 7320 16379 16381
spec 16366 5 16367
subst 16375 16376 7321 16382 16383
refl 16331
law 16385
subst 16374 16329 7321 16384 16386
subst 16335 16336 16294 16372 16387
* 7331 25
+ 16332 16364
= 16389 16390
* 6136 8
* 6136 5
* 6136 1
+ 16393 16394
= 16392 16395
all 16396
spec 74 6247 2312
spec 16397 5 16398
spec 16391 8095 16399
subst 16328 16331 16294 16388 16400
refl 16325
law 16402
subst 16327 16319 16294 16401 16403
+ 1 16322
= 16323 16405
refl 16320
law 16407
subst 16406 16036 16026 16041 16408
subst 16324 16325 16295 16404 16409
* 16145 1
+ 59 16364
= 16411 16412
spec 79 6247 15160
spec 16413 15730 16414
subst 16293 16320 16295 16410 16415
subst 16293 16295 16150 16318 16416
refl 16290
law 16418
subst 16292 16284 16150 16417 16419
+ 1 16287
= 16288 16421
= 16286 1
* 51 8095
+ 244 16424
* 51 15692
+ 6149 16426
= 16427 1
+ 5 16424
+ 17 16426
= 16430 25
spec 56 8095 2312
refl 16429
law 16433
subst 16431 16424 8095 16432 16434
+ 1 16426
= 16427 16436
refl 16425
law 16438
subst 16437 244 5 8190 16439
subst 16428 16429 15730 16435 16440
* 51 25
+ 6149 55
= 16442 16443
spec 8013 5 8014
spec 16444 8095 16445
subst 16423 16425 15730 16441 16446
refl 16285
law 16448
subst 16422 16283 15730 16447 16449
subst 16289 16290 16151 16420 16450
* 16146 1
+ 55 16411
= 16452 16453
spec 6227 16142 6228
spec 16454 15730 16455
subst 16148 16285 16151 16451 16456
subst 16148 16151 16073 16282 16457
* 16143 523
* 16146 15667
= 16460 16452
refl 16459
law 16462
subst 16461 523 15730 16051 16463
* 1 15667
= 15668 16465
= 741 1
+ 16142 51
+ 16145 51
= 16469 1
+ 51 6247
+ 1 16471
+ 5 313
= 16473 5798
spec 34 1 2312
spec 33 51 16475
spec 16474 6247 16476
+ 6247 51
+ 1 16478
+ 7331 51
+ 5 16480
= 16481 8
+ 7331 1
+ 1 7331
= 16483 16484
spec 15 6247 2312
spec 16485 51 16486
refl 16479
law 16488
subst 16482 16478 16471 16487 16489
+ 16145 1
+ 5 16483
= 16491 16492
spec 22 6247 15036
spec 16493 51 16494
subst 16470 16479 16472 16490 16495
subst 16470 16472 16143 16477 16496
s 16142
= 1 16469
+ 16142 0
s 16500
+ 16145 0
s 16502
= 16503 193
add0 16142
law 16505
refl 16501
law 16507
subst 16504 16500 16142 16506 16508
addS 16142 0
law 16510
subst 16470 16501 16498 16509 16511
refl 16468
law 16513
subst 16499 16468 16498 16512 16514
= 741 193
= 643 1
* 2043 1
* 2614 5
= 16519 1
+ 55 335
+ 244 15869
= 16522 1
+ 1 335
+ 5 15869
= 16525 8
spec 16045 1 16046
refl 16524
law 16528
subst 16526 335 6247 16527 16529
+ 1 15869
= 16522 16531
refl 16521
law 16533
subst 16532 55 1 3120 16534
subst 16523 16524 16142 16530 16535
* 2614 1
+ 55 7835
= 16537 16538
spec 6227 112 6228
spec 16539 1 16540
subst 16520 16521 16142 16536 16541
= 643 64
refl 385
law 16544
subst 16543 380 2043 16019 16545
subst 16517 16518 16142 16542 16546
refl 522
law 16548
subst 16516 385 16142 16547 16549
subst 16467 16498 16468 16515 16550
subst 16467 16468 16143 16497 16551
refl 524
law 16553
subst 16466 522 16143 16552 16554
subst 16141 16459 16144 16464 16555
subst 16141 16144 16073 16458 16556
refl 525
law 16558
subst 16140 524 16073 16557 16559
subst 15670 16074 15680 16139 16560
subst 15670 15680 529 16069 16561
gen 16562
gen 16563
gen 16564
gen 16565
mp 534 15666 16566
intro 16567
imp 501 14469
all 16569
imp 16570 89
all 16571
imp 16572 89
imp 204 16573
all 16574
spec 16574 1 2312
spec 92 1 2312
mp 92 16576 16577
intro 16578
imp 384 14469
all 16580
imp 16581 89
all 16582
imp 16583 89
imp 234 16584
imp 16574 16585
all 16586
imp 1985 512
all 16588
imp 16589 89
all 16590
imp 16591 89
imp 97 16592
ind 16574
* 6 112
s 16595
* 16596 1
* 264 0
s 16598
= 16597 16599
imp 16600 89
all 16601
imp 16602 89
imp 1985 16603
all 16604
spec 16590 0 2312
spec 181 1 2312
imp 97 186
imp 262 16608
all 9401
spec 125 193 2312
spec 16610 0 16611
spec 16609 1 16612
mp 1985 16613 2312
spec 97 1 2312
mp 97 16614 16615
mp 180 16607 16616
intro 16617
dne 16618
intro 16619
gen 16620
mp 16605 16606 16621
intro 16622
intro 16623
mp 16593 16594 16624
spec 13720 5 13721
mp 102 16626 13723
mp 234 16627 2312
mp 204 2312 16628
* 13204 17
s 16630
= 14479 16631
imp 16632 89
all 16633
imp 16634 89
imp 4358 16635
all 16636
imp 16637 89
all 16638
imp 16639 89
* 462 5
= 16641 14674
imp 16642 89
all 16643
imp 16644 89
imp 16645 89
all 16646
* 592 5
= 16648 14685
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
all 16653
imp 16654 89
imp 4284 16655
imp 4107 16656
imp 13202 16657
imp 13195 16658
imp 12764 13252
imp 326 16660
all 16661
* 760 5
s 14710
= 16663 16664
imp 16665 89
all 16666
imp 16667 89
imp 16668 89
all 16669
imp 16670 89
imp 234 16671
imp 13333 16672
imp 16662 16673
imp 13248 16674
all 16675
= 313 597
imp 16677 89
all 16678
imp 16679 89
= 59 765
imp 16681 89
all 16682
imp 16683 89
imp 445 16684
imp 326 16685
all 16686
* 793 5
* 12488 1
s 16689
= 16688 16690
imp 16691 89
all 16692
imp 16693 89
imp 16694 89
all 16695
imp 16696 89
imp 234 16697
imp 457 16698
imp 16687 16699
imp 16680 16700
all 16701
all 16702
spec 478 112 2312
spec 16703 17 16704
spec 16676 17 16705
spec 16659 5 16706
mp 441 16707 2312
mp 453 16708 2312
spec 92 17 2312
mp 4051 16709 16710
mp 815 16711 2312
= 7 638
imp 16713 89
all 16714
imp 16715 89
* 14815 17
s 16717
= 14847 16718
imp 16719 89
all 16720
imp 16721 89
imp 16716 16722
all 16723
imp 16724 89
all 16725
imp 16726 89
= 7 848
imp 16728 89
all 16729
imp 16730 89
* 13473 1
* 13504 17
s 16733
= 16732 16734
imp 16735 89
all 16736
imp 16737 89
imp 16731 16738
all 16739
imp 16740 89
all 16741
imp 16742 89
* 127 16718
+ 16744 17
* 14815 16745
s 16746
= 14847 16747
imp 16748 89
all 16749
imp 16750 89
imp 16716 16751
all 16752
* 17 14674
+ 16754 1
spec 16741 16755 2312
* 793 1
= 16757 5
imp 16758 89
all 16759
imp 16760 89
s 14920
* 14528 16762
* 112 16762
+ 16764 5
* 13204 16765
s 16766
= 1 16747
* 14815 1
s 16769
* 127 16770
+ 16771 1
* 14815 16772
s 16773
* 14817 16770
= 16774 16775
* 13504 1
s 16777
* 5 16778
+ 16779 1
* 13504 16780
s 16781
* 13504 5
s 16783
* 16784 16778
= 16782 16785
all 16786
spec 489 13204 2312
spec 16787 112 16788
spec 16776 5 16789
refl 16767
law 16791
subst 16768 16767 16763 16790 16792
imp 4359 89
* 14817 16718
= 14847 16795
imp 16796 89
all 16797
imp 16798 89
* 13504 446
s 16800
= 16757 16801
imp 16802 89
all 16803
imp 16804 89
* 16801 5
= 16757 16806
imp 16807 89
all 16808
imp 16809 89
imp 16805 16810
= 14767 17
imp 16812 89
all 16813
imp 16814 89
= 14767 69
imp 16816 89
all 16817
imp 16818 89
imp 16815 16819
all 16820
* 193 590
s 16822
spec 346 16823 2312
spec 16821 14528 16824
spec 16811 16762 16825
= 7 446
imp 16827 89
all 16828
imp 16829 89
= 16732 16801
imp 16831 89
all 16832
imp 16833 89
imp 14844 16834
spec 16835 1 2312
spec 210 1 2312
spec 209 127 16837
spec 349 1 2312
spec 348 127 16839
mp 16716 16840 2312
mp 3158 16838 16841
mp 16794 16842 2312
mp 16830 16836 16843
mp 14851 16826 16844
mp 16799 2312 16845
intro 16846
* 13504 112
s 16848
* 16801 16849
= 16732 16850
imp 16851 89
all 16852
imp 16853 89
subst 4315 1 127 2312 4368
* 848 765
s 16856
* 16857 1
= 16858 5
imp 16859 89
all 16860
imp 16861 89
* 16762 14528
= 1 16795
* 14817 1
* 1 14817
= 16865 16866
spec 66 14528 2312
spec 16867 16762 16868
refl 16763
law 16870
subst 16864 16763 16863 16869 16871
* 12458 1
= 16873 16718
imp 16874 89
all 16875
imp 16876 89
= 16858 16849
imp 16878 89
all 16879
imp 16880 89
* 16849 5
= 16858 16882
imp 16883 89
all 16884
imp 16885 89
imp 16881 16886
* 1022 798
s 16888
* 16889 1
= 16890 17
imp 16891 89
all 16892
imp 16893 89
= 16890 69
imp 16895 89
all 16896
imp 16897 89
imp 16894 16898
all 16899
spec 346 12429 2312
spec 16900 16762 16901
spec 16887 14528 16902
* 12429 17
= 16904 16762
spec 16875 17 2312
mp 16905 16906 2312
intro 16907
mp 16877 16903 16908
subst 16862 16863 16763 16872 16909
subst 16854 127 1 16855 16910
mp 16799 2312 16911
intro 16912
mp 16794 16847 16913
intro 16914
dne 16915
subst 16761 16763 16767 16793 16916
intro 16917
gen 16918
mp 16753 16756 16919
intro 16920
mp 16743 2312 16921
intro 16922
gen 16923
mp 16644 2312 16924
intro 16925
dne 16926
mp 16727 2312 16927
intro 16928
gen 16929
mp 16647 16712 16930
intro 16931
dne 16932
mp 16640 2312 16933
intro 16934
gen 16935
mp 16572 16629 16936
intro 16937
dne 16938
intro 16939
intro 16940
gen 16941
mp 16587 16625 16942
mp 16575 16579 16943
intro 16944
intro 16945
gen 16946
gen 16947
mp 521 16568 16948
intro 16949
s 148
* 17 16951
+ 16952 5
* 112 16953
s 16954
= 16955 1
* 17 17
* 5 16957
* 1 16958
+ 8130 8032
+ 16959 16960
+ 51 16961
s 430
* 16963 16951
= 1 16964
= 16964 1
+ 51 8032
+ 51 8130
* 16967 16968
+ 51 8095
+ 51 7320
* 16970 16971
= 16972 1
+ 16959 8032
+ 16968 16974
* 5 15673
+ 16976 8095
+ 16971 16977
= 16978 1
+ 8130 16974
+ 51 16980
+ 7320 16977
+ 51 16982
= 16983 313
+ 16976 1
+ 7320 16985
+ 7320 1
+ 16976 16987
= 16986 16988
+ 7367 8
+ 7367 1
+ 5 16991
= 16990 16992
all 16993
spec 34 8130 2312
spec 16994 16959 16995
spec 16989 8032 16996
refl 16981
law 16998
subst 16984 16980 16961 16997 16999
+ 16971 1
+ 51 16987
= 17001 17002
spec 5800 8130 5801
spec 17003 16974 17004
subst 16979 16981 16962 17000 17005
* 51 16968
* 8032 16968
+ 17007 17008
* 51 16971
* 8095 16971
+ 17010 17011
= 17012 1
+ 16968 17008
+ 16971 17011
= 17015 17001
= 17011 1
+ 8032 16959
+ 8095 1
+ 1 8095
= 17019 17020
spec 15 8032 2312
spec 17021 16959 17022
* 8032 8130
+ 15965 17024
* 8095 51
* 8095 7320
+ 17026 17027
= 17028 1
+ 8032 17024
+ 8095 17027
= 17031 17019
= 17027 1
* 1 16957
* 5 17034
* 5 15672
* 17 17036
= 17037 1
* 64 16957
spec 8085 16957 8086
* 59 16957
* 69 15672
* 1 15672
= 17042 17043
refl 17041
law 17045
subst 17044 59 64 8133 17046
= 1 17042
spec 84 16957 8138
subst 17048 17041 17035 17049 17046
subst 17038 17041 17039 17047 17050
subst 17038 17039 16959 17040 17051
* 17 8130
* 5 17053
* 112 7320
* 17 17055
= 17056 70
= 17055 1
* 8130 17
* 7320 1
* 5 335
= 17060 17061
spec 85 17 7891
spec 17062 17 17063
* 70 17
* 148 112
= 17066 6247
spec 9521 1 9522
refl 17065
law 17069
subst 17067 70 8130 17068 17070
= 1 17066
spec 15905 1 15906
spec 7859 17 17073
subst 17072 17065 17053 17074 17070
subst 17058 17065 17059 17071 17075
subst 17058 17059 17034 17064 17076
refl 17054
law 17078
subst 17057 17053 17034 17077 17079
spec 9530 8130 9531
subst 17033 17054 17035 17080 17081
subst 17033 17035 16959 17052 17082
refl 17030
law 17084
subst 17032 17024 16959 17083 17085
+ 1 17027
= 17028 17087
spec 53 8032 2312
refl 17025
law 17090
subst 17088 15965 8032 17089 17091
subst 17029 17030 17018 17086 17092
* 8095 313
+ 17026 8098
= 17094 17095
* 15692 8
* 15692 5
+ 17098 15899
= 17097 17099
all 17100
spec 74 8032 2312
spec 17101 51 17102
spec 17096 8130 17103
subst 17017 17025 17018 17093 17104
subst 17017 17018 16974 17023 17105
refl 17014
law 17107
subst 17016 17008 16974 17106 17108
+ 1 17011
= 17012 17110
= 17010 1
* 51 51
* 51 8130
+ 17113 17114
* 51 7320
+ 17113 17116
= 17117 1
+ 51 17114
+ 51 17116
= 17120 313
spec 56 8130 2312
refl 17119
law 17123
subst 17121 17114 8130 17122 17124
+ 1 17116
= 17117 17126
spec 56 51 2312
refl 17115
law 17129
subst 17127 17113 51 17128 17130
subst 17118 17119 16968 17125 17131
* 51 313
+ 17113 55
= 17133 17134
spec 8013 51 8014
spec 17135 8130 17136
subst 17112 17115 16968 17132 17137
refl 17009
law 17139
subst 17111 17007 16968 17138 17140
subst 17013 17014 16975 17109 17141
* 16970 1
+ 55 8098
= 17143 17144
spec 6227 8032 6228
spec 17145 16968 17146
subst 16973 17009 16975 17142 17147
subst 16973 16975 16962 17006 17148
* 16967 480
* 16970 16951
= 17151 17143
= 16951 1
+ 8130 51
+ 1 7320
= 16987 17155
spec 15 8130 2312
spec 17156 51 17157
s 8130
+ 7320 51
= 1 17160
= 17160 1
+ 8130 0
s 17163
+ 7320 0
s 17165
= 17166 193
add0 8130
law 17168
refl 17164
law 17170
subst 17167 17163 8130 17169 17171
addS 8130 0
law 17173
subst 17162 17164 17159 17172 17174
refl 17154
law 17176
subst 17161 17154 17159 17175 17177
= 16951 193
refl 480
law 17180
subst 17179 70 8130 17068 17181
subst 17153 17159 17154 17178 17182
subst 17153 17154 16968 17158 17183
refl 17150
law 17185
subst 17152 480 16968 17184 17186
* 1 16951
= 16964 17188
= 16963 1
+ 8032 51
spec 17021 51 17022
s 8032
+ 8095 51
= 1 17194
= 17194 1
+ 8032 0
s 17197
+ 8095 0
s 17199
= 17200 193
add0 8032
law 17202
refl 17198
law 17204
subst 17201 17197 8032 17203 17205
addS 8032 0
law 17207
subst 17196 17198 17193 17206 17208
refl 17191
law 17210
subst 17195 17191 17193 17209 17211
= 16963 193
refl 485
law 17214
subst 17213 69 8032 9523 17215
subst 17190 17193 17191 17212 17216
subst 17190 17191 16967 17192 17217
refl 486
law 17219
subst 17189 485 16967 17218 17220
subst 16966 17150 16969 17187 17221
subst 16966 16969 16962 17149 17222
subst 16965 486 16962 17223 17220
+ 16961 51
+ 7320 8095
+ 16976 17226
+ 17227 51
= 17228 1
+ 51 16960
+ 16959 17230
+ 16976 313
+ 51 16985
= 17232 17233
* 17 15695
+ 17235 8
+ 17235 1
+ 5 17237
= 17236 17238
all 17239
spec 34 16959 2312
spec 17240 51 17241
spec 17234 16960 17242
+ 16960 51
+ 16959 17244
+ 17226 51
+ 16976 17246
= 17247 16985
= 17246 1
+ 8130 16967
+ 7320 313
= 17251 17002
spec 16994 51 16995
spec 17252 8032 17253
+ 8130 17191
+ 7320 17194
= 17256 16987
refl 17255
law 17258
subst 17257 17191 16967 17192 17259
+ 17226 1
+ 7320 17019
= 17261 17262
+ 7367 5
+ 17264 1
= 17265 16990
all 17266
spec 23 8130 2312
spec 17267 8032 17268
spec 17263 51 17269
subst 17249 17255 17250 17260 17270
subst 17249 17250 17230 17254 17271
refl 17245
law 17273
subst 17248 17244 17230 17272 17274
+ 17227 1
+ 16976 17261
= 17276 17277
+ 17235 5
+ 17279 1
= 17280 17236
all 17281
spec 23 16959 2312
spec 17282 16960 17283
spec 17278 51 17284
subst 17229 17245 17231 17275 17285
subst 17229 17231 16962 17243 17286
s 16961
= 1 17228
+ 16961 0
s 17290
+ 17227 0
s 17292
= 17293 193
add0 16961
law 17295
refl 17291
law 17297
subst 17294 17290 16961 17296 17298
addS 16961 0
law 17300
subst 17229 17291 17288 17299 17301
refl 17225
law 17303
subst 17289 17225 17288 17302 17304
= 16955 193
= 16954 1
* 1 8032
+ 17308 5
+ 1 17309
* 17 17310
* 5 8095
+ 17312 17
+ 5 17313
* 112 17314
= 17315 1
* 17 17309
+ 70 17317
* 112 17313
+ 148 17319
= 17320 1
+ 8130 17317
+ 7320 17319
= 17323 16987
= 17319 1
* 17 17308
+ 17326 69
* 112 17312
+ 17328 430
= 17329 1
+ 16959 69
+ 16976 430
= 17332 16985
refl 17331
law 17334
subst 17333 69 8032 9523 17335
+ 1 430
= 17329 17337
= 17328 1
* 17 8032
* 1 17340
* 5 16340
= 17342 59
= 16340 1
* 8032 17
spec 9530 17 9531
* 69 17
= 16346 6247
refl 17347
law 17349
subst 17348 69 8032 9523 17350
= 1 16346
* 430 1
* 112 70
= 17353 17354
spec 15905 5 15906
spec 17355 17 17356
subst 17352 17347 17340 17357 17350
subst 17344 17347 17345 17351 17358
subst 17344 17345 16958 17346 17359
refl 17341
law 17361
subst 17343 17340 16958 17360 17362
* 8130 8032
spec 17062 8032 17063
* 70 8032
* 148 8095
= 17367 15671
refl 17366
law 17369
subst 17368 70 8130 17068 17370
= 1 17367
spec 7859 8032 17073
subst 17372 17366 17326 17373 17370
subst 17339 17366 17364 17371 17374
subst 17339 17364 17341 17365 17375
subst 17339 17341 16959 17363 17376
refl 17327
law 17378
subst 17338 17326 16959 17377 17379
subst 17330 17331 16974 17336 17380
+ 17312 1
* 112 17382
+ 17328 335
= 17383 17384
spec 15872 17308 15873
spec 17385 5 17386
subst 17325 17327 16974 17381 17387
refl 17322
law 17389
subst 17324 17317 16974 17388 17390
+ 1 17319
= 17320 17392
refl 17318
law 17394
subst 17393 70 8130 17068 17395
subst 17321 17322 16980 17391 17396
spec 15872 1 15873
spec 8565 17309 17398
subst 17316 17318 16980 17397 17399
subst 17316 16980 16961 16997 17400
= 16954 335
= 16953 1
+ 17309 1
+ 17313 5
= 17405 1
+ 17308 13
+ 17312 8
+ 5 17382
= 17408 17409
* 17 15692
+ 17411 8
+ 17411 1
+ 5 17413
= 17412 17414
all 17415
spec 34 17308 2312
spec 17416 1 17417
spec 17410 5 17418
+ 17308 8
+ 17312 18
= 17421 17382
refl 17420
law 17423
subst 17422 8 13 15274 17424
+ 17313 1
+ 17312 25
= 17426 17427
+ 17411 5
+ 17429 1
= 17430 17412
all 17431
spec 23 17308 2312
spec 17432 5 17433
spec 17428 1 17434
subst 17406 17420 17407 17425 17435
subst 17406 17407 17310 17419 17436
= 16953 13
= 16952 1
* 5 16968
* 17 16971
= 17441 1
+ 5 17308
spec 14442 17308 14443
* 5 8130
+ 4765 17445
* 17 7320
+ 15089 17447
= 17448 1
+ 5 17445
+ 17 17447
= 17451 25
= 17447 1
* 64 17
spec 8085 17 8086
* 59 17
* 69 112
= 17457 6247
refl 17456
law 17459
subst 17458 59 64 8133 17460
= 1 17457
spec 84 17 8138
subst 17462 17456 17445 17463 17460
subst 17453 17456 17454 17461 17464
subst 17453 17454 17308 17455 17465
refl 17450
law 17467
subst 17452 17445 17308 17466 17468
+ 1 17447
= 17448 17470
refl 17446
law 17472
subst 17471 4765 5 15107 17473
subst 17449 17450 17443 17469 17474
spec 15114 8130 15115
subst 17442 17446 17443 17475 17476
subst 17442 17443 17309 17444 17477
= 16952 70
refl 481
law 17480
subst 17479 480 16968 17184 17481
subst 17439 17440 17309 17478 17482
refl 482
law 17484
subst 17438 481 17309 17483 17485
subst 17403 17404 17310 17437 17486
refl 483
law 17488
subst 17402 482 17310 17487 17489
subst 17307 17311 16961 17401 17490
refl 484
law 17492
subst 17306 483 16961 17491 17493
subst 16956 17288 17225 17305 17494
subst 16956 17225 16962 17287 17495
subst 16956 16962 486 17224 17496
gen 17497
gen 17498
gen 17499
mp 490 16950 17500
intro 17501
* 11820 5
* 12429 1
s 17504
= 17503 17505
imp 17506 89
all 17507
imp 17508 89
imp 17509 89
all 17510
imp 17511 89
= 58 446
imp 17513 89
all 17514
spec 13201 193 2312
spec 317 1 2312
mp 317 17516 17517
imp 710 186
imp 13065 17519
spec 16610 17 16611
spec 17520 112 17521
+ 193 5
= 17523 17
spec 499 5 2312
+ 6 17
= 17526 1
+ 51 13
+ 168 5
= 1 17529
= 17529 1
+ 51 17
+ 17532 5
= 17533 1
+ 51 18
= 17535 313
refl 5798
law 17537
subst 17536 8 13 15274 17538
+ 17532 1
+ 51 25
= 17540 17541
spec 5800 5 5801
spec 17542 1 17543
subst 17534 5798 17528 17539 17544
= 17529 13
= 168 1
spec 14442 51 14443
+ 17 51
= 1 17549
= 17549 1
s 4569
= 17552 193
refl 2569
law 17554
subst 17553 2568 5 4760 17555
addS 5 0
law 17557
subst 17551 2569 6 17556 17558
refl 2563
law 17560
subst 17550 2563 6 17559 17561
subst 17547 2563 5796 17548 17562
refl 7
law 17564
subst 17546 6 5796 17563 17565
subst 17531 5797 17528 17545 17566
subst 17530 7 17528 17567 17565
+ 313 5
spec 5800 1 5801
spec 5799 5 17570
= 17526 42
refl 17523
law 17573
subst 17572 193 313 2582 17574
subst 17527 17569 17528 17571 17575
subst 17527 17528 7 17568 17576
subst 17527 7 17 2312 17577
mp 17524 17525 17578
intro 17579
mp 501 17522 17580
mp 1311 17581 2312
mp 4284 17518 17582
* 13355 5
s 16873
= 17584 17585
imp 17586 89
all 17587
imp 17588 89
imp 17589 89
all 17590
imp 17591 89
* 11820 1
* 11819 11819
* 11819 17594
s 17595
= 17593 17596
imp 17597 89
all 17598
= 313 11819
imp 17600 89
all 17601
imp 17602 89
spec 428 458 2312
spec 10803 446 10804
mp 2691 17605 10806
mp 13248 17606 2312
mp 17603 17604 17607
* 638 765
s 17609
* 17610 5
s 16858
= 17611 17612
imp 17613 89
all 17614
imp 17615 89
imp 17616 89
all 17617
imp 17618 89
* 636 17
* 636 13354
* 17620 17621
+ 17622 5
* 13355 17623
= 17624 17585
imp 17625 89
all 17626
imp 17627 89
* 380 11819
* 10348 17629
+ 17630 1
spec 17617 17631 2312
* 11820 17631
* 12429 17630
s 17634
= 17633 17635
spec 17626 17630 2312
= 17624 1
* 11820 17630
+ 17639 17593
* 13355 17622
+ 17641 17584
= 17642 1
+ 17639 17596
* 13354 13354
* 13354 17645
s 17646
+ 17641 17647
= 17648 1
* 591 17630
s 17650
+ 17639 17651
* 12367 17622
s 17653
+ 17641 17654
= 17655 1
+ 11820 591
* 17657 17630
s 17658
+ 13355 12367
* 17660 17622
s 17661
* 1 17622
s 17663
= 17662 17664
= 1 12458
= 12458 1
+ 380 168
* 17668 590
s 17669
+ 636 380
* 17671 597
s 17672
= 17673 1
+ 11819 591
s 17675
= 1 17660
+ 13355 1
+ 13354 1
s 17679
= 17678 17680
spec 11 11819 2312
spec 17681 591 17682
refl 17657
law 17684
subst 17677 17657 17676 17683 17685
= 17673 193
* 17671 1
+ 646 385
= 17688 17689
+ 638 5
* 17691 1
+ 4901 59
= 17692 17693
all 17694
spec 80 380 2312
spec 17695 168 17696
spec 17690 590 17697
refl 17670
law 17699
subst 17687 17669 17675 17698 17700
subst 17674 17676 17657 17686 17701
s 6182
= 12458 17703
s 1541
= 1 17671
addS 380 17
law 17707
refl 17668
law 17709
subst 17706 17668 17705 17708 17710
= 638 193
+ 636 112
= 1 17713
refl 1541
law 17715
subst 17714 1541 127 2312 17716
refl 636
law 17718
subst 17712 127 1541 17717 17719
subst 15242 17705 17668 17711 17720
refl 12429
law 17722
subst 17704 636 17668 17721 17723
subst 17667 17670 17657 17702 17724
subst 17666 12429 17657 17725 17723
refl 17659
law 17727
subst 17665 17657 12429 17726 17728
+ 17639 17650
s 17730
+ 17641 17653
s 17732
= 17733 193
= 1 17661
* 17660 1
* 13355 1
* 12367 1
+ 17737 17738
= 17736 17739
+ 17610 5
* 17741 1
* 17610 1
+ 17743 59
= 17742 17744
all 17745
spec 80 11820 2312
spec 17746 591 17747
spec 17740 17630 17748
refl 17658
law 17750
subst 17735 17658 17730 17749 17751
refl 17731
law 17753
subst 17734 17730 17658 17752 17754
addS 17639 17650
law 17756
subst 17656 17731 17659 17755 17757
subst 17656 17659 17635 17729 17758
+ 17641 193
= 17648 17760
= 1 17653
= 17653 1
* 168 10348
* 590 17629
* 17764 17765
* 597 17621
* 1 17767
= 17768 17646
* 380 17620
= 1 17770
= 17770 1
* 380 278
* 636 11584
= 17774 646
refl 17773
law 17776
subst 17775 278 590 2312 17777
+ 17312 7320
+ 8032 17779
+ 5 17780
= 1 17774
= 17774 1
+ 5 8032
* 2043 17784
* 2614 15675
= 17786 1
+ 17784 17779
+ 15675 1
+ 17 17019
= 17789 17790
spec 14995 8032 14996
spec 17791 17779 17792
* 51 17784
* 112 17784
+ 17794 17795
* 51 15675
* 127 15675
+ 17797 17798
= 17799 1
+ 17784 17795
+ 15675 17798
= 17802 17789
= 17798 1
+ 7320 17312
+ 1 7367
= 16991 17806
spec 15 7320 2312
spec 17807 17312 17808
* 112 8032
+ 148 17810
* 127 8095
+ 146 17812
= 17813 1
+ 7320 17810
+ 7367 17812
= 17816 16991
= 17812 1
* 5 430
* 17 10077
= 17820 70
refl 17819
law 17822
subst 17821 430 8095 16047 17823
* 7320 17
* 7367 1
* 17 7835
= 17826 17827
spec 7860 112 7861
spec 17828 17 17829
* 148 17
* 146 112
= 17832 6247
refl 17831
law 17834
subst 17833 148 7320 16379 17835
= 1 17832
* 146 1
* 127 70
= 17838 17839
spec 7820 5 7821
spec 17840 17 17841
subst 17837 17831 17810 17842 17835
subst 17818 17831 17825 17836 17843
subst 17818 17825 17819 17830 17844
subst 17818 17819 17312 17824 17845
refl 17815
law 17847
subst 17817 17810 17312 17846 17848
+ 1 17812
= 17813 17850
refl 17811
law 17852
subst 17851 148 7320 16379 17853
subst 17814 17815 17805 17849 17854
* 127 25
+ 146 7835
= 17856 17857
* 446 8
+ 7816 7894
= 17859 17860
all 17861
spec 74 112 2312
spec 17862 5 17863
spec 17858 8032 17864
subst 17804 17811 17805 17855 17865
subst 17804 17805 17779 17809 17866
refl 17801
law 17868
subst 17803 17795 17779 17867 17869
+ 1 17798
= 17799 17871
= 17797 1
* 51 8032
+ 244 17874
+ 6149 16424
= 17876 1
+ 5 17874
+ 17 16424
= 17879 25
spec 56 8032 2312
refl 17878
law 17882
subst 17880 17874 8032 17881 17883
+ 1 16424
= 17876 17885
refl 17875
law 17887
subst 17886 244 5 8190 17888
subst 17877 17878 17784 17884 17889
spec 16444 8032 16445
subst 17873 17875 17784 17890 17891
refl 17796
law 17893
subst 17872 17794 17784 17892 17894
subst 17800 17801 17788 17870 17895
spec 16539 17784 16540
subst 17787 17796 17788 17896 17897
subst 17787 17788 17781 17793 17898
* 2043 278
* 2614 11584
= 17901 16537
= 11584 1
* 17532 5
* 2043 17
= 17905 1
+ 244 69
+ 6149 430
= 17908 1
+ 5 69
+ 17 430
= 17911 25
refl 17910
law 17913
subst 17912 69 8032 9523 17914
= 17908 17337
refl 17907
law 17917
subst 17916 244 5 8190 17918
subst 17909 17910 17784 17915 17919
= 16518 16521
spec 6227 17 6228
spec 17921 5 17922
subst 17906 17907 17784 17920 17923
= 11584 8130
= 380 1
spec 12880 51 12881
= 1 16002
= 16002 1
= 16006 193
add0 17
law 17931
refl 17552
law 17933
subst 17930 4569 17 17932 17934
addS 17 0
law 17936
subst 17929 17552 168 17935 17937
refl 17549
law 17939
subst 17928 17549 168 17938 17940
subst 17926 17549 17532 17927 17941
refl 278
law 17943
subst 17925 168 17532 17942 17944
subst 17903 17904 17784 17924 17945
refl 17900
law 17947
subst 17902 278 17784 17946 17948
* 1 11584
= 17774 17950
subst 17951 380 2043 16019 17777
subst 17783 17900 17785 17949 17952
subst 17783 17785 17781 17899 17953
subst 17782 17773 17781 17954 17777
+ 5 7320
* 17532 17956
+ 17 7367
* 2043 17958
= 17959 1
+ 8032 17312
+ 17956 17961
+ 8095 17411
+ 17958 17963
= 17964 1
+ 7320 17961
+ 5 17966
+ 7367 17963
+ 17 17968
= 17969 25
= 17968 1
+ 8032 17805
+ 7367 17411
+ 8095 17973
= 17974 17019
refl 17972
law 17976
subst 17975 17805 17779 17809 17977
+ 7367 17019
+ 8095 16991
= 17979 17980
+ 7322 8
+ 7322 1
+ 5 17983
= 17982 17984
all 17985
spec 34 7320 2312
spec 17986 8032 17987
spec 17981 17312 17988
subst 17971 17972 17780 17978 17989
refl 17967
law 17991
subst 17970 17966 17780 17990 17992
+ 17958 1
+ 17 16991
= 17994 17995
spec 14995 7320 14996
spec 17996 17961 17997
subst 17965 17967 17781 17993 17998
* 51 17956
* 17 17956
+ 18000 18001
* 51 17958
* 112 17958
+ 18003 18004
= 18005 1
+ 17956 18001
+ 17958 18004
= 18008 17994
= 18004 1
+ 69 17447
* 112 7367
+ 430 18012
= 18013 1
+ 8032 17447
+ 8095 18012
= 18016 17019
= 18012 1
* 8032 112
spec 9530 112 9531
* 430 127
= 18021 7936
refl 17457
law 18023
subst 18022 69 8032 9523 18024
= 1 18021
spec 17355 112 17356
subst 18026 17457 17447 18027 18024
subst 18018 17457 18019 18025 18028
subst 18018 18019 17312 18020 18029
refl 18015
law 18031
subst 18017 17447 17312 18030 18032
+ 1 18012
= 18013 18034
refl 18011
law 18036
subst 18035 69 8032 9523 18037
subst 18014 18015 17961 18033 18038
* 112 25
+ 430 335
= 18040 18041
spec 15872 5 15873
spec 18042 7320 18043
subst 18010 18011 17961 18039 18044
refl 18007
law 18046
subst 18009 18001 17961 18045 18047
+ 1 18004
= 18005 18049
= 18003 1
+ 244 17116
* 51 7367
+ 6149 18053
= 18054 1
+ 5 17116
+ 17 18053
= 18057 25
spec 56 7320 2312
refl 18056
law 18060
subst 18058 17116 7320 18059 18061
+ 1 18053
= 18054 18063
refl 18052
law 18065
subst 18064 244 5 8190 18066
subst 18055 18056 17956 18062 18067
spec 16444 7320 16445
subst 18051 18052 17956 18068 18069
refl 18002
law 18071
subst 18050 18000 17956 18070 18072
subst 18006 18007 17962 18048 18073
spec 17921 17956 17922
subst 17960 18002 17962 18074 18075
subst 17960 17962 17781 17999 18076
* 17532 10348
* 2043 17620
= 18079 16518
= 17620 1
* 2043 5
* 2614 17
= 18083 1
+ 244 148
+ 6149 146
= 18086 1
+ 5 148
+ 17 146
= 18089 25
refl 18088
law 18091
subst 18090 148 7320 16379 18092
+ 1 146
= 18086 18094
refl 18085
law 18096
subst 18095 244 5 8190 18097
subst 18087 18088 17956 18093 18098
spec 16539 5 16540
subst 18084 18085 17956 18099 18100
= 17620 8130
refl 10348
law 18103
subst 18102 380 2043 16019 18104
subst 18081 18082 17956 18101 18105
refl 18078
law 18107
subst 18080 10348 17956 18106 18108
* 1 17620
= 17770 18110
refl 17764
law 18112
subst 18111 168 17532 17942 18113
subst 17772 18078 17957 18109 18114
subst 17772 17957 17781 18077 18115
subst 17772 17781 17773 17955 18116
subst 17772 17773 11819 17778 18117
subst 17771 17764 11819 18118 18113
* 13354 1
= 18120 17646
= 1 17767
= 17767 1
* 590 380
* 18124 11819
* 597 636
* 18126 13354
* 1 13354
= 18127 18128
spec 6183 380 6184
refl 18125
law 18131
subst 18129 18124 11819 18130 18132
= 1 18127
* 18126 1
* 597 646
= 18135 18136
spec 8304 380 8305
spec 18137 11819 18138
subst 18134 18125 17765 18139 18132
subst 18123 18125 17594 18133 18140
refl 17765
law 18142
subst 18122 17765 17594 18141 18143
refl 17595
law 18145
subst 18121 17594 17765 18144 18146
subst 17769 11819 17764 18119 18147
* 17620 1
* 12367 18149
* 17770 6181
= 18150 18151
* 12413 59
* 643 8415
= 18153 18154
all 18155
* 6122 59
* 952 70
= 18157 18158
all 18159
all 18160
spec 436 168 2312
spec 18161 590 18162
spec 18156 10348 18163
spec 18152 17629 18164
subst 17763 17766 17595 18148 18165
refl 17650
law 18167
subst 17762 17650 17595 18166 18168
refl 17644
law 18170
subst 17761 17595 17650 18169 18171
subst 17649 17652 17635 17759 18172
+ 17641 1
= 17642 18174
refl 17640
law 18176
subst 18175 17593 17596 2312 18177
subst 17643 17644 17635 18173 18178
+ 17622 1
* 13355 18180
+ 17641 17737
= 18181 18182
* 17610 8
+ 17611 17743
= 18184 18185
all 18186
spec 74 11820 2312
spec 18187 17630 18188
spec 18183 1 18189
subst 17638 17640 17635 18179 18190
mp 17636 17637 18191
intro 18192
mp 17628 17632 18193
intro 18194
mp 17619 2312 18195
intro 18196
gen 18197
mp 17599 17608 18198
intro 18199
dne 18200
mp 17592 2312 18201
intro 18202
gen 18203
mp 17515 17583 18204
intro 18205
dne 18206
mp 17512 2312 18207
intro 18208
gen 18209
mp 233 2312 18210
intro 18211
dne 18212
intro 18213
intro 18214
intro 18215
intro 18216
gen 18217
gen 18218
gen 18219
gen 18220
mp 479 17502 18221
intro 18222
* 10077 69
= 18224 1
* 112 83
* 112 69
* 127 18227
= 18228 1
* 112 8084
* 146 148
= 1 18231
spec 17840 70 17841
refl 432
law 18234
subst 18232 432 18230 18233 18235
= 18228 7835
= 18227 1
* 17 148
= 1 18239
= 18239 1
= 18239 70
refl 8084
law 18243
subst 18242 70 8130 17068 18244
subst 18241 17445 17308 17466 18245
subst 18240 8084 17308 18246 18244
* 17 64
= 17810 1
* 1 69
= 17819 59
refl 18250
law 18252
subst 18251 69 8032 9523 18253
* 8130 5
spec 17062 5 17063
* 70 5
= 17831 8130
refl 18257
law 18259
subst 18258 70 8130 17068 18260
= 1 17831
spec 7859 5 17073
subst 18262 18257 18248 18263 18260
subst 18249 18257 18255 18261 18264
subst 18249 18255 18250 18256 18265
subst 18249 18250 17308 18254 18266
= 18227 335
refl 83
law 18269
subst 18268 59 64 8133 18270
subst 18238 18248 17308 18267 18271
subst 18238 17308 8084 18247 18272
refl 18226
law 18274
subst 18237 83 8084 18273 18275
subst 18229 18230 432 18236 18276
spec 16355 59 16356
subst 18225 18226 432 18277 18278
gen 18279
gen 18280
gen 18281
gen 18282
mp 437 18223 18283
intro 18284
spec 419 1 2312
mp 326 18286 2312
* 17 16957
s 18288
= 979 18289
imp 18290 89
all 18291
imp 18292 89
s 59
* 6 18294
= 18295 423
spec 18291 18294 2312
s 64
* 193 18298
* 1 1
* 1 18300
s 18301
= 18299 18302
subst 4042 5 193 2312 4313
* 6 5
s 18305
* 2324 18306
= 18307 1
+ 18300 18301
+ 18300 18309
+ 18300 18310
+ 1 18311
+ 1 18312
+ 1 18313
+ 51 18314
+ 51 18315
* 193 193
* 193 18317
s 18318
* 6 6
* 6 18320
s 18321
= 1 18322
= 18322 1
+ 18315 51
+ 421 422
+ 421 18326
+ 421 18327
+ 5 18328
+ 5 18329
+ 5 18330
+ 51 18331
+ 18332 51
= 18333 1
+ 18314 51
+ 51 18335
+ 18331 51
+ 51 18337
= 18338 313
= 18337 1
+ 51 18313
+ 1 18341
spec 16474 18313 16476
+ 18313 51
+ 1 18344
+ 18330 51
+ 5 18346
= 18347 8
= 18346 1
+ 51 18312
+ 1 18350
spec 16474 18312 16476
+ 18312 51
+ 1 18353
+ 18329 51
+ 5 18355
= 18356 8
= 18355 1
+ 51 18311
+ 1 18359
spec 16474 18311 16476
+ 18311 51
+ 1 18362
+ 18328 51
+ 5 18364
= 18365 8
= 18364 1
+ 51 18310
+ 18300 18368
+ 421 313
+ 421 1
+ 51 18371
= 18370 18372
+ 16957 8
+ 16957 1
+ 5 18375
= 18374 18376
all 18377
spec 34 18300 2312
spec 18378 51 18379
spec 18373 18310 18380
+ 18310 51
+ 18300 18382
+ 18327 51
+ 421 18384
= 18385 18371
= 18384 1
+ 51 18309
+ 18300 18388
spec 18373 18309 18380
+ 18309 51
+ 18300 18391
+ 18326 51
+ 421 18393
= 18394 18371
= 18393 1
+ 51 18301
+ 18300 18397
spec 18373 18301 18380
+ 18301 51
+ 18300 18400
+ 422 51
+ 421 18402
= 18403 18371
+ 422 1
+ 1 422
= 18405 18406
spec 15 18301 2312
spec 18407 51 18408
refl 18401
law 18410
subst 18404 18400 18397 18409 18411
+ 18326 1
+ 421 18405
= 18413 18414
+ 16957 5
+ 18416 1
= 18417 18374
all 18418
spec 23 18300 2312
spec 18419 18301 18420
spec 18415 51 18421
subst 18396 18401 18398 18412 18422
subst 18396 18398 18388 18399 18423
refl 18392
law 18425
subst 18395 18391 18388 18424 18426
+ 18327 1
+ 421 18413
= 18428 18429
spec 18419 18309 18420
spec 18430 51 18431
subst 18387 18392 18389 18427 18432
subst 18387 18389 18368 18390 18433
refl 18383
law 18435
subst 18386 18382 18368 18434 18436
+ 18328 1
+ 421 18428
= 18438 18439
spec 18419 18310 18420
spec 18440 51 18441
subst 18367 18383 18369 18437 18442
subst 18367 18369 18359 18381 18443
refl 18363
law 18445
subst 18366 18362 18359 18444 18446
+ 18329 1
+ 5 18438
= 18448 18449
spec 22 18311 15036
spec 18450 51 18451
subst 18358 18363 18360 18447 18452
subst 18358 18360 18350 18361 18453
refl 18354
law 18455
subst 18357 18353 18350 18454 18456
+ 18330 1
+ 5 18448
= 18458 18459
spec 22 18312 15036
spec 18460 51 18461
subst 18349 18354 18351 18457 18462
subst 18349 18351 18341 18352 18463
refl 18345
law 18465
subst 18348 18344 18341 18464 18466
+ 18331 1
+ 5 18458
= 18468 18469
spec 22 18313 15036
spec 18470 51 18471
subst 18340 18345 18342 18467 18472
subst 18340 18342 18315 18343 18473
refl 18336
law 18475
subst 18339 18335 18315 18474 18476
+ 18332 1
+ 51 18468
= 18478 18479
spec 5800 18314 5801
spec 18480 51 18481
subst 18334 18336 18316 18477 18482
s 18315
= 1 18333
+ 18315 0
s 18486
+ 18332 0
s 18488
= 18489 193
add0 18315
law 18491
refl 18487
law 18493
subst 18490 18486 18315 18492 18494
addS 18315 0
law 18496
subst 18334 18487 18484 18495 18497
refl 18325
law 18499
subst 18485 18325 18484 18498 18500
= 18322 193
= 18321 1
+ 1 18300
+ 1 18504
+ 51 18505
* 313 18506
+ 5 421
+ 5 18508
+ 51 18509
* 5796 18510
= 18511 1
+ 1 18310
+ 18506 18513
+ 5 18327
+ 18510 18515
= 18516 1
+ 18505 18513
+ 51 18518
+ 18509 18515
+ 51 18520
= 18521 313
= 18520 1
+ 18504 18513
+ 1 18524
+ 18508 18515
+ 5 18526
= 18527 8
= 18526 1
+ 18300 18513
+ 1 18530
+ 421 18515
+ 5 18532
= 18533 8
+ 421 8
+ 5 18371
= 18535 18536
spec 18378 1 18379
spec 18537 18310 18538
refl 18531
law 18540
subst 18534 18530 18312 18539 18541
+ 18508 1
= 18543 18536
spec 22 18300 15036
spec 18544 18513 18545
subst 18529 18531 18313 18542 18546
refl 18525
law 18548
subst 18528 18524 18313 18547 18549
+ 18509 1
+ 5 18543
= 18551 18552
spec 22 18504 15036
spec 18553 18513 18554
subst 18523 18525 18314 18550 18555
refl 18519
law 18557
subst 18522 18518 18314 18556 18558
+ 18510 1
+ 51 18551
= 18560 18561
spec 5800 18505 5801
spec 18562 18513 18563
subst 18517 18519 18315 18559 18564
* 51 18506
* 1 18506
+ 18566 18567
* 51 18510
* 5 18510
+ 18569 18570
= 18571 1
+ 18506 18567
+ 18510 18570
= 18574 18560
= 18570 1
* 1 18505
+ 52 18577
* 5 18509
+ 4765 18579
= 18580 1
+ 1 18577
+ 5 18579
= 18583 8
= 18579 1
* 1 18504
+ 18300 18586
* 5 18508
+ 421 18588
= 18589 18371
* 5 8
+ 421 59
= 18591 18592
spec 73 1 15135
spec 18593 18300 18594
refl 18587
law 18596
subst 18590 18586 18309 18595 18597
spec 18593 18504 18594
subst 18585 18587 18310 18598 18599
refl 18582
law 18601
subst 18584 18577 18310 18600 18602
+ 1 18579
= 18580 18604
refl 18578
law 18606
subst 18605 52 1 3118 18607
subst 18581 18582 18513 18603 18608
spec 15149 18505 15150
subst 18576 18578 18513 18609 18610
refl 18573
law 18612
subst 18575 18567 18513 18611 18613
+ 1 18570
= 18571 18615
= 18569 1
* 51 18505
+ 17113 18618
* 51 18509
+ 17113 18620
= 18621 1
+ 51 18618
+ 51 18620
= 18624 313
= 18620 1
* 51 18504
+ 55 18627
* 51 18508
+ 244 18629
= 18630 1
+ 1 18627
+ 5 18629
= 18633 8
= 18629 1
* 51 18300
+ 55 18636
* 51 421
+ 244 18638
= 18639 1
+ 1 18636
+ 5 18638
= 18642 8
spec 56 18300 2312
refl 18641
law 18645
subst 18643 18636 18300 18644 18646
+ 1 18638
= 18639 18648
refl 18637
law 18650
subst 18649 55 1 3120 18651
subst 18640 18641 18504 18647 18652
spec 8013 1 8014
spec 8012 18300 18654
subst 18635 18637 18504 18653 18655
refl 18632
law 18657
subst 18634 18627 18504 18656 18658
+ 1 18629
= 18630 18660
refl 18628
law 18662
subst 18661 55 1 3120 18663
subst 18631 18632 18505 18659 18664
spec 8012 18504 18654
subst 18626 18628 18505 18665 18666
refl 18623
law 18668
subst 18625 18618 18505 18667 18669
+ 1 18620
= 18621 18671
refl 18619
law 18673
subst 18672 17113 51 17128 18674
subst 18622 18623 18506 18670 18675
spec 17135 18505 17136
subst 18617 18619 18506 18676 18677
refl 18568
law 18679
subst 18616 18566 18506 18678 18680
subst 18572 18573 18514 18614 18681
spec 6227 1 6228
spec 6226 18506 18683
subst 18512 18568 18514 18682 18684
subst 18512 18514 18315 18565 18685
* 313 18317
* 5796 18320
= 18688 6224
= 18320 1
* 313 313
* 5796 5796
= 18692 1
+ 313 18504
spec 5799 18504 17570
* 1 313
+ 17133 18696
* 51 5796
* 5 5796
+ 18698 18699
= 18700 1
+ 313 18696
+ 5796 18699
= 18703 5797
= 18699 1
+ 52 18300
+ 4765 421
+ 1 421
= 18707 18708
refl 18706
law 18710
subst 18709 52 1 3118 18711
spec 15149 1 15150
subst 18705 18706 18504 18712 18713
refl 18702
law 18715
subst 18704 18696 18504 18714 18716
+ 1 18699
= 18700 18718
= 18698 1
+ 17113 244
= 18721 1
+ 51 55
+ 51 244
= 18724 313
refl 18723
law 18726
subst 18725 55 1 3120 18727
+ 1 244
= 18721 18729
refl 17134
law 18731
subst 18730 17113 51 17128 18732
subst 18722 18723 313 18728 18733
spec 17135 1 17136
subst 18720 17134 313 18734 18735
refl 18697
law 18737
subst 18719 17133 313 18736 18738
subst 18701 18702 18694 18717 18739
spec 6226 313 18683
subst 18693 18697 18694 18740 18741
subst 18693 18694 18506 18695 18742
* 313 193
* 5796 6
= 18745 6224
refl 18744
law 18747
subst 18746 193 313 2582 18748
* 1 6
= 18320 18750
refl 18317
law 18752
subst 18751 193 313 2582 18753
subst 18690 18744 18691 18749 18754
subst 18690 18691 18506 18743 18755
refl 18687
law 18757
subst 18689 18317 18506 18756 18758
* 1 18320
= 18321 18760
refl 18318
law 18762
subst 18761 193 313 2582 18763
subst 18503 18687 18507 18759 18764
subst 18503 18507 18315 18686 18765
refl 18319
law 18767
subst 18502 18318 18315 18766 18768
subst 18324 18484 18325 18501 18769
subst 18324 18325 18316 18483 18770
subst 18323 18319 18316 18771 18768
+ 51 313
+ 51 18504
* 18773 18774
+ 51 5796
+ 51 18508
* 18776 18777
= 18778 1
+ 1 18513
+ 51 18780
+ 18774 18781
+ 5 18515
+ 51 18783
+ 18777 18784
= 18785 1
+ 18504 18781
+ 51 18787
+ 18508 18784
+ 51 18789
= 18790 313
= 18789 1
+ 18300 18781
+ 1 18793
+ 421 18784
+ 5 18795
= 18796 8
= 18795 1
+ 18300 18780
+ 51 18799
+ 421 18783
+ 51 18801
= 18802 313
= 18801 1
spec 18537 18513 18538
subst 18804 18531 18313 18542 18805
refl 18800
law 18807
subst 18803 18799 18313 18806 18808
spec 18373 18780 18380
subst 18798 18800 18341 18809 18810
refl 18794
law 18812
subst 18797 18793 18341 18811 18813
spec 18544 18781 18545
subst 18792 18794 18342 18814 18815
subst 18792 18342 18315 18343 18816
refl 18788
law 18818
subst 18791 18787 18315 18817 18819
+ 18777 1
+ 51 18543
= 18821 18822
spec 5800 18504 5801
spec 18823 18781 18824
subst 18786 18788 18316 18820 18825
* 51 18774
* 313 18774
+ 18827 18828
* 51 18777
* 5796 18777
+ 18830 18831
= 18832 1
+ 18774 18828
+ 18777 18831
= 18835 18821
= 18831 1
+ 1 18309
+ 18774 18838
+ 5 18326
+ 18777 18840
= 18841 1
+ 18504 18838
+ 51 18843
+ 18508 18840
+ 51 18845
= 18846 313
= 18845 1
+ 18300 18838
+ 1 18849
+ 421 18840
+ 5 18851
= 18852 8
spec 18537 18309 18538
refl 18850
law 18855
subst 18853 18849 18513 18854 18856
spec 18544 18838 18545
subst 18848 18850 18780 18857 18858
refl 18844
law 18860
subst 18847 18843 18780 18859 18861
spec 18823 18838 18824
subst 18842 18844 18781 18862 18863
* 1 18774
+ 18827 18865
* 5 18777
+ 18830 18867
= 18868 1
+ 18774 18865
+ 18777 18867
= 18871 18821
= 18867 1
+ 52 18586
+ 4765 18588
= 18875 1
+ 1 18586
+ 5 18588
= 18878 8
refl 18877
law 18880
subst 18879 18586 18309 18595 18881
+ 1 18588
= 18875 18883
refl 18874
law 18885
subst 18884 52 1 3118 18886
subst 18876 18877 18838 18882 18887
spec 15149 18504 15150
subst 18873 18874 18838 18888 18889
refl 18870
law 18891
subst 18872 18865 18838 18890 18892
+ 1 18867
= 18868 18894
= 18830 1
+ 17113 18627
+ 17113 18629
= 18898 1
+ 51 18627
+ 51 18629
= 18901 313
refl 18900
law 18903
subst 18902 18627 18504 18656 18904
= 18898 18660
refl 18897
law 18907
subst 18906 17113 51 17128 18908
subst 18899 18900 18774 18905 18909
spec 17135 18504 17136
subst 18896 18897 18774 18910 18911
refl 18866
law 18913
subst 18895 18827 18774 18912 18914
subst 18869 18870 18839 18893 18915
spec 6226 18774 18683
subst 18837 18866 18839 18916 18917
subst 18837 18839 18781 18864 18918
refl 18834
law 18920
subst 18836 18828 18781 18919 18921
+ 1 18831
= 18832 18923
refl 18829
law 18925
subst 18924 18827 18774 18912 18926
subst 18833 18834 18782 18922 18927
* 18776 1
+ 55 6224
= 18929 18930
spec 6227 313 6228
spec 18931 18774 18932
subst 18779 18829 18782 18928 18933
subst 18779 18782 18316 18826 18934
* 193 1
s 18936
* 18773 18937
* 18776 18306
= 18939 18929
= 18306 1
+ 18504 51
+ 18508 51
= 18943 1
+ 51 18300
+ 1 18945
spec 16474 18300 16476
+ 18300 51
+ 1 18948
+ 421 51
+ 5 18950
= 18951 8
= 18371 18708
spec 15 18300 2312
spec 18953 51 18954
refl 18949
law 18956
subst 18952 18948 18945 18955 18957
spec 18544 51 18545
subst 18944 18949 18946 18958 18959
subst 18944 18946 18774 18947 18960
s 18504
= 1 18943
+ 18504 0
s 18964
+ 18508 0
s 18966
= 18967 193
add0 18504
law 18969
refl 18965
law 18971
subst 18968 18964 18504 18970 18972
addS 18504 0
law 18974
subst 18944 18965 18962 18973 18975
refl 18942
law 18977
subst 18963 18942 18962 18976 18978
= 18306 193
= 18305 1
* 313 1
* 5796 5
= 18983 1
+ 55 18300
+ 244 421
= 18986 18708
refl 18985
law 18988
subst 18987 55 1 3120 18989
spec 6226 1 18683
subst 18984 18985 18504 18990 18991
= 18305 64
refl 18936
law 18994
subst 18993 193 313 2582 18995
subst 18981 18982 18504 18992 18996
refl 18937
law 18998
subst 18980 18936 18504 18997 18999
subst 18941 18962 18942 18979 19000
subst 18941 18942 18774 18961 19001
refl 18938
law 19003
subst 18940 18937 18774 19002 19004
* 1 18306
= 18307 19006
s 193
= 2324 1
+ 313 51
+ 5796 51
= 19011 1
+ 51 2560
+ 51 2563
= 19014 313
refl 19013
law 19016
subst 19015 2560 313 2562 19017
spec 5799 51 17570
subst 19012 19013 18773 19018 19019
s 313
= 1 19011
+ 313 0
s 19023
+ 5796 0
s 19025
= 19026 193
add0 313
law 19028
refl 19024
law 19030
subst 19027 19023 313 19029 19031
addS 313 0
law 19033
subst 19012 19024 19021 19032 19034
refl 19010
law 19036
subst 19022 19010 19021 19035 19037
= 2324 193
refl 19008
law 19040
subst 19039 193 313 2582 19041
subst 19009 19021 19010 19038 19042
subst 19009 19010 18773 19020 19043
* 19008 18937
refl 19045
law 19046
subst 19007 19008 18773 19044 19047
subst 18308 18938 18775 19005 19048
subst 18308 18775 18316 18935 19049
subst 18308 18316 18319 18772 19050
subst 18303 193 5 18304 19051
mp 18296 18297 19052
intro 19053
mp 18293 2312 19054
intro 19055
gen 19056
mp 196 18287 19057
intro 19058
dne 19059
intro 19060
gen 19061
mp 429 18285 19062
intro 19063
spec 198 1 2312
spec 9439 1 9440
mp 326 19066 2312
subst 4315 1 0 2312 4368
mp 9437 19067 19068
intro 19069
mp 192 19065 19070
intro 19071
gen 19072
mp 420 19064 19073
intro 19074
imp 407 89
all 19076
= 13741 17
imp 19078 89
all 19079
imp 19080 89
imp 19081 89
imp 691 19082
imp 19083 89
imp 19084 89
all 19085
imp 19086 89
* 193 5
spec 397 19088 2312
spec 19087 17 19089
imp 699 89
all 19091
imp 19092 89
spec 19091 1 2312
imp 13748 699
* 459 1
+ 19096 5
= 19097 590
imp 19098 89
all 19099
imp 19100 89
imp 19101 89
imp 11549 19102
imp 19103 89
imp 19104 11558
all 19105
= 400 597
imp 19107 89
all 19108
imp 19109 89
imp 19110 89
imp 268 19111
imp 19112 89
= 597 270
imp 19114 89
all 19115
imp 19116 89
imp 19117 89
imp 268 19118
imp 19119 89
imp 19113 19120
all 19121
all 19122
spec 411 112 2312
spec 19123 17 19124
spec 19106 5 19125
spec 19095 1 19126
mp 407 19127 2312
mp 277 19094 19128
intro 19129
mp 19093 2312 19130
intro 19131
gen 19132
mp 19077 19090 19133
intro 19134
dne 19135
gen 19136
gen 19137
gen 19138
mp 418 19075 19139
intro 19140
mp 406 2312 13887
intro 19142
dne 19143
mp 268 2312 19144
mp 404 2312 2312
intro 19146
intro 19147
mp 406 2312 19148
intro 19149
dne 19150
spec 542 1 2312
= 1 13900
subst 19153 400 127 2312 13908
subst 10311 400 270 13909 19154
mp 271 19152 19155
intro 19156
mp 544 2312 19157
intro 19158
gen 19159
mp 403 19151 19160
intro 19161
dne 19162
mp 274 19145 19163
intro 19164
intro 19165
gen 19166
gen 19167
gen 19168
gen 19169
mp 412 19141 19170
intro 19171
= 386 168
imp 19173 89
all 19174
imp 19175 89
imp 19176 89
imp 384 19177
imp 19178 89
imp 19179 89
all 19180
imp 19181 89
imp 396 19182
all 19183
= 7 168
imp 19185 89
all 19186
imp 19187 89
+ 979 5
= 19189 0
imp 19190 89
all 19191
imp 19192 89
imp 19193 89
imp 19188 19194
imp 19195 89
imp 19196 89
all 19197
imp 19198 89
ind 396
+ 58 0
= 19201 0
imp 19202 89
all 19203
imp 19204 89
imp 19205 89
imp 317 19206
imp 19207 89
spec 19197 0 2312
mp 317 2312 17517
* 193 0
+ 19211 0
= 19212 0
spec 19203 0 2312
* 6 0
+ 19215 0
= 19216 1
mul0 193
law 19218
add0 19211
law 19220
subst 19217 19211 0 19219 19221
mp 19213 19214 19222
intro 19223
mp 19205 19210 19224
intro 19225
mp 19208 19209 19226
intro 19227
mp 19199 19200 19228
+ 646 5
= 19230 380
imp 19231 89
all 19232
imp 19233 89
imp 19234 89
imp 4358 19235
imp 19236 89
imp 19237 89
all 19238
imp 19239 89
mp 390 2312 2312
intro 19241
intro 19242
mp 392 2312 19243
intro 19244
dne 19245
+ 4901 5
= 19247 636
imp 19248 89
all 19249
imp 19250 89
imp 19251 89
imp 16716 19252
imp 19253 89
imp 19254 89
all 19255
imp 19256 89
= 6 380
imp 19258 89
= 2491 636
imp 19260 89
all 19261
imp 19262 89
+ 646 168
= 19264 380
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
imp 19263 19269
imp 19270 89
spec 19255 6 2312
imp 17547 89
= 2682 5
imp 19274 89
all 19275
imp 19276 89
imp 19273 19277
imp 9399 19278
spec 210 6 2312
spec 19279 380 19280
mp 13082 19281 2312
mp 19259 19282 2312
mp 19263 2312 19283
+ 385 6
= 19285 168
spec 19266 1 2312
+ 643 168
= 19288 1
s 386
s 13930
= 19291 193
refl 19290
law 19293
subst 19292 386 17 2312 19294
addS 385 5
law 19296
subst 19289 19290 168 19295 19297
mp 19286 19287 19298
intro 19299
mp 19268 19284 19300
intro 19301
mp 19271 19272 19302
intro 19303
mp 19257 2312 19304
intro 19305
+ 646 0
= 19307 380
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 10797 19312
imp 19313 89
spec 19255 0 2312
spec 317 112 2312
mp 10797 2312 19316
* 380 193
+ 19318 0
= 19319 168
spec 19309 193 2312
+ 14341 0
= 19322 1
+ 385 380
= 14186 1
+ 64 1
+ 64 168
= 19326 19327
= 1 636
= 1 168
refl 6
law 19331
subst 19330 6 380 2312 19332
refl 380
law 19334
subst 19329 380 6 19333 19335
+ 58 6
refl 19337
law 19338
subst 19328 6 380 19336 19339
subst 19325 19285 168 19298 19340
mulS 380 1
law 19342
add0 19318
law 19344
subst 19323 19318 19324 19343 19345
subst 19323 19324 168 19341 19346
mp 19320 19321 19347
intro 19348
mp 19311 19317 19349
intro 19350
mp 19314 19315 19351
intro 19352
mp 19257 2312 19353
intro 19354
mp 19259 19306 19355
intro 19356
dne 19357
mp 19257 2312 19358
intro 19359
gen 19360
mp 389 19246 19361
intro 19362
dne 19363
intro 19364
mp 392 2312 14077
intro 19366
dne 19367
mp 384 19365 19368
mp 19240 2312 19369
intro 19370
gen 19371
mp 395 2312 19372
intro 19373
dne 19374
intro 19375
gen 19376
mp 19184 19229 19377
gen 19378
mp 398 19172 19379
intro 19380
= 8 380
imp 19382 89
all 19383
imp 19384 89
imp 19385 365
imp 326 19386
all 19387
imp 19388 369
imp 19389 89
imp 19390 89
imp 326 19391
imp 19392 89
imp 19393 89
all 19394
imp 19395 89
imp 377 19396
all 19397
imp 2462 365
imp 326 19399
all 19400
imp 19401 200
imp 19402 89
imp 19403 89
imp 326 19404
imp 19405 89
imp 19406 89
all 19407
imp 19408 89
ind 377
= 59 168
imp 19411 89
all 19412
imp 19413 89
imp 2462 19414
imp 326 19415
all 19416
imp 102 89
imp 19417 19418
imp 19419 89
imp 19420 89
imp 317 19421
imp 19422 89
spec 19407 193 2312
spec 181 0 2312
imp 108 326
imp 322 19426
all 19427
spec 125 51 2312
spec 19428 1 19429
spec 19427 0 19430
mp 326 19431 2312
mp 2462 19432 2312
mp 2408 19425 19433
intro 19434
dne 19435
intro 19436
intro 19437
gen 19438
mp 19417 2312 19439
mp 102 19440 13723
intro 19441
mp 19420 19210 19442
intro 19443
mp 19423 19424 19444
intro 19445
mp 19409 19410 19446
= 8 636
imp 19448 89
all 19449
imp 19450 89
imp 19451 365
imp 326 19452
all 19453
imp 710 89
imp 19454 19455
imp 19456 89
imp 19457 89
imp 326 19458
imp 19459 89
imp 19460 89
all 19461
imp 19462 89
* 5 168
= 313 19464
imp 19465 89
all 19466
imp 19467 89
* 17 380
= 59 19469
imp 19470 89
all 19471
imp 19472 89
imp 19385 19473
imp 326 19474
all 19475
= 113 19464
imp 19477 89
all 19478
imp 19479 89
imp 19480 89
imp 19476 19481
imp 19482 89
imp 19483 89
imp 19468 19484
imp 19485 89
spec 19461 18750 2312
spec 333 1 2312
spec 332 6 19488
mp 326 19489 2312
spec 317 5 2312
mp 2500 19490 19491
mp 19468 2312 19492
imp 19330 89
= 70 112
imp 19495 89
all 19496
imp 19497 89
= 70 148
imp 19499 89
all 19500
imp 19501 89
imp 19498 19502
spec 346 1 2312
spec 345 5 19504
spec 19503 168 19505
imp 445 494
imp 326 19507
spec 19508 1 2312
mp 326 19509 2312
spec 348 17 16839
spec 209 168 16837
mp 19385 19512 2312
mp 19494 19513 2312
mp 384 19511 19514
mp 361 19510 19515
mp 365 19506 19516
mp 19473 2312 19517
intro 19518
= 64 19464
spec 19471 5 2312
= 8130 19469
subst 4315 1 168 2312 4368
* 1 380
= 385 19524
spec 66 168 2312
spec 19525 5 19526
subst 19522 168 1 19523 19527
mp 19520 19521 19528
intro 19529
mp 19473 2312 19530
intro 19531
mp 19494 19519 19532
intro 19533
dne 19534
intro 19535
intro 19536
gen 19537
mp 19476 2312 19538
= 8 19464
imp 19540 89
all 19541
imp 19542 89
spec 12872 1 12873
spec 14575 18750 19544
mp 121 19545 2312
spec 356 1 2312
spec 355 6 19547
mp 2500 19548 19491
mp 19543 19546 19549
mp 19480 19539 19550
intro 19551
mp 19483 19493 19552
intro 19553
mp 19486 19487 19554
intro 19555
intro 19556
mp 121 2312 2312
intro 19558
intro 19559
mp 370 2312 19560
intro 19561
dne 19562
mp 121 19557 19563
intro 19564
mp 368 2312 2312
intro 19566
intro 19567
mp 370 2312 19568
intro 19569
dne 19570
mp 368 19565 19571
intro 19572
mp 371 2312 2312
intro 19574
intro 19575
mp 373 2312 19576
intro 19577
dne 19578
mp 371 19573 19579
intro 19580
mp 373 2312 13043
intro 19582
dne 19583
mp 326 19581 19584
intro 19585
mp 374 19586 2312
mp 19463 2312 19587
intro 19588
gen 19589
mp 376 2312 19590
intro 19591
dne 19592
intro 19593
gen 19594
mp 19398 19447 19595
gen 19596
mp 379 19381 19597
intro 19598
+ 15089 1
= 19600 69
imp 19601 89
all 19602
imp 19603 89
= 25 15089
imp 19605 89
all 19606
imp 19607 89
= 113 15858
imp 19609 89
all 19610
imp 19611 89
+ 15858 1
= 19613 5
imp 19614 89
all 19615
imp 19616 89
imp 19617 121
imp 19612 19618
spec 14576 4765 14577
spec 19619 59 19620
= 5 4765
imp 4155 121
spec 110 5 2312
spec 19623 4765 19624
= 1 15089
refl 4765
law 19627
subst 19626 4765 5 15107 19628
mp 19622 19625 19629
mp 19608 19621 19630
= 19613 148
imp 19632 89
all 19633
imp 19634 89
imp 326 19635
imp 4051 19636
= 147 15869
imp 19638 89
all 19639
imp 19640 89
imp 108 19641
imp 4107 19642
all 19643
= 3269 112
imp 19645 89
all 19646
imp 19647 89
+ 6169 1
= 19649 148
imp 19650 89
all 19651
imp 19652 89
imp 108 19653
imp 19648 19654
all 19655
all 19656
spec 157 5 2312
spec 19657 5 19658
spec 19644 51 19659
spec 19637 1 19660
mp 4540 19661 13076
mp 326 19662 2312
mp 19604 19631 19663
intro 19664
gen 19665
gen 19666
mp 357 19599 19667
intro 19668
+ 17549 1
= 19670 2563
imp 19671 89
all 19672
imp 19673 89
= 6300 18
imp 19675 89
all 19676
imp 19677 89
imp 19678 14573
all 19679
spec 166 5 2312
spec 19680 1 19681
spec 164 51 19682
= 169 2563
imp 19684 89
all 19685
imp 19686 89
= 19670 168
imp 19688 89
all 19689
imp 19690 89
+ 16002 1
= 19692 380
imp 19693 89
all 19694
imp 19695 89
= 19692 5
imp 19697 89
all 19698
imp 19699 89
imp 9399 19700
imp 19696 19701
+ 15243 1
= 19703 17
imp 19704 89
all 19705
imp 19706 89
= 19703 5
imp 19708 89
all 19709
imp 19710 89
imp 108 19711
imp 19707 19712
all 19713
spec 125 2563 2312
spec 19714 6 19715
spec 19702 2560 19716
= 2563 6
imp 17551 19700
spec 110 2563 2312
spec 19719 6 19720
subst 19330 6 5796 17563 19332
subst 17551 5796 6 19722 17548
mp 19718 19721 19723
mp 19691 19717 19724
= 7 2563
imp 19726 89
all 19727
imp 19728 89
= 740 168
imp 19730 89
all 19731
imp 19732 89
imp 186 9399
imp 19733 19734
spec 9408 193 9409
spec 19735 2560 19736
mp 173 19737 2312
= 193 2560
imp 2559 186
spec 110 193 2312
spec 19740 2560 19741
subst 2564 2560 313 2562 2580
subst 2559 313 2560 19743 2582
mp 19739 19742 19744
mp 19729 19738 19745
mp 19687 19725 19746
mp 19674 19683 19747
intro 19748
gen 19749
gen 19750
mp 350 19669 19751
intro 19752
= 7835 430
imp 19754 89
all 19755
imp 19756 89
* 112 64
= 19758 69
spec 19755 64 2312
* 127 8032
= 19761 1
* 335 5
* 15869 17
= 19764 8130
refl 19763
law 19766
subst 19765 335 17 2312 19767
= 1 19764
spec 7820 1 7821
spec 15904 5 19770
subst 19769 19763 19758 19771 19767
subst 19762 19763 69 19768 19772
mp 19759 19760 19773
intro 19774
mp 19757 2312 19775
intro 19776
gen 19777
mp 338 2312 19778
intro 19779
dne 19780
intro 19781
gen 19782
gen 19783
gen 19784
mp 347 19753 19785
intro 19786
+ 17113 1
= 19788 69
imp 19789 89
all 19790
imp 19791 89
= 313 17113
imp 19793 89
all 19794
imp 19795 89
= 19788 5
imp 19797 89
all 19798
imp 19799 89
imp 19800 326
imp 19796 19801
spec 19428 17113 19429
spec 19802 59 19803
= 51 17113
= 51 1
imp 19806 326
spec 110 51 2312
spec 19807 17113 19808
= 1 17113
refl 17113
law 19811
subst 19810 17113 51 17128 19812
mp 19805 19809 19813
mp 19796 19804 19814
= 19788 148
imp 19816 89
all 19817
imp 19818 89
imp 326 19819
imp 571 19820
= 14633 15869
imp 19822 89
all 19823
imp 19824 89
imp 108 19825
imp 441 19826
all 19827
spec 14648 5 14649
spec 19828 51 19829
spec 19821 1 19830
mp 322 19831 2312
mp 326 19832 2312
mp 19792 19815 19833
intro 19834
intro 19835
gen 19836
gen 19837
mp 334 19787 19838
intro 19839
imp 97 317
spec 175 0 2312
spec 19841 1 19842
mp 97 19843 16615
gen 19844
mp 318 19840 19845
intro 19846
= 51 251
imp 19848 89
all 19849
imp 19850 89
imp 19851 89
imp 249 19852
imp 19853 89
= 51 270
imp 19855 89
all 19856
imp 19857 89
imp 19858 89
imp 268 19859
imp 19860 89
= 51 289
imp 19862 89
all 19863
imp 19864 89
imp 19865 89
imp 287 19866
imp 19867 89
imp 19861 19868
imp 262 19869
all 19870
all 19871
imp 19854 89
imp 19872 19873
imp 19874 89
imp 19875 89
imp 19854 19876
imp 19877 89
imp 19878 89
all 19879
imp 19880 89
spec 310 51 2312
s 17113
= 243 19883
imp 19884 89
all 19885
imp 19886 89
* 1 19883
+ 19888 51
= 51 19889
imp 19890 89
all 19891
imp 19892 89
imp 19893 89
imp 19887 19894
imp 19895 89
* 168 51
s 19897
= 7 19898
imp 19899 89
all 19900
imp 19901 89
* 1 19898
+ 19903 5
= 51 19904
imp 19905 89
all 19906
imp 19907 89
imp 19908 89
imp 19902 19909
imp 19910 89
* 281 51
s 19912
= 280 19913
imp 19914 89
all 19915
imp 19916 89
* 1 19913
+ 19918 278
= 51 19919
imp 19920 89
all 19921
imp 19922 89
imp 19923 89
imp 19917 19924
imp 19925 89
imp 19911 19926
imp 262 19927
all 19928
all 19929
imp 19896 89
imp 19930 19931
imp 19932 89
imp 19933 89
imp 19896 19934
imp 19935 89
spec 19879 51 2312
+ 242 0
= 19938 19883
spec 19885 0 2312
= 19938 1
+ 51 51
= 1 19883
= 19883 1
= 1 19942
= 19942 1
+ 51 0
s 19947
= 19948 193
refl 19948
law 19950
subst 19949 19947 51 4371 19951
addS 51 0
law 19953
subst 19946 19948 242 19952 19954
refl 19942
law 19956
subst 19945 19942 242 19955 19957
= 19883 193
refl 19883
law 19960
subst 19959 17113 51 17128 19961
subst 19944 242 19942 19958 19962
subst 19943 19883 19942 19963 19961
+ 19942 0
add0 19942
law 19966
= 19938 2566
refl 19938
law 19969
subst 19968 242 19942 19958 19970
subst 19941 19965 19942 19967 19971
subst 19941 19942 19883 19964 19972
mp 19939 19940 19973
intro 19974
mp 19887 2312 19975
* 0 19883
+ 19977 51
= 51 19978
spec 19891 0 2312
= 1 19978
= 19978 1
+ 0 51
spec 3 51 2312
= 19978 2560
= 19977 1
* 0 19942
spec 49 19942 2312
= 19977 48
refl 19977
law 19990
subst 19989 19883 19942 19963 19991
subst 19986 19987 0 19988 19992
refl 19978
law 19994
subst 19985 19977 0 19993 19995
subst 19982 19983 51 19984 19996
subst 19981 19978 51 19997 19995
mp 19979 19980 19998
intro 19999
mp 19893 19976 20000
intro 20001
mp 19896 2312 20002
mp 19930 2312 13125
mp 19896 20004 20002
intro 20005
mp 19933 20003 20006
intro 20007
mp 19936 19937 20008
intro 20009
mp 19881 19882 20010
intro 20011
mp 312 19847 20012
intro 20013
mp 186 2312 14421
intro 20015
dne 20016
intro 20017
gen 20018
gen 20019
mp 241 20014 20020
intro 20021
imp 4315 89
spec 209 5 16837
imp 369 361
spec 206 5 2312
spec 20025 1 20026
mp 200 20027 2312
mp 204 20024 20028
spec 19623 1 19624
subst 4315 1 5 2312 4368
mp 104 20030 20031
mp 108 2312 20032
intro 20033
mp 20023 20029 20034
intro 20035
gen 20036
gen 20037
mp 237 20022 20038
intro 20039
imp 117 89
= 221 220
* 112 193
= 220 20043
imp 20044 3138
imp 1311 20045
= 20043 221
= 112 5
imp 20047 20048
imp 14573 20049
all 20050
spec 226 5 2312
spec 20051 17 20052
spec 20046 1 20053
imp 19455 445
spec 206 17 2312
spec 20055 5 20056
mp 20041 20057 2312
mp 457 20054 20058
* 112 6
= 1 20060
refl 220
law 20062
subst 20061 220 221 2312 20063
mp 20042 20059 20064
subst 4042 5 17 20065 4313
mp 37 2312 20066
intro 20067
= 20043 220
imp 20069 3136
imp 132 20070
* 127 193
= 20072 221
= 127 5
imp 20073 20074
imp 12869 20075
all 20076
spec 226 17 2312
spec 20077 5 20078
spec 20071 1 20079
mp 117 20080 2312
mp 222 20081 2312
mp 37 2312 20082
intro 20083
mp 20041 20068 20084
intro 20085
dne 20086
intro 20087
gen 20088
gen 20089
gen 20090
mp 230 20040 20091
intro 20092
= 18750 0
= 127 128
= 1 4634
refl 4577
law 20097
subst 20096 4577 112 16009 20098
subst 20095 0 1 19068 20099
subst 9490 113 17 2312 20100
intro 20101
= 19326 0
= 8119 0
imp 20104 191
spec 218 64 2312
spec 20105 1 20106
+ 8032 5
= 20108 1
= 1 19464
mulS 1 5
law 20111
refl 18750
law 20113
subst 20110 18750 19326 20112 20114
subst 20109 18750 0 2312 20115
mp 20103 20107 20116
mp 191 20102 20117
intro 20118
+ 20060 18750
+ 20060 0
= 20120 20121
+ 1 19464
= 20123 2566
= 19464 0
imp 20124 20125
+ 1 19469
= 20127 13
= 19469 5
imp 20128 20129
all 20130
spec 46 18750 2312
spec 20131 0 20132
spec 20126 20060 20133
* 127 168
+ 20135 19464
= 20136 1
* 113 6
* 6299 168
= 20139 1
* 17 6
* 112 168
= 20142 1
+ 20135 0
= 1 20144
add0 20060
law 20146
refl 20121
law 20148
subst 20145 20121 20060 20147 20149
= 1 20135
refl 20060
law 20152
subst 20151 20060 20141 2312 20153
subst 20143 20060 20121 20150 20154
* 1 168
= 20139 20156
refl 20138
law 20158
subst 20157 113 17 2312 20159
subst 20140 20141 20121 20155 20160
+ 7320 112
+ 64 20162
+ 1 20163
= 1 20139
* 12879 5796
+ 5 127
* 20167 17532
= 20168 1
+ 1 64
+ 20170 20162
+ 17784 1
+ 5 8119
= 20172 20173
spec 22 64 15036
spec 20174 20162 20175
* 1 5796
* 112 5796
+ 20177 20178
* 5 17532
* 127 17532
+ 20180 20181
= 20182 1
+ 20170 20178
+ 17784 20181
= 20185 20172
= 20181 1
+ 112 7320
spec 15461 7320 15462
+ 15858 148
* 127 51
+ 20191 146
= 20192 1
+ 112 148
+ 127 146
= 20195 128
refl 20194
law 20197
subst 20196 148 7320 16379 20198
= 20192 18094
spec 53 112 2312
refl 20190
law 20202
subst 20200 15858 112 20201 20203
subst 20193 20194 20188 20199 20204
* 127 313
+ 20191 7835
= 20206 20207
spec 17862 51 17863
spec 20208 5 20209
subst 20187 20190 20188 20205 20210
subst 20187 20188 20162 20189 20211
refl 20184
law 20213
subst 20186 20178 20162 20212 20214
+ 1 20181
= 20182 20216
= 20180 1
+ 52 64
+ 4765 8032
+ 1 8032
= 20220 20221
refl 20219
law 20223
subst 20222 52 1 3118 20224
spec 15149 5 15150
subst 20218 20219 20170 20225 20226
refl 20179
law 20228
subst 20217 20177 20170 20227 20229
subst 20183 20184 20171 20215 20230
* 20167 1
+ 59 7835
= 20232 20233
spec 79 112 15160
spec 20234 5796 20235
subst 20169 20179 20171 20231 20236
subst 20169 20171 20164 20176 20237
* 12879 6
* 20167 168
= 20240 20232
refl 20239
law 20242
subst 20241 6 5796 17563 20243
spec 15461 1 15462
subst 20157 113 12879 20245 20159
subst 20140 20239 20166 20244 20246
subst 20140 20166 20164 20238 20247
subst 20165 20138 20164 20248 20159
+ 20162 20170
+ 7367 127
+ 20251 17784
= 20252 1
+ 64 112
+ 1 20254
+ 7320 20255
+ 8032 127
+ 5 20257
+ 7367 20258
= 20259 1
+ 7320 20254
+ 1 20261
+ 7367 20257
+ 5 20263
= 20264 8
+ 7367 8119
+ 8032 16991
= 20266 20267
spec 17986 64 17987
spec 20268 112 20269
refl 20262
law 20271
subst 20265 20261 20163 20270 20272
spec 17986 1 17987
spec 16993 20254 20274
subst 20260 20262 20164 20273 20275
+ 112 20170
+ 7320 20277
+ 127 17784
+ 7367 20279
= 20280 16991
= 20279 1
+ 112 64
+ 1 20283
+ 127 8032
+ 5 20285
= 20286 8
spec 15461 64 15462
refl 20284
law 20289
subst 20287 20283 20254 20288 20290
spec 15482 64 15483
subst 20282 20284 20255 20291 20292
refl 20278
law 20294
subst 20281 20277 20255 20293 20295
+ 20251 1
+ 7367 128
= 20297 20298
+ 7322 5
+ 20300 1
= 20301 17982
all 20302
spec 23 7320 2312
spec 20303 112 20304
spec 20299 20170 20305
subst 20253 20278 20256 20296 20306
subst 20253 20256 20164 20276 20307
+ 20162 18750
+ 20251 19464
= 20310 20297
= 19464 1
= 19464 59
subst 20313 6 5796 17563 20114
subst 20312 20177 20170 20227 20314
refl 20309
law 20316
subst 20311 18750 20170 20315 20317
= 20136 20123
= 20135 1
= 20135 7835
subst 20321 6 5796 17563 20153
subst 20320 20178 20162 20212 20322
refl 20120
law 20324
subst 20319 20060 20162 20323 20325
subst 20137 20309 20250 20318 20326
subst 20137 20250 20164 20308 20327
subst 20137 20164 20138 20249 20328
subst 20137 20138 20121 20161 20329
mp 20122 20134 20330
mp 20094 20119 20331
mp 3136 2312 20332
intro 20333
gen 20334
mp 116 2312 20335
intro 20336
dne 20337
intro 20338
intro 20339
gen 20340
gen 20341
gen 20342
mp 227 20093 20343
intro 20344
+ 5 193
= 20346 0
imp 20347 2330
imp 217 20348
all 20349
= 2566 0
imp 20351 1434
ind 217
mp 20352 20353 9393
= 9 0
nz 8
law 20356
s 18
= 20358 1
+ 17 6
= 1 20360
addS 5 1
law 20362
refl 20346
law 20364
subst 20361 20346 9 20363 20365
subst 20359 20346 0 2312 20366
mp 20355 20357 20367
intro 20368
dne 20369
intro 20370
intro 20371
gen 20372
mp 20350 20354 20373
gen 20374
mp 219 20345 20375
intro 20376
spec 12037 1 12038
mp 108 20378 2312
mp 187 20379 2312
mp 186 9411 20380
mp 204 20381 2312
mp 4535 9395 20382
intro 20383
dne 20384
intro 20385
intro 20386
gen 20387
gen 20388
mp 215 20377 20389
intro 20390
mp 192 19065 2312
spec 1303 1 2312
= 3261 1
= 1 133
refl 135
law 20396
subst 20395 135 17 2312 20397
subst 3164 17 135 20398 3166
= 3261 128
+ 51 12879
+ 112 193
+ 127 6
= 1 20403
= 20403 1
+ 112 313
+ 127 5796
= 20407 1
+ 51 113
+ 51 6299
= 20410 313
refl 20409
law 20412
subst 20411 113 12879 20245 20413
+ 127 313
+ 51 128
= 20415 20416
spec 15473 51 15474
spec 20417 1 20418
subst 20408 20409 20401 20414 20419
= 20403 128
refl 20402
law 20422
subst 20421 193 313 2582 20423
subst 20405 20406 20401 20420 20424
subst 20404 20402 20401 20425 20423
+ 2043 1
+ 2614 5
= 20428 1
+ 2614 1
= 20430 20416
spec 5800 112 5801
spec 20431 1 20432
subst 20429 20409 20401 20414 20433
= 3261 13
refl 740
law 20436
subst 20435 380 2043 16019 20437
subst 20394 20427 20401 20434 20438
subst 20394 20401 20402 20426 20439
subst 20400 193 5 18304 20440
subst 20394 135 17 20399 20441
mp 1264 20393 20442
intro 20443
mp 1305 2312 20444
intro 20445
gen 20446
mp 196 20392 20447
intro 20448
dne 20449
mp 1267 2312 20450
intro 20451
= 112 113
= 1 4577
refl 4569
law 20455
subst 20454 4569 17 17932 20456
subst 20453 0 1 19068 20457
subst 3140 25 5 2312 20458
mp 37 2312 20459
intro 20460
dne 20461
mp 1267 2312 20462
intro 20463
mp 192 20452 20464
intro 20465
dne 20466
mp 1267 2312 20467
intro 20468
gen 20469
mp 107 2312 20470
intro 20471
dne 20472
intro 20473
intro 20474
gen 20475
gen 20476
mp 211 20391 20477
intro 20478
= 8 168
imp 20480 89
all 20481
imp 20482 89
imp 238 20483
all 20484
imp 206 20485
all 20486
imp 97 89
imp 20488 2462
all 20489
ind 206
mp 97 2312 16615
intro 20492
dne 20493
intro 20494
gen 20495
mp 20490 20491 20496
= 25 380
imp 20498 89
all 20499
imp 20500 89
spec 175 1 2312
spec 174 17 20502
spec 20055 1 2312
= 637 6
imp 20505 89
all 20506
imp 20507 89
imp 710 20508
spec 175 17 2312
spec 20509 1 20510
mp 121 20511 2312
subst 3145 193 5 18304 20512
mp 1267 2312 20513
intro 20514
mp 369 20504 20515
mp 361 20503 20516
subst 19451 193 5 18304 20517
mp 20501 2312 20518
intro 20519
gen 20520
mp 196 20392 20521
intro 20522
dne 20523
mp 20483 2312 20524
intro 20525
spec 97 6 2312
subst 19385 0 1 19068 20527
mp 20483 2312 20528
intro 20529
mp 192 20526 20530
intro 20531
dne 20532
intro 20533
gen 20534
intro 20535
gen 20536
mp 20487 20497 20537
mp 207 20479 20538
intro 20539
imp 2330 89
= 6 193
imp 20542 89
all 20543
imp 20544 89
imp 20541 20545
imp 198 20546
all 20547
imp 1434 89
= 0 193
imp 20550 89
all 20551
imp 20552 89
imp 20549 20553
ind 198
mp 1434 2312 9392
intro 20556
dne 20557
intro 20558
mp 20554 20555 20559
= 193 193
spec 20543 1 2312
mp 20561 20562 2584
intro 20563
intro 20564
intro 20565
gen 20566
mp 20548 20560 20567
mp 199 20540 20568
intro 20569
spec 110 1 2312
spec 109 5 20571
subst 4042 5 1 2312 4313
mp 4315 20572 20573
mp 204 9412 20574
mp 4535 9395 20575
intro 20576
intro 20577
gen 20578
gen 20579
mp 190 20570 20580
intro 20581
nz 1
law 20583
= 20346 2568
+ 1 6
= 20586 2566
= 6 0
imp 20587 20588
+ 1 168
= 20590 13
= 168 5
imp 20591 20592
all 20593
spec 46 193 2312
spec 20594 0 20595
spec 20589 5 20596
= 20360 1
= 1 4569
refl 2568
law 20600
subst 20599 2568 5 4760 20601
subst 17531 5 2568 20602 2312
+ 17 5796
= 20604 1
+ 17 313
= 20606 17541
spec 15316 51 15317
spec 20607 1 20608
subst 20605 5798 17528 17539 20609
= 20360 25
subst 20611 193 313 2582 20365
subst 20598 16473 17528 20610 20612
subst 20598 17528 7 17568 20613
subst 20598 7 2568 20603 20614
mp 20585 20597 20615
mp 2330 20584 20616
mp 89 2312 20617
intro 20618
gen 20619
mp 179 2312 20620
intro 20621
dne 20622
intro 20623
gen 20624
mp 182 20582 20625
intro 20626
spec 19731 1 2312
+ 380 5
= 20629 193
= 1 135
refl 25
law 20632
subst 20631 25 5 2312 20633
subst 4042 5 25 20634 4313
= 20629 1
+ 51 42
s 25
s 135
= 1 20639
= 20639 1
+ 42 51
+ 5 112
+ 20643 51
= 20644 1
+ 1 17532
spec 16474 17 16476
+ 1 17549
+ 5 16002
= 20649 8
refl 20648
law 20651
subst 20650 17549 17532 17927 20652
+ 20643 1
= 20654 15314
spec 22 17 15036
spec 20655 51 20656
subst 20645 20648 20646 20653 20657
subst 20645 20646 20637 20647 20658
s 42
= 1 20644
+ 42 0
s 20662
+ 20643 0
s 20664
= 20665 193
add0 42
law 20667
refl 20663
law 20669
subst 20666 20662 42 20668 20670
addS 42 0
law 20672
subst 20645 20663 20660 20671 20673
refl 20642
law 20675
subst 20661 20642 20660 20674 20676
= 20639 193
spec 12880 1 12881
refl 20638
law 20680
subst 20678 25 42 20679 20681
subst 20641 20660 20642 20677 20682
subst 20641 20642 20637 20659 20683
subst 20640 20638 20637 20684 20681
+ 2043 5
= 20686 1
+ 51 135
= 20688 313
refl 17541
law 20690
subst 20689 25 42 20679 20691
= 20427 20409
spec 5800 17 5801
spec 20693 1 20694
subst 20687 17541 20637 20692 20695
= 20629 13
refl 169
law 20698
subst 20697 168 17532 17942 20699
subst 20636 17540 20637 20696 20700
subst 20636 20637 20638 20685 20701
subst 20630 25 5 20635 20702
mp 170 20628 20703
intro 20704
mp 19733 2312 20705
intro 20706
gen 20707
mp 107 2312 20708
intro 20709
dne 20710
intro 20711
gen 20712
gen 20713
mp 176 20627 20714
intro 20715
spec 130 1 2312
+ 113 5
= 20718 18
= 6300 113
= 6299 112
imp 20720 20721
= 12575 8
= 12574 5
imp 20723 20724
all 20725
spec 40 113 2312
spec 20726 17 20727
spec 20722 5 20728
+ 6299 17
= 20730 1
+ 1 20643
+ 133 5
= 1 20733
= 20733 1
+ 17 127
+ 20736 5
= 20737 1
+ 5 12879
spec 32 112 15332
+ 17 6299
= 20741 25
refl 15314
law 20743
subst 20742 113 12879 20245 20744
+ 20736 1
+ 17 128
= 20746 20747
spec 14995 112 14996
spec 20748 1 20749
subst 20738 15314 20739 20745 20750
subst 20738 20739 20732 20740 20751
= 20733 13
spec 15461 5 15462
refl 159
law 20755
subst 20753 135 20643 20754 20756
subst 20735 20654 20732 20752 20757
subst 20734 159 20732 20758 20756
+ 12879 5
+ 20167 17
= 20761 1
+ 1 135
+ 5 133
= 20764 8
refl 20763
law 20766
subst 20765 135 20643 20754 20767
+ 20167 1
= 20769 15481
spec 22 112 15036
spec 20770 5 20771
subst 20762 20763 20732 20768 20772
= 20730 42
refl 20718
law 20775
subst 20774 113 12879 20245 20776
subst 20731 20760 20732 20773 20777
subst 20731 20732 159 20759 20778
subst 20731 159 18 2312 20779
mp 20719 20729 20780
mp 114 20717 20781
intro 20782
mp 132 2312 20783
intro 20784
gen 20785
mp 162 2312 20786
intro 20787
dne 20788
intro 20789
gen 20790
gen 20791
gen 20792
mp 167 20716 20793
intro 20794
+ 7824 1
= 20796 146
imp 20797 89
all 20798
imp 20799 89
+ 7826 1
= 20801 7824
imp 20802 89
all 20803
imp 20804 89
+ 7320 7835
+ 7824 20806
= 20807 146
spec 20803 20806 2312
+ 7367 64
+ 7826 20810
= 20811 6247
= 1 14893
refl 553
law 20814
subst 20813 553 127 2312 20815
subst 10262 127 553 20816 10401
* 14893 5
+ 7367 20818
+ 7826 20819
* 14893 1
= 20820 20821
= 1 6299
refl 113
law 20824
subst 20823 113 17 2312 20825
subst 3164 17 113 20826 3166
= 20820 1
+ 7320 7322
+ 7885 20829
+ 64 20830
* 553 113
* 14893 6299
= 1 20833
= 20833 1
+ 5 446
* 20836 12879
+ 17 590
* 20838 20167
= 20839 1
+ 64 7320
+ 7885 7322
+ 20841 20842
+ 8032 7367
+ 7887 7339
+ 20844 20845
= 20846 1
+ 7320 20842
+ 64 20848
+ 7367 20845
+ 8032 20850
= 20851 8119
+ 7367 14967
+ 7887 16991
= 20853 20854
spec 17986 7885 17987
spec 20855 7322 20856
refl 20849
law 20858
subst 20852 20848 20830 20857 20859
+ 20844 1
= 20861 20267
spec 9046 7320 9047
spec 20862 20842 20863
subst 20847 20849 20831 20860 20864
* 5 12879
* 446 12879
+ 20866 20867
* 17 20167
* 590 20167
+ 20869 20870
= 20871 1
+ 20841 20867
+ 20844 20870
= 20874 20861
= 20870 1
+ 7894 7824
+ 7896 7826
= 20878 1
+ 7885 7824
+ 7887 7826
= 20881 14967
refl 20880
law 20883
subst 20882 7824 7322 7829 20884
+ 1 7826
= 20878 20886
refl 20877
law 20888
subst 20887 7894 7885 7900 20889
subst 20879 20880 20842 20885 20890
* 590 8
+ 7896 6191
= 20892 20893
spec 7975 1 7976
spec 20894 112 20895
subst 20876 20877 20842 20891 20896
refl 20873
law 20898
subst 20875 20867 20842 20897 20899
+ 1 20870
= 20871 20901
= 20869 1
+ 59 7320
+ 69 7367
= 20905 17806
refl 20904
law 20907
subst 20906 59 64 8133 20908
spec 72 112 8568
subst 20903 20904 20841 20909 20910
refl 20868
law 20912
subst 20902 20866 20841 20911 20913
subst 20872 20873 20843 20900 20914
* 20838 1
+ 70 6191
= 20916 20917
spec 8167 446 8168
spec 20918 12879 20919
subst 20840 20868 20843 20915 20920
subst 20840 20843 20831 20865 20921
* 20836 113
* 20838 6299
= 20924 20916
refl 20923
law 20926
subst 20925 113 12879 20245 20927
* 1 6299
= 20833 20929
spec 5902 5 5903
refl 20832
law 20932
subst 20930 553 20836 20931 20933
subst 20835 20923 20837 20928 20934
subst 20835 20837 20831 20922 20935
subst 20834 20832 20831 20936 20933
+ 7885 7320
+ 64 20938
+ 7322 20939
+ 7887 7367
+ 8032 20941
+ 7339 20942
= 20943 1
+ 7322 20938
+ 64 20945
+ 7339 20941
+ 8032 20947
= 20948 8119
= 20947 1
+ 7322 7320
+ 7885 20951
+ 7339 7367
+ 7887 20953
= 20954 14967
+ 7339 1
+ 1 7339
= 20956 20957
spec 15 7322 2312
spec 20958 7320 20959
refl 20952
law 20961
subst 20955 20951 20829 20960 20962
+ 7339 14967
+ 7887 20956
= 20964 20965
+ 7361 8
+ 7361 1
+ 5 20968
= 20967 20969
all 20970
spec 34 7322 2312
spec 20971 7885 20972
spec 20966 7320 20973
subst 20950 20952 20830 20963 20974
refl 20946
law 20976
subst 20949 20945 20830 20975 20977
+ 7339 8119
+ 8032 20956
= 20979 20980
spec 20971 64 20972
spec 20981 20938 20982
subst 20944 20946 20831 20978 20983
* 553 1
+ 7320 20985
+ 7322 20986
+ 7339 20819
= 20988 20956
= 20819 1
+ 64 7885
+ 7320 20991
+ 8032 7887
+ 7367 20993
= 20994 1
+ 7320 7885
+ 64 20996
+ 7367 7887
+ 8032 20998
= 20999 8119
spec 17807 7885 17808
refl 20997
law 21002
subst 21000 20996 20938 21001 21003
spec 20268 7885 20269
subst 20995 20997 20939 21004 21005
= 20819 16991
= 20818 1
* 20836 1
* 20838 5
= 21010 1
+ 59 7894
+ 69 7896
= 21013 1
+ 64 7894
+ 8032 7896
= 21016 8119
refl 21015
law 21018
subst 21017 7894 7885 7900 21019
= 21013 8582
refl 21012
law 21022
subst 21021 59 64 8133 21023
subst 21014 21015 20991 21020 21024
spec 20918 1 20919
subst 21011 21012 20991 21025 21026
= 20818 64
refl 20985
law 21029
subst 21028 553 20836 20931 21030
subst 21008 21009 20991 21027 21031
refl 20986
law 21033
subst 21007 20985 20991 21032 21034
subst 20990 20992 20939 21006 21035
refl 20987
law 21037
subst 20989 20986 20939 21036 21038
+ 1 20819
= 20820 21040
+ 7824 20986
refl 21042
law 21043
subst 21041 7824 7322 7829 21044
subst 20828 20987 20940 21039 21045
subst 20828 20940 20831 20984 21046
subst 20828 20831 20832 20937 21047
subst 20822 113 17 20827 21048
subst 20812 553 127 20817 21049
mp 20808 20809 21050
intro 21051
mp 20805 2312 21052
intro 21053
gen 21054
mp 116 2312 21055
intro 21056
dne 21057
mp 20800 2312 21058
intro 21059
gen 21060
mp 131 2312 21061
intro 21062
dne 21063
intro 21064
intro 21065
gen 21066
gen 21067
gen 21068
gen 21069
mp 158 20795 21070
intro 21071
+ 1177 1
= 21073 133
imp 21074 89
all 21075
imp 21076 89
+ 9311 1
= 21078 1177
imp 21079 89
all 21080
imp 21081 89
+ 1177 8
= 21083 133
spec 21080 8 2312
+ 9311 18
= 21086 12879
+ 14893 1
= 21086 21088
= 21086 1
+ 112 446
+ 5 21091
+ 1 21092
+ 553 113
+ 14893 6299
= 1 21095
= 21095 1
+ 20836 12879
+ 20838 20167
= 21099 1
+ 1 21091
+ 5 21101
spec 32 21091 15332
+ 446 12879
+ 5 21104
+ 590 20167
+ 17 21106
= 21107 25
= 21106 1
+ 1 1177
+ 5 9311
= 21111 8
spec 5902 112 5903
refl 21110
law 21114
subst 21112 1177 21091 21113 21115
+ 590 8
+ 5 1030
= 21117 21118
spec 5762 1 5763
spec 21119 112 21120
subst 21109 21110 21101 21116 21121
refl 21105
law 21123
subst 21108 21104 21101 21122 21124
+ 20838 1
+ 17 1030
= 21126 21127
spec 14995 446 14996
spec 21128 12879 21129
subst 21100 21105 21102 21125 21130
subst 21100 21102 21093 21103 21131
+ 20836 113
+ 20838 6299
= 21134 21126
refl 21133
law 21136
subst 21135 113 12879 20245 21137
+ 1 6299
= 21095 21139
refl 21094
law 21141
subst 21140 553 20836 20931 21142
subst 21097 21133 21098 21138 21143
subst 21097 21098 21093 21132 21144
subst 21096 21094 21093 21145 21142
+ 21091 13
+ 127 590
+ 21148 15045
= 21149 1
+ 1 20836
+ 112 21151
+ 5 20838
+ 127 21153
= 21154 1
+ 112 20836
+ 1 21156
+ 127 20838
+ 5 21158
= 21159 8
+ 127 25
= 21161 20747
spec 15473 5 15474
spec 21162 446 21163
refl 21157
law 21165
subst 21160 21156 21092 21164 21166
spec 15482 20836 15483
subst 21155 21157 21093 21167 21168
+ 446 13
+ 112 21170
+ 590 15045
+ 127 21172
= 21173 128
= 21172 1
+ 1 553
+ 5 14893
= 21177 8
refl 21176
law 21179
subst 21178 553 20836 20931 21180
spec 21119 5 21120
subst 21175 21176 21151 21181 21182
refl 21171
law 21184
subst 21174 21170 21151 21183 21185
+ 21148 1
+ 127 1030
= 21187 21188
+ 553 1
= 21190 15470
all 21191
spec 23 112 2312
spec 21192 446 21193
spec 21189 13 21194
subst 21150 21171 21152 21186 21195
subst 21150 21152 21093 21169 21196
+ 21091 8
+ 21148 18
= 21199 21187
refl 21198
law 21201
subst 21200 8 13 15274 21202
+ 1 18
= 21086 21204
refl 21083
law 21206
subst 21205 1177 21091 21113 21207
subst 21090 21198 21147 21203 21208
subst 21090 21147 21093 21197 21209
subst 21090 21093 21094 21146 21210
subst 21089 113 17 20827 21211
subst 21087 553 127 20817 21212
mp 21084 21085 21213
intro 21214
mp 21082 2312 21215
intro 21216
gen 21217
mp 116 2312 21218
intro 21219
dne 21220
mp 21077 2312 21221
intro 21222
gen 21223
mp 131 2312 21224
intro 21225
dne 21226
intro 21227
intro 21228
gen 21229
gen 21230
gen 21231
gen 21232
mp 145 21072 21233
intro 21234
= 6301 17
spec 19646 8 2312
+ 446 18
= 21238 1
= 21238 13
= 1 12574
subst 21241 6299 112 2312 12703
subst 4359 112 6299 21242 4361
+ 1 20167
+ 12574 5
= 1 21245
= 21245 1
+ 12876 5
= 21248 1
+ 5 10377
spec 32 127 15332
+ 17 553
= 21252 25
spec 9026 1 9027
refl 15481
law 21255
subst 21253 128 10377 21254 21256
+ 12876 1
+ 17 3269
= 21258 21259
spec 14995 127 14996
spec 21260 1 21261
subst 21249 15481 21250 21257 21262
subst 21249 21250 21244 21251 21263
= 21245 13
spec 9026 5 9027
refl 6300
law 21267
subst 21265 6299 20167 21266 21268
subst 21247 20769 21244 21264 21269
subst 21246 6300 21244 21270 21268
+ 127 13
+ 446 15045
= 21273 1
+ 5 12574
= 21275 8
refl 21139
law 21277
subst 21276 6299 20167 21266 21278
all 21119
spec 34 127 2312
spec 21280 1 21281
spec 15472 5 21282
subst 21274 21139 21244 21279 21283
= 21238 3269
refl 6301
law 21286
subst 21285 8 13 15274 21287
subst 21239 21272 21244 21284 21288
subst 21239 21244 6300 21271 21289
subst 21240 6299 112 21243 21290
subst 21239 113 17 20827 21291
mp 21236 21237 21292
intro 21293
mp 19648 2312 21294
intro 21295
gen 21296
mp 116 2312 21297
intro 21298
dne 21299
mp 14573 2312 21300
intro 21301
gen 21302
mp 116 2312 21303
intro 21304
dne 21305
intro 21306
intro 21307
gen 21308
gen 21309
gen 21310
mp 126 21235 21311
intro 21312
= 2568 1
spec 106 0 2312
= 4569 1
subst 21316 5 1 2312 4760
mp 21314 21315 21317
intro 21318
intro 21319
gen 21320
gen 21321
mp 111 21313 21322
intro 21323
= 2560 193
spec 100 51 2312
subst 2565 313 193 2585 2562
mp 21325 21326 21327
intro 21328
gen 21329
mp 103 21324 21330
intro 21331
spec 95 1 2312
spec 3 1 2312
mp 3 21333 21334
intro 21335
gen 21336
mp 98 21332 21337
intro 21338
= 2566 1
spec 90 0 2312
mp 21340 21341 2572
intro 21342
gen 21343
mp 93 21339 21344
intro 21345
* 69 193
* 17 221
= 21347 21348
imp 84 21349
all 21350
* 1 0
* 5 21352
= 1496 21353
ind 84
* 69 0
= 21356 1
* 5 0
* 17 0
= 21359 70
= 1 21358
mul0 1
law 21362
refl 21352
law 21364
subst 21361 21352 0 21363 21365
refl 21358
law 21367
subst 21360 0 21352 21366 21368
= 1 21359
mul0 5
law 21371
subst 21370 21358 0 21372 21368
subst 9437 21358 21353 21369 21373
mul0 59
law 21375
subst 21357 0 21353 21374 21376
mp 21354 21355 21377
* 430 6
= 21379 1
+ 82 69
* 430 5
+ 21382 430
= 21383 1
+ 83 69
+ 18227 430
= 21386 1
+ 59 5
* 17 21388
+ 69 17
* 112 21390
= 21391 335
= 1 20141
mulS 5 1
law 21394
refl 221
law 21396
subst 21393 221 21388 21395 21397
refl 21389
law 21399
subst 21392 21388 221 21398 21400
= 1 21391
+ 69 1
* 112 21403
+ 18227 335
= 21404 21405
spec 15872 59 15873
spec 21406 5 21407
subst 21402 21389 21385 21408 21400
subst 21387 21389 21348 21401 21409
= 21383 17337
refl 21381
law 21412
subst 21411 82 83 2312 21413
subst 21384 21385 21348 21410 21414
mulS 69 1
law 21416
subst 21380 21381 21348 21415 21417
intro 21418
gen 21419
mp 21351 21378 21420
gen 21421
gen 21422
mp 87 21346 21423
intro 21424
* 4835 5
= 21426 1
* 1 18
* 5 4835
= 21429 1
+ 8130 64
+ 7320 8032
= 21432 1
+ 70 64
+ 148 8032
+ 148 1
= 21435 21436
spec 66 1 2312
spec 65 5 21438
refl 21434
law 21440
subst 21437 64 59 21439 21441
= 21432 20221
spec 65 17 21438
refl 21431
law 21445
subst 21443 8130 70 21444 21446
subst 21433 21434 77 21442 21447
* 5 113
+ 7320 59
= 21449 21450
spec 73 17 15135
spec 21451 5 21452
subst 21430 21431 77 21448 21453
* 4835 1
* 1 4835
= 21455 21456
spec 66 18 2312
spec 21457 1 21458
subst 21427 21428 77 21454 21459
gen 21460
gen 21461
gen 21462
mp 81 21425 21463
intro 21464
* 17 20346
+ 69 220
= 21466 21467
imp 72 21468
all 21469
* 5 2566
+ 59 21358
= 21471 21472
ind 72
* 17 2568
= 21475 1
= 69 1
+ 59 0
+ 69 0
= 21479 21403
refl 21478
law 21481
subst 21480 0 21358 21373 21482
= 1 21479
add0 59
law 21485
subst 21484 21478 59 21486 21482
subst 21477 21478 21472 21483 21487
= 21475 70
refl 21471
law 21490
subst 21489 2566 1 2572 21491
subst 21476 59 21472 21488 21492
mp 21473 21474 21493
* 112 20360
= 21495 1
* 17 9
* 112 20358
= 21498 1
+ 68 17
* 112 18
+ 21501 112
= 21502 1
+ 71 17
+ 430 148
+ 21505 112
= 21506 1
+ 70 17
+ 69 21508
+ 148 112
+ 430 21510
+ 430 1
= 21511 21512
mulS 17 1
law 21514
subst 20061 220 21508 21515 20063
refl 21509
law 21517
subst 21513 21508 220 21516 21518
+ 21505 1
+ 430 21436
= 21520 21521
+ 10077 5
+ 21523 1
+ 10077 8
= 21524 21525
all 21526
spec 23 69 2312
spec 21527 70 21528
spec 21522 17 21529
subst 21507 21509 21467 21519 21530
= 21502 12879
refl 21500
law 21533
subst 21532 68 71 2312 21534
subst 21503 21504 21467 21531 21535
mulS 17 8
law 21537
subst 21499 21500 21467 21536 21538
= 21495 335
refl 21466
law 21541
subst 21540 20346 9 20363 21542
subst 21496 21497 21467 21539 21543
intro 21544
gen 21545
mp 21470 21494 21546
gen 21547
gen 21548
mp 75 21465 21549
intro 21550
= 221 19088
imp 65 21552
all 21553
= 21352 48
ind 65
= 21358 1
* 0 5
= 1 21558
spec 49 1 2312
refl 48
law 21561
subst 21559 48 0 21560 21562
subst 21557 0 48 21563 21363
mp 21555 21556 21564
= 20141 1
= 21390 1
+ 64 5
= 1 12053
spec 62 1 2312
spec 61 5 21570
refl 19088
law 21572
subst 21569 19088 21568 21571 21573
= 21390 42
refl 21388
law 21576
subst 21575 59 64 2312 21577
subst 21567 21568 19088 21574 21578
subst 21566 21388 19088 21579 21395
intro 21580
gen 21581
mp 21554 21565 21582
gen 21583
mp 67 21551 21584
intro 21585
* 6 193
+ 221 193
= 21587 21588
imp 61 21589
all 21590
+ 21352 0
= 19211 21592
ind 61
= 19215 1
+ 21358 0
= 1 21596
add0 21352
law 21598
refl 21592
law 21600
subst 21597 21592 21352 21599 21601
subst 9437 21352 21592 21602 21366
subst 21595 0 21592 21603 19219
mp 21593 21594 21604
* 168 6
= 21606 1
+ 278 168
= 21608 1
+ 60 6
+ 69 5
+ 21611 168
= 21612 1
+ 60 5
s 21614
+ 21611 17
s 21616
= 21617 1
+ 21388 1
s 21619
+ 21390 5
s 21621
= 21622 1
+ 21388 193
+ 21390 6
= 21625 20586
refl 21624
law 21627
subst 21626 21388 221 21398 21628
= 1 21625
addS 21388 1
law 21631
subst 21630 21624 21620 21632 21628
subst 21623 21624 21588 21629 21633
= 21617 193
+ 21611 1
+ 21403 5
= 21636 21637
+ 523 1
+ 21512 5
= 21639 21640
all 21641
spec 29 59 2312
spec 21642 1 21643
spec 21638 5 21644
refl 21615
law 21646
subst 21635 21614 21619 21645 21647
subst 21618 21620 21588 21634 21648
addS 60 5
law 21650
subst 21613 21615 21588 21649 21651
= 21608 20590
subst 21653 58 60 2312 19339
subst 21609 21610 21588 21652 21654
mulS 6 1
law 21656
subst 21607 19337 21588 21655 21657
intro 21658
gen 21659
mp 21591 21605 21660
gen 21661
mp 63 21586 21662
intro 21663
* 51 193
= 21665 193
imp 56 21666
all 21667
* 51 0
= 21669 0
ind 56
mul0 51
law 21672
mp 21670 21671 21673
* 51 6
= 21675 1
+ 55 51
+ 244 51
= 21678 1
+ 55 0
s 21680
+ 244 0
s 21682
= 21683 1
s 55
= 245 193
refl 21685
law 21687
subst 21686 55 1 2312 21688
= 21683 193
add0 55
law 21691
refl 21681
law 21693
subst 21690 21680 55 21692 21694
subst 21684 21685 193 21689 21695
addS 55 0
law 21697
subst 21679 21681 193 21696 21698
mulS 51 1
law 21700
subst 21676 21677 193 21699 21701
intro 21702
gen 21703
mp 21668 21674 21704
mp 57 21664 21705
intro 21706
= 4765 1
+ 21352 1
+ 21358 5
= 21710 1
= 21710 13
refl 21709
law 21713
subst 21712 21352 0 21363 21714
subst 21711 2 1 21334 21715
mulS 1 0
law 21717
subst 21708 21709 1 21716 21718
gen 21719
mp 54 21707 21720
intro 21721
* 0 193
= 21723 0
imp 49 21724
all 21725
* 0 0
= 21727 0
ind 49
mul0 0
law 21730
mp 21728 21729 21731
* 0 6
= 21733 1
+ 48 0
+ 21558 0
= 21736 1
add0 48
law 21738
subst 21737 48 0 2312 21739
mulS 0 1
law 21741
subst 21734 21735 0 21740 21742
intro 21743
gen 21744
mp 21726 21732 21745
mp 50 21722 21746
intro 21747
= 113 25
imp 21749 3136
= 128 8
imp 21751 20074
all 21752
spec 40 17 2312
spec 21753 5 21754
spec 21750 1 21755
= 135 1
= 20643 1
spec 14 5 2561
subst 21758 13 8 21759 2312
subst 21757 42 8 21760 20679
mp 36 21756 21761
intro 21762
gen 21763
gen 21764
gen 21765
mp 47 21748 21766
intro 21767
+ 17 193
= 21769 20346
imp 21770 37
imp 38 21771
all 21772
= 2568 2566
imp 21774 104
ind 38
subst 21316 2566 1 2572 2312
subst 4155 2568 1 21777 20602
intro 21778
mp 21775 21776 21779
= 20638 9
inj 25 8
law 21782
+ 112 6
= 21784 1
subst 21785 20346 9 20363 2312
= 1 21784
addS 17 1
law 21788
refl 21769
law 21790
subst 21787 21769 20638 21789 21791
subst 20641 21769 9 21786 21792
mp 21781 21783 21793
mp 36 2312 21794
intro 21795
intro 21796
gen 21797
mp 21773 21780 21798
gen 21799
gen 21800
mp 41 21768 21801
intro 21802
+ 112 18
= 21804 1
+ 4835 5
= 21806 1
+ 15045 1
+ 17 112
+ 21809 1
= 21810 15733
spec 14995 17 14996
spec 21811 1 21812
= 21806 13
spec 12880 5 12881
refl 19
law 21816
subst 21814 18 15045 21815 21817
subst 21807 21808 31 21813 21818
= 1 21806
+ 4835 1
= 21821 15732
spec 6303 5 6304
spec 21822 1 21823
subst 21820 19 20 21824 21817
subst 21805 19 31 21819 21825
gen 21826
gen 21827
gen 21828
mp 35 21803 21829
intro 21830
+ 17 13
+ 135 17
= 1 21833
spec 6303 1 6304
spec 14994 5 21835
refl 26
law 21837
subst 21834 26 21832 21836 21838
= 21804 113
refl 20
law 21841
subst 21840 8 13 15274 21842
subst 21805 21832 26 21839 21843
subst 21807 20 26 21844 21824
gen 21845
gen 21846
gen 21847
mp 30 21831 21848
intro 21849
+ 18 193
+ 17 20346
= 21851 21852
imp 21 21853
all 21854
+ 8 0
+ 5 2566
= 21856 21857
ind 21
+ 18 0
= 21860 1
= 18 25
= 1 2568
refl 2566
law 21864
subst 21863 2566 1 2572 21865
subst 21862 1 2566 21866 4375
add0 8
law 21868
subst 21861 8 21857 21867 21869
mp 21858 21859 21870
+ 4835 6
= 21872 1
s 19
s 21806
= 21875 1
s 20
s 21804
= 21878 1
+ 17 9
+ 112 20358
= 21881 113
refl 21880
law 21883
subst 21882 9 20346 20366 21884
= 1 21881
addS 17 8
law 21887
subst 21886 21880 21877 21888 21884
subst 21879 21880 21852 21885 21889
= 21875 193
refl 21874
law 21892
subst 21891 19 20 2312 21893
subst 21876 21877 21852 21890 21894
addS 18 1
law 21896
subst 21873 21874 21852 21895 21897
intro 21898
gen 21899
mp 21855 21871 21900
gen 21901
gen 21902
mp 24 21850 21903
intro 21904
= 20346 17523
imp 14 21906
all 21907
= 2566 2
ind 14
= 1 2760
refl 2
law 21912
subst 21911 2 1 21334 21913
subst 21314 1 2 21914 2572
mp 21909 21910 21915
s 13
= 1 17526
spec 11 1 2312
spec 10 5 21919
subst 21918 17523 21917 21920 17574
= 20358 193
refl 9
law 21923
subst 21922 8 13 2312 21924
subst 20359 21917 17523 21921 21925
subst 20598 9 17523 21926 20363
intro 21927
gen 21928
mp 21908 21916 21929
gen 21930
mp 16 21905 21931
intro 21932
+ 6 193
s 20346
= 21934 21935
imp 10 21936
all 21937
+ 193 0
= 21939 2567
ind 10
+ 6 0
= 21942 1
subst 20542 1 2566 21866 2584
add0 193
law 21945
subst 21943 193 2567 21944 21946
mp 21940 21941 21947
+ 168 6
= 21949 1
s 7
s 17529
= 21952 1
s 9
s 20358
= 21955 193
refl 21954
law 21957
subst 21956 9 20346 20366 21958
= 21952 193
refl 21951
law 21961
subst 21960 7 9 2312 21962
subst 21953 21954 21935 21959 21963
addS 6 1
law 21965
subst 21950 21951 21935 21964 21966
intro 21967
gen 21968
mp 21938 21948 21969
gen 21970
mp 12 21933 21971
intro 21972
+ 0 193
= 21974 193
imp 3 21975
all 21976
+ 0 0
= 21978 0
ind 3
mp 21979 21980 4471
+ 0 6
= 21982 1
s 2
s 2760
= 21985 193
refl 21984
law 21987
subst 21986 2 1 2312 21988
addS 0 1
law 21990
subst 21983 21984 193 21989 21991
intro 21992
gen 21993
mp 21977 21981 21994
mp 4 21973 21995"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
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
    (link Peanis.Theory.pa target part8.rest 5 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = (Nat.succ 0)) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ 0) + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ 0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = (Nat.succ 0))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((Nat.succ 0) + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ 0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ 0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ 0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = n0)))) :=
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
