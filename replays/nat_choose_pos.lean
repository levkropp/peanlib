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
+ 28 1
= 230 0
imp 231 5
all 232
imp 233 5
imp 229 234
all 235
imp 8 236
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
= 721 219
imp 875 89
all 876
imp 877 89
+ 224 112
= 17 879
imp 880 89
all 881
imp 882 89
imp 883 89
imp 878 884
imp 885 89
imp 886 89
imp 274 887
imp 888 89
imp 889 89
imp 232 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
= 1 51
imp 898 899
all 900
= 721 842
imp 902 89
all 903
imp 904 89
+ 847 112
= 17 906
imp 907 89
all 908
imp 909 89
imp 910 89
imp 905 911
imp 912 89
imp 913 89
imp 836 914
imp 915 89
imp 916 89
imp 232 917
imp 918 89
imp 919 89
all 920
imp 921 89
imp 922 89
all 923
imp 924 89
= 169 575
imp 926 89
all 927
imp 928 89
imp 929 271
all 930
all 931
* 619 5
s 933
= 721 934
imp 935 89
all 936
imp 937 89
* 1 934
+ 939 112
= 17 940
imp 941 89
all 942
imp 943 89
imp 944 89
imp 938 945
imp 946 89
imp 947 89
imp 932 948
imp 949 89
imp 950 89
imp 232 951
imp 952 89
imp 953 89
all 954
imp 955 89
imp 956 89
all 957
imp 958 89
* 168 1
= 5 960
imp 961 89
imp 959 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 925 967
all 968
all 969
imp 828 300
all 971
all 972
= 618 934
imp 974 89
all 975
imp 976 89
+ 939 127
= 17 978
imp 979 89
all 980
imp 981 89
imp 982 89
imp 977 983
imp 984 89
imp 985 89
imp 932 986
imp 987 89
imp 988 89
imp 232 989
imp 990 89
imp 991 89
all 992
imp 993 89
imp 994 89
all 995
imp 996 89
imp 959 104
imp 997 998
all 999
all 1000
all 1001
s 575
+ 1003 1
= 1004 568
imp 1005 89
all 1006
imp 1007 89
= 127 0
imp 1008 1009
+ 568 1
= 1011 575
imp 1012 89
all 1013
imp 1014 89
+ 779 112
v n10
= 1016 1017
v n15
= 169 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 271
all 1024
all 1025
+ 619 1
v n13
s 1028
* 1029 5
s 1030
= 1027 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 420
= 17 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 89
imp 1026 1045
imp 1046 89
imp 1047 89
imp 232 1048
imp 1049 89
imp 1050 89
all 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
v n14
= 169 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 271
all 1062
all 1063
v n12
s 1065
* 1066 5
s 1067
= 618 1068
imp 1069 89
all 1070
imp 1071 89
* 1 1068
+ 1073 127
= 17 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1072 1079
imp 1080 89
imp 1081 89
imp 1064 1082
imp 1083 89
imp 1084 89
imp 232 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
= 169 746
imp 1094 89
all 1095
imp 1096 89
imp 1097 271
all 1098
all 1099
* 829 5
s 1101
= 721 1102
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
imp 232 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 89
all 1125
imp 1126 89
* 59 746
= 1128 17
imp 1129 89
imp 1127 1130
imp 1131 89
imp 1132 89
imp 1093 1133
imp 1134 89
imp 1135 89
imp 1056 1136
imp 1137 89
imp 1138 89
imp 1018 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
all 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1015 1153
imp 1154 89
imp 1010 1155
imp 1156 89
+ 420 112
= 1158 568
v n11
= 169 1160
imp 1161 89
all 1162
imp 1163 89
imp 1164 271
all 1165
all 1166
s 779
* 1168 5
s 1169
= 1027 1170
imp 1171 89
all 1172
imp 1173 89
* 1 1170
+ 1175 420
= 17 1176
imp 1177 89
all 1178
imp 1179 89
imp 1180 89
imp 1174 1181
imp 1182 89
imp 1183 89
imp 1167 1184
imp 1185 89
imp 1186 89
imp 232 1187
imp 1188 89
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
= 169 1017
imp 1196 89
all 1197
imp 1198 89
imp 1199 271
all 1200
all 1201
s 746
* 1203 5
s 1204
= 618 1205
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
imp 1202 1219
imp 1220 89
imp 1221 89
imp 232 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
* 59 127
= 1231 17
imp 1127 1232
imp 1230 1233
imp 1195 1234
imp 1159 1235
imp 1157 1236
all 1237
all 1238
all 1239
all 1240
all 1241
all 1242
all 1243
= 721 17
imp 1245 89
all 1246
imp 1247 89
imp 1248 191
imp 1232 89
imp 1127 1250
imp 1251 89
imp 1252 89
imp 1230 1253
imp 1254 89
imp 1255 89
imp 1195 1256
imp 1257 89
imp 1258 89
imp 1159 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 431 1273
imp 1274 89
imp 1249 1275
imp 1276 89
imp 1277 300
imp 431 1278
all 1279
all 1280
all 1281
= 113 127
imp 1283 89
all 1284
imp 1285 89
= 618 112
imp 1287 89
all 1288
imp 1289 89
imp 1290 191
+ 568 112
= 1292 575
= 169 1065
imp 1294 89
all 1295
imp 1296 89
imp 1297 271
all 1298
all 1299
s 1017
* 1301 5
s 1302
= 1027 1303
imp 1304 89
all 1305
imp 1306 89
* 1 1303
+ 1308 420
= 17 1309
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
imp 1307 1314
imp 1315 89
imp 1316 89
imp 1300 1317
imp 1318 89
imp 1319 89
imp 232 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
= 618 1170
imp 1329 89
all 1330
imp 1331 89
+ 1175 127
= 17 1333
imp 1334 89
all 1335
imp 1336 89
imp 1337 89
imp 1332 1338
imp 1339 89
imp 1340 89
imp 1167 1341
imp 1342 89
imp 1343 89
imp 232 1344
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 1253
imp 1353 89
imp 1354 89
imp 1328 1355
imp 1356 89
imp 1357 89
imp 1293 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 1363 89
all 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1286 1372
imp 1373 89
imp 1291 1374
imp 1375 89
imp 1376 300
imp 1286 1377
= 25 420
imp 1379 89
all 1380
imp 1381 89
= 1027 17
imp 1383 89
all 1384
imp 1385 89
imp 1386 191
= 1158 746
= 169 1028
imp 1389 89
all 1390
imp 1391 89
imp 1392 271
all 1393
all 1394
s 1160
* 1396 5
s 1397
= 1027 1398
imp 1399 89
all 1400
imp 1401 89
* 1 1398
+ 1403 420
= 17 1404
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
imp 1402 1409
imp 1410 89
imp 1411 89
imp 1395 1412
imp 1413 89
imp 1414 89
imp 232 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1423 1256
imp 1424 89
imp 1425 89
imp 1388 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1382 1440
imp 1441 89
imp 1387 1442
imp 1443 89
imp 1444 300
imp 1382 1445
all 1446
hyp
spec 1281 17 1448
spec 1447 5 1449
spec 1378 1 1450
mp 431 1451 1448
mp 1277 1452 1448
intro 1453
gen 1454
intro 1455
gen 1456
gen 1457
intro 1458
= 169 779
imp 1460 89
all 1461
imp 1462 89
imp 1463 271
all 1464
all 1465
* 1003 5
s 1467
= 721 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 112
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1466 1482
imp 1483 89
imp 1484 89
imp 232 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
spec 873 112 1448
imp 1127 89
all 1497
spec 873 17 1448
= 287 420
imp 1500 89
all 1501
imp 1502 89
= 0 127
imp 1504 89
= 2 420
imp 1506 89
all 1507
imp 1508 89
= 0 1
imp 1510 89
imp 1511 300
imp 97 1512
spec 210 0 1448
spec 1513 127 1514
spec 97 127 1448
mp 1509 1515 1516
= 17 0
= 0 17
imp 300 1511
spec 189 0 1448
spec 1520 17 1521
= 721 1303
imp 1523 89
all 1524
imp 1525 89
+ 1308 112
= 17 1527
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
imp 1526 1532
imp 1533 89
imp 1534 89
imp 1300 1535
imp 1536 89
imp 1537 89
imp 232 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 300
spec 972 568 1448
spec 1547 17 1548
mp 1195 1549 1448
mp 549 1522 1550
= 1 112
refl 17
law 1553
subst 1552 17 0 1448 1554
mp 1519 1551 1555
intro 1556
= 112 1
= 82 0
= 1 420
refl 127
law 1561
subst 1560 127 0 1448 1562
* 69 0
= 1564 1
* 64 0
mul0 64
law 1567
* 1 0
= 1564 1569
* 1 17
= 70 1571
spec 66 5 1448
spec 1572 1 1573
* 59 0
refl 1575
law 1576
subst 1570 59 64 1574 1577
subst 1565 1566 0 1568 1578
subst 1559 0 127 1563 1579
* 69 420
= 1 1581
+ 1203 1
= 1583 575
imp 1584 89
all 1585
imp 1586 89
= 420 0
imp 1587 1588
+ 575 1
= 1590 746
imp 1591 89
all 1592
imp 1593 89
+ 1017 112
= 1595 1160
v n16
= 169 1597
imp 1598 89
all 1599
imp 1600 89
imp 1601 271
all 1602
all 1603
s 1057
* 1605 5
s 1606
= 1027 1607
imp 1608 89
all 1609
imp 1610 89
* 1 1607
+ 1612 420
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1611 1618
imp 1619 89
imp 1620 89
imp 1604 1621
imp 1622 89
imp 1623 89
imp 232 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
= 618 1031
imp 1633 89
all 1634
imp 1635 89
+ 1036 127
= 17 1637
imp 1638 89
all 1639
imp 1640 89
imp 1641 89
imp 1636 1642
imp 1643 89
imp 1644 89
imp 1026 1645
imp 1646 89
imp 1647 89
imp 232 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
* 59 779
= 1657 17
imp 1658 89
imp 1127 1659
imp 1660 89
imp 1661 89
imp 1656 1662
imp 1663 89
imp 1664 89
imp 1632 1665
imp 1666 89
imp 1667 89
imp 1596 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1594 1682
imp 1683 89
imp 1589 1684
imp 1685 89
+ 568 127
= 1687 575
+ 829 1
= 1689 1303
imp 1690 89
all 1691
imp 1692 89
+ 1308 568
= 17 1694
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
imp 1693 1699
imp 1700 89
imp 1701 89
imp 1300 1702
imp 1703 89
imp 1704 89
imp 232 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
* 70 420
= 1714 112
imp 1493 1715
imp 1195 1716
imp 1713 1717
imp 1688 1718
imp 1686 1719
+ 1168 1
= 1721 746
imp 1722 89
all 1723
imp 1724 89
= 568 0
imp 1725 1726
+ 746 1
= 1728 779
imp 1729 89
all 1730
imp 1731 89
+ 1160 112
= 1733 1065
v n17
= 169 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 271
all 1740
all 1741
s 1019
* 1743 5
s 1744
= 1027 1745
imp 1746 89
all 1747
imp 1748 89
* 1 1745
+ 1750 420
= 17 1751
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1749 1756
imp 1757 89
imp 1758 89
imp 1742 1759
imp 1760 89
imp 1761 89
imp 232 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
= 618 1607
imp 1771 89
all 1772
imp 1773 89
+ 1612 127
= 17 1775
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
imp 1774 1780
imp 1781 89
imp 1782 89
imp 1604 1783
imp 1784 89
imp 1785 89
imp 232 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
* 59 1017
= 1795 17
imp 1796 89
imp 1127 1797
imp 1798 89
imp 1799 89
imp 1794 1800
imp 1801 89
imp 1802 89
imp 1770 1803
imp 1804 89
imp 1805 89
imp 1734 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
all 1818
imp 1819 89
imp 1732 1820
imp 1821 89
imp 1727 1822
imp 1823 89
+ 575 420
= 1825 746
= 1004 1398
imp 1827 89
all 1828
imp 1829 89
+ 1403 575
= 17 1831
imp 1832 89
all 1833
imp 1834 89
imp 1835 89
imp 1830 1836
imp 1837 89
imp 1838 89
imp 1395 1839
imp 1840 89
imp 1841 89
imp 232 1842
imp 1843 89
imp 1844 89
all 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
= 618 1303
imp 1851 89
all 1852
imp 1853 89
+ 1308 127
= 17 1855
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
imp 1854 1860
imp 1861 89
imp 1862 89
imp 1300 1863
imp 1864 89
imp 1865 89
imp 232 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
= 721 1205
imp 1875 89
all 1876
imp 1877 89
+ 1210 112
= 17 1879
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
imp 1878 1884
imp 1885 89
imp 1886 89
imp 1202 1887
imp 1888 89
imp 1889 89
imp 232 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
* 59 568
= 1899 127
imp 1898 1900
imp 1874 1901
imp 1850 1902
imp 1826 1903
imp 1824 1904
all 1905
+ 1301 1
= 1907 779
imp 1908 89
all 1909
imp 1910 89
= 575 0
imp 1911 1912
+ 779 1
= 1914 1017
imp 1915 89
all 1916
imp 1917 89
+ 1065 112
= 1919 1028
v n18
= 169 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 271
all 1926
all 1927
s 1597
* 1929 5
s 1930
= 1027 1931
imp 1932 89
all 1933
imp 1934 89
* 1 1931
+ 1936 420
= 17 1937
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
imp 1935 1942
imp 1943 89
imp 1944 89
imp 1928 1945
imp 1946 89
imp 1947 89
imp 232 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
= 618 1745
imp 1957 89
all 1958
imp 1959 89
+ 1750 127
= 17 1961
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
imp 1960 1966
imp 1967 89
imp 1968 89
imp 1742 1969
imp 1970 89
imp 1971 89
imp 232 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
* 59 1160
= 1981 17
imp 1982 89
imp 1127 1983
imp 1984 89
imp 1985 89
imp 1980 1986
imp 1987 89
imp 1988 89
imp 1956 1989
imp 1990 89
imp 1991 89
imp 1920 1992
imp 1993 89
imp 1994 89
all 1995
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
imp 1918 2006
imp 2007 89
imp 1913 2008
imp 2009 89
+ 746 568
= 2011 779
= 1027 1068
imp 2013 89
all 2014
imp 2015 89
+ 1073 420
= 17 2017
imp 2018 89
all 2019
imp 2020 89
imp 2021 89
imp 2016 2022
imp 2023 89
imp 2024 89
imp 1064 2025
imp 2026 89
imp 2027 89
imp 232 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
= 618 1398
imp 2037 89
all 2038
imp 2039 89
+ 1403 127
= 17 2041
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
imp 2040 2046
imp 2047 89
imp 2048 89
imp 1395 2049
imp 2050 89
imp 2051 89
imp 232 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
= 721 1170
imp 2061 89
all 2062
imp 2063 89
+ 1175 112
= 17 2065
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
imp 2064 2070
imp 2071 89
imp 2072 89
imp 1167 2073
imp 2074 89
imp 2075 89
imp 232 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
* 59 575
= 2085 17
imp 2084 2086
imp 2060 2087
imp 2036 2088
imp 2012 2089
imp 2010 2090
all 2091
all 2092
+ 1396 1
= 2094 1017
imp 2095 89
all 2096
imp 2097 89
= 746 0
imp 2098 2099
+ 1017 1
= 2101 1160
imp 2102 89
all 2103
imp 2104 89
+ 1028 112
= 2106 1057
v n19
= 169 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 271
all 2113
all 2114
s 1735
* 2116 5
s 2117
= 1027 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 420
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2131 89
imp 2115 2132
imp 2133 89
imp 2134 89
imp 232 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
= 618 1931
imp 2144 89
all 2145
imp 2146 89
+ 1936 127
= 17 2148
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
imp 2147 2153
imp 2154 89
imp 2155 89
imp 1928 2156
imp 2157 89
imp 2158 89
imp 232 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
* 59 1065
= 2168 17
imp 2169 89
imp 1127 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 2143 2176
imp 2177 89
imp 2178 89
imp 2107 2179
imp 2180 89
imp 2181 89
all 2182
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
imp 2105 2193
imp 2194 89
imp 2100 2195
imp 2196 89
imp 1127 1129
imp 1093 2198
imp 1056 2199
imp 1018 2200
imp 2197 2201
all 2202
all 2203
all 2204
+ 1066 1
= 2206 1160
imp 2207 89
all 2208
imp 2209 89
imp 2210 1009
+ 1160 1
= 2212 1065
imp 2213 89
all 2214
imp 2215 89
+ 1057 112
= 2217 1019
v n20
= 169 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 271
all 2224
all 2225
s 1921
* 2227 5
s 2228
= 1027 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 420
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 89
imp 2226 2243
imp 2244 89
imp 2245 89
imp 232 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
= 618 2118
imp 2255 89
all 2256
imp 2257 89
+ 2123 127
= 17 2259
imp 2260 89
all 2261
imp 2262 89
imp 2263 89
imp 2258 2264
imp 2265 89
imp 2266 89
imp 2115 2267
imp 2268 89
imp 2269 89
imp 232 2270
imp 2271 89
imp 2272 89
all 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 1133
imp 2279 89
imp 2280 89
imp 2254 2281
imp 2282 89
imp 2283 89
imp 2218 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2216 2298
imp 2299 89
imp 2211 2300
imp 2301 89
imp 1656 1233
imp 1632 2303
imp 1596 2304
imp 2302 2305
all 2306
all 2307
all 2308
all 2309
+ 1029 1
= 2311 568
imp 2312 89
all 2313
imp 2314 89
imp 2315 1009
= 1011 1028
imp 2317 89
all 2318
imp 2319 89
= 1016 1597
v n21
= 169 2322
imp 2323 89
all 2324
imp 2325 89
imp 2326 271
all 2327
all 2328
s 2108
* 2330 5
s 2331
= 1027 2332
imp 2333 89
all 2334
imp 2335 89
* 1 2332
+ 2337 420
= 17 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2336 2343
imp 2344 89
imp 2345 89
imp 2329 2346
imp 2347 89
imp 2348 89
imp 232 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
all 2355
imp 2356 89
imp 2357 1136
imp 2358 89
imp 2359 89
imp 2321 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
all 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 2320 2374
imp 2375 89
imp 2316 2376
imp 2377 89
= 1158 1065
imp 1770 1234
imp 2379 2380
imp 2378 2381
all 2382
all 2383
all 2384
all 2385
all 2386
spec 1243 568 1448
spec 2387 420 2388
spec 2310 127 2389
spec 2205 112 2390
spec 2093 17 2391
spec 1906 5 2392
spec 1720 1 2393
mp 1157 2394 1448
mp 1159 2395 1448
mp 1195 2396 1448
mp 1230 2397 1448
mp 1127 2398 1448
refl 1231
law 2400
subst 1582 1231 17 2399 2401
subst 1558 1231 0 1580 2402
mp 1518 1557 2403
intro 2404
refl 0
law 2406
subst 191 0 127 1448 2407
mp 1009 2405 2408
intro 2409
mp 1505 1517 2410
mp 1503 1448 2411
intro 2412
gen 2413
mp 1498 1499 2414
intro 2415
dne 2416
mp 415 1448 2417
intro 2418
gen 2419
mp 1495 1496 2420
intro 2421
dne 2422
mp 549 1448 2423
intro 2424
gen 2425
mp 1495 1496 2426
intro 2427
dne 2428
mp 296 1448 2429
intro 2430
gen 2431
mp 430 1448 2432
intro 2433
dne 2434
intro 2435
intro 2436
gen 2437
gen 2438
gen 2439
mp 1282 1459 2440
intro 2441
mp 1154 1448 1448
intro 2443
intro 2444
mp 1156 1448 2445
intro 2446
dne 2447
spec 1013 112 1448
mp 1159 2449 1448
intro 2450
mp 1015 2448 2451
= 1581 112
* 404 568
= 2454 127
* 127 112
* 2456 575
= 2457 420
* 420 127
* 2459 746
= 2460 568
* 568 420
* 2462 779
= 2463 1
= 1 575
= 1721 1031
imp 2466 89
all 2467
imp 2468 89
+ 1036 779
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2469 2475
imp 2476 89
imp 2477 89
imp 1026 2478
imp 2479 89
imp 2480 89
imp 232 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
= 1907 1607
imp 2490 89
all 2491
imp 2492 89
+ 1612 1017
= 17 2494
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
imp 2493 2499
imp 2500 89
imp 2501 89
imp 1604 2502
imp 2503 89
imp 2504 89
imp 232 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
= 721 1607
imp 2514 89
all 2515
imp 2516 89
+ 1612 112
= 17 2518
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
imp 2517 2523
imp 2524 89
imp 2525 89
imp 1604 2526
imp 2527 89
imp 2528 89
imp 232 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
= 575 1
imp 2537 2538
imp 2513 2539
= 721 1745
imp 2541 89
all 2542
imp 2543 89
+ 1750 112
= 17 2545
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
imp 2544 2550
imp 2551 89
imp 2552 89
imp 1742 2553
imp 2554 89
imp 2555 89
imp 232 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 104
imp 1980 2565
all 2566
spec 1001 1017 1448
spec 2567 568 2568
spec 2540 17 2569
mp 2489 2570 1448
mp 1056 2571 1448
refl 568
law 2573
subst 2465 568 17 2572 2574
* 1 420
* 2576 779
= 2577 112
= 1 568
= 1583 1068
imp 2580 89
all 2581
imp 2582 89
+ 1073 746
= 17 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2583 2589
imp 2590 89
imp 2591 89
imp 1064 2592
imp 2593 89
imp 2594 89
imp 232 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
= 721 1031
imp 2604 89
all 2605
imp 2606 89
+ 1036 112
= 17 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
imp 2615 89
imp 1026 2616
imp 2617 89
imp 2618 89
imp 232 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
= 568 1
imp 2627 2628
imp 2489 2629
imp 2537 104
imp 1794 2631
all 2632
spec 1001 779 1448
spec 2633 420 2634
spec 2630 5 2635
mp 2603 2636 1448
mp 1093 2637 1448
refl 420
law 2639
subst 2579 420 5 2638 2640
* 70 779
= 2642 112
= 1004 1303
imp 2644 89
all 2645
imp 2646 89
+ 1308 575
= 17 2648
imp 2649 89
all 2650
imp 2651 89
imp 2652 89
imp 2647 2653
imp 2654 89
imp 2655 89
imp 1300 2656
imp 2657 89
imp 2658 89
imp 232 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 89
all 2665
imp 2666 89
= 1583 1398
imp 2668 89
all 2669
imp 2670 89
+ 1403 746
= 17 2672
imp 2673 89
all 2674
imp 2675 89
imp 2676 89
imp 2671 2677
imp 2678 89
imp 2679 89
imp 1395 2680
imp 2681 89
imp 2682 89
imp 232 2683
imp 2684 89
imp 2685 89
all 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
= 721 1398
imp 2692 89
all 2693
imp 2694 89
+ 1403 112
= 17 2696
imp 2697 89
all 2698
imp 2699 89
imp 2700 89
imp 2695 2701
imp 2702 89
imp 2703 89
imp 1395 2704
imp 2705 89
imp 2706 89
imp 232 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
= 420 1
imp 2715 2716
imp 2691 2717
= 721 1068
imp 2719 89
all 2720
imp 2721 89
+ 1073 112
= 17 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2722 2728
imp 2729 89
imp 2730 89
imp 1064 2731
imp 2732 89
imp 2733 89
imp 232 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 104
imp 1093 2743
all 2744
spec 1001 575 1448
spec 2745 127 2746
spec 2718 1 2747
mp 2667 2748 1448
imp 567 271
all 2750
all 2751
* 354 5
s 2753
= 618 2754
imp 2755 89
all 2756
imp 2757 89
* 1 2754
+ 2759 127
= 17 2760
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
imp 2758 2765
imp 2766 89
imp 2767 89
imp 2752 2768
imp 2769 89
imp 2770 89
imp 232 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
+ 779 575
= 1016 2780
+ 1 127
+ 1 746
= 2782 2783
= 127 746
imp 2784 2785
+ 1 420
= 2787 13
= 420 5
imp 2788 2789
all 2790
spec 46 112 1448
spec 2791 575 2792
spec 2786 779 2793
+ 1017 127
= 2795 1
+ 1017 746
= 1 2797
refl 2780
law 2799
subst 2798 2780 1017 1448 2800
subst 2796 1017 2780 2801 1448
mp 2781 2794 2802
subst 2779 112 575 2803 1448
mp 1546 2749 2804
subst 1560 127 1 2805 1562
subst 2643 1 127 2806 1448
subst 2578 5 420 2641 2807
subst 2464 17 568 2575 2808
intro 2809
mp 1129 1448 1448
intro 2811
intro 2812
mp 1131 1448 2813
intro 2814
dne 2815
mp 1129 2810 2816
intro 2817
mp 1127 1448 1448
intro 2819
intro 2820
mp 1131 1448 2821
intro 2822
dne 2823
mp 1127 2818 2824
intro 2825
mp 1132 1448 1448
intro 2827
intro 2828
mp 1134 1448 2829
intro 2830
dne 2831
mp 1132 2826 2832
intro 2833
mp 1093 1448 1448
intro 2835
intro 2836
mp 1134 1448 2837
intro 2838
dne 2839
mp 1093 2834 2840
intro 2841
mp 1135 1448 1448
intro 2843
intro 2844
mp 1137 1448 2845
intro 2846
dne 2847
mp 1135 2842 2848
intro 2849
mp 1056 1448 1448
intro 2851
intro 2852
mp 1137 1448 2853
intro 2854
dne 2855
mp 1056 2850 2856
intro 2857
mp 1138 1448 1448
intro 2859
intro 2860
mp 1140 1448 2861
intro 2862
dne 2863
mp 1138 2858 2864
intro 2865
mp 1018 1448 1448
intro 2867
intro 2868
mp 1140 1448 2869
intro 2870
dne 2871
mp 1018 2866 2872
intro 2873
mp 1141 2874 1448
mp 2461 1448 2875
intro 2876
gen 2877
mp 1143 1448 2878
intro 2879
dne 2880
mp 2458 1448 2881
intro 2882
gen 2883
mp 1146 1448 2884
intro 2885
dne 2886
mp 2455 1448 2887
intro 2888
gen 2889
mp 1149 1448 2890
intro 2891
dne 2892
mp 2453 1448 2893
intro 2894
gen 2895
mp 1152 2452 2896
intro 2897
dne 2898
intro 2899
intro 2900
intro 2901
intro 2902
intro 2903
gen 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
gen 2910
mp 1244 2442 2911
intro 2912
= 169 1003
imp 2914 89
all 2915
imp 2916 89
imp 2917 271
all 2918
all 2919
s 619
* 2921 5
s 2922
= 618 2923
imp 2924 89
all 2925
imp 2926 89
* 1 2923
+ 2928 127
= 17 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2927 2934
imp 2935 89
imp 2936 89
imp 2920 2937
imp 2938 89
imp 2939 89
imp 232 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
= 721 2923
imp 2949 89
all 2950
imp 2951 89
+ 2928 112
= 17 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
imp 2952 2958
imp 2959 89
imp 2960 89
imp 2920 2961
imp 2962 89
imp 2963 89
imp 232 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 104
imp 2948 2973
all 2974
all 2975
imp 1001 2976
all 2977
= 618 219
imp 2979 89
all 2980
imp 2981 89
+ 224 127
= 17 2983
imp 2984 89
all 2985
imp 2986 89
imp 2987 89
imp 2982 2988
imp 2989 89
imp 2990 89
imp 274 2991
imp 2992 89
imp 2993 89
imp 232 2994
imp 2995 89
imp 2996 89
all 2997
imp 2998 89
imp 2999 89
all 3000
imp 3001 89
imp 898 104
imp 3002 3003
all 3004
all 3005
ind 1001
= 17 1
= 1 5
spec 900 1 1448
mp 898 3010 1448
refl 1
law 3012
subst 3009 1 51 3011 3013
spec 900 5 1448
mp 3002 3015 1448
subst 3008 51 1 3014 3016
intro 3017
intro 3018
gen 3019
gen 3020
mp 3006 3007 3021
= 17 359
imp 3023 89
imp 1127 3024
imp 3025 89
imp 3026 89
all 3027
= 169 1203
imp 3029 89
all 3030
imp 3031 89
imp 3032 271
all 3033
all 3034
s 829
* 3036 5
s 3037
= 721 3038
imp 3039 89
all 3040
imp 3041 89
* 1 3038
+ 3043 112
= 17 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
imp 3042 3049
imp 3050 89
imp 3051 89
imp 3035 3052
imp 3053 89
imp 3054 89
imp 232 3055
imp 3056 89
imp 3057 89
all 3058
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
= 5 627
imp 3064 89
imp 1493 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 3063 3070
spec 969 17 1448
spec 3071 5 3072
mp 2948 3073 1448
= 17 627
imp 3075 89
imp 1493 3076
imp 3077 89
imp 3078 89
all 3079
= 618 3038
imp 3081 89
all 3082
imp 3083 89
+ 3043 127
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3084 3090
imp 3091 89
imp 3092 89
imp 3035 3093
imp 3094 89
imp 3095 89
imp 232 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
= 169 1168
imp 3105 89
all 3106
imp 3107 89
imp 3108 271
all 3109
all 3110
s 1003
* 3112 5
s 3113
= 721 3114
imp 3115 89
all 3116
imp 3117 89
* 1 3114
+ 3119 112
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3118 3125
imp 3126 89
imp 3127 89
imp 3111 3128
imp 3129 89
imp 3130 89
imp 232 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
* 619 1
= 5 3140
imp 3141 89
imp 1898 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3139 3147
spec 969 112 1448
spec 3148 5 3149
mp 3104 3150 1448
= 112 17
= 127 1
* 619 17
= 3154 1
mp 3075 1448 1448
intro 3156
intro 3157
mp 3077 1448 3158
intro 3159
dne 3160
subst 1552 17 627 3161 1554
= 3154 3140
= 618 1468
imp 3164 89
all 3165
imp 3166 89
+ 1473 127
= 17 3168
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
imp 3167 3173
imp 3174 89
imp 3175 89
imp 1466 3176
imp 3177 89
imp 3178 89
imp 232 3179
imp 3180 89
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
= 1027 1205
imp 3188 89
all 3189
imp 3190 89
+ 1210 420
= 17 3192
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
imp 3191 3197
imp 3198 89
imp 3199 89
imp 1202 3200
imp 3201 89
imp 3202 89
imp 232 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 1898 3008
imp 3211 3212
imp 2084 104
imp 1352 3214
all 3215
spec 3216 5 1448
spec 3213 1 3217
= 112 624
imp 3219 89
imp 3187 3220
mp 3187 1448 1448
intro 3222
intro 3223
mp 3221 1448 3224
intro 3225
dne 3226
mp 3187 3218 3227
mp 1493 1448 1448
intro 3229
intro 3230
mp 3077 1448 3231
intro 3232
dne 3233
mp 1493 3228 3234
refl 624
law 3236
subst 3163 5 1 3235 3237
subst 3155 627 17 3162 3238
mp 3219 1448 1448
intro 3240
intro 3241
mp 3221 1448 3242
intro 3243
dne 3244
subst 3153 624 17 3239 3245
mp 3152 1448 3246
intro 3247
gen 3248
mp 3080 3151 3249
intro 3250
dne 3251
mp 37 1448 3252
intro 3253
gen 3254
mp 3028 3074 3255
intro 3256
dne 3257
intro 3258
intro 3259
gen 3260
gen 3261
intro 3262
gen 3263
mp 2978 3022 3264
mp 1002 2913 3265
intro 3266
imp 925 300
all 3268
imp 972 3269
all 3270
imp 898 300
all 3272
ind 972
spec 291 0 1448
subst 300 51 1 3014 3275
intro 3276
gen 3277
mp 3273 3274 3278
= 5 359
imp 3280 89
imp 1127 3281
imp 3282 89
imp 3283 89
all 3284
imp 3285 89
imp 2972 3286
spec 969 5 1448
spec 3287 1 3288
mp 925 3289 1448
= 1 17
refl 5
law 3292
subst 3291 5 960 1448 3293
= 287 354
imp 3295 89
all 3296
imp 3297 89
= 287 617
imp 3299 89
all 3300
imp 3301 89
= 287 624
imp 3303 89
all 3304
imp 3305 89
imp 300 3306
imp 3302 3307
spec 307 168 1448
spec 3308 1 3309
spec 291 17 1448
mp 3298 3310 3311
imp 1127 300
spec 3313 1 1448
mp 959 3314 1448
mp 300 3312 3315
subst 300 960 5 3294 3316
intro 3317
mp 961 1448 1448
intro 3319
intro 3320
mp 963 1448 3321
intro 3322
dne 3323
mp 961 3318 3324
intro 3325
mp 959 1448 1448
intro 3327
intro 3328
mp 963 1448 3329
intro 3330
dne 3331
mp 959 3326 3332
intro 3333
mp 964 3334 1448
mp 296 1448 3335
intro 3336
gen 3337
mp 966 3290 3338
intro 3339
dne 3340
intro 3341
gen 3342
intro 3343
gen 3344
mp 3271 3279 3345
mp 973 3267 3346
intro 3347
imp 3028 89
= 112 627
imp 3350 89
imp 1493 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
s 3154
= 7 3357
imp 3358 89
all 3359
imp 3360 89
* 1 3357
+ 3362 5
= 112 3363
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
imp 3361 3368
imp 3369 89
imp 3370 89
all 3371
= 420 244
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 242 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
all 3382
spec 391 5 1448
spec 3383 1 3384
spec 389 112 3385
= 127 3140
imp 3387 89
imp 1898 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
spec 3391 1 1448
= 127 225
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
imp 223 3399
imp 3400 89
= 568 244
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 242 3406
imp 3407 89
= 568 263
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 261 3413
imp 3414 89
imp 3408 3415
imp 1097 3416
all 3417
all 3418
= 169 1102
imp 3420 89
all 3421
imp 3422 89
+ 1107 17
= 127 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
imp 3423 3429
imp 3430 89
imp 3431 89
imp 3419 3432
imp 3433 89
imp 3434 89
imp 3401 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
spec 1491 17 1448
* 51 17
s 3442
= 217 3443
imp 3444 89
all 3445
imp 3446 89
* 1 3443
+ 3448 51
= 112 3449
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
imp 3447 3454
imp 3455 89
* 255 127
s 3457
= 254 3458
imp 3459 89
all 3460
imp 3461 89
* 1 3458
+ 3463 252
= 420 3464
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
imp 3462 3469
imp 3470 89
imp 803 3471
imp 929 3472
all 3473
all 3474
imp 3475 3371
imp 3476 89
imp 3477 89
imp 3456 3478
imp 3479 89
spec 3438 5 1448
mp 3456 1448 1448
= 721 1203
imp 3483 89
all 3484
imp 3485 89
= 7 440
imp 3487 89
all 3488
imp 3489 89
* 1 440
+ 3491 5
= 568 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 89
imp 3490 3497
imp 3498 89
+ 2754 1
s 354
* 3501 420
s 3502
= 3500 3503
imp 3504 89
all 3505
imp 3506 89
* 1 3503
+ 3508 2753
= 568 3509
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
imp 3507 3514
imp 3515 89
imp 3499 3516
imp 3486 3517
* 255 568
s 3519
= 254 3520
imp 3521 89
all 3522
imp 3523 89
* 1 3520
+ 3525 252
= 575 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
imp 3524 3531
imp 3532 89
imp 584 3533
imp 3108 3534
all 3535
spec 3536 5 1448
spec 3518 1 3537
= 1590 1003
imp 3539 89
all 3540
imp 3541 89
= 721 746
imp 3543 89
all 3544
imp 3545 89
= 1728 5
imp 3547 89
all 3548
imp 3549 89
= 721 5
imp 3551 89
all 3552
imp 3553 89
imp 3550 3554
imp 3546 3555
= 618 17
imp 3557 89
all 3558
imp 3559 89
= 618 5
imp 3561 89
all 3562
imp 3563 89
imp 108 3564
imp 3560 3565
all 3566
spec 125 6 1448
spec 3567 568 3568
spec 3556 829 3569
mp 929 3570 1448
spec 102 568 1448
mp 3542 3571 3572
mp 2917 3538 3573
mp 803 3574 1448
intro 3575
intro 3576
gen 3577
gen 3578
mp 3475 1448 3579
mp 3370 3580 1448
intro 3581
mp 3477 3482 3582
intro 3583
mp 3480 3481 3584
intro 3585
mp 3440 3441 3586
intro 3587
mp 1493 1448 3588
+ 934 1
* 2921 17
s 3591
= 3590 3592
imp 3593 89
all 3594
imp 3595 89
* 1 3592
+ 3597 933
= 112 3598
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
imp 3596 3603
imp 3604 89
= 618 3592
imp 3606 89
all 3607
imp 3608 89
+ 3597 127
= 112 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
* 3036 112
s 3618
= 1027 3619
imp 3620 89
all 3621
imp 3622 89
* 1 3619
+ 3624 420
= 127 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
imp 3623 3630
imp 3631 89
= 7 3619
imp 3633 89
all 3634
imp 3635 89
+ 3624 5
= 127 3637
imp 3638 89
all 3639
imp 3640 89
imp 3641 89
imp 3636 3642
imp 3643 89
imp 3644 3153
imp 3632 3645
* 3112 127
s 3647
= 169 3648
imp 3649 89
all 3650
imp 3651 89
* 1 3648
+ 3653 17
= 420 3654
imp 3655 89
all 3656
imp 3657 89
imp 3658 89
imp 3652 3659
imp 3660 89
= 7 3648
imp 3662 89
all 3663
imp 3664 89
+ 3653 5
= 420 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 104
imp 3661 3674
all 3675
= 169 440
imp 3677 89
all 3678
imp 3679 89
+ 3491 17
= 568 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3499 104
imp 3688 3689
all 3690
all 3691
= 575 518
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 516 3697
imp 3698 89
= 575 673
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
imp 672 3704
imp 3705 89
imp 3706 104
imp 3699 3707
all 3708
all 3709
all 3710
spec 686 17 1448
spec 3711 5 3712
spec 3692 617 3713
spec 3676 112 3714
spec 3646 627 3715
mp 3617 3716 1448
= 1027 619
imp 3718 89
all 3719
imp 3720 89
= 1689 829
imp 3722 89
all 3723
imp 3724 89
* 829 112
s 3726
= 7 3727
imp 3728 89
all 3729
imp 3730 89
* 1 3727
+ 3732 5
= 127 3733
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
imp 3731 3738
imp 3739 89
+ 1102 1
= 3741 3619
imp 3742 89
all 3743
imp 3744 89
+ 3624 1101
= 127 3746
imp 3747 89
all 3748
imp 3749 89
imp 3750 89
imp 3745 3751
imp 3752 89
imp 3740 3753
imp 3725 3754
imp 2917 3472
all 3756
spec 3757 127 1448
spec 3755 1 3758
spec 92 617 1448
mp 3721 3759 3760
mp 3370 3761 1448
mp 3605 3717 3762
mp 3350 3589 3763
intro 3764
mp 3353 3394 3765
intro 3766
mp 3393 1448 3767
intro 3768
gen 3769
mp 3372 3386 3770
intro 3771
dne 3772
intro 3773
mp 913 1448 1448
intro 3775
intro 3776
mp 915 1448 3777
intro 3778
dne 3779
mp 913 3774 3780
intro 3781
mp 836 1448 1448
intro 3783
intro 3784
mp 915 1448 3785
intro 3786
dne 3787
mp 836 3782 3788
intro 3789
mp 916 1448 1448
intro 3791
intro 3792
mp 918 1448 3793
intro 3794
dne 3795
mp 916 3790 3796
intro 3797
mp 232 1448 1448
intro 3799
intro 3800
mp 918 1448 3801
intro 3802
dne 3803
mp 232 3798 3804
intro 3805
mp 919 3806 1448
mp 3356 1448 3807
intro 3808
gen 3809
mp 921 1448 3810
intro 3811
dne 3812
mp 3349 1448 3813
intro 3814
gen 3815
mp 924 1448 3816
intro 3817
dne 3818
intro 3819
gen 3820
gen 3821
mp 970 3348 3822
intro 3823
= 5 51
= 17 51
= 618 3443
imp 3827 89
all 3828
imp 3829 89
+ 3448 127
= 112 3831
imp 3832 89
all 3833
imp 3834 89
imp 3835 89
imp 3830 3836
imp 3837 89
= 7 3443
imp 3839 89
all 3840
imp 3841 89
+ 3448 5
= 112 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 1558
imp 3838 3851
* 51 112
s 3853
= 169 3854
imp 3855 89
all 3856
imp 3857 89
* 1 3854
+ 3859 17
= 127 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3858 3865
imp 3866 89
= 7 3854
imp 3868 89
all 3869
imp 3870 89
+ 3859 5
= 127 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 3879 104
imp 3867 3880
all 3881
= 568 518
imp 3883 89
all 3884
imp 3885 89
imp 3886 89
imp 516 3887
imp 3888 89
= 568 673
imp 3890 89
all 3891
imp 3892 89
imp 3893 89
imp 672 3894
imp 3895 89
imp 3896 104
imp 3889 3897
all 3898
all 3899
all 3900
spec 686 5 1448
spec 3901 1 3902
spec 684 0 3903
spec 3882 17 3904
spec 3852 51 3905
mp 886 3906 1448
mp 232 3907 1448
intro 3908
mp 886 1448 1448
intro 3910
intro 3911
mp 888 1448 3912
intro 3913
dne 3914
mp 886 3909 3915
intro 3916
mp 274 1448 1448
intro 3918
intro 3919
mp 888 1448 3920
intro 3921
dne 3922
mp 274 3917 3923
intro 3924
mp 889 1448 1448
intro 3926
intro 3927
mp 891 1448 3928
intro 3929
dne 3930
mp 889 3925 3931
intro 3932
mp 891 1448 3801
intro 3934
dne 3935
mp 232 3933 3936
intro 3937
mp 892 3938 1448
mp 3826 1448 3939
intro 3940
gen 3941
mp 894 1448 3942
intro 3943
dne 3944
mp 3825 1448 3945
intro 3946
gen 3947
mp 897 1448 3948
intro 3949
dne 3950
intro 3951
gen 3952
mp 901 3824 3953
intro 3954
imp 925 89
all 3956
imp 3957 89
imp 873 3958
all 3959
imp 898 89
all 3961
imp 3962 89
ind 873
spec 3961 51 1448
mp 286 3965 1448
intro 3966
mp 3963 3964 3967
imp 2972 89
all 3969
imp 3970 89
spec 3969 58 1448
* 619 112
s 3973
+ 3974 1
= 3975 2923
imp 3976 89
all 3977
imp 3978 89
+ 2928 3973
= 17 3980
imp 3981 89
all 3982
imp 3983 89
imp 3984 89
imp 3979 3985
imp 3986 89
imp 3987 89
imp 2920 3988
imp 3989 89
imp 3990 89
imp 232 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 959 3999
spec 869 5 1448
spec 4000 1 4001
mp 828 4002 1448
mp 867 3972 4003
intro 4004
mp 3971 1448 4005
intro 4006
gen 4007
mp 872 1448 4008
intro 4009
dne 4010
intro 4011
gen 4012
mp 3960 3968 4013
mp 874 3955 4014
intro 4015
* 619 127
s 4017
+ 4018 1
= 4019 2923
imp 4020 89
all 4021
imp 4022 89
+ 2928 4017
= 17 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
imp 4023 4029
imp 4030 89
imp 4031 89
imp 2920 4032
imp 4033 89
imp 4034 89
imp 232 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
all 4041
imp 4042 89
* 829 420
s 4044
+ 4045 1
= 4046 3038
imp 4047 89
all 4048
imp 4049 89
+ 3043 4044
= 17 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4050 4056
imp 4057 89
imp 4058 89
imp 3035 4059
imp 4060 89
imp 4061 89
imp 232 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
= 7 437
imp 4071 89
all 4072
imp 4073 89
* 1 437
+ 4075 5
= 568 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
imp 4074 4081
imp 4082 89
imp 4083 251
imp 3032 4084
all 4085
all 4086
imp 4087 89
imp 4058 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 584 251
imp 3108 4096
all 4097
all 4098
imp 4099 89
imp 3127 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
* 354 17
= 779 748
imp 4110 89
all 4111
imp 4112 89
imp 4113 89
imp 745 4114
imp 4115 89
imp 4116 251
imp 739 4117
all 4118
all 4119
imp 4120 89
imp 735 4121
imp 4122 89
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
all 4127
imp 4128 89
all 4129
all 4130
spec 771 5 1448
spec 4131 1 4132
spec 769 354 4133
spec 4108 4109 4134
* 1003 568
s 4136
+ 4137 1
= 4138 3114
imp 4139 89
all 4140
imp 4141 89
+ 3119 4136
= 17 4143
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
imp 4142 4148
imp 4149 89
imp 4150 89
imp 3111 4151
imp 4152 89
imp 4153 89
imp 232 4154
imp 4155 89
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
all 4160
imp 4161 89
= 169 1301
imp 4163 89
all 4164
imp 4165 89
imp 4166 271
all 4167
all 4168
* 1203 575
s 4170
+ 4171 1
s 1203
* 4173 5
s 4174
= 4172 4175
imp 4176 89
all 4177
imp 4178 89
* 1 4175
+ 4180 4170
= 17 4181
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
imp 4179 4186
imp 4187 89
imp 4188 89
imp 4169 4189
imp 4190 89
imp 4191 89
imp 232 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
= 112 225
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 223 4205
imp 4206 89
= 420 263
imp 4208 89
all 4209
imp 4210 89
imp 4211 89
imp 261 4212
imp 4213 89
imp 3379 4214
imp 3108 4215
all 4216
all 4217
= 112 4143
imp 4219 89
all 4220
imp 4221 89
imp 4222 89
imp 4142 4223
imp 4224 89
imp 4225 89
imp 4218 4226
imp 4227 89
imp 4228 89
imp 4207 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
spec 4198 5 1448
spec 4232 1 1448
= 217 3854
imp 4237 89
all 4238
imp 4239 89
+ 3859 51
= 127 4241
imp 4242 89
all 4243
imp 4244 89
imp 4245 89
imp 4240 4246
imp 4247 89
= 287 829
imp 4249 89
all 4250
imp 4251 89
= 287 1003
imp 4253 89
all 4254
imp 4255 89
* 51 127
s 4257
= 7 4258
imp 4259 89
all 4260
imp 4261 89
* 1 4258
+ 4263 5
= 420 4264
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
imp 4262 4269
imp 4270 89
imp 4271 3850
imp 4256 4272
spec 4086 0 1448
spec 4273 51 4274
spec 291 420 1448
mp 4252 4275 4276
mp 4248 4277 1448
mp 232 1448 4278
= 5 575
imp 4280 89
* 255 420
s 4282
= 254 4283
imp 4284 89
all 4285
imp 4286 89
* 1 4283
+ 4288 252
= 568 4289
imp 4290 89
all 4291
imp 4292 89
imp 4293 89
imp 4287 4294
imp 4295 89
+ 255 1
= 4297 1203
imp 4298 89
all 4299
imp 4300 89
+ 3501 1
= 4302 1168
imp 4303 89
all 4304
imp 4305 89
* 3501 568
s 4307
= 7 4308
imp 4309 89
all 4310
imp 4311 89
* 1 4308
+ 4313 5
= 575 4314
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
imp 4312 4319
imp 4320 89
* 3501 127
s 4322
= 7 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 5
= 420 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4321 4336
imp 4306 4337
imp 755 4083
imp 4166 4339
all 4340
spec 4341 6 1448
spec 4338 58 4342
= 4302 6
imp 4344 89
all 4345
imp 4346 89
imp 3554 4347
spec 175 6 1448
spec 4348 575 4349
mp 1097 4350 1448
mp 4301 4343 4351
= 721 779
imp 4353 89
all 4354
imp 4355 89
* 354 568
s 4357
= 7 4358
imp 4359 89
all 4360
imp 4361 89
* 1 4358
+ 4363 5
= 575 4364
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
imp 4362 4369
imp 4370 89
= 3500 4308
imp 4372 89
all 4373
imp 4374 89
+ 4313 2753
= 575 4376
imp 4377 89
all 4378
imp 4379 89
imp 4380 89
imp 4375 4381
imp 4382 89
imp 4371 4383
imp 4356 4384
* 255 575
s 4386
= 254 4387
imp 4388 89
all 4389
imp 4390 89
* 1 4387
+ 4392 252
= 746 4393
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
imp 4391 4398
imp 4399 89
imp 755 4400
imp 1199 4401
all 4402
spec 4403 5 1448
spec 4385 1 4404
mp 1097 4405 1448
all 4341
= 169 1396
imp 4408 89
all 4409
imp 4410 89
imp 4411 789
all 4412
all 4413
= 721 1168
imp 4415 89
all 4416
imp 4417 89
imp 680 4371
imp 4418 4419
imp 4414 4420
= 169 1066
imp 4422 89
all 4423
imp 4424 89
* 168 779
s 4426
= 7 4427
imp 4428 89
all 4429
imp 4430 89
* 1 4427
+ 4432 5
= 1017 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4431 4438
imp 4439 89
imp 4440 755
imp 4425 4441
all 4442
all 4443
imp 4083 755
imp 4166 4445
imp 4444 4446
all 4447
* 168 1017
s 4449
= 7 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 5
= 1160 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 788
imp 567 4464
all 4465
all 4466
imp 584 788
imp 796 4468
imp 4467 4469
all 4470
all 4471
* 168 1160
s 4473
= 7 4474
imp 4475 89
all 4476
imp 4477 89
* 1 4474
+ 4479 5
= 1065 4480
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
imp 4478 4485
imp 4486 89
= 1017 577
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 574 4492
imp 4493 89
imp 4487 4494
imp 567 4495
all 4496
all 4497
= 746 699
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
imp 697 4503
imp 4504 89
imp 4505 4440
imp 796 4506
imp 4498 4507
all 4508
all 4509
all 4510
* 168 1065
s 4512
= 7 4513
imp 4514 89
all 4515
imp 4516 89
* 1 4513
+ 4518 5
= 1028 4519
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
imp 4517 4524
imp 4525 89
imp 4526 584
imp 567 4527
all 4528
all 4529
imp 803 4463
imp 796 4531
imp 4530 4532
all 4533
all 4534
all 4535
all 4536
= 1057 781
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
imp 778 4542
imp 4543 89
imp 4544 584
imp 567 4545
all 4546
all 4547
= 1065 577
imp 4549 89
all 4550
imp 4551 89
imp 4552 89
imp 574 4553
imp 4554 89
imp 803 4555
imp 796 4556
imp 4548 4557
all 4558
all 4559
all 4560
all 4561
all 4562
spec 812 420 1448
spec 4563 127 4564
spec 4537 112 4565
spec 4511 17 4566
spec 4472 1003 4567
spec 4448 5 4568
spec 4421 1 4569
mp 4407 4570 1448
mp 3032 4571 1448
mp 251 4572 1448
mp 4083 4406 4573
mp 4296 4352 4574
intro 4575
= 25 746
imp 4577 89
all 4578
imp 4579 89
imp 3008 89
imp 4581 3554
imp 121 4582
spec 210 5 1448
spec 4583 575 4584
= 721 6
imp 4586 89
all 4587
imp 4588 89
imp 4589 121
spec 323 5 1448
spec 4590 575 4591
mp 3032 4592 1448
mp 4580 4585 4593
mp 4281 4594 1448
mp 1097 4576 4595
mp 270 1448 4596
intro 4597
* 6 17
s 4599
+ 4600 1
s 6
* 4602 127
s 4603
= 4601 4604
imp 4605 89
all 4606
imp 4607 89
* 1 4604
+ 4609 4599
= 420 4610
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
imp 4608 4615
imp 4616 89
subst 3291 5 575 1448 3293
+ 1170 1
s 1168
* 4620 127
s 4621
= 4619 4622
imp 4623 89
all 4624
imp 4625 89
* 1 4622
+ 4627 1169
= 420 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4626 4633
imp 4634 89
* 1203 112
s 4636
= 7 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 5
= 127 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
= 1004 4637
imp 4651 89
all 4652
imp 4653 89
+ 4642 575
= 127 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
* 1168 127
s 4663
= 1583 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 746
= 420 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 420 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 2538
imp 4677 4690
* 1301 420
s 4692
= 169 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 17
= 568 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
= 7 4693
imp 4707 89
all 4708
imp 4709 89
+ 4698 5
= 568 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 104
imp 4706 4719
all 4720
= 169 4358
imp 4722 89
all 4723
imp 4724 89
+ 4363 17
= 575 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4371 104
imp 4733 4734
all 4735
all 4736
= 746 518
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 516 4742
imp 4743 89
= 746 673
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 672 4749
imp 4750 89
imp 4751 104
imp 4744 4752
all 4753
all 4754
all 4755
spec 686 112 1448
spec 4756 17 4757
spec 4737 575 4758
spec 4721 568 4759
spec 4691 1 4760
* 1203 420
s 4762
= 1004 4763
imp 4764 89
all 4765
imp 4766 89
* 1 4763
+ 4768 575
= 568 4769
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
imp 4767 4774
imp 4775 89
= 1583 1203
imp 4777 89
all 4778
imp 4779 89
= 1721 1168
imp 4781 89
all 4782
imp 4783 89
* 1168 568
s 4785
= 7 4786
imp 4787 89
all 4788
imp 4789 89
* 1 4786
+ 4791 5
= 575 4792
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
imp 4790 4797
imp 4798 89
imp 4799 4689
imp 4784 4800
spec 4341 575 1448
spec 4801 568 4802
spec 92 1003 1448
mp 4780 4803 4804
mp 4776 4805 1448
mp 4662 4761 4806
= 169 481
imp 4808 89
all 4809
imp 4810 89
* 1 481
+ 4812 17
= 420 4813
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 4811 4818
imp 4819 89
subst 4820 5 575 1448 1448
mp 4650 4807 4821
subst 4635 568 1 4822 1448
subst 4617 575 5 4618 4823
mp 270 1448 4824
intro 4825
mp 4281 4598 4826
intro 4827
dne 4828
intro 4829
intro 4830
gen 4831
gen 4832
mp 3035 1448 4833
mp 4058 4834 1448
intro 4835
mp 4061 4279 4836
intro 4837
mp 4064 4236 4838
intro 4839
mp 4234 4235 4840
intro 4841
intro 4842
mp 4087 1448 1448
intro 4844
intro 4845
mp 4089 1448 4846
intro 4847
dne 4848
mp 4087 4843 4849
intro 4850
mp 4058 1448 1448
intro 4852
intro 4853
mp 4089 1448 4854
intro 4855
dne 4856
mp 4058 4851 4857
intro 4858
mp 4090 4859 1448
mp 4200 1448 4860
intro 4861
gen 4862
mp 4092 1448 4863
intro 4864
dne 4865
mp 4162 1448 4866
intro 4867
gen 4868
mp 4095 4135 4869
intro 4870
dne 4871
intro 4872
mp 735 1448 1448
intro 4874
intro 4875
mp 818 1448 4876
intro 4877
dne 4878
mp 735 4873 4879
intro 4880
mp 816 1448 1448
intro 4882
intro 4883
mp 818 1448 4884
intro 4885
dne 4886
mp 816 4881 4887
intro 4888
mp 819 1448 1448
intro 4890
intro 4891
mp 821 1448 4892
intro 4893
dne 4894
mp 819 4889 4895
intro 4896
mp 821 1448 3801
intro 4898
dne 4899
mp 232 4897 4900
intro 4901
mp 822 4902 1448
mp 4070 1448 4903
intro 4904
gen 4905
mp 824 1448 4906
intro 4907
dne 4908
mp 4043 1448 4909
intro 4910
gen 4911
mp 827 1448 4912
intro 4913
dne 4914
intro 4915
gen 4916
gen 4917
mp 870 4016 4918
intro 4919
* 354 575
s 4921
= 7 4922
imp 4923 89
all 4924
imp 4925 89
* 1 4922
+ 4927 5
= 746 4928
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 4926 4933
imp 4934 89
imp 4935 89
all 4936
imp 788 89
all 4938
imp 4939 89
= 1017 244
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 242 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
all 4950
spec 391 568 1448
spec 4951 420 4952
spec 4940 5 4953
= 169 4922
imp 4955 89
all 4956
imp 4957 89
+ 4927 17
= 746 4959
imp 4960 89
all 4961
imp 4962 89
imp 4963 89
imp 4958 4964
imp 4965 89
* 617 746
s 4967
= 7 4968
imp 4969 89
all 4970
imp 4971 89
* 1 4968
+ 4973 5
= 779 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4972 4979
imp 4980 89
* 617 568
s 4982
= 169 4983
imp 4984 89
all 4985
imp 4986 89
* 1 4983
+ 4988 17
= 575 4989
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
imp 4987 4994
imp 4995 89
= 7 4983
imp 4997 89
all 4998
imp 4999 89
+ 4988 5
= 575 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
imp 5008 104
imp 4996 5009
* 619 575
s 5011
= 169 5012
imp 5013 89
all 5014
imp 5015 89
* 1 5012
+ 5017 17
= 746 5018
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
imp 5016 5023
imp 5024 89
= 7 5012
imp 5026 89
all 5027
imp 5028 89
+ 5017 5
= 746 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 89
imp 5029 5035
imp 5036 89
imp 5037 104
imp 5025 5038
all 5039
* 354 746
s 5041
= 169 5042
imp 5043 89
all 5044
imp 5045 89
* 1 5042
+ 5047 17
= 779 5048
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
imp 5046 5053
imp 5054 89
= 7 5042
imp 5056 89
all 5057
imp 5058 89
+ 5047 5
= 779 5060
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 5059 5065
imp 5066 89
imp 5067 104
imp 5055 5068
all 5069
all 5070
= 1017 518
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 516 5076
imp 5077 89
= 1017 673
imp 5079 89
all 5080
imp 5081 89
imp 5082 89
imp 672 5083
imp 5084 89
imp 5085 104
imp 5078 5086
all 5087
all 5088
all 5089
spec 686 420 1448
spec 5090 127 5091
spec 5071 17 5092
spec 5040 1 5093
spec 5010 5 5094
= 721 127
imp 5096 89
all 5097
imp 5098 89
= 618 420
imp 5100 89
all 5101
imp 5102 89
imp 4981 5008
imp 5103 5104
imp 739 4441
all 5106
spec 5107 17 1448
spec 5105 1 5108
mp 5099 5109 1448
mp 4935 5110 1448
mp 3499 5095 5111
mp 3688 5112 1448
subst 4981 1 5 5113 1448
mp 4966 1448 5114
intro 5115
gen 5116
mp 4937 4954 5117
intro 5118
dne 5119
intro 5120
intro 5121
intro 5122
gen 5123
gen 5124
gen 5125
gen 5126
gen 5127
gen 5128
gen 5129
mp 813 4920 5130
intro 5131
imp 419 339
imp 300 5133
all 5134
+ 420 17
+ 5136 1
= 5137 5
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5135 5142
imp 5143 89
imp 5144 89
imp 300 5145
imp 5146 89
imp 5147 89
all 5148
+ 1292 1
= 5150 5
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 342 5155
imp 5156 89
imp 5157 89
imp 300 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
spec 352 113 1448
spec 5163 5 5164
imp 788 251
imp 929 5166
all 5167
all 5168
imp 5169 89
imp 985 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
imp 755 706
imp 739 5179
all 5180
all 5181
imp 5182 89
all 5183
+ 420 1
= 5185 5
imp 5186 89
all 5187
imp 5188 89
= 8 420
imp 5190 89
all 5191
imp 5192 89
imp 5193 339
imp 300 5194
all 5195
= 1011 5
imp 5197 89
all 5198
imp 5199 89
imp 788 706
imp 929 5201
all 5202
all 5203
imp 5204 89
all 5205
imp 5206 89
imp 5200 5207
imp 5196 5208
imp 300 5209
= 1590 5
imp 5211 89
all 5212
imp 5213 89
imp 4440 706
imp 567 5215
all 5216
all 5217
imp 5218 89
all 5219
imp 5220 89
imp 5214 5221
imp 342 5222
imp 300 5223
all 5224
= 1160 577
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
imp 574 5230
imp 5231 89
imp 5232 706
imp 567 5233
all 5234
all 5235
imp 5236 89
all 5237
imp 5238 89
imp 3550 5239
imp 342 5240
imp 300 5241
all 5242
all 5243
spec 719 127 1448
spec 5244 112 5245
spec 5225 17 5246
spec 5210 1 5247
mp 300 5248 1448
mp 5135 5249 1448
= 5185 5136
imp 5251 89
all 5252
imp 5253 89
= 1011 1292
imp 5255 89
all 5256
imp 5257 89
imp 5154 5200
imp 5258 5259
= 1590 17
imp 5261 89
all 5262
imp 5263 89
imp 108 5214
imp 5264 5265
all 5266
+ 127 5
spec 125 127 1448
spec 5267 5268 5269
spec 5260 1 5270
= 5268 5268
spec 5252 5 1448
refl 5268
law 5274
mp 5272 5273 5275
intro 5276
mp 5254 5271 5277
mp 5141 5278 1448
mp 5189 5250 5279
= 1027 1102
imp 5281 89
all 5282
imp 5283 89
+ 1107 420
= 17 5285
imp 5286 89
all 5287
imp 5288 89
imp 5289 89
imp 5284 5290
imp 5291 89
imp 4440 251
imp 1097 5293
all 5294
all 5295
imp 5296 89
imp 5292 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
= 618 3974
imp 5306 89
all 5307
imp 5308 89
* 1 3974
+ 5310 127
= 5 5311
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 5309 5316
imp 5317 89
= 127 4076
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 4074 5323
imp 5324 89
= 112 4076
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
imp 4074 5330
imp 5331 89
imp 5325 5332
imp 929 5333
all 5334
all 5335
imp 5336 89
imp 5318 5337
imp 5338 89
imp 5339 89
all 5340
imp 5193 472
imp 300 5342
all 5343
= 8 568
imp 5345 89
all 5346
imp 5347 89
imp 5348 553
imp 300 5349
all 5350
* 829 127
s 5352
= 169 5353
imp 5354 89
all 5355
imp 5356 89
* 1 5353
+ 5358 17
= 5 5359
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
imp 5357 5364
imp 5365 89
= 420 577
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
imp 574 5371
imp 5372 89
imp 5373 591
imp 1097 5374
all 5375
all 5376
imp 5377 89
imp 5366 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 335 5383
imp 5351 5384
imp 549 5385
imp 335 424
imp 300 5387
all 5388
= 5 3681
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 3680 5394
imp 5395 89
= 568 748
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 745 5401
imp 5402 89
= 112 748
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 745 5408
imp 5409 89
imp 5403 5410
imp 567 5411
all 5412
all 5413
imp 5414 89
imp 5396 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 419 5420
imp 5389 5421
imp 415 5422
all 5423
spec 607 1 1448
spec 606 5 5425
spec 5424 112 5426
spec 5386 17 5427
mp 296 5428 1448
mp 5344 5429 1448
= 5150 17
imp 5431 89
all 5432
imp 5433 89
= 113 1292
imp 5435 89
all 5436
imp 5437 89
+ 575 127
= 128 5439
imp 5440 89
all 5441
imp 5442 89
+ 5439 1
= 5444 5
imp 5445 89
all 5446
imp 5447 89
imp 5448 691
imp 5443 5449
= 5185 17
imp 5451 89
all 5452
imp 5453 89
imp 108 5189
imp 5454 5455
all 5456
spec 125 17 1448
spec 5457 5136 5458
spec 5450 5 5459
+ 17 420
= 5461 5136
spec 5436 420 1448
+ 1 112
= 113 5464
spec 15 17 1448
spec 5465 420 5466
mp 5462 5463 5467
intro 5468
mp 5438 5460 5469
mp 5434 5470 1448
mp 117 5430 5471
= 1689 1468
imp 5473 89
all 5474
imp 5475 89
+ 1473 568
= 17 5477
imp 5478 89
all 5479
imp 5480 89
imp 5481 89
imp 5476 5482
imp 5483 89
imp 4463 251
imp 1463 5485
all 5486
all 5487
imp 5488 89
imp 5484 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
spec 5495 1 1448
imp 788 5332
imp 929 5499
all 5500
all 5501
imp 5502 89
imp 5318 5503
imp 5504 89
spec 5300 17 1448
mp 5318 1448 1448
= 420 4364
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 4362 5512
imp 5513 89
= 127 4364
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 4362 5519
imp 5520 89
imp 5514 5521
imp 3546 5522
= 420 748
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 745 5528
imp 5529 89
imp 5403 5530
imp 1463 5531
all 5532
spec 5533 5 1448
spec 5523 1 5534
mp 929 5535 1448
* 354 779
s 5537
= 7 5538
imp 5539 89
all 5540
imp 5541 89
* 1 5538
+ 5543 5
= 1017 5544
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 5542 5549
imp 5550 89
imp 5551 5514
imp 3546 5552
imp 4463 5403
imp 1463 5554
all 5555
spec 5556 5 1448
spec 5553 1 5557
mp 929 5558 1448
mp 788 5559 1448
mp 5325 5536 5560
intro 5561
intro 5562
gen 5563
gen 5564
mp 5502 5507 5565
intro 5566
mp 5505 5506 5567
intro 5568
mp 5302 5498 5569
intro 5570
intro 5571
mp 5336 1448 1448
intro 5573
intro 5574
mp 5338 1448 5575
intro 5576
dne 5577
mp 5336 5572 5578
intro 5579
intro 5507
intro 5581
mp 5338 1448 5582
intro 5583
dne 5584
mp 5318 5580 5585
intro 5586
mp 5339 5587 1448
mp 5497 1448 5588
intro 5589
gen 5590
mp 5341 5472 5591
intro 5592
dne 5593
mp 5305 1448 5594
intro 5595
gen 5596
mp 5184 5280 5597
intro 5598
dne 5599
intro 5600
mp 5141 1448 1448
intro 5602
intro 5603
mp 5143 1448 5604
intro 5605
dne 5606
mp 5141 5601 5607
intro 5608
mp 5135 1448 1448
intro 5610
intro 5611
mp 5143 1448 5612
intro 5613
dne 5614
mp 5135 5609 5615
intro 5616
mp 5144 1448 1448
intro 5618
intro 5619
mp 5146 1448 5620
intro 5621
dne 5622
mp 5144 5617 5623
intro 5624
mp 300 1448 1448
intro 5626
intro 5627
mp 5146 1448 5628
intro 5629
dne 5630
mp 300 5625 5631
intro 5632
mp 5147 5633 1448
mp 5178 1448 5634
intro 5635
gen 5636
mp 5149 5165 5637
intro 5638
dne 5639
gen 5640
gen 5641
gen 5642
gen 5643
mp 772 5132 5644
intro 5645
= 169 127
imp 5647 89
all 5648
imp 5649 89
imp 755 5332
imp 5650 5651
all 5652
all 5653
imp 5654 89
all 5655
imp 5656 89
imp 335 5657
all 5658
= 25 17
imp 5660 89
all 5661
imp 5662 89
spec 5658 5 1448
spec 92 5 1448
mp 5663 5664 5665
intro 5666
= 169 617
imp 5668 89
all 5669
imp 5670 89
imp 5671 5651
all 5672
all 5673
imp 5674 89
all 5675
imp 5676 89
imp 479 5677
imp 5658 5678
all 5679
= 2 17
imp 5681 89
all 5682
imp 5683 89
imp 236 707
all 5685
all 5686
imp 5687 89
all 5688
imp 5689 89
imp 5684 5690
ind 5658
= 0 244
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 242 5697
imp 5698 89
imp 4083 5699
imp 236 5700
all 5701
all 5702
spec 5688 0 1448
= 169 17
imp 5705 89
all 5706
imp 5707 89
spec 181 5 1448
= 721 0
imp 5710 89
all 5711
imp 5712 89
imp 97 3554
imp 5713 5714
spec 3567 0 3568
spec 5715 5 5716
mp 236 5717 1448
spec 97 5 1448
mp 5684 5718 5719
mp 5708 5709 5720
intro 5721
dne 5722
intro 5723
intro 5724
gen 5725
gen 5726
mp 5703 5704 5727
intro 5728
intro 5729
mp 5691 5692 5730
mp 335 1448 1448
= 169 619
imp 5733 89
all 5734
imp 5735 89
imp 788 591
imp 5736 5737
all 5738
all 5739
imp 5740 89
all 5741
imp 5742 89
imp 4371 89
all 5744
imp 755 89
all 5746
imp 5747 89
= 779 244
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 242 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
all 5758
spec 391 420 1448
spec 5759 127 5760
spec 5748 5 5761
imp 4440 5410
imp 833 5763
all 5764
all 5765
imp 5766 89
all 5767
imp 5768 89
* 617 420
s 5770
= 169 5771
imp 5772 89
all 5773
imp 5774 89
* 1 5771
+ 5776 17
= 5 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5775 5782
imp 5783 89
imp 5530 5410
imp 739 5785
all 5786
all 5787
imp 5788 89
imp 5784 5789
imp 5790 89
imp 5791 89
all 5792
= 59 568
imp 5794 89
all 5795
imp 5796 89
imp 5193 5797
imp 300 5798
all 5799
* 619 568
s 5801
= 169 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 17
= 5 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
= 568 781
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 778 5820
imp 5821 89
= 112 781
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
imp 778 5827
imp 5828 89
imp 5822 5829
imp 929 5830
all 5831
all 5832
imp 5833 89
imp 5815 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5193 5839
imp 5800 5840
imp 1503 5841
= 287 568
imp 5843 89
all 5844
imp 5845 89
= 59 575
imp 5847 89
all 5848
imp 5849 89
imp 335 5850
imp 300 5851
all 5852
= 5 4959
imp 5854 89
all 5855
imp 5856 89
imp 5857 89
imp 4958 5858
imp 5859 89
= 575 4433
imp 5861 89
all 5862
imp 5863 89
imp 5864 89
imp 4431 5865
imp 5866 89
= 112 4433
imp 5868 89
all 5869
imp 5870 89
imp 5871 89
imp 4431 5872
imp 5873 89
imp 5867 5874
imp 567 5875
all 5876
all 5877
imp 5878 89
imp 5860 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5348 5884
imp 5853 5885
imp 5846 5886
all 5887
= 746 577
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 574 5893
imp 5894 89
imp 5895 591
imp 567 5896
all 5897
all 5898
imp 5899 89
imp 563 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 335 5905
imp 556 5906
imp 549 5907
all 5908
all 5909
spec 607 5 1448
spec 5910 112 5911
spec 5888 17 5912
spec 5842 1 5913
mp 415 5914 1448
= 8 575
imp 5916 89
all 5917
imp 5918 89
imp 5919 5797
imp 300 5920
spec 5921 1 1448
mp 300 5922 1448
= 128 568
imp 5924 89
all 5925
imp 5926 89
imp 5189 108
imp 1382 5928
spec 125 1 1448
spec 124 112 5930
spec 5929 420 5931
mp 419 5932 1448
mp 5927 5933 1448
mp 5348 5923 5934
intro 5935
intro 5936
gen 5937
mp 427 5915 5938
= 1590 127
imp 5940 89
all 5941
imp 5942 89
imp 3550 108
imp 4580 5944
spec 124 568 5930
spec 5945 112 5946
* 617 575
s 5948
= 7 5949
imp 5950 89
all 5951
imp 5952 89
* 1 5949
+ 5954 5
= 746 5955
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5953 5960
imp 5961 89
= 8 746
imp 5963 89
all 5964
imp 5965 89
imp 5962 5966
= 8 779
imp 5968 89
all 5969
imp 5970 89
imp 788 5971
all 5972
= 8 1017
imp 5974 89
all 5975
imp 5976 89
imp 4947 5977
all 5978
all 5979
spec 612 568 1448
spec 5980 420 5981
spec 5973 17 5982
spec 5967 1 5983
mp 4371 5984 1448
mp 5919 5947 5985
mp 5943 5986 1448
mp 419 5939 5987
imp 4463 5829
imp 2917 5989
all 5990
all 5991
imp 5992 89
all 5993
imp 5994 89
spec 5993 1 1448
= 5 420
imp 5997 89
= 721 575
imp 5999 89
all 6000
imp 6001 89
= 568 5060
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
imp 5059 6007
imp 6008 89
= 127 5060
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 5059 6014
imp 6015 89
imp 6009 6016
imp 6002 6017
= 420 4433
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 4431 6023
imp 6024 89
imp 5867 6025
imp 1097 6026
all 6027
spec 6028 5 1448
spec 6018 1 6029
mp 739 6030 1448
* 354 1017
s 6032
= 7 6033
imp 6034 89
all 6035
imp 6036 89
* 1 6033
+ 6038 5
= 1160 6039
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
imp 6037 6044
imp 6045 89
imp 6046 6009
imp 6002 6047
imp 4487 5867
imp 1097 6049
all 6050
spec 6051 5 1448
spec 6048 1 6052
mp 739 6053 1448
mp 4440 6054 1448
mp 5530 6031 6055
intro 6056
= 25 568
imp 6058 89
all 6059
imp 6060 89
spec 4583 420 4584
spec 4590 420 4591
mp 833 6063 1448
mp 6061 6062 6064
mp 5998 6065 1448
mp 739 6057 6066
mp 5410 1448 6067
intro 6068
* 6 746
s 6070
= 169 6071
imp 6072 89
all 6073
imp 6074 89
* 1 6071
+ 6076 17
= 127 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6075 6082
imp 6083 89
subst 3291 5 420 1448 3293
* 829 779
s 6086
= 7 6087
imp 6088 89
all 6089
imp 6090 89
* 1 6087
+ 6092 5
= 1017 6093
imp 6094 89
all 6095
imp 6096 89
imp 6097 89
imp 6091 6098
imp 6099 89
* 1003 746
s 6101
= 7 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 5
= 127 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 618 6087
imp 6116 89
all 6117
imp 6118 89
+ 6092 127
= 1017 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
* 1003 1017
s 6128
= 1027 6129
imp 6130 89
all 6131
imp 6132 89
* 1 6129
+ 6134 420
= 1160 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
= 7 6129
imp 6143 89
all 6144
imp 6145 89
+ 6134 5
= 1160 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
imp 6154 3153
imp 6142 6155
* 1203 1160
s 6157
= 169 6158
imp 6159 89
all 6160
imp 6161 89
* 1 6158
+ 6163 17
= 1065 6164
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
imp 6162 6169
imp 6170 89
= 7 6158
imp 6172 89
all 6173
imp 6174 89
+ 6163 5
= 1065 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6175 6181
imp 6182 89
imp 6183 104
imp 6171 6184
all 6185
* 354 1065
s 6187
= 169 6188
imp 6189 89
all 6190
imp 6191 89
* 1 6188
+ 6193 17
= 1028 6194
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 6192 6199
imp 6200 89
= 7 6188
imp 6202 89
all 6203
imp 6204 89
+ 6193 5
= 1028 6206
imp 6207 89
all 6208
imp 6209 89
imp 6210 89
imp 6205 6211
imp 6212 89
imp 6213 104
imp 6201 6214
all 6215
all 6216
= 1057 518
imp 6218 89
all 6219
imp 6220 89
imp 6221 89
imp 516 6222
imp 6223 89
= 1057 673
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
imp 672 6229
imp 6230 89
imp 6231 104
imp 6224 6232
all 6233
all 6234
all 6235
spec 686 779 1448
spec 6236 746 6237
spec 6217 420 6238
spec 6186 112 6239
spec 6156 1 6240
mp 6127 6241 1448
mp 6100 6242 1448
subst 6115 112 1 6243 1448
intro 6244
* 6 1017
s 6246
= 169 6247
imp 6248 89
all 6249
imp 6250 89
* 1 6247
+ 6252 17
= 1160 6253
imp 6254 89
all 6255
imp 6256 89
imp 6257 89
imp 6251 6258
imp 6259 89
subst 2579 420 5 6085 2640
subst 6260 5 420 6261 1448
mp 6100 6245 6262
subst 6084 420 5 6085 6263
mp 5410 1448 6264
intro 6265
mp 5998 6069 6266
intro 6267
dne 6268
intro 6269
intro 6270
gen 6271
gen 6272
mp 5766 5996 6273
intro 6274
intro 6275
mp 5788 1448 1448
intro 6277
intro 6278
mp 5790 1448 6279
intro 6280
dne 6281
mp 5788 6276 6282
intro 6283
mp 5784 1448 1448
intro 6285
intro 6286
mp 5790 1448 6287
intro 6288
dne 6289
mp 5784 6284 6290
intro 6291
mp 5791 6292 1448
mp 5995 1448 6293
intro 6294
gen 6295
mp 5793 5988 6296
intro 6297
dne 6298
mp 5769 1448 6299
intro 6300
gen 6301
mp 5745 5762 6302
intro 6303
dne 6304
mp 5743 1448 6305
intro 6306
gen 6307
mp 5656 5732 6308
intro 6309
dne 6310
intro 6311
= 25 168
imp 6313 89
all 6314
imp 6315 89
imp 186 108
imp 6316 6317
spec 124 193 5930
spec 6318 17 6319
spec 102 1 1448
mp 102 6320 6321
mp 479 6322 1448
mp 335 6312 6323
intro 6324
intro 6325
gen 6326
mp 5680 5731 6327
mp 5659 5667 6328
intro 6329
intro 6330
intro 6331
gen 6332
gen 6333
gen 6334
gen 6335
mp 720 5646 6336
intro 6337
+ 526 5
= 6339 420
imp 6340 89
all 6341
imp 6342 89
imp 6343 89
imp 672 6344
imp 6345 89
+ 526 17
= 6347 420
imp 6348 89
all 6349
imp 6350 89
imp 6351 89
imp 516 6352
imp 6353 89
= 721 5771
imp 6355 89
all 6356
imp 6357 89
* 5771 1
+ 6359 112
= 6360 568
imp 6361 89
all 6362
imp 6363 89
imp 6364 89
imp 6358 6365
imp 6366 89
= 7 5771
imp 6368 89
all 6369
imp 6370 89
+ 6359 5
= 6372 568
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 6371 6377
imp 6378 89
imp 6379 3008
imp 6367 6380
* 5802 1
+ 6382 17
= 6383 575
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
imp 5806 6388
imp 6389 89
= 7 5802
imp 6391 89
all 6392
imp 6393 89
+ 6382 5
= 6395 575
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
imp 6394 6400
imp 6401 89
imp 6402 104
imp 6390 6403
all 6404
= 643 746
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
imp 642 6410
imp 6411 89
= 360 746
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 358 6417
imp 6418 89
imp 6419 104
imp 6412 6420
all 6421
all 6422
spec 662 127 1448
spec 6423 237 6424
spec 6405 5 6425
spec 6381 1 6426
+ 5776 5
= 568 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6371 6433
imp 6434 89
imp 6435 6379
* 570 1
+ 6437 5
= 6438 575
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 574 6443
imp 6444 89
imp 584 6445
all 6446
= 746 244
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
imp 242 6452
imp 6453 89
= 374 746
imp 6455 89
all 6456
imp 6457 89
imp 6458 89
imp 242 6459
imp 6460 89
imp 6454 6461
all 6462
all 6463
spec 667 127 1448
spec 6464 112 6465
spec 6447 17 6466
spec 6436 5 6467
mp 525 6468 1448
mp 6354 6427 6469
spec 6436 1 6467
mp 680 6471 1448
mp 6346 6470 6472
intro 6473
intro 6474
gen 6475
gen 6476
gen 6477
gen 6478
gen 6479
mp 687 6338 6480
intro 6481
mp 242 1448 1448
intro 6483
intro 6484
mp 250 1448 6485
intro 6486
dne 6487
mp 242 1448 6488
mp 248 1448 1448
intro 6490
intro 6491
mp 250 1448 6492
intro 6493
dne 6494
spec 6349 1 1448
* 484 5
+ 6497 17
= 6498 1
subst 1560 127 244 1448 1562
= 6498 42
= 526 517
spec 66 238 1448
spec 6502 1 6503
refl 374
law 6505
subst 6501 373 243 6504 6506
subst 6499 244 127 6500 6507
mp 375 6496 6508
intro 6509
mp 6351 1448 6510
intro 6511
gen 6512
mp 247 6495 6513
intro 6514
dne 6515
mp 378 6489 6516
intro 6517
intro 6518
gen 6519
gen 6520
gen 6521
gen 6522
mp 668 6482 6523
intro 6524
imp 629 89
all 6526
+ 624 17
= 625 6528
= 2782 5464
= 127 112
imp 6530 6531
spec 2791 17 2792
spec 6532 624 6533
+ 3154 127
= 6535 1
+ 3140 112
+ 3154 112
= 6537 6538
imp 335 3008
imp 121 6540
spec 214 5 1448
spec 6541 1 6542
= 721 619
imp 6544 89
all 6545
imp 6546 89
= 618 829
imp 6548 89
all 6549
imp 6550 89
+ 933 112
= 6552 568
+ 3140 127
= 6554 568
imp 6555 204
imp 6553 6556
imp 6551 6557
= 1027 1003
imp 6559 89
all 6560
imp 6561 89
+ 1101 127
= 6563 575
* 829 1
+ 6565 420
= 6566 575
imp 6567 204
imp 6564 6568
imp 6562 6569
all 6570
= 1689 1203
imp 6572 89
all 6573
imp 6574 89
+ 1467 420
= 6576 746
* 1003 1
+ 6578 17
= 6579 746
imp 6580 204
imp 6577 6581
imp 6575 6582
all 6583
all 6584
= 618 1168
imp 6586 89
all 6587
imp 6588 89
+ 1204 112
= 6590 779
* 1203 1
+ 6592 17
= 6593 779
imp 6594 204
imp 6591 6595
imp 6589 6596
all 6597
all 6598
all 6599
= 625 1017
= 628 1017
imp 6602 204
imp 6601 6603
imp 623 6604
all 6605
all 6606
all 6607
all 6608
spec 637 420 1448
spec 6609 127 6610
spec 6600 17 6611
spec 6585 112 6612
spec 6571 1 6613
spec 6558 5 6614
mp 6547 6615 1448
mp 629 6616 1448
mp 626 6617 1448
mp 108 6543 6618
= 1027 829
imp 6620 89
all 6621
imp 6622 89
= 6535 568
= 6537 568
imp 6625 335
imp 6624 6626
imp 6623 6627
= 1689 1003
imp 6629 89
all 6630
imp 6631 89
+ 1101 420
= 6633 575
+ 6565 127
= 6635 575
imp 6636 204
imp 6634 6637
imp 6632 6638
all 6639
= 1004 1203
imp 6641 89
all 6642
imp 6643 89
+ 1467 568
= 6645 746
imp 6646 6581
imp 6644 6647
all 6648
all 6649
spec 6600 112 6611
spec 6650 17 6651
spec 6640 5 6652
spec 6628 1 6653
mp 623 6654 1448
mp 626 6655 1448
mp 629 6656 1448
mp 204 6619 6657
subst 3291 5 1 6658 3293
subst 3009 1 5 6659 3013
refl 6528
law 6661
subst 6539 5 1 6660 6662
= 1 6552
refl 628
law 6665
subst 6664 628 420 1448 6666
subst 2628 628 6528 6663 6667
subst 6536 420 6528 6668 1448
mp 6529 6534 6669
mp 3152 1448 6670
intro 6671
gen 6672
mp 6527 1448 6673
intro 6674
dne 6675
mp 37 1448 6676
intro 6677
gen 6678
mp 646 1448 6679
intro 6680
dne 6681
intro 6682
mp 654 1448 1448
intro 6684
intro 6685
mp 656 1448 6686
intro 6687
dne 6688
mp 654 6683 6689
intro 6690
mp 358 1448 1448
intro 6692
intro 6693
mp 656 1448 6694
intro 6695
dne 6696
mp 358 6691 6697
intro 6698
mp 657 6699 1448
intro 6700
mp 647 1448 1448
intro 6702
intro 6703
mp 649 1448 6704
intro 6705
dne 6706
mp 647 6701 6707
intro 6708
mp 642 1448 1448
intro 6710
intro 6711
mp 649 1448 6712
intro 6713
dne 6714
mp 642 6709 6715
intro 6716
mp 650 6717 1448
intro 6718
intro 6719
gen 6720
gen 6721
gen 6722
gen 6723
mp 663 6525 6724
intro 6725
s 6535
+ 6727 1
= 6728 6535
imp 6729 89
all 6730
imp 6731 89
spec 181 625 1448
+ 6552 1
= 6734 6535
imp 6735 89
all 6736
imp 6737 89
= 6728 6552
imp 6739 89
all 6740
imp 6741 89
+ 3726 420
s 6743
+ 6744 1
* 829 17
+ 6746 127
= 6745 6747
imp 6748 89
all 6749
imp 6750 89
+ 6747 1
= 6752 5
imp 6753 89
all 6754
imp 6755 89
= 6745 5
imp 6757 89
all 6758
imp 6759 89
imp 6756 6760
imp 6751 6761
* 1003 127
+ 6763 568
s 6764
+ 6765 1
= 6766 17
imp 6767 89
all 6768
imp 6769 89
= 6766 5
imp 6771 89
all 6772
imp 6773 89
imp 108 6774
imp 6770 6775
all 6776
s 625
spec 125 6778 1448
spec 6777 628 6779
spec 6762 625 6780
+ 3154 619
+ 6782 1
= 6783 6552
imp 6784 89
all 6785
imp 6786 89
= 6728 6782
imp 6788 89
all 6789
imp 6790 89
+ 3726 829
= 6745 6792
imp 6793 89
all 6794
imp 6795 89
+ 6792 1
= 6797 5
imp 6798 89
all 6799
imp 6800 89
imp 6801 6760
imp 6796 6802
+ 624 617
spec 6777 6804 6779
spec 6803 628 6805
+ 3154 617
+ 6807 1
= 6808 6782
imp 6809 89
all 6810
imp 6811 89
= 6728 6807
imp 6813 89
all 6814
imp 6815 89
+ 3726 619
= 6745 6817
imp 6818 89
all 6819
imp 6820 89
+ 6817 1
= 6822 5
imp 6823 89
all 6824
imp 6825 89
imp 6826 6760
imp 6821 6827
+ 624 354
spec 6777 6829 6779
spec 6828 6804 6830
= 6778 6829
= 6727 1
imp 6833 6760
spec 110 6778 1448
spec 6834 6829 6835
= 1 6807
addS 624 112
law 6838
refl 6829
law 6840
subst 6837 6829 6778 6839 6841
mp 6832 6836 6842
mp 6816 6831 6843
+ 3154 1
= 6845 3154
imp 6846 89
all 6847
imp 6848 89
+ 3726 1
= 6850 3726
imp 6851 89
all 6852
imp 6853 89
= 1027 5
imp 6855 89
all 6856
imp 6857 89
+ 3726 5
= 6822 6859
imp 6860 89
all 6861
imp 6862 89
imp 6858 6863
imp 6854 6864
+ 6763 1
= 6866 6763
imp 6867 89
all 6868
imp 6869 89
+ 6763 17
+ 6871 1
+ 6763 5
= 6872 6873
imp 6874 89
all 6875
imp 6876 89
imp 108 6877
imp 6870 6878
all 6879
+ 4762 1
= 6881 112
imp 6882 89
all 6883
imp 6884 89
+ 4762 17
+ 6886 1
= 6887 135
imp 6888 89
all 6889
imp 6890 89
imp 108 6891
imp 6885 6892
all 6893
all 6894
spec 144 624 1448
spec 6895 624 6896
spec 6880 354 6897
spec 6865 617 6898
spec 92 624 1448
mp 6849 6899 6900
mp 623 6901 1448
mp 6812 6844 6902
mp 6791 6806 6903
+ 933 1
= 6905 6552
imp 6906 89
all 6907
imp 6908 89
= 6783 933
imp 6910 89
all 6911
imp 6912 89
= 6797 6746
imp 6914 89
all 6915
imp 6916 89
+ 6746 1
= 6918 5
imp 6919 89
all 6920
imp 6921 89
imp 6922 6801
imp 6917 6923
+ 6763 1003
+ 6925 1
= 6926 17
imp 6927 89
all 6928
imp 6929 89
= 6926 5
imp 6931 89
all 6932
imp 6933 89
imp 108 6934
imp 6930 6935
all 6936
spec 125 6804 1448
spec 6937 627 6938
spec 6924 628 6939
* 619 168
+ 6941 1
= 6942 933
imp 6943 89
all 6944
imp 6945 89
= 6783 6941
imp 6947 89
all 6948
imp 6949 89
* 829 354
= 6797 6951
imp 6952 89
all 6953
imp 6954 89
+ 6951 1
= 6956 5
imp 6957 89
all 6958
imp 6959 89
imp 6960 6801
imp 6955 6961
* 617 6
spec 6937 6963 6938
spec 6962 627 6964
= 6804 6963
= 6782 1
imp 6967 6801
spec 110 6804 1448
spec 6968 6963 6969
= 1 6941
mulS 617 5
law 6972
refl 6963
law 6974
subst 6971 6963 6804 6973 6975
mp 6966 6970 6976
mp 6950 6965 6977
= 6956 1101
imp 6979 89
all 6980
imp 6981 89
imp 3554 6982
imp 3725 6983
= 1004 1003
imp 6985 89
all 6986
imp 6987 89
* 1003 17
+ 6989 1
= 6990 1467
imp 6991 89
all 6992
imp 6993 89
imp 108 6994
imp 6988 6995
all 6996
= 1583 112
imp 6998 89
all 6999
imp 7000 89
* 1203 17
+ 7002 1
= 7003 148
imp 7004 89
all 7005
imp 7006 89
imp 108 7007
imp 7001 7008
all 7009
all 7010
spec 157 617 1448
spec 7011 617 7012
spec 6997 6 7013
spec 6984 1 7014
mp 3721 7015 3760
mp 186 7016 1448
mp 6946 6978 7017
mp 6913 6940 7018
= 628 628
spec 6907 17 1448
mp 7020 7021 6666
intro 7022
mp 6909 7019 7023
mp 6787 6904 7024
mp 6742 6781 7025
= 628 625
= 6552 1
imp 7028 6756
spec 110 628 1448
spec 7029 625 7030
= 1 6535
refl 625
law 7033
subst 7032 625 420 1448 7034
subst 7028 420 625 7035 1448
mp 7027 7031 7036
mp 6738 7026 7037
mp 6732 6733 7038
intro 7039
imp 204 89
spec 615 1 1448
spec 614 5 7042
mp 7041 7043 1448
mp 186 7040 7044
intro 7045
dne 7046
intro 7047
intro 7048
intro 7049
gen 7050
gen 7051
gen 7052
gen 7053
gen 7054
gen 7055
mp 638 6726 7056
intro 7057
imp 3009 89
spec 210 1 1448
spec 209 5 7060
imp 343 335
spec 206 5 1448
spec 7062 1 7063
mp 200 7064 1448
mp 204 7061 7065
imp 3008 121
spec 110 5 1448
spec 7067 1 7068
subst 3009 1 5 1448 3013
mp 104 7069 7070
mp 108 1448 7071
intro 7072
mp 7059 7066 7073
intro 7074
gen 7075
gen 7076
mp 616 7058 7077
intro 7078
+ 5 243
= 7080 127
spec 1380 243 1448
* 5 484
+ 17 7083
= 7084 1
= 25 42
spec 15 5 1448
spec 7086 243 7087
subst 7085 244 127 6500 7088
mp 7081 7082 7089
intro 7090
mp 1382 1448 7091
intro 7092
gen 7093
mp 247 6495 7094
intro 7095
dne 7096
intro 7097
gen 7098
gen 7099
gen 7100
gen 7101
mp 613 7079 7102
intro 7103
= 7 127
imp 7105 89
all 7106
imp 7107 89
* 6 420
s 7109
* 7110 1
* 5771 17
s 7112
= 7111 7113
imp 7114 89
all 7115
imp 7116 89
imp 7108 7117
all 7118
imp 7119 89
all 7120
imp 204 424
imp 300 7122
all 7123
* 6 568
s 7125
* 7126 1
* 4358 17
s 7128
= 7127 7129
imp 7130 89
all 7131
imp 7132 89
imp 479 7133
all 7134
imp 7135 89
all 7136
imp 7137 89
imp 7124 7138
imp 415 7139
spec 498 17 1448
spec 7140 5 7141
mp 549 7142 1448
mp 556 7143 1448
+ 5776 112
= 5 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 6358 7150
imp 7151 89
imp 755 5410
imp 739 7153
all 7154
all 7155
imp 7156 89
imp 7152 7157
imp 7158 89
imp 7159 89
all 7160
imp 7161 89
s 6497
* 483 420
+ 7164 17
* 7163 7165
+ 420 7166
= 7167 518
imp 7168 89
all 7169
imp 7170 89
imp 7171 89
imp 516 7172
imp 7173 89
* 5802 112
s 7175
* 5801 575
+ 7177 127
* 7176 7178
+ 575 7179
= 7180 577
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
imp 574 7185
imp 7186 89
imp 584 7187
imp 567 7188
all 7189
all 7190
imp 7191 89
imp 7174 7192
imp 7193 89
s 373
* 237 127
+ 7196 5
* 7195 7197
+ 127 7198
spec 7160 7199 1448
= 25 483
imp 7201 89
all 7202
imp 7203 89
imp 121 4589
spec 175 5 1448
spec 7205 237 7206
= 128 483
imp 7208 89
all 7209
imp 7210 89
= 25 127
imp 7212 89
all 7213
imp 7214 89
= 113 420
imp 7216 89
all 7217
imp 7218 89
imp 5189 121
imp 7219 7220
= 128 17
imp 7222 89
all 7223
imp 7224 89
imp 108 691
imp 7225 7226
all 7227
spec 125 5 1448
spec 7228 112 7229
spec 7221 237 7230
mp 7215 7231 1448
+ 4257 1
= 7233 483
imp 7234 89
all 7235
imp 7236 89
= 128 4257
imp 7238 89
all 7239
imp 7240 89
* 51 420
= 5185 7242
imp 7243 89
all 7244
imp 7245 89
+ 7242 1
= 7247 5
imp 7248 89
all 7249
imp 7250 89
imp 7251 5189
imp 7246 7252
= 1011 17
imp 7254 89
all 7255
imp 7256 89
imp 108 5200
imp 7257 7258
all 7259
spec 125 112 1448
spec 7260 3853 7261
spec 7253 237 7262
= 112 3853
imp 3153 5189
spec 110 112 1448
spec 7265 3853 7266
= 1 4257
spec 56 112 1448
refl 3853
law 7270
subst 7268 3853 112 7269 7271
mp 7264 7267 7272
mp 7241 7263 7273
= 128 127
imp 7275 89
all 7276
imp 7277 89
= 7247 624
imp 7279 89
all 7280
imp 7281 89
imp 5189 7282
imp 3302 7283
= 287 619
imp 7285 89
all 7286
imp 7287 89
+ 3442 1
= 7289 933
imp 7290 89
all 7291
imp 7292 89
imp 108 7293
imp 7288 7294
all 7295
= 7289 148
imp 7297 89
all 7298
imp 7299 89
imp 108 7300
imp 549 7301
all 7302
all 7303
spec 157 51 1448
spec 7304 168 7305
spec 7296 112 7306
spec 7284 112 7307
mp 3298 7308 3311
spec 92 112 1448
mp 7278 7309 7310
mp 7237 7274 7311
mp 7211 7232 7312
mp 7204 7207 7313
mp 516 1448 7314
* 1 7197
+ 7316 127
* 7317 238
+ 7318 5
= 7199 7319
spec 7169 7317 1448
s 526
* 7322 7165
+ 420 7323
* 1 7165
+ 7325 420
* 7326 484
+ 7327 17
= 7324 7328
s 6359
* 5770 568
+ 7331 5
* 7330 7332
+ 568 7333
* 1 7332
+ 7335 568
* 7336 5771
+ 7337 5
= 7334 7338
all 7339
s 6382
* 5801 17
+ 7342 5
* 7341 7343
+ 17 7344
* 1 7343
+ 7346 17
* 7347 5802
+ 7348 5
= 7345 7349
all 7350
all 7351
spec 511 237 1448
spec 7352 127 7353
spec 7340 5 7354
spec 7329 1 7355
mp 7320 7321 7356
intro 7357
mp 7171 7315 7358
intro 7359
mp 7174 1448 7360
= 6437 7179
imp 7362 89
all 7363
imp 7364 89
* 4922 1
= 7366 5
imp 7367 89
all 7368
imp 7369 89
+ 746 5
= 7371 4959
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 4958 7376
imp 7377 89
imp 7370 7378
imp 4966 7379
+ 7331 112
* 7113 7381
= 169 4968
imp 7383 89
all 7384
imp 7385 89
+ 4973 17
= 779 7387
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 7386 7392
imp 7393 89
* 4968 1
= 7395 5
imp 7396 89
all 7397
imp 7398 89
+ 779 5
= 7400 7387
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7386 7405
imp 7406 89
imp 7399 7407
imp 7394 7408
all 7409
= 169 5538
imp 7411 89
all 7412
imp 7413 89
+ 5543 17
= 1017 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7414 7420
imp 7421 89
* 5538 1
= 7423 5
imp 7424 89
all 7425
imp 7426 89
+ 1017 5
= 7428 7415
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
imp 7414 7433
imp 7434 89
imp 7427 7435
imp 7422 7436
all 7437
all 7438
= 1160 518
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 516 7444
imp 7445 89
+ 1160 5
= 7447 518
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
imp 516 7452
imp 7453 89
imp 530 7454
imp 7446 7455
all 7456
all 7457
all 7458
spec 544 568 1448
spec 7459 420 7460
spec 7439 5 7461
spec 7410 1 7462
spec 7380 7382 7463
mp 584 7464 1448
= 6437 7176
imp 7466 89
all 7467
imp 7468 89
* 829 575
s 7470
* 7471 127
s 7472
= 7366 7473
imp 7474 89
all 7475
imp 7476 89
* 7473 5
= 7366 7478
imp 7479 89
all 7480
imp 7481 89
imp 7477 7482
= 7395 17
imp 7484 89
all 7485
imp 7486 89
= 7395 69
imp 7488 89
all 7489
imp 7490 89
imp 7487 7491
all 7492
spec 320 7110 1448
spec 7493 7113 7494
spec 7483 7381 7495
= 7 568
imp 7497 89
all 7498
imp 7499 89
* 6 575
s 7501
* 7502 1
= 7503 7473
imp 7504 89
all 7505
imp 7506 89
imp 7500 7507
spec 7508 5 1448
mp 567 7509 1448
mp 7469 7496 7510
mp 7365 7465 7511
intro 7512
intro 7513
gen 7514
gen 7515
mp 7191 7361 7516
intro 7517
mp 7194 7200 7518
intro 7519
mp 7162 1448 7520
intro 7521
gen 7522
mp 7121 7144 7523
intro 7524
dne 7525
intro 7526
intro 7527
intro 7528
gen 7529
gen 7530
gen 7531
gen 7532
mp 608 7104 7533
intro 7534
mp 516 1448 1448
intro 7536
intro 7537
mp 524 1448 7538
intro 7539
dne 7540
mp 516 1448 7541
mp 522 1448 1448
intro 7543
intro 7544
mp 524 1448 7545
intro 7546
dne 7547
+ 568 17
= 7549 7145
imp 7550 89
all 7551
imp 7552 89
= 6359 17
imp 7554 89
all 7555
+ 575 112
+ 5807 127
= 7557 7558
imp 7559 89
all 7560
imp 7561 89
* 8 5771
+ 7563 112
= 7549 7564
spec 7560 8 1448
* 18 5802
+ 7567 127
= 5464 7568
* 5 5771
+ 7570 112
subst 2465 568 7571 1448 2574
* 17 5802
+ 7573 127
+ 7574 1
= 7575 7568
* 5802 5
= 1 7577
refl 6359
law 7579
subst 7578 6359 17 1448 7580
subst 1552 17 6359 7581 1554
+ 7574 7577
= 7583 1
* 127 420
* 1 7585
* 5 7585
* 5 420
+ 7588 112
+ 7587 7589
+ 5 7590
+ 2576 7591
+ 7586 7592
+ 1 7593
= 1 7568
= 7568 1
+ 7587 7588
+ 5 7597
+ 2576 7598
+ 7586 7599
+ 1 7600
+ 7601 112
* 420 568
* 5 7603
* 5 568
* 17 7603
* 17 568
+ 7606 7607
+ 17 7608
+ 7605 7609
+ 7604 7610
+ 5 7611
+ 7612 127
= 7613 1
+ 7600 112
+ 1 7615
+ 7611 127
+ 5 7617
= 7618 8
= 7617 1
+ 7599 112
+ 7586 7621
+ 7610 127
+ 7604 7623
+ 7604 1
= 7624 7625
= 7623 1
+ 7598 112
+ 2576 7628
+ 7609 127
+ 7605 7630
+ 7605 1
= 7631 7632
= 7630 1
+ 7597 112
+ 5 7635
+ 7608 127
+ 17 7637
= 7638 25
+ 7608 1
+ 7607 1
+ 7606 7641
= 7640 7642
* 568 575
* 112 7644
+ 7645 5
+ 7646 1
+ 7645 8
= 7647 7648
all 7649
spec 23 7587 1448
spec 7650 7588 7651
spec 7643 112 7652
refl 7636
law 7654
subst 7639 7635 7590 7653 7655
+ 7609 1
+ 17 7640
= 7657 7658
+ 112 8
= 159 7660
all 7661
spec 23 5 1448
spec 7662 7597 7663
spec 7659 112 7664
subst 7634 7636 7591 7656 7665
refl 7629
law 7667
subst 7633 7628 7591 7666 7668
+ 7610 1
+ 7605 7657
= 7670 7671
* 17 575
+ 7673 5
+ 7674 1
+ 7673 8
= 7675 7676
all 7677
spec 23 2576 1448
spec 7678 7598 7679
spec 7672 112 7680
subst 7627 7629 7592 7669 7681
refl 7622
law 7683
subst 7626 7621 7592 7682 7684
+ 7611 1
+ 7604 7670
= 7686 7687
* 17 7644
+ 7689 5
+ 7690 1
+ 7689 8
= 7691 7692
all 7693
spec 23 7586 1448
spec 7694 7599 7695
spec 7688 112 7696
subst 7620 7622 7593 7685 7697
refl 7616
law 7699
subst 7619 7615 7593 7698 7700
+ 7612 1
+ 5 7686
= 7702 7703
spec 23 1 1448
spec 22 7600 7705
spec 7704 112 7706
subst 7614 7616 7594 7701 7707
= 7568 2782
= 7567 1
+ 7585 420
+ 51 7711
* 13 7712
+ 5 17
+ 7603 568
+ 51 7715
* 7714 7716
= 7717 1
+ 7586 2576
+ 1 7719
+ 7720 7598
+ 7604 7605
+ 5 7722
+ 7723 7609
= 7724 1
+ 7719 7598
+ 1 7726
+ 7722 7609
+ 5 7728
= 7729 8
+ 7722 1
+ 7604 7632
= 7731 7732
spec 7694 2576 7695
spec 7733 7598 7734
refl 7727
law 7736
subst 7730 7726 7600 7735 7737
+ 7723 1
+ 5 7731
= 7739 7740
spec 22 7719 7705
spec 7741 7598 7742
subst 7725 7727 7601 7738 7743
* 1 7712
* 5 7712
+ 7745 7746
* 5 7716
* 17 7716
+ 7748 7749
= 7750 1
+ 7720 7746
+ 7723 7749
= 7753 7739
= 7749 1
* 5 51
* 5 7711
+ 7756 7757
* 17 51
* 17 7715
+ 7759 7760
= 7761 1
+ 5 7757
+ 17 7760
= 7764 25
+ 7603 1
* 17 7766
+ 7606 70
= 7767 7768
* 112 8
+ 148 309
= 7770 7771
all 7772
spec 74 5 1448
spec 7773 7585 7774
spec 7769 420 7775
refl 7763
law 7777
subst 7765 7757 7597 7776 7778
+ 1 7760
= 7761 7780
spec 53 5 1448
refl 7758
law 7783
subst 7781 7756 5 7782 7784
subst 7762 7763 7598 7779 7785
* 17 287
+ 7759 70
= 7787 7788
spec 7773 51 7774
spec 7789 7711 7790
subst 7755 7758 7598 7786 7791
refl 7752
law 7793
subst 7754 7746 7598 7792 7794
+ 1 7749
= 7750 7796
= 7748 1
* 1 7711
+ 52 7799
* 5 7715
+ 7756 7801
= 7802 1
+ 1 7799
+ 5 7801
= 7805 8
* 5 7766
+ 7604 59
= 7807 7808
spec 74 1 1448
spec 73 7585 7810
spec 7809 420 7811
refl 7804
law 7813
subst 7806 7799 7719 7812 7814
+ 1 7801
= 7802 7816
spec 53 1 1448
refl 7800
law 7819
subst 7817 52 1 7818 7820
subst 7803 7804 7720 7815 7821
* 5 287
+ 7756 59
= 7823 7824
spec 73 51 7810
spec 7825 7711 7826
subst 7798 7800 7720 7822 7827
refl 7747
law 7829
subst 7797 7745 7720 7828 7830
subst 7751 7752 7721 7795 7831
* 7714 1
+ 59 70
= 7833 7834
spec 80 1 1448
spec 79 5 7836
spec 7835 7712 7837
subst 7718 7747 7721 7832 7838
subst 7718 7721 7601 7744 7839
* 13 5771
* 7714 5802
= 7842 7833
= 5802 1
+ 7711 51
+ 7715 51
= 7846 1
+ 51 420
+ 7585 7848
+ 7603 287
+ 51 7766
= 7850 7851
+ 7644 8
+ 7644 1
+ 5 7854
= 7853 7855
all 7856
spec 34 7585 1448
spec 7857 51 7858
spec 7852 420 7859
+ 420 51
+ 7585 7861
+ 568 51
+ 7603 7863
= 7864 7766
+ 1 568
= 1011 7866
spec 15 420 1448
spec 7867 51 7868
refl 7862
law 7870
subst 7865 7861 7848 7869 7871
+ 7715 1
+ 7603 1011
= 7873 7874
+ 7644 5
+ 7876 1
= 7877 7853
all 7878
spec 23 7585 1448
spec 7879 420 7880
spec 7875 51 7881
subst 7847 7862 7849 7872 7882
subst 7847 7849 7712 7860 7883
s 7711
= 1 7846
+ 7711 0
s 7887
+ 7715 0
s 7889
= 7890 193
add0 7711
law 7892
refl 7888
law 7894
subst 7891 7887 7711 7893 7895
addS 7711 0
law 7897
subst 7847 7888 7885 7896 7898
refl 7845
law 7900
subst 7886 7845 7885 7899 7901
= 5802 193
= 5801 1
+ 51 127
* 7905 420
* 7848 568
= 7907 1
+ 420 7585
spec 7867 7585 7868
+ 7242 7585
* 51 568
+ 7912 7603
+ 1 7603
= 7913 7914
spec 56 420 1448
refl 7911
law 7917
subst 7915 7242 420 7916 7918
* 7848 1
* 420 1
+ 55 7921
= 7920 7922
+ 51 5
* 7924 1
+ 55 59
= 7925 7926
all 7927
spec 80 51 1448
spec 7928 127 7929
spec 7923 420 7930
subst 7908 7911 7909 7919 7931
subst 7908 7909 7711 7910 7932
* 1 568
= 5801 7934
= 619 1
+ 127 51
= 5185 2787
spec 15 127 1448
spec 7938 51 7939
= 1 7861
= 7861 1
+ 127 0
s 7943
+ 420 0
s 7945
= 7946 193
add0 127
law 7948
refl 7944
law 7950
subst 7947 7943 127 7949 7951
addS 127 0
law 7953
subst 7942 7944 617 7952 7954
refl 7937
law 7956
subst 7941 7937 617 7955 7957
subst 7936 7937 7905 7940 7958
refl 5770
law 7960
subst 7935 617 7905 7959 7961
subst 7904 7906 7711 7933 7962
refl 5771
law 7964
subst 7903 5770 7711 7963 7965
subst 7844 7885 7845 7902 7966
subst 7844 7845 7712 7884 7967
refl 7841
law 7969
subst 7843 5771 7712 7968 7970
= 7567 5807
spec 7086 1 7087
refl 7563
law 7974
subst 7972 8 13 7973 7975
subst 7710 7841 7713 7971 7976
subst 7710 7713 7601 7840 7977
refl 7564
law 7979
subst 7709 7563 7601 7978 7980
subst 7596 7602 7594 7708 7981
subst 7595 7564 7594 7982 7980
+ 7591 7720
+ 7607 127
+ 7606 7985
+ 17 7986
+ 7987 7723
= 7988 1
+ 2576 7590
+ 7586 7990
+ 1 7991
+ 5 7992
+ 7605 7986
+ 7604 7994
+ 5 7995
+ 17 7996
= 7997 1
+ 5 7991
+ 1 7999
+ 17 7995
+ 5 8001
= 8002 8
= 8001 1
+ 5 7990
+ 7586 8005
+ 17 7994
+ 7604 8007
= 8008 7625
+ 17 7632
+ 7605 25
= 8010 8011
+ 5 113
= 7660 8013
all 8014
spec 34 5 1448
spec 8015 2576 8016
spec 8012 7590 8017
refl 8006
law 8019
subst 8009 8005 7592 8018 8020
+ 17 7625
+ 7604 25
= 8022 8023
spec 8015 7586 8016
spec 8024 7990 8025
subst 8004 8006 7593 8021 8026
refl 8000
law 8028
subst 8003 7999 7593 8027 8029
spec 8015 1 8016
spec 32 7991 8031
subst 7998 8000 7594 8030 8032
+ 7590 7720
+ 5 8034
+ 7986 7723
+ 17 8036
= 8037 25
= 8036 1
+ 2576 7589
+ 7586 8040
+ 1 8041
+ 7587 8042
+ 7605 7985
+ 7604 8044
+ 5 8045
+ 7606 8046
= 8047 1
+ 7587 8041
+ 1 8049
+ 7606 8045
+ 5 8051
= 8052 8
= 8051 1
+ 7587 8040
+ 7586 8055
+ 7606 8044
+ 7604 8057
= 8058 7625
+ 7606 7632
+ 7606 1
+ 7605 8061
= 8060 8062
+ 7645 1
+ 5 8064
= 7648 8065
all 8066
spec 34 7587 1448
spec 8067 2576 8068
spec 8063 7589 8069
refl 8056
law 8071
subst 8059 8055 7990 8070 8072
+ 7606 7625
+ 7604 8061
= 8074 8075
spec 8067 7586 8068
spec 8076 8040 8077
subst 8054 8056 7991 8073 8078
refl 8050
law 8080
subst 8053 8049 7991 8079 8081
+ 7606 8
+ 5 8061
= 8083 8084
spec 8067 1 8068
spec 8085 8041 8086
subst 8048 8050 7992 8082 8087
+ 7589 7720
+ 7587 8089
+ 7985 7723
+ 7606 8091
= 8092 8061
= 8091 1
+ 2576 112
+ 7586 8095
+ 1 8096
+ 7588 8097
+ 7605 127
+ 7604 8099
+ 5 8100
+ 7607 8101
= 8102 1
+ 7588 8096
+ 1 8104
+ 7607 8100
+ 5 8106
= 8107 8
= 8106 1
+ 7588 8095
+ 7586 8110
+ 7607 8099
+ 7604 8112
= 8113 7625
+ 7607 7632
+ 7605 7641
= 8115 8116
* 112 575
+ 8118 8
+ 8118 1
+ 5 8120
= 8119 8121
all 8122
spec 34 7588 1448
spec 8123 2576 8124
spec 8117 112 8125
refl 8111
law 8127
subst 8114 8110 8040 8126 8128
+ 7607 7625
+ 7604 7641
= 8130 8131
spec 8123 7586 8124
spec 8132 8095 8133
subst 8109 8111 8041 8129 8134
refl 8105
law 8136
subst 8108 8104 8041 8135 8137
+ 7607 8
+ 5 7641
= 8139 8140
spec 8123 1 8124
spec 8141 8096 8142
subst 8103 8105 8042 8138 8143
+ 112 7720
+ 7588 8145
+ 127 7723
+ 7607 8147
= 8148 7641
= 8147 1
+ 112 7719
+ 1 8151
+ 127 7722
+ 5 8153
= 8154 8
= 8153 1
+ 112 2576
+ 7586 8157
+ 127 7605
+ 7604 8159
= 8160 7625
= 128 2782
spec 15 112 1448
spec 8162 2576 8163
refl 8158
law 8165
subst 8161 8157 8095 8164 8166
+ 127 7625
+ 7604 128
= 8168 8169
+ 420 8
+ 5 5185
= 8171 8172
all 8173
spec 34 112 1448
spec 8174 7586 8175
spec 8170 2576 8176
subst 8156 8158 8096 8167 8177
refl 8152
law 8179
subst 8155 8151 8096 8178 8180
+ 127 8
+ 5 128
= 8182 8183
spec 8174 1 8175
spec 8184 7719 8185
subst 8150 8152 8097 8181 8186
refl 8146
law 8188
subst 8149 8145 8097 8187 8189
+ 7985 1
+ 7607 128
= 8191 8192
+ 8118 5
+ 8194 1
= 8195 8119
all 8196
spec 23 7588 1448
spec 8197 112 8198
spec 8193 7720 8199
subst 8094 8146 8098 8190 8200
subst 8094 8098 8042 8144 8201
refl 8090
law 8203
subst 8093 8089 8042 8202 8204
+ 7986 1
+ 7606 8191
= 8206 8207
spec 7650 7589 7651
spec 8208 7720 8209
subst 8039 8090 8043 8205 8210
subst 8039 8043 7992 8088 8211
refl 8035
law 8213
subst 8038 8034 7992 8212 8214
+ 7987 1
+ 17 8206
= 8216 8217
spec 7662 7590 7663
spec 8218 7720 8219
subst 7989 8035 7993 8215 8220
subst 7989 7993 7594 8033 8221
+ 7591 6359
+ 7987 7577
= 8224 8216
= 7577 1
* 7712 1
* 7716 5
= 8228 1
* 7711 1
+ 55 8230
* 7715 5
+ 218 8232
= 8233 1
+ 1 8230
+ 5 8232
= 8236 8
= 8232 1
* 7585 1
+ 8239 7921
* 7603 5
* 568 5
+ 8241 8242
= 8243 1
+ 7586 7921
+ 7604 8242
= 8246 7625
* 568 1
= 8248 7934
spec 66 420 1448
spec 8249 1 8250
refl 8245
law 8252
subst 8247 7921 2576 8251 8253
+ 1 8242
= 8243 8255
= 8241 1
* 127 2576
* 420 7605
= 8259 1
* 1 127
* 8261 420
* 7588 1
* 5 7921
= 8263 8264
spec 86 1 1448
spec 85 127 8266
spec 8265 420 8267
* 127 1
* 8269 420
* 420 5
* 8271 568
= 8272 7934
= 7921 2576
spec 66 127 1448
spec 8274 1 8275
refl 8270
law 8277
subst 8273 8269 8261 8276 8278
= 1 8272
* 8271 1
* 420 59
= 8281 8282
* 8242 1
* 568 59
= 8284 8285
all 8286
spec 86 127 1448
spec 8287 1 8288
spec 8283 420 8289
subst 8280 8270 8258 8290 8278
subst 8260 8270 8262 8279 8291
subst 8260 8262 7586 8268 8292
* 127 7921
* 420 8242
= 8295 7921
refl 8294
law 8297
subst 8296 7921 2576 8251 8298
* 7603 1
* 420 8248
= 8300 8301
spec 8287 420 8288
spec 8302 1 8303
subst 8257 8294 8258 8299 8304
subst 8257 8258 7586 8293 8305
refl 8240
law 8307
subst 8256 8239 7586 8306 8308
subst 8244 8245 7719 8254 8309
* 7715 1
+ 8300 8248
= 8311 8312
* 7876 1
* 7644 1
+ 8315 59
= 8314 8316
all 8317
spec 80 7585 1448
spec 8318 420 8319
spec 8313 1 8320
subst 8238 8240 7719 8310 8321
refl 8235
law 8323
subst 8237 8230 7719 8322 8324
+ 1 8232
= 8233 8326
spec 56 1 1448
refl 8231
law 8329
subst 8327 55 1 8328 8330
subst 8234 8235 7720 8325 8331
* 7716 1
+ 55 8311
= 8333 8334
spec 7928 7711 7929
spec 8335 1 8336
subst 8229 8231 7720 8332 8337
= 7577 64
subst 8339 5771 7712 7968 7580
subst 8226 8227 7720 8338 8340
refl 8223
law 8342
subst 8225 6359 7720 8341 8343
+ 1 7577
= 7583 8345
= 7574 1
= 7574 2782
= 7573 1
= 7573 70
refl 7570
law 8351
subst 8350 5771 7712 7968 8352
subst 8349 7746 7598 7792 8353
refl 7571
law 8355
subst 8348 7570 7598 8354 8356
subst 8347 7628 7591 7666 8357
+ 7571 6359
refl 8359
law 8360
subst 8346 7571 7591 8358 8361
subst 7584 8223 7984 8344 8362
subst 7584 7984 7594 8222 8363
subst 7584 7594 7564 7983 8364
subst 7576 6359 17 7582 8365
subst 7569 7571 568 7572 8366
mp 7565 7566 8367
intro 8368
mp 7562 1448 8369
intro 8370
gen 8371
mp 7556 1448 8372
intro 8373
dne 8374
mp 7553 1448 8375
intro 8376
gen 8377
mp 521 7548 8378
intro 8379
dne 8380
mp 535 7542 8381
intro 8382
intro 8383
intro 8384
gen 8385
gen 8386
gen 8387
gen 8388
gen 8389
mp 545 7535 8390
intro 8391
+ 2456 17
* 722 8393
+ 112 8394
= 8395 1
* 5 112
* 1 8397
* 17 112
* 1 8399
* 112 112
* 17 8401
* 1 8402
+ 17 8399
+ 5 8404
+ 8403 8405
+ 8400 8406
+ 8398 8407
+ 64 8408
* 5 8393
+ 8410 112
* 8411 617
+ 8412 17
= 1 8413
= 8413 1
+ 8403 8404
+ 8400 8416
+ 8398 8417
+ 64 8418
+ 8419 5
* 5 17
* 17 127
* 5 8422
* 112 127
* 5 8424
* 127 127
* 112 8426
* 5 8427
+ 112 8424
+ 8428 8429
+ 8425 8430
+ 8423 8431
+ 8421 8432
+ 8433 17
= 8434 1
+ 8418 5
+ 64 8436
+ 8432 17
+ 8421 8438
+ 8421 1
= 8439 8440
= 8438 1
+ 8417 5
+ 8398 8443
+ 8431 17
+ 8423 8445
+ 8423 1
= 8446 8447
= 8445 1
+ 8416 5
+ 8400 8450
+ 8430 17
+ 8425 8452
+ 8425 1
= 8453 8454
= 8452 1
+ 8404 5
+ 8403 8457
+ 8429 17
+ 8428 8459
+ 8428 1
= 8460 8461
= 8459 1
+ 5 8399
+ 17 8464
+ 112 25
+ 17 113
= 8466 8467
all 8184
spec 34 17 1448
spec 8469 5 8470
spec 8468 8399 8471
+ 8399 5
+ 17 8473
+ 8424 17
+ 112 8475
= 8476 113
+ 8424 1
+ 1 8424
= 8478 8479
spec 15 8399 1448
spec 8480 5 8481
refl 8474
law 8483
subst 8477 8473 8464 8482 8484
+ 8429 1
+ 112 8478
= 8486 8487
+ 5268 1
= 8489 8182
all 8490
spec 23 17 1448
spec 8491 8399 8492
spec 8488 5 8493
subst 8463 8474 8465 8485 8494
subst 8463 8465 8405 8472 8495
refl 8458
law 8497
subst 8462 8457 8405 8496 8498
+ 8430 1
+ 8428 8486
= 8500 8501
* 420 420
* 127 8503
* 17 8504
+ 8505 5
+ 8506 1
+ 8505 8
= 8507 8508
all 8509
spec 23 8403 1448
spec 8510 8404 8511
spec 8502 5 8512
subst 8456 8458 8406 8499 8513
refl 8451
law 8515
subst 8455 8450 8406 8514 8516
+ 8431 1
+ 8425 8500
= 8518 8519
* 17 7585
+ 8521 5
+ 8522 1
+ 8521 8
= 8523 8524
all 8525
spec 23 8400 1448
spec 8526 8416 8527
spec 8520 5 8528
subst 8449 8451 8407 8517 8529
refl 8444
law 8531
subst 8448 8443 8407 8530 8532
+ 8432 1
+ 8423 8518
= 8534 8535
* 112 420
* 17 8537
+ 8538 5
+ 8539 1
+ 8538 8
= 8540 8541
all 8542
spec 23 8398 1448
spec 8543 8417 8544
spec 8536 5 8545
subst 8442 8444 8408 8533 8546
refl 8437
law 8548
subst 8441 8436 8408 8547 8549
+ 8433 1
+ 8421 8534
= 8551 8552
+ 8473 1
+ 8399 8
= 8554 8555
all 8556
spec 23 64 1448
spec 8557 8418 8558
spec 8553 5 8559
subst 8435 8437 8409 8550 8560
= 8413 42
= 8412 1
+ 8400 17
+ 64 8564
+ 51 112
* 8565 8566
+ 8425 112
+ 8421 8568
* 8569 7905
= 8570 1
+ 64 8398
+ 8572 8417
+ 8421 8423
+ 8574 1
+ 8421 8447
= 8575 8576
spec 8557 8398 8558
spec 8577 8417 8578
* 64 8566
* 8564 8566
+ 8580 8581
* 8421 7905
* 8568 7905
+ 8583 8584
= 8585 1
+ 8572 8581
+ 8574 8584
= 8588 8575
= 8584 1
+ 8400 8403
+ 8591 8404
+ 8425 8428
+ 8593 1
+ 8425 8461
= 8594 8595
spec 8526 8403 8527
spec 8596 8404 8597
* 8400 8566
* 17 8566
+ 8599 8600
* 8425 7905
* 112 7905
+ 8602 8603
= 8604 1
+ 8591 8600
+ 8593 8603
= 8607 8594
= 8603 1
+ 7759 8399
* 112 51
+ 8611 8424
= 8612 8479
spec 53 17 1448
refl 8610
law 8615
subst 8613 7759 17 8614 8616
* 112 287
+ 8611 309
= 8618 8619
* 127 8
* 127 5
+ 8622 8269
= 8621 8623
all 8624
spec 74 17 1448
spec 8625 51 8626
spec 8620 112 8627
subst 8609 8610 8404 8617 8628
refl 8606
law 8630
subst 8608 8600 8404 8629 8631
+ 1 8603
= 8604 8633
= 8602 1
* 8400 51
* 8400 112
+ 8636 8637
* 8425 51
* 8425 127
+ 8639 8640
= 8641 1
+ 8400 8637
+ 8425 8640
= 8644 8454
= 8640 1
* 8399 112
* 1 8647
* 8424 127
* 5 8649
= 8650 59
* 8424 1
* 112 8269
= 8652 8653
* 8622 1
* 127 59
= 8655 8656
all 8657
spec 86 17 1448
spec 8658 112 8659
spec 8654 112 8660
refl 8648
law 8662
subst 8651 8647 8402 8661 8663
* 8425 1
* 5 8652
= 8665 8666
spec 85 8399 8266
spec 8667 112 8668
subst 8646 8648 8403 8664 8669
refl 8643
law 8671
subst 8645 8637 8403 8670 8672
+ 1 8640
= 8641 8674
spec 53 8400 1448
refl 8638
law 8677
subst 8675 8636 8400 8676 8678
subst 8642 8643 8591 8673 8679
* 8425 287
+ 8639 8665
= 8681 8682
* 8521 8
* 8521 5
* 8521 1
+ 8685 8686
= 8684 8687
all 8688
spec 74 8400 1448
spec 8689 51 8690
spec 8683 112 8691
subst 8635 8638 8591 8680 8692
refl 8601
law 8694
subst 8634 8599 8591 8693 8695
subst 8605 8606 8592 8632 8696
* 8568 1
+ 8665 309
= 8698 8699
* 8522 1
+ 8686 59
= 8701 8702
all 8703
spec 80 8400 1448
spec 8704 17 8705
spec 8700 8566 8706
subst 8590 8601 8592 8697 8707
subst 8590 8592 8417 8598 8708
refl 8587
law 8710
subst 8589 8581 8417 8709 8711
+ 1 8584
= 8585 8713
= 8583 1
* 64 51
* 64 112
+ 8716 8717
* 8421 51
* 8421 127
+ 8719 8720
= 8721 1
+ 64 8717
+ 8421 8720
= 8724 8440
* 8421 1
* 5 70
= 8726 8727
spec 85 5 8266
spec 8728 112 8729
refl 8723
law 8731
subst 8725 8717 8398 8730 8732
+ 1 8720
= 8721 8734
spec 53 64 1448
refl 8718
law 8737
subst 8735 8716 64 8736 8738
subst 8722 8723 8572 8733 8739
* 8421 287
+ 8719 8726
= 8741 8742
* 8399 8
* 8399 5
* 8399 1
+ 8745 8746
= 8744 8747
all 8748
spec 74 64 1448
spec 8749 51 8750
spec 8743 112 8751
subst 8715 8718 8572 8740 8752
refl 8582
law 8754
subst 8714 8580 8572 8753 8755
subst 8586 8587 8573 8712 8756
* 8569 1
+ 8726 8698
= 8758 8759
* 8473 1
+ 8746 59
= 8761 8762
all 8763
spec 80 64 1448
spec 8764 8564 8765
spec 8760 8566 8766
subst 8571 8582 8573 8757 8767
subst 8571 8573 8419 8579 8768
* 8565 354
* 8569 617
= 8771 8758
= 617 1
+ 112 51
spec 8162 51 8163
= 1 7937
= 7937 1
+ 112 0
s 8778
= 7944 193
add0 112
law 8781
refl 8779
law 8783
subst 8780 8778 112 8782 8784
addS 112 0
law 8786
subst 8777 8779 354 8785 8787
refl 8774
law 8789
subst 8776 8774 354 8788 8790
subst 8773 8774 8566 8775 8791
refl 8770
law 8793
subst 8772 354 8566 8792 8794
* 1 617
= 8412 8796
= 8411 1
+ 64 8400
+ 8799 17
+ 8421 8425
+ 8801 1
+ 8421 8454
= 8802 8803
spec 8557 8400 8558
spec 8804 17 8805
= 8411 5464
= 8410 1
* 1 8464
* 5 25
+ 8421 59
= 8810 8811
spec 73 5 7810
spec 8812 8399 8813
= 8410 59
= 8393 1
= 8393 42
= 8269 8261
spec 66 112 1448
spec 8818 17 8819
refl 501
law 8821
subst 8817 404 8399 8820 8822
subst 8816 8473 8464 8482 8823
refl 504
law 8825
subst 8815 501 8464 8824 8826
subst 8808 8809 8799 8814 8827
refl 505
law 8829
subst 8807 504 8799 8828 8830
subst 8798 8800 8565 8806 8831
refl 506
law 8833
subst 8797 505 8565 8832 8834
subst 8563 8770 8567 8795 8835
subst 8563 8567 8419 8769 8836
refl 507
law 8838
subst 8562 506 8419 8837 8839
subst 8415 8420 8409 8561 8840
subst 8414 507 8409 8841 8839
+ 8403 8464
+ 8400 8843
+ 8398 8844
+ 64 8845
+ 17 8846
+ 17 8424
+ 8428 8848
+ 8425 8849
+ 8423 8850
+ 8421 8851
+ 112 8852
= 8853 1
+ 17 8845
+ 64 8855
+ 112 8851
+ 8421 8857
= 8858 8440
= 8857 1
+ 17 8844
+ 8398 8861
+ 112 8850
+ 8423 8863
= 8864 8447
= 8863 1
+ 17 8843
+ 8400 8867
+ 112 8849
+ 8425 8869
= 8870 8454
= 8869 1
+ 8403 8465
+ 112 8848
+ 8428 8874
= 8875 8461
refl 8873
law 8877
subst 8876 8465 8405 8472 8878
+ 112 8461
+ 8428 113
= 8880 8881
spec 8469 8403 8470
spec 8882 8464 8883
subst 8872 8873 8406 8879 8884
refl 8868
law 8886
subst 8871 8867 8406 8885 8887
+ 112 8454
+ 8425 113
= 8889 8890
spec 8469 8400 8470
spec 8891 8843 8892
subst 8866 8868 8407 8888 8893
refl 8862
law 8895
subst 8865 8861 8407 8894 8896
+ 112 8447
+ 8423 113
= 8898 8899
spec 8469 8398 8470
spec 8900 8844 8901
subst 8860 8862 8408 8897 8902
refl 8856
law 8904
subst 8859 8855 8408 8903 8905
+ 112 8440
+ 8421 113
= 8907 8908
spec 8469 64 8470
spec 8909 8845 8910
subst 8854 8856 8409 8906 8911
= 8395 113
= 8394 1
* 1 112
+ 1 8915
+ 51 8916
* 8917 8464
* 5 127
+ 5 8919
+ 51 8920
* 8921 8848
= 8922 1
+ 8398 8591
+ 64 8924
+ 8464 8925
+ 8423 8593
+ 8421 8927
+ 8848 8928
= 8929 1
+ 8403 8399
+ 8400 8931
+ 8398 8932
+ 64 8933
+ 5 8934
+ 8428 8424
+ 8425 8936
+ 8423 8937
+ 8421 8938
+ 17 8939
= 8940 1
+ 5 8933
+ 64 8942
+ 17 8938
+ 8421 8944
= 8945 8440
= 8944 1
+ 5 8932
+ 8398 8948
+ 17 8937
+ 8423 8950
= 8951 8447
= 8950 1
+ 5 8931
+ 8400 8954
+ 17 8936
+ 8425 8956
= 8957 8454
+ 17 8461
+ 8428 25
= 8959 8960
spec 8015 8403 8016
spec 8961 8399 8962
refl 8955
law 8964
subst 8958 8954 8843 8963 8965
+ 17 8454
+ 8425 25
= 8967 8968
spec 8015 8400 8016
spec 8969 8931 8970
subst 8953 8955 8844 8966 8971
refl 8949
law 8973
subst 8952 8948 8844 8972 8974
+ 17 8447
+ 8423 25
= 8976 8977
spec 8015 8398 8016
spec 8978 8932 8979
subst 8947 8949 8845 8975 8980
refl 8943
law 8982
subst 8946 8942 8845 8981 8983
+ 17 8440
+ 8421 25
= 8985 8986
spec 8015 64 8016
spec 8987 8933 8988
subst 8941 8943 8846 8984 8989
+ 8399 8925
+ 5 8991
+ 8424 8928
+ 17 8993
= 8994 25
= 8993 1
+ 8399 8924
+ 64 8997
+ 8424 8927
+ 8421 8999
= 9000 8440
= 8999 1
+ 8399 8591
+ 8398 9003
+ 8424 8593
+ 8423 9005
= 9006 8447
= 9005 1
+ 8399 8403
+ 8400 9009
+ 8424 8428
+ 8425 9011
= 9012 8454
spec 8480 8403 8481
refl 9010
law 9015
subst 9013 9009 8931 9014 9016
+ 8424 8454
+ 8425 8478
= 9018 9019
+ 7585 8
+ 7585 1
+ 5 9022
= 9021 9023
all 9024
spec 34 8399 1448
spec 9025 8400 9026
spec 9020 8403 9027
subst 9008 9010 8932 9017 9028
refl 9004
law 9030
subst 9007 9003 8932 9029 9031
+ 8424 8447
+ 8423 8478
= 9033 9034
spec 9025 8398 9026
spec 9035 8591 9036
subst 9002 9004 8933 9032 9037
refl 8998
law 9039
subst 9001 8997 8933 9038 9040
+ 8424 8440
+ 8421 8478
= 9042 9043
spec 9025 64 9026
spec 9044 8924 9045
subst 8996 8998 8934 9041 9046
refl 8992
law 9048
subst 8995 8991 8934 9047 9049
+ 8848 1
+ 17 8478
= 9051 9052
spec 7662 8399 7663
spec 9053 8925 9054
subst 8930 8992 8935 9050 9055
subst 8930 8935 8846 8990 9056
* 51 8464
* 8916 8464
+ 9058 9059
* 51 8848
* 8920 8848
+ 9061 9062
= 9063 1
+ 8464 9059
+ 8848 9062
= 9066 9051
= 9062 1
+ 8398 8403
+ 8799 9069
+ 8423 8428
+ 8801 9071
= 9072 1
+ 8400 9069
+ 64 9074
+ 8425 9071
+ 8421 9076
= 9077 8440
+ 8425 8447
+ 8423 8454
= 9079 9080
+ 8521 1
+ 5 9082
= 8524 9083
all 9084
spec 34 8400 1448
spec 9085 8398 9086
spec 9081 8403 9087
refl 9075
law 9089
subst 9078 9074 8924 9088 9090
spec 8804 9069 8805
subst 9073 9075 8925 9091 9092
* 8915 8464
+ 8809 9094
* 5 8848
* 8919 8848
+ 9096 9097
= 9098 1
+ 8799 9094
+ 8801 9097
= 9101 8802
= 9097 1
* 8915 5
* 8915 8399
+ 9104 9105
* 8919 17
* 8919 8424
+ 9107 9108
= 9109 1
+ 8398 9105
+ 8423 9108
= 9112 8447
= 9108 1
* 112 8399
* 1 9115
* 127 8424
* 5 9117
= 9118 59
= 9117 1
* 404 112
* 2456 127
= 9122 8261
refl 9121
law 9124
subst 9123 404 8399 8820 9125
= 1 9122
* 2456 1
* 127 309
= 9128 9129
all 8283
spec 86 112 1448
spec 9131 17 9132
spec 9130 112 9133
subst 9127 9121 9115 9134 9125
subst 9120 9121 8647 9126 9135
subst 9120 8647 8402 8661 9136
refl 9116
law 9138
subst 9119 9115 8402 9137 9139
* 8919 1
* 5 8269
= 9141 9142
spec 85 112 8266
spec 9143 8399 9144
subst 9114 9116 8403 9140 9145
refl 9111
law 9147
subst 9113 9105 8403 9146 9148
+ 1 9108
= 9109 9150
= 9107 1
* 1 148
* 5 146
= 9154 59
spec 8818 5 8819
refl 9153
law 9157
subst 9155 148 8397 9156 9158
spec 9143 5 9144
subst 9152 9153 8398 9159 9160
refl 9106
law 9162
subst 9151 9104 8398 9161 9163
subst 9110 9111 9069 9149 9164
* 8919 25
+ 9107 9141
= 9166 9167
* 17 420
* 9169 8
* 9169 5
* 9169 1
+ 9171 9172
= 9170 9173
all 9174
spec 74 8915 1448
spec 9175 5 9176
spec 9168 8399 9177
subst 9103 9106 9069 9165 9178
refl 9100
law 9180
subst 9102 9094 9069 9179 9181
+ 1 9097
= 9098 9183
refl 9095
law 9185
subst 9184 8809 8799 8814 9186
subst 9099 9100 9070 9182 9187
* 8920 1
+ 59 9141
= 9189 9190
spec 79 8915 7836
spec 9191 8464 9192
subst 9068 9095 9070 9188 9193
subst 9068 9070 8925 9093 9194
refl 9065
law 9196
subst 9067 9059 8925 9195 9197
+ 1 9062
= 9063 9199
= 9061 1
* 51 8399
+ 218 9202
* 51 8424
+ 3442 9204
= 9205 1
+ 5 9202
+ 17 9204
= 9208 25
spec 56 8399 1448
refl 9207
law 9211
subst 9209 9202 8399 9210 9212
+ 1 9204
= 9205 9214
spec 56 5 1448
refl 9203
law 9217
subst 9215 218 5 9216 9218
subst 9206 9207 8464 9213 9219
* 51 25
+ 3442 55
= 9221 9222
* 51 8
+ 218 55
= 9224 9225
all 9226
spec 74 51 1448
spec 9227 5 9228
spec 9223 8399 9229
subst 9201 9203 8464 9220 9230
refl 9060
law 9232
subst 9200 9058 8464 9231 9233
subst 9064 9065 8926 9198 9234
* 8921 1
+ 55 9189
= 9236 9237
spec 7928 8916 7929
spec 9238 8464 9239
subst 8923 9060 8926 9235 9240
subst 8923 8926 8846 9057 9241
* 8917 501
* 8921 8393
= 9244 9236
refl 9243
law 9246
subst 9245 501 8464 8824 9247
* 1 8393
= 8394 9249
= 722 1
+ 8916 51
+ 8920 51
= 9253 1
+ 51 8915
+ 1 9255
+ 5 287
+ 51 8
= 9257 9258
spec 34 1 1448
spec 33 51 9260
spec 9259 8915 9261
+ 8915 51
+ 1 9263
+ 8919 51
+ 5 9265
= 9266 8
+ 8919 1
+ 1 8919
= 9268 9269
spec 15 8915 1448
spec 9270 51 9271
refl 9264
law 9273
subst 9267 9263 9255 9272 9274
+ 8920 1
+ 5 9268
= 9276 9277
spec 22 8915 7705
spec 9278 51 9279
subst 9254 9264 9256 9275 9280
subst 9254 9256 8917 9262 9281
s 8916
= 1 9253
+ 8916 0
s 9285
+ 8920 0
s 9287
= 9288 193
add0 8916
law 9290
refl 9286
law 9292
subst 9289 9285 8916 9291 9293
addS 8916 0
law 9295
subst 9254 9286 9283 9294 9296
refl 9252
law 9298
subst 9284 9252 9283 9297 9299
= 722 193
= 624 1
* 8566 1
* 7905 5
= 9304 1
+ 55 309
+ 218 8622
= 9307 1
+ 1 309
+ 5 8622
= 9310 8
spec 8818 1 8819
refl 9309
law 9313
subst 9311 309 8915 9312 9314
+ 1 8622
= 9307 9316
refl 9306
law 9318
subst 9317 55 1 8328 9319
subst 9308 9309 8916 9315 9320
* 7905 1
+ 55 8269
= 9322 9323
spec 7928 112 7929
spec 9324 1 9325
subst 9305 9306 8916 9321 9326
= 624 64
refl 359
law 9329
subst 9328 354 8566 8792 9330
subst 9302 9303 8916 9327 9331
refl 500
law 9333
subst 9301 359 8916 9332 9334
subst 9251 9283 9252 9300 9335
subst 9251 9252 8917 9282 9336
refl 502
law 9338
subst 9250 500 8917 9337 9339
subst 8914 9243 8918 9248 9340
subst 8914 8918 8846 9242 9341
refl 503
law 9343
subst 8913 502 8846 9342 9344
subst 8396 8847 8409 8912 9345
subst 8396 8409 507 8842 9346
gen 9347
gen 9348
gen 9349
gen 9350
mp 512 8392 9351
intro 9352
imp 479 7117
all 9354
imp 9355 89
all 9356
imp 9357 89
imp 204 9358
all 9359
spec 9359 1 1448
spec 92 1 1448
mp 92 9361 9362
intro 9363
imp 358 7117
all 9365
imp 9366 89
all 9367
imp 9368 89
imp 435 9369
imp 9359 9370
all 9371
= 7 0
imp 9373 89
all 9374
imp 9375 89
imp 9376 490
all 9377
imp 9378 89
all 9379
imp 9380 89
imp 97 9381
ind 9359
* 6 112
s 9384
* 9385 1
* 238 0
s 9387
= 9386 9388
imp 9389 89
all 9390
imp 9391 89
imp 9376 9392
all 9393
spec 9379 0 1448
spec 181 1 1448
imp 97 186
imp 236 9397
imp 108 3554
imp 1248 9399
all 9400
spec 125 193 1448
spec 9401 0 9402
spec 9398 1 9403
mp 9376 9404 1448
spec 97 1 1448
mp 97 9405 9406
mp 180 9396 9407
intro 9408
dne 9409
intro 9410
gen 9411
mp 9394 9395 9412
intro 9413
intro 9414
mp 9382 9383 9415
spec 6318 5 6319
mp 102 9417 6321
mp 435 9418 1448
mp 204 1448 9419
= 7 617
imp 9421 89
all 9422
imp 9423 89
* 5802 17
s 9425
= 7127 9426
imp 9427 89
all 9428
imp 9429 89
imp 9424 9430
all 9431
imp 9432 89
all 9433
imp 9434 89
* 440 5
= 9436 7330
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
all 9441
= 113 112
imp 9443 89
all 9444
imp 9445 89
* 570 5
= 9447 7341
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
all 9452
imp 9453 89
imp 7108 9454
imp 7278 9455
imp 5800 9456
imp 1503 9457
imp 5348 5850
imp 300 9459
all 9460
* 741 5
s 7366
= 9462 9463
imp 9464 89
all 9465
imp 9466 89
imp 9467 89
all 9468
imp 9469 89
imp 435 9470
imp 1382 9471
imp 9461 9472
imp 5846 9473
all 9474
= 287 575
imp 9476 89
all 9477
imp 9478 89
= 59 746
imp 9480 89
all 9481
imp 9482 89
imp 419 9483
imp 300 9484
all 9485
* 774 5
* 5042 1
s 9488
= 9487 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
all 9494
imp 9495 89
imp 435 9496
imp 431 9497
imp 9486 9498
imp 9479 9499
all 9500
all 9501
spec 456 112 1448
spec 9502 17 9503
spec 9475 17 9504
spec 9458 5 9505
mp 415 9506 1448
mp 427 9507 1448
spec 92 17 1448
mp 9446 9508 9509
mp 796 9510 1448
= 7 619
imp 9512 89
all 9513
imp 9514 89
* 7471 17
s 9516
= 7503 9517
imp 9518 89
all 9519
imp 9520 89
imp 9515 9521
all 9522
imp 9523 89
all 9524
imp 9525 89
= 7 829
imp 9527 89
all 9528
imp 9529 89
* 6071 1
* 6102 17
s 9532
= 9531 9533
imp 9534 89
all 9535
imp 9536 89
imp 9530 9537
all 9538
imp 9539 89
all 9540
imp 9541 89
* 127 9517
+ 9543 17
* 7471 9544
s 9545
= 7503 9546
imp 9547 89
all 9548
imp 9549 89
imp 9515 9550
all 9551
* 17 7330
+ 9553 1
spec 9540 9554 1448
* 774 1
= 9556 5
imp 9557 89
all 9558
imp 9559 89
s 7577
* 7176 9561
* 112 9561
+ 9563 5
* 5802 9564
s 9565
= 1 9546
* 7471 1
s 9568
* 127 9569
+ 9570 1
* 7471 9571
s 9572
* 7473 9569
= 9573 9574
* 6102 1
s 9576
* 5 9577
+ 9578 1
* 6102 9579
s 9580
* 6102 5
s 9582
* 9583 9577
= 9581 9584
all 9585
spec 467 5802 1448
spec 9586 112 9587
spec 9575 5 9588
refl 9566
law 9590
subst 9567 9566 9562 9589 9591
= 1 127
imp 9593 89
* 7473 9517
= 7503 9595
imp 9596 89
all 9597
imp 9598 89
* 6102 420
s 9600
= 9556 9601
imp 9602 89
all 9603
imp 9604 89
* 9601 5
= 9556 9606
imp 9607 89
all 9608
imp 9609 89
imp 9605 9610
= 7423 17
imp 9612 89
all 9613
imp 9614 89
= 7423 69
imp 9616 89
all 9617
imp 9618 89
imp 9615 9619
all 9620
* 193 568
s 9622
spec 320 9623 1448
spec 9621 7176 9624
spec 9611 9561 9625
= 7 420
imp 9627 89
all 9628
imp 9629 89
= 9531 9601
imp 9631 89
all 9632
imp 9633 89
imp 7500 9634
spec 9635 1 1448
spec 209 127 7060
spec 323 1 1448
spec 322 127 9638
mp 9515 9639 1448
mp 5193 9637 9640
mp 9594 9641 1448
mp 9630 9636 9642
mp 7507 9626 9643
mp 9599 1448 9644
intro 9645
* 6102 112
s 9647
* 9601 9648
= 9531 9649
imp 9650 89
all 9651
imp 9652 89
subst 3009 1 127 1448 3013
* 829 746
s 9655
* 9656 1
= 9657 5
imp 9658 89
all 9659
imp 9660 89
* 9561 7176
= 1 9595
* 7473 1
* 1 7473
= 9664 9665
spec 66 7176 1448
spec 9666 9561 9667
refl 9562
law 9669
subst 9663 9562 9662 9668 9670
* 5012 1
= 9672 9517
imp 9673 89
all 9674
imp 9675 89
= 9657 9648
imp 9677 89
all 9678
imp 9679 89
* 9648 5
= 9657 9681
imp 9682 89
all 9683
imp 9684 89
imp 9680 9685
* 1003 779
s 9687
* 9688 1
= 9689 17
imp 9690 89
all 9691
imp 9692 89
= 9689 69
imp 9694 89
all 9695
imp 9696 89
imp 9693 9697
all 9698
spec 320 4983 1448
spec 9699 9561 9700
spec 9686 7176 9701
* 4983 17
= 9703 9561
spec 9674 17 1448
mp 9704 9705 1448
intro 9706
mp 9676 9702 9707
subst 9661 9662 9562 9671 9708
subst 9653 127 1 9654 9709
mp 9599 1448 9710
intro 9711
mp 9594 9646 9712
intro 9713
dne 9714
subst 9560 9562 9566 9592 9715
intro 9716
gen 9717
mp 9552 9555 9718
intro 9719
mp 9542 1448 9720
intro 9721
gen 9722
mp 9439 1448 9723
intro 9724
dne 9725
mp 9526 1448 9726
intro 9727
gen 9728
mp 9442 9511 9729
intro 9730
dne 9731
mp 9435 1448 9732
intro 9733
gen 9734
mp 9357 9420 9735
intro 9736
dne 9737
intro 9738
intro 9739
gen 9740
mp 9372 9416 9741
mp 9360 9364 9742
intro 9743
intro 9744
gen 9745
gen 9746
mp 499 9353 9747
intro 9748
s 148
* 17 9750
+ 9751 5
* 112 9752
s 9753
= 9754 1
* 17 17
* 5 9756
* 1 9757
+ 1571 8421
+ 9758 9759
+ 51 9760
s 404
* 9762 9750
= 1 9763
= 9763 1
+ 51 8421
+ 51 1571
* 9766 9767
+ 51 8399
+ 51 8397
* 9769 9770
= 9771 1
+ 9758 8421
+ 9767 9773
* 5 8402
+ 9775 8399
+ 9770 9776
= 9777 1
+ 1571 9773
+ 51 9779
+ 8397 9776
+ 51 9781
= 9782 287
+ 9775 1
+ 8397 9784
+ 8397 1
+ 9775 9786
= 9785 9787
+ 8422 8
+ 8422 1
+ 5 9790
= 9789 9791
all 9792
spec 34 1571 1448
spec 9793 9758 9794
spec 9788 8421 9795
refl 9780
law 9797
subst 9783 9779 9760 9796 9798
+ 9770 1
+ 51 9786
= 9800 9801
+ 7924 1
= 9803 9258
all 9804
spec 23 51 1448
spec 9805 1571 9806
spec 9802 9773 9807
subst 9778 9780 9761 9799 9808
* 51 9767
* 8421 9767
+ 9810 9811
* 51 9770
* 8399 9770
+ 9813 9814
= 9815 1
+ 9767 9811
+ 9770 9814
= 9818 9800
= 9814 1
+ 8421 9758
+ 8399 1
+ 1 8399
= 9822 9823
spec 15 8421 1448
spec 9824 9758 9825
* 8421 1571
+ 8719 9827
* 8399 51
* 8399 8397
+ 9829 9830
= 9831 1
+ 8421 9827
+ 8399 9830
= 9834 9822
= 9830 1
* 1 9756
* 5 9837
* 5 8401
* 17 9839
= 9840 1
* 64 9756
spec 8728 9756 8729
* 59 9756
* 69 8401
* 1 8401
= 9845 9846
refl 9844
law 9848
subst 9847 59 64 1574 9849
= 1 9845
* 148 1
* 112 59
= 9852 9853
all 9854
spec 86 5 1448
spec 9855 1 9856
spec 84 9756 9857
subst 9851 9844 9838 9858 9849
subst 9841 9844 9842 9850 9859
subst 9841 9842 9758 9843 9860
* 17 1571
* 5 9862
* 112 8397
* 17 9864
= 9865 70
= 9864 1
* 1571 17
* 8397 1
* 5 309
= 9869 9870
spec 85 17 8266
spec 9871 17 9872
* 70 17
* 148 112
= 9875 8915
= 309 8915
spec 66 17 1448
spec 9877 1 9878
refl 9874
law 9880
subst 9876 70 1571 9879 9881
= 1 9875
spec 8658 1 8659
spec 9854 17 9884
subst 9883 9874 9862 9885 9881
subst 9867 9874 9868 9882 9886
subst 9867 9868 9837 9873 9887
refl 9863
law 9889
subst 9866 9862 9837 9888 9890
* 17 309
= 8746 9892
spec 9855 17 9856
spec 9893 1571 9894
subst 9836 9863 9838 9891 9895
subst 9836 9838 9758 9861 9896
refl 9833
law 9898
subst 9835 9827 9758 9897 9899
+ 1 9830
= 9831 9901
spec 53 8421 1448
refl 9828
law 9904
subst 9902 8719 8421 9903 9905
subst 9832 9833 9821 9900 9906
* 8399 287
+ 9829 8746
= 9908 9909
* 8424 8
* 8424 5
+ 9912 8652
= 9911 9913
all 9914
spec 74 8421 1448
spec 9915 51 9916
spec 9910 1571 9917
subst 9820 9828 9821 9907 9918
subst 9820 9821 9773 9826 9919
refl 9817
law 9921
subst 9819 9811 9773 9920 9922
+ 1 9814
= 9815 9924
= 9813 1
* 51 51
* 51 1571
+ 9927 9928
* 51 8397
+ 9927 9930
= 9931 1
+ 51 9928
+ 51 9930
= 9934 287
spec 56 1571 1448
refl 9933
law 9937
subst 9935 9928 1571 9936 9938
+ 1 9930
= 9931 9940
spec 56 51 1448
refl 9929
law 9943
subst 9941 9927 51 9942 9944
subst 9932 9933 9767 9939 9945
* 51 287
+ 9927 55
= 9947 9948
spec 9227 51 9228
spec 9949 1571 9950
subst 9926 9929 9767 9946 9951
refl 9812
law 9953
subst 9925 9810 9767 9952 9954
subst 9816 9817 9774 9923 9955
* 9769 1
+ 55 8746
= 9957 9958
spec 7928 8421 7929
spec 9959 9767 9960
subst 9772 9812 9774 9956 9961
subst 9772 9774 9761 9809 9962
* 9766 458
* 9769 9750
= 9965 9957
= 9750 1
+ 1571 51
+ 1 8397
= 9786 9969
spec 15 1571 1448
spec 9970 51 9971
s 1571
+ 8397 51
= 1 9974
= 9974 1
+ 1571 0
s 9977
+ 8397 0
s 9979
= 9980 193
add0 1571
law 9982
refl 9978
law 9984
subst 9981 9977 1571 9983 9985
addS 1571 0
law 9987
subst 9976 9978 9973 9986 9988
refl 9968
law 9990
subst 9975 9968 9973 9989 9991
= 9750 193
refl 458
law 9994
subst 9993 70 1571 9879 9995
subst 9967 9973 9968 9992 9996
subst 9967 9968 9767 9972 9997
refl 9964
law 9999
subst 9966 458 9767 9998 10000
* 1 9750
= 9763 10002
= 9762 1
+ 8421 51
spec 9824 51 9825
s 8421
+ 8399 51
= 1 10008
= 10008 1
+ 8421 0
s 10011
+ 8399 0
s 10013
= 10014 193
add0 8421
law 10016
refl 10012
law 10018
subst 10015 10011 8421 10017 10019
addS 8421 0
law 10021
subst 10010 10012 10007 10020 10022
refl 10005
law 10024
subst 10009 10005 10007 10023 10025
= 9762 193
spec 9877 5 9878
refl 463
law 10029
subst 10027 69 8421 10028 10030
subst 10004 10007 10005 10026 10031
subst 10004 10005 9766 10006 10032
refl 464
law 10034
subst 10003 463 9766 10033 10035
subst 9765 9964 9768 10001 10036
subst 9765 9768 9761 9963 10037
subst 9764 464 9761 10038 10035
+ 9760 51
+ 8397 8399
+ 9775 10041
+ 10042 51
= 10043 1
+ 51 9759
+ 9758 10045
+ 9775 287
+ 51 9784
= 10047 10048
* 17 8427
+ 10050 8
+ 10050 1
+ 5 10052
= 10051 10053
all 10054
spec 34 9758 1448
spec 10055 51 10056
spec 10049 9759 10057
+ 9759 51
+ 9758 10059
+ 10041 51
+ 9775 10061
= 10062 9784
= 10061 1
+ 1571 9766
+ 8397 287
= 10066 9801
spec 9793 51 9794
spec 10067 8421 10068
+ 1571 10005
+ 8397 10008
= 10071 9786
refl 10070
law 10073
subst 10072 10005 9766 10006 10074
+ 10041 1
+ 8397 9822
= 10076 10077
+ 8422 5
+ 10079 1
= 10080 9789
all 10081
spec 23 1571 1448
spec 10082 8421 10083
spec 10078 51 10084
subst 10064 10070 10065 10075 10085
subst 10064 10065 10045 10069 10086
refl 10060
law 10088
subst 10063 10059 10045 10087 10089
+ 10042 1
+ 9775 10076
= 10091 10092
+ 10050 5
+ 10094 1
= 10095 10051
all 10096
spec 23 9758 1448
spec 10097 9759 10098
spec 10093 51 10099
subst 10044 10060 10046 10090 10100
subst 10044 10046 9761 10058 10101
s 9760
= 1 10043
+ 9760 0
s 10105
+ 10042 0
s 10107
= 10108 193
add0 9760
law 10110
refl 10106
law 10112
subst 10109 10105 9760 10111 10113
addS 9760 0
law 10115
subst 10044 10106 10103 10114 10116
refl 10040
law 10118
subst 10104 10040 10103 10117 10119
= 9754 193
= 9753 1
* 1 8421
+ 10123 5
+ 1 10124
* 17 10125
* 5 8399
+ 10127 17
+ 5 10128
* 112 10129
= 10130 1
* 17 10124
+ 70 10132
* 112 10128
+ 148 10134
= 10135 1
+ 1571 10132
+ 8397 10134
= 10138 9786
= 10134 1
* 17 10123
+ 10141 69
* 112 10127
+ 10143 404
= 10144 1
+ 9758 69
+ 9775 404
= 10147 9784
refl 10146
law 10149
subst 10148 69 8421 10028 10150
+ 1 404
= 10144 10152
= 10143 1
* 17 8421
* 1 10155
* 5 9115
= 10157 59
= 9115 1
* 8421 17
spec 9893 17 9894
* 69 17
= 9121 8915
refl 10162
law 10164
subst 10163 69 8421 10028 10165
= 1 9121
* 404 1
* 112 70
= 10168 10169
spec 8658 5 8659
spec 10170 17 10171
subst 10167 10162 10155 10172 10165
subst 10159 10162 10160 10166 10173
subst 10159 10160 9757 10161 10174
refl 10156
law 10176
subst 10158 10155 9757 10175 10177
* 1571 8421
spec 9871 8421 9872
* 70 8421
* 148 8399
= 10182 8400
refl 10181
law 10184
subst 10183 70 1571 9879 10185
= 1 10182
spec 9854 8421 9884
subst 10187 10181 10141 10188 10185
subst 10154 10181 10179 10186 10189
subst 10154 10179 10156 10180 10190
subst 10154 10156 9758 10178 10191
refl 10142
law 10193
subst 10153 10141 9758 10192 10194
subst 10145 10146 9773 10151 10195
+ 10127 1
* 112 10197
+ 10143 309
= 10198 10199
spec 8625 10123 8626
spec 10200 5 10201
subst 10140 10142 9773 10196 10202
refl 10137
law 10204
subst 10139 10132 9773 10203 10205
+ 1 10134
= 10135 10207
refl 10133
law 10209
subst 10208 70 1571 9879 10210
subst 10136 10137 9779 10206 10211
spec 8625 1 8626
spec 7772 10124 10213
subst 10131 10133 9779 10212 10214
subst 10131 9779 9760 9796 10215
= 9753 309
= 9752 1
+ 10124 1
+ 10128 5
= 10220 1
+ 10123 13
+ 10127 8
+ 5 10197
= 10223 10224
* 17 8424
+ 10226 8
+ 10226 1
+ 5 10228
= 10227 10229
all 10230
spec 34 10123 1448
spec 10231 1 10232
spec 10225 5 10233
+ 10123 8
+ 10127 18
= 10236 10197
refl 10235
law 10238
subst 10237 8 13 7973 10239
+ 10128 1
+ 10127 25
= 10241 10242
+ 10226 5
+ 10244 1
= 10245 10227
all 10246
spec 23 10123 1448
spec 10247 5 10248
spec 10243 1 10249
subst 10221 10235 10222 10240 10250
subst 10221 10222 10125 10234 10251
= 9752 13
= 9751 1
* 5 9767
* 17 9770
= 10256 1
+ 5 10123
spec 7086 10123 7087
* 5 1571
+ 7756 10260
* 17 8397
+ 7759 10262
= 10263 1
+ 5 10260
+ 17 10262
= 10266 25
= 10262 1
* 64 17
spec 8728 17 8729
* 59 17
* 69 112
= 10272 8915
refl 10271
law 10274
subst 10273 59 64 1574 10275
= 1 10272
spec 84 17 9857
subst 10277 10271 10260 10278 10275
subst 10268 10271 10269 10276 10279
subst 10268 10269 10123 10270 10280
refl 10265
law 10282
subst 10267 10260 10123 10281 10283
+ 1 10262
= 10263 10285
refl 10261
law 10287
subst 10286 7756 5 7782 10288
subst 10264 10265 10258 10284 10289
spec 7789 1571 7790
subst 10257 10261 10258 10290 10291
subst 10257 10258 10124 10259 10292
= 9751 70
refl 459
law 10295
subst 10294 458 9767 9998 10296
subst 10254 10255 10124 10293 10297
refl 460
law 10299
subst 10253 459 10124 10298 10300
subst 10218 10219 10125 10252 10301
refl 461
law 10303
subst 10217 460 10125 10302 10304
subst 10122 10126 9760 10216 10305
refl 462
law 10307
subst 10121 461 9760 10306 10308
subst 9755 10103 10040 10120 10309
subst 9755 10040 9761 10102 10310
subst 9755 9761 464 10039 10311
gen 10312
gen 10313
gen 10314
mp 468 9749 10315
intro 10316
* 4358 5
* 4983 1
s 10319
= 10318 10320
imp 10321 89
all 10322
imp 10323 89
imp 10324 89
all 10325
imp 10326 89
= 58 420
imp 10328 89
all 10329
spec 5799 193 1448
spec 291 1 1448
mp 291 10331 10332
imp 691 186
imp 5650 10334
spec 9401 17 9402
spec 10335 112 10336
+ 193 5
= 10338 17
spec 477 5 1448
+ 6 17
= 10341 1
+ 51 13
+ 168 5
= 1 10344
= 10344 1
+ 51 17
+ 10347 5
= 10348 1
+ 51 18
= 10350 287
refl 9258
law 10352
subst 10351 8 13 7973 10353
+ 10347 1
+ 51 25
= 10355 10356
spec 9805 5 9806
spec 10357 1 10358
subst 10349 9258 10343 10354 10359
= 10344 13
= 168 1
+ 5 51
spec 7086 51 7087
+ 17 51
= 1 10365
= 10365 1
+ 5 0
s 10368
+ 17 0
s 10370
= 10371 193
add0 5
law 10373
refl 10369
law 10375
subst 10372 10368 5 10374 10376
addS 5 0
law 10378
subst 10367 10369 6 10377 10379
refl 10363
law 10381
subst 10366 10363 6 10380 10382
subst 10362 10363 7924 10364 10383
refl 7
law 10385
subst 10361 6 7924 10384 10386
subst 10346 9803 10343 10360 10387
subst 10345 7 10343 10388 10386
+ 287 5
spec 9805 1 9806
spec 9804 5 10391
= 10341 42
= 6 1
+ 1 51
spec 15 1 1448
spec 14 51 10396
= 1 10363
= 10363 1
+ 1 0
s 10400
= 10369 193
add0 1
law 10403
refl 10401
law 10405
subst 10402 10400 1 10404 10406
addS 1 0
law 10408
subst 10399 10401 193 10407 10409
refl 10395
law 10411
subst 10398 10395 193 10410 10412
subst 10394 10395 287 10397 10413
refl 10338
law 10415
subst 10393 193 287 10414 10416
subst 10342 10390 10343 10392 10417
subst 10342 10343 7 10389 10418
subst 10342 7 17 1448 10419
mp 10339 10340 10420
intro 10421
mp 479 10337 10422
mp 1286 10423 1448
mp 7108 10333 10424
* 5949 5
s 9672
= 10426 10427
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
* 4358 1
* 4357 4357
* 4357 10436
s 10437
= 10435 10438
imp 10439 89
all 10440
= 287 4357
imp 10442 89
all 10443
imp 10444 89
spec 402 436 1448
spec 3308 420 3309
mp 3298 10447 3311
mp 5846 10448 1448
mp 10445 10446 10449
* 619 746
s 10451
* 10452 5
s 9657
= 10453 10454
imp 10455 89
all 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
* 617 17
* 617 5948
* 10462 10463
+ 10464 5
* 5949 10465
= 10466 10427
imp 10467 89
all 10468
imp 10469 89
* 354 4357
* 2753 10471
+ 10472 1
spec 10459 10473 1448
* 4358 10473
* 4983 10472
s 10476
= 10475 10477
spec 10468 10472 1448
= 10466 1
* 4358 10472
+ 10481 10435
* 5949 10464
+ 10483 10426
= 10484 1
+ 10481 10438
* 5948 5948
* 5948 10487
s 10488
+ 10483 10489
= 10490 1
* 569 10472
s 10492
+ 10481 10493
* 4921 10464
s 10495
+ 10483 10496
= 10497 1
+ 4358 569
* 10499 10472
s 10500
+ 5949 4921
* 10502 10464
s 10503
* 1 10464
s 10505
= 10504 10506
= 1 5012
= 5012 1
+ 354 168
* 10510 568
s 10511
+ 617 354
* 10513 575
s 10514
= 10515 1
+ 4357 569
s 10517
= 1 10502
+ 5949 1
+ 5948 1
s 10521
= 10520 10522
spec 11 4357 1448
spec 10523 569 10524
refl 10499
law 10526
subst 10519 10499 10518 10525 10527
= 10515 193
* 10513 1
+ 627 359
= 10530 10531
+ 619 5
* 10533 1
+ 3140 59
= 10534 10535
all 10536
spec 80 354 1448
spec 10537 168 10538
spec 10532 568 10539
refl 10512
law 10541
subst 10529 10511 10517 10540 10542
subst 10516 10518 10499 10528 10543
* 1 575
s 10545
= 5012 10546
+ 354 17
s 10548
= 1 10513
addS 354 17
law 10551
refl 10510
law 10553
subst 10550 10510 10549 10552 10554
= 619 193
+ 617 112
= 1 10557
refl 10548
law 10559
subst 10558 10548 127 1448 10560
refl 617
law 10562
subst 10556 127 10548 10561 10563
subst 7936 10549 10510 10555 10564
refl 4983
law 10566
subst 10547 617 10510 10565 10567
subst 10509 10512 10499 10544 10568
subst 10508 4983 10499 10569 10567
refl 10501
law 10571
subst 10507 10499 4983 10570 10572
+ 10481 10492
s 10574
+ 10483 10495
s 10576
= 10577 193
= 1 10503
* 10502 1
* 5949 1
* 4921 1
+ 10581 10582
= 10580 10583
+ 10452 5
* 10585 1
* 10452 1
+ 10587 59
= 10586 10588
all 10589
spec 80 4358 1448
spec 10590 569 10591
spec 10584 10472 10592
refl 10500
law 10594
subst 10579 10500 10574 10593 10595
refl 10575
law 10597
subst 10578 10574 10500 10596 10598
addS 10481 10492
law 10600
subst 10498 10575 10501 10599 10601
subst 10498 10501 10477 10573 10602
+ 10483 193
= 10490 10604
= 1 10495
= 10495 1
* 168 2753
* 568 10471
* 10608 10609
* 575 10463
* 1 10611
= 10612 10488
* 354 10462
= 1 10614
= 10614 1
* 354 252
* 617 4109
= 10618 627
refl 10617
law 10620
subst 10619 252 568 1448 10621
+ 10127 8397
+ 8421 10623
+ 5 10624
= 1 10618
= 10618 1
+ 5 8421
* 8566 10628
* 7905 8404
= 10630 1
+ 10628 10623
+ 8404 1
+ 17 9822
= 10633 10634
spec 7662 8421 7663
spec 10635 10623 10636
* 51 10628
* 112 10628
+ 10638 10639
* 51 8404
* 127 8404
+ 10641 10642
= 10643 1
+ 10628 10639
+ 8404 10642
= 10646 10633
= 10642 1
+ 8397 10127
+ 1 8422
= 9790 10650
spec 15 8397 1448
spec 10651 10127 10652
* 112 8421
+ 148 10654
* 127 8399
+ 146 10656
= 10657 1
+ 8397 10654
+ 8422 10656
= 10660 9790
= 10656 1
* 5 404
* 17 2456
= 10664 70
refl 10663
law 10666
subst 10665 404 8399 8820 10667
* 8397 17
* 8422 1
* 17 8269
= 10670 10671
spec 9855 112 9856
spec 10672 17 10673
* 148 17
* 146 112
= 10676 8915
refl 10675
law 10678
subst 10677 148 8397 9156 10679
= 1 10676
* 146 1
* 127 70
= 10682 10683
spec 9131 5 9132
spec 10684 17 10685
subst 10681 10675 10654 10686 10679
subst 10662 10675 10669 10680 10687
subst 10662 10669 10663 10674 10688
subst 10662 10663 10127 10668 10689
refl 10659
law 10691
subst 10661 10654 10127 10690 10692
+ 1 10656
= 10657 10694
refl 10655
law 10696
subst 10695 148 8397 9156 10697
subst 10658 10659 10649 10693 10698
* 127 25
+ 146 8269
= 10700 10701
* 420 8
+ 8271 7921
= 10703 10704
all 10705
spec 74 112 1448
spec 10706 5 10707
spec 10702 8421 10708
subst 10648 10655 10649 10699 10709
subst 10648 10649 10623 10653 10710
refl 10645
law 10712
subst 10647 10639 10623 10711 10713
+ 1 10642
= 10643 10715
= 10641 1
* 51 8421
+ 218 10718
+ 3442 9202
= 10720 1
+ 5 10718
+ 17 9202
= 10723 25
spec 56 8421 1448
refl 10722
law 10726
subst 10724 10718 8421 10725 10727
+ 1 9202
= 10720 10729
refl 10719
law 10731
subst 10730 218 5 9216 10732
subst 10721 10722 10628 10728 10733
spec 9223 8421 9229
subst 10717 10719 10628 10734 10735
refl 10640
law 10737
subst 10716 10638 10628 10736 10738
subst 10644 10645 10632 10714 10739
spec 9324 10628 9325
subst 10631 10640 10632 10740 10741
subst 10631 10632 10625 10637 10742
* 8566 252
* 7905 4109
= 10745 9322
= 4109 1
* 10347 5
* 8566 17
= 10749 1
+ 218 69
+ 3442 404
= 10752 1
+ 5 69
+ 17 404
= 10755 25
refl 10754
law 10757
subst 10756 69 8421 10028 10758
= 10752 10152
refl 10751
law 10761
subst 10760 218 5 9216 10762
subst 10753 10754 10628 10759 10763
= 9303 9306
spec 7928 17 7929
spec 10765 5 10766
subst 10750 10751 10628 10764 10767
= 4109 1571
= 354 1
spec 5465 51 5466
= 1 8774
= 8774 1
= 8779 193
add0 17
law 10775
refl 10371
law 10777
subst 10774 10370 17 10776 10778
addS 17 0
law 10780
subst 10773 10371 168 10779 10781
refl 10365
law 10783
subst 10772 10365 168 10782 10784
subst 10770 10365 10347 10771 10785
refl 252
law 10787
subst 10769 168 10347 10786 10788
subst 10747 10748 10628 10768 10789
refl 10744
law 10791
subst 10746 252 10628 10790 10792
* 1 4109
= 10618 10794
subst 10795 354 8566 8792 10621
subst 10627 10744 10629 10793 10796
subst 10627 10629 10625 10743 10797
subst 10626 10617 10625 10798 10621
+ 5 8397
* 10347 10800
+ 17 8422
* 8566 10802
= 10803 1
+ 8421 10127
+ 10800 10805
+ 8399 10226
+ 10802 10807
= 10808 1
+ 8397 10805
+ 5 10810
+ 8422 10807
+ 17 10812
= 10813 25
= 10812 1
+ 8421 10649
+ 8422 10226
+ 8399 10817
= 10818 9822
refl 10816
law 10820
subst 10819 10649 10623 10653 10821
+ 8422 9822
+ 8399 9790
= 10823 10824
+ 8537 8
+ 8537 1
+ 5 10827
= 10826 10828
all 10829
spec 34 8397 1448
spec 10830 8421 10831
spec 10825 10127 10832
subst 10815 10816 10624 10822 10833
refl 10811
law 10835
subst 10814 10810 10624 10834 10836
+ 10802 1
+ 17 9790
= 10838 10839
spec 7662 8397 7663
spec 10840 10805 10841
subst 10809 10811 10625 10837 10842
* 51 10800
* 17 10800
+ 10844 10845
* 51 10802
* 112 10802
+ 10847 10848
= 10849 1
+ 10800 10845
+ 10802 10848
= 10852 10838
= 10848 1
+ 69 10262
* 112 8422
+ 404 10856
= 10857 1
+ 8421 10262
+ 8399 10856
= 10860 9822
= 10856 1
* 8421 112
spec 9893 112 9894
* 404 127
= 10865 8261
refl 10272
law 10867
subst 10866 69 8421 10028 10868
= 1 10865
spec 10170 112 10171
subst 10870 10272 10262 10871 10868
subst 10862 10272 10863 10869 10872
subst 10862 10863 10127 10864 10873
refl 10859
law 10875
subst 10861 10262 10127 10874 10876
+ 1 10856
= 10857 10878
refl 10855
law 10880
subst 10879 69 8421 10028 10881
subst 10858 10859 10805 10877 10882
* 112 25
+ 404 309
= 10884 10885
spec 8625 5 8626
spec 10886 8397 10887
subst 10854 10855 10805 10883 10888
refl 10851
law 10890
subst 10853 10845 10805 10889 10891
+ 1 10848
= 10849 10893
= 10847 1
+ 218 9930
* 51 8422
+ 3442 10897
= 10898 1
+ 5 9930
+ 17 10897
= 10901 25
spec 56 8397 1448
refl 10900
law 10904
subst 10902 9930 8397 10903 10905
+ 1 10897
= 10898 10907
refl 10896
law 10909
subst 10908 218 5 9216 10910
subst 10899 10900 10800 10906 10911
spec 9223 8397 9229
subst 10895 10896 10800 10912 10913
refl 10846
law 10915
subst 10894 10844 10800 10914 10916
subst 10850 10851 10806 10892 10917
spec 10765 10800 10766
subst 10804 10846 10806 10918 10919
subst 10804 10806 10625 10843 10920
* 10347 2753
* 8566 10462
= 10923 9303
= 10462 1
* 8566 5
* 7905 17
= 10927 1
+ 218 148
+ 3442 146
= 10930 1
+ 5 148
+ 17 146
= 10933 25
refl 10932
law 10935
subst 10934 148 8397 9156 10936
+ 1 146
= 10930 10938
refl 10929
law 10940
subst 10939 218 5 9216 10941
subst 10931 10932 10800 10937 10942
spec 9324 5 9325
subst 10928 10929 10800 10943 10944
= 10462 1571
refl 2753
law 10947
subst 10946 354 8566 8792 10948
subst 10925 10926 10800 10945 10949
refl 10922
law 10951
subst 10924 2753 10800 10950 10952
* 1 10462
= 10614 10954
refl 10608
law 10956
subst 10955 168 10347 10786 10957
subst 10616 10922 10801 10953 10958
subst 10616 10801 10625 10921 10959
subst 10616 10625 10617 10799 10960
subst 10616 10617 4357 10622 10961
subst 10615 10608 4357 10962 10957
* 5948 1
= 10964 10488
= 1 10611
= 10611 1
* 568 354
* 10968 4357
* 575 617
* 10970 5948
* 1 5948
= 10971 10972
* 575 1
= 10974 10545
spec 66 568 1448
spec 10975 354 10976
refl 10969
law 10978
subst 10973 10968 4357 10977 10979
= 1 10971
* 10970 1
* 575 627
= 10982 10983
* 746 5
* 10985 1
* 746 59
= 10986 10987
all 10988
spec 86 568 1448
spec 10989 354 10990
spec 10984 4357 10991
subst 10981 10969 10609 10992 10979
subst 10967 10969 10436 10980 10993
refl 10609
law 10995
subst 10966 10609 10436 10994 10996
refl 10437
law 10998
subst 10965 10436 10609 10997 10999
subst 10613 4357 10608 10963 11000
* 10462 1
* 4921 11002
* 10614 10974
= 11003 11004
* 4967 59
* 746 1
* 624 11007
= 11006 11008
all 11009
* 3154 59
* 933 70
= 11011 11012
all 11013
all 11014
spec 410 168 1448
spec 11015 568 11016
spec 11010 2753 11017
spec 11005 10471 11018
subst 10607 10610 10437 11001 11019
refl 10492
law 11021
subst 10606 10492 10437 11020 11022
refl 10486
law 11024
subst 10605 10437 10492 11023 11025
subst 10491 10494 10477 10603 11026
+ 10483 1
= 10484 11028
refl 10482
law 11030
subst 11029 10435 10438 1448 11031
subst 10485 10486 10477 11027 11032
+ 10464 1
* 5949 11034
+ 10483 10581
= 11035 11036
* 10452 8
+ 10453 10587
= 11038 11039
all 11040
spec 74 4358 1448
spec 11041 10472 11042
spec 11037 1 11043
subst 10480 10482 10477 11033 11044
mp 10478 10479 11045
intro 11046
mp 10470 10474 11047
intro 11048
mp 10461 1448 11049
intro 11050
gen 11051
mp 10441 10450 11052
intro 11053
dne 11054
mp 10434 1448 11055
intro 11056
gen 11057
mp 10330 10425 11058
intro 11059
dne 11060
mp 10327 1448 11061
intro 11062
gen 11063
mp 434 1448 11064
intro 11065
dne 11066
intro 11067
intro 11068
intro 11069
intro 11070
gen 11071
gen 11072
gen 11073
gen 11074
mp 457 10317 11075
intro 11076
* 2456 69
= 11078 1
* 112 83
* 112 69
* 127 11081
= 11082 1
* 112 8727
* 146 148
= 1 11085
spec 10684 70 10685
refl 406
law 11088
subst 11086 406 11084 11087 11089
= 11082 8269
= 11081 1
* 17 148
= 1 11093
= 11093 1
= 11093 70
refl 8727
law 11097
subst 11096 70 1571 9879 11098
subst 11095 10260 10123 10281 11099
subst 11094 8727 10123 11100 11098
* 17 64
= 10654 1
* 1 69
= 10663 59
refl 11104
law 11106
subst 11105 69 8421 10028 11107
* 1571 5
spec 9871 5 9872
* 70 5
= 10675 1571
refl 11111
law 11113
subst 11112 70 1571 9879 11114
= 1 10675
spec 9854 5 9884
subst 11116 11111 11102 11117 11114
subst 11103 11111 11109 11115 11118
subst 11103 11109 11104 11110 11119
subst 11103 11104 10123 11108 11120
= 11081 309
refl 83
law 11123
subst 11122 59 64 1574 11124
subst 11092 11102 10123 11121 11125
subst 11092 10123 8727 11101 11126
refl 11080
law 11128
subst 11091 83 8727 11127 11129
subst 11083 11084 406 11090 11130
spec 9130 59 9133
subst 11079 11080 406 11131 11132
gen 11133
gen 11134
gen 11135
gen 11136
mp 411 11077 11137
intro 11138
spec 393 1 1448
mp 300 11140 1448
* 17 9756
s 11142
= 960 11143
imp 11144 89
all 11145
imp 11146 89
s 59
* 6 11148
= 11149 397
spec 11145 11148 1448
s 64
* 193 11152
* 1 1
* 1 11154
s 11155
= 11153 11156
subst 3291 5 193 1448 3293
* 6 5
s 11159
* 4602 11160
= 11161 1
+ 11154 11155
+ 11154 11163
+ 11154 11164
+ 1 11165
+ 1 11166
+ 1 11167
+ 51 11168
+ 51 11169
* 193 193
* 193 11171
s 11172
* 6 6
* 6 11174
s 11175
= 1 11176
= 11176 1
+ 11169 51
+ 395 396
+ 395 11180
+ 395 11181
+ 5 11182
+ 5 11183
+ 5 11184
+ 51 11185
+ 11186 51
= 11187 1
+ 11168 51
+ 51 11189
+ 11185 51
+ 51 11191
= 11192 287
= 11191 1
+ 51 11167
+ 1 11195
spec 9259 11167 9261
+ 11167 51
+ 1 11198
+ 11184 51
+ 5 11200
= 11201 8
= 11200 1
+ 51 11166
+ 1 11204
spec 9259 11166 9261
+ 11166 51
+ 1 11207
+ 11183 51
+ 5 11209
= 11210 8
= 11209 1
+ 51 11165
+ 1 11213
spec 9259 11165 9261
+ 11165 51
+ 1 11216
+ 11182 51
+ 5 11218
= 11219 8
= 11218 1
+ 51 11164
+ 11154 11222
+ 395 287
+ 395 1
+ 51 11225
= 11224 11226
+ 9756 8
+ 9756 1
+ 5 11229
= 11228 11230
all 11231
spec 34 11154 1448
spec 11232 51 11233
spec 11227 11164 11234
+ 11164 51
+ 11154 11236
+ 11181 51
+ 395 11238
= 11239 11225
= 11238 1
+ 51 11163
+ 11154 11242
spec 11227 11163 11234
+ 11163 51
+ 11154 11245
+ 11180 51
+ 395 11247
= 11248 11225
= 11247 1
+ 51 11155
+ 11154 11251
spec 11227 11155 11234
+ 11155 51
+ 11154 11254
+ 396 51
+ 395 11256
= 11257 11225
+ 396 1
+ 1 396
= 11259 11260
spec 15 11155 1448
spec 11261 51 11262
refl 11255
law 11264
subst 11258 11254 11251 11263 11265
+ 11180 1
+ 395 11259
= 11267 11268
+ 9756 5
+ 11270 1
= 11271 11228
all 11272
spec 23 11154 1448
spec 11273 11155 11274
spec 11269 51 11275
subst 11250 11255 11252 11266 11276
subst 11250 11252 11242 11253 11277
refl 11246
law 11279
subst 11249 11245 11242 11278 11280
+ 11181 1
+ 395 11267
= 11282 11283
spec 11273 11163 11274
spec 11284 51 11285
subst 11241 11246 11243 11281 11286
subst 11241 11243 11222 11244 11287
refl 11237
law 11289
subst 11240 11236 11222 11288 11290
+ 11182 1
+ 395 11282
= 11292 11293
spec 11273 11164 11274
spec 11294 51 11295
subst 11221 11237 11223 11291 11296
subst 11221 11223 11213 11235 11297
refl 11217
law 11299
subst 11220 11216 11213 11298 11300
+ 11183 1
+ 5 11292
= 11302 11303
spec 22 11165 7705
spec 11304 51 11305
subst 11212 11217 11214 11301 11306
subst 11212 11214 11204 11215 11307
refl 11208
law 11309
subst 11211 11207 11204 11308 11310
+ 11184 1
+ 5 11302
= 11312 11313
spec 22 11166 7705
spec 11314 51 11315
subst 11203 11208 11205 11311 11316
subst 11203 11205 11195 11206 11317
refl 11199
law 11319
subst 11202 11198 11195 11318 11320
+ 11185 1
+ 5 11312
= 11322 11323
spec 22 11167 7705
spec 11324 51 11325
subst 11194 11199 11196 11321 11326
subst 11194 11196 11169 11197 11327
refl 11190
law 11329
subst 11193 11189 11169 11328 11330
+ 11186 1
+ 51 11322
= 11332 11333
spec 9805 11168 9806
spec 11334 51 11335
subst 11188 11190 11170 11331 11336
s 11169
= 1 11187
+ 11169 0
s 11340
+ 11186 0
s 11342
= 11343 193
add0 11169
law 11345
refl 11341
law 11347
subst 11344 11340 11169 11346 11348
addS 11169 0
law 11350
subst 11188 11341 11338 11349 11351
refl 11179
law 11353
subst 11339 11179 11338 11352 11354
= 11176 193
= 11175 1
+ 1 11154
+ 1 11358
+ 51 11359
* 287 11360
+ 5 395
+ 5 11362
+ 51 11363
* 7924 11364
= 11365 1
+ 1 11164
+ 11360 11367
+ 5 11181
+ 11364 11369
= 11370 1
+ 11359 11367
+ 51 11372
+ 11363 11369
+ 51 11374
= 11375 287
= 11374 1
+ 11358 11367
+ 1 11378
+ 11362 11369
+ 5 11380
= 11381 8
= 11380 1
+ 11154 11367
+ 1 11384
+ 395 11369
+ 5 11386
= 11387 8
+ 395 8
+ 5 11225
= 11389 11390
spec 11232 1 11233
spec 11391 11164 11392
refl 11385
law 11394
subst 11388 11384 11166 11393 11395
+ 11362 1
= 11397 11390
spec 22 11154 7705
spec 11398 11367 11399
subst 11383 11385 11167 11396 11400
refl 11379
law 11402
subst 11382 11378 11167 11401 11403
+ 11363 1
+ 5 11397
= 11405 11406
spec 22 11358 7705
spec 11407 11367 11408
subst 11377 11379 11168 11404 11409
refl 11373
law 11411
subst 11376 11372 11168 11410 11412
+ 11364 1
+ 51 11405
= 11414 11415
spec 9805 11359 9806
spec 11416 11367 11417
subst 11371 11373 11169 11413 11418
* 51 11360
* 1 11360
+ 11420 11421
* 51 11364
* 5 11364
+ 11423 11424
= 11425 1
+ 11360 11421
+ 11364 11424
= 11428 11414
= 11424 1
* 1 11359
+ 52 11431
* 5 11363
+ 7756 11433
= 11434 1
+ 1 11431
+ 5 11433
= 11437 8
= 11433 1
* 1 11358
+ 11154 11440
* 5 11362
+ 395 11442
= 11443 11225
* 5 8
+ 395 59
= 11445 11446
spec 73 1 7810
spec 11447 11154 11448
refl 11441
law 11450
subst 11444 11440 11163 11449 11451
spec 11447 11358 11448
subst 11439 11441 11164 11452 11453
refl 11436
law 11455
subst 11438 11431 11164 11454 11456
+ 1 11433
= 11434 11458
refl 11432
law 11460
subst 11459 52 1 7818 11461
subst 11435 11436 11367 11457 11462
spec 7825 11359 7826
subst 11430 11432 11367 11463 11464
refl 11427
law 11466
subst 11429 11421 11367 11465 11467
+ 1 11424
= 11425 11469
= 11423 1
* 51 11359
+ 9927 11472
* 51 11363
+ 9927 11474
= 11475 1
+ 51 11472
+ 51 11474
= 11478 287
= 11474 1
* 51 11358
+ 55 11481
* 51 11362
+ 218 11483
= 11484 1
+ 1 11481
+ 5 11483
= 11487 8
= 11483 1
* 51 11154
+ 55 11490
* 51 395
+ 218 11492
= 11493 1
+ 1 11490
+ 5 11492
= 11496 8
spec 56 11154 1448
refl 11495
law 11499
subst 11497 11490 11154 11498 11500
+ 1 11492
= 11493 11502
refl 11491
law 11504
subst 11503 55 1 8328 11505
subst 11494 11495 11358 11501 11506
spec 9227 1 9228
spec 9226 11154 11508
subst 11489 11491 11358 11507 11509
refl 11486
law 11511
subst 11488 11481 11358 11510 11512
+ 1 11483
= 11484 11514
refl 11482
law 11516
subst 11515 55 1 8328 11517
subst 11485 11486 11359 11513 11518
spec 9226 11358 11508
subst 11480 11482 11359 11519 11520
refl 11477
law 11522
subst 11479 11472 11359 11521 11523
+ 1 11474
= 11475 11525
refl 11473
law 11527
subst 11526 9927 51 9942 11528
subst 11476 11477 11360 11524 11529
spec 9949 11359 9950
subst 11471 11473 11360 11530 11531
refl 11422
law 11533
subst 11470 11420 11360 11532 11534
subst 11426 11427 11368 11468 11535
spec 7928 1 7929
spec 7927 11360 11537
subst 11366 11422 11368 11536 11538
subst 11366 11368 11169 11419 11539
* 287 11171
* 7924 11174
= 11542 7925
= 11174 1
* 287 287
* 7924 7924
= 11546 1
+ 287 11358
spec 9804 11358 10391
* 1 287
+ 9947 11550
* 51 7924
* 5 7924
+ 11552 11553
= 11554 1
+ 287 11550
+ 7924 11553
= 11557 9803
= 11553 1
+ 52 11154
+ 7756 395
+ 1 395
= 11561 11562
refl 11560
law 11564
subst 11563 52 1 7818 11565
spec 7825 1 7826
subst 11559 11560 11358 11566 11567
refl 11556
law 11569
subst 11558 11550 11358 11568 11570
+ 1 11553
= 11554 11572
= 11552 1
+ 9927 218
= 11575 1
+ 51 55
+ 51 218
= 11578 287
refl 11577
law 11580
subst 11579 55 1 8328 11581
+ 1 218
= 11575 11583
refl 9948
law 11585
subst 11584 9927 51 9942 11586
subst 11576 11577 287 11582 11587
spec 9949 1 9950
subst 11574 9948 287 11588 11589
refl 11551
law 11591
subst 11573 9947 287 11590 11592
subst 11555 11556 11548 11571 11593
spec 7927 287 11537
subst 11547 11551 11548 11594 11595
subst 11547 11548 11360 11549 11596
* 287 193
* 7924 6
= 11599 7925
refl 11598
law 11601
subst 11600 193 287 10414 11602
* 1 6
= 11174 11604
refl 11171
law 11606
subst 11605 193 287 10414 11607
subst 11544 11598 11545 11603 11608
subst 11544 11545 11360 11597 11609
refl 11541
law 11611
subst 11543 11171 11360 11610 11612
* 1 11174
= 11175 11614
refl 11172
law 11616
subst 11615 193 287 10414 11617
subst 11357 11541 11361 11613 11618
subst 11357 11361 11169 11540 11619
refl 11173
law 11621
subst 11356 11172 11169 11620 11622
subst 11178 11338 11179 11355 11623
subst 11178 11179 11170 11337 11624
subst 11177 11173 11170 11625 11622
+ 51 287
+ 51 11358
* 11627 11628
+ 51 7924
+ 51 11362
* 11630 11631
= 11632 1
+ 1 11367
+ 51 11634
+ 11628 11635
+ 5 11369
+ 51 11637
+ 11631 11638
= 11639 1
+ 11358 11635
+ 51 11641
+ 11362 11638
+ 51 11643
= 11644 287
= 11643 1
+ 11154 11635
+ 1 11647
+ 395 11638
+ 5 11649
= 11650 8
= 11649 1
+ 11154 11634
+ 51 11653
+ 395 11637
+ 51 11655
= 11656 287
= 11655 1
spec 11391 11367 11392
subst 11658 11385 11167 11396 11659
refl 11654
law 11661
subst 11657 11653 11167 11660 11662
spec 11227 11634 11234
subst 11652 11654 11195 11663 11664
refl 11648
law 11666
subst 11651 11647 11195 11665 11667
spec 11398 11635 11399
subst 11646 11648 11196 11668 11669
subst 11646 11196 11169 11197 11670
refl 11642
law 11672
subst 11645 11641 11169 11671 11673
+ 11631 1
+ 51 11397
= 11675 11676
spec 9805 11358 9806
spec 11677 11635 11678
subst 11640 11642 11170 11674 11679
* 51 11628
* 287 11628
+ 11681 11682
* 51 11631
* 7924 11631
+ 11684 11685
= 11686 1
+ 11628 11682
+ 11631 11685
= 11689 11675
= 11685 1
+ 1 11163
+ 11628 11692
+ 5 11180
+ 11631 11694
= 11695 1
+ 11358 11692
+ 51 11697
+ 11362 11694
+ 51 11699
= 11700 287
= 11699 1
+ 11154 11692
+ 1 11703
+ 395 11694
+ 5 11705
= 11706 8
spec 11391 11163 11392
refl 11704
law 11709
subst 11707 11703 11367 11708 11710
spec 11398 11692 11399
subst 11702 11704 11634 11711 11712
refl 11698
law 11714
subst 11701 11697 11634 11713 11715
spec 11677 11692 11678
subst 11696 11698 11635 11716 11717
* 1 11628
+ 11681 11719
* 5 11631
+ 11684 11721
= 11722 1
+ 11628 11719
+ 11631 11721
= 11725 11675
= 11721 1
+ 52 11440
+ 7756 11442
= 11729 1
+ 1 11440
+ 5 11442
= 11732 8
refl 11731
law 11734
subst 11733 11440 11163 11449 11735
+ 1 11442
= 11729 11737
refl 11728
law 11739
subst 11738 52 1 7818 11740
subst 11730 11731 11692 11736 11741
spec 7825 11358 7826
subst 11727 11728 11692 11742 11743
refl 11724
law 11745
subst 11726 11719 11692 11744 11746
+ 1 11721
= 11722 11748
= 11684 1
+ 9927 11481
+ 9927 11483
= 11752 1
+ 51 11481
+ 51 11483
= 11755 287
refl 11754
law 11757
subst 11756 11481 11358 11510 11758
= 11752 11514
refl 11751
law 11761
subst 11760 9927 51 9942 11762
subst 11753 11754 11628 11759 11763
spec 9949 11358 9950
subst 11750 11751 11628 11764 11765
refl 11720
law 11767
subst 11749 11681 11628 11766 11768
subst 11723 11724 11693 11747 11769
spec 7927 11628 11537
subst 11691 11720 11693 11770 11771
subst 11691 11693 11635 11718 11772
refl 11688
law 11774
subst 11690 11682 11635 11773 11775
+ 1 11685
= 11686 11777
refl 11683
law 11779
subst 11778 11681 11628 11766 11780
subst 11687 11688 11636 11776 11781
* 11630 1
+ 55 7925
= 11783 11784
spec 7928 287 7929
spec 11785 11628 11786
subst 11633 11683 11636 11782 11787
subst 11633 11636 11170 11680 11788
* 193 1
s 11790
* 11627 11791
* 11630 11160
= 11793 11783
= 11160 1
+ 11358 51
+ 11362 51
= 11797 1
+ 51 11154
+ 1 11799
spec 9259 11154 9261
+ 11154 51
+ 1 11802
+ 395 51
+ 5 11804
= 11805 8
= 11225 11562
spec 15 11154 1448
spec 11807 51 11808
refl 11803
law 11810
subst 11806 11802 11799 11809 11811
spec 11398 51 11399
subst 11798 11803 11800 11812 11813
subst 11798 11800 11628 11801 11814
s 11358
= 1 11797
+ 11358 0
s 11818
+ 11362 0
s 11820
= 11821 193
add0 11358
law 11823
refl 11819
law 11825
subst 11822 11818 11358 11824 11826
addS 11358 0
law 11828
subst 11798 11819 11816 11827 11829
refl 11796
law 11831
subst 11817 11796 11816 11830 11832
= 11160 193
= 11159 1
* 287 1
* 7924 5
= 11837 1
+ 55 11154
+ 218 395
= 11840 11562
refl 11839
law 11842
subst 11841 55 1 8328 11843
spec 7927 1 11537
subst 11838 11839 11358 11844 11845
= 11159 64
refl 11790
law 11848
subst 11847 193 287 10414 11849
subst 11835 11836 11358 11846 11850
refl 11791
law 11852
subst 11834 11790 11358 11851 11853
subst 11795 11816 11796 11833 11854
subst 11795 11796 11628 11815 11855
refl 11792
law 11857
subst 11794 11791 11628 11856 11858
* 1 11160
= 11161 11860
s 193
= 4602 1
+ 287 51
+ 7924 51
= 11865 1
+ 51 10395
+ 51 10363
= 11868 287
refl 11867
law 11870
subst 11869 10395 287 10397 11871
spec 9804 51 10391
subst 11866 11867 11627 11872 11873
s 287
= 1 11865
+ 287 0
s 11877
+ 7924 0
s 11879
= 11880 193
add0 287
law 11882
refl 11878
law 11884
subst 11881 11877 287 11883 11885
addS 287 0
law 11887
subst 11866 11878 11875 11886 11888
refl 11864
law 11890
subst 11876 11864 11875 11889 11891
= 4602 193
refl 11862
law 11894
subst 11893 193 287 10414 11895
subst 11863 11875 11864 11892 11896
subst 11863 11864 11627 11874 11897
* 11862 11791
refl 11899
law 11900
subst 11861 11862 11627 11898 11901
subst 11162 11792 11629 11859 11902
subst 11162 11629 11170 11789 11903
subst 11162 11170 11173 11626 11904
subst 11157 193 5 11158 11905
mp 11150 11151 11906
intro 11907
mp 11147 1448 11908
intro 11909
gen 11910
mp 196 11141 11911
intro 11912
dne 11913
intro 11914
gen 11915
mp 403 11139 11916
intro 11917
spec 198 1 1448
spec 1520 1 1521
mp 300 11920 1448
subst 3009 1 0 1448 3013
mp 1510 11921 11922
intro 11923
mp 192 11919 11924
intro 11925
gen 11926
mp 394 11918 11927
intro 11928
imp 381 89
all 11930
= 6339 17
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 672 11936
imp 11937 89
imp 11938 89
all 11939
imp 11940 89
* 193 5
spec 371 11942 1448
spec 11941 17 11943
imp 680 89
all 11945
imp 11946 89
spec 11945 1 1448
imp 6346 680
* 437 1
+ 11950 5
= 11951 568
imp 11952 89
all 11953
imp 11954 89
imp 11955 89
imp 4074 11956
imp 11957 89
imp 11958 4083
all 11959
= 374 575
imp 11961 89
all 11962
imp 11963 89
imp 11964 89
imp 242 11965
imp 11966 89
= 575 244
imp 11968 89
all 11969
imp 11970 89
imp 11971 89
imp 242 11972
imp 11973 89
imp 11967 11974
all 11975
all 11976
spec 385 112 1448
spec 11977 17 11978
spec 11960 5 11979
spec 11949 1 11980
mp 381 11981 1448
mp 251 11948 11982
intro 11983
mp 11947 1448 11984
intro 11985
gen 11986
mp 11931 11944 11987
intro 11988
dne 11989
gen 11990
gen 11991
gen 11992
mp 392 11929 11993
intro 11994
mp 380 1448 6485
intro 11996
dne 11997
mp 242 1448 11998
mp 378 1448 1448
intro 12000
intro 12001
mp 380 1448 12002
intro 12003
dne 12004
spec 520 1 1448
= 1 6498
subst 12007 374 127 1448 6506
subst 2716 374 244 6507 12008
mp 245 12006 12009
intro 12010
mp 522 1448 12011
intro 12012
gen 12013
mp 377 12005 12014
intro 12015
dne 12016
mp 248 11999 12017
intro 12018
intro 12019
gen 12020
gen 12021
gen 12022
gen 12023
mp 386 11995 12024
intro 12025
= 360 168
imp 12027 89
all 12028
imp 12029 89
imp 12030 89
imp 358 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
imp 370 12036
all 12037
= 7 168
imp 12039 89
all 12040
imp 12041 89
+ 960 5
= 12043 0
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
imp 12050 89
all 12051
imp 12052 89
ind 370
+ 58 0
= 12055 0
imp 12056 89
all 12057
imp 12058 89
imp 12059 89
imp 291 12060
imp 12061 89
spec 12051 0 1448
mp 291 1448 10332
* 193 0
+ 12065 0
= 12066 0
spec 12057 0 1448
* 6 0
+ 12069 0
= 12070 1
mul0 193
law 12072
add0 12065
law 12074
subst 12071 12065 0 12073 12075
mp 12067 12068 12076
intro 12077
mp 12059 12064 12078
intro 12079
mp 12062 12063 12080
intro 12081
mp 12053 12054 12082
+ 627 5
= 12084 354
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 9424 12089
imp 12090 89
imp 12091 89
all 12092
imp 12093 89
mp 364 1448 1448
intro 12095
intro 12096
mp 366 1448 12097
intro 12098
dne 12099
+ 3140 5
= 12101 617
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 9515 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
= 6 354
imp 12112 89
= 4297 617
imp 12114 89
all 12115
imp 12116 89
+ 627 168
= 12118 354
imp 12119 89
all 12120
imp 12121 89
imp 12122 89
imp 12117 12123
imp 12124 89
spec 12109 6 1448
imp 10362 89
= 4302 5
imp 12128 89
all 12129
imp 12130 89
imp 12127 12131
imp 3554 12132
spec 210 6 1448
spec 12133 354 12134
mp 5671 12135 1448
mp 12113 12136 1448
mp 12117 1448 12137
+ 359 6
= 12139 168
spec 12120 1 1448
+ 624 168
= 12142 1
s 360
s 6528
= 12145 193
refl 12144
law 12147
subst 12146 360 17 1448 12148
addS 359 5
law 12150
subst 12143 12144 168 12149 12151
mp 12140 12141 12152
intro 12153
mp 12122 12138 12154
intro 12155
mp 12125 12126 12156
intro 12157
mp 12111 1448 12158
intro 12159
+ 627 0
= 12161 354
imp 12162 89
all 12163
imp 12164 89
imp 12165 89
imp 3302 12166
imp 12167 89
spec 12109 0 1448
spec 291 112 1448
mp 3302 1448 12170
* 354 193
+ 12172 0
= 12173 168
spec 12163 193 1448
+ 6963 0
= 12176 1
+ 359 354
= 6804 1
+ 64 1
+ 64 168
= 12180 12181
= 1 617
= 1 168
refl 6
law 12185
subst 12184 6 354 1448 12186
refl 354
law 12188
subst 12183 354 6 12187 12189
+ 58 6
refl 12191
law 12192
subst 12182 6 354 12190 12193
subst 12179 12139 168 12152 12194
mulS 354 1
law 12196
add0 12172
law 12198
subst 12177 12172 12178 12197 12199
subst 12177 12178 168 12195 12200
mp 12174 12175 12201
intro 12202
mp 12165 12171 12203
intro 12204
mp 12168 12169 12205
intro 12206
mp 12111 1448 12207
intro 12208
mp 12113 12160 12209
intro 12210
dne 12211
mp 12111 1448 12212
intro 12213
gen 12214
mp 363 12100 12215
intro 12216
dne 12217
intro 12218
mp 366 1448 6694
intro 12220
dne 12221
mp 358 12219 12222
mp 12094 1448 12223
intro 12224
gen 12225
mp 369 1448 12226
intro 12227
dne 12228
intro 12229
gen 12230
mp 12038 12083 12231
gen 12232
mp 372 12026 12233
intro 12234
= 8 354
imp 12236 89
all 12237
imp 12238 89
imp 12239 339
imp 300 12240
all 12241
imp 12242 343
imp 12243 89
imp 12244 89
imp 300 12245
imp 12246 89
imp 12247 89
all 12248
imp 12249 89
imp 351 12250
all 12251
= 8 0
imp 12253 89
all 12254
imp 12255 89
imp 12256 339
imp 300 12257
all 12258
imp 12259 200
imp 12260 89
imp 12261 89
imp 300 12262
imp 12263 89
imp 12264 89
all 12265
imp 12266 89
ind 351
= 59 168
imp 12269 89
all 12270
imp 12271 89
imp 12256 12272
imp 300 12273
all 12274
imp 102 89
imp 12275 12276
imp 12277 89
imp 12278 89
imp 291 12279
imp 12280 89
spec 12265 193 1448
= 287 0
imp 12283 89
all 12284
imp 12285 89
spec 181 0 1448
imp 108 300
imp 296 12288
all 12289
spec 125 51 1448
spec 12290 1 12291
spec 12289 0 12292
mp 300 12293 1448
mp 12256 12294 1448
mp 12286 12287 12295
intro 12296
dne 12297
intro 12298
intro 12299
gen 12300
mp 12275 1448 12301
mp 102 12302 6321
intro 12303
mp 12278 12064 12304
intro 12305
mp 12281 12282 12306
intro 12307
mp 12267 12268 12308
= 8 617
imp 12310 89
all 12311
imp 12312 89
imp 12313 339
imp 300 12314
all 12315
imp 691 89
imp 12316 12317
imp 12318 89
imp 12319 89
imp 300 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
* 5 168
= 287 12326
imp 12327 89
all 12328
imp 12329 89
* 17 354
= 59 12331
imp 12332 89
all 12333
imp 12334 89
imp 12239 12335
imp 300 12336
all 12337
= 113 12326
imp 12339 89
all 12340
imp 12341 89
imp 12342 89
imp 12338 12343
imp 12344 89
imp 12345 89
imp 12330 12346
imp 12347 89
spec 12323 11604 1448
= 287 168
imp 12350 89
all 12351
imp 12352 89
spec 307 1 1448
spec 306 6 12354
mp 300 12355 1448
spec 291 5 1448
mp 12353 12356 12357
mp 12330 1448 12358
imp 12184 89
= 70 112
imp 12361 89
all 12362
imp 12363 89
= 70 148
imp 12365 89
all 12366
imp 12367 89
imp 12364 12368
spec 320 1 1448
spec 319 5 12370
spec 12369 168 12371
imp 419 472
imp 300 12373
spec 12374 1 1448
mp 300 12375 1448
spec 322 17 9638
spec 209 168 7060
mp 12239 12378 1448
mp 12360 12379 1448
mp 358 12377 12380
mp 335 12376 12381
mp 339 12372 12382
mp 12335 1448 12383
intro 12384
= 64 12326
spec 12333 5 1448
= 1571 12331
subst 3009 1 168 1448 3013
* 1 354
= 359 12390
spec 66 168 1448
spec 12391 5 12392
subst 12388 168 1 12389 12393
mp 12386 12387 12394
intro 12395
mp 12335 1448 12396
intro 12397
mp 12360 12385 12398
intro 12399
dne 12400
intro 12401
intro 12402
gen 12403
mp 12338 1448 12404
= 8 12326
imp 12406 89
all 12407
imp 12408 89
spec 5457 1 5458
spec 7227 11604 12410
mp 121 12411 1448
spec 330 1 1448
spec 329 6 12413
mp 12353 12414 12357
mp 12409 12412 12415
mp 12342 12405 12416
intro 12417
mp 12345 12359 12418
intro 12419
mp 12348 12349 12420
intro 12421
intro 12422
mp 121 1448 1448
intro 12424
intro 12425
mp 344 1448 12426
intro 12427
dne 12428
mp 121 12423 12429
intro 12430
mp 342 1448 1448
intro 12432
intro 12433
mp 344 1448 12434
intro 12435
dne 12436
mp 342 12431 12437
intro 12438
mp 345 1448 1448
intro 12440
intro 12441
mp 347 1448 12442
intro 12443
dne 12444
mp 345 12439 12445
intro 12446
mp 347 1448 5628
intro 12448
dne 12449
mp 300 12447 12450
intro 12451
mp 348 12452 1448
mp 12325 1448 12453
intro 12454
gen 12455
mp 350 1448 12456
intro 12457
dne 12458
intro 12459
gen 12460
mp 12252 12309 12461
gen 12462
mp 353 12235 12463
intro 12464
+ 7759 1
= 12466 69
imp 12467 89
all 12468
imp 12469 89
= 25 7759
imp 12471 89
all 12472
imp 12473 89
= 113 8611
imp 12475 89
all 12476
imp 12477 89
+ 8611 1
= 12479 5
imp 12480 89
all 12481
imp 12482 89
imp 12483 121
imp 12478 12484
spec 7228 7756 7229
spec 12485 59 12486
= 5 7756
spec 7067 7756 7068
= 1 7759
refl 7756
law 12491
subst 12490 7756 5 7782 12492
mp 12488 12489 12493
mp 12474 12487 12494
= 12479 148
imp 12496 89
all 12497
imp 12498 89
imp 300 12499
imp 9446 12500
= 147 8622
imp 12502 89
all 12503
imp 12504 89
imp 108 12505
imp 7278 12506
all 12507
= 5185 112
imp 12509 89
all 12510
imp 12511 89
* 420 17
+ 12513 1
= 12514 148
imp 12515 89
all 12516
imp 12517 89
imp 108 12518
imp 12512 12519
all 12520
all 12521
spec 157 5 1448
spec 12522 5 12523
spec 12508 51 12524
spec 12501 1 12525
mp 5663 12526 5665
mp 300 12527 1448
mp 12470 12495 12528
intro 12529
gen 12530
gen 12531
mp 331 12465 12532
intro 12533
+ 10365 1
= 12535 10363
imp 12536 89
all 12537
imp 12538 89
= 8489 18
imp 12540 89
all 12541
imp 12542 89
imp 12543 7225
all 12544
spec 166 5 1448
spec 12545 1 12546
spec 164 51 12547
= 169 10363
imp 12549 89
all 12550
imp 12551 89
= 12535 168
imp 12553 89
all 12554
imp 12555 89
+ 8774 1
= 12557 354
imp 12558 89
all 12559
imp 12560 89
= 12557 5
imp 12562 89
all 12563
imp 12564 89
imp 3554 12565
imp 12561 12566
+ 7937 1
= 12568 17
imp 12569 89
all 12570
imp 12571 89
= 12568 5
imp 12573 89
all 12574
imp 12575 89
imp 108 12576
imp 12572 12577
all 12578
spec 125 10363 1448
spec 12579 6 12580
spec 12567 10395 12581
= 10363 6
imp 10367 12565
spec 110 10363 1448
spec 12584 6 12585
subst 12184 6 7924 10384 12186
subst 10367 7924 6 12587 10364
mp 12583 12586 12588
mp 12556 12582 12589
= 7 10363
imp 12591 89
all 12592
imp 12593 89
= 721 168
imp 12595 89
all 12596
imp 12597 89
imp 186 3554
imp 12598 12599
spec 3567 193 3568
spec 12600 10395 12601
mp 173 12602 1448
= 193 10395
imp 10394 186
spec 110 193 1448
spec 12605 10395 12606
subst 10398 10395 287 10397 10412
subst 10394 287 10395 12608 10414
mp 12604 12607 12609
mp 12594 12603 12610
mp 12552 12590 12611
mp 12539 12548 12612
intro 12613
gen 12614
gen 12615
mp 324 12534 12616
intro 12617
= 8269 404
imp 12619 89
all 12620
imp 12621 89
* 112 64
= 12623 69
spec 12620 64 1448
* 127 8421
= 12626 1
* 309 5
* 8622 17
= 12629 1571
refl 12628
law 12631
subst 12630 309 17 1448 12632
= 1 12629
spec 9131 1 9132
spec 8657 5 12635
subst 12634 12628 12623 12636 12632
subst 12627 12628 69 12633 12637
mp 12624 12625 12638
intro 12639
mp 12622 1448 12640
intro 12641
gen 12642
mp 312 1448 12643
intro 12644
dne 12645
intro 12646
gen 12647
gen 12648
gen 12649
mp 321 12618 12650
intro 12651
+ 9927 1
= 12653 69
imp 12654 89
all 12655
imp 12656 89
= 287 9927
imp 12658 89
all 12659
imp 12660 89
= 12653 5
imp 12662 89
all 12663
imp 12664 89
imp 12665 300
imp 12661 12666
spec 12290 9927 12291
spec 12667 59 12668
= 51 9927
= 51 1
imp 12671 300
spec 110 51 1448
spec 12672 9927 12673
= 1 9927
refl 9927
law 12676
subst 12675 9927 51 9942 12677
mp 12670 12674 12678
mp 12661 12669 12679
= 12653 148
imp 12681 89
all 12682
imp 12683 89
imp 300 12684
imp 549 12685
= 7289 8622
imp 12687 89
all 12688
imp 12689 89
imp 108 12690
imp 415 12691
all 12692
spec 7304 5 7305
spec 12693 51 12694
spec 12686 1 12695
mp 296 12696 1448
mp 300 12697 1448
mp 12657 12680 12698
intro 12699
intro 12700
gen 12701
gen 12702
mp 308 12652 12703
intro 12704
imp 97 291
spec 175 0 1448
spec 12706 1 12707
mp 97 12708 9406
gen 12709
mp 292 12705 12710
intro 12711
= 51 225
imp 12713 89
all 12714
imp 12715 89
imp 12716 89
imp 223 12717
imp 12718 89
= 51 244
imp 12720 89
all 12721
imp 12722 89
imp 12723 89
imp 242 12724
imp 12725 89
= 51 263
imp 12727 89
all 12728
imp 12729 89
imp 12730 89
imp 261 12731
imp 12732 89
imp 12726 12733
imp 236 12734
all 12735
all 12736
imp 12719 89
imp 12737 12738
imp 12739 89
imp 12740 89
imp 12719 12741
imp 12742 89
imp 12743 89
all 12744
imp 12745 89
spec 284 51 1448
s 9927
= 217 12748
imp 12749 89
all 12750
imp 12751 89
* 1 12748
+ 12753 51
= 51 12754
imp 12755 89
all 12756
imp 12757 89
imp 12758 89
imp 12752 12759
imp 12760 89
* 168 51
s 12762
= 7 12763
imp 12764 89
all 12765
imp 12766 89
* 1 12763
+ 12768 5
= 51 12769
imp 12770 89
all 12771
imp 12772 89
imp 12773 89
imp 12767 12774
imp 12775 89
* 255 51
s 12777
= 254 12778
imp 12779 89
all 12780
imp 12781 89
* 1 12778
+ 12783 252
= 51 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12782 12789
imp 12790 89
imp 12776 12791
imp 236 12792
all 12793
all 12794
imp 12761 89
imp 12795 12796
imp 12797 89
imp 12798 89
imp 12761 12799
imp 12800 89
spec 12744 51 1448
+ 216 0
= 12803 12748
spec 12750 0 1448
= 12803 1
+ 51 51
= 1 12748
= 12748 1
= 1 12807
= 12807 1
+ 51 0
s 12812
= 12813 193
add0 51
law 12815
refl 12813
law 12817
subst 12814 12812 51 12816 12818
addS 51 0
law 12820
subst 12811 12813 216 12819 12821
refl 12807
law 12823
subst 12810 12807 216 12822 12824
= 12748 193
refl 12748
law 12827
subst 12826 9927 51 9942 12828
subst 12809 216 12807 12825 12829
subst 12808 12748 12807 12830 12828
+ 12807 0
add0 12807
law 12833
= 12803 10400
refl 12803
law 12836
subst 12835 216 12807 12825 12837
subst 12806 12832 12807 12834 12838
subst 12806 12807 12748 12831 12839
mp 12804 12805 12840
intro 12841
mp 12752 1448 12842
* 0 12748
+ 12844 51
= 51 12845
spec 12756 0 1448
= 1 12845
= 12845 1
+ 0 51
spec 3 51 1448
= 12845 10395
= 12844 1
* 0 12807
spec 49 12807 1448
= 12844 48
refl 12844
law 12857
subst 12856 12748 12807 12830 12858
subst 12853 12854 0 12855 12859
refl 12845
law 12861
subst 12852 12844 0 12860 12862
subst 12849 12850 51 12851 12863
subst 12848 12845 51 12864 12862
mp 12846 12847 12865
intro 12866
mp 12758 12843 12867
intro 12868
mp 12761 1448 12869
mp 12795 1448 5727
mp 12761 12871 12869
intro 12872
mp 12798 12870 12873
intro 12874
mp 12801 12802 12875
intro 12876
mp 12746 12747 12877
intro 12878
mp 286 12712 12879
intro 12880
spec 3567 1 3568
spec 9400 5 12882
spec 4583 1 4584
mp 108 12884 1448
mp 187 12885 1448
mp 186 12883 12886
mp 204 12887 1448
mp 5708 5709 12888
intro 12889
dne 12890
intro 12891
intro 12892
gen 12893
gen 12894
mp 215 12881 12895
intro 12896
mp 192 11919 1448
spec 1288 1 1448
+ 617 5
= 12900 1
= 1 133
refl 135
law 12903
subst 12902 135 17 1448 12904
subst 1552 17 135 12905 1554
= 12900 128
+ 51 5464
+ 112 193
+ 127 6
= 1 12910
= 12910 1
+ 112 287
+ 127 7924
= 12914 1
+ 51 113
+ 51 5268
= 12917 287
spec 8162 1 8163
refl 12916
law 12920
subst 12918 113 5464 12919 12921
+ 127 287
+ 51 128
= 12923 12924
spec 8174 51 8175
spec 12925 1 12926
subst 12915 12916 12908 12922 12927
= 12910 128
refl 12909
law 12930
subst 12929 193 287 10414 12931
subst 12912 12913 12908 12928 12932
subst 12911 12909 12908 12933 12931
+ 8566 1
+ 7905 5
= 12936 1
+ 7905 1
= 12938 12924
spec 9805 112 9806
spec 12939 1 12940
subst 12937 12916 12908 12922 12941
= 12900 13
refl 721
law 12944
subst 12943 354 8566 8792 12945
subst 12901 12935 12908 12942 12946
subst 12901 12908 12909 12934 12947
subst 12907 193 5 11158 12948
subst 12901 135 17 12906 12949
mp 1245 12899 12950
intro 12951
mp 1290 1448 12952
intro 12953
gen 12954
mp 196 12898 12955
intro 12956
dne 12957
mp 1248 1448 12958
intro 12959
= 112 113
= 1 8778
refl 10370
law 12963
subst 12962 10370 17 10776 12964
subst 12961 0 1 11922 12965
subst 1558 25 5 1448 12966
mp 37 1448 12967
intro 12968
dne 12969
mp 1248 1448 12970
intro 12971
mp 192 12960 12972
intro 12973
dne 12974
mp 1248 1448 12975
intro 12976
gen 12977
mp 107 1448 12978
intro 12979
dne 12980
intro 12981
intro 12982
gen 12983
gen 12984
mp 211 12897 12985
intro 12986
imp 186 89
= 8 168
imp 12989 89
all 12990
imp 12991 89
imp 12988 12992
all 12993
imp 206 12994
all 12995
imp 97 89
imp 12997 12256
all 12998
ind 206
mp 97 1448 9406
intro 13001
dne 13002
intro 13003
gen 13004
mp 12999 13000 13005
= 25 354
imp 13007 89
all 13008
imp 13009 89
spec 175 1 1448
spec 174 17 13011
imp 12317 419
spec 13013 1 1448
= 618 6
imp 13015 89
all 13016
imp 13017 89
imp 691 13018
spec 175 17 1448
spec 13019 1 13020
mp 121 13021 1448
subst 3564 193 5 11158 13022
mp 1248 1448 13023
intro 13024
mp 343 13014 13025
mp 335 13012 13026
subst 12313 193 5 11158 13027
mp 13010 1448 13028
intro 13029
gen 13030
mp 196 12898 13031
intro 13032
dne 13033
mp 12992 1448 13034
intro 13035
spec 97 6 1448
subst 12239 0 1 11922 13037
mp 12992 1448 13038
intro 13039
mp 192 13036 13040
intro 13041
dne 13042
intro 13043
gen 13044
intro 13045
gen 13046
mp 12996 13006 13047
mp 207 12987 13048
intro 13049
= 193 0
imp 13051 89
= 6 193
imp 13053 89
all 13054
imp 13055 89
imp 13052 13056
imp 198 13057
all 13058
= 0 0
imp 13060 89
= 0 193
imp 13062 89
all 13063
imp 13064 89
imp 13061 13065
ind 198
mp 13060 1448 2407
intro 13068
dne 13069
intro 13070
mp 13066 13067 13071
= 193 193
spec 13054 1 1448
refl 193
law 13075
mp 13073 13074 13076
intro 13077
intro 13078
intro 13079
gen 13080
mp 13059 13072 13081
mp 199 13050 13082
intro 13083
mp 186 12883 1448
spec 110 1 1448
spec 109 5 13086
subst 3291 5 1 1448 3293
mp 3009 13087 13088
mp 204 13085 13089
mp 5708 5709 13090
intro 13091
intro 13092
gen 13093
gen 13094
mp 190 13084 13095
intro 13096
nz 1
law 13098
+ 5 193
= 13100 10368
+ 1 6
= 13102 10400
= 6 0
imp 13103 13104
+ 1 168
= 13106 13
= 168 5
imp 13107 13108
all 13109
spec 46 193 1448
spec 13110 0 13111
spec 13105 5 13112
+ 17 6
= 13114 1
= 1 10370
refl 10368
law 13117
subst 13116 10368 5 10374 13118
subst 10346 5 10368 13119 1448
+ 17 7924
= 13121 1
+ 17 287
= 13123 10356
spec 8015 51 8016
spec 13124 1 13125
subst 13122 9258 10343 10354 13126
= 13114 25
refl 13100
law 13129
subst 13128 193 287 10414 13130
subst 13115 9257 10343 13127 13131
subst 13115 10343 7 10389 13132
subst 13115 7 10368 13120 13133
mp 13101 13113 13134
mp 13051 13099 13135
mp 89 1448 13136
intro 13137
gen 13138
mp 179 1448 13139
intro 13140
dne 13141
intro 13142
gen 13143
mp 182 13097 13144
intro 13145
spec 12596 1 1448
+ 354 5
= 13148 193
= 1 135
refl 25
law 13151
subst 13150 25 5 1448 13152
subst 3291 5 25 13153 3293
= 13148 1
+ 51 42
s 25
s 135
= 1 13158
= 13158 1
+ 42 51
+ 5 112
+ 13162 51
= 13163 1
+ 1 10347
spec 9259 17 9261
+ 1 10365
+ 5 8774
= 13168 8
refl 13167
law 13170
subst 13169 10365 10347 10771 13171
+ 13162 1
= 13173 8013
spec 22 17 7705
spec 13174 51 13175
subst 13164 13167 13165 13172 13176
subst 13164 13165 13156 13166 13177
s 42
= 1 13163
+ 42 0
s 13181
+ 13162 0
s 13183
= 13184 193
add0 42
law 13186
refl 13182
law 13188
subst 13185 13181 42 13187 13189
addS 42 0
law 13191
subst 13164 13182 13179 13190 13192
refl 13161
law 13194
subst 13180 13161 13179 13193 13195
= 13158 193
spec 5465 1 5466
refl 13157
law 13199
subst 13197 25 42 13198 13200
subst 13160 13179 13161 13196 13201
subst 13160 13161 13156 13178 13202
subst 13159 13157 13156 13203 13200
+ 8566 5
= 13205 1
+ 51 135
= 13207 287
refl 10356
law 13209
subst 13208 25 42 13198 13210
= 12935 12916
spec 9805 17 9806
spec 13212 1 13213
subst 13206 10356 13156 13211 13214
= 13148 13
refl 169
law 13217
subst 13216 168 10347 10786 13218
subst 13155 10355 13156 13215 13219
subst 13155 13156 13157 13204 13220
subst 13149 25 5 13154 13221
mp 170 13147 13222
intro 13223
mp 12598 1448 13224
intro 13225
gen 13226
mp 107 1448 13227
intro 13228
dne 13229
intro 13230
gen 13231
gen 13232
mp 176 13146 13233
intro 13234
spec 130 1 1448
+ 113 5
= 13237 18
= 8489 113
= 5268 112
imp 13239 13240
= 5137 8
= 5136 5
imp 13242 13243
all 13244
spec 40 113 1448
spec 13245 17 13246
spec 13241 5 13247
+ 5268 17
= 13249 1
+ 1 13162
+ 133 5
= 1 13252
= 13252 1
+ 17 127
+ 13255 5
= 13256 1
+ 5 5464
spec 32 112 8031
+ 17 5268
= 13260 25
refl 8013
law 13262
subst 13261 113 5464 12919 13263
+ 13255 1
+ 17 128
= 13265 13266
spec 7662 112 7663
spec 13267 1 13268
subst 13257 8013 13258 13264 13269
subst 13257 13258 13251 13259 13270
= 13252 13
spec 8162 5 8163
refl 159
law 13274
subst 13272 135 13162 13273 13275
subst 13254 13173 13251 13271 13276
subst 13253 159 13251 13277 13275
+ 5464 5
+ 5 127
+ 13280 17
= 13281 1
+ 1 135
+ 5 133
= 13284 8
refl 13283
law 13286
subst 13285 135 13162 13273 13287
+ 13280 1
= 13289 8183
spec 22 112 7705
spec 13290 5 13291
subst 13282 13283 13251 13288 13292
= 13249 42
refl 13237
law 13295
subst 13294 113 5464 12919 13296
subst 13250 13279 13251 13293 13297
subst 13250 13251 159 13278 13298
subst 13250 159 18 1448 13299
mp 13238 13248 13300
mp 114 13236 13301
intro 13302
mp 132 1448 13303
intro 13304
gen 13305
mp 162 1448 13306
intro 13307
dne 13308
intro 13309
gen 13310
gen 13311
gen 13312
mp 167 13235 13313
intro 13314
* 420 112
+ 13316 1
= 13317 146
imp 13318 89
all 13319
imp 13320 89
* 568 127
+ 13322 1
= 13323 13316
imp 13324 89
all 13325
imp 13326 89
+ 8397 8269
+ 13316 13328
= 13329 146
spec 13325 13328 1448
+ 8422 64
+ 13322 13332
= 13333 8915
= 1 7549
refl 531
law 13336
subst 13335 531 127 1448 13337
subst 1560 127 531 13338 1562
* 7549 5
+ 8422 13340
+ 13322 13341
* 7549 1
= 13342 13343
= 1 5268
refl 113
law 13346
subst 13345 113 17 1448 13347
subst 1552 17 113 13348 1554
= 13342 1
+ 8397 8537
+ 2576 13351
+ 64 13352
* 531 113
* 7549 5268
= 1 13355
= 13355 1
+ 5 420
* 13358 5464
+ 17 568
* 13360 13280
= 13361 1
+ 64 8397
+ 2576 8537
+ 13363 13364
+ 8421 8422
* 127 568
+ 7605 13367
+ 13366 13368
= 13369 1
+ 8397 13364
+ 64 13371
+ 8422 13368
+ 8421 13373
= 13374 8440
+ 8422 7632
+ 7605 9790
= 13376 13377
spec 10830 2576 10831
spec 13378 8537 13379
refl 13372
law 13381
subst 13375 13371 13352 13380 13382
+ 13366 1
+ 8421 9790
= 13384 13385
spec 8557 8397 8558
spec 13386 13364 13387
subst 13370 13372 13353 13383 13388
* 5 5464
* 420 5464
+ 13390 13391
* 17 13280
* 568 13280
+ 13393 13394
= 13395 1
+ 13363 13391
+ 13366 13394
= 13398 13384
= 13394 1
+ 7921 13316
+ 8242 13322
= 13402 1
+ 2576 13316
+ 7605 13322
= 13405 7632
spec 8249 112 8250
refl 13404
law 13408
subst 13406 13316 8537 13407 13409
+ 1 13322
= 13402 13411
refl 13401
law 13413
subst 13412 7921 2576 8251 13414
subst 13403 13404 13364 13410 13415
* 568 8
+ 8242 8248
= 13417 13418
* 575 8
* 575 5
+ 13421 10974
= 13420 13422
all 13423
spec 74 420 1448
spec 13424 1 13425
spec 13419 112 13426
subst 13400 13401 13364 13416 13427
refl 13397
law 13429
subst 13399 13391 13364 13428 13430
+ 1 13394
= 13395 13432
= 13393 1
+ 59 8397
+ 69 8422
= 13436 10650
refl 13435
law 13438
subst 13437 59 64 1574 13439
spec 7773 1 7774
spec 72 112 13441
subst 13434 13435 13363 13440 13442
refl 13392
law 13444
subst 13433 13390 13363 13443 13445
subst 13396 13397 13365 13431 13446
* 13360 1
+ 70 8248
= 13448 13449
* 135 1
+ 309 59
= 13451 13452
all 13453
spec 80 5 1448
spec 13454 420 13455
spec 13450 5464 13456
subst 13362 13392 13365 13447 13457
subst 13362 13365 13353 13389 13458
* 13358 113
* 13360 5268
= 13461 13448
refl 13460
law 13463
subst 13462 113 5464 12919 13464
* 1 5268
= 13355 13466
spec 7867 5 7868
refl 13354
law 13469
subst 13467 531 13358 13468 13470
subst 13357 13460 13359 13465 13471
subst 13357 13359 13353 13459 13472
subst 13356 13354 13353 13473 13470
+ 2576 8397
+ 64 13475
+ 8537 13476
+ 7605 8422
+ 8421 13478
+ 13367 13479
= 13480 1
+ 8537 13475
+ 64 13482
+ 13367 13478
+ 8421 13484
= 13485 8440
= 13484 1
+ 8537 8397
+ 2576 13488
+ 13367 8422
+ 7605 13490
= 13491 7632
+ 13367 1
+ 1 13367
= 13493 13494
spec 15 8537 1448
spec 13495 8397 13496
refl 13489
law 13498
subst 13492 13488 13351 13497 13499
+ 13367 7632
+ 7605 13493
= 13501 13502
* 420 575
+ 13504 8
+ 13504 1
+ 5 13506
= 13505 13507
all 13508
spec 34 8537 1448
spec 13509 2576 13510
spec 13503 8397 13511
subst 13487 13489 13352 13500 13512
refl 13483
law 13514
subst 13486 13482 13352 13513 13515
+ 13367 8440
+ 8421 13493
= 13517 13518
spec 13509 64 13510
spec 13519 13475 13520
subst 13481 13483 13353 13516 13521
* 531 1
+ 8397 13523
+ 8537 13524
+ 13367 13341
= 13526 13493
= 13341 1
+ 64 2576
+ 8397 13529
+ 8421 7605
+ 8422 13531
= 13532 1
+ 8397 2576
+ 64 13534
+ 8422 7605
+ 8421 13536
= 13537 8440
spec 10651 2576 10652
refl 13535
law 13540
subst 13538 13534 13475 13539 13541
+ 8422 8440
= 13543 13385
spec 10830 64 10831
spec 13544 2576 13545
subst 13533 13535 13476 13542 13546
= 13341 9790
= 13340 1
* 13358 1
* 13360 5
= 13551 1
+ 59 7921
+ 69 8242
= 13554 1
+ 64 7921
+ 8421 8242
= 13557 8440
refl 13556
law 13559
subst 13558 7921 2576 8251 13560
= 13554 8255
refl 13553
law 13563
subst 13562 59 64 1574 13564
subst 13555 13556 13529 13561 13565
spec 13450 1 13456
subst 13552 13553 13529 13566 13567
= 13340 64
refl 13523
law 13570
subst 13569 531 13358 13468 13571
subst 13549 13550 13529 13568 13572
refl 13524
law 13574
subst 13548 13523 13529 13573 13575
subst 13528 13530 13476 13547 13576
refl 13525
law 13578
subst 13527 13524 13476 13577 13579
+ 1 13341
= 13342 13581
+ 13316 13524
refl 13583
law 13584
subst 13582 13316 8537 13407 13585
subst 13350 13525 13477 13580 13586
subst 13350 13477 13353 13522 13587
subst 13350 13353 13354 13474 13588
subst 13344 113 17 13349 13589
subst 13334 531 127 13339 13590
mp 13330 13331 13591
intro 13592
mp 13327 1448 13593
intro 13594
gen 13595
mp 116 1448 13596
intro 13597
dne 13598
mp 13321 1448 13599
intro 13600
gen 13601
mp 131 1448 13602
intro 13603
dne 13604
intro 13605
intro 13606
gen 13607
gen 13608
gen 13609
gen 13610
mp 158 13315 13611
intro 13612
+ 1158 1
= 13614 133
imp 13615 89
all 13616
imp 13617 89
+ 1687 1
= 13619 1158
imp 13620 89
all 13621
imp 13622 89
+ 1158 8
= 13624 133
spec 13621 8 1448
+ 1687 18
= 13627 5464
+ 7549 1
= 13627 13629
= 13627 1
+ 112 420
+ 5 13632
+ 1 13633
+ 531 113
+ 7549 5268
= 1 13636
= 13636 1
+ 13358 5464
+ 13360 13280
= 13640 1
+ 1 13632
+ 5 13642
spec 32 13632 8031
+ 420 5464
+ 5 13645
+ 568 13280
+ 17 13647
= 13648 25
= 13647 1
+ 1 1158
+ 5 1687
= 13652 8
spec 7867 112 7868
refl 13651
law 13655
subst 13653 1158 13632 13654 13656
+ 568 8
+ 5 1011
= 13658 13659
+ 575 8
+ 5 1590
= 13661 13662
all 13663
spec 34 420 1448
spec 13664 1 13665
spec 13660 112 13666
subst 13650 13651 13642 13657 13667
refl 13646
law 13669
subst 13649 13645 13642 13668 13670
+ 13360 1
+ 17 1011
= 13672 13673
spec 7662 420 7663
spec 13674 5464 13675
subst 13641 13646 13643 13671 13676
subst 13641 13643 13634 13644 13677
+ 13358 113
+ 13360 5268
= 13680 13672
refl 13679
law 13682
subst 13681 113 5464 12919 13683
+ 1 5268
= 13636 13685
refl 13635
law 13687
subst 13686 531 13358 13468 13688
subst 13638 13679 13639 13684 13689
subst 13638 13639 13634 13678 13690
subst 13637 13635 13634 13691 13688
+ 13632 13
+ 127 568
+ 13694 7714
= 13695 1
+ 1 13358
+ 112 13697
+ 5 13360
+ 127 13699
= 13700 1
+ 112 13358
+ 1 13702
+ 127 13360
+ 5 13704
= 13705 8
+ 127 25
= 13707 13266
spec 8174 5 8175
spec 13708 420 13709
refl 13703
law 13711
subst 13706 13702 13633 13710 13712
spec 8184 13358 8185
subst 13701 13703 13634 13713 13714
+ 420 13
+ 112 13716
+ 568 7714
+ 127 13718
= 13719 128
= 13718 1
+ 1 531
+ 5 7549
= 13723 8
refl 13722
law 13725
subst 13724 531 13358 13468 13726
spec 13660 5 13666
subst 13721 13722 13697 13727 13728
refl 13717
law 13730
subst 13720 13716 13697 13729 13731
+ 13694 1
+ 127 1011
= 13733 13734
+ 531 1
= 13736 8171
all 13737
spec 23 112 1448
spec 13738 420 13739
spec 13735 13 13740
subst 13696 13717 13698 13732 13741
subst 13696 13698 13634 13715 13742
+ 13632 8
+ 13694 18
= 13745 13733
refl 13744
law 13747
subst 13746 8 13 7973 13748
+ 1 18
= 13627 13750
refl 13624
law 13752
subst 13751 1158 13632 13654 13753
subst 13631 13744 13693 13749 13754
subst 13631 13693 13634 13743 13755
subst 13631 13634 13635 13692 13756
subst 13630 113 17 13349 13757
subst 13628 531 127 13339 13758
mp 13625 13626 13759
intro 13760
mp 13623 1448 13761
intro 13762
gen 13763
mp 116 1448 13764
intro 13765
dne 13766
mp 13618 1448 13767
intro 13768
gen 13769
mp 131 1448 13770
intro 13771
dne 13772
intro 13773
intro 13774
gen 13775
gen 13776
gen 13777
gen 13778
mp 145 13613 13779
intro 13780
= 8182 17
spec 12510 8 1448
+ 420 18
= 13784 1
= 13784 13
= 1 5136
subst 13787 5268 112 1448 5275
refl 112
law 13789
subst 9593 112 5268 13788 13790
+ 1 13280
+ 5136 5
= 1 13793
= 13793 1
+ 5461 5
= 13796 1
+ 5 2782
spec 32 127 8031
+ 17 531
= 13800 25
spec 7938 1 7939
refl 8183
law 13803
subst 13801 128 2782 13802 13804
+ 5461 1
+ 17 5185
= 13806 13807
spec 7662 127 7663
spec 13808 1 13809
subst 13797 8183 13798 13805 13810
subst 13797 13798 13792 13799 13811
= 13793 13
spec 7938 5 7939
refl 8489
law 13815
subst 13813 5268 13280 13814 13816
subst 13795 13289 13792 13812 13817
subst 13794 8489 13792 13818 13816
+ 127 13
+ 420 7714
= 13821 1
+ 5 5136
= 13823 8
refl 13685
law 13825
subst 13824 5268 13280 13814 13826
all 13660
spec 34 127 1448
spec 13828 1 13829
spec 8173 5 13830
subst 13822 13685 13792 13827 13831
= 13784 5185
refl 8182
law 13834
subst 13833 8 13 7973 13835
subst 13785 13820 13792 13832 13836
subst 13785 13792 8489 13819 13837
subst 13786 5268 112 13791 13838
subst 13785 113 17 13349 13839
mp 13782 13783 13840
intro 13841
mp 12512 1448 13842
intro 13843
gen 13844
mp 116 1448 13845
intro 13846
dne 13847
mp 7225 1448 13848
intro 13849
gen 13850
mp 116 1448 13851
intro 13852
dne 13853
intro 13854
intro 13855
gen 13856
gen 13857
gen 13858
mp 126 13781 13859
intro 13860
= 10368 1
spec 106 0 1448
= 10370 1
subst 13864 5 1 1448 10374
mp 13862 13863 13865
intro 13866
intro 13867
gen 13868
gen 13869
mp 111 13861 13870
intro 13871
= 10395 193
spec 100 51 1448
= 1 6
subst 13875 193 287 10414 13076
subst 10399 287 193 13876 10397
mp 13873 13874 13877
intro 13878
gen 13879
mp 103 13872 13880
intro 13881
spec 95 1 1448
spec 3 1 1448
mp 3 13883 13884
intro 13885
gen 13886
mp 98 13882 13887
intro 13888
= 10400 1
spec 90 0 1448
mp 13890 13891 10404
intro 13892
gen 13893
mp 93 13889 13894
intro 13895
* 69 193
* 5 193
* 17 13898
= 13897 13899
imp 84 13900
all 13901
* 5 1569
= 1575 13903
ind 84
* 5 0
* 17 0
= 13907 70
= 1 13906
mul0 1
law 13910
refl 1569
law 13912
subst 13909 1569 0 13911 13913
refl 13906
law 13915
subst 13908 0 1569 13914 13916
= 1 13907
mul0 5
law 13919
subst 13918 13906 0 13920 13916
subst 1510 13906 13903 13917 13921
mul0 59
law 13923
subst 1565 0 13903 13922 13924
mp 13904 13905 13925
* 404 6
= 13927 1
+ 82 69
* 404 5
+ 13930 404
= 13931 1
+ 83 69
+ 11081 404
= 13934 1
+ 59 5
* 17 13936
+ 69 17
* 112 13938
= 13939 309
* 17 6
= 1 13941
mulS 5 1
law 13943
refl 13898
law 13945
subst 13942 13898 13936 13944 13946
refl 13937
law 13948
subst 13940 13936 13898 13947 13949
= 1 13939
+ 69 1
* 112 13952
+ 11081 309
= 13953 13954
spec 8625 59 8626
spec 13955 5 13956
subst 13951 13937 13933 13957 13949
subst 13935 13937 13899 13950 13958
= 13931 10152
refl 13929
law 13961
subst 13960 82 83 1448 13962
subst 13932 13933 13899 13959 13963
mulS 69 1
law 13965
subst 13928 13929 13899 13964 13966
intro 13967
gen 13968
mp 13902 13926 13969
gen 13970
gen 13971
mp 87 13896 13972
intro 13973
+ 112 17
* 13975 5
= 13976 1
* 1 18
* 5 13975
= 13979 1
+ 1571 64
+ 8397 8421
= 13982 1
+ 70 64
+ 148 8421
+ 148 1
= 13985 13986
spec 66 1 1448
spec 65 5 13988
refl 13984
law 13990
subst 13987 64 59 13989 13991
+ 1 8421
= 13982 13993
spec 65 17 13988
refl 13981
law 13996
subst 13994 1571 70 13995 13997
subst 13983 13984 77 13992 13998
* 5 113
+ 8397 59
= 14000 14001
spec 73 17 7810
spec 14002 5 14003
subst 13980 13981 77 13999 14004
* 13975 1
* 1 13975
= 14006 14007
spec 66 18 1448
spec 14008 1 14009
subst 13977 13978 77 14005 14010
gen 14011
gen 14012
gen 14013
mp 81 13974 14014
intro 14015
* 17 13100
* 17 193
+ 69 14018
= 14017 14019
imp 72 14020
all 14021
* 5 10400
+ 59 13906
= 14023 14024
ind 72
* 17 10368
= 14027 1
= 69 1
+ 59 0
+ 69 0
= 14031 13952
refl 14030
law 14033
subst 14032 0 13906 13921 14034
= 1 14031
add0 59
law 14037
subst 14036 14030 59 14038 14034
subst 14029 14030 14024 14035 14039
= 14027 70
refl 14023
law 14042
subst 14041 10400 1 10404 14043
subst 14028 59 14024 14040 14044
mp 14025 14026 14045
* 112 13114
= 14047 1
* 17 9
s 18
* 112 14050
= 14051 1
+ 68 17
* 112 18
+ 14054 112
= 14055 1
+ 71 17
+ 404 148
+ 14058 112
= 14059 1
+ 70 17
+ 69 14061
+ 148 112
+ 404 14063
+ 404 1
= 14064 14065
* 112 6
= 1 14067
mulS 17 1
law 14069
refl 14018
law 14071
subst 14068 14018 14061 14070 14072
refl 14062
law 14074
subst 14066 14061 14018 14073 14075
+ 14058 1
+ 404 13986
= 14077 14078
+ 2456 5
+ 14080 1
+ 2456 8
= 14081 14082
all 14083
spec 23 69 1448
spec 14084 70 14085
spec 14079 17 14086
subst 14060 14062 14019 14076 14087
= 14055 5464
refl 14053
law 14090
subst 14089 68 71 1448 14091
subst 14056 14057 14019 14088 14092
mulS 17 8
law 14094
subst 14052 14053 14019 14093 14095
= 14047 309
addS 5 1
law 14098
refl 14017
law 14100
subst 14097 13100 9 14099 14101
subst 14048 14049 14019 14096 14102
intro 14103
gen 14104
mp 14022 14046 14105
gen 14106
gen 14107
mp 75 14016 14108
intro 14109
= 13898 11942
imp 65 14111
all 14112
= 1569 48
ind 65
= 13906 1
* 0 5
= 1 14117
spec 49 1 1448
refl 48
law 14120
subst 14118 48 0 14119 14121
subst 14116 0 48 14122 13911
mp 14114 14115 14123
= 13941 1
= 13938 1
+ 64 5
= 1 4599
spec 62 1 1448
spec 61 5 14129
refl 11942
law 14131
subst 14128 11942 14127 14130 14132
= 13938 42
refl 13936
law 14135
subst 14134 59 64 1448 14136
subst 14126 14127 11942 14133 14137
subst 14125 13936 11942 14138 13944
intro 14139
gen 14140
mp 14113 14124 14141
gen 14142
mp 67 14110 14143
intro 14144
* 6 193
+ 13898 193
= 14146 14147
imp 61 14148
all 14149
+ 1569 0
= 12065 14151
ind 61
= 12069 1
+ 13906 0
= 1 14155
add0 1569
law 14157
refl 14151
law 14159
subst 14156 14151 1569 14158 14160
subst 1510 1569 14151 14161 13914
subst 14154 0 14151 14162 12073
mp 14152 14153 14163
* 168 6
= 14165 1
+ 252 168
= 14167 1
+ 60 6
+ 69 5
+ 14170 168
= 14171 1
+ 60 5
s 14173
+ 14170 17
s 14175
= 14176 1
+ 13936 1
s 14178
+ 13938 5
s 14180
= 14181 1
+ 13936 193
+ 13938 6
= 14184 13102
refl 14183
law 14186
subst 14185 13936 13898 13947 14187
= 1 14184
addS 13936 1
law 14190
subst 14189 14183 14179 14191 14187
subst 14182 14183 14147 14188 14192
= 14176 193
+ 14170 1
+ 13952 5
= 14195 14196
+ 501 1
+ 14065 5
= 14198 14199
all 14200
spec 29 59 1448
spec 14201 1 14202
spec 14197 5 14203
refl 14174
law 14205
subst 14194 14173 14178 14204 14206
subst 14177 14179 14147 14193 14207
addS 60 5
law 14209
subst 14172 14174 14147 14208 14210
= 14167 13106
subst 14212 58 60 1448 12193
subst 14168 14169 14147 14211 14213
mulS 6 1
law 14215
subst 14166 12191 14147 14214 14216
intro 14217
gen 14218
mp 14150 14164 14219
gen 14220
mp 63 14145 14221
intro 14222
* 51 193
= 14224 193
imp 56 14225
all 14226
* 51 0
= 14228 0
ind 56
mul0 51
law 14231
mp 14229 14230 14232
* 51 6
= 14234 1
+ 55 51
+ 218 51
= 14237 1
+ 55 0
s 14239
+ 218 0
s 14241
= 14242 1
s 55
= 219 193
refl 14244
law 14246
subst 14245 55 1 1448 14247
= 14242 193
add0 55
law 14250
refl 14240
law 14252
subst 14249 14239 55 14251 14253
subst 14243 14244 193 14248 14254
addS 55 0
law 14256
subst 14238 14240 193 14255 14257
mulS 51 1
law 14259
subst 14235 14236 193 14258 14260
intro 14261
gen 14262
mp 14227 14233 14263
mp 57 14223 14264
intro 14265
= 7756 1
+ 1569 1
+ 13906 5
= 14269 1
= 14269 13
refl 14268
law 14272
subst 14271 1569 0 13911 14273
subst 14270 2 1 13884 14274
mulS 1 0
law 14276
subst 14267 14268 1 14275 14277
gen 14278
mp 54 14266 14279
intro 14280
* 0 193
= 14282 0
imp 49 14283
all 14284
* 0 0
= 14286 0
ind 49
mul0 0
law 14289
mp 14287 14288 14290
* 0 6
= 14292 1
+ 48 0
+ 14117 0
= 14295 1
add0 48
law 14297
subst 14296 48 0 1448 14298
mulS 0 1
law 14300
subst 14293 14294 0 14299 14301
intro 14302
gen 14303
mp 14285 14291 14304
mp 50 14281 14305
intro 14306
= 113 25
imp 14308 3152
= 128 8
= 127 5
imp 14310 14311
all 14312
spec 40 17 1448
spec 14313 5 14314
spec 14309 1 14315
= 135 1
= 13162 1
spec 14 5 10396
subst 14318 13 8 14319 1448
subst 14317 42 8 14320 13198
mp 36 14316 14321
intro 14322
gen 14323
gen 14324
gen 14325
mp 47 14307 14326
intro 14327
+ 17 193
= 14329 13100
imp 14330 37
imp 38 14331
all 14332
= 10368 10400
imp 14334 104
ind 38
subst 13864 10400 1 10404 1448
subst 3008 10368 1 14337 13119
intro 14338
mp 14335 14336 14339
= 13157 9
inj 25 8
law 14342
+ 112 6
= 14344 1
subst 14345 13100 9 14099 1448
= 1 14344
addS 17 1
law 14348
refl 14329
law 14350
subst 14347 14329 13157 14349 14351
subst 13160 14329 9 14346 14352
mp 14341 14343 14353
mp 36 1448 14354
intro 14355
intro 14356
gen 14357
mp 14333 14340 14358
gen 14359
gen 14360
mp 41 14328 14361
intro 14362
+ 112 18
= 14364 1
+ 13975 5
= 14366 1
+ 7714 1
+ 17 112
+ 14369 1
= 14370 8467
spec 7662 17 7663
spec 14371 1 14372
= 14366 13
spec 5465 5 5466
refl 19
law 14376
subst 14374 18 7714 14375 14377
subst 14367 14368 31 14373 14378
= 1 14366
+ 13975 1
= 14381 8466
spec 8491 5 8492
spec 14382 1 14383
subst 14380 19 20 14384 14377
subst 14365 19 31 14379 14385
gen 14386
gen 14387
gen 14388
mp 35 14363 14389
intro 14390
+ 17 13
+ 135 17
= 1 14393
spec 8491 1 8492
spec 7661 5 14395
refl 26
law 14397
subst 14394 26 14392 14396 14398
= 14364 113
refl 20
law 14401
subst 14400 8 13 7973 14402
subst 14365 14392 26 14399 14403
subst 14367 20 26 14404 14384
gen 14405
gen 14406
gen 14407
mp 30 14391 14408
intro 14409
+ 18 193
+ 17 13100
= 14411 14412
imp 21 14413
all 14414
+ 8 0
+ 5 10400
= 14416 14417
ind 21
+ 18 0
= 14420 1
= 18 25
= 1 10368
refl 10400
law 14424
subst 14423 10400 1 10404 14425
refl 8
law 14427
subst 14422 1 10400 14426 14428
add0 8
law 14430
subst 14421 8 14417 14429 14431
mp 14418 14419 14432
+ 13975 6
= 14434 1
s 19
s 14366
= 14437 1
s 20
s 14364
= 14440 1
+ 17 9
+ 112 14050
= 14443 113
= 1 13114
subst 14445 13100 9 14099 13130
refl 14442
law 14447
subst 14444 9 13100 14446 14448
= 1 14443
addS 17 8
law 14451
subst 14450 14442 14439 14452 14448
subst 14441 14442 14412 14449 14453
= 14437 193
refl 14436
law 14456
subst 14455 19 20 1448 14457
subst 14438 14439 14412 14454 14458
addS 18 1
law 14460
subst 14435 14436 14412 14459 14461
intro 14462
gen 14463
mp 14415 14433 14464
gen 14465
gen 14466
mp 24 14410 14467
intro 14468
= 13100 10338
imp 14 14470
all 14471
= 10400 2
ind 14
+ 0 5
= 1 14475
refl 2
law 14477
subst 14476 2 1 13884 14478
subst 13862 1 2 14479 10404
mp 14473 14474 14480
= 14050 1
s 13
= 1 10341
spec 11 1 1448
spec 10 5 14485
subst 14484 10338 14483 14486 10416
= 14050 193
refl 9
law 14489
subst 14488 8 13 1448 14490
subst 14482 14483 10338 14487 14491
subst 13115 9 10338 14492 14099
intro 14493
gen 14494
mp 14472 14481 14495
gen 14496
mp 16 14469 14497
intro 14498
+ 6 193
s 13100
= 14500 14501
imp 10 14502
all 14503
+ 193 0
= 14505 10401
ind 10
+ 6 0
= 14508 1
subst 13053 1 10400 14426 13076
add0 193
law 14511
subst 14509 193 10401 14510 14512
mp 14506 14507 14513
+ 168 6
= 14515 1
s 7
s 10344
= 14518 1
s 9
s 14050
= 14521 193
refl 14520
law 14523
subst 14522 9 13100 14446 14524
= 14518 193
refl 14517
law 14527
subst 14526 7 9 1448 14528
subst 14519 14520 14501 14525 14529
addS 6 1
law 14531
subst 14516 14517 14501 14530 14532
intro 14533
gen 14534
mp 14504 14514 14535
gen 14536
mp 12 14499 14537
intro 14538
+ 0 193
= 14540 193
imp 3 14541
all 14542
+ 0 0
= 14544 0
ind 3
add0 0
law 14547
mp 14545 14546 14548
+ 0 6
= 14550 1
s 2
s 14475
= 14553 193
refl 14552
law 14555
subst 14554 2 1 1448 14556
addS 0 1
law 14558
subst 14551 14552 193 14557 14559
intro 14560
gen 14561
mp 14543 14549 14562
mp 4 14539 14563"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 6
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 2
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 6 result8
    (link Peanis.Theory.pa target part8.rest 2 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ n0) + n3) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n1 + n3) = n0) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n1) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ n0) + n3) = n1)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n1 + n3) = n0) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n1)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n1) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n1) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2))))))) :=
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
