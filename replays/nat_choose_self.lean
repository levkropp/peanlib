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
= 3 0
bot
imp 4 5
all 6
imp 7 5
z
= 2 9
imp 8 10
+ 0 2
= 12 0
imp 13 5
all 14
imp 15 5
v n5
v n3
+ 17 18
= 19 17
s 9
s 21
+ 22 2
v n1
* 21 24
s 25
= 23 26
imp 27 5
all 28
imp 29 5
* 2 26
+ 31 21
= 0 32
imp 33 5
all 34
imp 35 5
imp 36 5
imp 30 37
imp 38 5
v n10
= 3 40
imp 41 5
all 42
imp 43 5
s 24
+ 45 2
* 1 18
s 47
= 46 48
imp 49 5
all 50
imp 51 5
v n4
* 2 48
+ 54 24
= 53 55
imp 56 5
all 57
imp 58 5
imp 59 5
imp 52 60
imp 61 5
* 1 24
s 63
+ 64 2
s 1
* 66 18
s 67
= 65 68
imp 69 5
all 70
imp 71 5
* 2 68
+ 73 63
= 53 74
imp 75 5
all 76
imp 77 5
imp 78 5
imp 72 79
imp 80 5
imp 62 81
imp 44 82
all 83
all 84
s 17
+ 86 2
v n8
s 88
* 89 24
s 90
= 87 91
imp 92 5
all 93
imp 94 5
* 2 91
+ 96 17
= 0 97
imp 98 5
all 99
imp 100 5
imp 101 5
imp 95 102
imp 103 5
imp 104 5
imp 85 105
imp 106 5
imp 107 5
imp 39 108
imp 109 5
imp 110 5
all 111
imp 112 5
imp 113 5
all 114
imp 115 5
s 53
+ 117 2
= 118 91
imp 119 5
all 120
imp 121 5
+ 96 53
= 0 123
imp 124 5
all 125
imp 126 5
imp 127 5
imp 122 128
imp 129 5
imp 130 5
imp 85 131
imp 132 5
imp 133 5
imp 39 134
imp 135 5
imp 136 5
all 137
imp 138 5
imp 139 5
all 140
imp 141 5
= 3 88
imp 143 5
all 144
imp 145 5
imp 146 82
all 147
all 148
s 18
+ 150 2
v n6
s 152
* 153 24
s 154
= 151 155
imp 156 5
all 157
imp 158 5
* 2 155
+ 160 18
= 0 161
imp 162 5
all 163
imp 164 5
imp 165 5
imp 159 166
imp 167 5
imp 168 5
imp 149 169
imp 170 5
imp 171 5
imp 39 172
imp 173 5
imp 174 5
all 175
imp 176 5
imp 177 5
all 178
imp 179 5
* 24 2
* 181 53
= 182 0
imp 183 5
imp 180 184
imp 185 5
imp 186 5
imp 142 187
imp 188 5
imp 189 5
imp 116 190
imp 191 5
imp 192 5
imp 20 193
imp 194 5
imp 195 5
all 196
imp 197 5
imp 198 5
all 199
imp 200 5
imp 201 5
all 202
imp 203 5
imp 204 5
all 205
imp 206 5
imp 16 207
imp 208 5
imp 11 209
imp 210 5
= 2 21
imp 211 212
all 213
all 214"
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
imp 1251 1176
imp 1146 1434
imp 1249 1435
imp 1214 1436
imp 1178 1437
all 1438
all 1439
all 1440
all 1441
all 1442
all 1443
all 1444
= 51 0
imp 180 1446
+ 127 112
= 1448 127
= 169 798
imp 1450 89
all 1451
imp 1452 89
imp 1453 297
all 1454
all 1455
* 1022 5
s 1457
= 1046 1458
imp 1459 89
all 1460
imp 1461 89
* 1 1458
+ 1463 446
= 17 1464
imp 1465 89
all 1466
imp 1467 89
imp 1468 89
imp 1462 1469
imp 1470 89
imp 1471 89
imp 1456 1472
imp 1473 89
imp 1474 89
imp 258 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 637 1458
imp 1484 89
all 1485
imp 1486 89
+ 1463 127
= 17 1488
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
imp 1456 1496
imp 1497 89
imp 1498 89
imp 258 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
* 59 51
= 1508 17
imp 1509 89
imp 1146 1510
imp 1511 89
imp 1512 89
imp 1507 1513
imp 1514 89
imp 1515 89
imp 1483 1516
imp 1517 89
imp 1518 89
imp 1449 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 92 1533
imp 1534 89
imp 1447 1535
imp 1536 89
all 1537
= 169 17
imp 1539 89
all 1540
imp 1541 89
imp 1542 1446
= 25 17
imp 1544 89
all 1545
imp 1546 89
= 1177 446
= 1046 1224
imp 1549 89
all 1550
imp 1551 89
+ 1229 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1221 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1249 1513
imp 1573 89
imp 1574 89
imp 1572 1575
imp 1576 89
imp 1577 89
imp 1548 1578
imp 1579 89
imp 1580 89
all 1581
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
imp 1547 1592
imp 1593 89
imp 1543 1594
imp 1595 89
imp 1542 191
imp 1572 1275
imp 1598 89
imp 1599 89
imp 1548 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1547 1614
imp 1615 89
imp 1597 1616
imp 1617 89
= 740 112
imp 1619 89
all 1620
imp 1621 89
imp 1622 1306
= 113 112
imp 1624 89
all 1625
imp 1626 89
= 1312 590
imp 1214 1381
imp 1629 89
imp 1630 89
imp 1628 1631
imp 1632 89
imp 1633 89
all 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1627 1645
imp 1646 89
imp 1623 1647
imp 1648 89
imp 1622 191
imp 1214 1406
imp 1651 89
imp 1652 89
imp 1628 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
all 1665
imp 1666 89
imp 1627 1667
imp 1668 89
imp 1650 1669
imp 1670 89
imp 1671 104
imp 1649 1672
= 637 127
imp 1674 89
all 1675
imp 1676 89
imp 1677 1306
= 128 127
imp 1679 89
all 1680
imp 1681 89
+ 597 112
= 1683 597
= 637 1323
imp 1685 89
all 1686
imp 1687 89
+ 1328 127
= 17 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 89
imp 1320 1697
imp 1698 89
imp 1699 89
imp 258 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 1378
imp 1709 89
imp 1710 89
imp 1348 1711
imp 1712 89
imp 1713 89
imp 1684 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1682 1728
imp 1729 89
imp 1678 1730
imp 1731 89
imp 1677 191
imp 1708 1272
imp 1734 89
imp 1735 89
imp 1348 1736
imp 1737 89
imp 1738 89
imp 1684 1739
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
imp 1682 1753
imp 1754 89
imp 1733 1755
imp 1756 89
imp 1757 104
imp 1732 1758
all 1759
= 1046 112
imp 1761 89
all 1762
imp 1763 89
imp 1764 1306
= 113 446
imp 1766 89
all 1767
imp 1768 89
= 1312 765
= 169 1047
imp 1771 89
all 1772
imp 1773 89
imp 1774 297
all 1775
all 1776
s 1179
* 1778 5
s 1779
= 1046 1780
imp 1781 89
all 1782
imp 1783 89
* 1 1780
+ 1785 446
= 17 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1784 1791
imp 1792 89
imp 1793 89
imp 1777 1794
imp 1795 89
imp 1796 89
imp 258 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 1381
imp 1806 89
imp 1807 89
imp 1770 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1769 1822
imp 1823 89
imp 1765 1824
imp 1825 89
imp 1764 191
imp 1805 1406
imp 1828 89
imp 1829 89
imp 1770 1830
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
imp 1769 1844
imp 1845 89
imp 1827 1846
imp 1847 89
imp 1848 104
imp 1826 1849
all 1850
all 1851
hyp
spec 1432 5 1853
spec 1852 5 1854
spec 1760 1 1855
spec 1673 51 1856
mp 1618 1857 1853
spec 1537 5 1853
mp 1596 1858 1859
intro 1860
gen 1861
gen 1862
intro 1863
spec 892 1 1853
* 52 51
= 1866 1
+ 5 0
= 1868 5
+ 17 0
= 1870 17
= 1508 5
imp 1622 1446
imp 1372 1513
imp 1874 89
imp 1875 89
imp 1214 1876
imp 1877 89
imp 1878 89
imp 1628 1879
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
imp 1890 89
all 1891
imp 1892 89
imp 1627 1893
imp 1894 89
imp 1873 1895
imp 1896 89
imp 1872 1897
imp 917 1898
imp 1016 1899
imp 1016 1900
imp 1871 1901
+ 112 0
= 1903 112
= 1046 1121
imp 1905 89
all 1906
imp 1907 89
+ 1126 446
= 17 1909
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
imp 1908 1914
imp 1915 89
imp 1916 89
imp 1119 1917
imp 1918 89
imp 1919 89
imp 258 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
= 637 1121
imp 1929 89
all 1930
imp 1931 89
+ 1126 127
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 1940 89
imp 1119 1941
imp 1942 89
imp 1943 89
imp 258 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1677 1446
imp 1708 1513
imp 1954 89
imp 1955 89
imp 1348 1956
imp 1957 89
imp 1958 89
imp 1684 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1682 1973
imp 1974 89
imp 1953 1975
imp 1976 89
imp 1509 1977
imp 917 1978
imp 1952 1979
imp 1928 1980
imp 1904 1981
all 1982
+ 127 0
= 1984 127
= 1046 446
imp 1986 89
all 1987
imp 1988 89
imp 1989 1446
+ 446 1
= 1991 446
imp 1992 89
all 1993
imp 1994 89
+ 765 112
= 1996 765
= 637 1780
imp 1998 89
all 1999
imp 2000 89
+ 1785 127
= 17 2002
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
imp 2001 2007
imp 2008 89
imp 2009 89
imp 1777 2010
imp 2011 89
imp 2012 89
imp 258 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 2021 1513
imp 2022 89
imp 2023 89
imp 1805 2024
imp 2025 89
imp 2026 89
imp 1997 2027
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
imp 1995 2041
imp 2042 89
imp 1990 2043
imp 2044 89
imp 1509 2045
imp 917 2046
imp 1507 2047
imp 1483 2048
imp 1985 2049
all 2050
all 2051
+ 848 1
= 2053 590
imp 2054 89
all 2055
imp 2056 89
imp 2057 1446
= 1030 590
imp 2059 89
all 2060
imp 2061 89
= 1035 798
= 1046 1087
imp 2064 89
all 2065
imp 2066 89
+ 1092 446
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 1083 2076
imp 2077 89
imp 2078 89
imp 258 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
all 2085
imp 2086 89
imp 1112 1513
imp 2088 89
imp 2089 89
imp 2087 2090
imp 2091 89
imp 2092 89
imp 2063 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2062 2107
imp 2108 89
imp 2058 2109
imp 2110 89
imp 1509 2111
imp 1146 2112
imp 1249 2113
imp 1572 2114
imp 1548 2115
all 2116
all 2117
all 2118
= 1023 597
imp 2120 89
all 2121
imp 2122 89
imp 2123 1028
+ 597 1
= 2125 597
imp 2126 89
all 2127
imp 2128 89
+ 1036 112
= 2130 1036
= 637 1050
imp 2132 89
all 2133
imp 2134 89
+ 1055 127
= 17 2136
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
imp 2135 2141
imp 2142 89
imp 2143 89
imp 1045 2144
imp 2145 89
imp 2146 89
imp 258 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 1152
imp 2156 89
imp 2157 89
imp 1075 2158
imp 2159 89
imp 2160 89
imp 2131 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2129 2175
imp 2176 89
imp 2124 2177
imp 2178 89
imp 1251 2179
imp 1146 2180
imp 1372 2181
imp 1214 2182
imp 1628 2183
all 2184
all 2185
all 2186
all 2187
= 1177 597
+ 1222 1
= 2190 590
imp 2191 89
all 2192
imp 2193 89
imp 2194 1028
= 1030 765
imp 2196 89
all 2197
imp 2198 89
= 1035 1179
v n16
= 169 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 297
all 2206
all 2207
s 1076
* 2209 5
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
imp 2208 2225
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
imp 2236 1155
imp 2237 89
imp 2238 89
imp 2200 2239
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
imp 2199 2253
imp 2254 89
imp 2195 2255
imp 2256 89
imp 1251 2257
imp 1146 2258
imp 1249 2259
imp 1348 2260
imp 2189 2261
all 2262
all 2263
all 2264
all 2265
all 2266
spec 1444 5 1853
spec 2267 5 2268
spec 2188 51 2269
spec 2119 0 2270
spec 2052 1 2271
spec 1983 1 2272
spec 1902 51 2273
add0 5
law 2275
mp 1869 2274 2276
mp 847 2277 1853
mp 847 2278 1853
mp 312 2279 1853
* 5 51
* 2281 51
= 2282 1
spec 53 1 1853
= 2282 52
refl 1866
law 2286
subst 2285 52 1 2284 2287
subst 2283 52 1 2284 2288
mp 1867 2280 2289
mp 1596 1853 2290
intro 2291
gen 2292
mp 891 1865 2293
intro 2294
dne 2295
gen 2296
mp 1538 1864 2297
intro 2298
spec 181 590 1853
= 2190 597
imp 2301 89
all 2302
imp 2303 89
= 2125 5
imp 2305 89
all 2306
imp 2307 89
= 2190 5
imp 2309 89
all 2310
imp 2311 89
imp 2308 2312
imp 2304 2313
+ 1187 1
= 2315 17
imp 2316 89
all 2317
imp 2318 89
= 2315 5
imp 2320 89
all 2321
imp 2322 89
imp 108 2323
imp 2319 2324
all 2325
spec 125 848 1853
spec 2326 446 2327
spec 2314 590 2328
mp 1027 2329 1853
spec 1032 112 1853
mp 1178 2331 1853
intro 2332
mp 1034 2330 2333
mp 2123 2300 2334
intro 2335
dne 2336
intro 2337
mp 1029 1853 2338
+ 765 590
= 2340 798
= 740 1189
imp 2342 89
all 2343
imp 2344 89
+ 1194 112
= 17 2346
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 2345 2351
imp 2352 89
imp 2353 89
imp 1186 2354
imp 2355 89
imp 2356 89
imp 258 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
imp 2362 89
all 2363
imp 2364 89
* 59 597
= 2366 17
imp 2367 89
imp 2365 2368
imp 2369 89
imp 2370 89
imp 2021 2371
imp 2372 89
imp 2373 89
imp 2087 2374
imp 2375 89
imp 2376 89
imp 2341 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
all 2386
imp 2387 89
spec 1170 112 1853
+ 597 446
= 2390 765
= 1023 1780
imp 2392 89
all 2393
imp 2394 89
+ 1785 597
= 17 2396
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
imp 2395 2401
imp 2402 89
imp 2403 89
imp 1777 2404
imp 2405 89
imp 2406 89
imp 258 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
= 740 1224
imp 2416 89
all 2417
imp 2418 89
+ 1229 112
= 17 2420
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
imp 2419 2425
imp 2426 89
imp 2427 89
imp 1221 2428
imp 2429 89
imp 2430 89
imp 258 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
* 59 590
= 2440 127
imp 2441 89
imp 2439 2442
imp 2443 89
imp 2444 89
imp 1708 2445
imp 2446 89
imp 2447 89
imp 2415 2448
imp 2449 89
imp 2450 89
imp 2391 2451
imp 2452 89
imp 2453 89
all 2454
imp 2455 89
imp 2456 89
all 2457
imp 2458 89
spec 2386 17 1853
+ 590 127
= 2461 597
= 2053 1323
imp 2463 89
all 2464
imp 2465 89
+ 1328 590
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 1320 2475
imp 2476 89
imp 2477 89
imp 258 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 740 1458
imp 2487 89
all 2488
imp 2489 89
+ 1463 112
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 1456 2499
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
* 70 446
= 2511 112
imp 2512 89
imp 2510 2513
imp 2514 89
imp 2515 89
imp 1214 2516
imp 2517 89
imp 2518 89
imp 2486 2519
imp 2520 89
imp 2521 89
imp 2462 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
spec 2457 5 1853
spec 2525 1 1853
mp 1178 1853 1853
mp 1214 1853 1853
mp 1249 1853 1853
mp 1146 1853 1853
mp 1251 2533 1853
intro 2534
mp 1271 2532 2535
intro 2536
mp 1274 2531 2537
intro 2538
mp 1277 2530 2539
intro 2540
mp 1280 2529 2541
intro 2542
mp 2527 2528 2543
intro 2544
mp 2459 2460 2545
intro 2546
mp 2388 2389 2547
intro 2548
intro 2549
mp 1173 2339 2550
intro 2551
intro 2552
intro 2553
intro 2554
intro 2555
intro 2556
gen 2557
gen 2558
gen 2559
gen 2560
gen 2561
gen 2562
gen 2563
mp 1445 2299 2564
intro 2565
imp 1305 89
= 1046 5
imp 2568 89
all 2569
imp 2570 89
imp 2571 89
= 8 446
imp 2573 89
all 2574
imp 2575 89
imp 2572 2576
spec 240 112 1853
spec 2577 17 2578
mp 2567 2579 1853
imp 2439 89
all 2581
spec 892 127 1853
= 112 17
= 127 112
imp 1146 89
all 2586
spec 892 17 1853
= 446 127
= 69 193
imp 2590 89
all 2591
= 59 0
imp 2593 89
spec 198 59 1853
= 0 59
= 0 1
imp 2597 89
imp 326 2598
spec 189 0 1853
spec 2599 59 2600
= 313 148
imp 2602 89
all 2603
imp 2604 89
imp 326 2605
imp 571 2606
spec 333 5 1853
spec 2607 1 2608
= 740 1323
imp 2610 89
all 2611
imp 2612 89
+ 1328 112
= 17 2614
imp 2615 89
all 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
imp 1320 2622
imp 2623 89
imp 2624 89
imp 258 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 326
spec 991 590 1853
spec 2634 5 2635
mp 1372 2636 1853
mp 322 2609 2637
imp 2510 326
spec 991 112 1853
spec 2639 1 2640
mp 1146 2641 1853
mp 326 2638 2642
mp 330 2601 2643
= 1 69
refl 59
law 2646
subst 2645 59 0 1853 2647
mp 2596 2644 2648
intro 2649
mp 2594 2595 2650
= 590 446
* 590 193
* 446 193
= 2653 2654
* 597 193
= 2656 2653
= 597 590
imp 2657 2658
* 765 193
= 2660 221
= 765 5
imp 2661 2662
all 2663
spec 229 590 1853
spec 2664 446 2665
spec 2659 1 2666
* 597 1
* 590 1
= 2668 2669
* 597 430
= 2671 1
* 69 590
* 446 69
* 430 597
= 2675 1
= 127 1
* 69 446
* 430 590
= 2679 1
* 17 446
* 5 2681
* 590 430
= 1 2683
= 2683 1
* 5 17
* 446 2686
* 17 112
* 590 2688
= 2689 1
* 446 17
* 5 2691
* 590 112
* 17 2693
= 2694 70
* 1 590
= 2669 2696
spec 66 446 1853
spec 2697 17 2698
refl 2692
law 2700
subst 2695 2691 2681 2699 2701
* 5 446
* 2703 17
* 17 590
* 2705 1
* 17 2669
= 2706 2707
* 148 1
* 112 59
= 2709 2710
all 2711
spec 86 5 1853
spec 2712 446 2713
spec 2708 17 2714
* 446 5
* 2716 17
* 590 17
* 2718 112
* 1 112
= 2719 2720
spec 2697 5 2698
refl 2717
law 2723
subst 2721 2716 2703 2722 2724
= 1 2719
* 2718 1
* 590 70
= 2727 2728
* 597 5
* 2730 1
* 597 59
= 2731 2732
all 2733
spec 86 446 1853
spec 2734 5 2735
spec 2729 17 2736
subst 2726 2717 2687 2737 2724
subst 2690 2717 2704 2725 2738
subst 2690 2704 2692 2715 2739
subst 2690 2692 2682 2702 2740
= 2683 2669
= 335 2720
spec 66 17 1853
spec 2743 5 2744
refl 2674
law 2746
subst 2742 69 2686 2745 2747
subst 2685 2687 2682 2741 2748
subst 2684 2674 2682 2749 2747
* 2686 446
* 2688 1
* 17 335
= 2752 2753
spec 2712 17 2713
spec 2754 446 2755
= 2679 2696
refl 2678
law 2758
subst 2757 69 2686 2745 2759
subst 2680 2751 2682 2756 2760
subst 2680 2682 2674 2750 2761
= 1 2679
= 2053 1780
imp 2764 89
all 2765
imp 2766 89
+ 1785 590
= 17 2768
imp 2769 89
all 2770
imp 2771 89
imp 2772 89
imp 2767 2773
imp 2774 89
imp 2775 89
imp 1777 2776
imp 2777 89
imp 2778 89
imp 258 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 2784 89
all 2785
imp 2786 89
+ 597 127
= 2788 765
= 2315 765
imp 2790 89
all 2791
imp 2792 89
= 446 0
imp 2793 2794
+ 765 1
= 2796 798
imp 2797 89
all 2798
imp 2799 89
+ 1179 112
= 2801 1084
v n17
= 169 2803
imp 2804 89
all 2805
imp 2806 89
imp 2807 297
all 2808
all 2809
s 1038
* 2811 5
s 2812
= 1046 2813
imp 2814 89
all 2815
imp 2816 89
* 1 2813
+ 2818 446
= 17 2819
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
imp 2817 2824
imp 2825 89
imp 2826 89
imp 2810 2827
imp 2828 89
imp 2829 89
imp 258 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
= 637 2211
imp 2839 89
all 2840
imp 2841 89
+ 2216 127
= 17 2843
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
imp 2842 2848
imp 2849 89
imp 2850 89
imp 2208 2851
imp 2852 89
imp 2853 89
imp 258 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
* 59 798
= 2863 17
imp 2864 89
imp 1146 2865
imp 2866 89
imp 2867 89
imp 2862 2868
imp 2869 89
imp 2870 89
imp 2838 2871
imp 2872 89
imp 2873 89
imp 2802 2874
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
imp 2885 89
all 2886
imp 2887 89
imp 2800 2888
imp 2889 89
imp 2795 2890
imp 2891 89
+ 1321 1
= 2893 798
imp 2894 89
all 2895
imp 2896 89
= 590 0
imp 2897 2898
+ 798 1
= 2900 1036
imp 2901 89
all 2902
imp 2903 89
+ 1084 112
= 2905 1047
v n18
= 169 2907
imp 2908 89
all 2909
imp 2910 89
imp 2911 297
all 2912
all 2913
s 2201
* 2915 5
s 2916
= 1046 2917
imp 2918 89
all 2919
imp 2920 89
* 1 2917
+ 2922 446
= 17 2923
imp 2924 89
all 2925
imp 2926 89
imp 2927 89
imp 2921 2928
imp 2929 89
imp 2930 89
imp 2914 2931
imp 2932 89
imp 2933 89
imp 258 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
= 637 2813
imp 2943 89
all 2944
imp 2945 89
+ 2818 127
= 17 2947
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
imp 2946 2952
imp 2953 89
imp 2954 89
imp 2810 2955
imp 2956 89
imp 2957 89
imp 258 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
* 59 1036
= 2967 17
imp 2968 89
imp 1146 2969
imp 2970 89
imp 2971 89
imp 2966 2972
imp 2973 89
imp 2974 89
imp 2942 2975
imp 2976 89
imp 2977 89
imp 2906 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2904 2992
imp 2993 89
imp 2899 2994
imp 2995 89
+ 765 446
= 2997 798
= 1023 1087
imp 2999 89
all 3000
imp 3001 89
+ 1092 597
= 17 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
imp 3002 3008
imp 3009 89
imp 3010 89
imp 1083 3011
imp 3012 89
imp 3013 89
imp 258 3014
imp 3015 89
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
all 3020
imp 3021 89
* 335 590
= 3023 127
imp 2439 3024
imp 2787 3025
imp 3022 3026
imp 2998 3027
imp 2996 3028
+ 1778 1
= 3030 1036
imp 3031 89
all 3032
imp 3033 89
= 597 0
imp 3034 3035
+ 1036 1
= 3037 1179
imp 3038 89
all 3039
imp 3040 89
+ 1047 112
= 3042 1076
v n19
= 169 3044
imp 3045 89
all 3046
imp 3047 89
imp 3048 297
all 3049
all 3050
s 2803
* 3052 5
s 3053
= 1046 3054
imp 3055 89
all 3056
imp 3057 89
* 1 3054
+ 3059 446
= 17 3060
imp 3061 89
all 3062
imp 3063 89
imp 3064 89
imp 3058 3065
imp 3066 89
imp 3067 89
imp 3051 3068
imp 3069 89
imp 3070 89
imp 258 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
= 637 2917
imp 3080 89
all 3081
imp 3082 89
+ 2922 127
= 17 3084
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
imp 3083 3089
imp 3090 89
imp 3091 89
imp 2914 3092
imp 3093 89
imp 3094 89
imp 258 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
* 59 1179
= 3104 17
imp 3105 89
imp 1146 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 3079 3112
imp 3113 89
imp 3114 89
imp 3043 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3041 3129
imp 3130 89
imp 3036 3131
imp 3132 89
+ 798 590
= 3134 1036
= 2190 1050
imp 3136 89
all 3137
imp 3138 89
+ 1055 765
= 17 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3139 3145
imp 3146 89
imp 3147 89
imp 1045 3148
imp 3149 89
imp 3150 89
imp 258 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
= 2366 446
imp 2365 3160
imp 1112 3161
imp 3159 3162
imp 3135 3163
imp 3133 3164
all 3165
+ 1085 1
= 3167 1179
imp 3168 89
all 3169
imp 3170 89
= 765 0
imp 3171 3172
+ 1179 1
= 3174 1084
imp 3175 89
all 3176
imp 3177 89
+ 1076 112
= 3179 1038
v n20
= 169 3181
imp 3182 89
all 3183
imp 3184 89
imp 3185 297
all 3186
all 3187
s 2907
* 3189 5
s 3190
= 1046 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 446
= 17 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
imp 3204 89
imp 3188 3205
imp 3206 89
imp 3207 89
imp 258 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
= 637 3054
imp 3217 89
all 3218
imp 3219 89
+ 3059 127
= 17 3221
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
imp 3220 3226
imp 3227 89
imp 3228 89
imp 3051 3229
imp 3230 89
imp 3231 89
imp 258 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
* 59 1084
= 3241 17
imp 3242 89
imp 1146 3243
imp 3244 89
imp 3245 89
imp 3240 3246
imp 3247 89
imp 3248 89
imp 3216 3249
imp 3250 89
imp 3251 89
imp 3180 3252
imp 3253 89
imp 3254 89
all 3255
imp 3256 89
imp 3257 89
all 3258
imp 3259 89
imp 3260 89
all 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3178 3266
imp 3267 89
imp 3173 3268
imp 3269 89
+ 1036 597
= 3271 1179
imp 2633 1148
imp 2155 3273
imp 2236 3274
imp 3272 3275
imp 3270 3276
all 3277
all 3278
+ 1048 1
= 3280 1084
imp 3281 89
all 3282
imp 3283 89
= 798 0
imp 3284 3285
+ 1084 1
= 3287 1047
imp 3288 89
all 3289
imp 3290 89
+ 1038 112
= 3292 2201
v n21
= 169 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 297
all 3299
all 3300
s 3044
* 3302 5
s 3303
= 1046 3304
imp 3305 89
all 3306
imp 3307 89
* 1 3304
+ 3309 446
= 17 3310
imp 3311 89
all 3312
imp 3313 89
imp 3314 89
imp 3308 3315
imp 3316 89
imp 3317 89
imp 3301 3318
imp 3319 89
imp 3320 89
imp 258 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
= 637 3191
imp 3330 89
all 3331
imp 3332 89
+ 3196 127
= 17 3334
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
imp 3333 3339
imp 3340 89
imp 3341 89
imp 3188 3342
imp 3343 89
imp 3344 89
imp 258 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
* 59 1047
= 3354 17
imp 3355 89
imp 1146 3356
imp 3357 89
imp 3358 89
imp 3353 3359
imp 3360 89
imp 3361 89
imp 3329 3362
imp 3363 89
imp 3364 89
imp 3293 3365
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
imp 3376 89
all 3377
imp 3378 89
imp 3291 3379
imp 3380 89
imp 3286 3381
imp 3382 89
imp 1146 2864
imp 2862 3384
imp 2838 3385
imp 2802 3386
imp 3383 3387
all 3388
all 3389
all 3390
+ 2209 1
= 3392 1047
imp 3393 89
all 3394
imp 3395 89
imp 3396 1028
+ 1047 1
= 3398 1076
imp 3399 89
all 3400
imp 3401 89
+ 2201 112
= 3403 2803
v n22
= 169 3405
imp 3406 89
all 3407
imp 3408 89
imp 3409 297
all 3410
all 3411
s 3181
* 3413 5
s 3414
= 1046 3415
imp 3416 89
all 3417
imp 3418 89
* 1 3415
+ 3420 446
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3419 3426
imp 3427 89
imp 3428 89
imp 3412 3429
imp 3430 89
imp 3431 89
imp 258 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
= 637 3304
imp 3441 89
all 3442
imp 3443 89
+ 3309 127
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 3301 3453
imp 3454 89
imp 3455 89
imp 258 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 1152
imp 3465 89
imp 3466 89
imp 3440 3467
imp 3468 89
imp 3469 89
imp 3404 3470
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
imp 3481 89
all 3482
imp 3483 89
imp 3402 3484
imp 3485 89
imp 3397 3486
imp 3487 89
imp 2966 1252
imp 2942 3489
imp 2906 3490
imp 3488 3491
all 3492
all 3493
all 3494
all 3495
+ 2811 1
= 3497 590
imp 3498 89
all 3499
imp 3500 89
imp 3501 1028
= 1030 1038
imp 3503 89
all 3504
imp 3505 89
= 1035 2907
v n23
= 169 3508
imp 3509 89
all 3510
imp 3511 89
imp 3512 297
all 3513
all 3514
s 3294
* 3516 5
s 3517
= 1046 3518
imp 3519 89
all 3520
imp 3521 89
* 1 3518
+ 3523 446
= 17 3524
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
imp 3522 3529
imp 3530 89
imp 3531 89
imp 3515 3532
imp 3533 89
imp 3534 89
imp 258 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 1155
imp 3544 89
imp 3545 89
imp 3507 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 89
all 3552
imp 3553 89
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
imp 3506 3560
imp 3561 89
imp 3502 3562
imp 3563 89
= 1177 1076
imp 3079 1253
imp 3565 3566
imp 3564 3567
all 3568
all 3569
all 3570
all 3571
all 3572
spec 1262 765 1853
spec 3573 597 3574
spec 3496 446 3575
spec 3391 127 3576
spec 3279 112 3577
spec 3166 17 3578
spec 3029 5 3579
mp 2892 3580 1853
mp 2789 3581 1853
mp 2787 3582 1853
mp 1348 3583 1853
mp 1507 3584 1853
subst 2763 2678 112 3585 2759
subst 2677 2678 2674 2762 3586
imp 2793 2898
imp 2862 2972
imp 3589 89
imp 3590 89
imp 2838 3591
imp 3592 89
imp 3593 89
imp 2802 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 2800 3608
imp 3609 89
imp 3588 3610
imp 3611 89
imp 2897 3035
imp 2966 3109
imp 3614 89
imp 3615 89
imp 2942 3616
imp 3617 89
imp 3618 89
imp 2906 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 2904 3633
imp 3634 89
imp 3613 3635
imp 3636 89
* 335 597
= 3638 127
imp 2439 3639
imp 2787 3640
imp 3022 3641
imp 2998 3642
imp 3637 3643
imp 3034 3172
imp 3103 3246
imp 3646 89
imp 3647 89
imp 3079 3648
imp 3649 89
imp 3650 89
imp 3043 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3041 3665
imp 3666 89
imp 3645 3667
imp 3668 89
= 1147 446
imp 2365 3670
imp 1112 3671
imp 3159 3672
imp 3135 3673
imp 3669 3674
all 3675
imp 3171 3285
imp 3240 3359
imp 3678 89
imp 3679 89
imp 3216 3680
imp 3681 89
imp 3682 89
imp 3180 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3178 3697
imp 3698 89
imp 3677 3699
imp 3700 89
imp 2633 2864
imp 2155 3702
imp 2236 3703
imp 3272 3704
imp 3701 3705
all 3706
all 3707
= 1036 0
imp 3284 3709
* 59 1076
= 3711 17
imp 3712 89
imp 1146 3713
imp 3714 89
imp 3715 89
imp 3353 3716
imp 3717 89
imp 3718 89
imp 3329 3719
imp 3720 89
imp 3721 89
imp 3293 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3291 3736
imp 3737 89
imp 3710 3738
imp 3739 89
imp 1146 2968
imp 2862 3741
imp 2838 3742
imp 2802 3743
imp 3740 3744
all 3745
all 3746
all 3747
spec 3496 590 3575
spec 3748 127 3749
spec 3708 112 3750
spec 3676 17 3751
spec 3644 5 3752
mp 3612 3753 1853
mp 2789 3754 1853
mp 2787 3755 1853
mp 1348 3756 1853
mp 1507 3757 1853
subst 2676 112 2674 3587 3758
* 5 2705
= 1 2675
* 2686 590
spec 2754 590 2755
* 1 597
= 2675 3764
refl 2673
law 3766
subst 3765 69 2686 2745 3767
subst 2676 3762 3760 3763 3768
subst 3761 2673 3760 3769 3767
* 590 2686
* 597 2688
= 3772 1
* 5 2718
* 597 112
* 17 3775
= 3776 70
= 2668 3764
spec 66 590 1853
spec 3778 17 3779
refl 3774
law 3781
subst 3777 2718 2705 3780 3782
* 5 590
* 3784 17
* 17 597
* 3786 1
* 17 2668
= 3787 3788
spec 2712 590 2713
spec 3789 17 3790
* 590 5
* 3792 17
* 597 17
* 3794 112
= 3795 2720
spec 3778 5 3779
refl 3793
law 3798
subst 3796 3792 3784 3797 3799
= 1 3795
* 3794 1
* 597 70
= 3802 3803
* 765 5
* 3805 1
* 765 59
= 3806 3807
all 3808
spec 86 590 1853
spec 3809 5 3810
spec 3804 17 3811
subst 3801 3793 3771 3812 3799
subst 3773 3793 3785 3800 3813
subst 3773 3785 3774 3791 3814
subst 3773 3774 3760 3783 3815
= 2671 2668
* 590 69
refl 3818
law 3819
subst 3817 69 2686 2745 3820
subst 2672 3771 3760 3816 3821
subst 2672 3760 2673 3770 3822
subst 2672 2673 2674 3759 3823
subst 2670 69 193 1853 3824
mp 2655 2667 3825
mp 2652 1853 3826
intro 3827
gen 3828
mp 2592 2651 3829
intro 3830
dne 3831
mp 2589 1853 3832
intro 3833
gen 3834
mp 2587 2588 3835
intro 3836
dne 3837
mp 2585 1853 3838
intro 3839
gen 3840
mp 2582 2583 3841
intro 3842
dne 3843
mp 2584 1853 3844
intro 3845
gen 3846
mp 2582 2583 3847
intro 3848
dne 3849
mp 37 1853 3850
intro 3851
gen 3852
mp 1310 2580 3853
intro 3854
dne 3855
mp 104 1853 3856
intro 3857
= 17 1
= 1 5
= 1046 127
imp 3861 89
all 3862
imp 3863 89
imp 3864 191
= 128 446
imp 3866 89
all 3867
imp 3868 89
= 1683 765
imp 1805 1736
imp 3871 89
imp 3872 89
imp 3870 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 3869 3887
imp 3888 89
imp 3865 3889
imp 3890 89
imp 3891 191
imp 3864 3892
= 2053 17
imp 3894 89
all 3895
imp 3896 89
imp 3897 191
= 25 590
imp 3899 89
all 3900
imp 3901 89
= 1177 798
imp 2087 1275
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
imp 3924 191
imp 3897 3925
all 3926
spec 1300 112 1853
spec 3927 17 3928
spec 3893 1 3929
mp 1305 3930 1853
mp 1427 3931 1853
refl 1
law 3933
subst 3860 1 0 3932 3934
spec 3893 5 3929
mp 1305 3936 1853
mp 1402 3937 1853
subst 3859 0 1 3935 3938
mp 104 1853 3939
intro 3940
mp 2567 3858 3941
intro 3942
dne 3943
intro 3944
intro 3945
gen 3946
gen 3947
gen 3948
gen 3949
mp 1433 2566 3950
intro 3951
mp 1268 1853 1853
intro 3953
intro 3954
mp 1295 1853 3955
intro 3956
dne 3957
mp 1267 3958 1853
intro 3959
intro 3960
gen 3961
gen 3962
gen 3963
mp 1301 3952 3964
intro 3965
mp 1173 1853 1853
intro 3967
intro 3968
mp 1175 1853 3969
intro 3970
dne 3971
mp 1034 3972 2333
= 2678 112
= 2679 127
* 127 112
* 3976 597
= 3977 446
* 446 127
* 3979 765
= 3980 590
* 590 446
* 3982 798
= 3983 1
= 1 597
= 2315 1050
imp 3986 89
all 3987
imp 3988 89
+ 1055 798
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 89
imp 1045 3998
imp 3999 89
imp 4000 89
imp 258 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
= 2893 2211
imp 4010 89
all 4011
imp 4012 89
+ 2216 1036
= 17 4014
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
imp 4013 4019
imp 4020 89
imp 4021 89
imp 2208 4022
imp 4023 89
imp 4024 89
imp 258 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
= 740 2211
imp 4034 89
all 4035
imp 4036 89
+ 2216 112
= 17 4038
imp 4039 89
all 4040
imp 4041 89
imp 4042 89
imp 4037 4043
imp 4044 89
imp 4045 89
imp 2208 4046
imp 4047 89
imp 4048 89
imp 258 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
= 597 1
imp 4057 4058
imp 4033 4059
= 740 2813
imp 4061 89
all 4062
imp 4063 89
+ 2818 112
= 17 4065
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
imp 4064 4070
imp 4071 89
imp 4072 89
imp 2810 4073
imp 4074 89
imp 4075 89
imp 258 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 104
imp 2966 4085
all 4086
spec 1020 1036 1853
spec 4087 590 4088
spec 4060 17 4089
mp 4009 4090 1853
mp 1075 4091 1853
refl 590
law 4093
subst 3985 590 17 4092 4094
* 1 446
* 4096 798
= 4097 112
= 1 590
= 2190 1087
imp 4100 89
all 4101
imp 4102 89
+ 1092 765
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 1083 4112
imp 4113 89
imp 4114 89
imp 258 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
= 740 1050
imp 4124 89
all 4125
imp 4126 89
+ 1055 112
= 17 4128
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
imp 4127 4133
imp 4134 89
imp 4135 89
imp 1045 4136
imp 4137 89
imp 4138 89
imp 258 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
= 590 1
imp 4147 4148
imp 4009 4149
imp 4057 104
imp 2862 4151
all 4152
spec 1020 798 1853
spec 4153 446 4154
spec 4150 5 4155
mp 4123 4156 1853
mp 1112 4157 1853
refl 446
law 4159
subst 4099 446 5 4158 4160
* 70 798
= 4162 112
= 1 446
= 1023 1323
imp 4165 89
all 4166
imp 4167 89
+ 1328 597
= 17 4169
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
imp 4168 4174
imp 4175 89
imp 4176 89
imp 1320 4177
imp 4178 89
imp 4179 89
imp 258 4180
imp 4181 89
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
= 2190 1780
imp 4189 89
all 4190
imp 4191 89
+ 1785 765
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4192 4198
imp 4199 89
imp 4200 89
imp 1777 4201
imp 4202 89
imp 4203 89
imp 258 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
= 740 1780
imp 4213 89
all 4214
imp 4215 89
+ 1785 112
= 17 4217
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
imp 4216 4222
imp 4223 89
imp 4224 89
imp 1777 4225
imp 4226 89
imp 4227 89
imp 258 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
= 446 1
imp 4236 4237
imp 4212 4238
= 740 1087
imp 4240 89
all 4241
imp 4242 89
+ 1092 112
= 17 4244
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
imp 4243 4249
imp 4250 89
imp 4251 89
imp 1083 4252
imp 4253 89
imp 4254 89
imp 258 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
imp 4263 104
imp 1112 4264
all 4265
spec 1020 597 1853
spec 4266 127 4267
spec 4239 1 4268
mp 4188 4269 1853
imp 589 297
all 4271
all 4272
* 380 5
s 4274
= 637 4275
imp 4276 89
all 4277
imp 4278 89
* 1 4275
+ 4280 127
= 17 4281
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
imp 4279 4286
imp 4287 89
imp 4288 89
imp 4273 4289
imp 4290 89
imp 4291 89
imp 258 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
+ 798 597
= 1035 4301
+ 1 127
+ 1 765
= 4303 4304
= 127 765
imp 4305 4306
+ 1 446
= 4308 13
= 446 5
imp 4309 4310
all 4311
spec 46 112 1853
spec 4312 597 4313
spec 4307 798 4314
+ 1036 127
= 4316 1
+ 1036 765
= 1 4318
refl 4301
law 4320
subst 4319 4301 1036 1853 4321
subst 4317 1036 4301 4322 1853
mp 4302 4315 4323
subst 4300 112 597 4324 1853
mp 2633 4270 4325
refl 127
law 4327
subst 4164 127 1 4326 4328
subst 4163 1 127 4329 1853
subst 4098 5 446 4161 4330
subst 3984 17 590 4095 4331
intro 4332
mp 1148 1853 1853
intro 4334
intro 4335
mp 1150 1853 4336
intro 4337
dne 4338
mp 1148 4333 4339
intro 4340
intro 2533
intro 4342
mp 1150 1853 4343
intro 4344
dne 4345
mp 1146 4341 4346
intro 4347
mp 1151 1853 1853
intro 4349
intro 4350
mp 1153 1853 4351
intro 4352
dne 4353
mp 1151 4348 4354
intro 4355
mp 1112 1853 1853
intro 4357
intro 4358
mp 1153 1853 4359
intro 4360
dne 4361
mp 1112 4356 4362
intro 4363
mp 1154 1853 1853
intro 4365
intro 4366
mp 1156 1853 4367
intro 4368
dne 4369
mp 1154 4364 4370
intro 4371
mp 1075 1853 1853
intro 4373
intro 4374
mp 1156 1853 4375
intro 4376
dne 4377
mp 1075 4372 4378
intro 4379
mp 1157 1853 1853
intro 4381
intro 4382
mp 1159 1853 4383
intro 4384
dne 4385
mp 1157 4380 4386
intro 4387
mp 1037 1853 1853
intro 4389
intro 4390
mp 1159 1853 4391
intro 4392
dne 4393
mp 1037 4388 4394
intro 4395
mp 1160 4396 1853
mp 3981 1853 4397
intro 4398
gen 4399
mp 1162 1853 4400
intro 4401
dne 4402
mp 3978 1853 4403
intro 4404
gen 4405
mp 1165 1853 4406
intro 4407
dne 4408
mp 3975 1853 4409
intro 4410
gen 4411
mp 1168 1853 4412
intro 4413
dne 4414
mp 3974 1853 4415
intro 4416
gen 4417
mp 1171 3973 4418
intro 4419
dne 4420
intro 4421
intro 4422
intro 4423
intro 4424
intro 4425
gen 4426
gen 4427
gen 4428
gen 4429
gen 4430
gen 4431
gen 4432
mp 1263 3966 4433
intro 4434
= 169 1022
imp 4436 89
all 4437
imp 4438 89
imp 4439 297
all 4440
all 4441
s 638
* 4443 5
s 4444
= 637 4445
imp 4446 89
all 4447
imp 4448 89
* 1 4445
+ 4450 127
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4449 4456
imp 4457 89
imp 4458 89
imp 4442 4459
imp 4460 89
imp 4461 89
imp 258 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
= 740 4445
imp 4471 89
all 4472
imp 4473 89
+ 4450 112
= 17 4475
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
imp 4474 4480
imp 4481 89
imp 4482 89
imp 4442 4483
imp 4484 89
imp 4485 89
imp 258 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 104
imp 4470 4495
all 4496
all 4497
imp 1020 4498
all 4499
= 637 245
imp 4501 89
all 4502
imp 4503 89
+ 250 127
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
imp 300 4513
imp 4514 89
imp 4515 89
imp 258 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 917 104
imp 4524 4525
all 4526
all 4527
ind 1020
spec 919 1 1853
mp 917 4530 1853
subst 3860 1 51 4531 3934
spec 919 5 1853
mp 4524 4533 1853
subst 3859 51 1 4532 4534
intro 4535
intro 4536
gen 4537
gen 4538
mp 4528 4529 4539
= 17 385
imp 4541 89
imp 1146 4542
imp 4543 89
imp 4544 89
all 4545
= 169 1222
imp 4547 89
all 4548
imp 4549 89
imp 4550 297
all 4551
all 4552
s 848
* 4554 5
s 4555
= 740 4556
imp 4557 89
all 4558
imp 4559 89
* 1 4556
+ 4561 112
= 17 4562
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
imp 4560 4567
imp 4568 89
imp 4569 89
imp 4553 4570
imp 4571 89
imp 4572 89
imp 258 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
= 5 646
imp 4582 89
imp 2510 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
imp 4581 4588
spec 988 17 1853
spec 4589 5 4590
mp 4470 4591 1853
= 17 646
imp 4593 89
imp 2510 4594
imp 4595 89
imp 4596 89
all 4597
= 637 4556
imp 4599 89
all 4600
imp 4601 89
+ 4561 127
= 17 4603
imp 4604 89
all 4605
imp 4606 89
imp 4607 89
imp 4602 4608
imp 4609 89
imp 4610 89
imp 4553 4611
imp 4612 89
imp 4613 89
imp 258 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
= 169 1187
imp 4623 89
all 4624
imp 4625 89
imp 4626 297
all 4627
all 4628
s 1022
* 4630 5
s 4631
= 740 4632
imp 4633 89
all 4634
imp 4635 89
* 1 4632
+ 4637 112
= 17 4638
imp 4639 89
all 4640
imp 4641 89
imp 4642 89
imp 4636 4643
imp 4644 89
imp 4645 89
imp 4629 4646
imp 4647 89
imp 4648 89
imp 258 4649
imp 4650 89
imp 4651 89
all 4652
imp 4653 89
imp 4654 89
all 4655
imp 4656 89
* 638 1
= 5 4658
imp 4659 89
imp 2439 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4657 4665
spec 988 112 1853
spec 4666 5 4667
mp 4622 4668 1853
* 638 17
= 4670 1
= 1 112
mp 4593 1853 1853
intro 4673
intro 4674
mp 4595 1853 4675
intro 4676
dne 4677
refl 17
law 4679
subst 4672 17 646 4678 4680
= 4670 4658
imp 2439 3859
imp 1572 4683
imp 2365 104
imp 1372 4685
all 4686
spec 4687 5 1853
spec 4684 1 4688
= 112 643
imp 4690 89
imp 1507 4691
mp 1507 1853 1853
intro 4693
intro 4694
mp 4692 1853 4695
intro 4696
dne 4697
mp 1507 4689 4698
mp 2510 1853 1853
intro 4700
intro 4701
mp 4595 1853 4702
intro 4703
dne 4704
mp 2510 4699 4705
refl 643
law 4707
subst 4682 5 1 4706 4708
subst 4671 646 17 4681 4709
mp 4690 1853 1853
intro 4711
intro 4712
mp 4692 1853 4713
intro 4714
dne 4715
subst 2677 643 17 4710 4716
mp 2584 1853 4717
intro 4718
gen 4719
mp 4598 4669 4720
intro 4721
dne 4722
mp 37 1853 4723
intro 4724
gen 4725
mp 4546 4592 4726
intro 4727
dne 4728
intro 4729
intro 4730
gen 4731
gen 4732
intro 4733
gen 4734
mp 4500 4540 4735
mp 1021 4435 4736
intro 4737
imp 944 326
all 4739
imp 991 4740
all 4741
imp 917 326
all 4743
ind 991
spec 317 0 1853
subst 326 51 1 4532 4746
intro 4747
gen 4748
mp 4744 4745 4749
= 5 385
imp 4751 89
imp 1146 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4494 4757
spec 988 5 1853
spec 4758 1 4759
mp 944 4760 1853
= 1 17
refl 5
law 4763
subst 4762 5 979 1853 4764
= 313 380
imp 4766 89
all 4767
imp 4768 89
= 313 636
imp 4770 89
all 4771
imp 4772 89
= 313 643
imp 4774 89
all 4775
imp 4776 89
imp 326 4777
imp 4773 4778
spec 333 168 1853
spec 4779 1 4780
spec 317 17 1853
mp 4769 4781 4782
imp 1146 326
spec 4784 1 1853
mp 978 4785 1853
mp 326 4783 4786
subst 326 979 5 4765 4787
intro 4788
mp 980 1853 1853
intro 4790
intro 4791
mp 982 1853 4792
intro 4793
dne 4794
mp 980 4789 4795
intro 4796
mp 978 1853 1853
intro 4798
intro 4799
mp 982 1853 4800
intro 4801
dne 4802
mp 978 4797 4803
intro 4804
mp 983 4805 1853
mp 322 1853 4806
intro 4807
gen 4808
mp 985 4761 4809
intro 4810
dne 4811
intro 4812
gen 4813
intro 4814
gen 4815
mp 4742 4750 4816
mp 992 4738 4817
intro 4818
imp 4546 89
= 112 646
imp 4821 89
imp 2510 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
s 4670
= 7 4828
imp 4829 89
all 4830
imp 4831 89
* 1 4828
+ 4833 5
= 112 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4832 4839
imp 4840 89
imp 4841 89
all 4842
= 446 270
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
imp 268 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
all 4853
spec 417 5 1853
spec 4854 1 4855
spec 415 112 4856
= 127 4658
imp 4858 89
imp 2439 4859
imp 4860 89
imp 4861 89
all 4862
imp 4863 89
spec 4862 1 1853
= 127 251
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 249 4870
imp 4871 89
= 590 270
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 268 4877
imp 4878 89
= 590 289
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 287 4884
imp 4885 89
imp 4879 4886
imp 1116 4887
all 4888
all 4889
= 169 1121
imp 4891 89
all 4892
imp 4893 89
+ 1126 17
= 127 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4894 4900
imp 4901 89
imp 4902 89
imp 4890 4903
imp 4904 89
imp 4905 89
imp 4872 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
spec 2508 17 1853
* 51 17
s 4913
= 243 4914
imp 4915 89
all 4916
imp 4917 89
* 1 4914
+ 4919 51
= 112 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4918 4925
imp 4926 89
* 281 127
s 4928
= 280 4929
imp 4930 89
all 4931
imp 4932 89
* 1 4929
+ 4934 278
= 446 4935
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 4933 4940
imp 4941 89
imp 822 4942
imp 948 4943
all 4944
all 4945
imp 4946 4842
imp 4947 89
imp 4948 89
imp 4927 4949
imp 4950 89
spec 4909 5 1853
mp 4927 1853 1853
= 740 1222
imp 4954 89
all 4955
imp 4956 89
= 7 462
imp 4958 89
all 4959
imp 4960 89
* 1 462
+ 4962 5
= 590 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
+ 4275 1
s 380
* 4972 446
s 4973
= 4971 4974
imp 4975 89
all 4976
imp 4977 89
* 1 4974
+ 4979 4274
= 590 4980
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
imp 4978 4985
imp 4986 89
imp 4970 4987
imp 4957 4988
* 281 590
s 4990
= 280 4991
imp 4992 89
all 4993
imp 4994 89
* 1 4991
+ 4996 278
= 597 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4995 5002
imp 5003 89
imp 606 5004
imp 4626 5005
all 5006
spec 5007 5 1853
spec 4989 1 5008
= 2125 1022
imp 5010 89
all 5011
imp 5012 89
= 740 765
imp 5014 89
all 5015
imp 5016 89
= 2796 5
imp 5018 89
all 5019
imp 5020 89
= 740 5
imp 5022 89
all 5023
imp 5024 89
imp 5021 5025
imp 5017 5026
= 637 17
imp 5028 89
all 5029
imp 5030 89
= 637 5
imp 5032 89
all 5033
imp 5034 89
imp 108 5035
imp 5031 5036
all 5037
spec 125 6 1853
spec 5038 590 5039
spec 5027 848 5040
mp 948 5041 1853
spec 102 590 1853
mp 5013 5042 5043
mp 4439 5009 5044
mp 822 5045 1853
intro 5046
intro 5047
gen 5048
gen 5049
mp 4946 1853 5050
mp 4841 5051 1853
intro 5052
mp 4948 4953 5053
intro 5054
mp 4951 4952 5055
intro 5056
mp 4911 4912 5057
intro 5058
mp 2510 1853 5059
+ 953 1
* 4443 17
s 5062
= 5061 5063
imp 5064 89
all 5065
imp 5066 89
* 1 5063
+ 5068 952
= 112 5069
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 5067 5074
imp 5075 89
= 637 5063
imp 5077 89
all 5078
imp 5079 89
+ 5068 127
= 112 5081
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
imp 5080 5086
imp 5087 89
* 4554 112
s 5089
= 1046 5090
imp 5091 89
all 5092
imp 5093 89
* 1 5090
+ 5095 446
= 127 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 89
imp 5094 5101
imp 5102 89
= 7 5090
imp 5104 89
all 5105
imp 5106 89
+ 5095 5
= 127 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 2677
imp 5103 5116
* 4630 127
s 5118
= 169 5119
imp 5120 89
all 5121
imp 5122 89
* 1 5119
+ 5124 17
= 446 5125
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
imp 5123 5130
imp 5131 89
= 7 5119
imp 5133 89
all 5134
imp 5135 89
+ 5124 5
= 446 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 104
imp 5132 5145
all 5146
= 169 462
imp 5148 89
all 5149
imp 5150 89
+ 4962 17
= 590 5152
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
imp 5151 5157
imp 5158 89
imp 4970 104
imp 5159 5160
all 5161
all 5162
= 597 540
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 538 5168
imp 5169 89
= 597 692
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
imp 691 5175
imp 5176 89
imp 5177 104
imp 5170 5178
all 5179
all 5180
all 5181
spec 705 17 1853
spec 5182 5 5183
spec 5163 636 5184
spec 5147 112 5185
spec 5117 646 5186
mp 5088 5187 1853
= 1046 638
imp 5189 89
all 5190
imp 5191 89
= 2053 848
imp 5193 89
all 5194
imp 5195 89
* 848 112
s 5197
= 7 5198
imp 5199 89
all 5200
imp 5201 89
* 1 5198
+ 5203 5
= 127 5204
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
+ 1121 1
= 5212 5090
imp 5213 89
all 5214
imp 5215 89
+ 5095 1120
= 127 5217
imp 5218 89
all 5219
imp 5220 89
imp 5221 89
imp 5216 5222
imp 5223 89
imp 5211 5224
imp 5196 5225
imp 4439 4943
all 5227
spec 5228 127 1853
spec 5226 1 5229
spec 92 636 1853
mp 5192 5230 5231
mp 4841 5232 1853
mp 5076 5188 5233
mp 4821 5060 5234
intro 5235
mp 4824 4865 5236
intro 5237
mp 4864 1853 5238
intro 5239
gen 5240
mp 4843 4857 5241
intro 5242
dne 5243
intro 5244
mp 932 1853 1853
intro 5246
intro 5247
mp 934 1853 5248
intro 5249
dne 5250
mp 932 5245 5251
intro 5252
mp 855 1853 1853
intro 5254
intro 5255
mp 934 1853 5256
intro 5257
dne 5258
mp 855 5253 5259
intro 5260
mp 935 1853 1853
intro 5262
intro 5263
mp 937 1853 5264
intro 5265
dne 5266
mp 935 5261 5267
intro 5268
mp 258 1853 1853
intro 5270
intro 5271
mp 937 1853 5272
intro 5273
dne 5274
mp 258 5269 5275
intro 5276
mp 938 5277 1853
mp 4827 1853 5278
intro 5279
gen 5280
mp 940 1853 5281
intro 5282
dne 5283
mp 4820 1853 5284
intro 5285
gen 5286
mp 943 1853 5287
intro 5288
dne 5289
intro 5290
gen 5291
gen 5292
mp 989 4819 5293
intro 5294
= 5 51
= 17 51
= 637 4914
imp 5298 89
all 5299
imp 5300 89
+ 4919 127
= 112 5302
imp 5303 89
all 5304
imp 5305 89
imp 5306 89
imp 5301 5307
imp 5308 89
= 7 4914
imp 5310 89
all 5311
imp 5312 89
+ 4919 5
= 112 5314
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 5313 5319
imp 5320 89
= 112 1
imp 5321 5322
imp 5309 5323
* 51 112
s 5325
= 169 5326
imp 5327 89
all 5328
imp 5329 89
* 1 5326
+ 5331 17
= 127 5332
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5330 5337
imp 5338 89
= 7 5326
imp 5340 89
all 5341
imp 5342 89
+ 5331 5
= 127 5344
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
imp 5343 5349
imp 5350 89
imp 5351 104
imp 5339 5352
all 5353
= 590 540
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 538 5359
imp 5360 89
= 590 692
imp 5362 89
all 5363
imp 5364 89
imp 5365 89
imp 691 5366
imp 5367 89
imp 5368 104
imp 5361 5369
all 5370
all 5371
all 5372
spec 705 5 1853
spec 5373 1 5374
spec 703 0 5375
spec 5354 17 5376
spec 5324 51 5377
mp 905 5378 1853
mp 258 5379 1853
intro 5380
mp 905 1853 1853
intro 5382
intro 5383
mp 907 1853 5384
intro 5385
dne 5386
mp 905 5381 5387
intro 5388
mp 300 1853 1853
intro 5390
intro 5391
mp 907 1853 5392
intro 5393
dne 5394
mp 300 5389 5395
intro 5396
mp 908 1853 1853
intro 5398
intro 5399
mp 910 1853 5400
intro 5401
dne 5402
mp 908 5397 5403
intro 5404
mp 910 1853 5272
intro 5406
dne 5407
mp 258 5405 5408
intro 5409
mp 911 5410 1853
mp 5297 1853 5411
intro 5412
gen 5413
mp 913 1853 5414
intro 5415
dne 5416
mp 5296 1853 5417
intro 5418
gen 5419
mp 916 1853 5420
intro 5421
dne 5422
intro 5423
gen 5424
mp 920 5295 5425
intro 5426
imp 944 89
all 5428
imp 5429 89
imp 892 5430
all 5431
imp 917 89
all 5433
imp 5434 89
ind 892
spec 5433 51 1853
mp 312 5437 1853
intro 5438
mp 5435 5436 5439
imp 4494 89
all 5441
imp 5442 89
spec 5441 58 1853
* 638 112
s 5445
+ 5446 1
= 5447 4445
imp 5448 89
all 5449
imp 5450 89
+ 4450 5445
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 5459 89
imp 4442 5460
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
imp 978 5471
spec 888 5 1853
spec 5472 1 5473
mp 847 5474 1853
mp 886 5444 5475
intro 5476
mp 5443 1853 5477
intro 5478
gen 5479
mp 891 1853 5480
intro 5481
dne 5482
intro 5483
gen 5484
mp 5432 5440 5485
mp 893 5427 5486
intro 5487
* 638 127
s 5489
+ 5490 1
= 5491 4445
imp 5492 89
all 5493
imp 5494 89
+ 4450 5489
= 17 5496
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
imp 5495 5501
imp 5502 89
imp 5503 89
imp 4442 5504
imp 5505 89
imp 5506 89
imp 258 5507
imp 5508 89
imp 5509 89
all 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
* 848 446
s 5516
+ 5517 1
= 5518 4556
imp 5519 89
all 5520
imp 5521 89
+ 4561 5516
= 17 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5522 5528
imp 5529 89
imp 5530 89
imp 4553 5531
imp 5532 89
imp 5533 89
imp 258 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
= 7 459
imp 5543 89
all 5544
imp 5545 89
* 1 459
+ 5547 5
= 590 5548
imp 5549 89
all 5550
imp 5551 89
imp 5552 89
imp 5546 5553
imp 5554 89
imp 5555 277
imp 4550 5556
all 5557
all 5558
imp 5559 89
imp 5530 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
all 5566
imp 606 277
imp 4626 5568
all 5569
all 5570
imp 5571 89
imp 4645 5572
imp 5573 89
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
all 5578
imp 5579 89
* 380 17
= 798 767
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 764 5586
imp 5587 89
imp 5588 277
imp 758 5589
all 5590
all 5591
imp 5592 89
imp 754 5593
imp 5594 89
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
all 5601
all 5602
spec 790 5 1853
spec 5603 1 5604
spec 788 380 5605
spec 5580 5581 5606
* 1022 590
s 5608
+ 5609 1
= 5610 4632
imp 5611 89
all 5612
imp 5613 89
+ 4637 5608
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 4629 5623
imp 5624 89
imp 5625 89
imp 258 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
all 5632
imp 5633 89
= 169 1321
imp 5635 89
all 5636
imp 5637 89
imp 5638 297
all 5639
all 5640
* 1222 597
s 5642
+ 5643 1
s 1222
* 5645 5
s 5646
= 5644 5647
imp 5648 89
all 5649
imp 5650 89
* 1 5647
+ 5652 5642
= 17 5653
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5651 5658
imp 5659 89
imp 5660 89
imp 5641 5661
imp 5662 89
imp 5663 89
imp 258 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
= 112 251
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 249 5677
imp 5678 89
= 446 289
imp 5680 89
all 5681
imp 5682 89
imp 5683 89
imp 287 5684
imp 5685 89
imp 4850 5686
imp 4626 5687
all 5688
all 5689
= 112 5615
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
imp 5614 5695
imp 5696 89
imp 5697 89
imp 5690 5698
imp 5699 89
imp 5700 89
imp 5679 5701
imp 5702 89
imp 5703 89
all 5704
imp 5705 89
spec 5670 5 1853
spec 5704 1 1853
= 243 5326
imp 5709 89
all 5710
imp 5711 89
+ 5331 51
= 127 5713
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
imp 5712 5718
imp 5719 89
= 313 848
imp 5721 89
all 5722
imp 5723 89
= 313 1022
imp 5725 89
all 5726
imp 5727 89
* 51 127
s 5729
= 7 5730
imp 5731 89
all 5732
imp 5733 89
* 1 5730
+ 5735 5
= 446 5736
imp 5737 89
all 5738
imp 5739 89
imp 5740 89
imp 5734 5741
imp 5742 89
imp 5743 5321
imp 5728 5744
spec 5558 0 1853
spec 5745 51 5746
spec 317 446 1853
mp 5724 5747 5748
mp 5720 5749 1853
mp 258 1853 5750
= 5 597
imp 5752 89
* 281 446
s 5754
= 280 5755
imp 5756 89
all 5757
imp 5758 89
* 1 5755
+ 5760 278
= 590 5761
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
imp 5759 5766
imp 5767 89
+ 281 1
= 5769 1222
imp 5770 89
all 5771
imp 5772 89
+ 4972 1
= 5774 1187
imp 5775 89
all 5776
imp 5777 89
* 4972 590
s 5779
= 7 5780
imp 5781 89
all 5782
imp 5783 89
* 1 5780
+ 5785 5
= 597 5786
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
imp 5784 5791
imp 5792 89
* 4972 127
s 5794
= 7 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 5
= 446 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5793 5808
imp 5778 5809
imp 774 5555
imp 5638 5811
all 5812
spec 5813 6 1853
spec 5810 58 5814
= 5774 6
imp 5816 89
all 5817
imp 5818 89
imp 5025 5819
spec 175 6 1853
spec 5820 597 5821
mp 1116 5822 1853
mp 5773 5815 5823
= 740 798
imp 5825 89
all 5826
imp 5827 89
* 380 590
s 5829
= 7 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 5
= 597 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
= 4971 5780
imp 5844 89
all 5845
imp 5846 89
+ 5785 4274
= 597 5848
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
imp 5847 5853
imp 5854 89
imp 5843 5855
imp 5828 5856
* 281 597
s 5858
= 280 5859
imp 5860 89
all 5861
imp 5862 89
* 1 5859
+ 5864 278
= 765 5865
imp 5866 89
all 5867
imp 5868 89
imp 5869 89
imp 5863 5870
imp 5871 89
imp 774 5872
imp 1218 5873
all 5874
spec 5875 5 1853
spec 5857 1 5876
mp 1116 5877 1853
all 5813
= 169 1778
imp 5880 89
all 5881
imp 5882 89
imp 5883 808
all 5884
all 5885
= 740 1187
imp 5887 89
all 5888
imp 5889 89
imp 699 5843
imp 5890 5891
imp 5886 5892
= 169 1085
imp 5894 89
all 5895
imp 5896 89
* 168 798
s 5898
= 7 5899
imp 5900 89
all 5901
imp 5902 89
* 1 5899
+ 5904 5
= 1036 5905
imp 5906 89
all 5907
imp 5908 89
imp 5909 89
imp 5903 5910
imp 5911 89
imp 5912 774
imp 5897 5913
all 5914
all 5915
imp 5555 774
imp 5638 5917
imp 5916 5918
all 5919
* 168 1036
s 5921
= 7 5922
imp 5923 89
all 5924
imp 5925 89
* 1 5922
+ 5927 5
= 1179 5928
imp 5929 89
all 5930
imp 5931 89
imp 5932 89
imp 5926 5933
imp 5934 89
imp 5935 807
imp 589 5936
all 5937
all 5938
imp 606 807
imp 815 5940
imp 5939 5941
all 5942
all 5943
* 168 1179
s 5945
= 7 5946
imp 5947 89
all 5948
imp 5949 89
* 1 5946
+ 5951 5
= 1084 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
= 1036 599
imp 5960 89
all 5961
imp 5962 89
imp 5963 89
imp 596 5964
imp 5965 89
imp 5959 5966
imp 589 5967
all 5968
all 5969
= 765 718
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 716 5975
imp 5976 89
imp 5977 5912
imp 815 5978
imp 5970 5979
all 5980
all 5981
all 5982
* 168 1084
s 5984
= 7 5985
imp 5986 89
all 5987
imp 5988 89
* 1 5985
+ 5990 5
= 1047 5991
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
imp 5998 606
imp 589 5999
all 6000
all 6001
imp 822 5935
imp 815 6003
imp 6002 6004
all 6005
all 6006
all 6007
all 6008
= 1076 800
imp 6010 89
all 6011
imp 6012 89
imp 6013 89
imp 797 6014
imp 6015 89
imp 6016 606
imp 589 6017
all 6018
all 6019
= 1084 599
imp 6021 89
all 6022
imp 6023 89
imp 6024 89
imp 596 6025
imp 6026 89
imp 822 6027
imp 815 6028
imp 6020 6029
all 6030
all 6031
all 6032
all 6033
all 6034
spec 831 446 1853
spec 6035 127 6036
spec 6009 112 6037
spec 5983 17 6038
spec 5944 1022 6039
spec 5920 5 6040
spec 5893 1 6041
mp 5879 6042 1853
mp 4550 6043 1853
mp 277 6044 1853
mp 5555 5878 6045
mp 5768 5824 6046
intro 6047
= 25 765
imp 6049 89
all 6050
imp 6051 89
imp 3859 89
imp 6053 5025
imp 121 6054
spec 210 5 1853
spec 6055 597 6056
= 740 6
imp 6058 89
all 6059
imp 6060 89
imp 6061 121
spec 349 5 1853
spec 6062 597 6063
mp 4550 6064 1853
mp 6052 6057 6065
mp 5753 6066 1853
mp 1116 6048 6067
mp 296 1853 6068
intro 6069
* 6 17
s 6071
+ 6072 1
s 6
* 6074 127
s 6075
= 6073 6076
imp 6077 89
all 6078
imp 6079 89
* 1 6076
+ 6081 6071
= 446 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6080 6087
imp 6088 89
subst 4762 5 597 1853 4764
+ 1189 1
s 1187
* 6092 127
s 6093
= 6091 6094
imp 6095 89
all 6096
imp 6097 89
* 1 6094
+ 6099 1188
= 446 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6098 6105
imp 6106 89
* 1222 112
s 6108
= 7 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 5
= 127 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
= 1023 6109
imp 6123 89
all 6124
imp 6125 89
+ 6114 597
= 127 6127
imp 6128 89
all 6129
imp 6130 89
imp 6131 89
imp 6126 6132
imp 6133 89
* 1187 127
s 6135
= 2190 6136
imp 6137 89
all 6138
imp 6139 89
* 1 6136
+ 6141 765
= 446 6142
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
imp 6140 6147
imp 6148 89
= 7 6136
imp 6150 89
all 6151
imp 6152 89
+ 6141 5
= 446 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
imp 6161 4058
imp 6149 6162
* 1321 446
s 6164
= 169 6165
imp 6166 89
all 6167
imp 6168 89
* 1 6165
+ 6170 17
= 590 6171
imp 6172 89
all 6173
imp 6174 89
imp 6175 89
imp 6169 6176
imp 6177 89
= 7 6165
imp 6179 89
all 6180
imp 6181 89
+ 6170 5
= 590 6183
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
imp 6182 6188
imp 6189 89
imp 6190 104
imp 6178 6191
all 6192
= 169 5830
imp 6194 89
all 6195
imp 6196 89
+ 5835 17
= 597 6198
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 6197 6203
imp 6204 89
imp 5843 104
imp 6205 6206
all 6207
all 6208
= 765 540
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 538 6214
imp 6215 89
= 765 692
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 691 6221
imp 6222 89
imp 6223 104
imp 6216 6224
all 6225
all 6226
all 6227
spec 705 112 1853
spec 6228 17 6229
spec 6209 597 6230
spec 6193 590 6231
spec 6163 1 6232
* 1222 446
s 6234
= 1023 6235
imp 6236 89
all 6237
imp 6238 89
* 1 6235
+ 6240 597
= 590 6241
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6239 6246
imp 6247 89
= 2190 1222
imp 6249 89
all 6250
imp 6251 89
= 2315 1187
imp 6253 89
all 6254
imp 6255 89
* 1187 590
s 6257
= 7 6258
imp 6259 89
all 6260
imp 6261 89
* 1 6258
+ 6263 5
= 597 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6262 6269
imp 6270 89
imp 6271 6161
imp 6256 6272
spec 5813 597 1853
spec 6273 590 6274
spec 92 1022 1853
mp 6252 6275 6276
mp 6248 6277 1853
mp 6134 6233 6278
= 169 503
imp 6280 89
all 6281
imp 6282 89
* 1 503
+ 6284 17
= 446 6285
imp 6286 89
all 6287
imp 6288 89
imp 6289 89
imp 6283 6290
imp 6291 89
subst 6292 5 597 1853 1853
mp 6122 6279 6293
subst 6107 590 1 6294 1853
subst 6089 597 5 6090 6295
mp 296 1853 6296
intro 6297
mp 5753 6070 6298
intro 6299
dne 6300
intro 6301
intro 6302
gen 6303
gen 6304
mp 4553 1853 6305
mp 5530 6306 1853
intro 6307
mp 5533 5751 6308
intro 6309
mp 5536 5708 6310
intro 6311
mp 5706 5707 6312
intro 6313
intro 6314
mp 5559 1853 1853
intro 6316
intro 6317
mp 5561 1853 6318
intro 6319
dne 6320
mp 5559 6315 6321
intro 6322
mp 5530 1853 1853
intro 6324
intro 6325
mp 5561 1853 6326
intro 6327
dne 6328
mp 5530 6323 6329
intro 6330
mp 5562 6331 1853
mp 5672 1853 6332
intro 6333
gen 6334
mp 5564 1853 6335
intro 6336
dne 6337
mp 5634 1853 6338
intro 6339
gen 6340
mp 5567 5607 6341
intro 6342
dne 6343
intro 6344
mp 754 1853 1853
intro 6346
intro 6347
mp 837 1853 6348
intro 6349
dne 6350
mp 754 6345 6351
intro 6352
mp 835 1853 1853
intro 6354
intro 6355
mp 837 1853 6356
intro 6357
dne 6358
mp 835 6353 6359
intro 6360
mp 838 1853 1853
intro 6362
intro 6363
mp 840 1853 6364
intro 6365
dne 6366
mp 838 6361 6367
intro 6368
mp 840 1853 5272
intro 6370
dne 6371
mp 258 6369 6372
intro 6373
mp 841 6374 1853
mp 5542 1853 6375
intro 6376
gen 6377
mp 843 1853 6378
intro 6379
dne 6380
mp 5515 1853 6381
intro 6382
gen 6383
mp 846 1853 6384
intro 6385
dne 6386
intro 6387
gen 6388
gen 6389
mp 889 5488 6390
intro 6391
* 380 597
s 6393
= 7 6394
imp 6395 89
all 6396
imp 6397 89
* 1 6394
+ 6399 5
= 765 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6398 6405
imp 6406 89
imp 6407 89
all 6408
imp 807 89
all 6410
imp 6411 89
= 1036 270
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 268 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
all 6422
spec 417 590 1853
spec 6423 446 6424
spec 6412 5 6425
= 169 6394
imp 6427 89
all 6428
imp 6429 89
+ 6399 17
= 765 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6430 6436
imp 6437 89
* 636 765
s 6439
= 7 6440
imp 6441 89
all 6442
imp 6443 89
* 1 6440
+ 6445 5
= 798 6446
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
imp 6444 6451
imp 6452 89
* 636 590
s 6454
= 169 6455
imp 6456 89
all 6457
imp 6458 89
* 1 6455
+ 6460 17
= 597 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6459 6466
imp 6467 89
= 7 6455
imp 6469 89
all 6470
imp 6471 89
+ 6460 5
= 597 6473
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
imp 6472 6478
imp 6479 89
imp 6480 104
imp 6468 6481
* 638 597
s 6483
= 169 6484
imp 6485 89
all 6486
imp 6487 89
* 1 6484
+ 6489 17
= 765 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
= 7 6484
imp 6498 89
all 6499
imp 6500 89
+ 6489 5
= 765 6502
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
imp 6501 6507
imp 6508 89
imp 6509 104
imp 6497 6510
all 6511
* 380 765
s 6513
= 169 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 17
= 798 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
= 7 6514
imp 6528 89
all 6529
imp 6530 89
+ 6519 5
= 798 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6531 6537
imp 6538 89
imp 6539 104
imp 6527 6540
all 6541
all 6542
= 1036 540
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 538 6548
imp 6549 89
= 1036 692
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 691 6555
imp 6556 89
imp 6557 104
imp 6550 6558
all 6559
all 6560
all 6561
spec 705 446 1853
spec 6562 127 6563
spec 6543 17 6564
spec 6512 1 6565
spec 6482 5 6566
= 740 127
imp 6568 89
all 6569
imp 6570 89
= 637 446
imp 6572 89
all 6573
imp 6574 89
imp 6453 6480
imp 6575 6576
imp 758 5913
all 6578
spec 6579 17 1853
spec 6577 1 6580
mp 6571 6581 1853
mp 6407 6582 1853
mp 4970 6567 6583
mp 5159 6584 1853
subst 6453 1 5 6585 1853
mp 6438 1853 6586
intro 6587
gen 6588
mp 6409 6426 6589
intro 6590
dne 6591
intro 6592
intro 6593
intro 6594
gen 6595
gen 6596
gen 6597
gen 6598
gen 6599
gen 6600
gen 6601
mp 832 6392 6602
intro 6603
imp 445 365
imp 326 6605
all 6606
+ 446 17
+ 6608 1
= 6609 5
imp 6610 89
all 6611
imp 6612 89
imp 6613 89
imp 6607 6614
imp 6615 89
imp 6616 89
imp 326 6617
imp 6618 89
imp 6619 89
all 6620
+ 1312 1
= 6622 5
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
imp 368 6627
imp 6628 89
imp 6629 89
imp 326 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
spec 378 113 1853
spec 6635 5 6636
imp 807 277
imp 948 6638
all 6639
all 6640
imp 6641 89
imp 1004 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 774 725
imp 758 6651
all 6652
all 6653
imp 6654 89
all 6655
= 1991 5
imp 6657 89
all 6658
imp 6659 89
imp 2576 365
imp 326 6661
all 6662
= 1030 5
imp 6664 89
all 6665
imp 6666 89
imp 807 725
imp 948 6668
all 6669
all 6670
imp 6671 89
all 6672
imp 6673 89
imp 6667 6674
imp 6663 6675
imp 326 6676
imp 5912 725
imp 589 6678
all 6679
all 6680
imp 6681 89
all 6682
imp 6683 89
imp 2308 6684
imp 368 6685
imp 326 6686
all 6687
= 1179 599
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 596 6693
imp 6694 89
imp 6695 725
imp 589 6696
all 6697
all 6698
imp 6699 89
all 6700
imp 6701 89
imp 5021 6702
imp 368 6703
imp 326 6704
all 6705
all 6706
spec 738 127 1853
spec 6707 112 6708
spec 6688 17 6709
spec 6677 1 6710
mp 326 6711 1853
mp 6607 6712 1853
= 1991 6608
imp 6714 89
all 6715
imp 6716 89
= 1030 1312
imp 6718 89
all 6719
imp 6720 89
imp 6626 6667
imp 6721 6722
= 2125 17
imp 6724 89
all 6725
imp 6726 89
imp 108 2308
imp 6727 6728
all 6729
+ 127 5
spec 125 127 1853
spec 6730 6731 6732
spec 6723 1 6733
= 6731 6731
spec 6715 5 1853
refl 6731
law 6737
mp 6735 6736 6738
intro 6739
mp 6717 6734 6740
mp 6613 6741 1853
mp 6660 6713 6742
imp 5912 277
imp 1116 6744
all 6745
all 6746
imp 6747 89
imp 1916 6748
imp 6749 89
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
= 637 5446
imp 6757 89
all 6758
imp 6759 89
* 1 5446
+ 6761 127
= 5 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6760 6767
imp 6768 89
= 127 5548
imp 6770 89
all 6771
imp 6772 89
imp 6773 89
imp 5546 6774
imp 6775 89
= 112 5548
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 5546 6781
imp 6782 89
imp 6776 6783
imp 948 6784
all 6785
all 6786
imp 6787 89
imp 6769 6788
imp 6789 89
imp 6790 89
all 6791
imp 2576 494
imp 326 6793
all 6794
= 8 590
imp 6796 89
all 6797
imp 6798 89
imp 6799 575
imp 326 6800
all 6801
* 848 127
s 6803
= 169 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 17
= 5 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
= 446 599
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 596 6822
imp 6823 89
imp 6824 613
imp 1116 6825
all 6826
all 6827
imp 6828 89
imp 6817 6829
imp 6830 89
imp 6831 89
all 6832
imp 6833 89
imp 361 6834
imp 6802 6835
imp 571 6836
imp 361 450
imp 326 6838
all 6839
= 5 5152
imp 6841 89
all 6842
imp 6843 89
imp 6844 89
imp 5151 6845
imp 6846 89
= 590 767
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 764 6852
imp 6853 89
= 112 767
imp 6855 89
all 6856
imp 6857 89
imp 6858 89
imp 764 6859
imp 6860 89
imp 6854 6861
imp 589 6862
all 6863
all 6864
imp 6865 89
imp 6847 6866
imp 6867 89
imp 6868 89
all 6869
imp 6870 89
imp 445 6871
imp 6840 6872
imp 441 6873
all 6874
spec 629 1 1853
spec 628 5 6876
spec 6875 112 6877
spec 6837 17 6878
mp 322 6879 1853
mp 6795 6880 1853
= 6622 17
imp 6882 89
all 6883
imp 6884 89
= 113 1312
imp 6886 89
all 6887
imp 6888 89
= 128 2788
imp 6890 89
all 6891
imp 6892 89
+ 2788 1
= 6894 5
imp 6895 89
all 6896
imp 6897 89
imp 6898 710
imp 6893 6899
= 1991 17
imp 6901 89
all 6902
imp 6903 89
imp 108 6660
imp 6904 6905
all 6906
spec 125 17 1853
spec 6907 6608 6908
spec 6900 5 6909
+ 17 446
= 6911 6608
spec 6887 446 1853
+ 1 112
= 113 6914
spec 15 17 1853
spec 6915 446 6916
mp 6912 6913 6917
intro 6918
mp 6889 6910 6919
mp 6885 6920 1853
mp 117 6881 6921
= 2053 1458
imp 6923 89
all 6924
imp 6925 89
+ 1463 590
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 5935 277
imp 1453 6935
all 6936
all 6937
imp 6938 89
imp 6934 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
spec 6945 1 1853
imp 807 6783
imp 948 6949
all 6950
all 6951
imp 6952 89
imp 6769 6953
imp 6954 89
spec 6751 17 1853
mp 6769 1853 1853
= 446 5836
imp 6958 89
all 6959
imp 6960 89
imp 6961 89
imp 5834 6962
imp 6963 89
= 127 5836
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
imp 5834 6969
imp 6970 89
imp 6964 6971
imp 5017 6972
= 446 767
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
imp 764 6978
imp 6979 89
imp 6854 6980
imp 1453 6981
all 6982
spec 6983 5 1853
spec 6973 1 6984
mp 948 6985 1853
* 380 798
s 6987
= 7 6988
imp 6989 89
all 6990
imp 6991 89
* 1 6988
+ 6993 5
= 1036 6994
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 6992 6999
imp 7000 89
imp 7001 6964
imp 5017 7002
imp 5935 6854
imp 1453 7004
all 7005
spec 7006 5 1853
spec 7003 1 7007
mp 948 7008 1853
mp 807 7009 1853
mp 6776 6986 7010
intro 7011
intro 7012
gen 7013
gen 7014
mp 6952 6957 7015
intro 7016
mp 6955 6956 7017
intro 7018
mp 6753 6948 7019
intro 7020
intro 7021
mp 6787 1853 1853
intro 7023
intro 7024
mp 6789 1853 7025
intro 7026
dne 7027
mp 6787 7022 7028
intro 7029
intro 6957
intro 7031
mp 6789 1853 7032
intro 7033
dne 7034
mp 6769 7030 7035
intro 7036
mp 6790 7037 1853
mp 6947 1853 7038
intro 7039
gen 7040
mp 6792 6922 7041
intro 7042
dne 7043
mp 6756 1853 7044
intro 7045
gen 7046
mp 6656 6743 7047
intro 7048
dne 7049
intro 7050
mp 6613 1853 1853
intro 7052
intro 7053
mp 6615 1853 7054
intro 7055
dne 7056
mp 6613 7051 7057
intro 7058
mp 6607 1853 1853
intro 7060
intro 7061
mp 6615 1853 7062
intro 7063
dne 7064
mp 6607 7059 7065
intro 7066
mp 6616 1853 1853
intro 7068
intro 7069
mp 6618 1853 7070
intro 7071
dne 7072
mp 6616 7067 7073
intro 7074
mp 326 1853 1853
intro 7076
intro 7077
mp 6618 1853 7078
intro 7079
dne 7080
mp 326 7075 7081
intro 7082
mp 6619 7083 1853
mp 6650 1853 7084
intro 7085
gen 7086
mp 6621 6637 7087
intro 7088
dne 7089
gen 7090
gen 7091
gen 7092
gen 7093
mp 791 6604 7094
intro 7095
= 169 127
imp 7097 89
all 7098
imp 7099 89
imp 774 6783
imp 7100 7101
all 7102
all 7103
imp 7104 89
all 7105
imp 7106 89
imp 361 7107
all 7108
spec 7108 5 1853
spec 92 5 1853
mp 1547 7110 7111
intro 7112
= 169 636
imp 7114 89
all 7115
imp 7116 89
imp 7117 7101
all 7118
all 7119
imp 7120 89
all 7121
imp 7122 89
imp 501 7123
imp 7108 7124
all 7125
= 2 17
imp 7127 89
all 7128
imp 7129 89
imp 262 726
all 7131
all 7132
imp 7133 89
all 7134
imp 7135 89
imp 7130 7136
ind 7108
= 0 270
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 268 7143
imp 7144 89
imp 5555 7145
imp 262 7146
all 7147
all 7148
spec 7134 0 1853
spec 181 5 1853
= 740 0
imp 7152 89
all 7153
imp 7154 89
imp 97 5025
imp 7155 7156
spec 5038 0 5039
spec 7157 5 7158
mp 262 7159 1853
spec 97 5 1853
mp 7130 7160 7161
mp 1542 7151 7162
intro 7163
dne 7164
intro 7165
intro 7166
gen 7167
gen 7168
mp 7149 7150 7169
intro 7170
intro 7171
mp 7137 7138 7172
mp 361 1853 1853
= 169 638
imp 7175 89
all 7176
imp 7177 89
imp 807 613
imp 7178 7179
all 7180
all 7181
imp 7182 89
all 7183
imp 7184 89
imp 5843 89
all 7186
imp 774 89
all 7188
imp 7189 89
= 798 270
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 268 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
all 7200
spec 417 446 1853
spec 7201 127 7202
spec 7190 5 7203
imp 5912 6861
imp 852 7205
all 7206
all 7207
imp 7208 89
all 7209
imp 7210 89
* 636 446
s 7212
= 169 7213
imp 7214 89
all 7215
imp 7216 89
* 1 7213
+ 7218 17
= 5 7219
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
imp 7217 7224
imp 7225 89
imp 6980 6861
imp 758 7227
all 7228
all 7229
imp 7230 89
imp 7226 7231
imp 7232 89
imp 7233 89
all 7234
= 313 446
imp 7236 89
all 7237
imp 7238 89
= 59 590
imp 7240 89
all 7241
imp 7242 89
imp 2576 7243
imp 326 7244
all 7245
* 638 590
s 7247
= 169 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 17
= 5 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
= 590 800
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 797 7266
imp 7267 89
= 112 800
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 797 7273
imp 7274 89
imp 7268 7275
imp 948 7276
all 7277
all 7278
imp 7279 89
imp 7261 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 2576 7285
imp 7246 7286
imp 7239 7287
= 313 590
imp 7289 89
all 7290
imp 7291 89
= 59 597
imp 7293 89
all 7294
imp 7295 89
imp 361 7296
imp 326 7297
all 7298
= 5 6431
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 6430 7304
imp 7305 89
= 597 5905
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 5903 7311
imp 7312 89
= 112 5905
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
imp 5903 7318
imp 7319 89
imp 7313 7320
imp 589 7321
all 7322
all 7323
imp 7324 89
imp 7306 7325
imp 7326 89
imp 7327 89
all 7328
imp 7329 89
imp 6799 7330
imp 7299 7331
imp 7292 7332
all 7333
= 765 599
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 596 7339
imp 7340 89
imp 7341 613
imp 589 7342
all 7343
all 7344
imp 7345 89
imp 585 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 361 7351
imp 578 7352
imp 571 7353
all 7354
all 7355
spec 629 5 1853
spec 7356 112 7357
spec 7334 17 7358
spec 7288 1 7359
mp 441 7360 1853
= 8 597
imp 7362 89
all 7363
imp 7364 89
imp 7365 7243
imp 326 7366
spec 7367 1 1853
mp 326 7368 1853
= 128 590
imp 7370 89
all 7371
imp 7372 89
= 25 446
imp 7374 89
all 7375
imp 7376 89
imp 6660 108
imp 7377 7378
spec 125 1 1853
spec 124 112 7380
spec 7379 446 7381
mp 445 7382 1853
mp 7373 7383 1853
mp 6799 7369 7384
intro 7385
intro 7386
gen 7387
mp 453 7361 7388
= 2125 127
imp 7390 89
all 7391
imp 7392 89
imp 5021 108
imp 6052 7394
spec 124 590 7380
spec 7395 112 7396
* 636 597
s 7398
= 7 7399
imp 7400 89
all 7401
imp 7402 89
* 1 7399
+ 7404 5
= 765 7405
imp 7406 89
all 7407
imp 7408 89
imp 7409 89
imp 7403 7410
imp 7411 89
= 8 765
imp 7413 89
all 7414
imp 7415 89
imp 7412 7416
= 8 798
imp 7418 89
all 7419
imp 7420 89
imp 807 7421
all 7422
= 8 1036
imp 7424 89
all 7425
imp 7426 89
imp 6419 7427
all 7428
all 7429
spec 634 590 1853
spec 7430 446 7431
spec 7423 17 7432
spec 7417 1 7433
mp 5843 7434 1853
mp 7365 7397 7435
mp 7393 7436 1853
mp 445 7389 7437
imp 5935 7275
imp 4439 7439
all 7440
all 7441
imp 7442 89
all 7443
imp 7444 89
spec 7443 1 1853
= 5 446
imp 7447 89
= 740 597
imp 7449 89
all 7450
imp 7451 89
= 590 6532
imp 7453 89
all 7454
imp 7455 89
imp 7456 89
imp 6531 7457
imp 7458 89
= 127 6532
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
imp 6531 7464
imp 7465 89
imp 7459 7466
imp 7452 7467
= 446 5905
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 5903 7473
imp 7474 89
imp 7313 7475
imp 1116 7476
all 7477
spec 7478 5 1853
spec 7468 1 7479
mp 758 7480 1853
* 380 1036
s 7482
= 7 7483
imp 7484 89
all 7485
imp 7486 89
* 1 7483
+ 7488 5
= 1179 7489
imp 7490 89
all 7491
imp 7492 89
imp 7493 89
imp 7487 7494
imp 7495 89
imp 7496 7459
imp 7452 7497
imp 5959 7313
imp 1116 7499
all 7500
spec 7501 5 1853
spec 7498 1 7502
mp 758 7503 1853
mp 5912 7504 1853
mp 6980 7481 7505
intro 7506
spec 6055 446 6056
spec 6062 446 6063
mp 852 7509 1853
mp 3902 7508 7510
mp 7448 7511 1853
mp 758 7507 7512
mp 6861 1853 7513
intro 7514
* 6 765
s 7516
= 169 7517
imp 7518 89
all 7519
imp 7520 89
* 1 7517
+ 7522 17
= 127 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7521 7528
imp 7529 89
subst 4762 5 446 1853 4764
* 848 798
s 7532
= 7 7533
imp 7534 89
all 7535
imp 7536 89
* 1 7533
+ 7538 5
= 1036 7539
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
imp 7537 7544
imp 7545 89
* 1022 765
s 7547
= 7 7548
imp 7549 89
all 7550
imp 7551 89
* 1 7548
+ 7553 5
= 127 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7552 7559
imp 7560 89
= 637 7533
imp 7562 89
all 7563
imp 7564 89
+ 7538 127
= 1036 7566
imp 7567 89
all 7568
imp 7569 89
imp 7570 89
imp 7565 7571
imp 7572 89
* 1022 1036
s 7574
= 1046 7575
imp 7576 89
all 7577
imp 7578 89
* 1 7575
+ 7580 446
= 1179 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7579 7586
imp 7587 89
= 7 7575
imp 7589 89
all 7590
imp 7591 89
+ 7580 5
= 1179 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7592 7598
imp 7599 89
imp 7600 2677
imp 7588 7601
* 1222 1179
s 7603
= 169 7604
imp 7605 89
all 7606
imp 7607 89
* 1 7604
+ 7609 17
= 1084 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7608 7615
imp 7616 89
= 7 7604
imp 7618 89
all 7619
imp 7620 89
+ 7609 5
= 1084 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7621 7627
imp 7628 89
imp 7629 104
imp 7617 7630
all 7631
* 380 1084
s 7633
= 169 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 17
= 1047 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
= 7 7634
imp 7648 89
all 7649
imp 7650 89
+ 7639 5
= 1047 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7651 7657
imp 7658 89
imp 7659 104
imp 7647 7660
all 7661
all 7662
= 1076 540
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 538 7668
imp 7669 89
= 1076 692
imp 7671 89
all 7672
imp 7673 89
imp 7674 89
imp 691 7675
imp 7676 89
imp 7677 104
imp 7670 7678
all 7679
all 7680
all 7681
spec 705 798 1853
spec 7682 765 7683
spec 7663 446 7684
spec 7632 112 7685
spec 7602 1 7686
mp 7573 7687 1853
mp 7546 7688 1853
subst 7561 112 1 7689 1853
intro 7690
* 6 1036
s 7692
= 169 7693
imp 7694 89
all 7695
imp 7696 89
* 1 7693
+ 7698 17
= 1179 7699
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 7697 7704
imp 7705 89
subst 4099 446 5 7531 4160
subst 7706 5 446 7707 1853
mp 7546 7691 7708
subst 7530 446 5 7531 7709
mp 6861 1853 7710
intro 7711
mp 7448 7515 7712
intro 7713
dne 7714
intro 7715
intro 7716
gen 7717
gen 7718
mp 7208 7446 7719
intro 7720
intro 7721
mp 7230 1853 1853
intro 7723
intro 7724
mp 7232 1853 7725
intro 7726
dne 7727
mp 7230 7722 7728
intro 7729
mp 7226 1853 1853
intro 7731
intro 7732
mp 7232 1853 7733
intro 7734
dne 7735
mp 7226 7730 7736
intro 7737
mp 7233 7738 1853
mp 7445 1853 7739
intro 7740
gen 7741
mp 7235 7438 7742
intro 7743
dne 7744
mp 7211 1853 7745
intro 7746
gen 7747
mp 7187 7204 7748
intro 7749
dne 7750
mp 7185 1853 7751
intro 7752
gen 7753
mp 7106 7174 7754
intro 7755
dne 7756
intro 7757
= 25 168
imp 7759 89
all 7760
imp 7761 89
imp 186 108
imp 7762 7763
spec 124 193 7380
spec 7764 17 7765
spec 102 1 1853
mp 102 7766 7767
mp 501 7768 1853
mp 361 7758 7769
intro 7770
intro 7771
gen 7772
mp 7126 7173 7773
mp 7109 7113 7774
intro 7775
intro 7776
intro 7777
gen 7778
gen 7779
gen 7780
gen 7781
mp 739 7096 7782
intro 7783
+ 548 5
= 7785 446
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
imp 691 7790
imp 7791 89
+ 548 17
= 7793 446
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 538 7798
imp 7799 89
= 740 7213
imp 7801 89
all 7802
imp 7803 89
* 7213 1
+ 7805 112
= 7806 590
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7804 7811
imp 7812 89
= 7 7213
imp 7814 89
all 7815
imp 7816 89
+ 7805 5
= 7818 590
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7817 7823
imp 7824 89
imp 7825 3859
imp 7813 7826
* 7248 1
+ 7828 17
= 7829 597
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7252 7834
imp 7835 89
= 7 7248
imp 7837 89
all 7838
imp 7839 89
+ 7828 5
= 7841 597
imp 7842 89
all 7843
imp 7844 89
imp 7845 89
imp 7840 7846
imp 7847 89
imp 7848 104
imp 7836 7849
all 7850
= 662 765
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 661 7856
imp 7857 89
= 386 765
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 384 7863
imp 7864 89
imp 7865 104
imp 7858 7866
all 7867
all 7868
spec 681 127 1853
spec 7869 263 7870
spec 7851 5 7871
spec 7827 1 7872
+ 7218 5
= 590 7874
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
imp 7817 7879
imp 7880 89
imp 7881 7825
* 592 1
+ 7883 5
= 7884 597
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
imp 596 7889
imp 7890 89
imp 606 7891
all 7892
= 765 270
imp 7894 89
all 7895
imp 7896 89
imp 7897 89
imp 268 7898
imp 7899 89
= 400 765
imp 7901 89
all 7902
imp 7903 89
imp 7904 89
imp 268 7905
imp 7906 89
imp 7900 7907
all 7908
all 7909
spec 686 127 1853
spec 7910 112 7911
spec 7893 17 7912
spec 7882 5 7913
mp 547 7914 1853
mp 7800 7873 7915
spec 7882 1 7913
mp 699 7917 1853
mp 7792 7916 7918
intro 7919
intro 7920
gen 7921
gen 7922
gen 7923
gen 7924
gen 7925
mp 706 7784 7926
intro 7927
mp 268 1853 1853
intro 7929
intro 7930
mp 276 1853 7931
intro 7932
dne 7933
mp 268 1853 7934
mp 274 1853 1853
intro 7936
intro 7937
mp 276 1853 7938
intro 7939
dne 7940
spec 7795 1 1853
* 506 5
+ 7943 17
= 7944 1
subst 4164 127 270 1853 4328
= 7944 42
= 548 539
spec 66 264 1853
spec 7948 1 7949
refl 400
law 7951
subst 7947 399 269 7950 7952
subst 7945 270 127 7946 7953
mp 401 7942 7954
intro 7955
mp 7797 1853 7956
intro 7957
gen 7958
mp 273 7941 7959
intro 7960
dne 7961
mp 404 7935 7962
intro 7963
intro 7964
gen 7965
gen 7966
gen 7967
gen 7968
mp 687 7928 7969
intro 7970
imp 648 89
all 7972
+ 643 17
= 644 7974
= 4303 6914
imp 7976 2585
spec 4312 17 4313
spec 7977 643 7978
+ 4670 127
= 7980 1
+ 4658 112
+ 4670 112
= 7982 7983
imp 361 3859
imp 121 7985
spec 214 5 1853
spec 7986 1 7987
= 740 638
imp 7989 89
all 7990
imp 7991 89
= 637 848
imp 7993 89
all 7994
imp 7995 89
+ 952 112
= 7997 590
+ 4658 127
= 7999 590
imp 8000 204
imp 7998 8001
imp 7996 8002
= 1046 1022
imp 8004 89
all 8005
imp 8006 89
+ 1120 127
= 8008 597
* 848 1
+ 8010 446
= 8011 597
imp 8012 204
imp 8009 8013
imp 8007 8014
all 8015
= 2053 1222
imp 8017 89
all 8018
imp 8019 89
+ 1457 446
= 8021 765
* 1022 1
+ 8023 17
= 8024 765
imp 8025 204
imp 8022 8026
imp 8020 8027
all 8028
all 8029
= 637 1187
imp 8031 89
all 8032
imp 8033 89
+ 1223 112
= 8035 798
* 1222 1
+ 8037 17
= 8038 798
imp 8039 204
imp 8036 8040
imp 8034 8041
all 8042
all 8043
all 8044
= 644 1036
= 647 1036
imp 8047 204
imp 8046 8048
imp 642 8049
all 8050
all 8051
all 8052
all 8053
spec 656 446 1853
spec 8054 127 8055
spec 8045 17 8056
spec 8030 112 8057
spec 8016 1 8058
spec 8003 5 8059
mp 7992 8060 1853
mp 648 8061 1853
mp 645 8062 1853
mp 108 7988 8063
= 1046 848
imp 8065 89
all 8066
imp 8067 89
= 7980 590
= 7982 590
imp 8070 361
imp 8069 8071
imp 8068 8072
= 2053 1022
imp 8074 89
all 8075
imp 8076 89
+ 1120 446
= 8078 597
+ 8010 127
= 8080 597
imp 8081 204
imp 8079 8082
imp 8077 8083
all 8084
= 1023 1222
imp 8086 89
all 8087
imp 8088 89
+ 1457 590
= 8090 765
imp 8091 8026
imp 8089 8092
all 8093
all 8094
spec 8045 112 8056
spec 8095 17 8096
spec 8085 5 8097
spec 8073 1 8098
mp 642 8099 1853
mp 645 8100 1853
mp 648 8101 1853
mp 204 8064 8102
subst 4762 5 1 8103 4764
subst 3860 1 5 8104 3934
refl 7974
law 8106
subst 7984 5 1 8105 8107
= 1 7997
refl 647
law 8110
subst 8109 647 446 1853 8111
subst 4148 647 7974 8108 8112
subst 7981 446 7974 8113 1853
mp 7975 7979 8114
mp 2584 1853 8115
intro 8116
gen 8117
mp 7973 1853 8118
intro 8119
dne 8120
mp 37 1853 8121
intro 8122
gen 8123
mp 665 1853 8124
intro 8125
dne 8126
intro 8127
mp 673 1853 1853
intro 8129
intro 8130
mp 675 1853 8131
intro 8132
dne 8133
mp 673 8128 8134
intro 8135
mp 384 1853 1853
intro 8137
intro 8138
mp 675 1853 8139
intro 8140
dne 8141
mp 384 8136 8142
intro 8143
mp 676 8144 1853
intro 8145
mp 666 1853 1853
intro 8147
intro 8148
mp 668 1853 8149
intro 8150
dne 8151
mp 666 8146 8152
intro 8153
mp 661 1853 1853
intro 8155
intro 8156
mp 668 1853 8157
intro 8158
dne 8159
mp 661 8154 8160
intro 8161
mp 669 8162 1853
intro 8163
intro 8164
gen 8165
gen 8166
gen 8167
gen 8168
mp 682 7971 8169
intro 8170
s 7980
+ 8172 1
= 8173 7980
imp 8174 89
all 8175
imp 8176 89
spec 181 644 1853
+ 7997 1
= 8179 7980
imp 8180 89
all 8181
imp 8182 89
= 8173 7997
imp 8184 89
all 8185
imp 8186 89
+ 5197 446
s 8188
+ 8189 1
* 848 17
+ 8191 127
= 8190 8192
imp 8193 89
all 8194
imp 8195 89
+ 8192 1
= 8197 5
imp 8198 89
all 8199
imp 8200 89
= 8190 5
imp 8202 89
all 8203
imp 8204 89
imp 8201 8205
imp 8196 8206
* 1022 127
+ 8208 590
s 8209
+ 8210 1
= 8211 17
imp 8212 89
all 8213
imp 8214 89
= 8211 5
imp 8216 89
all 8217
imp 8218 89
imp 108 8219
imp 8215 8220
all 8221
s 644
spec 125 8223 1853
spec 8222 647 8224
spec 8207 644 8225
+ 4670 638
+ 8227 1
= 8228 7997
imp 8229 89
all 8230
imp 8231 89
= 8173 8227
imp 8233 89
all 8234
imp 8235 89
+ 5197 848
= 8190 8237
imp 8238 89
all 8239
imp 8240 89
+ 8237 1
= 8242 5
imp 8243 89
all 8244
imp 8245 89
imp 8246 8205
imp 8241 8247
+ 643 636
spec 8222 8249 8224
spec 8248 647 8250
+ 4670 636
+ 8252 1
= 8253 8227
imp 8254 89
all 8255
imp 8256 89
= 8173 8252
imp 8258 89
all 8259
imp 8260 89
+ 5197 638
= 8190 8262
imp 8263 89
all 8264
imp 8265 89
+ 8262 1
= 8267 5
imp 8268 89
all 8269
imp 8270 89
imp 8271 8205
imp 8266 8272
+ 643 380
spec 8222 8274 8224
spec 8273 8249 8275
= 8223 8274
= 8172 1
imp 8278 8205
spec 110 8223 1853
spec 8279 8274 8280
= 1 8252
addS 643 112
law 8283
refl 8274
law 8285
subst 8282 8274 8223 8284 8286
mp 8277 8281 8287
mp 8261 8276 8288
+ 4670 1
= 8290 4670
imp 8291 89
all 8292
imp 8293 89
+ 5197 1
= 8295 5197
imp 8296 89
all 8297
imp 8298 89
+ 5197 5
= 8267 8300
imp 8301 89
all 8302
imp 8303 89
imp 2571 8304
imp 8299 8305
+ 8208 1
= 8307 8208
imp 8308 89
all 8309
imp 8310 89
+ 8208 17
+ 8312 1
+ 8208 5
= 8313 8314
imp 8315 89
all 8316
imp 8317 89
imp 108 8318
imp 8311 8319
all 8320
+ 6234 1
= 8322 112
imp 8323 89
all 8324
imp 8325 89
+ 6234 17
+ 8327 1
= 8328 135
imp 8329 89
all 8330
imp 8331 89
imp 108 8332
imp 8326 8333
all 8334
all 8335
spec 144 643 1853
spec 8336 643 8337
spec 8321 380 8338
spec 8306 636 8339
spec 92 643 1853
mp 8294 8340 8341
mp 642 8342 1853
mp 8257 8289 8343
mp 8236 8251 8344
+ 952 1
= 8346 7997
imp 8347 89
all 8348
imp 8349 89
= 8228 952
imp 8351 89
all 8352
imp 8353 89
= 8242 8191
imp 8355 89
all 8356
imp 8357 89
+ 8191 1
= 8359 5
imp 8360 89
all 8361
imp 8362 89
imp 8363 8246
imp 8358 8364
+ 8208 1022
+ 8366 1
= 8367 17
imp 8368 89
all 8369
imp 8370 89
= 8367 5
imp 8372 89
all 8373
imp 8374 89
imp 108 8375
imp 8371 8376
all 8377
spec 125 8249 1853
spec 8378 646 8379
spec 8365 647 8380
* 638 168
+ 8382 1
= 8383 952
imp 8384 89
all 8385
imp 8386 89
= 8228 8382
imp 8388 89
all 8389
imp 8390 89
* 848 380
= 8242 8392
imp 8393 89
all 8394
imp 8395 89
+ 8392 1
= 8397 5
imp 8398 89
all 8399
imp 8400 89
imp 8401 8246
imp 8396 8402
* 636 6
spec 8378 8404 8379
spec 8403 646 8405
= 8249 8404
= 8227 1
imp 8408 8246
spec 110 8249 1853
spec 8409 8404 8410
= 1 8382
mulS 636 5
law 8413
refl 8404
law 8415
subst 8412 8404 8249 8414 8416
mp 8407 8411 8417
mp 8391 8406 8418
= 8397 1120
imp 8420 89
all 8421
imp 8422 89
imp 5025 8423
imp 5196 8424
= 1023 1022
imp 8426 89
all 8427
imp 8428 89
* 1022 17
+ 8430 1
= 8431 1457
imp 8432 89
all 8433
imp 8434 89
imp 108 8435
imp 8429 8436
all 8437
= 2190 112
imp 8439 89
all 8440
imp 8441 89
* 1222 17
+ 8443 1
= 8444 148
imp 8445 89
all 8446
imp 8447 89
imp 108 8448
imp 8442 8449
all 8450
all 8451
spec 157 636 1853
spec 8452 636 8453
spec 8438 6 8454
spec 8425 1 8455
mp 5192 8456 5231
mp 186 8457 1853
mp 8387 8419 8458
mp 8354 8381 8459
= 647 647
spec 8348 17 1853
mp 8461 8462 8111
intro 8463
mp 8350 8460 8464
mp 8232 8345 8465
mp 8187 8226 8466
= 647 644
= 7997 1
imp 8469 8201
spec 110 647 1853
spec 8470 644 8471
= 1 7980
refl 644
law 8474
subst 8473 644 446 1853 8475
subst 8469 446 644 8476 1853
mp 8468 8472 8477
mp 8183 8467 8478
mp 8177 8178 8479
intro 8480
imp 204 89
spec 236 1 1853
spec 235 5 8483
mp 8482 8484 1853
mp 186 8481 8485
intro 8486
dne 8487
intro 8488
intro 8489
intro 8490
gen 8491
gen 8492
gen 8493
gen 8494
gen 8495
gen 8496
mp 657 8171 8497
intro 8498
+ 5 269
= 8500 127
spec 7375 269 1853
* 5 506
+ 17 8503
= 8504 1
= 25 42
spec 15 5 1853
spec 8506 269 8507
subst 8505 270 127 7946 8508
mp 8501 8502 8509
intro 8510
mp 7377 1853 8511
intro 8512
gen 8513
mp 273 7941 8514
intro 8515
dne 8516
intro 8517
gen 8518
gen 8519
gen 8520
gen 8521
mp 635 8499 8522
intro 8523
= 7 127
imp 8525 89
all 8526
imp 8527 89
* 6 446
s 8529
* 8530 1
* 7213 17
s 8532
= 8531 8533
imp 8534 89
all 8535
imp 8536 89
imp 8528 8537
all 8538
imp 8539 89
all 8540
imp 204 450
imp 326 8542
all 8543
* 6 590
s 8545
* 8546 1
* 5830 17
s 8548
= 8547 8549
imp 8550 89
all 8551
imp 8552 89
imp 501 8553
all 8554
imp 8555 89
all 8556
imp 8557 89
imp 8544 8558
imp 441 8559
spec 520 17 1853
spec 8560 5 8561
mp 571 8562 1853
mp 578 8563 1853
+ 7218 112
= 5 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 7804 8570
imp 8571 89
imp 774 6861
imp 758 8573
all 8574
all 8575
imp 8576 89
imp 8572 8577
imp 8578 89
imp 8579 89
all 8580
imp 8581 89
s 7943
* 505 446
+ 8584 17
* 8583 8585
+ 446 8586
= 8587 540
imp 8588 89
all 8589
imp 8590 89
imp 8591 89
imp 538 8592
imp 8593 89
* 7248 112
s 8595
* 7247 597
+ 8597 127
* 8596 8598
+ 597 8599
= 8600 599
imp 8601 89
all 8602
imp 8603 89
imp 8604 89
imp 596 8605
imp 8606 89
imp 606 8607
imp 589 8608
all 8609
all 8610
imp 8611 89
imp 8594 8612
imp 8613 89
s 399
* 263 127
+ 8616 5
* 8615 8617
+ 127 8618
spec 8580 8619 1853
= 25 505
imp 8621 89
all 8622
imp 8623 89
imp 121 6061
spec 175 5 1853
spec 8625 263 8626
= 128 505
imp 8628 89
all 8629
imp 8630 89
= 25 127
imp 8632 89
all 8633
imp 8634 89
imp 6660 121
imp 1769 8636
= 128 17
imp 8638 89
all 8639
imp 8640 89
imp 108 710
imp 8641 8642
all 8643
spec 125 5 1853
spec 8644 112 8645
spec 8637 263 8646
mp 8635 8647 1853
+ 5729 1
= 8649 505
imp 8650 89
all 8651
imp 8652 89
= 128 5729
imp 8654 89
all 8655
imp 8656 89
* 51 446
= 1991 8658
imp 8659 89
all 8660
imp 8661 89
+ 8658 1
= 8663 5
imp 8664 89
all 8665
imp 8666 89
imp 8667 6660
imp 8662 8668
= 1030 17
imp 8670 89
all 8671
imp 8672 89
imp 108 6667
imp 8673 8674
all 8675
spec 125 112 1853
spec 8676 5325 8677
spec 8669 263 8678
= 112 5325
imp 2677 6660
spec 110 112 1853
spec 8681 5325 8682
= 1 5729
spec 56 112 1853
refl 5325
law 8686
subst 8684 5325 112 8685 8687
mp 8680 8683 8688
mp 8657 8679 8689
= 8663 643
imp 8691 89
all 8692
imp 8693 89
imp 6660 8694
imp 4773 8695
= 313 638
imp 8697 89
all 8698
imp 8699 89
+ 4913 1
= 8701 952
imp 8702 89
all 8703
imp 8704 89
imp 108 8705
imp 8700 8706
all 8707
= 8701 148
imp 8709 89
all 8710
imp 8711 89
imp 108 8712
imp 571 8713
all 8714
all 8715
spec 157 51 1853
spec 8716 168 8717
spec 8708 112 8718
spec 8696 112 8719
mp 4769 8720 4782
spec 92 112 1853
mp 1682 8721 8722
mp 8653 8690 8723
mp 8631 8648 8724
mp 8624 8627 8725
mp 538 1853 8726
* 1 8617
+ 8728 127
* 8729 264
+ 8730 5
= 8619 8731
spec 8589 8729 1853
s 548
* 8734 8585
+ 446 8735
* 1 8585
+ 8737 446
* 8738 506
+ 8739 17
= 8736 8740
s 7805
* 7212 590
+ 8743 5
* 8742 8744
+ 590 8745
* 1 8744
+ 8747 590
* 8748 7213
+ 8749 5
= 8746 8750
all 8751
s 7828
* 7247 17
+ 8754 5
* 8753 8755
+ 17 8756
* 1 8755
+ 8758 17
* 8759 7248
+ 8760 5
= 8757 8761
all 8762
all 8763
spec 533 263 1853
spec 8764 127 8765
spec 8752 5 8766
spec 8741 1 8767
mp 8732 8733 8768
intro 8769
mp 8591 8727 8770
intro 8771
mp 8594 1853 8772
= 7883 8599
imp 8774 89
all 8775
imp 8776 89
* 6394 1
= 8778 5
imp 8779 89
all 8780
imp 8781 89
+ 765 5
= 8783 6431
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 6430 8788
imp 8789 89
imp 8782 8790
imp 6438 8791
+ 8743 112
* 8533 8793
= 169 6440
imp 8795 89
all 8796
imp 8797 89
+ 6445 17
= 798 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
* 6440 1
= 8807 5
imp 8808 89
all 8809
imp 8810 89
+ 798 5
= 8812 8799
imp 8813 89
all 8814
imp 8815 89
imp 8816 89
imp 8798 8817
imp 8818 89
imp 8811 8819
imp 8806 8820
all 8821
= 169 6988
imp 8823 89
all 8824
imp 8825 89
+ 6993 17
= 1036 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
* 6988 1
= 8835 5
imp 8836 89
all 8837
imp 8838 89
+ 1036 5
= 8840 8827
imp 8841 89
all 8842
imp 8843 89
imp 8844 89
imp 8826 8845
imp 8846 89
imp 8839 8847
imp 8834 8848
all 8849
all 8850
= 1179 540
imp 8852 89
all 8853
imp 8854 89
imp 8855 89
imp 538 8856
imp 8857 89
+ 1179 5
= 8859 540
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 538 8864
imp 8865 89
imp 552 8866
imp 8858 8867
all 8868
all 8869
all 8870
spec 566 590 1853
spec 8871 446 8872
spec 8851 5 8873
spec 8822 1 8874
spec 8792 8794 8875
mp 606 8876 1853
= 7883 8596
imp 8878 89
all 8879
imp 8880 89
* 848 597
s 8882
* 8883 127
s 8884
= 8778 8885
imp 8886 89
all 8887
imp 8888 89
* 8885 5
= 8778 8890
imp 8891 89
all 8892
imp 8893 89
imp 8889 8894
= 8807 17
imp 8896 89
all 8897
imp 8898 89
= 8807 69
imp 8900 89
all 8901
imp 8902 89
imp 8899 8903
all 8904
spec 346 8530 1853
spec 8905 8533 8906
spec 8895 8793 8907
= 7 590
imp 8909 89
all 8910
imp 8911 89
* 6 597
s 8913
* 8914 1
= 8915 8885
imp 8916 89
all 8917
imp 8918 89
imp 8912 8919
spec 8920 5 1853
mp 589 8921 1853
mp 8881 8908 8922
mp 8777 8877 8923
intro 8924
intro 8925
gen 8926
gen 8927
mp 8611 8773 8928
intro 8929
mp 8614 8620 8930
intro 8931
mp 8582 1853 8932
intro 8933
gen 8934
mp 8541 8564 8935
intro 8936
dne 8937
intro 8938
intro 8939
intro 8940
gen 8941
gen 8942
gen 8943
gen 8944
mp 630 8524 8945
intro 8946
mp 538 1853 1853
intro 8948
intro 8949
mp 546 1853 8950
intro 8951
dne 8952
mp 538 1853 8953
mp 544 1853 1853
intro 8955
intro 8956
mp 546 1853 8957
intro 8958
dne 8959
+ 590 17
= 8961 8565
imp 8962 89
all 8963
imp 8964 89
= 7805 17
imp 8966 89
all 8967
+ 7253 127
= 1683 8969
imp 8970 89
all 8971
imp 8972 89
* 8 7213
+ 8974 112
= 8961 8975
spec 8971 8 1853
* 18 7248
+ 8978 127
= 6914 8979
* 5 7213
+ 8981 112
subst 3985 590 8982 1853 4094
* 17 7248
+ 8984 127
+ 8985 1
= 8986 8979
* 7248 5
= 1 8988
refl 7805
law 8990
subst 8989 7805 17 1853 8991
subst 4672 17 7805 8992 4680
+ 8985 8988
= 8994 1
* 127 446
* 1 8996
* 5 8996
+ 2703 112
+ 8998 8999
+ 5 9000
+ 4096 9001
+ 8997 9002
+ 1 9003
= 1 8979
= 8979 1
+ 8998 2703
+ 5 9007
+ 4096 9008
+ 8997 9009
+ 1 9010
+ 9011 112
* 446 590
* 5 9013
* 17 9013
+ 9015 2705
+ 17 9016
+ 3784 9017
+ 9014 9018
+ 5 9019
+ 9020 127
= 9021 1
+ 9010 112
+ 1 9023
+ 9019 127
+ 5 9025
= 9026 8
= 9025 1
+ 9009 112
+ 8997 9029
+ 9018 127
+ 9014 9031
+ 9014 1
= 9032 9033
= 9031 1
+ 9008 112
+ 4096 9036
+ 9017 127
+ 3784 9038
+ 3784 1
= 9039 9040
= 9038 1
+ 9007 112
+ 5 9043
+ 9016 127
+ 17 9045
= 9046 25
+ 9016 1
+ 2705 1
+ 9015 9049
= 9048 9050
* 590 597
* 112 9052
+ 9053 5
+ 9054 1
+ 9053 8
= 9055 9056
all 9057
spec 23 8998 1853
spec 9058 2703 9059
spec 9051 112 9060
refl 9044
law 9062
subst 9047 9043 9000 9061 9063
+ 9017 1
+ 17 9048
= 9065 9066
+ 112 8
= 159 9068
all 9069
spec 23 5 1853
spec 9070 9007 9071
spec 9067 112 9072
subst 9042 9044 9001 9064 9073
refl 9037
law 9075
subst 9041 9036 9001 9074 9076
+ 9018 1
+ 3784 9065
= 9078 9079
+ 3786 5
+ 9081 1
+ 3786 8
= 9082 9083
all 9084
spec 23 4096 1853
spec 9085 9008 9086
spec 9080 112 9087
subst 9035 9037 9002 9077 9088
refl 9030
law 9090
subst 9034 9029 9002 9089 9091
+ 9019 1
+ 9014 9078
= 9093 9094
* 17 9052
+ 9096 5
+ 9097 1
+ 9096 8
= 9098 9099
all 9100
spec 23 8997 1853
spec 9101 9009 9102
spec 9095 112 9103
subst 9028 9030 9003 9092 9104
refl 9024
law 9106
subst 9027 9023 9003 9105 9107
+ 9020 1
+ 5 9093
= 9109 9110
spec 23 1 1853
spec 22 9010 9112
spec 9111 112 9113
subst 9022 9024 9004 9108 9114
= 8979 4303
= 8978 1
+ 8996 446
+ 51 9118
* 13 9119
+ 5 17
+ 9013 590
+ 51 9122
* 9121 9123
= 9124 1
+ 8997 4096
+ 1 9126
+ 9127 9008
+ 9014 3784
+ 5 9129
+ 9130 9017
= 9131 1
+ 9126 9008
+ 1 9133
+ 9129 9017
+ 5 9135
= 9136 8
+ 9129 1
+ 9014 9040
= 9138 9139
spec 9101 4096 9102
spec 9140 9008 9141
refl 9134
law 9143
subst 9137 9133 9010 9142 9144
+ 9130 1
+ 5 9138
= 9146 9147
spec 22 9126 9112
spec 9148 9008 9149
subst 9132 9134 9011 9145 9150
* 1 9119
* 5 9119
+ 9152 9153
* 5 9123
* 17 9123
+ 9155 9156
= 9157 1
+ 9127 9153
+ 9130 9156
= 9160 9146
= 9156 1
* 5 9118
+ 2281 9163
* 17 51
* 17 9122
+ 9165 9166
= 9167 1
+ 5 9163
+ 17 9166
= 9170 25
+ 9013 1
* 17 9172
+ 9015 70
= 9173 9174
* 112 8
+ 148 335
= 9176 9177
all 9178
spec 74 5 1853
spec 9179 8996 9180
spec 9175 446 9181
refl 9169
law 9183
subst 9171 9163 9007 9182 9184
+ 1 9166
= 9167 9186
spec 53 5 1853
refl 9164
law 9189
subst 9187 2281 5 9188 9190
subst 9168 9169 9008 9185 9191
* 17 313
+ 9165 70
= 9193 9194
spec 9179 51 9180
spec 9195 9118 9196
subst 9162 9164 9008 9192 9197
refl 9159
law 9199
subst 9161 9153 9008 9198 9200
+ 1 9156
= 9157 9202
= 9155 1
* 1 9118
+ 52 9205
* 5 9122
+ 2281 9207
= 9208 1
+ 1 9205
+ 5 9207
= 9211 8
* 5 9172
+ 9014 59
= 9213 9214
spec 74 1 1853
spec 73 8996 9216
spec 9215 446 9217
refl 9210
law 9219
subst 9212 9205 9126 9218 9220
+ 1 9207
= 9208 9222
refl 9206
law 9224
subst 9223 52 1 2284 9225
subst 9209 9210 9127 9221 9226
* 5 313
+ 2281 59
= 9228 9229
spec 73 51 9216
spec 9230 9118 9231
subst 9204 9206 9127 9227 9232
refl 9154
law 9234
subst 9203 9152 9127 9233 9235
subst 9158 9159 9128 9201 9236
* 9121 1
+ 59 70
= 9238 9239
spec 80 1 1853
spec 79 5 9241
spec 9240 9119 9242
subst 9125 9154 9128 9237 9243
subst 9125 9128 9011 9151 9244
* 13 7213
* 9121 7248
= 9247 9238
= 7248 1
+ 9118 51
+ 9122 51
= 9251 1
+ 51 446
+ 8996 9253
+ 9013 313
+ 51 9172
= 9255 9256
+ 9052 8
+ 9052 1
+ 5 9259
= 9258 9260
all 9261
spec 34 8996 1853
spec 9262 51 9263
spec 9257 446 9264
+ 446 51
+ 8996 9266
+ 590 51
+ 9013 9268
= 9269 9172
+ 1 590
= 1030 9271
spec 15 446 1853
spec 9272 51 9273
refl 9267
law 9275
subst 9270 9266 9253 9274 9276
+ 9122 1
+ 9013 1030
= 9278 9279
+ 9052 5
+ 9281 1
= 9282 9258
all 9283
spec 23 8996 1853
spec 9284 446 9285
spec 9280 51 9286
subst 9252 9267 9254 9277 9287
subst 9252 9254 9119 9265 9288
s 9118
= 1 9251
+ 9118 0
s 9292
+ 9122 0
s 9294
= 9295 193
add0 9118
law 9297
refl 9293
law 9299
subst 9296 9292 9118 9298 9300
addS 9118 0
law 9302
subst 9252 9293 9290 9301 9303
refl 9250
law 9305
subst 9291 9250 9290 9304 9306
= 7248 193
= 7247 1
+ 51 127
* 9310 446
* 9253 590
= 9312 1
+ 446 8996
spec 9272 8996 9273
+ 8658 8996
* 51 590
+ 9317 9013
+ 1 9013
= 9318 9319
spec 56 446 1853
refl 9316
law 9322
subst 9320 8658 446 9321 9323
* 9253 1
* 446 1
+ 55 9326
= 9325 9327
+ 51 5
* 9329 1
+ 55 59
= 9330 9331
all 9332
spec 80 51 1853
spec 9333 127 9334
spec 9328 446 9335
subst 9313 9316 9314 9324 9336
subst 9313 9314 9118 9315 9337
= 7247 2696
= 638 1
+ 127 51
= 1991 4308
spec 15 127 1853
spec 9342 51 9343
= 1 9266
= 9266 1
s 1984
+ 446 0
s 9348
= 9349 193
add0 127
law 9351
refl 9347
law 9353
subst 9350 1984 127 9352 9354
addS 127 0
law 9356
subst 9346 9347 636 9355 9357
refl 9341
law 9359
subst 9345 9341 636 9358 9360
subst 9340 9341 9310 9344 9361
refl 7212
law 9363
subst 9339 636 9310 9362 9364
subst 9309 9311 9118 9338 9365
refl 7213
law 9367
subst 9308 7212 9118 9366 9368
subst 9249 9290 9250 9307 9369
subst 9249 9250 9119 9289 9370
refl 9246
law 9372
subst 9248 7213 9119 9371 9373
= 8978 7253
spec 8506 1 8507
refl 8974
law 9377
subst 9375 8 13 9376 9378
subst 9117 9246 9120 9374 9379
subst 9117 9120 9011 9245 9380
refl 8975
law 9382
subst 9116 8974 9011 9381 9383
subst 9006 9012 9004 9115 9384
subst 9005 8975 9004 9385 9383
+ 9001 9127
+ 2705 127
+ 9015 9388
+ 17 9389
+ 9390 9130
= 9391 1
+ 4096 9000
+ 8997 9393
+ 1 9394
+ 5 9395
+ 3784 9389
+ 9014 9397
+ 5 9398
+ 17 9399
= 9400 1
+ 5 9394
+ 1 9402
+ 17 9398
+ 5 9404
= 9405 8
= 9404 1
+ 5 9393
+ 8997 9408
+ 17 9397
+ 9014 9410
= 9411 9033
+ 17 9040
+ 3784 25
= 9413 9414
+ 5 113
= 9068 9416
all 9417
spec 34 5 1853
spec 9418 4096 9419
spec 9415 9000 9420
refl 9409
law 9422
subst 9412 9408 9002 9421 9423
+ 17 9033
+ 9014 25
= 9425 9426
spec 9418 8997 9419
spec 9427 9393 9428
subst 9407 9409 9003 9424 9429
refl 9403
law 9431
subst 9406 9402 9003 9430 9432
spec 9418 1 9419
spec 32 9394 9434
subst 9401 9403 9004 9433 9435
+ 9000 9127
+ 5 9437
+ 9389 9130
+ 17 9439
= 9440 25
= 9439 1
+ 4096 8999
+ 8997 9443
+ 1 9444
+ 8998 9445
+ 3784 9388
+ 9014 9447
+ 5 9448
+ 9015 9449
= 9450 1
+ 8998 9444
+ 1 9452
+ 9015 9448
+ 5 9454
= 9455 8
= 9454 1
+ 8998 9443
+ 8997 9458
+ 9015 9447
+ 9014 9460
= 9461 9033
+ 9015 9040
+ 9015 1
+ 3784 9464
= 9463 9465
+ 9053 1
+ 5 9467
= 9056 9468
all 9469
spec 34 8998 1853
spec 9470 4096 9471
spec 9466 8999 9472
refl 9459
law 9474
subst 9462 9458 9393 9473 9475
+ 9015 9033
+ 9014 9464
= 9477 9478
spec 9470 8997 9471
spec 9479 9443 9480
subst 9457 9459 9394 9476 9481
refl 9453
law 9483
subst 9456 9452 9394 9482 9484
+ 9015 8
+ 5 9464
= 9486 9487
spec 9470 1 9471
spec 9488 9444 9489
subst 9451 9453 9395 9485 9490
+ 8999 9127
+ 8998 9492
+ 9388 9130
+ 9015 9494
= 9495 9464
= 9494 1
+ 4096 112
+ 8997 9498
+ 1 9499
+ 2703 9500
+ 3784 127
+ 9014 9502
+ 5 9503
+ 2705 9504
= 9505 1
+ 2703 9499
+ 1 9507
+ 2705 9503
+ 5 9509
= 9510 8
= 9509 1
+ 2703 9498
+ 8997 9513
+ 2705 9502
+ 9014 9515
= 9516 9033
+ 2705 9040
+ 3784 9049
= 9518 9519
* 112 597
+ 9521 8
+ 9521 1
+ 5 9523
= 9522 9524
all 9525
spec 34 2703 1853
spec 9526 4096 9527
spec 9520 112 9528
refl 9514
law 9530
subst 9517 9513 9443 9529 9531
+ 2705 9033
+ 9014 9049
= 9533 9534
spec 9526 8997 9527
spec 9535 9498 9536
subst 9512 9514 9444 9532 9537
refl 9508
law 9539
subst 9511 9507 9444 9538 9540
+ 2705 8
+ 5 9049
= 9542 9543
spec 9526 1 9527
spec 9544 9499 9545
subst 9506 9508 9445 9541 9546
+ 112 9127
+ 2703 9548
+ 127 9130
+ 2705 9550
= 9551 9049
= 9550 1
+ 112 9126
+ 1 9554
+ 127 9129
+ 5 9556
= 9557 8
= 9556 1
+ 112 4096
+ 8997 9560
+ 127 3784
+ 9014 9562
= 9563 9033
= 128 4303
spec 15 112 1853
spec 9565 4096 9566
refl 9561
law 9568
subst 9564 9560 9498 9567 9569
+ 127 9033
+ 9014 128
= 9571 9572
+ 446 8
+ 5 1991
= 9574 9575
all 9576
spec 34 112 1853
spec 9577 8997 9578
spec 9573 4096 9579
subst 9559 9561 9499 9570 9580
refl 9555
law 9582
subst 9558 9554 9499 9581 9583
+ 127 8
+ 5 128
= 9585 9586
spec 9577 1 9578
spec 9587 9126 9588
subst 9553 9555 9500 9584 9589
refl 9549
law 9591
subst 9552 9548 9500 9590 9592
+ 9388 1
+ 2705 128
= 9594 9595
+ 9521 5
+ 9597 1
= 9598 9522
all 9599
spec 23 2703 1853
spec 9600 112 9601
spec 9596 9127 9602
subst 9497 9549 9501 9593 9603
subst 9497 9501 9445 9547 9604
refl 9493
law 9606
subst 9496 9492 9445 9605 9607
+ 9389 1
+ 9015 9594
= 9609 9610
spec 9058 8999 9059
spec 9611 9127 9612
subst 9442 9493 9446 9608 9613
subst 9442 9446 9395 9491 9614
refl 9438
law 9616
subst 9441 9437 9395 9615 9617
+ 9390 1
+ 17 9609
= 9619 9620
spec 9070 9000 9071
spec 9621 9127 9622
subst 9392 9438 9396 9618 9623
subst 9392 9396 9004 9436 9624
+ 9001 7805
+ 9390 8988
= 9627 9619
= 8988 1
* 9119 1
* 9123 5
= 9631 1
* 9118 1
+ 55 9633
* 9122 5
+ 244 9635
= 9636 1
+ 1 9633
+ 5 9635
= 9639 8
= 9635 1
* 8996 1
+ 9642 9326
* 9013 5
+ 9644 3792
= 9645 1
+ 8997 9326
+ 9014 3792
= 9648 9033
spec 2697 1 2698
refl 9647
law 9651
subst 9649 9326 4096 9650 9652
+ 1 3792
= 9645 9654
= 9644 1
* 127 4096
* 446 3784
= 9658 1
* 1 127
* 9660 446
* 2703 1
* 5 9326
= 9662 9663
spec 86 1 1853
spec 85 127 9665
spec 9664 446 9666
* 127 1
* 9668 446
* 2716 590
= 9670 2696
= 9326 4096
spec 66 127 1853
spec 9672 1 9673
refl 9669
law 9675
subst 9671 9668 9660 9674 9676
= 1 9670
* 2716 1
* 446 59
= 9679 9680
* 3792 1
* 590 59
= 9682 9683
all 9684
spec 86 127 1853
spec 9685 1 9686
spec 9681 446 9687
subst 9678 9669 9657 9688 9676
subst 9659 9669 9661 9677 9689
subst 9659 9661 8997 9667 9690
* 127 9326
* 446 3792
= 9693 9326
refl 9692
law 9695
subst 9694 9326 4096 9650 9696
* 9013 1
* 446 2669
= 9698 9699
spec 9685 446 9686
spec 9700 1 9701
subst 9656 9692 9657 9697 9702
subst 9656 9657 8997 9691 9703
refl 9643
law 9705
subst 9655 9642 8997 9704 9706
subst 9646 9647 9126 9653 9707
* 9122 1
+ 9698 2669
= 9709 9710
* 9281 1
* 9052 1
+ 9713 59
= 9712 9714
all 9715
spec 80 8996 1853
spec 9716 446 9717
spec 9711 1 9718
subst 9641 9643 9126 9708 9719
refl 9638
law 9721
subst 9640 9633 9126 9720 9722
+ 1 9635
= 9636 9724
spec 56 1 1853
refl 9634
law 9727
subst 9725 55 1 9726 9728
subst 9637 9638 9127 9723 9729
* 9123 1
+ 55 9709
= 9731 9732
spec 9333 9118 9334
spec 9733 1 9734
subst 9632 9634 9127 9730 9735
= 8988 64
subst 9737 7213 9119 9371 8991
subst 9629 9630 9127 9736 9738
refl 9626
law 9740
subst 9628 7805 9127 9739 9741
+ 1 8988
= 8994 9743
= 8985 1
= 8985 4303
= 8984 1
= 8984 70
refl 8981
law 9749
subst 9748 7213 9119 9371 9750
subst 9747 9153 9008 9198 9751
refl 8982
law 9753
subst 9746 8981 9008 9752 9754
subst 9745 9036 9001 9074 9755
+ 8982 7805
refl 9757
law 9758
subst 9744 8982 9001 9756 9759
subst 8995 9626 9387 9742 9760
subst 8995 9387 9004 9625 9761
subst 8995 9004 8975 9386 9762
subst 8987 7805 17 8993 9763
subst 8980 8982 590 8983 9764
mp 8976 8977 9765
intro 9766
mp 8973 1853 9767
intro 9768
gen 9769
mp 8968 1853 9770
intro 9771
dne 9772
mp 8965 1853 9773
intro 9774
gen 9775
mp 543 8960 9776
intro 9777
dne 9778
mp 557 8954 9779
intro 9780
intro 9781
intro 9782
gen 9783
gen 9784
gen 9785
gen 9786
gen 9787
mp 567 8947 9788
intro 9789
+ 3976 17
* 741 9791
+ 112 9792
= 9793 1
* 5 112
* 1 9795
* 1 2688
* 112 112
* 17 9798
* 1 9799
+ 17 2688
+ 5 9801
+ 9800 9802
+ 9797 9803
+ 9796 9804
+ 64 9805
* 5 9791
+ 9807 112
* 9808 636
+ 9809 17
= 1 9810
= 9810 1
+ 9800 9801
+ 9797 9813
+ 9796 9814
+ 64 9815
+ 9816 5
* 17 127
* 5 9818
* 112 127
* 5 9820
* 127 127
* 112 9822
* 5 9823
+ 112 9820
+ 9824 9825
+ 9821 9826
+ 9819 9827
+ 2686 9828
+ 9829 17
= 9830 1
+ 9815 5
+ 64 9832
+ 9828 17
+ 2686 9834
+ 2686 1
= 9835 9836
= 9834 1
+ 9814 5
+ 9796 9839
+ 9827 17
+ 9819 9841
+ 9819 1
= 9842 9843
= 9841 1
+ 9813 5
+ 9797 9846
+ 9826 17
+ 9821 9848
+ 9821 1
= 9849 9850
= 9848 1
+ 9801 5
+ 9800 9853
+ 9825 17
+ 9824 9855
+ 9824 1
= 9856 9857
= 9855 1
+ 5 2688
+ 17 9860
+ 112 25
+ 17 113
= 9862 9863
all 9587
spec 34 17 1853
spec 9865 5 9866
spec 9864 2688 9867
+ 2688 5
+ 17 9869
+ 9820 17
+ 112 9871
= 9872 113
+ 9820 1
+ 1 9820
= 9874 9875
spec 15 2688 1853
spec 9876 5 9877
refl 9870
law 9879
subst 9873 9869 9860 9878 9880
+ 9825 1
+ 112 9874
= 9882 9883
+ 6731 1
= 9885 9585
all 9886
spec 23 17 1853
spec 9887 2688 9888
spec 9884 5 9889
subst 9859 9870 9861 9881 9890
subst 9859 9861 9802 9868 9891
refl 9854
law 9893
subst 9858 9853 9802 9892 9894
+ 9826 1
+ 9824 9882
= 9896 9897
* 446 446
* 127 9899
* 17 9900
+ 9901 5
+ 9902 1
+ 9901 8
= 9903 9904
all 9905
spec 23 9800 1853
spec 9906 9801 9907
spec 9898 5 9908
subst 9852 9854 9803 9895 9909
refl 9847
law 9911
subst 9851 9846 9803 9910 9912
+ 9827 1
+ 9821 9896
= 9914 9915
* 17 8996
+ 9917 5
+ 9918 1
+ 9917 8
= 9919 9920
all 9921
spec 23 9797 1853
spec 9922 9813 9923
spec 9916 5 9924
subst 9845 9847 9804 9913 9925
refl 9840
law 9927
subst 9844 9839 9804 9926 9928
+ 9828 1
+ 9819 9914
= 9930 9931
* 112 446
* 17 9933
+ 9934 5
+ 9935 1
+ 9934 8
= 9936 9937
all 9938
spec 23 9796 1853
spec 9939 9814 9940
spec 9932 5 9941
subst 9838 9840 9805 9929 9942
refl 9833
law 9944
subst 9837 9832 9805 9943 9945
+ 9829 1
+ 2686 9930
= 9947 9948
+ 9869 1
+ 2688 8
= 9950 9951
all 9952
spec 23 64 1853
spec 9953 9815 9954
spec 9949 5 9955
subst 9831 9833 9806 9946 9956
= 9810 42
= 9809 1
+ 9797 17
+ 64 9960
+ 51 112
* 9961 9962
+ 9821 112
+ 2686 9964
* 9965 9310
= 9966 1
+ 64 9796
+ 9968 9814
+ 2686 9819
+ 9970 1
+ 2686 9843
= 9971 9972
spec 9953 9796 9954
spec 9973 9814 9974
* 64 9962
* 9960 9962
+ 9976 9977
* 2686 9310
* 9964 9310
+ 9979 9980
= 9981 1
+ 9968 9977
+ 9970 9980
= 9984 9971
= 9980 1
+ 9797 9800
+ 9987 9801
+ 9821 9824
+ 9989 1
+ 9821 9857
= 9990 9991
spec 9922 9800 9923
spec 9992 9801 9993
* 9797 9962
* 17 9962
+ 9995 9996
* 9821 9310
* 112 9310
+ 9998 9999
= 10000 1
+ 9987 9996
+ 9989 9999
= 10003 9990
= 9999 1
+ 9165 2688
* 112 51
+ 10007 9820
= 10008 9875
spec 53 17 1853
refl 10006
law 10011
subst 10009 9165 17 10010 10012
* 112 313
+ 10007 335
= 10014 10015
* 127 8
* 127 5
+ 10018 9668
= 10017 10019
all 10020
spec 74 17 1853
spec 10021 51 10022
spec 10016 112 10023
subst 10005 10006 9801 10013 10024
refl 10002
law 10026
subst 10004 9996 9801 10025 10027
+ 1 9999
= 10000 10029
= 9998 1
* 9797 51
* 9797 112
+ 10032 10033
* 9821 51
* 9821 127
+ 10035 10036
= 10037 1
+ 9797 10033
+ 9821 10036
= 10040 9850
= 10036 1
* 2688 112
* 1 10043
* 9820 127
* 5 10045
= 10046 59
* 9820 1
* 112 9668
= 10048 10049
* 10018 1
* 127 59
= 10051 10052
all 10053
spec 86 17 1853
spec 10054 112 10055
spec 10050 112 10056
refl 10044
law 10058
subst 10047 10043 9799 10057 10059
* 9821 1
* 5 10048
= 10061 10062
spec 85 2688 9665
spec 10063 112 10064
subst 10042 10044 9800 10060 10065
refl 10039
law 10067
subst 10041 10033 9800 10066 10068
+ 1 10036
= 10037 10070
spec 53 9797 1853
refl 10034
law 10073
subst 10071 10032 9797 10072 10074
subst 10038 10039 9987 10069 10075
* 9821 313
+ 10035 10061
= 10077 10078
* 9917 8
* 9917 5
* 9917 1
+ 10081 10082
= 10080 10083
all 10084
spec 74 9797 1853
spec 10085 51 10086
spec 10079 112 10087
subst 10031 10034 9987 10076 10088
refl 9997
law 10090
subst 10030 9995 9987 10089 10091
subst 10001 10002 9988 10028 10092
* 9964 1
+ 10061 335
= 10094 10095
* 9918 1
+ 10082 59
= 10097 10098
all 10099
spec 80 9797 1853
spec 10100 17 10101
spec 10096 9962 10102
subst 9986 9997 9988 10093 10103
subst 9986 9988 9814 9994 10104
refl 9983
law 10106
subst 9985 9977 9814 10105 10107
+ 1 9980
= 9981 10109
= 9979 1
* 64 51
* 64 112
+ 10112 10113
* 2686 51
* 2686 127
+ 10115 10116
= 10117 1
+ 64 10113
+ 2686 10116
= 10120 9836
* 2686 1
* 5 70
= 10122 10123
spec 85 5 9665
spec 10124 112 10125
refl 10119
law 10127
subst 10121 10113 9796 10126 10128
+ 1 10116
= 10117 10130
spec 53 64 1853
refl 10114
law 10133
subst 10131 10112 64 10132 10134
subst 10118 10119 9968 10129 10135
* 2686 313
+ 10115 10122
= 10137 10138
* 2688 8
* 2688 5
+ 10141 2752
= 10140 10142
all 10143
spec 74 64 1853
spec 10144 51 10145
spec 10139 112 10146
subst 10111 10114 9968 10136 10147
refl 9978
law 10149
subst 10110 9976 9968 10148 10150
subst 9982 9983 9969 10108 10151
* 9965 1
+ 10122 10094
= 10153 10154
* 9869 1
+ 2752 59
= 10156 10157
all 10158
spec 80 64 1853
spec 10159 9960 10160
spec 10155 9962 10161
subst 9967 9978 9969 10152 10162
subst 9967 9969 9816 9975 10163
* 9961 380
* 9965 636
= 10166 10153
= 636 1
+ 112 51
spec 9565 51 9566
= 1 9341
= 9341 1
s 1903
= 9347 193
add0 112
law 10175
refl 10173
law 10177
subst 10174 1903 112 10176 10178
addS 112 0
law 10180
subst 10172 10173 380 10179 10181
refl 10169
law 10183
subst 10171 10169 380 10182 10184
subst 10168 10169 9962 10170 10185
refl 10165
law 10187
subst 10167 380 9962 10186 10188
* 1 636
= 9809 10190
= 9808 1
+ 64 9797
+ 10193 17
+ 2686 9821
+ 10195 1
+ 2686 9850
= 10196 10197
spec 9953 9797 9954
spec 10198 17 10199
= 9808 6914
= 9807 1
* 1 9860
* 5 25
+ 2686 59
= 10204 10205
spec 73 5 9216
spec 10206 2688 10207
= 9807 59
= 9791 1
= 9791 42
= 9668 9660
spec 66 112 1853
spec 10212 17 10213
refl 523
law 10215
subst 10211 430 2688 10214 10216
subst 10210 9869 9860 9878 10217
refl 526
law 10219
subst 10209 523 9860 10218 10220
subst 10202 10203 10193 10208 10221
refl 527
law 10223
subst 10201 526 10193 10222 10224
subst 10192 10194 9961 10200 10225
refl 528
law 10227
subst 10191 527 9961 10226 10228
subst 9959 10165 9963 10189 10229
subst 9959 9963 9816 10164 10230
refl 529
law 10232
subst 9958 528 9816 10231 10233
subst 9812 9817 9806 9957 10234
subst 9811 529 9806 10235 10233
+ 9800 9860
+ 9797 10237
+ 9796 10238
+ 64 10239
+ 17 10240
+ 17 9820
+ 9824 10242
+ 9821 10243
+ 9819 10244
+ 2686 10245
+ 112 10246
= 10247 1
+ 17 10239
+ 64 10249
+ 112 10245
+ 2686 10251
= 10252 9836
= 10251 1
+ 17 10238
+ 9796 10255
+ 112 10244
+ 9819 10257
= 10258 9843
= 10257 1
+ 17 10237
+ 9797 10261
+ 112 10243
+ 9821 10263
= 10264 9850
= 10263 1
+ 9800 9861
+ 112 10242
+ 9824 10268
= 10269 9857
refl 10267
law 10271
subst 10270 9861 9802 9868 10272
+ 112 9857
+ 9824 113
= 10274 10275
spec 9865 9800 9866
spec 10276 9860 10277
subst 10266 10267 9803 10273 10278
refl 10262
law 10280
subst 10265 10261 9803 10279 10281
+ 112 9850
+ 9821 113
= 10283 10284
spec 9865 9797 9866
spec 10285 10237 10286
subst 10260 10262 9804 10282 10287
refl 10256
law 10289
subst 10259 10255 9804 10288 10290
+ 112 9843
+ 9819 113
= 10292 10293
spec 9865 9796 9866
spec 10294 10238 10295
subst 10254 10256 9805 10291 10296
refl 10250
law 10298
subst 10253 10249 9805 10297 10299
+ 112 9836
+ 2686 113
= 10301 10302
spec 9865 64 9866
spec 10303 10239 10304
subst 10248 10250 9806 10300 10305
= 9793 113
= 9792 1
+ 1 2720
+ 51 10309
* 10310 9860
* 5 127
+ 5 10312
+ 51 10313
* 10314 10242
= 10315 1
+ 9796 9987
+ 64 10317
+ 9860 10318
+ 9819 9989
+ 2686 10320
+ 10242 10321
= 10322 1
+ 9800 2688
+ 9797 10324
+ 9796 10325
+ 64 10326
+ 5 10327
+ 9824 9820
+ 9821 10329
+ 9819 10330
+ 2686 10331
+ 17 10332
= 10333 1
+ 5 10326
+ 64 10335
+ 17 10331
+ 2686 10337
= 10338 9836
= 10337 1
+ 5 10325
+ 9796 10341
+ 17 10330
+ 9819 10343
= 10344 9843
= 10343 1
+ 5 10324
+ 9797 10347
+ 17 10329
+ 9821 10349
= 10350 9850
+ 17 9857
+ 9824 25
= 10352 10353
spec 9418 9800 9419
spec 10354 2688 10355
refl 10348
law 10357
subst 10351 10347 10237 10356 10358
+ 17 9850
+ 9821 25
= 10360 10361
spec 9418 9797 9419
spec 10362 10324 10363
subst 10346 10348 10238 10359 10364
refl 10342
law 10366
subst 10345 10341 10238 10365 10367
+ 17 9843
+ 9819 25
= 10369 10370
spec 9418 9796 9419
spec 10371 10325 10372
subst 10340 10342 10239 10368 10373
refl 10336
law 10375
subst 10339 10335 10239 10374 10376
+ 17 9836
+ 2686 25
= 10378 10379
spec 9418 64 9419
spec 10380 10326 10381
subst 10334 10336 10240 10377 10382
+ 2688 10318
+ 5 10384
+ 9820 10321
+ 17 10386
= 10387 25
= 10386 1
+ 2688 10317
+ 64 10390
+ 9820 10320
+ 2686 10392
= 10393 9836
= 10392 1
+ 2688 9987
+ 9796 10396
+ 9820 9989
+ 9819 10398
= 10399 9843
= 10398 1
+ 2688 9800
+ 9797 10402
+ 9820 9824
+ 9821 10404
= 10405 9850
spec 9876 9800 9877
refl 10403
law 10408
subst 10406 10402 10324 10407 10409
+ 9820 9850
+ 9821 9874
= 10411 10412
+ 8996 8
+ 8996 1
+ 5 10415
= 10414 10416
all 10417
spec 34 2688 1853
spec 10418 9797 10419
spec 10413 9800 10420
subst 10401 10403 10325 10410 10421
refl 10397
law 10423
subst 10400 10396 10325 10422 10424
+ 9820 9843
+ 9819 9874
= 10426 10427
spec 10418 9796 10419
spec 10428 9987 10429
subst 10395 10397 10326 10425 10430
refl 10391
law 10432
subst 10394 10390 10326 10431 10433
+ 9820 9836
+ 2686 9874
= 10435 10436
spec 10418 64 10419
spec 10437 10317 10438
subst 10389 10391 10327 10434 10439
refl 10385
law 10441
subst 10388 10384 10327 10440 10442
+ 10242 1
+ 17 9874
= 10444 10445
spec 9070 2688 9071
spec 10446 10318 10447
subst 10323 10385 10328 10443 10448
subst 10323 10328 10240 10383 10449
* 51 9860
* 10309 9860
+ 10451 10452
* 51 10242
* 10313 10242
+ 10454 10455
= 10456 1
+ 9860 10452
+ 10242 10455
= 10459 10444
= 10455 1
+ 9796 9800
+ 10193 10462
+ 9819 9824
+ 10195 10464
= 10465 1
+ 9797 10462
+ 64 10467
+ 9821 10464
+ 2686 10469
= 10470 9836
+ 9821 9843
+ 9819 9850
= 10472 10473
+ 9917 1
+ 5 10475
= 9920 10476
all 10477
spec 34 9797 1853
spec 10478 9796 10479
spec 10474 9800 10480
refl 10468
law 10482
subst 10471 10467 10317 10481 10483
spec 10198 10462 10199
subst 10466 10468 10318 10484 10485
* 2720 9860
+ 10203 10487
* 5 10242
* 10312 10242
+ 10489 10490
= 10491 1
+ 10193 10487
+ 10195 10490
= 10494 10196
= 10490 1
* 2720 5
* 2720 2688
+ 10497 10498
* 10312 17
* 10312 9820
+ 10500 10501
= 10502 1
+ 9796 10498
+ 9819 10501
= 10505 9843
= 10501 1
* 112 2688
* 1 10508
* 127 9820
* 5 10510
= 10511 59
= 10510 1
* 430 112
* 3976 127
= 10515 9660
refl 10514
law 10517
subst 10516 430 2688 10214 10518
= 1 10515
* 3976 1
* 127 335
= 10521 10522
all 9681
spec 86 112 1853
spec 10524 17 10525
spec 10523 112 10526
subst 10520 10514 10508 10527 10518
subst 10513 10514 10043 10519 10528
subst 10513 10043 9799 10057 10529
refl 10509
law 10531
subst 10512 10508 9799 10530 10532
* 10312 1
* 5 9668
= 10534 10535
spec 85 112 9665
spec 10536 2688 10537
subst 10507 10509 9800 10533 10538
refl 10504
law 10540
subst 10506 10498 9800 10539 10541
+ 1 10501
= 10502 10543
= 10500 1
* 1 148
* 5 146
= 10547 59
spec 10212 5 10213
refl 10546
law 10550
subst 10548 148 9795 10549 10551
spec 10536 5 10537
subst 10545 10546 9796 10552 10553
refl 10499
law 10555
subst 10544 10497 9796 10554 10556
subst 10503 10504 10462 10542 10557
* 10312 25
+ 10500 10534
= 10559 10560
* 2681 8
* 2681 5
* 2681 1
+ 10563 10564
= 10562 10565
all 10566
spec 74 2720 1853
spec 10567 5 10568
spec 10561 2688 10569
subst 10496 10499 10462 10558 10570
refl 10493
law 10572
subst 10495 10487 10462 10571 10573
+ 1 10490
= 10491 10575
refl 10488
law 10577
subst 10576 10203 10193 10208 10578
subst 10492 10493 10463 10574 10579
* 10313 1
+ 59 10534
= 10581 10582
spec 79 2720 9241
spec 10583 9860 10584
subst 10461 10488 10463 10580 10585
subst 10461 10463 10318 10486 10586
refl 10458
law 10588
subst 10460 10452 10318 10587 10589
+ 1 10455
= 10456 10591
= 10454 1
* 51 2688
+ 244 10594
* 51 9820
+ 4913 10596
= 10597 1
+ 5 10594
+ 17 10596
= 10600 25
spec 56 2688 1853
refl 10599
law 10603
subst 10601 10594 2688 10602 10604
+ 1 10596
= 10597 10606
spec 56 5 1853
refl 10595
law 10609
subst 10607 244 5 10608 10610
subst 10598 10599 9860 10605 10611
* 51 25
+ 4913 55
= 10613 10614
* 51 8
+ 244 55
= 10616 10617
all 10618
spec 74 51 1853
spec 10619 5 10620
spec 10615 2688 10621
subst 10593 10595 9860 10612 10622
refl 10453
law 10624
subst 10592 10451 9860 10623 10625
subst 10457 10458 10319 10590 10626
* 10314 1
+ 55 10581
= 10628 10629
spec 9333 10309 9334
spec 10630 9860 10631
subst 10316 10453 10319 10627 10632
subst 10316 10319 10240 10450 10633
* 10310 523
* 10314 9791
= 10636 10628
refl 10635
law 10638
subst 10637 523 9860 10218 10639
* 1 9791
= 9792 10641
= 741 1
+ 10309 51
+ 10313 51
= 10645 1
+ 51 2720
+ 1 10647
+ 5 313
+ 51 8
= 10649 10650
spec 34 1 1853
spec 33 51 10652
spec 10651 2720 10653
+ 2720 51
+ 1 10655
+ 10312 51
+ 5 10657
= 10658 8
+ 10312 1
+ 1 10312
= 10660 10661
spec 15 2720 1853
spec 10662 51 10663
refl 10656
law 10665
subst 10659 10655 10647 10664 10666
+ 10313 1
+ 5 10660
= 10668 10669
spec 22 2720 9112
spec 10670 51 10671
subst 10646 10656 10648 10667 10672
subst 10646 10648 10310 10654 10673
s 10309
= 1 10645
+ 10309 0
s 10677
+ 10313 0
s 10679
= 10680 193
add0 10309
law 10682
refl 10678
law 10684
subst 10681 10677 10309 10683 10685
addS 10309 0
law 10687
subst 10646 10678 10675 10686 10688
refl 10644
law 10690
subst 10676 10644 10675 10689 10691
= 741 193
= 643 1
* 9962 1
* 9310 5
= 10696 1
+ 55 335
+ 244 10018
= 10699 1
+ 1 335
+ 5 10018
= 10702 8
spec 10212 1 10213
refl 10701
law 10705
subst 10703 335 2720 10704 10706
+ 1 10018
= 10699 10708
refl 10698
law 10710
subst 10709 55 1 9726 10711
subst 10700 10701 10309 10707 10712
* 9310 1
+ 55 9668
= 10714 10715
spec 9333 112 9334
spec 10716 1 10717
subst 10697 10698 10309 10713 10718
= 643 64
refl 385
law 10721
subst 10720 380 9962 10186 10722
subst 10694 10695 10309 10719 10723
refl 522
law 10725
subst 10693 385 10309 10724 10726
subst 10643 10675 10644 10692 10727
subst 10643 10644 10310 10674 10728
refl 524
law 10730
subst 10642 522 10310 10729 10731
subst 10308 10635 10311 10640 10732
subst 10308 10311 10240 10634 10733
refl 525
law 10735
subst 10307 524 10240 10734 10736
subst 9794 10241 9806 10306 10737
subst 9794 9806 529 10236 10738
gen 10739
gen 10740
gen 10741
gen 10742
mp 534 9790 10743
intro 10744
imp 501 8537
all 10746
imp 10747 89
all 10748
imp 10749 89
imp 204 10750
all 10751
spec 10751 1 1853
spec 92 1 1853
mp 92 10753 10754
intro 10755
imp 384 8537
all 10757
imp 10758 89
all 10759
imp 10760 89
imp 234 10761
imp 10751 10762
all 10763
= 7 0
imp 10765 89
all 10766
imp 10767 89
imp 10768 512
all 10769
imp 10770 89
all 10771
imp 10772 89
imp 97 10773
ind 10751
* 6 112
s 10776
* 10777 1
* 264 0
s 10779
= 10778 10780
imp 10781 89
all 10782
imp 10783 89
imp 10768 10784
all 10785
spec 10771 0 1853
spec 181 1 1853
imp 97 186
imp 262 10789
imp 108 5025
imp 1267 10791
all 10792
spec 125 193 1853
spec 10793 0 10794
spec 10790 1 10795
mp 10768 10796 1853
spec 97 1 1853
mp 97 10797 10798
mp 180 10788 10799
intro 10800
dne 10801
intro 10802
gen 10803
mp 10786 10787 10804
intro 10805
intro 10806
mp 10774 10775 10807
spec 7764 5 7765
mp 102 10809 7767
mp 234 10810 1853
mp 204 1853 10811
= 7 636
imp 10813 89
all 10814
imp 10815 89
* 7248 17
s 10817
= 8547 10818
imp 10819 89
all 10820
imp 10821 89
imp 10816 10822
all 10823
imp 10824 89
all 10825
imp 10826 89
* 462 5
= 10828 8742
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
* 592 5
= 10835 8753
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 8528 10842
imp 1682 10843
imp 7246 10844
imp 7239 10845
imp 6799 7296
imp 326 10847
all 10848
* 760 5
s 8778
= 10850 10851
imp 10852 89
all 10853
imp 10854 89
imp 10855 89
all 10856
imp 10857 89
imp 234 10858
imp 7377 10859
imp 10849 10860
imp 7292 10861
all 10862
= 313 597
imp 10864 89
all 10865
imp 10866 89
= 59 765
imp 10868 89
all 10869
imp 10870 89
imp 445 10871
imp 326 10872
all 10873
* 793 5
* 6514 1
s 10876
= 10875 10877
imp 10878 89
all 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 234 10884
imp 457 10885
imp 10874 10886
imp 10867 10887
all 10888
all 10889
spec 478 112 1853
spec 10890 17 10891
spec 10863 17 10892
spec 10846 5 10893
mp 441 10894 1853
mp 453 10895 1853
spec 92 17 1853
mp 1627 10896 10897
mp 815 10898 1853
= 7 638
imp 10900 89
all 10901
imp 10902 89
* 8883 17
s 10904
= 8915 10905
imp 10906 89
all 10907
imp 10908 89
imp 10903 10909
all 10910
imp 10911 89
all 10912
imp 10913 89
= 7 848
imp 10915 89
all 10916
imp 10917 89
* 7517 1
* 7548 17
s 10920
= 10919 10921
imp 10922 89
all 10923
imp 10924 89
imp 10918 10925
all 10926
imp 10927 89
all 10928
imp 10929 89
* 127 10905
+ 10931 17
* 8883 10932
s 10933
= 8915 10934
imp 10935 89
all 10936
imp 10937 89
imp 10903 10938
all 10939
* 17 8742
+ 10941 1
spec 10928 10942 1853
* 793 1
= 10944 5
imp 10945 89
all 10946
imp 10947 89
s 8988
* 8596 10949
* 112 10949
+ 10951 5
* 7248 10952
s 10953
= 1 10934
* 8883 1
s 10956
* 127 10957
+ 10958 1
* 8883 10959
s 10960
* 8885 10957
= 10961 10962
* 7548 1
s 10964
* 5 10965
+ 10966 1
* 7548 10967
s 10968
* 7548 5
s 10970
* 10971 10965
= 10969 10972
all 10973
spec 489 7248 1853
spec 10974 112 10975
spec 10963 5 10976
refl 10954
law 10978
subst 10955 10954 10950 10977 10979
= 1 127
imp 10981 89
* 8885 10905
= 8915 10983
imp 10984 89
all 10985
imp 10986 89
* 7548 446
s 10988
= 10944 10989
imp 10990 89
all 10991
imp 10992 89
* 10989 5
= 10944 10994
imp 10995 89
all 10996
imp 10997 89
imp 10993 10998
= 8835 17
imp 11000 89
all 11001
imp 11002 89
= 8835 69
imp 11004 89
all 11005
imp 11006 89
imp 11003 11007
all 11008
* 193 590
s 11010
spec 346 11011 1853
spec 11009 8596 11012
spec 10999 10949 11013
= 7 446
imp 11015 89
all 11016
imp 11017 89
= 10919 10989
imp 11019 89
all 11020
imp 11021 89
imp 8912 11022
spec 11023 1 1853
spec 210 1 1853
spec 209 127 11025
spec 349 1 1853
spec 348 127 11027
mp 10903 11028 1853
mp 2576 11026 11029
mp 10982 11030 1853
mp 11018 11024 11031
mp 8919 11014 11032
mp 10987 1853 11033
intro 11034
* 7548 112
s 11036
* 10989 11037
= 10919 11038
imp 11039 89
all 11040
imp 11041 89
subst 3860 1 127 1853 3934
* 848 765
s 11044
* 11045 1
= 11046 5
imp 11047 89
all 11048
imp 11049 89
* 10949 8596
= 1 10983
* 8885 1
* 1 8885
= 11053 11054
spec 66 8596 1853
spec 11055 10949 11056
refl 10950
law 11058
subst 11052 10950 11051 11057 11059
* 6484 1
= 11061 10905
imp 11062 89
all 11063
imp 11064 89
= 11046 11037
imp 11066 89
all 11067
imp 11068 89
* 11037 5
= 11046 11070
imp 11071 89
all 11072
imp 11073 89
imp 11069 11074
* 1022 798
s 11076
* 11077 1
= 11078 17
imp 11079 89
all 11080
imp 11081 89
= 11078 69
imp 11083 89
all 11084
imp 11085 89
imp 11082 11086
all 11087
spec 346 6455 1853
spec 11088 10949 11089
spec 11075 8596 11090
* 6455 17
= 11092 10949
spec 11063 17 1853
mp 11093 11094 1853
intro 11095
mp 11065 11091 11096
subst 11050 11051 10950 11060 11097
subst 11042 127 1 11043 11098
mp 10987 1853 11099
intro 11100
mp 10982 11035 11101
intro 11102
dne 11103
subst 10948 10950 10954 10980 11104
intro 11105
gen 11106
mp 10940 10943 11107
intro 11108
mp 10930 1853 11109
intro 11110
gen 11111
mp 10831 1853 11112
intro 11113
dne 11114
mp 10914 1853 11115
intro 11116
gen 11117
mp 10834 10899 11118
intro 11119
dne 11120
mp 10827 1853 11121
intro 11122
gen 11123
mp 10749 10812 11124
intro 11125
dne 11126
intro 11127
intro 11128
gen 11129
mp 10764 10808 11130
mp 10752 10756 11131
intro 11132
intro 11133
gen 11134
gen 11135
mp 521 10745 11136
intro 11137
s 148
* 17 11139
+ 11140 5
* 112 11141
s 11142
= 11143 1
* 17 17
* 5 11145
* 1 11146
* 1 17
+ 11148 2686
+ 11147 11149
+ 51 11150
s 430
* 11152 11139
= 1 11153
= 11153 1
+ 51 2686
+ 51 11148
* 11156 11157
+ 51 2688
+ 51 9795
* 11159 11160
= 11161 1
+ 11147 2686
+ 11157 11163
* 5 9799
+ 11165 2688
+ 11160 11166
= 11167 1
+ 11148 11163
+ 51 11169
+ 9795 11166
+ 51 11171
= 11172 313
+ 11165 1
+ 9795 11174
+ 9795 1
+ 11165 11176
= 11175 11177
+ 9818 8
+ 9818 1
+ 5 11180
= 11179 11181
all 11182
spec 34 11148 1853
spec 11183 11147 11184
spec 11178 2686 11185
refl 11170
law 11187
subst 11173 11169 11150 11186 11188
+ 11160 1
+ 51 11176
= 11190 11191
+ 9329 1
= 11193 10650
all 11194
spec 23 51 1853
spec 11195 11148 11196
spec 11192 11163 11197
subst 11168 11170 11151 11189 11198
* 51 11157
* 2686 11157
+ 11200 11201
* 51 11160
* 2688 11160
+ 11203 11204
= 11205 1
+ 11157 11201
+ 11160 11204
= 11208 11190
= 11204 1
+ 2686 11147
+ 2688 1
+ 1 2688
= 11212 11213
spec 15 2686 1853
spec 11214 11147 11215
* 2686 11148
+ 10115 11217
* 2688 51
* 2688 9795
+ 11219 11220
= 11221 1
+ 2686 11217
+ 2688 11220
= 11224 11212
= 11220 1
* 1 11145
* 5 11227
* 5 9798
* 17 11229
= 11230 1
* 64 11145
spec 10124 11145 10125
* 59 11145
* 69 9798
* 1 9798
= 11235 11236
= 70 11148
spec 66 5 1853
spec 11238 1 11239
refl 11234
law 11241
subst 11237 59 64 11240 11242
= 1 11235
spec 2712 1 2713
spec 84 11145 11245
subst 11244 11234 11228 11246 11242
subst 11231 11234 11232 11243 11247
subst 11231 11232 11147 11233 11248
* 17 11148
* 5 11250
* 112 9795
* 17 11252
= 11253 70
= 11252 1
* 11148 17
* 9795 1
* 5 335
= 11257 11258
spec 85 17 9665
spec 11259 17 11260
* 70 17
* 148 112
= 11263 2720
spec 2743 1 2744
refl 11262
law 11266
subst 11264 70 11148 11265 11267
= 1 11263
spec 10054 1 10055
spec 2711 17 11270
subst 11269 11262 11250 11271 11267
subst 11255 11262 11256 11268 11272
subst 11255 11256 11227 11261 11273
refl 11251
law 11275
subst 11254 11250 11227 11274 11276
spec 2754 11148 2755
subst 11226 11251 11228 11277 11278
subst 11226 11228 11147 11249 11279
refl 11223
law 11281
subst 11225 11217 11147 11280 11282
+ 1 11220
= 11221 11284
spec 53 2686 1853
refl 11218
law 11287
subst 11285 10115 2686 11286 11288
subst 11222 11223 11211 11283 11289
* 2688 313
+ 11219 2752
= 11291 11292
* 9820 8
* 9820 5
+ 11295 10048
= 11294 11296
all 11297
spec 74 2686 1853
spec 11298 51 11299
spec 11293 11148 11300
subst 11210 11218 11211 11290 11301
subst 11210 11211 11163 11216 11302
refl 11207
law 11304
subst 11209 11201 11163 11303 11305
+ 1 11204
= 11205 11307
= 11203 1
* 51 51
* 51 11148
+ 11310 11311
* 51 9795
+ 11310 11313
= 11314 1
+ 51 11311
+ 51 11313
= 11317 313
spec 56 11148 1853
refl 11316
law 11320
subst 11318 11311 11148 11319 11321
+ 1 11313
= 11314 11323
spec 56 51 1853
refl 11312
law 11326
subst 11324 11310 51 11325 11327
subst 11315 11316 11157 11322 11328
* 51 313
+ 11310 55
= 11330 11331
spec 10619 51 10620
spec 11332 11148 11333
subst 11309 11312 11157 11329 11334
refl 11202
law 11336
subst 11308 11200 11157 11335 11337
subst 11206 11207 11164 11306 11338
* 11159 1
+ 55 2752
= 11340 11341
spec 9333 2686 9334
spec 11342 11157 11343
subst 11162 11202 11164 11339 11344
subst 11162 11164 11151 11199 11345
* 11156 480
* 11159 11139
= 11348 11340
= 11139 1
+ 11148 51
+ 1 9795
= 11176 11352
spec 15 11148 1853
spec 11353 51 11354
s 11148
+ 9795 51
= 1 11357
= 11357 1
+ 11148 0
s 11360
+ 9795 0
s 11362
= 11363 193
add0 11148
law 11365
refl 11361
law 11367
subst 11364 11360 11148 11366 11368
addS 11148 0
law 11370
subst 11359 11361 11356 11369 11371
refl 11351
law 11373
subst 11358 11351 11356 11372 11374
= 11139 193
refl 480
law 11377
subst 11376 70 11148 11265 11378
subst 11350 11356 11351 11375 11379
subst 11350 11351 11157 11355 11380
refl 11347
law 11382
subst 11349 480 11157 11381 11383
* 1 11139
= 11153 11385
= 11152 1
+ 2686 51
spec 11214 51 11215
s 2686
+ 2688 51
= 1 11391
= 11391 1
+ 2686 0
s 11394
+ 2688 0
s 11396
= 11397 193
add0 2686
law 11399
refl 11395
law 11401
subst 11398 11394 2686 11400 11402
addS 2686 0
law 11404
subst 11393 11395 11390 11403 11405
refl 11388
law 11407
subst 11392 11388 11390 11406 11408
= 11152 193
refl 485
law 11411
subst 11410 69 2686 2745 11412
subst 11387 11390 11388 11409 11413
subst 11387 11388 11156 11389 11414
refl 486
law 11416
subst 11386 485 11156 11415 11417
subst 11155 11347 11158 11384 11418
subst 11155 11158 11151 11346 11419
subst 11154 486 11151 11420 11417
+ 11150 51
+ 9795 2688
+ 11165 11423
+ 11424 51
= 11425 1
+ 51 11149
+ 11147 11427
+ 11165 313
+ 51 11174
= 11429 11430
* 17 9823
+ 11432 8
+ 11432 1
+ 5 11434
= 11433 11435
all 11436
spec 34 11147 1853
spec 11437 51 11438
spec 11431 11149 11439
+ 11149 51
+ 11147 11441
+ 11423 51
+ 11165 11443
= 11444 11174
= 11443 1
+ 11148 11156
+ 9795 313
= 11448 11191
spec 11183 51 11184
spec 11449 2686 11450
+ 11148 11388
+ 9795 11391
= 11453 11176
refl 11452
law 11455
subst 11454 11388 11156 11389 11456
+ 11423 1
+ 9795 11212
= 11458 11459
+ 9818 5
+ 11461 1
= 11462 11179
all 11463
spec 23 11148 1853
spec 11464 2686 11465
spec 11460 51 11466
subst 11446 11452 11447 11457 11467
subst 11446 11447 11427 11451 11468
refl 11442
law 11470
subst 11445 11441 11427 11469 11471
+ 11424 1
+ 11165 11458
= 11473 11474
+ 11432 5
+ 11476 1
= 11477 11433
all 11478
spec 23 11147 1853
spec 11479 11149 11480
spec 11475 51 11481
subst 11426 11442 11428 11472 11482
subst 11426 11428 11151 11440 11483
s 11150
= 1 11425
+ 11150 0
s 11487
+ 11424 0
s 11489
= 11490 193
add0 11150
law 11492
refl 11488
law 11494
subst 11491 11487 11150 11493 11495
addS 11150 0
law 11497
subst 11426 11488 11485 11496 11498
refl 11422
law 11500
subst 11486 11422 11485 11499 11501
= 11143 193
= 11142 1
* 1 2686
+ 11505 5
+ 1 11506
* 17 11507
* 5 2688
+ 11509 17
+ 5 11510
* 112 11511
= 11512 1
* 17 11506
+ 70 11514
* 112 11510
+ 148 11516
= 11517 1
+ 11148 11514
+ 9795 11516
= 11520 11176
= 11516 1
* 17 11505
+ 11523 69
* 112 11509
+ 11525 430
= 11526 1
+ 11147 69
+ 11165 430
= 11529 11174
refl 11528
law 11531
subst 11530 69 2686 2745 11532
+ 1 430
= 11526 11534
= 11525 1
* 17 2686
* 1 11537
* 5 10508
= 11539 59
= 10508 1
* 2686 17
spec 2754 17 2755
* 69 17
= 10514 2720
refl 11544
law 11546
subst 11545 69 2686 2745 11547
= 1 10514
* 430 1
* 112 70
= 11550 11551
spec 10054 5 10055
spec 11552 17 11553
subst 11549 11544 11537 11554 11547
subst 11541 11544 11542 11548 11555
subst 11541 11542 11146 11543 11556
refl 11538
law 11558
subst 11540 11537 11146 11557 11559
* 11148 2686
spec 11259 2686 11260
* 70 2686
* 148 2688
= 11564 9797
refl 11563
law 11566
subst 11565 70 11148 11265 11567
= 1 11564
spec 2711 2686 11270
subst 11569 11563 11523 11570 11567
subst 11536 11563 11561 11568 11571
subst 11536 11561 11538 11562 11572
subst 11536 11538 11147 11560 11573
refl 11524
law 11575
subst 11535 11523 11147 11574 11576
subst 11527 11528 11163 11533 11577
+ 11509 1
* 112 11579
+ 11525 335
= 11580 11581
spec 10021 11505 10022
spec 11582 5 11583
subst 11522 11524 11163 11578 11584
refl 11519
law 11586
subst 11521 11514 11163 11585 11587
+ 1 11516
= 11517 11589
refl 11515
law 11591
subst 11590 70 11148 11265 11592
subst 11518 11519 11169 11588 11593
spec 10021 1 10022
spec 9178 11506 11595
subst 11513 11515 11169 11594 11596
subst 11513 11169 11150 11186 11597
= 11142 335
= 11141 1
+ 11506 1
+ 11510 5
= 11602 1
+ 11505 13
+ 11509 8
+ 5 11579
= 11605 11606
* 17 9820
+ 11608 8
+ 11608 1
+ 5 11610
= 11609 11611
all 11612
spec 34 11505 1853
spec 11613 1 11614
spec 11607 5 11615
+ 11505 8
+ 11509 18
= 11618 11579
refl 11617
law 11620
subst 11619 8 13 9376 11621
+ 11510 1
+ 11509 25
= 11623 11624
+ 11608 5
+ 11626 1
= 11627 11609
all 11628
spec 23 11505 1853
spec 11629 5 11630
spec 11625 1 11631
subst 11603 11617 11604 11622 11632
subst 11603 11604 11507 11616 11633
= 11141 13
= 11140 1
* 5 11157
* 17 11160
= 11638 1
+ 5 11505
spec 8506 11505 8507
* 5 11148
+ 2281 11642
* 17 9795
+ 9165 11644
= 11645 1
+ 5 11642
+ 17 11644
= 11648 25
= 11644 1
* 64 17
spec 10124 17 10125
* 59 17
* 69 112
= 11654 2720
refl 11653
law 11656
subst 11655 59 64 11240 11657
= 1 11654
spec 84 17 11245
subst 11659 11653 11642 11660 11657
subst 11650 11653 11651 11658 11661
subst 11650 11651 11505 11652 11662
refl 11647
law 11664
subst 11649 11642 11505 11663 11665
+ 1 11644
= 11645 11667
refl 11643
law 11669
subst 11668 2281 5 9188 11670
subst 11646 11647 11640 11666 11671
spec 9195 11148 9196
subst 11639 11643 11640 11672 11673
subst 11639 11640 11506 11641 11674
= 11140 70
refl 481
law 11677
subst 11676 480 11157 11381 11678
subst 11636 11637 11506 11675 11679
refl 482
law 11681
subst 11635 481 11506 11680 11682
subst 11600 11601 11507 11634 11683
refl 483
law 11685
subst 11599 482 11507 11684 11686
subst 11504 11508 11150 11598 11687
refl 484
law 11689
subst 11503 483 11150 11688 11690
subst 11144 11485 11422 11502 11691
subst 11144 11422 11151 11484 11692
subst 11144 11151 486 11421 11693
gen 11694
gen 11695
gen 11696
mp 490 11138 11697
intro 11698
* 5830 5
* 6455 1
s 11701
= 11700 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
all 11707
imp 11708 89
= 58 446
imp 11710 89
all 11711
spec 7245 193 1853
spec 317 1 1853
mp 317 11713 11714
imp 710 186
imp 7100 11716
spec 10793 17 10794
spec 11717 112 11718
+ 193 5
= 11720 17
spec 499 5 1853
+ 6 17
= 11723 1
+ 51 13
+ 168 5
= 1 11726
= 11726 1
+ 51 17
+ 11729 5
= 11730 1
+ 51 18
= 11732 313
refl 10650
law 11734
subst 11733 8 13 9376 11735
+ 11729 1
+ 51 25
= 11737 11738
spec 11195 5 11196
spec 11739 1 11740
subst 11731 10650 11725 11736 11741
= 11726 13
= 168 1
+ 5 51
spec 8506 51 8507
+ 17 51
= 1 11747
= 11747 1
s 1868
s 1870
= 11751 193
refl 11750
law 11753
subst 11752 1868 5 2276 11754
addS 5 0
law 11756
subst 11749 11750 6 11755 11757
refl 11745
law 11759
subst 11748 11745 6 11758 11760
subst 11744 11745 9329 11746 11761
refl 7
law 11763
subst 11743 6 9329 11762 11764
subst 11728 11193 11725 11742 11765
subst 11727 7 11725 11766 11764
+ 313 5
spec 11195 1 11196
spec 11194 5 11769
= 11723 42
= 6 1
+ 1 51
spec 15 1 1853
spec 14 51 11774
= 1 11745
= 11745 1
+ 1 0
s 11778
= 11750 193
add0 1
law 11781
refl 11779
law 11783
subst 11780 11778 1 11782 11784
addS 1 0
law 11786
subst 11777 11779 193 11785 11787
refl 11773
law 11789
subst 11776 11773 193 11788 11790
subst 11772 11773 313 11775 11791
refl 11720
law 11793
subst 11771 193 313 11792 11794
subst 11724 11768 11725 11770 11795
subst 11724 11725 7 11767 11796
subst 11724 7 17 1853 11797
mp 11721 11722 11798
intro 11799
mp 501 11719 11800
mp 1311 11801 1853
mp 8528 11715 11802
* 7399 5
s 11061
= 11804 11805
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
* 5830 1
* 5829 5829
* 5829 11814
s 11815
= 11813 11816
imp 11817 89
all 11818
= 313 5829
imp 11820 89
all 11821
imp 11822 89
spec 428 458 1853
spec 4779 446 4780
mp 4769 11825 4782
mp 7292 11826 1853
mp 11823 11824 11827
* 638 765
s 11829
* 11830 5
s 11046
= 11831 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
all 11837
imp 11838 89
* 636 17
* 636 7398
* 11840 11841
+ 11842 5
* 7399 11843
= 11844 11805
imp 11845 89
all 11846
imp 11847 89
* 380 5829
* 4274 11849
+ 11850 1
spec 11837 11851 1853
* 5830 11851
* 6455 11850
s 11854
= 11853 11855
spec 11846 11850 1853
= 11844 1
* 5830 11850
+ 11859 11813
* 7399 11842
+ 11861 11804
= 11862 1
+ 11859 11816
* 7398 7398
* 7398 11865
s 11866
+ 11861 11867
= 11868 1
* 591 11850
s 11870
+ 11859 11871
* 6393 11842
s 11873
+ 11861 11874
= 11875 1
+ 5830 591
* 11877 11850
s 11878
+ 7399 6393
* 11880 11842
s 11881
* 1 11842
s 11883
= 11882 11884
= 1 6484
= 6484 1
+ 380 168
* 11888 590
s 11889
+ 636 380
* 11891 597
s 11892
= 11893 1
+ 5829 591
s 11895
= 1 11880
+ 7399 1
+ 7398 1
s 11899
= 11898 11900
spec 11 5829 1853
spec 11901 591 11902
refl 11877
law 11904
subst 11897 11877 11896 11903 11905
= 11893 193
* 11891 1
+ 646 385
= 11908 11909
+ 638 5
* 11911 1
+ 4658 59
= 11912 11913
all 11914
spec 80 380 1853
spec 11915 168 11916
spec 11910 590 11917
refl 11890
law 11919
subst 11907 11889 11895 11918 11920
subst 11894 11896 11877 11906 11921
s 3764
= 6484 11923
+ 380 17
s 11925
= 1 11891
addS 380 17
law 11928
refl 11888
law 11930
subst 11927 11888 11926 11929 11931
= 638 193
+ 636 112
= 1 11934
refl 11925
law 11936
subst 11935 11925 127 1853 11937
refl 636
law 11939
subst 11933 127 11925 11938 11940
subst 9340 11926 11888 11932 11941
refl 6455
law 11943
subst 11924 636 11888 11942 11944
subst 11887 11890 11877 11922 11945
subst 11886 6455 11877 11946 11944
refl 11879
law 11948
subst 11885 11877 6455 11947 11949
+ 11859 11870
s 11951
+ 11861 11873
s 11953
= 11954 193
= 1 11881
* 11880 1
* 7399 1
* 6393 1
+ 11958 11959
= 11957 11960
+ 11830 5
* 11962 1
* 11830 1
+ 11964 59
= 11963 11965
all 11966
spec 80 5830 1853
spec 11967 591 11968
spec 11961 11850 11969
refl 11878
law 11971
subst 11956 11878 11951 11970 11972
refl 11952
law 11974
subst 11955 11951 11878 11973 11975
addS 11859 11870
law 11977
subst 11876 11952 11879 11976 11978
subst 11876 11879 11855 11950 11979
+ 11861 193
= 11868 11981
= 1 11873
= 11873 1
* 168 4274
* 590 11849
* 11985 11986
* 597 11841
* 1 11988
= 11989 11866
* 380 11840
= 1 11991
= 11991 1
* 380 278
* 636 5581
= 11995 646
refl 11994
law 11997
subst 11996 278 590 1853 11998
+ 11509 9795
+ 2686 12000
+ 5 12001
= 1 11995
= 11995 1
+ 5 2686
* 9962 12005
* 9310 9801
= 12007 1
+ 12005 12000
+ 9801 1
+ 17 11212
= 12010 12011
spec 9070 2686 9071
spec 12012 12000 12013
* 51 12005
* 112 12005
+ 12015 12016
* 51 9801
* 127 9801
+ 12018 12019
= 12020 1
+ 12005 12016
+ 9801 12019
= 12023 12010
= 12019 1
+ 9795 11509
+ 1 9818
= 11180 12027
spec 15 9795 1853
spec 12028 11509 12029
* 112 2686
+ 148 12031
* 127 2688
+ 146 12033
= 12034 1
+ 9795 12031
+ 9818 12033
= 12037 11180
= 12033 1
* 5 430
* 17 3976
= 12041 70
refl 12040
law 12043
subst 12042 430 2688 10214 12044
* 9795 17
* 9818 1
* 17 9668
= 12047 12048
spec 2712 112 2713
spec 12049 17 12050
* 148 17
* 146 112
= 12053 2720
refl 12052
law 12055
subst 12054 148 9795 10549 12056
= 1 12053
* 146 1
* 127 70
= 12059 12060
spec 10524 5 10525
spec 12061 17 12062
subst 12058 12052 12031 12063 12056
subst 12039 12052 12046 12057 12064
subst 12039 12046 12040 12051 12065
subst 12039 12040 11509 12045 12066
refl 12036
law 12068
subst 12038 12031 11509 12067 12069
+ 1 12033
= 12034 12071
refl 12032
law 12073
subst 12072 148 9795 10549 12074
subst 12035 12036 12026 12070 12075
* 127 25
+ 146 9668
= 12077 12078
* 446 8
+ 2716 9326
= 12080 12081
all 12082
spec 74 112 1853
spec 12083 5 12084
spec 12079 2686 12085
subst 12025 12032 12026 12076 12086
subst 12025 12026 12000 12030 12087
refl 12022
law 12089
subst 12024 12016 12000 12088 12090
+ 1 12019
= 12020 12092
= 12018 1
* 51 2686
+ 244 12095
+ 4913 10594
= 12097 1
+ 5 12095
+ 17 10594
= 12100 25
spec 56 2686 1853
refl 12099
law 12103
subst 12101 12095 2686 12102 12104
+ 1 10594
= 12097 12106
refl 12096
law 12108
subst 12107 244 5 10608 12109
subst 12098 12099 12005 12105 12110
spec 10615 2686 10621
subst 12094 12096 12005 12111 12112
refl 12017
law 12114
subst 12093 12015 12005 12113 12115
subst 12021 12022 12009 12091 12116
spec 10716 12005 10717
subst 12008 12017 12009 12117 12118
subst 12008 12009 12002 12014 12119
* 9962 278
* 9310 5581
= 12122 10714
= 5581 1
* 11729 5
* 9962 17
= 12126 1
+ 244 69
+ 4913 430
= 12129 1
+ 5 69
+ 17 430
= 12132 25
refl 12131
law 12134
subst 12133 69 2686 2745 12135
= 12129 11534
refl 12128
law 12138
subst 12137 244 5 10608 12139
subst 12130 12131 12005 12136 12140
= 10695 10698
spec 9333 17 9334
spec 12142 5 12143
subst 12127 12128 12005 12141 12144
= 5581 11148
= 380 1
spec 6915 51 6916
= 1 10169
= 10169 1
= 10173 193
add0 17
law 12152
refl 11751
law 12154
subst 12151 1870 17 12153 12155
addS 17 0
law 12157
subst 12150 11751 168 12156 12158
refl 11747
law 12160
subst 12149 11747 168 12159 12161
subst 12147 11747 11729 12148 12162
refl 278
law 12164
subst 12146 168 11729 12163 12165
subst 12124 12125 12005 12145 12166
refl 12121
law 12168
subst 12123 278 12005 12167 12169
* 1 5581
= 11995 12171
subst 12172 380 9962 10186 11998
subst 12004 12121 12006 12170 12173
subst 12004 12006 12002 12120 12174
subst 12003 11994 12002 12175 11998
+ 5 9795
* 11729 12177
+ 17 9818
* 9962 12179
= 12180 1
+ 2686 11509
+ 12177 12182
+ 2688 11608
+ 12179 12184
= 12185 1
+ 9795 12182
+ 5 12187
+ 9818 12184
+ 17 12189
= 12190 25
= 12189 1
+ 2686 12026
+ 9818 11608
+ 2688 12194
= 12195 11212
refl 12193
law 12197
subst 12196 12026 12000 12030 12198
+ 9818 11212
+ 2688 11180
= 12200 12201
+ 9933 8
+ 9933 1
+ 5 12204
= 12203 12205
all 12206
spec 34 9795 1853
spec 12207 2686 12208
spec 12202 11509 12209
subst 12192 12193 12001 12199 12210
refl 12188
law 12212
subst 12191 12187 12001 12211 12213
+ 12179 1
+ 17 11180
= 12215 12216
spec 9070 9795 9071
spec 12217 12182 12218
subst 12186 12188 12002 12214 12219
* 51 12177
* 17 12177
+ 12221 12222
* 51 12179
* 112 12179
+ 12224 12225
= 12226 1
+ 12177 12222
+ 12179 12225
= 12229 12215
= 12225 1
+ 69 11644
* 112 9818
+ 430 12233
= 12234 1
+ 2686 11644
+ 2688 12233
= 12237 11212
= 12233 1
* 2686 112
spec 2754 112 2755
* 430 127
= 12242 9660
refl 11654
law 12244
subst 12243 69 2686 2745 12245
= 1 12242
spec 11552 112 11553
subst 12247 11654 11644 12248 12245
subst 12239 11654 12240 12246 12249
subst 12239 12240 11509 12241 12250
refl 12236
law 12252
subst 12238 11644 11509 12251 12253
+ 1 12233
= 12234 12255
refl 12232
law 12257
subst 12256 69 2686 2745 12258
subst 12235 12236 12182 12254 12259
* 112 25
+ 430 335
= 12261 12262
spec 10021 5 10022
spec 12263 9795 12264
subst 12231 12232 12182 12260 12265
refl 12228
law 12267
subst 12230 12222 12182 12266 12268
+ 1 12225
= 12226 12270
= 12224 1
+ 244 11313
* 51 9818
+ 4913 12274
= 12275 1
+ 5 11313
+ 17 12274
= 12278 25
spec 56 9795 1853
refl 12277
law 12281
subst 12279 11313 9795 12280 12282
+ 1 12274
= 12275 12284
refl 12273
law 12286
subst 12285 244 5 10608 12287
subst 12276 12277 12177 12283 12288
spec 10615 9795 10621
subst 12272 12273 12177 12289 12290
refl 12223
law 12292
subst 12271 12221 12177 12291 12293
subst 12227 12228 12183 12269 12294
spec 12142 12177 12143
subst 12181 12223 12183 12295 12296
subst 12181 12183 12002 12220 12297
* 11729 4274
* 9962 11840
= 12300 10695
= 11840 1
* 9962 5
* 9310 17
= 12304 1
+ 244 148
+ 4913 146
= 12307 1
+ 5 148
+ 17 146
= 12310 25
refl 12309
law 12312
subst 12311 148 9795 10549 12313
+ 1 146
= 12307 12315
refl 12306
law 12317
subst 12316 244 5 10608 12318
subst 12308 12309 12177 12314 12319
spec 10716 5 10717
subst 12305 12306 12177 12320 12321
= 11840 11148
refl 4274
law 12324
subst 12323 380 9962 10186 12325
subst 12302 12303 12177 12322 12326
refl 12299
law 12328
subst 12301 4274 12177 12327 12329
* 1 11840
= 11991 12331
refl 11985
law 12333
subst 12332 168 11729 12163 12334
subst 11993 12299 12178 12330 12335
subst 11993 12178 12002 12298 12336
subst 11993 12002 11994 12176 12337
subst 11993 11994 5829 11999 12338
subst 11992 11985 5829 12339 12334
* 7398 1
= 12341 11866
= 1 11988
= 11988 1
* 590 380
* 12345 5829
* 597 636
* 12347 7398
* 1 7398
= 12348 12349
spec 3778 380 3779
refl 12346
law 12352
subst 12350 12345 5829 12351 12353
= 1 12348
* 12347 1
* 597 646
= 12356 12357
spec 3809 380 3810
spec 12358 5829 12359
subst 12355 12346 11986 12360 12353
subst 12344 12346 11814 12354 12361
refl 11986
law 12363
subst 12343 11986 11814 12362 12364
refl 11815
law 12366
subst 12342 11814 11986 12365 12367
subst 11990 5829 11985 12340 12368
* 11840 1
* 6393 12370
* 11991 2668
= 12371 12372
* 6439 59
* 765 1
* 643 12375
= 12374 12376
all 12377
* 4670 59
* 952 70
= 12379 12380
all 12381
all 12382
spec 436 168 1853
spec 12383 590 12384
spec 12378 4274 12385
spec 12373 11849 12386
subst 11984 11987 11815 12369 12387
refl 11870
law 12389
subst 11983 11870 11815 12388 12390
refl 11864
law 12392
subst 11982 11815 11870 12391 12393
subst 11869 11872 11855 11980 12394
+ 11861 1
= 11862 12396
refl 11860
law 12398
subst 12397 11813 11816 1853 12399
subst 11863 11864 11855 12395 12400
+ 11842 1
* 7399 12402
+ 11861 11958
= 12403 12404
* 11830 8
+ 11831 11964
= 12406 12407
all 12408
spec 74 5830 1853
spec 12409 11850 12410
spec 12405 1 12411
subst 11858 11860 11855 12401 12412
mp 11856 11857 12413
intro 12414
mp 11848 11852 12415
intro 12416
mp 11839 1853 12417
intro 12418
gen 12419
mp 11819 11828 12420
intro 12421
dne 12422
mp 11812 1853 12423
intro 12424
gen 12425
mp 11712 11803 12426
intro 12427
dne 12428
mp 11709 1853 12429
intro 12430
gen 12431
mp 233 1853 12432
intro 12433
dne 12434
intro 12435
intro 12436
intro 12437
intro 12438
gen 12439
gen 12440
gen 12441
gen 12442
mp 479 11699 12443
intro 12444
* 3976 69
= 12446 1
* 112 83
* 112 69
* 127 12449
= 12450 1
* 112 10123
* 146 148
= 1 12453
spec 12061 70 12062
refl 432
law 12456
subst 12454 432 12452 12455 12457
= 12450 9668
= 12449 1
* 17 148
= 1 12461
= 12461 1
= 12461 70
refl 10123
law 12465
subst 12464 70 11148 11265 12466
subst 12463 11642 11505 11663 12467
subst 12462 10123 11505 12468 12466
* 17 64
= 12031 1
* 1 69
= 12040 59
refl 12472
law 12474
subst 12473 69 2686 2745 12475
* 11148 5
spec 11259 5 11260
* 70 5
= 12052 11148
refl 12479
law 12481
subst 12480 70 11148 11265 12482
= 1 12052
spec 2711 5 11270
subst 12484 12479 12470 12485 12482
subst 12471 12479 12477 12483 12486
subst 12471 12477 12472 12478 12487
subst 12471 12472 11505 12476 12488
= 12449 335
refl 83
law 12491
subst 12490 59 64 11240 12492
subst 12460 12470 11505 12489 12493
subst 12460 11505 10123 12469 12494
refl 12448
law 12496
subst 12459 83 10123 12495 12497
subst 12451 12452 432 12458 12498
spec 10523 59 10526
subst 12447 12448 432 12499 12500
gen 12501
gen 12502
gen 12503
gen 12504
mp 437 12445 12505
intro 12506
spec 419 1 1853
mp 326 12508 1853
* 17 11145
s 12510
= 979 12511
imp 12512 89
all 12513
imp 12514 89
s 59
* 6 12516
= 12517 423
spec 12513 12516 1853
s 64
* 193 12520
* 1 1
* 1 12522
s 12523
= 12521 12524
subst 4762 5 193 1853 4764
* 6 5
s 12527
* 6074 12528
= 12529 1
+ 12522 12523
+ 12522 12531
+ 12522 12532
+ 1 12533
+ 1 12534
+ 1 12535
+ 51 12536
+ 51 12537
* 193 193
* 193 12539
s 12540
* 6 6
* 6 12542
s 12543
= 1 12544
= 12544 1
+ 12537 51
+ 421 422
+ 421 12548
+ 421 12549
+ 5 12550
+ 5 12551
+ 5 12552
+ 51 12553
+ 12554 51
= 12555 1
+ 12536 51
+ 51 12557
+ 12553 51
+ 51 12559
= 12560 313
= 12559 1
+ 51 12535
+ 1 12563
spec 10651 12535 10653
+ 12535 51
+ 1 12566
+ 12552 51
+ 5 12568
= 12569 8
= 12568 1
+ 51 12534
+ 1 12572
spec 10651 12534 10653
+ 12534 51
+ 1 12575
+ 12551 51
+ 5 12577
= 12578 8
= 12577 1
+ 51 12533
+ 1 12581
spec 10651 12533 10653
+ 12533 51
+ 1 12584
+ 12550 51
+ 5 12586
= 12587 8
= 12586 1
+ 51 12532
+ 12522 12590
+ 421 313
+ 421 1
+ 51 12593
= 12592 12594
+ 11145 8
+ 11145 1
+ 5 12597
= 12596 12598
all 12599
spec 34 12522 1853
spec 12600 51 12601
spec 12595 12532 12602
+ 12532 51
+ 12522 12604
+ 12549 51
+ 421 12606
= 12607 12593
= 12606 1
+ 51 12531
+ 12522 12610
spec 12595 12531 12602
+ 12531 51
+ 12522 12613
+ 12548 51
+ 421 12615
= 12616 12593
= 12615 1
+ 51 12523
+ 12522 12619
spec 12595 12523 12602
+ 12523 51
+ 12522 12622
+ 422 51
+ 421 12624
= 12625 12593
+ 422 1
+ 1 422
= 12627 12628
spec 15 12523 1853
spec 12629 51 12630
refl 12623
law 12632
subst 12626 12622 12619 12631 12633
+ 12548 1
+ 421 12627
= 12635 12636
+ 11145 5
+ 12638 1
= 12639 12596
all 12640
spec 23 12522 1853
spec 12641 12523 12642
spec 12637 51 12643
subst 12618 12623 12620 12634 12644
subst 12618 12620 12610 12621 12645
refl 12614
law 12647
subst 12617 12613 12610 12646 12648
+ 12549 1
+ 421 12635
= 12650 12651
spec 12641 12531 12642
spec 12652 51 12653
subst 12609 12614 12611 12649 12654
subst 12609 12611 12590 12612 12655
refl 12605
law 12657
subst 12608 12604 12590 12656 12658
+ 12550 1
+ 421 12650
= 12660 12661
spec 12641 12532 12642
spec 12662 51 12663
subst 12589 12605 12591 12659 12664
subst 12589 12591 12581 12603 12665
refl 12585
law 12667
subst 12588 12584 12581 12666 12668
+ 12551 1
+ 5 12660
= 12670 12671
spec 22 12533 9112
spec 12672 51 12673
subst 12580 12585 12582 12669 12674
subst 12580 12582 12572 12583 12675
refl 12576
law 12677
subst 12579 12575 12572 12676 12678
+ 12552 1
+ 5 12670
= 12680 12681
spec 22 12534 9112
spec 12682 51 12683
subst 12571 12576 12573 12679 12684
subst 12571 12573 12563 12574 12685
refl 12567
law 12687
subst 12570 12566 12563 12686 12688
+ 12553 1
+ 5 12680
= 12690 12691
spec 22 12535 9112
spec 12692 51 12693
subst 12562 12567 12564 12689 12694
subst 12562 12564 12537 12565 12695
refl 12558
law 12697
subst 12561 12557 12537 12696 12698
+ 12554 1
+ 51 12690
= 12700 12701
spec 11195 12536 11196
spec 12702 51 12703
subst 12556 12558 12538 12699 12704
s 12537
= 1 12555
+ 12537 0
s 12708
+ 12554 0
s 12710
= 12711 193
add0 12537
law 12713
refl 12709
law 12715
subst 12712 12708 12537 12714 12716
addS 12537 0
law 12718
subst 12556 12709 12706 12717 12719
refl 12547
law 12721
subst 12707 12547 12706 12720 12722
= 12544 193
= 12543 1
+ 1 12522
+ 1 12726
+ 51 12727
* 313 12728
+ 5 421
+ 5 12730
+ 51 12731
* 9329 12732
= 12733 1
+ 1 12532
+ 12728 12735
+ 5 12549
+ 12732 12737
= 12738 1
+ 12727 12735
+ 51 12740
+ 12731 12737
+ 51 12742
= 12743 313
= 12742 1
+ 12726 12735
+ 1 12746
+ 12730 12737
+ 5 12748
= 12749 8
= 12748 1
+ 12522 12735
+ 1 12752
+ 421 12737
+ 5 12754
= 12755 8
+ 421 8
+ 5 12593
= 12757 12758
spec 12600 1 12601
spec 12759 12532 12760
refl 12753
law 12762
subst 12756 12752 12534 12761 12763
+ 12730 1
= 12765 12758
spec 22 12522 9112
spec 12766 12735 12767
subst 12751 12753 12535 12764 12768
refl 12747
law 12770
subst 12750 12746 12535 12769 12771
+ 12731 1
+ 5 12765
= 12773 12774
spec 22 12726 9112
spec 12775 12735 12776
subst 12745 12747 12536 12772 12777
refl 12741
law 12779
subst 12744 12740 12536 12778 12780
+ 12732 1
+ 51 12773
= 12782 12783
spec 11195 12727 11196
spec 12784 12735 12785
subst 12739 12741 12537 12781 12786
* 51 12728
* 1 12728
+ 12788 12789
* 51 12732
* 5 12732
+ 12791 12792
= 12793 1
+ 12728 12789
+ 12732 12792
= 12796 12782
= 12792 1
* 1 12727
+ 52 12799
* 5 12731
+ 2281 12801
= 12802 1
+ 1 12799
+ 5 12801
= 12805 8
= 12801 1
* 1 12726
+ 12522 12808
* 5 12730
+ 421 12810
= 12811 12593
* 5 8
+ 421 59
= 12813 12814
spec 73 1 9216
spec 12815 12522 12816
refl 12809
law 12818
subst 12812 12808 12531 12817 12819
spec 12815 12726 12816
subst 12807 12809 12532 12820 12821
refl 12804
law 12823
subst 12806 12799 12532 12822 12824
+ 1 12801
= 12802 12826
refl 12800
law 12828
subst 12827 52 1 2284 12829
subst 12803 12804 12735 12825 12830
spec 9230 12727 9231
subst 12798 12800 12735 12831 12832
refl 12795
law 12834
subst 12797 12789 12735 12833 12835
+ 1 12792
= 12793 12837
= 12791 1
* 51 12727
+ 11310 12840
* 51 12731
+ 11310 12842
= 12843 1
+ 51 12840
+ 51 12842
= 12846 313
= 12842 1
* 51 12726
+ 55 12849
* 51 12730
+ 244 12851
= 12852 1
+ 1 12849
+ 5 12851
= 12855 8
= 12851 1
* 51 12522
+ 55 12858
* 51 421
+ 244 12860
= 12861 1
+ 1 12858
+ 5 12860
= 12864 8
spec 56 12522 1853
refl 12863
law 12867
subst 12865 12858 12522 12866 12868
+ 1 12860
= 12861 12870
refl 12859
law 12872
subst 12871 55 1 9726 12873
subst 12862 12863 12726 12869 12874
spec 10619 1 10620
spec 10618 12522 12876
subst 12857 12859 12726 12875 12877
refl 12854
law 12879
subst 12856 12849 12726 12878 12880
+ 1 12851
= 12852 12882
refl 12850
law 12884
subst 12883 55 1 9726 12885
subst 12853 12854 12727 12881 12886
spec 10618 12726 12876
subst 12848 12850 12727 12887 12888
refl 12845
law 12890
subst 12847 12840 12727 12889 12891
+ 1 12842
= 12843 12893
refl 12841
law 12895
subst 12894 11310 51 11325 12896
subst 12844 12845 12728 12892 12897
spec 11332 12727 11333
subst 12839 12841 12728 12898 12899
refl 12790
law 12901
subst 12838 12788 12728 12900 12902
subst 12794 12795 12736 12836 12903
spec 9333 1 9334
spec 9332 12728 12905
subst 12734 12790 12736 12904 12906
subst 12734 12736 12537 12787 12907
* 313 12539
* 9329 12542
= 12910 9330
= 12542 1
* 313 313
* 9329 9329
= 12914 1
+ 313 12726
spec 11194 12726 11769
* 1 313
+ 11330 12918
* 51 9329
* 5 9329
+ 12920 12921
= 12922 1
+ 313 12918
+ 9329 12921
= 12925 11193
= 12921 1
+ 52 12522
+ 2281 421
+ 1 421
= 12929 12930
refl 12928
law 12932
subst 12931 52 1 2284 12933
spec 9230 1 9231
subst 12927 12928 12726 12934 12935
refl 12924
law 12937
subst 12926 12918 12726 12936 12938
+ 1 12921
= 12922 12940
= 12920 1
+ 11310 244
= 12943 1
+ 51 55
+ 51 244
= 12946 313
refl 12945
law 12948
subst 12947 55 1 9726 12949
+ 1 244
= 12943 12951
refl 11331
law 12953
subst 12952 11310 51 11325 12954
subst 12944 12945 313 12950 12955
spec 11332 1 11333
subst 12942 11331 313 12956 12957
refl 12919
law 12959
subst 12941 11330 313 12958 12960
subst 12923 12924 12916 12939 12961
spec 9332 313 12905
subst 12915 12919 12916 12962 12963
subst 12915 12916 12728 12917 12964
* 313 193
* 9329 6
= 12967 9330
refl 12966
law 12969
subst 12968 193 313 11792 12970
* 1 6
= 12542 12972
refl 12539
law 12974
subst 12973 193 313 11792 12975
subst 12912 12966 12913 12971 12976
subst 12912 12913 12728 12965 12977
refl 12909
law 12979
subst 12911 12539 12728 12978 12980
* 1 12542
= 12543 12982
refl 12540
law 12984
subst 12983 193 313 11792 12985
subst 12725 12909 12729 12981 12986
subst 12725 12729 12537 12908 12987
refl 12541
law 12989
subst 12724 12540 12537 12988 12990
subst 12546 12706 12547 12723 12991
subst 12546 12547 12538 12705 12992
subst 12545 12541 12538 12993 12990
+ 51 313
+ 51 12726
* 12995 12996
+ 51 9329
+ 51 12730
* 12998 12999
= 13000 1
+ 1 12735
+ 51 13002
+ 12996 13003
+ 5 12737
+ 51 13005
+ 12999 13006
= 13007 1
+ 12726 13003
+ 51 13009
+ 12730 13006
+ 51 13011
= 13012 313
= 13011 1
+ 12522 13003
+ 1 13015
+ 421 13006
+ 5 13017
= 13018 8
= 13017 1
+ 12522 13002
+ 51 13021
+ 421 13005
+ 51 13023
= 13024 313
= 13023 1
spec 12759 12735 12760
subst 13026 12753 12535 12764 13027
refl 13022
law 13029
subst 13025 13021 12535 13028 13030
spec 12595 13002 12602
subst 13020 13022 12563 13031 13032
refl 13016
law 13034
subst 13019 13015 12563 13033 13035
spec 12766 13003 12767
subst 13014 13016 12564 13036 13037
subst 13014 12564 12537 12565 13038
refl 13010
law 13040
subst 13013 13009 12537 13039 13041
+ 12999 1
+ 51 12765
= 13043 13044
spec 11195 12726 11196
spec 13045 13003 13046
subst 13008 13010 12538 13042 13047
* 51 12996
* 313 12996
+ 13049 13050
* 51 12999
* 9329 12999
+ 13052 13053
= 13054 1
+ 12996 13050
+ 12999 13053
= 13057 13043
= 13053 1
+ 1 12531
+ 12996 13060
+ 5 12548
+ 12999 13062
= 13063 1
+ 12726 13060
+ 51 13065
+ 12730 13062
+ 51 13067
= 13068 313
= 13067 1
+ 12522 13060
+ 1 13071
+ 421 13062
+ 5 13073
= 13074 8
spec 12759 12531 12760
refl 13072
law 13077
subst 13075 13071 12735 13076 13078
spec 12766 13060 12767
subst 13070 13072 13002 13079 13080
refl 13066
law 13082
subst 13069 13065 13002 13081 13083
spec 13045 13060 13046
subst 13064 13066 13003 13084 13085
* 1 12996
+ 13049 13087
* 5 12999
+ 13052 13089
= 13090 1
+ 12996 13087
+ 12999 13089
= 13093 13043
= 13089 1
+ 52 12808
+ 2281 12810
= 13097 1
+ 1 12808
+ 5 12810
= 13100 8
refl 13099
law 13102
subst 13101 12808 12531 12817 13103
+ 1 12810
= 13097 13105
refl 13096
law 13107
subst 13106 52 1 2284 13108
subst 13098 13099 13060 13104 13109
spec 9230 12726 9231
subst 13095 13096 13060 13110 13111
refl 13092
law 13113
subst 13094 13087 13060 13112 13114
+ 1 13089
= 13090 13116
= 13052 1
+ 11310 12849
+ 11310 12851
= 13120 1
+ 51 12849
+ 51 12851
= 13123 313
refl 13122
law 13125
subst 13124 12849 12726 12878 13126
= 13120 12882
refl 13119
law 13129
subst 13128 11310 51 11325 13130
subst 13121 13122 12996 13127 13131
spec 11332 12726 11333
subst 13118 13119 12996 13132 13133
refl 13088
law 13135
subst 13117 13049 12996 13134 13136
subst 13091 13092 13061 13115 13137
spec 9332 12996 12905
subst 13059 13088 13061 13138 13139
subst 13059 13061 13003 13086 13140
refl 13056
law 13142
subst 13058 13050 13003 13141 13143
+ 1 13053
= 13054 13145
refl 13051
law 13147
subst 13146 13049 12996 13134 13148
subst 13055 13056 13004 13144 13149
* 12998 1
+ 55 9330
= 13151 13152
spec 9333 313 9334
spec 13153 12996 13154
subst 13001 13051 13004 13150 13155
subst 13001 13004 12538 13048 13156
* 193 1
s 13158
* 12995 13159
* 12998 12528
= 13161 13151
= 12528 1
+ 12726 51
+ 12730 51
= 13165 1
+ 51 12522
+ 1 13167
spec 10651 12522 10653
+ 12522 51
+ 1 13170
+ 421 51
+ 5 13172
= 13173 8
= 12593 12930
spec 15 12522 1853
spec 13175 51 13176
refl 13171
law 13178
subst 13174 13170 13167 13177 13179
spec 12766 51 12767
subst 13166 13171 13168 13180 13181
subst 13166 13168 12996 13169 13182
s 12726
= 1 13165
+ 12726 0
s 13186
+ 12730 0
s 13188
= 13189 193
add0 12726
law 13191
refl 13187
law 13193
subst 13190 13186 12726 13192 13194
addS 12726 0
law 13196
subst 13166 13187 13184 13195 13197
refl 13164
law 13199
subst 13185 13164 13184 13198 13200
= 12528 193
= 12527 1
* 313 1
* 9329 5
= 13205 1
+ 55 12522
+ 244 421
= 13208 12930
refl 13207
law 13210
subst 13209 55 1 9726 13211
spec 9332 1 12905
subst 13206 13207 12726 13212 13213
= 12527 64
refl 13158
law 13216
subst 13215 193 313 11792 13217
subst 13203 13204 12726 13214 13218
refl 13159
law 13220
subst 13202 13158 12726 13219 13221
subst 13163 13184 13164 13201 13222
subst 13163 13164 12996 13183 13223
refl 13160
law 13225
subst 13162 13159 12996 13224 13226
* 1 12528
= 12529 13228
s 193
= 6074 1
+ 313 51
+ 9329 51
= 13233 1
+ 51 11773
+ 51 11745
= 13236 313
refl 13235
law 13238
subst 13237 11773 313 11775 13239
spec 11194 51 11769
subst 13234 13235 12995 13240 13241
s 313
= 1 13233
+ 313 0
s 13245
+ 9329 0
s 13247
= 13248 193
add0 313
law 13250
refl 13246
law 13252
subst 13249 13245 313 13251 13253
addS 313 0
law 13255
subst 13234 13246 13243 13254 13256
refl 13232
law 13258
subst 13244 13232 13243 13257 13259
= 6074 193
refl 13230
law 13262
subst 13261 193 313 11792 13263
subst 13231 13243 13232 13260 13264
subst 13231 13232 12995 13242 13265
* 13230 13159
refl 13267
law 13268
subst 13229 13230 12995 13266 13269
subst 12530 13160 12997 13227 13270
subst 12530 12997 12538 13157 13271
subst 12530 12538 12541 12994 13272
subst 12525 193 5 12526 13273
mp 12518 12519 13274
intro 13275
mp 12515 1853 13276
intro 13277
gen 13278
mp 196 12509 13279
intro 13280
dne 13281
intro 13282
gen 13283
mp 429 12507 13284
intro 13285
spec 198 1 1853
spec 2599 1 2600
mp 326 13288 1853
subst 3860 1 0 1853 3934
mp 2597 13289 13290
intro 13291
mp 192 13287 13292
intro 13293
gen 13294
mp 420 13286 13295
intro 13296
imp 407 89
all 13298
= 7785 17
imp 13300 89
all 13301
imp 13302 89
imp 13303 89
imp 691 13304
imp 13305 89
imp 13306 89
all 13307
imp 13308 89
* 193 5
spec 397 13310 1853
spec 13309 17 13311
imp 699 89
all 13313
imp 13314 89
spec 13313 1 1853
imp 7792 699
* 459 1
+ 13318 5
= 13319 590
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 5546 13324
imp 13325 89
imp 13326 5555
all 13327
= 400 597
imp 13329 89
all 13330
imp 13331 89
imp 13332 89
imp 268 13333
imp 13334 89
= 597 270
imp 13336 89
all 13337
imp 13338 89
imp 13339 89
imp 268 13340
imp 13341 89
imp 13335 13342
all 13343
all 13344
spec 411 112 1853
spec 13345 17 13346
spec 13328 5 13347
spec 13317 1 13348
mp 407 13349 1853
mp 277 13316 13350
intro 13351
mp 13315 1853 13352
intro 13353
gen 13354
mp 13299 13312 13355
intro 13356
dne 13357
gen 13358
gen 13359
gen 13360
mp 418 13297 13361
intro 13362
mp 406 1853 7931
intro 13364
dne 13365
mp 268 1853 13366
mp 404 1853 1853
intro 13368
intro 13369
mp 406 1853 13370
intro 13371
dne 13372
spec 542 1 1853
= 1 7944
subst 13375 400 127 1853 7952
subst 4237 400 270 7953 13376
mp 271 13374 13377
intro 13378
mp 544 1853 13379
intro 13380
gen 13381
mp 403 13373 13382
intro 13383
dne 13384
mp 274 13367 13385
intro 13386
intro 13387
gen 13388
gen 13389
gen 13390
gen 13391
mp 412 13363 13392
intro 13393
= 386 168
imp 13395 89
all 13396
imp 13397 89
imp 13398 89
imp 384 13399
imp 13400 89
imp 13401 89
all 13402
imp 13403 89
imp 396 13404
all 13405
= 7 168
imp 13407 89
all 13408
imp 13409 89
+ 979 5
= 13411 0
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13410 13416
imp 13417 89
imp 13418 89
all 13419
imp 13420 89
ind 396
+ 58 0
= 13423 0
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 317 13428
imp 13429 89
spec 13419 0 1853
mp 317 1853 11714
* 193 0
+ 13433 0
= 13434 0
spec 13425 0 1853
* 6 0
+ 13437 0
= 13438 1
mul0 193
law 13440
add0 13433
law 13442
subst 13439 13433 0 13441 13443
mp 13435 13436 13444
intro 13445
mp 13427 13432 13446
intro 13447
mp 13430 13431 13448
intro 13449
mp 13421 13422 13450
+ 646 5
= 13452 380
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 10816 13457
imp 13458 89
imp 13459 89
all 13460
imp 13461 89
mp 390 1853 1853
intro 13463
intro 13464
mp 392 1853 13465
intro 13466
dne 13467
+ 4658 5
= 13469 636
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 10903 13474
imp 13475 89
imp 13476 89
all 13477
imp 13478 89
= 6 380
imp 13480 89
= 5769 636
imp 13482 89
all 13483
imp 13484 89
+ 646 168
= 13486 380
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
imp 13485 13491
imp 13492 89
spec 13477 6 1853
imp 11744 89
= 5774 5
imp 13496 89
all 13497
imp 13498 89
imp 13495 13499
imp 5025 13500
spec 210 6 1853
spec 13501 380 13502
mp 7117 13503 1853
mp 13481 13504 1853
mp 13485 1853 13505
+ 385 6
= 13507 168
spec 13488 1 1853
+ 643 168
= 13510 1
s 386
s 7974
= 13513 193
refl 13512
law 13515
subst 13514 386 17 1853 13516
addS 385 5
law 13518
subst 13511 13512 168 13517 13519
mp 13508 13509 13520
intro 13521
mp 13490 13506 13522
intro 13523
mp 13493 13494 13524
intro 13525
mp 13479 1853 13526
intro 13527
+ 646 0
= 13529 380
imp 13530 89
all 13531
imp 13532 89
imp 13533 89
imp 4773 13534
imp 13535 89
spec 13477 0 1853
spec 317 112 1853
mp 4773 1853 13538
* 380 193
+ 13540 0
= 13541 168
spec 13531 193 1853
+ 8404 0
= 13544 1
+ 385 380
= 8249 1
+ 64 1
+ 64 168
= 13548 13549
= 1 636
= 1 168
refl 6
law 13553
subst 13552 6 380 1853 13554
refl 380
law 13556
subst 13551 380 6 13555 13557
+ 58 6
refl 13559
law 13560
subst 13550 6 380 13558 13561
subst 13547 13507 168 13520 13562
mulS 380 1
law 13564
add0 13540
law 13566
subst 13545 13540 13546 13565 13567
subst 13545 13546 168 13563 13568
mp 13542 13543 13569
intro 13570
mp 13533 13539 13571
intro 13572
mp 13536 13537 13573
intro 13574
mp 13479 1853 13575
intro 13576
mp 13481 13528 13577
intro 13578
dne 13579
mp 13479 1853 13580
intro 13581
gen 13582
mp 389 13468 13583
intro 13584
dne 13585
intro 13586
mp 392 1853 8139
intro 13588
dne 13589
mp 384 13587 13590
mp 13462 1853 13591
intro 13592
gen 13593
mp 395 1853 13594
intro 13595
dne 13596
intro 13597
gen 13598
mp 13406 13451 13599
gen 13600
mp 398 13394 13601
intro 13602
= 8 380
imp 13604 89
all 13605
imp 13606 89
imp 13607 365
imp 326 13608
all 13609
imp 13610 369
imp 13611 89
imp 13612 89
imp 326 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 377 13618
all 13619
imp 216 89
all 13621
imp 13622 89
imp 13623 365
imp 326 13624
all 13625
imp 13626 200
imp 13627 89
imp 13628 89
imp 326 13629
imp 13630 89
imp 13631 89
all 13632
imp 13633 89
ind 377
= 59 168
imp 13636 89
all 13637
imp 13638 89
imp 13623 13639
imp 326 13640
all 13641
imp 102 89
imp 13642 13643
imp 13644 89
imp 13645 89
imp 317 13646
imp 13647 89
spec 13632 193 1853
= 313 0
imp 13650 89
all 13651
imp 13652 89
spec 181 0 1853
imp 108 326
imp 322 13655
all 13656
spec 125 51 1853
spec 13657 1 13658
spec 13656 0 13659
mp 326 13660 1853
mp 13623 13661 1853
mp 13653 13654 13662
intro 13663
dne 13664
intro 13665
intro 13666
gen 13667
mp 13642 1853 13668
mp 102 13669 7767
intro 13670
mp 13645 13432 13671
intro 13672
mp 13648 13649 13673
intro 13674
mp 13634 13635 13675
= 8 636
imp 13677 89
all 13678
imp 13679 89
imp 13680 365
imp 326 13681
all 13682
imp 710 89
imp 13683 13684
imp 13685 89
imp 13686 89
imp 326 13687
imp 13688 89
imp 13689 89
all 13690
imp 13691 89
* 5 168
= 313 13693
imp 13694 89
all 13695
imp 13696 89
* 17 380
= 59 13698
imp 13699 89
all 13700
imp 13701 89
imp 13607 13702
imp 326 13703
all 13704
= 113 13693
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13705 13710
imp 13711 89
imp 13712 89
imp 13697 13713
imp 13714 89
spec 13690 12972 1853
= 313 168
imp 13717 89
all 13718
imp 13719 89
spec 333 1 1853
spec 332 6 13721
mp 326 13722 1853
spec 317 5 1853
mp 13720 13723 13724
mp 13697 1853 13725
imp 13552 89
= 70 112
imp 13728 89
all 13729
imp 13730 89
= 70 148
imp 13732 89
all 13733
imp 13734 89
imp 13731 13735
spec 346 1 1853
spec 345 5 13737
spec 13736 168 13738
imp 445 494
imp 326 13740
spec 13741 1 1853
mp 326 13742 1853
spec 348 17 11027
spec 209 168 11025
mp 13607 13745 1853
mp 13727 13746 1853
mp 384 13744 13747
mp 361 13743 13748
mp 365 13739 13749
mp 13702 1853 13750
intro 13751
= 64 13693
spec 13700 5 1853
= 11148 13698
subst 3860 1 168 1853 3934
* 1 380
= 385 13757
spec 66 168 1853
spec 13758 5 13759
subst 13755 168 1 13756 13760
mp 13753 13754 13761
intro 13762
mp 13702 1853 13763
intro 13764
mp 13727 13752 13765
intro 13766
dne 13767
intro 13768
intro 13769
gen 13770
mp 13705 1853 13771
= 8 13693
imp 13773 89
all 13774
imp 13775 89
spec 6907 1 6908
spec 8643 12972 13777
mp 121 13778 1853
spec 356 1 1853
spec 355 6 13780
mp 13720 13781 13724
mp 13776 13779 13782
mp 13709 13772 13783
intro 13784
mp 13712 13726 13785
intro 13786
mp 13715 13716 13787
intro 13788
intro 13789
mp 121 1853 1853
intro 13791
intro 13792
mp 370 1853 13793
intro 13794
dne 13795
mp 121 13790 13796
intro 13797
mp 368 1853 1853
intro 13799
intro 13800
mp 370 1853 13801
intro 13802
dne 13803
mp 368 13798 13804
intro 13805
mp 371 1853 1853
intro 13807
intro 13808
mp 373 1853 13809
intro 13810
dne 13811
mp 371 13806 13812
intro 13813
mp 373 1853 7078
intro 13815
dne 13816
mp 326 13814 13817
intro 13818
mp 374 13819 1853
mp 13692 1853 13820
intro 13821
gen 13822
mp 376 1853 13823
intro 13824
dne 13825
intro 13826
gen 13827
mp 13620 13676 13828
gen 13829
mp 379 13603 13830
intro 13831
+ 9165 1
= 13833 69
imp 13834 89
all 13835
imp 13836 89
= 25 9165
imp 13838 89
all 13839
imp 13840 89
= 113 10007
imp 13842 89
all 13843
imp 13844 89
+ 10007 1
= 13846 5
imp 13847 89
all 13848
imp 13849 89
imp 13850 121
imp 13845 13851
spec 8644 2281 8645
spec 13852 59 13853
= 5 2281
imp 3859 121
spec 110 5 1853
spec 13856 2281 13857
= 1 9165
refl 2281
law 13860
subst 13859 2281 5 9188 13861
mp 13855 13858 13862
mp 13841 13854 13863
= 13846 148
imp 13865 89
all 13866
imp 13867 89
imp 326 13868
imp 1627 13869
= 147 10018
imp 13871 89
all 13872
imp 13873 89
imp 108 13874
imp 1682 13875
all 13876
= 1991 112
imp 13878 89
all 13879
imp 13880 89
+ 2691 1
= 13882 148
imp 13883 89
all 13884
imp 13885 89
imp 108 13886
imp 13881 13887
all 13888
all 13889
spec 157 5 1853
spec 13890 5 13891
spec 13877 51 13892
spec 13870 1 13893
mp 1547 13894 7111
mp 326 13895 1853
mp 13837 13864 13896
intro 13897
gen 13898
gen 13899
mp 357 13832 13900
intro 13901
+ 11747 1
= 13903 11745
imp 13904 89
all 13905
imp 13906 89
= 9885 18
imp 13908 89
all 13909
imp 13910 89
imp 13911 8641
all 13912
spec 166 5 1853
spec 13913 1 13914
spec 164 51 13915
= 169 11745
imp 13917 89
all 13918
imp 13919 89
= 13903 168
imp 13921 89
all 13922
imp 13923 89
+ 10169 1
= 13925 380
imp 13926 89
all 13927
imp 13928 89
= 13925 5
imp 13930 89
all 13931
imp 13932 89
imp 5025 13933
imp 13929 13934
+ 9341 1
= 13936 17
imp 13937 89
all 13938
imp 13939 89
= 13936 5
imp 13941 89
all 13942
imp 13943 89
imp 108 13944
imp 13940 13945
all 13946
spec 125 11745 1853
spec 13947 6 13948
spec 13935 11773 13949
= 11745 6
imp 11749 13933
spec 110 11745 1853
spec 13952 6 13953
subst 13552 6 9329 11762 13554
subst 11749 9329 6 13955 11746
mp 13951 13954 13956
mp 13924 13950 13957
= 7 11745
imp 13959 89
all 13960
imp 13961 89
= 740 168
imp 13963 89
all 13964
imp 13965 89
imp 186 5025
imp 13966 13967
spec 5038 193 5039
spec 13968 11773 13969
mp 173 13970 1853
= 193 11773
imp 11772 186
spec 110 193 1853
spec 13973 11773 13974
subst 11776 11773 313 11775 11790
subst 11772 313 11773 13976 11792
mp 13972 13975 13977
mp 13962 13971 13978
mp 13920 13958 13979
mp 13907 13916 13980
intro 13981
gen 13982
gen 13983
mp 350 13902 13984
intro 13985
= 9668 430
imp 13987 89
all 13988
imp 13989 89
* 112 64
= 13991 69
spec 13988 64 1853
* 127 2686
= 13994 1
* 335 5
* 10018 17
= 13997 11148
refl 13996
law 13999
subst 13998 335 17 1853 14000
= 1 13997
spec 10524 1 10525
spec 10053 5 14003
subst 14002 13996 13991 14004 14000
subst 13995 13996 69 14001 14005
mp 13992 13993 14006
intro 14007
mp 13990 1853 14008
intro 14009
gen 14010
mp 338 1853 14011
intro 14012
dne 14013
intro 14014
gen 14015
gen 14016
gen 14017
mp 347 13986 14018
intro 14019
+ 11310 1
= 14021 69
imp 14022 89
all 14023
imp 14024 89
= 313 11310
imp 14026 89
all 14027
imp 14028 89
= 14021 5
imp 14030 89
all 14031
imp 14032 89
imp 14033 326
imp 14029 14034
spec 13657 11310 13658
spec 14035 59 14036
= 51 11310
= 51 1
imp 14039 326
spec 110 51 1853
spec 14040 11310 14041
= 1 11310
refl 11310
law 14044
subst 14043 11310 51 11325 14045
mp 14038 14042 14046
mp 14029 14037 14047
= 14021 148
imp 14049 89
all 14050
imp 14051 89
imp 326 14052
imp 571 14053
= 8701 10018
imp 14055 89
all 14056
imp 14057 89
imp 108 14058
imp 441 14059
all 14060
spec 8716 5 8717
spec 14061 51 14062
spec 14054 1 14063
mp 322 14064 1853
mp 326 14065 1853
mp 14025 14048 14066
intro 14067
intro 14068
gen 14069
gen 14070
mp 334 14020 14071
intro 14072
imp 97 317
spec 175 0 1853
spec 14074 1 14075
mp 97 14076 10798
gen 14077
mp 318 14073 14078
intro 14079
= 51 251
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 249 14085
imp 14086 89
= 51 270
imp 14088 89
all 14089
imp 14090 89
imp 14091 89
imp 268 14092
imp 14093 89
= 51 289
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 287 14099
imp 14100 89
imp 14094 14101
imp 262 14102
all 14103
all 14104
imp 14087 89
imp 14105 14106
imp 14107 89
imp 14108 89
imp 14087 14109
imp 14110 89
imp 14111 89
all 14112
imp 14113 89
spec 310 51 1853
s 11310
= 243 14116
imp 14117 89
all 14118
imp 14119 89
* 1 14116
+ 14121 51
= 51 14122
imp 14123 89
all 14124
imp 14125 89
imp 14126 89
imp 14120 14127
imp 14128 89
* 168 51
s 14130
= 7 14131
imp 14132 89
all 14133
imp 14134 89
* 1 14131
+ 14136 5
= 51 14137
imp 14138 89
all 14139
imp 14140 89
imp 14141 89
imp 14135 14142
imp 14143 89
* 281 51
s 14145
= 280 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 278
= 51 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
imp 14144 14159
imp 262 14160
all 14161
all 14162
imp 14129 89
imp 14163 14164
imp 14165 89
imp 14166 89
imp 14129 14167
imp 14168 89
spec 14112 51 1853
+ 242 0
= 14171 14116
spec 14118 0 1853
= 14171 1
+ 51 51
= 1 14116
= 14116 1
= 1 14175
= 14175 1
+ 51 0
s 14180
= 14181 193
add0 51
law 14183
refl 14181
law 14185
subst 14182 14180 51 14184 14186
addS 51 0
law 14188
subst 14179 14181 242 14187 14189
refl 14175
law 14191
subst 14178 14175 242 14190 14192
= 14116 193
refl 14116
law 14195
subst 14194 11310 51 11325 14196
subst 14177 242 14175 14193 14197
subst 14176 14116 14175 14198 14196
+ 14175 0
add0 14175
law 14201
= 14171 11778
refl 14171
law 14204
subst 14203 242 14175 14193 14205
subst 14174 14200 14175 14202 14206
subst 14174 14175 14116 14199 14207
mp 14172 14173 14208
intro 14209
mp 14120 1853 14210
* 0 14116
+ 14212 51
= 51 14213
spec 14124 0 1853
= 1 14213
= 14213 1
+ 0 51
spec 3 51 1853
= 14213 11773
= 14212 1
* 0 14175
spec 49 14175 1853
= 14212 48
refl 14212
law 14225
subst 14224 14116 14175 14198 14226
subst 14221 14222 0 14223 14227
refl 14213
law 14229
subst 14220 14212 0 14228 14230
subst 14217 14218 51 14219 14231
subst 14216 14213 51 14232 14230
mp 14214 14215 14233
intro 14234
mp 14126 14211 14235
intro 14236
mp 14129 1853 14237
mp 14163 1853 7169
mp 14129 14239 14237
intro 14240
mp 14166 14238 14241
intro 14242
mp 14169 14170 14243
intro 14244
mp 14114 14115 14245
intro 14246
mp 312 14080 14247
intro 14248
mp 186 1853 8485
intro 14250
dne 14251
intro 14252
gen 14253
gen 14254
mp 241 14249 14255
intro 14256
imp 3860 89
spec 209 5 11025
imp 369 361
spec 206 5 1853
spec 14260 1 14261
mp 200 14262 1853
mp 204 14259 14263
spec 13856 1 13857
subst 3860 1 5 1853 3934
mp 104 14265 14266
mp 108 1853 14267
intro 14268
mp 14258 14264 14269
intro 14270
gen 14271
gen 14272
mp 237 14257 14273
intro 14274
imp 117 89
= 221 220
* 112 193
= 220 14278
= 17 112
imp 14279 14280
imp 1311 14281
= 14278 221
= 112 5
imp 14283 14284
imp 8641 14285
all 14286
spec 226 5 1853
spec 14287 17 14288
spec 14282 1 14289
imp 13684 445
spec 206 17 1853
spec 14291 5 14292
mp 14276 14293 1853
mp 457 14290 14294
* 112 6
= 1 14296
refl 220
law 14298
subst 14297 220 221 1853 14299
mp 14277 14295 14300
subst 4762 5 17 14301 4764
mp 37 1853 14302
intro 14303
= 14278 220
imp 14305 2584
imp 132 14306
* 127 193
= 14308 221
= 127 5
imp 14309 14310
imp 6904 14311
all 14312
spec 226 17 1853
spec 14313 5 14314
spec 14307 1 14315
mp 117 14316 1853
mp 222 14317 1853
mp 37 1853 14318
intro 14319
mp 14276 14304 14320
intro 14321
dne 14322
intro 14323
gen 14324
gen 14325
gen 14326
mp 230 14275 14327
intro 14328
= 12972 0
= 127 128
= 1 1984
refl 1903
law 14333
subst 14332 1903 112 10176 14334
subst 14331 0 1 13290 14335
subst 2677 113 17 1853 14336
intro 14337
= 13548 0
= 9836 0
imp 14340 191
spec 218 64 1853
spec 14341 1 14342
+ 2686 5
= 14344 1
= 1 13693
mulS 1 5
law 14347
refl 12972
law 14349
subst 14346 12972 13548 14348 14350
subst 14345 12972 0 1853 14351
mp 14339 14343 14352
mp 191 14338 14353
intro 14354
+ 14296 12972
+ 14296 0
= 14356 14357
+ 1 13693
= 14359 11778
= 13693 0
imp 14360 14361
+ 1 13698
= 14363 13
= 13698 5
imp 14364 14365
all 14366
spec 46 12972 1853
spec 14367 0 14368
spec 14362 14296 14369
* 127 168
+ 14371 13693
= 14372 1
* 113 6
* 6731 168
= 14375 1
* 17 6
* 112 168
= 14378 1
+ 14371 0
= 1 14380
add0 14296
law 14382
refl 14357
law 14384
subst 14381 14357 14296 14383 14385
= 1 14371
refl 14296
law 14388
subst 14387 14296 14377 1853 14389
subst 14379 14296 14357 14386 14390
* 1 168
= 14375 14392
refl 14374
law 14394
subst 14393 113 17 1853 14395
subst 14376 14377 14357 14391 14396
+ 9795 112
+ 64 14398
+ 1 14399
= 1 14375
* 6914 9329
+ 5 127
* 14403 11729
= 14404 1
+ 1 64
+ 14406 14398
+ 12005 1
+ 5 9836
= 14408 14409
spec 22 64 9112
spec 14410 14398 14411
* 1 9329
* 112 9329
+ 14413 14414
* 5 11729
* 127 11729
+ 14416 14417
= 14418 1
+ 14406 14414
+ 12005 14417
= 14421 14408
= 14417 1
+ 112 9795
spec 9565 9795 9566
+ 10007 148
* 127 51
+ 14427 146
= 14428 1
+ 112 148
+ 127 146
= 14431 128
refl 14430
law 14433
subst 14432 148 9795 10549 14434
= 14428 12315
spec 53 112 1853
refl 14426
law 14438
subst 14436 10007 112 14437 14439
subst 14429 14430 14424 14435 14440
* 127 313
+ 14427 9668
= 14442 14443
spec 12083 51 12084
spec 14444 5 14445
subst 14423 14426 14424 14441 14446
subst 14423 14424 14398 14425 14447
refl 14420
law 14449
subst 14422 14414 14398 14448 14450
+ 1 14417
= 14418 14452
= 14416 1
+ 52 64
+ 2281 2686
+ 1 2686
= 14456 14457
refl 14455
law 14459
subst 14458 52 1 2284 14460
spec 9230 5 9231
subst 14454 14455 14406 14461 14462
refl 14415
law 14464
subst 14453 14413 14406 14463 14465
subst 14419 14420 14407 14451 14466
* 14403 1
+ 59 9668
= 14468 14469
spec 79 112 9241
spec 14470 9329 14471
subst 14405 14415 14407 14467 14472
subst 14405 14407 14400 14412 14473
* 6914 6
* 14403 168
= 14476 14468
refl 14475
law 14478
subst 14477 6 9329 11762 14479
spec 9565 1 9566
subst 14393 113 6914 14481 14395
subst 14376 14475 14402 14480 14482
subst 14376 14402 14400 14474 14483
subst 14401 14374 14400 14484 14395
+ 14398 14406
+ 9818 127
+ 14487 12005
= 14488 1
+ 64 112
+ 1 14490
+ 9795 14491
+ 2686 127
+ 5 14493
+ 9818 14494
= 14495 1
+ 9795 14490
+ 1 14497
+ 9818 14493
+ 5 14499
= 14500 8
+ 9818 9836
+ 2686 11180
= 14502 14503
spec 12207 64 12208
spec 14504 112 14505
refl 14498
law 14507
subst 14501 14497 14399 14506 14508
spec 12207 1 12208
spec 11182 14490 14510
subst 14496 14498 14400 14509 14511
+ 112 14406
+ 9795 14513
+ 127 12005
+ 9818 14515
= 14516 11180
= 14515 1
+ 112 64
+ 1 14519
+ 127 2686
+ 5 14521
= 14522 8
spec 9565 64 9566
refl 14520
law 14525
subst 14523 14519 14490 14524 14526
spec 9587 64 9588
subst 14518 14520 14491 14527 14528
refl 14514
law 14530
subst 14517 14513 14491 14529 14531
+ 14487 1
+ 9818 128
= 14533 14534
+ 9933 5
+ 14536 1
= 14537 12203
all 14538
spec 23 9795 1853
spec 14539 112 14540
spec 14535 14406 14541
subst 14489 14514 14492 14532 14542
subst 14489 14492 14400 14512 14543
+ 14398 12972
+ 14487 13693
= 14546 14533
= 13693 1
= 13693 59
subst 14549 6 9329 11762 14350
subst 14548 14413 14406 14463 14550
refl 14545
law 14552
subst 14547 12972 14406 14551 14553
= 14372 14359
= 14371 1
= 14371 9668
subst 14557 6 9329 11762 14389
subst 14556 14414 14398 14448 14558
refl 14356
law 14560
subst 14555 14296 14398 14559 14561
subst 14373 14545 14486 14554 14562
subst 14373 14486 14400 14544 14563
subst 14373 14400 14374 14485 14564
subst 14373 14374 14357 14397 14565
mp 14358 14370 14566
mp 14330 14355 14567
mp 2584 1853 14568
intro 14569
gen 14570
mp 116 1853 14571
intro 14572
dne 14573
intro 14574
intro 14575
gen 14576
gen 14577
gen 14578
mp 227 14329 14579
intro 14580
+ 5 193
= 14582 0
= 193 0
imp 14583 14584
imp 217 14585
all 14586
= 11778 0
= 0 0
imp 14588 14589
ind 217
refl 0
law 14592
intro 14593
mp 14590 14591 14594
= 9 0
nz 8
law 14597
s 18
= 14599 1
+ 17 6
= 1 14601
addS 5 1
law 14603
refl 14582
law 14605
subst 14602 14582 9 14604 14606
subst 14600 14582 0 1853 14607
mp 14596 14598 14608
intro 14609
dne 14610
intro 14611
intro 14612
gen 14613
mp 14587 14595 14614
gen 14615
mp 219 14581 14616
intro 14617
spec 5038 1 5039
spec 10792 5 14619
spec 6055 1 6056
mp 108 14621 1853
mp 187 14622 1853
mp 186 14620 14623
mp 204 14624 1853
mp 1542 7151 14625
intro 14626
dne 14627
intro 14628
intro 14629
gen 14630
gen 14631
mp 215 14618 14632
intro 14633
mp 192 13287 1853
spec 1303 1 1853
+ 636 5
= 14637 1
= 1 133
refl 135
law 14640
subst 14639 135 17 1853 14641
subst 4672 17 135 14642 4680
= 14637 128
+ 51 6914
+ 112 193
+ 127 6
= 1 14647
= 14647 1
+ 112 313
+ 127 9329
= 14651 1
+ 51 113
+ 51 6731
= 14654 313
refl 14653
law 14656
subst 14655 113 6914 14481 14657
+ 127 313
+ 51 128
= 14659 14660
spec 9577 51 9578
spec 14661 1 14662
subst 14652 14653 14645 14658 14663
= 14647 128
refl 14646
law 14666
subst 14665 193 313 11792 14667
subst 14649 14650 14645 14664 14668
subst 14648 14646 14645 14669 14667
+ 9962 1
+ 9310 5
= 14672 1
+ 9310 1
= 14674 14660
spec 11195 112 11196
spec 14675 1 14676
subst 14673 14653 14645 14658 14677
= 14637 13
refl 740
law 14680
subst 14679 380 9962 10186 14681
subst 14638 14671 14645 14678 14682
subst 14638 14645 14646 14670 14683
subst 14644 193 5 12526 14684
subst 14638 135 17 14643 14685
mp 1264 14636 14686
intro 14687
mp 1305 1853 14688
intro 14689
gen 14690
mp 196 14635 14691
intro 14692
dne 14693
mp 1267 1853 14694
intro 14695
= 112 113
= 1 1903
refl 1870
law 14699
subst 14698 1870 17 12153 14700
subst 14697 0 1 13290 14701
subst 5322 25 5 1853 14702
mp 37 1853 14703
intro 14704
dne 14705
mp 1267 1853 14706
intro 14707
mp 192 14696 14708
intro 14709
dne 14710
mp 1267 1853 14711
intro 14712
gen 14713
mp 107 1853 14714
intro 14715
dne 14716
intro 14717
intro 14718
gen 14719
gen 14720
mp 211 14634 14721
intro 14722
= 8 168
imp 14724 89
all 14725
imp 14726 89
imp 238 14727
all 14728
imp 206 14729
all 14730
imp 97 89
imp 14732 13623
all 14733
ind 206
mp 97 1853 10798
intro 14736
dne 14737
intro 14738
gen 14739
mp 14734 14735 14740
= 25 380
imp 14742 89
all 14743
imp 14744 89
spec 175 1 1853
spec 174 17 14746
spec 14291 1 1853
= 637 6
imp 14749 89
all 14750
imp 14751 89
imp 710 14752
spec 175 17 1853
spec 14753 1 14754
mp 121 14755 1853
subst 5035 193 5 12526 14756
mp 1267 1853 14757
intro 14758
mp 369 14748 14759
mp 361 14747 14760
subst 13680 193 5 12526 14761
mp 14745 1853 14762
intro 14763
gen 14764
mp 196 14635 14765
intro 14766
dne 14767
mp 14727 1853 14768
intro 14769
spec 97 6 1853
subst 13607 0 1 13290 14771
mp 14727 1853 14772
intro 14773
mp 192 14770 14774
intro 14775
dne 14776
intro 14777
gen 14778
intro 14779
gen 14780
mp 14731 14741 14781
mp 207 14723 14782
intro 14783
imp 14584 89
= 6 193
imp 14786 89
all 14787
imp 14788 89
imp 14785 14789
imp 198 14790
all 14791
imp 14589 89
= 0 193
imp 14794 89
all 14795
imp 14796 89
imp 14793 14797
ind 198
mp 14589 1853 14593
intro 14800
dne 14801
intro 14802
mp 14798 14799 14803
= 193 193
spec 14787 1 1853
refl 193
law 14807
mp 14805 14806 14808
intro 14809
intro 14810
intro 14811
gen 14812
mp 14792 14804 14813
mp 199 14784 14814
intro 14815
mp 186 14620 1853
spec 110 1 1853
spec 109 5 14818
subst 4762 5 1 1853 4764
mp 3860 14819 14820
mp 204 14817 14821
mp 1542 7151 14822
intro 14823
intro 14824
gen 14825
gen 14826
mp 190 14816 14827
intro 14828
nz 1
law 14830
= 14582 1868
+ 1 6
= 14833 11778
= 6 0
imp 14834 14835
+ 1 168
= 14837 13
= 168 5
imp 14838 14839
all 14840
spec 46 193 1853
spec 14841 0 14842
spec 14836 5 14843
= 14601 1
= 1 1870
refl 1868
law 14847
subst 14846 1868 5 2276 14848
subst 11728 5 1868 14849 1853
+ 17 9329
= 14851 1
+ 17 313
= 14853 11738
spec 9418 51 9419
spec 14854 1 14855
subst 14852 10650 11725 11736 14856
= 14601 25
subst 14858 193 313 11792 14606
subst 14845 10649 11725 14857 14859
subst 14845 11725 7 11767 14860
subst 14845 7 1868 14850 14861
mp 14832 14844 14862
mp 14584 14831 14863
mp 89 1853 14864
intro 14865
gen 14866
mp 179 1853 14867
intro 14868
dne 14869
intro 14870
gen 14871
mp 182 14829 14872
intro 14873
spec 13964 1 1853
+ 380 5
= 14876 193
= 1 135
refl 25
law 14879
subst 14878 25 5 1853 14880
subst 4762 5 25 14881 4764
= 14876 1
+ 51 42
s 25
s 135
= 1 14886
= 14886 1
+ 42 51
+ 5 112
+ 14890 51
= 14891 1
+ 1 11729
spec 10651 17 10653
+ 1 11747
+ 5 10169
= 14896 8
refl 14895
law 14898
subst 14897 11747 11729 12148 14899
+ 14890 1
= 14901 9416
spec 22 17 9112
spec 14902 51 14903
subst 14892 14895 14893 14900 14904
subst 14892 14893 14884 14894 14905
s 42
= 1 14891
+ 42 0
s 14909
+ 14890 0
s 14911
= 14912 193
add0 42
law 14914
refl 14910
law 14916
subst 14913 14909 42 14915 14917
addS 42 0
law 14919
subst 14892 14910 14907 14918 14920
refl 14889
law 14922
subst 14908 14889 14907 14921 14923
= 14886 193
spec 6915 1 6916
refl 14885
law 14927
subst 14925 25 42 14926 14928
subst 14888 14907 14889 14924 14929
subst 14888 14889 14884 14906 14930
subst 14887 14885 14884 14931 14928
+ 9962 5
= 14933 1
+ 51 135
= 14935 313
refl 11738
law 14937
subst 14936 25 42 14926 14938
= 14671 14653
spec 11195 17 11196
spec 14940 1 14941
subst 14934 11738 14884 14939 14942
= 14876 13
refl 169
law 14945
subst 14944 168 11729 12163 14946
subst 14883 11737 14884 14943 14947
subst 14883 14884 14885 14932 14948
subst 14877 25 5 14882 14949
mp 170 14875 14950
intro 14951
mp 13966 1853 14952
intro 14953
gen 14954
mp 107 1853 14955
intro 14956
dne 14957
intro 14958
gen 14959
gen 14960
mp 176 14874 14961
intro 14962
spec 130 1 1853
+ 113 5
= 14965 18
= 9885 113
= 6731 112
imp 14967 14968
= 6609 8
= 6608 5
imp 14970 14971
all 14972
spec 40 113 1853
spec 14973 17 14974
spec 14969 5 14975
+ 6731 17
= 14977 1
+ 1 14890
+ 133 5
= 1 14980
= 14980 1
+ 17 127
+ 14983 5
= 14984 1
+ 5 6914
spec 32 112 9434
+ 17 6731
= 14988 25
refl 9416
law 14990
subst 14989 113 6914 14481 14991
+ 14983 1
+ 17 128
= 14993 14994
spec 9070 112 9071
spec 14995 1 14996
subst 14985 9416 14986 14992 14997
subst 14985 14986 14979 14987 14998
= 14980 13
spec 9565 5 9566
refl 159
law 15002
subst 15000 135 14890 15001 15003
subst 14982 14901 14979 14999 15004
subst 14981 159 14979 15005 15003
+ 6914 5
+ 14403 17
= 15008 1
+ 1 135
+ 5 133
= 15011 8
refl 15010
law 15013
subst 15012 135 14890 15001 15014
+ 14403 1
= 15016 9586
spec 22 112 9112
spec 15017 5 15018
subst 15009 15010 14979 15015 15019
= 14977 42
refl 14965
law 15022
subst 15021 113 6914 14481 15023
subst 14978 15007 14979 15020 15024
subst 14978 14979 159 15006 15025
subst 14978 159 18 1853 15026
mp 14966 14976 15027
mp 114 14964 15028
intro 15029
mp 132 1853 15030
intro 15031
gen 15032
mp 162 1853 15033
intro 15034
dne 15035
intro 15036
gen 15037
gen 15038
gen 15039
mp 167 14963 15040
intro 15041
* 446 112
+ 15043 1
= 15044 146
imp 15045 89
all 15046
imp 15047 89
* 590 127
+ 15049 1
= 15050 15043
imp 15051 89
all 15052
imp 15053 89
+ 9795 9668
+ 15043 15055
= 15056 146
spec 15052 15055 1853
+ 9818 64
+ 15049 15059
= 15060 2720
= 1 8961
refl 553
law 15063
subst 15062 553 127 1853 15064
subst 4164 127 553 15065 4328
* 8961 5
+ 9818 15067
+ 15049 15068
* 8961 1
= 15069 15070
= 1 6731
refl 113
law 15073
subst 15072 113 17 1853 15074
subst 4672 17 113 15075 4680
= 15069 1
+ 9795 9933
+ 4096 15078
+ 64 15079
* 553 113
* 8961 6731
= 1 15082
= 15082 1
+ 5 446
* 15085 6914
+ 17 590
* 15087 14403
= 15088 1
+ 64 9795
+ 4096 9933
+ 15090 15091
+ 2686 9818
* 127 590
+ 3784 15094
+ 15093 15095
= 15096 1
+ 9795 15091
+ 64 15098
+ 9818 15095
+ 2686 15100
= 15101 9836
+ 9818 9040
+ 3784 11180
= 15103 15104
spec 12207 4096 12208
spec 15105 9933 15106
refl 15099
law 15108
subst 15102 15098 15079 15107 15109
+ 15093 1
= 15111 14503
spec 9953 9795 9954
spec 15112 15091 15113
subst 15097 15099 15080 15110 15114
* 5 6914
* 446 6914
+ 15116 15117
* 17 14403
* 590 14403
+ 15119 15120
= 15121 1
+ 15090 15117
+ 15093 15120
= 15124 15111
= 15120 1
+ 9326 15043
+ 3792 15049
= 15128 1
+ 4096 15043
+ 3784 15049
= 15131 9040
spec 2697 112 2698
refl 15130
law 15134
subst 15132 15043 9933 15133 15135
+ 1 15049
= 15128 15137
refl 15127
law 15139
subst 15138 9326 4096 9650 15140
subst 15129 15130 15091 15136 15141
* 590 8
+ 3792 2669
= 15143 15144
* 597 8
+ 2730 2668
= 15146 15147
all 15148
spec 74 446 1853
spec 15149 1 15150
spec 15145 112 15151
subst 15126 15127 15091 15142 15152
refl 15123
law 15154
subst 15125 15117 15091 15153 15155
+ 1 15120
= 15121 15157
= 15119 1
+ 59 9795
+ 69 9818
= 15161 12027
refl 15160
law 15163
subst 15162 59 64 11240 15164
spec 9179 1 9180
spec 72 112 15166
subst 15159 15160 15090 15165 15167
refl 15118
law 15169
subst 15158 15116 15090 15168 15170
subst 15122 15123 15092 15156 15171
* 15087 1
+ 70 2669
= 15173 15174
* 135 1
+ 335 59
= 15176 15177
all 15178
spec 80 5 1853
spec 15179 446 15180
spec 15175 6914 15181
subst 15089 15118 15092 15172 15182
subst 15089 15092 15080 15115 15183
* 15085 113
* 15087 6731
= 15186 15173
refl 15185
law 15188
subst 15187 113 6914 14481 15189
* 1 6731
= 15082 15191
spec 9272 5 9273
refl 15081
law 15194
subst 15192 553 15085 15193 15195
subst 15084 15185 15086 15190 15196
subst 15084 15086 15080 15184 15197
subst 15083 15081 15080 15198 15195
+ 4096 9795
+ 64 15200
+ 9933 15201
+ 3784 9818
+ 2686 15203
+ 15094 15204
= 15205 1
+ 9933 15200
+ 64 15207
+ 15094 15203
+ 2686 15209
= 15210 9836
= 15209 1
+ 9933 9795
+ 4096 15213
+ 15094 9818
+ 3784 15215
= 15216 9040
+ 15094 1
+ 1 15094
= 15218 15219
spec 15 9933 1853
spec 15220 9795 15221
refl 15214
law 15223
subst 15217 15213 15078 15222 15224
+ 15094 9040
+ 3784 15218
= 15226 15227
* 446 597
+ 15229 8
+ 15229 1
+ 5 15231
= 15230 15232
all 15233
spec 34 9933 1853
spec 15234 4096 15235
spec 15228 9795 15236
subst 15212 15214 15079 15225 15237
refl 15208
law 15239
subst 15211 15207 15079 15238 15240
+ 15094 9836
+ 2686 15218
= 15242 15243
spec 15234 64 15235
spec 15244 15200 15245
subst 15206 15208 15080 15241 15246
* 553 1
+ 9795 15248
+ 9933 15249
+ 15094 15068
= 15251 15218
= 15068 1
+ 64 4096
+ 9795 15254
+ 2686 3784
+ 9818 15256
= 15257 1
+ 9795 4096
+ 64 15259
+ 9818 3784
+ 2686 15261
= 15262 9836
spec 12028 4096 12029
refl 15260
law 15265
subst 15263 15259 15200 15264 15266
spec 14504 4096 14505
subst 15258 15260 15201 15267 15268
= 15068 11180
= 15067 1
* 15085 1
* 15087 5
= 15273 1
+ 59 9326
+ 69 3792
= 15276 1
+ 64 9326
+ 2686 3792
= 15279 9836
refl 15278
law 15281
subst 15280 9326 4096 9650 15282
= 15276 9654
refl 15275
law 15285
subst 15284 59 64 11240 15286
subst 15277 15278 15254 15283 15287
spec 15175 1 15181
subst 15274 15275 15254 15288 15289
= 15067 64
refl 15248
law 15292
subst 15291 553 15085 15193 15293
subst 15271 15272 15254 15290 15294
refl 15249
law 15296
subst 15270 15248 15254 15295 15297
subst 15253 15255 15201 15269 15298
refl 15250
law 15300
subst 15252 15249 15201 15299 15301
+ 1 15068
= 15069 15303
+ 15043 15249
refl 15305
law 15306
subst 15304 15043 9933 15133 15307
subst 15077 15250 15202 15302 15308
subst 15077 15202 15080 15247 15309
subst 15077 15080 15081 15199 15310
subst 15071 113 17 15076 15311
subst 15061 553 127 15066 15312
mp 15057 15058 15313
intro 15314
mp 15054 1853 15315
intro 15316
gen 15317
mp 116 1853 15318
intro 15319
dne 15320
mp 15048 1853 15321
intro 15322
gen 15323
mp 131 1853 15324
intro 15325
dne 15326
intro 15327
intro 15328
gen 15329
gen 15330
gen 15331
gen 15332
mp 158 15042 15333
intro 15334
+ 1177 1
= 15336 133
imp 15337 89
all 15338
imp 15339 89
+ 2461 1
= 15341 1177
imp 15342 89
all 15343
imp 15344 89
+ 1177 8
= 15346 133
spec 15343 8 1853
+ 2461 18
= 15349 6914
+ 8961 1
= 15349 15351
= 15349 1
+ 112 446
+ 5 15354
+ 1 15355
+ 553 113
+ 8961 6731
= 1 15358
= 15358 1
+ 15085 6914
+ 15087 14403
= 15362 1
+ 1 15354
+ 5 15364
spec 32 15354 9434
+ 446 6914
+ 5 15367
+ 590 14403
+ 17 15369
= 15370 25
= 15369 1
+ 1 1177
+ 5 2461
= 15374 8
spec 9272 112 9273
refl 15373
law 15377
subst 15375 1177 15354 15376 15378
+ 590 8
+ 5 1030
= 15380 15381
+ 597 8
+ 5 2125
= 15383 15384
all 15385
spec 34 446 1853
spec 15386 1 15387
spec 15382 112 15388
subst 15372 15373 15364 15379 15389
refl 15368
law 15391
subst 15371 15367 15364 15390 15392
+ 15087 1
+ 17 1030
= 15394 15395
spec 9070 446 9071
spec 15396 6914 15397
subst 15363 15368 15365 15393 15398
subst 15363 15365 15356 15366 15399
+ 15085 113
+ 15087 6731
= 15402 15394
refl 15401
law 15404
subst 15403 113 6914 14481 15405
+ 1 6731
= 15358 15407
refl 15357
law 15409
subst 15408 553 15085 15193 15410
subst 15360 15401 15361 15406 15411
subst 15360 15361 15356 15400 15412
subst 15359 15357 15356 15413 15410
+ 15354 13
+ 127 590
+ 15416 9121
= 15417 1
+ 1 15085
+ 112 15419
+ 5 15087
+ 127 15421
= 15422 1
+ 112 15085
+ 1 15424
+ 127 15087
+ 5 15426
= 15427 8
+ 127 25
= 15429 14994
spec 9577 5 9578
spec 15430 446 15431
refl 15425
law 15433
subst 15428 15424 15355 15432 15434
spec 9587 15085 9588
subst 15423 15425 15356 15435 15436
+ 446 13
+ 112 15438
+ 590 9121
+ 127 15440
= 15441 128
= 15440 1
+ 1 553
+ 5 8961
= 15445 8
refl 15444
law 15447
subst 15446 553 15085 15193 15448
spec 15382 5 15388
subst 15443 15444 15419 15449 15450
refl 15439
law 15452
subst 15442 15438 15419 15451 15453
+ 15416 1
+ 127 1030
= 15455 15456
+ 553 1
= 15458 9574
all 15459
spec 23 112 1853
spec 15460 446 15461
spec 15457 13 15462
subst 15418 15439 15420 15454 15463
subst 15418 15420 15356 15437 15464
+ 15354 8
+ 15416 18
= 15467 15455
refl 15466
law 15469
subst 15468 8 13 9376 15470
+ 1 18
= 15349 15472
refl 15346
law 15474
subst 15473 1177 15354 15376 15475
subst 15353 15466 15415 15471 15476
subst 15353 15415 15356 15465 15477
subst 15353 15356 15357 15414 15478
subst 15352 113 17 15076 15479
subst 15350 553 127 15066 15480
mp 15347 15348 15481
intro 15482
mp 15345 1853 15483
intro 15484
gen 15485
mp 116 1853 15486
intro 15487
dne 15488
mp 15340 1853 15489
intro 15490
gen 15491
mp 131 1853 15492
intro 15493
dne 15494
intro 15495
intro 15496
gen 15497
gen 15498
gen 15499
gen 15500
mp 145 15335 15501
intro 15502
= 9585 17
spec 13879 8 1853
+ 446 18
= 15506 1
= 15506 13
= 1 6608
subst 15509 6731 112 1853 6738
refl 112
law 15511
subst 10981 112 6731 15510 15512
+ 1 14403
+ 6608 5
= 1 15515
= 15515 1
+ 6911 5
= 15518 1
+ 5 4303
spec 32 127 9434
+ 17 553
= 15522 25
spec 9342 1 9343
refl 9586
law 15525
subst 15523 128 4303 15524 15526
+ 6911 1
+ 17 1991
= 15528 15529
spec 9070 127 9071
spec 15530 1 15531
subst 15519 9586 15520 15527 15532
subst 15519 15520 15514 15521 15533
= 15515 13
spec 9342 5 9343
refl 9885
law 15537
subst 15535 6731 14403 15536 15538
subst 15517 15016 15514 15534 15539
subst 15516 9885 15514 15540 15538
+ 127 13
+ 446 9121
= 15543 1
+ 5 6608
= 15545 8
refl 15407
law 15547
subst 15546 6731 14403 15536 15548
all 15382
spec 34 127 1853
spec 15550 1 15551
spec 9576 5 15552
subst 15544 15407 15514 15549 15553
= 15506 1991
refl 9585
law 15556
subst 15555 8 13 9376 15557
subst 15507 15542 15514 15554 15558
subst 15507 15514 9885 15541 15559
subst 15508 6731 112 15513 15560
subst 15507 113 17 15076 15561
mp 15504 15505 15562
intro 15563
mp 13881 1853 15564
intro 15565
gen 15566
mp 116 1853 15567
intro 15568
dne 15569
mp 8641 1853 15570
intro 15571
gen 15572
mp 116 1853 15573
intro 15574
dne 15575
intro 15576
intro 15577
gen 15578
gen 15579
gen 15580
mp 126 15503 15581
intro 15582
= 1868 1
spec 106 0 1853
= 1870 1
subst 15586 5 1 1853 2276
mp 15584 15585 15587
intro 15588
intro 15589
gen 15590
gen 15591
mp 111 15583 15592
intro 15593
= 11773 193
spec 100 51 1853
= 1 6
subst 15597 193 313 11792 14808
subst 11777 313 193 15598 11775
mp 15595 15596 15599
intro 15600
gen 15601
mp 103 15594 15602
intro 15603
spec 95 1 1853
spec 3 1 1853
mp 3 15605 15606
intro 15607
gen 15608
mp 98 15604 15609
intro 15610
= 11778 1
spec 90 0 1853
mp 15612 15613 11782
intro 15614
gen 15615
mp 93 15611 15616
intro 15617
* 69 193
* 17 221
= 15619 15620
imp 84 15621
all 15622
* 59 0
* 1 0
* 5 15625
= 15624 15626
ind 84
* 69 0
= 15629 1
* 5 0
* 17 0
= 15632 70
= 1 15631
mul0 1
law 15635
refl 15625
law 15637
subst 15634 15625 0 15636 15638
refl 15631
law 15640
subst 15633 0 15625 15639 15641
= 1 15632
mul0 5
law 15644
subst 15643 15631 0 15645 15641
subst 2597 15631 15626 15642 15646
mul0 59
law 15648
subst 15630 0 15626 15647 15649
mp 15627 15628 15650
* 430 6
= 15652 1
+ 82 69
* 430 5
+ 15655 430
= 15656 1
+ 83 69
+ 12449 430
= 15659 1
+ 59 5
* 17 15661
+ 69 17
* 112 15663
= 15664 335
= 1 14377
mulS 5 1
law 15667
refl 221
law 15669
subst 15666 221 15661 15668 15670
refl 15662
law 15672
subst 15665 15661 221 15671 15673
= 1 15664
+ 69 1
* 112 15676
+ 12449 335
= 15677 15678
spec 10021 59 10022
spec 15679 5 15680
subst 15675 15662 15658 15681 15673
subst 15660 15662 15620 15674 15682
= 15656 11534
refl 15654
law 15685
subst 15684 82 83 1853 15686
subst 15657 15658 15620 15683 15687
mulS 69 1
law 15689
subst 15653 15654 15620 15688 15690
intro 15691
gen 15692
mp 15623 15651 15693
gen 15694
gen 15695
mp 87 15618 15696
intro 15697
+ 112 17
* 15699 5
= 15700 1
* 1 18
* 5 15699
= 15703 1
+ 11148 64
+ 9795 2686
= 15706 1
+ 70 64
+ 148 2686
+ 148 1
= 15709 15710
spec 66 1 1853
spec 65 5 15712
refl 15708
law 15714
subst 15711 64 59 15713 15715
= 15706 14457
spec 65 17 15712
refl 15705
law 15719
subst 15717 11148 70 15718 15720
subst 15707 15708 77 15716 15721
* 5 113
+ 9795 59
= 15723 15724
spec 73 17 9216
spec 15725 5 15726
subst 15704 15705 77 15722 15727
* 15699 1
* 1 15699
= 15729 15730
spec 66 18 1853
spec 15731 1 15732
subst 15701 15702 77 15728 15733
gen 15734
gen 15735
gen 15736
mp 81 15698 15737
intro 15738
* 17 14582
+ 69 220
= 15740 15741
imp 72 15742
all 15743
* 5 11778
+ 59 15631
= 15745 15746
ind 72
* 17 1868
= 15749 1
= 69 1
+ 59 0
+ 69 0
= 15753 15676
refl 15752
law 15755
subst 15754 0 15631 15646 15756
= 1 15753
add0 59
law 15759
subst 15758 15752 59 15760 15756
subst 15751 15752 15746 15757 15761
= 15749 70
refl 15745
law 15764
subst 15763 11778 1 11782 15765
subst 15750 59 15746 15762 15766
mp 15747 15748 15767
* 112 14601
= 15769 1
* 17 9
* 112 14599
= 15772 1
+ 68 17
* 112 18
+ 15775 112
= 15776 1
+ 71 17
+ 430 148
+ 15779 112
= 15780 1
+ 70 17
+ 69 15782
+ 148 112
+ 430 15784
+ 430 1
= 15785 15786
mulS 17 1
law 15788
subst 14297 220 15782 15789 14299
refl 15783
law 15791
subst 15787 15782 220 15790 15792
+ 15779 1
+ 430 15710
= 15794 15795
+ 3976 5
+ 15797 1
+ 3976 8
= 15798 15799
all 15800
spec 23 69 1853
spec 15801 70 15802
spec 15796 17 15803
subst 15781 15783 15741 15793 15804
= 15776 6914
refl 15774
law 15807
subst 15806 68 71 1853 15808
subst 15777 15778 15741 15805 15809
mulS 17 8
law 15811
subst 15773 15774 15741 15810 15812
= 15769 335
refl 15740
law 15815
subst 15814 14582 9 14604 15816
subst 15770 15771 15741 15813 15817
intro 15818
gen 15819
mp 15744 15768 15820
gen 15821
gen 15822
mp 75 15739 15823
intro 15824
= 221 13310
imp 65 15826
all 15827
= 15625 48
ind 65
= 15631 1
* 0 5
= 1 15832
spec 49 1 1853
refl 48
law 15835
subst 15833 48 0 15834 15836
subst 15831 0 48 15837 15636
mp 15829 15830 15838
= 14377 1
= 15663 1
+ 64 5
= 1 6071
spec 62 1 1853
spec 61 5 15844
refl 13310
law 15846
subst 15843 13310 15842 15845 15847
= 15663 42
refl 15661
law 15850
subst 15849 59 64 1853 15851
subst 15841 15842 13310 15848 15852
subst 15840 15661 13310 15853 15668
intro 15854
gen 15855
mp 15828 15839 15856
gen 15857
mp 67 15825 15858
intro 15859
* 6 193
+ 221 193
= 15861 15862
imp 61 15863
all 15864
+ 15625 0
= 13433 15866
ind 61
= 13437 1
+ 15631 0
= 1 15870
add0 15625
law 15872
refl 15866
law 15874
subst 15871 15866 15625 15873 15875
subst 2597 15625 15866 15876 15639
subst 15869 0 15866 15877 13441
mp 15867 15868 15878
* 168 6
= 15880 1
+ 278 168
= 15882 1
+ 60 6
+ 69 5
+ 15885 168
= 15886 1
+ 60 5
s 15888
+ 15885 17
s 15890
= 15891 1
+ 15661 1
s 15893
+ 15663 5
s 15895
= 15896 1
+ 15661 193
+ 15663 6
= 15899 14833
refl 15898
law 15901
subst 15900 15661 221 15671 15902
= 1 15899
addS 15661 1
law 15905
subst 15904 15898 15894 15906 15902
subst 15897 15898 15862 15903 15907
= 15891 193
+ 15885 1
+ 15676 5
= 15910 15911
+ 523 1
+ 15786 5
= 15913 15914
all 15915
spec 29 59 1853
spec 15916 1 15917
spec 15912 5 15918
refl 15889
law 15920
subst 15909 15888 15893 15919 15921
subst 15892 15894 15862 15908 15922
addS 60 5
law 15924
subst 15887 15889 15862 15923 15925
= 15882 14837
subst 15927 58 60 1853 13561
subst 15883 15884 15862 15926 15928
mulS 6 1
law 15930
subst 15881 13559 15862 15929 15931
intro 15932
gen 15933
mp 15865 15879 15934
gen 15935
mp 63 15860 15936
intro 15937
* 51 193
= 15939 193
imp 56 15940
all 15941
* 51 0
= 15943 0
ind 56
mul0 51
law 15946
mp 15944 15945 15947
* 51 6
= 15949 1
+ 55 51
+ 244 51
= 15952 1
+ 55 0
s 15954
+ 244 0
s 15956
= 15957 1
s 55
= 245 193
refl 15959
law 15961
subst 15960 55 1 1853 15962
= 15957 193
add0 55
law 15965
refl 15955
law 15967
subst 15964 15954 55 15966 15968
subst 15958 15959 193 15963 15969
addS 55 0
law 15971
subst 15953 15955 193 15970 15972
mulS 51 1
law 15974
subst 15950 15951 193 15973 15975
intro 15976
gen 15977
mp 15942 15948 15978
mp 57 15938 15979
intro 15980
= 2281 1
+ 15625 1
+ 15631 5
= 15984 1
= 15984 13
refl 15983
law 15987
subst 15986 15625 0 15636 15988
subst 15985 2 1 15606 15989
mulS 1 0
law 15991
subst 15982 15983 1 15990 15992
gen 15993
mp 54 15981 15994
intro 15995
* 0 193
= 15997 0
imp 49 15998
all 15999
* 0 0
= 16001 0
ind 49
mul0 0
law 16004
mp 16002 16003 16005
* 0 6
= 16007 1
+ 48 0
+ 15832 0
= 16010 1
add0 48
law 16012
subst 16011 48 0 1853 16013
mulS 0 1
law 16015
subst 16008 16009 0 16014 16016
intro 16017
gen 16018
mp 16000 16006 16019
mp 50 15996 16020
intro 16021
= 113 25
imp 16023 2584
= 128 8
imp 16025 14310
all 16026
spec 40 17 1853
spec 16027 5 16028
spec 16024 1 16029
= 135 1
= 14890 1
spec 14 5 11774
subst 16032 13 8 16033 1853
subst 16031 42 8 16034 14926
mp 36 16030 16035
intro 16036
gen 16037
gen 16038
gen 16039
mp 47 16022 16040
intro 16041
+ 17 193
= 16043 14582
imp 16044 37
imp 38 16045
all 16046
= 1868 11778
imp 16048 104
ind 38
subst 15586 11778 1 11782 1853
subst 3859 1868 1 16051 14849
intro 16052
mp 16049 16050 16053
= 14885 9
inj 25 8
law 16056
+ 112 6
= 16058 1
subst 16059 14582 9 14604 1853
= 1 16058
addS 17 1
law 16062
refl 16043
law 16064
subst 16061 16043 14885 16063 16065
subst 14888 16043 9 16060 16066
mp 16055 16057 16067
mp 36 1853 16068
intro 16069
intro 16070
gen 16071
mp 16047 16054 16072
gen 16073
gen 16074
mp 41 16042 16075
intro 16076
+ 112 18
= 16078 1
+ 15699 5
= 16080 1
+ 9121 1
+ 17 112
+ 16083 1
= 16084 9863
spec 9070 17 9071
spec 16085 1 16086
= 16080 13
spec 6915 5 6916
refl 19
law 16090
subst 16088 18 9121 16089 16091
subst 16081 16082 31 16087 16092
= 1 16080
+ 15699 1
= 16095 9862
spec 9887 5 9888
spec 16096 1 16097
subst 16094 19 20 16098 16091
subst 16079 19 31 16093 16099
gen 16100
gen 16101
gen 16102
mp 35 16077 16103
intro 16104
+ 17 13
+ 135 17
= 1 16107
spec 9887 1 9888
spec 9069 5 16109
refl 26
law 16111
subst 16108 26 16106 16110 16112
= 16078 113
refl 20
law 16115
subst 16114 8 13 9376 16116
subst 16079 16106 26 16113 16117
subst 16081 20 26 16118 16098
gen 16119
gen 16120
gen 16121
mp 30 16105 16122
intro 16123
+ 18 193
+ 17 14582
= 16125 16126
imp 21 16127
all 16128
+ 8 0
+ 5 11778
= 16130 16131
ind 21
+ 18 0
= 16134 1
= 18 25
= 1 1868
refl 11778
law 16138
subst 16137 11778 1 11782 16139
refl 8
law 16141
subst 16136 1 11778 16140 16142
add0 8
law 16144
subst 16135 8 16131 16143 16145
mp 16132 16133 16146
+ 15699 6
= 16148 1
s 19
s 16080
= 16151 1
s 20
s 16078
= 16154 1
+ 17 9
+ 112 14599
= 16157 113
refl 16156
law 16159
subst 16158 9 14582 14607 16160
= 1 16157
addS 17 8
law 16163
subst 16162 16156 16153 16164 16160
subst 16155 16156 16126 16161 16165
= 16151 193
refl 16150
law 16168
subst 16167 19 20 1853 16169
subst 16152 16153 16126 16166 16170
addS 18 1
law 16172
subst 16149 16150 16126 16171 16173
intro 16174
gen 16175
mp 16129 16147 16176
gen 16177
gen 16178
mp 24 16124 16179
intro 16180
= 14582 11720
imp 14 16182
all 16183
= 11778 2
ind 14
+ 0 5
= 1 16187
refl 2
law 16189
subst 16188 2 1 15606 16190
subst 15584 1 2 16191 11782
mp 16185 16186 16192
s 13
= 1 11723
spec 11 1 1853
spec 10 5 16196
subst 16195 11720 16194 16197 11794
= 14599 193
refl 9
law 16200
subst 16199 8 13 1853 16201
subst 14600 16194 11720 16198 16202
subst 14845 9 11720 16203 14604
intro 16204
gen 16205
mp 16184 16193 16206
gen 16207
mp 16 16181 16208
intro 16209
+ 6 193
s 14582
= 16211 16212
imp 10 16213
all 16214
+ 193 0
= 16216 11779
ind 10
+ 6 0
= 16219 1
subst 14786 1 11778 16140 14808
add0 193
law 16222
subst 16220 193 11779 16221 16223
mp 16217 16218 16224
+ 168 6
= 16226 1
s 7
s 11726
= 16229 1
s 9
s 14599
= 16232 193
refl 16231
law 16234
subst 16233 9 14582 14607 16235
= 16229 193
refl 16228
law 16238
subst 16237 7 9 1853 16239
subst 16230 16231 16212 16236 16240
addS 6 1
law 16242
subst 16227 16228 16212 16241 16243
intro 16244
gen 16245
mp 16215 16225 16246
gen 16247
mp 12 16210 16248
intro 16249
+ 0 193
= 16251 193
imp 3 16252
all 16253
+ 0 0
= 16255 0
ind 3
add0 0
law 16258
mp 16256 16257 16259
+ 0 6
= 16261 1
s 2
s 16187
= 16264 193
refl 16263
law 16266
subst 16265 2 1 1853 16267
addS 0 1
law 16269
subst 16262 16263 193 16268 16270
intro 16271
gen 16272
mp 16254 16260 16273
mp 4 16250 16274"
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
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = (Nat.succ 0))))) :=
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
