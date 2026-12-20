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
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n6
+ 10 1
s 11
+ 12 2
v n5
= 13 14
imp 15 6
all 16
imp 17 6
v n3
= 19 0
imp 18 20
+ 14 2
= 22 11
imp 23 6
all 24
imp 25 6
v n8
+ 27 19
v n9
+ 29 1
= 28 30
s 1
+ 32 2
* 1 4
s 34
= 33 35
imp 36 6
all 37
imp 38 6
v n2
* 2 35
+ 41 1
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
s 40
+ 50 2
v n14
+ 52 1
= 51 53
imp 54 6
all 55
imp 56 6
s 4
+ 58 2
* 50 19
s 60
= 59 61
imp 62 6
all 63
imp 64 6
v n4
* 2 61
+ 67 4
= 66 68
imp 69 6
all 70
imp 71 6
imp 72 6
imp 65 73
imp 74 6
* 50 4
s 76
+ 77 2
s 50
* 79 19
s 80
= 78 81
imp 82 6
all 83
imp 84 6
* 2 81
+ 86 76
= 66 87
imp 88 6
all 89
imp 90 6
imp 91 6
imp 85 92
imp 93 6
imp 75 94
imp 57 95
all 96
all 97
s 14
+ 99 2
v n12
+ 101 1
s 102
* 103 4
s 104
= 100 105
imp 106 6
all 107
imp 108 6
* 2 105
+ 110 14
= 40 111
imp 112 6
all 113
imp 114 6
imp 115 6
imp 109 116
imp 117 6
imp 118 6
imp 98 119
imp 120 6
imp 121 6
imp 49 122
imp 123 6
imp 124 6
all 125
imp 126 6
imp 127 6
all 128
imp 129 6
v n13
= 51 131
imp 132 6
all 133
imp 134 6
imp 135 95
all 136
all 137
s 66
+ 139 2
v n11
s 141
* 142 4
s 143
= 140 144
imp 145 6
all 146
imp 147 6
* 2 144
+ 149 66
= 40 150
imp 151 6
all 152
imp 153 6
imp 154 6
imp 148 155
imp 156 6
imp 157 6
imp 138 158
imp 159 6
imp 160 6
imp 49 161
imp 162 6
imp 163 6
all 164
imp 165 6
imp 166 6
all 167
imp 168 6
= 51 27
imp 170 6
all 171
imp 172 6
imp 173 95
all 174
all 175
s 19
+ 177 2
s 10
* 179 4
s 180
= 178 181
imp 182 6
all 183
imp 184 6
* 2 181
+ 186 19
= 40 187
imp 188 6
all 189
imp 190 6
imp 191 6
imp 185 192
imp 193 6
imp 194 6
imp 176 195
imp 196 6
imp 197 6
imp 49 198
imp 199 6
imp 200 6
all 201
imp 202 6
imp 203 6
all 204
imp 205 6
* 4 2
v n7
* 207 208
= 209 40
imp 210 6
imp 206 211
imp 212 6
imp 213 6
imp 169 214
imp 215 6
imp 216 6
imp 130 217
imp 218 6
imp 219 6
imp 31 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
imp 231 6
all 232
imp 233 6
imp 26 234
imp 235 6
imp 21 236
imp 237 6
= 3 14
imp 239 6
all 240
imp 241 6
+ 1 40
= 243 66
imp 242 244
= 22 1
imp 246 6
all 247
imp 248 6
= 40 0
imp 249 250
imp 251 6
imp 245 252
imp 253 6
+ 179 2
= 255 19
imp 256 6
all 257
imp 258 6
= 4 0
imp 259 260
+ 19 2
= 262 10
imp 263 6
all 264
imp 265 6
+ 10 19
= 267 29
= 51 52
imp 269 6
all 270
imp 271 6
imp 272 95
all 273
all 274
s 101
* 276 4
s 277
= 100 278
imp 279 6
all 280
imp 281 6
* 2 278
+ 283 14
= 40 284
imp 285 6
all 286
imp 287 6
imp 288 6
imp 282 289
imp 290 6
imp 291 6
imp 275 292
imp 293 6
imp 294 6
imp 49 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 300 6
all 301
imp 302 6
= 51 141
imp 304 6
all 305
imp 306 6
imp 307 95
all 308
all 309
s 29
* 311 4
s 312
= 140 313
imp 314 6
all 315
imp 316 6
* 2 313
+ 318 66
= 40 319
imp 320 6
all 321
imp 322 6
imp 323 6
imp 317 324
imp 325 6
imp 326 6
imp 310 327
imp 328 6
imp 329 6
imp 49 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 335 6
all 336
imp 337 6
* 207 14
= 339 40
imp 340 6
imp 206 341
imp 342 6
imp 343 6
imp 338 344
imp 345 6
imp 346 6
imp 303 347
imp 348 6
imp 349 6
imp 268 350
imp 351 6
imp 352 6
all 353
imp 354 6
imp 355 6
all 356
imp 357 6
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 266 364
imp 365 6
imp 261 366
imp 367 6
= 255 14
imp 369 6
all 370
imp 371 6
= 2 0
imp 372 373
= 22 10
imp 375 6
all 376
imp 377 6
= 28 29
* 207 66
= 380 40
imp 381 6
imp 206 382
imp 383 6
imp 384 6
imp 169 385
imp 386 6
imp 387 6
imp 303 388
imp 389 6
imp 390 6
imp 379 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 6
all 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
imp 378 405
imp 406 6
imp 374 407
imp 408 6
+ 4 2
= 19 410
imp 409 411
imp 368 412
imp 254 413
imp 238 414
all 415
all 416
all 417
all 418
imp 9 419
all 420
all 421"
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
+ 380 17
= 1446 127
= 1046 127
imp 1448 89
all 1449
imp 1450 89
imp 1451 1306
= 128 446
imp 1453 89
all 1454
imp 1455 89
+ 597 112
= 1457 765
= 169 1047
imp 1459 89
all 1460
imp 1461 89
imp 1462 297
all 1463
all 1464
s 1179
* 1466 5
s 1467
= 1046 1468
imp 1469 89
all 1470
imp 1471 89
* 1 1468
+ 1473 446
= 17 1474
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
imp 1472 1479
imp 1480 89
imp 1481 89
imp 1465 1482
imp 1483 89
imp 1484 89
imp 258 1485
imp 1486 89
imp 1487 89
all 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
= 637 1323
imp 1494 89
all 1495
imp 1496 89
+ 1328 127
= 17 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
imp 1497 1503
imp 1504 89
imp 1505 89
imp 1320 1506
imp 1507 89
imp 1508 89
imp 258 1509
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 1378
imp 1518 89
imp 1519 89
imp 1493 1520
imp 1521 89
imp 1522 89
imp 1458 1523
imp 1524 89
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1456 1537
imp 1538 89
imp 1452 1539
imp 1540 89
= 1046 636
imp 1542 89
all 1543
imp 1544 89
imp 1545 191
= 637 446
imp 1547 89
all 1548
imp 1549 89
+ 1022 112
= 1551 765
= 169 1085
imp 1553 89
all 1554
imp 1555 89
imp 1556 297
all 1557
all 1558
s 1321
* 1560 5
s 1561
= 637 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 127
= 17 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 89
imp 1559 1576
imp 1577 89
imp 1578 89
imp 258 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 89
all 1585
imp 1586 89
imp 1587 1272
imp 1588 89
imp 1589 89
imp 1493 1590
imp 1591 89
imp 1592 89
imp 1552 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1550 1607
imp 1608 89
imp 1546 1609
imp 1610 89
s 638
+ 1612 1
= 1613 636
imp 1614 89
all 1615
imp 1616 89
imp 1617 216
= 1551 1222
= 169 1048
imp 1620 89
all 1621
imp 1622 89
imp 1623 297
all 1624
all 1625
s 1466
* 1627 5
s 1628
= 1046 1629
imp 1630 89
all 1631
imp 1632 89
* 1 1629
+ 1634 446
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1633 1640
imp 1641 89
imp 1642 89
imp 1626 1643
imp 1644 89
imp 1645 89
imp 258 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
+ 446 127
* 59 1655
= 1656 17
imp 1657 89
imp 1146 1658
imp 1659 89
imp 1660 89
imp 1587 1661
imp 1662 89
imp 1663 89
imp 1654 1664
imp 1665 89
imp 1666 89
imp 1619 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 642 1681
imp 1682 89
imp 1618 1683
imp 1684 89
imp 1611 1685
imp 1541 1686
imp 1447 1687
all 1688
all 1689
all 1690
all 1691
all 1692
= 51 0
imp 180 1694
+ 127 112
= 1696 127
= 169 798
imp 1698 89
all 1699
imp 1700 89
imp 1701 297
all 1702
all 1703
* 1022 5
s 1705
= 1046 1706
imp 1707 89
all 1708
imp 1709 89
* 1 1706
+ 1711 446
= 17 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1710 1717
imp 1718 89
imp 1719 89
imp 1704 1720
imp 1721 89
imp 1722 89
imp 258 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
= 637 1706
imp 1732 89
all 1733
imp 1734 89
+ 1711 127
= 17 1736
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
imp 1735 1741
imp 1742 89
imp 1743 89
imp 1704 1744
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
* 59 51
= 1756 17
imp 1757 89
imp 1146 1758
imp 1759 89
imp 1760 89
imp 1755 1761
imp 1762 89
imp 1763 89
imp 1731 1764
imp 1765 89
imp 1766 89
imp 1697 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 92 1781
imp 1782 89
imp 1695 1783
imp 1784 89
all 1785
= 0 0
imp 186 1787
= 1696 446
= 1046 1224
imp 1790 89
all 1791
imp 1792 89
+ 1229 446
= 17 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
imp 1793 1799
imp 1800 89
imp 1801 89
imp 1221 1802
imp 1803 89
imp 1804 89
imp 258 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
* 59 0
= 1814 17
imp 1815 89
imp 1146 1816
imp 1817 89
imp 1818 89
imp 1755 1819
imp 1820 89
imp 1821 89
imp 1813 1822
imp 1823 89
imp 1824 89
imp 1789 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
all 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 204 1839
imp 1840 89
imp 1788 1841
imp 1842 89
imp 186 1843
all 1844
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
= 169 1466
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
= 1046 1562
imp 1928 89
all 1929
imp 1930 89
+ 1567 446
= 17 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1931 1937
imp 1938 89
imp 1939 89
imp 1559 1940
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
imp 1892 1661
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
= 17 0
imp 1617 1982
* 59 590
= 1984 17
imp 1985 89
imp 1146 1986
imp 1987 89
imp 1988 89
imp 1587 1989
imp 1990 89
imp 1991 89
imp 1654 1992
imp 1993 89
imp 1994 89
imp 1619 1995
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
imp 642 2009
imp 2010 89
imp 1983 2011
imp 2012 89
= 17 8
imp 1611 2014
imp 1541 2015
imp 2013 2016
all 2017
all 2018
all 2019
all 2020
all 2021
+ 848 1
= 2023 380
imp 2024 89
all 2025
imp 2026 89
imp 2027 191
= 740 590
imp 2029 89
all 2030
imp 2031 89
= 1856 798
= 1046 1087
imp 2034 89
all 2035
imp 2036 89
+ 1092 446
= 17 2038
imp 2039 89
all 2040
imp 2041 89
imp 2042 89
imp 2037 2043
imp 2044 89
imp 2045 89
imp 1083 2046
imp 2047 89
imp 2048 89
imp 258 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2057 1895
imp 2058 89
imp 2059 89
imp 2033 2060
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
imp 2032 2074
imp 2075 89
imp 2028 2076
imp 2077 89
= 2023 112
imp 2079 89
all 2080
imp 2081 89
imp 2082 1306
= 113 590
imp 2084 89
all 2085
imp 2086 89
= 1312 798
imp 2057 1381
imp 2089 89
imp 2090 89
imp 2088 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2087 2105
imp 2106 89
imp 2083 2107
imp 2108 89
s 848
+ 2110 1
= 2111 380
imp 2112 89
all 2113
imp 2114 89
= 112 0
imp 2115 2116
= 740 848
imp 2118 89
all 2119
imp 2120 89
= 1856 1187
s 1076
= 169 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 297
all 2128
all 2129
s 1085
* 2131 5
s 2132
= 1046 2133
imp 2134 89
all 2135
imp 2136 89
* 1 2133
+ 2138 446
= 17 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
imp 2137 2144
imp 2145 89
imp 2146 89
imp 2130 2147
imp 2148 89
imp 2149 89
imp 258 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
* 59 597
= 2159 17
imp 2160 89
imp 1146 2161
imp 2162 89
imp 2163 89
imp 1892 2164
imp 2165 89
imp 2166 89
imp 2158 2167
imp 2168 89
imp 2169 89
imp 2122 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2121 2184
imp 2185 89
imp 2117 2186
imp 2187 89
s 1022
+ 2189 1
= 2190 636
imp 2191 89
all 2192
imp 2193 89
imp 2194 1028
= 637 1022
imp 2196 89
all 2197
imp 2198 89
= 1551 1321
s 1038
= 169 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 297
all 2206
all 2207
s 1048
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
imp 1587 1152
imp 2237 89
imp 2238 89
imp 2236 2239
imp 2240 89
imp 2241 89
imp 2200 2242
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
imp 2253 89
all 2254
imp 2255 89
imp 2199 2256
imp 2257 89
imp 2195 2258
imp 2259 89
= 1023 127
imp 2261 89
all 2262
imp 2263 89
imp 2264 1982
= 128 597
imp 2266 89
all 2267
imp 2268 89
= 1457 1036
imp 1517 1989
imp 2271 89
imp 2272 89
imp 1075 2273
imp 2274 89
imp 2275 89
imp 2270 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
all 2288
imp 2289 89
imp 2269 2290
imp 2291 89
imp 2265 2292
imp 2293 89
= 1023 636
imp 2295 89
all 2296
imp 2297 89
imp 2298 191
= 637 597
imp 2300 89
all 2301
imp 2302 89
= 1551 1036
imp 1075 1590
imp 2305 89
imp 2306 89
imp 2304 2307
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
imp 2303 2321
imp 2322 89
imp 2299 2323
imp 2324 89
= 127 25
imp 2325 2326
imp 2294 2327
imp 2260 2328
s 1222
+ 2330 1
= 2331 638
imp 2332 89
all 2333
imp 2334 89
= 446 0
imp 2335 2336
= 1046 1222
imp 2338 89
all 2339
imp 2340 89
+ 1222 112
= 2342 1466
v n16
s 2344
= 169 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 297
all 2350
all 2351
s 2123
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
imp 2352 2369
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
= 637 1629
imp 2381 89
all 2382
imp 2383 89
+ 1634 127
= 17 2385
imp 2386 89
all 2387
imp 2388 89
imp 2389 89
imp 2384 2390
imp 2391 89
imp 2392 89
imp 1626 2393
imp 2394 89
imp 2395 89
imp 258 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
* 59 798
= 2405 17
imp 2406 89
imp 1146 2407
imp 2408 89
imp 2409 89
imp 2404 2410
imp 2411 89
imp 2412 89
imp 2380 2413
imp 2414 89
imp 2415 89
imp 2343 2416
imp 2417 89
imp 2418 89
all 2419
imp 2420 89
imp 2421 89
all 2422
imp 2423 89
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
all 2428
imp 2429 89
imp 2341 2430
imp 2431 89
imp 2337 2432
imp 2433 89
+ 1222 1
= 2435 446
imp 2436 89
all 2437
imp 2438 89
imp 2439 1306
+ 446 1
= 2441 765
imp 2442 89
all 2443
imp 2444 89
+ 765 112
= 2446 1179
= 169 2344
imp 2448 89
all 2449
imp 2450 89
imp 2451 297
all 2452
all 2453
* 2123 5
s 2455
= 1046 2456
imp 2457 89
all 2458
imp 2459 89
* 1 2456
+ 2461 446
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2460 2467
imp 2468 89
imp 2469 89
imp 2454 2470
imp 2471 89
imp 2472 89
imp 258 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
= 637 1468
imp 2482 89
all 2483
imp 2484 89
+ 1473 127
= 17 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2485 2491
imp 2492 89
imp 2493 89
imp 1465 2494
imp 2495 89
imp 2496 89
imp 258 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 1378
imp 2506 89
imp 2507 89
imp 2481 2508
imp 2509 89
imp 2510 89
imp 2447 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
all 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2445 2525
imp 2526 89
imp 2440 2527
imp 2528 89
= 2435 638
imp 2530 89
all 2531
imp 2532 89
imp 2533 191
= 1046 765
imp 2535 89
all 2536
imp 2537 89
= 2342 1179
imp 2404 1272
imp 2540 89
imp 2541 89
imp 2481 2542
imp 2543 89
imp 2544 89
imp 2539 2545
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
imp 2556 89
all 2557
imp 2558 89
imp 2538 2559
imp 2560 89
imp 2534 2561
imp 2562 89
= 446 8
imp 2563 2564
imp 2529 2565
imp 2434 2566
all 2567
+ 1865 1
= 2569 848
imp 2570 89
all 2571
imp 2572 89
imp 2573 1982
= 2023 1187
imp 2575 89
all 2576
imp 2577 89
+ 1187 112
= 2579 1085
v n17
s 2581
= 169 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 297
all 2587
all 2588
s 2201
* 2590 5
s 2591
= 1046 2592
imp 2593 89
all 2594
imp 2595 89
* 1 2592
+ 2597 446
= 17 2598
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
imp 2596 2603
imp 2604 89
imp 2605 89
imp 2589 2606
imp 2607 89
imp 2608 89
imp 258 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
= 637 2133
imp 2618 89
all 2619
imp 2620 89
+ 2138 127
= 17 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2130 2630
imp 2631 89
imp 2632 89
imp 258 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 1989
imp 2642 89
imp 2643 89
imp 2617 2644
imp 2645 89
imp 2646 89
imp 2580 2647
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
imp 2658 89
all 2659
imp 2660 89
imp 2578 2661
imp 2662 89
imp 2574 2663
imp 2664 89
+ 1187 1
= 2666 590
imp 2667 89
all 2668
imp 2669 89
imp 2670 1306
= 1030 798
imp 2672 89
all 2673
imp 2674 89
= 1035 1084
= 169 2581
imp 2677 89
all 2678
imp 2679 89
imp 2680 297
all 2681
all 2682
* 2201 5
s 2684
= 1046 2685
imp 2686 89
all 2687
imp 2688 89
* 1 2685
+ 2690 446
= 17 2691
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
imp 2689 2696
imp 2697 89
imp 2698 89
imp 2683 2699
imp 2700 89
imp 2701 89
imp 258 2702
imp 2703 89
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
all 2708
imp 2709 89
imp 1112 1378
imp 2711 89
imp 2712 89
imp 2710 2713
imp 2714 89
imp 2715 89
imp 2676 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2675 2730
imp 2731 89
imp 2671 2732
imp 2733 89
= 2666 848
imp 2735 89
all 2736
imp 2737 89
imp 2738 191
= 2023 798
imp 2740 89
all 2741
imp 2742 89
= 2579 1084
imp 2641 1272
imp 2745 89
imp 2746 89
imp 2710 2747
imp 2748 89
imp 2749 89
imp 2744 2750
imp 2751 89
imp 2752 89
all 2753
imp 2754 89
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2743 2764
imp 2765 89
imp 2739 2766
imp 2767 89
imp 2768 2014
imp 2734 2769
imp 2665 2770
all 2771
all 2772
+ 1560 1
= 2774 636
imp 2775 89
all 2776
imp 2777 89
imp 2778 1982
= 637 1321
imp 2780 89
all 2781
imp 2782 89
= 1551 1048
v n18
s 2785
= 169 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 297
all 2791
all 2792
s 2345
* 2794 5
s 2795
= 1046 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 446
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2793 2810
imp 2811 89
imp 2812 89
imp 258 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 1992
imp 2822 89
imp 2823 89
imp 2784 2824
imp 2825 89
imp 2826 89
all 2827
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
imp 2783 2838
imp 2839 89
imp 2779 2840
imp 2841 89
+ 1321 1
= 2843 127
imp 2844 89
all 2845
imp 2846 89
imp 2847 1306
= 128 1036
imp 2849 89
all 2850
imp 2851 89
= 1457 1047
= 169 2785
imp 2854 89
all 2855
imp 2856 89
imp 2857 297
all 2858
all 2859
* 2345 5
s 2861
= 1046 2862
imp 2863 89
all 2864
imp 2865 89
* 1 2862
+ 2867 446
= 17 2868
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
imp 2866 2873
imp 2874 89
imp 2875 89
imp 2860 2876
imp 2877 89
imp 2878 89
imp 258 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 1520
imp 2888 89
imp 2889 89
imp 2853 2890
imp 2891 89
imp 2892 89
all 2893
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
imp 2852 2904
imp 2905 89
imp 2848 2906
imp 2907 89
= 2843 636
imp 2909 89
all 2910
imp 2911 89
imp 2912 191
= 637 1036
imp 2914 89
all 2915
imp 2916 89
= 1551 1047
imp 2887 1590
imp 2919 89
imp 2920 89
imp 2918 2921
imp 2922 89
imp 2923 89
all 2924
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
imp 2917 2935
imp 2936 89
imp 2913 2937
imp 2938 89
imp 2939 2014
imp 2908 2940
imp 2842 2941
all 2942
all 2943
all 2944
hyp
spec 2021 446 2946
spec 2945 17 2947
spec 2773 112 2948
spec 2568 5 2949
spec 2329 1 2950
= 7 636
imp 2952 89
all 2953
imp 2954 89
imp 2955 1028
= 637 5
imp 2957 89
all 2958
imp 2959 89
= 1551 127
imp 1731 2239
imp 2962 89
imp 2963 89
imp 2961 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2960 2978
imp 2979 89
imp 2956 2980
imp 2981 89
+ 446 51
+ 590 51
= 2984 1
+ 51 446
= 1 848
= 848 1
+ 1 590
= 1030 2989
spec 15 446 2946
spec 2990 51 2991
= 1 2984
+ 446 0
s 2994
+ 590 0
s 2996
= 2997 193
add0 446
law 2999
refl 2995
law 3001
subst 2998 2994 446 3000 3002
addS 446 0
law 3004
subst 2985 2995 638 3003 3005
refl 2983
law 3007
subst 2993 2983 638 3006 3008
subst 2988 2983 2986 2992 3009
refl 638
law 3011
subst 2987 638 2986 3010 3012
subst 2985 2986 638 3013 2992
+ 597 51
s 3015
+ 3016 1
= 3017 5
imp 3018 89
all 3019
imp 3020 89
imp 3021 1028
= 8 3015
imp 3023 89
all 3024
imp 3025 89
+ 1036 51
= 1696 3027
+ 1038 51
= 169 3029
imp 3030 89
all 3031
imp 3032 89
imp 3033 297
all 3034
all 3035
+ 1047 51
s 3037
* 3038 5
s 3039
= 1046 3040
imp 3041 89
all 3042
imp 3043 89
* 1 3040
+ 3045 446
= 17 3046
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
imp 3044 3051
imp 3052 89
imp 3053 89
imp 3036 3054
imp 3055 89
imp 3056 89
imp 258 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 1755 1152
imp 3066 89
imp 3067 89
imp 3065 3068
imp 3069 89
imp 3070 89
imp 3028 3071
imp 3072 89
imp 3073 89
all 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3026 3085
imp 3086 89
imp 3022 3087
imp 3088 89
= 1 380
= 380 1
+ 51 17
= 313 446
imp 3093 89
all 3094
imp 3095 89
= 3092 127
imp 3096 3097
= 2441 51
imp 3099 89
all 3100
imp 3101 89
imp 3102 1982
imp 3103 89
imp 3098 3104
mp 3098 2946 2946
intro 3106
intro 3107
mp 3105 2946 3108
intro 3109
dne 3110
mp 3096 3111 2946
+ 17 51
+ 1 112
= 113 3114
spec 15 17 2946
spec 3115 51 3116
+ 112 51
= 1 3118
= 3118 1
+ 17 0
s 3121
+ 112 0
s 3123
= 3124 193
add0 17
law 3126
refl 3122
law 3128
subst 3125 3121 17 3127 3129
addS 17 0
law 3131
subst 3120 3122 168 3130 3132
refl 3113
law 3134
subst 3119 3113 168 3133 3135
subst 3091 3113 3092 3117 3136
subst 3091 3092 127 3112 3137
refl 168
law 3139
subst 3090 168 127 3138 3140
subst 3089 127 168 3141 2946
subst 2982 2983 638 3014 3142
mp 2188 2951 3143
mp 2109 3144 2946
= 1023 5
imp 3146 89
all 3147
imp 3148 89
imp 3149 1306
= 8 597
imp 3151 89
all 3152
imp 3153 89
= 1696 1036
imp 1755 1378
imp 3156 89
imp 3157 89
imp 1075 3158
imp 3159 89
imp 3160 89
imp 3155 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3154 3175
imp 3176 89
imp 3150 3177
imp 3178 89
subst 3179 127 168 3141 2946
mp 2078 3145 3180
intro 3181
intro 3182
intro 3183
intro 3184
gen 3185
gen 3186
gen 3187
gen 3188
intro 3189
gen 3190
gen 3191
intro 3192
= 2111 638
imp 3194 89
all 3195
imp 3196 89
imp 3197 2116
= 1046 848
imp 3199 89
all 3200
imp 3201 89
= 2342 1187
imp 2404 2164
imp 3204 89
imp 3205 89
imp 2158 3206
imp 3207 89
imp 3208 89
imp 3203 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
all 3218
imp 3219 89
imp 3220 89
all 3221
imp 3222 89
imp 3202 3223
imp 3224 89
imp 3198 3225
imp 3226 89
imp 3197 191
imp 2158 2542
imp 3229 89
imp 3230 89
imp 3203 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
all 3240
imp 3241 89
imp 3242 89
all 3243
imp 3244 89
imp 3202 3245
imp 3246 89
imp 3228 3247
imp 3248 89
= 112 1
imp 3249 3250
imp 3227 3251
= 2190 848
imp 3253 89
all 3254
imp 3255 89
imp 3256 1306
= 2023 1022
imp 3258 89
all 3259
imp 3260 89
= 2579 1321
imp 2641 1378
imp 3263 89
imp 3264 89
imp 2236 3265
imp 3266 89
imp 3267 89
imp 3262 3268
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
imp 3261 3282
imp 3283 89
imp 3257 3284
imp 3285 89
imp 3256 191
imp 2236 2747
imp 3288 89
imp 3289 89
imp 3262 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3261 3304
imp 3305 89
imp 3287 3306
imp 3307 89
imp 3308 104
imp 3286 3309
all 3310
= 2331 112
imp 3312 89
all 3313
imp 3314 89
imp 3315 1306
= 113 1222
imp 3317 89
all 3318
imp 3319 89
= 1312 1466
imp 2380 1381
imp 3322 89
imp 3323 89
imp 3321 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3320 3338
imp 3339 89
imp 3316 3340
imp 3341 89
imp 3315 191
imp 2380 1406
imp 3344 89
imp 3345 89
imp 3321 3346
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
imp 3320 3360
imp 3361 89
imp 3343 3362
imp 3363 89
imp 3364 104
imp 3342 3365
all 3366
all 3367
spec 1432 636 2946
spec 3368 380 3369
spec 3311 17 3370
spec 3252 8 3371
mp 2013 3372 2946
= 2023 446
imp 3374 89
all 3375
imp 3376 89
imp 3377 1982
= 2441 590
imp 3379 89
all 3380
imp 3381 89
= 2446 798
imp 2505 1989
imp 3384 89
imp 3385 89
imp 2057 3386
imp 3387 89
imp 3388 89
imp 3383 3389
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
imp 3400 89
all 3401
imp 3402 89
imp 3382 3403
imp 3404 89
imp 3378 3405
imp 3406 89
= 2023 638
imp 3408 89
all 3409
imp 3410 89
imp 3411 191
= 1046 590
imp 3413 89
all 3414
imp 3415 89
= 2342 798
imp 2057 2542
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
= 25 0
imp 3197 3439
+ 590 127
* 59 3441
= 3442 17
imp 3443 89
imp 1146 3444
imp 3445 89
imp 3446 89
imp 2404 3447
imp 3448 89
imp 3449 89
imp 2158 3450
imp 3451 89
imp 3452 89
imp 3203 3453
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
imp 3202 3467
imp 3468 89
imp 3440 3469
imp 3470 89
imp 3438 3471
imp 3407 3472
imp 1027 1306
imp 1075 2713
imp 3475 89
imp 3476 89
imp 1037 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 1034 3491
imp 3492 89
imp 3474 3493
imp 3494 89
= 1023 848
imp 3496 89
all 3497
imp 3498 89
imp 3499 191
= 2023 597
imp 3501 89
all 3502
imp 3503 89
= 2579 1036
imp 1075 2747
imp 3506 89
imp 3507 89
imp 3505 3508
imp 3509 89
imp 3510 89
all 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
all 3520
imp 3521 89
imp 3504 3522
imp 3523 89
imp 3500 3524
imp 3525 89
imp 3256 216
imp 2641 1661
imp 3528 89
imp 3529 89
imp 2236 3530
imp 3531 89
imp 3532 89
imp 3262 3533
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
imp 3544 89
all 3545
imp 3546 89
imp 3261 3547
imp 3548 89
imp 3527 3549
imp 3550 89
imp 3526 3551
imp 3495 3552
all 3553
= 2435 112
imp 3555 89
all 3556
imp 3557 89
imp 3558 1306
= 113 765
imp 3560 89
all 3561
imp 3562 89
= 1312 1179
imp 2481 1381
imp 3565 89
imp 3566 89
imp 3564 3567
imp 3568 89
imp 3569 89
all 3570
imp 3571 89
imp 3572 89
all 3573
imp 3574 89
imp 3575 89
all 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3563 3581
imp 3582 89
imp 3559 3583
imp 3584 89
= 2435 380
imp 3586 89
all 3587
imp 3588 89
imp 3589 191
= 740 765
imp 3591 89
all 3592
imp 3593 89
= 1856 1179
imp 2481 1895
imp 3596 89
imp 3597 89
imp 3595 3598
imp 3599 89
imp 3600 89
all 3601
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
imp 3594 3612
imp 3613 89
imp 3590 3614
imp 3615 89
= 2331 380
imp 3617 89
all 3618
imp 3619 89
imp 3620 216
= 740 1222
imp 3622 89
all 3623
imp 3624 89
= 1856 1466
imp 2380 1954
imp 3627 89
imp 3628 89
imp 3626 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 3625 3643
imp 3644 89
imp 3621 3645
imp 3646 89
imp 3616 3647
imp 3585 3648
all 3649
all 3650
spec 1980 127 2946
spec 3651 112 3652
spec 3554 5 3653
spec 3473 1 3654
mp 1541 3655 2946
mp 1611 3656 2946
mp 1685 3373 3657
intro 3658
intro 3659
intro 3660
gen 3661
gen 3662
gen 3663
gen 3664
gen 3665
mp 2022 3193 3666
intro 3667
imp 1305 89
= 112 17
imp 3670 89
= 17 112
imp 3672 89
imp 3250 89
imp 3674 2960
imp 710 3675
spec 210 17 2946
spec 3676 112 3677
= 1046 5
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
= 8 446
imp 3684 89
all 3685
imp 3686 89
imp 3683 3687
spec 240 112 2946
spec 3688 17 3689
mp 3669 3690 2946
mp 1311 3678 3691
= 1 112
refl 17
law 3694
subst 3693 17 112 2946 3695
mp 3670 2946 3696
intro 3697
mp 3673 3692 3698
= 18 0
imp 1617 3700
+ 590 446
* 59 3702
= 3703 17
imp 3704 89
imp 1146 3705
imp 3706 89
imp 3707 89
imp 1587 3708
imp 3709 89
imp 3710 89
imp 1654 3711
imp 3712 89
imp 3713 89
imp 1619 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
imp 642 3728
imp 3729 89
imp 3701 3730
imp 3731 89
imp 1545 1306
imp 1587 1378
imp 3734 89
imp 3735 89
imp 1493 3736
imp 3737 89
imp 3738 89
imp 1552 3739
imp 3740 89
imp 3741 89
all 3742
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
imp 1550 3753
imp 3754 89
imp 3733 3755
imp 3756 89
imp 1451 1982
imp 1493 2273
imp 3759 89
imp 3760 89
imp 1458 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 1456 3775
imp 3776 89
imp 3758 3777
imp 3778 89
+ 636 5
= 3780 446
imp 3377 2116
imp 2505 2164
imp 3783 89
imp 3784 89
imp 2057 3785
imp 3786 89
imp 3787 89
imp 3383 3788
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
imp 3799 89
all 3800
imp 3801 89
imp 3382 3802
imp 3803 89
imp 3782 3804
imp 3805 89
= 113 0
imp 3197 3807
+ 597 127
* 59 3809
= 3810 17
imp 3811 89
imp 1146 3812
imp 3813 89
imp 3814 89
imp 2404 3815
imp 3816 89
imp 3817 89
imp 2158 3818
imp 3819 89
imp 3820 89
imp 3203 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
imp 3826 89
all 3827
imp 3828 89
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
all 3833
imp 3834 89
imp 3202 3835
imp 3836 89
imp 3808 3837
imp 3838 89
imp 3438 3839
imp 3806 3840
imp 3781 3841
+ 638 17
= 3843 590
imp 3844 3553
all 3845
+ 848 17
= 3847 597
= 2435 597
imp 3849 89
all 3850
imp 3851 89
imp 3852 1306
+ 597 1
= 3854 765
imp 3855 89
all 3856
imp 3857 89
+ 1036 112
= 3859 1179
= 637 1050
imp 3861 89
all 3862
imp 3863 89
+ 1055 127
= 17 3865
imp 3866 89
all 3867
imp 3868 89
imp 3869 89
imp 3864 3870
imp 3871 89
imp 3872 89
imp 1045 3873
imp 3874 89
imp 3875 89
imp 258 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 89
all 3882
imp 3883 89
imp 3884 1378
imp 3885 89
imp 3886 89
imp 2481 3887
imp 3888 89
imp 3889 89
imp 3860 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3858 3904
imp 3905 89
imp 3853 3906
imp 3907 89
= 2435 1022
imp 3909 89
all 3910
imp 3911 89
imp 3912 191
= 1023 765
imp 3914 89
all 3915
imp 3916 89
+ 1321 112
= 3918 1179
= 637 2211
imp 3920 89
all 3921
imp 3922 89
+ 2216 127
= 17 3924
imp 3925 89
all 3926
imp 3927 89
imp 3928 89
imp 3923 3929
imp 3930 89
imp 3931 89
imp 2208 3932
imp 3933 89
imp 3934 89
imp 258 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 89
all 3941
imp 3942 89
imp 3943 1272
imp 3944 89
imp 3945 89
imp 2481 3946
imp 3947 89
imp 3948 89
imp 3919 3949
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
imp 3960 89
all 3961
imp 3962 89
imp 3917 3963
imp 3964 89
imp 3913 3965
imp 3966 89
= 2331 1022
imp 3968 89
all 3969
imp 3970 89
imp 3971 216
= 1023 1222
imp 3973 89
all 3974
imp 3975 89
= 3918 1466
imp 3943 1661
imp 3978 89
imp 3979 89
imp 2380 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3976 3997
imp 3998 89
imp 3972 3999
imp 4000 89
imp 3967 4001
imp 3908 4002
imp 3848 4003
all 4004
all 4005
= 1446 765
= 2666 127
imp 4008 89
all 4009
imp 4010 89
imp 4011 1306
= 128 798
imp 4013 89
all 4014
imp 4015 89
= 1457 1084
imp 2710 1520
imp 4018 89
imp 4019 89
imp 4017 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
imp 4031 89
all 4032
imp 4033 89
imp 4016 4034
imp 4035 89
imp 4012 4036
imp 4037 89
= 2666 636
imp 4039 89
all 4040
imp 4041 89
imp 4042 191
= 637 798
imp 4044 89
all 4045
imp 4046 89
= 1551 1084
imp 2710 1590
imp 4049 89
imp 4050 89
imp 4048 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4047 4065
imp 4066 89
imp 4043 4067
imp 4068 89
= 2569 636
imp 4070 89
all 4071
imp 4072 89
imp 4073 216
= 637 1187
imp 4075 89
all 4076
imp 4077 89
= 1551 1085
imp 2617 1664
imp 4080 89
imp 4081 89
imp 4079 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4078 4096
imp 4097 89
imp 4074 4098
imp 4099 89
imp 4069 4100
imp 4038 4101
imp 4007 4102
all 4103
all 4104
all 4105
spec 1692 127 2946
spec 4106 112 4107
spec 4006 1 4108
spec 3846 17 4109
spec 3842 5 4110
mp 1852 4111 2946
mp 3779 4112 2946
mp 3757 4113 2946
mp 3732 2946 4114
intro 4115
gen 4116
mp 1854 3699 4117
intro 4118
dne 4119
mp 1975 2946 4120
intro 4121
imp 1617 191
imp 1654 1590
imp 4124 89
imp 4125 89
imp 1619 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 642 4140
imp 4141 89
imp 4123 4142
imp 4143 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 4148 89
all 4149
imp 4150 89
imp 4151 1694
= 113 112
imp 4153 89
all 4154
imp 4155 89
= 1312 590
imp 1372 1761
imp 4158 89
imp 4159 89
imp 1214 4160
imp 4161 89
imp 4162 89
imp 4157 4163
imp 4164 89
imp 4165 89
all 4166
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
imp 4156 4177
imp 4178 89
imp 4152 4179
imp 4180 89
imp 4151 1306
imp 1214 1381
imp 4183 89
imp 4184 89
imp 4157 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
imp 4156 4199
imp 4200 89
imp 4182 4201
imp 4202 89
= 637 127
imp 4204 89
all 4205
imp 4206 89
imp 4207 1982
= 128 127
imp 4209 89
all 4210
imp 4211 89
= 1457 597
imp 1348 2273
imp 4214 89
imp 4215 89
imp 4213 4216
imp 4217 89
imp 4218 89
all 4219
imp 4220 89
imp 4221 89
all 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4212 4230
imp 4231 89
imp 4208 4232
imp 4233 89
imp 4207 191
imp 1517 1272
imp 4236 89
imp 4237 89
imp 1348 4238
imp 4239 89
imp 4240 89
imp 4213 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 4212 4255
imp 4256 89
imp 4235 4257
imp 4258 89
= 17 1
imp 4259 4260
imp 4234 4261
= 1046 446
imp 4263 89
all 4264
imp 4265 89
imp 4266 1306
= 2441 446
imp 4268 89
all 4269
imp 4270 89
= 2446 765
imp 1493 2508
imp 4273 89
imp 4274 89
imp 4272 4275
imp 4276 89
imp 4277 89
all 4278
imp 4279 89
imp 4280 89
all 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4271 4289
imp 4290 89
imp 4267 4291
imp 4292 89
imp 4266 191
imp 2505 1272
imp 4295 89
imp 4296 89
imp 1493 4297
imp 4298 89
imp 4299 89
imp 4272 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4271 4314
imp 4315 89
imp 4294 4316
imp 4317 89
imp 4318 104
imp 4293 4319
all 4320
imp 2082 191
imp 2057 1406
imp 4323 89
imp 4324 89
imp 2088 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 2087 4339
imp 4340 89
imp 4322 4341
imp 4342 89
imp 4343 104
imp 2109 4344
all 4345
all 4346
spec 1432 17 2946
spec 4347 17 4348
spec 4321 5 4349
spec 4262 51 4350
= 7 127
imp 4352 89
all 4353
imp 4354 89
imp 4355 1982
= 1457 127
imp 1731 2273
imp 4358 89
imp 4359 89
imp 4357 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 89
all 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 710 4374
imp 4375 89
imp 4356 4376
imp 4377 89
subst 4378 112 17 2946 2946
mp 4203 4351 4379
spec 1785 17 2946
mp 4181 4380 4381
refl 5
law 4383
subst 4147 5 51 4382 4384
= 313 51
= 1 5
imp 1611 191
imp 1545 4388
= 2023 17
imp 4390 89
all 4391
imp 4392 89
imp 4393 191
= 25 590
imp 4395 89
all 4396
imp 4397 89
= 1177 798
imp 2057 1275
imp 4400 89
imp 4401 89
imp 4399 4402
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
imp 4413 89
all 4414
imp 4415 89
imp 4398 4416
imp 4417 89
imp 4394 4418
imp 4419 89
imp 4420 191
imp 4393 4421
all 4422
spec 1300 112 2946
spec 4423 168 4424
spec 4389 1 4425
= 1 127
refl 112
law 4428
subst 4427 112 17 2946 4429
spec 92 168 2946
subst 2955 17 112 4430 4431
mp 1850 4426 4432
mp 1916 4433 2946
refl 1
law 4435
subst 4387 1 0 4434 4436
add0 51
law 4438
subst 4386 0 1 4437 4439
subst 4146 51 5 4385 4440
refl 8
law 4442
subst 4145 8 51 4441 4443
imp 2955 1694
imp 1587 1761
imp 4446 89
imp 4447 89
imp 1731 4448
imp 4449 89
imp 4450 89
imp 2961 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
all 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 2960 4465
imp 4466 89
imp 4445 4467
imp 4468 89
= 380 193
subst 4470 17 112 4430 3140
spec 1785 168 2946
subst 4469 168 380 4471 4472
subst 4144 51 8 4444 4473
mp 1975 2946 4474
intro 4475
mp 3671 4122 4476
intro 4477
dne 4478
mp 1975 2946 4479
intro 4480
= 13 0
imp 1451 191
imp 1493 4238
imp 4484 89
imp 4485 89
imp 1458 4486
imp 4487 89
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
imp 1456 4500
imp 4501 89
imp 4483 4502
imp 4503 89
imp 4504 191
imp 1451 4505
spec 4423 17 4424
spec 4506 5 4507
mp 1305 4508 2946
mp 1402 4509 2946
subst 4147 5 0 4510 4384
= 2 0
= 113 380
imp 4513 89
all 4514
imp 4515 89
imp 710 3682
imp 1451 4517
= 2023 5
imp 4519 89
all 4520
imp 4521 89
imp 108 4522
imp 4393 4523
all 4524
spec 125 380 2946
spec 4525 17 4526
spec 4518 168 4527
mp 1305 4528 2946
spec 102 17 2946
mp 4516 4529 4530
mp 1850 4426 4531
mp 1916 4532 2946
subst 4387 1 0 4533 4436
add0 0
law 4535
subst 4512 0 1 4534 4536
subst 4482 0 5 4511 4537
subst 4145 8 0 4538 4443
= 1613 5
imp 4540 89
all 4541
imp 4542 89
imp 4543 1787
= 8 638
imp 4545 89
all 4546
imp 4547 89
= 1696 1222
imp 1654 1822
imp 4550 89
imp 4551 89
imp 4549 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
all 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4548 4566
imp 4567 89
imp 4544 4568
imp 4569 89
imp 4543 4570
spec 1845 380 2946
spec 4571 168 4572
= 1613 6
imp 4574 89
all 4575
imp 4576 89
imp 3682 4577
spec 175 380 2946
spec 4578 17 4579
mp 1305 4580 2946
mp 1921 4573 4581
subst 4144 0 8 4539 4582
mp 1975 2946 4583
intro 4584
mp 3669 4481 4585
intro 4586
dne 4587
intro 4588
intro 4589
gen 4590
gen 4591
gen 4592
gen 4593
mp 1981 3668 4594
intro 4595
refl 0
law 4597
intro 4598
mp 1788 2946 4599
= 169 17
imp 4601 89
all 4602
imp 4603 89
spec 181 5 2946
= 740 5
imp 4606 89
all 4607
imp 4608 89
imp 108 4609
imp 1267 4610
= 637 17
imp 4612 89
all 4613
imp 4614 89
imp 108 2960
imp 4615 4616
all 4617
spec 125 6 2946
spec 4618 1 4619
spec 4611 5 4620
mp 186 4621 2946
mp 204 4622 2946
mp 4604 4605 4623
intro 4624
dne 4625
intro 4626
mp 1840 4600 4627
intro 4628
intro 4629
gen 4630
gen 4631
mp 1846 4596 4632
intro 4633
spec 892 1 2946
imp 4604 1694
= 25 17
imp 4637 89
all 4638
imp 4639 89
= 1177 446
imp 1249 1761
imp 4642 89
imp 4643 89
imp 1813 4644
imp 4645 89
imp 4646 89
imp 4641 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4640 4661
imp 4662 89
imp 4636 4663
imp 4664 89
* 52 51
= 4666 1
+ 5 0
= 4668 5
= 3121 17
= 1756 5
imp 4671 4181
imp 917 4672
imp 1016 4673
imp 1016 4674
imp 4670 4675
= 3123 112
= 1046 1121
imp 4678 89
all 4679
imp 4680 89
+ 1126 446
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 1119 4690
imp 4691 89
imp 4692 89
imp 258 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
= 637 1121
imp 4702 89
all 4703
imp 4704 89
+ 1126 127
= 17 4706
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
imp 4705 4711
imp 4712 89
imp 4713 89
imp 1119 4714
imp 4715 89
imp 4716 89
imp 258 4717
imp 4718 89
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
all 4723
imp 4724 89
imp 4207 1694
imp 1517 1761
imp 4727 89
imp 4728 89
imp 1348 4729
imp 4730 89
imp 4731 89
imp 4213 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4212 4746
imp 4747 89
imp 4726 4748
imp 4749 89
imp 1757 4750
imp 917 4751
imp 4725 4752
imp 4701 4753
imp 4677 4754
all 4755
+ 127 0
= 4757 127
imp 4266 1694
imp 2505 1761
imp 4760 89
imp 4761 89
imp 1493 4762
imp 4763 89
imp 4764 89
imp 4272 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
imp 4770 89
all 4771
imp 4772 89
imp 4773 89
all 4774
imp 4775 89
imp 4776 89
all 4777
imp 4778 89
imp 4271 4779
imp 4780 89
imp 4759 4781
imp 4782 89
imp 1757 4783
imp 917 4784
imp 1755 4785
imp 1731 4786
imp 4758 4787
all 4788
all 4789
= 2023 590
imp 4791 89
all 4792
imp 4793 89
imp 4794 1694
= 1030 590
imp 4796 89
all 4797
imp 4798 89
= 1035 798
imp 1112 1761
imp 4801 89
imp 4802 89
imp 2057 4803
imp 4804 89
imp 4805 89
imp 4800 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4799 4820
imp 4821 89
imp 4795 4822
imp 4823 89
imp 1757 4824
imp 1146 4825
imp 1249 4826
imp 1813 4827
imp 4641 4828
all 4829
all 4830
all 4831
= 1023 597
imp 4833 89
all 4834
imp 4835 89
imp 4836 1028
= 3854 597
imp 4838 89
all 4839
imp 4840 89
= 3859 1036
imp 3884 1152
imp 4843 89
imp 4844 89
imp 1075 4845
imp 4846 89
imp 4847 89
imp 4842 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 4841 4862
imp 4863 89
imp 4837 4864
imp 4865 89
imp 1251 4866
imp 1146 4867
imp 1372 4868
imp 1214 4869
imp 4157 4870
all 4871
all 4872
all 4873
all 4874
= 1177 597
= 2435 590
imp 4877 89
all 4878
imp 4879 89
imp 4880 1028
= 1030 765
imp 4882 89
all 4883
imp 4884 89
= 1035 1179
imp 2481 1155
imp 4887 89
imp 4888 89
imp 4886 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4885 4903
imp 4904 89
imp 4881 4905
imp 4906 89
imp 1251 4907
imp 1146 4908
imp 1249 4909
imp 1348 4910
imp 4876 4911
all 4912
all 4913
all 4914
all 4915
all 4916
spec 1444 5 2946
spec 4917 5 4918
spec 4875 51 4919
spec 4832 0 4920
spec 4790 1 4921
spec 4756 1 4922
spec 4676 51 4923
add0 5
law 4925
mp 4669 4924 4926
mp 847 4927 2946
mp 847 4928 2946
mp 312 4929 2946
* 5 51
* 4931 51
= 4932 1
spec 53 1 2946
= 4932 52
refl 4666
law 4936
subst 4935 52 1 4934 4937
subst 4933 52 1 4934 4938
mp 4667 4930 4939
mp 4665 2946 4940
intro 4941
gen 4942
mp 891 4635 4943
intro 4944
dne 4945
gen 4946
mp 1786 4634 4947
intro 4948
= 740 1224
imp 4950 89
all 4951
imp 4952 89
+ 1229 112
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
imp 4961 89
imp 1221 4962
imp 4963 89
imp 4964 89
imp 258 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 4973 89
all 4974
spec 892 127 2946
imp 3197 3700
imp 2404 3708
imp 4978 89
imp 4979 89
imp 2158 4980
imp 4981 89
imp 4982 89
imp 3203 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
imp 3202 4997
imp 4998 89
imp 4977 4999
imp 5000 89
+ 112 17
= 5002 0
imp 3256 5003
+ 597 590
* 59 5005
= 5006 17
imp 5007 89
imp 1146 5008
imp 5009 89
imp 5010 89
imp 2641 5011
imp 5012 89
imp 5013 89
imp 2236 5014
imp 5015 89
imp 5016 89
imp 3262 5017
imp 5018 89
imp 5019 89
all 5020
imp 5021 89
imp 5022 89
all 5023
imp 5024 89
imp 5025 89
all 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 3261 5031
imp 5032 89
imp 5004 5033
imp 5034 89
= 1696 0
imp 3971 5036
+ 765 597
* 59 5038
= 5039 17
imp 5040 89
imp 1146 5041
imp 5042 89
imp 5043 89
imp 3943 5044
imp 5045 89
imp 5046 89
imp 2380 5047
imp 5048 89
imp 5049 89
imp 3977 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 3976 5064
imp 5065 89
imp 5037 5066
imp 5067 89
* 638 1
* 1120 5069
* 5070 1696
* 1022 17
= 5071 5072
= 169 1321
imp 5074 89
all 5075
imp 5076 89
imp 5077 297
all 5078
all 5079
* 1222 112
s 5081
+ 5082 1
* 2330 5
s 5084
= 5083 5085
imp 5086 89
all 5087
imp 5088 89
* 1 5085
+ 5090 5081
= 17 5091
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5080 5099
imp 5100 89
imp 5101 89
imp 258 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
* 1187 127
s 5111
+ 5112 1
= 5113 1867
imp 5114 89
all 5115
imp 5116 89
+ 1872 5111
= 17 5118
imp 5119 89
all 5120
imp 5121 89
imp 5122 89
imp 5117 5123
imp 5124 89
imp 5125 89
imp 1864 5126
imp 5127 89
imp 5128 89
imp 258 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
* 1321 446
s 5138
+ 5139 1
= 5140 1562
imp 5141 89
all 5142
imp 5143 89
+ 1567 5138
= 17 5145
imp 5146 89
all 5147
imp 5148 89
imp 5149 89
imp 5144 5150
imp 5151 89
imp 5152 89
imp 1559 5153
imp 5154 89
imp 5155 89
imp 258 5156
imp 5157 89
imp 5158 89
all 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
+ 848 638
= 5165 1022
+ 1022 848
= 5167 1222
* 1466 590
s 5169
+ 5170 1
= 5171 1629
imp 5172 89
all 5173
imp 5174 89
+ 1634 5169
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5175 5181
imp 5182 89
imp 5183 89
imp 1626 5184
imp 5185 89
imp 5186 89
imp 258 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 740 1867
imp 5196 89
all 5197
imp 5198 89
+ 1872 112
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 1864 5208
imp 5209 89
imp 5210 89
imp 258 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
* 5072 1
* 5220 1655
= 5221 5081
= 2569 1222
imp 5223 89
all 5224
imp 5225 89
= 1655 0
imp 5226 5227
= 2435 1187
imp 5229 89
all 5230
imp 5231 89
+ 1466 112
= 5233 1085
= 637 2355
imp 5235 89
all 5236
imp 5237 89
+ 2360 127
= 17 5239
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
imp 5238 5244
imp 5245 89
imp 5246 89
imp 2352 5247
imp 5248 89
imp 5249 89
imp 258 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
+ 798 765
* 59 5259
= 5260 17
imp 5261 89
imp 1146 5262
imp 5263 89
imp 5264 89
imp 5258 5265
imp 5266 89
imp 5267 89
imp 2617 5268
imp 5269 89
imp 5270 89
imp 5234 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5232 5285
imp 5286 89
imp 5228 5287
imp 5288 89
imp 5222 5289
imp 5219 5290
imp 5164 5291
imp 5195 5292
imp 5168 5293
+ 1222 1022
= 5295 1187
* 1085 597
s 5297
+ 5298 1
= 5299 2133
imp 5300 89
all 5301
imp 5302 89
+ 2138 5297
= 17 5304
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 5303 5309
imp 5310 89
imp 5311 89
imp 2130 5312
imp 5313 89
imp 5314 89
imp 258 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
= 740 1562
imp 5324 89
all 5325
imp 5326 89
+ 1567 112
= 17 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 89
imp 1559 5336
imp 5337 89
imp 5338 89
imp 258 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
= 3703 5111
= 2774 1187
imp 5349 89
all 5350
imp 5351 89
= 3702 0
imp 5352 5353
= 2666 1321
imp 5355 89
all 5356
imp 5357 89
+ 1085 112
= 5359 1048
= 637 2592
imp 5361 89
all 5362
imp 5363 89
+ 2597 127
= 17 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
imp 5364 5370
imp 5371 89
imp 5372 89
imp 2589 5373
imp 5374 89
imp 5375 89
imp 258 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
+ 1036 798
* 59 5385
= 5386 17
imp 5387 89
imp 1146 5388
imp 5389 89
imp 5390 89
imp 5384 5391
imp 5392 89
imp 5393 89
imp 2821 5394
imp 5395 89
imp 5396 89
imp 5360 5397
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
imp 5358 5411
imp 5412 89
imp 5354 5413
imp 5414 89
imp 5348 5415
imp 5347 5416
imp 2404 5417
imp 5323 5418
imp 5296 5419
all 5420
+ 1187 1222
= 5422 1321
= 740 1629
imp 5424 89
all 5425
imp 5426 89
+ 1634 112
= 17 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5427 5433
imp 5434 89
imp 5435 89
imp 1626 5436
imp 5437 89
imp 5438 89
imp 258 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
+ 1627 1
= 5448 1321
imp 5449 89
all 5450
imp 5451 89
= 5005 0
imp 5452 5453
= 2843 1466
imp 5455 89
all 5456
imp 5457 89
+ 1048 112
= 5459 2123
v n19
s 5461
= 169 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 297
all 5467
all 5468
s 2582
* 5470 5
s 5471
= 1046 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 446
= 17 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
imp 5485 89
imp 5469 5486
imp 5487 89
imp 5488 89
imp 258 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
= 637 2796
imp 5498 89
all 5499
imp 5500 89
+ 2801 127
= 17 5502
imp 5503 89
all 5504
imp 5505 89
imp 5506 89
imp 5501 5507
imp 5508 89
imp 5509 89
imp 2793 5510
imp 5511 89
imp 5512 89
imp 258 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
+ 1179 1036
* 59 5522
= 5523 17
imp 5524 89
imp 1146 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 89
imp 5497 5531
imp 5532 89
imp 5533 89
imp 5460 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
all 5546
imp 5547 89
imp 5458 5548
imp 5549 89
imp 5454 5550
imp 5551 89
imp 5007 5552
imp 5447 5553
imp 2641 5554
imp 2236 5555
imp 5423 5556
all 5557
all 5558
+ 2131 1
= 5560 1466
imp 5561 89
all 5562
imp 5563 89
= 5038 0
imp 5564 5565
+ 1466 1
= 5567 1085
imp 5568 89
all 5569
imp 5570 89
+ 2123 112
= 5572 2201
v n20
s 5574
= 169 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 297
all 5580
all 5581
s 2786
* 5583 5
s 5584
= 1046 5585
imp 5586 89
all 5587
imp 5588 89
* 1 5585
+ 5590 446
= 17 5591
imp 5592 89
all 5593
imp 5594 89
imp 5595 89
imp 5589 5596
imp 5597 89
imp 5598 89
imp 5582 5599
imp 5600 89
imp 5601 89
imp 258 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
= 637 5472
imp 5611 89
all 5612
imp 5613 89
+ 5477 127
= 17 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 89
imp 5614 5620
imp 5621 89
imp 5622 89
imp 5469 5623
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
+ 1084 1179
* 59 5635
= 5636 17
imp 5637 89
imp 1146 5638
imp 5639 89
imp 5640 89
imp 5634 5641
imp 5642 89
imp 5643 89
imp 5610 5644
imp 5645 89
imp 5646 89
imp 5573 5647
imp 5648 89
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
all 5659
imp 5660 89
imp 5571 5661
imp 5662 89
imp 5566 5663
imp 5664 89
imp 5040 5665
imp 1146 5666
imp 3943 5667
imp 2380 5668
imp 3977 5669
all 5670
all 5671
all 5672
+ 2209 1
= 5674 1085
imp 5675 89
all 5676
imp 5677 89
imp 5678 1028
+ 1085 1
= 5680 1048
imp 5681 89
all 5682
imp 5683 89
+ 2201 112
= 5685 2345
v n21
s 5687
= 169 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 297
all 5693
all 5694
s 5462
* 5696 5
s 5697
= 1046 5698
imp 5699 89
all 5700
imp 5701 89
* 1 5698
+ 5703 446
= 17 5704
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
imp 5702 5709
imp 5710 89
imp 5711 89
imp 5695 5712
imp 5713 89
imp 5714 89
imp 258 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
= 637 5585
imp 5724 89
all 5725
imp 5726 89
+ 5590 127
= 17 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5727 5733
imp 5734 89
imp 5735 89
imp 5582 5736
imp 5737 89
imp 5738 89
imp 258 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 1152
imp 5748 89
imp 5749 89
imp 5723 5750
imp 5751 89
imp 5752 89
imp 5686 5753
imp 5754 89
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
all 5765
imp 5766 89
imp 5684 5767
imp 5768 89
imp 5679 5769
imp 5770 89
imp 1251 5771
imp 1146 5772
imp 5258 5773
imp 2617 5774
imp 5234 5775
all 5776
all 5777
all 5778
all 5779
= 1177 1048
+ 2353 1
= 5782 590
imp 5783 89
all 5784
imp 5785 89
imp 5786 1028
= 1030 2123
imp 5788 89
all 5789
imp 5790 89
= 1035 2582
v n22
s 5793
= 169 5794
imp 5795 89
all 5796
imp 5797 89
imp 5798 297
all 5799
all 5800
s 5575
* 5802 5
s 5803
= 1046 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 446
= 17 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 89
imp 5801 5818
imp 5819 89
imp 5820 89
imp 258 5821
imp 5822 89
imp 5823 89
all 5824
imp 5825 89
imp 5826 89
all 5827
imp 5828 89
imp 5829 1155
imp 5830 89
imp 5831 89
imp 5792 5832
imp 5833 89
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 5843 89
all 5844
imp 5845 89
imp 5791 5846
imp 5847 89
imp 5787 5848
imp 5849 89
imp 1251 5850
imp 1146 5851
imp 1249 5852
imp 2821 5853
imp 5781 5854
all 5855
all 5856
all 5857
all 5858
all 5859
spec 1444 1022 2946
spec 5860 848 5861
spec 5780 1696 5862
spec 5673 638 5863
spec 5559 5072 5864
spec 5421 1120 5865
spec 5294 5069 5866
= 5167 1
+ 848 446
s 5869
+ 1022 590
s 5871
= 5872 193
refl 5870
law 5874
subst 5873 5869 597 2946 5875
+ 446 590
+ 51 5877
+ 51 5878
= 1 5872
= 5872 1
+ 5878 51
+ 590 597
+ 51 5883
+ 5884 51
= 5885 1
+ 5877 51
+ 51 5887
+ 5883 51
+ 51 5889
= 5890 313
= 5889 1
+ 51 590
+ 446 5893
+ 590 313
+ 51 1030
= 5895 5896
+ 597 8
+ 5 3854
= 5898 5899
all 5900
spec 34 446 2946
spec 5901 51 5902
spec 5897 590 5903
+ 446 2984
+ 590 3015
= 5906 1030
+ 1 597
= 3854 5908
spec 15 590 2946
spec 5909 51 5910
refl 5905
law 5912
subst 5907 2984 5893 5911 5913
+ 5883 1
+ 590 3854
= 5915 5916
+ 597 5
+ 5918 1
= 5919 5898
all 5920
spec 23 446 2946
spec 5921 590 5922
spec 5917 51 5923
subst 5892 5905 5894 5914 5924
subst 5892 5894 5878 5904 5925
refl 5888
law 5927
subst 5891 5887 5878 5926 5928
+ 5884 1
+ 51 5915
= 5930 5931
+ 51 5
+ 5933 1
+ 51 8
= 5934 5935
all 5936
spec 23 51 2946
spec 5937 5877 5938
spec 5932 51 5939
subst 5886 5888 5879 5929 5940
s 5878
= 1 5885
+ 5878 0
s 5944
+ 5884 0
s 5946
= 5947 193
add0 5878
law 5949
refl 5945
law 5951
subst 5948 5944 5878 5950 5952
addS 5878 0
law 5954
subst 5886 5945 5942 5953 5955
refl 5882
law 5957
subst 5943 5882 5942 5956 5958
= 5871 1
+ 5893 446
+ 51 597
+ 5962 590
= 5963 1
+ 51 3702
+ 51 5005
= 5966 313
spec 5909 446 5910
refl 5965
law 5969
subst 5967 3702 5877 5968 5970
+ 5962 1
+ 51 3854
= 5972 5973
spec 5937 590 5938
spec 5974 446 5975
subst 5964 5965 5878 5971 5976
= 5871 2989
= 1022 1
= 1 3015
= 3015 1
+ 597 0
s 5982
= 5983 193
add0 590
law 5985
refl 2997
law 5987
subst 5984 2996 590 5986 5988
addS 590 0
law 5990
subst 5981 2997 848 5989 5991
refl 2984
law 5993
subst 5980 2984 848 5992 5994
subst 5979 2984 5893 5911 5995
refl 5869
law 5997
subst 5978 848 5893 5996 5998
subst 5960 5961 5878 5977 5999
subst 5873 5869 5878 6000 5875
subst 5881 5942 5882 5959 6001
subst 5881 5882 5879 5941 6002
subst 5880 5870 5879 6003 5875
+ 5893 2986
+ 5962 5893
= 6006 1
+ 590 2986
+ 51 6008
+ 597 5893
+ 51 6010
= 6011 313
= 6010 1
+ 597 313
= 6014 5973
+ 765 8
+ 765 1
+ 5 6017
= 6016 6018
all 6019
spec 34 590 2946
spec 6020 51 6021
spec 6015 446 6022
subst 6013 5965 5878 5971 6023
refl 6009
law 6025
subst 6012 6008 5878 6024 6026
spec 5974 2986 5975
subst 6007 6009 5879 6027 6028
+ 5893 638
+ 5962 848
= 6031 5972
refl 6030
law 6033
subst 6032 638 2986 3010 6034
+ 1 848
= 5167 6036
refl 5165
law 6038
subst 6037 848 5893 5996 6039
subst 5868 6030 6005 6035 6040
subst 5868 6005 5879 6029 6041
subst 5868 5879 5870 6004 6042
subst 5868 5870 1022 5876 6043
mp 5166 5867 6044
= 740 1468
imp 6046 89
all 6047
imp 6048 89
+ 1473 112
= 17 6050
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
imp 6049 6055
imp 6056 89
imp 6057 89
imp 1465 6058
imp 6059 89
imp 6060 89
imp 258 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
all 6067
imp 6068 89
* 1466 112
s 6070
+ 6071 1
= 6072 1629
imp 6073 89
all 6074
imp 6075 89
+ 1634 6070
= 17 6077
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
imp 6076 6082
imp 6083 89
imp 6084 89
imp 1626 6085
imp 6086 89
imp 6087 89
imp 258 6088
imp 6089 89
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
all 6094
imp 6095 89
imp 6069 6096
spec 888 597 2946
spec 6097 17 6098
mp 1348 6099 2946
mp 5164 6045 6100
= 740 1323
imp 6102 89
all 6103
imp 6104 89
+ 1328 112
= 17 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6105 6111
imp 6112 89
imp 6113 89
imp 1320 6114
imp 6115 89
imp 6116 89
imp 258 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
all 6123
imp 6124 89
* 1321 112
s 6126
+ 6127 1
= 6128 1562
imp 6129 89
all 6130
imp 6131 89
+ 1567 6126
= 17 6133
imp 6134 89
all 6135
imp 6136 89
imp 6137 89
imp 6132 6138
imp 6139 89
imp 6140 89
imp 1559 6141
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
imp 6125 6152
spec 888 590 2946
spec 6153 5 6154
mp 1372 6155 2946
mp 5137 6101 6156
= 740 1189
imp 6158 89
all 6159
imp 6160 89
+ 1194 112
= 17 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6169 89
imp 1186 6170
imp 6171 89
imp 6172 89
imp 258 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
* 1187 112
s 6182
+ 6183 1
= 6184 1867
imp 6185 89
all 6186
imp 6187 89
+ 1872 6182
= 17 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6188 6194
imp 6195 89
imp 6196 89
imp 1864 6197
imp 6198 89
imp 6199 89
imp 258 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6181 6208
spec 888 446 2946
spec 6209 1 6210
mp 4973 6211 2946
mp 5110 6157 6212
* 5072 1120
* 6214 1655
= 6215 1
* 5 5069
* 6217 127
* 848 6218
* 1120 1
* 6220 112
* 638 6221
+ 6219 6222
* 17 1120
* 6224 446
* 1022 6225
* 5072 5
* 6227 127
* 848 6228
+ 6226 6229
= 6230 1
* 848 17
* 638 17
+ 6232 6233
* 1022 112
* 848 112
+ 6235 6236
* 193 112
= 6237 6238
= 1 765
= 1 5871
subst 6241 5869 597 2946 5998
refl 597
law 6243
subst 6240 597 5869 6242 6244
= 6237 1
* 17 446
* 17 590
+ 6247 6248
+ 17 6249
+ 17 6250
* 5870 17
* 5872 112
= 1 6253
= 6253 1
* 5879 17
+ 51 5884
* 6257 112
= 6258 1
* 51 17
* 5878 17
+ 6260 6261
* 51 112
* 5884 112
+ 6263 6264
= 6265 1
+ 17 6261
+ 112 6264
= 6268 113
= 6264 1
* 5877 17
+ 6260 6271
* 5883 112
+ 6263 6273
= 6274 1
+ 17 6271
+ 112 6273
= 6277 113
= 6273 1
* 446 17
* 590 17
+ 6280 6281
* 590 112
* 597 112
+ 6283 6284
= 6285 1
+ 6247 6281
* 112 590
+ 6288 6284
+ 6288 1
= 6289 6290
* 597 1
* 1 597
= 6292 6293
spec 66 590 2946
spec 6294 17 6295
refl 6287
law 6297
subst 6291 6281 6248 6296 6298
+ 1 6284
= 6285 6300
* 590 1
* 1 590
= 6302 6303
spec 66 446 2946
spec 6304 17 6305
refl 6282
law 6307
subst 6301 6280 6247 6306 6308
subst 6286 6287 6249 6299 6309
* 5883 1
+ 6302 6292
= 6311 6312
* 5918 1
+ 6292 59
= 6314 6315
all 6316
spec 80 446 2946
spec 6317 590 6318
spec 6313 17 6319
subst 6279 6282 6249 6310 6320
refl 6276
law 6322
subst 6278 6271 6249 6321 6323
+ 1 6273
= 6274 6325
spec 56 17 2946
refl 6272
law 6328
subst 6326 6260 17 6327 6329
subst 6275 6276 6250 6324 6330
* 5884 1
+ 55 6311
= 6332 6333
* 5933 1
+ 55 59
= 6335 6336
all 6337
spec 80 51 2946
spec 6338 5877 6339
spec 6334 17 6340
subst 6270 6272 6250 6331 6341
refl 6267
law 6343
subst 6269 6261 6250 6342 6344
+ 1 6264
= 6265 6346
refl 6262
law 6348
subst 6347 6260 17 6327 6349
subst 6266 6267 6251 6345 6350
* 6257 1
+ 55 6332
= 6352 6353
spec 6338 5878 6339
spec 6354 17 6355
subst 6259 6262 6251 6351 6356
* 1 112
= 6253 6358
refl 6252
law 6360
subst 6359 5870 5879 6003 6361
subst 6255 6256 6251 6357 6362
subst 6254 6252 6251 6363 6361
+ 17 6248
+ 17 6247
+ 6365 6366
* 112 597
+ 112 6368
+ 112 6288
+ 6369 6370
= 6371 1
+ 6248 6366
+ 17 6373
+ 6368 6370
+ 112 6375
= 6376 113
= 6375 1
+ 6248 6247
+ 17 6379
+ 6368 6288
+ 112 6381
= 6382 113
+ 6368 1
+ 1 6368
= 6384 6385
spec 15 6248 2946
spec 6386 6247 6387
refl 6380
law 6389
subst 6383 6379 6249 6388 6390
+ 6368 113
+ 112 6384
= 6392 6393
* 127 765
+ 6395 8
+ 6395 1
+ 5 6397
= 6396 6398
all 6399
spec 34 6248 2946
spec 6400 17 6401
spec 6394 6247 6402
subst 6378 6380 6250 6391 6403
refl 6374
law 6405
subst 6377 6373 6250 6404 6406
+ 6369 1
= 6408 6393
+ 127 5
+ 6410 1
+ 127 8
= 6411 6412
all 6413
spec 23 17 2946
spec 6414 6248 6415
spec 6409 6366 6416
subst 6372 6374 6251 6407 6417
+ 6365 6233
+ 6369 6236
= 6420 6408
= 6236 1
* 2986 17
* 5893 112
= 6424 1
+ 6260 6280
+ 6263 6283
= 6427 1
+ 17 6280
+ 112 6283
= 6430 113
refl 6429
law 6432
subst 6431 6280 6247 6306 6433
+ 1 6283
= 6427 6435
refl 6426
law 6437
subst 6436 6260 17 6327 6438
subst 6428 6429 6366 6434 6439
* 5893 1
+ 55 6302
= 6441 6442
spec 6338 446 6339
spec 6443 17 6444
subst 6425 6426 6366 6440 6445
= 6236 6358
refl 6233
law 6448
subst 6447 638 2986 3010 6449
subst 6422 6423 6366 6446 6450
refl 6419
law 6452
subst 6421 6233 6366 6451 6453
+ 1 6236
= 6237 6455
= 6235 1
* 5893 17
* 5962 112
= 6459 1
+ 6260 6281
+ 6263 6284
= 6462 1
+ 17 6281
+ 112 6284
= 6465 113
refl 6464
law 6467
subst 6466 6281 6248 6296 6468
= 6462 6300
refl 6461
law 6471
subst 6470 6260 17 6327 6472
subst 6463 6464 6365 6469 6473
* 5962 1
+ 55 6292
= 6475 6476
spec 6338 590 6339
spec 6477 17 6478
subst 6460 6461 6365 6474 6479
= 6235 6358
refl 6232
law 6482
subst 6481 848 5893 5996 6483
subst 6457 6458 6365 6480 6484
refl 6234
law 6486
subst 6456 6232 6365 6485 6487
subst 6246 6419 6367 6454 6488
subst 6246 6367 6251 6418 6489
subst 6246 6251 6252 6364 6490
subst 6239 5869 597 6245 6491
* 1022 1
+ 6493 6229
= 6494 6237
= 1 6225
+ 590 638
= 6497 597
imp 3852 1028
imp 2481 4845
imp 6500 89
imp 6501 89
imp 3860 6502
imp 6503 89
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
imp 3858 6516
imp 6517 89
imp 6499 6518
imp 6519 89
= 2666 765
imp 6521 89
all 6522
imp 6523 89
imp 6524 2336
= 6017 798
imp 6526 89
all 6527
imp 6528 89
+ 1179 112
= 6530 1084
= 637 2456
imp 6532 89
all 6533
imp 6534 89
+ 2461 127
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 2454 6544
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
imp 6555 2410
imp 6556 89
imp 6557 89
imp 2710 6558
imp 6559 89
imp 6560 89
imp 6531 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6529 6575
imp 6576 89
imp 6525 6577
imp 6578 89
+ 597 848
= 6580 765
= 2023 1468
imp 6582 89
all 6583
imp 6584 89
+ 1473 590
= 17 6586
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
imp 6585 6591
imp 6592 89
imp 6593 89
imp 1465 6594
imp 6595 89
imp 6596 89
imp 258 6597
imp 6598 89
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
* 70 446
= 6606 112
imp 5219 6607
imp 1348 6608
imp 6605 6609
imp 6581 6610
imp 6579 6611
= 2843 798
imp 6613 89
all 6614
imp 6615 89
= 590 0
imp 6616 6617
+ 798 1
= 6619 1036
imp 6620 89
all 6621
imp 6622 89
+ 1084 112
= 6624 1047
= 637 2685
imp 6626 89
all 6627
imp 6628 89
+ 2690 127
= 17 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6629 6635
imp 6636 89
imp 6637 89
imp 2683 6638
imp 6639 89
imp 6640 89
imp 258 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
* 59 1036
= 6650 17
imp 6651 89
imp 1146 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 2887 6658
imp 6659 89
imp 6660 89
imp 6625 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6623 6675
imp 6676 89
imp 6618 6677
imp 6678 89
+ 765 1022
= 6680 798
= 1023 1087
imp 6682 89
all 6683
imp 6684 89
+ 1092 597
= 17 6686
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 6685 6691
imp 6692 89
imp 6693 89
imp 1083 6694
imp 6695 89
imp 6696 89
imp 258 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
= 1984 127
imp 5347 6706
imp 2505 6707
imp 6705 6708
imp 6681 6709
imp 6679 6710
all 6711
= 5567 1036
imp 6713 89
all 6714
imp 6715 89
= 597 0
imp 6716 6717
+ 1036 1
= 6719 1179
imp 6720 89
all 6721
imp 6722 89
+ 1047 112
= 6724 1076
= 169 5461
imp 6726 89
all 6727
imp 6728 89
imp 6729 297
all 6730
all 6731
* 2582 5
s 6733
= 1046 6734
imp 6735 89
all 6736
imp 6737 89
* 1 6734
+ 6739 446
= 17 6740
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 6738 6745
imp 6746 89
imp 6747 89
imp 6732 6748
imp 6749 89
imp 6750 89
imp 258 6751
imp 6752 89
imp 6753 89
all 6754
imp 6755 89
imp 6756 89
all 6757
imp 6758 89
= 637 2862
imp 6760 89
all 6761
imp 6762 89
+ 2867 127
= 17 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6763 6769
imp 6770 89
imp 6771 89
imp 2860 6772
imp 6773 89
imp 6774 89
imp 258 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
* 59 1179
= 6784 17
imp 6785 89
imp 1146 6786
imp 6787 89
imp 6788 89
imp 6783 6789
imp 6790 89
imp 6791 89
imp 6759 6792
imp 6793 89
imp 6794 89
imp 6725 6795
imp 6796 89
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
imp 6806 89
all 6807
imp 6808 89
imp 6723 6809
imp 6810 89
imp 6718 6811
imp 6812 89
+ 798 1222
= 6814 1036
imp 5447 2160
imp 1112 6816
imp 1075 6817
imp 6815 6818
imp 6813 6819
all 6820
all 6821
= 5680 1179
imp 6823 89
all 6824
imp 6825 89
= 765 0
imp 6826 6827
+ 1179 1
= 6829 1084
imp 6830 89
all 6831
imp 6832 89
+ 1076 112
= 6834 1038
= 169 5574
imp 6836 89
all 6837
imp 6838 89
imp 6839 297
all 6840
all 6841
* 2786 5
s 6843
= 1046 6844
imp 6845 89
all 6846
imp 6847 89
* 1 6844
+ 6849 446
= 17 6850
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 6848 6855
imp 6856 89
imp 6857 89
imp 6842 6858
imp 6859 89
imp 6860 89
imp 258 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
= 637 6734
imp 6870 89
all 6871
imp 6872 89
+ 6739 127
= 17 6874
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
imp 6873 6879
imp 6880 89
imp 6881 89
imp 6732 6882
imp 6883 89
imp 6884 89
imp 258 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 89
all 6891
imp 6892 89
* 59 1084
= 6894 17
imp 6895 89
imp 1146 6896
imp 6897 89
imp 6898 89
imp 6893 6899
imp 6900 89
imp 6901 89
imp 6869 6902
imp 6903 89
imp 6904 89
imp 6835 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
imp 6833 6919
imp 6920 89
imp 6828 6921
imp 6922 89
imp 1146 1148
imp 3884 6924
imp 2481 6925
imp 3860 6926
imp 6923 6927
all 6928
all 6929
all 6930
+ 1048 1
= 6932 1084
imp 6933 89
all 6934
imp 6935 89
imp 6936 1028
+ 1084 1
= 6938 1047
imp 6939 89
all 6940
imp 6941 89
+ 1038 112
= 6943 2344
= 169 5687
imp 6945 89
all 6946
imp 6947 89
imp 6948 297
all 6949
all 6950
* 5462 5
s 6952
= 1046 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 446
= 17 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
imp 6966 89
imp 6951 6967
imp 6968 89
imp 6969 89
imp 258 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
= 637 6844
imp 6979 89
all 6980
imp 6981 89
+ 6849 127
= 17 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6982 6988
imp 6989 89
imp 6990 89
imp 6842 6991
imp 6992 89
imp 6993 89
imp 258 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
imp 7002 1152
imp 7003 89
imp 7004 89
imp 6978 7005
imp 7006 89
imp 7007 89
imp 6944 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 6942 7022
imp 7023 89
imp 6937 7024
imp 7025 89
imp 6555 1252
imp 2710 7027
imp 6531 7028
imp 7026 7029
all 7030
all 7031
all 7032
all 7033
+ 2123 1
= 7035 590
imp 7036 89
all 7037
imp 7038 89
imp 7039 1028
= 1030 1076
imp 7041 89
all 7042
imp 7043 89
= 1035 2581
= 169 5793
imp 7046 89
all 7047
imp 7048 89
imp 7049 297
all 7050
all 7051
* 5575 5
s 7053
= 1046 7054
imp 7055 89
all 7056
imp 7057 89
* 1 7054
+ 7059 446
= 17 7060
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 7058 7065
imp 7066 89
imp 7067 89
imp 7052 7068
imp 7069 89
imp 7070 89
imp 258 7071
imp 7072 89
imp 7073 89
all 7074
imp 7075 89
imp 7076 89
all 7077
imp 7078 89
imp 7079 1155
imp 7080 89
imp 7081 89
imp 7045 7082
imp 7083 89
imp 7084 89
all 7085
imp 7086 89
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
all 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7044 7096
imp 7097 89
imp 7040 7098
imp 7099 89
= 1177 1047
imp 2887 1253
imp 7101 7102
imp 7100 7103
all 7104
all 7105
all 7106
all 7107
all 7108
spec 1262 597 2946
spec 7109 590 7110
spec 7034 127 7111
spec 6931 638 7112
spec 6822 17 7113
spec 6712 5 7114
spec 6612 5069 7115
mp 6520 7116 2946
= 6580 1
subst 6241 5869 5878 6000 5998
= 6580 3854
refl 6497
law 7121
subst 7120 638 2986 3010 7122
subst 7118 6008 5878 6024 7123
subst 7118 5878 5869 7119 7124
subst 7118 5869 597 2946 7125
mp 6498 7117 7126
mp 1348 7127 2946
mp 1372 7128 2946
mp 5110 7129 6212
refl 6218
law 7131
subst 6496 6218 17 7130 7132
* 848 1
+ 6235 7134
= 7135 6237
= 1 6228
= 5869 597
imp 3912 2116
imp 3943 2164
imp 7140 89
imp 7141 89
imp 2481 7142
imp 7143 89
imp 7144 89
imp 3919 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
imp 3917 7159
imp 7160 89
imp 7139 7161
imp 7162 89
= 2666 1222
imp 7164 89
all 7165
imp 7166 89
imp 7167 1028
= 2435 798
imp 7169 89
all 7170
imp 7171 89
= 5233 1084
imp 5258 1152
imp 7174 89
imp 7175 89
imp 2710 7176
imp 7177 89
imp 7178 89
imp 7173 7179
imp 7180 89
imp 7181 89
all 7182
imp 7183 89
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
all 7191
imp 7192 89
imp 7172 7193
imp 7194 89
imp 7168 7195
imp 7196 89
= 5871 765
* 5220 127
= 7199 112
imp 6181 7200
imp 5164 7201
imp 6605 7202
imp 7198 7203
imp 7197 7204
= 2843 1187
imp 7206 89
all 7207
imp 7208 89
imp 7209 2336
= 2666 1036
imp 7211 89
all 7212
imp 7213 89
= 5359 1047
imp 5384 2410
imp 7216 89
imp 7217 89
imp 2887 7218
imp 7219 89
imp 7220 89
imp 7215 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
all 7233
imp 7234 89
imp 7214 7235
imp 7236 89
imp 7210 7237
imp 7238 89
+ 1222 597
= 7240 798
= 1373 127
imp 6125 7242
imp 2404 7243
imp 6705 7244
imp 7241 7245
imp 7239 7246
all 7247
= 5567 1321
imp 7249 89
all 7250
imp 7251 89
imp 7252 6617
= 2843 1179
imp 7254 89
all 7255
imp 7256 89
= 5459 1076
imp 5521 6655
imp 7259 89
imp 7260 89
imp 6759 7261
imp 7262 89
imp 7263 89
imp 7258 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7257 7278
imp 7279 89
imp 7253 7280
imp 7281 89
+ 1187 765
= 7283 1036
imp 6069 1985
imp 2641 7285
imp 1075 7286
imp 7284 7287
imp 7282 7288
all 7289
all 7290
= 5680 1466
imp 7292 89
all 7293
imp 7294 89
imp 7295 6717
= 5567 1084
imp 7297 89
all 7298
imp 7299 89
= 5572 1038
imp 5634 6789
imp 7302 89
imp 7303 89
imp 6869 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
all 7319
imp 7320 89
imp 7300 7321
imp 7322 89
imp 7296 7323
imp 7324 89
imp 1146 2160
imp 3943 7326
imp 2481 7327
imp 3919 7328
imp 7325 7329
all 7330
all 7331
all 7332
= 6932 1085
imp 7334 89
all 7335
imp 7336 89
imp 7337 1028
= 5680 1047
imp 7339 89
all 7340
imp 7341 89
= 5685 2344
imp 6978 5750
imp 7344 89
imp 7345 89
imp 7343 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7342 7360
imp 7361 89
imp 7338 7362
imp 7363 89
imp 5258 1252
imp 2710 7365
imp 7173 7366
imp 7364 7367
all 7368
all 7369
all 7370
all 7371
spec 7109 848 7110
spec 7372 112 7373
spec 7333 446 7374
spec 7291 17 7375
spec 7248 1120 7376
spec 7205 1 7377
mp 7163 7378 2946
mp 7138 7379 2946
mp 1348 7380 2946
mp 5137 7381 6156
mp 4973 7382 2946
refl 6221
law 7384
subst 7137 6221 17 7383 7385
subst 7136 17 6221 7386 6487
subst 6495 17 6218 7133 7387
subst 6231 6234 5072 6492 7388
* 5 112
* 1 7390
* 112 446
* 5 7392
* 1 7393
* 446 590
* 112 7395
* 5 7396
* 1 7397
* 5 6288
* 1 7399
* 5 127
* 1 7401
* 127 446
* 5 7403
* 1 7404
* 127 7395
* 5 7406
* 1 7407
* 127 590
* 5 7409
* 1 7410
+ 7408 7411
+ 7405 7412
+ 7402 7413
+ 7400 7414
+ 7398 7415
+ 7394 7416
+ 7391 7417
= 1 6230
+ 7398 7400
+ 7394 7420
+ 7391 7421
+ 7414 7422
* 5 6247
* 17 7395
* 5 7425
* 590 597
* 446 7427
* 17 7428
* 5 7429
* 446 597
* 17 7431
* 5 7432
+ 7430 7433
+ 7426 7434
+ 7424 7435
* 17 127
* 5 7437
* 17 7409
* 5 7439
* 127 7427
* 17 7441
* 5 7442
* 127 597
* 17 7444
* 5 7445
+ 7443 7446
+ 7440 7447
+ 7438 7448
+ 7436 7449
= 7450 1
+ 7400 7413
+ 7398 7452
+ 7394 7453
+ 7391 7454
+ 7402 7455
+ 7446 7435
+ 7443 7457
+ 7440 7458
+ 7438 7459
+ 7424 7460
= 7461 1
+ 7402 7454
+ 7391 7463
+ 7424 7459
+ 7438 7465
+ 7438 1
= 7466 7467
= 7465 1
+ 7402 7453
+ 7394 7470
+ 7424 7458
+ 7440 7472
+ 7440 1
= 7473 7474
= 7472 1
+ 7402 7452
+ 7398 7477
+ 7424 7457
+ 7443 7479
+ 7443 1
= 7480 7481
+ 7446 1
+ 7424 7483
+ 7424 1
+ 7446 7485
= 7484 7486
* 17 6288
+ 7488 8
+ 7488 1
+ 5 7490
= 7489 7491
all 7492
spec 34 7402 2946
spec 7493 7400 7494
spec 7487 7413 7495
refl 7478
law 7497
subst 7482 7477 7415 7496 7498
+ 7424 7481
+ 7443 7485
= 7500 7501
spec 7493 7398 7494
spec 7502 7452 7503
subst 7476 7478 7416 7499 7504
refl 7471
law 7506
subst 7475 7470 7416 7505 7507
+ 7424 7474
+ 7440 7485
= 7509 7510
spec 7493 7394 7494
spec 7511 7453 7512
subst 7469 7471 7417 7508 7513
refl 7464
law 7515
subst 7468 7463 7417 7514 7516
+ 7424 7467
+ 7438 7485
= 7518 7519
spec 7493 7391 7494
spec 7520 7454 7521
subst 7462 7464 7418 7517 7522
+ 7413 7422
+ 7402 7524
+ 7435 7449
+ 7424 7526
= 7527 7485
= 7526 1
+ 7400 7412
+ 7398 7530
+ 7394 7531
+ 7391 7532
+ 7405 7533
+ 7446 7434
+ 7443 7535
+ 7440 7536
+ 7438 7537
+ 7426 7538
= 7539 1
+ 7405 7532
+ 7391 7541
+ 7426 7537
+ 7438 7543
= 7544 7467
= 7543 1
+ 7405 7531
+ 7394 7547
+ 7426 7536
+ 7440 7549
= 7550 7474
= 7549 1
+ 7405 7530
+ 7398 7553
+ 7426 7535
+ 7443 7555
= 7556 7481
+ 7426 7483
+ 7426 1
+ 7446 7559
= 7558 7560
* 112 7427
* 17 7562
+ 7563 8
+ 7563 1
+ 5 7565
= 7564 7566
all 7567
spec 34 7405 2946
spec 7568 7400 7569
spec 7561 7412 7570
refl 7554
law 7572
subst 7557 7553 7452 7571 7573
+ 7426 7481
+ 7443 7559
= 7575 7576
spec 7568 7398 7569
spec 7577 7530 7578
subst 7552 7554 7453 7574 7579
refl 7548
law 7581
subst 7551 7547 7453 7580 7582
+ 7426 7474
+ 7440 7559
= 7584 7585
spec 7568 7394 7569
spec 7586 7531 7587
subst 7546 7548 7454 7583 7588
refl 7542
law 7590
subst 7545 7541 7454 7589 7591
+ 7426 7467
+ 7438 7559
= 7593 7594
spec 7568 7391 7569
spec 7595 7532 7596
subst 7540 7542 7455 7592 7597
+ 7412 7422
+ 7405 7599
+ 7434 7449
+ 7426 7601
= 7602 7559
= 7601 1
+ 7400 7411
+ 7398 7605
+ 7394 7606
+ 7391 7607
+ 7408 7608
+ 7446 7433
+ 7443 7610
+ 7440 7611
+ 7438 7612
+ 7430 7613
= 7614 1
+ 7408 7607
+ 7391 7616
+ 7430 7612
+ 7438 7618
= 7619 7467
= 7618 1
+ 7408 7606
+ 7394 7622
+ 7430 7611
+ 7440 7624
= 7625 7474
= 7624 1
+ 7408 7605
+ 7398 7628
+ 7430 7610
+ 7443 7630
= 7631 7481
+ 7430 7483
+ 7430 1
+ 7446 7634
= 7633 7635
* 597 765
* 590 7637
* 112 7638
* 17 7639
+ 7640 8
+ 7640 1
+ 5 7642
= 7641 7643
all 7644
spec 34 7408 2946
spec 7645 7400 7646
spec 7636 7411 7647
refl 7629
law 7649
subst 7632 7628 7530 7648 7650
+ 7430 7481
+ 7443 7634
= 7652 7653
spec 7645 7398 7646
spec 7654 7605 7655
subst 7627 7629 7531 7651 7656
refl 7623
law 7658
subst 7626 7622 7531 7657 7659
+ 7430 7474
+ 7440 7634
= 7661 7662
spec 7645 7394 7646
spec 7663 7606 7664
subst 7621 7623 7532 7660 7665
refl 7617
law 7667
subst 7620 7616 7532 7666 7668
+ 7430 7467
+ 7438 7634
= 7670 7671
spec 7645 7391 7646
spec 7672 7607 7673
subst 7615 7617 7533 7669 7674
+ 7411 7422
+ 7408 7676
+ 7433 7449
+ 7430 7678
= 7679 7634
= 7678 1
+ 7411 7421
+ 7391 7682
+ 7433 7448
+ 7438 7684
= 7685 7467
= 7684 1
+ 7411 7420
+ 7394 7688
+ 7433 7447
+ 7440 7690
= 7691 7474
= 7690 1
+ 7411 7400
+ 7398 7694
+ 7433 7446
+ 7443 7696
= 7697 7481
+ 7433 1
+ 1 7433
= 7699 7700
spec 15 7411 2946
spec 7701 7400 7702
refl 7695
law 7704
subst 7698 7694 7605 7703 7705
+ 7433 7481
+ 7443 7699
= 7707 7708
* 590 765
* 112 7710
* 17 7711
+ 7712 8
+ 7712 1
+ 5 7714
= 7713 7715
all 7716
spec 34 7411 2946
spec 7717 7398 7718
spec 7709 7400 7719
subst 7693 7695 7606 7706 7720
refl 7689
law 7722
subst 7692 7688 7606 7721 7723
+ 7433 7474
+ 7440 7699
= 7725 7726
spec 7717 7394 7718
spec 7727 7420 7728
subst 7687 7689 7607 7724 7729
refl 7683
law 7731
subst 7686 7682 7607 7730 7732
+ 7433 7467
+ 7438 7699
= 7734 7735
spec 7717 7391 7718
spec 7736 7421 7737
subst 7681 7683 7608 7733 7738
refl 7677
law 7740
subst 7680 7676 7608 7739 7741
+ 7434 1
+ 7430 7699
= 7743 7744
+ 7640 5
+ 7746 1
= 7747 7641
all 7748
spec 23 7408 2946
spec 7749 7411 7750
spec 7745 7422 7751
subst 7604 7677 7609 7742 7752
subst 7604 7609 7533 7675 7753
refl 7600
law 7755
subst 7603 7599 7533 7754 7756
+ 7435 1
+ 7426 7743
= 7758 7759
+ 7563 5
+ 7761 1
= 7762 7564
all 7763
spec 23 7405 2946
spec 7764 7412 7765
spec 7760 7422 7766
subst 7529 7600 7534 7757 7767
subst 7529 7534 7455 7598 7768
refl 7525
law 7770
subst 7528 7524 7455 7769 7771
+ 7436 1
+ 7424 7758
= 7773 7774
+ 7488 5
+ 7776 1
= 7777 7489
all 7778
spec 23 7402 2946
spec 7779 7413 7780
spec 7775 7422 7781
subst 7451 7525 7456 7772 7782
subst 7451 7456 7418 7523 7783
+ 7414 6222
+ 7436 6229
= 7786 7773
= 6229 1
+ 7391 7400
* 2986 7789
+ 7438 7446
* 5893 7791
= 7792 1
+ 7394 7398
+ 7789 7794
+ 7440 7443
+ 7791 7796
= 7797 1
+ 7400 7794
+ 7391 7799
+ 7446 7796
+ 7438 7801
= 7802 7467
= 7801 1
+ 7400 7398
+ 7394 7805
+ 7446 7443
+ 7440 7807
= 7808 7474
+ 1 7446
= 7483 7810
spec 15 7400 2946
spec 7811 7398 7812
refl 7806
law 7814
subst 7809 7805 7420 7813 7815
+ 7446 7474
+ 7440 7483
= 7817 7818
* 446 765
* 112 7820
* 17 7821
+ 7822 8
+ 7822 1
+ 5 7824
= 7823 7825
all 7826
spec 34 7400 2946
spec 7827 7394 7828
spec 7819 7398 7829
subst 7804 7806 7421 7816 7830
refl 7800
law 7832
subst 7803 7799 7421 7831 7833
+ 7791 1
+ 7438 7483
= 7835 7836
* 17 7392
+ 7838 5
+ 7839 1
+ 7838 8
= 7840 7841
all 7842
spec 23 7391 2946
spec 7843 7400 7844
spec 7837 7794 7845
subst 7798 7800 7422 7834 7846
* 51 7789
* 446 7789
+ 7848 7849
* 51 7791
* 590 7791
+ 7851 7852
= 7853 1
+ 7789 7849
+ 7791 7852
= 7856 7835
= 7852 1
* 446 7391
* 446 7400
+ 7859 7860
* 590 7438
* 590 7446
+ 7862 7863
= 7864 1
+ 7394 7860
+ 7440 7863
= 7867 7474
= 7863 1
* 446 7399
* 1 7870
* 590 7445
* 5 7872
= 7873 59
= 7872 1
* 446 6288
* 5 7876
* 590 7444
* 17 7878
= 7879 70
= 7878 1
* 7392 590
* 7409 1
* 127 6302
= 7883 7884
* 446 5
* 7886 1
* 446 59
= 7887 7888
all 7889
spec 86 112 2946
spec 7890 446 7891
spec 7885 590 7892
* 446 112
* 7894 590
* 590 127
* 7896 597
= 7897 6293
spec 6304 112 6305
refl 7895
law 7900
subst 7898 7894 7392 7899 7901
= 1 7897
* 7896 1
* 127 1
* 590 7905
= 7904 7906
* 597 5
* 7908 1
* 597 59
= 7909 7910
all 7911
spec 86 446 2946
spec 7912 112 7913
spec 7907 590 7914
subst 7903 7895 7876 7915 7901
subst 7881 7895 7882 7902 7916
subst 7881 7882 7396 7893 7917
refl 7877
law 7919
subst 7880 7876 7396 7918 7920
* 5 446
* 7922 6288
* 6248 1
* 17 6302
= 7924 7925
* 148 1
* 112 59
= 7927 7928
all 7929
spec 86 5 2946
spec 7930 446 7931
spec 7926 6288 7932
* 7886 6288
* 6281 7444
* 1 7444
= 7935 7936
spec 6304 5 6305
refl 7934
law 7939
subst 7937 7886 7922 7938 7940
= 1 7935
* 6281 1
* 590 70
= 7943 7944
spec 7912 5 7913
spec 7945 6288 7946
subst 7942 7934 7870 7947 7940
subst 7875 7934 7923 7941 7948
subst 7875 7923 7877 7933 7949
subst 7875 7877 7397 7921 7950
refl 7871
law 7952
subst 7874 7870 7397 7951 7953
* 1 446
* 7955 7399
* 5 590
* 7957 1
* 5 6302
= 7958 7959
spec 86 1 2946
spec 85 446 7961
spec 7960 7399 7962
* 446 1
* 7964 7399
* 590 5
* 7966 7445
* 1 7445
= 7967 7968
spec 6304 1 6305
refl 7965
law 7971
subst 7969 7964 7955 7970 7972
= 1 7967
* 7966 1
* 590 59
= 7975 7976
spec 7912 1 7913
spec 7977 7399 7978
subst 7974 7965 7860 7979 7972
subst 7869 7965 7956 7973 7980
subst 7869 7956 7871 7963 7981
subst 7869 7871 7398 7954 7982
refl 7866
law 7984
subst 7868 7860 7398 7983 7985
+ 1 7863
= 7864 7987
= 7862 1
* 446 7390
* 1 7990
* 590 7437
* 5 7992
= 7993 59
= 7992 1
* 5 7894
* 17 7896
= 7997 70
refl 7996
law 7999
subst 7998 7894 7392 7899 8000
* 7922 112
spec 7926 112 7932
* 7886 112
* 6281 127
* 1 127
= 8005 8006
refl 8004
law 8008
subst 8007 7886 7922 7938 8009
= 1 8005
spec 7945 112 7946
subst 8011 8004 7990 8012 8009
subst 7995 8004 8002 8010 8013
subst 7995 8002 7996 8003 8014
subst 7995 7996 7393 8001 8015
refl 7991
law 8017
subst 7994 7990 7393 8016 8018
* 7955 7390
spec 7960 7390 7962
* 7964 7390
* 7966 7437
* 1 7437
= 8023 8024
refl 8022
law 8026
subst 8025 7964 7955 7970 8027
= 1 8023
spec 7977 7390 7978
subst 8029 8022 7859 8030 8027
subst 7989 8022 8020 8028 8031
subst 7989 8020 7991 8021 8032
subst 7989 7991 7394 8019 8033
refl 7861
law 8035
subst 7988 7859 7394 8034 8036
subst 7865 7866 7794 7986 8037
* 590 7467
+ 7862 6302
= 8039 8040
* 597 8
+ 7908 6292
= 8042 8043
all 8044
spec 74 446 2946
spec 8045 7391 8046
spec 8041 7400 8047
subst 7858 7861 7794 8038 8048
refl 7855
law 8050
subst 7857 7849 7794 8049 8051
+ 1 7852
= 7853 8053
= 7851 1
* 51 7391
* 51 7400
+ 8056 8057
* 51 7438
* 51 7446
+ 8059 8060
= 8061 1
+ 7391 8057
+ 7438 8060
= 8064 7467
spec 56 7400 2946
refl 8063
law 8067
subst 8065 8057 7400 8066 8068
+ 1 8060
= 8061 8070
spec 56 7391 2946
refl 8058
law 8073
subst 8071 8056 7391 8072 8074
subst 8062 8063 7789 8069 8075
* 51 7467
+ 8059 55
= 8077 8078
* 51 8
+ 244 55
= 8080 8081
all 8082
spec 74 51 2946
spec 8083 7391 8084
spec 8079 7400 8085
subst 8055 8058 7789 8076 8086
refl 7850
law 8088
subst 8054 7848 7789 8087 8089
subst 7854 7855 7795 8052 8090
spec 6443 7789 6444
subst 7793 7850 7795 8091 8092
subst 7793 7795 7422 7847 8093
* 2986 6221
* 5893 6228
= 8096 6441
= 6228 1
* 1 7957
+ 64 8099
* 8100 112
* 5 17
* 17 597
* 5 8103
+ 8102 8104
* 8105 127
= 8106 1
* 64 112
* 8099 112
+ 8108 8109
* 8102 127
* 8104 127
+ 8111 8112
= 8113 1
+ 7391 8109
+ 7438 8112
= 8116 7467
= 8112 1
* 7957 112
* 1 8119
* 8103 127
* 5 8121
= 8122 59
= 8121 1
* 5 6283
* 597 127
* 17 8126
= 8127 70
spec 6294 112 6295
refl 8125
law 8130
subst 8128 6283 6288 8129 8131
* 8103 1
* 17 6292
= 8133 8134
spec 7930 590 7931
spec 8135 112 8136
subst 8124 8125 7399 8132 8137
refl 8120
law 8139
subst 8123 8119 7399 8138 8140
* 8104 1
* 5 8133
= 8142 8143
spec 85 7957 7961
spec 8144 112 8145
subst 8118 8120 7400 8141 8146
refl 8115
law 8148
subst 8117 8109 7400 8147 8149
+ 1 8112
= 8113 8151
* 8102 1
* 5 70
= 8153 8154
spec 85 5 7961
spec 8155 112 8156
refl 8110
law 8158
subst 8152 8108 7391 8157 8159
subst 8114 8115 7789 8150 8160
* 8105 1
+ 8153 8142
= 8162 8163
* 17 112
+ 8165 5
* 8166 1
* 8165 1
+ 8168 59
= 8167 8169
all 8170
spec 80 64 2946
spec 8171 8099 8172
spec 8164 112 8173
subst 8107 8110 7789 8161 8174
= 6228 8006
= 6227 1
+ 5 7957
* 8178 1
+ 17 8103
* 8180 5
= 8181 1
+ 59 7958
* 8103 5
+ 69 8184
= 8185 1
+ 64 7958
+ 8102 8184
+ 8102 1
= 8188 8189
= 8184 1
* 5 6303
* 5 597
* 17 8193
= 8194 1
* 64 590
spec 8155 590 8156
* 69 597
= 8198 6293
* 1 17
= 70 8200
spec 66 5 2946
spec 8201 1 8202
refl 1984
law 8204
subst 8199 59 64 8203 8205
= 1 8198
spec 7930 1 7931
spec 84 590 8208
subst 8207 1984 8192 8209 8205
subst 8195 1984 8196 8206 8210
subst 8195 8196 8099 8197 8211
* 17 7908
= 8213 70
spec 6294 1 6295
refl 7959
law 8216
subst 8214 6302 6303 8215 8217
spec 8135 1 8136
subst 8191 7959 8192 8218 8219
subst 8191 8192 8099 8212 8220
refl 8187
law 8222
subst 8190 7958 8099 8221 8223
+ 1 8184
= 8185 8225
refl 8183
law 8227
subst 8226 59 64 8203 8228
subst 8186 8187 8100 8224 8229
* 8180 1
+ 70 8133
= 8231 8232
* 135 1
+ 335 59
= 8234 8235
all 8236
spec 80 5 2946
spec 8237 7957 8238
spec 8233 1 8239
subst 8182 8183 8100 8230 8240
= 6227 64
= 5072 1
* 5893 5
* 5962 17
= 8245 1
+ 244 7966
* 597 17
+ 6260 8248
= 8249 1
+ 5 7966
+ 17 8248
= 8252 25
spec 6294 5 6295
refl 8251
law 8255
subst 8253 7966 7957 8254 8256
+ 1 8248
= 8249 8258
spec 56 5 2946
refl 8247
law 8261
subst 8259 244 5 8260 8262
subst 8250 8251 8178 8257 8263
spec 6477 5 6478
subst 8246 8247 8178 8264 8265
= 5072 8200
refl 1120
law 8268
subst 8267 848 5893 5996 8269
subst 8243 8244 8178 8266 8270
refl 6220
law 8272
subst 8242 1120 8178 8271 8273
subst 8177 8179 8100 8241 8274
subst 8176 6220 8100 8275 7385
subst 8098 8101 7789 8175 8276
refl 8095
law 8278
subst 8097 6221 7789 8277 8279
* 1 6228
= 6229 8281
refl 6222
law 8283
subst 8282 638 2986 3010 8284
subst 7788 8095 7790 8280 8285
subst 7788 7790 7422 8094 8286
refl 7785
law 8288
subst 7787 6222 7422 8287 8289
+ 1 6229
= 6230 8291
= 6226 1
+ 7402 7405
* 5893 8294
+ 7424 7426
* 5962 8296
= 8297 1
+ 8294 7412
+ 8296 1
+ 7424 7559
= 8300 8301
spec 7779 7405 7780
spec 8302 7412 8303
* 51 8294
* 590 8294
+ 8305 8306
* 51 8296
* 597 8296
+ 8308 8309
= 8310 1
+ 8294 8306
+ 8296 8309
= 8313 8300
= 8309 1
+ 7411 7408
spec 7701 7408 7702
* 590 7402
* 590 7405
+ 8318 8319
* 597 7424
* 597 7426
+ 8321 8322
= 8323 1
+ 7411 8319
+ 7433 8322
= 8326 7699
= 8322 1
* 590 7404
* 1 8329
* 597 7425
* 5 8331
= 8332 59
= 8331 1
* 590 7403
* 5 8335
* 597 7395
* 17 8337
= 8338 70
= 8337 1
* 590 446
* 127 8341
* 597 590
* 446 8343
= 8344 7964
spec 6294 446 6295
refl 8342
law 8347
subst 8345 8341 7395 8346 8348
* 7409 446
* 7431 1
* 446 6292
= 8351 8352
all 7977
spec 86 127 2946
spec 8354 590 8355
spec 8353 446 8356
* 7896 446
* 597 446
* 8359 590
= 8360 6303
spec 6294 127 6295
refl 8358
law 8363
subst 8361 7896 7409 8362 8364
= 1 8360
* 8359 1
* 597 7964
= 8367 8368
* 765 5
* 8370 1
* 765 59
= 8371 8372
all 8373
spec 86 590 2946
spec 8374 127 8375
spec 8369 446 8376
subst 8366 8358 8335 8377 8364
subst 8340 8358 8350 8365 8378
subst 8340 8350 8342 8357 8379
subst 8340 8342 7406 8349 8380
refl 8336
law 8382
subst 8339 8335 7406 8381 8383
* 7957 7403
spec 8135 7403 8136
* 7966 7403
* 8248 7395
* 1 7395
= 8388 8389
refl 8387
law 8391
subst 8390 7966 7957 8254 8392
= 1 8388
* 8248 1
* 597 70
= 8395 8396
spec 8374 5 8375
spec 8397 7403 8398
subst 8394 8387 8329 8399 8392
subst 8334 8387 8385 8393 8400
subst 8334 8385 8336 8386 8401
subst 8334 8336 7407 8384 8402
refl 8330
law 8404
subst 8333 8329 7407 8403 8405
* 6303 7404
* 8193 1
* 5 6292
= 8408 8409
spec 85 590 7961
spec 8410 7404 8411
* 6302 7404
* 7908 7425
* 1 7425
= 8414 8415
refl 8413
law 8417
subst 8416 6302 6303 8215 8418
= 1 8414
spec 8374 1 8375
spec 7911 7404 8421
subst 8420 8413 8319 8422 8418
subst 8328 8413 8407 8419 8423
subst 8328 8407 8330 8412 8424
subst 8328 8330 7408 8406 8425
refl 8325
law 8427
subst 8327 8319 7408 8426 8428
+ 1 8322
= 8323 8430
= 8321 1
* 590 7401
* 1 8433
* 597 6247
* 5 8435
= 8436 59
= 8435 1
* 5 7896
* 17 8359
= 8440 70
refl 8439
law 8442
subst 8441 7896 7409 8362 8443
* 7957 127
spec 8135 127 8136
* 7966 127
* 8248 446
= 8448 7955
refl 8447
law 8450
subst 8449 7966 7957 8254 8451
= 1 8448
spec 8397 127 8398
subst 8453 8447 8433 8454 8451
subst 8438 8447 8445 8452 8455
subst 8438 8445 8439 8446 8456
subst 8438 8439 7410 8444 8457
refl 8434
law 8459
subst 8437 8433 7410 8458 8460
* 6303 7401
spec 8410 7401 8411
* 6302 7401
* 7908 6247
* 1 6247
= 8465 8466
refl 8464
law 8468
subst 8467 6302 6303 8215 8469
= 1 8465
spec 7911 7401 8421
subst 8471 8464 8318 8472 8469
subst 8432 8464 8462 8470 8473
subst 8432 8462 8434 8463 8474
subst 8432 8434 7411 8461 8475
refl 8320
law 8477
subst 8431 8318 7411 8476 8478
subst 8324 8325 8316 8429 8479
* 597 7485
+ 8321 6292
= 8481 8482
* 765 8
* 765 1
+ 8370 8485
= 8484 8486
all 8487
spec 74 590 2946
spec 8488 7402 8489
spec 8483 7405 8490
subst 8315 8320 8316 8480 8491
subst 8315 8316 7412 8317 8492
refl 8312
law 8494
subst 8314 8306 7412 8493 8495
+ 1 8309
= 8310 8497
= 8308 1
* 51 7402
* 51 7405
+ 8500 8501
* 51 7424
* 51 7426
+ 8503 8504
= 8505 1
+ 7402 8501
+ 7424 8504
= 8508 7485
spec 56 7405 2946
refl 8507
law 8511
subst 8509 8501 7405 8510 8512
+ 1 8504
= 8505 8514
spec 56 7402 2946
refl 8502
law 8517
subst 8515 8500 7402 8516 8518
subst 8506 8507 8294 8513 8519
* 51 7485
+ 8503 55
= 8521 8522
spec 8083 7402 8084
spec 8523 7405 8524
subst 8499 8502 8294 8520 8525
refl 8307
law 8527
subst 8498 8305 8294 8526 8528
subst 8311 8312 8299 8496 8529
spec 6477 8294 6478
subst 8298 8307 8299 8530 8531
subst 8298 8299 7414 8304 8532
* 5893 6218
* 5962 6225
= 8535 6475
= 6225 1
* 1 7922
+ 64 8538
* 8539 127
* 5 6248
+ 8102 8541
* 8542 446
= 8543 1
* 64 127
* 8538 127
+ 8545 8546
* 8102 446
* 8541 446
+ 8548 8549
= 8550 1
+ 7402 8546
+ 7424 8549
= 8553 7485
= 8549 1
* 7922 127
* 1 8556
* 6248 446
* 5 8558
= 8559 59
= 8558 1
* 446 127
* 5 8562
* 17 8341
= 8564 70
spec 6304 127 6305
refl 8563
law 8567
subst 8565 8562 7403 8566 8568
spec 7926 127 7932
subst 8561 8563 7404 8569 8570
refl 8557
law 8572
subst 8560 8556 7404 8571 8573
* 8541 1
* 5 7924
= 8575 8576
spec 85 7922 7961
spec 8577 127 8578
subst 8555 8557 7405 8574 8579
refl 8552
law 8581
subst 8554 8546 7405 8580 8582
+ 1 8549
= 8550 8584
spec 8155 127 8156
refl 8547
law 8587
subst 8585 8545 7402 8586 8588
subst 8551 8552 8294 8583 8589
* 8542 1
+ 8153 8575
= 8591 8592
spec 8171 8538 8172
spec 8593 127 8594
subst 8544 8547 8294 8590 8595
= 6225 7955
= 6224 1
+ 1 7955
* 5 8599
* 17 8178
= 8601 1
* 5 7955
+ 59 8603
* 17 7957
+ 69 8605
= 8606 1
+ 64 8603
+ 8102 8605
= 8609 8189
= 8605 1
* 64 446
spec 8155 446 8156
* 69 590
= 8614 6303
refl 1373
law 8616
subst 8615 59 64 8203 8617
= 1 8614
spec 84 446 8208
subst 8619 1373 8603 8620 8617
subst 8611 1373 8612 8618 8621
subst 8611 8612 8538 8613 8622
refl 8608
law 8624
subst 8610 8603 8538 8623 8625
+ 1 8605
= 8606 8627
refl 8604
law 8629
subst 8628 59 64 8203 8630
subst 8607 8608 8539 8626 8631
* 112 8
+ 148 335
= 8633 8634
all 8635
spec 74 5 2946
spec 8636 1 8637
spec 72 7955 8638
subst 8602 8604 8539 8632 8639
= 6224 70
= 1120 1
* 2986 1
= 8244 1
+ 55 7964
= 8247 1
+ 1 7964
= 8251 8
refl 8647
law 8649
subst 8648 7964 7955 7970 8650
+ 1 7966
= 8247 8652
spec 56 1 2946
refl 8645
law 8655
subst 8653 55 1 8654 8656
subst 8646 8647 8599 8651 8657
spec 6443 1 6444
subst 8644 8645 8599 8658 8659
= 1120 64
refl 5069
law 8662
subst 8661 638 2986 3010 8663
subst 8642 8643 8599 8660 8664
refl 6217
law 8666
subst 8641 5069 8599 8665 8667
subst 8598 8600 8539 8640 8668
subst 8597 6217 8539 8669 7132
subst 8537 8540 8294 8596 8670
refl 8534
law 8672
subst 8536 6218 8294 8671 8673
* 1 6225
= 6226 8675
refl 6219
law 8677
subst 8676 848 5893 5996 8678
subst 8293 8534 8295 8674 8679
subst 8293 8295 7414 8533 8680
refl 6223
law 8682
subst 8292 6219 7414 8681 8683
subst 6231 7785 7423 8290 8684
subst 6231 7423 7418 7784 8685
subst 7419 6223 7418 8686 8683
* 5 7395
* 1 8688
+ 8689 8099
+ 8538 8690
+ 64 8691
+ 112 127
* 8692 8693
* 17 7427
* 5 8695
+ 8696 8104
+ 8541 8697
+ 8102 8698
+ 127 446
* 8699 8700
= 8701 1
+ 7391 7402
+ 8703 7454
+ 7438 7424
+ 8705 7459
= 8706 1
+ 8705 1
= 8708 7519
spec 7843 7402 7844
spec 8709 7454 8710
subst 8707 7464 7418 7517 8711
* 64 8693
* 8691 8693
+ 8713 8714
* 8102 8700
* 8698 8700
+ 8716 8717
= 8718 1
+ 8703 8714
+ 8705 8717
= 8721 8708
= 8717 1
+ 7394 7405
+ 8724 7531
+ 7440 7426
+ 8726 7536
= 8727 1
+ 8726 1
= 8729 7585
* 112 7431
* 17 8731
+ 8732 5
+ 8733 1
+ 8732 8
= 8734 8735
all 8736
spec 23 7394 2946
spec 8737 7405 8738
spec 8730 7531 8739
subst 8728 7548 7454 7583 8740
* 8538 8693
* 8690 8693
+ 8742 8743
* 8541 8700
* 8697 8700
+ 8745 8746
= 8747 1
+ 8724 8743
+ 8726 8746
= 8750 8729
= 8746 1
+ 7398 7408
+ 8753 7605
+ 7443 7430
+ 8755 7610
= 8756 1
+ 8755 1
= 8758 7653
* 446 7637
* 112 8760
* 17 8761
+ 8762 5
+ 8763 1
+ 8762 8
= 8764 8765
all 8766
spec 23 7398 2946
spec 8767 7408 8768
spec 8759 7605 8769
subst 8757 7629 7531 7651 8770
* 8689 8693
* 8099 8693
+ 8772 8773
* 8696 8700
* 8104 8700
+ 8775 8776
= 8777 1
+ 8753 8773
+ 8755 8776
= 8780 8758
= 8776 1
* 8099 127
+ 8109 8783
* 8104 446
+ 8112 8785
= 8786 1
+ 7400 8783
+ 7446 8785
= 8789 7483
= 8785 1
* 1 8445
* 8103 446
* 5 8793
= 8794 59
= 8793 1
subst 8796 8439 7410 8444 8446
refl 8792
law 8798
subst 8795 8445 7410 8797 8799
spec 8144 127 8145
subst 8791 8792 7411 8800 8801
refl 8788
law 8803
subst 8790 8783 7411 8802 8804
+ 1 8785
= 8786 8806
refl 8784
law 8808
subst 8807 8109 7400 8147 8809
subst 8787 8788 7605 8805 8810
* 8104 128
+ 8112 8142
= 8812 8813
* 112 765
* 17 8815
* 8816 8
* 8816 5
* 8816 1
+ 8818 8819
= 8817 8820
all 8821
spec 74 8099 2946
spec 8822 112 8823
spec 8814 127 8824
subst 8782 8784 7605 8811 8825
refl 8779
law 8827
subst 8781 8773 7605 8826 8828
+ 1 8776
= 8777 8830
= 8775 1
* 8689 112
* 8689 127
+ 8833 8834
* 8696 127
* 8696 446
+ 8836 8837
= 8838 1
+ 7398 8834
+ 7443 8837
= 8841 7481
= 8837 1
* 8688 127
* 1 8844
* 8695 446
* 5 8846
= 8847 59
= 8846 1
* 7395 127
* 5 8850
* 7427 446
* 17 8852
= 8853 70
= 8852 1
* 446 7409
* 590 7431
= 8857 1
* 7403 590
* 7395 1
* 446 6302
= 8860 8861
spec 8354 446 8355
spec 8862 590 8863
* 8562 590
* 8341 597
= 8866 6293
refl 8865
law 8868
subst 8867 8562 7403 8566 8869
= 1 8866
* 8341 1
* 590 7964
= 8872 8873
spec 7912 127 7913
spec 8874 590 8875
subst 8871 8865 8856 8876 8869
subst 8858 8865 8859 8870 8877
subst 8858 8859 7406 8864 8878
* 446 7896
* 590 8359
= 8881 6302
refl 8880
law 8883
subst 8882 7896 7409 8362 8884
* 7427 1
* 590 6292
= 8886 8887
spec 7912 590 7913
spec 8888 127 8889
subst 8855 8880 8856 8885 8890
subst 8855 8856 7406 8879 8891
refl 8851
law 8893
subst 8854 8850 7406 8892 8894
* 8695 1
* 17 8886
= 8896 8897
spec 7930 7395 7931
spec 8898 127 8899
subst 8849 8851 7407 8895 8900
refl 8845
law 8902
subst 8848 8844 7407 8901 8903
* 8696 1
* 5 8896
= 8905 8906
spec 85 8688 7961
spec 8907 127 8908
subst 8843 8845 7408 8904 8909
refl 8840
law 8911
subst 8842 8834 7408 8910 8912
+ 1 8837
= 8838 8914
= 8836 1
* 8688 112
* 1 8917
* 8695 127
* 5 8919
= 8920 59
= 8919 1
* 7395 112
* 5 8923
* 7427 127
* 17 8925
= 8926 70
= 8925 1
* 446 6283
* 590 8126
= 8930 6302
refl 8929
law 8932
subst 8931 6283 6288 8129 8933
spec 8888 112 8889
subst 8928 8929 7876 8934 8935
subst 8928 7876 7396 7918 8936
refl 8924
law 8938
subst 8927 8923 7396 8937 8939
spec 8898 112 8899
subst 8922 8924 7397 8940 8941
refl 8918
law 8943
subst 8921 8917 7397 8942 8944
spec 8907 112 8908
subst 8916 8918 7398 8945 8946
refl 8835
law 8948
subst 8915 8833 7398 8947 8949
subst 8839 8840 8753 8913 8950
* 8696 128
+ 8836 8905
= 8952 8953
* 112 7637
* 17 8955
* 8956 8
* 8956 5
* 8956 1
+ 8958 8959
= 8957 8960
all 8961
spec 74 8689 2946
spec 8962 112 8963
spec 8954 127 8964
subst 8832 8835 8753 8951 8965
refl 8774
law 8967
subst 8831 8772 8753 8966 8968
subst 8778 8779 8754 8829 8969
* 8697 1
+ 8905 8142
= 8971 8972
+ 8956 5
* 8974 1
+ 8959 59
= 8975 8976
all 8977
spec 80 8689 2946
spec 8978 8099 8979
spec 8973 8693 8980
subst 8752 8774 8754 8970 8981
subst 8752 8754 7531 8771 8982
refl 8749
law 8984
subst 8751 8743 7531 8983 8985
+ 1 8746
= 8747 8987
= 8745 1
* 8538 112
+ 8990 8546
* 8541 127
+ 8992 8549
= 8993 1
+ 7394 8546
+ 7440 8549
= 8996 7474
refl 8995
law 8998
subst 8997 8546 7405 8580 8999
= 8993 8584
= 8992 1
* 1 8002
* 6248 127
* 5 9004
= 9005 59
= 9004 1
subst 9007 7996 7393 8001 8003
refl 9003
law 9009
subst 9006 8002 7393 9008 9010
spec 8577 112 8578
subst 9002 9003 7394 9011 9012
refl 8991
law 9014
subst 9001 8990 7394 9013 9015
subst 8994 8995 8724 9000 9016
* 8541 128
+ 8992 8575
= 9018 9019
* 17 6368
* 9021 8
* 9021 5
* 9021 1
+ 9023 9024
= 9022 9025
all 9026
spec 74 8538 2946
spec 9027 112 9028
spec 9020 127 9029
subst 8989 8991 8724 9017 9030
refl 8744
law 9032
subst 8988 8742 8724 9031 9033
subst 8748 8749 8725 8986 9034
* 8698 1
+ 8575 8971
= 9036 9037
+ 9021 5
* 9039 1
+ 9024 59
= 9040 9041
all 9042
spec 80 8538 2946
spec 9043 8690 9044
spec 9038 8693 9045
subst 8723 8744 8725 9035 9046
subst 8723 8725 7454 8741 9047
refl 8720
law 9049
subst 8722 8714 7454 9048 9050
+ 1 8717
= 8718 9052
= 8716 1
+ 8108 8545
+ 8111 8548
= 9056 1
+ 7391 8545
+ 7438 8548
= 9059 7467
refl 9058
law 9061
subst 9060 8545 7402 8586 9062
+ 1 8548
= 9056 9064
refl 9055
law 9066
subst 9065 8108 7391 8157 9067
subst 9057 9058 8703 9063 9068
* 8102 128
+ 8111 8153
= 9070 9071
* 8165 8
* 8165 5
+ 9074 8168
= 9073 9075
all 9076
spec 74 64 2946
spec 9077 112 9078
spec 9072 127 9079
subst 9054 9055 8703 9069 9080
refl 8715
law 9082
subst 9053 8713 8703 9081 9083
subst 8719 8720 8704 9051 9084
* 8699 1
+ 8153 9036
= 9086 9087
spec 8171 8691 8172
spec 9088 8693 9089
subst 8702 8715 8704 9085 9090
subst 8702 8704 7418 8712 9091
* 8692 1696
* 8699 1655
= 9094 9086
+ 1 446
= 2441 9096
spec 15 127 2946
spec 9097 112 9098
refl 9093
law 9100
subst 9095 1696 8693 9099 9101
* 1 1655
= 6215 9103
= 6214 1
* 8178 8599
* 8180 8178
= 9107 1
+ 8539 8690
+ 8542 1
+ 8541 1
+ 8102 9111
= 9110 9112
+ 8166 1
+ 8165 8
= 9114 9115
all 9116
spec 23 64 2946
spec 9117 8538 9118
spec 9113 8690 9119
* 7957 8599
+ 8600 9121
* 8103 8178
+ 8601 9123
= 9124 1
+ 8539 9121
+ 8542 9123
= 9127 9110
= 9123 1
+ 8099 8689
+ 8104 1
+ 1 8104
= 9131 9132
spec 15 8099 2946
spec 9133 8689 9134
* 7957 7955
+ 7958 9136
* 8103 7957
+ 8184 9138
= 9139 1
+ 8099 9136
+ 8104 9138
= 9142 9131
= 9138 1
* 5 8389
* 5 7427
* 17 9146
= 9147 1
* 64 7395
spec 8155 7395 8156
* 59 7395
* 69 7427
* 1 7427
= 9152 9153
refl 9151
law 9155
subst 9154 59 64 8203 9156
= 1 9152
spec 84 7395 8208
subst 9158 9151 9145 9159 9156
subst 9148 9151 9149 9157 9160
subst 9148 9149 8689 9150 9161
* 590 7955
* 5 9163
* 597 7957
* 17 9165
= 9166 70
= 9165 1
* 1 8341
* 5 8343
= 9170 59
refl 9169
law 9172
subst 9171 8341 7395 8346 9173
* 6303 446
spec 8410 446 8411
* 6302 446
* 7908 590
= 9178 6303
refl 9177
law 9180
subst 9179 6302 6303 8215 9181
= 1 9178
spec 7911 446 8421
subst 9183 9177 9163 9184 9181
subst 9168 9177 9175 9182 9185
subst 9168 9175 9169 9176 9186
subst 9168 9169 8389 9174 9187
refl 9164
law 9189
subst 9167 9163 8389 9188 9190
spec 8135 7955 8136
subst 9144 9164 9145 9191 9192
subst 9144 9145 8689 9162 9193
refl 9141
law 9195
subst 9143 9136 8689 9194 9196
+ 1 9138
= 9139 9198
refl 9137
law 9200
subst 9199 7958 8099 8221 9201
subst 9140 9141 9130 9197 9202
* 8103 8
+ 8184 8133
= 9204 9205
* 8815 8
* 8815 5
* 8815 1
+ 9208 9209
= 9207 9210
all 9211
spec 74 7957 2946
spec 9212 1 9213
spec 9206 7955 9214
subst 9129 9137 9130 9203 9215
subst 9129 9130 8690 9135 9216
refl 9126
law 9218
subst 9128 9121 8690 9217 9219
+ 1 9123
= 9124 9221
refl 9122
law 9223
subst 9222 8600 8539 8640 9224
subst 9125 9126 9109 9220 9225
spec 8233 8599 8239
subst 9108 9122 9109 9226 9227
subst 9108 9109 8692 9120 9228
* 8178 5069
* 8180 1120
= 9231 8231
refl 9230
law 9233
subst 9232 5069 8599 8665 9234
* 1 1120
= 6214 9236
refl 5070
law 9238
subst 9237 1120 8178 8271 9239
subst 9105 9230 9106 9235 9240
subst 9105 9106 8692 9229 9241
refl 5071
law 9243
subst 9104 5070 8692 9242 9244
subst 6216 9093 8694 9102 9245
subst 6216 8694 7418 9092 9246
subst 6216 7418 6223 8687 9247
subst 6216 6223 5072 7389 9248
mp 5073 6213 9249
mp 5068 2946 9250
intro 9251
gen 9252
mp 4975 4976 9253
intro 9254
dne 9255
mp 5035 2946 9256
intro 9257
gen 9258
mp 4975 4976 9259
intro 9260
dne 9261
mp 5001 2946 9262
intro 9263
gen 9264
mp 4975 4976 9265
intro 9266
dne 9267
intro 9268
intro 9269
intro 9270
gen 9271
gen 9272
gen 9273
gen 9274
gen 9275
mp 1693 4949 9276
intro 9277
spec 181 590 2946
= 3854 5
imp 9280 89
all 9281
imp 9282 89
= 2435 5
imp 9284 89
all 9285
imp 9286 89
imp 9283 9287
imp 3852 9288
= 2666 17
imp 9290 89
all 9291
imp 9292 89
= 2666 5
imp 9294 89
all 9295
imp 9296 89
imp 108 9297
imp 9293 9298
all 9299
spec 125 848 2946
spec 9300 446 9301
spec 9289 590 9302
mp 1027 9303 2946
spec 1032 112 2946
mp 1178 9305 2946
intro 9306
mp 1034 9304 9307
mp 4836 9279 9308
intro 9309
dne 9310
intro 9311
mp 1029 2946 9312
+ 765 590
= 9314 798
imp 6181 2161
imp 9316 89
imp 9317 89
imp 2505 9318
imp 9319 89
imp 9320 89
imp 2057 9321
imp 9322 89
imp 9323 89
imp 9315 9324
imp 9325 89
imp 9326 89
all 9327
imp 9328 89
imp 9329 89
all 9330
imp 9331 89
imp 9332 89
all 9333
imp 9334 89
spec 1170 112 2946
+ 597 446
= 9337 765
= 1023 1468
imp 9339 89
all 9340
imp 9341 89
+ 1473 597
= 17 9343
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
imp 9342 9348
imp 9349 89
imp 9350 89
imp 1465 9351
imp 9352 89
imp 9353 89
imp 258 9354
imp 9355 89
imp 9356 89
all 9357
imp 9358 89
imp 9359 89
all 9360
imp 9361 89
imp 6706 89
imp 4973 9363
imp 9364 89
imp 9365 89
imp 1517 9366
imp 9367 89
imp 9368 89
imp 9362 9369
imp 9370 89
imp 9371 89
imp 9338 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
spec 9333 17 2946
= 3441 597
= 2023 1323
imp 9383 89
all 9384
imp 9385 89
+ 1328 590
= 17 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9386 9392
imp 9393 89
imp 9394 89
imp 1320 9395
imp 9396 89
imp 9397 89
imp 258 9398
imp 9399 89
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
= 740 1706
imp 9407 89
all 9408
imp 9409 89
+ 1711 112
= 17 9411
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 9410 9416
imp 9417 89
imp 9418 89
imp 1704 9419
imp 9420 89
imp 9421 89
imp 258 9422
imp 9423 89
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 6607 89
imp 9430 9431
imp 9432 89
imp 9433 89
imp 1214 9434
imp 9435 89
imp 9436 89
imp 9406 9437
imp 9438 89
imp 9439 89
imp 9382 9440
imp 9441 89
imp 9442 89
all 9443
imp 9444 89
spec 9378 5 2946
spec 9443 1 2946
mp 1178 2946 2946
mp 1214 2946 2946
mp 1249 2946 2946
mp 1146 2946 2946
mp 1251 9451 2946
intro 9452
mp 1271 9450 9453
intro 9454
mp 1274 9449 9455
intro 9456
mp 1277 9448 9457
intro 9458
mp 1280 9447 9459
intro 9460
mp 9445 9446 9461
intro 9462
mp 9380 9381 9463
intro 9464
mp 9335 9336 9465
intro 9466
intro 9467
mp 1173 9313 9468
intro 9469
intro 9470
intro 9471
intro 9472
intro 9473
intro 9474
gen 9475
gen 9476
gen 9477
gen 9478
gen 9479
gen 9480
gen 9481
mp 1445 9278 9482
intro 9483
= 127 112
imp 1146 89
all 9486
spec 892 17 2946
= 446 127
= 69 193
imp 9490 89
all 9491
= 59 0
imp 9493 89
spec 198 59 2946
= 0 59
= 0 1
imp 9497 89
imp 326 9498
spec 189 0 2946
spec 9499 59 9500
= 313 148
imp 9502 89
all 9503
imp 9504 89
imp 326 9505
imp 571 9506
spec 333 5 2946
spec 9507 1 9508
imp 6125 326
spec 991 590 2946
spec 9510 5 9511
mp 1372 9512 2946
mp 322 9509 9513
imp 9430 326
spec 991 112 2946
spec 9515 1 9516
mp 1146 9517 2946
mp 326 9514 9518
mp 330 9501 9519
= 1 69
refl 59
law 9522
subst 9521 59 0 2946 9523
mp 9496 9520 9524
intro 9525
mp 9494 9495 9526
= 590 446
* 590 193
* 446 193
= 9529 9530
* 597 193
= 9532 9529
= 597 590
imp 9533 9534
* 765 193
= 9536 221
= 765 5
imp 9537 9538
all 9539
spec 229 590 2946
spec 9540 446 9541
spec 9535 1 9542
= 6292 6302
* 597 430
= 9545 1
* 446 69
* 430 597
= 9548 1
= 127 1
* 69 446
* 430 590
= 9552 1
* 590 430
= 1 9554
= 9554 1
* 446 8102
* 590 8165
= 9558 1
* 5 6280
* 17 6283
= 9561 70
refl 9560
law 9563
subst 9562 6280 6247 6306 9564
* 7922 17
spec 7926 17 7932
* 7886 17
* 6281 112
= 9569 6358
refl 9568
law 9571
subst 9570 7886 7922 7938 9572
= 1 9569
spec 7945 17 7946
subst 9574 9568 9557 9575 9572
subst 9559 9568 9566 9573 9576
subst 9559 9566 9560 9567 9577
subst 9559 9560 7424 9565 9578
= 9554 6302
= 335 6358
spec 66 17 2946
spec 9581 5 9582
refl 9547
law 9584
subst 9580 69 8102 9583 9585
subst 9556 9557 7424 9579 9586
subst 9555 9547 7424 9587 9585
* 17 335
= 8168 9589
spec 7930 17 7931
spec 9590 446 9591
= 9552 6303
refl 9551
law 9594
subst 9593 69 8102 9583 9595
subst 9553 8548 7424 9592 9596
subst 9553 7424 9547 9588 9597
= 1 9552
= 3809 765
+ 765 446
= 9601 798
* 335 590
= 9603 127
imp 4973 9604
imp 6605 9605
imp 6705 9606
imp 9602 9607
imp 6679 9608
+ 798 590
= 9610 1036
= 2435 1050
imp 9612 89
all 9613
imp 9614 89
+ 1055 765
= 17 9616
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
imp 9615 9621
imp 9622 89
imp 9623 89
imp 1045 9624
imp 9625 89
imp 9626 89
imp 258 9627
imp 9628 89
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
all 9633
imp 9634 89
= 2159 446
imp 6181 9636
imp 1112 9637
imp 9635 9638
imp 9611 9639
imp 6813 9640
all 9641
+ 1036 597
= 9643 1179
imp 6125 1148
imp 3884 9645
imp 2481 9646
imp 9644 9647
imp 6923 9648
all 9649
all 9650
= 798 0
imp 6936 9652
* 59 1047
= 9654 17
imp 9655 89
imp 1146 9656
imp 9657 89
imp 9658 89
imp 7002 9659
imp 9660 89
imp 9661 89
imp 6978 9662
imp 9663 89
imp 9664 89
imp 6944 9665
imp 9666 89
imp 9667 89
all 9668
imp 9669 89
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
all 9674
imp 9675 89
imp 9676 89
all 9677
imp 9678 89
imp 6942 9679
imp 9680 89
imp 9653 9681
imp 9682 89
imp 1146 2406
imp 6555 9684
imp 2710 9685
imp 6531 9686
imp 9683 9687
all 9688
all 9689
all 9690
= 7035 1047
imp 9692 89
all 9693
imp 9694 89
imp 9695 1028
+ 1047 1
= 9697 1076
imp 9698 89
all 9699
imp 9700 89
+ 2344 112
= 9702 2581
= 637 6953
imp 9704 89
all 9705
imp 9706 89
+ 6958 127
= 17 9708
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
imp 6951 9716
imp 9717 89
imp 9718 89
imp 258 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 1152
imp 9728 89
imp 9729 89
imp 7079 9730
imp 9731 89
imp 9732 89
imp 9703 9733
imp 9734 89
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
all 9739
imp 9740 89
imp 9741 89
all 9742
imp 9743 89
imp 9744 89
all 9745
imp 9746 89
imp 9701 9747
imp 9748 89
imp 9696 9749
imp 9750 89
imp 6649 1252
imp 2887 9752
imp 6625 9753
imp 9751 9754
all 9755
all 9756
all 9757
all 9758
+ 2201 1
= 9760 590
imp 9761 89
all 9762
imp 9763 89
imp 9764 1028
= 1030 1038
imp 9766 89
all 9767
imp 9768 89
= 1035 2785
v n23
= 169 9771
imp 9772 89
all 9773
imp 9774 89
imp 9775 297
all 9776
all 9777
* 5688 5
s 9779
= 1046 9780
imp 9781 89
all 9782
imp 9783 89
* 1 9780
+ 9785 446
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9784 9791
imp 9792 89
imp 9793 89
imp 9778 9794
imp 9795 89
imp 9796 89
imp 258 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
imp 9805 1155
imp 9806 89
imp 9807 89
imp 9770 9808
imp 9809 89
imp 9810 89
all 9811
imp 9812 89
imp 9813 89
all 9814
imp 9815 89
imp 9816 89
all 9817
imp 9818 89
imp 9819 89
all 9820
imp 9821 89
imp 9769 9822
imp 9823 89
imp 9765 9824
imp 9825 89
= 1177 1076
imp 6759 1253
imp 9827 9828
imp 9826 9829
all 9830
all 9831
all 9832
all 9833
all 9834
spec 1262 765 2946
spec 9835 597 9836
spec 9759 446 9837
spec 9691 127 9838
spec 9651 112 9839
spec 9642 17 9840
spec 9609 5 9841
mp 6579 9842 2946
mp 9600 9843 2946
mp 6605 9844 2946
mp 1348 9845 2946
mp 1755 9846 2946
subst 9599 9551 112 9847 9595
subst 9550 9551 9547 9598 9848
imp 6524 6617
imp 6555 6655
imp 9851 89
imp 9852 89
imp 2710 9853
imp 9854 89
imp 9855 89
imp 6531 9856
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
imp 9867 89
all 9868
imp 9869 89
imp 6529 9870
imp 9871 89
imp 9850 9872
imp 9873 89
imp 6616 6717
imp 6649 6789
imp 9876 89
imp 9877 89
imp 2887 9878
imp 9879 89
imp 9880 89
imp 6625 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
all 9887
imp 9888 89
imp 9889 89
all 9890
imp 9891 89
imp 9892 89
all 9893
imp 9894 89
imp 6623 9895
imp 9896 89
imp 9875 9897
imp 9898 89
* 335 597
= 9900 127
imp 4973 9901
imp 6605 9902
imp 6705 9903
imp 9602 9904
imp 9899 9905
imp 6716 6827
imp 6783 6899
imp 9908 89
imp 9909 89
imp 6759 9910
imp 9911 89
imp 9912 89
imp 6725 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
all 9925
imp 9926 89
imp 6723 9927
imp 9928 89
imp 9907 9929
imp 9930 89
= 1147 446
imp 6181 9932
imp 1112 9933
imp 9635 9934
imp 9611 9935
imp 9931 9936
all 9937
imp 6826 9652
imp 6893 9659
imp 9940 89
imp 9941 89
imp 6869 9942
imp 9943 89
imp 9944 89
imp 6835 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 6833 9959
imp 9960 89
imp 9939 9961
imp 9962 89
imp 6125 2406
imp 3884 9964
imp 2481 9965
imp 9644 9966
imp 9963 9967
all 9968
all 9969
= 1036 0
imp 6936 9971
* 59 1076
= 9973 17
imp 9974 89
imp 1146 9975
imp 9976 89
imp 9977 89
imp 7002 9978
imp 9979 89
imp 9980 89
imp 6978 9981
imp 9982 89
imp 9983 89
imp 6944 9984
imp 9985 89
imp 9986 89
all 9987
imp 9988 89
imp 9989 89
all 9990
imp 9991 89
imp 9992 89
all 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 6942 9998
imp 9999 89
imp 9972 10000
imp 10001 89
imp 1146 6651
imp 6555 10003
imp 2710 10004
imp 6531 10005
imp 10002 10006
all 10007
all 10008
all 10009
spec 9759 590 9837
spec 10010 127 10011
spec 9970 112 10012
spec 9938 17 10013
spec 9906 5 10014
mp 9874 10015 2946
mp 9600 10016 2946
mp 6605 10017 2946
mp 1348 10018 2946
mp 1755 10019 2946
subst 9549 112 9547 9849 10020
= 1 9548
* 8102 590
spec 9590 590 9591
= 9548 6293
refl 8614
law 10026
subst 10025 69 8102 9583 10027
subst 9549 10023 8541 10024 10028
subst 10022 8614 8541 10029 10027
* 590 8102
* 597 8165
= 10032 1
* 5 6281
* 17 6284
= 10035 70
refl 10034
law 10037
subst 10036 6281 6248 6296 10038
* 7957 17
spec 8135 17 8136
* 7966 17
* 8248 112
= 10043 6358
refl 10042
law 10045
subst 10044 7966 7957 8254 10046
= 1 10043
spec 8397 17 8398
subst 10048 10042 10031 10049 10046
subst 10033 10042 10040 10047 10050
subst 10033 10040 10034 10041 10051
subst 10033 10034 8541 10039 10052
= 9545 6292
* 590 69
refl 10055
law 10056
subst 10054 69 8102 9583 10057
subst 9546 10031 8541 10053 10058
subst 9546 8541 8614 10030 10059
subst 9546 8614 9547 10021 10060
subst 9544 69 193 2946 10061
mp 9531 9543 10062
mp 9528 2946 10063
intro 10064
gen 10065
mp 9492 9527 10066
intro 10067
dne 10068
mp 9489 2946 10069
intro 10070
gen 10071
mp 9487 9488 10072
intro 10073
dne 10074
mp 9485 2946 10075
intro 10076
gen 10077
mp 4975 4976 10078
intro 10079
dne 10080
mp 3670 2946 10081
intro 10082
gen 10083
mp 4975 4976 10084
intro 10085
dne 10086
mp 37 2946 10087
intro 10088
gen 10089
mp 1310 3691 10090
intro 10091
dne 10092
mp 104 2946 10093
intro 10094
spec 4506 1 4507
mp 1305 10096 2946
mp 1427 10097 2946
subst 4387 1 0 10098 4436
subst 4260 0 1 10099 4510
mp 104 2946 10100
intro 10101
mp 3669 10095 10102
intro 10103
dne 10104
intro 10105
intro 10106
gen 10107
gen 10108
gen 10109
gen 10110
mp 1433 9484 10111
intro 10112
mp 1268 2946 2946
intro 10114
intro 10115
mp 1295 2946 10116
intro 10117
dne 10118
mp 1267 10119 2946
intro 10120
intro 10121
gen 10122
gen 10123
gen 10124
mp 1301 10113 10125
intro 10126
mp 1173 2946 2946
intro 10128
intro 10129
mp 1175 2946 10130
intro 10131
dne 10132
mp 1034 10133 9307
= 9551 112
= 9552 127
* 127 112
* 10137 597
= 10138 446
* 8562 765
= 10140 590
* 8341 798
= 10142 1
= 1 597
= 2666 1050
imp 10145 89
all 10146
imp 10147 89
+ 1055 798
= 17 10149
imp 10150 89
all 10151
imp 10152 89
imp 10153 89
imp 10148 10154
imp 10155 89
imp 10156 89
imp 1045 10157
imp 10158 89
imp 10159 89
imp 258 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 10165 89
all 10166
imp 10167 89
= 2843 2456
imp 10169 89
all 10170
imp 10171 89
+ 2461 1036
= 17 10173
imp 10174 89
all 10175
imp 10176 89
imp 10177 89
imp 10172 10178
imp 10179 89
imp 10180 89
imp 2454 10181
imp 10182 89
imp 10183 89
imp 258 10184
imp 10185 89
imp 10186 89
all 10187
imp 10188 89
imp 10189 89
all 10190
imp 10191 89
= 740 2456
imp 10193 89
all 10194
imp 10195 89
+ 2461 112
= 17 10197
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
imp 10196 10202
imp 10203 89
imp 10204 89
imp 2454 10205
imp 10206 89
imp 10207 89
imp 258 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
imp 10213 89
all 10214
imp 10215 89
= 597 1
imp 10216 10217
imp 10192 10218
= 740 2685
imp 10220 89
all 10221
imp 10222 89
+ 2690 112
= 17 10224
imp 10225 89
all 10226
imp 10227 89
imp 10228 89
imp 10223 10229
imp 10230 89
imp 10231 89
imp 2683 10232
imp 10233 89
imp 10234 89
imp 258 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 104
imp 6649 10244
all 10245
spec 1020 1036 2946
spec 10246 590 10247
spec 10219 17 10248
mp 10168 10249 2946
mp 1075 10250 2946
refl 590
law 10252
subst 10144 590 17 10251 10253
* 7955 798
= 10255 112
= 1 590
= 2435 1087
imp 10258 89
all 10259
imp 10260 89
+ 1092 765
= 17 10262
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
imp 10261 10267
imp 10268 89
imp 10269 89
imp 1083 10270
imp 10271 89
imp 10272 89
imp 258 10273
imp 10274 89
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
= 740 1050
imp 10282 89
all 10283
imp 10284 89
+ 1055 112
= 17 10286
imp 10287 89
all 10288
imp 10289 89
imp 10290 89
imp 10285 10291
imp 10292 89
imp 10293 89
imp 1045 10294
imp 10295 89
imp 10296 89
imp 258 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
= 590 1
imp 10305 10306
imp 10168 10307
imp 10216 104
imp 6555 10309
all 10310
spec 1020 798 2946
spec 10311 446 10312
spec 10308 5 10313
mp 10281 10314 2946
mp 1112 10315 2946
refl 446
law 10317
subst 10257 446 5 10316 10318
* 70 798
= 10320 112
= 1 446
= 1023 1323
imp 10323 89
all 10324
imp 10325 89
+ 1328 597
= 17 10327
imp 10328 89
all 10329
imp 10330 89
imp 10331 89
imp 10326 10332
imp 10333 89
imp 10334 89
imp 1320 10335
imp 10336 89
imp 10337 89
imp 258 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
imp 10343 89
all 10344
imp 10345 89
= 2435 1468
imp 10347 89
all 10348
imp 10349 89
+ 1473 765
= 17 10351
imp 10352 89
all 10353
imp 10354 89
imp 10355 89
imp 10350 10356
imp 10357 89
imp 10358 89
imp 1465 10359
imp 10360 89
imp 10361 89
imp 258 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
= 446 1
imp 6069 10371
imp 10370 10372
= 740 1087
imp 10374 89
all 10375
imp 10376 89
+ 1092 112
= 17 10378
imp 10379 89
all 10380
imp 10381 89
imp 10382 89
imp 10377 10383
imp 10384 89
imp 10385 89
imp 1083 10386
imp 10387 89
imp 10388 89
imp 258 10389
imp 10390 89
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 10397 104
imp 1112 10398
all 10399
spec 1020 597 2946
spec 10400 127 10401
spec 10373 1 10402
mp 10346 10403 2946
imp 589 297
all 10405
all 10406
* 380 5
s 10408
= 637 10409
imp 10410 89
all 10411
imp 10412 89
* 1 10409
+ 10414 127
= 17 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10413 10420
imp 10421 89
imp 10422 89
imp 10407 10423
imp 10424 89
imp 10425 89
imp 258 10426
imp 10427 89
imp 10428 89
all 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
+ 798 597
= 1035 10435
+ 1 127
+ 1 765
= 10437 10438
= 127 765
imp 10439 10440
= 9096 13
= 446 5
imp 10442 10443
all 10444
spec 46 112 2946
spec 10445 597 10446
spec 10441 798 10447
+ 1036 127
= 10449 1
+ 1036 765
= 1 10451
refl 10435
law 10453
subst 10452 10435 1036 2946 10454
subst 10450 1036 10435 10455 2946
mp 10436 10448 10456
subst 10434 112 597 10457 2946
mp 6125 10404 10458
refl 127
law 10460
subst 10322 127 1 10459 10461
subst 10321 1 127 10462 2946
subst 10256 5 446 10319 10463
subst 10143 17 590 10254 10464
intro 10465
mp 1148 2946 2946
intro 10467
intro 10468
mp 1150 2946 10469
intro 10470
dne 10471
mp 1148 10466 10472
intro 10473
intro 9451
intro 10475
mp 1150 2946 10476
intro 10477
dne 10478
mp 1146 10474 10479
intro 10480
mp 1151 2946 2946
intro 10482
intro 10483
mp 1153 2946 10484
intro 10485
dne 10486
mp 1151 10481 10487
intro 10488
mp 1112 2946 2946
intro 10490
intro 10491
mp 1153 2946 10492
intro 10493
dne 10494
mp 1112 10489 10495
intro 10496
mp 1154 2946 2946
intro 10498
intro 10499
mp 1156 2946 10500
intro 10501
dne 10502
mp 1154 10497 10503
intro 10504
mp 1075 2946 2946
intro 10506
intro 10507
mp 1156 2946 10508
intro 10509
dne 10510
mp 1075 10505 10511
intro 10512
mp 1157 2946 2946
intro 10514
intro 10515
mp 1159 2946 10516
intro 10517
dne 10518
mp 1157 10513 10519
intro 10520
mp 1037 2946 2946
intro 10522
intro 10523
mp 1159 2946 10524
intro 10525
dne 10526
mp 1037 10521 10527
intro 10528
mp 1160 10529 2946
mp 10141 2946 10530
intro 10531
gen 10532
mp 1162 2946 10533
intro 10534
dne 10535
mp 10139 2946 10536
intro 10537
gen 10538
mp 1165 2946 10539
intro 10540
dne 10541
mp 10136 2946 10542
intro 10543
gen 10544
mp 1168 2946 10545
intro 10546
dne 10547
mp 10135 2946 10548
intro 10549
gen 10550
mp 1171 10134 10551
intro 10552
dne 10553
intro 10554
intro 10555
intro 10556
intro 10557
intro 10558
gen 10559
gen 10560
gen 10561
gen 10562
gen 10563
gen 10564
gen 10565
mp 1263 10127 10566
intro 10567
= 169 1022
imp 10569 89
all 10570
imp 10571 89
imp 10572 297
all 10573
all 10574
* 1612 5
s 10576
= 637 10577
imp 10578 89
all 10579
imp 10580 89
* 1 10577
+ 10582 127
= 17 10583
imp 10584 89
all 10585
imp 10586 89
imp 10587 89
imp 10581 10588
imp 10589 89
imp 10590 89
imp 10575 10591
imp 10592 89
imp 10593 89
imp 258 10594
imp 10595 89
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
all 10600
imp 10601 89
= 740 10577
imp 10603 89
all 10604
imp 10605 89
+ 10582 112
= 17 10607
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
imp 10606 10612
imp 10613 89
imp 10614 89
imp 10575 10615
imp 10616 89
imp 10617 89
imp 258 10618
imp 10619 89
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
all 10624
imp 10625 89
imp 10626 104
imp 10602 10627
all 10628
all 10629
imp 1020 10630
all 10631
= 637 245
imp 10633 89
all 10634
imp 10635 89
+ 250 127
= 17 10637
imp 10638 89
all 10639
imp 10640 89
imp 10641 89
imp 10636 10642
imp 10643 89
imp 10644 89
imp 300 10645
imp 10646 89
imp 10647 89
imp 258 10648
imp 10649 89
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
all 10654
imp 10655 89
imp 917 104
imp 10656 10657
all 10658
all 10659
ind 1020
spec 919 1 2946
mp 917 10662 2946
subst 4387 1 51 10663 4436
spec 919 5 2946
mp 10656 10665 2946
subst 4260 51 1 10664 10666
intro 10667
intro 10668
gen 10669
gen 10670
mp 10660 10661 10671
= 17 385
imp 10673 89
imp 1146 10674
imp 10675 89
imp 10676 89
all 10677
= 169 1222
imp 10679 89
all 10680
imp 10681 89
imp 10682 297
all 10683
all 10684
* 2110 5
s 10686
= 740 10687
imp 10688 89
all 10689
imp 10690 89
* 1 10687
+ 10692 112
= 17 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10691 10698
imp 10699 89
imp 10700 89
imp 10685 10701
imp 10702 89
imp 10703 89
imp 258 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
= 5 646
imp 10713 89
imp 9430 10714
imp 10715 89
imp 10716 89
all 10717
imp 10718 89
imp 10712 10719
spec 988 17 2946
spec 10720 5 10721
mp 10602 10722 2946
= 17 646
imp 10724 89
imp 9430 10725
imp 10726 89
imp 10727 89
all 10728
= 637 10687
imp 10730 89
all 10731
imp 10732 89
+ 10692 127
= 17 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 89
imp 10685 10742
imp 10743 89
imp 10744 89
imp 258 10745
imp 10746 89
imp 10747 89
all 10748
imp 10749 89
imp 10750 89
all 10751
imp 10752 89
= 169 1187
imp 10754 89
all 10755
imp 10756 89
imp 10757 297
all 10758
all 10759
* 2189 5
s 10761
= 740 10762
imp 10763 89
all 10764
imp 10765 89
* 1 10762
+ 10767 112
= 17 10768
imp 10769 89
all 10770
imp 10771 89
imp 10772 89
imp 10766 10773
imp 10774 89
imp 10775 89
imp 10760 10776
imp 10777 89
imp 10778 89
imp 258 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10784 89
all 10785
imp 10786 89
= 5 5069
imp 10788 89
imp 4973 10789
imp 10790 89
imp 10791 89
all 10792
imp 10793 89
imp 10787 10794
spec 988 112 2946
spec 10795 5 10796
mp 10753 10797 2946
= 6233 1
mp 10724 2946 2946
intro 10800
intro 10801
mp 10726 2946 10802
intro 10803
dne 10804
subst 3693 17 646 10805 3695
= 6233 5069
imp 4973 4260
imp 1813 10808
imp 6181 104
imp 1372 10810
all 10811
spec 10812 5 2946
spec 10809 1 10813
= 112 643
imp 10815 89
imp 1755 10816
mp 1755 2946 2946
intro 10818
intro 10819
mp 10817 2946 10820
intro 10821
dne 10822
mp 1755 10814 10823
mp 9430 2946 2946
intro 10825
intro 10826
mp 10726 2946 10827
intro 10828
dne 10829
mp 9430 10824 10830
refl 643
law 10832
subst 10807 5 1 10831 10833
subst 10799 646 17 10806 10834
mp 10815 2946 2946
intro 10836
intro 10837
mp 10817 2946 10838
intro 10839
dne 10840
subst 9550 643 17 10835 10841
mp 3670 2946 10842
intro 10843
gen 10844
mp 10729 10798 10845
intro 10846
dne 10847
mp 37 2946 10848
intro 10849
gen 10850
mp 10678 10723 10851
intro 10852
dne 10853
intro 10854
intro 10855
gen 10856
gen 10857
intro 10858
gen 10859
mp 10632 10672 10860
mp 1021 10568 10861
intro 10862
imp 944 326
all 10864
imp 991 10865
all 10866
imp 917 326
all 10868
ind 991
spec 317 0 2946
subst 326 51 1 10664 10871
intro 10872
gen 10873
mp 10869 10870 10874
= 5 385
imp 10876 89
imp 1146 10877
imp 10878 89
imp 10879 89
all 10880
imp 10881 89
imp 10626 10882
spec 988 5 2946
spec 10883 1 10884
mp 944 10885 2946
subst 4147 5 979 2946 4384
= 313 380
imp 10888 89
all 10889
imp 10890 89
= 313 636
imp 10892 89
all 10893
imp 10894 89
= 313 643
imp 10896 89
all 10897
imp 10898 89
imp 326 10899
imp 10895 10900
spec 333 168 2946
spec 10901 1 10902
spec 317 17 2946
mp 10891 10903 10904
imp 1146 326
spec 10906 1 2946
mp 978 10907 2946
mp 326 10905 10908
subst 326 979 5 10887 10909
intro 10910
mp 980 2946 2946
intro 10912
intro 10913
mp 982 2946 10914
intro 10915
dne 10916
mp 980 10911 10917
intro 10918
mp 978 2946 2946
intro 10920
intro 10921
mp 982 2946 10922
intro 10923
dne 10924
mp 978 10919 10925
intro 10926
mp 983 10927 2946
mp 322 2946 10928
intro 10929
gen 10930
mp 985 10886 10931
intro 10932
dne 10933
intro 10934
gen 10935
intro 10936
gen 10937
mp 10867 10875 10938
mp 992 10863 10939
intro 10940
imp 10678 89
= 112 646
imp 10943 89
imp 9430 10944
imp 10945 89
imp 10946 89
all 10947
imp 10948 89
s 6233
= 7 10950
imp 10951 89
all 10952
imp 10953 89
* 1 10950
+ 10955 5
= 112 10956
imp 10957 89
all 10958
imp 10959 89
imp 10960 89
imp 10954 10961
imp 10962 89
imp 10963 89
all 10964
= 446 270
imp 10966 89
all 10967
imp 10968 89
imp 10969 89
imp 268 10970
imp 10971 89
imp 10972 89
all 10973
imp 10974 89
all 10975
spec 417 5 2946
spec 10976 1 10977
spec 415 112 10978
= 127 5069
imp 10980 89
imp 4973 10981
imp 10982 89
imp 10983 89
all 10984
imp 10985 89
spec 10984 1 2946
= 127 251
imp 10988 89
all 10989
imp 10990 89
imp 10991 89
imp 249 10992
imp 10993 89
= 590 270
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 268 10999
imp 11000 89
= 590 289
imp 11002 89
all 11003
imp 11004 89
imp 11005 89
imp 287 11006
imp 11007 89
imp 11001 11008
imp 1116 11009
all 11010
all 11011
= 169 1121
imp 11013 89
all 11014
imp 11015 89
+ 1126 17
= 127 11017
imp 11018 89
all 11019
imp 11020 89
imp 11021 89
imp 11016 11022
imp 11023 89
imp 11024 89
imp 11012 11025
imp 11026 89
imp 11027 89
imp 10994 11028
imp 11029 89
imp 11030 89
all 11031
imp 11032 89
spec 9428 17 2946
s 6260
= 243 11035
imp 11036 89
all 11037
imp 11038 89
* 1 11035
+ 11040 51
= 112 11041
imp 11042 89
all 11043
imp 11044 89
imp 11045 89
imp 11039 11046
imp 11047 89
* 281 127
s 11049
= 280 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 278
= 446 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
imp 822 11063
imp 948 11064
all 11065
all 11066
imp 11067 10964
imp 11068 89
imp 11069 89
imp 11048 11070
imp 11071 89
spec 11031 5 2946
mp 11048 2946 2946
= 7 462
imp 11075 89
all 11076
imp 11077 89
* 1 462
+ 11079 5
= 590 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 11078 11085
imp 11086 89
+ 10409 1
s 380
* 11089 446
s 11090
= 11088 11091
imp 11092 89
all 11093
imp 11094 89
* 1 11091
+ 11096 10408
= 590 11097
imp 11098 89
all 11099
imp 11100 89
imp 11101 89
imp 11095 11102
imp 11103 89
imp 11087 11104
imp 3625 11105
* 281 590
s 11107
= 280 11108
imp 11109 89
all 11110
imp 11111 89
* 1 11108
+ 11113 278
= 597 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11112 11119
imp 11120 89
imp 606 11121
imp 10757 11122
all 11123
spec 11124 5 2946
spec 11106 1 11125
= 3854 1022
imp 11127 89
all 11128
imp 11129 89
= 6017 5
imp 11131 89
all 11132
imp 11133 89
imp 11134 4609
imp 3594 11135
spec 4618 590 4619
spec 11136 848 11137
mp 948 11138 2946
spec 102 590 2946
mp 11130 11139 11140
mp 10572 11126 11141
mp 822 11142 2946
intro 11143
intro 11144
gen 11145
gen 11146
mp 11067 2946 11147
mp 10963 11148 2946
intro 11149
mp 11069 11074 11150
intro 11151
mp 11072 11073 11152
intro 11153
mp 11033 11034 11154
intro 11155
mp 9430 2946 11156
+ 953 1
* 1612 17
s 11159
= 11158 11160
imp 11161 89
all 11162
imp 11163 89
* 1 11160
+ 11165 952
= 112 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11164 11171
imp 11172 89
= 637 11160
imp 11174 89
all 11175
imp 11176 89
+ 11165 127
= 112 11178
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 11177 11183
imp 11184 89
* 2110 112
s 11186
= 1046 11187
imp 11188 89
all 11189
imp 11190 89
* 1 11187
+ 11192 446
= 127 11193
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 11191 11198
imp 11199 89
= 7 11187
imp 11201 89
all 11202
imp 11203 89
+ 11192 5
= 127 11205
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
imp 11204 11210
imp 11211 89
imp 11212 9550
imp 11200 11213
* 2189 127
s 11215
= 169 11216
imp 11217 89
all 11218
imp 11219 89
* 1 11216
+ 11221 17
= 446 11222
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
imp 11220 11227
imp 11228 89
= 7 11216
imp 11230 89
all 11231
imp 11232 89
+ 11221 5
= 446 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11233 11239
imp 11240 89
imp 11241 104
imp 11229 11242
all 11243
= 169 462
imp 11245 89
all 11246
imp 11247 89
+ 11079 17
= 590 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
imp 11087 104
imp 11256 11257
all 11258
all 11259
= 597 540
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
imp 538 11265
imp 11266 89
= 597 692
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
imp 691 11272
imp 11273 89
imp 11274 104
imp 11267 11275
all 11276
all 11277
all 11278
spec 705 17 2946
spec 11279 5 11280
spec 11260 636 11281
spec 11244 112 11282
spec 11214 646 11283
mp 11185 11284 2946
= 1046 638
imp 11286 89
all 11287
imp 11288 89
= 2023 848
imp 11290 89
all 11291
imp 11292 89
s 6236
= 7 11294
imp 11295 89
all 11296
imp 11297 89
* 1 11294
+ 11299 5
= 127 11300
imp 11301 89
all 11302
imp 11303 89
imp 11304 89
imp 11298 11305
imp 11306 89
+ 1121 1
= 11308 11187
imp 11309 89
all 11310
imp 11311 89
+ 11192 1120
= 127 11313
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
imp 11312 11318
imp 11319 89
imp 11307 11320
imp 11293 11321
imp 10572 11064
all 11323
spec 11324 127 2946
spec 11322 1 11325
spec 92 636 2946
mp 11289 11326 11327
mp 10963 11328 2946
mp 11173 11285 11329
mp 10943 11157 11330
intro 11331
mp 10946 10987 11332
intro 11333
mp 10986 2946 11334
intro 11335
gen 11336
mp 10965 10979 11337
intro 11338
dne 11339
intro 11340
mp 932 2946 2946
intro 11342
intro 11343
mp 934 2946 11344
intro 11345
dne 11346
mp 932 11341 11347
intro 11348
mp 855 2946 2946
intro 11350
intro 11351
mp 934 2946 11352
intro 11353
dne 11354
mp 855 11349 11355
intro 11356
mp 935 2946 2946
intro 11358
intro 11359
mp 937 2946 11360
intro 11361
dne 11362
mp 935 11357 11363
intro 11364
mp 258 2946 2946
intro 11366
intro 11367
mp 937 2946 11368
intro 11369
dne 11370
mp 258 11365 11371
intro 11372
mp 938 11373 2946
mp 10949 2946 11374
intro 11375
gen 11376
mp 940 2946 11377
intro 11378
dne 11379
mp 10942 2946 11380
intro 11381
gen 11382
mp 943 2946 11383
intro 11384
dne 11385
intro 11386
gen 11387
gen 11388
mp 989 10941 11389
intro 11390
= 5 51
= 17 51
= 637 11035
imp 11394 89
all 11395
imp 11396 89
+ 11040 127
= 112 11398
imp 11399 89
all 11400
imp 11401 89
imp 11402 89
imp 11397 11403
imp 11404 89
= 7 11035
imp 11406 89
all 11407
imp 11408 89
+ 11040 5
= 112 11410
imp 11411 89
all 11412
imp 11413 89
imp 11414 89
imp 11409 11415
imp 11416 89
imp 11417 3250
imp 11405 11418
s 6263
= 169 11420
imp 11421 89
all 11422
imp 11423 89
* 1 11420
+ 11425 17
= 127 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11424 11431
imp 11432 89
= 7 11420
imp 11434 89
all 11435
imp 11436 89
+ 11425 5
= 127 11438
imp 11439 89
all 11440
imp 11441 89
imp 11442 89
imp 11437 11443
imp 11444 89
imp 11445 104
imp 11433 11446
all 11447
= 590 540
imp 11449 89
all 11450
imp 11451 89
imp 11452 89
imp 538 11453
imp 11454 89
= 590 692
imp 11456 89
all 11457
imp 11458 89
imp 11459 89
imp 691 11460
imp 11461 89
imp 11462 104
imp 11455 11463
all 11464
all 11465
all 11466
spec 705 5 2946
spec 11467 1 11468
spec 703 0 11469
spec 11448 17 11470
spec 11419 51 11471
mp 905 11472 2946
mp 258 11473 2946
intro 11474
mp 905 2946 2946
intro 11476
intro 11477
mp 907 2946 11478
intro 11479
dne 11480
mp 905 11475 11481
intro 11482
mp 300 2946 2946
intro 11484
intro 11485
mp 907 2946 11486
intro 11487
dne 11488
mp 300 11483 11489
intro 11490
mp 908 2946 2946
intro 11492
intro 11493
mp 910 2946 11494
intro 11495
dne 11496
mp 908 11491 11497
intro 11498
mp 910 2946 11368
intro 11500
dne 11501
mp 258 11499 11502
intro 11503
mp 911 11504 2946
mp 11393 2946 11505
intro 11506
gen 11507
mp 913 2946 11508
intro 11509
dne 11510
mp 11392 2946 11511
intro 11512
gen 11513
mp 916 2946 11514
intro 11515
dne 11516
intro 11517
gen 11518
mp 920 11391 11519
intro 11520
imp 944 89
all 11522
imp 11523 89
imp 892 11524
all 11525
imp 917 89
all 11527
imp 11528 89
ind 892
spec 11527 51 2946
mp 312 11531 2946
intro 11532
mp 11529 11530 11533
imp 10626 89
all 11535
imp 11536 89
spec 11535 58 2946
* 638 112
s 11539
+ 11540 1
= 11541 10577
imp 11542 89
all 11543
imp 11544 89
+ 10582 11539
= 17 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11553 89
imp 10575 11554
imp 11555 89
imp 11556 89
imp 258 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 978 11565
spec 888 5 2946
spec 11566 1 11567
mp 847 11568 2946
mp 886 11538 11569
intro 11570
mp 11537 2946 11571
intro 11572
gen 11573
mp 891 2946 11574
intro 11575
dne 11576
intro 11577
gen 11578
mp 11526 11534 11579
mp 893 11521 11580
intro 11581
* 638 127
s 11583
+ 11584 1
= 11585 10577
imp 11586 89
all 11587
imp 11588 89
+ 10582 11583
= 17 11590
imp 11591 89
all 11592
imp 11593 89
imp 11594 89
imp 11589 11595
imp 11596 89
imp 11597 89
imp 10575 11598
imp 11599 89
imp 11600 89
imp 258 11601
imp 11602 89
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
* 848 446
s 11610
+ 11611 1
= 11612 10687
imp 11613 89
all 11614
imp 11615 89
+ 10692 11610
= 17 11617
imp 11618 89
all 11619
imp 11620 89
imp 11621 89
imp 11616 11622
imp 11623 89
imp 11624 89
imp 10685 11625
imp 11626 89
imp 11627 89
imp 258 11628
imp 11629 89
imp 11630 89
all 11631
imp 11632 89
imp 11633 89
all 11634
imp 11635 89
= 7 459
imp 11637 89
all 11638
imp 11639 89
* 1 459
+ 11641 5
= 590 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11640 11647
imp 11648 89
imp 11649 277
imp 10682 11650
all 11651
all 11652
imp 11653 89
imp 11624 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 606 277
imp 10757 11662
all 11663
all 11664
imp 11665 89
imp 10775 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 11671 89
all 11672
imp 11673 89
* 380 17
= 798 767
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 764 11680
imp 11681 89
imp 11682 277
imp 758 11683
all 11684
all 11685
imp 11686 89
imp 754 11687
imp 11688 89
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
all 11693
imp 11694 89
all 11695
all 11696
spec 790 5 2946
spec 11697 1 11698
spec 788 380 11699
spec 11674 11675 11700
* 1022 590
s 11702
+ 11703 1
= 11704 10762
imp 11705 89
all 11706
imp 11707 89
+ 10767 11702
= 17 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11708 11714
imp 11715 89
imp 11716 89
imp 10760 11717
imp 11718 89
imp 11719 89
imp 258 11720
imp 11721 89
imp 11722 89
all 11723
imp 11724 89
imp 11725 89
all 11726
imp 11727 89
* 1222 597
s 11729
+ 11730 1
= 11731 5085
imp 11732 89
all 11733
imp 11734 89
+ 5090 11729
= 17 11736
imp 11737 89
all 11738
imp 11739 89
imp 11740 89
imp 11735 11741
imp 11742 89
imp 11743 89
imp 5080 11744
imp 11745 89
imp 11746 89
imp 258 11747
imp 11748 89
imp 11749 89
all 11750
imp 11751 89
imp 11752 89
all 11753
imp 11754 89
= 112 251
imp 11756 89
all 11757
imp 11758 89
imp 11759 89
imp 249 11760
imp 11761 89
= 446 289
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
imp 287 11767
imp 11768 89
imp 10972 11769
imp 10757 11770
all 11771
all 11772
= 112 11709
imp 11774 89
all 11775
imp 11776 89
imp 11777 89
imp 11708 11778
imp 11779 89
imp 11780 89
imp 11773 11781
imp 11782 89
imp 11783 89
imp 11762 11784
imp 11785 89
imp 11786 89
all 11787
imp 11788 89
spec 11753 5 2946
spec 11787 1 2946
= 243 11420
imp 11792 89
all 11793
imp 11794 89
+ 11425 51
= 127 11796
imp 11797 89
all 11798
imp 11799 89
imp 11800 89
imp 11795 11801
imp 11802 89
= 313 848
imp 11804 89
all 11805
imp 11806 89
= 313 1022
imp 11808 89
all 11809
imp 11810 89
* 51 127
s 11812
= 7 11813
imp 11814 89
all 11815
imp 11816 89
* 1 11813
+ 11818 5
= 446 11819
imp 11820 89
all 11821
imp 11822 89
imp 11823 89
imp 11817 11824
imp 11825 89
imp 11826 11417
imp 11811 11827
spec 11652 0 2946
spec 11828 51 11829
spec 317 446 2946
mp 11807 11830 11831
mp 11803 11832 2946
mp 258 2946 11833
= 5 597
imp 11835 89
* 281 446
s 11837
= 280 11838
imp 11839 89
all 11840
imp 11841 89
* 1 11838
+ 11843 278
= 590 11844
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
imp 11842 11849
imp 11850 89
+ 281 1
= 11852 1222
imp 11853 89
all 11854
imp 11855 89
+ 11089 1
= 11857 1187
imp 11858 89
all 11859
imp 11860 89
* 11089 590
s 11862
= 7 11863
imp 11864 89
all 11865
imp 11866 89
* 1 11863
+ 11868 5
= 597 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
* 11089 127
s 11877
= 7 11878
imp 11879 89
all 11880
imp 11881 89
* 1 11878
+ 11883 5
= 446 11884
imp 11885 89
all 11886
imp 11887 89
imp 11888 89
imp 11882 11889
imp 11890 89
imp 11876 11891
imp 11861 11892
imp 774 11649
imp 5077 11894
all 11895
spec 11896 6 2946
spec 11893 58 11897
= 11857 6
imp 11899 89
all 11900
imp 11901 89
imp 4609 11902
spec 175 6 2946
spec 11903 597 11904
mp 1116 11905 2946
mp 11856 11898 11906
= 740 798
imp 11908 89
all 11909
imp 11910 89
* 380 590
s 11912
= 7 11913
imp 11914 89
all 11915
imp 11916 89
* 1 11913
+ 11918 5
= 597 11919
imp 11920 89
all 11921
imp 11922 89
imp 11923 89
imp 11917 11924
imp 11925 89
= 11088 11863
imp 11927 89
all 11928
imp 11929 89
+ 11868 10408
= 597 11931
imp 11932 89
all 11933
imp 11934 89
imp 11935 89
imp 11930 11936
imp 11937 89
imp 11926 11938
imp 11911 11939
* 281 597
s 11941
= 280 11942
imp 11943 89
all 11944
imp 11945 89
* 1 11942
+ 11947 278
= 765 11948
imp 11949 89
all 11950
imp 11951 89
imp 11952 89
imp 11946 11953
imp 11954 89
imp 774 11955
imp 1218 11956
all 11957
spec 11958 5 2946
spec 11940 1 11959
mp 1116 11960 2946
all 11896
imp 1861 808
all 11963
all 11964
= 740 1187
imp 11966 89
all 11967
imp 11968 89
imp 699 11926
imp 11969 11970
imp 11965 11971
* 168 798
s 11973
= 7 11974
imp 11975 89
all 11976
imp 11977 89
* 1 11974
+ 11979 5
= 1036 11980
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 11978 11985
imp 11986 89
imp 11987 774
imp 1556 11988
all 11989
all 11990
imp 11649 774
imp 5077 11992
imp 11991 11993
all 11994
* 168 1036
s 11996
= 7 11997
imp 11998 89
all 11999
imp 12000 89
* 1 11997
+ 12002 5
= 1179 12003
imp 12004 89
all 12005
imp 12006 89
imp 12007 89
imp 12001 12008
imp 12009 89
imp 12010 807
imp 589 12011
all 12012
all 12013
imp 606 807
imp 815 12015
imp 12014 12016
all 12017
all 12018
* 168 1179
s 12020
= 7 12021
imp 12022 89
all 12023
imp 12024 89
* 1 12021
+ 12026 5
= 1084 12027
imp 12028 89
all 12029
imp 12030 89
imp 12031 89
imp 12025 12032
imp 12033 89
= 1036 599
imp 12035 89
all 12036
imp 12037 89
imp 12038 89
imp 596 12039
imp 12040 89
imp 12034 12041
imp 589 12042
all 12043
all 12044
= 765 718
imp 12046 89
all 12047
imp 12048 89
imp 12049 89
imp 716 12050
imp 12051 89
imp 12052 11987
imp 815 12053
imp 12045 12054
all 12055
all 12056
all 12057
* 168 1084
s 12059
= 7 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 5
= 1047 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
imp 12073 606
imp 589 12074
all 12075
all 12076
imp 822 12010
imp 815 12078
imp 12077 12079
all 12080
all 12081
all 12082
all 12083
= 1076 800
imp 12085 89
all 12086
imp 12087 89
imp 12088 89
imp 797 12089
imp 12090 89
imp 12091 606
imp 589 12092
all 12093
all 12094
= 1084 599
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 596 12100
imp 12101 89
imp 822 12102
imp 815 12103
imp 12095 12104
all 12105
all 12106
all 12107
all 12108
all 12109
spec 831 446 2946
spec 12110 127 12111
spec 12084 112 12112
spec 12058 17 12113
spec 12019 1022 12114
spec 11995 5 12115
spec 11972 1 12116
mp 11962 12117 2946
mp 10682 12118 2946
mp 277 12119 2946
mp 11649 11961 12120
mp 11851 11907 12121
intro 12122
= 25 765
imp 12124 89
all 12125
imp 12126 89
imp 4260 89
imp 12128 4609
imp 121 12129
spec 210 5 2946
spec 12130 597 12131
= 740 6
imp 12133 89
all 12134
imp 12135 89
imp 12136 121
spec 349 5 2946
spec 12137 597 12138
mp 10682 12139 2946
mp 12127 12132 12140
mp 11836 12141 2946
mp 1116 12123 12142
mp 296 2946 12143
intro 12144
* 6 17
s 12146
+ 12147 1
s 6
* 12149 127
s 12150
= 12148 12151
imp 12152 89
all 12153
imp 12154 89
* 1 12151
+ 12156 12146
= 446 12157
imp 12158 89
all 12159
imp 12160 89
imp 12161 89
imp 12155 12162
imp 12163 89
subst 4147 5 597 2946 4384
+ 1189 1
* 1865 127
s 12167
= 12166 12168
imp 12169 89
all 12170
imp 12171 89
* 1 12168
+ 12173 1188
= 446 12174
imp 12175 89
all 12176
imp 12177 89
imp 12178 89
imp 12172 12179
imp 12180 89
= 7 5082
imp 12182 89
all 12183
imp 12184 89
* 1 5082
+ 12186 5
= 127 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
= 1023 5082
imp 12195 89
all 12196
imp 12197 89
+ 12186 597
= 127 12199
imp 12200 89
all 12201
imp 12202 89
imp 12203 89
imp 12198 12204
imp 12205 89
= 2435 5112
imp 12207 89
all 12208
imp 12209 89
* 1 5112
+ 12211 765
= 446 12212
imp 12213 89
all 12214
imp 12215 89
imp 12216 89
imp 12210 12217
imp 12218 89
= 7 5112
imp 12220 89
all 12221
imp 12222 89
+ 12211 5
= 446 12224
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 12223 12229
imp 12230 89
imp 12231 10217
imp 12219 12232
= 169 5139
imp 12234 89
all 12235
imp 12236 89
* 1 5139
+ 12238 17
= 590 12239
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 12237 12244
imp 12245 89
= 7 5139
imp 12247 89
all 12248
imp 12249 89
+ 12238 5
= 590 12251
imp 12252 89
all 12253
imp 12254 89
imp 12255 89
imp 12250 12256
imp 12257 89
imp 12258 104
imp 12246 12259
all 12260
= 169 11913
imp 12262 89
all 12263
imp 12264 89
+ 11918 17
= 597 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 11926 104
imp 12273 12274
all 12275
all 12276
= 765 540
imp 12278 89
all 12279
imp 12280 89
imp 12281 89
imp 538 12282
imp 12283 89
= 765 692
imp 12285 89
all 12286
imp 12287 89
imp 12288 89
imp 691 12289
imp 12290 89
imp 12291 104
imp 12284 12292
all 12293
all 12294
all 12295
spec 705 112 2946
spec 12296 17 12297
spec 12277 597 12298
spec 12261 590 12299
spec 12233 1 12300
* 1222 446
s 12302
= 1023 12303
imp 12304 89
all 12305
imp 12306 89
* 1 12303
+ 12308 597
= 590 12309
imp 12310 89
all 12311
imp 12312 89
imp 12313 89
imp 12307 12314
imp 12315 89
= 2435 1222
imp 12317 89
all 12318
imp 12319 89
= 2666 1187
imp 12321 89
all 12322
imp 12323 89
* 1187 590
s 12325
= 7 12326
imp 12327 89
all 12328
imp 12329 89
* 1 12326
+ 12331 5
= 597 12332
imp 12333 89
all 12334
imp 12335 89
imp 12336 89
imp 12330 12337
imp 12338 89
imp 12339 12231
imp 12324 12340
spec 11896 597 2946
spec 12341 590 12342
spec 92 1022 2946
mp 12320 12343 12344
mp 12316 12345 2946
mp 12206 12301 12346
= 169 503
imp 12348 89
all 12349
imp 12350 89
* 1 503
+ 12352 17
= 446 12353
imp 12354 89
all 12355
imp 12356 89
imp 12357 89
imp 12351 12358
imp 12359 89
subst 12360 5 597 2946 2946
mp 12194 12347 12361
subst 12181 590 1 12362 2946
subst 12164 597 5 12165 12363
mp 296 2946 12364
intro 12365
mp 11836 12145 12366
intro 12367
dne 12368
intro 12369
intro 12370
gen 12371
gen 12372
mp 10685 2946 12373
mp 11624 12374 2946
intro 12375
mp 11627 11834 12376
intro 12377
mp 11630 11791 12378
intro 12379
mp 11789 11790 12380
intro 12381
intro 12382
mp 11653 2946 2946
intro 12384
intro 12385
mp 11655 2946 12386
intro 12387
dne 12388
mp 11653 12383 12389
intro 12390
mp 11624 2946 2946
intro 12392
intro 12393
mp 11655 2946 12394
intro 12395
dne 12396
mp 11624 12391 12397
intro 12398
mp 11656 12399 2946
mp 11755 2946 12400
intro 12401
gen 12402
mp 11658 2946 12403
intro 12404
dne 12405
mp 11728 2946 12406
intro 12407
gen 12408
mp 11661 11701 12409
intro 12410
dne 12411
intro 12412
mp 754 2946 2946
intro 12414
intro 12415
mp 837 2946 12416
intro 12417
dne 12418
mp 754 12413 12419
intro 12420
mp 835 2946 2946
intro 12422
intro 12423
mp 837 2946 12424
intro 12425
dne 12426
mp 835 12421 12427
intro 12428
mp 838 2946 2946
intro 12430
intro 12431
mp 840 2946 12432
intro 12433
dne 12434
mp 838 12429 12435
intro 12436
mp 840 2946 11368
intro 12438
dne 12439
mp 258 12437 12440
intro 12441
mp 841 12442 2946
mp 11636 2946 12443
intro 12444
gen 12445
mp 843 2946 12446
intro 12447
dne 12448
mp 11609 2946 12449
intro 12450
gen 12451
mp 846 2946 12452
intro 12453
dne 12454
intro 12455
gen 12456
gen 12457
mp 889 11582 12458
intro 12459
* 380 597
s 12461
= 7 12462
imp 12463 89
all 12464
imp 12465 89
* 1 12462
+ 12467 5
= 765 12468
imp 12469 89
all 12470
imp 12471 89
imp 12472 89
imp 12466 12473
imp 12474 89
imp 12475 89
all 12476
imp 807 89
all 12478
imp 12479 89
= 1036 270
imp 12481 89
all 12482
imp 12483 89
imp 12484 89
imp 268 12485
imp 12486 89
imp 12487 89
all 12488
imp 12489 89
all 12490
spec 417 590 2946
spec 12491 446 12492
spec 12480 5 12493
= 169 12462
imp 12495 89
all 12496
imp 12497 89
+ 12467 17
= 765 12499
imp 12500 89
all 12501
imp 12502 89
imp 12503 89
imp 12498 12504
imp 12505 89
* 636 765
s 12507
= 7 12508
imp 12509 89
all 12510
imp 12511 89
* 1 12508
+ 12513 5
= 798 12514
imp 12515 89
all 12516
imp 12517 89
imp 12518 89
imp 12512 12519
imp 12520 89
* 636 590
s 12522
= 169 12523
imp 12524 89
all 12525
imp 12526 89
* 1 12523
+ 12528 17
= 597 12529
imp 12530 89
all 12531
imp 12532 89
imp 12533 89
imp 12527 12534
imp 12535 89
= 7 12523
imp 12537 89
all 12538
imp 12539 89
+ 12528 5
= 597 12541
imp 12542 89
all 12543
imp 12544 89
imp 12545 89
imp 12540 12546
imp 12547 89
imp 12548 104
imp 12536 12549
* 638 597
s 12551
= 169 12552
imp 12553 89
all 12554
imp 12555 89
* 1 12552
+ 12557 17
= 765 12558
imp 12559 89
all 12560
imp 12561 89
imp 12562 89
imp 12556 12563
imp 12564 89
= 7 12552
imp 12566 89
all 12567
imp 12568 89
+ 12557 5
= 765 12570
imp 12571 89
all 12572
imp 12573 89
imp 12574 89
imp 12569 12575
imp 12576 89
imp 12577 104
imp 12565 12578
all 12579
* 380 765
s 12581
= 169 12582
imp 12583 89
all 12584
imp 12585 89
* 1 12582
+ 12587 17
= 798 12588
imp 12589 89
all 12590
imp 12591 89
imp 12592 89
imp 12586 12593
imp 12594 89
= 7 12582
imp 12596 89
all 12597
imp 12598 89
+ 12587 5
= 798 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12599 12605
imp 12606 89
imp 12607 104
imp 12595 12608
all 12609
all 12610
= 1036 540
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 538 12616
imp 12617 89
= 1036 692
imp 12619 89
all 12620
imp 12621 89
imp 12622 89
imp 691 12623
imp 12624 89
imp 12625 104
imp 12618 12626
all 12627
all 12628
all 12629
spec 705 446 2946
spec 12630 127 12631
spec 12611 17 12632
spec 12580 1 12633
spec 12550 5 12634
imp 12521 12548
imp 1550 12636
imp 758 11988
all 12638
spec 12639 17 2946
spec 12637 1 12640
mp 1855 12641 2946
mp 12475 12642 2946
mp 11087 12635 12643
mp 11256 12644 2946
subst 12521 1 5 12645 2946
mp 12506 2946 12646
intro 12647
gen 12648
mp 12477 12494 12649
intro 12650
dne 12651
intro 12652
intro 12653
intro 12654
gen 12655
gen 12656
gen 12657
gen 12658
gen 12659
gen 12660
gen 12661
mp 832 12460 12662
intro 12663
imp 445 365
imp 326 12665
all 12666
+ 446 17
+ 12668 1
= 12669 5
imp 12670 89
all 12671
imp 12672 89
imp 12673 89
imp 12667 12674
imp 12675 89
imp 12676 89
imp 326 12677
imp 12678 89
imp 12679 89
all 12680
+ 1312 1
= 12682 5
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 368 12687
imp 12688 89
imp 12689 89
imp 326 12690
imp 12691 89
imp 12692 89
all 12693
imp 12694 89
spec 378 113 2946
spec 12695 5 12696
imp 807 277
imp 948 12698
all 12699
all 12700
imp 12701 89
imp 1004 12702
imp 12703 89
imp 12704 89
all 12705
imp 12706 89
imp 12707 89
all 12708
imp 12709 89
imp 774 725
imp 758 12711
all 12712
all 12713
imp 12714 89
all 12715
= 2441 5
imp 12717 89
all 12718
imp 12719 89
imp 3687 365
imp 326 12721
all 12722
= 1030 5
imp 12724 89
all 12725
imp 12726 89
imp 807 725
imp 948 12728
all 12729
all 12730
imp 12731 89
all 12732
imp 12733 89
imp 12727 12734
imp 12723 12735
imp 326 12736
imp 11987 725
imp 589 12738
all 12739
all 12740
imp 12741 89
all 12742
imp 12743 89
imp 9283 12744
imp 368 12745
imp 326 12746
all 12747
= 1179 599
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 596 12753
imp 12754 89
imp 12755 725
imp 589 12756
all 12757
all 12758
imp 12759 89
all 12760
imp 12761 89
imp 11134 12762
imp 368 12763
imp 326 12764
all 12765
all 12766
spec 738 127 2946
spec 12767 112 12768
spec 12748 17 12769
spec 12737 1 12770
mp 326 12771 2946
mp 12667 12772 2946
= 2441 12668
imp 12774 89
all 12775
imp 12776 89
= 1030 1312
imp 12778 89
all 12779
imp 12780 89
imp 12686 12727
imp 12781 12782
= 3854 17
imp 12784 89
all 12785
imp 12786 89
imp 108 9283
imp 12787 12788
all 12789
spec 125 127 2946
spec 12790 6410 12791
spec 12783 1 12792
= 6410 6410
spec 12775 5 2946
refl 6410
law 12796
mp 12794 12795 12797
intro 12798
mp 12777 12793 12799
mp 12673 12800 2946
mp 12720 12773 12801
imp 11987 277
imp 1116 12803
all 12804
all 12805
imp 12806 89
imp 4689 12807
imp 12808 89
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
= 637 11540
imp 12816 89
all 12817
imp 12818 89
* 1 11540
+ 12820 127
= 5 12821
imp 12822 89
all 12823
imp 12824 89
imp 12825 89
imp 12819 12826
imp 12827 89
= 127 11642
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 11640 12833
imp 12834 89
= 112 11642
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 11640 12840
imp 12841 89
imp 12835 12842
imp 948 12843
all 12844
all 12845
imp 12846 89
imp 12828 12847
imp 12848 89
imp 12849 89
all 12850
imp 3687 494
imp 326 12852
all 12853
= 8 590
imp 12855 89
all 12856
imp 12857 89
imp 12858 575
imp 326 12859
all 12860
* 848 127
s 12862
= 169 12863
imp 12864 89
all 12865
imp 12866 89
* 1 12863
+ 12868 17
= 5 12869
imp 12870 89
all 12871
imp 12872 89
imp 12873 89
imp 12867 12874
imp 12875 89
= 446 599
imp 12877 89
all 12878
imp 12879 89
imp 12880 89
imp 596 12881
imp 12882 89
imp 12883 613
imp 1116 12884
all 12885
all 12886
imp 12887 89
imp 12876 12888
imp 12889 89
imp 12890 89
all 12891
imp 12892 89
imp 361 12893
imp 12861 12894
imp 571 12895
imp 361 450
imp 326 12897
all 12898
= 5 11249
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 11248 12904
imp 12905 89
= 590 767
imp 12907 89
all 12908
imp 12909 89
imp 12910 89
imp 764 12911
imp 12912 89
= 112 767
imp 12914 89
all 12915
imp 12916 89
imp 12917 89
imp 764 12918
imp 12919 89
imp 12913 12920
imp 589 12921
all 12922
all 12923
imp 12924 89
imp 12906 12925
imp 12926 89
imp 12927 89
all 12928
imp 12929 89
imp 445 12930
imp 12899 12931
imp 441 12932
all 12933
spec 629 1 2946
spec 628 5 12935
spec 12934 112 12936
spec 12896 17 12937
mp 322 12938 2946
mp 12854 12939 2946
= 12682 17
imp 12941 89
all 12942
imp 12943 89
= 113 1312
imp 12945 89
all 12946
imp 12947 89
= 128 3809
imp 12949 89
all 12950
imp 12951 89
+ 3809 1
= 12953 5
imp 12954 89
all 12955
imp 12956 89
imp 12957 710
imp 12952 12958
= 2441 17
imp 12960 89
all 12961
imp 12962 89
imp 108 12720
imp 12963 12964
all 12965
spec 125 17 2946
spec 12966 12668 12967
spec 12959 5 12968
+ 17 446
= 12970 12668
spec 12946 446 2946
spec 3115 446 3116
mp 12971 12972 12973
intro 12974
mp 12948 12969 12975
mp 12944 12976 2946
mp 117 12940 12977
= 2023 1706
imp 12979 89
all 12980
imp 12981 89
+ 1711 590
= 17 12983
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12982 12988
imp 12989 89
imp 12010 277
imp 1701 12991
all 12992
all 12993
imp 12994 89
imp 12990 12995
imp 12996 89
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
all 13001
imp 13002 89
spec 13001 1 2946
imp 807 12842
imp 948 13005
all 13006
all 13007
imp 13008 89
imp 12828 13009
imp 13010 89
spec 12810 17 2946
mp 12828 2946 2946
= 446 11919
imp 13014 89
all 13015
imp 13016 89
imp 13017 89
imp 11917 13018
imp 13019 89
= 127 11919
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 11917 13025
imp 13026 89
imp 13020 13027
imp 3594 13028
= 446 767
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 764 13034
imp 13035 89
imp 12913 13036
imp 1701 13037
all 13038
spec 13039 5 2946
spec 13029 1 13040
mp 948 13041 2946
* 380 798
s 13043
= 7 13044
imp 13045 89
all 13046
imp 13047 89
* 1 13044
+ 13049 5
= 1036 13050
imp 13051 89
all 13052
imp 13053 89
imp 13054 89
imp 13048 13055
imp 13056 89
imp 13057 13020
imp 3594 13058
imp 12010 12913
imp 1701 13060
all 13061
spec 13062 5 2946
spec 13059 1 13063
mp 948 13064 2946
mp 807 13065 2946
mp 12835 13042 13066
intro 13067
intro 13068
gen 13069
gen 13070
mp 13008 13013 13071
intro 13072
mp 13011 13012 13073
intro 13074
mp 12812 13004 13075
intro 13076
intro 13077
mp 12846 2946 2946
intro 13079
intro 13080
mp 12848 2946 13081
intro 13082
dne 13083
mp 12846 13078 13084
intro 13085
intro 13013
intro 13087
mp 12848 2946 13088
intro 13089
dne 13090
mp 12828 13086 13091
intro 13092
mp 12849 13093 2946
mp 13003 2946 13094
intro 13095
gen 13096
mp 12851 12978 13097
intro 13098
dne 13099
mp 12815 2946 13100
intro 13101
gen 13102
mp 12716 12802 13103
intro 13104
dne 13105
intro 13106
mp 12673 2946 2946
intro 13108
intro 13109
mp 12675 2946 13110
intro 13111
dne 13112
mp 12673 13107 13113
intro 13114
mp 12667 2946 2946
intro 13116
intro 13117
mp 12675 2946 13118
intro 13119
dne 13120
mp 12667 13115 13121
intro 13122
mp 12676 2946 2946
intro 13124
intro 13125
mp 12678 2946 13126
intro 13127
dne 13128
mp 12676 13123 13129
intro 13130
mp 326 2946 2946
intro 13132
intro 13133
mp 12678 2946 13134
intro 13135
dne 13136
mp 326 13131 13137
intro 13138
mp 12679 13139 2946
mp 12710 2946 13140
intro 13141
gen 13142
mp 12681 12697 13143
intro 13144
dne 13145
gen 13146
gen 13147
gen 13148
gen 13149
mp 791 12664 13150
intro 13151
= 169 127
imp 13153 89
all 13154
imp 13155 89
imp 774 12842
imp 13156 13157
all 13158
all 13159
imp 13160 89
all 13161
imp 13162 89
imp 361 13163
all 13164
spec 13164 5 2946
spec 92 5 2946
mp 4640 13166 13167
intro 13168
= 169 636
imp 13170 89
all 13171
imp 13172 89
imp 13173 13157
all 13174
all 13175
imp 13176 89
all 13177
imp 13178 89
imp 501 13179
imp 13164 13180
all 13181
= 2 17
imp 13183 89
all 13184
imp 13185 89
imp 262 726
all 13187
all 13188
imp 13189 89
all 13190
imp 13191 89
imp 13186 13192
ind 13164
= 0 270
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 268 13199
imp 13200 89
imp 11649 13201
imp 262 13202
all 13203
all 13204
spec 13190 0 2946
= 740 0
imp 13207 89
all 13208
imp 13209 89
imp 97 4609
imp 13210 13211
spec 4618 0 4619
spec 13212 5 13213
mp 262 13214 2946
spec 97 5 2946
mp 13186 13215 13216
mp 4604 4605 13217
intro 13218
dne 13219
intro 13220
intro 13221
gen 13222
gen 13223
mp 13205 13206 13224
intro 13225
intro 13226
mp 13193 13194 13227
mp 361 2946 2946
= 169 638
imp 13230 89
all 13231
imp 13232 89
imp 807 613
imp 13233 13234
all 13235
all 13236
imp 13237 89
all 13238
imp 13239 89
imp 11926 89
all 13241
imp 774 89
all 13243
imp 13244 89
= 798 270
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 268 13250
imp 13251 89
imp 13252 89
all 13253
imp 13254 89
all 13255
spec 417 446 2946
spec 13256 127 13257
spec 13245 5 13258
imp 11987 12920
imp 852 13260
all 13261
all 13262
imp 13263 89
all 13264
imp 13265 89
* 636 446
s 13267
= 169 13268
imp 13269 89
all 13270
imp 13271 89
* 1 13268
+ 13273 17
= 5 13274
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 13272 13279
imp 13280 89
imp 13036 12920
imp 758 13282
all 13283
all 13284
imp 13285 89
imp 13281 13286
imp 13287 89
imp 13288 89
all 13289
= 59 590
imp 13291 89
all 13292
imp 13293 89
imp 3687 13294
imp 326 13295
all 13296
* 638 590
s 13298
= 169 13299
imp 13300 89
all 13301
imp 13302 89
* 1 13299
+ 13304 17
= 5 13305
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 13303 13310
imp 13311 89
= 590 800
imp 13313 89
all 13314
imp 13315 89
imp 13316 89
imp 797 13317
imp 13318 89
= 112 800
imp 13320 89
all 13321
imp 13322 89
imp 13323 89
imp 797 13324
imp 13325 89
imp 13319 13326
imp 948 13327
all 13328
all 13329
imp 13330 89
imp 13312 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 3687 13336
imp 13297 13337
imp 3096 13338
= 313 590
imp 13340 89
all 13341
imp 13342 89
= 59 597
imp 13344 89
all 13345
imp 13346 89
imp 361 13347
imp 326 13348
all 13349
= 5 12499
imp 13351 89
all 13352
imp 13353 89
imp 13354 89
imp 12498 13355
imp 13356 89
= 597 11980
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 11978 13362
imp 13363 89
= 112 11980
imp 13365 89
all 13366
imp 13367 89
imp 13368 89
imp 11978 13369
imp 13370 89
imp 13364 13371
imp 589 13372
all 13373
all 13374
imp 13375 89
imp 13357 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
imp 12858 13381
imp 13350 13382
imp 13343 13383
all 13384
= 765 599
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 596 13390
imp 13391 89
imp 13392 613
imp 589 13393
all 13394
all 13395
imp 13396 89
imp 585 13397
imp 13398 89
imp 13399 89
all 13400
imp 13401 89
imp 361 13402
imp 578 13403
imp 571 13404
all 13405
all 13406
spec 629 5 2946
spec 13407 112 13408
spec 13385 17 13409
spec 13339 1 13410
mp 441 13411 2946
imp 3154 13294
imp 326 13413
spec 13414 1 2946
mp 326 13415 2946
= 128 590
imp 13417 89
all 13418
imp 13419 89
= 25 446
imp 13421 89
all 13422
imp 13423 89
imp 12720 108
imp 13424 13425
spec 125 1 2946
spec 124 112 13427
spec 13426 446 13428
mp 445 13429 2946
mp 13420 13430 2946
mp 12858 13416 13431
intro 13432
intro 13433
gen 13434
mp 453 13412 13435
= 3854 127
imp 13437 89
all 13438
imp 13439 89
imp 11134 108
imp 12127 13441
spec 124 590 13427
spec 13442 112 13443
* 636 597
s 13445
= 7 13446
imp 13447 89
all 13448
imp 13449 89
* 1 13446
+ 13451 5
= 765 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
imp 13450 13457
imp 13458 89
= 8 765
imp 13460 89
all 13461
imp 13462 89
imp 13459 13463
= 8 798
imp 13465 89
all 13466
imp 13467 89
imp 807 13468
all 13469
= 8 1036
imp 13471 89
all 13472
imp 13473 89
imp 12487 13474
all 13475
all 13476
spec 634 590 2946
spec 13477 446 13478
spec 13470 17 13479
spec 13464 1 13480
mp 11926 13481 2946
mp 3154 13444 13482
mp 13440 13483 2946
mp 445 13436 13484
imp 12010 13326
imp 10572 13486
all 13487
all 13488
imp 13489 89
all 13490
imp 13491 89
spec 13490 1 2946
= 5 446
imp 13494 89
= 740 597
imp 13496 89
all 13497
imp 13498 89
= 590 12600
imp 13500 89
all 13501
imp 13502 89
imp 13503 89
imp 12599 13504
imp 13505 89
= 127 12600
imp 13507 89
all 13508
imp 13509 89
imp 13510 89
imp 12599 13511
imp 13512 89
imp 13506 13513
imp 13499 13514
= 446 11980
imp 13516 89
all 13517
imp 13518 89
imp 13519 89
imp 11978 13520
imp 13521 89
imp 13364 13522
imp 1116 13523
all 13524
spec 13525 5 2946
spec 13515 1 13526
mp 758 13527 2946
* 380 1036
s 13529
= 7 13530
imp 13531 89
all 13532
imp 13533 89
* 1 13530
+ 13535 5
= 1179 13536
imp 13537 89
all 13538
imp 13539 89
imp 13540 89
imp 13534 13541
imp 13542 89
imp 13543 13506
imp 13499 13544
imp 12034 13364
imp 1116 13546
all 13547
spec 13548 5 2946
spec 13545 1 13549
mp 758 13550 2946
mp 11987 13551 2946
mp 13036 13528 13552
intro 13553
spec 12130 446 12131
spec 12137 446 12138
mp 852 13556 2946
mp 4398 13555 13557
mp 13495 13558 2946
mp 758 13554 13559
mp 12920 2946 13560
intro 13561
* 6 765
s 13563
= 169 13564
imp 13565 89
all 13566
imp 13567 89
* 1 13564
+ 13569 17
= 127 13570
imp 13571 89
all 13572
imp 13573 89
imp 13574 89
imp 13568 13575
imp 13576 89
subst 4147 5 446 2946 4384
* 848 798
s 13579
= 7 13580
imp 13581 89
all 13582
imp 13583 89
* 1 13580
+ 13585 5
= 1036 13586
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 13584 13591
imp 13592 89
* 1022 765
s 13594
= 7 13595
imp 13596 89
all 13597
imp 13598 89
* 1 13595
+ 13600 5
= 127 13601
imp 13602 89
all 13603
imp 13604 89
imp 13605 89
imp 13599 13606
imp 13607 89
= 637 13580
imp 13609 89
all 13610
imp 13611 89
+ 13585 127
= 1036 13613
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 13612 13618
imp 13619 89
* 1022 1036
s 13621
= 1046 13622
imp 13623 89
all 13624
imp 13625 89
* 1 13622
+ 13627 446
= 1179 13628
imp 13629 89
all 13630
imp 13631 89
imp 13632 89
imp 13626 13633
imp 13634 89
= 7 13622
imp 13636 89
all 13637
imp 13638 89
+ 13627 5
= 1179 13640
imp 13641 89
all 13642
imp 13643 89
imp 13644 89
imp 13639 13645
imp 13646 89
imp 13647 9550
imp 13635 13648
* 1222 1179
s 13650
= 169 13651
imp 13652 89
all 13653
imp 13654 89
* 1 13651
+ 13656 17
= 1084 13657
imp 13658 89
all 13659
imp 13660 89
imp 13661 89
imp 13655 13662
imp 13663 89
= 7 13651
imp 13665 89
all 13666
imp 13667 89
+ 13656 5
= 1084 13669
imp 13670 89
all 13671
imp 13672 89
imp 13673 89
imp 13668 13674
imp 13675 89
imp 13676 104
imp 13664 13677
all 13678
* 380 1084
s 13680
= 169 13681
imp 13682 89
all 13683
imp 13684 89
* 1 13681
+ 13686 17
= 1047 13687
imp 13688 89
all 13689
imp 13690 89
imp 13691 89
imp 13685 13692
imp 13693 89
= 7 13681
imp 13695 89
all 13696
imp 13697 89
+ 13686 5
= 1047 13699
imp 13700 89
all 13701
imp 13702 89
imp 13703 89
imp 13698 13704
imp 13705 89
imp 13706 104
imp 13694 13707
all 13708
all 13709
= 1076 540
imp 13711 89
all 13712
imp 13713 89
imp 13714 89
imp 538 13715
imp 13716 89
= 1076 692
imp 13718 89
all 13719
imp 13720 89
imp 13721 89
imp 691 13722
imp 13723 89
imp 13724 104
imp 13717 13725
all 13726
all 13727
all 13728
spec 705 798 2946
spec 13729 765 13730
spec 13710 446 13731
spec 13679 112 13732
spec 13649 1 13733
mp 13620 13734 2946
mp 13593 13735 2946
subst 13608 112 1 13736 2946
intro 13737
* 6 1036
s 13739
= 169 13740
imp 13741 89
all 13742
imp 13743 89
* 1 13740
+ 13745 17
= 1179 13746
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 13744 13751
imp 13752 89
subst 10257 446 5 13578 10318
subst 13753 5 446 13754 2946
mp 13593 13738 13755
subst 13577 446 5 13578 13756
mp 12920 2946 13757
intro 13758
mp 13495 13562 13759
intro 13760
dne 13761
intro 13762
intro 13763
gen 13764
gen 13765
mp 13263 13493 13766
intro 13767
intro 13768
mp 13285 2946 2946
intro 13770
intro 13771
mp 13287 2946 13772
intro 13773
dne 13774
mp 13285 13769 13775
intro 13776
mp 13281 2946 2946
intro 13778
intro 13779
mp 13287 2946 13780
intro 13781
dne 13782
mp 13281 13777 13783
intro 13784
mp 13288 13785 2946
mp 13492 2946 13786
intro 13787
gen 13788
mp 13290 13485 13789
intro 13790
dne 13791
mp 13266 2946 13792
intro 13793
gen 13794
mp 13242 13259 13795
intro 13796
dne 13797
mp 13240 2946 13798
intro 13799
gen 13800
mp 13162 13229 13801
intro 13802
dne 13803
intro 13804
= 25 168
imp 13806 89
all 13807
imp 13808 89
imp 186 108
imp 13809 13810
spec 124 193 13427
spec 13811 17 13812
spec 102 1 2946
mp 102 13813 13814
mp 501 13815 2946
mp 361 13805 13816
intro 13817
intro 13818
gen 13819
mp 13182 13228 13820
mp 13165 13169 13821
intro 13822
intro 13823
intro 13824
gen 13825
gen 13826
gen 13827
gen 13828
mp 739 13152 13829
intro 13830
+ 548 5
= 13832 446
imp 13833 89
all 13834
imp 13835 89
imp 13836 89
imp 691 13837
imp 13838 89
+ 548 17
= 13840 446
imp 13841 89
all 13842
imp 13843 89
imp 13844 89
imp 538 13845
imp 13846 89
= 740 13268
imp 13848 89
all 13849
imp 13850 89
* 13268 1
+ 13852 112
= 13853 590
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
= 7 13268
imp 13861 89
all 13862
imp 13863 89
+ 13852 5
= 13865 590
imp 13866 89
all 13867
imp 13868 89
imp 13869 89
imp 13864 13870
imp 13871 89
imp 13872 4260
imp 13860 13873
* 13299 1
+ 13875 17
= 13876 597
imp 13877 89
all 13878
imp 13879 89
imp 13880 89
imp 13303 13881
imp 13882 89
= 7 13299
imp 13884 89
all 13885
imp 13886 89
+ 13875 5
= 13888 597
imp 13889 89
all 13890
imp 13891 89
imp 13892 89
imp 13887 13893
imp 13894 89
imp 13895 104
imp 13883 13896
all 13897
= 662 765
imp 13899 89
all 13900
imp 13901 89
imp 13902 89
imp 661 13903
imp 13904 89
= 386 765
imp 13906 89
all 13907
imp 13908 89
imp 13909 89
imp 384 13910
imp 13911 89
imp 13912 104
imp 13905 13913
all 13914
all 13915
spec 681 127 2946
spec 13916 263 13917
spec 13898 5 13918
spec 13874 1 13919
+ 13273 5
= 590 13921
imp 13922 89
all 13923
imp 13924 89
imp 13925 89
imp 13864 13926
imp 13927 89
imp 13928 13872
* 592 1
+ 13930 5
= 13931 597
imp 13932 89
all 13933
imp 13934 89
imp 13935 89
imp 596 13936
imp 13937 89
imp 606 13938
all 13939
= 765 270
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 268 13945
imp 13946 89
= 400 765
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 268 13952
imp 13953 89
imp 13947 13954
all 13955
all 13956
spec 686 127 2946
spec 13957 112 13958
spec 13940 17 13959
spec 13929 5 13960
mp 547 13961 2946
mp 13847 13920 13962
spec 13929 1 13960
mp 699 13964 2946
mp 13839 13963 13965
intro 13966
intro 13967
gen 13968
gen 13969
gen 13970
gen 13971
gen 13972
mp 706 13831 13973
intro 13974
mp 268 2946 2946
intro 13976
intro 13977
mp 276 2946 13978
intro 13979
dne 13980
mp 268 2946 13981
mp 274 2946 2946
intro 13983
intro 13984
mp 276 2946 13985
intro 13986
dne 13987
spec 13842 1 2946
* 506 5
+ 13990 17
= 13991 1
subst 10322 127 270 2946 10461
= 13991 42
= 548 539
spec 66 264 2946
spec 13995 1 13996
refl 400
law 13998
subst 13994 399 269 13997 13999
subst 13992 270 127 13993 14000
mp 401 13989 14001
intro 14002
mp 13844 2946 14003
intro 14004
gen 14005
mp 273 13988 14006
intro 14007
dne 14008
mp 404 13982 14009
intro 14010
intro 14011
gen 14012
gen 14013
gen 14014
gen 14015
mp 687 13975 14016
intro 14017
imp 648 89
all 14019
+ 643 17
= 644 14021
= 10437 3114
imp 14023 9485
spec 10445 17 10446
spec 14024 643 14025
+ 6233 127
= 14027 1
+ 5069 112
+ 6233 112
= 14029 14030
imp 361 4260
imp 121 14032
spec 214 5 2946
spec 14033 1 14034
= 740 638
imp 14036 89
all 14037
imp 14038 89
= 637 848
imp 14040 89
all 14041
imp 14042 89
+ 952 112
= 14044 590
+ 5069 127
= 14046 590
imp 14047 204
imp 14045 14048
imp 14043 14049
= 1046 1022
imp 14051 89
all 14052
imp 14053 89
+ 1120 127
= 14055 597
+ 7134 446
= 14057 597
imp 14058 204
imp 14056 14059
imp 14054 14060
all 14061
= 2023 1222
imp 14063 89
all 14064
imp 14065 89
+ 1705 446
= 14067 765
+ 6493 17
= 14069 765
imp 14070 204
imp 14068 14071
imp 14066 14072
all 14073
all 14074
+ 1223 112
= 14076 798
* 1222 1
+ 14078 17
= 14079 798
imp 14080 204
imp 14077 14081
imp 4078 14082
all 14083
all 14084
all 14085
= 644 1036
= 647 1036
imp 14088 204
imp 14087 14089
imp 642 14090
all 14091
all 14092
all 14093
all 14094
spec 656 446 2946
spec 14095 127 14096
spec 14086 17 14097
spec 14075 112 14098
spec 14062 1 14099
spec 14050 5 14100
mp 14039 14101 2946
mp 648 14102 2946
mp 645 14103 2946
mp 108 14035 14104
= 14027 590
= 14029 590
imp 14107 361
imp 14106 14108
imp 3202 14109
+ 1120 446
= 14111 597
+ 7134 127
= 14113 597
imp 14114 204
imp 14112 14115
imp 3261 14116
all 14117
+ 1705 590
= 14119 765
imp 14120 14071
imp 3976 14121
all 14122
all 14123
spec 14086 112 14097
spec 14124 17 14125
spec 14118 5 14126
spec 14110 1 14127
mp 642 14128 2946
mp 645 14129 2946
mp 648 14130 2946
mp 204 14105 14131
subst 4147 5 1 14132 4384
subst 4387 1 5 14133 4436
refl 14021
law 14135
subst 14031 5 1 14134 14136
= 1 14044
refl 647
law 14139
subst 14138 647 446 2946 14140
subst 10306 647 14021 14137 14141
subst 14028 446 14021 14142 2946
mp 14022 14026 14143
mp 3670 2946 14144
intro 14145
gen 14146
mp 14020 2946 14147
intro 14148
dne 14149
mp 37 2946 14150
intro 14151
gen 14152
mp 665 2946 14153
intro 14154
dne 14155
intro 14156
mp 673 2946 2946
intro 14158
intro 14159
mp 675 2946 14160
intro 14161
dne 14162
mp 673 14157 14163
intro 14164
mp 384 2946 2946
intro 14166
intro 14167
mp 675 2946 14168
intro 14169
dne 14170
mp 384 14165 14171
intro 14172
mp 676 14173 2946
intro 14174
mp 666 2946 2946
intro 14176
intro 14177
mp 668 2946 14178
intro 14179
dne 14180
mp 666 14175 14181
intro 14182
mp 661 2946 2946
intro 14184
intro 14185
mp 668 2946 14186
intro 14187
dne 14188
mp 661 14183 14189
intro 14190
mp 669 14191 2946
intro 14192
intro 14193
gen 14194
gen 14195
gen 14196
gen 14197
mp 682 14018 14198
intro 14199
s 14027
+ 14201 1
= 14202 14027
imp 14203 89
all 14204
imp 14205 89
spec 181 644 2946
+ 14044 1
= 14208 14027
imp 14209 89
all 14210
imp 14211 89
= 14202 14044
imp 14213 89
all 14214
imp 14215 89
+ 6236 446
s 14217
+ 14218 1
+ 6232 127
= 14219 14220
imp 14221 89
all 14222
imp 14223 89
+ 14220 1
= 14225 5
imp 14226 89
all 14227
imp 14228 89
= 14219 5
imp 14230 89
all 14231
imp 14232 89
imp 14229 14233
imp 14224 14234
* 1022 127
+ 14236 590
s 14237
+ 14238 1
= 14239 17
imp 14240 89
all 14241
imp 14242 89
= 14239 5
imp 14244 89
all 14245
imp 14246 89
imp 108 14247
imp 14243 14248
all 14249
s 644
spec 125 14251 2946
spec 14250 647 14252
spec 14235 644 14253
+ 6233 638
+ 14255 1
= 14256 14044
imp 14257 89
all 14258
imp 14259 89
= 14202 14255
imp 14261 89
all 14262
imp 14263 89
+ 6236 848
= 14219 14265
imp 14266 89
all 14267
imp 14268 89
+ 14265 1
= 14270 5
imp 14271 89
all 14272
imp 14273 89
imp 14274 14233
imp 14269 14275
+ 643 636
spec 14250 14277 14252
spec 14276 647 14278
+ 6233 636
+ 14280 1
= 14281 14255
imp 14282 89
all 14283
imp 14284 89
= 14202 14280
imp 14286 89
all 14287
imp 14288 89
+ 6236 638
= 14219 14290
imp 14291 89
all 14292
imp 14293 89
+ 14290 1
= 14295 5
imp 14296 89
all 14297
imp 14298 89
imp 14299 14233
imp 14294 14300
+ 643 380
spec 14250 14302 14252
spec 14301 14277 14303
= 14251 14302
= 14201 1
imp 14306 14233
spec 110 14251 2946
spec 14307 14302 14308
= 1 14280
addS 643 112
law 14311
refl 14302
law 14313
subst 14310 14302 14251 14312 14314
mp 14305 14309 14315
mp 14289 14304 14316
+ 6233 1
= 14318 6233
imp 14319 89
all 14320
imp 14321 89
+ 6236 1
= 14323 6236
imp 14324 89
all 14325
imp 14326 89
+ 6236 5
= 14295 14328
imp 14329 89
all 14330
imp 14331 89
imp 3682 14332
imp 14327 14333
+ 14236 1
= 14335 14236
imp 14336 89
all 14337
imp 14338 89
+ 14236 17
+ 14340 1
+ 14236 5
= 14341 14342
imp 14343 89
all 14344
imp 14345 89
imp 108 14346
imp 14339 14347
all 14348
+ 12302 1
= 14350 112
imp 14351 89
all 14352
imp 14353 89
+ 12302 17
+ 14355 1
= 14356 135
imp 14357 89
all 14358
imp 14359 89
imp 108 14360
imp 14354 14361
all 14362
all 14363
spec 144 643 2946
spec 14364 643 14365
spec 14349 380 14366
spec 14334 636 14367
spec 92 643 2946
mp 14322 14368 14369
mp 642 14370 2946
mp 14285 14317 14371
mp 14264 14279 14372
+ 952 1
= 14374 14044
imp 14375 89
all 14376
imp 14377 89
= 14256 952
imp 14379 89
all 14380
imp 14381 89
= 14270 6232
imp 14383 89
all 14384
imp 14385 89
+ 6232 1
= 14387 5
imp 14388 89
all 14389
imp 14390 89
imp 14391 14274
imp 14386 14392
+ 14236 1022
+ 14394 1
= 14395 17
imp 14396 89
all 14397
imp 14398 89
= 14395 5
imp 14400 89
all 14401
imp 14402 89
imp 108 14403
imp 14399 14404
all 14405
spec 125 14277 2946
spec 14406 646 14407
spec 14393 647 14408
* 638 168
+ 14410 1
= 14411 952
imp 14412 89
all 14413
imp 14414 89
= 14256 14410
imp 14416 89
all 14417
imp 14418 89
* 848 380
= 14270 14420
imp 14421 89
all 14422
imp 14423 89
+ 14420 1
= 14425 5
imp 14426 89
all 14427
imp 14428 89
imp 14429 14274
imp 14424 14430
* 636 6
spec 14406 14432 14407
spec 14431 646 14433
= 14277 14432
= 14255 1
imp 14436 14274
spec 110 14277 2946
spec 14437 14432 14438
= 1 14410
mulS 636 5
law 14441
refl 14432
law 14443
subst 14440 14432 14277 14442 14444
mp 14435 14439 14445
mp 14419 14434 14446
= 14425 1120
imp 14448 89
all 14449
imp 14450 89
imp 4609 14451
imp 11293 14452
= 1023 1022
imp 14454 89
all 14455
imp 14456 89
+ 5072 1
= 14458 1705
imp 14459 89
all 14460
imp 14461 89
imp 108 14462
imp 14457 14463
all 14464
* 1222 17
+ 14466 1
= 14467 148
imp 14468 89
all 14469
imp 14470 89
imp 108 14471
imp 3558 14472
all 14473
all 14474
spec 157 636 2946
spec 14475 636 14476
spec 14465 6 14477
spec 14453 1 14478
mp 11289 14479 11327
mp 186 14480 2946
mp 14415 14447 14481
mp 14382 14409 14482
= 647 647
spec 14376 17 2946
mp 14484 14485 14140
intro 14486
mp 14378 14483 14487
mp 14260 14373 14488
mp 14216 14254 14489
= 647 644
= 14044 1
imp 14492 14229
spec 110 647 2946
spec 14493 644 14494
= 1 14027
refl 644
law 14497
subst 14496 644 446 2946 14498
subst 14492 446 644 14499 2946
mp 14491 14495 14500
mp 14212 14490 14501
mp 14206 14207 14502
intro 14503
imp 204 89
spec 236 1 2946
spec 235 5 14506
mp 14505 14507 2946
mp 186 14504 14508
intro 14509
dne 14510
intro 14511
intro 14512
intro 14513
gen 14514
gen 14515
gen 14516
gen 14517
gen 14518
gen 14519
mp 657 14200 14520
intro 14521
+ 5 269
= 14523 127
spec 13422 269 2946
* 5 506
+ 17 14526
= 14527 1
= 25 42
spec 15 5 2946
spec 14529 269 14530
subst 14528 270 127 13993 14531
mp 14524 14525 14532
intro 14533
mp 13424 2946 14534
intro 14535
gen 14536
mp 273 13988 14537
intro 14538
dne 14539
intro 14540
gen 14541
gen 14542
gen 14543
gen 14544
mp 635 14522 14545
intro 14546
* 6 446
s 14548
* 14549 1
* 13268 17
s 14551
= 14550 14552
imp 14553 89
all 14554
imp 14555 89
imp 4355 14556
all 14557
imp 14558 89
all 14559
imp 204 450
imp 326 14561
all 14562
* 6 590
s 14564
* 14565 1
* 11913 17
s 14567
= 14566 14568
imp 14569 89
all 14570
imp 14571 89
imp 501 14572
all 14573
imp 14574 89
all 14575
imp 14576 89
imp 14563 14577
imp 441 14578
spec 520 17 2946
spec 14579 5 14580
mp 571 14581 2946
mp 578 14582 2946
+ 13273 112
= 5 14584
imp 14585 89
all 14586
imp 14587 89
imp 14588 89
imp 13851 14589
imp 14590 89
imp 774 12920
imp 758 14592
all 14593
all 14594
imp 14595 89
imp 14591 14596
imp 14597 89
imp 14598 89
all 14599
imp 14600 89
s 13990
* 505 446
+ 14603 17
* 14602 14604
+ 446 14605
= 14606 540
imp 14607 89
all 14608
imp 14609 89
imp 14610 89
imp 538 14611
imp 14612 89
* 13299 112
s 14614
* 13298 597
+ 14616 127
* 14615 14617
+ 597 14618
= 14619 599
imp 14620 89
all 14621
imp 14622 89
imp 14623 89
imp 596 14624
imp 14625 89
imp 606 14626
imp 589 14627
all 14628
all 14629
imp 14630 89
imp 14613 14631
imp 14632 89
s 399
* 263 127
+ 14635 5
* 14634 14636
+ 127 14637
spec 14599 14638 2946
= 25 505
imp 14640 89
all 14641
imp 14642 89
imp 121 12136
spec 175 5 2946
spec 14644 263 14645
= 128 505
imp 14647 89
all 14648
imp 14649 89
= 25 127
imp 14651 89
all 14652
imp 14653 89
= 113 446
imp 14655 89
all 14656
imp 14657 89
imp 12720 121
imp 14658 14659
= 128 17
imp 14661 89
all 14662
imp 14663 89
imp 108 710
imp 14664 14665
all 14666
spec 125 5 2946
spec 14667 112 14668
spec 14660 263 14669
mp 14654 14670 2946
+ 11812 1
= 14672 505
imp 14673 89
all 14674
imp 14675 89
= 128 11812
imp 14677 89
all 14678
imp 14679 89
* 51 446
= 2441 14681
imp 14682 89
all 14683
imp 14684 89
+ 14681 1
= 14686 5
imp 14687 89
all 14688
imp 14689 89
imp 14690 12720
imp 14685 14691
= 1030 17
imp 14693 89
all 14694
imp 14695 89
imp 108 12727
imp 14696 14697
all 14698
spec 125 112 2946
spec 14699 6263 14700
spec 14692 263 14701
= 112 6263
imp 9550 12720
spec 110 112 2946
spec 14704 6263 14705
= 1 11812
spec 56 112 2946
refl 6263
law 14709
subst 14707 6263 112 14708 14710
mp 14703 14706 14711
mp 14680 14702 14712
= 14686 643
imp 14714 89
all 14715
imp 14716 89
imp 12720 14717
imp 10895 14718
= 313 638
imp 14720 89
all 14721
imp 14722 89
+ 6260 1
= 14724 952
imp 14725 89
all 14726
imp 14727 89
imp 108 14728
imp 14723 14729
all 14730
= 14724 148
imp 14732 89
all 14733
imp 14734 89
imp 108 14735
imp 571 14736
all 14737
all 14738
spec 157 51 2946
spec 14739 168 14740
spec 14731 112 14741
spec 14719 112 14742
mp 10891 14743 10904
spec 92 112 2946
mp 4212 14744 14745
mp 14676 14713 14746
mp 14650 14671 14747
mp 14643 14646 14748
mp 538 2946 14749
* 1 14636
+ 14751 127
* 14752 264
+ 14753 5
= 14638 14754
spec 14608 14752 2946
s 548
* 14757 14604
+ 446 14758
* 1 14604
+ 14760 446
* 14761 506
+ 14762 17
= 14759 14763
s 13852
* 13267 590
+ 14766 5
* 14765 14767
+ 590 14768
* 1 14767
+ 14770 590
* 14771 13268
+ 14772 5
= 14769 14773
all 14774
s 13875
* 13298 17
+ 14777 5
* 14776 14778
+ 17 14779
* 1 14778
+ 14781 17
* 14782 13299
+ 14783 5
= 14780 14784
all 14785
all 14786
spec 533 263 2946
spec 14787 127 14788
spec 14775 5 14789
spec 14764 1 14790
mp 14755 14756 14791
intro 14792
mp 14610 14750 14793
intro 14794
mp 14613 2946 14795
= 13930 14618
imp 14797 89
all 14798
imp 14799 89
* 12462 1
= 14801 5
imp 14802 89
all 14803
imp 14804 89
+ 765 5
= 14806 12499
imp 14807 89
all 14808
imp 14809 89
imp 14810 89
imp 12498 14811
imp 14812 89
imp 14805 14813
imp 12506 14814
+ 14766 112
* 14552 14816
= 169 12508
imp 14818 89
all 14819
imp 14820 89
+ 12513 17
= 798 14822
imp 14823 89
all 14824
imp 14825 89
imp 14826 89
imp 14821 14827
imp 14828 89
* 12508 1
= 14830 5
imp 14831 89
all 14832
imp 14833 89
+ 798 5
= 14835 14822
imp 14836 89
all 14837
imp 14838 89
imp 14839 89
imp 14821 14840
imp 14841 89
imp 14834 14842
imp 14829 14843
all 14844
= 169 13044
imp 14846 89
all 14847
imp 14848 89
+ 13049 17
= 1036 14850
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 14849 14855
imp 14856 89
* 13044 1
= 14858 5
imp 14859 89
all 14860
imp 14861 89
+ 1036 5
= 14863 14850
imp 14864 89
all 14865
imp 14866 89
imp 14867 89
imp 14849 14868
imp 14869 89
imp 14862 14870
imp 14857 14871
all 14872
all 14873
= 1179 540
imp 14875 89
all 14876
imp 14877 89
imp 14878 89
imp 538 14879
imp 14880 89
+ 1179 5
= 14882 540
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
imp 538 14887
imp 14888 89
imp 552 14889
imp 14881 14890
all 14891
all 14892
all 14893
spec 566 590 2946
spec 14894 446 14895
spec 14874 5 14896
spec 14845 1 14897
spec 14815 14817 14898
mp 606 14899 2946
= 13930 14615
imp 14901 89
all 14902
imp 14903 89
* 848 597
s 14905
* 14906 127
s 14907
= 14801 14908
imp 14909 89
all 14910
imp 14911 89
* 14908 5
= 14801 14913
imp 14914 89
all 14915
imp 14916 89
imp 14912 14917
= 14830 17
imp 14919 89
all 14920
imp 14921 89
= 14830 69
imp 14923 89
all 14924
imp 14925 89
imp 14922 14926
all 14927
spec 346 14549 2946
spec 14928 14552 14929
spec 14918 14816 14930
= 7 590
imp 14932 89
all 14933
imp 14934 89
* 6 597
s 14936
* 14937 1
= 14938 14908
imp 14939 89
all 14940
imp 14941 89
imp 14935 14942
spec 14943 5 2946
mp 589 14944 2946
mp 14904 14931 14945
mp 14800 14900 14946
intro 14947
intro 14948
gen 14949
gen 14950
mp 14630 14796 14951
intro 14952
mp 14633 14639 14953
intro 14954
mp 14601 2946 14955
intro 14956
gen 14957
mp 14560 14583 14958
intro 14959
dne 14960
intro 14961
intro 14962
intro 14963
gen 14964
gen 14965
gen 14966
gen 14967
mp 630 14547 14968
intro 14969
mp 538 2946 2946
intro 14971
intro 14972
mp 546 2946 14973
intro 14974
dne 14975
mp 538 2946 14976
mp 544 2946 2946
intro 14978
intro 14979
mp 546 2946 14980
intro 14981
dne 14982
+ 590 17
= 14984 14584
imp 14985 89
all 14986
imp 14987 89
= 13852 17
imp 14989 89
all 14990
+ 13304 127
= 1457 14992
imp 14993 89
all 14994
imp 14995 89
* 8 13268
+ 14997 112
= 14984 14998
spec 14994 8 2946
* 18 13299
+ 15001 127
= 3114 15002
* 5 13268
+ 15004 112
subst 10144 590 15005 2946 10253
* 17 13299
+ 15007 127
+ 15008 1
= 15009 15002
* 13299 5
= 1 15011
refl 13852
law 15013
subst 15012 13852 17 2946 15014
subst 3693 17 13852 15015 3695
+ 15008 15011
= 15017 1
* 1 7403
+ 7922 112
+ 7404 15020
+ 5 15021
+ 7955 15022
+ 15019 15023
+ 1 15024
= 1 15002
= 15002 1
+ 7404 7922
+ 5 15028
+ 7955 15029
+ 15019 15030
+ 1 15031
+ 15032 112
+ 7425 6248
+ 17 15034
+ 7957 15035
+ 8688 15036
+ 5 15037
+ 15038 127
= 15039 1
+ 15031 112
+ 1 15041
+ 15037 127
+ 5 15043
= 15044 8
= 15043 1
+ 15030 112
+ 15019 15047
+ 15036 127
+ 8688 15049
+ 8688 1
= 15050 15051
= 15049 1
+ 15029 112
+ 7955 15054
+ 15035 127
+ 7957 15056
+ 7957 1
= 15057 15058
= 15056 1
+ 15028 112
+ 5 15061
+ 15034 127
+ 17 15063
= 15064 25
+ 15034 1
+ 6248 1
+ 7425 15067
= 15066 15068
+ 7562 5
+ 15070 1
+ 7562 8
= 15071 15072
all 15073
spec 23 7404 2946
spec 15074 7922 15075
spec 15069 112 15076
refl 15062
law 15078
subst 15065 15061 15021 15077 15079
+ 15035 1
+ 17 15066
= 15081 15082
+ 112 8
= 159 15084
all 15085
spec 23 5 2946
spec 15086 15028 15087
spec 15083 112 15088
subst 15060 15062 15022 15080 15089
refl 15055
law 15091
subst 15059 15054 15022 15090 15092
+ 15036 1
+ 7957 15081
= 15094 15095
+ 8103 5
+ 15097 1
+ 8103 8
= 15098 15099
all 15100
spec 23 7955 2946
spec 15101 15029 15102
spec 15096 112 15103
subst 15053 15055 15023 15093 15104
refl 15048
law 15106
subst 15052 15047 15023 15105 15107
+ 15037 1
+ 8688 15094
= 15109 15110
+ 8695 5
+ 15112 1
+ 8695 8
= 15113 15114
all 15115
spec 23 15019 2946
spec 15116 15030 15117
spec 15111 112 15118
subst 15046 15048 15024 15108 15119
refl 15042
law 15121
subst 15045 15041 15024 15120 15122
+ 15038 1
+ 5 15109
= 15124 15125
spec 23 1 2946
spec 22 15031 15127
spec 15126 112 15128
subst 15040 15042 15025 15123 15129
= 15002 10437
= 15001 1
+ 7403 446
+ 51 15133
* 13 15134
+ 5 17
+ 7395 590
+ 51 15137
* 15136 15138
= 15139 1
+ 15019 7955
+ 1 15141
+ 15142 15029
+ 8688 7957
+ 5 15144
+ 15145 15035
= 15146 1
+ 15141 15029
+ 1 15148
+ 15144 15035
+ 5 15150
= 15151 8
+ 15144 1
+ 8688 15058
= 15153 15154
spec 15116 7955 15117
spec 15155 15029 15156
refl 15149
law 15158
subst 15152 15148 15031 15157 15159
+ 15145 1
+ 5 15153
= 15161 15162
spec 22 15141 15127
spec 15163 15029 15164
subst 15147 15149 15032 15160 15165
* 1 15134
* 5 15134
+ 15167 15168
* 5 15138
* 17 15138
+ 15170 15171
= 15172 1
+ 15142 15168
+ 15145 15171
= 15175 15161
= 15171 1
* 5 15133
+ 4931 15178
* 17 51
* 17 15137
+ 15180 15181
= 15182 1
+ 5 15178
+ 17 15181
= 15185 25
+ 7395 1
* 17 15187
+ 7425 70
= 15188 15189
spec 8636 7403 8637
spec 15190 446 15191
refl 15184
law 15193
subst 15186 15178 15028 15192 15194
+ 1 15181
= 15182 15196
spec 53 5 2946
refl 15179
law 15199
subst 15197 4931 5 15198 15200
subst 15183 15184 15029 15195 15201
* 17 313
+ 15180 70
= 15203 15204
spec 8636 51 8637
spec 15205 15133 15206
subst 15177 15179 15029 15202 15207
refl 15174
law 15209
subst 15176 15168 15029 15208 15210
+ 1 15171
= 15172 15212
= 15170 1
* 1 15133
+ 52 15215
* 5 15137
+ 4931 15217
= 15218 1
+ 1 15215
+ 5 15217
= 15221 8
* 5 15187
+ 8688 59
= 15223 15224
spec 74 1 2946
spec 73 7403 15226
spec 15225 446 15227
refl 15220
law 15229
subst 15222 15215 15141 15228 15230
+ 1 15217
= 15218 15232
refl 15216
law 15234
subst 15233 52 1 4934 15235
subst 15219 15220 15142 15231 15236
* 5 313
+ 4931 59
= 15238 15239
spec 73 51 15226
spec 15240 15133 15241
subst 15214 15216 15142 15237 15242
refl 15169
law 15244
subst 15213 15167 15142 15243 15245
subst 15173 15174 15143 15211 15246
* 15136 1
+ 59 70
= 15248 15249
spec 80 1 2946
spec 79 5 15251
spec 15250 15134 15252
subst 15140 15169 15143 15247 15253
subst 15140 15143 15032 15166 15254
* 13 13268
* 15136 13299
= 15257 15248
= 13299 1
+ 15133 51
+ 15137 51
= 15261 1
+ 7403 2986
+ 7395 313
+ 51 15187
= 15264 15265
+ 7427 8
+ 7427 1
+ 5 15268
= 15267 15269
all 15270
spec 34 7403 2946
spec 15271 51 15272
spec 15266 446 15273
+ 7403 2983
+ 7395 2984
= 15276 15187
refl 15275
law 15278
subst 15277 2983 2986 2992 15279
+ 15137 1
+ 7395 1030
= 15281 15282
+ 7427 5
+ 15284 1
= 15285 15267
all 15286
spec 23 7403 2946
spec 15287 446 15288
spec 15283 51 15289
subst 15262 15275 15263 15280 15290
subst 15262 15263 15134 15274 15291
s 15133
= 1 15261
+ 15133 0
s 15295
+ 15137 0
s 15297
= 15298 193
add0 15133
law 15300
refl 15296
law 15302
subst 15299 15295 15133 15301 15303
addS 15133 0
law 15305
subst 15262 15296 15293 15304 15306
refl 15260
law 15308
subst 15294 15260 15293 15307 15309
= 13299 193
= 13298 1
+ 51 127
* 15313 446
* 2986 590
= 15315 1
+ 446 7403
spec 2990 7403 2991
+ 14681 7403
* 51 590
+ 15320 7395
+ 1 7395
= 15321 15322
spec 56 446 2946
refl 15319
law 15325
subst 15323 14681 446 15324 15326
= 8643 8645
spec 6338 127 6339
spec 15328 446 15329
subst 15316 15319 15317 15327 15330
subst 15316 15317 15133 15318 15331
= 13298 6303
= 638 1
+ 127 51
spec 9097 51 9098
= 1 2983
= 2983 1
s 4757
= 2995 193
add0 127
law 15341
refl 15339
law 15343
subst 15340 4757 127 15342 15344
addS 127 0
law 15346
subst 15338 15339 636 15345 15347
refl 15335
law 15349
subst 15337 15335 636 15348 15350
subst 15334 15335 15313 15336 15351
refl 13267
law 15353
subst 15333 636 15313 15352 15354
subst 15312 15314 15133 15332 15355
refl 13268
law 15357
subst 15311 13267 15133 15356 15358
subst 15259 15293 15260 15310 15359
subst 15259 15260 15134 15292 15360
refl 15256
law 15362
subst 15258 13268 15134 15361 15363
= 15001 13304
spec 14529 1 14530
refl 14997
law 15367
subst 15365 8 13 15366 15368
subst 15132 15256 15135 15364 15369
subst 15132 15135 15032 15255 15370
refl 14998
law 15372
subst 15131 14997 15032 15371 15373
subst 15027 15033 15025 15130 15374
subst 15026 14998 15025 15375 15373
+ 15022 15142
+ 6248 127
+ 7425 15378
+ 17 15379
+ 15380 15145
= 15381 1
+ 7955 15021
+ 15019 15383
+ 1 15384
+ 5 15385
+ 7957 15379
+ 8688 15387
+ 5 15388
+ 17 15389
= 15390 1
+ 5 15384
+ 1 15392
+ 17 15388
+ 5 15394
= 15395 8
= 15394 1
+ 5 15383
+ 15019 15398
+ 17 15387
+ 8688 15400
= 15401 15051
+ 17 15058
+ 7957 25
= 15403 15404
+ 5 113
= 15084 15406
all 15407
spec 34 5 2946
spec 15408 7955 15409
spec 15405 15021 15410
refl 15399
law 15412
subst 15402 15398 15023 15411 15413
+ 17 15051
+ 8688 25
= 15415 15416
spec 15408 15019 15409
spec 15417 15383 15418
subst 15397 15399 15024 15414 15419
refl 15393
law 15421
subst 15396 15392 15024 15420 15422
spec 15408 1 15409
spec 32 15384 15424
subst 15391 15393 15025 15423 15425
+ 15021 15142
+ 5 15427
+ 15379 15145
+ 17 15429
= 15430 25
= 15429 1
+ 7955 15020
+ 15019 15433
+ 1 15434
+ 7404 15435
+ 7957 15378
+ 8688 15437
+ 5 15438
+ 7425 15439
= 15440 1
+ 7404 15434
+ 1 15442
+ 7425 15438
+ 5 15444
= 15445 8
= 15444 1
+ 7404 15433
+ 15019 15448
+ 7425 15437
+ 8688 15450
= 15451 15051
+ 7425 15058
+ 7425 1
+ 7957 15454
= 15453 15455
+ 7562 1
+ 5 15457
= 15072 15458
all 15459
spec 34 7404 2946
spec 15460 7955 15461
spec 15456 15020 15462
refl 15449
law 15464
subst 15452 15448 15383 15463 15465
+ 7425 15051
+ 8688 15454
= 15467 15468
spec 15460 15019 15461
spec 15469 15433 15470
subst 15447 15449 15384 15466 15471
refl 15443
law 15473
subst 15446 15442 15384 15472 15474
+ 7425 8
+ 5 15454
= 15476 15477
spec 15460 1 15461
spec 15478 15434 15479
subst 15441 15443 15385 15475 15480
+ 15020 15142
+ 7404 15482
+ 15378 15145
+ 7425 15484
= 15485 15454
= 15484 1
+ 7955 112
+ 15019 15488
+ 1 15489
+ 7922 15490
+ 7957 127
+ 8688 15492
+ 5 15493
+ 6248 15494
= 15495 1
+ 7922 15489
+ 1 15497
+ 6248 15493
+ 5 15499
= 15500 8
= 15499 1
+ 7922 15488
+ 15019 15503
+ 6248 15492
+ 8688 15505
= 15506 15051
+ 6248 15058
+ 7957 15067
= 15508 15509
+ 6368 8
+ 5 6384
= 15511 15512
all 15513
spec 34 7922 2946
spec 15514 7955 15515
spec 15510 112 15516
refl 15504
law 15518
subst 15507 15503 15433 15517 15519
+ 6248 15051
+ 8688 15067
= 15521 15522
spec 15514 15019 15515
spec 15523 15488 15524
subst 15502 15504 15434 15520 15525
refl 15498
law 15527
subst 15501 15497 15434 15526 15528
+ 6248 8
+ 5 15067
= 15530 15531
spec 15514 1 15515
spec 15532 15489 15533
subst 15496 15498 15435 15529 15534
+ 112 15142
+ 7922 15536
+ 127 15145
+ 6248 15538
= 15539 15067
= 15538 1
+ 112 15141
+ 1 15542
+ 127 15144
+ 5 15544
= 15545 8
= 15544 1
+ 112 7955
+ 15019 15548
+ 127 7957
+ 8688 15550
= 15551 15051
= 128 10437
spec 15 112 2946
spec 15553 7955 15554
refl 15549
law 15556
subst 15552 15548 15488 15555 15557
+ 127 15051
+ 8688 128
= 15559 15560
+ 446 8
+ 5 2441
= 15562 15563
all 15564
spec 34 112 2946
spec 15565 15019 15566
spec 15561 7955 15567
subst 15547 15549 15489 15558 15568
refl 15543
law 15570
subst 15546 15542 15489 15569 15571
+ 5 128
= 6412 15573
spec 15565 1 15566
spec 15574 15141 15575
subst 15541 15543 15490 15572 15576
refl 15537
law 15578
subst 15540 15536 15490 15577 15579
+ 15378 1
+ 6248 128
= 15581 15582
+ 6368 5
+ 15584 1
= 15585 15511
all 15586
spec 23 7922 2946
spec 15587 112 15588
spec 15583 15142 15589
subst 15487 15537 15491 15580 15590
subst 15487 15491 15435 15535 15591
refl 15483
law 15593
subst 15486 15482 15435 15592 15594
+ 15379 1
+ 7425 15581
= 15596 15597
spec 15074 15020 15075
spec 15598 15142 15599
subst 15432 15483 15436 15595 15600
subst 15432 15436 15385 15481 15601
refl 15428
law 15603
subst 15431 15427 15385 15602 15604
+ 15380 1
+ 17 15596
= 15606 15607
spec 15086 15021 15087
spec 15608 15142 15609
subst 15382 15428 15386 15605 15610
subst 15382 15386 15025 15426 15611
+ 15022 13852
+ 15380 15011
= 15614 15606
= 15011 1
* 15134 1
* 15138 5
= 15618 1
* 15133 1
+ 55 15620
* 15137 5
+ 244 15622
= 15623 1
+ 1 15620
+ 5 15622
= 15626 8
= 15622 1
* 7403 1
+ 15629 7964
* 7395 5
+ 15631 7966
= 15632 1
+ 15019 7964
+ 8688 7966
= 15635 15051
refl 15634
law 15637
subst 15636 7964 7955 7970 15638
= 15632 8652
= 15631 1
* 127 7955
* 446 7957
= 15643 1
* 8006 446
* 7922 1
* 5 7964
= 15646 15647
spec 85 127 7961
spec 15648 446 15649
* 7905 446
* 7886 590
= 15652 6303
= 7964 7955
spec 66 127 2946
spec 15654 1 15655
refl 15651
law 15657
subst 15653 7905 8006 15656 15658
= 1 15652
spec 8354 1 8355
spec 7889 446 15661
subst 15660 15651 15642 15662 15658
subst 15644 15651 15645 15659 15663
subst 15644 15645 15019 15650 15664
* 127 7964
* 446 7966
= 15667 7964
refl 15666
law 15669
subst 15668 7964 7955 7970 15670
spec 8862 1 8863
subst 15641 15666 15642 15671 15672
subst 15641 15642 15019 15665 15673
refl 15630
law 15675
subst 15640 15629 15019 15674 15676
subst 15633 15634 15141 15639 15677
* 15137 1
+ 8860 6302
= 15679 15680
* 15284 1
+ 8886 59
= 15682 15683
all 15684
spec 80 7403 2946
spec 15685 446 15686
spec 15681 1 15687
subst 15628 15630 15141 15678 15688
refl 15625
law 15690
subst 15627 15620 15141 15689 15691
+ 1 15622
= 15623 15693
refl 15621
law 15695
subst 15694 55 1 8654 15696
subst 15624 15625 15142 15692 15697
* 15138 1
+ 55 15679
= 15699 15700
spec 6338 15133 6339
spec 15701 1 15702
subst 15619 15621 15142 15698 15703
= 15011 64
subst 15705 13268 15134 15361 15014
subst 15616 15617 15142 15704 15706
refl 15613
law 15708
subst 15615 13852 15142 15707 15709
+ 1 15011
= 15017 15711
= 15008 1
= 15008 10437
= 15007 1
= 15007 70
refl 15004
law 15717
subst 15716 13268 15134 15361 15718
subst 15715 15168 15029 15208 15719
refl 15005
law 15721
subst 15714 15004 15029 15720 15722
subst 15713 15054 15022 15090 15723
+ 15005 13852
refl 15725
law 15726
subst 15712 15005 15022 15724 15727
subst 15018 15613 15377 15710 15728
subst 15018 15377 15025 15612 15729
subst 15018 15025 14998 15376 15730
subst 15010 13852 17 15016 15731
subst 15003 15005 590 15006 15732
mp 14999 15000 15733
intro 15734
mp 14996 2946 15735
intro 15736
gen 15737
mp 14991 2946 15738
intro 15739
dne 15740
mp 14988 2946 15741
intro 15742
gen 15743
mp 543 14983 15744
intro 15745
dne 15746
mp 557 14977 15747
intro 15748
intro 15749
intro 15750
gen 15751
gen 15752
gen 15753
gen 15754
gen 15755
mp 567 14970 15756
intro 15757
+ 10137 17
* 741 15759
+ 112 15760
= 15761 1
* 1 8165
* 112 112
* 17 15764
* 1 15765
+ 17 8165
+ 5 15767
+ 15766 15768
+ 15763 15769
+ 7391 15770
+ 64 15771
* 5 15759
+ 15773 112
* 15774 636
+ 15775 17
= 1 15776
= 15776 1
+ 15766 15767
+ 15763 15779
+ 7391 15780
+ 64 15781
+ 15782 5
* 112 127
* 5 15784
* 127 127
* 112 15786
* 5 15787
+ 112 15784
+ 15788 15789
+ 15785 15790
+ 7438 15791
+ 8102 15792
+ 15793 17
= 15794 1
+ 15781 5
+ 64 15796
+ 15792 17
+ 8102 15798
= 15799 8189
= 15798 1
+ 15780 5
+ 7391 15802
+ 15791 17
+ 7438 15804
= 15805 7467
= 15804 1
+ 15779 5
+ 15763 15808
+ 15790 17
+ 15785 15810
+ 15785 1
= 15811 15812
= 15810 1
+ 15767 5
+ 15766 15815
+ 15789 17
+ 15788 15817
+ 15788 1
= 15818 15819
= 15817 1
+ 5 8165
+ 17 15822
+ 112 25
+ 17 113
= 15824 15825
all 15574
spec 34 17 2946
spec 15827 5 15828
spec 15826 8165 15829
+ 17 8166
+ 15784 17
+ 112 15832
= 15833 113
+ 15784 1
+ 1 15784
= 15835 15836
spec 15 8165 2946
spec 15837 5 15838
refl 15831
law 15840
subst 15834 8166 15822 15839 15841
+ 15789 1
+ 112 15835
= 15843 15844
spec 6414 8165 6415
spec 15845 5 15846
subst 15821 15831 15823 15842 15847
subst 15821 15823 15768 15830 15848
refl 15816
law 15850
subst 15820 15815 15768 15849 15851
+ 15790 1
+ 15788 15843
= 15853 15854
* 446 446
* 127 15856
* 17 15857
+ 15858 5
+ 15859 1
+ 15858 8
= 15860 15861
all 15862
spec 23 15766 2946
spec 15863 15767 15864
spec 15855 5 15865
subst 15814 15816 15769 15852 15866
refl 15809
law 15868
subst 15813 15808 15769 15867 15869
+ 15791 1
+ 15785 15853
= 15871 15872
* 17 7403
+ 15874 5
+ 15875 1
+ 15874 8
= 15876 15877
all 15878
spec 23 15763 2946
spec 15879 15779 15880
spec 15873 5 15881
subst 15807 15809 15770 15870 15882
refl 15803
law 15884
subst 15806 15802 15770 15883 15885
+ 15792 1
+ 7438 15871
= 15887 15888
spec 7843 15780 7844
spec 15889 5 15890
subst 15801 15803 15771 15886 15891
refl 15797
law 15893
subst 15800 15796 15771 15892 15894
+ 15793 1
+ 8102 15887
= 15896 15897
spec 9117 15781 9118
spec 15898 5 15899
subst 15795 15797 15772 15895 15900
= 15776 42
= 15775 1
+ 15763 17
+ 64 15904
+ 51 112
* 15905 15906
+ 15785 112
+ 8102 15908
* 15909 15313
= 15910 1
+ 64 7391
+ 15912 15780
+ 8102 7438
+ 15914 1
+ 8102 7467
= 15915 15916
spec 9117 7391 9118
spec 15917 15780 15918
* 64 15906
* 15904 15906
+ 15920 15921
* 8102 15313
* 15908 15313
+ 15923 15924
= 15925 1
+ 15912 15921
+ 15914 15924
= 15928 15915
= 15924 1
+ 15763 15766
+ 15931 15767
+ 15785 15788
+ 15933 1
+ 15785 15819
= 15934 15935
spec 15879 15766 15880
spec 15936 15767 15937
* 15763 15906
* 17 15906
+ 15939 15940
* 15785 15313
* 112 15313
+ 15942 15943
= 15944 1
+ 15931 15940
+ 15933 15943
= 15947 15934
= 15943 1
+ 15180 8165
* 112 51
+ 15951 15784
= 15952 15836
spec 53 17 2946
refl 15950
law 15955
subst 15953 15180 17 15954 15956
* 112 313
+ 15951 335
= 15958 15959
* 127 8
* 127 5
+ 15962 7905
= 15961 15963
all 15964
spec 74 17 2946
spec 15965 51 15966
spec 15960 112 15967
subst 15949 15950 15767 15957 15968
refl 15946
law 15970
subst 15948 15940 15767 15969 15971
+ 1 15943
= 15944 15973
= 15942 1
* 15763 51
* 15763 112
+ 15976 15977
* 15785 51
* 15785 127
+ 15979 15980
= 15981 1
+ 15763 15977
+ 15785 15980
= 15984 15812
= 15980 1
* 8165 112
* 1 15987
* 15784 127
* 5 15989
= 15990 59
* 15784 1
* 112 7905
= 15992 15993
* 15962 1
* 127 59
= 15995 15996
all 15997
spec 86 17 2946
spec 15998 112 15999
spec 15994 112 16000
refl 15988
law 16002
subst 15991 15987 15765 16001 16003
* 15785 1
* 5 15992
= 16005 16006
spec 85 8165 7961
spec 16007 112 16008
subst 15986 15988 15766 16004 16009
refl 15983
law 16011
subst 15985 15977 15766 16010 16012
+ 1 15980
= 15981 16014
spec 53 15763 2946
refl 15978
law 16017
subst 16015 15976 15763 16016 16018
subst 15982 15983 15931 16013 16019
* 15785 313
+ 15979 16005
= 16021 16022
* 15874 8
* 15874 5
* 15874 1
+ 16025 16026
= 16024 16027
all 16028
spec 74 15763 2946
spec 16029 51 16030
spec 16023 112 16031
subst 15975 15978 15931 16020 16032
refl 15941
law 16034
subst 15974 15939 15931 16033 16035
subst 15945 15946 15932 15972 16036
* 15908 1
+ 16005 335
= 16038 16039
* 15875 1
+ 16026 59
= 16041 16042
all 16043
spec 80 15763 2946
spec 16044 17 16045
spec 16040 15906 16046
subst 15930 15941 15932 16037 16047
subst 15930 15932 15780 15938 16048
refl 15927
law 16050
subst 15929 15921 15780 16049 16051
+ 1 15924
= 15925 16053
= 15923 1
* 64 51
+ 16056 8108
* 8102 51
+ 16058 8111
= 16059 1
+ 64 8108
+ 8102 8111
= 16062 8189
refl 16061
law 16064
subst 16063 8108 7391 8157 16065
+ 1 8111
= 16059 16067
spec 53 64 2946
refl 16057
law 16070
subst 16068 16056 64 16069 16071
subst 16060 16061 15912 16066 16072
* 8102 313
+ 16058 8153
= 16074 16075
spec 9077 51 9078
spec 16076 112 16077
subst 16055 16057 15912 16073 16078
refl 15922
law 16080
subst 16054 15920 15912 16079 16081
subst 15926 15927 15913 16052 16082
* 15909 1
+ 8153 16038
= 16084 16085
spec 8171 15904 8172
spec 16086 15906 16087
subst 15911 15922 15913 16083 16088
subst 15911 15913 15782 15919 16089
* 15905 380
* 15909 636
= 16092 16084
= 636 1
spec 15553 51 15554
= 1 15335
= 15335 1
= 15339 193
add0 112
law 16099
refl 3124
law 16101
subst 16098 3123 112 16100 16102
addS 112 0
law 16104
subst 16097 3124 380 16103 16105
refl 3118
law 16107
subst 16096 3118 380 16106 16108
subst 16094 3118 15906 16095 16109
refl 16091
law 16111
subst 16093 380 15906 16110 16112
* 1 636
= 15775 16114
= 15774 1
+ 64 15763
+ 16117 17
+ 8102 15785
+ 16119 1
+ 8102 15812
= 16120 16121
spec 9117 15763 9118
spec 16122 17 16123
= 15774 3114
= 15773 1
* 1 15822
* 5 25
+ 8102 59
= 16128 16129
spec 73 5 15226
spec 16130 8165 16131
= 15773 59
= 15759 1
= 15759 42
= 7905 8006
spec 66 112 2946
spec 16136 17 16137
refl 523
law 16139
subst 16135 430 8165 16138 16140
subst 16134 8166 15822 15839 16141
refl 526
law 16143
subst 16133 523 15822 16142 16144
subst 16126 16127 16117 16132 16145
refl 527
law 16147
subst 16125 526 16117 16146 16148
subst 16116 16118 15905 16124 16149
refl 528
law 16151
subst 16115 527 15905 16150 16152
subst 15903 16091 15907 16113 16153
subst 15903 15907 15782 16090 16154
refl 529
law 16156
subst 15902 528 15782 16155 16157
subst 15778 15783 15772 15901 16158
subst 15777 529 15772 16159 16157
+ 15766 15822
+ 15763 16161
+ 7391 16162
+ 64 16163
+ 17 16164
+ 17 15784
+ 15788 16166
+ 15785 16167
+ 7438 16168
+ 8102 16169
+ 112 16170
= 16171 1
+ 17 16163
+ 64 16173
+ 112 16169
+ 8102 16175
= 16176 8189
= 16175 1
+ 17 16162
+ 7391 16179
+ 112 16168
+ 7438 16181
= 16182 7467
= 16181 1
+ 17 16161
+ 15763 16185
+ 112 16167
+ 15785 16187
= 16188 15812
= 16187 1
+ 15766 15823
+ 112 16166
+ 15788 16192
= 16193 15819
refl 16191
law 16195
subst 16194 15823 15768 15830 16196
+ 112 15819
+ 15788 113
= 16198 16199
spec 15827 15766 15828
spec 16200 15822 16201
subst 16190 16191 15769 16197 16202
refl 16186
law 16204
subst 16189 16185 15769 16203 16205
+ 112 15812
+ 15785 113
= 16207 16208
spec 15827 15763 15828
spec 16209 16161 16210
subst 16184 16186 15770 16206 16211
refl 16180
law 16213
subst 16183 16179 15770 16212 16214
+ 112 7467
+ 7438 113
= 16216 16217
spec 15827 7391 15828
spec 16218 16162 16219
subst 16178 16180 15771 16215 16220
refl 16174
law 16222
subst 16177 16173 15771 16221 16223
+ 112 8189
+ 8102 113
= 16225 16226
spec 15827 64 15828
spec 16227 16163 16228
subst 16172 16174 15772 16224 16229
= 15761 113
= 15760 1
+ 1 6358
+ 51 16233
* 16234 15822
+ 5 7401
+ 51 16236
* 16237 16166
= 16238 1
+ 7391 15931
+ 64 16240
+ 15822 16241
+ 7438 15933
+ 8102 16243
+ 16166 16244
= 16245 1
+ 15766 8165
+ 15763 16247
+ 7391 16248
+ 64 16249
+ 5 16250
+ 15788 15784
+ 15785 16252
+ 7438 16253
+ 8102 16254
+ 17 16255
= 16256 1
+ 5 16249
+ 64 16258
+ 17 16254
+ 8102 16260
= 16261 8189
= 16260 1
+ 5 16248
+ 7391 16264
+ 17 16253
+ 7438 16266
= 16267 7467
= 16266 1
+ 5 16247
+ 15763 16270
+ 17 16252
+ 15785 16272
= 16273 15812
+ 17 15819
+ 15788 25
= 16275 16276
spec 15408 15766 15409
spec 16277 8165 16278
refl 16271
law 16280
subst 16274 16270 16161 16279 16281
+ 17 15812
+ 15785 25
= 16283 16284
spec 15408 15763 15409
spec 16285 16247 16286
subst 16269 16271 16162 16282 16287
refl 16265
law 16289
subst 16268 16264 16162 16288 16290
+ 17 7467
+ 7438 25
= 16292 16293
spec 15408 7391 15409
spec 16294 16248 16295
subst 16263 16265 16163 16291 16296
refl 16259
law 16298
subst 16262 16258 16163 16297 16299
+ 17 8189
+ 8102 25
= 16301 16302
spec 15408 64 15409
spec 16303 16249 16304
subst 16257 16259 16164 16300 16305
+ 8165 16241
+ 5 16307
+ 15784 16244
+ 17 16309
= 16310 25
= 16309 1
+ 8165 16240
+ 64 16313
+ 15784 16243
+ 8102 16315
= 16316 8189
= 16315 1
+ 8165 15931
+ 7391 16319
+ 15784 15933
+ 7438 16321
= 16322 7467
= 16321 1
+ 8165 15766
+ 15763 16325
+ 15784 15788
+ 15785 16327
= 16328 15812
spec 15837 15766 15838
refl 16326
law 16331
subst 16329 16325 16247 16330 16332
+ 15784 15812
+ 15785 15835
= 16334 16335
+ 7403 8
+ 7403 1
+ 5 16338
= 16337 16339
all 16340
spec 34 8165 2946
spec 16341 15763 16342
spec 16336 15766 16343
subst 16324 16326 16248 16333 16344
refl 16320
law 16346
subst 16323 16319 16248 16345 16347
+ 15784 7467
+ 7438 15835
= 16349 16350
spec 16341 7391 16342
spec 16351 15931 16352
subst 16318 16320 16249 16348 16353
refl 16314
law 16355
subst 16317 16313 16249 16354 16356
+ 15784 8189
+ 8102 15835
= 16358 16359
spec 16341 64 16342
spec 16360 16240 16361
subst 16312 16314 16250 16357 16362
refl 16308
law 16364
subst 16311 16307 16250 16363 16365
+ 16166 1
+ 17 15835
= 16367 16368
spec 15086 8165 15087
spec 16369 16241 16370
subst 16246 16308 16251 16366 16371
subst 16246 16251 16164 16306 16372
* 51 15822
* 16233 15822
+ 16374 16375
* 51 16166
* 16236 16166
+ 16377 16378
= 16379 1
+ 15822 16375
+ 16166 16378
= 16382 16367
= 16378 1
+ 7391 15766
+ 16117 16385
+ 7438 15788
+ 16119 16387
= 16388 1
+ 15763 16385
+ 64 16390
+ 15785 16387
+ 8102 16392
= 16393 8189
+ 15785 7467
+ 7438 15812
= 16395 16396
+ 15874 1
+ 5 16398
= 15877 16399
all 16400
spec 34 15763 2946
spec 16401 7391 16402
spec 16397 15766 16403
refl 16391
law 16405
subst 16394 16390 16240 16404 16406
spec 16122 16385 16123
subst 16389 16391 16241 16407 16408
* 6358 15822
+ 16127 16410
* 5 16166
* 7401 16166
+ 16412 16413
= 16414 1
+ 16117 16410
+ 16119 16413
= 16417 16120
= 16413 1
* 6358 5
* 6358 8165
+ 16420 16421
* 7401 17
* 7401 15784
+ 16423 16424
= 16425 1
+ 7391 16421
+ 7438 16424
= 16428 7467
= 16424 1
* 112 8165
* 1 16431
* 127 15784
* 5 16433
= 16434 59
= 16433 1
* 430 112
* 10137 127
= 16438 8006
refl 16437
law 16440
subst 16439 430 8165 16138 16441
= 1 16438
* 10137 1
* 127 335
= 16444 16445
spec 7890 17 7891
spec 16446 112 16447
subst 16443 16437 16431 16448 16441
subst 16436 16437 15987 16442 16449
subst 16436 15987 15765 16001 16450
refl 16432
law 16452
subst 16435 16431 15765 16451 16453
* 7401 1
* 5 7905
= 16455 16456
spec 85 112 7961
spec 16457 8165 16458
subst 16430 16432 15766 16454 16459
refl 16427
law 16461
subst 16429 16421 15766 16460 16462
+ 1 16424
= 16425 16464
= 16423 1
* 1 148
* 5 146
= 16468 59
spec 16136 5 16137
refl 16467
law 16471
subst 16469 148 7390 16470 16472
spec 16457 5 16458
subst 16466 16467 7391 16473 16474
refl 16422
law 16476
subst 16465 16420 7391 16475 16477
subst 16426 16427 16385 16463 16478
* 7401 25
+ 16423 16455
= 16480 16481
* 6247 8
* 6247 5
* 6247 1
+ 16484 16485
= 16483 16486
all 16487
spec 74 6358 2946
spec 16488 5 16489
spec 16482 8165 16490
subst 16419 16422 16385 16479 16491
refl 16416
law 16493
subst 16418 16410 16385 16492 16494
+ 1 16413
= 16414 16496
refl 16411
law 16498
subst 16497 16127 16117 16132 16499
subst 16415 16416 16386 16495 16500
* 16236 1
+ 59 16455
= 16502 16503
spec 79 6358 15251
spec 16504 15822 16505
subst 16384 16411 16386 16501 16506
subst 16384 16386 16241 16409 16507
refl 16381
law 16509
subst 16383 16375 16241 16508 16510
+ 1 16378
= 16379 16512
= 16377 1
* 51 8165
+ 244 16515
* 51 15784
+ 6260 16517
= 16518 1
+ 5 16515
+ 17 16517
= 16521 25
spec 56 8165 2946
refl 16520
law 16524
subst 16522 16515 8165 16523 16525
+ 1 16517
= 16518 16527
refl 16516
law 16529
subst 16528 244 5 8260 16530
subst 16519 16520 15822 16526 16531
* 51 25
+ 6260 55
= 16533 16534
spec 8083 5 8084
spec 16535 8165 16536
subst 16514 16516 15822 16532 16537
refl 16376
law 16539
subst 16513 16374 15822 16538 16540
subst 16380 16381 16242 16511 16541
* 16237 1
+ 55 16502
= 16543 16544
spec 6338 16233 6339
spec 16545 15822 16546
subst 16239 16376 16242 16542 16547
subst 16239 16242 16164 16373 16548
* 16234 523
* 16237 15759
= 16551 16543
refl 16550
law 16553
subst 16552 523 15822 16142 16554
* 1 15759
= 15760 16556
= 741 1
+ 16233 51
+ 16236 51
= 16560 1
+ 51 6358
+ 1 16562
+ 5 313
= 16564 5935
spec 34 1 2946
spec 33 51 16566
spec 16565 6358 16567
+ 6358 51
+ 1 16569
+ 7401 51
+ 5 16571
= 16572 8
+ 7401 1
+ 1 7401
= 16574 16575
spec 15 6358 2946
spec 16576 51 16577
refl 16570
law 16579
subst 16573 16569 16562 16578 16580
+ 16236 1
+ 5 16574
= 16582 16583
spec 22 6358 15127
spec 16584 51 16585
subst 16561 16570 16563 16581 16586
subst 16561 16563 16234 16568 16587
s 16233
= 1 16560
+ 16233 0
s 16591
+ 16236 0
s 16593
= 16594 193
add0 16233
law 16596
refl 16592
law 16598
subst 16595 16591 16233 16597 16599
addS 16233 0
law 16601
subst 16561 16592 16589 16600 16602
refl 16559
law 16604
subst 16590 16559 16589 16603 16605
= 741 193
= 643 1
* 15906 1
* 15313 5
= 16610 1
+ 55 335
+ 244 15962
= 16613 1
+ 1 335
+ 5 15962
= 16616 8
spec 16136 1 16137
refl 16615
law 16619
subst 16617 335 6358 16618 16620
+ 1 15962
= 16613 16622
refl 16612
law 16624
subst 16623 55 1 8654 16625
subst 16614 16615 16233 16621 16626
* 15313 1
+ 55 7905
= 16628 16629
spec 6338 112 6339
spec 16630 1 16631
subst 16611 16612 16233 16627 16632
= 643 64
refl 385
law 16635
subst 16634 380 15906 16110 16636
subst 16608 16609 16233 16633 16637
refl 522
law 16639
subst 16607 385 16233 16638 16640
subst 16558 16589 16559 16606 16641
subst 16558 16559 16234 16588 16642
refl 524
law 16644
subst 16557 522 16234 16643 16645
subst 16232 16550 16235 16555 16646
subst 16232 16235 16164 16549 16647
refl 525
law 16649
subst 16231 524 16164 16648 16650
subst 15762 16165 15772 16230 16651
subst 15762 15772 529 16160 16652
gen 16653
gen 16654
gen 16655
gen 16656
mp 534 15758 16657
intro 16658
imp 501 14556
all 16660
imp 16661 89
all 16662
imp 16663 89
imp 204 16664
all 16665
spec 16665 1 2946
spec 92 1 2946
mp 92 16667 16668
intro 16669
imp 384 14556
all 16671
imp 16672 89
all 16673
imp 16674 89
imp 234 16675
imp 16665 16676
all 16677
= 7 0
imp 16679 89
all 16680
imp 16681 89
imp 16682 512
all 16683
imp 16684 89
all 16685
imp 16686 89
imp 97 16687
ind 16665
* 6 112
s 16690
* 16691 1
* 264 0
s 16693
= 16692 16694
imp 16695 89
all 16696
imp 16697 89
imp 16682 16698
all 16699
spec 16685 0 2946
spec 181 1 2946
imp 97 186
imp 262 16703
all 4611
spec 125 193 2946
spec 16705 0 16706
spec 16704 1 16707
mp 16682 16708 2946
spec 97 1 2946
mp 97 16709 16710
mp 180 16702 16711
intro 16712
dne 16713
intro 16714
gen 16715
mp 16700 16701 16716
intro 16717
intro 16718
mp 16688 16689 16719
spec 13811 5 13812
mp 102 16721 13814
mp 234 16722 2946
mp 204 2946 16723
* 13299 17
s 16725
= 14566 16726
imp 16727 89
all 16728
imp 16729 89
imp 2955 16730
all 16731
imp 16732 89
all 16733
imp 16734 89
* 462 5
= 16736 14765
imp 16737 89
all 16738
imp 16739 89
imp 16740 89
all 16741
* 592 5
= 16743 14776
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
all 16748
imp 16749 89
imp 4355 16750
imp 4212 16751
imp 13297 16752
imp 3096 16753
imp 12858 13347
imp 326 16755
all 16756
* 760 5
s 14801
= 16758 16759
imp 16760 89
all 16761
imp 16762 89
imp 16763 89
all 16764
imp 16765 89
imp 234 16766
imp 13424 16767
imp 16757 16768
imp 13343 16769
all 16770
= 313 597
imp 16772 89
all 16773
imp 16774 89
= 59 765
imp 16776 89
all 16777
imp 16778 89
imp 445 16779
imp 326 16780
all 16781
* 793 5
* 12582 1
s 16784
= 16783 16785
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
all 16790
imp 16791 89
imp 234 16792
imp 457 16793
imp 16782 16794
imp 16775 16795
all 16796
all 16797
spec 478 112 2946
spec 16798 17 16799
spec 16771 17 16800
spec 16754 5 16801
mp 441 16802 2946
mp 453 16803 2946
spec 92 17 2946
mp 4156 16804 16805
mp 815 16806 2946
= 7 638
imp 16808 89
all 16809
imp 16810 89
* 14906 17
s 16812
= 14938 16813
imp 16814 89
all 16815
imp 16816 89
imp 16811 16817
all 16818
imp 16819 89
all 16820
imp 16821 89
= 7 848
imp 16823 89
all 16824
imp 16825 89
* 13564 1
* 13595 17
s 16828
= 16827 16829
imp 16830 89
all 16831
imp 16832 89
imp 16826 16833
all 16834
imp 16835 89
all 16836
imp 16837 89
* 127 16813
+ 16839 17
* 14906 16840
s 16841
= 14938 16842
imp 16843 89
all 16844
imp 16845 89
imp 16811 16846
all 16847
* 17 14765
+ 16849 1
spec 16836 16850 2946
* 793 1
= 16852 5
imp 16853 89
all 16854
imp 16855 89
s 15011
* 14615 16857
* 112 16857
+ 16859 5
* 13299 16860
s 16861
= 1 16842
* 14906 1
s 16864
* 127 16865
+ 16866 1
* 14906 16867
s 16868
* 14908 16865
= 16869 16870
* 13595 1
s 16872
* 5 16873
+ 16874 1
* 13595 16875
s 16876
* 13595 5
s 16878
* 16879 16873
= 16877 16880
all 16881
spec 489 13299 2946
spec 16882 112 16883
spec 16871 5 16884
refl 16862
law 16886
subst 16863 16862 16858 16885 16887
imp 4427 89
* 14908 16813
= 14938 16890
imp 16891 89
all 16892
imp 16893 89
* 13595 446
s 16895
= 16852 16896
imp 16897 89
all 16898
imp 16899 89
* 16896 5
= 16852 16901
imp 16902 89
all 16903
imp 16904 89
imp 16900 16905
= 14858 17
imp 16907 89
all 16908
imp 16909 89
= 14858 69
imp 16911 89
all 16912
imp 16913 89
imp 16910 16914
all 16915
* 193 590
s 16917
spec 346 16918 2946
spec 16916 14615 16919
spec 16906 16857 16920
= 7 446
imp 16922 89
all 16923
imp 16924 89
= 16827 16896
imp 16926 89
all 16927
imp 16928 89
imp 14935 16929
spec 16930 1 2946
spec 210 1 2946
spec 209 127 16932
spec 349 1 2946
spec 348 127 16934
mp 16811 16935 2946
mp 3687 16933 16936
mp 16889 16937 2946
mp 16925 16931 16938
mp 14942 16921 16939
mp 16894 2946 16940
intro 16941
* 13595 112
s 16943
* 16896 16944
= 16827 16945
imp 16946 89
all 16947
imp 16948 89
subst 4387 1 127 2946 4436
* 848 765
s 16951
* 16952 1
= 16953 5
imp 16954 89
all 16955
imp 16956 89
* 16857 14615
= 1 16890
* 14908 1
* 1 14908
= 16960 16961
spec 66 14615 2946
spec 16962 16857 16963
refl 16858
law 16965
subst 16959 16858 16958 16964 16966
* 12552 1
= 16968 16813
imp 16969 89
all 16970
imp 16971 89
= 16953 16944
imp 16973 89
all 16974
imp 16975 89
* 16944 5
= 16953 16977
imp 16978 89
all 16979
imp 16980 89
imp 16976 16981
* 1022 798
s 16983
* 16984 1
= 16985 17
imp 16986 89
all 16987
imp 16988 89
= 16985 69
imp 16990 89
all 16991
imp 16992 89
imp 16989 16993
all 16994
spec 346 12523 2946
spec 16995 16857 16996
spec 16982 14615 16997
* 12523 17
= 16999 16857
spec 16970 17 2946
mp 17000 17001 2946
intro 17002
mp 16972 16998 17003
subst 16957 16958 16858 16967 17004
subst 16949 127 1 16950 17005
mp 16894 2946 17006
intro 17007
mp 16889 16942 17008
intro 17009
dne 17010
subst 16856 16858 16862 16888 17011
intro 17012
gen 17013
mp 16848 16851 17014
intro 17015
mp 16838 2946 17016
intro 17017
gen 17018
mp 16739 2946 17019
intro 17020
dne 17021
mp 16822 2946 17022
intro 17023
gen 17024
mp 16742 16807 17025
intro 17026
dne 17027
mp 16735 2946 17028
intro 17029
gen 17030
mp 16663 16724 17031
intro 17032
dne 17033
intro 17034
intro 17035
gen 17036
mp 16678 16720 17037
mp 16666 16670 17038
intro 17039
intro 17040
gen 17041
gen 17042
mp 521 16659 17043
intro 17044
s 148
* 17 17046
+ 17047 5
* 112 17048
s 17049
= 17050 1
* 17 17
* 5 17052
* 1 17053
+ 8200 8102
+ 17054 17055
+ 51 17056
s 430
* 17058 17046
= 1 17059
= 17059 1
+ 51 8102
+ 51 8200
* 17062 17063
+ 51 8165
+ 51 7390
* 17065 17066
= 17067 1
+ 17054 8102
+ 17063 17069
* 5 15765
+ 17071 8165
+ 17066 17072
= 17073 1
+ 8200 17069
+ 51 17075
+ 7390 17072
+ 51 17077
= 17078 313
+ 17071 1
+ 7390 17080
+ 7390 1
+ 17071 17082
= 17081 17083
+ 7437 8
+ 7437 1
+ 5 17086
= 17085 17087
all 17088
spec 34 8200 2946
spec 17089 17054 17090
spec 17084 8102 17091
refl 17076
law 17093
subst 17079 17075 17056 17092 17094
+ 17066 1
+ 51 17082
= 17096 17097
spec 5937 8200 5938
spec 17098 17069 17099
subst 17074 17076 17057 17095 17100
* 51 17063
* 8102 17063
+ 17102 17103
* 51 17066
* 8165 17066
+ 17105 17106
= 17107 1
+ 17063 17103
+ 17066 17106
= 17110 17096
= 17106 1
+ 8102 17054
+ 8165 1
+ 1 8165
= 17114 17115
spec 15 8102 2946
spec 17116 17054 17117
* 8102 8200
+ 16058 17119
* 8165 51
* 8165 7390
+ 17121 17122
= 17123 1
+ 8102 17119
+ 8165 17122
= 17126 17114
= 17122 1
* 1 17052
* 5 17129
* 5 15764
* 17 17131
= 17132 1
* 64 17052
spec 8155 17052 8156
* 59 17052
* 69 15764
* 1 15764
= 17137 17138
refl 17136
law 17140
subst 17139 59 64 8203 17141
= 1 17137
spec 84 17052 8208
subst 17143 17136 17130 17144 17141
subst 17133 17136 17134 17142 17145
subst 17133 17134 17054 17135 17146
* 17 8200
* 5 17148
* 112 7390
* 17 17150
= 17151 70
= 17150 1
* 8200 17
* 7390 1
* 5 335
= 17155 17156
spec 85 17 7961
spec 17157 17 17158
* 70 17
* 148 112
= 17161 6358
spec 9581 1 9582
refl 17160
law 17164
subst 17162 70 8200 17163 17165
= 1 17161
spec 15998 1 15999
spec 7929 17 17168
subst 17167 17160 17148 17169 17165
subst 17153 17160 17154 17166 17170
subst 17153 17154 17129 17159 17171
refl 17149
law 17173
subst 17152 17148 17129 17172 17174
spec 9590 8200 9591
subst 17128 17149 17130 17175 17176
subst 17128 17130 17054 17147 17177
refl 17125
law 17179
subst 17127 17119 17054 17178 17180
+ 1 17122
= 17123 17182
spec 53 8102 2946
refl 17120
law 17185
subst 17183 16058 8102 17184 17186
subst 17124 17125 17113 17181 17187
* 8165 313
+ 17121 8168
= 17189 17190
* 15784 8
* 15784 5
+ 17193 15992
= 17192 17194
all 17195
spec 74 8102 2946
spec 17196 51 17197
spec 17191 8200 17198
subst 17112 17120 17113 17188 17199
subst 17112 17113 17069 17118 17200
refl 17109
law 17202
subst 17111 17103 17069 17201 17203
+ 1 17106
= 17107 17205
= 17105 1
* 51 51
* 51 8200
+ 17208 17209
* 51 7390
+ 17208 17211
= 17212 1
+ 51 17209
+ 51 17211
= 17215 313
spec 56 8200 2946
refl 17214
law 17218
subst 17216 17209 8200 17217 17219
+ 1 17211
= 17212 17221
spec 56 51 2946
refl 17210
law 17224
subst 17222 17208 51 17223 17225
subst 17213 17214 17063 17220 17226
* 51 313
+ 17208 55
= 17228 17229
spec 8083 51 8084
spec 17230 8200 17231
subst 17207 17210 17063 17227 17232
refl 17104
law 17234
subst 17206 17102 17063 17233 17235
subst 17108 17109 17070 17204 17236
* 17065 1
+ 55 8168
= 17238 17239
spec 6338 8102 6339
spec 17240 17063 17241
subst 17068 17104 17070 17237 17242
subst 17068 17070 17057 17101 17243
* 17062 480
* 17065 17046
= 17246 17238
= 17046 1
+ 8200 51
+ 1 7390
= 17082 17250
spec 15 8200 2946
spec 17251 51 17252
s 8200
+ 7390 51
= 1 17255
= 17255 1
+ 8200 0
s 17258
+ 7390 0
s 17260
= 17261 193
add0 8200
law 17263
refl 17259
law 17265
subst 17262 17258 8200 17264 17266
addS 8200 0
law 17268
subst 17257 17259 17254 17267 17269
refl 17249
law 17271
subst 17256 17249 17254 17270 17272
= 17046 193
refl 480
law 17275
subst 17274 70 8200 17163 17276
subst 17248 17254 17249 17273 17277
subst 17248 17249 17063 17253 17278
refl 17245
law 17280
subst 17247 480 17063 17279 17281
* 1 17046
= 17059 17283
= 17058 1
+ 8102 51
spec 17116 51 17117
s 8102
+ 8165 51
= 1 17289
= 17289 1
+ 8102 0
s 17292
+ 8165 0
s 17294
= 17295 193
add0 8102
law 17297
refl 17293
law 17299
subst 17296 17292 8102 17298 17300
addS 8102 0
law 17302
subst 17291 17293 17288 17301 17303
refl 17286
law 17305
subst 17290 17286 17288 17304 17306
= 17058 193
refl 485
law 17309
subst 17308 69 8102 9583 17310
subst 17285 17288 17286 17307 17311
subst 17285 17286 17062 17287 17312
refl 486
law 17314
subst 17284 485 17062 17313 17315
subst 17061 17245 17064 17282 17316
subst 17061 17064 17057 17244 17317
subst 17060 486 17057 17318 17315
+ 17056 51
+ 7390 8165
+ 17071 17321
+ 17322 51
= 17323 1
+ 51 17055
+ 17054 17325
+ 17071 313
+ 51 17080
= 17327 17328
* 17 15787
+ 17330 8
+ 17330 1
+ 5 17332
= 17331 17333
all 17334
spec 34 17054 2946
spec 17335 51 17336
spec 17329 17055 17337
+ 17055 51
+ 17054 17339
+ 17321 51
+ 17071 17341
= 17342 17080
= 17341 1
+ 8200 17062
+ 7390 313
= 17346 17097
spec 17089 51 17090
spec 17347 8102 17348
+ 8200 17286
+ 7390 17289
= 17351 17082
refl 17350
law 17353
subst 17352 17286 17062 17287 17354
+ 17321 1
+ 7390 17114
= 17356 17357
+ 7437 5
+ 17359 1
= 17360 17085
all 17361
spec 23 8200 2946
spec 17362 8102 17363
spec 17358 51 17364
subst 17344 17350 17345 17355 17365
subst 17344 17345 17325 17349 17366
refl 17340
law 17368
subst 17343 17339 17325 17367 17369
+ 17322 1
+ 17071 17356
= 17371 17372
+ 17330 5
+ 17374 1
= 17375 17331
all 17376
spec 23 17054 2946
spec 17377 17055 17378
spec 17373 51 17379
subst 17324 17340 17326 17370 17380
subst 17324 17326 17057 17338 17381
s 17056
= 1 17323
+ 17056 0
s 17385
+ 17322 0
s 17387
= 17388 193
add0 17056
law 17390
refl 17386
law 17392
subst 17389 17385 17056 17391 17393
addS 17056 0
law 17395
subst 17324 17386 17383 17394 17396
refl 17320
law 17398
subst 17384 17320 17383 17397 17399
= 17050 193
= 17049 1
* 1 8102
+ 17403 5
+ 1 17404
* 17 17405
* 5 8165
+ 17407 17
+ 5 17408
* 112 17409
= 17410 1
* 17 17404
+ 70 17412
* 112 17408
+ 148 17414
= 17415 1
+ 8200 17412
+ 7390 17414
= 17418 17082
= 17414 1
* 17 17403
+ 17421 69
* 112 17407
+ 17423 430
= 17424 1
+ 17054 69
+ 17071 430
= 17427 17080
refl 17426
law 17429
subst 17428 69 8102 9583 17430
+ 1 430
= 17424 17432
= 17423 1
* 17 8102
* 1 17435
* 5 16431
= 17437 59
= 16431 1
* 8102 17
spec 9590 17 9591
* 69 17
= 16437 6358
refl 17442
law 17444
subst 17443 69 8102 9583 17445
= 1 16437
* 430 1
* 112 70
= 17448 17449
spec 15998 5 15999
spec 17450 17 17451
subst 17447 17442 17435 17452 17445
subst 17439 17442 17440 17446 17453
subst 17439 17440 17053 17441 17454
refl 17436
law 17456
subst 17438 17435 17053 17455 17457
* 8200 8102
spec 17157 8102 17158
* 70 8102
* 148 8165
= 17462 15763
refl 17461
law 17464
subst 17463 70 8200 17163 17465
= 1 17462
spec 7929 8102 17168
subst 17467 17461 17421 17468 17465
subst 17434 17461 17459 17466 17469
subst 17434 17459 17436 17460 17470
subst 17434 17436 17054 17458 17471
refl 17422
law 17473
subst 17433 17421 17054 17472 17474
subst 17425 17426 17069 17431 17475
+ 17407 1
* 112 17477
+ 17423 335
= 17478 17479
spec 15965 17403 15966
spec 17480 5 17481
subst 17420 17422 17069 17476 17482
refl 17417
law 17484
subst 17419 17412 17069 17483 17485
+ 1 17414
= 17415 17487
refl 17413
law 17489
subst 17488 70 8200 17163 17490
subst 17416 17417 17075 17486 17491
spec 15965 1 15966
spec 8635 17404 17493
subst 17411 17413 17075 17492 17494
subst 17411 17075 17056 17092 17495
= 17049 335
= 17048 1
+ 17404 1
+ 17408 5
= 17500 1
+ 17403 13
+ 17407 8
+ 5 17477
= 17503 17504
* 17 15784
+ 17506 8
+ 17506 1
+ 5 17508
= 17507 17509
all 17510
spec 34 17403 2946
spec 17511 1 17512
spec 17505 5 17513
+ 17403 8
+ 17407 18
= 17516 17477
refl 17515
law 17518
subst 17517 8 13 15366 17519
+ 17408 1
+ 17407 25
= 17521 17522
+ 17506 5
+ 17524 1
= 17525 17507
all 17526
spec 23 17403 2946
spec 17527 5 17528
spec 17523 1 17529
subst 17501 17515 17502 17520 17530
subst 17501 17502 17405 17514 17531
= 17048 13
= 17047 1
* 5 17063
* 17 17066
= 17536 1
+ 5 17403
spec 14529 17403 14530
* 5 8200
+ 4931 17540
* 17 7390
+ 15180 17542
= 17543 1
+ 5 17540
+ 17 17542
= 17546 25
= 17542 1
* 64 17
spec 8155 17 8156
* 59 17
* 69 112
= 17552 6358
refl 17551
law 17554
subst 17553 59 64 8203 17555
= 1 17552
spec 84 17 8208
subst 17557 17551 17540 17558 17555
subst 17548 17551 17549 17556 17559
subst 17548 17549 17403 17550 17560
refl 17545
law 17562
subst 17547 17540 17403 17561 17563
+ 1 17542
= 17543 17565
refl 17541
law 17567
subst 17566 4931 5 15198 17568
subst 17544 17545 17538 17564 17569
spec 15205 8200 15206
subst 17537 17541 17538 17570 17571
subst 17537 17538 17404 17539 17572
= 17047 70
refl 481
law 17575
subst 17574 480 17063 17279 17576
subst 17534 17535 17404 17573 17577
refl 482
law 17579
subst 17533 481 17404 17578 17580
subst 17498 17499 17405 17532 17581
refl 483
law 17583
subst 17497 482 17405 17582 17584
subst 17402 17406 17056 17496 17585
refl 484
law 17587
subst 17401 483 17056 17586 17588
subst 17051 17383 17320 17400 17589
subst 17051 17320 17057 17382 17590
subst 17051 17057 486 17319 17591
gen 17592
gen 17593
gen 17594
mp 490 17045 17595
intro 17596
* 11913 5
* 12523 1
s 17599
= 17598 17600
imp 17601 89
all 17602
imp 17603 89
imp 17604 89
all 17605
imp 17606 89
= 58 446
imp 17608 89
all 17609
spec 13296 193 2946
spec 317 1 2946
mp 317 17611 17612
imp 710 186
imp 13156 17614
spec 16705 17 16706
spec 17615 112 17616
+ 193 5
= 17618 17
spec 499 5 2946
+ 6 17
= 17621 1
+ 51 13
+ 168 5
= 1 17624
= 17624 1
+ 3092 5
= 17627 1
+ 51 18
= 17629 313
refl 5935
law 17631
subst 17630 8 13 15366 17632
+ 3092 1
+ 51 25
= 17634 17635
spec 5937 5 5938
spec 17636 1 17637
subst 17628 5935 17623 17633 17638
= 17624 13
= 168 1
+ 5 51
spec 14529 51 14530
= 1 3113
= 3113 1
s 4668
= 3122 193
refl 17646
law 17648
subst 17647 4668 5 4926 17649
addS 5 0
law 17651
subst 17645 17646 6 17650 17652
refl 17642
law 17654
subst 17644 17642 6 17653 17655
subst 17641 17642 5933 17643 17656
refl 7
law 17658
subst 17640 6 5933 17657 17659
subst 17626 5934 17623 17639 17660
subst 17625 7 17623 17661 17659
+ 313 5
spec 5937 1 5938
spec 5936 5 17664
= 17621 42
= 6 1
+ 1 51
spec 15 1 2946
spec 14 51 17669
= 1 17642
= 17642 1
+ 1 0
s 17673
= 17646 193
add0 1
law 17676
refl 17674
law 17678
subst 17675 17673 1 17677 17679
addS 1 0
law 17681
subst 17672 17674 193 17680 17682
refl 17668
law 17684
subst 17671 17668 193 17683 17685
subst 17667 17668 313 17670 17686
refl 17618
law 17688
subst 17666 193 313 17687 17689
subst 17622 17663 17623 17665 17690
subst 17622 17623 7 17662 17691
subst 17622 7 17 2946 17692
mp 17619 17620 17693
intro 17694
mp 501 17617 17695
mp 1311 17696 2946
mp 4355 17613 17697
* 13446 5
s 16968
= 17699 17700
imp 17701 89
all 17702
imp 17703 89
imp 17704 89
all 17705
imp 17706 89
* 11913 1
* 11912 11912
* 11912 17709
s 17710
= 17708 17711
imp 17712 89
all 17713
= 313 11912
imp 17715 89
all 17716
imp 17717 89
spec 428 458 2946
spec 10901 446 10902
mp 10891 17720 10904
mp 13343 17721 2946
mp 17718 17719 17722
* 638 765
s 17724
* 17725 5
s 16953
= 17726 17727
imp 17728 89
all 17729
imp 17730 89
imp 17731 89
all 17732
imp 17733 89
* 636 17
* 636 13445
* 17735 17736
+ 17737 5
* 13446 17738
= 17739 17700
imp 17740 89
all 17741
imp 17742 89
* 380 11912
* 10408 17744
+ 17745 1
spec 17732 17746 2946
* 11913 17746
* 12523 17745
s 17749
= 17748 17750
spec 17741 17745 2946
= 17739 1
* 11913 17745
+ 17754 17708
* 13446 17737
+ 17756 17699
= 17757 1
+ 17754 17711
* 13445 13445
* 13445 17760
s 17761
+ 17756 17762
= 17763 1
* 591 17745
s 17765
+ 17754 17766
* 12461 17737
s 17768
+ 17756 17769
= 17770 1
+ 11913 591
* 17772 17745
s 17773
+ 13446 12461
* 17775 17737
s 17776
* 1 17737
s 17778
= 17777 17779
= 1 12552
= 12552 1
+ 380 168
* 17783 590
s 17784
+ 636 380
* 17786 597
s 17787
= 17788 1
+ 11912 591
s 17790
= 1 17775
+ 13446 1
+ 13445 1
s 17794
= 17793 17795
spec 11 11912 2946
spec 17796 591 17797
refl 17772
law 17799
subst 17792 17772 17791 17798 17800
= 17788 193
* 17786 1
+ 646 385
= 17803 17804
+ 638 5
* 17806 1
+ 5069 59
= 17807 17808
all 17809
spec 80 380 2946
spec 17810 168 17811
spec 17805 590 17812
refl 17785
law 17814
subst 17802 17784 17790 17813 17815
subst 17789 17791 17772 17801 17816
s 6293
= 12552 17818
s 1446
= 1 17786
addS 380 17
law 17822
refl 17783
law 17824
subst 17821 17783 17820 17823 17825
= 638 193
+ 636 112
= 1 17828
refl 1446
law 17830
subst 17829 1446 127 2946 17831
refl 636
law 17833
subst 17827 127 1446 17832 17834
subst 15334 17820 17783 17826 17835
refl 12523
law 17837
subst 17819 636 17783 17836 17838
subst 17782 17785 17772 17817 17839
subst 17781 12523 17772 17840 17838
refl 17774
law 17842
subst 17780 17772 12523 17841 17843
+ 17754 17765
s 17845
+ 17756 17768
s 17847
= 17848 193
= 1 17776
* 17775 1
* 13446 1
* 12461 1
+ 17852 17853
= 17851 17854
+ 17725 5
* 17856 1
* 17725 1
+ 17858 59
= 17857 17859
all 17860
spec 80 11913 2946
spec 17861 591 17862
spec 17855 17745 17863
refl 17773
law 17865
subst 17850 17773 17845 17864 17866
refl 17846
law 17868
subst 17849 17845 17773 17867 17869
addS 17754 17765
law 17871
subst 17771 17846 17774 17870 17872
subst 17771 17774 17750 17844 17873
+ 17756 193
= 17763 17875
= 1 17768
= 17768 1
* 168 10408
* 590 17744
* 17879 17880
* 597 17736
* 1 17882
= 17883 17761
* 380 17735
= 1 17885
= 17885 1
* 380 278
* 636 11675
= 17889 646
refl 17888
law 17891
subst 17890 278 590 2946 17892
+ 17407 7390
+ 8102 17894
+ 5 17895
= 1 17889
= 17889 1
+ 5 8102
* 15906 17899
* 15313 15767
= 17901 1
+ 17899 17894
+ 15767 1
+ 17 17114
= 17904 17905
spec 15086 8102 15087
spec 17906 17894 17907
* 51 17899
* 112 17899
+ 17909 17910
* 51 15767
* 127 15767
+ 17912 17913
= 17914 1
+ 17899 17910
+ 15767 17913
= 17917 17904
= 17913 1
+ 7390 17407
+ 1 7437
= 17086 17921
spec 15 7390 2946
spec 17922 17407 17923
* 112 8102
+ 148 17925
* 127 8165
+ 146 17927
= 17928 1
+ 7390 17925
+ 7437 17927
= 17931 17086
= 17927 1
* 5 430
* 17 10137
= 17935 70
refl 17934
law 17937
subst 17936 430 8165 16138 17938
* 7390 17
* 7437 1
* 17 7905
= 17941 17942
spec 7930 112 7931
spec 17943 17 17944
* 148 17
* 146 112
= 17947 6358
refl 17946
law 17949
subst 17948 148 7390 16470 17950
= 1 17947
* 146 1
* 127 70
= 17953 17954
spec 7890 5 7891
spec 17955 17 17956
subst 17952 17946 17925 17957 17950
subst 17933 17946 17940 17951 17958
subst 17933 17940 17934 17945 17959
subst 17933 17934 17407 17939 17960
refl 17930
law 17962
subst 17932 17925 17407 17961 17963
+ 1 17927
= 17928 17965
refl 17926
law 17967
subst 17966 148 7390 16470 17968
subst 17929 17930 17920 17964 17969
* 127 25
+ 146 7905
= 17971 17972
* 446 8
+ 7886 7964
= 17974 17975
all 17976
spec 74 112 2946
spec 17977 5 17978
spec 17973 8102 17979
subst 17919 17926 17920 17970 17980
subst 17919 17920 17894 17924 17981
refl 17916
law 17983
subst 17918 17910 17894 17982 17984
+ 1 17913
= 17914 17986
= 17912 1
* 51 8102
+ 244 17989
+ 6260 16515
= 17991 1
+ 5 17989
+ 17 16515
= 17994 25
spec 56 8102 2946
refl 17993
law 17997
subst 17995 17989 8102 17996 17998
+ 1 16515
= 17991 18000
refl 17990
law 18002
subst 18001 244 5 8260 18003
subst 17992 17993 17899 17999 18004
spec 16535 8102 16536
subst 17988 17990 17899 18005 18006
refl 17911
law 18008
subst 17987 17909 17899 18007 18009
subst 17915 17916 17903 17985 18010
spec 16630 17899 16631
subst 17902 17911 17903 18011 18012
subst 17902 17903 17896 17908 18013
* 15906 278
* 15313 11675
= 18016 16628
= 11675 1
* 3092 5
* 15906 17
= 18020 1
+ 244 69
+ 6260 430
= 18023 1
+ 5 69
+ 17 430
= 18026 25
refl 18025
law 18028
subst 18027 69 8102 9583 18029
= 18023 17432
refl 18022
law 18032
subst 18031 244 5 8260 18033
subst 18024 18025 17899 18030 18034
= 16609 16612
spec 6338 17 6339
spec 18036 5 18037
subst 18021 18022 17899 18035 18038
= 11675 8200
refl 278
law 18041
subst 18040 168 3092 3137 18042
subst 18018 18019 17899 18039 18043
refl 18015
law 18045
subst 18017 278 17899 18044 18046
* 1 11675
= 17889 18048
subst 18049 380 15906 16110 17892
subst 17898 18015 17900 18047 18050
subst 17898 17900 17896 18014 18051
subst 17897 17888 17896 18052 17892
+ 5 7390
* 3092 18054
+ 17 7437
* 15906 18056
= 18057 1
+ 8102 17407
+ 18054 18059
+ 8165 17506
+ 18056 18061
= 18062 1
+ 7390 18059
+ 5 18064
+ 7437 18061
+ 17 18066
= 18067 25
= 18066 1
+ 8102 17920
+ 7437 17506
+ 8165 18071
= 18072 17114
refl 18070
law 18074
subst 18073 17920 17894 17924 18075
+ 7437 17114
+ 8165 17086
= 18077 18078
+ 7392 8
+ 7392 1
+ 5 18081
= 18080 18082
all 18083
spec 34 7390 2946
spec 18084 8102 18085
spec 18079 17407 18086
subst 18069 18070 17895 18076 18087
refl 18065
law 18089
subst 18068 18064 17895 18088 18090
+ 18056 1
+ 17 17086
= 18092 18093
spec 15086 7390 15087
spec 18094 18059 18095
subst 18063 18065 17896 18091 18096
* 51 18054
* 17 18054
+ 18098 18099
* 51 18056
* 112 18056
+ 18101 18102
= 18103 1
+ 18054 18099
+ 18056 18102
= 18106 18092
= 18102 1
+ 69 17542
* 112 7437
+ 430 18110
= 18111 1
+ 8102 17542
+ 8165 18110
= 18114 17114
= 18110 1
* 8102 112
spec 9590 112 9591
* 430 127
= 18119 8006
refl 17552
law 18121
subst 18120 69 8102 9583 18122
= 1 18119
spec 17450 112 17451
subst 18124 17552 17542 18125 18122
subst 18116 17552 18117 18123 18126
subst 18116 18117 17407 18118 18127
refl 18113
law 18129
subst 18115 17542 17407 18128 18130
+ 1 18110
= 18111 18132
refl 18109
law 18134
subst 18133 69 8102 9583 18135
subst 18112 18113 18059 18131 18136
* 112 25
+ 430 335
= 18138 18139
spec 15965 5 15966
spec 18140 7390 18141
subst 18108 18109 18059 18137 18142
refl 18105
law 18144
subst 18107 18099 18059 18143 18145
+ 1 18102
= 18103 18147
= 18101 1
+ 244 17211
* 51 7437
+ 6260 18151
= 18152 1
+ 5 17211
+ 17 18151
= 18155 25
spec 56 7390 2946
refl 18154
law 18158
subst 18156 17211 7390 18157 18159
+ 1 18151
= 18152 18161
refl 18150
law 18163
subst 18162 244 5 8260 18164
subst 18153 18154 18054 18160 18165
spec 16535 7390 16536
subst 18149 18150 18054 18166 18167
refl 18100
law 18169
subst 18148 18098 18054 18168 18170
subst 18104 18105 18060 18146 18171
spec 18036 18054 18037
subst 18058 18100 18060 18172 18173
subst 18058 18060 17896 18097 18174
* 3092 10408
* 15906 17735
= 18177 16609
= 17735 1
* 15906 5
* 15313 17
= 18181 1
+ 244 148
+ 6260 146
= 18184 1
+ 5 148
+ 17 146
= 18187 25
refl 18186
law 18189
subst 18188 148 7390 16470 18190
+ 1 146
= 18184 18192
refl 18183
law 18194
subst 18193 244 5 8260 18195
subst 18185 18186 18054 18191 18196
spec 16630 5 16631
subst 18182 18183 18054 18197 18198
= 17735 8200
refl 10408
law 18201
subst 18200 380 15906 16110 18202
subst 18179 18180 18054 18199 18203
refl 18176
law 18205
subst 18178 10408 18054 18204 18206
* 1 17735
= 17885 18208
refl 17879
law 18210
subst 18209 168 3092 3137 18211
subst 17887 18176 18055 18207 18212
subst 17887 18055 17896 18175 18213
subst 17887 17896 17888 18053 18214
subst 17887 17888 11912 17893 18215
subst 17886 17879 11912 18216 18211
* 13445 1
= 18218 17761
= 1 17882
= 17882 1
* 590 380
* 18222 11912
* 597 636
* 18224 13445
* 1 13445
= 18225 18226
spec 6294 380 6295
refl 18223
law 18229
subst 18227 18222 11912 18228 18230
= 1 18225
* 18224 1
* 597 646
= 18233 18234
spec 8374 380 8375
spec 18235 11912 18236
subst 18232 18223 17880 18237 18230
subst 18221 18223 17709 18231 18238
refl 17880
law 18240
subst 18220 17880 17709 18239 18241
refl 17710
law 18243
subst 18219 17709 17880 18242 18244
subst 17884 11912 17879 18217 18245
* 17735 1
* 12461 18247
* 17885 6292
= 18248 18249
* 12507 59
* 643 8485
= 18251 18252
all 18253
* 6233 59
* 952 70
= 18255 18256
all 18257
all 18258
spec 436 168 2946
spec 18259 590 18260
spec 18254 10408 18261
spec 18250 17744 18262
subst 17878 17881 17710 18246 18263
refl 17765
law 18265
subst 17877 17765 17710 18264 18266
refl 17759
law 18268
subst 17876 17710 17765 18267 18269
subst 17764 17767 17750 17874 18270
+ 17756 1
= 17757 18272
refl 17755
law 18274
subst 18273 17708 17711 2946 18275
subst 17758 17759 17750 18271 18276
+ 17737 1
* 13446 18278
+ 17756 17852
= 18279 18280
* 17725 8
+ 17726 17858
= 18282 18283
all 18284
spec 74 11913 2946
spec 18285 17745 18286
spec 18281 1 18287
subst 17753 17755 17750 18277 18288
mp 17751 17752 18289
intro 18290
mp 17743 17747 18291
intro 18292
mp 17734 2946 18293
intro 18294
gen 18295
mp 17714 17723 18296
intro 18297
dne 18298
mp 17707 2946 18299
intro 18300
gen 18301
mp 17610 17698 18302
intro 18303
dne 18304
mp 17607 2946 18305
intro 18306
gen 18307
mp 233 2946 18308
intro 18309
dne 18310
intro 18311
intro 18312
intro 18313
intro 18314
gen 18315
gen 18316
gen 18317
gen 18318
mp 479 17597 18319
intro 18320
* 10137 69
= 18322 1
* 112 83
* 112 69
* 127 18325
= 18326 1
* 112 8154
* 146 148
= 1 18329
spec 17955 70 17956
refl 432
law 18332
subst 18330 432 18328 18331 18333
= 18326 7905
= 18325 1
* 17 148
= 1 18337
= 18337 1
= 18337 70
refl 8154
law 18341
subst 18340 70 8200 17163 18342
subst 18339 17540 17403 17561 18343
subst 18338 8154 17403 18344 18342
* 17 64
= 17925 1
* 1 69
= 17934 59
refl 18348
law 18350
subst 18349 69 8102 9583 18351
* 8200 5
spec 17157 5 17158
* 70 5
= 17946 8200
refl 18355
law 18357
subst 18356 70 8200 17163 18358
= 1 17946
spec 7929 5 17168
subst 18360 18355 18346 18361 18358
subst 18347 18355 18353 18359 18362
subst 18347 18353 18348 18354 18363
subst 18347 18348 17403 18352 18364
= 18325 335
refl 83
law 18367
subst 18366 59 64 8203 18368
subst 18336 18346 17403 18365 18369
subst 18336 17403 8154 18345 18370
refl 18324
law 18372
subst 18335 83 8154 18371 18373
subst 18327 18328 432 18334 18374
spec 16446 59 16447
subst 18323 18324 432 18375 18376
gen 18377
gen 18378
gen 18379
gen 18380
mp 437 18321 18381
intro 18382
spec 419 1 2946
mp 326 18384 2946
* 17 17052
s 18386
= 979 18387
imp 18388 89
all 18389
imp 18390 89
s 59
* 6 18392
= 18393 423
spec 18389 18392 2946
s 64
* 193 18396
* 1 1
* 1 18398
s 18399
= 18397 18400
subst 4147 5 193 2946 4384
* 6 5
s 18403
* 12149 18404
= 18405 1
+ 18398 18399
+ 18398 18407
+ 18398 18408
+ 1 18409
+ 1 18410
+ 1 18411
+ 51 18412
+ 51 18413
* 193 193
* 193 18415
s 18416
* 6 6
* 6 18418
s 18419
= 1 18420
= 18420 1
+ 18413 51
+ 421 422
+ 421 18424
+ 421 18425
+ 5 18426
+ 5 18427
+ 5 18428
+ 51 18429
+ 18430 51
= 18431 1
+ 18412 51
+ 51 18433
+ 18429 51
+ 51 18435
= 18436 313
= 18435 1
+ 51 18411
+ 1 18439
spec 16565 18411 16567
+ 18411 51
+ 1 18442
+ 18428 51
+ 5 18444
= 18445 8
= 18444 1
+ 51 18410
+ 1 18448
spec 16565 18410 16567
+ 18410 51
+ 1 18451
+ 18427 51
+ 5 18453
= 18454 8
= 18453 1
+ 51 18409
+ 1 18457
spec 16565 18409 16567
+ 18409 51
+ 1 18460
+ 18426 51
+ 5 18462
= 18463 8
= 18462 1
+ 51 18408
+ 18398 18466
+ 421 313
+ 421 1
+ 51 18469
= 18468 18470
+ 17052 8
+ 17052 1
+ 5 18473
= 18472 18474
all 18475
spec 34 18398 2946
spec 18476 51 18477
spec 18471 18408 18478
+ 18408 51
+ 18398 18480
+ 18425 51
+ 421 18482
= 18483 18469
= 18482 1
+ 51 18407
+ 18398 18486
spec 18471 18407 18478
+ 18407 51
+ 18398 18489
+ 18424 51
+ 421 18491
= 18492 18469
= 18491 1
+ 51 18399
+ 18398 18495
spec 18471 18399 18478
+ 18399 51
+ 18398 18498
+ 422 51
+ 421 18500
= 18501 18469
+ 422 1
+ 1 422
= 18503 18504
spec 15 18399 2946
spec 18505 51 18506
refl 18499
law 18508
subst 18502 18498 18495 18507 18509
+ 18424 1
+ 421 18503
= 18511 18512
+ 17052 5
+ 18514 1
= 18515 18472
all 18516
spec 23 18398 2946
spec 18517 18399 18518
spec 18513 51 18519
subst 18494 18499 18496 18510 18520
subst 18494 18496 18486 18497 18521
refl 18490
law 18523
subst 18493 18489 18486 18522 18524
+ 18425 1
+ 421 18511
= 18526 18527
spec 18517 18407 18518
spec 18528 51 18529
subst 18485 18490 18487 18525 18530
subst 18485 18487 18466 18488 18531
refl 18481
law 18533
subst 18484 18480 18466 18532 18534
+ 18426 1
+ 421 18526
= 18536 18537
spec 18517 18408 18518
spec 18538 51 18539
subst 18465 18481 18467 18535 18540
subst 18465 18467 18457 18479 18541
refl 18461
law 18543
subst 18464 18460 18457 18542 18544
+ 18427 1
+ 5 18536
= 18546 18547
spec 22 18409 15127
spec 18548 51 18549
subst 18456 18461 18458 18545 18550
subst 18456 18458 18448 18459 18551
refl 18452
law 18553
subst 18455 18451 18448 18552 18554
+ 18428 1
+ 5 18546
= 18556 18557
spec 22 18410 15127
spec 18558 51 18559
subst 18447 18452 18449 18555 18560
subst 18447 18449 18439 18450 18561
refl 18443
law 18563
subst 18446 18442 18439 18562 18564
+ 18429 1
+ 5 18556
= 18566 18567
spec 22 18411 15127
spec 18568 51 18569
subst 18438 18443 18440 18565 18570
subst 18438 18440 18413 18441 18571
refl 18434
law 18573
subst 18437 18433 18413 18572 18574
+ 18430 1
+ 51 18566
= 18576 18577
spec 5937 18412 5938
spec 18578 51 18579
subst 18432 18434 18414 18575 18580
s 18413
= 1 18431
+ 18413 0
s 18584
+ 18430 0
s 18586
= 18587 193
add0 18413
law 18589
refl 18585
law 18591
subst 18588 18584 18413 18590 18592
addS 18413 0
law 18594
subst 18432 18585 18582 18593 18595
refl 18423
law 18597
subst 18583 18423 18582 18596 18598
= 18420 193
= 18419 1
+ 1 18398
+ 1 18602
+ 51 18603
* 313 18604
+ 5 421
+ 5 18606
+ 51 18607
* 5933 18608
= 18609 1
+ 1 18408
+ 18604 18611
+ 5 18425
+ 18608 18613
= 18614 1
+ 18603 18611
+ 51 18616
+ 18607 18613
+ 51 18618
= 18619 313
= 18618 1
+ 18602 18611
+ 1 18622
+ 18606 18613
+ 5 18624
= 18625 8
= 18624 1
+ 18398 18611
+ 1 18628
+ 421 18613
+ 5 18630
= 18631 8
+ 421 8
+ 5 18469
= 18633 18634
spec 18476 1 18477
spec 18635 18408 18636
refl 18629
law 18638
subst 18632 18628 18410 18637 18639
+ 18606 1
= 18641 18634
spec 22 18398 15127
spec 18642 18611 18643
subst 18627 18629 18411 18640 18644
refl 18623
law 18646
subst 18626 18622 18411 18645 18647
+ 18607 1
+ 5 18641
= 18649 18650
spec 22 18602 15127
spec 18651 18611 18652
subst 18621 18623 18412 18648 18653
refl 18617
law 18655
subst 18620 18616 18412 18654 18656
+ 18608 1
+ 51 18649
= 18658 18659
spec 5937 18603 5938
spec 18660 18611 18661
subst 18615 18617 18413 18657 18662
* 51 18604
* 1 18604
+ 18664 18665
* 51 18608
* 5 18608
+ 18667 18668
= 18669 1
+ 18604 18665
+ 18608 18668
= 18672 18658
= 18668 1
* 1 18603
+ 52 18675
* 5 18607
+ 4931 18677
= 18678 1
+ 1 18675
+ 5 18677
= 18681 8
= 18677 1
* 1 18602
+ 18398 18684
* 5 18606
+ 421 18686
= 18687 18469
* 5 8
+ 421 59
= 18689 18690
spec 73 1 15226
spec 18691 18398 18692
refl 18685
law 18694
subst 18688 18684 18407 18693 18695
spec 18691 18602 18692
subst 18683 18685 18408 18696 18697
refl 18680
law 18699
subst 18682 18675 18408 18698 18700
+ 1 18677
= 18678 18702
refl 18676
law 18704
subst 18703 52 1 4934 18705
subst 18679 18680 18611 18701 18706
spec 15240 18603 15241
subst 18674 18676 18611 18707 18708
refl 18671
law 18710
subst 18673 18665 18611 18709 18711
+ 1 18668
= 18669 18713
= 18667 1
* 51 18603
+ 17208 18716
* 51 18607
+ 17208 18718
= 18719 1
+ 51 18716
+ 51 18718
= 18722 313
= 18718 1
* 51 18602
+ 55 18725
* 51 18606
+ 244 18727
= 18728 1
+ 1 18725
+ 5 18727
= 18731 8
= 18727 1
* 51 18398
+ 55 18734
* 51 421
+ 244 18736
= 18737 1
+ 1 18734
+ 5 18736
= 18740 8
spec 56 18398 2946
refl 18739
law 18743
subst 18741 18734 18398 18742 18744
+ 1 18736
= 18737 18746
refl 18735
law 18748
subst 18747 55 1 8654 18749
subst 18738 18739 18602 18745 18750
spec 8083 1 8084
spec 8082 18398 18752
subst 18733 18735 18602 18751 18753
refl 18730
law 18755
subst 18732 18725 18602 18754 18756
+ 1 18727
= 18728 18758
refl 18726
law 18760
subst 18759 55 1 8654 18761
subst 18729 18730 18603 18757 18762
spec 8082 18602 18752
subst 18724 18726 18603 18763 18764
refl 18721
law 18766
subst 18723 18716 18603 18765 18767
+ 1 18718
= 18719 18769
refl 18717
law 18771
subst 18770 17208 51 17223 18772
subst 18720 18721 18604 18768 18773
spec 17230 18603 17231
subst 18715 18717 18604 18774 18775
refl 18666
law 18777
subst 18714 18664 18604 18776 18778
subst 18670 18671 18612 18712 18779
spec 6338 1 6339
spec 6337 18604 18781
subst 18610 18666 18612 18780 18782
subst 18610 18612 18413 18663 18783
* 313 18415
* 5933 18418
= 18786 6335
= 18418 1
* 313 313
* 5933 5933
= 18790 1
+ 313 18602
spec 5936 18602 17664
* 1 313
+ 17228 18794
* 51 5933
* 5 5933
+ 18796 18797
= 18798 1
+ 313 18794
+ 5933 18797
= 18801 5934
= 18797 1
+ 52 18398
+ 4931 421
+ 1 421
= 18805 18806
refl 18804
law 18808
subst 18807 52 1 4934 18809
spec 15240 1 15241
subst 18803 18804 18602 18810 18811
refl 18800
law 18813
subst 18802 18794 18602 18812 18814
+ 1 18797
= 18798 18816
= 18796 1
+ 17208 244
= 18819 1
+ 51 55
+ 51 244
= 18822 313
refl 18821
law 18824
subst 18823 55 1 8654 18825
+ 1 244
= 18819 18827
refl 17229
law 18829
subst 18828 17208 51 17223 18830
subst 18820 18821 313 18826 18831
spec 17230 1 17231
subst 18818 17229 313 18832 18833
refl 18795
law 18835
subst 18817 17228 313 18834 18836
subst 18799 18800 18792 18815 18837
spec 6337 313 18781
subst 18791 18795 18792 18838 18839
subst 18791 18792 18604 18793 18840
* 313 193
* 5933 6
= 18843 6335
refl 18842
law 18845
subst 18844 193 313 17687 18846
* 1 6
= 18418 18848
refl 18415
law 18850
subst 18849 193 313 17687 18851
subst 18788 18842 18789 18847 18852
subst 18788 18789 18604 18841 18853
refl 18785
law 18855
subst 18787 18415 18604 18854 18856
* 1 18418
= 18419 18858
refl 18416
law 18860
subst 18859 193 313 17687 18861
subst 18601 18785 18605 18857 18862
subst 18601 18605 18413 18784 18863
refl 18417
law 18865
subst 18600 18416 18413 18864 18866
subst 18422 18582 18423 18599 18867
subst 18422 18423 18414 18581 18868
subst 18421 18417 18414 18869 18866
+ 51 313
+ 51 18602
* 18871 18872
+ 51 5933
+ 51 18606
* 18874 18875
= 18876 1
+ 1 18611
+ 51 18878
+ 18872 18879
+ 5 18613
+ 51 18881
+ 18875 18882
= 18883 1
+ 18602 18879
+ 51 18885
+ 18606 18882
+ 51 18887
= 18888 313
= 18887 1
+ 18398 18879
+ 1 18891
+ 421 18882
+ 5 18893
= 18894 8
= 18893 1
+ 18398 18878
+ 51 18897
+ 421 18881
+ 51 18899
= 18900 313
= 18899 1
spec 18635 18611 18636
subst 18902 18629 18411 18640 18903
refl 18898
law 18905
subst 18901 18897 18411 18904 18906
spec 18471 18878 18478
subst 18896 18898 18439 18907 18908
refl 18892
law 18910
subst 18895 18891 18439 18909 18911
spec 18642 18879 18643
subst 18890 18892 18440 18912 18913
subst 18890 18440 18413 18441 18914
refl 18886
law 18916
subst 18889 18885 18413 18915 18917
+ 18875 1
+ 51 18641
= 18919 18920
spec 5937 18602 5938
spec 18921 18879 18922
subst 18884 18886 18414 18918 18923
* 51 18872
* 313 18872
+ 18925 18926
* 51 18875
* 5933 18875
+ 18928 18929
= 18930 1
+ 18872 18926
+ 18875 18929
= 18933 18919
= 18929 1
+ 1 18407
+ 18872 18936
+ 5 18424
+ 18875 18938
= 18939 1
+ 18602 18936
+ 51 18941
+ 18606 18938
+ 51 18943
= 18944 313
= 18943 1
+ 18398 18936
+ 1 18947
+ 421 18938
+ 5 18949
= 18950 8
spec 18635 18407 18636
refl 18948
law 18953
subst 18951 18947 18611 18952 18954
spec 18642 18936 18643
subst 18946 18948 18878 18955 18956
refl 18942
law 18958
subst 18945 18941 18878 18957 18959
spec 18921 18936 18922
subst 18940 18942 18879 18960 18961
* 1 18872
+ 18925 18963
* 5 18875
+ 18928 18965
= 18966 1
+ 18872 18963
+ 18875 18965
= 18969 18919
= 18965 1
+ 52 18684
+ 4931 18686
= 18973 1
+ 1 18684
+ 5 18686
= 18976 8
refl 18975
law 18978
subst 18977 18684 18407 18693 18979
+ 1 18686
= 18973 18981
refl 18972
law 18983
subst 18982 52 1 4934 18984
subst 18974 18975 18936 18980 18985
spec 15240 18602 15241
subst 18971 18972 18936 18986 18987
refl 18968
law 18989
subst 18970 18963 18936 18988 18990
+ 1 18965
= 18966 18992
= 18928 1
+ 17208 18725
+ 17208 18727
= 18996 1
+ 51 18725
+ 51 18727
= 18999 313
refl 18998
law 19001
subst 19000 18725 18602 18754 19002
= 18996 18758
refl 18995
law 19005
subst 19004 17208 51 17223 19006
subst 18997 18998 18872 19003 19007
spec 17230 18602 17231
subst 18994 18995 18872 19008 19009
refl 18964
law 19011
subst 18993 18925 18872 19010 19012
subst 18967 18968 18937 18991 19013
spec 6337 18872 18781
subst 18935 18964 18937 19014 19015
subst 18935 18937 18879 18962 19016
refl 18932
law 19018
subst 18934 18926 18879 19017 19019
+ 1 18929
= 18930 19021
refl 18927
law 19023
subst 19022 18925 18872 19010 19024
subst 18931 18932 18880 19020 19025
* 18874 1
+ 55 6335
= 19027 19028
spec 6338 313 6339
spec 19029 18872 19030
subst 18877 18927 18880 19026 19031
subst 18877 18880 18414 18924 19032
* 193 1
s 19034
* 18871 19035
* 18874 18404
= 19037 19027
= 18404 1
+ 18602 51
+ 18606 51
= 19041 1
+ 51 18398
+ 1 19043
spec 16565 18398 16567
+ 18398 51
+ 1 19046
+ 421 51
+ 5 19048
= 19049 8
= 18469 18806
spec 15 18398 2946
spec 19051 51 19052
refl 19047
law 19054
subst 19050 19046 19043 19053 19055
spec 18642 51 18643
subst 19042 19047 19044 19056 19057
subst 19042 19044 18872 19045 19058
s 18602
= 1 19041
+ 18602 0
s 19062
+ 18606 0
s 19064
= 19065 193
add0 18602
law 19067
refl 19063
law 19069
subst 19066 19062 18602 19068 19070
addS 18602 0
law 19072
subst 19042 19063 19060 19071 19073
refl 19040
law 19075
subst 19061 19040 19060 19074 19076
= 18404 193
= 18403 1
* 313 1
* 5933 5
= 19081 1
+ 55 18398
+ 244 421
= 19084 18806
refl 19083
law 19086
subst 19085 55 1 8654 19087
spec 6337 1 18781
subst 19082 19083 18602 19088 19089
= 18403 64
refl 19034
law 19092
subst 19091 193 313 17687 19093
subst 19079 19080 18602 19090 19094
refl 19035
law 19096
subst 19078 19034 18602 19095 19097
subst 19039 19060 19040 19077 19098
subst 19039 19040 18872 19059 19099
refl 19036
law 19101
subst 19038 19035 18872 19100 19102
* 1 18404
= 18405 19104
s 193
= 12149 1
+ 313 51
+ 5933 51
= 19109 1
+ 51 17668
+ 51 17642
= 19112 313
refl 19111
law 19114
subst 19113 17668 313 17670 19115
spec 5936 51 17664
subst 19110 19111 18871 19116 19117
s 313
= 1 19109
+ 313 0
s 19121
+ 5933 0
s 19123
= 19124 193
add0 313
law 19126
refl 19122
law 19128
subst 19125 19121 313 19127 19129
addS 313 0
law 19131
subst 19110 19122 19119 19130 19132
refl 19108
law 19134
subst 19120 19108 19119 19133 19135
= 12149 193
refl 19106
law 19138
subst 19137 193 313 17687 19139
subst 19107 19119 19108 19136 19140
subst 19107 19108 18871 19118 19141
* 19106 19035
refl 19143
law 19144
subst 19105 19106 18871 19142 19145
subst 18406 19036 18873 19103 19146
subst 18406 18873 18414 19033 19147
subst 18406 18414 18417 18870 19148
subst 18401 193 5 18402 19149
mp 18394 18395 19150
intro 19151
mp 18391 2946 19152
intro 19153
gen 19154
mp 196 18385 19155
intro 19156
dne 19157
intro 19158
gen 19159
mp 429 18383 19160
intro 19161
spec 198 1 2946
spec 9499 1 9500
mp 326 19164 2946
subst 4387 1 0 2946 4436
mp 9497 19165 19166
intro 19167
mp 192 19163 19168
intro 19169
gen 19170
mp 420 19162 19171
intro 19172
imp 407 89
all 19174
= 13832 17
imp 19176 89
all 19177
imp 19178 89
imp 19179 89
imp 691 19180
imp 19181 89
imp 19182 89
all 19183
imp 19184 89
* 193 5
spec 397 19186 2946
spec 19185 17 19187
imp 699 89
all 19189
imp 19190 89
spec 19189 1 2946
imp 13839 699
* 459 1
+ 19194 5
= 19195 590
imp 19196 89
all 19197
imp 19198 89
imp 19199 89
imp 11640 19200
imp 19201 89
imp 19202 11649
all 19203
= 400 597
imp 19205 89
all 19206
imp 19207 89
imp 19208 89
imp 268 19209
imp 19210 89
= 597 270
imp 19212 89
all 19213
imp 19214 89
imp 19215 89
imp 268 19216
imp 19217 89
imp 19211 19218
all 19219
all 19220
spec 411 112 2946
spec 19221 17 19222
spec 19204 5 19223
spec 19193 1 19224
mp 407 19225 2946
mp 277 19192 19226
intro 19227
mp 19191 2946 19228
intro 19229
gen 19230
mp 19175 19188 19231
intro 19232
dne 19233
gen 19234
gen 19235
gen 19236
mp 418 19173 19237
intro 19238
mp 406 2946 13978
intro 19240
dne 19241
mp 268 2946 19242
mp 404 2946 2946
intro 19244
intro 19245
mp 406 2946 19246
intro 19247
dne 19248
spec 542 1 2946
= 1 13991
subst 19251 400 127 2946 13999
subst 10371 400 270 14000 19252
mp 271 19250 19253
intro 19254
mp 544 2946 19255
intro 19256
gen 19257
mp 403 19249 19258
intro 19259
dne 19260
mp 274 19243 19261
intro 19262
intro 19263
gen 19264
gen 19265
gen 19266
gen 19267
mp 412 19239 19268
intro 19269
= 386 168
imp 19271 89
all 19272
imp 19273 89
imp 19274 89
imp 384 19275
imp 19276 89
imp 19277 89
all 19278
imp 19279 89
imp 396 19280
all 19281
= 7 168
imp 19283 89
all 19284
imp 19285 89
+ 979 5
= 19287 0
imp 19288 89
all 19289
imp 19290 89
imp 19291 89
imp 19286 19292
imp 19293 89
imp 19294 89
all 19295
imp 19296 89
ind 396
+ 58 0
= 19299 0
imp 19300 89
all 19301
imp 19302 89
imp 19303 89
imp 317 19304
imp 19305 89
spec 19295 0 2946
mp 317 2946 17612
* 193 0
+ 19309 0
= 19310 0
spec 19301 0 2946
* 6 0
+ 19313 0
= 19314 1
mul0 193
law 19316
add0 19309
law 19318
subst 19315 19309 0 19317 19319
mp 19311 19312 19320
intro 19321
mp 19303 19308 19322
intro 19323
mp 19306 19307 19324
intro 19325
mp 19297 19298 19326
+ 646 5
= 19328 380
imp 19329 89
all 19330
imp 19331 89
imp 19332 89
imp 2955 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
mp 390 2946 2946
intro 19339
intro 19340
mp 392 2946 19341
intro 19342
dne 19343
+ 5069 5
= 19345 636
imp 19346 89
all 19347
imp 19348 89
imp 19349 89
imp 16811 19350
imp 19351 89
imp 19352 89
all 19353
imp 19354 89
= 6 380
imp 19356 89
= 11852 636
imp 19358 89
all 19359
imp 19360 89
+ 646 168
= 19362 380
imp 19363 89
all 19364
imp 19365 89
imp 19366 89
imp 19361 19367
imp 19368 89
spec 19353 6 2946
imp 17641 89
= 11857 5
imp 19372 89
all 19373
imp 19374 89
imp 19371 19375
imp 4609 19376
spec 210 6 2946
spec 19377 380 19378
mp 13173 19379 2946
mp 19357 19380 2946
mp 19361 2946 19381
+ 385 6
= 19383 168
spec 19364 1 2946
+ 643 168
= 19386 1
s 386
s 14021
= 19389 193
refl 19388
law 19391
subst 19390 386 17 2946 19392
addS 385 5
law 19394
subst 19387 19388 168 19393 19395
mp 19384 19385 19396
intro 19397
mp 19366 19382 19398
intro 19399
mp 19369 19370 19400
intro 19401
mp 19355 2946 19402
intro 19403
+ 646 0
= 19405 380
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 10895 19410
imp 19411 89
spec 19353 0 2946
spec 317 112 2946
mp 10895 2946 19414
* 380 193
+ 19416 0
= 19417 168
spec 19407 193 2946
+ 14432 0
= 19420 1
+ 385 380
= 14277 1
+ 64 1
+ 64 168
= 19424 19425
= 1 636
= 1 168
refl 6
law 19429
subst 19428 6 380 2946 19430
refl 380
law 19432
subst 19427 380 6 19431 19433
+ 58 6
refl 19435
law 19436
subst 19426 6 380 19434 19437
subst 19423 19383 168 19396 19438
mulS 380 1
law 19440
add0 19416
law 19442
subst 19421 19416 19422 19441 19443
subst 19421 19422 168 19439 19444
mp 19418 19419 19445
intro 19446
mp 19409 19415 19447
intro 19448
mp 19412 19413 19449
intro 19450
mp 19355 2946 19451
intro 19452
mp 19357 19404 19453
intro 19454
dne 19455
mp 19355 2946 19456
intro 19457
gen 19458
mp 389 19344 19459
intro 19460
dne 19461
intro 19462
mp 392 2946 14168
intro 19464
dne 19465
mp 384 19463 19466
mp 19338 2946 19467
intro 19468
gen 19469
mp 395 2946 19470
intro 19471
dne 19472
intro 19473
gen 19474
mp 19282 19327 19475
gen 19476
mp 398 19270 19477
intro 19478
= 8 380
imp 19480 89
all 19481
imp 19482 89
imp 19483 365
imp 326 19484
all 19485
imp 19486 369
imp 19487 89
imp 19488 89
imp 326 19489
imp 19490 89
imp 19491 89
all 19492
imp 19493 89
imp 377 19494
all 19495
imp 216 89
all 19497
imp 19498 89
imp 19499 365
imp 326 19500
all 19501
imp 19502 200
imp 19503 89
imp 19504 89
imp 326 19505
imp 19506 89
imp 19507 89
all 19508
imp 19509 89
ind 377
= 59 168
imp 19512 89
all 19513
imp 19514 89
imp 19499 19515
imp 326 19516
all 19517
imp 102 89
imp 19518 19519
imp 19520 89
imp 19521 89
imp 317 19522
imp 19523 89
spec 19508 193 2946
= 313 0
imp 19526 89
all 19527
imp 19528 89
spec 181 0 2946
imp 108 326
imp 322 19531
all 19532
spec 125 51 2946
spec 19533 1 19534
spec 19532 0 19535
mp 326 19536 2946
mp 19499 19537 2946
mp 19529 19530 19538
intro 19539
dne 19540
intro 19541
intro 19542
gen 19543
mp 19518 2946 19544
mp 102 19545 13814
intro 19546
mp 19521 19308 19547
intro 19548
mp 19524 19525 19549
intro 19550
mp 19510 19511 19551
= 8 636
imp 19553 89
all 19554
imp 19555 89
imp 19556 365
imp 326 19557
all 19558
imp 710 89
imp 19559 19560
imp 19561 89
imp 19562 89
imp 326 19563
imp 19564 89
imp 19565 89
all 19566
imp 19567 89
* 5 168
= 313 19569
imp 19570 89
all 19571
imp 19572 89
* 17 380
= 59 19574
imp 19575 89
all 19576
imp 19577 89
imp 19483 19578
imp 326 19579
all 19580
= 113 19569
imp 19582 89
all 19583
imp 19584 89
imp 19585 89
imp 19581 19586
imp 19587 89
imp 19588 89
imp 19573 19589
imp 19590 89
spec 19566 18848 2946
= 313 168
imp 19593 89
all 19594
imp 19595 89
spec 333 1 2946
spec 332 6 19597
mp 326 19598 2946
spec 317 5 2946
mp 19596 19599 19600
mp 19573 2946 19601
imp 19428 89
= 70 112
imp 19604 89
all 19605
imp 19606 89
= 70 148
imp 19608 89
all 19609
imp 19610 89
imp 19607 19611
spec 346 1 2946
spec 345 5 19613
spec 19612 168 19614
imp 445 494
imp 326 19616
spec 19617 1 2946
mp 326 19618 2946
spec 348 17 16934
spec 209 168 16932
mp 19483 19621 2946
mp 19603 19622 2946
mp 384 19620 19623
mp 361 19619 19624
mp 365 19615 19625
mp 19578 2946 19626
intro 19627
= 64 19569
spec 19576 5 2946
= 8200 19574
subst 4387 1 168 2946 4436
* 1 380
= 385 19633
spec 66 168 2946
spec 19634 5 19635
subst 19631 168 1 19632 19636
mp 19629 19630 19637
intro 19638
mp 19578 2946 19639
intro 19640
mp 19603 19628 19641
intro 19642
dne 19643
intro 19644
intro 19645
gen 19646
mp 19581 2946 19647
= 8 19569
imp 19649 89
all 19650
imp 19651 89
spec 12966 1 12967
spec 14666 18848 19653
mp 121 19654 2946
spec 356 1 2946
spec 355 6 19656
mp 19596 19657 19600
mp 19652 19655 19658
mp 19585 19648 19659
intro 19660
mp 19588 19602 19661
intro 19662
mp 19591 19592 19663
intro 19664
intro 19665
mp 121 2946 2946
intro 19667
intro 19668
mp 370 2946 19669
intro 19670
dne 19671
mp 121 19666 19672
intro 19673
mp 368 2946 2946
intro 19675
intro 19676
mp 370 2946 19677
intro 19678
dne 19679
mp 368 19674 19680
intro 19681
mp 371 2946 2946
intro 19683
intro 19684
mp 373 2946 19685
intro 19686
dne 19687
mp 371 19682 19688
intro 19689
mp 373 2946 13134
intro 19691
dne 19692
mp 326 19690 19693
intro 19694
mp 374 19695 2946
mp 19568 2946 19696
intro 19697
gen 19698
mp 376 2946 19699
intro 19700
dne 19701
intro 19702
gen 19703
mp 19496 19552 19704
gen 19705
mp 379 19479 19706
intro 19707
+ 15180 1
= 19709 69
imp 19710 89
all 19711
imp 19712 89
= 25 15180
imp 19714 89
all 19715
imp 19716 89
= 113 15951
imp 19718 89
all 19719
imp 19720 89
+ 15951 1
= 19722 5
imp 19723 89
all 19724
imp 19725 89
imp 19726 121
imp 19721 19727
spec 14667 4931 14668
spec 19728 59 19729
= 5 4931
imp 4260 121
spec 110 5 2946
spec 19732 4931 19733
= 1 15180
refl 4931
law 19736
subst 19735 4931 5 15198 19737
mp 19731 19734 19738
mp 19717 19730 19739
= 19722 148
imp 19741 89
all 19742
imp 19743 89
imp 326 19744
imp 4156 19745
= 147 15962
imp 19747 89
all 19748
imp 19749 89
imp 108 19750
imp 4212 19751
all 19752
= 2441 112
imp 19754 89
all 19755
imp 19756 89
+ 6280 1
= 19758 148
imp 19759 89
all 19760
imp 19761 89
imp 108 19762
imp 19757 19763
all 19764
all 19765
spec 157 5 2946
spec 19766 5 19767
spec 19753 51 19768
spec 19746 1 19769
mp 4640 19770 13167
mp 326 19771 2946
mp 19713 19740 19772
intro 19773
gen 19774
gen 19775
mp 357 19708 19776
intro 19777
+ 3113 1
= 19779 17642
imp 19780 89
all 19781
imp 19782 89
= 6411 18
imp 19784 89
all 19785
imp 19786 89
imp 19787 14664
all 19788
spec 166 5 2946
spec 19789 1 19790
spec 164 51 19791
= 169 17642
imp 19793 89
all 19794
imp 19795 89
= 19779 168
imp 19797 89
all 19798
imp 19799 89
+ 3118 1
= 19801 380
imp 19802 89
all 19803
imp 19804 89
= 19801 5
imp 19806 89
all 19807
imp 19808 89
imp 4609 19809
imp 19805 19810
+ 15335 1
= 19812 17
imp 19813 89
all 19814
imp 19815 89
= 19812 5
imp 19817 89
all 19818
imp 19819 89
imp 108 19820
imp 19816 19821
all 19822
spec 125 17642 2946
spec 19823 6 19824
spec 19811 17668 19825
= 17642 6
imp 17645 19809
spec 110 17642 2946
spec 19828 6 19829
subst 19428 6 5933 17657 19430
subst 17645 5933 6 19831 17643
mp 19827 19830 19832
mp 19800 19826 19833
= 7 17642
imp 19835 89
all 19836
imp 19837 89
= 740 168
imp 19839 89
all 19840
imp 19841 89
imp 186 4609
imp 19842 19843
spec 4618 193 4619
spec 19844 17668 19845
mp 173 19846 2946
= 193 17668
imp 17667 186
spec 110 193 2946
spec 19849 17668 19850
subst 17671 17668 313 17670 17685
subst 17667 313 17668 19852 17687
mp 19848 19851 19853
mp 19838 19847 19854
mp 19796 19834 19855
mp 19783 19792 19856
intro 19857
gen 19858
gen 19859
mp 350 19778 19860
intro 19861
= 7905 430
imp 19863 89
all 19864
imp 19865 89
* 112 64
= 19867 69
spec 19864 64 2946
* 127 8102
= 19870 1
* 335 5
* 15962 17
= 19873 8200
refl 19872
law 19875
subst 19874 335 17 2946 19876
= 1 19873
spec 7890 1 7891
spec 15997 5 19879
subst 19878 19872 19867 19880 19876
subst 19871 19872 69 19877 19881
mp 19868 19869 19882
intro 19883
mp 19866 2946 19884
intro 19885
gen 19886
mp 338 2946 19887
intro 19888
dne 19889
intro 19890
gen 19891
gen 19892
gen 19893
mp 347 19862 19894
intro 19895
+ 17208 1
= 19897 69
imp 19898 89
all 19899
imp 19900 89
= 313 17208
imp 19902 89
all 19903
imp 19904 89
= 19897 5
imp 19906 89
all 19907
imp 19908 89
imp 19909 326
imp 19905 19910
spec 19533 17208 19534
spec 19911 59 19912
= 51 17208
= 51 1
imp 19915 326
spec 110 51 2946
spec 19916 17208 19917
= 1 17208
refl 17208
law 19920
subst 19919 17208 51 17223 19921
mp 19914 19918 19922
mp 19905 19913 19923
= 19897 148
imp 19925 89
all 19926
imp 19927 89
imp 326 19928
imp 571 19929
= 14724 15962
imp 19931 89
all 19932
imp 19933 89
imp 108 19934
imp 441 19935
all 19936
spec 14739 5 14740
spec 19937 51 19938
spec 19930 1 19939
mp 322 19940 2946
mp 326 19941 2946
mp 19901 19924 19942
intro 19943
intro 19944
gen 19945
gen 19946
mp 334 19896 19947
intro 19948
imp 97 317
spec 175 0 2946
spec 19950 1 19951
mp 97 19952 16710
gen 19953
mp 318 19949 19954
intro 19955
= 51 251
imp 19957 89
all 19958
imp 19959 89
imp 19960 89
imp 249 19961
imp 19962 89
= 51 270
imp 19964 89
all 19965
imp 19966 89
imp 19967 89
imp 268 19968
imp 19969 89
= 51 289
imp 19971 89
all 19972
imp 19973 89
imp 19974 89
imp 287 19975
imp 19976 89
imp 19970 19977
imp 262 19978
all 19979
all 19980
imp 19963 89
imp 19981 19982
imp 19983 89
imp 19984 89
imp 19963 19985
imp 19986 89
imp 19987 89
all 19988
imp 19989 89
spec 310 51 2946
s 17208
= 243 19992
imp 19993 89
all 19994
imp 19995 89
* 1 19992
+ 19997 51
= 51 19998
imp 19999 89
all 20000
imp 20001 89
imp 20002 89
imp 19996 20003
imp 20004 89
* 168 51
s 20006
= 7 20007
imp 20008 89
all 20009
imp 20010 89
* 1 20007
+ 20012 5
= 51 20013
imp 20014 89
all 20015
imp 20016 89
imp 20017 89
imp 20011 20018
imp 20019 89
* 281 51
s 20021
= 280 20022
imp 20023 89
all 20024
imp 20025 89
* 1 20022
+ 20027 278
= 51 20028
imp 20029 89
all 20030
imp 20031 89
imp 20032 89
imp 20026 20033
imp 20034 89
imp 20020 20035
imp 262 20036
all 20037
all 20038
imp 20005 89
imp 20039 20040
imp 20041 89
imp 20042 89
imp 20005 20043
imp 20044 89
spec 19988 51 2946
+ 242 0
= 20047 19992
spec 19994 0 2946
= 20047 1
+ 51 51
= 1 19992
= 19992 1
= 1 20051
= 20051 1
+ 51 0
s 20056
= 20057 193
refl 20057
law 20059
subst 20058 20056 51 4439 20060
addS 51 0
law 20062
subst 20055 20057 242 20061 20063
refl 20051
law 20065
subst 20054 20051 242 20064 20066
= 19992 193
refl 19992
law 20069
subst 20068 17208 51 17223 20070
subst 20053 242 20051 20067 20071
subst 20052 19992 20051 20072 20070
+ 20051 0
add0 20051
law 20075
= 20047 17673
refl 20047
law 20078
subst 20077 242 20051 20067 20079
subst 20050 20074 20051 20076 20080
subst 20050 20051 19992 20073 20081
mp 20048 20049 20082
intro 20083
mp 19996 2946 20084
* 0 19992
+ 20086 51
= 51 20087
spec 20000 0 2946
= 1 20087
= 20087 1
+ 0 51
spec 3 51 2946
= 20087 17668
= 20086 1
* 0 20051
spec 49 20051 2946
= 20086 48
refl 20086
law 20099
subst 20098 19992 20051 20072 20100
subst 20095 20096 0 20097 20101
refl 20087
law 20103
subst 20094 20086 0 20102 20104
subst 20091 20092 51 20093 20105
subst 20090 20087 51 20106 20104
mp 20088 20089 20107
intro 20108
mp 20002 20085 20109
intro 20110
mp 20005 2946 20111
mp 20039 2946 13224
mp 20005 20113 20111
intro 20114
mp 20042 20112 20115
intro 20116
mp 20045 20046 20117
intro 20118
mp 19990 19991 20119
intro 20120
mp 312 19956 20121
intro 20122
mp 186 2946 14508
intro 20124
dne 20125
intro 20126
gen 20127
gen 20128
mp 241 20123 20129
intro 20130
imp 4387 89
spec 209 5 16932
imp 369 361
spec 206 5 2946
spec 20134 1 20135
mp 200 20136 2946
mp 204 20133 20137
spec 19732 1 19733
subst 4387 1 5 2946 4436
mp 104 20139 20140
mp 108 2946 20141
intro 20142
mp 20132 20138 20143
intro 20144
gen 20145
gen 20146
mp 237 20131 20147
intro 20148
imp 117 89
= 221 220
* 112 193
= 220 20152
imp 20153 3672
imp 1311 20154
= 20152 221
= 112 5
imp 20156 20157
imp 14664 20158
all 20159
spec 226 5 2946
spec 20160 17 20161
spec 20155 1 20162
imp 19560 445
spec 206 17 2946
spec 20164 5 20165
mp 20150 20166 2946
mp 457 20163 20167
* 112 6
= 1 20169
refl 220
law 20171
subst 20170 220 221 2946 20172
mp 20151 20168 20173
subst 4147 5 17 20174 4384
mp 37 2946 20175
intro 20176
= 20152 220
imp 20178 3670
imp 132 20179
* 127 193
= 20181 221
= 127 5
imp 20182 20183
imp 12963 20184
all 20185
spec 226 17 2946
spec 20186 5 20187
spec 20180 1 20188
mp 117 20189 2946
mp 222 20190 2946
mp 37 2946 20191
intro 20192
mp 20150 20177 20193
intro 20194
dne 20195
intro 20196
gen 20197
gen 20198
gen 20199
mp 230 20149 20200
intro 20201
= 18848 0
= 127 128
= 1 4757
refl 3123
law 20206
subst 20205 3123 112 16100 20207
subst 20204 0 1 19166 20208
subst 9550 113 17 2946 20209
intro 20210
= 19424 0
= 8189 0
imp 20213 191
spec 218 64 2946
spec 20214 1 20215
+ 8102 5
= 20217 1
= 1 19569
mulS 1 5
law 20220
refl 18848
law 20222
subst 20219 18848 19424 20221 20223
subst 20218 18848 0 2946 20224
mp 20212 20216 20225
mp 191 20211 20226
intro 20227
+ 20169 18848
+ 20169 0
= 20229 20230
+ 1 19569
= 20232 17673
= 19569 0
imp 20233 20234
+ 1 19574
= 20236 13
= 19574 5
imp 20237 20238
all 20239
spec 46 18848 2946
spec 20240 0 20241
spec 20235 20169 20242
* 127 168
+ 20244 19569
= 20245 1
* 113 6
* 6410 168
= 20248 1
* 17 6
* 112 168
= 20251 1
+ 20244 0
= 1 20253
add0 20169
law 20255
refl 20230
law 20257
subst 20254 20230 20169 20256 20258
= 1 20244
refl 20169
law 20261
subst 20260 20169 20250 2946 20262
subst 20252 20169 20230 20259 20263
* 1 168
= 20248 20265
refl 20247
law 20267
subst 20266 113 17 2946 20268
subst 20249 20250 20230 20264 20269
+ 7390 112
+ 64 20271
+ 1 20272
= 1 20248
* 3114 5933
+ 5 127
* 20276 3092
= 20277 1
+ 1 64
+ 20279 20271
+ 17899 1
+ 5 8189
= 20281 20282
spec 22 64 15127
spec 20283 20271 20284
* 1 5933
* 112 5933
+ 20286 20287
* 5 3092
* 127 3092
+ 20289 20290
= 20291 1
+ 20279 20287
+ 17899 20290
= 20294 20281
= 20290 1
+ 112 7390
spec 15553 7390 15554
+ 15951 148
* 127 51
+ 20300 146
= 20301 1
+ 112 148
+ 127 146
= 20304 128
refl 20303
law 20306
subst 20305 148 7390 16470 20307
= 20301 18192
spec 53 112 2946
refl 20299
law 20311
subst 20309 15951 112 20310 20312
subst 20302 20303 20297 20308 20313
* 127 313
+ 20300 7905
= 20315 20316
spec 17977 51 17978
spec 20317 5 20318
subst 20296 20299 20297 20314 20319
subst 20296 20297 20271 20298 20320
refl 20293
law 20322
subst 20295 20287 20271 20321 20323
+ 1 20290
= 20291 20325
= 20289 1
+ 52 64
+ 4931 8102
+ 1 8102
= 20329 20330
refl 20328
law 20332
subst 20331 52 1 4934 20333
spec 15240 5 15241
subst 20327 20328 20279 20334 20335
refl 20288
law 20337
subst 20326 20286 20279 20336 20338
subst 20292 20293 20280 20324 20339
* 20276 1
+ 59 7905
= 20341 20342
spec 79 112 15251
spec 20343 5933 20344
subst 20278 20288 20280 20340 20345
subst 20278 20280 20273 20285 20346
* 3114 6
* 20276 168
= 20349 20341
refl 20348
law 20351
subst 20350 6 5933 17657 20352
spec 15553 1 15554
subst 20266 113 3114 20354 20268
subst 20249 20348 20275 20353 20355
subst 20249 20275 20273 20347 20356
subst 20274 20247 20273 20357 20268
+ 20271 20279
+ 7437 127
+ 20360 17899
= 20361 1
+ 64 112
+ 1 20363
+ 7390 20364
+ 8102 127
+ 5 20366
+ 7437 20367
= 20368 1
+ 7390 20363
+ 1 20370
+ 7437 20366
+ 5 20372
= 20373 8
+ 7437 8189
+ 8102 17086
= 20375 20376
spec 18084 64 18085
spec 20377 112 20378
refl 20371
law 20380
subst 20374 20370 20272 20379 20381
spec 18084 1 18085
spec 17088 20363 20383
subst 20369 20371 20273 20382 20384
+ 112 20279
+ 7390 20386
+ 127 17899
+ 7437 20388
= 20389 17086
= 20388 1
+ 112 64
+ 1 20392
+ 127 8102
+ 5 20394
= 20395 8
spec 15553 64 15554
refl 20393
law 20398
subst 20396 20392 20363 20397 20399
spec 15574 64 15575
subst 20391 20393 20364 20400 20401
refl 20387
law 20403
subst 20390 20386 20364 20402 20404
+ 20360 1
+ 7437 128
= 20406 20407
+ 7392 5
+ 20409 1
= 20410 18080
all 20411
spec 23 7390 2946
spec 20412 112 20413
spec 20408 20279 20414
subst 20362 20387 20365 20405 20415
subst 20362 20365 20273 20385 20416
+ 20271 18848
+ 20360 19569
= 20419 20406
= 19569 1
= 19569 59
subst 20422 6 5933 17657 20223
subst 20421 20286 20279 20336 20423
refl 20418
law 20425
subst 20420 18848 20279 20424 20426
= 20245 20232
= 20244 1
= 20244 7905
subst 20430 6 5933 17657 20262
subst 20429 20287 20271 20321 20431
refl 20229
law 20433
subst 20428 20169 20271 20432 20434
subst 20246 20418 20359 20427 20435
subst 20246 20359 20273 20417 20436
subst 20246 20273 20247 20358 20437
subst 20246 20247 20230 20270 20438
mp 20231 20243 20439
mp 20203 20228 20440
mp 3670 2946 20441
intro 20442
gen 20443
mp 116 2946 20444
intro 20445
dne 20446
intro 20447
intro 20448
gen 20449
gen 20450
gen 20451
mp 227 20202 20452
intro 20453
+ 5 193
= 20455 0
= 193 0
imp 20456 20457
imp 217 20458
all 20459
= 17673 0
imp 20461 1787
ind 217
mp 20462 20463 4599
= 9 0
nz 8
law 20466
s 18
= 20468 1
+ 17 6
= 1 20470
addS 5 1
law 20472
refl 20455
law 20474
subst 20471 20455 9 20473 20475
subst 20469 20455 0 2946 20476
mp 20465 20467 20477
intro 20478
dne 20479
intro 20480
intro 20481
gen 20482
mp 20460 20464 20483
gen 20484
mp 219 20454 20485
intro 20486
spec 12130 1 12131
mp 108 20488 2946
mp 187 20489 2946
mp 186 4621 20490
mp 204 20491 2946
mp 4604 4605 20492
intro 20493
dne 20494
intro 20495
intro 20496
gen 20497
gen 20498
mp 215 20487 20499
intro 20500
mp 192 19163 2946
spec 1303 1 2946
= 3780 1
= 1 133
refl 135
law 20506
subst 20505 135 17 2946 20507
subst 3693 17 135 20508 3695
= 3780 128
+ 51 3114
+ 112 193
+ 127 6
= 1 20513
= 20513 1
+ 112 313
+ 127 5933
= 20517 1
+ 51 113
+ 51 6410
= 20520 313
refl 20519
law 20522
subst 20521 113 3114 20354 20523
+ 127 313
+ 51 128
= 20525 20526
spec 15565 51 15566
spec 20527 1 20528
subst 20518 20519 20511 20524 20529
= 20513 128
refl 20512
law 20532
subst 20531 193 313 17687 20533
subst 20515 20516 20511 20530 20534
subst 20514 20512 20511 20535 20533
+ 15906 1
+ 15313 5
= 20538 1
+ 15313 1
= 20540 20526
spec 5937 112 5938
spec 20541 1 20542
subst 20539 20519 20511 20524 20543
= 3780 13
refl 740
law 20546
subst 20545 380 15906 16110 20547
subst 20504 20537 20511 20544 20548
subst 20504 20511 20512 20536 20549
subst 20510 193 5 18402 20550
subst 20504 135 17 20509 20551
mp 1264 20503 20552
intro 20553
mp 1305 2946 20554
intro 20555
gen 20556
mp 196 20502 20557
intro 20558
dne 20559
mp 1267 2946 20560
intro 20561
= 112 113
= 1 3123
refl 3121
law 20565
subst 20564 3121 17 3127 20566
subst 20563 0 1 19166 20567
subst 3250 25 5 2946 20568
mp 37 2946 20569
intro 20570
dne 20571
mp 1267 2946 20572
intro 20573
mp 192 20562 20574
intro 20575
dne 20576
mp 1267 2946 20577
intro 20578
gen 20579
mp 107 2946 20580
intro 20581
dne 20582
intro 20583
intro 20584
gen 20585
gen 20586
mp 211 20501 20587
intro 20588
= 8 168
imp 20590 89
all 20591
imp 20592 89
imp 238 20593
all 20594
imp 206 20595
all 20596
imp 97 89
imp 20598 19499
all 20599
ind 206
mp 97 2946 16710
intro 20602
dne 20603
intro 20604
gen 20605
mp 20600 20601 20606
= 25 380
imp 20608 89
all 20609
imp 20610 89
spec 175 1 2946
spec 174 17 20612
spec 20164 1 2946
= 637 6
imp 20615 89
all 20616
imp 20617 89
imp 710 20618
spec 175 17 2946
spec 20619 1 20620
mp 121 20621 2946
subst 2960 193 5 18402 20622
mp 1267 2946 20623
intro 20624
mp 369 20614 20625
mp 361 20613 20626
subst 19556 193 5 18402 20627
mp 20611 2946 20628
intro 20629
gen 20630
mp 196 20502 20631
intro 20632
dne 20633
mp 20593 2946 20634
intro 20635
spec 97 6 2946
subst 19483 0 1 19166 20637
mp 20593 2946 20638
intro 20639
mp 192 20636 20640
intro 20641
dne 20642
intro 20643
gen 20644
intro 20645
gen 20646
mp 20597 20607 20647
mp 207 20589 20648
intro 20649
imp 20457 89
= 6 193
imp 20652 89
all 20653
imp 20654 89
imp 20651 20655
imp 198 20656
all 20657
imp 1787 89
= 0 193
imp 20660 89
all 20661
imp 20662 89
imp 20659 20663
ind 198
mp 1787 2946 4598
intro 20666
dne 20667
intro 20668
mp 20664 20665 20669
= 193 193
spec 20653 1 2946
refl 193
law 20673
mp 20671 20672 20674
intro 20675
intro 20676
intro 20677
gen 20678
mp 20658 20670 20679
mp 199 20650 20680
intro 20681
spec 110 1 2946
spec 109 5 20683
subst 4147 5 1 2946 4384
mp 4387 20684 20685
mp 204 4622 20686
mp 4604 4605 20687
intro 20688
intro 20689
gen 20690
gen 20691
mp 190 20682 20692
intro 20693
nz 1
law 20695
= 20455 4668
+ 1 6
= 20698 17673
= 6 0
imp 20699 20700
+ 1 168
= 20702 13
= 168 5
imp 20703 20704
all 20705
spec 46 193 2946
spec 20706 0 20707
spec 20701 5 20708
= 20470 1
= 1 3121
refl 4668
law 20712
subst 20711 4668 5 4926 20713
subst 17626 5 4668 20714 2946
+ 17 5933
= 20716 1
+ 17 313
= 20718 17635
spec 15408 51 15409
spec 20719 1 20720
subst 20717 5935 17623 17633 20721
= 20470 25
subst 20723 193 313 17687 20475
subst 20710 16564 17623 20722 20724
subst 20710 17623 7 17662 20725
subst 20710 7 4668 20715 20726
mp 20697 20709 20727
mp 20457 20696 20728
mp 89 2946 20729
intro 20730
gen 20731
mp 179 2946 20732
intro 20733
dne 20734
intro 20735
gen 20736
mp 182 20694 20737
intro 20738
spec 19840 1 2946
+ 380 5
= 20741 193
= 1 135
refl 25
law 20744
subst 20743 25 5 2946 20745
subst 4147 5 25 20746 4384
= 20741 1
+ 51 42
s 25
s 135
= 1 20751
= 20751 1
+ 42 51
+ 5 112
+ 20755 51
= 20756 1
+ 1 3092
spec 16565 17 16567
+ 1 3113
+ 5 3118
= 20761 8
refl 20760
law 20763
subst 20762 3113 3092 3117 20764
+ 20755 1
= 20766 15406
spec 22 17 15127
spec 20767 51 20768
subst 20757 20760 20758 20765 20769
subst 20757 20758 20749 20759 20770
s 42
= 1 20756
+ 42 0
s 20774
+ 20755 0
s 20776
= 20777 193
add0 42
law 20779
refl 20775
law 20781
subst 20778 20774 42 20780 20782
addS 42 0
law 20784
subst 20757 20775 20772 20783 20785
refl 20754
law 20787
subst 20773 20754 20772 20786 20788
= 20751 193
spec 3115 1 3116
refl 20750
law 20792
subst 20790 25 42 20791 20793
subst 20753 20772 20754 20789 20794
subst 20753 20754 20749 20771 20795
subst 20752 20750 20749 20796 20793
+ 15906 5
= 20798 1
+ 51 135
= 20800 313
refl 17635
law 20802
subst 20801 25 42 20791 20803
= 20537 20519
spec 5937 17 5938
spec 20805 1 20806
subst 20799 17635 20749 20804 20807
= 20741 13
refl 169
law 20810
subst 20809 168 3092 3137 20811
subst 20748 17634 20749 20808 20812
subst 20748 20749 20750 20797 20813
subst 20742 25 5 20747 20814
mp 170 20740 20815
intro 20816
mp 19842 2946 20817
intro 20818
gen 20819
mp 107 2946 20820
intro 20821
dne 20822
intro 20823
gen 20824
gen 20825
mp 176 20739 20826
intro 20827
spec 130 1 2946
+ 113 5
= 20830 18
= 6411 113
= 6410 112
imp 20832 20833
= 12669 8
= 12668 5
imp 20835 20836
all 20837
spec 40 113 2946
spec 20838 17 20839
spec 20834 5 20840
+ 6410 17
= 20842 1
+ 1 20755
+ 133 5
= 1 20845
= 20845 1
+ 17 127
+ 20848 5
= 20849 1
+ 5 3114
spec 32 112 15424
+ 17 6410
= 20853 25
refl 15406
law 20855
subst 20854 113 3114 20354 20856
+ 20848 1
+ 17 128
= 20858 20859
spec 15086 112 15087
spec 20860 1 20861
subst 20850 15406 20851 20857 20862
subst 20850 20851 20844 20852 20863
= 20845 13
spec 15553 5 15554
refl 159
law 20867
subst 20865 135 20755 20866 20868
subst 20847 20766 20844 20864 20869
subst 20846 159 20844 20870 20868
+ 3114 5
+ 20276 17
= 20873 1
+ 1 135
+ 5 133
= 20876 8
refl 20875
law 20878
subst 20877 135 20755 20866 20879
+ 20276 1
= 20881 15573
spec 22 112 15127
spec 20882 5 20883
subst 20874 20875 20844 20880 20884
= 20842 42
refl 20830
law 20887
subst 20886 113 3114 20354 20888
subst 20843 20872 20844 20885 20889
subst 20843 20844 159 20871 20890
subst 20843 159 18 2946 20891
mp 20831 20841 20892
mp 114 20829 20893
intro 20894
mp 132 2946 20895
intro 20896
gen 20897
mp 162 2946 20898
intro 20899
dne 20900
intro 20901
gen 20902
gen 20903
gen 20904
mp 167 20828 20905
intro 20906
+ 7894 1
= 20908 146
imp 20909 89
all 20910
imp 20911 89
+ 7896 1
= 20913 7894
imp 20914 89
all 20915
imp 20916 89
+ 7390 7905
+ 7894 20918
= 20919 146
spec 20915 20918 2946
+ 7437 64
+ 7896 20922
= 20923 6358
= 1 14984
refl 553
law 20926
subst 20925 553 127 2946 20927
subst 10322 127 553 20928 10461
* 14984 5
+ 7437 20930
+ 7896 20931
* 14984 1
= 20932 20933
= 1 6410
refl 113
law 20936
subst 20935 113 17 2946 20937
subst 3693 17 113 20938 3695
= 20932 1
+ 7390 7392
+ 7955 20941
+ 64 20942
* 553 113
* 14984 6410
= 1 20945
= 20945 1
+ 5 446
* 20948 3114
+ 17 590
* 20950 20276
= 20951 1
+ 64 7390
+ 7955 7392
+ 20953 20954
+ 8102 7437
+ 7957 7409
+ 20956 20957
= 20958 1
+ 7390 20954
+ 64 20960
+ 7437 20957
+ 8102 20962
= 20963 8189
+ 7437 15058
+ 7957 17086
= 20965 20966
spec 18084 7955 18085
spec 20967 7392 20968
refl 20961
law 20970
subst 20964 20960 20942 20969 20971
+ 20956 1
= 20973 20376
spec 9117 7390 9118
spec 20974 20954 20975
subst 20959 20961 20943 20972 20976
* 5 3114
* 446 3114
+ 20978 20979
* 17 20276
* 590 20276
+ 20981 20982
= 20983 1
+ 20953 20979
+ 20956 20982
= 20986 20973
= 20982 1
+ 7964 7894
+ 7966 7896
= 20990 1
+ 7955 7894
+ 7957 7896
= 20993 15058
refl 20992
law 20995
subst 20994 7894 7392 7899 20996
+ 1 7896
= 20990 20998
refl 20989
law 21000
subst 20999 7964 7955 7970 21001
subst 20991 20992 20954 20997 21002
* 590 8
+ 7966 6302
= 21004 21005
spec 8045 1 8046
spec 21006 112 21007
subst 20988 20989 20954 21003 21008
refl 20985
law 21010
subst 20987 20979 20954 21009 21011
+ 1 20982
= 20983 21013
= 20981 1
+ 59 7390
+ 69 7437
= 21017 17921
refl 21016
law 21019
subst 21018 59 64 8203 21020
spec 72 112 8638
subst 21015 21016 20953 21021 21022
refl 20980
law 21024
subst 21014 20978 20953 21023 21025
subst 20984 20985 20955 21012 21026
* 20950 1
+ 70 6302
= 21028 21029
spec 8237 446 8238
spec 21030 3114 21031
subst 20952 20980 20955 21027 21032
subst 20952 20955 20943 20977 21033
* 20948 113
* 20950 6410
= 21036 21028
refl 21035
law 21038
subst 21037 113 3114 20354 21039
* 1 6410
= 20945 21041
spec 2990 5 2991
refl 20944
law 21044
subst 21042 553 20948 21043 21045
subst 20947 21035 20949 21040 21046
subst 20947 20949 20943 21034 21047
subst 20946 20944 20943 21048 21045
+ 7955 7390
+ 64 21050
+ 7392 21051
+ 7957 7437
+ 8102 21053
+ 7409 21054
= 21055 1
+ 7392 21050
+ 64 21057
+ 7409 21053
+ 8102 21059
= 21060 8189
= 21059 1
+ 7392 7390
+ 7955 21063
+ 7409 7437
+ 7957 21065
= 21066 15058
+ 7409 1
+ 1 7409
= 21068 21069
spec 15 7392 2946
spec 21070 7390 21071
refl 21064
law 21073
subst 21067 21063 20941 21072 21074
+ 7409 15058
+ 7957 21068
= 21076 21077
+ 7431 8
+ 7431 1
+ 5 21080
= 21079 21081
all 21082
spec 34 7392 2946
spec 21083 7955 21084
spec 21078 7390 21085
subst 21062 21064 20942 21075 21086
refl 21058
law 21088
subst 21061 21057 20942 21087 21089
+ 7409 8189
+ 8102 21068
= 21091 21092
spec 21083 64 21084
spec 21093 21050 21094
subst 21056 21058 20943 21090 21095
* 553 1
+ 7390 21097
+ 7392 21098
+ 7409 20931
= 21100 21068
= 20931 1
+ 64 7955
+ 7390 21103
+ 8102 7957
+ 7437 21105
= 21106 1
+ 7390 7955
+ 64 21108
+ 7437 7957
+ 8102 21110
= 21111 8189
spec 17922 7955 17923
refl 21109
law 21114
subst 21112 21108 21050 21113 21115
spec 20377 7955 20378
subst 21107 21109 21051 21116 21117
= 20931 17086
= 20930 1
* 20948 1
* 20950 5
= 21122 1
+ 59 7964
+ 69 7966
= 21125 1
+ 64 7964
+ 8102 7966
= 21128 8189
refl 21127
law 21130
subst 21129 7964 7955 7970 21131
= 21125 8652
refl 21124
law 21134
subst 21133 59 64 8203 21135
subst 21126 21127 21103 21132 21136
spec 21030 1 21031
subst 21123 21124 21103 21137 21138
= 20930 64
refl 21097
law 21141
subst 21140 553 20948 21043 21142
subst 21120 21121 21103 21139 21143
refl 21098
law 21145
subst 21119 21097 21103 21144 21146
subst 21102 21104 21051 21118 21147
refl 21099
law 21149
subst 21101 21098 21051 21148 21150
+ 1 20931
= 20932 21152
+ 7894 21098
refl 21154
law 21155
subst 21153 7894 7392 7899 21156
subst 20940 21099 21052 21151 21157
subst 20940 21052 20943 21096 21158
subst 20940 20943 20944 21049 21159
subst 20934 113 17 20939 21160
subst 20924 553 127 20929 21161
mp 20920 20921 21162
intro 21163
mp 20917 2946 21164
intro 21165
gen 21166
mp 116 2946 21167
intro 21168
dne 21169
mp 20912 2946 21170
intro 21171
gen 21172
mp 131 2946 21173
intro 21174
dne 21175
intro 21176
intro 21177
gen 21178
gen 21179
gen 21180
gen 21181
mp 158 20907 21182
intro 21183
+ 1177 1
= 21185 133
imp 21186 89
all 21187
imp 21188 89
+ 3441 1
= 21190 1177
imp 21191 89
all 21192
imp 21193 89
+ 1177 8
= 21195 133
spec 21192 8 2946
+ 3441 18
= 21198 3114
+ 14984 1
= 21198 21200
= 21198 1
+ 112 446
+ 5 21203
+ 1 21204
+ 553 113
+ 14984 6410
= 1 21207
= 21207 1
+ 20948 3114
+ 20950 20276
= 21211 1
+ 1 21203
+ 5 21213
spec 32 21203 15424
+ 446 3114
+ 5 21216
+ 590 20276
+ 17 21218
= 21219 25
= 21218 1
+ 1 1177
+ 5 3441
= 21223 8
spec 2990 112 2991
refl 21222
law 21226
subst 21224 1177 21203 21225 21227
+ 590 8
+ 5 1030
= 21229 21230
spec 5901 1 5902
spec 21231 112 21232
subst 21221 21222 21213 21228 21233
refl 21217
law 21235
subst 21220 21216 21213 21234 21236
+ 20950 1
+ 17 1030
= 21238 21239
spec 15086 446 15087
spec 21240 3114 21241
subst 21212 21217 21214 21237 21242
subst 21212 21214 21205 21215 21243
+ 20948 113
+ 20950 6410
= 21246 21238
refl 21245
law 21248
subst 21247 113 3114 20354 21249
+ 1 6410
= 21207 21251
refl 21206
law 21253
subst 21252 553 20948 21043 21254
subst 21209 21245 21210 21250 21255
subst 21209 21210 21205 21244 21256
subst 21208 21206 21205 21257 21254
+ 21203 13
+ 127 590
+ 21260 15136
= 21261 1
+ 1 20948
+ 112 21263
+ 5 20950
+ 127 21265
= 21266 1
+ 112 20948
+ 1 21268
+ 127 20950
+ 5 21270
= 21271 8
+ 127 25
= 21273 20859
spec 15565 5 15566
spec 21274 446 21275
refl 21269
law 21277
subst 21272 21268 21204 21276 21278
spec 15574 20948 15575
subst 21267 21269 21205 21279 21280
+ 446 13
+ 112 21282
+ 590 15136
+ 127 21284
= 21285 128
= 21284 1
+ 1 553
+ 5 14984
= 21289 8
refl 21288
law 21291
subst 21290 553 20948 21043 21292
spec 21231 5 21232
subst 21287 21288 21263 21293 21294
refl 21283
law 21296
subst 21286 21282 21263 21295 21297
+ 21260 1
+ 127 1030
= 21299 21300
+ 553 1
= 21302 15562
all 21303
spec 23 112 2946
spec 21304 446 21305
spec 21301 13 21306
subst 21262 21283 21264 21298 21307
subst 21262 21264 21205 21281 21308
+ 21203 8
+ 21260 18
= 21311 21299
refl 21310
law 21313
subst 21312 8 13 15366 21314
+ 1 18
= 21198 21316
refl 21195
law 21318
subst 21317 1177 21203 21225 21319
subst 21202 21310 21259 21315 21320
subst 21202 21259 21205 21309 21321
subst 21202 21205 21206 21258 21322
subst 21201 113 17 20939 21323
subst 21199 553 127 20929 21324
mp 21196 21197 21325
intro 21326
mp 21194 2946 21327
intro 21328
gen 21329
mp 116 2946 21330
intro 21331
dne 21332
mp 21189 2946 21333
intro 21334
gen 21335
mp 131 2946 21336
intro 21337
dne 21338
intro 21339
intro 21340
gen 21341
gen 21342
gen 21343
gen 21344
mp 145 21184 21345
intro 21346
= 6412 17
spec 19755 8 2946
+ 446 18
= 21350 1
= 21350 13
= 1 12668
subst 21353 6410 112 2946 12797
subst 4427 112 6410 21354 4429
+ 1 20276
+ 12668 5
= 1 21357
= 21357 1
+ 12970 5
= 21360 1
+ 5 10437
spec 32 127 15424
+ 17 553
= 21364 25
spec 9097 1 9098
refl 15573
law 21367
subst 21365 128 10437 21366 21368
+ 12970 1
+ 17 2441
= 21370 21371
spec 15086 127 15087
spec 21372 1 21373
subst 21361 15573 21362 21369 21374
subst 21361 21362 21356 21363 21375
= 21357 13
spec 9097 5 9098
refl 6411
law 21379
subst 21377 6410 20276 21378 21380
subst 21359 20881 21356 21376 21381
subst 21358 6411 21356 21382 21380
+ 127 13
+ 446 15136
= 21385 1
+ 5 12668
= 21387 8
refl 21251
law 21389
subst 21388 6410 20276 21378 21390
all 21231
spec 34 127 2946
spec 21392 1 21393
spec 15564 5 21394
subst 21386 21251 21356 21391 21395
= 21350 2441
refl 6412
law 21398
subst 21397 8 13 15366 21399
subst 21351 21384 21356 21396 21400
subst 21351 21356 6411 21383 21401
subst 21352 6410 112 21355 21402
subst 21351 113 17 20939 21403
mp 21348 21349 21404
intro 21405
mp 19757 2946 21406
intro 21407
gen 21408
mp 116 2946 21409
intro 21410
dne 21411
mp 14664 2946 21412
intro 21413
gen 21414
mp 116 2946 21415
intro 21416
dne 21417
intro 21418
intro 21419
gen 21420
gen 21421
gen 21422
mp 126 21347 21423
intro 21424
= 4668 1
spec 106 0 2946
= 3121 1
subst 21428 5 1 2946 4926
mp 21426 21427 21429
intro 21430
intro 21431
gen 21432
gen 21433
mp 111 21425 21434
intro 21435
= 17668 193
spec 100 51 2946
= 1 6
subst 21439 193 313 17687 20674
subst 17672 313 193 21440 17670
mp 21437 21438 21441
intro 21442
gen 21443
mp 103 21436 21444
intro 21445
spec 95 1 2946
spec 3 1 2946
mp 3 21447 21448
intro 21449
gen 21450
mp 98 21446 21451
intro 21452
= 17673 1
spec 90 0 2946
mp 21454 21455 17677
intro 21456
gen 21457
mp 93 21453 21458
intro 21459
* 69 193
* 17 221
= 21461 21462
imp 84 21463
all 21464
* 1 0
* 5 21466
= 1814 21467
ind 84
* 69 0
= 21470 1
* 5 0
* 17 0
= 21473 70
= 1 21472
mul0 1
law 21476
refl 21466
law 21478
subst 21475 21466 0 21477 21479
refl 21472
law 21481
subst 21474 0 21466 21480 21482
= 1 21473
mul0 5
law 21485
subst 21484 21472 0 21486 21482
subst 9497 21472 21467 21483 21487
mul0 59
law 21489
subst 21471 0 21467 21488 21490
mp 21468 21469 21491
* 430 6
= 21493 1
+ 82 69
* 430 5
+ 21496 430
= 21497 1
+ 83 69
+ 18325 430
= 21500 1
+ 59 5
* 17 21502
+ 69 17
* 112 21504
= 21505 335
= 1 20250
mulS 5 1
law 21508
refl 221
law 21510
subst 21507 221 21502 21509 21511
refl 21503
law 21513
subst 21506 21502 221 21512 21514
= 1 21505
+ 69 1
* 112 21517
+ 18325 335
= 21518 21519
spec 15965 59 15966
spec 21520 5 21521
subst 21516 21503 21499 21522 21514
subst 21501 21503 21462 21515 21523
= 21497 17432
refl 21495
law 21526
subst 21525 82 83 2946 21527
subst 21498 21499 21462 21524 21528
mulS 69 1
law 21530
subst 21494 21495 21462 21529 21531
intro 21532
gen 21533
mp 21465 21492 21534
gen 21535
gen 21536
mp 87 21460 21537
intro 21538
* 5002 5
= 21540 1
* 1 18
* 5 5002
= 21543 1
+ 8200 64
+ 7390 8102
= 21546 1
+ 70 64
+ 148 8102
+ 148 1
= 21549 21550
spec 66 1 2946
spec 65 5 21552
refl 21548
law 21554
subst 21551 64 59 21553 21555
= 21546 20330
spec 65 17 21552
refl 21545
law 21559
subst 21557 8200 70 21558 21560
subst 21547 21548 77 21556 21561
* 5 113
+ 7390 59
= 21563 21564
spec 73 17 15226
spec 21565 5 21566
subst 21544 21545 77 21562 21567
* 5002 1
* 1 5002
= 21569 21570
spec 66 18 2946
spec 21571 1 21572
subst 21541 21542 77 21568 21573
gen 21574
gen 21575
gen 21576
mp 81 21539 21577
intro 21578
* 17 20455
+ 69 220
= 21580 21581
imp 72 21582
all 21583
* 5 17673
+ 59 21472
= 21585 21586
ind 72
* 17 4668
= 21589 1
= 69 1
+ 59 0
+ 69 0
= 21593 21517
refl 21592
law 21595
subst 21594 0 21472 21487 21596
= 1 21593
add0 59
law 21599
subst 21598 21592 59 21600 21596
subst 21591 21592 21586 21597 21601
= 21589 70
refl 21585
law 21604
subst 21603 17673 1 17677 21605
subst 21590 59 21586 21602 21606
mp 21587 21588 21607
* 112 20470
= 21609 1
* 17 9
* 112 20468
= 21612 1
+ 68 17
* 112 18
+ 21615 112
= 21616 1
+ 71 17
+ 430 148
+ 21619 112
= 21620 1
+ 70 17
+ 69 21622
+ 148 112
+ 430 21624
+ 430 1
= 21625 21626
mulS 17 1
law 21628
subst 20170 220 21622 21629 20172
refl 21623
law 21631
subst 21627 21622 220 21630 21632
+ 21619 1
+ 430 21550
= 21634 21635
+ 10137 5
+ 21637 1
+ 10137 8
= 21638 21639
all 21640
spec 23 69 2946
spec 21641 70 21642
spec 21636 17 21643
subst 21621 21623 21581 21633 21644
= 21616 3114
refl 21614
law 21647
subst 21646 68 71 2946 21648
subst 21617 21618 21581 21645 21649
mulS 17 8
law 21651
subst 21613 21614 21581 21650 21652
= 21609 335
refl 21580
law 21655
subst 21654 20455 9 20473 21656
subst 21610 21611 21581 21653 21657
intro 21658
gen 21659
mp 21584 21608 21660
gen 21661
gen 21662
mp 75 21579 21663
intro 21664
= 221 19186
imp 65 21666
all 21667
= 21466 48
ind 65
= 21472 1
* 0 5
= 1 21672
spec 49 1 2946
refl 48
law 21675
subst 21673 48 0 21674 21676
subst 21671 0 48 21677 21477
mp 21669 21670 21678
= 20250 1
= 21504 1
+ 64 5
= 1 12146
spec 62 1 2946
spec 61 5 21684
refl 19186
law 21686
subst 21683 19186 21682 21685 21687
= 21504 42
refl 21502
law 21690
subst 21689 59 64 2946 21691
subst 21681 21682 19186 21688 21692
subst 21680 21502 19186 21693 21509
intro 21694
gen 21695
mp 21668 21679 21696
gen 21697
mp 67 21665 21698
intro 21699
* 6 193
+ 221 193
= 21701 21702
imp 61 21703
all 21704
+ 21466 0
= 19309 21706
ind 61
= 19313 1
+ 21472 0
= 1 21710
add0 21466
law 21712
refl 21706
law 21714
subst 21711 21706 21466 21713 21715
subst 9497 21466 21706 21716 21480
subst 21709 0 21706 21717 19317
mp 21707 21708 21718
* 168 6
= 21720 1
+ 278 168
= 21722 1
+ 60 6
+ 69 5
+ 21725 168
= 21726 1
+ 60 5
s 21728
+ 21725 17
s 21730
= 21731 1
+ 21502 1
s 21733
+ 21504 5
s 21735
= 21736 1
+ 21502 193
+ 21504 6
= 21739 20698
refl 21738
law 21741
subst 21740 21502 221 21512 21742
= 1 21739
addS 21502 1
law 21745
subst 21744 21738 21734 21746 21742
subst 21737 21738 21702 21743 21747
= 21731 193
+ 21725 1
+ 21517 5
= 21750 21751
+ 523 1
+ 21626 5
= 21753 21754
all 21755
spec 29 59 2946
spec 21756 1 21757
spec 21752 5 21758
refl 21729
law 21760
subst 21749 21728 21733 21759 21761
subst 21732 21734 21702 21748 21762
addS 60 5
law 21764
subst 21727 21729 21702 21763 21765
= 21722 20702
subst 21767 58 60 2946 19437
subst 21723 21724 21702 21766 21768
mulS 6 1
law 21770
subst 21721 19435 21702 21769 21771
intro 21772
gen 21773
mp 21705 21719 21774
gen 21775
mp 63 21700 21776
intro 21777
* 51 193
= 21779 193
imp 56 21780
all 21781
* 51 0
= 21783 0
ind 56
mul0 51
law 21786
mp 21784 21785 21787
* 51 6
= 21789 1
+ 55 51
+ 244 51
= 21792 1
+ 55 0
s 21794
+ 244 0
s 21796
= 21797 1
s 55
= 245 193
refl 21799
law 21801
subst 21800 55 1 2946 21802
= 21797 193
add0 55
law 21805
refl 21795
law 21807
subst 21804 21794 55 21806 21808
subst 21798 21799 193 21803 21809
addS 55 0
law 21811
subst 21793 21795 193 21810 21812
mulS 51 1
law 21814
subst 21790 21791 193 21813 21815
intro 21816
gen 21817
mp 21782 21788 21818
mp 57 21778 21819
intro 21820
= 4931 1
+ 21466 1
+ 21472 5
= 21824 1
= 21824 13
refl 21823
law 21827
subst 21826 21466 0 21477 21828
subst 21825 2 1 21448 21829
mulS 1 0
law 21831
subst 21822 21823 1 21830 21832
gen 21833
mp 54 21821 21834
intro 21835
* 0 193
= 21837 0
imp 49 21838
all 21839
* 0 0
= 21841 0
ind 49
mul0 0
law 21844
mp 21842 21843 21845
* 0 6
= 21847 1
+ 48 0
+ 21672 0
= 21850 1
add0 48
law 21852
subst 21851 48 0 2946 21853
mulS 0 1
law 21855
subst 21848 21849 0 21854 21856
intro 21857
gen 21858
mp 21840 21846 21859
mp 50 21836 21860
intro 21861
= 113 25
imp 21863 3670
= 128 8
imp 21865 20183
all 21866
spec 40 17 2946
spec 21867 5 21868
spec 21864 1 21869
= 135 1
= 20755 1
spec 14 5 17669
subst 21872 13 8 21873 2946
subst 21871 42 8 21874 20791
mp 36 21870 21875
intro 21876
gen 21877
gen 21878
gen 21879
mp 47 21862 21880
intro 21881
+ 17 193
= 21883 20455
imp 21884 37
imp 38 21885
all 21886
= 4668 17673
imp 21888 104
ind 38
subst 21428 17673 1 17677 2946
subst 4260 4668 1 21891 20714
intro 21892
mp 21889 21890 21893
= 20750 9
inj 25 8
law 21896
+ 112 6
= 21898 1
subst 21899 20455 9 20473 2946
= 1 21898
addS 17 1
law 21902
refl 21883
law 21904
subst 21901 21883 20750 21903 21905
subst 20753 21883 9 21900 21906
mp 21895 21897 21907
mp 36 2946 21908
intro 21909
intro 21910
gen 21911
mp 21887 21894 21912
gen 21913
gen 21914
mp 41 21882 21915
intro 21916
+ 112 18
= 21918 1
+ 5002 5
= 21920 1
+ 15136 1
+ 17 112
+ 21923 1
= 21924 15825
spec 15086 17 15087
spec 21925 1 21926
= 21920 13
spec 3115 5 3116
refl 19
law 21930
subst 21928 18 15136 21929 21931
subst 21921 21922 31 21927 21932
= 1 21920
+ 5002 1
= 21935 15824
spec 6414 5 6415
spec 21936 1 21937
subst 21934 19 20 21938 21931
subst 21919 19 31 21933 21939
gen 21940
gen 21941
gen 21942
mp 35 21917 21943
intro 21944
+ 17 13
+ 135 17
= 1 21947
spec 6414 1 6415
spec 15085 5 21949
refl 26
law 21951
subst 21948 26 21946 21950 21952
= 21918 113
refl 20
law 21955
subst 21954 8 13 15366 21956
subst 21919 21946 26 21953 21957
subst 21921 20 26 21958 21938
gen 21959
gen 21960
gen 21961
mp 30 21945 21962
intro 21963
+ 18 193
+ 17 20455
= 21965 21966
imp 21 21967
all 21968
+ 8 0
+ 5 17673
= 21970 21971
ind 21
+ 18 0
= 21974 1
= 18 25
= 1 4668
refl 17673
law 21978
subst 21977 17673 1 17677 21979
subst 21976 1 17673 21980 4443
add0 8
law 21982
subst 21975 8 21971 21981 21983
mp 21972 21973 21984
+ 5002 6
= 21986 1
s 19
s 21920
= 21989 1
s 20
s 21918
= 21992 1
+ 17 9
+ 112 20468
= 21995 113
refl 21994
law 21997
subst 21996 9 20455 20476 21998
= 1 21995
addS 17 8
law 22001
subst 22000 21994 21991 22002 21998
subst 21993 21994 21966 21999 22003
= 21989 193
refl 21988
law 22006
subst 22005 19 20 2946 22007
subst 21990 21991 21966 22004 22008
addS 18 1
law 22010
subst 21987 21988 21966 22009 22011
intro 22012
gen 22013
mp 21969 21985 22014
gen 22015
gen 22016
mp 24 21964 22017
intro 22018
= 20455 17618
imp 14 22020
all 22021
= 17673 2
ind 14
+ 0 5
= 1 22025
refl 2
law 22027
subst 22026 2 1 21448 22028
subst 21426 1 2 22029 17677
mp 22023 22024 22030
s 13
= 1 17621
spec 11 1 2946
spec 10 5 22034
subst 22033 17618 22032 22035 17689
= 20468 193
refl 9
law 22038
subst 22037 8 13 2946 22039
subst 20469 22032 17618 22036 22040
subst 20710 9 17618 22041 20473
intro 22042
gen 22043
mp 22022 22031 22044
gen 22045
mp 16 22019 22046
intro 22047
+ 6 193
s 20455
= 22049 22050
imp 10 22051
all 22052
+ 193 0
= 22054 17674
ind 10
+ 6 0
= 22057 1
subst 20652 1 17673 21980 20674
add0 193
law 22060
subst 22058 193 17674 22059 22061
mp 22055 22056 22062
+ 168 6
= 22064 1
s 7
s 17624
= 22067 1
s 9
s 20468
= 22070 193
refl 22069
law 22072
subst 22071 9 20455 20476 22073
= 22067 193
refl 22066
law 22076
subst 22075 7 9 2946 22077
subst 22068 22069 22050 22074 22078
addS 6 1
law 22080
subst 22065 22066 22050 22079 22081
intro 22082
gen 22083
mp 22053 22063 22084
gen 22085
mp 12 22048 22086
intro 22087
+ 0 193
= 22089 193
imp 3 22090
all 22091
+ 0 0
= 22093 0
ind 3
mp 22094 22095 4536
+ 0 6
= 22097 1
s 2
s 22025
= 22100 193
refl 22099
law 22102
subst 22101 2 1 2946 22103
addS 0 1
law 22105
subst 22098 22099 193 22104 22106
intro 22107
gen 22108
mp 22092 22096 22109
mp 4 22088 22110"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 4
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
    (link Peanis.Theory.pa target part8.rest 4 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n6) = n1) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = (n0 + (Nat.succ 0))) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n2) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n1) → False)) → False) → (((Nat.succ 0) + n3) = n1)) → ((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n3) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, (((n3 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n3 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n3) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n3) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n4) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n4 + n5))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n6) = n1)) → (n2 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (n0 + (Nat.succ 0)))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = (n0 + (Nat.succ 0))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (n0 + (Nat.succ 0)))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n2) = n7))))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = n1)) → (((Nat.succ 0) + n3) = n1)) ∧ ((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n3)) → (n4 = 0)) ∧ ((∃ n6 : Nat, ((n3 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n3 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n3)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n3) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n3) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n4) = n7))))))))))) → ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) → (n2 = (n4 + n5))))))))))))) :=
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
