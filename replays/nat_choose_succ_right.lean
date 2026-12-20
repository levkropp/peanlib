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
v n2
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n7
s 10
+ 11 2
v n6
+ 13 1
= 12 14
imp 15 6
all 16
imp 17 6
v n4
= 19 0
imp 18 20
+ 14 2
= 22 10
imp 23 6
all 24
imp 25 6
v n9
+ 27 1
v n3
+ 28 29
v n10
= 30 31
s 1
+ 33 2
v n1
* 1 35
s 36
= 34 37
imp 38 6
all 39
imp 40 6
* 2 37
+ 42 1
= 4 43
imp 44 6
all 45
imp 46 6
imp 47 6
imp 41 48
imp 49 6
s 4
+ 51 2
v n15
= 52 53
imp 54 6
all 55
imp 56 6
s 35
+ 58 2
* 51 29
s 60
= 59 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 35
= 19 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
* 51 35
s 75
+ 76 2
s 51
* 78 29
s 79
= 77 80
imp 81 6
all 82
imp 83 6
* 2 80
+ 85 75
= 19 86
imp 87 6
all 88
imp 89 6
imp 90 6
imp 84 91
imp 92 6
imp 74 93
imp 57 94
all 95
all 96
v n5
s 98
+ 99 2
v n13
s 101
* 102 35
s 103
= 100 104
imp 105 6
all 106
imp 107 6
* 2 104
+ 109 98
= 4 110
imp 111 6
all 112
imp 113 6
imp 114 6
imp 108 115
imp 116 6
imp 117 6
imp 97 118
imp 119 6
imp 120 6
imp 50 121
imp 122 6
imp 123 6
all 124
imp 125 6
imp 126 6
all 127
imp 128 6
v n14
+ 130 1
= 52 131
imp 132 6
all 133
imp 134 6
imp 135 94
all 136
all 137
s 19
+ 139 2
v n12
+ 141 1
s 142
* 143 35
s 144
= 140 145
imp 146 6
all 147
imp 148 6
* 2 145
+ 150 19
= 4 151
imp 152 6
all 153
imp 154 6
imp 155 6
imp 149 156
imp 157 6
imp 158 6
imp 138 159
imp 160 6
imp 161 6
imp 50 162
imp 163 6
imp 164 6
all 165
imp 166 6
imp 167 6
all 168
imp 169 6
v n8
= 52 171
imp 172 6
all 173
imp 174 6
imp 175 94
all 176
all 177
s 29
+ 179 2
s 13
* 181 35
s 182
= 180 183
imp 184 6
all 185
imp 186 6
* 2 183
+ 188 29
= 4 189
imp 190 6
all 191
imp 192 6
imp 193 6
imp 187 194
imp 195 6
imp 196 6
imp 178 197
imp 198 6
imp 199 6
imp 50 200
imp 201 6
imp 202 6
all 203
imp 204 6
imp 205 6
all 206
imp 207 6
* 35 2
* 209 171
= 210 4
imp 211 6
imp 208 212
imp 213 6
imp 214 6
imp 170 215
imp 216 6
imp 217 6
imp 129 218
imp 219 6
imp 220 6
imp 32 221
imp 222 6
imp 223 6
all 224
imp 225 6
imp 226 6
all 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
imp 26 235
imp 236 6
imp 21 237
imp 238 6
= 3 10
imp 240 6
all 241
imp 242 6
+ 1 29
= 244 13
imp 243 245
+ 10 2
= 247 1
imp 248 6
all 249
imp 250 6
= 29 0
imp 251 252
imp 253 6
imp 246 254
imp 255 6
= 140 13
imp 257 6
all 258
imp 259 6
= 4 0
imp 260 261
+ 13 2
= 263 19
imp 264 6
all 265
imp 266 6
+ 27 29
= 268 10
= 52 141
imp 270 6
all 271
imp 272 6
imp 273 94
all 274
all 275
s 31
* 277 35
s 278
= 100 279
imp 280 6
all 281
imp 282 6
* 2 279
+ 284 98
= 4 285
imp 286 6
all 287
imp 288 6
imp 289 6
imp 283 290
imp 291 6
imp 292 6
imp 276 293
imp 294 6
imp 295 6
imp 50 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
= 52 130
imp 305 6
all 306
imp 307 6
imp 308 94
all 309
all 310
s 141
* 312 35
s 313
= 140 314
imp 315 6
all 316
imp 317 6
* 2 314
+ 319 19
= 4 320
imp 321 6
all 322
imp 323 6
imp 324 6
imp 318 325
imp 326 6
imp 327 6
imp 311 328
imp 329 6
imp 330 6
imp 50 331
imp 332 6
imp 333 6
all 334
imp 335 6
imp 336 6
all 337
imp 338 6
* 209 13
= 340 4
imp 341 6
imp 208 342
imp 343 6
imp 344 6
imp 339 345
imp 346 6
imp 347 6
imp 304 348
imp 349 6
imp 350 6
imp 269 351
imp 352 6
imp 353 6
all 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
imp 362 6
all 363
imp 364 6
imp 267 365
imp 366 6
imp 262 367
imp 368 6
+ 1 35
= 370 13
imp 243 371
= 35 0
imp 251 373
imp 374 6
imp 372 375
imp 376 6
= 52 14
imp 378 6
all 379
imp 380 6
= 2 0
imp 381 382
= 22 4
imp 384 6
all 385
imp 386 6
= 30 98
= 52 31
imp 389 6
all 390
imp 391 6
imp 392 94
all 393
all 394
s 171
* 396 35
s 397
= 100 398
imp 399 6
all 400
imp 401 6
* 2 398
+ 403 98
= 4 404
imp 405 6
all 406
imp 407 6
imp 408 6
imp 402 409
imp 410 6
imp 411 6
imp 395 412
imp 413 6
imp 414 6
imp 50 415
imp 416 6
imp 417 6
all 418
imp 419 6
imp 420 6
all 421
imp 422 6
* 209 19
= 424 4
imp 425 6
imp 208 426
imp 427 6
imp 428 6
imp 170 429
imp 430 6
imp 431 6
imp 423 432
imp 433 6
imp 434 6
imp 388 435
imp 436 6
imp 437 6
all 438
imp 439 6
imp 440 6
all 441
imp 442 6
imp 443 6
all 444
imp 445 6
imp 446 6
all 447
imp 448 6
imp 387 449
imp 450 6
imp 383 451
imp 452 6
+ 4 2
= 19 454
imp 453 455
imp 377 456
imp 369 457
imp 256 458
imp 239 459
all 460
all 461
all 462
all 463
all 464
imp 9 465
all 466
all 467"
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
= 18 112
imp 1311 2023
imp 132 1306
imp 2025 89
imp 2024 2026
imp 2027 89
imp 1311 454
imp 132 191
imp 2030 89
imp 2029 2031
imp 2032 89
imp 2033 104
imp 2028 2034
all 2035
all 2036
all 2037
all 2038
= 637 848
imp 2040 89
all 2041
imp 2042 89
imp 2043 191
+ 848 1
= 2045 127
imp 2046 89
all 2047
imp 2048 89
+ 1187 112
= 2050 597
s 1076
= 169 2052
imp 2053 89
all 2054
imp 2055 89
imp 2056 297
all 2057
all 2058
s 1085
* 2060 5
s 2061
= 637 2062
imp 2063 89
all 2064
imp 2065 89
* 1 2062
+ 2067 127
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2066 2073
imp 2074 89
imp 2075 89
imp 2059 2076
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
imp 2087 1272
imp 2088 89
imp 2089 89
imp 1348 2090
imp 2091 89
imp 2092 89
imp 2051 2093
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
imp 2049 2107
imp 2108 89
imp 2044 2109
imp 2110 89
= 637 590
imp 2112 89
all 2113
imp 2114 89
imp 2115 1982
= 1030 127
imp 2117 89
all 2118
imp 2119 89
= 1035 597
imp 1112 1989
imp 2122 89
imp 2123 89
imp 1348 2124
imp 2125 89
imp 2126 89
imp 2121 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
all 2139
imp 2140 89
imp 2120 2141
imp 2142 89
imp 2116 2143
imp 2144 89
= 1917 848
imp 2146 89
all 2147
imp 2148 89
imp 2149 1028
= 2045 636
imp 2151 89
all 2152
imp 2153 89
= 2050 1022
imp 2087 1152
imp 2156 89
imp 2157 89
imp 1951 2158
imp 2159 89
imp 2160 89
imp 2155 2161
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
imp 2154 2175
imp 2176 89
imp 2150 2177
imp 2178 89
= 1613 1022
imp 2180 89
all 2181
imp 2182 89
= 446 0
imp 2183 2184
= 1023 638
imp 2186 89
all 2187
imp 2188 89
+ 1321 112
= 2190 1222
s 1038
= 169 2192
imp 2193 89
all 2194
imp 2195 89
imp 2196 297
all 2197
all 2198
s 1048
* 2200 5
s 2201
= 637 2202
imp 2203 89
all 2204
imp 2205 89
* 1 2202
+ 2207 127
= 17 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2206 2213
imp 2214 89
imp 2215 89
imp 2199 2216
imp 2217 89
imp 2218 89
imp 258 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
* 59 798
= 2228 17
imp 2229 89
imp 1146 2230
imp 2231 89
imp 2232 89
imp 2227 2233
imp 2234 89
imp 2235 89
imp 1654 2236
imp 2237 89
imp 2238 89
imp 2191 2239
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
imp 2189 2253
imp 2254 89
imp 2185 2255
imp 2256 89
= 1046 597
imp 2258 89
all 2259
imp 2260 89
= 112 0
imp 2261 2262
+ 597 1
= 2264 446
imp 2265 89
all 2266
imp 2267 89
+ 1036 112
= 2269 765
= 637 1050
imp 2271 89
all 2272
imp 2273 89
+ 1055 127
= 17 2275
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
imp 2274 2280
imp 2281 89
imp 2282 89
imp 1045 2283
imp 2284 89
imp 2285 89
imp 258 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
* 59 597
= 2295 17
imp 2296 89
imp 1146 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 1493 2303
imp 2304 89
imp 2305 89
imp 2270 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2268 2320
imp 2321 89
imp 2263 2322
imp 2323 89
= 1046 1022
imp 2325 89
all 2326
imp 2327 89
imp 2328 191
= 1023 446
imp 2330 89
all 2331
imp 2332 89
= 2190 765
imp 2227 1272
imp 2335 89
imp 2336 89
imp 1493 2337
imp 2338 89
imp 2339 89
imp 2334 2340
imp 2341 89
imp 2342 89
all 2343
imp 2344 89
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2333 2354
imp 2355 89
imp 2329 2356
imp 2357 89
= 446 113
imp 2358 2359
imp 2324 2360
imp 2257 2361
s 848
+ 2363 1
= 2364 1222
imp 2365 89
all 2366
imp 2367 89
= 590 0
imp 2368 2369
+ 1222 1
= 2371 848
imp 2372 89
all 2373
imp 2374 89
+ 1466 112
= 2376 1187
= 1046 2062
imp 2378 89
all 2379
imp 2380 89
+ 2067 446
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 2059 2390
imp 2391 89
imp 2392 89
imp 258 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
v n16
s 2402
= 169 2403
imp 2404 89
all 2405
imp 2406 89
imp 2407 297
all 2408
all 2409
s 2052
* 2411 5
s 2412
= 637 2413
imp 2414 89
all 2415
imp 2416 89
* 1 2413
+ 2418 127
= 17 2419
imp 2420 89
all 2421
imp 2422 89
imp 2423 89
imp 2417 2424
imp 2425 89
imp 2426 89
imp 2410 2427
imp 2428 89
imp 2429 89
imp 258 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
* 59 1036
= 2439 17
imp 2440 89
imp 1146 2441
imp 2442 89
imp 2443 89
imp 2438 2444
imp 2445 89
imp 2446 89
imp 2401 2447
imp 2448 89
imp 2449 89
imp 2377 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 89
all 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 2375 2464
imp 2465 89
imp 2370 2466
imp 2467 89
= 2045 765
imp 2469 89
all 2470
imp 2471 89
imp 2472 1306
+ 765 1
= 2474 590
imp 2475 89
all 2476
imp 2477 89
+ 1179 112
= 2479 798
= 1046 1087
imp 2481 89
all 2482
imp 2483 89
+ 1092 446
= 17 2485
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
imp 2484 2490
imp 2491 89
imp 2492 89
imp 1083 2493
imp 2494 89
imp 2495 89
imp 258 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
= 169 2402
imp 2505 89
all 2506
imp 2507 89
imp 2508 297
all 2509
all 2510
* 2052 5
s 2512
= 637 2513
imp 2514 89
all 2515
imp 2516 89
* 1 2513
+ 2518 127
= 17 2519
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
imp 2517 2524
imp 2525 89
imp 2526 89
imp 2511 2527
imp 2528 89
imp 2529 89
imp 258 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 1378
imp 2539 89
imp 2540 89
imp 2504 2541
imp 2542 89
imp 2543 89
imp 2480 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2478 2558
imp 2559 89
imp 2473 2560
imp 2561 89
= 2045 1222
imp 2563 89
all 2564
imp 2565 89
imp 2566 191
= 2371 590
imp 2568 89
all 2569
imp 2570 89
= 2376 798
imp 2438 1272
imp 2573 89
imp 2574 89
imp 2504 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
all 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2571 2592
imp 2593 89
imp 2567 2594
imp 2595 89
= 590 8
imp 2596 2597
imp 2562 2598
imp 2468 2599
all 2600
s 1022
+ 2602 1
= 2603 1187
imp 2604 89
all 2605
imp 2606 89
imp 2607 1982
+ 1187 1
= 2609 1022
imp 2610 89
all 2611
imp 2612 89
+ 1085 112
= 2614 1321
= 1046 2202
imp 2616 89
all 2617
imp 2618 89
+ 2207 446
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2619 2625
imp 2626 89
imp 2627 89
imp 2199 2628
imp 2629 89
imp 2630 89
imp 258 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2636 89
all 2637
imp 2638 89
v n17
s 2640
= 169 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 297
all 2646
all 2647
s 2192
* 2649 5
s 2650
= 637 2651
imp 2652 89
all 2653
imp 2654 89
* 1 2651
+ 2656 127
= 17 2657
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
imp 2655 2662
imp 2663 89
imp 2664 89
imp 2648 2665
imp 2666 89
imp 2667 89
imp 258 2668
imp 2669 89
imp 2670 89
all 2671
imp 2672 89
imp 2673 89
all 2674
imp 2675 89
imp 2676 1989
imp 2677 89
imp 2678 89
imp 2639 2679
imp 2680 89
imp 2681 89
imp 2615 2682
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
imp 2693 89
all 2694
imp 2695 89
imp 2613 2696
imp 2697 89
imp 2608 2698
imp 2699 89
= 1023 798
imp 2701 89
all 2702
imp 2703 89
imp 2704 1306
+ 798 1
= 2706 597
imp 2707 89
all 2708
imp 2709 89
+ 1084 112
= 2711 1036
= 169 2640
imp 2713 89
all 2714
imp 2715 89
imp 2716 297
all 2717
all 2718
* 2192 5
s 2720
= 637 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 127
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 89
imp 2719 2735
imp 2736 89
imp 2737 89
imp 258 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 1378
imp 2747 89
imp 2748 89
imp 1075 2749
imp 2750 89
imp 2751 89
imp 2712 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2710 2766
imp 2767 89
imp 2705 2768
imp 2769 89
= 1023 1187
imp 2771 89
all 2772
imp 2773 89
imp 2774 191
= 2609 597
imp 2776 89
all 2777
imp 2778 89
= 2614 1036
imp 2676 1272
imp 2781 89
imp 2782 89
imp 1075 2783
imp 2784 89
imp 2785 89
imp 2780 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2779 2800
imp 2801 89
imp 2775 2802
imp 2803 89
imp 2804 2014
imp 2770 2805
imp 2700 2806
all 2807
all 2808
s 1222
+ 2810 1
= 2811 636
imp 2812 89
all 2813
imp 2814 89
imp 2815 1982
= 637 1222
imp 2817 89
all 2818
imp 2819 89
= 1551 1466
= 1046 2413
imp 2822 89
all 2823
imp 2824 89
+ 2418 446
= 17 2826
imp 2827 89
all 2828
imp 2829 89
imp 2830 89
imp 2825 2831
imp 2832 89
imp 2833 89
imp 2410 2834
imp 2835 89
imp 2836 89
imp 258 2837
imp 2838 89
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 1992
imp 2846 89
imp 2847 89
imp 2821 2848
imp 2849 89
imp 2850 89
all 2851
imp 2852 89
imp 2853 89
all 2854
imp 2855 89
imp 2856 89
all 2857
imp 2858 89
imp 2859 89
all 2860
imp 2861 89
imp 2820 2862
imp 2863 89
imp 2816 2864
imp 2865 89
= 2371 127
imp 2867 89
all 2868
imp 2869 89
imp 2870 1306
= 128 765
imp 2872 89
all 2873
imp 2874 89
= 1457 1179
= 1046 2513
imp 2877 89
all 2878
imp 2879 89
+ 2518 446
= 17 2881
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
imp 2880 2886
imp 2887 89
imp 2888 89
imp 2511 2889
imp 2890 89
imp 2891 89
imp 258 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 1520
imp 2901 89
imp 2902 89
imp 2876 2903
imp 2904 89
imp 2905 89
all 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2875 2917
imp 2918 89
imp 2871 2919
imp 2920 89
= 2371 636
imp 2922 89
all 2923
imp 2924 89
imp 2925 191
= 637 765
imp 2927 89
all 2928
imp 2929 89
= 1551 1179
imp 2900 1590
imp 2932 89
imp 2933 89
imp 2931 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2930 2948
imp 2949 89
imp 2926 2950
imp 2951 89
imp 2952 2014
imp 2921 2953
imp 2866 2954
all 2955
all 2956
all 2957
hyp
spec 2021 112 2959
spec 2958 446 2960
spec 2809 127 2961
spec 2601 17 2962
spec 2362 1 2963
= 1613 5
imp 2965 89
all 2966
imp 2967 89
imp 2968 2184
= 8 638
imp 2970 89
all 2971
imp 2972 89
= 1696 1222
imp 1755 2233
imp 2975 89
imp 2976 89
imp 1654 2977
imp 2978 89
imp 2979 89
imp 2974 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2991 89
all 2992
imp 2993 89
imp 2973 2994
imp 2995 89
imp 2969 2996
imp 2997 89
+ 446 51
+ 590 51
= 3000 1
+ 51 446
= 1 848
= 848 1
+ 1 590
= 1030 3005
spec 15 446 2959
spec 3006 51 3007
= 1 3000
+ 446 0
s 3010
+ 590 0
s 3012
= 3013 193
add0 446
law 3015
refl 3011
law 3017
subst 3014 3010 446 3016 3018
addS 446 0
law 3020
subst 3001 3011 638 3019 3021
refl 2999
law 3023
subst 3009 2999 638 3022 3024
subst 3004 2999 3002 3008 3025
refl 638
law 3027
subst 3003 638 3002 3026 3028
subst 3001 3002 638 3029 3008
+ 597 51
= 7 3031
imp 3032 89
all 3033
imp 3034 89
imp 3035 2184
+ 3031 1
= 3037 5
imp 3038 89
all 3039
imp 3040 89
+ 1036 51
+ 3042 112
= 3043 127
+ 1038 51
= 169 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 297
all 3050
all 3051
+ 1047 51
s 3053
* 3054 5
s 3055
= 637 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 127
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3052 3070
imp 3071 89
imp 3072 89
imp 258 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 2233
imp 3082 89
imp 3083 89
imp 1731 3084
imp 3085 89
imp 3086 89
imp 3044 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3041 3101
imp 3102 89
imp 3036 3103
imp 3104 89
= 1 636
= 636 1
+ 51 112
= 313 597
imp 3109 89
all 3110
imp 3111 89
= 3108 590
imp 3112 3113
= 2264 51
imp 3115 89
all 3116
imp 3117 89
imp 3118 2262
imp 3119 89
imp 3114 3120
mp 3114 2959 2959
intro 3122
intro 3123
mp 3121 2959 3124
intro 3125
dne 3126
mp 3112 3127 2959
+ 112 51
+ 1 127
= 128 3130
spec 15 112 2959
spec 3131 51 3132
+ 127 51
= 1 3134
= 3134 1
+ 112 0
s 3137
+ 127 0
s 3139
= 3140 193
add0 112
law 3142
refl 3138
law 3144
subst 3141 3137 112 3143 3145
addS 112 0
law 3147
subst 3136 3138 380 3146 3148
refl 3129
law 3150
subst 3135 3129 380 3149 3151
subst 3107 3129 3108 3133 3152
subst 3107 3108 590 3128 3153
refl 380
law 3155
subst 3106 380 590 3154 3156
subst 3105 590 380 3157 2959
subst 2998 2999 638 3030 3158
mp 2179 2964 3159
mp 2145 3160 2959
= 7 1022
imp 3162 89
all 3163
imp 3164 89
imp 3165 1306
= 1023 5
imp 3167 89
all 3168
imp 3169 89
= 2190 127
imp 2227 1378
imp 3172 89
imp 3173 89
imp 1731 3174
imp 3175 89
imp 3176 89
imp 3171 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3170 3191
imp 3192 89
imp 3166 3193
imp 3194 89
imp 3121 89
+ 51 5
= 3197 590
imp 3112 3198
imp 3118 1306
imp 3200 89
imp 3199 3201
imp 3202 89
= 313 765
imp 3204 89
all 3205
imp 3206 89
+ 51 17
= 3208 597
imp 3207 3209
= 2474 51
imp 3211 89
all 3212
imp 3213 89
imp 3214 1982
imp 3215 89
imp 3210 3216
imp 3217 89
imp 3207 3109
imp 3214 191
imp 3220 89
imp 3219 3221
imp 3222 89
= 17 1
imp 3223 3224
imp 3218 3225
= 313 798
imp 3227 89
all 3228
imp 3229 89
= 3197 765
imp 3230 3231
= 2706 51
imp 3233 89
all 3234
imp 3235 89
imp 3236 1306
imp 3237 89
imp 3232 3238
imp 3239 89
imp 3230 3204
imp 3236 191
imp 3242 89
imp 3241 3243
imp 3244 89
imp 3245 104
imp 3240 3246
all 3247
= 113 1036
imp 3249 89
all 3250
imp 3251 89
= 18 798
imp 3252 3253
+ 1036 1
= 3255 112
imp 3256 89
all 3257
imp 3258 89
imp 3259 1306
imp 3260 89
imp 3254 3261
imp 3262 89
= 25 798
imp 3252 3264
imp 3259 191
imp 3266 89
imp 3265 3267
imp 3268 89
imp 3269 104
imp 3263 3270
all 3271
all 3272
spec 2038 590 2959
spec 3273 51 3274
spec 3248 5 3275
spec 3226 112 3276
mp 3203 3277 2959
mp 3196 3278 2959
= 740 5
imp 3280 89
all 3281
imp 3282 89
imp 3283 1306
= 1696 590
imp 1755 1378
imp 3286 89
imp 3287 89
imp 1214 3288
imp 3289 89
imp 3290 89
imp 3285 3291
imp 3292 89
imp 3293 89
all 3294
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
imp 361 3305
imp 3306 89
imp 3284 3307
imp 3308 89
subst 3309 2999 638 3030 2959
subst 3195 5 112 3279 3310
mp 2111 3161 3311
intro 3312
intro 3313
intro 3314
intro 3315
intro 3316
gen 3317
gen 3318
gen 3319
gen 3320
gen 3321
intro 3322
gen 3323
gen 3324
intro 3325
imp 132 89
= 18 25
+ 1 112
= 3329 13
= 112 5
imp 3330 3331
all 3332
spec 46 5 2959
spec 3333 1 3334
spec 44 17 3335
+ 112 17
= 3337 1
= 1 135
mp 2029 2959 2959
intro 3340
intro 3341
mp 2032 2959 3342
intro 3343
dne 3344
+ 446 1
= 3346 5
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
= 8 446
imp 3352 89
all 3353
imp 3354 89
imp 3351 3355
spec 206 112 2959
spec 3356 17 3357
mp 3327 3358 2959
mp 1311 3345 3359
refl 25
law 3361
subst 3339 25 112 3360 3362
mp 2024 2959 2959
intro 3364
intro 3365
mp 2027 2959 3366
intro 3367
dne 3368
mp 1311 3369 3359
subst 3338 112 25 3363 3370
mp 3328 3336 3371
mp 104 2959 3372
intro 3373
= 1 5
mp 2030 2959 2959
intro 3376
intro 3377
mp 2032 2959 3378
intro 3379
dne 3380
mp 132 3381 2959
refl 1
law 3383
subst 3375 1 0 3382 3384
mp 2025 2959 2959
intro 3386
intro 3387
mp 2027 2959 3388
intro 3389
dne 3390
mp 132 3391 2959
subst 3224 0 1 3385 3392
mp 104 2959 3393
intro 3394
mp 3327 3374 3395
intro 3396
dne 3397
intro 3398
intro 3399
gen 3400
gen 3401
gen 3402
gen 3403
mp 2039 3326 3404
intro 3405
= 2364 638
imp 3407 89
all 3408
imp 3409 89
imp 3410 2262
= 1046 848
imp 3412 89
all 3413
imp 3414 89
+ 1222 112
= 3416 1187
= 637 1629
imp 3418 89
all 3419
imp 3420 89
+ 1634 127
= 17 3422
imp 3423 89
all 3424
imp 3425 89
imp 3426 89
imp 3421 3427
imp 3428 89
imp 3429 89
imp 1626 3430
imp 3431 89
imp 3432 89
imp 258 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 3441 2300
imp 3442 89
imp 3443 89
imp 2401 3444
imp 3445 89
imp 3446 89
imp 3417 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3415 3461
imp 3462 89
imp 3411 3463
imp 3464 89
imp 3410 191
imp 3441 1272
imp 3467 89
imp 3468 89
imp 2401 3469
imp 3470 89
imp 3471 89
imp 3417 3472
imp 3473 89
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3415 3486
imp 3487 89
imp 3466 3488
imp 3489 89
= 112 1
imp 3490 3491
imp 3465 3492
= 2603 848
imp 3494 89
all 3495
imp 3496 89
imp 3497 1306
= 2045 1022
imp 3499 89
all 3500
imp 3501 89
= 2050 1321
imp 2087 1378
imp 3504 89
imp 3505 89
imp 2639 3506
imp 3507 89
imp 3508 89
imp 3503 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3502 3523
imp 3524 89
imp 3498 3525
imp 3526 89
imp 3497 191
imp 2639 2090
imp 3529 89
imp 3530 89
imp 3503 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
imp 3539 89
all 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3502 3545
imp 3546 89
imp 3528 3547
imp 3548 89
imp 3549 104
imp 3527 3550
all 3551
= 2811 112
imp 3553 89
all 3554
imp 3555 89
imp 3556 1306
= 113 1222
imp 3558 89
all 3559
imp 3560 89
= 1312 1466
imp 2845 1381
imp 3563 89
imp 3564 89
imp 3562 3565
imp 3566 89
imp 3567 89
all 3568
imp 3569 89
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3561 3579
imp 3580 89
imp 3557 3581
imp 3582 89
imp 3556 191
imp 2845 1406
imp 3585 89
imp 3586 89
imp 3562 3587
imp 3588 89
imp 3589 89
all 3590
imp 3591 89
imp 3592 89
all 3593
imp 3594 89
imp 3595 89
all 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3561 3601
imp 3602 89
imp 3584 3603
imp 3604 89
imp 3605 104
imp 3583 3606
all 3607
all 3608
spec 1432 636 2959
spec 3609 380 3610
spec 3552 17 3611
spec 3493 8 3612
mp 2013 3613 2959
= 2045 446
imp 3615 89
all 3616
imp 3617 89
imp 3618 1982
= 3346 590
imp 3620 89
all 3621
imp 3622 89
+ 765 112
= 3624 798
= 637 1468
imp 3626 89
all 3627
imp 3628 89
+ 1473 127
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 1465 3638
imp 3639 89
imp 3640 89
imp 258 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 3649 1989
imp 3650 89
imp 3651 89
imp 2504 3652
imp 3653 89
imp 3654 89
imp 3625 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3623 3669
imp 3670 89
imp 3619 3671
imp 3672 89
= 2045 638
imp 3674 89
all 3675
imp 3676 89
imp 3677 191
= 1046 590
imp 3679 89
all 3680
imp 3681 89
= 3416 798
imp 2504 3469
imp 3684 89
imp 3685 89
imp 3683 3686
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
imp 3697 89
all 3698
imp 3699 89
imp 3682 3700
imp 3701 89
imp 3678 3702
imp 3703 89
= 25 0
imp 3410 3705
+ 590 127
* 59 3707
= 3708 17
imp 3709 89
imp 1146 3710
imp 3711 89
imp 3712 89
imp 3441 3713
imp 3714 89
imp 3715 89
imp 2401 3716
imp 3717 89
imp 3718 89
imp 3417 3719
imp 3720 89
imp 3721 89
all 3722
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
imp 3415 3733
imp 3734 89
imp 3706 3735
imp 3736 89
imp 3704 3737
imp 3673 3738
imp 1027 1306
imp 1112 1378
imp 3741 89
imp 3742 89
imp 1075 3743
imp 3744 89
imp 3745 89
imp 1037 3746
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
imp 1034 3760
imp 3761 89
imp 3740 3762
imp 3763 89
= 1023 848
imp 3765 89
all 3766
imp 3767 89
imp 3768 191
= 2045 597
imp 3770 89
all 3771
imp 3772 89
= 2050 1036
imp 1075 2090
imp 3775 89
imp 3776 89
imp 3774 3777
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3773 3791
imp 3792 89
imp 3769 3793
imp 3794 89
imp 3497 216
imp 2087 1661
imp 3797 89
imp 3798 89
imp 2639 3799
imp 3800 89
imp 3801 89
imp 3503 3802
imp 3803 89
imp 3804 89
all 3805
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
imp 3502 3816
imp 3817 89
imp 3796 3818
imp 3819 89
imp 3795 3820
imp 3764 3821
all 3822
= 2371 112
imp 3824 89
all 3825
imp 3826 89
imp 3827 1306
= 113 765
imp 3829 89
all 3830
imp 3831 89
= 1312 1179
imp 2900 1381
imp 3834 89
imp 3835 89
imp 3833 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
all 3848
imp 3849 89
imp 3832 3850
imp 3851 89
imp 3828 3852
imp 3853 89
= 2371 380
imp 3855 89
all 3856
imp 3857 89
imp 3858 191
= 740 765
imp 3860 89
all 3861
imp 3862 89
= 1856 1179
imp 2900 1895
imp 3865 89
imp 3866 89
imp 3864 3867
imp 3868 89
imp 3869 89
all 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3863 3881
imp 3882 89
imp 3859 3883
imp 3884 89
= 2811 380
imp 3886 89
all 3887
imp 3888 89
imp 3889 216
= 740 1222
imp 3891 89
all 3892
imp 3893 89
= 1856 1466
imp 2845 1954
imp 3896 89
imp 3897 89
imp 3895 3898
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
imp 3909 89
all 3910
imp 3911 89
imp 3894 3912
imp 3913 89
imp 3890 3914
imp 3915 89
imp 3885 3916
imp 3854 3917
all 3918
all 3919
spec 1980 127 2959
spec 3920 112 3921
spec 3823 5 3922
spec 3739 1 3923
mp 1541 3924 2959
mp 1611 3925 2959
mp 1685 3614 3926
intro 3927
intro 3928
intro 3929
gen 3930
gen 3931
gen 3932
gen 3933
gen 3934
mp 2022 3406 3935
intro 3936
imp 1305 89
= 112 17
imp 3939 89
= 17 112
imp 3941 89
imp 3491 89
= 637 5
imp 3944 89
all 3945
imp 3946 89
imp 3943 3947
imp 710 3948
spec 210 17 2959
spec 3949 112 3950
= 1046 5
imp 3952 89
all 3953
imp 3954 89
imp 3955 89
imp 3956 3355
spec 240 112 2959
spec 3957 17 3958
mp 3938 3959 2959
mp 1311 3951 3960
= 1 112
refl 17
law 3963
subst 3962 17 112 2959 3964
mp 3939 2959 3965
intro 3966
mp 3942 3961 3967
= 18 0
imp 1617 3969
+ 590 446
* 59 3971
= 3972 17
imp 3973 89
imp 1146 3974
imp 3975 89
imp 3976 89
imp 1587 3977
imp 3978 89
imp 3979 89
imp 1654 3980
imp 3981 89
imp 3982 89
imp 1619 3983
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
imp 642 3997
imp 3998 89
imp 3970 3999
imp 4000 89
imp 1545 1306
imp 1587 1378
imp 4003 89
imp 4004 89
imp 1493 4005
imp 4006 89
imp 4007 89
imp 1552 4008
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
imp 4019 89
all 4020
imp 4021 89
imp 1550 4022
imp 4023 89
imp 4002 4024
imp 4025 89
imp 1451 1982
imp 1517 1989
imp 4028 89
imp 4029 89
imp 1493 4030
imp 4031 89
imp 4032 89
imp 1458 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 1456 4047
imp 4048 89
imp 4027 4049
imp 4050 89
+ 636 5
= 4052 446
imp 3618 2262
imp 3649 2300
imp 4055 89
imp 4056 89
imp 2504 4057
imp 4058 89
imp 4059 89
imp 3625 4060
imp 4061 89
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 3623 4074
imp 4075 89
imp 4054 4076
imp 4077 89
= 113 0
imp 3410 4079
+ 597 127
* 59 4081
= 4082 17
imp 4083 89
imp 1146 4084
imp 4085 89
imp 4086 89
imp 3441 4087
imp 4088 89
imp 4089 89
imp 2401 4090
imp 4091 89
imp 4092 89
imp 3417 4093
imp 4094 89
imp 4095 89
all 4096
imp 4097 89
imp 4098 89
all 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 3415 4107
imp 4108 89
imp 4080 4109
imp 4110 89
imp 3704 4111
imp 4078 4112
imp 4053 4113
+ 638 17
= 4115 590
imp 4116 3822
all 4117
+ 848 17
= 4119 597
= 2371 597
imp 4121 89
all 4122
imp 4123 89
imp 4124 1306
= 2264 765
imp 4126 89
all 4127
imp 4128 89
= 2269 1179
imp 2294 1378
imp 4131 89
imp 4132 89
imp 2900 4133
imp 4134 89
imp 4135 89
imp 4130 4136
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
imp 4129 4150
imp 4151 89
imp 4125 4152
imp 4153 89
= 2371 1022
imp 4155 89
all 4156
imp 4157 89
imp 4158 191
= 1023 765
imp 4160 89
all 4161
imp 4162 89
= 2190 1179
imp 2900 2337
imp 4165 89
imp 4166 89
imp 4164 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4163 4181
imp 4182 89
imp 4159 4183
imp 4184 89
= 2811 1022
imp 4186 89
all 4187
imp 4188 89
imp 4189 216
= 1023 1222
imp 4191 89
all 4192
imp 4193 89
= 2190 1466
imp 2227 1661
imp 4196 89
imp 4197 89
imp 2845 4198
imp 4199 89
imp 4200 89
imp 4195 4201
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
imp 4212 89
all 4213
imp 4214 89
imp 4194 4215
imp 4216 89
imp 4190 4217
imp 4218 89
imp 4185 4219
imp 4154 4220
imp 4120 4221
all 4222
all 4223
= 1446 765
= 2609 127
imp 4226 89
all 4227
imp 4228 89
imp 4229 1306
= 128 798
imp 4231 89
all 4232
imp 4233 89
= 1457 1084
= 1046 2721
imp 4236 89
all 4237
imp 4238 89
+ 2726 446
= 17 4240
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
imp 4239 4245
imp 4246 89
imp 4247 89
imp 2719 4248
imp 4249 89
imp 4250 89
imp 258 4251
imp 4252 89
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
all 4257
imp 4258 89
imp 4259 1520
imp 4260 89
imp 4261 89
imp 4235 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
imp 4234 4276
imp 4277 89
imp 4230 4278
imp 4279 89
= 2609 636
imp 4281 89
all 4282
imp 4283 89
imp 4284 191
= 637 798
imp 4286 89
all 4287
imp 4288 89
= 1551 1084
imp 4259 1590
imp 4291 89
imp 4292 89
imp 4290 4293
imp 4294 89
imp 4295 89
all 4296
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
imp 4289 4307
imp 4308 89
imp 4285 4309
imp 4310 89
+ 1865 1
= 4312 636
imp 4313 89
all 4314
imp 4315 89
imp 4316 216
= 637 1187
imp 4318 89
all 4319
imp 4320 89
= 1551 1085
= 1046 2651
imp 4323 89
all 4324
imp 4325 89
+ 2656 446
= 17 4327
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
imp 4326 4332
imp 4333 89
imp 4334 89
imp 2648 4335
imp 4336 89
imp 4337 89
imp 258 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 1664
imp 4347 89
imp 4348 89
imp 4322 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4321 4363
imp 4364 89
imp 4317 4365
imp 4366 89
imp 4311 4367
imp 4280 4368
imp 4225 4369
all 4370
all 4371
all 4372
spec 1692 127 2959
spec 4373 112 4374
spec 4224 1 4375
spec 4118 17 4376
spec 4114 5 4377
mp 1852 4378 2959
mp 4051 4379 2959
mp 4026 4380 2959
mp 4001 2959 4381
intro 4382
gen 4383
mp 1854 3968 4384
intro 4385
dne 4386
mp 1975 2959 4387
intro 4388
imp 1617 191
imp 1654 1590
imp 4391 89
imp 4392 89
imp 1619 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
imp 4401 89
all 4402
imp 4403 89
imp 4404 89
all 4405
imp 4406 89
imp 642 4407
imp 4408 89
imp 4390 4409
imp 4410 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 4415 89
all 4416
imp 4417 89
imp 4418 1694
= 113 112
imp 4420 89
all 4421
imp 4422 89
= 1312 590
imp 1372 1761
imp 4425 89
imp 4426 89
imp 1214 4427
imp 4428 89
imp 4429 89
imp 4424 4430
imp 4431 89
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 89
all 4442
imp 4443 89
imp 4423 4444
imp 4445 89
imp 4419 4446
imp 4447 89
imp 4418 1306
imp 1214 1381
imp 4450 89
imp 4451 89
imp 4424 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
all 4461
imp 4462 89
imp 4463 89
all 4464
imp 4465 89
imp 4423 4466
imp 4467 89
imp 4449 4468
imp 4469 89
= 637 127
imp 4471 89
all 4472
imp 4473 89
imp 4474 1982
= 128 127
imp 4476 89
all 4477
imp 4478 89
= 1457 597
imp 1348 4030
imp 4481 89
imp 4482 89
imp 4480 4483
imp 4484 89
imp 4485 89
all 4486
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
imp 4479 4497
imp 4498 89
imp 4475 4499
imp 4500 89
imp 4474 191
imp 1517 1272
imp 4503 89
imp 4504 89
imp 1348 4505
imp 4506 89
imp 4507 89
imp 4480 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4479 4522
imp 4523 89
imp 4502 4524
imp 4525 89
imp 4526 3224
imp 4501 4527
= 1046 446
imp 4529 89
all 4530
imp 4531 89
imp 4532 1306
= 3346 446
imp 4534 89
all 4535
imp 4536 89
= 3624 765
imp 3649 1378
imp 4539 89
imp 4540 89
imp 1493 4541
imp 4542 89
imp 4543 89
imp 4538 4544
imp 4545 89
imp 4546 89
all 4547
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
imp 4537 4558
imp 4559 89
imp 4533 4560
imp 4561 89
imp 4532 191
imp 3649 1272
imp 4564 89
imp 4565 89
imp 1493 4566
imp 4567 89
imp 4568 89
imp 4538 4569
imp 4570 89
imp 4571 89
all 4572
imp 4573 89
imp 4574 89
all 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4537 4583
imp 4584 89
imp 4563 4585
imp 4586 89
imp 4587 104
imp 4562 4588
all 4589
= 2045 112
imp 4591 89
all 4592
imp 4593 89
imp 4594 1306
= 113 590
imp 4596 89
all 4597
imp 4598 89
= 1312 798
imp 2504 1381
imp 4601 89
imp 4602 89
imp 4600 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4599 4617
imp 4618 89
imp 4595 4619
imp 4620 89
imp 4594 191
imp 2504 1406
imp 4623 89
imp 4624 89
imp 4600 4625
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
imp 4636 89
all 4637
imp 4638 89
imp 4599 4639
imp 4640 89
imp 4622 4641
imp 4642 89
imp 4643 104
imp 4621 4644
all 4645
all 4646
spec 1432 17 2959
spec 4647 17 4648
spec 4590 5 4649
spec 4528 51 4650
= 7 127
imp 4652 89
all 4653
imp 4654 89
imp 4655 1982
= 1457 127
imp 1731 4030
imp 4658 89
imp 4659 89
imp 4657 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 710 4674
imp 4675 89
imp 4656 4676
imp 4677 89
subst 4678 112 17 2959 2959
mp 4470 4651 4679
spec 1785 17 2959
mp 4448 4680 4681
refl 5
law 4683
subst 4414 5 51 4682 4684
= 313 51
imp 1611 191
imp 1545 4687
= 2045 17
imp 4689 89
all 4690
imp 4691 89
imp 4692 191
= 25 590
imp 4694 89
all 4695
imp 4696 89
= 1177 798
imp 2504 1275
imp 4699 89
imp 4700 89
imp 4698 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 4697 4715
imp 4716 89
imp 4693 4717
imp 4718 89
imp 4719 191
imp 4692 4720
all 4721
spec 1300 112 2959
spec 4722 168 4723
spec 4688 1 4724
= 7 636
imp 4726 89
all 4727
imp 4728 89
= 1 127
refl 112
law 4731
subst 4730 112 17 2959 4732
spec 92 168 2959
subst 4729 17 112 4733 4734
mp 1850 4725 4735
mp 1916 4736 2959
subst 3375 1 0 4737 3384
add0 51
law 4739
subst 4686 0 1 4738 4740
subst 4413 51 5 4685 4741
refl 8
law 4743
subst 4412 8 51 4742 4744
imp 4729 1694
= 1551 127
imp 1587 1761
imp 4748 89
imp 4749 89
imp 1731 4750
imp 4751 89
imp 4752 89
imp 4747 4753
imp 4754 89
imp 4755 89
all 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 3947 4767
imp 4768 89
imp 4746 4769
imp 4770 89
= 380 193
refl 168
law 4773
subst 4772 17 112 4733 4774
spec 1785 168 2959
subst 4771 168 380 4775 4776
subst 4411 51 8 4745 4777
mp 1975 2959 4778
intro 4779
mp 3940 4389 4780
intro 4781
dne 4782
mp 1975 2959 4783
intro 4784
= 13 0
imp 1451 191
imp 1493 4505
imp 4788 89
imp 4789 89
imp 1458 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 1456 4804
imp 4805 89
imp 4787 4806
imp 4807 89
imp 4808 191
imp 1451 4809
spec 4722 17 4723
spec 4810 5 4811
mp 1305 4812 2959
mp 1402 4813 2959
subst 4414 5 0 4814 4684
= 2 0
= 113 380
imp 4817 89
all 4818
imp 4819 89
imp 710 3955
imp 1451 4821
= 2045 5
imp 4823 89
all 4824
imp 4825 89
imp 108 4826
imp 4692 4827
all 4828
spec 125 380 2959
spec 4829 17 4830
spec 4822 168 4831
mp 1305 4832 2959
spec 102 17 2959
mp 4820 4833 4834
mp 1850 4725 4835
mp 1916 4836 2959
subst 3375 1 0 4837 3384
add0 0
law 4839
subst 4816 0 1 4838 4840
subst 4786 0 5 4815 4841
subst 4412 8 0 4842 4744
imp 2968 1787
imp 1654 1822
imp 4845 89
imp 4846 89
imp 2974 4847
imp 4848 89
imp 4849 89
all 4850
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
imp 2973 4861
imp 4862 89
imp 4844 4863
imp 4864 89
imp 2968 4865
spec 1845 380 2959
spec 4866 168 4867
= 1613 6
imp 4869 89
all 4870
imp 4871 89
imp 3955 4872
spec 175 380 2959
spec 4873 17 4874
mp 1305 4875 2959
mp 1921 4868 4876
subst 4411 0 8 4843 4877
mp 1975 2959 4878
intro 4879
mp 3938 4785 4880
intro 4881
dne 4882
intro 4883
intro 4884
gen 4885
gen 4886
gen 4887
gen 4888
mp 1981 3937 4889
intro 4890
refl 0
law 4892
intro 4893
mp 1788 2959 4894
= 169 17
imp 4896 89
all 4897
imp 4898 89
spec 181 5 2959
imp 108 3283
imp 1267 4901
= 637 17
imp 4903 89
all 4904
imp 4905 89
imp 108 3947
imp 4906 4907
all 4908
spec 125 6 2959
spec 4909 1 4910
spec 4902 5 4911
mp 186 4912 2959
mp 204 4913 2959
mp 4899 4900 4914
intro 4915
dne 4916
intro 4917
mp 1840 4895 4918
intro 4919
intro 4920
gen 4921
gen 4922
mp 1846 4891 4923
intro 4924
spec 892 1 2959
imp 4899 1694
= 25 17
imp 4928 89
all 4929
imp 4930 89
= 1177 446
imp 1249 1761
imp 4933 89
imp 4934 89
imp 1813 4935
imp 4936 89
imp 4937 89
imp 4932 4938
imp 4939 89
imp 4940 89
all 4941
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
imp 4931 4952
imp 4953 89
imp 4927 4954
imp 4955 89
* 52 51
= 4957 1
+ 5 0
= 4959 5
+ 17 0
= 4961 17
= 1756 5
imp 4963 4448
imp 917 4964
imp 1016 4965
imp 1016 4966
imp 4962 4967
= 3137 112
= 1046 1121
imp 4970 89
all 4971
imp 4972 89
+ 1126 446
= 17 4974
imp 4975 89
all 4976
imp 4977 89
imp 4978 89
imp 4973 4979
imp 4980 89
imp 4981 89
imp 1119 4982
imp 4983 89
imp 4984 89
imp 258 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
= 637 1121
imp 4994 89
all 4995
imp 4996 89
+ 1126 127
= 17 4998
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
imp 4997 5003
imp 5004 89
imp 5005 89
imp 1119 5006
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
imp 4474 1694
imp 1517 1761
imp 5019 89
imp 5020 89
imp 1348 5021
imp 5022 89
imp 5023 89
imp 4480 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 4479 5038
imp 5039 89
imp 5018 5040
imp 5041 89
imp 1757 5042
imp 917 5043
imp 5017 5044
imp 4993 5045
imp 4969 5046
all 5047
= 3139 127
imp 4532 1694
imp 3649 1761
imp 5051 89
imp 5052 89
imp 1493 5053
imp 5054 89
imp 5055 89
imp 4538 5056
imp 5057 89
imp 5058 89
all 5059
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
imp 4537 5070
imp 5071 89
imp 5050 5072
imp 5073 89
imp 1757 5074
imp 917 5075
imp 1755 5076
imp 1731 5077
imp 5049 5078
all 5079
all 5080
= 2045 590
imp 5082 89
all 5083
imp 5084 89
imp 5085 1694
= 1030 590
imp 5087 89
all 5088
imp 5089 89
= 1035 798
imp 1112 1761
imp 5092 89
imp 5093 89
imp 2504 5094
imp 5095 89
imp 5096 89
imp 5091 5097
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
imp 5108 89
all 5109
imp 5110 89
imp 5090 5111
imp 5112 89
imp 5086 5113
imp 5114 89
imp 1757 5115
imp 1146 5116
imp 1249 5117
imp 1813 5118
imp 4932 5119
all 5120
all 5121
all 5122
= 1023 597
imp 5124 89
all 5125
imp 5126 89
imp 5127 1028
= 2264 597
imp 5129 89
all 5130
imp 5131 89
= 2269 1036
imp 2294 1152
imp 5134 89
imp 5135 89
imp 1075 5136
imp 5137 89
imp 5138 89
imp 5133 5139
imp 5140 89
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
all 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
imp 5132 5153
imp 5154 89
imp 5128 5155
imp 5156 89
imp 1251 5157
imp 1146 5158
imp 1372 5159
imp 1214 5160
imp 4424 5161
all 5162
all 5163
all 5164
all 5165
= 1177 597
imp 2571 1028
= 1030 765
imp 5169 89
all 5170
imp 5171 89
= 1035 1179
imp 2900 1155
imp 5174 89
imp 5175 89
imp 5173 5176
imp 5177 89
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5172 5190
imp 5191 89
imp 5168 5192
imp 5193 89
imp 1251 5194
imp 1146 5195
imp 1249 5196
imp 1348 5197
imp 5167 5198
all 5199
all 5200
all 5201
all 5202
all 5203
spec 1444 5 2959
spec 5204 5 5205
spec 5166 51 5206
spec 5123 0 5207
spec 5081 1 5208
spec 5048 1 5209
spec 4968 51 5210
add0 5
law 5212
mp 4960 5211 5213
mp 847 5214 2959
mp 847 5215 2959
mp 312 5216 2959
* 5 51
* 5218 51
= 5219 1
spec 53 1 2959
= 5219 52
refl 4957
law 5223
subst 5222 52 1 5221 5224
subst 5220 52 1 5221 5225
mp 4958 5217 5226
mp 4956 2959 5227
intro 5228
gen 5229
mp 891 4926 5230
intro 5231
dne 5232
gen 5233
mp 1786 4925 5234
intro 5235
= 740 1224
imp 5237 89
all 5238
imp 5239 89
+ 1229 112
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 89
imp 1221 5249
imp 5250 89
imp 5251 89
imp 258 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
spec 892 127 2959
imp 3410 3969
imp 3441 3977
imp 5265 89
imp 5266 89
imp 2401 5267
imp 5268 89
imp 5269 89
imp 3417 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
all 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 3415 5284
imp 5285 89
imp 5264 5286
imp 5287 89
= 3337 0
imp 3497 5289
+ 597 590
* 59 5291
= 5292 17
imp 5293 89
imp 1146 5294
imp 5295 89
imp 5296 89
imp 2087 5297
imp 5298 89
imp 5299 89
imp 2639 5300
imp 5301 89
imp 5302 89
imp 3503 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
all 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 3502 5317
imp 5318 89
imp 5290 5319
imp 5320 89
= 1696 0
imp 4189 5322
+ 765 597
* 59 5324
= 5325 17
imp 5326 89
imp 1146 5327
imp 5328 89
imp 5329 89
imp 2227 5330
imp 5331 89
imp 5332 89
imp 2845 5333
imp 5334 89
imp 5335 89
imp 4195 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 4194 5350
imp 5351 89
imp 5323 5352
imp 5353 89
* 638 1
* 1120 5355
* 5356 1696
* 1022 17
= 5357 5358
= 169 1321
imp 5360 89
all 5361
imp 5362 89
imp 5363 297
all 5364
all 5365
* 1222 112
s 5367
+ 5368 1
* 2810 5
s 5370
= 5369 5371
imp 5372 89
all 5373
imp 5374 89
* 1 5371
+ 5376 5367
= 17 5377
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
imp 5375 5382
imp 5383 89
imp 5384 89
imp 5366 5385
imp 5386 89
imp 5387 89
imp 258 5388
imp 5389 89
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
* 1187 127
s 5397
+ 5398 1
= 5399 1867
imp 5400 89
all 5401
imp 5402 89
+ 1872 5397
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5403 5409
imp 5410 89
imp 5411 89
imp 1864 5412
imp 5413 89
imp 5414 89
imp 258 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
* 1321 446
s 5424
+ 5425 1
= 5426 1562
imp 5427 89
all 5428
imp 5429 89
+ 1567 5424
= 17 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 89
imp 5430 5436
imp 5437 89
imp 5438 89
imp 1559 5439
imp 5440 89
imp 5441 89
imp 258 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
+ 848 638
= 5451 1022
+ 1022 848
= 5453 1222
* 1466 590
s 5455
+ 5456 1
= 5457 1629
imp 5458 89
all 5459
imp 5460 89
+ 1634 5455
= 17 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5461 5467
imp 5468 89
imp 5469 89
imp 1626 5470
imp 5471 89
imp 5472 89
imp 258 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
imp 5478 89
all 5479
imp 5480 89
= 740 1867
imp 5482 89
all 5483
imp 5484 89
+ 1872 112
= 17 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 5493 89
imp 1864 5494
imp 5495 89
imp 5496 89
imp 258 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
* 5358 1
* 5506 1655
= 5507 5367
= 4312 1222
imp 5509 89
all 5510
imp 5511 89
= 1655 0
imp 5512 5513
= 2371 1187
imp 5515 89
all 5516
imp 5517 89
= 2376 1085
+ 798 765
* 59 5520
= 5521 17
imp 5522 89
imp 1146 5523
imp 5524 89
imp 5525 89
imp 2438 5526
imp 5527 89
imp 5528 89
imp 4346 5529
imp 5530 89
imp 5531 89
imp 5519 5532
imp 5533 89
imp 5534 89
all 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5518 5546
imp 5547 89
imp 5514 5548
imp 5549 89
imp 5508 5550
imp 5505 5551
imp 5450 5552
imp 5481 5553
imp 5454 5554
+ 1222 1022
= 5556 1187
* 1085 597
s 5558
+ 5559 1
= 5560 2062
imp 5561 89
all 5562
imp 5563 89
+ 2067 5558
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 2059 5573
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
= 740 1562
imp 5585 89
all 5586
imp 5587 89
+ 1567 112
= 17 5589
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
imp 5588 5594
imp 5595 89
imp 5596 89
imp 1559 5597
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
= 3972 5397
+ 1560 1
= 5610 1187
imp 5611 89
all 5612
imp 5613 89
= 3971 0
imp 5614 5615
= 2609 1321
imp 5617 89
all 5618
imp 5619 89
= 2614 1048
v n18
s 5622
= 169 5623
imp 5624 89
all 5625
imp 5626 89
imp 5627 297
all 5628
all 5629
s 2403
* 5631 5
s 5632
= 1046 5633
imp 5634 89
all 5635
imp 5636 89
* 1 5633
+ 5638 446
= 17 5639
imp 5640 89
all 5641
imp 5642 89
imp 5643 89
imp 5637 5644
imp 5645 89
imp 5646 89
imp 5630 5647
imp 5648 89
imp 5649 89
imp 258 5650
imp 5651 89
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
all 5656
imp 5657 89
+ 1036 798
* 59 5659
= 5660 17
imp 5661 89
imp 1146 5662
imp 5663 89
imp 5664 89
imp 2676 5665
imp 5666 89
imp 5667 89
imp 5658 5668
imp 5669 89
imp 5670 89
imp 5621 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
all 5683
imp 5684 89
imp 5620 5685
imp 5686 89
imp 5616 5687
imp 5688 89
imp 5609 5689
imp 5608 5690
imp 3441 5691
imp 5584 5692
imp 5557 5693
all 5694
+ 1187 1222
= 5696 1321
= 740 1629
imp 5698 89
all 5699
imp 5700 89
+ 1634 112
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 1626 5710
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
+ 1627 1
= 5722 1321
imp 5723 89
all 5724
imp 5725 89
= 5291 0
imp 5726 5727
+ 1321 1
= 5729 1466
imp 5730 89
all 5731
imp 5732 89
+ 1048 112
= 5734 2052
v n19
s 5736
= 169 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 297
all 5742
all 5743
s 2641
* 5745 5
s 5746
= 1046 5747
imp 5748 89
all 5749
imp 5750 89
* 1 5747
+ 5752 446
= 17 5753
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
imp 5751 5758
imp 5759 89
imp 5760 89
imp 5744 5761
imp 5762 89
imp 5763 89
imp 258 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
all 5770
imp 5771 89
= 637 5633
imp 5773 89
all 5774
imp 5775 89
+ 5638 127
= 17 5777
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
imp 5776 5782
imp 5783 89
imp 5784 89
imp 5630 5785
imp 5786 89
imp 5787 89
imp 258 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
all 5794
imp 5795 89
+ 1179 1036
* 59 5797
= 5798 17
imp 5799 89
imp 1146 5800
imp 5801 89
imp 5802 89
imp 5796 5803
imp 5804 89
imp 5805 89
imp 5772 5806
imp 5807 89
imp 5808 89
imp 5735 5809
imp 5810 89
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
all 5815
imp 5816 89
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
all 5821
imp 5822 89
imp 5733 5823
imp 5824 89
imp 5728 5825
imp 5826 89
imp 5293 5827
imp 5721 5828
imp 2087 5829
imp 2639 5830
imp 5697 5831
all 5832
all 5833
+ 2060 1
= 5835 1466
imp 5836 89
all 5837
imp 5838 89
= 5324 0
imp 5839 5840
+ 1466 1
= 5842 1085
imp 5843 89
all 5844
imp 5845 89
+ 2052 112
= 5847 2192
v n20
s 5849
= 169 5850
imp 5851 89
all 5852
imp 5853 89
imp 5854 297
all 5855
all 5856
s 5623
* 5858 5
s 5859
= 1046 5860
imp 5861 89
all 5862
imp 5863 89
* 1 5860
+ 5865 446
= 17 5866
imp 5867 89
all 5868
imp 5869 89
imp 5870 89
imp 5864 5871
imp 5872 89
imp 5873 89
imp 5857 5874
imp 5875 89
imp 5876 89
imp 258 5877
imp 5878 89
imp 5879 89
all 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
= 637 5747
imp 5886 89
all 5887
imp 5888 89
+ 5752 127
= 17 5890
imp 5891 89
all 5892
imp 5893 89
imp 5894 89
imp 5889 5895
imp 5896 89
imp 5897 89
imp 5744 5898
imp 5899 89
imp 5900 89
imp 258 5901
imp 5902 89
imp 5903 89
all 5904
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
+ 1084 1179
* 59 5910
= 5911 17
imp 5912 89
imp 1146 5913
imp 5914 89
imp 5915 89
imp 5909 5916
imp 5917 89
imp 5918 89
imp 5885 5919
imp 5920 89
imp 5921 89
imp 5848 5922
imp 5923 89
imp 5924 89
all 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
all 5934
imp 5935 89
imp 5846 5936
imp 5937 89
imp 5841 5938
imp 5939 89
imp 5326 5940
imp 1146 5941
imp 2227 5942
imp 2845 5943
imp 4195 5944
all 5945
all 5946
all 5947
+ 2200 1
= 5949 1085
imp 5950 89
all 5951
imp 5952 89
imp 5953 1028
+ 1085 1
= 5955 1048
imp 5956 89
all 5957
imp 5958 89
+ 2192 112
= 5960 2403
v n21
s 5962
= 169 5963
imp 5964 89
all 5965
imp 5966 89
imp 5967 297
all 5968
all 5969
s 5737
* 5971 5
s 5972
= 1046 5973
imp 5974 89
all 5975
imp 5976 89
* 1 5973
+ 5978 446
= 17 5979
imp 5980 89
all 5981
imp 5982 89
imp 5983 89
imp 5977 5984
imp 5985 89
imp 5986 89
imp 5970 5987
imp 5988 89
imp 5989 89
imp 258 5990
imp 5991 89
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
= 637 5860
imp 5999 89
all 6000
imp 6001 89
+ 5865 127
= 17 6003
imp 6004 89
all 6005
imp 6006 89
imp 6007 89
imp 6002 6008
imp 6009 89
imp 6010 89
imp 5857 6011
imp 6012 89
imp 6013 89
imp 258 6014
imp 6015 89
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 1152
imp 6023 89
imp 6024 89
imp 5998 6025
imp 6026 89
imp 6027 89
imp 5961 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 5959 6042
imp 6043 89
imp 5954 6044
imp 6045 89
imp 1251 6046
imp 1146 6047
imp 2438 6048
imp 4346 6049
imp 5519 6050
all 6051
all 6052
all 6053
all 6054
= 1177 1048
+ 2411 1
= 6057 590
imp 6058 89
all 6059
imp 6060 89
imp 6061 1028
= 1030 2052
imp 6063 89
all 6064
imp 6065 89
= 1035 2641
v n22
s 6068
= 169 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 297
all 6074
all 6075
s 5850
* 6077 5
s 6078
= 1046 6079
imp 6080 89
all 6081
imp 6082 89
* 1 6079
+ 6084 446
= 17 6085
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
imp 6083 6090
imp 6091 89
imp 6092 89
imp 6076 6093
imp 6094 89
imp 6095 89
imp 258 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
imp 6104 1155
imp 6105 89
imp 6106 89
imp 6067 6107
imp 6108 89
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6066 6121
imp 6122 89
imp 6062 6123
imp 6124 89
imp 1251 6125
imp 1146 6126
imp 1249 6127
imp 5658 6128
imp 6056 6129
all 6130
all 6131
all 6132
all 6133
all 6134
spec 1444 1022 2959
spec 6135 848 6136
spec 6055 1696 6137
spec 5948 638 6138
spec 5834 5358 6139
spec 5695 1120 6140
spec 5555 5355 6141
= 5453 1
+ 848 446
s 6144
+ 1022 590
s 6146
= 6147 193
refl 6145
law 6149
subst 6148 6144 597 2959 6150
+ 446 590
+ 51 6152
+ 51 6153
= 1 6147
= 6147 1
+ 6153 51
+ 590 597
+ 51 6158
+ 6159 51
= 6160 1
+ 6152 51
+ 51 6162
+ 6158 51
+ 51 6164
= 6165 313
= 6164 1
+ 51 590
+ 446 6168
+ 590 313
+ 51 1030
= 6170 6171
+ 597 8
+ 5 2264
= 6173 6174
all 6175
spec 34 446 2959
spec 6176 51 6177
spec 6172 590 6178
+ 446 3000
+ 590 3031
= 6181 1030
+ 1 597
= 2264 6183
spec 15 590 2959
spec 6184 51 6185
refl 6180
law 6187
subst 6182 3000 6168 6186 6188
+ 6158 1
+ 590 2264
= 6190 6191
+ 597 5
+ 6193 1
= 6194 6173
all 6195
spec 23 446 2959
spec 6196 590 6197
spec 6192 51 6198
subst 6167 6180 6169 6189 6199
subst 6167 6169 6153 6179 6200
refl 6163
law 6202
subst 6166 6162 6153 6201 6203
+ 6159 1
+ 51 6190
= 6205 6206
+ 3197 1
+ 51 8
= 6208 6209
all 6210
spec 23 51 2959
spec 6211 6152 6212
spec 6207 51 6213
subst 6161 6163 6154 6204 6214
s 6153
= 1 6160
+ 6153 0
s 6218
+ 6159 0
s 6220
= 6221 193
add0 6153
law 6223
refl 6219
law 6225
subst 6222 6218 6153 6224 6226
addS 6153 0
law 6228
subst 6161 6219 6216 6227 6229
refl 6157
law 6231
subst 6217 6157 6216 6230 6232
= 6146 1
+ 6168 446
+ 51 597
+ 6236 590
= 6237 1
+ 51 3971
+ 51 5291
= 6240 313
spec 6184 446 6185
refl 6239
law 6243
subst 6241 3971 6152 6242 6244
+ 6236 1
+ 51 2264
= 6246 6247
spec 6211 590 6212
spec 6248 446 6249
subst 6238 6239 6153 6245 6250
= 6146 3005
= 1022 1
= 1 3031
= 3031 1
+ 597 0
s 6256
= 6257 193
add0 590
law 6259
refl 3013
law 6261
subst 6258 3012 590 6260 6262
addS 590 0
law 6264
subst 6255 3013 848 6263 6265
refl 3000
law 6267
subst 6254 3000 848 6266 6268
subst 6253 3000 6168 6186 6269
refl 6144
law 6271
subst 6252 848 6168 6270 6272
subst 6234 6235 6153 6251 6273
subst 6148 6144 6153 6274 6150
subst 6156 6216 6157 6233 6275
subst 6156 6157 6154 6215 6276
subst 6155 6145 6154 6277 6150
+ 6168 3002
+ 6236 6168
= 6280 1
+ 590 3002
+ 51 6282
+ 597 6168
+ 51 6284
= 6285 313
= 6284 1
+ 597 313
= 6288 6247
+ 765 8
+ 5 2474
= 6290 6291
all 6292
spec 34 590 2959
spec 6293 51 6294
spec 6289 446 6295
subst 6287 6239 6153 6245 6296
refl 6283
law 6298
subst 6286 6282 6153 6297 6299
spec 6248 3002 6249
subst 6281 6283 6154 6300 6301
+ 6168 638
+ 6236 848
= 6304 6246
refl 6303
law 6306
subst 6305 638 3002 3026 6307
+ 1 848
= 5453 6309
refl 5451
law 6311
subst 6310 848 6168 6270 6312
subst 6143 6303 6279 6308 6313
subst 6143 6279 6154 6302 6314
subst 6143 6154 6145 6278 6315
subst 6143 6145 1022 6151 6316
mp 5452 6142 6317
= 740 1468
imp 6319 89
all 6320
imp 6321 89
+ 1473 112
= 17 6323
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 6322 6328
imp 6329 89
imp 6330 89
imp 1465 6331
imp 6332 89
imp 6333 89
imp 258 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
all 6340
imp 6341 89
* 1466 112
s 6343
+ 6344 1
= 6345 1629
imp 6346 89
all 6347
imp 6348 89
+ 1634 6343
= 17 6350
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6349 6355
imp 6356 89
imp 6357 89
imp 1626 6358
imp 6359 89
imp 6360 89
imp 258 6361
imp 6362 89
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
all 6367
imp 6368 89
imp 6342 6369
spec 888 597 2959
spec 6370 17 6371
mp 1348 6372 2959
mp 5450 6318 6373
= 740 1323
imp 6375 89
all 6376
imp 6377 89
+ 1328 112
= 17 6379
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
imp 6378 6384
imp 6385 89
imp 6386 89
imp 1320 6387
imp 6388 89
imp 6389 89
imp 258 6390
imp 6391 89
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
* 1321 112
s 6399
+ 6400 1
= 6401 1562
imp 6402 89
all 6403
imp 6404 89
+ 1567 6399
= 17 6406
imp 6407 89
all 6408
imp 6409 89
imp 6410 89
imp 6405 6411
imp 6412 89
imp 6413 89
imp 1559 6414
imp 6415 89
imp 6416 89
imp 258 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 89
all 6423
imp 6424 89
imp 6398 6425
spec 888 590 2959
spec 6426 5 6427
mp 1372 6428 2959
mp 5423 6374 6429
= 740 1189
imp 6431 89
all 6432
imp 6433 89
+ 1194 112
= 17 6435
imp 6436 89
all 6437
imp 6438 89
imp 6439 89
imp 6434 6440
imp 6441 89
imp 6442 89
imp 1186 6443
imp 6444 89
imp 6445 89
imp 258 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
* 1187 112
s 6455
+ 6456 1
= 6457 1867
imp 6458 89
all 6459
imp 6460 89
+ 1872 6455
= 17 6462
imp 6463 89
all 6464
imp 6465 89
imp 6466 89
imp 6461 6467
imp 6468 89
imp 6469 89
imp 1864 6470
imp 6471 89
imp 6472 89
imp 258 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
all 6479
imp 6480 89
imp 6454 6481
spec 888 446 2959
spec 6482 1 6483
mp 5260 6484 2959
mp 5396 6430 6485
* 5358 1120
* 6487 1655
= 6488 1
* 5 5355
* 6490 127
* 848 6491
* 1120 1
* 6493 112
* 638 6494
+ 6492 6495
* 17 1120
* 6497 446
* 1022 6498
* 5358 5
* 6500 127
* 848 6501
+ 6499 6502
= 6503 1
* 848 17
* 638 17
+ 6505 6506
* 1022 112
* 848 112
+ 6508 6509
* 193 112
= 6510 6511
= 1 765
= 1 6146
subst 6514 6144 597 2959 6272
refl 597
law 6516
subst 6513 597 6144 6515 6517
= 6510 1
* 17 446
* 17 590
+ 6520 6521
+ 17 6522
+ 17 6523
* 6145 17
* 6147 112
= 1 6526
= 6526 1
* 6154 17
+ 51 6159
* 6530 112
= 6531 1
* 51 17
* 6153 17
+ 6533 6534
* 51 112
* 6159 112
+ 6536 6537
= 6538 1
+ 17 6534
+ 112 6537
= 6541 113
= 6537 1
* 6152 17
+ 6533 6544
* 6158 112
+ 6536 6546
= 6547 1
+ 17 6544
+ 112 6546
= 6550 113
= 6546 1
* 446 17
* 590 17
+ 6553 6554
* 590 112
* 597 112
+ 6556 6557
= 6558 1
+ 6520 6554
* 112 590
+ 6561 6557
+ 6561 1
= 6562 6563
* 597 1
* 1 597
= 6565 6566
spec 66 590 2959
spec 6567 17 6568
refl 6560
law 6570
subst 6564 6554 6521 6569 6571
+ 1 6557
= 6558 6573
* 590 1
* 1 590
= 6575 6576
spec 66 446 2959
spec 6577 17 6578
refl 6555
law 6580
subst 6574 6553 6520 6579 6581
subst 6559 6560 6522 6572 6582
* 6158 1
+ 6575 6565
= 6584 6585
* 6193 1
+ 6565 59
= 6587 6588
all 6589
spec 80 446 2959
spec 6590 590 6591
spec 6586 17 6592
subst 6552 6555 6522 6583 6593
refl 6549
law 6595
subst 6551 6544 6522 6594 6596
+ 1 6546
= 6547 6598
spec 56 17 2959
refl 6545
law 6601
subst 6599 6533 17 6600 6602
subst 6548 6549 6523 6597 6603
* 6159 1
+ 55 6584
= 6605 6606
* 3197 1
+ 55 59
= 6608 6609
all 6610
spec 80 51 2959
spec 6611 6152 6612
spec 6607 17 6613
subst 6543 6545 6523 6604 6614
refl 6540
law 6616
subst 6542 6534 6523 6615 6617
+ 1 6537
= 6538 6619
refl 6535
law 6621
subst 6620 6533 17 6600 6622
subst 6539 6540 6524 6618 6623
* 6530 1
+ 55 6605
= 6625 6626
spec 6611 6153 6612
spec 6627 17 6628
subst 6532 6535 6524 6624 6629
* 1 112
= 6526 6631
refl 6525
law 6633
subst 6632 6145 6154 6277 6634
subst 6528 6529 6524 6630 6635
subst 6527 6525 6524 6636 6634
+ 17 6521
+ 17 6520
+ 6638 6639
* 112 597
+ 112 6641
+ 112 6561
+ 6642 6643
= 6644 1
+ 6521 6639
+ 17 6646
+ 6641 6643
+ 112 6648
= 6649 113
= 6648 1
+ 6521 6520
+ 17 6652
+ 6641 6561
+ 112 6654
= 6655 113
+ 6641 1
+ 1 6641
= 6657 6658
spec 15 6521 2959
spec 6659 6520 6660
refl 6653
law 6662
subst 6656 6652 6522 6661 6663
+ 6641 113
+ 112 6657
= 6665 6666
* 127 765
+ 6668 8
+ 6668 1
+ 5 6670
= 6669 6671
all 6672
spec 34 6521 2959
spec 6673 17 6674
spec 6667 6520 6675
subst 6651 6653 6523 6664 6676
refl 6647
law 6678
subst 6650 6646 6523 6677 6679
+ 6642 1
= 6681 6666
+ 127 5
+ 6683 1
+ 127 8
= 6684 6685
all 6686
spec 23 17 2959
spec 6687 6521 6688
spec 6682 6639 6689
subst 6645 6647 6524 6680 6690
+ 6638 6506
+ 6642 6509
= 6693 6681
= 6509 1
* 3002 17
* 6168 112
= 6697 1
+ 6533 6553
+ 6536 6556
= 6700 1
+ 17 6553
+ 112 6556
= 6703 113
refl 6702
law 6705
subst 6704 6553 6520 6579 6706
+ 1 6556
= 6700 6708
refl 6699
law 6710
subst 6709 6533 17 6600 6711
subst 6701 6702 6639 6707 6712
* 6168 1
+ 55 6575
= 6714 6715
spec 6611 446 6612
spec 6716 17 6717
subst 6698 6699 6639 6713 6718
= 6509 6631
refl 6506
law 6721
subst 6720 638 3002 3026 6722
subst 6695 6696 6639 6719 6723
refl 6692
law 6725
subst 6694 6506 6639 6724 6726
+ 1 6509
= 6510 6728
= 6508 1
* 6168 17
* 6236 112
= 6732 1
+ 6533 6554
+ 6536 6557
= 6735 1
+ 17 6554
+ 112 6557
= 6738 113
refl 6737
law 6740
subst 6739 6554 6521 6569 6741
= 6735 6573
refl 6734
law 6744
subst 6743 6533 17 6600 6745
subst 6736 6737 6638 6742 6746
* 6236 1
+ 55 6565
= 6748 6749
spec 6611 590 6612
spec 6750 17 6751
subst 6733 6734 6638 6747 6752
= 6508 6631
refl 6505
law 6755
subst 6754 848 6168 6270 6756
subst 6730 6731 6638 6753 6757
refl 6507
law 6759
subst 6729 6505 6638 6758 6760
subst 6519 6692 6640 6727 6761
subst 6519 6640 6524 6691 6762
subst 6519 6524 6525 6637 6763
subst 6512 6144 597 6518 6764
* 1022 1
+ 6766 6502
= 6767 6510
= 1 6498
+ 590 638
= 6770 597
imp 4124 1028
imp 2900 5136
imp 6773 89
imp 6774 89
imp 4130 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
all 6787
imp 6788 89
imp 4129 6789
imp 6790 89
imp 6772 6791
imp 6792 89
= 2609 765
imp 6794 89
all 6795
imp 6796 89
imp 6797 2184
= 2474 798
imp 6799 89
all 6800
imp 6801 89
= 2479 1084
imp 2538 2233
imp 6804 89
imp 6805 89
imp 4259 6806
imp 6807 89
imp 6808 89
imp 6803 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
all 6815
imp 6816 89
imp 6817 89
all 6818
imp 6819 89
imp 6820 89
all 6821
imp 6822 89
imp 6802 6823
imp 6824 89
imp 6798 6825
imp 6826 89
+ 597 848
= 6828 765
= 2045 1468
imp 6830 89
all 6831
imp 6832 89
+ 1473 590
= 17 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6833 6839
imp 6840 89
imp 6841 89
imp 1465 6842
imp 6843 89
imp 6844 89
imp 258 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
* 70 446
= 6854 112
imp 5505 6855
imp 1348 6856
imp 6853 6857
imp 6829 6858
imp 6827 6859
= 5729 798
imp 6861 89
all 6862
imp 6863 89
imp 6864 2369
= 2706 1036
imp 6866 89
all 6867
imp 6868 89
= 2711 1047
= 169 5622
imp 6871 89
all 6872
imp 6873 89
imp 6874 297
all 6875
all 6876
* 2403 5
s 6878
= 1046 6879
imp 6880 89
all 6881
imp 6882 89
* 1 6879
+ 6884 446
= 17 6885
imp 6886 89
all 6887
imp 6888 89
imp 6889 89
imp 6883 6890
imp 6891 89
imp 6892 89
imp 6877 6893
imp 6894 89
imp 6895 89
imp 258 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 2746 2444
imp 6905 89
imp 6906 89
imp 6904 6907
imp 6908 89
imp 6909 89
imp 6870 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
all 6922
imp 6923 89
imp 6869 6924
imp 6925 89
imp 6865 6926
imp 6927 89
+ 765 1022
= 6929 798
= 1023 1087
imp 6931 89
all 6932
imp 6933 89
+ 1092 597
= 17 6935
imp 6936 89
all 6937
imp 6938 89
imp 6939 89
imp 6934 6940
imp 6941 89
imp 6942 89
imp 1083 6943
imp 6944 89
imp 6945 89
imp 258 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
= 1984 127
imp 5608 6955
imp 3649 6956
imp 6954 6957
imp 6930 6958
imp 6928 6959
all 6960
= 5842 1036
imp 6962 89
all 6963
imp 6964 89
= 597 0
imp 6965 6966
= 3255 1179
imp 6968 89
all 6969
imp 6970 89
+ 1047 112
= 6972 1076
= 169 5736
imp 6974 89
all 6975
imp 6976 89
imp 6977 297
all 6978
all 6979
* 2641 5
s 6981
= 1046 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 446
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 89
imp 6980 6996
imp 6997 89
imp 6998 89
imp 258 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
= 637 6879
imp 7008 89
all 7009
imp 7010 89
+ 6884 127
= 17 7012
imp 7013 89
all 7014
imp 7015 89
imp 7016 89
imp 7011 7017
imp 7018 89
imp 7019 89
imp 6877 7020
imp 7021 89
imp 7022 89
imp 258 7023
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 7028 89
all 7029
imp 7030 89
* 59 1179
= 7032 17
imp 7033 89
imp 1146 7034
imp 7035 89
imp 7036 89
imp 7031 7037
imp 7038 89
imp 7039 89
imp 7007 7040
imp 7041 89
imp 7042 89
imp 6973 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 89
all 7055
imp 7056 89
imp 6971 7057
imp 7058 89
imp 6967 7059
imp 7060 89
+ 798 1222
= 7062 1036
imp 5721 2296
imp 1112 7064
imp 1075 7065
imp 7063 7066
imp 7061 7067
all 7068
all 7069
= 5955 1179
imp 7071 89
all 7072
imp 7073 89
= 765 0
imp 7074 7075
+ 1179 1
= 7077 1084
imp 7078 89
all 7079
imp 7080 89
+ 1076 112
= 7082 1038
= 169 5849
imp 7084 89
all 7085
imp 7086 89
imp 7087 297
all 7088
all 7089
* 5623 5
s 7091
= 1046 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 446
= 17 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
imp 7105 89
imp 7090 7106
imp 7107 89
imp 7108 89
imp 258 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
= 637 6982
imp 7118 89
all 7119
imp 7120 89
+ 6987 127
= 17 7122
imp 7123 89
all 7124
imp 7125 89
imp 7126 89
imp 7121 7127
imp 7128 89
imp 7129 89
imp 6980 7130
imp 7131 89
imp 7132 89
imp 258 7133
imp 7134 89
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
* 59 1084
= 7142 17
imp 7143 89
imp 1146 7144
imp 7145 89
imp 7146 89
imp 7141 7147
imp 7148 89
imp 7149 89
imp 7117 7150
imp 7151 89
imp 7152 89
imp 7083 7153
imp 7154 89
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
all 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
imp 7164 89
all 7165
imp 7166 89
imp 7081 7167
imp 7168 89
imp 7076 7169
imp 7170 89
imp 1146 1148
imp 2294 7172
imp 2900 7173
imp 4130 7174
imp 7171 7175
all 7176
all 7177
all 7178
+ 1048 1
= 7180 1084
imp 7181 89
all 7182
imp 7183 89
imp 7184 1028
+ 1084 1
= 7186 1047
imp 7187 89
all 7188
imp 7189 89
+ 1038 112
= 7191 2402
= 169 5962
imp 7193 89
all 7194
imp 7195 89
imp 7196 297
all 7197
all 7198
* 5737 5
s 7200
= 1046 7201
imp 7202 89
all 7203
imp 7204 89
* 1 7201
+ 7206 446
= 17 7207
imp 7208 89
all 7209
imp 7210 89
imp 7211 89
imp 7205 7212
imp 7213 89
imp 7214 89
imp 7199 7215
imp 7216 89
imp 7217 89
imp 258 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
= 637 7092
imp 7227 89
all 7228
imp 7229 89
+ 7097 127
= 17 7231
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 7230 7236
imp 7237 89
imp 7238 89
imp 7090 7239
imp 7240 89
imp 7241 89
imp 258 7242
imp 7243 89
imp 7244 89
all 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 1152
imp 7251 89
imp 7252 89
imp 7226 7253
imp 7254 89
imp 7255 89
imp 7192 7256
imp 7257 89
imp 7258 89
all 7259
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
imp 7190 7270
imp 7271 89
imp 7185 7272
imp 7273 89
imp 2538 1252
imp 4259 7275
imp 6803 7276
imp 7274 7277
all 7278
all 7279
all 7280
all 7281
+ 2052 1
= 7283 590
imp 7284 89
all 7285
imp 7286 89
imp 7287 1028
= 1030 1076
imp 7289 89
all 7290
imp 7291 89
= 1035 2640
= 169 6068
imp 7294 89
all 7295
imp 7296 89
imp 7297 297
all 7298
all 7299
* 5850 5
s 7301
= 1046 7302
imp 7303 89
all 7304
imp 7305 89
* 1 7302
+ 7307 446
= 17 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
imp 7315 89
imp 7300 7316
imp 7317 89
imp 7318 89
imp 258 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 1155
imp 7328 89
imp 7329 89
imp 7293 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7292 7344
imp 7345 89
imp 7288 7346
imp 7347 89
= 1177 1047
imp 6904 1253
imp 7349 7350
imp 7348 7351
all 7352
all 7353
all 7354
all 7355
all 7356
spec 1262 597 2959
spec 7357 590 7358
spec 7282 127 7359
spec 7179 638 7360
spec 7070 17 7361
spec 6961 5 7362
spec 6860 5355 7363
mp 6793 7364 2959
= 6828 1
subst 6514 6144 6153 6274 6272
= 6828 2264
refl 6770
law 7369
subst 7368 638 3002 3026 7370
subst 7366 6282 6153 6297 7371
subst 7366 6153 6144 7367 7372
subst 7366 6144 597 2959 7373
mp 6771 7365 7374
mp 1348 7375 2959
mp 1372 7376 2959
mp 5396 7377 6485
refl 6491
law 7379
subst 6769 6491 17 7378 7380
* 848 1
+ 6508 7382
= 7383 6510
= 1 6501
= 6144 597
imp 4158 2262
imp 2227 2300
imp 7388 89
imp 7389 89
imp 2900 7390
imp 7391 89
imp 7392 89
imp 4164 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
all 7399
imp 7400 89
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 4163 7407
imp 7408 89
imp 7387 7409
imp 7410 89
= 2609 1222
imp 7412 89
all 7413
imp 7414 89
imp 7415 1028
= 2371 798
imp 7417 89
all 7418
imp 7419 89
= 2376 1084
imp 2438 1152
imp 7422 89
imp 7423 89
imp 4259 7424
imp 7425 89
imp 7426 89
imp 7421 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 7420 7441
imp 7442 89
imp 7416 7443
imp 7444 89
= 6146 765
* 5506 127
= 7447 112
imp 6454 7448
imp 5450 7449
imp 6853 7450
imp 7446 7451
imp 7445 7452
= 5729 1187
imp 7454 89
all 7455
imp 7456 89
imp 7457 2184
= 2609 1036
imp 7459 89
all 7460
imp 7461 89
= 2614 1047
imp 2676 2233
imp 7464 89
imp 7465 89
imp 6904 7466
imp 7467 89
imp 7468 89
imp 7463 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
all 7481
imp 7482 89
imp 7462 7483
imp 7484 89
imp 7458 7485
imp 7486 89
+ 1222 597
= 7488 798
= 1373 127
imp 6398 7490
imp 3441 7491
imp 6954 7492
imp 7489 7493
imp 7487 7494
all 7495
= 5842 1321
imp 7497 89
all 7498
imp 7499 89
imp 7500 2369
= 5729 1179
imp 7502 89
all 7503
imp 7504 89
= 5734 1076
imp 5796 2444
imp 7507 89
imp 7508 89
imp 7007 7509
imp 7510 89
imp 7511 89
imp 7506 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7505 7526
imp 7527 89
imp 7501 7528
imp 7529 89
+ 1187 765
= 7531 1036
imp 6342 1985
imp 2087 7533
imp 1075 7534
imp 7532 7535
imp 7530 7536
all 7537
all 7538
= 5955 1466
imp 7540 89
all 7541
imp 7542 89
imp 7543 6966
= 5842 1084
imp 7545 89
all 7546
imp 7547 89
= 5847 1038
imp 5909 7037
imp 7550 89
imp 7551 89
imp 7117 7552
imp 7553 89
imp 7554 89
imp 7549 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
all 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
imp 7548 7569
imp 7570 89
imp 7544 7571
imp 7572 89
imp 1146 2296
imp 2227 7574
imp 2900 7575
imp 4164 7576
imp 7573 7577
all 7578
all 7579
all 7580
= 7180 1085
imp 7582 89
all 7583
imp 7584 89
imp 7585 1028
= 5955 1047
imp 7587 89
all 7588
imp 7589 89
= 5960 2402
imp 7226 6025
imp 7592 89
imp 7593 89
imp 7591 7594
imp 7595 89
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
all 7600
imp 7601 89
imp 7602 89
all 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7590 7608
imp 7609 89
imp 7586 7610
imp 7611 89
imp 2438 1252
imp 4259 7613
imp 7421 7614
imp 7612 7615
all 7616
all 7617
all 7618
all 7619
spec 7357 848 7358
spec 7620 112 7621
spec 7581 446 7622
spec 7539 17 7623
spec 7496 1120 7624
spec 7453 1 7625
mp 7411 7626 2959
mp 7386 7627 2959
mp 1348 7628 2959
mp 5423 7629 6429
mp 5260 7630 2959
refl 6494
law 7632
subst 7385 6494 17 7631 7633
subst 7384 17 6494 7634 6760
subst 6768 17 6491 7381 7635
subst 6504 6507 5358 6765 7636
* 5 112
* 1 7638
* 112 446
* 5 7640
* 1 7641
* 446 590
* 112 7643
* 5 7644
* 1 7645
* 5 6561
* 1 7647
* 5 127
* 1 7649
* 127 446
* 5 7651
* 1 7652
* 127 7643
* 5 7654
* 1 7655
* 127 590
* 5 7657
* 1 7658
+ 7656 7659
+ 7653 7660
+ 7650 7661
+ 7648 7662
+ 7646 7663
+ 7642 7664
+ 7639 7665
= 1 6503
+ 7646 7648
+ 7642 7668
+ 7639 7669
+ 7662 7670
* 5 6520
* 17 7643
* 5 7673
* 590 597
* 446 7675
* 17 7676
* 5 7677
* 446 597
* 17 7679
* 5 7680
+ 7678 7681
+ 7674 7682
+ 7672 7683
* 17 127
* 5 7685
* 17 7657
* 5 7687
* 127 7675
* 17 7689
* 5 7690
* 127 597
* 17 7692
* 5 7693
+ 7691 7694
+ 7688 7695
+ 7686 7696
+ 7684 7697
= 7698 1
+ 7648 7661
+ 7646 7700
+ 7642 7701
+ 7639 7702
+ 7650 7703
+ 7694 7683
+ 7691 7705
+ 7688 7706
+ 7686 7707
+ 7672 7708
= 7709 1
+ 7650 7702
+ 7639 7711
+ 7672 7707
+ 7686 7713
+ 7686 1
= 7714 7715
= 7713 1
+ 7650 7701
+ 7642 7718
+ 7672 7706
+ 7688 7720
+ 7688 1
= 7721 7722
= 7720 1
+ 7650 7700
+ 7646 7725
+ 7672 7705
+ 7691 7727
+ 7691 1
= 7728 7729
+ 7694 1
+ 7672 7731
+ 7672 1
+ 7694 7733
= 7732 7734
* 17 6561
+ 7736 8
+ 7736 1
+ 5 7738
= 7737 7739
all 7740
spec 34 7650 2959
spec 7741 7648 7742
spec 7735 7661 7743
refl 7726
law 7745
subst 7730 7725 7663 7744 7746
+ 7672 7729
+ 7691 7733
= 7748 7749
spec 7741 7646 7742
spec 7750 7700 7751
subst 7724 7726 7664 7747 7752
refl 7719
law 7754
subst 7723 7718 7664 7753 7755
+ 7672 7722
+ 7688 7733
= 7757 7758
spec 7741 7642 7742
spec 7759 7701 7760
subst 7717 7719 7665 7756 7761
refl 7712
law 7763
subst 7716 7711 7665 7762 7764
+ 7672 7715
+ 7686 7733
= 7766 7767
spec 7741 7639 7742
spec 7768 7702 7769
subst 7710 7712 7666 7765 7770
+ 7661 7670
+ 7650 7772
+ 7683 7697
+ 7672 7774
= 7775 7733
= 7774 1
+ 7648 7660
+ 7646 7778
+ 7642 7779
+ 7639 7780
+ 7653 7781
+ 7694 7682
+ 7691 7783
+ 7688 7784
+ 7686 7785
+ 7674 7786
= 7787 1
+ 7653 7780
+ 7639 7789
+ 7674 7785
+ 7686 7791
= 7792 7715
= 7791 1
+ 7653 7779
+ 7642 7795
+ 7674 7784
+ 7688 7797
= 7798 7722
= 7797 1
+ 7653 7778
+ 7646 7801
+ 7674 7783
+ 7691 7803
= 7804 7729
+ 7674 7731
+ 7674 1
+ 7694 7807
= 7806 7808
* 112 7675
* 17 7810
+ 7811 8
+ 7811 1
+ 5 7813
= 7812 7814
all 7815
spec 34 7653 2959
spec 7816 7648 7817
spec 7809 7660 7818
refl 7802
law 7820
subst 7805 7801 7700 7819 7821
+ 7674 7729
+ 7691 7807
= 7823 7824
spec 7816 7646 7817
spec 7825 7778 7826
subst 7800 7802 7701 7822 7827
refl 7796
law 7829
subst 7799 7795 7701 7828 7830
+ 7674 7722
+ 7688 7807
= 7832 7833
spec 7816 7642 7817
spec 7834 7779 7835
subst 7794 7796 7702 7831 7836
refl 7790
law 7838
subst 7793 7789 7702 7837 7839
+ 7674 7715
+ 7686 7807
= 7841 7842
spec 7816 7639 7817
spec 7843 7780 7844
subst 7788 7790 7703 7840 7845
+ 7660 7670
+ 7653 7847
+ 7682 7697
+ 7674 7849
= 7850 7807
= 7849 1
+ 7648 7659
+ 7646 7853
+ 7642 7854
+ 7639 7855
+ 7656 7856
+ 7694 7681
+ 7691 7858
+ 7688 7859
+ 7686 7860
+ 7678 7861
= 7862 1
+ 7656 7855
+ 7639 7864
+ 7678 7860
+ 7686 7866
= 7867 7715
= 7866 1
+ 7656 7854
+ 7642 7870
+ 7678 7859
+ 7688 7872
= 7873 7722
= 7872 1
+ 7656 7853
+ 7646 7876
+ 7678 7858
+ 7691 7878
= 7879 7729
+ 7678 7731
+ 7678 1
+ 7694 7882
= 7881 7883
* 597 765
* 590 7885
* 112 7886
* 17 7887
+ 7888 8
+ 7888 1
+ 5 7890
= 7889 7891
all 7892
spec 34 7656 2959
spec 7893 7648 7894
spec 7884 7659 7895
refl 7877
law 7897
subst 7880 7876 7778 7896 7898
+ 7678 7729
+ 7691 7882
= 7900 7901
spec 7893 7646 7894
spec 7902 7853 7903
subst 7875 7877 7779 7899 7904
refl 7871
law 7906
subst 7874 7870 7779 7905 7907
+ 7678 7722
+ 7688 7882
= 7909 7910
spec 7893 7642 7894
spec 7911 7854 7912
subst 7869 7871 7780 7908 7913
refl 7865
law 7915
subst 7868 7864 7780 7914 7916
+ 7678 7715
+ 7686 7882
= 7918 7919
spec 7893 7639 7894
spec 7920 7855 7921
subst 7863 7865 7781 7917 7922
+ 7659 7670
+ 7656 7924
+ 7681 7697
+ 7678 7926
= 7927 7882
= 7926 1
+ 7659 7669
+ 7639 7930
+ 7681 7696
+ 7686 7932
= 7933 7715
= 7932 1
+ 7659 7668
+ 7642 7936
+ 7681 7695
+ 7688 7938
= 7939 7722
= 7938 1
+ 7659 7648
+ 7646 7942
+ 7681 7694
+ 7691 7944
= 7945 7729
+ 7681 1
+ 1 7681
= 7947 7948
spec 15 7659 2959
spec 7949 7648 7950
refl 7943
law 7952
subst 7946 7942 7853 7951 7953
+ 7681 7729
+ 7691 7947
= 7955 7956
* 590 765
* 112 7958
* 17 7959
+ 7960 8
+ 7960 1
+ 5 7962
= 7961 7963
all 7964
spec 34 7659 2959
spec 7965 7646 7966
spec 7957 7648 7967
subst 7941 7943 7854 7954 7968
refl 7937
law 7970
subst 7940 7936 7854 7969 7971
+ 7681 7722
+ 7688 7947
= 7973 7974
spec 7965 7642 7966
spec 7975 7668 7976
subst 7935 7937 7855 7972 7977
refl 7931
law 7979
subst 7934 7930 7855 7978 7980
+ 7681 7715
+ 7686 7947
= 7982 7983
spec 7965 7639 7966
spec 7984 7669 7985
subst 7929 7931 7856 7981 7986
refl 7925
law 7988
subst 7928 7924 7856 7987 7989
+ 7682 1
+ 7678 7947
= 7991 7992
+ 7888 5
+ 7994 1
= 7995 7889
all 7996
spec 23 7656 2959
spec 7997 7659 7998
spec 7993 7670 7999
subst 7852 7925 7857 7990 8000
subst 7852 7857 7781 7923 8001
refl 7848
law 8003
subst 7851 7847 7781 8002 8004
+ 7683 1
+ 7674 7991
= 8006 8007
+ 7811 5
+ 8009 1
= 8010 7812
all 8011
spec 23 7653 2959
spec 8012 7660 8013
spec 8008 7670 8014
subst 7777 7848 7782 8005 8015
subst 7777 7782 7703 7846 8016
refl 7773
law 8018
subst 7776 7772 7703 8017 8019
+ 7684 1
+ 7672 8006
= 8021 8022
+ 7736 5
+ 8024 1
= 8025 7737
all 8026
spec 23 7650 2959
spec 8027 7661 8028
spec 8023 7670 8029
subst 7699 7773 7704 8020 8030
subst 7699 7704 7666 7771 8031
+ 7662 6495
+ 7684 6502
= 8034 8021
= 6502 1
+ 7639 7648
* 3002 8037
+ 7686 7694
* 6168 8039
= 8040 1
+ 7642 7646
+ 8037 8042
+ 7688 7691
+ 8039 8044
= 8045 1
+ 7648 8042
+ 7639 8047
+ 7694 8044
+ 7686 8049
= 8050 7715
= 8049 1
+ 7648 7646
+ 7642 8053
+ 7694 7691
+ 7688 8055
= 8056 7722
+ 1 7694
= 7731 8058
spec 15 7648 2959
spec 8059 7646 8060
refl 8054
law 8062
subst 8057 8053 7668 8061 8063
+ 7694 7722
+ 7688 7731
= 8065 8066
* 446 765
* 112 8068
* 17 8069
+ 8070 8
+ 8070 1
+ 5 8072
= 8071 8073
all 8074
spec 34 7648 2959
spec 8075 7642 8076
spec 8067 7646 8077
subst 8052 8054 7669 8064 8078
refl 8048
law 8080
subst 8051 8047 7669 8079 8081
+ 8039 1
+ 7686 7731
= 8083 8084
* 17 7640
+ 8086 5
+ 8087 1
+ 8086 8
= 8088 8089
all 8090
spec 23 7639 2959
spec 8091 7648 8092
spec 8085 8042 8093
subst 8046 8048 7670 8082 8094
* 51 8037
* 446 8037
+ 8096 8097
* 51 8039
* 590 8039
+ 8099 8100
= 8101 1
+ 8037 8097
+ 8039 8100
= 8104 8083
= 8100 1
* 446 7639
* 446 7648
+ 8107 8108
* 590 7686
* 590 7694
+ 8110 8111
= 8112 1
+ 7642 8108
+ 7688 8111
= 8115 7722
= 8111 1
* 446 7647
* 1 8118
* 590 7693
* 5 8120
= 8121 59
= 8120 1
* 446 6561
* 5 8124
* 590 7692
* 17 8126
= 8127 70
= 8126 1
* 7640 590
* 7657 1
* 127 6575
= 8131 8132
* 446 5
* 8134 1
* 446 59
= 8135 8136
all 8137
spec 86 112 2959
spec 8138 446 8139
spec 8133 590 8140
* 446 112
* 8142 590
* 590 127
* 8144 597
= 8145 6566
spec 6577 112 6578
refl 8143
law 8148
subst 8146 8142 7640 8147 8149
= 1 8145
* 8144 1
* 127 1
* 590 8153
= 8152 8154
* 597 5
* 8156 1
* 597 59
= 8157 8158
all 8159
spec 86 446 2959
spec 8160 112 8161
spec 8155 590 8162
subst 8151 8143 8124 8163 8149
subst 8129 8143 8130 8150 8164
subst 8129 8130 7644 8141 8165
refl 8125
law 8167
subst 8128 8124 7644 8166 8168
* 5 446
* 8170 6561
* 6521 1
* 17 6575
= 8172 8173
* 148 1
* 112 59
= 8175 8176
all 8177
spec 86 5 2959
spec 8178 446 8179
spec 8174 6561 8180
* 8134 6561
* 6554 7692
* 1 7692
= 8183 8184
spec 6577 5 6578
refl 8182
law 8187
subst 8185 8134 8170 8186 8188
= 1 8183
* 6554 1
* 590 70
= 8191 8192
spec 8160 5 8161
spec 8193 6561 8194
subst 8190 8182 8118 8195 8188
subst 8123 8182 8171 8189 8196
subst 8123 8171 8125 8181 8197
subst 8123 8125 7645 8169 8198
refl 8119
law 8200
subst 8122 8118 7645 8199 8201
* 1 446
* 8203 7647
* 5 590
* 8205 1
* 5 6575
= 8206 8207
spec 86 1 2959
spec 85 446 8209
spec 8208 7647 8210
* 446 1
* 8212 7647
* 590 5
* 8214 7693
* 1 7693
= 8215 8216
spec 6577 1 6578
refl 8213
law 8219
subst 8217 8212 8203 8218 8220
= 1 8215
* 8214 1
* 590 59
= 8223 8224
spec 8160 1 8161
spec 8225 7647 8226
subst 8222 8213 8108 8227 8220
subst 8117 8213 8204 8221 8228
subst 8117 8204 8119 8211 8229
subst 8117 8119 7646 8202 8230
refl 8114
law 8232
subst 8116 8108 7646 8231 8233
+ 1 8111
= 8112 8235
= 8110 1
* 446 7638
* 1 8238
* 590 7685
* 5 8240
= 8241 59
= 8240 1
* 5 8142
* 17 8144
= 8245 70
refl 8244
law 8247
subst 8246 8142 7640 8147 8248
* 8170 112
spec 8174 112 8180
* 8134 112
* 6554 127
* 1 127
= 8253 8254
refl 8252
law 8256
subst 8255 8134 8170 8186 8257
= 1 8253
spec 8193 112 8194
subst 8259 8252 8238 8260 8257
subst 8243 8252 8250 8258 8261
subst 8243 8250 8244 8251 8262
subst 8243 8244 7641 8249 8263
refl 8239
law 8265
subst 8242 8238 7641 8264 8266
* 8203 7638
spec 8208 7638 8210
* 8212 7638
* 8214 7685
* 1 7685
= 8271 8272
refl 8270
law 8274
subst 8273 8212 8203 8218 8275
= 1 8271
spec 8225 7638 8226
subst 8277 8270 8107 8278 8275
subst 8237 8270 8268 8276 8279
subst 8237 8268 8239 8269 8280
subst 8237 8239 7642 8267 8281
refl 8109
law 8283
subst 8236 8107 7642 8282 8284
subst 8113 8114 8042 8234 8285
* 590 7715
+ 8110 6575
= 8287 8288
* 597 8
+ 8156 6565
= 8290 8291
all 8292
spec 74 446 2959
spec 8293 7639 8294
spec 8289 7648 8295
subst 8106 8109 8042 8286 8296
refl 8103
law 8298
subst 8105 8097 8042 8297 8299
+ 1 8100
= 8101 8301
= 8099 1
* 51 7639
* 51 7648
+ 8304 8305
* 51 7686
* 51 7694
+ 8307 8308
= 8309 1
+ 7639 8305
+ 7686 8308
= 8312 7715
spec 56 7648 2959
refl 8311
law 8315
subst 8313 8305 7648 8314 8316
+ 1 8308
= 8309 8318
spec 56 7639 2959
refl 8306
law 8321
subst 8319 8304 7639 8320 8322
subst 8310 8311 8037 8317 8323
* 51 7715
+ 8307 55
= 8325 8326
* 51 8
+ 244 55
= 8328 8329
all 8330
spec 74 51 2959
spec 8331 7639 8332
spec 8327 7648 8333
subst 8303 8306 8037 8324 8334
refl 8098
law 8336
subst 8302 8096 8037 8335 8337
subst 8102 8103 8043 8300 8338
spec 6716 8037 6717
subst 8041 8098 8043 8339 8340
subst 8041 8043 7670 8095 8341
* 3002 6494
* 6168 6501
= 8344 6714
= 6501 1
* 1 8205
+ 64 8347
* 8348 112
* 5 17
* 17 597
* 5 8351
+ 8350 8352
* 8353 127
= 8354 1
* 64 112
* 8347 112
+ 8356 8357
* 8350 127
* 8352 127
+ 8359 8360
= 8361 1
+ 7639 8357
+ 7686 8360
= 8364 7715
= 8360 1
* 8205 112
* 1 8367
* 8351 127
* 5 8369
= 8370 59
= 8369 1
* 5 6556
* 597 127
* 17 8374
= 8375 70
spec 6567 112 6568
refl 8373
law 8378
subst 8376 6556 6561 8377 8379
* 8351 1
* 17 6565
= 8381 8382
spec 8178 590 8179
spec 8383 112 8384
subst 8372 8373 7647 8380 8385
refl 8368
law 8387
subst 8371 8367 7647 8386 8388
* 8352 1
* 5 8381
= 8390 8391
spec 85 8205 8209
spec 8392 112 8393
subst 8366 8368 7648 8389 8394
refl 8363
law 8396
subst 8365 8357 7648 8395 8397
+ 1 8360
= 8361 8399
* 8350 1
* 5 70
= 8401 8402
spec 85 5 8209
spec 8403 112 8404
refl 8358
law 8406
subst 8400 8356 7639 8405 8407
subst 8362 8363 8037 8398 8408
* 8353 1
+ 8401 8390
= 8410 8411
* 17 112
+ 8413 5
* 8414 1
* 8413 1
+ 8416 59
= 8415 8417
all 8418
spec 80 64 2959
spec 8419 8347 8420
spec 8412 112 8421
subst 8355 8358 8037 8409 8422
= 6501 8254
= 6500 1
+ 5 8205
* 8426 1
+ 17 8351
* 8428 5
= 8429 1
+ 59 8206
* 8351 5
+ 69 8432
= 8433 1
+ 64 8206
+ 8350 8432
+ 8350 1
= 8436 8437
= 8432 1
* 5 6576
* 5 597
* 17 8441
= 8442 1
* 64 590
spec 8403 590 8404
* 69 597
= 8446 6566
* 1 17
= 70 8448
spec 66 5 2959
spec 8449 1 8450
refl 1984
law 8452
subst 8447 59 64 8451 8453
= 1 8446
spec 8178 1 8179
spec 84 590 8456
subst 8455 1984 8440 8457 8453
subst 8443 1984 8444 8454 8458
subst 8443 8444 8347 8445 8459
* 17 8156
= 8461 70
spec 6567 1 6568
refl 8207
law 8464
subst 8462 6575 6576 8463 8465
spec 8383 1 8384
subst 8439 8207 8440 8466 8467
subst 8439 8440 8347 8460 8468
refl 8435
law 8470
subst 8438 8206 8347 8469 8471
+ 1 8432
= 8433 8473
refl 8431
law 8475
subst 8474 59 64 8451 8476
subst 8434 8435 8348 8472 8477
* 8428 1
+ 70 8381
= 8479 8480
* 135 1
+ 335 59
= 8482 8483
all 8484
spec 80 5 2959
spec 8485 8205 8486
spec 8481 1 8487
subst 8430 8431 8348 8478 8488
= 6500 64
= 5358 1
* 6168 5
* 6236 17
= 8493 1
+ 244 8214
* 597 17
+ 6533 8496
= 8497 1
+ 5 8214
+ 17 8496
= 8500 25
spec 6567 5 6568
refl 8499
law 8503
subst 8501 8214 8205 8502 8504
+ 1 8496
= 8497 8506
spec 56 5 2959
refl 8495
law 8509
subst 8507 244 5 8508 8510
subst 8498 8499 8426 8505 8511
spec 6750 5 6751
subst 8494 8495 8426 8512 8513
= 5358 8448
refl 1120
law 8516
subst 8515 848 6168 6270 8517
subst 8491 8492 8426 8514 8518
refl 6493
law 8520
subst 8490 1120 8426 8519 8521
subst 8425 8427 8348 8489 8522
subst 8424 6493 8348 8523 7633
subst 8346 8349 8037 8423 8524
refl 8343
law 8526
subst 8345 6494 8037 8525 8527
* 1 6501
= 6502 8529
refl 6495
law 8531
subst 8530 638 3002 3026 8532
subst 8036 8343 8038 8528 8533
subst 8036 8038 7670 8342 8534
refl 8033
law 8536
subst 8035 6495 7670 8535 8537
+ 1 6502
= 6503 8539
= 6499 1
+ 7650 7653
* 6168 8542
+ 7672 7674
* 6236 8544
= 8545 1
+ 8542 7660
+ 8544 1
+ 7672 7807
= 8548 8549
spec 8027 7653 8028
spec 8550 7660 8551
* 51 8542
* 590 8542
+ 8553 8554
* 51 8544
* 597 8544
+ 8556 8557
= 8558 1
+ 8542 8554
+ 8544 8557
= 8561 8548
= 8557 1
+ 7659 7656
spec 7949 7656 7950
* 590 7650
* 590 7653
+ 8566 8567
* 597 7672
* 597 7674
+ 8569 8570
= 8571 1
+ 7659 8567
+ 7681 8570
= 8574 7947
= 8570 1
* 590 7652
* 1 8577
* 597 7673
* 5 8579
= 8580 59
= 8579 1
* 590 7651
* 5 8583
* 597 7643
* 17 8585
= 8586 70
= 8585 1
* 590 446
* 127 8589
* 597 590
* 446 8591
= 8592 8212
spec 6567 446 6568
refl 8590
law 8595
subst 8593 8589 7643 8594 8596
* 7657 446
* 7679 1
* 446 6565
= 8599 8600
all 8225
spec 86 127 2959
spec 8602 590 8603
spec 8601 446 8604
* 8144 446
* 597 446
* 8607 590
= 8608 6576
spec 6567 127 6568
refl 8606
law 8611
subst 8609 8144 7657 8610 8612
= 1 8608
* 8607 1
* 597 8212
= 8615 8616
* 765 5
* 8618 1
* 765 59
= 8619 8620
all 8621
spec 86 590 2959
spec 8622 127 8623
spec 8617 446 8624
subst 8614 8606 8583 8625 8612
subst 8588 8606 8598 8613 8626
subst 8588 8598 8590 8605 8627
subst 8588 8590 7654 8597 8628
refl 8584
law 8630
subst 8587 8583 7654 8629 8631
* 8205 7651
spec 8383 7651 8384
* 8214 7651
* 8496 7643
* 1 7643
= 8636 8637
refl 8635
law 8639
subst 8638 8214 8205 8502 8640
= 1 8636
* 8496 1
* 597 70
= 8643 8644
spec 8622 5 8623
spec 8645 7651 8646
subst 8642 8635 8577 8647 8640
subst 8582 8635 8633 8641 8648
subst 8582 8633 8584 8634 8649
subst 8582 8584 7655 8632 8650
refl 8578
law 8652
subst 8581 8577 7655 8651 8653
* 6576 7652
* 8441 1
* 5 6565
= 8656 8657
spec 85 590 8209
spec 8658 7652 8659
* 6575 7652
* 8156 7673
* 1 7673
= 8662 8663
refl 8661
law 8665
subst 8664 6575 6576 8463 8666
= 1 8662
spec 8622 1 8623
spec 8159 7652 8669
subst 8668 8661 8567 8670 8666
subst 8576 8661 8655 8667 8671
subst 8576 8655 8578 8660 8672
subst 8576 8578 7656 8654 8673
refl 8573
law 8675
subst 8575 8567 7656 8674 8676
+ 1 8570
= 8571 8678
= 8569 1
* 590 7649
* 1 8681
* 597 6520
* 5 8683
= 8684 59
= 8683 1
* 5 8144
* 17 8607
= 8688 70
refl 8687
law 8690
subst 8689 8144 7657 8610 8691
* 8205 127
spec 8383 127 8384
* 8214 127
* 8496 446
= 8696 8203
refl 8695
law 8698
subst 8697 8214 8205 8502 8699
= 1 8696
spec 8645 127 8646
subst 8701 8695 8681 8702 8699
subst 8686 8695 8693 8700 8703
subst 8686 8693 8687 8694 8704
subst 8686 8687 7658 8692 8705
refl 8682
law 8707
subst 8685 8681 7658 8706 8708
* 6576 7649
spec 8658 7649 8659
* 6575 7649
* 8156 6520
* 1 6520
= 8713 8714
refl 8712
law 8716
subst 8715 6575 6576 8463 8717
= 1 8713
spec 8159 7649 8669
subst 8719 8712 8566 8720 8717
subst 8680 8712 8710 8718 8721
subst 8680 8710 8682 8711 8722
subst 8680 8682 7659 8709 8723
refl 8568
law 8725
subst 8679 8566 7659 8724 8726
subst 8572 8573 8564 8677 8727
* 597 7733
+ 8569 6565
= 8729 8730
* 765 8
* 765 1
+ 8618 8733
= 8732 8734
all 8735
spec 74 590 2959
spec 8736 7650 8737
spec 8731 7653 8738
subst 8563 8568 8564 8728 8739
subst 8563 8564 7660 8565 8740
refl 8560
law 8742
subst 8562 8554 7660 8741 8743
+ 1 8557
= 8558 8745
= 8556 1
* 51 7650
* 51 7653
+ 8748 8749
* 51 7672
* 51 7674
+ 8751 8752
= 8753 1
+ 7650 8749
+ 7672 8752
= 8756 7733
spec 56 7653 2959
refl 8755
law 8759
subst 8757 8749 7653 8758 8760
+ 1 8752
= 8753 8762
spec 56 7650 2959
refl 8750
law 8765
subst 8763 8748 7650 8764 8766
subst 8754 8755 8542 8761 8767
* 51 7733
+ 8751 55
= 8769 8770
spec 8331 7650 8332
spec 8771 7653 8772
subst 8747 8750 8542 8768 8773
refl 8555
law 8775
subst 8746 8553 8542 8774 8776
subst 8559 8560 8547 8744 8777
spec 6750 8542 6751
subst 8546 8555 8547 8778 8779
subst 8546 8547 7662 8552 8780
* 6168 6491
* 6236 6498
= 8783 6748
= 6498 1
* 1 8170
+ 64 8786
* 8787 127
* 5 6521
+ 8350 8789
* 8790 446
= 8791 1
* 64 127
* 8786 127
+ 8793 8794
* 8350 446
* 8789 446
+ 8796 8797
= 8798 1
+ 7650 8794
+ 7672 8797
= 8801 7733
= 8797 1
* 8170 127
* 1 8804
* 6521 446
* 5 8806
= 8807 59
= 8806 1
* 446 127
* 5 8810
* 17 8589
= 8812 70
spec 6577 127 6578
refl 8811
law 8815
subst 8813 8810 7651 8814 8816
spec 8174 127 8180
subst 8809 8811 7652 8817 8818
refl 8805
law 8820
subst 8808 8804 7652 8819 8821
* 8789 1
* 5 8172
= 8823 8824
spec 85 8170 8209
spec 8825 127 8826
subst 8803 8805 7653 8822 8827
refl 8800
law 8829
subst 8802 8794 7653 8828 8830
+ 1 8797
= 8798 8832
spec 8403 127 8404
refl 8795
law 8835
subst 8833 8793 7650 8834 8836
subst 8799 8800 8542 8831 8837
* 8790 1
+ 8401 8823
= 8839 8840
spec 8419 8786 8420
spec 8841 127 8842
subst 8792 8795 8542 8838 8843
= 6498 8203
= 6497 1
+ 1 8203
* 5 8847
* 17 8426
= 8849 1
* 5 8203
+ 59 8851
* 17 8205
+ 69 8853
= 8854 1
+ 64 8851
+ 8350 8853
= 8857 8437
= 8853 1
* 64 446
spec 8403 446 8404
* 69 590
= 8862 6576
refl 1373
law 8864
subst 8863 59 64 8451 8865
= 1 8862
spec 84 446 8456
subst 8867 1373 8851 8868 8865
subst 8859 1373 8860 8866 8869
subst 8859 8860 8786 8861 8870
refl 8856
law 8872
subst 8858 8851 8786 8871 8873
+ 1 8853
= 8854 8875
refl 8852
law 8877
subst 8876 59 64 8451 8878
subst 8855 8856 8787 8874 8879
* 112 8
+ 148 335
= 8881 8882
all 8883
spec 74 5 2959
spec 8884 1 8885
spec 72 8203 8886
subst 8850 8852 8787 8880 8887
= 6497 70
= 1120 1
* 3002 1
= 8492 1
+ 55 8212
= 8495 1
+ 1 8212
= 8499 8
refl 8895
law 8897
subst 8896 8212 8203 8218 8898
+ 1 8214
= 8495 8900
spec 56 1 2959
refl 8893
law 8903
subst 8901 55 1 8902 8904
subst 8894 8895 8847 8899 8905
spec 6716 1 6717
subst 8892 8893 8847 8906 8907
= 1120 64
refl 5355
law 8910
subst 8909 638 3002 3026 8911
subst 8890 8891 8847 8908 8912
refl 6490
law 8914
subst 8889 5355 8847 8913 8915
subst 8846 8848 8787 8888 8916
subst 8845 6490 8787 8917 7380
subst 8785 8788 8542 8844 8918
refl 8782
law 8920
subst 8784 6491 8542 8919 8921
* 1 6498
= 6499 8923
refl 6492
law 8925
subst 8924 848 6168 6270 8926
subst 8541 8782 8543 8922 8927
subst 8541 8543 7662 8781 8928
refl 6496
law 8930
subst 8540 6492 7662 8929 8931
subst 6504 8033 7671 8538 8932
subst 6504 7671 7666 8032 8933
subst 7667 6496 7666 8934 8931
* 5 7643
* 1 8936
+ 8937 8347
+ 8786 8938
+ 64 8939
+ 112 127
* 8940 8941
* 17 7675
* 5 8943
+ 8944 8352
+ 8789 8945
+ 8350 8946
+ 127 446
* 8947 8948
= 8949 1
+ 7639 7650
+ 8951 7702
+ 7686 7672
+ 8953 7707
= 8954 1
+ 8953 1
= 8956 7767
spec 8091 7650 8092
spec 8957 7702 8958
subst 8955 7712 7666 7765 8959
* 64 8941
* 8939 8941
+ 8961 8962
* 8350 8948
* 8946 8948
+ 8964 8965
= 8966 1
+ 8951 8962
+ 8953 8965
= 8969 8956
= 8965 1
+ 7642 7653
+ 8972 7779
+ 7688 7674
+ 8974 7784
= 8975 1
+ 8974 1
= 8977 7833
* 112 7679
* 17 8979
+ 8980 5
+ 8981 1
+ 8980 8
= 8982 8983
all 8984
spec 23 7642 2959
spec 8985 7653 8986
spec 8978 7779 8987
subst 8976 7796 7702 7831 8988
* 8786 8941
* 8938 8941
+ 8990 8991
* 8789 8948
* 8945 8948
+ 8993 8994
= 8995 1
+ 8972 8991
+ 8974 8994
= 8998 8977
= 8994 1
+ 7646 7656
+ 9001 7853
+ 7691 7678
+ 9003 7858
= 9004 1
+ 9003 1
= 9006 7901
* 446 7885
* 112 9008
* 17 9009
+ 9010 5
+ 9011 1
+ 9010 8
= 9012 9013
all 9014
spec 23 7646 2959
spec 9015 7656 9016
spec 9007 7853 9017
subst 9005 7877 7779 7899 9018
* 8937 8941
* 8347 8941
+ 9020 9021
* 8944 8948
* 8352 8948
+ 9023 9024
= 9025 1
+ 9001 9021
+ 9003 9024
= 9028 9006
= 9024 1
* 8347 127
+ 8357 9031
* 8352 446
+ 8360 9033
= 9034 1
+ 7648 9031
+ 7694 9033
= 9037 7731
= 9033 1
* 1 8693
* 8351 446
* 5 9041
= 9042 59
= 9041 1
subst 9044 8687 7658 8692 8694
refl 9040
law 9046
subst 9043 8693 7658 9045 9047
spec 8392 127 8393
subst 9039 9040 7659 9048 9049
refl 9036
law 9051
subst 9038 9031 7659 9050 9052
+ 1 9033
= 9034 9054
refl 9032
law 9056
subst 9055 8357 7648 8395 9057
subst 9035 9036 7853 9053 9058
* 8352 128
+ 8360 8390
= 9060 9061
* 112 765
* 17 9063
* 9064 8
* 9064 5
* 9064 1
+ 9066 9067
= 9065 9068
all 9069
spec 74 8347 2959
spec 9070 112 9071
spec 9062 127 9072
subst 9030 9032 7853 9059 9073
refl 9027
law 9075
subst 9029 9021 7853 9074 9076
+ 1 9024
= 9025 9078
= 9023 1
* 8937 112
* 8937 127
+ 9081 9082
* 8944 127
* 8944 446
+ 9084 9085
= 9086 1
+ 7646 9082
+ 7691 9085
= 9089 7729
= 9085 1
* 8936 127
* 1 9092
* 8943 446
* 5 9094
= 9095 59
= 9094 1
* 7643 127
* 5 9098
* 7675 446
* 17 9100
= 9101 70
= 9100 1
* 446 7657
* 590 7679
= 9105 1
* 7651 590
* 7643 1
* 446 6575
= 9108 9109
spec 8602 446 8603
spec 9110 590 9111
* 8810 590
* 8589 597
= 9114 6566
refl 9113
law 9116
subst 9115 8810 7651 8814 9117
= 1 9114
* 8589 1
* 590 8212
= 9120 9121
spec 8160 127 8161
spec 9122 590 9123
subst 9119 9113 9104 9124 9117
subst 9106 9113 9107 9118 9125
subst 9106 9107 7654 9112 9126
* 446 8144
* 590 8607
= 9129 6575
refl 9128
law 9131
subst 9130 8144 7657 8610 9132
* 7675 1
* 590 6565
= 9134 9135
spec 8160 590 8161
spec 9136 127 9137
subst 9103 9128 9104 9133 9138
subst 9103 9104 7654 9127 9139
refl 9099
law 9141
subst 9102 9098 7654 9140 9142
* 8943 1
* 17 9134
= 9144 9145
spec 8178 7643 8179
spec 9146 127 9147
subst 9097 9099 7655 9143 9148
refl 9093
law 9150
subst 9096 9092 7655 9149 9151
* 8944 1
* 5 9144
= 9153 9154
spec 85 8936 8209
spec 9155 127 9156
subst 9091 9093 7656 9152 9157
refl 9088
law 9159
subst 9090 9082 7656 9158 9160
+ 1 9085
= 9086 9162
= 9084 1
* 8936 112
* 1 9165
* 8943 127
* 5 9167
= 9168 59
= 9167 1
* 7643 112
* 5 9171
* 7675 127
* 17 9173
= 9174 70
= 9173 1
* 446 6556
* 590 8374
= 9178 6575
refl 9177
law 9180
subst 9179 6556 6561 8377 9181
spec 9136 112 9137
subst 9176 9177 8124 9182 9183
subst 9176 8124 7644 8166 9184
refl 9172
law 9186
subst 9175 9171 7644 9185 9187
spec 9146 112 9147
subst 9170 9172 7645 9188 9189
refl 9166
law 9191
subst 9169 9165 7645 9190 9192
spec 9155 112 9156
subst 9164 9166 7646 9193 9194
refl 9083
law 9196
subst 9163 9081 7646 9195 9197
subst 9087 9088 9001 9161 9198
* 8944 128
+ 9084 9153
= 9200 9201
* 112 7885
* 17 9203
* 9204 8
* 9204 5
* 9204 1
+ 9206 9207
= 9205 9208
all 9209
spec 74 8937 2959
spec 9210 112 9211
spec 9202 127 9212
subst 9080 9083 9001 9199 9213
refl 9022
law 9215
subst 9079 9020 9001 9214 9216
subst 9026 9027 9002 9077 9217
* 8945 1
+ 9153 8390
= 9219 9220
+ 9204 5
* 9222 1
+ 9207 59
= 9223 9224
all 9225
spec 80 8937 2959
spec 9226 8347 9227
spec 9221 8941 9228
subst 9000 9022 9002 9218 9229
subst 9000 9002 7779 9019 9230
refl 8997
law 9232
subst 8999 8991 7779 9231 9233
+ 1 8994
= 8995 9235
= 8993 1
* 8786 112
+ 9238 8794
* 8789 127
+ 9240 8797
= 9241 1
+ 7642 8794
+ 7688 8797
= 9244 7722
refl 9243
law 9246
subst 9245 8794 7653 8828 9247
= 9241 8832
= 9240 1
* 1 8250
* 6521 127
* 5 9252
= 9253 59
= 9252 1
subst 9255 8244 7641 8249 8251
refl 9251
law 9257
subst 9254 8250 7641 9256 9258
spec 8825 112 8826
subst 9250 9251 7642 9259 9260
refl 9239
law 9262
subst 9249 9238 7642 9261 9263
subst 9242 9243 8972 9248 9264
* 8789 128
+ 9240 8823
= 9266 9267
* 17 6641
* 9269 8
* 9269 5
* 9269 1
+ 9271 9272
= 9270 9273
all 9274
spec 74 8786 2959
spec 9275 112 9276
spec 9268 127 9277
subst 9237 9239 8972 9265 9278
refl 8992
law 9280
subst 9236 8990 8972 9279 9281
subst 8996 8997 8973 9234 9282
* 8946 1
+ 8823 9219
= 9284 9285
+ 9269 5
* 9287 1
+ 9272 59
= 9288 9289
all 9290
spec 80 8786 2959
spec 9291 8938 9292
spec 9286 8941 9293
subst 8971 8992 8973 9283 9294
subst 8971 8973 7702 8989 9295
refl 8968
law 9297
subst 8970 8962 7702 9296 9298
+ 1 8965
= 8966 9300
= 8964 1
+ 8356 8793
+ 8359 8796
= 9304 1
+ 7639 8793
+ 7686 8796
= 9307 7715
refl 9306
law 9309
subst 9308 8793 7650 8834 9310
+ 1 8796
= 9304 9312
refl 9303
law 9314
subst 9313 8356 7639 8405 9315
subst 9305 9306 8951 9311 9316
* 8350 128
+ 8359 8401
= 9318 9319
* 8413 8
* 8413 5
+ 9322 8416
= 9321 9323
all 9324
spec 74 64 2959
spec 9325 112 9326
spec 9320 127 9327
subst 9302 9303 8951 9317 9328
refl 8963
law 9330
subst 9301 8961 8951 9329 9331
subst 8967 8968 8952 9299 9332
* 8947 1
+ 8401 9284
= 9334 9335
spec 8419 8939 8420
spec 9336 8941 9337
subst 8950 8963 8952 9333 9338
subst 8950 8952 7666 8960 9339
* 8940 1696
* 8947 1655
= 9342 9334
+ 1 446
= 3346 9344
spec 15 127 2959
spec 9345 112 9346
refl 9341
law 9348
subst 9343 1696 8941 9347 9349
* 1 1655
= 6488 9351
= 6487 1
* 8426 8847
* 8428 8426
= 9355 1
+ 8787 8938
+ 8790 1
+ 8789 1
+ 8350 9359
= 9358 9360
+ 8414 1
+ 8413 8
= 9362 9363
all 9364
spec 23 64 2959
spec 9365 8786 9366
spec 9361 8938 9367
* 8205 8847
+ 8848 9369
* 8351 8426
+ 8849 9371
= 9372 1
+ 8787 9369
+ 8790 9371
= 9375 9358
= 9371 1
+ 8347 8937
+ 8352 1
+ 1 8352
= 9379 9380
spec 15 8347 2959
spec 9381 8937 9382
* 8205 8203
+ 8206 9384
* 8351 8205
+ 8432 9386
= 9387 1
+ 8347 9384
+ 8352 9386
= 9390 9379
= 9386 1
* 5 8637
* 5 7675
* 17 9394
= 9395 1
* 64 7643
spec 8403 7643 8404
* 59 7643
* 69 7675
* 1 7675
= 9400 9401
refl 9399
law 9403
subst 9402 59 64 8451 9404
= 1 9400
spec 84 7643 8456
subst 9406 9399 9393 9407 9404
subst 9396 9399 9397 9405 9408
subst 9396 9397 8937 9398 9409
* 590 8203
* 5 9411
* 597 8205
* 17 9413
= 9414 70
= 9413 1
* 1 8589
* 5 8591
= 9418 59
refl 9417
law 9420
subst 9419 8589 7643 8594 9421
* 6576 446
spec 8658 446 8659
* 6575 446
* 8156 590
= 9426 6576
refl 9425
law 9428
subst 9427 6575 6576 8463 9429
= 1 9426
spec 8159 446 8669
subst 9431 9425 9411 9432 9429
subst 9416 9425 9423 9430 9433
subst 9416 9423 9417 9424 9434
subst 9416 9417 8637 9422 9435
refl 9412
law 9437
subst 9415 9411 8637 9436 9438
spec 8383 8203 8384
subst 9392 9412 9393 9439 9440
subst 9392 9393 8937 9410 9441
refl 9389
law 9443
subst 9391 9384 8937 9442 9444
+ 1 9386
= 9387 9446
refl 9385
law 9448
subst 9447 8206 8347 8469 9449
subst 9388 9389 9378 9445 9450
* 8351 8
+ 8432 8381
= 9452 9453
* 9063 8
* 9063 5
* 9063 1
+ 9456 9457
= 9455 9458
all 9459
spec 74 8205 2959
spec 9460 1 9461
spec 9454 8203 9462
subst 9377 9385 9378 9451 9463
subst 9377 9378 8938 9383 9464
refl 9374
law 9466
subst 9376 9369 8938 9465 9467
+ 1 9371
= 9372 9469
refl 9370
law 9471
subst 9470 8848 8787 8888 9472
subst 9373 9374 9357 9468 9473
spec 8481 8847 8487
subst 9356 9370 9357 9474 9475
subst 9356 9357 8940 9368 9476
* 8426 5355
* 8428 1120
= 9479 8479
refl 9478
law 9481
subst 9480 5355 8847 8913 9482
* 1 1120
= 6487 9484
refl 5356
law 9486
subst 9485 1120 8426 8519 9487
subst 9353 9478 9354 9483 9488
subst 9353 9354 8940 9477 9489
refl 5357
law 9491
subst 9352 5356 8940 9490 9492
subst 6489 9341 8942 9350 9493
subst 6489 8942 7666 9340 9494
subst 6489 7666 6496 8935 9495
subst 6489 6496 5358 7637 9496
mp 5359 6486 9497
mp 5354 2959 9498
intro 9499
gen 9500
mp 5262 5263 9501
intro 9502
dne 9503
mp 5321 2959 9504
intro 9505
gen 9506
mp 5262 5263 9507
intro 9508
dne 9509
mp 5288 2959 9510
intro 9511
gen 9512
mp 5262 5263 9513
intro 9514
dne 9515
intro 9516
intro 9517
intro 9518
gen 9519
gen 9520
gen 9521
gen 9522
gen 9523
mp 1693 5236 9524
intro 9525
spec 181 590 2959
= 2264 5
imp 9528 89
all 9529
imp 9530 89
= 2371 5
imp 9532 89
all 9533
imp 9534 89
imp 9531 9535
imp 4124 9536
= 2609 17
imp 9538 89
all 9539
imp 9540 89
= 2609 5
imp 9542 89
all 9543
imp 9544 89
imp 108 9545
imp 9541 9546
all 9547
spec 125 848 2959
spec 9548 446 9549
spec 9537 590 9550
mp 1027 9551 2959
spec 1032 112 2959
mp 1178 9553 2959
intro 9554
mp 1034 9552 9555
mp 5127 9527 9556
intro 9557
dne 9558
intro 9559
mp 1029 2959 9560
+ 765 590
= 9562 798
imp 6454 2297
imp 9564 89
imp 9565 89
imp 3649 9566
imp 9567 89
imp 9568 89
imp 2504 9569
imp 9570 89
imp 9571 89
imp 9563 9572
imp 9573 89
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
all 9581
imp 9582 89
spec 1170 112 2959
+ 597 446
= 9585 765
= 1023 1468
imp 9587 89
all 9588
imp 9589 89
+ 1473 597
= 17 9591
imp 9592 89
all 9593
imp 9594 89
imp 9595 89
imp 9590 9596
imp 9597 89
imp 9598 89
imp 1465 9599
imp 9600 89
imp 9601 89
imp 258 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9607 89
all 9608
imp 9609 89
imp 6955 89
imp 5260 9611
imp 9612 89
imp 9613 89
imp 1517 9614
imp 9615 89
imp 9616 89
imp 9610 9617
imp 9618 89
imp 9619 89
imp 9586 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
spec 9581 17 2959
= 3707 597
= 2045 1323
imp 9631 89
all 9632
imp 9633 89
+ 1328 590
= 17 9635
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
imp 9634 9640
imp 9641 89
imp 9642 89
imp 1320 9643
imp 9644 89
imp 9645 89
imp 258 9646
imp 9647 89
imp 9648 89
all 9649
imp 9650 89
imp 9651 89
all 9652
imp 9653 89
= 740 1706
imp 9655 89
all 9656
imp 9657 89
+ 1711 112
= 17 9659
imp 9660 89
all 9661
imp 9662 89
imp 9663 89
imp 9658 9664
imp 9665 89
imp 9666 89
imp 1704 9667
imp 9668 89
imp 9669 89
imp 258 9670
imp 9671 89
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 6855 89
imp 9678 9679
imp 9680 89
imp 9681 89
imp 1214 9682
imp 9683 89
imp 9684 89
imp 9654 9685
imp 9686 89
imp 9687 89
imp 9630 9688
imp 9689 89
imp 9690 89
all 9691
imp 9692 89
spec 9626 5 2959
spec 9691 1 2959
mp 1178 2959 2959
mp 1214 2959 2959
mp 1249 2959 2959
mp 1146 2959 2959
mp 1251 9699 2959
intro 9700
mp 1271 9698 9701
intro 9702
mp 1274 9697 9703
intro 9704
mp 1277 9696 9705
intro 9706
mp 1280 9695 9707
intro 9708
mp 9693 9694 9709
intro 9710
mp 9628 9629 9711
intro 9712
mp 9583 9584 9713
intro 9714
intro 9715
mp 1173 9561 9716
intro 9717
intro 9718
intro 9719
intro 9720
intro 9721
intro 9722
gen 9723
gen 9724
gen 9725
gen 9726
gen 9727
gen 9728
gen 9729
mp 1445 9526 9730
intro 9731
= 127 112
imp 1146 89
all 9734
spec 892 17 2959
= 446 127
= 69 193
imp 9738 89
all 9739
= 59 0
imp 9741 89
spec 198 59 2959
= 0 59
= 0 1
imp 9745 89
imp 326 9746
spec 189 0 2959
spec 9747 59 9748
= 313 148
imp 9750 89
all 9751
imp 9752 89
imp 326 9753
imp 571 9754
spec 333 5 2959
spec 9755 1 9756
imp 6398 326
spec 991 590 2959
spec 9758 5 9759
mp 1372 9760 2959
mp 322 9757 9761
imp 9678 326
spec 991 112 2959
spec 9763 1 9764
mp 1146 9765 2959
mp 326 9762 9766
mp 330 9749 9767
= 1 69
refl 59
law 9770
subst 9769 59 0 2959 9771
mp 9744 9768 9772
intro 9773
mp 9742 9743 9774
= 590 446
* 590 193
* 446 193
= 9777 9778
* 597 193
= 9780 9777
= 597 590
imp 9781 9782
* 765 193
= 9784 221
= 765 5
imp 9785 9786
all 9787
spec 229 590 2959
spec 9788 446 9789
spec 9783 1 9790
= 6565 6575
* 597 430
= 9793 1
* 446 69
* 430 597
= 9796 1
= 127 1
* 69 446
* 430 590
= 9800 1
* 590 430
= 1 9802
= 9802 1
* 446 8350
* 590 8413
= 9806 1
* 5 6553
* 17 6556
= 9809 70
refl 9808
law 9811
subst 9810 6553 6520 6579 9812
* 8170 17
spec 8174 17 8180
* 8134 17
* 6554 112
= 9817 6631
refl 9816
law 9819
subst 9818 8134 8170 8186 9820
= 1 9817
spec 8193 17 8194
subst 9822 9816 9805 9823 9820
subst 9807 9816 9814 9821 9824
subst 9807 9814 9808 9815 9825
subst 9807 9808 7672 9813 9826
= 9802 6575
= 335 6631
spec 66 17 2959
spec 9829 5 9830
refl 9795
law 9832
subst 9828 69 8350 9831 9833
subst 9804 9805 7672 9827 9834
subst 9803 9795 7672 9835 9833
* 17 335
= 8416 9837
spec 8178 17 8179
spec 9838 446 9839
= 9800 6576
refl 9799
law 9842
subst 9841 69 8350 9831 9843
subst 9801 8796 7672 9840 9844
subst 9801 7672 9795 9836 9845
= 1 9800
= 4081 765
+ 765 446
= 9849 798
* 335 590
= 9851 127
imp 5260 9852
imp 6853 9853
imp 6954 9854
imp 9850 9855
imp 6928 9856
+ 798 590
= 9858 1036
= 2371 1050
imp 9860 89
all 9861
imp 9862 89
+ 1055 765
= 17 9864
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 9863 9869
imp 9870 89
imp 9871 89
imp 1045 9872
imp 9873 89
imp 9874 89
imp 258 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
= 2295 446
imp 6454 9884
imp 1112 9885
imp 9883 9886
imp 9859 9887
imp 7061 9888
all 9889
+ 1036 597
= 9891 1179
imp 6398 1148
imp 2294 9893
imp 2900 9894
imp 9892 9895
imp 7171 9896
all 9897
all 9898
= 798 0
imp 7184 9900
* 59 1047
= 9902 17
imp 9903 89
imp 1146 9904
imp 9905 89
imp 9906 89
imp 7250 9907
imp 9908 89
imp 9909 89
imp 7226 9910
imp 9911 89
imp 9912 89
imp 7192 9913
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
imp 7190 9927
imp 9928 89
imp 9901 9929
imp 9930 89
imp 1146 2229
imp 2538 9932
imp 4259 9933
imp 6803 9934
imp 9931 9935
all 9936
all 9937
all 9938
= 7283 1047
imp 9940 89
all 9941
imp 9942 89
imp 9943 1028
+ 1047 1
= 9945 1076
imp 9946 89
all 9947
imp 9948 89
+ 2402 112
= 9950 2640
= 637 7201
imp 9952 89
all 9953
imp 9954 89
+ 7206 127
= 17 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9955 9961
imp 9962 89
imp 9963 89
imp 7199 9964
imp 9965 89
imp 9966 89
imp 258 9967
imp 9968 89
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 1152
imp 9976 89
imp 9977 89
imp 7327 9978
imp 9979 89
imp 9980 89
imp 9951 9981
imp 9982 89
imp 9983 89
all 9984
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
imp 9949 9995
imp 9996 89
imp 9944 9997
imp 9998 89
imp 2746 1252
imp 6904 10000
imp 6870 10001
imp 9999 10002
all 10003
all 10004
all 10005
all 10006
+ 2192 1
= 10008 590
imp 10009 89
all 10010
imp 10011 89
imp 10012 1028
= 1030 1038
imp 10014 89
all 10015
imp 10016 89
= 1035 5622
v n23
= 169 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 297
all 10024
all 10025
* 5963 5
s 10027
= 1046 10028
imp 10029 89
all 10030
imp 10031 89
* 1 10028
+ 10033 446
= 17 10034
imp 10035 89
all 10036
imp 10037 89
imp 10038 89
imp 10032 10039
imp 10040 89
imp 10041 89
imp 10026 10042
imp 10043 89
imp 10044 89
imp 258 10045
imp 10046 89
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
all 10051
imp 10052 89
imp 10053 1155
imp 10054 89
imp 10055 89
imp 10018 10056
imp 10057 89
imp 10058 89
all 10059
imp 10060 89
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
all 10068
imp 10069 89
imp 10017 10070
imp 10071 89
imp 10013 10072
imp 10073 89
= 1177 1076
imp 7007 1253
imp 10075 10076
imp 10074 10077
all 10078
all 10079
all 10080
all 10081
all 10082
spec 1262 765 2959
spec 10083 597 10084
spec 10007 446 10085
spec 9939 127 10086
spec 9899 112 10087
spec 9890 17 10088
spec 9857 5 10089
mp 6827 10090 2959
mp 9848 10091 2959
mp 6853 10092 2959
mp 1348 10093 2959
mp 1755 10094 2959
subst 9847 9799 112 10095 9843
subst 9798 9799 9795 9846 10096
imp 6797 2369
imp 2538 2444
imp 10099 89
imp 10100 89
imp 4259 10101
imp 10102 89
imp 10103 89
imp 6803 10104
imp 10105 89
imp 10106 89
all 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
all 10113
imp 10114 89
imp 10115 89
all 10116
imp 10117 89
imp 6802 10118
imp 10119 89
imp 10098 10120
imp 10121 89
imp 6864 6966
imp 2746 7037
imp 10124 89
imp 10125 89
imp 6904 10126
imp 10127 89
imp 10128 89
imp 6870 10129
imp 10130 89
imp 10131 89
all 10132
imp 10133 89
imp 10134 89
all 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
imp 6869 10143
imp 10144 89
imp 10123 10145
imp 10146 89
* 335 597
= 10148 127
imp 5260 10149
imp 6853 10150
imp 6954 10151
imp 9850 10152
imp 10147 10153
imp 6965 7075
imp 7031 7147
imp 10156 89
imp 10157 89
imp 7007 10158
imp 10159 89
imp 10160 89
imp 6973 10161
imp 10162 89
imp 10163 89
all 10164
imp 10165 89
imp 10166 89
all 10167
imp 10168 89
imp 10169 89
all 10170
imp 10171 89
imp 10172 89
all 10173
imp 10174 89
imp 6971 10175
imp 10176 89
imp 10155 10177
imp 10178 89
= 1147 446
imp 6454 10180
imp 1112 10181
imp 9883 10182
imp 9859 10183
imp 10179 10184
all 10185
imp 7074 9900
imp 7141 9907
imp 10188 89
imp 10189 89
imp 7117 10190
imp 10191 89
imp 10192 89
imp 7083 10193
imp 10194 89
imp 10195 89
all 10196
imp 10197 89
imp 10198 89
all 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 7081 10207
imp 10208 89
imp 10187 10209
imp 10210 89
imp 6398 2229
imp 2294 10212
imp 2900 10213
imp 9892 10214
imp 10211 10215
all 10216
all 10217
= 1036 0
imp 7184 10219
* 59 1076
= 10221 17
imp 10222 89
imp 1146 10223
imp 10224 89
imp 10225 89
imp 7250 10226
imp 10227 89
imp 10228 89
imp 7226 10229
imp 10230 89
imp 10231 89
imp 7192 10232
imp 10233 89
imp 10234 89
all 10235
imp 10236 89
imp 10237 89
all 10238
imp 10239 89
imp 10240 89
all 10241
imp 10242 89
imp 10243 89
all 10244
imp 10245 89
imp 7190 10246
imp 10247 89
imp 10220 10248
imp 10249 89
imp 1146 2440
imp 2538 10251
imp 4259 10252
imp 6803 10253
imp 10250 10254
all 10255
all 10256
all 10257
spec 10007 590 10085
spec 10258 127 10259
spec 10218 112 10260
spec 10186 17 10261
spec 10154 5 10262
mp 10122 10263 2959
mp 9848 10264 2959
mp 6853 10265 2959
mp 1348 10266 2959
mp 1755 10267 2959
subst 9797 112 9795 10097 10268
= 1 9796
* 8350 590
spec 9838 590 9839
= 9796 6566
refl 8862
law 10274
subst 10273 69 8350 9831 10275
subst 9797 10271 8789 10272 10276
subst 10270 8862 8789 10277 10275
* 590 8350
* 597 8413
= 10280 1
* 5 6554
* 17 6557
= 10283 70
refl 10282
law 10285
subst 10284 6554 6521 6569 10286
* 8205 17
spec 8383 17 8384
* 8214 17
* 8496 112
= 10291 6631
refl 10290
law 10293
subst 10292 8214 8205 8502 10294
= 1 10291
spec 8645 17 8646
subst 10296 10290 10279 10297 10294
subst 10281 10290 10288 10295 10298
subst 10281 10288 10282 10289 10299
subst 10281 10282 8789 10287 10300
= 9793 6565
* 590 69
refl 10303
law 10304
subst 10302 69 8350 9831 10305
subst 9794 10279 8789 10301 10306
subst 9794 8789 8862 10278 10307
subst 9794 8862 9795 10269 10308
subst 9792 69 193 2959 10309
mp 9779 9791 10310
mp 9776 2959 10311
intro 10312
gen 10313
mp 9740 9775 10314
intro 10315
dne 10316
mp 9737 2959 10317
intro 10318
gen 10319
mp 9735 9736 10320
intro 10321
dne 10322
mp 9733 2959 10323
intro 10324
gen 10325
mp 5262 5263 10326
intro 10327
dne 10328
mp 3939 2959 10329
intro 10330
gen 10331
mp 5262 5263 10332
intro 10333
dne 10334
mp 37 2959 10335
intro 10336
gen 10337
mp 1310 3960 10338
intro 10339
dne 10340
mp 104 2959 10341
intro 10342
spec 4810 1 4811
mp 1305 10344 2959
mp 1427 10345 2959
subst 3375 1 0 10346 3384
subst 3224 0 1 10347 4814
mp 104 2959 10348
intro 10349
mp 3938 10343 10350
intro 10351
dne 10352
intro 10353
intro 10354
gen 10355
gen 10356
gen 10357
gen 10358
mp 1433 9732 10359
intro 10360
mp 1268 2959 2959
intro 10362
intro 10363
mp 1295 2959 10364
intro 10365
dne 10366
mp 1267 10367 2959
intro 10368
intro 10369
gen 10370
gen 10371
gen 10372
mp 1301 10361 10373
intro 10374
mp 1173 2959 2959
intro 10376
intro 10377
mp 1175 2959 10378
intro 10379
dne 10380
mp 1034 10381 9555
= 9799 112
= 9800 127
* 127 112
* 10385 597
= 10386 446
* 8810 765
= 10388 590
* 8589 798
= 10390 1
= 1 597
= 2609 1050
imp 10393 89
all 10394
imp 10395 89
+ 1055 798
= 17 10397
imp 10398 89
all 10399
imp 10400 89
imp 10401 89
imp 10396 10402
imp 10403 89
imp 10404 89
imp 1045 10405
imp 10406 89
imp 10407 89
imp 258 10408
imp 10409 89
imp 10410 89
all 10411
imp 10412 89
imp 10413 89
all 10414
imp 10415 89
= 5729 2513
imp 10417 89
all 10418
imp 10419 89
+ 2518 1036
= 17 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
imp 10420 10426
imp 10427 89
imp 10428 89
imp 2511 10429
imp 10430 89
imp 10431 89
imp 258 10432
imp 10433 89
imp 10434 89
all 10435
imp 10436 89
imp 10437 89
all 10438
imp 10439 89
= 740 2513
imp 10441 89
all 10442
imp 10443 89
+ 2518 112
= 17 10445
imp 10446 89
all 10447
imp 10448 89
imp 10449 89
imp 10444 10450
imp 10451 89
imp 10452 89
imp 2511 10453
imp 10454 89
imp 10455 89
imp 258 10456
imp 10457 89
imp 10458 89
all 10459
imp 10460 89
imp 10461 89
all 10462
imp 10463 89
= 597 1
imp 10464 10465
imp 10440 10466
= 740 2721
imp 10468 89
all 10469
imp 10470 89
+ 2726 112
= 17 10472
imp 10473 89
all 10474
imp 10475 89
imp 10476 89
imp 10471 10477
imp 10478 89
imp 10479 89
imp 2719 10480
imp 10481 89
imp 10482 89
imp 258 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 104
imp 2746 10492
all 10493
spec 1020 1036 2959
spec 10494 590 10495
spec 10467 17 10496
mp 10416 10497 2959
mp 1075 10498 2959
refl 590
law 10500
subst 10392 590 17 10499 10501
* 8203 798
= 10503 112
= 1 590
= 2371 1087
imp 10506 89
all 10507
imp 10508 89
+ 1092 765
= 17 10510
imp 10511 89
all 10512
imp 10513 89
imp 10514 89
imp 10509 10515
imp 10516 89
imp 10517 89
imp 1083 10518
imp 10519 89
imp 10520 89
imp 258 10521
imp 10522 89
imp 10523 89
all 10524
imp 10525 89
imp 10526 89
all 10527
imp 10528 89
= 740 1050
imp 10530 89
all 10531
imp 10532 89
+ 1055 112
= 17 10534
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
imp 10533 10539
imp 10540 89
imp 10541 89
imp 1045 10542
imp 10543 89
imp 10544 89
imp 258 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10550 89
all 10551
imp 10552 89
= 590 1
imp 10553 10554
imp 10416 10555
imp 10464 104
imp 2538 10557
all 10558
spec 1020 798 2959
spec 10559 446 10560
spec 10556 5 10561
mp 10529 10562 2959
mp 1112 10563 2959
refl 446
law 10565
subst 10505 446 5 10564 10566
* 70 798
= 10568 112
= 1 446
= 1023 1323
imp 10571 89
all 10572
imp 10573 89
+ 1328 597
= 17 10575
imp 10576 89
all 10577
imp 10578 89
imp 10579 89
imp 10574 10580
imp 10581 89
imp 10582 89
imp 1320 10583
imp 10584 89
imp 10585 89
imp 258 10586
imp 10587 89
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
all 10592
imp 10593 89
= 2371 1468
imp 10595 89
all 10596
imp 10597 89
+ 1473 765
= 17 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10598 10604
imp 10605 89
imp 10606 89
imp 1465 10607
imp 10608 89
imp 10609 89
imp 258 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
= 446 1
imp 6342 10619
imp 10618 10620
= 740 1087
imp 10622 89
all 10623
imp 10624 89
+ 1092 112
= 17 10626
imp 10627 89
all 10628
imp 10629 89
imp 10630 89
imp 10625 10631
imp 10632 89
imp 10633 89
imp 1083 10634
imp 10635 89
imp 10636 89
imp 258 10637
imp 10638 89
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
all 10643
imp 10644 89
imp 10645 104
imp 1112 10646
all 10647
spec 1020 597 2959
spec 10648 127 10649
spec 10621 1 10650
mp 10594 10651 2959
imp 589 297
all 10653
all 10654
* 380 5
s 10656
= 637 10657
imp 10658 89
all 10659
imp 10660 89
* 1 10657
+ 10662 127
= 17 10663
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
imp 10661 10668
imp 10669 89
imp 10670 89
imp 10655 10671
imp 10672 89
imp 10673 89
imp 258 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
+ 798 597
= 1035 10683
+ 1 765
= 3130 10685
= 127 765
imp 10686 10687
= 9344 13
= 446 5
imp 10689 10690
all 10691
spec 46 112 2959
spec 10692 597 10693
spec 10688 798 10694
+ 1036 127
= 10696 1
+ 1036 765
= 1 10698
refl 10683
law 10700
subst 10699 10683 1036 2959 10701
subst 10697 1036 10683 10702 2959
mp 10684 10695 10703
subst 10682 112 597 10704 2959
mp 6398 10652 10705
refl 127
law 10707
subst 10570 127 1 10706 10708
subst 10569 1 127 10709 2959
subst 10504 5 446 10567 10710
subst 10391 17 590 10502 10711
intro 10712
mp 1148 2959 2959
intro 10714
intro 10715
mp 1150 2959 10716
intro 10717
dne 10718
mp 1148 10713 10719
intro 10720
intro 9699
intro 10722
mp 1150 2959 10723
intro 10724
dne 10725
mp 1146 10721 10726
intro 10727
mp 1151 2959 2959
intro 10729
intro 10730
mp 1153 2959 10731
intro 10732
dne 10733
mp 1151 10728 10734
intro 10735
mp 1112 2959 2959
intro 10737
intro 10738
mp 1153 2959 10739
intro 10740
dne 10741
mp 1112 10736 10742
intro 10743
mp 1154 2959 2959
intro 10745
intro 10746
mp 1156 2959 10747
intro 10748
dne 10749
mp 1154 10744 10750
intro 10751
mp 1075 2959 2959
intro 10753
intro 10754
mp 1156 2959 10755
intro 10756
dne 10757
mp 1075 10752 10758
intro 10759
mp 1157 2959 2959
intro 10761
intro 10762
mp 1159 2959 10763
intro 10764
dne 10765
mp 1157 10760 10766
intro 10767
mp 1037 2959 2959
intro 10769
intro 10770
mp 1159 2959 10771
intro 10772
dne 10773
mp 1037 10768 10774
intro 10775
mp 1160 10776 2959
mp 10389 2959 10777
intro 10778
gen 10779
mp 1162 2959 10780
intro 10781
dne 10782
mp 10387 2959 10783
intro 10784
gen 10785
mp 1165 2959 10786
intro 10787
dne 10788
mp 10384 2959 10789
intro 10790
gen 10791
mp 1168 2959 10792
intro 10793
dne 10794
mp 10383 2959 10795
intro 10796
gen 10797
mp 1171 10382 10798
intro 10799
dne 10800
intro 10801
intro 10802
intro 10803
intro 10804
intro 10805
gen 10806
gen 10807
gen 10808
gen 10809
gen 10810
gen 10811
gen 10812
mp 1263 10375 10813
intro 10814
= 169 1022
imp 10816 89
all 10817
imp 10818 89
imp 10819 297
all 10820
all 10821
* 1612 5
s 10823
= 637 10824
imp 10825 89
all 10826
imp 10827 89
* 1 10824
+ 10829 127
= 17 10830
imp 10831 89
all 10832
imp 10833 89
imp 10834 89
imp 10828 10835
imp 10836 89
imp 10837 89
imp 10822 10838
imp 10839 89
imp 10840 89
imp 258 10841
imp 10842 89
imp 10843 89
all 10844
imp 10845 89
imp 10846 89
all 10847
imp 10848 89
= 740 10824
imp 10850 89
all 10851
imp 10852 89
+ 10829 112
= 17 10854
imp 10855 89
all 10856
imp 10857 89
imp 10858 89
imp 10853 10859
imp 10860 89
imp 10861 89
imp 10822 10862
imp 10863 89
imp 10864 89
imp 258 10865
imp 10866 89
imp 10867 89
all 10868
imp 10869 89
imp 10870 89
all 10871
imp 10872 89
imp 10873 104
imp 10849 10874
all 10875
all 10876
imp 1020 10877
all 10878
= 637 245
imp 10880 89
all 10881
imp 10882 89
+ 250 127
= 17 10884
imp 10885 89
all 10886
imp 10887 89
imp 10888 89
imp 10883 10889
imp 10890 89
imp 10891 89
imp 300 10892
imp 10893 89
imp 10894 89
imp 258 10895
imp 10896 89
imp 10897 89
all 10898
imp 10899 89
imp 10900 89
all 10901
imp 10902 89
imp 917 104
imp 10903 10904
all 10905
all 10906
ind 1020
spec 919 1 2959
mp 917 10909 2959
subst 3375 1 51 10910 3384
spec 919 5 2959
mp 10903 10912 2959
subst 3224 51 1 10911 10913
intro 10914
intro 10915
gen 10916
gen 10917
mp 10907 10908 10918
= 17 385
imp 10920 89
imp 1146 10921
imp 10922 89
imp 10923 89
all 10924
= 169 1222
imp 10926 89
all 10927
imp 10928 89
imp 10929 297
all 10930
all 10931
* 2363 5
s 10933
= 740 10934
imp 10935 89
all 10936
imp 10937 89
* 1 10934
+ 10939 112
= 17 10940
imp 10941 89
all 10942
imp 10943 89
imp 10944 89
imp 10938 10945
imp 10946 89
imp 10947 89
imp 10932 10948
imp 10949 89
imp 10950 89
imp 258 10951
imp 10952 89
imp 10953 89
all 10954
imp 10955 89
imp 10956 89
all 10957
imp 10958 89
= 5 646
imp 10960 89
imp 9678 10961
imp 10962 89
imp 10963 89
all 10964
imp 10965 89
imp 10959 10966
spec 988 17 2959
spec 10967 5 10968
mp 10849 10969 2959
= 17 646
imp 10971 89
imp 9678 10972
imp 10973 89
imp 10974 89
all 10975
= 637 10934
imp 10977 89
all 10978
imp 10979 89
+ 10939 127
= 17 10981
imp 10982 89
all 10983
imp 10984 89
imp 10985 89
imp 10980 10986
imp 10987 89
imp 10988 89
imp 10932 10989
imp 10990 89
imp 10991 89
imp 258 10992
imp 10993 89
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
all 10998
imp 10999 89
= 169 1187
imp 11001 89
all 11002
imp 11003 89
imp 11004 297
all 11005
all 11006
* 2602 5
s 11008
= 740 11009
imp 11010 89
all 11011
imp 11012 89
* 1 11009
+ 11014 112
= 17 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11013 11020
imp 11021 89
imp 11022 89
imp 11007 11023
imp 11024 89
imp 11025 89
imp 258 11026
imp 11027 89
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
all 11032
imp 11033 89
= 5 5355
imp 11035 89
imp 5260 11036
imp 11037 89
imp 11038 89
all 11039
imp 11040 89
imp 11034 11041
spec 988 112 2959
spec 11042 5 11043
mp 11000 11044 2959
= 6506 1
mp 10971 2959 2959
intro 11047
intro 11048
mp 10973 2959 11049
intro 11050
dne 11051
subst 3962 17 646 11052 3964
= 6506 5355
imp 5260 3224
imp 1813 11055
imp 6454 104
imp 1372 11057
all 11058
spec 11059 5 2959
spec 11056 1 11060
= 112 643
imp 11062 89
imp 1755 11063
mp 1755 2959 2959
intro 11065
intro 11066
mp 11064 2959 11067
intro 11068
dne 11069
mp 1755 11061 11070
mp 9678 2959 2959
intro 11072
intro 11073
mp 10973 2959 11074
intro 11075
dne 11076
mp 9678 11071 11077
refl 643
law 11079
subst 11054 5 1 11078 11080
subst 11046 646 17 11053 11081
mp 11062 2959 2959
intro 11083
intro 11084
mp 11064 2959 11085
intro 11086
dne 11087
subst 9798 643 17 11082 11088
mp 3939 2959 11089
intro 11090
gen 11091
mp 10976 11045 11092
intro 11093
dne 11094
mp 37 2959 11095
intro 11096
gen 11097
mp 10925 10970 11098
intro 11099
dne 11100
intro 11101
intro 11102
gen 11103
gen 11104
intro 11105
gen 11106
mp 10879 10919 11107
mp 1021 10815 11108
intro 11109
imp 944 326
all 11111
imp 991 11112
all 11113
imp 917 326
all 11115
ind 991
spec 317 0 2959
subst 326 51 1 10911 11118
intro 11119
gen 11120
mp 11116 11117 11121
= 5 385
imp 11123 89
imp 1146 11124
imp 11125 89
imp 11126 89
all 11127
imp 11128 89
imp 10873 11129
spec 988 5 2959
spec 11130 1 11131
mp 944 11132 2959
subst 4414 5 979 2959 4684
= 313 380
imp 11135 89
all 11136
imp 11137 89
= 313 636
imp 11139 89
all 11140
imp 11141 89
= 313 643
imp 11143 89
all 11144
imp 11145 89
imp 326 11146
imp 11142 11147
spec 333 168 2959
spec 11148 1 11149
spec 317 17 2959
mp 11138 11150 11151
imp 1146 326
spec 11153 1 2959
mp 978 11154 2959
mp 326 11152 11155
subst 326 979 5 11134 11156
intro 11157
mp 980 2959 2959
intro 11159
intro 11160
mp 982 2959 11161
intro 11162
dne 11163
mp 980 11158 11164
intro 11165
mp 978 2959 2959
intro 11167
intro 11168
mp 982 2959 11169
intro 11170
dne 11171
mp 978 11166 11172
intro 11173
mp 983 11174 2959
mp 322 2959 11175
intro 11176
gen 11177
mp 985 11133 11178
intro 11179
dne 11180
intro 11181
gen 11182
intro 11183
gen 11184
mp 11114 11122 11185
mp 992 11110 11186
intro 11187
imp 10925 89
= 112 646
imp 11190 89
imp 9678 11191
imp 11192 89
imp 11193 89
all 11194
imp 11195 89
s 6506
= 7 11197
imp 11198 89
all 11199
imp 11200 89
* 1 11197
+ 11202 5
= 112 11203
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11201 11208
imp 11209 89
imp 11210 89
all 11211
= 446 270
imp 11213 89
all 11214
imp 11215 89
imp 11216 89
imp 268 11217
imp 11218 89
imp 11219 89
all 11220
imp 11221 89
all 11222
spec 417 5 2959
spec 11223 1 11224
spec 415 112 11225
= 127 5355
imp 11227 89
imp 5260 11228
imp 11229 89
imp 11230 89
all 11231
imp 11232 89
spec 11231 1 2959
= 127 251
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 249 11239
imp 11240 89
= 590 270
imp 11242 89
all 11243
imp 11244 89
imp 11245 89
imp 268 11246
imp 11247 89
= 590 289
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 287 11253
imp 11254 89
imp 11248 11255
imp 1116 11256
all 11257
all 11258
= 169 1121
imp 11260 89
all 11261
imp 11262 89
+ 1126 17
= 127 11264
imp 11265 89
all 11266
imp 11267 89
imp 11268 89
imp 11263 11269
imp 11270 89
imp 11271 89
imp 11259 11272
imp 11273 89
imp 11274 89
imp 11241 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
spec 9676 17 2959
s 6533
= 243 11282
imp 11283 89
all 11284
imp 11285 89
* 1 11282
+ 11287 51
= 112 11288
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
imp 11286 11293
imp 11294 89
* 281 127
s 11296
= 280 11297
imp 11298 89
all 11299
imp 11300 89
* 1 11297
+ 11302 278
= 446 11303
imp 11304 89
all 11305
imp 11306 89
imp 11307 89
imp 11301 11308
imp 11309 89
imp 822 11310
imp 948 11311
all 11312
all 11313
imp 11314 11211
imp 11315 89
imp 11316 89
imp 11295 11317
imp 11318 89
spec 11278 5 2959
mp 11295 2959 2959
= 7 462
imp 11322 89
all 11323
imp 11324 89
* 1 462
+ 11326 5
= 590 11327
imp 11328 89
all 11329
imp 11330 89
imp 11331 89
imp 11325 11332
imp 11333 89
+ 10657 1
s 380
* 11336 446
s 11337
= 11335 11338
imp 11339 89
all 11340
imp 11341 89
* 1 11338
+ 11343 10656
= 590 11344
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
imp 11342 11349
imp 11350 89
imp 11334 11351
imp 3894 11352
* 281 590
s 11354
= 280 11355
imp 11356 89
all 11357
imp 11358 89
* 1 11355
+ 11360 278
= 597 11361
imp 11362 89
all 11363
imp 11364 89
imp 11365 89
imp 11359 11366
imp 11367 89
imp 606 11368
imp 11004 11369
all 11370
spec 11371 5 2959
spec 11353 1 11372
= 2264 1022
imp 11374 89
all 11375
imp 11376 89
= 2474 5
imp 11378 89
all 11379
imp 11380 89
imp 11381 3283
imp 3863 11382
spec 4909 590 4910
spec 11383 848 11384
mp 948 11385 2959
spec 102 590 2959
mp 11377 11386 11387
mp 10819 11373 11388
mp 822 11389 2959
intro 11390
intro 11391
gen 11392
gen 11393
mp 11314 2959 11394
mp 11210 11395 2959
intro 11396
mp 11316 11321 11397
intro 11398
mp 11319 11320 11399
intro 11400
mp 11280 11281 11401
intro 11402
mp 9678 2959 11403
+ 953 1
* 1612 17
s 11406
= 11405 11407
imp 11408 89
all 11409
imp 11410 89
* 1 11407
+ 11412 952
= 112 11413
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 11411 11418
imp 11419 89
= 637 11407
imp 11421 89
all 11422
imp 11423 89
+ 11412 127
= 112 11425
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
imp 11424 11430
imp 11431 89
* 2363 112
s 11433
= 1046 11434
imp 11435 89
all 11436
imp 11437 89
* 1 11434
+ 11439 446
= 127 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
imp 11438 11445
imp 11446 89
= 7 11434
imp 11448 89
all 11449
imp 11450 89
+ 11439 5
= 127 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
imp 11451 11457
imp 11458 89
imp 11459 9798
imp 11447 11460
* 2602 127
s 11462
= 169 11463
imp 11464 89
all 11465
imp 11466 89
* 1 11463
+ 11468 17
= 446 11469
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
imp 11467 11474
imp 11475 89
= 7 11463
imp 11477 89
all 11478
imp 11479 89
+ 11468 5
= 446 11481
imp 11482 89
all 11483
imp 11484 89
imp 11485 89
imp 11480 11486
imp 11487 89
imp 11488 104
imp 11476 11489
all 11490
= 169 462
imp 11492 89
all 11493
imp 11494 89
+ 11326 17
= 590 11496
imp 11497 89
all 11498
imp 11499 89
imp 11500 89
imp 11495 11501
imp 11502 89
imp 11334 104
imp 11503 11504
all 11505
all 11506
= 597 540
imp 11508 89
all 11509
imp 11510 89
imp 11511 89
imp 538 11512
imp 11513 89
= 597 692
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 691 11519
imp 11520 89
imp 11521 104
imp 11514 11522
all 11523
all 11524
all 11525
spec 705 17 2959
spec 11526 5 11527
spec 11507 636 11528
spec 11491 112 11529
spec 11461 646 11530
mp 11432 11531 2959
= 1046 638
imp 11533 89
all 11534
imp 11535 89
= 2045 848
imp 11537 89
all 11538
imp 11539 89
s 6509
= 7 11541
imp 11542 89
all 11543
imp 11544 89
* 1 11541
+ 11546 5
= 127 11547
imp 11548 89
all 11549
imp 11550 89
imp 11551 89
imp 11545 11552
imp 11553 89
+ 1121 1
= 11555 11434
imp 11556 89
all 11557
imp 11558 89
+ 11439 1120
= 127 11560
imp 11561 89
all 11562
imp 11563 89
imp 11564 89
imp 11559 11565
imp 11566 89
imp 11554 11567
imp 11540 11568
imp 10819 11311
all 11570
spec 11571 127 2959
spec 11569 1 11572
spec 92 636 2959
mp 11536 11573 11574
mp 11210 11575 2959
mp 11420 11532 11576
mp 11190 11404 11577
intro 11578
mp 11193 11234 11579
intro 11580
mp 11233 2959 11581
intro 11582
gen 11583
mp 11212 11226 11584
intro 11585
dne 11586
intro 11587
mp 932 2959 2959
intro 11589
intro 11590
mp 934 2959 11591
intro 11592
dne 11593
mp 932 11588 11594
intro 11595
mp 855 2959 2959
intro 11597
intro 11598
mp 934 2959 11599
intro 11600
dne 11601
mp 855 11596 11602
intro 11603
mp 935 2959 2959
intro 11605
intro 11606
mp 937 2959 11607
intro 11608
dne 11609
mp 935 11604 11610
intro 11611
mp 258 2959 2959
intro 11613
intro 11614
mp 937 2959 11615
intro 11616
dne 11617
mp 258 11612 11618
intro 11619
mp 938 11620 2959
mp 11196 2959 11621
intro 11622
gen 11623
mp 940 2959 11624
intro 11625
dne 11626
mp 11189 2959 11627
intro 11628
gen 11629
mp 943 2959 11630
intro 11631
dne 11632
intro 11633
gen 11634
gen 11635
mp 989 11188 11636
intro 11637
= 5 51
= 17 51
= 637 11282
imp 11641 89
all 11642
imp 11643 89
+ 11287 127
= 112 11645
imp 11646 89
all 11647
imp 11648 89
imp 11649 89
imp 11644 11650
imp 11651 89
= 7 11282
imp 11653 89
all 11654
imp 11655 89
+ 11287 5
= 112 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11656 11662
imp 11663 89
imp 11664 3491
imp 11652 11665
s 6536
= 169 11667
imp 11668 89
all 11669
imp 11670 89
* 1 11667
+ 11672 17
= 127 11673
imp 11674 89
all 11675
imp 11676 89
imp 11677 89
imp 11671 11678
imp 11679 89
= 7 11667
imp 11681 89
all 11682
imp 11683 89
+ 11672 5
= 127 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11684 11690
imp 11691 89
imp 11692 104
imp 11680 11693
all 11694
= 590 540
imp 11696 89
all 11697
imp 11698 89
imp 11699 89
imp 538 11700
imp 11701 89
= 590 692
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 691 11707
imp 11708 89
imp 11709 104
imp 11702 11710
all 11711
all 11712
all 11713
spec 705 5 2959
spec 11714 1 11715
spec 703 0 11716
spec 11695 17 11717
spec 11666 51 11718
mp 905 11719 2959
mp 258 11720 2959
intro 11721
mp 905 2959 2959
intro 11723
intro 11724
mp 907 2959 11725
intro 11726
dne 11727
mp 905 11722 11728
intro 11729
mp 300 2959 2959
intro 11731
intro 11732
mp 907 2959 11733
intro 11734
dne 11735
mp 300 11730 11736
intro 11737
mp 908 2959 2959
intro 11739
intro 11740
mp 910 2959 11741
intro 11742
dne 11743
mp 908 11738 11744
intro 11745
mp 910 2959 11615
intro 11747
dne 11748
mp 258 11746 11749
intro 11750
mp 911 11751 2959
mp 11640 2959 11752
intro 11753
gen 11754
mp 913 2959 11755
intro 11756
dne 11757
mp 11639 2959 11758
intro 11759
gen 11760
mp 916 2959 11761
intro 11762
dne 11763
intro 11764
gen 11765
mp 920 11638 11766
intro 11767
imp 944 89
all 11769
imp 11770 89
imp 892 11771
all 11772
imp 917 89
all 11774
imp 11775 89
ind 892
spec 11774 51 2959
mp 312 11778 2959
intro 11779
mp 11776 11777 11780
imp 10873 89
all 11782
imp 11783 89
spec 11782 58 2959
* 638 112
s 11786
+ 11787 1
= 11788 10824
imp 11789 89
all 11790
imp 11791 89
+ 10829 11786
= 17 11793
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
imp 11792 11798
imp 11799 89
imp 11800 89
imp 10822 11801
imp 11802 89
imp 11803 89
imp 258 11804
imp 11805 89
imp 11806 89
all 11807
imp 11808 89
imp 11809 89
all 11810
imp 11811 89
imp 978 11812
spec 888 5 2959
spec 11813 1 11814
mp 847 11815 2959
mp 886 11785 11816
intro 11817
mp 11784 2959 11818
intro 11819
gen 11820
mp 891 2959 11821
intro 11822
dne 11823
intro 11824
gen 11825
mp 11773 11781 11826
mp 893 11768 11827
intro 11828
* 638 127
s 11830
+ 11831 1
= 11832 10824
imp 11833 89
all 11834
imp 11835 89
+ 10829 11830
= 17 11837
imp 11838 89
all 11839
imp 11840 89
imp 11841 89
imp 11836 11842
imp 11843 89
imp 11844 89
imp 10822 11845
imp 11846 89
imp 11847 89
imp 258 11848
imp 11849 89
imp 11850 89
all 11851
imp 11852 89
imp 11853 89
all 11854
imp 11855 89
* 848 446
s 11857
+ 11858 1
= 11859 10934
imp 11860 89
all 11861
imp 11862 89
+ 10939 11857
= 17 11864
imp 11865 89
all 11866
imp 11867 89
imp 11868 89
imp 11863 11869
imp 11870 89
imp 11871 89
imp 10932 11872
imp 11873 89
imp 11874 89
imp 258 11875
imp 11876 89
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
all 11881
imp 11882 89
= 7 459
imp 11884 89
all 11885
imp 11886 89
* 1 459
+ 11888 5
= 590 11889
imp 11890 89
all 11891
imp 11892 89
imp 11893 89
imp 11887 11894
imp 11895 89
imp 11896 277
imp 10929 11897
all 11898
all 11899
imp 11900 89
imp 11871 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 606 277
imp 11004 11909
all 11910
all 11911
imp 11912 89
imp 11022 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
all 11919
imp 11920 89
* 380 17
= 798 767
imp 11923 89
all 11924
imp 11925 89
imp 11926 89
imp 764 11927
imp 11928 89
imp 11929 277
imp 758 11930
all 11931
all 11932
imp 11933 89
imp 754 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
all 11942
all 11943
spec 790 5 2959
spec 11944 1 11945
spec 788 380 11946
spec 11921 11922 11947
* 1022 590
s 11949
+ 11950 1
= 11951 11009
imp 11952 89
all 11953
imp 11954 89
+ 11014 11949
= 17 11956
imp 11957 89
all 11958
imp 11959 89
imp 11960 89
imp 11955 11961
imp 11962 89
imp 11963 89
imp 11007 11964
imp 11965 89
imp 11966 89
imp 258 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 89
all 11973
imp 11974 89
* 1222 597
s 11976
+ 11977 1
= 11978 5371
imp 11979 89
all 11980
imp 11981 89
+ 5376 11976
= 17 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
imp 11990 89
imp 5366 11991
imp 11992 89
imp 11993 89
imp 258 11994
imp 11995 89
imp 11996 89
all 11997
imp 11998 89
imp 11999 89
all 12000
imp 12001 89
= 112 251
imp 12003 89
all 12004
imp 12005 89
imp 12006 89
imp 249 12007
imp 12008 89
= 446 289
imp 12010 89
all 12011
imp 12012 89
imp 12013 89
imp 287 12014
imp 12015 89
imp 11219 12016
imp 11004 12017
all 12018
all 12019
= 112 11956
imp 12021 89
all 12022
imp 12023 89
imp 12024 89
imp 11955 12025
imp 12026 89
imp 12027 89
imp 12020 12028
imp 12029 89
imp 12030 89
imp 12009 12031
imp 12032 89
imp 12033 89
all 12034
imp 12035 89
spec 12000 5 2959
spec 12034 1 2959
= 243 11667
imp 12039 89
all 12040
imp 12041 89
+ 11672 51
= 127 12043
imp 12044 89
all 12045
imp 12046 89
imp 12047 89
imp 12042 12048
imp 12049 89
= 313 848
imp 12051 89
all 12052
imp 12053 89
= 313 1022
imp 12055 89
all 12056
imp 12057 89
* 51 127
s 12059
= 7 12060
imp 12061 89
all 12062
imp 12063 89
* 1 12060
+ 12065 5
= 446 12066
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 12064 12071
imp 12072 89
imp 12073 11664
imp 12058 12074
spec 11899 0 2959
spec 12075 51 12076
spec 317 446 2959
mp 12054 12077 12078
mp 12050 12079 2959
mp 258 2959 12080
= 5 597
imp 12082 89
* 281 446
s 12084
= 280 12085
imp 12086 89
all 12087
imp 12088 89
* 1 12085
+ 12090 278
= 590 12091
imp 12092 89
all 12093
imp 12094 89
imp 12095 89
imp 12089 12096
imp 12097 89
+ 281 1
= 12099 1222
imp 12100 89
all 12101
imp 12102 89
+ 11336 1
= 12104 1187
imp 12105 89
all 12106
imp 12107 89
* 11336 590
s 12109
= 7 12110
imp 12111 89
all 12112
imp 12113 89
* 1 12110
+ 12115 5
= 597 12116
imp 12117 89
all 12118
imp 12119 89
imp 12120 89
imp 12114 12121
imp 12122 89
* 11336 127
s 12124
= 7 12125
imp 12126 89
all 12127
imp 12128 89
* 1 12125
+ 12130 5
= 446 12131
imp 12132 89
all 12133
imp 12134 89
imp 12135 89
imp 12129 12136
imp 12137 89
imp 12123 12138
imp 12108 12139
imp 774 11896
imp 5363 12141
all 12142
spec 12143 6 2959
spec 12140 58 12144
= 12104 6
imp 12146 89
all 12147
imp 12148 89
imp 3283 12149
spec 175 6 2959
spec 12150 597 12151
mp 1116 12152 2959
mp 12103 12145 12153
= 740 798
imp 12155 89
all 12156
imp 12157 89
* 380 590
s 12159
= 7 12160
imp 12161 89
all 12162
imp 12163 89
* 1 12160
+ 12165 5
= 597 12166
imp 12167 89
all 12168
imp 12169 89
imp 12170 89
imp 12164 12171
imp 12172 89
= 11335 12110
imp 12174 89
all 12175
imp 12176 89
+ 12115 10656
= 597 12178
imp 12179 89
all 12180
imp 12181 89
imp 12182 89
imp 12177 12183
imp 12184 89
imp 12173 12185
imp 12158 12186
* 281 597
s 12188
= 280 12189
imp 12190 89
all 12191
imp 12192 89
* 1 12189
+ 12194 278
= 765 12195
imp 12196 89
all 12197
imp 12198 89
imp 12199 89
imp 12193 12200
imp 12201 89
imp 774 12202
imp 1218 12203
all 12204
spec 12205 5 2959
spec 12187 1 12206
mp 1116 12207 2959
all 12143
imp 1861 808
all 12210
all 12211
= 740 1187
imp 12213 89
all 12214
imp 12215 89
imp 699 12173
imp 12216 12217
imp 12212 12218
* 168 798
s 12220
= 7 12221
imp 12222 89
all 12223
imp 12224 89
* 1 12221
+ 12226 5
= 1036 12227
imp 12228 89
all 12229
imp 12230 89
imp 12231 89
imp 12225 12232
imp 12233 89
imp 12234 774
imp 1556 12235
all 12236
all 12237
imp 11896 774
imp 5363 12239
imp 12238 12240
all 12241
* 168 1036
s 12243
= 7 12244
imp 12245 89
all 12246
imp 12247 89
* 1 12244
+ 12249 5
= 1179 12250
imp 12251 89
all 12252
imp 12253 89
imp 12254 89
imp 12248 12255
imp 12256 89
imp 12257 807
imp 589 12258
all 12259
all 12260
imp 606 807
imp 815 12262
imp 12261 12263
all 12264
all 12265
* 168 1179
s 12267
= 7 12268
imp 12269 89
all 12270
imp 12271 89
* 1 12268
+ 12273 5
= 1084 12274
imp 12275 89
all 12276
imp 12277 89
imp 12278 89
imp 12272 12279
imp 12280 89
= 1036 599
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 596 12286
imp 12287 89
imp 12281 12288
imp 589 12289
all 12290
all 12291
= 765 718
imp 12293 89
all 12294
imp 12295 89
imp 12296 89
imp 716 12297
imp 12298 89
imp 12299 12234
imp 815 12300
imp 12292 12301
all 12302
all 12303
all 12304
* 168 1084
s 12306
= 7 12307
imp 12308 89
all 12309
imp 12310 89
* 1 12307
+ 12312 5
= 1047 12313
imp 12314 89
all 12315
imp 12316 89
imp 12317 89
imp 12311 12318
imp 12319 89
imp 12320 606
imp 589 12321
all 12322
all 12323
imp 822 12257
imp 815 12325
imp 12324 12326
all 12327
all 12328
all 12329
all 12330
= 1076 800
imp 12332 89
all 12333
imp 12334 89
imp 12335 89
imp 797 12336
imp 12337 89
imp 12338 606
imp 589 12339
all 12340
all 12341
= 1084 599
imp 12343 89
all 12344
imp 12345 89
imp 12346 89
imp 596 12347
imp 12348 89
imp 822 12349
imp 815 12350
imp 12342 12351
all 12352
all 12353
all 12354
all 12355
all 12356
spec 831 446 2959
spec 12357 127 12358
spec 12331 112 12359
spec 12305 17 12360
spec 12266 1022 12361
spec 12242 5 12362
spec 12219 1 12363
mp 12209 12364 2959
mp 10929 12365 2959
mp 277 12366 2959
mp 11896 12208 12367
mp 12098 12154 12368
intro 12369
= 25 765
imp 12371 89
all 12372
imp 12373 89
imp 3224 89
imp 12375 3283
imp 121 12376
spec 210 5 2959
spec 12377 597 12378
= 740 6
imp 12380 89
all 12381
imp 12382 89
imp 12383 121
spec 349 5 2959
spec 12384 597 12385
mp 10929 12386 2959
mp 12374 12379 12387
mp 12083 12388 2959
mp 1116 12370 12389
mp 296 2959 12390
intro 12391
* 6 17
s 12393
+ 12394 1
s 6
* 12396 127
s 12397
= 12395 12398
imp 12399 89
all 12400
imp 12401 89
* 1 12398
+ 12403 12393
= 446 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
imp 12402 12409
imp 12410 89
subst 4414 5 597 2959 4684
+ 1189 1
* 1865 127
s 12414
= 12413 12415
imp 12416 89
all 12417
imp 12418 89
* 1 12415
+ 12420 1188
= 446 12421
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
imp 12419 12426
imp 12427 89
= 7 5368
imp 12429 89
all 12430
imp 12431 89
* 1 5368
+ 12433 5
= 127 12434
imp 12435 89
all 12436
imp 12437 89
imp 12438 89
imp 12432 12439
imp 12440 89
= 1023 5368
imp 12442 89
all 12443
imp 12444 89
+ 12433 597
= 127 12446
imp 12447 89
all 12448
imp 12449 89
imp 12450 89
imp 12445 12451
imp 12452 89
= 2371 5398
imp 12454 89
all 12455
imp 12456 89
* 1 5398
+ 12458 765
= 446 12459
imp 12460 89
all 12461
imp 12462 89
imp 12463 89
imp 12457 12464
imp 12465 89
= 7 5398
imp 12467 89
all 12468
imp 12469 89
+ 12458 5
= 446 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 12470 12476
imp 12477 89
imp 12478 10465
imp 12466 12479
= 169 5425
imp 12481 89
all 12482
imp 12483 89
* 1 5425
+ 12485 17
= 590 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12484 12491
imp 12492 89
= 7 5425
imp 12494 89
all 12495
imp 12496 89
+ 12485 5
= 590 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12497 12503
imp 12504 89
imp 12505 104
imp 12493 12506
all 12507
= 169 12160
imp 12509 89
all 12510
imp 12511 89
+ 12165 17
= 597 12513
imp 12514 89
all 12515
imp 12516 89
imp 12517 89
imp 12512 12518
imp 12519 89
imp 12173 104
imp 12520 12521
all 12522
all 12523
= 765 540
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 538 12529
imp 12530 89
= 765 692
imp 12532 89
all 12533
imp 12534 89
imp 12535 89
imp 691 12536
imp 12537 89
imp 12538 104
imp 12531 12539
all 12540
all 12541
all 12542
spec 705 112 2959
spec 12543 17 12544
spec 12524 597 12545
spec 12508 590 12546
spec 12480 1 12547
* 1222 446
s 12549
= 1023 12550
imp 12551 89
all 12552
imp 12553 89
* 1 12550
+ 12555 597
= 590 12556
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12554 12561
imp 12562 89
= 2371 1222
imp 12564 89
all 12565
imp 12566 89
= 2609 1187
imp 12568 89
all 12569
imp 12570 89
* 1187 590
s 12572
= 7 12573
imp 12574 89
all 12575
imp 12576 89
* 1 12573
+ 12578 5
= 597 12579
imp 12580 89
all 12581
imp 12582 89
imp 12583 89
imp 12577 12584
imp 12585 89
imp 12586 12478
imp 12571 12587
spec 12143 597 2959
spec 12588 590 12589
spec 92 1022 2959
mp 12567 12590 12591
mp 12563 12592 2959
mp 12453 12548 12593
= 169 503
imp 12595 89
all 12596
imp 12597 89
* 1 503
+ 12599 17
= 446 12600
imp 12601 89
all 12602
imp 12603 89
imp 12604 89
imp 12598 12605
imp 12606 89
subst 12607 5 597 2959 2959
mp 12441 12594 12608
subst 12428 590 1 12609 2959
subst 12411 597 5 12412 12610
mp 296 2959 12611
intro 12612
mp 12083 12392 12613
intro 12614
dne 12615
intro 12616
intro 12617
gen 12618
gen 12619
mp 10932 2959 12620
mp 11871 12621 2959
intro 12622
mp 11874 12081 12623
intro 12624
mp 11877 12038 12625
intro 12626
mp 12036 12037 12627
intro 12628
intro 12629
mp 11900 2959 2959
intro 12631
intro 12632
mp 11902 2959 12633
intro 12634
dne 12635
mp 11900 12630 12636
intro 12637
mp 11871 2959 2959
intro 12639
intro 12640
mp 11902 2959 12641
intro 12642
dne 12643
mp 11871 12638 12644
intro 12645
mp 11903 12646 2959
mp 12002 2959 12647
intro 12648
gen 12649
mp 11905 2959 12650
intro 12651
dne 12652
mp 11975 2959 12653
intro 12654
gen 12655
mp 11908 11948 12656
intro 12657
dne 12658
intro 12659
mp 754 2959 2959
intro 12661
intro 12662
mp 837 2959 12663
intro 12664
dne 12665
mp 754 12660 12666
intro 12667
mp 835 2959 2959
intro 12669
intro 12670
mp 837 2959 12671
intro 12672
dne 12673
mp 835 12668 12674
intro 12675
mp 838 2959 2959
intro 12677
intro 12678
mp 840 2959 12679
intro 12680
dne 12681
mp 838 12676 12682
intro 12683
mp 840 2959 11615
intro 12685
dne 12686
mp 258 12684 12687
intro 12688
mp 841 12689 2959
mp 11883 2959 12690
intro 12691
gen 12692
mp 843 2959 12693
intro 12694
dne 12695
mp 11856 2959 12696
intro 12697
gen 12698
mp 846 2959 12699
intro 12700
dne 12701
intro 12702
gen 12703
gen 12704
mp 889 11829 12705
intro 12706
* 380 597
s 12708
= 7 12709
imp 12710 89
all 12711
imp 12712 89
* 1 12709
+ 12714 5
= 765 12715
imp 12716 89
all 12717
imp 12718 89
imp 12719 89
imp 12713 12720
imp 12721 89
imp 12722 89
all 12723
imp 807 89
all 12725
imp 12726 89
= 1036 270
imp 12728 89
all 12729
imp 12730 89
imp 12731 89
imp 268 12732
imp 12733 89
imp 12734 89
all 12735
imp 12736 89
all 12737
spec 417 590 2959
spec 12738 446 12739
spec 12727 5 12740
= 169 12709
imp 12742 89
all 12743
imp 12744 89
+ 12714 17
= 765 12746
imp 12747 89
all 12748
imp 12749 89
imp 12750 89
imp 12745 12751
imp 12752 89
* 636 765
s 12754
= 7 12755
imp 12756 89
all 12757
imp 12758 89
* 1 12755
+ 12760 5
= 798 12761
imp 12762 89
all 12763
imp 12764 89
imp 12765 89
imp 12759 12766
imp 12767 89
* 636 590
s 12769
= 169 12770
imp 12771 89
all 12772
imp 12773 89
* 1 12770
+ 12775 17
= 597 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12774 12781
imp 12782 89
= 7 12770
imp 12784 89
all 12785
imp 12786 89
+ 12775 5
= 597 12788
imp 12789 89
all 12790
imp 12791 89
imp 12792 89
imp 12787 12793
imp 12794 89
imp 12795 104
imp 12783 12796
* 638 597
s 12798
= 169 12799
imp 12800 89
all 12801
imp 12802 89
* 1 12799
+ 12804 17
= 765 12805
imp 12806 89
all 12807
imp 12808 89
imp 12809 89
imp 12803 12810
imp 12811 89
= 7 12799
imp 12813 89
all 12814
imp 12815 89
+ 12804 5
= 765 12817
imp 12818 89
all 12819
imp 12820 89
imp 12821 89
imp 12816 12822
imp 12823 89
imp 12824 104
imp 12812 12825
all 12826
* 380 765
s 12828
= 169 12829
imp 12830 89
all 12831
imp 12832 89
* 1 12829
+ 12834 17
= 798 12835
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 12833 12840
imp 12841 89
= 7 12829
imp 12843 89
all 12844
imp 12845 89
+ 12834 5
= 798 12847
imp 12848 89
all 12849
imp 12850 89
imp 12851 89
imp 12846 12852
imp 12853 89
imp 12854 104
imp 12842 12855
all 12856
all 12857
= 1036 540
imp 12859 89
all 12860
imp 12861 89
imp 12862 89
imp 538 12863
imp 12864 89
= 1036 692
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 691 12870
imp 12871 89
imp 12872 104
imp 12865 12873
all 12874
all 12875
all 12876
spec 705 446 2959
spec 12877 127 12878
spec 12858 17 12879
spec 12827 1 12880
spec 12797 5 12881
imp 12768 12795
imp 1550 12883
imp 758 12235
all 12885
spec 12886 17 2959
spec 12884 1 12887
mp 1855 12888 2959
mp 12722 12889 2959
mp 11334 12882 12890
mp 11503 12891 2959
subst 12768 1 5 12892 2959
mp 12753 2959 12893
intro 12894
gen 12895
mp 12724 12741 12896
intro 12897
dne 12898
intro 12899
intro 12900
intro 12901
gen 12902
gen 12903
gen 12904
gen 12905
gen 12906
gen 12907
gen 12908
mp 832 12707 12909
intro 12910
imp 445 365
imp 326 12912
all 12913
+ 446 17
+ 12915 1
= 12916 5
imp 12917 89
all 12918
imp 12919 89
imp 12920 89
imp 12914 12921
imp 12922 89
imp 12923 89
imp 326 12924
imp 12925 89
imp 12926 89
all 12927
+ 1312 1
= 12929 5
imp 12930 89
all 12931
imp 12932 89
imp 12933 89
imp 368 12934
imp 12935 89
imp 12936 89
imp 326 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
spec 378 113 2959
spec 12942 5 12943
imp 807 277
imp 948 12945
all 12946
all 12947
imp 12948 89
imp 1004 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
imp 12954 89
all 12955
imp 12956 89
imp 774 725
imp 758 12958
all 12959
all 12960
imp 12961 89
all 12962
imp 3355 365
imp 326 12964
all 12965
= 1030 5
imp 12967 89
all 12968
imp 12969 89
imp 807 725
imp 948 12971
all 12972
all 12973
imp 12974 89
all 12975
imp 12976 89
imp 12970 12977
imp 12966 12978
imp 326 12979
imp 12234 725
imp 589 12981
all 12982
all 12983
imp 12984 89
all 12985
imp 12986 89
imp 9531 12987
imp 368 12988
imp 326 12989
all 12990
= 1179 599
imp 12992 89
all 12993
imp 12994 89
imp 12995 89
imp 596 12996
imp 12997 89
imp 12998 725
imp 589 12999
all 13000
all 13001
imp 13002 89
all 13003
imp 13004 89
imp 11381 13005
imp 368 13006
imp 326 13007
all 13008
all 13009
spec 738 127 2959
spec 13010 112 13011
spec 12991 17 13012
spec 12980 1 13013
mp 326 13014 2959
mp 12914 13015 2959
= 3346 12915
imp 13017 89
all 13018
imp 13019 89
= 1030 1312
imp 13021 89
all 13022
imp 13023 89
imp 12933 12970
imp 13024 13025
= 2264 17
imp 13027 89
all 13028
imp 13029 89
imp 108 9531
imp 13030 13031
all 13032
spec 125 127 2959
spec 13033 6683 13034
spec 13026 1 13035
= 6683 6683
spec 13018 5 2959
refl 6683
law 13039
mp 13037 13038 13040
intro 13041
mp 13020 13036 13042
mp 12920 13043 2959
mp 3350 13016 13044
imp 12234 277
imp 1116 13046
all 13047
all 13048
imp 13049 89
imp 4981 13050
imp 13051 89
imp 13052 89
all 13053
imp 13054 89
imp 13055 89
all 13056
imp 13057 89
= 637 11787
imp 13059 89
all 13060
imp 13061 89
* 1 11787
+ 13063 127
= 5 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13062 13069
imp 13070 89
= 127 11889
imp 13072 89
all 13073
imp 13074 89
imp 13075 89
imp 11887 13076
imp 13077 89
= 112 11889
imp 13079 89
all 13080
imp 13081 89
imp 13082 89
imp 11887 13083
imp 13084 89
imp 13078 13085
imp 948 13086
all 13087
all 13088
imp 13089 89
imp 13071 13090
imp 13091 89
imp 13092 89
all 13093
imp 3355 494
imp 326 13095
all 13096
= 8 590
imp 13098 89
all 13099
imp 13100 89
imp 13101 575
imp 326 13102
all 13103
* 848 127
s 13105
= 169 13106
imp 13107 89
all 13108
imp 13109 89
* 1 13106
+ 13111 17
= 5 13112
imp 13113 89
all 13114
imp 13115 89
imp 13116 89
imp 13110 13117
imp 13118 89
= 446 599
imp 13120 89
all 13121
imp 13122 89
imp 13123 89
imp 596 13124
imp 13125 89
imp 13126 613
imp 1116 13127
all 13128
all 13129
imp 13130 89
imp 13119 13131
imp 13132 89
imp 13133 89
all 13134
imp 13135 89
imp 361 13136
imp 13104 13137
imp 571 13138
imp 361 450
imp 326 13140
all 13141
= 5 11496
imp 13143 89
all 13144
imp 13145 89
imp 13146 89
imp 11495 13147
imp 13148 89
= 590 767
imp 13150 89
all 13151
imp 13152 89
imp 13153 89
imp 764 13154
imp 13155 89
= 112 767
imp 13157 89
all 13158
imp 13159 89
imp 13160 89
imp 764 13161
imp 13162 89
imp 13156 13163
imp 589 13164
all 13165
all 13166
imp 13167 89
imp 13149 13168
imp 13169 89
imp 13170 89
all 13171
imp 13172 89
imp 445 13173
imp 13142 13174
imp 441 13175
all 13176
spec 629 1 2959
spec 628 5 13178
spec 13177 112 13179
spec 13139 17 13180
mp 322 13181 2959
mp 13097 13182 2959
= 12929 17
imp 13184 89
all 13185
imp 13186 89
= 113 1312
imp 13188 89
all 13189
imp 13190 89
= 128 4081
imp 13192 89
all 13193
imp 13194 89
+ 4081 1
= 13196 5
imp 13197 89
all 13198
imp 13199 89
imp 13200 710
imp 13195 13201
= 3346 17
imp 13203 89
all 13204
imp 13205 89
imp 108 3350
imp 13206 13207
all 13208
spec 125 17 2959
spec 13209 12915 13210
spec 13202 5 13211
+ 17 446
= 13213 12915
spec 13189 446 2959
= 113 3329
spec 15 17 2959
spec 13216 446 13217
mp 13214 13215 13218
intro 13219
mp 13191 13212 13220
mp 13187 13221 2959
mp 117 13183 13222
= 2045 1706
imp 13224 89
all 13225
imp 13226 89
+ 1711 590
= 17 13228
imp 13229 89
all 13230
imp 13231 89
imp 13232 89
imp 13227 13233
imp 13234 89
imp 12257 277
imp 1701 13236
all 13237
all 13238
imp 13239 89
imp 13235 13240
imp 13241 89
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
all 13246
imp 13247 89
spec 13246 1 2959
imp 807 13085
imp 948 13250
all 13251
all 13252
imp 13253 89
imp 13071 13254
imp 13255 89
spec 13053 17 2959
mp 13071 2959 2959
= 446 12166
imp 13259 89
all 13260
imp 13261 89
imp 13262 89
imp 12164 13263
imp 13264 89
= 127 12166
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 12164 13270
imp 13271 89
imp 13265 13272
imp 3863 13273
= 446 767
imp 13275 89
all 13276
imp 13277 89
imp 13278 89
imp 764 13279
imp 13280 89
imp 13156 13281
imp 1701 13282
all 13283
spec 13284 5 2959
spec 13274 1 13285
mp 948 13286 2959
* 380 798
s 13288
= 7 13289
imp 13290 89
all 13291
imp 13292 89
* 1 13289
+ 13294 5
= 1036 13295
imp 13296 89
all 13297
imp 13298 89
imp 13299 89
imp 13293 13300
imp 13301 89
imp 13302 13265
imp 3863 13303
imp 12257 13156
imp 1701 13305
all 13306
spec 13307 5 2959
spec 13304 1 13308
mp 948 13309 2959
mp 807 13310 2959
mp 13078 13287 13311
intro 13312
intro 13313
gen 13314
gen 13315
mp 13253 13258 13316
intro 13317
mp 13256 13257 13318
intro 13319
mp 13055 13249 13320
intro 13321
intro 13322
mp 13089 2959 2959
intro 13324
intro 13325
mp 13091 2959 13326
intro 13327
dne 13328
mp 13089 13323 13329
intro 13330
intro 13258
intro 13332
mp 13091 2959 13333
intro 13334
dne 13335
mp 13071 13331 13336
intro 13337
mp 13092 13338 2959
mp 13248 2959 13339
intro 13340
gen 13341
mp 13094 13223 13342
intro 13343
dne 13344
mp 13058 2959 13345
intro 13346
gen 13347
mp 12963 13045 13348
intro 13349
dne 13350
intro 13351
mp 12920 2959 2959
intro 13353
intro 13354
mp 12922 2959 13355
intro 13356
dne 13357
mp 12920 13352 13358
intro 13359
mp 12914 2959 2959
intro 13361
intro 13362
mp 12922 2959 13363
intro 13364
dne 13365
mp 12914 13360 13366
intro 13367
mp 12923 2959 2959
intro 13369
intro 13370
mp 12925 2959 13371
intro 13372
dne 13373
mp 12923 13368 13374
intro 13375
mp 326 2959 2959
intro 13377
intro 13378
mp 12925 2959 13379
intro 13380
dne 13381
mp 326 13376 13382
intro 13383
mp 12926 13384 2959
mp 12957 2959 13385
intro 13386
gen 13387
mp 12928 12944 13388
intro 13389
dne 13390
gen 13391
gen 13392
gen 13393
gen 13394
mp 791 12911 13395
intro 13396
= 169 127
imp 13398 89
all 13399
imp 13400 89
imp 774 13085
imp 13401 13402
all 13403
all 13404
imp 13405 89
all 13406
imp 13407 89
imp 361 13408
all 13409
spec 13409 5 2959
spec 92 5 2959
mp 4931 13411 13412
intro 13413
= 169 636
imp 13415 89
all 13416
imp 13417 89
imp 13418 13402
all 13419
all 13420
imp 13421 89
all 13422
imp 13423 89
imp 501 13424
imp 13409 13425
all 13426
= 2 17
imp 13428 89
all 13429
imp 13430 89
imp 262 726
all 13432
all 13433
imp 13434 89
all 13435
imp 13436 89
imp 13431 13437
ind 13409
= 0 270
imp 13440 89
all 13441
imp 13442 89
imp 13443 89
imp 268 13444
imp 13445 89
imp 11896 13446
imp 262 13447
all 13448
all 13449
spec 13435 0 2959
= 740 0
imp 13452 89
all 13453
imp 13454 89
imp 97 3283
imp 13455 13456
spec 4909 0 4910
spec 13457 5 13458
mp 262 13459 2959
spec 97 5 2959
mp 13431 13460 13461
mp 4899 4900 13462
intro 13463
dne 13464
intro 13465
intro 13466
gen 13467
gen 13468
mp 13450 13451 13469
intro 13470
intro 13471
mp 13438 13439 13472
mp 361 2959 2959
= 169 638
imp 13475 89
all 13476
imp 13477 89
imp 807 613
imp 13478 13479
all 13480
all 13481
imp 13482 89
all 13483
imp 13484 89
imp 12173 89
all 13486
imp 774 89
all 13488
imp 13489 89
= 798 270
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 268 13495
imp 13496 89
imp 13497 89
all 13498
imp 13499 89
all 13500
spec 417 446 2959
spec 13501 127 13502
spec 13490 5 13503
imp 12234 13163
imp 852 13505
all 13506
all 13507
imp 13508 89
all 13509
imp 13510 89
* 636 446
s 13512
= 169 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 17
= 5 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
imp 13281 13163
imp 758 13527
all 13528
all 13529
imp 13530 89
imp 13526 13531
imp 13532 89
imp 13533 89
all 13534
= 313 446
imp 13536 89
all 13537
imp 13538 89
= 59 590
imp 13540 89
all 13541
imp 13542 89
imp 3355 13543
imp 326 13544
all 13545
* 638 590
s 13547
= 169 13548
imp 13549 89
all 13550
imp 13551 89
* 1 13548
+ 13553 17
= 5 13554
imp 13555 89
all 13556
imp 13557 89
imp 13558 89
imp 13552 13559
imp 13560 89
= 590 800
imp 13562 89
all 13563
imp 13564 89
imp 13565 89
imp 797 13566
imp 13567 89
= 112 800
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 797 13573
imp 13574 89
imp 13568 13575
imp 948 13576
all 13577
all 13578
imp 13579 89
imp 13561 13580
imp 13581 89
imp 13582 89
all 13583
imp 13584 89
imp 3355 13585
imp 13546 13586
imp 13539 13587
= 313 590
imp 13589 89
all 13590
imp 13591 89
= 59 597
imp 13593 89
all 13594
imp 13595 89
imp 361 13596
imp 326 13597
all 13598
= 5 12746
imp 13600 89
all 13601
imp 13602 89
imp 13603 89
imp 12745 13604
imp 13605 89
= 597 12227
imp 13607 89
all 13608
imp 13609 89
imp 13610 89
imp 12225 13611
imp 13612 89
= 112 12227
imp 13614 89
all 13615
imp 13616 89
imp 13617 89
imp 12225 13618
imp 13619 89
imp 13613 13620
imp 589 13621
all 13622
all 13623
imp 13624 89
imp 13606 13625
imp 13626 89
imp 13627 89
all 13628
imp 13629 89
imp 13101 13630
imp 13599 13631
imp 13592 13632
all 13633
= 765 599
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 596 13639
imp 13640 89
imp 13641 613
imp 589 13642
all 13643
all 13644
imp 13645 89
imp 585 13646
imp 13647 89
imp 13648 89
all 13649
imp 13650 89
imp 361 13651
imp 578 13652
imp 571 13653
all 13654
all 13655
spec 629 5 2959
spec 13656 112 13657
spec 13634 17 13658
spec 13588 1 13659
mp 441 13660 2959
= 8 597
imp 13662 89
all 13663
imp 13664 89
imp 13665 13543
imp 326 13666
spec 13667 1 2959
mp 326 13668 2959
= 128 590
imp 13670 89
all 13671
imp 13672 89
= 25 446
imp 13674 89
all 13675
imp 13676 89
imp 3350 108
imp 13677 13678
spec 125 1 2959
spec 124 112 13680
spec 13679 446 13681
mp 445 13682 2959
mp 13673 13683 2959
mp 13101 13669 13684
intro 13685
intro 13686
gen 13687
mp 453 13661 13688
= 2264 127
imp 13690 89
all 13691
imp 13692 89
imp 11381 108
imp 12374 13694
spec 124 590 13680
spec 13695 112 13696
* 636 597
s 13698
= 7 13699
imp 13700 89
all 13701
imp 13702 89
* 1 13699
+ 13704 5
= 765 13705
imp 13706 89
all 13707
imp 13708 89
imp 13709 89
imp 13703 13710
imp 13711 89
= 8 765
imp 13713 89
all 13714
imp 13715 89
imp 13712 13716
= 8 798
imp 13718 89
all 13719
imp 13720 89
imp 807 13721
all 13722
= 8 1036
imp 13724 89
all 13725
imp 13726 89
imp 12734 13727
all 13728
all 13729
spec 634 590 2959
spec 13730 446 13731
spec 13723 17 13732
spec 13717 1 13733
mp 12173 13734 2959
mp 13665 13697 13735
mp 13693 13736 2959
mp 445 13689 13737
imp 12257 13575
imp 10819 13739
all 13740
all 13741
imp 13742 89
all 13743
imp 13744 89
spec 13743 1 2959
= 5 446
imp 13747 89
= 740 597
imp 13749 89
all 13750
imp 13751 89
= 590 12847
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 12846 13757
imp 13758 89
= 127 12847
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 12846 13764
imp 13765 89
imp 13759 13766
imp 13752 13767
= 446 12227
imp 13769 89
all 13770
imp 13771 89
imp 13772 89
imp 12225 13773
imp 13774 89
imp 13613 13775
imp 1116 13776
all 13777
spec 13778 5 2959
spec 13768 1 13779
mp 758 13780 2959
* 380 1036
s 13782
= 7 13783
imp 13784 89
all 13785
imp 13786 89
* 1 13783
+ 13788 5
= 1179 13789
imp 13790 89
all 13791
imp 13792 89
imp 13793 89
imp 13787 13794
imp 13795 89
imp 13796 13759
imp 13752 13797
imp 12281 13613
imp 1116 13799
all 13800
spec 13801 5 2959
spec 13798 1 13802
mp 758 13803 2959
mp 12234 13804 2959
mp 13281 13781 13805
intro 13806
spec 12377 446 12378
spec 12384 446 12385
mp 852 13809 2959
mp 4697 13808 13810
mp 13748 13811 2959
mp 758 13807 13812
mp 13163 2959 13813
intro 13814
* 6 765
s 13816
= 169 13817
imp 13818 89
all 13819
imp 13820 89
* 1 13817
+ 13822 17
= 127 13823
imp 13824 89
all 13825
imp 13826 89
imp 13827 89
imp 13821 13828
imp 13829 89
subst 4414 5 446 2959 4684
* 848 798
s 13832
= 7 13833
imp 13834 89
all 13835
imp 13836 89
* 1 13833
+ 13838 5
= 1036 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
imp 13837 13844
imp 13845 89
* 1022 765
s 13847
= 7 13848
imp 13849 89
all 13850
imp 13851 89
* 1 13848
+ 13853 5
= 127 13854
imp 13855 89
all 13856
imp 13857 89
imp 13858 89
imp 13852 13859
imp 13860 89
= 637 13833
imp 13862 89
all 13863
imp 13864 89
+ 13838 127
= 1036 13866
imp 13867 89
all 13868
imp 13869 89
imp 13870 89
imp 13865 13871
imp 13872 89
* 1022 1036
s 13874
= 1046 13875
imp 13876 89
all 13877
imp 13878 89
* 1 13875
+ 13880 446
= 1179 13881
imp 13882 89
all 13883
imp 13884 89
imp 13885 89
imp 13879 13886
imp 13887 89
= 7 13875
imp 13889 89
all 13890
imp 13891 89
+ 13880 5
= 1179 13893
imp 13894 89
all 13895
imp 13896 89
imp 13897 89
imp 13892 13898
imp 13899 89
imp 13900 9798
imp 13888 13901
* 1222 1179
s 13903
= 169 13904
imp 13905 89
all 13906
imp 13907 89
* 1 13904
+ 13909 17
= 1084 13910
imp 13911 89
all 13912
imp 13913 89
imp 13914 89
imp 13908 13915
imp 13916 89
= 7 13904
imp 13918 89
all 13919
imp 13920 89
+ 13909 5
= 1084 13922
imp 13923 89
all 13924
imp 13925 89
imp 13926 89
imp 13921 13927
imp 13928 89
imp 13929 104
imp 13917 13930
all 13931
* 380 1084
s 13933
= 169 13934
imp 13935 89
all 13936
imp 13937 89
* 1 13934
+ 13939 17
= 1047 13940
imp 13941 89
all 13942
imp 13943 89
imp 13944 89
imp 13938 13945
imp 13946 89
= 7 13934
imp 13948 89
all 13949
imp 13950 89
+ 13939 5
= 1047 13952
imp 13953 89
all 13954
imp 13955 89
imp 13956 89
imp 13951 13957
imp 13958 89
imp 13959 104
imp 13947 13960
all 13961
all 13962
= 1076 540
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 538 13968
imp 13969 89
= 1076 692
imp 13971 89
all 13972
imp 13973 89
imp 13974 89
imp 691 13975
imp 13976 89
imp 13977 104
imp 13970 13978
all 13979
all 13980
all 13981
spec 705 798 2959
spec 13982 765 13983
spec 13963 446 13984
spec 13932 112 13985
spec 13902 1 13986
mp 13873 13987 2959
mp 13846 13988 2959
subst 13861 112 1 13989 2959
intro 13990
* 6 1036
s 13992
= 169 13993
imp 13994 89
all 13995
imp 13996 89
* 1 13993
+ 13998 17
= 1179 13999
imp 14000 89
all 14001
imp 14002 89
imp 14003 89
imp 13997 14004
imp 14005 89
subst 10505 446 5 13831 10566
subst 14006 5 446 14007 2959
mp 13846 13991 14008
subst 13830 446 5 13831 14009
mp 13163 2959 14010
intro 14011
mp 13748 13815 14012
intro 14013
dne 14014
intro 14015
intro 14016
gen 14017
gen 14018
mp 13508 13746 14019
intro 14020
intro 14021
mp 13530 2959 2959
intro 14023
intro 14024
mp 13532 2959 14025
intro 14026
dne 14027
mp 13530 14022 14028
intro 14029
mp 13526 2959 2959
intro 14031
intro 14032
mp 13532 2959 14033
intro 14034
dne 14035
mp 13526 14030 14036
intro 14037
mp 13533 14038 2959
mp 13745 2959 14039
intro 14040
gen 14041
mp 13535 13738 14042
intro 14043
dne 14044
mp 13511 2959 14045
intro 14046
gen 14047
mp 13487 13504 14048
intro 14049
dne 14050
mp 13485 2959 14051
intro 14052
gen 14053
mp 13407 13474 14054
intro 14055
dne 14056
intro 14057
= 25 168
imp 14059 89
all 14060
imp 14061 89
imp 186 108
imp 14062 14063
spec 124 193 13680
spec 14064 17 14065
spec 102 1 2959
mp 102 14066 14067
mp 501 14068 2959
mp 361 14058 14069
intro 14070
intro 14071
gen 14072
mp 13427 13473 14073
mp 13410 13414 14074
intro 14075
intro 14076
intro 14077
gen 14078
gen 14079
gen 14080
gen 14081
mp 739 13397 14082
intro 14083
+ 548 5
= 14085 446
imp 14086 89
all 14087
imp 14088 89
imp 14089 89
imp 691 14090
imp 14091 89
+ 548 17
= 14093 446
imp 14094 89
all 14095
imp 14096 89
imp 14097 89
imp 538 14098
imp 14099 89
= 740 13513
imp 14101 89
all 14102
imp 14103 89
* 13513 1
+ 14105 112
= 14106 590
imp 14107 89
all 14108
imp 14109 89
imp 14110 89
imp 14104 14111
imp 14112 89
= 7 13513
imp 14114 89
all 14115
imp 14116 89
+ 14105 5
= 14118 590
imp 14119 89
all 14120
imp 14121 89
imp 14122 89
imp 14117 14123
imp 14124 89
imp 14125 3224
imp 14113 14126
* 13548 1
+ 14128 17
= 14129 597
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 13552 14134
imp 14135 89
= 7 13548
imp 14137 89
all 14138
imp 14139 89
+ 14128 5
= 14141 597
imp 14142 89
all 14143
imp 14144 89
imp 14145 89
imp 14140 14146
imp 14147 89
imp 14148 104
imp 14136 14149
all 14150
= 662 765
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 661 14156
imp 14157 89
= 386 765
imp 14159 89
all 14160
imp 14161 89
imp 14162 89
imp 384 14163
imp 14164 89
imp 14165 104
imp 14158 14166
all 14167
all 14168
spec 681 127 2959
spec 14169 263 14170
spec 14151 5 14171
spec 14127 1 14172
+ 13518 5
= 590 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 14117 14179
imp 14180 89
imp 14181 14125
* 592 1
+ 14183 5
= 14184 597
imp 14185 89
all 14186
imp 14187 89
imp 14188 89
imp 596 14189
imp 14190 89
imp 606 14191
all 14192
= 765 270
imp 14194 89
all 14195
imp 14196 89
imp 14197 89
imp 268 14198
imp 14199 89
= 400 765
imp 14201 89
all 14202
imp 14203 89
imp 14204 89
imp 268 14205
imp 14206 89
imp 14200 14207
all 14208
all 14209
spec 686 127 2959
spec 14210 112 14211
spec 14193 17 14212
spec 14182 5 14213
mp 547 14214 2959
mp 14100 14173 14215
spec 14182 1 14213
mp 699 14217 2959
mp 14092 14216 14218
intro 14219
intro 14220
gen 14221
gen 14222
gen 14223
gen 14224
gen 14225
mp 706 14084 14226
intro 14227
mp 268 2959 2959
intro 14229
intro 14230
mp 276 2959 14231
intro 14232
dne 14233
mp 268 2959 14234
mp 274 2959 2959
intro 14236
intro 14237
mp 276 2959 14238
intro 14239
dne 14240
spec 14095 1 2959
* 506 5
+ 14243 17
= 14244 1
subst 10570 127 270 2959 10708
= 14244 42
= 548 539
spec 66 264 2959
spec 14248 1 14249
refl 400
law 14251
subst 14247 399 269 14250 14252
subst 14245 270 127 14246 14253
mp 401 14242 14254
intro 14255
mp 14097 2959 14256
intro 14257
gen 14258
mp 273 14241 14259
intro 14260
dne 14261
mp 404 14235 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
gen 14268
mp 687 14228 14269
intro 14270
imp 648 89
all 14272
+ 643 17
= 644 14274
= 3130 3329
imp 14276 9733
spec 10692 17 10693
spec 14277 643 14278
+ 6506 127
= 14280 1
+ 5355 112
+ 6506 112
= 14282 14283
imp 361 3224
imp 121 14285
spec 214 5 2959
spec 14286 1 14287
= 740 638
imp 14289 89
all 14290
imp 14291 89
+ 952 112
= 14293 590
+ 5355 127
= 14295 590
imp 14296 204
imp 14294 14297
imp 2043 14298
+ 1120 127
= 14300 597
+ 7382 446
= 14302 597
imp 14303 204
imp 14301 14304
imp 2328 14305
all 14306
+ 1705 446
= 14308 765
+ 6766 17
= 14310 765
imp 14311 204
imp 14309 14312
imp 2566 14313
all 14314
all 14315
+ 1223 112
= 14317 798
* 1222 1
+ 14319 17
= 14320 798
imp 14321 204
imp 14318 14322
imp 4321 14323
all 14324
all 14325
all 14326
= 644 1036
= 647 1036
imp 14329 204
imp 14328 14330
imp 642 14331
all 14332
all 14333
all 14334
all 14335
spec 656 446 2959
spec 14336 127 14337
spec 14327 17 14338
spec 14316 112 14339
spec 14307 1 14340
spec 14299 5 14341
mp 14292 14342 2959
mp 648 14343 2959
mp 645 14344 2959
mp 108 14288 14345
= 14280 590
= 14282 590
imp 14348 361
imp 14347 14349
imp 3415 14350
+ 1120 446
= 14352 597
+ 7382 127
= 14354 597
imp 14355 204
imp 14353 14356
imp 3502 14357
all 14358
+ 1705 590
= 14360 765
imp 14361 14312
imp 4194 14362
all 14363
all 14364
spec 14327 112 14338
spec 14365 17 14366
spec 14359 5 14367
spec 14351 1 14368
mp 642 14369 2959
mp 645 14370 2959
mp 648 14371 2959
mp 204 14346 14372
subst 4414 5 1 14373 4684
subst 3375 1 5 14374 3384
refl 14274
law 14376
subst 14284 5 1 14375 14377
= 1 14293
refl 647
law 14380
subst 14379 647 446 2959 14381
subst 10554 647 14274 14378 14382
subst 14281 446 14274 14383 2959
mp 14275 14279 14384
mp 3939 2959 14385
intro 14386
gen 14387
mp 14273 2959 14388
intro 14389
dne 14390
mp 37 2959 14391
intro 14392
gen 14393
mp 665 2959 14394
intro 14395
dne 14396
intro 14397
mp 673 2959 2959
intro 14399
intro 14400
mp 675 2959 14401
intro 14402
dne 14403
mp 673 14398 14404
intro 14405
mp 384 2959 2959
intro 14407
intro 14408
mp 675 2959 14409
intro 14410
dne 14411
mp 384 14406 14412
intro 14413
mp 676 14414 2959
intro 14415
mp 666 2959 2959
intro 14417
intro 14418
mp 668 2959 14419
intro 14420
dne 14421
mp 666 14416 14422
intro 14423
mp 661 2959 2959
intro 14425
intro 14426
mp 668 2959 14427
intro 14428
dne 14429
mp 661 14424 14430
intro 14431
mp 669 14432 2959
intro 14433
intro 14434
gen 14435
gen 14436
gen 14437
gen 14438
mp 682 14271 14439
intro 14440
s 14280
+ 14442 1
= 14443 14280
imp 14444 89
all 14445
imp 14446 89
spec 181 644 2959
+ 14293 1
= 14449 14280
imp 14450 89
all 14451
imp 14452 89
= 14443 14293
imp 14454 89
all 14455
imp 14456 89
+ 6509 446
s 14458
+ 14459 1
+ 6505 127
= 14460 14461
imp 14462 89
all 14463
imp 14464 89
+ 14461 1
= 14466 5
imp 14467 89
all 14468
imp 14469 89
= 14460 5
imp 14471 89
all 14472
imp 14473 89
imp 14470 14474
imp 14465 14475
* 1022 127
+ 14477 590
s 14478
+ 14479 1
= 14480 17
imp 14481 89
all 14482
imp 14483 89
= 14480 5
imp 14485 89
all 14486
imp 14487 89
imp 108 14488
imp 14484 14489
all 14490
s 644
spec 125 14492 2959
spec 14491 647 14493
spec 14476 644 14494
+ 6506 638
+ 14496 1
= 14497 14293
imp 14498 89
all 14499
imp 14500 89
= 14443 14496
imp 14502 89
all 14503
imp 14504 89
+ 6509 848
= 14460 14506
imp 14507 89
all 14508
imp 14509 89
+ 14506 1
= 14511 5
imp 14512 89
all 14513
imp 14514 89
imp 14515 14474
imp 14510 14516
+ 643 636
spec 14491 14518 14493
spec 14517 647 14519
+ 6506 636
+ 14521 1
= 14522 14496
imp 14523 89
all 14524
imp 14525 89
= 14443 14521
imp 14527 89
all 14528
imp 14529 89
+ 6509 638
= 14460 14531
imp 14532 89
all 14533
imp 14534 89
+ 14531 1
= 14536 5
imp 14537 89
all 14538
imp 14539 89
imp 14540 14474
imp 14535 14541
+ 643 380
spec 14491 14543 14493
spec 14542 14518 14544
= 14492 14543
= 14442 1
imp 14547 14474
spec 110 14492 2959
spec 14548 14543 14549
= 1 14521
addS 643 112
law 14552
refl 14543
law 14554
subst 14551 14543 14492 14553 14555
mp 14546 14550 14556
mp 14530 14545 14557
+ 6506 1
= 14559 6506
imp 14560 89
all 14561
imp 14562 89
+ 6509 1
= 14564 6509
imp 14565 89
all 14566
imp 14567 89
+ 6509 5
= 14536 14569
imp 14570 89
all 14571
imp 14572 89
imp 3955 14573
imp 14568 14574
+ 14477 1
= 14576 14477
imp 14577 89
all 14578
imp 14579 89
+ 14477 17
+ 14581 1
+ 14477 5
= 14582 14583
imp 14584 89
all 14585
imp 14586 89
imp 108 14587
imp 14580 14588
all 14589
+ 12549 1
= 14591 112
imp 14592 89
all 14593
imp 14594 89
+ 12549 17
+ 14596 1
= 14597 135
imp 14598 89
all 14599
imp 14600 89
imp 108 14601
imp 14595 14602
all 14603
all 14604
spec 144 643 2959
spec 14605 643 14606
spec 14590 380 14607
spec 14575 636 14608
spec 92 643 2959
mp 14563 14609 14610
mp 642 14611 2959
mp 14526 14558 14612
mp 14505 14520 14613
+ 952 1
= 14615 14293
imp 14616 89
all 14617
imp 14618 89
= 14497 952
imp 14620 89
all 14621
imp 14622 89
= 14511 6505
imp 14624 89
all 14625
imp 14626 89
+ 6505 1
= 14628 5
imp 14629 89
all 14630
imp 14631 89
imp 14632 14515
imp 14627 14633
+ 14477 1022
+ 14635 1
= 14636 17
imp 14637 89
all 14638
imp 14639 89
= 14636 5
imp 14641 89
all 14642
imp 14643 89
imp 108 14644
imp 14640 14645
all 14646
spec 125 14518 2959
spec 14647 646 14648
spec 14634 647 14649
* 638 168
+ 14651 1
= 14652 952
imp 14653 89
all 14654
imp 14655 89
= 14497 14651
imp 14657 89
all 14658
imp 14659 89
* 848 380
= 14511 14661
imp 14662 89
all 14663
imp 14664 89
+ 14661 1
= 14666 5
imp 14667 89
all 14668
imp 14669 89
imp 14670 14515
imp 14665 14671
* 636 6
spec 14647 14673 14648
spec 14672 646 14674
= 14518 14673
= 14496 1
imp 14677 14515
spec 110 14518 2959
spec 14678 14673 14679
= 1 14651
mulS 636 5
law 14682
refl 14673
law 14684
subst 14681 14673 14518 14683 14685
mp 14676 14680 14686
mp 14660 14675 14687
= 14666 1120
imp 14689 89
all 14690
imp 14691 89
imp 3283 14692
imp 11540 14693
= 1023 1022
imp 14695 89
all 14696
imp 14697 89
+ 5358 1
= 14699 1705
imp 14700 89
all 14701
imp 14702 89
imp 108 14703
imp 14698 14704
all 14705
* 1222 17
+ 14707 1
= 14708 148
imp 14709 89
all 14710
imp 14711 89
imp 108 14712
imp 3827 14713
all 14714
all 14715
spec 157 636 2959
spec 14716 636 14717
spec 14706 6 14718
spec 14694 1 14719
mp 11536 14720 11574
mp 186 14721 2959
mp 14656 14688 14722
mp 14623 14650 14723
= 647 647
spec 14617 17 2959
mp 14725 14726 14381
intro 14727
mp 14619 14724 14728
mp 14501 14614 14729
mp 14457 14495 14730
= 647 644
= 14293 1
imp 14733 14470
spec 110 647 2959
spec 14734 644 14735
= 1 14280
refl 644
law 14738
subst 14737 644 446 2959 14739
subst 14733 446 644 14740 2959
mp 14732 14736 14741
mp 14453 14731 14742
mp 14447 14448 14743
intro 14744
imp 204 89
spec 236 1 2959
spec 235 5 14747
mp 14746 14748 2959
mp 186 14745 14749
intro 14750
dne 14751
intro 14752
intro 14753
intro 14754
gen 14755
gen 14756
gen 14757
gen 14758
gen 14759
gen 14760
mp 657 14441 14761
intro 14762
+ 5 269
= 14764 127
spec 13675 269 2959
* 5 506
+ 17 14767
= 14768 1
= 25 42
spec 15 5 2959
spec 14770 269 14771
subst 14769 270 127 14246 14772
mp 14765 14766 14773
intro 14774
mp 13677 2959 14775
intro 14776
gen 14777
mp 273 14241 14778
intro 14779
dne 14780
intro 14781
gen 14782
gen 14783
gen 14784
gen 14785
mp 635 14763 14786
intro 14787
* 6 446
s 14789
* 14790 1
* 13513 17
s 14792
= 14791 14793
imp 14794 89
all 14795
imp 14796 89
imp 4655 14797
all 14798
imp 14799 89
all 14800
imp 204 450
imp 326 14802
all 14803
* 6 590
s 14805
* 14806 1
* 12160 17
s 14808
= 14807 14809
imp 14810 89
all 14811
imp 14812 89
imp 501 14813
all 14814
imp 14815 89
all 14816
imp 14817 89
imp 14804 14818
imp 441 14819
spec 520 17 2959
spec 14820 5 14821
mp 571 14822 2959
mp 578 14823 2959
+ 13518 112
= 5 14825
imp 14826 89
all 14827
imp 14828 89
imp 14829 89
imp 14104 14830
imp 14831 89
imp 774 13163
imp 758 14833
all 14834
all 14835
imp 14836 89
imp 14832 14837
imp 14838 89
imp 14839 89
all 14840
imp 14841 89
s 14243
* 505 446
+ 14844 17
* 14843 14845
+ 446 14846
= 14847 540
imp 14848 89
all 14849
imp 14850 89
imp 14851 89
imp 538 14852
imp 14853 89
* 13548 112
s 14855
* 13547 597
+ 14857 127
* 14856 14858
+ 597 14859
= 14860 599
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 596 14865
imp 14866 89
imp 606 14867
imp 589 14868
all 14869
all 14870
imp 14871 89
imp 14854 14872
imp 14873 89
s 399
* 263 127
+ 14876 5
* 14875 14877
+ 127 14878
spec 14840 14879 2959
= 25 505
imp 14881 89
all 14882
imp 14883 89
imp 121 12383
spec 175 5 2959
spec 14885 263 14886
= 128 505
imp 14888 89
all 14889
imp 14890 89
= 25 127
imp 14892 89
all 14893
imp 14894 89
= 113 446
imp 14896 89
all 14897
imp 14898 89
imp 3350 121
imp 14899 14900
= 128 17
imp 14902 89
all 14903
imp 14904 89
imp 108 710
imp 14905 14906
all 14907
spec 125 5 2959
spec 14908 112 14909
spec 14901 263 14910
mp 14895 14911 2959
+ 12059 1
= 14913 505
imp 14914 89
all 14915
imp 14916 89
= 128 12059
imp 14918 89
all 14919
imp 14920 89
* 51 446
= 3346 14922
imp 14923 89
all 14924
imp 14925 89
+ 14922 1
= 14927 5
imp 14928 89
all 14929
imp 14930 89
imp 14931 3350
imp 14926 14932
= 1030 17
imp 14934 89
all 14935
imp 14936 89
imp 108 12970
imp 14937 14938
all 14939
spec 125 112 2959
spec 14940 6536 14941
spec 14933 263 14942
= 112 6536
imp 9798 3350
spec 110 112 2959
spec 14945 6536 14946
= 1 12059
spec 56 112 2959
refl 6536
law 14950
subst 14948 6536 112 14949 14951
mp 14944 14947 14952
mp 14921 14943 14953
= 14927 643
imp 14955 89
all 14956
imp 14957 89
imp 3350 14958
imp 11142 14959
= 313 638
imp 14961 89
all 14962
imp 14963 89
+ 6533 1
= 14965 952
imp 14966 89
all 14967
imp 14968 89
imp 108 14969
imp 14964 14970
all 14971
= 14965 148
imp 14973 89
all 14974
imp 14975 89
imp 108 14976
imp 571 14977
all 14978
all 14979
spec 157 51 2959
spec 14980 168 14981
spec 14972 112 14982
spec 14960 112 14983
mp 11138 14984 11151
spec 92 112 2959
mp 4479 14985 14986
mp 14917 14954 14987
mp 14891 14912 14988
mp 14884 14887 14989
mp 538 2959 14990
* 1 14877
+ 14992 127
* 14993 264
+ 14994 5
= 14879 14995
spec 14849 14993 2959
s 548
* 14998 14845
+ 446 14999
* 1 14845
+ 15001 446
* 15002 506
+ 15003 17
= 15000 15004
s 14105
* 13512 590
+ 15007 5
* 15006 15008
+ 590 15009
* 1 15008
+ 15011 590
* 15012 13513
+ 15013 5
= 15010 15014
all 15015
s 14128
* 13547 17
+ 15018 5
* 15017 15019
+ 17 15020
* 1 15019
+ 15022 17
* 15023 13548
+ 15024 5
= 15021 15025
all 15026
all 15027
spec 533 263 2959
spec 15028 127 15029
spec 15016 5 15030
spec 15005 1 15031
mp 14996 14997 15032
intro 15033
mp 14851 14991 15034
intro 15035
mp 14854 2959 15036
= 14183 14859
imp 15038 89
all 15039
imp 15040 89
* 12709 1
= 15042 5
imp 15043 89
all 15044
imp 15045 89
+ 765 5
= 15047 12746
imp 15048 89
all 15049
imp 15050 89
imp 15051 89
imp 12745 15052
imp 15053 89
imp 15046 15054
imp 12753 15055
+ 15007 112
* 14793 15057
= 169 12755
imp 15059 89
all 15060
imp 15061 89
+ 12760 17
= 798 15063
imp 15064 89
all 15065
imp 15066 89
imp 15067 89
imp 15062 15068
imp 15069 89
* 12755 1
= 15071 5
imp 15072 89
all 15073
imp 15074 89
+ 798 5
= 15076 15063
imp 15077 89
all 15078
imp 15079 89
imp 15080 89
imp 15062 15081
imp 15082 89
imp 15075 15083
imp 15070 15084
all 15085
= 169 13289
imp 15087 89
all 15088
imp 15089 89
+ 13294 17
= 1036 15091
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 15090 15096
imp 15097 89
* 13289 1
= 15099 5
imp 15100 89
all 15101
imp 15102 89
+ 1036 5
= 15104 15091
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15090 15109
imp 15110 89
imp 15103 15111
imp 15098 15112
all 15113
all 15114
= 1179 540
imp 15116 89
all 15117
imp 15118 89
imp 15119 89
imp 538 15120
imp 15121 89
+ 1179 5
= 15123 540
imp 15124 89
all 15125
imp 15126 89
imp 15127 89
imp 538 15128
imp 15129 89
imp 552 15130
imp 15122 15131
all 15132
all 15133
all 15134
spec 566 590 2959
spec 15135 446 15136
spec 15115 5 15137
spec 15086 1 15138
spec 15056 15058 15139
mp 606 15140 2959
= 14183 14856
imp 15142 89
all 15143
imp 15144 89
* 848 597
s 15146
* 15147 127
s 15148
= 15042 15149
imp 15150 89
all 15151
imp 15152 89
* 15149 5
= 15042 15154
imp 15155 89
all 15156
imp 15157 89
imp 15153 15158
= 15071 17
imp 15160 89
all 15161
imp 15162 89
= 15071 69
imp 15164 89
all 15165
imp 15166 89
imp 15163 15167
all 15168
spec 346 14790 2959
spec 15169 14793 15170
spec 15159 15057 15171
= 7 590
imp 15173 89
all 15174
imp 15175 89
* 6 597
s 15177
* 15178 1
= 15179 15149
imp 15180 89
all 15181
imp 15182 89
imp 15176 15183
spec 15184 5 2959
mp 589 15185 2959
mp 15145 15172 15186
mp 15041 15141 15187
intro 15188
intro 15189
gen 15190
gen 15191
mp 14871 15037 15192
intro 15193
mp 14874 14880 15194
intro 15195
mp 14842 2959 15196
intro 15197
gen 15198
mp 14801 14824 15199
intro 15200
dne 15201
intro 15202
intro 15203
intro 15204
gen 15205
gen 15206
gen 15207
gen 15208
mp 630 14788 15209
intro 15210
mp 538 2959 2959
intro 15212
intro 15213
mp 546 2959 15214
intro 15215
dne 15216
mp 538 2959 15217
mp 544 2959 2959
intro 15219
intro 15220
mp 546 2959 15221
intro 15222
dne 15223
+ 590 17
= 15225 14825
imp 15226 89
all 15227
imp 15228 89
= 14105 17
imp 15230 89
all 15231
+ 13553 127
= 1457 15233
imp 15234 89
all 15235
imp 15236 89
* 8 13513
+ 15238 112
= 15225 15239
spec 15235 8 2959
* 18 13548
+ 15242 127
= 3329 15243
* 5 13513
+ 15245 112
subst 10392 590 15246 2959 10501
* 17 13548
+ 15248 127
+ 15249 1
= 15250 15243
* 13548 5
= 1 15252
refl 14105
law 15254
subst 15253 14105 17 2959 15255
subst 3962 17 14105 15256 3964
+ 15249 15252
= 15258 1
* 1 7651
+ 8170 112
+ 7652 15261
+ 5 15262
+ 8203 15263
+ 15260 15264
+ 1 15265
= 1 15243
= 15243 1
+ 7652 8170
+ 5 15269
+ 8203 15270
+ 15260 15271
+ 1 15272
+ 15273 112
+ 7673 6521
+ 17 15275
+ 8205 15276
+ 8936 15277
+ 5 15278
+ 15279 127
= 15280 1
+ 15272 112
+ 1 15282
+ 15278 127
+ 5 15284
= 15285 8
= 15284 1
+ 15271 112
+ 15260 15288
+ 15277 127
+ 8936 15290
+ 8936 1
= 15291 15292
= 15290 1
+ 15270 112
+ 8203 15295
+ 15276 127
+ 8205 15297
+ 8205 1
= 15298 15299
= 15297 1
+ 15269 112
+ 5 15302
+ 15275 127
+ 17 15304
= 15305 25
+ 15275 1
+ 6521 1
+ 7673 15308
= 15307 15309
+ 7810 5
+ 15311 1
+ 7810 8
= 15312 15313
all 15314
spec 23 7652 2959
spec 15315 8170 15316
spec 15310 112 15317
refl 15303
law 15319
subst 15306 15302 15262 15318 15320
+ 15276 1
+ 17 15307
= 15322 15323
+ 112 8
= 159 15325
all 15326
spec 23 5 2959
spec 15327 15269 15328
spec 15324 112 15329
subst 15301 15303 15263 15321 15330
refl 15296
law 15332
subst 15300 15295 15263 15331 15333
+ 15277 1
+ 8205 15322
= 15335 15336
+ 8351 5
+ 15338 1
+ 8351 8
= 15339 15340
all 15341
spec 23 8203 2959
spec 15342 15270 15343
spec 15337 112 15344
subst 15294 15296 15264 15334 15345
refl 15289
law 15347
subst 15293 15288 15264 15346 15348
+ 15278 1
+ 8936 15335
= 15350 15351
+ 8943 5
+ 15353 1
+ 8943 8
= 15354 15355
all 15356
spec 23 15260 2959
spec 15357 15271 15358
spec 15352 112 15359
subst 15287 15289 15265 15349 15360
refl 15283
law 15362
subst 15286 15282 15265 15361 15363
+ 15279 1
+ 5 15350
= 15365 15366
spec 23 1 2959
spec 22 15272 15368
spec 15367 112 15369
subst 15281 15283 15266 15364 15370
= 15243 3130
= 15242 1
+ 7651 446
+ 51 15374
* 13 15375
+ 5 17
+ 7643 590
+ 51 15378
* 15377 15379
= 15380 1
+ 15260 8203
+ 1 15382
+ 15383 15270
+ 8936 8205
+ 5 15385
+ 15386 15276
= 15387 1
+ 15382 15270
+ 1 15389
+ 15385 15276
+ 5 15391
= 15392 8
+ 15385 1
+ 8936 15299
= 15394 15395
spec 15357 8203 15358
spec 15396 15270 15397
refl 15390
law 15399
subst 15393 15389 15272 15398 15400
+ 15386 1
+ 5 15394
= 15402 15403
spec 22 15382 15368
spec 15404 15270 15405
subst 15388 15390 15273 15401 15406
* 1 15375
* 5 15375
+ 15408 15409
* 5 15379
* 17 15379
+ 15411 15412
= 15413 1
+ 15383 15409
+ 15386 15412
= 15416 15402
= 15412 1
* 5 15374
+ 5218 15419
* 17 51
* 17 15378
+ 15421 15422
= 15423 1
+ 5 15419
+ 17 15422
= 15426 25
+ 7643 1
* 17 15428
+ 7673 70
= 15429 15430
spec 8884 7651 8885
spec 15431 446 15432
refl 15425
law 15434
subst 15427 15419 15269 15433 15435
+ 1 15422
= 15423 15437
spec 53 5 2959
refl 15420
law 15440
subst 15438 5218 5 15439 15441
subst 15424 15425 15270 15436 15442
* 17 313
+ 15421 70
= 15444 15445
spec 8884 51 8885
spec 15446 15374 15447
subst 15418 15420 15270 15443 15448
refl 15415
law 15450
subst 15417 15409 15270 15449 15451
+ 1 15412
= 15413 15453
= 15411 1
* 1 15374
+ 52 15456
* 5 15378
+ 5218 15458
= 15459 1
+ 1 15456
+ 5 15458
= 15462 8
* 5 15428
+ 8936 59
= 15464 15465
spec 74 1 2959
spec 73 7651 15467
spec 15466 446 15468
refl 15461
law 15470
subst 15463 15456 15382 15469 15471
+ 1 15458
= 15459 15473
refl 15457
law 15475
subst 15474 52 1 5221 15476
subst 15460 15461 15383 15472 15477
* 5 313
+ 5218 59
= 15479 15480
spec 73 51 15467
spec 15481 15374 15482
subst 15455 15457 15383 15478 15483
refl 15410
law 15485
subst 15454 15408 15383 15484 15486
subst 15414 15415 15384 15452 15487
* 15377 1
+ 59 70
= 15489 15490
spec 80 1 2959
spec 79 5 15492
spec 15491 15375 15493
subst 15381 15410 15384 15488 15494
subst 15381 15384 15273 15407 15495
* 13 13513
* 15377 13548
= 15498 15489
= 13548 1
+ 15374 51
+ 15378 51
= 15502 1
+ 7651 3002
+ 7643 313
+ 51 15428
= 15505 15506
+ 7675 8
+ 7675 1
+ 5 15509
= 15508 15510
all 15511
spec 34 7651 2959
spec 15512 51 15513
spec 15507 446 15514
+ 7651 2999
+ 7643 3000
= 15517 15428
refl 15516
law 15519
subst 15518 2999 3002 3008 15520
+ 15378 1
+ 7643 1030
= 15522 15523
+ 7675 5
+ 15525 1
= 15526 15508
all 15527
spec 23 7651 2959
spec 15528 446 15529
spec 15524 51 15530
subst 15503 15516 15504 15521 15531
subst 15503 15504 15375 15515 15532
s 15374
= 1 15502
+ 15374 0
s 15536
+ 15378 0
s 15538
= 15539 193
add0 15374
law 15541
refl 15537
law 15543
subst 15540 15536 15374 15542 15544
addS 15374 0
law 15546
subst 15503 15537 15534 15545 15547
refl 15501
law 15549
subst 15535 15501 15534 15548 15550
= 13548 193
= 13547 1
+ 51 127
* 15554 446
* 3002 590
= 15556 1
+ 446 7651
spec 3006 7651 3007
+ 14922 7651
* 51 590
+ 15561 7643
+ 1 7643
= 15562 15563
spec 56 446 2959
refl 15560
law 15566
subst 15564 14922 446 15565 15567
= 8891 8893
spec 6611 127 6612
spec 15569 446 15570
subst 15557 15560 15558 15568 15571
subst 15557 15558 15374 15559 15572
= 13547 6576
= 638 1
spec 9345 51 9346
= 1 2999
= 2999 1
= 3011 193
add0 127
law 15580
refl 3140
law 15582
subst 15579 3139 127 15581 15583
addS 127 0
law 15585
subst 15578 3140 636 15584 15586
refl 3134
law 15588
subst 15577 3134 636 15587 15589
subst 15575 3134 15554 15576 15590
refl 13512
law 15592
subst 15574 636 15554 15591 15593
subst 15553 15555 15374 15573 15594
refl 13513
law 15596
subst 15552 13512 15374 15595 15597
subst 15500 15534 15501 15551 15598
subst 15500 15501 15375 15533 15599
refl 15497
law 15601
subst 15499 13513 15375 15600 15602
= 15242 13553
spec 14770 1 14771
refl 15238
law 15606
subst 15604 8 13 15605 15607
subst 15373 15497 15376 15603 15608
subst 15373 15376 15273 15496 15609
refl 15239
law 15611
subst 15372 15238 15273 15610 15612
subst 15268 15274 15266 15371 15613
subst 15267 15239 15266 15614 15612
+ 15263 15383
+ 6521 127
+ 7673 15617
+ 17 15618
+ 15619 15386
= 15620 1
+ 8203 15262
+ 15260 15622
+ 1 15623
+ 5 15624
+ 8205 15618
+ 8936 15626
+ 5 15627
+ 17 15628
= 15629 1
+ 5 15623
+ 1 15631
+ 17 15627
+ 5 15633
= 15634 8
= 15633 1
+ 5 15622
+ 15260 15637
+ 17 15626
+ 8936 15639
= 15640 15292
+ 17 15299
+ 8205 25
= 15642 15643
+ 5 113
= 15325 15645
all 15646
spec 34 5 2959
spec 15647 8203 15648
spec 15644 15262 15649
refl 15638
law 15651
subst 15641 15637 15264 15650 15652
+ 17 15292
+ 8936 25
= 15654 15655
spec 15647 15260 15648
spec 15656 15622 15657
subst 15636 15638 15265 15653 15658
refl 15632
law 15660
subst 15635 15631 15265 15659 15661
spec 15647 1 15648
spec 32 15623 15663
subst 15630 15632 15266 15662 15664
+ 15262 15383
+ 5 15666
+ 15618 15386
+ 17 15668
= 15669 25
= 15668 1
+ 8203 15261
+ 15260 15672
+ 1 15673
+ 7652 15674
+ 8205 15617
+ 8936 15676
+ 5 15677
+ 7673 15678
= 15679 1
+ 7652 15673
+ 1 15681
+ 7673 15677
+ 5 15683
= 15684 8
= 15683 1
+ 7652 15672
+ 15260 15687
+ 7673 15676
+ 8936 15689
= 15690 15292
+ 7673 15299
+ 7673 1
+ 8205 15693
= 15692 15694
+ 7810 1
+ 5 15696
= 15313 15697
all 15698
spec 34 7652 2959
spec 15699 8203 15700
spec 15695 15261 15701
refl 15688
law 15703
subst 15691 15687 15622 15702 15704
+ 7673 15292
+ 8936 15693
= 15706 15707
spec 15699 15260 15700
spec 15708 15672 15709
subst 15686 15688 15623 15705 15710
refl 15682
law 15712
subst 15685 15681 15623 15711 15713
+ 7673 8
+ 5 15693
= 15715 15716
spec 15699 1 15700
spec 15717 15673 15718
subst 15680 15682 15624 15714 15719
+ 15261 15383
+ 7652 15721
+ 15617 15386
+ 7673 15723
= 15724 15693
= 15723 1
+ 8203 112
+ 15260 15727
+ 1 15728
+ 8170 15729
+ 8205 127
+ 8936 15731
+ 5 15732
+ 6521 15733
= 15734 1
+ 8170 15728
+ 1 15736
+ 6521 15732
+ 5 15738
= 15739 8
= 15738 1
+ 8170 15727
+ 15260 15742
+ 6521 15731
+ 8936 15744
= 15745 15292
+ 6521 15299
+ 8205 15308
= 15747 15748
+ 6641 8
+ 5 6657
= 15750 15751
all 15752
spec 34 8170 2959
spec 15753 8203 15754
spec 15749 112 15755
refl 15743
law 15757
subst 15746 15742 15672 15756 15758
+ 6521 15292
+ 8936 15308
= 15760 15761
spec 15753 15260 15754
spec 15762 15727 15763
subst 15741 15743 15673 15759 15764
refl 15737
law 15766
subst 15740 15736 15673 15765 15767
+ 6521 8
+ 5 15308
= 15769 15770
spec 15753 1 15754
spec 15771 15728 15772
subst 15735 15737 15674 15768 15773
+ 112 15383
+ 8170 15775
+ 127 15386
+ 6521 15777
= 15778 15308
= 15777 1
+ 112 15382
+ 1 15781
+ 127 15385
+ 5 15783
= 15784 8
= 15783 1
+ 112 8203
+ 15260 15787
+ 127 8205
+ 8936 15789
= 15790 15292
spec 3131 8203 3132
refl 15788
law 15793
subst 15791 15787 15727 15792 15794
+ 127 15292
+ 8936 128
= 15796 15797
+ 446 8
+ 5 3346
= 15799 15800
all 15801
spec 34 112 2959
spec 15802 15260 15803
spec 15798 8203 15804
subst 15786 15788 15728 15795 15805
refl 15782
law 15807
subst 15785 15781 15728 15806 15808
+ 5 128
= 6685 15810
spec 15802 1 15803
spec 15811 15382 15812
subst 15780 15782 15729 15809 15813
refl 15776
law 15815
subst 15779 15775 15729 15814 15816
+ 15617 1
+ 6521 128
= 15818 15819
+ 6641 5
+ 15821 1
= 15822 15750
all 15823
spec 23 8170 2959
spec 15824 112 15825
spec 15820 15383 15826
subst 15726 15776 15730 15817 15827
subst 15726 15730 15674 15774 15828
refl 15722
law 15830
subst 15725 15721 15674 15829 15831
+ 15618 1
+ 7673 15818
= 15833 15834
spec 15315 15261 15316
spec 15835 15383 15836
subst 15671 15722 15675 15832 15837
subst 15671 15675 15624 15720 15838
refl 15667
law 15840
subst 15670 15666 15624 15839 15841
+ 15619 1
+ 17 15833
= 15843 15844
spec 15327 15262 15328
spec 15845 15383 15846
subst 15621 15667 15625 15842 15847
subst 15621 15625 15266 15665 15848
+ 15263 14105
+ 15619 15252
= 15851 15843
= 15252 1
* 15375 1
* 15379 5
= 15855 1
* 15374 1
+ 55 15857
* 15378 5
+ 244 15859
= 15860 1
+ 1 15857
+ 5 15859
= 15863 8
= 15859 1
* 7651 1
+ 15866 8212
* 7643 5
+ 15868 8214
= 15869 1
+ 15260 8212
+ 8936 8214
= 15872 15292
refl 15871
law 15874
subst 15873 8212 8203 8218 15875
= 15869 8900
= 15868 1
* 127 8203
* 446 8205
= 15880 1
* 8254 446
* 8170 1
* 5 8212
= 15883 15884
spec 85 127 8209
spec 15885 446 15886
* 8153 446
* 8134 590
= 15889 6576
= 8212 8203
spec 66 127 2959
spec 15891 1 15892
refl 15888
law 15894
subst 15890 8153 8254 15893 15895
= 1 15889
spec 8602 1 8603
spec 8137 446 15898
subst 15897 15888 15879 15899 15895
subst 15881 15888 15882 15896 15900
subst 15881 15882 15260 15887 15901
* 127 8212
* 446 8214
= 15904 8212
refl 15903
law 15906
subst 15905 8212 8203 8218 15907
spec 9110 1 9111
subst 15878 15903 15879 15908 15909
subst 15878 15879 15260 15902 15910
refl 15867
law 15912
subst 15877 15866 15260 15911 15913
subst 15870 15871 15382 15876 15914
* 15378 1
+ 9108 6575
= 15916 15917
* 15525 1
+ 9134 59
= 15919 15920
all 15921
spec 80 7651 2959
spec 15922 446 15923
spec 15918 1 15924
subst 15865 15867 15382 15915 15925
refl 15862
law 15927
subst 15864 15857 15382 15926 15928
+ 1 15859
= 15860 15930
refl 15858
law 15932
subst 15931 55 1 8902 15933
subst 15861 15862 15383 15929 15934
* 15379 1
+ 55 15916
= 15936 15937
spec 6611 15374 6612
spec 15938 1 15939
subst 15856 15858 15383 15935 15940
= 15252 64
subst 15942 13513 15375 15600 15255
subst 15853 15854 15383 15941 15943
refl 15850
law 15945
subst 15852 14105 15383 15944 15946
+ 1 15252
= 15258 15948
= 15249 1
= 15249 3130
= 15248 1
= 15248 70
refl 15245
law 15954
subst 15953 13513 15375 15600 15955
subst 15952 15409 15270 15449 15956
refl 15246
law 15958
subst 15951 15245 15270 15957 15959
subst 15950 15295 15263 15331 15960
+ 15246 14105
refl 15962
law 15963
subst 15949 15246 15263 15961 15964
subst 15259 15850 15616 15947 15965
subst 15259 15616 15266 15849 15966
subst 15259 15266 15239 15615 15967
subst 15251 14105 17 15257 15968
subst 15244 15246 590 15247 15969
mp 15240 15241 15970
intro 15971
mp 15237 2959 15972
intro 15973
gen 15974
mp 15232 2959 15975
intro 15976
dne 15977
mp 15229 2959 15978
intro 15979
gen 15980
mp 543 15224 15981
intro 15982
dne 15983
mp 557 15218 15984
intro 15985
intro 15986
intro 15987
gen 15988
gen 15989
gen 15990
gen 15991
gen 15992
mp 567 15211 15993
intro 15994
+ 10385 17
* 741 15996
+ 112 15997
= 15998 1
* 1 8413
* 112 112
* 17 16001
* 1 16002
+ 17 8413
+ 5 16004
+ 16003 16005
+ 16000 16006
+ 7639 16007
+ 64 16008
* 5 15996
+ 16010 112
* 16011 636
+ 16012 17
= 1 16013
= 16013 1
+ 16003 16004
+ 16000 16016
+ 7639 16017
+ 64 16018
+ 16019 5
* 112 127
* 5 16021
* 127 127
* 112 16023
* 5 16024
+ 112 16021
+ 16025 16026
+ 16022 16027
+ 7686 16028
+ 8350 16029
+ 16030 17
= 16031 1
+ 16018 5
+ 64 16033
+ 16029 17
+ 8350 16035
= 16036 8437
= 16035 1
+ 16017 5
+ 7639 16039
+ 16028 17
+ 7686 16041
= 16042 7715
= 16041 1
+ 16016 5
+ 16000 16045
+ 16027 17
+ 16022 16047
+ 16022 1
= 16048 16049
= 16047 1
+ 16004 5
+ 16003 16052
+ 16026 17
+ 16025 16054
+ 16025 1
= 16055 16056
= 16054 1
+ 5 8413
+ 17 16059
+ 112 25
+ 17 113
= 16061 16062
all 15811
spec 34 17 2959
spec 16064 5 16065
spec 16063 8413 16066
+ 17 8414
+ 16021 17
+ 112 16069
= 16070 113
+ 16021 1
+ 1 16021
= 16072 16073
spec 15 8413 2959
spec 16074 5 16075
refl 16068
law 16077
subst 16071 8414 16059 16076 16078
+ 16026 1
+ 112 16072
= 16080 16081
spec 6687 8413 6688
spec 16082 5 16083
subst 16058 16068 16060 16079 16084
subst 16058 16060 16005 16067 16085
refl 16053
law 16087
subst 16057 16052 16005 16086 16088
+ 16027 1
+ 16025 16080
= 16090 16091
* 446 446
* 127 16093
* 17 16094
+ 16095 5
+ 16096 1
+ 16095 8
= 16097 16098
all 16099
spec 23 16003 2959
spec 16100 16004 16101
spec 16092 5 16102
subst 16051 16053 16006 16089 16103
refl 16046
law 16105
subst 16050 16045 16006 16104 16106
+ 16028 1
+ 16022 16090
= 16108 16109
* 17 7651
+ 16111 5
+ 16112 1
+ 16111 8
= 16113 16114
all 16115
spec 23 16000 2959
spec 16116 16016 16117
spec 16110 5 16118
subst 16044 16046 16007 16107 16119
refl 16040
law 16121
subst 16043 16039 16007 16120 16122
+ 16029 1
+ 7686 16108
= 16124 16125
spec 8091 16017 8092
spec 16126 5 16127
subst 16038 16040 16008 16123 16128
refl 16034
law 16130
subst 16037 16033 16008 16129 16131
+ 16030 1
+ 8350 16124
= 16133 16134
spec 9365 16018 9366
spec 16135 5 16136
subst 16032 16034 16009 16132 16137
= 16013 42
= 16012 1
+ 16000 17
+ 64 16141
* 16142 3108
+ 16022 112
+ 8350 16144
* 16145 15554
= 16146 1
+ 64 7639
+ 16148 16017
+ 8350 7686
+ 16150 1
+ 8350 7715
= 16151 16152
spec 9365 7639 9366
spec 16153 16017 16154
* 64 3108
* 16141 3108
+ 16156 16157
* 8350 15554
* 16144 15554
+ 16159 16160
= 16161 1
+ 16148 16157
+ 16150 16160
= 16164 16151
= 16160 1
+ 16000 16003
+ 16167 16004
+ 16022 16025
+ 16169 1
+ 16022 16056
= 16170 16171
spec 16116 16003 16117
spec 16172 16004 16173
* 16000 3108
* 17 3108
+ 16175 16176
* 16022 15554
* 112 15554
+ 16178 16179
= 16180 1
+ 16167 16176
+ 16169 16179
= 16183 16170
= 16179 1
+ 15421 8413
* 112 51
+ 16187 16021
= 16188 16073
spec 53 17 2959
refl 16186
law 16191
subst 16189 15421 17 16190 16192
* 112 313
+ 16187 335
= 16194 16195
* 127 8
* 127 5
+ 16198 8153
= 16197 16199
all 16200
spec 74 17 2959
spec 16201 51 16202
spec 16196 112 16203
subst 16185 16186 16004 16193 16204
refl 16182
law 16206
subst 16184 16176 16004 16205 16207
+ 1 16179
= 16180 16209
= 16178 1
* 16000 51
* 16000 112
+ 16212 16213
* 16022 51
* 16022 127
+ 16215 16216
= 16217 1
+ 16000 16213
+ 16022 16216
= 16220 16049
= 16216 1
* 8413 112
* 1 16223
* 16021 127
* 5 16225
= 16226 59
* 16021 1
* 112 8153
= 16228 16229
* 16198 1
* 127 59
= 16231 16232
all 16233
spec 86 17 2959
spec 16234 112 16235
spec 16230 112 16236
refl 16224
law 16238
subst 16227 16223 16002 16237 16239
* 16022 1
* 5 16228
= 16241 16242
spec 85 8413 8209
spec 16243 112 16244
subst 16222 16224 16003 16240 16245
refl 16219
law 16247
subst 16221 16213 16003 16246 16248
+ 1 16216
= 16217 16250
spec 53 16000 2959
refl 16214
law 16253
subst 16251 16212 16000 16252 16254
subst 16218 16219 16167 16249 16255
* 16022 313
+ 16215 16241
= 16257 16258
* 16111 8
* 16111 5
* 16111 1
+ 16261 16262
= 16260 16263
all 16264
spec 74 16000 2959
spec 16265 51 16266
spec 16259 112 16267
subst 16211 16214 16167 16256 16268
refl 16177
law 16270
subst 16210 16175 16167 16269 16271
subst 16181 16182 16168 16208 16272
* 16144 1
+ 16241 335
= 16274 16275
* 16112 1
+ 16262 59
= 16277 16278
all 16279
spec 80 16000 2959
spec 16280 17 16281
spec 16276 3108 16282
subst 16166 16177 16168 16273 16283
subst 16166 16168 16017 16174 16284
refl 16163
law 16286
subst 16165 16157 16017 16285 16287
+ 1 16160
= 16161 16289
= 16159 1
* 64 51
+ 16292 8356
* 8350 51
+ 16294 8359
= 16295 1
+ 64 8356
+ 8350 8359
= 16298 8437
refl 16297
law 16300
subst 16299 8356 7639 8405 16301
+ 1 8359
= 16295 16303
spec 53 64 2959
refl 16293
law 16306
subst 16304 16292 64 16305 16307
subst 16296 16297 16148 16302 16308
* 8350 313
+ 16294 8401
= 16310 16311
spec 9325 51 9326
spec 16312 112 16313
subst 16291 16293 16148 16309 16314
refl 16158
law 16316
subst 16290 16156 16148 16315 16317
subst 16162 16163 16149 16288 16318
* 16145 1
+ 8401 16274
= 16320 16321
spec 8419 16141 8420
spec 16322 3108 16323
subst 16147 16158 16149 16319 16324
subst 16147 16149 16019 16155 16325
* 16142 380
* 16145 636
= 16328 16320
refl 16327
law 16330
subst 16329 380 3108 3153 16331
* 1 636
= 16012 16333
= 16011 1
+ 64 16000
+ 16336 17
+ 8350 16022
+ 16338 1
+ 8350 16049
= 16339 16340
spec 9365 16000 9366
spec 16341 17 16342
= 16011 3329
= 16010 1
* 1 16059
* 5 25
+ 8350 59
= 16347 16348
spec 73 5 15467
spec 16349 8413 16350
= 16010 59
= 15996 1
= 15996 42
= 8153 8254
spec 66 112 2959
spec 16355 17 16356
refl 523
law 16358
subst 16354 430 8413 16357 16359
subst 16353 8414 16059 16076 16360
refl 526
law 16362
subst 16352 523 16059 16361 16363
subst 16345 16346 16336 16351 16364
refl 527
law 16366
subst 16344 526 16336 16365 16367
subst 16335 16337 16142 16343 16368
refl 528
law 16370
subst 16334 527 16142 16369 16371
subst 16140 16327 16143 16332 16372
subst 16140 16143 16019 16326 16373
refl 529
law 16375
subst 16139 528 16019 16374 16376
subst 16015 16020 16009 16138 16377
subst 16014 529 16009 16378 16376
+ 16003 16059
+ 16000 16380
+ 7639 16381
+ 64 16382
+ 17 16383
+ 17 16021
+ 16025 16385
+ 16022 16386
+ 7686 16387
+ 8350 16388
+ 112 16389
= 16390 1
+ 17 16382
+ 64 16392
+ 112 16388
+ 8350 16394
= 16395 8437
= 16394 1
+ 17 16381
+ 7639 16398
+ 112 16387
+ 7686 16400
= 16401 7715
= 16400 1
+ 17 16380
+ 16000 16404
+ 112 16386
+ 16022 16406
= 16407 16049
= 16406 1
+ 16003 16060
+ 112 16385
+ 16025 16411
= 16412 16056
refl 16410
law 16414
subst 16413 16060 16005 16067 16415
+ 112 16056
+ 16025 113
= 16417 16418
spec 16064 16003 16065
spec 16419 16059 16420
subst 16409 16410 16006 16416 16421
refl 16405
law 16423
subst 16408 16404 16006 16422 16424
+ 112 16049
+ 16022 113
= 16426 16427
spec 16064 16000 16065
spec 16428 16380 16429
subst 16403 16405 16007 16425 16430
refl 16399
law 16432
subst 16402 16398 16007 16431 16433
+ 112 7715
+ 7686 113
= 16435 16436
spec 16064 7639 16065
spec 16437 16381 16438
subst 16397 16399 16008 16434 16439
refl 16393
law 16441
subst 16396 16392 16008 16440 16442
+ 112 8437
+ 8350 113
= 16444 16445
spec 16064 64 16065
spec 16446 16382 16447
subst 16391 16393 16009 16443 16448
= 15998 113
= 15997 1
+ 1 6631
+ 51 16452
* 16453 16059
+ 5 7649
+ 51 16455
* 16456 16385
= 16457 1
+ 7639 16167
+ 64 16459
+ 16059 16460
+ 7686 16169
+ 8350 16462
+ 16385 16463
= 16464 1
+ 16003 8413
+ 16000 16466
+ 7639 16467
+ 64 16468
+ 5 16469
+ 16025 16021
+ 16022 16471
+ 7686 16472
+ 8350 16473
+ 17 16474
= 16475 1
+ 5 16468
+ 64 16477
+ 17 16473
+ 8350 16479
= 16480 8437
= 16479 1
+ 5 16467
+ 7639 16483
+ 17 16472
+ 7686 16485
= 16486 7715
= 16485 1
+ 5 16466
+ 16000 16489
+ 17 16471
+ 16022 16491
= 16492 16049
+ 17 16056
+ 16025 25
= 16494 16495
spec 15647 16003 15648
spec 16496 8413 16497
refl 16490
law 16499
subst 16493 16489 16380 16498 16500
+ 17 16049
+ 16022 25
= 16502 16503
spec 15647 16000 15648
spec 16504 16466 16505
subst 16488 16490 16381 16501 16506
refl 16484
law 16508
subst 16487 16483 16381 16507 16509
+ 17 7715
+ 7686 25
= 16511 16512
spec 15647 7639 15648
spec 16513 16467 16514
subst 16482 16484 16382 16510 16515
refl 16478
law 16517
subst 16481 16477 16382 16516 16518
+ 17 8437
+ 8350 25
= 16520 16521
spec 15647 64 15648
spec 16522 16468 16523
subst 16476 16478 16383 16519 16524
+ 8413 16460
+ 5 16526
+ 16021 16463
+ 17 16528
= 16529 25
= 16528 1
+ 8413 16459
+ 64 16532
+ 16021 16462
+ 8350 16534
= 16535 8437
= 16534 1
+ 8413 16167
+ 7639 16538
+ 16021 16169
+ 7686 16540
= 16541 7715
= 16540 1
+ 8413 16003
+ 16000 16544
+ 16021 16025
+ 16022 16546
= 16547 16049
spec 16074 16003 16075
refl 16545
law 16550
subst 16548 16544 16466 16549 16551
+ 16021 16049
+ 16022 16072
= 16553 16554
+ 7651 8
+ 7651 1
+ 5 16557
= 16556 16558
all 16559
spec 34 8413 2959
spec 16560 16000 16561
spec 16555 16003 16562
subst 16543 16545 16467 16552 16563
refl 16539
law 16565
subst 16542 16538 16467 16564 16566
+ 16021 7715
+ 7686 16072
= 16568 16569
spec 16560 7639 16561
spec 16570 16167 16571
subst 16537 16539 16468 16567 16572
refl 16533
law 16574
subst 16536 16532 16468 16573 16575
+ 16021 8437
+ 8350 16072
= 16577 16578
spec 16560 64 16561
spec 16579 16459 16580
subst 16531 16533 16469 16576 16581
refl 16527
law 16583
subst 16530 16526 16469 16582 16584
+ 16385 1
+ 17 16072
= 16586 16587
spec 15327 8413 15328
spec 16588 16460 16589
subst 16465 16527 16470 16585 16590
subst 16465 16470 16383 16525 16591
* 51 16059
* 16452 16059
+ 16593 16594
* 51 16385
* 16455 16385
+ 16596 16597
= 16598 1
+ 16059 16594
+ 16385 16597
= 16601 16586
= 16597 1
+ 7639 16003
+ 16336 16604
+ 7686 16025
+ 16338 16606
= 16607 1
+ 16000 16604
+ 64 16609
+ 16022 16606
+ 8350 16611
= 16612 8437
+ 16022 7715
+ 7686 16049
= 16614 16615
+ 16111 1
+ 5 16617
= 16114 16618
all 16619
spec 34 16000 2959
spec 16620 7639 16621
spec 16616 16003 16622
refl 16610
law 16624
subst 16613 16609 16459 16623 16625
spec 16341 16604 16342
subst 16608 16610 16460 16626 16627
* 6631 16059
+ 16346 16629
* 5 16385
* 7649 16385
+ 16631 16632
= 16633 1
+ 16336 16629
+ 16338 16632
= 16636 16339
= 16632 1
* 6631 5
* 6631 8413
+ 16639 16640
* 7649 17
* 7649 16021
+ 16642 16643
= 16644 1
+ 7639 16640
+ 7686 16643
= 16647 7715
= 16643 1
* 112 8413
* 1 16650
* 127 16021
* 5 16652
= 16653 59
= 16652 1
* 430 112
* 10385 127
= 16657 8254
refl 16656
law 16659
subst 16658 430 8413 16357 16660
= 1 16657
* 10385 1
* 127 335
= 16663 16664
spec 8138 17 8139
spec 16665 112 16666
subst 16662 16656 16650 16667 16660
subst 16655 16656 16223 16661 16668
subst 16655 16223 16002 16237 16669
refl 16651
law 16671
subst 16654 16650 16002 16670 16672
* 7649 1
* 5 8153
= 16674 16675
spec 85 112 8209
spec 16676 8413 16677
subst 16649 16651 16003 16673 16678
refl 16646
law 16680
subst 16648 16640 16003 16679 16681
+ 1 16643
= 16644 16683
= 16642 1
* 1 148
* 5 146
= 16687 59
spec 16355 5 16356
refl 16686
law 16690
subst 16688 148 7638 16689 16691
spec 16676 5 16677
subst 16685 16686 7639 16692 16693
refl 16641
law 16695
subst 16684 16639 7639 16694 16696
subst 16645 16646 16604 16682 16697
* 7649 25
+ 16642 16674
= 16699 16700
* 6520 8
* 6520 5
* 6520 1
+ 16703 16704
= 16702 16705
all 16706
spec 74 6631 2959
spec 16707 5 16708
spec 16701 8413 16709
subst 16638 16641 16604 16698 16710
refl 16635
law 16712
subst 16637 16629 16604 16711 16713
+ 1 16632
= 16633 16715
refl 16630
law 16717
subst 16716 16346 16336 16351 16718
subst 16634 16635 16605 16714 16719
* 16455 1
+ 59 16674
= 16721 16722
spec 79 6631 15492
spec 16723 16059 16724
subst 16603 16630 16605 16720 16725
subst 16603 16605 16460 16628 16726
refl 16600
law 16728
subst 16602 16594 16460 16727 16729
+ 1 16597
= 16598 16731
= 16596 1
* 51 8413
+ 244 16734
* 51 16021
+ 6533 16736
= 16737 1
+ 5 16734
+ 17 16736
= 16740 25
spec 56 8413 2959
refl 16739
law 16743
subst 16741 16734 8413 16742 16744
+ 1 16736
= 16737 16746
refl 16735
law 16748
subst 16747 244 5 8508 16749
subst 16738 16739 16059 16745 16750
* 51 25
+ 6533 55
= 16752 16753
spec 8331 5 8332
spec 16754 8413 16755
subst 16733 16735 16059 16751 16756
refl 16595
law 16758
subst 16732 16593 16059 16757 16759
subst 16599 16600 16461 16730 16760
* 16456 1
+ 55 16721
= 16762 16763
spec 6611 16452 6612
spec 16764 16059 16765
subst 16458 16595 16461 16761 16766
subst 16458 16461 16383 16592 16767
* 16453 523
* 16456 15996
= 16770 16762
refl 16769
law 16772
subst 16771 523 16059 16361 16773
* 1 15996
= 15997 16775
= 741 1
+ 16452 51
+ 16455 51
= 16779 1
+ 51 6631
+ 1 16781
+ 5 313
= 16783 6209
spec 34 1 2959
spec 33 51 16785
spec 16784 6631 16786
+ 6631 51
+ 1 16788
+ 7649 51
+ 5 16790
= 16791 8
+ 7649 1
+ 1 7649
= 16793 16794
spec 15 6631 2959
spec 16795 51 16796
refl 16789
law 16798
subst 16792 16788 16781 16797 16799
+ 16455 1
+ 5 16793
= 16801 16802
spec 22 6631 15368
spec 16803 51 16804
subst 16780 16789 16782 16800 16805
subst 16780 16782 16453 16787 16806
s 16452
= 1 16779
+ 16452 0
s 16810
+ 16455 0
s 16812
= 16813 193
add0 16452
law 16815
refl 16811
law 16817
subst 16814 16810 16452 16816 16818
addS 16452 0
law 16820
subst 16780 16811 16808 16819 16821
refl 16778
law 16823
subst 16809 16778 16808 16822 16824
= 741 193
= 643 1
* 3108 1
* 15554 5
= 16829 1
+ 55 335
+ 244 16198
= 16832 1
+ 1 335
+ 5 16198
= 16835 8
spec 16355 1 16356
refl 16834
law 16838
subst 16836 335 6631 16837 16839
+ 1 16198
= 16832 16841
refl 16831
law 16843
subst 16842 55 1 8902 16844
subst 16833 16834 16452 16840 16845
* 15554 1
+ 55 8153
= 16847 16848
spec 6611 112 6612
spec 16849 1 16850
subst 16830 16831 16452 16846 16851
= 643 64
refl 385
law 16854
subst 16853 380 3108 3153 16855
subst 16827 16828 16452 16852 16856
refl 522
law 16858
subst 16826 385 16452 16857 16859
subst 16777 16808 16778 16825 16860
subst 16777 16778 16453 16807 16861
refl 524
law 16863
subst 16776 522 16453 16862 16864
subst 16451 16769 16454 16774 16865
subst 16451 16454 16383 16768 16866
refl 525
law 16868
subst 16450 524 16383 16867 16869
subst 15999 16384 16009 16449 16870
subst 15999 16009 529 16379 16871
gen 16872
gen 16873
gen 16874
gen 16875
mp 534 15995 16876
intro 16877
imp 501 14797
all 16879
imp 16880 89
all 16881
imp 16882 89
imp 204 16883
all 16884
spec 16884 1 2959
spec 92 1 2959
mp 92 16886 16887
intro 16888
imp 384 14797
all 16890
imp 16891 89
all 16892
imp 16893 89
imp 234 16894
imp 16884 16895
all 16896
= 7 0
imp 16898 89
all 16899
imp 16900 89
imp 16901 512
all 16902
imp 16903 89
all 16904
imp 16905 89
imp 97 16906
ind 16884
* 6 112
s 16909
* 16910 1
* 264 0
s 16912
= 16911 16913
imp 16914 89
all 16915
imp 16916 89
imp 16901 16917
all 16918
spec 16904 0 2959
spec 181 1 2959
imp 97 186
imp 262 16922
all 4902
spec 125 193 2959
spec 16924 0 16925
spec 16923 1 16926
mp 16901 16927 2959
spec 97 1 2959
mp 97 16928 16929
mp 180 16921 16930
intro 16931
dne 16932
intro 16933
gen 16934
mp 16919 16920 16935
intro 16936
intro 16937
mp 16907 16908 16938
spec 14064 5 14065
mp 102 16940 14067
mp 234 16941 2959
mp 204 2959 16942
* 13548 17
s 16944
= 14807 16945
imp 16946 89
all 16947
imp 16948 89
imp 4729 16949
all 16950
imp 16951 89
all 16952
imp 16953 89
* 462 5
= 16955 15006
imp 16956 89
all 16957
imp 16958 89
imp 16959 89
all 16960
* 592 5
= 16962 15017
imp 16963 89
all 16964
imp 16965 89
imp 16966 89
all 16967
imp 16968 89
imp 4655 16969
imp 4479 16970
imp 13546 16971
imp 13539 16972
imp 13101 13596
imp 326 16974
all 16975
* 760 5
s 15042
= 16977 16978
imp 16979 89
all 16980
imp 16981 89
imp 16982 89
all 16983
imp 16984 89
imp 234 16985
imp 13677 16986
imp 16976 16987
imp 13592 16988
all 16989
= 59 765
imp 16991 89
all 16992
imp 16993 89
imp 445 16994
imp 326 16995
all 16996
* 793 5
* 12829 1
s 16999
= 16998 17000
imp 17001 89
all 17002
imp 17003 89
imp 17004 89
all 17005
imp 17006 89
imp 234 17007
imp 457 17008
imp 16997 17009
imp 3112 17010
all 17011
all 17012
spec 478 112 2959
spec 17013 17 17014
spec 16990 17 17015
spec 16973 5 17016
mp 441 17017 2959
mp 453 17018 2959
spec 92 17 2959
mp 4423 17019 17020
mp 815 17021 2959
= 7 638
imp 17023 89
all 17024
imp 17025 89
* 15147 17
s 17027
= 15179 17028
imp 17029 89
all 17030
imp 17031 89
imp 17026 17032
all 17033
imp 17034 89
all 17035
imp 17036 89
= 7 848
imp 17038 89
all 17039
imp 17040 89
* 13817 1
* 13848 17
s 17043
= 17042 17044
imp 17045 89
all 17046
imp 17047 89
imp 17041 17048
all 17049
imp 17050 89
all 17051
imp 17052 89
* 127 17028
+ 17054 17
* 15147 17055
s 17056
= 15179 17057
imp 17058 89
all 17059
imp 17060 89
imp 17026 17061
all 17062
* 17 15006
+ 17064 1
spec 17051 17065 2959
* 793 1
= 17067 5
imp 17068 89
all 17069
imp 17070 89
s 15252
* 14856 17072
* 112 17072
+ 17074 5
* 13548 17075
s 17076
= 1 17057
* 15147 1
s 17079
* 127 17080
+ 17081 1
* 15147 17082
s 17083
* 15149 17080
= 17084 17085
* 13848 1
s 17087
* 5 17088
+ 17089 1
* 13848 17090
s 17091
* 13848 5
s 17093
* 17094 17088
= 17092 17095
all 17096
spec 489 13548 2959
spec 17097 112 17098
spec 17086 5 17099
refl 17077
law 17101
subst 17078 17077 17073 17100 17102
imp 4730 89
* 15149 17028
= 15179 17105
imp 17106 89
all 17107
imp 17108 89
* 13848 446
s 17110
= 17067 17111
imp 17112 89
all 17113
imp 17114 89
* 17111 5
= 17067 17116
imp 17117 89
all 17118
imp 17119 89
imp 17115 17120
= 15099 17
imp 17122 89
all 17123
imp 17124 89
= 15099 69
imp 17126 89
all 17127
imp 17128 89
imp 17125 17129
all 17130
* 193 590
s 17132
spec 346 17133 2959
spec 17131 14856 17134
spec 17121 17072 17135
= 7 446
imp 17137 89
all 17138
imp 17139 89
= 17042 17111
imp 17141 89
all 17142
imp 17143 89
imp 15176 17144
spec 17145 1 2959
spec 210 1 2959
spec 209 127 17147
spec 349 1 2959
spec 348 127 17149
mp 17026 17150 2959
mp 3355 17148 17151
mp 17104 17152 2959
mp 17140 17146 17153
mp 15183 17136 17154
mp 17109 2959 17155
intro 17156
* 13848 112
s 17158
* 17111 17159
= 17042 17160
imp 17161 89
all 17162
imp 17163 89
subst 3375 1 127 2959 3384
* 848 765
s 17166
* 17167 1
= 17168 5
imp 17169 89
all 17170
imp 17171 89
* 17072 14856
= 1 17105
* 15149 1
* 1 15149
= 17175 17176
spec 66 14856 2959
spec 17177 17072 17178
refl 17073
law 17180
subst 17174 17073 17173 17179 17181
* 12799 1
= 17183 17028
imp 17184 89
all 17185
imp 17186 89
= 17168 17159
imp 17188 89
all 17189
imp 17190 89
* 17159 5
= 17168 17192
imp 17193 89
all 17194
imp 17195 89
imp 17191 17196
* 1022 798
s 17198
* 17199 1
= 17200 17
imp 17201 89
all 17202
imp 17203 89
= 17200 69
imp 17205 89
all 17206
imp 17207 89
imp 17204 17208
all 17209
spec 346 12770 2959
spec 17210 17072 17211
spec 17197 14856 17212
* 12770 17
= 17214 17072
spec 17185 17 2959
mp 17215 17216 2959
intro 17217
mp 17187 17213 17218
subst 17172 17173 17073 17182 17219
subst 17164 127 1 17165 17220
mp 17109 2959 17221
intro 17222
mp 17104 17157 17223
intro 17224
dne 17225
subst 17071 17073 17077 17103 17226
intro 17227
gen 17228
mp 17063 17066 17229
intro 17230
mp 17053 2959 17231
intro 17232
gen 17233
mp 16958 2959 17234
intro 17235
dne 17236
mp 17037 2959 17237
intro 17238
gen 17239
mp 16961 17022 17240
intro 17241
dne 17242
mp 16954 2959 17243
intro 17244
gen 17245
mp 16882 16943 17246
intro 17247
dne 17248
intro 17249
intro 17250
gen 17251
mp 16897 16939 17252
mp 16885 16889 17253
intro 17254
intro 17255
gen 17256
gen 17257
mp 521 16878 17258
intro 17259
s 148
* 17 17261
+ 17262 5
* 112 17263
s 17264
= 17265 1
* 17 17
* 5 17267
* 1 17268
+ 8448 8350
+ 17269 17270
+ 51 17271
s 430
* 17273 17261
= 1 17274
= 17274 1
+ 51 8350
+ 51 8448
* 17277 17278
+ 51 8413
+ 51 7638
* 17280 17281
= 17282 1
+ 17269 8350
+ 17278 17284
* 5 16002
+ 17286 8413
+ 17281 17287
= 17288 1
+ 8448 17284
+ 51 17290
+ 7638 17287
+ 51 17292
= 17293 313
+ 17286 1
+ 7638 17295
+ 7638 1
+ 17286 17297
= 17296 17298
+ 7685 8
+ 7685 1
+ 5 17301
= 17300 17302
all 17303
spec 34 8448 2959
spec 17304 17269 17305
spec 17299 8350 17306
refl 17291
law 17308
subst 17294 17290 17271 17307 17309
+ 17281 1
+ 51 17297
= 17311 17312
spec 6211 8448 6212
spec 17313 17284 17314
subst 17289 17291 17272 17310 17315
* 51 17278
* 8350 17278
+ 17317 17318
* 51 17281
* 8413 17281
+ 17320 17321
= 17322 1
+ 17278 17318
+ 17281 17321
= 17325 17311
= 17321 1
+ 8350 17269
+ 8413 1
+ 1 8413
= 17329 17330
spec 15 8350 2959
spec 17331 17269 17332
* 8350 8448
+ 16294 17334
* 8413 51
* 8413 7638
+ 17336 17337
= 17338 1
+ 8350 17334
+ 8413 17337
= 17341 17329
= 17337 1
* 1 17267
* 5 17344
* 5 16001
* 17 17346
= 17347 1
* 64 17267
spec 8403 17267 8404
* 59 17267
* 69 16001
* 1 16001
= 17352 17353
refl 17351
law 17355
subst 17354 59 64 8451 17356
= 1 17352
spec 84 17267 8456
subst 17358 17351 17345 17359 17356
subst 17348 17351 17349 17357 17360
subst 17348 17349 17269 17350 17361
* 17 8448
* 5 17363
* 112 7638
* 17 17365
= 17366 70
= 17365 1
* 8448 17
* 7638 1
* 5 335
= 17370 17371
spec 85 17 8209
spec 17372 17 17373
* 70 17
* 148 112
= 17376 6631
spec 9829 1 9830
refl 17375
law 17379
subst 17377 70 8448 17378 17380
= 1 17376
spec 16234 1 16235
spec 8177 17 17383
subst 17382 17375 17363 17384 17380
subst 17368 17375 17369 17381 17385
subst 17368 17369 17344 17374 17386
refl 17364
law 17388
subst 17367 17363 17344 17387 17389
spec 9838 8448 9839
subst 17343 17364 17345 17390 17391
subst 17343 17345 17269 17362 17392
refl 17340
law 17394
subst 17342 17334 17269 17393 17395
+ 1 17337
= 17338 17397
spec 53 8350 2959
refl 17335
law 17400
subst 17398 16294 8350 17399 17401
subst 17339 17340 17328 17396 17402
* 8413 313
+ 17336 8416
= 17404 17405
* 16021 8
* 16021 5
+ 17408 16228
= 17407 17409
all 17410
spec 74 8350 2959
spec 17411 51 17412
spec 17406 8448 17413
subst 17327 17335 17328 17403 17414
subst 17327 17328 17284 17333 17415
refl 17324
law 17417
subst 17326 17318 17284 17416 17418
+ 1 17321
= 17322 17420
= 17320 1
* 51 51
* 51 8448
+ 17423 17424
* 51 7638
+ 17423 17426
= 17427 1
+ 51 17424
+ 51 17426
= 17430 313
spec 56 8448 2959
refl 17429
law 17433
subst 17431 17424 8448 17432 17434
+ 1 17426
= 17427 17436
spec 56 51 2959
refl 17425
law 17439
subst 17437 17423 51 17438 17440
subst 17428 17429 17278 17435 17441
* 51 313
+ 17423 55
= 17443 17444
spec 8331 51 8332
spec 17445 8448 17446
subst 17422 17425 17278 17442 17447
refl 17319
law 17449
subst 17421 17317 17278 17448 17450
subst 17323 17324 17285 17419 17451
* 17280 1
+ 55 8416
= 17453 17454
spec 6611 8350 6612
spec 17455 17278 17456
subst 17283 17319 17285 17452 17457
subst 17283 17285 17272 17316 17458
* 17277 480
* 17280 17261
= 17461 17453
= 17261 1
+ 8448 51
+ 1 7638
= 17297 17465
spec 15 8448 2959
spec 17466 51 17467
s 8448
+ 7638 51
= 1 17470
= 17470 1
+ 8448 0
s 17473
+ 7638 0
s 17475
= 17476 193
add0 8448
law 17478
refl 17474
law 17480
subst 17477 17473 8448 17479 17481
addS 8448 0
law 17483
subst 17472 17474 17469 17482 17484
refl 17464
law 17486
subst 17471 17464 17469 17485 17487
= 17261 193
refl 480
law 17490
subst 17489 70 8448 17378 17491
subst 17463 17469 17464 17488 17492
subst 17463 17464 17278 17468 17493
refl 17460
law 17495
subst 17462 480 17278 17494 17496
* 1 17261
= 17274 17498
= 17273 1
+ 8350 51
spec 17331 51 17332
s 8350
+ 8413 51
= 1 17504
= 17504 1
+ 8350 0
s 17507
+ 8413 0
s 17509
= 17510 193
add0 8350
law 17512
refl 17508
law 17514
subst 17511 17507 8350 17513 17515
addS 8350 0
law 17517
subst 17506 17508 17503 17516 17518
refl 17501
law 17520
subst 17505 17501 17503 17519 17521
= 17273 193
refl 485
law 17524
subst 17523 69 8350 9831 17525
subst 17500 17503 17501 17522 17526
subst 17500 17501 17277 17502 17527
refl 486
law 17529
subst 17499 485 17277 17528 17530
subst 17276 17460 17279 17497 17531
subst 17276 17279 17272 17459 17532
subst 17275 486 17272 17533 17530
+ 17271 51
+ 7638 8413
+ 17286 17536
+ 17537 51
= 17538 1
+ 51 17270
+ 17269 17540
+ 17286 313
+ 51 17295
= 17542 17543
* 17 16024
+ 17545 8
+ 17545 1
+ 5 17547
= 17546 17548
all 17549
spec 34 17269 2959
spec 17550 51 17551
spec 17544 17270 17552
+ 17270 51
+ 17269 17554
+ 17536 51
+ 17286 17556
= 17557 17295
= 17556 1
+ 8448 17277
+ 7638 313
= 17561 17312
spec 17304 51 17305
spec 17562 8350 17563
+ 8448 17501
+ 7638 17504
= 17566 17297
refl 17565
law 17568
subst 17567 17501 17277 17502 17569
+ 17536 1
+ 7638 17329
= 17571 17572
+ 7685 5
+ 17574 1
= 17575 17300
all 17576
spec 23 8448 2959
spec 17577 8350 17578
spec 17573 51 17579
subst 17559 17565 17560 17570 17580
subst 17559 17560 17540 17564 17581
refl 17555
law 17583
subst 17558 17554 17540 17582 17584
+ 17537 1
+ 17286 17571
= 17586 17587
+ 17545 5
+ 17589 1
= 17590 17546
all 17591
spec 23 17269 2959
spec 17592 17270 17593
spec 17588 51 17594
subst 17539 17555 17541 17585 17595
subst 17539 17541 17272 17553 17596
s 17271
= 1 17538
+ 17271 0
s 17600
+ 17537 0
s 17602
= 17603 193
add0 17271
law 17605
refl 17601
law 17607
subst 17604 17600 17271 17606 17608
addS 17271 0
law 17610
subst 17539 17601 17598 17609 17611
refl 17535
law 17613
subst 17599 17535 17598 17612 17614
= 17265 193
= 17264 1
* 1 8350
+ 17618 5
+ 1 17619
* 17 17620
* 5 8413
+ 17622 17
+ 5 17623
* 112 17624
= 17625 1
* 17 17619
+ 70 17627
* 112 17623
+ 148 17629
= 17630 1
+ 8448 17627
+ 7638 17629
= 17633 17297
= 17629 1
* 17 17618
+ 17636 69
* 112 17622
+ 17638 430
= 17639 1
+ 17269 69
+ 17286 430
= 17642 17295
refl 17641
law 17644
subst 17643 69 8350 9831 17645
+ 1 430
= 17639 17647
= 17638 1
* 17 8350
* 1 17650
* 5 16650
= 17652 59
= 16650 1
* 8350 17
spec 9838 17 9839
* 69 17
= 16656 6631
refl 17657
law 17659
subst 17658 69 8350 9831 17660
= 1 16656
* 430 1
* 112 70
= 17663 17664
spec 16234 5 16235
spec 17665 17 17666
subst 17662 17657 17650 17667 17660
subst 17654 17657 17655 17661 17668
subst 17654 17655 17268 17656 17669
refl 17651
law 17671
subst 17653 17650 17268 17670 17672
* 8448 8350
spec 17372 8350 17373
* 70 8350
* 148 8413
= 17677 16000
refl 17676
law 17679
subst 17678 70 8448 17378 17680
= 1 17677
spec 8177 8350 17383
subst 17682 17676 17636 17683 17680
subst 17649 17676 17674 17681 17684
subst 17649 17674 17651 17675 17685
subst 17649 17651 17269 17673 17686
refl 17637
law 17688
subst 17648 17636 17269 17687 17689
subst 17640 17641 17284 17646 17690
+ 17622 1
* 112 17692
+ 17638 335
= 17693 17694
spec 16201 17618 16202
spec 17695 5 17696
subst 17635 17637 17284 17691 17697
refl 17632
law 17699
subst 17634 17627 17284 17698 17700
+ 1 17629
= 17630 17702
refl 17628
law 17704
subst 17703 70 8448 17378 17705
subst 17631 17632 17290 17701 17706
spec 16201 1 16202
spec 8883 17619 17708
subst 17626 17628 17290 17707 17709
subst 17626 17290 17271 17307 17710
= 17264 335
= 17263 1
+ 17619 1
+ 17623 5
= 17715 1
+ 17618 13
+ 17622 8
+ 5 17692
= 17718 17719
* 17 16021
+ 17721 8
+ 17721 1
+ 5 17723
= 17722 17724
all 17725
spec 34 17618 2959
spec 17726 1 17727
spec 17720 5 17728
+ 17618 8
+ 17622 18
= 17731 17692
refl 17730
law 17733
subst 17732 8 13 15605 17734
+ 17623 1
+ 17622 25
= 17736 17737
+ 17721 5
+ 17739 1
= 17740 17722
all 17741
spec 23 17618 2959
spec 17742 5 17743
spec 17738 1 17744
subst 17716 17730 17717 17735 17745
subst 17716 17717 17620 17729 17746
= 17263 13
= 17262 1
* 5 17278
* 17 17281
= 17751 1
+ 5 17618
spec 14770 17618 14771
* 5 8448
+ 5218 17755
* 17 7638
+ 15421 17757
= 17758 1
+ 5 17755
+ 17 17757
= 17761 25
= 17757 1
* 64 17
spec 8403 17 8404
* 59 17
* 69 112
= 17767 6631
refl 17766
law 17769
subst 17768 59 64 8451 17770
= 1 17767
spec 84 17 8456
subst 17772 17766 17755 17773 17770
subst 17763 17766 17764 17771 17774
subst 17763 17764 17618 17765 17775
refl 17760
law 17777
subst 17762 17755 17618 17776 17778
+ 1 17757
= 17758 17780
refl 17756
law 17782
subst 17781 5218 5 15439 17783
subst 17759 17760 17753 17779 17784
spec 15446 8448 15447
subst 17752 17756 17753 17785 17786
subst 17752 17753 17619 17754 17787
= 17262 70
refl 481
law 17790
subst 17789 480 17278 17494 17791
subst 17749 17750 17619 17788 17792
refl 482
law 17794
subst 17748 481 17619 17793 17795
subst 17713 17714 17620 17747 17796
refl 483
law 17798
subst 17712 482 17620 17797 17799
subst 17617 17621 17271 17711 17800
refl 484
law 17802
subst 17616 483 17271 17801 17803
subst 17266 17598 17535 17615 17804
subst 17266 17535 17272 17597 17805
subst 17266 17272 486 17534 17806
gen 17807
gen 17808
gen 17809
mp 490 17260 17810
intro 17811
* 12160 5
* 12770 1
s 17814
= 17813 17815
imp 17816 89
all 17817
imp 17818 89
imp 17819 89
all 17820
imp 17821 89
= 58 446
imp 17823 89
all 17824
spec 13545 193 2959
spec 317 1 2959
mp 317 17826 17827
imp 710 186
imp 13401 17829
spec 16924 17 16925
spec 17830 112 17831
+ 193 5
= 17833 17
spec 499 5 2959
+ 6 17
= 17836 1
+ 51 13
+ 168 5
= 1 17839
= 17839 1
+ 3208 5
= 17842 1
+ 51 18
= 17844 313
refl 6209
law 17846
subst 17845 8 13 15605 17847
+ 3208 1
+ 51 25
= 17849 17850
spec 6211 5 6212
spec 17851 1 17852
subst 17843 6209 17838 17848 17853
= 17839 13
= 168 1
+ 5 51
spec 14770 51 14771
+ 17 51
= 1 17859
= 17859 1
s 4959
s 4961
= 17863 193
refl 17862
law 17865
subst 17864 4959 5 5213 17866
addS 5 0
law 17868
subst 17861 17862 6 17867 17869
refl 17857
law 17871
subst 17860 17857 6 17870 17872
subst 17856 17857 3197 17858 17873
refl 7
law 17875
subst 17855 6 3197 17874 17876
subst 17841 6208 17838 17854 17877
subst 17840 7 17838 17878 17876
+ 313 5
spec 6211 1 6212
spec 6210 5 17881
= 17836 42
= 6 1
+ 1 51
spec 15 1 2959
spec 14 51 17886
= 1 17857
= 17857 1
+ 1 0
s 17890
= 17862 193
add0 1
law 17893
refl 17891
law 17895
subst 17892 17890 1 17894 17896
addS 1 0
law 17898
subst 17889 17891 193 17897 17899
refl 17885
law 17901
subst 17888 17885 193 17900 17902
subst 17884 17885 313 17887 17903
refl 17833
law 17905
subst 17883 193 313 17904 17906
subst 17837 17880 17838 17882 17907
subst 17837 17838 7 17879 17908
subst 17837 7 17 2959 17909
mp 17834 17835 17910
intro 17911
mp 501 17832 17912
mp 1311 17913 2959
mp 4655 17828 17914
* 13699 5
s 17183
= 17916 17917
imp 17918 89
all 17919
imp 17920 89
imp 17921 89
all 17922
imp 17923 89
* 12160 1
* 12159 12159
* 12159 17926
s 17927
= 17925 17928
imp 17929 89
all 17930
= 313 12159
imp 17932 89
all 17933
imp 17934 89
spec 428 458 2959
spec 11148 446 11149
mp 11138 17937 11151
mp 13592 17938 2959
mp 17935 17936 17939
* 638 765
s 17941
* 17942 5
s 17168
= 17943 17944
imp 17945 89
all 17946
imp 17947 89
imp 17948 89
all 17949
imp 17950 89
* 636 17
* 636 13698
* 17952 17953
+ 17954 5
* 13699 17955
= 17956 17917
imp 17957 89
all 17958
imp 17959 89
* 380 12159
* 10656 17961
+ 17962 1
spec 17949 17963 2959
* 12160 17963
* 12770 17962
s 17966
= 17965 17967
spec 17958 17962 2959
= 17956 1
* 12160 17962
+ 17971 17925
* 13699 17954
+ 17973 17916
= 17974 1
+ 17971 17928
* 13698 13698
* 13698 17977
s 17978
+ 17973 17979
= 17980 1
* 591 17962
s 17982
+ 17971 17983
* 12708 17954
s 17985
+ 17973 17986
= 17987 1
+ 12160 591
* 17989 17962
s 17990
+ 13699 12708
* 17992 17954
s 17993
* 1 17954
s 17995
= 17994 17996
= 1 12799
= 12799 1
+ 380 168
* 18000 590
s 18001
+ 636 380
* 18003 597
s 18004
= 18005 1
+ 12159 591
s 18007
= 1 17992
+ 13699 1
+ 13698 1
s 18011
= 18010 18012
spec 11 12159 2959
spec 18013 591 18014
refl 17989
law 18016
subst 18009 17989 18008 18015 18017
= 18005 193
* 18003 1
+ 646 385
= 18020 18021
+ 638 5
* 18023 1
+ 5355 59
= 18024 18025
all 18026
spec 80 380 2959
spec 18027 168 18028
spec 18022 590 18029
refl 18002
law 18031
subst 18019 18001 18007 18030 18032
subst 18006 18008 17989 18018 18033
s 6566
= 12799 18035
s 1446
= 1 18003
addS 380 17
law 18039
refl 18000
law 18041
subst 18038 18000 18037 18040 18042
= 638 193
+ 636 112
= 1 18045
refl 1446
law 18047
subst 18046 1446 127 2959 18048
refl 636
law 18050
subst 18044 127 1446 18049 18051
subst 15575 18037 18000 18043 18052
refl 12770
law 18054
subst 18036 636 18000 18053 18055
subst 17999 18002 17989 18034 18056
subst 17998 12770 17989 18057 18055
refl 17991
law 18059
subst 17997 17989 12770 18058 18060
+ 17971 17982
s 18062
+ 17973 17985
s 18064
= 18065 193
= 1 17993
* 17992 1
* 13699 1
* 12708 1
+ 18069 18070
= 18068 18071
+ 17942 5
* 18073 1
* 17942 1
+ 18075 59
= 18074 18076
all 18077
spec 80 12160 2959
spec 18078 591 18079
spec 18072 17962 18080
refl 17990
law 18082
subst 18067 17990 18062 18081 18083
refl 18063
law 18085
subst 18066 18062 17990 18084 18086
addS 17971 17982
law 18088
subst 17988 18063 17991 18087 18089
subst 17988 17991 17967 18061 18090
+ 17973 193
= 17980 18092
= 1 17985
= 17985 1
* 168 10656
* 590 17961
* 18096 18097
* 597 17953
* 1 18099
= 18100 17978
* 380 17952
= 1 18102
= 18102 1
* 380 278
* 636 11922
= 18106 646
refl 18105
law 18108
subst 18107 278 590 2959 18109
+ 17622 7638
+ 8350 18111
+ 5 18112
= 1 18106
= 18106 1
+ 5 8350
* 3108 18116
* 15554 16004
= 18118 1
+ 18116 18111
+ 16004 1
+ 17 17329
= 18121 18122
spec 15327 8350 15328
spec 18123 18111 18124
* 51 18116
* 112 18116
+ 18126 18127
* 51 16004
* 127 16004
+ 18129 18130
= 18131 1
+ 18116 18127
+ 16004 18130
= 18134 18121
= 18130 1
+ 7638 17622
+ 1 7685
= 17301 18138
spec 15 7638 2959
spec 18139 17622 18140
* 112 8350
+ 148 18142
* 127 8413
+ 146 18144
= 18145 1
+ 7638 18142
+ 7685 18144
= 18148 17301
= 18144 1
* 5 430
* 17 10385
= 18152 70
refl 18151
law 18154
subst 18153 430 8413 16357 18155
* 7638 17
* 7685 1
* 17 8153
= 18158 18159
spec 8178 112 8179
spec 18160 17 18161
* 148 17
* 146 112
= 18164 6631
refl 18163
law 18166
subst 18165 148 7638 16689 18167
= 1 18164
* 146 1
* 127 70
= 18170 18171
spec 8138 5 8139
spec 18172 17 18173
subst 18169 18163 18142 18174 18167
subst 18150 18163 18157 18168 18175
subst 18150 18157 18151 18162 18176
subst 18150 18151 17622 18156 18177
refl 18147
law 18179
subst 18149 18142 17622 18178 18180
+ 1 18144
= 18145 18182
refl 18143
law 18184
subst 18183 148 7638 16689 18185
subst 18146 18147 18137 18181 18186
* 127 25
+ 146 8153
= 18188 18189
* 446 8
+ 8134 8212
= 18191 18192
all 18193
spec 74 112 2959
spec 18194 5 18195
spec 18190 8350 18196
subst 18136 18143 18137 18187 18197
subst 18136 18137 18111 18141 18198
refl 18133
law 18200
subst 18135 18127 18111 18199 18201
+ 1 18130
= 18131 18203
= 18129 1
* 51 8350
+ 244 18206
+ 6533 16734
= 18208 1
+ 5 18206
+ 17 16734
= 18211 25
spec 56 8350 2959
refl 18210
law 18214
subst 18212 18206 8350 18213 18215
+ 1 16734
= 18208 18217
refl 18207
law 18219
subst 18218 244 5 8508 18220
subst 18209 18210 18116 18216 18221
spec 16754 8350 16755
subst 18205 18207 18116 18222 18223
refl 18128
law 18225
subst 18204 18126 18116 18224 18226
subst 18132 18133 18120 18202 18227
spec 16849 18116 16850
subst 18119 18128 18120 18228 18229
subst 18119 18120 18113 18125 18230
* 3108 278
* 15554 11922
= 18233 16847
= 11922 1
* 3208 5
* 3108 17
= 18237 1
+ 244 69
+ 6533 430
= 18240 1
+ 5 69
+ 17 430
= 18243 25
refl 18242
law 18245
subst 18244 69 8350 9831 18246
= 18240 17647
refl 18239
law 18249
subst 18248 244 5 8508 18250
subst 18241 18242 18116 18247 18251
= 16828 16831
spec 6611 17 6612
spec 18253 5 18254
subst 18238 18239 18116 18252 18255
= 11922 8448
= 380 1
spec 13216 51 13217
= 1 3129
= 3129 1
= 3138 193
add0 17
law 18263
refl 17863
law 18265
subst 18262 4961 17 18264 18266
addS 17 0
law 18268
subst 18261 17863 168 18267 18269
refl 17859
law 18271
subst 18260 17859 168 18270 18272
subst 18258 17859 3208 18259 18273
refl 278
law 18275
subst 18257 168 3208 18274 18276
subst 18235 18236 18116 18256 18277
refl 18232
law 18279
subst 18234 278 18116 18278 18280
* 1 11922
= 18106 18282
subst 18283 380 3108 3153 18109
subst 18115 18232 18117 18281 18284
subst 18115 18117 18113 18231 18285
subst 18114 18105 18113 18286 18109
+ 5 7638
* 3208 18288
+ 17 7685
* 3108 18290
= 18291 1
+ 8350 17622
+ 18288 18293
+ 8413 17721
+ 18290 18295
= 18296 1
+ 7638 18293
+ 5 18298
+ 7685 18295
+ 17 18300
= 18301 25
= 18300 1
+ 8350 18137
+ 7685 17721
+ 8413 18305
= 18306 17329
refl 18304
law 18308
subst 18307 18137 18111 18141 18309
+ 7685 17329
+ 8413 17301
= 18311 18312
+ 7640 8
+ 7640 1
+ 5 18315
= 18314 18316
all 18317
spec 34 7638 2959
spec 18318 8350 18319
spec 18313 17622 18320
subst 18303 18304 18112 18310 18321
refl 18299
law 18323
subst 18302 18298 18112 18322 18324
+ 18290 1
+ 17 17301
= 18326 18327
spec 15327 7638 15328
spec 18328 18293 18329
subst 18297 18299 18113 18325 18330
* 51 18288
* 17 18288
+ 18332 18333
* 51 18290
* 112 18290
+ 18335 18336
= 18337 1
+ 18288 18333
+ 18290 18336
= 18340 18326
= 18336 1
+ 69 17757
* 112 7685
+ 430 18344
= 18345 1
+ 8350 17757
+ 8413 18344
= 18348 17329
= 18344 1
* 8350 112
spec 9838 112 9839
* 430 127
= 18353 8254
refl 17767
law 18355
subst 18354 69 8350 9831 18356
= 1 18353
spec 17665 112 17666
subst 18358 17767 17757 18359 18356
subst 18350 17767 18351 18357 18360
subst 18350 18351 17622 18352 18361
refl 18347
law 18363
subst 18349 17757 17622 18362 18364
+ 1 18344
= 18345 18366
refl 18343
law 18368
subst 18367 69 8350 9831 18369
subst 18346 18347 18293 18365 18370
* 112 25
+ 430 335
= 18372 18373
spec 16201 5 16202
spec 18374 7638 18375
subst 18342 18343 18293 18371 18376
refl 18339
law 18378
subst 18341 18333 18293 18377 18379
+ 1 18336
= 18337 18381
= 18335 1
+ 244 17426
* 51 7685
+ 6533 18385
= 18386 1
+ 5 17426
+ 17 18385
= 18389 25
spec 56 7638 2959
refl 18388
law 18392
subst 18390 17426 7638 18391 18393
+ 1 18385
= 18386 18395
refl 18384
law 18397
subst 18396 244 5 8508 18398
subst 18387 18388 18288 18394 18399
spec 16754 7638 16755
subst 18383 18384 18288 18400 18401
refl 18334
law 18403
subst 18382 18332 18288 18402 18404
subst 18338 18339 18294 18380 18405
spec 18253 18288 18254
subst 18292 18334 18294 18406 18407
subst 18292 18294 18113 18331 18408
* 3208 10656
* 3108 17952
= 18411 16828
= 17952 1
* 3108 5
* 15554 17
= 18415 1
+ 244 148
+ 6533 146
= 18418 1
+ 5 148
+ 17 146
= 18421 25
refl 18420
law 18423
subst 18422 148 7638 16689 18424
+ 1 146
= 18418 18426
refl 18417
law 18428
subst 18427 244 5 8508 18429
subst 18419 18420 18288 18425 18430
spec 16849 5 16850
subst 18416 18417 18288 18431 18432
= 17952 8448
refl 10656
law 18435
subst 18434 380 3108 3153 18436
subst 18413 18414 18288 18433 18437
refl 18410
law 18439
subst 18412 10656 18288 18438 18440
* 1 17952
= 18102 18442
refl 18096
law 18444
subst 18443 168 3208 18274 18445
subst 18104 18410 18289 18441 18446
subst 18104 18289 18113 18409 18447
subst 18104 18113 18105 18287 18448
subst 18104 18105 12159 18110 18449
subst 18103 18096 12159 18450 18445
* 13698 1
= 18452 17978
= 1 18099
= 18099 1
* 590 380
* 18456 12159
* 597 636
* 18458 13698
* 1 13698
= 18459 18460
spec 6567 380 6568
refl 18457
law 18463
subst 18461 18456 12159 18462 18464
= 1 18459
* 18458 1
* 597 646
= 18467 18468
spec 8622 380 8623
spec 18469 12159 18470
subst 18466 18457 18097 18471 18464
subst 18455 18457 17926 18465 18472
refl 18097
law 18474
subst 18454 18097 17926 18473 18475
refl 17927
law 18477
subst 18453 17926 18097 18476 18478
subst 18101 12159 18096 18451 18479
* 17952 1
* 12708 18481
* 18102 6565
= 18482 18483
* 12754 59
* 643 8733
= 18485 18486
all 18487
* 6506 59
* 952 70
= 18489 18490
all 18491
all 18492
spec 436 168 2959
spec 18493 590 18494
spec 18488 10656 18495
spec 18484 17961 18496
subst 18095 18098 17927 18480 18497
refl 17982
law 18499
subst 18094 17982 17927 18498 18500
refl 17976
law 18502
subst 18093 17927 17982 18501 18503
subst 17981 17984 17967 18091 18504
+ 17973 1
= 17974 18506
refl 17972
law 18508
subst 18507 17925 17928 2959 18509
subst 17975 17976 17967 18505 18510
+ 17954 1
* 13699 18512
+ 17973 18069
= 18513 18514
* 17942 8
+ 17943 18075
= 18516 18517
all 18518
spec 74 12160 2959
spec 18519 17962 18520
spec 18515 1 18521
subst 17970 17972 17967 18511 18522
mp 17968 17969 18523
intro 18524
mp 17960 17964 18525
intro 18526
mp 17951 2959 18527
intro 18528
gen 18529
mp 17931 17940 18530
intro 18531
dne 18532
mp 17924 2959 18533
intro 18534
gen 18535
mp 17825 17915 18536
intro 18537
dne 18538
mp 17822 2959 18539
intro 18540
gen 18541
mp 233 2959 18542
intro 18543
dne 18544
intro 18545
intro 18546
intro 18547
intro 18548
gen 18549
gen 18550
gen 18551
gen 18552
mp 479 17812 18553
intro 18554
* 10385 69
= 18556 1
* 112 83
* 112 69
* 127 18559
= 18560 1
* 112 8402
* 146 148
= 1 18563
spec 18172 70 18173
refl 432
law 18566
subst 18564 432 18562 18565 18567
= 18560 8153
= 18559 1
* 17 148
= 1 18571
= 18571 1
= 18571 70
refl 8402
law 18575
subst 18574 70 8448 17378 18576
subst 18573 17755 17618 17776 18577
subst 18572 8402 17618 18578 18576
* 17 64
= 18142 1
* 1 69
= 18151 59
refl 18582
law 18584
subst 18583 69 8350 9831 18585
* 8448 5
spec 17372 5 17373
* 70 5
= 18163 8448
refl 18589
law 18591
subst 18590 70 8448 17378 18592
= 1 18163
spec 8177 5 17383
subst 18594 18589 18580 18595 18592
subst 18581 18589 18587 18593 18596
subst 18581 18587 18582 18588 18597
subst 18581 18582 17618 18586 18598
= 18559 335
refl 83
law 18601
subst 18600 59 64 8451 18602
subst 18570 18580 17618 18599 18603
subst 18570 17618 8402 18579 18604
refl 18558
law 18606
subst 18569 83 8402 18605 18607
subst 18561 18562 432 18568 18608
spec 16665 59 16666
subst 18557 18558 432 18609 18610
gen 18611
gen 18612
gen 18613
gen 18614
mp 437 18555 18615
intro 18616
spec 419 1 2959
mp 326 18618 2959
* 17 17267
s 18620
= 979 18621
imp 18622 89
all 18623
imp 18624 89
s 59
* 6 18626
= 18627 423
spec 18623 18626 2959
s 64
* 193 18630
* 1 1
* 1 18632
s 18633
= 18631 18634
subst 4414 5 193 2959 4684
* 6 5
s 18637
* 12396 18638
= 18639 1
+ 18632 18633
+ 18632 18641
+ 18632 18642
+ 1 18643
+ 1 18644
+ 1 18645
+ 51 18646
+ 51 18647
* 193 193
* 193 18649
s 18650
* 6 6
* 6 18652
s 18653
= 1 18654
= 18654 1
+ 18647 51
+ 421 422
+ 421 18658
+ 421 18659
+ 5 18660
+ 5 18661
+ 5 18662
+ 51 18663
+ 18664 51
= 18665 1
+ 18646 51
+ 51 18667
+ 18663 51
+ 51 18669
= 18670 313
= 18669 1
+ 51 18645
+ 1 18673
spec 16784 18645 16786
+ 18645 51
+ 1 18676
+ 18662 51
+ 5 18678
= 18679 8
= 18678 1
+ 51 18644
+ 1 18682
spec 16784 18644 16786
+ 18644 51
+ 1 18685
+ 18661 51
+ 5 18687
= 18688 8
= 18687 1
+ 51 18643
+ 1 18691
spec 16784 18643 16786
+ 18643 51
+ 1 18694
+ 18660 51
+ 5 18696
= 18697 8
= 18696 1
+ 51 18642
+ 18632 18700
+ 421 313
+ 421 1
+ 51 18703
= 18702 18704
+ 17267 8
+ 17267 1
+ 5 18707
= 18706 18708
all 18709
spec 34 18632 2959
spec 18710 51 18711
spec 18705 18642 18712
+ 18642 51
+ 18632 18714
+ 18659 51
+ 421 18716
= 18717 18703
= 18716 1
+ 51 18641
+ 18632 18720
spec 18705 18641 18712
+ 18641 51
+ 18632 18723
+ 18658 51
+ 421 18725
= 18726 18703
= 18725 1
+ 51 18633
+ 18632 18729
spec 18705 18633 18712
+ 18633 51
+ 18632 18732
+ 422 51
+ 421 18734
= 18735 18703
+ 422 1
+ 1 422
= 18737 18738
spec 15 18633 2959
spec 18739 51 18740
refl 18733
law 18742
subst 18736 18732 18729 18741 18743
+ 18658 1
+ 421 18737
= 18745 18746
+ 17267 5
+ 18748 1
= 18749 18706
all 18750
spec 23 18632 2959
spec 18751 18633 18752
spec 18747 51 18753
subst 18728 18733 18730 18744 18754
subst 18728 18730 18720 18731 18755
refl 18724
law 18757
subst 18727 18723 18720 18756 18758
+ 18659 1
+ 421 18745
= 18760 18761
spec 18751 18641 18752
spec 18762 51 18763
subst 18719 18724 18721 18759 18764
subst 18719 18721 18700 18722 18765
refl 18715
law 18767
subst 18718 18714 18700 18766 18768
+ 18660 1
+ 421 18760
= 18770 18771
spec 18751 18642 18752
spec 18772 51 18773
subst 18699 18715 18701 18769 18774
subst 18699 18701 18691 18713 18775
refl 18695
law 18777
subst 18698 18694 18691 18776 18778
+ 18661 1
+ 5 18770
= 18780 18781
spec 22 18643 15368
spec 18782 51 18783
subst 18690 18695 18692 18779 18784
subst 18690 18692 18682 18693 18785
refl 18686
law 18787
subst 18689 18685 18682 18786 18788
+ 18662 1
+ 5 18780
= 18790 18791
spec 22 18644 15368
spec 18792 51 18793
subst 18681 18686 18683 18789 18794
subst 18681 18683 18673 18684 18795
refl 18677
law 18797
subst 18680 18676 18673 18796 18798
+ 18663 1
+ 5 18790
= 18800 18801
spec 22 18645 15368
spec 18802 51 18803
subst 18672 18677 18674 18799 18804
subst 18672 18674 18647 18675 18805
refl 18668
law 18807
subst 18671 18667 18647 18806 18808
+ 18664 1
+ 51 18800
= 18810 18811
spec 6211 18646 6212
spec 18812 51 18813
subst 18666 18668 18648 18809 18814
s 18647
= 1 18665
+ 18647 0
s 18818
+ 18664 0
s 18820
= 18821 193
add0 18647
law 18823
refl 18819
law 18825
subst 18822 18818 18647 18824 18826
addS 18647 0
law 18828
subst 18666 18819 18816 18827 18829
refl 18657
law 18831
subst 18817 18657 18816 18830 18832
= 18654 193
= 18653 1
+ 1 18632
+ 1 18836
+ 51 18837
* 313 18838
+ 5 421
+ 5 18840
+ 51 18841
* 3197 18842
= 18843 1
+ 1 18642
+ 18838 18845
+ 5 18659
+ 18842 18847
= 18848 1
+ 18837 18845
+ 51 18850
+ 18841 18847
+ 51 18852
= 18853 313
= 18852 1
+ 18836 18845
+ 1 18856
+ 18840 18847
+ 5 18858
= 18859 8
= 18858 1
+ 18632 18845
+ 1 18862
+ 421 18847
+ 5 18864
= 18865 8
+ 421 8
+ 5 18703
= 18867 18868
spec 18710 1 18711
spec 18869 18642 18870
refl 18863
law 18872
subst 18866 18862 18644 18871 18873
+ 18840 1
= 18875 18868
spec 22 18632 15368
spec 18876 18845 18877
subst 18861 18863 18645 18874 18878
refl 18857
law 18880
subst 18860 18856 18645 18879 18881
+ 18841 1
+ 5 18875
= 18883 18884
spec 22 18836 15368
spec 18885 18845 18886
subst 18855 18857 18646 18882 18887
refl 18851
law 18889
subst 18854 18850 18646 18888 18890
+ 18842 1
+ 51 18883
= 18892 18893
spec 6211 18837 6212
spec 18894 18845 18895
subst 18849 18851 18647 18891 18896
* 51 18838
* 1 18838
+ 18898 18899
* 51 18842
* 5 18842
+ 18901 18902
= 18903 1
+ 18838 18899
+ 18842 18902
= 18906 18892
= 18902 1
* 1 18837
+ 52 18909
* 5 18841
+ 5218 18911
= 18912 1
+ 1 18909
+ 5 18911
= 18915 8
= 18911 1
* 1 18836
+ 18632 18918
* 5 18840
+ 421 18920
= 18921 18703
* 5 8
+ 421 59
= 18923 18924
spec 73 1 15467
spec 18925 18632 18926
refl 18919
law 18928
subst 18922 18918 18641 18927 18929
spec 18925 18836 18926
subst 18917 18919 18642 18930 18931
refl 18914
law 18933
subst 18916 18909 18642 18932 18934
+ 1 18911
= 18912 18936
refl 18910
law 18938
subst 18937 52 1 5221 18939
subst 18913 18914 18845 18935 18940
spec 15481 18837 15482
subst 18908 18910 18845 18941 18942
refl 18905
law 18944
subst 18907 18899 18845 18943 18945
+ 1 18902
= 18903 18947
= 18901 1
* 51 18837
+ 17423 18950
* 51 18841
+ 17423 18952
= 18953 1
+ 51 18950
+ 51 18952
= 18956 313
= 18952 1
* 51 18836
+ 55 18959
* 51 18840
+ 244 18961
= 18962 1
+ 1 18959
+ 5 18961
= 18965 8
= 18961 1
* 51 18632
+ 55 18968
* 51 421
+ 244 18970
= 18971 1
+ 1 18968
+ 5 18970
= 18974 8
spec 56 18632 2959
refl 18973
law 18977
subst 18975 18968 18632 18976 18978
+ 1 18970
= 18971 18980
refl 18969
law 18982
subst 18981 55 1 8902 18983
subst 18972 18973 18836 18979 18984
spec 8331 1 8332
spec 8330 18632 18986
subst 18967 18969 18836 18985 18987
refl 18964
law 18989
subst 18966 18959 18836 18988 18990
+ 1 18961
= 18962 18992
refl 18960
law 18994
subst 18993 55 1 8902 18995
subst 18963 18964 18837 18991 18996
spec 8330 18836 18986
subst 18958 18960 18837 18997 18998
refl 18955
law 19000
subst 18957 18950 18837 18999 19001
+ 1 18952
= 18953 19003
refl 18951
law 19005
subst 19004 17423 51 17438 19006
subst 18954 18955 18838 19002 19007
spec 17445 18837 17446
subst 18949 18951 18838 19008 19009
refl 18900
law 19011
subst 18948 18898 18838 19010 19012
subst 18904 18905 18846 18946 19013
spec 6611 1 6612
spec 6610 18838 19015
subst 18844 18900 18846 19014 19016
subst 18844 18846 18647 18897 19017
* 313 18649
* 3197 18652
= 19020 6608
= 18652 1
* 313 313
* 3197 3197
= 19024 1
+ 313 18836
spec 6210 18836 17881
* 1 313
+ 17443 19028
* 51 3197
* 5 3197
+ 19030 19031
= 19032 1
+ 313 19028
+ 3197 19031
= 19035 6208
= 19031 1
+ 52 18632
+ 5218 421
+ 1 421
= 19039 19040
refl 19038
law 19042
subst 19041 52 1 5221 19043
spec 15481 1 15482
subst 19037 19038 18836 19044 19045
refl 19034
law 19047
subst 19036 19028 18836 19046 19048
+ 1 19031
= 19032 19050
= 19030 1
+ 17423 244
= 19053 1
+ 51 55
+ 51 244
= 19056 313
refl 19055
law 19058
subst 19057 55 1 8902 19059
+ 1 244
= 19053 19061
refl 17444
law 19063
subst 19062 17423 51 17438 19064
subst 19054 19055 313 19060 19065
spec 17445 1 17446
subst 19052 17444 313 19066 19067
refl 19029
law 19069
subst 19051 17443 313 19068 19070
subst 19033 19034 19026 19049 19071
spec 6610 313 19015
subst 19025 19029 19026 19072 19073
subst 19025 19026 18838 19027 19074
* 313 193
* 3197 6
= 19077 6608
refl 19076
law 19079
subst 19078 193 313 17904 19080
* 1 6
= 18652 19082
refl 18649
law 19084
subst 19083 193 313 17904 19085
subst 19022 19076 19023 19081 19086
subst 19022 19023 18838 19075 19087
refl 19019
law 19089
subst 19021 18649 18838 19088 19090
* 1 18652
= 18653 19092
refl 18650
law 19094
subst 19093 193 313 17904 19095
subst 18835 19019 18839 19091 19096
subst 18835 18839 18647 19018 19097
refl 18651
law 19099
subst 18834 18650 18647 19098 19100
subst 18656 18816 18657 18833 19101
subst 18656 18657 18648 18815 19102
subst 18655 18651 18648 19103 19100
+ 51 313
+ 51 18836
* 19105 19106
+ 51 3197
+ 51 18840
* 19108 19109
= 19110 1
+ 1 18845
+ 51 19112
+ 19106 19113
+ 5 18847
+ 51 19115
+ 19109 19116
= 19117 1
+ 18836 19113
+ 51 19119
+ 18840 19116
+ 51 19121
= 19122 313
= 19121 1
+ 18632 19113
+ 1 19125
+ 421 19116
+ 5 19127
= 19128 8
= 19127 1
+ 18632 19112
+ 51 19131
+ 421 19115
+ 51 19133
= 19134 313
= 19133 1
spec 18869 18845 18870
subst 19136 18863 18645 18874 19137
refl 19132
law 19139
subst 19135 19131 18645 19138 19140
spec 18705 19112 18712
subst 19130 19132 18673 19141 19142
refl 19126
law 19144
subst 19129 19125 18673 19143 19145
spec 18876 19113 18877
subst 19124 19126 18674 19146 19147
subst 19124 18674 18647 18675 19148
refl 19120
law 19150
subst 19123 19119 18647 19149 19151
+ 19109 1
+ 51 18875
= 19153 19154
spec 6211 18836 6212
spec 19155 19113 19156
subst 19118 19120 18648 19152 19157
* 51 19106
* 313 19106
+ 19159 19160
* 51 19109
* 3197 19109
+ 19162 19163
= 19164 1
+ 19106 19160
+ 19109 19163
= 19167 19153
= 19163 1
+ 1 18641
+ 19106 19170
+ 5 18658
+ 19109 19172
= 19173 1
+ 18836 19170
+ 51 19175
+ 18840 19172
+ 51 19177
= 19178 313
= 19177 1
+ 18632 19170
+ 1 19181
+ 421 19172
+ 5 19183
= 19184 8
spec 18869 18641 18870
refl 19182
law 19187
subst 19185 19181 18845 19186 19188
spec 18876 19170 18877
subst 19180 19182 19112 19189 19190
refl 19176
law 19192
subst 19179 19175 19112 19191 19193
spec 19155 19170 19156
subst 19174 19176 19113 19194 19195
* 1 19106
+ 19159 19197
* 5 19109
+ 19162 19199
= 19200 1
+ 19106 19197
+ 19109 19199
= 19203 19153
= 19199 1
+ 52 18918
+ 5218 18920
= 19207 1
+ 1 18918
+ 5 18920
= 19210 8
refl 19209
law 19212
subst 19211 18918 18641 18927 19213
+ 1 18920
= 19207 19215
refl 19206
law 19217
subst 19216 52 1 5221 19218
subst 19208 19209 19170 19214 19219
spec 15481 18836 15482
subst 19205 19206 19170 19220 19221
refl 19202
law 19223
subst 19204 19197 19170 19222 19224
+ 1 19199
= 19200 19226
= 19162 1
+ 17423 18959
+ 17423 18961
= 19230 1
+ 51 18959
+ 51 18961
= 19233 313
refl 19232
law 19235
subst 19234 18959 18836 18988 19236
= 19230 18992
refl 19229
law 19239
subst 19238 17423 51 17438 19240
subst 19231 19232 19106 19237 19241
spec 17445 18836 17446
subst 19228 19229 19106 19242 19243
refl 19198
law 19245
subst 19227 19159 19106 19244 19246
subst 19201 19202 19171 19225 19247
spec 6610 19106 19015
subst 19169 19198 19171 19248 19249
subst 19169 19171 19113 19196 19250
refl 19166
law 19252
subst 19168 19160 19113 19251 19253
+ 1 19163
= 19164 19255
refl 19161
law 19257
subst 19256 19159 19106 19244 19258
subst 19165 19166 19114 19254 19259
* 19108 1
+ 55 6608
= 19261 19262
spec 6611 313 6612
spec 19263 19106 19264
subst 19111 19161 19114 19260 19265
subst 19111 19114 18648 19158 19266
* 193 1
s 19268
* 19105 19269
* 19108 18638
= 19271 19261
= 18638 1
+ 18836 51
+ 18840 51
= 19275 1
+ 51 18632
+ 1 19277
spec 16784 18632 16786
+ 18632 51
+ 1 19280
+ 421 51
+ 5 19282
= 19283 8
= 18703 19040
spec 15 18632 2959
spec 19285 51 19286
refl 19281
law 19288
subst 19284 19280 19277 19287 19289
spec 18876 51 18877
subst 19276 19281 19278 19290 19291
subst 19276 19278 19106 19279 19292
s 18836
= 1 19275
+ 18836 0
s 19296
+ 18840 0
s 19298
= 19299 193
add0 18836
law 19301
refl 19297
law 19303
subst 19300 19296 18836 19302 19304
addS 18836 0
law 19306
subst 19276 19297 19294 19305 19307
refl 19274
law 19309
subst 19295 19274 19294 19308 19310
= 18638 193
= 18637 1
* 313 1
* 3197 5
= 19315 1
+ 55 18632
+ 244 421
= 19318 19040
refl 19317
law 19320
subst 19319 55 1 8902 19321
spec 6610 1 19015
subst 19316 19317 18836 19322 19323
= 18637 64
refl 19268
law 19326
subst 19325 193 313 17904 19327
subst 19313 19314 18836 19324 19328
refl 19269
law 19330
subst 19312 19268 18836 19329 19331
subst 19273 19294 19274 19311 19332
subst 19273 19274 19106 19293 19333
refl 19270
law 19335
subst 19272 19269 19106 19334 19336
* 1 18638
= 18639 19338
s 193
= 12396 1
+ 313 51
+ 3197 51
= 19343 1
+ 51 17885
+ 51 17857
= 19346 313
refl 19345
law 19348
subst 19347 17885 313 17887 19349
spec 6210 51 17881
subst 19344 19345 19105 19350 19351
s 313
= 1 19343
+ 313 0
s 19355
+ 3197 0
s 19357
= 19358 193
add0 313
law 19360
refl 19356
law 19362
subst 19359 19355 313 19361 19363
addS 313 0
law 19365
subst 19344 19356 19353 19364 19366
refl 19342
law 19368
subst 19354 19342 19353 19367 19369
= 12396 193
refl 19340
law 19372
subst 19371 193 313 17904 19373
subst 19341 19353 19342 19370 19374
subst 19341 19342 19105 19352 19375
* 19340 19269
refl 19377
law 19378
subst 19339 19340 19105 19376 19379
subst 18640 19270 19107 19337 19380
subst 18640 19107 18648 19267 19381
subst 18640 18648 18651 19104 19382
subst 18635 193 5 18636 19383
mp 18628 18629 19384
intro 19385
mp 18625 2959 19386
intro 19387
gen 19388
mp 196 18619 19389
intro 19390
dne 19391
intro 19392
gen 19393
mp 429 18617 19394
intro 19395
spec 198 1 2959
spec 9747 1 9748
mp 326 19398 2959
subst 3375 1 0 2959 3384
mp 9745 19399 19400
intro 19401
mp 192 19397 19402
intro 19403
gen 19404
mp 420 19396 19405
intro 19406
imp 407 89
all 19408
= 14085 17
imp 19410 89
all 19411
imp 19412 89
imp 19413 89
imp 691 19414
imp 19415 89
imp 19416 89
all 19417
imp 19418 89
* 193 5
spec 397 19420 2959
spec 19419 17 19421
imp 699 89
all 19423
imp 19424 89
spec 19423 1 2959
imp 14092 699
* 459 1
+ 19428 5
= 19429 590
imp 19430 89
all 19431
imp 19432 89
imp 19433 89
imp 11887 19434
imp 19435 89
imp 19436 11896
all 19437
= 400 597
imp 19439 89
all 19440
imp 19441 89
imp 19442 89
imp 268 19443
imp 19444 89
= 597 270
imp 19446 89
all 19447
imp 19448 89
imp 19449 89
imp 268 19450
imp 19451 89
imp 19445 19452
all 19453
all 19454
spec 411 112 2959
spec 19455 17 19456
spec 19438 5 19457
spec 19427 1 19458
mp 407 19459 2959
mp 277 19426 19460
intro 19461
mp 19425 2959 19462
intro 19463
gen 19464
mp 19409 19422 19465
intro 19466
dne 19467
gen 19468
gen 19469
gen 19470
mp 418 19407 19471
intro 19472
mp 406 2959 14231
intro 19474
dne 19475
mp 268 2959 19476
mp 404 2959 2959
intro 19478
intro 19479
mp 406 2959 19480
intro 19481
dne 19482
spec 542 1 2959
= 1 14244
subst 19485 400 127 2959 14252
subst 10619 400 270 14253 19486
mp 271 19484 19487
intro 19488
mp 544 2959 19489
intro 19490
gen 19491
mp 403 19483 19492
intro 19493
dne 19494
mp 274 19477 19495
intro 19496
intro 19497
gen 19498
gen 19499
gen 19500
gen 19501
mp 412 19473 19502
intro 19503
= 386 168
imp 19505 89
all 19506
imp 19507 89
imp 19508 89
imp 384 19509
imp 19510 89
imp 19511 89
all 19512
imp 19513 89
imp 396 19514
all 19515
= 7 168
imp 19517 89
all 19518
imp 19519 89
+ 979 5
= 19521 0
imp 19522 89
all 19523
imp 19524 89
imp 19525 89
imp 19520 19526
imp 19527 89
imp 19528 89
all 19529
imp 19530 89
ind 396
+ 58 0
= 19533 0
imp 19534 89
all 19535
imp 19536 89
imp 19537 89
imp 317 19538
imp 19539 89
spec 19529 0 2959
mp 317 2959 17827
* 193 0
+ 19543 0
= 19544 0
spec 19535 0 2959
* 6 0
+ 19547 0
= 19548 1
mul0 193
law 19550
add0 19543
law 19552
subst 19549 19543 0 19551 19553
mp 19545 19546 19554
intro 19555
mp 19537 19542 19556
intro 19557
mp 19540 19541 19558
intro 19559
mp 19531 19532 19560
+ 646 5
= 19562 380
imp 19563 89
all 19564
imp 19565 89
imp 19566 89
imp 4729 19567
imp 19568 89
imp 19569 89
all 19570
imp 19571 89
mp 390 2959 2959
intro 19573
intro 19574
mp 392 2959 19575
intro 19576
dne 19577
+ 5355 5
= 19579 636
imp 19580 89
all 19581
imp 19582 89
imp 19583 89
imp 17026 19584
imp 19585 89
imp 19586 89
all 19587
imp 19588 89
= 6 380
imp 19590 89
= 12099 636
imp 19592 89
all 19593
imp 19594 89
+ 646 168
= 19596 380
imp 19597 89
all 19598
imp 19599 89
imp 19600 89
imp 19595 19601
imp 19602 89
spec 19587 6 2959
imp 17856 89
= 12104 5
imp 19606 89
all 19607
imp 19608 89
imp 19605 19609
imp 3283 19610
spec 210 6 2959
spec 19611 380 19612
mp 13418 19613 2959
mp 19591 19614 2959
mp 19595 2959 19615
+ 385 6
= 19617 168
spec 19598 1 2959
+ 643 168
= 19620 1
s 386
s 14274
= 19623 193
refl 19622
law 19625
subst 19624 386 17 2959 19626
addS 385 5
law 19628
subst 19621 19622 168 19627 19629
mp 19618 19619 19630
intro 19631
mp 19600 19616 19632
intro 19633
mp 19603 19604 19634
intro 19635
mp 19589 2959 19636
intro 19637
+ 646 0
= 19639 380
imp 19640 89
all 19641
imp 19642 89
imp 19643 89
imp 11142 19644
imp 19645 89
spec 19587 0 2959
spec 317 112 2959
mp 11142 2959 19648
* 380 193
+ 19650 0
= 19651 168
spec 19641 193 2959
+ 14673 0
= 19654 1
+ 385 380
= 14518 1
+ 64 1
+ 64 168
= 19658 19659
= 1 168
refl 6
law 19662
subst 19661 6 380 2959 19663
subst 3106 380 6 19664 3156
+ 58 6
refl 19666
law 19667
subst 19660 6 380 19665 19668
subst 19657 19617 168 19630 19669
mulS 380 1
law 19671
add0 19650
law 19673
subst 19655 19650 19656 19672 19674
subst 19655 19656 168 19670 19675
mp 19652 19653 19676
intro 19677
mp 19643 19649 19678
intro 19679
mp 19646 19647 19680
intro 19681
mp 19589 2959 19682
intro 19683
mp 19591 19638 19684
intro 19685
dne 19686
mp 19589 2959 19687
intro 19688
gen 19689
mp 389 19578 19690
intro 19691
dne 19692
intro 19693
mp 392 2959 14409
intro 19695
dne 19696
mp 384 19694 19697
mp 19572 2959 19698
intro 19699
gen 19700
mp 395 2959 19701
intro 19702
dne 19703
intro 19704
gen 19705
mp 19516 19561 19706
gen 19707
mp 398 19504 19708
intro 19709
= 8 380
imp 19711 89
all 19712
imp 19713 89
imp 19714 365
imp 326 19715
all 19716
imp 19717 369
imp 19718 89
imp 19719 89
imp 326 19720
imp 19721 89
imp 19722 89
all 19723
imp 19724 89
imp 377 19725
all 19726
imp 216 89
all 19728
imp 19729 89
imp 19730 365
imp 326 19731
all 19732
imp 19733 200
imp 19734 89
imp 19735 89
imp 326 19736
imp 19737 89
imp 19738 89
all 19739
imp 19740 89
ind 377
= 59 168
imp 19743 89
all 19744
imp 19745 89
imp 19730 19746
imp 326 19747
all 19748
imp 102 89
imp 19749 19750
imp 19751 89
imp 19752 89
imp 317 19753
imp 19754 89
spec 19739 193 2959
= 313 0
imp 19757 89
all 19758
imp 19759 89
spec 181 0 2959
imp 108 326
imp 322 19762
all 19763
spec 125 51 2959
spec 19764 1 19765
spec 19763 0 19766
mp 326 19767 2959
mp 19730 19768 2959
mp 19760 19761 19769
intro 19770
dne 19771
intro 19772
intro 19773
gen 19774
mp 19749 2959 19775
mp 102 19776 14067
intro 19777
mp 19752 19542 19778
intro 19779
mp 19755 19756 19780
intro 19781
mp 19741 19742 19782
= 8 636
imp 19784 89
all 19785
imp 19786 89
imp 19787 365
imp 326 19788
all 19789
imp 710 89
imp 19790 19791
imp 19792 89
imp 19793 89
imp 326 19794
imp 19795 89
imp 19796 89
all 19797
imp 19798 89
* 5 168
= 313 19800
imp 19801 89
all 19802
imp 19803 89
* 17 380
= 59 19805
imp 19806 89
all 19807
imp 19808 89
imp 19714 19809
imp 326 19810
all 19811
= 113 19800
imp 19813 89
all 19814
imp 19815 89
imp 19816 89
imp 19812 19817
imp 19818 89
imp 19819 89
imp 19804 19820
imp 19821 89
spec 19797 19082 2959
= 313 168
imp 19824 89
all 19825
imp 19826 89
spec 333 1 2959
spec 332 6 19828
mp 326 19829 2959
spec 317 5 2959
mp 19827 19830 19831
mp 19804 2959 19832
imp 19661 89
= 70 112
imp 19835 89
all 19836
imp 19837 89
= 70 148
imp 19839 89
all 19840
imp 19841 89
imp 19838 19842
spec 346 1 2959
spec 345 5 19844
spec 19843 168 19845
imp 445 494
imp 326 19847
spec 19848 1 2959
mp 326 19849 2959
spec 348 17 17149
spec 209 168 17147
mp 19714 19852 2959
mp 19834 19853 2959
mp 384 19851 19854
mp 361 19850 19855
mp 365 19846 19856
mp 19809 2959 19857
intro 19858
= 64 19800
spec 19807 5 2959
= 8448 19805
subst 3375 1 168 2959 3384
* 1 380
= 385 19864
spec 66 168 2959
spec 19865 5 19866
subst 19862 168 1 19863 19867
mp 19860 19861 19868
intro 19869
mp 19809 2959 19870
intro 19871
mp 19834 19859 19872
intro 19873
dne 19874
intro 19875
intro 19876
gen 19877
mp 19812 2959 19878
= 8 19800
imp 19880 89
all 19881
imp 19882 89
spec 13209 1 13210
spec 14907 19082 19884
mp 121 19885 2959
spec 356 1 2959
spec 355 6 19887
mp 19827 19888 19831
mp 19883 19886 19889
mp 19816 19879 19890
intro 19891
mp 19819 19833 19892
intro 19893
mp 19822 19823 19894
intro 19895
intro 19896
mp 121 2959 2959
intro 19898
intro 19899
mp 370 2959 19900
intro 19901
dne 19902
mp 121 19897 19903
intro 19904
mp 368 2959 2959
intro 19906
intro 19907
mp 370 2959 19908
intro 19909
dne 19910
mp 368 19905 19911
intro 19912
mp 371 2959 2959
intro 19914
intro 19915
mp 373 2959 19916
intro 19917
dne 19918
mp 371 19913 19919
intro 19920
mp 373 2959 13379
intro 19922
dne 19923
mp 326 19921 19924
intro 19925
mp 374 19926 2959
mp 19799 2959 19927
intro 19928
gen 19929
mp 376 2959 19930
intro 19931
dne 19932
intro 19933
gen 19934
mp 19727 19783 19935
gen 19936
mp 379 19710 19937
intro 19938
+ 15421 1
= 19940 69
imp 19941 89
all 19942
imp 19943 89
= 25 15421
imp 19945 89
all 19946
imp 19947 89
= 113 16187
imp 19949 89
all 19950
imp 19951 89
+ 16187 1
= 19953 5
imp 19954 89
all 19955
imp 19956 89
imp 19957 121
imp 19952 19958
spec 14908 5218 14909
spec 19959 59 19960
= 5 5218
imp 3224 121
spec 110 5 2959
spec 19963 5218 19964
= 1 15421
refl 5218
law 19967
subst 19966 5218 5 15439 19968
mp 19962 19965 19969
mp 19948 19961 19970
= 19953 148
imp 19972 89
all 19973
imp 19974 89
imp 326 19975
imp 4423 19976
= 147 16198
imp 19978 89
all 19979
imp 19980 89
imp 108 19981
imp 4479 19982
all 19983
= 3346 112
imp 19985 89
all 19986
imp 19987 89
+ 6553 1
= 19989 148
imp 19990 89
all 19991
imp 19992 89
imp 108 19993
imp 19988 19994
all 19995
all 19996
spec 157 5 2959
spec 19997 5 19998
spec 19984 51 19999
spec 19977 1 20000
mp 4931 20001 13412
mp 326 20002 2959
mp 19944 19971 20003
intro 20004
gen 20005
gen 20006
mp 357 19939 20007
intro 20008
+ 17859 1
= 20010 17857
imp 20011 89
all 20012
imp 20013 89
= 6684 18
imp 20015 89
all 20016
imp 20017 89
imp 20018 14905
all 20019
spec 166 5 2959
spec 20020 1 20021
spec 164 51 20022
= 169 17857
imp 20024 89
all 20025
imp 20026 89
= 20010 168
imp 20028 89
all 20029
imp 20030 89
+ 3129 1
= 20032 380
imp 20033 89
all 20034
imp 20035 89
= 20032 5
imp 20037 89
all 20038
imp 20039 89
imp 3283 20040
imp 20036 20041
+ 3134 1
= 20043 17
imp 20044 89
all 20045
imp 20046 89
= 20043 5
imp 20048 89
all 20049
imp 20050 89
imp 108 20051
imp 20047 20052
all 20053
spec 125 17857 2959
spec 20054 6 20055
spec 20042 17885 20056
= 17857 6
imp 17861 20040
spec 110 17857 2959
spec 20059 6 20060
subst 19661 6 3197 17874 19663
subst 17861 3197 6 20062 17858
mp 20058 20061 20063
mp 20031 20057 20064
= 7 17857
imp 20066 89
all 20067
imp 20068 89
= 740 168
imp 20070 89
all 20071
imp 20072 89
imp 186 3283
imp 20073 20074
spec 4909 193 4910
spec 20075 17885 20076
mp 173 20077 2959
= 193 17885
imp 17884 186
spec 110 193 2959
spec 20080 17885 20081
subst 17888 17885 313 17887 17902
subst 17884 313 17885 20083 17904
mp 20079 20082 20084
mp 20069 20078 20085
mp 20027 20065 20086
mp 20014 20023 20087
intro 20088
gen 20089
gen 20090
mp 350 20009 20091
intro 20092
= 8153 430
imp 20094 89
all 20095
imp 20096 89
* 112 64
= 20098 69
spec 20095 64 2959
* 127 8350
= 20101 1
* 335 5
* 16198 17
= 20104 8448
refl 20103
law 20106
subst 20105 335 17 2959 20107
= 1 20104
spec 8138 1 8139
spec 16233 5 20110
subst 20109 20103 20098 20111 20107
subst 20102 20103 69 20108 20112
mp 20099 20100 20113
intro 20114
mp 20097 2959 20115
intro 20116
gen 20117
mp 338 2959 20118
intro 20119
dne 20120
intro 20121
gen 20122
gen 20123
gen 20124
mp 347 20093 20125
intro 20126
+ 17423 1
= 20128 69
imp 20129 89
all 20130
imp 20131 89
= 313 17423
imp 20133 89
all 20134
imp 20135 89
= 20128 5
imp 20137 89
all 20138
imp 20139 89
imp 20140 326
imp 20136 20141
spec 19764 17423 19765
spec 20142 59 20143
= 51 17423
= 51 1
imp 20146 326
spec 110 51 2959
spec 20147 17423 20148
= 1 17423
refl 17423
law 20151
subst 20150 17423 51 17438 20152
mp 20145 20149 20153
mp 20136 20144 20154
= 20128 148
imp 20156 89
all 20157
imp 20158 89
imp 326 20159
imp 571 20160
= 14965 16198
imp 20162 89
all 20163
imp 20164 89
imp 108 20165
imp 441 20166
all 20167
spec 14980 5 14981
spec 20168 51 20169
spec 20161 1 20170
mp 322 20171 2959
mp 326 20172 2959
mp 20132 20155 20173
intro 20174
intro 20175
gen 20176
gen 20177
mp 334 20127 20178
intro 20179
imp 97 317
spec 175 0 2959
spec 20181 1 20182
mp 97 20183 16929
gen 20184
mp 318 20180 20185
intro 20186
= 51 251
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
imp 249 20192
imp 20193 89
= 51 270
imp 20195 89
all 20196
imp 20197 89
imp 20198 89
imp 268 20199
imp 20200 89
= 51 289
imp 20202 89
all 20203
imp 20204 89
imp 20205 89
imp 287 20206
imp 20207 89
imp 20201 20208
imp 262 20209
all 20210
all 20211
imp 20194 89
imp 20212 20213
imp 20214 89
imp 20215 89
imp 20194 20216
imp 20217 89
imp 20218 89
all 20219
imp 20220 89
spec 310 51 2959
s 17423
= 243 20223
imp 20224 89
all 20225
imp 20226 89
* 1 20223
+ 20228 51
= 51 20229
imp 20230 89
all 20231
imp 20232 89
imp 20233 89
imp 20227 20234
imp 20235 89
* 168 51
s 20237
= 7 20238
imp 20239 89
all 20240
imp 20241 89
* 1 20238
+ 20243 5
= 51 20244
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
imp 20242 20249
imp 20250 89
* 281 51
s 20252
= 280 20253
imp 20254 89
all 20255
imp 20256 89
* 1 20253
+ 20258 278
= 51 20259
imp 20260 89
all 20261
imp 20262 89
imp 20263 89
imp 20257 20264
imp 20265 89
imp 20251 20266
imp 262 20267
all 20268
all 20269
imp 20236 89
imp 20270 20271
imp 20272 89
imp 20273 89
imp 20236 20274
imp 20275 89
spec 20219 51 2959
+ 242 0
= 20278 20223
spec 20225 0 2959
= 20278 1
+ 51 51
= 1 20223
= 20223 1
= 1 20282
= 20282 1
+ 51 0
s 20287
= 20288 193
refl 20288
law 20290
subst 20289 20287 51 4740 20291
addS 51 0
law 20293
subst 20286 20288 242 20292 20294
refl 20282
law 20296
subst 20285 20282 242 20295 20297
= 20223 193
refl 20223
law 20300
subst 20299 17423 51 17438 20301
subst 20284 242 20282 20298 20302
subst 20283 20223 20282 20303 20301
+ 20282 0
add0 20282
law 20306
= 20278 17890
refl 20278
law 20309
subst 20308 242 20282 20298 20310
subst 20281 20305 20282 20307 20311
subst 20281 20282 20223 20304 20312
mp 20279 20280 20313
intro 20314
mp 20227 2959 20315
* 0 20223
+ 20317 51
= 51 20318
spec 20231 0 2959
= 1 20318
= 20318 1
+ 0 51
spec 3 51 2959
= 20318 17885
= 20317 1
* 0 20282
spec 49 20282 2959
= 20317 48
refl 20317
law 20330
subst 20329 20223 20282 20303 20331
subst 20326 20327 0 20328 20332
refl 20318
law 20334
subst 20325 20317 0 20333 20335
subst 20322 20323 51 20324 20336
subst 20321 20318 51 20337 20335
mp 20319 20320 20338
intro 20339
mp 20233 20316 20340
intro 20341
mp 20236 2959 20342
mp 20270 2959 13469
mp 20236 20344 20342
intro 20345
mp 20273 20343 20346
intro 20347
mp 20276 20277 20348
intro 20349
mp 20221 20222 20350
intro 20351
mp 312 20187 20352
intro 20353
mp 186 2959 14749
intro 20355
dne 20356
intro 20357
gen 20358
gen 20359
mp 241 20354 20360
intro 20361
imp 3375 89
spec 209 5 17147
imp 369 361
spec 206 5 2959
spec 20365 1 20366
mp 200 20367 2959
mp 204 20364 20368
spec 19963 1 19964
subst 3375 1 5 2959 3384
mp 104 20370 20371
mp 108 2959 20372
intro 20373
mp 20363 20369 20374
intro 20375
gen 20376
gen 20377
mp 237 20362 20378
intro 20379
imp 117 89
= 221 220
* 112 193
= 220 20383
imp 20384 3941
imp 1311 20385
= 20383 221
imp 20387 3331
imp 14905 20388
all 20389
spec 226 5 2959
spec 20390 17 20391
spec 20386 1 20392
imp 19791 445
spec 206 17 2959
spec 20394 5 20395
mp 20381 20396 2959
mp 457 20393 20397
* 112 6
= 1 20399
refl 220
law 20401
subst 20400 220 221 2959 20402
mp 20382 20398 20403
subst 4414 5 17 20404 4684
mp 37 2959 20405
intro 20406
= 20383 220
imp 20408 3939
imp 132 20409
* 127 193
= 20411 221
= 127 5
imp 20412 20413
imp 13206 20414
all 20415
spec 226 17 2959
spec 20416 5 20417
spec 20410 1 20418
mp 117 20419 2959
mp 222 20420 2959
mp 37 2959 20421
intro 20422
mp 20381 20407 20423
intro 20424
dne 20425
intro 20426
gen 20427
gen 20428
gen 20429
mp 230 20380 20430
intro 20431
= 19082 0
= 127 128
= 1 3139
refl 3137
law 20436
subst 20435 3137 112 3143 20437
subst 20434 0 1 19400 20438
subst 9798 113 17 2959 20439
intro 20440
= 19658 0
= 8437 0
imp 20443 191
spec 218 64 2959
spec 20444 1 20445
+ 8350 5
= 20447 1
= 1 19800
mulS 1 5
law 20450
refl 19082
law 20452
subst 20449 19082 19658 20451 20453
subst 20448 19082 0 2959 20454
mp 20442 20446 20455
mp 191 20441 20456
intro 20457
+ 20399 19082
+ 20399 0
= 20459 20460
+ 1 19800
= 20462 17890
= 19800 0
imp 20463 20464
+ 1 19805
= 20466 13
= 19805 5
imp 20467 20468
all 20469
spec 46 19082 2959
spec 20470 0 20471
spec 20465 20399 20472
* 127 168
+ 20474 19800
= 20475 1
* 113 6
* 6683 168
= 20478 1
* 17 6
* 112 168
= 20481 1
+ 20474 0
= 1 20483
add0 20399
law 20485
refl 20460
law 20487
subst 20484 20460 20399 20486 20488
= 1 20474
refl 20399
law 20491
subst 20490 20399 20480 2959 20492
subst 20482 20399 20460 20489 20493
* 1 168
= 20478 20495
refl 20477
law 20497
subst 20496 113 17 2959 20498
subst 20479 20480 20460 20494 20499
+ 7638 112
+ 64 20501
+ 1 20502
= 1 20478
* 3329 3197
+ 5 127
* 20506 3208
= 20507 1
+ 1 64
+ 20509 20501
+ 18116 1
+ 5 8437
= 20511 20512
spec 22 64 15368
spec 20513 20501 20514
* 1 3197
* 112 3197
+ 20516 20517
* 5 3208
* 127 3208
+ 20519 20520
= 20521 1
+ 20509 20517
+ 18116 20520
= 20524 20511
= 20520 1
+ 112 7638
spec 3131 7638 3132
+ 16187 148
* 127 51
+ 20530 146
= 20531 1
+ 112 148
+ 127 146
= 20534 128
refl 20533
law 20536
subst 20535 148 7638 16689 20537
= 20531 18426
spec 53 112 2959
refl 20529
law 20541
subst 20539 16187 112 20540 20542
subst 20532 20533 20527 20538 20543
* 127 313
+ 20530 8153
= 20545 20546
spec 18194 51 18195
spec 20547 5 20548
subst 20526 20529 20527 20544 20549
subst 20526 20527 20501 20528 20550
refl 20523
law 20552
subst 20525 20517 20501 20551 20553
+ 1 20520
= 20521 20555
= 20519 1
+ 52 64
+ 5218 8350
+ 1 8350
= 20559 20560
refl 20558
law 20562
subst 20561 52 1 5221 20563
spec 15481 5 15482
subst 20557 20558 20509 20564 20565
refl 20518
law 20567
subst 20556 20516 20509 20566 20568
subst 20522 20523 20510 20554 20569
* 20506 1
+ 59 8153
= 20571 20572
spec 79 112 15492
spec 20573 3197 20574
subst 20508 20518 20510 20570 20575
subst 20508 20510 20503 20515 20576
* 3329 6
* 20506 168
= 20579 20571
refl 20578
law 20581
subst 20580 6 3197 17874 20582
spec 3131 1 3132
subst 20496 113 3329 20584 20498
subst 20479 20578 20505 20583 20585
subst 20479 20505 20503 20577 20586
subst 20504 20477 20503 20587 20498
+ 20501 20509
+ 7685 127
+ 20590 18116
= 20591 1
+ 64 112
+ 1 20593
+ 7638 20594
+ 8350 127
+ 5 20596
+ 7685 20597
= 20598 1
+ 7638 20593
+ 1 20600
+ 7685 20596
+ 5 20602
= 20603 8
+ 7685 8437
+ 8350 17301
= 20605 20606
spec 18318 64 18319
spec 20607 112 20608
refl 20601
law 20610
subst 20604 20600 20502 20609 20611
spec 18318 1 18319
spec 17303 20593 20613
subst 20599 20601 20503 20612 20614
+ 112 20509
+ 7638 20616
+ 127 18116
+ 7685 20618
= 20619 17301
= 20618 1
+ 112 64
+ 1 20622
+ 127 8350
+ 5 20624
= 20625 8
spec 3131 64 3132
refl 20623
law 20628
subst 20626 20622 20593 20627 20629
spec 15811 64 15812
subst 20621 20623 20594 20630 20631
refl 20617
law 20633
subst 20620 20616 20594 20632 20634
+ 20590 1
+ 7685 128
= 20636 20637
+ 7640 5
+ 20639 1
= 20640 18314
all 20641
spec 23 7638 2959
spec 20642 112 20643
spec 20638 20509 20644
subst 20592 20617 20595 20635 20645
subst 20592 20595 20503 20615 20646
+ 20501 19082
+ 20590 19800
= 20649 20636
= 19800 1
= 19800 59
subst 20652 6 3197 17874 20453
subst 20651 20516 20509 20566 20653
refl 20648
law 20655
subst 20650 19082 20509 20654 20656
= 20475 20462
= 20474 1
= 20474 8153
subst 20660 6 3197 17874 20492
subst 20659 20517 20501 20551 20661
refl 20459
law 20663
subst 20658 20399 20501 20662 20664
subst 20476 20648 20589 20657 20665
subst 20476 20589 20503 20647 20666
subst 20476 20503 20477 20588 20667
subst 20476 20477 20460 20500 20668
mp 20461 20473 20669
mp 20433 20458 20670
mp 3939 2959 20671
intro 20672
gen 20673
mp 116 2959 20674
intro 20675
dne 20676
intro 20677
intro 20678
gen 20679
gen 20680
gen 20681
mp 227 20432 20682
intro 20683
+ 5 193
= 20685 0
= 193 0
imp 20686 20687
imp 217 20688
all 20689
= 17890 0
imp 20691 1787
ind 217
mp 20692 20693 4894
= 9 0
nz 8
law 20696
s 18
= 20698 1
+ 17 6
= 1 20700
addS 5 1
law 20702
refl 20685
law 20704
subst 20701 20685 9 20703 20705
subst 20699 20685 0 2959 20706
mp 20695 20697 20707
intro 20708
dne 20709
intro 20710
intro 20711
gen 20712
mp 20690 20694 20713
gen 20714
mp 219 20684 20715
intro 20716
spec 12377 1 12378
mp 108 20718 2959
mp 187 20719 2959
mp 186 4912 20720
mp 204 20721 2959
mp 4899 4900 20722
intro 20723
dne 20724
intro 20725
intro 20726
gen 20727
gen 20728
mp 215 20717 20729
intro 20730
mp 192 19397 2959
spec 1303 1 2959
= 4052 1
= 1 133
refl 135
law 20736
subst 20735 135 17 2959 20737
subst 3962 17 135 20738 3964
= 4052 128
+ 51 3329
+ 112 193
+ 127 6
= 1 20743
= 20743 1
+ 112 313
+ 127 3197
= 20747 1
+ 51 113
+ 51 6683
= 20750 313
refl 20749
law 20752
subst 20751 113 3329 20584 20753
+ 127 313
+ 51 128
= 20755 20756
spec 15802 51 15803
spec 20757 1 20758
subst 20748 20749 20741 20754 20759
= 20743 128
refl 20742
law 20762
subst 20761 193 313 17904 20763
subst 20745 20746 20741 20760 20764
subst 20744 20742 20741 20765 20763
+ 3108 1
+ 15554 5
= 20768 1
+ 15554 1
= 20770 20756
spec 6211 112 6212
spec 20771 1 20772
subst 20769 20749 20741 20754 20773
= 4052 13
refl 740
law 20776
subst 20775 380 3108 3153 20777
subst 20734 20767 20741 20774 20778
subst 20734 20741 20742 20766 20779
subst 20740 193 5 18636 20780
subst 20734 135 17 20739 20781
mp 1264 20733 20782
intro 20783
mp 1305 2959 20784
intro 20785
gen 20786
mp 196 20732 20787
intro 20788
dne 20789
mp 1267 2959 20790
intro 20791
= 112 113
= 1 3137
refl 4961
law 20795
subst 20794 4961 17 18264 20796
subst 20793 0 1 19400 20797
subst 3491 25 5 2959 20798
mp 37 2959 20799
intro 20800
dne 20801
mp 1267 2959 20802
intro 20803
mp 192 20792 20804
intro 20805
dne 20806
mp 1267 2959 20807
intro 20808
gen 20809
mp 107 2959 20810
intro 20811
dne 20812
intro 20813
intro 20814
gen 20815
gen 20816
mp 211 20731 20817
intro 20818
= 8 168
imp 20820 89
all 20821
imp 20822 89
imp 238 20823
all 20824
imp 206 20825
all 20826
imp 97 89
imp 20828 19730
all 20829
ind 206
mp 97 2959 16929
intro 20832
dne 20833
intro 20834
gen 20835
mp 20830 20831 20836
= 25 380
imp 20838 89
all 20839
imp 20840 89
spec 175 1 2959
spec 174 17 20842
spec 20394 1 2959
= 637 6
imp 20845 89
all 20846
imp 20847 89
imp 710 20848
spec 175 17 2959
spec 20849 1 20850
mp 121 20851 2959
subst 3947 193 5 18636 20852
mp 1267 2959 20853
intro 20854
mp 369 20844 20855
mp 361 20843 20856
subst 19787 193 5 18636 20857
mp 20841 2959 20858
intro 20859
gen 20860
mp 196 20732 20861
intro 20862
dne 20863
mp 20823 2959 20864
intro 20865
spec 97 6 2959
subst 19714 0 1 19400 20867
mp 20823 2959 20868
intro 20869
mp 192 20866 20870
intro 20871
dne 20872
intro 20873
gen 20874
intro 20875
gen 20876
mp 20827 20837 20877
mp 207 20819 20878
intro 20879
imp 20687 89
= 6 193
imp 20882 89
all 20883
imp 20884 89
imp 20881 20885
imp 198 20886
all 20887
imp 1787 89
= 0 193
imp 20890 89
all 20891
imp 20892 89
imp 20889 20893
ind 198
mp 1787 2959 4893
intro 20896
dne 20897
intro 20898
mp 20894 20895 20899
= 193 193
spec 20883 1 2959
refl 193
law 20903
mp 20901 20902 20904
intro 20905
intro 20906
intro 20907
gen 20908
mp 20888 20900 20909
mp 199 20880 20910
intro 20911
spec 110 1 2959
spec 109 5 20913
subst 4414 5 1 2959 4684
mp 3375 20914 20915
mp 204 4913 20916
mp 4899 4900 20917
intro 20918
intro 20919
gen 20920
gen 20921
mp 190 20912 20922
intro 20923
nz 1
law 20925
= 20685 4959
+ 1 6
= 20928 17890
= 6 0
imp 20929 20930
+ 1 168
= 20932 13
= 168 5
imp 20933 20934
all 20935
spec 46 193 2959
spec 20936 0 20937
spec 20931 5 20938
= 20700 1
= 1 4961
refl 4959
law 20942
subst 20941 4959 5 5213 20943
subst 17841 5 4959 20944 2959
+ 17 3197
= 20946 1
+ 17 313
= 20948 17850
spec 15647 51 15648
spec 20949 1 20950
subst 20947 6209 17838 17848 20951
= 20700 25
subst 20953 193 313 17904 20705
subst 20940 16783 17838 20952 20954
subst 20940 17838 7 17879 20955
subst 20940 7 4959 20945 20956
mp 20927 20939 20957
mp 20687 20926 20958
mp 89 2959 20959
intro 20960
gen 20961
mp 179 2959 20962
intro 20963
dne 20964
intro 20965
gen 20966
mp 182 20924 20967
intro 20968
spec 20071 1 2959
+ 380 5
= 20971 193
subst 3339 25 5 2959 3362
subst 4414 5 25 20973 4684
= 20971 1
+ 51 42
s 25
s 135
= 1 20978
= 20978 1
+ 42 51
+ 5 112
+ 20982 51
= 20983 1
+ 1 3208
spec 16784 17 16786
+ 1 17859
+ 5 3129
= 20988 8
refl 20987
law 20990
subst 20989 17859 3208 18259 20991
+ 20982 1
= 20993 15645
spec 22 17 15368
spec 20994 51 20995
subst 20984 20987 20985 20992 20996
subst 20984 20985 20976 20986 20997
s 42
= 1 20983
+ 42 0
s 21001
+ 20982 0
s 21003
= 21004 193
add0 42
law 21006
refl 21002
law 21008
subst 21005 21001 42 21007 21009
addS 42 0
law 21011
subst 20984 21002 20999 21010 21012
refl 20981
law 21014
subst 21000 20981 20999 21013 21015
= 20978 193
spec 13216 1 13217
refl 20977
law 21019
subst 21017 25 42 21018 21020
subst 20980 20999 20981 21016 21021
subst 20980 20981 20976 20998 21022
subst 20979 20977 20976 21023 21020
+ 3108 5
= 21025 1
+ 51 135
= 21027 313
refl 17850
law 21029
subst 21028 25 42 21018 21030
= 20767 20749
spec 6211 17 6212
spec 21032 1 21033
subst 21026 17850 20976 21031 21034
= 20971 13
refl 169
law 21037
subst 21036 168 3208 18274 21038
subst 20975 17849 20976 21035 21039
subst 20975 20976 20977 21024 21040
subst 20972 25 5 20974 21041
mp 170 20970 21042
intro 21043
mp 20073 2959 21044
intro 21045
gen 21046
mp 107 2959 21047
intro 21048
dne 21049
intro 21050
gen 21051
gen 21052
mp 176 20969 21053
intro 21054
spec 130 1 2959
+ 113 5
= 21057 18
= 6684 113
= 6683 112
imp 21059 21060
= 12916 8
= 12915 5
imp 21062 21063
all 21064
spec 40 113 2959
spec 21065 17 21066
spec 21061 5 21067
+ 6683 17
= 21069 1
+ 1 20982
+ 133 5
= 1 21072
= 21072 1
+ 17 127
+ 21075 5
= 21076 1
+ 5 3329
spec 32 112 15663
+ 17 6683
= 21080 25
refl 15645
law 21082
subst 21081 113 3329 20584 21083
+ 21075 1
+ 17 128
= 21085 21086
spec 15327 112 15328
spec 21087 1 21088
subst 21077 15645 21078 21084 21089
subst 21077 21078 21071 21079 21090
= 21072 13
spec 3131 5 3132
refl 159
law 21094
subst 21092 135 20982 21093 21095
subst 21074 20993 21071 21091 21096
subst 21073 159 21071 21097 21095
+ 3329 5
+ 20506 17
= 21100 1
+ 1 135
+ 5 133
= 21103 8
refl 21102
law 21105
subst 21104 135 20982 21093 21106
+ 20506 1
= 21108 15810
spec 22 112 15368
spec 21109 5 21110
subst 21101 21102 21071 21107 21111
= 21069 42
refl 21057
law 21114
subst 21113 113 3329 20584 21115
subst 21070 21099 21071 21112 21116
subst 21070 21071 159 21098 21117
subst 21070 159 18 2959 21118
mp 21058 21068 21119
mp 114 21056 21120
intro 21121
mp 132 2959 21122
intro 21123
gen 21124
mp 162 2959 21125
intro 21126
dne 21127
intro 21128
gen 21129
gen 21130
gen 21131
mp 167 21055 21132
intro 21133
+ 8142 1
= 21135 146
imp 21136 89
all 21137
imp 21138 89
+ 8144 1
= 21140 8142
imp 21141 89
all 21142
imp 21143 89
+ 7638 8153
+ 8142 21145
= 21146 146
spec 21142 21145 2959
+ 7685 64
+ 8144 21149
= 21150 6631
= 1 15225
refl 553
law 21153
subst 21152 553 127 2959 21154
subst 10570 127 553 21155 10708
* 15225 5
+ 7685 21157
+ 8144 21158
* 15225 1
= 21159 21160
= 1 6683
refl 113
law 21163
subst 21162 113 17 2959 21164
subst 3962 17 113 21165 3964
= 21159 1
+ 7638 7640
+ 8203 21168
+ 64 21169
* 553 113
* 15225 6683
= 1 21172
= 21172 1
+ 5 446
* 21175 3329
+ 17 590
* 21177 20506
= 21178 1
+ 64 7638
+ 8203 7640
+ 21180 21181
+ 8350 7685
+ 8205 7657
+ 21183 21184
= 21185 1
+ 7638 21181
+ 64 21187
+ 7685 21184
+ 8350 21189
= 21190 8437
+ 7685 15299
+ 8205 17301
= 21192 21193
spec 18318 8203 18319
spec 21194 7640 21195
refl 21188
law 21197
subst 21191 21187 21169 21196 21198
+ 21183 1
= 21200 20606
spec 9365 7638 9366
spec 21201 21181 21202
subst 21186 21188 21170 21199 21203
* 5 3329
* 446 3329
+ 21205 21206
* 17 20506
* 590 20506
+ 21208 21209
= 21210 1
+ 21180 21206
+ 21183 21209
= 21213 21200
= 21209 1
+ 8212 8142
+ 8214 8144
= 21217 1
+ 8203 8142
+ 8205 8144
= 21220 15299
refl 21219
law 21222
subst 21221 8142 7640 8147 21223
+ 1 8144
= 21217 21225
refl 21216
law 21227
subst 21226 8212 8203 8218 21228
subst 21218 21219 21181 21224 21229
* 590 8
+ 8214 6575
= 21231 21232
spec 8293 1 8294
spec 21233 112 21234
subst 21215 21216 21181 21230 21235
refl 21212
law 21237
subst 21214 21206 21181 21236 21238
+ 1 21209
= 21210 21240
= 21208 1
+ 59 7638
+ 69 7685
= 21244 18138
refl 21243
law 21246
subst 21245 59 64 8451 21247
spec 72 112 8886
subst 21242 21243 21180 21248 21249
refl 21207
law 21251
subst 21241 21205 21180 21250 21252
subst 21211 21212 21182 21239 21253
* 21177 1
+ 70 6575
= 21255 21256
spec 8485 446 8486
spec 21257 3329 21258
subst 21179 21207 21182 21254 21259
subst 21179 21182 21170 21204 21260
* 21175 113
* 21177 6683
= 21263 21255
refl 21262
law 21265
subst 21264 113 3329 20584 21266
* 1 6683
= 21172 21268
spec 3006 5 3007
refl 21171
law 21271
subst 21269 553 21175 21270 21272
subst 21174 21262 21176 21267 21273
subst 21174 21176 21170 21261 21274
subst 21173 21171 21170 21275 21272
+ 8203 7638
+ 64 21277
+ 7640 21278
+ 8205 7685
+ 8350 21280
+ 7657 21281
= 21282 1
+ 7640 21277
+ 64 21284
+ 7657 21280
+ 8350 21286
= 21287 8437
= 21286 1
+ 7640 7638
+ 8203 21290
+ 7657 7685
+ 8205 21292
= 21293 15299
+ 7657 1
+ 1 7657
= 21295 21296
spec 15 7640 2959
spec 21297 7638 21298
refl 21291
law 21300
subst 21294 21290 21168 21299 21301
+ 7657 15299
+ 8205 21295
= 21303 21304
+ 7679 8
+ 7679 1
+ 5 21307
= 21306 21308
all 21309
spec 34 7640 2959
spec 21310 8203 21311
spec 21305 7638 21312
subst 21289 21291 21169 21302 21313
refl 21285
law 21315
subst 21288 21284 21169 21314 21316
+ 7657 8437
+ 8350 21295
= 21318 21319
spec 21310 64 21311
spec 21320 21277 21321
subst 21283 21285 21170 21317 21322
* 553 1
+ 7638 21324
+ 7640 21325
+ 7657 21158
= 21327 21295
= 21158 1
+ 64 8203
+ 7638 21330
+ 8350 8205
+ 7685 21332
= 21333 1
+ 7638 8203
+ 64 21335
+ 7685 8205
+ 8350 21337
= 21338 8437
spec 18139 8203 18140
refl 21336
law 21341
subst 21339 21335 21277 21340 21342
spec 20607 8203 20608
subst 21334 21336 21278 21343 21344
= 21158 17301
= 21157 1
* 21175 1
* 21177 5
= 21349 1
+ 59 8212
+ 69 8214
= 21352 1
+ 64 8212
+ 8350 8214
= 21355 8437
refl 21354
law 21357
subst 21356 8212 8203 8218 21358
= 21352 8900
refl 21351
law 21361
subst 21360 59 64 8451 21362
subst 21353 21354 21330 21359 21363
spec 21257 1 21258
subst 21350 21351 21330 21364 21365
= 21157 64
refl 21324
law 21368
subst 21367 553 21175 21270 21369
subst 21347 21348 21330 21366 21370
refl 21325
law 21372
subst 21346 21324 21330 21371 21373
subst 21329 21331 21278 21345 21374
refl 21326
law 21376
subst 21328 21325 21278 21375 21377
+ 1 21158
= 21159 21379
+ 8142 21325
refl 21381
law 21382
subst 21380 8142 7640 8147 21383
subst 21167 21326 21279 21378 21384
subst 21167 21279 21170 21323 21385
subst 21167 21170 21171 21276 21386
subst 21161 113 17 21166 21387
subst 21151 553 127 21156 21388
mp 21147 21148 21389
intro 21390
mp 21144 2959 21391
intro 21392
gen 21393
mp 116 2959 21394
intro 21395
dne 21396
mp 21139 2959 21397
intro 21398
gen 21399
mp 131 2959 21400
intro 21401
dne 21402
intro 21403
intro 21404
gen 21405
gen 21406
gen 21407
gen 21408
mp 158 21134 21409
intro 21410
+ 1177 1
= 21412 133
imp 21413 89
all 21414
imp 21415 89
+ 3707 1
= 21417 1177
imp 21418 89
all 21419
imp 21420 89
+ 1177 8
= 21422 133
spec 21419 8 2959
+ 3707 18
= 21425 3329
+ 15225 1
= 21425 21427
= 21425 1
+ 112 446
+ 5 21430
+ 1 21431
+ 553 113
+ 15225 6683
= 1 21434
= 21434 1
+ 21175 3329
+ 21177 20506
= 21438 1
+ 1 21430
+ 5 21440
spec 32 21430 15663
+ 446 3329
+ 5 21443
+ 590 20506
+ 17 21445
= 21446 25
= 21445 1
+ 1 1177
+ 5 3707
= 21450 8
spec 3006 112 3007
refl 21449
law 21453
subst 21451 1177 21430 21452 21454
+ 590 8
+ 5 1030
= 21456 21457
spec 6176 1 6177
spec 21458 112 21459
subst 21448 21449 21440 21455 21460
refl 21444
law 21462
subst 21447 21443 21440 21461 21463
+ 21177 1
+ 17 1030
= 21465 21466
spec 15327 446 15328
spec 21467 3329 21468
subst 21439 21444 21441 21464 21469
subst 21439 21441 21432 21442 21470
+ 21175 113
+ 21177 6683
= 21473 21465
refl 21472
law 21475
subst 21474 113 3329 20584 21476
+ 1 6683
= 21434 21478
refl 21433
law 21480
subst 21479 553 21175 21270 21481
subst 21436 21472 21437 21477 21482
subst 21436 21437 21432 21471 21483
subst 21435 21433 21432 21484 21481
+ 21430 13
+ 127 590
+ 21487 15377
= 21488 1
+ 1 21175
+ 112 21490
+ 5 21177
+ 127 21492
= 21493 1
+ 112 21175
+ 1 21495
+ 127 21177
+ 5 21497
= 21498 8
+ 127 25
= 21500 21086
spec 15802 5 15803
spec 21501 446 21502
refl 21496
law 21504
subst 21499 21495 21431 21503 21505
spec 15811 21175 15812
subst 21494 21496 21432 21506 21507
+ 446 13
+ 112 21509
+ 590 15377
+ 127 21511
= 21512 128
= 21511 1
+ 1 553
+ 5 15225
= 21516 8
refl 21515
law 21518
subst 21517 553 21175 21270 21519
spec 21458 5 21459
subst 21514 21515 21490 21520 21521
refl 21510
law 21523
subst 21513 21509 21490 21522 21524
+ 21487 1
+ 127 1030
= 21526 21527
+ 553 1
= 21529 15799
all 21530
spec 23 112 2959
spec 21531 446 21532
spec 21528 13 21533
subst 21489 21510 21491 21525 21534
subst 21489 21491 21432 21508 21535
+ 21430 8
+ 21487 18
= 21538 21526
refl 21537
law 21540
subst 21539 8 13 15605 21541
+ 1 18
= 21425 21543
refl 21422
law 21545
subst 21544 1177 21430 21452 21546
subst 21429 21537 21486 21542 21547
subst 21429 21486 21432 21536 21548
subst 21429 21432 21433 21485 21549
subst 21428 113 17 21166 21550
subst 21426 553 127 21156 21551
mp 21423 21424 21552
intro 21553
mp 21421 2959 21554
intro 21555
gen 21556
mp 116 2959 21557
intro 21558
dne 21559
mp 21416 2959 21560
intro 21561
gen 21562
mp 131 2959 21563
intro 21564
dne 21565
intro 21566
intro 21567
gen 21568
gen 21569
gen 21570
gen 21571
mp 145 21411 21572
intro 21573
= 6685 17
spec 19986 8 2959
+ 446 18
= 21577 1
= 21577 13
= 1 12915
subst 21580 6683 112 2959 13040
subst 4730 112 6683 21581 4732
+ 1 20506
+ 12915 5
= 1 21584
= 21584 1
+ 13213 5
= 21587 1
+ 5 3130
spec 32 127 15663
+ 17 553
= 21591 25
spec 9345 1 9346
refl 15810
law 21594
subst 21592 128 3130 21593 21595
+ 13213 1
+ 17 3346
= 21597 21598
spec 15327 127 15328
spec 21599 1 21600
subst 21588 15810 21589 21596 21601
subst 21588 21589 21583 21590 21602
= 21584 13
spec 9345 5 9346
refl 6684
law 21606
subst 21604 6683 20506 21605 21607
subst 21586 21108 21583 21603 21608
subst 21585 6684 21583 21609 21607
+ 127 13
+ 446 15377
= 21612 1
+ 5 12915
= 21614 8
refl 21478
law 21616
subst 21615 6683 20506 21605 21617
all 21458
spec 34 127 2959
spec 21619 1 21620
spec 15801 5 21621
subst 21613 21478 21583 21618 21622
= 21577 3346
refl 6685
law 21625
subst 21624 8 13 15605 21626
subst 21578 21611 21583 21623 21627
subst 21578 21583 6684 21610 21628
subst 21579 6683 112 21582 21629
subst 21578 113 17 21166 21630
mp 21575 21576 21631
intro 21632
mp 19988 2959 21633
intro 21634
gen 21635
mp 116 2959 21636
intro 21637
dne 21638
mp 14905 2959 21639
intro 21640
gen 21641
mp 116 2959 21642
intro 21643
dne 21644
intro 21645
intro 21646
gen 21647
gen 21648
gen 21649
mp 126 21574 21650
intro 21651
= 4959 1
spec 106 0 2959
= 4961 1
subst 21655 5 1 2959 5213
mp 21653 21654 21656
intro 21657
intro 21658
gen 21659
gen 21660
mp 111 21652 21661
intro 21662
= 17885 193
spec 100 51 2959
= 1 6
subst 21666 193 313 17904 20904
subst 17889 313 193 21667 17887
mp 21664 21665 21668
intro 21669
gen 21670
mp 103 21663 21671
intro 21672
spec 95 1 2959
spec 3 1 2959
mp 3 21674 21675
intro 21676
gen 21677
mp 98 21673 21678
intro 21679
= 17890 1
spec 90 0 2959
mp 21681 21682 17894
intro 21683
gen 21684
mp 93 21680 21685
intro 21686
* 69 193
* 17 221
= 21688 21689
imp 84 21690
all 21691
* 1 0
* 5 21693
= 1814 21694
ind 84
* 69 0
= 21697 1
* 5 0
* 17 0
= 21700 70
= 1 21699
mul0 1
law 21703
refl 21693
law 21705
subst 21702 21693 0 21704 21706
refl 21699
law 21708
subst 21701 0 21693 21707 21709
= 1 21700
mul0 5
law 21712
subst 21711 21699 0 21713 21709
subst 9745 21699 21694 21710 21714
mul0 59
law 21716
subst 21698 0 21694 21715 21717
mp 21695 21696 21718
* 430 6
= 21720 1
+ 82 69
* 430 5
+ 21723 430
= 21724 1
+ 83 69
+ 18559 430
= 21727 1
+ 59 5
* 17 21729
+ 69 17
* 112 21731
= 21732 335
= 1 20480
mulS 5 1
law 21735
refl 221
law 21737
subst 21734 221 21729 21736 21738
refl 21730
law 21740
subst 21733 21729 221 21739 21741
= 1 21732
+ 69 1
* 112 21744
+ 18559 335
= 21745 21746
spec 16201 59 16202
spec 21747 5 21748
subst 21743 21730 21726 21749 21741
subst 21728 21730 21689 21742 21750
= 21724 17647
refl 21722
law 21753
subst 21752 82 83 2959 21754
subst 21725 21726 21689 21751 21755
mulS 69 1
law 21757
subst 21721 21722 21689 21756 21758
intro 21759
gen 21760
mp 21692 21719 21761
gen 21762
gen 21763
mp 87 21687 21764
intro 21765
* 3337 5
= 21767 1
* 1 18
* 5 3337
= 21770 1
+ 8448 64
+ 7638 8350
= 21773 1
+ 70 64
+ 148 8350
+ 148 1
= 21776 21777
spec 66 1 2959
spec 65 5 21779
refl 21775
law 21781
subst 21778 64 59 21780 21782
= 21773 20560
spec 65 17 21779
refl 21772
law 21786
subst 21784 8448 70 21785 21787
subst 21774 21775 77 21783 21788
* 5 113
+ 7638 59
= 21790 21791
spec 73 17 15467
spec 21792 5 21793
subst 21771 21772 77 21789 21794
* 3337 1
* 1 3337
= 21796 21797
spec 66 18 2959
spec 21798 1 21799
subst 21768 21769 77 21795 21800
gen 21801
gen 21802
gen 21803
mp 81 21766 21804
intro 21805
* 17 20685
+ 69 220
= 21807 21808
imp 72 21809
all 21810
* 5 17890
+ 59 21699
= 21812 21813
ind 72
* 17 4959
= 21816 1
= 69 1
+ 59 0
+ 69 0
= 21820 21744
refl 21819
law 21822
subst 21821 0 21699 21714 21823
= 1 21820
add0 59
law 21826
subst 21825 21819 59 21827 21823
subst 21818 21819 21813 21824 21828
= 21816 70
refl 21812
law 21831
subst 21830 17890 1 17894 21832
subst 21817 59 21813 21829 21833
mp 21814 21815 21834
* 112 20700
= 21836 1
* 17 9
* 112 20698
= 21839 1
+ 68 17
* 112 18
+ 21842 112
= 21843 1
+ 71 17
+ 430 148
+ 21846 112
= 21847 1
+ 70 17
+ 69 21849
+ 148 112
+ 430 21851
+ 430 1
= 21852 21853
mulS 17 1
law 21855
subst 20400 220 21849 21856 20402
refl 21850
law 21858
subst 21854 21849 220 21857 21859
+ 21846 1
+ 430 21777
= 21861 21862
+ 10385 5
+ 21864 1
+ 10385 8
= 21865 21866
all 21867
spec 23 69 2959
spec 21868 70 21869
spec 21863 17 21870
subst 21848 21850 21808 21860 21871
= 21843 3329
refl 21841
law 21874
subst 21873 68 71 2959 21875
subst 21844 21845 21808 21872 21876
mulS 17 8
law 21878
subst 21840 21841 21808 21877 21879
= 21836 335
refl 21807
law 21882
subst 21881 20685 9 20703 21883
subst 21837 21838 21808 21880 21884
intro 21885
gen 21886
mp 21811 21835 21887
gen 21888
gen 21889
mp 75 21806 21890
intro 21891
= 221 19420
imp 65 21893
all 21894
= 21693 48
ind 65
= 21699 1
* 0 5
= 1 21899
spec 49 1 2959
refl 48
law 21902
subst 21900 48 0 21901 21903
subst 21898 0 48 21904 21704
mp 21896 21897 21905
= 20480 1
= 21731 1
+ 64 5
= 1 12393
spec 62 1 2959
spec 61 5 21911
refl 19420
law 21913
subst 21910 19420 21909 21912 21914
= 21731 42
refl 21729
law 21917
subst 21916 59 64 2959 21918
subst 21908 21909 19420 21915 21919
subst 21907 21729 19420 21920 21736
intro 21921
gen 21922
mp 21895 21906 21923
gen 21924
mp 67 21892 21925
intro 21926
* 6 193
+ 221 193
= 21928 21929
imp 61 21930
all 21931
+ 21693 0
= 19543 21933
ind 61
= 19547 1
+ 21699 0
= 1 21937
add0 21693
law 21939
refl 21933
law 21941
subst 21938 21933 21693 21940 21942
subst 9745 21693 21933 21943 21707
subst 21936 0 21933 21944 19551
mp 21934 21935 21945
* 168 6
= 21947 1
+ 278 168
= 21949 1
+ 60 6
+ 69 5
+ 21952 168
= 21953 1
+ 60 5
s 21955
+ 21952 17
s 21957
= 21958 1
+ 21729 1
s 21960
+ 21731 5
s 21962
= 21963 1
+ 21729 193
+ 21731 6
= 21966 20928
refl 21965
law 21968
subst 21967 21729 221 21739 21969
= 1 21966
addS 21729 1
law 21972
subst 21971 21965 21961 21973 21969
subst 21964 21965 21929 21970 21974
= 21958 193
+ 21952 1
+ 21744 5
= 21977 21978
+ 523 1
+ 21853 5
= 21980 21981
all 21982
spec 29 59 2959
spec 21983 1 21984
spec 21979 5 21985
refl 21956
law 21987
subst 21976 21955 21960 21986 21988
subst 21959 21961 21929 21975 21989
addS 60 5
law 21991
subst 21954 21956 21929 21990 21992
= 21949 20932
subst 21994 58 60 2959 19668
subst 21950 21951 21929 21993 21995
mulS 6 1
law 21997
subst 21948 19666 21929 21996 21998
intro 21999
gen 22000
mp 21932 21946 22001
gen 22002
mp 63 21927 22003
intro 22004
* 51 193
= 22006 193
imp 56 22007
all 22008
* 51 0
= 22010 0
ind 56
mul0 51
law 22013
mp 22011 22012 22014
* 51 6
= 22016 1
+ 55 51
+ 244 51
= 22019 1
+ 55 0
s 22021
+ 244 0
s 22023
= 22024 1
s 55
= 245 193
refl 22026
law 22028
subst 22027 55 1 2959 22029
= 22024 193
add0 55
law 22032
refl 22022
law 22034
subst 22031 22021 55 22033 22035
subst 22025 22026 193 22030 22036
addS 55 0
law 22038
subst 22020 22022 193 22037 22039
mulS 51 1
law 22041
subst 22017 22018 193 22040 22042
intro 22043
gen 22044
mp 22009 22015 22045
mp 57 22005 22046
intro 22047
= 5218 1
+ 21693 1
+ 21699 5
= 22051 1
= 22051 13
refl 22050
law 22054
subst 22053 21693 0 21704 22055
subst 22052 2 1 21675 22056
mulS 1 0
law 22058
subst 22049 22050 1 22057 22059
gen 22060
mp 54 22048 22061
intro 22062
* 0 193
= 22064 0
imp 49 22065
all 22066
* 0 0
= 22068 0
ind 49
mul0 0
law 22071
mp 22069 22070 22072
* 0 6
= 22074 1
+ 48 0
+ 21899 0
= 22077 1
add0 48
law 22079
subst 22078 48 0 2959 22080
mulS 0 1
law 22082
subst 22075 22076 0 22081 22083
intro 22084
gen 22085
mp 22067 22073 22086
mp 50 22063 22087
intro 22088
= 113 25
imp 22090 3939
= 128 8
imp 22092 20413
all 22093
spec 40 17 2959
spec 22094 5 22095
spec 22091 1 22096
= 135 1
= 20982 1
spec 14 5 17886
subst 22099 13 8 22100 2959
subst 22098 42 8 22101 21018
mp 36 22097 22102
intro 22103
gen 22104
gen 22105
gen 22106
mp 47 22089 22107
intro 22108
+ 17 193
= 22110 20685
imp 22111 37
imp 38 22112
all 22113
= 4959 17890
imp 22115 104
ind 38
subst 21655 17890 1 17894 2959
subst 3224 4959 1 22118 20944
intro 22119
mp 22116 22117 22120
= 20977 9
inj 25 8
law 22123
+ 112 6
= 22125 1
subst 22126 20685 9 20703 2959
= 1 22125
addS 17 1
law 22129
refl 22110
law 22131
subst 22128 22110 20977 22130 22132
subst 20980 22110 9 22127 22133
mp 22122 22124 22134
mp 36 2959 22135
intro 22136
intro 22137
gen 22138
mp 22114 22121 22139
gen 22140
gen 22141
mp 41 22109 22142
intro 22143
+ 112 18
= 22145 1
+ 3337 5
= 22147 1
+ 15377 1
+ 17 112
+ 22150 1
= 22151 16062
spec 15327 17 15328
spec 22152 1 22153
= 22147 13
spec 13216 5 13217
refl 19
law 22157
subst 22155 18 15377 22156 22158
subst 22148 22149 31 22154 22159
= 1 22147
+ 3337 1
= 22162 16061
spec 6687 5 6688
spec 22163 1 22164
subst 22161 19 20 22165 22158
subst 22146 19 31 22160 22166
gen 22167
gen 22168
gen 22169
mp 35 22144 22170
intro 22171
+ 17 13
+ 135 17
= 1 22174
spec 6687 1 6688
spec 15326 5 22176
refl 26
law 22178
subst 22175 26 22173 22177 22179
= 22145 113
refl 20
law 22182
subst 22181 8 13 15605 22183
subst 22146 22173 26 22180 22184
subst 22148 20 26 22185 22165
gen 22186
gen 22187
gen 22188
mp 30 22172 22189
intro 22190
+ 18 193
+ 17 20685
= 22192 22193
imp 21 22194
all 22195
+ 8 0
+ 5 17890
= 22197 22198
ind 21
+ 18 0
= 22201 1
= 1 4959
refl 17890
law 22204
subst 22203 17890 1 17894 22205
subst 3328 1 17890 22206 4744
add0 8
law 22208
subst 22202 8 22198 22207 22209
mp 22199 22200 22210
+ 3337 6
= 22212 1
s 19
s 22147
= 22215 1
s 20
s 22145
= 22218 1
+ 17 9
+ 112 20698
= 22221 113
refl 22220
law 22223
subst 22222 9 20685 20706 22224
= 1 22221
addS 17 8
law 22227
subst 22226 22220 22217 22228 22224
subst 22219 22220 22193 22225 22229
= 22215 193
refl 22214
law 22232
subst 22231 19 20 2959 22233
subst 22216 22217 22193 22230 22234
addS 18 1
law 22236
subst 22213 22214 22193 22235 22237
intro 22238
gen 22239
mp 22196 22211 22240
gen 22241
gen 22242
mp 24 22191 22243
intro 22244
= 20685 17833
imp 14 22246
all 22247
= 17890 2
ind 14
+ 0 5
= 1 22251
refl 2
law 22253
subst 22252 2 1 21675 22254
subst 21653 1 2 22255 17894
mp 22249 22250 22256
s 13
= 1 17836
spec 11 1 2959
spec 10 5 22260
subst 22259 17833 22258 22261 17906
= 20698 193
refl 9
law 22264
subst 22263 8 13 2959 22265
subst 20699 22258 17833 22262 22266
subst 20940 9 17833 22267 20703
intro 22268
gen 22269
mp 22248 22257 22270
gen 22271
mp 16 22245 22272
intro 22273
+ 6 193
s 20685
= 22275 22276
imp 10 22277
all 22278
+ 193 0
= 22280 17891
ind 10
+ 6 0
= 22283 1
subst 20882 1 17890 22206 20904
add0 193
law 22286
subst 22284 193 17891 22285 22287
mp 22281 22282 22288
+ 168 6
= 22290 1
s 7
s 17839
= 22293 1
s 9
s 20698
= 22296 193
refl 22295
law 22298
subst 22297 9 20685 20706 22299
= 22293 193
refl 22292
law 22302
subst 22301 7 9 2959 22303
subst 22294 22295 22276 22300 22304
addS 6 1
law 22306
subst 22291 22292 22276 22305 22307
intro 22308
gen 22309
mp 22279 22289 22310
gen 22311
mp 12 22274 22312
intro 22313
+ 0 193
= 22315 193
imp 3 22316
all 22317
+ 0 0
= 22319 0
ind 3
mp 22320 22321 4840
+ 0 6
= 22323 1
s 2
s 22251
= 22326 193
refl 22325
law 22328
subst 22327 2 1 2959 22329
addS 0 1
law 22331
subst 22324 22325 193 22330 22332
intro 22333
gen 22334
mp 22318 22322 22335
mp 4 22314 22336"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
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
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ 0) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ 0)) + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n2) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((Nat.succ 0) + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n3) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n3) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n3) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n3) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = n0) → False)) → False) → (((Nat.succ 0) + n5) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n5) + n7) = (n1 + (Nat.succ 0))) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n5) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, ((((((n1 + (Nat.succ 0)) + n7) = n5) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n5) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n4 + n6))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ 0) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = (n1 + (Nat.succ 0)))) → (n2 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ 0)) + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n2) = n8))))))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((Nat.succ 0) + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n3) + n7) = n1)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n3)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n3) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n3)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n3) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n3) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → ((((∃ n7 : Nat, (((Nat.succ 0) + n7) = n0)) → (((Nat.succ 0) + n5) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = (Nat.succ 0))) → (n5 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n5) + n7) = (n1 + (Nat.succ 0)))) → (n6 = 0)) ∧ ((∃ n7 : Nat, (((n1 + (Nat.succ 0)) + n7) = n5)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, ((((n1 + (Nat.succ 0)) + n7) = n5) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n5)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n5) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n5) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = (n1 + (Nat.succ 0)))) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) → (n2 = (n4 + n6))))))))))))))) :=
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
