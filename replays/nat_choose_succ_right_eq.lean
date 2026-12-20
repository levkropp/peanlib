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
z
s 5
+ 4 6
= 3 7
bot
imp 8 9
all 10
imp 11 9
v n2
= 13 5
imp 12 14
+ 7 2
= 16 0
imp 17 9
all 18
imp 19 9
v n7
+ 21 6
v n3
+ 22 23
v n8
= 24 25
s 6
+ 27 2
v n1
* 6 29
s 30
= 28 31
imp 32 9
all 33
imp 34 9
* 2 31
+ 36 6
= 13 37
imp 38 9
all 39
imp 40 9
imp 41 9
imp 35 42
imp 43 9
s 13
+ 45 2
v n13
= 46 47
imp 48 9
all 49
imp 50 9
s 29
+ 52 2
* 45 23
s 54
= 53 55
imp 56 9
all 57
imp 58 9
* 2 55
+ 60 29
= 4 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
* 45 29
s 69
+ 70 2
s 45
* 72 23
s 73
= 71 74
imp 75 9
all 76
imp 77 9
* 2 74
+ 79 69
= 4 80
imp 81 9
all 82
imp 83 9
imp 84 9
imp 78 85
imp 86 9
imp 68 87
imp 51 88
all 89
all 90
v n11
s 92
* 93 29
s 94
= 3 95
imp 96 9
all 97
imp 98 9
* 2 95
+ 100 0
= 13 101
imp 102 9
all 103
imp 104 9
imp 105 9
imp 99 106
imp 107 9
imp 108 9
imp 91 109
imp 110 9
imp 111 9
imp 44 112
imp 113 9
imp 114 9
all 115
imp 116 9
imp 117 9
all 118
imp 119 9
v n12
+ 121 6
= 46 122
imp 123 9
all 124
imp 125 9
imp 126 88
all 127
all 128
s 4
+ 130 2
v n10
+ 132 6
s 133
* 134 29
s 135
= 131 136
imp 137 9
all 138
imp 139 9
* 2 136
+ 141 4
= 13 142
imp 143 9
all 144
imp 145 9
imp 146 9
imp 140 147
imp 148 9
imp 149 9
imp 129 150
imp 151 9
imp 152 9
imp 44 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 158 9
all 159
imp 160 9
= 46 25
imp 162 9
all 163
imp 164 9
imp 165 88
all 166
all 167
s 23
+ 169 2
v n6
s 171
* 172 29
s 173
= 170 174
imp 175 9
all 176
imp 177 9
* 2 174
+ 179 23
= 13 180
imp 181 9
all 182
imp 183 9
imp 184 9
imp 178 185
imp 186 9
imp 187 9
imp 168 188
imp 189 9
imp 190 9
imp 44 191
imp 192 9
imp 193 9
all 194
imp 195 9
imp 196 9
all 197
imp 198 9
* 29 2
* 200 171
= 201 13
imp 202 9
imp 199 203
imp 204 9
imp 205 9
imp 161 206
imp 207 9
imp 208 9
imp 120 209
imp 210 9
imp 211 9
imp 26 212
imp 213 9
imp 214 9
all 215
imp 216 9
imp 217 9
all 218
imp 219 9
imp 220 9
all 221
imp 222 9
imp 223 9
all 224
imp 225 9
imp 20 226
imp 227 9
imp 15 228
imp 229 9
= 3 4
imp 231 9
all 232
imp 233 9
= 29 5
imp 234 235
+ 4 2
= 237 0
imp 238 9
all 239
imp 240 9
+ 21 23
= 242 25
= 46 121
imp 244 9
all 245
imp 246 9
imp 247 88
all 248
all 249
s 132
* 251 29
s 252
= 131 253
imp 254 9
all 255
imp 256 9
* 2 253
+ 258 4
= 13 259
imp 260 9
all 261
imp 262 9
imp 263 9
imp 257 264
imp 265 9
imp 266 9
imp 250 267
imp 268 9
imp 269 9
imp 44 270
imp 271 9
imp 272 9
all 273
imp 274 9
imp 275 9
all 276
imp 277 9
* 200 0
= 279 13
imp 280 9
imp 199 281
imp 282 9
imp 283 9
imp 278 284
imp 285 9
imp 286 9
imp 120 287
imp 288 9
imp 289 9
imp 243 290
imp 291 9
imp 292 9
all 293
imp 294 9
imp 295 9
all 296
imp 297 9
imp 298 9
all 299
imp 300 9
imp 301 9
all 302
imp 303 9
imp 241 304
imp 305 9
imp 236 306
imp 307 9
+ 23 2
= 309 4
imp 241 310
+ 0 2
= 312 4
imp 313 9
all 314
imp 315 9
= 2 5
imp 316 317
imp 318 9
imp 311 319
imp 320 9
+ 23 6
* 13 322
= 323 200
imp 321 324
imp 308 325
imp 230 326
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
+ 380 17
= 1531 127
= 1046 127
imp 1533 89
all 1534
imp 1535 89
imp 1536 1306
= 128 446
imp 1538 89
all 1539
imp 1540 89
+ 597 112
= 1542 765
= 169 1047
imp 1544 89
all 1545
imp 1546 89
imp 1547 297
all 1548
all 1549
* 1450 5
s 1551
= 1046 1552
imp 1553 89
all 1554
imp 1555 89
* 1 1552
+ 1557 446
= 17 1558
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
imp 1556 1563
imp 1564 89
imp 1565 89
imp 1550 1566
imp 1567 89
imp 1568 89
imp 258 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 637 1323
imp 1578 89
all 1579
imp 1580 89
+ 1328 127
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1581 1587
imp 1588 89
imp 1589 89
imp 1320 1590
imp 1591 89
imp 1592 89
imp 258 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 1378
imp 1602 89
imp 1603 89
imp 1577 1604
imp 1605 89
imp 1606 89
imp 1543 1607
imp 1608 89
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1541 1621
imp 1622 89
imp 1537 1623
imp 1624 89
= 1046 636
imp 1626 89
all 1627
imp 1628 89
imp 1629 191
= 637 446
imp 1631 89
all 1632
imp 1633 89
+ 1022 112
= 1635 765
= 637 1424
imp 1637 89
all 1638
imp 1639 89
+ 1429 127
= 17 1641
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
imp 1640 1646
imp 1647 89
imp 1648 89
imp 1421 1649
imp 1650 89
imp 1651 89
imp 258 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
imp 1660 1272
imp 1661 89
imp 1662 89
imp 1577 1663
imp 1664 89
imp 1665 89
imp 1636 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1634 1680
imp 1681 89
imp 1630 1682
imp 1683 89
s 638
+ 1685 1
= 1686 636
imp 1687 89
all 1688
imp 1689 89
imp 1690 216
= 1635 1222
= 169 1048
imp 1693 89
all 1694
imp 1695 89
imp 1696 297
all 1697
all 1698
s 1450
* 1700 5
s 1701
= 1046 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 446
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 89
imp 1699 1716
imp 1717 89
imp 1718 89
imp 258 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
+ 446 127
* 59 1728
= 1729 17
imp 1730 89
imp 1146 1731
imp 1732 89
imp 1733 89
imp 1660 1734
imp 1735 89
imp 1736 89
imp 1727 1737
imp 1738 89
imp 1739 89
imp 1692 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 642 1754
imp 1755 89
imp 1691 1756
imp 1757 89
imp 1684 1758
imp 1625 1759
imp 1532 1760
all 1761
all 1762
all 1763
all 1764
all 1765
imp 1305 191
imp 1372 1272
imp 1768 89
imp 1769 89
imp 1348 1770
imp 1771 89
imp 1772 89
imp 1313 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1311 1787
imp 1788 89
imp 1767 1789
imp 1790 89
imp 1791 104
imp 1402 1792
all 1793
all 1794
all 1795
all 1796
= 51 0
imp 180 1798
+ 127 112
= 1800 127
= 169 798
imp 1802 89
all 1803
imp 1804 89
imp 1805 297
all 1806
all 1807
* 1022 5
s 1809
= 1046 1810
imp 1811 89
all 1812
imp 1813 89
* 1 1810
+ 1815 446
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1814 1821
imp 1822 89
imp 1823 89
imp 1808 1824
imp 1825 89
imp 1826 89
imp 258 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 637 1810
imp 1836 89
all 1837
imp 1838 89
+ 1815 127
= 17 1840
imp 1841 89
all 1842
imp 1843 89
imp 1844 89
imp 1839 1845
imp 1846 89
imp 1847 89
imp 1808 1848
imp 1849 89
imp 1850 89
imp 258 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
* 59 51
= 1860 17
imp 1861 89
imp 1146 1862
imp 1863 89
imp 1864 89
imp 1859 1865
imp 1866 89
imp 1867 89
imp 1835 1868
imp 1869 89
imp 1870 89
imp 1801 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 1879 89
all 1880
imp 1881 89
imp 1882 89
all 1883
imp 1884 89
imp 92 1885
imp 1886 89
imp 1799 1887
imp 1888 89
all 1889
= 0 0
imp 186 1891
= 1800 446
= 1046 1224
imp 1894 89
all 1895
imp 1896 89
+ 1229 446
= 17 1898
imp 1899 89
all 1900
imp 1901 89
imp 1902 89
imp 1897 1903
imp 1904 89
imp 1905 89
imp 1221 1906
imp 1907 89
imp 1908 89
imp 258 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
* 59 0
= 1918 17
imp 1919 89
imp 1146 1920
imp 1921 89
imp 1922 89
imp 1859 1923
imp 1924 89
imp 1925 89
imp 1917 1926
imp 1927 89
imp 1928 89
imp 1893 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 204 1943
imp 1944 89
imp 1892 1945
imp 1946 89
imp 186 1947
all 1948
all 1949
= 637 380
imp 1951 89
all 1952
imp 1953 89
imp 1954 191
= 740 127
imp 1956 89
all 1957
imp 1958 89
= 1413 597
imp 1348 1488
imp 1961 89
imp 1962 89
imp 1960 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1959 1977
imp 1978 89
imp 1955 1979
imp 1980 89
imp 1407 216
imp 1485 1734
imp 1983 89
imp 1984 89
imp 1449 1985
imp 1986 89
imp 1987 89
imp 1414 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1999 89
all 2000
imp 2001 89
imp 1412 2002
imp 2003 89
imp 1982 2004
imp 2005 89
imp 1981 2006
imp 1402 2007
all 2008
all 2009
all 2010
all 2011
= 17 0
imp 1536 2013
* 59 590
= 2015 17
imp 2016 89
imp 1146 2017
imp 2018 89
imp 2019 89
imp 1601 2020
imp 2021 89
imp 2022 89
imp 1577 2023
imp 2024 89
imp 2025 89
imp 1543 2026
imp 2027 89
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1541 2040
imp 2041 89
imp 2014 2042
imp 2043 89
imp 1629 1306
imp 1660 1378
imp 2046 89
imp 2047 89
imp 1577 2048
imp 2049 89
imp 2050 89
imp 1636 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
all 2063
imp 2064 89
imp 1634 2065
imp 2066 89
imp 2045 2067
imp 2068 89
imp 1541 1308
+ 446 1
= 2071 127
imp 2072 89
all 2073
imp 2074 89
imp 2075 191
imp 2076 89
imp 2070 2077
imp 2078 89
* 5 380
= 2080 70
imp 2079 2081
imp 2069 2082
imp 2044 2083
all 2084
all 2085
all 2086
all 2087
all 2088
+ 127 51
* 112 2090
= 2091 1
* 17 380
imp 1629 2013
imp 1660 2020
imp 2095 89
imp 2096 89
imp 1577 2097
imp 2098 89
imp 2099 89
imp 1636 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
imp 2107 89
imp 2108 89
all 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 1634 2114
imp 2115 89
imp 2094 2116
imp 2117 89
+ 848 1
= 2119 446
imp 2120 89
all 2121
imp 2122 89
imp 2123 2013
= 2071 590
imp 2125 89
all 2126
imp 2127 89
+ 765 112
= 2129 798
= 1046 1087
imp 2131 89
all 2132
imp 2133 89
+ 1092 446
= 17 2135
imp 2136 89
all 2137
imp 2138 89
imp 2139 89
imp 2134 2140
imp 2141 89
imp 2142 89
imp 1083 2143
imp 2144 89
imp 2145 89
imp 258 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
= 637 1552
imp 2155 89
all 2156
imp 2157 89
+ 1557 127
= 17 2159
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
imp 2158 2164
imp 2165 89
imp 2166 89
imp 1550 2167
imp 2168 89
imp 2169 89
imp 258 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2178 2020
imp 2179 89
imp 2180 89
imp 2154 2181
imp 2182 89
imp 2183 89
imp 2130 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2128 2198
imp 2199 89
imp 2124 2200
imp 2201 89
= 2119 638
imp 2203 89
all 2204
imp 2205 89
= 112 0
imp 2206 2207
= 1046 590
imp 2209 89
all 2210
imp 2211 89
+ 1222 112
= 2213 798
= 637 1702
imp 2215 89
all 2216
imp 2217 89
+ 1707 127
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2218 2224
imp 2225 89
imp 2226 89
imp 1699 2227
imp 2228 89
imp 2229 89
imp 258 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
* 59 597
= 2239 17
imp 2240 89
imp 1146 2241
imp 2242 89
imp 2243 89
imp 2238 2244
imp 2245 89
imp 2246 89
imp 2154 2247
imp 2248 89
imp 2249 89
imp 2214 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2212 2264
imp 2265 89
imp 2208 2266
imp 2267 89
imp 2128 1538
= 1030 446
imp 2270 89
all 2271
imp 2272 89
imp 2273 191
imp 2274 89
imp 2269 2275
imp 2276 89
* 112 636
= 2278 70
imp 2277 2279
imp 2268 2280
imp 2202 2281
imp 1027 2207
imp 1112 2244
imp 2284 89
imp 2285 89
imp 1075 2286
imp 2287 89
imp 2288 89
imp 1037 2289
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
imp 1034 2303
imp 2304 89
imp 2283 2305
imp 2306 89
= 1023 848
imp 2308 89
all 2309
imp 2310 89
imp 2311 1306
= 2119 597
imp 2313 89
all 2314
imp 2315 89
+ 1187 112
= 2317 1036
s 1076
= 169 2319
imp 2320 89
all 2321
imp 2322 89
imp 2323 297
all 2324
all 2325
s 1085
* 2327 5
s 2328
= 637 2329
imp 2330 89
all 2331
imp 2332 89
* 1 2329
+ 2334 127
= 17 2335
imp 2336 89
all 2337
imp 2338 89
imp 2339 89
imp 2333 2340
imp 2341 89
imp 2342 89
imp 2326 2343
imp 2344 89
imp 2345 89
imp 258 2346
imp 2347 89
imp 2348 89
all 2349
imp 2350 89
imp 2351 89
all 2352
imp 2353 89
imp 2354 1378
imp 2355 89
imp 2356 89
imp 1075 2357
imp 2358 89
imp 2359 89
imp 2318 2360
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
imp 2316 2374
imp 2375 89
imp 2312 2376
imp 2377 89
imp 1034 2125
+ 597 1
= 2380 590
imp 2381 89
all 2382
imp 2383 89
imp 2384 191
imp 2385 89
imp 2379 2386
imp 2387 89
* 5 638
= 2389 335
imp 2388 2390
imp 2378 2391
imp 2307 2392
all 2393
+ 1222 1
= 2395 597
imp 2396 89
all 2397
imp 2398 89
imp 2399 2013
= 2380 765
imp 2401 89
all 2402
imp 2403 89
+ 1036 112
= 2405 1179
v n16
= 169 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 297
all 2412
all 2413
* 2319 5
s 2415
= 1046 2416
imp 2417 89
all 2418
imp 2419 89
* 1 2416
+ 2421 446
= 17 2422
imp 2423 89
all 2424
imp 2425 89
imp 2426 89
imp 2420 2427
imp 2428 89
imp 2429 89
imp 2414 2430
imp 2431 89
imp 2432 89
imp 258 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
= 637 1050
imp 2442 89
all 2443
imp 2444 89
+ 1055 127
= 17 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
imp 2445 2451
imp 2452 89
imp 2453 89
imp 1045 2454
imp 2455 89
imp 2456 89
imp 258 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 2020
imp 2466 89
imp 2467 89
imp 2441 2468
imp 2469 89
imp 2470 89
imp 2406 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2404 2485
imp 2486 89
imp 2400 2487
imp 2488 89
= 2395 1022
imp 2490 89
all 2491
imp 2492 89
imp 2493 1306
= 1023 765
imp 2495 89
all 2496
imp 2497 89
+ 1321 112
= 2499 1179
s 1038
= 169 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 297
all 2506
all 2507
s 1048
* 2509 5
s 2510
= 637 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 127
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
imp 2536 1378
imp 2537 89
imp 2538 89
imp 2441 2539
imp 2540 89
imp 2541 89
imp 2500 2542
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
imp 2498 2556
imp 2557 89
imp 2494 2558
imp 2559 89
imp 2404 1031
+ 765 1
= 2562 597
imp 2563 89
all 2564
imp 2565 89
imp 2566 191
imp 2567 89
imp 2561 2568
imp 2569 89
* 5 848
= 2571 70
imp 2570 2572
imp 2560 2573
imp 2489 2574
all 2575
all 2576
+ 1187 1
= 2578 127
imp 2579 89
all 2580
imp 2581 89
imp 2582 2013
= 128 798
imp 2584 89
all 2585
imp 2586 89
= 1542 1084
v n17
= 169 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 297
all 2594
all 2595
* 2501 5
s 2597
= 1046 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 446
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2596 2612
imp 2613 89
imp 2614 89
imp 258 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 2023
imp 2624 89
imp 2625 89
imp 2588 2626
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
imp 2587 2640
imp 2641 89
imp 2583 2642
imp 2643 89
= 2578 636
imp 2645 89
all 2646
imp 2647 89
imp 2648 1306
= 637 798
imp 2650 89
all 2651
imp 2652 89
= 1635 1084
imp 2623 2048
imp 2655 89
imp 2656 89
imp 2654 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 2653 2671
imp 2672 89
imp 2649 2673
imp 2674 89
= 113 765
imp 2587 2676
+ 798 1
= 2678 127
imp 2679 89
all 2680
imp 2681 89
imp 2682 191
imp 2683 89
imp 2677 2684
imp 2685 89
imp 2686 2081
imp 2675 2687
imp 2644 2688
all 2689
all 2690
all 2691
hyp
spec 2088 127 2693
spec 2692 112 2694
spec 2577 5 2695
spec 2394 17 2696
spec 2282 1 2697
mp 1625 2698 2693
= 2119 5
imp 2700 89
all 2701
imp 2702 89
imp 2703 2207
= 8 590
imp 2705 89
all 2706
imp 2707 89
= 1800 798
imp 1859 2244
imp 2710 89
imp 2711 89
imp 2154 2712
imp 2713 89
imp 2714 89
imp 2709 2715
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
imp 2708 2729
imp 2730 89
imp 2704 2731
imp 2732 89
+ 112 51
= 2090 1
+ 51 112
= 1 636
= 636 1
+ 1 127
= 128 2739
spec 15 112 2693
spec 2740 51 2741
= 1 2090
+ 112 0
s 2744
+ 127 0
s 2746
= 2747 193
add0 112
law 2749
refl 2745
law 2751
subst 2748 2744 112 2750 2752
addS 112 0
law 2754
subst 2735 2745 380 2753 2755
refl 2734
law 2757
subst 2743 2734 380 2756 2758
subst 2738 2734 2736 2742 2759
refl 380
law 2761
subst 2737 380 2736 2760 2762
subst 2735 2736 380 2763 2742
subst 2733 2734 380 2764 2693
mp 2118 2699 2765
mp 2079 2766 2693
* 17 112
+ 17 2768
= 1 2278
= 2278 1
* 17 2736
+ 51 127
* 112 2773
= 2774 1
* 17 51
+ 2776 2768
* 112 51
* 112 127
+ 2778 2779
+ 1 2779
= 2780 2781
spec 53 17 2693
refl 2777
law 2784
subst 2782 2776 17 2783 2785
* 112 313
+ 2778 335
= 2787 2788
* 127 8
* 127 5
* 127 1
+ 2791 2792
= 2790 2793
all 2794
spec 74 17 2693
spec 2795 51 2796
spec 2789 112 2797
subst 2775 2777 2769 2786 2798
= 2278 335
refl 2093
law 2801
subst 2800 380 2736 2760 2802
subst 2771 2772 2769 2799 2803
subst 2770 2093 2769 2804 2802
= 2091 335
* 17 2734
refl 2807
law 2808
subst 2806 2734 2736 2742 2809
subst 2092 2772 2769 2799 2810
subst 2092 2769 2093 2805 2811
subst 2092 2093 59 2767 2812
intro 2813
intro 2814
intro 2815
gen 2816
gen 2817
gen 2818
gen 2819
gen 2820
intro 2821
imp 1536 89
+ 2080 2093
+ 70 2093
= 2824 2825
* 17 636
+ 2827 1
+ 148 1
= 2828 2829
= 2827 148
imp 2830 2831
* 112 638
+ 2833 1
= 2834 8
= 2833 5
imp 2835 2836
all 2837
spec 40 2080 2693
spec 2838 70 2839
spec 2832 2093 2840
+ 2827 2278
= 2842 1
* 18 380
+ 112 17
* 2845 636
= 2846 1
* 636 17
* 193 112
+ 148 2278
= 2849 2850
= 1 446
+ 127 5
= 1 2853
mp 2070 2693 2693
intro 2855
intro 2856
mp 2078 2693 2857
intro 2858
dne 2859
imp 2703 89
imp 2861 2708
spec 240 127 2693
spec 2862 112 2863
mp 2823 2864 2693
mp 1541 2860 2865
refl 113
law 2867
subst 2854 113 127 2866 2868
refl 127
law 2870
subst 2852 127 113 2869 2871
s 2853
* 2873 112
= 2874 1
* 1 17
+ 2876 2769
= 1 2850
= 2850 1
+ 2876 2093
* 5 112
+ 2881 2278
+ 2881 1
= 2882 2883
refl 2880
law 2885
subst 2884 2093 2769 2804 2886
+ 1 2278
= 2850 2888
* 1 112
= 335 2890
spec 66 17 2693
spec 2891 1 2892
refl 2825
law 2894
subst 2889 70 2876 2893 2895
subst 2879 2880 2877 2887 2896
subst 2878 2825 2877 2897 2895
+ 1 112
+ 51 2899
* 2900 17
+ 5 127
+ 51 2902
* 2903 112
= 2904 1
+ 2876 2768
+ 17 2906
+ 112 2883
+ 2881 113
= 2908 2909
+ 127 8
+ 5 128
= 2911 2912
all 2913
spec 34 17 2693
spec 2914 2876 2915
spec 2910 2768 2916
* 51 17
* 2899 17
+ 2918 2919
* 51 112
* 2902 112
+ 2921 2922
= 2923 1
+ 17 2919
+ 112 2922
= 2926 113
= 2922 1
+ 2876 430
* 127 112
+ 2881 2930
= 2931 2883
* 1 127
= 2792 2933
spec 66 112 2693
spec 2934 17 2935
refl 2929
law 2937
subst 2932 430 2768 2936 2938
* 2902 1
+ 59 2792
= 2940 2941
spec 80 1 2693
spec 79 112 2943
spec 2942 17 2944
subst 2928 2929 2906 2939 2945
refl 2925
law 2947
subst 2927 2919 2906 2946 2948
+ 1 2922
= 2923 2950
spec 56 17 2693
refl 2920
law 2953
subst 2951 2918 17 2952 2954
subst 2924 2925 2907 2949 2955
* 2903 1
+ 55 2940
= 2957 2958
+ 51 5
* 2960 1
+ 55 59
= 2961 2962
all 2963
spec 80 51 2693
spec 2964 2899 2965
spec 2959 17 2966
subst 2905 2920 2907 2956 2967
subst 2905 2907 2877 2917 2968
= 2874 2890
s 113
= 2873 1
+ 2899 51
+ 2902 51
= 2974 1
+ 1 2736
+ 5 313
+ 51 8
= 2977 2978
spec 34 1 2693
spec 33 51 2980
spec 2979 112 2981
+ 1 2734
+ 5 2090
= 2984 8
refl 2983
law 2986
subst 2985 2734 2736 2742 2987
+ 2902 1
= 2989 2912
spec 23 1 2693
spec 22 112 2991
spec 2990 51 2992
subst 2975 2983 2976 2988 2993
subst 2975 2976 2900 2982 2994
s 2899
= 1 2974
+ 2899 0
s 2998
+ 2902 0
s 3000
= 3001 193
add0 2899
law 3003
refl 2999
law 3005
subst 3002 2998 2899 3004 3006
addS 2899 0
law 3008
subst 2975 2999 2996 3007 3009
refl 2973
law 3011
subst 2997 2973 2996 3010 3012
= 2873 193
spec 2740 1 2741
refl 2971
law 3016
subst 3014 113 2899 3015 3017
subst 2972 2996 2973 3013 3018
subst 2972 2973 2900 2995 3019
* 2971 17
refl 3021
law 3022
subst 2970 2971 2900 3020 3023
subst 2875 2901 2877 2969 3024
subst 2875 2877 2825 2898 3025
subst 2851 113 127 2872 3026
* 638 112
= 1 3028
= 18 0
imp 1690 3030
+ 590 446
* 59 3032
= 3033 17
imp 3034 89
imp 1146 3035
imp 3036 89
imp 3037 89
imp 1660 3038
imp 3039 89
imp 3040 89
imp 1727 3041
imp 3042 89
imp 3043 89
imp 1692 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 642 3058
imp 3059 89
imp 3031 3060
imp 3061 89
imp 2123 2207
imp 2178 2244
imp 3064 89
imp 3065 89
imp 2154 3066
imp 3067 89
imp 3068 89
imp 2130 3069
imp 3070 89
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
all 3075
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 2128 3083
imp 3084 89
imp 3063 3085
imp 3086 89
s 848
+ 3088 1
= 3089 638
imp 3090 89
all 3091
imp 3092 89
imp 3093 191
= 1046 848
imp 3095 89
all 3096
imp 3097 89
= 2213 1187
= 1046 2329
imp 3100 89
all 3101
imp 3102 89
+ 2334 446
= 17 3104
imp 3105 89
all 3106
imp 3107 89
imp 3108 89
imp 3103 3109
imp 3110 89
imp 3111 89
imp 2326 3112
imp 3113 89
imp 3114 89
imp 258 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 2238 1272
imp 3124 89
imp 3125 89
imp 3123 3126
imp 3127 89
imp 3128 89
imp 3099 3129
imp 3130 89
imp 3131 89
all 3132
imp 3133 89
imp 3134 89
all 3135
imp 3136 89
imp 3137 89
all 3138
imp 3139 89
imp 3140 89
all 3141
imp 3142 89
imp 3098 3143
imp 3144 89
imp 3094 3145
imp 3146 89
* 1 636
= 3028 3148
imp 3147 3149
imp 3087 3150
imp 1027 1306
imp 1112 1378
imp 3153 89
imp 3154 89
imp 1075 3155
imp 3156 89
imp 3157 89
imp 1037 3158
imp 3159 89
imp 3160 89
all 3161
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
imp 1034 3172
imp 3173 89
imp 3152 3174
imp 3175 89
s 1022
+ 3177 1
= 3178 848
imp 3179 89
all 3180
imp 3181 89
imp 3182 191
= 2119 1022
imp 3184 89
all 3185
imp 3186 89
= 2317 1321
= 1046 2511
imp 3189 89
all 3190
imp 3191 89
+ 2516 446
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3192 3198
imp 3199 89
imp 3200 89
imp 2508 3201
imp 3202 89
imp 3203 89
imp 258 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 2354 1272
imp 3213 89
imp 3214 89
imp 3212 3215
imp 3216 89
imp 3217 89
imp 3188 3218
imp 3219 89
imp 3220 89
all 3221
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
imp 3187 3232
imp 3233 89
imp 3183 3234
imp 3235 89
* 1 638
= 1120 3237
imp 3236 3238
imp 3176 3239
all 3240
= 2395 112
imp 3242 89
all 3243
imp 3244 89
imp 3245 1306
imp 2676 89
all 3247
imp 3248 89
= 1312 1179
imp 2441 1381
imp 3251 89
imp 3252 89
imp 3250 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3249 3267
imp 3268 89
imp 3246 3269
imp 3270 89
s 1222
+ 3272 1
= 3273 380
imp 3274 89
all 3275
imp 3276 89
imp 3277 191
= 740 1222
imp 3279 89
all 3280
imp 3281 89
= 1413 1450
s 2407
= 169 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 297
all 3289
all 3290
s 2319
* 3292 5
s 3293
= 1046 3294
imp 3295 89
all 3296
imp 3297 89
* 1 3294
+ 3299 446
= 17 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3298 3305
imp 3306 89
imp 3307 89
imp 3291 3308
imp 3309 89
imp 3310 89
imp 258 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 1488
imp 3320 89
imp 3321 89
imp 3283 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3282 3336
imp 3337 89
imp 3278 3338
imp 3339 89
= 1809 1511
imp 3340 3341
imp 3271 3342
all 3343
all 3344
spec 1517 127 2693
spec 3345 112 3346
spec 3241 17 3347
spec 3151 18 3348
mp 2044 3349 2693
imp 2206 191
imp 2154 3126
imp 3352 89
imp 3353 89
imp 2214 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3359 89
all 3360
imp 3361 89
imp 3362 89
all 3363
imp 3364 89
imp 3365 89
all 3366
imp 3367 89
imp 2212 3368
imp 3369 89
imp 3351 3370
imp 3371 89
= 113 0
imp 3093 3373
+ 597 127
* 59 3375
= 3376 17
imp 3377 89
imp 1146 3378
imp 3379 89
imp 3380 89
imp 2238 3381
imp 3382 89
imp 3383 89
imp 3123 3384
imp 3385 89
imp 3386 89
imp 3099 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
all 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3098 3401
imp 3402 89
imp 3374 3403
imp 3404 89
imp 3372 3405
imp 3087 3406
imp 2311 191
imp 1075 3215
imp 3409 89
imp 3410 89
imp 2318 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
all 3423
imp 3424 89
imp 2316 3425
imp 3426 89
imp 3408 3427
imp 3428 89
imp 3182 216
imp 2354 1734
imp 3431 89
imp 3432 89
imp 3212 3433
imp 3434 89
imp 3435 89
imp 3188 3436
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
imp 3187 3450
imp 3451 89
imp 3430 3452
imp 3453 89
imp 3429 3454
imp 3176 3455
all 3456
= 2395 380
imp 3458 89
all 3459
imp 3460 89
imp 3461 191
= 740 765
imp 3463 89
all 3464
imp 3465 89
= 1413 1179
imp 2441 1488
imp 3468 89
imp 3469 89
imp 3467 3470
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
imp 3466 3484
imp 3485 89
imp 3462 3486
imp 3487 89
imp 3277 216
imp 3319 1985
imp 3490 89
imp 3491 89
imp 3283 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3282 3506
imp 3507 89
imp 3489 3508
imp 3509 89
imp 3488 3510
imp 3271 3511
all 3512
all 3513
spec 2011 127 2693
spec 3514 112 3515
spec 3457 17 3516
spec 3407 5 3517
mp 2044 3518 2693
mp 2069 3519 2693
mp 3062 3350 3520
refl 2848
law 3522
subst 3029 2848 2844 3521 3523
subst 2847 2848 2825 3027 3524
+ 2881 2769
+ 5 3526
= 1 2846
+ 5 17
* 3529 2736
+ 17 112
* 3531 2773
= 3532 1
+ 5 2881
+ 3534 2769
* 17 127
+ 17 3536
+ 3537 1
+ 3536 1
+ 17 3539
= 3538 3540
+ 112 8
= 159 3542
all 3543
spec 23 5 2693
spec 3544 2881 3545
spec 3541 2769 3546
* 5 2736
+ 3548 2772
* 17 2773
+ 3550 2774
= 3551 1
+ 3534 2772
+ 3537 2774
= 3554 3538
refl 3553
law 3556
subst 3555 2772 2769 2799 3557
+ 1 2774
= 3551 3559
= 3550 1
* 5 51
+ 3562 2881
+ 2776 3536
+ 1 3536
= 3564 3565
spec 53 5 2693
refl 3563
law 3568
subst 3566 3562 5 3567 3569
* 17 313
+ 2776 70
= 3571 3572
* 112 8
+ 148 335
= 3574 3575
all 3576
spec 74 5 2693
spec 3577 51 3578
spec 3573 112 3579
subst 3561 3563 3534 3570 3580
refl 3549
law 3582
subst 3560 3548 3534 3581 3583
subst 3552 3553 3535 3558 3584
* 3531 1
+ 70 335
= 3586 3587
* 135 1
+ 335 59
= 3589 3590
all 3591
spec 80 5 2693
spec 3592 17 3593
spec 3588 2736 3594
subst 3533 3549 3535 3585 3595
subst 3533 3535 3527 3547 3596
* 3529 380
* 3531 636
= 3599 3586
refl 3598
law 3601
subst 3600 380 2736 2760 3602
= 2846 3148
= 113 2899
spec 15 17 2693
spec 3605 5 3606
refl 2844
law 3608
subst 3604 18 3529 3607 3609
subst 2847 3598 3530 3603 3610
subst 2847 3530 3527 3597 3611
subst 3528 2844 3527 3612 3609
+ 3534 2093
+ 3537 2278
= 3615 3538
refl 3614
law 3617
subst 3616 2093 2769 2804 3618
= 2842 2888
= 2827 1
= 2827 70
refl 2080
law 3623
subst 3622 380 2736 2760 3624
subst 3621 3548 3534 3581 3625
refl 2824
law 3627
subst 3620 2080 3534 3626 3628
subst 2843 3614 3535 3619 3629
subst 2843 3535 3527 3547 3630
subst 2843 3527 2844 3613 3631
subst 2843 2844 2825 3525 3632
mp 2826 2841 3633
mp 2081 2693 3634
intro 3635
= 2827 64
= 1 112
imp 2123 191
imp 2178 1272
imp 3640 89
imp 3641 89
imp 2154 3642
imp 3643 89
imp 3644 89
imp 2130 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 2128 3659
imp 3660 89
imp 3639 3661
imp 3662 89
imp 3663 191
imp 2123 3664
= 1023 17
imp 3666 89
all 3667
imp 3668 89
imp 3669 191
= 25 597
imp 3671 89
all 3672
imp 3673 89
= 1177 1036
imp 1075 1275
imp 3676 89
imp 3677 89
imp 3675 3678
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
imp 3689 89
all 3690
imp 3691 89
imp 3674 3692
imp 3693 89
imp 3670 3694
imp 3695 89
imp 3696 191
imp 3669 3697
all 3698
spec 1300 127 2693
spec 3699 112 3700
spec 3665 17 3701
mp 1536 3702 2693
mp 2044 3703 2693
refl 17
law 3705
subst 3638 17 0 3704 3706
* 0 5
= 3148 3708
= 1 17
imp 3372 191
imp 2206 3711
spec 3699 380 3700
spec 3712 5 3713
= 128 636
imp 3715 89
all 3716
imp 3717 89
= 2071 5
imp 3719 89
all 3720
imp 3721 89
imp 3722 2703
imp 2123 3723
= 1023 5
imp 3725 89
all 3726
imp 3727 89
imp 108 3728
imp 3669 3729
all 3730
spec 125 636 2693
spec 3731 112 3732
spec 3724 380 3733
mp 1536 3734 2693
spec 102 112 2693
mp 3718 3735 3736
mp 1629 3714 3737
mp 2069 3738 2693
refl 5
law 3740
subst 3710 5 0 3739 3741
* 0 636
= 3743 1
= 1 3708
spec 49 1 2693
refl 48
law 3747
subst 3745 48 0 3746 3748
* 0 2736
spec 49 2736 2693
= 3743 48
* 0 380
refl 3753
law 3754
subst 3752 380 2736 2760 3755
subst 3744 3750 0 3751 3756
subst 3744 0 48 3749 3757
subst 3709 0 5 3742 3758
subst 3637 0 17 3707 3759
mp 2081 2693 3760
intro 3761
mp 2823 3636 3762
intro 3763
dne 3764
intro 3765
intro 3766
intro 3767
gen 3768
gen 3769
gen 3770
gen 3771
gen 3772
mp 2089 2822 3773
intro 3774
imp 1305 89
= 112 17
imp 3777 89
= 17 112
imp 3779 89
= 112 1
imp 3781 89
= 637 5
imp 3783 89
all 3784
imp 3785 89
imp 3782 3786
imp 710 3787
spec 210 17 2693
spec 3788 112 3789
= 1046 5
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
= 8 446
imp 3796 89
all 3797
imp 3798 89
imp 3795 3799
spec 240 112 2693
spec 3800 17 3801
mp 3776 3802 2693
mp 1311 3790 3803
subst 3638 17 112 2693 3706
mp 3777 2693 3805
intro 3806
mp 3780 3804 3807
+ 636 5
= 3809 446
imp 3810 3407
+ 638 17
= 3812 590
imp 3813 3456
all 3814
+ 848 17
= 3816 597
imp 2399 1306
imp 2465 1378
imp 3819 89
imp 3820 89
imp 2441 3821
imp 3822 89
imp 3823 89
imp 2406 3824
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
imp 3835 89
all 3836
imp 3837 89
imp 2404 3838
imp 3839 89
imp 3818 3840
imp 3841 89
imp 2493 191
imp 2536 1272
imp 3844 89
imp 3845 89
imp 2441 3846
imp 3847 89
imp 3848 89
imp 2500 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 2498 3863
imp 3864 89
imp 3843 3865
imp 3866 89
= 3273 1022
imp 3868 89
all 3869
imp 3870 89
imp 3871 216
= 1023 1222
imp 3873 89
all 3874
imp 3875 89
= 2499 1450
imp 2536 1734
imp 3878 89
imp 3879 89
imp 3319 3880
imp 3881 89
imp 3882 89
imp 3877 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
all 3892
imp 3893 89
imp 3894 89
all 3895
imp 3896 89
imp 3876 3897
imp 3898 89
imp 3872 3899
imp 3900 89
imp 3867 3901
imp 3842 3902
imp 3817 3903
all 3904
all 3905
= 1531 765
imp 2582 1306
imp 2623 1604
imp 3909 89
imp 3910 89
imp 2588 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
all 3923
imp 3924 89
imp 2587 3925
imp 3926 89
imp 3908 3927
imp 3928 89
imp 2648 191
imp 2623 1663
imp 3931 89
imp 3932 89
imp 2654 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 2653 3947
imp 3948 89
imp 3930 3949
imp 3950 89
+ 1458 1
= 3952 636
imp 3953 89
all 3954
imp 3955 89
imp 3956 216
= 637 1187
imp 3958 89
all 3959
imp 3960 89
= 1635 1085
s 2589
= 169 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 297
all 3968
all 3969
s 2501
* 3971 5
s 3972
= 1046 3973
imp 3974 89
all 3975
imp 3976 89
* 1 3973
+ 3978 446
= 17 3979
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
imp 3977 3984
imp 3985 89
imp 3986 89
imp 3970 3987
imp 3988 89
imp 3989 89
imp 258 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 1737
imp 3999 89
imp 4000 89
imp 3962 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 3961 4015
imp 4016 89
imp 3957 4017
imp 4018 89
imp 3951 4019
imp 3929 4020
imp 3907 4021
all 4022
all 4023
all 4024
spec 1765 127 2693
spec 4025 112 4026
spec 3906 1 4027
spec 3815 17 4028
spec 3811 5 4029
mp 1956 4030 2693
mp 2044 4031 2693
mp 2069 4032 2693
mp 3062 2693 4033
intro 4034
gen 4035
mp 1958 3808 4036
intro 4037
dne 4038
mp 2006 2693 4039
intro 4040
imp 1690 191
imp 1727 1663
imp 4043 89
imp 4044 89
imp 1692 4045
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
imp 642 4059
imp 4060 89
imp 4042 4061
imp 4062 89
= 1 18
= 13 51
= 740 112
imp 4066 89
all 4067
imp 4068 89
imp 4069 1798
= 113 112
imp 4071 89
all 4072
imp 4073 89
= 1312 590
imp 1372 1865
imp 4076 89
imp 4077 89
imp 1214 4078
imp 4079 89
imp 4080 89
imp 4075 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4074 4095
imp 4096 89
imp 4070 4097
imp 4098 89
imp 4069 1306
imp 1214 1381
imp 4101 89
imp 4102 89
imp 4075 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4074 4117
imp 4118 89
imp 4100 4119
imp 4120 89
= 637 127
imp 4122 89
all 4123
imp 4124 89
imp 4125 2013
= 128 127
imp 4127 89
all 4128
imp 4129 89
= 1542 597
imp 1348 2023
imp 4132 89
imp 4133 89
imp 4131 4134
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
imp 4130 4148
imp 4149 89
imp 4126 4150
imp 4151 89
imp 4125 191
imp 1601 1272
imp 4154 89
imp 4155 89
imp 1348 4156
imp 4157 89
imp 4158 89
imp 4131 4159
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
imp 4130 4173
imp 4174 89
imp 4153 4175
imp 4176 89
= 17 1
imp 4177 4178
imp 4152 4179
= 1046 446
imp 4181 89
all 4182
imp 4183 89
imp 4184 1306
= 2071 446
imp 4186 89
all 4187
imp 4188 89
= 2129 765
imp 2178 1378
imp 4191 89
imp 4192 89
imp 1577 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4189 4210
imp 4211 89
imp 4185 4212
imp 4213 89
imp 4184 191
imp 1577 3642
imp 4216 89
imp 4217 89
imp 4190 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4189 4232
imp 4233 89
imp 4215 4234
imp 4235 89
imp 4236 104
imp 4214 4237
all 4238
= 2119 112
imp 4240 89
all 4241
imp 4242 89
imp 4243 1306
= 113 590
imp 4245 89
all 4246
imp 4247 89
= 1312 798
imp 2154 1381
imp 4250 89
imp 4251 89
imp 4249 4252
imp 4253 89
imp 4254 89
all 4255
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
imp 4248 4266
imp 4267 89
imp 4244 4268
imp 4269 89
imp 4243 191
imp 2154 1770
imp 4272 89
imp 4273 89
imp 4249 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 4285 89
all 4286
imp 4287 89
imp 4248 4288
imp 4289 89
imp 4271 4290
imp 4291 89
imp 4292 104
imp 4270 4293
all 4294
all 4295
spec 1796 17 2693
spec 4296 17 4297
spec 4239 5 4298
spec 4180 51 4299
= 7 127
imp 4301 89
all 4302
imp 4303 89
imp 4304 2013
= 1542 127
imp 1835 2023
imp 4307 89
imp 4308 89
imp 4306 4309
imp 4310 89
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 710 4323
imp 4324 89
imp 4305 4325
imp 4326 89
subst 4327 112 17 2693 2693
mp 4121 4300 4328
spec 1889 17 2693
mp 4099 4329 4330
subst 3710 5 51 4331 3741
= 313 51
= 1 5
imp 1684 191
imp 1629 4335
= 2119 17
imp 4337 89
all 4338
imp 4339 89
imp 4340 191
= 25 590
imp 4342 89
all 4343
imp 4344 89
= 1177 798
imp 2154 1275
imp 4347 89
imp 4348 89
imp 4346 4349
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
imp 4345 4363
imp 4364 89
imp 4341 4365
imp 4366 89
imp 4367 191
imp 4340 4368
all 4369
spec 1300 112 2693
spec 4370 168 4371
spec 4336 1 4372
= 7 636
imp 4374 89
all 4375
imp 4376 89
= 1 127
refl 112
law 4379
subst 4378 112 17 2693 4380
spec 92 168 2693
subst 4377 17 112 4381 4382
mp 1954 4373 4383
mp 1981 4384 2693
refl 1
law 4386
subst 4334 1 0 4385 4387
add0 51
law 4389
subst 4333 0 1 4388 4390
subst 4065 51 5 4332 4391
refl 8
law 4393
subst 4064 8 51 4392 4394
imp 4377 1798
= 1635 127
imp 1660 1865
imp 4398 89
imp 4399 89
imp 1835 4400
imp 4401 89
imp 4402 89
imp 4397 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 3786 4417
imp 4418 89
imp 4396 4419
imp 4420 89
= 380 193
refl 168
law 4423
subst 4422 17 112 4381 4424
spec 1889 168 2693
subst 4421 168 380 4425 4426
subst 4063 51 8 4395 4427
mp 2006 2693 4428
intro 4429
mp 3778 4041 4430
intro 4431
dne 4432
mp 2006 2693 4433
intro 4434
= 13 0
imp 1536 191
imp 1577 4156
imp 4438 89
imp 4439 89
imp 1543 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
all 4446
imp 4447 89
imp 4448 89
all 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 1541 4454
imp 4455 89
imp 4437 4456
imp 4457 89
imp 4458 191
imp 1536 4459
spec 4370 17 4371
spec 4460 5 4461
mp 1305 4462 2693
mp 1402 4463 2693
subst 3710 5 0 4464 3741
= 2 0
= 113 380
imp 4467 89
all 4468
imp 4469 89
imp 710 3794
imp 1536 4471
imp 108 2703
imp 4340 4473
all 4474
spec 125 380 2693
spec 4475 17 4476
spec 4472 168 4477
mp 1305 4478 2693
spec 102 17 2693
mp 4470 4479 4480
mp 1954 4373 4481
mp 1981 4482 2693
subst 4334 1 0 4483 4387
add0 0
law 4485
subst 4466 0 1 4484 4486
subst 4436 0 5 4465 4487
subst 4064 8 0 4488 4394
= 1686 5
imp 4490 89
all 4491
imp 4492 89
imp 4493 1891
= 8 638
imp 4495 89
all 4496
imp 4497 89
= 1800 1222
imp 1727 1926
imp 4500 89
imp 4501 89
imp 4499 4502
imp 4503 89
imp 4504 89
all 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4513 89
all 4514
imp 4515 89
imp 4498 4516
imp 4517 89
imp 4494 4518
imp 4519 89
imp 4493 4520
spec 1949 380 2693
spec 4521 168 4522
= 1686 6
imp 4524 89
all 4525
imp 4526 89
imp 3794 4527
spec 175 380 2693
spec 4528 17 4529
mp 1305 4530 2693
mp 1407 4523 4531
subst 4063 0 8 4489 4532
mp 2006 2693 4533
intro 4534
mp 3776 4435 4535
intro 4536
dne 4537
intro 4538
intro 4539
gen 4540
gen 4541
gen 4542
gen 4543
mp 2012 3775 4544
intro 4545
refl 0
law 4547
intro 4548
mp 1892 2693 4549
= 169 17
imp 4551 89
all 4552
imp 4553 89
spec 181 5 2693
= 740 5
imp 4556 89
all 4557
imp 4558 89
imp 108 4559
imp 1267 4560
= 637 17
imp 4562 89
all 4563
imp 4564 89
imp 108 3786
imp 4565 4566
all 4567
spec 125 6 2693
spec 4568 1 4569
spec 4561 5 4570
mp 186 4571 2693
mp 204 4572 2693
mp 4554 4555 4573
intro 4574
dne 4575
intro 4576
mp 1944 4550 4577
intro 4578
intro 4579
gen 4580
gen 4581
mp 1950 4546 4582
intro 4583
spec 892 1 2693
imp 4554 1798
= 25 17
imp 4587 89
all 4588
imp 4589 89
= 1177 446
imp 1249 1865
imp 4592 89
imp 4593 89
imp 1917 4594
imp 4595 89
imp 4596 89
imp 4591 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4590 4611
imp 4612 89
imp 4586 4613
imp 4614 89
* 52 51
= 4616 1
+ 5 0
= 4618 5
+ 17 0
= 4620 17
= 1860 5
imp 4622 4099
imp 917 4623
imp 1016 4624
imp 1016 4625
imp 4621 4626
= 2744 112
= 1046 1121
imp 4629 89
all 4630
imp 4631 89
+ 1126 446
= 17 4633
imp 4634 89
all 4635
imp 4636 89
imp 4637 89
imp 4632 4638
imp 4639 89
imp 4640 89
imp 1119 4641
imp 4642 89
imp 4643 89
imp 258 4644
imp 4645 89
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
all 4650
imp 4651 89
= 637 1121
imp 4653 89
all 4654
imp 4655 89
+ 1126 127
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4664 89
imp 1119 4665
imp 4666 89
imp 4667 89
imp 258 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4125 1798
imp 1601 1865
imp 4678 89
imp 4679 89
imp 1348 4680
imp 4681 89
imp 4682 89
imp 4131 4683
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
imp 4130 4697
imp 4698 89
imp 4677 4699
imp 4700 89
imp 1861 4701
imp 917 4702
imp 4676 4703
imp 4652 4704
imp 4628 4705
all 4706
= 2746 127
imp 4184 1798
imp 2178 1865
imp 4710 89
imp 4711 89
imp 1577 4712
imp 4713 89
imp 4714 89
imp 4190 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4189 4729
imp 4730 89
imp 4709 4731
imp 4732 89
imp 1861 4733
imp 917 4734
imp 1859 4735
imp 1835 4736
imp 4708 4737
all 4738
all 4739
= 2119 590
imp 4741 89
all 4742
imp 4743 89
imp 4744 1798
= 1030 590
imp 4746 89
all 4747
imp 4748 89
= 1035 798
imp 1112 1865
imp 4751 89
imp 4752 89
imp 2154 4753
imp 4754 89
imp 4755 89
imp 4750 4756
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
imp 4767 89
all 4768
imp 4769 89
imp 4749 4770
imp 4771 89
imp 4745 4772
imp 4773 89
imp 1861 4774
imp 1146 4775
imp 1249 4776
imp 1917 4777
imp 4591 4778
all 4779
all 4780
all 4781
= 1023 597
imp 4783 89
all 4784
imp 4785 89
imp 4786 1028
= 2380 597
imp 4788 89
all 4789
imp 4790 89
= 2405 1036
imp 2465 1152
imp 4793 89
imp 4794 89
imp 1075 4795
imp 4796 89
imp 4797 89
imp 4792 4798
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
imp 4809 89
all 4810
imp 4811 89
imp 4791 4812
imp 4813 89
imp 4787 4814
imp 4815 89
imp 1251 4816
imp 1146 4817
imp 1372 4818
imp 1214 4819
imp 4075 4820
all 4821
all 4822
all 4823
all 4824
= 1177 597
= 2395 590
imp 4827 89
all 4828
imp 4829 89
imp 4830 1028
= 1030 765
imp 4832 89
all 4833
imp 4834 89
= 1035 1179
imp 2441 1155
imp 4837 89
imp 4838 89
imp 4836 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 4835 4853
imp 4854 89
imp 4831 4855
imp 4856 89
imp 1251 4857
imp 1146 4858
imp 1249 4859
imp 1348 4860
imp 4826 4861
all 4862
all 4863
all 4864
all 4865
all 4866
spec 1529 5 2693
spec 4867 5 4868
spec 4825 51 4869
spec 4782 0 4870
spec 4740 1 4871
spec 4707 1 4872
spec 4627 51 4873
add0 5
law 4875
mp 4619 4874 4876
mp 847 4877 2693
mp 847 4878 2693
mp 312 4879 2693
* 3562 51
= 4881 1
spec 53 1 2693
= 4881 52
refl 4616
law 4885
subst 4884 52 1 4883 4886
subst 4882 52 1 4883 4887
mp 4617 4880 4888
mp 4615 2693 4889
intro 4890
gen 4891
mp 891 4585 4892
intro 4893
dne 4894
gen 4895
mp 1890 4584 4896
intro 4897
= 740 1224
imp 4899 89
all 4900
imp 4901 89
+ 1229 112
= 17 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4910 89
imp 1221 4911
imp 4912 89
imp 4913 89
imp 258 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
spec 892 127 2693
= 127 112
imp 1146 89
all 4927
spec 892 17 2693
= 446 127
= 69 193
imp 4931 89
all 4932
= 59 0
imp 4934 89
spec 198 59 2693
= 0 59
= 0 1
imp 4938 89
imp 326 4939
spec 189 0 2693
spec 4940 59 4941
= 313 148
imp 4943 89
all 4944
imp 4945 89
imp 326 4946
imp 571 4947
spec 333 5 2693
spec 4948 1 4949
= 740 1323
imp 4951 89
all 4952
imp 4953 89
+ 1328 112
= 17 4955
imp 4956 89
all 4957
imp 4958 89
imp 4959 89
imp 4954 4960
imp 4961 89
imp 4962 89
imp 1320 4963
imp 4964 89
imp 4965 89
imp 258 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
imp 4974 326
spec 991 590 2693
spec 4975 5 4976
mp 1372 4977 2693
mp 322 4950 4978
= 740 1810
imp 4980 89
all 4981
imp 4982 89
+ 1815 112
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 1808 4992
imp 4993 89
imp 4994 89
imp 258 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 5003 326
spec 991 112 2693
spec 5004 1 5005
mp 1146 5006 2693
mp 326 4979 5007
mp 330 4942 5008
= 1 69
refl 59
law 5011
subst 5010 59 0 2693 5012
mp 4937 5009 5013
intro 5014
mp 4935 4936 5015
= 590 446
* 590 193
* 446 193
= 5018 5019
* 597 193
= 5021 5018
= 597 590
imp 5022 5023
* 765 193
= 5025 221
= 765 5
imp 5026 5027
all 5028
spec 229 590 2693
spec 5029 446 5030
spec 5024 1 5031
* 597 1
* 590 1
= 5033 5034
* 597 430
= 5036 1
* 69 590
* 446 69
* 430 597
= 5040 1
= 127 1
* 69 446
* 430 590
= 5044 1
* 17 446
* 5 5046
* 590 430
= 1 5048
= 5048 1
* 5 17
* 446 5051
* 590 2768
= 5053 1
* 446 17
* 5 5055
* 590 112
* 17 5057
= 5058 70
* 1 590
= 5034 5060
spec 66 446 2693
spec 5061 17 5062
refl 5056
law 5064
subst 5059 5055 5046 5063 5065
* 5 446
* 5067 17
* 17 590
* 5069 1
* 17 5034
= 5070 5071
* 148 1
* 112 59
= 5073 5074
all 5075
spec 86 5 2693
spec 5076 446 5077
spec 5072 17 5078
* 446 5
* 5080 17
* 590 17
* 5082 112
= 5083 2890
spec 5061 5 5062
refl 5081
law 5086
subst 5084 5080 5067 5085 5087
= 1 5083
* 5082 1
* 590 70
= 5090 5091
* 597 5
* 5093 1
* 597 59
= 5094 5095
all 5096
spec 86 446 2693
spec 5097 5 5098
spec 5092 17 5099
subst 5089 5081 5052 5100 5087
subst 5054 5081 5068 5088 5101
subst 5054 5068 5056 5079 5102
subst 5054 5056 5047 5066 5103
= 5048 5034
spec 2891 5 2892
refl 5039
law 5107
subst 5105 69 5051 5106 5108
subst 5050 5052 5047 5104 5109
subst 5049 5039 5047 5110 5108
* 5051 446
* 2768 1
* 17 335
= 5113 5114
spec 5076 17 5077
spec 5115 446 5116
= 5044 5060
refl 5043
law 5119
subst 5118 69 5051 5106 5120
subst 5045 5112 5047 5117 5121
subst 5045 5047 5039 5111 5122
= 1 5044
= 2119 1552
imp 5125 89
all 5126
imp 5127 89
+ 1557 590
= 17 5129
imp 5130 89
all 5131
imp 5132 89
imp 5133 89
imp 5128 5134
imp 5135 89
imp 5136 89
imp 1550 5137
imp 5138 89
imp 5139 89
imp 258 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
= 3375 765
= 2578 765
imp 5150 89
all 5151
imp 5152 89
= 446 0
imp 5153 5154
= 2562 798
imp 5156 89
all 5157
imp 5158 89
+ 1179 112
= 5160 1084
= 637 2416
imp 5162 89
all 5163
imp 5164 89
+ 2421 127
= 17 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5165 5171
imp 5172 89
imp 5173 89
imp 2414 5174
imp 5175 89
imp 5176 89
imp 258 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
* 59 798
= 5186 17
imp 5187 89
imp 1146 5188
imp 5189 89
imp 5190 89
imp 5185 5191
imp 5192 89
imp 5193 89
imp 2623 5194
imp 5195 89
imp 5196 89
imp 5161 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5159 5211
imp 5212 89
imp 5155 5213
imp 5214 89
+ 1321 1
= 5216 798
imp 5217 89
all 5218
imp 5219 89
= 590 0
imp 5220 5221
= 2678 1036
imp 5223 89
all 5224
imp 5225 89
+ 1084 112
= 5227 1047
v n18
= 169 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 297
all 5234
all 5235
* 3284 5
s 5237
= 1046 5238
imp 5239 89
all 5240
imp 5241 89
* 1 5238
+ 5243 446
= 17 5244
imp 5245 89
all 5246
imp 5247 89
imp 5248 89
imp 5242 5249
imp 5250 89
imp 5251 89
imp 5236 5252
imp 5253 89
imp 5254 89
imp 258 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
= 637 2598
imp 5264 89
all 5265
imp 5266 89
+ 2603 127
= 17 5268
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
imp 5267 5273
imp 5274 89
imp 5275 89
imp 2596 5276
imp 5277 89
imp 5278 89
imp 258 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
* 59 1036
= 5288 17
imp 5289 89
imp 1146 5290
imp 5291 89
imp 5292 89
imp 5287 5293
imp 5294 89
imp 5295 89
imp 5263 5296
imp 5297 89
imp 5298 89
imp 5228 5299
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
imp 5226 5313
imp 5314 89
imp 5222 5315
imp 5316 89
+ 765 446
= 5318 798
= 1023 1087
imp 5320 89
all 5321
imp 5322 89
+ 1092 597
= 17 5324
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 5323 5329
imp 5330 89
imp 5331 89
imp 1083 5332
imp 5333 89
imp 5334 89
imp 258 5335
imp 5336 89
imp 5337 89
all 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
* 335 590
= 5344 127
imp 4922 5345
imp 5148 5346
imp 5343 5347
imp 5319 5348
imp 5317 5349
+ 1450 1
= 5351 1036
imp 5352 89
all 5353
imp 5354 89
= 597 0
imp 5355 5356
+ 1036 1
= 5358 1179
imp 5359 89
all 5360
imp 5361 89
+ 1047 112
= 5363 1076
v n19
= 169 5365
imp 5366 89
all 5367
imp 5368 89
imp 5369 297
all 5370
all 5371
* 3963 5
s 5373
= 1046 5374
imp 5375 89
all 5376
imp 5377 89
* 1 5374
+ 5379 446
= 17 5380
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
imp 5378 5385
imp 5386 89
imp 5387 89
imp 5372 5388
imp 5389 89
imp 5390 89
imp 258 5391
imp 5392 89
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
= 637 5238
imp 5400 89
all 5401
imp 5402 89
+ 5243 127
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5403 5409
imp 5410 89
imp 5411 89
imp 5236 5412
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
* 59 1179
= 5424 17
imp 5425 89
imp 1146 5426
imp 5427 89
imp 5428 89
imp 5423 5429
imp 5430 89
imp 5431 89
imp 5399 5432
imp 5433 89
imp 5434 89
imp 5364 5435
imp 5436 89
imp 5437 89
all 5438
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
imp 5362 5449
imp 5450 89
imp 5357 5451
imp 5452 89
+ 798 590
= 5454 1036
= 2395 1050
imp 5456 89
all 5457
imp 5458 89
+ 1055 765
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5459 5465
imp 5466 89
imp 5467 89
imp 1045 5468
imp 5469 89
imp 5470 89
imp 258 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
= 740 1189
imp 5480 89
all 5481
imp 5482 89
+ 1194 112
= 17 5484
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
imp 5483 5489
imp 5490 89
imp 5491 89
imp 1186 5492
imp 5493 89
imp 5494 89
imp 258 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 5500 89
all 5501
imp 5502 89
= 2239 446
imp 5503 5504
imp 1112 5505
imp 5479 5506
imp 5455 5507
imp 5453 5508
all 5509
+ 1085 1
= 5511 1179
imp 5512 89
all 5513
imp 5514 89
= 765 0
imp 5515 5516
+ 1179 1
= 5518 1084
imp 5519 89
all 5520
imp 5521 89
+ 1076 112
= 5523 1038
v n20
= 169 5525
imp 5526 89
all 5527
imp 5528 89
imp 5529 297
all 5530
all 5531
s 5229
* 5533 5
s 5534
= 1046 5535
imp 5536 89
all 5537
imp 5538 89
* 1 5535
+ 5540 446
= 17 5541
imp 5542 89
all 5543
imp 5544 89
imp 5545 89
imp 5539 5546
imp 5547 89
imp 5548 89
imp 5532 5549
imp 5550 89
imp 5551 89
imp 258 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
= 637 5374
imp 5561 89
all 5562
imp 5563 89
+ 5379 127
= 17 5565
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
imp 5564 5570
imp 5571 89
imp 5572 89
imp 5372 5573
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
* 59 1084
= 5585 17
imp 5586 89
imp 1146 5587
imp 5588 89
imp 5589 89
imp 5584 5590
imp 5591 89
imp 5592 89
imp 5560 5593
imp 5594 89
imp 5595 89
imp 5524 5596
imp 5597 89
imp 5598 89
all 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5522 5610
imp 5611 89
imp 5517 5612
imp 5613 89
+ 1036 597
= 5615 1179
imp 4974 1148
imp 2465 5617
imp 2441 5618
imp 5616 5619
imp 5614 5620
all 5621
all 5622
+ 1048 1
= 5624 1084
imp 5625 89
all 5626
imp 5627 89
= 798 0
imp 5628 5629
+ 1084 1
= 5631 1047
imp 5632 89
all 5633
imp 5634 89
+ 1038 112
= 5636 2407
v n21
= 169 5638
imp 5639 89
all 5640
imp 5641 89
imp 5642 297
all 5643
all 5644
s 5365
* 5646 5
s 5647
= 1046 5648
imp 5649 89
all 5650
imp 5651 89
* 1 5648
+ 5653 446
= 17 5654
imp 5655 89
all 5656
imp 5657 89
imp 5658 89
imp 5652 5659
imp 5660 89
imp 5661 89
imp 5645 5662
imp 5663 89
imp 5664 89
imp 258 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
= 637 5535
imp 5674 89
all 5675
imp 5676 89
+ 5540 127
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5677 5683
imp 5684 89
imp 5685 89
imp 5532 5686
imp 5687 89
imp 5688 89
imp 258 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
* 59 1047
= 5698 17
imp 5699 89
imp 1146 5700
imp 5701 89
imp 5702 89
imp 5697 5703
imp 5704 89
imp 5705 89
imp 5673 5706
imp 5707 89
imp 5708 89
imp 5637 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
all 5715
imp 5716 89
imp 5717 89
all 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5635 5723
imp 5724 89
imp 5630 5725
imp 5726 89
imp 1146 5187
imp 5185 5728
imp 2623 5729
imp 5161 5730
imp 5727 5731
all 5732
all 5733
all 5734
+ 2319 1
= 5736 1047
imp 5737 89
all 5738
imp 5739 89
imp 5740 1028
+ 1047 1
= 5742 1076
imp 5743 89
all 5744
imp 5745 89
+ 2407 112
= 5747 2589
v n22
= 169 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 297
all 5754
all 5755
s 5525
* 5757 5
s 5758
= 1046 5759
imp 5760 89
all 5761
imp 5762 89
* 1 5759
+ 5764 446
= 17 5765
imp 5766 89
all 5767
imp 5768 89
imp 5769 89
imp 5763 5770
imp 5771 89
imp 5772 89
imp 5756 5773
imp 5774 89
imp 5775 89
imp 258 5776
imp 5777 89
imp 5778 89
all 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
= 637 5648
imp 5785 89
all 5786
imp 5787 89
+ 5653 127
= 17 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5788 5794
imp 5795 89
imp 5796 89
imp 5645 5797
imp 5798 89
imp 5799 89
imp 258 5800
imp 5801 89
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
all 5806
imp 5807 89
imp 5808 1152
imp 5809 89
imp 5810 89
imp 5784 5811
imp 5812 89
imp 5813 89
imp 5748 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5746 5828
imp 5829 89
imp 5741 5830
imp 5831 89
imp 5287 1252
imp 5263 5833
imp 5228 5834
imp 5832 5835
all 5836
all 5837
all 5838
all 5839
+ 2501 1
= 5841 590
imp 5842 89
all 5843
imp 5844 89
imp 5845 1028
= 1030 1038
imp 5847 89
all 5848
imp 5849 89
= 1035 5229
v n23
= 169 5852
imp 5853 89
all 5854
imp 5855 89
imp 5856 297
all 5857
all 5858
s 5638
* 5860 5
s 5861
= 1046 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 446
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 89
imp 5859 5876
imp 5877 89
imp 5878 89
imp 258 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
imp 5887 1155
imp 5888 89
imp 5889 89
imp 5851 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
all 5902
imp 5903 89
imp 5850 5904
imp 5905 89
imp 5846 5906
imp 5907 89
= 1177 1076
imp 5399 1253
imp 5909 5910
imp 5908 5911
all 5912
all 5913
all 5914
all 5915
all 5916
spec 1262 765 2693
spec 5917 597 5918
spec 5840 446 5919
spec 5735 127 5920
spec 5623 112 5921
spec 5510 17 5922
spec 5350 5 5923
mp 5215 5924 2693
mp 5149 5925 2693
mp 5148 5926 2693
mp 1348 5927 2693
mp 1859 5928 2693
subst 5124 5043 112 5929 5120
subst 5042 5043 5039 5123 5930
imp 5153 5221
imp 5185 5293
imp 5933 89
imp 5934 89
imp 2623 5935
imp 5936 89
imp 5937 89
imp 5161 5938
imp 5939 89
imp 5940 89
all 5941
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
imp 5159 5952
imp 5953 89
imp 5932 5954
imp 5955 89
imp 5220 5356
imp 5287 5429
imp 5958 89
imp 5959 89
imp 5263 5960
imp 5961 89
imp 5962 89
imp 5228 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5226 5977
imp 5978 89
imp 5957 5979
imp 5980 89
* 335 597
= 5982 127
imp 4922 5983
imp 5148 5984
imp 5343 5985
imp 5319 5986
imp 5981 5987
imp 5355 5516
imp 5423 5590
imp 5990 89
imp 5991 89
imp 5399 5992
imp 5993 89
imp 5994 89
imp 5364 5995
imp 5996 89
imp 5997 89
all 5998
imp 5999 89
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
imp 5362 6009
imp 6010 89
imp 5989 6011
imp 6012 89
= 1147 446
imp 5503 6014
imp 1112 6015
imp 5479 6016
imp 5455 6017
imp 6013 6018
all 6019
imp 5515 5629
imp 5584 5703
imp 6022 89
imp 6023 89
imp 5560 6024
imp 6025 89
imp 6026 89
imp 5524 6027
imp 6028 89
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 5522 6041
imp 6042 89
imp 6021 6043
imp 6044 89
imp 4974 5187
imp 2465 6046
imp 2441 6047
imp 5616 6048
imp 6045 6049
all 6050
all 6051
= 1036 0
imp 5628 6053
* 59 1076
= 6055 17
imp 6056 89
imp 1146 6057
imp 6058 89
imp 6059 89
imp 5697 6060
imp 6061 89
imp 6062 89
imp 5673 6063
imp 6064 89
imp 6065 89
imp 5637 6066
imp 6067 89
imp 6068 89
all 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 5635 6080
imp 6081 89
imp 6054 6082
imp 6083 89
imp 1146 5289
imp 5185 6085
imp 2623 6086
imp 5161 6087
imp 6084 6088
all 6089
all 6090
all 6091
spec 5840 590 5919
spec 6092 127 6093
spec 6052 112 6094
spec 6020 17 6095
spec 5988 5 6096
mp 5956 6097 2693
mp 5149 6098 2693
mp 5148 6099 2693
mp 1348 6100 2693
mp 1859 6101 2693
subst 5041 112 5039 5931 6102
* 5 5069
= 1 5040
* 5051 590
spec 5115 590 5116
* 1 597
= 5040 6108
refl 5038
law 6110
subst 6109 69 5051 5106 6111
subst 5041 6106 6104 6107 6112
subst 6105 5038 6104 6113 6111
* 590 5051
* 597 2768
= 6116 1
* 5 5082
* 597 112
* 17 6119
= 6120 70
= 5033 6108
spec 66 590 2693
spec 6122 17 6123
refl 6118
law 6125
subst 6121 5082 5069 6124 6126
* 5 590
* 6128 17
* 17 597
* 6130 1
* 17 5033
= 6131 6132
spec 5076 590 5077
spec 6133 17 6134
* 590 5
* 6136 17
* 597 17
* 6138 112
= 6139 2890
spec 6122 5 6123
refl 6137
law 6142
subst 6140 6136 6128 6141 6143
= 1 6139
* 6138 1
* 597 70
= 6146 6147
* 765 5
* 6149 1
* 765 59
= 6150 6151
all 6152
spec 86 590 2693
spec 6153 5 6154
spec 6148 17 6155
subst 6145 6137 6115 6156 6143
subst 6117 6137 6129 6144 6157
subst 6117 6129 6118 6135 6158
subst 6117 6118 6104 6127 6159
= 5036 5033
* 590 69
refl 6162
law 6163
subst 6161 69 5051 5106 6164
subst 5037 6115 6104 6160 6165
subst 5037 6104 5038 6114 6166
subst 5037 5038 5039 6103 6167
subst 5035 69 193 2693 6168
mp 5020 5032 6169
mp 5017 2693 6170
intro 6171
gen 6172
mp 4933 5016 6173
intro 6174
dne 6175
mp 4930 2693 6176
intro 6177
gen 6178
mp 4928 4929 6179
intro 6180
dne 6181
mp 4926 2693 6182
intro 6183
gen 6184
mp 4924 4925 6185
intro 6186
dne 6187
mp 3777 2693 6188
intro 6189
gen 6190
mp 4924 4925 6191
intro 6192
dne 6193
mp 37 2693 6194
intro 6195
gen 6196
mp 1310 3803 6197
intro 6198
dne 6199
mp 104 2693 6200
intro 6201
spec 4460 1 4461
mp 1305 6203 2693
mp 1791 6204 2693
subst 4334 1 0 6205 4387
subst 4178 0 1 6206 4464
mp 104 2693 6207
intro 6208
mp 3776 6202 6209
intro 6210
dne 6211
intro 6212
intro 6213
gen 6214
gen 6215
gen 6216
gen 6217
mp 1797 4898 6218
intro 6219
imp 3093 3030
imp 2238 3038
imp 6222 89
imp 6223 89
imp 3123 6224
imp 6225 89
imp 6226 89
imp 3099 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
imp 6238 89
all 6239
imp 6240 89
imp 3098 6241
imp 6242 89
imp 6221 6243
imp 6244 89
= 2845 0
imp 3182 6246
+ 597 590
* 59 6248
= 6249 17
imp 6250 89
imp 1146 6251
imp 6252 89
imp 6253 89
imp 2354 6254
imp 6255 89
imp 6256 89
imp 3212 6257
imp 6258 89
imp 6259 89
imp 3188 6260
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
imp 3187 6274
imp 6275 89
imp 6247 6276
imp 6277 89
= 1800 0
imp 3871 6279
+ 765 597
* 59 6281
= 6282 17
imp 6283 89
imp 1146 6284
imp 6285 89
imp 6286 89
imp 2536 6287
imp 6288 89
imp 6289 89
imp 3319 6290
imp 6291 89
imp 6292 89
imp 3877 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6301 89
all 6302
imp 6303 89
imp 6304 89
all 6305
imp 6306 89
imp 3876 6307
imp 6308 89
imp 6280 6309
imp 6310 89
* 638 1
* 1120 6312
* 6313 1800
* 1022 17
= 6314 6315
= 169 1321
imp 6317 89
all 6318
imp 6319 89
imp 6320 297
all 6321
all 6322
* 1222 112
s 6324
+ 6325 1
* 3272 5
s 6327
= 6326 6328
imp 6329 89
all 6330
imp 6331 89
* 1 6328
+ 6333 6324
= 17 6334
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
imp 6332 6339
imp 6340 89
imp 6341 89
imp 6323 6342
imp 6343 89
imp 6344 89
imp 258 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
* 1187 127
s 6354
+ 6355 1
= 6356 1460
imp 6357 89
all 6358
imp 6359 89
+ 1465 6354
= 17 6361
imp 6362 89
all 6363
imp 6364 89
imp 6365 89
imp 6360 6366
imp 6367 89
imp 6368 89
imp 1457 6369
imp 6370 89
imp 6371 89
imp 258 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
all 6378
imp 6379 89
* 1321 446
s 6381
+ 6382 1
= 6383 1424
imp 6384 89
all 6385
imp 6386 89
+ 1429 6381
= 17 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6387 6393
imp 6394 89
imp 6395 89
imp 1421 6396
imp 6397 89
imp 6398 89
imp 258 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
all 6405
imp 6406 89
+ 848 638
= 6408 1022
+ 1022 848
= 6410 1222
* 1450 590
s 6412
+ 6413 1
= 6414 1702
imp 6415 89
all 6416
imp 6417 89
+ 1707 6412
= 17 6419
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
imp 6418 6424
imp 6425 89
imp 6426 89
imp 1699 6427
imp 6428 89
imp 6429 89
imp 258 6430
imp 6431 89
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
all 6436
imp 6437 89
= 740 1460
imp 6439 89
all 6440
imp 6441 89
+ 1465 112
= 17 6443
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
imp 6442 6448
imp 6449 89
imp 6450 89
imp 1457 6451
imp 6452 89
imp 6453 89
imp 258 6454
imp 6455 89
imp 6456 89
all 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
* 6315 1
* 6463 1728
= 6464 6324
= 3952 1222
imp 6466 89
all 6467
imp 6468 89
= 1728 0
imp 6469 6470
= 2395 1187
imp 6472 89
all 6473
imp 6474 89
+ 1450 112
= 6476 1085
= 637 3294
imp 6478 89
all 6479
imp 6480 89
+ 3299 127
= 17 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6481 6487
imp 6488 89
imp 6489 89
imp 3291 6490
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
+ 798 765
* 59 6502
= 6503 17
imp 6504 89
imp 1146 6505
imp 6506 89
imp 6507 89
imp 6501 6508
imp 6509 89
imp 6510 89
imp 3998 6511
imp 6512 89
imp 6513 89
imp 6477 6514
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6475 6528
imp 6529 89
imp 6471 6530
imp 6531 89
imp 6465 6532
imp 6462 6533
imp 6407 6534
imp 6438 6535
imp 6411 6536
+ 1222 1022
= 6538 1187
* 1085 597
s 6540
+ 6541 1
= 6542 2329
imp 6543 89
all 6544
imp 6545 89
+ 2334 6540
= 17 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
imp 6554 89
imp 2326 6555
imp 6556 89
imp 6557 89
imp 258 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
all 6564
imp 6565 89
= 740 1424
imp 6567 89
all 6568
imp 6569 89
+ 1429 112
= 17 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6570 6576
imp 6577 89
imp 6578 89
imp 1421 6579
imp 6580 89
imp 6581 89
imp 258 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
= 3033 6354
+ 1422 1
= 6592 1187
imp 6593 89
all 6594
imp 6595 89
= 3032 0
imp 6596 6597
= 2578 1321
imp 6599 89
all 6600
imp 6601 89
+ 1085 112
= 6603 1048
= 169 5533
imp 6605 89
all 6606
imp 6607 89
imp 6608 297
all 6609
all 6610
s 3284
* 6612 5
s 6613
= 1046 6614
imp 6615 89
all 6616
imp 6617 89
* 1 6614
+ 6619 446
= 17 6620
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 6618 6625
imp 6626 89
imp 6627 89
imp 6611 6628
imp 6629 89
imp 6630 89
imp 258 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
= 637 3973
imp 6640 89
all 6641
imp 6642 89
+ 3978 127
= 17 6644
imp 6645 89
all 6646
imp 6647 89
imp 6648 89
imp 6643 6649
imp 6650 89
imp 6651 89
imp 3970 6652
imp 6653 89
imp 6654 89
imp 258 6655
imp 6656 89
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
+ 1036 798
* 59 6664
= 6665 17
imp 6666 89
imp 1146 6667
imp 6668 89
imp 6669 89
imp 6663 6670
imp 6671 89
imp 6672 89
imp 6639 6673
imp 6674 89
imp 6675 89
imp 6604 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6602 6690
imp 6691 89
imp 6598 6692
imp 6693 89
imp 6591 6694
imp 6590 6695
imp 2238 6696
imp 6566 6697
imp 6539 6698
all 6699
+ 1187 1222
= 6701 1321
= 740 1702
imp 6703 89
all 6704
imp 6705 89
+ 1707 112
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 1699 6715
imp 6716 89
imp 6717 89
imp 258 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
+ 1700 1
= 6727 1321
imp 6728 89
all 6729
imp 6730 89
= 6248 0
imp 6731 6732
= 5216 1450
imp 6734 89
all 6735
imp 6736 89
+ 1048 112
= 6738 2319
= 169 5646
imp 6740 89
all 6741
imp 6742 89
imp 6743 297
all 6744
all 6745
s 3963
* 6747 5
s 6748
= 1046 6749
imp 6750 89
all 6751
imp 6752 89
* 1 6749
+ 6754 446
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6753 6760
imp 6761 89
imp 6762 89
imp 6746 6763
imp 6764 89
imp 6765 89
imp 258 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
= 637 6614
imp 6775 89
all 6776
imp 6777 89
+ 6619 127
= 17 6779
imp 6780 89
all 6781
imp 6782 89
imp 6783 89
imp 6778 6784
imp 6785 89
imp 6786 89
imp 6611 6787
imp 6788 89
imp 6789 89
imp 258 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
+ 1179 1036
* 59 6799
= 6800 17
imp 6801 89
imp 1146 6802
imp 6803 89
imp 6804 89
imp 6798 6805
imp 6806 89
imp 6807 89
imp 6774 6808
imp 6809 89
imp 6810 89
imp 6739 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6737 6825
imp 6826 89
imp 6733 6827
imp 6828 89
imp 6250 6829
imp 6726 6830
imp 2354 6831
imp 3212 6832
imp 6702 6833
all 6834
all 6835
+ 2327 1
= 6837 1450
imp 6838 89
all 6839
imp 6840 89
= 6281 0
imp 6841 6842
= 5351 1085
imp 6844 89
all 6845
imp 6846 89
+ 2319 112
= 6848 2501
= 169 5757
imp 6850 89
all 6851
imp 6852 89
imp 6853 297
all 6854
all 6855
s 5533
* 6857 5
s 6858
= 1046 6859
imp 6860 89
all 6861
imp 6862 89
* 1 6859
+ 6864 446
= 17 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
imp 6872 89
imp 6856 6873
imp 6874 89
imp 6875 89
imp 258 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 6881 89
all 6882
imp 6883 89
= 637 6749
imp 6885 89
all 6886
imp 6887 89
+ 6754 127
= 17 6889
imp 6890 89
all 6891
imp 6892 89
imp 6893 89
imp 6888 6894
imp 6895 89
imp 6896 89
imp 6746 6897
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
+ 1084 1179
* 59 6909
= 6910 17
imp 6911 89
imp 1146 6912
imp 6913 89
imp 6914 89
imp 6908 6915
imp 6916 89
imp 6917 89
imp 6884 6918
imp 6919 89
imp 6920 89
imp 6849 6921
imp 6922 89
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
all 6933
imp 6934 89
imp 6847 6935
imp 6936 89
imp 6843 6937
imp 6938 89
imp 6283 6939
imp 1146 6940
imp 2536 6941
imp 3319 6942
imp 3877 6943
all 6944
all 6945
all 6946
+ 2509 1
= 6948 1085
imp 6949 89
all 6950
imp 6951 89
imp 6952 1028
= 5511 1048
imp 6954 89
all 6955
imp 6956 89
+ 2501 112
= 6958 3284
= 169 5860
imp 6960 89
all 6961
imp 6962 89
imp 6963 297
all 6964
all 6965
s 5646
* 6967 5
s 6968
= 1046 6969
imp 6970 89
all 6971
imp 6972 89
* 1 6969
+ 6974 446
= 17 6975
imp 6976 89
all 6977
imp 6978 89
imp 6979 89
imp 6973 6980
imp 6981 89
imp 6982 89
imp 6966 6983
imp 6984 89
imp 6985 89
imp 258 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
= 637 6859
imp 6995 89
all 6996
imp 6997 89
+ 6864 127
= 17 6999
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 6998 7004
imp 7005 89
imp 7006 89
imp 6856 7007
imp 7008 89
imp 7009 89
imp 258 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 1152
imp 7019 89
imp 7020 89
imp 6994 7021
imp 7022 89
imp 7023 89
imp 6959 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
imp 6957 7038
imp 7039 89
imp 6953 7040
imp 7041 89
imp 1251 7042
imp 1146 7043
imp 6501 7044
imp 3998 7045
imp 6477 7046
all 7047
all 7048
all 7049
all 7050
= 1177 1048
+ 3292 1
= 7053 590
imp 7054 89
all 7055
imp 7056 89
imp 7057 1028
= 1030 2319
imp 7059 89
all 7060
imp 7061 89
= 1035 3963
s 5749
= 169 7064
imp 7065 89
all 7066
imp 7067 89
imp 7068 297
all 7069
all 7070
s 5757
* 7072 5
s 7073
= 1046 7074
imp 7075 89
all 7076
imp 7077 89
* 1 7074
+ 7079 446
= 17 7080
imp 7081 89
all 7082
imp 7083 89
imp 7084 89
imp 7078 7085
imp 7086 89
imp 7087 89
imp 7071 7088
imp 7089 89
imp 7090 89
imp 258 7091
imp 7092 89
imp 7093 89
all 7094
imp 7095 89
imp 7096 89
all 7097
imp 7098 89
imp 7099 1155
imp 7100 89
imp 7101 89
imp 7063 7102
imp 7103 89
imp 7104 89
all 7105
imp 7106 89
imp 7107 89
all 7108
imp 7109 89
imp 7110 89
all 7111
imp 7112 89
imp 7113 89
all 7114
imp 7115 89
imp 7062 7116
imp 7117 89
imp 7058 7118
imp 7119 89
imp 1251 7120
imp 1146 7121
imp 1249 7122
imp 6639 7123
imp 7052 7124
all 7125
all 7126
all 7127
all 7128
all 7129
spec 1529 1022 2693
spec 7130 848 7131
spec 7051 1800 7132
spec 6947 638 7133
spec 6836 6315 7134
spec 6700 1120 7135
spec 6537 6312 7136
= 6410 1
+ 848 446
s 7139
+ 1022 590
s 7141
= 7142 193
refl 7140
law 7144
subst 7143 7139 597 2693 7145
+ 446 590
+ 51 7147
+ 51 7148
= 1 7142
= 7142 1
+ 7148 51
+ 590 597
+ 51 7153
+ 7154 51
= 7155 1
+ 7147 51
+ 51 7157
+ 7153 51
+ 51 7159
= 7160 313
= 7159 1
+ 51 590
+ 446 7163
+ 590 313
+ 51 1030
= 7165 7166
+ 597 8
+ 5 2380
= 7168 7169
all 7170
spec 34 446 2693
spec 7171 51 7172
spec 7167 590 7173
+ 590 51
+ 446 7175
+ 597 51
+ 590 7177
= 7178 1030
+ 1 597
= 2380 7180
spec 15 590 2693
spec 7181 51 7182
refl 7176
law 7184
subst 7179 7175 7163 7183 7185
+ 7153 1
+ 590 2380
= 7187 7188
+ 597 5
+ 7190 1
= 7191 7168
all 7192
spec 23 446 2693
spec 7193 590 7194
spec 7189 51 7195
subst 7162 7176 7164 7186 7196
subst 7162 7164 7148 7174 7197
refl 7158
law 7199
subst 7161 7157 7148 7198 7200
+ 7154 1
+ 51 7187
= 7202 7203
+ 2960 1
= 7205 2978
all 7206
spec 23 51 2693
spec 7207 7147 7208
spec 7204 51 7209
subst 7156 7158 7149 7201 7210
s 7148
= 1 7155
+ 7148 0
s 7214
+ 7154 0
s 7216
= 7217 193
add0 7148
law 7219
refl 7215
law 7221
subst 7218 7214 7148 7220 7222
addS 7148 0
law 7224
subst 7156 7215 7212 7223 7225
refl 7152
law 7227
subst 7213 7152 7212 7226 7228
= 7141 1
+ 7163 446
+ 51 597
+ 7232 590
= 7233 1
+ 51 3032
+ 51 6248
= 7236 313
spec 7181 446 7182
refl 7235
law 7239
subst 7237 3032 7147 7238 7240
+ 7232 1
+ 51 2380
= 7242 7243
spec 7207 590 7208
spec 7244 446 7245
subst 7234 7235 7148 7241 7246
+ 1 590
= 7141 7248
= 1022 1
= 1 7177
= 7177 1
+ 590 0
s 7253
+ 597 0
s 7255
= 7256 193
add0 590
law 7258
refl 7254
law 7260
subst 7257 7253 590 7259 7261
addS 590 0
law 7263
subst 7252 7254 848 7262 7264
refl 7175
law 7266
subst 7251 7175 848 7265 7267
subst 7250 7175 7163 7183 7268
refl 7139
law 7270
subst 7249 848 7163 7269 7271
subst 7230 7231 7148 7247 7272
subst 7143 7139 7148 7273 7145
subst 7151 7212 7152 7229 7274
subst 7151 7152 7149 7211 7275
subst 7150 7140 7149 7276 7145
+ 51 446
+ 7163 7278
+ 7232 7163
= 7280 1
+ 590 7278
+ 51 7282
+ 597 7163
+ 51 7284
= 7285 313
= 7284 1
+ 597 313
= 7288 7243
+ 765 8
+ 5 2562
= 7290 7291
all 7292
spec 34 590 2693
spec 7293 51 7294
spec 7289 446 7295
subst 7287 7235 7148 7241 7296
refl 7283
law 7298
subst 7286 7282 7148 7297 7299
spec 7244 7278 7245
subst 7281 7283 7149 7300 7301
+ 7163 638
+ 7232 848
= 7304 7242
= 848 1
+ 446 51
= 1030 7248
spec 15 446 2693
spec 7308 51 7309
= 1 7175
= 7175 1
+ 446 0
s 7313
= 7254 193
add0 446
law 7316
refl 7314
law 7318
subst 7315 7313 446 7317 7319
addS 446 0
law 7321
subst 7312 7314 638 7320 7322
refl 7307
law 7324
subst 7311 7307 638 7323 7325
subst 7306 7307 7278 7310 7326
refl 7303
law 7328
subst 7305 638 7278 7327 7329
+ 1 848
= 6410 7331
refl 6408
law 7333
subst 7332 848 7163 7269 7334
subst 7138 7303 7279 7330 7335
subst 7138 7279 7149 7302 7336
subst 7138 7149 7140 7277 7337
subst 7138 7140 1022 7146 7338
mp 6409 7137 7339
= 740 1552
imp 7341 89
all 7342
imp 7343 89
+ 1557 112
= 17 7345
imp 7346 89
all 7347
imp 7348 89
imp 7349 89
imp 7344 7350
imp 7351 89
imp 7352 89
imp 1550 7353
imp 7354 89
imp 7355 89
imp 258 7356
imp 7357 89
imp 7358 89
all 7359
imp 7360 89
imp 7361 89
all 7362
imp 7363 89
* 1450 112
s 7365
+ 7366 1
= 7367 1702
imp 7368 89
all 7369
imp 7370 89
+ 1707 7365
= 17 7372
imp 7373 89
all 7374
imp 7375 89
imp 7376 89
imp 7371 7377
imp 7378 89
imp 7379 89
imp 1699 7380
imp 7381 89
imp 7382 89
imp 258 7383
imp 7384 89
imp 7385 89
all 7386
imp 7387 89
imp 7388 89
all 7389
imp 7390 89
imp 7364 7391
spec 888 597 2693
spec 7392 17 7393
mp 1348 7394 2693
mp 6407 7340 7395
* 1321 112
s 7397
+ 7398 1
= 7399 1424
imp 7400 89
all 7401
imp 7402 89
+ 1429 7397
= 17 7404
imp 7405 89
all 7406
imp 7407 89
imp 7408 89
imp 7403 7409
imp 7410 89
imp 7411 89
imp 1421 7412
imp 7413 89
imp 7414 89
imp 258 7415
imp 7416 89
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
all 7421
imp 7422 89
imp 4974 7423
spec 888 590 2693
spec 7424 5 7425
mp 1372 7426 2693
mp 6380 7396 7427
* 1187 112
s 7429
+ 7430 1
= 7431 1460
imp 7432 89
all 7433
imp 7434 89
+ 1465 7429
= 17 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7435 7441
imp 7442 89
imp 7443 89
imp 1457 7444
imp 7445 89
imp 7446 89
imp 258 7447
imp 7448 89
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
all 7453
imp 7454 89
imp 5503 7455
spec 888 446 2693
spec 7456 1 7457
mp 4922 7458 2693
mp 6353 7428 7459
* 6315 1120
* 7461 1728
= 7462 1
* 5 6312
* 7464 127
* 848 7465
* 1120 1
* 7467 112
* 638 7468
+ 7466 7469
* 17 1120
* 7471 446
* 1022 7472
* 6315 5
* 7474 127
* 848 7475
+ 7473 7476
= 7477 1
* 848 17
* 638 17
+ 7479 7480
* 1022 112
* 848 112
+ 7482 7483
= 7484 2849
= 1 765
= 1 7141
subst 7487 7139 597 2693 7271
refl 597
law 7489
subst 7486 597 7139 7488 7490
= 7484 1
+ 5046 5069
+ 17 7493
+ 17 7494
* 7140 17
* 7142 112
= 1 7497
= 7497 1
* 7149 17
+ 51 7154
* 7501 112
= 7502 1
* 7148 17
+ 2918 7504
* 7154 112
+ 2921 7506
= 7507 1
+ 17 7504
+ 112 7506
= 7510 113
= 7506 1
* 7147 17
+ 2918 7513
* 7153 112
+ 2921 7515
= 7516 1
+ 17 7513
+ 112 7515
= 7519 113
= 7515 1
+ 5055 5082
+ 5057 6119
= 7523 1
+ 5046 5082
* 112 590
+ 7526 6119
+ 7526 1
= 7527 7528
refl 7525
law 7530
subst 7529 5082 5069 6124 7531
+ 1 6119
= 7523 7533
refl 7522
law 7535
subst 7534 5055 5046 5063 7536
subst 7524 7525 7493 7532 7537
* 7153 1
+ 5034 5033
= 7539 7540
* 7190 1
+ 5033 59
= 7542 7543
all 7544
spec 80 446 2693
spec 7545 590 7546
spec 7541 17 7547
subst 7521 7522 7493 7538 7548
refl 7518
law 7550
subst 7520 7513 7493 7549 7551
+ 1 7515
= 7516 7553
refl 7514
law 7555
subst 7554 2918 17 2952 7556
subst 7517 7518 7494 7552 7557
* 7154 1
+ 55 7539
= 7559 7560
spec 2964 7147 2965
spec 7561 17 7562
subst 7512 7514 7494 7558 7563
refl 7509
law 7565
subst 7511 7504 7494 7564 7566
+ 1 7506
= 7507 7568
refl 7505
law 7570
subst 7569 2918 17 2952 7571
subst 7508 7509 7495 7567 7572
* 7501 1
+ 55 7559
= 7574 7575
spec 2964 7148 2965
spec 7576 17 7577
subst 7503 7505 7495 7573 7578
= 7497 2890
refl 7496
law 7581
subst 7580 7140 7149 7276 7582
subst 7499 7500 7495 7579 7583
subst 7498 7496 7495 7584 7582
+ 17 5069
+ 17 5046
+ 7586 7587
* 112 597
+ 112 7589
+ 112 7526
+ 7590 7591
= 7592 1
+ 5069 7587
+ 17 7594
+ 7589 7591
+ 112 7596
= 7597 113
= 7596 1
+ 5069 5046
+ 17 7600
+ 7589 7526
+ 112 7602
= 7603 113
+ 7589 1
+ 1 7589
= 7605 7606
spec 15 5069 2693
spec 7607 5046 7608
refl 7601
law 7610
subst 7604 7600 7493 7609 7611
+ 7589 113
+ 112 7605
= 7613 7614
* 127 765
+ 7616 8
+ 7616 1
+ 5 7618
= 7617 7619
all 7620
spec 34 5069 2693
spec 7621 17 7622
spec 7615 5046 7623
subst 7599 7601 7494 7612 7624
refl 7595
law 7626
subst 7598 7594 7494 7625 7627
+ 7590 1
= 7629 7614
+ 2853 1
= 7631 2911
all 7632
spec 23 17 2693
spec 7633 5069 7634
spec 7630 7587 7635
subst 7593 7595 7495 7628 7636
+ 7586 7480
+ 7590 7483
= 7639 7629
= 7483 1
* 7278 17
* 7163 112
= 7643 1
+ 2918 5055
+ 2921 5057
= 7646 1
+ 17 5055
+ 112 5057
= 7649 113
refl 7648
law 7651
subst 7650 5055 5046 5063 7652
+ 1 5057
= 7646 7654
refl 7645
law 7656
subst 7655 2918 17 2952 7657
subst 7647 7648 7587 7653 7658
* 7163 1
+ 55 5034
= 7660 7661
spec 2964 446 2965
spec 7662 17 7663
subst 7644 7645 7587 7659 7664
= 7483 2890
refl 7480
law 7667
subst 7666 638 7278 7327 7668
subst 7641 7642 7587 7665 7669
refl 7638
law 7671
subst 7640 7480 7587 7670 7672
+ 1 7483
= 7484 7674
= 7482 1
* 7163 17
* 7232 112
= 7678 1
+ 2918 5082
+ 2921 6119
= 7681 1
+ 17 5082
+ 112 6119
= 7684 113
refl 7683
law 7686
subst 7685 5082 5069 6124 7687
= 7681 7533
refl 7680
law 7690
subst 7689 2918 17 2952 7691
subst 7682 7683 7586 7688 7692
* 7232 1
+ 55 5033
= 7694 7695
spec 2964 590 2965
spec 7696 17 7697
subst 7679 7680 7586 7693 7698
= 7482 2890
refl 7479
law 7701
subst 7700 848 7163 7269 7702
subst 7676 7677 7586 7699 7703
refl 7481
law 7705
subst 7675 7479 7586 7704 7706
subst 7492 7638 7588 7673 7707
subst 7492 7588 7495 7637 7708
subst 7492 7495 7496 7585 7709
subst 7485 7139 597 7491 7710
* 1022 1
+ 7712 7476
= 7713 7484
= 1 7472
+ 590 638
= 7716 597
imp 2399 1028
imp 2441 4795
imp 7719 89
imp 7720 89
imp 2406 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
all 7733
imp 7734 89
imp 2404 7735
imp 7736 89
imp 7718 7737
imp 7738 89
+ 597 848
= 7740 765
* 70 446
= 7742 112
imp 6462 7743
imp 1348 7744
imp 5148 7745
imp 7741 7746
imp 5215 7747
+ 765 1022
= 7749 798
= 2015 127
imp 6590 7751
imp 2178 7752
imp 5343 7753
imp 7750 7754
imp 5317 7755
all 7756
+ 798 1222
= 7758 1036
imp 6726 2240
imp 1112 7760
imp 1075 7761
imp 7759 7762
imp 5453 7763
all 7764
all 7765
imp 1146 1148
imp 2465 7767
imp 2441 7768
imp 2406 7769
imp 5614 7770
all 7771
all 7772
all 7773
imp 5628 1028
imp 5697 1152
imp 7776 89
imp 7777 89
imp 5673 7778
imp 7779 89
imp 7780 89
imp 5637 7781
imp 7782 89
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
all 7787
imp 7788 89
imp 7789 89
all 7790
imp 7791 89
imp 7792 89
all 7793
imp 7794 89
imp 5635 7795
imp 7796 89
imp 7775 7797
imp 7798 89
imp 5185 1252
imp 2623 7800
imp 5161 7801
imp 7799 7802
all 7803
all 7804
all 7805
all 7806
= 5736 590
imp 7808 89
all 7809
imp 7810 89
imp 7811 1028
= 1030 1076
imp 7813 89
all 7814
imp 7815 89
= 1035 2589
imp 5784 1155
imp 7818 89
imp 7819 89
imp 7817 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
all 7829
imp 7830 89
imp 7831 89
all 7832
imp 7833 89
imp 7816 7834
imp 7835 89
imp 7812 7836
imp 7837 89
= 1177 1047
imp 5263 1253
imp 7839 7840
imp 7838 7841
all 7842
all 7843
all 7844
all 7845
all 7846
spec 1262 597 2693
spec 7847 590 7848
spec 7807 127 7849
spec 7774 638 7850
spec 7766 17 7851
spec 7757 5 7852
spec 7748 6312 7853
mp 7739 7854 2693
= 7740 1
subst 7487 7139 7148 7273 7271
= 7740 2380
refl 7716
law 7859
subst 7858 638 7278 7327 7860
subst 7856 7282 7148 7297 7861
subst 7856 7148 7139 7857 7862
subst 7856 7139 597 2693 7863
mp 7717 7855 7864
mp 1348 7865 2693
mp 1372 7866 2693
mp 6353 7867 7459
refl 7465
law 7869
subst 7715 7465 17 7868 7870
* 848 1
+ 7482 7872
= 7873 7484
= 1 7475
= 7139 597
imp 2493 2207
imp 2536 2244
imp 7878 89
imp 7879 89
imp 2441 7880
imp 7881 89
imp 7882 89
imp 2500 7883
imp 7884 89
imp 7885 89
all 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
all 7895
imp 7896 89
imp 2498 7897
imp 7898 89
imp 7877 7899
imp 7900 89
= 2578 1222
imp 7902 89
all 7903
imp 7904 89
imp 7905 1028
= 2395 798
imp 7907 89
all 7908
imp 7909 89
= 6476 1084
imp 6501 1152
imp 7912 89
imp 7913 89
imp 2623 7914
imp 7915 89
imp 7916 89
imp 7911 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
imp 7910 7931
imp 7932 89
imp 7906 7933
imp 7934 89
= 7141 765
* 6463 127
= 7937 112
imp 5503 7938
imp 6407 7939
imp 5148 7940
imp 7936 7941
imp 7935 7942
= 5216 1187
imp 7944 89
all 7945
imp 7946 89
imp 7947 5154
= 2578 1036
imp 7949 89
all 7950
imp 7951 89
= 6603 1047
imp 6663 5191
imp 7954 89
imp 7955 89
imp 5263 7956
imp 7957 89
imp 7958 89
imp 7953 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7952 7973
imp 7974 89
imp 7948 7975
imp 7976 89
+ 1222 597
= 7978 798
= 1373 127
imp 4974 7980
imp 2238 7981
imp 5343 7982
imp 7979 7983
imp 7977 7984
all 7985
= 5351 1321
imp 7987 89
all 7988
imp 7989 89
imp 7990 5221
= 5216 1179
imp 7992 89
all 7993
imp 7994 89
= 6738 1076
imp 6798 5293
imp 7997 89
imp 7998 89
imp 5399 7999
imp 8000 89
imp 8001 89
imp 7996 8002
imp 8003 89
imp 8004 89
all 8005
imp 8006 89
imp 8007 89
all 8008
imp 8009 89
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 7995 8016
imp 8017 89
imp 7991 8018
imp 8019 89
+ 1187 765
= 8021 1036
imp 7364 2016
imp 2354 8023
imp 1075 8024
imp 8022 8025
imp 8020 8026
all 8027
all 8028
= 5511 1450
imp 8030 89
all 8031
imp 8032 89
imp 8033 5356
= 5351 1084
imp 8035 89
all 8036
imp 8037 89
= 6848 1038
imp 6908 5429
imp 8040 89
imp 8041 89
imp 5560 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
all 8051
imp 8052 89
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
all 8057
imp 8058 89
imp 8038 8059
imp 8060 89
imp 8034 8061
imp 8062 89
imp 1146 2240
imp 2536 8064
imp 2441 8065
imp 2500 8066
imp 8063 8067
all 8068
all 8069
all 8070
= 5624 1085
imp 8072 89
all 8073
imp 8074 89
imp 8075 1028
= 5511 1047
imp 8077 89
all 8078
imp 8079 89
= 6958 2407
imp 5673 7021
imp 8082 89
imp 8083 89
imp 8081 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
all 8093
imp 8094 89
imp 8095 89
all 8096
imp 8097 89
imp 8080 8098
imp 8099 89
imp 8076 8100
imp 8101 89
imp 6501 1252
imp 2623 8103
imp 7911 8104
imp 8102 8105
all 8106
all 8107
all 8108
all 8109
spec 7847 848 7848
spec 8110 112 8111
spec 8071 446 8112
spec 8029 17 8113
spec 7986 1120 8114
spec 7943 1 8115
mp 7901 8116 2693
mp 7876 8117 2693
mp 1348 8118 2693
mp 6380 8119 7427
mp 4922 8120 2693
refl 7468
law 8122
subst 7875 7468 17 8121 8123
subst 7874 17 7468 8124 7706
subst 7714 17 7465 7871 8125
subst 7478 7481 6315 7711 8126
* 1 2881
* 112 446
* 5 8129
* 1 8130
* 446 590
* 112 8132
* 5 8133
* 1 8134
* 5 7526
* 1 8136
* 5 127
* 1 8138
* 127 446
* 5 8140
* 1 8141
* 127 8132
* 5 8143
* 1 8144
* 127 590
* 5 8146
* 1 8147
+ 8145 8148
+ 8142 8149
+ 8139 8150
+ 8137 8151
+ 8135 8152
+ 8131 8153
+ 8128 8154
= 1 7477
+ 8135 8137
+ 8131 8157
+ 8128 8158
+ 8151 8159
* 17 8132
* 5 8161
* 590 597
* 446 8163
* 17 8164
* 5 8165
* 446 597
* 17 8167
* 5 8168
+ 8166 8169
+ 8162 8170
+ 5047 8171
* 5 3536
* 17 8146
* 5 8174
* 127 8163
* 17 8176
* 5 8177
* 127 597
* 17 8179
* 5 8180
+ 8178 8181
+ 8175 8182
+ 8173 8183
+ 8172 8184
= 8185 1
+ 8137 8150
+ 8135 8187
+ 8131 8188
+ 8128 8189
+ 8139 8190
+ 8181 8171
+ 8178 8192
+ 8175 8193
+ 8173 8194
+ 5047 8195
= 8196 1
+ 8139 8189
+ 8128 8198
+ 5047 8194
+ 8173 8200
+ 8173 1
= 8201 8202
= 8200 1
+ 8139 8188
+ 8131 8205
+ 5047 8193
+ 8175 8207
+ 8175 1
= 8208 8209
= 8207 1
+ 8139 8187
+ 8135 8212
+ 5047 8192
+ 8178 8214
+ 8178 1
= 8215 8216
+ 8181 1
+ 5047 8218
+ 5047 1
+ 8181 8220
= 8219 8221
* 17 7526
+ 8223 8
+ 8223 1
+ 5 8225
= 8224 8226
all 8227
spec 34 8139 2693
spec 8228 8137 8229
spec 8222 8150 8230
refl 8213
law 8232
subst 8217 8212 8152 8231 8233
+ 5047 8216
+ 8178 8220
= 8235 8236
spec 8228 8135 8229
spec 8237 8187 8238
subst 8211 8213 8153 8234 8239
refl 8206
law 8241
subst 8210 8205 8153 8240 8242
+ 5047 8209
+ 8175 8220
= 8244 8245
spec 8228 8131 8229
spec 8246 8188 8247
subst 8204 8206 8154 8243 8248
refl 8199
law 8250
subst 8203 8198 8154 8249 8251
+ 5047 8202
+ 8173 8220
= 8253 8254
spec 8228 8128 8229
spec 8255 8189 8256
subst 8197 8199 8155 8252 8257
+ 8150 8159
+ 8139 8259
+ 8171 8184
+ 5047 8261
= 8262 8220
= 8261 1
+ 8137 8149
+ 8135 8265
+ 8131 8266
+ 8128 8267
+ 8142 8268
+ 8181 8170
+ 8178 8270
+ 8175 8271
+ 8173 8272
+ 8162 8273
= 8274 1
+ 8142 8267
+ 8128 8276
+ 8162 8272
+ 8173 8278
= 8279 8202
= 8278 1
+ 8142 8266
+ 8131 8282
+ 8162 8271
+ 8175 8284
= 8285 8209
= 8284 1
+ 8142 8265
+ 8135 8288
+ 8162 8270
+ 8178 8290
= 8291 8216
+ 8162 8218
+ 8162 1
+ 8181 8294
= 8293 8295
* 112 8163
* 17 8297
+ 8298 8
+ 8298 1
+ 5 8300
= 8299 8301
all 8302
spec 34 8142 2693
spec 8303 8137 8304
spec 8296 8149 8305
refl 8289
law 8307
subst 8292 8288 8187 8306 8308
+ 8162 8216
+ 8178 8294
= 8310 8311
spec 8303 8135 8304
spec 8312 8265 8313
subst 8287 8289 8188 8309 8314
refl 8283
law 8316
subst 8286 8282 8188 8315 8317
+ 8162 8209
+ 8175 8294
= 8319 8320
spec 8303 8131 8304
spec 8321 8266 8322
subst 8281 8283 8189 8318 8323
refl 8277
law 8325
subst 8280 8276 8189 8324 8326
+ 8162 8202
+ 8173 8294
= 8328 8329
spec 8303 8128 8304
spec 8330 8267 8331
subst 8275 8277 8190 8327 8332
+ 8149 8159
+ 8142 8334
+ 8170 8184
+ 8162 8336
= 8337 8294
= 8336 1
+ 8137 8148
+ 8135 8340
+ 8131 8341
+ 8128 8342
+ 8145 8343
+ 8181 8169
+ 8178 8345
+ 8175 8346
+ 8173 8347
+ 8166 8348
= 8349 1
+ 8145 8342
+ 8128 8351
+ 8166 8347
+ 8173 8353
= 8354 8202
= 8353 1
+ 8145 8341
+ 8131 8357
+ 8166 8346
+ 8175 8359
= 8360 8209
= 8359 1
+ 8145 8340
+ 8135 8363
+ 8166 8345
+ 8178 8365
= 8366 8216
+ 8166 8218
+ 8166 1
+ 8181 8369
= 8368 8370
* 597 765
* 590 8372
* 112 8373
* 17 8374
+ 8375 8
+ 8375 1
+ 5 8377
= 8376 8378
all 8379
spec 34 8145 2693
spec 8380 8137 8381
spec 8371 8148 8382
refl 8364
law 8384
subst 8367 8363 8265 8383 8385
+ 8166 8216
+ 8178 8369
= 8387 8388
spec 8380 8135 8381
spec 8389 8340 8390
subst 8362 8364 8266 8386 8391
refl 8358
law 8393
subst 8361 8357 8266 8392 8394
+ 8166 8209
+ 8175 8369
= 8396 8397
spec 8380 8131 8381
spec 8398 8341 8399
subst 8356 8358 8267 8395 8400
refl 8352
law 8402
subst 8355 8351 8267 8401 8403
+ 8166 8202
+ 8173 8369
= 8405 8406
spec 8380 8128 8381
spec 8407 8342 8408
subst 8350 8352 8268 8404 8409
+ 8148 8159
+ 8145 8411
+ 8169 8184
+ 8166 8413
= 8414 8369
= 8413 1
+ 8148 8158
+ 8128 8417
+ 8169 8183
+ 8173 8419
= 8420 8202
= 8419 1
+ 8148 8157
+ 8131 8423
+ 8169 8182
+ 8175 8425
= 8426 8209
= 8425 1
+ 8148 8137
+ 8135 8429
+ 8169 8181
+ 8178 8431
= 8432 8216
+ 8169 1
+ 1 8169
= 8434 8435
spec 15 8148 2693
spec 8436 8137 8437
refl 8430
law 8439
subst 8433 8429 8340 8438 8440
+ 8169 8216
+ 8178 8434
= 8442 8443
* 590 765
* 112 8445
* 17 8446
+ 8447 8
+ 8447 1
+ 5 8449
= 8448 8450
all 8451
spec 34 8148 2693
spec 8452 8135 8453
spec 8444 8137 8454
subst 8428 8430 8341 8441 8455
refl 8424
law 8457
subst 8427 8423 8341 8456 8458
+ 8169 8209
+ 8175 8434
= 8460 8461
spec 8452 8131 8453
spec 8462 8157 8463
subst 8422 8424 8342 8459 8464
refl 8418
law 8466
subst 8421 8417 8342 8465 8467
+ 8169 8202
+ 8173 8434
= 8469 8470
spec 8452 8128 8453
spec 8471 8158 8472
subst 8416 8418 8343 8468 8473
refl 8412
law 8475
subst 8415 8411 8343 8474 8476
+ 8170 1
+ 8166 8434
= 8478 8479
+ 8375 5
+ 8481 1
= 8482 8376
all 8483
spec 23 8145 2693
spec 8484 8148 8485
spec 8480 8159 8486
subst 8339 8412 8344 8477 8487
subst 8339 8344 8268 8410 8488
refl 8335
law 8490
subst 8338 8334 8268 8489 8491
+ 8171 1
+ 8162 8478
= 8493 8494
+ 8298 5
+ 8496 1
= 8497 8299
all 8498
spec 23 8142 2693
spec 8499 8149 8500
spec 8495 8159 8501
subst 8264 8335 8269 8492 8502
subst 8264 8269 8190 8333 8503
refl 8260
law 8505
subst 8263 8259 8190 8504 8506
+ 8172 1
+ 5047 8493
= 8508 8509
+ 8223 5
+ 8511 1
= 8512 8224
all 8513
spec 23 8139 2693
spec 8514 8150 8515
spec 8510 8159 8516
subst 8186 8260 8191 8507 8517
subst 8186 8191 8155 8258 8518
+ 8151 7469
+ 8172 7476
= 8521 8508
= 7476 1
+ 8128 8137
* 7278 8524
+ 8173 8181
* 7163 8526
= 8527 1
+ 8131 8135
+ 8524 8529
+ 8175 8178
+ 8526 8531
= 8532 1
+ 8137 8529
+ 8128 8534
+ 8181 8531
+ 8173 8536
= 8537 8202
= 8536 1
+ 8137 8135
+ 8131 8540
+ 8181 8178
+ 8175 8542
= 8543 8209
+ 1 8181
= 8218 8545
spec 15 8137 2693
spec 8546 8135 8547
refl 8541
law 8549
subst 8544 8540 8157 8548 8550
+ 8181 8209
+ 8175 8218
= 8552 8553
* 446 765
* 112 8555
* 17 8556
+ 8557 8
+ 8557 1
+ 5 8559
= 8558 8560
all 8561
spec 34 8137 2693
spec 8562 8131 8563
spec 8554 8135 8564
subst 8539 8541 8158 8551 8565
refl 8535
law 8567
subst 8538 8534 8158 8566 8568
+ 8526 1
+ 8173 8218
= 8570 8571
* 17 8129
+ 8573 5
+ 8574 1
+ 8573 8
= 8575 8576
all 8577
spec 23 8128 2693
spec 8578 8137 8579
spec 8572 8529 8580
subst 8533 8535 8159 8569 8581
* 51 8524
* 446 8524
+ 8583 8584
* 51 8526
* 590 8526
+ 8586 8587
= 8588 1
+ 8524 8584
+ 8526 8587
= 8591 8570
= 8587 1
* 446 8128
* 446 8137
+ 8594 8595
* 590 8173
* 590 8181
+ 8597 8598
= 8599 1
+ 8131 8595
+ 8175 8598
= 8602 8209
= 8598 1
* 446 8136
* 1 8605
* 590 8180
* 5 8607
= 8608 59
= 8607 1
* 446 7526
* 5 8611
* 590 8179
* 17 8613
= 8614 70
= 8613 1
* 8129 590
* 8146 1
* 127 5034
= 8618 8619
* 5080 1
* 446 59
= 8621 8622
all 8623
spec 86 112 2693
spec 8624 446 8625
spec 8620 590 8626
* 446 112
* 8628 590
* 590 127
* 8630 597
= 8631 6108
spec 5061 112 5062
refl 8629
law 8634
subst 8632 8628 8129 8633 8635
= 1 8631
* 8630 1
* 590 2792
= 8638 8639
spec 5097 112 5098
spec 8640 590 8641
subst 8637 8629 8611 8642 8635
subst 8616 8629 8617 8636 8643
subst 8616 8617 8133 8627 8644
refl 8612
law 8646
subst 8615 8611 8133 8645 8647
* 5067 7526
spec 5072 7526 5078
* 5080 7526
* 5082 8179
* 1 8179
= 8652 8653
refl 8651
law 8655
subst 8654 5080 5067 5085 8656
= 1 8652
spec 5092 7526 5099
subst 8658 8651 8605 8659 8656
subst 8610 8651 8649 8657 8660
subst 8610 8649 8612 8650 8661
subst 8610 8612 8134 8648 8662
refl 8606
law 8664
subst 8609 8605 8134 8663 8665
* 1 446
* 8667 8136
* 6128 1
* 5 5034
= 8669 8670
spec 86 1 2693
spec 85 446 8672
spec 8671 8136 8673
* 446 1
* 8675 8136
* 6136 8180
* 1 8180
= 8677 8678
spec 5061 1 5062
refl 8676
law 8681
subst 8679 8675 8667 8680 8682
= 1 8677
* 6136 1
* 590 59
= 8685 8686
spec 5097 1 5098
spec 8687 8136 8688
subst 8684 8676 8595 8689 8682
subst 8604 8676 8668 8683 8690
subst 8604 8668 8606 8674 8691
subst 8604 8606 8135 8666 8692
refl 8601
law 8694
subst 8603 8595 8135 8693 8695
+ 1 8598
= 8599 8697
= 8597 1
* 446 2881
* 1 8700
* 590 3536
* 5 8702
= 8703 59
= 8702 1
* 5 8628
* 17 8630
= 8707 70
refl 8706
law 8709
subst 8708 8628 8129 8633 8710
* 5067 112
spec 5072 112 5078
* 5080 112
* 5082 127
= 8715 2933
refl 8714
law 8717
subst 8716 5080 5067 5085 8718
= 1 8715
spec 5092 112 5099
subst 8720 8714 8700 8721 8718
subst 8705 8714 8712 8719 8722
subst 8705 8712 8706 8713 8723
subst 8705 8706 8130 8711 8724
refl 8701
law 8726
subst 8704 8700 8130 8725 8727
* 8667 2881
spec 8671 2881 8673
* 8675 2881
* 6136 3536
* 1 3536
= 8732 8733
refl 8731
law 8735
subst 8734 8675 8667 8680 8736
= 1 8732
spec 8687 2881 8688
subst 8738 8731 8594 8739 8736
subst 8699 8731 8729 8737 8740
subst 8699 8729 8701 8730 8741
subst 8699 8701 8131 8728 8742
refl 8596
law 8744
subst 8698 8594 8131 8743 8745
subst 8600 8601 8529 8696 8746
* 590 8202
+ 8597 5034
= 8748 8749
* 597 8
+ 5093 5033
= 8751 8752
all 8753
spec 74 446 2693
spec 8754 8128 8755
spec 8750 8137 8756
subst 8593 8596 8529 8747 8757
refl 8590
law 8759
subst 8592 8584 8529 8758 8760
+ 1 8587
= 8588 8762
= 8586 1
* 51 8128
* 51 8137
+ 8765 8766
* 51 8173
* 51 8181
+ 8768 8769
= 8770 1
+ 8128 8766
+ 8173 8769
= 8773 8202
spec 56 8137 2693
refl 8772
law 8776
subst 8774 8766 8137 8775 8777
+ 1 8769
= 8770 8779
spec 56 8128 2693
refl 8767
law 8782
subst 8780 8765 8128 8781 8783
subst 8771 8772 8524 8778 8784
* 51 8202
+ 8768 55
= 8786 8787
* 51 8
+ 244 55
= 8789 8790
all 8791
spec 74 51 2693
spec 8792 8128 8793
spec 8788 8137 8794
subst 8764 8767 8524 8785 8795
refl 8585
law 8797
subst 8763 8583 8524 8796 8798
subst 8589 8590 8530 8761 8799
spec 7662 8524 7663
subst 8528 8585 8530 8800 8801
subst 8528 8530 8159 8582 8802
* 7278 7468
* 7163 7475
= 8805 7660
= 7475 1
* 1 6128
+ 64 8808
* 8809 112
* 5 6130
+ 5051 8811
* 8812 127
= 8813 1
* 64 112
* 8808 112
+ 8815 8816
* 5051 127
* 8811 127
+ 8818 8819
= 8820 1
+ 8128 8816
+ 8173 8819
= 8823 8202
= 8819 1
* 6128 112
* 1 8826
* 6130 127
* 5 8828
= 8829 59
= 8828 1
* 5 5057
* 597 127
* 17 8833
= 8834 70
spec 6122 112 6123
refl 8832
law 8837
subst 8835 5057 7526 8836 8838
spec 6133 112 6134
subst 8831 8832 8136 8839 8840
refl 8827
law 8842
subst 8830 8826 8136 8841 8843
* 8811 1
* 5 6131
= 8845 8846
spec 85 6128 8672
spec 8847 112 8848
subst 8825 8827 8137 8844 8849
refl 8822
law 8851
subst 8824 8816 8137 8850 8852
+ 1 8819
= 8820 8854
* 5051 1
* 5 70
= 8856 8857
spec 85 5 8672
spec 8858 112 8859
refl 8817
law 8861
subst 8855 8815 8128 8860 8862
subst 8821 8822 8524 8853 8863
* 8812 1
+ 8856 8845
= 8865 8866
+ 2768 5
* 8868 1
+ 5113 59
= 8869 8870
all 8871
spec 80 64 2693
spec 8872 8808 8873
spec 8867 112 8874
subst 8814 8817 8524 8864 8875
= 7475 2933
= 7474 1
+ 5 6128
* 8879 1
+ 17 6130
* 8881 5
= 8882 1
+ 59 8669
* 6130 5
+ 69 8885
= 8886 1
+ 64 8669
+ 5051 8885
+ 5051 1
= 8889 8890
= 8885 1
* 5 5060
* 5 597
* 17 8894
= 8895 1
* 64 590
spec 8858 590 8859
* 69 597
= 8899 6108
= 70 2876
spec 66 5 2693
spec 8901 1 8902
refl 2015
law 8904
subst 8900 59 64 8903 8905
= 1 8899
spec 5076 1 5077
spec 84 590 8908
subst 8907 2015 8893 8909 8905
subst 8896 2015 8897 8906 8910
subst 8896 8897 8808 8898 8911
* 17 5093
= 8913 70
spec 6122 1 6123
refl 8670
law 8916
subst 8914 5034 5060 8915 8917
spec 6133 1 6134
subst 8892 8670 8893 8918 8919
subst 8892 8893 8808 8912 8920
refl 8888
law 8922
subst 8891 8669 8808 8921 8923
+ 1 8885
= 8886 8925
refl 8884
law 8927
subst 8926 59 64 8903 8928
subst 8887 8888 8809 8924 8929
* 8881 1
+ 70 6131
= 8931 8932
spec 3592 6128 3593
spec 8933 1 8934
subst 8883 8884 8809 8930 8935
= 7474 64
= 6315 1
* 7163 5
* 7232 17
= 8940 1
+ 244 6136
+ 2918 6138
= 8943 1
+ 5 6136
+ 17 6138
= 8946 25
refl 8945
law 8948
subst 8947 6136 6128 6141 8949
+ 1 6138
= 8943 8951
spec 56 5 2693
refl 8942
law 8954
subst 8952 244 5 8953 8955
subst 8944 8945 8879 8950 8956
spec 7696 5 7697
subst 8941 8942 8879 8957 8958
= 6315 2876
refl 1120
law 8961
subst 8960 848 7163 7269 8962
subst 8938 8939 8879 8959 8963
refl 7467
law 8965
subst 8937 1120 8879 8964 8966
subst 8878 8880 8809 8936 8967
subst 8877 7467 8809 8968 8123
subst 8807 8810 8524 8876 8969
refl 8804
law 8971
subst 8806 7468 8524 8970 8972
* 1 7475
= 7476 8974
refl 7469
law 8976
subst 8975 638 7278 7327 8977
subst 8523 8804 8525 8973 8978
subst 8523 8525 8159 8803 8979
refl 8520
law 8981
subst 8522 7469 8159 8980 8982
+ 1 7476
= 7477 8984
= 7473 1
+ 8139 8142
* 7163 8987
+ 5047 8162
* 7232 8989
= 8990 1
+ 8987 8149
+ 8989 1
+ 5047 8294
= 8993 8994
spec 8514 8142 8515
spec 8995 8149 8996
* 51 8987
* 590 8987
+ 8998 8999
* 51 8989
* 597 8989
+ 9001 9002
= 9003 1
+ 8987 8999
+ 8989 9002
= 9006 8993
= 9002 1
+ 8148 8145
spec 8436 8145 8437
* 590 8139
* 590 8142
+ 9011 9012
* 597 5047
* 597 8162
+ 9014 9015
= 9016 1
+ 8148 9012
+ 8169 9015
= 9019 8434
= 9015 1
* 590 8141
* 1 9022
* 597 8161
* 5 9024
= 9025 59
= 9024 1
* 590 8140
* 5 9028
* 597 8132
* 17 9030
= 9031 70
= 9030 1
* 590 446
* 127 9034
* 597 590
* 446 9036
= 9037 8675
spec 6122 446 6123
refl 9035
law 9040
subst 9038 9034 8132 9039 9041
* 8146 446
* 8167 1
* 446 5033
= 9044 9045
all 8687
spec 86 127 2693
spec 9047 590 9048
spec 9046 446 9049
* 8630 446
* 597 446
* 9052 590
= 9053 5060
spec 6122 127 6123
refl 9051
law 9056
subst 9054 8630 8146 9055 9057
= 1 9053
* 9052 1
* 597 8675
= 9060 9061
spec 6153 127 6154
spec 9062 446 9063
subst 9059 9051 9028 9064 9057
subst 9033 9051 9043 9058 9065
subst 9033 9043 9035 9050 9066
subst 9033 9035 8143 9042 9067
refl 9029
law 9069
subst 9032 9028 8143 9068 9070
* 6128 8140
spec 6133 8140 6134
* 6136 8140
* 6138 8132
* 1 8132
= 9075 9076
refl 9074
law 9078
subst 9077 6136 6128 6141 9079
= 1 9075
spec 6148 8140 6155
subst 9081 9074 9022 9082 9079
subst 9027 9074 9072 9080 9083
subst 9027 9072 9029 9073 9084
subst 9027 9029 8144 9071 9085
refl 9023
law 9087
subst 9026 9022 8144 9086 9088
* 5060 8141
* 8894 1
* 5 5033
= 9091 9092
spec 85 590 8672
spec 9093 8141 9094
* 5034 8141
* 5093 8161
* 1 8161
= 9097 9098
refl 9096
law 9100
subst 9099 5034 5060 8915 9101
= 1 9097
spec 6153 1 6154
spec 5096 8141 9104
subst 9103 9096 9012 9105 9101
subst 9021 9096 9090 9102 9106
subst 9021 9090 9023 9095 9107
subst 9021 9023 8145 9089 9108
refl 9018
law 9110
subst 9020 9012 8145 9109 9111
+ 1 9015
= 9016 9113
= 9014 1
* 590 8138
* 1 9116
* 597 5046
* 5 9118
= 9119 59
= 9118 1
* 5 8630
* 17 9052
= 9123 70
refl 9122
law 9125
subst 9124 8630 8146 9055 9126
* 6128 127
spec 6133 127 6134
* 6136 127
* 6138 446
= 9131 8667
refl 9130
law 9133
subst 9132 6136 6128 6141 9134
= 1 9131
spec 6148 127 6155
subst 9136 9130 9116 9137 9134
subst 9121 9130 9128 9135 9138
subst 9121 9128 9122 9129 9139
subst 9121 9122 8147 9127 9140
refl 9117
law 9142
subst 9120 9116 8147 9141 9143
* 5060 8138
spec 9093 8138 9094
* 5034 8138
* 5093 5046
* 1 5046
= 9148 9149
refl 9147
law 9151
subst 9150 5034 5060 8915 9152
= 1 9148
spec 5096 8138 9104
subst 9154 9147 9011 9155 9152
subst 9115 9147 9145 9153 9156
subst 9115 9145 9117 9146 9157
subst 9115 9117 8148 9144 9158
refl 9013
law 9160
subst 9114 9011 8148 9159 9161
subst 9017 9018 9009 9112 9162
* 597 8220
+ 9014 5033
= 9164 9165
* 765 8
* 765 1
+ 6149 9168
= 9167 9169
all 9170
spec 74 590 2693
spec 9171 8139 9172
spec 9166 8142 9173
subst 9008 9013 9009 9163 9174
subst 9008 9009 8149 9010 9175
refl 9005
law 9177
subst 9007 8999 8149 9176 9178
+ 1 9002
= 9003 9180
= 9001 1
* 51 8139
* 51 8142
+ 9183 9184
* 51 5047
* 51 8162
+ 9186 9187
= 9188 1
+ 8139 9184
+ 5047 9187
= 9191 8220
spec 56 8142 2693
refl 9190
law 9194
subst 9192 9184 8142 9193 9195
+ 1 9187
= 9188 9197
spec 56 8139 2693
refl 9185
law 9200
subst 9198 9183 8139 9199 9201
subst 9189 9190 8987 9196 9202
* 51 8220
+ 9186 55
= 9204 9205
spec 8792 8139 8793
spec 9206 8142 9207
subst 9182 9185 8987 9203 9208
refl 9000
law 9210
subst 9181 8998 8987 9209 9211
subst 9004 9005 8992 9179 9212
spec 7696 8987 7697
subst 8991 9000 8992 9213 9214
subst 8991 8992 8151 8997 9215
* 7163 7465
* 7232 7472
= 9218 7694
= 7472 1
* 1 5067
+ 64 9221
* 9222 127
+ 5051 6104
* 9224 446
= 9225 1
* 64 127
* 9221 127
+ 9227 9228
* 6104 446
+ 5112 9230
= 9231 1
+ 8139 9228
+ 5047 9230
= 9234 8220
= 9230 1
* 5067 127
* 1 9237
* 5069 446
* 5 9239
= 9240 59
= 9239 1
* 446 127
* 5 9243
* 17 9034
= 9245 70
spec 5061 127 5062
refl 9244
law 9248
subst 9246 9243 8140 9247 9249
spec 5072 127 5078
subst 9242 9244 8141 9250 9251
refl 9238
law 9253
subst 9241 9237 8141 9252 9254
* 6104 1
* 5 5070
= 9256 9257
spec 85 5067 8672
spec 9258 127 9259
subst 9236 9238 8142 9255 9260
refl 9233
law 9262
subst 9235 9228 8142 9261 9263
+ 1 9230
= 9231 9265
spec 8858 127 8859
refl 9229
law 9268
subst 9266 9227 8139 9267 9269
subst 9232 9233 8987 9264 9270
* 9224 1
+ 8856 9256
= 9272 9273
spec 8872 9221 8873
spec 9274 127 9275
subst 9226 9229 8987 9271 9276
= 7472 8667
= 7471 1
+ 1 8667
* 5 9280
* 17 8879
= 9282 1
* 5 8667
+ 59 9284
* 17 6128
+ 69 9286
= 9287 1
+ 64 9284
+ 5051 9286
= 9290 8890
= 9286 1
* 64 446
spec 8858 446 8859
= 5038 5060
refl 1373
law 9296
subst 9295 59 64 8903 9297
= 1 5038
spec 84 446 8908
subst 9299 1373 9284 9300 9297
subst 9292 1373 9293 9298 9301
subst 9292 9293 9221 9294 9302
refl 9289
law 9304
subst 9291 9284 9221 9303 9305
+ 1 9286
= 9287 9307
refl 9285
law 9309
subst 9308 59 64 8903 9310
subst 9288 9289 9222 9306 9311
spec 3577 1 3578
spec 72 8667 9313
subst 9283 9285 9222 9312 9314
= 7471 70
= 1120 1
* 7278 1
= 8939 1
+ 55 8675
= 8942 1
+ 1 8675
= 8945 8
refl 9322
law 9324
subst 9323 8675 8667 8680 9325
+ 1 6136
= 8942 9327
spec 56 1 2693
refl 9320
law 9330
subst 9328 55 1 9329 9331
subst 9321 9322 9280 9326 9332
spec 7662 1 7663
subst 9319 9320 9280 9333 9334
= 1120 64
refl 6312
law 9337
subst 9336 638 7278 7327 9338
subst 9317 9318 9280 9335 9339
refl 7464
law 9341
subst 9316 6312 9280 9340 9342
subst 9279 9281 9222 9315 9343
subst 9278 7464 9222 9344 7870
subst 9220 9223 8987 9277 9345
refl 9217
law 9347
subst 9219 7465 8987 9346 9348
* 1 7472
= 7473 9350
refl 7466
law 9352
subst 9351 848 7163 7269 9353
subst 8986 9217 8988 9349 9354
subst 8986 8988 8151 9216 9355
refl 7470
law 9357
subst 8985 7466 8151 9356 9358
subst 7478 8520 8160 8983 9359
subst 7478 8160 8155 8519 9360
subst 8156 7470 8155 9361 9358
* 5 8132
* 1 9363
+ 9364 8808
+ 9221 9365
+ 64 9366
+ 112 127
* 9367 9368
* 17 8163
* 5 9370
+ 9371 8811
+ 6104 9372
+ 5051 9373
+ 127 446
* 9374 9375
= 9376 1
+ 8128 8139
+ 9378 8189
+ 8173 5047
+ 9380 8194
= 9381 1
+ 9380 1
= 9383 8254
spec 8578 8139 8579
spec 9384 8189 9385
subst 9382 8199 8155 8252 9386
* 64 9368
* 9366 9368
+ 9388 9389
* 5051 9375
* 9373 9375
+ 9391 9392
= 9393 1
+ 9378 9389
+ 9380 9392
= 9396 9383
= 9392 1
+ 8131 8142
+ 9399 8266
+ 8175 8162
+ 9401 8271
= 9402 1
+ 9401 1
= 9404 8320
* 112 8167
* 17 9406
+ 9407 5
+ 9408 1
+ 9407 8
= 9409 9410
all 9411
spec 23 8131 2693
spec 9412 8142 9413
spec 9405 8266 9414
subst 9403 8283 8189 8318 9415
* 9221 9368
* 9365 9368
+ 9417 9418
* 6104 9375
* 9372 9375
+ 9420 9421
= 9422 1
+ 9399 9418
+ 9401 9421
= 9425 9404
= 9421 1
+ 8135 8145
+ 9428 8340
+ 8178 8166
+ 9430 8345
= 9431 1
+ 9430 1
= 9433 8388
* 446 8372
* 112 9435
* 17 9436
+ 9437 5
+ 9438 1
+ 9437 8
= 9439 9440
all 9441
spec 23 8135 2693
spec 9442 8145 9443
spec 9434 8340 9444
subst 9432 8364 8266 8386 9445
* 9364 9368
* 8808 9368
+ 9447 9448
* 9371 9375
* 8811 9375
+ 9450 9451
= 9452 1
+ 9428 9448
+ 9430 9451
= 9455 9433
= 9451 1
* 8808 127
+ 8816 9458
* 8811 446
+ 8819 9460
= 9461 1
+ 8137 9458
+ 8181 9460
= 9464 8218
= 9460 1
* 1 9128
* 6130 446
* 5 9468
= 9469 59
= 9468 1
subst 9471 9122 8147 9127 9129
refl 9467
law 9473
subst 9470 9128 8147 9472 9474
spec 8847 127 8848
subst 9466 9467 8148 9475 9476
refl 9463
law 9478
subst 9465 9458 8148 9477 9479
+ 1 9460
= 9461 9481
refl 9459
law 9483
subst 9482 8816 8137 8850 9484
subst 9462 9463 8340 9480 9485
* 8811 128
+ 8819 8845
= 9487 9488
* 112 765
* 17 9490
* 9491 8
* 9491 5
* 9491 1
+ 9493 9494
= 9492 9495
all 9496
spec 74 8808 2693
spec 9497 112 9498
spec 9489 127 9499
subst 9457 9459 8340 9486 9500
refl 9454
law 9502
subst 9456 9448 8340 9501 9503
+ 1 9451
= 9452 9505
= 9450 1
* 9364 112
* 9364 127
+ 9508 9509
* 9371 127
* 9371 446
+ 9511 9512
= 9513 1
+ 8135 9509
+ 8178 9512
= 9516 8216
= 9512 1
* 9363 127
* 1 9519
* 9370 446
* 5 9521
= 9522 59
= 9521 1
* 8132 127
* 5 9525
* 8163 446
* 17 9527
= 9528 70
= 9527 1
* 446 8146
* 590 8167
= 9532 1
* 8140 590
* 8132 1
* 446 5034
= 9535 9536
spec 9047 446 9048
spec 9537 590 9538
* 9243 590
* 9034 597
= 9541 6108
refl 9540
law 9543
subst 9542 9243 8140 9247 9544
= 1 9541
* 9034 1
* 590 8675
= 9547 9548
spec 5097 127 5098
spec 9549 590 9550
subst 9546 9540 9531 9551 9544
subst 9533 9540 9534 9545 9552
subst 9533 9534 8143 9539 9553
* 446 8630
* 590 9052
= 9556 5034
refl 9555
law 9558
subst 9557 8630 8146 9055 9559
* 8163 1
* 590 5033
= 9561 9562
spec 5097 590 5098
spec 9563 127 9564
subst 9530 9555 9531 9560 9565
subst 9530 9531 8143 9554 9566
refl 9526
law 9568
subst 9529 9525 8143 9567 9569
* 9370 1
* 17 9561
= 9571 9572
spec 5076 8132 5077
spec 9573 127 9574
subst 9524 9526 8144 9570 9575
refl 9520
law 9577
subst 9523 9519 8144 9576 9578
* 9371 1
* 5 9571
= 9580 9581
spec 85 9363 8672
spec 9582 127 9583
subst 9518 9520 8145 9579 9584
refl 9515
law 9586
subst 9517 9509 8145 9585 9587
+ 1 9512
= 9513 9589
= 9511 1
* 9363 112
* 1 9592
* 9370 127
* 5 9594
= 9595 59
= 9594 1
* 8132 112
* 5 9598
* 8163 127
* 17 9600
= 9601 70
= 9600 1
* 446 5057
* 590 8833
= 9605 5034
refl 9604
law 9607
subst 9606 5057 7526 8836 9608
spec 9563 112 9564
subst 9603 9604 8611 9609 9610
subst 9603 8611 8133 8645 9611
refl 9599
law 9613
subst 9602 9598 8133 9612 9614
spec 9573 112 9574
subst 9597 9599 8134 9615 9616
refl 9593
law 9618
subst 9596 9592 8134 9617 9619
spec 9582 112 9583
subst 9591 9593 8135 9620 9621
refl 9510
law 9623
subst 9590 9508 8135 9622 9624
subst 9514 9515 9428 9588 9625
* 9371 128
+ 9511 9580
= 9627 9628
* 112 8372
* 17 9630
* 9631 8
* 9631 5
* 9631 1
+ 9633 9634
= 9632 9635
all 9636
spec 74 9364 2693
spec 9637 112 9638
spec 9629 127 9639
subst 9507 9510 9428 9626 9640
refl 9449
law 9642
subst 9506 9447 9428 9641 9643
subst 9453 9454 9429 9504 9644
* 9372 1
+ 9580 8845
= 9646 9647
+ 9631 5
* 9649 1
+ 9634 59
= 9650 9651
all 9652
spec 80 9364 2693
spec 9653 8808 9654
spec 9648 9368 9655
subst 9427 9449 9429 9645 9656
subst 9427 9429 8266 9446 9657
refl 9424
law 9659
subst 9426 9418 8266 9658 9660
+ 1 9421
= 9422 9662
= 9420 1
* 9221 112
+ 9665 9228
* 6104 127
+ 9667 9230
= 9668 1
+ 8131 9228
+ 8175 9230
= 9671 8209
refl 9670
law 9673
subst 9672 9228 8142 9261 9674
= 9668 9265
= 9667 1
* 1 8712
* 5069 127
* 5 9679
= 9680 59
= 9679 1
subst 9682 8706 8130 8711 8713
refl 9678
law 9684
subst 9681 8712 8130 9683 9685
spec 9258 112 9259
subst 9677 9678 8131 9686 9687
refl 9666
law 9689
subst 9676 9665 8131 9688 9690
subst 9669 9670 9399 9675 9691
* 6104 128
+ 9667 9256
= 9693 9694
* 17 7589
* 9696 8
* 9696 5
* 9696 1
+ 9698 9699
= 9697 9700
all 9701
spec 74 9221 2693
spec 9702 112 9703
spec 9695 127 9704
subst 9664 9666 9399 9692 9705
refl 9419
law 9707
subst 9663 9417 9399 9706 9708
subst 9423 9424 9400 9661 9709
* 9373 1
+ 9256 9646
= 9711 9712
+ 9696 5
* 9714 1
+ 9699 59
= 9715 9716
all 9717
spec 80 9221 2693
spec 9718 9365 9719
spec 9713 9368 9720
subst 9398 9419 9400 9710 9721
subst 9398 9400 8189 9416 9722
refl 9395
law 9724
subst 9397 9389 8189 9723 9725
+ 1 9392
= 9393 9727
= 9391 1
+ 8815 9227
+ 8818 5112
= 9731 1
+ 8128 9227
+ 8173 5112
= 9734 8202
refl 9733
law 9736
subst 9735 9227 8139 9267 9737
+ 1 5112
= 9731 9739
refl 9730
law 9741
subst 9740 8815 8128 8860 9742
subst 9732 9733 9378 9738 9743
* 5051 128
+ 8818 8856
= 9745 9746
* 2768 8
* 2768 5
+ 9749 5113
= 9748 9750
all 9751
spec 74 64 2693
spec 9752 112 9753
spec 9747 127 9754
subst 9729 9730 9378 9744 9755
refl 9390
law 9757
subst 9728 9388 9378 9756 9758
subst 9394 9395 9379 9726 9759
* 9374 1
+ 8856 9711
= 9761 9762
spec 8872 9366 8873
spec 9763 9368 9764
subst 9377 9390 9379 9760 9765
subst 9377 9379 8155 9387 9766
* 9367 1800
* 9374 1728
= 9769 9761
+ 1 446
= 2071 9771
spec 15 127 2693
spec 9772 112 9773
refl 9768
law 9775
subst 9770 1800 9368 9774 9776
* 1 1728
= 7462 9778
= 7461 1
* 8879 9280
* 8881 8879
= 9782 1
+ 9222 9365
+ 9224 1
+ 6104 1
+ 5051 9786
= 9785 9787
+ 8868 1
+ 2768 8
= 9789 9790
all 9791
spec 23 64 2693
spec 9792 9221 9793
spec 9788 9365 9794
* 6128 9280
+ 9281 9796
* 6130 8879
+ 9282 9798
= 9799 1
+ 9222 9796
+ 9224 9798
= 9802 9785
= 9798 1
+ 8808 9364
+ 8811 1
+ 1 8811
= 9806 9807
spec 15 8808 2693
spec 9808 9364 9809
* 6128 8667
+ 8669 9811
* 6130 6128
+ 8885 9813
= 9814 1
+ 8808 9811
+ 8811 9813
= 9817 9806
= 9813 1
* 5 9076
* 5 8163
* 17 9821
= 9822 1
* 64 8132
spec 8858 8132 8859
* 59 8132
* 69 8163
* 1 8163
= 9827 9828
refl 9826
law 9830
subst 9829 59 64 8903 9831
= 1 9827
spec 84 8132 8908
subst 9833 9826 9820 9834 9831
subst 9823 9826 9824 9832 9835
subst 9823 9824 9364 9825 9836
* 590 8667
* 5 9838
* 597 6128
* 17 9840
= 9841 70
= 9840 1
* 1 9034
* 5 9036
= 9845 59
refl 9844
law 9847
subst 9846 9034 8132 9039 9848
* 5060 446
spec 9093 446 9094
* 5034 446
* 5093 590
= 9853 5060
refl 9852
law 9855
subst 9854 5034 5060 8915 9856
= 1 9853
spec 5096 446 9104
subst 9858 9852 9838 9859 9856
subst 9843 9852 9850 9857 9860
subst 9843 9850 9844 9851 9861
subst 9843 9844 9076 9849 9862
refl 9839
law 9864
subst 9842 9838 9076 9863 9865
spec 6133 8667 6134
subst 9819 9839 9820 9866 9867
subst 9819 9820 9364 9837 9868
refl 9816
law 9870
subst 9818 9811 9364 9869 9871
+ 1 9813
= 9814 9873
refl 9812
law 9875
subst 9874 8669 8808 8921 9876
subst 9815 9816 9805 9872 9877
* 6130 8
+ 8885 6131
= 9879 9880
* 9490 8
* 9490 5
* 9490 1
+ 9883 9884
= 9882 9885
all 9886
spec 74 6128 2693
spec 9887 1 9888
spec 9881 8667 9889
subst 9804 9812 9805 9878 9890
subst 9804 9805 9365 9810 9891
refl 9801
law 9893
subst 9803 9796 9365 9892 9894
+ 1 9798
= 9799 9896
refl 9797
law 9898
subst 9897 9281 9222 9315 9899
subst 9800 9801 9784 9895 9900
spec 8933 9280 8934
subst 9783 9797 9784 9901 9902
subst 9783 9784 9367 9795 9903
* 8879 6312
* 8881 1120
= 9906 8931
refl 9905
law 9908
subst 9907 6312 9280 9340 9909
* 1 1120
= 7461 9911
refl 6313
law 9913
subst 9912 1120 8879 8964 9914
subst 9780 9905 9781 9910 9915
subst 9780 9781 9367 9904 9916
refl 6314
law 9918
subst 9779 6313 9367 9917 9919
subst 7463 9768 9369 9777 9920
subst 7463 9369 8155 9767 9921
subst 7463 8155 7470 9362 9922
subst 7463 7470 6315 8127 9923
mp 6316 7460 9924
mp 6311 2693 9925
intro 9926
gen 9927
mp 4924 4925 9928
intro 9929
dne 9930
mp 6278 2693 9931
intro 9932
gen 9933
mp 4924 4925 9934
intro 9935
dne 9936
mp 6245 2693 9937
intro 9938
gen 9939
mp 4924 4925 9940
intro 9941
dne 9942
intro 9943
intro 9944
intro 9945
gen 9946
gen 9947
gen 9948
gen 9949
gen 9950
mp 1766 6220 9951
intro 9952
spec 181 590 2693
= 2380 5
imp 9955 89
all 9956
imp 9957 89
= 2395 5
imp 9959 89
all 9960
imp 9961 89
imp 9958 9962
imp 2399 9963
= 2578 17
imp 9965 89
all 9966
imp 9967 89
= 2578 5
imp 9969 89
all 9970
imp 9971 89
imp 108 9972
imp 9968 9973
all 9974
spec 125 848 2693
spec 9975 446 9976
spec 9964 590 9977
mp 1027 9978 2693
spec 1032 112 2693
mp 1178 9980 2693
intro 9981
mp 1034 9979 9982
mp 4786 9954 9983
intro 9984
dne 9985
intro 9986
mp 1029 2693 9987
+ 765 590
= 9989 798
imp 5503 2241
imp 9991 89
imp 9992 89
imp 2178 9993
imp 9994 89
imp 9995 89
imp 2154 9996
imp 9997 89
imp 9998 89
imp 9990 9999
imp 10000 89
imp 10001 89
all 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
spec 1170 112 2693
+ 597 446
= 10012 765
= 1023 1552
imp 10014 89
all 10015
imp 10016 89
+ 1557 597
= 17 10018
imp 10019 89
all 10020
imp 10021 89
imp 10022 89
imp 10017 10023
imp 10024 89
imp 10025 89
imp 1550 10026
imp 10027 89
imp 10028 89
imp 258 10029
imp 10030 89
imp 10031 89
all 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 7751 89
imp 4922 10038
imp 10039 89
imp 10040 89
imp 1601 10041
imp 10042 89
imp 10043 89
imp 10037 10044
imp 10045 89
imp 10046 89
imp 10013 10047
imp 10048 89
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
all 10053
imp 10054 89
spec 10008 17 2693
+ 590 127
= 10057 597
= 2119 1323
imp 10059 89
all 10060
imp 10061 89
+ 1328 590
= 17 10063
imp 10064 89
all 10065
imp 10066 89
imp 10067 89
imp 10062 10068
imp 10069 89
imp 10070 89
imp 1320 10071
imp 10072 89
imp 10073 89
imp 258 10074
imp 10075 89
imp 10076 89
all 10077
imp 10078 89
imp 10079 89
all 10080
imp 10081 89
imp 7743 89
imp 5003 10083
imp 10084 89
imp 10085 89
imp 1214 10086
imp 10087 89
imp 10088 89
imp 10082 10089
imp 10090 89
imp 10091 89
imp 10058 10092
imp 10093 89
imp 10094 89
all 10095
imp 10096 89
spec 10053 5 2693
spec 10095 1 2693
mp 1178 2693 2693
mp 1214 2693 2693
mp 1249 2693 2693
mp 1146 2693 2693
mp 1251 10103 2693
intro 10104
mp 1271 10102 10105
intro 10106
mp 1274 10101 10107
intro 10108
mp 1277 10100 10109
intro 10110
mp 1280 10099 10111
intro 10112
mp 10097 10098 10113
intro 10114
mp 10055 10056 10115
intro 10116
mp 10010 10011 10117
intro 10118
intro 10119
mp 1173 9988 10120
intro 10121
intro 10122
intro 10123
intro 10124
intro 10125
intro 10126
gen 10127
gen 10128
gen 10129
gen 10130
gen 10131
gen 10132
gen 10133
mp 1530 9953 10134
intro 10135
= 2848 2080
= 3028 2827
* 848 127
= 10139 2833
* 1022 446
* 127 848
= 10141 10142
* 1222 590
* 446 1022
= 10144 10145
* 10144 193
* 10145 193
= 10147 10148
* 1187 597
* 10150 193
* 590 1222
* 10152 193
= 10151 10153
= 10150 10152
imp 10154 10155
* 1321 765
* 10157 193
= 10158 221
= 10157 5
imp 10159 10160
all 10161
spec 229 10144 2693
spec 10162 10145 10163
spec 10156 1 10164
* 10150 1
* 10152 1
= 10166 10167
* 10150 430
= 10169 1
* 1222 5038
* 10145 69
* 1187 5040
= 10173 1
= 6354 1
* 7474 446
* 6324 17
* 10177 590
= 10178 1
+ 5047 8169
* 10152 430
= 1 10181
= 10181 1
+ 446 8167
* 10184 5051
+ 590 8445
* 10186 2768
= 10187 1
* 8167 5051
+ 5052 10189
* 8445 2768
+ 5053 10191
= 10192 1
+ 5047 10189
+ 8223 10191
= 10195 8225
= 10191 1
* 446 8811
* 590 9491
= 10199 1
* 446 6130
* 5 10201
* 590 9490
* 17 10203
= 10204 70
= 10203 1
* 5046 597
* 7526 1
* 112 5034
= 10208 10209
* 2791 1
* 127 59
= 10211 10212
all 10213
spec 86 17 2693
spec 10214 446 10215
spec 10210 597 10216
* 5055 597
* 5057 765
* 1 765
= 10219 10220
refl 10218
law 10222
subst 10221 5055 5046 5063 10223
= 1 10219
* 5057 1
* 590 335
= 10226 10227
spec 5097 17 5098
spec 10228 597 10229
subst 10225 10218 10201 10230 10223
subst 10206 10218 10207 10224 10231
subst 10206 10207 8168 10217 10232
refl 10202
law 10234
subst 10205 10201 8168 10233 10235
* 5067 6130
spec 5072 6130 5078
* 5080 6130
* 5082 9490
* 1 9490
= 10240 10241
refl 10239
law 10243
subst 10242 5080 5067 5085 10244
= 1 10240
spec 5092 6130 5099
subst 10246 10239 10198 10247 10244
subst 10200 10239 10237 10245 10248
subst 10200 10237 10202 10238 10249
subst 10200 10202 8169 10236 10250
* 597 5051
* 446 10252
* 765 2768
* 590 10254
= 10255 5034
= 10254 1
* 5 6138
* 765 112
* 17 10259
= 10260 70
= 9168 10220
spec 66 597 2693
spec 10262 17 10263
refl 10258
law 10265
subst 10261 6138 6130 10264 10266
* 8894 17
* 17 765
* 10269 1
* 17 9168
= 10270 10271
spec 5076 597 5077
spec 10272 17 10273
* 5093 17
* 765 17
* 10276 112
= 10277 2890
spec 10262 5 10263
refl 10275
law 10280
subst 10278 5093 8894 10279 10281
= 1 10277
* 10276 1
* 765 70
= 10284 10285
* 798 5
* 10287 1
* 798 59
= 10288 10289
all 10290
spec 86 597 2693
spec 10291 5 10292
spec 10286 17 10293
subst 10283 10275 10252 10294 10281
subst 10257 10275 10268 10282 10295
subst 10257 10268 10258 10274 10296
subst 10257 10258 8811 10267 10297
refl 10253
law 10299
subst 10256 10252 8811 10298 10300
* 8445 1
* 590 9168
= 10302 10303
spec 5097 597 5098
spec 10304 5051 10305
subst 10197 10253 10198 10301 10306
subst 10197 10198 8169 10251 10307
refl 10194
law 10309
subst 10196 10189 8169 10308 10310
+ 1 10191
= 10192 10312
refl 10190
law 10314
subst 10313 5052 5047 5104 10315
subst 10193 10194 10180 10311 10316
* 10186 1
+ 5034 10302
= 10318 10319
spec 7545 8167 7546
spec 10320 5051 10321
subst 10188 10190 10180 10317 10322
* 10184 69
* 10186 430
= 10325 10318
refl 10324
law 10327
subst 10326 69 5051 5106 10328
* 1 430
= 10181 10330
= 10152 1
* 446 7232
+ 51 765
* 590 10334
= 10335 1
* 446 51
+ 10337 8167
* 590 51
+ 10339 8445
+ 1 8445
= 10340 10341
spec 53 446 2693
refl 10338
law 10344
subst 10342 10337 446 10343 10345
* 590 313
+ 10339 5034
= 10347 10348
spec 8754 51 8755
spec 10349 597 10350
subst 10336 10338 10184 10346 10351
= 10152 5034
= 1222 1
+ 1 765
= 2562 10355
spec 15 597 2693
spec 10356 51 10357
+ 765 51
= 1 10359
= 10359 1
+ 765 0
s 10362
= 10363 193
add0 597
law 10365
refl 7256
law 10367
subst 10364 7255 597 10366 10368
addS 597 0
law 10370
subst 10361 7256 1022 10369 10371
refl 7177
law 10373
subst 10360 7177 1022 10372 10374
subst 10354 7177 7232 10358 10375
refl 10145
law 10377
subst 10353 1022 7232 10376 10378
subst 10332 10333 10184 10352 10379
refl 10172
law 10381
subst 10331 10145 10184 10380 10382
subst 10183 10324 10185 10329 10383
subst 10183 10185 10180 10323 10384
subst 10182 10172 10180 10385 10382
* 8812 446
+ 2768 9491
* 10388 590
= 10389 1
+ 5112 9460
* 2768 590
* 9491 590
+ 10392 10393
= 10394 1
+ 5047 9460
+ 8223 10393
= 10397 8225
= 10393 1
* 9490 590
* 17 10400
= 10401 70
= 10400 1
* 765 590
* 112 10404
= 10405 335
spec 10262 446 10263
refl 9123
law 10408
subst 10406 9052 8167 10407 10409
* 112 9168
= 9884 10411
spec 10214 597 10215
spec 10412 446 10413
subst 10403 9123 8168 10410 10414
refl 9469
law 10416
subst 10402 9468 8168 10415 10417
* 17 9884
= 9494 10419
spec 5076 6130 5077
spec 10420 446 10421
subst 10399 9469 8169 10418 10422
refl 10396
law 10424
subst 10398 9460 8169 10423 10425
+ 1 10393
= 10394 10427
refl 10391
law 10429
subst 10428 5112 5047 5117 10430
subst 10395 10396 10180 10426 10431
* 10388 1
+ 5113 9494
= 10433 10434
+ 2779 5
* 10436 1
* 2779 1
+ 10438 59
= 10437 10439
all 10440
spec 80 5051 2693
spec 10441 8811 10442
spec 10435 446 10443
subst 10390 10391 10180 10432 10444
= 10178 5060
= 10177 1
+ 112 9490
* 10448 17
= 10449 1
* 9490 17
+ 430 10451
= 10452 1
+ 2768 10451
+ 2768 1
= 10454 10455
= 10451 1
* 112 10269
= 10458 1
* 5051 597
spec 5115 597 5116
* 430 765
= 10462 10220
refl 8899
law 10464
subst 10463 69 5051 5106 10465
= 1 10462
* 430 1
* 112 70
= 10468 10469
spec 10214 5 10215
spec 10470 597 10471
subst 10467 8899 8895 10472 10465
subst 10459 8899 10460 10466 10473
subst 10459 10460 8811 10461 10474
* 112 10276
= 10476 335
refl 8913
law 10478
subst 10477 5093 8894 10279 10479
spec 10412 5 10413
subst 10457 8913 8895 10480 10481
subst 10457 8895 8811 10475 10482
refl 8889
law 10484
subst 10456 8885 8811 10483 10485
+ 1 10451
= 10452 10487
refl 8886
law 10489
subst 10488 69 5051 5106 10490
subst 10453 8889 8812 10486 10491
* 10448 1
+ 335 9884
= 10493 10494
* 2853 1
+ 2792 59
= 10496 10497
all 10498
spec 80 17 2693
spec 10499 6130 10500
spec 10495 5 10501
subst 10450 8886 8812 10492 10502
= 10177 2876
= 6324 1
* 10334 112
= 10506 1
+ 2921 10259
= 10508 1
+ 112 10259
= 10510 113
refl 8946
law 10512
subst 10511 6138 6130 10264 10513
+ 1 10259
= 10508 10515
refl 8943
law 10517
subst 10516 2918 17 2952 10518
subst 10509 8946 8881 10514 10519
* 10334 1
+ 55 9168
= 10521 10522
spec 2964 597 2965
spec 10523 17 10524
subst 10507 8943 8881 10520 10525
= 6324 2890
refl 6315
law 10528
subst 10527 1022 7232 10376 10529
subst 10505 8940 8881 10526 10530
refl 7474
law 10532
subst 10504 6315 8881 10531 10533
subst 10447 8882 8812 10503 10534
refl 10176
law 10536
subst 10446 7474 8812 10535 10537
subst 10179 10387 10180 10445 10538
subst 10179 10180 10172 10386 10539
= 1 10178
+ 1022 127
= 10542 1222
imp 6469 5154
imp 6501 5191
imp 10545 89
imp 10546 89
imp 3998 10547
imp 10548 89
imp 10549 89
imp 6477 10550
imp 10551 89
imp 10552 89
all 10553
imp 10554 89
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 6475 10564
imp 10565 89
imp 10544 10566
imp 10567 89
imp 6596 5221
imp 6663 5293
imp 10570 89
imp 10571 89
imp 6639 10572
imp 10573 89
imp 10574 89
imp 6604 10575
imp 10576 89
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 6602 10589
imp 10590 89
imp 10569 10591
imp 10592 89
+ 1222 446
= 10594 1187
* 6324 1
* 10596 590
= 10597 6354
imp 4922 10598
imp 6438 10599
imp 6566 10600
imp 10595 10601
imp 10593 10602
imp 6731 5356
imp 6798 5429
imp 10605 89
imp 10606 89
imp 6774 10607
imp 10608 89
imp 10609 89
imp 6739 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
all 10622
imp 10623 89
imp 6737 10624
imp 10625 89
imp 10604 10626
imp 10627 89
+ 1187 590
= 10629 1321
* 1048 765
s 10631
+ 10632 1
= 10633 2511
imp 10634 89
all 10635
imp 10636 89
+ 2516 10631
= 17 10638
imp 10639 89
all 10640
imp 10641 89
imp 10642 89
imp 10637 10643
imp 10644 89
imp 10645 89
imp 2508 10646
imp 10647 89
imp 10648 89
imp 258 10649
imp 10650 89
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
= 2239 6381
imp 5503 10658
imp 2354 10659
imp 10657 10660
imp 10630 10661
imp 10628 10662
all 10663
imp 6841 5516
imp 6908 5590
imp 10666 89
imp 10667 89
imp 6884 10668
imp 10669 89
imp 10670 89
imp 6849 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
imp 10676 89
all 10677
imp 10678 89
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
all 10683
imp 10684 89
imp 6847 10685
imp 10686 89
imp 10665 10687
imp 10688 89
+ 1321 597
= 10690 1450
imp 2536 5617
imp 3319 10692
imp 10691 10693
imp 10689 10694
all 10695
all 10696
imp 6952 5629
imp 7018 5703
imp 10699 89
imp 10700 89
imp 6994 10701
imp 10702 89
imp 10703 89
imp 6959 10704
imp 10705 89
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
all 10710
imp 10711 89
imp 10712 89
all 10713
imp 10714 89
imp 10715 89
all 10716
imp 10717 89
imp 6957 10718
imp 10719 89
imp 10698 10720
imp 10721 89
imp 6501 5728
imp 3998 10723
imp 6477 10724
imp 10722 10725
all 10726
all 10727
all 10728
= 7053 1048
imp 10730 89
all 10731
imp 10732 89
imp 10733 1028
= 5624 2319
imp 10735 89
all 10736
imp 10737 89
+ 3284 112
= 10739 3963
= 637 6969
imp 10741 89
all 10742
imp 10743 89
+ 6974 127
= 17 10745
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
imp 10744 10750
imp 10751 89
imp 10752 89
imp 6966 10753
imp 10754 89
imp 10755 89
imp 258 10756
imp 10757 89
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 1152
imp 10765 89
imp 10766 89
imp 7099 10767
imp 10768 89
imp 10769 89
imp 10740 10770
imp 10771 89
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
imp 10778 89
all 10779
imp 10780 89
imp 10781 89
all 10782
imp 10783 89
imp 10738 10784
imp 10785 89
imp 10734 10786
imp 10787 89
imp 6663 1252
imp 6639 10789
imp 6604 10790
imp 10788 10791
all 10792
all 10793
all 10794
all 10795
+ 3971 1
= 10797 590
imp 10798 89
all 10799
imp 10800 89
imp 10801 1028
= 1030 2501
imp 10803 89
all 10804
imp 10805 89
= 1035 5533
s 5852
= 169 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 297
all 10813
all 10814
s 5860
* 10816 5
s 10817
= 1046 10818
imp 10819 89
all 10820
imp 10821 89
* 1 10818
+ 10823 446
= 17 10824
imp 10825 89
all 10826
imp 10827 89
imp 10828 89
imp 10822 10829
imp 10830 89
imp 10831 89
imp 10815 10832
imp 10833 89
imp 10834 89
imp 258 10835
imp 10836 89
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
all 10841
imp 10842 89
imp 10843 1155
imp 10844 89
imp 10845 89
imp 10807 10846
imp 10847 89
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 10854 89
all 10855
imp 10856 89
imp 10857 89
all 10858
imp 10859 89
imp 10806 10860
imp 10861 89
imp 10802 10862
imp 10863 89
= 1177 2319
imp 6774 1253
imp 10865 10866
imp 10864 10867
all 10868
all 10869
all 10870
all 10871
all 10872
spec 1262 1222 2693
spec 10873 1022 10874
spec 10796 446 10875
spec 10729 127 10876
spec 10697 6324 10877
spec 10664 6315 10878
spec 10603 5 10879
mp 10568 10880 2693
= 10594 1
s 3375
s 5318
= 10884 193
refl 10883
law 10886
subst 10885 3375 765 2693 10887
+ 127 597
+ 51 10889
= 1 10884
= 10884 1
+ 10889 51
+ 446 765
+ 10894 51
= 10895 1
+ 127 7232
+ 446 313
+ 51 2071
= 10898 10899
+ 590 8
+ 5 1030
= 10901 10902
all 10903
spec 34 127 2693
spec 10904 51 10905
spec 10900 597 10906
+ 127 7177
+ 446 10359
= 10909 2071
refl 10908
law 10911
subst 10910 7177 7232 10358 10912
+ 10894 1
+ 446 2562
= 10914 10915
+ 590 5
+ 10917 1
= 10918 10901
all 10919
spec 23 127 2693
spec 10920 597 10921
spec 10916 51 10922
subst 10896 10908 10897 10913 10923
subst 10896 10897 10890 10907 10924
s 10889
= 1 10895
+ 10889 0
s 10928
+ 10894 0
s 10930
= 10931 193
add0 10889
law 10933
refl 10929
law 10935
subst 10932 10928 10889 10934 10936
addS 10889 0
law 10938
subst 10896 10929 10926 10937 10939
refl 10893
law 10941
subst 10927 10893 10926 10940 10942
spec 10356 127 10357
subst 10885 3375 10889 10944 10887
subst 10892 10926 10893 10943 10945
subst 10892 10893 10890 10925 10946
subst 10891 10883 10890 10947 10887
+ 7232 127
+ 10334 446
= 10950 1
+ 51 3375
+ 51 5318
= 10953 313
refl 10952
law 10955
subst 10954 3375 10889 10944 10956
+ 10334 1
+ 51 2562
= 10958 10959
spec 7207 597 7208
spec 10960 127 10961
subst 10951 10952 10890 10957 10962
= 10594 9771
refl 10542
law 10965
subst 10964 1022 7232 10376 10966
subst 10882 10949 10890 10963 10967
subst 10882 10890 10883 10948 10968
subst 10882 10883 1222 10888 10969
mp 10543 10881 10970
= 740 1087
imp 10972 89
all 10973
imp 10974 89
+ 1092 112
= 17 10976
imp 10977 89
all 10978
imp 10979 89
imp 10980 89
imp 10975 10981
imp 10982 89
imp 10983 89
imp 1083 10984
imp 10985 89
imp 10986 89
imp 258 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
imp 10992 89
all 10993
imp 10994 89
* 1085 112
s 10996
+ 10997 1
= 10998 2329
imp 10999 89
all 11000
imp 11001 89
+ 2334 10996
= 17 11003
imp 11004 89
all 11005
imp 11006 89
imp 11007 89
imp 11002 11008
imp 11009 89
imp 11010 89
imp 2326 11011
imp 11012 89
imp 11013 89
imp 258 11014
imp 11015 89
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
all 11020
imp 11021 89
imp 10995 11022
spec 888 765 2693
spec 11023 112 11024
mp 5148 11025 2693
mp 6438 10971 11026
mp 6407 11027 7395
mp 1859 11028 2693
subst 10541 10176 6324 11029 10537
subst 10175 10176 10172 10540 11030
* 1187 1
= 10173 11032
refl 10171
law 11034
subst 11033 5038 112 6102 11035
subst 10174 6324 10172 11031 11036
* 17 8445
* 5 11038
+ 6104 11039
= 1 10173
* 10334 6104
+ 51 798
* 11043 9696
= 11044 1
* 51 6104
* 765 6104
+ 11046 11047
* 51 9696
* 798 9696
+ 11049 11050
= 11051 1
+ 6104 11047
+ 9696 11050
+ 9696 1
= 11054 11055
= 11050 1
* 765 5069
* 5 11058
* 798 7589
* 17 11060
= 11061 70
= 11060 1
* 17 10404
* 798 597
* 112 11065
= 11066 335
* 798 1
* 1 798
= 11068 11069
spec 66 765 2693
spec 11070 590 11071
refl 11064
law 11073
subst 11067 10404 8445 11072 11074
* 10269 590
* 112 798
* 11077 1
* 112 11068
= 11078 11079
spec 10214 765 10215
spec 11080 590 11081
* 10276 590
* 798 112
* 11084 597
= 11085 6108
spec 11070 17 11071
refl 11083
law 11088
subst 11086 10276 10269 11087 11089
= 1 11085
* 11084 1
* 798 335
= 11092 11093
* 1036 5
* 11095 1
* 1036 59
= 11096 11097
all 11098
spec 86 765 2693
spec 11099 17 11100
spec 11094 590 11101
subst 11091 11083 11058 11102 11089
subst 11063 11083 11076 11090 11103
subst 11063 11076 11064 11082 11104
subst 11063 11064 11038 11075 11105
refl 11059
law 11107
subst 11062 11058 11038 11106 11108
* 5 765
* 11110 5069
* 17 798
* 11112 1
* 17 11068
= 11113 11114
spec 5076 765 5077
spec 11115 5069 11116
* 6149 5069
* 798 17
* 11119 7589
* 1 7589
= 11120 11121
spec 11070 5 11071
refl 11118
law 11124
subst 11122 6149 11110 11123 11125
= 1 11120
* 11119 1
* 798 70
= 11128 11129
spec 11099 5 11100
spec 11130 5069 11131
subst 11127 11118 11047 11132 11125
subst 11057 11118 11111 11126 11133
subst 11057 11111 11059 11117 11134
subst 11057 11059 11039 11109 11135
refl 11053
law 11137
subst 11056 11047 11039 11136 11138
+ 1 11050
= 11051 11140
spec 56 6104 2693
refl 11048
law 11143
subst 11141 11046 6104 11142 11144
subst 11052 11053 11040 11139 11145
* 11043 1
+ 55 11068
= 11147 11148
spec 2964 765 2965
spec 11149 6104 11150
subst 11045 11048 11040 11146 11151
* 10334 5038
* 11043 5040
= 11154 11147
refl 11153
law 11156
subst 11155 5038 6104 6113 11157
* 1 5040
= 10173 11159
= 1187 1
+ 1 798
= 2678 11162
spec 15 765 2693
spec 11163 51 11164
+ 798 51
= 1 11166
= 11166 1
+ 798 0
s 11169
= 11170 193
add0 765
law 11172
refl 10363
law 11174
subst 11171 10362 765 11173 11175
addS 765 0
law 11177
subst 11168 10363 1222 11176 11178
refl 10359
law 11180
subst 11167 10359 1222 11179 11181
subst 11161 10359 10334 11165 11182
subst 11160 1222 10334 11183 11035
subst 10174 11153 11042 11158 11184
subst 10174 11042 11040 11152 11185
subst 11041 10171 11040 11186 11035
* 10186 5051
* 597 798
+ 597 11189
* 11190 2768
= 11191 1
* 8445 5051
+ 6115 11193
* 11189 2768
+ 6116 11195
= 11196 1
+ 6104 11193
+ 9696 11195
= 11199 11055
= 11195 1
* 5 10269
* 590 11202
* 17 11077
* 597 11204
= 11205 1
* 590 10269
* 5 11207
* 597 11077
* 17 11209
= 11210 70
= 11209 1
* 5069 765
* 7589 1
* 112 5033
= 11214 11215
spec 10214 590 10215
spec 11216 765 11217
* 5082 765
* 6119 798
= 11220 11069
refl 11219
law 11222
subst 11221 5082 5069 6124 11223
= 1 11220
* 6119 1
* 597 335
= 11226 11227
spec 6153 17 6154
spec 11228 765 11229
subst 11225 11219 11207 11230 11223
subst 11212 11219 11213 11224 11231
subst 11212 11213 11038 11218 11232
refl 11208
law 11234
subst 11211 11207 11038 11233 11235
* 6128 10269
spec 6133 10269 6134
* 6136 10269
* 6138 11077
* 1 11077
= 11240 11241
refl 11239
law 11243
subst 11242 6136 6128 6141 11244
= 1 11240
spec 6148 10269 6155
subst 11246 11239 11203 11247 11244
subst 11206 11239 11237 11245 11248
subst 11206 11237 11208 11238 11249
subst 11206 11208 11039 11236 11250
* 765 5051
* 590 11252
* 798 2768
* 597 11254
= 11255 5033
= 11254 1
* 5 10276
* 17 11084
= 11259 70
refl 11258
law 11261
subst 11260 10276 10269 11087 11262
* 11110 17
spec 11115 17 11116
* 6149 17
* 11119 112
= 11267 2890
refl 11266
law 11269
subst 11268 6149 11110 11123 11270
= 1 11267
spec 11130 17 11131
subst 11272 11266 11252 11273 11270
subst 11257 11266 11264 11271 11274
subst 11257 11264 11258 11265 11275
subst 11257 11258 11202 11263 11276
refl 11253
law 11278
subst 11256 11252 11202 11277 11279
* 11189 1
* 597 11068
= 11281 11282
spec 6153 765 6154
spec 11283 5051 11284
subst 11201 11253 11203 11280 11285
subst 11201 11203 11039 11251 11286
refl 11198
law 11288
subst 11200 11193 11039 11287 11289
+ 1 11195
= 11196 11291
refl 11194
law 11293
subst 11292 6115 6104 6160 11294
subst 11197 11198 11040 11290 11295
* 11190 1
+ 5033 11281
= 11297 11298
+ 765 5
* 11300 1
+ 9168 59
= 11301 11302
all 11303
spec 80 590 2693
spec 11304 8445 11305
spec 11299 5051 11306
subst 11192 11194 11040 11296 11307
* 10186 69
* 11190 430
= 11310 11297
refl 11309
law 11312
subst 11311 69 5051 5106 11313
= 10169 10330
= 10150 1
* 10334 590
* 11043 597
= 11318 1
* 51 590
+ 11320 10404
* 51 597
+ 11322 11065
= 11323 1
+ 590 10404
+ 597 11065
= 11326 2380
refl 11325
law 11328
subst 11327 10404 8445 11072 11329
+ 1 11065
= 11323 11331
spec 56 590 2693
refl 11321
law 11334
subst 11332 11320 590 11333 11335
subst 11324 11325 10186 11330 11336
spec 11149 590 11150
subst 11319 11321 10186 11337 11338
= 10150 6108
refl 10144
law 11341
subst 11340 1222 10334 11183 11342
subst 11316 11317 10186 11339 11343
* 10144 69
refl 11345
law 11346
subst 11315 10144 10186 11344 11347
subst 10170 11309 11188 11314 11348
subst 10170 11188 11040 11308 11349
subst 10170 11040 10171 11187 11350
subst 10170 10171 10172 11037 11351
subst 10168 69 193 2693 11352
mp 10149 10165 11353
mp 10146 2693 11354
intro 11355
gen 11356
mp 4933 5016 11357
intro 11358
dne 11359
mp 10143 2693 11360
intro 11361
gen 11362
mp 4928 4929 11363
intro 11364
dne 11365
mp 10140 2693 11366
intro 11367
gen 11368
mp 4924 4925 11369
intro 11370
dne 11371
mp 10138 2693 11372
intro 11373
gen 11374
mp 4924 4925 11375
intro 11376
dne 11377
mp 10137 2693 11378
intro 11379
gen 11380
mp 1310 3803 11381
intro 11382
dne 11383
mp 1512 2693 11384
intro 11385
= 646 2080
* 636 0
* 1 380
= 11388 11389
imp 4063 191
imp 1690 11391
= 3089 17
imp 11393 89
all 11394
imp 11395 89
imp 11396 191
= 25 848
imp 11398 89
all 11399
imp 11400 89
= 1177 1187
imp 3123 1275
imp 11403 89
imp 11404 89
imp 11402 11405
imp 11406 89
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
imp 11413 89
all 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
imp 11401 11419
imp 11420 89
imp 11397 11421
imp 11422 89
imp 11423 191
imp 11396 11424
all 11425
spec 1300 380 2693
spec 11426 168 11427
spec 11392 1 11428
mp 1407 11429 4531
mp 1509 11430 2693
subst 4334 1 0 11431 4387
= 11388 1
* 0 168
= 1 3753
= 3753 1
+ 51 17
* 0 11437
spec 49 11437 2693
= 3753 48
= 380 1
+ 17 51
spec 3605 51 3606
= 1 2734
= 2734 1
s 4620
= 2745 193
add0 17
law 11448
refl 11446
law 11450
subst 11447 4620 17 11449 11451
addS 17 0
law 11453
subst 11445 11446 168 11452 11454
refl 11442
law 11456
subst 11444 11442 168 11455 11457
subst 11441 11442 11437 11443 11458
refl 11434
law 11460
subst 11440 168 11437 11459 11461
subst 11436 11438 0 11439 11462
subst 11435 11434 0 11463 11461
* 2736 0
mul0 2736
law 11466
* 1 0
= 11388 11468
* 380 0
refl 11470
law 11471
subst 11469 380 2736 2760 11472
subst 11433 11465 0 11467 11473
subst 11433 0 11434 11464 11474
subst 11390 0 1 11432 11475
subst 11387 0 5 4465 11476
mp 1512 2693 11477
intro 11478
mp 3776 11386 11479
intro 11480
dne 11481
intro 11482
intro 11483
gen 11484
gen 11485
gen 11486
gen 11487
mp 1518 10136 11488
intro 11489
mp 1268 2693 2693
intro 11491
intro 11492
mp 1295 2693 11493
intro 11494
dne 11495
mp 1267 11496 2693
intro 11497
intro 11498
gen 11499
gen 11500
gen 11501
mp 1301 11490 11502
intro 11503
mp 1173 2693 2693
intro 11505
intro 11506
mp 1175 2693 11507
intro 11508
dne 11509
mp 1034 11510 9982
= 5043 112
= 5044 127
* 2930 597
= 11514 446
* 9243 765
= 11516 590
* 9034 798
= 11518 1
= 1 597
= 2578 1050
imp 11521 89
all 11522
imp 11523 89
+ 1055 798
= 17 11525
imp 11526 89
all 11527
imp 11528 89
imp 11529 89
imp 11524 11530
imp 11531 89
imp 11532 89
imp 1045 11533
imp 11534 89
imp 11535 89
imp 258 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
= 5216 2416
imp 11545 89
all 11546
imp 11547 89
+ 2421 1036
= 17 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 11548 11554
imp 11555 89
imp 11556 89
imp 2414 11557
imp 11558 89
imp 11559 89
imp 258 11560
imp 11561 89
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
all 11566
imp 11567 89
= 740 2416
imp 11569 89
all 11570
imp 11571 89
+ 2421 112
= 17 11573
imp 11574 89
all 11575
imp 11576 89
imp 11577 89
imp 11572 11578
imp 11579 89
imp 11580 89
imp 2414 11581
imp 11582 89
imp 11583 89
imp 258 11584
imp 11585 89
imp 11586 89
all 11587
imp 11588 89
imp 11589 89
all 11590
imp 11591 89
= 597 1
imp 11592 11593
imp 11568 11594
= 740 2598
imp 11596 89
all 11597
imp 11598 89
+ 2603 112
= 17 11600
imp 11601 89
all 11602
imp 11603 89
imp 11604 89
imp 11599 11605
imp 11606 89
imp 11607 89
imp 2596 11608
imp 11609 89
imp 11610 89
imp 258 11611
imp 11612 89
imp 11613 89
all 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11619 104
imp 5287 11620
all 11621
spec 1020 1036 2693
spec 11622 590 11623
spec 11595 17 11624
mp 11544 11625 2693
mp 1075 11626 2693
refl 590
law 11628
subst 11520 590 17 11627 11629
* 8667 798
= 11631 112
= 1 590
= 2395 1087
imp 11634 89
all 11635
imp 11636 89
+ 1092 765
= 17 11638
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
imp 11637 11643
imp 11644 89
imp 11645 89
imp 1083 11646
imp 11647 89
imp 11648 89
imp 258 11649
imp 11650 89
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
all 11655
imp 11656 89
= 740 1050
imp 11658 89
all 11659
imp 11660 89
+ 1055 112
= 17 11662
imp 11663 89
all 11664
imp 11665 89
imp 11666 89
imp 11661 11667
imp 11668 89
imp 11669 89
imp 1045 11670
imp 11671 89
imp 11672 89
imp 258 11673
imp 11674 89
imp 11675 89
all 11676
imp 11677 89
imp 11678 89
all 11679
imp 11680 89
= 590 1
imp 11681 11682
imp 11544 11683
imp 11592 104
imp 5185 11685
all 11686
spec 1020 798 2693
spec 11687 446 11688
spec 11684 5 11689
mp 11657 11690 2693
mp 1112 11691 2693
refl 446
law 11693
subst 11633 446 5 11692 11694
* 70 798
= 11696 112
= 1023 1323
imp 11698 89
all 11699
imp 11700 89
+ 1328 597
= 17 11702
imp 11703 89
all 11704
imp 11705 89
imp 11706 89
imp 11701 11707
imp 11708 89
imp 11709 89
imp 1320 11710
imp 11711 89
imp 11712 89
imp 258 11713
imp 11714 89
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
all 11719
imp 11720 89
= 2395 1552
imp 11722 89
all 11723
imp 11724 89
+ 1557 765
= 17 11726
imp 11727 89
all 11728
imp 11729 89
imp 11730 89
imp 11725 11731
imp 11732 89
imp 11733 89
imp 1550 11734
imp 11735 89
imp 11736 89
imp 258 11737
imp 11738 89
imp 11739 89
all 11740
imp 11741 89
imp 11742 89
all 11743
imp 11744 89
= 446 1
imp 7364 11746
imp 11745 11747
imp 10995 104
imp 1112 11749
all 11750
spec 1020 597 2693
spec 11751 127 11752
spec 11748 1 11753
mp 11721 11754 2693
imp 589 297
all 11756
all 11757
s 1510
= 637 11759
imp 11760 89
all 11761
imp 11762 89
* 1 11759
+ 11764 127
= 17 11765
imp 11766 89
all 11767
imp 11768 89
imp 11769 89
imp 11763 11770
imp 11771 89
imp 11772 89
imp 11758 11773
imp 11774 89
imp 11775 89
imp 258 11776
imp 11777 89
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
all 11782
imp 11783 89
+ 798 597
= 1035 11785
= 2739 10355
= 127 765
imp 11787 11788
= 9771 13
= 446 5
imp 11790 11791
all 11792
spec 46 112 2693
spec 11793 597 11794
spec 11789 798 11795
+ 1036 127
= 11797 1
+ 1036 765
= 1 11799
refl 11785
law 11801
subst 11800 11785 1036 2693 11802
subst 11798 1036 11785 11803 2693
mp 11786 11796 11804
subst 11784 112 597 11805 2693
mp 4974 11755 11806
subst 2852 127 1 11807 2871
subst 11697 1 127 11808 2693
subst 11632 5 446 11695 11809
subst 11519 17 590 11630 11810
intro 11811
mp 1148 2693 2693
intro 11813
intro 11814
mp 1150 2693 11815
intro 11816
dne 11817
mp 1148 11812 11818
intro 11819
intro 10103
intro 11821
mp 1150 2693 11822
intro 11823
dne 11824
mp 1146 11820 11825
intro 11826
mp 1151 2693 2693
intro 11828
intro 11829
mp 1153 2693 11830
intro 11831
dne 11832
mp 1151 11827 11833
intro 11834
mp 1112 2693 2693
intro 11836
intro 11837
mp 1153 2693 11838
intro 11839
dne 11840
mp 1112 11835 11841
intro 11842
mp 1154 2693 2693
intro 11844
intro 11845
mp 1156 2693 11846
intro 11847
dne 11848
mp 1154 11843 11849
intro 11850
mp 1075 2693 2693
intro 11852
intro 11853
mp 1156 2693 11854
intro 11855
dne 11856
mp 1075 11851 11857
intro 11858
mp 1157 2693 2693
intro 11860
intro 11861
mp 1159 2693 11862
intro 11863
dne 11864
mp 1157 11859 11865
intro 11866
mp 1037 2693 2693
intro 11868
intro 11869
mp 1159 2693 11870
intro 11871
dne 11872
mp 1037 11867 11873
intro 11874
mp 1160 11875 2693
mp 11517 2693 11876
intro 11877
gen 11878
mp 1162 2693 11879
intro 11880
dne 11881
mp 11515 2693 11882
intro 11883
gen 11884
mp 1165 2693 11885
intro 11886
dne 11887
mp 11513 2693 11888
intro 11889
gen 11890
mp 1168 2693 11891
intro 11892
dne 11893
mp 11512 2693 11894
intro 11895
gen 11896
mp 1171 11511 11897
intro 11898
dne 11899
intro 11900
intro 11901
intro 11902
intro 11903
intro 11904
gen 11905
gen 11906
gen 11907
gen 11908
gen 11909
gen 11910
gen 11911
mp 1263 11504 11912
intro 11913
= 169 1022
imp 11915 89
all 11916
imp 11917 89
imp 11918 297
all 11919
all 11920
* 1685 5
s 11922
= 637 11923
imp 11924 89
all 11925
imp 11926 89
* 1 11923
+ 11928 127
= 17 11929
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 11927 11934
imp 11935 89
imp 11936 89
imp 11921 11937
imp 11938 89
imp 11939 89
imp 258 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
= 740 11923
imp 11949 89
all 11950
imp 11951 89
+ 11928 112
= 17 11953
imp 11954 89
all 11955
imp 11956 89
imp 11957 89
imp 11952 11958
imp 11959 89
imp 11960 89
imp 11921 11961
imp 11962 89
imp 11963 89
imp 258 11964
imp 11965 89
imp 11966 89
all 11967
imp 11968 89
imp 11969 89
all 11970
imp 11971 89
imp 11972 104
imp 11948 11973
all 11974
all 11975
imp 1020 11976
all 11977
= 637 245
imp 11979 89
all 11980
imp 11981 89
+ 250 127
= 17 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11982 11988
imp 11989 89
imp 11990 89
imp 300 11991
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
imp 917 104
imp 12002 12003
all 12004
all 12005
ind 1020
spec 919 1 2693
mp 917 12008 2693
subst 4334 1 51 12009 4387
spec 919 5 2693
mp 12002 12011 2693
subst 4178 51 1 12010 12012
intro 12013
intro 12014
gen 12015
gen 12016
mp 12006 12007 12017
= 17 385
imp 12019 89
imp 1146 12020
imp 12021 89
imp 12022 89
all 12023
= 169 1222
imp 12025 89
all 12026
imp 12027 89
imp 12028 297
all 12029
all 12030
* 3088 5
s 12032
= 740 12033
imp 12034 89
all 12035
imp 12036 89
* 1 12033
+ 12038 112
= 17 12039
imp 12040 89
all 12041
imp 12042 89
imp 12043 89
imp 12037 12044
imp 12045 89
imp 12046 89
imp 12031 12047
imp 12048 89
imp 12049 89
imp 258 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
imp 12055 89
all 12056
imp 12057 89
= 5 646
imp 12059 89
imp 5003 12060
imp 12061 89
imp 12062 89
all 12063
imp 12064 89
imp 12058 12065
spec 988 17 2693
spec 12066 5 12067
mp 11948 12068 2693
= 17 646
imp 12070 89
imp 5003 12071
imp 12072 89
imp 12073 89
all 12074
= 637 12033
imp 12076 89
all 12077
imp 12078 89
+ 12038 127
= 17 12080
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
imp 12079 12085
imp 12086 89
imp 12087 89
imp 12031 12088
imp 12089 89
imp 12090 89
imp 258 12091
imp 12092 89
imp 12093 89
all 12094
imp 12095 89
imp 12096 89
all 12097
imp 12098 89
= 169 1187
imp 12100 89
all 12101
imp 12102 89
imp 12103 297
all 12104
all 12105
* 3177 5
s 12107
= 740 12108
imp 12109 89
all 12110
imp 12111 89
* 1 12108
+ 12113 112
= 17 12114
imp 12115 89
all 12116
imp 12117 89
imp 12118 89
imp 12112 12119
imp 12120 89
imp 12121 89
imp 12106 12122
imp 12123 89
imp 12124 89
imp 258 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
= 5 6312
imp 12134 89
imp 4922 12135
imp 12136 89
imp 12137 89
all 12138
imp 12139 89
imp 12133 12140
spec 988 112 2693
spec 12141 5 12142
mp 12099 12143 2693
= 7480 1
mp 12070 2693 2693
intro 12146
intro 12147
mp 12072 2693 12148
intro 12149
dne 12150
subst 3638 17 646 12151 3706
= 7480 6312
imp 4922 4178
imp 1917 12154
imp 5503 104
imp 1372 12156
all 12157
spec 12158 5 2693
spec 12155 1 12159
= 112 643
imp 12161 89
imp 1859 12162
mp 1859 2693 2693
intro 12164
intro 12165
mp 12163 2693 12166
intro 12167
dne 12168
mp 1859 12160 12169
mp 5003 2693 2693
intro 12171
intro 12172
mp 12072 2693 12173
intro 12174
dne 12175
mp 5003 12170 12176
refl 643
law 12178
subst 12153 5 1 12177 12179
subst 12145 646 17 12152 12180
mp 12161 2693 2693
intro 12182
intro 12183
mp 12163 2693 12184
intro 12185
dne 12186
subst 5042 643 17 12181 12187
mp 3777 2693 12188
intro 12189
gen 12190
mp 12075 12144 12191
intro 12192
dne 12193
mp 37 2693 12194
intro 12195
gen 12196
mp 12024 12069 12197
intro 12198
dne 12199
intro 12200
intro 12201
gen 12202
gen 12203
intro 12204
gen 12205
mp 11978 12018 12206
mp 1021 11914 12207
intro 12208
imp 944 326
all 12210
imp 991 12211
all 12212
imp 917 326
all 12214
ind 991
spec 317 0 2693
subst 326 51 1 12010 12217
intro 12218
gen 12219
mp 12215 12216 12220
= 5 385
imp 12222 89
imp 1146 12223
imp 12224 89
imp 12225 89
all 12226
imp 12227 89
imp 11972 12228
spec 988 5 2693
spec 12229 1 12230
mp 944 12231 2693
subst 3710 5 979 2693 3741
= 313 380
imp 12234 89
all 12235
imp 12236 89
= 313 636
imp 12238 89
all 12239
imp 12240 89
= 313 643
imp 12242 89
all 12243
imp 12244 89
imp 326 12245
imp 12241 12246
spec 333 168 2693
spec 12247 1 12248
spec 317 17 2693
mp 12237 12249 12250
imp 1146 326
spec 12252 1 2693
mp 978 12253 2693
mp 326 12251 12254
subst 326 979 5 12233 12255
intro 12256
mp 980 2693 2693
intro 12258
intro 12259
mp 982 2693 12260
intro 12261
dne 12262
mp 980 12257 12263
intro 12264
mp 978 2693 2693
intro 12266
intro 12267
mp 982 2693 12268
intro 12269
dne 12270
mp 978 12265 12271
intro 12272
mp 983 12273 2693
mp 322 2693 12274
intro 12275
gen 12276
mp 985 12232 12277
intro 12278
dne 12279
intro 12280
gen 12281
intro 12282
gen 12283
mp 12213 12221 12284
mp 992 12209 12285
intro 12286
imp 12024 89
= 112 646
imp 12289 89
imp 5003 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
s 7480
= 7 12296
imp 12297 89
all 12298
imp 12299 89
* 1 12296
+ 12301 5
= 112 12302
imp 12303 89
all 12304
imp 12305 89
imp 12306 89
imp 12300 12307
imp 12308 89
imp 12309 89
all 12310
= 446 270
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
imp 268 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
all 12321
spec 417 5 2693
spec 12322 1 12323
spec 415 112 12324
= 127 6312
imp 12326 89
imp 4922 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
spec 12330 1 2693
= 127 251
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
imp 249 12338
imp 12339 89
= 590 270
imp 12341 89
all 12342
imp 12343 89
imp 12344 89
imp 268 12345
imp 12346 89
= 590 289
imp 12348 89
all 12349
imp 12350 89
imp 12351 89
imp 287 12352
imp 12353 89
imp 12347 12354
imp 1116 12355
all 12356
all 12357
= 169 1121
imp 12359 89
all 12360
imp 12361 89
+ 1126 17
= 127 12363
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12362 12368
imp 12369 89
imp 12370 89
imp 12358 12371
imp 12372 89
imp 12373 89
imp 12340 12374
imp 12375 89
imp 12376 89
all 12377
imp 12378 89
spec 5001 17 2693
s 2918
= 243 12381
imp 12382 89
all 12383
imp 12384 89
* 1 12381
+ 12386 51
= 112 12387
imp 12388 89
all 12389
imp 12390 89
imp 12391 89
imp 12385 12392
imp 12393 89
* 281 127
s 12395
= 280 12396
imp 12397 89
all 12398
imp 12399 89
* 1 12396
+ 12401 278
= 446 12402
imp 12403 89
all 12404
imp 12405 89
imp 12406 89
imp 12400 12407
imp 12408 89
imp 822 12409
imp 948 12410
all 12411
all 12412
imp 12413 12310
imp 12414 89
imp 12415 89
imp 12394 12416
imp 12417 89
spec 12377 5 2693
mp 12394 2693 2693
= 7 462
imp 12421 89
all 12422
imp 12423 89
* 1 462
+ 12425 5
= 590 12426
imp 12427 89
all 12428
imp 12429 89
imp 12430 89
imp 12424 12431
imp 12432 89
+ 11759 1
s 380
* 12435 446
s 12436
= 12434 12437
imp 12438 89
all 12439
imp 12440 89
* 1 12437
+ 12442 1510
= 590 12443
imp 12444 89
all 12445
imp 12446 89
imp 12447 89
imp 12441 12448
imp 12449 89
imp 12433 12450
imp 3282 12451
* 281 590
s 12453
= 280 12454
imp 12455 89
all 12456
imp 12457 89
* 1 12454
+ 12459 278
= 597 12460
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
imp 12458 12465
imp 12466 89
imp 606 12467
imp 12103 12468
all 12469
spec 12470 5 2693
spec 12452 1 12471
= 2380 1022
imp 12473 89
all 12474
imp 12475 89
= 2562 5
imp 12477 89
all 12478
imp 12479 89
imp 12480 4559
imp 3466 12481
spec 4568 590 4569
spec 12482 848 12483
mp 948 12484 2693
spec 102 590 2693
mp 12476 12485 12486
mp 11918 12472 12487
mp 822 12488 2693
intro 12489
intro 12490
gen 12491
gen 12492
mp 12413 2693 12493
mp 12309 12494 2693
intro 12495
mp 12415 12420 12496
intro 12497
mp 12418 12419 12498
intro 12499
mp 12379 12380 12500
intro 12501
mp 5003 2693 12502
+ 953 1
* 1685 17
s 12505
= 12504 12506
imp 12507 89
all 12508
imp 12509 89
* 1 12506
+ 12511 952
= 112 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
imp 12510 12517
imp 12518 89
= 637 12506
imp 12520 89
all 12521
imp 12522 89
+ 12511 127
= 112 12524
imp 12525 89
all 12526
imp 12527 89
imp 12528 89
imp 12523 12529
imp 12530 89
* 3088 112
s 12532
= 1046 12533
imp 12534 89
all 12535
imp 12536 89
* 1 12533
+ 12538 446
= 127 12539
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 12537 12544
imp 12545 89
= 7 12533
imp 12547 89
all 12548
imp 12549 89
+ 12538 5
= 127 12551
imp 12552 89
all 12553
imp 12554 89
imp 12555 89
imp 12550 12556
imp 12557 89
imp 12558 5042
imp 12546 12559
* 3177 127
s 12561
= 169 12562
imp 12563 89
all 12564
imp 12565 89
* 1 12562
+ 12567 17
= 446 12568
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 12566 12573
imp 12574 89
= 7 12562
imp 12576 89
all 12577
imp 12578 89
+ 12567 5
= 446 12580
imp 12581 89
all 12582
imp 12583 89
imp 12584 89
imp 12579 12585
imp 12586 89
imp 12587 104
imp 12575 12588
all 12589
= 169 462
imp 12591 89
all 12592
imp 12593 89
+ 12425 17
= 590 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12594 12600
imp 12601 89
imp 12433 104
imp 12602 12603
all 12604
all 12605
= 597 540
imp 12607 89
all 12608
imp 12609 89
imp 12610 89
imp 538 12611
imp 12612 89
= 597 692
imp 12614 89
all 12615
imp 12616 89
imp 12617 89
imp 691 12618
imp 12619 89
imp 12620 104
imp 12613 12621
all 12622
all 12623
all 12624
spec 705 17 2693
spec 12625 5 12626
spec 12606 636 12627
spec 12590 112 12628
spec 12560 646 12629
mp 12531 12630 2693
= 1046 638
imp 12632 89
all 12633
imp 12634 89
= 2119 848
imp 12636 89
all 12637
imp 12638 89
s 7483
= 7 12640
imp 12641 89
all 12642
imp 12643 89
* 1 12640
+ 12645 5
= 127 12646
imp 12647 89
all 12648
imp 12649 89
imp 12650 89
imp 12644 12651
imp 12652 89
+ 1121 1
= 12654 12533
imp 12655 89
all 12656
imp 12657 89
+ 12538 1120
= 127 12659
imp 12660 89
all 12661
imp 12662 89
imp 12663 89
imp 12658 12664
imp 12665 89
imp 12653 12666
imp 12639 12667
imp 11918 12410
all 12669
spec 12670 127 2693
spec 12668 1 12671
spec 92 636 2693
mp 12635 12672 12673
mp 12309 12674 2693
mp 12519 12631 12675
mp 12289 12503 12676
intro 12677
mp 12292 12333 12678
intro 12679
mp 12332 2693 12680
intro 12681
gen 12682
mp 12311 12325 12683
intro 12684
dne 12685
intro 12686
mp 932 2693 2693
intro 12688
intro 12689
mp 934 2693 12690
intro 12691
dne 12692
mp 932 12687 12693
intro 12694
mp 855 2693 2693
intro 12696
intro 12697
mp 934 2693 12698
intro 12699
dne 12700
mp 855 12695 12701
intro 12702
mp 935 2693 2693
intro 12704
intro 12705
mp 937 2693 12706
intro 12707
dne 12708
mp 935 12703 12709
intro 12710
mp 258 2693 2693
intro 12712
intro 12713
mp 937 2693 12714
intro 12715
dne 12716
mp 258 12711 12717
intro 12718
mp 938 12719 2693
mp 12295 2693 12720
intro 12721
gen 12722
mp 940 2693 12723
intro 12724
dne 12725
mp 12288 2693 12726
intro 12727
gen 12728
mp 943 2693 12729
intro 12730
dne 12731
intro 12732
gen 12733
gen 12734
mp 989 12287 12735
intro 12736
= 5 51
= 17 51
= 637 12381
imp 12740 89
all 12741
imp 12742 89
+ 12386 127
= 112 12744
imp 12745 89
all 12746
imp 12747 89
imp 12748 89
imp 12743 12749
imp 12750 89
= 7 12381
imp 12752 89
all 12753
imp 12754 89
+ 12386 5
= 112 12756
imp 12757 89
all 12758
imp 12759 89
imp 12760 89
imp 12755 12761
imp 12762 89
imp 12763 3781
imp 12751 12764
s 2921
= 169 12766
imp 12767 89
all 12768
imp 12769 89
* 1 12766
+ 12771 17
= 127 12772
imp 12773 89
all 12774
imp 12775 89
imp 12776 89
imp 12770 12777
imp 12778 89
= 7 12766
imp 12780 89
all 12781
imp 12782 89
+ 12771 5
= 127 12784
imp 12785 89
all 12786
imp 12787 89
imp 12788 89
imp 12783 12789
imp 12790 89
imp 12791 104
imp 12779 12792
all 12793
= 590 540
imp 12795 89
all 12796
imp 12797 89
imp 12798 89
imp 538 12799
imp 12800 89
= 590 692
imp 12802 89
all 12803
imp 12804 89
imp 12805 89
imp 691 12806
imp 12807 89
imp 12808 104
imp 12801 12809
all 12810
all 12811
all 12812
spec 705 5 2693
spec 12813 1 12814
spec 703 0 12815
spec 12794 17 12816
spec 12765 51 12817
mp 905 12818 2693
mp 258 12819 2693
intro 12820
mp 905 2693 2693
intro 12822
intro 12823
mp 907 2693 12824
intro 12825
dne 12826
mp 905 12821 12827
intro 12828
mp 300 2693 2693
intro 12830
intro 12831
mp 907 2693 12832
intro 12833
dne 12834
mp 300 12829 12835
intro 12836
mp 908 2693 2693
intro 12838
intro 12839
mp 910 2693 12840
intro 12841
dne 12842
mp 908 12837 12843
intro 12844
mp 910 2693 12714
intro 12846
dne 12847
mp 258 12845 12848
intro 12849
mp 911 12850 2693
mp 12739 2693 12851
intro 12852
gen 12853
mp 913 2693 12854
intro 12855
dne 12856
mp 12738 2693 12857
intro 12858
gen 12859
mp 916 2693 12860
intro 12861
dne 12862
intro 12863
gen 12864
mp 920 12737 12865
intro 12866
imp 944 89
all 12868
imp 12869 89
imp 892 12870
all 12871
imp 917 89
all 12873
imp 12874 89
ind 892
spec 12873 51 2693
mp 312 12877 2693
intro 12878
mp 12875 12876 12879
imp 11972 89
all 12881
imp 12882 89
spec 12881 58 2693
s 3028
+ 12885 1
= 12886 11923
imp 12887 89
all 12888
imp 12889 89
+ 11928 3028
= 17 12891
imp 12892 89
all 12893
imp 12894 89
imp 12895 89
imp 12890 12896
imp 12897 89
imp 12898 89
imp 11921 12899
imp 12900 89
imp 12901 89
imp 258 12902
imp 12903 89
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
all 12908
imp 12909 89
imp 978 12910
spec 888 5 2693
spec 12911 1 12912
mp 847 12913 2693
mp 886 12884 12914
intro 12915
mp 12883 2693 12916
intro 12917
gen 12918
mp 891 2693 12919
intro 12920
dne 12921
intro 12922
gen 12923
mp 12872 12880 12924
mp 893 12867 12925
intro 12926
* 638 127
s 12928
+ 12929 1
= 12930 11923
imp 12931 89
all 12932
imp 12933 89
+ 11928 12928
= 17 12935
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
imp 12934 12940
imp 12941 89
imp 12942 89
imp 11921 12943
imp 12944 89
imp 12945 89
imp 258 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
imp 12951 89
all 12952
imp 12953 89
* 848 446
s 12955
+ 12956 1
= 12957 12033
imp 12958 89
all 12959
imp 12960 89
+ 12038 12955
= 17 12962
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 12961 12967
imp 12968 89
imp 12969 89
imp 12031 12970
imp 12971 89
imp 12972 89
imp 258 12973
imp 12974 89
imp 12975 89
all 12976
imp 12977 89
imp 12978 89
all 12979
imp 12980 89
= 7 459
imp 12982 89
all 12983
imp 12984 89
* 1 459
+ 12986 5
= 590 12987
imp 12988 89
all 12989
imp 12990 89
imp 12991 89
imp 12985 12992
imp 12993 89
imp 12994 277
imp 12028 12995
all 12996
all 12997
imp 12998 89
imp 12969 12999
imp 13000 89
imp 13001 89
all 13002
imp 13003 89
imp 13004 89
all 13005
imp 606 277
imp 12103 13007
all 13008
all 13009
imp 13010 89
imp 12121 13011
imp 13012 89
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
all 13017
imp 13018 89
* 380 17
= 798 767
imp 13021 89
all 13022
imp 13023 89
imp 13024 89
imp 764 13025
imp 13026 89
imp 13027 277
imp 758 13028
all 13029
all 13030
imp 13031 89
imp 754 13032
imp 13033 89
imp 13034 89
all 13035
imp 13036 89
imp 13037 89
all 13038
imp 13039 89
all 13040
all 13041
spec 790 5 2693
spec 13042 1 13043
spec 788 380 13044
spec 13019 13020 13045
* 1022 590
s 13047
+ 13048 1
= 13049 12108
imp 13050 89
all 13051
imp 13052 89
+ 12113 13047
= 17 13054
imp 13055 89
all 13056
imp 13057 89
imp 13058 89
imp 13053 13059
imp 13060 89
imp 13061 89
imp 12106 13062
imp 13063 89
imp 13064 89
imp 258 13065
imp 13066 89
imp 13067 89
all 13068
imp 13069 89
imp 13070 89
all 13071
imp 13072 89
* 1222 597
s 13074
+ 13075 1
= 13076 6328
imp 13077 89
all 13078
imp 13079 89
+ 6333 13074
= 17 13081
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
imp 13080 13086
imp 13087 89
imp 13088 89
imp 6323 13089
imp 13090 89
imp 13091 89
imp 258 13092
imp 13093 89
imp 13094 89
all 13095
imp 13096 89
imp 13097 89
all 13098
imp 13099 89
= 112 251
imp 13101 89
all 13102
imp 13103 89
imp 13104 89
imp 249 13105
imp 13106 89
= 446 289
imp 13108 89
all 13109
imp 13110 89
imp 13111 89
imp 287 13112
imp 13113 89
imp 12318 13114
imp 12103 13115
all 13116
all 13117
= 112 13054
imp 13119 89
all 13120
imp 13121 89
imp 13122 89
imp 13053 13123
imp 13124 89
imp 13125 89
imp 13118 13126
imp 13127 89
imp 13128 89
imp 13107 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
spec 13098 5 2693
spec 13132 1 2693
= 243 12766
imp 13137 89
all 13138
imp 13139 89
+ 12771 51
= 127 13141
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
= 313 848
imp 13149 89
all 13150
imp 13151 89
= 313 1022
imp 13153 89
all 13154
imp 13155 89
* 51 127
s 13157
= 7 13158
imp 13159 89
all 13160
imp 13161 89
* 1 13158
+ 13163 5
= 446 13164
imp 13165 89
all 13166
imp 13167 89
imp 13168 89
imp 13162 13169
imp 13170 89
imp 13171 12763
imp 13156 13172
spec 12997 0 2693
spec 13173 51 13174
spec 317 446 2693
mp 13152 13175 13176
mp 13148 13177 2693
mp 258 2693 13178
= 5 597
imp 13180 89
* 281 446
s 13182
= 280 13183
imp 13184 89
all 13185
imp 13186 89
* 1 13183
+ 13188 278
= 590 13189
imp 13190 89
all 13191
imp 13192 89
imp 13193 89
imp 13187 13194
imp 13195 89
+ 281 1
= 13197 1222
imp 13198 89
all 13199
imp 13200 89
+ 12435 1
= 13202 1187
imp 13203 89
all 13204
imp 13205 89
* 12435 590
s 13207
= 7 13208
imp 13209 89
all 13210
imp 13211 89
* 1 13208
+ 13213 5
= 597 13214
imp 13215 89
all 13216
imp 13217 89
imp 13218 89
imp 13212 13219
imp 13220 89
* 12435 127
s 13222
= 7 13223
imp 13224 89
all 13225
imp 13226 89
* 1 13223
+ 13228 5
= 446 13229
imp 13230 89
all 13231
imp 13232 89
imp 13233 89
imp 13227 13234
imp 13235 89
imp 13221 13236
imp 13206 13237
imp 774 12994
imp 6320 13239
all 13240
spec 13241 6 2693
spec 13238 58 13242
= 13202 6
imp 13244 89
all 13245
imp 13246 89
imp 4559 13247
spec 175 6 2693
spec 13248 597 13249
mp 1116 13250 2693
mp 13201 13243 13251
= 740 798
imp 13253 89
all 13254
imp 13255 89
* 380 590
s 13257
= 7 13258
imp 13259 89
all 13260
imp 13261 89
* 1 13258
+ 13263 5
= 597 13264
imp 13265 89
all 13266
imp 13267 89
imp 13268 89
imp 13262 13269
imp 13270 89
= 12434 13208
imp 13272 89
all 13273
imp 13274 89
+ 13213 1510
= 597 13276
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 13275 13281
imp 13282 89
imp 13271 13283
imp 13256 13284
* 281 597
s 13286
= 280 13287
imp 13288 89
all 13289
imp 13290 89
* 1 13287
+ 13292 278
= 765 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13291 13298
imp 13299 89
imp 774 13300
imp 1218 13301
all 13302
spec 13303 5 2693
spec 13285 1 13304
mp 1116 13305 2693
all 13241
imp 1454 808
all 13308
all 13309
= 740 1187
imp 13311 89
all 13312
imp 13313 89
imp 699 13271
imp 13314 13315
imp 13310 13316
* 168 798
s 13318
= 7 13319
imp 13320 89
all 13321
imp 13322 89
* 1 13319
+ 13324 5
= 1036 13325
imp 13326 89
all 13327
imp 13328 89
imp 13329 89
imp 13323 13330
imp 13331 89
imp 13332 774
imp 1418 13333
all 13334
all 13335
imp 12994 774
imp 6320 13337
imp 13336 13338
all 13339
* 168 1036
s 13341
= 7 13342
imp 13343 89
all 13344
imp 13345 89
* 1 13342
+ 13347 5
= 1179 13348
imp 13349 89
all 13350
imp 13351 89
imp 13352 89
imp 13346 13353
imp 13354 89
imp 13355 807
imp 589 13356
all 13357
all 13358
imp 606 807
imp 815 13360
imp 13359 13361
all 13362
all 13363
* 168 1179
s 13365
= 7 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 5
= 1084 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
= 1036 599
imp 13380 89
all 13381
imp 13382 89
imp 13383 89
imp 596 13384
imp 13385 89
imp 13379 13386
imp 589 13387
all 13388
all 13389
= 765 718
imp 13391 89
all 13392
imp 13393 89
imp 13394 89
imp 716 13395
imp 13396 89
imp 13397 13332
imp 815 13398
imp 13390 13399
all 13400
all 13401
all 13402
* 168 1084
s 13404
= 7 13405
imp 13406 89
all 13407
imp 13408 89
* 1 13405
+ 13410 5
= 1047 13411
imp 13412 89
all 13413
imp 13414 89
imp 13415 89
imp 13409 13416
imp 13417 89
imp 13418 606
imp 589 13419
all 13420
all 13421
imp 822 13355
imp 815 13423
imp 13422 13424
all 13425
all 13426
all 13427
all 13428
= 1076 800
imp 13430 89
all 13431
imp 13432 89
imp 13433 89
imp 797 13434
imp 13435 89
imp 13436 606
imp 589 13437
all 13438
all 13439
= 1084 599
imp 13441 89
all 13442
imp 13443 89
imp 13444 89
imp 596 13445
imp 13446 89
imp 822 13447
imp 815 13448
imp 13440 13449
all 13450
all 13451
all 13452
all 13453
all 13454
spec 831 446 2693
spec 13455 127 13456
spec 13429 112 13457
spec 13403 17 13458
spec 13364 1022 13459
spec 13340 5 13460
spec 13317 1 13461
mp 13307 13462 2693
mp 12028 13463 2693
mp 277 13464 2693
mp 12994 13306 13465
mp 13196 13252 13466
intro 13467
= 25 765
imp 13469 89
all 13470
imp 13471 89
imp 4178 89
imp 13473 4559
imp 121 13474
spec 210 5 2693
spec 13475 597 13476
= 740 6
imp 13478 89
all 13479
imp 13480 89
imp 13481 121
spec 349 5 2693
spec 13482 597 13483
mp 12028 13484 2693
mp 13472 13477 13485
mp 13181 13486 2693
mp 1116 13468 13487
mp 296 2693 13488
intro 13489
* 6 17
s 13491
+ 13492 1
s 6
* 13494 127
s 13495
= 13493 13496
imp 13497 89
all 13498
imp 13499 89
* 1 13496
+ 13501 13491
= 446 13502
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 13500 13507
imp 13508 89
subst 3710 5 597 2693 3741
+ 1189 1
* 1458 127
s 13512
= 13511 13513
imp 13514 89
all 13515
imp 13516 89
* 1 13513
+ 13518 1188
= 446 13519
imp 13520 89
all 13521
imp 13522 89
imp 13523 89
imp 13517 13524
imp 13525 89
= 7 6325
imp 13527 89
all 13528
imp 13529 89
* 1 6325
+ 13531 5
= 127 13532
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 13530 13537
imp 13538 89
= 1023 6325
imp 13540 89
all 13541
imp 13542 89
+ 13531 597
= 127 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13543 13549
imp 13550 89
= 2395 6355
imp 13552 89
all 13553
imp 13554 89
* 1 6355
+ 13556 765
= 446 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13555 13562
imp 13563 89
= 7 6355
imp 13565 89
all 13566
imp 13567 89
+ 13556 5
= 446 13569
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
imp 13568 13574
imp 13575 89
imp 13576 11593
imp 13564 13577
= 169 6382
imp 13579 89
all 13580
imp 13581 89
* 1 6382
+ 13583 17
= 590 13584
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 13582 13589
imp 13590 89
= 7 6382
imp 13592 89
all 13593
imp 13594 89
+ 13583 5
= 590 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13595 13601
imp 13602 89
imp 13603 104
imp 13591 13604
all 13605
= 169 13258
imp 13607 89
all 13608
imp 13609 89
+ 13263 17
= 597 13611
imp 13612 89
all 13613
imp 13614 89
imp 13615 89
imp 13610 13616
imp 13617 89
imp 13271 104
imp 13618 13619
all 13620
all 13621
= 765 540
imp 13623 89
all 13624
imp 13625 89
imp 13626 89
imp 538 13627
imp 13628 89
= 765 692
imp 13630 89
all 13631
imp 13632 89
imp 13633 89
imp 691 13634
imp 13635 89
imp 13636 104
imp 13629 13637
all 13638
all 13639
all 13640
spec 705 112 2693
spec 13641 17 13642
spec 13622 597 13643
spec 13606 590 13644
spec 13578 1 13645
* 1222 446
s 13647
= 1023 13648
imp 13649 89
all 13650
imp 13651 89
* 1 13648
+ 13653 597
= 590 13654
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 13652 13659
imp 13660 89
= 2395 1222
imp 13662 89
all 13663
imp 13664 89
= 2578 1187
imp 13666 89
all 13667
imp 13668 89
* 1187 590
s 13670
= 7 13671
imp 13672 89
all 13673
imp 13674 89
* 1 13671
+ 13676 5
= 597 13677
imp 13678 89
all 13679
imp 13680 89
imp 13681 89
imp 13675 13682
imp 13683 89
imp 13684 13576
imp 13669 13685
spec 13241 597 2693
spec 13686 590 13687
spec 92 1022 2693
mp 13665 13688 13689
mp 13661 13690 2693
mp 13551 13646 13691
= 169 503
imp 13693 89
all 13694
imp 13695 89
* 1 503
+ 13697 17
= 446 13698
imp 13699 89
all 13700
imp 13701 89
imp 13702 89
imp 13696 13703
imp 13704 89
subst 13705 5 597 2693 2693
mp 13539 13692 13706
subst 13526 590 1 13707 2693
subst 13509 597 5 13510 13708
mp 296 2693 13709
intro 13710
mp 13181 13490 13711
intro 13712
dne 13713
intro 13714
intro 13715
gen 13716
gen 13717
mp 12031 2693 13718
mp 12969 13719 2693
intro 13720
mp 12972 13179 13721
intro 13722
mp 12975 13136 13723
intro 13724
mp 13134 13135 13725
intro 13726
intro 13727
mp 12998 2693 2693
intro 13729
intro 13730
mp 13000 2693 13731
intro 13732
dne 13733
mp 12998 13728 13734
intro 13735
mp 12969 2693 2693
intro 13737
intro 13738
mp 13000 2693 13739
intro 13740
dne 13741
mp 12969 13736 13742
intro 13743
mp 13001 13744 2693
mp 13100 2693 13745
intro 13746
gen 13747
mp 13003 2693 13748
intro 13749
dne 13750
mp 13073 2693 13751
intro 13752
gen 13753
mp 13006 13046 13754
intro 13755
dne 13756
intro 13757
mp 754 2693 2693
intro 13759
intro 13760
mp 837 2693 13761
intro 13762
dne 13763
mp 754 13758 13764
intro 13765
mp 835 2693 2693
intro 13767
intro 13768
mp 837 2693 13769
intro 13770
dne 13771
mp 835 13766 13772
intro 13773
mp 838 2693 2693
intro 13775
intro 13776
mp 840 2693 13777
intro 13778
dne 13779
mp 838 13774 13780
intro 13781
mp 840 2693 12714
intro 13783
dne 13784
mp 258 13782 13785
intro 13786
mp 841 13787 2693
mp 12981 2693 13788
intro 13789
gen 13790
mp 843 2693 13791
intro 13792
dne 13793
mp 12954 2693 13794
intro 13795
gen 13796
mp 846 2693 13797
intro 13798
dne 13799
intro 13800
gen 13801
gen 13802
mp 889 12927 13803
intro 13804
* 380 597
s 13806
= 7 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 5
= 765 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
imp 13820 89
all 13821
imp 807 89
all 13823
imp 13824 89
= 1036 270
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 268 13830
imp 13831 89
imp 13832 89
all 13833
imp 13834 89
all 13835
spec 417 590 2693
spec 13836 446 13837
spec 13825 5 13838
= 169 13807
imp 13840 89
all 13841
imp 13842 89
+ 13812 17
= 765 13844
imp 13845 89
all 13846
imp 13847 89
imp 13848 89
imp 13843 13849
imp 13850 89
* 636 765
s 13852
= 7 13853
imp 13854 89
all 13855
imp 13856 89
* 1 13853
+ 13858 5
= 798 13859
imp 13860 89
all 13861
imp 13862 89
imp 13863 89
imp 13857 13864
imp 13865 89
* 636 590
s 13867
= 169 13868
imp 13869 89
all 13870
imp 13871 89
* 1 13868
+ 13873 17
= 597 13874
imp 13875 89
all 13876
imp 13877 89
imp 13878 89
imp 13872 13879
imp 13880 89
= 7 13868
imp 13882 89
all 13883
imp 13884 89
+ 13873 5
= 597 13886
imp 13887 89
all 13888
imp 13889 89
imp 13890 89
imp 13885 13891
imp 13892 89
imp 13893 104
imp 13881 13894
* 638 597
s 13896
= 169 13897
imp 13898 89
all 13899
imp 13900 89
* 1 13897
+ 13902 17
= 765 13903
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 13901 13908
imp 13909 89
= 7 13897
imp 13911 89
all 13912
imp 13913 89
+ 13902 5
= 765 13915
imp 13916 89
all 13917
imp 13918 89
imp 13919 89
imp 13914 13920
imp 13921 89
imp 13922 104
imp 13910 13923
all 13924
* 380 765
s 13926
= 169 13927
imp 13928 89
all 13929
imp 13930 89
* 1 13927
+ 13932 17
= 798 13933
imp 13934 89
all 13935
imp 13936 89
imp 13937 89
imp 13931 13938
imp 13939 89
= 7 13927
imp 13941 89
all 13942
imp 13943 89
+ 13932 5
= 798 13945
imp 13946 89
all 13947
imp 13948 89
imp 13949 89
imp 13944 13950
imp 13951 89
imp 13952 104
imp 13940 13953
all 13954
all 13955
= 1036 540
imp 13957 89
all 13958
imp 13959 89
imp 13960 89
imp 538 13961
imp 13962 89
= 1036 692
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 691 13968
imp 13969 89
imp 13970 104
imp 13963 13971
all 13972
all 13973
all 13974
spec 705 446 2693
spec 13975 127 13976
spec 13956 17 13977
spec 13925 1 13978
spec 13895 5 13979
imp 13866 13893
imp 1634 13981
imp 758 13333
all 13983
spec 13984 17 2693
spec 13982 1 13985
mp 1959 13986 2693
mp 13820 13987 2693
mp 12433 13980 13988
mp 12602 13989 2693
subst 13866 1 5 13990 2693
mp 13851 2693 13991
intro 13992
gen 13993
mp 13822 13839 13994
intro 13995
dne 13996
intro 13997
intro 13998
intro 13999
gen 14000
gen 14001
gen 14002
gen 14003
gen 14004
gen 14005
gen 14006
mp 832 13805 14007
intro 14008
imp 445 365
imp 326 14010
all 14011
+ 446 17
+ 14013 1
= 14014 5
imp 14015 89
all 14016
imp 14017 89
imp 14018 89
imp 14012 14019
imp 14020 89
imp 14021 89
imp 326 14022
imp 14023 89
imp 14024 89
all 14025
+ 1312 1
= 14027 5
imp 14028 89
all 14029
imp 14030 89
imp 14031 89
imp 368 14032
imp 14033 89
imp 14034 89
imp 326 14035
imp 14036 89
imp 14037 89
all 14038
imp 14039 89
spec 378 113 2693
spec 14040 5 14041
imp 807 277
imp 948 14043
all 14044
all 14045
imp 14046 89
imp 1004 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
imp 14052 89
all 14053
imp 14054 89
imp 774 725
imp 758 14056
all 14057
all 14058
imp 14059 89
all 14060
imp 3799 365
imp 326 14062
all 14063
= 1030 5
imp 14065 89
all 14066
imp 14067 89
imp 807 725
imp 948 14069
all 14070
all 14071
imp 14072 89
all 14073
imp 14074 89
imp 14068 14075
imp 14064 14076
imp 326 14077
imp 13332 725
imp 589 14079
all 14080
all 14081
imp 14082 89
all 14083
imp 14084 89
imp 9958 14085
imp 368 14086
imp 326 14087
all 14088
= 1179 599
imp 14090 89
all 14091
imp 14092 89
imp 14093 89
imp 596 14094
imp 14095 89
imp 14096 725
imp 589 14097
all 14098
all 14099
imp 14100 89
all 14101
imp 14102 89
imp 12480 14103
imp 368 14104
imp 326 14105
all 14106
all 14107
spec 738 127 2693
spec 14108 112 14109
spec 14089 17 14110
spec 14078 1 14111
mp 326 14112 2693
mp 14012 14113 2693
= 2071 14013
imp 14115 89
all 14116
imp 14117 89
= 1030 1312
imp 14119 89
all 14120
imp 14121 89
imp 14031 14068
imp 14122 14123
= 2380 17
imp 14125 89
all 14126
imp 14127 89
imp 108 9958
imp 14128 14129
all 14130
spec 125 127 2693
spec 14131 2853 14132
spec 14124 1 14133
= 2853 2853
spec 14116 5 2693
refl 2853
law 14137
mp 14135 14136 14138
intro 14139
mp 14118 14134 14140
mp 14018 14141 2693
mp 3722 14114 14142
imp 13332 277
imp 1116 14144
all 14145
all 14146
imp 14147 89
imp 4640 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
all 14154
imp 14155 89
= 637 12885
imp 14157 89
all 14158
imp 14159 89
* 1 12885
+ 14161 127
= 5 14162
imp 14163 89
all 14164
imp 14165 89
imp 14166 89
imp 14160 14167
imp 14168 89
= 127 12987
imp 14170 89
all 14171
imp 14172 89
imp 14173 89
imp 12985 14174
imp 14175 89
= 112 12987
imp 14177 89
all 14178
imp 14179 89
imp 14180 89
imp 12985 14181
imp 14182 89
imp 14176 14183
imp 948 14184
all 14185
all 14186
imp 14187 89
imp 14169 14188
imp 14189 89
imp 14190 89
all 14191
imp 3799 494
imp 326 14193
all 14194
imp 2708 575
imp 326 14196
all 14197
s 10139
= 169 14199
imp 14200 89
all 14201
imp 14202 89
* 1 14199
+ 14204 17
= 5 14205
imp 14206 89
all 14207
imp 14208 89
imp 14209 89
imp 14203 14210
imp 14211 89
= 446 599
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 596 14217
imp 14218 89
imp 14219 613
imp 1116 14220
all 14221
all 14222
imp 14223 89
imp 14212 14224
imp 14225 89
imp 14226 89
all 14227
imp 14228 89
imp 361 14229
imp 14198 14230
imp 571 14231
imp 361 450
imp 326 14233
all 14234
= 5 12595
imp 14236 89
all 14237
imp 14238 89
imp 14239 89
imp 12594 14240
imp 14241 89
= 590 767
imp 14243 89
all 14244
imp 14245 89
imp 14246 89
imp 764 14247
imp 14248 89
= 112 767
imp 14250 89
all 14251
imp 14252 89
imp 14253 89
imp 764 14254
imp 14255 89
imp 14249 14256
imp 589 14257
all 14258
all 14259
imp 14260 89
imp 14242 14261
imp 14262 89
imp 14263 89
all 14264
imp 14265 89
imp 445 14266
imp 14235 14267
imp 441 14268
all 14269
spec 629 1 2693
spec 628 5 14271
spec 14270 112 14272
spec 14232 17 14273
mp 322 14274 2693
mp 14195 14275 2693
= 14027 17
imp 14277 89
all 14278
imp 14279 89
= 113 1312
imp 14281 89
all 14282
imp 14283 89
= 128 3375
imp 14285 89
all 14286
imp 14287 89
+ 3375 1
= 14289 5
imp 14290 89
all 14291
imp 14292 89
imp 14293 710
imp 14288 14294
= 2071 17
imp 14296 89
all 14297
imp 14298 89
imp 108 3722
imp 14299 14300
all 14301
spec 125 17 2693
spec 14302 14013 14303
spec 14295 5 14304
+ 17 446
= 14306 14013
spec 14282 446 2693
spec 3605 446 3606
mp 14307 14308 14309
intro 14310
mp 14284 14305 14311
mp 14280 14312 2693
mp 117 14276 14313
= 2119 1810
imp 14315 89
all 14316
imp 14317 89
+ 1815 590
= 17 14319
imp 14320 89
all 14321
imp 14322 89
imp 14323 89
imp 14318 14324
imp 14325 89
imp 13355 277
imp 1805 14327
all 14328
all 14329
imp 14330 89
imp 14326 14331
imp 14332 89
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
all 14337
imp 14338 89
spec 14337 1 2693
imp 807 14183
imp 948 14341
all 14342
all 14343
imp 14344 89
imp 14169 14345
imp 14346 89
spec 14151 17 2693
mp 14169 2693 2693
= 446 13264
imp 14350 89
all 14351
imp 14352 89
imp 14353 89
imp 13262 14354
imp 14355 89
= 127 13264
imp 14357 89
all 14358
imp 14359 89
imp 14360 89
imp 13262 14361
imp 14362 89
imp 14356 14363
imp 3466 14364
= 446 767
imp 14366 89
all 14367
imp 14368 89
imp 14369 89
imp 764 14370
imp 14371 89
imp 14249 14372
imp 1805 14373
all 14374
spec 14375 5 2693
spec 14365 1 14376
mp 948 14377 2693
* 380 798
s 14379
= 7 14380
imp 14381 89
all 14382
imp 14383 89
* 1 14380
+ 14385 5
= 1036 14386
imp 14387 89
all 14388
imp 14389 89
imp 14390 89
imp 14384 14391
imp 14392 89
imp 14393 14356
imp 3466 14394
imp 13355 14249
imp 1805 14396
all 14397
spec 14398 5 2693
spec 14395 1 14399
mp 948 14400 2693
mp 807 14401 2693
mp 14176 14378 14402
intro 14403
intro 14404
gen 14405
gen 14406
mp 14344 14349 14407
intro 14408
mp 14347 14348 14409
intro 14410
mp 14153 14340 14411
intro 14412
intro 14413
mp 14187 2693 2693
intro 14415
intro 14416
mp 14189 2693 14417
intro 14418
dne 14419
mp 14187 14414 14420
intro 14421
intro 14349
intro 14423
mp 14189 2693 14424
intro 14425
dne 14426
mp 14169 14422 14427
intro 14428
mp 14190 14429 2693
mp 14339 2693 14430
intro 14431
gen 14432
mp 14192 14314 14433
intro 14434
dne 14435
mp 14156 2693 14436
intro 14437
gen 14438
mp 14061 14143 14439
intro 14440
dne 14441
intro 14442
mp 14018 2693 2693
intro 14444
intro 14445
mp 14020 2693 14446
intro 14447
dne 14448
mp 14018 14443 14449
intro 14450
mp 14012 2693 2693
intro 14452
intro 14453
mp 14020 2693 14454
intro 14455
dne 14456
mp 14012 14451 14457
intro 14458
mp 14021 2693 2693
intro 14460
intro 14461
mp 14023 2693 14462
intro 14463
dne 14464
mp 14021 14459 14465
intro 14466
mp 326 2693 2693
intro 14468
intro 14469
mp 14023 2693 14470
intro 14471
dne 14472
mp 326 14467 14473
intro 14474
mp 14024 14475 2693
mp 14055 2693 14476
intro 14477
gen 14478
mp 14026 14042 14479
intro 14480
dne 14481
gen 14482
gen 14483
gen 14484
gen 14485
mp 791 14009 14486
intro 14487
= 169 127
imp 14489 89
all 14490
imp 14491 89
imp 774 14183
imp 14492 14493
all 14494
all 14495
imp 14496 89
all 14497
imp 14498 89
imp 361 14499
all 14500
spec 14500 5 2693
spec 92 5 2693
mp 4590 14502 14503
intro 14504
= 169 636
imp 14506 89
all 14507
imp 14508 89
imp 14509 14493
all 14510
all 14511
imp 14512 89
all 14513
imp 14514 89
imp 501 14515
imp 14500 14516
all 14517
= 2 17
imp 14519 89
all 14520
imp 14521 89
imp 262 726
all 14523
all 14524
imp 14525 89
all 14526
imp 14527 89
imp 14522 14528
ind 14500
= 0 270
imp 14531 89
all 14532
imp 14533 89
imp 14534 89
imp 268 14535
imp 14536 89
imp 12994 14537
imp 262 14538
all 14539
all 14540
spec 14526 0 2693
= 740 0
imp 14543 89
all 14544
imp 14545 89
imp 97 4559
imp 14546 14547
spec 4568 0 4569
spec 14548 5 14549
mp 262 14550 2693
spec 97 5 2693
mp 14522 14551 14552
mp 4554 4555 14553
intro 14554
dne 14555
intro 14556
intro 14557
gen 14558
gen 14559
mp 14541 14542 14560
intro 14561
intro 14562
mp 14529 14530 14563
mp 361 2693 2693
= 169 638
imp 14566 89
all 14567
imp 14568 89
imp 807 613
imp 14569 14570
all 14571
all 14572
imp 14573 89
all 14574
imp 14575 89
imp 13271 89
all 14577
imp 774 89
all 14579
imp 14580 89
= 798 270
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 268 14586
imp 14587 89
imp 14588 89
all 14589
imp 14590 89
all 14591
spec 417 446 2693
spec 14592 127 14593
spec 14581 5 14594
imp 13332 14256
imp 852 14596
all 14597
all 14598
imp 14599 89
all 14600
imp 14601 89
* 636 446
s 14603
= 169 14604
imp 14605 89
all 14606
imp 14607 89
* 1 14604
+ 14609 17
= 5 14610
imp 14611 89
all 14612
imp 14613 89
imp 14614 89
imp 14608 14615
imp 14616 89
imp 14372 14256
imp 758 14618
all 14619
all 14620
imp 14621 89
imp 14617 14622
imp 14623 89
imp 14624 89
all 14625
= 313 446
imp 14627 89
all 14628
imp 14629 89
= 59 590
imp 14631 89
all 14632
imp 14633 89
imp 3799 14634
imp 326 14635
all 14636
* 638 590
s 14638
= 169 14639
imp 14640 89
all 14641
imp 14642 89
* 1 14639
+ 14644 17
= 5 14645
imp 14646 89
all 14647
imp 14648 89
imp 14649 89
imp 14643 14650
imp 14651 89
= 590 800
imp 14653 89
all 14654
imp 14655 89
imp 14656 89
imp 797 14657
imp 14658 89
= 112 800
imp 14660 89
all 14661
imp 14662 89
imp 14663 89
imp 797 14664
imp 14665 89
imp 14659 14666
imp 948 14667
all 14668
all 14669
imp 14670 89
imp 14652 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 3799 14676
imp 14637 14677
imp 14630 14678
= 313 590
imp 14680 89
all 14681
imp 14682 89
= 59 597
imp 14684 89
all 14685
imp 14686 89
imp 361 14687
imp 326 14688
all 14689
= 5 13844
imp 14691 89
all 14692
imp 14693 89
imp 14694 89
imp 13843 14695
imp 14696 89
= 597 13325
imp 14698 89
all 14699
imp 14700 89
imp 14701 89
imp 13323 14702
imp 14703 89
= 112 13325
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
imp 13323 14709
imp 14710 89
imp 14704 14711
imp 589 14712
all 14713
all 14714
imp 14715 89
imp 14697 14716
imp 14717 89
imp 14718 89
all 14719
imp 14720 89
imp 2708 14721
imp 14690 14722
imp 14683 14723
all 14724
= 765 599
imp 14726 89
all 14727
imp 14728 89
imp 14729 89
imp 596 14730
imp 14731 89
imp 14732 613
imp 589 14733
all 14734
all 14735
imp 14736 89
imp 585 14737
imp 14738 89
imp 14739 89
all 14740
imp 14741 89
imp 361 14742
imp 578 14743
imp 571 14744
all 14745
all 14746
spec 629 5 2693
spec 14747 112 14748
spec 14725 17 14749
spec 14679 1 14750
mp 441 14751 2693
= 8 597
imp 14753 89
all 14754
imp 14755 89
imp 14756 14634
imp 326 14757
spec 14758 1 2693
mp 326 14759 2693
= 128 590
imp 14761 89
all 14762
imp 14763 89
= 25 446
imp 14765 89
all 14766
imp 14767 89
imp 3722 108
imp 14768 14769
spec 125 1 2693
spec 124 112 14771
spec 14770 446 14772
mp 445 14773 2693
mp 14764 14774 2693
mp 2708 14760 14775
intro 14776
intro 14777
gen 14778
mp 453 14752 14779
= 2380 127
imp 14781 89
all 14782
imp 14783 89
imp 12480 108
imp 13472 14785
spec 124 590 14771
spec 14786 112 14787
* 636 597
s 14789
= 7 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 5
= 765 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
= 8 765
imp 14804 89
all 14805
imp 14806 89
imp 14803 14807
= 8 798
imp 14809 89
all 14810
imp 14811 89
imp 807 14812
all 14813
= 8 1036
imp 14815 89
all 14816
imp 14817 89
imp 13832 14818
all 14819
all 14820
spec 634 590 2693
spec 14821 446 14822
spec 14814 17 14823
spec 14808 1 14824
mp 13271 14825 2693
mp 14756 14788 14826
mp 14784 14827 2693
mp 445 14780 14828
imp 13355 14666
imp 11918 14830
all 14831
all 14832
imp 14833 89
all 14834
imp 14835 89
spec 14834 1 2693
= 5 446
imp 14838 89
= 740 597
imp 14840 89
all 14841
imp 14842 89
= 590 13945
imp 14844 89
all 14845
imp 14846 89
imp 14847 89
imp 13944 14848
imp 14849 89
= 127 13945
imp 14851 89
all 14852
imp 14853 89
imp 14854 89
imp 13944 14855
imp 14856 89
imp 14850 14857
imp 14843 14858
= 446 13325
imp 14860 89
all 14861
imp 14862 89
imp 14863 89
imp 13323 14864
imp 14865 89
imp 14704 14866
imp 1116 14867
all 14868
spec 14869 5 2693
spec 14859 1 14870
mp 758 14871 2693
* 380 1036
s 14873
= 7 14874
imp 14875 89
all 14876
imp 14877 89
* 1 14874
+ 14879 5
= 1179 14880
imp 14881 89
all 14882
imp 14883 89
imp 14884 89
imp 14878 14885
imp 14886 89
imp 14887 14850
imp 14843 14888
imp 13379 14704
imp 1116 14890
all 14891
spec 14892 5 2693
spec 14889 1 14893
mp 758 14894 2693
mp 13332 14895 2693
mp 14372 14872 14896
intro 14897
spec 13475 446 13476
spec 13482 446 13483
mp 852 14900 2693
mp 4345 14899 14901
mp 14839 14902 2693
mp 758 14898 14903
mp 14256 2693 14904
intro 14905
* 6 765
s 14907
= 169 14908
imp 14909 89
all 14910
imp 14911 89
* 1 14908
+ 14913 17
= 127 14914
imp 14915 89
all 14916
imp 14917 89
imp 14918 89
imp 14912 14919
imp 14920 89
subst 3710 5 446 2693 3741
* 848 798
s 14923
= 7 14924
imp 14925 89
all 14926
imp 14927 89
* 1 14924
+ 14929 5
= 1036 14930
imp 14931 89
all 14932
imp 14933 89
imp 14934 89
imp 14928 14935
imp 14936 89
* 1022 765
s 14938
= 7 14939
imp 14940 89
all 14941
imp 14942 89
* 1 14939
+ 14944 5
= 127 14945
imp 14946 89
all 14947
imp 14948 89
imp 14949 89
imp 14943 14950
imp 14951 89
= 637 14924
imp 14953 89
all 14954
imp 14955 89
+ 14929 127
= 1036 14957
imp 14958 89
all 14959
imp 14960 89
imp 14961 89
imp 14956 14962
imp 14963 89
* 1022 1036
s 14965
= 1046 14966
imp 14967 89
all 14968
imp 14969 89
* 1 14966
+ 14971 446
= 1179 14972
imp 14973 89
all 14974
imp 14975 89
imp 14976 89
imp 14970 14977
imp 14978 89
= 7 14966
imp 14980 89
all 14981
imp 14982 89
+ 14971 5
= 1179 14984
imp 14985 89
all 14986
imp 14987 89
imp 14988 89
imp 14983 14989
imp 14990 89
imp 14991 5042
imp 14979 14992
* 1222 1179
s 14994
= 169 14995
imp 14996 89
all 14997
imp 14998 89
* 1 14995
+ 15000 17
= 1084 15001
imp 15002 89
all 15003
imp 15004 89
imp 15005 89
imp 14999 15006
imp 15007 89
= 7 14995
imp 15009 89
all 15010
imp 15011 89
+ 15000 5
= 1084 15013
imp 15014 89
all 15015
imp 15016 89
imp 15017 89
imp 15012 15018
imp 15019 89
imp 15020 104
imp 15008 15021
all 15022
* 380 1084
s 15024
= 169 15025
imp 15026 89
all 15027
imp 15028 89
* 1 15025
+ 15030 17
= 1047 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15029 15036
imp 15037 89
= 7 15025
imp 15039 89
all 15040
imp 15041 89
+ 15030 5
= 1047 15043
imp 15044 89
all 15045
imp 15046 89
imp 15047 89
imp 15042 15048
imp 15049 89
imp 15050 104
imp 15038 15051
all 15052
all 15053
= 1076 540
imp 15055 89
all 15056
imp 15057 89
imp 15058 89
imp 538 15059
imp 15060 89
= 1076 692
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 691 15066
imp 15067 89
imp 15068 104
imp 15061 15069
all 15070
all 15071
all 15072
spec 705 798 2693
spec 15073 765 15074
spec 15054 446 15075
spec 15023 112 15076
spec 14993 1 15077
mp 14964 15078 2693
mp 14937 15079 2693
subst 14952 112 1 15080 2693
intro 15081
* 6 1036
s 15083
= 169 15084
imp 15085 89
all 15086
imp 15087 89
* 1 15084
+ 15089 17
= 1179 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 15088 15095
imp 15096 89
subst 11633 446 5 14922 11694
subst 15097 5 446 15098 2693
mp 14937 15082 15099
subst 14921 446 5 14922 15100
mp 14256 2693 15101
intro 15102
mp 14839 14906 15103
intro 15104
dne 15105
intro 15106
intro 15107
gen 15108
gen 15109
mp 14599 14837 15110
intro 15111
intro 15112
mp 14621 2693 2693
intro 15114
intro 15115
mp 14623 2693 15116
intro 15117
dne 15118
mp 14621 15113 15119
intro 15120
mp 14617 2693 2693
intro 15122
intro 15123
mp 14623 2693 15124
intro 15125
dne 15126
mp 14617 15121 15127
intro 15128
mp 14624 15129 2693
mp 14836 2693 15130
intro 15131
gen 15132
mp 14626 14829 15133
intro 15134
dne 15135
mp 14602 2693 15136
intro 15137
gen 15138
mp 14578 14595 15139
intro 15140
dne 15141
mp 14576 2693 15142
intro 15143
gen 15144
mp 14498 14565 15145
intro 15146
dne 15147
intro 15148
= 25 168
imp 15150 89
all 15151
imp 15152 89
imp 186 108
imp 15153 15154
spec 124 193 14771
spec 15155 17 15156
spec 102 1 2693
mp 102 15157 15158
mp 501 15159 2693
mp 361 15149 15160
intro 15161
intro 15162
gen 15163
mp 14518 14564 15164
mp 14501 14505 15165
intro 15166
intro 15167
intro 15168
gen 15169
gen 15170
gen 15171
gen 15172
mp 739 14488 15173
intro 15174
+ 548 5
= 15176 446
imp 15177 89
all 15178
imp 15179 89
imp 15180 89
imp 691 15181
imp 15182 89
+ 548 17
= 15184 446
imp 15185 89
all 15186
imp 15187 89
imp 15188 89
imp 538 15189
imp 15190 89
= 740 14604
imp 15192 89
all 15193
imp 15194 89
* 14604 1
+ 15196 112
= 15197 590
imp 15198 89
all 15199
imp 15200 89
imp 15201 89
imp 15195 15202
imp 15203 89
= 7 14604
imp 15205 89
all 15206
imp 15207 89
+ 15196 5
= 15209 590
imp 15210 89
all 15211
imp 15212 89
imp 15213 89
imp 15208 15214
imp 15215 89
imp 15216 4178
imp 15204 15217
* 14639 1
+ 15219 17
= 15220 597
imp 15221 89
all 15222
imp 15223 89
imp 15224 89
imp 14643 15225
imp 15226 89
= 7 14639
imp 15228 89
all 15229
imp 15230 89
+ 15219 5
= 15232 597
imp 15233 89
all 15234
imp 15235 89
imp 15236 89
imp 15231 15237
imp 15238 89
imp 15239 104
imp 15227 15240
all 15241
= 662 765
imp 15243 89
all 15244
imp 15245 89
imp 15246 89
imp 661 15247
imp 15248 89
= 386 765
imp 15250 89
all 15251
imp 15252 89
imp 15253 89
imp 384 15254
imp 15255 89
imp 15256 104
imp 15249 15257
all 15258
all 15259
spec 681 127 2693
spec 15260 263 15261
spec 15242 5 15262
spec 15218 1 15263
+ 14609 5
= 590 15265
imp 15266 89
all 15267
imp 15268 89
imp 15269 89
imp 15208 15270
imp 15271 89
imp 15272 15216
* 592 1
+ 15274 5
= 15275 597
imp 15276 89
all 15277
imp 15278 89
imp 15279 89
imp 596 15280
imp 15281 89
imp 606 15282
all 15283
= 765 270
imp 15285 89
all 15286
imp 15287 89
imp 15288 89
imp 268 15289
imp 15290 89
= 400 765
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 268 15296
imp 15297 89
imp 15291 15298
all 15299
all 15300
spec 686 127 2693
spec 15301 112 15302
spec 15284 17 15303
spec 15273 5 15304
mp 547 15305 2693
mp 15191 15264 15306
spec 15273 1 15304
mp 699 15308 2693
mp 15183 15307 15309
intro 15310
intro 15311
gen 15312
gen 15313
gen 15314
gen 15315
gen 15316
mp 706 15175 15317
intro 15318
mp 268 2693 2693
intro 15320
intro 15321
mp 276 2693 15322
intro 15323
dne 15324
mp 268 2693 15325
mp 274 2693 2693
intro 15327
intro 15328
mp 276 2693 15329
intro 15330
dne 15331
spec 15186 1 2693
* 506 5
+ 15334 17
= 15335 1
subst 2852 127 270 2693 2871
= 15335 42
= 548 539
spec 66 264 2693
spec 15339 1 15340
refl 400
law 15342
subst 15338 399 269 15341 15343
subst 15336 270 127 15337 15344
mp 401 15333 15345
intro 15346
mp 15188 2693 15347
intro 15348
gen 15349
mp 273 15332 15350
intro 15351
dne 15352
mp 404 15326 15353
intro 15354
intro 15355
gen 15356
gen 15357
gen 15358
gen 15359
mp 687 15319 15360
intro 15361
imp 648 89
all 15363
+ 643 17
= 644 15365
= 2739 2899
imp 15367 4926
spec 11793 17 11794
spec 15368 643 15369
+ 7480 127
= 15371 1
+ 6312 112
+ 7480 112
= 15373 15374
imp 361 4178
imp 121 15376
spec 214 5 2693
spec 15377 1 15378
= 740 638
imp 15380 89
all 15381
imp 15382 89
= 637 848
imp 15384 89
all 15385
imp 15386 89
+ 952 112
= 15388 590
+ 6312 127
= 15390 590
imp 15391 204
imp 15389 15392
imp 15387 15393
= 1046 1022
imp 15395 89
all 15396
imp 15397 89
+ 1120 127
= 15399 597
+ 7872 446
= 15401 597
imp 15402 204
imp 15400 15403
imp 15398 15404
all 15405
= 2119 1222
imp 15407 89
all 15408
imp 15409 89
+ 1809 446
= 15411 765
+ 7712 17
= 15413 765
imp 15414 204
imp 15412 15415
imp 15410 15416
all 15417
all 15418
+ 1223 112
= 15420 798
* 1222 1
+ 15422 17
= 15423 798
imp 15424 204
imp 15421 15425
imp 3961 15426
all 15427
all 15428
all 15429
= 644 1036
= 647 1036
imp 15432 204
imp 15431 15433
imp 642 15434
all 15435
all 15436
all 15437
all 15438
spec 656 446 2693
spec 15439 127 15440
spec 15430 17 15441
spec 15419 112 15442
spec 15406 1 15443
spec 15394 5 15444
mp 15383 15445 2693
mp 648 15446 2693
mp 645 15447 2693
mp 108 15379 15448
= 15371 590
= 15373 590
imp 15451 361
imp 15450 15452
imp 3098 15453
+ 1120 446
= 15455 597
+ 7872 127
= 15457 597
imp 15458 204
imp 15456 15459
imp 3187 15460
all 15461
+ 1809 590
= 15463 765
imp 15464 15415
imp 3876 15465
all 15466
all 15467
spec 15430 112 15441
spec 15468 17 15469
spec 15462 5 15470
spec 15454 1 15471
mp 642 15472 2693
mp 645 15473 2693
mp 648 15474 2693
mp 204 15449 15475
subst 3710 5 1 15476 3741
subst 4334 1 5 15477 4387
refl 15365
law 15479
subst 15375 5 1 15478 15480
= 1 15388
refl 647
law 15483
subst 15482 647 446 2693 15484
subst 11682 647 15365 15481 15485
subst 15372 446 15365 15486 2693
mp 15366 15370 15487
mp 3777 2693 15488
intro 15489
gen 15490
mp 15364 2693 15491
intro 15492
dne 15493
mp 37 2693 15494
intro 15495
gen 15496
mp 665 2693 15497
intro 15498
dne 15499
intro 15500
mp 673 2693 2693
intro 15502
intro 15503
mp 675 2693 15504
intro 15505
dne 15506
mp 673 15501 15507
intro 15508
mp 384 2693 2693
intro 15510
intro 15511
mp 675 2693 15512
intro 15513
dne 15514
mp 384 15509 15515
intro 15516
mp 676 15517 2693
intro 15518
mp 666 2693 2693
intro 15520
intro 15521
mp 668 2693 15522
intro 15523
dne 15524
mp 666 15519 15525
intro 15526
mp 661 2693 2693
intro 15528
intro 15529
mp 668 2693 15530
intro 15531
dne 15532
mp 661 15527 15533
intro 15534
mp 669 15535 2693
intro 15536
intro 15537
gen 15538
gen 15539
gen 15540
gen 15541
mp 682 15362 15542
intro 15543
s 15371
+ 15545 1
= 15546 15371
imp 15547 89
all 15548
imp 15549 89
spec 181 644 2693
+ 15388 1
= 15552 15371
imp 15553 89
all 15554
imp 15555 89
= 15546 15388
imp 15557 89
all 15558
imp 15559 89
+ 7483 446
s 15561
+ 15562 1
+ 7479 127
= 15563 15564
imp 15565 89
all 15566
imp 15567 89
+ 15564 1
= 15569 5
imp 15570 89
all 15571
imp 15572 89
= 15563 5
imp 15574 89
all 15575
imp 15576 89
imp 15573 15577
imp 15568 15578
* 1022 127
+ 15580 590
s 15581
+ 15582 1
= 15583 17
imp 15584 89
all 15585
imp 15586 89
= 15583 5
imp 15588 89
all 15589
imp 15590 89
imp 108 15591
imp 15587 15592
all 15593
s 644
spec 125 15595 2693
spec 15594 647 15596
spec 15579 644 15597
+ 7480 638
+ 15599 1
= 15600 15388
imp 15601 89
all 15602
imp 15603 89
= 15546 15599
imp 15605 89
all 15606
imp 15607 89
+ 7483 848
= 15563 15609
imp 15610 89
all 15611
imp 15612 89
+ 15609 1
= 15614 5
imp 15615 89
all 15616
imp 15617 89
imp 15618 15577
imp 15613 15619
+ 643 636
spec 15594 15621 15596
spec 15620 647 15622
+ 7480 636
+ 15624 1
= 15625 15599
imp 15626 89
all 15627
imp 15628 89
= 15546 15624
imp 15630 89
all 15631
imp 15632 89
+ 7483 638
= 15563 15634
imp 15635 89
all 15636
imp 15637 89
+ 15634 1
= 15639 5
imp 15640 89
all 15641
imp 15642 89
imp 15643 15577
imp 15638 15644
+ 643 380
spec 15594 15646 15596
spec 15645 15621 15647
= 15595 15646
= 15545 1
imp 15650 15577
spec 110 15595 2693
spec 15651 15646 15652
= 1 15624
addS 643 112
law 15655
refl 15646
law 15657
subst 15654 15646 15595 15656 15658
mp 15649 15653 15659
mp 15633 15648 15660
+ 7480 1
= 15662 7480
imp 15663 89
all 15664
imp 15665 89
+ 7483 1
= 15667 7483
imp 15668 89
all 15669
imp 15670 89
+ 7483 5
= 15639 15672
imp 15673 89
all 15674
imp 15675 89
imp 3794 15676
imp 15671 15677
+ 15580 1
= 15679 15580
imp 15680 89
all 15681
imp 15682 89
+ 15580 17
+ 15684 1
+ 15580 5
= 15685 15686
imp 15687 89
all 15688
imp 15689 89
imp 108 15690
imp 15683 15691
all 15692
+ 13647 1
= 15694 112
imp 15695 89
all 15696
imp 15697 89
+ 13647 17
+ 15699 1
= 15700 135
imp 15701 89
all 15702
imp 15703 89
imp 108 15704
imp 15698 15705
all 15706
all 15707
spec 144 643 2693
spec 15708 643 15709
spec 15693 380 15710
spec 15678 636 15711
spec 92 643 2693
mp 15666 15712 15713
mp 642 15714 2693
mp 15629 15661 15715
mp 15608 15623 15716
+ 952 1
= 15718 15388
imp 15719 89
all 15720
imp 15721 89
= 15600 952
imp 15723 89
all 15724
imp 15725 89
= 15614 7479
imp 15727 89
all 15728
imp 15729 89
+ 7479 1
= 15731 5
imp 15732 89
all 15733
imp 15734 89
imp 15735 15618
imp 15730 15736
+ 15580 1022
+ 15738 1
= 15739 17
imp 15740 89
all 15741
imp 15742 89
= 15739 5
imp 15744 89
all 15745
imp 15746 89
imp 108 15747
imp 15743 15748
all 15749
spec 125 15621 2693
spec 15750 646 15751
spec 15737 647 15752
* 638 168
+ 15754 1
= 15755 952
imp 15756 89
all 15757
imp 15758 89
= 15600 15754
imp 15760 89
all 15761
imp 15762 89
* 848 380
= 15614 15764
imp 15765 89
all 15766
imp 15767 89
+ 15764 1
= 15769 5
imp 15770 89
all 15771
imp 15772 89
imp 15773 15618
imp 15768 15774
* 636 6
spec 15750 15776 15751
spec 15775 646 15777
= 15621 15776
= 15599 1
imp 15780 15618
spec 110 15621 2693
spec 15781 15776 15782
= 1 15754
mulS 636 5
law 15785
refl 15776
law 15787
subst 15784 15776 15621 15786 15788
mp 15779 15783 15789
mp 15763 15778 15790
= 15769 1120
imp 15792 89
all 15793
imp 15794 89
imp 4559 15795
imp 12639 15796
= 1023 1022
imp 15798 89
all 15799
imp 15800 89
+ 6315 1
= 15802 1809
imp 15803 89
all 15804
imp 15805 89
imp 108 15806
imp 15801 15807
all 15808
* 1222 17
+ 15810 1
= 15811 148
imp 15812 89
all 15813
imp 15814 89
imp 108 15815
imp 3245 15816
all 15817
all 15818
spec 157 636 2693
spec 15819 636 15820
spec 15809 6 15821
spec 15797 1 15822
mp 12635 15823 12673
mp 186 15824 2693
mp 15759 15791 15825
mp 15726 15753 15826
= 647 647
spec 15720 17 2693
mp 15828 15829 15484
intro 15830
mp 15722 15827 15831
mp 15604 15717 15832
mp 15560 15598 15833
= 647 644
= 15388 1
imp 15836 15573
spec 110 647 2693
spec 15837 644 15838
= 1 15371
refl 644
law 15841
subst 15840 644 446 2693 15842
subst 15836 446 644 15843 2693
mp 15835 15839 15844
mp 15556 15834 15845
mp 15550 15551 15846
intro 15847
imp 204 89
spec 236 1 2693
spec 235 5 15850
mp 15849 15851 2693
mp 186 15848 15852
intro 15853
dne 15854
intro 15855
intro 15856
intro 15857
gen 15858
gen 15859
gen 15860
gen 15861
gen 15862
gen 15863
mp 657 15544 15864
intro 15865
+ 5 269
= 15867 127
spec 14766 269 2693
* 5 506
+ 17 15870
= 15871 1
= 25 42
spec 15 5 2693
spec 15873 269 15874
subst 15872 270 127 15337 15875
mp 15868 15869 15876
intro 15877
mp 14768 2693 15878
intro 15879
gen 15880
mp 273 15332 15881
intro 15882
dne 15883
intro 15884
gen 15885
gen 15886
gen 15887
gen 15888
mp 635 15866 15889
intro 15890
* 6 446
s 15892
* 15893 1
* 14604 17
s 15895
= 15894 15896
imp 15897 89
all 15898
imp 15899 89
imp 4304 15900
all 15901
imp 15902 89
all 15903
imp 204 450
imp 326 15905
all 15906
* 6 590
s 15908
* 15909 1
* 13258 17
s 15911
= 15910 15912
imp 15913 89
all 15914
imp 15915 89
imp 501 15916
all 15917
imp 15918 89
all 15919
imp 15920 89
imp 15907 15921
imp 441 15922
spec 520 17 2693
spec 15923 5 15924
mp 571 15925 2693
mp 578 15926 2693
+ 14609 112
= 5 15928
imp 15929 89
all 15930
imp 15931 89
imp 15932 89
imp 15195 15933
imp 15934 89
imp 774 14256
imp 758 15936
all 15937
all 15938
imp 15939 89
imp 15935 15940
imp 15941 89
imp 15942 89
all 15943
imp 15944 89
s 15334
* 505 446
+ 15947 17
* 15946 15948
+ 446 15949
= 15950 540
imp 15951 89
all 15952
imp 15953 89
imp 15954 89
imp 538 15955
imp 15956 89
* 14639 112
s 15958
* 14638 597
+ 15960 127
* 15959 15961
+ 597 15962
= 15963 599
imp 15964 89
all 15965
imp 15966 89
imp 15967 89
imp 596 15968
imp 15969 89
imp 606 15970
imp 589 15971
all 15972
all 15973
imp 15974 89
imp 15957 15975
imp 15976 89
s 399
* 263 127
+ 15979 5
* 15978 15980
+ 127 15981
spec 15943 15982 2693
= 25 505
imp 15984 89
all 15985
imp 15986 89
imp 121 13481
spec 175 5 2693
spec 15988 263 15989
= 128 505
imp 15991 89
all 15992
imp 15993 89
= 25 127
imp 15995 89
all 15996
imp 15997 89
= 113 446
imp 15999 89
all 16000
imp 16001 89
imp 3722 121
imp 16002 16003
= 128 17
imp 16005 89
all 16006
imp 16007 89
imp 108 710
imp 16008 16009
all 16010
spec 125 5 2693
spec 16011 112 16012
spec 16004 263 16013
mp 15998 16014 2693
+ 13157 1
= 16016 505
imp 16017 89
all 16018
imp 16019 89
= 128 13157
imp 16021 89
all 16022
imp 16023 89
* 51 446
= 2071 16025
imp 16026 89
all 16027
imp 16028 89
+ 16025 1
= 16030 5
imp 16031 89
all 16032
imp 16033 89
imp 16034 3722
imp 16029 16035
= 1030 17
imp 16037 89
all 16038
imp 16039 89
imp 108 14068
imp 16040 16041
all 16042
spec 125 112 2693
spec 16043 2921 16044
spec 16036 263 16045
= 112 2921
imp 5042 3722
spec 110 112 2693
spec 16048 2921 16049
= 1 13157
spec 56 112 2693
refl 2921
law 16053
subst 16051 2921 112 16052 16054
mp 16047 16050 16055
mp 16024 16046 16056
= 16030 643
imp 16058 89
all 16059
imp 16060 89
imp 3722 16061
imp 12241 16062
= 313 638
imp 16064 89
all 16065
imp 16066 89
+ 2918 1
= 16068 952
imp 16069 89
all 16070
imp 16071 89
imp 108 16072
imp 16067 16073
all 16074
= 16068 148
imp 16076 89
all 16077
imp 16078 89
imp 108 16079
imp 571 16080
all 16081
all 16082
spec 157 51 2693
spec 16083 168 16084
spec 16075 112 16085
spec 16063 112 16086
mp 12237 16087 12250
spec 92 112 2693
mp 4130 16088 16089
mp 16020 16057 16090
mp 15994 16015 16091
mp 15987 15990 16092
mp 538 2693 16093
* 1 15980
+ 16095 127
* 16096 264
+ 16097 5
= 15982 16098
spec 15952 16096 2693
s 548
* 16101 15948
+ 446 16102
* 1 15948
+ 16104 446
* 16105 506
+ 16106 17
= 16103 16107
s 15196
* 14603 590
+ 16110 5
* 16109 16111
+ 590 16112
* 1 16111
+ 16114 590
* 16115 14604
+ 16116 5
= 16113 16117
all 16118
s 15219
* 14638 17
+ 16121 5
* 16120 16122
+ 17 16123
* 1 16122
+ 16125 17
* 16126 14639
+ 16127 5
= 16124 16128
all 16129
all 16130
spec 533 263 2693
spec 16131 127 16132
spec 16119 5 16133
spec 16108 1 16134
mp 16099 16100 16135
intro 16136
mp 15954 16094 16137
intro 16138
mp 15957 2693 16139
= 15274 15962
imp 16141 89
all 16142
imp 16143 89
* 13807 1
= 16145 5
imp 16146 89
all 16147
imp 16148 89
= 11300 13844
imp 16150 89
all 16151
imp 16152 89
imp 16153 89
imp 13843 16154
imp 16155 89
imp 16149 16156
imp 13851 16157
+ 16110 112
* 15896 16159
= 169 13853
imp 16161 89
all 16162
imp 16163 89
+ 13858 17
= 798 16165
imp 16166 89
all 16167
imp 16168 89
imp 16169 89
imp 16164 16170
imp 16171 89
* 13853 1
= 16173 5
imp 16174 89
all 16175
imp 16176 89
+ 798 5
= 16178 16165
imp 16179 89
all 16180
imp 16181 89
imp 16182 89
imp 16164 16183
imp 16184 89
imp 16177 16185
imp 16172 16186
all 16187
= 169 14380
imp 16189 89
all 16190
imp 16191 89
+ 14385 17
= 1036 16193
imp 16194 89
all 16195
imp 16196 89
imp 16197 89
imp 16192 16198
imp 16199 89
* 14380 1
= 16201 5
imp 16202 89
all 16203
imp 16204 89
+ 1036 5
= 16206 16193
imp 16207 89
all 16208
imp 16209 89
imp 16210 89
imp 16192 16211
imp 16212 89
imp 16205 16213
imp 16200 16214
all 16215
all 16216
= 1179 540
imp 16218 89
all 16219
imp 16220 89
imp 16221 89
imp 538 16222
imp 16223 89
+ 1179 5
= 16225 540
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 538 16230
imp 16231 89
imp 552 16232
imp 16224 16233
all 16234
all 16235
all 16236
spec 566 590 2693
spec 16237 446 16238
spec 16217 5 16239
spec 16188 1 16240
spec 16158 16160 16241
mp 606 16242 2693
= 15274 15959
imp 16244 89
all 16245
imp 16246 89
* 848 597
s 16248
* 16249 127
s 16250
= 16145 16251
imp 16252 89
all 16253
imp 16254 89
* 16251 5
= 16145 16256
imp 16257 89
all 16258
imp 16259 89
imp 16255 16260
= 16173 17
imp 16262 89
all 16263
imp 16264 89
= 16173 69
imp 16266 89
all 16267
imp 16268 89
imp 16265 16269
all 16270
spec 346 15893 2693
spec 16271 15896 16272
spec 16261 16159 16273
= 7 590
imp 16275 89
all 16276
imp 16277 89
* 6 597
s 16279
* 16280 1
= 16281 16251
imp 16282 89
all 16283
imp 16284 89
imp 16278 16285
spec 16286 5 2693
mp 589 16287 2693
mp 16247 16274 16288
mp 16144 16243 16289
intro 16290
intro 16291
gen 16292
gen 16293
mp 15974 16140 16294
intro 16295
mp 15977 15983 16296
intro 16297
mp 15945 2693 16298
intro 16299
gen 16300
mp 15904 15927 16301
intro 16302
dne 16303
intro 16304
intro 16305
intro 16306
gen 16307
gen 16308
gen 16309
gen 16310
mp 630 15891 16311
intro 16312
mp 538 2693 2693
intro 16314
intro 16315
mp 546 2693 16316
intro 16317
dne 16318
mp 538 2693 16319
mp 544 2693 2693
intro 16321
intro 16322
mp 546 2693 16323
intro 16324
dne 16325
+ 590 17
= 16327 15928
imp 16328 89
all 16329
imp 16330 89
= 15196 17
imp 16332 89
all 16333
+ 14644 127
= 1542 16335
imp 16336 89
all 16337
imp 16338 89
* 8 14604
+ 16340 112
= 16327 16341
spec 16337 8 2693
* 18 14639
+ 16344 127
= 2899 16345
* 5 14604
+ 16347 112
subst 11520 590 16348 2693 11629
* 17 14639
+ 16350 127
+ 16351 1
= 16352 16345
* 14639 5
= 1 16354
refl 15196
law 16356
subst 16355 15196 17 2693 16357
subst 3638 17 15196 16358 3706
+ 16351 16354
= 16360 1
* 1 8140
+ 5067 112
+ 8141 16363
+ 5 16364
+ 8667 16365
+ 16362 16366
+ 1 16367
= 1 16345
= 16345 1
+ 8141 5067
+ 5 16371
+ 8667 16372
+ 16362 16373
+ 1 16374
+ 16375 112
+ 8161 5069
+ 17 16377
+ 6128 16378
+ 9363 16379
+ 5 16380
+ 16381 127
= 16382 1
+ 16374 112
+ 1 16384
+ 16380 127
+ 5 16386
= 16387 8
= 16386 1
+ 16373 112
+ 16362 16390
+ 16379 127
+ 9363 16392
+ 9363 1
= 16393 16394
= 16392 1
+ 16372 112
+ 8667 16397
+ 16378 127
+ 6128 16399
+ 6128 1
= 16400 16401
= 16399 1
+ 16371 112
+ 5 16404
+ 16377 127
+ 17 16406
= 16407 25
+ 16377 1
+ 5069 1
+ 8161 16410
= 16409 16411
+ 8297 5
+ 16413 1
+ 8297 8
= 16414 16415
all 16416
spec 23 8141 2693
spec 16417 5067 16418
spec 16412 112 16419
refl 16405
law 16421
subst 16408 16404 16364 16420 16422
+ 16378 1
+ 17 16409
= 16424 16425
spec 3544 16371 3545
spec 16426 112 16427
subst 16403 16405 16365 16423 16428
refl 16398
law 16430
subst 16402 16397 16365 16429 16431
+ 16379 1
+ 6128 16424
= 16433 16434
+ 6130 5
+ 16436 1
+ 6130 8
= 16437 16438
all 16439
spec 23 8667 2693
spec 16440 16372 16441
spec 16435 112 16442
subst 16396 16398 16366 16432 16443
refl 16391
law 16445
subst 16395 16390 16366 16444 16446
+ 16380 1
+ 9363 16433
= 16448 16449
+ 9370 5
+ 16451 1
+ 9370 8
= 16452 16453
all 16454
spec 23 16362 2693
spec 16455 16373 16456
spec 16450 112 16457
subst 16389 16391 16367 16447 16458
refl 16385
law 16460
subst 16388 16384 16367 16459 16461
+ 16381 1
+ 5 16448
= 16463 16464
spec 22 16374 2991
spec 16465 112 16466
subst 16383 16385 16368 16462 16467
= 16345 2739
= 16344 1
+ 8140 446
+ 51 16471
* 13 16472
+ 8132 590
+ 51 16474
* 3529 16475
= 16476 1
+ 16362 8667
+ 1 16478
+ 16479 16372
+ 9363 6128
+ 5 16481
+ 16482 16378
= 16483 1
+ 16478 16372
+ 1 16485
+ 16481 16378
+ 5 16487
= 16488 8
+ 16481 1
+ 9363 16401
= 16490 16491
spec 16455 8667 16456
spec 16492 16372 16493
refl 16486
law 16495
subst 16489 16485 16374 16494 16496
+ 16482 1
+ 5 16490
= 16498 16499
spec 22 16478 2991
spec 16500 16372 16501
subst 16484 16486 16375 16497 16502
* 1 16472
* 5 16472
+ 16504 16505
* 5 16475
* 17 16475
+ 16507 16508
= 16509 1
+ 16479 16505
+ 16482 16508
= 16512 16498
= 16508 1
* 5 16471
+ 3562 16515
* 17 16474
+ 2776 16517
= 16518 1
+ 5 16515
+ 17 16517
= 16521 25
+ 8132 1
* 17 16523
+ 8161 70
= 16524 16525
spec 3577 8140 3578
spec 16526 446 16527
refl 16520
law 16529
subst 16522 16515 16371 16528 16530
+ 1 16517
= 16518 16532
refl 16516
law 16534
subst 16533 3562 5 3567 16535
subst 16519 16520 16372 16531 16536
spec 3573 16471 3579
subst 16514 16516 16372 16537 16538
refl 16511
law 16540
subst 16513 16505 16372 16539 16541
+ 1 16508
= 16509 16543
= 16507 1
* 1 16471
+ 52 16546
* 5 16474
+ 3562 16548
= 16549 1
+ 1 16546
+ 5 16548
= 16552 8
* 5 16523
+ 9363 59
= 16554 16555
spec 74 1 2693
spec 73 8140 16557
spec 16556 446 16558
refl 16551
law 16560
subst 16553 16546 16478 16559 16561
+ 1 16548
= 16549 16563
refl 16547
law 16565
subst 16564 52 1 4883 16566
subst 16550 16551 16479 16562 16567
* 5 313
+ 3562 59
= 16569 16570
spec 73 51 16557
spec 16571 16471 16572
subst 16545 16547 16479 16568 16573
refl 16506
law 16575
subst 16544 16504 16479 16574 16576
subst 16510 16511 16480 16542 16577
* 3529 1
+ 59 70
= 16579 16580
spec 79 5 2943
spec 16581 16472 16582
subst 16477 16506 16480 16578 16583
subst 16477 16480 16375 16503 16584
* 13 14604
* 3529 14639
= 16587 16579
= 14639 1
+ 16471 51
+ 16474 51
= 16591 1
+ 8140 7278
+ 8132 313
+ 51 16523
= 16594 16595
+ 8163 8
+ 8163 1
+ 5 16598
= 16597 16599
all 16600
spec 34 8140 2693
spec 16601 51 16602
spec 16596 446 16603
+ 8140 7307
+ 8132 7175
= 16606 16523
refl 16605
law 16608
subst 16607 7307 7278 7310 16609
+ 16474 1
+ 8132 1030
= 16611 16612
+ 8163 5
+ 16614 1
= 16615 16597
all 16616
spec 23 8140 2693
spec 16617 446 16618
spec 16613 51 16619
subst 16592 16605 16593 16610 16620
subst 16592 16593 16472 16604 16621
s 16471
= 1 16591
+ 16471 0
s 16625
+ 16474 0
s 16627
= 16628 193
add0 16471
law 16630
refl 16626
law 16632
subst 16629 16625 16471 16631 16633
addS 16471 0
law 16635
subst 16592 16626 16623 16634 16636
refl 16590
law 16638
subst 16624 16590 16623 16637 16639
= 14639 193
= 14638 1
* 2773 446
* 7278 590
= 16644 1
+ 446 8140
spec 7308 8140 7309
+ 16025 8140
+ 11320 8132
+ 1 8132
= 16649 16650
spec 56 446 2693
refl 16648
law 16653
subst 16651 16025 446 16652 16654
= 9318 9320
spec 2964 127 2965
spec 16656 446 16657
subst 16645 16648 16646 16655 16658
subst 16645 16646 16471 16647 16659
= 14638 5060
= 638 1
spec 9772 51 9773
= 1 7307
= 7307 1
= 7314 193
add0 127
law 16667
refl 2747
law 16669
subst 16666 2746 127 16668 16670
addS 127 0
law 16672
subst 16665 2747 636 16671 16673
refl 2090
law 16675
subst 16664 2090 636 16674 16676
subst 16662 2090 2773 16663 16677
refl 14603
law 16679
subst 16661 636 2773 16678 16680
subst 16642 16643 16471 16660 16681
refl 14604
law 16683
subst 16641 14603 16471 16682 16684
subst 16589 16623 16590 16640 16685
subst 16589 16590 16472 16622 16686
refl 16586
law 16688
subst 16588 14604 16472 16687 16689
= 16344 14644
spec 15873 1 15874
refl 16340
law 16693
subst 16691 8 13 16692 16694
subst 16470 16586 16473 16690 16695
subst 16470 16473 16375 16585 16696
refl 16341
law 16698
subst 16469 16340 16375 16697 16699
subst 16370 16376 16368 16468 16700
subst 16369 16341 16368 16701 16699
+ 16365 16479
+ 5069 127
+ 8161 16704
+ 17 16705
+ 16706 16482
= 16707 1
+ 8667 16364
+ 16362 16709
+ 1 16710
+ 5 16711
+ 6128 16705
+ 9363 16713
+ 5 16714
+ 17 16715
= 16716 1
+ 5 16710
+ 1 16718
+ 17 16714
+ 5 16720
= 16721 8
= 16720 1
+ 5 16709
+ 16362 16724
+ 17 16713
+ 9363 16726
= 16727 16394
+ 17 16401
+ 6128 25
= 16729 16730
+ 5 113
= 3542 16732
all 16733
spec 34 5 2693
spec 16734 8667 16735
spec 16731 16364 16736
refl 16725
law 16738
subst 16728 16724 16366 16737 16739
+ 17 16394
+ 9363 25
= 16741 16742
spec 16734 16362 16735
spec 16743 16709 16744
subst 16723 16725 16367 16740 16745
refl 16719
law 16747
subst 16722 16718 16367 16746 16748
spec 16734 1 16735
spec 32 16710 16750
subst 16717 16719 16368 16749 16751
+ 16364 16479
+ 5 16753
+ 16705 16482
+ 17 16755
= 16756 25
= 16755 1
+ 8667 16363
+ 16362 16759
+ 1 16760
+ 8141 16761
+ 6128 16704
+ 9363 16763
+ 5 16764
+ 8161 16765
= 16766 1
+ 8141 16760
+ 1 16768
+ 8161 16764
+ 5 16770
= 16771 8
= 16770 1
+ 8141 16759
+ 16362 16774
+ 8161 16763
+ 9363 16776
= 16777 16394
+ 8161 16401
+ 8161 1
+ 6128 16780
= 16779 16781
+ 8297 1
+ 5 16783
= 16415 16784
all 16785
spec 34 8141 2693
spec 16786 8667 16787
spec 16782 16363 16788
refl 16775
law 16790
subst 16778 16774 16709 16789 16791
+ 8161 16394
+ 9363 16780
= 16793 16794
spec 16786 16362 16787
spec 16795 16759 16796
subst 16773 16775 16710 16792 16797
refl 16769
law 16799
subst 16772 16768 16710 16798 16800
+ 8161 8
+ 5 16780
= 16802 16803
spec 16786 1 16787
spec 16804 16760 16805
subst 16767 16769 16711 16801 16806
+ 16363 16479
+ 8141 16808
+ 16704 16482
+ 8161 16810
= 16811 16780
= 16810 1
+ 8667 112
+ 16362 16814
+ 1 16815
+ 5067 16816
+ 6128 127
+ 9363 16818
+ 5 16819
+ 5069 16820
= 16821 1
+ 5067 16815
+ 1 16823
+ 5069 16819
+ 5 16825
= 16826 8
= 16825 1
+ 5067 16814
+ 16362 16829
+ 5069 16818
+ 9363 16831
= 16832 16394
+ 5069 16401
+ 6128 16410
= 16834 16835
+ 7589 8
+ 5 7605
= 16837 16838
all 16839
spec 34 5067 2693
spec 16840 8667 16841
spec 16836 112 16842
refl 16830
law 16844
subst 16833 16829 16759 16843 16845
+ 5069 16394
+ 9363 16410
= 16847 16848
spec 16840 16362 16841
spec 16849 16814 16850
subst 16828 16830 16760 16846 16851
refl 16824
law 16853
subst 16827 16823 16760 16852 16854
+ 5069 8
+ 5 16410
= 16856 16857
spec 16840 1 16841
spec 16858 16815 16859
subst 16822 16824 16761 16855 16860
+ 112 16479
+ 5067 16862
+ 127 16482
+ 5069 16864
= 16865 16410
= 16864 1
+ 112 16478
+ 1 16868
+ 127 16481
+ 5 16870
= 16871 8
= 16870 1
+ 112 8667
+ 16362 16874
+ 127 6128
+ 9363 16876
= 16877 16394
spec 2740 8667 2741
refl 16875
law 16880
subst 16878 16874 16814 16879 16881
+ 127 16394
+ 9363 128
= 16883 16884
+ 446 8
+ 5 2071
= 16886 16887
all 16888
spec 34 112 2693
spec 16889 16362 16890
spec 16885 8667 16891
subst 16873 16875 16815 16882 16892
refl 16869
law 16894
subst 16872 16868 16815 16893 16895
spec 16889 1 16890
spec 2913 16478 16897
subst 16867 16869 16816 16896 16898
refl 16863
law 16900
subst 16866 16862 16816 16899 16901
+ 16704 1
+ 5069 128
= 16903 16904
+ 7589 5
+ 16906 1
= 16907 16837
all 16908
spec 23 5067 2693
spec 16909 112 16910
spec 16905 16479 16911
subst 16813 16863 16817 16902 16912
subst 16813 16817 16761 16861 16913
refl 16809
law 16915
subst 16812 16808 16761 16914 16916
+ 16705 1
+ 8161 16903
= 16918 16919
spec 16417 16363 16418
spec 16920 16479 16921
subst 16758 16809 16762 16917 16922
subst 16758 16762 16711 16807 16923
refl 16754
law 16925
subst 16757 16753 16711 16924 16926
+ 16706 1
+ 17 16918
= 16928 16929
spec 3544 16364 3545
spec 16930 16479 16931
subst 16708 16754 16712 16927 16932
subst 16708 16712 16368 16752 16933
+ 16365 15196
+ 16706 16354
= 16936 16928
= 16354 1
* 16472 1
* 16475 5
= 16940 1
* 16471 1
+ 55 16942
* 16474 5
+ 244 16944
= 16945 1
+ 1 16942
+ 5 16944
= 16948 8
= 16944 1
* 8140 1
+ 16951 8675
* 8132 5
+ 16953 6136
= 16954 1
+ 16362 8675
+ 9363 6136
= 16957 16394
refl 16956
law 16959
subst 16958 8675 8667 8680 16960
= 16954 9327
= 16953 1
* 127 8667
* 446 6128
= 16965 1
* 2933 446
* 5067 1
* 5 8675
= 16968 16969
spec 85 127 8672
spec 16970 446 16971
* 2792 446
* 5080 590
= 16974 5060
= 8675 8667
spec 66 127 2693
spec 16976 1 16977
refl 16973
law 16979
subst 16975 2792 2933 16978 16980
= 1 16974
spec 9047 1 9048
spec 8623 446 16983
subst 16982 16973 16964 16984 16980
subst 16966 16973 16967 16981 16985
subst 16966 16967 16362 16972 16986
* 127 8675
* 446 6136
= 16989 8675
refl 16988
law 16991
subst 16990 8675 8667 8680 16992
spec 9537 1 9538
subst 16963 16988 16964 16993 16994
subst 16963 16964 16362 16987 16995
refl 16952
law 16997
subst 16962 16951 16362 16996 16998
subst 16955 16956 16478 16961 16999
* 16474 1
+ 9535 5034
= 17001 17002
* 16614 1
+ 9561 59
= 17004 17005
all 17006
spec 80 8140 2693
spec 17007 446 17008
spec 17003 1 17009
subst 16950 16952 16478 17000 17010
refl 16947
law 17012
subst 16949 16942 16478 17011 17013
+ 1 16944
= 16945 17015
refl 16943
law 17017
subst 17016 55 1 9329 17018
subst 16946 16947 16479 17014 17019
* 16475 1
+ 55 17001
= 17021 17022
spec 2964 16471 2965
spec 17023 1 17024
subst 16941 16943 16479 17020 17025
= 16354 64
subst 17027 14604 16472 16687 16357
subst 16938 16939 16479 17026 17028
refl 16935
law 17030
subst 16937 15196 16479 17029 17031
+ 1 16354
= 16360 17033
= 16351 1
= 16351 2739
= 16350 1
= 16350 70
refl 16347
law 17039
subst 17038 14604 16472 16687 17040
subst 17037 16505 16372 16539 17041
refl 16348
law 17043
subst 17036 16347 16372 17042 17044
subst 17035 16397 16365 16429 17045
+ 16348 15196
refl 17047
law 17048
subst 17034 16348 16365 17046 17049
subst 16361 16935 16703 17032 17050
subst 16361 16703 16368 16934 17051
subst 16361 16368 16341 16702 17052
subst 16353 15196 17 16359 17053
subst 16346 16348 590 16349 17054
mp 16342 16343 17055
intro 17056
mp 16339 2693 17057
intro 17058
gen 17059
mp 16334 2693 17060
intro 17061
dne 17062
mp 16331 2693 17063
intro 17064
gen 17065
mp 543 16326 17066
intro 17067
dne 17068
mp 557 16320 17069
intro 17070
intro 17071
intro 17072
gen 17073
gen 17074
gen 17075
gen 17076
gen 17077
mp 567 16313 17078
intro 17079
+ 2930 17
* 741 17081
+ 112 17082
= 17083 1
* 1 2768
* 112 112
* 17 17086
* 1 17087
+ 5 2769
+ 17088 17089
+ 17085 17090
+ 8128 17091
+ 64 17092
* 5 17081
+ 17094 112
* 17095 636
+ 17096 17
= 1 17097
= 17097 1
+ 17088 2769
+ 17085 17100
+ 8128 17101
+ 64 17102
+ 17103 5
* 5 2779
* 127 127
* 112 17106
* 5 17107
+ 112 2779
+ 17108 17109
+ 17105 17110
+ 8173 17111
+ 5051 17112
+ 17113 17
= 17114 1
+ 17102 5
+ 64 17116
+ 17112 17
+ 5051 17118
= 17119 8890
= 17118 1
+ 17101 5
+ 8128 17122
+ 17111 17
+ 8173 17124
= 17125 8202
= 17124 1
+ 17100 5
+ 17085 17128
+ 17110 17
+ 17105 17130
+ 17105 1
= 17131 17132
= 17130 1
+ 2769 5
+ 17088 17135
+ 17109 17
+ 17108 17137
+ 17108 1
= 17138 17139
= 17137 1
+ 5 2768
+ 17 17142
+ 112 25
+ 17 113
= 17144 17145
spec 2914 5 2915
spec 17146 2768 17147
+ 17 8868
+ 2779 17
+ 112 17150
= 17151 113
+ 2779 1
= 17153 2781
spec 15 2768 2693
spec 17154 5 17155
refl 17149
law 17157
subst 17152 8868 17142 17156 17158
+ 17109 1
+ 112 17153
= 17160 17161
spec 7633 2768 7634
spec 17162 5 17163
subst 17141 17149 17143 17159 17164
subst 17141 17143 17089 17148 17165
refl 17136
law 17167
subst 17140 17135 17089 17166 17168
+ 17110 1
+ 17108 17160
= 17170 17171
* 446 446
* 127 17173
* 17 17174
+ 17175 5
+ 17176 1
+ 17175 8
= 17177 17178
all 17179
spec 23 17088 2693
spec 17180 2769 17181
spec 17172 5 17182
subst 17134 17136 17090 17169 17183
refl 17129
law 17185
subst 17133 17128 17090 17184 17186
+ 17111 1
+ 17105 17170
= 17188 17189
* 17 8140
+ 17191 5
+ 17192 1
+ 17191 8
= 17193 17194
all 17195
spec 23 17085 2693
spec 17196 17100 17197
spec 17190 5 17198
subst 17127 17129 17091 17187 17199
refl 17123
law 17201
subst 17126 17122 17091 17200 17202
+ 17112 1
+ 8173 17188
= 17204 17205
spec 8578 17101 8579
spec 17206 5 17207
subst 17121 17123 17092 17203 17208
refl 17117
law 17210
subst 17120 17116 17092 17209 17211
+ 17113 1
+ 5051 17204
= 17213 17214
spec 9792 17102 9793
spec 17215 5 17216
subst 17115 17117 17093 17212 17217
= 17097 42
= 17096 1
+ 17085 17
+ 64 17221
* 17222 2736
+ 17105 112
+ 5051 17224
* 17225 2773
= 17226 1
+ 64 8128
+ 17228 17101
+ 5051 8173
+ 17230 1
+ 5051 8202
= 17231 17232
spec 9792 8128 9793
spec 17233 17101 17234
* 64 2736
* 17221 2736
+ 17236 17237
* 5051 2773
* 17224 2773
+ 17239 17240
= 17241 1
+ 17228 17237
+ 17230 17240
= 17244 17231
= 17240 1
+ 17085 17088
+ 17247 2769
+ 17105 17108
+ 17249 1
+ 17105 17139
= 17250 17251
spec 17196 17088 17197
spec 17252 2769 17253
* 17085 2736
+ 17255 2772
* 17105 2773
+ 17257 2774
= 17258 1
+ 17247 2772
+ 17249 2774
= 17261 17250
refl 17260
law 17263
subst 17262 2772 2769 2799 17264
= 17258 3559
= 17257 1
* 17085 51
* 17085 112
+ 17268 17269
* 17105 51
* 17105 127
+ 17271 17272
= 17273 1
+ 17085 17269
+ 17105 17272
= 17276 17132
= 17272 1
* 2768 112
* 1 17279
* 2779 127
* 5 17281
= 17282 59
* 112 2792
= 10438 17284
spec 10214 112 10215
spec 17285 112 17286
refl 17280
law 17288
subst 17283 17279 17087 17287 17289
* 17105 1
* 5 10438
= 17291 17292
spec 85 2768 8672
spec 17293 112 17294
subst 17278 17280 17088 17290 17295
refl 17275
law 17297
subst 17277 17269 17088 17296 17298
+ 1 17272
= 17273 17300
spec 53 17085 2693
refl 17270
law 17303
subst 17301 17268 17085 17302 17304
subst 17274 17275 17247 17299 17305
* 17105 313
+ 17271 17291
= 17307 17308
* 17191 8
* 17191 5
* 17191 1
+ 17311 17312
= 17310 17313
all 17314
spec 74 17085 2693
spec 17315 51 17316
spec 17309 112 17317
subst 17267 17270 17247 17306 17318
refl 17256
law 17320
subst 17266 17255 17247 17319 17321
subst 17259 17260 17248 17265 17322
* 17224 1
+ 17291 335
= 17324 17325
* 17192 1
+ 17312 59
= 17327 17328
all 17329
spec 80 17085 2693
spec 17330 17 17331
spec 17326 2736 17332
subst 17246 17256 17248 17323 17333
subst 17246 17248 17101 17254 17334
refl 17243
law 17336
subst 17245 17237 17101 17335 17337
+ 1 17240
= 17241 17339
= 17239 1
* 64 51
+ 17342 8815
* 5051 51
+ 17344 8818
= 17345 1
+ 64 8815
+ 5051 8818
= 17348 8890
refl 17347
law 17350
subst 17349 8815 8128 8860 17351
+ 1 8818
= 17345 17353
spec 53 64 2693
refl 17343
law 17356
subst 17354 17342 64 17355 17357
subst 17346 17347 17228 17352 17358
* 5051 313
+ 17344 8856
= 17360 17361
spec 9752 51 9753
spec 17362 112 17363
subst 17341 17343 17228 17359 17364
refl 17238
law 17366
subst 17340 17236 17228 17365 17367
subst 17242 17243 17229 17338 17368
* 17225 1
+ 8856 17324
= 17370 17371
spec 8872 17221 8873
spec 17372 2736 17373
subst 17227 17238 17229 17369 17374
subst 17227 17229 17103 17235 17375
* 17222 380
* 17225 636
= 17378 17370
refl 17377
law 17380
subst 17379 380 2736 2760 17381
= 17096 3148
= 17095 1
+ 64 17085
+ 17385 17
+ 5051 17105
+ 17387 1
+ 5051 17132
= 17388 17389
spec 9792 17085 9793
spec 17390 17 17391
= 17095 2899
= 17094 1
* 1 17142
* 5 25
+ 5051 59
= 17396 17397
spec 73 5 16557
spec 17398 2768 17399
= 17094 59
= 17081 1
= 17081 42
refl 523
law 17404
subst 17403 430 2768 2936 17405
subst 17402 8868 17142 17156 17406
refl 526
law 17408
subst 17401 523 17142 17407 17409
subst 17394 17395 17385 17400 17410
refl 527
law 17412
subst 17393 526 17385 17411 17413
subst 17384 17386 17222 17392 17414
refl 528
law 17416
subst 17383 527 17222 17415 17417
subst 17220 17377 17223 17382 17418
subst 17220 17223 17103 17376 17419
refl 529
law 17421
subst 17219 528 17103 17420 17422
subst 17099 17104 17093 17218 17423
subst 17098 529 17093 17424 17422
+ 17088 17142
+ 17085 17426
+ 8128 17427
+ 64 17428
+ 17 17429
+ 17 2779
+ 17108 17431
+ 17105 17432
+ 8173 17433
+ 5051 17434
+ 112 17435
= 17436 1
+ 17 17428
+ 64 17438
+ 112 17434
+ 5051 17440
= 17441 8890
= 17440 1
+ 17 17427
+ 8128 17444
+ 112 17433
+ 8173 17446
= 17447 8202
= 17446 1
+ 17 17426
+ 17085 17450
+ 112 17432
+ 17105 17452
= 17453 17132
= 17452 1
+ 17088 17143
+ 112 17431
+ 17108 17457
= 17458 17139
refl 17456
law 17460
subst 17459 17143 17089 17148 17461
+ 112 17139
+ 17108 113
= 17463 17464
spec 2914 17088 2915
spec 17465 17142 17466
subst 17455 17456 17090 17462 17467
refl 17451
law 17469
subst 17454 17450 17090 17468 17470
+ 112 17132
+ 17105 113
= 17472 17473
spec 2914 17085 2915
spec 17474 17426 17475
subst 17449 17451 17091 17471 17476
refl 17445
law 17478
subst 17448 17444 17091 17477 17479
+ 112 8202
+ 8173 113
= 17481 17482
spec 2914 8128 2915
spec 17483 17427 17484
subst 17443 17445 17092 17480 17485
refl 17439
law 17487
subst 17442 17438 17092 17486 17488
+ 112 8890
+ 5051 113
= 17490 17491
spec 2914 64 2915
spec 17492 17428 17493
subst 17437 17439 17093 17489 17494
= 17083 113
= 17082 1
+ 1 2890
+ 51 17498
* 17499 17142
+ 5 8138
+ 51 17501
* 17502 17431
= 17503 1
+ 8128 17247
+ 64 17505
+ 17142 17506
+ 8173 17249
+ 5051 17508
+ 17431 17509
= 17510 1
+ 17088 2768
+ 17085 17512
+ 8128 17513
+ 64 17514
+ 5 17515
+ 17108 2779
+ 17105 17517
+ 8173 17518
+ 5051 17519
+ 17 17520
= 17521 1
+ 5 17514
+ 64 17523
+ 17 17519
+ 5051 17525
= 17526 8890
= 17525 1
+ 5 17513
+ 8128 17529
+ 17 17518
+ 8173 17531
= 17532 8202
= 17531 1
+ 5 17512
+ 17085 17535
+ 17 17517
+ 17105 17537
= 17538 17132
+ 17 17139
+ 17108 25
= 17540 17541
spec 16734 17088 16735
spec 17542 2768 17543
refl 17536
law 17545
subst 17539 17535 17426 17544 17546
+ 17 17132
+ 17105 25
= 17548 17549
spec 16734 17085 16735
spec 17550 17512 17551
subst 17534 17536 17427 17547 17552
refl 17530
law 17554
subst 17533 17529 17427 17553 17555
+ 17 8202
+ 8173 25
= 17557 17558
spec 16734 8128 16735
spec 17559 17513 17560
subst 17528 17530 17428 17556 17561
refl 17524
law 17563
subst 17527 17523 17428 17562 17564
+ 17 8890
+ 5051 25
= 17566 17567
spec 16734 64 16735
spec 17568 17514 17569
subst 17522 17524 17429 17565 17570
+ 2768 17506
+ 5 17572
+ 2779 17509
+ 17 17574
= 17575 25
= 17574 1
+ 2768 17505
+ 64 17578
+ 2779 17508
+ 5051 17580
= 17581 8890
= 17580 1
+ 2768 17247
+ 8128 17584
+ 2779 17249
+ 8173 17586
= 17587 8202
= 17586 1
+ 2768 17088
+ 17085 17590
+ 2779 17108
+ 17105 17592
= 17593 17132
spec 17154 17088 17155
refl 17591
law 17596
subst 17594 17590 17512 17595 17597
+ 2779 17132
+ 17105 17153
= 17599 17600
+ 8140 8
+ 8140 1
+ 5 17603
= 17602 17604
all 17605
spec 34 2768 2693
spec 17606 17085 17607
spec 17601 17088 17608
subst 17589 17591 17513 17598 17609
refl 17585
law 17611
subst 17588 17584 17513 17610 17612
+ 2779 8202
+ 8173 17153
= 17614 17615
spec 17606 8128 17607
spec 17616 17247 17617
subst 17583 17585 17514 17613 17618
refl 17579
law 17620
subst 17582 17578 17514 17619 17621
+ 2779 8890
+ 5051 17153
= 17623 17624
spec 17606 64 17607
spec 17625 17505 17626
subst 17577 17579 17515 17622 17627
refl 17573
law 17629
subst 17576 17572 17515 17628 17630
+ 17431 1
+ 17 17153
= 17632 17633
spec 3544 2768 3545
spec 17634 17506 17635
subst 17511 17573 17516 17631 17636
subst 17511 17516 17429 17571 17637
* 51 17142
* 17498 17142
+ 17639 17640
* 51 17431
* 17501 17431
+ 17642 17643
= 17644 1
+ 17142 17640
+ 17431 17643
= 17647 17632
= 17643 1
+ 8128 17088
+ 17385 17650
+ 8173 17108
+ 17387 17652
= 17653 1
+ 17085 17650
+ 64 17655
+ 17105 17652
+ 5051 17657
= 17658 8890
+ 17105 8202
+ 8173 17132
= 17660 17661
+ 17191 1
+ 5 17663
= 17194 17664
all 17665
spec 34 17085 2693
spec 17666 8128 17667
spec 17662 17088 17668
refl 17656
law 17670
subst 17659 17655 17505 17669 17671
spec 17390 17650 17391
subst 17654 17656 17506 17672 17673
* 2890 17142
+ 17395 17675
* 5 17431
* 8138 17431
+ 17677 17678
= 17679 1
+ 17385 17675
+ 17387 17678
= 17682 17388
= 17678 1
* 2890 5
* 2890 2768
+ 17685 17686
* 8138 17
* 8138 2779
+ 17688 17689
= 17690 1
+ 8128 17686
+ 8173 17689
= 17693 8202
= 17689 1
* 112 2768
* 1 17696
* 127 2779
* 5 17698
= 17699 59
= 17698 1
* 430 112
* 2930 127
= 17703 2933
refl 17702
law 17705
subst 17704 430 2768 2936 17706
= 1 17703
* 2930 1
* 127 335
= 17709 17710
spec 8624 17 8625
spec 17711 112 17712
subst 17708 17702 17696 17713 17706
subst 17701 17702 17279 17707 17714
subst 17701 17279 17087 17287 17715
refl 17697
law 17717
subst 17700 17696 17087 17716 17718
* 8138 1
* 5 2792
= 17720 17721
spec 85 112 8672
spec 17722 2768 17723
subst 17695 17697 17088 17719 17724
refl 17692
law 17726
subst 17694 17686 17088 17725 17727
+ 1 17689
= 17690 17729
= 17688 1
* 1 148
* 5 146
= 17733 59
spec 2934 5 2935
refl 17732
law 17736
subst 17734 148 2881 17735 17737
spec 17722 5 17723
subst 17731 17732 8128 17738 17739
refl 17687
law 17741
subst 17730 17685 8128 17740 17742
subst 17691 17692 17650 17728 17743
* 8138 25
+ 17688 17720
= 17745 17746
* 5046 8
* 5046 5
* 5046 1
+ 17749 17750
= 17748 17751
all 17752
spec 74 2890 2693
spec 17753 5 17754
spec 17747 2768 17755
subst 17684 17687 17650 17744 17756
refl 17681
law 17758
subst 17683 17675 17650 17757 17759
+ 1 17678
= 17679 17761
refl 17676
law 17763
subst 17762 17395 17385 17400 17764
subst 17680 17681 17651 17760 17765
* 17501 1
+ 59 17720
= 17767 17768
spec 79 2890 2943
spec 17769 17142 17770
subst 17649 17676 17651 17766 17771
subst 17649 17651 17506 17674 17772
refl 17646
law 17774
subst 17648 17640 17506 17773 17775
+ 1 17643
= 17644 17777
= 17642 1
* 51 2768
+ 244 17780
* 51 2779
+ 2918 17782
= 17783 1
+ 5 17780
+ 17 17782
= 17786 25
spec 56 2768 2693
refl 17785
law 17789
subst 17787 17780 2768 17788 17790
+ 1 17782
= 17783 17792
refl 17781
law 17794
subst 17793 244 5 8953 17795
subst 17784 17785 17142 17791 17796
* 51 25
+ 2918 55
= 17798 17799
spec 8792 5 8793
spec 17800 2768 17801
subst 17779 17781 17142 17797 17802
refl 17641
law 17804
subst 17778 17639 17142 17803 17805
subst 17645 17646 17507 17776 17806
* 17502 1
+ 55 17767
= 17808 17809
spec 2964 17498 2965
spec 17810 17142 17811
subst 17504 17641 17507 17807 17812
subst 17504 17507 17429 17638 17813
* 17499 523
* 17502 17081
= 17816 17808
refl 17815
law 17818
subst 17817 523 17142 17407 17819
* 1 17081
= 17082 17821
= 741 1
+ 17498 51
+ 17501 51
= 17825 1
+ 51 2890
+ 1 17827
spec 2979 2890 2981
+ 2890 51
+ 1 17830
+ 8138 51
+ 5 17832
= 17833 8
+ 8138 1
+ 1 8138
= 17835 17836
spec 15 2890 2693
spec 17837 51 17838
refl 17831
law 17840
subst 17834 17830 17827 17839 17841
+ 17501 1
+ 5 17835
= 17843 17844
spec 22 2890 2991
spec 17845 51 17846
subst 17826 17831 17828 17842 17847
subst 17826 17828 17499 17829 17848
s 17498
= 1 17825
+ 17498 0
s 17852
+ 17501 0
s 17854
= 17855 193
add0 17498
law 17857
refl 17853
law 17859
subst 17856 17852 17498 17858 17860
addS 17498 0
law 17862
subst 17826 17853 17850 17861 17863
refl 17824
law 17865
subst 17851 17824 17850 17864 17866
= 741 193
= 643 1
* 2736 1
* 2773 5
= 17871 1
+ 55 335
+ 244 2791
= 17874 1
+ 1 335
+ 5 2791
= 17877 8
spec 2934 1 2935
refl 17876
law 17880
subst 17878 335 2890 17879 17881
+ 1 2791
= 17874 17883
refl 17873
law 17885
subst 17884 55 1 9329 17886
subst 17875 17876 17498 17882 17887
* 2773 1
+ 55 2792
= 17889 17890
spec 2964 112 2965
spec 17891 1 17892
subst 17872 17873 17498 17888 17893
= 643 64
refl 385
law 17896
subst 17895 380 2736 2760 17897
subst 17869 17870 17498 17894 17898
refl 522
law 17900
subst 17868 385 17498 17899 17901
subst 17823 17850 17824 17867 17902
subst 17823 17824 17499 17849 17903
refl 524
law 17905
subst 17822 522 17499 17904 17906
subst 17497 17815 17500 17820 17907
subst 17497 17500 17429 17814 17908
refl 525
law 17910
subst 17496 524 17429 17909 17911
subst 17084 17430 17093 17495 17912
subst 17084 17093 529 17425 17913
gen 17914
gen 17915
gen 17916
gen 17917
mp 534 17080 17918
intro 17919
imp 501 15900
all 17921
imp 17922 89
all 17923
imp 17924 89
imp 204 17925
all 17926
spec 17926 1 2693
spec 92 1 2693
mp 92 17928 17929
intro 17930
imp 384 15900
all 17932
imp 17933 89
all 17934
imp 17935 89
imp 234 17936
imp 17926 17937
all 17938
= 7 0
imp 17940 89
all 17941
imp 17942 89
imp 17943 512
all 17944
imp 17945 89
all 17946
imp 17947 89
imp 97 17948
ind 17926
* 6 112
s 17951
* 17952 1
* 264 0
s 17954
= 17953 17955
imp 17956 89
all 17957
imp 17958 89
imp 17943 17959
all 17960
spec 17946 0 2693
spec 181 1 2693
imp 97 186
imp 262 17964
all 4561
spec 125 193 2693
spec 17966 0 17967
spec 17965 1 17968
mp 17943 17969 2693
spec 97 1 2693
mp 97 17970 17971
mp 180 17963 17972
intro 17973
dne 17974
intro 17975
gen 17976
mp 17961 17962 17977
intro 17978
intro 17979
mp 17949 17950 17980
spec 15155 5 15156
mp 102 17982 15158
mp 234 17983 2693
mp 204 2693 17984
* 14639 17
s 17986
= 15910 17987
imp 17988 89
all 17989
imp 17990 89
imp 4377 17991
all 17992
imp 17993 89
all 17994
imp 17995 89
* 462 5
= 17997 16109
imp 17998 89
all 17999
imp 18000 89
imp 18001 89
all 18002
* 592 5
= 18004 16120
imp 18005 89
all 18006
imp 18007 89
imp 18008 89
all 18009
imp 18010 89
imp 4304 18011
imp 4130 18012
imp 14637 18013
imp 14630 18014
imp 2708 14687
imp 326 18016
all 18017
* 760 5
s 16145
= 18019 18020
imp 18021 89
all 18022
imp 18023 89
imp 18024 89
all 18025
imp 18026 89
imp 234 18027
imp 14768 18028
imp 18018 18029
imp 14683 18030
all 18031
= 313 597
imp 18033 89
all 18034
imp 18035 89
= 59 765
imp 18037 89
all 18038
imp 18039 89
imp 445 18040
imp 326 18041
all 18042
* 793 5
* 13927 1
s 18045
= 18044 18046
imp 18047 89
all 18048
imp 18049 89
imp 18050 89
all 18051
imp 18052 89
imp 234 18053
imp 457 18054
imp 18043 18055
imp 18036 18056
all 18057
all 18058
spec 478 112 2693
spec 18059 17 18060
spec 18032 17 18061
spec 18015 5 18062
mp 441 18063 2693
mp 453 18064 2693
spec 92 17 2693
mp 4074 18065 18066
mp 815 18067 2693
= 7 638
imp 18069 89
all 18070
imp 18071 89
* 16249 17
s 18073
= 16281 18074
imp 18075 89
all 18076
imp 18077 89
imp 18072 18078
all 18079
imp 18080 89
all 18081
imp 18082 89
= 7 848
imp 18084 89
all 18085
imp 18086 89
* 14908 1
* 14939 17
s 18089
= 18088 18090
imp 18091 89
all 18092
imp 18093 89
imp 18087 18094
all 18095
imp 18096 89
all 18097
imp 18098 89
* 127 18074
+ 18100 17
* 16249 18101
s 18102
= 16281 18103
imp 18104 89
all 18105
imp 18106 89
imp 18072 18107
all 18108
* 17 16109
+ 18110 1
spec 18097 18111 2693
* 793 1
= 18113 5
imp 18114 89
all 18115
imp 18116 89
s 16354
* 15959 18118
* 112 18118
+ 18120 5
* 14639 18121
s 18122
= 1 18103
* 16249 1
s 18125
* 127 18126
+ 18127 1
* 16249 18128
s 18129
* 16251 18126
= 18130 18131
* 14939 1
s 18133
* 5 18134
+ 18135 1
* 14939 18136
s 18137
* 14939 5
s 18139
* 18140 18134
= 18138 18141
all 18142
spec 489 14639 2693
spec 18143 112 18144
spec 18132 5 18145
refl 18123
law 18147
subst 18124 18123 18119 18146 18148
imp 4378 89
* 16251 18074
= 16281 18151
imp 18152 89
all 18153
imp 18154 89
* 14939 446
s 18156
= 18113 18157
imp 18158 89
all 18159
imp 18160 89
* 18157 5
= 18113 18162
imp 18163 89
all 18164
imp 18165 89
imp 18161 18166
= 16201 17
imp 18168 89
all 18169
imp 18170 89
= 16201 69
imp 18172 89
all 18173
imp 18174 89
imp 18171 18175
all 18176
* 193 590
s 18178
spec 346 18179 2693
spec 18177 15959 18180
spec 18167 18118 18181
= 7 446
imp 18183 89
all 18184
imp 18185 89
= 18088 18157
imp 18187 89
all 18188
imp 18189 89
imp 16278 18190
spec 18191 1 2693
spec 210 1 2693
spec 209 127 18193
spec 349 1 2693
spec 348 127 18195
mp 18072 18196 2693
mp 3799 18194 18197
mp 18150 18198 2693
mp 18186 18192 18199
mp 16285 18182 18200
mp 18155 2693 18201
intro 18202
* 14939 112
s 18204
* 18157 18205
= 18088 18206
imp 18207 89
all 18208
imp 18209 89
subst 4334 1 127 2693 4387
* 848 765
s 18212
* 18213 1
= 18214 5
imp 18215 89
all 18216
imp 18217 89
* 18118 15959
= 1 18151
* 16251 1
* 1 16251
= 18221 18222
spec 66 15959 2693
spec 18223 18118 18224
refl 18119
law 18226
subst 18220 18119 18219 18225 18227
* 13897 1
= 18229 18074
imp 18230 89
all 18231
imp 18232 89
= 18214 18205
imp 18234 89
all 18235
imp 18236 89
* 18205 5
= 18214 18238
imp 18239 89
all 18240
imp 18241 89
imp 18237 18242
* 1022 798
s 18244
* 18245 1
= 18246 17
imp 18247 89
all 18248
imp 18249 89
= 18246 69
imp 18251 89
all 18252
imp 18253 89
imp 18250 18254
all 18255
spec 346 13868 2693
spec 18256 18118 18257
spec 18243 15959 18258
* 13868 17
= 18260 18118
spec 18231 17 2693
mp 18261 18262 2693
intro 18263
mp 18233 18259 18264
subst 18218 18219 18119 18228 18265
subst 18210 127 1 18211 18266
mp 18155 2693 18267
intro 18268
mp 18150 18203 18269
intro 18270
dne 18271
subst 18117 18119 18123 18149 18272
intro 18273
gen 18274
mp 18109 18112 18275
intro 18276
mp 18099 2693 18277
intro 18278
gen 18279
mp 18000 2693 18280
intro 18281
dne 18282
mp 18083 2693 18283
intro 18284
gen 18285
mp 18003 18068 18286
intro 18287
dne 18288
mp 17996 2693 18289
intro 18290
gen 18291
mp 17924 17985 18292
intro 18293
dne 18294
intro 18295
intro 18296
gen 18297
mp 17939 17981 18298
mp 17927 17931 18299
intro 18300
intro 18301
gen 18302
gen 18303
mp 521 17920 18304
intro 18305
s 148
* 17 18307
+ 18308 5
* 112 18309
s 18310
= 18311 1
* 17 17
* 5 18313
* 1 18314
+ 2876 5051
+ 18315 18316
+ 51 18317
s 430
* 18319 18307
= 1 18320
= 18320 1
+ 51 5051
+ 51 2876
* 18323 18324
+ 51 2768
+ 51 2881
* 18326 18327
= 18328 1
+ 18315 5051
+ 18324 18330
* 5 17087
+ 18332 2768
+ 18327 18333
= 18334 1
+ 2876 18330
+ 51 18336
+ 2881 18333
+ 51 18338
= 18339 313
+ 18332 1
+ 2881 18341
+ 18332 2883
= 18342 18343
+ 3536 8
+ 5 3539
= 18345 18346
all 18347
spec 34 2876 2693
spec 18348 18315 18349
spec 18344 5051 18350
refl 18337
law 18352
subst 18340 18336 18317 18351 18353
+ 18327 1
+ 51 2883
= 18355 18356
spec 7207 2876 7208
spec 18357 18330 18358
subst 18335 18337 18318 18354 18359
* 51 18324
* 5051 18324
+ 18361 18362
* 51 18327
* 2768 18327
+ 18364 18365
= 18366 1
+ 18324 18362
+ 18327 18365
= 18369 18355
= 18365 1
+ 5051 18315
+ 1 2768
= 10455 18373
spec 15 5051 2693
spec 18374 18315 18375
* 5051 2876
+ 17344 18377
* 2768 51
* 2768 2881
+ 18379 18380
= 18381 1
+ 5051 18377
+ 2768 18380
= 18384 10455
= 18380 1
* 1 18313
* 5 18387
* 5 17086
* 17 18389
= 18390 1
* 64 18313
spec 8858 18313 8859
* 59 18313
* 69 17086
* 1 17086
= 18395 18396
refl 18394
law 18398
subst 18397 59 64 8903 18399
= 1 18395
spec 84 18313 8908
subst 18401 18394 18388 18402 18399
subst 18391 18394 18392 18400 18403
subst 18391 18392 18315 18393 18404
* 17 2876
* 5 18406
* 112 2881
* 17 18408
= 18409 70
= 18408 1
* 2876 17
* 2881 1
* 5 335
= 18413 18414
spec 85 17 8672
spec 18415 17 18416
* 70 17
* 148 112
= 18419 2890
refl 18418
law 18421
subst 18420 70 2876 2893 18422
= 1 18419
spec 10214 1 10215
spec 5075 17 18425
subst 18424 18418 18406 18426 18422
subst 18411 18418 18412 18423 18427
subst 18411 18412 18387 18417 18428
refl 18407
law 18430
subst 18410 18406 18387 18429 18431
spec 5115 2876 5116
subst 18386 18407 18388 18432 18433
subst 18386 18388 18315 18405 18434
refl 18383
law 18436
subst 18385 18377 18315 18435 18437
+ 1 18380
= 18381 18439
spec 53 5051 2693
refl 18378
law 18442
subst 18440 17344 5051 18441 18443
subst 18382 18383 18372 18438 18444
* 2768 313
+ 18379 5113
= 18446 18447
* 2779 8
* 2779 5
+ 18450 10438
= 18449 18451
all 18452
spec 74 5051 2693
spec 18453 51 18454
spec 18448 2876 18455
subst 18371 18378 18372 18445 18456
subst 18371 18372 18330 18376 18457
refl 18368
law 18459
subst 18370 18362 18330 18458 18460
+ 1 18365
= 18366 18462
= 18364 1
* 51 51
* 51 2876
+ 18465 18466
* 51 2881
+ 18465 18468
= 18469 1
+ 51 18466
+ 51 18468
= 18472 313
spec 56 2876 2693
refl 18471
law 18475
subst 18473 18466 2876 18474 18476
+ 1 18468
= 18469 18478
spec 56 51 2693
refl 18467
law 18481
subst 18479 18465 51 18480 18482
subst 18470 18471 18324 18477 18483
* 51 313
+ 18465 55
= 18485 18486
spec 8792 51 8793
spec 18487 2876 18488
subst 18464 18467 18324 18484 18489
refl 18363
law 18491
subst 18463 18361 18324 18490 18492
subst 18367 18368 18331 18461 18493
* 18326 1
+ 55 5113
= 18495 18496
spec 2964 5051 2965
spec 18497 18324 18498
subst 18329 18363 18331 18494 18499
subst 18329 18331 18318 18360 18500
* 18323 480
* 18326 18307
= 18503 18495
= 18307 1
+ 2876 51
+ 1 2881
= 2883 18507
spec 15 2876 2693
spec 18508 51 18509
s 2876
+ 2881 51
= 1 18512
= 18512 1
+ 2876 0
s 18515
+ 2881 0
s 18517
= 18518 193
add0 2876
law 18520
refl 18516
law 18522
subst 18519 18515 2876 18521 18523
addS 2876 0
law 18525
subst 18514 18516 18511 18524 18526
refl 18506
law 18528
subst 18513 18506 18511 18527 18529
= 18307 193
refl 480
law 18532
subst 18531 70 2876 2893 18533
subst 18505 18511 18506 18530 18534
subst 18505 18506 18324 18510 18535
refl 18502
law 18537
subst 18504 480 18324 18536 18538
* 1 18307
= 18320 18540
= 18319 1
+ 5051 51
spec 18374 51 18375
s 5051
+ 2768 51
= 1 18546
= 18546 1
+ 5051 0
s 18549
+ 2768 0
s 18551
= 18552 193
add0 5051
law 18554
refl 18550
law 18556
subst 18553 18549 5051 18555 18557
addS 5051 0
law 18559
subst 18548 18550 18545 18558 18560
refl 18543
law 18562
subst 18547 18543 18545 18561 18563
= 18319 193
refl 485
law 18566
subst 18565 69 5051 5106 18567
subst 18542 18545 18543 18564 18568
subst 18542 18543 18323 18544 18569
refl 486
law 18571
subst 18541 485 18323 18570 18572
subst 18322 18502 18325 18539 18573
subst 18322 18325 18318 18501 18574
subst 18321 486 18318 18575 18572
+ 18317 51
+ 2881 2768
+ 18332 18578
+ 18579 51
= 18580 1
+ 51 18316
+ 18315 18582
+ 18332 313
+ 51 18341
= 18584 18585
* 17 17107
+ 18587 8
+ 18587 1
+ 5 18589
= 18588 18590
all 18591
spec 34 18315 2693
spec 18592 51 18593
spec 18586 18316 18594
+ 18316 51
+ 18315 18596
+ 18578 51
+ 18332 18598
= 18599 18341
= 18598 1
+ 2876 18323
+ 2881 313
= 18603 18356
spec 18348 51 18349
spec 18604 5051 18605
+ 2876 18543
+ 2881 18546
= 18608 2883
refl 18607
law 18610
subst 18609 18543 18323 18544 18611
+ 18578 1
+ 2881 10455
= 18613 18614
+ 3536 5
+ 18616 1
= 18617 18345
all 18618
spec 23 2876 2693
spec 18619 5051 18620
spec 18615 51 18621
subst 18601 18607 18602 18612 18622
subst 18601 18602 18582 18606 18623
refl 18597
law 18625
subst 18600 18596 18582 18624 18626
+ 18579 1
+ 18332 18613
= 18628 18629
+ 18587 5
+ 18631 1
= 18632 18588
all 18633
spec 23 18315 2693
spec 18634 18316 18635
spec 18630 51 18636
subst 18581 18597 18583 18627 18637
subst 18581 18583 18318 18595 18638
s 18317
= 1 18580
+ 18317 0
s 18642
+ 18579 0
s 18644
= 18645 193
add0 18317
law 18647
refl 18643
law 18649
subst 18646 18642 18317 18648 18650
addS 18317 0
law 18652
subst 18581 18643 18640 18651 18653
refl 18577
law 18655
subst 18641 18577 18640 18654 18656
= 18311 193
= 18310 1
* 1 5051
+ 18660 5
+ 1 18661
* 17 18662
* 5 2768
+ 18664 17
+ 5 18665
* 112 18666
= 18667 1
* 17 18661
+ 70 18669
* 112 18665
+ 148 18671
= 18672 1
+ 2876 18669
+ 2881 18671
= 18675 2883
= 18671 1
* 17 18660
+ 18678 69
* 112 18664
+ 18680 430
= 18681 1
+ 18315 69
+ 18332 430
= 18684 18341
refl 18683
law 18686
subst 18685 69 5051 5106 18687
+ 1 430
= 18681 18689
= 18680 1
* 17 5051
* 1 18692
* 5 17696
= 18694 59
= 17696 1
* 5051 17
spec 5115 17 5116
* 69 17
= 17702 2890
refl 18699
law 18701
subst 18700 69 5051 5106 18702
= 1 17702
spec 10470 17 10471
subst 18704 18699 18692 18705 18702
subst 18696 18699 18697 18703 18706
subst 18696 18697 18314 18698 18707
refl 18693
law 18709
subst 18695 18692 18314 18708 18710
* 2876 5051
spec 18415 5051 18416
* 70 5051
* 148 2768
= 18715 17085
refl 18714
law 18717
subst 18716 70 2876 2893 18718
= 1 18715
spec 5075 5051 18425
subst 18720 18714 18678 18721 18718
subst 18691 18714 18712 18719 18722
subst 18691 18712 18693 18713 18723
subst 18691 18693 18315 18711 18724
refl 18679
law 18726
subst 18690 18678 18315 18725 18727
subst 18682 18683 18330 18688 18728
+ 18664 1
* 112 18730
+ 18680 335
= 18731 18732
spec 2795 18660 2796
spec 18733 5 18734
subst 18677 18679 18330 18729 18735
refl 18674
law 18737
subst 18676 18669 18330 18736 18738
+ 1 18671
= 18672 18740
refl 18670
law 18742
subst 18741 70 2876 2893 18743
subst 18673 18674 18336 18739 18744
spec 2795 1 2796
spec 3576 18661 18746
subst 18668 18670 18336 18745 18747
subst 18668 18336 18317 18351 18748
= 18310 335
= 18309 1
+ 18661 1
+ 18665 5
= 18753 1
+ 18660 13
+ 18664 8
+ 5 18730
= 18756 18757
* 17 2779
+ 18759 8
+ 18759 1
+ 5 18761
= 18760 18762
all 18763
spec 34 18660 2693
spec 18764 1 18765
spec 18758 5 18766
+ 18660 8
+ 18664 18
= 18769 18730
refl 18768
law 18771
subst 18770 8 13 16692 18772
+ 18665 1
+ 18664 25
= 18774 18775
+ 18759 5
+ 18777 1
= 18778 18760
all 18779
spec 23 18660 2693
spec 18780 5 18781
spec 18776 1 18782
subst 18754 18768 18755 18773 18783
subst 18754 18755 18662 18767 18784
= 18309 13
= 18308 1
* 5 18324
* 17 18327
= 18789 1
+ 5 18660
spec 15873 18660 15874
* 5 2876
+ 3562 18793
* 17 2881
+ 2776 18795
= 18796 1
+ 5 18793
+ 17 18795
= 18799 25
= 18795 1
* 64 17
spec 8858 17 8859
* 59 17
* 69 112
= 18805 2890
refl 18804
law 18807
subst 18806 59 64 8903 18808
= 1 18805
spec 84 17 8908
subst 18810 18804 18793 18811 18808
subst 18801 18804 18802 18809 18812
subst 18801 18802 18660 18803 18813
refl 18798
law 18815
subst 18800 18793 18660 18814 18816
+ 1 18795
= 18796 18818
refl 18794
law 18820
subst 18819 3562 5 3567 18821
subst 18797 18798 18791 18817 18822
spec 3573 2876 3579
subst 18790 18794 18791 18823 18824
subst 18790 18791 18661 18792 18825
= 18308 70
refl 481
law 18828
subst 18827 480 18324 18536 18829
subst 18787 18788 18661 18826 18830
refl 482
law 18832
subst 18786 481 18661 18831 18833
subst 18751 18752 18662 18785 18834
refl 483
law 18836
subst 18750 482 18662 18835 18837
subst 18659 18663 18317 18749 18838
refl 484
law 18840
subst 18658 483 18317 18839 18841
subst 18312 18640 18577 18657 18842
subst 18312 18577 18318 18639 18843
subst 18312 18318 486 18576 18844
gen 18845
gen 18846
gen 18847
mp 490 18306 18848
intro 18849
* 13258 5
* 13868 1
s 18852
= 18851 18853
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
all 18858
imp 18859 89
= 58 446
imp 18861 89
all 18862
spec 14636 193 2693
spec 317 1 2693
mp 317 18864 18865
imp 710 186
imp 14492 18867
spec 17966 17 17967
spec 18868 112 18869
+ 193 5
= 18871 17
spec 499 5 2693
+ 6 17
= 18874 1
+ 51 13
+ 168 5
= 1 18877
= 18877 1
+ 11437 5
= 18880 1
+ 51 18
= 18882 313
refl 2978
law 18884
subst 18883 8 13 16692 18885
+ 11437 1
+ 51 25
= 18887 18888
spec 7207 5 7208
spec 18889 1 18890
subst 18881 2978 18876 18886 18891
= 18877 13
= 168 1
+ 5 51
spec 15873 51 15874
= 1 11442
= 11442 1
s 4618
= 11446 193
refl 18899
law 18901
subst 18900 4618 5 4876 18902
addS 5 0
law 18904
subst 18898 18899 6 18903 18905
refl 18895
law 18907
subst 18897 18895 6 18906 18908
subst 18894 18895 2960 18896 18909
refl 7
law 18911
subst 18893 6 2960 18910 18912
subst 18879 7205 18876 18892 18913
subst 18878 7 18876 18914 18912
+ 313 5
spec 7207 1 7208
spec 7206 5 18917
= 18874 42
= 6 1
+ 1 51
spec 15 1 2693
spec 14 51 18922
= 1 18895
= 18895 1
+ 1 0
s 18926
= 18899 193
add0 1
law 18929
refl 18927
law 18931
subst 18928 18926 1 18930 18932
addS 1 0
law 18934
subst 18925 18927 193 18933 18935
refl 18921
law 18937
subst 18924 18921 193 18936 18938
subst 18920 18921 313 18923 18939
refl 18871
law 18941
subst 18919 193 313 18940 18942
subst 18875 18916 18876 18918 18943
subst 18875 18876 7 18915 18944
subst 18875 7 17 2693 18945
mp 18872 18873 18946
intro 18947
mp 501 18870 18948
mp 1311 18949 2693
mp 4304 18866 18950
* 14790 5
s 18229
= 18952 18953
imp 18954 89
all 18955
imp 18956 89
imp 18957 89
all 18958
imp 18959 89
* 13258 1
* 13257 13257
* 13257 18962
s 18963
= 18961 18964
imp 18965 89
all 18966
= 313 13257
imp 18968 89
all 18969
imp 18970 89
spec 428 458 2693
spec 12247 446 12248
mp 12237 18973 12250
mp 14683 18974 2693
mp 18971 18972 18975
* 638 765
s 18977
* 18978 5
s 18214
= 18979 18980
imp 18981 89
all 18982
imp 18983 89
imp 18984 89
all 18985
imp 18986 89
* 636 14789
* 2848 18988
+ 18989 5
* 14790 18990
= 18991 18953
imp 18992 89
all 18993
imp 18994 89
* 380 13257
* 1510 18996
+ 18997 1
spec 18985 18998 2693
* 13258 18998
* 13868 18997
s 19001
= 19000 19002
spec 18993 18997 2693
= 18991 1
* 13258 18997
+ 19006 18961
* 14790 18989
+ 19008 18952
= 19009 1
+ 19006 18964
* 14789 14789
* 14789 19012
s 19013
+ 19008 19014
= 19015 1
* 591 18997
s 19017
+ 19006 19018
* 13806 18989
s 19020
+ 19008 19021
= 19022 1
+ 13258 591
* 19024 18997
s 19025
+ 14790 13806
* 19027 18989
s 19028
* 1 18989
s 19030
= 19029 19031
= 1 13897
= 13897 1
+ 380 168
* 19035 590
s 19036
+ 636 380
* 19038 597
s 19039
= 19040 1
+ 13257 591
s 19042
= 1 19027
+ 14790 1
+ 14789 1
s 19046
= 19045 19047
spec 11 13257 2693
spec 19048 591 19049
refl 19024
law 19051
subst 19044 19024 19043 19050 19052
= 19040 193
* 19038 1
+ 646 385
= 19055 19056
+ 638 5
* 19058 1
+ 6312 59
= 19059 19060
all 19061
spec 80 380 2693
spec 19062 168 19063
spec 19057 590 19064
refl 19037
law 19066
subst 19054 19036 19042 19065 19067
subst 19041 19043 19024 19053 19068
s 6108
= 13897 19070
s 1531
= 1 19038
addS 380 17
law 19074
refl 19035
law 19076
subst 19073 19035 19072 19075 19077
= 638 193
+ 636 112
= 1 19080
refl 1531
law 19082
subst 19081 1531 127 2693 19083
refl 636
law 19085
subst 19079 127 1531 19084 19086
subst 16662 19072 19035 19078 19087
refl 13868
law 19089
subst 19071 636 19035 19088 19090
subst 19034 19037 19024 19069 19091
subst 19033 13868 19024 19092 19090
refl 19026
law 19094
subst 19032 19024 13868 19093 19095
+ 19006 19017
s 19097
+ 19008 19020
s 19099
= 19100 193
= 1 19028
* 19027 1
* 14790 1
* 13806 1
+ 19104 19105
= 19103 19106
+ 18978 5
* 19108 1
* 18978 1
+ 19110 59
= 19109 19111
all 19112
spec 80 13258 2693
spec 19113 591 19114
spec 19107 18997 19115
refl 19025
law 19117
subst 19102 19025 19097 19116 19118
refl 19098
law 19120
subst 19101 19097 19025 19119 19121
addS 19006 19017
law 19123
subst 19023 19098 19026 19122 19124
subst 19023 19026 19002 19096 19125
+ 19008 193
= 19015 19127
= 1 19020
= 19020 1
* 168 1510
* 590 18996
* 19131 19132
* 597 18988
* 1 19134
= 19135 19013
* 380 2848
= 1 19137
= 19137 1
* 380 278
* 636 13020
= 19141 646
refl 19140
law 19143
subst 19142 278 590 2693 19144
+ 18664 2881
+ 5051 19146
+ 5 19147
= 1 19141
= 19141 1
+ 5 5051
* 2736 19151
* 2773 2769
= 19153 1
+ 19151 19146
+ 2769 1
+ 17 10455
= 19156 19157
spec 3544 5051 3545
spec 19158 19146 19159
* 51 19151
* 112 19151
+ 19161 19162
* 51 2769
* 127 2769
+ 19164 19165
= 19166 1
+ 19151 19162
+ 2769 19165
= 19169 19156
= 19165 1
+ 2881 18664
= 3539 3565
spec 15 2881 2693
spec 19173 18664 19174
* 112 5051
+ 148 19176
* 127 2768
+ 146 19178
= 19179 1
+ 2881 19176
+ 3536 19178
= 19182 3539
= 19178 1
* 5 430
* 17 2930
= 19186 70
refl 19185
law 19188
subst 19187 430 2768 2936 19189
* 2881 17
* 3536 1
* 17 2792
= 19192 19193
spec 5076 112 5077
spec 19194 17 19195
* 148 17
* 146 112
= 19198 2890
refl 19197
law 19200
subst 19199 148 2881 17735 19201
= 1 19198
* 146 1
* 127 70
= 19204 19205
spec 8624 5 8625
spec 19206 17 19207
subst 19203 19197 19176 19208 19201
subst 19184 19197 19191 19202 19209
subst 19184 19191 19185 19196 19210
subst 19184 19185 18664 19190 19211
refl 19181
law 19213
subst 19183 19176 18664 19212 19214
+ 1 19178
= 19179 19216
refl 19177
law 19218
subst 19217 148 2881 17735 19219
subst 19180 19181 19172 19215 19220
* 127 25
+ 146 2792
= 19222 19223
* 446 8
+ 5080 8675
= 19225 19226
all 19227
spec 74 112 2693
spec 19228 5 19229
spec 19224 5051 19230
subst 19171 19177 19172 19221 19231
subst 19171 19172 19146 19175 19232
refl 19168
law 19234
subst 19170 19162 19146 19233 19235
+ 1 19165
= 19166 19237
= 19164 1
* 51 5051
+ 244 19240
+ 2918 17780
= 19242 1
+ 5 19240
+ 17 17780
= 19245 25
spec 56 5051 2693
refl 19244
law 19248
subst 19246 19240 5051 19247 19249
+ 1 17780
= 19242 19251
refl 19241
law 19253
subst 19252 244 5 8953 19254
subst 19243 19244 19151 19250 19255
spec 17800 5051 17801
subst 19239 19241 19151 19256 19257
refl 19163
law 19259
subst 19238 19161 19151 19258 19260
subst 19167 19168 19155 19236 19261
spec 17891 19151 17892
subst 19154 19163 19155 19262 19263
subst 19154 19155 19148 19160 19264
* 2736 278
* 2773 13020
= 19267 17889
= 13020 1
* 11437 5
* 2736 17
= 19271 1
+ 244 69
+ 2918 430
= 19274 1
+ 5 69
+ 17 430
= 19277 25
refl 19276
law 19279
subst 19278 69 5051 5106 19280
= 19274 18689
refl 19273
law 19283
subst 19282 244 5 8953 19284
subst 19275 19276 19151 19281 19285
= 17870 17873
spec 2964 17 2965
spec 19287 5 19288
subst 19272 19273 19151 19286 19289
= 13020 2876
refl 278
law 19292
subst 19291 168 11437 11459 19293
subst 19269 19270 19151 19290 19294
refl 19266
law 19296
subst 19268 278 19151 19295 19297
* 1 13020
= 19141 19299
subst 19300 380 2736 2760 19144
subst 19150 19266 19152 19298 19301
subst 19150 19152 19148 19265 19302
subst 19149 19140 19148 19303 19144
* 11437 3534
* 2736 3537
= 19306 1
+ 5051 18664
+ 3534 19308
+ 2768 18759
+ 3537 19310
= 19311 1
+ 2881 19308
+ 5 19313
+ 3536 19310
+ 17 19315
= 19316 25
= 19315 1
+ 5051 19172
+ 3536 18759
+ 2768 19320
= 19321 10455
refl 19319
law 19323
subst 19322 19172 19146 19175 19324
+ 3536 10455
+ 2768 3539
= 19326 19327
+ 8129 8
+ 8129 1
+ 5 19330
= 19329 19331
all 19332
spec 34 2881 2693
spec 19333 5051 19334
spec 19328 18664 19335
subst 19318 19319 19147 19325 19336
refl 19314
law 19338
subst 19317 19313 19147 19337 19339
spec 3541 19308 3546
subst 19312 19314 19148 19340 19341
* 51 3534
* 17 3534
+ 19343 19344
* 51 3537
* 112 3537
+ 19346 19347
= 19348 1
+ 3534 19344
+ 3537 19347
= 19351 3538
= 19347 1
+ 69 18795
* 112 3536
+ 430 19355
= 19356 1
+ 5051 18795
+ 2768 19355
= 19359 10455
= 19355 1
* 5051 112
spec 5115 112 5116
* 430 127
= 19364 2933
refl 18805
law 19366
subst 19365 69 5051 5106 19367
= 1 19364
spec 10470 112 10471
subst 19369 18805 18795 19370 19367
subst 19361 18805 19362 19368 19371
subst 19361 19362 18664 19363 19372
refl 19358
law 19374
subst 19360 18795 18664 19373 19375
+ 1 19355
= 19356 19377
refl 19354
law 19379
subst 19378 69 5051 5106 19380
subst 19357 19358 19308 19376 19381
* 112 25
+ 430 335
= 19383 19384
spec 2795 5 2796
spec 19385 2881 19386
subst 19353 19354 19308 19382 19387
refl 19350
law 19389
subst 19352 19344 19308 19388 19390
+ 1 19347
= 19348 19392
= 19346 1
+ 244 18468
* 51 3536
+ 2918 19396
= 19397 1
+ 5 18468
+ 17 19396
= 19400 25
spec 56 2881 2693
refl 19399
law 19403
subst 19401 18468 2881 19402 19404
+ 1 19396
= 19397 19406
refl 19395
law 19408
subst 19407 244 5 8953 19409
subst 19398 19399 3534 19405 19410
spec 17800 2881 17801
subst 19394 19395 3534 19411 19412
refl 19345
law 19414
subst 19393 19343 3534 19413 19415
subst 19349 19350 19309 19391 19416
spec 19287 3534 19288
subst 19307 19345 19309 19417 19418
subst 19307 19309 19148 19342 19419
* 11437 1510
* 2736 2848
= 19422 17870
= 2848 1
* 2736 5
* 2773 17
= 19426 1
+ 244 148
+ 2918 146
= 19429 1
+ 5 148
+ 17 146
= 19432 25
refl 19431
law 19434
subst 19433 148 2881 17735 19435
+ 1 146
= 19429 19437
refl 19428
law 19439
subst 19438 244 5 8953 19440
subst 19430 19431 3534 19436 19441
spec 17891 5 17892
subst 19427 19428 3534 19442 19443
= 2848 2876
refl 1510
law 19446
subst 19445 380 2736 2760 19447
subst 19424 19425 3534 19444 19448
refl 19421
law 19450
subst 19423 1510 3534 19449 19451
* 1 2848
= 19137 19453
refl 19131
law 19455
subst 19454 168 11437 11459 19456
subst 19139 19421 19305 19452 19457
subst 19139 19305 19148 19420 19458
subst 19139 19148 19140 19304 19459
subst 19139 19140 13257 19145 19460
subst 19138 19131 13257 19461 19456
* 14789 1
= 19463 19013
= 1 19134
= 19134 1
* 590 380
* 19467 13257
* 597 636
* 19469 14789
* 1 14789
= 19470 19471
spec 6122 380 6123
refl 19468
law 19474
subst 19472 19467 13257 19473 19475
= 1 19470
* 19469 1
* 597 646
= 19478 19479
spec 6153 380 6154
spec 19480 13257 19481
subst 19477 19468 19132 19482 19475
subst 19466 19468 18962 19476 19483
refl 19132
law 19485
subst 19465 19132 18962 19484 19486
refl 18963
law 19488
subst 19464 18962 19132 19487 19489
subst 19136 13257 19131 19462 19490
* 2848 1
* 13806 19492
* 19137 5033
= 19493 19494
* 13852 59
* 643 9168
= 19496 19497
all 19498
* 7480 59
* 952 70
= 19500 19501
all 19502
all 19503
spec 436 168 2693
spec 19504 590 19505
spec 19499 1510 19506
spec 19495 18996 19507
subst 19130 19133 18963 19491 19508
refl 19017
law 19510
subst 19129 19017 18963 19509 19511
refl 19011
law 19513
subst 19128 18963 19017 19512 19514
subst 19016 19019 19002 19126 19515
+ 19008 1
= 19009 19517
refl 19007
law 19519
subst 19518 18961 18964 2693 19520
subst 19010 19011 19002 19516 19521
+ 18989 1
* 14790 19523
+ 19008 19104
= 19524 19525
* 18978 8
+ 18979 19110
= 19527 19528
all 19529
spec 74 13258 2693
spec 19530 18997 19531
spec 19526 1 19532
subst 19005 19007 19002 19522 19533
mp 19003 19004 19534
intro 19535
mp 18995 18999 19536
intro 19537
mp 18987 2693 19538
intro 19539
gen 19540
mp 18967 18976 19541
intro 19542
dne 19543
mp 18960 2693 19544
intro 19545
gen 19546
mp 18863 18951 19547
intro 19548
dne 19549
mp 18860 2693 19550
intro 19551
gen 19552
mp 233 2693 19553
intro 19554
dne 19555
intro 19556
intro 19557
intro 19558
intro 19559
gen 19560
gen 19561
gen 19562
gen 19563
mp 479 18850 19564
intro 19565
* 2930 69
= 19567 1
* 112 83
* 112 69
* 127 19570
= 19571 1
* 112 8857
* 146 148
= 1 19574
spec 19206 70 19207
refl 432
law 19577
subst 19575 432 19573 19576 19578
= 19571 2792
= 19570 1
* 17 148
= 1 19582
= 19582 1
= 19582 70
refl 8857
law 19586
subst 19585 70 2876 2893 19587
subst 19584 18793 18660 18814 19588
subst 19583 8857 18660 19589 19587
* 17 64
= 19176 1
* 1 69
= 19185 59
refl 19593
law 19595
subst 19594 69 5051 5106 19596
* 2876 5
spec 18415 5 18416
* 70 5
= 19197 2876
refl 19600
law 19602
subst 19601 70 2876 2893 19603
= 1 19197
spec 5075 5 18425
subst 19605 19600 19591 19606 19603
subst 19592 19600 19598 19604 19607
subst 19592 19598 19593 19599 19608
subst 19592 19593 18660 19597 19609
= 19570 335
refl 83
law 19612
subst 19611 59 64 8903 19613
subst 19581 19591 18660 19610 19614
subst 19581 18660 8857 19590 19615
refl 19569
law 19617
subst 19580 83 8857 19616 19618
subst 19572 19573 432 19579 19619
spec 17711 59 17712
subst 19568 19569 432 19620 19621
gen 19622
gen 19623
gen 19624
gen 19625
mp 437 19566 19626
intro 19627
spec 419 1 2693
mp 326 19629 2693
* 17 18313
s 19631
= 979 19632
imp 19633 89
all 19634
imp 19635 89
s 59
* 6 19637
= 19638 423
spec 19634 19637 2693
s 64
* 193 19641
* 1 1
* 1 19643
s 19644
= 19642 19645
subst 3710 5 193 2693 3741
* 6 5
s 19648
* 13494 19649
= 19650 1
+ 19643 19644
+ 19643 19652
+ 19643 19653
+ 1 19654
+ 1 19655
+ 1 19656
+ 51 19657
+ 51 19658
* 193 193
* 193 19660
s 19661
* 6 6
* 6 19663
s 19664
= 1 19665
= 19665 1
+ 19658 51
+ 421 422
+ 421 19669
+ 421 19670
+ 5 19671
+ 5 19672
+ 5 19673
+ 51 19674
+ 19675 51
= 19676 1
+ 19657 51
+ 51 19678
+ 19674 51
+ 51 19680
= 19681 313
= 19680 1
+ 51 19656
+ 1 19684
spec 2979 19656 2981
+ 19656 51
+ 1 19687
+ 19673 51
+ 5 19689
= 19690 8
= 19689 1
+ 51 19655
+ 1 19693
spec 2979 19655 2981
+ 19655 51
+ 1 19696
+ 19672 51
+ 5 19698
= 19699 8
= 19698 1
+ 51 19654
+ 1 19702
spec 2979 19654 2981
+ 19654 51
+ 1 19705
+ 19671 51
+ 5 19707
= 19708 8
= 19707 1
+ 51 19653
+ 19643 19711
+ 421 313
+ 421 1
+ 51 19714
= 19713 19715
+ 18313 8
+ 18313 1
+ 5 19718
= 19717 19719
all 19720
spec 34 19643 2693
spec 19721 51 19722
spec 19716 19653 19723
+ 19653 51
+ 19643 19725
+ 19670 51
+ 421 19727
= 19728 19714
= 19727 1
+ 51 19652
+ 19643 19731
spec 19716 19652 19723
+ 19652 51
+ 19643 19734
+ 19669 51
+ 421 19736
= 19737 19714
= 19736 1
+ 51 19644
+ 19643 19740
spec 19716 19644 19723
+ 19644 51
+ 19643 19743
+ 422 51
+ 421 19745
= 19746 19714
+ 422 1
+ 1 422
= 19748 19749
spec 15 19644 2693
spec 19750 51 19751
refl 19744
law 19753
subst 19747 19743 19740 19752 19754
+ 19669 1
+ 421 19748
= 19756 19757
+ 18313 5
+ 19759 1
= 19760 19717
all 19761
spec 23 19643 2693
spec 19762 19644 19763
spec 19758 51 19764
subst 19739 19744 19741 19755 19765
subst 19739 19741 19731 19742 19766
refl 19735
law 19768
subst 19738 19734 19731 19767 19769
+ 19670 1
+ 421 19756
= 19771 19772
spec 19762 19652 19763
spec 19773 51 19774
subst 19730 19735 19732 19770 19775
subst 19730 19732 19711 19733 19776
refl 19726
law 19778
subst 19729 19725 19711 19777 19779
+ 19671 1
+ 421 19771
= 19781 19782
spec 19762 19653 19763
spec 19783 51 19784
subst 19710 19726 19712 19780 19785
subst 19710 19712 19702 19724 19786
refl 19706
law 19788
subst 19709 19705 19702 19787 19789
+ 19672 1
+ 5 19781
= 19791 19792
spec 22 19654 2991
spec 19793 51 19794
subst 19701 19706 19703 19790 19795
subst 19701 19703 19693 19704 19796
refl 19697
law 19798
subst 19700 19696 19693 19797 19799
+ 19673 1
+ 5 19791
= 19801 19802
spec 22 19655 2991
spec 19803 51 19804
subst 19692 19697 19694 19800 19805
subst 19692 19694 19684 19695 19806
refl 19688
law 19808
subst 19691 19687 19684 19807 19809
+ 19674 1
+ 5 19801
= 19811 19812
spec 22 19656 2991
spec 19813 51 19814
subst 19683 19688 19685 19810 19815
subst 19683 19685 19658 19686 19816
refl 19679
law 19818
subst 19682 19678 19658 19817 19819
+ 19675 1
+ 51 19811
= 19821 19822
spec 7207 19657 7208
spec 19823 51 19824
subst 19677 19679 19659 19820 19825
s 19658
= 1 19676
+ 19658 0
s 19829
+ 19675 0
s 19831
= 19832 193
add0 19658
law 19834
refl 19830
law 19836
subst 19833 19829 19658 19835 19837
addS 19658 0
law 19839
subst 19677 19830 19827 19838 19840
refl 19668
law 19842
subst 19828 19668 19827 19841 19843
= 19665 193
= 19664 1
+ 1 19643
+ 1 19847
+ 51 19848
* 313 19849
+ 5 421
+ 5 19851
+ 51 19852
* 2960 19853
= 19854 1
+ 1 19653
+ 19849 19856
+ 5 19670
+ 19853 19858
= 19859 1
+ 19848 19856
+ 51 19861
+ 19852 19858
+ 51 19863
= 19864 313
= 19863 1
+ 19847 19856
+ 1 19867
+ 19851 19858
+ 5 19869
= 19870 8
= 19869 1
+ 19643 19856
+ 1 19873
+ 421 19858
+ 5 19875
= 19876 8
+ 421 8
+ 5 19714
= 19878 19879
spec 19721 1 19722
spec 19880 19653 19881
refl 19874
law 19883
subst 19877 19873 19655 19882 19884
+ 19851 1
= 19886 19879
spec 22 19643 2991
spec 19887 19856 19888
subst 19872 19874 19656 19885 19889
refl 19868
law 19891
subst 19871 19867 19656 19890 19892
+ 19852 1
+ 5 19886
= 19894 19895
spec 22 19847 2991
spec 19896 19856 19897
subst 19866 19868 19657 19893 19898
refl 19862
law 19900
subst 19865 19861 19657 19899 19901
+ 19853 1
+ 51 19894
= 19903 19904
spec 7207 19848 7208
spec 19905 19856 19906
subst 19860 19862 19658 19902 19907
* 51 19849
* 1 19849
+ 19909 19910
* 51 19853
* 5 19853
+ 19912 19913
= 19914 1
+ 19849 19910
+ 19853 19913
= 19917 19903
= 19913 1
* 1 19848
+ 52 19920
* 5 19852
+ 3562 19922
= 19923 1
+ 1 19920
+ 5 19922
= 19926 8
= 19922 1
* 1 19847
+ 19643 19929
* 5 19851
+ 421 19931
= 19932 19714
* 5 8
+ 421 59
= 19934 19935
spec 73 1 16557
spec 19936 19643 19937
refl 19930
law 19939
subst 19933 19929 19652 19938 19940
spec 19936 19847 19937
subst 19928 19930 19653 19941 19942
refl 19925
law 19944
subst 19927 19920 19653 19943 19945
+ 1 19922
= 19923 19947
refl 19921
law 19949
subst 19948 52 1 4883 19950
subst 19924 19925 19856 19946 19951
spec 16571 19848 16572
subst 19919 19921 19856 19952 19953
refl 19916
law 19955
subst 19918 19910 19856 19954 19956
+ 1 19913
= 19914 19958
= 19912 1
* 51 19848
+ 18465 19961
* 51 19852
+ 18465 19963
= 19964 1
+ 51 19961
+ 51 19963
= 19967 313
= 19963 1
* 51 19847
+ 55 19970
* 51 19851
+ 244 19972
= 19973 1
+ 1 19970
+ 5 19972
= 19976 8
= 19972 1
* 51 19643
+ 55 19979
* 51 421
+ 244 19981
= 19982 1
+ 1 19979
+ 5 19981
= 19985 8
spec 56 19643 2693
refl 19984
law 19988
subst 19986 19979 19643 19987 19989
+ 1 19981
= 19982 19991
refl 19980
law 19993
subst 19992 55 1 9329 19994
subst 19983 19984 19847 19990 19995
spec 8792 1 8793
spec 8791 19643 19997
subst 19978 19980 19847 19996 19998
refl 19975
law 20000
subst 19977 19970 19847 19999 20001
+ 1 19972
= 19973 20003
refl 19971
law 20005
subst 20004 55 1 9329 20006
subst 19974 19975 19848 20002 20007
spec 8791 19847 19997
subst 19969 19971 19848 20008 20009
refl 19966
law 20011
subst 19968 19961 19848 20010 20012
+ 1 19963
= 19964 20014
refl 19962
law 20016
subst 20015 18465 51 18480 20017
subst 19965 19966 19849 20013 20018
spec 18487 19848 18488
subst 19960 19962 19849 20019 20020
refl 19911
law 20022
subst 19959 19909 19849 20021 20023
subst 19915 19916 19857 19957 20024
spec 2964 1 2965
spec 2963 19849 20026
subst 19855 19911 19857 20025 20027
subst 19855 19857 19658 19908 20028
* 313 19660
* 2960 19663
= 20031 2961
= 19663 1
* 313 313
* 2960 2960
= 20035 1
+ 313 19847
spec 7206 19847 18917
* 1 313
+ 18485 20039
* 51 2960
* 5 2960
+ 20041 20042
= 20043 1
+ 313 20039
+ 2960 20042
= 20046 7205
= 20042 1
+ 52 19643
+ 3562 421
+ 1 421
= 20050 20051
refl 20049
law 20053
subst 20052 52 1 4883 20054
spec 16571 1 16572
subst 20048 20049 19847 20055 20056
refl 20045
law 20058
subst 20047 20039 19847 20057 20059
+ 1 20042
= 20043 20061
= 20041 1
+ 18465 244
= 20064 1
+ 51 55
+ 51 244
= 20067 313
refl 20066
law 20069
subst 20068 55 1 9329 20070
+ 1 244
= 20064 20072
refl 18486
law 20074
subst 20073 18465 51 18480 20075
subst 20065 20066 313 20071 20076
spec 18487 1 18488
subst 20063 18486 313 20077 20078
refl 20040
law 20080
subst 20062 18485 313 20079 20081
subst 20044 20045 20037 20060 20082
spec 2963 313 20026
subst 20036 20040 20037 20083 20084
subst 20036 20037 19849 20038 20085
* 313 193
* 2960 6
= 20088 2961
refl 20087
law 20090
subst 20089 193 313 18940 20091
* 1 6
= 19663 20093
refl 19660
law 20095
subst 20094 193 313 18940 20096
subst 20033 20087 20034 20092 20097
subst 20033 20034 19849 20086 20098
refl 20030
law 20100
subst 20032 19660 19849 20099 20101
* 1 19663
= 19664 20103
refl 19661
law 20105
subst 20104 193 313 18940 20106
subst 19846 20030 19850 20102 20107
subst 19846 19850 19658 20029 20108
refl 19662
law 20110
subst 19845 19661 19658 20109 20111
subst 19667 19827 19668 19844 20112
subst 19667 19668 19659 19826 20113
subst 19666 19662 19659 20114 20111
+ 51 313
+ 51 19847
* 20116 20117
+ 51 2960
+ 51 19851
* 20119 20120
= 20121 1
+ 1 19856
+ 51 20123
+ 20117 20124
+ 5 19858
+ 51 20126
+ 20120 20127
= 20128 1
+ 19847 20124
+ 51 20130
+ 19851 20127
+ 51 20132
= 20133 313
= 20132 1
+ 19643 20124
+ 1 20136
+ 421 20127
+ 5 20138
= 20139 8
= 20138 1
+ 19643 20123
+ 51 20142
+ 421 20126
+ 51 20144
= 20145 313
= 20144 1
spec 19880 19856 19881
subst 20147 19874 19656 19885 20148
refl 20143
law 20150
subst 20146 20142 19656 20149 20151
spec 19716 20123 19723
subst 20141 20143 19684 20152 20153
refl 20137
law 20155
subst 20140 20136 19684 20154 20156
spec 19887 20124 19888
subst 20135 20137 19685 20157 20158
subst 20135 19685 19658 19686 20159
refl 20131
law 20161
subst 20134 20130 19658 20160 20162
+ 20120 1
+ 51 19886
= 20164 20165
spec 7207 19847 7208
spec 20166 20124 20167
subst 20129 20131 19659 20163 20168
* 51 20117
* 313 20117
+ 20170 20171
* 51 20120
* 2960 20120
+ 20173 20174
= 20175 1
+ 20117 20171
+ 20120 20174
= 20178 20164
= 20174 1
+ 1 19652
+ 20117 20181
+ 5 19669
+ 20120 20183
= 20184 1
+ 19847 20181
+ 51 20186
+ 19851 20183
+ 51 20188
= 20189 313
= 20188 1
+ 19643 20181
+ 1 20192
+ 421 20183
+ 5 20194
= 20195 8
spec 19880 19652 19881
refl 20193
law 20198
subst 20196 20192 19856 20197 20199
spec 19887 20181 19888
subst 20191 20193 20123 20200 20201
refl 20187
law 20203
subst 20190 20186 20123 20202 20204
spec 20166 20181 20167
subst 20185 20187 20124 20205 20206
* 1 20117
+ 20170 20208
* 5 20120
+ 20173 20210
= 20211 1
+ 20117 20208
+ 20120 20210
= 20214 20164
= 20210 1
+ 52 19929
+ 3562 19931
= 20218 1
+ 1 19929
+ 5 19931
= 20221 8
refl 20220
law 20223
subst 20222 19929 19652 19938 20224
+ 1 19931
= 20218 20226
refl 20217
law 20228
subst 20227 52 1 4883 20229
subst 20219 20220 20181 20225 20230
spec 16571 19847 16572
subst 20216 20217 20181 20231 20232
refl 20213
law 20234
subst 20215 20208 20181 20233 20235
+ 1 20210
= 20211 20237
= 20173 1
+ 18465 19970
+ 18465 19972
= 20241 1
+ 51 19970
+ 51 19972
= 20244 313
refl 20243
law 20246
subst 20245 19970 19847 19999 20247
= 20241 20003
refl 20240
law 20250
subst 20249 18465 51 18480 20251
subst 20242 20243 20117 20248 20252
spec 18487 19847 18488
subst 20239 20240 20117 20253 20254
refl 20209
law 20256
subst 20238 20170 20117 20255 20257
subst 20212 20213 20182 20236 20258
spec 2963 20117 20026
subst 20180 20209 20182 20259 20260
subst 20180 20182 20124 20207 20261
refl 20177
law 20263
subst 20179 20171 20124 20262 20264
+ 1 20174
= 20175 20266
refl 20172
law 20268
subst 20267 20170 20117 20255 20269
subst 20176 20177 20125 20265 20270
* 20119 1
+ 55 2961
= 20272 20273
spec 2964 313 2965
spec 20274 20117 20275
subst 20122 20172 20125 20271 20276
subst 20122 20125 19659 20169 20277
* 193 1
s 20279
* 20116 20280
* 20119 19649
= 20282 20272
= 19649 1
+ 19847 51
+ 19851 51
= 20286 1
+ 51 19643
+ 1 20288
spec 2979 19643 2981
+ 19643 51
+ 1 20291
+ 421 51
+ 5 20293
= 20294 8
= 19714 20051
spec 15 19643 2693
spec 20296 51 20297
refl 20292
law 20299
subst 20295 20291 20288 20298 20300
spec 19887 51 19888
subst 20287 20292 20289 20301 20302
subst 20287 20289 20117 20290 20303
s 19847
= 1 20286
+ 19847 0
s 20307
+ 19851 0
s 20309
= 20310 193
add0 19847
law 20312
refl 20308
law 20314
subst 20311 20307 19847 20313 20315
addS 19847 0
law 20317
subst 20287 20308 20305 20316 20318
refl 20285
law 20320
subst 20306 20285 20305 20319 20321
= 19649 193
= 19648 1
* 313 1
* 2960 5
= 20326 1
+ 55 19643
+ 244 421
= 20329 20051
refl 20328
law 20331
subst 20330 55 1 9329 20332
spec 2963 1 20026
subst 20327 20328 19847 20333 20334
= 19648 64
refl 20279
law 20337
subst 20336 193 313 18940 20338
subst 20324 20325 19847 20335 20339
refl 20280
law 20341
subst 20323 20279 19847 20340 20342
subst 20284 20305 20285 20322 20343
subst 20284 20285 20117 20304 20344
refl 20281
law 20346
subst 20283 20280 20117 20345 20347
* 1 19649
= 19650 20349
s 193
= 13494 1
+ 313 51
+ 2960 51
= 20354 1
+ 51 18921
+ 51 18895
= 20357 313
refl 20356
law 20359
subst 20358 18921 313 18923 20360
spec 7206 51 18917
subst 20355 20356 20116 20361 20362
s 313
= 1 20354
+ 313 0
s 20366
+ 2960 0
s 20368
= 20369 193
add0 313
law 20371
refl 20367
law 20373
subst 20370 20366 313 20372 20374
addS 313 0
law 20376
subst 20355 20367 20364 20375 20377
refl 20353
law 20379
subst 20365 20353 20364 20378 20380
= 13494 193
refl 20351
law 20383
subst 20382 193 313 18940 20384
subst 20352 20364 20353 20381 20385
subst 20352 20353 20116 20363 20386
* 20351 20280
refl 20388
law 20389
subst 20350 20351 20116 20387 20390
subst 19651 20281 20118 20348 20391
subst 19651 20118 19659 20278 20392
subst 19651 19659 19662 20115 20393
subst 19646 193 5 19647 20394
mp 19639 19640 20395
intro 20396
mp 19636 2693 20397
intro 20398
gen 20399
mp 196 19630 20400
intro 20401
dne 20402
intro 20403
gen 20404
mp 429 19628 20405
intro 20406
spec 198 1 2693
spec 4940 1 4941
mp 326 20409 2693
subst 4334 1 0 2693 4387
mp 4938 20410 20411
intro 20412
mp 192 20408 20413
intro 20414
gen 20415
mp 420 20407 20416
intro 20417
imp 407 89
all 20419
= 15176 17
imp 20421 89
all 20422
imp 20423 89
imp 20424 89
imp 691 20425
imp 20426 89
imp 20427 89
all 20428
imp 20429 89
* 193 5
spec 397 20431 2693
spec 20430 17 20432
imp 699 89
all 20434
imp 20435 89
spec 20434 1 2693
imp 15183 699
* 459 1
+ 20439 5
= 20440 590
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
imp 12985 20445
imp 20446 89
imp 20447 12994
all 20448
= 400 597
imp 20450 89
all 20451
imp 20452 89
imp 20453 89
imp 268 20454
imp 20455 89
= 597 270
imp 20457 89
all 20458
imp 20459 89
imp 20460 89
imp 268 20461
imp 20462 89
imp 20456 20463
all 20464
all 20465
spec 411 112 2693
spec 20466 17 20467
spec 20449 5 20468
spec 20438 1 20469
mp 407 20470 2693
mp 277 20437 20471
intro 20472
mp 20436 2693 20473
intro 20474
gen 20475
mp 20420 20433 20476
intro 20477
dne 20478
gen 20479
gen 20480
gen 20481
mp 418 20418 20482
intro 20483
mp 406 2693 15322
intro 20485
dne 20486
mp 268 2693 20487
mp 404 2693 2693
intro 20489
intro 20490
mp 406 2693 20491
intro 20492
dne 20493
spec 542 1 2693
= 1 15335
subst 20496 400 127 2693 15343
subst 11746 400 270 15344 20497
mp 271 20495 20498
intro 20499
mp 544 2693 20500
intro 20501
gen 20502
mp 403 20494 20503
intro 20504
dne 20505
mp 274 20488 20506
intro 20507
intro 20508
gen 20509
gen 20510
gen 20511
gen 20512
mp 412 20484 20513
intro 20514
= 386 168
imp 20516 89
all 20517
imp 20518 89
imp 20519 89
imp 384 20520
imp 20521 89
imp 20522 89
all 20523
imp 20524 89
imp 396 20525
all 20526
= 7 168
imp 20528 89
all 20529
imp 20530 89
+ 979 5
= 20532 0
imp 20533 89
all 20534
imp 20535 89
imp 20536 89
imp 20531 20537
imp 20538 89
imp 20539 89
all 20540
imp 20541 89
ind 396
+ 58 0
= 20544 0
imp 20545 89
all 20546
imp 20547 89
imp 20548 89
imp 317 20549
imp 20550 89
spec 20540 0 2693
mp 317 2693 18865
* 193 0
+ 20554 0
= 20555 0
spec 20546 0 2693
* 6 0
+ 20558 0
= 20559 1
mul0 193
law 20561
add0 20554
law 20563
subst 20560 20554 0 20562 20564
mp 20556 20557 20565
intro 20566
mp 20548 20553 20567
intro 20568
mp 20551 20552 20569
intro 20570
mp 20542 20543 20571
+ 646 5
= 20573 380
imp 20574 89
all 20575
imp 20576 89
imp 20577 89
imp 4377 20578
imp 20579 89
imp 20580 89
all 20581
imp 20582 89
mp 390 2693 2693
intro 20584
intro 20585
mp 392 2693 20586
intro 20587
dne 20588
+ 6312 5
= 20590 636
imp 20591 89
all 20592
imp 20593 89
imp 20594 89
imp 18072 20595
imp 20596 89
imp 20597 89
all 20598
imp 20599 89
= 6 380
imp 20601 89
= 13197 636
imp 20603 89
all 20604
imp 20605 89
+ 646 168
= 20607 380
imp 20608 89
all 20609
imp 20610 89
imp 20611 89
imp 20606 20612
imp 20613 89
spec 20598 6 2693
imp 18894 89
= 13202 5
imp 20617 89
all 20618
imp 20619 89
imp 20616 20620
imp 4559 20621
spec 210 6 2693
spec 20622 380 20623
mp 14509 20624 2693
mp 20602 20625 2693
mp 20606 2693 20626
+ 385 6
= 20628 168
spec 20609 1 2693
+ 643 168
= 20631 1
s 386
s 15365
= 20634 193
refl 20633
law 20636
subst 20635 386 17 2693 20637
addS 385 5
law 20639
subst 20632 20633 168 20638 20640
mp 20629 20630 20641
intro 20642
mp 20611 20627 20643
intro 20644
mp 20614 20615 20645
intro 20646
mp 20600 2693 20647
intro 20648
+ 646 0
= 20650 380
imp 20651 89
all 20652
imp 20653 89
imp 20654 89
imp 12241 20655
imp 20656 89
spec 20598 0 2693
spec 317 112 2693
mp 12241 2693 20659
* 380 193
+ 20661 0
= 20662 168
spec 20652 193 2693
+ 15776 0
= 20665 1
+ 385 380
= 15621 1
+ 64 1
+ 64 168
= 20669 20670
= 1 168
refl 6
law 20673
subst 20672 6 380 2693 20674
subst 2737 380 6 20675 2762
+ 58 6
refl 20677
law 20678
subst 20671 6 380 20676 20679
subst 20668 20628 168 20641 20680
mulS 380 1
law 20682
add0 20661
law 20684
subst 20666 20661 20667 20683 20685
subst 20666 20667 168 20681 20686
mp 20663 20664 20687
intro 20688
mp 20654 20660 20689
intro 20690
mp 20657 20658 20691
intro 20692
mp 20600 2693 20693
intro 20694
mp 20602 20649 20695
intro 20696
dne 20697
mp 20600 2693 20698
intro 20699
gen 20700
mp 389 20589 20701
intro 20702
dne 20703
intro 20704
mp 392 2693 15512
intro 20706
dne 20707
mp 384 20705 20708
mp 20583 2693 20709
intro 20710
gen 20711
mp 395 2693 20712
intro 20713
dne 20714
intro 20715
gen 20716
mp 20527 20572 20717
gen 20718
mp 398 20515 20719
intro 20720
= 8 380
imp 20722 89
all 20723
imp 20724 89
imp 20725 365
imp 326 20726
all 20727
imp 20728 369
imp 20729 89
imp 20730 89
imp 326 20731
imp 20732 89
imp 20733 89
all 20734
imp 20735 89
imp 377 20736
all 20737
imp 216 89
all 20739
imp 20740 89
imp 20741 365
imp 326 20742
all 20743
imp 20744 200
imp 20745 89
imp 20746 89
imp 326 20747
imp 20748 89
imp 20749 89
all 20750
imp 20751 89
ind 377
= 59 168
imp 20754 89
all 20755
imp 20756 89
imp 20741 20757
imp 326 20758
all 20759
imp 102 89
imp 20760 20761
imp 20762 89
imp 20763 89
imp 317 20764
imp 20765 89
spec 20750 193 2693
= 313 0
imp 20768 89
all 20769
imp 20770 89
spec 181 0 2693
imp 108 326
imp 322 20773
all 20774
spec 125 51 2693
spec 20775 1 20776
spec 20774 0 20777
mp 326 20778 2693
mp 20741 20779 2693
mp 20771 20772 20780
intro 20781
dne 20782
intro 20783
intro 20784
gen 20785
mp 20760 2693 20786
mp 102 20787 15158
intro 20788
mp 20763 20553 20789
intro 20790
mp 20766 20767 20791
intro 20792
mp 20752 20753 20793
= 8 636
imp 20795 89
all 20796
imp 20797 89
imp 20798 365
imp 326 20799
all 20800
imp 710 89
imp 20801 20802
imp 20803 89
imp 20804 89
imp 326 20805
imp 20806 89
imp 20807 89
all 20808
imp 20809 89
* 5 168
= 313 20811
imp 20812 89
all 20813
imp 20814 89
= 59 2093
imp 20816 89
all 20817
imp 20818 89
imp 20725 20819
imp 326 20820
all 20821
= 113 20811
imp 20823 89
all 20824
imp 20825 89
imp 20826 89
imp 20822 20827
imp 20828 89
imp 20829 89
imp 20815 20830
imp 20831 89
spec 20808 20093 2693
= 313 168
imp 20834 89
all 20835
imp 20836 89
spec 333 1 2693
spec 332 6 20838
mp 326 20839 2693
spec 317 5 2693
mp 20837 20840 20841
mp 20815 2693 20842
imp 20672 89
= 70 112
imp 20845 89
all 20846
imp 20847 89
= 70 148
imp 20849 89
all 20850
imp 20851 89
imp 20848 20852
spec 346 1 2693
spec 345 5 20854
spec 20853 168 20855
imp 445 494
imp 326 20857
spec 20858 1 2693
mp 326 20859 2693
spec 348 17 18195
spec 209 168 18193
mp 20725 20862 2693
mp 20844 20863 2693
mp 384 20861 20864
mp 361 20860 20865
mp 365 20856 20866
mp 20819 2693 20867
intro 20868
= 64 20811
spec 20817 5 2693
= 2876 2093
subst 4334 1 168 2693 4387
= 385 11389
spec 66 168 2693
spec 20874 5 20875
subst 20872 168 1 20873 20876
mp 20870 20871 20877
intro 20878
mp 20819 2693 20879
intro 20880
mp 20844 20869 20881
intro 20882
dne 20883
intro 20884
intro 20885
gen 20886
mp 20822 2693 20887
= 8 20811
imp 20889 89
all 20890
imp 20891 89
spec 14302 1 14303
spec 16010 20093 20893
mp 121 20894 2693
spec 356 1 2693
spec 355 6 20896
mp 20837 20897 20841
mp 20892 20895 20898
mp 20826 20888 20899
intro 20900
mp 20829 20843 20901
intro 20902
mp 20832 20833 20903
intro 20904
intro 20905
mp 121 2693 2693
intro 20907
intro 20908
mp 370 2693 20909
intro 20910
dne 20911
mp 121 20906 20912
intro 20913
mp 368 2693 2693
intro 20915
intro 20916
mp 370 2693 20917
intro 20918
dne 20919
mp 368 20914 20920
intro 20921
mp 371 2693 2693
intro 20923
intro 20924
mp 373 2693 20925
intro 20926
dne 20927
mp 371 20922 20928
intro 20929
mp 373 2693 14470
intro 20931
dne 20932
mp 326 20930 20933
intro 20934
mp 374 20935 2693
mp 20810 2693 20936
intro 20937
gen 20938
mp 376 2693 20939
intro 20940
dne 20941
intro 20942
gen 20943
mp 20738 20794 20944
gen 20945
mp 379 20721 20946
intro 20947
+ 2776 1
= 20949 69
imp 20950 89
all 20951
imp 20952 89
= 25 2776
imp 20954 89
all 20955
imp 20956 89
= 113 2778
imp 20958 89
all 20959
imp 20960 89
+ 2778 1
= 20962 5
imp 20963 89
all 20964
imp 20965 89
imp 20966 121
imp 20961 20967
spec 16011 3562 16012
spec 20968 59 20969
= 5 3562
imp 4178 121
spec 110 5 2693
spec 20972 3562 20973
= 1 2776
refl 3562
law 20976
subst 20975 3562 5 3567 20977
mp 20971 20974 20978
mp 20957 20970 20979
= 20962 148
imp 20981 89
all 20982
imp 20983 89
imp 326 20984
imp 4074 20985
= 147 2791
imp 20987 89
all 20988
imp 20989 89
imp 108 20990
imp 4130 20991
all 20992
= 2071 112
imp 20994 89
all 20995
imp 20996 89
+ 5055 1
= 20998 148
imp 20999 89
all 21000
imp 21001 89
imp 108 21002
imp 20997 21003
all 21004
all 21005
spec 157 5 2693
spec 21006 5 21007
spec 20993 51 21008
spec 20986 1 21009
mp 4590 21010 14503
mp 326 21011 2693
mp 20953 20980 21012
intro 21013
gen 21014
gen 21015
mp 357 20948 21016
intro 21017
+ 11442 1
= 21019 18895
imp 21020 89
all 21021
imp 21022 89
= 7631 18
imp 21024 89
all 21025
imp 21026 89
imp 21027 16008
all 21028
spec 166 5 2693
spec 21029 1 21030
spec 164 51 21031
= 169 18895
imp 21033 89
all 21034
imp 21035 89
= 21019 168
imp 21037 89
all 21038
imp 21039 89
+ 2734 1
= 21041 380
imp 21042 89
all 21043
imp 21044 89
= 21041 5
imp 21046 89
all 21047
imp 21048 89
imp 4559 21049
imp 21045 21050
+ 2090 1
= 21052 17
imp 21053 89
all 21054
imp 21055 89
= 21052 5
imp 21057 89
all 21058
imp 21059 89
imp 108 21060
imp 21056 21061
all 21062
spec 125 18895 2693
spec 21063 6 21064
spec 21051 18921 21065
= 18895 6
imp 18898 21049
spec 110 18895 2693
spec 21068 6 21069
subst 20672 6 2960 18910 20674
subst 18898 2960 6 21071 18896
mp 21067 21070 21072
mp 21040 21066 21073
= 7 18895
imp 21075 89
all 21076
imp 21077 89
= 740 168
imp 21079 89
all 21080
imp 21081 89
imp 186 4559
imp 21082 21083
spec 4568 193 4569
spec 21084 18921 21085
mp 173 21086 2693
= 193 18921
imp 18920 186
spec 110 193 2693
spec 21089 18921 21090
subst 18924 18921 313 18923 18938
subst 18920 313 18921 21092 18940
mp 21088 21091 21093
mp 21078 21087 21094
mp 21036 21074 21095
mp 21023 21032 21096
intro 21097
gen 21098
gen 21099
mp 350 21018 21100
intro 21101
= 2792 430
imp 21103 89
all 21104
imp 21105 89
* 112 64
= 21107 69
spec 21104 64 2693
* 127 5051
= 21110 1
* 335 5
* 2791 17
= 21113 2876
refl 21112
law 21115
subst 21114 335 17 2693 21116
= 1 21113
spec 8624 1 8625
spec 10213 5 21119
subst 21118 21112 21107 21120 21116
subst 21111 21112 69 21117 21121
mp 21108 21109 21122
intro 21123
mp 21106 2693 21124
intro 21125
gen 21126
mp 338 2693 21127
intro 21128
dne 21129
intro 21130
gen 21131
gen 21132
gen 21133
mp 347 21102 21134
intro 21135
+ 18465 1
= 21137 69
imp 21138 89
all 21139
imp 21140 89
= 313 18465
imp 21142 89
all 21143
imp 21144 89
= 21137 5
imp 21146 89
all 21147
imp 21148 89
imp 21149 326
imp 21145 21150
spec 20775 18465 20776
spec 21151 59 21152
= 51 18465
= 51 1
imp 21155 326
spec 110 51 2693
spec 21156 18465 21157
= 1 18465
refl 18465
law 21160
subst 21159 18465 51 18480 21161
mp 21154 21158 21162
mp 21145 21153 21163
= 21137 148
imp 21165 89
all 21166
imp 21167 89
imp 326 21168
imp 571 21169
= 16068 2791
imp 21171 89
all 21172
imp 21173 89
imp 108 21174
imp 441 21175
all 21176
spec 16083 5 16084
spec 21177 51 21178
spec 21170 1 21179
mp 322 21180 2693
mp 326 21181 2693
mp 21141 21164 21182
intro 21183
intro 21184
gen 21185
gen 21186
mp 334 21136 21187
intro 21188
imp 97 317
spec 175 0 2693
spec 21190 1 21191
mp 97 21192 17971
gen 21193
mp 318 21189 21194
intro 21195
= 51 251
imp 21197 89
all 21198
imp 21199 89
imp 21200 89
imp 249 21201
imp 21202 89
= 51 270
imp 21204 89
all 21205
imp 21206 89
imp 21207 89
imp 268 21208
imp 21209 89
= 51 289
imp 21211 89
all 21212
imp 21213 89
imp 21214 89
imp 287 21215
imp 21216 89
imp 21210 21217
imp 262 21218
all 21219
all 21220
imp 21203 89
imp 21221 21222
imp 21223 89
imp 21224 89
imp 21203 21225
imp 21226 89
imp 21227 89
all 21228
imp 21229 89
spec 310 51 2693
s 18465
= 243 21232
imp 21233 89
all 21234
imp 21235 89
* 1 21232
+ 21237 51
= 51 21238
imp 21239 89
all 21240
imp 21241 89
imp 21242 89
imp 21236 21243
imp 21244 89
* 168 51
s 21246
= 7 21247
imp 21248 89
all 21249
imp 21250 89
* 1 21247
+ 21252 5
= 51 21253
imp 21254 89
all 21255
imp 21256 89
imp 21257 89
imp 21251 21258
imp 21259 89
* 281 51
s 21261
= 280 21262
imp 21263 89
all 21264
imp 21265 89
* 1 21262
+ 21267 278
= 51 21268
imp 21269 89
all 21270
imp 21271 89
imp 21272 89
imp 21266 21273
imp 21274 89
imp 21260 21275
imp 262 21276
all 21277
all 21278
imp 21245 89
imp 21279 21280
imp 21281 89
imp 21282 89
imp 21245 21283
imp 21284 89
spec 21228 51 2693
+ 242 0
= 21287 21232
spec 21234 0 2693
= 21287 1
+ 51 51
= 1 21232
= 21232 1
= 1 21291
= 21291 1
+ 51 0
s 21296
= 21297 193
refl 21297
law 21299
subst 21298 21296 51 4390 21300
addS 51 0
law 21302
subst 21295 21297 242 21301 21303
refl 21291
law 21305
subst 21294 21291 242 21304 21306
= 21232 193
refl 21232
law 21309
subst 21308 18465 51 18480 21310
subst 21293 242 21291 21307 21311
subst 21292 21232 21291 21312 21310
+ 21291 0
add0 21291
law 21315
= 21287 18926
refl 21287
law 21318
subst 21317 242 21291 21307 21319
subst 21290 21314 21291 21316 21320
subst 21290 21291 21232 21313 21321
mp 21288 21289 21322
intro 21323
mp 21236 2693 21324
* 0 21232
+ 21326 51
= 51 21327
spec 21240 0 2693
= 1 21327
= 21327 1
+ 0 51
spec 3 51 2693
= 21327 18921
= 21326 1
* 0 21291
spec 49 21291 2693
= 21326 48
refl 21326
law 21339
subst 21338 21232 21291 21312 21340
subst 21335 21336 0 21337 21341
refl 21327
law 21343
subst 21334 21326 0 21342 21344
subst 21331 21332 51 21333 21345
subst 21330 21327 51 21346 21344
mp 21328 21329 21347
intro 21348
mp 21242 21325 21349
intro 21350
mp 21245 2693 21351
mp 21279 2693 14560
mp 21245 21353 21351
intro 21354
mp 21282 21352 21355
intro 21356
mp 21285 21286 21357
intro 21358
mp 21230 21231 21359
intro 21360
mp 312 21196 21361
intro 21362
mp 186 2693 15852
intro 21364
dne 21365
intro 21366
gen 21367
gen 21368
mp 241 21363 21369
intro 21370
imp 4334 89
spec 209 5 18193
imp 369 361
spec 206 5 2693
spec 21374 1 21375
mp 200 21376 2693
mp 204 21373 21377
spec 20972 1 20973
subst 4334 1 5 2693 4387
mp 104 21379 21380
mp 108 2693 21381
intro 21382
mp 21372 21378 21383
intro 21384
gen 21385
gen 21386
mp 237 21371 21387
intro 21388
imp 117 89
= 221 220
* 112 193
= 220 21392
imp 21393 3779
imp 1311 21394
= 21392 221
= 112 5
imp 21396 21397
imp 16008 21398
all 21399
spec 226 5 2693
spec 21400 17 21401
spec 21395 1 21402
imp 20802 445
spec 206 17 2693
spec 21404 5 21405
mp 21390 21406 2693
mp 457 21403 21407
* 112 6
= 1 21409
refl 220
law 21411
subst 21410 220 221 2693 21412
mp 21391 21408 21413
subst 3710 5 17 21414 3741
mp 37 2693 21415
intro 21416
= 21392 220
imp 21418 3777
imp 132 21419
* 127 193
= 21421 221
= 127 5
imp 21422 21423
imp 14299 21424
all 21425
spec 226 17 2693
spec 21426 5 21427
spec 21420 1 21428
mp 117 21429 2693
mp 222 21430 2693
mp 37 2693 21431
intro 21432
mp 21390 21417 21433
intro 21434
dne 21435
intro 21436
gen 21437
gen 21438
gen 21439
mp 230 21389 21440
intro 21441
= 20093 0
= 127 128
= 1 2746
refl 2744
law 21446
subst 21445 2744 112 2750 21447
subst 21444 0 1 20411 21448
subst 5042 113 17 2693 21449
intro 21450
= 20669 0
= 8890 0
imp 21453 191
spec 218 64 2693
spec 21454 1 21455
+ 5051 5
= 21457 1
= 1 20811
mulS 1 5
law 21460
refl 20093
law 21462
subst 21459 20093 20669 21461 21463
subst 21458 20093 0 2693 21464
mp 21452 21456 21465
mp 191 21451 21466
intro 21467
+ 21409 20093
+ 21409 0
= 21469 21470
+ 1 20811
= 21472 18926
= 20811 0
imp 21473 21474
+ 1 2093
= 21476 13
= 2093 5
imp 21477 21478
all 21479
spec 46 20093 2693
spec 21480 0 21481
spec 21475 21409 21482
* 127 168
+ 21484 20811
= 21485 1
* 113 6
* 2853 168
= 21488 1
* 17 6
* 112 168
= 21491 1
+ 21484 0
= 1 21493
add0 21409
law 21495
refl 21470
law 21497
subst 21494 21470 21409 21496 21498
= 1 21484
refl 21409
law 21501
subst 21500 21409 21490 2693 21502
subst 21492 21409 21470 21499 21503
= 21488 1511
refl 21487
law 21506
subst 21505 113 17 2693 21507
subst 21489 21490 21470 21504 21508
+ 2881 112
+ 64 21510
+ 1 21511
= 1 21488
* 2899 2960
* 2902 11437
= 21515 1
+ 1 64
+ 21517 21510
+ 19151 1
+ 5 8890
= 21519 21520
spec 22 64 2991
spec 21521 21510 21522
* 1 2960
* 112 2960
+ 21524 21525
* 5 11437
* 127 11437
+ 21527 21528
= 21529 1
+ 21517 21525
+ 19151 21528
= 21532 21519
= 21528 1
+ 112 2881
spec 2740 2881 2741
+ 2778 148
* 127 51
+ 21538 146
= 21539 1
+ 112 148
+ 127 146
= 21542 128
refl 21541
law 21544
subst 21543 148 2881 17735 21545
= 21539 19437
spec 53 112 2693
refl 21537
law 21549
subst 21547 2778 112 21548 21550
subst 21540 21541 21535 21546 21551
* 127 313
+ 21538 2792
= 21553 21554
spec 19228 51 19229
spec 21555 5 21556
subst 21534 21537 21535 21552 21557
subst 21534 21535 21510 21536 21558
refl 21531
law 21560
subst 21533 21525 21510 21559 21561
+ 1 21528
= 21529 21563
= 21527 1
+ 52 64
+ 3562 5051
+ 1 5051
= 21567 21568
refl 21566
law 21570
subst 21569 52 1 4883 21571
spec 16571 5 16572
subst 21565 21566 21517 21572 21573
refl 21526
law 21575
subst 21564 21524 21517 21574 21576
subst 21530 21531 21518 21562 21577
spec 2942 2960 2944
subst 21516 21526 21518 21578 21579
subst 21516 21518 21512 21523 21580
* 2899 6
* 2902 168
= 21583 2940
refl 21582
law 21585
subst 21584 6 2960 18910 21586
subst 21505 113 2899 3015 21507
subst 21489 21582 21514 21587 21588
subst 21489 21514 21512 21581 21589
subst 21513 21487 21512 21590 21507
+ 21510 21517
+ 3536 127
+ 21593 19151
= 21594 1
+ 64 112
+ 1 21596
+ 2881 21597
+ 5051 127
+ 5 21599
+ 3536 21600
= 21601 1
+ 2881 21596
+ 1 21603
+ 3536 21599
+ 5 21605
= 21606 8
+ 3536 8890
+ 5051 3539
= 21608 21609
spec 19333 64 19334
spec 21610 112 21611
refl 21604
law 21613
subst 21607 21603 21511 21612 21614
spec 19333 1 19334
spec 18347 21596 21616
subst 21602 21604 21512 21615 21617
+ 112 21517
+ 2881 21619
+ 127 19151
+ 3536 21621
= 21622 3539
= 21621 1
+ 112 64
+ 1 21625
+ 127 5051
+ 5 21627
= 21628 8
spec 2740 64 2741
refl 21626
law 21631
subst 21629 21625 21596 21630 21632
spec 2913 64 16897
subst 21624 21626 21597 21633 21634
refl 21620
law 21636
subst 21623 21619 21597 21635 21637
+ 21593 1
+ 3536 128
= 21639 21640
+ 8129 5
+ 21642 1
= 21643 19329
all 21644
spec 23 2881 2693
spec 21645 112 21646
spec 21641 21517 21647
subst 21595 21620 21598 21638 21648
subst 21595 21598 21512 21618 21649
+ 21510 20093
+ 21593 20811
= 21652 21639
= 20811 1
= 20811 59
subst 21655 6 2960 18910 21463
subst 21654 21524 21517 21574 21656
refl 21651
law 21658
subst 21653 20093 21517 21657 21659
= 21485 21472
= 21484 1
= 21484 2792
subst 21663 6 2960 18910 21502
subst 21662 21525 21510 21559 21664
refl 21469
law 21666
subst 21661 21409 21510 21665 21667
subst 21486 21651 21592 21660 21668
subst 21486 21592 21512 21650 21669
subst 21486 21512 21487 21591 21670
subst 21486 21487 21470 21509 21671
mp 21471 21483 21672
mp 21443 21468 21673
mp 3777 2693 21674
intro 21675
gen 21676
mp 116 2693 21677
intro 21678
dne 21679
intro 21680
intro 21681
gen 21682
gen 21683
gen 21684
mp 227 21442 21685
intro 21686
+ 5 193
= 21688 0
= 193 0
imp 21689 21690
imp 217 21691
all 21692
= 18926 0
imp 21694 1891
ind 217
mp 21695 21696 4549
= 9 0
nz 8
law 21699
s 18
= 21701 1
+ 17 6
= 1 21703
addS 5 1
law 21705
refl 21688
law 21707
subst 21704 21688 9 21706 21708
subst 21702 21688 0 2693 21709
mp 21698 21700 21710
intro 21711
dne 21712
intro 21713
intro 21714
gen 21715
mp 21693 21697 21716
gen 21717
mp 219 21687 21718
intro 21719
spec 13475 1 13476
mp 108 21721 2693
mp 187 21722 2693
mp 186 4571 21723
mp 204 21724 2693
mp 4554 4555 21725
intro 21726
dne 21727
intro 21728
intro 21729
gen 21730
gen 21731
mp 215 21720 21732
intro 21733
mp 192 20408 2693
spec 1303 1 2693
= 3809 1
= 1 133
refl 135
law 21739
subst 21738 135 17 2693 21740
subst 3638 17 135 21741 3706
= 3809 128
+ 112 193
+ 127 6
= 1 21745
= 21745 1
+ 112 313
+ 127 2960
= 21749 1
+ 51 113
+ 51 2853
= 21752 313
refl 21751
law 21754
subst 21753 113 2899 3015 21755
+ 127 313
+ 51 128
= 21757 21758
spec 16889 51 16890
spec 21759 1 21760
subst 21750 21751 2900 21756 21761
= 21745 128
refl 21744
law 21764
subst 21763 193 313 18940 21765
subst 21747 21748 2900 21762 21766
subst 21746 21744 2900 21767 21765
+ 2736 1
+ 2773 5
= 21770 1
+ 2773 1
= 21772 21758
spec 7207 112 7208
spec 21773 1 21774
subst 21771 21751 2900 21756 21775
= 3809 13
refl 740
law 21778
subst 21777 380 2736 2760 21779
subst 21737 21769 2900 21776 21780
subst 21737 2900 21744 21768 21781
subst 21743 193 5 19647 21782
subst 21737 135 17 21742 21783
mp 1264 21736 21784
intro 21785
mp 1305 2693 21786
intro 21787
gen 21788
mp 196 21735 21789
intro 21790
dne 21791
mp 1267 2693 21792
intro 21793
= 112 113
= 1 2744
refl 4620
law 21797
subst 21796 4620 17 11449 21798
subst 21795 0 1 20411 21799
subst 3781 25 5 2693 21800
mp 37 2693 21801
intro 21802
dne 21803
mp 1267 2693 21804
intro 21805
mp 192 21794 21806
intro 21807
dne 21808
mp 1267 2693 21809
intro 21810
gen 21811
mp 107 2693 21812
intro 21813
dne 21814
intro 21815
intro 21816
gen 21817
gen 21818
mp 211 21734 21819
intro 21820
= 8 168
imp 21822 89
all 21823
imp 21824 89
imp 238 21825
all 21826
imp 206 21827
all 21828
imp 97 89
imp 21830 20741
all 21831
ind 206
mp 97 2693 17971
intro 21834
dne 21835
intro 21836
gen 21837
mp 21832 21833 21838
= 25 380
imp 21840 89
all 21841
imp 21842 89
spec 175 1 2693
spec 174 17 21844
spec 21404 1 2693
= 637 6
imp 21847 89
all 21848
imp 21849 89
imp 710 21850
spec 175 17 2693
spec 21851 1 21852
mp 121 21853 2693
subst 3786 193 5 19647 21854
mp 1267 2693 21855
intro 21856
mp 369 21846 21857
mp 361 21845 21858
subst 20798 193 5 19647 21859
mp 21843 2693 21860
intro 21861
gen 21862
mp 196 21735 21863
intro 21864
dne 21865
mp 21825 2693 21866
intro 21867
spec 97 6 2693
subst 20725 0 1 20411 21869
mp 21825 2693 21870
intro 21871
mp 192 21868 21872
intro 21873
dne 21874
intro 21875
gen 21876
intro 21877
gen 21878
mp 21829 21839 21879
mp 207 21821 21880
intro 21881
imp 21690 89
= 6 193
imp 21884 89
all 21885
imp 21886 89
imp 21883 21887
imp 198 21888
all 21889
imp 1891 89
= 0 193
imp 21892 89
all 21893
imp 21894 89
imp 21891 21895
ind 198
mp 1891 2693 4548
intro 21898
dne 21899
intro 21900
mp 21896 21897 21901
= 193 193
spec 21885 1 2693
refl 193
law 21905
mp 21903 21904 21906
intro 21907
intro 21908
intro 21909
gen 21910
mp 21890 21902 21911
mp 199 21882 21912
intro 21913
spec 110 1 2693
spec 109 5 21915
subst 3710 5 1 2693 3741
mp 4334 21916 21917
mp 204 4572 21918
mp 4554 4555 21919
intro 21920
intro 21921
gen 21922
gen 21923
mp 190 21914 21924
intro 21925
nz 1
law 21927
= 21688 4618
+ 1 6
= 21930 18926
= 6 0
imp 21931 21932
+ 1 168
= 21934 13
= 168 5
imp 21935 21936
all 21937
spec 46 193 2693
spec 21938 0 21939
spec 21933 5 21940
= 21703 1
= 1 4620
refl 4618
law 21944
subst 21943 4618 5 4876 21945
subst 18879 5 4618 21946 2693
+ 17 2960
= 21948 1
+ 17 313
= 21950 18888
spec 16734 51 16735
spec 21951 1 21952
subst 21949 2978 18876 18886 21953
= 21703 25
subst 21955 193 313 18940 21708
subst 21942 2977 18876 21954 21956
subst 21942 18876 7 18915 21957
subst 21942 7 4618 21947 21958
mp 21929 21941 21959
mp 21690 21928 21960
mp 89 2693 21961
intro 21962
gen 21963
mp 179 2693 21964
intro 21965
dne 21966
intro 21967
gen 21968
mp 182 21926 21969
intro 21970
spec 21080 1 2693
+ 380 5
= 21973 193
= 1 135
refl 25
law 21976
subst 21975 25 5 2693 21977
subst 3710 5 25 21978 3741
= 21973 1
+ 51 42
s 25
s 135
= 1 21983
= 21983 1
+ 42 51
+ 5 112
+ 21987 51
= 21988 1
+ 1 11437
spec 2979 17 2981
+ 1 11442
+ 5 2734
= 21993 8
refl 21992
law 21995
subst 21994 11442 11437 11443 21996
+ 21987 1
= 21998 16732
spec 22 17 2991
spec 21999 51 22000
subst 21989 21992 21990 21997 22001
subst 21989 21990 21981 21991 22002
s 42
= 1 21988
+ 42 0
s 22006
+ 21987 0
s 22008
= 22009 193
add0 42
law 22011
refl 22007
law 22013
subst 22010 22006 42 22012 22014
addS 42 0
law 22016
subst 21989 22007 22004 22015 22017
refl 21986
law 22019
subst 22005 21986 22004 22018 22020
= 21983 193
spec 3605 1 3606
refl 21982
law 22024
subst 22022 25 42 22023 22025
subst 21985 22004 21986 22021 22026
subst 21985 21986 21981 22003 22027
subst 21984 21982 21981 22028 22025
+ 2736 5
= 22030 1
+ 51 135
= 22032 313
refl 18888
law 22034
subst 22033 25 42 22023 22035
= 21769 21751
spec 7207 17 7208
spec 22037 1 22038
subst 22031 18888 21981 22036 22039
= 21973 13
refl 169
law 22042
subst 22041 168 11437 11459 22043
subst 21980 18887 21981 22040 22044
subst 21980 21981 21982 22029 22045
subst 21974 25 5 21979 22046
mp 170 21972 22047
intro 22048
mp 21082 2693 22049
intro 22050
gen 22051
mp 107 2693 22052
intro 22053
dne 22054
intro 22055
gen 22056
gen 22057
mp 176 21971 22058
intro 22059
spec 130 1 2693
+ 113 5
= 22062 18
= 7631 113
= 2853 112
imp 22064 22065
= 14014 8
= 14013 5
imp 22067 22068
all 22069
spec 40 113 2693
spec 22070 17 22071
spec 22066 5 22072
+ 2853 17
= 22074 1
+ 1 21987
+ 133 5
= 1 22077
= 22077 1
+ 17 127
+ 22080 5
= 22081 1
+ 5 2899
spec 32 112 16750
+ 17 2853
= 22085 25
refl 16732
law 22087
subst 22086 113 2899 3015 22088
+ 22080 1
+ 17 128
= 22090 22091
spec 3544 112 3545
spec 22092 1 22093
subst 22082 16732 22083 22089 22094
subst 22082 22083 22076 22084 22095
= 22077 13
spec 2740 5 2741
refl 159
law 22099
subst 22097 135 21987 22098 22100
subst 22079 21998 22076 22096 22101
subst 22078 159 22076 22102 22100
+ 2899 5
+ 2902 17
= 22105 1
+ 1 135
+ 5 133
= 22108 8
refl 22107
law 22110
subst 22109 135 21987 22098 22111
spec 2990 5 2992
subst 22106 22107 22076 22112 22113
= 22074 42
refl 22062
law 22116
subst 22115 113 2899 3015 22117
subst 22075 22104 22076 22114 22118
subst 22075 22076 159 22103 22119
subst 22075 159 18 2693 22120
mp 22063 22073 22121
mp 114 22061 22122
intro 22123
mp 132 2693 22124
intro 22125
gen 22126
mp 162 2693 22127
intro 22128
dne 22129
intro 22130
gen 22131
gen 22132
gen 22133
mp 167 22060 22134
intro 22135
+ 8628 1
= 22137 146
imp 22138 89
all 22139
imp 22140 89
+ 8630 1
= 22142 8628
imp 22143 89
all 22144
imp 22145 89
+ 2881 2792
+ 8628 22147
= 22148 146
spec 22144 22147 2693
+ 3536 64
+ 8630 22151
= 22152 2890
= 1 16327
refl 553
law 22155
subst 22154 553 127 2693 22156
subst 2852 127 553 22157 2871
* 16327 5
+ 3536 22159
+ 8630 22160
* 16327 1
= 22161 22162
subst 2854 113 17 2693 2868
subst 3638 17 113 22164 3706
= 22161 1
+ 2881 8129
+ 8667 22167
+ 64 22168
* 553 113
* 16327 2853
= 1 22171
= 22171 1
+ 5 446
* 22174 2899
+ 17 590
* 22176 2902
= 22177 1
+ 64 2881
+ 8667 8129
+ 22179 22180
+ 5051 3536
+ 6128 8146
+ 22182 22183
= 22184 1
+ 2881 22180
+ 64 22186
+ 3536 22183
+ 5051 22188
= 22189 8890
+ 3536 16401
+ 6128 3539
= 22191 22192
spec 19333 8667 19334
spec 22193 8129 22194
refl 22187
law 22196
subst 22190 22186 22168 22195 22197
+ 22182 1
= 22199 21609
spec 9792 2881 9793
spec 22200 22180 22201
subst 22185 22187 22169 22198 22202
* 5 2899
* 446 2899
+ 22204 22205
* 17 2902
* 590 2902
+ 22207 22208
= 22209 1
+ 22179 22205
+ 22182 22208
= 22212 22199
= 22208 1
+ 8675 8628
+ 6136 8630
= 22216 1
+ 8667 8628
+ 6128 8630
= 22219 16401
refl 22218
law 22221
subst 22220 8628 8129 8633 22222
+ 1 8630
= 22216 22224
refl 22215
law 22226
subst 22225 8675 8667 8680 22227
subst 22217 22218 22180 22223 22228
* 590 8
+ 6136 5034
= 22230 22231
spec 8754 1 8755
spec 22232 112 22233
subst 22214 22215 22180 22229 22234
refl 22211
law 22236
subst 22213 22205 22180 22235 22237
+ 1 22208
= 22209 22239
= 22207 1
+ 59 2881
+ 69 3536
= 22243 3565
refl 22242
law 22245
subst 22244 59 64 8903 22246
spec 72 112 9313
subst 22241 22242 22179 22247 22248
refl 22206
law 22250
subst 22240 22204 22179 22249 22251
subst 22210 22211 22181 22238 22252
* 22176 1
+ 70 5034
= 22254 22255
spec 3592 446 3593
spec 22256 2899 22257
subst 22178 22206 22181 22253 22258
subst 22178 22181 22169 22203 22259
* 22174 113
* 22176 2853
= 22262 22254
refl 22261
law 22264
subst 22263 113 2899 3015 22265
* 1 2853
= 22171 22267
spec 7308 5 7309
refl 22170
law 22270
subst 22268 553 22174 22269 22271
subst 22173 22261 22175 22266 22272
subst 22173 22175 22169 22260 22273
subst 22172 22170 22169 22274 22271
+ 8667 2881
+ 64 22276
+ 8129 22277
+ 6128 3536
+ 5051 22279
+ 8146 22280
= 22281 1
+ 8129 22276
+ 64 22283
+ 8146 22279
+ 5051 22285
= 22286 8890
= 22285 1
+ 8129 2881
+ 8667 22289
+ 8146 3536
+ 6128 22291
= 22292 16401
+ 8146 1
+ 1 8146
= 22294 22295
spec 15 8129 2693
spec 22296 2881 22297
refl 22290
law 22299
subst 22293 22289 22167 22298 22300
+ 8146 16401
+ 6128 22294
= 22302 22303
+ 8167 8
+ 8167 1
+ 5 22306
= 22305 22307
all 22308
spec 34 8129 2693
spec 22309 8667 22310
spec 22304 2881 22311
subst 22288 22290 22168 22301 22312
refl 22284
law 22314
subst 22287 22283 22168 22313 22315
+ 8146 8890
+ 5051 22294
= 22317 22318
spec 22309 64 22310
spec 22319 22276 22320
subst 22282 22284 22169 22316 22321
* 553 1
+ 2881 22323
+ 8129 22324
+ 8146 22160
= 22326 22294
= 22160 1
+ 64 8667
+ 2881 22329
+ 5051 6128
+ 3536 22331
= 22332 1
+ 2881 8667
+ 64 22334
+ 3536 6128
+ 5051 22336
= 22337 8890
spec 19173 8667 19174
refl 22335
law 22340
subst 22338 22334 22276 22339 22341
spec 21610 8667 21611
subst 22333 22335 22277 22342 22343
= 22160 3539
= 22159 1
* 22174 1
* 22176 5
= 22348 1
+ 59 8675
+ 69 6136
= 22351 1
+ 64 8675
+ 5051 6136
= 22354 8890
refl 22353
law 22356
subst 22355 8675 8667 8680 22357
= 22351 9327
refl 22350
law 22360
subst 22359 59 64 8903 22361
subst 22352 22353 22329 22358 22362
spec 22256 1 22257
subst 22349 22350 22329 22363 22364
= 22159 64
refl 22323
law 22367
subst 22366 553 22174 22269 22368
subst 22346 22347 22329 22365 22369
refl 22324
law 22371
subst 22345 22323 22329 22370 22372
subst 22328 22330 22277 22344 22373
refl 22325
law 22375
subst 22327 22324 22277 22374 22376
+ 1 22160
= 22161 22378
+ 8628 22324
refl 22380
law 22381
subst 22379 8628 8129 8633 22382
subst 22166 22325 22278 22377 22383
subst 22166 22278 22169 22322 22384
subst 22166 22169 22170 22275 22385
subst 22163 113 17 22165 22386
subst 22153 553 127 22158 22387
mp 22149 22150 22388
intro 22389
mp 22146 2693 22390
intro 22391
gen 22392
mp 116 2693 22393
intro 22394
dne 22395
mp 22141 2693 22396
intro 22397
gen 22398
mp 131 2693 22399
intro 22400
dne 22401
intro 22402
intro 22403
gen 22404
gen 22405
gen 22406
gen 22407
mp 158 22136 22408
intro 22409
+ 1177 1
= 22411 133
imp 22412 89
all 22413
imp 22414 89
+ 10057 1
= 22416 1177
imp 22417 89
all 22418
imp 22419 89
+ 1177 8
= 22421 133
spec 22418 8 2693
+ 10057 18
= 22424 2899
+ 16327 1
= 22424 22426
= 22424 1
+ 112 446
+ 5 22429
+ 1 22430
+ 553 113
+ 16327 2853
= 1 22433
= 22433 1
+ 22174 2899
+ 22176 2902
= 22437 1
+ 1 22429
+ 5 22439
spec 32 22429 16750
+ 446 2899
+ 5 22442
+ 590 2902
+ 17 22444
= 22445 25
= 22444 1
+ 1 1177
+ 5 10057
= 22449 8
spec 7308 112 7309
refl 22448
law 22452
subst 22450 1177 22429 22451 22453
spec 7171 1 7172
spec 10903 112 22455
subst 22447 22448 22439 22454 22456
refl 22443
law 22458
subst 22446 22442 22439 22457 22459
+ 22176 1
+ 17 1030
= 22461 22462
spec 3544 446 3545
spec 22463 2899 22464
subst 22438 22443 22440 22460 22465
subst 22438 22440 22431 22441 22466
+ 22174 113
+ 22176 2853
= 22469 22461
refl 22468
law 22471
subst 22470 113 2899 3015 22472
+ 1 2853
= 22433 22474
refl 22432
law 22476
subst 22475 553 22174 22269 22477
subst 22435 22468 22436 22473 22478
subst 22435 22436 22431 22467 22479
subst 22434 22432 22431 22480 22477
+ 22429 13
+ 127 590
+ 22483 3529
= 22484 1
+ 1 22174
+ 112 22486
+ 5 22176
+ 127 22488
= 22489 1
+ 112 22174
+ 1 22491
+ 127 22176
+ 5 22493
= 22494 8
+ 127 25
= 22496 22091
spec 16889 5 16890
spec 22497 446 22498
refl 22492
law 22500
subst 22495 22491 22430 22499 22501
spec 2913 22174 16897
subst 22490 22492 22431 22502 22503
+ 446 13
+ 112 22505
+ 590 3529
+ 127 22507
= 22508 128
= 22507 1
+ 1 553
+ 5 16327
= 22512 8
refl 22511
law 22514
subst 22513 553 22174 22269 22515
spec 10903 5 22455
subst 22510 22511 22486 22516 22517
refl 22506
law 22519
subst 22509 22505 22486 22518 22520
+ 22483 1
+ 127 1030
= 22522 22523
+ 553 1
= 22525 16886
all 22526
spec 23 112 2693
spec 22527 446 22528
spec 22524 13 22529
subst 22485 22506 22487 22521 22530
subst 22485 22487 22431 22504 22531
+ 22429 8
+ 22483 18
= 22534 22522
refl 22533
law 22536
subst 22535 8 13 16692 22537
+ 1 18
= 22424 22539
refl 22421
law 22541
subst 22540 1177 22429 22451 22542
subst 22428 22533 22482 22538 22543
subst 22428 22482 22431 22532 22544
subst 22428 22431 22432 22481 22545
subst 22427 113 17 22165 22546
subst 22425 553 127 22158 22547
mp 22422 22423 22548
intro 22549
mp 22420 2693 22550
intro 22551
gen 22552
mp 116 2693 22553
intro 22554
dne 22555
mp 22415 2693 22556
intro 22557
gen 22558
mp 131 2693 22559
intro 22560
dne 22561
intro 22562
intro 22563
gen 22564
gen 22565
gen 22566
gen 22567
mp 145 22410 22568
intro 22569
= 2911 17
spec 20995 8 2693
+ 446 18
= 22573 1
= 22573 13
= 1 14013
subst 22576 2853 112 2693 14138
subst 4378 112 2853 22577 4380
+ 1 2902
+ 14013 5
= 1 22580
= 22580 1
+ 14306 5
= 22583 1
+ 5 2739
spec 32 127 16750
+ 17 553
= 22587 25
spec 9772 1 9773
refl 2912
law 22590
subst 22588 128 2739 22589 22591
+ 14306 1
+ 17 2071
= 22593 22594
spec 3544 127 3545
spec 22595 1 22596
subst 22584 2912 22585 22592 22597
subst 22584 22585 22579 22586 22598
= 22580 13
spec 9772 5 9773
refl 7631
law 22602
subst 22600 2853 2902 22601 22603
subst 22582 2989 22579 22599 22604
subst 22581 7631 22579 22605 22603
+ 127 13
+ 446 3529
= 22608 1
+ 5 14013
= 22610 8
refl 22474
law 22612
subst 22611 2853 2902 22601 22613
spec 10904 1 10905
spec 16888 5 22615
subst 22609 22474 22579 22614 22616
= 22573 2071
refl 2911
law 22619
subst 22618 8 13 16692 22620
subst 22574 22607 22579 22617 22621
subst 22574 22579 7631 22606 22622
subst 22575 2853 112 22578 22623
subst 22574 113 17 22165 22624
mp 22571 22572 22625
intro 22626
mp 20997 2693 22627
intro 22628
gen 22629
mp 116 2693 22630
intro 22631
dne 22632
mp 16008 2693 22633
intro 22634
gen 22635
mp 116 2693 22636
intro 22637
dne 22638
intro 22639
intro 22640
gen 22641
gen 22642
gen 22643
mp 126 22570 22644
intro 22645
= 4618 1
spec 106 0 2693
= 4620 1
subst 22649 5 1 2693 4876
mp 22647 22648 22650
intro 22651
intro 22652
gen 22653
gen 22654
mp 111 22646 22655
intro 22656
= 18921 193
spec 100 51 2693
= 1 6
subst 22660 193 313 18940 21906
subst 18925 313 193 22661 18923
mp 22658 22659 22662
intro 22663
gen 22664
mp 103 22657 22665
intro 22666
spec 95 1 2693
spec 3 1 2693
mp 3 22668 22669
intro 22670
gen 22671
mp 98 22667 22672
intro 22673
= 18926 1
spec 90 0 2693
mp 22675 22676 18930
intro 22677
gen 22678
mp 93 22674 22679
intro 22680
* 69 193
* 17 221
= 22682 22683
imp 84 22684
all 22685
* 5 11468
= 1918 22687
ind 84
* 69 0
= 22690 1
* 5 0
* 17 0
= 22693 70
= 1 22692
mul0 1
law 22696
refl 11468
law 22698
subst 22695 11468 0 22697 22699
refl 22692
law 22701
subst 22694 0 11468 22700 22702
= 1 22693
mul0 5
law 22705
subst 22704 22692 0 22706 22702
subst 4938 22692 22687 22703 22707
mul0 59
law 22709
subst 22691 0 22687 22708 22710
mp 22688 22689 22711
* 430 6
= 22713 1
+ 82 69
* 430 5
+ 22716 430
= 22717 1
+ 83 69
+ 19570 430
= 22720 1
+ 59 5
* 17 22722
+ 69 17
* 112 22724
= 22725 335
= 1 21490
mulS 5 1
law 22728
refl 221
law 22730
subst 22727 221 22722 22729 22731
refl 22723
law 22733
subst 22726 22722 221 22732 22734
= 1 22725
+ 69 1
* 112 22737
+ 19570 335
= 22738 22739
spec 2795 59 2796
spec 22740 5 22741
subst 22736 22723 22719 22742 22734
subst 22721 22723 22683 22735 22743
= 22717 18689
refl 22715
law 22746
subst 22745 82 83 2693 22747
subst 22718 22719 22683 22744 22748
mulS 69 1
law 22750
subst 22714 22715 22683 22749 22751
intro 22752
gen 22753
mp 22686 22712 22754
gen 22755
gen 22756
mp 87 22681 22757
intro 22758
* 2845 5
= 22760 1
* 1 18
* 5 2845
= 22763 1
+ 2876 64
+ 2881 5051
= 22766 1
+ 70 64
+ 148 5051
= 22769 2829
spec 66 1 2693
spec 65 5 22771
refl 22768
law 22773
subst 22770 64 59 22772 22774
= 22766 21568
spec 65 17 22771
refl 22765
law 22778
subst 22776 2876 70 22777 22779
subst 22767 22768 77 22775 22780
* 5 113
+ 2881 59
= 22782 22783
spec 73 17 16557
spec 22784 5 22785
subst 22764 22765 77 22781 22786
* 2845 1
* 1 2845
= 22788 22789
spec 66 18 2693
spec 22790 1 22791
subst 22761 22762 77 22787 22792
gen 22793
gen 22794
gen 22795
mp 81 22759 22796
intro 22797
* 17 21688
+ 69 220
= 22799 22800
imp 72 22801
all 22802
* 5 18926
+ 59 22692
= 22804 22805
ind 72
* 17 4618
= 22808 1
= 69 1
+ 59 0
+ 69 0
= 22812 22737
refl 22811
law 22814
subst 22813 0 22692 22707 22815
= 1 22812
add0 59
law 22818
subst 22817 22811 59 22819 22815
subst 22810 22811 22805 22816 22820
= 22808 70
refl 22804
law 22823
subst 22822 18926 1 18930 22824
subst 22809 59 22805 22821 22825
mp 22806 22807 22826
* 112 21703
= 22828 1
* 17 9
* 112 21701
= 22831 1
+ 68 17
* 112 18
+ 22834 112
= 22835 1
+ 71 17
+ 430 148
+ 22838 112
= 22839 1
+ 70 17
+ 69 22841
+ 148 112
+ 430 22843
+ 430 1
= 22844 22845
mulS 17 1
law 22847
subst 21410 220 22841 22848 21412
refl 22842
law 22850
subst 22846 22841 220 22849 22851
+ 22838 1
+ 430 2829
= 22853 22854
+ 2930 5
+ 22856 1
+ 2930 8
= 22857 22858
all 22859
spec 23 69 2693
spec 22860 70 22861
spec 22855 17 22862
subst 22840 22842 22800 22852 22863
= 22835 2899
refl 22833
law 22866
subst 22865 68 71 2693 22867
subst 22836 22837 22800 22864 22868
mulS 17 8
law 22870
subst 22832 22833 22800 22869 22871
= 22828 335
refl 22799
law 22874
subst 22873 21688 9 21706 22875
subst 22829 22830 22800 22872 22876
intro 22877
gen 22878
mp 22803 22827 22879
gen 22880
gen 22881
mp 75 22798 22882
intro 22883
= 221 20431
imp 65 22885
all 22886
= 11468 48
ind 65
= 22692 1
subst 22890 0 48 3749 22697
mp 22888 22889 22891
= 21490 1
= 22724 1
+ 64 5
= 1 13491
spec 62 1 2693
spec 61 5 22897
refl 20431
law 22899
subst 22896 20431 22895 22898 22900
= 22724 42
refl 22722
law 22903
subst 22902 59 64 2693 22904
subst 22894 22895 20431 22901 22905
subst 22893 22722 20431 22906 22729
intro 22907
gen 22908
mp 22887 22892 22909
gen 22910
mp 67 22884 22911
intro 22912
* 6 193
+ 221 193
= 22914 22915
imp 61 22916
all 22917
+ 11468 0
= 20554 22919
ind 61
= 20558 1
+ 22692 0
= 1 22923
add0 11468
law 22925
refl 22919
law 22927
subst 22924 22919 11468 22926 22928
subst 4938 11468 22919 22929 22700
subst 22922 0 22919 22930 20562
mp 22920 22921 22931
* 168 6
= 22933 1
+ 278 168
= 22935 1
+ 60 6
+ 69 5
+ 22938 168
= 22939 1
+ 60 5
s 22941
+ 22938 17
s 22943
= 22944 1
+ 22722 1
s 22946
+ 22724 5
s 22948
= 22949 1
+ 22722 193
+ 22724 6
= 22952 21930
refl 22951
law 22954
subst 22953 22722 221 22732 22955
= 1 22952
addS 22722 1
law 22958
subst 22957 22951 22947 22959 22955
subst 22950 22951 22915 22956 22960
= 22944 193
+ 22938 1
+ 22737 5
= 22963 22964
+ 523 1
+ 22845 5
= 22966 22967
all 22968
spec 29 59 2693
spec 22969 1 22970
spec 22965 5 22971
refl 22942
law 22973
subst 22962 22941 22946 22972 22974
subst 22945 22947 22915 22961 22975
addS 60 5
law 22977
subst 22940 22942 22915 22976 22978
= 22935 21934
subst 22980 58 60 2693 20679
subst 22936 22937 22915 22979 22981
mulS 6 1
law 22983
subst 22934 20677 22915 22982 22984
intro 22985
gen 22986
mp 22918 22932 22987
gen 22988
mp 63 22913 22989
intro 22990
* 51 193
= 22992 193
imp 56 22993
all 22994
* 51 0
= 22996 0
ind 56
mul0 51
law 22999
mp 22997 22998 23000
* 51 6
= 23002 1
+ 55 51
+ 244 51
= 23005 1
+ 55 0
s 23007
+ 244 0
s 23009
= 23010 1
s 55
= 245 193
refl 23012
law 23014
subst 23013 55 1 2693 23015
= 23010 193
add0 55
law 23018
refl 23008
law 23020
subst 23017 23007 55 23019 23021
subst 23011 23012 193 23016 23022
addS 55 0
law 23024
subst 23006 23008 193 23023 23025
mulS 51 1
law 23027
subst 23003 23004 193 23026 23028
intro 23029
gen 23030
mp 22995 23001 23031
mp 57 22991 23032
intro 23033
= 3562 1
+ 11468 1
+ 22692 5
= 23037 1
= 23037 13
refl 23036
law 23040
subst 23039 11468 0 22697 23041
subst 23038 2 1 22669 23042
mulS 1 0
law 23044
subst 23035 23036 1 23043 23045
gen 23046
mp 54 23034 23047
intro 23048
* 0 193
= 23050 0
imp 49 23051
all 23052
* 0 0
= 23054 0
ind 49
mul0 0
law 23057
mp 23055 23056 23058
* 0 6
= 23060 1
+ 48 0
+ 3708 0
= 23063 1
add0 48
law 23065
subst 23064 48 0 2693 23066
mulS 0 1
law 23068
subst 23061 23062 0 23067 23069
intro 23070
gen 23071
mp 23053 23059 23072
mp 50 23049 23073
intro 23074
= 113 25
imp 23076 3777
= 128 8
imp 23078 21423
all 23079
spec 40 17 2693
spec 23080 5 23081
spec 23077 1 23082
= 135 1
= 21987 1
spec 14 5 18922
subst 23085 13 8 23086 2693
subst 23084 42 8 23087 22023
mp 36 23083 23088
intro 23089
gen 23090
gen 23091
gen 23092
mp 47 23075 23093
intro 23094
+ 17 193
= 23096 21688
imp 23097 37
imp 38 23098
all 23099
= 4618 18926
imp 23101 104
ind 38
subst 22649 18926 1 18930 2693
subst 4178 4618 1 23104 21946
intro 23105
mp 23102 23103 23106
= 21982 9
inj 25 8
law 23109
+ 112 6
= 23111 1
subst 23112 21688 9 21706 2693
= 1 23111
addS 17 1
law 23115
refl 23096
law 23117
subst 23114 23096 21982 23116 23118
subst 21985 23096 9 23113 23119
mp 23108 23110 23120
mp 36 2693 23121
intro 23122
intro 23123
gen 23124
mp 23100 23107 23125
gen 23126
gen 23127
mp 41 23095 23128
intro 23129
+ 112 18
= 23131 1
+ 2845 5
= 23133 1
+ 3529 1
+ 3531 1
= 23136 17145
spec 3544 17 3545
spec 23137 1 23138
= 23133 13
refl 19
law 23141
subst 23140 18 3529 3607 23142
subst 23134 23135 31 23139 23143
= 1 23133
+ 2845 1
= 23146 17144
spec 7633 5 7634
spec 23147 1 23148
subst 23145 19 20 23149 23142
subst 23132 19 31 23144 23150
gen 23151
gen 23152
gen 23153
mp 35 23130 23154
intro 23155
+ 17 13
+ 135 17
= 1 23158
spec 7633 1 7634
spec 3543 5 23160
refl 26
law 23162
subst 23159 26 23157 23161 23163
= 23131 113
refl 20
law 23166
subst 23165 8 13 16692 23167
subst 23132 23157 26 23164 23168
subst 23134 20 26 23169 23149
gen 23170
gen 23171
gen 23172
mp 30 23156 23173
intro 23174
+ 18 193
+ 17 21688
= 23176 23177
imp 21 23178
all 23179
+ 8 0
+ 5 18926
= 23181 23182
ind 21
+ 18 0
= 23185 1
= 18 25
= 1 4618
refl 18926
law 23189
subst 23188 18926 1 18930 23190
subst 23187 1 18926 23191 4394
add0 8
law 23193
subst 23186 8 23182 23192 23194
mp 23183 23184 23195
+ 2845 6
= 23197 1
s 19
s 23133
= 23200 1
s 20
s 23131
= 23203 1
+ 17 9
+ 112 21701
= 23206 113
refl 23205
law 23208
subst 23207 9 21688 21709 23209
= 1 23206
addS 17 8
law 23212
subst 23211 23205 23202 23213 23209
subst 23204 23205 23177 23210 23214
= 23200 193
refl 23199
law 23217
subst 23216 19 20 2693 23218
subst 23201 23202 23177 23215 23219
addS 18 1
law 23221
subst 23198 23199 23177 23220 23222
intro 23223
gen 23224
mp 23180 23196 23225
gen 23226
gen 23227
mp 24 23175 23228
intro 23229
= 21688 18871
imp 14 23231
all 23232
= 18926 2
ind 14
+ 0 5
= 1 23236
refl 2
law 23238
subst 23237 2 1 22669 23239
subst 22647 1 2 23240 18930
mp 23234 23235 23241
s 13
= 1 18874
spec 11 1 2693
spec 10 5 23245
subst 23244 18871 23243 23246 18942
= 21701 193
refl 9
law 23249
subst 23248 8 13 2693 23250
subst 21702 23243 18871 23247 23251
subst 21942 9 18871 23252 21706
intro 23253
gen 23254
mp 23233 23242 23255
gen 23256
mp 16 23230 23257
intro 23258
+ 6 193
s 21688
= 23260 23261
imp 10 23262
all 23263
+ 193 0
= 23265 18927
ind 10
+ 6 0
= 23268 1
subst 21884 1 18926 23191 21906
add0 193
law 23271
subst 23269 193 18927 23270 23272
mp 23266 23267 23273
+ 168 6
= 23275 1
s 7
s 18877
= 23278 1
s 9
s 21701
= 23281 193
refl 23280
law 23283
subst 23282 9 21688 21709 23284
= 23278 193
refl 23277
law 23287
subst 23286 7 9 2693 23288
subst 23279 23280 23261 23285 23289
addS 6 1
law 23291
subst 23276 23277 23261 23290 23292
intro 23293
gen 23294
mp 23264 23274 23295
gen 23296
mp 12 23259 23297
intro 23298
+ 0 193
= 23300 193
imp 3 23301
all 23302
+ 0 0
= 23304 0
ind 3
mp 23305 23306 4486
+ 0 6
= 23308 1
s 2
s 23236
= 23311 193
refl 23310
law 23313
subst 23312 2 1 2693 23314
addS 0 1
law 23316
subst 23309 23310 193 23315 23317
intro 23318
gen 23319
mp 23303 23307 23320
mp 4 23299 23321"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 5
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part13.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 5 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n1 + (Nat.succ 0)) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n4) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n4 = 0)) → False)) → False) → ((n2 * (n1 + (Nat.succ 0))) = (n3 * n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (n1 + (Nat.succ 0)))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n1 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n4) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n4 = 0))) → ((n2 * (n1 + (Nat.succ 0))) = (n3 * n4)))))))))) :=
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
