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
z
s 1
+ 0 2
s 3
v n0
+ 4 5
= 6 0
bot
imp 7 8
all 9
imp 10 8
= 5 1
imp 11 12
+ 0 5
= 14 3
imp 15 8
all 16
imp 17 8
v n5
v n3
+ 19 20
+ 19 2
= 21 22
s 2
+ 24 5
v n1
* 2 26
s 27
= 25 28
imp 29 8
all 30
imp 31 8
* 5 28
+ 33 2
= 0 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 0
+ 42 5
v n10
+ 44 2
= 43 45
imp 46 8
all 47
imp 48 8
s 26
+ 50 5
* 42 20
s 52
= 51 53
imp 54 8
all 55
imp 56 8
v n4
* 5 53
+ 59 26
= 58 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 57 65
imp 66 8
* 42 26
s 68
+ 69 5
s 42
* 71 20
s 72
= 70 73
imp 74 8
all 75
imp 76 8
* 5 73
+ 78 68
= 58 79
imp 80 8
all 81
imp 82 8
imp 83 8
imp 77 84
imp 85 8
imp 67 86
imp 49 87
all 88
all 89
s 19
+ 91 5
v n8
+ 93 2
s 94
* 95 26
s 96
= 92 97
imp 98 8
all 99
imp 100 8
* 5 97
+ 102 19
= 0 103
imp 104 8
all 105
imp 106 8
imp 107 8
imp 101 108
imp 109 8
imp 110 8
imp 90 111
imp 112 8
imp 113 8
imp 41 114
imp 115 8
imp 116 8
all 117
imp 118 8
imp 119 8
all 120
imp 121 8
= 43 44
imp 123 8
all 124
imp 125 8
imp 126 87
all 127
all 128
s 58
+ 130 5
s 93
* 132 26
s 133
= 131 134
imp 135 8
all 136
imp 137 8
* 5 134
+ 139 58
= 0 140
imp 141 8
all 142
imp 143 8
imp 144 8
imp 138 145
imp 146 8
imp 147 8
imp 129 148
imp 149 8
imp 150 8
imp 41 151
imp 152 8
imp 153 8
all 154
imp 155 8
imp 156 8
all 157
imp 158 8
= 43 93
imp 160 8
all 161
imp 162 8
imp 163 87
all 164
all 165
s 20
+ 167 5
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 8
all 174
imp 175 8
* 5 172
+ 177 20
= 0 178
imp 179 8
all 180
imp 181 8
imp 182 8
imp 176 183
imp 184 8
imp 185 8
imp 166 186
imp 187 8
imp 188 8
imp 41 189
imp 190 8
imp 191 8
all 192
imp 193 8
imp 194 8
all 195
imp 196 8
* 26 5
* 198 58
= 199 0
imp 200 8
imp 197 201
imp 202 8
imp 203 8
imp 159 204
imp 205 8
imp 206 8
imp 122 207
imp 208 8
imp 209 8
imp 23 210
imp 211 8
imp 212 8
all 213
imp 214 8
imp 215 8
all 216
imp 217 8
imp 218 8
all 219
imp 220 8
imp 221 8
all 222
imp 223 8
imp 18 224
imp 225 8
imp 13 226
imp 227 8
+ 26 2
= 5 229
imp 228 230
all 231
all 232"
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
= 18 112
= 637 17
imp 1447 89
all 1448
imp 1449 89
imp 1450 191
= 25 127
imp 1452 89
all 1453
imp 1454 89
= 1177 597
imp 1348 1275
imp 1457 89
imp 1458 89
imp 1456 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 1470 89
all 1471
imp 1472 89
imp 1455 1473
imp 1474 89
imp 1451 1475
imp 1476 89
imp 1427 1477
imp 1446 1478
all 1479
all 1480
all 1481
all 1482
= 0 0
imp 186 1484
+ 127 112
= 1486 446
= 1046 1224
imp 1488 89
all 1489
imp 1490 89
+ 1229 446
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1221 1500
imp 1501 89
imp 1502 89
imp 258 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
= 169 798
imp 1512 89
all 1513
imp 1514 89
imp 1515 297
all 1516
all 1517
* 1022 5
s 1519
= 637 1520
imp 1521 89
all 1522
imp 1523 89
* 1 1520
+ 1525 127
= 17 1526
imp 1527 89
all 1528
imp 1529 89
imp 1530 89
imp 1524 1531
imp 1532 89
imp 1533 89
imp 1518 1534
imp 1535 89
imp 1536 89
imp 258 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
* 59 0
= 1546 17
imp 1547 89
imp 1146 1548
imp 1549 89
imp 1550 89
imp 1545 1551
imp 1552 89
imp 1553 89
imp 1511 1554
imp 1555 89
imp 1556 89
imp 1487 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 204 1571
imp 1572 89
imp 1485 1573
imp 1574 89
imp 186 1575
all 1576
all 1577
+ 380 17
= 1579 127
= 1046 127
imp 1581 89
all 1582
imp 1583 89
imp 1584 1306
= 128 446
imp 1586 89
all 1587
imp 1588 89
+ 597 112
= 1590 765
= 169 1047
imp 1592 89
all 1593
imp 1594 89
imp 1595 297
all 1596
all 1597
s 1179
* 1599 5
s 1600
= 1046 1601
imp 1602 89
all 1603
imp 1604 89
* 1 1601
+ 1606 446
= 17 1607
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
imp 1605 1612
imp 1613 89
imp 1614 89
imp 1598 1615
imp 1616 89
imp 1617 89
imp 258 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
all 1624
imp 1625 89
= 637 1323
imp 1627 89
all 1628
imp 1629 89
+ 1328 127
= 17 1631
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
imp 1630 1636
imp 1637 89
imp 1638 89
imp 1320 1639
imp 1640 89
imp 1641 89
imp 258 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 1378
imp 1651 89
imp 1652 89
imp 1626 1653
imp 1654 89
imp 1655 89
imp 1591 1656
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
imp 1667 89
all 1668
imp 1669 89
imp 1589 1670
imp 1671 89
imp 1585 1672
imp 1673 89
= 1046 636
imp 1675 89
all 1676
imp 1677 89
imp 1678 191
= 637 446
imp 1680 89
all 1681
imp 1682 89
+ 1022 112
= 1684 765
= 169 1085
imp 1686 89
all 1687
imp 1688 89
imp 1689 297
all 1690
all 1691
s 1321
* 1693 5
s 1694
= 637 1695
imp 1696 89
all 1697
imp 1698 89
* 1 1695
+ 1700 127
= 17 1701
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
imp 1699 1706
imp 1707 89
imp 1708 89
imp 1692 1709
imp 1710 89
imp 1711 89
imp 258 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 1272
imp 1721 89
imp 1722 89
imp 1626 1723
imp 1724 89
imp 1725 89
imp 1685 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1683 1740
imp 1741 89
imp 1679 1742
imp 1743 89
s 638
+ 1745 1
= 1746 636
imp 1747 89
all 1748
imp 1749 89
imp 1750 216
= 1684 1222
= 169 1048
imp 1753 89
all 1754
imp 1755 89
imp 1756 297
all 1757
all 1758
s 1599
* 1760 5
s 1761
= 1046 1762
imp 1763 89
all 1764
imp 1765 89
* 1 1762
+ 1767 446
= 17 1768
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
imp 1766 1773
imp 1774 89
imp 1775 89
imp 1759 1776
imp 1777 89
imp 1778 89
imp 258 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
+ 446 127
* 59 1788
= 1789 17
imp 1790 89
imp 1146 1791
imp 1792 89
imp 1793 89
imp 1720 1794
imp 1795 89
imp 1796 89
imp 1787 1797
imp 1798 89
imp 1799 89
imp 1752 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
imp 1808 89
all 1809
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 642 1814
imp 1815 89
imp 1751 1816
imp 1817 89
imp 1744 1818
imp 1674 1819
imp 1580 1820
all 1821
all 1822
all 1823
all 1824
all 1825
= 51 0
imp 180 1827
= 1486 127
= 1046 1520
imp 1830 89
all 1831
imp 1832 89
+ 1525 446
= 17 1834
imp 1835 89
all 1836
imp 1837 89
imp 1838 89
imp 1833 1839
imp 1840 89
imp 1841 89
imp 1518 1842
imp 1843 89
imp 1844 89
imp 258 1845
imp 1846 89
imp 1847 89
all 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
* 59 51
= 1854 17
imp 1855 89
imp 1146 1856
imp 1857 89
imp 1858 89
imp 1545 1859
imp 1860 89
imp 1861 89
imp 1853 1862
imp 1863 89
imp 1864 89
imp 1829 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1870 89
all 1871
imp 1872 89
imp 1873 89
all 1874
imp 1875 89
imp 1876 89
all 1877
imp 1878 89
imp 92 1879
imp 1880 89
imp 1828 1881
imp 1882 89
all 1883
= 637 380
imp 1885 89
all 1886
imp 1887 89
imp 1888 191
= 740 127
imp 1890 89
all 1891
imp 1892 89
+ 848 112
= 1894 597
= 169 1599
imp 1896 89
all 1897
imp 1898 89
imp 1899 297
all 1900
all 1901
s 1187
* 1903 5
s 1904
= 637 1905
imp 1906 89
all 1907
imp 1908 89
* 1 1905
+ 1910 127
= 17 1911
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
imp 1909 1916
imp 1917 89
imp 1918 89
imp 1902 1919
imp 1920 89
imp 1921 89
imp 258 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 1272
imp 1931 89
imp 1932 89
imp 1348 1933
imp 1934 89
imp 1935 89
imp 1895 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1893 1950
imp 1951 89
imp 1889 1952
imp 1953 89
+ 859 1
= 1955 380
imp 1956 89
all 1957
imp 1958 89
imp 1959 216
= 740 636
imp 1961 89
all 1962
imp 1963 89
= 1894 1022
= 1046 1695
imp 1966 89
all 1967
imp 1968 89
+ 1700 446
= 17 1970
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
imp 1969 1975
imp 1976 89
imp 1977 89
imp 1692 1978
imp 1979 89
imp 1980 89
imp 258 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
imp 1930 1794
imp 1990 89
imp 1991 89
imp 1989 1992
imp 1993 89
imp 1994 89
imp 1965 1995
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
imp 1964 2009
imp 2010 89
imp 1960 2011
imp 2012 89
imp 1954 2013
imp 1402 2014
all 2015
all 2016
all 2017
all 2018
= 7 0
imp 2020 89
all 2021
imp 2022 89
imp 2023 1827
+ 0 112
= 2025 127
= 637 245
imp 2027 89
all 2028
imp 2029 89
+ 250 127
= 17 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 89
imp 2030 2036
imp 2037 89
imp 2038 89
imp 300 2039
imp 2040 89
imp 2041 89
imp 258 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
all 2048
imp 2049 89
imp 2050 1859
imp 2051 89
imp 2052 89
imp 1853 2053
imp 2054 89
imp 2055 89
imp 2026 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
all 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 97 2070
imp 2071 89
imp 2024 2072
imp 2073 89
all 2074
= 7 51
imp 2076 89
all 2077
imp 2078 89
imp 2079 191
+ 51 112
= 2081 127
= 169 51
imp 2083 89
all 2084
imp 2085 89
imp 2086 297
all 2087
all 2088
* 242 5
s 2090
= 637 2091
imp 2092 89
all 2093
imp 2094 89
* 1 2091
+ 2096 127
= 17 2097
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 2095 2102
imp 2103 89
imp 2104 89
imp 2089 2105
imp 2106 89
imp 2107 89
imp 258 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 1272
imp 2117 89
imp 2118 89
imp 1853 2119
imp 2120 89
imp 2121 89
imp 2082 2122
imp 2123 89
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 326 2136
imp 2137 89
imp 2080 2138
imp 2139 89
all 2140
+ 17 51
s 2142
+ 2143 1
= 2144 51
imp 2145 89
all 2146
imp 2147 89
+ 5 51
= 2149 0
imp 2148 2150
= 313 2142
imp 2152 89
all 2153
imp 2154 89
+ 446 51
= 2081 2156
+ 1036 51
= 169 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 297
all 2163
all 2164
+ 765 51
s 2166
* 2167 5
s 2168
= 1046 2169
imp 2170 89
all 2171
imp 2172 89
* 1 2169
+ 2174 446
= 17 2175
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
imp 2173 2180
imp 2181 89
imp 2182 89
imp 2165 2183
imp 2184 89
imp 2185 89
imp 258 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
* 59 2156
= 2195 17
imp 2196 89
imp 1146 2197
imp 2198 89
imp 2199 89
imp 2116 2200
imp 2201 89
imp 2202 89
imp 2194 2203
imp 2204 89
imp 2205 89
imp 2157 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2155 2220
imp 2221 89
imp 2151 2222
imp 2223 89
imp 2148 191
imp 2194 2119
imp 2226 89
imp 2227 89
imp 2157 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
all 2240
imp 2241 89
imp 2155 2242
imp 2243 89
imp 2225 2244
imp 2245 89
+ 112 51
s 2247
+ 2248 1
= 2249 51
imp 2250 89
all 2251
imp 2252 89
imp 2253 1306
= 313 2247
imp 2255 89
all 2256
imp 2257 89
+ 590 51
= 2081 2259
+ 1179 51
= 169 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 297
all 2266
all 2267
+ 798 51
s 2269
* 2270 5
s 2271
= 1046 2272
imp 2273 89
all 2274
imp 2275 89
* 1 2272
+ 2277 446
= 17 2278
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
imp 2276 2283
imp 2284 89
imp 2285 89
imp 2268 2286
imp 2287 89
imp 2288 89
imp 258 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2116 1378
imp 2298 89
imp 2299 89
imp 2297 2300
imp 2301 89
imp 2302 89
imp 2260 2303
imp 2304 89
imp 2305 89
all 2306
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
imp 2258 2317
imp 2318 89
imp 2254 2319
imp 2320 89
imp 2253 191
imp 2297 2119
imp 2323 89
imp 2324 89
imp 2260 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
imp 2258 2339
imp 2340 89
imp 2322 2341
imp 2342 89
imp 2343 104
imp 2321 2344
+ 127 51
s 2346
+ 2347 1
= 2348 51
imp 2349 89
all 2350
imp 2351 89
imp 2352 1306
= 313 2346
imp 2354 89
all 2355
imp 2356 89
+ 597 51
= 2081 2358
+ 1084 51
= 169 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 297
all 2365
all 2366
s 2158
* 2368 5
s 2369
= 1046 2370
imp 2371 89
all 2372
imp 2373 89
* 1 2370
+ 2375 446
= 17 2376
imp 2377 89
all 2378
imp 2379 89
imp 2380 89
imp 2374 2381
imp 2382 89
imp 2383 89
imp 2367 2384
imp 2385 89
imp 2386 89
imp 258 2387
imp 2388 89
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 2300
imp 2396 89
imp 2397 89
imp 2359 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 2357 2412
imp 2413 89
imp 2353 2414
imp 2415 89
imp 2352 191
imp 2395 2119
imp 2418 89
imp 2419 89
imp 2359 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2357 2434
imp 2435 89
imp 2417 2436
imp 2437 89
imp 2438 104
imp 2416 2439
all 2440
s 2156
+ 2442 1
= 2443 112
imp 2444 89
all 2445
imp 2446 89
imp 2447 1306
= 113 2156
imp 2449 89
all 2450
imp 2451 89
= 1312 2166
+ 1047 51
= 169 2454
imp 2455 89
all 2456
imp 2457 89
imp 2458 297
all 2459
all 2460
s 2261
* 2462 5
s 2463
= 1046 2464
imp 2465 89
all 2466
imp 2467 89
* 1 2464
+ 2469 446
= 17 2470
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
imp 2468 2475
imp 2476 89
imp 2477 89
imp 2461 2478
imp 2479 89
imp 2480 89
imp 258 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 1381
imp 2490 89
imp 2491 89
imp 2453 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2503 89
all 2504
imp 2505 89
imp 2452 2506
imp 2507 89
imp 2448 2508
imp 2509 89
imp 2447 191
imp 2489 1406
imp 2512 89
imp 2513 89
imp 2453 2514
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
imp 2525 89
all 2526
imp 2527 89
imp 2452 2528
imp 2529 89
imp 2511 2530
imp 2531 89
imp 2532 104
imp 2510 2533
all 2534
all 2535
hyp
spec 1432 2149 2537
spec 2536 51 2538
spec 2441 1 2539
spec 2345 2149 2540
= 2144 17
imp 2542 89
all 2543
imp 2544 89
imp 2545 191
= 25 2142
imp 2547 89
all 2548
imp 2549 89
= 1177 2156
imp 2194 1275
imp 2552 89
imp 2553 89
imp 2551 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2550 2568
imp 2569 89
imp 2546 2570
imp 2571 89
= 2149 2149
= 2142 2142
= 2249 112
imp 2575 89
all 2576
imp 2577 89
imp 2578 191
= 113 2247
imp 2580 89
all 2581
imp 2582 89
= 1312 2259
imp 2297 1406
imp 2585 89
imp 2586 89
imp 2584 2587
imp 2588 89
imp 2589 89
all 2590
imp 2591 89
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2583 2601
imp 2602 89
imp 2579 2603
imp 2604 89
imp 2605 2343
imp 2574 2606
= 135 2247
= 2348 127
imp 2609 89
all 2610
imp 2611 89
imp 2612 191
= 128 2346
imp 2614 89
all 2615
imp 2616 89
= 1590 2358
imp 1650 1272
imp 2619 89
imp 2620 89
imp 2395 2621
imp 2622 89
imp 2623 89
imp 2618 2624
imp 2625 89
imp 2626 89
all 2627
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
imp 2617 2638
imp 2639 89
imp 2613 2640
imp 2641 89
= 2348 17
imp 2643 89
all 2644
imp 2645 89
imp 2646 191
= 25 2346
imp 2648 89
all 2649
imp 2650 89
= 1177 2358
imp 2395 1275
imp 2653 89
imp 2654 89
imp 2652 2655
imp 2656 89
imp 2657 89
all 2658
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
imp 2651 2669
imp 2670 89
imp 2647 2671
imp 2672 89
imp 2642 2673
imp 2608 2674
all 2675
= 18 2346
= 2443 17
imp 2678 89
all 2679
imp 2680 89
imp 2681 191
= 25 2156
imp 2683 89
all 2684
imp 2685 89
= 1177 2166
imp 2489 1275
imp 2688 89
imp 2689 89
imp 2687 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 2686 2704
imp 2705 89
imp 2682 2706
imp 2707 89
imp 2532 2708
imp 2677 2709
all 2710
all 2711
spec 1482 2149 2537
spec 2712 5 2713
spec 2676 51 2714
spec 2607 1 2715
refl 2149
law 2717
mp 2573 2716 2718
mp 2572 2719 2537
mp 2246 2541 2720
spec 2140 2149 2537
mp 2224 2721 2722
intro 2723
gen 2724
gen 2725
intro 2726
s 6
+ 2728 1
= 2729 51
imp 2730 89
all 2731
imp 2732 89
= 193 0
imp 2733 2734
= 2081 636
= 169 1187
imp 2737 89
all 2738
imp 2739 89
imp 2740 297
all 2741
all 2742
s 1022
* 2744 5
s 2745
= 1046 2746
imp 2747 89
all 2748
imp 2749 89
* 1 2746
+ 2751 446
= 17 2752
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
imp 2750 2757
imp 2758 89
imp 2759 89
imp 2743 2760
imp 2761 89
imp 2762 89
imp 258 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
* 59 636
= 2772 17
imp 2773 89
imp 1146 2774
imp 2775 89
imp 2776 89
imp 2116 2777
imp 2778 89
imp 2779 89
imp 2771 2780
imp 2781 89
imp 2782 89
imp 2736 2783
imp 2784 89
imp 2785 89
all 2786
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
imp 317 2797
imp 2798 89
imp 2735 2799
imp 2800 89
imp 2140 2801
all 2802
= 313 51
imp 2804 89
all 2805
imp 2806 89
imp 2807 1484
= 313 0
imp 2809 89
all 2810
imp 2811 89
= 2081 0
= 1046 245
imp 2814 89
all 2815
imp 2816 89
+ 250 446
= 17 2818
imp 2819 89
all 2820
imp 2821 89
imp 2822 89
imp 2817 2823
imp 2824 89
imp 2825 89
imp 300 2826
imp 2827 89
imp 2828 89
imp 258 2829
imp 2830 89
imp 2831 89
all 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2116 1551
imp 2838 89
imp 2839 89
imp 2837 2840
imp 2841 89
imp 2842 89
imp 2813 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 89
all 2855
imp 2856 89
imp 2812 2857
imp 2858 89
imp 2808 2859
imp 2860 89
ind 2140
imp 326 1484
imp 216 89
all 2864
imp 2865 89
= 1486 0
imp 2837 1554
imp 2868 89
imp 2869 89
imp 2867 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2866 2884
imp 2885 89
imp 2863 2886
imp 2887 89
imp 326 2888
spec 1577 0 2537
spec 2889 51 2890
spec 92 51 2537
mp 2807 2891 2892
mp 2861 2862 2893
+ 281 1
= 2895 51
imp 2896 89
all 2897
imp 2898 89
imp 2899 191
= 313 168
imp 2901 89
all 2902
imp 2903 89
= 2081 638
= 169 1321
imp 2906 89
all 2907
imp 2908 89
imp 2909 297
all 2910
all 2911
s 1222
* 2913 5
s 2914
= 1046 2915
imp 2916 89
all 2917
imp 2918 89
* 1 2915
+ 2920 446
= 17 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2919 2926
imp 2927 89
imp 2928 89
imp 2912 2929
imp 2930 89
imp 2931 89
imp 258 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 2119
imp 2941 89
imp 2942 89
imp 2905 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2904 2957
imp 2958 89
imp 2900 2959
imp 2960 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2537
spec 14 51 2965
= 1 2149
= 2149 1
+ 1 0
s 2969
+ 5 0
s 2971
= 2972 193
add0 1
law 2974
refl 2970
law 2976
subst 2973 2969 1 2975 2977
addS 1 0
law 2979
subst 2968 2970 193 2978 2980
refl 2964
law 2982
subst 2967 2964 193 2981 2983
subst 2963 2964 313 2966 2984
refl 193
law 2986
subst 2962 193 313 2985 2987
imp 262 1827
= 2 17
imp 2990 89
all 2991
imp 2992 89
= 2025 446
imp 1511 2053
imp 2995 89
imp 2996 89
imp 2994 2997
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
imp 2993 3011
imp 3012 89
imp 2989 3013
imp 3014 89
imp 2086 191
= 2081 446
imp 1511 2119
imp 3018 89
imp 3019 89
imp 3017 3020
imp 3021 89
imp 3022 89
all 3023
imp 3024 89
imp 3025 89
all 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 322 3034
imp 3035 89
imp 3016 3036
imp 3037 89
imp 2899 2809
+ 51 127
* 59 3040
= 3041 17
imp 3042 89
imp 1146 3043
imp 3044 89
imp 3045 89
imp 2116 3046
imp 3047 89
imp 3048 89
imp 2940 3049
imp 3050 89
imp 3051 89
imp 2905 3052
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
imp 2904 3066
imp 3067 89
imp 3039 3068
imp 3069 89
imp 3038 3070
imp 3015 3071
= 740 0
imp 3073 89
all 3074
imp 3075 89
imp 3076 1306
= 2 112
imp 3078 89
all 3079
imp 3080 89
= 2025 590
imp 2050 1378
imp 3083 89
imp 3084 89
imp 1214 3085
imp 3086 89
imp 3087 89
imp 3082 3088
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 3096 89
all 3097
imp 3098 89
imp 3099 89
all 3100
imp 3101 89
imp 3081 3102
imp 3103 89
imp 3077 3104
imp 3105 89
= 740 51
imp 3107 89
all 3108
imp 3109 89
imp 3110 191
= 2081 590
imp 1214 2119
imp 3113 89
imp 3114 89
imp 3112 3115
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
imp 571 3129
imp 3130 89
imp 3111 3131
imp 3132 89
s 380
+ 3134 1
= 3135 51
imp 3136 89
all 3137
imp 3138 89
imp 3139 216
= 313 380
imp 3141 89
all 3142
imp 3143 89
= 2081 848
= 1046 1905
imp 3146 89
all 3147
imp 3148 89
+ 1910 446
= 17 3150
imp 3151 89
all 3152
imp 3153 89
imp 3154 89
imp 3149 3155
imp 3156 89
imp 3157 89
imp 1902 3158
imp 3159 89
imp 3160 89
imp 258 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 2116 1794
imp 3170 89
imp 3171 89
imp 3169 3172
imp 3173 89
imp 3174 89
imp 3145 3175
imp 3176 89
imp 3177 89
all 3178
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
imp 3144 3189
imp 3190 89
imp 3140 3191
imp 3192 89
imp 3133 3193
imp 3106 3194
all 3195
spec 2018 1 2537
spec 2017 0 3197
spec 3196 51 3198
spec 3072 1 3199
spec 2074 1 2537
mp 2074 3200 3201
mp 2140 3202 2537
subst 2961 313 193 2988 3203
intro 3204
gen 3205
mp 2803 2894 3206
mp 2141 2727 3207
intro 3208
spec 892 1 2537
* 55 51
= 3211 1
+ 0 5
= 3213 5
+ 0 17
= 3215 17
= 3211 5
imp 3076 1827
imp 1214 2053
imp 3219 89
imp 3220 89
imp 3082 3221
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
imp 3081 3235
imp 3236 89
imp 3218 3237
imp 3238 89
imp 3217 3239
imp 978 3240
imp 312 3241
imp 1016 3242
imp 3216 3243
= 2025 112
= 1046 1121
imp 3246 89
all 3247
imp 3248 89
+ 1126 446
= 17 3250
imp 3251 89
all 3252
imp 3253 89
imp 3254 89
imp 3249 3255
imp 3256 89
imp 3257 89
imp 1119 3258
imp 3259 89
imp 3260 89
imp 258 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
= 637 0
imp 3270 89
all 3271
imp 3272 89
imp 3273 1827
= 2 127
imp 3275 89
all 3276
imp 3277 89
= 2025 597
imp 1348 2053
imp 3280 89
imp 3281 89
imp 3279 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3278 3296
imp 3297 89
imp 3274 3298
imp 3299 89
imp 1855 3300
imp 1146 3301
imp 2050 3302
imp 3269 3303
imp 3245 3304
all 3305
+ 0 127
= 3307 127
= 740 1520
imp 3309 89
all 3310
imp 3311 89
+ 1525 112
= 17 3313
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
imp 3312 3318
imp 3319 89
imp 3320 89
imp 1518 3321
imp 3322 89
imp 3323 89
imp 258 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 3329 89
all 3330
imp 3331 89
= 1046 0
imp 3333 89
all 3334
imp 3335 89
imp 3336 1827
= 2 446
imp 3338 89
all 3339
imp 3340 89
= 2025 765
imp 1626 2053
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
imp 1855 3363
imp 3332 3364
imp 2050 3365
imp 1853 3366
imp 3308 3367
all 3368
all 3369
+ 848 1
= 3371 0
imp 3372 89
all 3373
imp 3374 89
imp 3375 1827
= 2 590
imp 3377 89
all 3378
imp 3379 89
= 2025 798
= 1046 1087
imp 3382 89
all 3383
imp 3384 89
+ 1092 446
= 17 3386
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
imp 3385 3391
imp 3392 89
imp 3393 89
imp 1083 3394
imp 3395 89
imp 3396 89
imp 258 3397
imp 3398 89
imp 3399 89
all 3400
imp 3401 89
imp 3402 89
all 3403
imp 3404 89
imp 3405 2053
imp 3406 89
imp 3407 89
imp 3381 3408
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
imp 3419 89
all 3420
imp 3421 89
imp 3380 3422
imp 3423 89
imp 3376 3424
imp 3425 89
imp 1855 3426
imp 1146 3427
imp 2050 3428
imp 1511 3429
imp 2994 3430
all 3431
all 3432
all 3433
= 1023 0
imp 3435 89
all 3436
imp 3437 89
imp 3438 1028
= 2 597
imp 3440 89
all 3441
imp 3442 89
= 2025 1036
imp 2050 1152
imp 3445 89
imp 3446 89
imp 1075 3447
imp 3448 89
imp 3449 89
imp 3444 3450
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
imp 3461 89
all 3462
imp 3463 89
imp 3443 3464
imp 3465 89
imp 3439 3466
imp 3467 89
imp 1251 3468
imp 1146 3469
imp 2050 3470
imp 1214 3471
imp 3082 3472
all 3473
all 3474
all 3475
all 3476
+ 1222 1
= 3478 590
imp 3479 89
all 3480
imp 3481 89
imp 3482 1028
= 1030 765
imp 3484 89
all 3485
imp 3486 89
= 1035 1179
v n16
= 169 3489
imp 3490 89
all 3491
imp 3492 89
imp 3493 297
all 3494
all 3495
s 1076
* 3497 5
s 3498
= 1046 3499
imp 3500 89
all 3501
imp 3502 89
* 1 3499
+ 3504 446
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
imp 258 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
imp 3524 1155
imp 3525 89
imp 3526 89
imp 3488 3527
imp 3528 89
imp 3529 89
all 3530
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
imp 3487 3541
imp 3542 89
imp 3483 3543
imp 3544 89
imp 1251 3545
imp 1146 3546
imp 1249 3547
imp 1348 3548
imp 1456 3549
all 3550
all 3551
all 3552
all 3553
all 3554
spec 1444 5 2537
spec 3555 0 3556
spec 3477 51 3557
spec 3434 5 3558
spec 3370 1 3559
spec 3306 51 3560
spec 3244 1 3561
spec 3 5 2537
mp 3214 3562 3563
mp 847 3564 2537
mp 312 3565 2537
mp 847 3566 2537
* 244 51
= 3568 1
spec 53 1 2537
= 3568 52
spec 56 1 2537
refl 3211
law 3573
subst 3571 55 1 3572 3574
subst 3569 52 1 3570 3575
mp 3212 3567 3576
mp 3015 2537 3577
intro 3578
gen 3579
mp 891 3210 3580
intro 3581
dne 3582
gen 3583
mp 2075 3209 3584
intro 3585
imp 1305 89
= 112 17
imp 3588 89
= 17 112
imp 3590 89
= 112 1
imp 3592 89
= 637 5
imp 3594 89
all 3595
imp 3596 89
imp 3593 3597
imp 710 3598
spec 210 17 2537
spec 3599 112 3600
= 1046 5
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
= 8 446
imp 3607 89
all 3608
imp 3609 89
imp 3606 3610
spec 240 112 2537
spec 3611 17 3612
mp 3587 3613 2537
mp 1311 3601 3614
= 1 112
refl 17
law 3617
subst 3616 17 112 2537 3618
mp 3588 2537 3619
intro 3620
mp 3591 3615 3621
= 18 0
imp 1750 3623
+ 590 446
* 59 3625
= 3626 17
imp 3627 89
imp 1146 3628
imp 3629 89
imp 3630 89
imp 1720 3631
imp 3632 89
imp 3633 89
imp 1787 3634
imp 3635 89
imp 3636 89
imp 1752 3637
imp 3638 89
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 642 3651
imp 3652 89
imp 3624 3653
imp 3654 89
imp 1678 1306
imp 1720 1378
imp 3657 89
imp 3658 89
imp 1626 3659
imp 3660 89
imp 3661 89
imp 1685 3662
imp 3663 89
imp 3664 89
all 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 1683 3676
imp 3677 89
imp 3656 3678
imp 3679 89
= 17 0
imp 1584 3681
* 59 590
= 3683 17
imp 3684 89
imp 1146 3685
imp 3686 89
imp 3687 89
imp 1650 3688
imp 3689 89
imp 3690 89
imp 1626 3691
imp 3692 89
imp 3693 89
imp 1591 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
imp 3699 89
all 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 1589 3708
imp 3709 89
imp 3682 3710
imp 3711 89
+ 636 5
= 3713 446
= 3371 446
imp 3715 89
all 3716
imp 3717 89
= 112 0
imp 3718 3719
+ 446 1
= 3721 590
imp 3722 89
all 3723
imp 3724 89
+ 765 112
= 3726 798
= 637 1601
imp 3728 89
all 3729
imp 3730 89
+ 1606 127
= 17 3732
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
imp 3731 3737
imp 3738 89
imp 3739 89
imp 1598 3740
imp 3741 89
imp 3742 89
imp 258 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
* 59 597
= 3752 17
imp 3753 89
imp 1146 3754
imp 3755 89
imp 3756 89
imp 3751 3757
imp 3758 89
imp 3759 89
imp 3405 3760
imp 3761 89
imp 3762 89
imp 3727 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3725 3777
imp 3778 89
imp 3720 3779
imp 3780 89
= 3371 638
imp 3782 89
all 3783
imp 3784 89
imp 3785 191
= 1046 590
imp 3787 89
all 3788
imp 3789 89
+ 1222 112
= 3791 798
= 637 1762
imp 3793 89
all 3794
imp 3795 89
+ 1767 127
= 17 3797
imp 3798 89
all 3799
imp 3800 89
imp 3801 89
imp 3796 3802
imp 3803 89
imp 3804 89
imp 1759 3805
imp 3806 89
imp 3807 89
imp 258 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 1272
imp 3817 89
imp 3818 89
imp 3405 3819
imp 3820 89
imp 3821 89
imp 3792 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3790 3836
imp 3837 89
imp 3786 3838
imp 3839 89
s 848
+ 3841 1
= 3842 638
imp 3843 89
all 3844
imp 3845 89
= 113 0
imp 3846 3847
= 1046 848
imp 3849 89
all 3850
imp 3851 89
= 3791 1187
= 169 3497
imp 3854 89
all 3855
imp 3856 89
imp 3857 297
all 3858
all 3859
s 1085
* 3861 5
s 3862
= 1046 3863
imp 3864 89
all 3865
imp 3866 89
* 1 3863
+ 3868 446
= 17 3869
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
imp 3867 3874
imp 3875 89
imp 3876 89
imp 3860 3877
imp 3878 89
imp 3879 89
imp 258 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
+ 597 127
* 59 3889
= 3890 17
imp 3891 89
imp 1146 3892
imp 3893 89
imp 3894 89
imp 3816 3895
imp 3896 89
imp 3897 89
imp 3888 3898
imp 3899 89
imp 3900 89
imp 3853 3901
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
imp 3912 89
all 3913
imp 3914 89
imp 3852 3915
imp 3916 89
imp 3848 3917
imp 3918 89
imp 3840 3919
imp 3781 3920
imp 3714 3921
+ 638 17
= 3923 590
imp 1027 1306
imp 1112 1378
imp 3926 89
imp 3927 89
imp 1075 3928
imp 3929 89
imp 3930 89
imp 1037 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
imp 1034 3945
imp 3946 89
imp 3925 3947
imp 3948 89
= 1023 848
imp 3950 89
all 3951
imp 3952 89
imp 3953 191
= 3371 597
imp 3955 89
all 3956
imp 3957 89
+ 1187 112
= 3959 1036
= 637 3863
imp 3961 89
all 3962
imp 3963 89
+ 3868 127
= 17 3965
imp 3966 89
all 3967
imp 3968 89
imp 3969 89
imp 3964 3970
imp 3971 89
imp 3972 89
imp 3860 3973
imp 3974 89
imp 3975 89
imp 258 3976
imp 3977 89
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
all 3982
imp 3983 89
imp 3984 1272
imp 3985 89
imp 3986 89
imp 1075 3987
imp 3988 89
imp 3989 89
imp 3960 3990
imp 3991 89
imp 3992 89
all 3993
imp 3994 89
imp 3995 89
all 3996
imp 3997 89
imp 3998 89
all 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 3958 4004
imp 4005 89
imp 3954 4006
imp 4007 89
+ 2744 1
= 4009 848
imp 4010 89
all 4011
imp 4012 89
imp 4013 216
= 3371 1022
imp 4015 89
all 4016
imp 4017 89
= 3959 1321
s 1038
= 169 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 297
all 4025
all 4026
s 1048
* 4028 5
s 4029
= 1046 4030
imp 4031 89
all 4032
imp 4033 89
* 1 4030
+ 4035 446
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4034 4041
imp 4042 89
imp 4043 89
imp 4027 4044
imp 4045 89
imp 4046 89
imp 258 4047
imp 4048 89
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
all 4053
imp 4054 89
imp 3984 1794
imp 4056 89
imp 4057 89
imp 4055 4058
imp 4059 89
imp 4060 89
imp 4019 4061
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
imp 4072 89
all 4073
imp 4074 89
imp 4018 4075
imp 4076 89
imp 4014 4077
imp 4078 89
imp 4008 4079
imp 3949 4080
imp 3924 4081
all 4082
+ 848 17
= 4084 597
= 3478 597
imp 4086 89
all 4087
imp 4088 89
imp 4089 1306
+ 597 1
= 4091 765
imp 4092 89
all 4093
imp 4094 89
+ 1036 112
= 4096 1179
= 637 1050
imp 4098 89
all 4099
imp 4100 89
+ 1055 127
= 17 4102
imp 4103 89
all 4104
imp 4105 89
imp 4106 89
imp 4101 4107
imp 4108 89
imp 4109 89
imp 1045 4110
imp 4111 89
imp 4112 89
imp 258 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 1378
imp 4122 89
imp 4123 89
imp 3524 4124
imp 4125 89
imp 4126 89
imp 4097 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4095 4141
imp 4142 89
imp 4090 4143
imp 4144 89
= 3478 1022
imp 4146 89
all 4147
imp 4148 89
imp 4149 191
= 1023 765
imp 4151 89
all 4152
imp 4153 89
+ 1321 112
= 4155 1179
= 637 4030
imp 4157 89
all 4158
imp 4159 89
+ 4035 127
= 17 4161
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
imp 4160 4166
imp 4167 89
imp 4168 89
imp 4027 4169
imp 4170 89
imp 4171 89
imp 258 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 1272
imp 4181 89
imp 4182 89
imp 3524 4183
imp 4184 89
imp 4185 89
imp 4156 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
all 4198
imp 4199 89
imp 4154 4200
imp 4201 89
imp 4150 4202
imp 4203 89
+ 2913 1
= 4205 1022
imp 4206 89
all 4207
imp 4208 89
imp 4209 216
= 1023 1222
imp 4211 89
all 4212
imp 4213 89
= 4155 1599
s 3489
= 169 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 297
all 4221
all 4222
s 3497
* 4224 5
s 4225
= 1046 4226
imp 4227 89
all 4228
imp 4229 89
* 1 4226
+ 4231 446
= 17 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 89
imp 4230 4237
imp 4238 89
imp 4239 89
imp 4223 4240
imp 4241 89
imp 4242 89
imp 258 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 4180 1794
imp 4252 89
imp 4253 89
imp 4251 4254
imp 4255 89
imp 4256 89
imp 4215 4257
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
imp 4268 89
all 4269
imp 4270 89
imp 4214 4271
imp 4272 89
imp 4210 4273
imp 4274 89
imp 4204 4275
imp 4145 4276
imp 4085 4277
all 4278
all 4279
= 1579 765
+ 1187 1
= 4282 127
imp 4283 89
all 4284
imp 4285 89
imp 4286 1306
= 128 798
imp 4288 89
all 4289
imp 4290 89
= 1590 1084
v n17
= 169 4293
imp 4294 89
all 4295
imp 4296 89
imp 4297 297
all 4298
all 4299
* 4020 5
s 4301
= 1046 4302
imp 4303 89
all 4304
imp 4305 89
* 1 4302
+ 4307 446
= 17 4308
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
imp 4306 4313
imp 4314 89
imp 4315 89
imp 4300 4316
imp 4317 89
imp 4318 89
imp 258 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 1653
imp 4328 89
imp 4329 89
imp 4292 4330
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
imp 4291 4344
imp 4345 89
imp 4287 4346
imp 4347 89
= 4282 636
imp 4349 89
all 4350
imp 4351 89
imp 4352 191
= 637 798
imp 4354 89
all 4355
imp 4356 89
= 1684 1084
imp 4327 1723
imp 4359 89
imp 4360 89
imp 4358 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
all 4373
imp 4374 89
imp 4357 4375
imp 4376 89
imp 4353 4377
imp 4378 89
+ 1903 1
= 4380 636
imp 4381 89
all 4382
imp 4383 89
imp 4384 216
= 637 1187
imp 4386 89
all 4387
imp 4388 89
= 1684 1085
s 4293
= 169 4391
imp 4392 89
all 4393
imp 4394 89
imp 4395 297
all 4396
all 4397
s 4020
* 4399 5
s 4400
= 1046 4401
imp 4402 89
all 4403
imp 4404 89
* 1 4401
+ 4406 446
= 17 4407
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
imp 4405 4412
imp 4413 89
imp 4414 89
imp 4398 4415
imp 4416 89
imp 4417 89
imp 258 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 1797
imp 4427 89
imp 4428 89
imp 4390 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4389 4443
imp 4444 89
imp 4385 4445
imp 4446 89
imp 4379 4447
imp 4348 4448
imp 4281 4449
all 4450
all 4451
all 4452
spec 1825 127 2537
spec 4453 112 4454
spec 4280 1 4455
spec 4083 17 4456
spec 3922 5 4457
mp 1890 4458 2537
mp 3712 4459 2537
mp 3680 4460 2537
mp 3655 2537 4461
intro 4462
gen 4463
mp 1892 3622 4464
intro 4465
dne 4466
mp 2013 2537 4467
intro 4468
imp 1750 191
imp 1787 1723
imp 4471 89
imp 4472 89
imp 1752 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 642 4487
imp 4488 89
imp 4470 4489
imp 4490 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 4495 89
all 4496
imp 4497 89
imp 4498 1827
= 113 112
imp 4500 89
all 4501
imp 4502 89
= 1312 590
imp 1372 1859
imp 4505 89
imp 4506 89
imp 1214 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
all 4513
imp 4514 89
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4503 4524
imp 4525 89
imp 4499 4526
imp 4527 89
imp 4498 1306
imp 1214 1381
imp 4530 89
imp 4531 89
imp 4504 4532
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
imp 4503 4546
imp 4547 89
imp 4529 4548
imp 4549 89
= 637 127
imp 4551 89
all 4552
imp 4553 89
imp 4554 3681
= 128 127
imp 4556 89
all 4557
imp 4558 89
= 1590 597
imp 1348 3691
imp 4561 89
imp 4562 89
imp 4560 4563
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
imp 4559 4577
imp 4578 89
imp 4555 4579
imp 4580 89
imp 4554 191
imp 1348 2621
imp 4583 89
imp 4584 89
imp 4560 4585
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
imp 4596 89
all 4597
imp 4598 89
imp 4559 4599
imp 4600 89
imp 4582 4601
imp 4602 89
= 17 1
imp 4603 4604
imp 4581 4605
= 1046 446
imp 4607 89
all 4608
imp 4609 89
imp 4610 1306
= 3721 446
imp 4612 89
all 4613
imp 4614 89
= 3726 765
imp 3751 1378
imp 4617 89
imp 4618 89
imp 1626 4619
imp 4620 89
imp 4621 89
imp 4616 4622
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
imp 4615 4636
imp 4637 89
imp 4611 4638
imp 4639 89
imp 4610 191
imp 3751 1272
imp 4642 89
imp 4643 89
imp 1626 4644
imp 4645 89
imp 4646 89
imp 4616 4647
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
imp 4615 4661
imp 4662 89
imp 4641 4663
imp 4664 89
imp 4665 104
imp 4640 4666
all 4667
= 3371 112
imp 4669 89
all 4670
imp 4671 89
imp 4672 1306
= 113 590
imp 4674 89
all 4675
imp 4676 89
= 1312 798
imp 3405 1381
imp 4679 89
imp 4680 89
imp 4678 4681
imp 4682 89
imp 4683 89
all 4684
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
imp 4677 4695
imp 4696 89
imp 4673 4697
imp 4698 89
imp 4672 191
imp 3405 1406
imp 4701 89
imp 4702 89
imp 4678 4703
imp 4704 89
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
all 4712
imp 4713 89
imp 4714 89
all 4715
imp 4716 89
imp 4677 4717
imp 4718 89
imp 4700 4719
imp 4720 89
imp 4721 104
imp 4699 4722
all 4723
all 4724
spec 1432 17 2537
spec 4725 17 4726
spec 4668 5 4727
spec 4606 51 4728
= 7 127
imp 4730 89
all 4731
imp 4732 89
imp 4733 3681
= 1590 127
imp 1853 3691
imp 4736 89
imp 4737 89
imp 4735 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 710 4752
imp 4753 89
imp 4734 4754
imp 4755 89
subst 4756 112 17 2537 2537
mp 4550 4729 4757
spec 1883 17 2537
mp 4528 4758 4759
refl 5
law 4761
subst 4494 5 51 4760 4762
= 1 5
imp 1744 191
imp 1678 4765
= 3371 17
imp 4767 89
all 4768
imp 4769 89
imp 4770 191
= 25 590
imp 4772 89
all 4773
imp 4774 89
= 1177 798
imp 3405 1275
imp 4777 89
imp 4778 89
imp 4776 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4775 4793
imp 4794 89
imp 4771 4795
imp 4796 89
imp 4797 191
imp 4770 4798
all 4799
spec 1300 112 2537
spec 4800 168 4801
spec 4766 1 4802
= 7 636
imp 4804 89
all 4805
imp 4806 89
= 1 127
refl 112
law 4809
subst 4808 112 17 2537 4810
spec 92 168 2537
subst 4807 17 112 4811 4812
mp 1888 4803 4813
mp 1954 4814 2537
refl 1
law 4816
subst 4764 1 0 4815 4817
add0 51
law 4819
subst 2804 0 1 4818 4820
subst 4493 51 5 4763 4821
refl 8
law 4823
subst 4492 8 51 4822 4824
imp 4807 1827
= 1684 127
imp 1720 1859
imp 4828 89
imp 4829 89
imp 1853 4830
imp 4831 89
imp 4832 89
imp 4827 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
all 4845
imp 4846 89
imp 3597 4847
imp 4848 89
imp 4826 4849
imp 4850 89
= 380 193
refl 168
law 4853
subst 4852 17 112 4811 4854
spec 1883 168 2537
subst 4851 168 380 4855 4856
subst 4491 51 8 4825 4857
mp 2013 2537 4858
intro 4859
mp 3589 4469 4860
intro 4861
dne 4862
mp 2013 2537 4863
intro 4864
= 13 0
imp 1584 191
imp 1626 2621
imp 4868 89
imp 4869 89
imp 1591 4870
imp 4871 89
imp 4872 89
all 4873
imp 4874 89
imp 4875 89
all 4876
imp 4877 89
imp 4878 89
all 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 1589 4884
imp 4885 89
imp 4867 4886
imp 4887 89
imp 4888 191
imp 1584 4889
spec 4800 17 4801
spec 4890 5 4891
mp 1305 4892 2537
mp 1402 4893 2537
subst 4494 5 0 4894 4762
= 2 0
= 113 380
imp 4897 89
all 4898
imp 4899 89
imp 710 3605
imp 1584 4901
= 3371 5
imp 4903 89
all 4904
imp 4905 89
imp 108 4906
imp 4770 4907
all 4908
spec 125 380 2537
spec 4909 17 4910
spec 4902 168 4911
mp 1305 4912 2537
spec 102 17 2537
mp 4900 4913 4914
mp 1888 4803 4915
mp 1954 4916 2537
subst 4764 1 0 4917 4817
add0 0
law 4919
subst 4896 0 1 4918 4920
subst 4866 0 5 4895 4921
subst 4492 8 0 4922 4824
= 1746 5
imp 4924 89
all 4925
imp 4926 89
imp 4927 1484
= 8 638
imp 4929 89
all 4930
imp 4931 89
= 1486 1222
imp 1787 1554
imp 4934 89
imp 4935 89
imp 4933 4936
imp 4937 89
imp 4938 89
all 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
all 4948
imp 4949 89
imp 4932 4950
imp 4951 89
imp 4928 4952
imp 4953 89
imp 4927 4954
spec 1577 380 2537
spec 4955 168 4956
= 1746 6
imp 4958 89
all 4959
imp 4960 89
imp 3605 4961
spec 175 380 2537
spec 4962 17 4963
mp 1305 4964 2537
mp 1959 4957 4965
subst 4491 0 8 4923 4966
mp 2013 2537 4967
intro 4968
mp 3587 4865 4969
intro 4970
dne 4971
intro 4972
intro 4973
gen 4974
gen 4975
gen 4976
gen 4977
mp 2019 3586 4978
intro 4979
= 169 17
imp 4981 89
all 4982
imp 4983 89
imp 4984 1827
= 25 17
imp 4986 89
all 4987
imp 4988 89
= 1177 446
imp 1249 1859
imp 4991 89
imp 4992 89
imp 1511 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 4989 5010
imp 5011 89
imp 4985 5012
imp 5013 89
* 52 51
= 5015 1
= 2971 5
+ 17 0
= 5018 17
= 1854 5
imp 5020 4528
imp 917 5021
imp 1016 5022
imp 1016 5023
imp 5019 5024
+ 112 0
= 5026 112
= 637 1121
imp 5028 89
all 5029
imp 5030 89
+ 1126 127
= 17 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5031 5037
imp 5038 89
imp 5039 89
imp 1119 5040
imp 5041 89
imp 5042 89
imp 258 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 4554 1827
imp 1650 1859
imp 5053 89
imp 5054 89
imp 1348 5055
imp 5056 89
imp 5057 89
imp 4560 5058
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
imp 4559 5072
imp 5073 89
imp 5052 5074
imp 5075 89
imp 1855 5076
imp 917 5077
imp 5051 5078
imp 3269 5079
imp 5027 5080
all 5081
+ 127 0
= 5083 127
imp 4610 1827
imp 3751 1859
imp 5086 89
imp 5087 89
imp 1626 5088
imp 5089 89
imp 5090 89
imp 4616 5091
imp 5092 89
imp 5093 89
all 5094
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
imp 4615 5105
imp 5106 89
imp 5085 5107
imp 5108 89
imp 1855 5109
imp 917 5110
imp 1545 5111
imp 1853 5112
imp 5084 5113
all 5114
all 5115
= 3371 590
imp 5117 89
all 5118
imp 5119 89
imp 5120 1827
= 1030 590
imp 5122 89
all 5123
imp 5124 89
= 1035 798
imp 1112 1859
imp 5127 89
imp 5128 89
imp 3405 5129
imp 5130 89
imp 5131 89
imp 5126 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 5125 5146
imp 5147 89
imp 5121 5148
imp 5149 89
imp 1855 5150
imp 1146 5151
imp 1249 5152
imp 1511 5153
imp 4990 5154
all 5155
all 5156
all 5157
= 1023 597
imp 5159 89
all 5160
imp 5161 89
imp 5162 1028
= 4091 597
imp 5164 89
all 5165
imp 5166 89
= 4096 1036
imp 4121 1152
imp 5169 89
imp 5170 89
imp 1075 5171
imp 5172 89
imp 5173 89
imp 5168 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
imp 5182 89
all 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5167 5188
imp 5189 89
imp 5163 5190
imp 5191 89
imp 1251 5192
imp 1146 5193
imp 1372 5194
imp 1214 5195
imp 4504 5196
all 5197
all 5198
all 5199
all 5200
spec 3555 5 3556
spec 5201 51 5202
spec 5158 0 5203
spec 5116 1 5204
spec 5082 1 5205
spec 5025 51 5206
add0 5
law 5208
mp 5017 5207 5209
mp 847 5210 2537
mp 847 5211 2537
mp 312 5212 2537
* 5 51
* 5214 51
= 5215 1
= 5215 52
refl 5015
law 5218
subst 5217 52 1 3570 5219
subst 5216 52 1 3570 5220
mp 5016 5213 5221
mp 5014 2537 5222
intro 5223
gen 5224
mp 891 3210 5225
intro 5226
dne 5227
gen 5228
mp 1884 4980 5229
intro 5230
= 740 1224
imp 5232 89
all 5233
imp 5234 89
+ 1229 112
= 17 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 5235 5241
imp 5242 89
imp 5243 89
imp 1221 5244
imp 5245 89
imp 5246 89
imp 258 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 5255 89
all 5256
spec 892 127 2537
imp 3846 3623
imp 3816 3631
imp 5260 89
imp 5261 89
imp 3888 5262
imp 5263 89
imp 5264 89
imp 3853 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
all 5271
imp 5272 89
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 3852 5279
imp 5280 89
imp 5259 5281
imp 5282 89
+ 112 17
= 5284 0
imp 4013 5285
+ 597 590
* 59 5287
= 5288 17
imp 5289 89
imp 1146 5290
imp 5291 89
imp 5292 89
imp 3984 5293
imp 5294 89
imp 5295 89
imp 4055 5296
imp 5297 89
imp 5298 89
imp 4019 5299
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
imp 4018 5313
imp 5314 89
imp 5286 5315
imp 5316 89
imp 4209 2867
+ 765 597
* 59 5319
= 5320 17
imp 5321 89
imp 1146 5322
imp 5323 89
imp 5324 89
imp 4180 5325
imp 5326 89
imp 5327 89
imp 4251 5328
imp 5329 89
imp 5330 89
imp 4215 5331
imp 5332 89
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 4214 5345
imp 5346 89
imp 5318 5347
imp 5348 89
* 638 1
* 1120 5350
* 5351 1486
* 1022 17
= 5352 5353
* 1222 112
s 5355
+ 5356 1
= 5357 2915
imp 5358 89
all 5359
imp 5360 89
+ 2920 5355
= 17 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
imp 5361 5367
imp 5368 89
imp 5369 89
imp 2912 5370
imp 5371 89
imp 5372 89
imp 258 5373
imp 5374 89
imp 5375 89
all 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
* 1187 127
s 5382
+ 5383 1
= 5384 1905
imp 5385 89
all 5386
imp 5387 89
+ 1910 5382
= 17 5389
imp 5390 89
all 5391
imp 5392 89
imp 5393 89
imp 5388 5394
imp 5395 89
imp 5396 89
imp 1902 5397
imp 5398 89
imp 5399 89
imp 258 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 89
all 5406
imp 5407 89
* 1321 446
s 5409
+ 5410 1
= 5411 1695
imp 5412 89
all 5413
imp 5414 89
+ 1700 5409
= 17 5416
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
imp 5415 5421
imp 5422 89
imp 5423 89
imp 1692 5424
imp 5425 89
imp 5426 89
imp 258 5427
imp 5428 89
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
all 5433
imp 5434 89
+ 848 638
= 5436 1022
+ 1022 848
= 5438 1222
* 1599 590
s 5440
+ 5441 1
= 5442 1762
imp 5443 89
all 5444
imp 5445 89
+ 1767 5440
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5454 89
imp 1759 5455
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
= 740 1905
imp 5467 89
all 5468
imp 5469 89
+ 1910 112
= 17 5471
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
imp 5470 5476
imp 5477 89
imp 5478 89
imp 1902 5479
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
* 5353 1
* 5491 1788
= 5492 5355
= 4380 1222
imp 5494 89
all 5495
imp 5496 89
= 1788 0
imp 5497 5498
= 3478 1187
imp 5500 89
all 5501
imp 5502 89
+ 1599 112
= 5504 1085
= 637 4226
imp 5506 89
all 5507
imp 5508 89
+ 4231 127
= 17 5510
imp 5511 89
all 5512
imp 5513 89
imp 5514 89
imp 5509 5515
imp 5516 89
imp 5517 89
imp 4223 5518
imp 5519 89
imp 5520 89
imp 258 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
+ 798 765
* 59 5530
= 5531 17
imp 5532 89
imp 1146 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 5538 89
imp 4426 5539
imp 5540 89
imp 5541 89
imp 5505 5542
imp 5543 89
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
imp 5503 5556
imp 5557 89
imp 5499 5558
imp 5559 89
imp 5493 5560
imp 5490 5561
imp 5435 5562
imp 5466 5563
imp 5439 5564
+ 1222 1022
= 5566 1187
* 1085 597
s 5568
+ 5569 1
= 5570 3863
imp 5571 89
all 5572
imp 5573 89
+ 3868 5568
= 17 5575
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
imp 5574 5580
imp 5581 89
imp 5582 89
imp 3860 5583
imp 5584 89
imp 5585 89
imp 258 5586
imp 5587 89
imp 5588 89
all 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
= 740 1695
imp 5595 89
all 5596
imp 5597 89
+ 1700 112
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 1692 5607
imp 5608 89
imp 5609 89
imp 258 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
= 3626 5382
+ 1693 1
= 5620 1187
imp 5621 89
all 5622
imp 5623 89
= 3625 0
imp 5624 5625
= 4282 1321
imp 5627 89
all 5628
imp 5629 89
+ 1085 112
= 5631 1048
v n18
s 5633
= 169 5634
imp 5635 89
all 5636
imp 5637 89
imp 5638 297
all 5639
all 5640
s 4216
* 5642 5
s 5643
= 1046 5644
imp 5645 89
all 5646
imp 5647 89
* 1 5644
+ 5649 446
= 17 5650
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
imp 5648 5655
imp 5656 89
imp 5657 89
imp 5641 5658
imp 5659 89
imp 5660 89
imp 258 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
= 637 4401
imp 5670 89
all 5671
imp 5672 89
+ 4406 127
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 4398 5682
imp 5683 89
imp 5684 89
imp 258 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
+ 1036 798
* 59 5694
= 5695 17
imp 5696 89
imp 1146 5697
imp 5698 89
imp 5699 89
imp 5693 5700
imp 5701 89
imp 5702 89
imp 5669 5703
imp 5704 89
imp 5705 89
imp 5632 5706
imp 5707 89
imp 5708 89
all 5709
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
imp 5630 5720
imp 5721 89
imp 5626 5722
imp 5723 89
imp 5619 5724
imp 5618 5725
imp 3816 5726
imp 5594 5727
imp 5567 5728
all 5729
+ 1187 1222
= 5731 1321
= 740 1762
imp 5733 89
all 5734
imp 5735 89
+ 1767 112
= 17 5737
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
imp 5736 5742
imp 5743 89
imp 5744 89
imp 1759 5745
imp 5746 89
imp 5747 89
imp 258 5748
imp 5749 89
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
all 5754
imp 5755 89
+ 1760 1
= 5757 1321
imp 5758 89
all 5759
imp 5760 89
= 5287 0
imp 5761 5762
+ 1321 1
= 5764 1599
imp 5765 89
all 5766
imp 5767 89
+ 1048 112
= 5769 3497
v n19
s 5771
= 169 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 297
all 5777
all 5778
s 4391
* 5780 5
s 5781
= 1046 5782
imp 5783 89
all 5784
imp 5785 89
* 1 5782
+ 5787 446
= 17 5788
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
imp 5786 5793
imp 5794 89
imp 5795 89
imp 5779 5796
imp 5797 89
imp 5798 89
imp 258 5799
imp 5800 89
imp 5801 89
all 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
= 637 5644
imp 5808 89
all 5809
imp 5810 89
+ 5649 127
= 17 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5811 5817
imp 5818 89
imp 5819 89
imp 5641 5820
imp 5821 89
imp 5822 89
imp 258 5823
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
+ 1179 1036
* 59 5832
= 5833 17
imp 5834 89
imp 1146 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
imp 5840 89
imp 5807 5841
imp 5842 89
imp 5843 89
imp 5770 5844
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 5849 89
all 5850
imp 5851 89
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5768 5858
imp 5859 89
imp 5763 5860
imp 5861 89
imp 5289 5862
imp 5756 5863
imp 3984 5864
imp 4055 5865
imp 5732 5866
all 5867
all 5868
+ 3861 1
= 5870 1599
imp 5871 89
all 5872
imp 5873 89
= 5319 0
imp 5874 5875
+ 1599 1
= 5877 1085
imp 5878 89
all 5879
imp 5880 89
+ 3497 112
= 5882 4020
v n20
s 5884
= 169 5885
imp 5886 89
all 5887
imp 5888 89
imp 5889 297
all 5890
all 5891
s 5634
* 5893 5
s 5894
= 1046 5895
imp 5896 89
all 5897
imp 5898 89
* 1 5895
+ 5900 446
= 17 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 89
imp 5892 5909
imp 5910 89
imp 5911 89
imp 258 5912
imp 5913 89
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
all 5918
imp 5919 89
= 637 5782
imp 5921 89
all 5922
imp 5923 89
+ 5787 127
= 17 5925
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
imp 5924 5930
imp 5931 89
imp 5932 89
imp 5779 5933
imp 5934 89
imp 5935 89
imp 258 5936
imp 5937 89
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
all 5942
imp 5943 89
+ 1084 1179
* 59 5945
= 5946 17
imp 5947 89
imp 1146 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5920 5954
imp 5955 89
imp 5956 89
imp 5883 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
all 5966
imp 5967 89
imp 5968 89
all 5969
imp 5970 89
imp 5881 5971
imp 5972 89
imp 5876 5973
imp 5974 89
imp 5321 5975
imp 1146 5976
imp 4180 5977
imp 4251 5978
imp 4215 5979
all 5980
all 5981
all 5982
+ 4028 1
= 5984 1085
imp 5985 89
all 5986
imp 5987 89
imp 5988 1028
+ 1085 1
= 5990 1048
imp 5991 89
all 5992
imp 5993 89
+ 4020 112
= 5995 4216
v n21
s 5997
= 169 5998
imp 5999 89
all 6000
imp 6001 89
imp 6002 297
all 6003
all 6004
s 5772
* 6006 5
s 6007
= 1046 6008
imp 6009 89
all 6010
imp 6011 89
* 1 6008
+ 6013 446
= 17 6014
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
imp 6012 6019
imp 6020 89
imp 6021 89
imp 6005 6022
imp 6023 89
imp 6024 89
imp 258 6025
imp 6026 89
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
all 6031
imp 6032 89
= 637 5895
imp 6034 89
all 6035
imp 6036 89
+ 5900 127
= 17 6038
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
imp 6037 6043
imp 6044 89
imp 6045 89
imp 5892 6046
imp 6047 89
imp 6048 89
imp 258 6049
imp 6050 89
imp 6051 89
all 6052
imp 6053 89
imp 6054 89
all 6055
imp 6056 89
imp 6057 1152
imp 6058 89
imp 6059 89
imp 6033 6060
imp 6061 89
imp 6062 89
imp 5996 6063
imp 6064 89
imp 6065 89
all 6066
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
imp 5994 6077
imp 6078 89
imp 5989 6079
imp 6080 89
imp 1251 6081
imp 1146 6082
imp 5529 6083
imp 4426 6084
imp 5505 6085
all 6086
all 6087
all 6088
all 6089
= 1177 1048
+ 4224 1
= 6092 590
imp 6093 89
all 6094
imp 6095 89
imp 6096 1028
= 1030 3497
imp 6098 89
all 6099
imp 6100 89
= 1035 4391
v n22
s 6103
= 169 6104
imp 6105 89
all 6106
imp 6107 89
imp 6108 297
all 6109
all 6110
s 5885
* 6112 5
s 6113
= 1046 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 446
= 17 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 6127 89
imp 6111 6128
imp 6129 89
imp 6130 89
imp 258 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6136 89
all 6137
imp 6138 89
imp 6139 1155
imp 6140 89
imp 6141 89
imp 6102 6142
imp 6143 89
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
all 6151
imp 6152 89
imp 6153 89
all 6154
imp 6155 89
imp 6101 6156
imp 6157 89
imp 6097 6158
imp 6159 89
imp 1251 6160
imp 1146 6161
imp 1249 6162
imp 5669 6163
imp 6091 6164
all 6165
all 6166
all 6167
all 6168
all 6169
spec 1444 1022 2537
spec 6170 848 6171
spec 6090 1486 6172
spec 5983 638 6173
spec 5869 5353 6174
spec 5730 1120 6175
spec 5565 5350 6176
= 5438 1
+ 848 446
s 6179
+ 1022 590
s 6181
= 6182 193
refl 6180
law 6184
subst 6183 6179 597 2537 6185
+ 446 590
+ 51 6187
+ 51 6188
= 1 6182
= 6182 1
+ 6188 51
+ 590 597
+ 51 6193
+ 6194 51
= 6195 1
+ 6187 51
+ 51 6197
+ 6193 51
+ 51 6199
= 6200 313
= 6199 1
+ 51 590
+ 446 6203
+ 590 313
+ 51 1030
= 6205 6206
+ 597 8
+ 5 4091
= 6208 6209
all 6210
spec 34 446 2537
spec 6211 51 6212
spec 6207 590 6213
+ 446 2259
+ 590 2358
= 6216 1030
+ 1 597
= 4091 6218
spec 15 590 2537
spec 6219 51 6220
refl 6215
law 6222
subst 6217 2259 6203 6221 6223
+ 6193 1
+ 590 4091
= 6225 6226
+ 597 5
+ 6228 1
= 6229 6208
all 6230
spec 23 446 2537
spec 6231 590 6232
spec 6227 51 6233
subst 6202 6215 6204 6224 6234
subst 6202 6204 6188 6214 6235
refl 6198
law 6237
subst 6201 6197 6188 6236 6238
+ 6194 1
+ 51 6225
= 6240 6241
+ 51 5
+ 6243 1
+ 51 8
= 6244 6245
all 6246
spec 23 51 2537
spec 6247 6187 6248
spec 6242 51 6249
subst 6196 6198 6189 6239 6250
s 6188
= 1 6195
+ 6188 0
s 6254
+ 6194 0
s 6256
= 6257 193
add0 6188
law 6259
refl 6255
law 6261
subst 6258 6254 6188 6260 6262
addS 6188 0
law 6264
subst 6196 6255 6252 6263 6265
refl 6192
law 6267
subst 6253 6192 6252 6266 6268
= 6181 1
+ 6203 446
+ 51 597
+ 6272 590
= 6273 1
+ 51 3625
+ 51 5287
= 6276 313
spec 6219 446 6220
refl 6275
law 6279
subst 6277 3625 6187 6278 6280
+ 6272 1
+ 51 4091
= 6282 6283
spec 6247 590 6248
spec 6284 446 6285
subst 6274 6275 6188 6281 6286
+ 1 590
= 6181 6288
= 1022 1
= 1 2358
= 2358 1
+ 590 0
s 6293
+ 597 0
s 6295
= 6296 193
add0 590
law 6298
refl 6294
law 6300
subst 6297 6293 590 6299 6301
addS 590 0
law 6303
subst 6292 6294 848 6302 6304
refl 2259
law 6306
subst 6291 2259 848 6305 6307
subst 6290 2259 6203 6221 6308
refl 6179
law 6310
subst 6289 848 6203 6309 6311
subst 6270 6271 6188 6287 6312
subst 6183 6179 6188 6313 6185
subst 6191 6252 6192 6269 6314
subst 6191 6192 6189 6251 6315
subst 6190 6180 6189 6316 6185
+ 51 446
+ 6203 6318
+ 6272 6203
= 6320 1
+ 590 6318
+ 51 6322
+ 597 6203
+ 51 6324
= 6325 313
= 6324 1
+ 597 313
= 6328 6283
+ 765 8
+ 765 1
+ 5 6331
= 6330 6332
all 6333
spec 34 590 2537
spec 6334 51 6335
spec 6329 446 6336
subst 6327 6275 6188 6281 6337
refl 6323
law 6339
subst 6326 6322 6188 6338 6340
spec 6284 6318 6285
subst 6321 6323 6189 6341 6342
+ 6203 638
+ 6272 848
= 6345 6282
= 848 1
= 1030 6288
spec 15 446 2537
spec 6348 51 6349
= 1 2259
= 2259 1
+ 446 0
s 6353
= 6294 193
add0 446
law 6356
refl 6354
law 6358
subst 6355 6353 446 6357 6359
addS 446 0
law 6361
subst 6352 6354 638 6360 6362
refl 2156
law 6364
subst 6351 2156 638 6363 6365
subst 6347 2156 6318 6350 6366
refl 6344
law 6368
subst 6346 638 6318 6367 6369
+ 1 848
= 5438 6371
refl 5436
law 6373
subst 6372 848 6203 6309 6374
subst 6178 6344 6319 6370 6375
subst 6178 6319 6189 6343 6376
subst 6178 6189 6180 6317 6377
subst 6178 6180 1022 6186 6378
mp 5437 6177 6379
= 740 1601
imp 6381 89
all 6382
imp 6383 89
+ 1606 112
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
imp 1598 6393
imp 6394 89
imp 6395 89
imp 258 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
* 1599 112
s 6405
+ 6406 1
= 6407 1762
imp 6408 89
all 6409
imp 6410 89
+ 1767 6405
= 17 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6411 6417
imp 6418 89
imp 6419 89
imp 1759 6420
imp 6421 89
imp 6422 89
imp 258 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6404 6431
spec 888 597 2537
spec 6432 17 6433
mp 1348 6434 2537
mp 5435 6380 6435
= 740 1323
imp 6437 89
all 6438
imp 6439 89
+ 1328 112
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 1320 6449
imp 6450 89
imp 6451 89
imp 258 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
* 1321 112
s 6461
+ 6462 1
= 6463 1695
imp 6464 89
all 6465
imp 6466 89
+ 1700 6461
= 17 6468
imp 6469 89
all 6470
imp 6471 89
imp 6472 89
imp 6467 6473
imp 6474 89
imp 6475 89
imp 1692 6476
imp 6477 89
imp 6478 89
imp 258 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
all 6485
imp 6486 89
imp 6460 6487
spec 888 590 2537
spec 6488 5 6489
mp 1372 6490 2537
mp 5408 6436 6491
= 740 1189
imp 6493 89
all 6494
imp 6495 89
+ 1194 112
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6496 6502
imp 6503 89
imp 6504 89
imp 1186 6505
imp 6506 89
imp 6507 89
imp 258 6508
imp 6509 89
imp 6510 89
all 6511
imp 6512 89
imp 6513 89
all 6514
imp 6515 89
* 1187 112
s 6517
+ 6518 1
= 6519 1905
imp 6520 89
all 6521
imp 6522 89
+ 1910 6517
= 17 6524
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 6523 6529
imp 6530 89
imp 6531 89
imp 1902 6532
imp 6533 89
imp 6534 89
imp 258 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6516 6543
spec 888 446 2537
spec 6544 1 6545
mp 5255 6546 2537
mp 5381 6492 6547
* 5353 1120
* 6549 1788
= 6550 1
* 5 5350
* 6552 127
* 848 6553
* 1120 1
* 6555 112
* 638 6556
+ 6554 6557
* 17 1120
* 6559 446
* 1022 6560
* 5353 5
* 6562 127
* 848 6563
+ 6561 6564
= 6565 1
* 848 17
* 638 17
+ 6567 6568
* 1022 112
* 848 112
+ 6570 6571
* 193 112
= 6572 6573
= 1 765
= 1 6181
subst 6576 6179 597 2537 6311
refl 597
law 6578
subst 6575 597 6179 6577 6579
= 6572 1
* 17 446
* 17 590
+ 6582 6583
+ 17 6584
+ 17 6585
* 6180 17
* 6182 112
= 1 6588
= 6588 1
* 6189 17
+ 51 6194
* 6592 112
= 6593 1
* 51 17
* 6188 17
+ 6595 6596
* 51 112
* 6194 112
+ 6598 6599
= 6600 1
+ 17 6596
+ 112 6599
= 6603 113
= 6599 1
* 6187 17
+ 6595 6606
* 6193 112
+ 6598 6608
= 6609 1
+ 17 6606
+ 112 6608
= 6612 113
= 6608 1
* 446 17
* 590 17
+ 6615 6616
* 590 112
* 597 112
+ 6618 6619
= 6620 1
+ 6582 6616
* 112 590
+ 6623 6619
+ 6623 1
= 6624 6625
* 597 1
* 1 597
= 6627 6628
spec 66 590 2537
spec 6629 17 6630
refl 6622
law 6632
subst 6626 6616 6583 6631 6633
+ 1 6619
= 6620 6635
* 590 1
* 1 590
= 6637 6638
spec 66 446 2537
spec 6639 17 6640
refl 6617
law 6642
subst 6636 6615 6582 6641 6643
subst 6621 6622 6584 6634 6644
* 6193 1
+ 6637 6627
= 6646 6647
* 6228 1
+ 6627 59
= 6649 6650
all 6651
spec 80 446 2537
spec 6652 590 6653
spec 6648 17 6654
subst 6614 6617 6584 6645 6655
refl 6611
law 6657
subst 6613 6606 6584 6656 6658
+ 1 6608
= 6609 6660
spec 56 17 2537
refl 6607
law 6663
subst 6661 6595 17 6662 6664
subst 6610 6611 6585 6659 6665
* 6194 1
+ 55 6646
= 6667 6668
* 6243 1
+ 55 59
= 6670 6671
all 6672
spec 80 51 2537
spec 6673 6187 6674
spec 6669 17 6675
subst 6605 6607 6585 6666 6676
refl 6602
law 6678
subst 6604 6596 6585 6677 6679
+ 1 6599
= 6600 6681
refl 6597
law 6683
subst 6682 6595 17 6662 6684
subst 6601 6602 6586 6680 6685
* 6592 1
+ 55 6667
= 6687 6688
spec 6673 6188 6674
spec 6689 17 6690
subst 6594 6597 6586 6686 6691
* 1 112
= 6588 6693
refl 6587
law 6695
subst 6694 6180 6189 6316 6696
subst 6590 6591 6586 6692 6697
subst 6589 6587 6586 6698 6696
+ 17 6583
+ 17 6582
+ 6700 6701
* 112 597
+ 112 6703
+ 112 6623
+ 6704 6705
= 6706 1
+ 6583 6701
+ 17 6708
+ 6703 6705
+ 112 6710
= 6711 113
= 6710 1
+ 6583 6582
+ 17 6714
+ 6703 6623
+ 112 6716
= 6717 113
+ 6703 1
+ 1 6703
= 6719 6720
spec 15 6583 2537
spec 6721 6582 6722
refl 6715
law 6724
subst 6718 6714 6584 6723 6725
+ 6703 113
+ 112 6719
= 6727 6728
* 127 765
+ 6730 8
+ 6730 1
+ 5 6732
= 6731 6733
all 6734
spec 34 6583 2537
spec 6735 17 6736
spec 6729 6582 6737
subst 6713 6715 6585 6726 6738
refl 6709
law 6740
subst 6712 6708 6585 6739 6741
+ 6704 1
= 6743 6728
+ 127 5
+ 6745 1
+ 127 8
= 6746 6747
all 6748
spec 23 17 2537
spec 6749 6583 6750
spec 6744 6701 6751
subst 6707 6709 6586 6742 6752
+ 6700 6568
+ 6704 6571
= 6755 6743
= 6571 1
* 6318 17
* 6203 112
= 6759 1
+ 6595 6615
+ 6598 6618
= 6762 1
+ 17 6615
+ 112 6618
= 6765 113
refl 6764
law 6767
subst 6766 6615 6582 6641 6768
+ 1 6618
= 6762 6770
refl 6761
law 6772
subst 6771 6595 17 6662 6773
subst 6763 6764 6701 6769 6774
* 6203 1
+ 55 6637
= 6776 6777
spec 6673 446 6674
spec 6778 17 6779
subst 6760 6761 6701 6775 6780
= 6571 6693
refl 6568
law 6783
subst 6782 638 6318 6367 6784
subst 6757 6758 6701 6781 6785
refl 6754
law 6787
subst 6756 6568 6701 6786 6788
+ 1 6571
= 6572 6790
= 6570 1
* 6203 17
* 6272 112
= 6794 1
+ 6595 6616
+ 6598 6619
= 6797 1
+ 17 6616
+ 112 6619
= 6800 113
refl 6799
law 6802
subst 6801 6616 6583 6631 6803
= 6797 6635
refl 6796
law 6806
subst 6805 6595 17 6662 6807
subst 6798 6799 6700 6804 6808
* 6272 1
+ 55 6627
= 6810 6811
spec 6673 590 6674
spec 6812 17 6813
subst 6795 6796 6700 6809 6814
= 6570 6693
refl 6567
law 6817
subst 6816 848 6203 6309 6818
subst 6792 6793 6700 6815 6819
refl 6569
law 6821
subst 6791 6567 6700 6820 6822
subst 6581 6754 6702 6789 6823
subst 6581 6702 6586 6753 6824
subst 6581 6586 6587 6699 6825
subst 6574 6179 597 6580 6826
* 1022 1
+ 6828 6564
= 6829 6572
= 1 6560
+ 590 638
= 6832 597
imp 4089 1028
imp 3524 5171
imp 6835 89
imp 6836 89
imp 4097 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
all 6843
imp 6844 89
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
all 6849
imp 6850 89
imp 4095 6851
imp 6852 89
imp 6834 6853
imp 6854 89
= 4282 765
imp 6856 89
all 6857
imp 6858 89
= 446 0
imp 6859 6860
= 6331 798
imp 6862 89
all 6863
imp 6864 89
+ 1179 112
= 6866 1084
= 637 3499
imp 6868 89
all 6869
imp 6870 89
+ 3504 127
= 17 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6871 6877
imp 6878 89
imp 6879 89
imp 3496 6880
imp 6881 89
imp 6882 89
imp 258 6883
imp 6884 89
imp 6885 89
all 6886
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
* 59 798
= 6892 17
imp 6893 89
imp 1146 6894
imp 6895 89
imp 6896 89
imp 6891 6897
imp 6898 89
imp 6899 89
imp 4327 6900
imp 6901 89
imp 6902 89
imp 6867 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6865 6917
imp 6918 89
imp 6861 6919
imp 6920 89
+ 597 848
= 6922 765
= 3371 1601
imp 6924 89
all 6925
imp 6926 89
+ 1606 590
= 17 6928
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 6927 6933
imp 6934 89
imp 6935 89
imp 1598 6936
imp 6937 89
imp 6938 89
imp 258 6939
imp 6940 89
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
all 6945
imp 6946 89
* 70 446
= 6948 112
imp 5490 6949
imp 1348 6950
imp 6947 6951
imp 6923 6952
imp 6921 6953
= 5764 798
imp 6955 89
all 6956
imp 6957 89
= 590 0
imp 6958 6959
+ 798 1
= 6961 1036
imp 6962 89
all 6963
imp 6964 89
+ 1084 112
= 6966 1047
= 169 5633
imp 6968 89
all 6969
imp 6970 89
imp 6971 297
all 6972
all 6973
* 4216 5
s 6975
= 1046 6976
imp 6977 89
all 6978
imp 6979 89
* 1 6976
+ 6981 446
= 17 6982
imp 6983 89
all 6984
imp 6985 89
imp 6986 89
imp 6980 6987
imp 6988 89
imp 6989 89
imp 6974 6990
imp 6991 89
imp 6992 89
imp 258 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
= 637 4302
imp 7002 89
all 7003
imp 7004 89
+ 4307 127
= 17 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7005 7011
imp 7012 89
imp 7013 89
imp 4300 7014
imp 7015 89
imp 7016 89
imp 258 7017
imp 7018 89
imp 7019 89
all 7020
imp 7021 89
imp 7022 89
all 7023
imp 7024 89
* 59 1036
= 7026 17
imp 7027 89
imp 1146 7028
imp 7029 89
imp 7030 89
imp 7025 7031
imp 7032 89
imp 7033 89
imp 7001 7034
imp 7035 89
imp 7036 89
imp 6967 7037
imp 7038 89
imp 7039 89
all 7040
imp 7041 89
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 6965 7051
imp 7052 89
imp 6960 7053
imp 7054 89
+ 765 1022
= 7056 798
= 1023 1087
imp 7058 89
all 7059
imp 7060 89
+ 1092 597
= 17 7062
imp 7063 89
all 7064
imp 7065 89
imp 7066 89
imp 7061 7067
imp 7068 89
imp 7069 89
imp 1083 7070
imp 7071 89
imp 7072 89
imp 258 7073
imp 7074 89
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
= 3683 127
imp 5618 7082
imp 3751 7083
imp 7081 7084
imp 7057 7085
imp 7055 7086
all 7087
= 5877 1036
imp 7089 89
all 7090
imp 7091 89
= 597 0
imp 7092 7093
+ 1036 1
= 7095 1179
imp 7096 89
all 7097
imp 7098 89
+ 1047 112
= 7100 1076
= 169 5771
imp 7102 89
all 7103
imp 7104 89
imp 7105 297
all 7106
all 7107
* 4391 5
s 7109
= 1046 7110
imp 7111 89
all 7112
imp 7113 89
* 1 7110
+ 7115 446
= 17 7116
imp 7117 89
all 7118
imp 7119 89
imp 7120 89
imp 7114 7121
imp 7122 89
imp 7123 89
imp 7108 7124
imp 7125 89
imp 7126 89
imp 258 7127
imp 7128 89
imp 7129 89
all 7130
imp 7131 89
imp 7132 89
all 7133
imp 7134 89
= 637 6976
imp 7136 89
all 7137
imp 7138 89
+ 6981 127
= 17 7140
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
imp 7139 7145
imp 7146 89
imp 7147 89
imp 6974 7148
imp 7149 89
imp 7150 89
imp 258 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
all 7157
imp 7158 89
* 59 1179
= 7160 17
imp 7161 89
imp 1146 7162
imp 7163 89
imp 7164 89
imp 7159 7165
imp 7166 89
imp 7167 89
imp 7135 7168
imp 7169 89
imp 7170 89
imp 7101 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
all 7183
imp 7184 89
imp 7099 7185
imp 7186 89
imp 7094 7187
imp 7188 89
+ 798 1222
= 7190 1036
imp 5756 3753
imp 1112 7192
imp 1075 7193
imp 7191 7194
imp 7189 7195
all 7196
all 7197
= 5990 1179
imp 7199 89
all 7200
imp 7201 89
= 765 0
imp 7202 7203
+ 1179 1
= 7205 1084
imp 7206 89
all 7207
imp 7208 89
+ 1076 112
= 7210 1038
= 169 5884
imp 7212 89
all 7213
imp 7214 89
imp 7215 297
all 7216
all 7217
* 5634 5
s 7219
= 1046 7220
imp 7221 89
all 7222
imp 7223 89
* 1 7220
+ 7225 446
= 17 7226
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
imp 7224 7231
imp 7232 89
imp 7233 89
imp 7218 7234
imp 7235 89
imp 7236 89
imp 258 7237
imp 7238 89
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
all 7243
imp 7244 89
= 637 7110
imp 7246 89
all 7247
imp 7248 89
+ 7115 127
= 17 7250
imp 7251 89
all 7252
imp 7253 89
imp 7254 89
imp 7249 7255
imp 7256 89
imp 7257 89
imp 7108 7258
imp 7259 89
imp 7260 89
imp 258 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
* 59 1084
= 7270 17
imp 7271 89
imp 1146 7272
imp 7273 89
imp 7274 89
imp 7269 7275
imp 7276 89
imp 7277 89
imp 7245 7278
imp 7279 89
imp 7280 89
imp 7211 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
all 7293
imp 7294 89
imp 7209 7295
imp 7296 89
imp 7204 7297
imp 7298 89
imp 1146 1148
imp 4121 7300
imp 3524 7301
imp 4097 7302
imp 7299 7303
all 7304
all 7305
all 7306
+ 1048 1
= 7308 1084
imp 7309 89
all 7310
imp 7311 89
imp 7312 1028
+ 1084 1
= 7314 1047
imp 7315 89
all 7316
imp 7317 89
+ 1038 112
= 7319 3489
= 169 5997
imp 7321 89
all 7322
imp 7323 89
imp 7324 297
all 7325
all 7326
* 5772 5
s 7328
= 1046 7329
imp 7330 89
all 7331
imp 7332 89
* 1 7329
+ 7334 446
= 17 7335
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
imp 7333 7340
imp 7341 89
imp 7342 89
imp 7327 7343
imp 7344 89
imp 7345 89
imp 258 7346
imp 7347 89
imp 7348 89
all 7349
imp 7350 89
imp 7351 89
all 7352
imp 7353 89
= 637 7220
imp 7355 89
all 7356
imp 7357 89
+ 7225 127
= 17 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 89
imp 7358 7364
imp 7365 89
imp 7366 89
imp 7218 7367
imp 7368 89
imp 7369 89
imp 258 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
imp 7378 1152
imp 7379 89
imp 7380 89
imp 7354 7381
imp 7382 89
imp 7383 89
imp 7320 7384
imp 7385 89
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
all 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
imp 7318 7398
imp 7399 89
imp 7313 7400
imp 7401 89
imp 6891 1252
imp 4327 7403
imp 6867 7404
imp 7402 7405
all 7406
all 7407
all 7408
all 7409
+ 3497 1
= 7411 590
imp 7412 89
all 7413
imp 7414 89
imp 7415 1028
= 1030 1076
imp 7417 89
all 7418
imp 7419 89
= 1035 4293
= 169 6103
imp 7422 89
all 7423
imp 7424 89
imp 7425 297
all 7426
all 7427
* 5885 5
s 7429
= 1046 7430
imp 7431 89
all 7432
imp 7433 89
* 1 7430
+ 7435 446
= 17 7436
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 7434 7441
imp 7442 89
imp 7443 89
imp 7428 7444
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
imp 7455 1155
imp 7456 89
imp 7457 89
imp 7421 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 7463 89
all 7464
imp 7465 89
imp 7466 89
all 7467
imp 7468 89
imp 7469 89
all 7470
imp 7471 89
imp 7420 7472
imp 7473 89
imp 7416 7474
imp 7475 89
= 1177 1047
imp 7001 1253
imp 7477 7478
imp 7476 7479
all 7480
all 7481
all 7482
all 7483
all 7484
spec 1262 597 2537
spec 7485 590 7486
spec 7410 127 7487
spec 7307 638 7488
spec 7198 17 7489
spec 7088 5 7490
spec 6954 5350 7491
mp 6855 7492 2537
= 6922 1
subst 6576 6179 6188 6313 6311
= 6922 4091
refl 6832
law 7497
subst 7496 638 6318 6367 7498
subst 7494 6322 6188 6338 7499
subst 7494 6188 6179 7495 7500
subst 7494 6179 597 2537 7501
mp 6833 7493 7502
mp 1348 7503 2537
mp 1372 7504 2537
mp 5381 7505 6547
refl 6553
law 7507
subst 6831 6553 17 7506 7508
* 848 1
+ 6570 7510
= 7511 6572
= 1 6563
= 6179 597
imp 4149 3719
imp 4180 3757
imp 7516 89
imp 7517 89
imp 3524 7518
imp 7519 89
imp 7520 89
imp 4156 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 89
all 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 4154 7535
imp 7536 89
imp 7515 7537
imp 7538 89
= 4282 1222
imp 7540 89
all 7541
imp 7542 89
imp 7543 1028
= 3478 798
imp 7545 89
all 7546
imp 7547 89
= 5504 1084
imp 5529 1152
imp 7550 89
imp 7551 89
imp 4327 7552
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
= 6181 765
* 5491 127
= 7575 112
imp 6516 7576
imp 5435 7577
imp 6947 7578
imp 7574 7579
imp 7573 7580
= 5764 1187
imp 7582 89
all 7583
imp 7584 89
imp 7585 6860
= 4282 1036
imp 7587 89
all 7588
imp 7589 89
= 5631 1047
imp 5693 6897
imp 7592 89
imp 7593 89
imp 7001 7594
imp 7595 89
imp 7596 89
imp 7591 7597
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
imp 7608 89
all 7609
imp 7610 89
imp 7590 7611
imp 7612 89
imp 7586 7613
imp 7614 89
+ 1222 597
= 7616 798
= 1373 127
imp 6460 7618
imp 3816 7619
imp 7081 7620
imp 7617 7621
imp 7615 7622
all 7623
= 5877 1321
imp 7625 89
all 7626
imp 7627 89
imp 7628 6959
= 5764 1179
imp 7630 89
all 7631
imp 7632 89
= 5769 1076
imp 5831 7031
imp 7635 89
imp 7636 89
imp 7135 7637
imp 7638 89
imp 7639 89
imp 7634 7640
imp 7641 89
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 7633 7654
imp 7655 89
imp 7629 7656
imp 7657 89
+ 1187 765
= 7659 1036
imp 6404 3684
imp 3984 7661
imp 1075 7662
imp 7660 7663
imp 7658 7664
all 7665
all 7666
= 5990 1599
imp 7668 89
all 7669
imp 7670 89
imp 7671 7093
= 5877 1084
imp 7673 89
all 7674
imp 7675 89
= 5882 1038
imp 5944 7165
imp 7678 89
imp 7679 89
imp 7245 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
imp 7676 7697
imp 7698 89
imp 7672 7699
imp 7700 89
imp 1146 3753
imp 4180 7702
imp 3524 7703
imp 4156 7704
imp 7701 7705
all 7706
all 7707
all 7708
= 7308 1085
imp 7710 89
all 7711
imp 7712 89
imp 7713 1028
= 5990 1047
imp 7715 89
all 7716
imp 7717 89
= 5995 3489
imp 7354 6060
imp 7720 89
imp 7721 89
imp 7719 7722
imp 7723 89
imp 7724 89
all 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
imp 7718 7736
imp 7737 89
imp 7714 7738
imp 7739 89
imp 5529 1252
imp 4327 7741
imp 7549 7742
imp 7740 7743
all 7744
all 7745
all 7746
all 7747
spec 7485 848 7486
spec 7748 112 7749
spec 7709 446 7750
spec 7667 17 7751
spec 7624 1120 7752
spec 7581 1 7753
mp 7539 7754 2537
mp 7514 7755 2537
mp 1348 7756 2537
mp 5408 7757 6491
mp 5255 7758 2537
refl 6556
law 7760
subst 7513 6556 17 7759 7761
subst 7512 17 6556 7762 6822
subst 6830 17 6553 7509 7763
subst 6566 6569 5353 6827 7764
* 5 112
* 1 7766
* 112 446
* 5 7768
* 1 7769
* 446 590
* 112 7771
* 5 7772
* 1 7773
* 5 6623
* 1 7775
* 5 127
* 1 7777
* 127 446
* 5 7779
* 1 7780
* 127 7771
* 5 7782
* 1 7783
* 127 590
* 5 7785
* 1 7786
+ 7784 7787
+ 7781 7788
+ 7778 7789
+ 7776 7790
+ 7774 7791
+ 7770 7792
+ 7767 7793
= 1 6565
+ 7774 7776
+ 7770 7796
+ 7767 7797
+ 7790 7798
* 5 6582
* 17 7771
* 5 7801
* 590 597
* 446 7803
* 17 7804
* 5 7805
* 446 597
* 17 7807
* 5 7808
+ 7806 7809
+ 7802 7810
+ 7800 7811
* 17 127
* 5 7813
* 17 7785
* 5 7815
* 127 7803
* 17 7817
* 5 7818
* 127 597
* 17 7820
* 5 7821
+ 7819 7822
+ 7816 7823
+ 7814 7824
+ 7812 7825
= 7826 1
+ 7776 7789
+ 7774 7828
+ 7770 7829
+ 7767 7830
+ 7778 7831
+ 7822 7811
+ 7819 7833
+ 7816 7834
+ 7814 7835
+ 7800 7836
= 7837 1
+ 7778 7830
+ 7767 7839
+ 7800 7835
+ 7814 7841
+ 7814 1
= 7842 7843
= 7841 1
+ 7778 7829
+ 7770 7846
+ 7800 7834
+ 7816 7848
+ 7816 1
= 7849 7850
= 7848 1
+ 7778 7828
+ 7774 7853
+ 7800 7833
+ 7819 7855
+ 7819 1
= 7856 7857
+ 7822 1
+ 7800 7859
+ 7800 1
+ 7822 7861
= 7860 7862
* 17 6623
+ 7864 8
+ 7864 1
+ 5 7866
= 7865 7867
all 7868
spec 34 7778 2537
spec 7869 7776 7870
spec 7863 7789 7871
refl 7854
law 7873
subst 7858 7853 7791 7872 7874
+ 7800 7857
+ 7819 7861
= 7876 7877
spec 7869 7774 7870
spec 7878 7828 7879
subst 7852 7854 7792 7875 7880
refl 7847
law 7882
subst 7851 7846 7792 7881 7883
+ 7800 7850
+ 7816 7861
= 7885 7886
spec 7869 7770 7870
spec 7887 7829 7888
subst 7845 7847 7793 7884 7889
refl 7840
law 7891
subst 7844 7839 7793 7890 7892
+ 7800 7843
+ 7814 7861
= 7894 7895
spec 7869 7767 7870
spec 7896 7830 7897
subst 7838 7840 7794 7893 7898
+ 7789 7798
+ 7778 7900
+ 7811 7825
+ 7800 7902
= 7903 7861
= 7902 1
+ 7776 7788
+ 7774 7906
+ 7770 7907
+ 7767 7908
+ 7781 7909
+ 7822 7810
+ 7819 7911
+ 7816 7912
+ 7814 7913
+ 7802 7914
= 7915 1
+ 7781 7908
+ 7767 7917
+ 7802 7913
+ 7814 7919
= 7920 7843
= 7919 1
+ 7781 7907
+ 7770 7923
+ 7802 7912
+ 7816 7925
= 7926 7850
= 7925 1
+ 7781 7906
+ 7774 7929
+ 7802 7911
+ 7819 7931
= 7932 7857
+ 7802 7859
+ 7802 1
+ 7822 7935
= 7934 7936
* 112 7803
* 17 7938
+ 7939 8
+ 7939 1
+ 5 7941
= 7940 7942
all 7943
spec 34 7781 2537
spec 7944 7776 7945
spec 7937 7788 7946
refl 7930
law 7948
subst 7933 7929 7828 7947 7949
+ 7802 7857
+ 7819 7935
= 7951 7952
spec 7944 7774 7945
spec 7953 7906 7954
subst 7928 7930 7829 7950 7955
refl 7924
law 7957
subst 7927 7923 7829 7956 7958
+ 7802 7850
+ 7816 7935
= 7960 7961
spec 7944 7770 7945
spec 7962 7907 7963
subst 7922 7924 7830 7959 7964
refl 7918
law 7966
subst 7921 7917 7830 7965 7967
+ 7802 7843
+ 7814 7935
= 7969 7970
spec 7944 7767 7945
spec 7971 7908 7972
subst 7916 7918 7831 7968 7973
+ 7788 7798
+ 7781 7975
+ 7810 7825
+ 7802 7977
= 7978 7935
= 7977 1
+ 7776 7787
+ 7774 7981
+ 7770 7982
+ 7767 7983
+ 7784 7984
+ 7822 7809
+ 7819 7986
+ 7816 7987
+ 7814 7988
+ 7806 7989
= 7990 1
+ 7784 7983
+ 7767 7992
+ 7806 7988
+ 7814 7994
= 7995 7843
= 7994 1
+ 7784 7982
+ 7770 7998
+ 7806 7987
+ 7816 8000
= 8001 7850
= 8000 1
+ 7784 7981
+ 7774 8004
+ 7806 7986
+ 7819 8006
= 8007 7857
+ 7806 7859
+ 7806 1
+ 7822 8010
= 8009 8011
* 597 765
* 590 8013
* 112 8014
* 17 8015
+ 8016 8
+ 8016 1
+ 5 8018
= 8017 8019
all 8020
spec 34 7784 2537
spec 8021 7776 8022
spec 8012 7787 8023
refl 8005
law 8025
subst 8008 8004 7906 8024 8026
+ 7806 7857
+ 7819 8010
= 8028 8029
spec 8021 7774 8022
spec 8030 7981 8031
subst 8003 8005 7907 8027 8032
refl 7999
law 8034
subst 8002 7998 7907 8033 8035
+ 7806 7850
+ 7816 8010
= 8037 8038
spec 8021 7770 8022
spec 8039 7982 8040
subst 7997 7999 7908 8036 8041
refl 7993
law 8043
subst 7996 7992 7908 8042 8044
+ 7806 7843
+ 7814 8010
= 8046 8047
spec 8021 7767 8022
spec 8048 7983 8049
subst 7991 7993 7909 8045 8050
+ 7787 7798
+ 7784 8052
+ 7809 7825
+ 7806 8054
= 8055 8010
= 8054 1
+ 7787 7797
+ 7767 8058
+ 7809 7824
+ 7814 8060
= 8061 7843
= 8060 1
+ 7787 7796
+ 7770 8064
+ 7809 7823
+ 7816 8066
= 8067 7850
= 8066 1
+ 7787 7776
+ 7774 8070
+ 7809 7822
+ 7819 8072
= 8073 7857
+ 7809 1
+ 1 7809
= 8075 8076
spec 15 7787 2537
spec 8077 7776 8078
refl 8071
law 8080
subst 8074 8070 7981 8079 8081
+ 7809 7857
+ 7819 8075
= 8083 8084
* 590 765
* 112 8086
* 17 8087
+ 8088 8
+ 8088 1
+ 5 8090
= 8089 8091
all 8092
spec 34 7787 2537
spec 8093 7774 8094
spec 8085 7776 8095
subst 8069 8071 7982 8082 8096
refl 8065
law 8098
subst 8068 8064 7982 8097 8099
+ 7809 7850
+ 7816 8075
= 8101 8102
spec 8093 7770 8094
spec 8103 7796 8104
subst 8063 8065 7983 8100 8105
refl 8059
law 8107
subst 8062 8058 7983 8106 8108
+ 7809 7843
+ 7814 8075
= 8110 8111
spec 8093 7767 8094
spec 8112 7797 8113
subst 8057 8059 7984 8109 8114
refl 8053
law 8116
subst 8056 8052 7984 8115 8117
+ 7810 1
+ 7806 8075
= 8119 8120
+ 8016 5
+ 8122 1
= 8123 8017
all 8124
spec 23 7784 2537
spec 8125 7787 8126
spec 8121 7798 8127
subst 7980 8053 7985 8118 8128
subst 7980 7985 7909 8051 8129
refl 7976
law 8131
subst 7979 7975 7909 8130 8132
+ 7811 1
+ 7802 8119
= 8134 8135
+ 7939 5
+ 8137 1
= 8138 7940
all 8139
spec 23 7781 2537
spec 8140 7788 8141
spec 8136 7798 8142
subst 7905 7976 7910 8133 8143
subst 7905 7910 7831 7974 8144
refl 7901
law 8146
subst 7904 7900 7831 8145 8147
+ 7812 1
+ 7800 8134
= 8149 8150
+ 7864 5
+ 8152 1
= 8153 7865
all 8154
spec 23 7778 2537
spec 8155 7789 8156
spec 8151 7798 8157
subst 7827 7901 7832 8148 8158
subst 7827 7832 7794 7899 8159
+ 7790 6557
+ 7812 6564
= 8162 8149
= 6564 1
+ 7767 7776
* 6318 8165
+ 7814 7822
* 6203 8167
= 8168 1
+ 7770 7774
+ 8165 8170
+ 7816 7819
+ 8167 8172
= 8173 1
+ 7776 8170
+ 7767 8175
+ 7822 8172
+ 7814 8177
= 8178 7843
= 8177 1
+ 7776 7774
+ 7770 8181
+ 7822 7819
+ 7816 8183
= 8184 7850
+ 1 7822
= 7859 8186
spec 15 7776 2537
spec 8187 7774 8188
refl 8182
law 8190
subst 8185 8181 7796 8189 8191
+ 7822 7850
+ 7816 7859
= 8193 8194
* 446 765
* 112 8196
* 17 8197
+ 8198 8
+ 8198 1
+ 5 8200
= 8199 8201
all 8202
spec 34 7776 2537
spec 8203 7770 8204
spec 8195 7774 8205
subst 8180 8182 7797 8192 8206
refl 8176
law 8208
subst 8179 8175 7797 8207 8209
+ 8167 1
+ 7814 7859
= 8211 8212
* 17 7768
+ 8214 5
+ 8215 1
+ 8214 8
= 8216 8217
all 8218
spec 23 7767 2537
spec 8219 7776 8220
spec 8213 8170 8221
subst 8174 8176 7798 8210 8222
* 51 8165
* 446 8165
+ 8224 8225
* 51 8167
* 590 8167
+ 8227 8228
= 8229 1
+ 8165 8225
+ 8167 8228
= 8232 8211
= 8228 1
* 446 7767
* 446 7776
+ 8235 8236
* 590 7814
* 590 7822
+ 8238 8239
= 8240 1
+ 7770 8236
+ 7816 8239
= 8243 7850
= 8239 1
* 446 7775
* 1 8246
* 590 7821
* 5 8248
= 8249 59
= 8248 1
* 446 6623
* 5 8252
* 590 7820
* 17 8254
= 8255 70
= 8254 1
* 7768 590
* 7785 1
* 127 6637
= 8259 8260
* 446 5
* 8262 1
* 446 59
= 8263 8264
all 8265
spec 86 112 2537
spec 8266 446 8267
spec 8261 590 8268
* 446 112
* 8270 590
* 590 127
* 8272 597
= 8273 6628
spec 6639 112 6640
refl 8271
law 8276
subst 8274 8270 7768 8275 8277
= 1 8273
* 8272 1
* 127 1
* 590 8281
= 8280 8282
* 597 5
* 8284 1
* 597 59
= 8285 8286
all 8287
spec 86 446 2537
spec 8288 112 8289
spec 8283 590 8290
subst 8279 8271 8252 8291 8277
subst 8257 8271 8258 8278 8292
subst 8257 8258 7772 8269 8293
refl 8253
law 8295
subst 8256 8252 7772 8294 8296
* 5 446
* 8298 6623
* 6583 1
* 17 6637
= 8300 8301
* 148 1
* 112 59
= 8303 8304
all 8305
spec 86 5 2537
spec 8306 446 8307
spec 8302 6623 8308
* 8262 6623
* 6616 7820
* 1 7820
= 8311 8312
spec 6639 5 6640
refl 8310
law 8315
subst 8313 8262 8298 8314 8316
= 1 8311
* 6616 1
* 590 70
= 8319 8320
spec 8288 5 8289
spec 8321 6623 8322
subst 8318 8310 8246 8323 8316
subst 8251 8310 8299 8317 8324
subst 8251 8299 8253 8309 8325
subst 8251 8253 7773 8297 8326
refl 8247
law 8328
subst 8250 8246 7773 8327 8329
* 1 446
* 8331 7775
* 5 590
* 8333 1
* 5 6637
= 8334 8335
spec 86 1 2537
spec 85 446 8337
spec 8336 7775 8338
* 446 1
* 8340 7775
* 590 5
* 8342 7821
* 1 7821
= 8343 8344
spec 6639 1 6640
refl 8341
law 8347
subst 8345 8340 8331 8346 8348
= 1 8343
* 8342 1
* 590 59
= 8351 8352
spec 8288 1 8289
spec 8353 7775 8354
subst 8350 8341 8236 8355 8348
subst 8245 8341 8332 8349 8356
subst 8245 8332 8247 8339 8357
subst 8245 8247 7774 8330 8358
refl 8242
law 8360
subst 8244 8236 7774 8359 8361
+ 1 8239
= 8240 8363
= 8238 1
* 446 7766
* 1 8366
* 590 7813
* 5 8368
= 8369 59
= 8368 1
* 5 8270
* 17 8272
= 8373 70
refl 8372
law 8375
subst 8374 8270 7768 8275 8376
* 8298 112
spec 8302 112 8308
* 8262 112
* 6616 127
* 1 127
= 8381 8382
refl 8380
law 8384
subst 8383 8262 8298 8314 8385
= 1 8381
spec 8321 112 8322
subst 8387 8380 8366 8388 8385
subst 8371 8380 8378 8386 8389
subst 8371 8378 8372 8379 8390
subst 8371 8372 7769 8377 8391
refl 8367
law 8393
subst 8370 8366 7769 8392 8394
* 8331 7766
spec 8336 7766 8338
* 8340 7766
* 8342 7813
* 1 7813
= 8399 8400
refl 8398
law 8402
subst 8401 8340 8331 8346 8403
= 1 8399
spec 8353 7766 8354
subst 8405 8398 8235 8406 8403
subst 8365 8398 8396 8404 8407
subst 8365 8396 8367 8397 8408
subst 8365 8367 7770 8395 8409
refl 8237
law 8411
subst 8364 8235 7770 8410 8412
subst 8241 8242 8170 8362 8413
* 590 7843
+ 8238 6637
= 8415 8416
* 597 8
+ 8284 6627
= 8418 8419
all 8420
spec 74 446 2537
spec 8421 7767 8422
spec 8417 7776 8423
subst 8234 8237 8170 8414 8424
refl 8231
law 8426
subst 8233 8225 8170 8425 8427
+ 1 8228
= 8229 8429
= 8227 1
* 51 7767
* 51 7776
+ 8432 8433
* 51 7814
* 51 7822
+ 8435 8436
= 8437 1
+ 7767 8433
+ 7814 8436
= 8440 7843
spec 56 7776 2537
refl 8439
law 8443
subst 8441 8433 7776 8442 8444
+ 1 8436
= 8437 8446
spec 56 7767 2537
refl 8434
law 8449
subst 8447 8432 7767 8448 8450
subst 8438 8439 8165 8445 8451
* 51 7843
+ 8435 55
= 8453 8454
* 51 8
+ 244 55
= 8456 8457
all 8458
spec 74 51 2537
spec 8459 7767 8460
spec 8455 7776 8461
subst 8431 8434 8165 8452 8462
refl 8226
law 8464
subst 8430 8224 8165 8463 8465
subst 8230 8231 8171 8428 8466
spec 6778 8165 6779
subst 8169 8226 8171 8467 8468
subst 8169 8171 7798 8223 8469
* 6318 6556
* 6203 6563
= 8472 6776
= 6563 1
* 1 8333
+ 64 8475
* 8476 112
* 5 17
* 17 597
* 5 8479
+ 8478 8480
* 8481 127
= 8482 1
* 64 112
* 8475 112
+ 8484 8485
* 8478 127
* 8480 127
+ 8487 8488
= 8489 1
+ 7767 8485
+ 7814 8488
= 8492 7843
= 8488 1
* 8333 112
* 1 8495
* 8479 127
* 5 8497
= 8498 59
= 8497 1
* 5 6618
* 597 127
* 17 8502
= 8503 70
spec 6629 112 6630
refl 8501
law 8506
subst 8504 6618 6623 8505 8507
* 8479 1
* 17 6627
= 8509 8510
spec 8306 590 8307
spec 8511 112 8512
subst 8500 8501 7775 8508 8513
refl 8496
law 8515
subst 8499 8495 7775 8514 8516
* 8480 1
* 5 8509
= 8518 8519
spec 85 8333 8337
spec 8520 112 8521
subst 8494 8496 7776 8517 8522
refl 8491
law 8524
subst 8493 8485 7776 8523 8525
+ 1 8488
= 8489 8527
* 8478 1
* 5 70
= 8529 8530
spec 85 5 8337
spec 8531 112 8532
refl 8486
law 8534
subst 8528 8484 7767 8533 8535
subst 8490 8491 8165 8526 8536
* 8481 1
+ 8529 8518
= 8538 8539
* 17 112
+ 8541 5
* 8542 1
* 8541 1
+ 8544 59
= 8543 8545
all 8546
spec 80 64 2537
spec 8547 8475 8548
spec 8540 112 8549
subst 8483 8486 8165 8537 8550
= 6563 8382
= 6562 1
+ 5 8333
* 8554 1
+ 17 8479
* 8556 5
= 8557 1
+ 59 8334
* 8479 5
+ 69 8560
= 8561 1
+ 64 8334
+ 8478 8560
+ 8478 1
= 8564 8565
= 8560 1
* 5 6638
* 5 597
* 17 8569
= 8570 1
* 64 590
spec 8531 590 8532
* 69 597
= 8574 6628
* 1 17
= 70 8576
spec 66 5 2537
spec 8577 1 8578
refl 3683
law 8580
subst 8575 59 64 8579 8581
= 1 8574
spec 8306 1 8307
spec 84 590 8584
subst 8583 3683 8568 8585 8581
subst 8571 3683 8572 8582 8586
subst 8571 8572 8475 8573 8587
* 17 8284
= 8589 70
spec 6629 1 6630
refl 8335
law 8592
subst 8590 6637 6638 8591 8593
spec 8511 1 8512
subst 8567 8335 8568 8594 8595
subst 8567 8568 8475 8588 8596
refl 8563
law 8598
subst 8566 8334 8475 8597 8599
+ 1 8560
= 8561 8601
refl 8559
law 8603
subst 8602 59 64 8579 8604
subst 8562 8563 8476 8600 8605
* 8556 1
+ 70 8509
= 8607 8608
* 135 1
+ 335 59
= 8610 8611
all 8612
spec 80 5 2537
spec 8613 8333 8614
spec 8609 1 8615
subst 8558 8559 8476 8606 8616
= 6562 64
= 5353 1
* 6203 5
* 6272 17
= 8621 1
+ 244 8342
* 597 17
+ 6595 8624
= 8625 1
+ 5 8342
+ 17 8624
= 8628 25
spec 6629 5 6630
refl 8627
law 8631
subst 8629 8342 8333 8630 8632
+ 1 8624
= 8625 8634
spec 56 5 2537
refl 8623
law 8637
subst 8635 244 5 8636 8638
subst 8626 8627 8554 8633 8639
spec 6812 5 6813
subst 8622 8623 8554 8640 8641
= 5353 8576
refl 1120
law 8644
subst 8643 848 6203 6309 8645
subst 8619 8620 8554 8642 8646
refl 6555
law 8648
subst 8618 1120 8554 8647 8649
subst 8553 8555 8476 8617 8650
subst 8552 6555 8476 8651 7761
subst 8474 8477 8165 8551 8652
refl 8471
law 8654
subst 8473 6556 8165 8653 8655
* 1 6563
= 6564 8657
refl 6557
law 8659
subst 8658 638 6318 6367 8660
subst 8164 8471 8166 8656 8661
subst 8164 8166 7798 8470 8662
refl 8161
law 8664
subst 8163 6557 7798 8663 8665
+ 1 6564
= 6565 8667
= 6561 1
+ 7778 7781
* 6203 8670
+ 7800 7802
* 6272 8672
= 8673 1
+ 8670 7788
+ 8672 1
+ 7800 7935
= 8676 8677
spec 8155 7781 8156
spec 8678 7788 8679
* 51 8670
* 590 8670
+ 8681 8682
* 51 8672
* 597 8672
+ 8684 8685
= 8686 1
+ 8670 8682
+ 8672 8685
= 8689 8676
= 8685 1
+ 7787 7784
spec 8077 7784 8078
* 590 7778
* 590 7781
+ 8694 8695
* 597 7800
* 597 7802
+ 8697 8698
= 8699 1
+ 7787 8695
+ 7809 8698
= 8702 8075
= 8698 1
* 590 7780
* 1 8705
* 597 7801
* 5 8707
= 8708 59
= 8707 1
* 590 7779
* 5 8711
* 597 7771
* 17 8713
= 8714 70
= 8713 1
* 590 446
* 127 8717
* 597 590
* 446 8719
= 8720 8340
spec 6629 446 6630
refl 8718
law 8723
subst 8721 8717 7771 8722 8724
* 7785 446
* 7807 1
* 446 6627
= 8727 8728
all 8353
spec 86 127 2537
spec 8730 590 8731
spec 8729 446 8732
* 8272 446
* 597 446
* 8735 590
= 8736 6638
spec 6629 127 6630
refl 8734
law 8739
subst 8737 8272 7785 8738 8740
= 1 8736
* 8735 1
* 597 8340
= 8743 8744
* 765 5
* 8746 1
* 765 59
= 8747 8748
all 8749
spec 86 590 2537
spec 8750 127 8751
spec 8745 446 8752
subst 8742 8734 8711 8753 8740
subst 8716 8734 8726 8741 8754
subst 8716 8726 8718 8733 8755
subst 8716 8718 7782 8725 8756
refl 8712
law 8758
subst 8715 8711 7782 8757 8759
* 8333 7779
spec 8511 7779 8512
* 8342 7779
* 8624 7771
* 1 7771
= 8764 8765
refl 8763
law 8767
subst 8766 8342 8333 8630 8768
= 1 8764
* 8624 1
* 597 70
= 8771 8772
spec 8750 5 8751
spec 8773 7779 8774
subst 8770 8763 8705 8775 8768
subst 8710 8763 8761 8769 8776
subst 8710 8761 8712 8762 8777
subst 8710 8712 7783 8760 8778
refl 8706
law 8780
subst 8709 8705 7783 8779 8781
* 6638 7780
* 8569 1
* 5 6627
= 8784 8785
spec 85 590 8337
spec 8786 7780 8787
* 6637 7780
* 8284 7801
* 1 7801
= 8790 8791
refl 8789
law 8793
subst 8792 6637 6638 8591 8794
= 1 8790
spec 8750 1 8751
spec 8287 7780 8797
subst 8796 8789 8695 8798 8794
subst 8704 8789 8783 8795 8799
subst 8704 8783 8706 8788 8800
subst 8704 8706 7784 8782 8801
refl 8701
law 8803
subst 8703 8695 7784 8802 8804
+ 1 8698
= 8699 8806
= 8697 1
* 590 7777
* 1 8809
* 597 6582
* 5 8811
= 8812 59
= 8811 1
* 5 8272
* 17 8735
= 8816 70
refl 8815
law 8818
subst 8817 8272 7785 8738 8819
* 8333 127
spec 8511 127 8512
* 8342 127
* 8624 446
= 8824 8331
refl 8823
law 8826
subst 8825 8342 8333 8630 8827
= 1 8824
spec 8773 127 8774
subst 8829 8823 8809 8830 8827
subst 8814 8823 8821 8828 8831
subst 8814 8821 8815 8822 8832
subst 8814 8815 7786 8820 8833
refl 8810
law 8835
subst 8813 8809 7786 8834 8836
* 6638 7777
spec 8786 7777 8787
* 6637 7777
* 8284 6582
* 1 6582
= 8841 8842
refl 8840
law 8844
subst 8843 6637 6638 8591 8845
= 1 8841
spec 8287 7777 8797
subst 8847 8840 8694 8848 8845
subst 8808 8840 8838 8846 8849
subst 8808 8838 8810 8839 8850
subst 8808 8810 7787 8837 8851
refl 8696
law 8853
subst 8807 8694 7787 8852 8854
subst 8700 8701 8692 8805 8855
* 597 7861
+ 8697 6627
= 8857 8858
* 765 8
* 765 1
+ 8746 8861
= 8860 8862
all 8863
spec 74 590 2537
spec 8864 7778 8865
spec 8859 7781 8866
subst 8691 8696 8692 8856 8867
subst 8691 8692 7788 8693 8868
refl 8688
law 8870
subst 8690 8682 7788 8869 8871
+ 1 8685
= 8686 8873
= 8684 1
* 51 7778
* 51 7781
+ 8876 8877
* 51 7800
* 51 7802
+ 8879 8880
= 8881 1
+ 7778 8877
+ 7800 8880
= 8884 7861
spec 56 7781 2537
refl 8883
law 8887
subst 8885 8877 7781 8886 8888
+ 1 8880
= 8881 8890
spec 56 7778 2537
refl 8878
law 8893
subst 8891 8876 7778 8892 8894
subst 8882 8883 8670 8889 8895
* 51 7861
+ 8879 55
= 8897 8898
spec 8459 7778 8460
spec 8899 7781 8900
subst 8875 8878 8670 8896 8901
refl 8683
law 8903
subst 8874 8681 8670 8902 8904
subst 8687 8688 8675 8872 8905
spec 6812 8670 6813
subst 8674 8683 8675 8906 8907
subst 8674 8675 7790 8680 8908
* 6203 6553
* 6272 6560
= 8911 6810
= 6560 1
* 1 8298
+ 64 8914
* 8915 127
* 5 6583
+ 8478 8917
* 8918 446
= 8919 1
* 64 127
* 8914 127
+ 8921 8922
* 8478 446
* 8917 446
+ 8924 8925
= 8926 1
+ 7778 8922
+ 7800 8925
= 8929 7861
= 8925 1
* 8298 127
* 1 8932
* 6583 446
* 5 8934
= 8935 59
= 8934 1
* 446 127
* 5 8938
* 17 8717
= 8940 70
spec 6639 127 6640
refl 8939
law 8943
subst 8941 8938 7779 8942 8944
spec 8302 127 8308
subst 8937 8939 7780 8945 8946
refl 8933
law 8948
subst 8936 8932 7780 8947 8949
* 8917 1
* 5 8300
= 8951 8952
spec 85 8298 8337
spec 8953 127 8954
subst 8931 8933 7781 8950 8955
refl 8928
law 8957
subst 8930 8922 7781 8956 8958
+ 1 8925
= 8926 8960
spec 8531 127 8532
refl 8923
law 8963
subst 8961 8921 7778 8962 8964
subst 8927 8928 8670 8959 8965
* 8918 1
+ 8529 8951
= 8967 8968
spec 8547 8914 8548
spec 8969 127 8970
subst 8920 8923 8670 8966 8971
= 6560 8331
= 6559 1
+ 1 8331
* 5 8975
* 17 8554
= 8977 1
* 5 8331
+ 59 8979
* 17 8333
+ 69 8981
= 8982 1
+ 64 8979
+ 8478 8981
= 8985 8565
= 8981 1
* 64 446
spec 8531 446 8532
* 69 590
= 8990 6638
refl 1373
law 8992
subst 8991 59 64 8579 8993
= 1 8990
spec 84 446 8584
subst 8995 1373 8979 8996 8993
subst 8987 1373 8988 8994 8997
subst 8987 8988 8914 8989 8998
refl 8984
law 9000
subst 8986 8979 8914 8999 9001
+ 1 8981
= 8982 9003
refl 8980
law 9005
subst 9004 59 64 8579 9006
subst 8983 8984 8915 9002 9007
* 112 8
+ 148 335
= 9009 9010
all 9011
spec 74 5 2537
spec 9012 1 9013
spec 72 8331 9014
subst 8978 8980 8915 9008 9015
= 6559 70
= 1120 1
* 6318 1
= 8620 1
+ 55 8340
= 8623 1
+ 1 8340
= 8627 8
refl 9023
law 9025
subst 9024 8340 8331 8346 9026
+ 1 8342
= 8623 9028
refl 9021
law 9030
subst 9029 55 1 3572 9031
subst 9022 9023 8975 9027 9032
spec 6778 1 6779
subst 9020 9021 8975 9033 9034
= 1120 64
refl 5350
law 9037
subst 9036 638 6318 6367 9038
subst 9018 9019 8975 9035 9039
refl 6552
law 9041
subst 9017 5350 8975 9040 9042
subst 8974 8976 8915 9016 9043
subst 8973 6552 8915 9044 7508
subst 8913 8916 8670 8972 9045
refl 8910
law 9047
subst 8912 6553 8670 9046 9048
* 1 6560
= 6561 9050
refl 6554
law 9052
subst 9051 848 6203 6309 9053
subst 8669 8910 8671 9049 9054
subst 8669 8671 7790 8909 9055
refl 6558
law 9057
subst 8668 6554 7790 9056 9058
subst 6566 8161 7799 8666 9059
subst 6566 7799 7794 8160 9060
subst 7795 6558 7794 9061 9058
* 5 7771
* 1 9063
+ 9064 8475
+ 8914 9065
+ 64 9066
+ 112 127
* 9067 9068
* 17 7803
* 5 9070
+ 9071 8480
+ 8917 9072
+ 8478 9073
+ 127 446
* 9074 9075
= 9076 1
+ 7767 7778
+ 9078 7830
+ 7814 7800
+ 9080 7835
= 9081 1
+ 9080 1
= 9083 7895
spec 8219 7778 8220
spec 9084 7830 9085
subst 9082 7840 7794 7893 9086
* 64 9068
* 9066 9068
+ 9088 9089
* 8478 9075
* 9073 9075
+ 9091 9092
= 9093 1
+ 9078 9089
+ 9080 9092
= 9096 9083
= 9092 1
+ 7770 7781
+ 9099 7907
+ 7816 7802
+ 9101 7912
= 9102 1
+ 9101 1
= 9104 7961
* 112 7807
* 17 9106
+ 9107 5
+ 9108 1
+ 9107 8
= 9109 9110
all 9111
spec 23 7770 2537
spec 9112 7781 9113
spec 9105 7907 9114
subst 9103 7924 7830 7959 9115
* 8914 9068
* 9065 9068
+ 9117 9118
* 8917 9075
* 9072 9075
+ 9120 9121
= 9122 1
+ 9099 9118
+ 9101 9121
= 9125 9104
= 9121 1
+ 7774 7784
+ 9128 7981
+ 7819 7806
+ 9130 7986
= 9131 1
+ 9130 1
= 9133 8029
* 446 8013
* 112 9135
* 17 9136
+ 9137 5
+ 9138 1
+ 9137 8
= 9139 9140
all 9141
spec 23 7774 2537
spec 9142 7784 9143
spec 9134 7981 9144
subst 9132 8005 7907 8027 9145
* 9064 9068
* 8475 9068
+ 9147 9148
* 9071 9075
* 8480 9075
+ 9150 9151
= 9152 1
+ 9128 9148
+ 9130 9151
= 9155 9133
= 9151 1
* 8475 127
+ 8485 9158
* 8480 446
+ 8488 9160
= 9161 1
+ 7776 9158
+ 7822 9160
= 9164 7859
= 9160 1
* 1 8821
* 8479 446
* 5 9168
= 9169 59
= 9168 1
subst 9171 8815 7786 8820 8822
refl 9167
law 9173
subst 9170 8821 7786 9172 9174
spec 8520 127 8521
subst 9166 9167 7787 9175 9176
refl 9163
law 9178
subst 9165 9158 7787 9177 9179
+ 1 9160
= 9161 9181
refl 9159
law 9183
subst 9182 8485 7776 8523 9184
subst 9162 9163 7981 9180 9185
* 8480 128
+ 8488 8518
= 9187 9188
* 112 765
* 17 9190
* 9191 8
* 9191 5
* 9191 1
+ 9193 9194
= 9192 9195
all 9196
spec 74 8475 2537
spec 9197 112 9198
spec 9189 127 9199
subst 9157 9159 7981 9186 9200
refl 9154
law 9202
subst 9156 9148 7981 9201 9203
+ 1 9151
= 9152 9205
= 9150 1
* 9064 112
* 9064 127
+ 9208 9209
* 9071 127
* 9071 446
+ 9211 9212
= 9213 1
+ 7774 9209
+ 7819 9212
= 9216 7857
= 9212 1
* 9063 127
* 1 9219
* 9070 446
* 5 9221
= 9222 59
= 9221 1
* 7771 127
* 5 9225
* 7803 446
* 17 9227
= 9228 70
= 9227 1
* 446 7785
* 590 7807
= 9232 1
* 7779 590
* 7771 1
* 446 6637
= 9235 9236
spec 8730 446 8731
spec 9237 590 9238
* 8938 590
* 8717 597
= 9241 6628
refl 9240
law 9243
subst 9242 8938 7779 8942 9244
= 1 9241
* 8717 1
* 590 8340
= 9247 9248
spec 8288 127 8289
spec 9249 590 9250
subst 9246 9240 9231 9251 9244
subst 9233 9240 9234 9245 9252
subst 9233 9234 7782 9239 9253
* 446 8272
* 590 8735
= 9256 6637
refl 9255
law 9258
subst 9257 8272 7785 8738 9259
* 7803 1
* 590 6627
= 9261 9262
spec 8288 590 8289
spec 9263 127 9264
subst 9230 9255 9231 9260 9265
subst 9230 9231 7782 9254 9266
refl 9226
law 9268
subst 9229 9225 7782 9267 9269
* 9070 1
* 17 9261
= 9271 9272
spec 8306 7771 8307
spec 9273 127 9274
subst 9224 9226 7783 9270 9275
refl 9220
law 9277
subst 9223 9219 7783 9276 9278
* 9071 1
* 5 9271
= 9280 9281
spec 85 9063 8337
spec 9282 127 9283
subst 9218 9220 7784 9279 9284
refl 9215
law 9286
subst 9217 9209 7784 9285 9287
+ 1 9212
= 9213 9289
= 9211 1
* 9063 112
* 1 9292
* 9070 127
* 5 9294
= 9295 59
= 9294 1
* 7771 112
* 5 9298
* 7803 127
* 17 9300
= 9301 70
= 9300 1
* 446 6618
* 590 8502
= 9305 6637
refl 9304
law 9307
subst 9306 6618 6623 8505 9308
spec 9263 112 9264
subst 9303 9304 8252 9309 9310
subst 9303 8252 7772 8294 9311
refl 9299
law 9313
subst 9302 9298 7772 9312 9314
spec 9273 112 9274
subst 9297 9299 7773 9315 9316
refl 9293
law 9318
subst 9296 9292 7773 9317 9319
spec 9282 112 9283
subst 9291 9293 7774 9320 9321
refl 9210
law 9323
subst 9290 9208 7774 9322 9324
subst 9214 9215 9128 9288 9325
* 9071 128
+ 9211 9280
= 9327 9328
* 112 8013
* 17 9330
* 9331 8
* 9331 5
* 9331 1
+ 9333 9334
= 9332 9335
all 9336
spec 74 9064 2537
spec 9337 112 9338
spec 9329 127 9339
subst 9207 9210 9128 9326 9340
refl 9149
law 9342
subst 9206 9147 9128 9341 9343
subst 9153 9154 9129 9204 9344
* 9072 1
+ 9280 8518
= 9346 9347
+ 9331 5
* 9349 1
+ 9334 59
= 9350 9351
all 9352
spec 80 9064 2537
spec 9353 8475 9354
spec 9348 9068 9355
subst 9127 9149 9129 9345 9356
subst 9127 9129 7907 9146 9357
refl 9124
law 9359
subst 9126 9118 7907 9358 9360
+ 1 9121
= 9122 9362
= 9120 1
* 8914 112
+ 9365 8922
* 8917 127
+ 9367 8925
= 9368 1
+ 7770 8922
+ 7816 8925
= 9371 7850
refl 9370
law 9373
subst 9372 8922 7781 8956 9374
= 9368 8960
= 9367 1
* 1 8378
* 6583 127
* 5 9379
= 9380 59
= 9379 1
subst 9382 8372 7769 8377 8379
refl 9378
law 9384
subst 9381 8378 7769 9383 9385
spec 8953 112 8954
subst 9377 9378 7770 9386 9387
refl 9366
law 9389
subst 9376 9365 7770 9388 9390
subst 9369 9370 9099 9375 9391
* 8917 128
+ 9367 8951
= 9393 9394
* 17 6703
* 9396 8
* 9396 5
* 9396 1
+ 9398 9399
= 9397 9400
all 9401
spec 74 8914 2537
spec 9402 112 9403
spec 9395 127 9404
subst 9364 9366 9099 9392 9405
refl 9119
law 9407
subst 9363 9117 9099 9406 9408
subst 9123 9124 9100 9361 9409
* 9073 1
+ 8951 9346
= 9411 9412
+ 9396 5
* 9414 1
+ 9399 59
= 9415 9416
all 9417
spec 80 8914 2537
spec 9418 9065 9419
spec 9413 9068 9420
subst 9098 9119 9100 9410 9421
subst 9098 9100 7830 9116 9422
refl 9095
law 9424
subst 9097 9089 7830 9423 9425
+ 1 9092
= 9093 9427
= 9091 1
+ 8484 8921
+ 8487 8924
= 9431 1
+ 7767 8921
+ 7814 8924
= 9434 7843
refl 9433
law 9436
subst 9435 8921 7778 8962 9437
+ 1 8924
= 9431 9439
refl 9430
law 9441
subst 9440 8484 7767 8533 9442
subst 9432 9433 9078 9438 9443
* 8478 128
+ 8487 8529
= 9445 9446
* 8541 8
* 8541 5
+ 9449 8544
= 9448 9450
all 9451
spec 74 64 2537
spec 9452 112 9453
spec 9447 127 9454
subst 9429 9430 9078 9444 9455
refl 9090
law 9457
subst 9428 9088 9078 9456 9458
subst 9094 9095 9079 9426 9459
* 9074 1
+ 8529 9411
= 9461 9462
spec 8547 9066 8548
spec 9463 9068 9464
subst 9077 9090 9079 9460 9465
subst 9077 9079 7794 9087 9466
* 9067 1486
* 9074 1788
= 9469 9461
+ 1 446
= 3721 9471
spec 15 127 2537
spec 9472 112 9473
refl 9468
law 9475
subst 9470 1486 9068 9474 9476
* 1 1788
= 6550 9478
= 6549 1
* 8554 8975
* 8556 8554
= 9482 1
+ 8915 9065
+ 8918 1
+ 8917 1
+ 8478 9486
= 9485 9487
+ 8542 1
+ 8541 8
= 9489 9490
all 9491
spec 23 64 2537
spec 9492 8914 9493
spec 9488 9065 9494
* 8333 8975
+ 8976 9496
* 8479 8554
+ 8977 9498
= 9499 1
+ 8915 9496
+ 8918 9498
= 9502 9485
= 9498 1
+ 8475 9064
+ 8480 1
+ 1 8480
= 9506 9507
spec 15 8475 2537
spec 9508 9064 9509
* 8333 8331
+ 8334 9511
* 8479 8333
+ 8560 9513
= 9514 1
+ 8475 9511
+ 8480 9513
= 9517 9506
= 9513 1
* 5 8765
* 5 7803
* 17 9521
= 9522 1
* 64 7771
spec 8531 7771 8532
* 59 7771
* 69 7803
* 1 7803
= 9527 9528
refl 9526
law 9530
subst 9529 59 64 8579 9531
= 1 9527
spec 84 7771 8584
subst 9533 9526 9520 9534 9531
subst 9523 9526 9524 9532 9535
subst 9523 9524 9064 9525 9536
* 590 8331
* 5 9538
* 597 8333
* 17 9540
= 9541 70
= 9540 1
* 1 8717
* 5 8719
= 9545 59
refl 9544
law 9547
subst 9546 8717 7771 8722 9548
* 6638 446
spec 8786 446 8787
* 6637 446
* 8284 590
= 9553 6638
refl 9552
law 9555
subst 9554 6637 6638 8591 9556
= 1 9553
spec 8287 446 8797
subst 9558 9552 9538 9559 9556
subst 9543 9552 9550 9557 9560
subst 9543 9550 9544 9551 9561
subst 9543 9544 8765 9549 9562
refl 9539
law 9564
subst 9542 9538 8765 9563 9565
spec 8511 8331 8512
subst 9519 9539 9520 9566 9567
subst 9519 9520 9064 9537 9568
refl 9516
law 9570
subst 9518 9511 9064 9569 9571
+ 1 9513
= 9514 9573
refl 9512
law 9575
subst 9574 8334 8475 8597 9576
subst 9515 9516 9505 9572 9577
* 8479 8
+ 8560 8509
= 9579 9580
* 9190 8
* 9190 5
* 9190 1
+ 9583 9584
= 9582 9585
all 9586
spec 74 8333 2537
spec 9587 1 9588
spec 9581 8331 9589
subst 9504 9512 9505 9578 9590
subst 9504 9505 9065 9510 9591
refl 9501
law 9593
subst 9503 9496 9065 9592 9594
+ 1 9498
= 9499 9596
refl 9497
law 9598
subst 9597 8976 8915 9016 9599
subst 9500 9501 9484 9595 9600
spec 8609 8975 8615
subst 9483 9497 9484 9601 9602
subst 9483 9484 9067 9495 9603
* 8554 5350
* 8556 1120
= 9606 8607
refl 9605
law 9608
subst 9607 5350 8975 9040 9609
* 1 1120
= 6549 9611
refl 5351
law 9613
subst 9612 1120 8554 8647 9614
subst 9480 9605 9481 9610 9615
subst 9480 9481 9067 9604 9616
refl 5352
law 9618
subst 9479 5351 9067 9617 9619
subst 6551 9468 9069 9477 9620
subst 6551 9069 7794 9467 9621
subst 6551 7794 6558 9062 9622
subst 6551 6558 5353 7765 9623
mp 5354 6548 9624
mp 5349 2537 9625
intro 9626
gen 9627
mp 5257 5258 9628
intro 9629
dne 9630
mp 5317 2537 9631
intro 9632
gen 9633
mp 5257 5258 9634
intro 9635
dne 9636
mp 5283 2537 9637
intro 9638
gen 9639
mp 5257 5258 9640
intro 9641
dne 9642
intro 9643
intro 9644
intro 9645
gen 9646
gen 9647
gen 9648
gen 9649
gen 9650
mp 1826 5231 9651
intro 9652
refl 0
law 9654
intro 9655
mp 1485 2537 9656
spec 181 5 2537
= 740 5
imp 9659 89
all 9660
imp 9661 89
imp 108 9662
imp 1267 9663
imp 108 3597
imp 1450 9665
all 9666
spec 125 6 2537
spec 9667 1 9668
spec 9664 5 9669
mp 186 9670 2537
mp 204 9671 2537
mp 4984 9658 9672
intro 9673
dne 9674
intro 9675
mp 1572 9657 9676
intro 9677
intro 9678
gen 9679
gen 9680
mp 1578 9653 9681
intro 9682
imp 3332 89
all 9684
spec 892 112 2537
= 1046 112
imp 9687 89
all 9688
imp 9689 89
imp 9690 1306
= 113 446
imp 9692 89
all 9693
imp 9694 89
= 1312 765
imp 1626 1381
imp 9697 89
imp 9698 89
imp 9696 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
all 9708
imp 9709 89
imp 9710 89
all 9711
imp 9712 89
imp 9695 9713
imp 9714 89
imp 9691 9715
imp 9716 89
= 3371 127
imp 9718 89
all 9719
imp 9720 89
imp 9721 3681
= 128 590
imp 9723 89
all 9724
imp 9725 89
= 1590 798
imp 3405 3691
imp 9728 89
imp 9729 89
imp 9727 9730
imp 9731 89
imp 9732 89
all 9733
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
imp 9726 9744
imp 9745 89
imp 9722 9746
imp 9747 89
= 1023 446
imp 9749 89
all 9750
imp 9751 89
imp 9752 3719
= 3721 597
imp 9754 89
all 9755
imp 9756 89
= 3726 1036
imp 1075 3760
imp 9759 89
imp 9760 89
imp 9758 9761
imp 9762 89
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
all 9770
imp 9771 89
imp 9772 89
all 9773
imp 9774 89
imp 9757 9775
imp 9776 89
imp 9753 9777
imp 9778 89
= 8484 17
= 9075 590
= 6187 597
= 3371 1323
imp 9783 89
all 9784
imp 9785 89
+ 1328 590
= 17 9787
imp 9788 89
all 9789
imp 9790 89
imp 9791 89
imp 9786 9792
imp 9793 89
imp 9794 89
imp 1320 9795
imp 9796 89
imp 9797 89
imp 258 9798
imp 9799 89
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
all 9804
imp 9805 89
= 1250 112
imp 9807 3545
imp 6516 9808
imp 1249 9809
imp 9806 9810
imp 9782 9811
= 6193 765
= 1023 1601
imp 9814 89
all 9815
imp 9816 89
+ 1606 597
= 17 9818
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9817 9823
imp 9824 89
imp 9825 89
imp 1598 9826
imp 9827 89
imp 9828 89
imp 258 9829
imp 9830 89
imp 9831 89
all 9832
imp 9833 89
imp 9834 89
all 9835
imp 9836 89
= 4282 597
imp 9838 89
all 9839
imp 9840 89
imp 9841 6860
= 4091 798
imp 9843 89
all 9844
imp 9845 89
= 4096 1084
imp 4121 6897
imp 9848 89
imp 9849 89
imp 4327 9850
imp 9851 89
imp 9852 89
imp 9847 9853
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
imp 9846 9867
imp 9868 89
imp 9842 9869
imp 9870 89
imp 7618 9871
imp 6460 9872
imp 1372 9873
imp 9837 9874
imp 9813 9875
all 9876
+ 597 765
= 9878 798
= 5764 765
imp 9880 89
all 9881
imp 9882 89
imp 9883 6959
= 6331 1036
imp 9885 89
all 9886
imp 9887 89
= 6866 1047
imp 6891 7031
imp 9890 89
imp 9891 89
imp 7001 9892
imp 9893 89
imp 9894 89
imp 9889 9895
imp 9896 89
imp 9897 89
all 9898
imp 9899 89
imp 9900 89
all 9901
imp 9902 89
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9888 9909
imp 9910 89
imp 9884 9911
imp 9912 89
imp 3684 9913
imp 6404 9914
imp 1650 9915
imp 3405 9916
imp 9879 9917
all 9918
all 9919
= 5877 798
imp 9921 89
all 9922
imp 9923 89
imp 9924 7093
= 6961 1179
imp 9926 89
all 9927
imp 9928 89
= 6966 1076
imp 7025 7165
imp 9931 89
imp 9932 89
imp 7135 9933
imp 9934 89
imp 9935 89
imp 9930 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9929 9950
imp 9951 89
imp 9925 9952
imp 9953 89
imp 3753 9954
imp 1146 9955
imp 3751 9956
imp 1075 9957
imp 9758 9958
all 9959
all 9960
all 9961
= 5990 1036
imp 9963 89
all 9964
imp 9965 89
imp 9966 1028
= 7095 1084
imp 9968 89
all 9969
imp 9970 89
= 7100 1038
imp 7159 1152
imp 9973 89
imp 9974 89
imp 7245 9975
imp 9976 89
imp 9977 89
imp 9972 9978
imp 9979 89
imp 9980 89
all 9981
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
imp 9971 9992
imp 9993 89
imp 9967 9994
imp 9995 89
imp 1251 9996
imp 1146 9997
imp 1112 9998
imp 3524 9999
imp 3488 10000
all 10001
all 10002
all 10003
all 10004
= 1177 1084
= 7308 590
imp 10007 89
all 10008
imp 10009 89
imp 10010 1028
= 1030 1047
imp 10012 89
all 10013
imp 10014 89
= 1035 3489
imp 7354 1155
imp 10017 89
imp 10018 89
imp 10016 10019
imp 10020 89
imp 10021 89
all 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
all 10031
imp 10032 89
imp 10015 10033
imp 10034 89
imp 10011 10035
imp 10036 89
imp 1251 10037
imp 1146 10038
imp 1249 10039
imp 4327 10040
imp 10006 10041
all 10042
all 10043
all 10044
all 10045
all 10046
spec 1444 590 2537
spec 10047 127 10048
spec 10005 112 10049
spec 9962 446 10050
spec 9920 17 10051
spec 9877 1 10052
spec 9812 5 10053
= 6187 1
= 1 3625
spec 6348 127 6349
refl 1788
law 10058
subst 10056 1788 9075 10057 10059
subst 10055 1788 590 2537 10060
mp 9781 10054 10061
mp 1214 10062 2537
mp 3332 10063 2537
mp 1249 10064 2537
= 8487 1
* 59 112
= 1788 590
imp 1027 3719
imp 1112 3757
imp 10070 89
imp 10071 89
imp 1075 10072
imp 10073 89
imp 10074 89
imp 1037 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
all 10084
imp 10085 89
imp 10086 89
all 10087
imp 10088 89
imp 1034 10089
imp 10090 89
imp 10069 10091
imp 10092 89
= 3625 597
* 70 127
= 10095 112
imp 5255 10096
imp 1214 10097
imp 9806 10098
imp 10094 10099
imp 6855 10100
= 5287 765
imp 6516 7618
imp 1650 10103
imp 9837 10104
imp 10102 10105
imp 6921 10106
all 10107
= 5319 798
imp 6460 3684
imp 3751 10110
imp 3405 10111
imp 10109 10112
imp 7055 10113
all 10114
all 10115
imp 1112 7702
imp 1075 10117
imp 1037 10118
imp 7189 10119
all 10120
all 10121
all 10122
imp 7202 1028
imp 7269 1152
imp 10125 89
imp 10126 89
imp 7245 10127
imp 10128 89
imp 10129 89
imp 7211 10130
imp 10131 89
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
all 10136
imp 10137 89
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
all 10142
imp 10143 89
imp 7209 10144
imp 10145 89
imp 10124 10146
imp 10147 89
imp 4121 1252
imp 3524 10149
imp 4097 10150
imp 10148 10151
all 10152
all 10153
all 10154
all 10155
imp 4327 1253
imp 10006 10157
imp 10037 10158
all 10159
all 10160
all 10161
all 10162
all 10163
spec 1262 590 2537
spec 10164 446 10165
spec 10156 112 10166
spec 10123 127 10167
spec 10116 17 10168
spec 10108 5 10169
spec 10101 1 10170
mp 10093 10171 2537
mp 10068 10172 2537
mp 1214 10173 2537
mp 1249 10174 2537
mp 3332 10175 2537
* 69 127
= 1 10177
= 10177 1
= 10177 8382
refl 10067
law 10181
subst 10180 59 64 8579 10182
subst 10179 8484 7767 8533 10183
subst 10178 10067 7767 10184 10182
subst 10066 7767 10067 10185 8533
subst 10066 10067 17 10176 10186
mp 9780 10065 10187
mp 9779 2537 10188
intro 10189
gen 10190
mp 9685 9686 10191
intro 10192
dne 10193
mp 9748 2537 10194
intro 10195
gen 10196
mp 9685 9686 10197
intro 10198
dne 10199
mp 9717 2537 10200
intro 10201
gen 10202
mp 9685 9686 10203
intro 10204
dne 10205
intro 10206
intro 10207
gen 10208
gen 10209
gen 10210
gen 10211
mp 1483 9683 10212
intro 10213
spec 181 590 2537
= 4091 5
imp 10216 89
all 10217
imp 10218 89
= 3478 5
imp 10220 89
all 10221
imp 10222 89
imp 10219 10223
imp 4089 10224
= 4282 17
imp 10226 89
all 10227
imp 10228 89
= 4282 5
imp 10230 89
all 10231
imp 10232 89
imp 108 10233
imp 10229 10234
all 10235
spec 125 848 2537
spec 10236 446 10237
spec 10225 590 10238
mp 1027 10239 2537
spec 1032 112 2537
mp 1178 10241 2537
intro 10242
mp 1034 10240 10243
mp 5162 10215 10244
intro 10245
dne 10246
intro 10247
mp 1029 2537 10248
+ 765 590
= 10250 798
imp 6516 3754
imp 10252 89
imp 10253 89
imp 3751 10254
imp 10255 89
imp 10256 89
imp 3405 10257
imp 10258 89
imp 10259 89
imp 10251 10260
imp 10261 89
imp 10262 89
all 10263
imp 10264 89
imp 10265 89
all 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
spec 1170 112 2537
+ 597 446
= 10273 765
imp 7082 89
imp 5255 10275
imp 10276 89
imp 10277 89
imp 1650 10278
imp 10279 89
imp 10280 89
imp 9837 10281
imp 10282 89
imp 10283 89
imp 10274 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
spec 10269 17 2537
+ 590 127
= 10294 597
imp 6949 89
imp 3332 10296
imp 10297 89
imp 10298 89
imp 1214 10299
imp 10300 89
imp 10301 89
imp 9806 10302
imp 10303 89
imp 10304 89
imp 10295 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
spec 10290 5 2537
spec 10308 1 2537
mp 1178 2537 2537
mp 1214 2537 2537
mp 1249 2537 2537
mp 1146 2537 2537
mp 1251 10316 2537
intro 10317
mp 1271 10315 10318
intro 10319
mp 1274 10314 10320
intro 10321
mp 1277 10313 10322
intro 10323
mp 1280 10312 10324
intro 10325
mp 10310 10311 10326
intro 10327
mp 10292 10293 10328
intro 10329
mp 10271 10272 10330
intro 10331
intro 10332
mp 1173 10249 10333
intro 10334
intro 10335
intro 10336
intro 10337
intro 10338
intro 10339
gen 10340
gen 10341
gen 10342
gen 10343
gen 10344
gen 10345
gen 10346
mp 1445 10214 10347
intro 10348
= 127 112
imp 1146 89
all 10351
spec 892 17 2537
= 446 127
= 69 193
imp 10355 89
all 10356
= 59 0
imp 10358 89
spec 198 59 2537
= 0 59
= 0 1
imp 10362 89
imp 326 10363
spec 189 0 2537
spec 10364 59 10365
= 313 148
imp 10367 89
all 10368
imp 10369 89
imp 326 10370
imp 571 10371
spec 333 5 2537
spec 10372 1 10373
imp 6460 326
spec 991 590 2537
spec 10375 5 10376
mp 1372 10377 2537
mp 322 10374 10378
imp 3332 326
spec 991 112 2537
spec 10380 1 10381
mp 1146 10382 2537
mp 326 10379 10383
mp 330 10366 10384
= 1 69
refl 59
law 10387
subst 10386 59 0 2537 10388
mp 10361 10385 10389
intro 10390
mp 10359 10360 10391
= 590 446
* 590 193
* 446 193
= 10394 10395
* 597 193
= 10397 10394
= 597 590
imp 10398 10399
* 765 193
= 10401 221
= 765 5
imp 10402 10403
all 10404
spec 229 590 2537
spec 10405 446 10406
spec 10400 1 10407
= 6627 6637
* 597 430
= 10410 1
* 446 69
* 430 597
= 10413 1
= 127 1
* 69 446
* 430 590
= 10417 1
* 590 430
= 1 10419
= 10419 1
* 446 8478
* 590 8541
= 10423 1
* 5 6615
* 17 6618
= 10426 70
refl 10425
law 10428
subst 10427 6615 6582 6641 10429
* 8298 17
spec 8302 17 8308
* 8262 17
* 6616 112
= 10434 6693
refl 10433
law 10436
subst 10435 8262 8298 8314 10437
= 1 10434
spec 8321 17 8322
subst 10439 10433 10422 10440 10437
subst 10424 10433 10431 10438 10441
subst 10424 10431 10425 10432 10442
subst 10424 10425 7800 10430 10443
= 10419 6637
= 335 6693
spec 66 17 2537
spec 10446 5 10447
refl 10412
law 10449
subst 10445 69 8478 10448 10450
subst 10421 10422 7800 10444 10451
subst 10420 10412 7800 10452 10450
* 17 335
= 8544 10454
spec 8306 17 8307
spec 10455 446 10456
= 10417 6638
refl 10416
law 10459
subst 10458 69 8478 10448 10460
subst 10418 8924 7800 10457 10461
subst 10418 7800 10412 10453 10462
= 1 10417
= 3889 765
+ 765 446
= 10466 798
* 335 590
= 10468 127
imp 5255 10469
imp 6947 10470
imp 7081 10471
imp 10467 10472
imp 7055 10473
+ 798 590
= 10475 1036
= 3478 1050
imp 10477 89
all 10478
imp 10479 89
+ 1055 765
= 17 10481
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
imp 10480 10486
imp 10487 89
imp 10488 89
imp 1045 10489
imp 10490 89
imp 10491 89
imp 258 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
= 3752 446
imp 6516 10501
imp 1112 10502
imp 10500 10503
imp 10476 10504
imp 7189 10505
all 10506
+ 1036 597
= 10508 1179
imp 6460 1148
imp 4121 10510
imp 3524 10511
imp 10509 10512
imp 7299 10513
all 10514
all 10515
= 798 0
imp 7312 10517
* 59 1047
= 10519 17
imp 10520 89
imp 1146 10521
imp 10522 89
imp 10523 89
imp 7378 10524
imp 10525 89
imp 10526 89
imp 7354 10527
imp 10528 89
imp 10529 89
imp 7320 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 89
all 10539
imp 10540 89
imp 10541 89
all 10542
imp 10543 89
imp 7318 10544
imp 10545 89
imp 10518 10546
imp 10547 89
imp 1146 6893
imp 6891 10549
imp 4327 10550
imp 6867 10551
imp 10548 10552
all 10553
all 10554
all 10555
= 7411 1047
imp 10557 89
all 10558
imp 10559 89
imp 10560 1028
+ 1047 1
= 10562 1076
imp 10563 89
all 10564
imp 10565 89
+ 3489 112
= 10567 4293
= 637 7329
imp 10569 89
all 10570
imp 10571 89
+ 7334 127
= 17 10573
imp 10574 89
all 10575
imp 10576 89
imp 10577 89
imp 10572 10578
imp 10579 89
imp 10580 89
imp 7327 10581
imp 10582 89
imp 10583 89
imp 258 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
all 10590
imp 10591 89
imp 10592 1152
imp 10593 89
imp 10594 89
imp 7455 10595
imp 10596 89
imp 10597 89
imp 10568 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
all 10607
imp 10608 89
imp 10609 89
all 10610
imp 10611 89
imp 10566 10612
imp 10613 89
imp 10561 10614
imp 10615 89
imp 7025 1252
imp 7001 10617
imp 6967 10618
imp 10616 10619
all 10620
all 10621
all 10622
all 10623
+ 4020 1
= 10625 590
imp 10626 89
all 10627
imp 10628 89
imp 10629 1028
= 1030 1038
imp 10631 89
all 10632
imp 10633 89
= 1035 5633
v n23
= 169 10636
imp 10637 89
all 10638
imp 10639 89
imp 10640 297
all 10641
all 10642
* 5998 5
s 10644
= 1046 10645
imp 10646 89
all 10647
imp 10648 89
* 1 10645
+ 10650 446
= 17 10651
imp 10652 89
all 10653
imp 10654 89
imp 10655 89
imp 10649 10656
imp 10657 89
imp 10658 89
imp 10643 10659
imp 10660 89
imp 10661 89
imp 258 10662
imp 10663 89
imp 10664 89
all 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 10670 1155
imp 10671 89
imp 10672 89
imp 10635 10673
imp 10674 89
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
all 10679
imp 10680 89
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
all 10685
imp 10686 89
imp 10634 10687
imp 10688 89
imp 10630 10689
imp 10690 89
= 1177 1076
imp 7135 1253
imp 10692 10693
imp 10691 10694
all 10695
all 10696
all 10697
all 10698
all 10699
spec 1262 765 2537
spec 10700 597 10701
spec 10624 446 10702
spec 10556 127 10703
spec 10516 112 10704
spec 10507 17 10705
spec 10474 5 10706
mp 6921 10707 2537
mp 10465 10708 2537
mp 6947 10709 2537
mp 1348 10710 2537
mp 1545 10711 2537
subst 10464 10416 112 10712 10460
subst 10415 10416 10412 10463 10713
imp 6859 6959
imp 4327 9892
imp 10716 89
imp 10717 89
imp 6867 10718
imp 10719 89
imp 10720 89
all 10721
imp 10722 89
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
all 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 6865 10732
imp 10733 89
imp 10715 10734
imp 10735 89
imp 6958 7093
imp 7001 9933
imp 10738 89
imp 10739 89
imp 6967 10740
imp 10741 89
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
all 10749
imp 10750 89
imp 10751 89
all 10752
imp 10753 89
imp 6965 10754
imp 10755 89
imp 10737 10756
imp 10757 89
* 335 597
= 10759 127
imp 5255 10760
imp 6947 10761
imp 7081 10762
imp 10467 10763
imp 10758 10764
imp 7092 7203
imp 7159 7275
imp 10767 89
imp 10768 89
imp 7135 10769
imp 10770 89
imp 10771 89
imp 7101 10772
imp 10773 89
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
all 10778
imp 10779 89
imp 10780 89
all 10781
imp 10782 89
imp 10783 89
all 10784
imp 10785 89
imp 7099 10786
imp 10787 89
imp 10766 10788
imp 10789 89
= 1147 446
imp 6516 10791
imp 1112 10792
imp 10500 10793
imp 10476 10794
imp 10790 10795
all 10796
imp 7202 10517
imp 7269 10524
imp 10799 89
imp 10800 89
imp 7245 10801
imp 10802 89
imp 10803 89
imp 7211 10804
imp 10805 89
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 10815 89
all 10816
imp 10817 89
imp 7209 10818
imp 10819 89
imp 10798 10820
imp 10821 89
imp 6460 6893
imp 4121 10823
imp 3524 10824
imp 10509 10825
imp 10822 10826
all 10827
all 10828
= 1036 0
imp 7312 10830
* 59 1076
= 10832 17
imp 10833 89
imp 1146 10834
imp 10835 89
imp 10836 89
imp 7378 10837
imp 10838 89
imp 10839 89
imp 7354 10840
imp 10841 89
imp 10842 89
imp 7320 10843
imp 10844 89
imp 10845 89
all 10846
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
imp 7318 10857
imp 10858 89
imp 10831 10859
imp 10860 89
imp 1146 7027
imp 6891 10862
imp 4327 10863
imp 6867 10864
imp 10861 10865
all 10866
all 10867
all 10868
spec 10624 590 10702
spec 10869 127 10870
spec 10829 112 10871
spec 10797 17 10872
spec 10765 5 10873
mp 10736 10874 2537
mp 10465 10875 2537
mp 6947 10876 2537
mp 1348 10877 2537
mp 1545 10878 2537
subst 10414 112 10412 10714 10879
= 1 10413
* 8478 590
spec 10455 590 10456
= 10413 6628
refl 8990
law 10885
subst 10884 69 8478 10448 10886
subst 10414 10882 8917 10883 10887
subst 10881 8990 8917 10888 10886
* 590 8478
* 597 8541
= 10891 1
* 5 6616
* 17 6619
= 10894 70
refl 10893
law 10896
subst 10895 6616 6583 6631 10897
* 8333 17
spec 8511 17 8512
* 8342 17
* 8624 112
= 10902 6693
refl 10901
law 10904
subst 10903 8342 8333 8630 10905
= 1 10902
spec 8773 17 8774
subst 10907 10901 10890 10908 10905
subst 10892 10901 10899 10906 10909
subst 10892 10899 10893 10900 10910
subst 10892 10893 8917 10898 10911
= 10410 6627
* 590 69
refl 10914
law 10915
subst 10913 69 8478 10448 10916
subst 10411 10890 8917 10912 10917
subst 10411 8917 8990 10889 10918
subst 10411 8990 10412 10880 10919
subst 10409 69 193 2537 10920
mp 10396 10408 10921
mp 10393 2537 10922
intro 10923
gen 10924
mp 10357 10392 10925
intro 10926
dne 10927
mp 10354 2537 10928
intro 10929
gen 10930
mp 10352 10353 10931
intro 10932
dne 10933
mp 10350 2537 10934
intro 10935
gen 10936
mp 5257 5258 10937
intro 10938
dne 10939
mp 3588 2537 10940
intro 10941
gen 10942
mp 5257 5258 10943
intro 10944
dne 10945
mp 37 2537 10946
intro 10947
gen 10948
mp 1310 3614 10949
intro 10950
dne 10951
mp 104 2537 10952
intro 10953
spec 4890 1 4891
mp 1305 10955 2537
mp 1427 10956 2537
subst 4764 1 0 10957 4817
subst 4604 0 1 10958 4894
mp 104 2537 10959
intro 10960
mp 3587 10954 10961
intro 10962
dne 10963
intro 10964
intro 10965
gen 10966
gen 10967
gen 10968
gen 10969
mp 1433 10349 10970
intro 10971
mp 1268 2537 2537
intro 10973
intro 10974
mp 1295 2537 10975
intro 10976
dne 10977
mp 1267 10978 2537
intro 10979
intro 10980
gen 10981
gen 10982
gen 10983
mp 1301 10972 10984
intro 10985
mp 1173 2537 2537
intro 10987
intro 10988
mp 1175 2537 10989
intro 10990
dne 10991
mp 1034 10992 10243
= 10416 112
= 10417 127
* 127 112
* 10996 597
= 10997 446
* 8938 765
= 10999 590
* 8717 798
= 11001 1
= 1 597
= 4282 1050
imp 11004 89
all 11005
imp 11006 89
+ 1055 798
= 17 11008
imp 11009 89
all 11010
imp 11011 89
imp 11012 89
imp 11007 11013
imp 11014 89
imp 11015 89
imp 1045 11016
imp 11017 89
imp 11018 89
imp 258 11019
imp 11020 89
imp 11021 89
all 11022
imp 11023 89
imp 11024 89
all 11025
imp 11026 89
= 5764 3499
imp 11028 89
all 11029
imp 11030 89
+ 3504 1036
= 17 11032
imp 11033 89
all 11034
imp 11035 89
imp 11036 89
imp 11031 11037
imp 11038 89
imp 11039 89
imp 3496 11040
imp 11041 89
imp 11042 89
imp 258 11043
imp 11044 89
imp 11045 89
all 11046
imp 11047 89
imp 11048 89
all 11049
imp 11050 89
= 740 3499
imp 11052 89
all 11053
imp 11054 89
+ 3504 112
= 17 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11055 11061
imp 11062 89
imp 11063 89
imp 3496 11064
imp 11065 89
imp 11066 89
imp 258 11067
imp 11068 89
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
all 11073
imp 11074 89
= 597 1
imp 11075 11076
imp 11051 11077
= 740 4302
imp 11079 89
all 11080
imp 11081 89
+ 4307 112
= 17 11083
imp 11084 89
all 11085
imp 11086 89
imp 11087 89
imp 11082 11088
imp 11089 89
imp 11090 89
imp 4300 11091
imp 11092 89
imp 11093 89
imp 258 11094
imp 11095 89
imp 11096 89
all 11097
imp 11098 89
imp 11099 89
all 11100
imp 11101 89
imp 11102 104
imp 7025 11103
all 11104
spec 1020 1036 2537
spec 11105 590 11106
spec 11078 17 11107
mp 11027 11108 2537
mp 1075 11109 2537
refl 590
law 11111
subst 11003 590 17 11110 11112
* 8331 798
= 11114 112
= 1 590
= 3478 1087
imp 11117 89
all 11118
imp 11119 89
+ 1092 765
= 17 11121
imp 11122 89
all 11123
imp 11124 89
imp 11125 89
imp 11120 11126
imp 11127 89
imp 11128 89
imp 1083 11129
imp 11130 89
imp 11131 89
imp 258 11132
imp 11133 89
imp 11134 89
all 11135
imp 11136 89
imp 11137 89
all 11138
imp 11139 89
= 740 1050
imp 11141 89
all 11142
imp 11143 89
+ 1055 112
= 17 11145
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
imp 11144 11150
imp 11151 89
imp 11152 89
imp 1045 11153
imp 11154 89
imp 11155 89
imp 258 11156
imp 11157 89
imp 11158 89
all 11159
imp 11160 89
imp 11161 89
all 11162
imp 11163 89
= 590 1
imp 11164 11165
imp 11027 11166
imp 11075 104
imp 6891 11168
all 11169
spec 1020 798 2537
spec 11170 446 11171
spec 11167 5 11172
mp 11140 11173 2537
mp 1112 11174 2537
refl 446
law 11176
subst 11116 446 5 11175 11177
* 70 798
= 11179 112
= 1 446
= 1023 1323
imp 11182 89
all 11183
imp 11184 89
+ 1328 597
= 17 11186
imp 11187 89
all 11188
imp 11189 89
imp 11190 89
imp 11185 11191
imp 11192 89
imp 11193 89
imp 1320 11194
imp 11195 89
imp 11196 89
imp 258 11197
imp 11198 89
imp 11199 89
all 11200
imp 11201 89
imp 11202 89
all 11203
imp 11204 89
= 3478 1601
imp 11206 89
all 11207
imp 11208 89
+ 1606 765
= 17 11210
imp 11211 89
all 11212
imp 11213 89
imp 11214 89
imp 11209 11215
imp 11216 89
imp 11217 89
imp 1598 11218
imp 11219 89
imp 11220 89
imp 258 11221
imp 11222 89
imp 11223 89
all 11224
imp 11225 89
imp 11226 89
all 11227
imp 11228 89
= 446 1
imp 6404 11230
imp 11229 11231
= 740 1087
imp 11233 89
all 11234
imp 11235 89
+ 1092 112
= 17 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11236 11242
imp 11243 89
imp 11244 89
imp 1083 11245
imp 11246 89
imp 11247 89
imp 258 11248
imp 11249 89
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
all 11254
imp 11255 89
imp 11256 104
imp 1112 11257
all 11258
spec 1020 597 2537
spec 11259 127 11260
spec 11232 1 11261
mp 11205 11262 2537
imp 589 297
all 11264
all 11265
* 380 5
s 11267
= 637 11268
imp 11269 89
all 11270
imp 11271 89
* 1 11268
+ 11273 127
= 17 11274
imp 11275 89
all 11276
imp 11277 89
imp 11278 89
imp 11272 11279
imp 11280 89
imp 11281 89
imp 11266 11282
imp 11283 89
imp 11284 89
imp 258 11285
imp 11286 89
imp 11287 89
all 11288
imp 11289 89
imp 11290 89
all 11291
imp 11292 89
+ 798 597
= 1035 11294
+ 1 127
+ 1 765
= 11296 11297
= 127 765
imp 11298 11299
= 9471 13
= 446 5
imp 11301 11302
all 11303
spec 46 112 2537
spec 11304 597 11305
spec 11300 798 11306
+ 1036 127
= 11308 1
+ 1036 765
= 1 11310
refl 11294
law 11312
subst 11311 11294 1036 2537 11313
subst 11309 1036 11294 11314 2537
mp 11295 11307 11315
subst 11293 112 597 11316 2537
mp 6460 11263 11317
refl 127
law 11319
subst 11181 127 1 11318 11320
subst 11180 1 127 11321 2537
subst 11115 5 446 11178 11322
subst 11002 17 590 11113 11323
intro 11324
mp 1148 2537 2537
intro 11326
intro 11327
mp 1150 2537 11328
intro 11329
dne 11330
mp 1148 11325 11331
intro 11332
intro 10316
intro 11334
mp 1150 2537 11335
intro 11336
dne 11337
mp 1146 11333 11338
intro 11339
mp 1151 2537 2537
intro 11341
intro 11342
mp 1153 2537 11343
intro 11344
dne 11345
mp 1151 11340 11346
intro 11347
mp 1112 2537 2537
intro 11349
intro 11350
mp 1153 2537 11351
intro 11352
dne 11353
mp 1112 11348 11354
intro 11355
mp 1154 2537 2537
intro 11357
intro 11358
mp 1156 2537 11359
intro 11360
dne 11361
mp 1154 11356 11362
intro 11363
mp 1075 2537 2537
intro 11365
intro 11366
mp 1156 2537 11367
intro 11368
dne 11369
mp 1075 11364 11370
intro 11371
mp 1157 2537 2537
intro 11373
intro 11374
mp 1159 2537 11375
intro 11376
dne 11377
mp 1157 11372 11378
intro 11379
mp 1037 2537 2537
intro 11381
intro 11382
mp 1159 2537 11383
intro 11384
dne 11385
mp 1037 11380 11386
intro 11387
mp 1160 11388 2537
mp 11000 2537 11389
intro 11390
gen 11391
mp 1162 2537 11392
intro 11393
dne 11394
mp 10998 2537 11395
intro 11396
gen 11397
mp 1165 2537 11398
intro 11399
dne 11400
mp 10995 2537 11401
intro 11402
gen 11403
mp 1168 2537 11404
intro 11405
dne 11406
mp 10994 2537 11407
intro 11408
gen 11409
mp 1171 10993 11410
intro 11411
dne 11412
intro 11413
intro 11414
intro 11415
intro 11416
intro 11417
gen 11418
gen 11419
gen 11420
gen 11421
gen 11422
gen 11423
gen 11424
mp 1263 10986 11425
intro 11426
= 169 1022
imp 11428 89
all 11429
imp 11430 89
imp 11431 297
all 11432
all 11433
* 1745 5
s 11435
= 637 11436
imp 11437 89
all 11438
imp 11439 89
* 1 11436
+ 11441 127
= 17 11442
imp 11443 89
all 11444
imp 11445 89
imp 11446 89
imp 11440 11447
imp 11448 89
imp 11449 89
imp 11434 11450
imp 11451 89
imp 11452 89
imp 258 11453
imp 11454 89
imp 11455 89
all 11456
imp 11457 89
imp 11458 89
all 11459
imp 11460 89
= 740 11436
imp 11462 89
all 11463
imp 11464 89
+ 11441 112
= 17 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
imp 11465 11471
imp 11472 89
imp 11473 89
imp 11434 11474
imp 11475 89
imp 11476 89
imp 258 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
imp 11485 104
imp 11461 11486
all 11487
all 11488
imp 1020 11489
all 11490
imp 917 104
imp 2050 11492
all 11493
all 11494
ind 1020
spec 919 1 2537
mp 917 11497 2537
subst 4764 1 51 11498 4817
spec 919 5 2537
mp 2050 11500 2537
subst 4604 51 1 11499 11501
intro 11502
intro 11503
gen 11504
gen 11505
mp 11495 11496 11506
= 17 385
imp 11508 89
imp 1146 11509
imp 11510 89
imp 11511 89
all 11512
= 169 1222
imp 11514 89
all 11515
imp 11516 89
imp 11517 297
all 11518
all 11519
* 3841 5
s 11521
= 740 11522
imp 11523 89
all 11524
imp 11525 89
* 1 11522
+ 11527 112
= 17 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
imp 11526 11533
imp 11534 89
imp 11535 89
imp 11520 11536
imp 11537 89
imp 11538 89
imp 258 11539
imp 11540 89
imp 11541 89
all 11542
imp 11543 89
imp 11544 89
all 11545
imp 11546 89
= 5 646
imp 11548 89
imp 3332 11549
imp 11550 89
imp 11551 89
all 11552
imp 11553 89
imp 11547 11554
spec 988 17 2537
spec 11555 5 11556
mp 11461 11557 2537
= 17 646
imp 11559 89
imp 3332 11560
imp 11561 89
imp 11562 89
all 11563
= 637 11522
imp 11565 89
all 11566
imp 11567 89
+ 11527 127
= 17 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11568 11574
imp 11575 89
imp 11576 89
imp 11520 11577
imp 11578 89
imp 11579 89
imp 258 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 11585 89
all 11586
imp 11587 89
= 740 2746
imp 11589 89
all 11590
imp 11591 89
+ 2751 112
= 17 11593
imp 11594 89
all 11595
imp 11596 89
imp 11597 89
imp 11592 11598
imp 11599 89
imp 11600 89
imp 2743 11601
imp 11602 89
imp 11603 89
imp 258 11604
imp 11605 89
imp 11606 89
all 11607
imp 11608 89
imp 11609 89
all 11610
imp 11611 89
= 5 5350
imp 11613 89
imp 5255 11614
imp 11615 89
imp 11616 89
all 11617
imp 11618 89
imp 11612 11619
spec 988 112 2537
spec 11620 5 11621
mp 11588 11622 2537
= 6568 1
mp 11559 2537 2537
intro 11625
intro 11626
mp 11561 2537 11627
intro 11628
dne 11629
subst 3616 17 646 11630 3618
= 6568 5350
imp 5255 4604
imp 1511 11633
imp 6516 104
imp 1372 11635
all 11636
spec 11637 5 2537
spec 11634 1 11638
= 112 643
imp 11640 89
imp 1545 11641
mp 1545 2537 2537
intro 11643
intro 11644
mp 11642 2537 11645
intro 11646
dne 11647
mp 1545 11639 11648
mp 3332 2537 2537
intro 11650
intro 11651
mp 11561 2537 11652
intro 11653
dne 11654
mp 3332 11649 11655
refl 643
law 11657
subst 11632 5 1 11656 11658
subst 11624 646 17 11631 11659
mp 11640 2537 2537
intro 11661
intro 11662
mp 11642 2537 11663
intro 11664
dne 11665
subst 10415 643 17 11660 11666
mp 3588 2537 11667
intro 11668
gen 11669
mp 11564 11623 11670
intro 11671
dne 11672
mp 37 2537 11673
intro 11674
gen 11675
mp 11513 11558 11676
intro 11677
dne 11678
intro 11679
intro 11680
gen 11681
gen 11682
intro 11683
gen 11684
mp 11491 11507 11685
mp 1021 11427 11686
intro 11687
imp 944 326
all 11689
imp 991 11690
all 11691
imp 917 326
all 11693
ind 991
spec 317 0 2537
subst 326 51 1 11499 11696
intro 11697
gen 11698
mp 11694 11695 11699
= 5 385
imp 11701 89
imp 1146 11702
imp 11703 89
imp 11704 89
all 11705
imp 11706 89
imp 11485 11707
spec 988 5 2537
spec 11708 1 11709
mp 944 11710 2537
subst 4494 5 979 2537 4762
= 313 636
imp 11713 89
all 11714
imp 11715 89
= 313 643
imp 11717 89
all 11718
imp 11719 89
imp 326 11720
imp 11716 11721
spec 333 168 2537
spec 11722 1 11723
spec 317 17 2537
mp 3144 11724 11725
imp 1146 326
spec 11727 1 2537
mp 978 11728 2537
mp 326 11726 11729
subst 326 979 5 11712 11730
intro 11731
mp 980 2537 2537
intro 11733
intro 11734
mp 982 2537 11735
intro 11736
dne 11737
mp 980 11732 11738
intro 11739
mp 978 2537 2537
intro 11741
intro 11742
mp 982 2537 11743
intro 11744
dne 11745
mp 978 11740 11746
intro 11747
mp 983 11748 2537
mp 322 2537 11749
intro 11750
gen 11751
mp 985 11711 11752
intro 11753
dne 11754
intro 11755
gen 11756
intro 11757
gen 11758
mp 11692 11700 11759
mp 992 11688 11760
intro 11761
imp 11513 89
= 112 646
imp 11764 89
imp 3332 11765
imp 11766 89
imp 11767 89
all 11768
imp 11769 89
s 6568
= 7 11771
imp 11772 89
all 11773
imp 11774 89
* 1 11771
+ 11776 5
= 112 11777
imp 11778 89
all 11779
imp 11780 89
imp 11781 89
imp 11775 11782
imp 11783 89
imp 11784 89
all 11785
= 446 270
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 268 11791
imp 11792 89
imp 11793 89
all 11794
imp 11795 89
all 11796
spec 417 5 2537
spec 11797 1 11798
spec 415 112 11799
= 127 5350
imp 11801 89
imp 5255 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
spec 11805 1 2537
= 127 251
imp 11809 89
all 11810
imp 11811 89
imp 11812 89
imp 249 11813
imp 11814 89
= 590 270
imp 11816 89
all 11817
imp 11818 89
imp 11819 89
imp 268 11820
imp 11821 89
= 590 289
imp 11823 89
all 11824
imp 11825 89
imp 11826 89
imp 287 11827
imp 11828 89
imp 11822 11829
imp 1116 11830
all 11831
all 11832
= 169 1121
imp 11834 89
all 11835
imp 11836 89
+ 1126 17
= 127 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
imp 11837 11843
imp 11844 89
imp 11845 89
imp 11833 11846
imp 11847 89
imp 11848 89
imp 11815 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
spec 3330 17 2537
s 6595
= 243 11856
imp 11857 89
all 11858
imp 11859 89
* 1 11856
+ 11861 51
= 112 11862
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
imp 11860 11867
imp 11868 89
* 281 127
s 11870
= 280 11871
imp 11872 89
all 11873
imp 11874 89
* 1 11871
+ 11876 278
= 446 11877
imp 11878 89
all 11879
imp 11880 89
imp 11881 89
imp 11875 11882
imp 11883 89
imp 822 11884
imp 948 11885
all 11886
all 11887
imp 11888 11785
imp 11889 89
imp 11890 89
imp 11869 11891
imp 11892 89
spec 11852 5 2537
mp 11869 2537 2537
= 740 1222
imp 11896 89
all 11897
imp 11898 89
= 7 462
imp 11900 89
all 11901
imp 11902 89
* 1 462
+ 11904 5
= 590 11905
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
imp 11903 11910
imp 11911 89
+ 11268 1
* 3134 446
s 11914
= 11913 11915
imp 11916 89
all 11917
imp 11918 89
* 1 11915
+ 11920 11267
= 590 11921
imp 11922 89
all 11923
imp 11924 89
imp 11925 89
imp 11919 11926
imp 11927 89
imp 11912 11928
imp 11899 11929
* 281 590
s 11931
= 280 11932
imp 11933 89
all 11934
imp 11935 89
* 1 11932
+ 11937 278
= 597 11938
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
imp 11936 11943
imp 11944 89
imp 606 11945
imp 2740 11946
all 11947
spec 11948 5 2537
spec 11930 1 11949
= 4091 1022
imp 11951 89
all 11952
imp 11953 89
= 740 765
imp 11955 89
all 11956
imp 11957 89
= 6331 5
imp 11959 89
all 11960
imp 11961 89
imp 11962 9662
imp 11958 11963
spec 9667 590 9668
spec 11964 848 11965
mp 948 11966 2537
spec 102 590 2537
mp 11954 11967 11968
mp 11431 11950 11969
mp 822 11970 2537
intro 11971
intro 11972
gen 11973
gen 11974
mp 11888 2537 11975
mp 11784 11976 2537
intro 11977
mp 11890 11895 11978
intro 11979
mp 11893 11894 11980
intro 11981
mp 11854 11855 11982
intro 11983
mp 3332 2537 11984
+ 953 1
* 1745 17
s 11987
= 11986 11988
imp 11989 89
all 11990
imp 11991 89
* 1 11988
+ 11993 952
= 112 11994
imp 11995 89
all 11996
imp 11997 89
imp 11998 89
imp 11992 11999
imp 12000 89
= 637 11988
imp 12002 89
all 12003
imp 12004 89
+ 11993 127
= 112 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12005 12011
imp 12012 89
* 3841 112
s 12014
= 1046 12015
imp 12016 89
all 12017
imp 12018 89
* 1 12015
+ 12020 446
= 127 12021
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
imp 12019 12026
imp 12027 89
= 7 12015
imp 12029 89
all 12030
imp 12031 89
+ 12020 5
= 127 12033
imp 12034 89
all 12035
imp 12036 89
imp 12037 89
imp 12032 12038
imp 12039 89
imp 12040 10415
imp 12028 12041
* 2744 127
s 12043
= 169 12044
imp 12045 89
all 12046
imp 12047 89
* 1 12044
+ 12049 17
= 446 12050
imp 12051 89
all 12052
imp 12053 89
imp 12054 89
imp 12048 12055
imp 12056 89
= 7 12044
imp 12058 89
all 12059
imp 12060 89
+ 12049 5
= 446 12062
imp 12063 89
all 12064
imp 12065 89
imp 12066 89
imp 12061 12067
imp 12068 89
imp 12069 104
imp 12057 12070
all 12071
= 169 462
imp 12073 89
all 12074
imp 12075 89
+ 11904 17
= 590 12077
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
imp 12076 12082
imp 12083 89
imp 11912 104
imp 12084 12085
all 12086
all 12087
= 597 540
imp 12089 89
all 12090
imp 12091 89
imp 12092 89
imp 538 12093
imp 12094 89
= 597 692
imp 12096 89
all 12097
imp 12098 89
imp 12099 89
imp 691 12100
imp 12101 89
imp 12102 104
imp 12095 12103
all 12104
all 12105
all 12106
spec 705 17 2537
spec 12107 5 12108
spec 12088 636 12109
spec 12072 112 12110
spec 12042 646 12111
mp 12013 12112 2537
= 1046 638
imp 12114 89
all 12115
imp 12116 89
= 3371 848
imp 12118 89
all 12119
imp 12120 89
s 6571
= 7 12122
imp 12123 89
all 12124
imp 12125 89
* 1 12122
+ 12127 5
= 127 12128
imp 12129 89
all 12130
imp 12131 89
imp 12132 89
imp 12126 12133
imp 12134 89
+ 1121 1
= 12136 12015
imp 12137 89
all 12138
imp 12139 89
+ 12020 1120
= 127 12141
imp 12142 89
all 12143
imp 12144 89
imp 12145 89
imp 12140 12146
imp 12147 89
imp 12135 12148
imp 12121 12149
imp 11431 11885
all 12151
spec 12152 127 2537
spec 12150 1 12153
spec 92 636 2537
mp 12117 12154 12155
mp 11784 12156 2537
mp 12001 12113 12157
mp 11764 11985 12158
intro 12159
mp 11767 11808 12160
intro 12161
mp 11807 2537 12162
intro 12163
gen 12164
mp 11786 11800 12165
intro 12166
dne 12167
intro 12168
mp 932 2537 2537
intro 12170
intro 12171
mp 934 2537 12172
intro 12173
dne 12174
mp 932 12169 12175
intro 12176
mp 855 2537 2537
intro 12178
intro 12179
mp 934 2537 12180
intro 12181
dne 12182
mp 855 12177 12183
intro 12184
mp 935 2537 2537
intro 12186
intro 12187
mp 937 2537 12188
intro 12189
dne 12190
mp 935 12185 12191
intro 12192
mp 258 2537 2537
intro 12194
intro 12195
mp 937 2537 12196
intro 12197
dne 12198
mp 258 12193 12199
intro 12200
mp 938 12201 2537
mp 11770 2537 12202
intro 12203
gen 12204
mp 940 2537 12205
intro 12206
dne 12207
mp 11763 2537 12208
intro 12209
gen 12210
mp 943 2537 12211
intro 12212
dne 12213
intro 12214
gen 12215
gen 12216
mp 989 11762 12217
intro 12218
= 5 51
= 17 51
= 637 11856
imp 12222 89
all 12223
imp 12224 89
+ 11861 127
= 112 12226
imp 12227 89
all 12228
imp 12229 89
imp 12230 89
imp 12225 12231
imp 12232 89
= 7 11856
imp 12234 89
all 12235
imp 12236 89
+ 11861 5
= 112 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12237 12243
imp 12244 89
imp 12245 3592
imp 12233 12246
s 6598
= 169 12248
imp 12249 89
all 12250
imp 12251 89
* 1 12248
+ 12253 17
= 127 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12252 12259
imp 12260 89
= 7 12248
imp 12262 89
all 12263
imp 12264 89
+ 12253 5
= 127 12266
imp 12267 89
all 12268
imp 12269 89
imp 12270 89
imp 12265 12271
imp 12272 89
imp 12273 104
imp 12261 12274
all 12275
= 590 540
imp 12277 89
all 12278
imp 12279 89
imp 12280 89
imp 538 12281
imp 12282 89
= 590 692
imp 12284 89
all 12285
imp 12286 89
imp 12287 89
imp 691 12288
imp 12289 89
imp 12290 104
imp 12283 12291
all 12292
all 12293
all 12294
spec 705 5 2537
spec 12295 1 12296
spec 703 0 12297
spec 12276 17 12298
spec 12247 51 12299
mp 905 12300 2537
mp 258 12301 2537
intro 12302
mp 905 2537 2537
intro 12304
intro 12305
mp 907 2537 12306
intro 12307
dne 12308
mp 905 12303 12309
intro 12310
mp 300 2537 2537
intro 12312
intro 12313
mp 907 2537 12314
intro 12315
dne 12316
mp 300 12311 12317
intro 12318
mp 908 2537 2537
intro 12320
intro 12321
mp 910 2537 12322
intro 12323
dne 12324
mp 908 12319 12325
intro 12326
mp 910 2537 12196
intro 12328
dne 12329
mp 258 12327 12330
intro 12331
mp 911 12332 2537
mp 12221 2537 12333
intro 12334
gen 12335
mp 913 2537 12336
intro 12337
dne 12338
mp 12220 2537 12339
intro 12340
gen 12341
mp 916 2537 12342
intro 12343
dne 12344
intro 12345
gen 12346
mp 920 12219 12347
intro 12348
imp 944 89
all 12350
imp 12351 89
imp 892 12352
all 12353
imp 917 89
all 12355
imp 12356 89
ind 892
spec 12355 51 2537
mp 312 12359 2537
intro 12360
mp 12357 12358 12361
imp 11485 89
all 12363
imp 12364 89
spec 12363 58 2537
* 638 112
s 12367
+ 12368 1
= 12369 11436
imp 12370 89
all 12371
imp 12372 89
+ 11441 12367
= 17 12374
imp 12375 89
all 12376
imp 12377 89
imp 12378 89
imp 12373 12379
imp 12380 89
imp 12381 89
imp 11434 12382
imp 12383 89
imp 12384 89
imp 258 12385
imp 12386 89
imp 12387 89
all 12388
imp 12389 89
imp 12390 89
all 12391
imp 12392 89
imp 978 12393
spec 888 5 2537
spec 12394 1 12395
mp 847 12396 2537
mp 886 12366 12397
intro 12398
mp 12365 2537 12399
intro 12400
gen 12401
mp 891 2537 12402
intro 12403
dne 12404
intro 12405
gen 12406
mp 12354 12362 12407
mp 893 12349 12408
intro 12409
* 638 127
s 12411
+ 12412 1
= 12413 11436
imp 12414 89
all 12415
imp 12416 89
+ 11441 12411
= 17 12418
imp 12419 89
all 12420
imp 12421 89
imp 12422 89
imp 12417 12423
imp 12424 89
imp 12425 89
imp 11434 12426
imp 12427 89
imp 12428 89
imp 258 12429
imp 12430 89
imp 12431 89
all 12432
imp 12433 89
imp 12434 89
all 12435
imp 12436 89
* 848 446
s 12438
+ 12439 1
= 12440 11522
imp 12441 89
all 12442
imp 12443 89
+ 11527 12438
= 17 12445
imp 12446 89
all 12447
imp 12448 89
imp 12449 89
imp 12444 12450
imp 12451 89
imp 12452 89
imp 11520 12453
imp 12454 89
imp 12455 89
imp 258 12456
imp 12457 89
imp 12458 89
all 12459
imp 12460 89
imp 12461 89
all 12462
imp 12463 89
= 7 459
imp 12465 89
all 12466
imp 12467 89
* 1 459
+ 12469 5
= 590 12470
imp 12471 89
all 12472
imp 12473 89
imp 12474 89
imp 12468 12475
imp 12476 89
imp 12477 277
imp 11517 12478
all 12479
all 12480
imp 12481 89
imp 12452 12482
imp 12483 89
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
imp 606 277
imp 2740 12490
all 12491
all 12492
imp 12493 89
imp 11600 12494
imp 12495 89
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
all 12500
imp 12501 89
* 380 17
= 798 767
imp 12504 89
all 12505
imp 12506 89
imp 12507 89
imp 764 12508
imp 12509 89
imp 12510 277
imp 758 12511
all 12512
all 12513
imp 12514 89
imp 754 12515
imp 12516 89
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
all 12521
imp 12522 89
all 12523
all 12524
spec 790 5 2537
spec 12525 1 12526
spec 788 380 12527
spec 12502 12503 12528
* 1022 590
s 12530
+ 12531 1
= 12532 2746
imp 12533 89
all 12534
imp 12535 89
+ 2751 12530
= 17 12537
imp 12538 89
all 12539
imp 12540 89
imp 12541 89
imp 12536 12542
imp 12543 89
imp 12544 89
imp 2743 12545
imp 12546 89
imp 12547 89
imp 258 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
* 1222 597
s 12557
+ 12558 1
= 12559 2915
imp 12560 89
all 12561
imp 12562 89
+ 2920 12557
= 17 12564
imp 12565 89
all 12566
imp 12567 89
imp 12568 89
imp 12563 12569
imp 12570 89
imp 12571 89
imp 2912 12572
imp 12573 89
imp 12574 89
imp 258 12575
imp 12576 89
imp 12577 89
all 12578
imp 12579 89
imp 12580 89
all 12581
imp 12582 89
= 112 251
imp 12584 89
all 12585
imp 12586 89
imp 12587 89
imp 249 12588
imp 12589 89
= 446 289
imp 12591 89
all 12592
imp 12593 89
imp 12594 89
imp 287 12595
imp 12596 89
imp 11793 12597
imp 2740 12598
all 12599
all 12600
= 112 12537
imp 12602 89
all 12603
imp 12604 89
imp 12605 89
imp 12536 12606
imp 12607 89
imp 12608 89
imp 12601 12609
imp 12610 89
imp 12611 89
imp 12590 12612
imp 12613 89
imp 12614 89
all 12615
imp 12616 89
spec 12581 5 2537
spec 12615 1 2537
= 243 12248
imp 12620 89
all 12621
imp 12622 89
+ 12253 51
= 127 12624
imp 12625 89
all 12626
imp 12627 89
imp 12628 89
imp 12623 12629
imp 12630 89
= 313 848
imp 12632 89
all 12633
imp 12634 89
= 313 1022
imp 12636 89
all 12637
imp 12638 89
* 51 127
s 12640
= 7 12641
imp 12642 89
all 12643
imp 12644 89
* 1 12641
+ 12646 5
= 446 12647
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 12645 12652
imp 12653 89
imp 12654 12245
imp 12639 12655
spec 12480 0 2537
spec 12656 51 12657
spec 317 446 2537
mp 12635 12658 12659
mp 12631 12660 2537
mp 258 2537 12661
= 5 597
imp 12663 89
* 281 446
s 12665
= 280 12666
imp 12667 89
all 12668
imp 12669 89
* 1 12666
+ 12671 278
= 590 12672
imp 12673 89
all 12674
imp 12675 89
imp 12676 89
imp 12670 12677
imp 12678 89
= 2895 1222
imp 12680 89
all 12681
imp 12682 89
= 3135 1187
imp 12684 89
all 12685
imp 12686 89
* 3134 590
s 12688
= 7 12689
imp 12690 89
all 12691
imp 12692 89
* 1 12689
+ 12694 5
= 597 12695
imp 12696 89
all 12697
imp 12698 89
imp 12699 89
imp 12693 12700
imp 12701 89
* 3134 127
s 12703
= 7 12704
imp 12705 89
all 12706
imp 12707 89
* 1 12704
+ 12709 5
= 446 12710
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 12708 12715
imp 12716 89
imp 12702 12717
imp 12687 12718
imp 774 12477
imp 2909 12720
all 12721
spec 12722 6 2537
spec 12719 58 12723
= 3135 6
imp 12725 89
all 12726
imp 12727 89
imp 9662 12728
spec 175 6 2537
spec 12729 597 12730
mp 1116 12731 2537
mp 12683 12724 12732
= 740 798
imp 12734 89
all 12735
imp 12736 89
* 380 590
s 12738
= 7 12739
imp 12740 89
all 12741
imp 12742 89
* 1 12739
+ 12744 5
= 597 12745
imp 12746 89
all 12747
imp 12748 89
imp 12749 89
imp 12743 12750
imp 12751 89
= 11913 12689
imp 12753 89
all 12754
imp 12755 89
+ 12694 11267
= 597 12757
imp 12758 89
all 12759
imp 12760 89
imp 12761 89
imp 12756 12762
imp 12763 89
imp 12752 12764
imp 12737 12765
* 281 597
s 12767
= 280 12768
imp 12769 89
all 12770
imp 12771 89
* 1 12768
+ 12773 278
= 765 12774
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
imp 12772 12779
imp 12780 89
imp 774 12781
imp 1218 12782
all 12783
spec 12784 5 2537
spec 12766 1 12785
mp 1116 12786 2537
all 12722
imp 1899 808
all 12789
all 12790
= 740 1187
imp 12792 89
all 12793
imp 12794 89
imp 699 12752
imp 12795 12796
imp 12791 12797
* 168 798
s 12799
= 7 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 5
= 1036 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
imp 12813 774
imp 1689 12814
all 12815
all 12816
imp 12477 774
imp 2909 12818
imp 12817 12819
all 12820
* 168 1036
s 12822
= 7 12823
imp 12824 89
all 12825
imp 12826 89
* 1 12823
+ 12828 5
= 1179 12829
imp 12830 89
all 12831
imp 12832 89
imp 12833 89
imp 12827 12834
imp 12835 89
imp 12836 807
imp 589 12837
all 12838
all 12839
imp 606 807
imp 815 12841
imp 12840 12842
all 12843
all 12844
* 168 1179
s 12846
= 7 12847
imp 12848 89
all 12849
imp 12850 89
* 1 12847
+ 12852 5
= 1084 12853
imp 12854 89
all 12855
imp 12856 89
imp 12857 89
imp 12851 12858
imp 12859 89
= 1036 599
imp 12861 89
all 12862
imp 12863 89
imp 12864 89
imp 596 12865
imp 12866 89
imp 12860 12867
imp 589 12868
all 12869
all 12870
= 765 718
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 716 12876
imp 12877 89
imp 12878 12813
imp 815 12879
imp 12871 12880
all 12881
all 12882
all 12883
* 168 1084
s 12885
= 7 12886
imp 12887 89
all 12888
imp 12889 89
* 1 12886
+ 12891 5
= 1047 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12890 12897
imp 12898 89
imp 12899 606
imp 589 12900
all 12901
all 12902
imp 822 12836
imp 815 12904
imp 12903 12905
all 12906
all 12907
all 12908
all 12909
= 1076 800
imp 12911 89
all 12912
imp 12913 89
imp 12914 89
imp 797 12915
imp 12916 89
imp 12917 606
imp 589 12918
all 12919
all 12920
= 1084 599
imp 12922 89
all 12923
imp 12924 89
imp 12925 89
imp 596 12926
imp 12927 89
imp 822 12928
imp 815 12929
imp 12921 12930
all 12931
all 12932
all 12933
all 12934
all 12935
spec 831 446 2537
spec 12936 127 12937
spec 12910 112 12938
spec 12884 17 12939
spec 12845 1022 12940
spec 12821 5 12941
spec 12798 1 12942
mp 12788 12943 2537
mp 11517 12944 2537
mp 277 12945 2537
mp 12477 12787 12946
mp 12679 12733 12947
intro 12948
= 25 765
imp 12950 89
all 12951
imp 12952 89
imp 4604 89
imp 12954 9662
imp 121 12955
spec 210 5 2537
spec 12956 597 12957
= 740 6
imp 12959 89
all 12960
imp 12961 89
imp 12962 121
spec 349 5 2537
spec 12963 597 12964
mp 11517 12965 2537
mp 12953 12958 12966
mp 12664 12967 2537
mp 1116 12949 12968
mp 296 2537 12969
intro 12970
* 6 17
s 12972
+ 12973 1
* 2728 127
s 12975
= 12974 12976
imp 12977 89
all 12978
imp 12979 89
* 1 12976
+ 12981 12972
= 446 12982
imp 12983 89
all 12984
imp 12985 89
imp 12986 89
imp 12980 12987
imp 12988 89
subst 4494 5 597 2537 4762
+ 1189 1
* 1903 127
s 12992
= 12991 12993
imp 12994 89
all 12995
imp 12996 89
* 1 12993
+ 12998 1188
= 446 12999
imp 13000 89
all 13001
imp 13002 89
imp 13003 89
imp 12997 13004
imp 13005 89
= 7 5356
imp 13007 89
all 13008
imp 13009 89
* 1 5356
+ 13011 5
= 127 13012
imp 13013 89
all 13014
imp 13015 89
imp 13016 89
imp 13010 13017
imp 13018 89
= 1023 5356
imp 13020 89
all 13021
imp 13022 89
+ 13011 597
= 127 13024
imp 13025 89
all 13026
imp 13027 89
imp 13028 89
imp 13023 13029
imp 13030 89
= 3478 5383
imp 13032 89
all 13033
imp 13034 89
* 1 5383
+ 13036 765
= 446 13037
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
imp 13035 13042
imp 13043 89
= 7 5383
imp 13045 89
all 13046
imp 13047 89
+ 13036 5
= 446 13049
imp 13050 89
all 13051
imp 13052 89
imp 13053 89
imp 13048 13054
imp 13055 89
imp 13056 11076
imp 13044 13057
= 169 5410
imp 13059 89
all 13060
imp 13061 89
* 1 5410
+ 13063 17
= 590 13064
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 13062 13069
imp 13070 89
= 7 5410
imp 13072 89
all 13073
imp 13074 89
+ 13063 5
= 590 13076
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 13075 13081
imp 13082 89
imp 13083 104
imp 13071 13084
all 13085
= 169 12739
imp 13087 89
all 13088
imp 13089 89
+ 12744 17
= 597 13091
imp 13092 89
all 13093
imp 13094 89
imp 13095 89
imp 13090 13096
imp 13097 89
imp 12752 104
imp 13098 13099
all 13100
all 13101
= 765 540
imp 13103 89
all 13104
imp 13105 89
imp 13106 89
imp 538 13107
imp 13108 89
= 765 692
imp 13110 89
all 13111
imp 13112 89
imp 13113 89
imp 691 13114
imp 13115 89
imp 13116 104
imp 13109 13117
all 13118
all 13119
all 13120
spec 705 112 2537
spec 13121 17 13122
spec 13102 597 13123
spec 13086 590 13124
spec 13058 1 13125
* 1222 446
s 13127
= 1023 13128
imp 13129 89
all 13130
imp 13131 89
* 1 13128
+ 13133 597
= 590 13134
imp 13135 89
all 13136
imp 13137 89
imp 13138 89
imp 13132 13139
imp 13140 89
= 3478 1222
imp 13142 89
all 13143
imp 13144 89
= 4282 1187
imp 13146 89
all 13147
imp 13148 89
* 1187 590
s 13150
= 7 13151
imp 13152 89
all 13153
imp 13154 89
* 1 13151
+ 13156 5
= 597 13157
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 13155 13162
imp 13163 89
imp 13164 13056
imp 13149 13165
spec 12722 597 2537
spec 13166 590 13167
spec 92 1022 2537
mp 13145 13168 13169
mp 13141 13170 2537
mp 13031 13126 13171
= 169 503
imp 13173 89
all 13174
imp 13175 89
* 1 503
+ 13177 17
= 446 13178
imp 13179 89
all 13180
imp 13181 89
imp 13182 89
imp 13176 13183
imp 13184 89
subst 13185 5 597 2537 2537
mp 13019 13172 13186
subst 13006 590 1 13187 2537
subst 12989 597 5 12990 13188
mp 296 2537 13189
intro 13190
mp 12664 12971 13191
intro 13192
dne 13193
intro 13194
intro 13195
gen 13196
gen 13197
mp 11520 2537 13198
mp 12452 13199 2537
intro 13200
mp 12455 12662 13201
intro 13202
mp 12458 12619 13203
intro 13204
mp 12617 12618 13205
intro 13206
intro 13207
mp 12481 2537 2537
intro 13209
intro 13210
mp 12483 2537 13211
intro 13212
dne 13213
mp 12481 13208 13214
intro 13215
mp 12452 2537 2537
intro 13217
intro 13218
mp 12483 2537 13219
intro 13220
dne 13221
mp 12452 13216 13222
intro 13223
mp 12484 13224 2537
mp 12583 2537 13225
intro 13226
gen 13227
mp 12486 2537 13228
intro 13229
dne 13230
mp 12556 2537 13231
intro 13232
gen 13233
mp 12489 12529 13234
intro 13235
dne 13236
intro 13237
mp 754 2537 2537
intro 13239
intro 13240
mp 837 2537 13241
intro 13242
dne 13243
mp 754 13238 13244
intro 13245
mp 835 2537 2537
intro 13247
intro 13248
mp 837 2537 13249
intro 13250
dne 13251
mp 835 13246 13252
intro 13253
mp 838 2537 2537
intro 13255
intro 13256
mp 840 2537 13257
intro 13258
dne 13259
mp 838 13254 13260
intro 13261
mp 840 2537 12196
intro 13263
dne 13264
mp 258 13262 13265
intro 13266
mp 841 13267 2537
mp 12464 2537 13268
intro 13269
gen 13270
mp 843 2537 13271
intro 13272
dne 13273
mp 12437 2537 13274
intro 13275
gen 13276
mp 846 2537 13277
intro 13278
dne 13279
intro 13280
gen 13281
gen 13282
mp 889 12410 13283
intro 13284
* 380 597
s 13286
= 7 13287
imp 13288 89
all 13289
imp 13290 89
* 1 13287
+ 13292 5
= 765 13293
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 13291 13298
imp 13299 89
imp 13300 89
all 13301
imp 807 89
all 13303
imp 13304 89
= 1036 270
imp 13306 89
all 13307
imp 13308 89
imp 13309 89
imp 268 13310
imp 13311 89
imp 13312 89
all 13313
imp 13314 89
all 13315
spec 417 590 2537
spec 13316 446 13317
spec 13305 5 13318
= 169 13287
imp 13320 89
all 13321
imp 13322 89
+ 13292 17
= 765 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13323 13329
imp 13330 89
* 636 765
s 13332
= 7 13333
imp 13334 89
all 13335
imp 13336 89
* 1 13333
+ 13338 5
= 798 13339
imp 13340 89
all 13341
imp 13342 89
imp 13343 89
imp 13337 13344
imp 13345 89
* 636 590
s 13347
= 169 13348
imp 13349 89
all 13350
imp 13351 89
* 1 13348
+ 13353 17
= 597 13354
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 13352 13359
imp 13360 89
= 7 13348
imp 13362 89
all 13363
imp 13364 89
+ 13353 5
= 597 13366
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13365 13371
imp 13372 89
imp 13373 104
imp 13361 13374
* 638 597
s 13376
= 169 13377
imp 13378 89
all 13379
imp 13380 89
* 1 13377
+ 13382 17
= 765 13383
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 13381 13388
imp 13389 89
= 7 13377
imp 13391 89
all 13392
imp 13393 89
+ 13382 5
= 765 13395
imp 13396 89
all 13397
imp 13398 89
imp 13399 89
imp 13394 13400
imp 13401 89
imp 13402 104
imp 13390 13403
all 13404
* 380 765
s 13406
= 169 13407
imp 13408 89
all 13409
imp 13410 89
* 1 13407
+ 13412 17
= 798 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13411 13418
imp 13419 89
= 7 13407
imp 13421 89
all 13422
imp 13423 89
+ 13412 5
= 798 13425
imp 13426 89
all 13427
imp 13428 89
imp 13429 89
imp 13424 13430
imp 13431 89
imp 13432 104
imp 13420 13433
all 13434
all 13435
= 1036 540
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 538 13441
imp 13442 89
= 1036 692
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 691 13448
imp 13449 89
imp 13450 104
imp 13443 13451
all 13452
all 13453
all 13454
spec 705 446 2537
spec 13455 127 13456
spec 13436 17 13457
spec 13405 1 13458
spec 13375 5 13459
imp 13346 13373
imp 1683 13461
imp 758 12814
all 13463
spec 13464 17 2537
spec 13462 1 13465
mp 1893 13466 2537
mp 13300 13467 2537
mp 11912 13460 13468
mp 12084 13469 2537
subst 13346 1 5 13470 2537
mp 13331 2537 13471
intro 13472
gen 13473
mp 13302 13319 13474
intro 13475
dne 13476
intro 13477
intro 13478
intro 13479
gen 13480
gen 13481
gen 13482
gen 13483
gen 13484
gen 13485
gen 13486
mp 832 13285 13487
intro 13488
imp 445 365
imp 326 13490
all 13491
+ 446 17
+ 13493 1
= 13494 5
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
imp 13501 89
imp 326 13502
imp 13503 89
imp 13504 89
all 13505
+ 1312 1
= 13507 5
imp 13508 89
all 13509
imp 13510 89
imp 13511 89
imp 368 13512
imp 13513 89
imp 13514 89
imp 326 13515
imp 13516 89
imp 13517 89
all 13518
imp 13519 89
spec 378 113 2537
spec 13520 5 13521
imp 807 277
imp 948 13523
all 13524
all 13525
imp 13526 89
imp 1004 13527
imp 13528 89
imp 13529 89
all 13530
imp 13531 89
imp 13532 89
all 13533
imp 13534 89
imp 774 725
imp 758 13536
all 13537
all 13538
imp 13539 89
all 13540
= 3721 5
imp 13542 89
all 13543
imp 13544 89
imp 3610 365
imp 326 13546
all 13547
= 1030 5
imp 13549 89
all 13550
imp 13551 89
imp 807 725
imp 948 13553
all 13554
all 13555
imp 13556 89
all 13557
imp 13558 89
imp 13552 13559
imp 13548 13560
imp 326 13561
imp 12813 725
imp 589 13563
all 13564
all 13565
imp 13566 89
all 13567
imp 13568 89
imp 10219 13569
imp 368 13570
imp 326 13571
all 13572
= 1179 599
imp 13574 89
all 13575
imp 13576 89
imp 13577 89
imp 596 13578
imp 13579 89
imp 13580 725
imp 589 13581
all 13582
all 13583
imp 13584 89
all 13585
imp 13586 89
imp 11962 13587
imp 368 13588
imp 326 13589
all 13590
all 13591
spec 738 127 2537
spec 13592 112 13593
spec 13573 17 13594
spec 13562 1 13595
mp 326 13596 2537
mp 13492 13597 2537
= 3721 13493
imp 13599 89
all 13600
imp 13601 89
= 1030 1312
imp 13603 89
all 13604
imp 13605 89
imp 13511 13552
imp 13606 13607
= 4091 17
imp 13609 89
all 13610
imp 13611 89
imp 108 10219
imp 13612 13613
all 13614
spec 125 127 2537
spec 13615 6745 13616
spec 13608 1 13617
= 6745 6745
spec 13600 5 2537
refl 6745
law 13621
mp 13619 13620 13622
intro 13623
mp 13602 13618 13624
mp 13498 13625 2537
mp 13545 13598 13626
imp 12813 277
imp 1116 13628
all 13629
all 13630
imp 13631 89
imp 3257 13632
imp 13633 89
imp 13634 89
all 13635
imp 13636 89
imp 13637 89
all 13638
imp 13639 89
= 637 12368
imp 13641 89
all 13642
imp 13643 89
* 1 12368
+ 13645 127
= 5 13646
imp 13647 89
all 13648
imp 13649 89
imp 13650 89
imp 13644 13651
imp 13652 89
= 127 12470
imp 13654 89
all 13655
imp 13656 89
imp 13657 89
imp 12468 13658
imp 13659 89
= 112 12470
imp 13661 89
all 13662
imp 13663 89
imp 13664 89
imp 12468 13665
imp 13666 89
imp 13660 13667
imp 948 13668
all 13669
all 13670
imp 13671 89
imp 13653 13672
imp 13673 89
imp 13674 89
all 13675
imp 3610 494
imp 326 13677
all 13678
= 8 590
imp 13680 89
all 13681
imp 13682 89
imp 13683 575
imp 326 13684
all 13685
* 848 127
s 13687
= 169 13688
imp 13689 89
all 13690
imp 13691 89
* 1 13688
+ 13693 17
= 5 13694
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
imp 13692 13699
imp 13700 89
= 446 599
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 596 13706
imp 13707 89
imp 13708 613
imp 1116 13709
all 13710
all 13711
imp 13712 89
imp 13701 13713
imp 13714 89
imp 13715 89
all 13716
imp 13717 89
imp 361 13718
imp 13686 13719
imp 571 13720
imp 361 450
imp 326 13722
all 13723
= 5 12077
imp 13725 89
all 13726
imp 13727 89
imp 13728 89
imp 12076 13729
imp 13730 89
= 590 767
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 764 13736
imp 13737 89
= 112 767
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 764 13743
imp 13744 89
imp 13738 13745
imp 589 13746
all 13747
all 13748
imp 13749 89
imp 13731 13750
imp 13751 89
imp 13752 89
all 13753
imp 13754 89
imp 445 13755
imp 13724 13756
imp 441 13757
all 13758
spec 629 1 2537
spec 628 5 13760
spec 13759 112 13761
spec 13721 17 13762
mp 322 13763 2537
mp 13679 13764 2537
= 13507 17
imp 13766 89
all 13767
imp 13768 89
= 113 1312
imp 13770 89
all 13771
imp 13772 89
= 128 3889
imp 13774 89
all 13775
imp 13776 89
+ 3889 1
= 13778 5
imp 13779 89
all 13780
imp 13781 89
imp 13782 710
imp 13777 13783
= 3721 17
imp 13785 89
all 13786
imp 13787 89
imp 108 13545
imp 13788 13789
all 13790
spec 125 17 2537
spec 13791 13493 13792
spec 13784 5 13793
+ 17 446
= 13795 13493
spec 13771 446 2537
+ 1 112
= 113 13798
spec 15 17 2537
spec 13799 446 13800
mp 13796 13797 13801
intro 13802
mp 13773 13794 13803
mp 13769 13804 2537
mp 117 13765 13805
= 3371 1520
imp 13807 89
all 13808
imp 13809 89
+ 1525 590
= 17 13811
imp 13812 89
all 13813
imp 13814 89
imp 13815 89
imp 13810 13816
imp 13817 89
imp 12836 277
imp 1515 13819
all 13820
all 13821
imp 13822 89
imp 13818 13823
imp 13824 89
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
all 13829
imp 13830 89
spec 13829 1 2537
imp 807 13667
imp 948 13833
all 13834
all 13835
imp 13836 89
imp 13653 13837
imp 13838 89
spec 13635 17 2537
mp 13653 2537 2537
= 446 12745
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 12743 13846
imp 13847 89
= 127 12745
imp 13849 89
all 13850
imp 13851 89
imp 13852 89
imp 12743 13853
imp 13854 89
imp 13848 13855
imp 11958 13856
= 446 767
imp 13858 89
all 13859
imp 13860 89
imp 13861 89
imp 764 13862
imp 13863 89
imp 13738 13864
imp 1515 13865
all 13866
spec 13867 5 2537
spec 13857 1 13868
mp 948 13869 2537
* 380 798
s 13871
= 7 13872
imp 13873 89
all 13874
imp 13875 89
* 1 13872
+ 13877 5
= 1036 13878
imp 13879 89
all 13880
imp 13881 89
imp 13882 89
imp 13876 13883
imp 13884 89
imp 13885 13848
imp 11958 13886
imp 12836 13738
imp 1515 13888
all 13889
spec 13890 5 2537
spec 13887 1 13891
mp 948 13892 2537
mp 807 13893 2537
mp 13660 13870 13894
intro 13895
intro 13896
gen 13897
gen 13898
mp 13836 13841 13899
intro 13900
mp 13839 13840 13901
intro 13902
mp 13637 13832 13903
intro 13904
intro 13905
mp 13671 2537 2537
intro 13907
intro 13908
mp 13673 2537 13909
intro 13910
dne 13911
mp 13671 13906 13912
intro 13913
intro 13841
intro 13915
mp 13673 2537 13916
intro 13917
dne 13918
mp 13653 13914 13919
intro 13920
mp 13674 13921 2537
mp 13831 2537 13922
intro 13923
gen 13924
mp 13676 13806 13925
intro 13926
dne 13927
mp 13640 2537 13928
intro 13929
gen 13930
mp 13541 13627 13931
intro 13932
dne 13933
intro 13934
mp 13498 2537 2537
intro 13936
intro 13937
mp 13500 2537 13938
intro 13939
dne 13940
mp 13498 13935 13941
intro 13942
mp 13492 2537 2537
intro 13944
intro 13945
mp 13500 2537 13946
intro 13947
dne 13948
mp 13492 13943 13949
intro 13950
mp 13501 2537 2537
intro 13952
intro 13953
mp 13503 2537 13954
intro 13955
dne 13956
mp 13501 13951 13957
intro 13958
mp 326 2537 2537
intro 13960
intro 13961
mp 13503 2537 13962
intro 13963
dne 13964
mp 326 13959 13965
intro 13966
mp 13504 13967 2537
mp 13535 2537 13968
intro 13969
gen 13970
mp 13506 13522 13971
intro 13972
dne 13973
gen 13974
gen 13975
gen 13976
gen 13977
mp 791 13489 13978
intro 13979
= 169 127
imp 13981 89
all 13982
imp 13983 89
imp 774 13667
imp 13984 13985
all 13986
all 13987
imp 13988 89
all 13989
imp 13990 89
imp 361 13991
all 13992
spec 13992 5 2537
spec 92 5 2537
mp 4989 13994 13995
intro 13996
= 169 636
imp 13998 89
all 13999
imp 14000 89
imp 14001 13985
all 14002
all 14003
imp 14004 89
all 14005
imp 14006 89
imp 501 14007
imp 13992 14008
all 14009
imp 262 726
all 14011
all 14012
imp 14013 89
all 14014
imp 14015 89
imp 2993 14016
ind 13992
= 0 270
imp 14019 89
all 14020
imp 14021 89
imp 14022 89
imp 268 14023
imp 14024 89
imp 12477 14025
imp 262 14026
all 14027
all 14028
spec 14014 0 2537
imp 97 9662
imp 3076 14031
spec 9667 0 9668
spec 14032 5 14033
mp 262 14034 2537
spec 97 5 2537
mp 2993 14035 14036
mp 4984 9658 14037
intro 14038
dne 14039
intro 14040
intro 14041
gen 14042
gen 14043
mp 14029 14030 14044
intro 14045
intro 14046
mp 14017 14018 14047
mp 361 2537 2537
= 169 638
imp 14050 89
all 14051
imp 14052 89
imp 807 613
imp 14053 14054
all 14055
all 14056
imp 14057 89
all 14058
imp 14059 89
imp 12752 89
all 14061
imp 774 89
all 14063
imp 14064 89
= 798 270
imp 14066 89
all 14067
imp 14068 89
imp 14069 89
imp 268 14070
imp 14071 89
imp 14072 89
all 14073
imp 14074 89
all 14075
spec 417 446 2537
spec 14076 127 14077
spec 14065 5 14078
imp 12813 13745
imp 852 14080
all 14081
all 14082
imp 14083 89
all 14084
imp 14085 89
* 636 446
s 14087
= 169 14088
imp 14089 89
all 14090
imp 14091 89
* 1 14088
+ 14093 17
= 5 14094
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
imp 14092 14099
imp 14100 89
imp 13864 13745
imp 758 14102
all 14103
all 14104
imp 14105 89
imp 14101 14106
imp 14107 89
imp 14108 89
all 14109
= 313 446
imp 14111 89
all 14112
imp 14113 89
= 59 590
imp 14115 89
all 14116
imp 14117 89
imp 3610 14118
imp 326 14119
all 14120
* 638 590
s 14122
= 169 14123
imp 14124 89
all 14125
imp 14126 89
* 1 14123
+ 14128 17
= 5 14129
imp 14130 89
all 14131
imp 14132 89
imp 14133 89
imp 14127 14134
imp 14135 89
= 590 800
imp 14137 89
all 14138
imp 14139 89
imp 14140 89
imp 797 14141
imp 14142 89
= 112 800
imp 14144 89
all 14145
imp 14146 89
imp 14147 89
imp 797 14148
imp 14149 89
imp 14143 14150
imp 948 14151
all 14152
all 14153
imp 14154 89
imp 14136 14155
imp 14156 89
imp 14157 89
all 14158
imp 14159 89
imp 3610 14160
imp 14121 14161
imp 14114 14162
= 313 590
imp 14164 89
all 14165
imp 14166 89
= 59 597
imp 14168 89
all 14169
imp 14170 89
imp 361 14171
imp 326 14172
all 14173
= 5 13324
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 13323 14179
imp 14180 89
= 597 12806
imp 14182 89
all 14183
imp 14184 89
imp 14185 89
imp 12804 14186
imp 14187 89
= 112 12806
imp 14189 89
all 14190
imp 14191 89
imp 14192 89
imp 12804 14193
imp 14194 89
imp 14188 14195
imp 589 14196
all 14197
all 14198
imp 14199 89
imp 14181 14200
imp 14201 89
imp 14202 89
all 14203
imp 14204 89
imp 13683 14205
imp 14174 14206
imp 14167 14207
all 14208
= 765 599
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 596 14214
imp 14215 89
imp 14216 613
imp 589 14217
all 14218
all 14219
imp 14220 89
imp 585 14221
imp 14222 89
imp 14223 89
all 14224
imp 14225 89
imp 361 14226
imp 578 14227
imp 571 14228
all 14229
all 14230
spec 629 5 2537
spec 14231 112 14232
spec 14209 17 14233
spec 14163 1 14234
mp 441 14235 2537
= 8 597
imp 14237 89
all 14238
imp 14239 89
imp 14240 14118
imp 326 14241
spec 14242 1 2537
mp 326 14243 2537
= 25 446
imp 14245 89
all 14246
imp 14247 89
imp 13545 108
imp 14248 14249
spec 125 1 2537
spec 124 112 14251
spec 14250 446 14252
mp 445 14253 2537
mp 9726 14254 2537
mp 13683 14244 14255
intro 14256
intro 14257
gen 14258
mp 453 14236 14259
= 4091 127
imp 14261 89
all 14262
imp 14263 89
imp 11962 108
imp 12953 14265
spec 124 590 14251
spec 14266 112 14267
* 636 597
s 14269
= 7 14270
imp 14271 89
all 14272
imp 14273 89
* 1 14270
+ 14275 5
= 765 14276
imp 14277 89
all 14278
imp 14279 89
imp 14280 89
imp 14274 14281
imp 14282 89
= 8 765
imp 14284 89
all 14285
imp 14286 89
imp 14283 14287
= 8 798
imp 14289 89
all 14290
imp 14291 89
imp 807 14292
all 14293
= 8 1036
imp 14295 89
all 14296
imp 14297 89
imp 13312 14298
all 14299
all 14300
spec 634 590 2537
spec 14301 446 14302
spec 14294 17 14303
spec 14288 1 14304
mp 12752 14305 2537
mp 14240 14268 14306
mp 14264 14307 2537
mp 445 14260 14308
imp 12836 14150
imp 11431 14310
all 14311
all 14312
imp 14313 89
all 14314
imp 14315 89
spec 14314 1 2537
= 5 446
imp 14318 89
= 740 597
imp 14320 89
all 14321
imp 14322 89
= 590 13425
imp 14324 89
all 14325
imp 14326 89
imp 14327 89
imp 13424 14328
imp 14329 89
= 127 13425
imp 14331 89
all 14332
imp 14333 89
imp 14334 89
imp 13424 14335
imp 14336 89
imp 14330 14337
imp 14323 14338
= 446 12806
imp 14340 89
all 14341
imp 14342 89
imp 14343 89
imp 12804 14344
imp 14345 89
imp 14188 14346
imp 1116 14347
all 14348
spec 14349 5 2537
spec 14339 1 14350
mp 758 14351 2537
* 380 1036
s 14353
= 7 14354
imp 14355 89
all 14356
imp 14357 89
* 1 14354
+ 14359 5
= 1179 14360
imp 14361 89
all 14362
imp 14363 89
imp 14364 89
imp 14358 14365
imp 14366 89
imp 14367 14330
imp 14323 14368
imp 12860 14188
imp 1116 14370
all 14371
spec 14372 5 2537
spec 14369 1 14373
mp 758 14374 2537
mp 12813 14375 2537
mp 13864 14352 14376
intro 14377
spec 12956 446 12957
spec 12963 446 12964
mp 852 14380 2537
mp 4775 14379 14381
mp 14319 14382 2537
mp 758 14378 14383
mp 13745 2537 14384
intro 14385
* 6 765
s 14387
= 169 14388
imp 14389 89
all 14390
imp 14391 89
* 1 14388
+ 14393 17
= 127 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14392 14399
imp 14400 89
subst 4494 5 446 2537 4762
* 848 798
s 14403
= 7 14404
imp 14405 89
all 14406
imp 14407 89
* 1 14404
+ 14409 5
= 1036 14410
imp 14411 89
all 14412
imp 14413 89
imp 14414 89
imp 14408 14415
imp 14416 89
* 1022 765
s 14418
= 7 14419
imp 14420 89
all 14421
imp 14422 89
* 1 14419
+ 14424 5
= 127 14425
imp 14426 89
all 14427
imp 14428 89
imp 14429 89
imp 14423 14430
imp 14431 89
= 637 14404
imp 14433 89
all 14434
imp 14435 89
+ 14409 127
= 1036 14437
imp 14438 89
all 14439
imp 14440 89
imp 14441 89
imp 14436 14442
imp 14443 89
* 1022 1036
s 14445
= 1046 14446
imp 14447 89
all 14448
imp 14449 89
* 1 14446
+ 14451 446
= 1179 14452
imp 14453 89
all 14454
imp 14455 89
imp 14456 89
imp 14450 14457
imp 14458 89
= 7 14446
imp 14460 89
all 14461
imp 14462 89
+ 14451 5
= 1179 14464
imp 14465 89
all 14466
imp 14467 89
imp 14468 89
imp 14463 14469
imp 14470 89
imp 14471 10415
imp 14459 14472
* 1222 1179
s 14474
= 169 14475
imp 14476 89
all 14477
imp 14478 89
* 1 14475
+ 14480 17
= 1084 14481
imp 14482 89
all 14483
imp 14484 89
imp 14485 89
imp 14479 14486
imp 14487 89
= 7 14475
imp 14489 89
all 14490
imp 14491 89
+ 14480 5
= 1084 14493
imp 14494 89
all 14495
imp 14496 89
imp 14497 89
imp 14492 14498
imp 14499 89
imp 14500 104
imp 14488 14501
all 14502
* 380 1084
s 14504
= 169 14505
imp 14506 89
all 14507
imp 14508 89
* 1 14505
+ 14510 17
= 1047 14511
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 14509 14516
imp 14517 89
= 7 14505
imp 14519 89
all 14520
imp 14521 89
+ 14510 5
= 1047 14523
imp 14524 89
all 14525
imp 14526 89
imp 14527 89
imp 14522 14528
imp 14529 89
imp 14530 104
imp 14518 14531
all 14532
all 14533
= 1076 540
imp 14535 89
all 14536
imp 14537 89
imp 14538 89
imp 538 14539
imp 14540 89
= 1076 692
imp 14542 89
all 14543
imp 14544 89
imp 14545 89
imp 691 14546
imp 14547 89
imp 14548 104
imp 14541 14549
all 14550
all 14551
all 14552
spec 705 798 2537
spec 14553 765 14554
spec 14534 446 14555
spec 14503 112 14556
spec 14473 1 14557
mp 14444 14558 2537
mp 14417 14559 2537
subst 14432 112 1 14560 2537
intro 14561
* 6 1036
s 14563
= 169 14564
imp 14565 89
all 14566
imp 14567 89
* 1 14564
+ 14569 17
= 1179 14570
imp 14571 89
all 14572
imp 14573 89
imp 14574 89
imp 14568 14575
imp 14576 89
subst 11116 446 5 14402 11177
subst 14577 5 446 14578 2537
mp 14417 14562 14579
subst 14401 446 5 14402 14580
mp 13745 2537 14581
intro 14582
mp 14319 14386 14583
intro 14584
dne 14585
intro 14586
intro 14587
gen 14588
gen 14589
mp 14083 14317 14590
intro 14591
intro 14592
mp 14105 2537 2537
intro 14594
intro 14595
mp 14107 2537 14596
intro 14597
dne 14598
mp 14105 14593 14599
intro 14600
mp 14101 2537 2537
intro 14602
intro 14603
mp 14107 2537 14604
intro 14605
dne 14606
mp 14101 14601 14607
intro 14608
mp 14108 14609 2537
mp 14316 2537 14610
intro 14611
gen 14612
mp 14110 14309 14613
intro 14614
dne 14615
mp 14086 2537 14616
intro 14617
gen 14618
mp 14062 14079 14619
intro 14620
dne 14621
mp 14060 2537 14622
intro 14623
gen 14624
mp 13990 14049 14625
intro 14626
dne 14627
intro 14628
= 25 168
imp 14630 89
all 14631
imp 14632 89
imp 186 108
imp 14633 14634
spec 124 193 14251
spec 14635 17 14636
spec 102 1 2537
mp 102 14637 14638
mp 501 14639 2537
mp 361 14629 14640
intro 14641
intro 14642
gen 14643
mp 14010 14048 14644
mp 13993 13997 14645
intro 14646
intro 14647
intro 14648
gen 14649
gen 14650
gen 14651
gen 14652
mp 739 13980 14653
intro 14654
+ 548 5
= 14656 446
imp 14657 89
all 14658
imp 14659 89
imp 14660 89
imp 691 14661
imp 14662 89
+ 548 17
= 14664 446
imp 14665 89
all 14666
imp 14667 89
imp 14668 89
imp 538 14669
imp 14670 89
= 740 14088
imp 14672 89
all 14673
imp 14674 89
* 14088 1
+ 14676 112
= 14677 590
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 14675 14682
imp 14683 89
= 7 14088
imp 14685 89
all 14686
imp 14687 89
+ 14676 5
= 14689 590
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14688 14694
imp 14695 89
imp 14696 4604
imp 14684 14697
* 14123 1
+ 14699 17
= 14700 597
imp 14701 89
all 14702
imp 14703 89
imp 14704 89
imp 14127 14705
imp 14706 89
= 7 14123
imp 14708 89
all 14709
imp 14710 89
+ 14699 5
= 14712 597
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14711 14717
imp 14718 89
imp 14719 104
imp 14707 14720
all 14721
= 662 765
imp 14723 89
all 14724
imp 14725 89
imp 14726 89
imp 661 14727
imp 14728 89
= 386 765
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 384 14734
imp 14735 89
imp 14736 104
imp 14729 14737
all 14738
all 14739
spec 681 127 2537
spec 14740 263 14741
spec 14722 5 14742
spec 14698 1 14743
+ 14093 5
= 590 14745
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
imp 14688 14750
imp 14751 89
imp 14752 14696
* 592 1
+ 14754 5
= 14755 597
imp 14756 89
all 14757
imp 14758 89
imp 14759 89
imp 596 14760
imp 14761 89
imp 606 14762
all 14763
= 765 270
imp 14765 89
all 14766
imp 14767 89
imp 14768 89
imp 268 14769
imp 14770 89
= 400 765
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 268 14776
imp 14777 89
imp 14771 14778
all 14779
all 14780
spec 686 127 2537
spec 14781 112 14782
spec 14764 17 14783
spec 14753 5 14784
mp 547 14785 2537
mp 14671 14744 14786
spec 14753 1 14784
mp 699 14788 2537
mp 14663 14787 14789
intro 14790
intro 14791
gen 14792
gen 14793
gen 14794
gen 14795
gen 14796
mp 706 14655 14797
intro 14798
mp 268 2537 2537
intro 14800
intro 14801
mp 276 2537 14802
intro 14803
dne 14804
mp 268 2537 14805
mp 274 2537 2537
intro 14807
intro 14808
mp 276 2537 14809
intro 14810
dne 14811
spec 14666 1 2537
* 506 5
+ 14814 17
= 14815 1
subst 11181 127 270 2537 11320
= 14815 42
= 548 539
spec 66 264 2537
spec 14819 1 14820
refl 400
law 14822
subst 14818 399 269 14821 14823
subst 14816 270 127 14817 14824
mp 401 14813 14825
intro 14826
mp 14668 2537 14827
intro 14828
gen 14829
mp 273 14812 14830
intro 14831
dne 14832
mp 404 14806 14833
intro 14834
intro 14835
gen 14836
gen 14837
gen 14838
gen 14839
mp 687 14799 14840
intro 14841
imp 648 89
all 14843
+ 643 17
= 644 14845
= 11296 13798
imp 14847 10350
spec 11304 17 11305
spec 14848 643 14849
+ 6568 127
= 14851 1
+ 5350 112
+ 6568 112
= 14853 14854
imp 361 4604
imp 121 14856
spec 214 5 2537
spec 14857 1 14858
= 740 638
imp 14860 89
all 14861
imp 14862 89
= 637 848
imp 14864 89
all 14865
imp 14866 89
+ 952 112
= 14868 590
+ 5350 127
= 14870 590
imp 14871 204
imp 14869 14872
imp 14867 14873
= 1046 1022
imp 14875 89
all 14876
imp 14877 89
+ 1120 127
= 14879 597
+ 7510 446
= 14881 597
imp 14882 204
imp 14880 14883
imp 14878 14884
all 14885
= 3371 1222
imp 14887 89
all 14888
imp 14889 89
+ 1519 446
= 14891 765
+ 6828 17
= 14893 765
imp 14894 204
imp 14892 14895
imp 14890 14896
all 14897
all 14898
+ 1223 112
= 14900 798
* 1222 1
+ 14902 17
= 14903 798
imp 14904 204
imp 14901 14905
imp 4389 14906
all 14907
all 14908
all 14909
= 644 1036
= 647 1036
imp 14912 204
imp 14911 14913
imp 642 14914
all 14915
all 14916
all 14917
all 14918
spec 656 446 2537
spec 14919 127 14920
spec 14910 17 14921
spec 14899 112 14922
spec 14886 1 14923
spec 14874 5 14924
mp 14863 14925 2537
mp 648 14926 2537
mp 645 14927 2537
mp 108 14859 14928
= 14851 590
= 14853 590
imp 14931 361
imp 14930 14932
imp 3852 14933
+ 1120 446
= 14935 597
+ 7510 127
= 14937 597
imp 14938 204
imp 14936 14939
imp 4018 14940
all 14941
+ 1519 590
= 14943 765
imp 14944 14895
imp 4214 14945
all 14946
all 14947
spec 14910 112 14921
spec 14948 17 14949
spec 14942 5 14950
spec 14934 1 14951
mp 642 14952 2537
mp 645 14953 2537
mp 648 14954 2537
mp 204 14929 14955
subst 4494 5 1 14956 4762
subst 4764 1 5 14957 4817
refl 14845
law 14959
subst 14855 5 1 14958 14960
= 1 14868
refl 647
law 14963
subst 14962 647 446 2537 14964
subst 11165 647 14845 14961 14965
subst 14852 446 14845 14966 2537
mp 14846 14850 14967
mp 3588 2537 14968
intro 14969
gen 14970
mp 14844 2537 14971
intro 14972
dne 14973
mp 37 2537 14974
intro 14975
gen 14976
mp 665 2537 14977
intro 14978
dne 14979
intro 14980
mp 673 2537 2537
intro 14982
intro 14983
mp 675 2537 14984
intro 14985
dne 14986
mp 673 14981 14987
intro 14988
mp 384 2537 2537
intro 14990
intro 14991
mp 675 2537 14992
intro 14993
dne 14994
mp 384 14989 14995
intro 14996
mp 676 14997 2537
intro 14998
mp 666 2537 2537
intro 15000
intro 15001
mp 668 2537 15002
intro 15003
dne 15004
mp 666 14999 15005
intro 15006
mp 661 2537 2537
intro 15008
intro 15009
mp 668 2537 15010
intro 15011
dne 15012
mp 661 15007 15013
intro 15014
mp 669 15015 2537
intro 15016
intro 15017
gen 15018
gen 15019
gen 15020
gen 15021
mp 682 14842 15022
intro 15023
s 14851
+ 15025 1
= 15026 14851
imp 15027 89
all 15028
imp 15029 89
spec 181 644 2537
+ 14868 1
= 15032 14851
imp 15033 89
all 15034
imp 15035 89
= 15026 14868
imp 15037 89
all 15038
imp 15039 89
+ 6571 446
s 15041
+ 15042 1
+ 6567 127
= 15043 15044
imp 15045 89
all 15046
imp 15047 89
+ 15044 1
= 15049 5
imp 15050 89
all 15051
imp 15052 89
= 15043 5
imp 15054 89
all 15055
imp 15056 89
imp 15053 15057
imp 15048 15058
* 1022 127
+ 15060 590
s 15061
+ 15062 1
= 15063 17
imp 15064 89
all 15065
imp 15066 89
= 15063 5
imp 15068 89
all 15069
imp 15070 89
imp 108 15071
imp 15067 15072
all 15073
s 644
spec 125 15075 2537
spec 15074 647 15076
spec 15059 644 15077
+ 6568 638
+ 15079 1
= 15080 14868
imp 15081 89
all 15082
imp 15083 89
= 15026 15079
imp 15085 89
all 15086
imp 15087 89
+ 6571 848
= 15043 15089
imp 15090 89
all 15091
imp 15092 89
+ 15089 1
= 15094 5
imp 15095 89
all 15096
imp 15097 89
imp 15098 15057
imp 15093 15099
+ 643 636
spec 15074 15101 15076
spec 15100 647 15102
+ 6568 636
+ 15104 1
= 15105 15079
imp 15106 89
all 15107
imp 15108 89
= 15026 15104
imp 15110 89
all 15111
imp 15112 89
+ 6571 638
= 15043 15114
imp 15115 89
all 15116
imp 15117 89
+ 15114 1
= 15119 5
imp 15120 89
all 15121
imp 15122 89
imp 15123 15057
imp 15118 15124
+ 643 380
spec 15074 15126 15076
spec 15125 15101 15127
= 15075 15126
= 15025 1
imp 15130 15057
spec 110 15075 2537
spec 15131 15126 15132
= 1 15104
addS 643 112
law 15135
refl 15126
law 15137
subst 15134 15126 15075 15136 15138
mp 15129 15133 15139
mp 15113 15128 15140
+ 6568 1
= 15142 6568
imp 15143 89
all 15144
imp 15145 89
+ 6571 1
= 15147 6571
imp 15148 89
all 15149
imp 15150 89
+ 6571 5
= 15119 15152
imp 15153 89
all 15154
imp 15155 89
imp 3605 15156
imp 15151 15157
+ 15060 1
= 15159 15060
imp 15160 89
all 15161
imp 15162 89
+ 15060 17
+ 15164 1
+ 15060 5
= 15165 15166
imp 15167 89
all 15168
imp 15169 89
imp 108 15170
imp 15163 15171
all 15172
+ 13127 1
= 15174 112
imp 15175 89
all 15176
imp 15177 89
+ 13127 17
+ 15179 1
= 15180 135
imp 15181 89
all 15182
imp 15183 89
imp 108 15184
imp 15178 15185
all 15186
all 15187
spec 144 643 2537
spec 15188 643 15189
spec 15173 380 15190
spec 15158 636 15191
spec 92 643 2537
mp 15146 15192 15193
mp 642 15194 2537
mp 15109 15141 15195
mp 15088 15103 15196
+ 952 1
= 15198 14868
imp 15199 89
all 15200
imp 15201 89
= 15080 952
imp 15203 89
all 15204
imp 15205 89
= 15094 6567
imp 15207 89
all 15208
imp 15209 89
+ 6567 1
= 15211 5
imp 15212 89
all 15213
imp 15214 89
imp 15215 15098
imp 15210 15216
+ 15060 1022
+ 15218 1
= 15219 17
imp 15220 89
all 15221
imp 15222 89
= 15219 5
imp 15224 89
all 15225
imp 15226 89
imp 108 15227
imp 15223 15228
all 15229
spec 125 15101 2537
spec 15230 646 15231
spec 15217 647 15232
* 638 168
+ 15234 1
= 15235 952
imp 15236 89
all 15237
imp 15238 89
= 15080 15234
imp 15240 89
all 15241
imp 15242 89
* 848 380
= 15094 15244
imp 15245 89
all 15246
imp 15247 89
+ 15244 1
= 15249 5
imp 15250 89
all 15251
imp 15252 89
imp 15253 15098
imp 15248 15254
* 636 6
spec 15230 15256 15231
spec 15255 646 15257
= 15101 15256
= 15079 1
imp 15260 15098
spec 110 15101 2537
spec 15261 15256 15262
= 1 15234
mulS 636 5
law 15265
refl 15256
law 15267
subst 15264 15256 15101 15266 15268
mp 15259 15263 15269
mp 15243 15258 15270
= 15249 1120
imp 15272 89
all 15273
imp 15274 89
imp 9662 15275
imp 12121 15276
= 1023 1022
imp 15278 89
all 15279
imp 15280 89
+ 5353 1
= 15282 1519
imp 15283 89
all 15284
imp 15285 89
imp 108 15286
imp 15281 15287
all 15288
= 3478 112
imp 15290 89
all 15291
imp 15292 89
* 1222 17
+ 15294 1
= 15295 148
imp 15296 89
all 15297
imp 15298 89
imp 108 15299
imp 15293 15300
all 15301
all 15302
spec 157 636 2537
spec 15303 636 15304
spec 15289 6 15305
spec 15277 1 15306
mp 12117 15307 12155
mp 186 15308 2537
mp 15239 15271 15309
mp 15206 15233 15310
= 647 647
spec 15200 17 2537
mp 15312 15313 14964
intro 15314
mp 15202 15311 15315
mp 15084 15197 15316
mp 15040 15078 15317
= 647 644
= 14868 1
imp 15320 15053
spec 110 647 2537
spec 15321 644 15322
= 1 14851
refl 644
law 15325
subst 15324 644 446 2537 15326
subst 15320 446 644 15327 2537
mp 15319 15323 15328
mp 15036 15318 15329
mp 15030 15031 15330
intro 15331
imp 204 89
spec 236 1 2537
spec 235 5 15334
mp 15333 15335 2537
mp 186 15332 15336
intro 15337
dne 15338
intro 15339
intro 15340
intro 15341
gen 15342
gen 15343
gen 15344
gen 15345
gen 15346
gen 15347
mp 657 15024 15348
intro 15349
+ 5 269
= 15351 127
spec 14246 269 2537
* 5 506
+ 17 15354
= 15355 1
= 25 42
spec 15 5 2537
spec 15357 269 15358
subst 15356 270 127 14817 15359
mp 15352 15353 15360
intro 15361
mp 14248 2537 15362
intro 15363
gen 15364
mp 273 14812 15365
intro 15366
dne 15367
intro 15368
gen 15369
gen 15370
gen 15371
gen 15372
mp 635 15350 15373
intro 15374
* 6 446
s 15376
* 15377 1
* 14088 17
s 15379
= 15378 15380
imp 15381 89
all 15382
imp 15383 89
imp 4733 15384
all 15385
imp 15386 89
all 15387
imp 204 450
imp 326 15389
all 15390
* 6 590
s 15392
* 15393 1
* 12739 17
s 15395
= 15394 15396
imp 15397 89
all 15398
imp 15399 89
imp 501 15400
all 15401
imp 15402 89
all 15403
imp 15404 89
imp 15391 15405
imp 441 15406
spec 520 17 2537
spec 15407 5 15408
mp 571 15409 2537
mp 578 15410 2537
+ 14093 112
= 5 15412
imp 15413 89
all 15414
imp 15415 89
imp 15416 89
imp 14675 15417
imp 15418 89
imp 774 13745
imp 758 15420
all 15421
all 15422
imp 15423 89
imp 15419 15424
imp 15425 89
imp 15426 89
all 15427
imp 15428 89
s 14814
* 505 446
+ 15431 17
* 15430 15432
+ 446 15433
= 15434 540
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 538 15439
imp 15440 89
* 14123 112
s 15442
* 14122 597
+ 15444 127
* 15443 15445
+ 597 15446
= 15447 599
imp 15448 89
all 15449
imp 15450 89
imp 15451 89
imp 596 15452
imp 15453 89
imp 606 15454
imp 589 15455
all 15456
all 15457
imp 15458 89
imp 15441 15459
imp 15460 89
s 399
* 263 127
+ 15463 5
* 15462 15464
+ 127 15465
spec 15427 15466 2537
= 25 505
imp 15468 89
all 15469
imp 15470 89
imp 121 12962
spec 175 5 2537
spec 15472 263 15473
= 128 505
imp 15475 89
all 15476
imp 15477 89
imp 13545 121
imp 9695 15479
= 128 17
imp 15481 89
all 15482
imp 15483 89
imp 108 710
imp 15484 15485
all 15486
spec 125 5 2537
spec 15487 112 15488
spec 15480 263 15489
mp 1455 15490 2537
+ 12640 1
= 15492 505
imp 15493 89
all 15494
imp 15495 89
= 128 12640
imp 15497 89
all 15498
imp 15499 89
* 51 446
= 3721 15501
imp 15502 89
all 15503
imp 15504 89
+ 15501 1
= 15506 5
imp 15507 89
all 15508
imp 15509 89
imp 15510 13545
imp 15505 15511
= 1030 17
imp 15513 89
all 15514
imp 15515 89
imp 108 13552
imp 15516 15517
all 15518
spec 125 112 2537
spec 15519 6598 15520
spec 15512 263 15521
= 112 6598
imp 10415 13545
spec 110 112 2537
spec 15524 6598 15525
= 1 12640
spec 56 112 2537
refl 6598
law 15529
subst 15527 6598 112 15528 15530
mp 15523 15526 15531
mp 15500 15522 15532
= 15506 643
imp 15534 89
all 15535
imp 15536 89
imp 13545 15537
imp 11716 15538
= 313 638
imp 15540 89
all 15541
imp 15542 89
+ 6595 1
= 15544 952
imp 15545 89
all 15546
imp 15547 89
imp 108 15548
imp 15543 15549
all 15550
= 15544 148
imp 15552 89
all 15553
imp 15554 89
imp 108 15555
imp 571 15556
all 15557
all 15558
spec 157 51 2537
spec 15559 168 15560
spec 15551 112 15561
spec 15539 112 15562
mp 3144 15563 11725
spec 92 112 2537
mp 4559 15564 15565
mp 15496 15533 15566
mp 15478 15491 15567
mp 15471 15474 15568
mp 538 2537 15569
* 1 15464
+ 15571 127
* 15572 264
+ 15573 5
= 15466 15574
spec 15436 15572 2537
s 548
* 15577 15432
+ 446 15578
* 1 15432
+ 15580 446
* 15581 506
+ 15582 17
= 15579 15583
s 14676
* 14087 590
+ 15586 5
* 15585 15587
+ 590 15588
* 1 15587
+ 15590 590
* 15591 14088
+ 15592 5
= 15589 15593
all 15594
s 14699
* 14122 17
+ 15597 5
* 15596 15598
+ 17 15599
* 1 15598
+ 15601 17
* 15602 14123
+ 15603 5
= 15600 15604
all 15605
all 15606
spec 533 263 2537
spec 15607 127 15608
spec 15595 5 15609
spec 15584 1 15610
mp 15575 15576 15611
intro 15612
mp 15438 15570 15613
intro 15614
mp 15441 2537 15615
= 14754 15446
imp 15617 89
all 15618
imp 15619 89
* 13287 1
= 15621 5
imp 15622 89
all 15623
imp 15624 89
+ 765 5
= 15626 13324
imp 15627 89
all 15628
imp 15629 89
imp 15630 89
imp 13323 15631
imp 15632 89
imp 15625 15633
imp 13331 15634
+ 15586 112
* 15380 15636
= 169 13333
imp 15638 89
all 15639
imp 15640 89
+ 13338 17
= 798 15642
imp 15643 89
all 15644
imp 15645 89
imp 15646 89
imp 15641 15647
imp 15648 89
* 13333 1
= 15650 5
imp 15651 89
all 15652
imp 15653 89
+ 798 5
= 15655 15642
imp 15656 89
all 15657
imp 15658 89
imp 15659 89
imp 15641 15660
imp 15661 89
imp 15654 15662
imp 15649 15663
all 15664
= 169 13872
imp 15666 89
all 15667
imp 15668 89
+ 13877 17
= 1036 15670
imp 15671 89
all 15672
imp 15673 89
imp 15674 89
imp 15669 15675
imp 15676 89
* 13872 1
= 15678 5
imp 15679 89
all 15680
imp 15681 89
+ 1036 5
= 15683 15670
imp 15684 89
all 15685
imp 15686 89
imp 15687 89
imp 15669 15688
imp 15689 89
imp 15682 15690
imp 15677 15691
all 15692
all 15693
= 1179 540
imp 15695 89
all 15696
imp 15697 89
imp 15698 89
imp 538 15699
imp 15700 89
+ 1179 5
= 15702 540
imp 15703 89
all 15704
imp 15705 89
imp 15706 89
imp 538 15707
imp 15708 89
imp 552 15709
imp 15701 15710
all 15711
all 15712
all 15713
spec 566 590 2537
spec 15714 446 15715
spec 15694 5 15716
spec 15665 1 15717
spec 15635 15637 15718
mp 606 15719 2537
= 14754 15443
imp 15721 89
all 15722
imp 15723 89
* 848 597
s 15725
* 15726 127
s 15727
= 15621 15728
imp 15729 89
all 15730
imp 15731 89
* 15728 5
= 15621 15733
imp 15734 89
all 15735
imp 15736 89
imp 15732 15737
= 15650 17
imp 15739 89
all 15740
imp 15741 89
= 15650 69
imp 15743 89
all 15744
imp 15745 89
imp 15742 15746
all 15747
spec 346 15377 2537
spec 15748 15380 15749
spec 15738 15636 15750
= 7 590
imp 15752 89
all 15753
imp 15754 89
* 6 597
s 15756
* 15757 1
= 15758 15728
imp 15759 89
all 15760
imp 15761 89
imp 15755 15762
spec 15763 5 2537
mp 589 15764 2537
mp 15724 15751 15765
mp 15620 15720 15766
intro 15767
intro 15768
gen 15769
gen 15770
mp 15458 15616 15771
intro 15772
mp 15461 15467 15773
intro 15774
mp 15429 2537 15775
intro 15776
gen 15777
mp 15388 15411 15778
intro 15779
dne 15780
intro 15781
intro 15782
intro 15783
gen 15784
gen 15785
gen 15786
gen 15787
mp 630 15375 15788
intro 15789
mp 538 2537 2537
intro 15791
intro 15792
mp 546 2537 15793
intro 15794
dne 15795
mp 538 2537 15796
mp 544 2537 2537
intro 15798
intro 15799
mp 546 2537 15800
intro 15801
dne 15802
+ 590 17
= 15804 15412
imp 15805 89
all 15806
imp 15807 89
= 14676 17
imp 15809 89
all 15810
+ 14128 127
= 1590 15812
imp 15813 89
all 15814
imp 15815 89
* 8 14088
+ 15817 112
= 15804 15818
spec 15814 8 2537
* 18 14123
+ 15821 127
= 13798 15822
* 5 14088
+ 15824 112
subst 11003 590 15825 2537 11112
* 17 14123
+ 15827 127
+ 15828 1
= 15829 15822
* 14123 5
= 1 15831
refl 14676
law 15833
subst 15832 14676 17 2537 15834
subst 3616 17 14676 15835 3618
+ 15828 15831
= 15837 1
* 1 7779
+ 8298 112
+ 7780 15840
+ 5 15841
+ 8331 15842
+ 15839 15843
+ 1 15844
= 1 15822
= 15822 1
+ 7780 8298
+ 5 15848
+ 8331 15849
+ 15839 15850
+ 1 15851
+ 15852 112
+ 7801 6583
+ 17 15854
+ 8333 15855
+ 9063 15856
+ 5 15857
+ 15858 127
= 15859 1
+ 15851 112
+ 1 15861
+ 15857 127
+ 5 15863
= 15864 8
= 15863 1
+ 15850 112
+ 15839 15867
+ 15856 127
+ 9063 15869
+ 9063 1
= 15870 15871
= 15869 1
+ 15849 112
+ 8331 15874
+ 15855 127
+ 8333 15876
+ 8333 1
= 15877 15878
= 15876 1
+ 15848 112
+ 5 15881
+ 15854 127
+ 17 15883
= 15884 25
+ 15854 1
+ 6583 1
+ 7801 15887
= 15886 15888
+ 7938 5
+ 15890 1
+ 7938 8
= 15891 15892
all 15893
spec 23 7780 2537
spec 15894 8298 15895
spec 15889 112 15896
refl 15882
law 15898
subst 15885 15881 15841 15897 15899
+ 15855 1
+ 17 15886
= 15901 15902
+ 112 8
= 159 15904
all 15905
spec 23 5 2537
spec 15906 15848 15907
spec 15903 112 15908
subst 15880 15882 15842 15900 15909
refl 15875
law 15911
subst 15879 15874 15842 15910 15912
+ 15856 1
+ 8333 15901
= 15914 15915
+ 8479 5
+ 15917 1
+ 8479 8
= 15918 15919
all 15920
spec 23 8331 2537
spec 15921 15849 15922
spec 15916 112 15923
subst 15873 15875 15843 15913 15924
refl 15868
law 15926
subst 15872 15867 15843 15925 15927
+ 15857 1
+ 9063 15914
= 15929 15930
+ 9070 5
+ 15932 1
+ 9070 8
= 15933 15934
all 15935
spec 23 15839 2537
spec 15936 15850 15937
spec 15931 112 15938
subst 15866 15868 15844 15928 15939
refl 15862
law 15941
subst 15865 15861 15844 15940 15942
+ 15858 1
+ 5 15929
= 15944 15945
spec 23 1 2537
spec 22 15851 15947
spec 15946 112 15948
subst 15860 15862 15845 15943 15949
= 15822 11296
= 15821 1
+ 7779 446
+ 51 15953
* 13 15954
+ 5 17
+ 7771 590
+ 51 15957
* 15956 15958
= 15959 1
+ 15839 8331
+ 1 15961
+ 15962 15849
+ 9063 8333
+ 5 15964
+ 15965 15855
= 15966 1
+ 15961 15849
+ 1 15968
+ 15964 15855
+ 5 15970
= 15971 8
+ 15964 1
+ 9063 15878
= 15973 15974
spec 15936 8331 15937
spec 15975 15849 15976
refl 15969
law 15978
subst 15972 15968 15851 15977 15979
+ 15965 1
+ 5 15973
= 15981 15982
spec 22 15961 15947
spec 15983 15849 15984
subst 15967 15969 15852 15980 15985
* 1 15954
* 5 15954
+ 15987 15988
* 5 15958
* 17 15958
+ 15990 15991
= 15992 1
+ 15962 15988
+ 15965 15991
= 15995 15981
= 15991 1
* 5 15953
+ 5214 15998
* 17 51
* 17 15957
+ 16000 16001
= 16002 1
+ 5 15998
+ 17 16001
= 16005 25
+ 7771 1
* 17 16007
+ 7801 70
= 16008 16009
spec 9012 7779 9013
spec 16010 446 16011
refl 16004
law 16013
subst 16006 15998 15848 16012 16014
+ 1 16001
= 16002 16016
spec 53 5 2537
refl 15999
law 16019
subst 16017 5214 5 16018 16020
subst 16003 16004 15849 16015 16021
* 17 313
+ 16000 70
= 16023 16024
spec 9012 51 9013
spec 16025 15953 16026
subst 15997 15999 15849 16022 16027
refl 15994
law 16029
subst 15996 15988 15849 16028 16030
+ 1 15991
= 15992 16032
= 15990 1
* 1 15953
+ 52 16035
* 5 15957
+ 5214 16037
= 16038 1
+ 1 16035
+ 5 16037
= 16041 8
* 5 16007
+ 9063 59
= 16043 16044
spec 74 1 2537
spec 73 7779 16046
spec 16045 446 16047
refl 16040
law 16049
subst 16042 16035 15961 16048 16050
+ 1 16037
= 16038 16052
refl 16036
law 16054
subst 16053 52 1 3570 16055
subst 16039 16040 15962 16051 16056
* 5 313
+ 5214 59
= 16058 16059
spec 73 51 16046
spec 16060 15953 16061
subst 16034 16036 15962 16057 16062
refl 15989
law 16064
subst 16033 15987 15962 16063 16065
subst 15993 15994 15963 16031 16066
* 15956 1
+ 59 70
= 16068 16069
spec 80 1 2537
spec 79 5 16071
spec 16070 15954 16072
subst 15960 15989 15963 16067 16073
subst 15960 15963 15852 15986 16074
* 13 14088
* 15956 14123
= 16077 16068
= 14123 1
+ 15953 51
+ 15957 51
= 16081 1
+ 7779 6318
+ 7771 313
+ 51 16007
= 16084 16085
+ 7803 8
+ 7803 1
+ 5 16088
= 16087 16089
all 16090
spec 34 7779 2537
spec 16091 51 16092
spec 16086 446 16093
+ 7779 2156
+ 7771 2259
= 16096 16007
refl 16095
law 16098
subst 16097 2156 6318 6350 16099
+ 15957 1
+ 7771 1030
= 16101 16102
+ 7803 5
+ 16104 1
= 16105 16087
all 16106
spec 23 7779 2537
spec 16107 446 16108
spec 16103 51 16109
subst 16082 16095 16083 16100 16110
subst 16082 16083 15954 16094 16111
s 15953
= 1 16081
+ 15953 0
s 16115
+ 15957 0
s 16117
= 16118 193
add0 15953
law 16120
refl 16116
law 16122
subst 16119 16115 15953 16121 16123
addS 15953 0
law 16125
subst 16082 16116 16113 16124 16126
refl 16080
law 16128
subst 16114 16080 16113 16127 16129
= 14123 193
= 14122 1
* 3040 446
* 6318 590
= 16134 1
+ 446 7779
spec 6348 7779 6349
+ 15501 7779
* 51 590
+ 16139 7771
+ 1 7771
= 16140 16141
spec 56 446 2537
refl 16138
law 16144
subst 16142 15501 446 16143 16145
= 9019 9021
spec 6673 127 6674
spec 16147 446 16148
subst 16135 16138 16136 16146 16149
subst 16135 16136 15953 16137 16150
= 14122 6638
= 638 1
spec 9472 51 9473
= 1 2156
= 2156 1
s 5083
= 6354 193
add0 127
law 16159
refl 16157
law 16161
subst 16158 5083 127 16160 16162
addS 127 0
law 16164
subst 16156 16157 636 16163 16165
refl 2346
law 16167
subst 16155 2346 636 16166 16168
subst 16153 2346 3040 16154 16169
refl 14087
law 16171
subst 16152 636 3040 16170 16172
subst 16132 16133 15953 16151 16173
refl 14088
law 16175
subst 16131 14087 15953 16174 16176
subst 16079 16113 16080 16130 16177
subst 16079 16080 15954 16112 16178
refl 16076
law 16180
subst 16078 14088 15954 16179 16181
= 15821 14128
spec 15357 1 15358
refl 15817
law 16185
subst 16183 8 13 16184 16186
subst 15952 16076 15955 16182 16187
subst 15952 15955 15852 16075 16188
refl 15818
law 16190
subst 15951 15817 15852 16189 16191
subst 15847 15853 15845 15950 16192
subst 15846 15818 15845 16193 16191
+ 15842 15962
+ 6583 127
+ 7801 16196
+ 17 16197
+ 16198 15965
= 16199 1
+ 8331 15841
+ 15839 16201
+ 1 16202
+ 5 16203
+ 8333 16197
+ 9063 16205
+ 5 16206
+ 17 16207
= 16208 1
+ 5 16202
+ 1 16210
+ 17 16206
+ 5 16212
= 16213 8
= 16212 1
+ 5 16201
+ 15839 16216
+ 17 16205
+ 9063 16218
= 16219 15871
+ 17 15878
+ 8333 25
= 16221 16222
+ 5 113
= 15904 16224
all 16225
spec 34 5 2537
spec 16226 8331 16227
spec 16223 15841 16228
refl 16217
law 16230
subst 16220 16216 15843 16229 16231
+ 17 15871
+ 9063 25
= 16233 16234
spec 16226 15839 16227
spec 16235 16201 16236
subst 16215 16217 15844 16232 16237
refl 16211
law 16239
subst 16214 16210 15844 16238 16240
spec 16226 1 16227
spec 32 16202 16242
subst 16209 16211 15845 16241 16243
+ 15841 15962
+ 5 16245
+ 16197 15965
+ 17 16247
= 16248 25
= 16247 1
+ 8331 15840
+ 15839 16251
+ 1 16252
+ 7780 16253
+ 8333 16196
+ 9063 16255
+ 5 16256
+ 7801 16257
= 16258 1
+ 7780 16252
+ 1 16260
+ 7801 16256
+ 5 16262
= 16263 8
= 16262 1
+ 7780 16251
+ 15839 16266
+ 7801 16255
+ 9063 16268
= 16269 15871
+ 7801 15878
+ 7801 1
+ 8333 16272
= 16271 16273
+ 7938 1
+ 5 16275
= 15892 16276
all 16277
spec 34 7780 2537
spec 16278 8331 16279
spec 16274 15840 16280
refl 16267
law 16282
subst 16270 16266 16201 16281 16283
+ 7801 15871
+ 9063 16272
= 16285 16286
spec 16278 15839 16279
spec 16287 16251 16288
subst 16265 16267 16202 16284 16289
refl 16261
law 16291
subst 16264 16260 16202 16290 16292
+ 7801 8
+ 5 16272
= 16294 16295
spec 16278 1 16279
spec 16296 16252 16297
subst 16259 16261 16203 16293 16298
+ 15840 15962
+ 7780 16300
+ 16196 15965
+ 7801 16302
= 16303 16272
= 16302 1
+ 8331 112
+ 15839 16306
+ 1 16307
+ 8298 16308
+ 8333 127
+ 9063 16310
+ 5 16311
+ 6583 16312
= 16313 1
+ 8298 16307
+ 1 16315
+ 6583 16311
+ 5 16317
= 16318 8
= 16317 1
+ 8298 16306
+ 15839 16321
+ 6583 16310
+ 9063 16323
= 16324 15871
+ 6583 15878
+ 8333 15887
= 16326 16327
+ 6703 8
+ 5 6719
= 16329 16330
all 16331
spec 34 8298 2537
spec 16332 8331 16333
spec 16328 112 16334
refl 16322
law 16336
subst 16325 16321 16251 16335 16337
+ 6583 15871
+ 9063 15887
= 16339 16340
spec 16332 15839 16333
spec 16341 16306 16342
subst 16320 16322 16252 16338 16343
refl 16316
law 16345
subst 16319 16315 16252 16344 16346
+ 6583 8
+ 5 15887
= 16348 16349
spec 16332 1 16333
spec 16350 16307 16351
subst 16314 16316 16253 16347 16352
+ 112 15962
+ 8298 16354
+ 127 15965
+ 6583 16356
= 16357 15887
= 16356 1
+ 112 15961
+ 1 16360
+ 127 15964
+ 5 16362
= 16363 8
= 16362 1
+ 112 8331
+ 15839 16366
+ 127 8333
+ 9063 16368
= 16369 15871
= 128 11296
spec 15 112 2537
spec 16371 8331 16372
refl 16367
law 16374
subst 16370 16366 16306 16373 16375
+ 127 15871
+ 9063 128
= 16377 16378
+ 446 8
+ 5 3721
= 16380 16381
all 16382
spec 34 112 2537
spec 16383 15839 16384
spec 16379 8331 16385
subst 16365 16367 16307 16376 16386
refl 16361
law 16388
subst 16364 16360 16307 16387 16389
+ 5 128
= 6747 16391
spec 16383 1 16384
spec 16392 15961 16393
subst 16359 16361 16308 16390 16394
refl 16355
law 16396
subst 16358 16354 16308 16395 16397
+ 16196 1
+ 6583 128
= 16399 16400
+ 6703 5
+ 16402 1
= 16403 16329
all 16404
spec 23 8298 2537
spec 16405 112 16406
spec 16401 15962 16407
subst 16305 16355 16309 16398 16408
subst 16305 16309 16253 16353 16409
refl 16301
law 16411
subst 16304 16300 16253 16410 16412
+ 16197 1
+ 7801 16399
= 16414 16415
spec 15894 15840 15895
spec 16416 15962 16417
subst 16250 16301 16254 16413 16418
subst 16250 16254 16203 16299 16419
refl 16246
law 16421
subst 16249 16245 16203 16420 16422
+ 16198 1
+ 17 16414
= 16424 16425
spec 15906 15841 15907
spec 16426 15962 16427
subst 16200 16246 16204 16423 16428
subst 16200 16204 15845 16244 16429
+ 15842 14676
+ 16198 15831
= 16432 16424
= 15831 1
* 15954 1
* 15958 5
= 16436 1
* 15953 1
+ 55 16438
* 15957 5
+ 244 16440
= 16441 1
+ 1 16438
+ 5 16440
= 16444 8
= 16440 1
* 7779 1
+ 16447 8340
* 7771 5
+ 16449 8342
= 16450 1
+ 15839 8340
+ 9063 8342
= 16453 15871
refl 16452
law 16455
subst 16454 8340 8331 8346 16456
= 16450 9028
= 16449 1
* 127 8331
* 446 8333
= 16461 1
* 8382 446
* 8298 1
* 5 8340
= 16464 16465
spec 85 127 8337
spec 16466 446 16467
* 8281 446
* 8262 590
= 16470 6638
= 8340 8331
spec 66 127 2537
spec 16472 1 16473
refl 16469
law 16475
subst 16471 8281 8382 16474 16476
= 1 16470
spec 8730 1 8731
spec 8265 446 16479
subst 16478 16469 16460 16480 16476
subst 16462 16469 16463 16477 16481
subst 16462 16463 15839 16468 16482
* 127 8340
* 446 8342
= 16485 8340
refl 16484
law 16487
subst 16486 8340 8331 8346 16488
spec 9237 1 9238
subst 16459 16484 16460 16489 16490
subst 16459 16460 15839 16483 16491
refl 16448
law 16493
subst 16458 16447 15839 16492 16494
subst 16451 16452 15961 16457 16495
* 15957 1
+ 9235 6637
= 16497 16498
* 16104 1
+ 9261 59
= 16500 16501
all 16502
spec 80 7779 2537
spec 16503 446 16504
spec 16499 1 16505
subst 16446 16448 15961 16496 16506
refl 16443
law 16508
subst 16445 16438 15961 16507 16509
+ 1 16440
= 16441 16511
refl 16439
law 16513
subst 16512 55 1 3572 16514
subst 16442 16443 15962 16510 16515
* 15958 1
+ 55 16497
= 16517 16518
spec 6673 15953 6674
spec 16519 1 16520
subst 16437 16439 15962 16516 16521
= 15831 64
subst 16523 14088 15954 16179 15834
subst 16434 16435 15962 16522 16524
refl 16431
law 16526
subst 16433 14676 15962 16525 16527
+ 1 15831
= 15837 16529
= 15828 1
= 15828 11296
= 15827 1
= 15827 70
refl 15824
law 16535
subst 16534 14088 15954 16179 16536
subst 16533 15988 15849 16028 16537
refl 15825
law 16539
subst 16532 15824 15849 16538 16540
subst 16531 15874 15842 15910 16541
+ 15825 14676
refl 16543
law 16544
subst 16530 15825 15842 16542 16545
subst 15838 16431 16195 16528 16546
subst 15838 16195 15845 16430 16547
subst 15838 15845 15818 16194 16548
subst 15830 14676 17 15836 16549
subst 15823 15825 590 15826 16550
mp 15819 15820 16551
intro 16552
mp 15816 2537 16553
intro 16554
gen 16555
mp 15811 2537 16556
intro 16557
dne 16558
mp 15808 2537 16559
intro 16560
gen 16561
mp 543 15803 16562
intro 16563
dne 16564
mp 557 15797 16565
intro 16566
intro 16567
intro 16568
gen 16569
gen 16570
gen 16571
gen 16572
gen 16573
mp 567 15790 16574
intro 16575
+ 10996 17
* 741 16577
+ 112 16578
= 16579 1
* 1 8541
* 112 112
* 17 16582
* 1 16583
+ 17 8541
+ 5 16585
+ 16584 16586
+ 16581 16587
+ 7767 16588
+ 64 16589
* 5 16577
+ 16591 112
* 16592 636
+ 16593 17
= 1 16594
= 16594 1
+ 16584 16585
+ 16581 16597
+ 7767 16598
+ 64 16599
+ 16600 5
* 112 127
* 5 16602
* 127 127
* 112 16604
* 5 16605
+ 112 16602
+ 16606 16607
+ 16603 16608
+ 7814 16609
+ 8478 16610
+ 16611 17
= 16612 1
+ 16599 5
+ 64 16614
+ 16610 17
+ 8478 16616
= 16617 8565
= 16616 1
+ 16598 5
+ 7767 16620
+ 16609 17
+ 7814 16622
= 16623 7843
= 16622 1
+ 16597 5
+ 16581 16626
+ 16608 17
+ 16603 16628
+ 16603 1
= 16629 16630
= 16628 1
+ 16585 5
+ 16584 16633
+ 16607 17
+ 16606 16635
+ 16606 1
= 16636 16637
= 16635 1
+ 5 8541
+ 17 16640
+ 112 25
+ 17 113
= 16642 16643
all 16392
spec 34 17 2537
spec 16645 5 16646
spec 16644 8541 16647
+ 17 8542
+ 16602 17
+ 112 16650
= 16651 113
+ 16602 1
+ 1 16602
= 16653 16654
spec 15 8541 2537
spec 16655 5 16656
refl 16649
law 16658
subst 16652 8542 16640 16657 16659
+ 16607 1
+ 112 16653
= 16661 16662
spec 6749 8541 6750
spec 16663 5 16664
subst 16639 16649 16641 16660 16665
subst 16639 16641 16586 16648 16666
refl 16634
law 16668
subst 16638 16633 16586 16667 16669
+ 16608 1
+ 16606 16661
= 16671 16672
* 446 446
* 127 16674
* 17 16675
+ 16676 5
+ 16677 1
+ 16676 8
= 16678 16679
all 16680
spec 23 16584 2537
spec 16681 16585 16682
spec 16673 5 16683
subst 16632 16634 16587 16670 16684
refl 16627
law 16686
subst 16631 16626 16587 16685 16687
+ 16609 1
+ 16603 16671
= 16689 16690
* 17 7779
+ 16692 5
+ 16693 1
+ 16692 8
= 16694 16695
all 16696
spec 23 16581 2537
spec 16697 16597 16698
spec 16691 5 16699
subst 16625 16627 16588 16688 16700
refl 16621
law 16702
subst 16624 16620 16588 16701 16703
+ 16610 1
+ 7814 16689
= 16705 16706
spec 8219 16598 8220
spec 16707 5 16708
subst 16619 16621 16589 16704 16709
refl 16615
law 16711
subst 16618 16614 16589 16710 16712
+ 16611 1
+ 8478 16705
= 16714 16715
spec 9492 16599 9493
spec 16716 5 16717
subst 16613 16615 16590 16713 16718
= 16594 42
= 16593 1
+ 16581 17
+ 64 16722
* 16723 2081
+ 16603 112
+ 8478 16725
* 16726 3040
= 16727 1
+ 64 7767
+ 16729 16598
+ 8478 7814
+ 16731 1
+ 8478 7843
= 16732 16733
spec 9492 7767 9493
spec 16734 16598 16735
* 64 2081
* 16722 2081
+ 16737 16738
* 8478 3040
* 16725 3040
+ 16740 16741
= 16742 1
+ 16729 16738
+ 16731 16741
= 16745 16732
= 16741 1
+ 16581 16584
+ 16748 16585
+ 16603 16606
+ 16750 1
+ 16603 16637
= 16751 16752
spec 16697 16584 16698
spec 16753 16585 16754
* 16581 2081
* 17 2081
+ 16756 16757
* 16603 3040
* 112 3040
+ 16759 16760
= 16761 1
+ 16748 16757
+ 16750 16760
= 16764 16751
= 16760 1
+ 16000 8541
* 112 51
+ 16768 16602
= 16769 16654
spec 53 17 2537
refl 16767
law 16772
subst 16770 16000 17 16771 16773
* 112 313
+ 16768 335
= 16775 16776
* 127 8
* 127 5
+ 16779 8281
= 16778 16780
all 16781
spec 74 17 2537
spec 16782 51 16783
spec 16777 112 16784
subst 16766 16767 16585 16774 16785
refl 16763
law 16787
subst 16765 16757 16585 16786 16788
+ 1 16760
= 16761 16790
= 16759 1
* 16581 51
* 16581 112
+ 16793 16794
* 16603 51
* 16603 127
+ 16796 16797
= 16798 1
+ 16581 16794
+ 16603 16797
= 16801 16630
= 16797 1
* 8541 112
* 1 16804
* 16602 127
* 5 16806
= 16807 59
* 16602 1
* 112 8281
= 16809 16810
* 16779 1
* 127 59
= 16812 16813
all 16814
spec 86 17 2537
spec 16815 112 16816
spec 16811 112 16817
refl 16805
law 16819
subst 16808 16804 16583 16818 16820
* 16603 1
* 5 16809
= 16822 16823
spec 85 8541 8337
spec 16824 112 16825
subst 16803 16805 16584 16821 16826
refl 16800
law 16828
subst 16802 16794 16584 16827 16829
+ 1 16797
= 16798 16831
spec 53 16581 2537
refl 16795
law 16834
subst 16832 16793 16581 16833 16835
subst 16799 16800 16748 16830 16836
* 16603 313
+ 16796 16822
= 16838 16839
* 16692 8
* 16692 5
* 16692 1
+ 16842 16843
= 16841 16844
all 16845
spec 74 16581 2537
spec 16846 51 16847
spec 16840 112 16848
subst 16792 16795 16748 16837 16849
refl 16758
law 16851
subst 16791 16756 16748 16850 16852
subst 16762 16763 16749 16789 16853
* 16725 1
+ 16822 335
= 16855 16856
* 16693 1
+ 16843 59
= 16858 16859
all 16860
spec 80 16581 2537
spec 16861 17 16862
spec 16857 2081 16863
subst 16747 16758 16749 16854 16864
subst 16747 16749 16598 16755 16865
refl 16744
law 16867
subst 16746 16738 16598 16866 16868
+ 1 16741
= 16742 16870
= 16740 1
* 64 51
+ 16873 8484
* 8478 51
+ 16875 8487
= 16876 1
+ 64 8484
+ 8478 8487
= 16879 8565
refl 16878
law 16881
subst 16880 8484 7767 8533 16882
+ 1 8487
= 16876 16884
spec 53 64 2537
refl 16874
law 16887
subst 16885 16873 64 16886 16888
subst 16877 16878 16729 16883 16889
* 8478 313
+ 16875 8529
= 16891 16892
spec 9452 51 9453
spec 16893 112 16894
subst 16872 16874 16729 16890 16895
refl 16739
law 16897
subst 16871 16737 16729 16896 16898
subst 16743 16744 16730 16869 16899
* 16726 1
+ 8529 16855
= 16901 16902
spec 8547 16722 8548
spec 16903 2081 16904
subst 16728 16739 16730 16900 16905
subst 16728 16730 16600 16736 16906
* 16723 380
* 16726 636
= 16909 16901
= 636 1
spec 16371 51 16372
= 1 2346
= 2346 1
s 5026
= 16157 193
add0 112
law 16917
refl 16915
law 16919
subst 16916 5026 112 16918 16920
addS 112 0
law 16922
subst 16914 16915 380 16921 16923
refl 2247
law 16925
subst 16913 2247 380 16924 16926
subst 16911 2247 2081 16912 16927
refl 16908
law 16929
subst 16910 380 2081 16928 16930
* 1 636
= 16593 16932
= 16592 1
+ 64 16581
+ 16935 17
+ 8478 16603
+ 16937 1
+ 8478 16630
= 16938 16939
spec 9492 16581 9493
spec 16940 17 16941
= 16592 13798
= 16591 1
* 1 16640
* 5 25
+ 8478 59
= 16946 16947
spec 73 5 16046
spec 16948 8541 16949
= 16591 59
= 16577 1
= 16577 42
= 8281 8382
spec 66 112 2537
spec 16954 17 16955
refl 523
law 16957
subst 16953 430 8541 16956 16958
subst 16952 8542 16640 16657 16959
refl 526
law 16961
subst 16951 523 16640 16960 16962
subst 16944 16945 16935 16950 16963
refl 527
law 16965
subst 16943 526 16935 16964 16966
subst 16934 16936 16723 16942 16967
refl 528
law 16969
subst 16933 527 16723 16968 16970
subst 16721 16908 16724 16931 16971
subst 16721 16724 16600 16907 16972
refl 529
law 16974
subst 16720 528 16600 16973 16975
subst 16596 16601 16590 16719 16976
subst 16595 529 16590 16977 16975
+ 16584 16640
+ 16581 16979
+ 7767 16980
+ 64 16981
+ 17 16982
+ 17 16602
+ 16606 16984
+ 16603 16985
+ 7814 16986
+ 8478 16987
+ 112 16988
= 16989 1
+ 17 16981
+ 64 16991
+ 112 16987
+ 8478 16993
= 16994 8565
= 16993 1
+ 17 16980
+ 7767 16997
+ 112 16986
+ 7814 16999
= 17000 7843
= 16999 1
+ 17 16979
+ 16581 17003
+ 112 16985
+ 16603 17005
= 17006 16630
= 17005 1
+ 16584 16641
+ 112 16984
+ 16606 17010
= 17011 16637
refl 17009
law 17013
subst 17012 16641 16586 16648 17014
+ 112 16637
+ 16606 113
= 17016 17017
spec 16645 16584 16646
spec 17018 16640 17019
subst 17008 17009 16587 17015 17020
refl 17004
law 17022
subst 17007 17003 16587 17021 17023
+ 112 16630
+ 16603 113
= 17025 17026
spec 16645 16581 16646
spec 17027 16979 17028
subst 17002 17004 16588 17024 17029
refl 16998
law 17031
subst 17001 16997 16588 17030 17032
+ 112 7843
+ 7814 113
= 17034 17035
spec 16645 7767 16646
spec 17036 16980 17037
subst 16996 16998 16589 17033 17038
refl 16992
law 17040
subst 16995 16991 16589 17039 17041
+ 112 8565
+ 8478 113
= 17043 17044
spec 16645 64 16646
spec 17045 16981 17046
subst 16990 16992 16590 17042 17047
= 16579 113
= 16578 1
+ 1 6693
+ 51 17051
* 17052 16640
+ 5 7777
+ 51 17054
* 17055 16984
= 17056 1
+ 7767 16748
+ 64 17058
+ 16640 17059
+ 7814 16750
+ 8478 17061
+ 16984 17062
= 17063 1
+ 16584 8541
+ 16581 17065
+ 7767 17066
+ 64 17067
+ 5 17068
+ 16606 16602
+ 16603 17070
+ 7814 17071
+ 8478 17072
+ 17 17073
= 17074 1
+ 5 17067
+ 64 17076
+ 17 17072
+ 8478 17078
= 17079 8565
= 17078 1
+ 5 17066
+ 7767 17082
+ 17 17071
+ 7814 17084
= 17085 7843
= 17084 1
+ 5 17065
+ 16581 17088
+ 17 17070
+ 16603 17090
= 17091 16630
+ 17 16637
+ 16606 25
= 17093 17094
spec 16226 16584 16227
spec 17095 8541 17096
refl 17089
law 17098
subst 17092 17088 16979 17097 17099
+ 17 16630
+ 16603 25
= 17101 17102
spec 16226 16581 16227
spec 17103 17065 17104
subst 17087 17089 16980 17100 17105
refl 17083
law 17107
subst 17086 17082 16980 17106 17108
+ 17 7843
+ 7814 25
= 17110 17111
spec 16226 7767 16227
spec 17112 17066 17113
subst 17081 17083 16981 17109 17114
refl 17077
law 17116
subst 17080 17076 16981 17115 17117
+ 17 8565
+ 8478 25
= 17119 17120
spec 16226 64 16227
spec 17121 17067 17122
subst 17075 17077 16982 17118 17123
+ 8541 17059
+ 5 17125
+ 16602 17062
+ 17 17127
= 17128 25
= 17127 1
+ 8541 17058
+ 64 17131
+ 16602 17061
+ 8478 17133
= 17134 8565
= 17133 1
+ 8541 16748
+ 7767 17137
+ 16602 16750
+ 7814 17139
= 17140 7843
= 17139 1
+ 8541 16584
+ 16581 17143
+ 16602 16606
+ 16603 17145
= 17146 16630
spec 16655 16584 16656
refl 17144
law 17149
subst 17147 17143 17065 17148 17150
+ 16602 16630
+ 16603 16653
= 17152 17153
+ 7779 8
+ 7779 1
+ 5 17156
= 17155 17157
all 17158
spec 34 8541 2537
spec 17159 16581 17160
spec 17154 16584 17161
subst 17142 17144 17066 17151 17162
refl 17138
law 17164
subst 17141 17137 17066 17163 17165
+ 16602 7843
+ 7814 16653
= 17167 17168
spec 17159 7767 17160
spec 17169 16748 17170
subst 17136 17138 17067 17166 17171
refl 17132
law 17173
subst 17135 17131 17067 17172 17174
+ 16602 8565
+ 8478 16653
= 17176 17177
spec 17159 64 17160
spec 17178 17058 17179
subst 17130 17132 17068 17175 17180
refl 17126
law 17182
subst 17129 17125 17068 17181 17183
+ 16984 1
+ 17 16653
= 17185 17186
spec 15906 8541 15907
spec 17187 17059 17188
subst 17064 17126 17069 17184 17189
subst 17064 17069 16982 17124 17190
* 51 16640
* 17051 16640
+ 17192 17193
* 51 16984
* 17054 16984
+ 17195 17196
= 17197 1
+ 16640 17193
+ 16984 17196
= 17200 17185
= 17196 1
+ 7767 16584
+ 16935 17203
+ 7814 16606
+ 16937 17205
= 17206 1
+ 16581 17203
+ 64 17208
+ 16603 17205
+ 8478 17210
= 17211 8565
+ 16603 7843
+ 7814 16630
= 17213 17214
+ 16692 1
+ 5 17216
= 16695 17217
all 17218
spec 34 16581 2537
spec 17219 7767 17220
spec 17215 16584 17221
refl 17209
law 17223
subst 17212 17208 17058 17222 17224
spec 16940 17203 16941
subst 17207 17209 17059 17225 17226
* 6693 16640
+ 16945 17228
* 5 16984
* 7777 16984
+ 17230 17231
= 17232 1
+ 16935 17228
+ 16937 17231
= 17235 16938
= 17231 1
* 6693 5
* 6693 8541
+ 17238 17239
* 7777 17
* 7777 16602
+ 17241 17242
= 17243 1
+ 7767 17239
+ 7814 17242
= 17246 7843
= 17242 1
* 112 8541
* 1 17249
* 127 16602
* 5 17251
= 17252 59
= 17251 1
* 430 112
* 10996 127
= 17256 8382
refl 17255
law 17258
subst 17257 430 8541 16956 17259
= 1 17256
* 10996 1
* 127 335
= 17262 17263
spec 8266 17 8267
spec 17264 112 17265
subst 17261 17255 17249 17266 17259
subst 17254 17255 16804 17260 17267
subst 17254 16804 16583 16818 17268
refl 17250
law 17270
subst 17253 17249 16583 17269 17271
* 7777 1
* 5 8281
= 17273 17274
spec 85 112 8337
spec 17275 8541 17276
subst 17248 17250 16584 17272 17277
refl 17245
law 17279
subst 17247 17239 16584 17278 17280
+ 1 17242
= 17243 17282
= 17241 1
* 1 148
* 5 146
= 17286 59
spec 16954 5 16955
refl 17285
law 17289
subst 17287 148 7766 17288 17290
spec 17275 5 17276
subst 17284 17285 7767 17291 17292
refl 17240
law 17294
subst 17283 17238 7767 17293 17295
subst 17244 17245 17203 17281 17296
* 7777 25
+ 17241 17273
= 17298 17299
* 6582 8
* 6582 5
* 6582 1
+ 17302 17303
= 17301 17304
all 17305
spec 74 6693 2537
spec 17306 5 17307
spec 17300 8541 17308
subst 17237 17240 17203 17297 17309
refl 17234
law 17311
subst 17236 17228 17203 17310 17312
+ 1 17231
= 17232 17314
refl 17229
law 17316
subst 17315 16945 16935 16950 17317
subst 17233 17234 17204 17313 17318
* 17054 1
+ 59 17273
= 17320 17321
spec 79 6693 16071
spec 17322 16640 17323
subst 17202 17229 17204 17319 17324
subst 17202 17204 17059 17227 17325
refl 17199
law 17327
subst 17201 17193 17059 17326 17328
+ 1 17196
= 17197 17330
= 17195 1
* 51 8541
+ 244 17333
* 51 16602
+ 6595 17335
= 17336 1
+ 5 17333
+ 17 17335
= 17339 25
spec 56 8541 2537
refl 17338
law 17342
subst 17340 17333 8541 17341 17343
+ 1 17335
= 17336 17345
refl 17334
law 17347
subst 17346 244 5 8636 17348
subst 17337 17338 16640 17344 17349
* 51 25
+ 6595 55
= 17351 17352
spec 8459 5 8460
spec 17353 8541 17354
subst 17332 17334 16640 17350 17355
refl 17194
law 17357
subst 17331 17192 16640 17356 17358
subst 17198 17199 17060 17329 17359
* 17055 1
+ 55 17320
= 17361 17362
spec 6673 17051 6674
spec 17363 16640 17364
subst 17057 17194 17060 17360 17365
subst 17057 17060 16982 17191 17366
* 17052 523
* 17055 16577
= 17369 17361
refl 17368
law 17371
subst 17370 523 16640 16960 17372
* 1 16577
= 16578 17374
= 741 1
+ 17051 51
+ 17054 51
= 17378 1
+ 51 6693
+ 1 17380
+ 5 313
= 17382 6245
spec 34 1 2537
spec 33 51 17384
spec 17383 6693 17385
+ 6693 51
+ 1 17387
+ 7777 51
+ 5 17389
= 17390 8
+ 7777 1
+ 1 7777
= 17392 17393
spec 15 6693 2537
spec 17394 51 17395
refl 17388
law 17397
subst 17391 17387 17380 17396 17398
+ 17054 1
+ 5 17392
= 17400 17401
spec 22 6693 15947
spec 17402 51 17403
subst 17379 17388 17381 17399 17404
subst 17379 17381 17052 17386 17405
s 17051
= 1 17378
+ 17051 0
s 17409
+ 17054 0
s 17411
= 17412 193
add0 17051
law 17414
refl 17410
law 17416
subst 17413 17409 17051 17415 17417
addS 17051 0
law 17419
subst 17379 17410 17407 17418 17420
refl 17377
law 17422
subst 17408 17377 17407 17421 17423
= 741 193
= 643 1
* 2081 1
* 3040 5
= 17428 1
+ 55 335
+ 244 16779
= 17431 1
+ 1 335
+ 5 16779
= 17434 8
spec 16954 1 16955
refl 17433
law 17437
subst 17435 335 6693 17436 17438
+ 1 16779
= 17431 17440
refl 17430
law 17442
subst 17441 55 1 3572 17443
subst 17432 17433 17051 17439 17444
* 3040 1
+ 55 8281
= 17446 17447
spec 6673 112 6674
spec 17448 1 17449
subst 17429 17430 17051 17445 17450
= 643 64
refl 385
law 17453
subst 17452 380 2081 16928 17454
subst 17426 17427 17051 17451 17455
refl 522
law 17457
subst 17425 385 17051 17456 17458
subst 17376 17407 17377 17424 17459
subst 17376 17377 17052 17406 17460
refl 524
law 17462
subst 17375 522 17052 17461 17463
subst 17050 17368 17053 17373 17464
subst 17050 17053 16982 17367 17465
refl 525
law 17467
subst 17049 524 16982 17466 17468
subst 16580 16983 16590 17048 17469
subst 16580 16590 529 16978 17470
gen 17471
gen 17472
gen 17473
gen 17474
mp 534 16576 17475
intro 17476
imp 501 15384
all 17478
imp 17479 89
all 17480
imp 17481 89
imp 204 17482
all 17483
spec 17483 1 2537
spec 92 1 2537
mp 92 17485 17486
intro 17487
imp 384 15384
all 17489
imp 17490 89
all 17491
imp 17492 89
imp 234 17493
imp 17483 17494
all 17495
imp 2023 512
all 17497
imp 17498 89
all 17499
imp 17500 89
imp 97 17501
ind 17483
* 6 112
s 17504
* 17505 1
* 264 0
s 17507
= 17506 17508
imp 17509 89
all 17510
imp 17511 89
imp 2023 17512
all 17513
spec 17499 0 2537
spec 181 1 2537
imp 97 186
imp 262 17517
all 9664
spec 125 193 2537
spec 17519 0 17520
spec 17518 1 17521
mp 2023 17522 2537
spec 97 1 2537
mp 97 17523 17524
mp 180 17516 17525
intro 17526
dne 17527
intro 17528
gen 17529
mp 17514 17515 17530
intro 17531
intro 17532
mp 17502 17503 17533
spec 14635 5 14636
mp 102 17535 14638
mp 234 17536 2537
mp 204 2537 17537
* 14123 17
s 17539
= 15394 17540
imp 17541 89
all 17542
imp 17543 89
imp 4807 17544
all 17545
imp 17546 89
all 17547
imp 17548 89
* 462 5
= 17550 15585
imp 17551 89
all 17552
imp 17553 89
imp 17554 89
all 17555
* 592 5
= 17557 15596
imp 17558 89
all 17559
imp 17560 89
imp 17561 89
all 17562
imp 17563 89
imp 4733 17564
imp 4559 17565
imp 14121 17566
imp 14114 17567
imp 13683 14171
imp 326 17569
all 17570
* 760 5
s 15621
= 17572 17573
imp 17574 89
all 17575
imp 17576 89
imp 17577 89
all 17578
imp 17579 89
imp 234 17580
imp 14248 17581
imp 17571 17582
imp 14167 17583
all 17584
= 313 597
imp 17586 89
all 17587
imp 17588 89
= 59 765
imp 17590 89
all 17591
imp 17592 89
imp 445 17593
imp 326 17594
all 17595
* 793 5
* 13407 1
s 17598
= 17597 17599
imp 17600 89
all 17601
imp 17602 89
imp 17603 89
all 17604
imp 17605 89
imp 234 17606
imp 457 17607
imp 17596 17608
imp 17589 17609
all 17610
all 17611
spec 478 112 2537
spec 17612 17 17613
spec 17585 17 17614
spec 17568 5 17615
mp 441 17616 2537
mp 453 17617 2537
spec 92 17 2537
mp 4503 17618 17619
mp 815 17620 2537
= 7 638
imp 17622 89
all 17623
imp 17624 89
* 15726 17
s 17626
= 15758 17627
imp 17628 89
all 17629
imp 17630 89
imp 17625 17631
all 17632
imp 17633 89
all 17634
imp 17635 89
= 7 848
imp 17637 89
all 17638
imp 17639 89
* 14388 1
* 14419 17
s 17642
= 17641 17643
imp 17644 89
all 17645
imp 17646 89
imp 17640 17647
all 17648
imp 17649 89
all 17650
imp 17651 89
* 127 17627
+ 17653 17
* 15726 17654
s 17655
= 15758 17656
imp 17657 89
all 17658
imp 17659 89
imp 17625 17660
all 17661
* 17 15585
+ 17663 1
spec 17650 17664 2537
* 793 1
= 17666 5
imp 17667 89
all 17668
imp 17669 89
s 15831
* 15443 17671
* 112 17671
+ 17673 5
* 14123 17674
s 17675
= 1 17656
* 15726 1
s 17678
* 127 17679
+ 17680 1
* 15726 17681
s 17682
* 15728 17679
= 17683 17684
* 14419 1
s 17686
* 5 17687
+ 17688 1
* 14419 17689
s 17690
* 14419 5
s 17692
* 17693 17687
= 17691 17694
all 17695
spec 489 14123 2537
spec 17696 112 17697
spec 17685 5 17698
refl 17676
law 17700
subst 17677 17676 17672 17699 17701
imp 4808 89
* 15728 17627
= 15758 17704
imp 17705 89
all 17706
imp 17707 89
* 14419 446
s 17709
= 17666 17710
imp 17711 89
all 17712
imp 17713 89
* 17710 5
= 17666 17715
imp 17716 89
all 17717
imp 17718 89
imp 17714 17719
= 15678 17
imp 17721 89
all 17722
imp 17723 89
= 15678 69
imp 17725 89
all 17726
imp 17727 89
imp 17724 17728
all 17729
* 193 590
s 17731
spec 346 17732 2537
spec 17730 15443 17733
spec 17720 17671 17734
= 7 446
imp 17736 89
all 17737
imp 17738 89
= 17641 17710
imp 17740 89
all 17741
imp 17742 89
imp 15755 17743
spec 17744 1 2537
spec 210 1 2537
spec 209 127 17746
spec 349 1 2537
spec 348 127 17748
mp 17625 17749 2537
mp 3610 17747 17750
mp 17703 17751 2537
mp 17739 17745 17752
mp 15762 17735 17753
mp 17708 2537 17754
intro 17755
* 14419 112
s 17757
* 17710 17758
= 17641 17759
imp 17760 89
all 17761
imp 17762 89
subst 4764 1 127 2537 4817
* 848 765
s 17765
* 17766 1
= 17767 5
imp 17768 89
all 17769
imp 17770 89
* 17671 15443
= 1 17704
* 15728 1
* 1 15728
= 17774 17775
spec 66 15443 2537
spec 17776 17671 17777
refl 17672
law 17779
subst 17773 17672 17772 17778 17780
* 13377 1
= 17782 17627
imp 17783 89
all 17784
imp 17785 89
= 17767 17758
imp 17787 89
all 17788
imp 17789 89
* 17758 5
= 17767 17791
imp 17792 89
all 17793
imp 17794 89
imp 17790 17795
* 1022 798
s 17797
* 17798 1
= 17799 17
imp 17800 89
all 17801
imp 17802 89
= 17799 69
imp 17804 89
all 17805
imp 17806 89
imp 17803 17807
all 17808
spec 346 13348 2537
spec 17809 17671 17810
spec 17796 15443 17811
* 13348 17
= 17813 17671
spec 17784 17 2537
mp 17814 17815 2537
intro 17816
mp 17786 17812 17817
subst 17771 17772 17672 17781 17818
subst 17763 127 1 17764 17819
mp 17708 2537 17820
intro 17821
mp 17703 17756 17822
intro 17823
dne 17824
subst 17670 17672 17676 17702 17825
intro 17826
gen 17827
mp 17662 17665 17828
intro 17829
mp 17652 2537 17830
intro 17831
gen 17832
mp 17553 2537 17833
intro 17834
dne 17835
mp 17636 2537 17836
intro 17837
gen 17838
mp 17556 17621 17839
intro 17840
dne 17841
mp 17549 2537 17842
intro 17843
gen 17844
mp 17481 17538 17845
intro 17846
dne 17847
intro 17848
intro 17849
gen 17850
mp 17496 17534 17851
mp 17484 17488 17852
intro 17853
intro 17854
gen 17855
gen 17856
mp 521 17477 17857
intro 17858
s 148
* 17 17860
+ 17861 5
* 112 17862
s 17863
= 17864 1
* 17 17
* 5 17866
* 1 17867
+ 8576 8478
+ 17868 17869
+ 51 17870
s 430
* 17872 17860
= 1 17873
= 17873 1
+ 51 8478
+ 51 8576
* 17876 17877
+ 51 8541
+ 51 7766
* 17879 17880
= 17881 1
+ 17868 8478
+ 17877 17883
* 5 16583
+ 17885 8541
+ 17880 17886
= 17887 1
+ 8576 17883
+ 51 17889
+ 7766 17886
+ 51 17891
= 17892 313
+ 17885 1
+ 7766 17894
+ 7766 1
+ 17885 17896
= 17895 17897
+ 7813 8
+ 7813 1
+ 5 17900
= 17899 17901
all 17902
spec 34 8576 2537
spec 17903 17868 17904
spec 17898 8478 17905
refl 17890
law 17907
subst 17893 17889 17870 17906 17908
+ 17880 1
+ 51 17896
= 17910 17911
spec 6247 8576 6248
spec 17912 17883 17913
subst 17888 17890 17871 17909 17914
* 51 17877
* 8478 17877
+ 17916 17917
* 51 17880
* 8541 17880
+ 17919 17920
= 17921 1
+ 17877 17917
+ 17880 17920
= 17924 17910
= 17920 1
+ 8478 17868
+ 8541 1
+ 1 8541
= 17928 17929
spec 15 8478 2537
spec 17930 17868 17931
* 8478 8576
+ 16875 17933
* 8541 51
* 8541 7766
+ 17935 17936
= 17937 1
+ 8478 17933
+ 8541 17936
= 17940 17928
= 17936 1
* 1 17866
* 5 17943
* 5 16582
* 17 17945
= 17946 1
* 64 17866
spec 8531 17866 8532
* 59 17866
* 69 16582
* 1 16582
= 17951 17952
refl 17950
law 17954
subst 17953 59 64 8579 17955
= 1 17951
spec 84 17866 8584
subst 17957 17950 17944 17958 17955
subst 17947 17950 17948 17956 17959
subst 17947 17948 17868 17949 17960
* 17 8576
* 5 17962
* 112 7766
* 17 17964
= 17965 70
= 17964 1
* 8576 17
* 7766 1
* 5 335
= 17969 17970
spec 85 17 8337
spec 17971 17 17972
* 70 17
* 148 112
= 17975 6693
spec 10446 1 10447
refl 17974
law 17978
subst 17976 70 8576 17977 17979
= 1 17975
spec 16815 1 16816
spec 8305 17 17982
subst 17981 17974 17962 17983 17979
subst 17967 17974 17968 17980 17984
subst 17967 17968 17943 17973 17985
refl 17963
law 17987
subst 17966 17962 17943 17986 17988
spec 10455 8576 10456
subst 17942 17963 17944 17989 17990
subst 17942 17944 17868 17961 17991
refl 17939
law 17993
subst 17941 17933 17868 17992 17994
+ 1 17936
= 17937 17996
spec 53 8478 2537
refl 17934
law 17999
subst 17997 16875 8478 17998 18000
subst 17938 17939 17927 17995 18001
* 8541 313
+ 17935 8544
= 18003 18004
* 16602 8
* 16602 5
+ 18007 16809
= 18006 18008
all 18009
spec 74 8478 2537
spec 18010 51 18011
spec 18005 8576 18012
subst 17926 17934 17927 18002 18013
subst 17926 17927 17883 17932 18014
refl 17923
law 18016
subst 17925 17917 17883 18015 18017
+ 1 17920
= 17921 18019
= 17919 1
* 51 51
* 51 8576
+ 18022 18023
* 51 7766
+ 18022 18025
= 18026 1
+ 51 18023
+ 51 18025
= 18029 313
spec 56 8576 2537
refl 18028
law 18032
subst 18030 18023 8576 18031 18033
+ 1 18025
= 18026 18035
spec 56 51 2537
refl 18024
law 18038
subst 18036 18022 51 18037 18039
subst 18027 18028 17877 18034 18040
* 51 313
+ 18022 55
= 18042 18043
spec 8459 51 8460
spec 18044 8576 18045
subst 18021 18024 17877 18041 18046
refl 17918
law 18048
subst 18020 17916 17877 18047 18049
subst 17922 17923 17884 18018 18050
* 17879 1
+ 55 8544
= 18052 18053
spec 6673 8478 6674
spec 18054 17877 18055
subst 17882 17918 17884 18051 18056
subst 17882 17884 17871 17915 18057
* 17876 480
* 17879 17860
= 18060 18052
= 17860 1
+ 8576 51
+ 1 7766
= 17896 18064
spec 15 8576 2537
spec 18065 51 18066
s 8576
+ 7766 51
= 1 18069
= 18069 1
+ 8576 0
s 18072
+ 7766 0
s 18074
= 18075 193
add0 8576
law 18077
refl 18073
law 18079
subst 18076 18072 8576 18078 18080
addS 8576 0
law 18082
subst 18071 18073 18068 18081 18083
refl 18063
law 18085
subst 18070 18063 18068 18084 18086
= 17860 193
refl 480
law 18089
subst 18088 70 8576 17977 18090
subst 18062 18068 18063 18087 18091
subst 18062 18063 17877 18067 18092
refl 18059
law 18094
subst 18061 480 17877 18093 18095
* 1 17860
= 17873 18097
= 17872 1
+ 8478 51
spec 17930 51 17931
s 8478
+ 8541 51
= 1 18103
= 18103 1
+ 8478 0
s 18106
+ 8541 0
s 18108
= 18109 193
add0 8478
law 18111
refl 18107
law 18113
subst 18110 18106 8478 18112 18114
addS 8478 0
law 18116
subst 18105 18107 18102 18115 18117
refl 18100
law 18119
subst 18104 18100 18102 18118 18120
= 17872 193
refl 485
law 18123
subst 18122 69 8478 10448 18124
subst 18099 18102 18100 18121 18125
subst 18099 18100 17876 18101 18126
refl 486
law 18128
subst 18098 485 17876 18127 18129
subst 17875 18059 17878 18096 18130
subst 17875 17878 17871 18058 18131
subst 17874 486 17871 18132 18129
+ 17870 51
+ 7766 8541
+ 17885 18135
+ 18136 51
= 18137 1
+ 51 17869
+ 17868 18139
+ 17885 313
+ 51 17894
= 18141 18142
* 17 16605
+ 18144 8
+ 18144 1
+ 5 18146
= 18145 18147
all 18148
spec 34 17868 2537
spec 18149 51 18150
spec 18143 17869 18151
+ 17869 51
+ 17868 18153
+ 18135 51
+ 17885 18155
= 18156 17894
= 18155 1
+ 8576 17876
+ 7766 313
= 18160 17911
spec 17903 51 17904
spec 18161 8478 18162
+ 8576 18100
+ 7766 18103
= 18165 17896
refl 18164
law 18167
subst 18166 18100 17876 18101 18168
+ 18135 1
+ 7766 17928
= 18170 18171
+ 7813 5
+ 18173 1
= 18174 17899
all 18175
spec 23 8576 2537
spec 18176 8478 18177
spec 18172 51 18178
subst 18158 18164 18159 18169 18179
subst 18158 18159 18139 18163 18180
refl 18154
law 18182
subst 18157 18153 18139 18181 18183
+ 18136 1
+ 17885 18170
= 18185 18186
+ 18144 5
+ 18188 1
= 18189 18145
all 18190
spec 23 17868 2537
spec 18191 17869 18192
spec 18187 51 18193
subst 18138 18154 18140 18184 18194
subst 18138 18140 17871 18152 18195
s 17870
= 1 18137
+ 17870 0
s 18199
+ 18136 0
s 18201
= 18202 193
add0 17870
law 18204
refl 18200
law 18206
subst 18203 18199 17870 18205 18207
addS 17870 0
law 18209
subst 18138 18200 18197 18208 18210
refl 18134
law 18212
subst 18198 18134 18197 18211 18213
= 17864 193
= 17863 1
* 1 8478
+ 18217 5
+ 1 18218
* 17 18219
* 5 8541
+ 18221 17
+ 5 18222
* 112 18223
= 18224 1
* 17 18218
+ 70 18226
* 112 18222
+ 148 18228
= 18229 1
+ 8576 18226
+ 7766 18228
= 18232 17896
= 18228 1
* 17 18217
+ 18235 69
* 112 18221
+ 18237 430
= 18238 1
+ 17868 69
+ 17885 430
= 18241 17894
refl 18240
law 18243
subst 18242 69 8478 10448 18244
+ 1 430
= 18238 18246
= 18237 1
* 17 8478
* 1 18249
* 5 17249
= 18251 59
= 17249 1
* 8478 17
spec 10455 17 10456
* 69 17
= 17255 6693
refl 18256
law 18258
subst 18257 69 8478 10448 18259
= 1 17255
* 430 1
* 112 70
= 18262 18263
spec 16815 5 16816
spec 18264 17 18265
subst 18261 18256 18249 18266 18259
subst 18253 18256 18254 18260 18267
subst 18253 18254 17867 18255 18268
refl 18250
law 18270
subst 18252 18249 17867 18269 18271
* 8576 8478
spec 17971 8478 17972
* 70 8478
* 148 8541
= 18276 16581
refl 18275
law 18278
subst 18277 70 8576 17977 18279
= 1 18276
spec 8305 8478 17982
subst 18281 18275 18235 18282 18279
subst 18248 18275 18273 18280 18283
subst 18248 18273 18250 18274 18284
subst 18248 18250 17868 18272 18285
refl 18236
law 18287
subst 18247 18235 17868 18286 18288
subst 18239 18240 17883 18245 18289
+ 18221 1
* 112 18291
+ 18237 335
= 18292 18293
spec 16782 18217 16783
spec 18294 5 18295
subst 18234 18236 17883 18290 18296
refl 18231
law 18298
subst 18233 18226 17883 18297 18299
+ 1 18228
= 18229 18301
refl 18227
law 18303
subst 18302 70 8576 17977 18304
subst 18230 18231 17889 18300 18305
spec 16782 1 16783
spec 9011 18218 18307
subst 18225 18227 17889 18306 18308
subst 18225 17889 17870 17906 18309
= 17863 335
= 17862 1
+ 18218 1
+ 18222 5
= 18314 1
+ 18217 13
+ 18221 8
+ 5 18291
= 18317 18318
* 17 16602
+ 18320 8
+ 18320 1
+ 5 18322
= 18321 18323
all 18324
spec 34 18217 2537
spec 18325 1 18326
spec 18319 5 18327
+ 18217 8
+ 18221 18
= 18330 18291
refl 18329
law 18332
subst 18331 8 13 16184 18333
+ 18222 1
+ 18221 25
= 18335 18336
+ 18320 5
+ 18338 1
= 18339 18321
all 18340
spec 23 18217 2537
spec 18341 5 18342
spec 18337 1 18343
subst 18315 18329 18316 18334 18344
subst 18315 18316 18219 18328 18345
= 17862 13
= 17861 1
* 5 17877
* 17 17880
= 18350 1
+ 5 18217
spec 15357 18217 15358
* 5 8576
+ 5214 18354
* 17 7766
+ 16000 18356
= 18357 1
+ 5 18354
+ 17 18356
= 18360 25
= 18356 1
* 64 17
spec 8531 17 8532
* 59 17
* 69 112
= 18366 6693
refl 18365
law 18368
subst 18367 59 64 8579 18369
= 1 18366
spec 84 17 8584
subst 18371 18365 18354 18372 18369
subst 18362 18365 18363 18370 18373
subst 18362 18363 18217 18364 18374
refl 18359
law 18376
subst 18361 18354 18217 18375 18377
+ 1 18356
= 18357 18379
refl 18355
law 18381
subst 18380 5214 5 16018 18382
subst 18358 18359 18352 18378 18383
spec 16025 8576 16026
subst 18351 18355 18352 18384 18385
subst 18351 18352 18218 18353 18386
= 17861 70
refl 481
law 18389
subst 18388 480 17877 18093 18390
subst 18348 18349 18218 18387 18391
refl 482
law 18393
subst 18347 481 18218 18392 18394
subst 18312 18313 18219 18346 18395
refl 483
law 18397
subst 18311 482 18219 18396 18398
subst 18216 18220 17870 18310 18399
refl 484
law 18401
subst 18215 483 17870 18400 18402
subst 17865 18197 18134 18214 18403
subst 17865 18134 17871 18196 18404
subst 17865 17871 486 18133 18405
gen 18406
gen 18407
gen 18408
mp 490 17859 18409
intro 18410
* 12739 5
* 13348 1
s 18413
= 18412 18414
imp 18415 89
all 18416
imp 18417 89
imp 18418 89
all 18419
imp 18420 89
= 58 446
imp 18422 89
all 18423
spec 14120 193 2537
spec 317 1 2537
mp 317 18425 18426
imp 710 186
imp 13984 18428
spec 17519 17 17520
spec 18429 112 18430
+ 193 5
= 18432 17
spec 499 5 2537
+ 6 17
= 18435 1
+ 51 13
+ 168 5
= 1 18438
= 18438 1
+ 51 17
+ 18441 5
= 18442 1
+ 51 18
= 18444 313
refl 6245
law 18446
subst 18445 8 13 16184 18447
+ 18441 1
+ 51 25
= 18449 18450
spec 6247 5 6248
spec 18451 1 18452
subst 18443 6245 18437 18448 18453
= 18438 13
= 168 1
spec 15357 51 15358
= 1 2142
= 2142 1
s 5018
= 18460 193
refl 2972
law 18462
subst 18461 2971 5 5209 18463
addS 5 0
law 18465
subst 18459 2972 6 18464 18466
subst 18458 2149 6 18467 2718
subst 18456 2149 6243 18457 18468
refl 7
law 18470
subst 18455 6 6243 18469 18471
subst 18440 6244 18437 18454 18472
subst 18439 7 18437 18473 18471
+ 313 5
spec 6247 1 6248
spec 6246 5 18476
= 18435 42
refl 18432
law 18479
subst 18478 193 313 2985 18480
subst 18436 18475 18437 18477 18481
subst 18436 18437 7 18474 18482
subst 18436 7 17 2537 18483
mp 18433 18434 18484
intro 18485
mp 501 18431 18486
mp 1311 18487 2537
mp 4733 18427 18488
* 14270 5
s 17782
= 18490 18491
imp 18492 89
all 18493
imp 18494 89
imp 18495 89
all 18496
imp 18497 89
* 12739 1
* 12738 12738
* 12738 18500
s 18501
= 18499 18502
imp 18503 89
all 18504
= 313 12738
imp 18506 89
all 18507
imp 18508 89
spec 428 458 2537
spec 11722 446 11723
mp 3144 18511 11725
mp 14167 18512 2537
mp 18509 18510 18513
* 638 765
s 18515
* 18516 5
s 17767
= 18517 18518
imp 18519 89
all 18520
imp 18521 89
imp 18522 89
all 18523
imp 18524 89
* 636 17
* 636 14269
* 18526 18527
+ 18528 5
* 14270 18529
= 18530 18491
imp 18531 89
all 18532
imp 18533 89
* 380 12738
* 11267 18535
+ 18536 1
spec 18523 18537 2537
* 12739 18537
* 13348 18536
s 18540
= 18539 18541
spec 18532 18536 2537
= 18530 1
* 12739 18536
+ 18545 18499
* 14270 18528
+ 18547 18490
= 18548 1
+ 18545 18502
* 14269 14269
* 14269 18551
s 18552
+ 18547 18553
= 18554 1
* 591 18536
s 18556
+ 18545 18557
* 13286 18528
s 18559
+ 18547 18560
= 18561 1
+ 12739 591
* 18563 18536
s 18564
+ 14270 13286
* 18566 18528
s 18567
* 1 18528
s 18569
= 18568 18570
= 1 13377
= 13377 1
+ 380 168
* 18574 590
s 18575
+ 636 380
* 18577 597
s 18578
= 18579 1
+ 12738 591
s 18581
= 1 18566
+ 14270 1
+ 14269 1
s 18585
= 18584 18586
spec 11 12738 2537
spec 18587 591 18588
refl 18563
law 18590
subst 18583 18563 18582 18589 18591
= 18579 193
* 18577 1
+ 646 385
= 18594 18595
+ 638 5
* 18597 1
+ 5350 59
= 18598 18599
all 18600
spec 80 380 2537
spec 18601 168 18602
spec 18596 590 18603
refl 18576
law 18605
subst 18593 18575 18581 18604 18606
subst 18580 18582 18563 18592 18607
s 6628
= 13377 18609
s 1579
= 1 18577
addS 380 17
law 18613
refl 18574
law 18615
subst 18612 18574 18611 18614 18616
= 638 193
+ 636 112
= 1 18619
refl 1579
law 18621
subst 18620 1579 127 2537 18622
refl 636
law 18624
subst 18618 127 1579 18623 18625
subst 16153 18611 18574 18617 18626
refl 13348
law 18628
subst 18610 636 18574 18627 18629
subst 18573 18576 18563 18608 18630
subst 18572 13348 18563 18631 18629
refl 18565
law 18633
subst 18571 18563 13348 18632 18634
+ 18545 18556
s 18636
+ 18547 18559
s 18638
= 18639 193
= 1 18567
* 18566 1
* 14270 1
* 13286 1
+ 18643 18644
= 18642 18645
+ 18516 5
* 18647 1
* 18516 1
+ 18649 59
= 18648 18650
all 18651
spec 80 12739 2537
spec 18652 591 18653
spec 18646 18536 18654
refl 18564
law 18656
subst 18641 18564 18636 18655 18657
refl 18637
law 18659
subst 18640 18636 18564 18658 18660
addS 18545 18556
law 18662
subst 18562 18637 18565 18661 18663
subst 18562 18565 18541 18635 18664
+ 18547 193
= 18554 18666
= 1 18559
= 18559 1
* 168 11267
* 590 18535
* 18670 18671
* 597 18527
* 1 18673
= 18674 18552
* 380 18526
= 1 18676
= 18676 1
* 380 278
* 636 12503
= 18680 646
refl 18679
law 18682
subst 18681 278 590 2537 18683
+ 18221 7766
+ 8478 18685
+ 5 18686
= 1 18680
= 18680 1
+ 5 8478
* 2081 18690
* 3040 16585
= 18692 1
+ 18690 18685
+ 16585 1
+ 17 17928
= 18695 18696
spec 15906 8478 15907
spec 18697 18685 18698
* 51 18690
* 112 18690
+ 18700 18701
* 51 16585
* 127 16585
+ 18703 18704
= 18705 1
+ 18690 18701
+ 16585 18704
= 18708 18695
= 18704 1
+ 7766 18221
+ 1 7813
= 17900 18712
spec 15 7766 2537
spec 18713 18221 18714
* 112 8478
+ 148 18716
* 127 8541
+ 146 18718
= 18719 1
+ 7766 18716
+ 7813 18718
= 18722 17900
= 18718 1
* 5 430
* 17 10996
= 18726 70
refl 18725
law 18728
subst 18727 430 8541 16956 18729
* 7766 17
* 7813 1
* 17 8281
= 18732 18733
spec 8306 112 8307
spec 18734 17 18735
* 148 17
* 146 112
= 18738 6693
refl 18737
law 18740
subst 18739 148 7766 17288 18741
= 1 18738
* 146 1
* 127 70
= 18744 18745
spec 8266 5 8267
spec 18746 17 18747
subst 18743 18737 18716 18748 18741
subst 18724 18737 18731 18742 18749
subst 18724 18731 18725 18736 18750
subst 18724 18725 18221 18730 18751
refl 18721
law 18753
subst 18723 18716 18221 18752 18754
+ 1 18718
= 18719 18756
refl 18717
law 18758
subst 18757 148 7766 17288 18759
subst 18720 18721 18711 18755 18760
* 127 25
+ 146 8281
= 18762 18763
* 446 8
+ 8262 8340
= 18765 18766
all 18767
spec 74 112 2537
spec 18768 5 18769
spec 18764 8478 18770
subst 18710 18717 18711 18761 18771
subst 18710 18711 18685 18715 18772
refl 18707
law 18774
subst 18709 18701 18685 18773 18775
+ 1 18704
= 18705 18777
= 18703 1
* 51 8478
+ 244 18780
+ 6595 17333
= 18782 1
+ 5 18780
+ 17 17333
= 18785 25
spec 56 8478 2537
refl 18784
law 18788
subst 18786 18780 8478 18787 18789
+ 1 17333
= 18782 18791
refl 18781
law 18793
subst 18792 244 5 8636 18794
subst 18783 18784 18690 18790 18795
spec 17353 8478 17354
subst 18779 18781 18690 18796 18797
refl 18702
law 18799
subst 18778 18700 18690 18798 18800
subst 18706 18707 18694 18776 18801
spec 17448 18690 17449
subst 18693 18702 18694 18802 18803
subst 18693 18694 18687 18699 18804
* 2081 278
* 3040 12503
= 18807 17446
= 12503 1
* 18441 5
* 2081 17
= 18811 1
+ 244 69
+ 6595 430
= 18814 1
+ 5 69
+ 17 430
= 18817 25
refl 18816
law 18819
subst 18818 69 8478 10448 18820
= 18814 18246
refl 18813
law 18823
subst 18822 244 5 8636 18824
subst 18815 18816 18690 18821 18825
= 17427 17430
spec 6673 17 6674
spec 18827 5 18828
subst 18812 18813 18690 18826 18829
= 12503 8576
= 380 1
spec 13799 51 13800
= 1 2247
= 2247 1
= 16915 193
add0 17
law 18837
refl 18460
law 18839
subst 18836 5018 17 18838 18840
addS 17 0
law 18842
subst 18835 18460 168 18841 18843
refl 2142
law 18845
subst 18834 2142 168 18844 18846
subst 18832 2142 18441 18833 18847
refl 278
law 18849
subst 18831 168 18441 18848 18850
subst 18809 18810 18690 18830 18851
refl 18806
law 18853
subst 18808 278 18690 18852 18854
* 1 12503
= 18680 18856
subst 18857 380 2081 16928 18683
subst 18689 18806 18691 18855 18858
subst 18689 18691 18687 18805 18859
subst 18688 18679 18687 18860 18683
+ 5 7766
* 18441 18862
+ 17 7813
* 2081 18864
= 18865 1
+ 8478 18221
+ 18862 18867
+ 8541 18320
+ 18864 18869
= 18870 1
+ 7766 18867
+ 5 18872
+ 7813 18869
+ 17 18874
= 18875 25
= 18874 1
+ 8478 18711
+ 7813 18320
+ 8541 18879
= 18880 17928
refl 18878
law 18882
subst 18881 18711 18685 18715 18883
+ 7813 17928
+ 8541 17900
= 18885 18886
+ 7768 8
+ 7768 1
+ 5 18889
= 18888 18890
all 18891
spec 34 7766 2537
spec 18892 8478 18893
spec 18887 18221 18894
subst 18877 18878 18686 18884 18895
refl 18873
law 18897
subst 18876 18872 18686 18896 18898
+ 18864 1
+ 17 17900
= 18900 18901
spec 15906 7766 15907
spec 18902 18867 18903
subst 18871 18873 18687 18899 18904
* 51 18862
* 17 18862
+ 18906 18907
* 51 18864
* 112 18864
+ 18909 18910
= 18911 1
+ 18862 18907
+ 18864 18910
= 18914 18900
= 18910 1
+ 69 18356
* 112 7813
+ 430 18918
= 18919 1
+ 8478 18356
+ 8541 18918
= 18922 17928
= 18918 1
* 8478 112
spec 10455 112 10456
* 430 127
= 18927 8382
refl 18366
law 18929
subst 18928 69 8478 10448 18930
= 1 18927
spec 18264 112 18265
subst 18932 18366 18356 18933 18930
subst 18924 18366 18925 18931 18934
subst 18924 18925 18221 18926 18935
refl 18921
law 18937
subst 18923 18356 18221 18936 18938
+ 1 18918
= 18919 18940
refl 18917
law 18942
subst 18941 69 8478 10448 18943
subst 18920 18921 18867 18939 18944
* 112 25
+ 430 335
= 18946 18947
spec 16782 5 16783
spec 18948 7766 18949
subst 18916 18917 18867 18945 18950
refl 18913
law 18952
subst 18915 18907 18867 18951 18953
+ 1 18910
= 18911 18955
= 18909 1
+ 244 18025
* 51 7813
+ 6595 18959
= 18960 1
+ 5 18025
+ 17 18959
= 18963 25
spec 56 7766 2537
refl 18962
law 18966
subst 18964 18025 7766 18965 18967
+ 1 18959
= 18960 18969
refl 18958
law 18971
subst 18970 244 5 8636 18972
subst 18961 18962 18862 18968 18973
spec 17353 7766 17354
subst 18957 18958 18862 18974 18975
refl 18908
law 18977
subst 18956 18906 18862 18976 18978
subst 18912 18913 18868 18954 18979
spec 18827 18862 18828
subst 18866 18908 18868 18980 18981
subst 18866 18868 18687 18905 18982
* 18441 11267
* 2081 18526
= 18985 17427
= 18526 1
* 2081 5
* 3040 17
= 18989 1
+ 244 148
+ 6595 146
= 18992 1
+ 5 148
+ 17 146
= 18995 25
refl 18994
law 18997
subst 18996 148 7766 17288 18998
+ 1 146
= 18992 19000
refl 18991
law 19002
subst 19001 244 5 8636 19003
subst 18993 18994 18862 18999 19004
spec 17448 5 17449
subst 18990 18991 18862 19005 19006
= 18526 8576
refl 11267
law 19009
subst 19008 380 2081 16928 19010
subst 18987 18988 18862 19007 19011
refl 18984
law 19013
subst 18986 11267 18862 19012 19014
* 1 18526
= 18676 19016
refl 18670
law 19018
subst 19017 168 18441 18848 19019
subst 18678 18984 18863 19015 19020
subst 18678 18863 18687 18983 19021
subst 18678 18687 18679 18861 19022
subst 18678 18679 12738 18684 19023
subst 18677 18670 12738 19024 19019
* 14269 1
= 19026 18552
= 1 18673
= 18673 1
* 590 380
* 19030 12738
* 597 636
* 19032 14269
* 1 14269
= 19033 19034
spec 6629 380 6630
refl 19031
law 19037
subst 19035 19030 12738 19036 19038
= 1 19033
* 19032 1
* 597 646
= 19041 19042
spec 8750 380 8751
spec 19043 12738 19044
subst 19040 19031 18671 19045 19038
subst 19029 19031 18500 19039 19046
refl 18671
law 19048
subst 19028 18671 18500 19047 19049
refl 18501
law 19051
subst 19027 18500 18671 19050 19052
subst 18675 12738 18670 19025 19053
* 18526 1
* 13286 19055
* 18676 6627
= 19056 19057
* 13332 59
* 643 8861
= 19059 19060
all 19061
* 6568 59
* 952 70
= 19063 19064
all 19065
all 19066
spec 436 168 2537
spec 19067 590 19068
spec 19062 11267 19069
spec 19058 18535 19070
subst 18669 18672 18501 19054 19071
refl 18556
law 19073
subst 18668 18556 18501 19072 19074
refl 18550
law 19076
subst 18667 18501 18556 19075 19077
subst 18555 18558 18541 18665 19078
+ 18547 1
= 18548 19080
refl 18546
law 19082
subst 19081 18499 18502 2537 19083
subst 18549 18550 18541 19079 19084
+ 18528 1
* 14270 19086
+ 18547 18643
= 19087 19088
* 18516 8
+ 18517 18649
= 19090 19091
all 19092
spec 74 12739 2537
spec 19093 18536 19094
spec 19089 1 19095
subst 18544 18546 18541 19085 19096
mp 18542 18543 19097
intro 19098
mp 18534 18538 19099
intro 19100
mp 18525 2537 19101
intro 19102
gen 19103
mp 18505 18514 19104
intro 19105
dne 19106
mp 18498 2537 19107
intro 19108
gen 19109
mp 18424 18489 19110
intro 19111
dne 19112
mp 18421 2537 19113
intro 19114
gen 19115
mp 233 2537 19116
intro 19117
dne 19118
intro 19119
intro 19120
intro 19121
intro 19122
gen 19123
gen 19124
gen 19125
gen 19126
mp 479 18411 19127
intro 19128
* 10996 69
= 19130 1
* 112 83
* 112 69
* 127 19133
= 19134 1
* 112 8530
* 146 148
= 1 19137
spec 18746 70 18747
refl 432
law 19140
subst 19138 432 19136 19139 19141
= 19134 8281
= 19133 1
* 17 148
= 1 19145
= 19145 1
= 19145 70
refl 8530
law 19149
subst 19148 70 8576 17977 19150
subst 19147 18354 18217 18375 19151
subst 19146 8530 18217 19152 19150
* 17 64
= 18716 1
* 1 69
= 18725 59
refl 19156
law 19158
subst 19157 69 8478 10448 19159
* 8576 5
spec 17971 5 17972
* 70 5
= 18737 8576
refl 19163
law 19165
subst 19164 70 8576 17977 19166
= 1 18737
spec 8305 5 17982
subst 19168 19163 19154 19169 19166
subst 19155 19163 19161 19167 19170
subst 19155 19161 19156 19162 19171
subst 19155 19156 18217 19160 19172
= 19133 335
refl 83
law 19175
subst 19174 59 64 8579 19176
subst 19144 19154 18217 19173 19177
subst 19144 18217 8530 19153 19178
refl 19132
law 19180
subst 19143 83 8530 19179 19181
subst 19135 19136 432 19142 19182
spec 17264 59 17265
subst 19131 19132 432 19183 19184
gen 19185
gen 19186
gen 19187
gen 19188
mp 437 19129 19189
intro 19190
spec 419 1 2537
mp 326 19192 2537
* 17 17866
s 19194
= 979 19195
imp 19196 89
all 19197
imp 19198 89
s 59
* 6 19200
= 19201 423
spec 19197 19200 2537
s 64
* 193 19204
* 1 1
* 1 19206
s 19207
= 19205 19208
subst 4494 5 193 2537 4762
* 6 5
s 19211
* 2728 19212
= 19213 1
+ 19206 19207
+ 19206 19215
+ 19206 19216
+ 1 19217
+ 1 19218
+ 1 19219
+ 51 19220
+ 51 19221
* 193 193
* 193 19223
s 19224
* 6 6
* 6 19226
s 19227
= 1 19228
= 19228 1
+ 19221 51
+ 421 422
+ 421 19232
+ 421 19233
+ 5 19234
+ 5 19235
+ 5 19236
+ 51 19237
+ 19238 51
= 19239 1
+ 19220 51
+ 51 19241
+ 19237 51
+ 51 19243
= 19244 313
= 19243 1
+ 51 19219
+ 1 19247
spec 17383 19219 17385
+ 19219 51
+ 1 19250
+ 19236 51
+ 5 19252
= 19253 8
= 19252 1
+ 51 19218
+ 1 19256
spec 17383 19218 17385
+ 19218 51
+ 1 19259
+ 19235 51
+ 5 19261
= 19262 8
= 19261 1
+ 51 19217
+ 1 19265
spec 17383 19217 17385
+ 19217 51
+ 1 19268
+ 19234 51
+ 5 19270
= 19271 8
= 19270 1
+ 51 19216
+ 19206 19274
+ 421 313
+ 421 1
+ 51 19277
= 19276 19278
+ 17866 8
+ 17866 1
+ 5 19281
= 19280 19282
all 19283
spec 34 19206 2537
spec 19284 51 19285
spec 19279 19216 19286
+ 19216 51
+ 19206 19288
+ 19233 51
+ 421 19290
= 19291 19277
= 19290 1
+ 51 19215
+ 19206 19294
spec 19279 19215 19286
+ 19215 51
+ 19206 19297
+ 19232 51
+ 421 19299
= 19300 19277
= 19299 1
+ 51 19207
+ 19206 19303
spec 19279 19207 19286
+ 19207 51
+ 19206 19306
+ 422 51
+ 421 19308
= 19309 19277
+ 422 1
+ 1 422
= 19311 19312
spec 15 19207 2537
spec 19313 51 19314
refl 19307
law 19316
subst 19310 19306 19303 19315 19317
+ 19232 1
+ 421 19311
= 19319 19320
+ 17866 5
+ 19322 1
= 19323 19280
all 19324
spec 23 19206 2537
spec 19325 19207 19326
spec 19321 51 19327
subst 19302 19307 19304 19318 19328
subst 19302 19304 19294 19305 19329
refl 19298
law 19331
subst 19301 19297 19294 19330 19332
+ 19233 1
+ 421 19319
= 19334 19335
spec 19325 19215 19326
spec 19336 51 19337
subst 19293 19298 19295 19333 19338
subst 19293 19295 19274 19296 19339
refl 19289
law 19341
subst 19292 19288 19274 19340 19342
+ 19234 1
+ 421 19334
= 19344 19345
spec 19325 19216 19326
spec 19346 51 19347
subst 19273 19289 19275 19343 19348
subst 19273 19275 19265 19287 19349
refl 19269
law 19351
subst 19272 19268 19265 19350 19352
+ 19235 1
+ 5 19344
= 19354 19355
spec 22 19217 15947
spec 19356 51 19357
subst 19264 19269 19266 19353 19358
subst 19264 19266 19256 19267 19359
refl 19260
law 19361
subst 19263 19259 19256 19360 19362
+ 19236 1
+ 5 19354
= 19364 19365
spec 22 19218 15947
spec 19366 51 19367
subst 19255 19260 19257 19363 19368
subst 19255 19257 19247 19258 19369
refl 19251
law 19371
subst 19254 19250 19247 19370 19372
+ 19237 1
+ 5 19364
= 19374 19375
spec 22 19219 15947
spec 19376 51 19377
subst 19246 19251 19248 19373 19378
subst 19246 19248 19221 19249 19379
refl 19242
law 19381
subst 19245 19241 19221 19380 19382
+ 19238 1
+ 51 19374
= 19384 19385
spec 6247 19220 6248
spec 19386 51 19387
subst 19240 19242 19222 19383 19388
s 19221
= 1 19239
+ 19221 0
s 19392
+ 19238 0
s 19394
= 19395 193
add0 19221
law 19397
refl 19393
law 19399
subst 19396 19392 19221 19398 19400
addS 19221 0
law 19402
subst 19240 19393 19390 19401 19403
refl 19231
law 19405
subst 19391 19231 19390 19404 19406
= 19228 193
= 19227 1
+ 1 19206
+ 1 19410
+ 51 19411
* 313 19412
+ 5 421
+ 5 19414
+ 51 19415
* 6243 19416
= 19417 1
+ 1 19216
+ 19412 19419
+ 5 19233
+ 19416 19421
= 19422 1
+ 19411 19419
+ 51 19424
+ 19415 19421
+ 51 19426
= 19427 313
= 19426 1
+ 19410 19419
+ 1 19430
+ 19414 19421
+ 5 19432
= 19433 8
= 19432 1
+ 19206 19419
+ 1 19436
+ 421 19421
+ 5 19438
= 19439 8
+ 421 8
+ 5 19277
= 19441 19442
spec 19284 1 19285
spec 19443 19216 19444
refl 19437
law 19446
subst 19440 19436 19218 19445 19447
+ 19414 1
= 19449 19442
spec 22 19206 15947
spec 19450 19419 19451
subst 19435 19437 19219 19448 19452
refl 19431
law 19454
subst 19434 19430 19219 19453 19455
+ 19415 1
+ 5 19449
= 19457 19458
spec 22 19410 15947
spec 19459 19419 19460
subst 19429 19431 19220 19456 19461
refl 19425
law 19463
subst 19428 19424 19220 19462 19464
+ 19416 1
+ 51 19457
= 19466 19467
spec 6247 19411 6248
spec 19468 19419 19469
subst 19423 19425 19221 19465 19470
* 51 19412
* 1 19412
+ 19472 19473
* 51 19416
* 5 19416
+ 19475 19476
= 19477 1
+ 19412 19473
+ 19416 19476
= 19480 19466
= 19476 1
* 1 19411
+ 52 19483
* 5 19415
+ 5214 19485
= 19486 1
+ 1 19483
+ 5 19485
= 19489 8
= 19485 1
* 1 19410
+ 19206 19492
* 5 19414
+ 421 19494
= 19495 19277
* 5 8
+ 421 59
= 19497 19498
spec 73 1 16046
spec 19499 19206 19500
refl 19493
law 19502
subst 19496 19492 19215 19501 19503
spec 19499 19410 19500
subst 19491 19493 19216 19504 19505
refl 19488
law 19507
subst 19490 19483 19216 19506 19508
+ 1 19485
= 19486 19510
refl 19484
law 19512
subst 19511 52 1 3570 19513
subst 19487 19488 19419 19509 19514
spec 16060 19411 16061
subst 19482 19484 19419 19515 19516
refl 19479
law 19518
subst 19481 19473 19419 19517 19519
+ 1 19476
= 19477 19521
= 19475 1
* 51 19411
+ 18022 19524
* 51 19415
+ 18022 19526
= 19527 1
+ 51 19524
+ 51 19526
= 19530 313
= 19526 1
* 51 19410
+ 55 19533
* 51 19414
+ 244 19535
= 19536 1
+ 1 19533
+ 5 19535
= 19539 8
= 19535 1
* 51 19206
+ 55 19542
* 51 421
+ 244 19544
= 19545 1
+ 1 19542
+ 5 19544
= 19548 8
spec 56 19206 2537
refl 19547
law 19551
subst 19549 19542 19206 19550 19552
+ 1 19544
= 19545 19554
refl 19543
law 19556
subst 19555 55 1 3572 19557
subst 19546 19547 19410 19553 19558
spec 8459 1 8460
spec 8458 19206 19560
subst 19541 19543 19410 19559 19561
refl 19538
law 19563
subst 19540 19533 19410 19562 19564
+ 1 19535
= 19536 19566
refl 19534
law 19568
subst 19567 55 1 3572 19569
subst 19537 19538 19411 19565 19570
spec 8458 19410 19560
subst 19532 19534 19411 19571 19572
refl 19529
law 19574
subst 19531 19524 19411 19573 19575
+ 1 19526
= 19527 19577
refl 19525
law 19579
subst 19578 18022 51 18037 19580
subst 19528 19529 19412 19576 19581
spec 18044 19411 18045
subst 19523 19525 19412 19582 19583
refl 19474
law 19585
subst 19522 19472 19412 19584 19586
subst 19478 19479 19420 19520 19587
spec 6673 1 6674
spec 6672 19412 19589
subst 19418 19474 19420 19588 19590
subst 19418 19420 19221 19471 19591
* 313 19223
* 6243 19226
= 19594 6670
= 19226 1
* 313 313
* 6243 6243
= 19598 1
+ 313 19410
spec 6246 19410 18476
* 1 313
+ 18042 19602
* 51 6243
* 5 6243
+ 19604 19605
= 19606 1
+ 313 19602
+ 6243 19605
= 19609 6244
= 19605 1
+ 52 19206
+ 5214 421
+ 1 421
= 19613 19614
refl 19612
law 19616
subst 19615 52 1 3570 19617
spec 16060 1 16061
subst 19611 19612 19410 19618 19619
refl 19608
law 19621
subst 19610 19602 19410 19620 19622
+ 1 19605
= 19606 19624
= 19604 1
+ 18022 244
= 19627 1
+ 51 55
+ 51 244
= 19630 313
refl 19629
law 19632
subst 19631 55 1 3572 19633
+ 1 244
= 19627 19635
refl 18043
law 19637
subst 19636 18022 51 18037 19638
subst 19628 19629 313 19634 19639
spec 18044 1 18045
subst 19626 18043 313 19640 19641
refl 19603
law 19643
subst 19625 18042 313 19642 19644
subst 19607 19608 19600 19623 19645
spec 6672 313 19589
subst 19599 19603 19600 19646 19647
subst 19599 19600 19412 19601 19648
* 313 193
* 6243 6
= 19651 6670
refl 19650
law 19653
subst 19652 193 313 2985 19654
* 1 6
= 19226 19656
refl 19223
law 19658
subst 19657 193 313 2985 19659
subst 19596 19650 19597 19655 19660
subst 19596 19597 19412 19649 19661
refl 19593
law 19663
subst 19595 19223 19412 19662 19664
* 1 19226
= 19227 19666
refl 19224
law 19668
subst 19667 193 313 2985 19669
subst 19409 19593 19413 19665 19670
subst 19409 19413 19221 19592 19671
refl 19225
law 19673
subst 19408 19224 19221 19672 19674
subst 19230 19390 19231 19407 19675
subst 19230 19231 19222 19389 19676
subst 19229 19225 19222 19677 19674
+ 51 313
+ 51 19410
* 19679 19680
+ 51 6243
+ 51 19414
* 19682 19683
= 19684 1
+ 1 19419
+ 51 19686
+ 19680 19687
+ 5 19421
+ 51 19689
+ 19683 19690
= 19691 1
+ 19410 19687
+ 51 19693
+ 19414 19690
+ 51 19695
= 19696 313
= 19695 1
+ 19206 19687
+ 1 19699
+ 421 19690
+ 5 19701
= 19702 8
= 19701 1
+ 19206 19686
+ 51 19705
+ 421 19689
+ 51 19707
= 19708 313
= 19707 1
spec 19443 19419 19444
subst 19710 19437 19219 19448 19711
refl 19706
law 19713
subst 19709 19705 19219 19712 19714
spec 19279 19686 19286
subst 19704 19706 19247 19715 19716
refl 19700
law 19718
subst 19703 19699 19247 19717 19719
spec 19450 19687 19451
subst 19698 19700 19248 19720 19721
subst 19698 19248 19221 19249 19722
refl 19694
law 19724
subst 19697 19693 19221 19723 19725
+ 19683 1
+ 51 19449
= 19727 19728
spec 6247 19410 6248
spec 19729 19687 19730
subst 19692 19694 19222 19726 19731
* 51 19680
* 313 19680
+ 19733 19734
* 51 19683
* 6243 19683
+ 19736 19737
= 19738 1
+ 19680 19734
+ 19683 19737
= 19741 19727
= 19737 1
+ 1 19215
+ 19680 19744
+ 5 19232
+ 19683 19746
= 19747 1
+ 19410 19744
+ 51 19749
+ 19414 19746
+ 51 19751
= 19752 313
= 19751 1
+ 19206 19744
+ 1 19755
+ 421 19746
+ 5 19757
= 19758 8
spec 19443 19215 19444
refl 19756
law 19761
subst 19759 19755 19419 19760 19762
spec 19450 19744 19451
subst 19754 19756 19686 19763 19764
refl 19750
law 19766
subst 19753 19749 19686 19765 19767
spec 19729 19744 19730
subst 19748 19750 19687 19768 19769
* 1 19680
+ 19733 19771
* 5 19683
+ 19736 19773
= 19774 1
+ 19680 19771
+ 19683 19773
= 19777 19727
= 19773 1
+ 52 19492
+ 5214 19494
= 19781 1
+ 1 19492
+ 5 19494
= 19784 8
refl 19783
law 19786
subst 19785 19492 19215 19501 19787
+ 1 19494
= 19781 19789
refl 19780
law 19791
subst 19790 52 1 3570 19792
subst 19782 19783 19744 19788 19793
spec 16060 19410 16061
subst 19779 19780 19744 19794 19795
refl 19776
law 19797
subst 19778 19771 19744 19796 19798
+ 1 19773
= 19774 19800
= 19736 1
+ 18022 19533
+ 18022 19535
= 19804 1
+ 51 19533
+ 51 19535
= 19807 313
refl 19806
law 19809
subst 19808 19533 19410 19562 19810
= 19804 19566
refl 19803
law 19813
subst 19812 18022 51 18037 19814
subst 19805 19806 19680 19811 19815
spec 18044 19410 18045
subst 19802 19803 19680 19816 19817
refl 19772
law 19819
subst 19801 19733 19680 19818 19820
subst 19775 19776 19745 19799 19821
spec 6672 19680 19589
subst 19743 19772 19745 19822 19823
subst 19743 19745 19687 19770 19824
refl 19740
law 19826
subst 19742 19734 19687 19825 19827
+ 1 19737
= 19738 19829
refl 19735
law 19831
subst 19830 19733 19680 19818 19832
subst 19739 19740 19688 19828 19833
* 19682 1
+ 55 6670
= 19835 19836
spec 6673 313 6674
spec 19837 19680 19838
subst 19685 19735 19688 19834 19839
subst 19685 19688 19222 19732 19840
* 193 1
s 19842
* 19679 19843
* 19682 19212
= 19845 19835
= 19212 1
+ 19410 51
+ 19414 51
= 19849 1
+ 51 19206
+ 1 19851
spec 17383 19206 17385
+ 19206 51
+ 1 19854
+ 421 51
+ 5 19856
= 19857 8
= 19277 19614
spec 15 19206 2537
spec 19859 51 19860
refl 19855
law 19862
subst 19858 19854 19851 19861 19863
spec 19450 51 19451
subst 19850 19855 19852 19864 19865
subst 19850 19852 19680 19853 19866
s 19410
= 1 19849
+ 19410 0
s 19870
+ 19414 0
s 19872
= 19873 193
add0 19410
law 19875
refl 19871
law 19877
subst 19874 19870 19410 19876 19878
addS 19410 0
law 19880
subst 19850 19871 19868 19879 19881
refl 19848
law 19883
subst 19869 19848 19868 19882 19884
= 19212 193
= 19211 1
* 313 1
* 6243 5
= 19889 1
+ 55 19206
+ 244 421
= 19892 19614
refl 19891
law 19894
subst 19893 55 1 3572 19895
spec 6672 1 19589
subst 19890 19891 19410 19896 19897
= 19211 64
refl 19842
law 19900
subst 19899 193 313 2985 19901
subst 19887 19888 19410 19898 19902
refl 19843
law 19904
subst 19886 19842 19410 19903 19905
subst 19847 19868 19848 19885 19906
subst 19847 19848 19680 19867 19907
refl 19844
law 19909
subst 19846 19843 19680 19908 19910
* 1 19212
= 19213 19912
s 193
= 2728 1
+ 313 51
+ 6243 51
= 19917 1
+ 51 2964
+ 51 2149
= 19920 313
refl 19919
law 19922
subst 19921 2964 313 2966 19923
spec 6246 51 18476
subst 19918 19919 19679 19924 19925
s 313
= 1 19917
+ 313 0
s 19929
+ 6243 0
s 19931
= 19932 193
add0 313
law 19934
refl 19930
law 19936
subst 19933 19929 313 19935 19937
addS 313 0
law 19939
subst 19918 19930 19927 19938 19940
refl 19916
law 19942
subst 19928 19916 19927 19941 19943
= 2728 193
refl 19914
law 19946
subst 19945 193 313 2985 19947
subst 19915 19927 19916 19944 19948
subst 19915 19916 19679 19926 19949
* 19914 19843
refl 19951
law 19952
subst 19913 19914 19679 19950 19953
subst 19214 19844 19681 19911 19954
subst 19214 19681 19222 19841 19955
subst 19214 19222 19225 19678 19956
subst 19209 193 5 19210 19957
mp 19202 19203 19958
intro 19959
mp 19199 2537 19960
intro 19961
gen 19962
mp 196 19193 19963
intro 19964
dne 19965
intro 19966
gen 19967
mp 429 19191 19968
intro 19969
spec 198 1 2537
spec 10364 1 10365
mp 326 19972 2537
subst 4764 1 0 2537 4817
mp 10362 19973 19974
intro 19975
mp 192 19971 19976
intro 19977
gen 19978
mp 420 19970 19979
intro 19980
imp 407 89
all 19982
= 14656 17
imp 19984 89
all 19985
imp 19986 89
imp 19987 89
imp 691 19988
imp 19989 89
imp 19990 89
all 19991
imp 19992 89
* 193 5
spec 397 19994 2537
spec 19993 17 19995
imp 699 89
all 19997
imp 19998 89
spec 19997 1 2537
imp 14663 699
* 459 1
+ 20002 5
= 20003 590
imp 20004 89
all 20005
imp 20006 89
imp 20007 89
imp 12468 20008
imp 20009 89
imp 20010 12477
all 20011
= 400 597
imp 20013 89
all 20014
imp 20015 89
imp 20016 89
imp 268 20017
imp 20018 89
= 597 270
imp 20020 89
all 20021
imp 20022 89
imp 20023 89
imp 268 20024
imp 20025 89
imp 20019 20026
all 20027
all 20028
spec 411 112 2537
spec 20029 17 20030
spec 20012 5 20031
spec 20001 1 20032
mp 407 20033 2537
mp 277 20000 20034
intro 20035
mp 19999 2537 20036
intro 20037
gen 20038
mp 19983 19996 20039
intro 20040
dne 20041
gen 20042
gen 20043
gen 20044
mp 418 19981 20045
intro 20046
mp 406 2537 14802
intro 20048
dne 20049
mp 268 2537 20050
mp 404 2537 2537
intro 20052
intro 20053
mp 406 2537 20054
intro 20055
dne 20056
spec 542 1 2537
= 1 14815
subst 20059 400 127 2537 14823
subst 11230 400 270 14824 20060
mp 271 20058 20061
intro 20062
mp 544 2537 20063
intro 20064
gen 20065
mp 403 20057 20066
intro 20067
dne 20068
mp 274 20051 20069
intro 20070
intro 20071
gen 20072
gen 20073
gen 20074
gen 20075
mp 412 20047 20076
intro 20077
= 386 168
imp 20079 89
all 20080
imp 20081 89
imp 20082 89
imp 384 20083
imp 20084 89
imp 20085 89
all 20086
imp 20087 89
imp 396 20088
all 20089
= 7 168
imp 20091 89
all 20092
imp 20093 89
+ 979 5
= 20095 0
imp 20096 89
all 20097
imp 20098 89
imp 20099 89
imp 20094 20100
imp 20101 89
imp 20102 89
all 20103
imp 20104 89
ind 396
+ 58 0
= 20107 0
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
imp 317 20112
imp 20113 89
spec 20103 0 2537
mp 317 2537 18426
* 193 0
+ 20117 0
= 20118 0
spec 20109 0 2537
* 6 0
+ 20121 0
= 20122 1
mul0 193
law 20124
add0 20117
law 20126
subst 20123 20117 0 20125 20127
mp 20119 20120 20128
intro 20129
mp 20111 20116 20130
intro 20131
mp 20114 20115 20132
intro 20133
mp 20105 20106 20134
+ 646 5
= 20136 380
imp 20137 89
all 20138
imp 20139 89
imp 20140 89
imp 4807 20141
imp 20142 89
imp 20143 89
all 20144
imp 20145 89
mp 390 2537 2537
intro 20147
intro 20148
mp 392 2537 20149
intro 20150
dne 20151
+ 5350 5
= 20153 636
imp 20154 89
all 20155
imp 20156 89
imp 20157 89
imp 17625 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
= 6 380
imp 20164 89
= 2895 636
imp 20166 89
all 20167
imp 20168 89
+ 646 168
= 20170 380
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
imp 20169 20175
imp 20176 89
spec 20161 6 2537
imp 18456 89
= 3135 5
imp 20180 89
all 20181
imp 20182 89
imp 20179 20183
imp 9662 20184
spec 210 6 2537
spec 20185 380 20186
mp 14001 20187 2537
mp 20165 20188 2537
mp 20169 2537 20189
+ 385 6
= 20191 168
spec 20172 1 2537
+ 643 168
= 20194 1
s 386
s 14845
= 20197 193
refl 20196
law 20199
subst 20198 386 17 2537 20200
addS 385 5
law 20202
subst 20195 20196 168 20201 20203
mp 20192 20193 20204
intro 20205
mp 20174 20190 20206
intro 20207
mp 20177 20178 20208
intro 20209
mp 20163 2537 20210
intro 20211
+ 646 0
= 20213 380
imp 20214 89
all 20215
imp 20216 89
imp 20217 89
imp 11716 20218
imp 20219 89
spec 20161 0 2537
spec 317 112 2537
mp 11716 2537 20222
* 380 193
+ 20224 0
= 20225 168
spec 20215 193 2537
+ 15256 0
= 20228 1
+ 385 380
= 15101 1
+ 64 1
+ 64 168
= 20232 20233
= 1 636
= 1 168
refl 6
law 20237
subst 20236 6 380 2537 20238
refl 380
law 20240
subst 20235 380 6 20239 20241
+ 58 6
refl 20243
law 20244
subst 20234 6 380 20242 20245
subst 20231 20191 168 20204 20246
mulS 380 1
law 20248
add0 20224
law 20250
subst 20229 20224 20230 20249 20251
subst 20229 20230 168 20247 20252
mp 20226 20227 20253
intro 20254
mp 20217 20223 20255
intro 20256
mp 20220 20221 20257
intro 20258
mp 20163 2537 20259
intro 20260
mp 20165 20212 20261
intro 20262
dne 20263
mp 20163 2537 20264
intro 20265
gen 20266
mp 389 20152 20267
intro 20268
dne 20269
intro 20270
mp 392 2537 14992
intro 20272
dne 20273
mp 384 20271 20274
mp 20146 2537 20275
intro 20276
gen 20277
mp 395 2537 20278
intro 20279
dne 20280
intro 20281
gen 20282
mp 20090 20135 20283
gen 20284
mp 398 20078 20285
intro 20286
= 8 380
imp 20288 89
all 20289
imp 20290 89
imp 20291 365
imp 326 20292
all 20293
imp 20294 369
imp 20295 89
imp 20296 89
imp 326 20297
imp 20298 89
imp 20299 89
all 20300
imp 20301 89
imp 377 20302
all 20303
imp 2866 365
imp 326 20305
all 20306
imp 20307 200
imp 20308 89
imp 20309 89
imp 326 20310
imp 20311 89
imp 20312 89
all 20313
imp 20314 89
ind 377
= 59 168
imp 20317 89
all 20318
imp 20319 89
imp 2866 20320
imp 326 20321
all 20322
imp 102 89
imp 20323 20324
imp 20325 89
imp 20326 89
imp 317 20327
imp 20328 89
spec 20313 193 2537
spec 181 0 2537
imp 108 326
imp 322 20332
all 20333
spec 125 51 2537
spec 20334 1 20335
spec 20333 0 20336
mp 326 20337 2537
mp 2866 20338 2537
mp 2812 20331 20339
intro 20340
dne 20341
intro 20342
intro 20343
gen 20344
mp 20323 2537 20345
mp 102 20346 14638
intro 20347
mp 20326 20116 20348
intro 20349
mp 20329 20330 20350
intro 20351
mp 20315 20316 20352
= 8 636
imp 20354 89
all 20355
imp 20356 89
imp 20357 365
imp 326 20358
all 20359
imp 710 89
imp 20360 20361
imp 20362 89
imp 20363 89
imp 326 20364
imp 20365 89
imp 20366 89
all 20367
imp 20368 89
* 5 168
= 313 20370
imp 20371 89
all 20372
imp 20373 89
* 17 380
= 59 20375
imp 20376 89
all 20377
imp 20378 89
imp 20291 20379
imp 326 20380
all 20381
= 113 20370
imp 20383 89
all 20384
imp 20385 89
imp 20386 89
imp 20382 20387
imp 20388 89
imp 20389 89
imp 20374 20390
imp 20391 89
spec 20367 19656 2537
spec 333 1 2537
spec 332 6 20394
mp 326 20395 2537
spec 317 5 2537
mp 2904 20396 20397
mp 20374 2537 20398
imp 20236 89
= 70 112
imp 20401 89
all 20402
imp 20403 89
= 70 148
imp 20405 89
all 20406
imp 20407 89
imp 20404 20408
spec 346 1 2537
spec 345 5 20410
spec 20409 168 20411
imp 445 494
imp 326 20413
spec 20414 1 2537
mp 326 20415 2537
spec 348 17 17748
spec 209 168 17746
mp 20291 20418 2537
mp 20400 20419 2537
mp 384 20417 20420
mp 361 20416 20421
mp 365 20412 20422
mp 20379 2537 20423
intro 20424
= 64 20370
spec 20377 5 2537
= 8576 20375
subst 4764 1 168 2537 4817
* 1 380
= 385 20430
spec 66 168 2537
spec 20431 5 20432
subst 20428 168 1 20429 20433
mp 20426 20427 20434
intro 20435
mp 20379 2537 20436
intro 20437
mp 20400 20425 20438
intro 20439
dne 20440
intro 20441
intro 20442
gen 20443
mp 20382 2537 20444
= 8 20370
imp 20446 89
all 20447
imp 20448 89
spec 13791 1 13792
spec 15486 19656 20450
mp 121 20451 2537
spec 356 1 2537
spec 355 6 20453
mp 2904 20454 20397
mp 20449 20452 20455
mp 20386 20445 20456
intro 20457
mp 20389 20399 20458
intro 20459
mp 20392 20393 20460
intro 20461
intro 20462
mp 121 2537 2537
intro 20464
intro 20465
mp 370 2537 20466
intro 20467
dne 20468
mp 121 20463 20469
intro 20470
mp 368 2537 2537
intro 20472
intro 20473
mp 370 2537 20474
intro 20475
dne 20476
mp 368 20471 20477
intro 20478
mp 371 2537 2537
intro 20480
intro 20481
mp 373 2537 20482
intro 20483
dne 20484
mp 371 20479 20485
intro 20486
mp 373 2537 13962
intro 20488
dne 20489
mp 326 20487 20490
intro 20491
mp 374 20492 2537
mp 20369 2537 20493
intro 20494
gen 20495
mp 376 2537 20496
intro 20497
dne 20498
intro 20499
gen 20500
mp 20304 20353 20501
gen 20502
mp 379 20287 20503
intro 20504
+ 16000 1
= 20506 69
imp 20507 89
all 20508
imp 20509 89
= 25 16000
imp 20511 89
all 20512
imp 20513 89
= 113 16768
imp 20515 89
all 20516
imp 20517 89
+ 16768 1
= 20519 5
imp 20520 89
all 20521
imp 20522 89
imp 20523 121
imp 20518 20524
spec 15487 5214 15488
spec 20525 59 20526
= 5 5214
imp 4604 121
spec 110 5 2537
spec 20529 5214 20530
= 1 16000
refl 5214
law 20533
subst 20532 5214 5 16018 20534
mp 20528 20531 20535
mp 20514 20527 20536
= 20519 148
imp 20538 89
all 20539
imp 20540 89
imp 326 20541
imp 4503 20542
= 147 16779
imp 20544 89
all 20545
imp 20546 89
imp 108 20547
imp 4559 20548
all 20549
= 3721 112
imp 20551 89
all 20552
imp 20553 89
+ 6615 1
= 20555 148
imp 20556 89
all 20557
imp 20558 89
imp 108 20559
imp 20554 20560
all 20561
all 20562
spec 157 5 2537
spec 20563 5 20564
spec 20550 51 20565
spec 20543 1 20566
mp 4989 20567 13995
mp 326 20568 2537
mp 20510 20537 20569
intro 20570
gen 20571
gen 20572
mp 357 20505 20573
intro 20574
+ 2142 1
= 20576 2149
imp 20577 89
all 20578
imp 20579 89
= 6746 18
imp 20581 89
all 20582
imp 20583 89
imp 20584 15484
all 20585
spec 166 5 2537
spec 20586 1 20587
spec 164 51 20588
= 169 2149
imp 20590 89
all 20591
imp 20592 89
= 20576 168
imp 20594 89
all 20595
imp 20596 89
+ 2247 1
= 20598 380
imp 20599 89
all 20600
imp 20601 89
= 20598 5
imp 20603 89
all 20604
imp 20605 89
imp 9662 20606
imp 20602 20607
+ 2346 1
= 20609 17
imp 20610 89
all 20611
imp 20612 89
= 20609 5
imp 20614 89
all 20615
imp 20616 89
imp 108 20617
imp 20613 20618
all 20619
spec 125 2149 2537
spec 20620 6 20621
spec 20608 2964 20622
= 2149 6
imp 18459 20606
spec 110 2149 2537
spec 20625 6 20626
subst 20236 6 6243 18469 20238
subst 18459 6243 6 20628 18457
mp 20624 20627 20629
mp 20597 20623 20630
= 7 2149
imp 20632 89
all 20633
imp 20634 89
= 740 168
imp 20636 89
all 20637
imp 20638 89
imp 186 9662
imp 20639 20640
spec 9667 193 9668
spec 20641 2964 20642
mp 173 20643 2537
= 193 2964
imp 2963 186
spec 110 193 2537
spec 20646 2964 20647
subst 2967 2964 313 2966 2983
subst 2963 313 2964 20649 2985
mp 20645 20648 20650
mp 20635 20644 20651
mp 20593 20631 20652
mp 20580 20589 20653
intro 20654
gen 20655
gen 20656
mp 350 20575 20657
intro 20658
= 8281 430
imp 20660 89
all 20661
imp 20662 89
* 112 64
= 20664 69
spec 20661 64 2537
* 127 8478
= 20667 1
* 335 5
* 16779 17
= 20670 8576
refl 20669
law 20672
subst 20671 335 17 2537 20673
= 1 20670
spec 8266 1 8267
spec 16814 5 20676
subst 20675 20669 20664 20677 20673
subst 20668 20669 69 20674 20678
mp 20665 20666 20679
intro 20680
mp 20663 2537 20681
intro 20682
gen 20683
mp 338 2537 20684
intro 20685
dne 20686
intro 20687
gen 20688
gen 20689
gen 20690
mp 347 20659 20691
intro 20692
+ 18022 1
= 20694 69
imp 20695 89
all 20696
imp 20697 89
= 313 18022
imp 20699 89
all 20700
imp 20701 89
= 20694 5
imp 20703 89
all 20704
imp 20705 89
imp 20706 326
imp 20702 20707
spec 20334 18022 20335
spec 20708 59 20709
= 51 18022
= 51 1
imp 20712 326
spec 110 51 2537
spec 20713 18022 20714
= 1 18022
refl 18022
law 20717
subst 20716 18022 51 18037 20718
mp 20711 20715 20719
mp 20702 20710 20720
= 20694 148
imp 20722 89
all 20723
imp 20724 89
imp 326 20725
imp 571 20726
= 15544 16779
imp 20728 89
all 20729
imp 20730 89
imp 108 20731
imp 441 20732
all 20733
spec 15559 5 15560
spec 20734 51 20735
spec 20727 1 20736
mp 322 20737 2537
mp 326 20738 2537
mp 20698 20721 20739
intro 20740
intro 20741
gen 20742
gen 20743
mp 334 20693 20744
intro 20745
imp 97 317
spec 175 0 2537
spec 20747 1 20748
mp 97 20749 17524
gen 20750
mp 318 20746 20751
intro 20752
= 51 251
imp 20754 89
all 20755
imp 20756 89
imp 20757 89
imp 249 20758
imp 20759 89
= 51 270
imp 20761 89
all 20762
imp 20763 89
imp 20764 89
imp 268 20765
imp 20766 89
= 51 289
imp 20768 89
all 20769
imp 20770 89
imp 20771 89
imp 287 20772
imp 20773 89
imp 20767 20774
imp 262 20775
all 20776
all 20777
imp 20760 89
imp 20778 20779
imp 20780 89
imp 20781 89
imp 20760 20782
imp 20783 89
imp 20784 89
all 20785
imp 20786 89
spec 310 51 2537
s 18022
= 243 20789
imp 20790 89
all 20791
imp 20792 89
* 1 20789
+ 20794 51
= 51 20795
imp 20796 89
all 20797
imp 20798 89
imp 20799 89
imp 20793 20800
imp 20801 89
* 168 51
s 20803
= 7 20804
imp 20805 89
all 20806
imp 20807 89
* 1 20804
+ 20809 5
= 51 20810
imp 20811 89
all 20812
imp 20813 89
imp 20814 89
imp 20808 20815
imp 20816 89
* 281 51
s 20818
= 280 20819
imp 20820 89
all 20821
imp 20822 89
* 1 20819
+ 20824 278
= 51 20825
imp 20826 89
all 20827
imp 20828 89
imp 20829 89
imp 20823 20830
imp 20831 89
imp 20817 20832
imp 262 20833
all 20834
all 20835
imp 20802 89
imp 20836 20837
imp 20838 89
imp 20839 89
imp 20802 20840
imp 20841 89
spec 20785 51 2537
+ 242 0
= 20844 20789
spec 20791 0 2537
= 20844 1
+ 51 51
= 1 20789
= 20789 1
= 1 20848
= 20848 1
+ 51 0
s 20853
= 20854 193
refl 20854
law 20856
subst 20855 20853 51 4820 20857
addS 51 0
law 20859
subst 20852 20854 242 20858 20860
refl 20848
law 20862
subst 20851 20848 242 20861 20863
= 20789 193
refl 20789
law 20866
subst 20865 18022 51 18037 20867
subst 20850 242 20848 20864 20868
subst 20849 20789 20848 20869 20867
+ 20848 0
add0 20848
law 20872
= 20844 2969
refl 20844
law 20875
subst 20874 242 20848 20864 20876
subst 20847 20871 20848 20873 20877
subst 20847 20848 20789 20870 20878
mp 20845 20846 20879
intro 20880
mp 20793 2537 20881
* 0 20789
+ 20883 51
= 51 20884
spec 20797 0 2537
= 1 20884
= 20884 1
+ 0 51
spec 3 51 2537
= 20884 2964
= 20883 1
* 0 20848
spec 49 20848 2537
= 20883 48
refl 20883
law 20896
subst 20895 20789 20848 20869 20897
subst 20892 20893 0 20894 20898
refl 20884
law 20900
subst 20891 20883 0 20899 20901
subst 20888 20889 51 20890 20902
subst 20887 20884 51 20903 20901
mp 20885 20886 20904
intro 20905
mp 20799 20882 20906
intro 20907
mp 20802 2537 20908
mp 20836 2537 14044
mp 20802 20910 20908
intro 20911
mp 20839 20909 20912
intro 20913
mp 20842 20843 20914
intro 20915
mp 20787 20788 20916
intro 20917
mp 312 20753 20918
intro 20919
mp 186 2537 15336
intro 20921
dne 20922
intro 20923
gen 20924
gen 20925
mp 241 20920 20926
intro 20927
imp 4764 89
spec 209 5 17746
imp 369 361
spec 206 5 2537
spec 20931 1 20932
mp 200 20933 2537
mp 204 20930 20934
spec 20529 1 20530
subst 4764 1 5 2537 4817
mp 104 20936 20937
mp 108 2537 20938
intro 20939
mp 20929 20935 20940
intro 20941
gen 20942
gen 20943
mp 237 20928 20944
intro 20945
imp 117 89
= 221 220
* 112 193
= 220 20949
imp 20950 3590
imp 1311 20951
= 20949 221
= 112 5
imp 20953 20954
imp 15484 20955
all 20956
spec 226 5 2537
spec 20957 17 20958
spec 20952 1 20959
imp 20361 445
spec 206 17 2537
spec 20961 5 20962
mp 20947 20963 2537
mp 457 20960 20964
* 112 6
= 1 20966
refl 220
law 20968
subst 20967 220 221 2537 20969
mp 20948 20965 20970
subst 4494 5 17 20971 4762
mp 37 2537 20972
intro 20973
= 20949 220
imp 20975 3588
imp 132 20976
* 127 193
= 20978 221
= 127 5
imp 20979 20980
imp 13788 20981
all 20982
spec 226 17 2537
spec 20983 5 20984
spec 20977 1 20985
mp 117 20986 2537
mp 222 20987 2537
mp 37 2537 20988
intro 20989
mp 20947 20974 20990
intro 20991
dne 20992
intro 20993
gen 20994
gen 20995
gen 20996
mp 230 20946 20997
intro 20998
= 19656 0
= 127 128
= 1 5083
refl 5026
law 21003
subst 21002 5026 112 16918 21004
subst 21001 0 1 19974 21005
subst 10415 113 17 2537 21006
intro 21007
= 20232 0
= 8565 0
imp 21010 191
spec 218 64 2537
spec 21011 1 21012
+ 8478 5
= 21014 1
= 1 20370
mulS 1 5
law 21017
refl 19656
law 21019
subst 21016 19656 20232 21018 21020
subst 21015 19656 0 2537 21021
mp 21009 21013 21022
mp 191 21008 21023
intro 21024
+ 20966 19656
+ 20966 0
= 21026 21027
+ 1 20370
= 21029 2969
= 20370 0
imp 21030 21031
+ 1 20375
= 21033 13
= 20375 5
imp 21034 21035
all 21036
spec 46 19656 2537
spec 21037 0 21038
spec 21032 20966 21039
* 127 168
+ 21041 20370
= 21042 1
* 113 6
* 6745 168
= 21045 1
* 17 6
* 112 168
= 21048 1
+ 21041 0
= 1 21050
add0 20966
law 21052
refl 21027
law 21054
subst 21051 21027 20966 21053 21055
= 1 21041
refl 20966
law 21058
subst 21057 20966 21047 2537 21059
subst 21049 20966 21027 21056 21060
* 1 168
= 21045 21062
refl 21044
law 21064
subst 21063 113 17 2537 21065
subst 21046 21047 21027 21061 21066
+ 7766 112
+ 64 21068
+ 1 21069
= 1 21045
* 13798 6243
+ 5 127
* 21073 18441
= 21074 1
+ 1 64
+ 21076 21068
+ 18690 1
+ 5 8565
= 21078 21079
spec 22 64 15947
spec 21080 21068 21081
* 1 6243
* 112 6243
+ 21083 21084
* 5 18441
* 127 18441
+ 21086 21087
= 21088 1
+ 21076 21084
+ 18690 21087
= 21091 21078
= 21087 1
+ 112 7766
spec 16371 7766 16372
+ 16768 148
* 127 51
+ 21097 146
= 21098 1
+ 112 148
+ 127 146
= 21101 128
refl 21100
law 21103
subst 21102 148 7766 17288 21104
= 21098 19000
spec 53 112 2537
refl 21096
law 21108
subst 21106 16768 112 21107 21109
subst 21099 21100 21094 21105 21110
* 127 313
+ 21097 8281
= 21112 21113
spec 18768 51 18769
spec 21114 5 21115
subst 21093 21096 21094 21111 21116
subst 21093 21094 21068 21095 21117
refl 21090
law 21119
subst 21092 21084 21068 21118 21120
+ 1 21087
= 21088 21122
= 21086 1
+ 52 64
+ 5214 8478
+ 1 8478
= 21126 21127
refl 21125
law 21129
subst 21128 52 1 3570 21130
spec 16060 5 16061
subst 21124 21125 21076 21131 21132
refl 21085
law 21134
subst 21123 21083 21076 21133 21135
subst 21089 21090 21077 21121 21136
* 21073 1
+ 59 8281
= 21138 21139
spec 79 112 16071
spec 21140 6243 21141
subst 21075 21085 21077 21137 21142
subst 21075 21077 21070 21082 21143
* 13798 6
* 21073 168
= 21146 21138
refl 21145
law 21148
subst 21147 6 6243 18469 21149
spec 16371 1 16372
subst 21063 113 13798 21151 21065
subst 21046 21145 21072 21150 21152
subst 21046 21072 21070 21144 21153
subst 21071 21044 21070 21154 21065
+ 21068 21076
+ 7813 127
+ 21157 18690
= 21158 1
+ 64 112
+ 1 21160
+ 7766 21161
+ 8478 127
+ 5 21163
+ 7813 21164
= 21165 1
+ 7766 21160
+ 1 21167
+ 7813 21163
+ 5 21169
= 21170 8
+ 7813 8565
+ 8478 17900
= 21172 21173
spec 18892 64 18893
spec 21174 112 21175
refl 21168
law 21177
subst 21171 21167 21069 21176 21178
spec 18892 1 18893
spec 17902 21160 21180
subst 21166 21168 21070 21179 21181
+ 112 21076
+ 7766 21183
+ 127 18690
+ 7813 21185
= 21186 17900
= 21185 1
+ 112 64
+ 1 21189
+ 127 8478
+ 5 21191
= 21192 8
spec 16371 64 16372
refl 21190
law 21195
subst 21193 21189 21160 21194 21196
spec 16392 64 16393
subst 21188 21190 21161 21197 21198
refl 21184
law 21200
subst 21187 21183 21161 21199 21201
+ 21157 1
+ 7813 128
= 21203 21204
+ 7768 5
+ 21206 1
= 21207 18888
all 21208
spec 23 7766 2537
spec 21209 112 21210
spec 21205 21076 21211
subst 21159 21184 21162 21202 21212
subst 21159 21162 21070 21182 21213
+ 21068 19656
+ 21157 20370
= 21216 21203
= 20370 1
= 20370 59
subst 21219 6 6243 18469 21020
subst 21218 21083 21076 21133 21220
refl 21215
law 21222
subst 21217 19656 21076 21221 21223
= 21042 21029
= 21041 1
= 21041 8281
subst 21227 6 6243 18469 21059
subst 21226 21084 21068 21118 21228
refl 21026
law 21230
subst 21225 20966 21068 21229 21231
subst 21043 21215 21156 21224 21232
subst 21043 21156 21070 21214 21233
subst 21043 21070 21044 21155 21234
subst 21043 21044 21027 21067 21235
mp 21028 21040 21236
mp 21000 21025 21237
mp 3588 2537 21238
intro 21239
gen 21240
mp 116 2537 21241
intro 21242
dne 21243
intro 21244
intro 21245
gen 21246
gen 21247
gen 21248
mp 227 20999 21249
intro 21250
+ 5 193
= 21252 0
imp 21253 2734
imp 217 21254
all 21255
= 2969 0
imp 21257 1484
ind 217
mp 21258 21259 9656
= 9 0
nz 8
law 21262
s 18
= 21264 1
+ 17 6
= 1 21266
addS 5 1
law 21268
refl 21252
law 21270
subst 21267 21252 9 21269 21271
subst 21265 21252 0 2537 21272
mp 21261 21263 21273
intro 21274
dne 21275
intro 21276
intro 21277
gen 21278
mp 21256 21260 21279
gen 21280
mp 219 21251 21281
intro 21282
spec 12956 1 12957
mp 108 21284 2537
mp 187 21285 2537
mp 186 9670 21286
mp 204 21287 2537
mp 4984 9658 21288
intro 21289
dne 21290
intro 21291
intro 21292
gen 21293
gen 21294
mp 215 21283 21295
intro 21296
mp 192 19971 2537
spec 1303 1 2537
= 3713 1
= 1 133
refl 135
law 21302
subst 21301 135 17 2537 21303
subst 3616 17 135 21304 3618
= 3713 128
+ 51 13798
+ 112 193
+ 127 6
= 1 21309
= 21309 1
+ 112 313
+ 127 6243
= 21313 1
+ 51 113
+ 51 6745
= 21316 313
refl 21315
law 21318
subst 21317 113 13798 21151 21319
+ 127 313
+ 51 128
= 21321 21322
spec 16383 51 16384
spec 21323 1 21324
subst 21314 21315 21307 21320 21325
= 21309 128
refl 21308
law 21328
subst 21327 193 313 2985 21329
subst 21311 21312 21307 21326 21330
subst 21310 21308 21307 21331 21329
+ 2081 1
+ 3040 5
= 21334 1
+ 3040 1
= 21336 21322
spec 6247 112 6248
spec 21337 1 21338
subst 21335 21315 21307 21320 21339
= 3713 13
refl 740
law 21342
subst 21341 380 2081 16928 21343
subst 21300 21333 21307 21340 21344
subst 21300 21307 21308 21332 21345
subst 21306 193 5 19210 21346
subst 21300 135 17 21305 21347
mp 1264 21299 21348
intro 21349
mp 1305 2537 21350
intro 21351
gen 21352
mp 196 21298 21353
intro 21354
dne 21355
mp 1267 2537 21356
intro 21357
= 112 113
= 1 5026
refl 5018
law 21361
subst 21360 5018 17 18838 21362
subst 21359 0 1 19974 21363
subst 3592 25 5 2537 21364
mp 37 2537 21365
intro 21366
dne 21367
mp 1267 2537 21368
intro 21369
mp 192 21358 21370
intro 21371
dne 21372
mp 1267 2537 21373
intro 21374
gen 21375
mp 107 2537 21376
intro 21377
dne 21378
intro 21379
intro 21380
gen 21381
gen 21382
mp 211 21297 21383
intro 21384
= 8 168
imp 21386 89
all 21387
imp 21388 89
imp 238 21389
all 21390
imp 206 21391
all 21392
imp 97 89
imp 21394 2866
all 21395
ind 206
mp 97 2537 17524
intro 21398
dne 21399
intro 21400
gen 21401
mp 21396 21397 21402
= 25 380
imp 21404 89
all 21405
imp 21406 89
spec 175 1 2537
spec 174 17 21408
spec 20961 1 2537
= 637 6
imp 21411 89
all 21412
imp 21413 89
imp 710 21414
spec 175 17 2537
spec 21415 1 21416
mp 121 21417 2537
subst 3597 193 5 19210 21418
mp 1267 2537 21419
intro 21420
mp 369 21410 21421
mp 361 21409 21422
subst 20357 193 5 19210 21423
mp 21407 2537 21424
intro 21425
gen 21426
mp 196 21298 21427
intro 21428
dne 21429
mp 21389 2537 21430
intro 21431
spec 97 6 2537
subst 20291 0 1 19974 21433
mp 21389 2537 21434
intro 21435
mp 192 21432 21436
intro 21437
dne 21438
intro 21439
gen 21440
intro 21441
gen 21442
mp 21393 21403 21443
mp 207 21385 21444
intro 21445
imp 2734 89
= 6 193
imp 21448 89
all 21449
imp 21450 89
imp 21447 21451
imp 198 21452
all 21453
imp 1484 89
= 0 193
imp 21456 89
all 21457
imp 21458 89
imp 21455 21459
ind 198
mp 1484 2537 9655
intro 21462
dne 21463
intro 21464
mp 21460 21461 21465
= 193 193
spec 21449 1 2537
mp 21467 21468 2987
intro 21469
intro 21470
intro 21471
gen 21472
mp 21454 21466 21473
mp 199 21446 21474
intro 21475
spec 110 1 2537
spec 109 5 21477
subst 4494 5 1 2537 4762
mp 4764 21478 21479
mp 204 9671 21480
mp 4984 9658 21481
intro 21482
intro 21483
gen 21484
gen 21485
mp 190 21476 21486
intro 21487
nz 1
law 21489
= 21252 2971
+ 1 6
= 21492 2969
= 6 0
imp 21493 21494
+ 1 168
= 21496 13
= 168 5
imp 21497 21498
all 21499
spec 46 193 2537
spec 21500 0 21501
spec 21495 5 21502
= 21266 1
= 1 5018
refl 2971
law 21506
subst 21505 2971 5 5209 21507
subst 18440 5 2971 21508 2537
+ 17 6243
= 21510 1
+ 17 313
= 21512 18450
spec 16226 51 16227
spec 21513 1 21514
subst 21511 6245 18437 18448 21515
= 21266 25
subst 21517 193 313 2985 21271
subst 21504 17382 18437 21516 21518
subst 21504 18437 7 18474 21519
subst 21504 7 2971 21509 21520
mp 21491 21503 21521
mp 2734 21490 21522
mp 89 2537 21523
intro 21524
gen 21525
mp 179 2537 21526
intro 21527
dne 21528
intro 21529
gen 21530
mp 182 21488 21531
intro 21532
spec 20637 1 2537
+ 380 5
= 21535 193
= 1 135
refl 25
law 21538
subst 21537 25 5 2537 21539
subst 4494 5 25 21540 4762
= 21535 1
+ 51 42
s 25
s 135
= 1 21545
= 21545 1
+ 42 51
+ 5 112
+ 21549 51
= 21550 1
+ 1 18441
spec 17383 17 17385
+ 1 2142
+ 5 2247
= 21555 8
refl 21554
law 21557
subst 21556 2142 18441 18833 21558
+ 21549 1
= 21560 16224
spec 22 17 15947
spec 21561 51 21562
subst 21551 21554 21552 21559 21563
subst 21551 21552 21543 21553 21564
s 42
= 1 21550
+ 42 0
s 21568
+ 21549 0
s 21570
= 21571 193
add0 42
law 21573
refl 21569
law 21575
subst 21572 21568 42 21574 21576
addS 42 0
law 21578
subst 21551 21569 21566 21577 21579
refl 21548
law 21581
subst 21567 21548 21566 21580 21582
= 21545 193
spec 13799 1 13800
refl 21544
law 21586
subst 21584 25 42 21585 21587
subst 21547 21566 21548 21583 21588
subst 21547 21548 21543 21565 21589
subst 21546 21544 21543 21590 21587
+ 2081 5
= 21592 1
+ 51 135
= 21594 313
refl 18450
law 21596
subst 21595 25 42 21585 21597
= 21333 21315
spec 6247 17 6248
spec 21599 1 21600
subst 21593 18450 21543 21598 21601
= 21535 13
refl 169
law 21604
subst 21603 168 18441 18848 21605
subst 21542 18449 21543 21602 21606
subst 21542 21543 21544 21591 21607
subst 21536 25 5 21541 21608
mp 170 21534 21609
intro 21610
mp 20639 2537 21611
intro 21612
gen 21613
mp 107 2537 21614
intro 21615
dne 21616
intro 21617
gen 21618
gen 21619
mp 176 21533 21620
intro 21621
spec 130 1 2537
+ 113 5
= 21624 18
= 6746 113
= 6745 112
imp 21626 21627
= 13494 8
= 13493 5
imp 21629 21630
all 21631
spec 40 113 2537
spec 21632 17 21633
spec 21628 5 21634
+ 6745 17
= 21636 1
+ 1 21549
+ 133 5
= 1 21639
= 21639 1
+ 17 127
+ 21642 5
= 21643 1
+ 5 13798
spec 32 112 16242
+ 17 6745
= 21647 25
refl 16224
law 21649
subst 21648 113 13798 21151 21650
+ 21642 1
+ 17 128
= 21652 21653
spec 15906 112 15907
spec 21654 1 21655
subst 21644 16224 21645 21651 21656
subst 21644 21645 21638 21646 21657
= 21639 13
spec 16371 5 16372
refl 159
law 21661
subst 21659 135 21549 21660 21662
subst 21641 21560 21638 21658 21663
subst 21640 159 21638 21664 21662
+ 13798 5
+ 21073 17
= 21667 1
+ 1 135
+ 5 133
= 21670 8
refl 21669
law 21672
subst 21671 135 21549 21660 21673
+ 21073 1
= 21675 16391
spec 22 112 15947
spec 21676 5 21677
subst 21668 21669 21638 21674 21678
= 21636 42
refl 21624
law 21681
subst 21680 113 13798 21151 21682
subst 21637 21666 21638 21679 21683
subst 21637 21638 159 21665 21684
subst 21637 159 18 2537 21685
mp 21625 21635 21686
mp 114 21623 21687
intro 21688
mp 132 2537 21689
intro 21690
gen 21691
mp 162 2537 21692
intro 21693
dne 21694
intro 21695
gen 21696
gen 21697
gen 21698
mp 167 21622 21699
intro 21700
+ 8270 1
= 21702 146
imp 21703 89
all 21704
imp 21705 89
+ 8272 1
= 21707 8270
imp 21708 89
all 21709
imp 21710 89
+ 7766 8281
+ 8270 21712
= 21713 146
spec 21709 21712 2537
+ 7813 64
+ 8272 21716
= 21717 6693
= 1 15804
refl 553
law 21720
subst 21719 553 127 2537 21721
subst 11181 127 553 21722 11320
* 15804 5
+ 7813 21724
+ 8272 21725
* 15804 1
= 21726 21727
= 1 6745
refl 113
law 21730
subst 21729 113 17 2537 21731
subst 3616 17 113 21732 3618
= 21726 1
+ 7766 7768
+ 8331 21735
+ 64 21736
* 553 113
* 15804 6745
= 1 21739
= 21739 1
+ 5 446
* 21742 13798
+ 17 590
* 21744 21073
= 21745 1
+ 64 7766
+ 8331 7768
+ 21747 21748
+ 8478 7813
+ 8333 7785
+ 21750 21751
= 21752 1
+ 7766 21748
+ 64 21754
+ 7813 21751
+ 8478 21756
= 21757 8565
+ 7813 15878
+ 8333 17900
= 21759 21760
spec 18892 8331 18893
spec 21761 7768 21762
refl 21755
law 21764
subst 21758 21754 21736 21763 21765
+ 21750 1
= 21767 21173
spec 9492 7766 9493
spec 21768 21748 21769
subst 21753 21755 21737 21766 21770
* 5 13798
* 446 13798
+ 21772 21773
* 17 21073
* 590 21073
+ 21775 21776
= 21777 1
+ 21747 21773
+ 21750 21776
= 21780 21767
= 21776 1
+ 8340 8270
+ 8342 8272
= 21784 1
+ 8331 8270
+ 8333 8272
= 21787 15878
refl 21786
law 21789
subst 21788 8270 7768 8275 21790
+ 1 8272
= 21784 21792
refl 21783
law 21794
subst 21793 8340 8331 8346 21795
subst 21785 21786 21748 21791 21796
* 590 8
+ 8342 6637
= 21798 21799
spec 8421 1 8422
spec 21800 112 21801
subst 21782 21783 21748 21797 21802
refl 21779
law 21804
subst 21781 21773 21748 21803 21805
+ 1 21776
= 21777 21807
= 21775 1
+ 59 7766
+ 69 7813
= 21811 18712
refl 21810
law 21813
subst 21812 59 64 8579 21814
spec 72 112 9014
subst 21809 21810 21747 21815 21816
refl 21774
law 21818
subst 21808 21772 21747 21817 21819
subst 21778 21779 21749 21806 21820
* 21744 1
+ 70 6637
= 21822 21823
spec 8613 446 8614
spec 21824 13798 21825
subst 21746 21774 21749 21821 21826
subst 21746 21749 21737 21771 21827
* 21742 113
* 21744 6745
= 21830 21822
refl 21829
law 21832
subst 21831 113 13798 21151 21833
* 1 6745
= 21739 21835
spec 6348 5 6349
refl 21738
law 21838
subst 21836 553 21742 21837 21839
subst 21741 21829 21743 21834 21840
subst 21741 21743 21737 21828 21841
subst 21740 21738 21737 21842 21839
+ 8331 7766
+ 64 21844
+ 7768 21845
+ 8333 7813
+ 8478 21847
+ 7785 21848
= 21849 1
+ 7768 21844
+ 64 21851
+ 7785 21847
+ 8478 21853
= 21854 8565
= 21853 1
+ 7768 7766
+ 8331 21857
+ 7785 7813
+ 8333 21859
= 21860 15878
+ 7785 1
+ 1 7785
= 21862 21863
spec 15 7768 2537
spec 21864 7766 21865
refl 21858
law 21867
subst 21861 21857 21735 21866 21868
+ 7785 15878
+ 8333 21862
= 21870 21871
+ 7807 8
+ 7807 1
+ 5 21874
= 21873 21875
all 21876
spec 34 7768 2537
spec 21877 8331 21878
spec 21872 7766 21879
subst 21856 21858 21736 21869 21880
refl 21852
law 21882
subst 21855 21851 21736 21881 21883
+ 7785 8565
+ 8478 21862
= 21885 21886
spec 21877 64 21878
spec 21887 21844 21888
subst 21850 21852 21737 21884 21889
* 553 1
+ 7766 21891
+ 7768 21892
+ 7785 21725
= 21894 21862
= 21725 1
+ 64 8331
+ 7766 21897
+ 8478 8333
+ 7813 21899
= 21900 1
+ 7766 8331
+ 64 21902
+ 7813 8333
+ 8478 21904
= 21905 8565
spec 18713 8331 18714
refl 21903
law 21908
subst 21906 21902 21844 21907 21909
spec 21174 8331 21175
subst 21901 21903 21845 21910 21911
= 21725 17900
= 21724 1
* 21742 1
* 21744 5
= 21916 1
+ 59 8340
+ 69 8342
= 21919 1
+ 64 8340
+ 8478 8342
= 21922 8565
refl 21921
law 21924
subst 21923 8340 8331 8346 21925
= 21919 9028
refl 21918
law 21928
subst 21927 59 64 8579 21929
subst 21920 21921 21897 21926 21930
spec 21824 1 21825
subst 21917 21918 21897 21931 21932
= 21724 64
refl 21891
law 21935
subst 21934 553 21742 21837 21936
subst 21914 21915 21897 21933 21937
refl 21892
law 21939
subst 21913 21891 21897 21938 21940
subst 21896 21898 21845 21912 21941
refl 21893
law 21943
subst 21895 21892 21845 21942 21944
+ 1 21725
= 21726 21946
+ 8270 21892
refl 21948
law 21949
subst 21947 8270 7768 8275 21950
subst 21734 21893 21846 21945 21951
subst 21734 21846 21737 21890 21952
subst 21734 21737 21738 21843 21953
subst 21728 113 17 21733 21954
subst 21718 553 127 21723 21955
mp 21714 21715 21956
intro 21957
mp 21711 2537 21958
intro 21959
gen 21960
mp 116 2537 21961
intro 21962
dne 21963
mp 21706 2537 21964
intro 21965
gen 21966
mp 131 2537 21967
intro 21968
dne 21969
intro 21970
intro 21971
gen 21972
gen 21973
gen 21974
gen 21975
mp 158 21701 21976
intro 21977
+ 1177 1
= 21979 133
imp 21980 89
all 21981
imp 21982 89
+ 10294 1
= 21984 1177
imp 21985 89
all 21986
imp 21987 89
+ 1177 8
= 21989 133
spec 21986 8 2537
+ 10294 18
= 21992 13798
+ 15804 1
= 21992 21994
= 21992 1
+ 112 446
+ 5 21997
+ 1 21998
+ 553 113
+ 15804 6745
= 1 22001
= 22001 1
+ 21742 13798
+ 21744 21073
= 22005 1
+ 1 21997
+ 5 22007
spec 32 21997 16242
+ 446 13798
+ 5 22010
+ 590 21073
+ 17 22012
= 22013 25
= 22012 1
+ 1 1177
+ 5 10294
= 22017 8
spec 6348 112 6349
refl 22016
law 22020
subst 22018 1177 21997 22019 22021
+ 590 8
+ 5 1030
= 22023 22024
spec 6211 1 6212
spec 22025 112 22026
subst 22015 22016 22007 22022 22027
refl 22011
law 22029
subst 22014 22010 22007 22028 22030
+ 21744 1
+ 17 1030
= 22032 22033
spec 15906 446 15907
spec 22034 13798 22035
subst 22006 22011 22008 22031 22036
subst 22006 22008 21999 22009 22037
+ 21742 113
+ 21744 6745
= 22040 22032
refl 22039
law 22042
subst 22041 113 13798 21151 22043
+ 1 6745
= 22001 22045
refl 22000
law 22047
subst 22046 553 21742 21837 22048
subst 22003 22039 22004 22044 22049
subst 22003 22004 21999 22038 22050
subst 22002 22000 21999 22051 22048
+ 21997 13
+ 127 590
+ 22054 15956
= 22055 1
+ 1 21742
+ 112 22057
+ 5 21744
+ 127 22059
= 22060 1
+ 112 21742
+ 1 22062
+ 127 21744
+ 5 22064
= 22065 8
+ 127 25
= 22067 21653
spec 16383 5 16384
spec 22068 446 22069
refl 22063
law 22071
subst 22066 22062 21998 22070 22072
spec 16392 21742 16393
subst 22061 22063 21999 22073 22074
+ 446 13
+ 112 22076
+ 590 15956
+ 127 22078
= 22079 128
= 22078 1
+ 1 553
+ 5 15804
= 22083 8
refl 22082
law 22085
subst 22084 553 21742 21837 22086
spec 22025 5 22026
subst 22081 22082 22057 22087 22088
refl 22077
law 22090
subst 22080 22076 22057 22089 22091
+ 22054 1
+ 127 1030
= 22093 22094
+ 553 1
= 22096 16380
all 22097
spec 23 112 2537
spec 22098 446 22099
spec 22095 13 22100
subst 22056 22077 22058 22092 22101
subst 22056 22058 21999 22075 22102
+ 21997 8
+ 22054 18
= 22105 22093
refl 22104
law 22107
subst 22106 8 13 16184 22108
+ 1 18
= 21992 22110
refl 21989
law 22112
subst 22111 1177 21997 22019 22113
subst 21996 22104 22053 22109 22114
subst 21996 22053 21999 22103 22115
subst 21996 21999 22000 22052 22116
subst 21995 113 17 21733 22117
subst 21993 553 127 21723 22118
mp 21990 21991 22119
intro 22120
mp 21988 2537 22121
intro 22122
gen 22123
mp 116 2537 22124
intro 22125
dne 22126
mp 21983 2537 22127
intro 22128
gen 22129
mp 131 2537 22130
intro 22131
dne 22132
intro 22133
intro 22134
gen 22135
gen 22136
gen 22137
gen 22138
mp 145 21978 22139
intro 22140
= 6747 17
spec 20552 8 2537
+ 446 18
= 22144 1
= 22144 13
= 1 13493
subst 22147 6745 112 2537 13622
subst 4808 112 6745 22148 4810
+ 1 21073
+ 13493 5
= 1 22151
= 22151 1
+ 13795 5
= 22154 1
+ 5 11296
spec 32 127 16242
+ 17 553
= 22158 25
spec 9472 1 9473
refl 16391
law 22161
subst 22159 128 11296 22160 22162
+ 13795 1
+ 17 3721
= 22164 22165
spec 15906 127 15907
spec 22166 1 22167
subst 22155 16391 22156 22163 22168
subst 22155 22156 22150 22157 22169
= 22151 13
spec 9472 5 9473
refl 6746
law 22173
subst 22171 6745 21073 22172 22174
subst 22153 21675 22150 22170 22175
subst 22152 6746 22150 22176 22174
+ 127 13
+ 446 15956
= 22179 1
+ 5 13493
= 22181 8
refl 22045
law 22183
subst 22182 6745 21073 22172 22184
all 22025
spec 34 127 2537
spec 22186 1 22187
spec 16382 5 22188
subst 22180 22045 22150 22185 22189
= 22144 3721
refl 6747
law 22192
subst 22191 8 13 16184 22193
subst 22145 22178 22150 22190 22194
subst 22145 22150 6746 22177 22195
subst 22146 6745 112 22149 22196
subst 22145 113 17 21733 22197
mp 22142 22143 22198
intro 22199
mp 20554 2537 22200
intro 22201
gen 22202
mp 116 2537 22203
intro 22204
dne 22205
mp 15484 2537 22206
intro 22207
gen 22208
mp 116 2537 22209
intro 22210
dne 22211
intro 22212
intro 22213
gen 22214
gen 22215
gen 22216
mp 126 22141 22217
intro 22218
= 2971 1
spec 106 0 2537
= 5018 1
subst 22222 5 1 2537 5209
mp 22220 22221 22223
intro 22224
intro 22225
gen 22226
gen 22227
mp 111 22219 22228
intro 22229
= 2964 193
spec 100 51 2537
subst 2968 313 193 2988 2966
mp 22231 22232 22233
intro 22234
gen 22235
mp 103 22230 22236
intro 22237
spec 95 1 2537
spec 3 1 2537
mp 3 22239 22240
intro 22241
gen 22242
mp 98 22238 22243
intro 22244
= 2969 1
spec 90 0 2537
mp 22246 22247 2975
intro 22248
gen 22249
mp 93 22245 22250
intro 22251
* 69 193
* 17 221
= 22253 22254
imp 84 22255
all 22256
* 1 0
* 5 22258
= 1546 22259
ind 84
* 69 0
= 22262 1
* 5 0
* 17 0
= 22265 70
= 1 22264
mul0 1
law 22268
refl 22258
law 22270
subst 22267 22258 0 22269 22271
refl 22264
law 22273
subst 22266 0 22258 22272 22274
= 1 22265
mul0 5
law 22277
subst 22276 22264 0 22278 22274
subst 10362 22264 22259 22275 22279
mul0 59
law 22281
subst 22263 0 22259 22280 22282
mp 22260 22261 22283
* 430 6
= 22285 1
+ 82 69
* 430 5
+ 22288 430
= 22289 1
+ 83 69
+ 19133 430
= 22292 1
+ 59 5
* 17 22294
+ 69 17
* 112 22296
= 22297 335
= 1 21047
mulS 5 1
law 22300
refl 221
law 22302
subst 22299 221 22294 22301 22303
refl 22295
law 22305
subst 22298 22294 221 22304 22306
= 1 22297
+ 69 1
* 112 22309
+ 19133 335
= 22310 22311
spec 16782 59 16783
spec 22312 5 22313
subst 22308 22295 22291 22314 22306
subst 22293 22295 22254 22307 22315
= 22289 18246
refl 22287
law 22318
subst 22317 82 83 2537 22319
subst 22290 22291 22254 22316 22320
mulS 69 1
law 22322
subst 22286 22287 22254 22321 22323
intro 22324
gen 22325
mp 22257 22284 22326
gen 22327
gen 22328
mp 87 22252 22329
intro 22330
* 5284 5
= 22332 1
* 1 18
* 5 5284
= 22335 1
+ 8576 64
+ 7766 8478
= 22338 1
+ 70 64
+ 148 8478
+ 148 1
= 22341 22342
spec 66 1 2537
spec 65 5 22344
refl 22340
law 22346
subst 22343 64 59 22345 22347
= 22338 21127
spec 65 17 22344
refl 22337
law 22351
subst 22349 8576 70 22350 22352
subst 22339 22340 77 22348 22353
* 5 113
+ 7766 59
= 22355 22356
spec 73 17 16046
spec 22357 5 22358
subst 22336 22337 77 22354 22359
* 5284 1
* 1 5284
= 22361 22362
spec 66 18 2537
spec 22363 1 22364
subst 22333 22334 77 22360 22365
gen 22366
gen 22367
gen 22368
mp 81 22331 22369
intro 22370
* 17 21252
+ 69 220
= 22372 22373
imp 72 22374
all 22375
* 5 2969
+ 59 22264
= 22377 22378
ind 72
* 17 2971
= 22381 1
= 69 1
+ 59 0
+ 69 0
= 22385 22309
refl 22384
law 22387
subst 22386 0 22264 22279 22388
= 1 22385
add0 59
law 22391
subst 22390 22384 59 22392 22388
subst 22383 22384 22378 22389 22393
= 22381 70
refl 22377
law 22396
subst 22395 2969 1 2975 22397
subst 22382 59 22378 22394 22398
mp 22379 22380 22399
* 112 21266
= 22401 1
* 17 9
* 112 21264
= 22404 1
+ 68 17
* 112 18
+ 22407 112
= 22408 1
+ 71 17
+ 430 148
+ 22411 112
= 22412 1
+ 70 17
+ 69 22414
+ 148 112
+ 430 22416
+ 430 1
= 22417 22418
mulS 17 1
law 22420
subst 20967 220 22414 22421 20969
refl 22415
law 22423
subst 22419 22414 220 22422 22424
+ 22411 1
+ 430 22342
= 22426 22427
+ 10996 5
+ 22429 1
+ 10996 8
= 22430 22431
all 22432
spec 23 69 2537
spec 22433 70 22434
spec 22428 17 22435
subst 22413 22415 22373 22425 22436
= 22408 13798
refl 22406
law 22439
subst 22438 68 71 2537 22440
subst 22409 22410 22373 22437 22441
mulS 17 8
law 22443
subst 22405 22406 22373 22442 22444
= 22401 335
refl 22372
law 22447
subst 22446 21252 9 21269 22448
subst 22402 22403 22373 22445 22449
intro 22450
gen 22451
mp 22376 22400 22452
gen 22453
gen 22454
mp 75 22371 22455
intro 22456
= 221 19994
imp 65 22458
all 22459
= 22258 48
ind 65
= 22264 1
* 0 5
= 1 22464
spec 49 1 2537
refl 48
law 22467
subst 22465 48 0 22466 22468
subst 22463 0 48 22469 22269
mp 22461 22462 22470
= 21047 1
= 22296 1
+ 64 5
= 1 12972
spec 62 1 2537
spec 61 5 22476
refl 19994
law 22478
subst 22475 19994 22474 22477 22479
= 22296 42
refl 22294
law 22482
subst 22481 59 64 2537 22483
subst 22473 22474 19994 22480 22484
subst 22472 22294 19994 22485 22301
intro 22486
gen 22487
mp 22460 22471 22488
gen 22489
mp 67 22457 22490
intro 22491
* 6 193
+ 221 193
= 22493 22494
imp 61 22495
all 22496
+ 22258 0
= 20117 22498
ind 61
= 20121 1
+ 22264 0
= 1 22502
add0 22258
law 22504
refl 22498
law 22506
subst 22503 22498 22258 22505 22507
subst 10362 22258 22498 22508 22272
subst 22501 0 22498 22509 20125
mp 22499 22500 22510
* 168 6
= 22512 1
+ 278 168
= 22514 1
+ 60 6
+ 69 5
+ 22517 168
= 22518 1
+ 60 5
s 22520
+ 22517 17
s 22522
= 22523 1
+ 22294 1
s 22525
+ 22296 5
s 22527
= 22528 1
+ 22294 193
+ 22296 6
= 22531 21492
refl 22530
law 22533
subst 22532 22294 221 22304 22534
= 1 22531
addS 22294 1
law 22537
subst 22536 22530 22526 22538 22534
subst 22529 22530 22494 22535 22539
= 22523 193
+ 22517 1
+ 22309 5
= 22542 22543
+ 523 1
+ 22418 5
= 22545 22546
all 22547
spec 29 59 2537
spec 22548 1 22549
spec 22544 5 22550
refl 22521
law 22552
subst 22541 22520 22525 22551 22553
subst 22524 22526 22494 22540 22554
addS 60 5
law 22556
subst 22519 22521 22494 22555 22557
= 22514 21496
subst 22559 58 60 2537 20245
subst 22515 22516 22494 22558 22560
mulS 6 1
law 22562
subst 22513 20243 22494 22561 22563
intro 22564
gen 22565
mp 22497 22511 22566
gen 22567
mp 63 22492 22568
intro 22569
* 51 193
= 22571 193
imp 56 22572
all 22573
* 51 0
= 22575 0
ind 56
mul0 51
law 22578
mp 22576 22577 22579
* 51 6
= 22581 1
+ 55 51
+ 244 51
= 22584 1
+ 55 0
s 22586
+ 244 0
s 22588
= 22589 1
s 55
= 245 193
refl 22591
law 22593
subst 22592 55 1 2537 22594
= 22589 193
add0 55
law 22597
refl 22587
law 22599
subst 22596 22586 55 22598 22600
subst 22590 22591 193 22595 22601
addS 55 0
law 22603
subst 22585 22587 193 22602 22604
mulS 51 1
law 22606
subst 22582 22583 193 22605 22607
intro 22608
gen 22609
mp 22574 22580 22610
mp 57 22570 22611
intro 22612
= 5214 1
+ 22258 1
+ 22264 5
= 22616 1
= 22616 13
refl 22615
law 22619
subst 22618 22258 0 22269 22620
subst 22617 2 1 22240 22621
mulS 1 0
law 22623
subst 22614 22615 1 22622 22624
gen 22625
mp 54 22613 22626
intro 22627
* 0 193
= 22629 0
imp 49 22630
all 22631
* 0 0
= 22633 0
ind 49
mul0 0
law 22636
mp 22634 22635 22637
* 0 6
= 22639 1
+ 48 0
+ 22464 0
= 22642 1
add0 48
law 22644
subst 22643 48 0 2537 22645
mulS 0 1
law 22647
subst 22640 22641 0 22646 22648
intro 22649
gen 22650
mp 22632 22638 22651
mp 50 22628 22652
intro 22653
= 113 25
imp 22655 3588
= 128 8
imp 22657 20980
all 22658
spec 40 17 2537
spec 22659 5 22660
spec 22656 1 22661
= 135 1
= 21549 1
spec 14 5 2965
subst 22664 13 8 22665 2537
subst 22663 42 8 22666 21585
mp 36 22662 22667
intro 22668
gen 22669
gen 22670
gen 22671
mp 47 22654 22672
intro 22673
+ 17 193
= 22675 21252
imp 22676 37
imp 38 22677
all 22678
= 2971 2969
imp 22680 104
ind 38
subst 22222 2969 1 2975 2537
subst 4604 2971 1 22683 21508
intro 22684
mp 22681 22682 22685
= 21544 9
inj 25 8
law 22688
+ 112 6
= 22690 1
subst 22691 21252 9 21269 2537
= 1 22690
addS 17 1
law 22694
refl 22675
law 22696
subst 22693 22675 21544 22695 22697
subst 21547 22675 9 22692 22698
mp 22687 22689 22699
mp 36 2537 22700
intro 22701
intro 22702
gen 22703
mp 22679 22686 22704
gen 22705
gen 22706
mp 41 22674 22707
intro 22708
+ 112 18
= 22710 1
+ 5284 5
= 22712 1
+ 15956 1
+ 17 112
+ 22715 1
= 22716 16643
spec 15906 17 15907
spec 22717 1 22718
= 22712 13
spec 13799 5 13800
refl 19
law 22722
subst 22720 18 15956 22721 22723
subst 22713 22714 31 22719 22724
= 1 22712
+ 5284 1
= 22727 16642
spec 6749 5 6750
spec 22728 1 22729
subst 22726 19 20 22730 22723
subst 22711 19 31 22725 22731
gen 22732
gen 22733
gen 22734
mp 35 22709 22735
intro 22736
+ 17 13
+ 135 17
= 1 22739
spec 6749 1 6750
spec 15905 5 22741
refl 26
law 22743
subst 22740 26 22738 22742 22744
= 22710 113
refl 20
law 22747
subst 22746 8 13 16184 22748
subst 22711 22738 26 22745 22749
subst 22713 20 26 22750 22730
gen 22751
gen 22752
gen 22753
mp 30 22737 22754
intro 22755
+ 18 193
+ 17 21252
= 22757 22758
imp 21 22759
all 22760
+ 8 0
+ 5 2969
= 22762 22763
ind 21
+ 18 0
= 22766 1
= 18 25
= 1 2971
refl 2969
law 22770
subst 22769 2969 1 2975 22771
subst 22768 1 2969 22772 4824
add0 8
law 22774
subst 22767 8 22763 22773 22775
mp 22764 22765 22776
+ 5284 6
= 22778 1
s 19
s 22712
= 22781 1
s 20
s 22710
= 22784 1
+ 17 9
+ 112 21264
= 22787 113
refl 22786
law 22789
subst 22788 9 21252 21272 22790
= 1 22787
addS 17 8
law 22793
subst 22792 22786 22783 22794 22790
subst 22785 22786 22758 22791 22795
= 22781 193
refl 22780
law 22798
subst 22797 19 20 2537 22799
subst 22782 22783 22758 22796 22800
addS 18 1
law 22802
subst 22779 22780 22758 22801 22803
intro 22804
gen 22805
mp 22761 22777 22806
gen 22807
gen 22808
mp 24 22756 22809
intro 22810
= 21252 18432
imp 14 22812
all 22813
= 2969 2
ind 14
= 1 3213
refl 2
law 22818
subst 22817 2 1 22240 22819
subst 22220 1 2 22820 2975
mp 22815 22816 22821
s 13
= 1 18435
spec 11 1 2537
spec 10 5 22825
subst 22824 18432 22823 22826 18480
= 21264 193
refl 9
law 22829
subst 22828 8 13 2537 22830
subst 21265 22823 18432 22827 22831
subst 21504 9 18432 22832 21269
intro 22833
gen 22834
mp 22814 22822 22835
gen 22836
mp 16 22811 22837
intro 22838
+ 6 193
s 21252
= 22840 22841
imp 10 22842
all 22843
+ 193 0
= 22845 2970
ind 10
+ 6 0
= 22848 1
subst 21448 1 2969 22772 2987
add0 193
law 22851
subst 22849 193 2970 22850 22852
mp 22846 22847 22853
+ 168 6
= 22855 1
s 7
s 18438
= 22858 1
s 9
s 21264
= 22861 193
refl 22860
law 22863
subst 22862 9 21252 21272 22864
= 22858 193
refl 22857
law 22867
subst 22866 7 9 2537 22868
subst 22859 22860 22841 22865 22869
addS 6 1
law 22871
subst 22856 22857 22841 22870 22872
intro 22873
gen 22874
mp 22844 22854 22875
gen 22876
mp 12 22839 22877
intro 22878
+ 0 193
= 22880 193
imp 3 22881
all 22882
+ 0 0
= 22884 0
ind 3
mp 22885 22886 4920
+ 0 6
= 22888 1
s 2
s 3213
= 22891 193
refl 22890
law 22893
subst 22892 2 1 2537 22894
addS 0 1
law 22896
subst 22889 22890 193 22895 22897
intro 22898
gen 22899
mp 22883 22887 22900
mp 4 22879 22901"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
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
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = (n0 + (Nat.succ 0))) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (n0 + (Nat.succ 0)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = (n0 + (Nat.succ 0)))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = (n0 + (Nat.succ 0))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (n0 + (Nat.succ 0)))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = (n0 + (Nat.succ 0)))))) :=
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
