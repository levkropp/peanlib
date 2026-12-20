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
s 1
v n0
+ 2 3
v n4
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
v n2
z
= 12 13
imp 11 14
+ 6 3
= 16 1
imp 17 8
all 18
imp 19 8
v n7
s 21
v n3
+ 22 23
v n8
s 25
= 24 26
s 13
s 28
+ 29 3
v n1
* 28 31
s 32
= 30 33
imp 34 8
all 35
imp 36 8
* 3 33
+ 38 28
= 12 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 37 44
imp 45 8
s 12
+ 47 3
v n13
s 49
= 48 50
imp 51 8
all 52
imp 53 8
s 31
+ 55 3
* 47 23
s 57
= 56 58
imp 59 8
all 60
imp 61 8
* 3 58
+ 63 31
= 5 64
imp 65 8
all 66
imp 67 8
imp 68 8
imp 62 69
imp 70 8
* 47 31
s 72
+ 73 3
s 47
* 75 23
s 76
= 74 77
imp 78 8
all 79
imp 80 8
* 3 77
+ 82 72
= 5 83
imp 84 8
all 85
imp 86 8
imp 87 8
imp 81 88
imp 89 8
imp 71 90
imp 54 91
all 92
all 93
+ 1 3
v n11
s 96
s 97
* 98 31
s 99
= 95 100
imp 101 8
all 102
imp 103 8
* 3 100
+ 105 0
= 12 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
imp 113 8
imp 94 114
imp 115 8
imp 116 8
imp 46 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
v n12
s 126
= 48 127
imp 128 8
all 129
imp 130 8
imp 131 91
all 132
all 133
v n10
s 135
s 136
* 137 31
s 138
= 16 139
imp 140 8
all 141
imp 142 8
* 3 139
+ 144 5
= 12 145
imp 146 8
all 147
imp 148 8
imp 149 8
imp 143 150
imp 151 8
imp 152 8
imp 134 153
imp 154 8
imp 155 8
imp 46 156
imp 157 8
imp 158 8
all 159
imp 160 8
imp 161 8
all 162
imp 163 8
= 48 25
imp 165 8
all 166
imp 167 8
imp 168 91
all 169
all 170
s 23
+ 172 3
v n6
s 174
* 175 31
s 176
= 173 177
imp 178 8
all 179
imp 180 8
* 3 177
+ 182 23
= 12 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
imp 190 8
imp 171 191
imp 192 8
imp 193 8
imp 46 194
imp 195 8
imp 196 8
all 197
imp 198 8
imp 199 8
all 200
imp 201 8
* 31 3
* 203 174
= 204 12
imp 205 8
imp 202 206
imp 207 8
imp 208 8
imp 164 209
imp 210 8
imp 211 8
imp 125 212
imp 213 8
imp 214 8
imp 27 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 20 229
imp 230 8
imp 15 231
imp 232 8
= 95 5
imp 234 8
all 235
imp 236 8
= 31 13
imp 237 238
+ 5 3
= 240 0
imp 241 8
all 242
imp 243 8
+ 21 23
= 245 25
= 48 49
imp 247 8
all 248
imp 249 8
imp 250 91
all 251
all 252
* 97 31
s 254
= 95 255
imp 256 8
all 257
imp 258 8
* 3 255
+ 260 0
= 12 261
imp 262 8
all 263
imp 264 8
imp 265 8
imp 259 266
imp 267 8
imp 268 8
imp 253 269
imp 270 8
imp 271 8
imp 46 272
imp 273 8
imp 274 8
all 275
imp 276 8
imp 277 8
all 278
imp 279 8
= 48 126
imp 281 8
all 282
imp 283 8
imp 284 91
all 285
all 286
* 136 31
s 288
= 16 289
imp 290 8
all 291
imp 292 8
* 3 289
+ 294 5
= 12 295
imp 296 8
all 297
imp 298 8
imp 299 8
imp 293 300
imp 301 8
imp 302 8
imp 287 303
imp 304 8
imp 305 8
imp 46 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
* 203 0
= 315 12
imp 316 8
imp 202 317
imp 318 8
imp 319 8
imp 314 320
imp 321 8
imp 322 8
imp 280 323
imp 324 8
imp 325 8
imp 246 326
imp 327 8
imp 328 8
all 329
imp 330 8
imp 331 8
all 332
imp 333 8
imp 334 8
all 335
imp 336 8
imp 337 8
all 338
imp 339 8
imp 244 340
imp 341 8
imp 239 342
imp 343 8
= 95 6
imp 345 8
all 346
imp 347 8
= 3 13
imp 348 349
= 16 0
imp 351 8
all 352
imp 353 8
= 24 25
* 203 5
= 356 12
imp 357 8
imp 202 358
imp 359 8
imp 360 8
imp 164 361
imp 362 8
imp 363 8
imp 280 364
imp 365 8
imp 366 8
imp 355 367
imp 368 8
imp 369 8
all 370
imp 371 8
imp 372 8
all 373
imp 374 8
imp 375 8
all 376
imp 377 8
imp 378 8
all 379
imp 380 8
imp 354 381
imp 382 8
imp 350 383
imp 384 8
+ 31 3
= 12 386
imp 385 387
imp 344 388
imp 233 389
all 390
all 391
all 392
all 393
all 394"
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
s 848
+ 2014 1
= 2015 638
imp 2016 89
all 2017
imp 2018 89
= 112 0
imp 2019 2020
= 1046 848
imp 2022 89
all 2023
imp 2024 89
+ 1222 112
= 2026 1187
s 1076
= 169 2028
imp 2029 89
all 2030
imp 2031 89
imp 2032 297
all 2033
all 2034
s 1085
* 2036 5
s 2037
= 1046 2038
imp 2039 89
all 2040
imp 2041 89
* 1 2038
+ 2043 446
= 17 2044
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
imp 2042 2049
imp 2050 89
imp 2051 89
imp 2035 2052
imp 2053 89
imp 2054 89
imp 258 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
= 637 1629
imp 2064 89
all 2065
imp 2066 89
+ 1634 127
= 17 2068
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
imp 2067 2073
imp 2074 89
imp 2075 89
imp 1626 2076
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
* 59 597
= 2088 17
imp 2089 89
imp 1146 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 2095 89
imp 2063 2096
imp 2097 89
imp 2098 89
imp 2027 2099
imp 2100 89
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2025 2113
imp 2114 89
imp 2021 2115
imp 2116 89
imp 2019 191
imp 2087 1272
imp 2119 89
imp 2120 89
imp 2063 2121
imp 2122 89
imp 2123 89
imp 2027 2124
imp 2125 89
imp 2126 89
all 2127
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
imp 2025 2138
imp 2139 89
imp 2118 2140
imp 2141 89
= 112 1
imp 2142 2143
imp 2117 2144
s 1022
+ 2146 1
= 2147 848
imp 2148 89
all 2149
imp 2150 89
imp 2151 1306
+ 848 1
= 2153 1022
imp 2154 89
all 2155
imp 2156 89
+ 1187 112
= 2158 1321
s 1038
= 169 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 297
all 2165
all 2166
s 1048
* 2168 5
s 2169
= 1046 2170
imp 2171 89
all 2172
imp 2173 89
* 1 2170
+ 2175 446
= 17 2176
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
imp 2174 2181
imp 2182 89
imp 2183 89
imp 2167 2184
imp 2185 89
imp 2186 89
imp 258 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
= 637 2038
imp 2196 89
all 2197
imp 2198 89
+ 2043 127
= 17 2200
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
imp 2199 2205
imp 2206 89
imp 2207 89
imp 2035 2208
imp 2209 89
imp 2210 89
imp 258 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 1378
imp 2220 89
imp 2221 89
imp 2195 2222
imp 2223 89
imp 2224 89
imp 2159 2225
imp 2226 89
imp 2227 89
all 2228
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
imp 2157 2239
imp 2240 89
imp 2152 2241
imp 2242 89
imp 2151 191
imp 2219 1272
imp 2245 89
imp 2246 89
imp 2195 2247
imp 2248 89
imp 2249 89
imp 2159 2250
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
imp 2157 2264
imp 2265 89
imp 2244 2266
imp 2267 89
imp 2268 104
imp 2243 2269
all 2270
s 1222
+ 2272 1
= 2273 112
imp 2274 89
all 2275
imp 2276 89
imp 2277 1306
= 113 1222
imp 2279 89
all 2280
imp 2281 89
= 1312 1466
v n16
s 2284
= 169 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 297
all 2290
all 2291
s 2028
* 2293 5
s 2294
= 1046 2295
imp 2296 89
all 2297
imp 2298 89
* 1 2295
+ 2300 446
= 17 2301
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
imp 2299 2306
imp 2307 89
imp 2308 89
imp 2292 2309
imp 2310 89
imp 2311 89
imp 258 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 1381
imp 2321 89
imp 2322 89
imp 2283 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2328 89
all 2329
imp 2330 89
imp 2331 89
all 2332
imp 2333 89
imp 2334 89
all 2335
imp 2336 89
imp 2282 2337
imp 2338 89
imp 2278 2339
imp 2340 89
imp 2277 191
imp 2320 1406
imp 2343 89
imp 2344 89
imp 2283 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2282 2359
imp 2360 89
imp 2342 2361
imp 2362 89
imp 2363 104
imp 2341 2364
all 2365
all 2366
hyp
spec 1432 636 2368
spec 2367 380 2369
spec 2271 17 2370
spec 2145 8 2371
mp 2013 2372 2368
= 2153 446
imp 2374 89
all 2375
imp 2376 89
imp 2377 1982
+ 446 1
= 2379 590
imp 2380 89
all 2381
imp 2382 89
+ 765 112
= 2384 798
= 1046 1087
imp 2386 89
all 2387
imp 2388 89
+ 1092 446
= 17 2390
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
imp 2389 2395
imp 2396 89
imp 2397 89
imp 1083 2398
imp 2399 89
imp 2400 89
imp 258 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
= 637 1468
imp 2410 89
all 2411
imp 2412 89
+ 1473 127
= 17 2414
imp 2415 89
all 2416
imp 2417 89
imp 2418 89
imp 2413 2419
imp 2420 89
imp 2421 89
imp 1465 2422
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
imp 2433 1989
imp 2434 89
imp 2435 89
imp 2409 2436
imp 2437 89
imp 2438 89
imp 2385 2439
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
imp 2383 2453
imp 2454 89
imp 2378 2455
imp 2456 89
= 2153 638
imp 2458 89
all 2459
imp 2460 89
imp 2461 191
= 1046 590
imp 2463 89
all 2464
imp 2465 89
= 2026 798
imp 2409 2121
imp 2468 89
imp 2469 89
imp 2467 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2466 2484
imp 2485 89
imp 2462 2486
imp 2487 89
= 25 0
imp 2019 2489
+ 590 127
* 59 2491
= 2492 17
imp 2493 89
imp 1146 2494
imp 2495 89
imp 2496 89
imp 2087 2497
imp 2498 89
imp 2499 89
imp 2063 2500
imp 2501 89
imp 2502 89
imp 2027 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2025 2517
imp 2518 89
imp 2490 2519
imp 2520 89
imp 2488 2521
imp 2457 2522
imp 1027 1306
imp 1112 1378
imp 2525 89
imp 2526 89
imp 1075 2527
imp 2528 89
imp 2529 89
imp 1037 2530
imp 2531 89
imp 2532 89
all 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 1034 2544
imp 2545 89
imp 2524 2546
imp 2547 89
= 1023 848
imp 2549 89
all 2550
imp 2551 89
imp 2552 191
= 2153 597
imp 2554 89
all 2555
imp 2556 89
= 2158 1036
imp 1075 2247
imp 2559 89
imp 2560 89
imp 2558 2561
imp 2562 89
imp 2563 89
all 2564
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
imp 2557 2575
imp 2576 89
imp 2553 2577
imp 2578 89
imp 2151 216
imp 2219 1661
imp 2581 89
imp 2582 89
imp 2195 2583
imp 2584 89
imp 2585 89
imp 2159 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2157 2600
imp 2601 89
imp 2580 2602
imp 2603 89
imp 2579 2604
imp 2548 2605
all 2606
+ 1222 1
= 2608 112
imp 2609 89
all 2610
imp 2611 89
imp 2612 1306
= 113 765
imp 2614 89
all 2615
imp 2616 89
= 1312 1179
= 169 2284
imp 2619 89
all 2620
imp 2621 89
imp 2622 297
all 2623
all 2624
* 2028 5
s 2626
= 1046 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 446
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
imp 2625 2641
imp 2642 89
imp 2643 89
imp 258 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 1381
imp 2653 89
imp 2654 89
imp 2618 2655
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
imp 2617 2669
imp 2670 89
imp 2613 2671
imp 2672 89
= 2608 380
imp 2674 89
all 2675
imp 2676 89
imp 2677 191
= 740 765
imp 2679 89
all 2680
imp 2681 89
= 1856 1179
imp 2652 1895
imp 2684 89
imp 2685 89
imp 2683 2686
imp 2687 89
imp 2688 89
all 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
imp 2697 89
all 2698
imp 2699 89
imp 2682 2700
imp 2701 89
imp 2678 2702
imp 2703 89
= 2273 380
imp 2705 89
all 2706
imp 2707 89
imp 2708 216
= 740 1222
imp 2710 89
all 2711
imp 2712 89
= 1856 1466
imp 2320 1954
imp 2715 89
imp 2716 89
imp 2714 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
all 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2713 2731
imp 2732 89
imp 2709 2733
imp 2734 89
imp 2704 2735
imp 2673 2736
all 2737
all 2738
spec 1980 127 2368
spec 2739 112 2740
spec 2607 5 2741
spec 2523 1 2742
mp 1541 2743 2368
mp 1611 2744 2368
mp 1685 2373 2745
intro 2746
intro 2747
intro 2748
gen 2749
gen 2750
gen 2751
gen 2752
gen 2753
intro 2754
imp 1305 89
= 112 17
imp 2757 89
= 17 112
imp 2759 89
imp 2143 89
= 637 5
imp 2762 89
all 2763
imp 2764 89
imp 2761 2765
imp 710 2766
spec 210 17 2368
spec 2767 112 2768
= 1046 5
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
= 8 446
imp 2775 89
all 2776
imp 2777 89
imp 2774 2778
spec 240 112 2368
spec 2779 17 2780
mp 2756 2781 2368
mp 1311 2769 2782
= 1 112
refl 17
law 2785
subst 2784 17 112 2368 2786
mp 2757 2368 2787
intro 2788
mp 2760 2783 2789
= 18 0
imp 1617 2791
+ 590 446
* 59 2793
= 2794 17
imp 2795 89
imp 1146 2796
imp 2797 89
imp 2798 89
imp 1587 2799
imp 2800 89
imp 2801 89
imp 1654 2802
imp 2803 89
imp 2804 89
imp 1619 2805
imp 2806 89
imp 2807 89
all 2808
imp 2809 89
imp 2810 89
all 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
imp 642 2819
imp 2820 89
imp 2792 2821
imp 2822 89
imp 1545 1306
imp 1587 1378
imp 2825 89
imp 2826 89
imp 1493 2827
imp 2828 89
imp 2829 89
imp 1552 2830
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
imp 2841 89
all 2842
imp 2843 89
imp 1550 2844
imp 2845 89
imp 2824 2846
imp 2847 89
imp 1451 1982
imp 1517 1989
imp 2850 89
imp 2851 89
imp 1493 2852
imp 2853 89
imp 2854 89
imp 1458 2855
imp 2856 89
imp 2857 89
all 2858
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
imp 1456 2869
imp 2870 89
imp 2849 2871
imp 2872 89
+ 636 5
= 2874 446
imp 2377 2020
imp 2433 2093
imp 2877 89
imp 2878 89
imp 2409 2879
imp 2880 89
imp 2881 89
imp 2385 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
imp 2890 89
all 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2383 2896
imp 2897 89
imp 2876 2898
imp 2899 89
= 113 0
imp 2019 2901
+ 597 127
* 59 2903
= 2904 17
imp 2905 89
imp 1146 2906
imp 2907 89
imp 2908 89
imp 2087 2909
imp 2910 89
imp 2911 89
imp 2063 2912
imp 2913 89
imp 2914 89
imp 2027 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
imp 2920 89
all 2921
imp 2922 89
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2025 2929
imp 2930 89
imp 2902 2931
imp 2932 89
imp 2488 2933
imp 2900 2934
imp 2875 2935
+ 638 17
= 2937 590
imp 2938 2606
all 2939
+ 848 17
= 2941 597
= 2608 597
imp 2943 89
all 2944
imp 2945 89
imp 2946 1306
+ 597 1
= 2948 765
imp 2949 89
all 2950
imp 2951 89
+ 1036 112
= 2953 1179
= 637 1050
imp 2955 89
all 2956
imp 2957 89
+ 1055 127
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2958 2964
imp 2965 89
imp 2966 89
imp 1045 2967
imp 2968 89
imp 2969 89
imp 258 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 1378
imp 2979 89
imp 2980 89
imp 2652 2981
imp 2982 89
imp 2983 89
imp 2954 2984
imp 2985 89
imp 2986 89
all 2987
imp 2988 89
imp 2989 89
all 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
imp 2952 2998
imp 2999 89
imp 2947 3000
imp 3001 89
= 2608 1022
imp 3003 89
all 3004
imp 3005 89
imp 3006 191
= 1023 765
imp 3008 89
all 3009
imp 3010 89
+ 1321 112
= 3012 1179
= 637 2170
imp 3014 89
all 3015
imp 3016 89
+ 2175 127
= 17 3018
imp 3019 89
all 3020
imp 3021 89
imp 3022 89
imp 3017 3023
imp 3024 89
imp 3025 89
imp 2167 3026
imp 3027 89
imp 3028 89
imp 258 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 3037 1272
imp 3038 89
imp 3039 89
imp 2652 3040
imp 3041 89
imp 3042 89
imp 3013 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3048 89
all 3049
imp 3050 89
imp 3051 89
all 3052
imp 3053 89
imp 3054 89
all 3055
imp 3056 89
imp 3011 3057
imp 3058 89
imp 3007 3059
imp 3060 89
= 2273 1022
imp 3062 89
all 3063
imp 3064 89
imp 3065 216
= 1023 1222
imp 3067 89
all 3068
imp 3069 89
= 3012 1466
imp 3037 1661
imp 3072 89
imp 3073 89
imp 2320 3074
imp 3075 89
imp 3076 89
imp 3071 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
all 3083
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 3070 3091
imp 3092 89
imp 3066 3093
imp 3094 89
imp 3061 3095
imp 3002 3096
imp 2942 3097
all 3098
all 3099
= 1446 765
+ 1187 1
= 3102 127
imp 3103 89
all 3104
imp 3105 89
imp 3106 1306
= 128 798
imp 3108 89
all 3109
imp 3110 89
= 1457 1084
v n17
= 169 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 297
all 3118
all 3119
* 2160 5
s 3121
= 1046 3122
imp 3123 89
all 3124
imp 3125 89
* 1 3122
+ 3127 446
= 17 3128
imp 3129 89
all 3130
imp 3131 89
imp 3132 89
imp 3126 3133
imp 3134 89
imp 3135 89
imp 3120 3136
imp 3137 89
imp 3138 89
imp 258 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 1520
imp 3148 89
imp 3149 89
imp 3112 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3111 3164
imp 3165 89
imp 3107 3166
imp 3167 89
= 3102 636
imp 3169 89
all 3170
imp 3171 89
imp 3172 191
= 637 798
imp 3174 89
all 3175
imp 3176 89
= 1551 1084
imp 3147 1590
imp 3179 89
imp 3180 89
imp 3178 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3177 3195
imp 3196 89
imp 3173 3197
imp 3198 89
+ 1865 1
= 3200 636
imp 3201 89
all 3202
imp 3203 89
imp 3204 216
= 637 1187
imp 3206 89
all 3207
imp 3208 89
= 1551 1085
s 3113
= 169 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 297
all 3216
all 3217
s 2160
* 3219 5
s 3220
= 1046 3221
imp 3222 89
all 3223
imp 3224 89
* 1 3221
+ 3226 446
= 17 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
imp 3225 3232
imp 3233 89
imp 3234 89
imp 3218 3235
imp 3236 89
imp 3237 89
imp 258 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 3246 1664
imp 3247 89
imp 3248 89
imp 3210 3249
imp 3250 89
imp 3251 89
all 3252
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
imp 3209 3263
imp 3264 89
imp 3205 3265
imp 3266 89
imp 3199 3267
imp 3168 3268
imp 3101 3269
all 3270
all 3271
all 3272
spec 1692 127 2368
spec 3273 112 3274
spec 3100 1 3275
spec 2940 17 3276
spec 2936 5 3277
mp 1852 3278 2368
mp 2873 3279 2368
mp 2848 3280 2368
mp 2823 2368 3281
intro 3282
gen 3283
mp 1854 2790 3284
intro 3285
dne 3286
mp 1975 2368 3287
intro 3288
imp 1617 191
imp 1654 1590
imp 3291 89
imp 3292 89
imp 1619 3293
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
imp 3304 89
all 3305
imp 3306 89
imp 642 3307
imp 3308 89
imp 3290 3309
imp 3310 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 3315 89
all 3316
imp 3317 89
imp 3318 1694
= 113 112
imp 3320 89
all 3321
imp 3322 89
= 1312 590
imp 1372 1761
imp 3325 89
imp 3326 89
imp 1214 3327
imp 3328 89
imp 3329 89
imp 3324 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3323 3344
imp 3345 89
imp 3319 3346
imp 3347 89
imp 3318 1306
imp 1214 1381
imp 3350 89
imp 3351 89
imp 3324 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3323 3366
imp 3367 89
imp 3349 3368
imp 3369 89
= 637 127
imp 3371 89
all 3372
imp 3373 89
imp 3374 1982
= 128 127
imp 3376 89
all 3377
imp 3378 89
= 1457 597
imp 1348 2852
imp 3381 89
imp 3382 89
imp 3380 3383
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
imp 3394 89
all 3395
imp 3396 89
imp 3379 3397
imp 3398 89
imp 3375 3399
imp 3400 89
imp 3374 191
imp 1517 1272
imp 3403 89
imp 3404 89
imp 1348 3405
imp 3406 89
imp 3407 89
imp 3380 3408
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
imp 3379 3422
imp 3423 89
imp 3402 3424
imp 3425 89
= 17 1
imp 3426 3427
imp 3401 3428
= 1046 446
imp 3430 89
all 3431
imp 3432 89
imp 3433 1306
= 2379 446
imp 3435 89
all 3436
imp 3437 89
= 2384 765
imp 2433 1378
imp 3440 89
imp 3441 89
imp 1493 3442
imp 3443 89
imp 3444 89
imp 3439 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
all 3457
imp 3458 89
imp 3438 3459
imp 3460 89
imp 3434 3461
imp 3462 89
imp 3433 191
imp 2433 1272
imp 3465 89
imp 3466 89
imp 1493 3467
imp 3468 89
imp 3469 89
imp 3439 3470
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
imp 3438 3484
imp 3485 89
imp 3464 3486
imp 3487 89
imp 3488 104
imp 3463 3489
all 3490
= 2153 112
imp 3492 89
all 3493
imp 3494 89
imp 3495 1306
= 113 590
imp 3497 89
all 3498
imp 3499 89
= 1312 798
imp 2409 1381
imp 3502 89
imp 3503 89
imp 3501 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3500 3518
imp 3519 89
imp 3496 3520
imp 3521 89
imp 3495 191
imp 2409 1406
imp 3524 89
imp 3525 89
imp 3501 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3500 3540
imp 3541 89
imp 3523 3542
imp 3543 89
imp 3544 104
imp 3522 3545
all 3546
all 3547
spec 1432 17 2368
spec 3548 17 3549
spec 3491 5 3550
spec 3429 51 3551
= 7 127
imp 3553 89
all 3554
imp 3555 89
imp 3556 1982
= 1457 127
imp 1731 2852
imp 3559 89
imp 3560 89
imp 3558 3561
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
imp 710 3575
imp 3576 89
imp 3557 3577
imp 3578 89
subst 3579 112 17 2368 2368
mp 3370 3552 3580
spec 1785 17 2368
mp 3348 3581 3582
refl 5
law 3584
subst 3314 5 51 3583 3585
= 313 51
= 1 5
imp 1611 191
imp 1545 3589
= 2153 17
imp 3591 89
all 3592
imp 3593 89
imp 3594 191
= 25 590
imp 3596 89
all 3597
imp 3598 89
= 1177 798
imp 2409 1275
imp 3601 89
imp 3602 89
imp 3600 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 89
all 3609
imp 3610 89
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
all 3615
imp 3616 89
imp 3599 3617
imp 3618 89
imp 3595 3619
imp 3620 89
imp 3621 191
imp 3594 3622
all 3623
spec 1300 112 2368
spec 3624 168 3625
spec 3590 1 3626
= 7 636
imp 3628 89
all 3629
imp 3630 89
= 1 127
refl 112
law 3633
subst 3632 112 17 2368 3634
spec 92 168 2368
subst 3631 17 112 3635 3636
mp 1850 3627 3637
mp 1916 3638 2368
refl 1
law 3640
subst 3588 1 0 3639 3641
add0 51
law 3643
subst 3587 0 1 3642 3644
subst 3313 51 5 3586 3645
refl 8
law 3647
subst 3312 8 51 3646 3648
imp 3631 1694
= 1551 127
imp 1587 1761
imp 3652 89
imp 3653 89
imp 1731 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 2765 3671
imp 3672 89
imp 3650 3673
imp 3674 89
= 380 193
refl 168
law 3677
subst 3676 17 112 3635 3678
spec 1785 168 2368
subst 3675 168 380 3679 3680
subst 3311 51 8 3649 3681
mp 1975 2368 3682
intro 3683
mp 2758 3289 3684
intro 3685
dne 3686
mp 1975 2368 3687
intro 3688
= 13 0
imp 1451 191
imp 1493 3405
imp 3692 89
imp 3693 89
imp 1458 3694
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
imp 1456 3708
imp 3709 89
imp 3691 3710
imp 3711 89
imp 3712 191
imp 1451 3713
spec 3624 17 3625
spec 3714 5 3715
mp 1305 3716 2368
mp 1402 3717 2368
subst 3314 5 0 3718 3585
= 2 0
= 113 380
imp 3721 89
all 3722
imp 3723 89
imp 710 2773
imp 1451 3725
= 2153 5
imp 3727 89
all 3728
imp 3729 89
imp 108 3730
imp 3594 3731
all 3732
spec 125 380 2368
spec 3733 17 3734
spec 3726 168 3735
mp 1305 3736 2368
spec 102 17 2368
mp 3724 3737 3738
mp 1850 3627 3739
mp 1916 3740 2368
subst 3588 1 0 3741 3641
add0 0
law 3743
subst 3720 0 1 3742 3744
subst 3690 0 5 3719 3745
subst 3312 8 0 3746 3648
= 1613 5
imp 3748 89
all 3749
imp 3750 89
imp 3751 1787
= 8 638
imp 3753 89
all 3754
imp 3755 89
= 1696 1222
imp 1654 1822
imp 3758 89
imp 3759 89
imp 3757 3760
imp 3761 89
imp 3762 89
all 3763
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
imp 3756 3774
imp 3775 89
imp 3752 3776
imp 3777 89
imp 3751 3778
spec 1845 380 2368
spec 3779 168 3780
= 1613 6
imp 3782 89
all 3783
imp 3784 89
imp 2773 3785
spec 175 380 2368
spec 3786 17 3787
mp 1305 3788 2368
mp 1921 3781 3789
subst 3311 0 8 3747 3790
mp 1975 2368 3791
intro 3792
mp 2756 3689 3793
intro 3794
dne 3795
intro 3796
intro 3797
gen 3798
gen 3799
gen 3800
gen 3801
mp 1981 2755 3802
intro 3803
refl 0
law 3805
intro 3806
mp 1788 2368 3807
= 169 17
imp 3809 89
all 3810
imp 3811 89
spec 181 5 2368
= 740 5
imp 3814 89
all 3815
imp 3816 89
imp 108 3817
imp 1267 3818
= 637 17
imp 3820 89
all 3821
imp 3822 89
imp 108 2765
imp 3823 3824
all 3825
spec 125 6 2368
spec 3826 1 3827
spec 3819 5 3828
mp 186 3829 2368
mp 204 3830 2368
mp 3812 3813 3831
intro 3832
dne 3833
intro 3834
mp 1840 3808 3835
intro 3836
intro 3837
gen 3838
gen 3839
mp 1846 3804 3840
intro 3841
spec 892 1 2368
imp 3812 1694
= 25 17
imp 3845 89
all 3846
imp 3847 89
= 1177 446
imp 1249 1761
imp 3850 89
imp 3851 89
imp 1813 3852
imp 3853 89
imp 3854 89
imp 3849 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
imp 3863 89
all 3864
imp 3865 89
imp 3866 89
all 3867
imp 3868 89
imp 3848 3869
imp 3870 89
imp 3844 3871
imp 3872 89
* 52 51
= 3874 1
+ 5 0
= 3876 5
+ 17 0
= 3878 17
= 1756 5
imp 3880 3348
imp 917 3881
imp 1016 3882
imp 1016 3883
imp 3879 3884
+ 112 0
= 3886 112
= 1046 1121
imp 3888 89
all 3889
imp 3890 89
+ 1126 446
= 17 3892
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
imp 3891 3897
imp 3898 89
imp 3899 89
imp 1119 3900
imp 3901 89
imp 3902 89
imp 258 3903
imp 3904 89
imp 3905 89
all 3906
imp 3907 89
imp 3908 89
all 3909
imp 3910 89
= 637 1121
imp 3912 89
all 3913
imp 3914 89
+ 1126 127
= 17 3916
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
imp 3915 3921
imp 3922 89
imp 3923 89
imp 1119 3924
imp 3925 89
imp 3926 89
imp 258 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3374 1694
imp 1517 1761
imp 3937 89
imp 3938 89
imp 1348 3939
imp 3940 89
imp 3941 89
imp 3380 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
all 3954
imp 3955 89
imp 3379 3956
imp 3957 89
imp 3936 3958
imp 3959 89
imp 1757 3960
imp 917 3961
imp 3935 3962
imp 3911 3963
imp 3887 3964
all 3965
+ 127 0
= 3967 127
imp 3433 1694
imp 2433 1761
imp 3970 89
imp 3971 89
imp 1493 3972
imp 3973 89
imp 3974 89
imp 3439 3975
imp 3976 89
imp 3977 89
all 3978
imp 3979 89
imp 3980 89
all 3981
imp 3982 89
imp 3983 89
all 3984
imp 3985 89
imp 3986 89
all 3987
imp 3988 89
imp 3438 3989
imp 3990 89
imp 3969 3991
imp 3992 89
imp 1757 3993
imp 917 3994
imp 1755 3995
imp 1731 3996
imp 3968 3997
all 3998
all 3999
= 2153 590
imp 4001 89
all 4002
imp 4003 89
imp 4004 1694
= 1030 590
imp 4006 89
all 4007
imp 4008 89
= 1035 798
imp 1112 1761
imp 4011 89
imp 4012 89
imp 2409 4013
imp 4014 89
imp 4015 89
imp 4010 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 4027 89
all 4028
imp 4029 89
imp 4009 4030
imp 4031 89
imp 4005 4032
imp 4033 89
imp 1757 4034
imp 1146 4035
imp 1249 4036
imp 1813 4037
imp 3849 4038
all 4039
all 4040
all 4041
= 1023 597
imp 4043 89
all 4044
imp 4045 89
imp 4046 1028
= 2948 597
imp 4048 89
all 4049
imp 4050 89
= 2953 1036
imp 2978 1152
imp 4053 89
imp 4054 89
imp 1075 4055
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
imp 1251 4076
imp 1146 4077
imp 1372 4078
imp 1214 4079
imp 3324 4080
all 4081
all 4082
all 4083
all 4084
= 1177 597
= 2608 590
imp 4087 89
all 4088
imp 4089 89
imp 4090 1028
= 1030 765
imp 4092 89
all 4093
imp 4094 89
= 1035 1179
imp 2652 1155
imp 4097 89
imp 4098 89
imp 4096 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4095 4113
imp 4114 89
imp 4091 4115
imp 4116 89
imp 1251 4117
imp 1146 4118
imp 1249 4119
imp 1348 4120
imp 4086 4121
all 4122
all 4123
all 4124
all 4125
all 4126
spec 1444 5 2368
spec 4127 5 4128
spec 4085 51 4129
spec 4042 0 4130
spec 4000 1 4131
spec 3966 1 4132
spec 3885 51 4133
add0 5
law 4135
mp 3877 4134 4136
mp 847 4137 2368
mp 847 4138 2368
mp 312 4139 2368
* 5 51
* 4141 51
= 4142 1
spec 53 1 2368
= 4142 52
refl 3874
law 4146
subst 4145 52 1 4144 4147
subst 4143 52 1 4144 4148
mp 3875 4140 4149
mp 3873 2368 4150
intro 4151
gen 4152
mp 891 3843 4153
intro 4154
dne 4155
gen 4156
mp 1786 3842 4157
intro 4158
= 740 1224
imp 4160 89
all 4161
imp 4162 89
+ 1229 112
= 17 4164
imp 4165 89
all 4166
imp 4167 89
imp 4168 89
imp 4163 4169
imp 4170 89
imp 4171 89
imp 1221 4172
imp 4173 89
imp 4174 89
imp 258 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 4183 89
all 4184
spec 892 127 2368
imp 2019 2791
imp 2087 2799
imp 4188 89
imp 4189 89
imp 2063 4190
imp 4191 89
imp 4192 89
imp 2027 4193
imp 4194 89
imp 4195 89
all 4196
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
imp 2025 4207
imp 4208 89
imp 4187 4209
imp 4210 89
+ 112 17
= 4212 0
imp 2151 4213
+ 597 590
* 59 4215
= 4216 17
imp 4217 89
imp 1146 4218
imp 4219 89
imp 4220 89
imp 2219 4221
imp 4222 89
imp 4223 89
imp 2195 4224
imp 4225 89
imp 4226 89
imp 2159 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 2157 4241
imp 4242 89
imp 4214 4243
imp 4244 89
= 1696 0
imp 3065 4246
+ 765 597
* 59 4248
= 4249 17
imp 4250 89
imp 1146 4251
imp 4252 89
imp 4253 89
imp 3037 4254
imp 4255 89
imp 4256 89
imp 2320 4257
imp 4258 89
imp 4259 89
imp 3071 4260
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
imp 4271 89
all 4272
imp 4273 89
imp 3070 4274
imp 4275 89
imp 4247 4276
imp 4277 89
* 638 1
* 1120 4279
* 4280 1696
* 1022 17
= 4281 4282
= 169 1321
imp 4284 89
all 4285
imp 4286 89
imp 4287 297
all 4288
all 4289
* 1222 112
s 4291
+ 4292 1
* 2272 5
s 4294
= 4293 4295
imp 4296 89
all 4297
imp 4298 89
* 1 4295
+ 4300 4291
= 17 4301
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
imp 4299 4306
imp 4307 89
imp 4308 89
imp 4290 4309
imp 4310 89
imp 4311 89
imp 258 4312
imp 4313 89
imp 4314 89
all 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
* 1187 127
s 4321
+ 4322 1
= 4323 1867
imp 4324 89
all 4325
imp 4326 89
+ 1872 4321
= 17 4328
imp 4329 89
all 4330
imp 4331 89
imp 4332 89
imp 4327 4333
imp 4334 89
imp 4335 89
imp 1864 4336
imp 4337 89
imp 4338 89
imp 258 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
* 1321 446
s 4348
+ 4349 1
= 4350 1562
imp 4351 89
all 4352
imp 4353 89
+ 1567 4348
= 17 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
imp 4354 4360
imp 4361 89
imp 4362 89
imp 1559 4363
imp 4364 89
imp 4365 89
imp 258 4366
imp 4367 89
imp 4368 89
all 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
+ 848 638
= 4375 1022
+ 1022 848
= 4377 1222
* 1466 590
s 4379
+ 4380 1
= 4381 1629
imp 4382 89
all 4383
imp 4384 89
+ 1634 4379
= 17 4386
imp 4387 89
all 4388
imp 4389 89
imp 4390 89
imp 4385 4391
imp 4392 89
imp 4393 89
imp 1626 4394
imp 4395 89
imp 4396 89
imp 258 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
= 740 1867
imp 4406 89
all 4407
imp 4408 89
+ 1872 112
= 17 4410
imp 4411 89
all 4412
imp 4413 89
imp 4414 89
imp 4409 4415
imp 4416 89
imp 4417 89
imp 1864 4418
imp 4419 89
imp 4420 89
imp 258 4421
imp 4422 89
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
* 4282 1
* 4430 1655
= 4431 4291
= 3200 1222
imp 4433 89
all 4434
imp 4435 89
= 1655 0
imp 4436 4437
= 2608 1187
imp 4439 89
all 4440
imp 4441 89
+ 1466 112
= 4443 1085
= 637 2295
imp 4445 89
all 4446
imp 4447 89
+ 2300 127
= 17 4449
imp 4450 89
all 4451
imp 4452 89
imp 4453 89
imp 4448 4454
imp 4455 89
imp 4456 89
imp 2292 4457
imp 4458 89
imp 4459 89
imp 258 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
+ 798 765
* 59 4469
= 4470 17
imp 4471 89
imp 1146 4472
imp 4473 89
imp 4474 89
imp 4468 4475
imp 4476 89
imp 4477 89
imp 3246 4478
imp 4479 89
imp 4480 89
imp 4444 4481
imp 4482 89
imp 4483 89
all 4484
imp 4485 89
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
all 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4442 4495
imp 4496 89
imp 4438 4497
imp 4498 89
imp 4432 4499
imp 4429 4500
imp 4374 4501
imp 4405 4502
imp 4378 4503
+ 1222 1022
= 4505 1187
* 1085 597
s 4507
+ 4508 1
= 4509 2038
imp 4510 89
all 4511
imp 4512 89
+ 2043 4507
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 2035 4522
imp 4523 89
imp 4524 89
imp 258 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
= 740 1562
imp 4534 89
all 4535
imp 4536 89
+ 1567 112
= 17 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4537 4543
imp 4544 89
imp 4545 89
imp 1559 4546
imp 4547 89
imp 4548 89
imp 258 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
= 2794 4321
+ 1560 1
= 4559 1187
imp 4560 89
all 4561
imp 4562 89
= 2793 0
imp 4563 4564
= 3102 1321
imp 4566 89
all 4567
imp 4568 89
+ 1085 112
= 4570 1048
v n18
s 4572
= 169 4573
imp 4574 89
all 4575
imp 4576 89
imp 4577 297
all 4578
all 4579
s 2285
* 4581 5
s 4582
= 1046 4583
imp 4584 89
all 4585
imp 4586 89
* 1 4583
+ 4588 446
= 17 4589
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
imp 4587 4594
imp 4595 89
imp 4596 89
imp 4580 4597
imp 4598 89
imp 4599 89
imp 258 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
all 4606
imp 4607 89
= 637 3221
imp 4609 89
all 4610
imp 4611 89
+ 3226 127
= 17 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4612 4618
imp 4619 89
imp 4620 89
imp 3218 4621
imp 4622 89
imp 4623 89
imp 258 4624
imp 4625 89
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
+ 1036 798
* 59 4633
= 4634 17
imp 4635 89
imp 1146 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4608 4642
imp 4643 89
imp 4644 89
imp 4571 4645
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
imp 4656 89
all 4657
imp 4658 89
imp 4569 4659
imp 4660 89
imp 4565 4661
imp 4662 89
imp 4558 4663
imp 4557 4664
imp 2087 4665
imp 4533 4666
imp 4506 4667
all 4668
+ 1187 1222
= 4670 1321
= 740 1629
imp 4672 89
all 4673
imp 4674 89
+ 1634 112
= 17 4676
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
imp 4675 4681
imp 4682 89
imp 4683 89
imp 1626 4684
imp 4685 89
imp 4686 89
imp 258 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
+ 1627 1
= 4696 1321
imp 4697 89
all 4698
imp 4699 89
= 4215 0
imp 4700 4701
+ 1321 1
= 4703 1466
imp 4704 89
all 4705
imp 4706 89
+ 1048 112
= 4708 2028
v n19
s 4710
= 169 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 297
all 4716
all 4717
s 3211
* 4719 5
s 4720
= 1046 4721
imp 4722 89
all 4723
imp 4724 89
* 1 4721
+ 4726 446
= 17 4727
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
imp 4725 4732
imp 4733 89
imp 4734 89
imp 4718 4735
imp 4736 89
imp 4737 89
imp 258 4738
imp 4739 89
imp 4740 89
all 4741
imp 4742 89
imp 4743 89
all 4744
imp 4745 89
= 637 4583
imp 4747 89
all 4748
imp 4749 89
+ 4588 127
= 17 4751
imp 4752 89
all 4753
imp 4754 89
imp 4755 89
imp 4750 4756
imp 4757 89
imp 4758 89
imp 4580 4759
imp 4760 89
imp 4761 89
imp 258 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 4767 89
all 4768
imp 4769 89
+ 1179 1036
* 59 4771
= 4772 17
imp 4773 89
imp 1146 4774
imp 4775 89
imp 4776 89
imp 4770 4777
imp 4778 89
imp 4779 89
imp 4746 4780
imp 4781 89
imp 4782 89
imp 4709 4783
imp 4784 89
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 4707 4797
imp 4798 89
imp 4702 4799
imp 4800 89
imp 4217 4801
imp 4695 4802
imp 2219 4803
imp 2195 4804
imp 4671 4805
all 4806
all 4807
+ 2036 1
= 4809 1466
imp 4810 89
all 4811
imp 4812 89
= 4248 0
imp 4813 4814
+ 1466 1
= 4816 1085
imp 4817 89
all 4818
imp 4819 89
+ 2028 112
= 4821 2160
v n20
s 4823
= 169 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 297
all 4829
all 4830
s 4573
* 4832 5
s 4833
= 1046 4834
imp 4835 89
all 4836
imp 4837 89
* 1 4834
+ 4839 446
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4838 4845
imp 4846 89
imp 4847 89
imp 4831 4848
imp 4849 89
imp 4850 89
imp 258 4851
imp 4852 89
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
= 637 4721
imp 4860 89
all 4861
imp 4862 89
+ 4726 127
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 89
imp 4718 4872
imp 4873 89
imp 4874 89
imp 258 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
+ 1084 1179
* 59 4884
= 4885 17
imp 4886 89
imp 1146 4887
imp 4888 89
imp 4889 89
imp 4883 4890
imp 4891 89
imp 4892 89
imp 4859 4893
imp 4894 89
imp 4895 89
imp 4822 4896
imp 4897 89
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4820 4910
imp 4911 89
imp 4815 4912
imp 4913 89
imp 4250 4914
imp 1146 4915
imp 3037 4916
imp 2320 4917
imp 3071 4918
all 4919
all 4920
all 4921
+ 2168 1
= 4923 1085
imp 4924 89
all 4925
imp 4926 89
imp 4927 1028
+ 1085 1
= 4929 1048
imp 4930 89
all 4931
imp 4932 89
+ 2160 112
= 4934 2285
v n21
s 4936
= 169 4937
imp 4938 89
all 4939
imp 4940 89
imp 4941 297
all 4942
all 4943
s 4711
* 4945 5
s 4946
= 1046 4947
imp 4948 89
all 4949
imp 4950 89
* 1 4947
+ 4952 446
= 17 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 4960 89
imp 4944 4961
imp 4962 89
imp 4963 89
imp 258 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
= 637 4834
imp 4973 89
all 4974
imp 4975 89
+ 4839 127
= 17 4977
imp 4978 89
all 4979
imp 4980 89
imp 4981 89
imp 4976 4982
imp 4983 89
imp 4984 89
imp 4831 4985
imp 4986 89
imp 4987 89
imp 258 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 4993 89
all 4994
imp 4995 89
imp 4996 1152
imp 4997 89
imp 4998 89
imp 4972 4999
imp 5000 89
imp 5001 89
imp 4935 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 4933 5016
imp 5017 89
imp 4928 5018
imp 5019 89
imp 1251 5020
imp 1146 5021
imp 4468 5022
imp 3246 5023
imp 4444 5024
all 5025
all 5026
all 5027
all 5028
= 1177 1048
+ 2293 1
= 5031 590
imp 5032 89
all 5033
imp 5034 89
imp 5035 1028
= 1030 2028
imp 5037 89
all 5038
imp 5039 89
= 1035 3211
v n22
s 5042
= 169 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 297
all 5048
all 5049
s 4824
* 5051 5
s 5052
= 1046 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 446
= 17 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
imp 5066 89
imp 5050 5067
imp 5068 89
imp 5069 89
imp 258 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
imp 5078 1155
imp 5079 89
imp 5080 89
imp 5041 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5040 5095
imp 5096 89
imp 5036 5097
imp 5098 89
imp 1251 5099
imp 1146 5100
imp 1249 5101
imp 4608 5102
imp 5030 5103
all 5104
all 5105
all 5106
all 5107
all 5108
spec 1444 1022 2368
spec 5109 848 5110
spec 5029 1696 5111
spec 4922 638 5112
spec 4808 4282 5113
spec 4669 1120 5114
spec 4504 4279 5115
= 4377 1
+ 848 446
s 5118
+ 1022 590
s 5120
= 5121 193
refl 5119
law 5123
subst 5122 5118 597 2368 5124
+ 446 590
+ 51 5126
+ 51 5127
= 1 5121
= 5121 1
+ 5127 51
+ 590 597
+ 51 5132
+ 5133 51
= 5134 1
+ 5126 51
+ 51 5136
+ 5132 51
+ 51 5138
= 5139 313
= 5138 1
+ 51 590
+ 446 5142
+ 590 313
+ 51 1030
= 5144 5145
+ 597 8
+ 5 2948
= 5147 5148
all 5149
spec 34 446 2368
spec 5150 51 5151
spec 5146 590 5152
+ 590 51
+ 446 5154
+ 597 51
+ 590 5156
= 5157 1030
+ 1 597
= 2948 5159
spec 15 590 2368
spec 5160 51 5161
refl 5155
law 5163
subst 5158 5154 5142 5162 5164
+ 5132 1
+ 590 2948
= 5166 5167
+ 597 5
+ 5169 1
= 5170 5147
all 5171
spec 23 446 2368
spec 5172 590 5173
spec 5168 51 5174
subst 5141 5155 5143 5165 5175
subst 5141 5143 5127 5153 5176
refl 5137
law 5178
subst 5140 5136 5127 5177 5179
+ 5133 1
+ 51 5166
= 5181 5182
+ 51 5
+ 5184 1
+ 51 8
= 5185 5186
all 5187
spec 23 51 2368
spec 5188 5126 5189
spec 5183 51 5190
subst 5135 5137 5128 5180 5191
s 5127
= 1 5134
+ 5127 0
s 5195
+ 5133 0
s 5197
= 5198 193
add0 5127
law 5200
refl 5196
law 5202
subst 5199 5195 5127 5201 5203
addS 5127 0
law 5205
subst 5135 5196 5193 5204 5206
refl 5131
law 5208
subst 5194 5131 5193 5207 5209
= 5120 1
+ 5142 446
+ 51 597
+ 5213 590
= 5214 1
+ 51 2793
+ 51 4215
= 5217 313
spec 5160 446 5161
refl 5216
law 5220
subst 5218 2793 5126 5219 5221
+ 5213 1
+ 51 2948
= 5223 5224
spec 5188 590 5189
spec 5225 446 5226
subst 5215 5216 5127 5222 5227
+ 1 590
= 5120 5229
= 1022 1
= 1 5156
= 5156 1
+ 590 0
s 5234
+ 597 0
s 5236
= 5237 193
add0 590
law 5239
refl 5235
law 5241
subst 5238 5234 590 5240 5242
addS 590 0
law 5244
subst 5233 5235 848 5243 5245
refl 5154
law 5247
subst 5232 5154 848 5246 5248
subst 5231 5154 5142 5162 5249
refl 5118
law 5251
subst 5230 848 5142 5250 5252
subst 5211 5212 5127 5228 5253
subst 5122 5118 5127 5254 5124
subst 5130 5193 5131 5210 5255
subst 5130 5131 5128 5192 5256
subst 5129 5119 5128 5257 5124
+ 51 446
+ 5142 5259
+ 5213 5142
= 5261 1
+ 590 5259
+ 51 5263
+ 597 5142
+ 51 5265
= 5266 313
= 5265 1
+ 597 313
= 5269 5224
+ 765 8
+ 765 1
+ 5 5272
= 5271 5273
all 5274
spec 34 590 2368
spec 5275 51 5276
spec 5270 446 5277
subst 5268 5216 5127 5222 5278
refl 5264
law 5280
subst 5267 5263 5127 5279 5281
spec 5225 5259 5226
subst 5262 5264 5128 5282 5283
+ 5142 638
+ 5213 848
= 5286 5223
= 848 1
+ 446 51
= 1030 5229
spec 15 446 2368
spec 5290 51 5291
= 1 5154
= 5154 1
+ 446 0
s 5295
= 5235 193
add0 446
law 5298
refl 5296
law 5300
subst 5297 5295 446 5299 5301
addS 446 0
law 5303
subst 5294 5296 638 5302 5304
refl 5289
law 5306
subst 5293 5289 638 5305 5307
subst 5288 5289 5259 5292 5308
refl 5285
law 5310
subst 5287 638 5259 5309 5311
+ 1 848
= 4377 5313
refl 4375
law 5315
subst 5314 848 5142 5250 5316
subst 5117 5285 5260 5312 5317
subst 5117 5260 5128 5284 5318
subst 5117 5128 5119 5258 5319
subst 5117 5119 1022 5125 5320
mp 4376 5116 5321
= 740 1468
imp 5323 89
all 5324
imp 5325 89
+ 1473 112
= 17 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 89
imp 1465 5335
imp 5336 89
imp 5337 89
imp 258 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
* 1466 112
s 5347
+ 5348 1
= 5349 1629
imp 5350 89
all 5351
imp 5352 89
+ 1634 5347
= 17 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5353 5359
imp 5360 89
imp 5361 89
imp 1626 5362
imp 5363 89
imp 5364 89
imp 258 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 5370 89
all 5371
imp 5372 89
imp 5346 5373
spec 888 597 2368
spec 5374 17 5375
mp 1348 5376 2368
mp 4374 5322 5377
= 740 1323
imp 5379 89
all 5380
imp 5381 89
+ 1328 112
= 17 5383
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 5382 5388
imp 5389 89
imp 5390 89
imp 1320 5391
imp 5392 89
imp 5393 89
imp 258 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
* 1321 112
s 5403
+ 5404 1
= 5405 1562
imp 5406 89
all 5407
imp 5408 89
+ 1567 5403
= 17 5410
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5409 5415
imp 5416 89
imp 5417 89
imp 1559 5418
imp 5419 89
imp 5420 89
imp 258 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
all 5427
imp 5428 89
imp 5402 5429
spec 888 590 2368
spec 5430 5 5431
mp 1372 5432 2368
mp 4347 5378 5433
= 740 1189
imp 5435 89
all 5436
imp 5437 89
+ 1194 112
= 17 5439
imp 5440 89
all 5441
imp 5442 89
imp 5443 89
imp 5438 5444
imp 5445 89
imp 5446 89
imp 1186 5447
imp 5448 89
imp 5449 89
imp 258 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
imp 5455 89
all 5456
imp 5457 89
* 1187 112
s 5459
+ 5460 1
= 5461 1867
imp 5462 89
all 5463
imp 5464 89
+ 1872 5459
= 17 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5465 5471
imp 5472 89
imp 5473 89
imp 1864 5474
imp 5475 89
imp 5476 89
imp 258 5477
imp 5478 89
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
all 5483
imp 5484 89
imp 5458 5485
spec 888 446 2368
spec 5486 1 5487
mp 4183 5488 2368
mp 4320 5434 5489
* 4282 1120
* 5491 1655
= 5492 1
* 5 4279
* 5494 127
* 848 5495
* 1120 1
* 5497 112
* 638 5498
+ 5496 5499
* 17 1120
* 5501 446
* 1022 5502
* 4282 5
* 5504 127
* 848 5505
+ 5503 5506
= 5507 1
* 848 17
* 638 17
+ 5509 5510
* 1022 112
* 848 112
+ 5512 5513
* 193 112
= 5514 5515
= 1 765
= 1 5120
subst 5518 5118 597 2368 5252
refl 597
law 5520
subst 5517 597 5118 5519 5521
= 5514 1
* 17 446
* 17 590
+ 5524 5525
+ 17 5526
+ 17 5527
* 5119 17
* 5121 112
= 1 5530
= 5530 1
* 5128 17
+ 51 5133
* 5534 112
= 5535 1
* 51 17
* 5127 17
+ 5537 5538
* 51 112
* 5133 112
+ 5540 5541
= 5542 1
+ 17 5538
+ 112 5541
= 5545 113
= 5541 1
* 5126 17
+ 5537 5548
* 5132 112
+ 5540 5550
= 5551 1
+ 17 5548
+ 112 5550
= 5554 113
= 5550 1
* 446 17
* 590 17
+ 5557 5558
* 590 112
* 597 112
+ 5560 5561
= 5562 1
+ 5524 5558
* 112 590
+ 5565 5561
+ 5565 1
= 5566 5567
* 597 1
* 1 597
= 5569 5570
spec 66 590 2368
spec 5571 17 5572
refl 5564
law 5574
subst 5568 5558 5525 5573 5575
+ 1 5561
= 5562 5577
* 590 1
* 1 590
= 5579 5580
spec 66 446 2368
spec 5581 17 5582
refl 5559
law 5584
subst 5578 5557 5524 5583 5585
subst 5563 5564 5526 5576 5586
* 5132 1
+ 5579 5569
= 5588 5589
* 5169 1
+ 5569 59
= 5591 5592
all 5593
spec 80 446 2368
spec 5594 590 5595
spec 5590 17 5596
subst 5556 5559 5526 5587 5597
refl 5553
law 5599
subst 5555 5548 5526 5598 5600
+ 1 5550
= 5551 5602
spec 56 17 2368
refl 5549
law 5605
subst 5603 5537 17 5604 5606
subst 5552 5553 5527 5601 5607
* 5133 1
+ 55 5588
= 5609 5610
* 5184 1
+ 55 59
= 5612 5613
all 5614
spec 80 51 2368
spec 5615 5126 5616
spec 5611 17 5617
subst 5547 5549 5527 5608 5618
refl 5544
law 5620
subst 5546 5538 5527 5619 5621
+ 1 5541
= 5542 5623
refl 5539
law 5625
subst 5624 5537 17 5604 5626
subst 5543 5544 5528 5622 5627
* 5534 1
+ 55 5609
= 5629 5630
spec 5615 5127 5616
spec 5631 17 5632
subst 5536 5539 5528 5628 5633
* 1 112
= 5530 5635
refl 5529
law 5637
subst 5636 5119 5128 5257 5638
subst 5532 5533 5528 5634 5639
subst 5531 5529 5528 5640 5638
+ 17 5525
+ 17 5524
+ 5642 5643
* 112 597
+ 112 5645
+ 112 5565
+ 5646 5647
= 5648 1
+ 5525 5643
+ 17 5650
+ 5645 5647
+ 112 5652
= 5653 113
= 5652 1
+ 5525 5524
+ 17 5656
+ 5645 5565
+ 112 5658
= 5659 113
+ 5645 1
+ 1 5645
= 5661 5662
spec 15 5525 2368
spec 5663 5524 5664
refl 5657
law 5666
subst 5660 5656 5526 5665 5667
+ 5645 113
+ 112 5661
= 5669 5670
* 127 765
+ 5672 8
+ 5672 1
+ 5 5674
= 5673 5675
all 5676
spec 34 5525 2368
spec 5677 17 5678
spec 5671 5524 5679
subst 5655 5657 5527 5668 5680
refl 5651
law 5682
subst 5654 5650 5527 5681 5683
+ 5646 1
= 5685 5670
+ 127 5
+ 5687 1
+ 127 8
= 5688 5689
all 5690
spec 23 17 2368
spec 5691 5525 5692
spec 5686 5643 5693
subst 5649 5651 5528 5684 5694
+ 5642 5510
+ 5646 5513
= 5697 5685
= 5513 1
* 5259 17
* 5142 112
= 5701 1
+ 5537 5557
+ 5540 5560
= 5704 1
+ 17 5557
+ 112 5560
= 5707 113
refl 5706
law 5709
subst 5708 5557 5524 5583 5710
+ 1 5560
= 5704 5712
refl 5703
law 5714
subst 5713 5537 17 5604 5715
subst 5705 5706 5643 5711 5716
* 5142 1
+ 55 5579
= 5718 5719
spec 5615 446 5616
spec 5720 17 5721
subst 5702 5703 5643 5717 5722
= 5513 5635
refl 5510
law 5725
subst 5724 638 5259 5309 5726
subst 5699 5700 5643 5723 5727
refl 5696
law 5729
subst 5698 5510 5643 5728 5730
+ 1 5513
= 5514 5732
= 5512 1
* 5142 17
* 5213 112
= 5736 1
+ 5537 5558
+ 5540 5561
= 5739 1
+ 17 5558
+ 112 5561
= 5742 113
refl 5741
law 5744
subst 5743 5558 5525 5573 5745
= 5739 5577
refl 5738
law 5748
subst 5747 5537 17 5604 5749
subst 5740 5741 5642 5746 5750
* 5213 1
+ 55 5569
= 5752 5753
spec 5615 590 5616
spec 5754 17 5755
subst 5737 5738 5642 5751 5756
= 5512 5635
refl 5509
law 5759
subst 5758 848 5142 5250 5760
subst 5734 5735 5642 5757 5761
refl 5511
law 5763
subst 5733 5509 5642 5762 5764
subst 5523 5696 5644 5731 5765
subst 5523 5644 5528 5695 5766
subst 5523 5528 5529 5641 5767
subst 5516 5118 597 5522 5768
* 1022 1
+ 5770 5506
= 5771 5514
= 1 5502
+ 590 638
= 5774 597
imp 2946 1028
imp 2652 4055
imp 5777 89
imp 5778 89
imp 2954 5779
imp 5780 89
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
all 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 2952 5793
imp 5794 89
imp 5776 5795
imp 5796 89
= 3102 765
imp 5798 89
all 5799
imp 5800 89
= 446 0
imp 5801 5802
= 5272 798
imp 5804 89
all 5805
imp 5806 89
+ 1179 112
= 5808 1084
= 637 2627
imp 5810 89
all 5811
imp 5812 89
+ 2632 127
= 17 5814
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
imp 5813 5819
imp 5820 89
imp 5821 89
imp 2625 5822
imp 5823 89
imp 5824 89
imp 258 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
* 59 798
= 5834 17
imp 5835 89
imp 1146 5836
imp 5837 89
imp 5838 89
imp 5833 5839
imp 5840 89
imp 5841 89
imp 3147 5842
imp 5843 89
imp 5844 89
imp 5809 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
all 5854
imp 5855 89
imp 5856 89
all 5857
imp 5858 89
imp 5807 5859
imp 5860 89
imp 5803 5861
imp 5862 89
+ 597 848
= 5864 765
= 2153 1468
imp 5866 89
all 5867
imp 5868 89
+ 1473 590
= 17 5870
imp 5871 89
all 5872
imp 5873 89
imp 5874 89
imp 5869 5875
imp 5876 89
imp 5877 89
imp 1465 5878
imp 5879 89
imp 5880 89
imp 258 5881
imp 5882 89
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
all 5887
imp 5888 89
* 70 446
= 5890 112
imp 4429 5891
imp 1348 5892
imp 5889 5893
imp 5865 5894
imp 5863 5895
= 4703 798
imp 5897 89
all 5898
imp 5899 89
= 590 0
imp 5900 5901
+ 798 1
= 5903 1036
imp 5904 89
all 5905
imp 5906 89
+ 1084 112
= 5908 1047
= 169 4572
imp 5910 89
all 5911
imp 5912 89
imp 5913 297
all 5914
all 5915
* 2285 5
s 5917
= 1046 5918
imp 5919 89
all 5920
imp 5921 89
* 1 5918
+ 5923 446
= 17 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5922 5929
imp 5930 89
imp 5931 89
imp 5916 5932
imp 5933 89
imp 5934 89
imp 258 5935
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
= 637 3122
imp 5944 89
all 5945
imp 5946 89
+ 3127 127
= 17 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5947 5953
imp 5954 89
imp 5955 89
imp 3120 5956
imp 5957 89
imp 5958 89
imp 258 5959
imp 5960 89
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
* 59 1036
= 5968 17
imp 5969 89
imp 1146 5970
imp 5971 89
imp 5972 89
imp 5967 5973
imp 5974 89
imp 5975 89
imp 5943 5976
imp 5977 89
imp 5978 89
imp 5909 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5907 5993
imp 5994 89
imp 5902 5995
imp 5996 89
+ 765 1022
= 5998 798
= 1023 1087
imp 6000 89
all 6001
imp 6002 89
+ 1092 597
= 17 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6003 6009
imp 6010 89
imp 6011 89
imp 1083 6012
imp 6013 89
imp 6014 89
imp 258 6015
imp 6016 89
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
all 6021
imp 6022 89
= 1984 127
imp 4557 6024
imp 2433 6025
imp 6023 6026
imp 5999 6027
imp 5997 6028
all 6029
= 4816 1036
imp 6031 89
all 6032
imp 6033 89
= 597 0
imp 6034 6035
+ 1036 1
= 6037 1179
imp 6038 89
all 6039
imp 6040 89
+ 1047 112
= 6042 1076
= 169 4710
imp 6044 89
all 6045
imp 6046 89
imp 6047 297
all 6048
all 6049
* 3211 5
s 6051
= 1046 6052
imp 6053 89
all 6054
imp 6055 89
* 1 6052
+ 6057 446
= 17 6058
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
imp 6056 6063
imp 6064 89
imp 6065 89
imp 6050 6066
imp 6067 89
imp 6068 89
imp 258 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
= 637 5918
imp 6078 89
all 6079
imp 6080 89
+ 5923 127
= 17 6082
imp 6083 89
all 6084
imp 6085 89
imp 6086 89
imp 6081 6087
imp 6088 89
imp 6089 89
imp 5916 6090
imp 6091 89
imp 6092 89
imp 258 6093
imp 6094 89
imp 6095 89
all 6096
imp 6097 89
imp 6098 89
all 6099
imp 6100 89
* 59 1179
= 6102 17
imp 6103 89
imp 1146 6104
imp 6105 89
imp 6106 89
imp 6101 6107
imp 6108 89
imp 6109 89
imp 6077 6110
imp 6111 89
imp 6112 89
imp 6043 6113
imp 6114 89
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6041 6127
imp 6128 89
imp 6036 6129
imp 6130 89
+ 798 1222
= 6132 1036
imp 4695 2089
imp 1112 6134
imp 1075 6135
imp 6133 6136
imp 6131 6137
all 6138
all 6139
= 4929 1179
imp 6141 89
all 6142
imp 6143 89
= 765 0
imp 6144 6145
+ 1179 1
= 6147 1084
imp 6148 89
all 6149
imp 6150 89
+ 1076 112
= 6152 1038
= 169 4823
imp 6154 89
all 6155
imp 6156 89
imp 6157 297
all 6158
all 6159
* 4573 5
s 6161
= 1046 6162
imp 6163 89
all 6164
imp 6165 89
* 1 6162
+ 6167 446
= 17 6168
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 6166 6173
imp 6174 89
imp 6175 89
imp 6160 6176
imp 6177 89
imp 6178 89
imp 258 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
= 637 6052
imp 6188 89
all 6189
imp 6190 89
+ 6057 127
= 17 6192
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
imp 6191 6197
imp 6198 89
imp 6199 89
imp 6050 6200
imp 6201 89
imp 6202 89
imp 258 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
* 59 1084
= 6212 17
imp 6213 89
imp 1146 6214
imp 6215 89
imp 6216 89
imp 6211 6217
imp 6218 89
imp 6219 89
imp 6187 6220
imp 6221 89
imp 6222 89
imp 6153 6223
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
imp 6234 89
all 6235
imp 6236 89
imp 6151 6237
imp 6238 89
imp 6146 6239
imp 6240 89
imp 1146 1148
imp 2978 6242
imp 2652 6243
imp 2954 6244
imp 6241 6245
all 6246
all 6247
all 6248
+ 1048 1
= 6250 1084
imp 6251 89
all 6252
imp 6253 89
imp 6254 1028
+ 1084 1
= 6256 1047
imp 6257 89
all 6258
imp 6259 89
+ 1038 112
= 6261 2284
= 169 4936
imp 6263 89
all 6264
imp 6265 89
imp 6266 297
all 6267
all 6268
* 4711 5
s 6270
= 1046 6271
imp 6272 89
all 6273
imp 6274 89
* 1 6271
+ 6276 446
= 17 6277
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 6275 6282
imp 6283 89
imp 6284 89
imp 6269 6285
imp 6286 89
imp 6287 89
imp 258 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
= 637 6162
imp 6297 89
all 6298
imp 6299 89
+ 6167 127
= 17 6301
imp 6302 89
all 6303
imp 6304 89
imp 6305 89
imp 6300 6306
imp 6307 89
imp 6308 89
imp 6160 6309
imp 6310 89
imp 6311 89
imp 258 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 1152
imp 6321 89
imp 6322 89
imp 6296 6323
imp 6324 89
imp 6325 89
imp 6262 6326
imp 6327 89
imp 6328 89
all 6329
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
imp 6260 6340
imp 6341 89
imp 6255 6342
imp 6343 89
imp 5833 1252
imp 3147 6345
imp 5809 6346
imp 6344 6347
all 6348
all 6349
all 6350
all 6351
+ 2028 1
= 6353 590
imp 6354 89
all 6355
imp 6356 89
imp 6357 1028
= 1030 1076
imp 6359 89
all 6360
imp 6361 89
= 1035 3113
= 169 5042
imp 6364 89
all 6365
imp 6366 89
imp 6367 297
all 6368
all 6369
* 4824 5
s 6371
= 1046 6372
imp 6373 89
all 6374
imp 6375 89
* 1 6372
+ 6377 446
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6376 6383
imp 6384 89
imp 6385 89
imp 6370 6386
imp 6387 89
imp 6388 89
imp 258 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 1155
imp 6398 89
imp 6399 89
imp 6363 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6362 6414
imp 6415 89
imp 6358 6416
imp 6417 89
= 1177 1047
imp 5943 1253
imp 6419 6420
imp 6418 6421
all 6422
all 6423
all 6424
all 6425
all 6426
spec 1262 597 2368
spec 6427 590 6428
spec 6352 127 6429
spec 6249 638 6430
spec 6140 17 6431
spec 6030 5 6432
spec 5896 4279 6433
mp 5797 6434 2368
= 5864 1
subst 5518 5118 5127 5254 5252
= 5864 2948
refl 5774
law 6439
subst 6438 638 5259 5309 6440
subst 6436 5263 5127 5279 6441
subst 6436 5127 5118 6437 6442
subst 6436 5118 597 2368 6443
mp 5775 6435 6444
mp 1348 6445 2368
mp 1372 6446 2368
mp 4320 6447 5489
refl 5495
law 6449
subst 5773 5495 17 6448 6450
* 848 1
+ 5512 6452
= 6453 5514
= 1 5505
= 5118 597
imp 3006 2020
imp 3037 2093
imp 6458 89
imp 6459 89
imp 2652 6460
imp 6461 89
imp 6462 89
imp 3013 6463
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
imp 3011 6477
imp 6478 89
imp 6457 6479
imp 6480 89
= 3102 1222
imp 6482 89
all 6483
imp 6484 89
imp 6485 1028
= 2608 798
imp 6487 89
all 6488
imp 6489 89
= 4443 1084
imp 4468 1152
imp 6492 89
imp 6493 89
imp 3147 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6490 6511
imp 6512 89
imp 6486 6513
imp 6514 89
= 5120 765
* 4430 127
= 6517 112
imp 5458 6518
imp 4374 6519
imp 5889 6520
imp 6516 6521
imp 6515 6522
= 4703 1187
imp 6524 89
all 6525
imp 6526 89
imp 6527 5802
= 3102 1036
imp 6529 89
all 6530
imp 6531 89
= 4570 1047
imp 4632 5839
imp 6534 89
imp 6535 89
imp 5943 6536
imp 6537 89
imp 6538 89
imp 6533 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6532 6553
imp 6554 89
imp 6528 6555
imp 6556 89
+ 1222 597
= 6558 798
= 1373 127
imp 5402 6560
imp 2087 6561
imp 6023 6562
imp 6559 6563
imp 6557 6564
all 6565
= 4816 1321
imp 6567 89
all 6568
imp 6569 89
imp 6570 5901
= 4703 1179
imp 6572 89
all 6573
imp 6574 89
= 4708 1076
imp 4770 5973
imp 6577 89
imp 6578 89
imp 6077 6579
imp 6580 89
imp 6581 89
imp 6576 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
imp 6587 89
all 6588
imp 6589 89
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
all 6594
imp 6595 89
imp 6575 6596
imp 6597 89
imp 6571 6598
imp 6599 89
+ 1187 765
= 6601 1036
imp 5346 1985
imp 2219 6603
imp 1075 6604
imp 6602 6605
imp 6600 6606
all 6607
all 6608
= 4929 1466
imp 6610 89
all 6611
imp 6612 89
imp 6613 6035
= 4816 1084
imp 6615 89
all 6616
imp 6617 89
= 4821 1038
imp 4883 6107
imp 6620 89
imp 6621 89
imp 6187 6622
imp 6623 89
imp 6624 89
imp 6619 6625
imp 6626 89
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6618 6639
imp 6640 89
imp 6614 6641
imp 6642 89
imp 1146 2089
imp 3037 6644
imp 2652 6645
imp 3013 6646
imp 6643 6647
all 6648
all 6649
all 6650
= 6250 1085
imp 6652 89
all 6653
imp 6654 89
imp 6655 1028
= 4929 1047
imp 6657 89
all 6658
imp 6659 89
= 4934 2284
imp 6296 4999
imp 6662 89
imp 6663 89
imp 6661 6664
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
imp 6675 89
all 6676
imp 6677 89
imp 6660 6678
imp 6679 89
imp 6656 6680
imp 6681 89
imp 4468 1252
imp 3147 6683
imp 6491 6684
imp 6682 6685
all 6686
all 6687
all 6688
all 6689
spec 6427 848 6428
spec 6690 112 6691
spec 6651 446 6692
spec 6609 17 6693
spec 6566 1120 6694
spec 6523 1 6695
mp 6481 6696 2368
mp 6456 6697 2368
mp 1348 6698 2368
mp 4347 6699 5433
mp 4183 6700 2368
refl 5498
law 6702
subst 6455 5498 17 6701 6703
subst 6454 17 5498 6704 5764
subst 5772 17 5495 6451 6705
subst 5508 5511 4282 5769 6706
* 5 112
* 1 6708
* 112 446
* 5 6710
* 1 6711
* 446 590
* 112 6713
* 5 6714
* 1 6715
* 5 5565
* 1 6717
* 5 127
* 1 6719
* 127 446
* 5 6721
* 1 6722
* 127 6713
* 5 6724
* 1 6725
* 127 590
* 5 6727
* 1 6728
+ 6726 6729
+ 6723 6730
+ 6720 6731
+ 6718 6732
+ 6716 6733
+ 6712 6734
+ 6709 6735
= 1 5507
+ 6716 6718
+ 6712 6738
+ 6709 6739
+ 6732 6740
* 5 5524
* 17 6713
* 5 6743
* 590 597
* 446 6745
* 17 6746
* 5 6747
* 446 597
* 17 6749
* 5 6750
+ 6748 6751
+ 6744 6752
+ 6742 6753
* 17 127
* 5 6755
* 17 6727
* 5 6757
* 127 6745
* 17 6759
* 5 6760
* 127 597
* 17 6762
* 5 6763
+ 6761 6764
+ 6758 6765
+ 6756 6766
+ 6754 6767
= 6768 1
+ 6718 6731
+ 6716 6770
+ 6712 6771
+ 6709 6772
+ 6720 6773
+ 6764 6753
+ 6761 6775
+ 6758 6776
+ 6756 6777
+ 6742 6778
= 6779 1
+ 6720 6772
+ 6709 6781
+ 6742 6777
+ 6756 6783
+ 6756 1
= 6784 6785
= 6783 1
+ 6720 6771
+ 6712 6788
+ 6742 6776
+ 6758 6790
+ 6758 1
= 6791 6792
= 6790 1
+ 6720 6770
+ 6716 6795
+ 6742 6775
+ 6761 6797
+ 6761 1
= 6798 6799
+ 6764 1
+ 6742 6801
+ 6742 1
+ 6764 6803
= 6802 6804
* 17 5565
+ 6806 8
+ 6806 1
+ 5 6808
= 6807 6809
all 6810
spec 34 6720 2368
spec 6811 6718 6812
spec 6805 6731 6813
refl 6796
law 6815
subst 6800 6795 6733 6814 6816
+ 6742 6799
+ 6761 6803
= 6818 6819
spec 6811 6716 6812
spec 6820 6770 6821
subst 6794 6796 6734 6817 6822
refl 6789
law 6824
subst 6793 6788 6734 6823 6825
+ 6742 6792
+ 6758 6803
= 6827 6828
spec 6811 6712 6812
spec 6829 6771 6830
subst 6787 6789 6735 6826 6831
refl 6782
law 6833
subst 6786 6781 6735 6832 6834
+ 6742 6785
+ 6756 6803
= 6836 6837
spec 6811 6709 6812
spec 6838 6772 6839
subst 6780 6782 6736 6835 6840
+ 6731 6740
+ 6720 6842
+ 6753 6767
+ 6742 6844
= 6845 6803
= 6844 1
+ 6718 6730
+ 6716 6848
+ 6712 6849
+ 6709 6850
+ 6723 6851
+ 6764 6752
+ 6761 6853
+ 6758 6854
+ 6756 6855
+ 6744 6856
= 6857 1
+ 6723 6850
+ 6709 6859
+ 6744 6855
+ 6756 6861
= 6862 6785
= 6861 1
+ 6723 6849
+ 6712 6865
+ 6744 6854
+ 6758 6867
= 6868 6792
= 6867 1
+ 6723 6848
+ 6716 6871
+ 6744 6853
+ 6761 6873
= 6874 6799
+ 6744 6801
+ 6744 1
+ 6764 6877
= 6876 6878
* 112 6745
* 17 6880
+ 6881 8
+ 6881 1
+ 5 6883
= 6882 6884
all 6885
spec 34 6723 2368
spec 6886 6718 6887
spec 6879 6730 6888
refl 6872
law 6890
subst 6875 6871 6770 6889 6891
+ 6744 6799
+ 6761 6877
= 6893 6894
spec 6886 6716 6887
spec 6895 6848 6896
subst 6870 6872 6771 6892 6897
refl 6866
law 6899
subst 6869 6865 6771 6898 6900
+ 6744 6792
+ 6758 6877
= 6902 6903
spec 6886 6712 6887
spec 6904 6849 6905
subst 6864 6866 6772 6901 6906
refl 6860
law 6908
subst 6863 6859 6772 6907 6909
+ 6744 6785
+ 6756 6877
= 6911 6912
spec 6886 6709 6887
spec 6913 6850 6914
subst 6858 6860 6773 6910 6915
+ 6730 6740
+ 6723 6917
+ 6752 6767
+ 6744 6919
= 6920 6877
= 6919 1
+ 6718 6729
+ 6716 6923
+ 6712 6924
+ 6709 6925
+ 6726 6926
+ 6764 6751
+ 6761 6928
+ 6758 6929
+ 6756 6930
+ 6748 6931
= 6932 1
+ 6726 6925
+ 6709 6934
+ 6748 6930
+ 6756 6936
= 6937 6785
= 6936 1
+ 6726 6924
+ 6712 6940
+ 6748 6929
+ 6758 6942
= 6943 6792
= 6942 1
+ 6726 6923
+ 6716 6946
+ 6748 6928
+ 6761 6948
= 6949 6799
+ 6748 6801
+ 6748 1
+ 6764 6952
= 6951 6953
* 597 765
* 590 6955
* 112 6956
* 17 6957
+ 6958 8
+ 6958 1
+ 5 6960
= 6959 6961
all 6962
spec 34 6726 2368
spec 6963 6718 6964
spec 6954 6729 6965
refl 6947
law 6967
subst 6950 6946 6848 6966 6968
+ 6748 6799
+ 6761 6952
= 6970 6971
spec 6963 6716 6964
spec 6972 6923 6973
subst 6945 6947 6849 6969 6974
refl 6941
law 6976
subst 6944 6940 6849 6975 6977
+ 6748 6792
+ 6758 6952
= 6979 6980
spec 6963 6712 6964
spec 6981 6924 6982
subst 6939 6941 6850 6978 6983
refl 6935
law 6985
subst 6938 6934 6850 6984 6986
+ 6748 6785
+ 6756 6952
= 6988 6989
spec 6963 6709 6964
spec 6990 6925 6991
subst 6933 6935 6851 6987 6992
+ 6729 6740
+ 6726 6994
+ 6751 6767
+ 6748 6996
= 6997 6952
= 6996 1
+ 6729 6739
+ 6709 7000
+ 6751 6766
+ 6756 7002
= 7003 6785
= 7002 1
+ 6729 6738
+ 6712 7006
+ 6751 6765
+ 6758 7008
= 7009 6792
= 7008 1
+ 6729 6718
+ 6716 7012
+ 6751 6764
+ 6761 7014
= 7015 6799
+ 6751 1
+ 1 6751
= 7017 7018
spec 15 6729 2368
spec 7019 6718 7020
refl 7013
law 7022
subst 7016 7012 6923 7021 7023
+ 6751 6799
+ 6761 7017
= 7025 7026
* 590 765
* 112 7028
* 17 7029
+ 7030 8
+ 7030 1
+ 5 7032
= 7031 7033
all 7034
spec 34 6729 2368
spec 7035 6716 7036
spec 7027 6718 7037
subst 7011 7013 6924 7024 7038
refl 7007
law 7040
subst 7010 7006 6924 7039 7041
+ 6751 6792
+ 6758 7017
= 7043 7044
spec 7035 6712 7036
spec 7045 6738 7046
subst 7005 7007 6925 7042 7047
refl 7001
law 7049
subst 7004 7000 6925 7048 7050
+ 6751 6785
+ 6756 7017
= 7052 7053
spec 7035 6709 7036
spec 7054 6739 7055
subst 6999 7001 6926 7051 7056
refl 6995
law 7058
subst 6998 6994 6926 7057 7059
+ 6752 1
+ 6748 7017
= 7061 7062
+ 6958 5
+ 7064 1
= 7065 6959
all 7066
spec 23 6726 2368
spec 7067 6729 7068
spec 7063 6740 7069
subst 6922 6995 6927 7060 7070
subst 6922 6927 6851 6993 7071
refl 6918
law 7073
subst 6921 6917 6851 7072 7074
+ 6753 1
+ 6744 7061
= 7076 7077
+ 6881 5
+ 7079 1
= 7080 6882
all 7081
spec 23 6723 2368
spec 7082 6730 7083
spec 7078 6740 7084
subst 6847 6918 6852 7075 7085
subst 6847 6852 6773 6916 7086
refl 6843
law 7088
subst 6846 6842 6773 7087 7089
+ 6754 1
+ 6742 7076
= 7091 7092
+ 6806 5
+ 7094 1
= 7095 6807
all 7096
spec 23 6720 2368
spec 7097 6731 7098
spec 7093 6740 7099
subst 6769 6843 6774 7090 7100
subst 6769 6774 6736 6841 7101
+ 6732 5499
+ 6754 5506
= 7104 7091
= 5506 1
+ 6709 6718
* 5259 7107
+ 6756 6764
* 5142 7109
= 7110 1
+ 6712 6716
+ 7107 7112
+ 6758 6761
+ 7109 7114
= 7115 1
+ 6718 7112
+ 6709 7117
+ 6764 7114
+ 6756 7119
= 7120 6785
= 7119 1
+ 6718 6716
+ 6712 7123
+ 6764 6761
+ 6758 7125
= 7126 6792
+ 1 6764
= 6801 7128
spec 15 6718 2368
spec 7129 6716 7130
refl 7124
law 7132
subst 7127 7123 6738 7131 7133
+ 6764 6792
+ 6758 6801
= 7135 7136
* 446 765
* 112 7138
* 17 7139
+ 7140 8
+ 7140 1
+ 5 7142
= 7141 7143
all 7144
spec 34 6718 2368
spec 7145 6712 7146
spec 7137 6716 7147
subst 7122 7124 6739 7134 7148
refl 7118
law 7150
subst 7121 7117 6739 7149 7151
+ 7109 1
+ 6756 6801
= 7153 7154
* 17 6710
+ 7156 5
+ 7157 1
+ 7156 8
= 7158 7159
all 7160
spec 23 6709 2368
spec 7161 6718 7162
spec 7155 7112 7163
subst 7116 7118 6740 7152 7164
* 51 7107
* 446 7107
+ 7166 7167
* 51 7109
* 590 7109
+ 7169 7170
= 7171 1
+ 7107 7167
+ 7109 7170
= 7174 7153
= 7170 1
* 446 6709
* 446 6718
+ 7177 7178
* 590 6756
* 590 6764
+ 7180 7181
= 7182 1
+ 6712 7178
+ 6758 7181
= 7185 6792
= 7181 1
* 446 6717
* 1 7188
* 590 6763
* 5 7190
= 7191 59
= 7190 1
* 446 5565
* 5 7194
* 590 6762
* 17 7196
= 7197 70
= 7196 1
* 6710 590
* 6727 1
* 127 5579
= 7201 7202
* 446 5
* 7204 1
* 446 59
= 7205 7206
all 7207
spec 86 112 2368
spec 7208 446 7209
spec 7203 590 7210
* 446 112
* 7212 590
* 590 127
* 7214 597
= 7215 5570
spec 5581 112 5582
refl 7213
law 7218
subst 7216 7212 6710 7217 7219
= 1 7215
* 7214 1
* 127 1
* 590 7223
= 7222 7224
* 597 5
* 7226 1
* 597 59
= 7227 7228
all 7229
spec 86 446 2368
spec 7230 112 7231
spec 7225 590 7232
subst 7221 7213 7194 7233 7219
subst 7199 7213 7200 7220 7234
subst 7199 7200 6714 7211 7235
refl 7195
law 7237
subst 7198 7194 6714 7236 7238
* 5 446
* 7240 5565
* 5525 1
* 17 5579
= 7242 7243
* 148 1
* 112 59
= 7245 7246
all 7247
spec 86 5 2368
spec 7248 446 7249
spec 7244 5565 7250
* 7204 5565
* 5558 6762
* 1 6762
= 7253 7254
spec 5581 5 5582
refl 7252
law 7257
subst 7255 7204 7240 7256 7258
= 1 7253
* 5558 1
* 590 70
= 7261 7262
spec 7230 5 7231
spec 7263 5565 7264
subst 7260 7252 7188 7265 7258
subst 7193 7252 7241 7259 7266
subst 7193 7241 7195 7251 7267
subst 7193 7195 6715 7239 7268
refl 7189
law 7270
subst 7192 7188 6715 7269 7271
* 1 446
* 7273 6717
* 5 590
* 7275 1
* 5 5579
= 7276 7277
spec 86 1 2368
spec 85 446 7279
spec 7278 6717 7280
* 446 1
* 7282 6717
* 590 5
* 7284 6763
* 1 6763
= 7285 7286
spec 5581 1 5582
refl 7283
law 7289
subst 7287 7282 7273 7288 7290
= 1 7285
* 7284 1
* 590 59
= 7293 7294
spec 7230 1 7231
spec 7295 6717 7296
subst 7292 7283 7178 7297 7290
subst 7187 7283 7274 7291 7298
subst 7187 7274 7189 7281 7299
subst 7187 7189 6716 7272 7300
refl 7184
law 7302
subst 7186 7178 6716 7301 7303
+ 1 7181
= 7182 7305
= 7180 1
* 446 6708
* 1 7308
* 590 6755
* 5 7310
= 7311 59
= 7310 1
* 5 7212
* 17 7214
= 7315 70
refl 7314
law 7317
subst 7316 7212 6710 7217 7318
* 7240 112
spec 7244 112 7250
* 7204 112
* 5558 127
* 1 127
= 7323 7324
refl 7322
law 7326
subst 7325 7204 7240 7256 7327
= 1 7323
spec 7263 112 7264
subst 7329 7322 7308 7330 7327
subst 7313 7322 7320 7328 7331
subst 7313 7320 7314 7321 7332
subst 7313 7314 6711 7319 7333
refl 7309
law 7335
subst 7312 7308 6711 7334 7336
* 7273 6708
spec 7278 6708 7280
* 7282 6708
* 7284 6755
* 1 6755
= 7341 7342
refl 7340
law 7344
subst 7343 7282 7273 7288 7345
= 1 7341
spec 7295 6708 7296
subst 7347 7340 7177 7348 7345
subst 7307 7340 7338 7346 7349
subst 7307 7338 7309 7339 7350
subst 7307 7309 6712 7337 7351
refl 7179
law 7353
subst 7306 7177 6712 7352 7354
subst 7183 7184 7112 7304 7355
* 590 6785
+ 7180 5579
= 7357 7358
* 597 8
+ 7226 5569
= 7360 7361
all 7362
spec 74 446 2368
spec 7363 6709 7364
spec 7359 6718 7365
subst 7176 7179 7112 7356 7366
refl 7173
law 7368
subst 7175 7167 7112 7367 7369
+ 1 7170
= 7171 7371
= 7169 1
* 51 6709
* 51 6718
+ 7374 7375
* 51 6756
* 51 6764
+ 7377 7378
= 7379 1
+ 6709 7375
+ 6756 7378
= 7382 6785
spec 56 6718 2368
refl 7381
law 7385
subst 7383 7375 6718 7384 7386
+ 1 7378
= 7379 7388
spec 56 6709 2368
refl 7376
law 7391
subst 7389 7374 6709 7390 7392
subst 7380 7381 7107 7387 7393
* 51 6785
+ 7377 55
= 7395 7396
* 51 8
+ 244 55
= 7398 7399
all 7400
spec 74 51 2368
spec 7401 6709 7402
spec 7397 6718 7403
subst 7373 7376 7107 7394 7404
refl 7168
law 7406
subst 7372 7166 7107 7405 7407
subst 7172 7173 7113 7370 7408
spec 5720 7107 5721
subst 7111 7168 7113 7409 7410
subst 7111 7113 6740 7165 7411
* 5259 5498
* 5142 5505
= 7414 5718
= 5505 1
* 1 7275
+ 64 7417
* 7418 112
* 5 17
* 17 597
* 5 7421
+ 7420 7422
* 7423 127
= 7424 1
* 64 112
* 7417 112
+ 7426 7427
* 7420 127
* 7422 127
+ 7429 7430
= 7431 1
+ 6709 7427
+ 6756 7430
= 7434 6785
= 7430 1
* 7275 112
* 1 7437
* 7421 127
* 5 7439
= 7440 59
= 7439 1
* 5 5560
* 597 127
* 17 7444
= 7445 70
spec 5571 112 5572
refl 7443
law 7448
subst 7446 5560 5565 7447 7449
* 7421 1
* 17 5569
= 7451 7452
spec 7248 590 7249
spec 7453 112 7454
subst 7442 7443 6717 7450 7455
refl 7438
law 7457
subst 7441 7437 6717 7456 7458
* 7422 1
* 5 7451
= 7460 7461
spec 85 7275 7279
spec 7462 112 7463
subst 7436 7438 6718 7459 7464
refl 7433
law 7466
subst 7435 7427 6718 7465 7467
+ 1 7430
= 7431 7469
* 7420 1
* 5 70
= 7471 7472
spec 85 5 7279
spec 7473 112 7474
refl 7428
law 7476
subst 7470 7426 6709 7475 7477
subst 7432 7433 7107 7468 7478
* 7423 1
+ 7471 7460
= 7480 7481
* 17 112
+ 7483 5
* 7484 1
* 7483 1
+ 7486 59
= 7485 7487
all 7488
spec 80 64 2368
spec 7489 7417 7490
spec 7482 112 7491
subst 7425 7428 7107 7479 7492
= 5505 7324
= 5504 1
+ 5 7275
* 7496 1
+ 17 7421
* 7498 5
= 7499 1
+ 59 7276
* 7421 5
+ 69 7502
= 7503 1
+ 64 7276
+ 7420 7502
+ 7420 1
= 7506 7507
= 7502 1
* 5 5580
* 5 597
* 17 7511
= 7512 1
* 64 590
spec 7473 590 7474
* 69 597
= 7516 5570
* 1 17
= 70 7518
spec 66 5 2368
spec 7519 1 7520
refl 1984
law 7522
subst 7517 59 64 7521 7523
= 1 7516
spec 7248 1 7249
spec 84 590 7526
subst 7525 1984 7510 7527 7523
subst 7513 1984 7514 7524 7528
subst 7513 7514 7417 7515 7529
* 17 7226
= 7531 70
spec 5571 1 5572
refl 7277
law 7534
subst 7532 5579 5580 7533 7535
spec 7453 1 7454
subst 7509 7277 7510 7536 7537
subst 7509 7510 7417 7530 7538
refl 7505
law 7540
subst 7508 7276 7417 7539 7541
+ 1 7502
= 7503 7543
refl 7501
law 7545
subst 7544 59 64 7521 7546
subst 7504 7505 7418 7542 7547
* 7498 1
+ 70 7451
= 7549 7550
* 135 1
+ 335 59
= 7552 7553
all 7554
spec 80 5 2368
spec 7555 7275 7556
spec 7551 1 7557
subst 7500 7501 7418 7548 7558
= 5504 64
= 4282 1
* 5142 5
* 5213 17
= 7563 1
+ 244 7284
* 597 17
+ 5537 7566
= 7567 1
+ 5 7284
+ 17 7566
= 7570 25
spec 5571 5 5572
refl 7569
law 7573
subst 7571 7284 7275 7572 7574
+ 1 7566
= 7567 7576
spec 56 5 2368
refl 7565
law 7579
subst 7577 244 5 7578 7580
subst 7568 7569 7496 7575 7581
spec 5754 5 5755
subst 7564 7565 7496 7582 7583
= 4282 7518
refl 1120
law 7586
subst 7585 848 5142 5250 7587
subst 7561 7562 7496 7584 7588
refl 5497
law 7590
subst 7560 1120 7496 7589 7591
subst 7495 7497 7418 7559 7592
subst 7494 5497 7418 7593 6703
subst 7416 7419 7107 7493 7594
refl 7413
law 7596
subst 7415 5498 7107 7595 7597
* 1 5505
= 5506 7599
refl 5499
law 7601
subst 7600 638 5259 5309 7602
subst 7106 7413 7108 7598 7603
subst 7106 7108 6740 7412 7604
refl 7103
law 7606
subst 7105 5499 6740 7605 7607
+ 1 5506
= 5507 7609
= 5503 1
+ 6720 6723
* 5142 7612
+ 6742 6744
* 5213 7614
= 7615 1
+ 7612 6730
+ 7614 1
+ 6742 6877
= 7618 7619
spec 7097 6723 7098
spec 7620 6730 7621
* 51 7612
* 590 7612
+ 7623 7624
* 51 7614
* 597 7614
+ 7626 7627
= 7628 1
+ 7612 7624
+ 7614 7627
= 7631 7618
= 7627 1
+ 6729 6726
spec 7019 6726 7020
* 590 6720
* 590 6723
+ 7636 7637
* 597 6742
* 597 6744
+ 7639 7640
= 7641 1
+ 6729 7637
+ 6751 7640
= 7644 7017
= 7640 1
* 590 6722
* 1 7647
* 597 6743
* 5 7649
= 7650 59
= 7649 1
* 590 6721
* 5 7653
* 597 6713
* 17 7655
= 7656 70
= 7655 1
* 590 446
* 127 7659
* 597 590
* 446 7661
= 7662 7282
spec 5571 446 5572
refl 7660
law 7665
subst 7663 7659 6713 7664 7666
* 6727 446
* 6749 1
* 446 5569
= 7669 7670
all 7295
spec 86 127 2368
spec 7672 590 7673
spec 7671 446 7674
* 7214 446
* 597 446
* 7677 590
= 7678 5580
spec 5571 127 5572
refl 7676
law 7681
subst 7679 7214 6727 7680 7682
= 1 7678
* 7677 1
* 597 7282
= 7685 7686
* 765 5
* 7688 1
* 765 59
= 7689 7690
all 7691
spec 86 590 2368
spec 7692 127 7693
spec 7687 446 7694
subst 7684 7676 7653 7695 7682
subst 7658 7676 7668 7683 7696
subst 7658 7668 7660 7675 7697
subst 7658 7660 6724 7667 7698
refl 7654
law 7700
subst 7657 7653 6724 7699 7701
* 7275 6721
spec 7453 6721 7454
* 7284 6721
* 7566 6713
* 1 6713
= 7706 7707
refl 7705
law 7709
subst 7708 7284 7275 7572 7710
= 1 7706
* 7566 1
* 597 70
= 7713 7714
spec 7692 5 7693
spec 7715 6721 7716
subst 7712 7705 7647 7717 7710
subst 7652 7705 7703 7711 7718
subst 7652 7703 7654 7704 7719
subst 7652 7654 6725 7702 7720
refl 7648
law 7722
subst 7651 7647 6725 7721 7723
* 5580 6722
* 7511 1
* 5 5569
= 7726 7727
spec 85 590 7279
spec 7728 6722 7729
* 5579 6722
* 7226 6743
* 1 6743
= 7732 7733
refl 7731
law 7735
subst 7734 5579 5580 7533 7736
= 1 7732
spec 7692 1 7693
spec 7229 6722 7739
subst 7738 7731 7637 7740 7736
subst 7646 7731 7725 7737 7741
subst 7646 7725 7648 7730 7742
subst 7646 7648 6726 7724 7743
refl 7643
law 7745
subst 7645 7637 6726 7744 7746
+ 1 7640
= 7641 7748
= 7639 1
* 590 6719
* 1 7751
* 597 5524
* 5 7753
= 7754 59
= 7753 1
* 5 7214
* 17 7677
= 7758 70
refl 7757
law 7760
subst 7759 7214 6727 7680 7761
* 7275 127
spec 7453 127 7454
* 7284 127
* 7566 446
= 7766 7273
refl 7765
law 7768
subst 7767 7284 7275 7572 7769
= 1 7766
spec 7715 127 7716
subst 7771 7765 7751 7772 7769
subst 7756 7765 7763 7770 7773
subst 7756 7763 7757 7764 7774
subst 7756 7757 6728 7762 7775
refl 7752
law 7777
subst 7755 7751 6728 7776 7778
* 5580 6719
spec 7728 6719 7729
* 5579 6719
* 7226 5524
* 1 5524
= 7783 7784
refl 7782
law 7786
subst 7785 5579 5580 7533 7787
= 1 7783
spec 7229 6719 7739
subst 7789 7782 7636 7790 7787
subst 7750 7782 7780 7788 7791
subst 7750 7780 7752 7781 7792
subst 7750 7752 6729 7779 7793
refl 7638
law 7795
subst 7749 7636 6729 7794 7796
subst 7642 7643 7634 7747 7797
* 597 6803
+ 7639 5569
= 7799 7800
* 765 8
* 765 1
+ 7688 7803
= 7802 7804
all 7805
spec 74 590 2368
spec 7806 6720 7807
spec 7801 6723 7808
subst 7633 7638 7634 7798 7809
subst 7633 7634 6730 7635 7810
refl 7630
law 7812
subst 7632 7624 6730 7811 7813
+ 1 7627
= 7628 7815
= 7626 1
* 51 6720
* 51 6723
+ 7818 7819
* 51 6742
* 51 6744
+ 7821 7822
= 7823 1
+ 6720 7819
+ 6742 7822
= 7826 6803
spec 56 6723 2368
refl 7825
law 7829
subst 7827 7819 6723 7828 7830
+ 1 7822
= 7823 7832
spec 56 6720 2368
refl 7820
law 7835
subst 7833 7818 6720 7834 7836
subst 7824 7825 7612 7831 7837
* 51 6803
+ 7821 55
= 7839 7840
spec 7401 6720 7402
spec 7841 6723 7842
subst 7817 7820 7612 7838 7843
refl 7625
law 7845
subst 7816 7623 7612 7844 7846
subst 7629 7630 7617 7814 7847
spec 5754 7612 5755
subst 7616 7625 7617 7848 7849
subst 7616 7617 6732 7622 7850
* 5142 5495
* 5213 5502
= 7853 5752
= 5502 1
* 1 7240
+ 64 7856
* 7857 127
* 5 5525
+ 7420 7859
* 7860 446
= 7861 1
* 64 127
* 7856 127
+ 7863 7864
* 7420 446
* 7859 446
+ 7866 7867
= 7868 1
+ 6720 7864
+ 6742 7867
= 7871 6803
= 7867 1
* 7240 127
* 1 7874
* 5525 446
* 5 7876
= 7877 59
= 7876 1
* 446 127
* 5 7880
* 17 7659
= 7882 70
spec 5581 127 5582
refl 7881
law 7885
subst 7883 7880 6721 7884 7886
spec 7244 127 7250
subst 7879 7881 6722 7887 7888
refl 7875
law 7890
subst 7878 7874 6722 7889 7891
* 7859 1
* 5 7242
= 7893 7894
spec 85 7240 7279
spec 7895 127 7896
subst 7873 7875 6723 7892 7897
refl 7870
law 7899
subst 7872 7864 6723 7898 7900
+ 1 7867
= 7868 7902
spec 7473 127 7474
refl 7865
law 7905
subst 7903 7863 6720 7904 7906
subst 7869 7870 7612 7901 7907
* 7860 1
+ 7471 7893
= 7909 7910
spec 7489 7856 7490
spec 7911 127 7912
subst 7862 7865 7612 7908 7913
= 5502 7273
= 5501 1
+ 1 7273
* 5 7917
* 17 7496
= 7919 1
* 5 7273
+ 59 7921
* 17 7275
+ 69 7923
= 7924 1
+ 64 7921
+ 7420 7923
= 7927 7507
= 7923 1
* 64 446
spec 7473 446 7474
* 69 590
= 7932 5580
refl 1373
law 7934
subst 7933 59 64 7521 7935
= 1 7932
spec 84 446 7526
subst 7937 1373 7921 7938 7935
subst 7929 1373 7930 7936 7939
subst 7929 7930 7856 7931 7940
refl 7926
law 7942
subst 7928 7921 7856 7941 7943
+ 1 7923
= 7924 7945
refl 7922
law 7947
subst 7946 59 64 7521 7948
subst 7925 7926 7857 7944 7949
* 112 8
+ 148 335
= 7951 7952
all 7953
spec 74 5 2368
spec 7954 1 7955
spec 72 7273 7956
subst 7920 7922 7857 7950 7957
= 5501 70
= 1120 1
* 5259 1
= 7562 1
+ 55 7282
= 7565 1
+ 1 7282
= 7569 8
refl 7965
law 7967
subst 7966 7282 7273 7288 7968
+ 1 7284
= 7565 7970
spec 56 1 2368
refl 7963
law 7973
subst 7971 55 1 7972 7974
subst 7964 7965 7917 7969 7975
spec 5720 1 5721
subst 7962 7963 7917 7976 7977
= 1120 64
refl 4279
law 7980
subst 7979 638 5259 5309 7981
subst 7960 7961 7917 7978 7982
refl 5494
law 7984
subst 7959 4279 7917 7983 7985
subst 7916 7918 7857 7958 7986
subst 7915 5494 7857 7987 6450
subst 7855 7858 7612 7914 7988
refl 7852
law 7990
subst 7854 5495 7612 7989 7991
* 1 5502
= 5503 7993
refl 5496
law 7995
subst 7994 848 5142 5250 7996
subst 7611 7852 7613 7992 7997
subst 7611 7613 6732 7851 7998
refl 5500
law 8000
subst 7610 5496 6732 7999 8001
subst 5508 7103 6741 7608 8002
subst 5508 6741 6736 7102 8003
subst 6737 5500 6736 8004 8001
* 5 6713
* 1 8006
+ 8007 7417
+ 7856 8008
+ 64 8009
+ 112 127
* 8010 8011
* 17 6745
* 5 8013
+ 8014 7422
+ 7859 8015
+ 7420 8016
+ 127 446
* 8017 8018
= 8019 1
+ 6709 6720
+ 8021 6772
+ 6756 6742
+ 8023 6777
= 8024 1
+ 8023 1
= 8026 6837
spec 7161 6720 7162
spec 8027 6772 8028
subst 8025 6782 6736 6835 8029
* 64 8011
* 8009 8011
+ 8031 8032
* 7420 8018
* 8016 8018
+ 8034 8035
= 8036 1
+ 8021 8032
+ 8023 8035
= 8039 8026
= 8035 1
+ 6712 6723
+ 8042 6849
+ 6758 6744
+ 8044 6854
= 8045 1
+ 8044 1
= 8047 6903
* 112 6749
* 17 8049
+ 8050 5
+ 8051 1
+ 8050 8
= 8052 8053
all 8054
spec 23 6712 2368
spec 8055 6723 8056
spec 8048 6849 8057
subst 8046 6866 6772 6901 8058
* 7856 8011
* 8008 8011
+ 8060 8061
* 7859 8018
* 8015 8018
+ 8063 8064
= 8065 1
+ 8042 8061
+ 8044 8064
= 8068 8047
= 8064 1
+ 6716 6726
+ 8071 6923
+ 6761 6748
+ 8073 6928
= 8074 1
+ 8073 1
= 8076 6971
* 446 6955
* 112 8078
* 17 8079
+ 8080 5
+ 8081 1
+ 8080 8
= 8082 8083
all 8084
spec 23 6716 2368
spec 8085 6726 8086
spec 8077 6923 8087
subst 8075 6947 6849 6969 8088
* 8007 8011
* 7417 8011
+ 8090 8091
* 8014 8018
* 7422 8018
+ 8093 8094
= 8095 1
+ 8071 8091
+ 8073 8094
= 8098 8076
= 8094 1
* 7417 127
+ 7427 8101
* 7422 446
+ 7430 8103
= 8104 1
+ 6718 8101
+ 6764 8103
= 8107 6801
= 8103 1
* 1 7763
* 7421 446
* 5 8111
= 8112 59
= 8111 1
subst 8114 7757 6728 7762 7764
refl 8110
law 8116
subst 8113 7763 6728 8115 8117
spec 7462 127 7463
subst 8109 8110 6729 8118 8119
refl 8106
law 8121
subst 8108 8101 6729 8120 8122
+ 1 8103
= 8104 8124
refl 8102
law 8126
subst 8125 7427 6718 7465 8127
subst 8105 8106 6923 8123 8128
* 7422 128
+ 7430 7460
= 8130 8131
* 112 765
* 17 8133
* 8134 8
* 8134 5
* 8134 1
+ 8136 8137
= 8135 8138
all 8139
spec 74 7417 2368
spec 8140 112 8141
spec 8132 127 8142
subst 8100 8102 6923 8129 8143
refl 8097
law 8145
subst 8099 8091 6923 8144 8146
+ 1 8094
= 8095 8148
= 8093 1
* 8007 112
* 8007 127
+ 8151 8152
* 8014 127
* 8014 446
+ 8154 8155
= 8156 1
+ 6716 8152
+ 6761 8155
= 8159 6799
= 8155 1
* 8006 127
* 1 8162
* 8013 446
* 5 8164
= 8165 59
= 8164 1
* 6713 127
* 5 8168
* 6745 446
* 17 8170
= 8171 70
= 8170 1
* 446 6727
* 590 6749
= 8175 1
* 6721 590
* 6713 1
* 446 5579
= 8178 8179
spec 7672 446 7673
spec 8180 590 8181
* 7880 590
* 7659 597
= 8184 5570
refl 8183
law 8186
subst 8185 7880 6721 7884 8187
= 1 8184
* 7659 1
* 590 7282
= 8190 8191
spec 7230 127 7231
spec 8192 590 8193
subst 8189 8183 8174 8194 8187
subst 8176 8183 8177 8188 8195
subst 8176 8177 6724 8182 8196
* 446 7214
* 590 7677
= 8199 5579
refl 8198
law 8201
subst 8200 7214 6727 7680 8202
* 6745 1
* 590 5569
= 8204 8205
spec 7230 590 7231
spec 8206 127 8207
subst 8173 8198 8174 8203 8208
subst 8173 8174 6724 8197 8209
refl 8169
law 8211
subst 8172 8168 6724 8210 8212
* 8013 1
* 17 8204
= 8214 8215
spec 7248 6713 7249
spec 8216 127 8217
subst 8167 8169 6725 8213 8218
refl 8163
law 8220
subst 8166 8162 6725 8219 8221
* 8014 1
* 5 8214
= 8223 8224
spec 85 8006 7279
spec 8225 127 8226
subst 8161 8163 6726 8222 8227
refl 8158
law 8229
subst 8160 8152 6726 8228 8230
+ 1 8155
= 8156 8232
= 8154 1
* 8006 112
* 1 8235
* 8013 127
* 5 8237
= 8238 59
= 8237 1
* 6713 112
* 5 8241
* 6745 127
* 17 8243
= 8244 70
= 8243 1
* 446 5560
* 590 7444
= 8248 5579
refl 8247
law 8250
subst 8249 5560 5565 7447 8251
spec 8206 112 8207
subst 8246 8247 7194 8252 8253
subst 8246 7194 6714 7236 8254
refl 8242
law 8256
subst 8245 8241 6714 8255 8257
spec 8216 112 8217
subst 8240 8242 6715 8258 8259
refl 8236
law 8261
subst 8239 8235 6715 8260 8262
spec 8225 112 8226
subst 8234 8236 6716 8263 8264
refl 8153
law 8266
subst 8233 8151 6716 8265 8267
subst 8157 8158 8071 8231 8268
* 8014 128
+ 8154 8223
= 8270 8271
* 112 6955
* 17 8273
* 8274 8
* 8274 5
* 8274 1
+ 8276 8277
= 8275 8278
all 8279
spec 74 8007 2368
spec 8280 112 8281
spec 8272 127 8282
subst 8150 8153 8071 8269 8283
refl 8092
law 8285
subst 8149 8090 8071 8284 8286
subst 8096 8097 8072 8147 8287
* 8015 1
+ 8223 7460
= 8289 8290
+ 8274 5
* 8292 1
+ 8277 59
= 8293 8294
all 8295
spec 80 8007 2368
spec 8296 7417 8297
spec 8291 8011 8298
subst 8070 8092 8072 8288 8299
subst 8070 8072 6849 8089 8300
refl 8067
law 8302
subst 8069 8061 6849 8301 8303
+ 1 8064
= 8065 8305
= 8063 1
* 7856 112
+ 8308 7864
* 7859 127
+ 8310 7867
= 8311 1
+ 6712 7864
+ 6758 7867
= 8314 6792
refl 8313
law 8316
subst 8315 7864 6723 7898 8317
= 8311 7902
= 8310 1
* 1 7320
* 5525 127
* 5 8322
= 8323 59
= 8322 1
subst 8325 7314 6711 7319 7321
refl 8321
law 8327
subst 8324 7320 6711 8326 8328
spec 7895 112 7896
subst 8320 8321 6712 8329 8330
refl 8309
law 8332
subst 8319 8308 6712 8331 8333
subst 8312 8313 8042 8318 8334
* 7859 128
+ 8310 7893
= 8336 8337
* 17 5645
* 8339 8
* 8339 5
* 8339 1
+ 8341 8342
= 8340 8343
all 8344
spec 74 7856 2368
spec 8345 112 8346
spec 8338 127 8347
subst 8307 8309 8042 8335 8348
refl 8062
law 8350
subst 8306 8060 8042 8349 8351
subst 8066 8067 8043 8304 8352
* 8016 1
+ 7893 8289
= 8354 8355
+ 8339 5
* 8357 1
+ 8342 59
= 8358 8359
all 8360
spec 80 7856 2368
spec 8361 8008 8362
spec 8356 8011 8363
subst 8041 8062 8043 8353 8364
subst 8041 8043 6772 8059 8365
refl 8038
law 8367
subst 8040 8032 6772 8366 8368
+ 1 8035
= 8036 8370
= 8034 1
+ 7426 7863
+ 7429 7866
= 8374 1
+ 6709 7863
+ 6756 7866
= 8377 6785
refl 8376
law 8379
subst 8378 7863 6720 7904 8380
+ 1 7866
= 8374 8382
refl 8373
law 8384
subst 8383 7426 6709 7475 8385
subst 8375 8376 8021 8381 8386
* 7420 128
+ 7429 7471
= 8388 8389
* 7483 8
* 7483 5
+ 8392 7486
= 8391 8393
all 8394
spec 74 64 2368
spec 8395 112 8396
spec 8390 127 8397
subst 8372 8373 8021 8387 8398
refl 8033
law 8400
subst 8371 8031 8021 8399 8401
subst 8037 8038 8022 8369 8402
* 8017 1
+ 7471 8354
= 8404 8405
spec 7489 8009 7490
spec 8406 8011 8407
subst 8020 8033 8022 8403 8408
subst 8020 8022 6736 8030 8409
* 8010 1696
* 8017 1655
= 8412 8404
+ 1 446
= 2379 8414
spec 15 127 2368
spec 8415 112 8416
refl 8411
law 8418
subst 8413 1696 8011 8417 8419
* 1 1655
= 5492 8421
= 5491 1
* 7496 7917
* 7498 7496
= 8425 1
+ 7857 8008
+ 7860 1
+ 7859 1
+ 7420 8429
= 8428 8430
+ 7484 1
+ 7483 8
= 8432 8433
all 8434
spec 23 64 2368
spec 8435 7856 8436
spec 8431 8008 8437
* 7275 7917
+ 7918 8439
* 7421 7496
+ 7919 8441
= 8442 1
+ 7857 8439
+ 7860 8441
= 8445 8428
= 8441 1
+ 7417 8007
+ 7422 1
+ 1 7422
= 8449 8450
spec 15 7417 2368
spec 8451 8007 8452
* 7275 7273
+ 7276 8454
* 7421 7275
+ 7502 8456
= 8457 1
+ 7417 8454
+ 7422 8456
= 8460 8449
= 8456 1
* 5 7707
* 5 6745
* 17 8464
= 8465 1
* 64 6713
spec 7473 6713 7474
* 59 6713
* 69 6745
* 1 6745
= 8470 8471
refl 8469
law 8473
subst 8472 59 64 7521 8474
= 1 8470
spec 84 6713 7526
subst 8476 8469 8463 8477 8474
subst 8466 8469 8467 8475 8478
subst 8466 8467 8007 8468 8479
* 590 7273
* 5 8481
* 597 7275
* 17 8483
= 8484 70
= 8483 1
* 1 7659
* 5 7661
= 8488 59
refl 8487
law 8490
subst 8489 7659 6713 7664 8491
* 5580 446
spec 7728 446 7729
* 5579 446
* 7226 590
= 8496 5580
refl 8495
law 8498
subst 8497 5579 5580 7533 8499
= 1 8496
spec 7229 446 7739
subst 8501 8495 8481 8502 8499
subst 8486 8495 8493 8500 8503
subst 8486 8493 8487 8494 8504
subst 8486 8487 7707 8492 8505
refl 8482
law 8507
subst 8485 8481 7707 8506 8508
spec 7453 7273 7454
subst 8462 8482 8463 8509 8510
subst 8462 8463 8007 8480 8511
refl 8459
law 8513
subst 8461 8454 8007 8512 8514
+ 1 8456
= 8457 8516
refl 8455
law 8518
subst 8517 7276 7417 7539 8519
subst 8458 8459 8448 8515 8520
* 7421 8
+ 7502 7451
= 8522 8523
* 8133 8
* 8133 5
* 8133 1
+ 8526 8527
= 8525 8528
all 8529
spec 74 7275 2368
spec 8530 1 8531
spec 8524 7273 8532
subst 8447 8455 8448 8521 8533
subst 8447 8448 8008 8453 8534
refl 8444
law 8536
subst 8446 8439 8008 8535 8537
+ 1 8441
= 8442 8539
refl 8440
law 8541
subst 8540 7918 7857 7958 8542
subst 8443 8444 8427 8538 8543
spec 7551 7917 7557
subst 8426 8440 8427 8544 8545
subst 8426 8427 8010 8438 8546
* 7496 4279
* 7498 1120
= 8549 7549
refl 8548
law 8551
subst 8550 4279 7917 7983 8552
* 1 1120
= 5491 8554
refl 4280
law 8556
subst 8555 1120 7496 7589 8557
subst 8423 8548 8424 8553 8558
subst 8423 8424 8010 8547 8559
refl 4281
law 8561
subst 8422 4280 8010 8560 8562
subst 5493 8411 8012 8420 8563
subst 5493 8012 6736 8410 8564
subst 5493 6736 5500 8005 8565
subst 5493 5500 4282 6707 8566
mp 4283 5490 8567
mp 4278 2368 8568
intro 8569
gen 8570
mp 4185 4186 8571
intro 8572
dne 8573
mp 4245 2368 8574
intro 8575
gen 8576
mp 4185 4186 8577
intro 8578
dne 8579
mp 4211 2368 8580
intro 8581
gen 8582
mp 4185 4186 8583
intro 8584
dne 8585
intro 8586
intro 8587
intro 8588
gen 8589
gen 8590
gen 8591
gen 8592
gen 8593
mp 1693 4159 8594
intro 8595
spec 181 590 2368
= 2948 5
imp 8598 89
all 8599
imp 8600 89
= 2608 5
imp 8602 89
all 8603
imp 8604 89
imp 8601 8605
imp 2946 8606
= 3102 17
imp 8608 89
all 8609
imp 8610 89
= 3102 5
imp 8612 89
all 8613
imp 8614 89
imp 108 8615
imp 8611 8616
all 8617
spec 125 848 2368
spec 8618 446 8619
spec 8607 590 8620
mp 1027 8621 2368
spec 1032 112 2368
mp 1178 8623 2368
intro 8624
mp 1034 8622 8625
mp 4046 8597 8626
intro 8627
dne 8628
intro 8629
mp 1029 2368 8630
+ 765 590
= 8632 798
imp 5458 2090
imp 8634 89
imp 8635 89
imp 2433 8636
imp 8637 89
imp 8638 89
imp 2409 8639
imp 8640 89
imp 8641 89
imp 8633 8642
imp 8643 89
imp 8644 89
all 8645
imp 8646 89
imp 8647 89
all 8648
imp 8649 89
imp 8650 89
all 8651
imp 8652 89
spec 1170 112 2368
+ 597 446
= 8655 765
= 1023 1468
imp 8657 89
all 8658
imp 8659 89
+ 1473 597
= 17 8661
imp 8662 89
all 8663
imp 8664 89
imp 8665 89
imp 8660 8666
imp 8667 89
imp 8668 89
imp 1465 8669
imp 8670 89
imp 8671 89
imp 258 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
imp 8677 89
all 8678
imp 8679 89
imp 6024 89
imp 4183 8681
imp 8682 89
imp 8683 89
imp 1517 8684
imp 8685 89
imp 8686 89
imp 8680 8687
imp 8688 89
imp 8689 89
imp 8656 8690
imp 8691 89
imp 8692 89
all 8693
imp 8694 89
imp 8695 89
all 8696
imp 8697 89
spec 8651 17 2368
= 2491 597
= 2153 1323
imp 8701 89
all 8702
imp 8703 89
+ 1328 590
= 17 8705
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 8704 8710
imp 8711 89
imp 8712 89
imp 1320 8713
imp 8714 89
imp 8715 89
imp 258 8716
imp 8717 89
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
= 740 1706
imp 8725 89
all 8726
imp 8727 89
+ 1711 112
= 17 8729
imp 8730 89
all 8731
imp 8732 89
imp 8733 89
imp 8728 8734
imp 8735 89
imp 8736 89
imp 1704 8737
imp 8738 89
imp 8739 89
imp 258 8740
imp 8741 89
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 5891 89
imp 8748 8749
imp 8750 89
imp 8751 89
imp 1214 8752
imp 8753 89
imp 8754 89
imp 8724 8755
imp 8756 89
imp 8757 89
imp 8700 8758
imp 8759 89
imp 8760 89
all 8761
imp 8762 89
spec 8696 5 2368
spec 8761 1 2368
mp 1178 2368 2368
mp 1214 2368 2368
mp 1249 2368 2368
mp 1146 2368 2368
mp 1251 8769 2368
intro 8770
mp 1271 8768 8771
intro 8772
mp 1274 8767 8773
intro 8774
mp 1277 8766 8775
intro 8776
mp 1280 8765 8777
intro 8778
mp 8763 8764 8779
intro 8780
mp 8698 8699 8781
intro 8782
mp 8653 8654 8783
intro 8784
intro 8785
mp 1173 8631 8786
intro 8787
intro 8788
intro 8789
intro 8790
intro 8791
intro 8792
gen 8793
gen 8794
gen 8795
gen 8796
gen 8797
gen 8798
gen 8799
mp 1445 8596 8800
intro 8801
= 127 112
imp 1146 89
all 8804
spec 892 17 2368
= 446 127
= 69 193
imp 8808 89
all 8809
= 59 0
imp 8811 89
spec 198 59 2368
= 0 59
= 0 1
imp 8815 89
imp 326 8816
spec 189 0 2368
spec 8817 59 8818
= 313 148
imp 8820 89
all 8821
imp 8822 89
imp 326 8823
imp 571 8824
spec 333 5 2368
spec 8825 1 8826
imp 5402 326
spec 991 590 2368
spec 8828 5 8829
mp 1372 8830 2368
mp 322 8827 8831
imp 8748 326
spec 991 112 2368
spec 8833 1 8834
mp 1146 8835 2368
mp 326 8832 8836
mp 330 8819 8837
= 1 69
refl 59
law 8840
subst 8839 59 0 2368 8841
mp 8814 8838 8842
intro 8843
mp 8812 8813 8844
= 590 446
* 590 193
* 446 193
= 8847 8848
* 597 193
= 8850 8847
= 597 590
imp 8851 8852
* 765 193
= 8854 221
= 765 5
imp 8855 8856
all 8857
spec 229 590 2368
spec 8858 446 8859
spec 8853 1 8860
= 5569 5579
* 597 430
= 8863 1
* 446 69
* 430 597
= 8866 1
= 127 1
* 69 446
* 430 590
= 8870 1
* 590 430
= 1 8872
= 8872 1
* 446 7420
* 590 7483
= 8876 1
* 5 5557
* 17 5560
= 8879 70
refl 8878
law 8881
subst 8880 5557 5524 5583 8882
* 7240 17
spec 7244 17 7250
* 7204 17
* 5558 112
= 8887 5635
refl 8886
law 8889
subst 8888 7204 7240 7256 8890
= 1 8887
spec 7263 17 7264
subst 8892 8886 8875 8893 8890
subst 8877 8886 8884 8891 8894
subst 8877 8884 8878 8885 8895
subst 8877 8878 6742 8883 8896
= 8872 5579
= 335 5635
spec 66 17 2368
spec 8899 5 8900
refl 8865
law 8902
subst 8898 69 7420 8901 8903
subst 8874 8875 6742 8897 8904
subst 8873 8865 6742 8905 8903
* 17 335
= 7486 8907
spec 7248 17 7249
spec 8908 446 8909
= 8870 5580
refl 8869
law 8912
subst 8911 69 7420 8901 8913
subst 8871 7866 6742 8910 8914
subst 8871 6742 8865 8906 8915
= 1 8870
= 2903 765
+ 765 446
= 8919 798
* 335 590
= 8921 127
imp 4183 8922
imp 5889 8923
imp 6023 8924
imp 8920 8925
imp 5997 8926
+ 798 590
= 8928 1036
= 2608 1050
imp 8930 89
all 8931
imp 8932 89
+ 1055 765
= 17 8934
imp 8935 89
all 8936
imp 8937 89
imp 8938 89
imp 8933 8939
imp 8940 89
imp 8941 89
imp 1045 8942
imp 8943 89
imp 8944 89
imp 258 8945
imp 8946 89
imp 8947 89
all 8948
imp 8949 89
imp 8950 89
all 8951
imp 8952 89
= 2088 446
imp 5458 8954
imp 1112 8955
imp 8953 8956
imp 8929 8957
imp 6131 8958
all 8959
+ 1036 597
= 8961 1179
imp 5402 1148
imp 2978 8963
imp 2652 8964
imp 8962 8965
imp 6241 8966
all 8967
all 8968
= 798 0
imp 6254 8970
* 59 1047
= 8972 17
imp 8973 89
imp 1146 8974
imp 8975 89
imp 8976 89
imp 6320 8977
imp 8978 89
imp 8979 89
imp 6296 8980
imp 8981 89
imp 8982 89
imp 6262 8983
imp 8984 89
imp 8985 89
all 8986
imp 8987 89
imp 8988 89
all 8989
imp 8990 89
imp 8991 89
all 8992
imp 8993 89
imp 8994 89
all 8995
imp 8996 89
imp 6260 8997
imp 8998 89
imp 8971 8999
imp 9000 89
imp 1146 5835
imp 5833 9002
imp 3147 9003
imp 5809 9004
imp 9001 9005
all 9006
all 9007
all 9008
= 6353 1047
imp 9010 89
all 9011
imp 9012 89
imp 9013 1028
+ 1047 1
= 9015 1076
imp 9016 89
all 9017
imp 9018 89
+ 2284 112
= 9020 3113
= 637 6271
imp 9022 89
all 9023
imp 9024 89
+ 6276 127
= 17 9026
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 9025 9031
imp 9032 89
imp 9033 89
imp 6269 9034
imp 9035 89
imp 9036 89
imp 258 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9042 89
all 9043
imp 9044 89
imp 9045 1152
imp 9046 89
imp 9047 89
imp 6397 9048
imp 9049 89
imp 9050 89
imp 9021 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
all 9060
imp 9061 89
imp 9062 89
all 9063
imp 9064 89
imp 9019 9065
imp 9066 89
imp 9014 9067
imp 9068 89
imp 5967 1252
imp 5943 9070
imp 5909 9071
imp 9069 9072
all 9073
all 9074
all 9075
all 9076
+ 2160 1
= 9078 590
imp 9079 89
all 9080
imp 9081 89
imp 9082 1028
= 1030 1038
imp 9084 89
all 9085
imp 9086 89
= 1035 4572
v n23
= 169 9089
imp 9090 89
all 9091
imp 9092 89
imp 9093 297
all 9094
all 9095
* 4937 5
s 9097
= 1046 9098
imp 9099 89
all 9100
imp 9101 89
* 1 9098
+ 9103 446
= 17 9104
imp 9105 89
all 9106
imp 9107 89
imp 9108 89
imp 9102 9109
imp 9110 89
imp 9111 89
imp 9096 9112
imp 9113 89
imp 9114 89
imp 258 9115
imp 9116 89
imp 9117 89
all 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 1155
imp 9124 89
imp 9125 89
imp 9088 9126
imp 9127 89
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
all 9132
imp 9133 89
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
all 9138
imp 9139 89
imp 9087 9140
imp 9141 89
imp 9083 9142
imp 9143 89
= 1177 1076
imp 6077 1253
imp 9145 9146
imp 9144 9147
all 9148
all 9149
all 9150
all 9151
all 9152
spec 1262 765 2368
spec 9153 597 9154
spec 9077 446 9155
spec 9009 127 9156
spec 8969 112 9157
spec 8960 17 9158
spec 8927 5 9159
mp 5863 9160 2368
mp 8918 9161 2368
mp 5889 9162 2368
mp 1348 9163 2368
mp 1755 9164 2368
subst 8917 8869 112 9165 8913
subst 8868 8869 8865 8916 9166
imp 5801 5901
imp 5833 5973
imp 9169 89
imp 9170 89
imp 3147 9171
imp 9172 89
imp 9173 89
imp 5809 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
imp 5807 9188
imp 9189 89
imp 9168 9190
imp 9191 89
imp 5900 6035
imp 5967 6107
imp 9194 89
imp 9195 89
imp 5943 9196
imp 9197 89
imp 9198 89
imp 5909 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
all 9208
imp 9209 89
imp 9210 89
all 9211
imp 9212 89
imp 5907 9213
imp 9214 89
imp 9193 9215
imp 9216 89
* 335 597
= 9218 127
imp 4183 9219
imp 5889 9220
imp 6023 9221
imp 8920 9222
imp 9217 9223
imp 6034 6145
imp 6101 6217
imp 9226 89
imp 9227 89
imp 6077 9228
imp 9229 89
imp 9230 89
imp 6043 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 6041 9245
imp 9246 89
imp 9225 9247
imp 9248 89
= 1147 446
imp 5458 9250
imp 1112 9251
imp 8953 9252
imp 8929 9253
imp 9249 9254
all 9255
imp 6144 8970
imp 6211 8977
imp 9258 89
imp 9259 89
imp 6187 9260
imp 9261 89
imp 9262 89
imp 6153 9263
imp 9264 89
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 6151 9277
imp 9278 89
imp 9257 9279
imp 9280 89
imp 5402 5835
imp 2978 9282
imp 2652 9283
imp 8962 9284
imp 9281 9285
all 9286
all 9287
= 1036 0
imp 6254 9289
* 59 1076
= 9291 17
imp 9292 89
imp 1146 9293
imp 9294 89
imp 9295 89
imp 6320 9296
imp 9297 89
imp 9298 89
imp 6296 9299
imp 9300 89
imp 9301 89
imp 6262 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 9310 89
all 9311
imp 9312 89
imp 9313 89
all 9314
imp 9315 89
imp 6260 9316
imp 9317 89
imp 9290 9318
imp 9319 89
imp 1146 5969
imp 5833 9321
imp 3147 9322
imp 5809 9323
imp 9320 9324
all 9325
all 9326
all 9327
spec 9077 590 9155
spec 9328 127 9329
spec 9288 112 9330
spec 9256 17 9331
spec 9224 5 9332
mp 9192 9333 2368
mp 8918 9334 2368
mp 5889 9335 2368
mp 1348 9336 2368
mp 1755 9337 2368
subst 8867 112 8865 9167 9338
= 1 8866
* 7420 590
spec 8908 590 8909
= 8866 5570
refl 7932
law 9344
subst 9343 69 7420 8901 9345
subst 8867 9341 7859 9342 9346
subst 9340 7932 7859 9347 9345
* 590 7420
* 597 7483
= 9350 1
* 5 5558
* 17 5561
= 9353 70
refl 9352
law 9355
subst 9354 5558 5525 5573 9356
* 7275 17
spec 7453 17 7454
* 7284 17
* 7566 112
= 9361 5635
refl 9360
law 9363
subst 9362 7284 7275 7572 9364
= 1 9361
spec 7715 17 7716
subst 9366 9360 9349 9367 9364
subst 9351 9360 9358 9365 9368
subst 9351 9358 9352 9359 9369
subst 9351 9352 7859 9357 9370
= 8863 5569
* 590 69
refl 9373
law 9374
subst 9372 69 7420 8901 9375
subst 8864 9349 7859 9371 9376
subst 8864 7859 7932 9348 9377
subst 8864 7932 8865 9339 9378
subst 8862 69 193 2368 9379
mp 8849 8861 9380
mp 8846 2368 9381
intro 9382
gen 9383
mp 8810 8845 9384
intro 9385
dne 9386
mp 8807 2368 9387
intro 9388
gen 9389
mp 8805 8806 9390
intro 9391
dne 9392
mp 8803 2368 9393
intro 9394
gen 9395
mp 4185 4186 9396
intro 9397
dne 9398
mp 2757 2368 9399
intro 9400
gen 9401
mp 4185 4186 9402
intro 9403
dne 9404
mp 37 2368 9405
intro 9406
gen 9407
mp 1310 2782 9408
intro 9409
dne 9410
mp 104 2368 9411
intro 9412
spec 3714 1 3715
mp 1305 9414 2368
mp 1427 9415 2368
subst 3588 1 0 9416 3641
subst 3427 0 1 9417 3718
mp 104 2368 9418
intro 9419
mp 2756 9413 9420
intro 9421
dne 9422
intro 9423
intro 9424
gen 9425
gen 9426
gen 9427
gen 9428
mp 1433 8802 9429
intro 9430
mp 1268 2368 2368
intro 9432
intro 9433
mp 1295 2368 9434
intro 9435
dne 9436
mp 1267 9437 2368
intro 9438
intro 9439
gen 9440
gen 9441
gen 9442
mp 1301 9431 9443
intro 9444
mp 1173 2368 2368
intro 9446
intro 9447
mp 1175 2368 9448
intro 9449
dne 9450
mp 1034 9451 8625
= 8869 112
= 8870 127
* 127 112
* 9455 597
= 9456 446
* 7880 765
= 9458 590
* 7659 798
= 9460 1
= 1 597
= 3102 1050
imp 9463 89
all 9464
imp 9465 89
+ 1055 798
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9466 9472
imp 9473 89
imp 9474 89
imp 1045 9475
imp 9476 89
imp 9477 89
imp 258 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
= 4703 2627
imp 9487 89
all 9488
imp 9489 89
+ 2632 1036
= 17 9491
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
imp 9490 9496
imp 9497 89
imp 9498 89
imp 2625 9499
imp 9500 89
imp 9501 89
imp 258 9502
imp 9503 89
imp 9504 89
all 9505
imp 9506 89
imp 9507 89
all 9508
imp 9509 89
= 740 2627
imp 9511 89
all 9512
imp 9513 89
+ 2632 112
= 17 9515
imp 9516 89
all 9517
imp 9518 89
imp 9519 89
imp 9514 9520
imp 9521 89
imp 9522 89
imp 2625 9523
imp 9524 89
imp 9525 89
imp 258 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
imp 9531 89
all 9532
imp 9533 89
= 597 1
imp 9534 9535
imp 9510 9536
= 740 3122
imp 9538 89
all 9539
imp 9540 89
+ 3127 112
= 17 9542
imp 9543 89
all 9544
imp 9545 89
imp 9546 89
imp 9541 9547
imp 9548 89
imp 9549 89
imp 3120 9550
imp 9551 89
imp 9552 89
imp 258 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
all 9559
imp 9560 89
imp 9561 104
imp 5967 9562
all 9563
spec 1020 1036 2368
spec 9564 590 9565
spec 9537 17 9566
mp 9486 9567 2368
mp 1075 9568 2368
refl 590
law 9570
subst 9462 590 17 9569 9571
* 7273 798
= 9573 112
= 1 590
= 2608 1087
imp 9576 89
all 9577
imp 9578 89
+ 1092 765
= 17 9580
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 9579 9585
imp 9586 89
imp 9587 89
imp 1083 9588
imp 9589 89
imp 9590 89
imp 258 9591
imp 9592 89
imp 9593 89
all 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
= 740 1050
imp 9600 89
all 9601
imp 9602 89
+ 1055 112
= 17 9604
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 9603 9609
imp 9610 89
imp 9611 89
imp 1045 9612
imp 9613 89
imp 9614 89
imp 258 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
= 590 1
imp 9623 9624
imp 9486 9625
imp 9534 104
imp 5833 9627
all 9628
spec 1020 798 2368
spec 9629 446 9630
spec 9626 5 9631
mp 9599 9632 2368
mp 1112 9633 2368
refl 446
law 9635
subst 9575 446 5 9634 9636
* 70 798
= 9638 112
= 1 446
= 1023 1323
imp 9641 89
all 9642
imp 9643 89
+ 1328 597
= 17 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9644 9650
imp 9651 89
imp 9652 89
imp 1320 9653
imp 9654 89
imp 9655 89
imp 258 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
= 2608 1468
imp 9665 89
all 9666
imp 9667 89
+ 1473 765
= 17 9669
imp 9670 89
all 9671
imp 9672 89
imp 9673 89
imp 9668 9674
imp 9675 89
imp 9676 89
imp 1465 9677
imp 9678 89
imp 9679 89
imp 258 9680
imp 9681 89
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
all 9686
imp 9687 89
= 446 1
imp 5346 9689
imp 9688 9690
= 740 1087
imp 9692 89
all 9693
imp 9694 89
+ 1092 112
= 17 9696
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9695 9701
imp 9702 89
imp 9703 89
imp 1083 9704
imp 9705 89
imp 9706 89
imp 258 9707
imp 9708 89
imp 9709 89
all 9710
imp 9711 89
imp 9712 89
all 9713
imp 9714 89
imp 9715 104
imp 1112 9716
all 9717
spec 1020 597 2368
spec 9718 127 9719
spec 9691 1 9720
mp 9664 9721 2368
imp 589 297
all 9723
all 9724
* 380 5
s 9726
= 637 9727
imp 9728 89
all 9729
imp 9730 89
* 1 9727
+ 9732 127
= 17 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9731 9738
imp 9739 89
imp 9740 89
imp 9725 9741
imp 9742 89
imp 9743 89
imp 258 9744
imp 9745 89
imp 9746 89
all 9747
imp 9748 89
imp 9749 89
all 9750
imp 9751 89
+ 798 597
= 1035 9753
+ 1 127
+ 1 765
= 9755 9756
= 127 765
imp 9757 9758
= 8414 13
= 446 5
imp 9760 9761
all 9762
spec 46 112 2368
spec 9763 597 9764
spec 9759 798 9765
+ 1036 127
= 9767 1
+ 1036 765
= 1 9769
refl 9753
law 9771
subst 9770 9753 1036 2368 9772
subst 9768 1036 9753 9773 2368
mp 9754 9766 9774
subst 9752 112 597 9775 2368
mp 5402 9722 9776
refl 127
law 9778
subst 9640 127 1 9777 9779
subst 9639 1 127 9780 2368
subst 9574 5 446 9637 9781
subst 9461 17 590 9572 9782
intro 9783
mp 1148 2368 2368
intro 9785
intro 9786
mp 1150 2368 9787
intro 9788
dne 9789
mp 1148 9784 9790
intro 9791
intro 8769
intro 9793
mp 1150 2368 9794
intro 9795
dne 9796
mp 1146 9792 9797
intro 9798
mp 1151 2368 2368
intro 9800
intro 9801
mp 1153 2368 9802
intro 9803
dne 9804
mp 1151 9799 9805
intro 9806
mp 1112 2368 2368
intro 9808
intro 9809
mp 1153 2368 9810
intro 9811
dne 9812
mp 1112 9807 9813
intro 9814
mp 1154 2368 2368
intro 9816
intro 9817
mp 1156 2368 9818
intro 9819
dne 9820
mp 1154 9815 9821
intro 9822
mp 1075 2368 2368
intro 9824
intro 9825
mp 1156 2368 9826
intro 9827
dne 9828
mp 1075 9823 9829
intro 9830
mp 1157 2368 2368
intro 9832
intro 9833
mp 1159 2368 9834
intro 9835
dne 9836
mp 1157 9831 9837
intro 9838
mp 1037 2368 2368
intro 9840
intro 9841
mp 1159 2368 9842
intro 9843
dne 9844
mp 1037 9839 9845
intro 9846
mp 1160 9847 2368
mp 9459 2368 9848
intro 9849
gen 9850
mp 1162 2368 9851
intro 9852
dne 9853
mp 9457 2368 9854
intro 9855
gen 9856
mp 1165 2368 9857
intro 9858
dne 9859
mp 9454 2368 9860
intro 9861
gen 9862
mp 1168 2368 9863
intro 9864
dne 9865
mp 9453 2368 9866
intro 9867
gen 9868
mp 1171 9452 9869
intro 9870
dne 9871
intro 9872
intro 9873
intro 9874
intro 9875
intro 9876
gen 9877
gen 9878
gen 9879
gen 9880
gen 9881
gen 9882
gen 9883
mp 1263 9445 9884
intro 9885
= 169 1022
imp 9887 89
all 9888
imp 9889 89
imp 9890 297
all 9891
all 9892
* 1612 5
s 9894
= 637 9895
imp 9896 89
all 9897
imp 9898 89
* 1 9895
+ 9900 127
= 17 9901
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
imp 9899 9906
imp 9907 89
imp 9908 89
imp 9893 9909
imp 9910 89
imp 9911 89
imp 258 9912
imp 9913 89
imp 9914 89
all 9915
imp 9916 89
imp 9917 89
all 9918
imp 9919 89
= 740 9895
imp 9921 89
all 9922
imp 9923 89
+ 9900 112
= 17 9925
imp 9926 89
all 9927
imp 9928 89
imp 9929 89
imp 9924 9930
imp 9931 89
imp 9932 89
imp 9893 9933
imp 9934 89
imp 9935 89
imp 258 9936
imp 9937 89
imp 9938 89
all 9939
imp 9940 89
imp 9941 89
all 9942
imp 9943 89
imp 9944 104
imp 9920 9945
all 9946
all 9947
imp 1020 9948
all 9949
= 637 245
imp 9951 89
all 9952
imp 9953 89
+ 250 127
= 17 9955
imp 9956 89
all 9957
imp 9958 89
imp 9959 89
imp 9954 9960
imp 9961 89
imp 9962 89
imp 300 9963
imp 9964 89
imp 9965 89
imp 258 9966
imp 9967 89
imp 9968 89
all 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 917 104
imp 9974 9975
all 9976
all 9977
ind 1020
spec 919 1 2368
mp 917 9980 2368
subst 3588 1 51 9981 3641
spec 919 5 2368
mp 9974 9983 2368
subst 3427 51 1 9982 9984
intro 9985
intro 9986
gen 9987
gen 9988
mp 9978 9979 9989
= 17 385
imp 9991 89
imp 1146 9992
imp 9993 89
imp 9994 89
all 9995
= 169 1222
imp 9997 89
all 9998
imp 9999 89
imp 10000 297
all 10001
all 10002
* 2014 5
s 10004
= 740 10005
imp 10006 89
all 10007
imp 10008 89
* 1 10005
+ 10010 112
= 17 10011
imp 10012 89
all 10013
imp 10014 89
imp 10015 89
imp 10009 10016
imp 10017 89
imp 10018 89
imp 10003 10019
imp 10020 89
imp 10021 89
imp 258 10022
imp 10023 89
imp 10024 89
all 10025
imp 10026 89
imp 10027 89
all 10028
imp 10029 89
= 5 646
imp 10031 89
imp 8748 10032
imp 10033 89
imp 10034 89
all 10035
imp 10036 89
imp 10030 10037
spec 988 17 2368
spec 10038 5 10039
mp 9920 10040 2368
= 17 646
imp 10042 89
imp 8748 10043
imp 10044 89
imp 10045 89
all 10046
= 637 10005
imp 10048 89
all 10049
imp 10050 89
+ 10010 127
= 17 10052
imp 10053 89
all 10054
imp 10055 89
imp 10056 89
imp 10051 10057
imp 10058 89
imp 10059 89
imp 10003 10060
imp 10061 89
imp 10062 89
imp 258 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
imp 10068 89
all 10069
imp 10070 89
= 169 1187
imp 10072 89
all 10073
imp 10074 89
imp 10075 297
all 10076
all 10077
* 2146 5
s 10079
= 740 10080
imp 10081 89
all 10082
imp 10083 89
* 1 10080
+ 10085 112
= 17 10086
imp 10087 89
all 10088
imp 10089 89
imp 10090 89
imp 10084 10091
imp 10092 89
imp 10093 89
imp 10078 10094
imp 10095 89
imp 10096 89
imp 258 10097
imp 10098 89
imp 10099 89
all 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
= 5 4279
imp 10106 89
imp 4183 10107
imp 10108 89
imp 10109 89
all 10110
imp 10111 89
imp 10105 10112
spec 988 112 2368
spec 10113 5 10114
mp 10071 10115 2368
= 5510 1
mp 10042 2368 2368
intro 10118
intro 10119
mp 10044 2368 10120
intro 10121
dne 10122
subst 2784 17 646 10123 2786
= 5510 4279
imp 4183 3427
imp 1813 10126
imp 5458 104
imp 1372 10128
all 10129
spec 10130 5 2368
spec 10127 1 10131
= 112 643
imp 10133 89
imp 1755 10134
mp 1755 2368 2368
intro 10136
intro 10137
mp 10135 2368 10138
intro 10139
dne 10140
mp 1755 10132 10141
mp 8748 2368 2368
intro 10143
intro 10144
mp 10044 2368 10145
intro 10146
dne 10147
mp 8748 10142 10148
refl 643
law 10150
subst 10125 5 1 10149 10151
subst 10117 646 17 10124 10152
mp 10133 2368 2368
intro 10154
intro 10155
mp 10135 2368 10156
intro 10157
dne 10158
subst 8868 643 17 10153 10159
mp 2757 2368 10160
intro 10161
gen 10162
mp 10047 10116 10163
intro 10164
dne 10165
mp 37 2368 10166
intro 10167
gen 10168
mp 9996 10041 10169
intro 10170
dne 10171
intro 10172
intro 10173
gen 10174
gen 10175
intro 10176
gen 10177
mp 9950 9990 10178
mp 1021 9886 10179
intro 10180
imp 944 326
all 10182
imp 991 10183
all 10184
imp 917 326
all 10186
ind 991
spec 317 0 2368
subst 326 51 1 9982 10189
intro 10190
gen 10191
mp 10187 10188 10192
= 5 385
imp 10194 89
imp 1146 10195
imp 10196 89
imp 10197 89
all 10198
imp 10199 89
imp 9944 10200
spec 988 5 2368
spec 10201 1 10202
mp 944 10203 2368
subst 3314 5 979 2368 3585
= 313 380
imp 10206 89
all 10207
imp 10208 89
= 313 636
imp 10210 89
all 10211
imp 10212 89
= 313 643
imp 10214 89
all 10215
imp 10216 89
imp 326 10217
imp 10213 10218
spec 333 168 2368
spec 10219 1 10220
spec 317 17 2368
mp 10209 10221 10222
imp 1146 326
spec 10224 1 2368
mp 978 10225 2368
mp 326 10223 10226
subst 326 979 5 10205 10227
intro 10228
mp 980 2368 2368
intro 10230
intro 10231
mp 982 2368 10232
intro 10233
dne 10234
mp 980 10229 10235
intro 10236
mp 978 2368 2368
intro 10238
intro 10239
mp 982 2368 10240
intro 10241
dne 10242
mp 978 10237 10243
intro 10244
mp 983 10245 2368
mp 322 2368 10246
intro 10247
gen 10248
mp 985 10204 10249
intro 10250
dne 10251
intro 10252
gen 10253
intro 10254
gen 10255
mp 10185 10193 10256
mp 992 10181 10257
intro 10258
imp 9996 89
= 112 646
imp 10261 89
imp 8748 10262
imp 10263 89
imp 10264 89
all 10265
imp 10266 89
s 5510
= 7 10268
imp 10269 89
all 10270
imp 10271 89
* 1 10268
+ 10273 5
= 112 10274
imp 10275 89
all 10276
imp 10277 89
imp 10278 89
imp 10272 10279
imp 10280 89
imp 10281 89
all 10282
= 446 270
imp 10284 89
all 10285
imp 10286 89
imp 10287 89
imp 268 10288
imp 10289 89
imp 10290 89
all 10291
imp 10292 89
all 10293
spec 417 5 2368
spec 10294 1 10295
spec 415 112 10296
= 127 4279
imp 10298 89
imp 4183 10299
imp 10300 89
imp 10301 89
all 10302
imp 10303 89
spec 10302 1 2368
= 127 251
imp 10306 89
all 10307
imp 10308 89
imp 10309 89
imp 249 10310
imp 10311 89
= 590 270
imp 10313 89
all 10314
imp 10315 89
imp 10316 89
imp 268 10317
imp 10318 89
= 590 289
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 287 10324
imp 10325 89
imp 10319 10326
imp 1116 10327
all 10328
all 10329
= 169 1121
imp 10331 89
all 10332
imp 10333 89
+ 1126 17
= 127 10335
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
imp 10334 10340
imp 10341 89
imp 10342 89
imp 10330 10343
imp 10344 89
imp 10345 89
imp 10312 10346
imp 10347 89
imp 10348 89
all 10349
imp 10350 89
spec 8746 17 2368
s 5537
= 243 10353
imp 10354 89
all 10355
imp 10356 89
* 1 10353
+ 10358 51
= 112 10359
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
imp 10357 10364
imp 10365 89
* 281 127
s 10367
= 280 10368
imp 10369 89
all 10370
imp 10371 89
* 1 10368
+ 10373 278
= 446 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10372 10379
imp 10380 89
imp 822 10381
imp 948 10382
all 10383
all 10384
imp 10385 10282
imp 10386 89
imp 10387 89
imp 10366 10388
imp 10389 89
spec 10349 5 2368
mp 10366 2368 2368
= 7 462
imp 10393 89
all 10394
imp 10395 89
* 1 462
+ 10397 5
= 590 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
+ 9727 1
s 380
* 10407 446
s 10408
= 10406 10409
imp 10410 89
all 10411
imp 10412 89
* 1 10409
+ 10414 9726
= 590 10415
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10413 10420
imp 10421 89
imp 10405 10422
imp 2713 10423
* 281 590
s 10425
= 280 10426
imp 10427 89
all 10428
imp 10429 89
* 1 10426
+ 10431 278
= 597 10432
imp 10433 89
all 10434
imp 10435 89
imp 10436 89
imp 10430 10437
imp 10438 89
imp 606 10439
imp 10075 10440
all 10441
spec 10442 5 2368
spec 10424 1 10443
= 2948 1022
imp 10445 89
all 10446
imp 10447 89
= 5272 5
imp 10449 89
all 10450
imp 10451 89
imp 10452 3817
imp 2682 10453
spec 3826 590 3827
spec 10454 848 10455
mp 948 10456 2368
spec 102 590 2368
mp 10448 10457 10458
mp 9890 10444 10459
mp 822 10460 2368
intro 10461
intro 10462
gen 10463
gen 10464
mp 10385 2368 10465
mp 10281 10466 2368
intro 10467
mp 10387 10392 10468
intro 10469
mp 10390 10391 10470
intro 10471
mp 10351 10352 10472
intro 10473
mp 8748 2368 10474
+ 953 1
* 1612 17
s 10477
= 10476 10478
imp 10479 89
all 10480
imp 10481 89
* 1 10478
+ 10483 952
= 112 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
imp 10482 10489
imp 10490 89
= 637 10478
imp 10492 89
all 10493
imp 10494 89
+ 10483 127
= 112 10496
imp 10497 89
all 10498
imp 10499 89
imp 10500 89
imp 10495 10501
imp 10502 89
* 2014 112
s 10504
= 1046 10505
imp 10506 89
all 10507
imp 10508 89
* 1 10505
+ 10510 446
= 127 10511
imp 10512 89
all 10513
imp 10514 89
imp 10515 89
imp 10509 10516
imp 10517 89
= 7 10505
imp 10519 89
all 10520
imp 10521 89
+ 10510 5
= 127 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
imp 10522 10528
imp 10529 89
imp 10530 8868
imp 10518 10531
* 2146 127
s 10533
= 169 10534
imp 10535 89
all 10536
imp 10537 89
* 1 10534
+ 10539 17
= 446 10540
imp 10541 89
all 10542
imp 10543 89
imp 10544 89
imp 10538 10545
imp 10546 89
= 7 10534
imp 10548 89
all 10549
imp 10550 89
+ 10539 5
= 446 10552
imp 10553 89
all 10554
imp 10555 89
imp 10556 89
imp 10551 10557
imp 10558 89
imp 10559 104
imp 10547 10560
all 10561
= 169 462
imp 10563 89
all 10564
imp 10565 89
+ 10397 17
= 590 10567
imp 10568 89
all 10569
imp 10570 89
imp 10571 89
imp 10566 10572
imp 10573 89
imp 10405 104
imp 10574 10575
all 10576
all 10577
= 597 540
imp 10579 89
all 10580
imp 10581 89
imp 10582 89
imp 538 10583
imp 10584 89
= 597 692
imp 10586 89
all 10587
imp 10588 89
imp 10589 89
imp 691 10590
imp 10591 89
imp 10592 104
imp 10585 10593
all 10594
all 10595
all 10596
spec 705 17 2368
spec 10597 5 10598
spec 10578 636 10599
spec 10562 112 10600
spec 10532 646 10601
mp 10503 10602 2368
= 1046 638
imp 10604 89
all 10605
imp 10606 89
= 2153 848
imp 10608 89
all 10609
imp 10610 89
s 5513
= 7 10612
imp 10613 89
all 10614
imp 10615 89
* 1 10612
+ 10617 5
= 127 10618
imp 10619 89
all 10620
imp 10621 89
imp 10622 89
imp 10616 10623
imp 10624 89
+ 1121 1
= 10626 10505
imp 10627 89
all 10628
imp 10629 89
+ 10510 1120
= 127 10631
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 10630 10636
imp 10637 89
imp 10625 10638
imp 10611 10639
imp 9890 10382
all 10641
spec 10642 127 2368
spec 10640 1 10643
spec 92 636 2368
mp 10607 10644 10645
mp 10281 10646 2368
mp 10491 10603 10647
mp 10261 10475 10648
intro 10649
mp 10264 10305 10650
intro 10651
mp 10304 2368 10652
intro 10653
gen 10654
mp 10283 10297 10655
intro 10656
dne 10657
intro 10658
mp 932 2368 2368
intro 10660
intro 10661
mp 934 2368 10662
intro 10663
dne 10664
mp 932 10659 10665
intro 10666
mp 855 2368 2368
intro 10668
intro 10669
mp 934 2368 10670
intro 10671
dne 10672
mp 855 10667 10673
intro 10674
mp 935 2368 2368
intro 10676
intro 10677
mp 937 2368 10678
intro 10679
dne 10680
mp 935 10675 10681
intro 10682
mp 258 2368 2368
intro 10684
intro 10685
mp 937 2368 10686
intro 10687
dne 10688
mp 258 10683 10689
intro 10690
mp 938 10691 2368
mp 10267 2368 10692
intro 10693
gen 10694
mp 940 2368 10695
intro 10696
dne 10697
mp 10260 2368 10698
intro 10699
gen 10700
mp 943 2368 10701
intro 10702
dne 10703
intro 10704
gen 10705
gen 10706
mp 989 10259 10707
intro 10708
= 5 51
= 17 51
= 637 10353
imp 10712 89
all 10713
imp 10714 89
+ 10358 127
= 112 10716
imp 10717 89
all 10718
imp 10719 89
imp 10720 89
imp 10715 10721
imp 10722 89
= 7 10353
imp 10724 89
all 10725
imp 10726 89
+ 10358 5
= 112 10728
imp 10729 89
all 10730
imp 10731 89
imp 10732 89
imp 10727 10733
imp 10734 89
imp 10735 2143
imp 10723 10736
s 5540
= 169 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 17
= 127 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
= 7 10738
imp 10752 89
all 10753
imp 10754 89
+ 10743 5
= 127 10756
imp 10757 89
all 10758
imp 10759 89
imp 10760 89
imp 10755 10761
imp 10762 89
imp 10763 104
imp 10751 10764
all 10765
= 590 540
imp 10767 89
all 10768
imp 10769 89
imp 10770 89
imp 538 10771
imp 10772 89
= 590 692
imp 10774 89
all 10775
imp 10776 89
imp 10777 89
imp 691 10778
imp 10779 89
imp 10780 104
imp 10773 10781
all 10782
all 10783
all 10784
spec 705 5 2368
spec 10785 1 10786
spec 703 0 10787
spec 10766 17 10788
spec 10737 51 10789
mp 905 10790 2368
mp 258 10791 2368
intro 10792
mp 905 2368 2368
intro 10794
intro 10795
mp 907 2368 10796
intro 10797
dne 10798
mp 905 10793 10799
intro 10800
mp 300 2368 2368
intro 10802
intro 10803
mp 907 2368 10804
intro 10805
dne 10806
mp 300 10801 10807
intro 10808
mp 908 2368 2368
intro 10810
intro 10811
mp 910 2368 10812
intro 10813
dne 10814
mp 908 10809 10815
intro 10816
mp 910 2368 10686
intro 10818
dne 10819
mp 258 10817 10820
intro 10821
mp 911 10822 2368
mp 10711 2368 10823
intro 10824
gen 10825
mp 913 2368 10826
intro 10827
dne 10828
mp 10710 2368 10829
intro 10830
gen 10831
mp 916 2368 10832
intro 10833
dne 10834
intro 10835
gen 10836
mp 920 10709 10837
intro 10838
imp 944 89
all 10840
imp 10841 89
imp 892 10842
all 10843
imp 917 89
all 10845
imp 10846 89
ind 892
spec 10845 51 2368
mp 312 10849 2368
intro 10850
mp 10847 10848 10851
imp 9944 89
all 10853
imp 10854 89
spec 10853 58 2368
* 638 112
s 10857
+ 10858 1
= 10859 9895
imp 10860 89
all 10861
imp 10862 89
+ 9900 10857
= 17 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 89
imp 9893 10872
imp 10873 89
imp 10874 89
imp 258 10875
imp 10876 89
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
all 10881
imp 10882 89
imp 978 10883
spec 888 5 2368
spec 10884 1 10885
mp 847 10886 2368
mp 886 10856 10887
intro 10888
mp 10855 2368 10889
intro 10890
gen 10891
mp 891 2368 10892
intro 10893
dne 10894
intro 10895
gen 10896
mp 10844 10852 10897
mp 893 10839 10898
intro 10899
* 638 127
s 10901
+ 10902 1
= 10903 9895
imp 10904 89
all 10905
imp 10906 89
+ 9900 10901
= 17 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10907 10913
imp 10914 89
imp 10915 89
imp 9893 10916
imp 10917 89
imp 10918 89
imp 258 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10924 89
all 10925
imp 10926 89
* 848 446
s 10928
+ 10929 1
= 10930 10005
imp 10931 89
all 10932
imp 10933 89
+ 10010 10928
= 17 10935
imp 10936 89
all 10937
imp 10938 89
imp 10939 89
imp 10934 10940
imp 10941 89
imp 10942 89
imp 10003 10943
imp 10944 89
imp 10945 89
imp 258 10946
imp 10947 89
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
= 7 459
imp 10955 89
all 10956
imp 10957 89
* 1 459
+ 10959 5
= 590 10960
imp 10961 89
all 10962
imp 10963 89
imp 10964 89
imp 10958 10965
imp 10966 89
imp 10967 277
imp 10000 10968
all 10969
all 10970
imp 10971 89
imp 10942 10972
imp 10973 89
imp 10974 89
all 10975
imp 10976 89
imp 10977 89
all 10978
imp 606 277
imp 10075 10980
all 10981
all 10982
imp 10983 89
imp 10093 10984
imp 10985 89
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
all 10990
imp 10991 89
* 380 17
= 798 767
imp 10994 89
all 10995
imp 10996 89
imp 10997 89
imp 764 10998
imp 10999 89
imp 11000 277
imp 758 11001
all 11002
all 11003
imp 11004 89
imp 754 11005
imp 11006 89
imp 11007 89
all 11008
imp 11009 89
imp 11010 89
all 11011
imp 11012 89
all 11013
all 11014
spec 790 5 2368
spec 11015 1 11016
spec 788 380 11017
spec 10992 10993 11018
* 1022 590
s 11020
+ 11021 1
= 11022 10080
imp 11023 89
all 11024
imp 11025 89
+ 10085 11020
= 17 11027
imp 11028 89
all 11029
imp 11030 89
imp 11031 89
imp 11026 11032
imp 11033 89
imp 11034 89
imp 10078 11035
imp 11036 89
imp 11037 89
imp 258 11038
imp 11039 89
imp 11040 89
all 11041
imp 11042 89
imp 11043 89
all 11044
imp 11045 89
* 1222 597
s 11047
+ 11048 1
= 11049 4295
imp 11050 89
all 11051
imp 11052 89
+ 4300 11047
= 17 11054
imp 11055 89
all 11056
imp 11057 89
imp 11058 89
imp 11053 11059
imp 11060 89
imp 11061 89
imp 4290 11062
imp 11063 89
imp 11064 89
imp 258 11065
imp 11066 89
imp 11067 89
all 11068
imp 11069 89
imp 11070 89
all 11071
imp 11072 89
= 112 251
imp 11074 89
all 11075
imp 11076 89
imp 11077 89
imp 249 11078
imp 11079 89
= 446 289
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
imp 287 11085
imp 11086 89
imp 10290 11087
imp 10075 11088
all 11089
all 11090
= 112 11027
imp 11092 89
all 11093
imp 11094 89
imp 11095 89
imp 11026 11096
imp 11097 89
imp 11098 89
imp 11091 11099
imp 11100 89
imp 11101 89
imp 11080 11102
imp 11103 89
imp 11104 89
all 11105
imp 11106 89
spec 11071 5 2368
spec 11105 1 2368
= 243 10738
imp 11110 89
all 11111
imp 11112 89
+ 10743 51
= 127 11114
imp 11115 89
all 11116
imp 11117 89
imp 11118 89
imp 11113 11119
imp 11120 89
= 313 848
imp 11122 89
all 11123
imp 11124 89
= 313 1022
imp 11126 89
all 11127
imp 11128 89
* 51 127
s 11130
= 7 11131
imp 11132 89
all 11133
imp 11134 89
* 1 11131
+ 11136 5
= 446 11137
imp 11138 89
all 11139
imp 11140 89
imp 11141 89
imp 11135 11142
imp 11143 89
imp 11144 10735
imp 11129 11145
spec 10970 0 2368
spec 11146 51 11147
spec 317 446 2368
mp 11125 11148 11149
mp 11121 11150 2368
mp 258 2368 11151
= 5 597
imp 11153 89
* 281 446
s 11155
= 280 11156
imp 11157 89
all 11158
imp 11159 89
* 1 11156
+ 11161 278
= 590 11162
imp 11163 89
all 11164
imp 11165 89
imp 11166 89
imp 11160 11167
imp 11168 89
+ 281 1
= 11170 1222
imp 11171 89
all 11172
imp 11173 89
+ 10407 1
= 11175 1187
imp 11176 89
all 11177
imp 11178 89
* 10407 590
s 11180
= 7 11181
imp 11182 89
all 11183
imp 11184 89
* 1 11181
+ 11186 5
= 597 11187
imp 11188 89
all 11189
imp 11190 89
imp 11191 89
imp 11185 11192
imp 11193 89
* 10407 127
s 11195
= 7 11196
imp 11197 89
all 11198
imp 11199 89
* 1 11196
+ 11201 5
= 446 11202
imp 11203 89
all 11204
imp 11205 89
imp 11206 89
imp 11200 11207
imp 11208 89
imp 11194 11209
imp 11179 11210
imp 774 10967
imp 4287 11212
all 11213
spec 11214 6 2368
spec 11211 58 11215
= 11175 6
imp 11217 89
all 11218
imp 11219 89
imp 3817 11220
spec 175 6 2368
spec 11221 597 11222
mp 1116 11223 2368
mp 11174 11216 11224
= 740 798
imp 11226 89
all 11227
imp 11228 89
* 380 590
s 11230
= 7 11231
imp 11232 89
all 11233
imp 11234 89
* 1 11231
+ 11236 5
= 597 11237
imp 11238 89
all 11239
imp 11240 89
imp 11241 89
imp 11235 11242
imp 11243 89
= 10406 11181
imp 11245 89
all 11246
imp 11247 89
+ 11186 9726
= 597 11249
imp 11250 89
all 11251
imp 11252 89
imp 11253 89
imp 11248 11254
imp 11255 89
imp 11244 11256
imp 11229 11257
* 281 597
s 11259
= 280 11260
imp 11261 89
all 11262
imp 11263 89
* 1 11260
+ 11265 278
= 765 11266
imp 11267 89
all 11268
imp 11269 89
imp 11270 89
imp 11264 11271
imp 11272 89
imp 774 11273
imp 1218 11274
all 11275
spec 11276 5 2368
spec 11258 1 11277
mp 1116 11278 2368
all 11214
imp 1861 808
all 11281
all 11282
= 740 1187
imp 11284 89
all 11285
imp 11286 89
imp 699 11244
imp 11287 11288
imp 11283 11289
* 168 798
s 11291
= 7 11292
imp 11293 89
all 11294
imp 11295 89
* 1 11292
+ 11297 5
= 1036 11298
imp 11299 89
all 11300
imp 11301 89
imp 11302 89
imp 11296 11303
imp 11304 89
imp 11305 774
imp 1556 11306
all 11307
all 11308
imp 10967 774
imp 4287 11310
imp 11309 11311
all 11312
* 168 1036
s 11314
= 7 11315
imp 11316 89
all 11317
imp 11318 89
* 1 11315
+ 11320 5
= 1179 11321
imp 11322 89
all 11323
imp 11324 89
imp 11325 89
imp 11319 11326
imp 11327 89
imp 11328 807
imp 589 11329
all 11330
all 11331
imp 606 807
imp 815 11333
imp 11332 11334
all 11335
all 11336
* 168 1179
s 11338
= 7 11339
imp 11340 89
all 11341
imp 11342 89
* 1 11339
+ 11344 5
= 1084 11345
imp 11346 89
all 11347
imp 11348 89
imp 11349 89
imp 11343 11350
imp 11351 89
= 1036 599
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
imp 596 11357
imp 11358 89
imp 11352 11359
imp 589 11360
all 11361
all 11362
= 765 718
imp 11364 89
all 11365
imp 11366 89
imp 11367 89
imp 716 11368
imp 11369 89
imp 11370 11305
imp 815 11371
imp 11363 11372
all 11373
all 11374
all 11375
* 168 1084
s 11377
= 7 11378
imp 11379 89
all 11380
imp 11381 89
* 1 11378
+ 11383 5
= 1047 11384
imp 11385 89
all 11386
imp 11387 89
imp 11388 89
imp 11382 11389
imp 11390 89
imp 11391 606
imp 589 11392
all 11393
all 11394
imp 822 11328
imp 815 11396
imp 11395 11397
all 11398
all 11399
all 11400
all 11401
= 1076 800
imp 11403 89
all 11404
imp 11405 89
imp 11406 89
imp 797 11407
imp 11408 89
imp 11409 606
imp 589 11410
all 11411
all 11412
= 1084 599
imp 11414 89
all 11415
imp 11416 89
imp 11417 89
imp 596 11418
imp 11419 89
imp 822 11420
imp 815 11421
imp 11413 11422
all 11423
all 11424
all 11425
all 11426
all 11427
spec 831 446 2368
spec 11428 127 11429
spec 11402 112 11430
spec 11376 17 11431
spec 11337 1022 11432
spec 11313 5 11433
spec 11290 1 11434
mp 11280 11435 2368
mp 10000 11436 2368
mp 277 11437 2368
mp 10967 11279 11438
mp 11169 11225 11439
intro 11440
= 25 765
imp 11442 89
all 11443
imp 11444 89
imp 3427 89
imp 11446 3817
imp 121 11447
spec 210 5 2368
spec 11448 597 11449
= 740 6
imp 11451 89
all 11452
imp 11453 89
imp 11454 121
spec 349 5 2368
spec 11455 597 11456
mp 10000 11457 2368
mp 11445 11450 11458
mp 11154 11459 2368
mp 1116 11441 11460
mp 296 2368 11461
intro 11462
* 6 17
s 11464
+ 11465 1
s 6
* 11467 127
s 11468
= 11466 11469
imp 11470 89
all 11471
imp 11472 89
* 1 11469
+ 11474 11464
= 446 11475
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
imp 11473 11480
imp 11481 89
subst 3314 5 597 2368 3585
+ 1189 1
* 1865 127
s 11485
= 11484 11486
imp 11487 89
all 11488
imp 11489 89
* 1 11486
+ 11491 1188
= 446 11492
imp 11493 89
all 11494
imp 11495 89
imp 11496 89
imp 11490 11497
imp 11498 89
= 7 4292
imp 11500 89
all 11501
imp 11502 89
* 1 4292
+ 11504 5
= 127 11505
imp 11506 89
all 11507
imp 11508 89
imp 11509 89
imp 11503 11510
imp 11511 89
= 1023 4292
imp 11513 89
all 11514
imp 11515 89
+ 11504 597
= 127 11517
imp 11518 89
all 11519
imp 11520 89
imp 11521 89
imp 11516 11522
imp 11523 89
= 2608 4322
imp 11525 89
all 11526
imp 11527 89
* 1 4322
+ 11529 765
= 446 11530
imp 11531 89
all 11532
imp 11533 89
imp 11534 89
imp 11528 11535
imp 11536 89
= 7 4322
imp 11538 89
all 11539
imp 11540 89
+ 11529 5
= 446 11542
imp 11543 89
all 11544
imp 11545 89
imp 11546 89
imp 11541 11547
imp 11548 89
imp 11549 9535
imp 11537 11550
= 169 4349
imp 11552 89
all 11553
imp 11554 89
* 1 4349
+ 11556 17
= 590 11557
imp 11558 89
all 11559
imp 11560 89
imp 11561 89
imp 11555 11562
imp 11563 89
= 7 4349
imp 11565 89
all 11566
imp 11567 89
+ 11556 5
= 590 11569
imp 11570 89
all 11571
imp 11572 89
imp 11573 89
imp 11568 11574
imp 11575 89
imp 11576 104
imp 11564 11577
all 11578
= 169 11231
imp 11580 89
all 11581
imp 11582 89
+ 11236 17
= 597 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
imp 11583 11589
imp 11590 89
imp 11244 104
imp 11591 11592
all 11593
all 11594
= 765 540
imp 11596 89
all 11597
imp 11598 89
imp 11599 89
imp 538 11600
imp 11601 89
= 765 692
imp 11603 89
all 11604
imp 11605 89
imp 11606 89
imp 691 11607
imp 11608 89
imp 11609 104
imp 11602 11610
all 11611
all 11612
all 11613
spec 705 112 2368
spec 11614 17 11615
spec 11595 597 11616
spec 11579 590 11617
spec 11551 1 11618
* 1222 446
s 11620
= 1023 11621
imp 11622 89
all 11623
imp 11624 89
* 1 11621
+ 11626 597
= 590 11627
imp 11628 89
all 11629
imp 11630 89
imp 11631 89
imp 11625 11632
imp 11633 89
= 2608 1222
imp 11635 89
all 11636
imp 11637 89
= 3102 1187
imp 11639 89
all 11640
imp 11641 89
* 1187 590
s 11643
= 7 11644
imp 11645 89
all 11646
imp 11647 89
* 1 11644
+ 11649 5
= 597 11650
imp 11651 89
all 11652
imp 11653 89
imp 11654 89
imp 11648 11655
imp 11656 89
imp 11657 11549
imp 11642 11658
spec 11214 597 2368
spec 11659 590 11660
spec 92 1022 2368
mp 11638 11661 11662
mp 11634 11663 2368
mp 11524 11619 11664
= 169 503
imp 11666 89
all 11667
imp 11668 89
* 1 503
+ 11670 17
= 446 11671
imp 11672 89
all 11673
imp 11674 89
imp 11675 89
imp 11669 11676
imp 11677 89
subst 11678 5 597 2368 2368
mp 11512 11665 11679
subst 11499 590 1 11680 2368
subst 11482 597 5 11483 11681
mp 296 2368 11682
intro 11683
mp 11154 11463 11684
intro 11685
dne 11686
intro 11687
intro 11688
gen 11689
gen 11690
mp 10003 2368 11691
mp 10942 11692 2368
intro 11693
mp 10945 11152 11694
intro 11695
mp 10948 11109 11696
intro 11697
mp 11107 11108 11698
intro 11699
intro 11700
mp 10971 2368 2368
intro 11702
intro 11703
mp 10973 2368 11704
intro 11705
dne 11706
mp 10971 11701 11707
intro 11708
mp 10942 2368 2368
intro 11710
intro 11711
mp 10973 2368 11712
intro 11713
dne 11714
mp 10942 11709 11715
intro 11716
mp 10974 11717 2368
mp 11073 2368 11718
intro 11719
gen 11720
mp 10976 2368 11721
intro 11722
dne 11723
mp 11046 2368 11724
intro 11725
gen 11726
mp 10979 11019 11727
intro 11728
dne 11729
intro 11730
mp 754 2368 2368
intro 11732
intro 11733
mp 837 2368 11734
intro 11735
dne 11736
mp 754 11731 11737
intro 11738
mp 835 2368 2368
intro 11740
intro 11741
mp 837 2368 11742
intro 11743
dne 11744
mp 835 11739 11745
intro 11746
mp 838 2368 2368
intro 11748
intro 11749
mp 840 2368 11750
intro 11751
dne 11752
mp 838 11747 11753
intro 11754
mp 840 2368 10686
intro 11756
dne 11757
mp 258 11755 11758
intro 11759
mp 841 11760 2368
mp 10954 2368 11761
intro 11762
gen 11763
mp 843 2368 11764
intro 11765
dne 11766
mp 10927 2368 11767
intro 11768
gen 11769
mp 846 2368 11770
intro 11771
dne 11772
intro 11773
gen 11774
gen 11775
mp 889 10900 11776
intro 11777
* 380 597
s 11779
= 7 11780
imp 11781 89
all 11782
imp 11783 89
* 1 11780
+ 11785 5
= 765 11786
imp 11787 89
all 11788
imp 11789 89
imp 11790 89
imp 11784 11791
imp 11792 89
imp 11793 89
all 11794
imp 807 89
all 11796
imp 11797 89
= 1036 270
imp 11799 89
all 11800
imp 11801 89
imp 11802 89
imp 268 11803
imp 11804 89
imp 11805 89
all 11806
imp 11807 89
all 11808
spec 417 590 2368
spec 11809 446 11810
spec 11798 5 11811
= 169 11780
imp 11813 89
all 11814
imp 11815 89
+ 11785 17
= 765 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11816 11822
imp 11823 89
* 636 765
s 11825
= 7 11826
imp 11827 89
all 11828
imp 11829 89
* 1 11826
+ 11831 5
= 798 11832
imp 11833 89
all 11834
imp 11835 89
imp 11836 89
imp 11830 11837
imp 11838 89
* 636 590
s 11840
= 169 11841
imp 11842 89
all 11843
imp 11844 89
* 1 11841
+ 11846 17
= 597 11847
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
imp 11845 11852
imp 11853 89
= 7 11841
imp 11855 89
all 11856
imp 11857 89
+ 11846 5
= 597 11859
imp 11860 89
all 11861
imp 11862 89
imp 11863 89
imp 11858 11864
imp 11865 89
imp 11866 104
imp 11854 11867
* 638 597
s 11869
= 169 11870
imp 11871 89
all 11872
imp 11873 89
* 1 11870
+ 11875 17
= 765 11876
imp 11877 89
all 11878
imp 11879 89
imp 11880 89
imp 11874 11881
imp 11882 89
= 7 11870
imp 11884 89
all 11885
imp 11886 89
+ 11875 5
= 765 11888
imp 11889 89
all 11890
imp 11891 89
imp 11892 89
imp 11887 11893
imp 11894 89
imp 11895 104
imp 11883 11896
all 11897
* 380 765
s 11899
= 169 11900
imp 11901 89
all 11902
imp 11903 89
* 1 11900
+ 11905 17
= 798 11906
imp 11907 89
all 11908
imp 11909 89
imp 11910 89
imp 11904 11911
imp 11912 89
= 7 11900
imp 11914 89
all 11915
imp 11916 89
+ 11905 5
= 798 11918
imp 11919 89
all 11920
imp 11921 89
imp 11922 89
imp 11917 11923
imp 11924 89
imp 11925 104
imp 11913 11926
all 11927
all 11928
= 1036 540
imp 11930 89
all 11931
imp 11932 89
imp 11933 89
imp 538 11934
imp 11935 89
= 1036 692
imp 11937 89
all 11938
imp 11939 89
imp 11940 89
imp 691 11941
imp 11942 89
imp 11943 104
imp 11936 11944
all 11945
all 11946
all 11947
spec 705 446 2368
spec 11948 127 11949
spec 11929 17 11950
spec 11898 1 11951
spec 11868 5 11952
imp 11839 11866
imp 1550 11954
imp 758 11306
all 11956
spec 11957 17 2368
spec 11955 1 11958
mp 1855 11959 2368
mp 11793 11960 2368
mp 10405 11953 11961
mp 10574 11962 2368
subst 11839 1 5 11963 2368
mp 11824 2368 11964
intro 11965
gen 11966
mp 11795 11812 11967
intro 11968
dne 11969
intro 11970
intro 11971
intro 11972
gen 11973
gen 11974
gen 11975
gen 11976
gen 11977
gen 11978
gen 11979
mp 832 11778 11980
intro 11981
imp 445 365
imp 326 11983
all 11984
+ 446 17
+ 11986 1
= 11987 5
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 11985 11992
imp 11993 89
imp 11994 89
imp 326 11995
imp 11996 89
imp 11997 89
all 11998
+ 1312 1
= 12000 5
imp 12001 89
all 12002
imp 12003 89
imp 12004 89
imp 368 12005
imp 12006 89
imp 12007 89
imp 326 12008
imp 12009 89
imp 12010 89
all 12011
imp 12012 89
spec 378 113 2368
spec 12013 5 12014
imp 807 277
imp 948 12016
all 12017
all 12018
imp 12019 89
imp 1004 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
imp 12025 89
all 12026
imp 12027 89
imp 774 725
imp 758 12029
all 12030
all 12031
imp 12032 89
all 12033
= 2379 5
imp 12035 89
all 12036
imp 12037 89
imp 2778 365
imp 326 12039
all 12040
= 1030 5
imp 12042 89
all 12043
imp 12044 89
imp 807 725
imp 948 12046
all 12047
all 12048
imp 12049 89
all 12050
imp 12051 89
imp 12045 12052
imp 12041 12053
imp 326 12054
imp 11305 725
imp 589 12056
all 12057
all 12058
imp 12059 89
all 12060
imp 12061 89
imp 8601 12062
imp 368 12063
imp 326 12064
all 12065
= 1179 599
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
imp 596 12071
imp 12072 89
imp 12073 725
imp 589 12074
all 12075
all 12076
imp 12077 89
all 12078
imp 12079 89
imp 10452 12080
imp 368 12081
imp 326 12082
all 12083
all 12084
spec 738 127 2368
spec 12085 112 12086
spec 12066 17 12087
spec 12055 1 12088
mp 326 12089 2368
mp 11985 12090 2368
= 2379 11986
imp 12092 89
all 12093
imp 12094 89
= 1030 1312
imp 12096 89
all 12097
imp 12098 89
imp 12004 12045
imp 12099 12100
= 2948 17
imp 12102 89
all 12103
imp 12104 89
imp 108 8601
imp 12105 12106
all 12107
spec 125 127 2368
spec 12108 5687 12109
spec 12101 1 12110
= 5687 5687
spec 12093 5 2368
refl 5687
law 12114
mp 12112 12113 12115
intro 12116
mp 12095 12111 12117
mp 11991 12118 2368
mp 12038 12091 12119
imp 11305 277
imp 1116 12121
all 12122
all 12123
imp 12124 89
imp 3899 12125
imp 12126 89
imp 12127 89
all 12128
imp 12129 89
imp 12130 89
all 12131
imp 12132 89
= 637 10858
imp 12134 89
all 12135
imp 12136 89
* 1 10858
+ 12138 127
= 5 12139
imp 12140 89
all 12141
imp 12142 89
imp 12143 89
imp 12137 12144
imp 12145 89
= 127 10960
imp 12147 89
all 12148
imp 12149 89
imp 12150 89
imp 10958 12151
imp 12152 89
= 112 10960
imp 12154 89
all 12155
imp 12156 89
imp 12157 89
imp 10958 12158
imp 12159 89
imp 12153 12160
imp 948 12161
all 12162
all 12163
imp 12164 89
imp 12146 12165
imp 12166 89
imp 12167 89
all 12168
imp 2778 494
imp 326 12170
all 12171
= 8 590
imp 12173 89
all 12174
imp 12175 89
imp 12176 575
imp 326 12177
all 12178
* 848 127
s 12180
= 169 12181
imp 12182 89
all 12183
imp 12184 89
* 1 12181
+ 12186 17
= 5 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
imp 12185 12192
imp 12193 89
= 446 599
imp 12195 89
all 12196
imp 12197 89
imp 12198 89
imp 596 12199
imp 12200 89
imp 12201 613
imp 1116 12202
all 12203
all 12204
imp 12205 89
imp 12194 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
imp 361 12211
imp 12179 12212
imp 571 12213
imp 361 450
imp 326 12215
all 12216
= 5 10567
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 10566 12222
imp 12223 89
= 590 767
imp 12225 89
all 12226
imp 12227 89
imp 12228 89
imp 764 12229
imp 12230 89
= 112 767
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 764 12236
imp 12237 89
imp 12231 12238
imp 589 12239
all 12240
all 12241
imp 12242 89
imp 12224 12243
imp 12244 89
imp 12245 89
all 12246
imp 12247 89
imp 445 12248
imp 12217 12249
imp 441 12250
all 12251
spec 629 1 2368
spec 628 5 12253
spec 12252 112 12254
spec 12214 17 12255
mp 322 12256 2368
mp 12172 12257 2368
= 12000 17
imp 12259 89
all 12260
imp 12261 89
= 113 1312
imp 12263 89
all 12264
imp 12265 89
= 128 2903
imp 12267 89
all 12268
imp 12269 89
+ 2903 1
= 12271 5
imp 12272 89
all 12273
imp 12274 89
imp 12275 710
imp 12270 12276
= 2379 17
imp 12278 89
all 12279
imp 12280 89
imp 108 12038
imp 12281 12282
all 12283
spec 125 17 2368
spec 12284 11986 12285
spec 12277 5 12286
+ 17 446
= 12288 11986
spec 12264 446 2368
+ 1 112
= 113 12291
spec 15 17 2368
spec 12292 446 12293
mp 12289 12290 12294
intro 12295
mp 12266 12287 12296
mp 12262 12297 2368
mp 117 12258 12298
= 2153 1706
imp 12300 89
all 12301
imp 12302 89
+ 1711 590
= 17 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 12303 12309
imp 12310 89
imp 11328 277
imp 1701 12312
all 12313
all 12314
imp 12315 89
imp 12311 12316
imp 12317 89
imp 12318 89
all 12319
imp 12320 89
imp 12321 89
all 12322
imp 12323 89
spec 12322 1 2368
imp 807 12160
imp 948 12326
all 12327
all 12328
imp 12329 89
imp 12146 12330
imp 12331 89
spec 12128 17 2368
mp 12146 2368 2368
= 446 11237
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 11235 12339
imp 12340 89
= 127 11237
imp 12342 89
all 12343
imp 12344 89
imp 12345 89
imp 11235 12346
imp 12347 89
imp 12341 12348
imp 2682 12349
= 446 767
imp 12351 89
all 12352
imp 12353 89
imp 12354 89
imp 764 12355
imp 12356 89
imp 12231 12357
imp 1701 12358
all 12359
spec 12360 5 2368
spec 12350 1 12361
mp 948 12362 2368
* 380 798
s 12364
= 7 12365
imp 12366 89
all 12367
imp 12368 89
* 1 12365
+ 12370 5
= 1036 12371
imp 12372 89
all 12373
imp 12374 89
imp 12375 89
imp 12369 12376
imp 12377 89
imp 12378 12341
imp 2682 12379
imp 11328 12231
imp 1701 12381
all 12382
spec 12383 5 2368
spec 12380 1 12384
mp 948 12385 2368
mp 807 12386 2368
mp 12153 12363 12387
intro 12388
intro 12389
gen 12390
gen 12391
mp 12329 12334 12392
intro 12393
mp 12332 12333 12394
intro 12395
mp 12130 12325 12396
intro 12397
intro 12398
mp 12164 2368 2368
intro 12400
intro 12401
mp 12166 2368 12402
intro 12403
dne 12404
mp 12164 12399 12405
intro 12406
intro 12334
intro 12408
mp 12166 2368 12409
intro 12410
dne 12411
mp 12146 12407 12412
intro 12413
mp 12167 12414 2368
mp 12324 2368 12415
intro 12416
gen 12417
mp 12169 12299 12418
intro 12419
dne 12420
mp 12133 2368 12421
intro 12422
gen 12423
mp 12034 12120 12424
intro 12425
dne 12426
intro 12427
mp 11991 2368 2368
intro 12429
intro 12430
mp 11993 2368 12431
intro 12432
dne 12433
mp 11991 12428 12434
intro 12435
mp 11985 2368 2368
intro 12437
intro 12438
mp 11993 2368 12439
intro 12440
dne 12441
mp 11985 12436 12442
intro 12443
mp 11994 2368 2368
intro 12445
intro 12446
mp 11996 2368 12447
intro 12448
dne 12449
mp 11994 12444 12450
intro 12451
mp 326 2368 2368
intro 12453
intro 12454
mp 11996 2368 12455
intro 12456
dne 12457
mp 326 12452 12458
intro 12459
mp 11997 12460 2368
mp 12028 2368 12461
intro 12462
gen 12463
mp 11999 12015 12464
intro 12465
dne 12466
gen 12467
gen 12468
gen 12469
gen 12470
mp 791 11982 12471
intro 12472
= 169 127
imp 12474 89
all 12475
imp 12476 89
imp 774 12160
imp 12477 12478
all 12479
all 12480
imp 12481 89
all 12482
imp 12483 89
imp 361 12484
all 12485
spec 12485 5 2368
spec 92 5 2368
mp 3848 12487 12488
intro 12489
= 169 636
imp 12491 89
all 12492
imp 12493 89
imp 12494 12478
all 12495
all 12496
imp 12497 89
all 12498
imp 12499 89
imp 501 12500
imp 12485 12501
all 12502
= 2 17
imp 12504 89
all 12505
imp 12506 89
imp 262 726
all 12508
all 12509
imp 12510 89
all 12511
imp 12512 89
imp 12507 12513
ind 12485
= 0 270
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 268 12520
imp 12521 89
imp 10967 12522
imp 262 12523
all 12524
all 12525
spec 12511 0 2368
= 740 0
imp 12528 89
all 12529
imp 12530 89
imp 97 3817
imp 12531 12532
spec 3826 0 3827
spec 12533 5 12534
mp 262 12535 2368
spec 97 5 2368
mp 12507 12536 12537
mp 3812 3813 12538
intro 12539
dne 12540
intro 12541
intro 12542
gen 12543
gen 12544
mp 12526 12527 12545
intro 12546
intro 12547
mp 12514 12515 12548
mp 361 2368 2368
= 169 638
imp 12551 89
all 12552
imp 12553 89
imp 807 613
imp 12554 12555
all 12556
all 12557
imp 12558 89
all 12559
imp 12560 89
imp 11244 89
all 12562
imp 774 89
all 12564
imp 12565 89
= 798 270
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 268 12571
imp 12572 89
imp 12573 89
all 12574
imp 12575 89
all 12576
spec 417 446 2368
spec 12577 127 12578
spec 12566 5 12579
imp 11305 12238
imp 852 12581
all 12582
all 12583
imp 12584 89
all 12585
imp 12586 89
* 636 446
s 12588
= 169 12589
imp 12590 89
all 12591
imp 12592 89
* 1 12589
+ 12594 17
= 5 12595
imp 12596 89
all 12597
imp 12598 89
imp 12599 89
imp 12593 12600
imp 12601 89
imp 12357 12238
imp 758 12603
all 12604
all 12605
imp 12606 89
imp 12602 12607
imp 12608 89
imp 12609 89
all 12610
= 313 446
imp 12612 89
all 12613
imp 12614 89
= 59 590
imp 12616 89
all 12617
imp 12618 89
imp 2778 12619
imp 326 12620
all 12621
* 638 590
s 12623
= 169 12624
imp 12625 89
all 12626
imp 12627 89
* 1 12624
+ 12629 17
= 5 12630
imp 12631 89
all 12632
imp 12633 89
imp 12634 89
imp 12628 12635
imp 12636 89
= 590 800
imp 12638 89
all 12639
imp 12640 89
imp 12641 89
imp 797 12642
imp 12643 89
= 112 800
imp 12645 89
all 12646
imp 12647 89
imp 12648 89
imp 797 12649
imp 12650 89
imp 12644 12651
imp 948 12652
all 12653
all 12654
imp 12655 89
imp 12637 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
imp 2778 12661
imp 12622 12662
imp 12615 12663
= 313 590
imp 12665 89
all 12666
imp 12667 89
= 59 597
imp 12669 89
all 12670
imp 12671 89
imp 361 12672
imp 326 12673
all 12674
= 5 11817
imp 12676 89
all 12677
imp 12678 89
imp 12679 89
imp 11816 12680
imp 12681 89
= 597 11298
imp 12683 89
all 12684
imp 12685 89
imp 12686 89
imp 11296 12687
imp 12688 89
= 112 11298
imp 12690 89
all 12691
imp 12692 89
imp 12693 89
imp 11296 12694
imp 12695 89
imp 12689 12696
imp 589 12697
all 12698
all 12699
imp 12700 89
imp 12682 12701
imp 12702 89
imp 12703 89
all 12704
imp 12705 89
imp 12176 12706
imp 12675 12707
imp 12668 12708
all 12709
= 765 599
imp 12711 89
all 12712
imp 12713 89
imp 12714 89
imp 596 12715
imp 12716 89
imp 12717 613
imp 589 12718
all 12719
all 12720
imp 12721 89
imp 585 12722
imp 12723 89
imp 12724 89
all 12725
imp 12726 89
imp 361 12727
imp 578 12728
imp 571 12729
all 12730
all 12731
spec 629 5 2368
spec 12732 112 12733
spec 12710 17 12734
spec 12664 1 12735
mp 441 12736 2368
= 8 597
imp 12738 89
all 12739
imp 12740 89
imp 12741 12619
imp 326 12742
spec 12743 1 2368
mp 326 12744 2368
= 128 590
imp 12746 89
all 12747
imp 12748 89
= 25 446
imp 12750 89
all 12751
imp 12752 89
imp 12038 108
imp 12753 12754
spec 125 1 2368
spec 124 112 12756
spec 12755 446 12757
mp 445 12758 2368
mp 12749 12759 2368
mp 12176 12745 12760
intro 12761
intro 12762
gen 12763
mp 453 12737 12764
= 2948 127
imp 12766 89
all 12767
imp 12768 89
imp 10452 108
imp 11445 12770
spec 124 590 12756
spec 12771 112 12772
* 636 597
s 12774
= 7 12775
imp 12776 89
all 12777
imp 12778 89
* 1 12775
+ 12780 5
= 765 12781
imp 12782 89
all 12783
imp 12784 89
imp 12785 89
imp 12779 12786
imp 12787 89
= 8 765
imp 12789 89
all 12790
imp 12791 89
imp 12788 12792
= 8 798
imp 12794 89
all 12795
imp 12796 89
imp 807 12797
all 12798
= 8 1036
imp 12800 89
all 12801
imp 12802 89
imp 11805 12803
all 12804
all 12805
spec 634 590 2368
spec 12806 446 12807
spec 12799 17 12808
spec 12793 1 12809
mp 11244 12810 2368
mp 12741 12773 12811
mp 12769 12812 2368
mp 445 12765 12813
imp 11328 12651
imp 9890 12815
all 12816
all 12817
imp 12818 89
all 12819
imp 12820 89
spec 12819 1 2368
= 5 446
imp 12823 89
= 740 597
imp 12825 89
all 12826
imp 12827 89
= 590 11918
imp 12829 89
all 12830
imp 12831 89
imp 12832 89
imp 11917 12833
imp 12834 89
= 127 11918
imp 12836 89
all 12837
imp 12838 89
imp 12839 89
imp 11917 12840
imp 12841 89
imp 12835 12842
imp 12828 12843
= 446 11298
imp 12845 89
all 12846
imp 12847 89
imp 12848 89
imp 11296 12849
imp 12850 89
imp 12689 12851
imp 1116 12852
all 12853
spec 12854 5 2368
spec 12844 1 12855
mp 758 12856 2368
* 380 1036
s 12858
= 7 12859
imp 12860 89
all 12861
imp 12862 89
* 1 12859
+ 12864 5
= 1179 12865
imp 12866 89
all 12867
imp 12868 89
imp 12869 89
imp 12863 12870
imp 12871 89
imp 12872 12835
imp 12828 12873
imp 11352 12689
imp 1116 12875
all 12876
spec 12877 5 2368
spec 12874 1 12878
mp 758 12879 2368
mp 11305 12880 2368
mp 12357 12857 12881
intro 12882
spec 11448 446 11449
spec 11455 446 11456
mp 852 12885 2368
mp 3599 12884 12886
mp 12824 12887 2368
mp 758 12883 12888
mp 12238 2368 12889
intro 12890
* 6 765
s 12892
= 169 12893
imp 12894 89
all 12895
imp 12896 89
* 1 12893
+ 12898 17
= 127 12899
imp 12900 89
all 12901
imp 12902 89
imp 12903 89
imp 12897 12904
imp 12905 89
subst 3314 5 446 2368 3585
* 848 798
s 12908
= 7 12909
imp 12910 89
all 12911
imp 12912 89
* 1 12909
+ 12914 5
= 1036 12915
imp 12916 89
all 12917
imp 12918 89
imp 12919 89
imp 12913 12920
imp 12921 89
* 1022 765
s 12923
= 7 12924
imp 12925 89
all 12926
imp 12927 89
* 1 12924
+ 12929 5
= 127 12930
imp 12931 89
all 12932
imp 12933 89
imp 12934 89
imp 12928 12935
imp 12936 89
= 637 12909
imp 12938 89
all 12939
imp 12940 89
+ 12914 127
= 1036 12942
imp 12943 89
all 12944
imp 12945 89
imp 12946 89
imp 12941 12947
imp 12948 89
* 1022 1036
s 12950
= 1046 12951
imp 12952 89
all 12953
imp 12954 89
* 1 12951
+ 12956 446
= 1179 12957
imp 12958 89
all 12959
imp 12960 89
imp 12961 89
imp 12955 12962
imp 12963 89
= 7 12951
imp 12965 89
all 12966
imp 12967 89
+ 12956 5
= 1179 12969
imp 12970 89
all 12971
imp 12972 89
imp 12973 89
imp 12968 12974
imp 12975 89
imp 12976 8868
imp 12964 12977
* 1222 1179
s 12979
= 169 12980
imp 12981 89
all 12982
imp 12983 89
* 1 12980
+ 12985 17
= 1084 12986
imp 12987 89
all 12988
imp 12989 89
imp 12990 89
imp 12984 12991
imp 12992 89
= 7 12980
imp 12994 89
all 12995
imp 12996 89
+ 12985 5
= 1084 12998
imp 12999 89
all 13000
imp 13001 89
imp 13002 89
imp 12997 13003
imp 13004 89
imp 13005 104
imp 12993 13006
all 13007
* 380 1084
s 13009
= 169 13010
imp 13011 89
all 13012
imp 13013 89
* 1 13010
+ 13015 17
= 1047 13016
imp 13017 89
all 13018
imp 13019 89
imp 13020 89
imp 13014 13021
imp 13022 89
= 7 13010
imp 13024 89
all 13025
imp 13026 89
+ 13015 5
= 1047 13028
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 13027 13033
imp 13034 89
imp 13035 104
imp 13023 13036
all 13037
all 13038
= 1076 540
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 538 13044
imp 13045 89
= 1076 692
imp 13047 89
all 13048
imp 13049 89
imp 13050 89
imp 691 13051
imp 13052 89
imp 13053 104
imp 13046 13054
all 13055
all 13056
all 13057
spec 705 798 2368
spec 13058 765 13059
spec 13039 446 13060
spec 13008 112 13061
spec 12978 1 13062
mp 12949 13063 2368
mp 12922 13064 2368
subst 12937 112 1 13065 2368
intro 13066
* 6 1036
s 13068
= 169 13069
imp 13070 89
all 13071
imp 13072 89
* 1 13069
+ 13074 17
= 1179 13075
imp 13076 89
all 13077
imp 13078 89
imp 13079 89
imp 13073 13080
imp 13081 89
subst 9575 446 5 12907 9636
subst 13082 5 446 13083 2368
mp 12922 13067 13084
subst 12906 446 5 12907 13085
mp 12238 2368 13086
intro 13087
mp 12824 12891 13088
intro 13089
dne 13090
intro 13091
intro 13092
gen 13093
gen 13094
mp 12584 12822 13095
intro 13096
intro 13097
mp 12606 2368 2368
intro 13099
intro 13100
mp 12608 2368 13101
intro 13102
dne 13103
mp 12606 13098 13104
intro 13105
mp 12602 2368 2368
intro 13107
intro 13108
mp 12608 2368 13109
intro 13110
dne 13111
mp 12602 13106 13112
intro 13113
mp 12609 13114 2368
mp 12821 2368 13115
intro 13116
gen 13117
mp 12611 12814 13118
intro 13119
dne 13120
mp 12587 2368 13121
intro 13122
gen 13123
mp 12563 12580 13124
intro 13125
dne 13126
mp 12561 2368 13127
intro 13128
gen 13129
mp 12483 12550 13130
intro 13131
dne 13132
intro 13133
= 25 168
imp 13135 89
all 13136
imp 13137 89
imp 186 108
imp 13138 13139
spec 124 193 12756
spec 13140 17 13141
spec 102 1 2368
mp 102 13142 13143
mp 501 13144 2368
mp 361 13134 13145
intro 13146
intro 13147
gen 13148
mp 12503 12549 13149
mp 12486 12490 13150
intro 13151
intro 13152
intro 13153
gen 13154
gen 13155
gen 13156
gen 13157
mp 739 12473 13158
intro 13159
+ 548 5
= 13161 446
imp 13162 89
all 13163
imp 13164 89
imp 13165 89
imp 691 13166
imp 13167 89
+ 548 17
= 13169 446
imp 13170 89
all 13171
imp 13172 89
imp 13173 89
imp 538 13174
imp 13175 89
= 740 12589
imp 13177 89
all 13178
imp 13179 89
* 12589 1
+ 13181 112
= 13182 590
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
= 7 12589
imp 13190 89
all 13191
imp 13192 89
+ 13181 5
= 13194 590
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
imp 13201 3427
imp 13189 13202
* 12624 1
+ 13204 17
= 13205 597
imp 13206 89
all 13207
imp 13208 89
imp 13209 89
imp 12628 13210
imp 13211 89
= 7 12624
imp 13213 89
all 13214
imp 13215 89
+ 13204 5
= 13217 597
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
imp 13224 104
imp 13212 13225
all 13226
= 662 765
imp 13228 89
all 13229
imp 13230 89
imp 13231 89
imp 661 13232
imp 13233 89
= 386 765
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 384 13239
imp 13240 89
imp 13241 104
imp 13234 13242
all 13243
all 13244
spec 681 127 2368
spec 13245 263 13246
spec 13227 5 13247
spec 13203 1 13248
+ 12594 5
= 590 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13193 13255
imp 13256 89
imp 13257 13201
* 592 1
+ 13259 5
= 13260 597
imp 13261 89
all 13262
imp 13263 89
imp 13264 89
imp 596 13265
imp 13266 89
imp 606 13267
all 13268
= 765 270
imp 13270 89
all 13271
imp 13272 89
imp 13273 89
imp 268 13274
imp 13275 89
= 400 765
imp 13277 89
all 13278
imp 13279 89
imp 13280 89
imp 268 13281
imp 13282 89
imp 13276 13283
all 13284
all 13285
spec 686 127 2368
spec 13286 112 13287
spec 13269 17 13288
spec 13258 5 13289
mp 547 13290 2368
mp 13176 13249 13291
spec 13258 1 13289
mp 699 13293 2368
mp 13168 13292 13294
intro 13295
intro 13296
gen 13297
gen 13298
gen 13299
gen 13300
gen 13301
mp 706 13160 13302
intro 13303
mp 268 2368 2368
intro 13305
intro 13306
mp 276 2368 13307
intro 13308
dne 13309
mp 268 2368 13310
mp 274 2368 2368
intro 13312
intro 13313
mp 276 2368 13314
intro 13315
dne 13316
spec 13171 1 2368
* 506 5
+ 13319 17
= 13320 1
subst 9640 127 270 2368 9779
= 13320 42
= 548 539
spec 66 264 2368
spec 13324 1 13325
refl 400
law 13327
subst 13323 399 269 13326 13328
subst 13321 270 127 13322 13329
mp 401 13318 13330
intro 13331
mp 13173 2368 13332
intro 13333
gen 13334
mp 273 13317 13335
intro 13336
dne 13337
mp 404 13311 13338
intro 13339
intro 13340
gen 13341
gen 13342
gen 13343
gen 13344
mp 687 13304 13345
intro 13346
imp 648 89
all 13348
+ 643 17
= 644 13350
= 9755 12291
imp 13352 8803
spec 9763 17 9764
spec 13353 643 13354
+ 5510 127
= 13356 1
+ 4279 112
+ 5510 112
= 13358 13359
imp 361 3427
imp 121 13361
spec 214 5 2368
spec 13362 1 13363
= 740 638
imp 13365 89
all 13366
imp 13367 89
= 637 848
imp 13369 89
all 13370
imp 13371 89
+ 952 112
= 13373 590
+ 4279 127
= 13375 590
imp 13376 204
imp 13374 13377
imp 13372 13378
= 1046 1022
imp 13380 89
all 13381
imp 13382 89
+ 1120 127
= 13384 597
+ 6452 446
= 13386 597
imp 13387 204
imp 13385 13388
imp 13383 13389
all 13390
= 2153 1222
imp 13392 89
all 13393
imp 13394 89
+ 1705 446
= 13396 765
+ 5770 17
= 13398 765
imp 13399 204
imp 13397 13400
imp 13395 13401
all 13402
all 13403
+ 1223 112
= 13405 798
* 1222 1
+ 13407 17
= 13408 798
imp 13409 204
imp 13406 13410
imp 3209 13411
all 13412
all 13413
all 13414
= 644 1036
= 647 1036
imp 13417 204
imp 13416 13418
imp 642 13419
all 13420
all 13421
all 13422
all 13423
spec 656 446 2368
spec 13424 127 13425
spec 13415 17 13426
spec 13404 112 13427
spec 13391 1 13428
spec 13379 5 13429
mp 13368 13430 2368
mp 648 13431 2368
mp 645 13432 2368
mp 108 13364 13433
= 13356 590
= 13358 590
imp 13436 361
imp 13435 13437
imp 2025 13438
+ 1120 446
= 13440 597
+ 6452 127
= 13442 597
imp 13443 204
imp 13441 13444
imp 2157 13445
all 13446
+ 1705 590
= 13448 765
imp 13449 13400
imp 3070 13450
all 13451
all 13452
spec 13415 112 13426
spec 13453 17 13454
spec 13447 5 13455
spec 13439 1 13456
mp 642 13457 2368
mp 645 13458 2368
mp 648 13459 2368
mp 204 13434 13460
subst 3314 5 1 13461 3585
subst 3588 1 5 13462 3641
refl 13350
law 13464
subst 13360 5 1 13463 13465
= 1 13373
refl 647
law 13468
subst 13467 647 446 2368 13469
subst 9624 647 13350 13466 13470
subst 13357 446 13350 13471 2368
mp 13351 13355 13472
mp 2757 2368 13473
intro 13474
gen 13475
mp 13349 2368 13476
intro 13477
dne 13478
mp 37 2368 13479
intro 13480
gen 13481
mp 665 2368 13482
intro 13483
dne 13484
intro 13485
mp 673 2368 2368
intro 13487
intro 13488
mp 675 2368 13489
intro 13490
dne 13491
mp 673 13486 13492
intro 13493
mp 384 2368 2368
intro 13495
intro 13496
mp 675 2368 13497
intro 13498
dne 13499
mp 384 13494 13500
intro 13501
mp 676 13502 2368
intro 13503
mp 666 2368 2368
intro 13505
intro 13506
mp 668 2368 13507
intro 13508
dne 13509
mp 666 13504 13510
intro 13511
mp 661 2368 2368
intro 13513
intro 13514
mp 668 2368 13515
intro 13516
dne 13517
mp 661 13512 13518
intro 13519
mp 669 13520 2368
intro 13521
intro 13522
gen 13523
gen 13524
gen 13525
gen 13526
mp 682 13347 13527
intro 13528
s 13356
+ 13530 1
= 13531 13356
imp 13532 89
all 13533
imp 13534 89
spec 181 644 2368
+ 13373 1
= 13537 13356
imp 13538 89
all 13539
imp 13540 89
= 13531 13373
imp 13542 89
all 13543
imp 13544 89
+ 5513 446
s 13546
+ 13547 1
+ 5509 127
= 13548 13549
imp 13550 89
all 13551
imp 13552 89
+ 13549 1
= 13554 5
imp 13555 89
all 13556
imp 13557 89
= 13548 5
imp 13559 89
all 13560
imp 13561 89
imp 13558 13562
imp 13553 13563
* 1022 127
+ 13565 590
s 13566
+ 13567 1
= 13568 17
imp 13569 89
all 13570
imp 13571 89
= 13568 5
imp 13573 89
all 13574
imp 13575 89
imp 108 13576
imp 13572 13577
all 13578
s 644
spec 125 13580 2368
spec 13579 647 13581
spec 13564 644 13582
+ 5510 638
+ 13584 1
= 13585 13373
imp 13586 89
all 13587
imp 13588 89
= 13531 13584
imp 13590 89
all 13591
imp 13592 89
+ 5513 848
= 13548 13594
imp 13595 89
all 13596
imp 13597 89
+ 13594 1
= 13599 5
imp 13600 89
all 13601
imp 13602 89
imp 13603 13562
imp 13598 13604
+ 643 636
spec 13579 13606 13581
spec 13605 647 13607
+ 5510 636
+ 13609 1
= 13610 13584
imp 13611 89
all 13612
imp 13613 89
= 13531 13609
imp 13615 89
all 13616
imp 13617 89
+ 5513 638
= 13548 13619
imp 13620 89
all 13621
imp 13622 89
+ 13619 1
= 13624 5
imp 13625 89
all 13626
imp 13627 89
imp 13628 13562
imp 13623 13629
+ 643 380
spec 13579 13631 13581
spec 13630 13606 13632
= 13580 13631
= 13530 1
imp 13635 13562
spec 110 13580 2368
spec 13636 13631 13637
= 1 13609
addS 643 112
law 13640
refl 13631
law 13642
subst 13639 13631 13580 13641 13643
mp 13634 13638 13644
mp 13618 13633 13645
+ 5510 1
= 13647 5510
imp 13648 89
all 13649
imp 13650 89
+ 5513 1
= 13652 5513
imp 13653 89
all 13654
imp 13655 89
+ 5513 5
= 13624 13657
imp 13658 89
all 13659
imp 13660 89
imp 2773 13661
imp 13656 13662
+ 13565 1
= 13664 13565
imp 13665 89
all 13666
imp 13667 89
+ 13565 17
+ 13669 1
+ 13565 5
= 13670 13671
imp 13672 89
all 13673
imp 13674 89
imp 108 13675
imp 13668 13676
all 13677
+ 11620 1
= 13679 112
imp 13680 89
all 13681
imp 13682 89
+ 11620 17
+ 13684 1
= 13685 135
imp 13686 89
all 13687
imp 13688 89
imp 108 13689
imp 13683 13690
all 13691
all 13692
spec 144 643 2368
spec 13693 643 13694
spec 13678 380 13695
spec 13663 636 13696
spec 92 643 2368
mp 13651 13697 13698
mp 642 13699 2368
mp 13614 13646 13700
mp 13593 13608 13701
+ 952 1
= 13703 13373
imp 13704 89
all 13705
imp 13706 89
= 13585 952
imp 13708 89
all 13709
imp 13710 89
= 13599 5509
imp 13712 89
all 13713
imp 13714 89
+ 5509 1
= 13716 5
imp 13717 89
all 13718
imp 13719 89
imp 13720 13603
imp 13715 13721
+ 13565 1022
+ 13723 1
= 13724 17
imp 13725 89
all 13726
imp 13727 89
= 13724 5
imp 13729 89
all 13730
imp 13731 89
imp 108 13732
imp 13728 13733
all 13734
spec 125 13606 2368
spec 13735 646 13736
spec 13722 647 13737
* 638 168
+ 13739 1
= 13740 952
imp 13741 89
all 13742
imp 13743 89
= 13585 13739
imp 13745 89
all 13746
imp 13747 89
* 848 380
= 13599 13749
imp 13750 89
all 13751
imp 13752 89
+ 13749 1
= 13754 5
imp 13755 89
all 13756
imp 13757 89
imp 13758 13603
imp 13753 13759
* 636 6
spec 13735 13761 13736
spec 13760 646 13762
= 13606 13761
= 13584 1
imp 13765 13603
spec 110 13606 2368
spec 13766 13761 13767
= 1 13739
mulS 636 5
law 13770
refl 13761
law 13772
subst 13769 13761 13606 13771 13773
mp 13764 13768 13774
mp 13748 13763 13775
= 13754 1120
imp 13777 89
all 13778
imp 13779 89
imp 3817 13780
imp 10611 13781
= 1023 1022
imp 13783 89
all 13784
imp 13785 89
+ 4282 1
= 13787 1705
imp 13788 89
all 13789
imp 13790 89
imp 108 13791
imp 13786 13792
all 13793
* 1222 17
+ 13795 1
= 13796 148
imp 13797 89
all 13798
imp 13799 89
imp 108 13800
imp 2612 13801
all 13802
all 13803
spec 157 636 2368
spec 13804 636 13805
spec 13794 6 13806
spec 13782 1 13807
mp 10607 13808 10645
mp 186 13809 2368
mp 13744 13776 13810
mp 13711 13738 13811
= 647 647
spec 13705 17 2368
mp 13813 13814 13469
intro 13815
mp 13707 13812 13816
mp 13589 13702 13817
mp 13545 13583 13818
= 647 644
= 13373 1
imp 13821 13558
spec 110 647 2368
spec 13822 644 13823
= 1 13356
refl 644
law 13826
subst 13825 644 446 2368 13827
subst 13821 446 644 13828 2368
mp 13820 13824 13829
mp 13541 13819 13830
mp 13535 13536 13831
intro 13832
imp 204 89
spec 236 1 2368
spec 235 5 13835
mp 13834 13836 2368
mp 186 13833 13837
intro 13838
dne 13839
intro 13840
intro 13841
intro 13842
gen 13843
gen 13844
gen 13845
gen 13846
gen 13847
gen 13848
mp 657 13529 13849
intro 13850
+ 5 269
= 13852 127
spec 12751 269 2368
* 5 506
+ 17 13855
= 13856 1
= 25 42
spec 15 5 2368
spec 13858 269 13859
subst 13857 270 127 13322 13860
mp 13853 13854 13861
intro 13862
mp 12753 2368 13863
intro 13864
gen 13865
mp 273 13317 13866
intro 13867
dne 13868
intro 13869
gen 13870
gen 13871
gen 13872
gen 13873
mp 635 13851 13874
intro 13875
* 6 446
s 13877
* 13878 1
* 12589 17
s 13880
= 13879 13881
imp 13882 89
all 13883
imp 13884 89
imp 3556 13885
all 13886
imp 13887 89
all 13888
imp 204 450
imp 326 13890
all 13891
* 6 590
s 13893
* 13894 1
* 11231 17
s 13896
= 13895 13897
imp 13898 89
all 13899
imp 13900 89
imp 501 13901
all 13902
imp 13903 89
all 13904
imp 13905 89
imp 13892 13906
imp 441 13907
spec 520 17 2368
spec 13908 5 13909
mp 571 13910 2368
mp 578 13911 2368
+ 12594 112
= 5 13913
imp 13914 89
all 13915
imp 13916 89
imp 13917 89
imp 13180 13918
imp 13919 89
imp 774 12238
imp 758 13921
all 13922
all 13923
imp 13924 89
imp 13920 13925
imp 13926 89
imp 13927 89
all 13928
imp 13929 89
s 13319
* 505 446
+ 13932 17
* 13931 13933
+ 446 13934
= 13935 540
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 538 13940
imp 13941 89
* 12624 112
s 13943
* 12623 597
+ 13945 127
* 13944 13946
+ 597 13947
= 13948 599
imp 13949 89
all 13950
imp 13951 89
imp 13952 89
imp 596 13953
imp 13954 89
imp 606 13955
imp 589 13956
all 13957
all 13958
imp 13959 89
imp 13942 13960
imp 13961 89
s 399
* 263 127
+ 13964 5
* 13963 13965
+ 127 13966
spec 13928 13967 2368
= 25 505
imp 13969 89
all 13970
imp 13971 89
imp 121 11454
spec 175 5 2368
spec 13973 263 13974
= 128 505
imp 13976 89
all 13977
imp 13978 89
= 25 127
imp 13980 89
all 13981
imp 13982 89
= 113 446
imp 13984 89
all 13985
imp 13986 89
imp 12038 121
imp 13987 13988
= 128 17
imp 13990 89
all 13991
imp 13992 89
imp 108 710
imp 13993 13994
all 13995
spec 125 5 2368
spec 13996 112 13997
spec 13989 263 13998
mp 13983 13999 2368
+ 11130 1
= 14001 505
imp 14002 89
all 14003
imp 14004 89
= 128 11130
imp 14006 89
all 14007
imp 14008 89
* 51 446
= 2379 14010
imp 14011 89
all 14012
imp 14013 89
+ 14010 1
= 14015 5
imp 14016 89
all 14017
imp 14018 89
imp 14019 12038
imp 14014 14020
= 1030 17
imp 14022 89
all 14023
imp 14024 89
imp 108 12045
imp 14025 14026
all 14027
spec 125 112 2368
spec 14028 5540 14029
spec 14021 263 14030
= 112 5540
imp 8868 12038
spec 110 112 2368
spec 14033 5540 14034
= 1 11130
spec 56 112 2368
refl 5540
law 14038
subst 14036 5540 112 14037 14039
mp 14032 14035 14040
mp 14009 14031 14041
= 14015 643
imp 14043 89
all 14044
imp 14045 89
imp 12038 14046
imp 10213 14047
= 313 638
imp 14049 89
all 14050
imp 14051 89
+ 5537 1
= 14053 952
imp 14054 89
all 14055
imp 14056 89
imp 108 14057
imp 14052 14058
all 14059
= 14053 148
imp 14061 89
all 14062
imp 14063 89
imp 108 14064
imp 571 14065
all 14066
all 14067
spec 157 51 2368
spec 14068 168 14069
spec 14060 112 14070
spec 14048 112 14071
mp 10209 14072 10222
spec 92 112 2368
mp 3379 14073 14074
mp 14005 14042 14075
mp 13979 14000 14076
mp 13972 13975 14077
mp 538 2368 14078
* 1 13965
+ 14080 127
* 14081 264
+ 14082 5
= 13967 14083
spec 13937 14081 2368
s 548
* 14086 13933
+ 446 14087
* 1 13933
+ 14089 446
* 14090 506
+ 14091 17
= 14088 14092
s 13181
* 12588 590
+ 14095 5
* 14094 14096
+ 590 14097
* 1 14096
+ 14099 590
* 14100 12589
+ 14101 5
= 14098 14102
all 14103
s 13204
* 12623 17
+ 14106 5
* 14105 14107
+ 17 14108
* 1 14107
+ 14110 17
* 14111 12624
+ 14112 5
= 14109 14113
all 14114
all 14115
spec 533 263 2368
spec 14116 127 14117
spec 14104 5 14118
spec 14093 1 14119
mp 14084 14085 14120
intro 14121
mp 13939 14079 14122
intro 14123
mp 13942 2368 14124
= 13259 13947
imp 14126 89
all 14127
imp 14128 89
* 11780 1
= 14130 5
imp 14131 89
all 14132
imp 14133 89
+ 765 5
= 14135 11817
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 11816 14140
imp 14141 89
imp 14134 14142
imp 11824 14143
+ 14095 112
* 13881 14145
= 169 11826
imp 14147 89
all 14148
imp 14149 89
+ 11831 17
= 798 14151
imp 14152 89
all 14153
imp 14154 89
imp 14155 89
imp 14150 14156
imp 14157 89
* 11826 1
= 14159 5
imp 14160 89
all 14161
imp 14162 89
+ 798 5
= 14164 14151
imp 14165 89
all 14166
imp 14167 89
imp 14168 89
imp 14150 14169
imp 14170 89
imp 14163 14171
imp 14158 14172
all 14173
= 169 12365
imp 14175 89
all 14176
imp 14177 89
+ 12370 17
= 1036 14179
imp 14180 89
all 14181
imp 14182 89
imp 14183 89
imp 14178 14184
imp 14185 89
* 12365 1
= 14187 5
imp 14188 89
all 14189
imp 14190 89
+ 1036 5
= 14192 14179
imp 14193 89
all 14194
imp 14195 89
imp 14196 89
imp 14178 14197
imp 14198 89
imp 14191 14199
imp 14186 14200
all 14201
all 14202
= 1179 540
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
imp 538 14208
imp 14209 89
+ 1179 5
= 14211 540
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 538 14216
imp 14217 89
imp 552 14218
imp 14210 14219
all 14220
all 14221
all 14222
spec 566 590 2368
spec 14223 446 14224
spec 14203 5 14225
spec 14174 1 14226
spec 14144 14146 14227
mp 606 14228 2368
= 13259 13944
imp 14230 89
all 14231
imp 14232 89
* 848 597
s 14234
* 14235 127
s 14236
= 14130 14237
imp 14238 89
all 14239
imp 14240 89
* 14237 5
= 14130 14242
imp 14243 89
all 14244
imp 14245 89
imp 14241 14246
= 14159 17
imp 14248 89
all 14249
imp 14250 89
= 14159 69
imp 14252 89
all 14253
imp 14254 89
imp 14251 14255
all 14256
spec 346 13878 2368
spec 14257 13881 14258
spec 14247 14145 14259
= 7 590
imp 14261 89
all 14262
imp 14263 89
* 6 597
s 14265
* 14266 1
= 14267 14237
imp 14268 89
all 14269
imp 14270 89
imp 14264 14271
spec 14272 5 2368
mp 589 14273 2368
mp 14233 14260 14274
mp 14129 14229 14275
intro 14276
intro 14277
gen 14278
gen 14279
mp 13959 14125 14280
intro 14281
mp 13962 13968 14282
intro 14283
mp 13930 2368 14284
intro 14285
gen 14286
mp 13889 13912 14287
intro 14288
dne 14289
intro 14290
intro 14291
intro 14292
gen 14293
gen 14294
gen 14295
gen 14296
mp 630 13876 14297
intro 14298
mp 538 2368 2368
intro 14300
intro 14301
mp 546 2368 14302
intro 14303
dne 14304
mp 538 2368 14305
mp 544 2368 2368
intro 14307
intro 14308
mp 546 2368 14309
intro 14310
dne 14311
+ 590 17
= 14313 13913
imp 14314 89
all 14315
imp 14316 89
= 13181 17
imp 14318 89
all 14319
+ 12629 127
= 1457 14321
imp 14322 89
all 14323
imp 14324 89
* 8 12589
+ 14326 112
= 14313 14327
spec 14323 8 2368
* 18 12624
+ 14330 127
= 12291 14331
* 5 12589
+ 14333 112
subst 9462 590 14334 2368 9571
* 17 12624
+ 14336 127
+ 14337 1
= 14338 14331
* 12624 5
= 1 14340
refl 13181
law 14342
subst 14341 13181 17 2368 14343
subst 2784 17 13181 14344 2786
+ 14337 14340
= 14346 1
* 1 6721
+ 7240 112
+ 6722 14349
+ 5 14350
+ 7273 14351
+ 14348 14352
+ 1 14353
= 1 14331
= 14331 1
+ 6722 7240
+ 5 14357
+ 7273 14358
+ 14348 14359
+ 1 14360
+ 14361 112
+ 6743 5525
+ 17 14363
+ 7275 14364
+ 8006 14365
+ 5 14366
+ 14367 127
= 14368 1
+ 14360 112
+ 1 14370
+ 14366 127
+ 5 14372
= 14373 8
= 14372 1
+ 14359 112
+ 14348 14376
+ 14365 127
+ 8006 14378
+ 8006 1
= 14379 14380
= 14378 1
+ 14358 112
+ 7273 14383
+ 14364 127
+ 7275 14385
+ 7275 1
= 14386 14387
= 14385 1
+ 14357 112
+ 5 14390
+ 14363 127
+ 17 14392
= 14393 25
+ 14363 1
+ 5525 1
+ 6743 14396
= 14395 14397
+ 6880 5
+ 14399 1
+ 6880 8
= 14400 14401
all 14402
spec 23 6722 2368
spec 14403 7240 14404
spec 14398 112 14405
refl 14391
law 14407
subst 14394 14390 14350 14406 14408
+ 14364 1
+ 17 14395
= 14410 14411
+ 112 8
= 159 14413
all 14414
spec 23 5 2368
spec 14415 14357 14416
spec 14412 112 14417
subst 14389 14391 14351 14409 14418
refl 14384
law 14420
subst 14388 14383 14351 14419 14421
+ 14365 1
+ 7275 14410
= 14423 14424
+ 7421 5
+ 14426 1
+ 7421 8
= 14427 14428
all 14429
spec 23 7273 2368
spec 14430 14358 14431
spec 14425 112 14432
subst 14382 14384 14352 14422 14433
refl 14377
law 14435
subst 14381 14376 14352 14434 14436
+ 14366 1
+ 8006 14423
= 14438 14439
+ 8013 5
+ 14441 1
+ 8013 8
= 14442 14443
all 14444
spec 23 14348 2368
spec 14445 14359 14446
spec 14440 112 14447
subst 14375 14377 14353 14437 14448
refl 14371
law 14450
subst 14374 14370 14353 14449 14451
+ 14367 1
+ 5 14438
= 14453 14454
spec 23 1 2368
spec 22 14360 14456
spec 14455 112 14457
subst 14369 14371 14354 14452 14458
= 14331 9755
= 14330 1
+ 6721 446
+ 51 14462
* 13 14463
+ 5 17
+ 6713 590
+ 51 14466
* 14465 14467
= 14468 1
+ 14348 7273
+ 1 14470
+ 14471 14358
+ 8006 7275
+ 5 14473
+ 14474 14364
= 14475 1
+ 14470 14358
+ 1 14477
+ 14473 14364
+ 5 14479
= 14480 8
+ 14473 1
+ 8006 14387
= 14482 14483
spec 14445 7273 14446
spec 14484 14358 14485
refl 14478
law 14487
subst 14481 14477 14360 14486 14488
+ 14474 1
+ 5 14482
= 14490 14491
spec 22 14470 14456
spec 14492 14358 14493
subst 14476 14478 14361 14489 14494
* 1 14463
* 5 14463
+ 14496 14497
* 5 14467
* 17 14467
+ 14499 14500
= 14501 1
+ 14471 14497
+ 14474 14500
= 14504 14490
= 14500 1
* 5 14462
+ 4141 14507
* 17 51
* 17 14466
+ 14509 14510
= 14511 1
+ 5 14507
+ 17 14510
= 14514 25
+ 6713 1
* 17 14516
+ 6743 70
= 14517 14518
spec 7954 6721 7955
spec 14519 446 14520
refl 14513
law 14522
subst 14515 14507 14357 14521 14523
+ 1 14510
= 14511 14525
spec 53 5 2368
refl 14508
law 14528
subst 14526 4141 5 14527 14529
subst 14512 14513 14358 14524 14530
* 17 313
+ 14509 70
= 14532 14533
spec 7954 51 7955
spec 14534 14462 14535
subst 14506 14508 14358 14531 14536
refl 14503
law 14538
subst 14505 14497 14358 14537 14539
+ 1 14500
= 14501 14541
= 14499 1
* 1 14462
+ 52 14544
* 5 14466
+ 4141 14546
= 14547 1
+ 1 14544
+ 5 14546
= 14550 8
* 5 14516
+ 8006 59
= 14552 14553
spec 74 1 2368
spec 73 6721 14555
spec 14554 446 14556
refl 14549
law 14558
subst 14551 14544 14470 14557 14559
+ 1 14546
= 14547 14561
refl 14545
law 14563
subst 14562 52 1 4144 14564
subst 14548 14549 14471 14560 14565
* 5 313
+ 4141 59
= 14567 14568
spec 73 51 14555
spec 14569 14462 14570
subst 14543 14545 14471 14566 14571
refl 14498
law 14573
subst 14542 14496 14471 14572 14574
subst 14502 14503 14472 14540 14575
* 14465 1
+ 59 70
= 14577 14578
spec 80 1 2368
spec 79 5 14580
spec 14579 14463 14581
subst 14469 14498 14472 14576 14582
subst 14469 14472 14361 14495 14583
* 13 12589
* 14465 12624
= 14586 14577
= 12624 1
+ 14462 51
+ 14466 51
= 14590 1
+ 6721 5259
+ 6713 313
+ 51 14516
= 14593 14594
+ 6745 8
+ 6745 1
+ 5 14597
= 14596 14598
all 14599
spec 34 6721 2368
spec 14600 51 14601
spec 14595 446 14602
+ 6721 5289
+ 6713 5154
= 14605 14516
refl 14604
law 14607
subst 14606 5289 5259 5292 14608
+ 14466 1
+ 6713 1030
= 14610 14611
+ 6745 5
+ 14613 1
= 14614 14596
all 14615
spec 23 6721 2368
spec 14616 446 14617
spec 14612 51 14618
subst 14591 14604 14592 14609 14619
subst 14591 14592 14463 14603 14620
s 14462
= 1 14590
+ 14462 0
s 14624
+ 14466 0
s 14626
= 14627 193
add0 14462
law 14629
refl 14625
law 14631
subst 14628 14624 14462 14630 14632
addS 14462 0
law 14634
subst 14591 14625 14622 14633 14635
refl 14589
law 14637
subst 14623 14589 14622 14636 14638
= 12624 193
= 12623 1
+ 51 127
* 14642 446
* 5259 590
= 14644 1
+ 446 6721
spec 5290 6721 5291
+ 14010 6721
* 51 590
+ 14649 6713
+ 1 6713
= 14650 14651
spec 56 446 2368
refl 14648
law 14654
subst 14652 14010 446 14653 14655
= 7961 7963
spec 5615 127 5616
spec 14657 446 14658
subst 14645 14648 14646 14656 14659
subst 14645 14646 14462 14647 14660
= 12623 5580
= 638 1
+ 127 51
spec 8415 51 8416
= 1 5289
= 5289 1
s 3967
= 5296 193
add0 127
law 14670
refl 14668
law 14672
subst 14669 3967 127 14671 14673
addS 127 0
law 14675
subst 14667 14668 636 14674 14676
refl 14664
law 14678
subst 14666 14664 636 14677 14679
subst 14663 14664 14642 14665 14680
refl 12588
law 14682
subst 14662 636 14642 14681 14683
subst 14641 14643 14462 14661 14684
refl 12589
law 14686
subst 14640 12588 14462 14685 14687
subst 14588 14622 14589 14639 14688
subst 14588 14589 14463 14621 14689
refl 14585
law 14691
subst 14587 12589 14463 14690 14692
= 14330 12629
spec 13858 1 13859
refl 14326
law 14696
subst 14694 8 13 14695 14697
subst 14461 14585 14464 14693 14698
subst 14461 14464 14361 14584 14699
refl 14327
law 14701
subst 14460 14326 14361 14700 14702
subst 14356 14362 14354 14459 14703
subst 14355 14327 14354 14704 14702
+ 14351 14471
+ 5525 127
+ 6743 14707
+ 17 14708
+ 14709 14474
= 14710 1
+ 7273 14350
+ 14348 14712
+ 1 14713
+ 5 14714
+ 7275 14708
+ 8006 14716
+ 5 14717
+ 17 14718
= 14719 1
+ 5 14713
+ 1 14721
+ 17 14717
+ 5 14723
= 14724 8
= 14723 1
+ 5 14712
+ 14348 14727
+ 17 14716
+ 8006 14729
= 14730 14380
+ 17 14387
+ 7275 25
= 14732 14733
+ 5 113
= 14413 14735
all 14736
spec 34 5 2368
spec 14737 7273 14738
spec 14734 14350 14739
refl 14728
law 14741
subst 14731 14727 14352 14740 14742
+ 17 14380
+ 8006 25
= 14744 14745
spec 14737 14348 14738
spec 14746 14712 14747
subst 14726 14728 14353 14743 14748
refl 14722
law 14750
subst 14725 14721 14353 14749 14751
spec 14737 1 14738
spec 32 14713 14753
subst 14720 14722 14354 14752 14754
+ 14350 14471
+ 5 14756
+ 14708 14474
+ 17 14758
= 14759 25
= 14758 1
+ 7273 14349
+ 14348 14762
+ 1 14763
+ 6722 14764
+ 7275 14707
+ 8006 14766
+ 5 14767
+ 6743 14768
= 14769 1
+ 6722 14763
+ 1 14771
+ 6743 14767
+ 5 14773
= 14774 8
= 14773 1
+ 6722 14762
+ 14348 14777
+ 6743 14766
+ 8006 14779
= 14780 14380
+ 6743 14387
+ 6743 1
+ 7275 14783
= 14782 14784
+ 6880 1
+ 5 14786
= 14401 14787
all 14788
spec 34 6722 2368
spec 14789 7273 14790
spec 14785 14349 14791
refl 14778
law 14793
subst 14781 14777 14712 14792 14794
+ 6743 14380
+ 8006 14783
= 14796 14797
spec 14789 14348 14790
spec 14798 14762 14799
subst 14776 14778 14713 14795 14800
refl 14772
law 14802
subst 14775 14771 14713 14801 14803
+ 6743 8
+ 5 14783
= 14805 14806
spec 14789 1 14790
spec 14807 14763 14808
subst 14770 14772 14714 14804 14809
+ 14349 14471
+ 6722 14811
+ 14707 14474
+ 6743 14813
= 14814 14783
= 14813 1
+ 7273 112
+ 14348 14817
+ 1 14818
+ 7240 14819
+ 7275 127
+ 8006 14821
+ 5 14822
+ 5525 14823
= 14824 1
+ 7240 14818
+ 1 14826
+ 5525 14822
+ 5 14828
= 14829 8
= 14828 1
+ 7240 14817
+ 14348 14832
+ 5525 14821
+ 8006 14834
= 14835 14380
+ 5525 14387
+ 7275 14396
= 14837 14838
+ 5645 8
+ 5 5661
= 14840 14841
all 14842
spec 34 7240 2368
spec 14843 7273 14844
spec 14839 112 14845
refl 14833
law 14847
subst 14836 14832 14762 14846 14848
+ 5525 14380
+ 8006 14396
= 14850 14851
spec 14843 14348 14844
spec 14852 14817 14853
subst 14831 14833 14763 14849 14854
refl 14827
law 14856
subst 14830 14826 14763 14855 14857
+ 5525 8
+ 5 14396
= 14859 14860
spec 14843 1 14844
spec 14861 14818 14862
subst 14825 14827 14764 14858 14863
+ 112 14471
+ 7240 14865
+ 127 14474
+ 5525 14867
= 14868 14396
= 14867 1
+ 112 14470
+ 1 14871
+ 127 14473
+ 5 14873
= 14874 8
= 14873 1
+ 112 7273
+ 14348 14877
+ 127 7275
+ 8006 14879
= 14880 14380
= 128 9755
spec 15 112 2368
spec 14882 7273 14883
refl 14878
law 14885
subst 14881 14877 14817 14884 14886
+ 127 14380
+ 8006 128
= 14888 14889
+ 446 8
+ 5 2379
= 14891 14892
all 14893
spec 34 112 2368
spec 14894 14348 14895
spec 14890 7273 14896
subst 14876 14878 14818 14887 14897
refl 14872
law 14899
subst 14875 14871 14818 14898 14900
+ 5 128
= 5689 14902
spec 14894 1 14895
spec 14903 14470 14904
subst 14870 14872 14819 14901 14905
refl 14866
law 14907
subst 14869 14865 14819 14906 14908
+ 14707 1
+ 5525 128
= 14910 14911
+ 5645 5
+ 14913 1
= 14914 14840
all 14915
spec 23 7240 2368
spec 14916 112 14917
spec 14912 14471 14918
subst 14816 14866 14820 14909 14919
subst 14816 14820 14764 14864 14920
refl 14812
law 14922
subst 14815 14811 14764 14921 14923
+ 14708 1
+ 6743 14910
= 14925 14926
spec 14403 14349 14404
spec 14927 14471 14928
subst 14761 14812 14765 14924 14929
subst 14761 14765 14714 14810 14930
refl 14757
law 14932
subst 14760 14756 14714 14931 14933
+ 14709 1
+ 17 14925
= 14935 14936
spec 14415 14350 14416
spec 14937 14471 14938
subst 14711 14757 14715 14934 14939
subst 14711 14715 14354 14755 14940
+ 14351 13181
+ 14709 14340
= 14943 14935
= 14340 1
* 14463 1
* 14467 5
= 14947 1
* 14462 1
+ 55 14949
* 14466 5
+ 244 14951
= 14952 1
+ 1 14949
+ 5 14951
= 14955 8
= 14951 1
* 6721 1
+ 14958 7282
* 6713 5
+ 14960 7284
= 14961 1
+ 14348 7282
+ 8006 7284
= 14964 14380
refl 14963
law 14966
subst 14965 7282 7273 7288 14967
= 14961 7970
= 14960 1
* 127 7273
* 446 7275
= 14972 1
* 7324 446
* 7240 1
* 5 7282
= 14975 14976
spec 85 127 7279
spec 14977 446 14978
* 7223 446
* 7204 590
= 14981 5580
= 7282 7273
spec 66 127 2368
spec 14983 1 14984
refl 14980
law 14986
subst 14982 7223 7324 14985 14987
= 1 14981
spec 7672 1 7673
spec 7207 446 14990
subst 14989 14980 14971 14991 14987
subst 14973 14980 14974 14988 14992
subst 14973 14974 14348 14979 14993
* 127 7282
* 446 7284
= 14996 7282
refl 14995
law 14998
subst 14997 7282 7273 7288 14999
spec 8180 1 8181
subst 14970 14995 14971 15000 15001
subst 14970 14971 14348 14994 15002
refl 14959
law 15004
subst 14969 14958 14348 15003 15005
subst 14962 14963 14470 14968 15006
* 14466 1
+ 8178 5579
= 15008 15009
* 14613 1
+ 8204 59
= 15011 15012
all 15013
spec 80 6721 2368
spec 15014 446 15015
spec 15010 1 15016
subst 14957 14959 14470 15007 15017
refl 14954
law 15019
subst 14956 14949 14470 15018 15020
+ 1 14951
= 14952 15022
refl 14950
law 15024
subst 15023 55 1 7972 15025
subst 14953 14954 14471 15021 15026
* 14467 1
+ 55 15008
= 15028 15029
spec 5615 14462 5616
spec 15030 1 15031
subst 14948 14950 14471 15027 15032
= 14340 64
subst 15034 12589 14463 14690 14343
subst 14945 14946 14471 15033 15035
refl 14942
law 15037
subst 14944 13181 14471 15036 15038
+ 1 14340
= 14346 15040
= 14337 1
= 14337 9755
= 14336 1
= 14336 70
refl 14333
law 15046
subst 15045 12589 14463 14690 15047
subst 15044 14497 14358 14537 15048
refl 14334
law 15050
subst 15043 14333 14358 15049 15051
subst 15042 14383 14351 14419 15052
+ 14334 13181
refl 15054
law 15055
subst 15041 14334 14351 15053 15056
subst 14347 14942 14706 15039 15057
subst 14347 14706 14354 14941 15058
subst 14347 14354 14327 14705 15059
subst 14339 13181 17 14345 15060
subst 14332 14334 590 14335 15061
mp 14328 14329 15062
intro 15063
mp 14325 2368 15064
intro 15065
gen 15066
mp 14320 2368 15067
intro 15068
dne 15069
mp 14317 2368 15070
intro 15071
gen 15072
mp 543 14312 15073
intro 15074
dne 15075
mp 557 14306 15076
intro 15077
intro 15078
intro 15079
gen 15080
gen 15081
gen 15082
gen 15083
gen 15084
mp 567 14299 15085
intro 15086
+ 9455 17
* 741 15088
+ 112 15089
= 15090 1
* 1 7483
* 112 112
* 17 15093
* 1 15094
+ 17 7483
+ 5 15096
+ 15095 15097
+ 15092 15098
+ 6709 15099
+ 64 15100
* 5 15088
+ 15102 112
* 15103 636
+ 15104 17
= 1 15105
= 15105 1
+ 15095 15096
+ 15092 15108
+ 6709 15109
+ 64 15110
+ 15111 5
* 112 127
* 5 15113
* 127 127
* 112 15115
* 5 15116
+ 112 15113
+ 15117 15118
+ 15114 15119
+ 6756 15120
+ 7420 15121
+ 15122 17
= 15123 1
+ 15110 5
+ 64 15125
+ 15121 17
+ 7420 15127
= 15128 7507
= 15127 1
+ 15109 5
+ 6709 15131
+ 15120 17
+ 6756 15133
= 15134 6785
= 15133 1
+ 15108 5
+ 15092 15137
+ 15119 17
+ 15114 15139
+ 15114 1
= 15140 15141
= 15139 1
+ 15096 5
+ 15095 15144
+ 15118 17
+ 15117 15146
+ 15117 1
= 15147 15148
= 15146 1
+ 5 7483
+ 17 15151
+ 112 25
+ 17 113
= 15153 15154
all 14903
spec 34 17 2368
spec 15156 5 15157
spec 15155 7483 15158
+ 17 7484
+ 15113 17
+ 112 15161
= 15162 113
+ 15113 1
+ 1 15113
= 15164 15165
spec 15 7483 2368
spec 15166 5 15167
refl 15160
law 15169
subst 15163 7484 15151 15168 15170
+ 15118 1
+ 112 15164
= 15172 15173
spec 5691 7483 5692
spec 15174 5 15175
subst 15150 15160 15152 15171 15176
subst 15150 15152 15097 15159 15177
refl 15145
law 15179
subst 15149 15144 15097 15178 15180
+ 15119 1
+ 15117 15172
= 15182 15183
* 446 446
* 127 15185
* 17 15186
+ 15187 5
+ 15188 1
+ 15187 8
= 15189 15190
all 15191
spec 23 15095 2368
spec 15192 15096 15193
spec 15184 5 15194
subst 15143 15145 15098 15181 15195
refl 15138
law 15197
subst 15142 15137 15098 15196 15198
+ 15120 1
+ 15114 15182
= 15200 15201
* 17 6721
+ 15203 5
+ 15204 1
+ 15203 8
= 15205 15206
all 15207
spec 23 15092 2368
spec 15208 15108 15209
spec 15202 5 15210
subst 15136 15138 15099 15199 15211
refl 15132
law 15213
subst 15135 15131 15099 15212 15214
+ 15121 1
+ 6756 15200
= 15216 15217
spec 7161 15109 7162
spec 15218 5 15219
subst 15130 15132 15100 15215 15220
refl 15126
law 15222
subst 15129 15125 15100 15221 15223
+ 15122 1
+ 7420 15216
= 15225 15226
spec 8435 15110 8436
spec 15227 5 15228
subst 15124 15126 15101 15224 15229
= 15105 42
= 15104 1
+ 15092 17
+ 64 15233
+ 51 112
* 15234 15235
+ 15114 112
+ 7420 15237
* 15238 14642
= 15239 1
+ 64 6709
+ 15241 15109
+ 7420 6756
+ 15243 1
+ 7420 6785
= 15244 15245
spec 8435 6709 8436
spec 15246 15109 15247
* 64 15235
* 15233 15235
+ 15249 15250
* 7420 14642
* 15237 14642
+ 15252 15253
= 15254 1
+ 15241 15250
+ 15243 15253
= 15257 15244
= 15253 1
+ 15092 15095
+ 15260 15096
+ 15114 15117
+ 15262 1
+ 15114 15148
= 15263 15264
spec 15208 15095 15209
spec 15265 15096 15266
* 15092 15235
* 17 15235
+ 15268 15269
* 15114 14642
* 112 14642
+ 15271 15272
= 15273 1
+ 15260 15269
+ 15262 15272
= 15276 15263
= 15272 1
+ 14509 7483
* 112 51
+ 15280 15113
= 15281 15165
spec 53 17 2368
refl 15279
law 15284
subst 15282 14509 17 15283 15285
* 112 313
+ 15280 335
= 15287 15288
* 127 8
* 127 5
+ 15291 7223
= 15290 15292
all 15293
spec 74 17 2368
spec 15294 51 15295
spec 15289 112 15296
subst 15278 15279 15096 15286 15297
refl 15275
law 15299
subst 15277 15269 15096 15298 15300
+ 1 15272
= 15273 15302
= 15271 1
* 15092 51
* 15092 112
+ 15305 15306
* 15114 51
* 15114 127
+ 15308 15309
= 15310 1
+ 15092 15306
+ 15114 15309
= 15313 15141
= 15309 1
* 7483 112
* 1 15316
* 15113 127
* 5 15318
= 15319 59
* 15113 1
* 112 7223
= 15321 15322
* 15291 1
* 127 59
= 15324 15325
all 15326
spec 86 17 2368
spec 15327 112 15328
spec 15323 112 15329
refl 15317
law 15331
subst 15320 15316 15094 15330 15332
* 15114 1
* 5 15321
= 15334 15335
spec 85 7483 7279
spec 15336 112 15337
subst 15315 15317 15095 15333 15338
refl 15312
law 15340
subst 15314 15306 15095 15339 15341
+ 1 15309
= 15310 15343
spec 53 15092 2368
refl 15307
law 15346
subst 15344 15305 15092 15345 15347
subst 15311 15312 15260 15342 15348
* 15114 313
+ 15308 15334
= 15350 15351
* 15203 8
* 15203 5
* 15203 1
+ 15354 15355
= 15353 15356
all 15357
spec 74 15092 2368
spec 15358 51 15359
spec 15352 112 15360
subst 15304 15307 15260 15349 15361
refl 15270
law 15363
subst 15303 15268 15260 15362 15364
subst 15274 15275 15261 15301 15365
* 15237 1
+ 15334 335
= 15367 15368
* 15204 1
+ 15355 59
= 15370 15371
all 15372
spec 80 15092 2368
spec 15373 17 15374
spec 15369 15235 15375
subst 15259 15270 15261 15366 15376
subst 15259 15261 15109 15267 15377
refl 15256
law 15379
subst 15258 15250 15109 15378 15380
+ 1 15253
= 15254 15382
= 15252 1
* 64 51
+ 15385 7426
* 7420 51
+ 15387 7429
= 15388 1
+ 64 7426
+ 7420 7429
= 15391 7507
refl 15390
law 15393
subst 15392 7426 6709 7475 15394
+ 1 7429
= 15388 15396
spec 53 64 2368
refl 15386
law 15399
subst 15397 15385 64 15398 15400
subst 15389 15390 15241 15395 15401
* 7420 313
+ 15387 7471
= 15403 15404
spec 8395 51 8396
spec 15405 112 15406
subst 15384 15386 15241 15402 15407
refl 15251
law 15409
subst 15383 15249 15241 15408 15410
subst 15255 15256 15242 15381 15411
* 15238 1
+ 7471 15367
= 15413 15414
spec 7489 15233 7490
spec 15415 15235 15416
subst 15240 15251 15242 15412 15417
subst 15240 15242 15111 15248 15418
* 15234 380
* 15238 636
= 15421 15413
= 636 1
+ 112 51
spec 14882 51 14883
= 1 14664
= 14664 1
s 3886
= 14668 193
add0 112
law 15430
refl 15428
law 15432
subst 15429 3886 112 15431 15433
addS 112 0
law 15435
subst 15427 15428 380 15434 15436
refl 15424
law 15438
subst 15426 15424 380 15437 15439
subst 15423 15424 15235 15425 15440
refl 15420
law 15442
subst 15422 380 15235 15441 15443
* 1 636
= 15104 15445
= 15103 1
+ 64 15092
+ 15448 17
+ 7420 15114
+ 15450 1
+ 7420 15141
= 15451 15452
spec 8435 15092 8436
spec 15453 17 15454
= 15103 12291
= 15102 1
* 1 15151
* 5 25
+ 7420 59
= 15459 15460
spec 73 5 14555
spec 15461 7483 15462
= 15102 59
= 15088 1
= 15088 42
= 7223 7324
spec 66 112 2368
spec 15467 17 15468
refl 523
law 15470
subst 15466 430 7483 15469 15471
subst 15465 7484 15151 15168 15472
refl 526
law 15474
subst 15464 523 15151 15473 15475
subst 15457 15458 15448 15463 15476
refl 527
law 15478
subst 15456 526 15448 15477 15479
subst 15447 15449 15234 15455 15480
refl 528
law 15482
subst 15446 527 15234 15481 15483
subst 15232 15420 15236 15444 15484
subst 15232 15236 15111 15419 15485
refl 529
law 15487
subst 15231 528 15111 15486 15488
subst 15107 15112 15101 15230 15489
subst 15106 529 15101 15490 15488
+ 15095 15151
+ 15092 15492
+ 6709 15493
+ 64 15494
+ 17 15495
+ 17 15113
+ 15117 15497
+ 15114 15498
+ 6756 15499
+ 7420 15500
+ 112 15501
= 15502 1
+ 17 15494
+ 64 15504
+ 112 15500
+ 7420 15506
= 15507 7507
= 15506 1
+ 17 15493
+ 6709 15510
+ 112 15499
+ 6756 15512
= 15513 6785
= 15512 1
+ 17 15492
+ 15092 15516
+ 112 15498
+ 15114 15518
= 15519 15141
= 15518 1
+ 15095 15152
+ 112 15497
+ 15117 15523
= 15524 15148
refl 15522
law 15526
subst 15525 15152 15097 15159 15527
+ 112 15148
+ 15117 113
= 15529 15530
spec 15156 15095 15157
spec 15531 15151 15532
subst 15521 15522 15098 15528 15533
refl 15517
law 15535
subst 15520 15516 15098 15534 15536
+ 112 15141
+ 15114 113
= 15538 15539
spec 15156 15092 15157
spec 15540 15492 15541
subst 15515 15517 15099 15537 15542
refl 15511
law 15544
subst 15514 15510 15099 15543 15545
+ 112 6785
+ 6756 113
= 15547 15548
spec 15156 6709 15157
spec 15549 15493 15550
subst 15509 15511 15100 15546 15551
refl 15505
law 15553
subst 15508 15504 15100 15552 15554
+ 112 7507
+ 7420 113
= 15556 15557
spec 15156 64 15157
spec 15558 15494 15559
subst 15503 15505 15101 15555 15560
= 15090 113
= 15089 1
+ 1 5635
+ 51 15564
* 15565 15151
+ 5 6719
+ 51 15567
* 15568 15497
= 15569 1
+ 6709 15260
+ 64 15571
+ 15151 15572
+ 6756 15262
+ 7420 15574
+ 15497 15575
= 15576 1
+ 15095 7483
+ 15092 15578
+ 6709 15579
+ 64 15580
+ 5 15581
+ 15117 15113
+ 15114 15583
+ 6756 15584
+ 7420 15585
+ 17 15586
= 15587 1
+ 5 15580
+ 64 15589
+ 17 15585
+ 7420 15591
= 15592 7507
= 15591 1
+ 5 15579
+ 6709 15595
+ 17 15584
+ 6756 15597
= 15598 6785
= 15597 1
+ 5 15578
+ 15092 15601
+ 17 15583
+ 15114 15603
= 15604 15141
+ 17 15148
+ 15117 25
= 15606 15607
spec 14737 15095 14738
spec 15608 7483 15609
refl 15602
law 15611
subst 15605 15601 15492 15610 15612
+ 17 15141
+ 15114 25
= 15614 15615
spec 14737 15092 14738
spec 15616 15578 15617
subst 15600 15602 15493 15613 15618
refl 15596
law 15620
subst 15599 15595 15493 15619 15621
+ 17 6785
+ 6756 25
= 15623 15624
spec 14737 6709 14738
spec 15625 15579 15626
subst 15594 15596 15494 15622 15627
refl 15590
law 15629
subst 15593 15589 15494 15628 15630
+ 17 7507
+ 7420 25
= 15632 15633
spec 14737 64 14738
spec 15634 15580 15635
subst 15588 15590 15495 15631 15636
+ 7483 15572
+ 5 15638
+ 15113 15575
+ 17 15640
= 15641 25
= 15640 1
+ 7483 15571
+ 64 15644
+ 15113 15574
+ 7420 15646
= 15647 7507
= 15646 1
+ 7483 15260
+ 6709 15650
+ 15113 15262
+ 6756 15652
= 15653 6785
= 15652 1
+ 7483 15095
+ 15092 15656
+ 15113 15117
+ 15114 15658
= 15659 15141
spec 15166 15095 15167
refl 15657
law 15662
subst 15660 15656 15578 15661 15663
+ 15113 15141
+ 15114 15164
= 15665 15666
+ 6721 8
+ 6721 1
+ 5 15669
= 15668 15670
all 15671
spec 34 7483 2368
spec 15672 15092 15673
spec 15667 15095 15674
subst 15655 15657 15579 15664 15675
refl 15651
law 15677
subst 15654 15650 15579 15676 15678
+ 15113 6785
+ 6756 15164
= 15680 15681
spec 15672 6709 15673
spec 15682 15260 15683
subst 15649 15651 15580 15679 15684
refl 15645
law 15686
subst 15648 15644 15580 15685 15687
+ 15113 7507
+ 7420 15164
= 15689 15690
spec 15672 64 15673
spec 15691 15571 15692
subst 15643 15645 15581 15688 15693
refl 15639
law 15695
subst 15642 15638 15581 15694 15696
+ 15497 1
+ 17 15164
= 15698 15699
spec 14415 7483 14416
spec 15700 15572 15701
subst 15577 15639 15582 15697 15702
subst 15577 15582 15495 15637 15703
* 51 15151
* 15564 15151
+ 15705 15706
* 51 15497
* 15567 15497
+ 15708 15709
= 15710 1
+ 15151 15706
+ 15497 15709
= 15713 15698
= 15709 1
+ 6709 15095
+ 15448 15716
+ 6756 15117
+ 15450 15718
= 15719 1
+ 15092 15716
+ 64 15721
+ 15114 15718
+ 7420 15723
= 15724 7507
+ 15114 6785
+ 6756 15141
= 15726 15727
+ 15203 1
+ 5 15729
= 15206 15730
all 15731
spec 34 15092 2368
spec 15732 6709 15733
spec 15728 15095 15734
refl 15722
law 15736
subst 15725 15721 15571 15735 15737
spec 15453 15716 15454
subst 15720 15722 15572 15738 15739
* 5635 15151
+ 15458 15741
* 5 15497
* 6719 15497
+ 15743 15744
= 15745 1
+ 15448 15741
+ 15450 15744
= 15748 15451
= 15744 1
* 5635 5
* 5635 7483
+ 15751 15752
* 6719 17
* 6719 15113
+ 15754 15755
= 15756 1
+ 6709 15752
+ 6756 15755
= 15759 6785
= 15755 1
* 112 7483
* 1 15762
* 127 15113
* 5 15764
= 15765 59
= 15764 1
* 430 112
* 9455 127
= 15769 7324
refl 15768
law 15771
subst 15770 430 7483 15469 15772
= 1 15769
* 9455 1
* 127 335
= 15775 15776
spec 7208 17 7209
spec 15777 112 15778
subst 15774 15768 15762 15779 15772
subst 15767 15768 15316 15773 15780
subst 15767 15316 15094 15330 15781
refl 15763
law 15783
subst 15766 15762 15094 15782 15784
* 6719 1
* 5 7223
= 15786 15787
spec 85 112 7279
spec 15788 7483 15789
subst 15761 15763 15095 15785 15790
refl 15758
law 15792
subst 15760 15752 15095 15791 15793
+ 1 15755
= 15756 15795
= 15754 1
* 1 148
* 5 146
= 15799 59
spec 15467 5 15468
refl 15798
law 15802
subst 15800 148 6708 15801 15803
spec 15788 5 15789
subst 15797 15798 6709 15804 15805
refl 15753
law 15807
subst 15796 15751 6709 15806 15808
subst 15757 15758 15716 15794 15809
* 6719 25
+ 15754 15786
= 15811 15812
* 5524 8
* 5524 5
* 5524 1
+ 15815 15816
= 15814 15817
all 15818
spec 74 5635 2368
spec 15819 5 15820
spec 15813 7483 15821
subst 15750 15753 15716 15810 15822
refl 15747
law 15824
subst 15749 15741 15716 15823 15825
+ 1 15744
= 15745 15827
refl 15742
law 15829
subst 15828 15458 15448 15463 15830
subst 15746 15747 15717 15826 15831
* 15567 1
+ 59 15786
= 15833 15834
spec 79 5635 14580
spec 15835 15151 15836
subst 15715 15742 15717 15832 15837
subst 15715 15717 15572 15740 15838
refl 15712
law 15840
subst 15714 15706 15572 15839 15841
+ 1 15709
= 15710 15843
= 15708 1
* 51 7483
+ 244 15846
* 51 15113
+ 5537 15848
= 15849 1
+ 5 15846
+ 17 15848
= 15852 25
spec 56 7483 2368
refl 15851
law 15855
subst 15853 15846 7483 15854 15856
+ 1 15848
= 15849 15858
refl 15847
law 15860
subst 15859 244 5 7578 15861
subst 15850 15851 15151 15857 15862
* 51 25
+ 5537 55
= 15864 15865
spec 7401 5 7402
spec 15866 7483 15867
subst 15845 15847 15151 15863 15868
refl 15707
law 15870
subst 15844 15705 15151 15869 15871
subst 15711 15712 15573 15842 15872
* 15568 1
+ 55 15833
= 15874 15875
spec 5615 15564 5616
spec 15876 15151 15877
subst 15570 15707 15573 15873 15878
subst 15570 15573 15495 15704 15879
* 15565 523
* 15568 15088
= 15882 15874
refl 15881
law 15884
subst 15883 523 15151 15473 15885
* 1 15088
= 15089 15887
= 741 1
+ 15564 51
+ 15567 51
= 15891 1
+ 51 5635
+ 1 15893
+ 5 313
= 15895 5186
spec 34 1 2368
spec 33 51 15897
spec 15896 5635 15898
+ 5635 51
+ 1 15900
+ 6719 51
+ 5 15902
= 15903 8
+ 6719 1
+ 1 6719
= 15905 15906
spec 15 5635 2368
spec 15907 51 15908
refl 15901
law 15910
subst 15904 15900 15893 15909 15911
+ 15567 1
+ 5 15905
= 15913 15914
spec 22 5635 14456
spec 15915 51 15916
subst 15892 15901 15894 15912 15917
subst 15892 15894 15565 15899 15918
s 15564
= 1 15891
+ 15564 0
s 15922
+ 15567 0
s 15924
= 15925 193
add0 15564
law 15927
refl 15923
law 15929
subst 15926 15922 15564 15928 15930
addS 15564 0
law 15932
subst 15892 15923 15920 15931 15933
refl 15890
law 15935
subst 15921 15890 15920 15934 15936
= 741 193
= 643 1
* 15235 1
* 14642 5
= 15941 1
+ 55 335
+ 244 15291
= 15944 1
+ 1 335
+ 5 15291
= 15947 8
spec 15467 1 15468
refl 15946
law 15950
subst 15948 335 5635 15949 15951
+ 1 15291
= 15944 15953
refl 15943
law 15955
subst 15954 55 1 7972 15956
subst 15945 15946 15564 15952 15957
* 14642 1
+ 55 7223
= 15959 15960
spec 5615 112 5616
spec 15961 1 15962
subst 15942 15943 15564 15958 15963
= 643 64
refl 385
law 15966
subst 15965 380 15235 15441 15967
subst 15939 15940 15564 15964 15968
refl 522
law 15970
subst 15938 385 15564 15969 15971
subst 15889 15920 15890 15937 15972
subst 15889 15890 15565 15919 15973
refl 524
law 15975
subst 15888 522 15565 15974 15976
subst 15563 15881 15566 15886 15977
subst 15563 15566 15495 15880 15978
refl 525
law 15980
subst 15562 524 15495 15979 15981
subst 15091 15496 15101 15561 15982
subst 15091 15101 529 15491 15983
gen 15984
gen 15985
gen 15986
gen 15987
mp 534 15087 15988
intro 15989
imp 501 13885
all 15991
imp 15992 89
all 15993
imp 15994 89
imp 204 15995
all 15996
spec 15996 1 2368
spec 92 1 2368
mp 92 15998 15999
intro 16000
imp 384 13885
all 16002
imp 16003 89
all 16004
imp 16005 89
imp 234 16006
imp 15996 16007
all 16008
= 7 0
imp 16010 89
all 16011
imp 16012 89
imp 16013 512
all 16014
imp 16015 89
all 16016
imp 16017 89
imp 97 16018
ind 15996
* 6 112
s 16021
* 16022 1
* 264 0
s 16024
= 16023 16025
imp 16026 89
all 16027
imp 16028 89
imp 16013 16029
all 16030
spec 16016 0 2368
spec 181 1 2368
imp 97 186
imp 262 16034
all 3819
spec 125 193 2368
spec 16036 0 16037
spec 16035 1 16038
mp 16013 16039 2368
spec 97 1 2368
mp 97 16040 16041
mp 180 16033 16042
intro 16043
dne 16044
intro 16045
gen 16046
mp 16031 16032 16047
intro 16048
intro 16049
mp 16019 16020 16050
spec 13140 5 13141
mp 102 16052 13143
mp 234 16053 2368
mp 204 2368 16054
* 12624 17
s 16056
= 13895 16057
imp 16058 89
all 16059
imp 16060 89
imp 3631 16061
all 16062
imp 16063 89
all 16064
imp 16065 89
* 462 5
= 16067 14094
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
all 16072
* 592 5
= 16074 14105
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
all 16079
imp 16080 89
imp 3556 16081
imp 3379 16082
imp 12622 16083
imp 12615 16084
imp 12176 12672
imp 326 16086
all 16087
* 760 5
s 14130
= 16089 16090
imp 16091 89
all 16092
imp 16093 89
imp 16094 89
all 16095
imp 16096 89
imp 234 16097
imp 12753 16098
imp 16088 16099
imp 12668 16100
all 16101
= 313 597
imp 16103 89
all 16104
imp 16105 89
= 59 765
imp 16107 89
all 16108
imp 16109 89
imp 445 16110
imp 326 16111
all 16112
* 793 5
* 11900 1
s 16115
= 16114 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
all 16121
imp 16122 89
imp 234 16123
imp 457 16124
imp 16113 16125
imp 16106 16126
all 16127
all 16128
spec 478 112 2368
spec 16129 17 16130
spec 16102 17 16131
spec 16085 5 16132
mp 441 16133 2368
mp 453 16134 2368
spec 92 17 2368
mp 3323 16135 16136
mp 815 16137 2368
= 7 638
imp 16139 89
all 16140
imp 16141 89
* 14235 17
s 16143
= 14267 16144
imp 16145 89
all 16146
imp 16147 89
imp 16142 16148
all 16149
imp 16150 89
all 16151
imp 16152 89
= 7 848
imp 16154 89
all 16155
imp 16156 89
* 12893 1
* 12924 17
s 16159
= 16158 16160
imp 16161 89
all 16162
imp 16163 89
imp 16157 16164
all 16165
imp 16166 89
all 16167
imp 16168 89
* 127 16144
+ 16170 17
* 14235 16171
s 16172
= 14267 16173
imp 16174 89
all 16175
imp 16176 89
imp 16142 16177
all 16178
* 17 14094
+ 16180 1
spec 16167 16181 2368
* 793 1
= 16183 5
imp 16184 89
all 16185
imp 16186 89
s 14340
* 13944 16188
* 112 16188
+ 16190 5
* 12624 16191
s 16192
= 1 16173
* 14235 1
s 16195
* 127 16196
+ 16197 1
* 14235 16198
s 16199
* 14237 16196
= 16200 16201
* 12924 1
s 16203
* 5 16204
+ 16205 1
* 12924 16206
s 16207
* 12924 5
s 16209
* 16210 16204
= 16208 16211
all 16212
spec 489 12624 2368
spec 16213 112 16214
spec 16202 5 16215
refl 16193
law 16217
subst 16194 16193 16189 16216 16218
imp 3632 89
* 14237 16144
= 14267 16221
imp 16222 89
all 16223
imp 16224 89
* 12924 446
s 16226
= 16183 16227
imp 16228 89
all 16229
imp 16230 89
* 16227 5
= 16183 16232
imp 16233 89
all 16234
imp 16235 89
imp 16231 16236
= 14187 17
imp 16238 89
all 16239
imp 16240 89
= 14187 69
imp 16242 89
all 16243
imp 16244 89
imp 16241 16245
all 16246
* 193 590
s 16248
spec 346 16249 2368
spec 16247 13944 16250
spec 16237 16188 16251
= 7 446
imp 16253 89
all 16254
imp 16255 89
= 16158 16227
imp 16257 89
all 16258
imp 16259 89
imp 14264 16260
spec 16261 1 2368
spec 210 1 2368
spec 209 127 16263
spec 349 1 2368
spec 348 127 16265
mp 16142 16266 2368
mp 2778 16264 16267
mp 16220 16268 2368
mp 16256 16262 16269
mp 14271 16252 16270
mp 16225 2368 16271
intro 16272
* 12924 112
s 16274
* 16227 16275
= 16158 16276
imp 16277 89
all 16278
imp 16279 89
subst 3588 1 127 2368 3641
* 848 765
s 16282
* 16283 1
= 16284 5
imp 16285 89
all 16286
imp 16287 89
* 16188 13944
= 1 16221
* 14237 1
* 1 14237
= 16291 16292
spec 66 13944 2368
spec 16293 16188 16294
refl 16189
law 16296
subst 16290 16189 16289 16295 16297
* 11870 1
= 16299 16144
imp 16300 89
all 16301
imp 16302 89
= 16284 16275
imp 16304 89
all 16305
imp 16306 89
* 16275 5
= 16284 16308
imp 16309 89
all 16310
imp 16311 89
imp 16307 16312
* 1022 798
s 16314
* 16315 1
= 16316 17
imp 16317 89
all 16318
imp 16319 89
= 16316 69
imp 16321 89
all 16322
imp 16323 89
imp 16320 16324
all 16325
spec 346 11841 2368
spec 16326 16188 16327
spec 16313 13944 16328
* 11841 17
= 16330 16188
spec 16301 17 2368
mp 16331 16332 2368
intro 16333
mp 16303 16329 16334
subst 16288 16289 16189 16298 16335
subst 16280 127 1 16281 16336
mp 16225 2368 16337
intro 16338
mp 16220 16273 16339
intro 16340
dne 16341
subst 16187 16189 16193 16219 16342
intro 16343
gen 16344
mp 16179 16182 16345
intro 16346
mp 16169 2368 16347
intro 16348
gen 16349
mp 16070 2368 16350
intro 16351
dne 16352
mp 16153 2368 16353
intro 16354
gen 16355
mp 16073 16138 16356
intro 16357
dne 16358
mp 16066 2368 16359
intro 16360
gen 16361
mp 15994 16055 16362
intro 16363
dne 16364
intro 16365
intro 16366
gen 16367
mp 16009 16051 16368
mp 15997 16001 16369
intro 16370
intro 16371
gen 16372
gen 16373
mp 521 15990 16374
intro 16375
s 148
* 17 16377
+ 16378 5
* 112 16379
s 16380
= 16381 1
* 17 17
* 5 16383
* 1 16384
+ 7518 7420
+ 16385 16386
+ 51 16387
s 430
* 16389 16377
= 1 16390
= 16390 1
+ 51 7420
+ 51 7518
* 16393 16394
+ 51 7483
+ 51 6708
* 16396 16397
= 16398 1
+ 16385 7420
+ 16394 16400
* 5 15094
+ 16402 7483
+ 16397 16403
= 16404 1
+ 7518 16400
+ 51 16406
+ 6708 16403
+ 51 16408
= 16409 313
+ 16402 1
+ 6708 16411
+ 6708 1
+ 16402 16413
= 16412 16414
+ 6755 8
+ 6755 1
+ 5 16417
= 16416 16418
all 16419
spec 34 7518 2368
spec 16420 16385 16421
spec 16415 7420 16422
refl 16407
law 16424
subst 16410 16406 16387 16423 16425
+ 16397 1
+ 51 16413
= 16427 16428
spec 5188 7518 5189
spec 16429 16400 16430
subst 16405 16407 16388 16426 16431
* 51 16394
* 7420 16394
+ 16433 16434
* 51 16397
* 7483 16397
+ 16436 16437
= 16438 1
+ 16394 16434
+ 16397 16437
= 16441 16427
= 16437 1
+ 7420 16385
+ 7483 1
+ 1 7483
= 16445 16446
spec 15 7420 2368
spec 16447 16385 16448
* 7420 7518
+ 15387 16450
* 7483 51
* 7483 6708
+ 16452 16453
= 16454 1
+ 7420 16450
+ 7483 16453
= 16457 16445
= 16453 1
* 1 16383
* 5 16460
* 5 15093
* 17 16462
= 16463 1
* 64 16383
spec 7473 16383 7474
* 59 16383
* 69 15093
* 1 15093
= 16468 16469
refl 16467
law 16471
subst 16470 59 64 7521 16472
= 1 16468
spec 84 16383 7526
subst 16474 16467 16461 16475 16472
subst 16464 16467 16465 16473 16476
subst 16464 16465 16385 16466 16477
* 17 7518
* 5 16479
* 112 6708
* 17 16481
= 16482 70
= 16481 1
* 7518 17
* 6708 1
* 5 335
= 16486 16487
spec 85 17 7279
spec 16488 17 16489
* 70 17
* 148 112
= 16492 5635
spec 8899 1 8900
refl 16491
law 16495
subst 16493 70 7518 16494 16496
= 1 16492
spec 15327 1 15328
spec 7247 17 16499
subst 16498 16491 16479 16500 16496
subst 16484 16491 16485 16497 16501
subst 16484 16485 16460 16490 16502
refl 16480
law 16504
subst 16483 16479 16460 16503 16505
spec 8908 7518 8909
subst 16459 16480 16461 16506 16507
subst 16459 16461 16385 16478 16508
refl 16456
law 16510
subst 16458 16450 16385 16509 16511
+ 1 16453
= 16454 16513
spec 53 7420 2368
refl 16451
law 16516
subst 16514 15387 7420 16515 16517
subst 16455 16456 16444 16512 16518
* 7483 313
+ 16452 7486
= 16520 16521
* 15113 8
* 15113 5
+ 16524 15321
= 16523 16525
all 16526
spec 74 7420 2368
spec 16527 51 16528
spec 16522 7518 16529
subst 16443 16451 16444 16519 16530
subst 16443 16444 16400 16449 16531
refl 16440
law 16533
subst 16442 16434 16400 16532 16534
+ 1 16437
= 16438 16536
= 16436 1
* 51 51
* 51 7518
+ 16539 16540
* 51 6708
+ 16539 16542
= 16543 1
+ 51 16540
+ 51 16542
= 16546 313
spec 56 7518 2368
refl 16545
law 16549
subst 16547 16540 7518 16548 16550
+ 1 16542
= 16543 16552
spec 56 51 2368
refl 16541
law 16555
subst 16553 16539 51 16554 16556
subst 16544 16545 16394 16551 16557
* 51 313
+ 16539 55
= 16559 16560
spec 7401 51 7402
spec 16561 7518 16562
subst 16538 16541 16394 16558 16563
refl 16435
law 16565
subst 16537 16433 16394 16564 16566
subst 16439 16440 16401 16535 16567
* 16396 1
+ 55 7486
= 16569 16570
spec 5615 7420 5616
spec 16571 16394 16572
subst 16399 16435 16401 16568 16573
subst 16399 16401 16388 16432 16574
* 16393 480
* 16396 16377
= 16577 16569
= 16377 1
+ 7518 51
+ 1 6708
= 16413 16581
spec 15 7518 2368
spec 16582 51 16583
s 7518
+ 6708 51
= 1 16586
= 16586 1
+ 7518 0
s 16589
+ 6708 0
s 16591
= 16592 193
add0 7518
law 16594
refl 16590
law 16596
subst 16593 16589 7518 16595 16597
addS 7518 0
law 16599
subst 16588 16590 16585 16598 16600
refl 16580
law 16602
subst 16587 16580 16585 16601 16603
= 16377 193
refl 480
law 16606
subst 16605 70 7518 16494 16607
subst 16579 16585 16580 16604 16608
subst 16579 16580 16394 16584 16609
refl 16576
law 16611
subst 16578 480 16394 16610 16612
* 1 16377
= 16390 16614
= 16389 1
+ 7420 51
spec 16447 51 16448
s 7420
+ 7483 51
= 1 16620
= 16620 1
+ 7420 0
s 16623
+ 7483 0
s 16625
= 16626 193
add0 7420
law 16628
refl 16624
law 16630
subst 16627 16623 7420 16629 16631
addS 7420 0
law 16633
subst 16622 16624 16619 16632 16634
refl 16617
law 16636
subst 16621 16617 16619 16635 16637
= 16389 193
refl 485
law 16640
subst 16639 69 7420 8901 16641
subst 16616 16619 16617 16638 16642
subst 16616 16617 16393 16618 16643
refl 486
law 16645
subst 16615 485 16393 16644 16646
subst 16392 16576 16395 16613 16647
subst 16392 16395 16388 16575 16648
subst 16391 486 16388 16649 16646
+ 16387 51
+ 6708 7483
+ 16402 16652
+ 16653 51
= 16654 1
+ 51 16386
+ 16385 16656
+ 16402 313
+ 51 16411
= 16658 16659
* 17 15116
+ 16661 8
+ 16661 1
+ 5 16663
= 16662 16664
all 16665
spec 34 16385 2368
spec 16666 51 16667
spec 16660 16386 16668
+ 16386 51
+ 16385 16670
+ 16652 51
+ 16402 16672
= 16673 16411
= 16672 1
+ 7518 16393
+ 6708 313
= 16677 16428
spec 16420 51 16421
spec 16678 7420 16679
+ 7518 16617
+ 6708 16620
= 16682 16413
refl 16681
law 16684
subst 16683 16617 16393 16618 16685
+ 16652 1
+ 6708 16445
= 16687 16688
+ 6755 5
+ 16690 1
= 16691 16416
all 16692
spec 23 7518 2368
spec 16693 7420 16694
spec 16689 51 16695
subst 16675 16681 16676 16686 16696
subst 16675 16676 16656 16680 16697
refl 16671
law 16699
subst 16674 16670 16656 16698 16700
+ 16653 1
+ 16402 16687
= 16702 16703
+ 16661 5
+ 16705 1
= 16706 16662
all 16707
spec 23 16385 2368
spec 16708 16386 16709
spec 16704 51 16710
subst 16655 16671 16657 16701 16711
subst 16655 16657 16388 16669 16712
s 16387
= 1 16654
+ 16387 0
s 16716
+ 16653 0
s 16718
= 16719 193
add0 16387
law 16721
refl 16717
law 16723
subst 16720 16716 16387 16722 16724
addS 16387 0
law 16726
subst 16655 16717 16714 16725 16727
refl 16651
law 16729
subst 16715 16651 16714 16728 16730
= 16381 193
= 16380 1
* 1 7420
+ 16734 5
+ 1 16735
* 17 16736
* 5 7483
+ 16738 17
+ 5 16739
* 112 16740
= 16741 1
* 17 16735
+ 70 16743
* 112 16739
+ 148 16745
= 16746 1
+ 7518 16743
+ 6708 16745
= 16749 16413
= 16745 1
* 17 16734
+ 16752 69
* 112 16738
+ 16754 430
= 16755 1
+ 16385 69
+ 16402 430
= 16758 16411
refl 16757
law 16760
subst 16759 69 7420 8901 16761
+ 1 430
= 16755 16763
= 16754 1
* 17 7420
* 1 16766
* 5 15762
= 16768 59
= 15762 1
* 7420 17
spec 8908 17 8909
* 69 17
= 15768 5635
refl 16773
law 16775
subst 16774 69 7420 8901 16776
= 1 15768
* 430 1
* 112 70
= 16779 16780
spec 15327 5 15328
spec 16781 17 16782
subst 16778 16773 16766 16783 16776
subst 16770 16773 16771 16777 16784
subst 16770 16771 16384 16772 16785
refl 16767
law 16787
subst 16769 16766 16384 16786 16788
* 7518 7420
spec 16488 7420 16489
* 70 7420
* 148 7483
= 16793 15092
refl 16792
law 16795
subst 16794 70 7518 16494 16796
= 1 16793
spec 7247 7420 16499
subst 16798 16792 16752 16799 16796
subst 16765 16792 16790 16797 16800
subst 16765 16790 16767 16791 16801
subst 16765 16767 16385 16789 16802
refl 16753
law 16804
subst 16764 16752 16385 16803 16805
subst 16756 16757 16400 16762 16806
+ 16738 1
* 112 16808
+ 16754 335
= 16809 16810
spec 15294 16734 15295
spec 16811 5 16812
subst 16751 16753 16400 16807 16813
refl 16748
law 16815
subst 16750 16743 16400 16814 16816
+ 1 16745
= 16746 16818
refl 16744
law 16820
subst 16819 70 7518 16494 16821
subst 16747 16748 16406 16817 16822
spec 15294 1 15295
spec 7953 16735 16824
subst 16742 16744 16406 16823 16825
subst 16742 16406 16387 16423 16826
= 16380 335
= 16379 1
+ 16735 1
+ 16739 5
= 16831 1
+ 16734 13
+ 16738 8
+ 5 16808
= 16834 16835
* 17 15113
+ 16837 8
+ 16837 1
+ 5 16839
= 16838 16840
all 16841
spec 34 16734 2368
spec 16842 1 16843
spec 16836 5 16844
+ 16734 8
+ 16738 18
= 16847 16808
refl 16846
law 16849
subst 16848 8 13 14695 16850
+ 16739 1
+ 16738 25
= 16852 16853
+ 16837 5
+ 16855 1
= 16856 16838
all 16857
spec 23 16734 2368
spec 16858 5 16859
spec 16854 1 16860
subst 16832 16846 16833 16851 16861
subst 16832 16833 16736 16845 16862
= 16379 13
= 16378 1
* 5 16394
* 17 16397
= 16867 1
+ 5 16734
spec 13858 16734 13859
* 5 7518
+ 4141 16871
* 17 6708
+ 14509 16873
= 16874 1
+ 5 16871
+ 17 16873
= 16877 25
= 16873 1
* 64 17
spec 7473 17 7474
* 59 17
* 69 112
= 16883 5635
refl 16882
law 16885
subst 16884 59 64 7521 16886
= 1 16883
spec 84 17 7526
subst 16888 16882 16871 16889 16886
subst 16879 16882 16880 16887 16890
subst 16879 16880 16734 16881 16891
refl 16876
law 16893
subst 16878 16871 16734 16892 16894
+ 1 16873
= 16874 16896
refl 16872
law 16898
subst 16897 4141 5 14527 16899
subst 16875 16876 16869 16895 16900
spec 14534 7518 14535
subst 16868 16872 16869 16901 16902
subst 16868 16869 16735 16870 16903
= 16378 70
refl 481
law 16906
subst 16905 480 16394 16610 16907
subst 16865 16866 16735 16904 16908
refl 482
law 16910
subst 16864 481 16735 16909 16911
subst 16829 16830 16736 16863 16912
refl 483
law 16914
subst 16828 482 16736 16913 16915
subst 16733 16737 16387 16827 16916
refl 484
law 16918
subst 16732 483 16387 16917 16919
subst 16382 16714 16651 16731 16920
subst 16382 16651 16388 16713 16921
subst 16382 16388 486 16650 16922
gen 16923
gen 16924
gen 16925
mp 490 16376 16926
intro 16927
* 11231 5
* 11841 1
s 16930
= 16929 16931
imp 16932 89
all 16933
imp 16934 89
imp 16935 89
all 16936
imp 16937 89
= 58 446
imp 16939 89
all 16940
spec 12621 193 2368
spec 317 1 2368
mp 317 16942 16943
imp 710 186
imp 12477 16945
spec 16036 17 16037
spec 16946 112 16947
+ 193 5
= 16949 17
spec 499 5 2368
+ 6 17
= 16952 1
+ 51 13
+ 168 5
= 1 16955
= 16955 1
+ 51 17
+ 16958 5
= 16959 1
+ 51 18
= 16961 313
refl 5186
law 16963
subst 16962 8 13 14695 16964
+ 16958 1
+ 51 25
= 16966 16967
spec 5188 5 5189
spec 16968 1 16969
subst 16960 5186 16954 16965 16970
= 16955 13
= 168 1
+ 5 51
spec 13858 51 13859
+ 17 51
= 1 16976
= 16976 1
s 3876
s 3878
= 16980 193
refl 16979
law 16982
subst 16981 3876 5 4136 16983
addS 5 0
law 16985
subst 16978 16979 6 16984 16986
refl 16974
law 16988
subst 16977 16974 6 16987 16989
subst 16973 16974 5184 16975 16990
refl 7
law 16992
subst 16972 6 5184 16991 16993
subst 16957 5185 16954 16971 16994
subst 16956 7 16954 16995 16993
+ 313 5
spec 5188 1 5189
spec 5187 5 16998
= 16952 42
= 6 1
+ 1 51
spec 15 1 2368
spec 14 51 17003
= 1 16974
= 16974 1
+ 1 0
s 17007
= 16979 193
add0 1
law 17010
refl 17008
law 17012
subst 17009 17007 1 17011 17013
addS 1 0
law 17015
subst 17006 17008 193 17014 17016
refl 17002
law 17018
subst 17005 17002 193 17017 17019
subst 17001 17002 313 17004 17020
refl 16949
law 17022
subst 17000 193 313 17021 17023
subst 16953 16997 16954 16999 17024
subst 16953 16954 7 16996 17025
subst 16953 7 17 2368 17026
mp 16950 16951 17027
intro 17028
mp 501 16948 17029
mp 1311 17030 2368
mp 3556 16944 17031
* 12775 5
s 16299
= 17033 17034
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
all 17039
imp 17040 89
* 11231 1
* 11230 11230
* 11230 17043
s 17044
= 17042 17045
imp 17046 89
all 17047
= 313 11230
imp 17049 89
all 17050
imp 17051 89
spec 428 458 2368
spec 10219 446 10220
mp 10209 17054 10222
mp 12668 17055 2368
mp 17052 17053 17056
* 638 765
s 17058
* 17059 5
s 16284
= 17060 17061
imp 17062 89
all 17063
imp 17064 89
imp 17065 89
all 17066
imp 17067 89
* 636 17
* 636 12774
* 17069 17070
+ 17071 5
* 12775 17072
= 17073 17034
imp 17074 89
all 17075
imp 17076 89
* 380 11230
* 9726 17078
+ 17079 1
spec 17066 17080 2368
* 11231 17080
* 11841 17079
s 17083
= 17082 17084
spec 17075 17079 2368
= 17073 1
* 11231 17079
+ 17088 17042
* 12775 17071
+ 17090 17033
= 17091 1
+ 17088 17045
* 12774 12774
* 12774 17094
s 17095
+ 17090 17096
= 17097 1
* 591 17079
s 17099
+ 17088 17100
* 11779 17071
s 17102
+ 17090 17103
= 17104 1
+ 11231 591
* 17106 17079
s 17107
+ 12775 11779
* 17109 17071
s 17110
* 1 17071
s 17112
= 17111 17113
= 1 11870
= 11870 1
+ 380 168
* 17117 590
s 17118
+ 636 380
* 17120 597
s 17121
= 17122 1
+ 11230 591
s 17124
= 1 17109
+ 12775 1
+ 12774 1
s 17128
= 17127 17129
spec 11 11230 2368
spec 17130 591 17131
refl 17106
law 17133
subst 17126 17106 17125 17132 17134
= 17122 193
* 17120 1
+ 646 385
= 17137 17138
+ 638 5
* 17140 1
+ 4279 59
= 17141 17142
all 17143
spec 80 380 2368
spec 17144 168 17145
spec 17139 590 17146
refl 17119
law 17148
subst 17136 17118 17124 17147 17149
subst 17123 17125 17106 17135 17150
s 5570
= 11870 17152
s 1446
= 1 17120
addS 380 17
law 17156
refl 17117
law 17158
subst 17155 17117 17154 17157 17159
= 638 193
+ 636 112
= 1 17162
refl 1446
law 17164
subst 17163 1446 127 2368 17165
refl 636
law 17167
subst 17161 127 1446 17166 17168
subst 14663 17154 17117 17160 17169
refl 11841
law 17171
subst 17153 636 17117 17170 17172
subst 17116 17119 17106 17151 17173
subst 17115 11841 17106 17174 17172
refl 17108
law 17176
subst 17114 17106 11841 17175 17177
+ 17088 17099
s 17179
+ 17090 17102
s 17181
= 17182 193
= 1 17110
* 17109 1
* 12775 1
* 11779 1
+ 17186 17187
= 17185 17188
+ 17059 5
* 17190 1
* 17059 1
+ 17192 59
= 17191 17193
all 17194
spec 80 11231 2368
spec 17195 591 17196
spec 17189 17079 17197
refl 17107
law 17199
subst 17184 17107 17179 17198 17200
refl 17180
law 17202
subst 17183 17179 17107 17201 17203
addS 17088 17099
law 17205
subst 17105 17180 17108 17204 17206
subst 17105 17108 17084 17178 17207
+ 17090 193
= 17097 17209
= 1 17102
= 17102 1
* 168 9726
* 590 17078
* 17213 17214
* 597 17070
* 1 17216
= 17217 17095
* 380 17069
= 1 17219
= 17219 1
* 380 278
* 636 10993
= 17223 646
refl 17222
law 17225
subst 17224 278 590 2368 17226
+ 16738 6708
+ 7420 17228
+ 5 17229
= 1 17223
= 17223 1
+ 5 7420
* 15235 17233
* 14642 15096
= 17235 1
+ 17233 17228
+ 15096 1
+ 17 16445
= 17238 17239
spec 14415 7420 14416
spec 17240 17228 17241
* 51 17233
* 112 17233
+ 17243 17244
* 51 15096
* 127 15096
+ 17246 17247
= 17248 1
+ 17233 17244
+ 15096 17247
= 17251 17238
= 17247 1
+ 6708 16738
+ 1 6755
= 16417 17255
spec 15 6708 2368
spec 17256 16738 17257
* 112 7420
+ 148 17259
* 127 7483
+ 146 17261
= 17262 1
+ 6708 17259
+ 6755 17261
= 17265 16417
= 17261 1
* 5 430
* 17 9455
= 17269 70
refl 17268
law 17271
subst 17270 430 7483 15469 17272
* 6708 17
* 6755 1
* 17 7223
= 17275 17276
spec 7248 112 7249
spec 17277 17 17278
* 148 17
* 146 112
= 17281 5635
refl 17280
law 17283
subst 17282 148 6708 15801 17284
= 1 17281
* 146 1
* 127 70
= 17287 17288
spec 7208 5 7209
spec 17289 17 17290
subst 17286 17280 17259 17291 17284
subst 17267 17280 17274 17285 17292
subst 17267 17274 17268 17279 17293
subst 17267 17268 16738 17273 17294
refl 17264
law 17296
subst 17266 17259 16738 17295 17297
+ 1 17261
= 17262 17299
refl 17260
law 17301
subst 17300 148 6708 15801 17302
subst 17263 17264 17254 17298 17303
* 127 25
+ 146 7223
= 17305 17306
* 446 8
+ 7204 7282
= 17308 17309
all 17310
spec 74 112 2368
spec 17311 5 17312
spec 17307 7420 17313
subst 17253 17260 17254 17304 17314
subst 17253 17254 17228 17258 17315
refl 17250
law 17317
subst 17252 17244 17228 17316 17318
+ 1 17247
= 17248 17320
= 17246 1
* 51 7420
+ 244 17323
+ 5537 15846
= 17325 1
+ 5 17323
+ 17 15846
= 17328 25
spec 56 7420 2368
refl 17327
law 17331
subst 17329 17323 7420 17330 17332
+ 1 15846
= 17325 17334
refl 17324
law 17336
subst 17335 244 5 7578 17337
subst 17326 17327 17233 17333 17338
spec 15866 7420 15867
subst 17322 17324 17233 17339 17340
refl 17245
law 17342
subst 17321 17243 17233 17341 17343
subst 17249 17250 17237 17319 17344
spec 15961 17233 15962
subst 17236 17245 17237 17345 17346
subst 17236 17237 17230 17242 17347
* 15235 278
* 14642 10993
= 17350 15959
= 10993 1
* 16958 5
* 15235 17
= 17354 1
+ 244 69
+ 5537 430
= 17357 1
+ 5 69
+ 17 430
= 17360 25
refl 17359
law 17362
subst 17361 69 7420 8901 17363
= 17357 16763
refl 17356
law 17366
subst 17365 244 5 7578 17367
subst 17358 17359 17233 17364 17368
= 15940 15943
spec 5615 17 5616
spec 17370 5 17371
subst 17355 17356 17233 17369 17372
= 10993 7518
= 380 1
spec 12292 51 12293
= 1 15424
= 15424 1
= 15428 193
add0 17
law 17380
refl 16980
law 17382
subst 17379 3878 17 17381 17383
addS 17 0
law 17385
subst 17378 16980 168 17384 17386
refl 16976
law 17388
subst 17377 16976 168 17387 17389
subst 17375 16976 16958 17376 17390
refl 278
law 17392
subst 17374 168 16958 17391 17393
subst 17352 17353 17233 17373 17394
refl 17349
law 17396
subst 17351 278 17233 17395 17397
* 1 10993
= 17223 17399
subst 17400 380 15235 15441 17226
subst 17232 17349 17234 17398 17401
subst 17232 17234 17230 17348 17402
subst 17231 17222 17230 17403 17226
+ 5 6708
* 16958 17405
+ 17 6755
* 15235 17407
= 17408 1
+ 7420 16738
+ 17405 17410
+ 7483 16837
+ 17407 17412
= 17413 1
+ 6708 17410
+ 5 17415
+ 6755 17412
+ 17 17417
= 17418 25
= 17417 1
+ 7420 17254
+ 6755 16837
+ 7483 17422
= 17423 16445
refl 17421
law 17425
subst 17424 17254 17228 17258 17426
+ 6755 16445
+ 7483 16417
= 17428 17429
+ 6710 8
+ 6710 1
+ 5 17432
= 17431 17433
all 17434
spec 34 6708 2368
spec 17435 7420 17436
spec 17430 16738 17437
subst 17420 17421 17229 17427 17438
refl 17416
law 17440
subst 17419 17415 17229 17439 17441
+ 17407 1
+ 17 16417
= 17443 17444
spec 14415 6708 14416
spec 17445 17410 17446
subst 17414 17416 17230 17442 17447
* 51 17405
* 17 17405
+ 17449 17450
* 51 17407
* 112 17407
+ 17452 17453
= 17454 1
+ 17405 17450
+ 17407 17453
= 17457 17443
= 17453 1
+ 69 16873
* 112 6755
+ 430 17461
= 17462 1
+ 7420 16873
+ 7483 17461
= 17465 16445
= 17461 1
* 7420 112
spec 8908 112 8909
* 430 127
= 17470 7324
refl 16883
law 17472
subst 17471 69 7420 8901 17473
= 1 17470
spec 16781 112 16782
subst 17475 16883 16873 17476 17473
subst 17467 16883 17468 17474 17477
subst 17467 17468 16738 17469 17478
refl 17464
law 17480
subst 17466 16873 16738 17479 17481
+ 1 17461
= 17462 17483
refl 17460
law 17485
subst 17484 69 7420 8901 17486
subst 17463 17464 17410 17482 17487
* 112 25
+ 430 335
= 17489 17490
spec 15294 5 15295
spec 17491 6708 17492
subst 17459 17460 17410 17488 17493
refl 17456
law 17495
subst 17458 17450 17410 17494 17496
+ 1 17453
= 17454 17498
= 17452 1
+ 244 16542
* 51 6755
+ 5537 17502
= 17503 1
+ 5 16542
+ 17 17502
= 17506 25
spec 56 6708 2368
refl 17505
law 17509
subst 17507 16542 6708 17508 17510
+ 1 17502
= 17503 17512
refl 17501
law 17514
subst 17513 244 5 7578 17515
subst 17504 17505 17405 17511 17516
spec 15866 6708 15867
subst 17500 17501 17405 17517 17518
refl 17451
law 17520
subst 17499 17449 17405 17519 17521
subst 17455 17456 17411 17497 17522
spec 17370 17405 17371
subst 17409 17451 17411 17523 17524
subst 17409 17411 17230 17448 17525
* 16958 9726
* 15235 17069
= 17528 15940
= 17069 1
* 15235 5
* 14642 17
= 17532 1
+ 244 148
+ 5537 146
= 17535 1
+ 5 148
+ 17 146
= 17538 25
refl 17537
law 17540
subst 17539 148 6708 15801 17541
+ 1 146
= 17535 17543
refl 17534
law 17545
subst 17544 244 5 7578 17546
subst 17536 17537 17405 17542 17547
spec 15961 5 15962
subst 17533 17534 17405 17548 17549
= 17069 7518
refl 9726
law 17552
subst 17551 380 15235 15441 17553
subst 17530 17531 17405 17550 17554
refl 17527
law 17556
subst 17529 9726 17405 17555 17557
* 1 17069
= 17219 17559
refl 17213
law 17561
subst 17560 168 16958 17391 17562
subst 17221 17527 17406 17558 17563
subst 17221 17406 17230 17526 17564
subst 17221 17230 17222 17404 17565
subst 17221 17222 11230 17227 17566
subst 17220 17213 11230 17567 17562
* 12774 1
= 17569 17095
= 1 17216
= 17216 1
* 590 380
* 17573 11230
* 597 636
* 17575 12774
* 1 12774
= 17576 17577
spec 5571 380 5572
refl 17574
law 17580
subst 17578 17573 11230 17579 17581
= 1 17576
* 17575 1
* 597 646
= 17584 17585
spec 7692 380 7693
spec 17586 11230 17587
subst 17583 17574 17214 17588 17581
subst 17572 17574 17043 17582 17589
refl 17214
law 17591
subst 17571 17214 17043 17590 17592
refl 17044
law 17594
subst 17570 17043 17214 17593 17595
subst 17218 11230 17213 17568 17596
* 17069 1
* 11779 17598
* 17219 5569
= 17599 17600
* 11825 59
* 643 7803
= 17602 17603
all 17604
* 5510 59
* 952 70
= 17606 17607
all 17608
all 17609
spec 436 168 2368
spec 17610 590 17611
spec 17605 9726 17612
spec 17601 17078 17613
subst 17212 17215 17044 17597 17614
refl 17099
law 17616
subst 17211 17099 17044 17615 17617
refl 17093
law 17619
subst 17210 17044 17099 17618 17620
subst 17098 17101 17084 17208 17621
+ 17090 1
= 17091 17623
refl 17089
law 17625
subst 17624 17042 17045 2368 17626
subst 17092 17093 17084 17622 17627
+ 17071 1
* 12775 17629
+ 17090 17186
= 17630 17631
* 17059 8
+ 17060 17192
= 17633 17634
all 17635
spec 74 11231 2368
spec 17636 17079 17637
spec 17632 1 17638
subst 17087 17089 17084 17628 17639
mp 17085 17086 17640
intro 17641
mp 17077 17081 17642
intro 17643
mp 17068 2368 17644
intro 17645
gen 17646
mp 17048 17057 17647
intro 17648
dne 17649
mp 17041 2368 17650
intro 17651
gen 17652
mp 16941 17032 17653
intro 17654
dne 17655
mp 16938 2368 17656
intro 17657
gen 17658
mp 233 2368 17659
intro 17660
dne 17661
intro 17662
intro 17663
intro 17664
intro 17665
gen 17666
gen 17667
gen 17668
gen 17669
mp 479 16928 17670
intro 17671
* 9455 69
= 17673 1
* 112 83
* 112 69
* 127 17676
= 17677 1
* 112 7472
* 146 148
= 1 17680
spec 17289 70 17290
refl 432
law 17683
subst 17681 432 17679 17682 17684
= 17677 7223
= 17676 1
* 17 148
= 1 17688
= 17688 1
= 17688 70
refl 7472
law 17692
subst 17691 70 7518 16494 17693
subst 17690 16871 16734 16892 17694
subst 17689 7472 16734 17695 17693
* 17 64
= 17259 1
* 1 69
= 17268 59
refl 17699
law 17701
subst 17700 69 7420 8901 17702
* 7518 5
spec 16488 5 16489
* 70 5
= 17280 7518
refl 17706
law 17708
subst 17707 70 7518 16494 17709
= 1 17280
spec 7247 5 16499
subst 17711 17706 17697 17712 17709
subst 17698 17706 17704 17710 17713
subst 17698 17704 17699 17705 17714
subst 17698 17699 16734 17703 17715
= 17676 335
refl 83
law 17718
subst 17717 59 64 7521 17719
subst 17687 17697 16734 17716 17720
subst 17687 16734 7472 17696 17721
refl 17675
law 17723
subst 17686 83 7472 17722 17724
subst 17678 17679 432 17685 17725
spec 15777 59 15778
subst 17674 17675 432 17726 17727
gen 17728
gen 17729
gen 17730
gen 17731
mp 437 17672 17732
intro 17733
spec 419 1 2368
mp 326 17735 2368
* 17 16383
s 17737
= 979 17738
imp 17739 89
all 17740
imp 17741 89
s 59
* 6 17743
= 17744 423
spec 17740 17743 2368
s 64
* 193 17747
* 1 1
* 1 17749
s 17750
= 17748 17751
subst 3314 5 193 2368 3585
* 6 5
s 17754
* 11467 17755
= 17756 1
+ 17749 17750
+ 17749 17758
+ 17749 17759
+ 1 17760
+ 1 17761
+ 1 17762
+ 51 17763
+ 51 17764
* 193 193
* 193 17766
s 17767
* 6 6
* 6 17769
s 17770
= 1 17771
= 17771 1
+ 17764 51
+ 421 422
+ 421 17775
+ 421 17776
+ 5 17777
+ 5 17778
+ 5 17779
+ 51 17780
+ 17781 51
= 17782 1
+ 17763 51
+ 51 17784
+ 17780 51
+ 51 17786
= 17787 313
= 17786 1
+ 51 17762
+ 1 17790
spec 15896 17762 15898
+ 17762 51
+ 1 17793
+ 17779 51
+ 5 17795
= 17796 8
= 17795 1
+ 51 17761
+ 1 17799
spec 15896 17761 15898
+ 17761 51
+ 1 17802
+ 17778 51
+ 5 17804
= 17805 8
= 17804 1
+ 51 17760
+ 1 17808
spec 15896 17760 15898
+ 17760 51
+ 1 17811
+ 17777 51
+ 5 17813
= 17814 8
= 17813 1
+ 51 17759
+ 17749 17817
+ 421 313
+ 421 1
+ 51 17820
= 17819 17821
+ 16383 8
+ 16383 1
+ 5 17824
= 17823 17825
all 17826
spec 34 17749 2368
spec 17827 51 17828
spec 17822 17759 17829
+ 17759 51
+ 17749 17831
+ 17776 51
+ 421 17833
= 17834 17820
= 17833 1
+ 51 17758
+ 17749 17837
spec 17822 17758 17829
+ 17758 51
+ 17749 17840
+ 17775 51
+ 421 17842
= 17843 17820
= 17842 1
+ 51 17750
+ 17749 17846
spec 17822 17750 17829
+ 17750 51
+ 17749 17849
+ 422 51
+ 421 17851
= 17852 17820
+ 422 1
+ 1 422
= 17854 17855
spec 15 17750 2368
spec 17856 51 17857
refl 17850
law 17859
subst 17853 17849 17846 17858 17860
+ 17775 1
+ 421 17854
= 17862 17863
+ 16383 5
+ 17865 1
= 17866 17823
all 17867
spec 23 17749 2368
spec 17868 17750 17869
spec 17864 51 17870
subst 17845 17850 17847 17861 17871
subst 17845 17847 17837 17848 17872
refl 17841
law 17874
subst 17844 17840 17837 17873 17875
+ 17776 1
+ 421 17862
= 17877 17878
spec 17868 17758 17869
spec 17879 51 17880
subst 17836 17841 17838 17876 17881
subst 17836 17838 17817 17839 17882
refl 17832
law 17884
subst 17835 17831 17817 17883 17885
+ 17777 1
+ 421 17877
= 17887 17888
spec 17868 17759 17869
spec 17889 51 17890
subst 17816 17832 17818 17886 17891
subst 17816 17818 17808 17830 17892
refl 17812
law 17894
subst 17815 17811 17808 17893 17895
+ 17778 1
+ 5 17887
= 17897 17898
spec 22 17760 14456
spec 17899 51 17900
subst 17807 17812 17809 17896 17901
subst 17807 17809 17799 17810 17902
refl 17803
law 17904
subst 17806 17802 17799 17903 17905
+ 17779 1
+ 5 17897
= 17907 17908
spec 22 17761 14456
spec 17909 51 17910
subst 17798 17803 17800 17906 17911
subst 17798 17800 17790 17801 17912
refl 17794
law 17914
subst 17797 17793 17790 17913 17915
+ 17780 1
+ 5 17907
= 17917 17918
spec 22 17762 14456
spec 17919 51 17920
subst 17789 17794 17791 17916 17921
subst 17789 17791 17764 17792 17922
refl 17785
law 17924
subst 17788 17784 17764 17923 17925
+ 17781 1
+ 51 17917
= 17927 17928
spec 5188 17763 5189
spec 17929 51 17930
subst 17783 17785 17765 17926 17931
s 17764
= 1 17782
+ 17764 0
s 17935
+ 17781 0
s 17937
= 17938 193
add0 17764
law 17940
refl 17936
law 17942
subst 17939 17935 17764 17941 17943
addS 17764 0
law 17945
subst 17783 17936 17933 17944 17946
refl 17774
law 17948
subst 17934 17774 17933 17947 17949
= 17771 193
= 17770 1
+ 1 17749
+ 1 17953
+ 51 17954
* 313 17955
+ 5 421
+ 5 17957
+ 51 17958
* 5184 17959
= 17960 1
+ 1 17759
+ 17955 17962
+ 5 17776
+ 17959 17964
= 17965 1
+ 17954 17962
+ 51 17967
+ 17958 17964
+ 51 17969
= 17970 313
= 17969 1
+ 17953 17962
+ 1 17973
+ 17957 17964
+ 5 17975
= 17976 8
= 17975 1
+ 17749 17962
+ 1 17979
+ 421 17964
+ 5 17981
= 17982 8
+ 421 8
+ 5 17820
= 17984 17985
spec 17827 1 17828
spec 17986 17759 17987
refl 17980
law 17989
subst 17983 17979 17761 17988 17990
+ 17957 1
= 17992 17985
spec 22 17749 14456
spec 17993 17962 17994
subst 17978 17980 17762 17991 17995
refl 17974
law 17997
subst 17977 17973 17762 17996 17998
+ 17958 1
+ 5 17992
= 18000 18001
spec 22 17953 14456
spec 18002 17962 18003
subst 17972 17974 17763 17999 18004
refl 17968
law 18006
subst 17971 17967 17763 18005 18007
+ 17959 1
+ 51 18000
= 18009 18010
spec 5188 17954 5189
spec 18011 17962 18012
subst 17966 17968 17764 18008 18013
* 51 17955
* 1 17955
+ 18015 18016
* 51 17959
* 5 17959
+ 18018 18019
= 18020 1
+ 17955 18016
+ 17959 18019
= 18023 18009
= 18019 1
* 1 17954
+ 52 18026
* 5 17958
+ 4141 18028
= 18029 1
+ 1 18026
+ 5 18028
= 18032 8
= 18028 1
* 1 17953
+ 17749 18035
* 5 17957
+ 421 18037
= 18038 17820
* 5 8
+ 421 59
= 18040 18041
spec 73 1 14555
spec 18042 17749 18043
refl 18036
law 18045
subst 18039 18035 17758 18044 18046
spec 18042 17953 18043
subst 18034 18036 17759 18047 18048
refl 18031
law 18050
subst 18033 18026 17759 18049 18051
+ 1 18028
= 18029 18053
refl 18027
law 18055
subst 18054 52 1 4144 18056
subst 18030 18031 17962 18052 18057
spec 14569 17954 14570
subst 18025 18027 17962 18058 18059
refl 18022
law 18061
subst 18024 18016 17962 18060 18062
+ 1 18019
= 18020 18064
= 18018 1
* 51 17954
+ 16539 18067
* 51 17958
+ 16539 18069
= 18070 1
+ 51 18067
+ 51 18069
= 18073 313
= 18069 1
* 51 17953
+ 55 18076
* 51 17957
+ 244 18078
= 18079 1
+ 1 18076
+ 5 18078
= 18082 8
= 18078 1
* 51 17749
+ 55 18085
* 51 421
+ 244 18087
= 18088 1
+ 1 18085
+ 5 18087
= 18091 8
spec 56 17749 2368
refl 18090
law 18094
subst 18092 18085 17749 18093 18095
+ 1 18087
= 18088 18097
refl 18086
law 18099
subst 18098 55 1 7972 18100
subst 18089 18090 17953 18096 18101
spec 7401 1 7402
spec 7400 17749 18103
subst 18084 18086 17953 18102 18104
refl 18081
law 18106
subst 18083 18076 17953 18105 18107
+ 1 18078
= 18079 18109
refl 18077
law 18111
subst 18110 55 1 7972 18112
subst 18080 18081 17954 18108 18113
spec 7400 17953 18103
subst 18075 18077 17954 18114 18115
refl 18072
law 18117
subst 18074 18067 17954 18116 18118
+ 1 18069
= 18070 18120
refl 18068
law 18122
subst 18121 16539 51 16554 18123
subst 18071 18072 17955 18119 18124
spec 16561 17954 16562
subst 18066 18068 17955 18125 18126
refl 18017
law 18128
subst 18065 18015 17955 18127 18129
subst 18021 18022 17963 18063 18130
spec 5615 1 5616
spec 5614 17955 18132
subst 17961 18017 17963 18131 18133
subst 17961 17963 17764 18014 18134
* 313 17766
* 5184 17769
= 18137 5612
= 17769 1
* 313 313
* 5184 5184
= 18141 1
+ 313 17953
spec 5187 17953 16998
* 1 313
+ 16559 18145
* 51 5184
* 5 5184
+ 18147 18148
= 18149 1
+ 313 18145
+ 5184 18148
= 18152 5185
= 18148 1
+ 52 17749
+ 4141 421
+ 1 421
= 18156 18157
refl 18155
law 18159
subst 18158 52 1 4144 18160
spec 14569 1 14570
subst 18154 18155 17953 18161 18162
refl 18151
law 18164
subst 18153 18145 17953 18163 18165
+ 1 18148
= 18149 18167
= 18147 1
+ 16539 244
= 18170 1
+ 51 55
+ 51 244
= 18173 313
refl 18172
law 18175
subst 18174 55 1 7972 18176
+ 1 244
= 18170 18178
refl 16560
law 18180
subst 18179 16539 51 16554 18181
subst 18171 18172 313 18177 18182
spec 16561 1 16562
subst 18169 16560 313 18183 18184
refl 18146
law 18186
subst 18168 16559 313 18185 18187
subst 18150 18151 18143 18166 18188
spec 5614 313 18132
subst 18142 18146 18143 18189 18190
subst 18142 18143 17955 18144 18191
* 313 193
* 5184 6
= 18194 5612
refl 18193
law 18196
subst 18195 193 313 17021 18197
* 1 6
= 17769 18199
refl 17766
law 18201
subst 18200 193 313 17021 18202
subst 18139 18193 18140 18198 18203
subst 18139 18140 17955 18192 18204
refl 18136
law 18206
subst 18138 17766 17955 18205 18207
* 1 17769
= 17770 18209
refl 17767
law 18211
subst 18210 193 313 17021 18212
subst 17952 18136 17956 18208 18213
subst 17952 17956 17764 18135 18214
refl 17768
law 18216
subst 17951 17767 17764 18215 18217
subst 17773 17933 17774 17950 18218
subst 17773 17774 17765 17932 18219
subst 17772 17768 17765 18220 18217
+ 51 313
+ 51 17953
* 18222 18223
+ 51 5184
+ 51 17957
* 18225 18226
= 18227 1
+ 1 17962
+ 51 18229
+ 18223 18230
+ 5 17964
+ 51 18232
+ 18226 18233
= 18234 1
+ 17953 18230
+ 51 18236
+ 17957 18233
+ 51 18238
= 18239 313
= 18238 1
+ 17749 18230
+ 1 18242
+ 421 18233
+ 5 18244
= 18245 8
= 18244 1
+ 17749 18229
+ 51 18248
+ 421 18232
+ 51 18250
= 18251 313
= 18250 1
spec 17986 17962 17987
subst 18253 17980 17762 17991 18254
refl 18249
law 18256
subst 18252 18248 17762 18255 18257
spec 17822 18229 17829
subst 18247 18249 17790 18258 18259
refl 18243
law 18261
subst 18246 18242 17790 18260 18262
spec 17993 18230 17994
subst 18241 18243 17791 18263 18264
subst 18241 17791 17764 17792 18265
refl 18237
law 18267
subst 18240 18236 17764 18266 18268
+ 18226 1
+ 51 17992
= 18270 18271
spec 5188 17953 5189
spec 18272 18230 18273
subst 18235 18237 17765 18269 18274
* 51 18223
* 313 18223
+ 18276 18277
* 51 18226
* 5184 18226
+ 18279 18280
= 18281 1
+ 18223 18277
+ 18226 18280
= 18284 18270
= 18280 1
+ 1 17758
+ 18223 18287
+ 5 17775
+ 18226 18289
= 18290 1
+ 17953 18287
+ 51 18292
+ 17957 18289
+ 51 18294
= 18295 313
= 18294 1
+ 17749 18287
+ 1 18298
+ 421 18289
+ 5 18300
= 18301 8
spec 17986 17758 17987
refl 18299
law 18304
subst 18302 18298 17962 18303 18305
spec 17993 18287 17994
subst 18297 18299 18229 18306 18307
refl 18293
law 18309
subst 18296 18292 18229 18308 18310
spec 18272 18287 18273
subst 18291 18293 18230 18311 18312
* 1 18223
+ 18276 18314
* 5 18226
+ 18279 18316
= 18317 1
+ 18223 18314
+ 18226 18316
= 18320 18270
= 18316 1
+ 52 18035
+ 4141 18037
= 18324 1
+ 1 18035
+ 5 18037
= 18327 8
refl 18326
law 18329
subst 18328 18035 17758 18044 18330
+ 1 18037
= 18324 18332
refl 18323
law 18334
subst 18333 52 1 4144 18335
subst 18325 18326 18287 18331 18336
spec 14569 17953 14570
subst 18322 18323 18287 18337 18338
refl 18319
law 18340
subst 18321 18314 18287 18339 18341
+ 1 18316
= 18317 18343
= 18279 1
+ 16539 18076
+ 16539 18078
= 18347 1
+ 51 18076
+ 51 18078
= 18350 313
refl 18349
law 18352
subst 18351 18076 17953 18105 18353
= 18347 18109
refl 18346
law 18356
subst 18355 16539 51 16554 18357
subst 18348 18349 18223 18354 18358
spec 16561 17953 16562
subst 18345 18346 18223 18359 18360
refl 18315
law 18362
subst 18344 18276 18223 18361 18363
subst 18318 18319 18288 18342 18364
spec 5614 18223 18132
subst 18286 18315 18288 18365 18366
subst 18286 18288 18230 18313 18367
refl 18283
law 18369
subst 18285 18277 18230 18368 18370
+ 1 18280
= 18281 18372
refl 18278
law 18374
subst 18373 18276 18223 18361 18375
subst 18282 18283 18231 18371 18376
* 18225 1
+ 55 5612
= 18378 18379
spec 5615 313 5616
spec 18380 18223 18381
subst 18228 18278 18231 18377 18382
subst 18228 18231 17765 18275 18383
* 193 1
s 18385
* 18222 18386
* 18225 17755
= 18388 18378
= 17755 1
+ 17953 51
+ 17957 51
= 18392 1
+ 51 17749
+ 1 18394
spec 15896 17749 15898
+ 17749 51
+ 1 18397
+ 421 51
+ 5 18399
= 18400 8
= 17820 18157
spec 15 17749 2368
spec 18402 51 18403
refl 18398
law 18405
subst 18401 18397 18394 18404 18406
spec 17993 51 17994
subst 18393 18398 18395 18407 18408
subst 18393 18395 18223 18396 18409
s 17953
= 1 18392
+ 17953 0
s 18413
+ 17957 0
s 18415
= 18416 193
add0 17953
law 18418
refl 18414
law 18420
subst 18417 18413 17953 18419 18421
addS 17953 0
law 18423
subst 18393 18414 18411 18422 18424
refl 18391
law 18426
subst 18412 18391 18411 18425 18427
= 17755 193
= 17754 1
* 313 1
* 5184 5
= 18432 1
+ 55 17749
+ 244 421
= 18435 18157
refl 18434
law 18437
subst 18436 55 1 7972 18438
spec 5614 1 18132
subst 18433 18434 17953 18439 18440
= 17754 64
refl 18385
law 18443
subst 18442 193 313 17021 18444
subst 18430 18431 17953 18441 18445
refl 18386
law 18447
subst 18429 18385 17953 18446 18448
subst 18390 18411 18391 18428 18449
subst 18390 18391 18223 18410 18450
refl 18387
law 18452
subst 18389 18386 18223 18451 18453
* 1 17755
= 17756 18455
s 193
= 11467 1
+ 313 51
+ 5184 51
= 18460 1
+ 51 17002
+ 51 16974
= 18463 313
refl 18462
law 18465
subst 18464 17002 313 17004 18466
spec 5187 51 16998
subst 18461 18462 18222 18467 18468
s 313
= 1 18460
+ 313 0
s 18472
+ 5184 0
s 18474
= 18475 193
add0 313
law 18477
refl 18473
law 18479
subst 18476 18472 313 18478 18480
addS 313 0
law 18482
subst 18461 18473 18470 18481 18483
refl 18459
law 18485
subst 18471 18459 18470 18484 18486
= 11467 193
refl 18457
law 18489
subst 18488 193 313 17021 18490
subst 18458 18470 18459 18487 18491
subst 18458 18459 18222 18469 18492
* 18457 18386
refl 18494
law 18495
subst 18456 18457 18222 18493 18496
subst 17757 18387 18224 18454 18497
subst 17757 18224 17765 18384 18498
subst 17757 17765 17768 18221 18499
subst 17752 193 5 17753 18500
mp 17745 17746 18501
intro 18502
mp 17742 2368 18503
intro 18504
gen 18505
mp 196 17736 18506
intro 18507
dne 18508
intro 18509
gen 18510
mp 429 17734 18511
intro 18512
spec 198 1 2368
spec 8817 1 8818
mp 326 18515 2368
subst 3588 1 0 2368 3641
mp 8815 18516 18517
intro 18518
mp 192 18514 18519
intro 18520
gen 18521
mp 420 18513 18522
intro 18523
imp 407 89
all 18525
= 13161 17
imp 18527 89
all 18528
imp 18529 89
imp 18530 89
imp 691 18531
imp 18532 89
imp 18533 89
all 18534
imp 18535 89
* 193 5
spec 397 18537 2368
spec 18536 17 18538
imp 699 89
all 18540
imp 18541 89
spec 18540 1 2368
imp 13168 699
* 459 1
+ 18545 5
= 18546 590
imp 18547 89
all 18548
imp 18549 89
imp 18550 89
imp 10958 18551
imp 18552 89
imp 18553 10967
all 18554
= 400 597
imp 18556 89
all 18557
imp 18558 89
imp 18559 89
imp 268 18560
imp 18561 89
= 597 270
imp 18563 89
all 18564
imp 18565 89
imp 18566 89
imp 268 18567
imp 18568 89
imp 18562 18569
all 18570
all 18571
spec 411 112 2368
spec 18572 17 18573
spec 18555 5 18574
spec 18544 1 18575
mp 407 18576 2368
mp 277 18543 18577
intro 18578
mp 18542 2368 18579
intro 18580
gen 18581
mp 18526 18539 18582
intro 18583
dne 18584
gen 18585
gen 18586
gen 18587
mp 418 18524 18588
intro 18589
mp 406 2368 13307
intro 18591
dne 18592
mp 268 2368 18593
mp 404 2368 2368
intro 18595
intro 18596
mp 406 2368 18597
intro 18598
dne 18599
spec 542 1 2368
= 1 13320
subst 18602 400 127 2368 13328
subst 9689 400 270 13329 18603
mp 271 18601 18604
intro 18605
mp 544 2368 18606
intro 18607
gen 18608
mp 403 18600 18609
intro 18610
dne 18611
mp 274 18594 18612
intro 18613
intro 18614
gen 18615
gen 18616
gen 18617
gen 18618
mp 412 18590 18619
intro 18620
= 386 168
imp 18622 89
all 18623
imp 18624 89
imp 18625 89
imp 384 18626
imp 18627 89
imp 18628 89
all 18629
imp 18630 89
imp 396 18631
all 18632
= 7 168
imp 18634 89
all 18635
imp 18636 89
+ 979 5
= 18638 0
imp 18639 89
all 18640
imp 18641 89
imp 18642 89
imp 18637 18643
imp 18644 89
imp 18645 89
all 18646
imp 18647 89
ind 396
+ 58 0
= 18650 0
imp 18651 89
all 18652
imp 18653 89
imp 18654 89
imp 317 18655
imp 18656 89
spec 18646 0 2368
mp 317 2368 16943
* 193 0
+ 18660 0
= 18661 0
spec 18652 0 2368
* 6 0
+ 18664 0
= 18665 1
mul0 193
law 18667
add0 18660
law 18669
subst 18666 18660 0 18668 18670
mp 18662 18663 18671
intro 18672
mp 18654 18659 18673
intro 18674
mp 18657 18658 18675
intro 18676
mp 18648 18649 18677
+ 646 5
= 18679 380
imp 18680 89
all 18681
imp 18682 89
imp 18683 89
imp 3631 18684
imp 18685 89
imp 18686 89
all 18687
imp 18688 89
mp 390 2368 2368
intro 18690
intro 18691
mp 392 2368 18692
intro 18693
dne 18694
+ 4279 5
= 18696 636
imp 18697 89
all 18698
imp 18699 89
imp 18700 89
imp 16142 18701
imp 18702 89
imp 18703 89
all 18704
imp 18705 89
= 6 380
imp 18707 89
= 11170 636
imp 18709 89
all 18710
imp 18711 89
+ 646 168
= 18713 380
imp 18714 89
all 18715
imp 18716 89
imp 18717 89
imp 18712 18718
imp 18719 89
spec 18704 6 2368
imp 16973 89
= 11175 5
imp 18723 89
all 18724
imp 18725 89
imp 18722 18726
imp 3817 18727
spec 210 6 2368
spec 18728 380 18729
mp 12494 18730 2368
mp 18708 18731 2368
mp 18712 2368 18732
+ 385 6
= 18734 168
spec 18715 1 2368
+ 643 168
= 18737 1
s 386
s 13350
= 18740 193
refl 18739
law 18742
subst 18741 386 17 2368 18743
addS 385 5
law 18745
subst 18738 18739 168 18744 18746
mp 18735 18736 18747
intro 18748
mp 18717 18733 18749
intro 18750
mp 18720 18721 18751
intro 18752
mp 18706 2368 18753
intro 18754
+ 646 0
= 18756 380
imp 18757 89
all 18758
imp 18759 89
imp 18760 89
imp 10213 18761
imp 18762 89
spec 18704 0 2368
spec 317 112 2368
mp 10213 2368 18765
* 380 193
+ 18767 0
= 18768 168
spec 18758 193 2368
+ 13761 0
= 18771 1
+ 385 380
= 13606 1
+ 64 1
+ 64 168
= 18775 18776
= 1 636
= 1 168
refl 6
law 18780
subst 18779 6 380 2368 18781
refl 380
law 18783
subst 18778 380 6 18782 18784
+ 58 6
refl 18786
law 18787
subst 18777 6 380 18785 18788
subst 18774 18734 168 18747 18789
mulS 380 1
law 18791
add0 18767
law 18793
subst 18772 18767 18773 18792 18794
subst 18772 18773 168 18790 18795
mp 18769 18770 18796
intro 18797
mp 18760 18766 18798
intro 18799
mp 18763 18764 18800
intro 18801
mp 18706 2368 18802
intro 18803
mp 18708 18755 18804
intro 18805
dne 18806
mp 18706 2368 18807
intro 18808
gen 18809
mp 389 18695 18810
intro 18811
dne 18812
intro 18813
mp 392 2368 13497
intro 18815
dne 18816
mp 384 18814 18817
mp 18689 2368 18818
intro 18819
gen 18820
mp 395 2368 18821
intro 18822
dne 18823
intro 18824
gen 18825
mp 18633 18678 18826
gen 18827
mp 398 18621 18828
intro 18829
= 8 380
imp 18831 89
all 18832
imp 18833 89
imp 18834 365
imp 326 18835
all 18836
imp 18837 369
imp 18838 89
imp 18839 89
imp 326 18840
imp 18841 89
imp 18842 89
all 18843
imp 18844 89
imp 377 18845
all 18846
imp 216 89
all 18848
imp 18849 89
imp 18850 365
imp 326 18851
all 18852
imp 18853 200
imp 18854 89
imp 18855 89
imp 326 18856
imp 18857 89
imp 18858 89
all 18859
imp 18860 89
ind 377
= 59 168
imp 18863 89
all 18864
imp 18865 89
imp 18850 18866
imp 326 18867
all 18868
imp 102 89
imp 18869 18870
imp 18871 89
imp 18872 89
imp 317 18873
imp 18874 89
spec 18859 193 2368
= 313 0
imp 18877 89
all 18878
imp 18879 89
spec 181 0 2368
imp 108 326
imp 322 18882
all 18883
spec 125 51 2368
spec 18884 1 18885
spec 18883 0 18886
mp 326 18887 2368
mp 18850 18888 2368
mp 18880 18881 18889
intro 18890
dne 18891
intro 18892
intro 18893
gen 18894
mp 18869 2368 18895
mp 102 18896 13143
intro 18897
mp 18872 18659 18898
intro 18899
mp 18875 18876 18900
intro 18901
mp 18861 18862 18902
= 8 636
imp 18904 89
all 18905
imp 18906 89
imp 18907 365
imp 326 18908
all 18909
imp 710 89
imp 18910 18911
imp 18912 89
imp 18913 89
imp 326 18914
imp 18915 89
imp 18916 89
all 18917
imp 18918 89
* 5 168
= 313 18920
imp 18921 89
all 18922
imp 18923 89
* 17 380
= 59 18925
imp 18926 89
all 18927
imp 18928 89
imp 18834 18929
imp 326 18930
all 18931
= 113 18920
imp 18933 89
all 18934
imp 18935 89
imp 18936 89
imp 18932 18937
imp 18938 89
imp 18939 89
imp 18924 18940
imp 18941 89
spec 18917 18199 2368
= 313 168
imp 18944 89
all 18945
imp 18946 89
spec 333 1 2368
spec 332 6 18948
mp 326 18949 2368
spec 317 5 2368
mp 18947 18950 18951
mp 18924 2368 18952
imp 18779 89
= 70 112
imp 18955 89
all 18956
imp 18957 89
= 70 148
imp 18959 89
all 18960
imp 18961 89
imp 18958 18962
spec 346 1 2368
spec 345 5 18964
spec 18963 168 18965
imp 445 494
imp 326 18967
spec 18968 1 2368
mp 326 18969 2368
spec 348 17 16265
spec 209 168 16263
mp 18834 18972 2368
mp 18954 18973 2368
mp 384 18971 18974
mp 361 18970 18975
mp 365 18966 18976
mp 18929 2368 18977
intro 18978
= 64 18920
spec 18927 5 2368
= 7518 18925
subst 3588 1 168 2368 3641
* 1 380
= 385 18984
spec 66 168 2368
spec 18985 5 18986
subst 18982 168 1 18983 18987
mp 18980 18981 18988
intro 18989
mp 18929 2368 18990
intro 18991
mp 18954 18979 18992
intro 18993
dne 18994
intro 18995
intro 18996
gen 18997
mp 18932 2368 18998
= 8 18920
imp 19000 89
all 19001
imp 19002 89
spec 12284 1 12285
spec 13995 18199 19004
mp 121 19005 2368
spec 356 1 2368
spec 355 6 19007
mp 18947 19008 18951
mp 19003 19006 19009
mp 18936 18999 19010
intro 19011
mp 18939 18953 19012
intro 19013
mp 18942 18943 19014
intro 19015
intro 19016
mp 121 2368 2368
intro 19018
intro 19019
mp 370 2368 19020
intro 19021
dne 19022
mp 121 19017 19023
intro 19024
mp 368 2368 2368
intro 19026
intro 19027
mp 370 2368 19028
intro 19029
dne 19030
mp 368 19025 19031
intro 19032
mp 371 2368 2368
intro 19034
intro 19035
mp 373 2368 19036
intro 19037
dne 19038
mp 371 19033 19039
intro 19040
mp 373 2368 12455
intro 19042
dne 19043
mp 326 19041 19044
intro 19045
mp 374 19046 2368
mp 18919 2368 19047
intro 19048
gen 19049
mp 376 2368 19050
intro 19051
dne 19052
intro 19053
gen 19054
mp 18847 18903 19055
gen 19056
mp 379 18830 19057
intro 19058
+ 14509 1
= 19060 69
imp 19061 89
all 19062
imp 19063 89
= 25 14509
imp 19065 89
all 19066
imp 19067 89
= 113 15280
imp 19069 89
all 19070
imp 19071 89
+ 15280 1
= 19073 5
imp 19074 89
all 19075
imp 19076 89
imp 19077 121
imp 19072 19078
spec 13996 4141 13997
spec 19079 59 19080
= 5 4141
imp 3427 121
spec 110 5 2368
spec 19083 4141 19084
= 1 14509
refl 4141
law 19087
subst 19086 4141 5 14527 19088
mp 19082 19085 19089
mp 19068 19081 19090
= 19073 148
imp 19092 89
all 19093
imp 19094 89
imp 326 19095
imp 3323 19096
= 147 15291
imp 19098 89
all 19099
imp 19100 89
imp 108 19101
imp 3379 19102
all 19103
= 2379 112
imp 19105 89
all 19106
imp 19107 89
+ 5557 1
= 19109 148
imp 19110 89
all 19111
imp 19112 89
imp 108 19113
imp 19108 19114
all 19115
all 19116
spec 157 5 2368
spec 19117 5 19118
spec 19104 51 19119
spec 19097 1 19120
mp 3848 19121 12488
mp 326 19122 2368
mp 19064 19091 19123
intro 19124
gen 19125
gen 19126
mp 357 19059 19127
intro 19128
+ 16976 1
= 19130 16974
imp 19131 89
all 19132
imp 19133 89
= 5688 18
imp 19135 89
all 19136
imp 19137 89
imp 19138 13993
all 19139
spec 166 5 2368
spec 19140 1 19141
spec 164 51 19142
= 169 16974
imp 19144 89
all 19145
imp 19146 89
= 19130 168
imp 19148 89
all 19149
imp 19150 89
+ 15424 1
= 19152 380
imp 19153 89
all 19154
imp 19155 89
= 19152 5
imp 19157 89
all 19158
imp 19159 89
imp 3817 19160
imp 19156 19161
+ 14664 1
= 19163 17
imp 19164 89
all 19165
imp 19166 89
= 19163 5
imp 19168 89
all 19169
imp 19170 89
imp 108 19171
imp 19167 19172
all 19173
spec 125 16974 2368
spec 19174 6 19175
spec 19162 17002 19176
= 16974 6
imp 16978 19160
spec 110 16974 2368
spec 19179 6 19180
subst 18779 6 5184 16991 18781
subst 16978 5184 6 19182 16975
mp 19178 19181 19183
mp 19151 19177 19184
= 7 16974
imp 19186 89
all 19187
imp 19188 89
= 740 168
imp 19190 89
all 19191
imp 19192 89
imp 186 3817
imp 19193 19194
spec 3826 193 3827
spec 19195 17002 19196
mp 173 19197 2368
= 193 17002
imp 17001 186
spec 110 193 2368
spec 19200 17002 19201
subst 17005 17002 313 17004 17019
subst 17001 313 17002 19203 17021
mp 19199 19202 19204
mp 19189 19198 19205
mp 19147 19185 19206
mp 19134 19143 19207
intro 19208
gen 19209
gen 19210
mp 350 19129 19211
intro 19212
= 7223 430
imp 19214 89
all 19215
imp 19216 89
* 112 64
= 19218 69
spec 19215 64 2368
* 127 7420
= 19221 1
* 335 5
* 15291 17
= 19224 7518
refl 19223
law 19226
subst 19225 335 17 2368 19227
= 1 19224
spec 7208 1 7209
spec 15326 5 19230
subst 19229 19223 19218 19231 19227
subst 19222 19223 69 19228 19232
mp 19219 19220 19233
intro 19234
mp 19217 2368 19235
intro 19236
gen 19237
mp 338 2368 19238
intro 19239
dne 19240
intro 19241
gen 19242
gen 19243
gen 19244
mp 347 19213 19245
intro 19246
+ 16539 1
= 19248 69
imp 19249 89
all 19250
imp 19251 89
= 313 16539
imp 19253 89
all 19254
imp 19255 89
= 19248 5
imp 19257 89
all 19258
imp 19259 89
imp 19260 326
imp 19256 19261
spec 18884 16539 18885
spec 19262 59 19263
= 51 16539
= 51 1
imp 19266 326
spec 110 51 2368
spec 19267 16539 19268
= 1 16539
refl 16539
law 19271
subst 19270 16539 51 16554 19272
mp 19265 19269 19273
mp 19256 19264 19274
= 19248 148
imp 19276 89
all 19277
imp 19278 89
imp 326 19279
imp 571 19280
= 14053 15291
imp 19282 89
all 19283
imp 19284 89
imp 108 19285
imp 441 19286
all 19287
spec 14068 5 14069
spec 19288 51 19289
spec 19281 1 19290
mp 322 19291 2368
mp 326 19292 2368
mp 19252 19275 19293
intro 19294
intro 19295
gen 19296
gen 19297
mp 334 19247 19298
intro 19299
imp 97 317
spec 175 0 2368
spec 19301 1 19302
mp 97 19303 16041
gen 19304
mp 318 19300 19305
intro 19306
= 51 251
imp 19308 89
all 19309
imp 19310 89
imp 19311 89
imp 249 19312
imp 19313 89
= 51 270
imp 19315 89
all 19316
imp 19317 89
imp 19318 89
imp 268 19319
imp 19320 89
= 51 289
imp 19322 89
all 19323
imp 19324 89
imp 19325 89
imp 287 19326
imp 19327 89
imp 19321 19328
imp 262 19329
all 19330
all 19331
imp 19314 89
imp 19332 19333
imp 19334 89
imp 19335 89
imp 19314 19336
imp 19337 89
imp 19338 89
all 19339
imp 19340 89
spec 310 51 2368
s 16539
= 243 19343
imp 19344 89
all 19345
imp 19346 89
* 1 19343
+ 19348 51
= 51 19349
imp 19350 89
all 19351
imp 19352 89
imp 19353 89
imp 19347 19354
imp 19355 89
* 168 51
s 19357
= 7 19358
imp 19359 89
all 19360
imp 19361 89
* 1 19358
+ 19363 5
= 51 19364
imp 19365 89
all 19366
imp 19367 89
imp 19368 89
imp 19362 19369
imp 19370 89
* 281 51
s 19372
= 280 19373
imp 19374 89
all 19375
imp 19376 89
* 1 19373
+ 19378 278
= 51 19379
imp 19380 89
all 19381
imp 19382 89
imp 19383 89
imp 19377 19384
imp 19385 89
imp 19371 19386
imp 262 19387
all 19388
all 19389
imp 19356 89
imp 19390 19391
imp 19392 89
imp 19393 89
imp 19356 19394
imp 19395 89
spec 19339 51 2368
+ 242 0
= 19398 19343
spec 19345 0 2368
= 19398 1
+ 51 51
= 1 19343
= 19343 1
= 1 19402
= 19402 1
+ 51 0
s 19407
= 19408 193
refl 19408
law 19410
subst 19409 19407 51 3644 19411
addS 51 0
law 19413
subst 19406 19408 242 19412 19414
refl 19402
law 19416
subst 19405 19402 242 19415 19417
= 19343 193
refl 19343
law 19420
subst 19419 16539 51 16554 19421
subst 19404 242 19402 19418 19422
subst 19403 19343 19402 19423 19421
+ 19402 0
add0 19402
law 19426
= 19398 17007
refl 19398
law 19429
subst 19428 242 19402 19418 19430
subst 19401 19425 19402 19427 19431
subst 19401 19402 19343 19424 19432
mp 19399 19400 19433
intro 19434
mp 19347 2368 19435
* 0 19343
+ 19437 51
= 51 19438
spec 19351 0 2368
= 1 19438
= 19438 1
+ 0 51
spec 3 51 2368
= 19438 17002
= 19437 1
* 0 19402
spec 49 19402 2368
= 19437 48
refl 19437
law 19450
subst 19449 19343 19402 19423 19451
subst 19446 19447 0 19448 19452
refl 19438
law 19454
subst 19445 19437 0 19453 19455
subst 19442 19443 51 19444 19456
subst 19441 19438 51 19457 19455
mp 19439 19440 19458
intro 19459
mp 19353 19436 19460
intro 19461
mp 19356 2368 19462
mp 19390 2368 12545
mp 19356 19464 19462
intro 19465
mp 19393 19463 19466
intro 19467
mp 19396 19397 19468
intro 19469
mp 19341 19342 19470
intro 19471
mp 312 19307 19472
intro 19473
mp 186 2368 13837
intro 19475
dne 19476
intro 19477
gen 19478
gen 19479
mp 241 19474 19480
intro 19481
imp 3588 89
spec 209 5 16263
imp 369 361
spec 206 5 2368
spec 19485 1 19486
mp 200 19487 2368
mp 204 19484 19488
spec 19083 1 19084
subst 3588 1 5 2368 3641
mp 104 19490 19491
mp 108 2368 19492
intro 19493
mp 19483 19489 19494
intro 19495
gen 19496
gen 19497
mp 237 19482 19498
intro 19499
imp 117 89
= 221 220
* 112 193
= 220 19503
imp 19504 2759
imp 1311 19505
= 19503 221
= 112 5
imp 19507 19508
imp 13993 19509
all 19510
spec 226 5 2368
spec 19511 17 19512
spec 19506 1 19513
imp 18911 445
spec 206 17 2368
spec 19515 5 19516
mp 19501 19517 2368
mp 457 19514 19518
* 112 6
= 1 19520
refl 220
law 19522
subst 19521 220 221 2368 19523
mp 19502 19519 19524
subst 3314 5 17 19525 3585
mp 37 2368 19526
intro 19527
= 19503 220
imp 19529 2757
imp 132 19530
* 127 193
= 19532 221
= 127 5
imp 19533 19534
imp 12281 19535
all 19536
spec 226 17 2368
spec 19537 5 19538
spec 19531 1 19539
mp 117 19540 2368
mp 222 19541 2368
mp 37 2368 19542
intro 19543
mp 19501 19528 19544
intro 19545
dne 19546
intro 19547
gen 19548
gen 19549
gen 19550
mp 230 19500 19551
intro 19552
= 18199 0
= 127 128
= 1 3967
refl 3886
law 19557
subst 19556 3886 112 15431 19558
subst 19555 0 1 18517 19559
subst 8868 113 17 2368 19560
intro 19561
= 18775 0
= 7507 0
imp 19564 191
spec 218 64 2368
spec 19565 1 19566
+ 7420 5
= 19568 1
= 1 18920
mulS 1 5
law 19571
refl 18199
law 19573
subst 19570 18199 18775 19572 19574
subst 19569 18199 0 2368 19575
mp 19563 19567 19576
mp 191 19562 19577
intro 19578
+ 19520 18199
+ 19520 0
= 19580 19581
+ 1 18920
= 19583 17007
= 18920 0
imp 19584 19585
+ 1 18925
= 19587 13
= 18925 5
imp 19588 19589
all 19590
spec 46 18199 2368
spec 19591 0 19592
spec 19586 19520 19593
* 127 168
+ 19595 18920
= 19596 1
* 113 6
* 5687 168
= 19599 1
* 17 6
* 112 168
= 19602 1
+ 19595 0
= 1 19604
add0 19520
law 19606
refl 19581
law 19608
subst 19605 19581 19520 19607 19609
= 1 19595
refl 19520
law 19612
subst 19611 19520 19601 2368 19613
subst 19603 19520 19581 19610 19614
* 1 168
= 19599 19616
refl 19598
law 19618
subst 19617 113 17 2368 19619
subst 19600 19601 19581 19615 19620
+ 6708 112
+ 64 19622
+ 1 19623
= 1 19599
* 12291 5184
+ 5 127
* 19627 16958
= 19628 1
+ 1 64
+ 19630 19622
+ 17233 1
+ 5 7507
= 19632 19633
spec 22 64 14456
spec 19634 19622 19635
* 1 5184
* 112 5184
+ 19637 19638
* 5 16958
* 127 16958
+ 19640 19641
= 19642 1
+ 19630 19638
+ 17233 19641
= 19645 19632
= 19641 1
+ 112 6708
spec 14882 6708 14883
+ 15280 148
* 127 51
+ 19651 146
= 19652 1
+ 112 148
+ 127 146
= 19655 128
refl 19654
law 19657
subst 19656 148 6708 15801 19658
= 19652 17543
spec 53 112 2368
refl 19650
law 19662
subst 19660 15280 112 19661 19663
subst 19653 19654 19648 19659 19664
* 127 313
+ 19651 7223
= 19666 19667
spec 17311 51 17312
spec 19668 5 19669
subst 19647 19650 19648 19665 19670
subst 19647 19648 19622 19649 19671
refl 19644
law 19673
subst 19646 19638 19622 19672 19674
+ 1 19641
= 19642 19676
= 19640 1
+ 52 64
+ 4141 7420
+ 1 7420
= 19680 19681
refl 19679
law 19683
subst 19682 52 1 4144 19684
spec 14569 5 14570
subst 19678 19679 19630 19685 19686
refl 19639
law 19688
subst 19677 19637 19630 19687 19689
subst 19643 19644 19631 19675 19690
* 19627 1
+ 59 7223
= 19692 19693
spec 79 112 14580
spec 19694 5184 19695
subst 19629 19639 19631 19691 19696
subst 19629 19631 19624 19636 19697
* 12291 6
* 19627 168
= 19700 19692
refl 19699
law 19702
subst 19701 6 5184 16991 19703
spec 14882 1 14883
subst 19617 113 12291 19705 19619
subst 19600 19699 19626 19704 19706
subst 19600 19626 19624 19698 19707
subst 19625 19598 19624 19708 19619
+ 19622 19630
+ 6755 127
+ 19711 17233
= 19712 1
+ 64 112
+ 1 19714
+ 6708 19715
+ 7420 127
+ 5 19717
+ 6755 19718
= 19719 1
+ 6708 19714
+ 1 19721
+ 6755 19717
+ 5 19723
= 19724 8
+ 6755 7507
+ 7420 16417
= 19726 19727
spec 17435 64 17436
spec 19728 112 19729
refl 19722
law 19731
subst 19725 19721 19623 19730 19732
spec 17435 1 17436
spec 16419 19714 19734
subst 19720 19722 19624 19733 19735
+ 112 19630
+ 6708 19737
+ 127 17233
+ 6755 19739
= 19740 16417
= 19739 1
+ 112 64
+ 1 19743
+ 127 7420
+ 5 19745
= 19746 8
spec 14882 64 14883
refl 19744
law 19749
subst 19747 19743 19714 19748 19750
spec 14903 64 14904
subst 19742 19744 19715 19751 19752
refl 19738
law 19754
subst 19741 19737 19715 19753 19755
+ 19711 1
+ 6755 128
= 19757 19758
+ 6710 5
+ 19760 1
= 19761 17431
all 19762
spec 23 6708 2368
spec 19763 112 19764
spec 19759 19630 19765
subst 19713 19738 19716 19756 19766
subst 19713 19716 19624 19736 19767
+ 19622 18199
+ 19711 18920
= 19770 19757
= 18920 1
= 18920 59
subst 19773 6 5184 16991 19574
subst 19772 19637 19630 19687 19774
refl 19769
law 19776
subst 19771 18199 19630 19775 19777
= 19596 19583
= 19595 1
= 19595 7223
subst 19781 6 5184 16991 19613
subst 19780 19638 19622 19672 19782
refl 19580
law 19784
subst 19779 19520 19622 19783 19785
subst 19597 19769 19710 19778 19786
subst 19597 19710 19624 19768 19787
subst 19597 19624 19598 19709 19788
subst 19597 19598 19581 19621 19789
mp 19582 19594 19790
mp 19554 19579 19791
mp 2757 2368 19792
intro 19793
gen 19794
mp 116 2368 19795
intro 19796
dne 19797
intro 19798
intro 19799
gen 19800
gen 19801
gen 19802
mp 227 19553 19803
intro 19804
+ 5 193
= 19806 0
= 193 0
imp 19807 19808
imp 217 19809
all 19810
= 17007 0
imp 19812 1787
ind 217
mp 19813 19814 3807
= 9 0
nz 8
law 19817
s 18
= 19819 1
+ 17 6
= 1 19821
addS 5 1
law 19823
refl 19806
law 19825
subst 19822 19806 9 19824 19826
subst 19820 19806 0 2368 19827
mp 19816 19818 19828
intro 19829
dne 19830
intro 19831
intro 19832
gen 19833
mp 19811 19815 19834
gen 19835
mp 219 19805 19836
intro 19837
spec 11448 1 11449
mp 108 19839 2368
mp 187 19840 2368
mp 186 3829 19841
mp 204 19842 2368
mp 3812 3813 19843
intro 19844
dne 19845
intro 19846
intro 19847
gen 19848
gen 19849
mp 215 19838 19850
intro 19851
mp 192 18514 2368
spec 1303 1 2368
= 2874 1
= 1 133
refl 135
law 19857
subst 19856 135 17 2368 19858
subst 2784 17 135 19859 2786
= 2874 128
+ 51 12291
+ 112 193
+ 127 6
= 1 19864
= 19864 1
+ 112 313
+ 127 5184
= 19868 1
+ 51 113
+ 51 5687
= 19871 313
refl 19870
law 19873
subst 19872 113 12291 19705 19874
+ 127 313
+ 51 128
= 19876 19877
spec 14894 51 14895
spec 19878 1 19879
subst 19869 19870 19862 19875 19880
= 19864 128
refl 19863
law 19883
subst 19882 193 313 17021 19884
subst 19866 19867 19862 19881 19885
subst 19865 19863 19862 19886 19884
+ 15235 1
+ 14642 5
= 19889 1
+ 14642 1
= 19891 19877
spec 5188 112 5189
spec 19892 1 19893
subst 19890 19870 19862 19875 19894
= 2874 13
refl 740
law 19897
subst 19896 380 15235 15441 19898
subst 19855 19888 19862 19895 19899
subst 19855 19862 19863 19887 19900
subst 19861 193 5 17753 19901
subst 19855 135 17 19860 19902
mp 1264 19854 19903
intro 19904
mp 1305 2368 19905
intro 19906
gen 19907
mp 196 19853 19908
intro 19909
dne 19910
mp 1267 2368 19911
intro 19912
= 112 113
= 1 3886
refl 3878
law 19916
subst 19915 3878 17 17381 19917
subst 19914 0 1 18517 19918
subst 2143 25 5 2368 19919
mp 37 2368 19920
intro 19921
dne 19922
mp 1267 2368 19923
intro 19924
mp 192 19913 19925
intro 19926
dne 19927
mp 1267 2368 19928
intro 19929
gen 19930
mp 107 2368 19931
intro 19932
dne 19933
intro 19934
intro 19935
gen 19936
gen 19937
mp 211 19852 19938
intro 19939
= 8 168
imp 19941 89
all 19942
imp 19943 89
imp 238 19944
all 19945
imp 206 19946
all 19947
imp 97 89
imp 19949 18850
all 19950
ind 206
mp 97 2368 16041
intro 19953
dne 19954
intro 19955
gen 19956
mp 19951 19952 19957
= 25 380
imp 19959 89
all 19960
imp 19961 89
spec 175 1 2368
spec 174 17 19963
spec 19515 1 2368
= 637 6
imp 19966 89
all 19967
imp 19968 89
imp 710 19969
spec 175 17 2368
spec 19970 1 19971
mp 121 19972 2368
subst 2765 193 5 17753 19973
mp 1267 2368 19974
intro 19975
mp 369 19965 19976
mp 361 19964 19977
subst 18907 193 5 17753 19978
mp 19962 2368 19979
intro 19980
gen 19981
mp 196 19853 19982
intro 19983
dne 19984
mp 19944 2368 19985
intro 19986
spec 97 6 2368
subst 18834 0 1 18517 19988
mp 19944 2368 19989
intro 19990
mp 192 19987 19991
intro 19992
dne 19993
intro 19994
gen 19995
intro 19996
gen 19997
mp 19948 19958 19998
mp 207 19940 19999
intro 20000
imp 19808 89
= 6 193
imp 20003 89
all 20004
imp 20005 89
imp 20002 20006
imp 198 20007
all 20008
imp 1787 89
= 0 193
imp 20011 89
all 20012
imp 20013 89
imp 20010 20014
ind 198
mp 1787 2368 3806
intro 20017
dne 20018
intro 20019
mp 20015 20016 20020
= 193 193
spec 20004 1 2368
refl 193
law 20024
mp 20022 20023 20025
intro 20026
intro 20027
intro 20028
gen 20029
mp 20009 20021 20030
mp 199 20001 20031
intro 20032
spec 110 1 2368
spec 109 5 20034
subst 3314 5 1 2368 3585
mp 3588 20035 20036
mp 204 3830 20037
mp 3812 3813 20038
intro 20039
intro 20040
gen 20041
gen 20042
mp 190 20033 20043
intro 20044
nz 1
law 20046
= 19806 3876
+ 1 6
= 20049 17007
= 6 0
imp 20050 20051
+ 1 168
= 20053 13
= 168 5
imp 20054 20055
all 20056
spec 46 193 2368
spec 20057 0 20058
spec 20052 5 20059
= 19821 1
= 1 3878
refl 3876
law 20063
subst 20062 3876 5 4136 20064
subst 16957 5 3876 20065 2368
+ 17 5184
= 20067 1
+ 17 313
= 20069 16967
spec 14737 51 14738
spec 20070 1 20071
subst 20068 5186 16954 16965 20072
= 19821 25
subst 20074 193 313 17021 19826
subst 20061 15895 16954 20073 20075
subst 20061 16954 7 16996 20076
subst 20061 7 3876 20066 20077
mp 20048 20060 20078
mp 19808 20047 20079
mp 89 2368 20080
intro 20081
gen 20082
mp 179 2368 20083
intro 20084
dne 20085
intro 20086
gen 20087
mp 182 20045 20088
intro 20089
spec 19191 1 2368
+ 380 5
= 20092 193
= 1 135
refl 25
law 20095
subst 20094 25 5 2368 20096
subst 3314 5 25 20097 3585
= 20092 1
+ 51 42
s 25
s 135
= 1 20102
= 20102 1
+ 42 51
+ 5 112
+ 20106 51
= 20107 1
+ 1 16958
spec 15896 17 15898
+ 1 16976
+ 5 15424
= 20112 8
refl 20111
law 20114
subst 20113 16976 16958 17376 20115
+ 20106 1
= 20117 14735
spec 22 17 14456
spec 20118 51 20119
subst 20108 20111 20109 20116 20120
subst 20108 20109 20100 20110 20121
s 42
= 1 20107
+ 42 0
s 20125
+ 20106 0
s 20127
= 20128 193
add0 42
law 20130
refl 20126
law 20132
subst 20129 20125 42 20131 20133
addS 42 0
law 20135
subst 20108 20126 20123 20134 20136
refl 20105
law 20138
subst 20124 20105 20123 20137 20139
= 20102 193
spec 12292 1 12293
refl 20101
law 20143
subst 20141 25 42 20142 20144
subst 20104 20123 20105 20140 20145
subst 20104 20105 20100 20122 20146
subst 20103 20101 20100 20147 20144
+ 15235 5
= 20149 1
+ 51 135
= 20151 313
refl 16967
law 20153
subst 20152 25 42 20142 20154
= 19888 19870
spec 5188 17 5189
spec 20156 1 20157
subst 20150 16967 20100 20155 20158
= 20092 13
refl 169
law 20161
subst 20160 168 16958 17391 20162
subst 20099 16966 20100 20159 20163
subst 20099 20100 20101 20148 20164
subst 20093 25 5 20098 20165
mp 170 20091 20166
intro 20167
mp 19193 2368 20168
intro 20169
gen 20170
mp 107 2368 20171
intro 20172
dne 20173
intro 20174
gen 20175
gen 20176
mp 176 20090 20177
intro 20178
spec 130 1 2368
+ 113 5
= 20181 18
= 5688 113
= 5687 112
imp 20183 20184
= 11987 8
= 11986 5
imp 20186 20187
all 20188
spec 40 113 2368
spec 20189 17 20190
spec 20185 5 20191
+ 5687 17
= 20193 1
+ 1 20106
+ 133 5
= 1 20196
= 20196 1
+ 17 127
+ 20199 5
= 20200 1
+ 5 12291
spec 32 112 14753
+ 17 5687
= 20204 25
refl 14735
law 20206
subst 20205 113 12291 19705 20207
+ 20199 1
+ 17 128
= 20209 20210
spec 14415 112 14416
spec 20211 1 20212
subst 20201 14735 20202 20208 20213
subst 20201 20202 20195 20203 20214
= 20196 13
spec 14882 5 14883
refl 159
law 20218
subst 20216 135 20106 20217 20219
subst 20198 20117 20195 20215 20220
subst 20197 159 20195 20221 20219
+ 12291 5
+ 19627 17
= 20224 1
+ 1 135
+ 5 133
= 20227 8
refl 20226
law 20229
subst 20228 135 20106 20217 20230
+ 19627 1
= 20232 14902
spec 22 112 14456
spec 20233 5 20234
subst 20225 20226 20195 20231 20235
= 20193 42
refl 20181
law 20238
subst 20237 113 12291 19705 20239
subst 20194 20223 20195 20236 20240
subst 20194 20195 159 20222 20241
subst 20194 159 18 2368 20242
mp 20182 20192 20243
mp 114 20180 20244
intro 20245
mp 132 2368 20246
intro 20247
gen 20248
mp 162 2368 20249
intro 20250
dne 20251
intro 20252
gen 20253
gen 20254
gen 20255
mp 167 20179 20256
intro 20257
+ 7212 1
= 20259 146
imp 20260 89
all 20261
imp 20262 89
+ 7214 1
= 20264 7212
imp 20265 89
all 20266
imp 20267 89
+ 6708 7223
+ 7212 20269
= 20270 146
spec 20266 20269 2368
+ 6755 64
+ 7214 20273
= 20274 5635
= 1 14313
refl 553
law 20277
subst 20276 553 127 2368 20278
subst 9640 127 553 20279 9779
* 14313 5
+ 6755 20281
+ 7214 20282
* 14313 1
= 20283 20284
= 1 5687
refl 113
law 20287
subst 20286 113 17 2368 20288
subst 2784 17 113 20289 2786
= 20283 1
+ 6708 6710
+ 7273 20292
+ 64 20293
* 553 113
* 14313 5687
= 1 20296
= 20296 1
+ 5 446
* 20299 12291
+ 17 590
* 20301 19627
= 20302 1
+ 64 6708
+ 7273 6710
+ 20304 20305
+ 7420 6755
+ 7275 6727
+ 20307 20308
= 20309 1
+ 6708 20305
+ 64 20311
+ 6755 20308
+ 7420 20313
= 20314 7507
+ 6755 14387
+ 7275 16417
= 20316 20317
spec 17435 7273 17436
spec 20318 6710 20319
refl 20312
law 20321
subst 20315 20311 20293 20320 20322
+ 20307 1
= 20324 19727
spec 8435 6708 8436
spec 20325 20305 20326
subst 20310 20312 20294 20323 20327
* 5 12291
* 446 12291
+ 20329 20330
* 17 19627
* 590 19627
+ 20332 20333
= 20334 1
+ 20304 20330
+ 20307 20333
= 20337 20324
= 20333 1
+ 7282 7212
+ 7284 7214
= 20341 1
+ 7273 7212
+ 7275 7214
= 20344 14387
refl 20343
law 20346
subst 20345 7212 6710 7217 20347
+ 1 7214
= 20341 20349
refl 20340
law 20351
subst 20350 7282 7273 7288 20352
subst 20342 20343 20305 20348 20353
* 590 8
+ 7284 5579
= 20355 20356
spec 7363 1 7364
spec 20357 112 20358
subst 20339 20340 20305 20354 20359
refl 20336
law 20361
subst 20338 20330 20305 20360 20362
+ 1 20333
= 20334 20364
= 20332 1
+ 59 6708
+ 69 6755
= 20368 17255
refl 20367
law 20370
subst 20369 59 64 7521 20371
spec 72 112 7956
subst 20366 20367 20304 20372 20373
refl 20331
law 20375
subst 20365 20329 20304 20374 20376
subst 20335 20336 20306 20363 20377
* 20301 1
+ 70 5579
= 20379 20380
spec 7555 446 7556
spec 20381 12291 20382
subst 20303 20331 20306 20378 20383
subst 20303 20306 20294 20328 20384
* 20299 113
* 20301 5687
= 20387 20379
refl 20386
law 20389
subst 20388 113 12291 19705 20390
* 1 5687
= 20296 20392
spec 5290 5 5291
refl 20295
law 20395
subst 20393 553 20299 20394 20396
subst 20298 20386 20300 20391 20397
subst 20298 20300 20294 20385 20398
subst 20297 20295 20294 20399 20396
+ 7273 6708
+ 64 20401
+ 6710 20402
+ 7275 6755
+ 7420 20404
+ 6727 20405
= 20406 1
+ 6710 20401
+ 64 20408
+ 6727 20404
+ 7420 20410
= 20411 7507
= 20410 1
+ 6710 6708
+ 7273 20414
+ 6727 6755
+ 7275 20416
= 20417 14387
+ 6727 1
+ 1 6727
= 20419 20420
spec 15 6710 2368
spec 20421 6708 20422
refl 20415
law 20424
subst 20418 20414 20292 20423 20425
+ 6727 14387
+ 7275 20419
= 20427 20428
+ 6749 8
+ 6749 1
+ 5 20431
= 20430 20432
all 20433
spec 34 6710 2368
spec 20434 7273 20435
spec 20429 6708 20436
subst 20413 20415 20293 20426 20437
refl 20409
law 20439
subst 20412 20408 20293 20438 20440
+ 6727 7507
+ 7420 20419
= 20442 20443
spec 20434 64 20435
spec 20444 20401 20445
subst 20407 20409 20294 20441 20446
* 553 1
+ 6708 20448
+ 6710 20449
+ 6727 20282
= 20451 20419
= 20282 1
+ 64 7273
+ 6708 20454
+ 7420 7275
+ 6755 20456
= 20457 1
+ 6708 7273
+ 64 20459
+ 6755 7275
+ 7420 20461
= 20462 7507
spec 17256 7273 17257
refl 20460
law 20465
subst 20463 20459 20401 20464 20466
spec 19728 7273 19729
subst 20458 20460 20402 20467 20468
= 20282 16417
= 20281 1
* 20299 1
* 20301 5
= 20473 1
+ 59 7282
+ 69 7284
= 20476 1
+ 64 7282
+ 7420 7284
= 20479 7507
refl 20478
law 20481
subst 20480 7282 7273 7288 20482
= 20476 7970
refl 20475
law 20485
subst 20484 59 64 7521 20486
subst 20477 20478 20454 20483 20487
spec 20381 1 20382
subst 20474 20475 20454 20488 20489
= 20281 64
refl 20448
law 20492
subst 20491 553 20299 20394 20493
subst 20471 20472 20454 20490 20494
refl 20449
law 20496
subst 20470 20448 20454 20495 20497
subst 20453 20455 20402 20469 20498
refl 20450
law 20500
subst 20452 20449 20402 20499 20501
+ 1 20282
= 20283 20503
+ 7212 20449
refl 20505
law 20506
subst 20504 7212 6710 7217 20507
subst 20291 20450 20403 20502 20508
subst 20291 20403 20294 20447 20509
subst 20291 20294 20295 20400 20510
subst 20285 113 17 20290 20511
subst 20275 553 127 20280 20512
mp 20271 20272 20513
intro 20514
mp 20268 2368 20515
intro 20516
gen 20517
mp 116 2368 20518
intro 20519
dne 20520
mp 20263 2368 20521
intro 20522
gen 20523
mp 131 2368 20524
intro 20525
dne 20526
intro 20527
intro 20528
gen 20529
gen 20530
gen 20531
gen 20532
mp 158 20258 20533
intro 20534
+ 1177 1
= 20536 133
imp 20537 89
all 20538
imp 20539 89
+ 2491 1
= 20541 1177
imp 20542 89
all 20543
imp 20544 89
+ 1177 8
= 20546 133
spec 20543 8 2368
+ 2491 18
= 20549 12291
+ 14313 1
= 20549 20551
= 20549 1
+ 112 446
+ 5 20554
+ 1 20555
+ 553 113
+ 14313 5687
= 1 20558
= 20558 1
+ 20299 12291
+ 20301 19627
= 20562 1
+ 1 20554
+ 5 20564
spec 32 20554 14753
+ 446 12291
+ 5 20567
+ 590 19627
+ 17 20569
= 20570 25
= 20569 1
+ 1 1177
+ 5 2491
= 20574 8
spec 5290 112 5291
refl 20573
law 20577
subst 20575 1177 20554 20576 20578
+ 590 8
+ 5 1030
= 20580 20581
spec 5150 1 5151
spec 20582 112 20583
subst 20572 20573 20564 20579 20584
refl 20568
law 20586
subst 20571 20567 20564 20585 20587
+ 20301 1
+ 17 1030
= 20589 20590
spec 14415 446 14416
spec 20591 12291 20592
subst 20563 20568 20565 20588 20593
subst 20563 20565 20556 20566 20594
+ 20299 113
+ 20301 5687
= 20597 20589
refl 20596
law 20599
subst 20598 113 12291 19705 20600
+ 1 5687
= 20558 20602
refl 20557
law 20604
subst 20603 553 20299 20394 20605
subst 20560 20596 20561 20601 20606
subst 20560 20561 20556 20595 20607
subst 20559 20557 20556 20608 20605
+ 20554 13
+ 127 590
+ 20611 14465
= 20612 1
+ 1 20299
+ 112 20614
+ 5 20301
+ 127 20616
= 20617 1
+ 112 20299
+ 1 20619
+ 127 20301
+ 5 20621
= 20622 8
+ 127 25
= 20624 20210
spec 14894 5 14895
spec 20625 446 20626
refl 20620
law 20628
subst 20623 20619 20555 20627 20629
spec 14903 20299 14904
subst 20618 20620 20556 20630 20631
+ 446 13
+ 112 20633
+ 590 14465
+ 127 20635
= 20636 128
= 20635 1
+ 1 553
+ 5 14313
= 20640 8
refl 20639
law 20642
subst 20641 553 20299 20394 20643
spec 20582 5 20583
subst 20638 20639 20614 20644 20645
refl 20634
law 20647
subst 20637 20633 20614 20646 20648
+ 20611 1
+ 127 1030
= 20650 20651
+ 553 1
= 20653 14891
all 20654
spec 23 112 2368
spec 20655 446 20656
spec 20652 13 20657
subst 20613 20634 20615 20649 20658
subst 20613 20615 20556 20632 20659
+ 20554 8
+ 20611 18
= 20662 20650
refl 20661
law 20664
subst 20663 8 13 14695 20665
+ 1 18
= 20549 20667
refl 20546
law 20669
subst 20668 1177 20554 20576 20670
subst 20553 20661 20610 20666 20671
subst 20553 20610 20556 20660 20672
subst 20553 20556 20557 20609 20673
subst 20552 113 17 20290 20674
subst 20550 553 127 20280 20675
mp 20547 20548 20676
intro 20677
mp 20545 2368 20678
intro 20679
gen 20680
mp 116 2368 20681
intro 20682
dne 20683
mp 20540 2368 20684
intro 20685
gen 20686
mp 131 2368 20687
intro 20688
dne 20689
intro 20690
intro 20691
gen 20692
gen 20693
gen 20694
gen 20695
mp 145 20535 20696
intro 20697
= 5689 17
spec 19106 8 2368
+ 446 18
= 20701 1
= 20701 13
= 1 11986
subst 20704 5687 112 2368 12115
subst 3632 112 5687 20705 3634
+ 1 19627
+ 11986 5
= 1 20708
= 20708 1
+ 12288 5
= 20711 1
+ 5 9755
spec 32 127 14753
+ 17 553
= 20715 25
spec 8415 1 8416
refl 14902
law 20718
subst 20716 128 9755 20717 20719
+ 12288 1
+ 17 2379
= 20721 20722
spec 14415 127 14416
spec 20723 1 20724
subst 20712 14902 20713 20720 20725
subst 20712 20713 20707 20714 20726
= 20708 13
spec 8415 5 8416
refl 5688
law 20730
subst 20728 5687 19627 20729 20731
subst 20710 20232 20707 20727 20732
subst 20709 5688 20707 20733 20731
+ 127 13
+ 446 14465
= 20736 1
+ 5 11986
= 20738 8
refl 20602
law 20740
subst 20739 5687 19627 20729 20741
all 20582
spec 34 127 2368
spec 20743 1 20744
spec 14893 5 20745
subst 20737 20602 20707 20742 20746
= 20701 2379
refl 5689
law 20749
subst 20748 8 13 14695 20750
subst 20702 20735 20707 20747 20751
subst 20702 20707 5688 20734 20752
subst 20703 5687 112 20706 20753
subst 20702 113 17 20290 20754
mp 20699 20700 20755
intro 20756
mp 19108 2368 20757
intro 20758
gen 20759
mp 116 2368 20760
intro 20761
dne 20762
mp 13993 2368 20763
intro 20764
gen 20765
mp 116 2368 20766
intro 20767
dne 20768
intro 20769
intro 20770
gen 20771
gen 20772
gen 20773
mp 126 20698 20774
intro 20775
= 3876 1
spec 106 0 2368
= 3878 1
subst 20779 5 1 2368 4136
mp 20777 20778 20780
intro 20781
intro 20782
gen 20783
gen 20784
mp 111 20776 20785
intro 20786
= 17002 193
spec 100 51 2368
= 1 6
subst 20790 193 313 17021 20025
subst 17006 313 193 20791 17004
mp 20788 20789 20792
intro 20793
gen 20794
mp 103 20787 20795
intro 20796
spec 95 1 2368
spec 3 1 2368
mp 3 20798 20799
intro 20800
gen 20801
mp 98 20797 20802
intro 20803
= 17007 1
spec 90 0 2368
mp 20805 20806 17011
intro 20807
gen 20808
mp 93 20804 20809
intro 20810
* 69 193
* 17 221
= 20812 20813
imp 84 20814
all 20815
* 1 0
* 5 20817
= 1814 20818
ind 84
* 69 0
= 20821 1
* 5 0
* 17 0
= 20824 70
= 1 20823
mul0 1
law 20827
refl 20817
law 20829
subst 20826 20817 0 20828 20830
refl 20823
law 20832
subst 20825 0 20817 20831 20833
= 1 20824
mul0 5
law 20836
subst 20835 20823 0 20837 20833
subst 8815 20823 20818 20834 20838
mul0 59
law 20840
subst 20822 0 20818 20839 20841
mp 20819 20820 20842
* 430 6
= 20844 1
+ 82 69
* 430 5
+ 20847 430
= 20848 1
+ 83 69
+ 17676 430
= 20851 1
+ 59 5
* 17 20853
+ 69 17
* 112 20855
= 20856 335
= 1 19601
mulS 5 1
law 20859
refl 221
law 20861
subst 20858 221 20853 20860 20862
refl 20854
law 20864
subst 20857 20853 221 20863 20865
= 1 20856
+ 69 1
* 112 20868
+ 17676 335
= 20869 20870
spec 15294 59 15295
spec 20871 5 20872
subst 20867 20854 20850 20873 20865
subst 20852 20854 20813 20866 20874
= 20848 16763
refl 20846
law 20877
subst 20876 82 83 2368 20878
subst 20849 20850 20813 20875 20879
mulS 69 1
law 20881
subst 20845 20846 20813 20880 20882
intro 20883
gen 20884
mp 20816 20843 20885
gen 20886
gen 20887
mp 87 20811 20888
intro 20889
* 4212 5
= 20891 1
* 1 18
* 5 4212
= 20894 1
+ 7518 64
+ 6708 7420
= 20897 1
+ 70 64
+ 148 7420
+ 148 1
= 20900 20901
spec 66 1 2368
spec 65 5 20903
refl 20899
law 20905
subst 20902 64 59 20904 20906
= 20897 19681
spec 65 17 20903
refl 20896
law 20910
subst 20908 7518 70 20909 20911
subst 20898 20899 77 20907 20912
* 5 113
+ 6708 59
= 20914 20915
spec 73 17 14555
spec 20916 5 20917
subst 20895 20896 77 20913 20918
* 4212 1
* 1 4212
= 20920 20921
spec 66 18 2368
spec 20922 1 20923
subst 20892 20893 77 20919 20924
gen 20925
gen 20926
gen 20927
mp 81 20890 20928
intro 20929
* 17 19806
+ 69 220
= 20931 20932
imp 72 20933
all 20934
* 5 17007
+ 59 20823
= 20936 20937
ind 72
* 17 3876
= 20940 1
= 69 1
+ 59 0
+ 69 0
= 20944 20868
refl 20943
law 20946
subst 20945 0 20823 20838 20947
= 1 20944
add0 59
law 20950
subst 20949 20943 59 20951 20947
subst 20942 20943 20937 20948 20952
= 20940 70
refl 20936
law 20955
subst 20954 17007 1 17011 20956
subst 20941 59 20937 20953 20957
mp 20938 20939 20958
* 112 19821
= 20960 1
* 17 9
* 112 19819
= 20963 1
+ 68 17
* 112 18
+ 20966 112
= 20967 1
+ 71 17
+ 430 148
+ 20970 112
= 20971 1
+ 70 17
+ 69 20973
+ 148 112
+ 430 20975
+ 430 1
= 20976 20977
mulS 17 1
law 20979
subst 19521 220 20973 20980 19523
refl 20974
law 20982
subst 20978 20973 220 20981 20983
+ 20970 1
+ 430 20901
= 20985 20986
+ 9455 5
+ 20988 1
+ 9455 8
= 20989 20990
all 20991
spec 23 69 2368
spec 20992 70 20993
spec 20987 17 20994
subst 20972 20974 20932 20984 20995
= 20967 12291
refl 20965
law 20998
subst 20997 68 71 2368 20999
subst 20968 20969 20932 20996 21000
mulS 17 8
law 21002
subst 20964 20965 20932 21001 21003
= 20960 335
refl 20931
law 21006
subst 21005 19806 9 19824 21007
subst 20961 20962 20932 21004 21008
intro 21009
gen 21010
mp 20935 20959 21011
gen 21012
gen 21013
mp 75 20930 21014
intro 21015
= 221 18537
imp 65 21017
all 21018
= 20817 48
ind 65
= 20823 1
* 0 5
= 1 21023
spec 49 1 2368
refl 48
law 21026
subst 21024 48 0 21025 21027
subst 21022 0 48 21028 20828
mp 21020 21021 21029
= 19601 1
= 20855 1
+ 64 5
= 1 11464
spec 62 1 2368
spec 61 5 21035
refl 18537
law 21037
subst 21034 18537 21033 21036 21038
= 20855 42
refl 20853
law 21041
subst 21040 59 64 2368 21042
subst 21032 21033 18537 21039 21043
subst 21031 20853 18537 21044 20860
intro 21045
gen 21046
mp 21019 21030 21047
gen 21048
mp 67 21016 21049
intro 21050
* 6 193
+ 221 193
= 21052 21053
imp 61 21054
all 21055
+ 20817 0
= 18660 21057
ind 61
= 18664 1
+ 20823 0
= 1 21061
add0 20817
law 21063
refl 21057
law 21065
subst 21062 21057 20817 21064 21066
subst 8815 20817 21057 21067 20831
subst 21060 0 21057 21068 18668
mp 21058 21059 21069
* 168 6
= 21071 1
+ 278 168
= 21073 1
+ 60 6
+ 69 5
+ 21076 168
= 21077 1
+ 60 5
s 21079
+ 21076 17
s 21081
= 21082 1
+ 20853 1
s 21084
+ 20855 5
s 21086
= 21087 1
+ 20853 193
+ 20855 6
= 21090 20049
refl 21089
law 21092
subst 21091 20853 221 20863 21093
= 1 21090
addS 20853 1
law 21096
subst 21095 21089 21085 21097 21093
subst 21088 21089 21053 21094 21098
= 21082 193
+ 21076 1
+ 20868 5
= 21101 21102
+ 523 1
+ 20977 5
= 21104 21105
all 21106
spec 29 59 2368
spec 21107 1 21108
spec 21103 5 21109
refl 21080
law 21111
subst 21100 21079 21084 21110 21112
subst 21083 21085 21053 21099 21113
addS 60 5
law 21115
subst 21078 21080 21053 21114 21116
= 21073 20053
subst 21118 58 60 2368 18788
subst 21074 21075 21053 21117 21119
mulS 6 1
law 21121
subst 21072 18786 21053 21120 21122
intro 21123
gen 21124
mp 21056 21070 21125
gen 21126
mp 63 21051 21127
intro 21128
* 51 193
= 21130 193
imp 56 21131
all 21132
* 51 0
= 21134 0
ind 56
mul0 51
law 21137
mp 21135 21136 21138
* 51 6
= 21140 1
+ 55 51
+ 244 51
= 21143 1
+ 55 0
s 21145
+ 244 0
s 21147
= 21148 1
s 55
= 245 193
refl 21150
law 21152
subst 21151 55 1 2368 21153
= 21148 193
add0 55
law 21156
refl 21146
law 21158
subst 21155 21145 55 21157 21159
subst 21149 21150 193 21154 21160
addS 55 0
law 21162
subst 21144 21146 193 21161 21163
mulS 51 1
law 21165
subst 21141 21142 193 21164 21166
intro 21167
gen 21168
mp 21133 21139 21169
mp 57 21129 21170
intro 21171
= 4141 1
+ 20817 1
+ 20823 5
= 21175 1
= 21175 13
refl 21174
law 21178
subst 21177 20817 0 20828 21179
subst 21176 2 1 20799 21180
mulS 1 0
law 21182
subst 21173 21174 1 21181 21183
gen 21184
mp 54 21172 21185
intro 21186
* 0 193
= 21188 0
imp 49 21189
all 21190
* 0 0
= 21192 0
ind 49
mul0 0
law 21195
mp 21193 21194 21196
* 0 6
= 21198 1
+ 48 0
+ 21023 0
= 21201 1
add0 48
law 21203
subst 21202 48 0 2368 21204
mulS 0 1
law 21206
subst 21199 21200 0 21205 21207
intro 21208
gen 21209
mp 21191 21197 21210
mp 50 21187 21211
intro 21212
= 113 25
imp 21214 2757
= 128 8
imp 21216 19534
all 21217
spec 40 17 2368
spec 21218 5 21219
spec 21215 1 21220
= 135 1
= 20106 1
spec 14 5 17003
subst 21223 13 8 21224 2368
subst 21222 42 8 21225 20142
mp 36 21221 21226
intro 21227
gen 21228
gen 21229
gen 21230
mp 47 21213 21231
intro 21232
+ 17 193
= 21234 19806
imp 21235 37
imp 38 21236
all 21237
= 3876 17007
imp 21239 104
ind 38
subst 20779 17007 1 17011 2368
subst 3427 3876 1 21242 20065
intro 21243
mp 21240 21241 21244
= 20101 9
inj 25 8
law 21247
+ 112 6
= 21249 1
subst 21250 19806 9 19824 2368
= 1 21249
addS 17 1
law 21253
refl 21234
law 21255
subst 21252 21234 20101 21254 21256
subst 20104 21234 9 21251 21257
mp 21246 21248 21258
mp 36 2368 21259
intro 21260
intro 21261
gen 21262
mp 21238 21245 21263
gen 21264
gen 21265
mp 41 21233 21266
intro 21267
+ 112 18
= 21269 1
+ 4212 5
= 21271 1
+ 14465 1
+ 17 112
+ 21274 1
= 21275 15154
spec 14415 17 14416
spec 21276 1 21277
= 21271 13
spec 12292 5 12293
refl 19
law 21281
subst 21279 18 14465 21280 21282
subst 21272 21273 31 21278 21283
= 1 21271
+ 4212 1
= 21286 15153
spec 5691 5 5692
spec 21287 1 21288
subst 21285 19 20 21289 21282
subst 21270 19 31 21284 21290
gen 21291
gen 21292
gen 21293
mp 35 21268 21294
intro 21295
+ 17 13
+ 135 17
= 1 21298
spec 5691 1 5692
spec 14414 5 21300
refl 26
law 21302
subst 21299 26 21297 21301 21303
= 21269 113
refl 20
law 21306
subst 21305 8 13 14695 21307
subst 21270 21297 26 21304 21308
subst 21272 20 26 21309 21289
gen 21310
gen 21311
gen 21312
mp 30 21296 21313
intro 21314
+ 18 193
+ 17 19806
= 21316 21317
imp 21 21318
all 21319
+ 8 0
+ 5 17007
= 21321 21322
ind 21
+ 18 0
= 21325 1
= 18 25
= 1 3876
refl 17007
law 21329
subst 21328 17007 1 17011 21330
subst 21327 1 17007 21331 3648
add0 8
law 21333
subst 21326 8 21322 21332 21334
mp 21323 21324 21335
+ 4212 6
= 21337 1
s 19
s 21271
= 21340 1
s 20
s 21269
= 21343 1
+ 17 9
+ 112 19819
= 21346 113
refl 21345
law 21348
subst 21347 9 19806 19827 21349
= 1 21346
addS 17 8
law 21352
subst 21351 21345 21342 21353 21349
subst 21344 21345 21317 21350 21354
= 21340 193
refl 21339
law 21357
subst 21356 19 20 2368 21358
subst 21341 21342 21317 21355 21359
addS 18 1
law 21361
subst 21338 21339 21317 21360 21362
intro 21363
gen 21364
mp 21320 21336 21365
gen 21366
gen 21367
mp 24 21315 21368
intro 21369
= 19806 16949
imp 14 21371
all 21372
= 17007 2
ind 14
+ 0 5
= 1 21376
refl 2
law 21378
subst 21377 2 1 20799 21379
subst 20777 1 2 21380 17011
mp 21374 21375 21381
s 13
= 1 16952
spec 11 1 2368
spec 10 5 21385
subst 21384 16949 21383 21386 17023
= 19819 193
refl 9
law 21389
subst 21388 8 13 2368 21390
subst 19820 21383 16949 21387 21391
subst 20061 9 16949 21392 19824
intro 21393
gen 21394
mp 21373 21382 21395
gen 21396
mp 16 21370 21397
intro 21398
+ 6 193
s 19806
= 21400 21401
imp 10 21402
all 21403
+ 193 0
= 21405 17008
ind 10
+ 6 0
= 21408 1
subst 20003 1 17007 21331 20025
add0 193
law 21411
subst 21409 193 17008 21410 21412
mp 21406 21407 21413
+ 168 6
= 21415 1
s 7
s 16955
= 21418 1
s 9
s 19819
= 21421 193
refl 21420
law 21423
subst 21422 9 19806 19827 21424
= 21418 193
refl 21417
law 21427
subst 21426 7 9 2368 21428
subst 21419 21420 21401 21425 21429
addS 6 1
law 21431
subst 21416 21417 21401 21430 21432
intro 21433
gen 21434
mp 21404 21414 21435
gen 21436
mp 12 21399 21437
intro 21438
+ 0 193
= 21440 193
imp 3 21441
all 21442
+ 0 0
= 21444 0
ind 3
mp 21445 21446 3744
+ 0 6
= 21448 1
s 2
s 21376
= 21451 193
refl 21450
law 21453
subst 21452 2 1 2368 21454
addS 0 1
law 21456
subst 21449 21450 193 21455 21457
intro 21458
gen 21459
mp 21443 21447 21460
mp 4 21439 21461"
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
noncomputable def part11 := take Peanis.Theory.pa part10.rest 3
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
    (link Peanis.Theory.pa target part10.rest 3 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1)) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = (Nat.succ n0)) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n0)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (Nat.succ n1)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((Nat.succ n1) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ n1)) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 + n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (Nat.succ n0)) + n5) = (Nat.succ n1))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = (Nat.succ n0))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = (Nat.succ n0)) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n0))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (Nat.succ n1))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((Nat.succ n1) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ n1))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = (n3 + n4)))))))))) :=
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
