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
z
s 1
+ 0 2
s 3
v n0
+ 4 5
v n4
+ 7 2
= 6 8
bot
imp 9 10
all 11
imp 12 10
v n2
= 14 1
imp 13 15
+ 8 5
= 17 3
imp 18 10
all 19
imp 20 10
v n7
+ 22 2
v n3
+ 23 24
v n8
+ 26 2
= 25 27
s 2
+ 29 5
v n1
* 2 31
s 32
= 30 33
imp 34 10
all 35
imp 36 10
* 5 33
+ 38 2
= 14 39
imp 40 10
all 41
imp 42 10
imp 43 10
imp 37 44
imp 45 10
s 14
+ 47 5
v n13
+ 49 2
= 48 50
imp 51 10
all 52
imp 53 10
s 31
+ 55 5
* 47 24
s 57
= 56 58
imp 59 10
all 60
imp 61 10
* 5 58
+ 63 31
= 7 64
imp 65 10
all 66
imp 67 10
imp 68 10
imp 62 69
imp 70 10
* 47 31
s 72
+ 73 5
s 47
* 75 24
s 76
= 74 77
imp 78 10
all 79
imp 80 10
* 5 77
+ 82 72
= 7 83
imp 84 10
all 85
imp 86 10
imp 87 10
imp 81 88
imp 89 10
imp 71 90
imp 54 91
all 92
all 93
s 0
+ 95 5
v n11
+ 97 2
s 98
* 99 31
s 100
= 96 101
imp 102 10
all 103
imp 104 10
* 5 101
+ 106 0
= 14 107
imp 108 10
all 109
imp 110 10
imp 111 10
imp 105 112
imp 113 10
imp 114 10
imp 94 115
imp 116 10
imp 117 10
imp 46 118
imp 119 10
imp 120 10
all 121
imp 122 10
imp 123 10
all 124
imp 125 10
v n12
+ 127 2
= 48 128
imp 129 10
all 130
imp 131 10
imp 132 91
all 133
all 134
s 7
+ 136 5
v n10
+ 138 2
s 139
* 140 31
s 141
= 137 142
imp 143 10
all 144
imp 145 10
* 5 142
+ 147 7
= 14 148
imp 149 10
all 150
imp 151 10
imp 152 10
imp 146 153
imp 154 10
imp 155 10
imp 135 156
imp 157 10
imp 158 10
imp 46 159
imp 160 10
imp 161 10
all 162
imp 163 10
imp 164 10
all 165
imp 166 10
= 48 26
imp 168 10
all 169
imp 170 10
imp 171 91
all 172
all 173
s 24
+ 175 5
v n6
s 177
* 178 31
s 179
= 176 180
imp 181 10
all 182
imp 183 10
* 5 180
+ 185 24
= 14 186
imp 187 10
all 188
imp 189 10
imp 190 10
imp 184 191
imp 192 10
imp 193 10
imp 174 194
imp 195 10
imp 196 10
imp 46 197
imp 198 10
imp 199 10
all 200
imp 201 10
imp 202 10
all 203
imp 204 10
* 31 5
* 206 177
= 207 14
imp 208 10
imp 205 209
imp 210 10
imp 211 10
imp 167 212
imp 213 10
imp 214 10
imp 126 215
imp 216 10
imp 217 10
imp 28 218
imp 219 10
imp 220 10
all 221
imp 222 10
imp 223 10
all 224
imp 225 10
imp 226 10
all 227
imp 228 10
imp 229 10
all 230
imp 231 10
imp 21 232
imp 233 10
imp 16 234
imp 235 10
= 96 7
imp 237 10
all 238
imp 239 10
= 31 1
imp 240 241
+ 7 5
= 243 0
imp 244 10
all 245
imp 246 10
+ 22 24
= 248 26
= 48 49
imp 250 10
all 251
imp 252 10
imp 253 91
all 254
all 255
s 97
* 257 31
s 258
= 96 259
imp 260 10
all 261
imp 262 10
* 5 259
+ 264 0
= 14 265
imp 266 10
all 267
imp 268 10
imp 269 10
imp 263 270
imp 271 10
imp 272 10
imp 256 273
imp 274 10
imp 275 10
imp 46 276
imp 277 10
imp 278 10
all 279
imp 280 10
imp 281 10
all 282
imp 283 10
= 48 127
imp 285 10
all 286
imp 287 10
imp 288 91
all 289
all 290
s 138
* 292 31
s 293
= 137 294
imp 295 10
all 296
imp 297 10
* 5 294
+ 299 7
= 14 300
imp 301 10
all 302
imp 303 10
imp 304 10
imp 298 305
imp 306 10
imp 307 10
imp 291 308
imp 309 10
imp 310 10
imp 46 311
imp 312 10
imp 313 10
all 314
imp 315 10
imp 316 10
all 317
imp 318 10
* 206 0
= 320 14
imp 321 10
imp 205 322
imp 323 10
imp 324 10
imp 319 325
imp 326 10
imp 327 10
imp 284 328
imp 329 10
imp 330 10
imp 249 331
imp 332 10
imp 333 10
all 334
imp 335 10
imp 336 10
all 337
imp 338 10
imp 339 10
all 340
imp 341 10
imp 342 10
all 343
imp 344 10
imp 247 345
imp 346 10
imp 242 347
imp 348 10
= 96 8
imp 350 10
all 351
imp 352 10
= 5 1
imp 353 354
= 17 0
imp 356 10
all 357
imp 358 10
= 25 26
* 206 7
= 361 14
imp 362 10
imp 205 363
imp 364 10
imp 365 10
imp 167 366
imp 367 10
imp 368 10
imp 284 369
imp 370 10
imp 371 10
imp 360 372
imp 373 10
imp 374 10
all 375
imp 376 10
imp 377 10
all 378
imp 379 10
imp 380 10
all 381
imp 382 10
imp 383 10
all 384
imp 385 10
imp 359 386
imp 387 10
imp 355 388
imp 389 10
+ 31 5
= 14 391
imp 390 392
imp 349 393
imp 236 394
all 395
all 396
all 397
all 398
all 399"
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
s 848
+ 2023 1
= 2024 638
imp 2025 89
all 2026
imp 2027 89
= 112 0
imp 2028 2029
= 1046 848
imp 2031 89
all 2032
imp 2033 89
+ 1222 112
= 2035 1187
s 1076
= 169 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 297
all 2042
all 2043
s 1085
* 2045 5
s 2046
= 1046 2047
imp 2048 89
all 2049
imp 2050 89
* 1 2047
+ 2052 446
= 17 2053
imp 2054 89
all 2055
imp 2056 89
imp 2057 89
imp 2051 2058
imp 2059 89
imp 2060 89
imp 2044 2061
imp 2062 89
imp 2063 89
imp 258 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
= 637 1629
imp 2073 89
all 2074
imp 2075 89
+ 1634 127
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 2084 89
imp 1626 2085
imp 2086 89
imp 2087 89
imp 258 2088
imp 2089 89
imp 2090 89
all 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
* 59 597
= 2097 17
imp 2098 89
imp 1146 2099
imp 2100 89
imp 2101 89
imp 2096 2102
imp 2103 89
imp 2104 89
imp 2072 2105
imp 2106 89
imp 2107 89
imp 2036 2108
imp 2109 89
imp 2110 89
all 2111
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
imp 2034 2122
imp 2123 89
imp 2030 2124
imp 2125 89
+ 848 1
= 2127 446
imp 2128 89
all 2129
imp 2130 89
imp 2131 1982
+ 446 1
= 2133 590
imp 2134 89
all 2135
imp 2136 89
+ 765 112
= 2138 798
= 1046 1087
imp 2140 89
all 2141
imp 2142 89
+ 1092 446
= 17 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2143 2149
imp 2150 89
imp 2151 89
imp 1083 2152
imp 2153 89
imp 2154 89
imp 258 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
= 637 1468
imp 2164 89
all 2165
imp 2166 89
+ 1473 127
= 17 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
imp 2167 2173
imp 2174 89
imp 2175 89
imp 1465 2176
imp 2177 89
imp 2178 89
imp 258 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
all 2185
imp 2186 89
imp 2187 1989
imp 2188 89
imp 2189 89
imp 2163 2190
imp 2191 89
imp 2192 89
imp 2139 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
imp 2204 89
all 2205
imp 2206 89
imp 2137 2207
imp 2208 89
imp 2132 2209
imp 2210 89
= 2127 638
imp 2212 89
all 2213
imp 2214 89
imp 2215 191
= 1046 590
imp 2217 89
all 2218
imp 2219 89
= 2035 798
imp 2096 1272
imp 2222 89
imp 2223 89
imp 2163 2224
imp 2225 89
imp 2226 89
imp 2221 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2220 2241
imp 2242 89
imp 2216 2243
imp 2244 89
= 112 25
imp 2245 2246
imp 2211 2247
imp 2126 2248
s 1022
+ 2250 1
= 2251 848
imp 2252 89
all 2253
imp 2254 89
imp 2255 1028
= 2127 1022
imp 2257 89
all 2258
imp 2259 89
+ 1187 112
= 2261 1321
s 1038
= 169 2263
imp 2264 89
all 2265
imp 2266 89
imp 2267 297
all 2268
all 2269
s 1048
* 2271 5
s 2272
= 1046 2273
imp 2274 89
all 2275
imp 2276 89
* 1 2273
+ 2278 446
= 17 2279
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
imp 2277 2284
imp 2285 89
imp 2286 89
imp 2270 2287
imp 2288 89
imp 2289 89
imp 258 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
= 637 2047
imp 2299 89
all 2300
imp 2301 89
+ 2052 127
= 17 2303
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
imp 2302 2308
imp 2309 89
imp 2310 89
imp 2044 2311
imp 2312 89
imp 2313 89
imp 258 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 1152
imp 2323 89
imp 2324 89
imp 2298 2325
imp 2326 89
imp 2327 89
imp 2262 2328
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
imp 2339 89
all 2340
imp 2341 89
imp 2260 2342
imp 2343 89
imp 2256 2344
imp 2345 89
imp 1027 1306
imp 1112 1378
imp 2348 89
imp 2349 89
imp 1075 2350
imp 2351 89
imp 2352 89
imp 1037 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 1034 2367
imp 2368 89
imp 2347 2369
imp 2370 89
= 1023 848
imp 2372 89
all 2373
imp 2374 89
imp 2375 191
= 2127 597
imp 2377 89
all 2378
imp 2379 89
= 2261 1036
imp 2322 1272
imp 2382 89
imp 2383 89
imp 1075 2384
imp 2385 89
imp 2386 89
imp 2381 2387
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
imp 2398 89
all 2399
imp 2400 89
imp 2380 2401
imp 2402 89
imp 2376 2403
imp 2404 89
= 127 8
imp 2405 2406
imp 2371 2407
imp 2346 2408
all 2409
s 1222
+ 2411 1
= 2412 1022
imp 2413 89
all 2414
imp 2415 89
imp 2416 1982
= 1023 1222
imp 2418 89
all 2419
imp 2420 89
+ 1321 112
= 2422 1466
v n16
s 2424
= 169 2425
imp 2426 89
all 2427
imp 2428 89
imp 2429 297
all 2430
all 2431
s 2037
* 2433 5
s 2434
= 1046 2435
imp 2436 89
all 2437
imp 2438 89
* 1 2435
+ 2440 446
= 17 2441
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2439 2446
imp 2447 89
imp 2448 89
imp 2432 2449
imp 2450 89
imp 2451 89
imp 258 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
= 637 2273
imp 2461 89
all 2462
imp 2463 89
+ 2278 127
= 17 2465
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
imp 2464 2470
imp 2471 89
imp 2472 89
imp 2270 2473
imp 2474 89
imp 2475 89
imp 258 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 1989
imp 2485 89
imp 2486 89
imp 2460 2487
imp 2488 89
imp 2489 89
imp 2423 2490
imp 2491 89
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
all 2502
imp 2503 89
imp 2421 2504
imp 2505 89
imp 2417 2506
imp 2507 89
+ 1222 1
= 2509 597
imp 2510 89
all 2511
imp 2512 89
imp 2513 1306
+ 597 1
= 2515 765
imp 2516 89
all 2517
imp 2518 89
+ 1036 112
= 2520 1179
= 169 2424
imp 2522 89
all 2523
imp 2524 89
imp 2525 297
all 2526
all 2527
* 2037 5
s 2529
= 1046 2530
imp 2531 89
all 2532
imp 2533 89
* 1 2530
+ 2535 446
= 17 2536
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
imp 2534 2541
imp 2542 89
imp 2543 89
imp 2528 2544
imp 2545 89
imp 2546 89
imp 258 2547
imp 2548 89
imp 2549 89
all 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
= 637 1050
imp 2556 89
all 2557
imp 2558 89
+ 1055 127
= 17 2560
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 2559 2565
imp 2566 89
imp 2567 89
imp 1045 2568
imp 2569 89
imp 2570 89
imp 258 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 2579 1378
imp 2580 89
imp 2581 89
imp 2555 2582
imp 2583 89
imp 2584 89
imp 2521 2585
imp 2586 89
imp 2587 89
all 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
imp 2596 89
all 2597
imp 2598 89
imp 2519 2599
imp 2600 89
imp 2514 2601
imp 2602 89
= 2509 1022
imp 2604 89
all 2605
imp 2606 89
imp 2607 191
= 1023 765
imp 2609 89
all 2610
imp 2611 89
= 2422 1179
imp 2484 1272
imp 2614 89
imp 2615 89
imp 2555 2616
imp 2617 89
imp 2618 89
imp 2613 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2627 89
all 2628
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2612 2633
imp 2634 89
imp 2608 2635
imp 2636 89
imp 2637 2014
imp 2603 2638
imp 2508 2639
all 2640
all 2641
+ 1865 1
= 2643 636
imp 2644 89
all 2645
imp 2646 89
imp 2647 1982
= 637 1187
imp 2649 89
all 2650
imp 2651 89
= 1551 1085
v n17
s 2654
= 169 2655
imp 2656 89
all 2657
imp 2658 89
imp 2659 297
all 2660
all 2661
s 2263
* 2663 5
s 2664
= 1046 2665
imp 2666 89
all 2667
imp 2668 89
* 1 2665
+ 2670 446
= 17 2671
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
imp 2669 2676
imp 2677 89
imp 2678 89
imp 2662 2679
imp 2680 89
imp 2681 89
imp 258 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 89
all 2688
imp 2689 89
imp 2690 1992
imp 2691 89
imp 2692 89
imp 2653 2693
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
imp 2704 89
all 2705
imp 2706 89
imp 2652 2707
imp 2708 89
imp 2648 2709
imp 2710 89
+ 1187 1
= 2712 127
imp 2713 89
all 2714
imp 2715 89
imp 2716 1306
= 128 798
imp 2718 89
all 2719
imp 2720 89
= 1457 1084
= 169 2654
imp 2723 89
all 2724
imp 2725 89
imp 2726 297
all 2727
all 2728
* 2263 5
s 2730
= 1046 2731
imp 2732 89
all 2733
imp 2734 89
* 1 2731
+ 2736 446
= 17 2737
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
imp 2735 2742
imp 2743 89
imp 2744 89
imp 2729 2745
imp 2746 89
imp 2747 89
imp 258 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 1520
imp 2757 89
imp 2758 89
imp 2722 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2721 2773
imp 2774 89
imp 2717 2775
imp 2776 89
= 2712 636
imp 2778 89
all 2779
imp 2780 89
imp 2781 191
= 637 798
imp 2783 89
all 2784
imp 2785 89
= 1551 1084
imp 2756 1590
imp 2788 89
imp 2789 89
imp 2787 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 2801 89
all 2802
imp 2803 89
imp 2786 2804
imp 2805 89
imp 2782 2806
imp 2807 89
imp 2808 2014
imp 2777 2809
imp 2711 2810
all 2811
all 2812
all 2813
hyp
spec 2021 127 2815
spec 2814 112 2816
spec 2642 17 2817
spec 2410 5 2818
spec 2249 1 2819
= 2024 5
imp 2821 89
all 2822
imp 2823 89
imp 2824 2029
= 8 848
imp 2826 89
all 2827
imp 2828 89
= 1696 1187
imp 1755 2102
imp 2831 89
imp 2832 89
imp 2072 2833
imp 2834 89
imp 2835 89
imp 2830 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2847 89
all 2848
imp 2849 89
imp 2829 2850
imp 2851 89
imp 2825 2852
imp 2853 89
+ 112 51
+ 127 51
= 2856 1
+ 51 112
= 1 636
= 636 1
+ 1 127
= 128 2861
spec 15 112 2815
spec 2862 51 2863
= 1 2856
+ 112 0
s 2866
+ 127 0
s 2868
= 2869 193
add0 112
law 2871
refl 2867
law 2873
subst 2870 2866 112 2872 2874
addS 112 0
law 2876
subst 2857 2867 380 2875 2877
refl 2855
law 2879
subst 2865 2855 380 2878 2880
subst 2860 2855 2858 2864 2881
refl 380
law 2883
subst 2859 380 2858 2882 2884
subst 2857 2858 380 2885 2864
+ 446 51
= 7 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 2029
+ 2887 1
= 2893 5
imp 2894 89
all 2895
imp 2896 89
+ 765 51
+ 2898 112
= 2899 127
+ 1047 51
= 169 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 297
all 2906
all 2907
+ 1179 51
s 2909
* 2910 5
s 2911
= 637 2912
imp 2913 89
all 2914
imp 2915 89
* 1 2912
+ 2917 127
= 17 2918
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
imp 2916 2923
imp 2924 89
imp 2925 89
imp 2908 2926
imp 2927 89
imp 2928 89
imp 258 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 2102
imp 2938 89
imp 2939 89
imp 1731 2940
imp 2941 89
imp 2942 89
imp 2900 2943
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
imp 2897 2957
imp 2958 89
imp 2892 2959
imp 2960 89
= 2887 1
+ 51 127
= 1 638
= 638 1
+ 1 446
= 2133 2966
spec 15 127 2815
spec 2967 51 2968
= 1 2887
+ 446 0
s 2971
= 2972 193
add0 127
law 2974
refl 2869
law 2976
subst 2973 2868 127 2975 2977
addS 127 0
law 2979
subst 2962 2869 636 2978 2980
refl 2856
law 2982
subst 2970 2856 636 2981 2983
subst 2965 2856 2963 2969 2984
refl 636
law 2986
subst 2964 636 2963 2985 2987
subst 2962 2963 636 2988 2969
subst 2961 2856 636 2989 2815
subst 2854 2855 380 2886 2990
mp 2013 2820 2991
mp 1541 2992 2815
= 2127 5
imp 2994 89
all 2995
imp 2996 89
imp 2997 1306
= 8 590
imp 2999 89
all 3000
imp 3001 89
= 1696 798
imp 1755 1378
imp 3004 89
imp 3005 89
imp 2163 3006
imp 3007 89
imp 3008 89
imp 3003 3009
imp 3010 89
imp 3011 89
all 3012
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
imp 3002 3023
imp 3024 89
imp 2998 3025
imp 3026 89
subst 3027 2855 380 2886 2815
mp 1611 2993 3028
intro 3029
intro 3030
intro 3031
gen 3032
gen 3033
gen 3034
gen 3035
gen 3036
intro 3037
imp 2028 191
imp 2072 2224
imp 3040 89
imp 3041 89
imp 2036 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
all 3054
imp 3055 89
imp 2034 3056
imp 3057 89
imp 3039 3058
imp 3059 89
= 112 1
imp 3060 3061
imp 2126 3062
imp 2255 1306
imp 2322 1378
imp 3065 89
imp 3066 89
imp 2298 3067
imp 3068 89
imp 3069 89
imp 2262 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 2260 3084
imp 3085 89
imp 3064 3086
imp 3087 89
imp 2255 191
imp 2298 2384
imp 3090 89
imp 3091 89
imp 2262 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 2260 3106
imp 3107 89
imp 3089 3108
imp 3109 89
imp 3110 104
imp 3088 3111
all 3112
= 2412 112
imp 3114 89
all 3115
imp 3116 89
imp 3117 1306
= 113 1222
imp 3119 89
all 3120
imp 3121 89
= 1312 1466
imp 2460 1381
imp 3124 89
imp 3125 89
imp 3123 3126
imp 3127 89
imp 3128 89
all 3129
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
imp 3122 3140
imp 3141 89
imp 3118 3142
imp 3143 89
imp 3117 191
imp 2460 1406
imp 3146 89
imp 3147 89
imp 3123 3148
imp 3149 89
imp 3150 89
all 3151
imp 3152 89
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3122 3162
imp 3163 89
imp 3145 3164
imp 3165 89
imp 3166 104
imp 3144 3167
all 3168
all 3169
spec 1432 636 2815
spec 3170 380 3171
spec 3113 17 3172
spec 3063 8 3173
mp 2013 3174 2815
= 25 0
imp 2028 3176
+ 590 127
* 59 3178
= 3179 17
imp 3180 89
imp 1146 3181
imp 3182 89
imp 3183 89
imp 2096 3184
imp 3185 89
imp 3186 89
imp 2072 3187
imp 3188 89
imp 3189 89
imp 2036 3190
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
imp 2034 3204
imp 3205 89
imp 3177 3206
imp 3207 89
imp 2245 3208
imp 2211 3209
imp 2255 216
imp 2322 1661
imp 3212 89
imp 3213 89
imp 2298 3214
imp 3215 89
imp 3216 89
imp 2262 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 2260 3231
imp 3232 89
imp 3211 3233
imp 3234 89
imp 2405 3235
imp 2371 3236
all 3237
= 2509 112
imp 3239 89
all 3240
imp 3241 89
imp 3242 1306
= 113 765
imp 3244 89
all 3245
imp 3246 89
= 1312 1179
imp 2555 1381
imp 3249 89
imp 3250 89
imp 3248 3251
imp 3252 89
imp 3253 89
all 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3247 3265
imp 3266 89
imp 3243 3267
imp 3268 89
= 2509 380
imp 3270 89
all 3271
imp 3272 89
imp 3273 191
= 740 765
imp 3275 89
all 3276
imp 3277 89
= 1856 1179
imp 2555 1895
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
= 2412 380
imp 3301 89
all 3302
imp 3303 89
imp 3304 216
= 740 1222
imp 3306 89
all 3307
imp 3308 89
= 1856 1466
imp 2460 1954
imp 3311 89
imp 3312 89
imp 3310 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3309 3327
imp 3328 89
imp 3305 3329
imp 3330 89
imp 3300 3331
imp 3269 3332
all 3333
all 3334
spec 1980 127 2815
spec 3335 112 3336
spec 3238 5 3337
spec 3210 1 3338
mp 1541 3339 2815
mp 1611 3340 2815
mp 1685 3175 3341
intro 3342
intro 3343
intro 3344
gen 3345
gen 3346
gen 3347
gen 3348
gen 3349
mp 2022 3038 3350
intro 3351
imp 1305 89
= 112 17
imp 3354 89
= 17 112
imp 3356 89
imp 3061 89
= 637 5
imp 3359 89
all 3360
imp 3361 89
imp 3358 3362
imp 710 3363
spec 210 17 2815
spec 3364 112 3365
= 1046 5
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
= 8 446
imp 3372 89
all 3373
imp 3374 89
imp 3371 3375
spec 240 112 2815
spec 3376 17 3377
mp 3353 3378 2815
mp 1311 3366 3379
= 1 112
refl 17
law 3382
subst 3381 17 112 2815 3383
mp 3354 2815 3384
intro 3385
mp 3357 3380 3386
= 18 0
imp 1617 3388
+ 590 446
* 59 3390
= 3391 17
imp 3392 89
imp 1146 3393
imp 3394 89
imp 3395 89
imp 1587 3396
imp 3397 89
imp 3398 89
imp 1654 3399
imp 3400 89
imp 3401 89
imp 1619 3402
imp 3403 89
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
all 3408
imp 3409 89
imp 3410 89
all 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 642 3416
imp 3417 89
imp 3389 3418
imp 3419 89
imp 1545 1306
imp 1587 1378
imp 3422 89
imp 3423 89
imp 1493 3424
imp 3425 89
imp 3426 89
imp 1552 3427
imp 3428 89
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 89
all 3439
imp 3440 89
imp 1550 3441
imp 3442 89
imp 3421 3443
imp 3444 89
imp 1451 1982
imp 1517 1989
imp 3447 89
imp 3448 89
imp 1493 3449
imp 3450 89
imp 3451 89
imp 1458 3452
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
imp 3463 89
all 3464
imp 3465 89
imp 1456 3466
imp 3467 89
imp 3446 3468
imp 3469 89
+ 636 5
= 3471 446
imp 2131 2029
imp 2187 2102
imp 3474 89
imp 3475 89
imp 2163 3476
imp 3477 89
imp 3478 89
imp 2139 3479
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
imp 2137 3493
imp 3494 89
imp 3473 3495
imp 3496 89
= 113 0
imp 2028 3498
+ 597 127
* 59 3500
= 3501 17
imp 3502 89
imp 1146 3503
imp 3504 89
imp 3505 89
imp 2096 3506
imp 3507 89
imp 3508 89
imp 2072 3509
imp 3510 89
imp 3511 89
imp 2036 3512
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
imp 3523 89
all 3524
imp 3525 89
imp 2034 3526
imp 3527 89
imp 3499 3528
imp 3529 89
imp 2245 3530
imp 3497 3531
imp 3472 3532
+ 638 17
= 3534 590
imp 3535 3237
all 3536
+ 848 17
= 3538 597
imp 2416 216
imp 2484 1661
imp 3541 89
imp 3542 89
imp 2460 3543
imp 3544 89
imp 3545 89
imp 2423 3546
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
imp 2421 3560
imp 3561 89
imp 3540 3562
imp 3563 89
imp 2637 3564
imp 2603 3565
imp 3539 3566
all 3567
all 3568
= 1446 765
imp 2647 216
imp 2690 1664
imp 3572 89
imp 3573 89
imp 2653 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 2652 3588
imp 3589 89
imp 3571 3590
imp 3591 89
imp 2808 3592
imp 2777 3593
imp 3570 3594
all 3595
all 3596
all 3597
spec 1692 127 2815
spec 3598 112 3599
spec 3569 1 3600
spec 3537 17 3601
spec 3533 5 3602
mp 1852 3603 2815
mp 3470 3604 2815
mp 3445 3605 2815
mp 3420 2815 3606
intro 3607
gen 3608
mp 1854 3387 3609
intro 3610
dne 3611
mp 1975 2815 3612
intro 3613
imp 1617 191
imp 1654 1590
imp 3616 89
imp 3617 89
imp 1619 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 642 3632
imp 3633 89
imp 3615 3634
imp 3635 89
= 1 18
= 13 51
= 1 17
= 740 112
imp 3640 89
all 3641
imp 3642 89
imp 3643 1694
= 113 112
imp 3645 89
all 3646
imp 3647 89
= 1312 590
imp 1372 1761
imp 3650 89
imp 3651 89
imp 1214 3652
imp 3653 89
imp 3654 89
imp 3649 3655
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
imp 3648 3669
imp 3670 89
imp 3644 3671
imp 3672 89
imp 3643 1306
imp 1214 1381
imp 3675 89
imp 3676 89
imp 3649 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
imp 3648 3691
imp 3692 89
imp 3674 3693
imp 3694 89
= 637 127
imp 3696 89
all 3697
imp 3698 89
imp 3699 1982
= 128 127
imp 3701 89
all 3702
imp 3703 89
= 1457 597
imp 1348 3449
imp 3706 89
imp 3707 89
imp 3705 3708
imp 3709 89
imp 3710 89
all 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3704 3722
imp 3723 89
imp 3700 3724
imp 3725 89
imp 3699 191
imp 1517 1272
imp 3728 89
imp 3729 89
imp 1348 3730
imp 3731 89
imp 3732 89
imp 3705 3733
imp 3734 89
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3704 3747
imp 3748 89
imp 3727 3749
imp 3750 89
= 17 1
imp 3751 3752
imp 3726 3753
= 1046 446
imp 3755 89
all 3756
imp 3757 89
imp 3758 1306
= 2133 446
imp 3760 89
all 3761
imp 3762 89
= 2138 765
imp 2187 1378
imp 3765 89
imp 3766 89
imp 1493 3767
imp 3768 89
imp 3769 89
imp 3764 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
imp 3763 3784
imp 3785 89
imp 3759 3786
imp 3787 89
imp 3758 191
imp 2187 1272
imp 3790 89
imp 3791 89
imp 1493 3792
imp 3793 89
imp 3794 89
imp 3764 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
all 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3763 3809
imp 3810 89
imp 3789 3811
imp 3812 89
imp 3813 104
imp 3788 3814
all 3815
= 2127 112
imp 3817 89
all 3818
imp 3819 89
imp 3820 1306
= 113 590
imp 3822 89
all 3823
imp 3824 89
= 1312 798
imp 2163 1381
imp 3827 89
imp 3828 89
imp 3826 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3825 3843
imp 3844 89
imp 3821 3845
imp 3846 89
imp 3820 191
imp 2163 1406
imp 3849 89
imp 3850 89
imp 3826 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3825 3865
imp 3866 89
imp 3848 3867
imp 3868 89
imp 3869 104
imp 3847 3870
all 3871
all 3872
spec 1432 17 2815
spec 3873 17 3874
spec 3816 5 3875
spec 3754 51 3876
= 7 127
imp 3878 89
all 3879
imp 3880 89
imp 3881 1982
= 1457 127
imp 1731 3449
imp 3884 89
imp 3885 89
imp 3883 3886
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
imp 3897 89
all 3898
imp 3899 89
imp 710 3900
imp 3901 89
imp 3882 3902
imp 3903 89
subst 3904 112 17 2815 2815
mp 3695 3877 3905
spec 1785 17 2815
mp 3673 3906 3907
refl 5
law 3909
subst 3639 5 51 3908 3910
= 313 51
= 1 5
imp 1611 191
imp 1545 3914
= 2127 17
imp 3916 89
all 3917
imp 3918 89
imp 3919 191
= 25 590
imp 3921 89
all 3922
imp 3923 89
= 1177 798
imp 2163 1275
imp 3926 89
imp 3927 89
imp 3925 3928
imp 3929 89
imp 3930 89
all 3931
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
imp 3924 3942
imp 3943 89
imp 3920 3944
imp 3945 89
imp 3946 191
imp 3919 3947
all 3948
spec 1300 112 2815
spec 3949 168 3950
spec 3915 1 3951
= 7 636
imp 3953 89
all 3954
imp 3955 89
= 1 127
refl 112
law 3958
subst 3957 112 17 2815 3959
spec 92 168 2815
subst 3956 17 112 3960 3961
mp 1850 3952 3962
mp 1916 3963 2815
refl 1
law 3965
subst 3913 1 0 3964 3966
add0 51
law 3968
subst 3912 0 1 3967 3969
subst 3638 51 5 3911 3970
refl 8
law 3972
subst 3637 8 51 3971 3973
imp 3956 1694
= 1551 127
imp 1587 1761
imp 3977 89
imp 3978 89
imp 1731 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3362 3996
imp 3997 89
imp 3975 3998
imp 3999 89
= 380 193
refl 168
law 4002
subst 4001 17 112 3960 4003
spec 1785 168 2815
subst 4000 168 380 4004 4005
subst 3636 51 8 3974 4006
mp 1975 2815 4007
intro 4008
mp 3355 3614 4009
intro 4010
dne 4011
mp 1975 2815 4012
intro 4013
= 13 0
imp 1451 191
imp 1493 3730
imp 4017 89
imp 4018 89
imp 1458 4019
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
imp 4030 89
all 4031
imp 4032 89
imp 1456 4033
imp 4034 89
imp 4016 4035
imp 4036 89
imp 4037 191
imp 1451 4038
spec 3949 17 3950
spec 4039 5 4040
mp 1305 4041 2815
mp 1402 4042 2815
subst 3639 5 0 4043 3910
= 2 0
= 113 380
imp 4046 89
all 4047
imp 4048 89
imp 710 3370
imp 1451 4050
imp 108 2997
imp 3919 4052
all 4053
spec 125 380 2815
spec 4054 17 4055
spec 4051 168 4056
mp 1305 4057 2815
spec 102 17 2815
mp 4049 4058 4059
mp 1850 3952 4060
mp 1916 4061 2815
subst 3913 1 0 4062 3966
add0 0
law 4064
subst 4045 0 1 4063 4065
subst 4015 0 5 4044 4066
subst 3637 8 0 4067 3973
= 1613 5
imp 4069 89
all 4070
imp 4071 89
imp 4072 1787
= 8 638
imp 4074 89
all 4075
imp 4076 89
= 1696 1222
imp 1654 1822
imp 4079 89
imp 4080 89
imp 4078 4081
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
imp 4077 4095
imp 4096 89
imp 4073 4097
imp 4098 89
imp 4072 4099
spec 1845 380 2815
spec 4100 168 4101
= 1613 6
imp 4103 89
all 4104
imp 4105 89
imp 3370 4106
spec 175 380 2815
spec 4107 17 4108
mp 1305 4109 2815
mp 1921 4102 4110
subst 3636 0 8 4068 4111
mp 1975 2815 4112
intro 4113
mp 3353 4014 4114
intro 4115
dne 4116
intro 4117
intro 4118
gen 4119
gen 4120
gen 4121
gen 4122
mp 1981 3352 4123
intro 4124
refl 0
law 4126
intro 4127
mp 1788 2815 4128
= 169 17
imp 4130 89
all 4131
imp 4132 89
spec 181 5 2815
= 740 5
imp 4135 89
all 4136
imp 4137 89
imp 108 4138
imp 1267 4139
= 637 17
imp 4141 89
all 4142
imp 4143 89
imp 108 3362
imp 4144 4145
all 4146
spec 125 6 2815
spec 4147 1 4148
spec 4140 5 4149
mp 186 4150 2815
mp 204 4151 2815
mp 4133 4134 4152
intro 4153
dne 4154
intro 4155
mp 1840 4129 4156
intro 4157
intro 4158
gen 4159
gen 4160
mp 1846 4125 4161
intro 4162
spec 892 1 2815
imp 4133 1694
= 25 17
imp 4166 89
all 4167
imp 4168 89
= 1177 446
imp 1249 1761
imp 4171 89
imp 4172 89
imp 1813 4173
imp 4174 89
imp 4175 89
imp 4170 4176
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
imp 4169 4190
imp 4191 89
imp 4165 4192
imp 4193 89
* 52 51
= 4195 1
+ 5 0
= 4197 5
+ 17 0
= 4199 17
= 1756 5
imp 4201 3673
imp 917 4202
imp 1016 4203
imp 1016 4204
imp 4200 4205
= 2866 112
= 1046 1121
imp 4208 89
all 4209
imp 4210 89
+ 1126 446
= 17 4212
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
imp 4211 4217
imp 4218 89
imp 4219 89
imp 1119 4220
imp 4221 89
imp 4222 89
imp 258 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
= 637 1121
imp 4232 89
all 4233
imp 4234 89
+ 1126 127
= 17 4236
imp 4237 89
all 4238
imp 4239 89
imp 4240 89
imp 4235 4241
imp 4242 89
imp 4243 89
imp 1119 4244
imp 4245 89
imp 4246 89
imp 258 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
all 4253
imp 4254 89
imp 3699 1694
imp 1517 1761
imp 4257 89
imp 4258 89
imp 1348 4259
imp 4260 89
imp 4261 89
imp 3705 4262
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
imp 3704 4276
imp 4277 89
imp 4256 4278
imp 4279 89
imp 1757 4280
imp 917 4281
imp 4255 4282
imp 4231 4283
imp 4207 4284
all 4285
= 2868 127
imp 3758 1694
imp 2187 1761
imp 4289 89
imp 4290 89
imp 1493 4291
imp 4292 89
imp 4293 89
imp 3764 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 3763 4308
imp 4309 89
imp 4288 4310
imp 4311 89
imp 1757 4312
imp 917 4313
imp 1755 4314
imp 1731 4315
imp 4287 4316
all 4317
all 4318
= 2127 590
imp 4320 89
all 4321
imp 4322 89
imp 4323 1694
= 1030 590
imp 4325 89
all 4326
imp 4327 89
= 1035 798
imp 1112 1761
imp 4330 89
imp 4331 89
imp 2163 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4328 4349
imp 4350 89
imp 4324 4351
imp 4352 89
imp 1757 4353
imp 1146 4354
imp 1249 4355
imp 1813 4356
imp 4170 4357
all 4358
all 4359
all 4360
= 1023 597
imp 4362 89
all 4363
imp 4364 89
imp 4365 1028
= 2515 597
imp 4367 89
all 4368
imp 4369 89
= 2520 1036
imp 2579 1152
imp 4372 89
imp 4373 89
imp 1075 4374
imp 4375 89
imp 4376 89
imp 4371 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4370 4391
imp 4392 89
imp 4366 4393
imp 4394 89
imp 1251 4395
imp 1146 4396
imp 1372 4397
imp 1214 4398
imp 3649 4399
all 4400
all 4401
all 4402
all 4403
= 1177 597
= 2509 590
imp 4406 89
all 4407
imp 4408 89
imp 4409 1028
= 1030 765
imp 4411 89
all 4412
imp 4413 89
= 1035 1179
imp 2555 1155
imp 4416 89
imp 4417 89
imp 4415 4418
imp 4419 89
imp 4420 89
all 4421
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
imp 4414 4432
imp 4433 89
imp 4410 4434
imp 4435 89
imp 1251 4436
imp 1146 4437
imp 1249 4438
imp 1348 4439
imp 4405 4440
all 4441
all 4442
all 4443
all 4444
all 4445
spec 1444 5 2815
spec 4446 5 4447
spec 4404 51 4448
spec 4361 0 4449
spec 4319 1 4450
spec 4286 1 4451
spec 4206 51 4452
add0 5
law 4454
mp 4198 4453 4455
mp 847 4456 2815
mp 847 4457 2815
mp 312 4458 2815
* 5 51
* 4460 51
= 4461 1
spec 53 1 2815
= 4461 52
refl 4195
law 4465
subst 4464 52 1 4463 4466
subst 4462 52 1 4463 4467
mp 4196 4459 4468
mp 4194 2815 4469
intro 4470
gen 4471
mp 891 4164 4472
intro 4473
dne 4474
gen 4475
mp 1786 4163 4476
intro 4477
= 740 1224
imp 4479 89
all 4480
imp 4481 89
+ 1229 112
= 17 4483
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 4482 4488
imp 4489 89
imp 4490 89
imp 1221 4491
imp 4492 89
imp 4493 89
imp 258 4494
imp 4495 89
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
all 4500
imp 4501 89
imp 4502 89
all 4503
spec 892 127 2815
imp 2028 3388
imp 2096 3396
imp 4507 89
imp 4508 89
imp 2072 4509
imp 4510 89
imp 4511 89
imp 2036 4512
imp 4513 89
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
all 4521
imp 4522 89
imp 4523 89
all 4524
imp 4525 89
imp 2034 4526
imp 4527 89
imp 4506 4528
imp 4529 89
+ 112 17
= 4531 0
imp 2255 4532
+ 597 590
* 59 4534
= 4535 17
imp 4536 89
imp 1146 4537
imp 4538 89
imp 4539 89
imp 2322 4540
imp 4541 89
imp 4542 89
imp 2298 4543
imp 4544 89
imp 4545 89
imp 2262 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 2260 4560
imp 4561 89
imp 4533 4562
imp 4563 89
= 1696 0
imp 2416 4565
+ 765 597
* 59 4567
= 4568 17
imp 4569 89
imp 1146 4570
imp 4571 89
imp 4572 89
imp 2484 4573
imp 4574 89
imp 4575 89
imp 2460 4576
imp 4577 89
imp 4578 89
imp 2423 4579
imp 4580 89
imp 4581 89
all 4582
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
imp 2421 4593
imp 4594 89
imp 4566 4595
imp 4596 89
* 638 1
* 1120 4598
* 4599 1696
* 1022 17
= 4600 4601
= 169 1321
imp 4603 89
all 4604
imp 4605 89
imp 4606 297
all 4607
all 4608
* 1222 112
s 4610
+ 4611 1
* 2411 5
s 4613
= 4612 4614
imp 4615 89
all 4616
imp 4617 89
* 1 4614
+ 4619 4610
= 17 4620
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4618 4625
imp 4626 89
imp 4627 89
imp 4609 4628
imp 4629 89
imp 4630 89
imp 258 4631
imp 4632 89
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
all 4637
imp 4638 89
* 1187 127
s 4640
+ 4641 1
= 4642 1867
imp 4643 89
all 4644
imp 4645 89
+ 1872 4640
= 17 4647
imp 4648 89
all 4649
imp 4650 89
imp 4651 89
imp 4646 4652
imp 4653 89
imp 4654 89
imp 1864 4655
imp 4656 89
imp 4657 89
imp 258 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
all 4664
imp 4665 89
* 1321 446
s 4667
+ 4668 1
= 4669 1562
imp 4670 89
all 4671
imp 4672 89
+ 1567 4667
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4673 4679
imp 4680 89
imp 4681 89
imp 1559 4682
imp 4683 89
imp 4684 89
imp 258 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
+ 848 638
= 4694 1022
+ 1022 848
= 4696 1222
* 1466 590
s 4698
+ 4699 1
= 4700 1629
imp 4701 89
all 4702
imp 4703 89
+ 1634 4698
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
imp 1626 4713
imp 4714 89
imp 4715 89
imp 258 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
= 740 1867
imp 4725 89
all 4726
imp 4727 89
+ 1872 112
= 17 4729
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
imp 4728 4734
imp 4735 89
imp 4736 89
imp 1864 4737
imp 4738 89
imp 4739 89
imp 258 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
* 4601 1
* 4749 1655
= 4750 4610
= 2643 1222
imp 4752 89
all 4753
imp 4754 89
= 1655 0
imp 4755 4756
= 2509 1187
imp 4758 89
all 4759
imp 4760 89
+ 1466 112
= 4762 1085
= 637 2435
imp 4764 89
all 4765
imp 4766 89
+ 2440 127
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4775 89
imp 2432 4776
imp 4777 89
imp 4778 89
imp 258 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
+ 798 765
* 59 4788
= 4789 17
imp 4790 89
imp 1146 4791
imp 4792 89
imp 4793 89
imp 4787 4794
imp 4795 89
imp 4796 89
imp 2690 4797
imp 4798 89
imp 4799 89
imp 4763 4800
imp 4801 89
imp 4802 89
all 4803
imp 4804 89
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
all 4812
imp 4813 89
imp 4761 4814
imp 4815 89
imp 4757 4816
imp 4817 89
imp 4751 4818
imp 4748 4819
imp 4693 4820
imp 4724 4821
imp 4697 4822
+ 1222 1022
= 4824 1187
* 1085 597
s 4826
+ 4827 1
= 4828 2047
imp 4829 89
all 4830
imp 4831 89
+ 2052 4826
= 17 4833
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
imp 4832 4838
imp 4839 89
imp 4840 89
imp 2044 4841
imp 4842 89
imp 4843 89
imp 258 4844
imp 4845 89
imp 4846 89
all 4847
imp 4848 89
imp 4849 89
all 4850
imp 4851 89
= 740 1562
imp 4853 89
all 4854
imp 4855 89
+ 1567 112
= 17 4857
imp 4858 89
all 4859
imp 4860 89
imp 4861 89
imp 4856 4862
imp 4863 89
imp 4864 89
imp 1559 4865
imp 4866 89
imp 4867 89
imp 258 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
= 3391 4640
+ 1560 1
= 4878 1187
imp 4879 89
all 4880
imp 4881 89
= 3390 0
imp 4882 4883
= 2712 1321
imp 4885 89
all 4886
imp 4887 89
+ 1085 112
= 4889 1048
v n18
s 4891
= 169 4892
imp 4893 89
all 4894
imp 4895 89
imp 4896 297
all 4897
all 4898
s 2425
* 4900 5
s 4901
= 1046 4902
imp 4903 89
all 4904
imp 4905 89
* 1 4902
+ 4907 446
= 17 4908
imp 4909 89
all 4910
imp 4911 89
imp 4912 89
imp 4906 4913
imp 4914 89
imp 4915 89
imp 4899 4916
imp 4917 89
imp 4918 89
imp 258 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
= 637 2665
imp 4928 89
all 4929
imp 4930 89
+ 2670 127
= 17 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
imp 4939 89
imp 2662 4940
imp 4941 89
imp 4942 89
imp 258 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 4948 89
all 4949
imp 4950 89
+ 1036 798
* 59 4952
= 4953 17
imp 4954 89
imp 1146 4955
imp 4956 89
imp 4957 89
imp 4951 4958
imp 4959 89
imp 4960 89
imp 4927 4961
imp 4962 89
imp 4963 89
imp 4890 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
all 4976
imp 4977 89
imp 4888 4978
imp 4979 89
imp 4884 4980
imp 4981 89
imp 4877 4982
imp 4876 4983
imp 2096 4984
imp 4852 4985
imp 4825 4986
all 4987
+ 1187 1222
= 4989 1321
= 740 1629
imp 4991 89
all 4992
imp 4993 89
+ 1634 112
= 17 4995
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
imp 4994 5000
imp 5001 89
imp 5002 89
imp 1626 5003
imp 5004 89
imp 5005 89
imp 258 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
+ 1627 1
= 5015 1321
imp 5016 89
all 5017
imp 5018 89
= 4534 0
imp 5019 5020
+ 1321 1
= 5022 1466
imp 5023 89
all 5024
imp 5025 89
+ 1048 112
= 5027 2037
v n19
s 5029
= 169 5030
imp 5031 89
all 5032
imp 5033 89
imp 5034 297
all 5035
all 5036
s 2655
* 5038 5
s 5039
= 1046 5040
imp 5041 89
all 5042
imp 5043 89
* 1 5040
+ 5045 446
= 17 5046
imp 5047 89
all 5048
imp 5049 89
imp 5050 89
imp 5044 5051
imp 5052 89
imp 5053 89
imp 5037 5054
imp 5055 89
imp 5056 89
imp 258 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
imp 5062 89
all 5063
imp 5064 89
= 637 4902
imp 5066 89
all 5067
imp 5068 89
+ 4907 127
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 4899 5078
imp 5079 89
imp 5080 89
imp 258 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
+ 1179 1036
* 59 5090
= 5091 17
imp 5092 89
imp 1146 5093
imp 5094 89
imp 5095 89
imp 5089 5096
imp 5097 89
imp 5098 89
imp 5065 5099
imp 5100 89
imp 5101 89
imp 5028 5102
imp 5103 89
imp 5104 89
all 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
imp 5026 5116
imp 5117 89
imp 5021 5118
imp 5119 89
imp 4536 5120
imp 5014 5121
imp 2322 5122
imp 2298 5123
imp 4990 5124
all 5125
all 5126
+ 2045 1
= 5128 1466
imp 5129 89
all 5130
imp 5131 89
= 4567 0
imp 5132 5133
+ 1466 1
= 5135 1085
imp 5136 89
all 5137
imp 5138 89
+ 2037 112
= 5140 2263
v n20
s 5142
= 169 5143
imp 5144 89
all 5145
imp 5146 89
imp 5147 297
all 5148
all 5149
s 4892
* 5151 5
s 5152
= 1046 5153
imp 5154 89
all 5155
imp 5156 89
* 1 5153
+ 5158 446
= 17 5159
imp 5160 89
all 5161
imp 5162 89
imp 5163 89
imp 5157 5164
imp 5165 89
imp 5166 89
imp 5150 5167
imp 5168 89
imp 5169 89
imp 258 5170
imp 5171 89
imp 5172 89
all 5173
imp 5174 89
imp 5175 89
all 5176
imp 5177 89
= 637 5040
imp 5179 89
all 5180
imp 5181 89
+ 5045 127
= 17 5183
imp 5184 89
all 5185
imp 5186 89
imp 5187 89
imp 5182 5188
imp 5189 89
imp 5190 89
imp 5037 5191
imp 5192 89
imp 5193 89
imp 258 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
+ 1084 1179
* 59 5203
= 5204 17
imp 5205 89
imp 1146 5206
imp 5207 89
imp 5208 89
imp 5202 5209
imp 5210 89
imp 5211 89
imp 5178 5212
imp 5213 89
imp 5214 89
imp 5141 5215
imp 5216 89
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5139 5229
imp 5230 89
imp 5134 5231
imp 5232 89
imp 4569 5233
imp 1146 5234
imp 2484 5235
imp 2460 5236
imp 2423 5237
all 5238
all 5239
all 5240
+ 2271 1
= 5242 1085
imp 5243 89
all 5244
imp 5245 89
imp 5246 1028
+ 1085 1
= 5248 1048
imp 5249 89
all 5250
imp 5251 89
+ 2263 112
= 5253 2425
v n21
s 5255
= 169 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 297
all 5261
all 5262
s 5030
* 5264 5
s 5265
= 1046 5266
imp 5267 89
all 5268
imp 5269 89
* 1 5266
+ 5271 446
= 17 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 89
imp 5270 5277
imp 5278 89
imp 5279 89
imp 5263 5280
imp 5281 89
imp 5282 89
imp 258 5283
imp 5284 89
imp 5285 89
all 5286
imp 5287 89
imp 5288 89
all 5289
imp 5290 89
= 637 5153
imp 5292 89
all 5293
imp 5294 89
+ 5158 127
= 17 5296
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
imp 5295 5301
imp 5302 89
imp 5303 89
imp 5150 5304
imp 5305 89
imp 5306 89
imp 258 5307
imp 5308 89
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
all 5313
imp 5314 89
imp 5315 1152
imp 5316 89
imp 5317 89
imp 5291 5318
imp 5319 89
imp 5320 89
imp 5254 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 5326 89
all 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 5252 5335
imp 5336 89
imp 5247 5337
imp 5338 89
imp 1251 5339
imp 1146 5340
imp 4787 5341
imp 2690 5342
imp 4763 5343
all 5344
all 5345
all 5346
all 5347
= 1177 1048
+ 2433 1
= 5350 590
imp 5351 89
all 5352
imp 5353 89
imp 5354 1028
= 1030 2037
imp 5356 89
all 5357
imp 5358 89
= 1035 2655
v n22
s 5361
= 169 5362
imp 5363 89
all 5364
imp 5365 89
imp 5366 297
all 5367
all 5368
s 5143
* 5370 5
s 5371
= 1046 5372
imp 5373 89
all 5374
imp 5375 89
* 1 5372
+ 5377 446
= 17 5378
imp 5379 89
all 5380
imp 5381 89
imp 5382 89
imp 5376 5383
imp 5384 89
imp 5385 89
imp 5369 5386
imp 5387 89
imp 5388 89
imp 258 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 5397 1155
imp 5398 89
imp 5399 89
imp 5360 5400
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
imp 5411 89
all 5412
imp 5413 89
imp 5359 5414
imp 5415 89
imp 5355 5416
imp 5417 89
imp 1251 5418
imp 1146 5419
imp 1249 5420
imp 4927 5421
imp 5349 5422
all 5423
all 5424
all 5425
all 5426
all 5427
spec 1444 1022 2815
spec 5428 848 5429
spec 5348 1696 5430
spec 5241 638 5431
spec 5127 4601 5432
spec 4988 1120 5433
spec 4823 4598 5434
= 4696 1
+ 848 446
s 5437
+ 1022 590
s 5439
= 5440 193
refl 5438
law 5442
subst 5441 5437 597 2815 5443
+ 446 590
+ 51 5445
+ 51 5446
= 1 5440
= 5440 1
+ 5446 51
+ 590 597
+ 51 5451
+ 5452 51
= 5453 1
+ 5445 51
+ 51 5455
+ 5451 51
+ 51 5457
= 5458 313
= 5457 1
+ 51 590
+ 446 5461
+ 590 313
+ 51 1030
= 5463 5464
+ 597 8
+ 5 2515
= 5466 5467
all 5468
spec 34 446 2815
spec 5469 51 5470
spec 5465 590 5471
+ 590 51
+ 446 5473
+ 597 51
+ 590 5475
= 5476 1030
+ 1 597
= 2515 5478
spec 15 590 2815
spec 5479 51 5480
refl 5474
law 5482
subst 5477 5473 5461 5481 5483
+ 5451 1
+ 590 2515
= 5485 5486
+ 597 5
+ 5488 1
= 5489 5466
all 5490
spec 23 446 2815
spec 5491 590 5492
spec 5487 51 5493
subst 5460 5474 5462 5484 5494
subst 5460 5462 5446 5472 5495
refl 5456
law 5497
subst 5459 5455 5446 5496 5498
+ 5452 1
+ 51 5485
= 5500 5501
+ 51 5
+ 5503 1
+ 51 8
= 5504 5505
all 5506
spec 23 51 2815
spec 5507 5445 5508
spec 5502 51 5509
subst 5454 5456 5447 5499 5510
s 5446
= 1 5453
+ 5446 0
s 5514
+ 5452 0
s 5516
= 5517 193
add0 5446
law 5519
refl 5515
law 5521
subst 5518 5514 5446 5520 5522
addS 5446 0
law 5524
subst 5454 5515 5512 5523 5525
refl 5450
law 5527
subst 5513 5450 5512 5526 5528
= 5439 1
+ 5461 446
+ 51 597
+ 5532 590
= 5533 1
+ 51 3390
+ 51 4534
= 5536 313
spec 5479 446 5480
refl 5535
law 5539
subst 5537 3390 5445 5538 5540
+ 5532 1
+ 51 2515
= 5542 5543
spec 5507 590 5508
spec 5544 446 5545
subst 5534 5535 5446 5541 5546
+ 1 590
= 5439 5548
= 1022 1
= 1 5475
= 5475 1
+ 590 0
s 5553
+ 597 0
s 5555
= 5556 193
add0 590
law 5558
refl 5554
law 5560
subst 5557 5553 590 5559 5561
addS 590 0
law 5563
subst 5552 5554 848 5562 5564
refl 5473
law 5566
subst 5551 5473 848 5565 5567
subst 5550 5473 5461 5481 5568
refl 5437
law 5570
subst 5549 848 5461 5569 5571
subst 5530 5531 5446 5547 5572
subst 5441 5437 5446 5573 5443
subst 5449 5512 5450 5529 5574
subst 5449 5450 5447 5511 5575
subst 5448 5438 5447 5576 5443
+ 51 446
+ 5461 5578
+ 5532 5461
= 5580 1
+ 590 5578
+ 51 5582
+ 597 5461
+ 51 5584
= 5585 313
= 5584 1
+ 597 313
= 5588 5543
+ 765 8
+ 765 1
+ 5 5591
= 5590 5592
all 5593
spec 34 590 2815
spec 5594 51 5595
spec 5589 446 5596
subst 5587 5535 5446 5541 5597
refl 5583
law 5599
subst 5586 5582 5446 5598 5600
spec 5544 5578 5545
subst 5581 5583 5447 5601 5602
+ 5461 638
+ 5532 848
= 5605 5542
= 848 1
= 1030 5548
spec 15 446 2815
spec 5608 51 5609
= 1 5473
= 5473 1
= 5554 193
add0 446
law 5614
refl 2972
law 5616
subst 5613 2971 446 5615 5617
addS 446 0
law 5619
subst 5612 2972 638 5618 5620
refl 2887
law 5622
subst 5611 2887 638 5621 5623
subst 5607 2887 5578 5610 5624
refl 5604
law 5626
subst 5606 638 5578 5625 5627
+ 1 848
= 4696 5629
refl 4694
law 5631
subst 5630 848 5461 5569 5632
subst 5436 5604 5579 5628 5633
subst 5436 5579 5447 5603 5634
subst 5436 5447 5438 5577 5635
subst 5436 5438 1022 5444 5636
mp 4695 5435 5637
= 740 1468
imp 5639 89
all 5640
imp 5641 89
+ 1473 112
= 17 5643
imp 5644 89
all 5645
imp 5646 89
imp 5647 89
imp 5642 5648
imp 5649 89
imp 5650 89
imp 1465 5651
imp 5652 89
imp 5653 89
imp 258 5654
imp 5655 89
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
all 5660
imp 5661 89
* 1466 112
s 5663
+ 5664 1
= 5665 1629
imp 5666 89
all 5667
imp 5668 89
+ 1634 5663
= 17 5670
imp 5671 89
all 5672
imp 5673 89
imp 5674 89
imp 5669 5675
imp 5676 89
imp 5677 89
imp 1626 5678
imp 5679 89
imp 5680 89
imp 258 5681
imp 5682 89
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
all 5687
imp 5688 89
imp 5662 5689
spec 888 597 2815
spec 5690 17 5691
mp 1348 5692 2815
mp 4693 5638 5693
= 740 1323
imp 5695 89
all 5696
imp 5697 89
+ 1328 112
= 17 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5698 5704
imp 5705 89
imp 5706 89
imp 1320 5707
imp 5708 89
imp 5709 89
imp 258 5710
imp 5711 89
imp 5712 89
all 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
* 1321 112
s 5719
+ 5720 1
= 5721 1562
imp 5722 89
all 5723
imp 5724 89
+ 1567 5719
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5725 5731
imp 5732 89
imp 5733 89
imp 1559 5734
imp 5735 89
imp 5736 89
imp 258 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
imp 5718 5745
spec 888 590 2815
spec 5746 5 5747
mp 1372 5748 2815
mp 4666 5694 5749
= 740 1189
imp 5751 89
all 5752
imp 5753 89
+ 1194 112
= 17 5755
imp 5756 89
all 5757
imp 5758 89
imp 5759 89
imp 5754 5760
imp 5761 89
imp 5762 89
imp 1186 5763
imp 5764 89
imp 5765 89
imp 258 5766
imp 5767 89
imp 5768 89
all 5769
imp 5770 89
imp 5771 89
all 5772
imp 5773 89
* 1187 112
s 5775
+ 5776 1
= 5777 1867
imp 5778 89
all 5779
imp 5780 89
+ 1872 5775
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
imp 5789 89
imp 1864 5790
imp 5791 89
imp 5792 89
imp 258 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5774 5801
spec 888 446 2815
spec 5802 1 5803
mp 4502 5804 2815
mp 4639 5750 5805
* 4601 1120
* 5807 1655
= 5808 1
* 5 4598
* 5810 127
* 848 5811
* 1120 1
* 5813 112
* 638 5814
+ 5812 5815
* 17 1120
* 5817 446
* 1022 5818
* 4601 5
* 5820 127
* 848 5821
+ 5819 5822
= 5823 1
* 848 17
* 638 17
+ 5825 5826
* 1022 112
* 848 112
+ 5828 5829
* 193 112
= 5830 5831
= 1 765
= 1 5439
subst 5834 5437 597 2815 5571
refl 597
law 5836
subst 5833 597 5437 5835 5837
= 5830 1
* 17 446
* 17 590
+ 5840 5841
+ 17 5842
+ 17 5843
* 5438 17
* 5440 112
= 1 5846
= 5846 1
* 5447 17
+ 51 5452
* 5850 112
= 5851 1
* 51 17
* 5446 17
+ 5853 5854
* 51 112
* 5452 112
+ 5856 5857
= 5858 1
+ 17 5854
+ 112 5857
= 5861 113
= 5857 1
* 5445 17
+ 5853 5864
* 5451 112
+ 5856 5866
= 5867 1
+ 17 5864
+ 112 5866
= 5870 113
= 5866 1
* 446 17
* 590 17
+ 5873 5874
* 590 112
* 597 112
+ 5876 5877
= 5878 1
+ 5840 5874
* 112 590
+ 5881 5877
+ 5881 1
= 5882 5883
* 597 1
* 1 597
= 5885 5886
spec 66 590 2815
spec 5887 17 5888
refl 5880
law 5890
subst 5884 5874 5841 5889 5891
+ 1 5877
= 5878 5893
* 590 1
* 1 590
= 5895 5896
spec 66 446 2815
spec 5897 17 5898
refl 5875
law 5900
subst 5894 5873 5840 5899 5901
subst 5879 5880 5842 5892 5902
* 5451 1
+ 5895 5885
= 5904 5905
* 5488 1
+ 5885 59
= 5907 5908
all 5909
spec 80 446 2815
spec 5910 590 5911
spec 5906 17 5912
subst 5872 5875 5842 5903 5913
refl 5869
law 5915
subst 5871 5864 5842 5914 5916
+ 1 5866
= 5867 5918
spec 56 17 2815
refl 5865
law 5921
subst 5919 5853 17 5920 5922
subst 5868 5869 5843 5917 5923
* 5452 1
+ 55 5904
= 5925 5926
* 5503 1
+ 55 59
= 5928 5929
all 5930
spec 80 51 2815
spec 5931 5445 5932
spec 5927 17 5933
subst 5863 5865 5843 5924 5934
refl 5860
law 5936
subst 5862 5854 5843 5935 5937
+ 1 5857
= 5858 5939
refl 5855
law 5941
subst 5940 5853 17 5920 5942
subst 5859 5860 5844 5938 5943
* 5850 1
+ 55 5925
= 5945 5946
spec 5931 5446 5932
spec 5947 17 5948
subst 5852 5855 5844 5944 5949
* 1 112
= 5846 5951
refl 5845
law 5953
subst 5952 5438 5447 5576 5954
subst 5848 5849 5844 5950 5955
subst 5847 5845 5844 5956 5954
+ 17 5841
+ 17 5840
+ 5958 5959
* 112 597
+ 112 5961
+ 112 5881
+ 5962 5963
= 5964 1
+ 5841 5959
+ 17 5966
+ 5961 5963
+ 112 5968
= 5969 113
= 5968 1
+ 5841 5840
+ 17 5972
+ 5961 5881
+ 112 5974
= 5975 113
+ 5961 1
+ 1 5961
= 5977 5978
spec 15 5841 2815
spec 5979 5840 5980
refl 5973
law 5982
subst 5976 5972 5842 5981 5983
+ 5961 113
+ 112 5977
= 5985 5986
* 127 765
+ 5988 8
+ 5988 1
+ 5 5990
= 5989 5991
all 5992
spec 34 5841 2815
spec 5993 17 5994
spec 5987 5840 5995
subst 5971 5973 5843 5984 5996
refl 5967
law 5998
subst 5970 5966 5843 5997 5999
+ 5962 1
= 6001 5986
+ 127 5
+ 6003 1
+ 127 8
= 6004 6005
all 6006
spec 23 17 2815
spec 6007 5841 6008
spec 6002 5959 6009
subst 5965 5967 5844 6000 6010
+ 5958 5826
+ 5962 5829
= 6013 6001
= 5829 1
* 5578 17
* 5461 112
= 6017 1
+ 5853 5873
+ 5856 5876
= 6020 1
+ 17 5873
+ 112 5876
= 6023 113
refl 6022
law 6025
subst 6024 5873 5840 5899 6026
+ 1 5876
= 6020 6028
refl 6019
law 6030
subst 6029 5853 17 5920 6031
subst 6021 6022 5959 6027 6032
* 5461 1
+ 55 5895
= 6034 6035
spec 5931 446 5932
spec 6036 17 6037
subst 6018 6019 5959 6033 6038
= 5829 5951
refl 5826
law 6041
subst 6040 638 5578 5625 6042
subst 6015 6016 5959 6039 6043
refl 6012
law 6045
subst 6014 5826 5959 6044 6046
+ 1 5829
= 5830 6048
= 5828 1
* 5461 17
* 5532 112
= 6052 1
+ 5853 5874
+ 5856 5877
= 6055 1
+ 17 5874
+ 112 5877
= 6058 113
refl 6057
law 6060
subst 6059 5874 5841 5889 6061
= 6055 5893
refl 6054
law 6064
subst 6063 5853 17 5920 6065
subst 6056 6057 5958 6062 6066
* 5532 1
+ 55 5885
= 6068 6069
spec 5931 590 5932
spec 6070 17 6071
subst 6053 6054 5958 6067 6072
= 5828 5951
refl 5825
law 6075
subst 6074 848 5461 5569 6076
subst 6050 6051 5958 6073 6077
refl 5827
law 6079
subst 6049 5825 5958 6078 6080
subst 5839 6012 5960 6047 6081
subst 5839 5960 5844 6011 6082
subst 5839 5844 5845 5957 6083
subst 5832 5437 597 5838 6084
* 1022 1
+ 6086 5822
= 6087 5830
= 1 5818
+ 590 638
= 6090 597
imp 2513 1028
imp 2555 4374
imp 6093 89
imp 6094 89
imp 2521 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 6103 89
all 6104
imp 6105 89
imp 6106 89
all 6107
imp 6108 89
imp 2519 6109
imp 6110 89
imp 6092 6111
imp 6112 89
= 2712 765
imp 6114 89
all 6115
imp 6116 89
= 446 0
imp 6117 6118
= 5591 798
imp 6120 89
all 6121
imp 6122 89
+ 1179 112
= 6124 1084
= 637 2530
imp 6126 89
all 6127
imp 6128 89
+ 2535 127
= 17 6130
imp 6131 89
all 6132
imp 6133 89
imp 6134 89
imp 6129 6135
imp 6136 89
imp 6137 89
imp 2528 6138
imp 6139 89
imp 6140 89
imp 258 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
* 59 798
= 6150 17
imp 6151 89
imp 1146 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 89
imp 2756 6158
imp 6159 89
imp 6160 89
imp 6125 6161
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
imp 6172 89
all 6173
imp 6174 89
imp 6123 6175
imp 6176 89
imp 6119 6177
imp 6178 89
+ 597 848
= 6180 765
= 2127 1468
imp 6182 89
all 6183
imp 6184 89
+ 1473 590
= 17 6186
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
imp 6185 6191
imp 6192 89
imp 6193 89
imp 1465 6194
imp 6195 89
imp 6196 89
imp 258 6197
imp 6198 89
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
all 6203
imp 6204 89
* 70 446
= 6206 112
imp 4748 6207
imp 1348 6208
imp 6205 6209
imp 6181 6210
imp 6179 6211
= 5022 798
imp 6213 89
all 6214
imp 6215 89
= 590 0
imp 6216 6217
+ 798 1
= 6219 1036
imp 6220 89
all 6221
imp 6222 89
+ 1084 112
= 6224 1047
= 169 4891
imp 6226 89
all 6227
imp 6228 89
imp 6229 297
all 6230
all 6231
* 2425 5
s 6233
= 1046 6234
imp 6235 89
all 6236
imp 6237 89
* 1 6234
+ 6239 446
= 17 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6238 6245
imp 6246 89
imp 6247 89
imp 6232 6248
imp 6249 89
imp 6250 89
imp 258 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
= 637 2731
imp 6260 89
all 6261
imp 6262 89
+ 2736 127
= 17 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
imp 6271 89
imp 2729 6272
imp 6273 89
imp 6274 89
imp 258 6275
imp 6276 89
imp 6277 89
all 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
* 59 1036
= 6284 17
imp 6285 89
imp 1146 6286
imp 6287 89
imp 6288 89
imp 6283 6289
imp 6290 89
imp 6291 89
imp 6259 6292
imp 6293 89
imp 6294 89
imp 6225 6295
imp 6296 89
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 89
all 6307
imp 6308 89
imp 6223 6309
imp 6310 89
imp 6218 6311
imp 6312 89
+ 765 1022
= 6314 798
= 1023 1087
imp 6316 89
all 6317
imp 6318 89
+ 1092 597
= 17 6320
imp 6321 89
all 6322
imp 6323 89
imp 6324 89
imp 6319 6325
imp 6326 89
imp 6327 89
imp 1083 6328
imp 6329 89
imp 6330 89
imp 258 6331
imp 6332 89
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
all 6337
imp 6338 89
= 1984 127
imp 4876 6340
imp 2187 6341
imp 6339 6342
imp 6315 6343
imp 6313 6344
all 6345
= 5135 1036
imp 6347 89
all 6348
imp 6349 89
= 597 0
imp 6350 6351
+ 1036 1
= 6353 1179
imp 6354 89
all 6355
imp 6356 89
+ 1047 112
= 6358 1076
= 169 5029
imp 6360 89
all 6361
imp 6362 89
imp 6363 297
all 6364
all 6365
* 2655 5
s 6367
= 1046 6368
imp 6369 89
all 6370
imp 6371 89
* 1 6368
+ 6373 446
= 17 6374
imp 6375 89
all 6376
imp 6377 89
imp 6378 89
imp 6372 6379
imp 6380 89
imp 6381 89
imp 6366 6382
imp 6383 89
imp 6384 89
imp 258 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
= 637 6234
imp 6394 89
all 6395
imp 6396 89
+ 6239 127
= 17 6398
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 6397 6403
imp 6404 89
imp 6405 89
imp 6232 6406
imp 6407 89
imp 6408 89
imp 258 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
* 59 1179
= 6418 17
imp 6419 89
imp 1146 6420
imp 6421 89
imp 6422 89
imp 6417 6423
imp 6424 89
imp 6425 89
imp 6393 6426
imp 6427 89
imp 6428 89
imp 6359 6429
imp 6430 89
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
all 6435
imp 6436 89
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
all 6441
imp 6442 89
imp 6357 6443
imp 6444 89
imp 6352 6445
imp 6446 89
+ 798 1222
= 6448 1036
imp 5014 2098
imp 1112 6450
imp 1075 6451
imp 6449 6452
imp 6447 6453
all 6454
all 6455
= 5248 1179
imp 6457 89
all 6458
imp 6459 89
= 765 0
imp 6460 6461
+ 1179 1
= 6463 1084
imp 6464 89
all 6465
imp 6466 89
+ 1076 112
= 6468 1038
= 169 5142
imp 6470 89
all 6471
imp 6472 89
imp 6473 297
all 6474
all 6475
* 4892 5
s 6477
= 1046 6478
imp 6479 89
all 6480
imp 6481 89
* 1 6478
+ 6483 446
= 17 6484
imp 6485 89
all 6486
imp 6487 89
imp 6488 89
imp 6482 6489
imp 6490 89
imp 6491 89
imp 6476 6492
imp 6493 89
imp 6494 89
imp 258 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
= 637 6368
imp 6504 89
all 6505
imp 6506 89
+ 6373 127
= 17 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6507 6513
imp 6514 89
imp 6515 89
imp 6366 6516
imp 6517 89
imp 6518 89
imp 258 6519
imp 6520 89
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
all 6525
imp 6526 89
* 59 1084
= 6528 17
imp 6529 89
imp 1146 6530
imp 6531 89
imp 6532 89
imp 6527 6533
imp 6534 89
imp 6535 89
imp 6503 6536
imp 6537 89
imp 6538 89
imp 6469 6539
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
imp 6467 6553
imp 6554 89
imp 6462 6555
imp 6556 89
imp 1146 1148
imp 2579 6558
imp 2555 6559
imp 2521 6560
imp 6557 6561
all 6562
all 6563
all 6564
+ 1048 1
= 6566 1084
imp 6567 89
all 6568
imp 6569 89
imp 6570 1028
+ 1084 1
= 6572 1047
imp 6573 89
all 6574
imp 6575 89
+ 1038 112
= 6577 2424
= 169 5255
imp 6579 89
all 6580
imp 6581 89
imp 6582 297
all 6583
all 6584
* 5030 5
s 6586
= 1046 6587
imp 6588 89
all 6589
imp 6590 89
* 1 6587
+ 6592 446
= 17 6593
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
imp 6591 6598
imp 6599 89
imp 6600 89
imp 6585 6601
imp 6602 89
imp 6603 89
imp 258 6604
imp 6605 89
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
= 637 6478
imp 6613 89
all 6614
imp 6615 89
+ 6483 127
= 17 6617
imp 6618 89
all 6619
imp 6620 89
imp 6621 89
imp 6616 6622
imp 6623 89
imp 6624 89
imp 6476 6625
imp 6626 89
imp 6627 89
imp 258 6628
imp 6629 89
imp 6630 89
all 6631
imp 6632 89
imp 6633 89
all 6634
imp 6635 89
imp 6636 1152
imp 6637 89
imp 6638 89
imp 6612 6639
imp 6640 89
imp 6641 89
imp 6578 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6576 6656
imp 6657 89
imp 6571 6658
imp 6659 89
imp 6149 1252
imp 2756 6661
imp 6125 6662
imp 6660 6663
all 6664
all 6665
all 6666
all 6667
+ 2037 1
= 6669 590
imp 6670 89
all 6671
imp 6672 89
imp 6673 1028
= 1030 1076
imp 6675 89
all 6676
imp 6677 89
= 1035 2654
= 169 5361
imp 6680 89
all 6681
imp 6682 89
imp 6683 297
all 6684
all 6685
* 5143 5
s 6687
= 1046 6688
imp 6689 89
all 6690
imp 6691 89
* 1 6688
+ 6693 446
= 17 6694
imp 6695 89
all 6696
imp 6697 89
imp 6698 89
imp 6692 6699
imp 6700 89
imp 6701 89
imp 6686 6702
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
imp 6713 1155
imp 6714 89
imp 6715 89
imp 6679 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 6721 89
all 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
all 6728
imp 6729 89
imp 6678 6730
imp 6731 89
imp 6674 6732
imp 6733 89
= 1177 1047
imp 6259 1253
imp 6735 6736
imp 6734 6737
all 6738
all 6739
all 6740
all 6741
all 6742
spec 1262 597 2815
spec 6743 590 6744
spec 6668 127 6745
spec 6565 638 6746
spec 6456 17 6747
spec 6346 5 6748
spec 6212 4598 6749
mp 6113 6750 2815
= 6180 1
subst 5834 5437 5446 5573 5571
= 6180 2515
refl 6090
law 6755
subst 6754 638 5578 5625 6756
subst 6752 5582 5446 5598 6757
subst 6752 5446 5437 6753 6758
subst 6752 5437 597 2815 6759
mp 6091 6751 6760
mp 1348 6761 2815
mp 1372 6762 2815
mp 4639 6763 5805
refl 5811
law 6765
subst 6089 5811 17 6764 6766
* 848 1
+ 5828 6768
= 6769 5830
= 1 5821
= 5437 597
imp 2607 2029
imp 2484 2102
imp 6774 89
imp 6775 89
imp 2555 6776
imp 6777 89
imp 6778 89
imp 2613 6779
imp 6780 89
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
all 6791
imp 6792 89
imp 2612 6793
imp 6794 89
imp 6773 6795
imp 6796 89
= 2712 1222
imp 6798 89
all 6799
imp 6800 89
imp 6801 1028
= 2509 798
imp 6803 89
all 6804
imp 6805 89
= 4762 1084
imp 4787 1152
imp 6808 89
imp 6809 89
imp 2756 6810
imp 6811 89
imp 6812 89
imp 6807 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6806 6827
imp 6828 89
imp 6802 6829
imp 6830 89
= 5439 765
* 4749 127
= 6833 112
imp 5774 6834
imp 4693 6835
imp 6205 6836
imp 6832 6837
imp 6831 6838
= 5022 1187
imp 6840 89
all 6841
imp 6842 89
imp 6843 6118
= 2712 1036
imp 6845 89
all 6846
imp 6847 89
= 4889 1047
imp 4951 6155
imp 6850 89
imp 6851 89
imp 6259 6852
imp 6853 89
imp 6854 89
imp 6849 6855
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
imp 6866 89
all 6867
imp 6868 89
imp 6848 6869
imp 6870 89
imp 6844 6871
imp 6872 89
+ 1222 597
= 6874 798
= 1373 127
imp 5718 6876
imp 2096 6877
imp 6339 6878
imp 6875 6879
imp 6873 6880
all 6881
= 5135 1321
imp 6883 89
all 6884
imp 6885 89
imp 6886 6217
= 5022 1179
imp 6888 89
all 6889
imp 6890 89
= 5027 1076
imp 5089 6289
imp 6893 89
imp 6894 89
imp 6393 6895
imp 6896 89
imp 6897 89
imp 6892 6898
imp 6899 89
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6891 6912
imp 6913 89
imp 6887 6914
imp 6915 89
+ 1187 765
= 6917 1036
imp 5662 1985
imp 2322 6919
imp 1075 6920
imp 6918 6921
imp 6916 6922
all 6923
all 6924
= 5248 1466
imp 6926 89
all 6927
imp 6928 89
imp 6929 6351
= 5135 1084
imp 6931 89
all 6932
imp 6933 89
= 5140 1038
imp 5202 6423
imp 6936 89
imp 6937 89
imp 6503 6938
imp 6939 89
imp 6940 89
imp 6935 6941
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
imp 6952 89
all 6953
imp 6954 89
imp 6934 6955
imp 6956 89
imp 6930 6957
imp 6958 89
imp 1146 2098
imp 2484 6960
imp 2555 6961
imp 2613 6962
imp 6959 6963
all 6964
all 6965
all 6966
= 6566 1085
imp 6968 89
all 6969
imp 6970 89
imp 6971 1028
= 5248 1047
imp 6973 89
all 6974
imp 6975 89
= 5253 2424
imp 6612 5318
imp 6978 89
imp 6979 89
imp 6977 6980
imp 6981 89
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
all 6989
imp 6990 89
imp 6991 89
all 6992
imp 6993 89
imp 6976 6994
imp 6995 89
imp 6972 6996
imp 6997 89
imp 4787 1252
imp 2756 6999
imp 6807 7000
imp 6998 7001
all 7002
all 7003
all 7004
all 7005
spec 6743 848 6744
spec 7006 112 7007
spec 6967 446 7008
spec 6925 17 7009
spec 6882 1120 7010
spec 6839 1 7011
mp 6797 7012 2815
mp 6772 7013 2815
mp 1348 7014 2815
mp 4666 7015 5749
mp 4502 7016 2815
refl 5814
law 7018
subst 6771 5814 17 7017 7019
subst 6770 17 5814 7020 6080
subst 6088 17 5811 6767 7021
subst 5824 5827 4601 6085 7022
* 5 112
* 1 7024
* 112 446
* 5 7026
* 1 7027
* 446 590
* 112 7029
* 5 7030
* 1 7031
* 5 5881
* 1 7033
* 5 127
* 1 7035
* 127 446
* 5 7037
* 1 7038
* 127 7029
* 5 7040
* 1 7041
* 127 590
* 5 7043
* 1 7044
+ 7042 7045
+ 7039 7046
+ 7036 7047
+ 7034 7048
+ 7032 7049
+ 7028 7050
+ 7025 7051
= 1 5823
+ 7032 7034
+ 7028 7054
+ 7025 7055
+ 7048 7056
* 5 5840
* 17 7029
* 5 7059
* 590 597
* 446 7061
* 17 7062
* 5 7063
* 446 597
* 17 7065
* 5 7066
+ 7064 7067
+ 7060 7068
+ 7058 7069
* 17 127
* 5 7071
* 17 7043
* 5 7073
* 127 7061
* 17 7075
* 5 7076
* 127 597
* 17 7078
* 5 7079
+ 7077 7080
+ 7074 7081
+ 7072 7082
+ 7070 7083
= 7084 1
+ 7034 7047
+ 7032 7086
+ 7028 7087
+ 7025 7088
+ 7036 7089
+ 7080 7069
+ 7077 7091
+ 7074 7092
+ 7072 7093
+ 7058 7094
= 7095 1
+ 7036 7088
+ 7025 7097
+ 7058 7093
+ 7072 7099
+ 7072 1
= 7100 7101
= 7099 1
+ 7036 7087
+ 7028 7104
+ 7058 7092
+ 7074 7106
+ 7074 1
= 7107 7108
= 7106 1
+ 7036 7086
+ 7032 7111
+ 7058 7091
+ 7077 7113
+ 7077 1
= 7114 7115
+ 7080 1
+ 7058 7117
+ 7058 1
+ 7080 7119
= 7118 7120
* 17 5881
+ 7122 8
+ 7122 1
+ 5 7124
= 7123 7125
all 7126
spec 34 7036 2815
spec 7127 7034 7128
spec 7121 7047 7129
refl 7112
law 7131
subst 7116 7111 7049 7130 7132
+ 7058 7115
+ 7077 7119
= 7134 7135
spec 7127 7032 7128
spec 7136 7086 7137
subst 7110 7112 7050 7133 7138
refl 7105
law 7140
subst 7109 7104 7050 7139 7141
+ 7058 7108
+ 7074 7119
= 7143 7144
spec 7127 7028 7128
spec 7145 7087 7146
subst 7103 7105 7051 7142 7147
refl 7098
law 7149
subst 7102 7097 7051 7148 7150
+ 7058 7101
+ 7072 7119
= 7152 7153
spec 7127 7025 7128
spec 7154 7088 7155
subst 7096 7098 7052 7151 7156
+ 7047 7056
+ 7036 7158
+ 7069 7083
+ 7058 7160
= 7161 7119
= 7160 1
+ 7034 7046
+ 7032 7164
+ 7028 7165
+ 7025 7166
+ 7039 7167
+ 7080 7068
+ 7077 7169
+ 7074 7170
+ 7072 7171
+ 7060 7172
= 7173 1
+ 7039 7166
+ 7025 7175
+ 7060 7171
+ 7072 7177
= 7178 7101
= 7177 1
+ 7039 7165
+ 7028 7181
+ 7060 7170
+ 7074 7183
= 7184 7108
= 7183 1
+ 7039 7164
+ 7032 7187
+ 7060 7169
+ 7077 7189
= 7190 7115
+ 7060 7117
+ 7060 1
+ 7080 7193
= 7192 7194
* 112 7061
* 17 7196
+ 7197 8
+ 7197 1
+ 5 7199
= 7198 7200
all 7201
spec 34 7039 2815
spec 7202 7034 7203
spec 7195 7046 7204
refl 7188
law 7206
subst 7191 7187 7086 7205 7207
+ 7060 7115
+ 7077 7193
= 7209 7210
spec 7202 7032 7203
spec 7211 7164 7212
subst 7186 7188 7087 7208 7213
refl 7182
law 7215
subst 7185 7181 7087 7214 7216
+ 7060 7108
+ 7074 7193
= 7218 7219
spec 7202 7028 7203
spec 7220 7165 7221
subst 7180 7182 7088 7217 7222
refl 7176
law 7224
subst 7179 7175 7088 7223 7225
+ 7060 7101
+ 7072 7193
= 7227 7228
spec 7202 7025 7203
spec 7229 7166 7230
subst 7174 7176 7089 7226 7231
+ 7046 7056
+ 7039 7233
+ 7068 7083
+ 7060 7235
= 7236 7193
= 7235 1
+ 7034 7045
+ 7032 7239
+ 7028 7240
+ 7025 7241
+ 7042 7242
+ 7080 7067
+ 7077 7244
+ 7074 7245
+ 7072 7246
+ 7064 7247
= 7248 1
+ 7042 7241
+ 7025 7250
+ 7064 7246
+ 7072 7252
= 7253 7101
= 7252 1
+ 7042 7240
+ 7028 7256
+ 7064 7245
+ 7074 7258
= 7259 7108
= 7258 1
+ 7042 7239
+ 7032 7262
+ 7064 7244
+ 7077 7264
= 7265 7115
+ 7064 7117
+ 7064 1
+ 7080 7268
= 7267 7269
* 597 765
* 590 7271
* 112 7272
* 17 7273
+ 7274 8
+ 7274 1
+ 5 7276
= 7275 7277
all 7278
spec 34 7042 2815
spec 7279 7034 7280
spec 7270 7045 7281
refl 7263
law 7283
subst 7266 7262 7164 7282 7284
+ 7064 7115
+ 7077 7268
= 7286 7287
spec 7279 7032 7280
spec 7288 7239 7289
subst 7261 7263 7165 7285 7290
refl 7257
law 7292
subst 7260 7256 7165 7291 7293
+ 7064 7108
+ 7074 7268
= 7295 7296
spec 7279 7028 7280
spec 7297 7240 7298
subst 7255 7257 7166 7294 7299
refl 7251
law 7301
subst 7254 7250 7166 7300 7302
+ 7064 7101
+ 7072 7268
= 7304 7305
spec 7279 7025 7280
spec 7306 7241 7307
subst 7249 7251 7167 7303 7308
+ 7045 7056
+ 7042 7310
+ 7067 7083
+ 7064 7312
= 7313 7268
= 7312 1
+ 7045 7055
+ 7025 7316
+ 7067 7082
+ 7072 7318
= 7319 7101
= 7318 1
+ 7045 7054
+ 7028 7322
+ 7067 7081
+ 7074 7324
= 7325 7108
= 7324 1
+ 7045 7034
+ 7032 7328
+ 7067 7080
+ 7077 7330
= 7331 7115
+ 7067 1
+ 1 7067
= 7333 7334
spec 15 7045 2815
spec 7335 7034 7336
refl 7329
law 7338
subst 7332 7328 7239 7337 7339
+ 7067 7115
+ 7077 7333
= 7341 7342
* 590 765
* 112 7344
* 17 7345
+ 7346 8
+ 7346 1
+ 5 7348
= 7347 7349
all 7350
spec 34 7045 2815
spec 7351 7032 7352
spec 7343 7034 7353
subst 7327 7329 7240 7340 7354
refl 7323
law 7356
subst 7326 7322 7240 7355 7357
+ 7067 7108
+ 7074 7333
= 7359 7360
spec 7351 7028 7352
spec 7361 7054 7362
subst 7321 7323 7241 7358 7363
refl 7317
law 7365
subst 7320 7316 7241 7364 7366
+ 7067 7101
+ 7072 7333
= 7368 7369
spec 7351 7025 7352
spec 7370 7055 7371
subst 7315 7317 7242 7367 7372
refl 7311
law 7374
subst 7314 7310 7242 7373 7375
+ 7068 1
+ 7064 7333
= 7377 7378
+ 7274 5
+ 7380 1
= 7381 7275
all 7382
spec 23 7042 2815
spec 7383 7045 7384
spec 7379 7056 7385
subst 7238 7311 7243 7376 7386
subst 7238 7243 7167 7309 7387
refl 7234
law 7389
subst 7237 7233 7167 7388 7390
+ 7069 1
+ 7060 7377
= 7392 7393
+ 7197 5
+ 7395 1
= 7396 7198
all 7397
spec 23 7039 2815
spec 7398 7046 7399
spec 7394 7056 7400
subst 7163 7234 7168 7391 7401
subst 7163 7168 7089 7232 7402
refl 7159
law 7404
subst 7162 7158 7089 7403 7405
+ 7070 1
+ 7058 7392
= 7407 7408
+ 7122 5
+ 7410 1
= 7411 7123
all 7412
spec 23 7036 2815
spec 7413 7047 7414
spec 7409 7056 7415
subst 7085 7159 7090 7406 7416
subst 7085 7090 7052 7157 7417
+ 7048 5815
+ 7070 5822
= 7420 7407
= 5822 1
+ 7025 7034
* 5578 7423
+ 7072 7080
* 5461 7425
= 7426 1
+ 7028 7032
+ 7423 7428
+ 7074 7077
+ 7425 7430
= 7431 1
+ 7034 7428
+ 7025 7433
+ 7080 7430
+ 7072 7435
= 7436 7101
= 7435 1
+ 7034 7032
+ 7028 7439
+ 7080 7077
+ 7074 7441
= 7442 7108
+ 1 7080
= 7117 7444
spec 15 7034 2815
spec 7445 7032 7446
refl 7440
law 7448
subst 7443 7439 7054 7447 7449
+ 7080 7108
+ 7074 7117
= 7451 7452
* 446 765
* 112 7454
* 17 7455
+ 7456 8
+ 7456 1
+ 5 7458
= 7457 7459
all 7460
spec 34 7034 2815
spec 7461 7028 7462
spec 7453 7032 7463
subst 7438 7440 7055 7450 7464
refl 7434
law 7466
subst 7437 7433 7055 7465 7467
+ 7425 1
+ 7072 7117
= 7469 7470
* 17 7026
+ 7472 5
+ 7473 1
+ 7472 8
= 7474 7475
all 7476
spec 23 7025 2815
spec 7477 7034 7478
spec 7471 7428 7479
subst 7432 7434 7056 7468 7480
* 51 7423
* 446 7423
+ 7482 7483
* 51 7425
* 590 7425
+ 7485 7486
= 7487 1
+ 7423 7483
+ 7425 7486
= 7490 7469
= 7486 1
* 446 7025
* 446 7034
+ 7493 7494
* 590 7072
* 590 7080
+ 7496 7497
= 7498 1
+ 7028 7494
+ 7074 7497
= 7501 7108
= 7497 1
* 446 7033
* 1 7504
* 590 7079
* 5 7506
= 7507 59
= 7506 1
* 446 5881
* 5 7510
* 590 7078
* 17 7512
= 7513 70
= 7512 1
* 7026 590
* 7043 1
* 127 5895
= 7517 7518
* 446 5
* 7520 1
* 446 59
= 7521 7522
all 7523
spec 86 112 2815
spec 7524 446 7525
spec 7519 590 7526
* 446 112
* 7528 590
* 590 127
* 7530 597
= 7531 5886
spec 5897 112 5898
refl 7529
law 7534
subst 7532 7528 7026 7533 7535
= 1 7531
* 7530 1
* 127 1
* 590 7539
= 7538 7540
* 597 5
* 7542 1
* 597 59
= 7543 7544
all 7545
spec 86 446 2815
spec 7546 112 7547
spec 7541 590 7548
subst 7537 7529 7510 7549 7535
subst 7515 7529 7516 7536 7550
subst 7515 7516 7030 7527 7551
refl 7511
law 7553
subst 7514 7510 7030 7552 7554
* 5 446
* 7556 5881
* 5841 1
* 17 5895
= 7558 7559
* 148 1
* 112 59
= 7561 7562
all 7563
spec 86 5 2815
spec 7564 446 7565
spec 7560 5881 7566
* 7520 5881
* 5874 7078
* 1 7078
= 7569 7570
spec 5897 5 5898
refl 7568
law 7573
subst 7571 7520 7556 7572 7574
= 1 7569
* 5874 1
* 590 70
= 7577 7578
spec 7546 5 7547
spec 7579 5881 7580
subst 7576 7568 7504 7581 7574
subst 7509 7568 7557 7575 7582
subst 7509 7557 7511 7567 7583
subst 7509 7511 7031 7555 7584
refl 7505
law 7586
subst 7508 7504 7031 7585 7587
* 1 446
* 7589 7033
* 5 590
* 7591 1
* 5 5895
= 7592 7593
spec 86 1 2815
spec 85 446 7595
spec 7594 7033 7596
* 446 1
* 7598 7033
* 590 5
* 7600 7079
* 1 7079
= 7601 7602
spec 5897 1 5898
refl 7599
law 7605
subst 7603 7598 7589 7604 7606
= 1 7601
* 7600 1
* 590 59
= 7609 7610
spec 7546 1 7547
spec 7611 7033 7612
subst 7608 7599 7494 7613 7606
subst 7503 7599 7590 7607 7614
subst 7503 7590 7505 7597 7615
subst 7503 7505 7032 7588 7616
refl 7500
law 7618
subst 7502 7494 7032 7617 7619
+ 1 7497
= 7498 7621
= 7496 1
* 446 7024
* 1 7624
* 590 7071
* 5 7626
= 7627 59
= 7626 1
* 5 7528
* 17 7530
= 7631 70
refl 7630
law 7633
subst 7632 7528 7026 7533 7634
* 7556 112
spec 7560 112 7566
* 7520 112
* 5874 127
* 1 127
= 7639 7640
refl 7638
law 7642
subst 7641 7520 7556 7572 7643
= 1 7639
spec 7579 112 7580
subst 7645 7638 7624 7646 7643
subst 7629 7638 7636 7644 7647
subst 7629 7636 7630 7637 7648
subst 7629 7630 7027 7635 7649
refl 7625
law 7651
subst 7628 7624 7027 7650 7652
* 7589 7024
spec 7594 7024 7596
* 7598 7024
* 7600 7071
* 1 7071
= 7657 7658
refl 7656
law 7660
subst 7659 7598 7589 7604 7661
= 1 7657
spec 7611 7024 7612
subst 7663 7656 7493 7664 7661
subst 7623 7656 7654 7662 7665
subst 7623 7654 7625 7655 7666
subst 7623 7625 7028 7653 7667
refl 7495
law 7669
subst 7622 7493 7028 7668 7670
subst 7499 7500 7428 7620 7671
* 590 7101
+ 7496 5895
= 7673 7674
* 597 8
+ 7542 5885
= 7676 7677
all 7678
spec 74 446 2815
spec 7679 7025 7680
spec 7675 7034 7681
subst 7492 7495 7428 7672 7682
refl 7489
law 7684
subst 7491 7483 7428 7683 7685
+ 1 7486
= 7487 7687
= 7485 1
* 51 7025
* 51 7034
+ 7690 7691
* 51 7072
* 51 7080
+ 7693 7694
= 7695 1
+ 7025 7691
+ 7072 7694
= 7698 7101
spec 56 7034 2815
refl 7697
law 7701
subst 7699 7691 7034 7700 7702
+ 1 7694
= 7695 7704
spec 56 7025 2815
refl 7692
law 7707
subst 7705 7690 7025 7706 7708
subst 7696 7697 7423 7703 7709
* 51 7101
+ 7693 55
= 7711 7712
* 51 8
+ 244 55
= 7714 7715
all 7716
spec 74 51 2815
spec 7717 7025 7718
spec 7713 7034 7719
subst 7689 7692 7423 7710 7720
refl 7484
law 7722
subst 7688 7482 7423 7721 7723
subst 7488 7489 7429 7686 7724
spec 6036 7423 6037
subst 7427 7484 7429 7725 7726
subst 7427 7429 7056 7481 7727
* 5578 5814
* 5461 5821
= 7730 6034
= 5821 1
* 1 7591
+ 64 7733
* 7734 112
* 5 17
* 17 597
* 5 7737
+ 7736 7738
* 7739 127
= 7740 1
* 64 112
* 7733 112
+ 7742 7743
* 7736 127
* 7738 127
+ 7745 7746
= 7747 1
+ 7025 7743
+ 7072 7746
= 7750 7101
= 7746 1
* 7591 112
* 1 7753
* 7737 127
* 5 7755
= 7756 59
= 7755 1
* 5 5876
* 597 127
* 17 7760
= 7761 70
spec 5887 112 5888
refl 7759
law 7764
subst 7762 5876 5881 7763 7765
* 7737 1
* 17 5885
= 7767 7768
spec 7564 590 7565
spec 7769 112 7770
subst 7758 7759 7033 7766 7771
refl 7754
law 7773
subst 7757 7753 7033 7772 7774
* 7738 1
* 5 7767
= 7776 7777
spec 85 7591 7595
spec 7778 112 7779
subst 7752 7754 7034 7775 7780
refl 7749
law 7782
subst 7751 7743 7034 7781 7783
+ 1 7746
= 7747 7785
* 7736 1
* 5 70
= 7787 7788
spec 85 5 7595
spec 7789 112 7790
refl 7744
law 7792
subst 7786 7742 7025 7791 7793
subst 7748 7749 7423 7784 7794
* 7739 1
+ 7787 7776
= 7796 7797
* 17 112
+ 7799 5
* 7800 1
* 7799 1
+ 7802 59
= 7801 7803
all 7804
spec 80 64 2815
spec 7805 7733 7806
spec 7798 112 7807
subst 7741 7744 7423 7795 7808
= 5821 7640
= 5820 1
+ 5 7591
* 7812 1
+ 17 7737
* 7814 5
= 7815 1
+ 59 7592
* 7737 5
+ 69 7818
= 7819 1
+ 64 7592
+ 7736 7818
+ 7736 1
= 7822 7823
= 7818 1
* 5 5896
* 5 597
* 17 7827
= 7828 1
* 64 590
spec 7789 590 7790
* 69 597
= 7832 5886
* 1 17
= 70 7834
spec 66 5 2815
spec 7835 1 7836
refl 1984
law 7838
subst 7833 59 64 7837 7839
= 1 7832
spec 7564 1 7565
spec 84 590 7842
subst 7841 1984 7826 7843 7839
subst 7829 1984 7830 7840 7844
subst 7829 7830 7733 7831 7845
* 17 7542
= 7847 70
spec 5887 1 5888
refl 7593
law 7850
subst 7848 5895 5896 7849 7851
spec 7769 1 7770
subst 7825 7593 7826 7852 7853
subst 7825 7826 7733 7846 7854
refl 7821
law 7856
subst 7824 7592 7733 7855 7857
+ 1 7818
= 7819 7859
refl 7817
law 7861
subst 7860 59 64 7837 7862
subst 7820 7821 7734 7858 7863
* 7814 1
+ 70 7767
= 7865 7866
* 135 1
+ 335 59
= 7868 7869
all 7870
spec 80 5 2815
spec 7871 7591 7872
spec 7867 1 7873
subst 7816 7817 7734 7864 7874
= 5820 64
= 4601 1
* 5461 5
* 5532 17
= 7879 1
+ 244 7600
* 597 17
+ 5853 7882
= 7883 1
+ 5 7600
+ 17 7882
= 7886 25
spec 5887 5 5888
refl 7885
law 7889
subst 7887 7600 7591 7888 7890
+ 1 7882
= 7883 7892
spec 56 5 2815
refl 7881
law 7895
subst 7893 244 5 7894 7896
subst 7884 7885 7812 7891 7897
spec 6070 5 6071
subst 7880 7881 7812 7898 7899
= 4601 7834
refl 1120
law 7902
subst 7901 848 5461 5569 7903
subst 7877 7878 7812 7900 7904
refl 5813
law 7906
subst 7876 1120 7812 7905 7907
subst 7811 7813 7734 7875 7908
subst 7810 5813 7734 7909 7019
subst 7732 7735 7423 7809 7910
refl 7729
law 7912
subst 7731 5814 7423 7911 7913
* 1 5821
= 5822 7915
refl 5815
law 7917
subst 7916 638 5578 5625 7918
subst 7422 7729 7424 7914 7919
subst 7422 7424 7056 7728 7920
refl 7419
law 7922
subst 7421 5815 7056 7921 7923
+ 1 5822
= 5823 7925
= 5819 1
+ 7036 7039
* 5461 7928
+ 7058 7060
* 5532 7930
= 7931 1
+ 7928 7046
+ 7930 1
+ 7058 7193
= 7934 7935
spec 7413 7039 7414
spec 7936 7046 7937
* 51 7928
* 590 7928
+ 7939 7940
* 51 7930
* 597 7930
+ 7942 7943
= 7944 1
+ 7928 7940
+ 7930 7943
= 7947 7934
= 7943 1
+ 7045 7042
spec 7335 7042 7336
* 590 7036
* 590 7039
+ 7952 7953
* 597 7058
* 597 7060
+ 7955 7956
= 7957 1
+ 7045 7953
+ 7067 7956
= 7960 7333
= 7956 1
* 590 7038
* 1 7963
* 597 7059
* 5 7965
= 7966 59
= 7965 1
* 590 7037
* 5 7969
* 597 7029
* 17 7971
= 7972 70
= 7971 1
* 590 446
* 127 7975
* 597 590
* 446 7977
= 7978 7598
spec 5887 446 5888
refl 7976
law 7981
subst 7979 7975 7029 7980 7982
* 7043 446
* 7065 1
* 446 5885
= 7985 7986
all 7611
spec 86 127 2815
spec 7988 590 7989
spec 7987 446 7990
* 7530 446
* 597 446
* 7993 590
= 7994 5896
spec 5887 127 5888
refl 7992
law 7997
subst 7995 7530 7043 7996 7998
= 1 7994
* 7993 1
* 597 7598
= 8001 8002
* 765 5
* 8004 1
* 765 59
= 8005 8006
all 8007
spec 86 590 2815
spec 8008 127 8009
spec 8003 446 8010
subst 8000 7992 7969 8011 7998
subst 7974 7992 7984 7999 8012
subst 7974 7984 7976 7991 8013
subst 7974 7976 7040 7983 8014
refl 7970
law 8016
subst 7973 7969 7040 8015 8017
* 7591 7037
spec 7769 7037 7770
* 7600 7037
* 7882 7029
* 1 7029
= 8022 8023
refl 8021
law 8025
subst 8024 7600 7591 7888 8026
= 1 8022
* 7882 1
* 597 70
= 8029 8030
spec 8008 5 8009
spec 8031 7037 8032
subst 8028 8021 7963 8033 8026
subst 7968 8021 8019 8027 8034
subst 7968 8019 7970 8020 8035
subst 7968 7970 7041 8018 8036
refl 7964
law 8038
subst 7967 7963 7041 8037 8039
* 5896 7038
* 7827 1
* 5 5885
= 8042 8043
spec 85 590 7595
spec 8044 7038 8045
* 5895 7038
* 7542 7059
* 1 7059
= 8048 8049
refl 8047
law 8051
subst 8050 5895 5896 7849 8052
= 1 8048
spec 8008 1 8009
spec 7545 7038 8055
subst 8054 8047 7953 8056 8052
subst 7962 8047 8041 8053 8057
subst 7962 8041 7964 8046 8058
subst 7962 7964 7042 8040 8059
refl 7959
law 8061
subst 7961 7953 7042 8060 8062
+ 1 7956
= 7957 8064
= 7955 1
* 590 7035
* 1 8067
* 597 5840
* 5 8069
= 8070 59
= 8069 1
* 5 7530
* 17 7993
= 8074 70
refl 8073
law 8076
subst 8075 7530 7043 7996 8077
* 7591 127
spec 7769 127 7770
* 7600 127
* 7882 446
= 8082 7589
refl 8081
law 8084
subst 8083 7600 7591 7888 8085
= 1 8082
spec 8031 127 8032
subst 8087 8081 8067 8088 8085
subst 8072 8081 8079 8086 8089
subst 8072 8079 8073 8080 8090
subst 8072 8073 7044 8078 8091
refl 8068
law 8093
subst 8071 8067 7044 8092 8094
* 5896 7035
spec 8044 7035 8045
* 5895 7035
* 7542 5840
* 1 5840
= 8099 8100
refl 8098
law 8102
subst 8101 5895 5896 7849 8103
= 1 8099
spec 7545 7035 8055
subst 8105 8098 7952 8106 8103
subst 8066 8098 8096 8104 8107
subst 8066 8096 8068 8097 8108
subst 8066 8068 7045 8095 8109
refl 7954
law 8111
subst 8065 7952 7045 8110 8112
subst 7958 7959 7950 8063 8113
* 597 7119
+ 7955 5885
= 8115 8116
* 765 8
* 765 1
+ 8004 8119
= 8118 8120
all 8121
spec 74 590 2815
spec 8122 7036 8123
spec 8117 7039 8124
subst 7949 7954 7950 8114 8125
subst 7949 7950 7046 7951 8126
refl 7946
law 8128
subst 7948 7940 7046 8127 8129
+ 1 7943
= 7944 8131
= 7942 1
* 51 7036
* 51 7039
+ 8134 8135
* 51 7058
* 51 7060
+ 8137 8138
= 8139 1
+ 7036 8135
+ 7058 8138
= 8142 7119
spec 56 7039 2815
refl 8141
law 8145
subst 8143 8135 7039 8144 8146
+ 1 8138
= 8139 8148
spec 56 7036 2815
refl 8136
law 8151
subst 8149 8134 7036 8150 8152
subst 8140 8141 7928 8147 8153
* 51 7119
+ 8137 55
= 8155 8156
spec 7717 7036 7718
spec 8157 7039 8158
subst 8133 8136 7928 8154 8159
refl 7941
law 8161
subst 8132 7939 7928 8160 8162
subst 7945 7946 7933 8130 8163
spec 6070 7928 6071
subst 7932 7941 7933 8164 8165
subst 7932 7933 7048 7938 8166
* 5461 5811
* 5532 5818
= 8169 6068
= 5818 1
* 1 7556
+ 64 8172
* 8173 127
* 5 5841
+ 7736 8175
* 8176 446
= 8177 1
* 64 127
* 8172 127
+ 8179 8180
* 7736 446
* 8175 446
+ 8182 8183
= 8184 1
+ 7036 8180
+ 7058 8183
= 8187 7119
= 8183 1
* 7556 127
* 1 8190
* 5841 446
* 5 8192
= 8193 59
= 8192 1
* 446 127
* 5 8196
* 17 7975
= 8198 70
spec 5897 127 5898
refl 8197
law 8201
subst 8199 8196 7037 8200 8202
spec 7560 127 7566
subst 8195 8197 7038 8203 8204
refl 8191
law 8206
subst 8194 8190 7038 8205 8207
* 8175 1
* 5 7558
= 8209 8210
spec 85 7556 7595
spec 8211 127 8212
subst 8189 8191 7039 8208 8213
refl 8186
law 8215
subst 8188 8180 7039 8214 8216
+ 1 8183
= 8184 8218
spec 7789 127 7790
refl 8181
law 8221
subst 8219 8179 7036 8220 8222
subst 8185 8186 7928 8217 8223
* 8176 1
+ 7787 8209
= 8225 8226
spec 7805 8172 7806
spec 8227 127 8228
subst 8178 8181 7928 8224 8229
= 5818 7589
= 5817 1
+ 1 7589
* 5 8233
* 17 7812
= 8235 1
* 5 7589
+ 59 8237
* 17 7591
+ 69 8239
= 8240 1
+ 64 8237
+ 7736 8239
= 8243 7823
= 8239 1
* 64 446
spec 7789 446 7790
* 69 590
= 8248 5896
refl 1373
law 8250
subst 8249 59 64 7837 8251
= 1 8248
spec 84 446 7842
subst 8253 1373 8237 8254 8251
subst 8245 1373 8246 8252 8255
subst 8245 8246 8172 8247 8256
refl 8242
law 8258
subst 8244 8237 8172 8257 8259
+ 1 8239
= 8240 8261
refl 8238
law 8263
subst 8262 59 64 7837 8264
subst 8241 8242 8173 8260 8265
* 112 8
+ 148 335
= 8267 8268
all 8269
spec 74 5 2815
spec 8270 1 8271
spec 72 7589 8272
subst 8236 8238 8173 8266 8273
= 5817 70
= 1120 1
* 5578 1
= 7878 1
+ 55 7598
= 7881 1
+ 1 7598
= 7885 8
refl 8281
law 8283
subst 8282 7598 7589 7604 8284
+ 1 7600
= 7881 8286
spec 56 1 2815
refl 8279
law 8289
subst 8287 55 1 8288 8290
subst 8280 8281 8233 8285 8291
spec 6036 1 6037
subst 8278 8279 8233 8292 8293
= 1120 64
refl 4598
law 8296
subst 8295 638 5578 5625 8297
subst 8276 8277 8233 8294 8298
refl 5810
law 8300
subst 8275 4598 8233 8299 8301
subst 8232 8234 8173 8274 8302
subst 8231 5810 8173 8303 6766
subst 8171 8174 7928 8230 8304
refl 8168
law 8306
subst 8170 5811 7928 8305 8307
* 1 5818
= 5819 8309
refl 5812
law 8311
subst 8310 848 5461 5569 8312
subst 7927 8168 7929 8308 8313
subst 7927 7929 7048 8167 8314
refl 5816
law 8316
subst 7926 5812 7048 8315 8317
subst 5824 7419 7057 7924 8318
subst 5824 7057 7052 7418 8319
subst 7053 5816 7052 8320 8317
* 5 7029
* 1 8322
+ 8323 7733
+ 8172 8324
+ 64 8325
+ 112 127
* 8326 8327
* 17 7061
* 5 8329
+ 8330 7738
+ 8175 8331
+ 7736 8332
+ 127 446
* 8333 8334
= 8335 1
+ 7025 7036
+ 8337 7088
+ 7072 7058
+ 8339 7093
= 8340 1
+ 8339 1
= 8342 7153
spec 7477 7036 7478
spec 8343 7088 8344
subst 8341 7098 7052 7151 8345
* 64 8327
* 8325 8327
+ 8347 8348
* 7736 8334
* 8332 8334
+ 8350 8351
= 8352 1
+ 8337 8348
+ 8339 8351
= 8355 8342
= 8351 1
+ 7028 7039
+ 8358 7165
+ 7074 7060
+ 8360 7170
= 8361 1
+ 8360 1
= 8363 7219
* 112 7065
* 17 8365
+ 8366 5
+ 8367 1
+ 8366 8
= 8368 8369
all 8370
spec 23 7028 2815
spec 8371 7039 8372
spec 8364 7165 8373
subst 8362 7182 7088 7217 8374
* 8172 8327
* 8324 8327
+ 8376 8377
* 8175 8334
* 8331 8334
+ 8379 8380
= 8381 1
+ 8358 8377
+ 8360 8380
= 8384 8363
= 8380 1
+ 7032 7042
+ 8387 7239
+ 7077 7064
+ 8389 7244
= 8390 1
+ 8389 1
= 8392 7287
* 446 7271
* 112 8394
* 17 8395
+ 8396 5
+ 8397 1
+ 8396 8
= 8398 8399
all 8400
spec 23 7032 2815
spec 8401 7042 8402
spec 8393 7239 8403
subst 8391 7263 7165 7285 8404
* 8323 8327
* 7733 8327
+ 8406 8407
* 8330 8334
* 7738 8334
+ 8409 8410
= 8411 1
+ 8387 8407
+ 8389 8410
= 8414 8392
= 8410 1
* 7733 127
+ 7743 8417
* 7738 446
+ 7746 8419
= 8420 1
+ 7034 8417
+ 7080 8419
= 8423 7117
= 8419 1
* 1 8079
* 7737 446
* 5 8427
= 8428 59
= 8427 1
subst 8430 8073 7044 8078 8080
refl 8426
law 8432
subst 8429 8079 7044 8431 8433
spec 7778 127 7779
subst 8425 8426 7045 8434 8435
refl 8422
law 8437
subst 8424 8417 7045 8436 8438
+ 1 8419
= 8420 8440
refl 8418
law 8442
subst 8441 7743 7034 7781 8443
subst 8421 8422 7239 8439 8444
* 7738 128
+ 7746 7776
= 8446 8447
* 112 765
* 17 8449
* 8450 8
* 8450 5
* 8450 1
+ 8452 8453
= 8451 8454
all 8455
spec 74 7733 2815
spec 8456 112 8457
spec 8448 127 8458
subst 8416 8418 7239 8445 8459
refl 8413
law 8461
subst 8415 8407 7239 8460 8462
+ 1 8410
= 8411 8464
= 8409 1
* 8323 112
* 8323 127
+ 8467 8468
* 8330 127
* 8330 446
+ 8470 8471
= 8472 1
+ 7032 8468
+ 7077 8471
= 8475 7115
= 8471 1
* 8322 127
* 1 8478
* 8329 446
* 5 8480
= 8481 59
= 8480 1
* 7029 127
* 5 8484
* 7061 446
* 17 8486
= 8487 70
= 8486 1
* 446 7043
* 590 7065
= 8491 1
* 7037 590
* 7029 1
* 446 5895
= 8494 8495
spec 7988 446 7989
spec 8496 590 8497
* 8196 590
* 7975 597
= 8500 5886
refl 8499
law 8502
subst 8501 8196 7037 8200 8503
= 1 8500
* 7975 1
* 590 7598
= 8506 8507
spec 7546 127 7547
spec 8508 590 8509
subst 8505 8499 8490 8510 8503
subst 8492 8499 8493 8504 8511
subst 8492 8493 7040 8498 8512
* 446 7530
* 590 7993
= 8515 5895
refl 8514
law 8517
subst 8516 7530 7043 7996 8518
* 7061 1
* 590 5885
= 8520 8521
spec 7546 590 7547
spec 8522 127 8523
subst 8489 8514 8490 8519 8524
subst 8489 8490 7040 8513 8525
refl 8485
law 8527
subst 8488 8484 7040 8526 8528
* 8329 1
* 17 8520
= 8530 8531
spec 7564 7029 7565
spec 8532 127 8533
subst 8483 8485 7041 8529 8534
refl 8479
law 8536
subst 8482 8478 7041 8535 8537
* 8330 1
* 5 8530
= 8539 8540
spec 85 8322 7595
spec 8541 127 8542
subst 8477 8479 7042 8538 8543
refl 8474
law 8545
subst 8476 8468 7042 8544 8546
+ 1 8471
= 8472 8548
= 8470 1
* 8322 112
* 1 8551
* 8329 127
* 5 8553
= 8554 59
= 8553 1
* 7029 112
* 5 8557
* 7061 127
* 17 8559
= 8560 70
= 8559 1
* 446 5876
* 590 7760
= 8564 5895
refl 8563
law 8566
subst 8565 5876 5881 7763 8567
spec 8522 112 8523
subst 8562 8563 7510 8568 8569
subst 8562 7510 7030 7552 8570
refl 8558
law 8572
subst 8561 8557 7030 8571 8573
spec 8532 112 8533
subst 8556 8558 7031 8574 8575
refl 8552
law 8577
subst 8555 8551 7031 8576 8578
spec 8541 112 8542
subst 8550 8552 7032 8579 8580
refl 8469
law 8582
subst 8549 8467 7032 8581 8583
subst 8473 8474 8387 8547 8584
* 8330 128
+ 8470 8539
= 8586 8587
* 112 7271
* 17 8589
* 8590 8
* 8590 5
* 8590 1
+ 8592 8593
= 8591 8594
all 8595
spec 74 8323 2815
spec 8596 112 8597
spec 8588 127 8598
subst 8466 8469 8387 8585 8599
refl 8408
law 8601
subst 8465 8406 8387 8600 8602
subst 8412 8413 8388 8463 8603
* 8331 1
+ 8539 7776
= 8605 8606
+ 8590 5
* 8608 1
+ 8593 59
= 8609 8610
all 8611
spec 80 8323 2815
spec 8612 7733 8613
spec 8607 8327 8614
subst 8386 8408 8388 8604 8615
subst 8386 8388 7165 8405 8616
refl 8383
law 8618
subst 8385 8377 7165 8617 8619
+ 1 8380
= 8381 8621
= 8379 1
* 8172 112
+ 8624 8180
* 8175 127
+ 8626 8183
= 8627 1
+ 7028 8180
+ 7074 8183
= 8630 7108
refl 8629
law 8632
subst 8631 8180 7039 8214 8633
= 8627 8218
= 8626 1
* 1 7636
* 5841 127
* 5 8638
= 8639 59
= 8638 1
subst 8641 7630 7027 7635 7637
refl 8637
law 8643
subst 8640 7636 7027 8642 8644
spec 8211 112 8212
subst 8636 8637 7028 8645 8646
refl 8625
law 8648
subst 8635 8624 7028 8647 8649
subst 8628 8629 8358 8634 8650
* 8175 128
+ 8626 8209
= 8652 8653
* 17 5961
* 8655 8
* 8655 5
* 8655 1
+ 8657 8658
= 8656 8659
all 8660
spec 74 8172 2815
spec 8661 112 8662
spec 8654 127 8663
subst 8623 8625 8358 8651 8664
refl 8378
law 8666
subst 8622 8376 8358 8665 8667
subst 8382 8383 8359 8620 8668
* 8332 1
+ 8209 8605
= 8670 8671
+ 8655 5
* 8673 1
+ 8658 59
= 8674 8675
all 8676
spec 80 8172 2815
spec 8677 8324 8678
spec 8672 8327 8679
subst 8357 8378 8359 8669 8680
subst 8357 8359 7088 8375 8681
refl 8354
law 8683
subst 8356 8348 7088 8682 8684
+ 1 8351
= 8352 8686
= 8350 1
+ 7742 8179
+ 7745 8182
= 8690 1
+ 7025 8179
+ 7072 8182
= 8693 7101
refl 8692
law 8695
subst 8694 8179 7036 8220 8696
+ 1 8182
= 8690 8698
refl 8689
law 8700
subst 8699 7742 7025 7791 8701
subst 8691 8692 8337 8697 8702
* 7736 128
+ 7745 7787
= 8704 8705
* 7799 8
* 7799 5
+ 8708 7802
= 8707 8709
all 8710
spec 74 64 2815
spec 8711 112 8712
spec 8706 127 8713
subst 8688 8689 8337 8703 8714
refl 8349
law 8716
subst 8687 8347 8337 8715 8717
subst 8353 8354 8338 8685 8718
* 8333 1
+ 7787 8670
= 8720 8721
spec 7805 8325 7806
spec 8722 8327 8723
subst 8336 8349 8338 8719 8724
subst 8336 8338 7052 8346 8725
* 8326 1696
* 8333 1655
= 8728 8720
spec 2967 112 2968
refl 8727
law 8731
subst 8729 1696 8327 8730 8732
* 1 1655
= 5808 8734
= 5807 1
* 7812 8233
* 7814 7812
= 8738 1
+ 8173 8324
+ 8176 1
+ 8175 1
+ 7736 8742
= 8741 8743
+ 7800 1
+ 7799 8
= 8745 8746
all 8747
spec 23 64 2815
spec 8748 8172 8749
spec 8744 8324 8750
* 7591 8233
+ 8234 8752
* 7737 7812
+ 8235 8754
= 8755 1
+ 8173 8752
+ 8176 8754
= 8758 8741
= 8754 1
+ 7733 8323
+ 7738 1
+ 1 7738
= 8762 8763
spec 15 7733 2815
spec 8764 8323 8765
* 7591 7589
+ 7592 8767
* 7737 7591
+ 7818 8769
= 8770 1
+ 7733 8767
+ 7738 8769
= 8773 8762
= 8769 1
* 5 8023
* 5 7061
* 17 8777
= 8778 1
* 64 7029
spec 7789 7029 7790
* 59 7029
* 69 7061
* 1 7061
= 8783 8784
refl 8782
law 8786
subst 8785 59 64 7837 8787
= 1 8783
spec 84 7029 7842
subst 8789 8782 8776 8790 8787
subst 8779 8782 8780 8788 8791
subst 8779 8780 8323 8781 8792
* 590 7589
* 5 8794
* 597 7591
* 17 8796
= 8797 70
= 8796 1
* 1 7975
* 5 7977
= 8801 59
refl 8800
law 8803
subst 8802 7975 7029 7980 8804
* 5896 446
spec 8044 446 8045
* 5895 446
* 7542 590
= 8809 5896
refl 8808
law 8811
subst 8810 5895 5896 7849 8812
= 1 8809
spec 7545 446 8055
subst 8814 8808 8794 8815 8812
subst 8799 8808 8806 8813 8816
subst 8799 8806 8800 8807 8817
subst 8799 8800 8023 8805 8818
refl 8795
law 8820
subst 8798 8794 8023 8819 8821
spec 7769 7589 7770
subst 8775 8795 8776 8822 8823
subst 8775 8776 8323 8793 8824
refl 8772
law 8826
subst 8774 8767 8323 8825 8827
+ 1 8769
= 8770 8829
refl 8768
law 8831
subst 8830 7592 7733 7855 8832
subst 8771 8772 8761 8828 8833
* 7737 8
+ 7818 7767
= 8835 8836
* 8449 8
* 8449 5
* 8449 1
+ 8839 8840
= 8838 8841
all 8842
spec 74 7591 2815
spec 8843 1 8844
spec 8837 7589 8845
subst 8760 8768 8761 8834 8846
subst 8760 8761 8324 8766 8847
refl 8757
law 8849
subst 8759 8752 8324 8848 8850
+ 1 8754
= 8755 8852
refl 8753
law 8854
subst 8853 8234 8173 8274 8855
subst 8756 8757 8740 8851 8856
spec 7867 8233 7873
subst 8739 8753 8740 8857 8858
subst 8739 8740 8326 8751 8859
* 7812 4598
* 7814 1120
= 8862 7865
refl 8861
law 8864
subst 8863 4598 8233 8299 8865
* 1 1120
= 5807 8867
refl 4599
law 8869
subst 8868 1120 7812 7905 8870
subst 8736 8861 8737 8866 8871
subst 8736 8737 8326 8860 8872
refl 4600
law 8874
subst 8735 4599 8326 8873 8875
subst 5809 8727 8328 8733 8876
subst 5809 8328 7052 8726 8877
subst 5809 7052 5816 8321 8878
subst 5809 5816 4601 7023 8879
mp 4602 5806 8880
mp 4597 2815 8881
intro 8882
gen 8883
mp 4504 4505 8884
intro 8885
dne 8886
mp 4564 2815 8887
intro 8888
gen 8889
mp 4504 4505 8890
intro 8891
dne 8892
mp 4530 2815 8893
intro 8894
gen 8895
mp 4504 4505 8896
intro 8897
dne 8898
intro 8899
intro 8900
intro 8901
gen 8902
gen 8903
gen 8904
gen 8905
gen 8906
mp 1693 4478 8907
intro 8908
spec 181 590 2815
= 2515 5
imp 8911 89
all 8912
imp 8913 89
= 2509 5
imp 8915 89
all 8916
imp 8917 89
imp 8914 8918
imp 2513 8919
= 2712 17
imp 8921 89
all 8922
imp 8923 89
= 2712 5
imp 8925 89
all 8926
imp 8927 89
imp 108 8928
imp 8924 8929
all 8930
spec 125 848 2815
spec 8931 446 8932
spec 8920 590 8933
mp 1027 8934 2815
spec 1032 112 2815
mp 1178 8936 2815
intro 8937
mp 1034 8935 8938
mp 4365 8910 8939
intro 8940
dne 8941
intro 8942
mp 1029 2815 8943
+ 765 590
= 8945 798
imp 5774 2099
imp 8947 89
imp 8948 89
imp 2187 8949
imp 8950 89
imp 8951 89
imp 2163 8952
imp 8953 89
imp 8954 89
imp 8946 8955
imp 8956 89
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
spec 1170 112 2815
+ 597 446
= 8968 765
= 1023 1468
imp 8970 89
all 8971
imp 8972 89
+ 1473 597
= 17 8974
imp 8975 89
all 8976
imp 8977 89
imp 8978 89
imp 8973 8979
imp 8980 89
imp 8981 89
imp 1465 8982
imp 8983 89
imp 8984 89
imp 258 8985
imp 8986 89
imp 8987 89
all 8988
imp 8989 89
imp 8990 89
all 8991
imp 8992 89
imp 6340 89
imp 4502 8994
imp 8995 89
imp 8996 89
imp 1517 8997
imp 8998 89
imp 8999 89
imp 8993 9000
imp 9001 89
imp 9002 89
imp 8969 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
spec 8964 17 2815
= 3178 597
= 2127 1323
imp 9014 89
all 9015
imp 9016 89
+ 1328 590
= 17 9018
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
imp 9017 9023
imp 9024 89
imp 9025 89
imp 1320 9026
imp 9027 89
imp 9028 89
imp 258 9029
imp 9030 89
imp 9031 89
all 9032
imp 9033 89
imp 9034 89
all 9035
imp 9036 89
= 740 1706
imp 9038 89
all 9039
imp 9040 89
+ 1711 112
= 17 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9041 9047
imp 9048 89
imp 9049 89
imp 1704 9050
imp 9051 89
imp 9052 89
imp 258 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
imp 6207 89
imp 9061 9062
imp 9063 89
imp 9064 89
imp 1214 9065
imp 9066 89
imp 9067 89
imp 9037 9068
imp 9069 89
imp 9070 89
imp 9013 9071
imp 9072 89
imp 9073 89
all 9074
imp 9075 89
spec 9009 5 2815
spec 9074 1 2815
mp 1178 2815 2815
mp 1214 2815 2815
mp 1249 2815 2815
mp 1146 2815 2815
mp 1251 9082 2815
intro 9083
mp 1271 9081 9084
intro 9085
mp 1274 9080 9086
intro 9087
mp 1277 9079 9088
intro 9089
mp 1280 9078 9090
intro 9091
mp 9076 9077 9092
intro 9093
mp 9011 9012 9094
intro 9095
mp 8966 8967 9096
intro 9097
intro 9098
mp 1173 8944 9099
intro 9100
intro 9101
intro 9102
intro 9103
intro 9104
intro 9105
gen 9106
gen 9107
gen 9108
gen 9109
gen 9110
gen 9111
gen 9112
mp 1445 8909 9113
intro 9114
= 127 112
imp 1146 89
all 9117
spec 892 17 2815
= 446 127
= 69 193
imp 9121 89
all 9122
= 59 0
imp 9124 89
spec 198 59 2815
= 0 59
= 0 1
imp 9128 89
imp 326 9129
spec 189 0 2815
spec 9130 59 9131
= 313 148
imp 9133 89
all 9134
imp 9135 89
imp 326 9136
imp 571 9137
spec 333 5 2815
spec 9138 1 9139
imp 5718 326
spec 991 590 2815
spec 9141 5 9142
mp 1372 9143 2815
mp 322 9140 9144
imp 9061 326
spec 991 112 2815
spec 9146 1 9147
mp 1146 9148 2815
mp 326 9145 9149
mp 330 9132 9150
= 1 69
refl 59
law 9153
subst 9152 59 0 2815 9154
mp 9127 9151 9155
intro 9156
mp 9125 9126 9157
= 590 446
* 590 193
* 446 193
= 9160 9161
* 597 193
= 9163 9160
= 597 590
imp 9164 9165
* 765 193
= 9167 221
= 765 5
imp 9168 9169
all 9170
spec 229 590 2815
spec 9171 446 9172
spec 9166 1 9173
= 5885 5895
* 597 430
= 9176 1
* 446 69
* 430 597
= 9179 1
= 127 1
* 69 446
* 430 590
= 9183 1
* 590 430
= 1 9185
= 9185 1
* 446 7736
* 590 7799
= 9189 1
* 5 5873
* 17 5876
= 9192 70
refl 9191
law 9194
subst 9193 5873 5840 5899 9195
* 7556 17
spec 7560 17 7566
* 7520 17
* 5874 112
= 9200 5951
refl 9199
law 9202
subst 9201 7520 7556 7572 9203
= 1 9200
spec 7579 17 7580
subst 9205 9199 9188 9206 9203
subst 9190 9199 9197 9204 9207
subst 9190 9197 9191 9198 9208
subst 9190 9191 7058 9196 9209
= 9185 5895
= 335 5951
spec 66 17 2815
spec 9212 5 9213
refl 9178
law 9215
subst 9211 69 7736 9214 9216
subst 9187 9188 7058 9210 9217
subst 9186 9178 7058 9218 9216
* 17 335
= 7802 9220
spec 7564 17 7565
spec 9221 446 9222
= 9183 5896
refl 9182
law 9225
subst 9224 69 7736 9214 9226
subst 9184 8182 7058 9223 9227
subst 9184 7058 9178 9219 9228
= 1 9183
= 3500 765
+ 765 446
= 9232 798
* 335 590
= 9234 127
imp 4502 9235
imp 6205 9236
imp 6339 9237
imp 9233 9238
imp 6313 9239
+ 798 590
= 9241 1036
= 2509 1050
imp 9243 89
all 9244
imp 9245 89
+ 1055 765
= 17 9247
imp 9248 89
all 9249
imp 9250 89
imp 9251 89
imp 9246 9252
imp 9253 89
imp 9254 89
imp 1045 9255
imp 9256 89
imp 9257 89
imp 258 9258
imp 9259 89
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
all 9264
imp 9265 89
= 2097 446
imp 5774 9267
imp 1112 9268
imp 9266 9269
imp 9242 9270
imp 6447 9271
all 9272
+ 1036 597
= 9274 1179
imp 5718 1148
imp 2579 9276
imp 2555 9277
imp 9275 9278
imp 6557 9279
all 9280
all 9281
= 798 0
imp 6570 9283
* 59 1047
= 9285 17
imp 9286 89
imp 1146 9287
imp 9288 89
imp 9289 89
imp 6636 9290
imp 9291 89
imp 9292 89
imp 6612 9293
imp 9294 89
imp 9295 89
imp 6578 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
imp 9304 89
all 9305
imp 9306 89
imp 9307 89
all 9308
imp 9309 89
imp 6576 9310
imp 9311 89
imp 9284 9312
imp 9313 89
imp 1146 6151
imp 6149 9315
imp 2756 9316
imp 6125 9317
imp 9314 9318
all 9319
all 9320
all 9321
= 6669 1047
imp 9323 89
all 9324
imp 9325 89
imp 9326 1028
+ 1047 1
= 9328 1076
imp 9329 89
all 9330
imp 9331 89
+ 2424 112
= 9333 2654
= 637 6587
imp 9335 89
all 9336
imp 9337 89
+ 6592 127
= 17 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9338 9344
imp 9345 89
imp 9346 89
imp 6585 9347
imp 9348 89
imp 9349 89
imp 258 9350
imp 9351 89
imp 9352 89
all 9353
imp 9354 89
imp 9355 89
all 9356
imp 9357 89
imp 9358 1152
imp 9359 89
imp 9360 89
imp 6713 9361
imp 9362 89
imp 9363 89
imp 9334 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 9372 89
all 9373
imp 9374 89
imp 9375 89
all 9376
imp 9377 89
imp 9332 9378
imp 9379 89
imp 9327 9380
imp 9381 89
imp 6283 1252
imp 6259 9383
imp 6225 9384
imp 9382 9385
all 9386
all 9387
all 9388
all 9389
+ 2263 1
= 9391 590
imp 9392 89
all 9393
imp 9394 89
imp 9395 1028
= 1030 1038
imp 9397 89
all 9398
imp 9399 89
= 1035 4891
v n23
= 169 9402
imp 9403 89
all 9404
imp 9405 89
imp 9406 297
all 9407
all 9408
* 5256 5
s 9410
= 1046 9411
imp 9412 89
all 9413
imp 9414 89
* 1 9411
+ 9416 446
= 17 9417
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 9415 9422
imp 9423 89
imp 9424 89
imp 9409 9425
imp 9426 89
imp 9427 89
imp 258 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 1155
imp 9437 89
imp 9438 89
imp 9401 9439
imp 9440 89
imp 9441 89
all 9442
imp 9443 89
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
all 9448
imp 9449 89
imp 9450 89
all 9451
imp 9452 89
imp 9400 9453
imp 9454 89
imp 9396 9455
imp 9456 89
= 1177 1076
imp 6393 1253
imp 9458 9459
imp 9457 9460
all 9461
all 9462
all 9463
all 9464
all 9465
spec 1262 765 2815
spec 9466 597 9467
spec 9390 446 9468
spec 9322 127 9469
spec 9282 112 9470
spec 9273 17 9471
spec 9240 5 9472
mp 6179 9473 2815
mp 9231 9474 2815
mp 6205 9475 2815
mp 1348 9476 2815
mp 1755 9477 2815
subst 9230 9182 112 9478 9226
subst 9181 9182 9178 9229 9479
imp 6117 6217
imp 6149 6289
imp 9482 89
imp 9483 89
imp 2756 9484
imp 9485 89
imp 9486 89
imp 6125 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9492 89
all 9493
imp 9494 89
imp 9495 89
all 9496
imp 9497 89
imp 9498 89
all 9499
imp 9500 89
imp 6123 9501
imp 9502 89
imp 9481 9503
imp 9504 89
imp 6216 6351
imp 6283 6423
imp 9507 89
imp 9508 89
imp 6259 9509
imp 9510 89
imp 9511 89
imp 6225 9512
imp 9513 89
imp 9514 89
all 9515
imp 9516 89
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 6223 9526
imp 9527 89
imp 9506 9528
imp 9529 89
* 335 597
= 9531 127
imp 4502 9532
imp 6205 9533
imp 6339 9534
imp 9233 9535
imp 9530 9536
imp 6350 6461
imp 6417 6533
imp 9539 89
imp 9540 89
imp 6393 9541
imp 9542 89
imp 9543 89
imp 6359 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
imp 6357 9558
imp 9559 89
imp 9538 9560
imp 9561 89
= 1147 446
imp 5774 9563
imp 1112 9564
imp 9266 9565
imp 9242 9566
imp 9562 9567
all 9568
imp 6460 9283
imp 6527 9290
imp 9571 89
imp 9572 89
imp 6503 9573
imp 9574 89
imp 9575 89
imp 6469 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
all 9588
imp 9589 89
imp 6467 9590
imp 9591 89
imp 9570 9592
imp 9593 89
imp 5718 6151
imp 2579 9595
imp 2555 9596
imp 9275 9597
imp 9594 9598
all 9599
all 9600
= 1036 0
imp 6570 9602
* 59 1076
= 9604 17
imp 9605 89
imp 1146 9606
imp 9607 89
imp 9608 89
imp 6636 9609
imp 9610 89
imp 9611 89
imp 6612 9612
imp 9613 89
imp 9614 89
imp 6578 9615
imp 9616 89
imp 9617 89
all 9618
imp 9619 89
imp 9620 89
all 9621
imp 9622 89
imp 9623 89
all 9624
imp 9625 89
imp 9626 89
all 9627
imp 9628 89
imp 6576 9629
imp 9630 89
imp 9603 9631
imp 9632 89
imp 1146 6285
imp 6149 9634
imp 2756 9635
imp 6125 9636
imp 9633 9637
all 9638
all 9639
all 9640
spec 9390 590 9468
spec 9641 127 9642
spec 9601 112 9643
spec 9569 17 9644
spec 9537 5 9645
mp 9505 9646 2815
mp 9231 9647 2815
mp 6205 9648 2815
mp 1348 9649 2815
mp 1755 9650 2815
subst 9180 112 9178 9480 9651
= 1 9179
* 7736 590
spec 9221 590 9222
= 9179 5886
refl 8248
law 9657
subst 9656 69 7736 9214 9658
subst 9180 9654 8175 9655 9659
subst 9653 8248 8175 9660 9658
* 590 7736
* 597 7799
= 9663 1
* 5 5874
* 17 5877
= 9666 70
refl 9665
law 9668
subst 9667 5874 5841 5889 9669
* 7591 17
spec 7769 17 7770
* 7600 17
* 7882 112
= 9674 5951
refl 9673
law 9676
subst 9675 7600 7591 7888 9677
= 1 9674
spec 8031 17 8032
subst 9679 9673 9662 9680 9677
subst 9664 9673 9671 9678 9681
subst 9664 9671 9665 9672 9682
subst 9664 9665 8175 9670 9683
= 9176 5885
* 590 69
refl 9686
law 9687
subst 9685 69 7736 9214 9688
subst 9177 9662 8175 9684 9689
subst 9177 8175 8248 9661 9690
subst 9177 8248 9178 9652 9691
subst 9175 69 193 2815 9692
mp 9162 9174 9693
mp 9159 2815 9694
intro 9695
gen 9696
mp 9123 9158 9697
intro 9698
dne 9699
mp 9120 2815 9700
intro 9701
gen 9702
mp 9118 9119 9703
intro 9704
dne 9705
mp 9116 2815 9706
intro 9707
gen 9708
mp 4504 4505 9709
intro 9710
dne 9711
mp 3354 2815 9712
intro 9713
gen 9714
mp 4504 4505 9715
intro 9716
dne 9717
mp 37 2815 9718
intro 9719
gen 9720
mp 1310 3379 9721
intro 9722
dne 9723
mp 104 2815 9724
intro 9725
spec 4039 1 4040
mp 1305 9727 2815
mp 1427 9728 2815
subst 3913 1 0 9729 3966
subst 3752 0 1 9730 4043
mp 104 2815 9731
intro 9732
mp 3353 9726 9733
intro 9734
dne 9735
intro 9736
intro 9737
gen 9738
gen 9739
gen 9740
gen 9741
mp 1433 9115 9742
intro 9743
mp 1268 2815 2815
intro 9745
intro 9746
mp 1295 2815 9747
intro 9748
dne 9749
mp 1267 9750 2815
intro 9751
intro 9752
gen 9753
gen 9754
gen 9755
mp 1301 9744 9756
intro 9757
mp 1173 2815 2815
intro 9759
intro 9760
mp 1175 2815 9761
intro 9762
dne 9763
mp 1034 9764 8938
= 9182 112
= 9183 127
* 127 112
* 9768 597
= 9769 446
* 8196 765
= 9771 590
* 7975 798
= 9773 1
= 1 597
= 2712 1050
imp 9776 89
all 9777
imp 9778 89
+ 1055 798
= 17 9780
imp 9781 89
all 9782
imp 9783 89
imp 9784 89
imp 9779 9785
imp 9786 89
imp 9787 89
imp 1045 9788
imp 9789 89
imp 9790 89
imp 258 9791
imp 9792 89
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
all 9797
imp 9798 89
= 5022 2530
imp 9800 89
all 9801
imp 9802 89
+ 2535 1036
= 17 9804
imp 9805 89
all 9806
imp 9807 89
imp 9808 89
imp 9803 9809
imp 9810 89
imp 9811 89
imp 2528 9812
imp 9813 89
imp 9814 89
imp 258 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
= 740 2530
imp 9824 89
all 9825
imp 9826 89
+ 2535 112
= 17 9828
imp 9829 89
all 9830
imp 9831 89
imp 9832 89
imp 9827 9833
imp 9834 89
imp 9835 89
imp 2528 9836
imp 9837 89
imp 9838 89
imp 258 9839
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9844 89
all 9845
imp 9846 89
= 597 1
imp 9847 9848
imp 9823 9849
= 740 2731
imp 9851 89
all 9852
imp 9853 89
+ 2736 112
= 17 9855
imp 9856 89
all 9857
imp 9858 89
imp 9859 89
imp 9854 9860
imp 9861 89
imp 9862 89
imp 2729 9863
imp 9864 89
imp 9865 89
imp 258 9866
imp 9867 89
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
all 9872
imp 9873 89
imp 9874 104
imp 6283 9875
all 9876
spec 1020 1036 2815
spec 9877 590 9878
spec 9850 17 9879
mp 9799 9880 2815
mp 1075 9881 2815
refl 590
law 9883
subst 9775 590 17 9882 9884
* 7589 798
= 9886 112
= 1 590
= 2509 1087
imp 9889 89
all 9890
imp 9891 89
+ 1092 765
= 17 9893
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9892 9898
imp 9899 89
imp 9900 89
imp 1083 9901
imp 9902 89
imp 9903 89
imp 258 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
= 740 1050
imp 9913 89
all 9914
imp 9915 89
+ 1055 112
= 17 9917
imp 9918 89
all 9919
imp 9920 89
imp 9921 89
imp 9916 9922
imp 9923 89
imp 9924 89
imp 1045 9925
imp 9926 89
imp 9927 89
imp 258 9928
imp 9929 89
imp 9930 89
all 9931
imp 9932 89
imp 9933 89
all 9934
imp 9935 89
= 590 1
imp 9936 9937
imp 9799 9938
imp 9847 104
imp 6149 9940
all 9941
spec 1020 798 2815
spec 9942 446 9943
spec 9939 5 9944
mp 9912 9945 2815
mp 1112 9946 2815
refl 446
law 9948
subst 9888 446 5 9947 9949
* 70 798
= 9951 112
= 1 446
= 1023 1323
imp 9954 89
all 9955
imp 9956 89
+ 1328 597
= 17 9958
imp 9959 89
all 9960
imp 9961 89
imp 9962 89
imp 9957 9963
imp 9964 89
imp 9965 89
imp 1320 9966
imp 9967 89
imp 9968 89
imp 258 9969
imp 9970 89
imp 9971 89
all 9972
imp 9973 89
imp 9974 89
all 9975
imp 9976 89
= 2509 1468
imp 9978 89
all 9979
imp 9980 89
+ 1473 765
= 17 9982
imp 9983 89
all 9984
imp 9985 89
imp 9986 89
imp 9981 9987
imp 9988 89
imp 9989 89
imp 1465 9990
imp 9991 89
imp 9992 89
imp 258 9993
imp 9994 89
imp 9995 89
all 9996
imp 9997 89
imp 9998 89
all 9999
imp 10000 89
= 446 1
imp 5662 10002
imp 10001 10003
= 740 1087
imp 10005 89
all 10006
imp 10007 89
+ 1092 112
= 17 10009
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
imp 10008 10014
imp 10015 89
imp 10016 89
imp 1083 10017
imp 10018 89
imp 10019 89
imp 258 10020
imp 10021 89
imp 10022 89
all 10023
imp 10024 89
imp 10025 89
all 10026
imp 10027 89
imp 10028 104
imp 1112 10029
all 10030
spec 1020 597 2815
spec 10031 127 10032
spec 10004 1 10033
mp 9977 10034 2815
imp 589 297
all 10036
all 10037
* 380 5
s 10039
= 637 10040
imp 10041 89
all 10042
imp 10043 89
* 1 10040
+ 10045 127
= 17 10046
imp 10047 89
all 10048
imp 10049 89
imp 10050 89
imp 10044 10051
imp 10052 89
imp 10053 89
imp 10038 10054
imp 10055 89
imp 10056 89
imp 258 10057
imp 10058 89
imp 10059 89
all 10060
imp 10061 89
imp 10062 89
all 10063
imp 10064 89
+ 798 597
= 1035 10066
+ 1 765
= 2861 10068
= 127 765
imp 10069 10070
= 2966 13
= 446 5
imp 10072 10073
all 10074
spec 46 112 2815
spec 10075 597 10076
spec 10071 798 10077
+ 1036 127
= 10079 1
+ 1036 765
= 1 10081
refl 10066
law 10083
subst 10082 10066 1036 2815 10084
subst 10080 1036 10066 10085 2815
mp 10067 10078 10086
subst 10065 112 597 10087 2815
mp 5718 10035 10088
refl 127
law 10090
subst 9953 127 1 10089 10091
subst 9952 1 127 10092 2815
subst 9887 5 446 9950 10093
subst 9774 17 590 9885 10094
intro 10095
mp 1148 2815 2815
intro 10097
intro 10098
mp 1150 2815 10099
intro 10100
dne 10101
mp 1148 10096 10102
intro 10103
intro 9082
intro 10105
mp 1150 2815 10106
intro 10107
dne 10108
mp 1146 10104 10109
intro 10110
mp 1151 2815 2815
intro 10112
intro 10113
mp 1153 2815 10114
intro 10115
dne 10116
mp 1151 10111 10117
intro 10118
mp 1112 2815 2815
intro 10120
intro 10121
mp 1153 2815 10122
intro 10123
dne 10124
mp 1112 10119 10125
intro 10126
mp 1154 2815 2815
intro 10128
intro 10129
mp 1156 2815 10130
intro 10131
dne 10132
mp 1154 10127 10133
intro 10134
mp 1075 2815 2815
intro 10136
intro 10137
mp 1156 2815 10138
intro 10139
dne 10140
mp 1075 10135 10141
intro 10142
mp 1157 2815 2815
intro 10144
intro 10145
mp 1159 2815 10146
intro 10147
dne 10148
mp 1157 10143 10149
intro 10150
mp 1037 2815 2815
intro 10152
intro 10153
mp 1159 2815 10154
intro 10155
dne 10156
mp 1037 10151 10157
intro 10158
mp 1160 10159 2815
mp 9772 2815 10160
intro 10161
gen 10162
mp 1162 2815 10163
intro 10164
dne 10165
mp 9770 2815 10166
intro 10167
gen 10168
mp 1165 2815 10169
intro 10170
dne 10171
mp 9767 2815 10172
intro 10173
gen 10174
mp 1168 2815 10175
intro 10176
dne 10177
mp 9766 2815 10178
intro 10179
gen 10180
mp 1171 9765 10181
intro 10182
dne 10183
intro 10184
intro 10185
intro 10186
intro 10187
intro 10188
gen 10189
gen 10190
gen 10191
gen 10192
gen 10193
gen 10194
gen 10195
mp 1263 9758 10196
intro 10197
= 169 1022
imp 10199 89
all 10200
imp 10201 89
imp 10202 297
all 10203
all 10204
* 1612 5
s 10206
= 637 10207
imp 10208 89
all 10209
imp 10210 89
* 1 10207
+ 10212 127
= 17 10213
imp 10214 89
all 10215
imp 10216 89
imp 10217 89
imp 10211 10218
imp 10219 89
imp 10220 89
imp 10205 10221
imp 10222 89
imp 10223 89
imp 258 10224
imp 10225 89
imp 10226 89
all 10227
imp 10228 89
imp 10229 89
all 10230
imp 10231 89
= 740 10207
imp 10233 89
all 10234
imp 10235 89
+ 10212 112
= 17 10237
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
imp 10236 10242
imp 10243 89
imp 10244 89
imp 10205 10245
imp 10246 89
imp 10247 89
imp 258 10248
imp 10249 89
imp 10250 89
all 10251
imp 10252 89
imp 10253 89
all 10254
imp 10255 89
imp 10256 104
imp 10232 10257
all 10258
all 10259
imp 1020 10260
all 10261
= 637 245
imp 10263 89
all 10264
imp 10265 89
+ 250 127
= 17 10267
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
imp 10266 10272
imp 10273 89
imp 10274 89
imp 300 10275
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
imp 917 104
imp 10286 10287
all 10288
all 10289
ind 1020
spec 919 1 2815
mp 917 10292 2815
subst 3913 1 51 10293 3966
spec 919 5 2815
mp 10286 10295 2815
subst 3752 51 1 10294 10296
intro 10297
intro 10298
gen 10299
gen 10300
mp 10290 10291 10301
= 17 385
imp 10303 89
imp 1146 10304
imp 10305 89
imp 10306 89
all 10307
= 169 1222
imp 10309 89
all 10310
imp 10311 89
imp 10312 297
all 10313
all 10314
* 2023 5
s 10316
= 740 10317
imp 10318 89
all 10319
imp 10320 89
* 1 10317
+ 10322 112
= 17 10323
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 10321 10328
imp 10329 89
imp 10330 89
imp 10315 10331
imp 10332 89
imp 10333 89
imp 258 10334
imp 10335 89
imp 10336 89
all 10337
imp 10338 89
imp 10339 89
all 10340
imp 10341 89
= 5 646
imp 10343 89
imp 9061 10344
imp 10345 89
imp 10346 89
all 10347
imp 10348 89
imp 10342 10349
spec 988 17 2815
spec 10350 5 10351
mp 10232 10352 2815
= 17 646
imp 10354 89
imp 9061 10355
imp 10356 89
imp 10357 89
all 10358
= 637 10317
imp 10360 89
all 10361
imp 10362 89
+ 10322 127
= 17 10364
imp 10365 89
all 10366
imp 10367 89
imp 10368 89
imp 10363 10369
imp 10370 89
imp 10371 89
imp 10315 10372
imp 10373 89
imp 10374 89
imp 258 10375
imp 10376 89
imp 10377 89
all 10378
imp 10379 89
imp 10380 89
all 10381
imp 10382 89
= 169 1187
imp 10384 89
all 10385
imp 10386 89
imp 10387 297
all 10388
all 10389
* 2250 5
s 10391
= 740 10392
imp 10393 89
all 10394
imp 10395 89
* 1 10392
+ 10397 112
= 17 10398
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
imp 10396 10403
imp 10404 89
imp 10405 89
imp 10390 10406
imp 10407 89
imp 10408 89
imp 258 10409
imp 10410 89
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
= 5 4598
imp 10418 89
imp 4502 10419
imp 10420 89
imp 10421 89
all 10422
imp 10423 89
imp 10417 10424
spec 988 112 2815
spec 10425 5 10426
mp 10383 10427 2815
= 5826 1
mp 10354 2815 2815
intro 10430
intro 10431
mp 10356 2815 10432
intro 10433
dne 10434
subst 3381 17 646 10435 3383
= 5826 4598
imp 4502 3752
imp 1813 10438
imp 5774 104
imp 1372 10440
all 10441
spec 10442 5 2815
spec 10439 1 10443
= 112 643
imp 10445 89
imp 1755 10446
mp 1755 2815 2815
intro 10448
intro 10449
mp 10447 2815 10450
intro 10451
dne 10452
mp 1755 10444 10453
mp 9061 2815 2815
intro 10455
intro 10456
mp 10356 2815 10457
intro 10458
dne 10459
mp 9061 10454 10460
refl 643
law 10462
subst 10437 5 1 10461 10463
subst 10429 646 17 10436 10464
mp 10445 2815 2815
intro 10466
intro 10467
mp 10447 2815 10468
intro 10469
dne 10470
subst 9181 643 17 10465 10471
mp 3354 2815 10472
intro 10473
gen 10474
mp 10359 10428 10475
intro 10476
dne 10477
mp 37 2815 10478
intro 10479
gen 10480
mp 10308 10353 10481
intro 10482
dne 10483
intro 10484
intro 10485
gen 10486
gen 10487
intro 10488
gen 10489
mp 10262 10302 10490
mp 1021 10198 10491
intro 10492
imp 944 326
all 10494
imp 991 10495
all 10496
imp 917 326
all 10498
ind 991
spec 317 0 2815
subst 326 51 1 10294 10501
intro 10502
gen 10503
mp 10499 10500 10504
= 5 385
imp 10506 89
imp 1146 10507
imp 10508 89
imp 10509 89
all 10510
imp 10511 89
imp 10256 10512
spec 988 5 2815
spec 10513 1 10514
mp 944 10515 2815
subst 3639 5 979 2815 3910
= 313 380
imp 10518 89
all 10519
imp 10520 89
= 313 636
imp 10522 89
all 10523
imp 10524 89
= 313 643
imp 10526 89
all 10527
imp 10528 89
imp 326 10529
imp 10525 10530
spec 333 168 2815
spec 10531 1 10532
spec 317 17 2815
mp 10521 10533 10534
imp 1146 326
spec 10536 1 2815
mp 978 10537 2815
mp 326 10535 10538
subst 326 979 5 10517 10539
intro 10540
mp 980 2815 2815
intro 10542
intro 10543
mp 982 2815 10544
intro 10545
dne 10546
mp 980 10541 10547
intro 10548
mp 978 2815 2815
intro 10550
intro 10551
mp 982 2815 10552
intro 10553
dne 10554
mp 978 10549 10555
intro 10556
mp 983 10557 2815
mp 322 2815 10558
intro 10559
gen 10560
mp 985 10516 10561
intro 10562
dne 10563
intro 10564
gen 10565
intro 10566
gen 10567
mp 10497 10505 10568
mp 992 10493 10569
intro 10570
imp 10308 89
= 112 646
imp 10573 89
imp 9061 10574
imp 10575 89
imp 10576 89
all 10577
imp 10578 89
s 5826
= 7 10580
imp 10581 89
all 10582
imp 10583 89
* 1 10580
+ 10585 5
= 112 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
imp 10584 10591
imp 10592 89
imp 10593 89
all 10594
= 446 270
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 268 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
all 10605
spec 417 5 2815
spec 10606 1 10607
spec 415 112 10608
= 127 4598
imp 10610 89
imp 4502 10611
imp 10612 89
imp 10613 89
all 10614
imp 10615 89
spec 10614 1 2815
= 127 251
imp 10618 89
all 10619
imp 10620 89
imp 10621 89
imp 249 10622
imp 10623 89
= 590 270
imp 10625 89
all 10626
imp 10627 89
imp 10628 89
imp 268 10629
imp 10630 89
= 590 289
imp 10632 89
all 10633
imp 10634 89
imp 10635 89
imp 287 10636
imp 10637 89
imp 10631 10638
imp 1116 10639
all 10640
all 10641
= 169 1121
imp 10643 89
all 10644
imp 10645 89
+ 1126 17
= 127 10647
imp 10648 89
all 10649
imp 10650 89
imp 10651 89
imp 10646 10652
imp 10653 89
imp 10654 89
imp 10642 10655
imp 10656 89
imp 10657 89
imp 10624 10658
imp 10659 89
imp 10660 89
all 10661
imp 10662 89
spec 9059 17 2815
s 5853
= 243 10665
imp 10666 89
all 10667
imp 10668 89
* 1 10665
+ 10670 51
= 112 10671
imp 10672 89
all 10673
imp 10674 89
imp 10675 89
imp 10669 10676
imp 10677 89
* 281 127
s 10679
= 280 10680
imp 10681 89
all 10682
imp 10683 89
* 1 10680
+ 10685 278
= 446 10686
imp 10687 89
all 10688
imp 10689 89
imp 10690 89
imp 10684 10691
imp 10692 89
imp 822 10693
imp 948 10694
all 10695
all 10696
imp 10697 10594
imp 10698 89
imp 10699 89
imp 10678 10700
imp 10701 89
spec 10661 5 2815
mp 10678 2815 2815
= 7 462
imp 10705 89
all 10706
imp 10707 89
* 1 462
+ 10709 5
= 590 10710
imp 10711 89
all 10712
imp 10713 89
imp 10714 89
imp 10708 10715
imp 10716 89
+ 10040 1
s 380
* 10719 446
s 10720
= 10718 10721
imp 10722 89
all 10723
imp 10724 89
* 1 10721
+ 10726 10039
= 590 10727
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 10725 10732
imp 10733 89
imp 10717 10734
imp 3309 10735
* 281 590
s 10737
= 280 10738
imp 10739 89
all 10740
imp 10741 89
* 1 10738
+ 10743 278
= 597 10744
imp 10745 89
all 10746
imp 10747 89
imp 10748 89
imp 10742 10749
imp 10750 89
imp 606 10751
imp 10387 10752
all 10753
spec 10754 5 2815
spec 10736 1 10755
= 2515 1022
imp 10757 89
all 10758
imp 10759 89
= 5591 5
imp 10761 89
all 10762
imp 10763 89
imp 10764 4138
imp 3278 10765
spec 4147 590 4148
spec 10766 848 10767
mp 948 10768 2815
spec 102 590 2815
mp 10760 10769 10770
mp 10202 10756 10771
mp 822 10772 2815
intro 10773
intro 10774
gen 10775
gen 10776
mp 10697 2815 10777
mp 10593 10778 2815
intro 10779
mp 10699 10704 10780
intro 10781
mp 10702 10703 10782
intro 10783
mp 10663 10664 10784
intro 10785
mp 9061 2815 10786
+ 953 1
* 1612 17
s 10789
= 10788 10790
imp 10791 89
all 10792
imp 10793 89
* 1 10790
+ 10795 952
= 112 10796
imp 10797 89
all 10798
imp 10799 89
imp 10800 89
imp 10794 10801
imp 10802 89
= 637 10790
imp 10804 89
all 10805
imp 10806 89
+ 10795 127
= 112 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10807 10813
imp 10814 89
* 2023 112
s 10816
= 1046 10817
imp 10818 89
all 10819
imp 10820 89
* 1 10817
+ 10822 446
= 127 10823
imp 10824 89
all 10825
imp 10826 89
imp 10827 89
imp 10821 10828
imp 10829 89
= 7 10817
imp 10831 89
all 10832
imp 10833 89
+ 10822 5
= 127 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10834 10840
imp 10841 89
imp 10842 9181
imp 10830 10843
* 2250 127
s 10845
= 169 10846
imp 10847 89
all 10848
imp 10849 89
* 1 10846
+ 10851 17
= 446 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
imp 10850 10857
imp 10858 89
= 7 10846
imp 10860 89
all 10861
imp 10862 89
+ 10851 5
= 446 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10863 10869
imp 10870 89
imp 10871 104
imp 10859 10872
all 10873
= 169 462
imp 10875 89
all 10876
imp 10877 89
+ 10709 17
= 590 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
imp 10878 10884
imp 10885 89
imp 10717 104
imp 10886 10887
all 10888
all 10889
= 597 540
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
imp 538 10895
imp 10896 89
= 597 692
imp 10898 89
all 10899
imp 10900 89
imp 10901 89
imp 691 10902
imp 10903 89
imp 10904 104
imp 10897 10905
all 10906
all 10907
all 10908
spec 705 17 2815
spec 10909 5 10910
spec 10890 636 10911
spec 10874 112 10912
spec 10844 646 10913
mp 10815 10914 2815
= 1046 638
imp 10916 89
all 10917
imp 10918 89
= 2127 848
imp 10920 89
all 10921
imp 10922 89
s 5829
= 7 10924
imp 10925 89
all 10926
imp 10927 89
* 1 10924
+ 10929 5
= 127 10930
imp 10931 89
all 10932
imp 10933 89
imp 10934 89
imp 10928 10935
imp 10936 89
+ 1121 1
= 10938 10817
imp 10939 89
all 10940
imp 10941 89
+ 10822 1120
= 127 10943
imp 10944 89
all 10945
imp 10946 89
imp 10947 89
imp 10942 10948
imp 10949 89
imp 10937 10950
imp 10923 10951
imp 10202 10694
all 10953
spec 10954 127 2815
spec 10952 1 10955
spec 92 636 2815
mp 10919 10956 10957
mp 10593 10958 2815
mp 10803 10915 10959
mp 10573 10787 10960
intro 10961
mp 10576 10617 10962
intro 10963
mp 10616 2815 10964
intro 10965
gen 10966
mp 10595 10609 10967
intro 10968
dne 10969
intro 10970
mp 932 2815 2815
intro 10972
intro 10973
mp 934 2815 10974
intro 10975
dne 10976
mp 932 10971 10977
intro 10978
mp 855 2815 2815
intro 10980
intro 10981
mp 934 2815 10982
intro 10983
dne 10984
mp 855 10979 10985
intro 10986
mp 935 2815 2815
intro 10988
intro 10989
mp 937 2815 10990
intro 10991
dne 10992
mp 935 10987 10993
intro 10994
mp 258 2815 2815
intro 10996
intro 10997
mp 937 2815 10998
intro 10999
dne 11000
mp 258 10995 11001
intro 11002
mp 938 11003 2815
mp 10579 2815 11004
intro 11005
gen 11006
mp 940 2815 11007
intro 11008
dne 11009
mp 10572 2815 11010
intro 11011
gen 11012
mp 943 2815 11013
intro 11014
dne 11015
intro 11016
gen 11017
gen 11018
mp 989 10571 11019
intro 11020
= 5 51
= 17 51
= 637 10665
imp 11024 89
all 11025
imp 11026 89
+ 10670 127
= 112 11028
imp 11029 89
all 11030
imp 11031 89
imp 11032 89
imp 11027 11033
imp 11034 89
= 7 10665
imp 11036 89
all 11037
imp 11038 89
+ 10670 5
= 112 11040
imp 11041 89
all 11042
imp 11043 89
imp 11044 89
imp 11039 11045
imp 11046 89
imp 11047 3061
imp 11035 11048
s 5856
= 169 11050
imp 11051 89
all 11052
imp 11053 89
* 1 11050
+ 11055 17
= 127 11056
imp 11057 89
all 11058
imp 11059 89
imp 11060 89
imp 11054 11061
imp 11062 89
= 7 11050
imp 11064 89
all 11065
imp 11066 89
+ 11055 5
= 127 11068
imp 11069 89
all 11070
imp 11071 89
imp 11072 89
imp 11067 11073
imp 11074 89
imp 11075 104
imp 11063 11076
all 11077
= 590 540
imp 11079 89
all 11080
imp 11081 89
imp 11082 89
imp 538 11083
imp 11084 89
= 590 692
imp 11086 89
all 11087
imp 11088 89
imp 11089 89
imp 691 11090
imp 11091 89
imp 11092 104
imp 11085 11093
all 11094
all 11095
all 11096
spec 705 5 2815
spec 11097 1 11098
spec 703 0 11099
spec 11078 17 11100
spec 11049 51 11101
mp 905 11102 2815
mp 258 11103 2815
intro 11104
mp 905 2815 2815
intro 11106
intro 11107
mp 907 2815 11108
intro 11109
dne 11110
mp 905 11105 11111
intro 11112
mp 300 2815 2815
intro 11114
intro 11115
mp 907 2815 11116
intro 11117
dne 11118
mp 300 11113 11119
intro 11120
mp 908 2815 2815
intro 11122
intro 11123
mp 910 2815 11124
intro 11125
dne 11126
mp 908 11121 11127
intro 11128
mp 910 2815 10998
intro 11130
dne 11131
mp 258 11129 11132
intro 11133
mp 911 11134 2815
mp 11023 2815 11135
intro 11136
gen 11137
mp 913 2815 11138
intro 11139
dne 11140
mp 11022 2815 11141
intro 11142
gen 11143
mp 916 2815 11144
intro 11145
dne 11146
intro 11147
gen 11148
mp 920 11021 11149
intro 11150
imp 944 89
all 11152
imp 11153 89
imp 892 11154
all 11155
imp 917 89
all 11157
imp 11158 89
ind 892
spec 11157 51 2815
mp 312 11161 2815
intro 11162
mp 11159 11160 11163
imp 10256 89
all 11165
imp 11166 89
spec 11165 58 2815
* 638 112
s 11169
+ 11170 1
= 11171 10207
imp 11172 89
all 11173
imp 11174 89
+ 10212 11169
= 17 11176
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
imp 11175 11181
imp 11182 89
imp 11183 89
imp 10205 11184
imp 11185 89
imp 11186 89
imp 258 11187
imp 11188 89
imp 11189 89
all 11190
imp 11191 89
imp 11192 89
all 11193
imp 11194 89
imp 978 11195
spec 888 5 2815
spec 11196 1 11197
mp 847 11198 2815
mp 886 11168 11199
intro 11200
mp 11167 2815 11201
intro 11202
gen 11203
mp 891 2815 11204
intro 11205
dne 11206
intro 11207
gen 11208
mp 11156 11164 11209
mp 893 11151 11210
intro 11211
* 638 127
s 11213
+ 11214 1
= 11215 10207
imp 11216 89
all 11217
imp 11218 89
+ 10212 11213
= 17 11220
imp 11221 89
all 11222
imp 11223 89
imp 11224 89
imp 11219 11225
imp 11226 89
imp 11227 89
imp 10205 11228
imp 11229 89
imp 11230 89
imp 258 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
* 848 446
s 11240
+ 11241 1
= 11242 10317
imp 11243 89
all 11244
imp 11245 89
+ 10322 11240
= 17 11247
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
imp 11246 11252
imp 11253 89
imp 11254 89
imp 10315 11255
imp 11256 89
imp 11257 89
imp 258 11258
imp 11259 89
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
all 11264
imp 11265 89
= 7 459
imp 11267 89
all 11268
imp 11269 89
* 1 459
+ 11271 5
= 590 11272
imp 11273 89
all 11274
imp 11275 89
imp 11276 89
imp 11270 11277
imp 11278 89
imp 11279 277
imp 10312 11280
all 11281
all 11282
imp 11283 89
imp 11254 11284
imp 11285 89
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
all 11290
imp 606 277
imp 10387 11292
all 11293
all 11294
imp 11295 89
imp 10405 11296
imp 11297 89
imp 11298 89
all 11299
imp 11300 89
imp 11301 89
all 11302
imp 11303 89
* 380 17
= 798 767
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 764 11310
imp 11311 89
imp 11312 277
imp 758 11313
all 11314
all 11315
imp 11316 89
imp 754 11317
imp 11318 89
imp 11319 89
all 11320
imp 11321 89
imp 11322 89
all 11323
imp 11324 89
all 11325
all 11326
spec 790 5 2815
spec 11327 1 11328
spec 788 380 11329
spec 11304 11305 11330
* 1022 590
s 11332
+ 11333 1
= 11334 10392
imp 11335 89
all 11336
imp 11337 89
+ 10397 11332
= 17 11339
imp 11340 89
all 11341
imp 11342 89
imp 11343 89
imp 11338 11344
imp 11345 89
imp 11346 89
imp 10390 11347
imp 11348 89
imp 11349 89
imp 258 11350
imp 11351 89
imp 11352 89
all 11353
imp 11354 89
imp 11355 89
all 11356
imp 11357 89
* 1222 597
s 11359
+ 11360 1
= 11361 4614
imp 11362 89
all 11363
imp 11364 89
+ 4619 11359
= 17 11366
imp 11367 89
all 11368
imp 11369 89
imp 11370 89
imp 11365 11371
imp 11372 89
imp 11373 89
imp 4609 11374
imp 11375 89
imp 11376 89
imp 258 11377
imp 11378 89
imp 11379 89
all 11380
imp 11381 89
imp 11382 89
all 11383
imp 11384 89
= 112 251
imp 11386 89
all 11387
imp 11388 89
imp 11389 89
imp 249 11390
imp 11391 89
= 446 289
imp 11393 89
all 11394
imp 11395 89
imp 11396 89
imp 287 11397
imp 11398 89
imp 10602 11399
imp 10387 11400
all 11401
all 11402
= 112 11339
imp 11404 89
all 11405
imp 11406 89
imp 11407 89
imp 11338 11408
imp 11409 89
imp 11410 89
imp 11403 11411
imp 11412 89
imp 11413 89
imp 11392 11414
imp 11415 89
imp 11416 89
all 11417
imp 11418 89
spec 11383 5 2815
spec 11417 1 2815
= 243 11050
imp 11422 89
all 11423
imp 11424 89
+ 11055 51
= 127 11426
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
imp 11425 11431
imp 11432 89
= 313 848
imp 11434 89
all 11435
imp 11436 89
= 313 1022
imp 11438 89
all 11439
imp 11440 89
* 51 127
s 11442
= 7 11443
imp 11444 89
all 11445
imp 11446 89
* 1 11443
+ 11448 5
= 446 11449
imp 11450 89
all 11451
imp 11452 89
imp 11453 89
imp 11447 11454
imp 11455 89
imp 11456 11047
imp 11441 11457
spec 11282 0 2815
spec 11458 51 11459
spec 317 446 2815
mp 11437 11460 11461
mp 11433 11462 2815
mp 258 2815 11463
= 5 597
imp 11465 89
* 281 446
s 11467
= 280 11468
imp 11469 89
all 11470
imp 11471 89
* 1 11468
+ 11473 278
= 590 11474
imp 11475 89
all 11476
imp 11477 89
imp 11478 89
imp 11472 11479
imp 11480 89
+ 281 1
= 11482 1222
imp 11483 89
all 11484
imp 11485 89
+ 10719 1
= 11487 1187
imp 11488 89
all 11489
imp 11490 89
* 10719 590
s 11492
= 7 11493
imp 11494 89
all 11495
imp 11496 89
* 1 11493
+ 11498 5
= 597 11499
imp 11500 89
all 11501
imp 11502 89
imp 11503 89
imp 11497 11504
imp 11505 89
* 10719 127
s 11507
= 7 11508
imp 11509 89
all 11510
imp 11511 89
* 1 11508
+ 11513 5
= 446 11514
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
imp 11512 11519
imp 11520 89
imp 11506 11521
imp 11491 11522
imp 774 11279
imp 4606 11524
all 11525
spec 11526 6 2815
spec 11523 58 11527
= 11487 6
imp 11529 89
all 11530
imp 11531 89
imp 4138 11532
spec 175 6 2815
spec 11533 597 11534
mp 1116 11535 2815
mp 11486 11528 11536
= 740 798
imp 11538 89
all 11539
imp 11540 89
* 380 590
s 11542
= 7 11543
imp 11544 89
all 11545
imp 11546 89
* 1 11543
+ 11548 5
= 597 11549
imp 11550 89
all 11551
imp 11552 89
imp 11553 89
imp 11547 11554
imp 11555 89
= 10718 11493
imp 11557 89
all 11558
imp 11559 89
+ 11498 10039
= 597 11561
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 11560 11566
imp 11567 89
imp 11556 11568
imp 11541 11569
* 281 597
s 11571
= 280 11572
imp 11573 89
all 11574
imp 11575 89
* 1 11572
+ 11577 278
= 765 11578
imp 11579 89
all 11580
imp 11581 89
imp 11582 89
imp 11576 11583
imp 11584 89
imp 774 11585
imp 1218 11586
all 11587
spec 11588 5 2815
spec 11570 1 11589
mp 1116 11590 2815
all 11526
imp 1861 808
all 11593
all 11594
= 740 1187
imp 11596 89
all 11597
imp 11598 89
imp 699 11556
imp 11599 11600
imp 11595 11601
* 168 798
s 11603
= 7 11604
imp 11605 89
all 11606
imp 11607 89
* 1 11604
+ 11609 5
= 1036 11610
imp 11611 89
all 11612
imp 11613 89
imp 11614 89
imp 11608 11615
imp 11616 89
imp 11617 774
imp 1556 11618
all 11619
all 11620
imp 11279 774
imp 4606 11622
imp 11621 11623
all 11624
* 168 1036
s 11626
= 7 11627
imp 11628 89
all 11629
imp 11630 89
* 1 11627
+ 11632 5
= 1179 11633
imp 11634 89
all 11635
imp 11636 89
imp 11637 89
imp 11631 11638
imp 11639 89
imp 11640 807
imp 589 11641
all 11642
all 11643
imp 606 807
imp 815 11645
imp 11644 11646
all 11647
all 11648
* 168 1179
s 11650
= 7 11651
imp 11652 89
all 11653
imp 11654 89
* 1 11651
+ 11656 5
= 1084 11657
imp 11658 89
all 11659
imp 11660 89
imp 11661 89
imp 11655 11662
imp 11663 89
= 1036 599
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 596 11669
imp 11670 89
imp 11664 11671
imp 589 11672
all 11673
all 11674
= 765 718
imp 11676 89
all 11677
imp 11678 89
imp 11679 89
imp 716 11680
imp 11681 89
imp 11682 11617
imp 815 11683
imp 11675 11684
all 11685
all 11686
all 11687
* 168 1084
s 11689
= 7 11690
imp 11691 89
all 11692
imp 11693 89
* 1 11690
+ 11695 5
= 1047 11696
imp 11697 89
all 11698
imp 11699 89
imp 11700 89
imp 11694 11701
imp 11702 89
imp 11703 606
imp 589 11704
all 11705
all 11706
imp 822 11640
imp 815 11708
imp 11707 11709
all 11710
all 11711
all 11712
all 11713
= 1076 800
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 797 11719
imp 11720 89
imp 11721 606
imp 589 11722
all 11723
all 11724
= 1084 599
imp 11726 89
all 11727
imp 11728 89
imp 11729 89
imp 596 11730
imp 11731 89
imp 822 11732
imp 815 11733
imp 11725 11734
all 11735
all 11736
all 11737
all 11738
all 11739
spec 831 446 2815
spec 11740 127 11741
spec 11714 112 11742
spec 11688 17 11743
spec 11649 1022 11744
spec 11625 5 11745
spec 11602 1 11746
mp 11592 11747 2815
mp 10312 11748 2815
mp 277 11749 2815
mp 11279 11591 11750
mp 11481 11537 11751
intro 11752
= 25 765
imp 11754 89
all 11755
imp 11756 89
imp 3752 89
imp 11758 4138
imp 121 11759
spec 210 5 2815
spec 11760 597 11761
= 740 6
imp 11763 89
all 11764
imp 11765 89
imp 11766 121
spec 349 5 2815
spec 11767 597 11768
mp 10312 11769 2815
mp 11757 11762 11770
mp 11466 11771 2815
mp 1116 11753 11772
mp 296 2815 11773
intro 11774
* 6 17
s 11776
+ 11777 1
s 6
* 11779 127
s 11780
= 11778 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 11776
= 446 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
subst 3639 5 597 2815 3910
+ 1189 1
* 1865 127
s 11797
= 11796 11798
imp 11799 89
all 11800
imp 11801 89
* 1 11798
+ 11803 1188
= 446 11804
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
imp 11802 11809
imp 11810 89
= 7 4611
imp 11812 89
all 11813
imp 11814 89
* 1 4611
+ 11816 5
= 127 11817
imp 11818 89
all 11819
imp 11820 89
imp 11821 89
imp 11815 11822
imp 11823 89
= 1023 4611
imp 11825 89
all 11826
imp 11827 89
+ 11816 597
= 127 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11828 11834
imp 11835 89
= 2509 4641
imp 11837 89
all 11838
imp 11839 89
* 1 4641
+ 11841 765
= 446 11842
imp 11843 89
all 11844
imp 11845 89
imp 11846 89
imp 11840 11847
imp 11848 89
= 7 4641
imp 11850 89
all 11851
imp 11852 89
+ 11841 5
= 446 11854
imp 11855 89
all 11856
imp 11857 89
imp 11858 89
imp 11853 11859
imp 11860 89
imp 11861 9848
imp 11849 11862
= 169 4668
imp 11864 89
all 11865
imp 11866 89
* 1 4668
+ 11868 17
= 590 11869
imp 11870 89
all 11871
imp 11872 89
imp 11873 89
imp 11867 11874
imp 11875 89
= 7 4668
imp 11877 89
all 11878
imp 11879 89
+ 11868 5
= 590 11881
imp 11882 89
all 11883
imp 11884 89
imp 11885 89
imp 11880 11886
imp 11887 89
imp 11888 104
imp 11876 11889
all 11890
= 169 11543
imp 11892 89
all 11893
imp 11894 89
+ 11548 17
= 597 11896
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 11895 11901
imp 11902 89
imp 11556 104
imp 11903 11904
all 11905
all 11906
= 765 540
imp 11908 89
all 11909
imp 11910 89
imp 11911 89
imp 538 11912
imp 11913 89
= 765 692
imp 11915 89
all 11916
imp 11917 89
imp 11918 89
imp 691 11919
imp 11920 89
imp 11921 104
imp 11914 11922
all 11923
all 11924
all 11925
spec 705 112 2815
spec 11926 17 11927
spec 11907 597 11928
spec 11891 590 11929
spec 11863 1 11930
* 1222 446
s 11932
= 1023 11933
imp 11934 89
all 11935
imp 11936 89
* 1 11933
+ 11938 597
= 590 11939
imp 11940 89
all 11941
imp 11942 89
imp 11943 89
imp 11937 11944
imp 11945 89
= 2509 1222
imp 11947 89
all 11948
imp 11949 89
= 2712 1187
imp 11951 89
all 11952
imp 11953 89
* 1187 590
s 11955
= 7 11956
imp 11957 89
all 11958
imp 11959 89
* 1 11956
+ 11961 5
= 597 11962
imp 11963 89
all 11964
imp 11965 89
imp 11966 89
imp 11960 11967
imp 11968 89
imp 11969 11861
imp 11954 11970
spec 11526 597 2815
spec 11971 590 11972
spec 92 1022 2815
mp 11950 11973 11974
mp 11946 11975 2815
mp 11836 11931 11976
= 169 503
imp 11978 89
all 11979
imp 11980 89
* 1 503
+ 11982 17
= 446 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11981 11988
imp 11989 89
subst 11990 5 597 2815 2815
mp 11824 11977 11991
subst 11811 590 1 11992 2815
subst 11794 597 5 11795 11993
mp 296 2815 11994
intro 11995
mp 11466 11775 11996
intro 11997
dne 11998
intro 11999
intro 12000
gen 12001
gen 12002
mp 10315 2815 12003
mp 11254 12004 2815
intro 12005
mp 11257 11464 12006
intro 12007
mp 11260 11421 12008
intro 12009
mp 11419 11420 12010
intro 12011
intro 12012
mp 11283 2815 2815
intro 12014
intro 12015
mp 11285 2815 12016
intro 12017
dne 12018
mp 11283 12013 12019
intro 12020
mp 11254 2815 2815
intro 12022
intro 12023
mp 11285 2815 12024
intro 12025
dne 12026
mp 11254 12021 12027
intro 12028
mp 11286 12029 2815
mp 11385 2815 12030
intro 12031
gen 12032
mp 11288 2815 12033
intro 12034
dne 12035
mp 11358 2815 12036
intro 12037
gen 12038
mp 11291 11331 12039
intro 12040
dne 12041
intro 12042
mp 754 2815 2815
intro 12044
intro 12045
mp 837 2815 12046
intro 12047
dne 12048
mp 754 12043 12049
intro 12050
mp 835 2815 2815
intro 12052
intro 12053
mp 837 2815 12054
intro 12055
dne 12056
mp 835 12051 12057
intro 12058
mp 838 2815 2815
intro 12060
intro 12061
mp 840 2815 12062
intro 12063
dne 12064
mp 838 12059 12065
intro 12066
mp 840 2815 10998
intro 12068
dne 12069
mp 258 12067 12070
intro 12071
mp 841 12072 2815
mp 11266 2815 12073
intro 12074
gen 12075
mp 843 2815 12076
intro 12077
dne 12078
mp 11239 2815 12079
intro 12080
gen 12081
mp 846 2815 12082
intro 12083
dne 12084
intro 12085
gen 12086
gen 12087
mp 889 11212 12088
intro 12089
* 380 597
s 12091
= 7 12092
imp 12093 89
all 12094
imp 12095 89
* 1 12092
+ 12097 5
= 765 12098
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 12096 12103
imp 12104 89
imp 12105 89
all 12106
imp 807 89
all 12108
imp 12109 89
= 1036 270
imp 12111 89
all 12112
imp 12113 89
imp 12114 89
imp 268 12115
imp 12116 89
imp 12117 89
all 12118
imp 12119 89
all 12120
spec 417 590 2815
spec 12121 446 12122
spec 12110 5 12123
= 169 12092
imp 12125 89
all 12126
imp 12127 89
+ 12097 17
= 765 12129
imp 12130 89
all 12131
imp 12132 89
imp 12133 89
imp 12128 12134
imp 12135 89
* 636 765
s 12137
= 7 12138
imp 12139 89
all 12140
imp 12141 89
* 1 12138
+ 12143 5
= 798 12144
imp 12145 89
all 12146
imp 12147 89
imp 12148 89
imp 12142 12149
imp 12150 89
* 636 590
s 12152
= 169 12153
imp 12154 89
all 12155
imp 12156 89
* 1 12153
+ 12158 17
= 597 12159
imp 12160 89
all 12161
imp 12162 89
imp 12163 89
imp 12157 12164
imp 12165 89
= 7 12153
imp 12167 89
all 12168
imp 12169 89
+ 12158 5
= 597 12171
imp 12172 89
all 12173
imp 12174 89
imp 12175 89
imp 12170 12176
imp 12177 89
imp 12178 104
imp 12166 12179
* 638 597
s 12181
= 169 12182
imp 12183 89
all 12184
imp 12185 89
* 1 12182
+ 12187 17
= 765 12188
imp 12189 89
all 12190
imp 12191 89
imp 12192 89
imp 12186 12193
imp 12194 89
= 7 12182
imp 12196 89
all 12197
imp 12198 89
+ 12187 5
= 765 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12199 12205
imp 12206 89
imp 12207 104
imp 12195 12208
all 12209
* 380 765
s 12211
= 169 12212
imp 12213 89
all 12214
imp 12215 89
* 1 12212
+ 12217 17
= 798 12218
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
imp 12216 12223
imp 12224 89
= 7 12212
imp 12226 89
all 12227
imp 12228 89
+ 12217 5
= 798 12230
imp 12231 89
all 12232
imp 12233 89
imp 12234 89
imp 12229 12235
imp 12236 89
imp 12237 104
imp 12225 12238
all 12239
all 12240
= 1036 540
imp 12242 89
all 12243
imp 12244 89
imp 12245 89
imp 538 12246
imp 12247 89
= 1036 692
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 691 12253
imp 12254 89
imp 12255 104
imp 12248 12256
all 12257
all 12258
all 12259
spec 705 446 2815
spec 12260 127 12261
spec 12241 17 12262
spec 12210 1 12263
spec 12180 5 12264
imp 12151 12178
imp 1550 12266
imp 758 11618
all 12268
spec 12269 17 2815
spec 12267 1 12270
mp 1855 12271 2815
mp 12105 12272 2815
mp 10717 12265 12273
mp 10886 12274 2815
subst 12151 1 5 12275 2815
mp 12136 2815 12276
intro 12277
gen 12278
mp 12107 12124 12279
intro 12280
dne 12281
intro 12282
intro 12283
intro 12284
gen 12285
gen 12286
gen 12287
gen 12288
gen 12289
gen 12290
gen 12291
mp 832 12090 12292
intro 12293
imp 445 365
imp 326 12295
all 12296
+ 446 17
+ 12298 1
= 12299 5
imp 12300 89
all 12301
imp 12302 89
imp 12303 89
imp 12297 12304
imp 12305 89
imp 12306 89
imp 326 12307
imp 12308 89
imp 12309 89
all 12310
+ 1312 1
= 12312 5
imp 12313 89
all 12314
imp 12315 89
imp 12316 89
imp 368 12317
imp 12318 89
imp 12319 89
imp 326 12320
imp 12321 89
imp 12322 89
all 12323
imp 12324 89
spec 378 113 2815
spec 12325 5 12326
imp 807 277
imp 948 12328
all 12329
all 12330
imp 12331 89
imp 1004 12332
imp 12333 89
imp 12334 89
all 12335
imp 12336 89
imp 12337 89
all 12338
imp 12339 89
imp 774 725
imp 758 12341
all 12342
all 12343
imp 12344 89
all 12345
= 2133 5
imp 12347 89
all 12348
imp 12349 89
imp 3375 365
imp 326 12351
all 12352
= 1030 5
imp 12354 89
all 12355
imp 12356 89
imp 807 725
imp 948 12358
all 12359
all 12360
imp 12361 89
all 12362
imp 12363 89
imp 12357 12364
imp 12353 12365
imp 326 12366
imp 11617 725
imp 589 12368
all 12369
all 12370
imp 12371 89
all 12372
imp 12373 89
imp 8914 12374
imp 368 12375
imp 326 12376
all 12377
= 1179 599
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 596 12383
imp 12384 89
imp 12385 725
imp 589 12386
all 12387
all 12388
imp 12389 89
all 12390
imp 12391 89
imp 10764 12392
imp 368 12393
imp 326 12394
all 12395
all 12396
spec 738 127 2815
spec 12397 112 12398
spec 12378 17 12399
spec 12367 1 12400
mp 326 12401 2815
mp 12297 12402 2815
= 2133 12298
imp 12404 89
all 12405
imp 12406 89
= 1030 1312
imp 12408 89
all 12409
imp 12410 89
imp 12316 12357
imp 12411 12412
= 2515 17
imp 12414 89
all 12415
imp 12416 89
imp 108 8914
imp 12417 12418
all 12419
spec 125 127 2815
spec 12420 6003 12421
spec 12413 1 12422
= 6003 6003
spec 12405 5 2815
refl 6003
law 12426
mp 12424 12425 12427
intro 12428
mp 12407 12423 12429
mp 12303 12430 2815
mp 12350 12403 12431
imp 11617 277
imp 1116 12433
all 12434
all 12435
imp 12436 89
imp 4219 12437
imp 12438 89
imp 12439 89
all 12440
imp 12441 89
imp 12442 89
all 12443
imp 12444 89
= 637 11170
imp 12446 89
all 12447
imp 12448 89
* 1 11170
+ 12450 127
= 5 12451
imp 12452 89
all 12453
imp 12454 89
imp 12455 89
imp 12449 12456
imp 12457 89
= 127 11272
imp 12459 89
all 12460
imp 12461 89
imp 12462 89
imp 11270 12463
imp 12464 89
= 112 11272
imp 12466 89
all 12467
imp 12468 89
imp 12469 89
imp 11270 12470
imp 12471 89
imp 12465 12472
imp 948 12473
all 12474
all 12475
imp 12476 89
imp 12458 12477
imp 12478 89
imp 12479 89
all 12480
imp 3375 494
imp 326 12482
all 12483
imp 3002 575
imp 326 12485
all 12486
* 848 127
s 12488
= 169 12489
imp 12490 89
all 12491
imp 12492 89
* 1 12489
+ 12494 17
= 5 12495
imp 12496 89
all 12497
imp 12498 89
imp 12499 89
imp 12493 12500
imp 12501 89
= 446 599
imp 12503 89
all 12504
imp 12505 89
imp 12506 89
imp 596 12507
imp 12508 89
imp 12509 613
imp 1116 12510
all 12511
all 12512
imp 12513 89
imp 12502 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
imp 361 12519
imp 12487 12520
imp 571 12521
imp 361 450
imp 326 12523
all 12524
= 5 10879
imp 12526 89
all 12527
imp 12528 89
imp 12529 89
imp 10878 12530
imp 12531 89
= 590 767
imp 12533 89
all 12534
imp 12535 89
imp 12536 89
imp 764 12537
imp 12538 89
= 112 767
imp 12540 89
all 12541
imp 12542 89
imp 12543 89
imp 764 12544
imp 12545 89
imp 12539 12546
imp 589 12547
all 12548
all 12549
imp 12550 89
imp 12532 12551
imp 12552 89
imp 12553 89
all 12554
imp 12555 89
imp 445 12556
imp 12525 12557
imp 441 12558
all 12559
spec 629 1 2815
spec 628 5 12561
spec 12560 112 12562
spec 12522 17 12563
mp 322 12564 2815
mp 12484 12565 2815
= 12312 17
imp 12567 89
all 12568
imp 12569 89
= 113 1312
imp 12571 89
all 12572
imp 12573 89
= 128 3500
imp 12575 89
all 12576
imp 12577 89
+ 3500 1
= 12579 5
imp 12580 89
all 12581
imp 12582 89
imp 12583 710
imp 12578 12584
= 2133 17
imp 12586 89
all 12587
imp 12588 89
imp 108 12350
imp 12589 12590
all 12591
spec 125 17 2815
spec 12592 12298 12593
spec 12585 5 12594
+ 17 446
= 12596 12298
spec 12572 446 2815
+ 1 112
= 113 12599
spec 15 17 2815
spec 12600 446 12601
mp 12597 12598 12602
intro 12603
mp 12574 12595 12604
mp 12570 12605 2815
mp 117 12566 12606
= 2127 1706
imp 12608 89
all 12609
imp 12610 89
+ 1711 590
= 17 12612
imp 12613 89
all 12614
imp 12615 89
imp 12616 89
imp 12611 12617
imp 12618 89
imp 11640 277
imp 1701 12620
all 12621
all 12622
imp 12623 89
imp 12619 12624
imp 12625 89
imp 12626 89
all 12627
imp 12628 89
imp 12629 89
all 12630
imp 12631 89
spec 12630 1 2815
imp 807 12472
imp 948 12634
all 12635
all 12636
imp 12637 89
imp 12458 12638
imp 12639 89
spec 12440 17 2815
mp 12458 2815 2815
= 446 11549
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
imp 11547 12647
imp 12648 89
= 127 11549
imp 12650 89
all 12651
imp 12652 89
imp 12653 89
imp 11547 12654
imp 12655 89
imp 12649 12656
imp 3278 12657
= 446 767
imp 12659 89
all 12660
imp 12661 89
imp 12662 89
imp 764 12663
imp 12664 89
imp 12539 12665
imp 1701 12666
all 12667
spec 12668 5 2815
spec 12658 1 12669
mp 948 12670 2815
* 380 798
s 12672
= 7 12673
imp 12674 89
all 12675
imp 12676 89
* 1 12673
+ 12678 5
= 1036 12679
imp 12680 89
all 12681
imp 12682 89
imp 12683 89
imp 12677 12684
imp 12685 89
imp 12686 12649
imp 3278 12687
imp 11640 12539
imp 1701 12689
all 12690
spec 12691 5 2815
spec 12688 1 12692
mp 948 12693 2815
mp 807 12694 2815
mp 12465 12671 12695
intro 12696
intro 12697
gen 12698
gen 12699
mp 12637 12642 12700
intro 12701
mp 12640 12641 12702
intro 12703
mp 12442 12633 12704
intro 12705
intro 12706
mp 12476 2815 2815
intro 12708
intro 12709
mp 12478 2815 12710
intro 12711
dne 12712
mp 12476 12707 12713
intro 12714
intro 12642
intro 12716
mp 12478 2815 12717
intro 12718
dne 12719
mp 12458 12715 12720
intro 12721
mp 12479 12722 2815
mp 12632 2815 12723
intro 12724
gen 12725
mp 12481 12607 12726
intro 12727
dne 12728
mp 12445 2815 12729
intro 12730
gen 12731
mp 12346 12432 12732
intro 12733
dne 12734
intro 12735
mp 12303 2815 2815
intro 12737
intro 12738
mp 12305 2815 12739
intro 12740
dne 12741
mp 12303 12736 12742
intro 12743
mp 12297 2815 2815
intro 12745
intro 12746
mp 12305 2815 12747
intro 12748
dne 12749
mp 12297 12744 12750
intro 12751
mp 12306 2815 2815
intro 12753
intro 12754
mp 12308 2815 12755
intro 12756
dne 12757
mp 12306 12752 12758
intro 12759
mp 326 2815 2815
intro 12761
intro 12762
mp 12308 2815 12763
intro 12764
dne 12765
mp 326 12760 12766
intro 12767
mp 12309 12768 2815
mp 12340 2815 12769
intro 12770
gen 12771
mp 12311 12327 12772
intro 12773
dne 12774
gen 12775
gen 12776
gen 12777
gen 12778
mp 791 12294 12779
intro 12780
= 169 127
imp 12782 89
all 12783
imp 12784 89
imp 774 12472
imp 12785 12786
all 12787
all 12788
imp 12789 89
all 12790
imp 12791 89
imp 361 12792
all 12793
spec 12793 5 2815
spec 92 5 2815
mp 4169 12795 12796
intro 12797
= 169 636
imp 12799 89
all 12800
imp 12801 89
imp 12802 12786
all 12803
all 12804
imp 12805 89
all 12806
imp 12807 89
imp 501 12808
imp 12793 12809
all 12810
= 2 17
imp 12812 89
all 12813
imp 12814 89
imp 262 726
all 12816
all 12817
imp 12818 89
all 12819
imp 12820 89
imp 12815 12821
ind 12793
= 0 270
imp 12824 89
all 12825
imp 12826 89
imp 12827 89
imp 268 12828
imp 12829 89
imp 11279 12830
imp 262 12831
all 12832
all 12833
spec 12819 0 2815
= 740 0
imp 12836 89
all 12837
imp 12838 89
imp 97 4138
imp 12839 12840
spec 4147 0 4148
spec 12841 5 12842
mp 262 12843 2815
spec 97 5 2815
mp 12815 12844 12845
mp 4133 4134 12846
intro 12847
dne 12848
intro 12849
intro 12850
gen 12851
gen 12852
mp 12834 12835 12853
intro 12854
intro 12855
mp 12822 12823 12856
mp 361 2815 2815
= 169 638
imp 12859 89
all 12860
imp 12861 89
imp 807 613
imp 12862 12863
all 12864
all 12865
imp 12866 89
all 12867
imp 12868 89
imp 11556 89
all 12870
imp 774 89
all 12872
imp 12873 89
= 798 270
imp 12875 89
all 12876
imp 12877 89
imp 12878 89
imp 268 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
all 12884
spec 417 446 2815
spec 12885 127 12886
spec 12874 5 12887
imp 11617 12546
imp 852 12889
all 12890
all 12891
imp 12892 89
all 12893
imp 12894 89
* 636 446
s 12896
= 169 12897
imp 12898 89
all 12899
imp 12900 89
* 1 12897
+ 12902 17
= 5 12903
imp 12904 89
all 12905
imp 12906 89
imp 12907 89
imp 12901 12908
imp 12909 89
imp 12665 12546
imp 758 12911
all 12912
all 12913
imp 12914 89
imp 12910 12915
imp 12916 89
imp 12917 89
all 12918
= 313 446
imp 12920 89
all 12921
imp 12922 89
= 59 590
imp 12924 89
all 12925
imp 12926 89
imp 3375 12927
imp 326 12928
all 12929
* 638 590
s 12931
= 169 12932
imp 12933 89
all 12934
imp 12935 89
* 1 12932
+ 12937 17
= 5 12938
imp 12939 89
all 12940
imp 12941 89
imp 12942 89
imp 12936 12943
imp 12944 89
= 590 800
imp 12946 89
all 12947
imp 12948 89
imp 12949 89
imp 797 12950
imp 12951 89
= 112 800
imp 12953 89
all 12954
imp 12955 89
imp 12956 89
imp 797 12957
imp 12958 89
imp 12952 12959
imp 948 12960
all 12961
all 12962
imp 12963 89
imp 12945 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 3375 12969
imp 12930 12970
imp 12923 12971
= 313 590
imp 12973 89
all 12974
imp 12975 89
= 59 597
imp 12977 89
all 12978
imp 12979 89
imp 361 12980
imp 326 12981
all 12982
= 5 12129
imp 12984 89
all 12985
imp 12986 89
imp 12987 89
imp 12128 12988
imp 12989 89
= 597 11610
imp 12991 89
all 12992
imp 12993 89
imp 12994 89
imp 11608 12995
imp 12996 89
= 112 11610
imp 12998 89
all 12999
imp 13000 89
imp 13001 89
imp 11608 13002
imp 13003 89
imp 12997 13004
imp 589 13005
all 13006
all 13007
imp 13008 89
imp 12990 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
imp 3002 13014
imp 12983 13015
imp 12976 13016
all 13017
= 765 599
imp 13019 89
all 13020
imp 13021 89
imp 13022 89
imp 596 13023
imp 13024 89
imp 13025 613
imp 589 13026
all 13027
all 13028
imp 13029 89
imp 585 13030
imp 13031 89
imp 13032 89
all 13033
imp 13034 89
imp 361 13035
imp 578 13036
imp 571 13037
all 13038
all 13039
spec 629 5 2815
spec 13040 112 13041
spec 13018 17 13042
spec 12972 1 13043
mp 441 13044 2815
= 8 597
imp 13046 89
all 13047
imp 13048 89
imp 13049 12927
imp 326 13050
spec 13051 1 2815
mp 326 13052 2815
= 128 590
imp 13054 89
all 13055
imp 13056 89
= 25 446
imp 13058 89
all 13059
imp 13060 89
imp 12350 108
imp 13061 13062
spec 125 1 2815
spec 124 112 13064
spec 13063 446 13065
mp 445 13066 2815
mp 13057 13067 2815
mp 3002 13053 13068
intro 13069
intro 13070
gen 13071
mp 453 13045 13072
= 2515 127
imp 13074 89
all 13075
imp 13076 89
imp 10764 108
imp 11757 13078
spec 124 590 13064
spec 13079 112 13080
* 636 597
s 13082
= 7 13083
imp 13084 89
all 13085
imp 13086 89
* 1 13083
+ 13088 5
= 765 13089
imp 13090 89
all 13091
imp 13092 89
imp 13093 89
imp 13087 13094
imp 13095 89
= 8 765
imp 13097 89
all 13098
imp 13099 89
imp 13096 13100
= 8 798
imp 13102 89
all 13103
imp 13104 89
imp 807 13105
all 13106
= 8 1036
imp 13108 89
all 13109
imp 13110 89
imp 12117 13111
all 13112
all 13113
spec 634 590 2815
spec 13114 446 13115
spec 13107 17 13116
spec 13101 1 13117
mp 11556 13118 2815
mp 13049 13081 13119
mp 13077 13120 2815
mp 445 13073 13121
imp 11640 12959
imp 10202 13123
all 13124
all 13125
imp 13126 89
all 13127
imp 13128 89
spec 13127 1 2815
= 5 446
imp 13131 89
= 740 597
imp 13133 89
all 13134
imp 13135 89
= 590 12230
imp 13137 89
all 13138
imp 13139 89
imp 13140 89
imp 12229 13141
imp 13142 89
= 127 12230
imp 13144 89
all 13145
imp 13146 89
imp 13147 89
imp 12229 13148
imp 13149 89
imp 13143 13150
imp 13136 13151
= 446 11610
imp 13153 89
all 13154
imp 13155 89
imp 13156 89
imp 11608 13157
imp 13158 89
imp 12997 13159
imp 1116 13160
all 13161
spec 13162 5 2815
spec 13152 1 13163
mp 758 13164 2815
* 380 1036
s 13166
= 7 13167
imp 13168 89
all 13169
imp 13170 89
* 1 13167
+ 13172 5
= 1179 13173
imp 13174 89
all 13175
imp 13176 89
imp 13177 89
imp 13171 13178
imp 13179 89
imp 13180 13143
imp 13136 13181
imp 11664 12997
imp 1116 13183
all 13184
spec 13185 5 2815
spec 13182 1 13186
mp 758 13187 2815
mp 11617 13188 2815
mp 12665 13165 13189
intro 13190
spec 11760 446 11761
spec 11767 446 11768
mp 852 13193 2815
mp 3924 13192 13194
mp 13132 13195 2815
mp 758 13191 13196
mp 12546 2815 13197
intro 13198
* 6 765
s 13200
= 169 13201
imp 13202 89
all 13203
imp 13204 89
* 1 13201
+ 13206 17
= 127 13207
imp 13208 89
all 13209
imp 13210 89
imp 13211 89
imp 13205 13212
imp 13213 89
subst 3639 5 446 2815 3910
* 848 798
s 13216
= 7 13217
imp 13218 89
all 13219
imp 13220 89
* 1 13217
+ 13222 5
= 1036 13223
imp 13224 89
all 13225
imp 13226 89
imp 13227 89
imp 13221 13228
imp 13229 89
* 1022 765
s 13231
= 7 13232
imp 13233 89
all 13234
imp 13235 89
* 1 13232
+ 13237 5
= 127 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13236 13243
imp 13244 89
= 637 13217
imp 13246 89
all 13247
imp 13248 89
+ 13222 127
= 1036 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13249 13255
imp 13256 89
* 1022 1036
s 13258
= 1046 13259
imp 13260 89
all 13261
imp 13262 89
* 1 13259
+ 13264 446
= 1179 13265
imp 13266 89
all 13267
imp 13268 89
imp 13269 89
imp 13263 13270
imp 13271 89
= 7 13259
imp 13273 89
all 13274
imp 13275 89
+ 13264 5
= 1179 13277
imp 13278 89
all 13279
imp 13280 89
imp 13281 89
imp 13276 13282
imp 13283 89
imp 13284 9181
imp 13272 13285
* 1222 1179
s 13287
= 169 13288
imp 13289 89
all 13290
imp 13291 89
* 1 13288
+ 13293 17
= 1084 13294
imp 13295 89
all 13296
imp 13297 89
imp 13298 89
imp 13292 13299
imp 13300 89
= 7 13288
imp 13302 89
all 13303
imp 13304 89
+ 13293 5
= 1084 13306
imp 13307 89
all 13308
imp 13309 89
imp 13310 89
imp 13305 13311
imp 13312 89
imp 13313 104
imp 13301 13314
all 13315
* 380 1084
s 13317
= 169 13318
imp 13319 89
all 13320
imp 13321 89
* 1 13318
+ 13323 17
= 1047 13324
imp 13325 89
all 13326
imp 13327 89
imp 13328 89
imp 13322 13329
imp 13330 89
= 7 13318
imp 13332 89
all 13333
imp 13334 89
+ 13323 5
= 1047 13336
imp 13337 89
all 13338
imp 13339 89
imp 13340 89
imp 13335 13341
imp 13342 89
imp 13343 104
imp 13331 13344
all 13345
all 13346
= 1076 540
imp 13348 89
all 13349
imp 13350 89
imp 13351 89
imp 538 13352
imp 13353 89
= 1076 692
imp 13355 89
all 13356
imp 13357 89
imp 13358 89
imp 691 13359
imp 13360 89
imp 13361 104
imp 13354 13362
all 13363
all 13364
all 13365
spec 705 798 2815
spec 13366 765 13367
spec 13347 446 13368
spec 13316 112 13369
spec 13286 1 13370
mp 13257 13371 2815
mp 13230 13372 2815
subst 13245 112 1 13373 2815
intro 13374
* 6 1036
s 13376
= 169 13377
imp 13378 89
all 13379
imp 13380 89
* 1 13377
+ 13382 17
= 1179 13383
imp 13384 89
all 13385
imp 13386 89
imp 13387 89
imp 13381 13388
imp 13389 89
subst 9888 446 5 13215 9949
subst 13390 5 446 13391 2815
mp 13230 13375 13392
subst 13214 446 5 13215 13393
mp 12546 2815 13394
intro 13395
mp 13132 13199 13396
intro 13397
dne 13398
intro 13399
intro 13400
gen 13401
gen 13402
mp 12892 13130 13403
intro 13404
intro 13405
mp 12914 2815 2815
intro 13407
intro 13408
mp 12916 2815 13409
intro 13410
dne 13411
mp 12914 13406 13412
intro 13413
mp 12910 2815 2815
intro 13415
intro 13416
mp 12916 2815 13417
intro 13418
dne 13419
mp 12910 13414 13420
intro 13421
mp 12917 13422 2815
mp 13129 2815 13423
intro 13424
gen 13425
mp 12919 13122 13426
intro 13427
dne 13428
mp 12895 2815 13429
intro 13430
gen 13431
mp 12871 12888 13432
intro 13433
dne 13434
mp 12869 2815 13435
intro 13436
gen 13437
mp 12791 12858 13438
intro 13439
dne 13440
intro 13441
= 25 168
imp 13443 89
all 13444
imp 13445 89
imp 186 108
imp 13446 13447
spec 124 193 13064
spec 13448 17 13449
spec 102 1 2815
mp 102 13450 13451
mp 501 13452 2815
mp 361 13442 13453
intro 13454
intro 13455
gen 13456
mp 12811 12857 13457
mp 12794 12798 13458
intro 13459
intro 13460
intro 13461
gen 13462
gen 13463
gen 13464
gen 13465
mp 739 12781 13466
intro 13467
+ 548 5
= 13469 446
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 691 13474
imp 13475 89
+ 548 17
= 13477 446
imp 13478 89
all 13479
imp 13480 89
imp 13481 89
imp 538 13482
imp 13483 89
= 740 12897
imp 13485 89
all 13486
imp 13487 89
* 12897 1
+ 13489 112
= 13490 590
imp 13491 89
all 13492
imp 13493 89
imp 13494 89
imp 13488 13495
imp 13496 89
= 7 12897
imp 13498 89
all 13499
imp 13500 89
+ 13489 5
= 13502 590
imp 13503 89
all 13504
imp 13505 89
imp 13506 89
imp 13501 13507
imp 13508 89
imp 13509 3752
imp 13497 13510
* 12932 1
+ 13512 17
= 13513 597
imp 13514 89
all 13515
imp 13516 89
imp 13517 89
imp 12936 13518
imp 13519 89
= 7 12932
imp 13521 89
all 13522
imp 13523 89
+ 13512 5
= 13525 597
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 13524 13530
imp 13531 89
imp 13532 104
imp 13520 13533
all 13534
= 662 765
imp 13536 89
all 13537
imp 13538 89
imp 13539 89
imp 661 13540
imp 13541 89
= 386 765
imp 13543 89
all 13544
imp 13545 89
imp 13546 89
imp 384 13547
imp 13548 89
imp 13549 104
imp 13542 13550
all 13551
all 13552
spec 681 127 2815
spec 13553 263 13554
spec 13535 5 13555
spec 13511 1 13556
+ 12902 5
= 590 13558
imp 13559 89
all 13560
imp 13561 89
imp 13562 89
imp 13501 13563
imp 13564 89
imp 13565 13509
* 592 1
+ 13567 5
= 13568 597
imp 13569 89
all 13570
imp 13571 89
imp 13572 89
imp 596 13573
imp 13574 89
imp 606 13575
all 13576
= 765 270
imp 13578 89
all 13579
imp 13580 89
imp 13581 89
imp 268 13582
imp 13583 89
= 400 765
imp 13585 89
all 13586
imp 13587 89
imp 13588 89
imp 268 13589
imp 13590 89
imp 13584 13591
all 13592
all 13593
spec 686 127 2815
spec 13594 112 13595
spec 13577 17 13596
spec 13566 5 13597
mp 547 13598 2815
mp 13484 13557 13599
spec 13566 1 13597
mp 699 13601 2815
mp 13476 13600 13602
intro 13603
intro 13604
gen 13605
gen 13606
gen 13607
gen 13608
gen 13609
mp 706 13468 13610
intro 13611
mp 268 2815 2815
intro 13613
intro 13614
mp 276 2815 13615
intro 13616
dne 13617
mp 268 2815 13618
mp 274 2815 2815
intro 13620
intro 13621
mp 276 2815 13622
intro 13623
dne 13624
spec 13479 1 2815
* 506 5
+ 13627 17
= 13628 1
subst 9953 127 270 2815 10091
= 13628 42
= 548 539
spec 66 264 2815
spec 13632 1 13633
refl 400
law 13635
subst 13631 399 269 13634 13636
subst 13629 270 127 13630 13637
mp 401 13626 13638
intro 13639
mp 13481 2815 13640
intro 13641
gen 13642
mp 273 13625 13643
intro 13644
dne 13645
mp 404 13619 13646
intro 13647
intro 13648
gen 13649
gen 13650
gen 13651
gen 13652
mp 687 13612 13653
intro 13654
imp 648 89
all 13656
+ 643 17
= 644 13658
= 2861 12599
imp 13660 9116
spec 10075 17 10076
spec 13661 643 13662
+ 5826 127
= 13664 1
+ 4598 112
+ 5826 112
= 13666 13667
imp 361 3752
imp 121 13669
spec 214 5 2815
spec 13670 1 13671
= 740 638
imp 13673 89
all 13674
imp 13675 89
= 637 848
imp 13677 89
all 13678
imp 13679 89
+ 952 112
= 13681 590
+ 4598 127
= 13683 590
imp 13684 204
imp 13682 13685
imp 13680 13686
= 1046 1022
imp 13688 89
all 13689
imp 13690 89
+ 1120 127
= 13692 597
+ 6768 446
= 13694 597
imp 13695 204
imp 13693 13696
imp 13691 13697
all 13698
= 2127 1222
imp 13700 89
all 13701
imp 13702 89
+ 1705 446
= 13704 765
+ 6086 17
= 13706 765
imp 13707 204
imp 13705 13708
imp 13703 13709
all 13710
all 13711
+ 1223 112
= 13713 798
* 1222 1
+ 13715 17
= 13716 798
imp 13717 204
imp 13714 13718
imp 2652 13719
all 13720
all 13721
all 13722
= 644 1036
= 647 1036
imp 13725 204
imp 13724 13726
imp 642 13727
all 13728
all 13729
all 13730
all 13731
spec 656 446 2815
spec 13732 127 13733
spec 13723 17 13734
spec 13712 112 13735
spec 13699 1 13736
spec 13687 5 13737
mp 13676 13738 2815
mp 648 13739 2815
mp 645 13740 2815
mp 108 13672 13741
= 13664 590
= 13666 590
imp 13744 361
imp 13743 13745
imp 2034 13746
+ 1120 446
= 13748 597
+ 6768 127
= 13750 597
imp 13751 204
imp 13749 13752
imp 2260 13753
all 13754
+ 1705 590
= 13756 765
imp 13757 13708
imp 2421 13758
all 13759
all 13760
spec 13723 112 13734
spec 13761 17 13762
spec 13755 5 13763
spec 13747 1 13764
mp 642 13765 2815
mp 645 13766 2815
mp 648 13767 2815
mp 204 13742 13768
subst 3639 5 1 13769 3910
subst 3913 1 5 13770 3966
refl 13658
law 13772
subst 13668 5 1 13771 13773
= 1 13681
refl 647
law 13776
subst 13775 647 446 2815 13777
subst 9937 647 13658 13774 13778
subst 13665 446 13658 13779 2815
mp 13659 13663 13780
mp 3354 2815 13781
intro 13782
gen 13783
mp 13657 2815 13784
intro 13785
dne 13786
mp 37 2815 13787
intro 13788
gen 13789
mp 665 2815 13790
intro 13791
dne 13792
intro 13793
mp 673 2815 2815
intro 13795
intro 13796
mp 675 2815 13797
intro 13798
dne 13799
mp 673 13794 13800
intro 13801
mp 384 2815 2815
intro 13803
intro 13804
mp 675 2815 13805
intro 13806
dne 13807
mp 384 13802 13808
intro 13809
mp 676 13810 2815
intro 13811
mp 666 2815 2815
intro 13813
intro 13814
mp 668 2815 13815
intro 13816
dne 13817
mp 666 13812 13818
intro 13819
mp 661 2815 2815
intro 13821
intro 13822
mp 668 2815 13823
intro 13824
dne 13825
mp 661 13820 13826
intro 13827
mp 669 13828 2815
intro 13829
intro 13830
gen 13831
gen 13832
gen 13833
gen 13834
mp 682 13655 13835
intro 13836
s 13664
+ 13838 1
= 13839 13664
imp 13840 89
all 13841
imp 13842 89
spec 181 644 2815
+ 13681 1
= 13845 13664
imp 13846 89
all 13847
imp 13848 89
= 13839 13681
imp 13850 89
all 13851
imp 13852 89
+ 5829 446
s 13854
+ 13855 1
+ 5825 127
= 13856 13857
imp 13858 89
all 13859
imp 13860 89
+ 13857 1
= 13862 5
imp 13863 89
all 13864
imp 13865 89
= 13856 5
imp 13867 89
all 13868
imp 13869 89
imp 13866 13870
imp 13861 13871
* 1022 127
+ 13873 590
s 13874
+ 13875 1
= 13876 17
imp 13877 89
all 13878
imp 13879 89
= 13876 5
imp 13881 89
all 13882
imp 13883 89
imp 108 13884
imp 13880 13885
all 13886
s 644
spec 125 13888 2815
spec 13887 647 13889
spec 13872 644 13890
+ 5826 638
+ 13892 1
= 13893 13681
imp 13894 89
all 13895
imp 13896 89
= 13839 13892
imp 13898 89
all 13899
imp 13900 89
+ 5829 848
= 13856 13902
imp 13903 89
all 13904
imp 13905 89
+ 13902 1
= 13907 5
imp 13908 89
all 13909
imp 13910 89
imp 13911 13870
imp 13906 13912
+ 643 636
spec 13887 13914 13889
spec 13913 647 13915
+ 5826 636
+ 13917 1
= 13918 13892
imp 13919 89
all 13920
imp 13921 89
= 13839 13917
imp 13923 89
all 13924
imp 13925 89
+ 5829 638
= 13856 13927
imp 13928 89
all 13929
imp 13930 89
+ 13927 1
= 13932 5
imp 13933 89
all 13934
imp 13935 89
imp 13936 13870
imp 13931 13937
+ 643 380
spec 13887 13939 13889
spec 13938 13914 13940
= 13888 13939
= 13838 1
imp 13943 13870
spec 110 13888 2815
spec 13944 13939 13945
= 1 13917
addS 643 112
law 13948
refl 13939
law 13950
subst 13947 13939 13888 13949 13951
mp 13942 13946 13952
mp 13926 13941 13953
+ 5826 1
= 13955 5826
imp 13956 89
all 13957
imp 13958 89
+ 5829 1
= 13960 5829
imp 13961 89
all 13962
imp 13963 89
+ 5829 5
= 13932 13965
imp 13966 89
all 13967
imp 13968 89
imp 3370 13969
imp 13964 13970
+ 13873 1
= 13972 13873
imp 13973 89
all 13974
imp 13975 89
+ 13873 17
+ 13977 1
+ 13873 5
= 13978 13979
imp 13980 89
all 13981
imp 13982 89
imp 108 13983
imp 13976 13984
all 13985
+ 11932 1
= 13987 112
imp 13988 89
all 13989
imp 13990 89
+ 11932 17
+ 13992 1
= 13993 135
imp 13994 89
all 13995
imp 13996 89
imp 108 13997
imp 13991 13998
all 13999
all 14000
spec 144 643 2815
spec 14001 643 14002
spec 13986 380 14003
spec 13971 636 14004
spec 92 643 2815
mp 13959 14005 14006
mp 642 14007 2815
mp 13922 13954 14008
mp 13901 13916 14009
+ 952 1
= 14011 13681
imp 14012 89
all 14013
imp 14014 89
= 13893 952
imp 14016 89
all 14017
imp 14018 89
= 13907 5825
imp 14020 89
all 14021
imp 14022 89
+ 5825 1
= 14024 5
imp 14025 89
all 14026
imp 14027 89
imp 14028 13911
imp 14023 14029
+ 13873 1022
+ 14031 1
= 14032 17
imp 14033 89
all 14034
imp 14035 89
= 14032 5
imp 14037 89
all 14038
imp 14039 89
imp 108 14040
imp 14036 14041
all 14042
spec 125 13914 2815
spec 14043 646 14044
spec 14030 647 14045
* 638 168
+ 14047 1
= 14048 952
imp 14049 89
all 14050
imp 14051 89
= 13893 14047
imp 14053 89
all 14054
imp 14055 89
* 848 380
= 13907 14057
imp 14058 89
all 14059
imp 14060 89
+ 14057 1
= 14062 5
imp 14063 89
all 14064
imp 14065 89
imp 14066 13911
imp 14061 14067
* 636 6
spec 14043 14069 14044
spec 14068 646 14070
= 13914 14069
= 13892 1
imp 14073 13911
spec 110 13914 2815
spec 14074 14069 14075
= 1 14047
mulS 636 5
law 14078
refl 14069
law 14080
subst 14077 14069 13914 14079 14081
mp 14072 14076 14082
mp 14056 14071 14083
= 14062 1120
imp 14085 89
all 14086
imp 14087 89
imp 4138 14088
imp 10923 14089
= 1023 1022
imp 14091 89
all 14092
imp 14093 89
+ 4601 1
= 14095 1705
imp 14096 89
all 14097
imp 14098 89
imp 108 14099
imp 14094 14100
all 14101
* 1222 17
+ 14103 1
= 14104 148
imp 14105 89
all 14106
imp 14107 89
imp 108 14108
imp 3242 14109
all 14110
all 14111
spec 157 636 2815
spec 14112 636 14113
spec 14102 6 14114
spec 14090 1 14115
mp 10919 14116 10957
mp 186 14117 2815
mp 14052 14084 14118
mp 14019 14046 14119
= 647 647
spec 14013 17 2815
mp 14121 14122 13777
intro 14123
mp 14015 14120 14124
mp 13897 14010 14125
mp 13853 13891 14126
= 647 644
= 13681 1
imp 14129 13866
spec 110 647 2815
spec 14130 644 14131
= 1 13664
refl 644
law 14134
subst 14133 644 446 2815 14135
subst 14129 446 644 14136 2815
mp 14128 14132 14137
mp 13849 14127 14138
mp 13843 13844 14139
intro 14140
imp 204 89
spec 236 1 2815
spec 235 5 14143
mp 14142 14144 2815
mp 186 14141 14145
intro 14146
dne 14147
intro 14148
intro 14149
intro 14150
gen 14151
gen 14152
gen 14153
gen 14154
gen 14155
gen 14156
mp 657 13837 14157
intro 14158
+ 5 269
= 14160 127
spec 13059 269 2815
* 5 506
+ 17 14163
= 14164 1
= 25 42
spec 15 5 2815
spec 14166 269 14167
subst 14165 270 127 13630 14168
mp 14161 14162 14169
intro 14170
mp 13061 2815 14171
intro 14172
gen 14173
mp 273 13625 14174
intro 14175
dne 14176
intro 14177
gen 14178
gen 14179
gen 14180
gen 14181
mp 635 14159 14182
intro 14183
* 6 446
s 14185
* 14186 1
* 12897 17
s 14188
= 14187 14189
imp 14190 89
all 14191
imp 14192 89
imp 3881 14193
all 14194
imp 14195 89
all 14196
imp 204 450
imp 326 14198
all 14199
* 6 590
s 14201
* 14202 1
* 11543 17
s 14204
= 14203 14205
imp 14206 89
all 14207
imp 14208 89
imp 501 14209
all 14210
imp 14211 89
all 14212
imp 14213 89
imp 14200 14214
imp 441 14215
spec 520 17 2815
spec 14216 5 14217
mp 571 14218 2815
mp 578 14219 2815
+ 12902 112
= 5 14221
imp 14222 89
all 14223
imp 14224 89
imp 14225 89
imp 13488 14226
imp 14227 89
imp 774 12546
imp 758 14229
all 14230
all 14231
imp 14232 89
imp 14228 14233
imp 14234 89
imp 14235 89
all 14236
imp 14237 89
s 13627
* 505 446
+ 14240 17
* 14239 14241
+ 446 14242
= 14243 540
imp 14244 89
all 14245
imp 14246 89
imp 14247 89
imp 538 14248
imp 14249 89
* 12932 112
s 14251
* 12931 597
+ 14253 127
* 14252 14254
+ 597 14255
= 14256 599
imp 14257 89
all 14258
imp 14259 89
imp 14260 89
imp 596 14261
imp 14262 89
imp 606 14263
imp 589 14264
all 14265
all 14266
imp 14267 89
imp 14250 14268
imp 14269 89
s 399
* 263 127
+ 14272 5
* 14271 14273
+ 127 14274
spec 14236 14275 2815
= 25 505
imp 14277 89
all 14278
imp 14279 89
imp 121 11766
spec 175 5 2815
spec 14281 263 14282
= 128 505
imp 14284 89
all 14285
imp 14286 89
= 25 127
imp 14288 89
all 14289
imp 14290 89
= 113 446
imp 14292 89
all 14293
imp 14294 89
imp 12350 121
imp 14295 14296
= 128 17
imp 14298 89
all 14299
imp 14300 89
imp 108 710
imp 14301 14302
all 14303
spec 125 5 2815
spec 14304 112 14305
spec 14297 263 14306
mp 14291 14307 2815
+ 11442 1
= 14309 505
imp 14310 89
all 14311
imp 14312 89
= 128 11442
imp 14314 89
all 14315
imp 14316 89
* 51 446
= 2133 14318
imp 14319 89
all 14320
imp 14321 89
+ 14318 1
= 14323 5
imp 14324 89
all 14325
imp 14326 89
imp 14327 12350
imp 14322 14328
= 1030 17
imp 14330 89
all 14331
imp 14332 89
imp 108 12357
imp 14333 14334
all 14335
spec 125 112 2815
spec 14336 5856 14337
spec 14329 263 14338
= 112 5856
imp 9181 12350
spec 110 112 2815
spec 14341 5856 14342
= 1 11442
spec 56 112 2815
refl 5856
law 14346
subst 14344 5856 112 14345 14347
mp 14340 14343 14348
mp 14317 14339 14349
= 14323 643
imp 14351 89
all 14352
imp 14353 89
imp 12350 14354
imp 10525 14355
= 313 638
imp 14357 89
all 14358
imp 14359 89
+ 5853 1
= 14361 952
imp 14362 89
all 14363
imp 14364 89
imp 108 14365
imp 14360 14366
all 14367
= 14361 148
imp 14369 89
all 14370
imp 14371 89
imp 108 14372
imp 571 14373
all 14374
all 14375
spec 157 51 2815
spec 14376 168 14377
spec 14368 112 14378
spec 14356 112 14379
mp 10521 14380 10534
spec 92 112 2815
mp 3704 14381 14382
mp 14313 14350 14383
mp 14287 14308 14384
mp 14280 14283 14385
mp 538 2815 14386
* 1 14273
+ 14388 127
* 14389 264
+ 14390 5
= 14275 14391
spec 14245 14389 2815
s 548
* 14394 14241
+ 446 14395
* 1 14241
+ 14397 446
* 14398 506
+ 14399 17
= 14396 14400
s 13489
* 12896 590
+ 14403 5
* 14402 14404
+ 590 14405
* 1 14404
+ 14407 590
* 14408 12897
+ 14409 5
= 14406 14410
all 14411
s 13512
* 12931 17
+ 14414 5
* 14413 14415
+ 17 14416
* 1 14415
+ 14418 17
* 14419 12932
+ 14420 5
= 14417 14421
all 14422
all 14423
spec 533 263 2815
spec 14424 127 14425
spec 14412 5 14426
spec 14401 1 14427
mp 14392 14393 14428
intro 14429
mp 14247 14387 14430
intro 14431
mp 14250 2815 14432
= 13567 14255
imp 14434 89
all 14435
imp 14436 89
* 12092 1
= 14438 5
imp 14439 89
all 14440
imp 14441 89
+ 765 5
= 14443 12129
imp 14444 89
all 14445
imp 14446 89
imp 14447 89
imp 12128 14448
imp 14449 89
imp 14442 14450
imp 12136 14451
+ 14403 112
* 14189 14453
= 169 12138
imp 14455 89
all 14456
imp 14457 89
+ 12143 17
= 798 14459
imp 14460 89
all 14461
imp 14462 89
imp 14463 89
imp 14458 14464
imp 14465 89
* 12138 1
= 14467 5
imp 14468 89
all 14469
imp 14470 89
+ 798 5
= 14472 14459
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14458 14477
imp 14478 89
imp 14471 14479
imp 14466 14480
all 14481
= 169 12673
imp 14483 89
all 14484
imp 14485 89
+ 12678 17
= 1036 14487
imp 14488 89
all 14489
imp 14490 89
imp 14491 89
imp 14486 14492
imp 14493 89
* 12673 1
= 14495 5
imp 14496 89
all 14497
imp 14498 89
+ 1036 5
= 14500 14487
imp 14501 89
all 14502
imp 14503 89
imp 14504 89
imp 14486 14505
imp 14506 89
imp 14499 14507
imp 14494 14508
all 14509
all 14510
= 1179 540
imp 14512 89
all 14513
imp 14514 89
imp 14515 89
imp 538 14516
imp 14517 89
+ 1179 5
= 14519 540
imp 14520 89
all 14521
imp 14522 89
imp 14523 89
imp 538 14524
imp 14525 89
imp 552 14526
imp 14518 14527
all 14528
all 14529
all 14530
spec 566 590 2815
spec 14531 446 14532
spec 14511 5 14533
spec 14482 1 14534
spec 14452 14454 14535
mp 606 14536 2815
= 13567 14252
imp 14538 89
all 14539
imp 14540 89
* 848 597
s 14542
* 14543 127
s 14544
= 14438 14545
imp 14546 89
all 14547
imp 14548 89
* 14545 5
= 14438 14550
imp 14551 89
all 14552
imp 14553 89
imp 14549 14554
= 14467 17
imp 14556 89
all 14557
imp 14558 89
= 14467 69
imp 14560 89
all 14561
imp 14562 89
imp 14559 14563
all 14564
spec 346 14186 2815
spec 14565 14189 14566
spec 14555 14453 14567
= 7 590
imp 14569 89
all 14570
imp 14571 89
* 6 597
s 14573
* 14574 1
= 14575 14545
imp 14576 89
all 14577
imp 14578 89
imp 14572 14579
spec 14580 5 2815
mp 589 14581 2815
mp 14541 14568 14582
mp 14437 14537 14583
intro 14584
intro 14585
gen 14586
gen 14587
mp 14267 14433 14588
intro 14589
mp 14270 14276 14590
intro 14591
mp 14238 2815 14592
intro 14593
gen 14594
mp 14197 14220 14595
intro 14596
dne 14597
intro 14598
intro 14599
intro 14600
gen 14601
gen 14602
gen 14603
gen 14604
mp 630 14184 14605
intro 14606
mp 538 2815 2815
intro 14608
intro 14609
mp 546 2815 14610
intro 14611
dne 14612
mp 538 2815 14613
mp 544 2815 2815
intro 14615
intro 14616
mp 546 2815 14617
intro 14618
dne 14619
+ 590 17
= 14621 14221
imp 14622 89
all 14623
imp 14624 89
= 13489 17
imp 14626 89
all 14627
+ 12937 127
= 1457 14629
imp 14630 89
all 14631
imp 14632 89
* 8 12897
+ 14634 112
= 14621 14635
spec 14631 8 2815
* 18 12932
+ 14638 127
= 12599 14639
* 5 12897
+ 14641 112
subst 9775 590 14642 2815 9884
* 17 12932
+ 14644 127
+ 14645 1
= 14646 14639
* 12932 5
= 1 14648
refl 13489
law 14650
subst 14649 13489 17 2815 14651
subst 3381 17 13489 14652 3383
+ 14645 14648
= 14654 1
* 1 7037
+ 7556 112
+ 7038 14657
+ 5 14658
+ 7589 14659
+ 14656 14660
+ 1 14661
= 1 14639
= 14639 1
+ 7038 7556
+ 5 14665
+ 7589 14666
+ 14656 14667
+ 1 14668
+ 14669 112
+ 7059 5841
+ 17 14671
+ 7591 14672
+ 8322 14673
+ 5 14674
+ 14675 127
= 14676 1
+ 14668 112
+ 1 14678
+ 14674 127
+ 5 14680
= 14681 8
= 14680 1
+ 14667 112
+ 14656 14684
+ 14673 127
+ 8322 14686
+ 8322 1
= 14687 14688
= 14686 1
+ 14666 112
+ 7589 14691
+ 14672 127
+ 7591 14693
+ 7591 1
= 14694 14695
= 14693 1
+ 14665 112
+ 5 14698
+ 14671 127
+ 17 14700
= 14701 25
+ 14671 1
+ 5841 1
+ 7059 14704
= 14703 14705
+ 7196 5
+ 14707 1
+ 7196 8
= 14708 14709
all 14710
spec 23 7038 2815
spec 14711 7556 14712
spec 14706 112 14713
refl 14699
law 14715
subst 14702 14698 14658 14714 14716
+ 14672 1
+ 17 14703
= 14718 14719
+ 112 8
= 159 14721
all 14722
spec 23 5 2815
spec 14723 14665 14724
spec 14720 112 14725
subst 14697 14699 14659 14717 14726
refl 14692
law 14728
subst 14696 14691 14659 14727 14729
+ 14673 1
+ 7591 14718
= 14731 14732
+ 7737 5
+ 14734 1
+ 7737 8
= 14735 14736
all 14737
spec 23 7589 2815
spec 14738 14666 14739
spec 14733 112 14740
subst 14690 14692 14660 14730 14741
refl 14685
law 14743
subst 14689 14684 14660 14742 14744
+ 14674 1
+ 8322 14731
= 14746 14747
+ 8329 5
+ 14749 1
+ 8329 8
= 14750 14751
all 14752
spec 23 14656 2815
spec 14753 14667 14754
spec 14748 112 14755
subst 14683 14685 14661 14745 14756
refl 14679
law 14758
subst 14682 14678 14661 14757 14759
+ 14675 1
+ 5 14746
= 14761 14762
spec 23 1 2815
spec 22 14668 14764
spec 14763 112 14765
subst 14677 14679 14662 14760 14766
= 14639 2861
= 14638 1
+ 7037 446
+ 51 14770
* 13 14771
+ 5 17
+ 7029 590
+ 51 14774
* 14773 14775
= 14776 1
+ 14656 7589
+ 1 14778
+ 14779 14666
+ 8322 7591
+ 5 14781
+ 14782 14672
= 14783 1
+ 14778 14666
+ 1 14785
+ 14781 14672
+ 5 14787
= 14788 8
+ 14781 1
+ 8322 14695
= 14790 14791
spec 14753 7589 14754
spec 14792 14666 14793
refl 14786
law 14795
subst 14789 14785 14668 14794 14796
+ 14782 1
+ 5 14790
= 14798 14799
spec 22 14778 14764
spec 14800 14666 14801
subst 14784 14786 14669 14797 14802
* 1 14771
* 5 14771
+ 14804 14805
* 5 14775
* 17 14775
+ 14807 14808
= 14809 1
+ 14779 14805
+ 14782 14808
= 14812 14798
= 14808 1
* 5 14770
+ 4460 14815
* 17 51
* 17 14774
+ 14817 14818
= 14819 1
+ 5 14815
+ 17 14818
= 14822 25
+ 7029 1
* 17 14824
+ 7059 70
= 14825 14826
spec 8270 7037 8271
spec 14827 446 14828
refl 14821
law 14830
subst 14823 14815 14665 14829 14831
+ 1 14818
= 14819 14833
spec 53 5 2815
refl 14816
law 14836
subst 14834 4460 5 14835 14837
subst 14820 14821 14666 14832 14838
* 17 313
+ 14817 70
= 14840 14841
spec 8270 51 8271
spec 14842 14770 14843
subst 14814 14816 14666 14839 14844
refl 14811
law 14846
subst 14813 14805 14666 14845 14847
+ 1 14808
= 14809 14849
= 14807 1
* 1 14770
+ 52 14852
* 5 14774
+ 4460 14854
= 14855 1
+ 1 14852
+ 5 14854
= 14858 8
* 5 14824
+ 8322 59
= 14860 14861
spec 74 1 2815
spec 73 7037 14863
spec 14862 446 14864
refl 14857
law 14866
subst 14859 14852 14778 14865 14867
+ 1 14854
= 14855 14869
refl 14853
law 14871
subst 14870 52 1 4463 14872
subst 14856 14857 14779 14868 14873
* 5 313
+ 4460 59
= 14875 14876
spec 73 51 14863
spec 14877 14770 14878
subst 14851 14853 14779 14874 14879
refl 14806
law 14881
subst 14850 14804 14779 14880 14882
subst 14810 14811 14780 14848 14883
* 14773 1
+ 59 70
= 14885 14886
spec 80 1 2815
spec 79 5 14888
spec 14887 14771 14889
subst 14777 14806 14780 14884 14890
subst 14777 14780 14669 14803 14891
* 13 12897
* 14773 12932
= 14894 14885
= 12932 1
+ 14770 51
+ 14774 51
= 14898 1
+ 7037 5578
+ 7029 313
+ 51 14824
= 14901 14902
+ 7061 8
+ 7061 1
+ 5 14905
= 14904 14906
all 14907
spec 34 7037 2815
spec 14908 51 14909
spec 14903 446 14910
+ 7037 2887
+ 7029 5473
= 14913 14824
refl 14912
law 14915
subst 14914 2887 5578 5610 14916
+ 14774 1
+ 7029 1030
= 14918 14919
+ 7061 5
+ 14921 1
= 14922 14904
all 14923
spec 23 7037 2815
spec 14924 446 14925
spec 14920 51 14926
subst 14899 14912 14900 14917 14927
subst 14899 14900 14771 14911 14928
s 14770
= 1 14898
+ 14770 0
s 14932
+ 14774 0
s 14934
= 14935 193
add0 14770
law 14937
refl 14933
law 14939
subst 14936 14932 14770 14938 14940
addS 14770 0
law 14942
subst 14899 14933 14930 14941 14943
refl 14897
law 14945
subst 14931 14897 14930 14944 14946
= 12932 193
= 12931 1
* 2963 446
* 5578 590
= 14951 1
+ 446 7037
spec 5608 7037 5609
+ 14318 7037
* 51 590
+ 14956 7029
+ 1 7029
= 14957 14958
spec 56 446 2815
refl 14955
law 14961
subst 14959 14318 446 14960 14962
= 8277 8279
spec 5931 127 5932
spec 14964 446 14965
subst 14952 14955 14953 14963 14966
subst 14952 14953 14770 14954 14967
= 12931 5896
refl 12896
law 14970
subst 14969 636 2963 2985 14971
subst 14949 14950 14770 14968 14972
refl 12897
law 14974
subst 14948 12896 14770 14973 14975
subst 14896 14930 14897 14947 14976
subst 14896 14897 14771 14929 14977
refl 14893
law 14979
subst 14895 12897 14771 14978 14980
= 14638 12937
spec 14166 1 14167
refl 14634
law 14984
subst 14982 8 13 14983 14985
subst 14769 14893 14772 14981 14986
subst 14769 14772 14669 14892 14987
refl 14635
law 14989
subst 14768 14634 14669 14988 14990
subst 14664 14670 14662 14767 14991
subst 14663 14635 14662 14992 14990
+ 14659 14779
+ 5841 127
+ 7059 14995
+ 17 14996
+ 14997 14782
= 14998 1
+ 7589 14658
+ 14656 15000
+ 1 15001
+ 5 15002
+ 7591 14996
+ 8322 15004
+ 5 15005
+ 17 15006
= 15007 1
+ 5 15001
+ 1 15009
+ 17 15005
+ 5 15011
= 15012 8
= 15011 1
+ 5 15000
+ 14656 15015
+ 17 15004
+ 8322 15017
= 15018 14688
+ 17 14695
+ 7591 25
= 15020 15021
+ 5 113
= 14721 15023
all 15024
spec 34 5 2815
spec 15025 7589 15026
spec 15022 14658 15027
refl 15016
law 15029
subst 15019 15015 14660 15028 15030
+ 17 14688
+ 8322 25
= 15032 15033
spec 15025 14656 15026
spec 15034 15000 15035
subst 15014 15016 14661 15031 15036
refl 15010
law 15038
subst 15013 15009 14661 15037 15039
spec 15025 1 15026
spec 32 15001 15041
subst 15008 15010 14662 15040 15042
+ 14658 14779
+ 5 15044
+ 14996 14782
+ 17 15046
= 15047 25
= 15046 1
+ 7589 14657
+ 14656 15050
+ 1 15051
+ 7038 15052
+ 7591 14995
+ 8322 15054
+ 5 15055
+ 7059 15056
= 15057 1
+ 7038 15051
+ 1 15059
+ 7059 15055
+ 5 15061
= 15062 8
= 15061 1
+ 7038 15050
+ 14656 15065
+ 7059 15054
+ 8322 15067
= 15068 14688
+ 7059 14695
+ 7059 1
+ 7591 15071
= 15070 15072
+ 7196 1
+ 5 15074
= 14709 15075
all 15076
spec 34 7038 2815
spec 15077 7589 15078
spec 15073 14657 15079
refl 15066
law 15081
subst 15069 15065 15000 15080 15082
+ 7059 14688
+ 8322 15071
= 15084 15085
spec 15077 14656 15078
spec 15086 15050 15087
subst 15064 15066 15001 15083 15088
refl 15060
law 15090
subst 15063 15059 15001 15089 15091
+ 7059 8
+ 5 15071
= 15093 15094
spec 15077 1 15078
spec 15095 15051 15096
subst 15058 15060 15002 15092 15097
+ 14657 14779
+ 7038 15099
+ 14995 14782
+ 7059 15101
= 15102 15071
= 15101 1
+ 7589 112
+ 14656 15105
+ 1 15106
+ 7556 15107
+ 7591 127
+ 8322 15109
+ 5 15110
+ 5841 15111
= 15112 1
+ 7556 15106
+ 1 15114
+ 5841 15110
+ 5 15116
= 15117 8
= 15116 1
+ 7556 15105
+ 14656 15120
+ 5841 15109
+ 8322 15122
= 15123 14688
+ 5841 14695
+ 7591 14704
= 15125 15126
+ 5961 8
+ 5 5977
= 15128 15129
all 15130
spec 34 7556 2815
spec 15131 7589 15132
spec 15127 112 15133
refl 15121
law 15135
subst 15124 15120 15050 15134 15136
+ 5841 14688
+ 8322 14704
= 15138 15139
spec 15131 14656 15132
spec 15140 15105 15141
subst 15119 15121 15051 15137 15142
refl 15115
law 15144
subst 15118 15114 15051 15143 15145
+ 5841 8
+ 5 14704
= 15147 15148
spec 15131 1 15132
spec 15149 15106 15150
subst 15113 15115 15052 15146 15151
+ 112 14779
+ 7556 15153
+ 127 14782
+ 5841 15155
= 15156 14704
= 15155 1
+ 112 14778
+ 1 15159
+ 127 14781
+ 5 15161
= 15162 8
= 15161 1
+ 112 7589
+ 14656 15165
+ 127 7591
+ 8322 15167
= 15168 14688
spec 2862 7589 2863
refl 15166
law 15171
subst 15169 15165 15105 15170 15172
+ 127 14688
+ 8322 128
= 15174 15175
+ 446 8
+ 5 2133
= 15177 15178
all 15179
spec 34 112 2815
spec 15180 14656 15181
spec 15176 7589 15182
subst 15164 15166 15106 15173 15183
refl 15160
law 15185
subst 15163 15159 15106 15184 15186
+ 5 128
= 6005 15188
spec 15180 1 15181
spec 15189 14778 15190
subst 15158 15160 15107 15187 15191
refl 15154
law 15193
subst 15157 15153 15107 15192 15194
+ 14995 1
+ 5841 128
= 15196 15197
+ 5961 5
+ 15199 1
= 15200 15128
all 15201
spec 23 7556 2815
spec 15202 112 15203
spec 15198 14779 15204
subst 15104 15154 15108 15195 15205
subst 15104 15108 15052 15152 15206
refl 15100
law 15208
subst 15103 15099 15052 15207 15209
+ 14996 1
+ 7059 15196
= 15211 15212
spec 14711 14657 14712
spec 15213 14779 15214
subst 15049 15100 15053 15210 15215
subst 15049 15053 15002 15098 15216
refl 15045
law 15218
subst 15048 15044 15002 15217 15219
+ 14997 1
+ 17 15211
= 15221 15222
spec 14723 14658 14724
spec 15223 14779 15224
subst 14999 15045 15003 15220 15225
subst 14999 15003 14662 15043 15226
+ 14659 13489
+ 14997 14648
= 15229 15221
= 14648 1
* 14771 1
* 14775 5
= 15233 1
* 14770 1
+ 55 15235
* 14774 5
+ 244 15237
= 15238 1
+ 1 15235
+ 5 15237
= 15241 8
= 15237 1
* 7037 1
+ 15244 7598
* 7029 5
+ 15246 7600
= 15247 1
+ 14656 7598
+ 8322 7600
= 15250 14688
refl 15249
law 15252
subst 15251 7598 7589 7604 15253
= 15247 8286
= 15246 1
* 127 7589
* 446 7591
= 15258 1
* 7640 446
* 7556 1
* 5 7598
= 15261 15262
spec 85 127 7595
spec 15263 446 15264
* 7539 446
* 7520 590
= 15267 5896
= 7598 7589
spec 66 127 2815
spec 15269 1 15270
refl 15266
law 15272
subst 15268 7539 7640 15271 15273
= 1 15267
spec 7988 1 7989
spec 7523 446 15276
subst 15275 15266 15257 15277 15273
subst 15259 15266 15260 15274 15278
subst 15259 15260 14656 15265 15279
* 127 7598
* 446 7600
= 15282 7598
refl 15281
law 15284
subst 15283 7598 7589 7604 15285
spec 8496 1 8497
subst 15256 15281 15257 15286 15287
subst 15256 15257 14656 15280 15288
refl 15245
law 15290
subst 15255 15244 14656 15289 15291
subst 15248 15249 14778 15254 15292
* 14774 1
+ 8494 5895
= 15294 15295
* 14921 1
+ 8520 59
= 15297 15298
all 15299
spec 80 7037 2815
spec 15300 446 15301
spec 15296 1 15302
subst 15243 15245 14778 15293 15303
refl 15240
law 15305
subst 15242 15235 14778 15304 15306
+ 1 15237
= 15238 15308
refl 15236
law 15310
subst 15309 55 1 8288 15311
subst 15239 15240 14779 15307 15312
* 14775 1
+ 55 15294
= 15314 15315
spec 5931 14770 5932
spec 15316 1 15317
subst 15234 15236 14779 15313 15318
= 14648 64
subst 15320 12897 14771 14978 14651
subst 15231 15232 14779 15319 15321
refl 15228
law 15323
subst 15230 13489 14779 15322 15324
+ 1 14648
= 14654 15326
= 14645 1
= 14645 2861
= 14644 1
= 14644 70
refl 14641
law 15332
subst 15331 12897 14771 14978 15333
subst 15330 14805 14666 14845 15334
refl 14642
law 15336
subst 15329 14641 14666 15335 15337
subst 15328 14691 14659 14727 15338
+ 14642 13489
refl 15340
law 15341
subst 15327 14642 14659 15339 15342
subst 14655 15228 14994 15325 15343
subst 14655 14994 14662 15227 15344
subst 14655 14662 14635 14993 15345
subst 14647 13489 17 14653 15346
subst 14640 14642 590 14643 15347
mp 14636 14637 15348
intro 15349
mp 14633 2815 15350
intro 15351
gen 15352
mp 14628 2815 15353
intro 15354
dne 15355
mp 14625 2815 15356
intro 15357
gen 15358
mp 543 14620 15359
intro 15360
dne 15361
mp 557 14614 15362
intro 15363
intro 15364
intro 15365
gen 15366
gen 15367
gen 15368
gen 15369
gen 15370
mp 567 14607 15371
intro 15372
+ 9768 17
* 741 15374
+ 112 15375
= 15376 1
* 1 7799
* 112 112
* 17 15379
* 1 15380
+ 17 7799
+ 5 15382
+ 15381 15383
+ 15378 15384
+ 7025 15385
+ 64 15386
* 5 15374
+ 15388 112
* 15389 636
+ 15390 17
= 1 15391
= 15391 1
+ 15381 15382
+ 15378 15394
+ 7025 15395
+ 64 15396
+ 15397 5
* 112 127
* 5 15399
* 127 127
* 112 15401
* 5 15402
+ 112 15399
+ 15403 15404
+ 15400 15405
+ 7072 15406
+ 7736 15407
+ 15408 17
= 15409 1
+ 15396 5
+ 64 15411
+ 15407 17
+ 7736 15413
= 15414 7823
= 15413 1
+ 15395 5
+ 7025 15417
+ 15406 17
+ 7072 15419
= 15420 7101
= 15419 1
+ 15394 5
+ 15378 15423
+ 15405 17
+ 15400 15425
+ 15400 1
= 15426 15427
= 15425 1
+ 15382 5
+ 15381 15430
+ 15404 17
+ 15403 15432
+ 15403 1
= 15433 15434
= 15432 1
+ 5 7799
+ 17 15437
+ 112 25
+ 17 113
= 15439 15440
all 15189
spec 34 17 2815
spec 15442 5 15443
spec 15441 7799 15444
+ 17 7800
+ 15399 17
+ 112 15447
= 15448 113
+ 15399 1
+ 1 15399
= 15450 15451
spec 15 7799 2815
spec 15452 5 15453
refl 15446
law 15455
subst 15449 7800 15437 15454 15456
+ 15404 1
+ 112 15450
= 15458 15459
spec 6007 7799 6008
spec 15460 5 15461
subst 15436 15446 15438 15457 15462
subst 15436 15438 15383 15445 15463
refl 15431
law 15465
subst 15435 15430 15383 15464 15466
+ 15405 1
+ 15403 15458
= 15468 15469
* 446 446
* 127 15471
* 17 15472
+ 15473 5
+ 15474 1
+ 15473 8
= 15475 15476
all 15477
spec 23 15381 2815
spec 15478 15382 15479
spec 15470 5 15480
subst 15429 15431 15384 15467 15481
refl 15424
law 15483
subst 15428 15423 15384 15482 15484
+ 15406 1
+ 15400 15468
= 15486 15487
* 17 7037
+ 15489 5
+ 15490 1
+ 15489 8
= 15491 15492
all 15493
spec 23 15378 2815
spec 15494 15394 15495
spec 15488 5 15496
subst 15422 15424 15385 15485 15497
refl 15418
law 15499
subst 15421 15417 15385 15498 15500
+ 15407 1
+ 7072 15486
= 15502 15503
spec 7477 15395 7478
spec 15504 5 15505
subst 15416 15418 15386 15501 15506
refl 15412
law 15508
subst 15415 15411 15386 15507 15509
+ 15408 1
+ 7736 15502
= 15511 15512
spec 8748 15396 8749
spec 15513 5 15514
subst 15410 15412 15387 15510 15515
= 15391 42
= 15390 1
+ 15378 17
+ 64 15519
* 15520 2858
+ 15400 112
+ 7736 15522
* 15523 2963
= 15524 1
+ 64 7025
+ 15526 15395
+ 7736 7072
+ 15528 1
+ 7736 7101
= 15529 15530
spec 8748 7025 8749
spec 15531 15395 15532
* 64 2858
* 15519 2858
+ 15534 15535
* 7736 2963
* 15522 2963
+ 15537 15538
= 15539 1
+ 15526 15535
+ 15528 15538
= 15542 15529
= 15538 1
+ 15378 15381
+ 15545 15382
+ 15400 15403
+ 15547 1
+ 15400 15434
= 15548 15549
spec 15494 15381 15495
spec 15550 15382 15551
* 15378 2858
* 17 2858
+ 15553 15554
* 15400 2963
* 112 2963
+ 15556 15557
= 15558 1
+ 15545 15554
+ 15547 15557
= 15561 15548
= 15557 1
+ 14817 7799
* 112 51
+ 15565 15399
= 15566 15451
spec 53 17 2815
refl 15564
law 15569
subst 15567 14817 17 15568 15570
* 112 313
+ 15565 335
= 15572 15573
* 127 8
* 127 5
+ 15576 7539
= 15575 15577
all 15578
spec 74 17 2815
spec 15579 51 15580
spec 15574 112 15581
subst 15563 15564 15382 15571 15582
refl 15560
law 15584
subst 15562 15554 15382 15583 15585
+ 1 15557
= 15558 15587
= 15556 1
* 15378 51
* 15378 112
+ 15590 15591
* 15400 51
* 15400 127
+ 15593 15594
= 15595 1
+ 15378 15591
+ 15400 15594
= 15598 15427
= 15594 1
* 7799 112
* 1 15601
* 15399 127
* 5 15603
= 15604 59
* 15399 1
* 112 7539
= 15606 15607
* 15576 1
* 127 59
= 15609 15610
all 15611
spec 86 17 2815
spec 15612 112 15613
spec 15608 112 15614
refl 15602
law 15616
subst 15605 15601 15380 15615 15617
* 15400 1
* 5 15606
= 15619 15620
spec 85 7799 7595
spec 15621 112 15622
subst 15600 15602 15381 15618 15623
refl 15597
law 15625
subst 15599 15591 15381 15624 15626
+ 1 15594
= 15595 15628
spec 53 15378 2815
refl 15592
law 15631
subst 15629 15590 15378 15630 15632
subst 15596 15597 15545 15627 15633
* 15400 313
+ 15593 15619
= 15635 15636
* 15489 8
* 15489 5
* 15489 1
+ 15639 15640
= 15638 15641
all 15642
spec 74 15378 2815
spec 15643 51 15644
spec 15637 112 15645
subst 15589 15592 15545 15634 15646
refl 15555
law 15648
subst 15588 15553 15545 15647 15649
subst 15559 15560 15546 15586 15650
* 15522 1
+ 15619 335
= 15652 15653
* 15490 1
+ 15640 59
= 15655 15656
all 15657
spec 80 15378 2815
spec 15658 17 15659
spec 15654 2858 15660
subst 15544 15555 15546 15651 15661
subst 15544 15546 15395 15552 15662
refl 15541
law 15664
subst 15543 15535 15395 15663 15665
+ 1 15538
= 15539 15667
= 15537 1
* 64 51
+ 15670 7742
* 7736 51
+ 15672 7745
= 15673 1
+ 64 7742
+ 7736 7745
= 15676 7823
refl 15675
law 15678
subst 15677 7742 7025 7791 15679
+ 1 7745
= 15673 15681
spec 53 64 2815
refl 15671
law 15684
subst 15682 15670 64 15683 15685
subst 15674 15675 15526 15680 15686
* 7736 313
+ 15672 7787
= 15688 15689
spec 8711 51 8712
spec 15690 112 15691
subst 15669 15671 15526 15687 15692
refl 15536
law 15694
subst 15668 15534 15526 15693 15695
subst 15540 15541 15527 15666 15696
* 15523 1
+ 7787 15652
= 15698 15699
spec 7805 15519 7806
spec 15700 2858 15701
subst 15525 15536 15527 15697 15702
subst 15525 15527 15397 15533 15703
* 15520 380
* 15523 636
= 15706 15698
refl 15705
law 15708
subst 15707 380 2858 2882 15709
* 1 636
= 15390 15711
= 15389 1
+ 64 15378
+ 15714 17
+ 7736 15400
+ 15716 1
+ 7736 15427
= 15717 15718
spec 8748 15378 8749
spec 15719 17 15720
= 15389 12599
= 15388 1
* 1 15437
* 5 25
+ 7736 59
= 15725 15726
spec 73 5 14863
spec 15727 7799 15728
= 15388 59
= 15374 1
= 15374 42
= 7539 7640
spec 66 112 2815
spec 15733 17 15734
refl 523
law 15736
subst 15732 430 7799 15735 15737
subst 15731 7800 15437 15454 15738
refl 526
law 15740
subst 15730 523 15437 15739 15741
subst 15723 15724 15714 15729 15742
refl 527
law 15744
subst 15722 526 15714 15743 15745
subst 15713 15715 15520 15721 15746
refl 528
law 15748
subst 15712 527 15520 15747 15749
subst 15518 15705 15521 15710 15750
subst 15518 15521 15397 15704 15751
refl 529
law 15753
subst 15517 528 15397 15752 15754
subst 15393 15398 15387 15516 15755
subst 15392 529 15387 15756 15754
+ 15381 15437
+ 15378 15758
+ 7025 15759
+ 64 15760
+ 17 15761
+ 17 15399
+ 15403 15763
+ 15400 15764
+ 7072 15765
+ 7736 15766
+ 112 15767
= 15768 1
+ 17 15760
+ 64 15770
+ 112 15766
+ 7736 15772
= 15773 7823
= 15772 1
+ 17 15759
+ 7025 15776
+ 112 15765
+ 7072 15778
= 15779 7101
= 15778 1
+ 17 15758
+ 15378 15782
+ 112 15764
+ 15400 15784
= 15785 15427
= 15784 1
+ 15381 15438
+ 112 15763
+ 15403 15789
= 15790 15434
refl 15788
law 15792
subst 15791 15438 15383 15445 15793
+ 112 15434
+ 15403 113
= 15795 15796
spec 15442 15381 15443
spec 15797 15437 15798
subst 15787 15788 15384 15794 15799
refl 15783
law 15801
subst 15786 15782 15384 15800 15802
+ 112 15427
+ 15400 113
= 15804 15805
spec 15442 15378 15443
spec 15806 15758 15807
subst 15781 15783 15385 15803 15808
refl 15777
law 15810
subst 15780 15776 15385 15809 15811
+ 112 7101
+ 7072 113
= 15813 15814
spec 15442 7025 15443
spec 15815 15759 15816
subst 15775 15777 15386 15812 15817
refl 15771
law 15819
subst 15774 15770 15386 15818 15820
+ 112 7823
+ 7736 113
= 15822 15823
spec 15442 64 15443
spec 15824 15760 15825
subst 15769 15771 15387 15821 15826
= 15376 113
= 15375 1
+ 1 5951
+ 51 15830
* 15831 15437
+ 5 7035
+ 51 15833
* 15834 15763
= 15835 1
+ 7025 15545
+ 64 15837
+ 15437 15838
+ 7072 15547
+ 7736 15840
+ 15763 15841
= 15842 1
+ 15381 7799
+ 15378 15844
+ 7025 15845
+ 64 15846
+ 5 15847
+ 15403 15399
+ 15400 15849
+ 7072 15850
+ 7736 15851
+ 17 15852
= 15853 1
+ 5 15846
+ 64 15855
+ 17 15851
+ 7736 15857
= 15858 7823
= 15857 1
+ 5 15845
+ 7025 15861
+ 17 15850
+ 7072 15863
= 15864 7101
= 15863 1
+ 5 15844
+ 15378 15867
+ 17 15849
+ 15400 15869
= 15870 15427
+ 17 15434
+ 15403 25
= 15872 15873
spec 15025 15381 15026
spec 15874 7799 15875
refl 15868
law 15877
subst 15871 15867 15758 15876 15878
+ 17 15427
+ 15400 25
= 15880 15881
spec 15025 15378 15026
spec 15882 15844 15883
subst 15866 15868 15759 15879 15884
refl 15862
law 15886
subst 15865 15861 15759 15885 15887
+ 17 7101
+ 7072 25
= 15889 15890
spec 15025 7025 15026
spec 15891 15845 15892
subst 15860 15862 15760 15888 15893
refl 15856
law 15895
subst 15859 15855 15760 15894 15896
+ 17 7823
+ 7736 25
= 15898 15899
spec 15025 64 15026
spec 15900 15846 15901
subst 15854 15856 15761 15897 15902
+ 7799 15838
+ 5 15904
+ 15399 15841
+ 17 15906
= 15907 25
= 15906 1
+ 7799 15837
+ 64 15910
+ 15399 15840
+ 7736 15912
= 15913 7823
= 15912 1
+ 7799 15545
+ 7025 15916
+ 15399 15547
+ 7072 15918
= 15919 7101
= 15918 1
+ 7799 15381
+ 15378 15922
+ 15399 15403
+ 15400 15924
= 15925 15427
spec 15452 15381 15453
refl 15923
law 15928
subst 15926 15922 15844 15927 15929
+ 15399 15427
+ 15400 15450
= 15931 15932
+ 7037 8
+ 7037 1
+ 5 15935
= 15934 15936
all 15937
spec 34 7799 2815
spec 15938 15378 15939
spec 15933 15381 15940
subst 15921 15923 15845 15930 15941
refl 15917
law 15943
subst 15920 15916 15845 15942 15944
+ 15399 7101
+ 7072 15450
= 15946 15947
spec 15938 7025 15939
spec 15948 15545 15949
subst 15915 15917 15846 15945 15950
refl 15911
law 15952
subst 15914 15910 15846 15951 15953
+ 15399 7823
+ 7736 15450
= 15955 15956
spec 15938 64 15939
spec 15957 15837 15958
subst 15909 15911 15847 15954 15959
refl 15905
law 15961
subst 15908 15904 15847 15960 15962
+ 15763 1
+ 17 15450
= 15964 15965
spec 14723 7799 14724
spec 15966 15838 15967
subst 15843 15905 15848 15963 15968
subst 15843 15848 15761 15903 15969
* 51 15437
* 15830 15437
+ 15971 15972
* 51 15763
* 15833 15763
+ 15974 15975
= 15976 1
+ 15437 15972
+ 15763 15975
= 15979 15964
= 15975 1
+ 7025 15381
+ 15714 15982
+ 7072 15403
+ 15716 15984
= 15985 1
+ 15378 15982
+ 64 15987
+ 15400 15984
+ 7736 15989
= 15990 7823
+ 15400 7101
+ 7072 15427
= 15992 15993
+ 15489 1
+ 5 15995
= 15492 15996
all 15997
spec 34 15378 2815
spec 15998 7025 15999
spec 15994 15381 16000
refl 15988
law 16002
subst 15991 15987 15837 16001 16003
spec 15719 15982 15720
subst 15986 15988 15838 16004 16005
* 5951 15437
+ 15724 16007
* 5 15763
* 7035 15763
+ 16009 16010
= 16011 1
+ 15714 16007
+ 15716 16010
= 16014 15717
= 16010 1
* 5951 5
* 5951 7799
+ 16017 16018
* 7035 17
* 7035 15399
+ 16020 16021
= 16022 1
+ 7025 16018
+ 7072 16021
= 16025 7101
= 16021 1
* 112 7799
* 1 16028
* 127 15399
* 5 16030
= 16031 59
= 16030 1
* 430 112
* 9768 127
= 16035 7640
refl 16034
law 16037
subst 16036 430 7799 15735 16038
= 1 16035
* 9768 1
* 127 335
= 16041 16042
spec 7524 17 7525
spec 16043 112 16044
subst 16040 16034 16028 16045 16038
subst 16033 16034 15601 16039 16046
subst 16033 15601 15380 15615 16047
refl 16029
law 16049
subst 16032 16028 15380 16048 16050
* 7035 1
* 5 7539
= 16052 16053
spec 85 112 7595
spec 16054 7799 16055
subst 16027 16029 15381 16051 16056
refl 16024
law 16058
subst 16026 16018 15381 16057 16059
+ 1 16021
= 16022 16061
= 16020 1
* 1 148
* 5 146
= 16065 59
spec 15733 5 15734
refl 16064
law 16068
subst 16066 148 7024 16067 16069
spec 16054 5 16055
subst 16063 16064 7025 16070 16071
refl 16019
law 16073
subst 16062 16017 7025 16072 16074
subst 16023 16024 15982 16060 16075
* 7035 25
+ 16020 16052
= 16077 16078
* 5840 8
* 5840 5
* 5840 1
+ 16081 16082
= 16080 16083
all 16084
spec 74 5951 2815
spec 16085 5 16086
spec 16079 7799 16087
subst 16016 16019 15982 16076 16088
refl 16013
law 16090
subst 16015 16007 15982 16089 16091
+ 1 16010
= 16011 16093
refl 16008
law 16095
subst 16094 15724 15714 15729 16096
subst 16012 16013 15983 16092 16097
* 15833 1
+ 59 16052
= 16099 16100
spec 79 5951 14888
spec 16101 15437 16102
subst 15981 16008 15983 16098 16103
subst 15981 15983 15838 16006 16104
refl 15978
law 16106
subst 15980 15972 15838 16105 16107
+ 1 15975
= 15976 16109
= 15974 1
* 51 7799
+ 244 16112
* 51 15399
+ 5853 16114
= 16115 1
+ 5 16112
+ 17 16114
= 16118 25
spec 56 7799 2815
refl 16117
law 16121
subst 16119 16112 7799 16120 16122
+ 1 16114
= 16115 16124
refl 16113
law 16126
subst 16125 244 5 7894 16127
subst 16116 16117 15437 16123 16128
* 51 25
+ 5853 55
= 16130 16131
spec 7717 5 7718
spec 16132 7799 16133
subst 16111 16113 15437 16129 16134
refl 15973
law 16136
subst 16110 15971 15437 16135 16137
subst 15977 15978 15839 16108 16138
* 15834 1
+ 55 16099
= 16140 16141
spec 5931 15830 5932
spec 16142 15437 16143
subst 15836 15973 15839 16139 16144
subst 15836 15839 15761 15970 16145
* 15831 523
* 15834 15374
= 16148 16140
refl 16147
law 16150
subst 16149 523 15437 15739 16151
* 1 15374
= 15375 16153
= 741 1
+ 15830 51
+ 15833 51
= 16157 1
+ 51 5951
+ 1 16159
+ 5 313
= 16161 5505
spec 34 1 2815
spec 33 51 16163
spec 16162 5951 16164
+ 5951 51
+ 1 16166
+ 7035 51
+ 5 16168
= 16169 8
+ 7035 1
+ 1 7035
= 16171 16172
spec 15 5951 2815
spec 16173 51 16174
refl 16167
law 16176
subst 16170 16166 16159 16175 16177
+ 15833 1
+ 5 16171
= 16179 16180
spec 22 5951 14764
spec 16181 51 16182
subst 16158 16167 16160 16178 16183
subst 16158 16160 15831 16165 16184
s 15830
= 1 16157
+ 15830 0
s 16188
+ 15833 0
s 16190
= 16191 193
add0 15830
law 16193
refl 16189
law 16195
subst 16192 16188 15830 16194 16196
addS 15830 0
law 16198
subst 16158 16189 16186 16197 16199
refl 16156
law 16201
subst 16187 16156 16186 16200 16202
= 741 193
= 643 1
* 2858 1
* 2963 5
= 16207 1
+ 55 335
+ 244 15576
= 16210 1
+ 1 335
+ 5 15576
= 16213 8
spec 15733 1 15734
refl 16212
law 16216
subst 16214 335 5951 16215 16217
+ 1 15576
= 16210 16219
refl 16209
law 16221
subst 16220 55 1 8288 16222
subst 16211 16212 15830 16218 16223
* 2963 1
+ 55 7539
= 16225 16226
spec 5931 112 5932
spec 16227 1 16228
subst 16208 16209 15830 16224 16229
= 643 64
refl 385
law 16232
subst 16231 380 2858 2882 16233
subst 16205 16206 15830 16230 16234
refl 522
law 16236
subst 16204 385 15830 16235 16237
subst 16155 16186 16156 16203 16238
subst 16155 16156 15831 16185 16239
refl 524
law 16241
subst 16154 522 15831 16240 16242
subst 15829 16147 15832 16152 16243
subst 15829 15832 15761 16146 16244
refl 525
law 16246
subst 15828 524 15761 16245 16247
subst 15377 15762 15387 15827 16248
subst 15377 15387 529 15757 16249
gen 16250
gen 16251
gen 16252
gen 16253
mp 534 15373 16254
intro 16255
imp 501 14193
all 16257
imp 16258 89
all 16259
imp 16260 89
imp 204 16261
all 16262
spec 16262 1 2815
spec 92 1 2815
mp 92 16264 16265
intro 16266
imp 384 14193
all 16268
imp 16269 89
all 16270
imp 16271 89
imp 234 16272
imp 16262 16273
all 16274
= 7 0
imp 16276 89
all 16277
imp 16278 89
imp 16279 512
all 16280
imp 16281 89
all 16282
imp 16283 89
imp 97 16284
ind 16262
* 6 112
s 16287
* 16288 1
* 264 0
s 16290
= 16289 16291
imp 16292 89
all 16293
imp 16294 89
imp 16279 16295
all 16296
spec 16282 0 2815
spec 181 1 2815
imp 97 186
imp 262 16300
all 4140
spec 125 193 2815
spec 16302 0 16303
spec 16301 1 16304
mp 16279 16305 2815
spec 97 1 2815
mp 97 16306 16307
mp 180 16299 16308
intro 16309
dne 16310
intro 16311
gen 16312
mp 16297 16298 16313
intro 16314
intro 16315
mp 16285 16286 16316
spec 13448 5 13449
mp 102 16318 13451
mp 234 16319 2815
mp 204 2815 16320
* 12932 17
s 16322
= 14203 16323
imp 16324 89
all 16325
imp 16326 89
imp 3956 16327
all 16328
imp 16329 89
all 16330
imp 16331 89
* 462 5
= 16333 14402
imp 16334 89
all 16335
imp 16336 89
imp 16337 89
all 16338
* 592 5
= 16340 14413
imp 16341 89
all 16342
imp 16343 89
imp 16344 89
all 16345
imp 16346 89
imp 3881 16347
imp 3704 16348
imp 12930 16349
imp 12923 16350
imp 3002 12980
imp 326 16352
all 16353
* 760 5
s 14438
= 16355 16356
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
all 16361
imp 16362 89
imp 234 16363
imp 13061 16364
imp 16354 16365
imp 12976 16366
all 16367
= 313 597
imp 16369 89
all 16370
imp 16371 89
= 59 765
imp 16373 89
all 16374
imp 16375 89
imp 445 16376
imp 326 16377
all 16378
* 793 5
* 12212 1
s 16381
= 16380 16382
imp 16383 89
all 16384
imp 16385 89
imp 16386 89
all 16387
imp 16388 89
imp 234 16389
imp 457 16390
imp 16379 16391
imp 16372 16392
all 16393
all 16394
spec 478 112 2815
spec 16395 17 16396
spec 16368 17 16397
spec 16351 5 16398
mp 441 16399 2815
mp 453 16400 2815
spec 92 17 2815
mp 3648 16401 16402
mp 815 16403 2815
= 7 638
imp 16405 89
all 16406
imp 16407 89
* 14543 17
s 16409
= 14575 16410
imp 16411 89
all 16412
imp 16413 89
imp 16408 16414
all 16415
imp 16416 89
all 16417
imp 16418 89
= 7 848
imp 16420 89
all 16421
imp 16422 89
* 13201 1
* 13232 17
s 16425
= 16424 16426
imp 16427 89
all 16428
imp 16429 89
imp 16423 16430
all 16431
imp 16432 89
all 16433
imp 16434 89
* 127 16410
+ 16436 17
* 14543 16437
s 16438
= 14575 16439
imp 16440 89
all 16441
imp 16442 89
imp 16408 16443
all 16444
* 17 14402
+ 16446 1
spec 16433 16447 2815
* 793 1
= 16449 5
imp 16450 89
all 16451
imp 16452 89
s 14648
* 14252 16454
* 112 16454
+ 16456 5
* 12932 16457
s 16458
= 1 16439
* 14543 1
s 16461
* 127 16462
+ 16463 1
* 14543 16464
s 16465
* 14545 16462
= 16466 16467
* 13232 1
s 16469
* 5 16470
+ 16471 1
* 13232 16472
s 16473
* 13232 5
s 16475
* 16476 16470
= 16474 16477
all 16478
spec 489 12932 2815
spec 16479 112 16480
spec 16468 5 16481
refl 16459
law 16483
subst 16460 16459 16455 16482 16484
imp 3957 89
* 14545 16410
= 14575 16487
imp 16488 89
all 16489
imp 16490 89
* 13232 446
s 16492
= 16449 16493
imp 16494 89
all 16495
imp 16496 89
* 16493 5
= 16449 16498
imp 16499 89
all 16500
imp 16501 89
imp 16497 16502
= 14495 17
imp 16504 89
all 16505
imp 16506 89
= 14495 69
imp 16508 89
all 16509
imp 16510 89
imp 16507 16511
all 16512
* 193 590
s 16514
spec 346 16515 2815
spec 16513 14252 16516
spec 16503 16454 16517
= 7 446
imp 16519 89
all 16520
imp 16521 89
= 16424 16493
imp 16523 89
all 16524
imp 16525 89
imp 14572 16526
spec 16527 1 2815
spec 210 1 2815
spec 209 127 16529
spec 349 1 2815
spec 348 127 16531
mp 16408 16532 2815
mp 3375 16530 16533
mp 16486 16534 2815
mp 16522 16528 16535
mp 14579 16518 16536
mp 16491 2815 16537
intro 16538
* 13232 112
s 16540
* 16493 16541
= 16424 16542
imp 16543 89
all 16544
imp 16545 89
subst 3913 1 127 2815 3966
* 848 765
s 16548
* 16549 1
= 16550 5
imp 16551 89
all 16552
imp 16553 89
* 16454 14252
= 1 16487
* 14545 1
* 1 14545
= 16557 16558
spec 66 14252 2815
spec 16559 16454 16560
refl 16455
law 16562
subst 16556 16455 16555 16561 16563
* 12182 1
= 16565 16410
imp 16566 89
all 16567
imp 16568 89
= 16550 16541
imp 16570 89
all 16571
imp 16572 89
* 16541 5
= 16550 16574
imp 16575 89
all 16576
imp 16577 89
imp 16573 16578
* 1022 798
s 16580
* 16581 1
= 16582 17
imp 16583 89
all 16584
imp 16585 89
= 16582 69
imp 16587 89
all 16588
imp 16589 89
imp 16586 16590
all 16591
spec 346 12153 2815
spec 16592 16454 16593
spec 16579 14252 16594
* 12153 17
= 16596 16454
spec 16567 17 2815
mp 16597 16598 2815
intro 16599
mp 16569 16595 16600
subst 16554 16555 16455 16564 16601
subst 16546 127 1 16547 16602
mp 16491 2815 16603
intro 16604
mp 16486 16539 16605
intro 16606
dne 16607
subst 16453 16455 16459 16485 16608
intro 16609
gen 16610
mp 16445 16448 16611
intro 16612
mp 16435 2815 16613
intro 16614
gen 16615
mp 16336 2815 16616
intro 16617
dne 16618
mp 16419 2815 16619
intro 16620
gen 16621
mp 16339 16404 16622
intro 16623
dne 16624
mp 16332 2815 16625
intro 16626
gen 16627
mp 16260 16321 16628
intro 16629
dne 16630
intro 16631
intro 16632
gen 16633
mp 16275 16317 16634
mp 16263 16267 16635
intro 16636
intro 16637
gen 16638
gen 16639
mp 521 16256 16640
intro 16641
s 148
* 17 16643
+ 16644 5
* 112 16645
s 16646
= 16647 1
* 17 17
* 5 16649
* 1 16650
+ 7834 7736
+ 16651 16652
+ 51 16653
s 430
* 16655 16643
= 1 16656
= 16656 1
+ 51 7736
+ 51 7834
* 16659 16660
+ 51 7799
+ 51 7024
* 16662 16663
= 16664 1
+ 16651 7736
+ 16660 16666
* 5 15380
+ 16668 7799
+ 16663 16669
= 16670 1
+ 7834 16666
+ 51 16672
+ 7024 16669
+ 51 16674
= 16675 313
+ 16668 1
+ 7024 16677
+ 7024 1
+ 16668 16679
= 16678 16680
+ 7071 8
+ 7071 1
+ 5 16683
= 16682 16684
all 16685
spec 34 7834 2815
spec 16686 16651 16687
spec 16681 7736 16688
refl 16673
law 16690
subst 16676 16672 16653 16689 16691
+ 16663 1
+ 51 16679
= 16693 16694
spec 5507 7834 5508
spec 16695 16666 16696
subst 16671 16673 16654 16692 16697
* 51 16660
* 7736 16660
+ 16699 16700
* 51 16663
* 7799 16663
+ 16702 16703
= 16704 1
+ 16660 16700
+ 16663 16703
= 16707 16693
= 16703 1
+ 7736 16651
+ 7799 1
+ 1 7799
= 16711 16712
spec 15 7736 2815
spec 16713 16651 16714
* 7736 7834
+ 15672 16716
* 7799 51
* 7799 7024
+ 16718 16719
= 16720 1
+ 7736 16716
+ 7799 16719
= 16723 16711
= 16719 1
* 1 16649
* 5 16726
* 5 15379
* 17 16728
= 16729 1
* 64 16649
spec 7789 16649 7790
* 59 16649
* 69 15379
* 1 15379
= 16734 16735
refl 16733
law 16737
subst 16736 59 64 7837 16738
= 1 16734
spec 84 16649 7842
subst 16740 16733 16727 16741 16738
subst 16730 16733 16731 16739 16742
subst 16730 16731 16651 16732 16743
* 17 7834
* 5 16745
* 112 7024
* 17 16747
= 16748 70
= 16747 1
* 7834 17
* 7024 1
* 5 335
= 16752 16753
spec 85 17 7595
spec 16754 17 16755
* 70 17
* 148 112
= 16758 5951
spec 9212 1 9213
refl 16757
law 16761
subst 16759 70 7834 16760 16762
= 1 16758
spec 15612 1 15613
spec 7563 17 16765
subst 16764 16757 16745 16766 16762
subst 16750 16757 16751 16763 16767
subst 16750 16751 16726 16756 16768
refl 16746
law 16770
subst 16749 16745 16726 16769 16771
spec 9221 7834 9222
subst 16725 16746 16727 16772 16773
subst 16725 16727 16651 16744 16774
refl 16722
law 16776
subst 16724 16716 16651 16775 16777
+ 1 16719
= 16720 16779
spec 53 7736 2815
refl 16717
law 16782
subst 16780 15672 7736 16781 16783
subst 16721 16722 16710 16778 16784
* 7799 313
+ 16718 7802
= 16786 16787
* 15399 8
* 15399 5
+ 16790 15606
= 16789 16791
all 16792
spec 74 7736 2815
spec 16793 51 16794
spec 16788 7834 16795
subst 16709 16717 16710 16785 16796
subst 16709 16710 16666 16715 16797
refl 16706
law 16799
subst 16708 16700 16666 16798 16800
+ 1 16703
= 16704 16802
= 16702 1
* 51 51
* 51 7834
+ 16805 16806
* 51 7024
+ 16805 16808
= 16809 1
+ 51 16806
+ 51 16808
= 16812 313
spec 56 7834 2815
refl 16811
law 16815
subst 16813 16806 7834 16814 16816
+ 1 16808
= 16809 16818
spec 56 51 2815
refl 16807
law 16821
subst 16819 16805 51 16820 16822
subst 16810 16811 16660 16817 16823
* 51 313
+ 16805 55
= 16825 16826
spec 7717 51 7718
spec 16827 7834 16828
subst 16804 16807 16660 16824 16829
refl 16701
law 16831
subst 16803 16699 16660 16830 16832
subst 16705 16706 16667 16801 16833
* 16662 1
+ 55 7802
= 16835 16836
spec 5931 7736 5932
spec 16837 16660 16838
subst 16665 16701 16667 16834 16839
subst 16665 16667 16654 16698 16840
* 16659 480
* 16662 16643
= 16843 16835
= 16643 1
+ 7834 51
+ 1 7024
= 16679 16847
spec 15 7834 2815
spec 16848 51 16849
s 7834
+ 7024 51
= 1 16852
= 16852 1
+ 7834 0
s 16855
+ 7024 0
s 16857
= 16858 193
add0 7834
law 16860
refl 16856
law 16862
subst 16859 16855 7834 16861 16863
addS 7834 0
law 16865
subst 16854 16856 16851 16864 16866
refl 16846
law 16868
subst 16853 16846 16851 16867 16869
= 16643 193
refl 480
law 16872
subst 16871 70 7834 16760 16873
subst 16845 16851 16846 16870 16874
subst 16845 16846 16660 16850 16875
refl 16842
law 16877
subst 16844 480 16660 16876 16878
* 1 16643
= 16656 16880
= 16655 1
+ 7736 51
spec 16713 51 16714
s 7736
+ 7799 51
= 1 16886
= 16886 1
+ 7736 0
s 16889
+ 7799 0
s 16891
= 16892 193
add0 7736
law 16894
refl 16890
law 16896
subst 16893 16889 7736 16895 16897
addS 7736 0
law 16899
subst 16888 16890 16885 16898 16900
refl 16883
law 16902
subst 16887 16883 16885 16901 16903
= 16655 193
refl 485
law 16906
subst 16905 69 7736 9214 16907
subst 16882 16885 16883 16904 16908
subst 16882 16883 16659 16884 16909
refl 486
law 16911
subst 16881 485 16659 16910 16912
subst 16658 16842 16661 16879 16913
subst 16658 16661 16654 16841 16914
subst 16657 486 16654 16915 16912
+ 16653 51
+ 7024 7799
+ 16668 16918
+ 16919 51
= 16920 1
+ 51 16652
+ 16651 16922
+ 16668 313
+ 51 16677
= 16924 16925
* 17 15402
+ 16927 8
+ 16927 1
+ 5 16929
= 16928 16930
all 16931
spec 34 16651 2815
spec 16932 51 16933
spec 16926 16652 16934
+ 16652 51
+ 16651 16936
+ 16918 51
+ 16668 16938
= 16939 16677
= 16938 1
+ 7834 16659
+ 7024 313
= 16943 16694
spec 16686 51 16687
spec 16944 7736 16945
+ 7834 16883
+ 7024 16886
= 16948 16679
refl 16947
law 16950
subst 16949 16883 16659 16884 16951
+ 16918 1
+ 7024 16711
= 16953 16954
+ 7071 5
+ 16956 1
= 16957 16682
all 16958
spec 23 7834 2815
spec 16959 7736 16960
spec 16955 51 16961
subst 16941 16947 16942 16952 16962
subst 16941 16942 16922 16946 16963
refl 16937
law 16965
subst 16940 16936 16922 16964 16966
+ 16919 1
+ 16668 16953
= 16968 16969
+ 16927 5
+ 16971 1
= 16972 16928
all 16973
spec 23 16651 2815
spec 16974 16652 16975
spec 16970 51 16976
subst 16921 16937 16923 16967 16977
subst 16921 16923 16654 16935 16978
s 16653
= 1 16920
+ 16653 0
s 16982
+ 16919 0
s 16984
= 16985 193
add0 16653
law 16987
refl 16983
law 16989
subst 16986 16982 16653 16988 16990
addS 16653 0
law 16992
subst 16921 16983 16980 16991 16993
refl 16917
law 16995
subst 16981 16917 16980 16994 16996
= 16647 193
= 16646 1
* 1 7736
+ 17000 5
+ 1 17001
* 17 17002
* 5 7799
+ 17004 17
+ 5 17005
* 112 17006
= 17007 1
* 17 17001
+ 70 17009
* 112 17005
+ 148 17011
= 17012 1
+ 7834 17009
+ 7024 17011
= 17015 16679
= 17011 1
* 17 17000
+ 17018 69
* 112 17004
+ 17020 430
= 17021 1
+ 16651 69
+ 16668 430
= 17024 16677
refl 17023
law 17026
subst 17025 69 7736 9214 17027
+ 1 430
= 17021 17029
= 17020 1
* 17 7736
* 1 17032
* 5 16028
= 17034 59
= 16028 1
* 7736 17
spec 9221 17 9222
* 69 17
= 16034 5951
refl 17039
law 17041
subst 17040 69 7736 9214 17042
= 1 16034
* 430 1
* 112 70
= 17045 17046
spec 15612 5 15613
spec 17047 17 17048
subst 17044 17039 17032 17049 17042
subst 17036 17039 17037 17043 17050
subst 17036 17037 16650 17038 17051
refl 17033
law 17053
subst 17035 17032 16650 17052 17054
* 7834 7736
spec 16754 7736 16755
* 70 7736
* 148 7799
= 17059 15378
refl 17058
law 17061
subst 17060 70 7834 16760 17062
= 1 17059
spec 7563 7736 16765
subst 17064 17058 17018 17065 17062
subst 17031 17058 17056 17063 17066
subst 17031 17056 17033 17057 17067
subst 17031 17033 16651 17055 17068
refl 17019
law 17070
subst 17030 17018 16651 17069 17071
subst 17022 17023 16666 17028 17072
+ 17004 1
* 112 17074
+ 17020 335
= 17075 17076
spec 15579 17000 15580
spec 17077 5 17078
subst 17017 17019 16666 17073 17079
refl 17014
law 17081
subst 17016 17009 16666 17080 17082
+ 1 17011
= 17012 17084
refl 17010
law 17086
subst 17085 70 7834 16760 17087
subst 17013 17014 16672 17083 17088
spec 15579 1 15580
spec 8269 17001 17090
subst 17008 17010 16672 17089 17091
subst 17008 16672 16653 16689 17092
= 16646 335
= 16645 1
+ 17001 1
+ 17005 5
= 17097 1
+ 17000 13
+ 17004 8
+ 5 17074
= 17100 17101
* 17 15399
+ 17103 8
+ 17103 1
+ 5 17105
= 17104 17106
all 17107
spec 34 17000 2815
spec 17108 1 17109
spec 17102 5 17110
+ 17000 8
+ 17004 18
= 17113 17074
refl 17112
law 17115
subst 17114 8 13 14983 17116
+ 17005 1
+ 17004 25
= 17118 17119
+ 17103 5
+ 17121 1
= 17122 17104
all 17123
spec 23 17000 2815
spec 17124 5 17125
spec 17120 1 17126
subst 17098 17112 17099 17117 17127
subst 17098 17099 17002 17111 17128
= 16645 13
= 16644 1
* 5 16660
* 17 16663
= 17133 1
+ 5 17000
spec 14166 17000 14167
* 5 7834
+ 4460 17137
* 17 7024
+ 14817 17139
= 17140 1
+ 5 17137
+ 17 17139
= 17143 25
= 17139 1
* 64 17
spec 7789 17 7790
* 59 17
* 69 112
= 17149 5951
refl 17148
law 17151
subst 17150 59 64 7837 17152
= 1 17149
spec 84 17 7842
subst 17154 17148 17137 17155 17152
subst 17145 17148 17146 17153 17156
subst 17145 17146 17000 17147 17157
refl 17142
law 17159
subst 17144 17137 17000 17158 17160
+ 1 17139
= 17140 17162
refl 17138
law 17164
subst 17163 4460 5 14835 17165
subst 17141 17142 17135 17161 17166
spec 14842 7834 14843
subst 17134 17138 17135 17167 17168
subst 17134 17135 17001 17136 17169
= 16644 70
refl 481
law 17172
subst 17171 480 16660 16876 17173
subst 17131 17132 17001 17170 17174
refl 482
law 17176
subst 17130 481 17001 17175 17177
subst 17095 17096 17002 17129 17178
refl 483
law 17180
subst 17094 482 17002 17179 17181
subst 16999 17003 16653 17093 17182
refl 484
law 17184
subst 16998 483 16653 17183 17185
subst 16648 16980 16917 16997 17186
subst 16648 16917 16654 16979 17187
subst 16648 16654 486 16916 17188
gen 17189
gen 17190
gen 17191
mp 490 16642 17192
intro 17193
* 11543 5
* 12153 1
s 17196
= 17195 17197
imp 17198 89
all 17199
imp 17200 89
imp 17201 89
all 17202
imp 17203 89
= 58 446
imp 17205 89
all 17206
spec 12929 193 2815
spec 317 1 2815
mp 317 17208 17209
imp 710 186
imp 12785 17211
spec 16302 17 16303
spec 17212 112 17213
+ 193 5
= 17215 17
spec 499 5 2815
+ 6 17
= 17218 1
+ 51 13
+ 168 5
= 1 17221
= 17221 1
+ 51 17
+ 17224 5
= 17225 1
+ 51 18
= 17227 313
refl 5505
law 17229
subst 17228 8 13 14983 17230
+ 17224 1
+ 51 25
= 17232 17233
spec 5507 5 5508
spec 17234 1 17235
subst 17226 5505 17220 17231 17236
= 17221 13
= 168 1
+ 5 51
spec 14166 51 14167
+ 17 51
= 1 17242
= 17242 1
s 4197
s 4199
= 17246 193
refl 17245
law 17248
subst 17247 4197 5 4455 17249
addS 5 0
law 17251
subst 17244 17245 6 17250 17252
refl 17240
law 17254
subst 17243 17240 6 17253 17255
subst 17239 17240 5503 17241 17256
refl 7
law 17258
subst 17238 6 5503 17257 17259
subst 17223 5504 17220 17237 17260
subst 17222 7 17220 17261 17259
+ 313 5
spec 5507 1 5508
spec 5506 5 17264
= 17218 42
= 6 1
+ 1 51
spec 15 1 2815
spec 14 51 17269
= 1 17240
= 17240 1
+ 1 0
s 17273
= 17245 193
add0 1
law 17276
refl 17274
law 17278
subst 17275 17273 1 17277 17279
addS 1 0
law 17281
subst 17272 17274 193 17280 17282
refl 17268
law 17284
subst 17271 17268 193 17283 17285
subst 17267 17268 313 17270 17286
refl 17215
law 17288
subst 17266 193 313 17287 17289
subst 17219 17263 17220 17265 17290
subst 17219 17220 7 17262 17291
subst 17219 7 17 2815 17292
mp 17216 17217 17293
intro 17294
mp 501 17214 17295
mp 1311 17296 2815
mp 3881 17210 17297
* 13083 5
s 16565
= 17299 17300
imp 17301 89
all 17302
imp 17303 89
imp 17304 89
all 17305
imp 17306 89
* 11543 1
* 11542 11542
* 11542 17309
s 17310
= 17308 17311
imp 17312 89
all 17313
= 313 11542
imp 17315 89
all 17316
imp 17317 89
spec 428 458 2815
spec 10531 446 10532
mp 10521 17320 10534
mp 12976 17321 2815
mp 17318 17319 17322
* 638 765
s 17324
* 17325 5
s 16550
= 17326 17327
imp 17328 89
all 17329
imp 17330 89
imp 17331 89
all 17332
imp 17333 89
* 636 17
* 636 13082
* 17335 17336
+ 17337 5
* 13083 17338
= 17339 17300
imp 17340 89
all 17341
imp 17342 89
* 380 11542
* 10039 17344
+ 17345 1
spec 17332 17346 2815
* 11543 17346
* 12153 17345
s 17349
= 17348 17350
spec 17341 17345 2815
= 17339 1
* 11543 17345
+ 17354 17308
* 13083 17337
+ 17356 17299
= 17357 1
+ 17354 17311
* 13082 13082
* 13082 17360
s 17361
+ 17356 17362
= 17363 1
* 591 17345
s 17365
+ 17354 17366
* 12091 17337
s 17368
+ 17356 17369
= 17370 1
+ 11543 591
* 17372 17345
s 17373
+ 13083 12091
* 17375 17337
s 17376
* 1 17337
s 17378
= 17377 17379
= 1 12182
= 12182 1
+ 380 168
* 17383 590
s 17384
+ 636 380
* 17386 597
s 17387
= 17388 1
+ 11542 591
s 17390
= 1 17375
+ 13083 1
+ 13082 1
s 17394
= 17393 17395
spec 11 11542 2815
spec 17396 591 17397
refl 17372
law 17399
subst 17392 17372 17391 17398 17400
= 17388 193
* 17386 1
+ 646 385
= 17403 17404
+ 638 5
* 17406 1
+ 4598 59
= 17407 17408
all 17409
spec 80 380 2815
spec 17410 168 17411
spec 17405 590 17412
refl 17385
law 17414
subst 17402 17384 17390 17413 17415
subst 17389 17391 17372 17401 17416
s 5886
= 12182 17418
s 1446
= 1 17386
addS 380 17
law 17422
refl 17383
law 17424
subst 17421 17383 17420 17423 17425
= 638 193
+ 636 112
= 1 17428
refl 1446
law 17430
subst 17429 1446 127 2815 17431
subst 17427 127 1446 17432 2987
subst 2965 17420 17383 17426 17433
refl 12153
law 17435
subst 17419 636 17383 17434 17436
subst 17382 17385 17372 17417 17437
subst 17381 12153 17372 17438 17436
refl 17374
law 17440
subst 17380 17372 12153 17439 17441
+ 17354 17365
s 17443
+ 17356 17368
s 17445
= 17446 193
= 1 17376
* 17375 1
* 13083 1
* 12091 1
+ 17450 17451
= 17449 17452
+ 17325 5
* 17454 1
* 17325 1
+ 17456 59
= 17455 17457
all 17458
spec 80 11543 2815
spec 17459 591 17460
spec 17453 17345 17461
refl 17373
law 17463
subst 17448 17373 17443 17462 17464
refl 17444
law 17466
subst 17447 17443 17373 17465 17467
addS 17354 17365
law 17469
subst 17371 17444 17374 17468 17470
subst 17371 17374 17350 17442 17471
+ 17356 193
= 17363 17473
= 1 17368
= 17368 1
* 168 10039
* 590 17344
* 17477 17478
* 597 17336
* 1 17480
= 17481 17361
* 380 17335
= 1 17483
= 17483 1
* 380 278
* 636 11305
= 17487 646
refl 17486
law 17489
subst 17488 278 590 2815 17490
+ 17004 7024
+ 7736 17492
+ 5 17493
= 1 17487
= 17487 1
+ 5 7736
* 2858 17497
* 2963 15382
= 17499 1
+ 17497 17492
+ 15382 1
+ 17 16711
= 17502 17503
spec 14723 7736 14724
spec 17504 17492 17505
* 51 17497
* 112 17497
+ 17507 17508
* 51 15382
* 127 15382
+ 17510 17511
= 17512 1
+ 17497 17508
+ 15382 17511
= 17515 17502
= 17511 1
+ 7024 17004
+ 1 7071
= 16683 17519
spec 15 7024 2815
spec 17520 17004 17521
* 112 7736
+ 148 17523
* 127 7799
+ 146 17525
= 17526 1
+ 7024 17523
+ 7071 17525
= 17529 16683
= 17525 1
* 5 430
* 17 9768
= 17533 70
refl 17532
law 17535
subst 17534 430 7799 15735 17536
* 7024 17
* 7071 1
* 17 7539
= 17539 17540
spec 7564 112 7565
spec 17541 17 17542
* 148 17
* 146 112
= 17545 5951
refl 17544
law 17547
subst 17546 148 7024 16067 17548
= 1 17545
* 146 1
* 127 70
= 17551 17552
spec 7524 5 7525
spec 17553 17 17554
subst 17550 17544 17523 17555 17548
subst 17531 17544 17538 17549 17556
subst 17531 17538 17532 17543 17557
subst 17531 17532 17004 17537 17558
refl 17528
law 17560
subst 17530 17523 17004 17559 17561
+ 1 17525
= 17526 17563
refl 17524
law 17565
subst 17564 148 7024 16067 17566
subst 17527 17528 17518 17562 17567
* 127 25
+ 146 7539
= 17569 17570
* 446 8
+ 7520 7598
= 17572 17573
all 17574
spec 74 112 2815
spec 17575 5 17576
spec 17571 7736 17577
subst 17517 17524 17518 17568 17578
subst 17517 17518 17492 17522 17579
refl 17514
law 17581
subst 17516 17508 17492 17580 17582
+ 1 17511
= 17512 17584
= 17510 1
* 51 7736
+ 244 17587
+ 5853 16112
= 17589 1
+ 5 17587
+ 17 16112
= 17592 25
spec 56 7736 2815
refl 17591
law 17595
subst 17593 17587 7736 17594 17596
+ 1 16112
= 17589 17598
refl 17588
law 17600
subst 17599 244 5 7894 17601
subst 17590 17591 17497 17597 17602
spec 16132 7736 16133
subst 17586 17588 17497 17603 17604
refl 17509
law 17606
subst 17585 17507 17497 17605 17607
subst 17513 17514 17501 17583 17608
spec 16227 17497 16228
subst 17500 17509 17501 17609 17610
subst 17500 17501 17494 17506 17611
* 2858 278
* 2963 11305
= 17614 16225
= 11305 1
* 17224 5
* 2858 17
= 17618 1
+ 244 69
+ 5853 430
= 17621 1
+ 5 69
+ 17 430
= 17624 25
refl 17623
law 17626
subst 17625 69 7736 9214 17627
= 17621 17029
refl 17620
law 17630
subst 17629 244 5 7894 17631
subst 17622 17623 17497 17628 17632
= 16206 16209
spec 5931 17 5932
spec 17634 5 17635
subst 17619 17620 17497 17633 17636
= 11305 7834
= 380 1
spec 12600 51 12601
= 1 2855
= 2855 1
= 2867 193
add0 17
law 17644
refl 17246
law 17646
subst 17643 4199 17 17645 17647
addS 17 0
law 17649
subst 17642 17246 168 17648 17650
refl 17242
law 17652
subst 17641 17242 168 17651 17653
subst 17639 17242 17224 17640 17654
refl 278
law 17656
subst 17638 168 17224 17655 17657
subst 17616 17617 17497 17637 17658
refl 17613
law 17660
subst 17615 278 17497 17659 17661
* 1 11305
= 17487 17663
subst 17664 380 2858 2882 17490
subst 17496 17613 17498 17662 17665
subst 17496 17498 17494 17612 17666
subst 17495 17486 17494 17667 17490
+ 5 7024
* 17224 17669
+ 17 7071
* 2858 17671
= 17672 1
+ 7736 17004
+ 17669 17674
+ 7799 17103
+ 17671 17676
= 17677 1
+ 7024 17674
+ 5 17679
+ 7071 17676
+ 17 17681
= 17682 25
= 17681 1
+ 7736 17518
+ 7071 17103
+ 7799 17686
= 17687 16711
refl 17685
law 17689
subst 17688 17518 17492 17522 17690
+ 7071 16711
+ 7799 16683
= 17692 17693
+ 7026 8
+ 7026 1
+ 5 17696
= 17695 17697
all 17698
spec 34 7024 2815
spec 17699 7736 17700
spec 17694 17004 17701
subst 17684 17685 17493 17691 17702
refl 17680
law 17704
subst 17683 17679 17493 17703 17705
+ 17671 1
+ 17 16683
= 17707 17708
spec 14723 7024 14724
spec 17709 17674 17710
subst 17678 17680 17494 17706 17711
* 51 17669
* 17 17669
+ 17713 17714
* 51 17671
* 112 17671
+ 17716 17717
= 17718 1
+ 17669 17714
+ 17671 17717
= 17721 17707
= 17717 1
+ 69 17139
* 112 7071
+ 430 17725
= 17726 1
+ 7736 17139
+ 7799 17725
= 17729 16711
= 17725 1
* 7736 112
spec 9221 112 9222
* 430 127
= 17734 7640
refl 17149
law 17736
subst 17735 69 7736 9214 17737
= 1 17734
spec 17047 112 17048
subst 17739 17149 17139 17740 17737
subst 17731 17149 17732 17738 17741
subst 17731 17732 17004 17733 17742
refl 17728
law 17744
subst 17730 17139 17004 17743 17745
+ 1 17725
= 17726 17747
refl 17724
law 17749
subst 17748 69 7736 9214 17750
subst 17727 17728 17674 17746 17751
* 112 25
+ 430 335
= 17753 17754
spec 15579 5 15580
spec 17755 7024 17756
subst 17723 17724 17674 17752 17757
refl 17720
law 17759
subst 17722 17714 17674 17758 17760
+ 1 17717
= 17718 17762
= 17716 1
+ 244 16808
* 51 7071
+ 5853 17766
= 17767 1
+ 5 16808
+ 17 17766
= 17770 25
spec 56 7024 2815
refl 17769
law 17773
subst 17771 16808 7024 17772 17774
+ 1 17766
= 17767 17776
refl 17765
law 17778
subst 17777 244 5 7894 17779
subst 17768 17769 17669 17775 17780
spec 16132 7024 16133
subst 17764 17765 17669 17781 17782
refl 17715
law 17784
subst 17763 17713 17669 17783 17785
subst 17719 17720 17675 17761 17786
spec 17634 17669 17635
subst 17673 17715 17675 17787 17788
subst 17673 17675 17494 17712 17789
* 17224 10039
* 2858 17335
= 17792 16206
= 17335 1
* 2858 5
* 2963 17
= 17796 1
+ 244 148
+ 5853 146
= 17799 1
+ 5 148
+ 17 146
= 17802 25
refl 17801
law 17804
subst 17803 148 7024 16067 17805
+ 1 146
= 17799 17807
refl 17798
law 17809
subst 17808 244 5 7894 17810
subst 17800 17801 17669 17806 17811
spec 16227 5 16228
subst 17797 17798 17669 17812 17813
= 17335 7834
refl 10039
law 17816
subst 17815 380 2858 2882 17817
subst 17794 17795 17669 17814 17818
refl 17791
law 17820
subst 17793 10039 17669 17819 17821
* 1 17335
= 17483 17823
refl 17477
law 17825
subst 17824 168 17224 17655 17826
subst 17485 17791 17670 17822 17827
subst 17485 17670 17494 17790 17828
subst 17485 17494 17486 17668 17829
subst 17485 17486 11542 17491 17830
subst 17484 17477 11542 17831 17826
* 13082 1
= 17833 17361
= 1 17480
= 17480 1
* 590 380
* 17837 11542
* 597 636
* 17839 13082
* 1 13082
= 17840 17841
spec 5887 380 5888
refl 17838
law 17844
subst 17842 17837 11542 17843 17845
= 1 17840
* 17839 1
* 597 646
= 17848 17849
spec 8008 380 8009
spec 17850 11542 17851
subst 17847 17838 17478 17852 17845
subst 17836 17838 17309 17846 17853
refl 17478
law 17855
subst 17835 17478 17309 17854 17856
refl 17310
law 17858
subst 17834 17309 17478 17857 17859
subst 17482 11542 17477 17832 17860
* 17335 1
* 12091 17862
* 17483 5885
= 17863 17864
* 12137 59
* 643 8119
= 17866 17867
all 17868
* 5826 59
* 952 70
= 17870 17871
all 17872
all 17873
spec 436 168 2815
spec 17874 590 17875
spec 17869 10039 17876
spec 17865 17344 17877
subst 17476 17479 17310 17861 17878
refl 17365
law 17880
subst 17475 17365 17310 17879 17881
refl 17359
law 17883
subst 17474 17310 17365 17882 17884
subst 17364 17367 17350 17472 17885
+ 17356 1
= 17357 17887
refl 17355
law 17889
subst 17888 17308 17311 2815 17890
subst 17358 17359 17350 17886 17891
+ 17337 1
* 13083 17893
+ 17356 17450
= 17894 17895
* 17325 8
+ 17326 17456
= 17897 17898
all 17899
spec 74 11543 2815
spec 17900 17345 17901
spec 17896 1 17902
subst 17353 17355 17350 17892 17903
mp 17351 17352 17904
intro 17905
mp 17343 17347 17906
intro 17907
mp 17334 2815 17908
intro 17909
gen 17910
mp 17314 17323 17911
intro 17912
dne 17913
mp 17307 2815 17914
intro 17915
gen 17916
mp 17207 17298 17917
intro 17918
dne 17919
mp 17204 2815 17920
intro 17921
gen 17922
mp 233 2815 17923
intro 17924
dne 17925
intro 17926
intro 17927
intro 17928
intro 17929
gen 17930
gen 17931
gen 17932
gen 17933
mp 479 17194 17934
intro 17935
* 9768 69
= 17937 1
* 112 83
* 112 69
* 127 17940
= 17941 1
* 112 7788
* 146 148
= 1 17944
spec 17553 70 17554
refl 432
law 17947
subst 17945 432 17943 17946 17948
= 17941 7539
= 17940 1
* 17 148
= 1 17952
= 17952 1
= 17952 70
refl 7788
law 17956
subst 17955 70 7834 16760 17957
subst 17954 17137 17000 17158 17958
subst 17953 7788 17000 17959 17957
* 17 64
= 17523 1
* 1 69
= 17532 59
refl 17963
law 17965
subst 17964 69 7736 9214 17966
* 7834 5
spec 16754 5 16755
* 70 5
= 17544 7834
refl 17970
law 17972
subst 17971 70 7834 16760 17973
= 1 17544
spec 7563 5 16765
subst 17975 17970 17961 17976 17973
subst 17962 17970 17968 17974 17977
subst 17962 17968 17963 17969 17978
subst 17962 17963 17000 17967 17979
= 17940 335
refl 83
law 17982
subst 17981 59 64 7837 17983
subst 17951 17961 17000 17980 17984
subst 17951 17000 7788 17960 17985
refl 17939
law 17987
subst 17950 83 7788 17986 17988
subst 17942 17943 432 17949 17989
spec 16043 59 16044
subst 17938 17939 432 17990 17991
gen 17992
gen 17993
gen 17994
gen 17995
mp 437 17936 17996
intro 17997
spec 419 1 2815
mp 326 17999 2815
* 17 16649
s 18001
= 979 18002
imp 18003 89
all 18004
imp 18005 89
s 59
* 6 18007
= 18008 423
spec 18004 18007 2815
s 64
* 193 18011
* 1 1
* 1 18013
s 18014
= 18012 18015
subst 3639 5 193 2815 3910
* 6 5
s 18018
* 11779 18019
= 18020 1
+ 18013 18014
+ 18013 18022
+ 18013 18023
+ 1 18024
+ 1 18025
+ 1 18026
+ 51 18027
+ 51 18028
* 193 193
* 193 18030
s 18031
* 6 6
* 6 18033
s 18034
= 1 18035
= 18035 1
+ 18028 51
+ 421 422
+ 421 18039
+ 421 18040
+ 5 18041
+ 5 18042
+ 5 18043
+ 51 18044
+ 18045 51
= 18046 1
+ 18027 51
+ 51 18048
+ 18044 51
+ 51 18050
= 18051 313
= 18050 1
+ 51 18026
+ 1 18054
spec 16162 18026 16164
+ 18026 51
+ 1 18057
+ 18043 51
+ 5 18059
= 18060 8
= 18059 1
+ 51 18025
+ 1 18063
spec 16162 18025 16164
+ 18025 51
+ 1 18066
+ 18042 51
+ 5 18068
= 18069 8
= 18068 1
+ 51 18024
+ 1 18072
spec 16162 18024 16164
+ 18024 51
+ 1 18075
+ 18041 51
+ 5 18077
= 18078 8
= 18077 1
+ 51 18023
+ 18013 18081
+ 421 313
+ 421 1
+ 51 18084
= 18083 18085
+ 16649 8
+ 16649 1
+ 5 18088
= 18087 18089
all 18090
spec 34 18013 2815
spec 18091 51 18092
spec 18086 18023 18093
+ 18023 51
+ 18013 18095
+ 18040 51
+ 421 18097
= 18098 18084
= 18097 1
+ 51 18022
+ 18013 18101
spec 18086 18022 18093
+ 18022 51
+ 18013 18104
+ 18039 51
+ 421 18106
= 18107 18084
= 18106 1
+ 51 18014
+ 18013 18110
spec 18086 18014 18093
+ 18014 51
+ 18013 18113
+ 422 51
+ 421 18115
= 18116 18084
+ 422 1
+ 1 422
= 18118 18119
spec 15 18014 2815
spec 18120 51 18121
refl 18114
law 18123
subst 18117 18113 18110 18122 18124
+ 18039 1
+ 421 18118
= 18126 18127
+ 16649 5
+ 18129 1
= 18130 18087
all 18131
spec 23 18013 2815
spec 18132 18014 18133
spec 18128 51 18134
subst 18109 18114 18111 18125 18135
subst 18109 18111 18101 18112 18136
refl 18105
law 18138
subst 18108 18104 18101 18137 18139
+ 18040 1
+ 421 18126
= 18141 18142
spec 18132 18022 18133
spec 18143 51 18144
subst 18100 18105 18102 18140 18145
subst 18100 18102 18081 18103 18146
refl 18096
law 18148
subst 18099 18095 18081 18147 18149
+ 18041 1
+ 421 18141
= 18151 18152
spec 18132 18023 18133
spec 18153 51 18154
subst 18080 18096 18082 18150 18155
subst 18080 18082 18072 18094 18156
refl 18076
law 18158
subst 18079 18075 18072 18157 18159
+ 18042 1
+ 5 18151
= 18161 18162
spec 22 18024 14764
spec 18163 51 18164
subst 18071 18076 18073 18160 18165
subst 18071 18073 18063 18074 18166
refl 18067
law 18168
subst 18070 18066 18063 18167 18169
+ 18043 1
+ 5 18161
= 18171 18172
spec 22 18025 14764
spec 18173 51 18174
subst 18062 18067 18064 18170 18175
subst 18062 18064 18054 18065 18176
refl 18058
law 18178
subst 18061 18057 18054 18177 18179
+ 18044 1
+ 5 18171
= 18181 18182
spec 22 18026 14764
spec 18183 51 18184
subst 18053 18058 18055 18180 18185
subst 18053 18055 18028 18056 18186
refl 18049
law 18188
subst 18052 18048 18028 18187 18189
+ 18045 1
+ 51 18181
= 18191 18192
spec 5507 18027 5508
spec 18193 51 18194
subst 18047 18049 18029 18190 18195
s 18028
= 1 18046
+ 18028 0
s 18199
+ 18045 0
s 18201
= 18202 193
add0 18028
law 18204
refl 18200
law 18206
subst 18203 18199 18028 18205 18207
addS 18028 0
law 18209
subst 18047 18200 18197 18208 18210
refl 18038
law 18212
subst 18198 18038 18197 18211 18213
= 18035 193
= 18034 1
+ 1 18013
+ 1 18217
+ 51 18218
* 313 18219
+ 5 421
+ 5 18221
+ 51 18222
* 5503 18223
= 18224 1
+ 1 18023
+ 18219 18226
+ 5 18040
+ 18223 18228
= 18229 1
+ 18218 18226
+ 51 18231
+ 18222 18228
+ 51 18233
= 18234 313
= 18233 1
+ 18217 18226
+ 1 18237
+ 18221 18228
+ 5 18239
= 18240 8
= 18239 1
+ 18013 18226
+ 1 18243
+ 421 18228
+ 5 18245
= 18246 8
+ 421 8
+ 5 18084
= 18248 18249
spec 18091 1 18092
spec 18250 18023 18251
refl 18244
law 18253
subst 18247 18243 18025 18252 18254
+ 18221 1
= 18256 18249
spec 22 18013 14764
spec 18257 18226 18258
subst 18242 18244 18026 18255 18259
refl 18238
law 18261
subst 18241 18237 18026 18260 18262
+ 18222 1
+ 5 18256
= 18264 18265
spec 22 18217 14764
spec 18266 18226 18267
subst 18236 18238 18027 18263 18268
refl 18232
law 18270
subst 18235 18231 18027 18269 18271
+ 18223 1
+ 51 18264
= 18273 18274
spec 5507 18218 5508
spec 18275 18226 18276
subst 18230 18232 18028 18272 18277
* 51 18219
* 1 18219
+ 18279 18280
* 51 18223
* 5 18223
+ 18282 18283
= 18284 1
+ 18219 18280
+ 18223 18283
= 18287 18273
= 18283 1
* 1 18218
+ 52 18290
* 5 18222
+ 4460 18292
= 18293 1
+ 1 18290
+ 5 18292
= 18296 8
= 18292 1
* 1 18217
+ 18013 18299
* 5 18221
+ 421 18301
= 18302 18084
* 5 8
+ 421 59
= 18304 18305
spec 73 1 14863
spec 18306 18013 18307
refl 18300
law 18309
subst 18303 18299 18022 18308 18310
spec 18306 18217 18307
subst 18298 18300 18023 18311 18312
refl 18295
law 18314
subst 18297 18290 18023 18313 18315
+ 1 18292
= 18293 18317
refl 18291
law 18319
subst 18318 52 1 4463 18320
subst 18294 18295 18226 18316 18321
spec 14877 18218 14878
subst 18289 18291 18226 18322 18323
refl 18286
law 18325
subst 18288 18280 18226 18324 18326
+ 1 18283
= 18284 18328
= 18282 1
* 51 18218
+ 16805 18331
* 51 18222
+ 16805 18333
= 18334 1
+ 51 18331
+ 51 18333
= 18337 313
= 18333 1
* 51 18217
+ 55 18340
* 51 18221
+ 244 18342
= 18343 1
+ 1 18340
+ 5 18342
= 18346 8
= 18342 1
* 51 18013
+ 55 18349
* 51 421
+ 244 18351
= 18352 1
+ 1 18349
+ 5 18351
= 18355 8
spec 56 18013 2815
refl 18354
law 18358
subst 18356 18349 18013 18357 18359
+ 1 18351
= 18352 18361
refl 18350
law 18363
subst 18362 55 1 8288 18364
subst 18353 18354 18217 18360 18365
spec 7717 1 7718
spec 7716 18013 18367
subst 18348 18350 18217 18366 18368
refl 18345
law 18370
subst 18347 18340 18217 18369 18371
+ 1 18342
= 18343 18373
refl 18341
law 18375
subst 18374 55 1 8288 18376
subst 18344 18345 18218 18372 18377
spec 7716 18217 18367
subst 18339 18341 18218 18378 18379
refl 18336
law 18381
subst 18338 18331 18218 18380 18382
+ 1 18333
= 18334 18384
refl 18332
law 18386
subst 18385 16805 51 16820 18387
subst 18335 18336 18219 18383 18388
spec 16827 18218 16828
subst 18330 18332 18219 18389 18390
refl 18281
law 18392
subst 18329 18279 18219 18391 18393
subst 18285 18286 18227 18327 18394
spec 5931 1 5932
spec 5930 18219 18396
subst 18225 18281 18227 18395 18397
subst 18225 18227 18028 18278 18398
* 313 18030
* 5503 18033
= 18401 5928
= 18033 1
* 313 313
* 5503 5503
= 18405 1
+ 313 18217
spec 5506 18217 17264
* 1 313
+ 16825 18409
* 51 5503
* 5 5503
+ 18411 18412
= 18413 1
+ 313 18409
+ 5503 18412
= 18416 5504
= 18412 1
+ 52 18013
+ 4460 421
+ 1 421
= 18420 18421
refl 18419
law 18423
subst 18422 52 1 4463 18424
spec 14877 1 14878
subst 18418 18419 18217 18425 18426
refl 18415
law 18428
subst 18417 18409 18217 18427 18429
+ 1 18412
= 18413 18431
= 18411 1
+ 16805 244
= 18434 1
+ 51 55
+ 51 244
= 18437 313
refl 18436
law 18439
subst 18438 55 1 8288 18440
+ 1 244
= 18434 18442
refl 16826
law 18444
subst 18443 16805 51 16820 18445
subst 18435 18436 313 18441 18446
spec 16827 1 16828
subst 18433 16826 313 18447 18448
refl 18410
law 18450
subst 18432 16825 313 18449 18451
subst 18414 18415 18407 18430 18452
spec 5930 313 18396
subst 18406 18410 18407 18453 18454
subst 18406 18407 18219 18408 18455
* 313 193
* 5503 6
= 18458 5928
refl 18457
law 18460
subst 18459 193 313 17287 18461
* 1 6
= 18033 18463
refl 18030
law 18465
subst 18464 193 313 17287 18466
subst 18403 18457 18404 18462 18467
subst 18403 18404 18219 18456 18468
refl 18400
law 18470
subst 18402 18030 18219 18469 18471
* 1 18033
= 18034 18473
refl 18031
law 18475
subst 18474 193 313 17287 18476
subst 18216 18400 18220 18472 18477
subst 18216 18220 18028 18399 18478
refl 18032
law 18480
subst 18215 18031 18028 18479 18481
subst 18037 18197 18038 18214 18482
subst 18037 18038 18029 18196 18483
subst 18036 18032 18029 18484 18481
+ 51 313
+ 51 18217
* 18486 18487
+ 51 5503
+ 51 18221
* 18489 18490
= 18491 1
+ 1 18226
+ 51 18493
+ 18487 18494
+ 5 18228
+ 51 18496
+ 18490 18497
= 18498 1
+ 18217 18494
+ 51 18500
+ 18221 18497
+ 51 18502
= 18503 313
= 18502 1
+ 18013 18494
+ 1 18506
+ 421 18497
+ 5 18508
= 18509 8
= 18508 1
+ 18013 18493
+ 51 18512
+ 421 18496
+ 51 18514
= 18515 313
= 18514 1
spec 18250 18226 18251
subst 18517 18244 18026 18255 18518
refl 18513
law 18520
subst 18516 18512 18026 18519 18521
spec 18086 18493 18093
subst 18511 18513 18054 18522 18523
refl 18507
law 18525
subst 18510 18506 18054 18524 18526
spec 18257 18494 18258
subst 18505 18507 18055 18527 18528
subst 18505 18055 18028 18056 18529
refl 18501
law 18531
subst 18504 18500 18028 18530 18532
+ 18490 1
+ 51 18256
= 18534 18535
spec 5507 18217 5508
spec 18536 18494 18537
subst 18499 18501 18029 18533 18538
* 51 18487
* 313 18487
+ 18540 18541
* 51 18490
* 5503 18490
+ 18543 18544
= 18545 1
+ 18487 18541
+ 18490 18544
= 18548 18534
= 18544 1
+ 1 18022
+ 18487 18551
+ 5 18039
+ 18490 18553
= 18554 1
+ 18217 18551
+ 51 18556
+ 18221 18553
+ 51 18558
= 18559 313
= 18558 1
+ 18013 18551
+ 1 18562
+ 421 18553
+ 5 18564
= 18565 8
spec 18250 18022 18251
refl 18563
law 18568
subst 18566 18562 18226 18567 18569
spec 18257 18551 18258
subst 18561 18563 18493 18570 18571
refl 18557
law 18573
subst 18560 18556 18493 18572 18574
spec 18536 18551 18537
subst 18555 18557 18494 18575 18576
* 1 18487
+ 18540 18578
* 5 18490
+ 18543 18580
= 18581 1
+ 18487 18578
+ 18490 18580
= 18584 18534
= 18580 1
+ 52 18299
+ 4460 18301
= 18588 1
+ 1 18299
+ 5 18301
= 18591 8
refl 18590
law 18593
subst 18592 18299 18022 18308 18594
+ 1 18301
= 18588 18596
refl 18587
law 18598
subst 18597 52 1 4463 18599
subst 18589 18590 18551 18595 18600
spec 14877 18217 14878
subst 18586 18587 18551 18601 18602
refl 18583
law 18604
subst 18585 18578 18551 18603 18605
+ 1 18580
= 18581 18607
= 18543 1
+ 16805 18340
+ 16805 18342
= 18611 1
+ 51 18340
+ 51 18342
= 18614 313
refl 18613
law 18616
subst 18615 18340 18217 18369 18617
= 18611 18373
refl 18610
law 18620
subst 18619 16805 51 16820 18621
subst 18612 18613 18487 18618 18622
spec 16827 18217 16828
subst 18609 18610 18487 18623 18624
refl 18579
law 18626
subst 18608 18540 18487 18625 18627
subst 18582 18583 18552 18606 18628
spec 5930 18487 18396
subst 18550 18579 18552 18629 18630
subst 18550 18552 18494 18577 18631
refl 18547
law 18633
subst 18549 18541 18494 18632 18634
+ 1 18544
= 18545 18636
refl 18542
law 18638
subst 18637 18540 18487 18625 18639
subst 18546 18547 18495 18635 18640
* 18489 1
+ 55 5928
= 18642 18643
spec 5931 313 5932
spec 18644 18487 18645
subst 18492 18542 18495 18641 18646
subst 18492 18495 18029 18539 18647
* 193 1
s 18649
* 18486 18650
* 18489 18019
= 18652 18642
= 18019 1
+ 18217 51
+ 18221 51
= 18656 1
+ 51 18013
+ 1 18658
spec 16162 18013 16164
+ 18013 51
+ 1 18661
+ 421 51
+ 5 18663
= 18664 8
= 18084 18421
spec 15 18013 2815
spec 18666 51 18667
refl 18662
law 18669
subst 18665 18661 18658 18668 18670
spec 18257 51 18258
subst 18657 18662 18659 18671 18672
subst 18657 18659 18487 18660 18673
s 18217
= 1 18656
+ 18217 0
s 18677
+ 18221 0
s 18679
= 18680 193
add0 18217
law 18682
refl 18678
law 18684
subst 18681 18677 18217 18683 18685
addS 18217 0
law 18687
subst 18657 18678 18675 18686 18688
refl 18655
law 18690
subst 18676 18655 18675 18689 18691
= 18019 193
= 18018 1
* 313 1
* 5503 5
= 18696 1
+ 55 18013
+ 244 421
= 18699 18421
refl 18698
law 18701
subst 18700 55 1 8288 18702
spec 5930 1 18396
subst 18697 18698 18217 18703 18704
= 18018 64
refl 18649
law 18707
subst 18706 193 313 17287 18708
subst 18694 18695 18217 18705 18709
refl 18650
law 18711
subst 18693 18649 18217 18710 18712
subst 18654 18675 18655 18692 18713
subst 18654 18655 18487 18674 18714
refl 18651
law 18716
subst 18653 18650 18487 18715 18717
* 1 18019
= 18020 18719
s 193
= 11779 1
+ 313 51
+ 5503 51
= 18724 1
+ 51 17268
+ 51 17240
= 18727 313
refl 18726
law 18729
subst 18728 17268 313 17270 18730
spec 5506 51 17264
subst 18725 18726 18486 18731 18732
s 313
= 1 18724
+ 313 0
s 18736
+ 5503 0
s 18738
= 18739 193
add0 313
law 18741
refl 18737
law 18743
subst 18740 18736 313 18742 18744
addS 313 0
law 18746
subst 18725 18737 18734 18745 18747
refl 18723
law 18749
subst 18735 18723 18734 18748 18750
= 11779 193
refl 18721
law 18753
subst 18752 193 313 17287 18754
subst 18722 18734 18723 18751 18755
subst 18722 18723 18486 18733 18756
* 18721 18650
refl 18758
law 18759
subst 18720 18721 18486 18757 18760
subst 18021 18651 18488 18718 18761
subst 18021 18488 18029 18648 18762
subst 18021 18029 18032 18485 18763
subst 18016 193 5 18017 18764
mp 18009 18010 18765
intro 18766
mp 18006 2815 18767
intro 18768
gen 18769
mp 196 18000 18770
intro 18771
dne 18772
intro 18773
gen 18774
mp 429 17998 18775
intro 18776
spec 198 1 2815
spec 9130 1 9131
mp 326 18779 2815
subst 3913 1 0 2815 3966
mp 9128 18780 18781
intro 18782
mp 192 18778 18783
intro 18784
gen 18785
mp 420 18777 18786
intro 18787
imp 407 89
all 18789
= 13469 17
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 691 18795
imp 18796 89
imp 18797 89
all 18798
imp 18799 89
* 193 5
spec 397 18801 2815
spec 18800 17 18802
imp 699 89
all 18804
imp 18805 89
spec 18804 1 2815
imp 13476 699
* 459 1
+ 18809 5
= 18810 590
imp 18811 89
all 18812
imp 18813 89
imp 18814 89
imp 11270 18815
imp 18816 89
imp 18817 11279
all 18818
= 400 597
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 268 18824
imp 18825 89
= 597 270
imp 18827 89
all 18828
imp 18829 89
imp 18830 89
imp 268 18831
imp 18832 89
imp 18826 18833
all 18834
all 18835
spec 411 112 2815
spec 18836 17 18837
spec 18819 5 18838
spec 18808 1 18839
mp 407 18840 2815
mp 277 18807 18841
intro 18842
mp 18806 2815 18843
intro 18844
gen 18845
mp 18790 18803 18846
intro 18847
dne 18848
gen 18849
gen 18850
gen 18851
mp 418 18788 18852
intro 18853
mp 406 2815 13615
intro 18855
dne 18856
mp 268 2815 18857
mp 404 2815 2815
intro 18859
intro 18860
mp 406 2815 18861
intro 18862
dne 18863
spec 542 1 2815
= 1 13628
subst 18866 400 127 2815 13636
subst 10002 400 270 13637 18867
mp 271 18865 18868
intro 18869
mp 544 2815 18870
intro 18871
gen 18872
mp 403 18864 18873
intro 18874
dne 18875
mp 274 18858 18876
intro 18877
intro 18878
gen 18879
gen 18880
gen 18881
gen 18882
mp 412 18854 18883
intro 18884
= 386 168
imp 18886 89
all 18887
imp 18888 89
imp 18889 89
imp 384 18890
imp 18891 89
imp 18892 89
all 18893
imp 18894 89
imp 396 18895
all 18896
= 7 168
imp 18898 89
all 18899
imp 18900 89
+ 979 5
= 18902 0
imp 18903 89
all 18904
imp 18905 89
imp 18906 89
imp 18901 18907
imp 18908 89
imp 18909 89
all 18910
imp 18911 89
ind 396
+ 58 0
= 18914 0
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
imp 317 18919
imp 18920 89
spec 18910 0 2815
mp 317 2815 17209
* 193 0
+ 18924 0
= 18925 0
spec 18916 0 2815
* 6 0
+ 18928 0
= 18929 1
mul0 193
law 18931
add0 18924
law 18933
subst 18930 18924 0 18932 18934
mp 18926 18927 18935
intro 18936
mp 18918 18923 18937
intro 18938
mp 18921 18922 18939
intro 18940
mp 18912 18913 18941
+ 646 5
= 18943 380
imp 18944 89
all 18945
imp 18946 89
imp 18947 89
imp 3956 18948
imp 18949 89
imp 18950 89
all 18951
imp 18952 89
mp 390 2815 2815
intro 18954
intro 18955
mp 392 2815 18956
intro 18957
dne 18958
+ 4598 5
= 18960 636
imp 18961 89
all 18962
imp 18963 89
imp 18964 89
imp 16408 18965
imp 18966 89
imp 18967 89
all 18968
imp 18969 89
= 6 380
imp 18971 89
= 11482 636
imp 18973 89
all 18974
imp 18975 89
+ 646 168
= 18977 380
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 18976 18982
imp 18983 89
spec 18968 6 2815
imp 17239 89
= 11487 5
imp 18987 89
all 18988
imp 18989 89
imp 18986 18990
imp 4138 18991
spec 210 6 2815
spec 18992 380 18993
mp 12802 18994 2815
mp 18972 18995 2815
mp 18976 2815 18996
+ 385 6
= 18998 168
spec 18979 1 2815
+ 643 168
= 19001 1
s 386
s 13658
= 19004 193
refl 19003
law 19006
subst 19005 386 17 2815 19007
addS 385 5
law 19009
subst 19002 19003 168 19008 19010
mp 18999 19000 19011
intro 19012
mp 18981 18997 19013
intro 19014
mp 18984 18985 19015
intro 19016
mp 18970 2815 19017
intro 19018
+ 646 0
= 19020 380
imp 19021 89
all 19022
imp 19023 89
imp 19024 89
imp 10525 19025
imp 19026 89
spec 18968 0 2815
spec 317 112 2815
mp 10525 2815 19029
* 380 193
+ 19031 0
= 19032 168
spec 19022 193 2815
+ 14069 0
= 19035 1
+ 385 380
= 13914 1
+ 64 1
+ 64 168
= 19039 19040
= 1 168
refl 6
law 19043
subst 19042 6 380 2815 19044
subst 2859 380 6 19045 2884
+ 58 6
refl 19047
law 19048
subst 19041 6 380 19046 19049
subst 19038 18998 168 19011 19050
mulS 380 1
law 19052
add0 19031
law 19054
subst 19036 19031 19037 19053 19055
subst 19036 19037 168 19051 19056
mp 19033 19034 19057
intro 19058
mp 19024 19030 19059
intro 19060
mp 19027 19028 19061
intro 19062
mp 18970 2815 19063
intro 19064
mp 18972 19019 19065
intro 19066
dne 19067
mp 18970 2815 19068
intro 19069
gen 19070
mp 389 18959 19071
intro 19072
dne 19073
intro 19074
mp 392 2815 13805
intro 19076
dne 19077
mp 384 19075 19078
mp 18953 2815 19079
intro 19080
gen 19081
mp 395 2815 19082
intro 19083
dne 19084
intro 19085
gen 19086
mp 18897 18942 19087
gen 19088
mp 398 18885 19089
intro 19090
= 8 380
imp 19092 89
all 19093
imp 19094 89
imp 19095 365
imp 326 19096
all 19097
imp 19098 369
imp 19099 89
imp 19100 89
imp 326 19101
imp 19102 89
imp 19103 89
all 19104
imp 19105 89
imp 377 19106
all 19107
imp 216 89
all 19109
imp 19110 89
imp 19111 365
imp 326 19112
all 19113
imp 19114 200
imp 19115 89
imp 19116 89
imp 326 19117
imp 19118 89
imp 19119 89
all 19120
imp 19121 89
ind 377
= 59 168
imp 19124 89
all 19125
imp 19126 89
imp 19111 19127
imp 326 19128
all 19129
imp 102 89
imp 19130 19131
imp 19132 89
imp 19133 89
imp 317 19134
imp 19135 89
spec 19120 193 2815
= 313 0
imp 19138 89
all 19139
imp 19140 89
spec 181 0 2815
imp 108 326
imp 322 19143
all 19144
spec 125 51 2815
spec 19145 1 19146
spec 19144 0 19147
mp 326 19148 2815
mp 19111 19149 2815
mp 19141 19142 19150
intro 19151
dne 19152
intro 19153
intro 19154
gen 19155
mp 19130 2815 19156
mp 102 19157 13451
intro 19158
mp 19133 18923 19159
intro 19160
mp 19136 19137 19161
intro 19162
mp 19122 19123 19163
= 8 636
imp 19165 89
all 19166
imp 19167 89
imp 19168 365
imp 326 19169
all 19170
imp 710 89
imp 19171 19172
imp 19173 89
imp 19174 89
imp 326 19175
imp 19176 89
imp 19177 89
all 19178
imp 19179 89
* 5 168
= 313 19181
imp 19182 89
all 19183
imp 19184 89
* 17 380
= 59 19186
imp 19187 89
all 19188
imp 19189 89
imp 19095 19190
imp 326 19191
all 19192
= 113 19181
imp 19194 89
all 19195
imp 19196 89
imp 19197 89
imp 19193 19198
imp 19199 89
imp 19200 89
imp 19185 19201
imp 19202 89
spec 19178 18463 2815
= 313 168
imp 19205 89
all 19206
imp 19207 89
spec 333 1 2815
spec 332 6 19209
mp 326 19210 2815
spec 317 5 2815
mp 19208 19211 19212
mp 19185 2815 19213
imp 19042 89
= 70 112
imp 19216 89
all 19217
imp 19218 89
= 70 148
imp 19220 89
all 19221
imp 19222 89
imp 19219 19223
spec 346 1 2815
spec 345 5 19225
spec 19224 168 19226
imp 445 494
imp 326 19228
spec 19229 1 2815
mp 326 19230 2815
spec 348 17 16531
spec 209 168 16529
mp 19095 19233 2815
mp 19215 19234 2815
mp 384 19232 19235
mp 361 19231 19236
mp 365 19227 19237
mp 19190 2815 19238
intro 19239
= 64 19181
spec 19188 5 2815
= 7834 19186
subst 3913 1 168 2815 3966
* 1 380
= 385 19245
spec 66 168 2815
spec 19246 5 19247
subst 19243 168 1 19244 19248
mp 19241 19242 19249
intro 19250
mp 19190 2815 19251
intro 19252
mp 19215 19240 19253
intro 19254
dne 19255
intro 19256
intro 19257
gen 19258
mp 19193 2815 19259
= 8 19181
imp 19261 89
all 19262
imp 19263 89
spec 12592 1 12593
spec 14303 18463 19265
mp 121 19266 2815
spec 356 1 2815
spec 355 6 19268
mp 19208 19269 19212
mp 19264 19267 19270
mp 19197 19260 19271
intro 19272
mp 19200 19214 19273
intro 19274
mp 19203 19204 19275
intro 19276
intro 19277
mp 121 2815 2815
intro 19279
intro 19280
mp 370 2815 19281
intro 19282
dne 19283
mp 121 19278 19284
intro 19285
mp 368 2815 2815
intro 19287
intro 19288
mp 370 2815 19289
intro 19290
dne 19291
mp 368 19286 19292
intro 19293
mp 371 2815 2815
intro 19295
intro 19296
mp 373 2815 19297
intro 19298
dne 19299
mp 371 19294 19300
intro 19301
mp 373 2815 12763
intro 19303
dne 19304
mp 326 19302 19305
intro 19306
mp 374 19307 2815
mp 19180 2815 19308
intro 19309
gen 19310
mp 376 2815 19311
intro 19312
dne 19313
intro 19314
gen 19315
mp 19108 19164 19316
gen 19317
mp 379 19091 19318
intro 19319
+ 14817 1
= 19321 69
imp 19322 89
all 19323
imp 19324 89
= 25 14817
imp 19326 89
all 19327
imp 19328 89
= 113 15565
imp 19330 89
all 19331
imp 19332 89
+ 15565 1
= 19334 5
imp 19335 89
all 19336
imp 19337 89
imp 19338 121
imp 19333 19339
spec 14304 4460 14305
spec 19340 59 19341
= 5 4460
imp 3752 121
spec 110 5 2815
spec 19344 4460 19345
= 1 14817
refl 4460
law 19348
subst 19347 4460 5 14835 19349
mp 19343 19346 19350
mp 19329 19342 19351
= 19334 148
imp 19353 89
all 19354
imp 19355 89
imp 326 19356
imp 3648 19357
= 147 15576
imp 19359 89
all 19360
imp 19361 89
imp 108 19362
imp 3704 19363
all 19364
= 2133 112
imp 19366 89
all 19367
imp 19368 89
+ 5873 1
= 19370 148
imp 19371 89
all 19372
imp 19373 89
imp 108 19374
imp 19369 19375
all 19376
all 19377
spec 157 5 2815
spec 19378 5 19379
spec 19365 51 19380
spec 19358 1 19381
mp 4169 19382 12796
mp 326 19383 2815
mp 19325 19352 19384
intro 19385
gen 19386
gen 19387
mp 357 19320 19388
intro 19389
+ 17242 1
= 19391 17240
imp 19392 89
all 19393
imp 19394 89
= 6004 18
imp 19396 89
all 19397
imp 19398 89
imp 19399 14301
all 19400
spec 166 5 2815
spec 19401 1 19402
spec 164 51 19403
= 169 17240
imp 19405 89
all 19406
imp 19407 89
= 19391 168
imp 19409 89
all 19410
imp 19411 89
+ 2855 1
= 19413 380
imp 19414 89
all 19415
imp 19416 89
= 19413 5
imp 19418 89
all 19419
imp 19420 89
imp 4138 19421
imp 19417 19422
+ 2856 1
= 19424 17
imp 19425 89
all 19426
imp 19427 89
= 19424 5
imp 19429 89
all 19430
imp 19431 89
imp 108 19432
imp 19428 19433
all 19434
spec 125 17240 2815
spec 19435 6 19436
spec 19423 17268 19437
= 17240 6
imp 17244 19421
spec 110 17240 2815
spec 19440 6 19441
subst 19042 6 5503 17257 19044
subst 17244 5503 6 19443 17241
mp 19439 19442 19444
mp 19412 19438 19445
= 7 17240
imp 19447 89
all 19448
imp 19449 89
= 740 168
imp 19451 89
all 19452
imp 19453 89
imp 186 4138
imp 19454 19455
spec 4147 193 4148
spec 19456 17268 19457
mp 173 19458 2815
= 193 17268
imp 17267 186
spec 110 193 2815
spec 19461 17268 19462
subst 17271 17268 313 17270 17285
subst 17267 313 17268 19464 17287
mp 19460 19463 19465
mp 19450 19459 19466
mp 19408 19446 19467
mp 19395 19404 19468
intro 19469
gen 19470
gen 19471
mp 350 19390 19472
intro 19473
= 7539 430
imp 19475 89
all 19476
imp 19477 89
* 112 64
= 19479 69
spec 19476 64 2815
* 127 7736
= 19482 1
* 335 5
* 15576 17
= 19485 7834
refl 19484
law 19487
subst 19486 335 17 2815 19488
= 1 19485
spec 7524 1 7525
spec 15611 5 19491
subst 19490 19484 19479 19492 19488
subst 19483 19484 69 19489 19493
mp 19480 19481 19494
intro 19495
mp 19478 2815 19496
intro 19497
gen 19498
mp 338 2815 19499
intro 19500
dne 19501
intro 19502
gen 19503
gen 19504
gen 19505
mp 347 19474 19506
intro 19507
+ 16805 1
= 19509 69
imp 19510 89
all 19511
imp 19512 89
= 313 16805
imp 19514 89
all 19515
imp 19516 89
= 19509 5
imp 19518 89
all 19519
imp 19520 89
imp 19521 326
imp 19517 19522
spec 19145 16805 19146
spec 19523 59 19524
= 51 16805
= 51 1
imp 19527 326
spec 110 51 2815
spec 19528 16805 19529
= 1 16805
refl 16805
law 19532
subst 19531 16805 51 16820 19533
mp 19526 19530 19534
mp 19517 19525 19535
= 19509 148
imp 19537 89
all 19538
imp 19539 89
imp 326 19540
imp 571 19541
= 14361 15576
imp 19543 89
all 19544
imp 19545 89
imp 108 19546
imp 441 19547
all 19548
spec 14376 5 14377
spec 19549 51 19550
spec 19542 1 19551
mp 322 19552 2815
mp 326 19553 2815
mp 19513 19536 19554
intro 19555
intro 19556
gen 19557
gen 19558
mp 334 19508 19559
intro 19560
imp 97 317
spec 175 0 2815
spec 19562 1 19563
mp 97 19564 16307
gen 19565
mp 318 19561 19566
intro 19567
= 51 251
imp 19569 89
all 19570
imp 19571 89
imp 19572 89
imp 249 19573
imp 19574 89
= 51 270
imp 19576 89
all 19577
imp 19578 89
imp 19579 89
imp 268 19580
imp 19581 89
= 51 289
imp 19583 89
all 19584
imp 19585 89
imp 19586 89
imp 287 19587
imp 19588 89
imp 19582 19589
imp 262 19590
all 19591
all 19592
imp 19575 89
imp 19593 19594
imp 19595 89
imp 19596 89
imp 19575 19597
imp 19598 89
imp 19599 89
all 19600
imp 19601 89
spec 310 51 2815
s 16805
= 243 19604
imp 19605 89
all 19606
imp 19607 89
* 1 19604
+ 19609 51
= 51 19610
imp 19611 89
all 19612
imp 19613 89
imp 19614 89
imp 19608 19615
imp 19616 89
* 168 51
s 19618
= 7 19619
imp 19620 89
all 19621
imp 19622 89
* 1 19619
+ 19624 5
= 51 19625
imp 19626 89
all 19627
imp 19628 89
imp 19629 89
imp 19623 19630
imp 19631 89
* 281 51
s 19633
= 280 19634
imp 19635 89
all 19636
imp 19637 89
* 1 19634
+ 19639 278
= 51 19640
imp 19641 89
all 19642
imp 19643 89
imp 19644 89
imp 19638 19645
imp 19646 89
imp 19632 19647
imp 262 19648
all 19649
all 19650
imp 19617 89
imp 19651 19652
imp 19653 89
imp 19654 89
imp 19617 19655
imp 19656 89
spec 19600 51 2815
+ 242 0
= 19659 19604
spec 19606 0 2815
= 19659 1
+ 51 51
= 1 19604
= 19604 1
= 1 19663
= 19663 1
+ 51 0
s 19668
= 19669 193
refl 19669
law 19671
subst 19670 19668 51 3969 19672
addS 51 0
law 19674
subst 19667 19669 242 19673 19675
refl 19663
law 19677
subst 19666 19663 242 19676 19678
= 19604 193
refl 19604
law 19681
subst 19680 16805 51 16820 19682
subst 19665 242 19663 19679 19683
subst 19664 19604 19663 19684 19682
+ 19663 0
add0 19663
law 19687
= 19659 17273
refl 19659
law 19690
subst 19689 242 19663 19679 19691
subst 19662 19686 19663 19688 19692
subst 19662 19663 19604 19685 19693
mp 19660 19661 19694
intro 19695
mp 19608 2815 19696
* 0 19604
+ 19698 51
= 51 19699
spec 19612 0 2815
= 1 19699
= 19699 1
+ 0 51
spec 3 51 2815
= 19699 17268
= 19698 1
* 0 19663
spec 49 19663 2815
= 19698 48
refl 19698
law 19711
subst 19710 19604 19663 19684 19712
subst 19707 19708 0 19709 19713
refl 19699
law 19715
subst 19706 19698 0 19714 19716
subst 19703 19704 51 19705 19717
subst 19702 19699 51 19718 19716
mp 19700 19701 19719
intro 19720
mp 19614 19697 19721
intro 19722
mp 19617 2815 19723
mp 19651 2815 12853
mp 19617 19725 19723
intro 19726
mp 19654 19724 19727
intro 19728
mp 19657 19658 19729
intro 19730
mp 19602 19603 19731
intro 19732
mp 312 19568 19733
intro 19734
mp 186 2815 14145
intro 19736
dne 19737
intro 19738
gen 19739
gen 19740
mp 241 19735 19741
intro 19742
imp 3913 89
spec 209 5 16529
imp 369 361
spec 206 5 2815
spec 19746 1 19747
mp 200 19748 2815
mp 204 19745 19749
spec 19344 1 19345
subst 3913 1 5 2815 3966
mp 104 19751 19752
mp 108 2815 19753
intro 19754
mp 19744 19750 19755
intro 19756
gen 19757
gen 19758
mp 237 19743 19759
intro 19760
imp 117 89
= 221 220
* 112 193
= 220 19764
imp 19765 3356
imp 1311 19766
= 19764 221
= 112 5
imp 19768 19769
imp 14301 19770
all 19771
spec 226 5 2815
spec 19772 17 19773
spec 19767 1 19774
imp 19172 445
spec 206 17 2815
spec 19776 5 19777
mp 19762 19778 2815
mp 457 19775 19779
* 112 6
= 1 19781
refl 220
law 19783
subst 19782 220 221 2815 19784
mp 19763 19780 19785
subst 3639 5 17 19786 3910
mp 37 2815 19787
intro 19788
= 19764 220
imp 19790 3354
imp 132 19791
* 127 193
= 19793 221
= 127 5
imp 19794 19795
imp 12589 19796
all 19797
spec 226 17 2815
spec 19798 5 19799
spec 19792 1 19800
mp 117 19801 2815
mp 222 19802 2815
mp 37 2815 19803
intro 19804
mp 19762 19789 19805
intro 19806
dne 19807
intro 19808
gen 19809
gen 19810
gen 19811
mp 230 19761 19812
intro 19813
= 18463 0
= 127 128
= 1 2868
refl 2866
law 19818
subst 19817 2866 112 2872 19819
subst 19816 0 1 18781 19820
subst 9181 113 17 2815 19821
intro 19822
= 19039 0
= 7823 0
imp 19825 191
spec 218 64 2815
spec 19826 1 19827
+ 7736 5
= 19829 1
= 1 19181
mulS 1 5
law 19832
refl 18463
law 19834
subst 19831 18463 19039 19833 19835
subst 19830 18463 0 2815 19836
mp 19824 19828 19837
mp 191 19823 19838
intro 19839
+ 19781 18463
+ 19781 0
= 19841 19842
+ 1 19181
= 19844 17273
= 19181 0
imp 19845 19846
+ 1 19186
= 19848 13
= 19186 5
imp 19849 19850
all 19851
spec 46 18463 2815
spec 19852 0 19853
spec 19847 19781 19854
* 127 168
+ 19856 19181
= 19857 1
* 113 6
* 6003 168
= 19860 1
* 17 6
* 112 168
= 19863 1
+ 19856 0
= 1 19865
add0 19781
law 19867
refl 19842
law 19869
subst 19866 19842 19781 19868 19870
= 1 19856
refl 19781
law 19873
subst 19872 19781 19862 2815 19874
subst 19864 19781 19842 19871 19875
* 1 168
= 19860 19877
refl 19859
law 19879
subst 19878 113 17 2815 19880
subst 19861 19862 19842 19876 19881
+ 7024 112
+ 64 19883
+ 1 19884
= 1 19860
* 12599 5503
+ 5 127
* 19888 17224
= 19889 1
+ 1 64
+ 19891 19883
+ 17497 1
+ 5 7823
= 19893 19894
spec 22 64 14764
spec 19895 19883 19896
* 1 5503
* 112 5503
+ 19898 19899
* 5 17224
* 127 17224
+ 19901 19902
= 19903 1
+ 19891 19899
+ 17497 19902
= 19906 19893
= 19902 1
+ 112 7024
spec 2862 7024 2863
+ 15565 148
* 127 51
+ 19912 146
= 19913 1
+ 112 148
+ 127 146
= 19916 128
refl 19915
law 19918
subst 19917 148 7024 16067 19919
= 19913 17807
spec 53 112 2815
refl 19911
law 19923
subst 19921 15565 112 19922 19924
subst 19914 19915 19909 19920 19925
* 127 313
+ 19912 7539
= 19927 19928
spec 17575 51 17576
spec 19929 5 19930
subst 19908 19911 19909 19926 19931
subst 19908 19909 19883 19910 19932
refl 19905
law 19934
subst 19907 19899 19883 19933 19935
+ 1 19902
= 19903 19937
= 19901 1
+ 52 64
+ 4460 7736
+ 1 7736
= 19941 19942
refl 19940
law 19944
subst 19943 52 1 4463 19945
spec 14877 5 14878
subst 19939 19940 19891 19946 19947
refl 19900
law 19949
subst 19938 19898 19891 19948 19950
subst 19904 19905 19892 19936 19951
* 19888 1
+ 59 7539
= 19953 19954
spec 79 112 14888
spec 19955 5503 19956
subst 19890 19900 19892 19952 19957
subst 19890 19892 19885 19897 19958
* 12599 6
* 19888 168
= 19961 19953
refl 19960
law 19963
subst 19962 6 5503 17257 19964
spec 2862 1 2863
subst 19878 113 12599 19966 19880
subst 19861 19960 19887 19965 19967
subst 19861 19887 19885 19959 19968
subst 19886 19859 19885 19969 19880
+ 19883 19891
+ 7071 127
+ 19972 17497
= 19973 1
+ 64 112
+ 1 19975
+ 7024 19976
+ 7736 127
+ 5 19978
+ 7071 19979
= 19980 1
+ 7024 19975
+ 1 19982
+ 7071 19978
+ 5 19984
= 19985 8
+ 7071 7823
+ 7736 16683
= 19987 19988
spec 17699 64 17700
spec 19989 112 19990
refl 19983
law 19992
subst 19986 19982 19884 19991 19993
spec 17699 1 17700
spec 16685 19975 19995
subst 19981 19983 19885 19994 19996
+ 112 19891
+ 7024 19998
+ 127 17497
+ 7071 20000
= 20001 16683
= 20000 1
+ 112 64
+ 1 20004
+ 127 7736
+ 5 20006
= 20007 8
spec 2862 64 2863
refl 20005
law 20010
subst 20008 20004 19975 20009 20011
spec 15189 64 15190
subst 20003 20005 19976 20012 20013
refl 19999
law 20015
subst 20002 19998 19976 20014 20016
+ 19972 1
+ 7071 128
= 20018 20019
+ 7026 5
+ 20021 1
= 20022 17695
all 20023
spec 23 7024 2815
spec 20024 112 20025
spec 20020 19891 20026
subst 19974 19999 19977 20017 20027
subst 19974 19977 19885 19997 20028
+ 19883 18463
+ 19972 19181
= 20031 20018
= 19181 1
= 19181 59
subst 20034 6 5503 17257 19835
subst 20033 19898 19891 19948 20035
refl 20030
law 20037
subst 20032 18463 19891 20036 20038
= 19857 19844
= 19856 1
= 19856 7539
subst 20042 6 5503 17257 19874
subst 20041 19899 19883 19933 20043
refl 19841
law 20045
subst 20040 19781 19883 20044 20046
subst 19858 20030 19971 20039 20047
subst 19858 19971 19885 20029 20048
subst 19858 19885 19859 19970 20049
subst 19858 19859 19842 19882 20050
mp 19843 19855 20051
mp 19815 19840 20052
mp 3354 2815 20053
intro 20054
gen 20055
mp 116 2815 20056
intro 20057
dne 20058
intro 20059
intro 20060
gen 20061
gen 20062
gen 20063
mp 227 19814 20064
intro 20065
+ 5 193
= 20067 0
= 193 0
imp 20068 20069
imp 217 20070
all 20071
= 17273 0
imp 20073 1787
ind 217
mp 20074 20075 4128
= 9 0
nz 8
law 20078
s 18
= 20080 1
+ 17 6
= 1 20082
addS 5 1
law 20084
refl 20067
law 20086
subst 20083 20067 9 20085 20087
subst 20081 20067 0 2815 20088
mp 20077 20079 20089
intro 20090
dne 20091
intro 20092
intro 20093
gen 20094
mp 20072 20076 20095
gen 20096
mp 219 20066 20097
intro 20098
spec 11760 1 11761
mp 108 20100 2815
mp 187 20101 2815
mp 186 4150 20102
mp 204 20103 2815
mp 4133 4134 20104
intro 20105
dne 20106
intro 20107
intro 20108
gen 20109
gen 20110
mp 215 20099 20111
intro 20112
mp 192 18778 2815
spec 1303 1 2815
= 3471 1
= 1 133
refl 135
law 20118
subst 20117 135 17 2815 20119
subst 3381 17 135 20120 3383
= 3471 128
+ 51 12599
+ 112 193
+ 127 6
= 1 20125
= 20125 1
+ 112 313
+ 127 5503
= 20129 1
+ 51 113
+ 51 6003
= 20132 313
refl 20131
law 20134
subst 20133 113 12599 19966 20135
+ 127 313
+ 51 128
= 20137 20138
spec 15180 51 15181
spec 20139 1 20140
subst 20130 20131 20123 20136 20141
= 20125 128
refl 20124
law 20144
subst 20143 193 313 17287 20145
subst 20127 20128 20123 20142 20146
subst 20126 20124 20123 20147 20145
+ 2858 1
+ 2963 5
= 20150 1
+ 2963 1
= 20152 20138
spec 5507 112 5508
spec 20153 1 20154
subst 20151 20131 20123 20136 20155
= 3471 13
refl 740
law 20158
subst 20157 380 2858 2882 20159
subst 20116 20149 20123 20156 20160
subst 20116 20123 20124 20148 20161
subst 20122 193 5 18017 20162
subst 20116 135 17 20121 20163
mp 1264 20115 20164
intro 20165
mp 1305 2815 20166
intro 20167
gen 20168
mp 196 20114 20169
intro 20170
dne 20171
mp 1267 2815 20172
intro 20173
= 112 113
= 1 2866
refl 4199
law 20177
subst 20176 4199 17 17645 20178
subst 20175 0 1 18781 20179
subst 3061 25 5 2815 20180
mp 37 2815 20181
intro 20182
dne 20183
mp 1267 2815 20184
intro 20185
mp 192 20174 20186
intro 20187
dne 20188
mp 1267 2815 20189
intro 20190
gen 20191
mp 107 2815 20192
intro 20193
dne 20194
intro 20195
intro 20196
gen 20197
gen 20198
mp 211 20113 20199
intro 20200
= 8 168
imp 20202 89
all 20203
imp 20204 89
imp 238 20205
all 20206
imp 206 20207
all 20208
imp 97 89
imp 20210 19111
all 20211
ind 206
mp 97 2815 16307
intro 20214
dne 20215
intro 20216
gen 20217
mp 20212 20213 20218
= 25 380
imp 20220 89
all 20221
imp 20222 89
spec 175 1 2815
spec 174 17 20224
spec 19776 1 2815
= 637 6
imp 20227 89
all 20228
imp 20229 89
imp 710 20230
spec 175 17 2815
spec 20231 1 20232
mp 121 20233 2815
subst 3362 193 5 18017 20234
mp 1267 2815 20235
intro 20236
mp 369 20226 20237
mp 361 20225 20238
subst 19168 193 5 18017 20239
mp 20223 2815 20240
intro 20241
gen 20242
mp 196 20114 20243
intro 20244
dne 20245
mp 20205 2815 20246
intro 20247
spec 97 6 2815
subst 19095 0 1 18781 20249
mp 20205 2815 20250
intro 20251
mp 192 20248 20252
intro 20253
dne 20254
intro 20255
gen 20256
intro 20257
gen 20258
mp 20209 20219 20259
mp 207 20201 20260
intro 20261
imp 20069 89
= 6 193
imp 20264 89
all 20265
imp 20266 89
imp 20263 20267
imp 198 20268
all 20269
imp 1787 89
= 0 193
imp 20272 89
all 20273
imp 20274 89
imp 20271 20275
ind 198
mp 1787 2815 4127
intro 20278
dne 20279
intro 20280
mp 20276 20277 20281
= 193 193
spec 20265 1 2815
refl 193
law 20285
mp 20283 20284 20286
intro 20287
intro 20288
intro 20289
gen 20290
mp 20270 20282 20291
mp 199 20262 20292
intro 20293
spec 110 1 2815
spec 109 5 20295
subst 3639 5 1 2815 3910
mp 3913 20296 20297
mp 204 4151 20298
mp 4133 4134 20299
intro 20300
intro 20301
gen 20302
gen 20303
mp 190 20294 20304
intro 20305
nz 1
law 20307
= 20067 4197
+ 1 6
= 20310 17273
= 6 0
imp 20311 20312
+ 1 168
= 20314 13
= 168 5
imp 20315 20316
all 20317
spec 46 193 2815
spec 20318 0 20319
spec 20313 5 20320
= 20082 1
= 1 4199
refl 4197
law 20324
subst 20323 4197 5 4455 20325
subst 17223 5 4197 20326 2815
+ 17 5503
= 20328 1
+ 17 313
= 20330 17233
spec 15025 51 15026
spec 20331 1 20332
subst 20329 5505 17220 17231 20333
= 20082 25
subst 20335 193 313 17287 20087
subst 20322 16161 17220 20334 20336
subst 20322 17220 7 17262 20337
subst 20322 7 4197 20327 20338
mp 20309 20321 20339
mp 20069 20308 20340
mp 89 2815 20341
intro 20342
gen 20343
mp 179 2815 20344
intro 20345
dne 20346
intro 20347
gen 20348
mp 182 20306 20349
intro 20350
spec 19452 1 2815
+ 380 5
= 20353 193
= 1 135
refl 25
law 20356
subst 20355 25 5 2815 20357
subst 3639 5 25 20358 3910
= 20353 1
+ 51 42
s 25
s 135
= 1 20363
= 20363 1
+ 42 51
+ 5 112
+ 20367 51
= 20368 1
+ 1 17224
spec 16162 17 16164
+ 1 17242
+ 5 2855
= 20373 8
refl 20372
law 20375
subst 20374 17242 17224 17640 20376
+ 20367 1
= 20378 15023
spec 22 17 14764
spec 20379 51 20380
subst 20369 20372 20370 20377 20381
subst 20369 20370 20361 20371 20382
s 42
= 1 20368
+ 42 0
s 20386
+ 20367 0
s 20388
= 20389 193
add0 42
law 20391
refl 20387
law 20393
subst 20390 20386 42 20392 20394
addS 42 0
law 20396
subst 20369 20387 20384 20395 20397
refl 20366
law 20399
subst 20385 20366 20384 20398 20400
= 20363 193
spec 12600 1 12601
refl 20362
law 20404
subst 20402 25 42 20403 20405
subst 20365 20384 20366 20401 20406
subst 20365 20366 20361 20383 20407
subst 20364 20362 20361 20408 20405
+ 2858 5
= 20410 1
+ 51 135
= 20412 313
refl 17233
law 20414
subst 20413 25 42 20403 20415
= 20149 20131
spec 5507 17 5508
spec 20417 1 20418
subst 20411 17233 20361 20416 20419
= 20353 13
refl 169
law 20422
subst 20421 168 17224 17655 20423
subst 20360 17232 20361 20420 20424
subst 20360 20361 20362 20409 20425
subst 20354 25 5 20359 20426
mp 170 20352 20427
intro 20428
mp 19454 2815 20429
intro 20430
gen 20431
mp 107 2815 20432
intro 20433
dne 20434
intro 20435
gen 20436
gen 20437
mp 176 20351 20438
intro 20439
spec 130 1 2815
+ 113 5
= 20442 18
= 6004 113
= 6003 112
imp 20444 20445
= 12299 8
= 12298 5
imp 20447 20448
all 20449
spec 40 113 2815
spec 20450 17 20451
spec 20446 5 20452
+ 6003 17
= 20454 1
+ 1 20367
+ 133 5
= 1 20457
= 20457 1
+ 17 127
+ 20460 5
= 20461 1
+ 5 12599
spec 32 112 15041
+ 17 6003
= 20465 25
refl 15023
law 20467
subst 20466 113 12599 19966 20468
+ 20460 1
+ 17 128
= 20470 20471
spec 14723 112 14724
spec 20472 1 20473
subst 20462 15023 20463 20469 20474
subst 20462 20463 20456 20464 20475
= 20457 13
spec 2862 5 2863
refl 159
law 20479
subst 20477 135 20367 20478 20480
subst 20459 20378 20456 20476 20481
subst 20458 159 20456 20482 20480
+ 12599 5
+ 19888 17
= 20485 1
+ 1 135
+ 5 133
= 20488 8
refl 20487
law 20490
subst 20489 135 20367 20478 20491
+ 19888 1
= 20493 15188
spec 22 112 14764
spec 20494 5 20495
subst 20486 20487 20456 20492 20496
= 20454 42
refl 20442
law 20499
subst 20498 113 12599 19966 20500
subst 20455 20484 20456 20497 20501
subst 20455 20456 159 20483 20502
subst 20455 159 18 2815 20503
mp 20443 20453 20504
mp 114 20441 20505
intro 20506
mp 132 2815 20507
intro 20508
gen 20509
mp 162 2815 20510
intro 20511
dne 20512
intro 20513
gen 20514
gen 20515
gen 20516
mp 167 20440 20517
intro 20518
+ 7528 1
= 20520 146
imp 20521 89
all 20522
imp 20523 89
+ 7530 1
= 20525 7528
imp 20526 89
all 20527
imp 20528 89
+ 7024 7539
+ 7528 20530
= 20531 146
spec 20527 20530 2815
+ 7071 64
+ 7530 20534
= 20535 5951
= 1 14621
refl 553
law 20538
subst 20537 553 127 2815 20539
subst 9953 127 553 20540 10091
* 14621 5
+ 7071 20542
+ 7530 20543
* 14621 1
= 20544 20545
= 1 6003
refl 113
law 20548
subst 20547 113 17 2815 20549
subst 3381 17 113 20550 3383
= 20544 1
+ 7024 7026
+ 7589 20553
+ 64 20554
* 553 113
* 14621 6003
= 1 20557
= 20557 1
+ 5 446
* 20560 12599
+ 17 590
* 20562 19888
= 20563 1
+ 64 7024
+ 7589 7026
+ 20565 20566
+ 7736 7071
+ 7591 7043
+ 20568 20569
= 20570 1
+ 7024 20566
+ 64 20572
+ 7071 20569
+ 7736 20574
= 20575 7823
+ 7071 14695
+ 7591 16683
= 20577 20578
spec 17699 7589 17700
spec 20579 7026 20580
refl 20573
law 20582
subst 20576 20572 20554 20581 20583
+ 20568 1
= 20585 19988
spec 8748 7024 8749
spec 20586 20566 20587
subst 20571 20573 20555 20584 20588
* 5 12599
* 446 12599
+ 20590 20591
* 17 19888
* 590 19888
+ 20593 20594
= 20595 1
+ 20565 20591
+ 20568 20594
= 20598 20585
= 20594 1
+ 7598 7528
+ 7600 7530
= 20602 1
+ 7589 7528
+ 7591 7530
= 20605 14695
refl 20604
law 20607
subst 20606 7528 7026 7533 20608
+ 1 7530
= 20602 20610
refl 20601
law 20612
subst 20611 7598 7589 7604 20613
subst 20603 20604 20566 20609 20614
* 590 8
+ 7600 5895
= 20616 20617
spec 7679 1 7680
spec 20618 112 20619
subst 20600 20601 20566 20615 20620
refl 20597
law 20622
subst 20599 20591 20566 20621 20623
+ 1 20594
= 20595 20625
= 20593 1
+ 59 7024
+ 69 7071
= 20629 17519
refl 20628
law 20631
subst 20630 59 64 7837 20632
spec 72 112 8272
subst 20627 20628 20565 20633 20634
refl 20592
law 20636
subst 20626 20590 20565 20635 20637
subst 20596 20597 20567 20624 20638
* 20562 1
+ 70 5895
= 20640 20641
spec 7871 446 7872
spec 20642 12599 20643
subst 20564 20592 20567 20639 20644
subst 20564 20567 20555 20589 20645
* 20560 113
* 20562 6003
= 20648 20640
refl 20647
law 20650
subst 20649 113 12599 19966 20651
* 1 6003
= 20557 20653
spec 5608 5 5609
refl 20556
law 20656
subst 20654 553 20560 20655 20657
subst 20559 20647 20561 20652 20658
subst 20559 20561 20555 20646 20659
subst 20558 20556 20555 20660 20657
+ 7589 7024
+ 64 20662
+ 7026 20663
+ 7591 7071
+ 7736 20665
+ 7043 20666
= 20667 1
+ 7026 20662
+ 64 20669
+ 7043 20665
+ 7736 20671
= 20672 7823
= 20671 1
+ 7026 7024
+ 7589 20675
+ 7043 7071
+ 7591 20677
= 20678 14695
+ 7043 1
+ 1 7043
= 20680 20681
spec 15 7026 2815
spec 20682 7024 20683
refl 20676
law 20685
subst 20679 20675 20553 20684 20686
+ 7043 14695
+ 7591 20680
= 20688 20689
+ 7065 8
+ 7065 1
+ 5 20692
= 20691 20693
all 20694
spec 34 7026 2815
spec 20695 7589 20696
spec 20690 7024 20697
subst 20674 20676 20554 20687 20698
refl 20670
law 20700
subst 20673 20669 20554 20699 20701
+ 7043 7823
+ 7736 20680
= 20703 20704
spec 20695 64 20696
spec 20705 20662 20706
subst 20668 20670 20555 20702 20707
* 553 1
+ 7024 20709
+ 7026 20710
+ 7043 20543
= 20712 20680
= 20543 1
+ 64 7589
+ 7024 20715
+ 7736 7591
+ 7071 20717
= 20718 1
+ 7024 7589
+ 64 20720
+ 7071 7591
+ 7736 20722
= 20723 7823
spec 17520 7589 17521
refl 20721
law 20726
subst 20724 20720 20662 20725 20727
spec 19989 7589 19990
subst 20719 20721 20663 20728 20729
= 20543 16683
= 20542 1
* 20560 1
* 20562 5
= 20734 1
+ 59 7598
+ 69 7600
= 20737 1
+ 64 7598
+ 7736 7600
= 20740 7823
refl 20739
law 20742
subst 20741 7598 7589 7604 20743
= 20737 8286
refl 20736
law 20746
subst 20745 59 64 7837 20747
subst 20738 20739 20715 20744 20748
spec 20642 1 20643
subst 20735 20736 20715 20749 20750
= 20542 64
refl 20709
law 20753
subst 20752 553 20560 20655 20754
subst 20732 20733 20715 20751 20755
refl 20710
law 20757
subst 20731 20709 20715 20756 20758
subst 20714 20716 20663 20730 20759
refl 20711
law 20761
subst 20713 20710 20663 20760 20762
+ 1 20543
= 20544 20764
+ 7528 20710
refl 20766
law 20767
subst 20765 7528 7026 7533 20768
subst 20552 20711 20664 20763 20769
subst 20552 20664 20555 20708 20770
subst 20552 20555 20556 20661 20771
subst 20546 113 17 20551 20772
subst 20536 553 127 20541 20773
mp 20532 20533 20774
intro 20775
mp 20529 2815 20776
intro 20777
gen 20778
mp 116 2815 20779
intro 20780
dne 20781
mp 20524 2815 20782
intro 20783
gen 20784
mp 131 2815 20785
intro 20786
dne 20787
intro 20788
intro 20789
gen 20790
gen 20791
gen 20792
gen 20793
mp 158 20519 20794
intro 20795
+ 1177 1
= 20797 133
imp 20798 89
all 20799
imp 20800 89
+ 3178 1
= 20802 1177
imp 20803 89
all 20804
imp 20805 89
+ 1177 8
= 20807 133
spec 20804 8 2815
+ 3178 18
= 20810 12599
+ 14621 1
= 20810 20812
= 20810 1
+ 112 446
+ 5 20815
+ 1 20816
+ 553 113
+ 14621 6003
= 1 20819
= 20819 1
+ 20560 12599
+ 20562 19888
= 20823 1
+ 1 20815
+ 5 20825
spec 32 20815 15041
+ 446 12599
+ 5 20828
+ 590 19888
+ 17 20830
= 20831 25
= 20830 1
+ 1 1177
+ 5 3178
= 20835 8
spec 5608 112 5609
refl 20834
law 20838
subst 20836 1177 20815 20837 20839
+ 590 8
+ 5 1030
= 20841 20842
spec 5469 1 5470
spec 20843 112 20844
subst 20833 20834 20825 20840 20845
refl 20829
law 20847
subst 20832 20828 20825 20846 20848
+ 20562 1
+ 17 1030
= 20850 20851
spec 14723 446 14724
spec 20852 12599 20853
subst 20824 20829 20826 20849 20854
subst 20824 20826 20817 20827 20855
+ 20560 113
+ 20562 6003
= 20858 20850
refl 20857
law 20860
subst 20859 113 12599 19966 20861
+ 1 6003
= 20819 20863
refl 20818
law 20865
subst 20864 553 20560 20655 20866
subst 20821 20857 20822 20862 20867
subst 20821 20822 20817 20856 20868
subst 20820 20818 20817 20869 20866
+ 20815 13
+ 127 590
+ 20872 14773
= 20873 1
+ 1 20560
+ 112 20875
+ 5 20562
+ 127 20877
= 20878 1
+ 112 20560
+ 1 20880
+ 127 20562
+ 5 20882
= 20883 8
+ 127 25
= 20885 20471
spec 15180 5 15181
spec 20886 446 20887
refl 20881
law 20889
subst 20884 20880 20816 20888 20890
spec 15189 20560 15190
subst 20879 20881 20817 20891 20892
+ 446 13
+ 112 20894
+ 590 14773
+ 127 20896
= 20897 128
= 20896 1
+ 1 553
+ 5 14621
= 20901 8
refl 20900
law 20903
subst 20902 553 20560 20655 20904
spec 20843 5 20844
subst 20899 20900 20875 20905 20906
refl 20895
law 20908
subst 20898 20894 20875 20907 20909
+ 20872 1
+ 127 1030
= 20911 20912
+ 553 1
= 20914 15177
all 20915
spec 23 112 2815
spec 20916 446 20917
spec 20913 13 20918
subst 20874 20895 20876 20910 20919
subst 20874 20876 20817 20893 20920
+ 20815 8
+ 20872 18
= 20923 20911
refl 20922
law 20925
subst 20924 8 13 14983 20926
+ 1 18
= 20810 20928
refl 20807
law 20930
subst 20929 1177 20815 20837 20931
subst 20814 20922 20871 20927 20932
subst 20814 20871 20817 20921 20933
subst 20814 20817 20818 20870 20934
subst 20813 113 17 20551 20935
subst 20811 553 127 20541 20936
mp 20808 20809 20937
intro 20938
mp 20806 2815 20939
intro 20940
gen 20941
mp 116 2815 20942
intro 20943
dne 20944
mp 20801 2815 20945
intro 20946
gen 20947
mp 131 2815 20948
intro 20949
dne 20950
intro 20951
intro 20952
gen 20953
gen 20954
gen 20955
gen 20956
mp 145 20796 20957
intro 20958
= 6005 17
spec 19367 8 2815
+ 446 18
= 20962 1
= 20962 13
= 1 12298
subst 20965 6003 112 2815 12427
subst 3957 112 6003 20966 3959
+ 1 19888
+ 12298 5
= 1 20969
= 20969 1
+ 12596 5
= 20972 1
+ 5 2861
spec 32 127 15041
+ 17 553
= 20976 25
spec 2967 1 2968
refl 15188
law 20979
subst 20977 128 2861 20978 20980
+ 12596 1
+ 17 2133
= 20982 20983
spec 14723 127 14724
spec 20984 1 20985
subst 20973 15188 20974 20981 20986
subst 20973 20974 20968 20975 20987
= 20969 13
spec 2967 5 2968
refl 6004
law 20991
subst 20989 6003 19888 20990 20992
subst 20971 20493 20968 20988 20993
subst 20970 6004 20968 20994 20992
+ 127 13
+ 446 14773
= 20997 1
+ 5 12298
= 20999 8
refl 20863
law 21001
subst 21000 6003 19888 20990 21002
all 20843
spec 34 127 2815
spec 21004 1 21005
spec 15179 5 21006
subst 20998 20863 20968 21003 21007
= 20962 2133
refl 6005
law 21010
subst 21009 8 13 14983 21011
subst 20963 20996 20968 21008 21012
subst 20963 20968 6004 20995 21013
subst 20964 6003 112 20967 21014
subst 20963 113 17 20551 21015
mp 20960 20961 21016
intro 21017
mp 19369 2815 21018
intro 21019
gen 21020
mp 116 2815 21021
intro 21022
dne 21023
mp 14301 2815 21024
intro 21025
gen 21026
mp 116 2815 21027
intro 21028
dne 21029
intro 21030
intro 21031
gen 21032
gen 21033
gen 21034
mp 126 20959 21035
intro 21036
= 4197 1
spec 106 0 2815
= 4199 1
subst 21040 5 1 2815 4455
mp 21038 21039 21041
intro 21042
intro 21043
gen 21044
gen 21045
mp 111 21037 21046
intro 21047
= 17268 193
spec 100 51 2815
= 1 6
subst 21051 193 313 17287 20286
subst 17272 313 193 21052 17270
mp 21049 21050 21053
intro 21054
gen 21055
mp 103 21048 21056
intro 21057
spec 95 1 2815
spec 3 1 2815
mp 3 21059 21060
intro 21061
gen 21062
mp 98 21058 21063
intro 21064
= 17273 1
spec 90 0 2815
mp 21066 21067 17277
intro 21068
gen 21069
mp 93 21065 21070
intro 21071
* 69 193
* 17 221
= 21073 21074
imp 84 21075
all 21076
* 1 0
* 5 21078
= 1814 21079
ind 84
* 69 0
= 21082 1
* 5 0
* 17 0
= 21085 70
= 1 21084
mul0 1
law 21088
refl 21078
law 21090
subst 21087 21078 0 21089 21091
refl 21084
law 21093
subst 21086 0 21078 21092 21094
= 1 21085
mul0 5
law 21097
subst 21096 21084 0 21098 21094
subst 9128 21084 21079 21095 21099
mul0 59
law 21101
subst 21083 0 21079 21100 21102
mp 21080 21081 21103
* 430 6
= 21105 1
+ 82 69
* 430 5
+ 21108 430
= 21109 1
+ 83 69
+ 17940 430
= 21112 1
+ 59 5
* 17 21114
+ 69 17
* 112 21116
= 21117 335
= 1 19862
mulS 5 1
law 21120
refl 221
law 21122
subst 21119 221 21114 21121 21123
refl 21115
law 21125
subst 21118 21114 221 21124 21126
= 1 21117
+ 69 1
* 112 21129
+ 17940 335
= 21130 21131
spec 15579 59 15580
spec 21132 5 21133
subst 21128 21115 21111 21134 21126
subst 21113 21115 21074 21127 21135
= 21109 17029
refl 21107
law 21138
subst 21137 82 83 2815 21139
subst 21110 21111 21074 21136 21140
mulS 69 1
law 21142
subst 21106 21107 21074 21141 21143
intro 21144
gen 21145
mp 21077 21104 21146
gen 21147
gen 21148
mp 87 21072 21149
intro 21150
* 4531 5
= 21152 1
* 1 18
* 5 4531
= 21155 1
+ 7834 64
+ 7024 7736
= 21158 1
+ 70 64
+ 148 7736
+ 148 1
= 21161 21162
spec 66 1 2815
spec 65 5 21164
refl 21160
law 21166
subst 21163 64 59 21165 21167
= 21158 19942
spec 65 17 21164
refl 21157
law 21171
subst 21169 7834 70 21170 21172
subst 21159 21160 77 21168 21173
* 5 113
+ 7024 59
= 21175 21176
spec 73 17 14863
spec 21177 5 21178
subst 21156 21157 77 21174 21179
* 4531 1
* 1 4531
= 21181 21182
spec 66 18 2815
spec 21183 1 21184
subst 21153 21154 77 21180 21185
gen 21186
gen 21187
gen 21188
mp 81 21151 21189
intro 21190
* 17 20067
+ 69 220
= 21192 21193
imp 72 21194
all 21195
* 5 17273
+ 59 21084
= 21197 21198
ind 72
* 17 4197
= 21201 1
= 69 1
+ 59 0
+ 69 0
= 21205 21129
refl 21204
law 21207
subst 21206 0 21084 21099 21208
= 1 21205
add0 59
law 21211
subst 21210 21204 59 21212 21208
subst 21203 21204 21198 21209 21213
= 21201 70
refl 21197
law 21216
subst 21215 17273 1 17277 21217
subst 21202 59 21198 21214 21218
mp 21199 21200 21219
* 112 20082
= 21221 1
* 17 9
* 112 20080
= 21224 1
+ 68 17
* 112 18
+ 21227 112
= 21228 1
+ 71 17
+ 430 148
+ 21231 112
= 21232 1
+ 70 17
+ 69 21234
+ 148 112
+ 430 21236
+ 430 1
= 21237 21238
mulS 17 1
law 21240
subst 19782 220 21234 21241 19784
refl 21235
law 21243
subst 21239 21234 220 21242 21244
+ 21231 1
+ 430 21162
= 21246 21247
+ 9768 5
+ 21249 1
+ 9768 8
= 21250 21251
all 21252
spec 23 69 2815
spec 21253 70 21254
spec 21248 17 21255
subst 21233 21235 21193 21245 21256
= 21228 12599
refl 21226
law 21259
subst 21258 68 71 2815 21260
subst 21229 21230 21193 21257 21261
mulS 17 8
law 21263
subst 21225 21226 21193 21262 21264
= 21221 335
refl 21192
law 21267
subst 21266 20067 9 20085 21268
subst 21222 21223 21193 21265 21269
intro 21270
gen 21271
mp 21196 21220 21272
gen 21273
gen 21274
mp 75 21191 21275
intro 21276
= 221 18801
imp 65 21278
all 21279
= 21078 48
ind 65
= 21084 1
* 0 5
= 1 21284
spec 49 1 2815
refl 48
law 21287
subst 21285 48 0 21286 21288
subst 21283 0 48 21289 21089
mp 21281 21282 21290
= 19862 1
= 21116 1
+ 64 5
= 1 11776
spec 62 1 2815
spec 61 5 21296
refl 18801
law 21298
subst 21295 18801 21294 21297 21299
= 21116 42
refl 21114
law 21302
subst 21301 59 64 2815 21303
subst 21293 21294 18801 21300 21304
subst 21292 21114 18801 21305 21121
intro 21306
gen 21307
mp 21280 21291 21308
gen 21309
mp 67 21277 21310
intro 21311
* 6 193
+ 221 193
= 21313 21314
imp 61 21315
all 21316
+ 21078 0
= 18924 21318
ind 61
= 18928 1
+ 21084 0
= 1 21322
add0 21078
law 21324
refl 21318
law 21326
subst 21323 21318 21078 21325 21327
subst 9128 21078 21318 21328 21092
subst 21321 0 21318 21329 18932
mp 21319 21320 21330
* 168 6
= 21332 1
+ 278 168
= 21334 1
+ 60 6
+ 69 5
+ 21337 168
= 21338 1
+ 60 5
s 21340
+ 21337 17
s 21342
= 21343 1
+ 21114 1
s 21345
+ 21116 5
s 21347
= 21348 1
+ 21114 193
+ 21116 6
= 21351 20310
refl 21350
law 21353
subst 21352 21114 221 21124 21354
= 1 21351
addS 21114 1
law 21357
subst 21356 21350 21346 21358 21354
subst 21349 21350 21314 21355 21359
= 21343 193
+ 21337 1
+ 21129 5
= 21362 21363
+ 523 1
+ 21238 5
= 21365 21366
all 21367
spec 29 59 2815
spec 21368 1 21369
spec 21364 5 21370
refl 21341
law 21372
subst 21361 21340 21345 21371 21373
subst 21344 21346 21314 21360 21374
addS 60 5
law 21376
subst 21339 21341 21314 21375 21377
= 21334 20314
subst 21379 58 60 2815 19049
subst 21335 21336 21314 21378 21380
mulS 6 1
law 21382
subst 21333 19047 21314 21381 21383
intro 21384
gen 21385
mp 21317 21331 21386
gen 21387
mp 63 21312 21388
intro 21389
* 51 193
= 21391 193
imp 56 21392
all 21393
* 51 0
= 21395 0
ind 56
mul0 51
law 21398
mp 21396 21397 21399
* 51 6
= 21401 1
+ 55 51
+ 244 51
= 21404 1
+ 55 0
s 21406
+ 244 0
s 21408
= 21409 1
s 55
= 245 193
refl 21411
law 21413
subst 21412 55 1 2815 21414
= 21409 193
add0 55
law 21417
refl 21407
law 21419
subst 21416 21406 55 21418 21420
subst 21410 21411 193 21415 21421
addS 55 0
law 21423
subst 21405 21407 193 21422 21424
mulS 51 1
law 21426
subst 21402 21403 193 21425 21427
intro 21428
gen 21429
mp 21394 21400 21430
mp 57 21390 21431
intro 21432
= 4460 1
+ 21078 1
+ 21084 5
= 21436 1
= 21436 13
refl 21435
law 21439
subst 21438 21078 0 21089 21440
subst 21437 2 1 21060 21441
mulS 1 0
law 21443
subst 21434 21435 1 21442 21444
gen 21445
mp 54 21433 21446
intro 21447
* 0 193
= 21449 0
imp 49 21450
all 21451
* 0 0
= 21453 0
ind 49
mul0 0
law 21456
mp 21454 21455 21457
* 0 6
= 21459 1
+ 48 0
+ 21284 0
= 21462 1
add0 48
law 21464
subst 21463 48 0 2815 21465
mulS 0 1
law 21467
subst 21460 21461 0 21466 21468
intro 21469
gen 21470
mp 21452 21458 21471
mp 50 21448 21472
intro 21473
= 113 25
imp 21475 3354
= 128 8
imp 21477 19795
all 21478
spec 40 17 2815
spec 21479 5 21480
spec 21476 1 21481
= 135 1
= 20367 1
spec 14 5 17269
subst 21484 13 8 21485 2815
subst 21483 42 8 21486 20403
mp 36 21482 21487
intro 21488
gen 21489
gen 21490
gen 21491
mp 47 21474 21492
intro 21493
+ 17 193
= 21495 20067
imp 21496 37
imp 38 21497
all 21498
= 4197 17273
imp 21500 104
ind 38
subst 21040 17273 1 17277 2815
subst 3752 4197 1 21503 20326
intro 21504
mp 21501 21502 21505
= 20362 9
inj 25 8
law 21508
+ 112 6
= 21510 1
subst 21511 20067 9 20085 2815
= 1 21510
addS 17 1
law 21514
refl 21495
law 21516
subst 21513 21495 20362 21515 21517
subst 20365 21495 9 21512 21518
mp 21507 21509 21519
mp 36 2815 21520
intro 21521
intro 21522
gen 21523
mp 21499 21506 21524
gen 21525
gen 21526
mp 41 21494 21527
intro 21528
+ 112 18
= 21530 1
+ 4531 5
= 21532 1
+ 14773 1
+ 17 112
+ 21535 1
= 21536 15440
spec 14723 17 14724
spec 21537 1 21538
= 21532 13
spec 12600 5 12601
refl 19
law 21542
subst 21540 18 14773 21541 21543
subst 21533 21534 31 21539 21544
= 1 21532
+ 4531 1
= 21547 15439
spec 6007 5 6008
spec 21548 1 21549
subst 21546 19 20 21550 21543
subst 21531 19 31 21545 21551
gen 21552
gen 21553
gen 21554
mp 35 21529 21555
intro 21556
+ 17 13
+ 135 17
= 1 21559
spec 6007 1 6008
spec 14722 5 21561
refl 26
law 21563
subst 21560 26 21558 21562 21564
= 21530 113
refl 20
law 21567
subst 21566 8 13 14983 21568
subst 21531 21558 26 21565 21569
subst 21533 20 26 21570 21550
gen 21571
gen 21572
gen 21573
mp 30 21557 21574
intro 21575
+ 18 193
+ 17 20067
= 21577 21578
imp 21 21579
all 21580
+ 8 0
+ 5 17273
= 21582 21583
ind 21
+ 18 0
= 21586 1
= 18 25
= 1 4197
refl 17273
law 21590
subst 21589 17273 1 17277 21591
subst 21588 1 17273 21592 3973
add0 8
law 21594
subst 21587 8 21583 21593 21595
mp 21584 21585 21596
+ 4531 6
= 21598 1
s 19
s 21532
= 21601 1
s 20
s 21530
= 21604 1
+ 17 9
+ 112 20080
= 21607 113
refl 21606
law 21609
subst 21608 9 20067 20088 21610
= 1 21607
addS 17 8
law 21613
subst 21612 21606 21603 21614 21610
subst 21605 21606 21578 21611 21615
= 21601 193
refl 21600
law 21618
subst 21617 19 20 2815 21619
subst 21602 21603 21578 21616 21620
addS 18 1
law 21622
subst 21599 21600 21578 21621 21623
intro 21624
gen 21625
mp 21581 21597 21626
gen 21627
gen 21628
mp 24 21576 21629
intro 21630
= 20067 17215
imp 14 21632
all 21633
= 17273 2
ind 14
+ 0 5
= 1 21637
refl 2
law 21639
subst 21638 2 1 21060 21640
subst 21038 1 2 21641 17277
mp 21635 21636 21642
s 13
= 1 17218
spec 11 1 2815
spec 10 5 21646
subst 21645 17215 21644 21647 17289
= 20080 193
refl 9
law 21650
subst 21649 8 13 2815 21651
subst 20081 21644 17215 21648 21652
subst 20322 9 17215 21653 20085
intro 21654
gen 21655
mp 21634 21643 21656
gen 21657
mp 16 21631 21658
intro 21659
+ 6 193
s 20067
= 21661 21662
imp 10 21663
all 21664
+ 193 0
= 21666 17274
ind 10
+ 6 0
= 21669 1
subst 20264 1 17273 21592 20286
add0 193
law 21672
subst 21670 193 17274 21671 21673
mp 21667 21668 21674
+ 168 6
= 21676 1
s 7
s 17221
= 21679 1
s 9
s 20080
= 21682 193
refl 21681
law 21684
subst 21683 9 20067 20088 21685
= 21679 193
refl 21678
law 21688
subst 21687 7 9 2815 21689
subst 21680 21681 21662 21686 21690
addS 6 1
law 21692
subst 21677 21678 21662 21691 21693
intro 21694
gen 21695
mp 21665 21675 21696
gen 21697
mp 12 21660 21698
intro 21699
+ 0 193
= 21701 193
imp 3 21702
all 21703
+ 0 0
= 21705 0
ind 3
mp 21706 21707 4065
+ 0 6
= 21709 1
s 2
s 21637
= 21712 193
refl 21711
law 21714
subst 21713 2 1 2815 21715
addS 0 1
law 21717
subst 21710 21711 193 21716 21718
intro 21719
gen 21720
mp 21704 21708 21721
mp 4 21700 21722"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, ((((Nat.succ (n0 + (Nat.succ 0))) + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n2 = 0)) → ((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = (n0 + (Nat.succ 0))) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n1 + (Nat.succ 0)) + n5) = (n0 + (Nat.succ 0))) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n2) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = (n1 + (Nat.succ 0))) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((n1 + (Nat.succ 0)) + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (n1 + (Nat.succ 0))) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = (n3 + n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, (((Nat.succ (n0 + (Nat.succ 0))) + n5) = (n1 + (Nat.succ 0)))) → (n2 = 0)) ∧ ((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = (n0 + (Nat.succ 0)))) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 + (Nat.succ 0)) + n5) = (n0 + (Nat.succ 0))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n0 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n1 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n2) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = (n1 + (Nat.succ 0)))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((n1 + (Nat.succ 0)) + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((n1 + (Nat.succ 0)) + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = (n1 + (Nat.succ 0)))) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ (n1 + (Nat.succ 0))) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n2 = (n3 + n4)))))))))) :=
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
