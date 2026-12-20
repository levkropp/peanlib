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
v n4
+ 9 1
v n5
= 10 11
imp 12 5
all 13
imp 14 5
v n3
+ 16 3
= 17 9
imp 15 18
+ 11 1
= 20 9
imp 21 5
all 22
imp 23 5
z
= 3 25
imp 24 26
imp 27 5
imp 19 28
imp 29 5
s 11
+ 31 1
= 32 16
imp 33 5
all 34
imp 35 5
= 0 25
imp 36 37
+ 16 1
= 39 11
imp 40 5
all 41
imp 42 5
v n6
+ 44 16
v n8
= 45 46
s 25
s 48
+ 49 1
* 48 0
s 51
= 50 52
imp 53 5
all 54
imp 55 5
* 1 52
+ 57 48
= 3 58
imp 59 5
all 60
imp 61 5
imp 62 5
imp 56 63
imp 64 5
s 3
+ 66 1
v n13
= 67 68
imp 69 5
all 70
imp 71 5
s 0
+ 73 1
* 66 16
s 75
= 74 76
imp 77 5
all 78
imp 79 5
* 1 76
+ 81 0
= 9 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 80 87
imp 88 5
* 66 0
s 90
+ 91 1
s 66
* 93 16
s 94
= 92 95
imp 96 5
all 97
imp 98 5
* 1 95
+ 100 90
= 9 101
imp 102 5
all 103
imp 104 5
imp 105 5
imp 99 106
imp 107 5
imp 89 108
imp 72 109
all 110
all 111
v n11
s 113
* 114 0
s 115
= 32 116
imp 117 5
all 118
imp 119 5
* 1 116
+ 121 11
= 3 122
imp 123 5
all 124
imp 125 5
imp 126 5
imp 120 127
imp 128 5
imp 129 5
imp 112 130
imp 131 5
imp 132 5
imp 65 133
imp 134 5
imp 135 5
all 136
imp 137 5
imp 138 5
all 139
imp 140 5
= 67 113
imp 142 5
all 143
imp 144 5
imp 145 109
all 146
all 147
s 9
+ 149 1
v n9
s 151
* 152 0
s 153
= 150 154
imp 155 5
all 156
imp 157 5
* 1 154
+ 159 9
= 3 160
imp 161 5
all 162
imp 163 5
imp 164 5
imp 158 165
imp 166 5
imp 167 5
imp 148 168
imp 169 5
imp 170 5
imp 65 171
imp 172 5
imp 173 5
all 174
imp 175 5
imp 176 5
all 177
imp 178 5
= 67 46
imp 180 5
all 181
imp 182 5
imp 183 109
all 184
all 185
s 16
+ 187 1
s 44
* 189 0
s 190
= 188 191
imp 192 5
all 193
imp 194 5
* 1 191
+ 196 16
= 3 197
imp 198 5
all 199
imp 200 5
imp 201 5
imp 195 202
imp 203 5
imp 204 5
imp 186 205
imp 206 5
imp 207 5
imp 65 208
imp 209 5
imp 210 5
all 211
imp 212 5
imp 213 5
all 214
imp 215 5
* 0 1
* 217 11
= 218 3
imp 219 5
imp 216 220
imp 221 5
imp 222 5
imp 179 223
imp 224 5
imp 225 5
imp 141 226
imp 227 5
imp 228 5
imp 47 229
imp 230 5
imp 231 5
all 232
imp 233 5
imp 234 5
all 235
imp 236 5
imp 237 5
all 238
imp 239 5
imp 240 5
all 241
imp 242 5
imp 43 243
imp 244 5
imp 38 245
imp 246 5
= 32 9
imp 248 5
all 249
imp 250 5
= 1 25
imp 251 252
v n7
+ 254 16
= 255 46
v n12
= 67 257
imp 258 5
all 259
imp 260 5
imp 261 109
all 262
all 263
v n10
s 265
* 266 0
s 267
= 150 268
imp 269 5
all 270
imp 271 5
* 1 268
+ 273 9
= 3 274
imp 275 5
all 276
imp 277 5
imp 278 5
imp 272 279
imp 280 5
imp 281 5
imp 264 282
imp 283 5
imp 284 5
imp 65 285
imp 286 5
imp 287 5
all 288
imp 289 5
imp 290 5
all 291
imp 292 5
* 217 9
= 294 3
imp 295 5
imp 216 296
imp 297 5
imp 298 5
imp 293 299
imp 300 5
imp 301 5
imp 141 302
imp 303 5
imp 304 5
imp 256 305
imp 306 5
imp 307 5
all 308
imp 309 5
imp 310 5
all 311
imp 312 5
imp 313 5
all 314
imp 315 5
imp 316 5
all 317
imp 318 5
imp 15 319
imp 320 5
imp 253 321
imp 322 5
= 0 1
imp 323 324
imp 247 325
imp 30 326
all 327
all 328
all 329
imp 8 330
all 331
all 332"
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
= 1 5
= 1046 112
imp 1485 89
all 1486
imp 1487 89
imp 1488 1306
= 113 446
imp 1490 89
all 1491
imp 1492 89
= 1312 765
= 169 1047
imp 1495 89
all 1496
imp 1497 89
imp 1498 297
all 1499
all 1500
s 1179
* 1502 5
s 1503
= 1046 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 446
= 17 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 89
imp 1501 1518
imp 1519 89
imp 1520 89
imp 258 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
imp 1529 1381
imp 1530 89
imp 1531 89
imp 1494 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1493 1546
imp 1547 89
imp 1489 1548
imp 1549 89
imp 1488 191
imp 1529 1406
imp 1552 89
imp 1553 89
imp 1494 1554
imp 1555 89
imp 1556 89
all 1557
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
imp 1493 1568
imp 1569 89
imp 1551 1570
imp 1571 89
+ 848 1
= 1573 127
imp 1574 89
all 1575
imp 1576 89
imp 1577 1306
= 128 590
imp 1579 89
all 1580
imp 1581 89
+ 597 112
= 1583 798
= 1046 1087
imp 1585 89
all 1586
imp 1587 89
+ 1092 446
= 17 1589
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
imp 1588 1594
imp 1595 89
imp 1596 89
imp 1083 1597
imp 1598 89
imp 1599 89
imp 258 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
= 637 1323
imp 1609 89
all 1610
imp 1611 89
+ 1328 127
= 17 1613
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1612 1618
imp 1619 89
imp 1620 89
imp 1320 1621
imp 1622 89
imp 1623 89
imp 258 1624
imp 1625 89
imp 1626 89
all 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 1378
imp 1633 89
imp 1634 89
imp 1608 1635
imp 1636 89
imp 1637 89
imp 1584 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1582 1652
imp 1653 89
imp 1578 1654
imp 1655 89
imp 1577 191
imp 1632 1272
imp 1658 89
imp 1659 89
imp 1608 1660
imp 1661 89
imp 1662 89
imp 1584 1663
imp 1664 89
imp 1665 89
all 1666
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
imp 1582 1677
imp 1678 89
imp 1657 1679
imp 1680 89
imp 1681 104
imp 1656 1682
= 1023 446
imp 1684 89
all 1685
imp 1686 89
imp 1687 1306
+ 446 1
= 1689 597
imp 1690 89
all 1691
imp 1692 89
+ 765 112
= 1694 1036
= 637 1504
imp 1696 89
all 1697
imp 1698 89
+ 1509 127
= 17 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1699 1705
imp 1706 89
imp 1707 89
imp 1501 1708
imp 1709 89
imp 1710 89
imp 258 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 1378
imp 1720 89
imp 1721 89
imp 1075 1722
imp 1723 89
imp 1724 89
imp 1695 1725
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
all 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1693 1739
imp 1740 89
imp 1688 1741
imp 1742 89
imp 1687 191
imp 1719 1272
imp 1745 89
imp 1746 89
imp 1075 1747
imp 1748 89
imp 1749 89
imp 1695 1750
imp 1751 89
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1693 1764
imp 1765 89
imp 1744 1766
imp 1767 89
imp 1768 104
imp 1743 1769
all 1770
+ 1222 1
= 1772 112
imp 1773 89
all 1774
imp 1775 89
imp 1776 1306
= 113 765
imp 1778 89
all 1779
imp 1780 89
= 1312 1179
v n16
= 169 1783
imp 1784 89
all 1785
imp 1786 89
imp 1787 297
all 1788
all 1789
s 1076
* 1791 5
s 1792
= 1046 1793
imp 1794 89
all 1795
imp 1796 89
* 1 1793
+ 1798 446
= 17 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1797 1804
imp 1805 89
imp 1806 89
imp 1790 1807
imp 1808 89
imp 1809 89
imp 258 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 1381
imp 1819 89
imp 1820 89
imp 1782 1821
imp 1822 89
imp 1823 89
all 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
imp 1781 1835
imp 1836 89
imp 1777 1837
imp 1838 89
imp 1776 191
imp 1818 1406
imp 1841 89
imp 1842 89
imp 1782 1843
imp 1844 89
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
all 1855
imp 1856 89
imp 1781 1857
imp 1858 89
imp 1840 1859
imp 1860 89
imp 1861 104
imp 1839 1862
all 1863
all 1864
hyp
spec 1432 127 1866
spec 1865 17 1867
spec 1771 1 1868
spec 1683 5 1869
= 1046 127
imp 1871 89
all 1872
imp 1873 89
imp 1874 191
= 128 446
imp 1876 89
all 1877
imp 1878 89
= 1583 765
imp 1529 1660
imp 1881 89
imp 1882 89
imp 1880 1883
imp 1884 89
imp 1885 89
all 1886
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1879 1897
imp 1898 89
imp 1875 1899
imp 1900 89
+ 112 17
= 1902 127
+ 127 112
= 1904 446
= 1573 446
imp 1906 89
all 1907
imp 1908 89
imp 1909 191
= 1689 590
imp 1911 89
all 1912
imp 1913 89
= 1694 798
imp 1608 1747
imp 1916 89
imp 1917 89
imp 1915 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1914 1932
imp 1933 89
imp 1910 1934
imp 1935 89
imp 1936 1681
imp 1905 1937
= 553 590
imp 1027 191
imp 1112 1272
imp 1941 89
imp 1942 89
imp 1075 1943
imp 1944 89
imp 1945 89
imp 1037 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1034 1960
imp 1961 89
imp 1940 1962
imp 1963 89
= 1023 17
imp 1965 89
all 1966
imp 1967 89
imp 1968 191
= 25 597
imp 1970 89
all 1971
imp 1972 89
= 1177 1036
imp 1075 1275
imp 1975 89
imp 1976 89
imp 1974 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1973 1991
imp 1992 89
imp 1969 1993
imp 1994 89
imp 1964 1995
imp 1939 1996
all 1997
= 18 597
= 1772 17
imp 2000 89
all 2001
imp 2002 89
imp 2003 191
= 25 765
imp 2005 89
all 2006
imp 2007 89
= 1177 1179
imp 1818 1275
imp 2010 89
imp 2011 89
imp 2009 2012
imp 2013 89
imp 2014 89
all 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2008 2026
imp 2027 89
imp 2004 2028
imp 2029 89
imp 1861 2030
imp 1999 2031
all 2032
all 2033
spec 1482 127 1866
spec 2034 112 2035
spec 1998 17 2036
spec 1938 1 2037
imp 1879 1903
= 1689 127
imp 2040 89
all 2041
imp 2042 89
= 17 0
imp 2043 2044
imp 2045 89
imp 2039 2046
mp 2039 1866 1866
intro 2048
intro 2049
mp 2047 1866 2050
intro 2051
dne 2052
mp 1879 2053 1866
mp 1903 2038 2054
mp 1901 2055 1866
mp 1572 1870 2056
mp 1550 2057 1866
refl 1
law 2059
subst 1484 1 5 2058 2060
intro 2061
intro 2062
intro 2063
gen 2064
gen 2065
gen 2066
intro 2067
gen 2068
gen 2069
intro 2070
= 169 798
imp 2072 89
all 2073
imp 2074 89
imp 2075 297
all 2076
all 2077
* 1022 5
s 2079
= 740 2080
imp 2081 89
all 2082
imp 2083 89
* 1 2080
+ 2085 112
= 17 2086
imp 2087 89
all 2088
imp 2089 89
imp 2090 89
imp 2084 2091
imp 2092 89
imp 2093 89
imp 2078 2094
imp 2095 89
imp 2096 89
imp 258 2097
imp 2098 89
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
all 2103
imp 2104 89
imp 2105 89
all 2106
spec 892 112 1866
imp 1577 2044
* 59 590
= 2110 17
imp 2111 89
imp 1146 2112
imp 2113 89
imp 2114 89
imp 1632 2115
imp 2116 89
imp 2117 89
imp 1608 2118
imp 2119 89
imp 2120 89
imp 1584 2121
imp 2122 89
imp 2123 89
all 2124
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
imp 1582 2135
imp 2136 89
imp 2109 2137
imp 2138 89
= 112 0
imp 1687 2140
* 59 597
= 2142 17
imp 2143 89
imp 1146 2144
imp 2145 89
imp 2146 89
imp 1719 2147
imp 2148 89
imp 2149 89
imp 1075 2150
imp 2151 89
imp 2152 89
imp 1695 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 1693 2167
imp 2168 89
imp 2141 2169
imp 2170 89
* 64 112
= 2172 17
+ 127 446
= 2174 590
+ 446 590
= 2176 597
= 1573 1323
imp 2178 89
all 2179
imp 2180 89
+ 1328 590
= 17 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 2189 89
imp 1320 2190
imp 2191 89
imp 2192 89
imp 258 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
= 740 1189
imp 2202 89
all 2203
imp 2204 89
+ 1194 112
= 17 2206
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
imp 2205 2211
imp 2212 89
imp 2213 89
imp 1186 2214
imp 2215 89
imp 2216 89
imp 258 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
= 1250 112
= 1772 590
imp 2227 89
all 2228
imp 2229 89
imp 2230 1028
= 1030 765
imp 2232 89
all 2233
imp 2234 89
= 1035 1179
imp 1818 1155
imp 2237 89
imp 2238 89
imp 2236 2239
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
imp 2235 2253
imp 2254 89
imp 2231 2255
imp 2256 89
imp 2226 2257
imp 2225 2258
imp 1249 2259
imp 2201 2260
imp 2177 2261
+ 590 597
= 2263 765
= 1023 1504
imp 2265 89
all 2266
imp 2267 89
+ 1509 597
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2268 2274
imp 2275 89
imp 2276 89
imp 1501 2277
imp 2278 89
imp 2279 89
imp 258 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
= 740 1323
imp 2289 89
all 2290
imp 2291 89
+ 1328 112
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2292 2298
imp 2299 89
imp 2300 89
imp 1320 2301
imp 2302 89
imp 2303 89
imp 258 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
= 1373 127
+ 1187 1
= 2314 597
imp 2315 89
all 2316
imp 2317 89
= 446 0
imp 2318 2319
+ 597 1
= 2321 798
imp 2322 89
all 2323
imp 2324 89
+ 1036 112
= 2326 1084
v n17
= 169 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 297
all 2333
all 2334
s 1038
* 2336 5
s 2337
= 1046 2338
imp 2339 89
all 2340
imp 2341 89
* 1 2338
+ 2343 446
= 17 2344
imp 2345 89
all 2346
imp 2347 89
imp 2348 89
imp 2342 2349
imp 2350 89
imp 2351 89
imp 2335 2352
imp 2353 89
imp 2354 89
imp 258 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
= 637 1050
imp 2364 89
all 2365
imp 2366 89
+ 1055 127
= 17 2368
imp 2369 89
all 2370
imp 2371 89
imp 2372 89
imp 2367 2373
imp 2374 89
imp 2375 89
imp 1045 2376
imp 2377 89
imp 2378 89
imp 258 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
* 59 798
= 2388 17
imp 2389 89
imp 1146 2390
imp 2391 89
imp 2392 89
imp 2387 2393
imp 2394 89
imp 2395 89
imp 2363 2396
imp 2397 89
imp 2398 89
imp 2327 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 2407 89
all 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2325 2413
imp 2414 89
imp 2320 2415
imp 2416 89
imp 2313 2417
imp 2312 2418
imp 1372 2419
imp 2288 2420
imp 2264 2421
all 2422
+ 597 765
= 2424 798
= 740 1504
imp 2426 89
all 2427
imp 2428 89
+ 1509 112
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 1501 2438
imp 2439 89
imp 2440 89
imp 258 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
+ 1321 1
= 2450 765
imp 2451 89
all 2452
imp 2453 89
= 590 0
imp 2454 2455
+ 765 1
= 2457 1036
imp 2458 89
all 2459
imp 2460 89
+ 1179 112
= 2462 1047
v n18
= 169 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 297
all 2469
all 2470
s 1783
* 2472 5
s 2473
= 1046 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 446
= 17 2480
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
imp 2478 2485
imp 2486 89
imp 2487 89
imp 2471 2488
imp 2489 89
imp 2490 89
imp 258 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
= 637 1793
imp 2500 89
all 2501
imp 2502 89
+ 1798 127
= 17 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 2511 89
imp 1790 2512
imp 2513 89
imp 2514 89
imp 258 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
* 59 1036
= 2524 17
imp 2525 89
imp 1146 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2499 2532
imp 2533 89
imp 2534 89
imp 2463 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2461 2549
imp 2550 89
imp 2456 2551
imp 2552 89
imp 2111 2553
imp 2449 2554
imp 1632 2555
imp 1608 2556
imp 2425 2557
all 2558
all 2559
+ 1502 1
= 2561 798
imp 2562 89
all 2563
imp 2564 89
= 597 0
imp 2565 2566
+ 798 1
= 2568 1179
imp 2569 89
all 2570
imp 2571 89
+ 1084 112
= 2573 1076
v n19
= 169 2575
imp 2576 89
all 2577
imp 2578 89
imp 2579 297
all 2580
all 2581
s 2328
* 2583 5
s 2584
= 1046 2585
imp 2586 89
all 2587
imp 2588 89
* 1 2585
+ 2590 446
= 17 2591
imp 2592 89
all 2593
imp 2594 89
imp 2595 89
imp 2589 2596
imp 2597 89
imp 2598 89
imp 2582 2599
imp 2600 89
imp 2601 89
imp 258 2602
imp 2603 89
imp 2604 89
all 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
= 637 2338
imp 2611 89
all 2612
imp 2613 89
+ 2343 127
= 17 2615
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
imp 2614 2620
imp 2621 89
imp 2622 89
imp 2335 2623
imp 2624 89
imp 2625 89
imp 258 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
* 59 1179
= 2635 17
imp 2636 89
imp 1146 2637
imp 2638 89
imp 2639 89
imp 2634 2640
imp 2641 89
imp 2642 89
imp 2610 2643
imp 2644 89
imp 2645 89
imp 2574 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2651 89
all 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2572 2660
imp 2661 89
imp 2567 2662
imp 2663 89
imp 2143 2664
imp 1146 2665
imp 1719 2666
imp 1075 2667
imp 1695 2668
all 2669
all 2670
all 2671
+ 1085 1
= 2673 1036
imp 2674 89
all 2675
imp 2676 89
imp 2677 1028
+ 1036 1
= 2679 1084
imp 2680 89
all 2681
imp 2682 89
+ 1047 112
= 2684 1038
v n20
= 169 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 297
all 2691
all 2692
s 2464
* 2694 5
s 2695
= 1046 2696
imp 2697 89
all 2698
imp 2699 89
* 1 2696
+ 2701 446
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2700 2707
imp 2708 89
imp 2709 89
imp 2693 2710
imp 2711 89
imp 2712 89
imp 258 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
= 637 2474
imp 2722 89
all 2723
imp 2724 89
+ 2479 127
= 17 2726
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
imp 2725 2731
imp 2732 89
imp 2733 89
imp 2471 2734
imp 2735 89
imp 2736 89
imp 258 2737
imp 2738 89
imp 2739 89
all 2740
imp 2741 89
imp 2742 89
all 2743
imp 2744 89
imp 2745 1152
imp 2746 89
imp 2747 89
imp 2721 2748
imp 2749 89
imp 2750 89
imp 2685 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2683 2765
imp 2766 89
imp 2678 2767
imp 2768 89
imp 1251 2769
imp 1146 2770
imp 1112 2771
imp 1818 2772
imp 2236 2773
all 2774
all 2775
all 2776
all 2777
= 1177 1084
+ 1048 1
= 2780 590
imp 2781 89
all 2782
imp 2783 89
imp 2784 1028
= 1030 1047
imp 2786 89
all 2787
imp 2788 89
= 1035 1783
v n21
= 169 2791
imp 2792 89
all 2793
imp 2794 89
imp 2795 297
all 2796
all 2797
s 2575
* 2799 5
s 2800
= 1046 2801
imp 2802 89
all 2803
imp 2804 89
* 1 2801
+ 2806 446
= 17 2807
imp 2808 89
all 2809
imp 2810 89
imp 2811 89
imp 2805 2812
imp 2813 89
imp 2814 89
imp 2798 2815
imp 2816 89
imp 2817 89
imp 258 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 2823 89
all 2824
imp 2825 89
imp 2826 1155
imp 2827 89
imp 2828 89
imp 2790 2829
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
imp 2789 2843
imp 2844 89
imp 2785 2845
imp 2846 89
imp 1251 2847
imp 1146 2848
imp 1249 2849
imp 2363 2850
imp 2779 2851
all 2852
all 2853
all 2854
all 2855
all 2856
spec 1444 590 1866
spec 2857 127 2858
spec 2778 112 2859
spec 2672 446 2860
spec 2560 17 2861
spec 2423 1 2862
spec 2262 5 2863
= 2176 1
+ 446 127
+ 590 446
= 1 2867
+ 1 590
= 1030 2869
spec 15 446 1866
spec 2870 127 2871
refl 2866
law 2873
subst 2868 2866 2174 2872 2874
subst 2865 2866 590 1866 2875
mp 2175 2864 2876
mp 1214 2877 1866
mp 2105 2878 1866
mp 1249 2879 1866
* 5 17
* 2881 127
= 2882 1
* 59 112
= 2866 590
imp 1027 2140
imp 1112 2147
imp 2887 89
imp 2888 89
imp 1075 2889
imp 2890 89
imp 2891 89
imp 1037 2892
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
imp 1034 2906
imp 2907 89
imp 2886 2908
imp 2909 89
= 1772 597
imp 2911 89
all 2912
imp 2913 89
imp 2914 1028
= 2321 765
imp 2916 89
all 2917
imp 2918 89
= 2326 1179
imp 2387 1152
imp 2921 89
imp 2922 89
imp 1818 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2919 2940
imp 2941 89
imp 2915 2942
imp 2943 89
= 2867 597
= 740 1224
imp 2946 89
all 2947
imp 2948 89
+ 1229 112
= 17 2950
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
imp 2949 2955
imp 2956 89
imp 2957 89
imp 1221 2958
imp 2959 89
imp 2960 89
imp 258 2961
imp 2962 89
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
all 2967
imp 2968 89
* 70 127
= 2970 112
imp 2969 2971
imp 1214 2972
imp 2201 2973
imp 2945 2974
imp 2944 2975
= 2314 765
imp 2977 89
all 2978
imp 2979 89
imp 2980 2319
= 2457 798
imp 2982 89
all 2983
imp 2984 89
= 2462 1084
imp 2523 2393
imp 2987 89
imp 2988 89
imp 2363 2989
imp 2990 89
imp 2991 89
imp 2986 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
imp 2985 3006
imp 3007 89
imp 2981 3008
imp 3009 89
+ 597 590
= 3011 765
imp 2225 2313
imp 1632 3013
imp 2288 3014
imp 3012 3015
imp 3010 3016
all 3017
= 2450 798
imp 3019 89
all 3020
imp 3021 89
imp 3022 2455
= 2568 1036
imp 3024 89
all 3025
imp 3026 89
= 2573 1047
imp 2634 2529
imp 3029 89
imp 3030 89
imp 2499 3031
imp 3032 89
imp 3033 89
imp 3028 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
all 3046
imp 3047 89
imp 3027 3048
imp 3049 89
imp 3023 3050
imp 3051 89
+ 765 597
= 3053 798
imp 2312 2111
imp 1719 3055
imp 1608 3056
imp 3054 3057
imp 3052 3058
all 3059
all 3060
= 2561 1036
imp 3062 89
all 3063
imp 3064 89
imp 3065 2566
= 2679 1179
imp 3067 89
all 3068
imp 3069 89
= 2684 1076
imp 2745 2640
imp 3072 89
imp 3073 89
imp 2610 3074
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
imp 1146 2143
imp 1112 3096
imp 1075 3097
imp 1037 3098
imp 3095 3099
all 3100
all 3101
all 3102
= 2673 1179
imp 3104 89
all 3105
imp 3106 89
imp 3107 1028
+ 1179 1
= 3109 1084
imp 3110 89
all 3111
imp 3112 89
+ 1076 112
= 3114 1038
= 637 2585
imp 3116 89
all 3117
imp 3118 89
+ 2590 127
= 17 3120
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
imp 3119 3125
imp 3126 89
imp 3127 89
imp 2582 3128
imp 3129 89
imp 3130 89
imp 258 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3136 89
all 3137
imp 3138 89
imp 3139 1152
imp 3140 89
imp 3141 89
imp 2721 3142
imp 3143 89
imp 3144 89
imp 3115 3145
imp 3146 89
imp 3147 89
all 3148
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
imp 3113 3159
imp 3160 89
imp 3108 3161
imp 3162 89
imp 2387 1252
imp 1818 3164
imp 2920 3165
imp 3163 3166
all 3167
all 3168
all 3169
all 3170
imp 2363 1253
imp 2779 3172
imp 2847 3173
all 3174
all 3175
all 3176
all 3177
all 3178
spec 1262 590 1866
spec 3179 446 3180
spec 3171 112 3181
spec 3103 127 3182
spec 3061 17 3183
spec 3018 5 3184
spec 2976 1 3185
mp 2910 3186 1866
mp 2885 3187 1866
mp 1214 3188 1866
mp 1249 3189 1866
mp 2105 3190 1866
* 5 112
* 1 3192
* 69 127
= 1 3194
= 3194 1
* 2881 1
* 5 70
= 3197 3198
spec 86 1 1866
spec 85 5 3200
spec 3199 112 3201
* 1 127
= 3194 3203
* 1 17
= 70 3205
spec 66 5 1866
spec 3206 1 3207
refl 2884
law 3209
subst 3204 59 64 3208 3210
subst 3196 2172 3193 3202 3211
subst 3195 2884 3193 3212 3210
subst 2883 3193 2884 3213 3202
subst 2883 2884 17 3191 3214
mp 2173 2880 3215
mp 2171 1866 3216
intro 3217
gen 3218
mp 2107 2108 3219
intro 3220
dne 3221
mp 2139 1866 3222
intro 3223
gen 3224
mp 2107 2108 3225
intro 3226
dne 3227
mp 1550 1866 3228
intro 3229
gen 3230
mp 2107 2108 3231
intro 3232
dne 3233
intro 3234
intro 3235
gen 3236
gen 3237
gen 3238
gen 3239
mp 1483 2071 3240
intro 3241
= 1023 597
imp 3243 89
all 3244
imp 3245 89
spec 181 590 1866
= 2321 5
imp 3248 89
all 3249
imp 3250 89
= 1772 5
imp 3252 89
all 3253
imp 3254 89
imp 3251 3255
imp 2914 3256
= 2314 17
imp 3258 89
all 3259
imp 3260 89
= 2314 5
imp 3262 89
all 3263
imp 3264 89
imp 108 3265
imp 3261 3266
all 3267
spec 125 848 1866
spec 3268 446 3269
spec 3257 590 3270
mp 1027 3271 1866
spec 1032 112 1866
mp 1178 3273 1866
intro 3274
mp 1034 3272 3275
mp 3246 3247 3276
intro 3277
dne 3278
intro 3279
mp 1029 1866 3280
+ 765 590
= 3282 798
imp 2225 2144
imp 3284 89
imp 3285 89
imp 1719 3286
imp 3287 89
imp 3288 89
imp 1608 3289
imp 3290 89
imp 3291 89
imp 3283 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
all 3301
imp 3302 89
spec 1170 112 1866
+ 597 446
= 3305 765
= 2110 127
imp 3307 89
imp 2969 3308
imp 3309 89
imp 3310 89
imp 1632 3311
imp 3312 89
imp 3313 89
imp 2288 3314
imp 3315 89
imp 3316 89
imp 3306 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
spec 3301 17 1866
+ 590 127
= 3327 597
* 70 446
= 3329 112
imp 3330 89
imp 2105 3331
imp 3332 89
imp 3333 89
imp 1214 3334
imp 3335 89
imp 3336 89
imp 2201 3337
imp 3338 89
imp 3339 89
imp 3328 3340
imp 3341 89
imp 3342 89
all 3343
imp 3344 89
spec 3323 5 1866
spec 3343 1 1866
mp 1178 1866 1866
mp 1214 1866 1866
mp 1249 1866 1866
mp 1146 1866 1866
mp 1251 3351 1866
intro 3352
mp 1271 3350 3353
intro 3354
mp 1274 3349 3355
intro 3356
mp 1277 3348 3357
intro 3358
mp 1280 3347 3359
intro 3360
mp 3345 3346 3361
intro 3362
mp 3325 3326 3363
intro 3364
mp 3303 3304 3365
intro 3366
intro 3367
mp 1173 3281 3368
intro 3369
intro 3370
intro 3371
intro 3372
intro 3373
intro 3374
gen 3375
gen 3376
gen 3377
gen 3378
gen 3379
gen 3380
gen 3381
mp 1445 3242 3382
intro 3383
imp 1305 89
= 1046 5
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
= 8 446
imp 3391 89
all 3392
imp 3393 89
imp 3390 3394
spec 240 112 1866
spec 3395 17 3396
mp 3385 3397 1866
imp 2969 89
all 3399
spec 892 127 1866
= 112 17
= 127 112
imp 1146 89
all 3404
spec 892 17 1866
= 446 127
= 69 193
imp 3408 89
all 3409
= 59 0
imp 3411 89
spec 198 59 1866
= 0 59
= 0 1
imp 3415 89
imp 326 3416
spec 189 0 1866
spec 3417 59 3418
= 313 148
imp 3420 89
all 3421
imp 3422 89
imp 326 3423
imp 571 3424
spec 333 5 1866
spec 3425 1 3426
imp 2312 326
spec 991 590 1866
spec 3428 5 3429
mp 1372 3430 1866
mp 322 3427 3431
imp 2105 326
spec 991 112 1866
spec 3433 1 3434
mp 1146 3435 1866
mp 326 3432 3436
mp 330 3419 3437
= 1 69
refl 59
law 3440
subst 3439 59 0 1866 3441
mp 3414 3438 3442
intro 3443
mp 3412 3413 3444
= 590 446
* 590 193
* 446 193
= 3447 3448
* 597 193
= 3450 3447
= 597 590
imp 3451 3452
* 765 193
= 3454 221
= 765 5
imp 3455 3456
all 3457
spec 229 590 1866
spec 3458 446 3459
spec 3453 1 3460
* 597 1
* 590 1
= 3462 3463
* 597 430
= 3465 1
* 69 590
* 446 69
* 430 597
= 3469 1
= 127 1
* 69 446
* 430 590
= 3473 1
* 17 446
* 5 3475
* 590 430
= 1 3477
= 3477 1
* 446 2881
* 17 112
* 590 3481
= 3482 1
* 446 17
* 5 3484
* 590 112
* 17 3486
= 3487 70
* 1 590
= 3463 3489
spec 66 446 1866
spec 3490 17 3491
refl 3485
law 3493
subst 3488 3484 3475 3492 3494
* 5 446
* 3496 17
* 17 590
* 3498 1
* 17 3463
= 3499 3500
* 148 1
* 112 59
= 3502 3503
all 3504
spec 86 5 1866
spec 3505 446 3506
spec 3501 17 3507
* 446 5
* 3509 17
* 590 17
* 3511 112
* 1 112
= 3512 3513
spec 3490 5 3491
refl 3510
law 3516
subst 3514 3509 3496 3515 3517
= 1 3512
* 3511 1
* 590 70
= 3520 3521
* 597 5
* 3523 1
* 597 59
= 3524 3525
all 3526
spec 86 446 1866
spec 3527 5 3528
spec 3522 17 3529
subst 3519 3510 3480 3530 3517
subst 3483 3510 3497 3518 3531
subst 3483 3497 3485 3508 3532
subst 3483 3485 3476 3495 3533
= 3477 3463
= 335 3513
spec 66 17 1866
spec 3536 5 3537
refl 3468
law 3539
subst 3535 69 2881 3538 3540
subst 3479 3480 3476 3534 3541
subst 3478 3468 3476 3542 3540
* 2881 446
* 3481 1
* 17 335
= 3545 3546
spec 3505 17 3506
spec 3547 446 3548
= 3473 3489
refl 3472
law 3551
subst 3550 69 2881 3538 3552
subst 3474 3544 3476 3549 3553
subst 3474 3476 3468 3543 3554
= 1 3473
= 637 2080
imp 3557 89
all 3558
imp 3559 89
+ 2085 127
= 17 3561
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
imp 3560 3566
imp 3567 89
imp 3568 89
imp 2078 3569
imp 3570 89
imp 3571 89
imp 258 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
= 1573 1504
imp 3581 89
all 3582
imp 3583 89
+ 1509 590
= 17 3585
imp 3586 89
all 3587
imp 3588 89
imp 3589 89
imp 3584 3590
imp 3591 89
imp 3592 89
imp 1501 3593
imp 3594 89
imp 3595 89
imp 258 3596
imp 3597 89
imp 3598 89
all 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
+ 597 127
= 3605 765
+ 765 446
= 3607 798
= 1023 1087
imp 3609 89
all 3610
imp 3611 89
+ 1092 597
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 1083 3621
imp 3622 89
imp 3623 89
imp 258 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
* 335 590
= 3633 127
imp 2969 3634
imp 3604 3635
imp 3632 3636
imp 3608 3637
imp 3052 3638
+ 798 590
= 3640 1036
= 1772 1050
imp 3642 89
all 3643
imp 3644 89
+ 1055 765
= 17 3646
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 3645 3651
imp 3652 89
imp 3653 89
imp 1045 3654
imp 3655 89
imp 3656 89
imp 258 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
= 2142 446
imp 2225 3666
imp 1112 3667
imp 3665 3668
imp 3641 3669
imp 3095 3670
all 3671
= 765 0
imp 3107 3673
* 59 1084
= 3675 17
imp 3676 89
imp 1146 3677
imp 3678 89
imp 3679 89
imp 3139 3680
imp 3681 89
imp 3682 89
imp 2721 3683
imp 3684 89
imp 3685 89
imp 3115 3686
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
imp 3113 3700
imp 3701 89
imp 3674 3702
imp 3703 89
+ 1036 597
= 3705 1179
imp 2312 1148
imp 2387 3707
imp 1818 3708
imp 3706 3709
imp 3704 3710
all 3711
all 3712
= 2780 1084
imp 3714 89
all 3715
imp 3716 89
= 798 0
imp 3717 3718
+ 1084 1
= 3720 1047
imp 3721 89
all 3722
imp 3723 89
+ 1038 112
= 3725 1783
= 637 2696
imp 3727 89
all 3728
imp 3729 89
+ 2701 127
= 17 3731
imp 3732 89
all 3733
imp 3734 89
imp 3735 89
imp 3730 3736
imp 3737 89
imp 3738 89
imp 2693 3739
imp 3740 89
imp 3741 89
imp 258 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
imp 3747 89
all 3748
imp 3749 89
* 59 1047
= 3751 17
imp 3752 89
imp 1146 3753
imp 3754 89
imp 3755 89
imp 3750 3756
imp 3757 89
imp 3758 89
imp 2826 3759
imp 3760 89
imp 3761 89
imp 3726 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
all 3774
imp 3775 89
imp 3724 3776
imp 3777 89
imp 3719 3778
imp 3779 89
imp 1146 2389
imp 2523 3781
imp 2363 3782
imp 2986 3783
imp 3780 3784
all 3785
all 3786
all 3787
+ 1791 1
= 3789 1047
imp 3790 89
all 3791
imp 3792 89
imp 3793 1028
+ 1047 1
= 3795 1076
imp 3796 89
all 3797
imp 3798 89
+ 1783 112
= 3800 2328
v n22
= 169 3802
imp 3803 89
all 3804
imp 3805 89
imp 3806 297
all 3807
all 3808
s 2686
* 3810 5
s 3811
= 1046 3812
imp 3813 89
all 3814
imp 3815 89
* 1 3812
+ 3817 446
= 17 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
imp 3816 3823
imp 3824 89
imp 3825 89
imp 3809 3826
imp 3827 89
imp 3828 89
imp 258 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3834 89
all 3835
imp 3836 89
= 637 2801
imp 3838 89
all 3839
imp 3840 89
+ 2806 127
= 17 3842
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
imp 3841 3847
imp 3848 89
imp 3849 89
imp 2798 3850
imp 3851 89
imp 3852 89
imp 258 3853
imp 3854 89
imp 3855 89
all 3856
imp 3857 89
imp 3858 89
all 3859
imp 3860 89
imp 3861 1152
imp 3862 89
imp 3863 89
imp 3837 3864
imp 3865 89
imp 3866 89
imp 3801 3867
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
imp 3799 3881
imp 3882 89
imp 3794 3883
imp 3884 89
imp 2634 1252
imp 2499 3886
imp 3028 3887
imp 3885 3888
all 3889
all 3890
all 3891
all 3892
+ 2336 1
= 3894 590
imp 3895 89
all 3896
imp 3897 89
imp 3898 1028
= 1030 1038
imp 3900 89
all 3901
imp 3902 89
= 1035 2464
v n23
= 169 3905
imp 3906 89
all 3907
imp 3908 89
imp 3909 297
all 3910
all 3911
s 2791
* 3913 5
s 3914
= 1046 3915
imp 3916 89
all 3917
imp 3918 89
* 1 3915
+ 3920 446
= 17 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
imp 3919 3926
imp 3927 89
imp 3928 89
imp 3912 3929
imp 3930 89
imp 3931 89
imp 258 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 3940 1155
imp 3941 89
imp 3942 89
imp 3904 3943
imp 3944 89
imp 3945 89
all 3946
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
imp 3903 3957
imp 3958 89
imp 3899 3959
imp 3960 89
= 1177 1076
imp 2610 1253
imp 3962 3963
imp 3961 3964
all 3965
all 3966
all 3967
all 3968
all 3969
spec 1262 765 1866
spec 3970 597 3971
spec 3893 446 3972
spec 3788 127 3973
spec 3713 112 3974
spec 3672 17 3975
spec 3639 5 3976
mp 3010 3977 1866
mp 3606 3978 1866
mp 3604 3979 1866
mp 1348 3980 1866
mp 3580 3981 1866
subst 3556 3472 112 3982 3552
subst 3471 3472 3468 3555 3983
imp 2980 2455
imp 2363 2532
imp 3986 89
imp 3987 89
imp 2986 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 2985 4002
imp 4003 89
imp 3985 4004
imp 4005 89
imp 3022 2566
imp 2499 2643
imp 4008 89
imp 4009 89
imp 3028 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
imp 4018 89
all 4019
imp 4020 89
imp 4021 89
all 4022
imp 4023 89
imp 3027 4024
imp 4025 89
imp 4007 4026
imp 4027 89
* 335 597
= 4029 127
imp 2969 4030
imp 3604 4031
imp 3632 4032
imp 3608 4033
imp 4028 4034
imp 3065 3673
imp 2745 3680
imp 4037 89
imp 4038 89
imp 2610 4039
imp 4040 89
imp 4041 89
imp 3071 4042
imp 4043 89
imp 4044 89
all 4045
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
imp 3070 4056
imp 4057 89
imp 4036 4058
imp 4059 89
= 1147 446
imp 2225 4061
imp 1112 4062
imp 3665 4063
imp 3641 4064
imp 4060 4065
all 4066
imp 3107 3718
imp 3139 3756
imp 4069 89
imp 4070 89
imp 2721 4071
imp 4072 89
imp 4073 89
imp 3115 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 89
all 4086
imp 4087 89
imp 3113 4088
imp 4089 89
imp 4068 4090
imp 4091 89
imp 2312 2389
imp 2387 4093
imp 1818 4094
imp 3706 4095
imp 4092 4096
all 4097
all 4098
= 1036 0
imp 3717 4100
* 59 1076
= 4102 17
imp 4103 89
imp 1146 4104
imp 4105 89
imp 4106 89
imp 3750 4107
imp 4108 89
imp 4109 89
imp 2826 4110
imp 4111 89
imp 4112 89
imp 3726 4113
imp 4114 89
imp 4115 89
all 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 3724 4127
imp 4128 89
imp 4101 4129
imp 4130 89
imp 1146 2525
imp 2523 4132
imp 2363 4133
imp 2986 4134
imp 4131 4135
all 4136
all 4137
all 4138
spec 3893 590 3972
spec 4139 127 4140
spec 4099 112 4141
spec 4067 17 4142
spec 4035 5 4143
mp 4006 4144 1866
mp 3606 4145 1866
mp 3604 4146 1866
mp 1348 4147 1866
mp 3580 4148 1866
subst 3470 112 3468 3984 4149
* 5 3498
= 1 3469
* 2881 590
spec 3547 590 3548
* 1 597
= 3469 4155
refl 3467
law 4157
subst 4156 69 2881 3538 4158
subst 3470 4153 4151 4154 4159
subst 4152 3467 4151 4160 4158
* 590 2881
* 597 3481
= 4163 1
* 5 3511
* 597 112
* 17 4166
= 4167 70
= 3462 4155
spec 66 590 1866
spec 4169 17 4170
refl 4165
law 4172
subst 4168 3511 3498 4171 4173
* 5 590
* 4175 17
* 17 597
* 4177 1
* 17 3462
= 4178 4179
spec 3505 590 3506
spec 4180 17 4181
* 590 5
* 4183 17
* 597 17
* 4185 112
= 4186 3513
spec 4169 5 4170
refl 4184
law 4189
subst 4187 4183 4175 4188 4190
= 1 4186
* 4185 1
* 597 70
= 4193 4194
* 765 5
* 4196 1
* 765 59
= 4197 4198
all 4199
spec 86 590 1866
spec 4200 5 4201
spec 4195 17 4202
subst 4192 4184 4162 4203 4190
subst 4164 4184 4176 4191 4204
subst 4164 4176 4165 4182 4205
subst 4164 4165 4151 4174 4206
= 3465 3462
* 590 69
refl 4209
law 4210
subst 4208 69 2881 3538 4211
subst 3466 4162 4151 4207 4212
subst 3466 4151 3467 4161 4213
subst 3466 3467 3468 4150 4214
subst 3464 69 193 1866 4215
mp 3449 3461 4216
mp 3446 1866 4217
intro 4218
gen 4219
mp 3410 3445 4220
intro 4221
dne 4222
mp 3407 1866 4223
intro 4224
gen 4225
mp 3405 3406 4226
intro 4227
dne 4228
mp 3403 1866 4229
intro 4230
gen 4231
mp 3400 3401 4232
intro 4233
dne 4234
mp 3402 1866 4235
intro 4236
gen 4237
mp 3400 3401 4238
intro 4239
dne 4240
mp 37 1866 4241
intro 4242
gen 4243
mp 1310 3398 4244
intro 4245
dne 4246
mp 104 1866 4247
intro 4248
= 17 1
imp 1901 191
imp 1874 4251
= 1573 17
imp 4253 89
all 4254
imp 4255 89
imp 4256 191
= 25 590
imp 4258 89
all 4259
imp 4260 89
= 1177 798
imp 1608 1275
imp 4263 89
imp 4264 89
imp 4262 4265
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
imp 4276 89
all 4277
imp 4278 89
imp 4261 4279
imp 4280 89
imp 4257 4281
imp 4282 89
imp 4283 191
imp 4256 4284
all 4285
spec 1300 112 1866
spec 4286 17 4287
spec 4252 1 4288
mp 1305 4289 1866
mp 1427 4290 1866
subst 1484 1 0 4291 2060
spec 4252 5 4288
mp 1305 4293 1866
mp 1402 4294 1866
subst 4250 0 1 4292 4295
mp 104 1866 4296
intro 4297
mp 3385 4249 4298
intro 4299
dne 4300
intro 4301
intro 4302
gen 4303
gen 4304
gen 4305
gen 4306
mp 1433 3384 4307
intro 4308
mp 1268 1866 1866
intro 4310
intro 4311
mp 1295 1866 4312
intro 4313
dne 4314
mp 1267 4315 1866
intro 4316
intro 4317
gen 4318
gen 4319
gen 4320
mp 1301 4309 4321
intro 4322
mp 1173 1866 1866
intro 4324
intro 4325
mp 1175 1866 4326
intro 4327
dne 4328
mp 1034 4329 3275
= 3472 112
= 3473 127
* 127 112
* 4333 597
= 4334 446
* 446 127
* 4336 765
= 4337 590
* 590 446
* 4339 798
= 4340 1
= 1 597
= 2314 1050
imp 4343 89
all 4344
imp 4345 89
+ 1055 798
= 17 4347
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
imp 4346 4352
imp 4353 89
imp 4354 89
imp 1045 4355
imp 4356 89
imp 4357 89
imp 258 4358
imp 4359 89
imp 4360 89
all 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
= 2450 1793
imp 4367 89
all 4368
imp 4369 89
+ 1798 1036
= 17 4371
imp 4372 89
all 4373
imp 4374 89
imp 4375 89
imp 4370 4376
imp 4377 89
imp 4378 89
imp 1790 4379
imp 4380 89
imp 4381 89
imp 258 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4387 89
all 4388
imp 4389 89
= 740 1793
imp 4391 89
all 4392
imp 4393 89
+ 1798 112
= 17 4395
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
imp 4394 4400
imp 4401 89
imp 4402 89
imp 1790 4403
imp 4404 89
imp 4405 89
imp 258 4406
imp 4407 89
imp 4408 89
all 4409
imp 4410 89
imp 4411 89
all 4412
imp 4413 89
= 597 1
imp 4414 4415
imp 4390 4416
= 740 2338
imp 4418 89
all 4419
imp 4420 89
+ 2343 112
= 17 4422
imp 4423 89
all 4424
imp 4425 89
imp 4426 89
imp 4421 4427
imp 4428 89
imp 4429 89
imp 2335 4430
imp 4431 89
imp 4432 89
imp 258 4433
imp 4434 89
imp 4435 89
all 4436
imp 4437 89
imp 4438 89
all 4439
imp 4440 89
imp 4441 104
imp 2634 4442
all 4443
spec 1020 1036 1866
spec 4444 590 4445
spec 4417 17 4446
mp 4366 4447 1866
mp 1075 4448 1866
refl 590
law 4450
subst 4342 590 17 4449 4451
* 1 446
* 4453 798
= 4454 112
= 1 590
= 1772 1087
imp 4457 89
all 4458
imp 4459 89
+ 1092 765
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4460 4466
imp 4467 89
imp 4468 89
imp 1083 4469
imp 4470 89
imp 4471 89
imp 258 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 740 1050
imp 4481 89
all 4482
imp 4483 89
+ 1055 112
= 17 4485
imp 4486 89
all 4487
imp 4488 89
imp 4489 89
imp 4484 4490
imp 4491 89
imp 4492 89
imp 1045 4493
imp 4494 89
imp 4495 89
imp 258 4496
imp 4497 89
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
all 4502
imp 4503 89
= 590 1
imp 4504 4505
imp 4366 4506
imp 4414 104
imp 2523 4508
all 4509
spec 1020 798 1866
spec 4510 446 4511
spec 4507 5 4512
mp 4480 4513 1866
mp 1112 4514 1866
refl 446
law 4516
subst 4456 446 5 4515 4517
* 70 798
= 4519 112
= 1 446
= 1023 1323
imp 4522 89
all 4523
imp 4524 89
+ 1328 597
= 17 4526
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
imp 4525 4531
imp 4532 89
imp 4533 89
imp 1320 4534
imp 4535 89
imp 4536 89
imp 258 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
= 1772 1504
imp 4546 89
all 4547
imp 4548 89
+ 1509 765
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4549 4555
imp 4556 89
imp 4557 89
imp 1501 4558
imp 4559 89
imp 4560 89
imp 258 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
= 446 1
imp 2449 4570
imp 4569 4571
= 740 1087
imp 4573 89
all 4574
imp 4575 89
+ 1092 112
= 17 4577
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
imp 4576 4582
imp 4583 89
imp 4584 89
imp 1083 4585
imp 4586 89
imp 4587 89
imp 258 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 104
imp 1112 4597
all 4598
spec 1020 597 1866
spec 4599 127 4600
spec 4572 1 4601
mp 4545 4602 1866
imp 589 297
all 4604
all 4605
* 380 5
s 4607
= 637 4608
imp 4609 89
all 4610
imp 4611 89
* 1 4608
+ 4613 127
= 17 4614
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
imp 4612 4619
imp 4620 89
imp 4621 89
imp 4606 4622
imp 4623 89
imp 4624 89
imp 258 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
+ 798 597
= 1035 4634
+ 1 127
+ 1 765
= 4636 4637
= 127 765
imp 4638 4639
+ 1 446
= 4641 13
= 446 5
imp 4642 4643
all 4644
spec 46 112 1866
spec 4645 597 4646
spec 4640 798 4647
+ 1036 127
= 4649 1
+ 1036 765
= 1 4651
refl 4634
law 4653
subst 4652 4634 1036 1866 4654
subst 4650 1036 4634 4655 1866
mp 4635 4648 4656
subst 4633 112 597 4657 1866
mp 2312 4603 4658
refl 127
law 4660
subst 4521 127 1 4659 4661
subst 4520 1 127 4662 1866
subst 4455 5 446 4518 4663
subst 4341 17 590 4452 4664
intro 4665
mp 1148 1866 1866
intro 4667
intro 4668
mp 1150 1866 4669
intro 4670
dne 4671
mp 1148 4666 4672
intro 4673
intro 3351
intro 4675
mp 1150 1866 4676
intro 4677
dne 4678
mp 1146 4674 4679
intro 4680
mp 1151 1866 1866
intro 4682
intro 4683
mp 1153 1866 4684
intro 4685
dne 4686
mp 1151 4681 4687
intro 4688
mp 1112 1866 1866
intro 4690
intro 4691
mp 1153 1866 4692
intro 4693
dne 4694
mp 1112 4689 4695
intro 4696
mp 1154 1866 1866
intro 4698
intro 4699
mp 1156 1866 4700
intro 4701
dne 4702
mp 1154 4697 4703
intro 4704
mp 1075 1866 1866
intro 4706
intro 4707
mp 1156 1866 4708
intro 4709
dne 4710
mp 1075 4705 4711
intro 4712
mp 1157 1866 1866
intro 4714
intro 4715
mp 1159 1866 4716
intro 4717
dne 4718
mp 1157 4713 4719
intro 4720
mp 1037 1866 1866
intro 4722
intro 4723
mp 1159 1866 4724
intro 4725
dne 4726
mp 1037 4721 4727
intro 4728
mp 1160 4729 1866
mp 4338 1866 4730
intro 4731
gen 4732
mp 1162 1866 4733
intro 4734
dne 4735
mp 4335 1866 4736
intro 4737
gen 4738
mp 1165 1866 4739
intro 4740
dne 4741
mp 4332 1866 4742
intro 4743
gen 4744
mp 1168 1866 4745
intro 4746
dne 4747
mp 4331 1866 4748
intro 4749
gen 4750
mp 1171 4330 4751
intro 4752
dne 4753
intro 4754
intro 4755
intro 4756
intro 4757
intro 4758
gen 4759
gen 4760
gen 4761
gen 4762
gen 4763
gen 4764
gen 4765
mp 1263 4323 4766
intro 4767
= 169 1022
imp 4769 89
all 4770
imp 4771 89
imp 4772 297
all 4773
all 4774
s 638
* 4776 5
s 4777
= 637 4778
imp 4779 89
all 4780
imp 4781 89
* 1 4778
+ 4783 127
= 17 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
imp 4782 4789
imp 4790 89
imp 4791 89
imp 4775 4792
imp 4793 89
imp 4794 89
imp 258 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
= 740 4778
imp 4804 89
all 4805
imp 4806 89
+ 4783 112
= 17 4808
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
imp 4807 4813
imp 4814 89
imp 4815 89
imp 4775 4816
imp 4817 89
imp 4818 89
imp 258 4819
imp 4820 89
imp 4821 89
all 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
imp 4827 104
imp 4803 4828
all 4829
all 4830
imp 1020 4831
all 4832
= 637 245
imp 4834 89
all 4835
imp 4836 89
+ 250 127
= 17 4838
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
imp 4837 4843
imp 4844 89
imp 4845 89
imp 300 4846
imp 4847 89
imp 4848 89
imp 258 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 917 104
imp 4857 4858
all 4859
all 4860
ind 1020
spec 919 1 1866
mp 917 4863 1866
subst 1484 1 51 4864 2060
spec 919 5 1866
mp 4857 4866 1866
subst 4250 51 1 4865 4867
intro 4868
intro 4869
gen 4870
gen 4871
mp 4861 4862 4872
= 17 385
imp 4874 89
imp 1146 4875
imp 4876 89
imp 4877 89
all 4878
= 169 1222
imp 4880 89
all 4881
imp 4882 89
imp 4883 297
all 4884
all 4885
s 848
* 4887 5
s 4888
= 740 4889
imp 4890 89
all 4891
imp 4892 89
* 1 4889
+ 4894 112
= 17 4895
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
imp 4893 4900
imp 4901 89
imp 4902 89
imp 4886 4903
imp 4904 89
imp 4905 89
imp 258 4906
imp 4907 89
imp 4908 89
all 4909
imp 4910 89
imp 4911 89
all 4912
imp 4913 89
= 5 646
imp 4915 89
imp 2105 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4914 4921
spec 988 17 1866
spec 4922 5 4923
mp 4803 4924 1866
= 17 646
imp 4926 89
imp 2105 4927
imp 4928 89
imp 4929 89
all 4930
= 637 4889
imp 4932 89
all 4933
imp 4934 89
+ 4894 127
= 17 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 89
imp 4935 4941
imp 4942 89
imp 4943 89
imp 4886 4944
imp 4945 89
imp 4946 89
imp 258 4947
imp 4948 89
imp 4949 89
all 4950
imp 4951 89
imp 4952 89
all 4953
imp 4954 89
= 169 1187
imp 4956 89
all 4957
imp 4958 89
imp 4959 297
all 4960
all 4961
s 1022
* 4963 5
s 4964
= 740 4965
imp 4966 89
all 4967
imp 4968 89
* 1 4965
+ 4970 112
= 17 4971
imp 4972 89
all 4973
imp 4974 89
imp 4975 89
imp 4969 4976
imp 4977 89
imp 4978 89
imp 4962 4979
imp 4980 89
imp 4981 89
imp 258 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
* 638 1
= 5 4991
imp 4992 89
imp 2969 4993
imp 4994 89
imp 4995 89
all 4996
imp 4997 89
imp 4990 4998
spec 988 112 1866
spec 4999 5 5000
mp 4955 5001 1866
* 638 17
= 5003 1
= 1 112
mp 4926 1866 1866
intro 5006
intro 5007
mp 4928 1866 5008
intro 5009
dne 5010
refl 17
law 5012
subst 5005 17 646 5011 5013
= 5003 4991
= 1046 1224
imp 5016 89
all 5017
imp 5018 89
+ 1229 446
= 17 5020
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
imp 5019 5025
imp 5026 89
imp 5027 89
imp 1221 5028
imp 5029 89
imp 5030 89
imp 258 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
all 5037
imp 5038 89
imp 2969 4250
imp 5039 5040
imp 2225 104
imp 1372 5042
all 5043
spec 5044 5 1866
spec 5041 1 5045
= 112 643
imp 5047 89
imp 3580 5048
mp 3580 1866 1866
intro 5050
intro 5051
mp 5049 1866 5052
intro 5053
dne 5054
mp 3580 5046 5055
mp 2105 1866 1866
intro 5057
intro 5058
mp 4928 1866 5059
intro 5060
dne 5061
mp 2105 5056 5062
refl 643
law 5064
subst 5015 5 1 5063 5065
subst 5004 646 17 5014 5066
mp 5047 1866 1866
intro 5068
intro 5069
mp 5049 1866 5070
intro 5071
dne 5072
subst 3471 643 17 5067 5073
mp 3402 1866 5074
intro 5075
gen 5076
mp 4931 5002 5077
intro 5078
dne 5079
mp 37 1866 5080
intro 5081
gen 5082
mp 4879 4925 5083
intro 5084
dne 5085
intro 5086
intro 5087
gen 5088
gen 5089
intro 5090
gen 5091
mp 4833 4873 5092
mp 1021 4768 5093
intro 5094
imp 944 326
all 5096
imp 991 5097
all 5098
imp 917 326
all 5100
ind 991
spec 317 0 1866
subst 326 51 1 4865 5103
intro 5104
gen 5105
mp 5101 5102 5106
= 5 385
imp 5108 89
imp 1146 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
imp 4827 5114
spec 988 5 1866
spec 5115 1 5116
mp 944 5117 1866
= 1 17
refl 5
law 5120
subst 5119 5 979 1866 5121
= 313 380
imp 5123 89
all 5124
imp 5125 89
= 313 636
imp 5127 89
all 5128
imp 5129 89
= 313 643
imp 5131 89
all 5132
imp 5133 89
imp 326 5134
imp 5130 5135
spec 333 168 1866
spec 5136 1 5137
spec 317 17 1866
mp 5126 5138 5139
imp 1146 326
spec 5141 1 1866
mp 978 5142 1866
mp 326 5140 5143
subst 326 979 5 5122 5144
intro 5145
mp 980 1866 1866
intro 5147
intro 5148
mp 982 1866 5149
intro 5150
dne 5151
mp 980 5146 5152
intro 5153
mp 978 1866 1866
intro 5155
intro 5156
mp 982 1866 5157
intro 5158
dne 5159
mp 978 5154 5160
intro 5161
mp 983 5162 1866
mp 322 1866 5163
intro 5164
gen 5165
mp 985 5118 5166
intro 5167
dne 5168
intro 5169
gen 5170
intro 5171
gen 5172
mp 5099 5107 5173
mp 992 5095 5174
intro 5175
imp 4879 89
= 112 646
imp 5178 89
imp 2105 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
s 5003
= 7 5185
imp 5186 89
all 5187
imp 5188 89
* 1 5185
+ 5190 5
= 112 5191
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
imp 5189 5196
imp 5197 89
imp 5198 89
all 5199
= 446 270
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 268 5205
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
all 5210
spec 417 5 1866
spec 5211 1 5212
spec 415 112 5213
= 127 4991
imp 5215 89
imp 2969 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
spec 5219 1 1866
= 127 251
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 249 5227
imp 5228 89
= 590 270
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 268 5234
imp 5235 89
= 590 289
imp 5237 89
all 5238
imp 5239 89
imp 5240 89
imp 287 5241
imp 5242 89
imp 5236 5243
imp 1116 5244
all 5245
all 5246
= 169 1121
imp 5248 89
all 5249
imp 5250 89
+ 1126 17
= 127 5252
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
imp 5251 5257
imp 5258 89
imp 5259 89
imp 5247 5260
imp 5261 89
imp 5262 89
imp 5229 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
spec 2103 17 1866
* 51 17
s 5270
= 243 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 51
= 112 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
* 281 127
s 5285
= 280 5286
imp 5287 89
all 5288
imp 5289 89
* 1 5286
+ 5291 278
= 446 5292
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
imp 5290 5297
imp 5298 89
imp 822 5299
imp 948 5300
all 5301
all 5302
imp 5303 5199
imp 5304 89
imp 5305 89
imp 5284 5306
imp 5307 89
spec 5266 5 1866
mp 5284 1866 1866
= 740 1222
imp 5311 89
all 5312
imp 5313 89
= 7 462
imp 5315 89
all 5316
imp 5317 89
* 1 462
+ 5319 5
= 590 5320
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
imp 5318 5325
imp 5326 89
+ 4608 1
s 380
* 5329 446
s 5330
= 5328 5331
imp 5332 89
all 5333
imp 5334 89
* 1 5331
+ 5336 4607
= 590 5337
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
imp 5335 5342
imp 5343 89
imp 5327 5344
imp 5314 5345
* 281 590
s 5347
= 280 5348
imp 5349 89
all 5350
imp 5351 89
* 1 5348
+ 5353 278
= 597 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5352 5359
imp 5360 89
imp 606 5361
imp 4959 5362
all 5363
spec 5364 5 1866
spec 5346 1 5365
= 2321 1022
imp 5367 89
all 5368
imp 5369 89
= 740 765
imp 5371 89
all 5372
imp 5373 89
= 2457 5
imp 5375 89
all 5376
imp 5377 89
= 740 5
imp 5379 89
all 5380
imp 5381 89
imp 5378 5382
imp 5374 5383
= 637 5
imp 5385 89
all 5386
imp 5387 89
imp 108 5388
imp 1450 5389
all 5390
spec 125 6 1866
spec 5391 590 5392
spec 5384 848 5393
mp 948 5394 1866
spec 102 590 1866
mp 5370 5395 5396
mp 4772 5366 5397
mp 822 5398 1866
intro 5399
intro 5400
gen 5401
gen 5402
mp 5303 1866 5403
mp 5198 5404 1866
intro 5405
mp 5305 5310 5406
intro 5407
mp 5308 5309 5408
intro 5409
mp 5268 5269 5410
intro 5411
mp 2105 1866 5412
+ 953 1
* 4776 17
s 5415
= 5414 5416
imp 5417 89
all 5418
imp 5419 89
* 1 5416
+ 5421 952
= 112 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5420 5427
imp 5428 89
= 637 5416
imp 5430 89
all 5431
imp 5432 89
+ 5421 127
= 112 5434
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
imp 5433 5439
imp 5440 89
* 4887 112
s 5442
= 1046 5443
imp 5444 89
all 5445
imp 5446 89
* 1 5443
+ 5448 446
= 127 5449
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 5447 5454
imp 5455 89
= 7 5443
imp 5457 89
all 5458
imp 5459 89
+ 5448 5
= 127 5461
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
imp 5460 5466
imp 5467 89
imp 5468 3471
imp 5456 5469
* 4963 127
s 5471
= 169 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 17
= 446 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
= 7 5472
imp 5486 89
all 5487
imp 5488 89
+ 5477 5
= 446 5490
imp 5491 89
all 5492
imp 5493 89
imp 5494 89
imp 5489 5495
imp 5496 89
imp 5497 104
imp 5485 5498
all 5499
= 169 462
imp 5501 89
all 5502
imp 5503 89
+ 5319 17
= 590 5505
imp 5506 89
all 5507
imp 5508 89
imp 5509 89
imp 5504 5510
imp 5511 89
imp 5327 104
imp 5512 5513
all 5514
all 5515
= 597 540
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
imp 538 5521
imp 5522 89
= 597 692
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 691 5528
imp 5529 89
imp 5530 104
imp 5523 5531
all 5532
all 5533
all 5534
spec 705 17 1866
spec 5535 5 5536
spec 5516 636 5537
spec 5500 112 5538
spec 5470 646 5539
mp 5441 5540 1866
= 1046 638
imp 5542 89
all 5543
imp 5544 89
= 1573 848
imp 5546 89
all 5547
imp 5548 89
* 848 112
s 5550
= 7 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 5
= 127 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
+ 1121 1
= 5565 5443
imp 5566 89
all 5567
imp 5568 89
+ 5448 1120
= 127 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5569 5575
imp 5576 89
imp 5564 5577
imp 5549 5578
imp 4772 5300
all 5580
spec 5581 127 1866
spec 5579 1 5582
spec 92 636 1866
mp 5545 5583 5584
mp 5198 5585 1866
mp 5429 5541 5586
mp 5178 5413 5587
intro 5588
mp 5181 5222 5589
intro 5590
mp 5221 1866 5591
intro 5592
gen 5593
mp 5200 5214 5594
intro 5595
dne 5596
intro 5597
mp 932 1866 1866
intro 5599
intro 5600
mp 934 1866 5601
intro 5602
dne 5603
mp 932 5598 5604
intro 5605
mp 855 1866 1866
intro 5607
intro 5608
mp 934 1866 5609
intro 5610
dne 5611
mp 855 5606 5612
intro 5613
mp 935 1866 1866
intro 5615
intro 5616
mp 937 1866 5617
intro 5618
dne 5619
mp 935 5614 5620
intro 5621
mp 258 1866 1866
intro 5623
intro 5624
mp 937 1866 5625
intro 5626
dne 5627
mp 258 5622 5628
intro 5629
mp 938 5630 1866
mp 5184 1866 5631
intro 5632
gen 5633
mp 940 1866 5634
intro 5635
dne 5636
mp 5177 1866 5637
intro 5638
gen 5639
mp 943 1866 5640
intro 5641
dne 5642
intro 5643
gen 5644
gen 5645
mp 989 5176 5646
intro 5647
= 5 51
= 17 51
= 637 5271
imp 5651 89
all 5652
imp 5653 89
+ 5276 127
= 112 5655
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 5654 5660
imp 5661 89
= 7 5271
imp 5663 89
all 5664
imp 5665 89
+ 5276 5
= 112 5667
imp 5668 89
all 5669
imp 5670 89
imp 5671 89
imp 5666 5672
imp 5673 89
= 112 1
imp 5674 5675
imp 5662 5676
* 51 112
s 5678
= 169 5679
imp 5680 89
all 5681
imp 5682 89
* 1 5679
+ 5684 17
= 127 5685
imp 5686 89
all 5687
imp 5688 89
imp 5689 89
imp 5683 5690
imp 5691 89
= 7 5679
imp 5693 89
all 5694
imp 5695 89
+ 5684 5
= 127 5697
imp 5698 89
all 5699
imp 5700 89
imp 5701 89
imp 5696 5702
imp 5703 89
imp 5704 104
imp 5692 5705
all 5706
= 590 540
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 538 5712
imp 5713 89
= 590 692
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 691 5719
imp 5720 89
imp 5721 104
imp 5714 5722
all 5723
all 5724
all 5725
spec 705 5 1866
spec 5726 1 5727
spec 703 0 5728
spec 5707 17 5729
spec 5677 51 5730
mp 905 5731 1866
mp 258 5732 1866
intro 5733
mp 905 1866 1866
intro 5735
intro 5736
mp 907 1866 5737
intro 5738
dne 5739
mp 905 5734 5740
intro 5741
mp 300 1866 1866
intro 5743
intro 5744
mp 907 1866 5745
intro 5746
dne 5747
mp 300 5742 5748
intro 5749
mp 908 1866 1866
intro 5751
intro 5752
mp 910 1866 5753
intro 5754
dne 5755
mp 908 5750 5756
intro 5757
mp 910 1866 5625
intro 5759
dne 5760
mp 258 5758 5761
intro 5762
mp 911 5763 1866
mp 5650 1866 5764
intro 5765
gen 5766
mp 913 1866 5767
intro 5768
dne 5769
mp 5649 1866 5770
intro 5771
gen 5772
mp 916 1866 5773
intro 5774
dne 5775
intro 5776
gen 5777
mp 920 5648 5778
intro 5779
imp 944 89
all 5781
imp 5782 89
imp 892 5783
all 5784
imp 917 89
all 5786
imp 5787 89
ind 892
spec 5786 51 1866
mp 312 5790 1866
intro 5791
mp 5788 5789 5792
imp 4827 89
all 5794
imp 5795 89
spec 5794 58 1866
* 638 112
s 5798
+ 5799 1
= 5800 4778
imp 5801 89
all 5802
imp 5803 89
+ 4783 5798
= 17 5805
imp 5806 89
all 5807
imp 5808 89
imp 5809 89
imp 5804 5810
imp 5811 89
imp 5812 89
imp 4775 5813
imp 5814 89
imp 5815 89
imp 258 5816
imp 5817 89
imp 5818 89
all 5819
imp 5820 89
imp 5821 89
all 5822
imp 5823 89
imp 978 5824
spec 888 5 1866
spec 5825 1 5826
mp 847 5827 1866
mp 886 5797 5828
intro 5829
mp 5796 1866 5830
intro 5831
gen 5832
mp 891 1866 5833
intro 5834
dne 5835
intro 5836
gen 5837
mp 5785 5793 5838
mp 893 5780 5839
intro 5840
* 638 127
s 5842
+ 5843 1
= 5844 4778
imp 5845 89
all 5846
imp 5847 89
+ 4783 5842
= 17 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 89
imp 4775 5857
imp 5858 89
imp 5859 89
imp 258 5860
imp 5861 89
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
all 5866
imp 5867 89
* 848 446
s 5869
+ 5870 1
= 5871 4889
imp 5872 89
all 5873
imp 5874 89
+ 4894 5869
= 17 5876
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
imp 5875 5881
imp 5882 89
imp 5883 89
imp 4886 5884
imp 5885 89
imp 5886 89
imp 258 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
= 7 459
imp 5896 89
all 5897
imp 5898 89
* 1 459
+ 5900 5
= 590 5901
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
imp 5899 5906
imp 5907 89
imp 5908 277
imp 4883 5909
all 5910
all 5911
imp 5912 89
imp 5883 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
all 5919
imp 606 277
imp 4959 5921
all 5922
all 5923
imp 5924 89
imp 4978 5925
imp 5926 89
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
all 5931
imp 5932 89
* 380 17
= 798 767
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 764 5939
imp 5940 89
imp 5941 277
imp 758 5942
all 5943
all 5944
imp 5945 89
imp 754 5946
imp 5947 89
imp 5948 89
all 5949
imp 5950 89
imp 5951 89
all 5952
imp 5953 89
all 5954
all 5955
spec 790 5 1866
spec 5956 1 5957
spec 788 380 5958
spec 5933 5934 5959
* 1022 590
s 5961
+ 5962 1
= 5963 4965
imp 5964 89
all 5965
imp 5966 89
+ 4970 5961
= 17 5968
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
imp 5967 5973
imp 5974 89
imp 5975 89
imp 4962 5976
imp 5977 89
imp 5978 89
imp 258 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
= 169 1321
imp 5988 89
all 5989
imp 5990 89
imp 5991 297
all 5992
all 5993
* 1222 597
s 5995
+ 5996 1
s 1222
* 5998 5
s 5999
= 5997 6000
imp 6001 89
all 6002
imp 6003 89
* 1 6000
+ 6005 5995
= 17 6006
imp 6007 89
all 6008
imp 6009 89
imp 6010 89
imp 6004 6011
imp 6012 89
imp 6013 89
imp 5994 6014
imp 6015 89
imp 6016 89
imp 258 6017
imp 6018 89
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
all 6023
imp 6024 89
= 112 251
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 249 6030
imp 6031 89
= 446 289
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 287 6037
imp 6038 89
imp 5207 6039
imp 4959 6040
all 6041
all 6042
= 112 5968
imp 6044 89
all 6045
imp 6046 89
imp 6047 89
imp 5967 6048
imp 6049 89
imp 6050 89
imp 6043 6051
imp 6052 89
imp 6053 89
imp 6032 6054
imp 6055 89
imp 6056 89
all 6057
imp 6058 89
spec 6023 5 1866
spec 6057 1 1866
= 243 5679
imp 6062 89
all 6063
imp 6064 89
+ 5684 51
= 127 6066
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
imp 6065 6071
imp 6072 89
= 313 848
imp 6074 89
all 6075
imp 6076 89
= 313 1022
imp 6078 89
all 6079
imp 6080 89
* 51 127
s 6082
= 7 6083
imp 6084 89
all 6085
imp 6086 89
* 1 6083
+ 6088 5
= 446 6089
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 6096 5674
imp 6081 6097
spec 5911 0 1866
spec 6098 51 6099
spec 317 446 1866
mp 6077 6100 6101
mp 6073 6102 1866
mp 258 1866 6103
= 5 597
imp 6105 89
* 281 446
s 6107
= 280 6108
imp 6109 89
all 6110
imp 6111 89
* 1 6108
+ 6113 278
= 590 6114
imp 6115 89
all 6116
imp 6117 89
imp 6118 89
imp 6112 6119
imp 6120 89
+ 281 1
= 6122 1222
imp 6123 89
all 6124
imp 6125 89
+ 5329 1
= 6127 1187
imp 6128 89
all 6129
imp 6130 89
* 5329 590
s 6132
= 7 6133
imp 6134 89
all 6135
imp 6136 89
* 1 6133
+ 6138 5
= 597 6139
imp 6140 89
all 6141
imp 6142 89
imp 6143 89
imp 6137 6144
imp 6145 89
* 5329 127
s 6147
= 7 6148
imp 6149 89
all 6150
imp 6151 89
* 1 6148
+ 6153 5
= 446 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6152 6159
imp 6160 89
imp 6146 6161
imp 6131 6162
imp 774 5908
imp 5991 6164
all 6165
spec 6166 6 1866
spec 6163 58 6167
= 6127 6
imp 6169 89
all 6170
imp 6171 89
imp 5382 6172
spec 175 6 1866
spec 6173 597 6174
mp 1116 6175 1866
mp 6126 6168 6176
= 740 798
imp 6178 89
all 6179
imp 6180 89
* 380 590
s 6182
= 7 6183
imp 6184 89
all 6185
imp 6186 89
* 1 6183
+ 6188 5
= 597 6189
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
imp 6187 6194
imp 6195 89
= 5328 6133
imp 6197 89
all 6198
imp 6199 89
+ 6138 4607
= 597 6201
imp 6202 89
all 6203
imp 6204 89
imp 6205 89
imp 6200 6206
imp 6207 89
imp 6196 6208
imp 6181 6209
* 281 597
s 6211
= 280 6212
imp 6213 89
all 6214
imp 6215 89
* 1 6212
+ 6217 278
= 765 6218
imp 6219 89
all 6220
imp 6221 89
imp 6222 89
imp 6216 6223
imp 6224 89
imp 774 6225
imp 1218 6226
all 6227
spec 6228 5 1866
spec 6210 1 6229
mp 1116 6230 1866
all 6166
= 169 1502
imp 6233 89
all 6234
imp 6235 89
imp 6236 808
all 6237
all 6238
= 740 1187
imp 6240 89
all 6241
imp 6242 89
imp 699 6196
imp 6243 6244
imp 6239 6245
= 169 1085
imp 6247 89
all 6248
imp 6249 89
* 168 798
s 6251
= 7 6252
imp 6253 89
all 6254
imp 6255 89
* 1 6252
+ 6257 5
= 1036 6258
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
imp 6256 6263
imp 6264 89
imp 6265 774
imp 6250 6266
all 6267
all 6268
imp 5908 774
imp 5991 6270
imp 6269 6271
all 6272
* 168 1036
s 6274
= 7 6275
imp 6276 89
all 6277
imp 6278 89
* 1 6275
+ 6280 5
= 1179 6281
imp 6282 89
all 6283
imp 6284 89
imp 6285 89
imp 6279 6286
imp 6287 89
imp 6288 807
imp 589 6289
all 6290
all 6291
imp 606 807
imp 815 6293
imp 6292 6294
all 6295
all 6296
* 168 1179
s 6298
= 7 6299
imp 6300 89
all 6301
imp 6302 89
* 1 6299
+ 6304 5
= 1084 6305
imp 6306 89
all 6307
imp 6308 89
imp 6309 89
imp 6303 6310
imp 6311 89
= 1036 599
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 596 6317
imp 6318 89
imp 6312 6319
imp 589 6320
all 6321
all 6322
= 765 718
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
imp 716 6328
imp 6329 89
imp 6330 6265
imp 815 6331
imp 6323 6332
all 6333
all 6334
all 6335
* 168 1084
s 6337
= 7 6338
imp 6339 89
all 6340
imp 6341 89
* 1 6338
+ 6343 5
= 1047 6344
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
imp 6342 6349
imp 6350 89
imp 6351 606
imp 589 6352
all 6353
all 6354
imp 822 6288
imp 815 6356
imp 6355 6357
all 6358
all 6359
all 6360
all 6361
= 1076 800
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 797 6367
imp 6368 89
imp 6369 606
imp 589 6370
all 6371
all 6372
= 1084 599
imp 6374 89
all 6375
imp 6376 89
imp 6377 89
imp 596 6378
imp 6379 89
imp 822 6380
imp 815 6381
imp 6373 6382
all 6383
all 6384
all 6385
all 6386
all 6387
spec 831 446 1866
spec 6388 127 6389
spec 6362 112 6390
spec 6336 17 6391
spec 6297 1022 6392
spec 6273 5 6393
spec 6246 1 6394
mp 6232 6395 1866
mp 4883 6396 1866
mp 277 6397 1866
mp 5908 6231 6398
mp 6121 6177 6399
intro 6400
imp 4250 89
imp 6402 5382
imp 121 6403
spec 210 5 1866
spec 6404 597 6405
= 740 6
imp 6407 89
all 6408
imp 6409 89
imp 6410 121
spec 349 5 1866
spec 6411 597 6412
mp 4883 6413 1866
mp 2008 6406 6414
mp 6106 6415 1866
mp 1116 6401 6416
mp 296 1866 6417
intro 6418
* 6 17
s 6420
+ 6421 1
s 6
* 6423 127
s 6424
= 6422 6425
imp 6426 89
all 6427
imp 6428 89
* 1 6425
+ 6430 6420
= 446 6431
imp 6432 89
all 6433
imp 6434 89
imp 6435 89
imp 6429 6436
imp 6437 89
subst 5119 5 597 1866 5121
+ 1189 1
s 1187
* 6441 127
s 6442
= 6440 6443
imp 6444 89
all 6445
imp 6446 89
* 1 6443
+ 6448 1188
= 446 6449
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
imp 6447 6454
imp 6455 89
* 1222 112
s 6457
= 7 6458
imp 6459 89
all 6460
imp 6461 89
* 1 6458
+ 6463 5
= 127 6464
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 6462 6469
imp 6470 89
= 1023 6458
imp 6472 89
all 6473
imp 6474 89
+ 6463 597
= 127 6476
imp 6477 89
all 6478
imp 6479 89
imp 6480 89
imp 6475 6481
imp 6482 89
* 1187 127
s 6484
= 1772 6485
imp 6486 89
all 6487
imp 6488 89
* 1 6485
+ 6490 765
= 446 6491
imp 6492 89
all 6493
imp 6494 89
imp 6495 89
imp 6489 6496
imp 6497 89
= 7 6485
imp 6499 89
all 6500
imp 6501 89
+ 6490 5
= 446 6503
imp 6504 89
all 6505
imp 6506 89
imp 6507 89
imp 6502 6508
imp 6509 89
imp 6510 4415
imp 6498 6511
* 1321 446
s 6513
= 169 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 17
= 590 6520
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
= 590 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6531 6537
imp 6538 89
imp 6539 104
imp 6527 6540
all 6541
= 169 6183
imp 6543 89
all 6544
imp 6545 89
+ 6188 17
= 597 6547
imp 6548 89
all 6549
imp 6550 89
imp 6551 89
imp 6546 6552
imp 6553 89
imp 6196 104
imp 6554 6555
all 6556
all 6557
= 765 540
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 538 6563
imp 6564 89
= 765 692
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
imp 691 6570
imp 6571 89
imp 6572 104
imp 6565 6573
all 6574
all 6575
all 6576
spec 705 112 1866
spec 6577 17 6578
spec 6558 597 6579
spec 6542 590 6580
spec 6512 1 6581
* 1222 446
s 6583
= 1023 6584
imp 6585 89
all 6586
imp 6587 89
* 1 6584
+ 6589 597
= 590 6590
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
imp 6588 6595
imp 6596 89
= 1772 1222
imp 6598 89
all 6599
imp 6600 89
= 2314 1187
imp 6602 89
all 6603
imp 6604 89
* 1187 590
s 6606
= 7 6607
imp 6608 89
all 6609
imp 6610 89
* 1 6607
+ 6612 5
= 597 6613
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
imp 6611 6618
imp 6619 89
imp 6620 6510
imp 6605 6621
spec 6166 597 1866
spec 6622 590 6623
spec 92 1022 1866
mp 6601 6624 6625
mp 6597 6626 1866
mp 6483 6582 6627
= 169 503
imp 6629 89
all 6630
imp 6631 89
* 1 503
+ 6633 17
= 446 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6632 6639
imp 6640 89
subst 6641 5 597 1866 1866
mp 6471 6628 6642
subst 6456 590 1 6643 1866
subst 6438 597 5 6439 6644
mp 296 1866 6645
intro 6646
mp 6106 6419 6647
intro 6648
dne 6649
intro 6650
intro 6651
gen 6652
gen 6653
mp 4886 1866 6654
mp 5883 6655 1866
intro 6656
mp 5886 6104 6657
intro 6658
mp 5889 6061 6659
intro 6660
mp 6059 6060 6661
intro 6662
intro 6663
mp 5912 1866 1866
intro 6665
intro 6666
mp 5914 1866 6667
intro 6668
dne 6669
mp 5912 6664 6670
intro 6671
mp 5883 1866 1866
intro 6673
intro 6674
mp 5914 1866 6675
intro 6676
dne 6677
mp 5883 6672 6678
intro 6679
mp 5915 6680 1866
mp 6025 1866 6681
intro 6682
gen 6683
mp 5917 1866 6684
intro 6685
dne 6686
mp 5987 1866 6687
intro 6688
gen 6689
mp 5920 5960 6690
intro 6691
dne 6692
intro 6693
mp 754 1866 1866
intro 6695
intro 6696
mp 837 1866 6697
intro 6698
dne 6699
mp 754 6694 6700
intro 6701
mp 835 1866 1866
intro 6703
intro 6704
mp 837 1866 6705
intro 6706
dne 6707
mp 835 6702 6708
intro 6709
mp 838 1866 1866
intro 6711
intro 6712
mp 840 1866 6713
intro 6714
dne 6715
mp 838 6710 6716
intro 6717
mp 840 1866 5625
intro 6719
dne 6720
mp 258 6718 6721
intro 6722
mp 841 6723 1866
mp 5895 1866 6724
intro 6725
gen 6726
mp 843 1866 6727
intro 6728
dne 6729
mp 5868 1866 6730
intro 6731
gen 6732
mp 846 1866 6733
intro 6734
dne 6735
intro 6736
gen 6737
gen 6738
mp 889 5841 6739
intro 6740
* 380 597
s 6742
= 7 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 5
= 765 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
imp 6756 89
all 6757
imp 807 89
all 6759
imp 6760 89
= 1036 270
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 268 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
all 6771
spec 417 590 1866
spec 6772 446 6773
spec 6761 5 6774
= 169 6743
imp 6776 89
all 6777
imp 6778 89
+ 6748 17
= 765 6780
imp 6781 89
all 6782
imp 6783 89
imp 6784 89
imp 6779 6785
imp 6786 89
* 636 765
s 6788
= 7 6789
imp 6790 89
all 6791
imp 6792 89
* 1 6789
+ 6794 5
= 798 6795
imp 6796 89
all 6797
imp 6798 89
imp 6799 89
imp 6793 6800
imp 6801 89
* 636 590
s 6803
= 169 6804
imp 6805 89
all 6806
imp 6807 89
* 1 6804
+ 6809 17
= 597 6810
imp 6811 89
all 6812
imp 6813 89
imp 6814 89
imp 6808 6815
imp 6816 89
= 7 6804
imp 6818 89
all 6819
imp 6820 89
+ 6809 5
= 597 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6821 6827
imp 6828 89
imp 6829 104
imp 6817 6830
* 638 597
s 6832
= 169 6833
imp 6834 89
all 6835
imp 6836 89
* 1 6833
+ 6838 17
= 765 6839
imp 6840 89
all 6841
imp 6842 89
imp 6843 89
imp 6837 6844
imp 6845 89
= 7 6833
imp 6847 89
all 6848
imp 6849 89
+ 6838 5
= 765 6851
imp 6852 89
all 6853
imp 6854 89
imp 6855 89
imp 6850 6856
imp 6857 89
imp 6858 104
imp 6846 6859
all 6860
* 380 765
s 6862
= 169 6863
imp 6864 89
all 6865
imp 6866 89
* 1 6863
+ 6868 17
= 798 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
imp 6867 6874
imp 6875 89
= 7 6863
imp 6877 89
all 6878
imp 6879 89
+ 6868 5
= 798 6881
imp 6882 89
all 6883
imp 6884 89
imp 6885 89
imp 6880 6886
imp 6887 89
imp 6888 104
imp 6876 6889
all 6890
all 6891
= 1036 540
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 538 6897
imp 6898 89
= 1036 692
imp 6900 89
all 6901
imp 6902 89
imp 6903 89
imp 691 6904
imp 6905 89
imp 6906 104
imp 6899 6907
all 6908
all 6909
all 6910
spec 705 446 1866
spec 6911 127 6912
spec 6892 17 6913
spec 6861 1 6914
spec 6831 5 6915
= 740 127
imp 6917 89
all 6918
imp 6919 89
= 637 446
imp 6921 89
all 6922
imp 6923 89
imp 6802 6829
imp 6924 6925
imp 758 6266
all 6927
spec 6928 17 1866
spec 6926 1 6929
mp 6920 6930 1866
mp 6756 6931 1866
mp 5327 6916 6932
mp 5512 6933 1866
subst 6802 1 5 6934 1866
mp 6787 1866 6935
intro 6936
gen 6937
mp 6758 6775 6938
intro 6939
dne 6940
intro 6941
intro 6942
intro 6943
gen 6944
gen 6945
gen 6946
gen 6947
gen 6948
gen 6949
gen 6950
mp 832 6741 6951
intro 6952
imp 445 365
imp 326 6954
all 6955
+ 446 17
+ 6957 1
= 6958 5
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 89
imp 326 6966
imp 6967 89
imp 6968 89
all 6969
+ 1312 1
= 6971 5
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 368 6976
imp 6977 89
imp 6978 89
imp 326 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
spec 378 113 1866
spec 6984 5 6985
imp 807 277
imp 948 6987
all 6988
all 6989
imp 6990 89
imp 1004 6991
imp 6992 89
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
all 6997
imp 6998 89
imp 774 725
imp 758 7000
all 7001
all 7002
imp 7003 89
all 7004
= 1689 5
imp 7006 89
all 7007
imp 7008 89
imp 3394 365
imp 326 7010
all 7011
= 1030 5
imp 7013 89
all 7014
imp 7015 89
imp 807 725
imp 948 7017
all 7018
all 7019
imp 7020 89
all 7021
imp 7022 89
imp 7016 7023
imp 7012 7024
imp 326 7025
imp 6265 725
imp 589 7027
all 7028
all 7029
imp 7030 89
all 7031
imp 7032 89
imp 3251 7033
imp 368 7034
imp 326 7035
all 7036
= 1179 599
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 596 7042
imp 7043 89
imp 7044 725
imp 589 7045
all 7046
all 7047
imp 7048 89
all 7049
imp 7050 89
imp 5378 7051
imp 368 7052
imp 326 7053
all 7054
all 7055
spec 738 127 1866
spec 7056 112 7057
spec 7037 17 7058
spec 7026 1 7059
mp 326 7060 1866
mp 6956 7061 1866
= 1689 6957
imp 7063 89
all 7064
imp 7065 89
= 1030 1312
imp 7067 89
all 7068
imp 7069 89
imp 6975 7016
imp 7070 7071
= 2321 17
imp 7073 89
all 7074
imp 7075 89
imp 108 3251
imp 7076 7077
all 7078
+ 127 5
spec 125 127 1866
spec 7079 7080 7081
spec 7072 1 7082
= 7080 7080
spec 7064 5 1866
refl 7080
law 7086
mp 7084 7085 7087
intro 7088
mp 7066 7083 7089
mp 6962 7090 1866
mp 7009 7062 7091
= 1046 1121
imp 7093 89
all 7094
imp 7095 89
+ 1126 446
= 17 7097
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 7096 7102
imp 7103 89
imp 6265 277
imp 1116 7105
all 7106
all 7107
imp 7108 89
imp 7104 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
= 637 5799
imp 7118 89
all 7119
imp 7120 89
* 1 5799
+ 7122 127
= 5 7123
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 7121 7128
imp 7129 89
= 127 5901
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 5899 7135
imp 7136 89
= 112 5901
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 5899 7142
imp 7143 89
imp 7137 7144
imp 948 7145
all 7146
all 7147
imp 7148 89
imp 7130 7149
imp 7150 89
imp 7151 89
all 7152
imp 3394 494
imp 326 7154
all 7155
= 8 590
imp 7157 89
all 7158
imp 7159 89
imp 7160 575
imp 326 7161
all 7162
* 848 127
s 7164
= 169 7165
imp 7166 89
all 7167
imp 7168 89
* 1 7165
+ 7170 17
= 5 7171
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
imp 7169 7176
imp 7177 89
= 446 599
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 596 7183
imp 7184 89
imp 7185 613
imp 1116 7186
all 7187
all 7188
imp 7189 89
imp 7178 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 361 7195
imp 7163 7196
imp 571 7197
imp 361 450
imp 326 7199
all 7200
= 5 5505
imp 7202 89
all 7203
imp 7204 89
imp 7205 89
imp 5504 7206
imp 7207 89
= 590 767
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 764 7213
imp 7214 89
= 112 767
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 764 7220
imp 7221 89
imp 7215 7222
imp 589 7223
all 7224
all 7225
imp 7226 89
imp 7208 7227
imp 7228 89
imp 7229 89
all 7230
imp 7231 89
imp 445 7232
imp 7201 7233
imp 441 7234
all 7235
spec 629 1 1866
spec 628 5 7237
spec 7236 112 7238
spec 7198 17 7239
mp 322 7240 1866
mp 7156 7241 1866
= 6971 17
imp 7243 89
all 7244
imp 7245 89
= 113 1312
imp 7247 89
all 7248
imp 7249 89
= 128 3605
imp 7251 89
all 7252
imp 7253 89
+ 3605 1
= 7255 5
imp 7256 89
all 7257
imp 7258 89
imp 7259 710
imp 7254 7260
= 1689 17
imp 7262 89
all 7263
imp 7264 89
imp 108 7009
imp 7265 7266
all 7267
spec 125 17 1866
spec 7268 6957 7269
spec 7261 5 7270
+ 17 446
= 7272 6957
spec 7248 446 1866
+ 1 112
= 113 7275
spec 15 17 1866
spec 7276 446 7277
mp 7273 7274 7278
intro 7279
mp 7250 7271 7280
mp 7246 7281 1866
mp 117 7242 7282
= 1573 2080
imp 7284 89
all 7285
imp 7286 89
+ 2085 590
= 17 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
imp 6288 277
imp 2075 7296
all 7297
all 7298
imp 7299 89
imp 7295 7300
imp 7301 89
imp 7302 89
all 7303
imp 7304 89
imp 7305 89
all 7306
imp 7307 89
spec 7306 1 1866
imp 807 7144
imp 948 7310
all 7311
all 7312
imp 7313 89
imp 7130 7314
imp 7315 89
spec 7112 17 1866
mp 7130 1866 1866
= 446 6189
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 6187 7323
imp 7324 89
= 127 6189
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
imp 6187 7330
imp 7331 89
imp 7325 7332
imp 5374 7333
= 446 767
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 764 7339
imp 7340 89
imp 7215 7341
imp 2075 7342
all 7343
spec 7344 5 1866
spec 7334 1 7345
mp 948 7346 1866
* 380 798
s 7348
= 7 7349
imp 7350 89
all 7351
imp 7352 89
* 1 7349
+ 7354 5
= 1036 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7353 7360
imp 7361 89
imp 7362 7325
imp 5374 7363
imp 6288 7215
imp 2075 7365
all 7366
spec 7367 5 1866
spec 7364 1 7368
mp 948 7369 1866
mp 807 7370 1866
mp 7137 7347 7371
intro 7372
intro 7373
gen 7374
gen 7375
mp 7313 7318 7376
intro 7377
mp 7316 7317 7378
intro 7379
mp 7114 7309 7380
intro 7381
intro 7382
mp 7148 1866 1866
intro 7384
intro 7385
mp 7150 1866 7386
intro 7387
dne 7388
mp 7148 7383 7389
intro 7390
intro 7318
intro 7392
mp 7150 1866 7393
intro 7394
dne 7395
mp 7130 7391 7396
intro 7397
mp 7151 7398 1866
mp 7308 1866 7399
intro 7400
gen 7401
mp 7153 7283 7402
intro 7403
dne 7404
mp 7117 1866 7405
intro 7406
gen 7407
mp 7005 7092 7408
intro 7409
dne 7410
intro 7411
mp 6962 1866 1866
intro 7413
intro 7414
mp 6964 1866 7415
intro 7416
dne 7417
mp 6962 7412 7418
intro 7419
mp 6956 1866 1866
intro 7421
intro 7422
mp 6964 1866 7423
intro 7424
dne 7425
mp 6956 7420 7426
intro 7427
mp 6965 1866 1866
intro 7429
intro 7430
mp 6967 1866 7431
intro 7432
dne 7433
mp 6965 7428 7434
intro 7435
mp 326 1866 1866
intro 7437
intro 7438
mp 6967 1866 7439
intro 7440
dne 7441
mp 326 7436 7442
intro 7443
mp 6968 7444 1866
mp 6999 1866 7445
intro 7446
gen 7447
mp 6970 6986 7448
intro 7449
dne 7450
gen 7451
gen 7452
gen 7453
gen 7454
mp 791 6953 7455
intro 7456
= 169 127
imp 7458 89
all 7459
imp 7460 89
imp 774 7144
imp 7461 7462
all 7463
all 7464
imp 7465 89
all 7466
imp 7467 89
imp 361 7468
all 7469
= 25 17
imp 7471 89
all 7472
imp 7473 89
spec 7469 5 1866
spec 92 5 1866
mp 7474 7475 7476
intro 7477
= 169 636
imp 7479 89
all 7480
imp 7481 89
imp 7482 7462
all 7483
all 7484
imp 7485 89
all 7486
imp 7487 89
imp 501 7488
imp 7469 7489
all 7490
= 2 17
imp 7492 89
all 7493
imp 7494 89
imp 262 726
all 7496
all 7497
imp 7498 89
all 7499
imp 7500 89
imp 7495 7501
ind 7469
= 0 270
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 268 7508
imp 7509 89
imp 5908 7510
imp 262 7511
all 7512
all 7513
spec 7499 0 1866
= 169 17
imp 7516 89
all 7517
imp 7518 89
spec 181 5 1866
= 740 0
imp 7521 89
all 7522
imp 7523 89
imp 97 5382
imp 7524 7525
spec 5391 0 5392
spec 7526 5 7527
mp 262 7528 1866
spec 97 5 1866
mp 7495 7529 7530
mp 7519 7520 7531
intro 7532
dne 7533
intro 7534
intro 7535
gen 7536
gen 7537
mp 7514 7515 7538
intro 7539
intro 7540
mp 7502 7503 7541
mp 361 1866 1866
= 169 638
imp 7544 89
all 7545
imp 7546 89
imp 807 613
imp 7547 7548
all 7549
all 7550
imp 7551 89
all 7552
imp 7553 89
imp 6196 89
all 7555
imp 774 89
all 7557
imp 7558 89
= 798 270
imp 7560 89
all 7561
imp 7562 89
imp 7563 89
imp 268 7564
imp 7565 89
imp 7566 89
all 7567
imp 7568 89
all 7569
spec 417 446 1866
spec 7570 127 7571
spec 7559 5 7572
imp 6265 7222
imp 852 7574
all 7575
all 7576
imp 7577 89
all 7578
imp 7579 89
* 636 446
s 7581
= 169 7582
imp 7583 89
all 7584
imp 7585 89
* 1 7582
+ 7587 17
= 5 7588
imp 7589 89
all 7590
imp 7591 89
imp 7592 89
imp 7586 7593
imp 7594 89
imp 7341 7222
imp 758 7596
all 7597
all 7598
imp 7599 89
imp 7595 7600
imp 7601 89
imp 7602 89
all 7603
= 313 446
imp 7605 89
all 7606
imp 7607 89
= 59 590
imp 7609 89
all 7610
imp 7611 89
imp 3394 7612
imp 326 7613
all 7614
* 638 590
s 7616
= 169 7617
imp 7618 89
all 7619
imp 7620 89
* 1 7617
+ 7622 17
= 5 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7621 7628
imp 7629 89
= 590 800
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 797 7635
imp 7636 89
= 112 800
imp 7638 89
all 7639
imp 7640 89
imp 7641 89
imp 797 7642
imp 7643 89
imp 7637 7644
imp 948 7645
all 7646
all 7647
imp 7648 89
imp 7630 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
imp 3394 7654
imp 7615 7655
imp 7608 7656
= 313 590
imp 7658 89
all 7659
imp 7660 89
= 59 597
imp 7662 89
all 7663
imp 7664 89
imp 361 7665
imp 326 7666
all 7667
= 5 6780
imp 7669 89
all 7670
imp 7671 89
imp 7672 89
imp 6779 7673
imp 7674 89
= 597 6258
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 6256 7680
imp 7681 89
= 112 6258
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 6256 7687
imp 7688 89
imp 7682 7689
imp 589 7690
all 7691
all 7692
imp 7693 89
imp 7675 7694
imp 7695 89
imp 7696 89
all 7697
imp 7698 89
imp 7160 7699
imp 7668 7700
imp 7661 7701
all 7702
= 765 599
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 596 7708
imp 7709 89
imp 7710 613
imp 589 7711
all 7712
all 7713
imp 7714 89
imp 585 7715
imp 7716 89
imp 7717 89
all 7718
imp 7719 89
imp 361 7720
imp 578 7721
imp 571 7722
all 7723
all 7724
spec 629 5 1866
spec 7725 112 7726
spec 7703 17 7727
spec 7657 1 7728
mp 441 7729 1866
= 8 597
imp 7731 89
all 7732
imp 7733 89
imp 7734 7612
imp 326 7735
spec 7736 1 1866
mp 326 7737 1866
= 25 446
imp 7739 89
all 7740
imp 7741 89
imp 7009 108
imp 7742 7743
spec 125 1 1866
spec 124 112 7745
spec 7744 446 7746
mp 445 7747 1866
mp 1582 7748 1866
mp 7160 7738 7749
intro 7750
intro 7751
gen 7752
mp 453 7730 7753
= 2321 127
imp 7755 89
all 7756
imp 7757 89
imp 5378 108
imp 2008 7759
spec 124 590 7745
spec 7760 112 7761
* 636 597
s 7763
= 7 7764
imp 7765 89
all 7766
imp 7767 89
* 1 7764
+ 7769 5
= 765 7770
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
= 8 765
imp 7778 89
all 7779
imp 7780 89
imp 7777 7781
= 8 798
imp 7783 89
all 7784
imp 7785 89
imp 807 7786
all 7787
= 8 1036
imp 7789 89
all 7790
imp 7791 89
imp 6768 7792
all 7793
all 7794
spec 634 590 1866
spec 7795 446 7796
spec 7788 17 7797
spec 7782 1 7798
mp 6196 7799 1866
mp 7734 7762 7800
mp 7758 7801 1866
mp 445 7754 7802
imp 6288 7644
imp 4772 7804
all 7805
all 7806
imp 7807 89
all 7808
imp 7809 89
spec 7808 1 1866
= 5 446
imp 7812 89
= 740 597
imp 7814 89
all 7815
imp 7816 89
= 590 6881
imp 7818 89
all 7819
imp 7820 89
imp 7821 89
imp 6880 7822
imp 7823 89
= 127 6881
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 6880 7829
imp 7830 89
imp 7824 7831
imp 7817 7832
= 446 6258
imp 7834 89
all 7835
imp 7836 89
imp 7837 89
imp 6256 7838
imp 7839 89
imp 7682 7840
imp 1116 7841
all 7842
spec 7843 5 1866
spec 7833 1 7844
mp 758 7845 1866
* 380 1036
s 7847
= 7 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 5
= 1179 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
imp 7861 7824
imp 7817 7862
imp 6312 7682
imp 1116 7864
all 7865
spec 7866 5 1866
spec 7863 1 7867
mp 758 7868 1866
mp 6265 7869 1866
mp 7341 7846 7870
intro 7871
spec 6404 446 6405
spec 6411 446 6412
mp 852 7874 1866
mp 4261 7873 7875
mp 7813 7876 1866
mp 758 7872 7877
mp 7222 1866 7878
intro 7879
* 6 765
s 7881
= 169 7882
imp 7883 89
all 7884
imp 7885 89
* 1 7882
+ 7887 17
= 127 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7886 7893
imp 7894 89
subst 5119 5 446 1866 5121
* 848 798
s 7897
= 7 7898
imp 7899 89
all 7900
imp 7901 89
* 1 7898
+ 7903 5
= 1036 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7902 7909
imp 7910 89
* 1022 765
s 7912
= 7 7913
imp 7914 89
all 7915
imp 7916 89
* 1 7913
+ 7918 5
= 127 7919
imp 7920 89
all 7921
imp 7922 89
imp 7923 89
imp 7917 7924
imp 7925 89
= 637 7898
imp 7927 89
all 7928
imp 7929 89
+ 7903 127
= 1036 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 7930 7936
imp 7937 89
* 1022 1036
s 7939
= 1046 7940
imp 7941 89
all 7942
imp 7943 89
* 1 7940
+ 7945 446
= 1179 7946
imp 7947 89
all 7948
imp 7949 89
imp 7950 89
imp 7944 7951
imp 7952 89
= 7 7940
imp 7954 89
all 7955
imp 7956 89
+ 7945 5
= 1179 7958
imp 7959 89
all 7960
imp 7961 89
imp 7962 89
imp 7957 7963
imp 7964 89
imp 7965 3471
imp 7953 7966
* 1222 1179
s 7968
= 169 7969
imp 7970 89
all 7971
imp 7972 89
* 1 7969
+ 7974 17
= 1084 7975
imp 7976 89
all 7977
imp 7978 89
imp 7979 89
imp 7973 7980
imp 7981 89
= 7 7969
imp 7983 89
all 7984
imp 7985 89
+ 7974 5
= 1084 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7986 7992
imp 7993 89
imp 7994 104
imp 7982 7995
all 7996
* 380 1084
s 7998
= 169 7999
imp 8000 89
all 8001
imp 8002 89
* 1 7999
+ 8004 17
= 1047 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8003 8010
imp 8011 89
= 7 7999
imp 8013 89
all 8014
imp 8015 89
+ 8004 5
= 1047 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8016 8022
imp 8023 89
imp 8024 104
imp 8012 8025
all 8026
all 8027
= 1076 540
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 538 8033
imp 8034 89
= 1076 692
imp 8036 89
all 8037
imp 8038 89
imp 8039 89
imp 691 8040
imp 8041 89
imp 8042 104
imp 8035 8043
all 8044
all 8045
all 8046
spec 705 798 1866
spec 8047 765 8048
spec 8028 446 8049
spec 7997 112 8050
spec 7967 1 8051
mp 7938 8052 1866
mp 7911 8053 1866
subst 7926 112 1 8054 1866
intro 8055
* 6 1036
s 8057
= 169 8058
imp 8059 89
all 8060
imp 8061 89
* 1 8058
+ 8063 17
= 1179 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 8062 8069
imp 8070 89
subst 4456 446 5 7896 4517
subst 8071 5 446 8072 1866
mp 7911 8056 8073
subst 7895 446 5 7896 8074
mp 7222 1866 8075
intro 8076
mp 7813 7880 8077
intro 8078
dne 8079
intro 8080
intro 8081
gen 8082
gen 8083
mp 7577 7811 8084
intro 8085
intro 8086
mp 7599 1866 1866
intro 8088
intro 8089
mp 7601 1866 8090
intro 8091
dne 8092
mp 7599 8087 8093
intro 8094
mp 7595 1866 1866
intro 8096
intro 8097
mp 7601 1866 8098
intro 8099
dne 8100
mp 7595 8095 8101
intro 8102
mp 7602 8103 1866
mp 7810 1866 8104
intro 8105
gen 8106
mp 7604 7803 8107
intro 8108
dne 8109
mp 7580 1866 8110
intro 8111
gen 8112
mp 7556 7573 8113
intro 8114
dne 8115
mp 7554 1866 8116
intro 8117
gen 8118
mp 7467 7543 8119
intro 8120
dne 8121
intro 8122
= 25 168
imp 8124 89
all 8125
imp 8126 89
imp 186 108
imp 8127 8128
spec 124 193 7745
spec 8129 17 8130
spec 102 1 1866
mp 102 8131 8132
mp 501 8133 1866
mp 361 8123 8134
intro 8135
intro 8136
gen 8137
mp 7491 7542 8138
mp 7470 7478 8139
intro 8140
intro 8141
intro 8142
gen 8143
gen 8144
gen 8145
gen 8146
mp 739 7457 8147
intro 8148
+ 548 5
= 8150 446
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 691 8155
imp 8156 89
+ 548 17
= 8158 446
imp 8159 89
all 8160
imp 8161 89
imp 8162 89
imp 538 8163
imp 8164 89
= 740 7582
imp 8166 89
all 8167
imp 8168 89
* 7582 1
+ 8170 112
= 8171 590
imp 8172 89
all 8173
imp 8174 89
imp 8175 89
imp 8169 8176
imp 8177 89
= 7 7582
imp 8179 89
all 8180
imp 8181 89
+ 8170 5
= 8183 590
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
imp 8182 8188
imp 8189 89
imp 8190 4250
imp 8178 8191
* 7617 1
+ 8193 17
= 8194 597
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 7621 8199
imp 8200 89
= 7 7617
imp 8202 89
all 8203
imp 8204 89
+ 8193 5
= 8206 597
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8205 8211
imp 8212 89
imp 8213 104
imp 8201 8214
all 8215
= 662 765
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 661 8221
imp 8222 89
= 386 765
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
imp 384 8228
imp 8229 89
imp 8230 104
imp 8223 8231
all 8232
all 8233
spec 681 127 1866
spec 8234 263 8235
spec 8216 5 8236
spec 8192 1 8237
+ 7587 5
= 590 8239
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 8182 8244
imp 8245 89
imp 8246 8190
* 592 1
+ 8248 5
= 8249 597
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
imp 596 8254
imp 8255 89
imp 606 8256
all 8257
= 765 270
imp 8259 89
all 8260
imp 8261 89
imp 8262 89
imp 268 8263
imp 8264 89
= 400 765
imp 8266 89
all 8267
imp 8268 89
imp 8269 89
imp 268 8270
imp 8271 89
imp 8265 8272
all 8273
all 8274
spec 686 127 1866
spec 8275 112 8276
spec 8258 17 8277
spec 8247 5 8278
mp 547 8279 1866
mp 8165 8238 8280
spec 8247 1 8278
mp 699 8282 1866
mp 8157 8281 8283
intro 8284
intro 8285
gen 8286
gen 8287
gen 8288
gen 8289
gen 8290
mp 706 8149 8291
intro 8292
mp 268 1866 1866
intro 8294
intro 8295
mp 276 1866 8296
intro 8297
dne 8298
mp 268 1866 8299
mp 274 1866 1866
intro 8301
intro 8302
mp 276 1866 8303
intro 8304
dne 8305
spec 8160 1 1866
* 506 5
+ 8308 17
= 8309 1
subst 4521 127 270 1866 4661
= 8309 42
= 548 539
spec 66 264 1866
spec 8313 1 8314
refl 400
law 8316
subst 8312 399 269 8315 8317
subst 8310 270 127 8311 8318
mp 401 8307 8319
intro 8320
mp 8162 1866 8321
intro 8322
gen 8323
mp 273 8306 8324
intro 8325
dne 8326
mp 404 8300 8327
intro 8328
intro 8329
gen 8330
gen 8331
gen 8332
gen 8333
mp 687 8293 8334
intro 8335
imp 648 89
all 8337
+ 643 17
= 644 8339
= 4636 7275
imp 8341 3403
spec 4645 17 4646
spec 8342 643 8343
+ 5003 127
= 8345 1
+ 4991 112
+ 5003 112
= 8347 8348
imp 361 4250
imp 121 8350
spec 214 5 1866
spec 8351 1 8352
= 740 638
imp 8354 89
all 8355
imp 8356 89
= 637 848
imp 8358 89
all 8359
imp 8360 89
+ 952 112
= 8362 590
+ 4991 127
= 8364 590
imp 8365 204
imp 8363 8366
imp 8361 8367
= 1046 1022
imp 8369 89
all 8370
imp 8371 89
+ 1120 127
= 8373 597
* 848 1
+ 8375 446
= 8376 597
imp 8377 204
imp 8374 8378
imp 8372 8379
all 8380
= 1573 1222
imp 8382 89
all 8383
imp 8384 89
+ 2079 446
= 8386 765
* 1022 1
+ 8388 17
= 8389 765
imp 8390 204
imp 8387 8391
imp 8385 8392
all 8393
all 8394
= 637 1187
imp 8396 89
all 8397
imp 8398 89
+ 1223 112
= 8400 798
* 1222 1
+ 8402 17
= 8403 798
imp 8404 204
imp 8401 8405
imp 8399 8406
all 8407
all 8408
all 8409
= 644 1036
= 647 1036
imp 8412 204
imp 8411 8413
imp 642 8414
all 8415
all 8416
all 8417
all 8418
spec 656 446 1866
spec 8419 127 8420
spec 8410 17 8421
spec 8395 112 8422
spec 8381 1 8423
spec 8368 5 8424
mp 8357 8425 1866
mp 648 8426 1866
mp 645 8427 1866
mp 108 8353 8428
= 1046 848
imp 8430 89
all 8431
imp 8432 89
= 8345 590
= 8347 590
imp 8435 361
imp 8434 8436
imp 8433 8437
= 1573 1022
imp 8439 89
all 8440
imp 8441 89
+ 1120 446
= 8443 597
+ 8375 127
= 8445 597
imp 8446 204
imp 8444 8447
imp 8442 8448
all 8449
= 1023 1222
imp 8451 89
all 8452
imp 8453 89
+ 2079 590
= 8455 765
imp 8456 8391
imp 8454 8457
all 8458
all 8459
spec 8410 112 8421
spec 8460 17 8461
spec 8450 5 8462
spec 8438 1 8463
mp 642 8464 1866
mp 645 8465 1866
mp 648 8466 1866
mp 204 8429 8467
subst 5119 5 1 8468 5121
subst 1484 1 5 8469 2060
refl 8339
law 8471
subst 8349 5 1 8470 8472
= 1 8362
refl 647
law 8475
subst 8474 647 446 1866 8476
subst 4505 647 8339 8473 8477
subst 8346 446 8339 8478 1866
mp 8340 8344 8479
mp 3402 1866 8480
intro 8481
gen 8482
mp 8338 1866 8483
intro 8484
dne 8485
mp 37 1866 8486
intro 8487
gen 8488
mp 665 1866 8489
intro 8490
dne 8491
intro 8492
mp 673 1866 1866
intro 8494
intro 8495
mp 675 1866 8496
intro 8497
dne 8498
mp 673 8493 8499
intro 8500
mp 384 1866 1866
intro 8502
intro 8503
mp 675 1866 8504
intro 8505
dne 8506
mp 384 8501 8507
intro 8508
mp 676 8509 1866
intro 8510
mp 666 1866 1866
intro 8512
intro 8513
mp 668 1866 8514
intro 8515
dne 8516
mp 666 8511 8517
intro 8518
mp 661 1866 1866
intro 8520
intro 8521
mp 668 1866 8522
intro 8523
dne 8524
mp 661 8519 8525
intro 8526
mp 669 8527 1866
intro 8528
intro 8529
gen 8530
gen 8531
gen 8532
gen 8533
mp 682 8336 8534
intro 8535
s 8345
+ 8537 1
= 8538 8345
imp 8539 89
all 8540
imp 8541 89
spec 181 644 1866
+ 8362 1
= 8544 8345
imp 8545 89
all 8546
imp 8547 89
= 8538 8362
imp 8549 89
all 8550
imp 8551 89
+ 5550 446
s 8553
+ 8554 1
* 848 17
+ 8556 127
= 8555 8557
imp 8558 89
all 8559
imp 8560 89
+ 8557 1
= 8562 5
imp 8563 89
all 8564
imp 8565 89
= 8555 5
imp 8567 89
all 8568
imp 8569 89
imp 8566 8570
imp 8561 8571
* 1022 127
+ 8573 590
s 8574
+ 8575 1
= 8576 17
imp 8577 89
all 8578
imp 8579 89
= 8576 5
imp 8581 89
all 8582
imp 8583 89
imp 108 8584
imp 8580 8585
all 8586
s 644
spec 125 8588 1866
spec 8587 647 8589
spec 8572 644 8590
+ 5003 638
+ 8592 1
= 8593 8362
imp 8594 89
all 8595
imp 8596 89
= 8538 8592
imp 8598 89
all 8599
imp 8600 89
+ 5550 848
= 8555 8602
imp 8603 89
all 8604
imp 8605 89
+ 8602 1
= 8607 5
imp 8608 89
all 8609
imp 8610 89
imp 8611 8570
imp 8606 8612
+ 643 636
spec 8587 8614 8589
spec 8613 647 8615
+ 5003 636
+ 8617 1
= 8618 8592
imp 8619 89
all 8620
imp 8621 89
= 8538 8617
imp 8623 89
all 8624
imp 8625 89
+ 5550 638
= 8555 8627
imp 8628 89
all 8629
imp 8630 89
+ 8627 1
= 8632 5
imp 8633 89
all 8634
imp 8635 89
imp 8636 8570
imp 8631 8637
+ 643 380
spec 8587 8639 8589
spec 8638 8614 8640
= 8588 8639
= 8537 1
imp 8643 8570
spec 110 8588 1866
spec 8644 8639 8645
= 1 8617
addS 643 112
law 8648
refl 8639
law 8650
subst 8647 8639 8588 8649 8651
mp 8642 8646 8652
mp 8626 8641 8653
+ 5003 1
= 8655 5003
imp 8656 89
all 8657
imp 8658 89
+ 5550 1
= 8660 5550
imp 8661 89
all 8662
imp 8663 89
+ 5550 5
= 8632 8665
imp 8666 89
all 8667
imp 8668 89
imp 3389 8669
imp 8664 8670
+ 8573 1
= 8672 8573
imp 8673 89
all 8674
imp 8675 89
+ 8573 17
+ 8677 1
+ 8573 5
= 8678 8679
imp 8680 89
all 8681
imp 8682 89
imp 108 8683
imp 8676 8684
all 8685
+ 6583 1
= 8687 112
imp 8688 89
all 8689
imp 8690 89
+ 6583 17
+ 8692 1
= 8693 135
imp 8694 89
all 8695
imp 8696 89
imp 108 8697
imp 8691 8698
all 8699
all 8700
spec 144 643 1866
spec 8701 643 8702
spec 8686 380 8703
spec 8671 636 8704
spec 92 643 1866
mp 8659 8705 8706
mp 642 8707 1866
mp 8622 8654 8708
mp 8601 8616 8709
+ 952 1
= 8711 8362
imp 8712 89
all 8713
imp 8714 89
= 8593 952
imp 8716 89
all 8717
imp 8718 89
= 8607 8556
imp 8720 89
all 8721
imp 8722 89
+ 8556 1
= 8724 5
imp 8725 89
all 8726
imp 8727 89
imp 8728 8611
imp 8723 8729
+ 8573 1022
+ 8731 1
= 8732 17
imp 8733 89
all 8734
imp 8735 89
= 8732 5
imp 8737 89
all 8738
imp 8739 89
imp 108 8740
imp 8736 8741
all 8742
spec 125 8614 1866
spec 8743 646 8744
spec 8730 647 8745
* 638 168
+ 8747 1
= 8748 952
imp 8749 89
all 8750
imp 8751 89
= 8593 8747
imp 8753 89
all 8754
imp 8755 89
* 848 380
= 8607 8757
imp 8758 89
all 8759
imp 8760 89
+ 8757 1
= 8762 5
imp 8763 89
all 8764
imp 8765 89
imp 8766 8611
imp 8761 8767
* 636 6
spec 8743 8769 8744
spec 8768 646 8770
= 8614 8769
= 8592 1
imp 8773 8611
spec 110 8614 1866
spec 8774 8769 8775
= 1 8747
mulS 636 5
law 8778
refl 8769
law 8780
subst 8777 8769 8614 8779 8781
mp 8772 8776 8782
mp 8756 8771 8783
= 8762 1120
imp 8785 89
all 8786
imp 8787 89
imp 5382 8788
imp 5549 8789
= 1023 1022
imp 8791 89
all 8792
imp 8793 89
* 1022 17
+ 8795 1
= 8796 2079
imp 8797 89
all 8798
imp 8799 89
imp 108 8800
imp 8794 8801
all 8802
* 1222 17
+ 8804 1
= 8805 148
imp 8806 89
all 8807
imp 8808 89
imp 108 8809
imp 1776 8810
all 8811
all 8812
spec 157 636 1866
spec 8813 636 8814
spec 8803 6 8815
spec 8790 1 8816
mp 5545 8817 5584
mp 186 8818 1866
mp 8752 8784 8819
mp 8719 8746 8820
= 647 647
spec 8713 17 1866
mp 8822 8823 8476
intro 8824
mp 8715 8821 8825
mp 8597 8710 8826
mp 8552 8591 8827
= 647 644
= 8362 1
imp 8830 8566
spec 110 647 1866
spec 8831 644 8832
= 1 8345
refl 644
law 8835
subst 8834 644 446 1866 8836
subst 8830 446 644 8837 1866
mp 8829 8833 8838
mp 8548 8828 8839
mp 8542 8543 8840
intro 8841
imp 204 89
spec 236 1 1866
spec 235 5 8844
mp 8843 8845 1866
mp 186 8842 8846
intro 8847
dne 8848
intro 8849
intro 8850
intro 8851
gen 8852
gen 8853
gen 8854
gen 8855
gen 8856
gen 8857
mp 657 8536 8858
intro 8859
+ 5 269
= 8861 127
spec 7740 269 1866
* 5 506
+ 17 8864
= 8865 1
= 25 42
spec 15 5 1866
spec 8867 269 8868
subst 8866 270 127 8311 8869
mp 8862 8863 8870
intro 8871
mp 7742 1866 8872
intro 8873
gen 8874
mp 273 8306 8875
intro 8876
dne 8877
intro 8878
gen 8879
gen 8880
gen 8881
gen 8882
mp 635 8860 8883
intro 8884
= 7 127
imp 8886 89
all 8887
imp 8888 89
* 6 446
s 8890
* 8891 1
* 7582 17
s 8893
= 8892 8894
imp 8895 89
all 8896
imp 8897 89
imp 8889 8898
all 8899
imp 8900 89
all 8901
imp 204 450
imp 326 8903
all 8904
* 6 590
s 8906
* 8907 1
* 6183 17
s 8909
= 8908 8910
imp 8911 89
all 8912
imp 8913 89
imp 501 8914
all 8915
imp 8916 89
all 8917
imp 8918 89
imp 8905 8919
imp 441 8920
spec 520 17 1866
spec 8921 5 8922
mp 571 8923 1866
mp 578 8924 1866
+ 7587 112
= 5 8926
imp 8927 89
all 8928
imp 8929 89
imp 8930 89
imp 8169 8931
imp 8932 89
imp 774 7222
imp 758 8934
all 8935
all 8936
imp 8937 89
imp 8933 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
s 8308
* 505 446
+ 8945 17
* 8944 8946
+ 446 8947
= 8948 540
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
imp 538 8953
imp 8954 89
* 7617 112
s 8956
* 7616 597
+ 8958 127
* 8957 8959
+ 597 8960
= 8961 599
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
imp 596 8966
imp 8967 89
imp 606 8968
imp 589 8969
all 8970
all 8971
imp 8972 89
imp 8955 8973
imp 8974 89
s 399
* 263 127
+ 8977 5
* 8976 8978
+ 127 8979
spec 8941 8980 1866
= 25 505
imp 8982 89
all 8983
imp 8984 89
imp 121 6410
spec 175 5 1866
spec 8986 263 8987
= 128 505
imp 8989 89
all 8990
imp 8991 89
imp 7009 121
imp 1493 8993
= 128 17
imp 8995 89
all 8996
imp 8997 89
imp 108 710
imp 8998 8999
all 9000
spec 125 5 1866
spec 9001 112 9002
spec 8994 263 9003
mp 1455 9004 1866
+ 6082 1
= 9006 505
imp 9007 89
all 9008
imp 9009 89
= 128 6082
imp 9011 89
all 9012
imp 9013 89
* 51 446
= 1689 9015
imp 9016 89
all 9017
imp 9018 89
+ 9015 1
= 9020 5
imp 9021 89
all 9022
imp 9023 89
imp 9024 7009
imp 9019 9025
= 1030 17
imp 9027 89
all 9028
imp 9029 89
imp 108 7016
imp 9030 9031
all 9032
spec 125 112 1866
spec 9033 5678 9034
spec 9026 263 9035
= 112 5678
imp 3471 7009
spec 110 112 1866
spec 9038 5678 9039
= 1 6082
spec 56 112 1866
refl 5678
law 9043
subst 9041 5678 112 9042 9044
mp 9037 9040 9045
mp 9014 9036 9046
= 128 127
imp 9048 89
all 9049
imp 9050 89
= 9020 643
imp 9052 89
all 9053
imp 9054 89
imp 7009 9055
imp 5130 9056
= 313 638
imp 9058 89
all 9059
imp 9060 89
+ 5270 1
= 9062 952
imp 9063 89
all 9064
imp 9065 89
imp 108 9066
imp 9061 9067
all 9068
= 9062 148
imp 9070 89
all 9071
imp 9072 89
imp 108 9073
imp 571 9074
all 9075
all 9076
spec 157 51 1866
spec 9077 168 9078
spec 9069 112 9079
spec 9057 112 9080
mp 5126 9081 5139
spec 92 112 1866
mp 9051 9082 9083
mp 9010 9047 9084
mp 8992 9005 9085
mp 8985 8988 9086
mp 538 1866 9087
* 1 8978
+ 9089 127
* 9090 264
+ 9091 5
= 8980 9092
spec 8950 9090 1866
s 548
* 9095 8946
+ 446 9096
* 1 8946
+ 9098 446
* 9099 506
+ 9100 17
= 9097 9101
s 8170
* 7581 590
+ 9104 5
* 9103 9105
+ 590 9106
* 1 9105
+ 9108 590
* 9109 7582
+ 9110 5
= 9107 9111
all 9112
s 8193
* 7616 17
+ 9115 5
* 9114 9116
+ 17 9117
* 1 9116
+ 9119 17
* 9120 7617
+ 9121 5
= 9118 9122
all 9123
all 9124
spec 533 263 1866
spec 9125 127 9126
spec 9113 5 9127
spec 9102 1 9128
mp 9093 9094 9129
intro 9130
mp 8952 9088 9131
intro 9132
mp 8955 1866 9133
= 8248 8960
imp 9135 89
all 9136
imp 9137 89
* 6743 1
= 9139 5
imp 9140 89
all 9141
imp 9142 89
+ 765 5
= 9144 6780
imp 9145 89
all 9146
imp 9147 89
imp 9148 89
imp 6779 9149
imp 9150 89
imp 9143 9151
imp 6787 9152
+ 9104 112
* 8894 9154
= 169 6789
imp 9156 89
all 9157
imp 9158 89
+ 6794 17
= 798 9160
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 9159 9165
imp 9166 89
* 6789 1
= 9168 5
imp 9169 89
all 9170
imp 9171 89
+ 798 5
= 9173 9160
imp 9174 89
all 9175
imp 9176 89
imp 9177 89
imp 9159 9178
imp 9179 89
imp 9172 9180
imp 9167 9181
all 9182
= 169 7349
imp 9184 89
all 9185
imp 9186 89
+ 7354 17
= 1036 9188
imp 9189 89
all 9190
imp 9191 89
imp 9192 89
imp 9187 9193
imp 9194 89
* 7349 1
= 9196 5
imp 9197 89
all 9198
imp 9199 89
+ 1036 5
= 9201 9188
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
imp 9187 9206
imp 9207 89
imp 9200 9208
imp 9195 9209
all 9210
all 9211
= 1179 540
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
imp 538 9217
imp 9218 89
+ 1179 5
= 9220 540
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 538 9225
imp 9226 89
imp 552 9227
imp 9219 9228
all 9229
all 9230
all 9231
spec 566 590 1866
spec 9232 446 9233
spec 9212 5 9234
spec 9183 1 9235
spec 9153 9155 9236
mp 606 9237 1866
= 8248 8957
imp 9239 89
all 9240
imp 9241 89
* 848 597
s 9243
* 9244 127
s 9245
= 9139 9246
imp 9247 89
all 9248
imp 9249 89
* 9246 5
= 9139 9251
imp 9252 89
all 9253
imp 9254 89
imp 9250 9255
= 9168 17
imp 9257 89
all 9258
imp 9259 89
= 9168 69
imp 9261 89
all 9262
imp 9263 89
imp 9260 9264
all 9265
spec 346 8891 1866
spec 9266 8894 9267
spec 9256 9154 9268
= 7 590
imp 9270 89
all 9271
imp 9272 89
* 6 597
s 9274
* 9275 1
= 9276 9246
imp 9277 89
all 9278
imp 9279 89
imp 9273 9280
spec 9281 5 1866
mp 589 9282 1866
mp 9242 9269 9283
mp 9138 9238 9284
intro 9285
intro 9286
gen 9287
gen 9288
mp 8972 9134 9289
intro 9290
mp 8975 8981 9291
intro 9292
mp 8943 1866 9293
intro 9294
gen 9295
mp 8902 8925 9296
intro 9297
dne 9298
intro 9299
intro 9300
intro 9301
gen 9302
gen 9303
gen 9304
gen 9305
mp 630 8885 9306
intro 9307
mp 538 1866 1866
intro 9309
intro 9310
mp 546 1866 9311
intro 9312
dne 9313
mp 538 1866 9314
mp 544 1866 1866
intro 9316
intro 9317
mp 546 1866 9318
intro 9319
dne 9320
+ 590 17
= 9322 8926
imp 9323 89
all 9324
imp 9325 89
= 8170 17
imp 9327 89
all 9328
+ 7622 127
= 1583 9330
imp 9331 89
all 9332
imp 9333 89
* 8 7582
+ 9335 112
= 9322 9336
spec 9332 8 1866
* 18 7617
+ 9339 127
= 7275 9340
* 5 7582
+ 9342 112
subst 4342 590 9343 1866 4451
* 17 7617
+ 9345 127
+ 9346 1
= 9347 9340
* 7617 5
= 1 9349
refl 8170
law 9351
subst 9350 8170 17 1866 9352
subst 5005 17 8170 9353 5013
+ 9346 9349
= 9355 1
* 127 446
* 1 9357
* 5 9357
+ 3496 112
+ 9359 9360
+ 5 9361
+ 4453 9362
+ 9358 9363
+ 1 9364
= 1 9340
= 9340 1
+ 9359 3496
+ 5 9368
+ 4453 9369
+ 9358 9370
+ 1 9371
+ 9372 112
* 446 590
* 5 9374
* 17 9374
+ 9376 3498
+ 17 9377
+ 4175 9378
+ 9375 9379
+ 5 9380
+ 9381 127
= 9382 1
+ 9371 112
+ 1 9384
+ 9380 127
+ 5 9386
= 9387 8
= 9386 1
+ 9370 112
+ 9358 9390
+ 9379 127
+ 9375 9392
+ 9375 1
= 9393 9394
= 9392 1
+ 9369 112
+ 4453 9397
+ 9378 127
+ 4175 9399
+ 4175 1
= 9400 9401
= 9399 1
+ 9368 112
+ 5 9404
+ 9377 127
+ 17 9406
= 9407 25
+ 9377 1
+ 3498 1
+ 9376 9410
= 9409 9411
* 590 597
* 112 9413
+ 9414 5
+ 9415 1
+ 9414 8
= 9416 9417
all 9418
spec 23 9359 1866
spec 9419 3496 9420
spec 9412 112 9421
refl 9405
law 9423
subst 9408 9404 9361 9422 9424
+ 9378 1
+ 17 9409
= 9426 9427
+ 112 8
= 159 9429
all 9430
spec 23 5 1866
spec 9431 9368 9432
spec 9428 112 9433
subst 9403 9405 9362 9425 9434
refl 9398
law 9436
subst 9402 9397 9362 9435 9437
+ 9379 1
+ 4175 9426
= 9439 9440
+ 4177 5
+ 9442 1
+ 4177 8
= 9443 9444
all 9445
spec 23 4453 1866
spec 9446 9369 9447
spec 9441 112 9448
subst 9396 9398 9363 9438 9449
refl 9391
law 9451
subst 9395 9390 9363 9450 9452
+ 9380 1
+ 9375 9439
= 9454 9455
* 17 9413
+ 9457 5
+ 9458 1
+ 9457 8
= 9459 9460
all 9461
spec 23 9358 1866
spec 9462 9370 9463
spec 9456 112 9464
subst 9389 9391 9364 9453 9465
refl 9385
law 9467
subst 9388 9384 9364 9466 9468
+ 9381 1
+ 5 9454
= 9470 9471
spec 23 1 1866
spec 22 9371 9473
spec 9472 112 9474
subst 9383 9385 9365 9469 9475
= 9340 4636
= 9339 1
+ 9357 446
+ 51 9479
* 13 9480
+ 5 17
+ 9374 590
+ 51 9483
* 9482 9484
= 9485 1
+ 9358 4453
+ 1 9487
+ 9488 9369
+ 9375 4175
+ 5 9490
+ 9491 9378
= 9492 1
+ 9487 9369
+ 1 9494
+ 9490 9378
+ 5 9496
= 9497 8
+ 9490 1
+ 9375 9401
= 9499 9500
spec 9462 4453 9463
spec 9501 9369 9502
refl 9495
law 9504
subst 9498 9494 9371 9503 9505
+ 9491 1
+ 5 9499
= 9507 9508
spec 22 9487 9473
spec 9509 9369 9510
subst 9493 9495 9372 9506 9511
* 1 9480
* 5 9480
+ 9513 9514
* 5 9484
* 17 9484
+ 9516 9517
= 9518 1
+ 9488 9514
+ 9491 9517
= 9521 9507
= 9517 1
* 5 51
* 5 9479
+ 9524 9525
* 17 51
* 17 9483
+ 9527 9528
= 9529 1
+ 5 9525
+ 17 9528
= 9532 25
+ 9374 1
* 17 9534
+ 9376 70
= 9535 9536
* 112 8
+ 148 335
= 9538 9539
all 9540
spec 74 5 1866
spec 9541 9357 9542
spec 9537 446 9543
refl 9531
law 9545
subst 9533 9525 9368 9544 9546
+ 1 9528
= 9529 9548
spec 53 5 1866
refl 9526
law 9551
subst 9549 9524 5 9550 9552
subst 9530 9531 9369 9547 9553
* 17 313
+ 9527 70
= 9555 9556
spec 9541 51 9542
spec 9557 9479 9558
subst 9523 9526 9369 9554 9559
refl 9520
law 9561
subst 9522 9514 9369 9560 9562
+ 1 9517
= 9518 9564
= 9516 1
* 1 9479
+ 52 9567
* 5 9483
+ 9524 9569
= 9570 1
+ 1 9567
+ 5 9569
= 9573 8
* 5 9534
+ 9375 59
= 9575 9576
spec 74 1 1866
spec 73 9357 9578
spec 9577 446 9579
refl 9572
law 9581
subst 9574 9567 9487 9580 9582
+ 1 9569
= 9570 9584
spec 53 1 1866
refl 9568
law 9587
subst 9585 52 1 9586 9588
subst 9571 9572 9488 9583 9589
* 5 313
+ 9524 59
= 9591 9592
spec 73 51 9578
spec 9593 9479 9594
subst 9566 9568 9488 9590 9595
refl 9515
law 9597
subst 9565 9513 9488 9596 9598
subst 9519 9520 9489 9563 9599
* 9482 1
+ 59 70
= 9601 9602
spec 80 1 1866
spec 79 5 9604
spec 9603 9480 9605
subst 9486 9515 9489 9600 9606
subst 9486 9489 9372 9512 9607
* 13 7582
* 9482 7617
= 9610 9601
= 7617 1
+ 9479 51
+ 9483 51
= 9614 1
+ 51 446
+ 9357 9616
+ 9374 313
+ 51 9534
= 9618 9619
+ 9413 8
+ 9413 1
+ 5 9622
= 9621 9623
all 9624
spec 34 9357 1866
spec 9625 51 9626
spec 9620 446 9627
+ 446 51
+ 9357 9629
+ 590 51
+ 9374 9631
= 9632 9534
spec 2870 51 2871
refl 9630
law 9635
subst 9633 9629 9616 9634 9636
+ 9483 1
+ 9374 1030
= 9638 9639
+ 9413 5
+ 9641 1
= 9642 9621
all 9643
spec 23 9357 1866
spec 9644 446 9645
spec 9640 51 9646
subst 9615 9630 9617 9637 9647
subst 9615 9617 9480 9628 9648
s 9479
= 1 9614
+ 9479 0
s 9652
+ 9483 0
s 9654
= 9655 193
add0 9479
law 9657
refl 9653
law 9659
subst 9656 9652 9479 9658 9660
addS 9479 0
law 9662
subst 9615 9653 9650 9661 9663
refl 9613
law 9665
subst 9651 9613 9650 9664 9666
= 7617 193
= 7616 1
+ 51 127
* 9670 446
* 9616 590
= 9672 1
+ 446 9357
spec 2870 9357 2871
+ 9015 9357
* 51 590
+ 9677 9374
+ 1 9374
= 9678 9679
spec 56 446 1866
refl 9676
law 9682
subst 9680 9015 446 9681 9683
* 9616 1
* 446 1
+ 55 9686
= 9685 9687
+ 51 5
* 9689 1
+ 55 59
= 9690 9691
all 9692
spec 80 51 1866
spec 9693 127 9694
spec 9688 446 9695
subst 9673 9676 9674 9684 9696
subst 9673 9674 9479 9675 9697
= 7616 3489
= 638 1
+ 127 51
= 1689 4641
spec 15 127 1866
spec 9702 51 9703
= 1 9629
= 9629 1
+ 127 0
s 9707
+ 446 0
s 9709
= 9710 193
add0 127
law 9712
refl 9708
law 9714
subst 9711 9707 127 9713 9715
addS 127 0
law 9717
subst 9706 9708 636 9716 9718
refl 9701
law 9720
subst 9705 9701 636 9719 9721
subst 9700 9701 9670 9704 9722
refl 7581
law 9724
subst 9699 636 9670 9723 9725
subst 9669 9671 9479 9698 9726
refl 7582
law 9728
subst 9668 7581 9479 9727 9729
subst 9612 9650 9613 9667 9730
subst 9612 9613 9480 9649 9731
refl 9609
law 9733
subst 9611 7582 9480 9732 9734
= 9339 7622
spec 8867 1 8868
refl 9335
law 9738
subst 9736 8 13 9737 9739
subst 9478 9609 9481 9735 9740
subst 9478 9481 9372 9608 9741
refl 9336
law 9743
subst 9477 9335 9372 9742 9744
subst 9367 9373 9365 9476 9745
subst 9366 9336 9365 9746 9744
+ 9362 9488
+ 3498 127
+ 9376 9749
+ 17 9750
+ 9751 9491
= 9752 1
+ 4453 9361
+ 9358 9754
+ 1 9755
+ 5 9756
+ 4175 9750
+ 9375 9758
+ 5 9759
+ 17 9760
= 9761 1
+ 5 9755
+ 1 9763
+ 17 9759
+ 5 9765
= 9766 8
= 9765 1
+ 5 9754
+ 9358 9769
+ 17 9758
+ 9375 9771
= 9772 9394
+ 17 9401
+ 4175 25
= 9774 9775
+ 5 113
= 9429 9777
all 9778
spec 34 5 1866
spec 9779 4453 9780
spec 9776 9361 9781
refl 9770
law 9783
subst 9773 9769 9363 9782 9784
+ 17 9394
+ 9375 25
= 9786 9787
spec 9779 9358 9780
spec 9788 9754 9789
subst 9768 9770 9364 9785 9790
refl 9764
law 9792
subst 9767 9763 9364 9791 9793
spec 9779 1 9780
spec 32 9755 9795
subst 9762 9764 9365 9794 9796
+ 9361 9488
+ 5 9798
+ 9750 9491
+ 17 9800
= 9801 25
= 9800 1
+ 4453 9360
+ 9358 9804
+ 1 9805
+ 9359 9806
+ 4175 9749
+ 9375 9808
+ 5 9809
+ 9376 9810
= 9811 1
+ 9359 9805
+ 1 9813
+ 9376 9809
+ 5 9815
= 9816 8
= 9815 1
+ 9359 9804
+ 9358 9819
+ 9376 9808
+ 9375 9821
= 9822 9394
+ 9376 9401
+ 9376 1
+ 4175 9825
= 9824 9826
+ 9414 1
+ 5 9828
= 9417 9829
all 9830
spec 34 9359 1866
spec 9831 4453 9832
spec 9827 9360 9833
refl 9820
law 9835
subst 9823 9819 9754 9834 9836
+ 9376 9394
+ 9375 9825
= 9838 9839
spec 9831 9358 9832
spec 9840 9804 9841
subst 9818 9820 9755 9837 9842
refl 9814
law 9844
subst 9817 9813 9755 9843 9845
+ 9376 8
+ 5 9825
= 9847 9848
spec 9831 1 9832
spec 9849 9805 9850
subst 9812 9814 9756 9846 9851
+ 9360 9488
+ 9359 9853
+ 9749 9491
+ 9376 9855
= 9856 9825
= 9855 1
+ 4453 112
+ 9358 9859
+ 1 9860
+ 3496 9861
+ 4175 127
+ 9375 9863
+ 5 9864
+ 3498 9865
= 9866 1
+ 3496 9860
+ 1 9868
+ 3498 9864
+ 5 9870
= 9871 8
= 9870 1
+ 3496 9859
+ 9358 9874
+ 3498 9863
+ 9375 9876
= 9877 9394
+ 3498 9401
+ 4175 9410
= 9879 9880
* 112 597
+ 9882 8
+ 9882 1
+ 5 9884
= 9883 9885
all 9886
spec 34 3496 1866
spec 9887 4453 9888
spec 9881 112 9889
refl 9875
law 9891
subst 9878 9874 9804 9890 9892
+ 3498 9394
+ 9375 9410
= 9894 9895
spec 9887 9358 9888
spec 9896 9859 9897
subst 9873 9875 9805 9893 9898
refl 9869
law 9900
subst 9872 9868 9805 9899 9901
+ 3498 8
+ 5 9410
= 9903 9904
spec 9887 1 9888
spec 9905 9860 9906
subst 9867 9869 9806 9902 9907
+ 112 9488
+ 3496 9909
+ 127 9491
+ 3498 9911
= 9912 9410
= 9911 1
+ 112 9487
+ 1 9915
+ 127 9490
+ 5 9917
= 9918 8
= 9917 1
+ 112 4453
+ 9358 9921
+ 127 4175
+ 9375 9923
= 9924 9394
= 128 4636
spec 15 112 1866
spec 9926 4453 9927
refl 9922
law 9929
subst 9925 9921 9859 9928 9930
+ 127 9394
+ 9375 128
= 9932 9933
+ 446 8
+ 5 1689
= 9935 9936
all 9937
spec 34 112 1866
spec 9938 9358 9939
spec 9934 4453 9940
subst 9920 9922 9860 9931 9941
refl 9916
law 9943
subst 9919 9915 9860 9942 9944
+ 127 8
+ 5 128
= 9946 9947
spec 9938 1 9939
spec 9948 9487 9949
subst 9914 9916 9861 9945 9950
refl 9910
law 9952
subst 9913 9909 9861 9951 9953
+ 9749 1
+ 3498 128
= 9955 9956
+ 9882 5
+ 9958 1
= 9959 9883
all 9960
spec 23 3496 1866
spec 9961 112 9962
spec 9957 9488 9963
subst 9858 9910 9862 9954 9964
subst 9858 9862 9806 9908 9965
refl 9854
law 9967
subst 9857 9853 9806 9966 9968
+ 9750 1
+ 9376 9955
= 9970 9971
spec 9419 9360 9420
spec 9972 9488 9973
subst 9803 9854 9807 9969 9974
subst 9803 9807 9756 9852 9975
refl 9799
law 9977
subst 9802 9798 9756 9976 9978
+ 9751 1
+ 17 9970
= 9980 9981
spec 9431 9361 9432
spec 9982 9488 9983
subst 9753 9799 9757 9979 9984
subst 9753 9757 9365 9797 9985
+ 9362 8170
+ 9751 9349
= 9988 9980
= 9349 1
* 9480 1
* 9484 5
= 9992 1
* 9479 1
+ 55 9994
* 9483 5
+ 244 9996
= 9997 1
+ 1 9994
+ 5 9996
= 10000 8
= 9996 1
* 9357 1
+ 10003 9686
* 9374 5
+ 10005 4183
= 10006 1
+ 9358 9686
+ 9375 4183
= 10009 9394
spec 3490 1 3491
refl 10008
law 10012
subst 10010 9686 4453 10011 10013
+ 1 4183
= 10006 10015
= 10005 1
* 127 4453
* 446 4175
= 10019 1
* 3203 446
* 3496 1
* 5 9686
= 10022 10023
spec 85 127 3200
spec 10024 446 10025
* 127 1
* 10027 446
* 3509 590
= 10029 3489
= 9686 4453
spec 66 127 1866
spec 10031 1 10032
refl 10028
law 10034
subst 10030 10027 3203 10033 10035
= 1 10029
* 3509 1
* 446 59
= 10038 10039
* 4183 1
* 590 59
= 10041 10042
all 10043
spec 86 127 1866
spec 10044 1 10045
spec 10040 446 10046
subst 10037 10028 10018 10047 10035
subst 10020 10028 10021 10036 10048
subst 10020 10021 9358 10026 10049
* 127 9686
* 446 4183
= 10052 9686
refl 10051
law 10054
subst 10053 9686 4453 10011 10055
* 9374 1
* 446 3463
= 10057 10058
spec 10044 446 10045
spec 10059 1 10060
subst 10017 10051 10018 10056 10061
subst 10017 10018 9358 10050 10062
refl 10004
law 10064
subst 10016 10003 9358 10063 10065
subst 10007 10008 9487 10014 10066
* 9483 1
+ 10057 3463
= 10068 10069
* 9641 1
* 9413 1
+ 10072 59
= 10071 10073
all 10074
spec 80 9357 1866
spec 10075 446 10076
spec 10070 1 10077
subst 10002 10004 9487 10067 10078
refl 9999
law 10080
subst 10001 9994 9487 10079 10081
+ 1 9996
= 9997 10083
spec 56 1 1866
refl 9995
law 10086
subst 10084 55 1 10085 10087
subst 9998 9999 9488 10082 10088
* 9484 1
+ 55 10068
= 10090 10091
spec 9693 9479 9694
spec 10092 1 10093
subst 9993 9995 9488 10089 10094
= 9349 64
subst 10096 7582 9480 9732 9352
subst 9990 9991 9488 10095 10097
refl 9987
law 10099
subst 9989 8170 9488 10098 10100
+ 1 9349
= 9355 10102
= 9346 1
= 9346 4636
= 9345 1
= 9345 70
refl 9342
law 10108
subst 10107 7582 9480 9732 10109
subst 10106 9514 9369 9560 10110
refl 9343
law 10112
subst 10105 9342 9369 10111 10113
subst 10104 9397 9362 9435 10114
+ 9343 8170
refl 10116
law 10117
subst 10103 9343 9362 10115 10118
subst 9356 9987 9748 10101 10119
subst 9356 9748 9365 9986 10120
subst 9356 9365 9336 9747 10121
subst 9348 8170 17 9354 10122
subst 9341 9343 590 9344 10123
mp 9337 9338 10124
intro 10125
mp 9334 1866 10126
intro 10127
gen 10128
mp 9329 1866 10129
intro 10130
dne 10131
mp 9326 1866 10132
intro 10133
gen 10134
mp 543 9321 10135
intro 10136
dne 10137
mp 557 9315 10138
intro 10139
intro 10140
intro 10141
gen 10142
gen 10143
gen 10144
gen 10145
gen 10146
mp 567 9308 10147
intro 10148
+ 4333 17
* 741 10150
+ 112 10151
= 10152 1
* 1 3481
* 112 112
* 17 10155
* 1 10156
+ 17 3481
+ 5 10158
+ 10157 10159
+ 10154 10160
+ 3193 10161
+ 64 10162
* 5 10150
+ 10164 112
* 10165 636
+ 10166 17
= 1 10167
= 10167 1
+ 10157 10158
+ 10154 10170
+ 3193 10171
+ 64 10172
+ 10173 5
* 17 127
* 5 10175
* 112 127
* 5 10177
* 127 127
* 112 10179
* 5 10180
+ 112 10177
+ 10181 10182
+ 10178 10183
+ 10176 10184
+ 2881 10185
+ 10186 17
= 10187 1
+ 10172 5
+ 64 10189
+ 10185 17
+ 2881 10191
+ 2881 1
= 10192 10193
= 10191 1
+ 10171 5
+ 3193 10196
+ 10184 17
+ 10176 10198
+ 10176 1
= 10199 10200
= 10198 1
+ 10170 5
+ 10154 10203
+ 10183 17
+ 10178 10205
+ 10178 1
= 10206 10207
= 10205 1
+ 10158 5
+ 10157 10210
+ 10182 17
+ 10181 10212
+ 10181 1
= 10213 10214
= 10212 1
+ 5 3481
+ 17 10217
+ 112 25
+ 17 113
= 10219 10220
all 9948
spec 34 17 1866
spec 10222 5 10223
spec 10221 3481 10224
+ 3481 5
+ 17 10226
+ 10177 17
+ 112 10228
= 10229 113
+ 10177 1
+ 1 10177
= 10231 10232
spec 15 3481 1866
spec 10233 5 10234
refl 10227
law 10236
subst 10230 10226 10217 10235 10237
+ 10182 1
+ 112 10231
= 10239 10240
+ 7080 1
= 10242 9946
all 10243
spec 23 17 1866
spec 10244 3481 10245
spec 10241 5 10246
subst 10216 10227 10218 10238 10247
subst 10216 10218 10159 10225 10248
refl 10211
law 10250
subst 10215 10210 10159 10249 10251
+ 10183 1
+ 10181 10239
= 10253 10254
* 446 446
* 127 10256
* 17 10257
+ 10258 5
+ 10259 1
+ 10258 8
= 10260 10261
all 10262
spec 23 10157 1866
spec 10263 10158 10264
spec 10255 5 10265
subst 10209 10211 10160 10252 10266
refl 10204
law 10268
subst 10208 10203 10160 10267 10269
+ 10184 1
+ 10178 10253
= 10271 10272
* 17 9357
+ 10274 5
+ 10275 1
+ 10274 8
= 10276 10277
all 10278
spec 23 10154 1866
spec 10279 10170 10280
spec 10273 5 10281
subst 10202 10204 10161 10270 10282
refl 10197
law 10284
subst 10201 10196 10161 10283 10285
+ 10185 1
+ 10176 10271
= 10287 10288
* 112 446
* 17 10290
+ 10291 5
+ 10292 1
+ 10291 8
= 10293 10294
all 10295
spec 23 3193 1866
spec 10296 10171 10297
spec 10289 5 10298
subst 10195 10197 10162 10286 10299
refl 10190
law 10301
subst 10194 10189 10162 10300 10302
+ 10186 1
+ 2881 10287
= 10304 10305
+ 10226 1
+ 3481 8
= 10307 10308
all 10309
spec 23 64 1866
spec 10310 10172 10311
spec 10306 5 10312
subst 10188 10190 10163 10303 10313
= 10167 42
= 10166 1
+ 10154 17
+ 64 10317
+ 51 112
* 10318 10319
+ 10178 112
+ 2881 10321
* 10322 9670
= 10323 1
+ 64 3193
+ 10325 10171
+ 2881 10176
+ 10327 1
+ 2881 10200
= 10328 10329
spec 10310 3193 10311
spec 10330 10171 10331
* 64 10319
* 10317 10319
+ 10333 10334
* 2881 9670
* 10321 9670
+ 10336 10337
= 10338 1
+ 10325 10334
+ 10327 10337
= 10341 10328
= 10337 1
+ 10154 10157
+ 10344 10158
+ 10178 10181
+ 10346 1
+ 10178 10214
= 10347 10348
spec 10279 10157 10280
spec 10349 10158 10350
* 10154 10319
* 17 10319
+ 10352 10353
* 10178 9670
* 112 9670
+ 10355 10356
= 10357 1
+ 10344 10353
+ 10346 10356
= 10360 10347
= 10356 1
+ 9527 3481
* 112 51
+ 10364 10177
= 10365 10232
spec 53 17 1866
refl 10363
law 10368
subst 10366 9527 17 10367 10369
* 112 313
+ 10364 335
= 10371 10372
* 127 8
* 127 5
+ 10375 10027
= 10374 10376
all 10377
spec 74 17 1866
spec 10378 51 10379
spec 10373 112 10380
subst 10362 10363 10158 10370 10381
refl 10359
law 10383
subst 10361 10353 10158 10382 10384
+ 1 10356
= 10357 10386
= 10355 1
* 10154 51
* 10154 112
+ 10389 10390
* 10178 51
* 10178 127
+ 10392 10393
= 10394 1
+ 10154 10390
+ 10178 10393
= 10397 10207
= 10393 1
* 3481 112
* 1 10400
* 10177 127
* 5 10402
= 10403 59
* 10177 1
* 112 10027
= 10405 10406
* 10375 1
* 127 59
= 10408 10409
all 10410
spec 86 17 1866
spec 10411 112 10412
spec 10407 112 10413
refl 10401
law 10415
subst 10404 10400 10156 10414 10416
* 10178 1
* 5 10405
= 10418 10419
spec 85 3481 3200
spec 10420 112 10421
subst 10399 10401 10157 10417 10422
refl 10396
law 10424
subst 10398 10390 10157 10423 10425
+ 1 10393
= 10394 10427
spec 53 10154 1866
refl 10391
law 10430
subst 10428 10389 10154 10429 10431
subst 10395 10396 10344 10426 10432
* 10178 313
+ 10392 10418
= 10434 10435
* 10274 8
* 10274 5
* 10274 1
+ 10438 10439
= 10437 10440
all 10441
spec 74 10154 1866
spec 10442 51 10443
spec 10436 112 10444
subst 10388 10391 10344 10433 10445
refl 10354
law 10447
subst 10387 10352 10344 10446 10448
subst 10358 10359 10345 10385 10449
* 10321 1
+ 10418 335
= 10451 10452
* 10275 1
+ 10439 59
= 10454 10455
all 10456
spec 80 10154 1866
spec 10457 17 10458
spec 10453 10319 10459
subst 10343 10354 10345 10450 10460
subst 10343 10345 10171 10351 10461
refl 10340
law 10463
subst 10342 10334 10171 10462 10464
+ 1 10337
= 10338 10466
= 10336 1
* 64 51
+ 10469 2172
* 2881 51
+ 10471 2882
= 10472 1
+ 64 2172
+ 2881 2882
= 10475 10193
refl 10474
law 10477
subst 10476 2172 3193 3202 10478
+ 1 2882
= 10472 10480
spec 53 64 1866
refl 10470
law 10483
subst 10481 10469 64 10482 10484
subst 10473 10474 10325 10479 10485
* 2881 313
+ 10471 3197
= 10487 10488
* 3481 8
* 3481 5
+ 10491 3545
= 10490 10492
all 10493
spec 74 64 1866
spec 10494 51 10495
spec 10489 112 10496
subst 10468 10470 10325 10486 10497
refl 10335
law 10499
subst 10467 10333 10325 10498 10500
subst 10339 10340 10326 10465 10501
* 10322 1
+ 3197 10451
= 10503 10504
* 10226 1
+ 3545 59
= 10506 10507
all 10508
spec 80 64 1866
spec 10509 10317 10510
spec 10505 10319 10511
subst 10324 10335 10326 10502 10512
subst 10324 10326 10173 10332 10513
* 10318 380
* 10322 636
= 10516 10503
= 636 1
+ 112 51
spec 9926 51 9927
= 1 9701
= 9701 1
+ 112 0
s 10523
= 9708 193
add0 112
law 10526
refl 10524
law 10528
subst 10525 10523 112 10527 10529
addS 112 0
law 10531
subst 10522 10524 380 10530 10532
refl 10519
law 10534
subst 10521 10519 380 10533 10535
subst 10518 10519 10319 10520 10536
refl 10515
law 10538
subst 10517 380 10319 10537 10539
* 1 636
= 10166 10541
= 10165 1
+ 64 10154
+ 10544 17
+ 2881 10178
+ 10546 1
+ 2881 10207
= 10547 10548
spec 10310 10154 10311
spec 10549 17 10550
= 10165 7275
= 10164 1
* 1 10217
* 5 25
+ 2881 59
= 10555 10556
spec 73 5 9578
spec 10557 3481 10558
= 10164 59
= 10150 1
= 10150 42
= 10027 3203
spec 66 112 1866
spec 10563 17 10564
refl 523
law 10566
subst 10562 430 3481 10565 10567
subst 10561 10226 10217 10235 10568
refl 526
law 10570
subst 10560 523 10217 10569 10571
subst 10553 10554 10544 10559 10572
refl 527
law 10574
subst 10552 526 10544 10573 10575
subst 10543 10545 10318 10551 10576
refl 528
law 10578
subst 10542 527 10318 10577 10579
subst 10316 10515 10320 10540 10580
subst 10316 10320 10173 10514 10581
refl 529
law 10583
subst 10315 528 10173 10582 10584
subst 10169 10174 10163 10314 10585
subst 10168 529 10163 10586 10584
+ 10157 10217
+ 10154 10588
+ 3193 10589
+ 64 10590
+ 17 10591
+ 17 10177
+ 10181 10593
+ 10178 10594
+ 10176 10595
+ 2881 10596
+ 112 10597
= 10598 1
+ 17 10590
+ 64 10600
+ 112 10596
+ 2881 10602
= 10603 10193
= 10602 1
+ 17 10589
+ 3193 10606
+ 112 10595
+ 10176 10608
= 10609 10200
= 10608 1
+ 17 10588
+ 10154 10612
+ 112 10594
+ 10178 10614
= 10615 10207
= 10614 1
+ 10157 10218
+ 112 10593
+ 10181 10619
= 10620 10214
refl 10618
law 10622
subst 10621 10218 10159 10225 10623
+ 112 10214
+ 10181 113
= 10625 10626
spec 10222 10157 10223
spec 10627 10217 10628
subst 10617 10618 10160 10624 10629
refl 10613
law 10631
subst 10616 10612 10160 10630 10632
+ 112 10207
+ 10178 113
= 10634 10635
spec 10222 10154 10223
spec 10636 10588 10637
subst 10611 10613 10161 10633 10638
refl 10607
law 10640
subst 10610 10606 10161 10639 10641
+ 112 10200
+ 10176 113
= 10643 10644
spec 10222 3193 10223
spec 10645 10589 10646
subst 10605 10607 10162 10642 10647
refl 10601
law 10649
subst 10604 10600 10162 10648 10650
+ 112 10193
+ 2881 113
= 10652 10653
spec 10222 64 10223
spec 10654 10590 10655
subst 10599 10601 10163 10651 10656
= 10152 113
= 10151 1
+ 1 3513
+ 51 10660
* 10661 10217
* 5 127
+ 5 10663
+ 51 10664
* 10665 10593
= 10666 1
+ 3193 10344
+ 64 10668
+ 10217 10669
+ 10176 10346
+ 2881 10671
+ 10593 10672
= 10673 1
+ 10157 3481
+ 10154 10675
+ 3193 10676
+ 64 10677
+ 5 10678
+ 10181 10177
+ 10178 10680
+ 10176 10681
+ 2881 10682
+ 17 10683
= 10684 1
+ 5 10677
+ 64 10686
+ 17 10682
+ 2881 10688
= 10689 10193
= 10688 1
+ 5 10676
+ 3193 10692
+ 17 10681
+ 10176 10694
= 10695 10200
= 10694 1
+ 5 10675
+ 10154 10698
+ 17 10680
+ 10178 10700
= 10701 10207
+ 17 10214
+ 10181 25
= 10703 10704
spec 9779 10157 9780
spec 10705 3481 10706
refl 10699
law 10708
subst 10702 10698 10588 10707 10709
+ 17 10207
+ 10178 25
= 10711 10712
spec 9779 10154 9780
spec 10713 10675 10714
subst 10697 10699 10589 10710 10715
refl 10693
law 10717
subst 10696 10692 10589 10716 10718
+ 17 10200
+ 10176 25
= 10720 10721
spec 9779 3193 9780
spec 10722 10676 10723
subst 10691 10693 10590 10719 10724
refl 10687
law 10726
subst 10690 10686 10590 10725 10727
+ 17 10193
+ 2881 25
= 10729 10730
spec 9779 64 9780
spec 10731 10677 10732
subst 10685 10687 10591 10728 10733
+ 3481 10669
+ 5 10735
+ 10177 10672
+ 17 10737
= 10738 25
= 10737 1
+ 3481 10668
+ 64 10741
+ 10177 10671
+ 2881 10743
= 10744 10193
= 10743 1
+ 3481 10344
+ 3193 10747
+ 10177 10346
+ 10176 10749
= 10750 10200
= 10749 1
+ 3481 10157
+ 10154 10753
+ 10177 10181
+ 10178 10755
= 10756 10207
spec 10233 10157 10234
refl 10754
law 10759
subst 10757 10753 10675 10758 10760
+ 10177 10207
+ 10178 10231
= 10762 10763
+ 9357 8
+ 9357 1
+ 5 10766
= 10765 10767
all 10768
spec 34 3481 1866
spec 10769 10154 10770
spec 10764 10157 10771
subst 10752 10754 10676 10761 10772
refl 10748
law 10774
subst 10751 10747 10676 10773 10775
+ 10177 10200
+ 10176 10231
= 10777 10778
spec 10769 3193 10770
spec 10779 10344 10780
subst 10746 10748 10677 10776 10781
refl 10742
law 10783
subst 10745 10741 10677 10782 10784
+ 10177 10193
+ 2881 10231
= 10786 10787
spec 10769 64 10770
spec 10788 10668 10789
subst 10740 10742 10678 10785 10790
refl 10736
law 10792
subst 10739 10735 10678 10791 10793
+ 10593 1
+ 17 10231
= 10795 10796
spec 9431 3481 9432
spec 10797 10669 10798
subst 10674 10736 10679 10794 10799
subst 10674 10679 10591 10734 10800
* 51 10217
* 10660 10217
+ 10802 10803
* 51 10593
* 10664 10593
+ 10805 10806
= 10807 1
+ 10217 10803
+ 10593 10806
= 10810 10795
= 10806 1
+ 3193 10157
+ 10544 10813
+ 10176 10181
+ 10546 10815
= 10816 1
+ 10154 10813
+ 64 10818
+ 10178 10815
+ 2881 10820
= 10821 10193
+ 10178 10200
+ 10176 10207
= 10823 10824
+ 10274 1
+ 5 10826
= 10277 10827
all 10828
spec 34 10154 1866
spec 10829 3193 10830
spec 10825 10157 10831
refl 10819
law 10833
subst 10822 10818 10668 10832 10834
spec 10549 10813 10550
subst 10817 10819 10669 10835 10836
* 3513 10217
+ 10554 10838
* 5 10593
* 10663 10593
+ 10840 10841
= 10842 1
+ 10544 10838
+ 10546 10841
= 10845 10547
= 10841 1
* 3513 5
* 3513 3481
+ 10848 10849
* 10663 17
* 10663 10177
+ 10851 10852
= 10853 1
+ 3193 10849
+ 10176 10852
= 10856 10200
= 10852 1
* 112 3481
* 1 10859
* 127 10177
* 5 10861
= 10862 59
= 10861 1
* 430 112
* 4333 127
= 10866 3203
refl 10865
law 10868
subst 10867 430 3481 10565 10869
= 1 10866
* 4333 1
* 127 335
= 10872 10873
all 10040
spec 86 112 1866
spec 10875 17 10876
spec 10874 112 10877
subst 10871 10865 10859 10878 10869
subst 10864 10865 10400 10870 10879
subst 10864 10400 10156 10414 10880
refl 10860
law 10882
subst 10863 10859 10156 10881 10883
* 10663 1
* 5 10027
= 10885 10886
spec 85 112 3200
spec 10887 3481 10888
subst 10858 10860 10157 10884 10889
refl 10855
law 10891
subst 10857 10849 10157 10890 10892
+ 1 10852
= 10853 10894
= 10851 1
* 1 148
* 5 146
= 10898 59
spec 10563 5 10564
refl 10897
law 10901
subst 10899 148 3192 10900 10902
spec 10887 5 10888
subst 10896 10897 3193 10903 10904
refl 10850
law 10906
subst 10895 10848 3193 10905 10907
subst 10854 10855 10813 10893 10908
* 10663 25
+ 10851 10885
= 10910 10911
* 3475 8
* 3475 5
* 3475 1
+ 10914 10915
= 10913 10916
all 10917
spec 74 3513 1866
spec 10918 5 10919
spec 10912 3481 10920
subst 10847 10850 10813 10909 10921
refl 10844
law 10923
subst 10846 10838 10813 10922 10924
+ 1 10841
= 10842 10926
refl 10839
law 10928
subst 10927 10554 10544 10559 10929
subst 10843 10844 10814 10925 10930
* 10664 1
+ 59 10885
= 10932 10933
spec 79 3513 9604
spec 10934 10217 10935
subst 10812 10839 10814 10931 10936
subst 10812 10814 10669 10837 10937
refl 10809
law 10939
subst 10811 10803 10669 10938 10940
+ 1 10806
= 10807 10942
= 10805 1
* 51 3481
+ 244 10945
* 51 10177
+ 5270 10947
= 10948 1
+ 5 10945
+ 17 10947
= 10951 25
spec 56 3481 1866
refl 10950
law 10954
subst 10952 10945 3481 10953 10955
+ 1 10947
= 10948 10957
spec 56 5 1866
refl 10946
law 10960
subst 10958 244 5 10959 10961
subst 10949 10950 10217 10956 10962
* 51 25
+ 5270 55
= 10964 10965
* 51 8
+ 244 55
= 10967 10968
all 10969
spec 74 51 1866
spec 10970 5 10971
spec 10966 3481 10972
subst 10944 10946 10217 10963 10973
refl 10804
law 10975
subst 10943 10802 10217 10974 10976
subst 10808 10809 10670 10941 10977
* 10665 1
+ 55 10932
= 10979 10980
spec 9693 10660 9694
spec 10981 10217 10982
subst 10667 10804 10670 10978 10983
subst 10667 10670 10591 10801 10984
* 10661 523
* 10665 10150
= 10987 10979
refl 10986
law 10989
subst 10988 523 10217 10569 10990
* 1 10150
= 10151 10992
= 741 1
+ 10660 51
+ 10664 51
= 10996 1
+ 51 3513
+ 1 10998
+ 5 313
+ 51 8
= 11000 11001
spec 34 1 1866
spec 33 51 11003
spec 11002 3513 11004
+ 3513 51
+ 1 11006
+ 10663 51
+ 5 11008
= 11009 8
+ 10663 1
+ 1 10663
= 11011 11012
spec 15 3513 1866
spec 11013 51 11014
refl 11007
law 11016
subst 11010 11006 10998 11015 11017
+ 10664 1
+ 5 11011
= 11019 11020
spec 22 3513 9473
spec 11021 51 11022
subst 10997 11007 10999 11018 11023
subst 10997 10999 10661 11005 11024
s 10660
= 1 10996
+ 10660 0
s 11028
+ 10664 0
s 11030
= 11031 193
add0 10660
law 11033
refl 11029
law 11035
subst 11032 11028 10660 11034 11036
addS 10660 0
law 11038
subst 10997 11029 11026 11037 11039
refl 10995
law 11041
subst 11027 10995 11026 11040 11042
= 741 193
= 643 1
* 10319 1
* 9670 5
= 11047 1
+ 55 335
+ 244 10375
= 11050 1
+ 1 335
+ 5 10375
= 11053 8
spec 10563 1 10564
refl 11052
law 11056
subst 11054 335 3513 11055 11057
+ 1 10375
= 11050 11059
refl 11049
law 11061
subst 11060 55 1 10085 11062
subst 11051 11052 10660 11058 11063
* 9670 1
+ 55 10027
= 11065 11066
spec 9693 112 9694
spec 11067 1 11068
subst 11048 11049 10660 11064 11069
= 643 64
refl 385
law 11072
subst 11071 380 10319 10537 11073
subst 11045 11046 10660 11070 11074
refl 522
law 11076
subst 11044 385 10660 11075 11077
subst 10994 11026 10995 11043 11078
subst 10994 10995 10661 11025 11079
refl 524
law 11081
subst 10993 522 10661 11080 11082
subst 10659 10986 10662 10991 11083
subst 10659 10662 10591 10985 11084
refl 525
law 11086
subst 10658 524 10591 11085 11087
subst 10153 10592 10163 10657 11088
subst 10153 10163 529 10587 11089
gen 11090
gen 11091
gen 11092
gen 11093
mp 534 10149 11094
intro 11095
imp 501 8898
all 11097
imp 11098 89
all 11099
imp 11100 89
imp 204 11101
all 11102
spec 11102 1 1866
spec 92 1 1866
mp 92 11104 11105
intro 11106
imp 384 8898
all 11108
imp 11109 89
all 11110
imp 11111 89
imp 234 11112
imp 11102 11113
all 11114
= 7 0
imp 11116 89
all 11117
imp 11118 89
imp 11119 512
all 11120
imp 11121 89
all 11122
imp 11123 89
imp 97 11124
ind 11102
* 6 112
s 11127
* 11128 1
* 264 0
s 11130
= 11129 11131
imp 11132 89
all 11133
imp 11134 89
imp 11119 11135
all 11136
spec 11122 0 1866
spec 181 1 1866
imp 97 186
imp 262 11140
imp 108 5382
imp 1267 11142
all 11143
spec 125 193 1866
spec 11144 0 11145
spec 11141 1 11146
mp 11119 11147 1866
spec 97 1 1866
mp 97 11148 11149
mp 180 11139 11150
intro 11151
dne 11152
intro 11153
gen 11154
mp 11137 11138 11155
intro 11156
intro 11157
mp 11125 11126 11158
spec 8129 5 8130
mp 102 11160 8132
mp 234 11161 1866
mp 204 1866 11162
= 7 636
imp 11164 89
all 11165
imp 11166 89
* 7617 17
s 11168
= 8908 11169
imp 11170 89
all 11171
imp 11172 89
imp 11167 11173
all 11174
imp 11175 89
all 11176
imp 11177 89
* 462 5
= 11179 9103
imp 11180 89
all 11181
imp 11182 89
imp 11183 89
all 11184
= 113 112
imp 11186 89
all 11187
imp 11188 89
* 592 5
= 11190 9114
imp 11191 89
all 11192
imp 11193 89
imp 11194 89
all 11195
imp 11196 89
imp 8889 11197
imp 9051 11198
imp 7615 11199
imp 7608 11200
imp 7160 7665
imp 326 11202
all 11203
* 760 5
s 9139
= 11205 11206
imp 11207 89
all 11208
imp 11209 89
imp 11210 89
all 11211
imp 11212 89
imp 234 11213
imp 7742 11214
imp 11204 11215
imp 7661 11216
all 11217
= 313 597
imp 11219 89
all 11220
imp 11221 89
= 59 765
imp 11223 89
all 11224
imp 11225 89
imp 445 11226
imp 326 11227
all 11228
* 793 5
* 6863 1
s 11231
= 11230 11232
imp 11233 89
all 11234
imp 11235 89
imp 11236 89
all 11237
imp 11238 89
imp 234 11239
imp 457 11240
imp 11229 11241
imp 11222 11242
all 11243
all 11244
spec 478 112 1866
spec 11245 17 11246
spec 11218 17 11247
spec 11201 5 11248
mp 441 11249 1866
mp 453 11250 1866
spec 92 17 1866
mp 11189 11251 11252
mp 815 11253 1866
= 7 638
imp 11255 89
all 11256
imp 11257 89
* 9244 17
s 11259
= 9276 11260
imp 11261 89
all 11262
imp 11263 89
imp 11258 11264
all 11265
imp 11266 89
all 11267
imp 11268 89
= 7 848
imp 11270 89
all 11271
imp 11272 89
* 7882 1
* 7913 17
s 11275
= 11274 11276
imp 11277 89
all 11278
imp 11279 89
imp 11273 11280
all 11281
imp 11282 89
all 11283
imp 11284 89
* 127 11260
+ 11286 17
* 9244 11287
s 11288
= 9276 11289
imp 11290 89
all 11291
imp 11292 89
imp 11258 11293
all 11294
* 17 9103
+ 11296 1
spec 11283 11297 1866
* 793 1
= 11299 5
imp 11300 89
all 11301
imp 11302 89
s 9349
* 8957 11304
* 112 11304
+ 11306 5
* 7617 11307
s 11308
= 1 11289
* 9244 1
s 11311
* 127 11312
+ 11313 1
* 9244 11314
s 11315
* 9246 11312
= 11316 11317
* 7913 1
s 11319
* 5 11320
+ 11321 1
* 7913 11322
s 11323
* 7913 5
s 11325
* 11326 11320
= 11324 11327
all 11328
spec 489 7617 1866
spec 11329 112 11330
spec 11318 5 11331
refl 11309
law 11333
subst 11310 11309 11305 11332 11334
= 1 127
imp 11336 89
* 9246 11260
= 9276 11338
imp 11339 89
all 11340
imp 11341 89
* 7913 446
s 11343
= 11299 11344
imp 11345 89
all 11346
imp 11347 89
* 11344 5
= 11299 11349
imp 11350 89
all 11351
imp 11352 89
imp 11348 11353
= 9196 17
imp 11355 89
all 11356
imp 11357 89
= 9196 69
imp 11359 89
all 11360
imp 11361 89
imp 11358 11362
all 11363
* 193 590
s 11365
spec 346 11366 1866
spec 11364 8957 11367
spec 11354 11304 11368
= 7 446
imp 11370 89
all 11371
imp 11372 89
= 11274 11344
imp 11374 89
all 11375
imp 11376 89
imp 9273 11377
spec 11378 1 1866
spec 210 1 1866
spec 209 127 11380
spec 349 1 1866
spec 348 127 11382
mp 11258 11383 1866
mp 3394 11381 11384
mp 11337 11385 1866
mp 11373 11379 11386
mp 9280 11369 11387
mp 11342 1866 11388
intro 11389
* 7913 112
s 11391
* 11344 11392
= 11274 11393
imp 11394 89
all 11395
imp 11396 89
subst 1484 1 127 1866 2060
* 848 765
s 11399
* 11400 1
= 11401 5
imp 11402 89
all 11403
imp 11404 89
* 11304 8957
= 1 11338
* 9246 1
* 1 9246
= 11408 11409
spec 66 8957 1866
spec 11410 11304 11411
refl 11305
law 11413
subst 11407 11305 11406 11412 11414
* 6833 1
= 11416 11260
imp 11417 89
all 11418
imp 11419 89
= 11401 11392
imp 11421 89
all 11422
imp 11423 89
* 11392 5
= 11401 11425
imp 11426 89
all 11427
imp 11428 89
imp 11424 11429
* 1022 798
s 11431
* 11432 1
= 11433 17
imp 11434 89
all 11435
imp 11436 89
= 11433 69
imp 11438 89
all 11439
imp 11440 89
imp 11437 11441
all 11442
spec 346 6804 1866
spec 11443 11304 11444
spec 11430 8957 11445
* 6804 17
= 11447 11304
spec 11418 17 1866
mp 11448 11449 1866
intro 11450
mp 11420 11446 11451
subst 11405 11406 11305 11415 11452
subst 11397 127 1 11398 11453
mp 11342 1866 11454
intro 11455
mp 11337 11390 11456
intro 11457
dne 11458
subst 11303 11305 11309 11335 11459
intro 11460
gen 11461
mp 11295 11298 11462
intro 11463
mp 11285 1866 11464
intro 11465
gen 11466
mp 11182 1866 11467
intro 11468
dne 11469
mp 11269 1866 11470
intro 11471
gen 11472
mp 11185 11254 11473
intro 11474
dne 11475
mp 11178 1866 11476
intro 11477
gen 11478
mp 11100 11163 11479
intro 11480
dne 11481
intro 11482
intro 11483
gen 11484
mp 11115 11159 11485
mp 11103 11107 11486
intro 11487
intro 11488
gen 11489
gen 11490
mp 521 11096 11491
intro 11492
s 148
* 17 11494
+ 11495 5
* 112 11496
s 11497
= 11498 1
* 17 17
* 5 11500
* 1 11501
+ 3205 2881
+ 11502 11503
+ 51 11504
s 430
* 11506 11494
= 1 11507
= 11507 1
+ 51 2881
+ 51 3205
* 11510 11511
+ 51 3481
+ 51 3192
* 11513 11514
= 11515 1
+ 11502 2881
+ 11511 11517
* 5 10156
+ 11519 3481
+ 11514 11520
= 11521 1
+ 3205 11517
+ 51 11523
+ 3192 11520
+ 51 11525
= 11526 313
+ 11519 1
+ 3192 11528
+ 3192 1
+ 11519 11530
= 11529 11531
+ 10175 8
+ 10175 1
+ 5 11534
= 11533 11535
all 11536
spec 34 3205 1866
spec 11537 11502 11538
spec 11532 2881 11539
refl 11524
law 11541
subst 11527 11523 11504 11540 11542
+ 11514 1
+ 51 11530
= 11544 11545
+ 9689 1
= 11547 11001
all 11548
spec 23 51 1866
spec 11549 3205 11550
spec 11546 11517 11551
subst 11522 11524 11505 11543 11552
* 51 11511
* 2881 11511
+ 11554 11555
* 51 11514
* 3481 11514
+ 11557 11558
= 11559 1
+ 11511 11555
+ 11514 11558
= 11562 11544
= 11558 1
+ 2881 11502
+ 3481 1
+ 1 3481
= 11566 11567
spec 15 2881 1866
spec 11568 11502 11569
* 2881 3205
+ 10471 11571
* 3481 51
* 3481 3192
+ 11573 11574
= 11575 1
+ 2881 11571
+ 3481 11574
= 11578 11566
= 11574 1
* 1 11500
* 5 11581
* 5 10155
* 17 11583
= 11584 1
* 64 11500
spec 3199 11500 3201
* 59 11500
* 69 10155
* 1 10155
= 11589 11590
refl 11588
law 11592
subst 11591 59 64 3208 11593
= 1 11589
spec 3505 1 3506
spec 84 11500 11596
subst 11595 11588 11582 11597 11593
subst 11585 11588 11586 11594 11598
subst 11585 11586 11502 11587 11599
* 17 3205
* 5 11601
* 112 3192
* 17 11603
= 11604 70
= 11603 1
* 3205 17
* 3192 1
* 5 335
= 11608 11609
spec 85 17 3200
spec 11610 17 11611
* 70 17
* 148 112
= 11614 3513
spec 3536 1 3537
refl 11613
law 11617
subst 11615 70 3205 11616 11618
= 1 11614
spec 10411 1 10412
spec 3504 17 11621
subst 11620 11613 11601 11622 11618
subst 11606 11613 11607 11619 11623
subst 11606 11607 11581 11612 11624
refl 11602
law 11626
subst 11605 11601 11581 11625 11627
spec 3547 3205 3548
subst 11580 11602 11582 11628 11629
subst 11580 11582 11502 11600 11630
refl 11577
law 11632
subst 11579 11571 11502 11631 11633
+ 1 11574
= 11575 11635
spec 53 2881 1866
refl 11572
law 11638
subst 11636 10471 2881 11637 11639
subst 11576 11577 11565 11634 11640
* 3481 313
+ 11573 3545
= 11642 11643
* 10177 8
* 10177 5
+ 11646 10405
= 11645 11647
all 11648
spec 74 2881 1866
spec 11649 51 11650
spec 11644 3205 11651
subst 11564 11572 11565 11641 11652
subst 11564 11565 11517 11570 11653
refl 11561
law 11655
subst 11563 11555 11517 11654 11656
+ 1 11558
= 11559 11658
= 11557 1
* 51 51
* 51 3205
+ 11661 11662
* 51 3192
+ 11661 11664
= 11665 1
+ 51 11662
+ 51 11664
= 11668 313
spec 56 3205 1866
refl 11667
law 11671
subst 11669 11662 3205 11670 11672
+ 1 11664
= 11665 11674
spec 56 51 1866
refl 11663
law 11677
subst 11675 11661 51 11676 11678
subst 11666 11667 11511 11673 11679
* 51 313
+ 11661 55
= 11681 11682
spec 10970 51 10971
spec 11683 3205 11684
subst 11660 11663 11511 11680 11685
refl 11556
law 11687
subst 11659 11554 11511 11686 11688
subst 11560 11561 11518 11657 11689
* 11513 1
+ 55 3545
= 11691 11692
spec 9693 2881 9694
spec 11693 11511 11694
subst 11516 11556 11518 11690 11695
subst 11516 11518 11505 11553 11696
* 11510 480
* 11513 11494
= 11699 11691
= 11494 1
+ 3205 51
+ 1 3192
= 11530 11703
spec 15 3205 1866
spec 11704 51 11705
s 3205
+ 3192 51
= 1 11708
= 11708 1
+ 3205 0
s 11711
+ 3192 0
s 11713
= 11714 193
add0 3205
law 11716
refl 11712
law 11718
subst 11715 11711 3205 11717 11719
addS 3205 0
law 11721
subst 11710 11712 11707 11720 11722
refl 11702
law 11724
subst 11709 11702 11707 11723 11725
= 11494 193
refl 480
law 11728
subst 11727 70 3205 11616 11729
subst 11701 11707 11702 11726 11730
subst 11701 11702 11511 11706 11731
refl 11698
law 11733
subst 11700 480 11511 11732 11734
* 1 11494
= 11507 11736
= 11506 1
+ 2881 51
spec 11568 51 11569
s 2881
+ 3481 51
= 1 11742
= 11742 1
+ 2881 0
s 11745
+ 3481 0
s 11747
= 11748 193
add0 2881
law 11750
refl 11746
law 11752
subst 11749 11745 2881 11751 11753
addS 2881 0
law 11755
subst 11744 11746 11741 11754 11756
refl 11739
law 11758
subst 11743 11739 11741 11757 11759
= 11506 193
refl 485
law 11762
subst 11761 69 2881 3538 11763
subst 11738 11741 11739 11760 11764
subst 11738 11739 11510 11740 11765
refl 486
law 11767
subst 11737 485 11510 11766 11768
subst 11509 11698 11512 11735 11769
subst 11509 11512 11505 11697 11770
subst 11508 486 11505 11771 11768
+ 11504 51
+ 3192 3481
+ 11519 11774
+ 11775 51
= 11776 1
+ 51 11503
+ 11502 11778
+ 11519 313
+ 51 11528
= 11780 11781
* 17 10180
+ 11783 8
+ 11783 1
+ 5 11785
= 11784 11786
all 11787
spec 34 11502 1866
spec 11788 51 11789
spec 11782 11503 11790
+ 11503 51
+ 11502 11792
+ 11774 51
+ 11519 11794
= 11795 11528
= 11794 1
+ 3205 11510
+ 3192 313
= 11799 11545
spec 11537 51 11538
spec 11800 2881 11801
+ 3205 11739
+ 3192 11742
= 11804 11530
refl 11803
law 11806
subst 11805 11739 11510 11740 11807
+ 11774 1
+ 3192 11566
= 11809 11810
+ 10175 5
+ 11812 1
= 11813 11533
all 11814
spec 23 3205 1866
spec 11815 2881 11816
spec 11811 51 11817
subst 11797 11803 11798 11808 11818
subst 11797 11798 11778 11802 11819
refl 11793
law 11821
subst 11796 11792 11778 11820 11822
+ 11775 1
+ 11519 11809
= 11824 11825
+ 11783 5
+ 11827 1
= 11828 11784
all 11829
spec 23 11502 1866
spec 11830 11503 11831
spec 11826 51 11832
subst 11777 11793 11779 11823 11833
subst 11777 11779 11505 11791 11834
s 11504
= 1 11776
+ 11504 0
s 11838
+ 11775 0
s 11840
= 11841 193
add0 11504
law 11843
refl 11839
law 11845
subst 11842 11838 11504 11844 11846
addS 11504 0
law 11848
subst 11777 11839 11836 11847 11849
refl 11773
law 11851
subst 11837 11773 11836 11850 11852
= 11498 193
= 11497 1
* 1 2881
+ 11856 5
+ 1 11857
* 17 11858
* 5 3481
+ 11860 17
+ 5 11861
* 112 11862
= 11863 1
* 17 11857
+ 70 11865
* 112 11861
+ 148 11867
= 11868 1
+ 3205 11865
+ 3192 11867
= 11871 11530
= 11867 1
* 17 11856
+ 11874 69
* 112 11860
+ 11876 430
= 11877 1
+ 11502 69
+ 11519 430
= 11880 11528
refl 11879
law 11882
subst 11881 69 2881 3538 11883
+ 1 430
= 11877 11885
= 11876 1
* 17 2881
* 1 11888
* 5 10859
= 11890 59
= 10859 1
* 2881 17
spec 3547 17 3548
* 69 17
= 10865 3513
refl 11895
law 11897
subst 11896 69 2881 3538 11898
= 1 10865
* 430 1
* 112 70
= 11901 11902
spec 10411 5 10412
spec 11903 17 11904
subst 11900 11895 11888 11905 11898
subst 11892 11895 11893 11899 11906
subst 11892 11893 11501 11894 11907
refl 11889
law 11909
subst 11891 11888 11501 11908 11910
* 3205 2881
spec 11610 2881 11611
* 70 2881
* 148 3481
= 11915 10154
refl 11914
law 11917
subst 11916 70 3205 11616 11918
= 1 11915
spec 3504 2881 11621
subst 11920 11914 11874 11921 11918
subst 11887 11914 11912 11919 11922
subst 11887 11912 11889 11913 11923
subst 11887 11889 11502 11911 11924
refl 11875
law 11926
subst 11886 11874 11502 11925 11927
subst 11878 11879 11517 11884 11928
+ 11860 1
* 112 11930
+ 11876 335
= 11931 11932
spec 10378 11856 10379
spec 11933 5 11934
subst 11873 11875 11517 11929 11935
refl 11870
law 11937
subst 11872 11865 11517 11936 11938
+ 1 11867
= 11868 11940
refl 11866
law 11942
subst 11941 70 3205 11616 11943
subst 11869 11870 11523 11939 11944
spec 10378 1 10379
spec 9540 11857 11946
subst 11864 11866 11523 11945 11947
subst 11864 11523 11504 11540 11948
= 11497 335
= 11496 1
+ 11857 1
+ 11861 5
= 11953 1
+ 11856 13
+ 11860 8
+ 5 11930
= 11956 11957
* 17 10177
+ 11959 8
+ 11959 1
+ 5 11961
= 11960 11962
all 11963
spec 34 11856 1866
spec 11964 1 11965
spec 11958 5 11966
+ 11856 8
+ 11860 18
= 11969 11930
refl 11968
law 11971
subst 11970 8 13 9737 11972
+ 11861 1
+ 11860 25
= 11974 11975
+ 11959 5
+ 11977 1
= 11978 11960
all 11979
spec 23 11856 1866
spec 11980 5 11981
spec 11976 1 11982
subst 11954 11968 11955 11973 11983
subst 11954 11955 11858 11967 11984
= 11496 13
= 11495 1
* 5 11511
* 17 11514
= 11989 1
+ 5 11856
spec 8867 11856 8868
* 5 3205
+ 9524 11993
* 17 3192
+ 9527 11995
= 11996 1
+ 5 11993
+ 17 11995
= 11999 25
= 11995 1
* 64 17
spec 3199 17 3201
* 59 17
* 69 112
= 12005 3513
refl 12004
law 12007
subst 12006 59 64 3208 12008
= 1 12005
spec 84 17 11596
subst 12010 12004 11993 12011 12008
subst 12001 12004 12002 12009 12012
subst 12001 12002 11856 12003 12013
refl 11998
law 12015
subst 12000 11993 11856 12014 12016
+ 1 11995
= 11996 12018
refl 11994
law 12020
subst 12019 9524 5 9550 12021
subst 11997 11998 11991 12017 12022
spec 9557 3205 9558
subst 11990 11994 11991 12023 12024
subst 11990 11991 11857 11992 12025
= 11495 70
refl 481
law 12028
subst 12027 480 11511 11732 12029
subst 11987 11988 11857 12026 12030
refl 482
law 12032
subst 11986 481 11857 12031 12033
subst 11951 11952 11858 11985 12034
refl 483
law 12036
subst 11950 482 11858 12035 12037
subst 11855 11859 11504 11949 12038
refl 484
law 12040
subst 11854 483 11504 12039 12041
subst 11499 11836 11773 11853 12042
subst 11499 11773 11505 11835 12043
subst 11499 11505 486 11772 12044
gen 12045
gen 12046
gen 12047
mp 490 11493 12048
intro 12049
* 6183 5
* 6804 1
s 12052
= 12051 12053
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
all 12058
imp 12059 89
= 58 446
imp 12061 89
all 12062
spec 7614 193 1866
spec 317 1 1866
mp 317 12064 12065
imp 710 186
imp 7461 12067
spec 11144 17 11145
spec 12068 112 12069
+ 193 5
= 12071 17
spec 499 5 1866
+ 6 17
= 12074 1
+ 51 13
+ 168 5
= 1 12077
= 12077 1
+ 51 17
+ 12080 5
= 12081 1
+ 51 18
= 12083 313
refl 11001
law 12085
subst 12084 8 13 9737 12086
+ 12080 1
+ 51 25
= 12088 12089
spec 11549 5 11550
spec 12090 1 12091
subst 12082 11001 12076 12087 12092
= 12077 13
= 168 1
+ 5 51
spec 8867 51 8868
+ 17 51
= 1 12098
= 12098 1
+ 5 0
s 12101
+ 17 0
s 12103
= 12104 193
add0 5
law 12106
refl 12102
law 12108
subst 12105 12101 5 12107 12109
addS 5 0
law 12111
subst 12100 12102 6 12110 12112
refl 12096
law 12114
subst 12099 12096 6 12113 12115
subst 12095 12096 9689 12097 12116
refl 7
law 12118
subst 12094 6 9689 12117 12119
subst 12079 11547 12076 12093 12120
subst 12078 7 12076 12121 12119
+ 313 5
spec 11549 1 11550
spec 11548 5 12124
= 12074 42
= 6 1
+ 1 51
spec 15 1 1866
spec 14 51 12129
= 1 12096
= 12096 1
+ 1 0
s 12133
= 12102 193
add0 1
law 12136
refl 12134
law 12138
subst 12135 12133 1 12137 12139
addS 1 0
law 12141
subst 12132 12134 193 12140 12142
refl 12128
law 12144
subst 12131 12128 193 12143 12145
subst 12127 12128 313 12130 12146
refl 12071
law 12148
subst 12126 193 313 12147 12149
subst 12075 12123 12076 12125 12150
subst 12075 12076 7 12122 12151
subst 12075 7 17 1866 12152
mp 12072 12073 12153
intro 12154
mp 501 12070 12155
mp 1311 12156 1866
mp 8889 12066 12157
* 7764 5
s 11416
= 12159 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
all 12165
imp 12166 89
* 6183 1
* 6182 6182
* 6182 12169
s 12170
= 12168 12171
imp 12172 89
all 12173
= 313 6182
imp 12175 89
all 12176
imp 12177 89
spec 428 458 1866
spec 5136 446 5137
mp 5126 12180 5139
mp 7661 12181 1866
mp 12178 12179 12182
* 638 765
s 12184
* 12185 5
s 11401
= 12186 12187
imp 12188 89
all 12189
imp 12190 89
imp 12191 89
all 12192
imp 12193 89
* 636 17
* 636 7763
* 12195 12196
+ 12197 5
* 7764 12198
= 12199 12160
imp 12200 89
all 12201
imp 12202 89
* 380 6182
* 4607 12204
+ 12205 1
spec 12192 12206 1866
* 6183 12206
* 6804 12205
s 12209
= 12208 12210
spec 12201 12205 1866
= 12199 1
* 6183 12205
+ 12214 12168
* 7764 12197
+ 12216 12159
= 12217 1
+ 12214 12171
* 7763 7763
* 7763 12220
s 12221
+ 12216 12222
= 12223 1
* 591 12205
s 12225
+ 12214 12226
* 6742 12197
s 12228
+ 12216 12229
= 12230 1
+ 6183 591
* 12232 12205
s 12233
+ 7764 6742
* 12235 12197
s 12236
* 1 12197
s 12238
= 12237 12239
= 1 6833
= 6833 1
+ 380 168
* 12243 590
s 12244
+ 636 380
* 12246 597
s 12247
= 12248 1
+ 6182 591
s 12250
= 1 12235
+ 7764 1
+ 7763 1
s 12254
= 12253 12255
spec 11 6182 1866
spec 12256 591 12257
refl 12232
law 12259
subst 12252 12232 12251 12258 12260
= 12248 193
* 12246 1
+ 646 385
= 12263 12264
+ 638 5
* 12266 1
+ 4991 59
= 12267 12268
all 12269
spec 80 380 1866
spec 12270 168 12271
spec 12265 590 12272
refl 12245
law 12274
subst 12262 12244 12250 12273 12275
subst 12249 12251 12232 12261 12276
s 4155
= 6833 12278
+ 380 17
s 12280
= 1 12246
addS 380 17
law 12283
refl 12243
law 12285
subst 12282 12243 12281 12284 12286
= 638 193
+ 636 112
= 1 12289
refl 12280
law 12291
subst 12290 12280 127 1866 12292
refl 636
law 12294
subst 12288 127 12280 12293 12295
subst 9700 12281 12243 12287 12296
refl 6804
law 12298
subst 12279 636 12243 12297 12299
subst 12242 12245 12232 12277 12300
subst 12241 6804 12232 12301 12299
refl 12234
law 12303
subst 12240 12232 6804 12302 12304
+ 12214 12225
s 12306
+ 12216 12228
s 12308
= 12309 193
= 1 12236
* 12235 1
* 7764 1
* 6742 1
+ 12313 12314
= 12312 12315
+ 12185 5
* 12317 1
* 12185 1
+ 12319 59
= 12318 12320
all 12321
spec 80 6183 1866
spec 12322 591 12323
spec 12316 12205 12324
refl 12233
law 12326
subst 12311 12233 12306 12325 12327
refl 12307
law 12329
subst 12310 12306 12233 12328 12330
addS 12214 12225
law 12332
subst 12231 12307 12234 12331 12333
subst 12231 12234 12210 12305 12334
+ 12216 193
= 12223 12336
= 1 12228
= 12228 1
* 168 4607
* 590 12204
* 12340 12341
* 597 12196
* 1 12343
= 12344 12221
* 380 12195
= 1 12346
= 12346 1
* 380 278
* 636 5934
= 12350 646
refl 12349
law 12352
subst 12351 278 590 1866 12353
+ 11860 3192
+ 2881 12355
+ 5 12356
= 1 12350
= 12350 1
+ 5 2881
* 10319 12360
* 9670 10158
= 12362 1
+ 12360 12355
+ 10158 1
+ 17 11566
= 12365 12366
spec 9431 2881 9432
spec 12367 12355 12368
* 51 12360
* 112 12360
+ 12370 12371
* 51 10158
* 127 10158
+ 12373 12374
= 12375 1
+ 12360 12371
+ 10158 12374
= 12378 12365
= 12374 1
+ 3192 11860
+ 1 10175
= 11534 12382
spec 15 3192 1866
spec 12383 11860 12384
* 112 2881
+ 148 12386
* 127 3481
+ 146 12388
= 12389 1
+ 3192 12386
+ 10175 12388
= 12392 11534
= 12388 1
* 5 430
* 17 4333
= 12396 70
refl 12395
law 12398
subst 12397 430 3481 10565 12399
* 3192 17
* 10175 1
* 17 10027
= 12402 12403
spec 3505 112 3506
spec 12404 17 12405
* 148 17
* 146 112
= 12408 3513
refl 12407
law 12410
subst 12409 148 3192 10900 12411
= 1 12408
* 146 1
* 127 70
= 12414 12415
spec 10875 5 10876
spec 12416 17 12417
subst 12413 12407 12386 12418 12411
subst 12394 12407 12401 12412 12419
subst 12394 12401 12395 12406 12420
subst 12394 12395 11860 12400 12421
refl 12391
law 12423
subst 12393 12386 11860 12422 12424
+ 1 12388
= 12389 12426
refl 12387
law 12428
subst 12427 148 3192 10900 12429
subst 12390 12391 12381 12425 12430
* 127 25
+ 146 10027
= 12432 12433
* 446 8
+ 3509 9686
= 12435 12436
all 12437
spec 74 112 1866
spec 12438 5 12439
spec 12434 2881 12440
subst 12380 12387 12381 12431 12441
subst 12380 12381 12355 12385 12442
refl 12377
law 12444
subst 12379 12371 12355 12443 12445
+ 1 12374
= 12375 12447
= 12373 1
* 51 2881
+ 244 12450
+ 5270 10945
= 12452 1
+ 5 12450
+ 17 10945
= 12455 25
spec 56 2881 1866
refl 12454
law 12458
subst 12456 12450 2881 12457 12459
+ 1 10945
= 12452 12461
refl 12451
law 12463
subst 12462 244 5 10959 12464
subst 12453 12454 12360 12460 12465
spec 10966 2881 10972
subst 12449 12451 12360 12466 12467
refl 12372
law 12469
subst 12448 12370 12360 12468 12470
subst 12376 12377 12364 12446 12471
spec 11067 12360 11068
subst 12363 12372 12364 12472 12473
subst 12363 12364 12357 12369 12474
* 10319 278
* 9670 5934
= 12477 11065
= 5934 1
* 12080 5
* 10319 17
= 12481 1
+ 244 69
+ 5270 430
= 12484 1
+ 5 69
+ 17 430
= 12487 25
refl 12486
law 12489
subst 12488 69 2881 3538 12490
= 12484 11885
refl 12483
law 12493
subst 12492 244 5 10959 12494
subst 12485 12486 12360 12491 12495
= 11046 11049
spec 9693 17 9694
spec 12497 5 12498
subst 12482 12483 12360 12496 12499
= 5934 3205
= 380 1
spec 7276 51 7277
= 1 10519
= 10519 1
= 10524 193
add0 17
law 12507
refl 12104
law 12509
subst 12506 12103 17 12508 12510
addS 17 0
law 12512
subst 12505 12104 168 12511 12513
refl 12098
law 12515
subst 12504 12098 168 12514 12516
subst 12502 12098 12080 12503 12517
refl 278
law 12519
subst 12501 168 12080 12518 12520
subst 12479 12480 12360 12500 12521
refl 12476
law 12523
subst 12478 278 12360 12522 12524
* 1 5934
= 12350 12526
subst 12527 380 10319 10537 12353
subst 12359 12476 12361 12525 12528
subst 12359 12361 12357 12475 12529
subst 12358 12349 12357 12530 12353
+ 5 3192
* 12080 12532
+ 17 10175
* 10319 12534
= 12535 1
+ 2881 11860
+ 12532 12537
+ 3481 11959
+ 12534 12539
= 12540 1
+ 3192 12537
+ 5 12542
+ 10175 12539
+ 17 12544
= 12545 25
= 12544 1
+ 2881 12381
+ 10175 11959
+ 3481 12549
= 12550 11566
refl 12548
law 12552
subst 12551 12381 12355 12385 12553
+ 10175 11566
+ 3481 11534
= 12555 12556
+ 10290 8
+ 10290 1
+ 5 12559
= 12558 12560
all 12561
spec 34 3192 1866
spec 12562 2881 12563
spec 12557 11860 12564
subst 12547 12548 12356 12554 12565
refl 12543
law 12567
subst 12546 12542 12356 12566 12568
+ 12534 1
+ 17 11534
= 12570 12571
spec 9431 3192 9432
spec 12572 12537 12573
subst 12541 12543 12357 12569 12574
* 51 12532
* 17 12532
+ 12576 12577
* 51 12534
* 112 12534
+ 12579 12580
= 12581 1
+ 12532 12577
+ 12534 12580
= 12584 12570
= 12580 1
+ 69 11995
* 112 10175
+ 430 12588
= 12589 1
+ 2881 11995
+ 3481 12588
= 12592 11566
= 12588 1
* 2881 112
spec 3547 112 3548
* 430 127
= 12597 3203
refl 12005
law 12599
subst 12598 69 2881 3538 12600
= 1 12597
spec 11903 112 11904
subst 12602 12005 11995 12603 12600
subst 12594 12005 12595 12601 12604
subst 12594 12595 11860 12596 12605
refl 12591
law 12607
subst 12593 11995 11860 12606 12608
+ 1 12588
= 12589 12610
refl 12587
law 12612
subst 12611 69 2881 3538 12613
subst 12590 12591 12537 12609 12614
* 112 25
+ 430 335
= 12616 12617
spec 10378 5 10379
spec 12618 3192 12619
subst 12586 12587 12537 12615 12620
refl 12583
law 12622
subst 12585 12577 12537 12621 12623
+ 1 12580
= 12581 12625
= 12579 1
+ 244 11664
* 51 10175
+ 5270 12629
= 12630 1
+ 5 11664
+ 17 12629
= 12633 25
spec 56 3192 1866
refl 12632
law 12636
subst 12634 11664 3192 12635 12637
+ 1 12629
= 12630 12639
refl 12628
law 12641
subst 12640 244 5 10959 12642
subst 12631 12632 12532 12638 12643
spec 10966 3192 10972
subst 12627 12628 12532 12644 12645
refl 12578
law 12647
subst 12626 12576 12532 12646 12648
subst 12582 12583 12538 12624 12649
spec 12497 12532 12498
subst 12536 12578 12538 12650 12651
subst 12536 12538 12357 12575 12652
* 12080 4607
* 10319 12195
= 12655 11046
= 12195 1
* 10319 5
* 9670 17
= 12659 1
+ 244 148
+ 5270 146
= 12662 1
+ 5 148
+ 17 146
= 12665 25
refl 12664
law 12667
subst 12666 148 3192 10900 12668
+ 1 146
= 12662 12670
refl 12661
law 12672
subst 12671 244 5 10959 12673
subst 12663 12664 12532 12669 12674
spec 11067 5 11068
subst 12660 12661 12532 12675 12676
= 12195 3205
refl 4607
law 12679
subst 12678 380 10319 10537 12680
subst 12657 12658 12532 12677 12681
refl 12654
law 12683
subst 12656 4607 12532 12682 12684
* 1 12195
= 12346 12686
refl 12340
law 12688
subst 12687 168 12080 12518 12689
subst 12348 12654 12533 12685 12690
subst 12348 12533 12357 12653 12691
subst 12348 12357 12349 12531 12692
subst 12348 12349 6182 12354 12693
subst 12347 12340 6182 12694 12689
* 7763 1
= 12696 12221
= 1 12343
= 12343 1
* 590 380
* 12700 6182
* 597 636
* 12702 7763
* 1 7763
= 12703 12704
spec 4169 380 4170
refl 12701
law 12707
subst 12705 12700 6182 12706 12708
= 1 12703
* 12702 1
* 597 646
= 12711 12712
spec 4200 380 4201
spec 12713 6182 12714
subst 12710 12701 12341 12715 12708
subst 12699 12701 12169 12709 12716
refl 12341
law 12718
subst 12698 12341 12169 12717 12719
refl 12170
law 12721
subst 12697 12169 12341 12720 12722
subst 12345 6182 12340 12695 12723
* 12195 1
* 6742 12725
* 12346 3462
= 12726 12727
* 6788 59
* 765 1
* 643 12730
= 12729 12731
all 12732
* 5003 59
* 952 70
= 12734 12735
all 12736
all 12737
spec 436 168 1866
spec 12738 590 12739
spec 12733 4607 12740
spec 12728 12204 12741
subst 12339 12342 12170 12724 12742
refl 12225
law 12744
subst 12338 12225 12170 12743 12745
refl 12219
law 12747
subst 12337 12170 12225 12746 12748
subst 12224 12227 12210 12335 12749
+ 12216 1
= 12217 12751
refl 12215
law 12753
subst 12752 12168 12171 1866 12754
subst 12218 12219 12210 12750 12755
+ 12197 1
* 7764 12757
+ 12216 12313
= 12758 12759
* 12185 8
+ 12186 12319
= 12761 12762
all 12763
spec 74 6183 1866
spec 12764 12205 12765
spec 12760 1 12766
subst 12213 12215 12210 12756 12767
mp 12211 12212 12768
intro 12769
mp 12203 12207 12770
intro 12771
mp 12194 1866 12772
intro 12773
gen 12774
mp 12174 12183 12775
intro 12776
dne 12777
mp 12167 1866 12778
intro 12779
gen 12780
mp 12063 12158 12781
intro 12782
dne 12783
mp 12060 1866 12784
intro 12785
gen 12786
mp 233 1866 12787
intro 12788
dne 12789
intro 12790
intro 12791
intro 12792
intro 12793
gen 12794
gen 12795
gen 12796
gen 12797
mp 479 12050 12798
intro 12799
* 4333 69
= 12801 1
* 112 83
* 112 69
* 127 12804
= 12805 1
* 112 3198
* 146 148
= 1 12808
spec 12416 70 12417
refl 432
law 12811
subst 12809 432 12807 12810 12812
= 12805 10027
= 12804 1
* 17 148
= 1 12816
= 12816 1
= 12816 70
refl 3198
law 12820
subst 12819 70 3205 11616 12821
subst 12818 11993 11856 12014 12822
subst 12817 3198 11856 12823 12821
* 17 64
= 12386 1
* 1 69
= 12395 59
refl 12827
law 12829
subst 12828 69 2881 3538 12830
* 3205 5
spec 11610 5 11611
* 70 5
= 12407 3205
refl 12834
law 12836
subst 12835 70 3205 11616 12837
= 1 12407
spec 3504 5 11621
subst 12839 12834 12825 12840 12837
subst 12826 12834 12832 12838 12841
subst 12826 12832 12827 12833 12842
subst 12826 12827 11856 12831 12843
= 12804 335
refl 83
law 12846
subst 12845 59 64 3208 12847
subst 12815 12825 11856 12844 12848
subst 12815 11856 3198 12824 12849
refl 12803
law 12851
subst 12814 83 3198 12850 12852
subst 12806 12807 432 12813 12853
spec 10874 59 10877
subst 12802 12803 432 12854 12855
gen 12856
gen 12857
gen 12858
gen 12859
mp 437 12800 12860
intro 12861
spec 419 1 1866
mp 326 12863 1866
* 17 11500
s 12865
= 979 12866
imp 12867 89
all 12868
imp 12869 89
s 59
* 6 12871
= 12872 423
spec 12868 12871 1866
s 64
* 193 12875
* 1 1
* 1 12877
s 12878
= 12876 12879
subst 5119 5 193 1866 5121
* 6 5
s 12882
* 6423 12883
= 12884 1
+ 12877 12878
+ 12877 12886
+ 12877 12887
+ 1 12888
+ 1 12889
+ 1 12890
+ 51 12891
+ 51 12892
* 193 193
* 193 12894
s 12895
* 6 6
* 6 12897
s 12898
= 1 12899
= 12899 1
+ 12892 51
+ 421 422
+ 421 12903
+ 421 12904
+ 5 12905
+ 5 12906
+ 5 12907
+ 51 12908
+ 12909 51
= 12910 1
+ 12891 51
+ 51 12912
+ 12908 51
+ 51 12914
= 12915 313
= 12914 1
+ 51 12890
+ 1 12918
spec 11002 12890 11004
+ 12890 51
+ 1 12921
+ 12907 51
+ 5 12923
= 12924 8
= 12923 1
+ 51 12889
+ 1 12927
spec 11002 12889 11004
+ 12889 51
+ 1 12930
+ 12906 51
+ 5 12932
= 12933 8
= 12932 1
+ 51 12888
+ 1 12936
spec 11002 12888 11004
+ 12888 51
+ 1 12939
+ 12905 51
+ 5 12941
= 12942 8
= 12941 1
+ 51 12887
+ 12877 12945
+ 421 313
+ 421 1
+ 51 12948
= 12947 12949
+ 11500 8
+ 11500 1
+ 5 12952
= 12951 12953
all 12954
spec 34 12877 1866
spec 12955 51 12956
spec 12950 12887 12957
+ 12887 51
+ 12877 12959
+ 12904 51
+ 421 12961
= 12962 12948
= 12961 1
+ 51 12886
+ 12877 12965
spec 12950 12886 12957
+ 12886 51
+ 12877 12968
+ 12903 51
+ 421 12970
= 12971 12948
= 12970 1
+ 51 12878
+ 12877 12974
spec 12950 12878 12957
+ 12878 51
+ 12877 12977
+ 422 51
+ 421 12979
= 12980 12948
+ 422 1
+ 1 422
= 12982 12983
spec 15 12878 1866
spec 12984 51 12985
refl 12978
law 12987
subst 12981 12977 12974 12986 12988
+ 12903 1
+ 421 12982
= 12990 12991
+ 11500 5
+ 12993 1
= 12994 12951
all 12995
spec 23 12877 1866
spec 12996 12878 12997
spec 12992 51 12998
subst 12973 12978 12975 12989 12999
subst 12973 12975 12965 12976 13000
refl 12969
law 13002
subst 12972 12968 12965 13001 13003
+ 12904 1
+ 421 12990
= 13005 13006
spec 12996 12886 12997
spec 13007 51 13008
subst 12964 12969 12966 13004 13009
subst 12964 12966 12945 12967 13010
refl 12960
law 13012
subst 12963 12959 12945 13011 13013
+ 12905 1
+ 421 13005
= 13015 13016
spec 12996 12887 12997
spec 13017 51 13018
subst 12944 12960 12946 13014 13019
subst 12944 12946 12936 12958 13020
refl 12940
law 13022
subst 12943 12939 12936 13021 13023
+ 12906 1
+ 5 13015
= 13025 13026
spec 22 12888 9473
spec 13027 51 13028
subst 12935 12940 12937 13024 13029
subst 12935 12937 12927 12938 13030
refl 12931
law 13032
subst 12934 12930 12927 13031 13033
+ 12907 1
+ 5 13025
= 13035 13036
spec 22 12889 9473
spec 13037 51 13038
subst 12926 12931 12928 13034 13039
subst 12926 12928 12918 12929 13040
refl 12922
law 13042
subst 12925 12921 12918 13041 13043
+ 12908 1
+ 5 13035
= 13045 13046
spec 22 12890 9473
spec 13047 51 13048
subst 12917 12922 12919 13044 13049
subst 12917 12919 12892 12920 13050
refl 12913
law 13052
subst 12916 12912 12892 13051 13053
+ 12909 1
+ 51 13045
= 13055 13056
spec 11549 12891 11550
spec 13057 51 13058
subst 12911 12913 12893 13054 13059
s 12892
= 1 12910
+ 12892 0
s 13063
+ 12909 0
s 13065
= 13066 193
add0 12892
law 13068
refl 13064
law 13070
subst 13067 13063 12892 13069 13071
addS 12892 0
law 13073
subst 12911 13064 13061 13072 13074
refl 12902
law 13076
subst 13062 12902 13061 13075 13077
= 12899 193
= 12898 1
+ 1 12877
+ 1 13081
+ 51 13082
* 313 13083
+ 5 421
+ 5 13085
+ 51 13086
* 9689 13087
= 13088 1
+ 1 12887
+ 13083 13090
+ 5 12904
+ 13087 13092
= 13093 1
+ 13082 13090
+ 51 13095
+ 13086 13092
+ 51 13097
= 13098 313
= 13097 1
+ 13081 13090
+ 1 13101
+ 13085 13092
+ 5 13103
= 13104 8
= 13103 1
+ 12877 13090
+ 1 13107
+ 421 13092
+ 5 13109
= 13110 8
+ 421 8
+ 5 12948
= 13112 13113
spec 12955 1 12956
spec 13114 12887 13115
refl 13108
law 13117
subst 13111 13107 12889 13116 13118
+ 13085 1
= 13120 13113
spec 22 12877 9473
spec 13121 13090 13122
subst 13106 13108 12890 13119 13123
refl 13102
law 13125
subst 13105 13101 12890 13124 13126
+ 13086 1
+ 5 13120
= 13128 13129
spec 22 13081 9473
spec 13130 13090 13131
subst 13100 13102 12891 13127 13132
refl 13096
law 13134
subst 13099 13095 12891 13133 13135
+ 13087 1
+ 51 13128
= 13137 13138
spec 11549 13082 11550
spec 13139 13090 13140
subst 13094 13096 12892 13136 13141
* 51 13083
* 1 13083
+ 13143 13144
* 51 13087
* 5 13087
+ 13146 13147
= 13148 1
+ 13083 13144
+ 13087 13147
= 13151 13137
= 13147 1
* 1 13082
+ 52 13154
* 5 13086
+ 9524 13156
= 13157 1
+ 1 13154
+ 5 13156
= 13160 8
= 13156 1
* 1 13081
+ 12877 13163
* 5 13085
+ 421 13165
= 13166 12948
* 5 8
+ 421 59
= 13168 13169
spec 73 1 9578
spec 13170 12877 13171
refl 13164
law 13173
subst 13167 13163 12886 13172 13174
spec 13170 13081 13171
subst 13162 13164 12887 13175 13176
refl 13159
law 13178
subst 13161 13154 12887 13177 13179
+ 1 13156
= 13157 13181
refl 13155
law 13183
subst 13182 52 1 9586 13184
subst 13158 13159 13090 13180 13185
spec 9593 13082 9594
subst 13153 13155 13090 13186 13187
refl 13150
law 13189
subst 13152 13144 13090 13188 13190
+ 1 13147
= 13148 13192
= 13146 1
* 51 13082
+ 11661 13195
* 51 13086
+ 11661 13197
= 13198 1
+ 51 13195
+ 51 13197
= 13201 313
= 13197 1
* 51 13081
+ 55 13204
* 51 13085
+ 244 13206
= 13207 1
+ 1 13204
+ 5 13206
= 13210 8
= 13206 1
* 51 12877
+ 55 13213
* 51 421
+ 244 13215
= 13216 1
+ 1 13213
+ 5 13215
= 13219 8
spec 56 12877 1866
refl 13218
law 13222
subst 13220 13213 12877 13221 13223
+ 1 13215
= 13216 13225
refl 13214
law 13227
subst 13226 55 1 10085 13228
subst 13217 13218 13081 13224 13229
spec 10970 1 10971
spec 10969 12877 13231
subst 13212 13214 13081 13230 13232
refl 13209
law 13234
subst 13211 13204 13081 13233 13235
+ 1 13206
= 13207 13237
refl 13205
law 13239
subst 13238 55 1 10085 13240
subst 13208 13209 13082 13236 13241
spec 10969 13081 13231
subst 13203 13205 13082 13242 13243
refl 13200
law 13245
subst 13202 13195 13082 13244 13246
+ 1 13197
= 13198 13248
refl 13196
law 13250
subst 13249 11661 51 11676 13251
subst 13199 13200 13083 13247 13252
spec 11683 13082 11684
subst 13194 13196 13083 13253 13254
refl 13145
law 13256
subst 13193 13143 13083 13255 13257
subst 13149 13150 13091 13191 13258
spec 9693 1 9694
spec 9692 13083 13260
subst 13089 13145 13091 13259 13261
subst 13089 13091 12892 13142 13262
* 313 12894
* 9689 12897
= 13265 9690
= 12897 1
* 313 313
* 9689 9689
= 13269 1
+ 313 13081
spec 11548 13081 12124
* 1 313
+ 11681 13273
* 51 9689
* 5 9689
+ 13275 13276
= 13277 1
+ 313 13273
+ 9689 13276
= 13280 11547
= 13276 1
+ 52 12877
+ 9524 421
+ 1 421
= 13284 13285
refl 13283
law 13287
subst 13286 52 1 9586 13288
spec 9593 1 9594
subst 13282 13283 13081 13289 13290
refl 13279
law 13292
subst 13281 13273 13081 13291 13293
+ 1 13276
= 13277 13295
= 13275 1
+ 11661 244
= 13298 1
+ 51 55
+ 51 244
= 13301 313
refl 13300
law 13303
subst 13302 55 1 10085 13304
+ 1 244
= 13298 13306
refl 11682
law 13308
subst 13307 11661 51 11676 13309
subst 13299 13300 313 13305 13310
spec 11683 1 11684
subst 13297 11682 313 13311 13312
refl 13274
law 13314
subst 13296 11681 313 13313 13315
subst 13278 13279 13271 13294 13316
spec 9692 313 13260
subst 13270 13274 13271 13317 13318
subst 13270 13271 13083 13272 13319
* 313 193
* 9689 6
= 13322 9690
refl 13321
law 13324
subst 13323 193 313 12147 13325
* 1 6
= 12897 13327
refl 12894
law 13329
subst 13328 193 313 12147 13330
subst 13267 13321 13268 13326 13331
subst 13267 13268 13083 13320 13332
refl 13264
law 13334
subst 13266 12894 13083 13333 13335
* 1 12897
= 12898 13337
refl 12895
law 13339
subst 13338 193 313 12147 13340
subst 13080 13264 13084 13336 13341
subst 13080 13084 12892 13263 13342
refl 12896
law 13344
subst 13079 12895 12892 13343 13345
subst 12901 13061 12902 13078 13346
subst 12901 12902 12893 13060 13347
subst 12900 12896 12893 13348 13345
+ 51 313
+ 51 13081
* 13350 13351
+ 51 9689
+ 51 13085
* 13353 13354
= 13355 1
+ 1 13090
+ 51 13357
+ 13351 13358
+ 5 13092
+ 51 13360
+ 13354 13361
= 13362 1
+ 13081 13358
+ 51 13364
+ 13085 13361
+ 51 13366
= 13367 313
= 13366 1
+ 12877 13358
+ 1 13370
+ 421 13361
+ 5 13372
= 13373 8
= 13372 1
+ 12877 13357
+ 51 13376
+ 421 13360
+ 51 13378
= 13379 313
= 13378 1
spec 13114 13090 13115
subst 13381 13108 12890 13119 13382
refl 13377
law 13384
subst 13380 13376 12890 13383 13385
spec 12950 13357 12957
subst 13375 13377 12918 13386 13387
refl 13371
law 13389
subst 13374 13370 12918 13388 13390
spec 13121 13358 13122
subst 13369 13371 12919 13391 13392
subst 13369 12919 12892 12920 13393
refl 13365
law 13395
subst 13368 13364 12892 13394 13396
+ 13354 1
+ 51 13120
= 13398 13399
spec 11549 13081 11550
spec 13400 13358 13401
subst 13363 13365 12893 13397 13402
* 51 13351
* 313 13351
+ 13404 13405
* 51 13354
* 9689 13354
+ 13407 13408
= 13409 1
+ 13351 13405
+ 13354 13408
= 13412 13398
= 13408 1
+ 1 12886
+ 13351 13415
+ 5 12903
+ 13354 13417
= 13418 1
+ 13081 13415
+ 51 13420
+ 13085 13417
+ 51 13422
= 13423 313
= 13422 1
+ 12877 13415
+ 1 13426
+ 421 13417
+ 5 13428
= 13429 8
spec 13114 12886 13115
refl 13427
law 13432
subst 13430 13426 13090 13431 13433
spec 13121 13415 13122
subst 13425 13427 13357 13434 13435
refl 13421
law 13437
subst 13424 13420 13357 13436 13438
spec 13400 13415 13401
subst 13419 13421 13358 13439 13440
* 1 13351
+ 13404 13442
* 5 13354
+ 13407 13444
= 13445 1
+ 13351 13442
+ 13354 13444
= 13448 13398
= 13444 1
+ 52 13163
+ 9524 13165
= 13452 1
+ 1 13163
+ 5 13165
= 13455 8
refl 13454
law 13457
subst 13456 13163 12886 13172 13458
+ 1 13165
= 13452 13460
refl 13451
law 13462
subst 13461 52 1 9586 13463
subst 13453 13454 13415 13459 13464
spec 9593 13081 9594
subst 13450 13451 13415 13465 13466
refl 13447
law 13468
subst 13449 13442 13415 13467 13469
+ 1 13444
= 13445 13471
= 13407 1
+ 11661 13204
+ 11661 13206
= 13475 1
+ 51 13204
+ 51 13206
= 13478 313
refl 13477
law 13480
subst 13479 13204 13081 13233 13481
= 13475 13237
refl 13474
law 13484
subst 13483 11661 51 11676 13485
subst 13476 13477 13351 13482 13486
spec 11683 13081 11684
subst 13473 13474 13351 13487 13488
refl 13443
law 13490
subst 13472 13404 13351 13489 13491
subst 13446 13447 13416 13470 13492
spec 9692 13351 13260
subst 13414 13443 13416 13493 13494
subst 13414 13416 13358 13441 13495
refl 13411
law 13497
subst 13413 13405 13358 13496 13498
+ 1 13408
= 13409 13500
refl 13406
law 13502
subst 13501 13404 13351 13489 13503
subst 13410 13411 13359 13499 13504
* 13353 1
+ 55 9690
= 13506 13507
spec 9693 313 9694
spec 13508 13351 13509
subst 13356 13406 13359 13505 13510
subst 13356 13359 12893 13403 13511
* 193 1
s 13513
* 13350 13514
* 13353 12883
= 13516 13506
= 12883 1
+ 13081 51
+ 13085 51
= 13520 1
+ 51 12877
+ 1 13522
spec 11002 12877 11004
+ 12877 51
+ 1 13525
+ 421 51
+ 5 13527
= 13528 8
= 12948 13285
spec 15 12877 1866
spec 13530 51 13531
refl 13526
law 13533
subst 13529 13525 13522 13532 13534
spec 13121 51 13122
subst 13521 13526 13523 13535 13536
subst 13521 13523 13351 13524 13537
s 13081
= 1 13520
+ 13081 0
s 13541
+ 13085 0
s 13543
= 13544 193
add0 13081
law 13546
refl 13542
law 13548
subst 13545 13541 13081 13547 13549
addS 13081 0
law 13551
subst 13521 13542 13539 13550 13552
refl 13519
law 13554
subst 13540 13519 13539 13553 13555
= 12883 193
= 12882 1
* 313 1
* 9689 5
= 13560 1
+ 55 12877
+ 244 421
= 13563 13285
refl 13562
law 13565
subst 13564 55 1 10085 13566
spec 9692 1 13260
subst 13561 13562 13081 13567 13568
= 12882 64
refl 13513
law 13571
subst 13570 193 313 12147 13572
subst 13558 13559 13081 13569 13573
refl 13514
law 13575
subst 13557 13513 13081 13574 13576
subst 13518 13539 13519 13556 13577
subst 13518 13519 13351 13538 13578
refl 13515
law 13580
subst 13517 13514 13351 13579 13581
* 1 12883
= 12884 13583
s 193
= 6423 1
+ 313 51
+ 9689 51
= 13588 1
+ 51 12128
+ 51 12096
= 13591 313
refl 13590
law 13593
subst 13592 12128 313 12130 13594
spec 11548 51 12124
subst 13589 13590 13350 13595 13596
s 313
= 1 13588
+ 313 0
s 13600
+ 9689 0
s 13602
= 13603 193
add0 313
law 13605
refl 13601
law 13607
subst 13604 13600 313 13606 13608
addS 313 0
law 13610
subst 13589 13601 13598 13609 13611
refl 13587
law 13613
subst 13599 13587 13598 13612 13614
= 6423 193
refl 13585
law 13617
subst 13616 193 313 12147 13618
subst 13586 13598 13587 13615 13619
subst 13586 13587 13350 13597 13620
* 13585 13514
refl 13622
law 13623
subst 13584 13585 13350 13621 13624
subst 12885 13515 13352 13582 13625
subst 12885 13352 12893 13512 13626
subst 12885 12893 12896 13349 13627
subst 12880 193 5 12881 13628
mp 12873 12874 13629
intro 13630
mp 12870 1866 13631
intro 13632
gen 13633
mp 196 12864 13634
intro 13635
dne 13636
intro 13637
gen 13638
mp 429 12862 13639
intro 13640
spec 198 1 1866
spec 3417 1 3418
mp 326 13643 1866
subst 1484 1 0 1866 2060
mp 3415 13644 13645
intro 13646
mp 192 13642 13647
intro 13648
gen 13649
mp 420 13641 13650
intro 13651
imp 407 89
all 13653
= 8150 17
imp 13655 89
all 13656
imp 13657 89
imp 13658 89
imp 691 13659
imp 13660 89
imp 13661 89
all 13662
imp 13663 89
* 193 5
spec 397 13665 1866
spec 13664 17 13666
imp 699 89
all 13668
imp 13669 89
spec 13668 1 1866
imp 8157 699
* 459 1
+ 13673 5
= 13674 590
imp 13675 89
all 13676
imp 13677 89
imp 13678 89
imp 5899 13679
imp 13680 89
imp 13681 5908
all 13682
= 400 597
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 268 13688
imp 13689 89
= 597 270
imp 13691 89
all 13692
imp 13693 89
imp 13694 89
imp 268 13695
imp 13696 89
imp 13690 13697
all 13698
all 13699
spec 411 112 1866
spec 13700 17 13701
spec 13683 5 13702
spec 13672 1 13703
mp 407 13704 1866
mp 277 13671 13705
intro 13706
mp 13670 1866 13707
intro 13708
gen 13709
mp 13654 13667 13710
intro 13711
dne 13712
gen 13713
gen 13714
gen 13715
mp 418 13652 13716
intro 13717
mp 406 1866 8296
intro 13719
dne 13720
mp 268 1866 13721
mp 404 1866 1866
intro 13723
intro 13724
mp 406 1866 13725
intro 13726
dne 13727
spec 542 1 1866
= 1 8309
subst 13730 400 127 1866 8317
subst 4570 400 270 8318 13731
mp 271 13729 13732
intro 13733
mp 544 1866 13734
intro 13735
gen 13736
mp 403 13728 13737
intro 13738
dne 13739
mp 274 13722 13740
intro 13741
intro 13742
gen 13743
gen 13744
gen 13745
gen 13746
mp 412 13718 13747
intro 13748
= 386 168
imp 13750 89
all 13751
imp 13752 89
imp 13753 89
imp 384 13754
imp 13755 89
imp 13756 89
all 13757
imp 13758 89
imp 396 13759
all 13760
= 7 168
imp 13762 89
all 13763
imp 13764 89
+ 979 5
= 13766 0
imp 13767 89
all 13768
imp 13769 89
imp 13770 89
imp 13765 13771
imp 13772 89
imp 13773 89
all 13774
imp 13775 89
ind 396
+ 58 0
= 13778 0
imp 13779 89
all 13780
imp 13781 89
imp 13782 89
imp 317 13783
imp 13784 89
spec 13774 0 1866
mp 317 1866 12065
* 193 0
+ 13788 0
= 13789 0
spec 13780 0 1866
* 6 0
+ 13792 0
= 13793 1
mul0 193
law 13795
add0 13788
law 13797
subst 13794 13788 0 13796 13798
mp 13790 13791 13799
intro 13800
mp 13782 13787 13801
intro 13802
mp 13785 13786 13803
intro 13804
mp 13776 13777 13805
+ 646 5
= 13807 380
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 11167 13812
imp 13813 89
imp 13814 89
all 13815
imp 13816 89
mp 390 1866 1866
intro 13818
intro 13819
mp 392 1866 13820
intro 13821
dne 13822
+ 4991 5
= 13824 636
imp 13825 89
all 13826
imp 13827 89
imp 13828 89
imp 11258 13829
imp 13830 89
imp 13831 89
all 13832
imp 13833 89
= 6 380
imp 13835 89
= 6122 636
imp 13837 89
all 13838
imp 13839 89
+ 646 168
= 13841 380
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 13840 13846
imp 13847 89
spec 13832 6 1866
imp 12095 89
= 6127 5
imp 13851 89
all 13852
imp 13853 89
imp 13850 13854
imp 5382 13855
spec 210 6 1866
spec 13856 380 13857
mp 7482 13858 1866
mp 13836 13859 1866
mp 13840 1866 13860
+ 385 6
= 13862 168
spec 13843 1 1866
+ 643 168
= 13865 1
s 386
s 8339
= 13868 193
refl 13867
law 13870
subst 13869 386 17 1866 13871
addS 385 5
law 13873
subst 13866 13867 168 13872 13874
mp 13863 13864 13875
intro 13876
mp 13845 13861 13877
intro 13878
mp 13848 13849 13879
intro 13880
mp 13834 1866 13881
intro 13882
+ 646 0
= 13884 380
imp 13885 89
all 13886
imp 13887 89
imp 13888 89
imp 5130 13889
imp 13890 89
spec 13832 0 1866
spec 317 112 1866
mp 5130 1866 13893
* 380 193
+ 13895 0
= 13896 168
spec 13886 193 1866
+ 8769 0
= 13899 1
+ 385 380
= 8614 1
+ 64 1
+ 64 168
= 13903 13904
= 1 636
= 1 168
refl 6
law 13908
subst 13907 6 380 1866 13909
refl 380
law 13911
subst 13906 380 6 13910 13912
+ 58 6
refl 13914
law 13915
subst 13905 6 380 13913 13916
subst 13902 13862 168 13875 13917
mulS 380 1
law 13919
add0 13895
law 13921
subst 13900 13895 13901 13920 13922
subst 13900 13901 168 13918 13923
mp 13897 13898 13924
intro 13925
mp 13888 13894 13926
intro 13927
mp 13891 13892 13928
intro 13929
mp 13834 1866 13930
intro 13931
mp 13836 13883 13932
intro 13933
dne 13934
mp 13834 1866 13935
intro 13936
gen 13937
mp 389 13823 13938
intro 13939
dne 13940
intro 13941
mp 392 1866 8504
intro 13943
dne 13944
mp 384 13942 13945
mp 13817 1866 13946
intro 13947
gen 13948
mp 395 1866 13949
intro 13950
dne 13951
intro 13952
gen 13953
mp 13761 13806 13954
gen 13955
mp 398 13749 13956
intro 13957
= 8 380
imp 13959 89
all 13960
imp 13961 89
imp 13962 365
imp 326 13963
all 13964
imp 13965 369
imp 13966 89
imp 13967 89
imp 326 13968
imp 13969 89
imp 13970 89
all 13971
imp 13972 89
imp 377 13973
all 13974
imp 216 89
all 13976
imp 13977 89
imp 13978 365
imp 326 13979
all 13980
imp 13981 200
imp 13982 89
imp 13983 89
imp 326 13984
imp 13985 89
imp 13986 89
all 13987
imp 13988 89
ind 377
= 59 168
imp 13991 89
all 13992
imp 13993 89
imp 13978 13994
imp 326 13995
all 13996
imp 102 89
imp 13997 13998
imp 13999 89
imp 14000 89
imp 317 14001
imp 14002 89
spec 13987 193 1866
= 313 0
imp 14005 89
all 14006
imp 14007 89
spec 181 0 1866
imp 108 326
imp 322 14010
all 14011
spec 125 51 1866
spec 14012 1 14013
spec 14011 0 14014
mp 326 14015 1866
mp 13978 14016 1866
mp 14008 14009 14017
intro 14018
dne 14019
intro 14020
intro 14021
gen 14022
mp 13997 1866 14023
mp 102 14024 8132
intro 14025
mp 14000 13787 14026
intro 14027
mp 14003 14004 14028
intro 14029
mp 13989 13990 14030
= 8 636
imp 14032 89
all 14033
imp 14034 89
imp 14035 365
imp 326 14036
all 14037
imp 710 89
imp 14038 14039
imp 14040 89
imp 14041 89
imp 326 14042
imp 14043 89
imp 14044 89
all 14045
imp 14046 89
* 5 168
= 313 14048
imp 14049 89
all 14050
imp 14051 89
* 17 380
= 59 14053
imp 14054 89
all 14055
imp 14056 89
imp 13962 14057
imp 326 14058
all 14059
= 113 14048
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 14060 14065
imp 14066 89
imp 14067 89
imp 14052 14068
imp 14069 89
spec 14045 13327 1866
= 313 168
imp 14072 89
all 14073
imp 14074 89
spec 333 1 1866
spec 332 6 14076
mp 326 14077 1866
spec 317 5 1866
mp 14075 14078 14079
mp 14052 1866 14080
imp 13907 89
= 70 112
imp 14083 89
all 14084
imp 14085 89
= 70 148
imp 14087 89
all 14088
imp 14089 89
imp 14086 14090
spec 346 1 1866
spec 345 5 14092
spec 14091 168 14093
imp 445 494
imp 326 14095
spec 14096 1 1866
mp 326 14097 1866
spec 348 17 11382
spec 209 168 11380
mp 13962 14100 1866
mp 14082 14101 1866
mp 384 14099 14102
mp 361 14098 14103
mp 365 14094 14104
mp 14057 1866 14105
intro 14106
= 64 14048
spec 14055 5 1866
= 3205 14053
subst 1484 1 168 1866 2060
* 1 380
= 385 14112
spec 66 168 1866
spec 14113 5 14114
subst 14110 168 1 14111 14115
mp 14108 14109 14116
intro 14117
mp 14057 1866 14118
intro 14119
mp 14082 14107 14120
intro 14121
dne 14122
intro 14123
intro 14124
gen 14125
mp 14060 1866 14126
= 8 14048
imp 14128 89
all 14129
imp 14130 89
spec 7268 1 7269
spec 9000 13327 14132
mp 121 14133 1866
spec 356 1 1866
spec 355 6 14135
mp 14075 14136 14079
mp 14131 14134 14137
mp 14064 14127 14138
intro 14139
mp 14067 14081 14140
intro 14141
mp 14070 14071 14142
intro 14143
intro 14144
mp 121 1866 1866
intro 14146
intro 14147
mp 370 1866 14148
intro 14149
dne 14150
mp 121 14145 14151
intro 14152
mp 368 1866 1866
intro 14154
intro 14155
mp 370 1866 14156
intro 14157
dne 14158
mp 368 14153 14159
intro 14160
mp 371 1866 1866
intro 14162
intro 14163
mp 373 1866 14164
intro 14165
dne 14166
mp 371 14161 14167
intro 14168
mp 373 1866 7439
intro 14170
dne 14171
mp 326 14169 14172
intro 14173
mp 374 14174 1866
mp 14047 1866 14175
intro 14176
gen 14177
mp 376 1866 14178
intro 14179
dne 14180
intro 14181
gen 14182
mp 13975 14031 14183
gen 14184
mp 379 13958 14185
intro 14186
+ 9527 1
= 14188 69
imp 14189 89
all 14190
imp 14191 89
= 25 9527
imp 14193 89
all 14194
imp 14195 89
= 113 10364
imp 14197 89
all 14198
imp 14199 89
+ 10364 1
= 14201 5
imp 14202 89
all 14203
imp 14204 89
imp 14205 121
imp 14200 14206
spec 9001 9524 9002
spec 14207 59 14208
= 5 9524
imp 4250 121
spec 110 5 1866
spec 14211 9524 14212
= 1 9527
refl 9524
law 14215
subst 14214 9524 5 9550 14216
mp 14210 14213 14217
mp 14196 14209 14218
= 14201 148
imp 14220 89
all 14221
imp 14222 89
imp 326 14223
imp 11189 14224
= 147 10375
imp 14226 89
all 14227
imp 14228 89
imp 108 14229
imp 9051 14230
all 14231
= 1689 112
imp 14233 89
all 14234
imp 14235 89
+ 3484 1
= 14237 148
imp 14238 89
all 14239
imp 14240 89
imp 108 14241
imp 14236 14242
all 14243
all 14244
spec 157 5 1866
spec 14245 5 14246
spec 14232 51 14247
spec 14225 1 14248
mp 7474 14249 7476
mp 326 14250 1866
mp 14192 14219 14251
intro 14252
gen 14253
gen 14254
mp 357 14187 14255
intro 14256
+ 12098 1
= 14258 12096
imp 14259 89
all 14260
imp 14261 89
= 10242 18
imp 14263 89
all 14264
imp 14265 89
imp 14266 8998
all 14267
spec 166 5 1866
spec 14268 1 14269
spec 164 51 14270
= 169 12096
imp 14272 89
all 14273
imp 14274 89
= 14258 168
imp 14276 89
all 14277
imp 14278 89
+ 10519 1
= 14280 380
imp 14281 89
all 14282
imp 14283 89
= 14280 5
imp 14285 89
all 14286
imp 14287 89
imp 5382 14288
imp 14284 14289
+ 9701 1
= 14291 17
imp 14292 89
all 14293
imp 14294 89
= 14291 5
imp 14296 89
all 14297
imp 14298 89
imp 108 14299
imp 14295 14300
all 14301
spec 125 12096 1866
spec 14302 6 14303
spec 14290 12128 14304
= 12096 6
imp 12100 14288
spec 110 12096 1866
spec 14307 6 14308
subst 13907 6 9689 12117 13909
subst 12100 9689 6 14310 12097
mp 14306 14309 14311
mp 14279 14305 14312
= 7 12096
imp 14314 89
all 14315
imp 14316 89
= 740 168
imp 14318 89
all 14319
imp 14320 89
imp 186 5382
imp 14321 14322
spec 5391 193 5392
spec 14323 12128 14324
mp 173 14325 1866
= 193 12128
imp 12127 186
spec 110 193 1866
spec 14328 12128 14329
subst 12131 12128 313 12130 12145
subst 12127 313 12128 14331 12147
mp 14327 14330 14332
mp 14317 14326 14333
mp 14275 14313 14334
mp 14262 14271 14335
intro 14336
gen 14337
gen 14338
mp 350 14257 14339
intro 14340
= 10027 430
imp 14342 89
all 14343
imp 14344 89
* 112 64
= 14346 69
spec 14343 64 1866
* 127 2881
= 14349 1
* 335 5
* 10375 17
= 14352 3205
refl 14351
law 14354
subst 14353 335 17 1866 14355
= 1 14352
spec 10875 1 10876
spec 10410 5 14358
subst 14357 14351 14346 14359 14355
subst 14350 14351 69 14356 14360
mp 14347 14348 14361
intro 14362
mp 14345 1866 14363
intro 14364
gen 14365
mp 338 1866 14366
intro 14367
dne 14368
intro 14369
gen 14370
gen 14371
gen 14372
mp 347 14341 14373
intro 14374
+ 11661 1
= 14376 69
imp 14377 89
all 14378
imp 14379 89
= 313 11661
imp 14381 89
all 14382
imp 14383 89
= 14376 5
imp 14385 89
all 14386
imp 14387 89
imp 14388 326
imp 14384 14389
spec 14012 11661 14013
spec 14390 59 14391
= 51 11661
= 51 1
imp 14394 326
spec 110 51 1866
spec 14395 11661 14396
= 1 11661
refl 11661
law 14399
subst 14398 11661 51 11676 14400
mp 14393 14397 14401
mp 14384 14392 14402
= 14376 148
imp 14404 89
all 14405
imp 14406 89
imp 326 14407
imp 571 14408
= 9062 10375
imp 14410 89
all 14411
imp 14412 89
imp 108 14413
imp 441 14414
all 14415
spec 9077 5 9078
spec 14416 51 14417
spec 14409 1 14418
mp 322 14419 1866
mp 326 14420 1866
mp 14380 14403 14421
intro 14422
intro 14423
gen 14424
gen 14425
mp 334 14375 14426
intro 14427
imp 97 317
spec 175 0 1866
spec 14429 1 14430
mp 97 14431 11149
gen 14432
mp 318 14428 14433
intro 14434
= 51 251
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 249 14440
imp 14441 89
= 51 270
imp 14443 89
all 14444
imp 14445 89
imp 14446 89
imp 268 14447
imp 14448 89
= 51 289
imp 14450 89
all 14451
imp 14452 89
imp 14453 89
imp 287 14454
imp 14455 89
imp 14449 14456
imp 262 14457
all 14458
all 14459
imp 14442 89
imp 14460 14461
imp 14462 89
imp 14463 89
imp 14442 14464
imp 14465 89
imp 14466 89
all 14467
imp 14468 89
spec 310 51 1866
s 11661
= 243 14471
imp 14472 89
all 14473
imp 14474 89
* 1 14471
+ 14476 51
= 51 14477
imp 14478 89
all 14479
imp 14480 89
imp 14481 89
imp 14475 14482
imp 14483 89
* 168 51
s 14485
= 7 14486
imp 14487 89
all 14488
imp 14489 89
* 1 14486
+ 14491 5
= 51 14492
imp 14493 89
all 14494
imp 14495 89
imp 14496 89
imp 14490 14497
imp 14498 89
* 281 51
s 14500
= 280 14501
imp 14502 89
all 14503
imp 14504 89
* 1 14501
+ 14506 278
= 51 14507
imp 14508 89
all 14509
imp 14510 89
imp 14511 89
imp 14505 14512
imp 14513 89
imp 14499 14514
imp 262 14515
all 14516
all 14517
imp 14484 89
imp 14518 14519
imp 14520 89
imp 14521 89
imp 14484 14522
imp 14523 89
spec 14467 51 1866
+ 242 0
= 14526 14471
spec 14473 0 1866
= 14526 1
+ 51 51
= 1 14471
= 14471 1
= 1 14530
= 14530 1
+ 51 0
s 14535
= 14536 193
add0 51
law 14538
refl 14536
law 14540
subst 14537 14535 51 14539 14541
addS 51 0
law 14543
subst 14534 14536 242 14542 14544
refl 14530
law 14546
subst 14533 14530 242 14545 14547
= 14471 193
refl 14471
law 14550
subst 14549 11661 51 11676 14551
subst 14532 242 14530 14548 14552
subst 14531 14471 14530 14553 14551
+ 14530 0
add0 14530
law 14556
= 14526 12133
refl 14526
law 14559
subst 14558 242 14530 14548 14560
subst 14529 14555 14530 14557 14561
subst 14529 14530 14471 14554 14562
mp 14527 14528 14563
intro 14564
mp 14475 1866 14565
* 0 14471
+ 14567 51
= 51 14568
spec 14479 0 1866
= 1 14568
= 14568 1
+ 0 51
spec 3 51 1866
= 14568 12128
= 14567 1
* 0 14530
spec 49 14530 1866
= 14567 48
refl 14567
law 14580
subst 14579 14471 14530 14553 14581
subst 14576 14577 0 14578 14582
refl 14568
law 14584
subst 14575 14567 0 14583 14585
subst 14572 14573 51 14574 14586
subst 14571 14568 51 14587 14585
mp 14569 14570 14588
intro 14589
mp 14481 14566 14590
intro 14591
mp 14484 1866 14592
mp 14518 1866 7538
mp 14484 14594 14592
intro 14595
mp 14521 14593 14596
intro 14597
mp 14524 14525 14598
intro 14599
mp 14469 14470 14600
intro 14601
mp 312 14435 14602
intro 14603
mp 186 1866 8846
intro 14605
dne 14606
intro 14607
gen 14608
gen 14609
mp 241 14604 14610
intro 14611
imp 1484 89
spec 209 5 11380
imp 369 361
spec 206 5 1866
spec 14615 1 14616
mp 200 14617 1866
mp 204 14614 14618
spec 14211 1 14212
subst 1484 1 5 1866 2060
mp 104 14620 14621
mp 108 1866 14622
intro 14623
mp 14613 14619 14624
intro 14625
gen 14626
gen 14627
mp 237 14612 14628
intro 14629
imp 117 89
= 221 220
* 112 193
= 220 14633
= 17 112
imp 14634 14635
imp 1311 14636
= 14633 221
= 112 5
imp 14638 14639
imp 8998 14640
all 14641
spec 226 5 1866
spec 14642 17 14643
spec 14637 1 14644
imp 14039 445
spec 206 17 1866
spec 14646 5 14647
mp 14631 14648 1866
mp 457 14645 14649
* 112 6
= 1 14651
refl 220
law 14653
subst 14652 220 221 1866 14654
mp 14632 14650 14655
subst 5119 5 17 14656 5121
mp 37 1866 14657
intro 14658
= 14633 220
imp 14660 3402
imp 132 14661
* 127 193
= 14663 221
= 127 5
imp 14664 14665
imp 7265 14666
all 14667
spec 226 17 1866
spec 14668 5 14669
spec 14662 1 14670
mp 117 14671 1866
mp 222 14672 1866
mp 37 1866 14673
intro 14674
mp 14631 14659 14675
intro 14676
dne 14677
intro 14678
gen 14679
gen 14680
gen 14681
mp 230 14630 14682
intro 14683
= 13327 0
= 127 128
= 1 9707
refl 10523
law 14688
subst 14687 10523 112 10527 14689
subst 14686 0 1 13645 14690
subst 3471 113 17 1866 14691
intro 14692
= 13903 0
= 10193 0
imp 14695 191
spec 218 64 1866
spec 14696 1 14697
+ 2881 5
= 14699 1
= 1 14048
mulS 1 5
law 14702
refl 13327
law 14704
subst 14701 13327 13903 14703 14705
subst 14700 13327 0 1866 14706
mp 14694 14698 14707
mp 191 14693 14708
intro 14709
+ 14651 13327
+ 14651 0
= 14711 14712
+ 1 14048
= 14714 12133
= 14048 0
imp 14715 14716
+ 1 14053
= 14718 13
= 14053 5
imp 14719 14720
all 14721
spec 46 13327 1866
spec 14722 0 14723
spec 14717 14651 14724
* 127 168
+ 14726 14048
= 14727 1
* 113 6
* 7080 168
= 14730 1
* 17 6
* 112 168
= 14733 1
+ 14726 0
= 1 14735
add0 14651
law 14737
refl 14712
law 14739
subst 14736 14712 14651 14738 14740
= 1 14726
refl 14651
law 14743
subst 14742 14651 14732 1866 14744
subst 14734 14651 14712 14741 14745
* 1 168
= 14730 14747
refl 14729
law 14749
subst 14748 113 17 1866 14750
subst 14731 14732 14712 14746 14751
+ 3192 112
+ 64 14753
+ 1 14754
= 1 14730
* 7275 9689
+ 5 127
* 14758 12080
= 14759 1
+ 1 64
+ 14761 14753
+ 12360 1
+ 5 10193
= 14763 14764
spec 22 64 9473
spec 14765 14753 14766
* 1 9689
* 112 9689
+ 14768 14769
* 5 12080
* 127 12080
+ 14771 14772
= 14773 1
+ 14761 14769
+ 12360 14772
= 14776 14763
= 14772 1
+ 112 3192
spec 9926 3192 9927
+ 10364 148
* 127 51
+ 14782 146
= 14783 1
+ 112 148
+ 127 146
= 14786 128
refl 14785
law 14788
subst 14787 148 3192 10900 14789
= 14783 12670
spec 53 112 1866
refl 14781
law 14793
subst 14791 10364 112 14792 14794
subst 14784 14785 14779 14790 14795
* 127 313
+ 14782 10027
= 14797 14798
spec 12438 51 12439
spec 14799 5 14800
subst 14778 14781 14779 14796 14801
subst 14778 14779 14753 14780 14802
refl 14775
law 14804
subst 14777 14769 14753 14803 14805
+ 1 14772
= 14773 14807
= 14771 1
+ 52 64
+ 9524 2881
+ 1 2881
= 14811 14812
refl 14810
law 14814
subst 14813 52 1 9586 14815
spec 9593 5 9594
subst 14809 14810 14761 14816 14817
refl 14770
law 14819
subst 14808 14768 14761 14818 14820
subst 14774 14775 14762 14806 14821
* 14758 1
+ 59 10027
= 14823 14824
spec 79 112 9604
spec 14825 9689 14826
subst 14760 14770 14762 14822 14827
subst 14760 14762 14755 14767 14828
* 7275 6
* 14758 168
= 14831 14823
refl 14830
law 14833
subst 14832 6 9689 12117 14834
spec 9926 1 9927
subst 14748 113 7275 14836 14750
subst 14731 14830 14757 14835 14837
subst 14731 14757 14755 14829 14838
subst 14756 14729 14755 14839 14750
+ 14753 14761
+ 10175 127
+ 14842 12360
= 14843 1
+ 64 112
+ 1 14845
+ 3192 14846
+ 2881 127
+ 5 14848
+ 10175 14849
= 14850 1
+ 3192 14845
+ 1 14852
+ 10175 14848
+ 5 14854
= 14855 8
+ 10175 10193
+ 2881 11534
= 14857 14858
spec 12562 64 12563
spec 14859 112 14860
refl 14853
law 14862
subst 14856 14852 14754 14861 14863
spec 12562 1 12563
spec 11536 14845 14865
subst 14851 14853 14755 14864 14866
+ 112 14761
+ 3192 14868
+ 127 12360
+ 10175 14870
= 14871 11534
= 14870 1
+ 112 64
+ 1 14874
+ 127 2881
+ 5 14876
= 14877 8
spec 9926 64 9927
refl 14875
law 14880
subst 14878 14874 14845 14879 14881
spec 9948 64 9949
subst 14873 14875 14846 14882 14883
refl 14869
law 14885
subst 14872 14868 14846 14884 14886
+ 14842 1
+ 10175 128
= 14888 14889
+ 10290 5
+ 14891 1
= 14892 12558
all 14893
spec 23 3192 1866
spec 14894 112 14895
spec 14890 14761 14896
subst 14844 14869 14847 14887 14897
subst 14844 14847 14755 14867 14898
+ 14753 13327
+ 14842 14048
= 14901 14888
= 14048 1
= 14048 59
subst 14904 6 9689 12117 14705
subst 14903 14768 14761 14818 14905
refl 14900
law 14907
subst 14902 13327 14761 14906 14908
= 14727 14714
= 14726 1
= 14726 10027
subst 14912 6 9689 12117 14744
subst 14911 14769 14753 14803 14913
refl 14711
law 14915
subst 14910 14651 14753 14914 14916
subst 14728 14900 14841 14909 14917
subst 14728 14841 14755 14899 14918
subst 14728 14755 14729 14840 14919
subst 14728 14729 14712 14752 14920
mp 14713 14725 14921
mp 14685 14710 14922
mp 3402 1866 14923
intro 14924
gen 14925
mp 116 1866 14926
intro 14927
dne 14928
intro 14929
intro 14930
gen 14931
gen 14932
gen 14933
mp 227 14684 14934
intro 14935
+ 5 193
= 14937 0
= 193 0
imp 14938 14939
imp 217 14940
all 14941
= 12133 0
= 0 0
imp 14943 14944
ind 217
refl 0
law 14947
intro 14948
mp 14945 14946 14949
= 9 0
nz 8
law 14952
s 18
= 14954 1
+ 17 6
= 1 14956
addS 5 1
law 14958
refl 14937
law 14960
subst 14957 14937 9 14959 14961
subst 14955 14937 0 1866 14962
mp 14951 14953 14963
intro 14964
dne 14965
intro 14966
intro 14967
gen 14968
mp 14942 14950 14969
gen 14970
mp 219 14936 14971
intro 14972
spec 5391 1 5392
spec 11143 5 14974
spec 6404 1 6405
mp 108 14976 1866
mp 187 14977 1866
mp 186 14975 14978
mp 204 14979 1866
mp 7519 7520 14980
intro 14981
dne 14982
intro 14983
intro 14984
gen 14985
gen 14986
mp 215 14973 14987
intro 14988
mp 192 13642 1866
spec 1303 1 1866
+ 636 5
= 14992 1
= 1 133
refl 135
law 14995
subst 14994 135 17 1866 14996
subst 5005 17 135 14997 5013
= 14992 128
+ 51 7275
+ 112 193
+ 127 6
= 1 15002
= 15002 1
+ 112 313
+ 127 9689
= 15006 1
+ 51 113
+ 51 7080
= 15009 313
refl 15008
law 15011
subst 15010 113 7275 14836 15012
+ 127 313
+ 51 128
= 15014 15015
spec 9938 51 9939
spec 15016 1 15017
subst 15007 15008 15000 15013 15018
= 15002 128
refl 15001
law 15021
subst 15020 193 313 12147 15022
subst 15004 15005 15000 15019 15023
subst 15003 15001 15000 15024 15022
+ 10319 1
+ 9670 5
= 15027 1
+ 9670 1
= 15029 15015
spec 11549 112 11550
spec 15030 1 15031
subst 15028 15008 15000 15013 15032
= 14992 13
refl 740
law 15035
subst 15034 380 10319 10537 15036
subst 14993 15026 15000 15033 15037
subst 14993 15000 15001 15025 15038
subst 14999 193 5 12881 15039
subst 14993 135 17 14998 15040
mp 1264 14991 15041
intro 15042
mp 1305 1866 15043
intro 15044
gen 15045
mp 196 14990 15046
intro 15047
dne 15048
mp 1267 1866 15049
intro 15050
= 112 113
= 1 10523
refl 12103
law 15054
subst 15053 12103 17 12508 15055
subst 15052 0 1 13645 15056
subst 5675 25 5 1866 15057
mp 37 1866 15058
intro 15059
dne 15060
mp 1267 1866 15061
intro 15062
mp 192 15051 15063
intro 15064
dne 15065
mp 1267 1866 15066
intro 15067
gen 15068
mp 107 1866 15069
intro 15070
dne 15071
intro 15072
intro 15073
gen 15074
gen 15075
mp 211 14989 15076
intro 15077
= 8 168
imp 15079 89
all 15080
imp 15081 89
imp 238 15082
all 15083
imp 206 15084
all 15085
imp 97 89
imp 15087 13978
all 15088
ind 206
mp 97 1866 11149
intro 15091
dne 15092
intro 15093
gen 15094
mp 15089 15090 15095
= 25 380
imp 15097 89
all 15098
imp 15099 89
spec 175 1 1866
spec 174 17 15101
spec 14646 1 1866
= 637 6
imp 15104 89
all 15105
imp 15106 89
imp 710 15107
spec 175 17 1866
spec 15108 1 15109
mp 121 15110 1866
subst 5388 193 5 12881 15111
mp 1267 1866 15112
intro 15113
mp 369 15103 15114
mp 361 15102 15115
subst 14035 193 5 12881 15116
mp 15100 1866 15117
intro 15118
gen 15119
mp 196 14990 15120
intro 15121
dne 15122
mp 15082 1866 15123
intro 15124
spec 97 6 1866
subst 13962 0 1 13645 15126
mp 15082 1866 15127
intro 15128
mp 192 15125 15129
intro 15130
dne 15131
intro 15132
gen 15133
intro 15134
gen 15135
mp 15086 15096 15136
mp 207 15078 15137
intro 15138
imp 14939 89
= 6 193
imp 15141 89
all 15142
imp 15143 89
imp 15140 15144
imp 198 15145
all 15146
imp 14944 89
= 0 193
imp 15149 89
all 15150
imp 15151 89
imp 15148 15152
ind 198
mp 14944 1866 14948
intro 15155
dne 15156
intro 15157
mp 15153 15154 15158
= 193 193
spec 15142 1 1866
refl 193
law 15162
mp 15160 15161 15163
intro 15164
intro 15165
intro 15166
gen 15167
mp 15147 15159 15168
mp 199 15139 15169
intro 15170
mp 186 14975 1866
spec 110 1 1866
spec 109 5 15173
subst 5119 5 1 1866 5121
mp 1484 15174 15175
mp 204 15172 15176
mp 7519 7520 15177
intro 15178
intro 15179
gen 15180
gen 15181
mp 190 15171 15182
intro 15183
nz 1
law 15185
= 14937 12101
+ 1 6
= 15188 12133
= 6 0
imp 15189 15190
+ 1 168
= 15192 13
= 168 5
imp 15193 15194
all 15195
spec 46 193 1866
spec 15196 0 15197
spec 15191 5 15198
= 14956 1
= 1 12103
refl 12101
law 15202
subst 15201 12101 5 12107 15203
subst 12079 5 12101 15204 1866
+ 17 9689
= 15206 1
+ 17 313
= 15208 12089
spec 9779 51 9780
spec 15209 1 15210
subst 15207 11001 12076 12087 15211
= 14956 25
subst 15213 193 313 12147 14961
subst 15200 11000 12076 15212 15214
subst 15200 12076 7 12122 15215
subst 15200 7 12101 15205 15216
mp 15187 15199 15217
mp 14939 15186 15218
mp 89 1866 15219
intro 15220
gen 15221
mp 179 1866 15222
intro 15223
dne 15224
intro 15225
gen 15226
mp 182 15184 15227
intro 15228
spec 14319 1 1866
+ 380 5
= 15231 193
= 1 135
refl 25
law 15234
subst 15233 25 5 1866 15235
subst 5119 5 25 15236 5121
= 15231 1
+ 51 42
s 25
s 135
= 1 15241
= 15241 1
+ 42 51
+ 5 112
+ 15245 51
= 15246 1
+ 1 12080
spec 11002 17 11004
+ 1 12098
+ 5 10519
= 15251 8
refl 15250
law 15253
subst 15252 12098 12080 12503 15254
+ 15245 1
= 15256 9777
spec 22 17 9473
spec 15257 51 15258
subst 15247 15250 15248 15255 15259
subst 15247 15248 15239 15249 15260
s 42
= 1 15246
+ 42 0
s 15264
+ 15245 0
s 15266
= 15267 193
add0 42
law 15269
refl 15265
law 15271
subst 15268 15264 42 15270 15272
addS 42 0
law 15274
subst 15247 15265 15262 15273 15275
refl 15244
law 15277
subst 15263 15244 15262 15276 15278
= 15241 193
spec 7276 1 7277
refl 15240
law 15282
subst 15280 25 42 15281 15283
subst 15243 15262 15244 15279 15284
subst 15243 15244 15239 15261 15285
subst 15242 15240 15239 15286 15283
+ 10319 5
= 15288 1
+ 51 135
= 15290 313
refl 12089
law 15292
subst 15291 25 42 15281 15293
= 15026 15008
spec 11549 17 11550
spec 15295 1 15296
subst 15289 12089 15239 15294 15297
= 15231 13
refl 169
law 15300
subst 15299 168 12080 12518 15301
subst 15238 12088 15239 15298 15302
subst 15238 15239 15240 15287 15303
subst 15232 25 5 15237 15304
mp 170 15230 15305
intro 15306
mp 14321 1866 15307
intro 15308
gen 15309
mp 107 1866 15310
intro 15311
dne 15312
intro 15313
gen 15314
gen 15315
mp 176 15229 15316
intro 15317
spec 130 1 1866
+ 113 5
= 15320 18
= 10242 113
= 7080 112
imp 15322 15323
= 6958 8
= 6957 5
imp 15325 15326
all 15327
spec 40 113 1866
spec 15328 17 15329
spec 15324 5 15330
+ 7080 17
= 15332 1
+ 1 15245
+ 133 5
= 1 15335
= 15335 1
+ 17 127
+ 15338 5
= 15339 1
+ 5 7275
spec 32 112 9795
+ 17 7080
= 15343 25
refl 9777
law 15345
subst 15344 113 7275 14836 15346
+ 15338 1
+ 17 128
= 15348 15349
spec 9431 112 9432
spec 15350 1 15351
subst 15340 9777 15341 15347 15352
subst 15340 15341 15334 15342 15353
= 15335 13
spec 9926 5 9927
refl 159
law 15357
subst 15355 135 15245 15356 15358
subst 15337 15256 15334 15354 15359
subst 15336 159 15334 15360 15358
+ 7275 5
+ 14758 17
= 15363 1
+ 1 135
+ 5 133
= 15366 8
refl 15365
law 15368
subst 15367 135 15245 15356 15369
+ 14758 1
= 15371 9947
spec 22 112 9473
spec 15372 5 15373
subst 15364 15365 15334 15370 15374
= 15332 42
refl 15320
law 15377
subst 15376 113 7275 14836 15378
subst 15333 15362 15334 15375 15379
subst 15333 15334 159 15361 15380
subst 15333 159 18 1866 15381
mp 15321 15331 15382
mp 114 15319 15383
intro 15384
mp 132 1866 15385
intro 15386
gen 15387
mp 162 1866 15388
intro 15389
dne 15390
intro 15391
gen 15392
gen 15393
gen 15394
mp 167 15318 15395
intro 15396
* 446 112
+ 15398 1
= 15399 146
imp 15400 89
all 15401
imp 15402 89
* 590 127
+ 15404 1
= 15405 15398
imp 15406 89
all 15407
imp 15408 89
+ 3192 10027
+ 15398 15410
= 15411 146
spec 15407 15410 1866
+ 10175 64
+ 15404 15414
= 15415 3513
= 1 9322
refl 553
law 15418
subst 15417 553 127 1866 15419
subst 4521 127 553 15420 4661
* 9322 5
+ 10175 15422
+ 15404 15423
* 9322 1
= 15424 15425
= 1 7080
refl 113
law 15428
subst 15427 113 17 1866 15429
subst 5005 17 113 15430 5013
= 15424 1
+ 3192 10290
+ 4453 15433
+ 64 15434
* 553 113
* 9322 7080
= 1 15437
= 15437 1
+ 5 446
* 15440 7275
+ 17 590
* 15442 14758
= 15443 1
+ 64 3192
+ 4453 10290
+ 15445 15446
+ 2881 10175
* 127 590
+ 4175 15449
+ 15448 15450
= 15451 1
+ 3192 15446
+ 64 15453
+ 10175 15450
+ 2881 15455
= 15456 10193
+ 10175 9401
+ 4175 11534
= 15458 15459
spec 12562 4453 12563
spec 15460 10290 15461
refl 15454
law 15463
subst 15457 15453 15434 15462 15464
+ 15448 1
= 15466 14858
spec 10310 3192 10311
spec 15467 15446 15468
subst 15452 15454 15435 15465 15469
* 5 7275
* 446 7275
+ 15471 15472
* 17 14758
* 590 14758
+ 15474 15475
= 15476 1
+ 15445 15472
+ 15448 15475
= 15479 15466
= 15475 1
+ 9686 15398
+ 4183 15404
= 15483 1
+ 4453 15398
+ 4175 15404
= 15486 9401
spec 3490 112 3491
refl 15485
law 15489
subst 15487 15398 10290 15488 15490
+ 1 15404
= 15483 15492
refl 15482
law 15494
subst 15493 9686 4453 10011 15495
subst 15484 15485 15446 15491 15496
* 590 8
+ 4183 3463
= 15498 15499
* 597 8
+ 3523 3462
= 15501 15502
all 15503
spec 74 446 1866
spec 15504 1 15505
spec 15500 112 15506
subst 15481 15482 15446 15497 15507
refl 15478
law 15509
subst 15480 15472 15446 15508 15510
+ 1 15475
= 15476 15512
= 15474 1
+ 59 3192
+ 69 10175
= 15516 12382
refl 15515
law 15518
subst 15517 59 64 3208 15519
spec 9541 1 9542
spec 72 112 15521
subst 15514 15515 15445 15520 15522
refl 15473
law 15524
subst 15513 15471 15445 15523 15525
subst 15477 15478 15447 15511 15526
* 15442 1
+ 70 3463
= 15528 15529
* 135 1
+ 335 59
= 15531 15532
all 15533
spec 80 5 1866
spec 15534 446 15535
spec 15530 7275 15536
subst 15444 15473 15447 15527 15537
subst 15444 15447 15435 15470 15538
* 15440 113
* 15442 7080
= 15541 15528
refl 15540
law 15543
subst 15542 113 7275 14836 15544
* 1 7080
= 15437 15546
spec 2870 5 2871
refl 15436
law 15549
subst 15547 553 15440 15548 15550
subst 15439 15540 15441 15545 15551
subst 15439 15441 15435 15539 15552
subst 15438 15436 15435 15553 15550
+ 4453 3192
+ 64 15555
+ 10290 15556
+ 4175 10175
+ 2881 15558
+ 15449 15559
= 15560 1
+ 10290 15555
+ 64 15562
+ 15449 15558
+ 2881 15564
= 15565 10193
= 15564 1
+ 10290 3192
+ 4453 15568
+ 15449 10175
+ 4175 15570
= 15571 9401
+ 15449 1
+ 1 15449
= 15573 15574
spec 15 10290 1866
spec 15575 3192 15576
refl 15569
law 15578
subst 15572 15568 15433 15577 15579
+ 15449 9401
+ 4175 15573
= 15581 15582
* 446 597
+ 15584 8
+ 15584 1
+ 5 15586
= 15585 15587
all 15588
spec 34 10290 1866
spec 15589 4453 15590
spec 15583 3192 15591
subst 15567 15569 15434 15580 15592
refl 15563
law 15594
subst 15566 15562 15434 15593 15595
+ 15449 10193
+ 2881 15573
= 15597 15598
spec 15589 64 15590
spec 15599 15555 15600
subst 15561 15563 15435 15596 15601
* 553 1
+ 3192 15603
+ 10290 15604
+ 15449 15423
= 15606 15573
= 15423 1
+ 64 4453
+ 3192 15609
+ 2881 4175
+ 10175 15611
= 15612 1
+ 3192 4453
+ 64 15614
+ 10175 4175
+ 2881 15616
= 15617 10193
spec 12383 4453 12384
refl 15615
law 15620
subst 15618 15614 15555 15619 15621
spec 14859 4453 14860
subst 15613 15615 15556 15622 15623
= 15423 11534
= 15422 1
* 15440 1
* 15442 5
= 15628 1
+ 59 9686
+ 69 4183
= 15631 1
+ 64 9686
+ 2881 4183
= 15634 10193
refl 15633
law 15636
subst 15635 9686 4453 10011 15637
= 15631 10015
refl 15630
law 15640
subst 15639 59 64 3208 15641
subst 15632 15633 15609 15638 15642
spec 15530 1 15536
subst 15629 15630 15609 15643 15644
= 15422 64
refl 15603
law 15647
subst 15646 553 15440 15548 15648
subst 15626 15627 15609 15645 15649
refl 15604
law 15651
subst 15625 15603 15609 15650 15652
subst 15608 15610 15556 15624 15653
refl 15605
law 15655
subst 15607 15604 15556 15654 15656
+ 1 15423
= 15424 15658
+ 15398 15604
refl 15660
law 15661
subst 15659 15398 10290 15488 15662
subst 15432 15605 15557 15657 15663
subst 15432 15557 15435 15602 15664
subst 15432 15435 15436 15554 15665
subst 15426 113 17 15431 15666
subst 15416 553 127 15421 15667
mp 15412 15413 15668
intro 15669
mp 15409 1866 15670
intro 15671
gen 15672
mp 116 1866 15673
intro 15674
dne 15675
mp 15403 1866 15676
intro 15677
gen 15678
mp 131 1866 15679
intro 15680
dne 15681
intro 15682
intro 15683
gen 15684
gen 15685
gen 15686
gen 15687
mp 158 15397 15688
intro 15689
+ 1177 1
= 15691 133
imp 15692 89
all 15693
imp 15694 89
+ 3327 1
= 15696 1177
imp 15697 89
all 15698
imp 15699 89
+ 1177 8
= 15701 133
spec 15698 8 1866
+ 3327 18
= 15704 7275
+ 9322 1
= 15704 15706
= 15704 1
+ 112 446
+ 5 15709
+ 1 15710
+ 553 113
+ 9322 7080
= 1 15713
= 15713 1
+ 15440 7275
+ 15442 14758
= 15717 1
+ 1 15709
+ 5 15719
spec 32 15709 9795
+ 446 7275
+ 5 15722
+ 590 14758
+ 17 15724
= 15725 25
= 15724 1
+ 1 1177
+ 5 3327
= 15729 8
spec 2870 112 2871
refl 15728
law 15732
subst 15730 1177 15709 15731 15733
+ 590 8
+ 5 1030
= 15735 15736
+ 597 8
+ 5 2321
= 15738 15739
all 15740
spec 34 446 1866
spec 15741 1 15742
spec 15737 112 15743
subst 15727 15728 15719 15734 15744
refl 15723
law 15746
subst 15726 15722 15719 15745 15747
+ 15442 1
+ 17 1030
= 15749 15750
spec 9431 446 9432
spec 15751 7275 15752
subst 15718 15723 15720 15748 15753
subst 15718 15720 15711 15721 15754
+ 15440 113
+ 15442 7080
= 15757 15749
refl 15756
law 15759
subst 15758 113 7275 14836 15760
+ 1 7080
= 15713 15762
refl 15712
law 15764
subst 15763 553 15440 15548 15765
subst 15715 15756 15716 15761 15766
subst 15715 15716 15711 15755 15767
subst 15714 15712 15711 15768 15765
+ 15709 13
+ 127 590
+ 15771 9482
= 15772 1
+ 1 15440
+ 112 15774
+ 5 15442
+ 127 15776
= 15777 1
+ 112 15440
+ 1 15779
+ 127 15442
+ 5 15781
= 15782 8
+ 127 25
= 15784 15349
spec 9938 5 9939
spec 15785 446 15786
refl 15780
law 15788
subst 15783 15779 15710 15787 15789
spec 9948 15440 9949
subst 15778 15780 15711 15790 15791
+ 446 13
+ 112 15793
+ 590 9482
+ 127 15795
= 15796 128
= 15795 1
+ 1 553
+ 5 9322
= 15800 8
refl 15799
law 15802
subst 15801 553 15440 15548 15803
spec 15737 5 15743
subst 15798 15799 15774 15804 15805
refl 15794
law 15807
subst 15797 15793 15774 15806 15808
+ 15771 1
+ 127 1030
= 15810 15811
+ 553 1
= 15813 9935
all 15814
spec 23 112 1866
spec 15815 446 15816
spec 15812 13 15817
subst 15773 15794 15775 15809 15818
subst 15773 15775 15711 15792 15819
+ 15709 8
+ 15771 18
= 15822 15810
refl 15821
law 15824
subst 15823 8 13 9737 15825
+ 1 18
= 15704 15827
refl 15701
law 15829
subst 15828 1177 15709 15731 15830
subst 15708 15821 15770 15826 15831
subst 15708 15770 15711 15820 15832
subst 15708 15711 15712 15769 15833
subst 15707 113 17 15431 15834
subst 15705 553 127 15421 15835
mp 15702 15703 15836
intro 15837
mp 15700 1866 15838
intro 15839
gen 15840
mp 116 1866 15841
intro 15842
dne 15843
mp 15695 1866 15844
intro 15845
gen 15846
mp 131 1866 15847
intro 15848
dne 15849
intro 15850
intro 15851
gen 15852
gen 15853
gen 15854
gen 15855
mp 145 15690 15856
intro 15857
= 9946 17
spec 14234 8 1866
+ 446 18
= 15861 1
= 15861 13
= 1 6957
subst 15864 7080 112 1866 7087
refl 112
law 15866
subst 11336 112 7080 15865 15867
+ 1 14758
+ 6957 5
= 1 15870
= 15870 1
+ 7272 5
= 15873 1
+ 5 4636
spec 32 127 9795
+ 17 553
= 15877 25
spec 9702 1 9703
refl 9947
law 15880
subst 15878 128 4636 15879 15881
+ 7272 1
+ 17 1689
= 15883 15884
spec 9431 127 9432
spec 15885 1 15886
subst 15874 9947 15875 15882 15887
subst 15874 15875 15869 15876 15888
= 15870 13
spec 9702 5 9703
refl 10242
law 15892
subst 15890 7080 14758 15891 15893
subst 15872 15371 15869 15889 15894
subst 15871 10242 15869 15895 15893
+ 127 13
+ 446 9482
= 15898 1
+ 5 6957
= 15900 8
refl 15762
law 15902
subst 15901 7080 14758 15891 15903
all 15737
spec 34 127 1866
spec 15905 1 15906
spec 9937 5 15907
subst 15899 15762 15869 15904 15908
= 15861 1689
refl 9946
law 15911
subst 15910 8 13 9737 15912
subst 15862 15897 15869 15909 15913
subst 15862 15869 10242 15896 15914
subst 15863 7080 112 15868 15915
subst 15862 113 17 15431 15916
mp 15859 15860 15917
intro 15918
mp 14236 1866 15919
intro 15920
gen 15921
mp 116 1866 15922
intro 15923
dne 15924
mp 8998 1866 15925
intro 15926
gen 15927
mp 116 1866 15928
intro 15929
dne 15930
intro 15931
intro 15932
gen 15933
gen 15934
gen 15935
mp 126 15858 15936
intro 15937
= 12101 1
spec 106 0 1866
= 12103 1
subst 15941 5 1 1866 12107
mp 15939 15940 15942
intro 15943
intro 15944
gen 15945
gen 15946
mp 111 15938 15947
intro 15948
= 12128 193
spec 100 51 1866
= 1 6
subst 15952 193 313 12147 15163
subst 12132 313 193 15953 12130
mp 15950 15951 15954
intro 15955
gen 15956
mp 103 15949 15957
intro 15958
spec 95 1 1866
spec 3 1 1866
mp 3 15960 15961
intro 15962
gen 15963
mp 98 15959 15964
intro 15965
= 12133 1
spec 90 0 1866
mp 15967 15968 12137
intro 15969
gen 15970
mp 93 15966 15971
intro 15972
* 69 193
* 17 221
= 15974 15975
imp 84 15976
all 15977
* 59 0
* 1 0
* 5 15980
= 15979 15981
ind 84
* 69 0
= 15984 1
* 5 0
* 17 0
= 15987 70
= 1 15986
mul0 1
law 15990
refl 15980
law 15992
subst 15989 15980 0 15991 15993
refl 15986
law 15995
subst 15988 0 15980 15994 15996
= 1 15987
mul0 5
law 15999
subst 15998 15986 0 16000 15996
subst 3415 15986 15981 15997 16001
mul0 59
law 16003
subst 15985 0 15981 16002 16004
mp 15982 15983 16005
* 430 6
= 16007 1
+ 82 69
* 430 5
+ 16010 430
= 16011 1
+ 83 69
+ 12804 430
= 16014 1
+ 59 5
* 17 16016
+ 69 17
* 112 16018
= 16019 335
= 1 14732
mulS 5 1
law 16022
refl 221
law 16024
subst 16021 221 16016 16023 16025
refl 16017
law 16027
subst 16020 16016 221 16026 16028
= 1 16019
+ 69 1
* 112 16031
+ 12804 335
= 16032 16033
spec 10378 59 10379
spec 16034 5 16035
subst 16030 16017 16013 16036 16028
subst 16015 16017 15975 16029 16037
= 16011 11885
refl 16009
law 16040
subst 16039 82 83 1866 16041
subst 16012 16013 15975 16038 16042
mulS 69 1
law 16044
subst 16008 16009 15975 16043 16045
intro 16046
gen 16047
mp 15978 16006 16048
gen 16049
gen 16050
mp 87 15973 16051
intro 16052
* 1902 5
= 16054 1
* 1 18
* 5 1902
= 16057 1
+ 3205 64
+ 3192 2881
= 16060 1
+ 70 64
+ 148 2881
+ 148 1
= 16063 16064
spec 66 1 1866
spec 65 5 16066
refl 16062
law 16068
subst 16065 64 59 16067 16069
= 16060 14812
spec 65 17 16066
refl 16059
law 16073
subst 16071 3205 70 16072 16074
subst 16061 16062 77 16070 16075
* 5 113
+ 3192 59
= 16077 16078
spec 73 17 9578
spec 16079 5 16080
subst 16058 16059 77 16076 16081
* 1902 1
* 1 1902
= 16083 16084
spec 66 18 1866
spec 16085 1 16086
subst 16055 16056 77 16082 16087
gen 16088
gen 16089
gen 16090
mp 81 16053 16091
intro 16092
* 17 14937
+ 69 220
= 16094 16095
imp 72 16096
all 16097
* 5 12133
+ 59 15986
= 16099 16100
ind 72
* 17 12101
= 16103 1
= 69 1
+ 59 0
+ 69 0
= 16107 16031
refl 16106
law 16109
subst 16108 0 15986 16001 16110
= 1 16107
add0 59
law 16113
subst 16112 16106 59 16114 16110
subst 16105 16106 16100 16111 16115
= 16103 70
refl 16099
law 16118
subst 16117 12133 1 12137 16119
subst 16104 59 16100 16116 16120
mp 16101 16102 16121
* 112 14956
= 16123 1
* 17 9
* 112 14954
= 16126 1
+ 68 17
* 112 18
+ 16129 112
= 16130 1
+ 71 17
+ 430 148
+ 16133 112
= 16134 1
+ 70 17
+ 69 16136
+ 148 112
+ 430 16138
+ 430 1
= 16139 16140
mulS 17 1
law 16142
subst 14652 220 16136 16143 14654
refl 16137
law 16145
subst 16141 16136 220 16144 16146
+ 16133 1
+ 430 16064
= 16148 16149
+ 4333 5
+ 16151 1
+ 4333 8
= 16152 16153
all 16154
spec 23 69 1866
spec 16155 70 16156
spec 16150 17 16157
subst 16135 16137 16095 16147 16158
= 16130 7275
refl 16128
law 16161
subst 16160 68 71 1866 16162
subst 16131 16132 16095 16159 16163
mulS 17 8
law 16165
subst 16127 16128 16095 16164 16166
= 16123 335
refl 16094
law 16169
subst 16168 14937 9 14959 16170
subst 16124 16125 16095 16167 16171
intro 16172
gen 16173
mp 16098 16122 16174
gen 16175
gen 16176
mp 75 16093 16177
intro 16178
= 221 13665
imp 65 16180
all 16181
= 15980 48
ind 65
= 15986 1
* 0 5
= 1 16186
spec 49 1 1866
refl 48
law 16189
subst 16187 48 0 16188 16190
subst 16185 0 48 16191 15991
mp 16183 16184 16192
= 14732 1
= 16018 1
+ 64 5
= 1 6420
spec 62 1 1866
spec 61 5 16198
refl 13665
law 16200
subst 16197 13665 16196 16199 16201
= 16018 42
refl 16016
law 16204
subst 16203 59 64 1866 16205
subst 16195 16196 13665 16202 16206
subst 16194 16016 13665 16207 16023
intro 16208
gen 16209
mp 16182 16193 16210
gen 16211
mp 67 16179 16212
intro 16213
* 6 193
+ 221 193
= 16215 16216
imp 61 16217
all 16218
+ 15980 0
= 13788 16220
ind 61
= 13792 1
+ 15986 0
= 1 16224
add0 15980
law 16226
refl 16220
law 16228
subst 16225 16220 15980 16227 16229
subst 3415 15980 16220 16230 15994
subst 16223 0 16220 16231 13796
mp 16221 16222 16232
* 168 6
= 16234 1
+ 278 168
= 16236 1
+ 60 6
+ 69 5
+ 16239 168
= 16240 1
+ 60 5
s 16242
+ 16239 17
s 16244
= 16245 1
+ 16016 1
s 16247
+ 16018 5
s 16249
= 16250 1
+ 16016 193
+ 16018 6
= 16253 15188
refl 16252
law 16255
subst 16254 16016 221 16026 16256
= 1 16253
addS 16016 1
law 16259
subst 16258 16252 16248 16260 16256
subst 16251 16252 16216 16257 16261
= 16245 193
+ 16239 1
+ 16031 5
= 16264 16265
+ 523 1
+ 16140 5
= 16267 16268
all 16269
spec 29 59 1866
spec 16270 1 16271
spec 16266 5 16272
refl 16243
law 16274
subst 16263 16242 16247 16273 16275
subst 16246 16248 16216 16262 16276
addS 60 5
law 16278
subst 16241 16243 16216 16277 16279
= 16236 15192
subst 16281 58 60 1866 13916
subst 16237 16238 16216 16280 16282
mulS 6 1
law 16284
subst 16235 13914 16216 16283 16285
intro 16286
gen 16287
mp 16219 16233 16288
gen 16289
mp 63 16214 16290
intro 16291
* 51 193
= 16293 193
imp 56 16294
all 16295
* 51 0
= 16297 0
ind 56
mul0 51
law 16300
mp 16298 16299 16301
* 51 6
= 16303 1
+ 55 51
+ 244 51
= 16306 1
+ 55 0
s 16308
+ 244 0
s 16310
= 16311 1
s 55
= 245 193
refl 16313
law 16315
subst 16314 55 1 1866 16316
= 16311 193
add0 55
law 16319
refl 16309
law 16321
subst 16318 16308 55 16320 16322
subst 16312 16313 193 16317 16323
addS 55 0
law 16325
subst 16307 16309 193 16324 16326
mulS 51 1
law 16328
subst 16304 16305 193 16327 16329
intro 16330
gen 16331
mp 16296 16302 16332
mp 57 16292 16333
intro 16334
= 9524 1
+ 15980 1
+ 15986 5
= 16338 1
= 16338 13
refl 16337
law 16341
subst 16340 15980 0 15991 16342
subst 16339 2 1 15961 16343
mulS 1 0
law 16345
subst 16336 16337 1 16344 16346
gen 16347
mp 54 16335 16348
intro 16349
* 0 193
= 16351 0
imp 49 16352
all 16353
* 0 0
= 16355 0
ind 49
mul0 0
law 16358
mp 16356 16357 16359
* 0 6
= 16361 1
+ 48 0
+ 16186 0
= 16364 1
add0 48
law 16366
subst 16365 48 0 1866 16367
mulS 0 1
law 16369
subst 16362 16363 0 16368 16370
intro 16371
gen 16372
mp 16354 16360 16373
mp 50 16350 16374
intro 16375
= 113 25
imp 16377 3402
= 128 8
imp 16379 14665
all 16380
spec 40 17 1866
spec 16381 5 16382
spec 16378 1 16383
= 135 1
= 15245 1
spec 14 5 12129
subst 16386 13 8 16387 1866
subst 16385 42 8 16388 15281
mp 36 16384 16389
intro 16390
gen 16391
gen 16392
gen 16393
mp 47 16376 16394
intro 16395
+ 17 193
= 16397 14937
imp 16398 37
imp 38 16399
all 16400
= 12101 12133
imp 16402 104
ind 38
subst 15941 12133 1 12137 1866
subst 4250 12101 1 16405 15204
intro 16406
mp 16403 16404 16407
= 15240 9
inj 25 8
law 16410
+ 112 6
= 16412 1
subst 16413 14937 9 14959 1866
= 1 16412
addS 17 1
law 16416
refl 16397
law 16418
subst 16415 16397 15240 16417 16419
subst 15243 16397 9 16414 16420
mp 16409 16411 16421
mp 36 1866 16422
intro 16423
intro 16424
gen 16425
mp 16401 16408 16426
gen 16427
gen 16428
mp 41 16396 16429
intro 16430
+ 112 18
= 16432 1
+ 1902 5
= 16434 1
+ 9482 1
+ 17 112
+ 16437 1
= 16438 10220
spec 9431 17 9432
spec 16439 1 16440
= 16434 13
spec 7276 5 7277
refl 19
law 16444
subst 16442 18 9482 16443 16445
subst 16435 16436 31 16441 16446
= 1 16434
+ 1902 1
= 16449 10219
spec 10244 5 10245
spec 16450 1 16451
subst 16448 19 20 16452 16445
subst 16433 19 31 16447 16453
gen 16454
gen 16455
gen 16456
mp 35 16431 16457
intro 16458
+ 17 13
+ 135 17
= 1 16461
spec 10244 1 10245
spec 9430 5 16463
refl 26
law 16465
subst 16462 26 16460 16464 16466
= 16432 113
refl 20
law 16469
subst 16468 8 13 9737 16470
subst 16433 16460 26 16467 16471
subst 16435 20 26 16472 16452
gen 16473
gen 16474
gen 16475
mp 30 16459 16476
intro 16477
+ 18 193
+ 17 14937
= 16479 16480
imp 21 16481
all 16482
+ 8 0
+ 5 12133
= 16484 16485
ind 21
+ 18 0
= 16488 1
= 18 25
= 1 12101
refl 12133
law 16492
subst 16491 12133 1 12137 16493
refl 8
law 16495
subst 16490 1 12133 16494 16496
add0 8
law 16498
subst 16489 8 16485 16497 16499
mp 16486 16487 16500
+ 1902 6
= 16502 1
s 19
s 16434
= 16505 1
s 20
s 16432
= 16508 1
+ 17 9
+ 112 14954
= 16511 113
refl 16510
law 16513
subst 16512 9 14937 14962 16514
= 1 16511
addS 17 8
law 16517
subst 16516 16510 16507 16518 16514
subst 16509 16510 16480 16515 16519
= 16505 193
refl 16504
law 16522
subst 16521 19 20 1866 16523
subst 16506 16507 16480 16520 16524
addS 18 1
law 16526
subst 16503 16504 16480 16525 16527
intro 16528
gen 16529
mp 16483 16501 16530
gen 16531
gen 16532
mp 24 16478 16533
intro 16534
= 14937 12071
imp 14 16536
all 16537
= 12133 2
ind 14
+ 0 5
= 1 16541
refl 2
law 16543
subst 16542 2 1 15961 16544
subst 15939 1 2 16545 12137
mp 16539 16540 16546
s 13
= 1 12074
spec 11 1 1866
spec 10 5 16550
subst 16549 12071 16548 16551 12149
= 14954 193
refl 9
law 16554
subst 16553 8 13 1866 16555
subst 14955 16548 12071 16552 16556
subst 15200 9 12071 16557 14959
intro 16558
gen 16559
mp 16538 16547 16560
gen 16561
mp 16 16535 16562
intro 16563
+ 6 193
s 14937
= 16565 16566
imp 10 16567
all 16568
+ 193 0
= 16570 12134
ind 10
+ 6 0
= 16573 1
subst 15141 1 12133 16494 15163
add0 193
law 16576
subst 16574 193 12134 16575 16577
mp 16571 16572 16578
+ 168 6
= 16580 1
s 7
s 12077
= 16583 1
s 9
s 14954
= 16586 193
refl 16585
law 16588
subst 16587 9 14937 14962 16589
= 16583 193
refl 16582
law 16592
subst 16591 7 9 1866 16593
subst 16584 16585 16566 16590 16594
addS 6 1
law 16596
subst 16581 16582 16566 16595 16597
intro 16598
gen 16599
mp 16569 16579 16600
gen 16601
mp 12 16564 16602
intro 16603
+ 0 193
= 16605 193
imp 3 16606
all 16607
+ 0 0
= 16609 0
ind 3
add0 0
law 16612
mp 16610 16611 16613
+ 0 6
= 16615 1
s 2
s 16541
= 16618 193
refl 16617
law 16620
subst 16619 2 1 1866 16621
addS 0 1
law 16623
subst 16616 16617 193 16622 16624
intro 16625
gen 16626
mp 16608 16614 16627
mp 4 16604 16628"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((n1 + n2) = n0)) → ((((∀ n5 : Nat, (((n0 + n5) = n1) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n2) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, (((n2 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n2 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n2) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n3) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n5 : Nat, ((((Nat.succ n0) + n5) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, (((n1 + n5) = n0) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((n1 + n5) = n0) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n0) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n1) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n7 * n8) * n4) = n6) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n3 = n4)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n1 + n5) = n0)) → ((n1 + n2) = n0)) ∧ ((∃ n5 : Nat, ((n0 + n5) = n1)) → (n2 = 0))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n2)) → (n3 = 0)) ∧ ((∃ n5 : Nat, ((n2 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n2 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n2)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n2) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n2) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n3) = n6))))))))))) → ((((∃ n5 : Nat, (((Nat.succ n0) + n5) = n1)) → (n4 = 0)) ∧ ((∃ n5 : Nat, ((n1 + n5) = n0)) → (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (((n1 + n5) = n0) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n0)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n6) + n11) = (Nat.succ ((Nat.succ n0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n0) * n10))) + n6)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n1)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n1) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n1) * n10))) + n7)))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ ((Nat.succ n11) * n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + ((Nat.succ n11) * n12))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (((n7 * n8) * n4) = n6))))))))))) → (n3 = n4)))))))))) :=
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
