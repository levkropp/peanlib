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
  peanis_table% "v n4
v n3
+ 0 1
s 2
v n0
+ 3 4
= 5 0
bot
imp 6 7
all 8
imp 9 7
v n1
z
= 11 12
imp 10 13
+ 0 4
= 15 2
imp 16 7
all 17
imp 18 7
v n7
+ 20 1
v n6
+ 20 22
= 21 23
s 12
s 25
+ 26 4
* 25 11
s 28
= 27 29
imp 30 7
all 31
imp 32 7
v n2
* 4 29
+ 35 25
= 34 36
imp 37 7
all 38
imp 39 7
imp 40 7
imp 33 41
imp 42 7
s 34
+ 44 4
v n12
v n11
+ 46 47
= 45 48
imp 49 7
all 50
imp 51 7
s 11
+ 53 4
* 44 1
s 55
= 54 56
imp 57 7
all 58
imp 59 7
* 4 56
+ 61 11
= 0 62
imp 63 7
all 64
imp 65 7
imp 66 7
imp 60 67
imp 68 7
* 44 11
s 70
+ 71 4
s 44
* 73 1
s 74
= 72 75
imp 76 7
all 77
imp 78 7
* 4 75
+ 80 70
= 0 81
imp 82 7
all 83
imp 84 7
imp 85 7
imp 79 86
imp 87 7
imp 69 88
imp 52 89
all 90
all 91
v n5
s 93
+ 94 4
v n10
v n9
+ 96 97
s 98
* 99 11
s 100
= 95 101
imp 102 7
all 103
imp 104 7
* 4 101
+ 106 93
= 34 107
imp 108 7
all 109
imp 110 7
imp 111 7
imp 105 112
imp 113 7
imp 114 7
imp 92 115
imp 116 7
imp 117 7
imp 43 118
imp 119 7
imp 120 7
all 121
imp 122 7
imp 123 7
all 124
imp 125 7
= 45 46
imp 127 7
all 128
imp 129 7
imp 130 89
all 131
all 132
s 0
+ 134 4
s 96
* 136 11
s 137
= 135 138
imp 139 7
all 140
imp 141 7
* 4 138
+ 143 0
= 34 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 151 7
imp 133 152
imp 153 7
imp 154 7
imp 43 155
imp 156 7
imp 157 7
all 158
imp 159 7
imp 160 7
all 161
imp 162 7
v n8
= 45 164
imp 165 7
all 166
imp 167 7
imp 168 89
all 169
all 170
s 1
+ 172 4
s 22
* 174 11
s 175
= 173 176
imp 177 7
all 178
imp 179 7
* 4 176
+ 181 1
= 34 182
imp 183 7
all 184
imp 185 7
imp 186 7
imp 180 187
imp 188 7
imp 189 7
imp 171 190
imp 191 7
imp 192 7
imp 43 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 198 7
all 199
imp 200 7
* 11 4
* 202 93
= 203 34
imp 204 7
imp 201 205
imp 206 7
imp 207 7
imp 163 208
imp 209 7
imp 210 7
imp 126 211
imp 212 7
imp 213 7
imp 24 214
imp 215 7
imp 216 7
all 217
imp 218 7
imp 219 7
all 220
imp 221 7
imp 222 7
all 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 19 228
imp 229 7
imp 14 230
imp 231 7
= 5 1
imp 233 7
all 234
imp 235 7
= 4 12
imp 236 237
+ 1 4
= 239 2
imp 240 7
all 241
imp 242 7
+ 22 1
= 244 23
= 45 47
imp 246 7
all 247
imp 248 7
imp 249 89
all 250
all 251
s 97
* 253 11
s 254
= 135 255
imp 256 7
all 257
imp 258 7
* 4 255
+ 260 0
= 34 261
imp 262 7
all 263
imp 264 7
imp 265 7
imp 259 266
imp 267 7
imp 268 7
imp 252 269
imp 270 7
imp 271 7
imp 43 272
imp 273 7
imp 274 7
all 275
imp 276 7
imp 277 7
all 278
imp 279 7
* 202 0
= 281 34
imp 282 7
imp 201 283
imp 284 7
imp 285 7
imp 280 286
imp 287 7
imp 288 7
imp 126 289
imp 290 7
imp 291 7
imp 245 292
imp 293 7
imp 294 7
all 295
imp 296 7
imp 297 7
all 298
imp 299 7
imp 300 7
all 301
imp 302 7
imp 303 7
all 304
imp 305 7
imp 243 306
imp 307 7
imp 238 308
imp 309 7
= 11 4
imp 310 311
imp 232 312
all 313
all 314
all 315
all 316"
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
+ 127 112
s 1484
+ 1485 1
= 1486 112
imp 1487 89
all 1488
imp 1489 89
imp 1490 191
= 113 1484
imp 1492 89
all 1493
imp 1494 89
+ 597 590
= 1312 1496
+ 1084 1179
= 169 1498
imp 1499 89
all 1500
imp 1501 89
imp 1502 297
all 1503
all 1504
+ 1036 798
s 1506
* 1507 5
s 1508
= 1046 1509
imp 1510 89
all 1511
imp 1512 89
* 1 1509
+ 1514 446
= 17 1515
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
imp 1513 1520
imp 1521 89
imp 1522 89
imp 1505 1523
imp 1524 89
imp 1525 89
imp 258 1526
imp 1527 89
imp 1528 89
all 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 1406
imp 1535 89
imp 1536 89
imp 1497 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
all 1546
imp 1547 89
imp 1548 89
all 1549
imp 1550 89
imp 1495 1551
imp 1552 89
imp 1491 1553
imp 1554 89
imp 1490 1306
imp 1534 1381
imp 1557 89
imp 1558 89
imp 1497 1559
imp 1560 89
imp 1561 89
all 1562
imp 1563 89
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
all 1571
imp 1572 89
imp 1495 1573
imp 1574 89
imp 1556 1575
imp 1576 89
+ 446 127
s 1578
+ 1579 1
= 1580 127
imp 1581 89
all 1582
imp 1583 89
= 17 0
imp 1584 1585
= 128 1578
imp 1587 89
all 1588
imp 1589 89
+ 597 112
+ 765 597
= 1591 1592
+ 1047 1084
= 169 1594
imp 1595 89
all 1596
imp 1597 89
imp 1598 297
all 1599
all 1600
+ 1179 1036
s 1602
* 1603 5
s 1604
= 1046 1605
imp 1606 89
all 1607
imp 1608 89
* 1 1605
+ 1610 446
= 17 1611
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1609 1616
imp 1617 89
imp 1618 89
imp 1601 1619
imp 1620 89
imp 1621 89
imp 258 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
= 637 1323
imp 1631 89
all 1632
imp 1633 89
+ 1328 127
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 1642 89
imp 1320 1643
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
* 59 590
= 1655 17
imp 1656 89
imp 1146 1657
imp 1658 89
imp 1659 89
imp 1654 1660
imp 1661 89
imp 1662 89
imp 1630 1663
imp 1664 89
imp 1665 89
imp 1593 1666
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
imp 1590 1680
imp 1681 89
imp 1586 1682
imp 1683 89
imp 1584 191
imp 1654 1272
imp 1686 89
imp 1687 89
imp 1630 1688
imp 1689 89
imp 1690 89
imp 1593 1691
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
imp 1702 89
all 1703
imp 1704 89
imp 1590 1705
imp 1706 89
imp 1685 1707
imp 1708 89
= 17 1
imp 1709 1710
imp 1684 1711
+ 590 446
s 1713
+ 1714 1
= 1715 446
imp 1716 89
all 1717
imp 1718 89
imp 1719 1306
+ 446 1
= 1721 1713
imp 1722 89
all 1723
imp 1724 89
+ 765 112
+ 798 765
= 1726 1727
+ 1076 1047
= 169 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 297
all 1734
all 1735
s 1498
* 1737 5
s 1738
= 1046 1739
imp 1740 89
all 1741
imp 1742 89
* 1 1739
+ 1744 446
= 17 1745
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 1743 1750
imp 1751 89
imp 1752 89
imp 1736 1753
imp 1754 89
imp 1755 89
imp 258 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
= 169 1047
imp 1765 89
all 1766
imp 1767 89
imp 1768 297
all 1769
all 1770
s 1179
* 1772 5
s 1773
= 637 1774
imp 1775 89
all 1776
imp 1777 89
* 1 1774
+ 1779 127
= 17 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1778 1785
imp 1786 89
imp 1787 89
imp 1771 1788
imp 1789 89
imp 1790 89
imp 258 1791
imp 1792 89
imp 1793 89
all 1794
imp 1795 89
imp 1796 89
all 1797
imp 1798 89
imp 1799 1378
imp 1800 89
imp 1801 89
imp 1764 1802
imp 1803 89
imp 1804 89
imp 1728 1805
imp 1806 89
imp 1807 89
all 1808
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
imp 1725 1819
imp 1820 89
imp 1720 1821
imp 1822 89
imp 1719 191
imp 1799 1272
imp 1825 89
imp 1826 89
imp 1764 1827
imp 1828 89
imp 1829 89
imp 1728 1830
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
imp 1725 1844
imp 1845 89
imp 1824 1846
imp 1847 89
imp 1848 104
imp 1823 1849
all 1850
s 1496
+ 1852 1
= 1853 112
imp 1854 89
all 1855
imp 1856 89
imp 1857 1306
= 113 1496
imp 1859 89
all 1860
imp 1861 89
= 1312 1506
+ 1038 1076
= 169 1864
imp 1865 89
all 1866
imp 1867 89
imp 1868 297
all 1869
all 1870
s 1594
* 1872 5
s 1873
= 1046 1874
imp 1875 89
all 1876
imp 1877 89
* 1 1874
+ 1879 446
= 17 1880
imp 1881 89
all 1882
imp 1883 89
imp 1884 89
imp 1878 1885
imp 1886 89
imp 1887 89
imp 1871 1888
imp 1889 89
imp 1890 89
imp 258 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 1381
imp 1900 89
imp 1901 89
imp 1863 1902
imp 1903 89
imp 1904 89
all 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1862 1916
imp 1917 89
imp 1858 1918
imp 1919 89
imp 1857 191
imp 1899 1406
imp 1922 89
imp 1923 89
imp 1863 1924
imp 1925 89
imp 1926 89
all 1927
imp 1928 89
imp 1929 89
all 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1862 1938
imp 1939 89
imp 1921 1940
imp 1941 89
imp 1942 104
imp 1920 1943
all 1944
all 1945
+ 112 17
hyp
spec 1432 1947 1948
spec 1946 17 1949
spec 1851 5 1950
spec 1712 1 1951
= 1486 127
imp 1953 89
all 1954
imp 1955 89
imp 1956 1306
= 128 1484
imp 1958 89
all 1959
imp 1960 89
= 1591 1496
imp 1654 1378
imp 1963 89
imp 1964 89
imp 1534 1965
imp 1966 89
imp 1967 89
imp 1962 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
imp 1979 89
all 1980
imp 1981 89
imp 1961 1982
imp 1983 89
imp 1957 1984
imp 1985 89
= 1947 1947
= 1484 1484
= 1580 446
imp 1989 89
all 1990
imp 1991 89
imp 1992 191
= 1721 1578
imp 1994 89
all 1995
imp 1996 89
= 1726 1592
imp 1630 1827
imp 1999 89
imp 2000 89
imp 1998 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 1997 2015
imp 2016 89
imp 1993 2017
imp 2018 89
imp 2019 1709
imp 1988 2020
= 553 1578
= 1715 590
imp 2023 89
all 2024
imp 2025 89
imp 2026 191
= 1030 1713
imp 2028 89
all 2029
imp 2030 89
= 1035 1727
imp 1112 1272
imp 2033 89
imp 2034 89
imp 1764 2035
imp 2036 89
imp 2037 89
imp 2032 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
all 2050
imp 2051 89
imp 2031 2052
imp 2053 89
imp 2027 2054
imp 2055 89
= 1715 17
imp 2057 89
all 2058
imp 2059 89
imp 2060 191
= 25 1713
imp 2062 89
all 2063
imp 2064 89
= 1177 1727
imp 1764 1275
imp 2067 89
imp 2068 89
imp 2066 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2065 2083
imp 2084 89
imp 2061 2085
imp 2086 89
imp 2056 2087
imp 2022 2088
all 2089
= 18 1713
= 1853 17
imp 2092 89
all 2093
imp 2094 89
imp 2095 191
= 25 1496
imp 2097 89
all 2098
imp 2099 89
= 1177 1506
imp 1899 1275
imp 2102 89
imp 2103 89
imp 2101 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2100 2118
imp 2119 89
imp 2096 2120
imp 2121 89
imp 1942 2122
imp 2091 2123
all 2124
all 2125
spec 1482 1947 1948
spec 2126 112 2127
spec 2090 17 2128
spec 2021 5 2129
refl 1947
law 2131
mp 1987 2130 2132
mp 1986 2133 1948
mp 1577 1952 2134
mp 1555 2135 1948
intro 2136
intro 2137
gen 2138
gen 2139
gen 2140
gen 2141
intro 2142
= 169 798
imp 2144 89
all 2145
imp 2146 89
imp 2147 297
all 2148
all 2149
* 1022 5
s 2151
= 740 2152
imp 2153 89
all 2154
imp 2155 89
* 1 2152
+ 2157 112
= 17 2158
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
imp 2156 2163
imp 2164 89
imp 2165 89
imp 2150 2166
imp 2167 89
imp 2168 89
imp 258 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 89
all 2175
imp 2176 89
imp 2177 89
all 2178
spec 892 112 1948
= 1046 112
imp 2181 89
all 2182
imp 2183 89
imp 2184 1306
= 113 446
imp 2186 89
all 2187
imp 2188 89
= 1312 765
= 1046 1774
imp 2191 89
all 2192
imp 2193 89
+ 1779 446
= 17 2195
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 2194 2200
imp 2201 89
imp 2202 89
imp 1771 2203
imp 2204 89
imp 2205 89
imp 258 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 1381
imp 2215 89
imp 2216 89
imp 2190 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
imp 2189 2231
imp 2232 89
imp 2185 2233
imp 2234 89
+ 848 1
= 2236 127
imp 2237 89
all 2238
imp 2239 89
imp 2240 1585
= 128 590
imp 2242 89
all 2243
imp 2244 89
= 1591 798
= 1046 1087
imp 2247 89
all 2248
imp 2249 89
+ 1092 446
= 17 2251
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
imp 2250 2256
imp 2257 89
imp 2258 89
imp 1083 2259
imp 2260 89
imp 2261 89
imp 258 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 2267 89
all 2268
imp 2269 89
imp 2270 1663
imp 2271 89
imp 2272 89
imp 2246 2273
imp 2274 89
imp 2275 89
all 2276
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
imp 2245 2287
imp 2288 89
imp 2241 2289
imp 2290 89
= 1023 446
imp 2292 89
all 2293
imp 2294 89
= 112 0
imp 2295 2296
= 1721 597
imp 2298 89
all 2299
imp 2300 89
= 1726 1036
* 59 597
= 2303 17
imp 2304 89
imp 1146 2305
imp 2306 89
imp 2307 89
imp 1799 2308
imp 2309 89
imp 2310 89
imp 1075 2311
imp 2312 89
imp 2313 89
imp 2302 2314
imp 2315 89
imp 2316 89
all 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2322 89
all 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
imp 2301 2328
imp 2329 89
imp 2297 2330
imp 2331 89
* 64 112
= 2333 17
+ 127 446
= 2335 590
+ 446 590
= 2337 597
= 2236 1323
imp 2339 89
all 2340
imp 2341 89
+ 1328 590
= 17 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2342 2348
imp 2349 89
imp 2350 89
imp 1320 2351
imp 2352 89
imp 2353 89
imp 258 2354
imp 2355 89
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
all 2360
imp 2361 89
= 740 1189
imp 2363 89
all 2364
imp 2365 89
+ 1194 112
= 17 2367
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 2366 2372
imp 2373 89
imp 2374 89
imp 1186 2375
imp 2376 89
imp 2377 89
imp 258 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
= 1250 112
+ 1222 1
= 2388 590
imp 2389 89
all 2390
imp 2391 89
imp 2392 1028
= 1030 765
imp 2394 89
all 2395
imp 2396 89
= 1035 1179
v n16
= 169 2399
imp 2400 89
all 2401
imp 2402 89
imp 2403 297
all 2404
all 2405
s 1076
* 2407 5
s 2408
= 1046 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 446
= 17 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
imp 2422 89
imp 2406 2423
imp 2424 89
imp 2425 89
imp 258 2426
imp 2427 89
imp 2428 89
all 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 1155
imp 2435 89
imp 2436 89
imp 2398 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 2397 2451
imp 2452 89
imp 2393 2453
imp 2454 89
imp 2387 2455
imp 2386 2456
imp 1249 2457
imp 2362 2458
imp 2338 2459
+ 590 597
= 2461 765
= 1023 1774
imp 2463 89
all 2464
imp 2465 89
+ 1779 597
= 17 2467
imp 2468 89
all 2469
imp 2470 89
imp 2471 89
imp 2466 2472
imp 2473 89
imp 2474 89
imp 1771 2475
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
= 740 1323
imp 2487 89
all 2488
imp 2489 89
+ 1328 112
= 17 2491
imp 2492 89
all 2493
imp 2494 89
imp 2495 89
imp 2490 2496
imp 2497 89
imp 2498 89
imp 1320 2499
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
= 1373 127
+ 1187 1
= 2512 597
imp 2513 89
all 2514
imp 2515 89
= 446 0
imp 2516 2517
+ 597 1
= 2519 798
imp 2520 89
all 2521
imp 2522 89
+ 1036 112
= 2524 1084
v n17
= 169 2526
imp 2527 89
all 2528
imp 2529 89
imp 2530 297
all 2531
all 2532
s 1038
* 2534 5
s 2535
= 1046 2536
imp 2537 89
all 2538
imp 2539 89
* 1 2536
+ 2541 446
= 17 2542
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
imp 2540 2547
imp 2548 89
imp 2549 89
imp 2533 2550
imp 2551 89
imp 2552 89
imp 258 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
= 637 1050
imp 2562 89
all 2563
imp 2564 89
+ 1055 127
= 17 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
imp 2565 2571
imp 2572 89
imp 2573 89
imp 1045 2574
imp 2575 89
imp 2576 89
imp 258 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
* 59 798
= 2586 17
imp 2587 89
imp 1146 2588
imp 2589 89
imp 2590 89
imp 2585 2591
imp 2592 89
imp 2593 89
imp 2561 2594
imp 2595 89
imp 2596 89
imp 2525 2597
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
imp 2608 89
all 2609
imp 2610 89
imp 2523 2611
imp 2612 89
imp 2518 2613
imp 2614 89
imp 2511 2615
imp 2510 2616
imp 1372 2617
imp 2486 2618
imp 2462 2619
all 2620
+ 597 765
= 2622 798
= 740 1774
imp 2624 89
all 2625
imp 2626 89
+ 1779 112
= 17 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 89
imp 2627 2633
imp 2634 89
imp 2635 89
imp 1771 2636
imp 2637 89
imp 2638 89
imp 258 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
+ 1321 1
= 2648 765
imp 2649 89
all 2650
imp 2651 89
= 590 0
imp 2652 2653
+ 765 1
= 2655 1036
imp 2656 89
all 2657
imp 2658 89
+ 1179 112
= 2660 1047
v n18
= 169 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 297
all 2667
all 2668
s 2399
* 2670 5
s 2671
= 1046 2672
imp 2673 89
all 2674
imp 2675 89
* 1 2672
+ 2677 446
= 17 2678
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
imp 2676 2683
imp 2684 89
imp 2685 89
imp 2669 2686
imp 2687 89
imp 2688 89
imp 258 2689
imp 2690 89
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
all 2695
imp 2696 89
= 637 2409
imp 2698 89
all 2699
imp 2700 89
+ 2414 127
= 17 2702
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 2406 2710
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
* 59 1036
= 2722 17
imp 2723 89
imp 1146 2724
imp 2725 89
imp 2726 89
imp 2721 2727
imp 2728 89
imp 2729 89
imp 2697 2730
imp 2731 89
imp 2732 89
imp 2661 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2738 89
all 2739
imp 2740 89
imp 2741 89
all 2742
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2659 2747
imp 2748 89
imp 2654 2749
imp 2750 89
imp 1656 2751
imp 2647 2752
imp 1654 2753
imp 2270 2754
imp 2623 2755
all 2756
all 2757
+ 1772 1
= 2759 798
imp 2760 89
all 2761
imp 2762 89
= 597 0
imp 2763 2764
+ 798 1
= 2766 1179
imp 2767 89
all 2768
imp 2769 89
+ 1084 112
= 2771 1076
v n19
= 169 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 297
all 2778
all 2779
s 2526
* 2781 5
s 2782
= 1046 2783
imp 2784 89
all 2785
imp 2786 89
* 1 2783
+ 2788 446
= 17 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
imp 2787 2794
imp 2795 89
imp 2796 89
imp 2780 2797
imp 2798 89
imp 2799 89
imp 258 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
= 637 2536
imp 2809 89
all 2810
imp 2811 89
+ 2541 127
= 17 2813
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
imp 2812 2818
imp 2819 89
imp 2820 89
imp 2533 2821
imp 2822 89
imp 2823 89
imp 258 2824
imp 2825 89
imp 2826 89
all 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
* 59 1179
= 2833 17
imp 2834 89
imp 1146 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 89
imp 2808 2841
imp 2842 89
imp 2843 89
imp 2772 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
all 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2770 2858
imp 2859 89
imp 2765 2860
imp 2861 89
imp 2304 2862
imp 1146 2863
imp 1799 2864
imp 1075 2865
imp 2302 2866
all 2867
all 2868
all 2869
+ 1085 1
= 2871 1036
imp 2872 89
all 2873
imp 2874 89
imp 2875 1028
+ 1036 1
= 2877 1084
imp 2878 89
all 2879
imp 2880 89
+ 1047 112
= 2882 1038
v n20
= 169 2884
imp 2885 89
all 2886
imp 2887 89
imp 2888 297
all 2889
all 2890
s 2662
* 2892 5
s 2893
= 1046 2894
imp 2895 89
all 2896
imp 2897 89
* 1 2894
+ 2899 446
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2898 2905
imp 2906 89
imp 2907 89
imp 2891 2908
imp 2909 89
imp 2910 89
imp 258 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
= 637 2672
imp 2920 89
all 2921
imp 2922 89
+ 2677 127
= 17 2924
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
imp 2923 2929
imp 2930 89
imp 2931 89
imp 2669 2932
imp 2933 89
imp 2934 89
imp 258 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 1152
imp 2944 89
imp 2945 89
imp 2919 2946
imp 2947 89
imp 2948 89
imp 2883 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
imp 2960 89
all 2961
imp 2962 89
imp 2881 2963
imp 2964 89
imp 2876 2965
imp 2966 89
imp 1251 2967
imp 1146 2968
imp 1112 2969
imp 2434 2970
imp 2398 2971
all 2972
all 2973
all 2974
all 2975
= 1177 1084
+ 1048 1
= 2978 590
imp 2979 89
all 2980
imp 2981 89
imp 2982 1028
= 1030 1047
imp 2984 89
all 2985
imp 2986 89
= 1035 2399
v n21
= 169 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 297
all 2994
all 2995
s 2773
* 2997 5
s 2998
= 1046 2999
imp 3000 89
all 3001
imp 3002 89
* 1 2999
+ 3004 446
= 17 3005
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
imp 3003 3010
imp 3011 89
imp 3012 89
imp 2996 3013
imp 3014 89
imp 3015 89
imp 258 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 1155
imp 3025 89
imp 3026 89
imp 2988 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 2987 3041
imp 3042 89
imp 2983 3043
imp 3044 89
imp 1251 3045
imp 1146 3046
imp 1249 3047
imp 2561 3048
imp 2977 3049
all 3050
all 3051
all 3052
all 3053
all 3054
spec 1444 590 1948
spec 3055 127 3056
spec 2976 112 3057
spec 2870 446 3058
spec 2758 17 3059
spec 2621 1 3060
spec 2460 5 3061
= 2337 1
= 1 1713
+ 1 590
= 1030 3065
spec 15 446 1948
spec 3066 127 3067
refl 1578
law 3069
subst 3064 1578 2335 3068 3070
subst 3063 1578 590 1948 3071
mp 2336 3062 3072
mp 1214 3073 1948
mp 2177 3074 1948
mp 1249 3075 1948
* 5 17
* 3077 127
= 3078 1
* 59 112
= 1578 590
imp 1027 2296
imp 1112 2308
imp 3083 89
imp 3084 89
imp 1075 3085
imp 3086 89
imp 3087 89
imp 1037 3088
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
imp 1034 3102
imp 3103 89
imp 3082 3104
imp 3105 89
= 2388 597
imp 3107 89
all 3108
imp 3109 89
imp 3110 1028
= 2519 765
imp 3112 89
all 3113
imp 3114 89
= 2524 1179
imp 2585 1152
imp 3117 89
imp 3118 89
imp 2434 3119
imp 3120 89
imp 3121 89
imp 3116 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
imp 3115 3136
imp 3137 89
imp 3111 3138
imp 3139 89
= 1713 597
= 740 1224
imp 3142 89
all 3143
imp 3144 89
+ 1229 112
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 1221 3154
imp 3155 89
imp 3156 89
imp 258 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
* 70 127
= 3166 112
imp 3165 3167
imp 1214 3168
imp 2362 3169
imp 3141 3170
imp 3140 3171
= 2512 765
imp 3173 89
all 3174
imp 3175 89
imp 3176 2517
= 2655 798
imp 3178 89
all 3179
imp 3180 89
= 2660 1084
imp 2721 2591
imp 3183 89
imp 3184 89
imp 2561 3185
imp 3186 89
imp 3187 89
imp 3182 3188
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
imp 3199 89
all 3200
imp 3201 89
imp 3181 3202
imp 3203 89
imp 3177 3204
imp 3205 89
= 1496 765
imp 2386 2511
imp 1654 3208
imp 2486 3209
imp 3207 3210
imp 3206 3211
all 3212
= 2648 798
imp 3214 89
all 3215
imp 3216 89
imp 3217 2653
= 2766 1036
imp 3219 89
all 3220
imp 3221 89
= 2771 1047
imp 2832 2727
imp 3224 89
imp 3225 89
imp 2697 3226
imp 3227 89
imp 3228 89
imp 3223 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 3222 3243
imp 3244 89
imp 3218 3245
imp 3246 89
= 1592 798
imp 2510 1656
imp 1799 3249
imp 2270 3250
imp 3248 3251
imp 3247 3252
all 3253
all 3254
= 2759 1036
imp 3256 89
all 3257
imp 3258 89
imp 3259 2764
= 2877 1179
imp 3261 89
all 3262
imp 3263 89
= 2882 1076
imp 2943 2838
imp 3266 89
imp 3267 89
imp 2808 3268
imp 3269 89
imp 3270 89
imp 3265 3271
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
imp 3282 89
all 3283
imp 3284 89
imp 3264 3285
imp 3286 89
imp 3260 3287
imp 3288 89
imp 1146 2304
imp 1112 3290
imp 1075 3291
imp 1037 3292
imp 3289 3293
all 3294
all 3295
all 3296
= 2871 1179
imp 3298 89
all 3299
imp 3300 89
imp 3301 1028
+ 1179 1
= 3303 1084
imp 3304 89
all 3305
imp 3306 89
+ 1076 112
= 3308 1038
= 637 2783
imp 3310 89
all 3311
imp 3312 89
+ 2788 127
= 17 3314
imp 3315 89
all 3316
imp 3317 89
imp 3318 89
imp 3313 3319
imp 3320 89
imp 3321 89
imp 2780 3322
imp 3323 89
imp 3324 89
imp 258 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 1152
imp 3334 89
imp 3335 89
imp 2919 3336
imp 3337 89
imp 3338 89
imp 3309 3339
imp 3340 89
imp 3341 89
all 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3307 3353
imp 3354 89
imp 3302 3355
imp 3356 89
imp 2585 1252
imp 2434 3358
imp 3116 3359
imp 3357 3360
all 3361
all 3362
all 3363
all 3364
imp 2561 1253
imp 2977 3366
imp 3045 3367
all 3368
all 3369
all 3370
all 3371
all 3372
spec 1262 590 1948
spec 3373 446 3374
spec 3365 112 3375
spec 3297 127 3376
spec 3255 17 3377
spec 3213 5 3378
spec 3172 1 3379
mp 3106 3380 1948
mp 3081 3381 1948
mp 1214 3382 1948
mp 1249 3383 1948
mp 2177 3384 1948
* 5 112
* 1 3386
* 69 127
= 1 3388
= 3388 1
* 3077 1
* 5 70
= 3391 3392
spec 86 1 1948
spec 85 5 3394
spec 3393 112 3395
* 1 127
= 3388 3397
* 1 17
= 70 3399
spec 66 5 1948
spec 3400 1 3401
refl 3080
law 3403
subst 3398 59 64 3402 3404
subst 3390 2333 3387 3396 3405
subst 3389 3080 3387 3406 3404
subst 3079 3387 3080 3407 3396
subst 3079 3080 17 3385 3408
mp 2334 3076 3409
mp 2332 1948 3410
intro 3411
gen 3412
mp 2179 2180 3413
intro 3414
dne 3415
mp 2291 1948 3416
intro 3417
gen 3418
mp 2179 2180 3419
intro 3420
dne 3421
mp 2235 1948 3422
intro 3423
gen 3424
mp 2179 2180 3425
intro 3426
dne 3427
intro 3428
intro 3429
gen 3430
gen 3431
gen 3432
gen 3433
mp 1483 2143 3434
intro 3435
= 1023 597
imp 3437 89
all 3438
imp 3439 89
spec 181 590 1948
= 2519 5
imp 3442 89
all 3443
imp 3444 89
= 2388 5
imp 3446 89
all 3447
imp 3448 89
imp 3445 3449
imp 3110 3450
= 2512 17
imp 3452 89
all 3453
imp 3454 89
= 2512 5
imp 3456 89
all 3457
imp 3458 89
imp 108 3459
imp 3455 3460
all 3461
spec 125 848 1948
spec 3462 446 3463
spec 3451 590 3464
mp 1027 3465 1948
spec 1032 112 1948
mp 1178 3467 1948
intro 3468
mp 1034 3466 3469
mp 3440 3441 3470
intro 3471
dne 3472
intro 3473
mp 1029 1948 3474
+ 765 590
= 3476 798
imp 2386 2305
imp 3478 89
imp 3479 89
imp 1799 3480
imp 3481 89
imp 3482 89
imp 2270 3483
imp 3484 89
imp 3485 89
imp 3477 3486
imp 3487 89
imp 3488 89
all 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
spec 1170 112 1948
+ 597 446
= 3499 765
= 1655 127
imp 3501 89
imp 3165 3502
imp 3503 89
imp 3504 89
imp 1654 3505
imp 3506 89
imp 3507 89
imp 2486 3508
imp 3509 89
imp 3510 89
imp 3500 3511
imp 3512 89
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
all 3517
imp 3518 89
spec 3495 17 1948
+ 590 127
= 3521 597
* 70 446
= 3523 112
imp 3524 89
imp 2177 3525
imp 3526 89
imp 3527 89
imp 1214 3528
imp 3529 89
imp 3530 89
imp 2362 3531
imp 3532 89
imp 3533 89
imp 3522 3534
imp 3535 89
imp 3536 89
all 3537
imp 3538 89
spec 3517 5 1948
spec 3537 1 1948
mp 1178 1948 1948
mp 1214 1948 1948
mp 1249 1948 1948
mp 1146 1948 1948
mp 1251 3545 1948
intro 3546
mp 1271 3544 3547
intro 3548
mp 1274 3543 3549
intro 3550
mp 1277 3542 3551
intro 3552
mp 1280 3541 3553
intro 3554
mp 3539 3540 3555
intro 3556
mp 3519 3520 3557
intro 3558
mp 3497 3498 3559
intro 3560
intro 3561
mp 1173 3475 3562
intro 3563
intro 3564
intro 3565
intro 3566
intro 3567
intro 3568
gen 3569
gen 3570
gen 3571
gen 3572
gen 3573
gen 3574
gen 3575
mp 1445 3436 3576
intro 3577
imp 1305 89
= 1046 5
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
= 8 446
imp 3585 89
all 3586
imp 3587 89
imp 3584 3588
spec 240 112 1948
spec 3589 17 3590
mp 3579 3591 1948
imp 3165 89
all 3593
spec 892 127 1948
= 112 17
= 127 112
imp 1146 89
all 3598
spec 892 17 1948
= 446 127
= 69 193
imp 3602 89
all 3603
= 59 0
imp 3605 89
spec 198 59 1948
= 0 59
= 0 1
imp 3609 89
imp 326 3610
spec 189 0 1948
spec 3611 59 3612
= 313 148
imp 3614 89
all 3615
imp 3616 89
imp 326 3617
imp 571 3618
spec 333 5 1948
spec 3619 1 3620
imp 2510 326
spec 991 590 1948
spec 3622 5 3623
mp 1372 3624 1948
mp 322 3621 3625
imp 2177 326
spec 991 112 1948
spec 3627 1 3628
mp 1146 3629 1948
mp 326 3626 3630
mp 330 3613 3631
= 1 69
refl 59
law 3634
subst 3633 59 0 1948 3635
mp 3608 3632 3636
intro 3637
mp 3606 3607 3638
= 590 446
* 590 193
* 446 193
= 3641 3642
* 597 193
= 3644 3641
= 597 590
imp 3645 3646
* 765 193
= 3648 221
= 765 5
imp 3649 3650
all 3651
spec 229 590 1948
spec 3652 446 3653
spec 3647 1 3654
* 597 1
* 590 1
= 3656 3657
* 597 430
= 3659 1
* 69 590
* 446 69
* 430 597
= 3663 1
= 127 1
* 69 446
* 430 590
= 3667 1
* 17 446
* 5 3669
* 590 430
= 1 3671
= 3671 1
* 446 3077
* 17 112
* 590 3675
= 3676 1
* 446 17
* 5 3678
* 590 112
* 17 3680
= 3681 70
* 1 590
= 3657 3683
spec 66 446 1948
spec 3684 17 3685
refl 3679
law 3687
subst 3682 3678 3669 3686 3688
* 5 446
* 3690 17
* 17 590
* 3692 1
* 17 3657
= 3693 3694
* 148 1
* 112 59
= 3696 3697
all 3698
spec 86 5 1948
spec 3699 446 3700
spec 3695 17 3701
* 446 5
* 3703 17
* 590 17
* 3705 112
* 1 112
= 3706 3707
spec 3684 5 3685
refl 3704
law 3710
subst 3708 3703 3690 3709 3711
= 1 3706
* 3705 1
* 590 70
= 3714 3715
* 597 5
* 3717 1
* 597 59
= 3718 3719
all 3720
spec 86 446 1948
spec 3721 5 3722
spec 3716 17 3723
subst 3713 3704 3674 3724 3711
subst 3677 3704 3691 3712 3725
subst 3677 3691 3679 3702 3726
subst 3677 3679 3670 3689 3727
= 3671 3657
= 335 3707
spec 66 17 1948
spec 3730 5 3731
refl 3662
law 3733
subst 3729 69 3077 3732 3734
subst 3673 3674 3670 3728 3735
subst 3672 3662 3670 3736 3734
* 3077 446
* 3675 1
* 17 335
= 3739 3740
spec 3699 17 3700
spec 3741 446 3742
= 3667 3683
refl 3666
law 3745
subst 3744 69 3077 3732 3746
subst 3668 3738 3670 3743 3747
subst 3668 3670 3662 3737 3748
= 1 3667
= 637 2152
imp 3751 89
all 3752
imp 3753 89
+ 2157 127
= 17 3755
imp 3756 89
all 3757
imp 3758 89
imp 3759 89
imp 3754 3760
imp 3761 89
imp 3762 89
imp 2150 3763
imp 3764 89
imp 3765 89
imp 258 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
all 3772
imp 3773 89
= 2236 1774
imp 3775 89
all 3776
imp 3777 89
+ 1779 590
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 1771 3787
imp 3788 89
imp 3789 89
imp 258 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
+ 597 127
= 3799 765
+ 765 446
= 3801 798
= 1023 1087
imp 3803 89
all 3804
imp 3805 89
+ 1092 597
= 17 3807
imp 3808 89
all 3809
imp 3810 89
imp 3811 89
imp 3806 3812
imp 3813 89
imp 3814 89
imp 1083 3815
imp 3816 89
imp 3817 89
imp 258 3818
imp 3819 89
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
* 335 590
= 3827 127
imp 3165 3828
imp 3798 3829
imp 3826 3830
imp 3802 3831
imp 3247 3832
+ 798 590
= 3834 1036
= 2388 1050
imp 3836 89
all 3837
imp 3838 89
+ 1055 765
= 17 3840
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3839 3845
imp 3846 89
imp 3847 89
imp 1045 3848
imp 3849 89
imp 3850 89
imp 258 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
= 2303 446
imp 2386 3860
imp 1112 3861
imp 3859 3862
imp 3835 3863
imp 3289 3864
all 3865
= 765 0
imp 3301 3867
* 59 1084
= 3869 17
imp 3870 89
imp 1146 3871
imp 3872 89
imp 3873 89
imp 3333 3874
imp 3875 89
imp 3876 89
imp 2919 3877
imp 3878 89
imp 3879 89
imp 3309 3880
imp 3881 89
imp 3882 89
all 3883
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
imp 3307 3894
imp 3895 89
imp 3868 3896
imp 3897 89
+ 1036 597
= 3899 1179
imp 2510 1148
imp 2585 3901
imp 2434 3902
imp 3900 3903
imp 3898 3904
all 3905
all 3906
= 2978 1084
imp 3908 89
all 3909
imp 3910 89
= 798 0
imp 3911 3912
+ 1084 1
= 3914 1047
imp 3915 89
all 3916
imp 3917 89
+ 1038 112
= 3919 2399
= 637 2894
imp 3921 89
all 3922
imp 3923 89
+ 2899 127
= 17 3925
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
imp 3924 3930
imp 3931 89
imp 3932 89
imp 2891 3933
imp 3934 89
imp 3935 89
imp 258 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
* 59 1047
= 3945 17
imp 3946 89
imp 1146 3947
imp 3948 89
imp 3949 89
imp 3944 3950
imp 3951 89
imp 3952 89
imp 3024 3953
imp 3954 89
imp 3955 89
imp 3920 3956
imp 3957 89
imp 3958 89
all 3959
imp 3960 89
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 3918 3970
imp 3971 89
imp 3913 3972
imp 3973 89
imp 1146 2587
imp 2721 3975
imp 2561 3976
imp 3182 3977
imp 3974 3978
all 3979
all 3980
all 3981
+ 2407 1
= 3983 1047
imp 3984 89
all 3985
imp 3986 89
imp 3987 1028
+ 1047 1
= 3989 1076
imp 3990 89
all 3991
imp 3992 89
+ 2399 112
= 3994 2526
v n22
= 169 3996
imp 3997 89
all 3998
imp 3999 89
imp 4000 297
all 4001
all 4002
s 2884
* 4004 5
s 4005
= 1046 4006
imp 4007 89
all 4008
imp 4009 89
* 1 4006
+ 4011 446
= 17 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
imp 4010 4017
imp 4018 89
imp 4019 89
imp 4003 4020
imp 4021 89
imp 4022 89
imp 258 4023
imp 4024 89
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
= 637 2999
imp 4032 89
all 4033
imp 4034 89
+ 3004 127
= 17 4036
imp 4037 89
all 4038
imp 4039 89
imp 4040 89
imp 4035 4041
imp 4042 89
imp 4043 89
imp 2996 4044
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
imp 4055 1152
imp 4056 89
imp 4057 89
imp 4031 4058
imp 4059 89
imp 4060 89
imp 3995 4061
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
imp 3993 4075
imp 4076 89
imp 3988 4077
imp 4078 89
imp 2832 1252
imp 2697 4080
imp 3223 4081
imp 4079 4082
all 4083
all 4084
all 4085
all 4086
+ 2534 1
= 4088 590
imp 4089 89
all 4090
imp 4091 89
imp 4092 1028
= 1030 1038
imp 4094 89
all 4095
imp 4096 89
= 1035 2662
v n23
= 169 4099
imp 4100 89
all 4101
imp 4102 89
imp 4103 297
all 4104
all 4105
s 2989
* 4107 5
s 4108
= 1046 4109
imp 4110 89
all 4111
imp 4112 89
* 1 4109
+ 4114 446
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4113 4120
imp 4121 89
imp 4122 89
imp 4106 4123
imp 4124 89
imp 4125 89
imp 258 4126
imp 4127 89
imp 4128 89
all 4129
imp 4130 89
imp 4131 89
all 4132
imp 4133 89
imp 4134 1155
imp 4135 89
imp 4136 89
imp 4098 4137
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
imp 4148 89
all 4149
imp 4150 89
imp 4097 4151
imp 4152 89
imp 4093 4153
imp 4154 89
= 1177 1076
imp 2808 1253
imp 4156 4157
imp 4155 4158
all 4159
all 4160
all 4161
all 4162
all 4163
spec 1262 765 1948
spec 4164 597 4165
spec 4087 446 4166
spec 3982 127 4167
spec 3907 112 4168
spec 3866 17 4169
spec 3833 5 4170
mp 3206 4171 1948
mp 3800 4172 1948
mp 3798 4173 1948
mp 1348 4174 1948
mp 3774 4175 1948
subst 3750 3666 112 4176 3746
subst 3665 3666 3662 3749 4177
imp 3176 2653
imp 2561 2730
imp 4180 89
imp 4181 89
imp 3182 4182
imp 4183 89
imp 4184 89
all 4185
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
imp 3181 4196
imp 4197 89
imp 4179 4198
imp 4199 89
imp 3217 2764
imp 2697 2841
imp 4202 89
imp 4203 89
imp 3223 4204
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
imp 4215 89
all 4216
imp 4217 89
imp 3222 4218
imp 4219 89
imp 4201 4220
imp 4221 89
* 335 597
= 4223 127
imp 3165 4224
imp 3798 4225
imp 3826 4226
imp 3802 4227
imp 4222 4228
imp 3259 3867
imp 2943 3874
imp 4231 89
imp 4232 89
imp 2808 4233
imp 4234 89
imp 4235 89
imp 3265 4236
imp 4237 89
imp 4238 89
all 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 3264 4250
imp 4251 89
imp 4230 4252
imp 4253 89
= 1147 446
imp 2386 4255
imp 1112 4256
imp 3859 4257
imp 3835 4258
imp 4254 4259
all 4260
imp 3301 3912
imp 3333 3950
imp 4263 89
imp 4264 89
imp 2919 4265
imp 4266 89
imp 4267 89
imp 3309 4268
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
imp 4279 89
all 4280
imp 4281 89
imp 3307 4282
imp 4283 89
imp 4262 4284
imp 4285 89
imp 2510 2587
imp 2585 4287
imp 2434 4288
imp 3900 4289
imp 4286 4290
all 4291
all 4292
= 1036 0
imp 3911 4294
* 59 1076
= 4296 17
imp 4297 89
imp 1146 4298
imp 4299 89
imp 4300 89
imp 3944 4301
imp 4302 89
imp 4303 89
imp 3024 4304
imp 4305 89
imp 4306 89
imp 3920 4307
imp 4308 89
imp 4309 89
all 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 3918 4321
imp 4322 89
imp 4295 4323
imp 4324 89
imp 1146 2723
imp 2721 4326
imp 2561 4327
imp 3182 4328
imp 4325 4329
all 4330
all 4331
all 4332
spec 4087 590 4166
spec 4333 127 4334
spec 4293 112 4335
spec 4261 17 4336
spec 4229 5 4337
mp 4200 4338 1948
mp 3800 4339 1948
mp 3798 4340 1948
mp 1348 4341 1948
mp 3774 4342 1948
subst 3664 112 3662 4178 4343
* 5 3692
= 1 3663
* 3077 590
spec 3741 590 3742
* 1 597
= 3663 4349
refl 3661
law 4351
subst 4350 69 3077 3732 4352
subst 3664 4347 4345 4348 4353
subst 4346 3661 4345 4354 4352
* 590 3077
* 597 3675
= 4357 1
* 5 3705
* 597 112
* 17 4360
= 4361 70
= 3656 4349
spec 66 590 1948
spec 4363 17 4364
refl 4359
law 4366
subst 4362 3705 3692 4365 4367
* 5 590
* 4369 17
* 17 597
* 4371 1
* 17 3656
= 4372 4373
spec 3699 590 3700
spec 4374 17 4375
* 590 5
* 4377 17
* 597 17
* 4379 112
= 4380 3707
spec 4363 5 4364
refl 4378
law 4383
subst 4381 4377 4369 4382 4384
= 1 4380
* 4379 1
* 597 70
= 4387 4388
* 765 5
* 4390 1
* 765 59
= 4391 4392
all 4393
spec 86 590 1948
spec 4394 5 4395
spec 4389 17 4396
subst 4386 4378 4356 4397 4384
subst 4358 4378 4370 4385 4398
subst 4358 4370 4359 4376 4399
subst 4358 4359 4345 4368 4400
= 3659 3656
* 590 69
refl 4403
law 4404
subst 4402 69 3077 3732 4405
subst 3660 4356 4345 4401 4406
subst 3660 4345 3661 4355 4407
subst 3660 3661 3662 4344 4408
subst 3658 69 193 1948 4409
mp 3643 3655 4410
mp 3640 1948 4411
intro 4412
gen 4413
mp 3604 3639 4414
intro 4415
dne 4416
mp 3601 1948 4417
intro 4418
gen 4419
mp 3599 3600 4420
intro 4421
dne 4422
mp 3597 1948 4423
intro 4424
gen 4425
mp 3594 3595 4426
intro 4427
dne 4428
mp 3596 1948 4429
intro 4430
gen 4431
mp 3594 3595 4432
intro 4433
dne 4434
mp 37 1948 4435
intro 4436
gen 4437
mp 1310 3592 4438
intro 4439
dne 4440
mp 104 1948 4441
intro 4442
= 1 5
= 1046 127
imp 4445 89
all 4446
imp 4447 89
imp 4448 191
= 128 446
imp 4450 89
all 4451
imp 4452 89
= 1591 765
imp 2214 1688
imp 4455 89
imp 4456 89
imp 4454 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
imp 4453 4471
imp 4472 89
imp 4449 4473
imp 4474 89
imp 4475 191
imp 4448 4476
= 2236 17
imp 4478 89
all 4479
imp 4480 89
imp 4481 191
= 25 590
imp 4483 89
all 4484
imp 4485 89
= 1177 798
imp 2270 1275
imp 4488 89
imp 4489 89
imp 4487 4490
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
imp 4501 89
all 4502
imp 4503 89
imp 4486 4504
imp 4505 89
imp 4482 4506
imp 4507 89
imp 4508 191
imp 4481 4509
all 4510
spec 1300 112 1948
spec 4511 17 4512
spec 4477 1 4513
mp 1305 4514 1948
mp 1427 4515 1948
refl 1
law 4517
subst 4444 1 0 4516 4518
spec 4477 5 4513
mp 1305 4520 1948
mp 1402 4521 1948
subst 1710 0 1 4519 4522
mp 104 1948 4523
intro 4524
mp 3579 4443 4525
intro 4526
dne 4527
intro 4528
intro 4529
gen 4530
gen 4531
gen 4532
gen 4533
mp 1433 3578 4534
intro 4535
mp 1268 1948 1948
intro 4537
intro 4538
mp 1295 1948 4539
intro 4540
dne 4541
mp 1267 4542 1948
intro 4543
intro 4544
gen 4545
gen 4546
gen 4547
mp 1301 4536 4548
intro 4549
mp 1173 1948 1948
intro 4551
intro 4552
mp 1175 1948 4553
intro 4554
dne 4555
mp 1034 4556 3469
= 3666 112
= 3667 127
* 127 112
* 4560 597
= 4561 446
* 446 127
* 4563 765
= 4564 590
* 590 446
* 4566 798
= 4567 1
= 1 597
= 2512 1050
imp 4570 89
all 4571
imp 4572 89
+ 1055 798
= 17 4574
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 4573 4579
imp 4580 89
imp 4581 89
imp 1045 4582
imp 4583 89
imp 4584 89
imp 258 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
= 2648 2409
imp 4594 89
all 4595
imp 4596 89
+ 2414 1036
= 17 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4597 4603
imp 4604 89
imp 4605 89
imp 2406 4606
imp 4607 89
imp 4608 89
imp 258 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
= 740 2409
imp 4618 89
all 4619
imp 4620 89
+ 2414 112
= 17 4622
imp 4623 89
all 4624
imp 4625 89
imp 4626 89
imp 4621 4627
imp 4628 89
imp 4629 89
imp 2406 4630
imp 4631 89
imp 4632 89
imp 258 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
= 597 1
imp 4641 4642
imp 4617 4643
= 740 2536
imp 4645 89
all 4646
imp 4647 89
+ 2541 112
= 17 4649
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
imp 4648 4654
imp 4655 89
imp 4656 89
imp 2533 4657
imp 4658 89
imp 4659 89
imp 258 4660
imp 4661 89
imp 4662 89
all 4663
imp 4664 89
imp 4665 89
all 4666
imp 4667 89
imp 4668 104
imp 2832 4669
all 4670
spec 1020 1036 1948
spec 4671 590 4672
spec 4644 17 4673
mp 4593 4674 1948
mp 1075 4675 1948
refl 590
law 4677
subst 4569 590 17 4676 4678
* 1 446
* 4680 798
= 4681 112
= 1 590
= 2388 1087
imp 4684 89
all 4685
imp 4686 89
+ 1092 765
= 17 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4687 4693
imp 4694 89
imp 4695 89
imp 1083 4696
imp 4697 89
imp 4698 89
imp 258 4699
imp 4700 89
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
all 4705
imp 4706 89
= 740 1050
imp 4708 89
all 4709
imp 4710 89
+ 1055 112
= 17 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 89
imp 1045 4720
imp 4721 89
imp 4722 89
imp 258 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
= 590 1
imp 4731 4732
imp 4593 4733
imp 4641 104
imp 2721 4735
all 4736
spec 1020 798 1948
spec 4737 446 4738
spec 4734 5 4739
mp 4707 4740 1948
mp 1112 4741 1948
refl 446
law 4743
subst 4683 446 5 4742 4744
* 70 798
= 4746 112
= 1 446
= 1023 1323
imp 4749 89
all 4750
imp 4751 89
+ 1328 597
= 17 4753
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
imp 4752 4758
imp 4759 89
imp 4760 89
imp 1320 4761
imp 4762 89
imp 4763 89
imp 258 4764
imp 4765 89
imp 4766 89
all 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
= 2388 1774
imp 4773 89
all 4774
imp 4775 89
+ 1779 765
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4776 4782
imp 4783 89
imp 4784 89
imp 1771 4785
imp 4786 89
imp 4787 89
imp 258 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
= 446 1
imp 2647 4797
imp 4796 4798
= 740 1087
imp 4800 89
all 4801
imp 4802 89
+ 1092 112
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 1083 4812
imp 4813 89
imp 4814 89
imp 258 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 104
imp 1112 4824
all 4825
spec 1020 597 1948
spec 4826 127 4827
spec 4799 1 4828
mp 4772 4829 1948
imp 589 297
all 4831
all 4832
* 380 5
s 4834
= 637 4835
imp 4836 89
all 4837
imp 4838 89
* 1 4835
+ 4840 127
= 17 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
imp 4839 4846
imp 4847 89
imp 4848 89
imp 4833 4849
imp 4850 89
imp 4851 89
imp 258 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
+ 798 597
= 1035 4861
+ 1 127
+ 1 765
= 4863 4864
= 127 765
imp 4865 4866
+ 1 446
= 4868 13
= 446 5
imp 4869 4870
all 4871
spec 46 112 1948
spec 4872 597 4873
spec 4867 798 4874
+ 1036 127
= 4876 1
+ 1036 765
= 1 4878
refl 4861
law 4880
subst 4879 4861 1036 1948 4881
subst 4877 1036 4861 4882 1948
mp 4862 4875 4883
subst 4860 112 597 4884 1948
mp 2510 4830 4885
refl 127
law 4887
subst 4748 127 1 4886 4888
subst 4747 1 127 4889 1948
subst 4682 5 446 4745 4890
subst 4568 17 590 4679 4891
intro 4892
mp 1148 1948 1948
intro 4894
intro 4895
mp 1150 1948 4896
intro 4897
dne 4898
mp 1148 4893 4899
intro 4900
intro 3545
intro 4902
mp 1150 1948 4903
intro 4904
dne 4905
mp 1146 4901 4906
intro 4907
mp 1151 1948 1948
intro 4909
intro 4910
mp 1153 1948 4911
intro 4912
dne 4913
mp 1151 4908 4914
intro 4915
mp 1112 1948 1948
intro 4917
intro 4918
mp 1153 1948 4919
intro 4920
dne 4921
mp 1112 4916 4922
intro 4923
mp 1154 1948 1948
intro 4925
intro 4926
mp 1156 1948 4927
intro 4928
dne 4929
mp 1154 4924 4930
intro 4931
mp 1075 1948 1948
intro 4933
intro 4934
mp 1156 1948 4935
intro 4936
dne 4937
mp 1075 4932 4938
intro 4939
mp 1157 1948 1948
intro 4941
intro 4942
mp 1159 1948 4943
intro 4944
dne 4945
mp 1157 4940 4946
intro 4947
mp 1037 1948 1948
intro 4949
intro 4950
mp 1159 1948 4951
intro 4952
dne 4953
mp 1037 4948 4954
intro 4955
mp 1160 4956 1948
mp 4565 1948 4957
intro 4958
gen 4959
mp 1162 1948 4960
intro 4961
dne 4962
mp 4562 1948 4963
intro 4964
gen 4965
mp 1165 1948 4966
intro 4967
dne 4968
mp 4559 1948 4969
intro 4970
gen 4971
mp 1168 1948 4972
intro 4973
dne 4974
mp 4558 1948 4975
intro 4976
gen 4977
mp 1171 4557 4978
intro 4979
dne 4980
intro 4981
intro 4982
intro 4983
intro 4984
intro 4985
gen 4986
gen 4987
gen 4988
gen 4989
gen 4990
gen 4991
gen 4992
mp 1263 4550 4993
intro 4994
= 169 1022
imp 4996 89
all 4997
imp 4998 89
imp 4999 297
all 5000
all 5001
s 638
* 5003 5
s 5004
= 637 5005
imp 5006 89
all 5007
imp 5008 89
* 1 5005
+ 5010 127
= 17 5011
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
imp 5009 5016
imp 5017 89
imp 5018 89
imp 5002 5019
imp 5020 89
imp 5021 89
imp 258 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
= 740 5005
imp 5031 89
all 5032
imp 5033 89
+ 5010 112
= 17 5035
imp 5036 89
all 5037
imp 5038 89
imp 5039 89
imp 5034 5040
imp 5041 89
imp 5042 89
imp 5002 5043
imp 5044 89
imp 5045 89
imp 258 5046
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
imp 5054 104
imp 5030 5055
all 5056
all 5057
imp 1020 5058
all 5059
= 637 245
imp 5061 89
all 5062
imp 5063 89
+ 250 127
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5064 5070
imp 5071 89
imp 5072 89
imp 300 5073
imp 5074 89
imp 5075 89
imp 258 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 917 104
imp 5084 5085
all 5086
all 5087
ind 1020
spec 919 1 1948
mp 917 5090 1948
subst 4444 1 51 5091 4518
spec 919 5 1948
mp 5084 5093 1948
subst 1710 51 1 5092 5094
intro 5095
intro 5096
gen 5097
gen 5098
mp 5088 5089 5099
= 17 385
imp 5101 89
imp 1146 5102
imp 5103 89
imp 5104 89
all 5105
= 169 1222
imp 5107 89
all 5108
imp 5109 89
imp 5110 297
all 5111
all 5112
s 848
* 5114 5
s 5115
= 740 5116
imp 5117 89
all 5118
imp 5119 89
* 1 5116
+ 5121 112
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5120 5127
imp 5128 89
imp 5129 89
imp 5113 5130
imp 5131 89
imp 5132 89
imp 258 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
= 5 646
imp 5142 89
imp 2177 5143
imp 5144 89
imp 5145 89
all 5146
imp 5147 89
imp 5141 5148
spec 988 17 1948
spec 5149 5 5150
mp 5030 5151 1948
= 17 646
imp 5153 89
imp 2177 5154
imp 5155 89
imp 5156 89
all 5157
= 637 5116
imp 5159 89
all 5160
imp 5161 89
+ 5121 127
= 17 5163
imp 5164 89
all 5165
imp 5166 89
imp 5167 89
imp 5162 5168
imp 5169 89
imp 5170 89
imp 5113 5171
imp 5172 89
imp 5173 89
imp 258 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
imp 5179 89
all 5180
imp 5181 89
= 169 1187
imp 5183 89
all 5184
imp 5185 89
imp 5186 297
all 5187
all 5188
s 1022
* 5190 5
s 5191
= 740 5192
imp 5193 89
all 5194
imp 5195 89
* 1 5192
+ 5197 112
= 17 5198
imp 5199 89
all 5200
imp 5201 89
imp 5202 89
imp 5196 5203
imp 5204 89
imp 5205 89
imp 5189 5206
imp 5207 89
imp 5208 89
imp 258 5209
imp 5210 89
imp 5211 89
all 5212
imp 5213 89
imp 5214 89
all 5215
imp 5216 89
* 638 1
= 5 5218
imp 5219 89
imp 3165 5220
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5217 5225
spec 988 112 1948
spec 5226 5 5227
mp 5182 5228 1948
* 638 17
= 5230 1
= 1 112
mp 5153 1948 1948
intro 5233
intro 5234
mp 5155 1948 5235
intro 5236
dne 5237
refl 17
law 5239
subst 5232 17 646 5238 5240
= 5230 5218
= 1046 1224
imp 5243 89
all 5244
imp 5245 89
+ 1229 446
= 17 5247
imp 5248 89
all 5249
imp 5250 89
imp 5251 89
imp 5246 5252
imp 5253 89
imp 5254 89
imp 1221 5255
imp 5256 89
imp 5257 89
imp 258 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 3165 1710
imp 5266 5267
imp 2386 104
imp 1372 5269
all 5270
spec 5271 5 1948
spec 5268 1 5272
= 112 643
imp 5274 89
imp 3774 5275
mp 3774 1948 1948
intro 5277
intro 5278
mp 5276 1948 5279
intro 5280
dne 5281
mp 3774 5273 5282
mp 2177 1948 1948
intro 5284
intro 5285
mp 5155 1948 5286
intro 5287
dne 5288
mp 2177 5283 5289
refl 643
law 5291
subst 5242 5 1 5290 5292
subst 5231 646 17 5241 5293
mp 5274 1948 1948
intro 5295
intro 5296
mp 5276 1948 5297
intro 5298
dne 5299
subst 3665 643 17 5294 5300
mp 3596 1948 5301
intro 5302
gen 5303
mp 5158 5229 5304
intro 5305
dne 5306
mp 37 1948 5307
intro 5308
gen 5309
mp 5106 5152 5310
intro 5311
dne 5312
intro 5313
intro 5314
gen 5315
gen 5316
intro 5317
gen 5318
mp 5060 5100 5319
mp 1021 4995 5320
intro 5321
imp 944 326
all 5323
imp 991 5324
all 5325
imp 917 326
all 5327
ind 991
spec 317 0 1948
subst 326 51 1 5092 5330
intro 5331
gen 5332
mp 5328 5329 5333
= 5 385
imp 5335 89
imp 1146 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5054 5341
spec 988 5 1948
spec 5342 1 5343
mp 944 5344 1948
= 1 17
refl 5
law 5347
subst 5346 5 979 1948 5348
= 313 380
imp 5350 89
all 5351
imp 5352 89
= 313 636
imp 5354 89
all 5355
imp 5356 89
= 313 643
imp 5358 89
all 5359
imp 5360 89
imp 326 5361
imp 5357 5362
spec 333 168 1948
spec 5363 1 5364
spec 317 17 1948
mp 5353 5365 5366
imp 1146 326
spec 5368 1 1948
mp 978 5369 1948
mp 326 5367 5370
subst 326 979 5 5349 5371
intro 5372
mp 980 1948 1948
intro 5374
intro 5375
mp 982 1948 5376
intro 5377
dne 5378
mp 980 5373 5379
intro 5380
mp 978 1948 1948
intro 5382
intro 5383
mp 982 1948 5384
intro 5385
dne 5386
mp 978 5381 5387
intro 5388
mp 983 5389 1948
mp 322 1948 5390
intro 5391
gen 5392
mp 985 5345 5393
intro 5394
dne 5395
intro 5396
gen 5397
intro 5398
gen 5399
mp 5326 5334 5400
mp 992 5322 5401
intro 5402
imp 5106 89
= 112 646
imp 5405 89
imp 2177 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
s 5230
= 7 5412
imp 5413 89
all 5414
imp 5415 89
* 1 5412
+ 5417 5
= 112 5418
imp 5419 89
all 5420
imp 5421 89
imp 5422 89
imp 5416 5423
imp 5424 89
imp 5425 89
all 5426
= 446 270
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 268 5432
imp 5433 89
imp 5434 89
all 5435
imp 5436 89
all 5437
spec 417 5 1948
spec 5438 1 5439
spec 415 112 5440
= 127 5218
imp 5442 89
imp 3165 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
spec 5446 1 1948
= 127 251
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
imp 249 5454
imp 5455 89
= 590 270
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 268 5461
imp 5462 89
= 590 289
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
imp 287 5468
imp 5469 89
imp 5463 5470
imp 1116 5471
all 5472
all 5473
= 169 1121
imp 5475 89
all 5476
imp 5477 89
+ 1126 17
= 127 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5478 5484
imp 5485 89
imp 5486 89
imp 5474 5487
imp 5488 89
imp 5489 89
imp 5456 5490
imp 5491 89
imp 5492 89
all 5493
imp 5494 89
spec 2175 17 1948
* 51 17
s 5497
= 243 5498
imp 5499 89
all 5500
imp 5501 89
* 1 5498
+ 5503 51
= 112 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5502 5509
imp 5510 89
* 281 127
s 5512
= 280 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 278
= 446 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 822 5526
imp 948 5527
all 5528
all 5529
imp 5530 5426
imp 5531 89
imp 5532 89
imp 5511 5533
imp 5534 89
spec 5493 5 1948
mp 5511 1948 1948
= 740 1222
imp 5538 89
all 5539
imp 5540 89
= 7 462
imp 5542 89
all 5543
imp 5544 89
* 1 462
+ 5546 5
= 590 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5545 5552
imp 5553 89
+ 4835 1
s 380
* 5556 446
s 5557
= 5555 5558
imp 5559 89
all 5560
imp 5561 89
* 1 5558
+ 5563 4834
= 590 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5562 5569
imp 5570 89
imp 5554 5571
imp 5541 5572
* 281 590
s 5574
= 280 5575
imp 5576 89
all 5577
imp 5578 89
* 1 5575
+ 5580 278
= 597 5581
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 5579 5586
imp 5587 89
imp 606 5588
imp 5186 5589
all 5590
spec 5591 5 1948
spec 5573 1 5592
= 2519 1022
imp 5594 89
all 5595
imp 5596 89
= 740 765
imp 5598 89
all 5599
imp 5600 89
= 2655 5
imp 5602 89
all 5603
imp 5604 89
= 740 5
imp 5606 89
all 5607
imp 5608 89
imp 5605 5609
imp 5601 5610
= 637 5
imp 5612 89
all 5613
imp 5614 89
imp 108 5615
imp 1450 5616
all 5617
spec 125 6 1948
spec 5618 590 5619
spec 5611 848 5620
mp 948 5621 1948
spec 102 590 1948
mp 5597 5622 5623
mp 4999 5593 5624
mp 822 5625 1948
intro 5626
intro 5627
gen 5628
gen 5629
mp 5530 1948 5630
mp 5425 5631 1948
intro 5632
mp 5532 5537 5633
intro 5634
mp 5535 5536 5635
intro 5636
mp 5495 5496 5637
intro 5638
mp 2177 1948 5639
+ 953 1
* 5003 17
s 5642
= 5641 5643
imp 5644 89
all 5645
imp 5646 89
* 1 5643
+ 5648 952
= 112 5649
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
imp 5647 5654
imp 5655 89
= 637 5643
imp 5657 89
all 5658
imp 5659 89
+ 5648 127
= 112 5661
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 5660 5666
imp 5667 89
* 5114 112
s 5669
= 1046 5670
imp 5671 89
all 5672
imp 5673 89
* 1 5670
+ 5675 446
= 127 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5674 5681
imp 5682 89
= 7 5670
imp 5684 89
all 5685
imp 5686 89
+ 5675 5
= 127 5688
imp 5689 89
all 5690
imp 5691 89
imp 5692 89
imp 5687 5693
imp 5694 89
imp 5695 3665
imp 5683 5696
* 5190 127
s 5698
= 169 5699
imp 5700 89
all 5701
imp 5702 89
* 1 5699
+ 5704 17
= 446 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5703 5710
imp 5711 89
= 7 5699
imp 5713 89
all 5714
imp 5715 89
+ 5704 5
= 446 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5724 104
imp 5712 5725
all 5726
= 169 462
imp 5728 89
all 5729
imp 5730 89
+ 5546 17
= 590 5732
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 5731 5737
imp 5738 89
imp 5554 104
imp 5739 5740
all 5741
all 5742
= 597 540
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 538 5748
imp 5749 89
= 597 692
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 691 5755
imp 5756 89
imp 5757 104
imp 5750 5758
all 5759
all 5760
all 5761
spec 705 17 1948
spec 5762 5 5763
spec 5743 636 5764
spec 5727 112 5765
spec 5697 646 5766
mp 5668 5767 1948
= 1046 638
imp 5769 89
all 5770
imp 5771 89
= 2236 848
imp 5773 89
all 5774
imp 5775 89
* 848 112
s 5777
= 7 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 5
= 127 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
+ 1121 1
= 5792 5670
imp 5793 89
all 5794
imp 5795 89
+ 5675 1120
= 127 5797
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
imp 5796 5802
imp 5803 89
imp 5791 5804
imp 5776 5805
imp 4999 5527
all 5807
spec 5808 127 1948
spec 5806 1 5809
spec 92 636 1948
mp 5772 5810 5811
mp 5425 5812 1948
mp 5656 5768 5813
mp 5405 5640 5814
intro 5815
mp 5408 5449 5816
intro 5817
mp 5448 1948 5818
intro 5819
gen 5820
mp 5427 5441 5821
intro 5822
dne 5823
intro 5824
mp 932 1948 1948
intro 5826
intro 5827
mp 934 1948 5828
intro 5829
dne 5830
mp 932 5825 5831
intro 5832
mp 855 1948 1948
intro 5834
intro 5835
mp 934 1948 5836
intro 5837
dne 5838
mp 855 5833 5839
intro 5840
mp 935 1948 1948
intro 5842
intro 5843
mp 937 1948 5844
intro 5845
dne 5846
mp 935 5841 5847
intro 5848
mp 258 1948 1948
intro 5850
intro 5851
mp 937 1948 5852
intro 5853
dne 5854
mp 258 5849 5855
intro 5856
mp 938 5857 1948
mp 5411 1948 5858
intro 5859
gen 5860
mp 940 1948 5861
intro 5862
dne 5863
mp 5404 1948 5864
intro 5865
gen 5866
mp 943 1948 5867
intro 5868
dne 5869
intro 5870
gen 5871
gen 5872
mp 989 5403 5873
intro 5874
= 5 51
= 17 51
= 637 5498
imp 5878 89
all 5879
imp 5880 89
+ 5503 127
= 112 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5881 5887
imp 5888 89
= 7 5498
imp 5890 89
all 5891
imp 5892 89
+ 5503 5
= 112 5894
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
imp 5893 5899
imp 5900 89
= 112 1
imp 5901 5902
imp 5889 5903
* 51 112
s 5905
= 169 5906
imp 5907 89
all 5908
imp 5909 89
* 1 5906
+ 5911 17
= 127 5912
imp 5913 89
all 5914
imp 5915 89
imp 5916 89
imp 5910 5917
imp 5918 89
= 7 5906
imp 5920 89
all 5921
imp 5922 89
+ 5911 5
= 127 5924
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
imp 5923 5929
imp 5930 89
imp 5931 104
imp 5919 5932
all 5933
= 590 540
imp 5935 89
all 5936
imp 5937 89
imp 5938 89
imp 538 5939
imp 5940 89
= 590 692
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 691 5946
imp 5947 89
imp 5948 104
imp 5941 5949
all 5950
all 5951
all 5952
spec 705 5 1948
spec 5953 1 5954
spec 703 0 5955
spec 5934 17 5956
spec 5904 51 5957
mp 905 5958 1948
mp 258 5959 1948
intro 5960
mp 905 1948 1948
intro 5962
intro 5963
mp 907 1948 5964
intro 5965
dne 5966
mp 905 5961 5967
intro 5968
mp 300 1948 1948
intro 5970
intro 5971
mp 907 1948 5972
intro 5973
dne 5974
mp 300 5969 5975
intro 5976
mp 908 1948 1948
intro 5978
intro 5979
mp 910 1948 5980
intro 5981
dne 5982
mp 908 5977 5983
intro 5984
mp 910 1948 5852
intro 5986
dne 5987
mp 258 5985 5988
intro 5989
mp 911 5990 1948
mp 5877 1948 5991
intro 5992
gen 5993
mp 913 1948 5994
intro 5995
dne 5996
mp 5876 1948 5997
intro 5998
gen 5999
mp 916 1948 6000
intro 6001
dne 6002
intro 6003
gen 6004
mp 920 5875 6005
intro 6006
imp 944 89
all 6008
imp 6009 89
imp 892 6010
all 6011
imp 917 89
all 6013
imp 6014 89
ind 892
spec 6013 51 1948
mp 312 6017 1948
intro 6018
mp 6015 6016 6019
imp 5054 89
all 6021
imp 6022 89
spec 6021 58 1948
* 638 112
s 6025
+ 6026 1
= 6027 5005
imp 6028 89
all 6029
imp 6030 89
+ 5010 6025
= 17 6032
imp 6033 89
all 6034
imp 6035 89
imp 6036 89
imp 6031 6037
imp 6038 89
imp 6039 89
imp 5002 6040
imp 6041 89
imp 6042 89
imp 258 6043
imp 6044 89
imp 6045 89
all 6046
imp 6047 89
imp 6048 89
all 6049
imp 6050 89
imp 978 6051
spec 888 5 1948
spec 6052 1 6053
mp 847 6054 1948
mp 886 6024 6055
intro 6056
mp 6023 1948 6057
intro 6058
gen 6059
mp 891 1948 6060
intro 6061
dne 6062
intro 6063
gen 6064
mp 6012 6020 6065
mp 893 6007 6066
intro 6067
* 638 127
s 6069
+ 6070 1
= 6071 5005
imp 6072 89
all 6073
imp 6074 89
+ 5010 6069
= 17 6076
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
imp 6075 6081
imp 6082 89
imp 6083 89
imp 5002 6084
imp 6085 89
imp 6086 89
imp 258 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 89
all 6093
imp 6094 89
* 848 446
s 6096
+ 6097 1
= 6098 5116
imp 6099 89
all 6100
imp 6101 89
+ 5121 6096
= 17 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6102 6108
imp 6109 89
imp 6110 89
imp 5113 6111
imp 6112 89
imp 6113 89
imp 258 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
all 6120
imp 6121 89
= 7 459
imp 6123 89
all 6124
imp 6125 89
* 1 459
+ 6127 5
= 590 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
imp 6135 277
imp 5110 6136
all 6137
all 6138
imp 6139 89
imp 6110 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 606 277
imp 5186 6148
all 6149
all 6150
imp 6151 89
imp 5205 6152
imp 6153 89
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
* 380 17
= 798 767
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 764 6166
imp 6167 89
imp 6168 277
imp 758 6169
all 6170
all 6171
imp 6172 89
imp 754 6173
imp 6174 89
imp 6175 89
all 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
all 6181
all 6182
spec 790 5 1948
spec 6183 1 6184
spec 788 380 6185
spec 6160 6161 6186
* 1022 590
s 6188
+ 6189 1
= 6190 5192
imp 6191 89
all 6192
imp 6193 89
+ 5197 6188
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 89
imp 5189 6203
imp 6204 89
imp 6205 89
imp 258 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
= 169 1321
imp 6215 89
all 6216
imp 6217 89
imp 6218 297
all 6219
all 6220
* 1222 597
s 6222
+ 6223 1
s 1222
* 6225 5
s 6226
= 6224 6227
imp 6228 89
all 6229
imp 6230 89
* 1 6227
+ 6232 6222
= 17 6233
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 6231 6238
imp 6239 89
imp 6240 89
imp 6221 6241
imp 6242 89
imp 6243 89
imp 258 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 6249 89
all 6250
imp 6251 89
= 112 251
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
imp 249 6257
imp 6258 89
= 446 289
imp 6260 89
all 6261
imp 6262 89
imp 6263 89
imp 287 6264
imp 6265 89
imp 5434 6266
imp 5186 6267
all 6268
all 6269
= 112 6195
imp 6271 89
all 6272
imp 6273 89
imp 6274 89
imp 6194 6275
imp 6276 89
imp 6277 89
imp 6270 6278
imp 6279 89
imp 6280 89
imp 6259 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
spec 6250 5 1948
spec 6284 1 1948
= 243 5906
imp 6289 89
all 6290
imp 6291 89
+ 5911 51
= 127 6293
imp 6294 89
all 6295
imp 6296 89
imp 6297 89
imp 6292 6298
imp 6299 89
= 313 848
imp 6301 89
all 6302
imp 6303 89
= 313 1022
imp 6305 89
all 6306
imp 6307 89
* 51 127
s 6309
= 7 6310
imp 6311 89
all 6312
imp 6313 89
* 1 6310
+ 6315 5
= 446 6316
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
imp 6314 6321
imp 6322 89
imp 6323 5901
imp 6308 6324
spec 6138 0 1948
spec 6325 51 6326
spec 317 446 1948
mp 6304 6327 6328
mp 6300 6329 1948
mp 258 1948 6330
= 5 597
imp 6332 89
* 281 446
s 6334
= 280 6335
imp 6336 89
all 6337
imp 6338 89
* 1 6335
+ 6340 278
= 590 6341
imp 6342 89
all 6343
imp 6344 89
imp 6345 89
imp 6339 6346
imp 6347 89
+ 281 1
= 6349 1222
imp 6350 89
all 6351
imp 6352 89
+ 5556 1
= 6354 1187
imp 6355 89
all 6356
imp 6357 89
* 5556 590
s 6359
= 7 6360
imp 6361 89
all 6362
imp 6363 89
* 1 6360
+ 6365 5
= 597 6366
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
imp 6364 6371
imp 6372 89
* 5556 127
s 6374
= 7 6375
imp 6376 89
all 6377
imp 6378 89
* 1 6375
+ 6380 5
= 446 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6379 6386
imp 6387 89
imp 6373 6388
imp 6358 6389
imp 774 6135
imp 6218 6391
all 6392
spec 6393 6 1948
spec 6390 58 6394
= 6354 6
imp 6396 89
all 6397
imp 6398 89
imp 5609 6399
spec 175 6 1948
spec 6400 597 6401
mp 1116 6402 1948
mp 6353 6395 6403
= 740 798
imp 6405 89
all 6406
imp 6407 89
* 380 590
s 6409
= 7 6410
imp 6411 89
all 6412
imp 6413 89
* 1 6410
+ 6415 5
= 597 6416
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
imp 6414 6421
imp 6422 89
= 5555 6360
imp 6424 89
all 6425
imp 6426 89
+ 6365 4834
= 597 6428
imp 6429 89
all 6430
imp 6431 89
imp 6432 89
imp 6427 6433
imp 6434 89
imp 6423 6435
imp 6408 6436
* 281 597
s 6438
= 280 6439
imp 6440 89
all 6441
imp 6442 89
* 1 6439
+ 6444 278
= 765 6445
imp 6446 89
all 6447
imp 6448 89
imp 6449 89
imp 6443 6450
imp 6451 89
imp 774 6452
imp 1218 6453
all 6454
spec 6455 5 1948
spec 6437 1 6456
mp 1116 6457 1948
all 6393
= 169 1772
imp 6460 89
all 6461
imp 6462 89
imp 6463 808
all 6464
all 6465
= 740 1187
imp 6467 89
all 6468
imp 6469 89
imp 699 6423
imp 6470 6471
imp 6466 6472
= 169 1085
imp 6474 89
all 6475
imp 6476 89
* 168 798
s 6478
= 7 6479
imp 6480 89
all 6481
imp 6482 89
* 1 6479
+ 6484 5
= 1036 6485
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 6483 6490
imp 6491 89
imp 6492 774
imp 6477 6493
all 6494
all 6495
imp 6135 774
imp 6218 6497
imp 6496 6498
all 6499
* 168 1036
s 6501
= 7 6502
imp 6503 89
all 6504
imp 6505 89
* 1 6502
+ 6507 5
= 1179 6508
imp 6509 89
all 6510
imp 6511 89
imp 6512 89
imp 6506 6513
imp 6514 89
imp 6515 807
imp 589 6516
all 6517
all 6518
imp 606 807
imp 815 6520
imp 6519 6521
all 6522
all 6523
* 168 1179
s 6525
= 7 6526
imp 6527 89
all 6528
imp 6529 89
* 1 6526
+ 6531 5
= 1084 6532
imp 6533 89
all 6534
imp 6535 89
imp 6536 89
imp 6530 6537
imp 6538 89
= 1036 599
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
imp 596 6544
imp 6545 89
imp 6539 6546
imp 589 6547
all 6548
all 6549
= 765 718
imp 6551 89
all 6552
imp 6553 89
imp 6554 89
imp 716 6555
imp 6556 89
imp 6557 6492
imp 815 6558
imp 6550 6559
all 6560
all 6561
all 6562
* 168 1084
s 6564
= 7 6565
imp 6566 89
all 6567
imp 6568 89
* 1 6565
+ 6570 5
= 1047 6571
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 6569 6576
imp 6577 89
imp 6578 606
imp 589 6579
all 6580
all 6581
imp 822 6515
imp 815 6583
imp 6582 6584
all 6585
all 6586
all 6587
all 6588
= 1076 800
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 797 6594
imp 6595 89
imp 6596 606
imp 589 6597
all 6598
all 6599
= 1084 599
imp 6601 89
all 6602
imp 6603 89
imp 6604 89
imp 596 6605
imp 6606 89
imp 822 6607
imp 815 6608
imp 6600 6609
all 6610
all 6611
all 6612
all 6613
all 6614
spec 831 446 1948
spec 6615 127 6616
spec 6589 112 6617
spec 6563 17 6618
spec 6524 1022 6619
spec 6500 5 6620
spec 6473 1 6621
mp 6459 6622 1948
mp 5110 6623 1948
mp 277 6624 1948
mp 6135 6458 6625
mp 6348 6404 6626
intro 6627
= 25 765
imp 6629 89
all 6630
imp 6631 89
imp 1710 89
imp 6633 5609
imp 121 6634
spec 210 5 1948
spec 6635 597 6636
= 740 6
imp 6638 89
all 6639
imp 6640 89
imp 6641 121
spec 349 5 1948
spec 6642 597 6643
mp 5110 6644 1948
mp 6632 6637 6645
mp 6333 6646 1948
mp 1116 6628 6647
mp 296 1948 6648
intro 6649
* 6 17
s 6651
+ 6652 1
s 6
* 6654 127
s 6655
= 6653 6656
imp 6657 89
all 6658
imp 6659 89
* 1 6656
+ 6661 6651
= 446 6662
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
imp 6660 6667
imp 6668 89
subst 5346 5 597 1948 5348
+ 1189 1
s 1187
* 6672 127
s 6673
= 6671 6674
imp 6675 89
all 6676
imp 6677 89
* 1 6674
+ 6679 1188
= 446 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6678 6685
imp 6686 89
* 1222 112
s 6688
= 7 6689
imp 6690 89
all 6691
imp 6692 89
* 1 6689
+ 6694 5
= 127 6695
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
imp 6693 6700
imp 6701 89
= 1023 6689
imp 6703 89
all 6704
imp 6705 89
+ 6694 597
= 127 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
* 1187 127
s 6715
= 2388 6716
imp 6717 89
all 6718
imp 6719 89
* 1 6716
+ 6721 765
= 446 6722
imp 6723 89
all 6724
imp 6725 89
imp 6726 89
imp 6720 6727
imp 6728 89
= 7 6716
imp 6730 89
all 6731
imp 6732 89
+ 6721 5
= 446 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
imp 6741 4642
imp 6729 6742
* 1321 446
s 6744
= 169 6745
imp 6746 89
all 6747
imp 6748 89
* 1 6745
+ 6750 17
= 590 6751
imp 6752 89
all 6753
imp 6754 89
imp 6755 89
imp 6749 6756
imp 6757 89
= 7 6745
imp 6759 89
all 6760
imp 6761 89
+ 6750 5
= 590 6763
imp 6764 89
all 6765
imp 6766 89
imp 6767 89
imp 6762 6768
imp 6769 89
imp 6770 104
imp 6758 6771
all 6772
= 169 6410
imp 6774 89
all 6775
imp 6776 89
+ 6415 17
= 597 6778
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
imp 6777 6783
imp 6784 89
imp 6423 104
imp 6785 6786
all 6787
all 6788
= 765 540
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 538 6794
imp 6795 89
= 765 692
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 691 6801
imp 6802 89
imp 6803 104
imp 6796 6804
all 6805
all 6806
all 6807
spec 705 112 1948
spec 6808 17 6809
spec 6789 597 6810
spec 6773 590 6811
spec 6743 1 6812
* 1222 446
s 6814
= 1023 6815
imp 6816 89
all 6817
imp 6818 89
* 1 6815
+ 6820 597
= 590 6821
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
imp 6819 6826
imp 6827 89
= 2388 1222
imp 6829 89
all 6830
imp 6831 89
= 2512 1187
imp 6833 89
all 6834
imp 6835 89
* 1187 590
s 6837
= 7 6838
imp 6839 89
all 6840
imp 6841 89
* 1 6838
+ 6843 5
= 597 6844
imp 6845 89
all 6846
imp 6847 89
imp 6848 89
imp 6842 6849
imp 6850 89
imp 6851 6741
imp 6836 6852
spec 6393 597 1948
spec 6853 590 6854
spec 92 1022 1948
mp 6832 6855 6856
mp 6828 6857 1948
mp 6714 6813 6858
= 169 503
imp 6860 89
all 6861
imp 6862 89
* 1 503
+ 6864 17
= 446 6865
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
imp 6863 6870
imp 6871 89
subst 6872 5 597 1948 1948
mp 6702 6859 6873
subst 6687 590 1 6874 1948
subst 6669 597 5 6670 6875
mp 296 1948 6876
intro 6877
mp 6333 6650 6878
intro 6879
dne 6880
intro 6881
intro 6882
gen 6883
gen 6884
mp 5113 1948 6885
mp 6110 6886 1948
intro 6887
mp 6113 6331 6888
intro 6889
mp 6116 6288 6890
intro 6891
mp 6286 6287 6892
intro 6893
intro 6894
mp 6139 1948 1948
intro 6896
intro 6897
mp 6141 1948 6898
intro 6899
dne 6900
mp 6139 6895 6901
intro 6902
mp 6110 1948 1948
intro 6904
intro 6905
mp 6141 1948 6906
intro 6907
dne 6908
mp 6110 6903 6909
intro 6910
mp 6142 6911 1948
mp 6252 1948 6912
intro 6913
gen 6914
mp 6144 1948 6915
intro 6916
dne 6917
mp 6214 1948 6918
intro 6919
gen 6920
mp 6147 6187 6921
intro 6922
dne 6923
intro 6924
mp 754 1948 1948
intro 6926
intro 6927
mp 837 1948 6928
intro 6929
dne 6930
mp 754 6925 6931
intro 6932
mp 835 1948 1948
intro 6934
intro 6935
mp 837 1948 6936
intro 6937
dne 6938
mp 835 6933 6939
intro 6940
mp 838 1948 1948
intro 6942
intro 6943
mp 840 1948 6944
intro 6945
dne 6946
mp 838 6941 6947
intro 6948
mp 840 1948 5852
intro 6950
dne 6951
mp 258 6949 6952
intro 6953
mp 841 6954 1948
mp 6122 1948 6955
intro 6956
gen 6957
mp 843 1948 6958
intro 6959
dne 6960
mp 6095 1948 6961
intro 6962
gen 6963
mp 846 1948 6964
intro 6965
dne 6966
intro 6967
gen 6968
gen 6969
mp 889 6068 6970
intro 6971
* 380 597
s 6973
= 7 6974
imp 6975 89
all 6976
imp 6977 89
* 1 6974
+ 6979 5
= 765 6980
imp 6981 89
all 6982
imp 6983 89
imp 6984 89
imp 6978 6985
imp 6986 89
imp 6987 89
all 6988
imp 807 89
all 6990
imp 6991 89
= 1036 270
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 268 6997
imp 6998 89
imp 6999 89
all 7000
imp 7001 89
all 7002
spec 417 590 1948
spec 7003 446 7004
spec 6992 5 7005
= 169 6974
imp 7007 89
all 7008
imp 7009 89
+ 6979 17
= 765 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7010 7016
imp 7017 89
* 636 765
s 7019
= 7 7020
imp 7021 89
all 7022
imp 7023 89
* 1 7020
+ 7025 5
= 798 7026
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
imp 7024 7031
imp 7032 89
* 636 590
s 7034
= 169 7035
imp 7036 89
all 7037
imp 7038 89
* 1 7035
+ 7040 17
= 597 7041
imp 7042 89
all 7043
imp 7044 89
imp 7045 89
imp 7039 7046
imp 7047 89
= 7 7035
imp 7049 89
all 7050
imp 7051 89
+ 7040 5
= 597 7053
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 7052 7058
imp 7059 89
imp 7060 104
imp 7048 7061
* 638 597
s 7063
= 169 7064
imp 7065 89
all 7066
imp 7067 89
* 1 7064
+ 7069 17
= 765 7070
imp 7071 89
all 7072
imp 7073 89
imp 7074 89
imp 7068 7075
imp 7076 89
= 7 7064
imp 7078 89
all 7079
imp 7080 89
+ 7069 5
= 765 7082
imp 7083 89
all 7084
imp 7085 89
imp 7086 89
imp 7081 7087
imp 7088 89
imp 7089 104
imp 7077 7090
all 7091
* 380 765
s 7093
= 169 7094
imp 7095 89
all 7096
imp 7097 89
* 1 7094
+ 7099 17
= 798 7100
imp 7101 89
all 7102
imp 7103 89
imp 7104 89
imp 7098 7105
imp 7106 89
= 7 7094
imp 7108 89
all 7109
imp 7110 89
+ 7099 5
= 798 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7111 7117
imp 7118 89
imp 7119 104
imp 7107 7120
all 7121
all 7122
= 1036 540
imp 7124 89
all 7125
imp 7126 89
imp 7127 89
imp 538 7128
imp 7129 89
= 1036 692
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
imp 691 7135
imp 7136 89
imp 7137 104
imp 7130 7138
all 7139
all 7140
all 7141
spec 705 446 1948
spec 7142 127 7143
spec 7123 17 7144
spec 7092 1 7145
spec 7062 5 7146
= 740 127
imp 7148 89
all 7149
imp 7150 89
= 637 446
imp 7152 89
all 7153
imp 7154 89
imp 7033 7060
imp 7155 7156
imp 758 6493
all 7158
spec 7159 17 1948
spec 7157 1 7160
mp 7151 7161 1948
mp 6987 7162 1948
mp 5554 7147 7163
mp 5739 7164 1948
subst 7033 1 5 7165 1948
mp 7018 1948 7166
intro 7167
gen 7168
mp 6989 7006 7169
intro 7170
dne 7171
intro 7172
intro 7173
intro 7174
gen 7175
gen 7176
gen 7177
gen 7178
gen 7179
gen 7180
gen 7181
mp 832 6972 7182
intro 7183
imp 445 365
imp 326 7185
all 7186
+ 446 17
+ 7188 1
= 7189 5
imp 7190 89
all 7191
imp 7192 89
imp 7193 89
imp 7187 7194
imp 7195 89
imp 7196 89
imp 326 7197
imp 7198 89
imp 7199 89
all 7200
+ 1312 1
= 7202 5
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 368 7207
imp 7208 89
imp 7209 89
imp 326 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
spec 378 113 1948
spec 7215 5 7216
imp 807 277
imp 948 7218
all 7219
all 7220
imp 7221 89
imp 1004 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 774 725
imp 758 7231
all 7232
all 7233
imp 7234 89
all 7235
= 1721 5
imp 7237 89
all 7238
imp 7239 89
imp 3588 365
imp 326 7241
all 7242
= 1030 5
imp 7244 89
all 7245
imp 7246 89
imp 807 725
imp 948 7248
all 7249
all 7250
imp 7251 89
all 7252
imp 7253 89
imp 7247 7254
imp 7243 7255
imp 326 7256
imp 6492 725
imp 589 7258
all 7259
all 7260
imp 7261 89
all 7262
imp 7263 89
imp 3445 7264
imp 368 7265
imp 326 7266
all 7267
= 1179 599
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 596 7273
imp 7274 89
imp 7275 725
imp 589 7276
all 7277
all 7278
imp 7279 89
all 7280
imp 7281 89
imp 5605 7282
imp 368 7283
imp 326 7284
all 7285
all 7286
spec 738 127 1948
spec 7287 112 7288
spec 7268 17 7289
spec 7257 1 7290
mp 326 7291 1948
mp 7187 7292 1948
= 1721 7188
imp 7294 89
all 7295
imp 7296 89
= 1030 1312
imp 7298 89
all 7299
imp 7300 89
imp 7206 7247
imp 7301 7302
= 2519 17
imp 7304 89
all 7305
imp 7306 89
imp 108 3445
imp 7307 7308
all 7309
+ 127 5
spec 125 127 1948
spec 7310 7311 7312
spec 7303 1 7313
= 7311 7311
spec 7295 5 1948
refl 7311
law 7317
mp 7315 7316 7318
intro 7319
mp 7297 7314 7320
mp 7193 7321 1948
mp 7240 7293 7322
= 1046 1121
imp 7324 89
all 7325
imp 7326 89
+ 1126 446
= 17 7328
imp 7329 89
all 7330
imp 7331 89
imp 7332 89
imp 7327 7333
imp 7334 89
imp 6492 277
imp 1116 7336
all 7337
all 7338
imp 7339 89
imp 7335 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
all 7346
imp 7347 89
= 637 6026
imp 7349 89
all 7350
imp 7351 89
* 1 6026
+ 7353 127
= 5 7354
imp 7355 89
all 7356
imp 7357 89
imp 7358 89
imp 7352 7359
imp 7360 89
= 127 6128
imp 7362 89
all 7363
imp 7364 89
imp 7365 89
imp 6126 7366
imp 7367 89
= 112 6128
imp 7369 89
all 7370
imp 7371 89
imp 7372 89
imp 6126 7373
imp 7374 89
imp 7368 7375
imp 948 7376
all 7377
all 7378
imp 7379 89
imp 7361 7380
imp 7381 89
imp 7382 89
all 7383
imp 3588 494
imp 326 7385
all 7386
= 8 590
imp 7388 89
all 7389
imp 7390 89
imp 7391 575
imp 326 7392
all 7393
* 848 127
s 7395
= 169 7396
imp 7397 89
all 7398
imp 7399 89
* 1 7396
+ 7401 17
= 5 7402
imp 7403 89
all 7404
imp 7405 89
imp 7406 89
imp 7400 7407
imp 7408 89
= 446 599
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 596 7414
imp 7415 89
imp 7416 613
imp 1116 7417
all 7418
all 7419
imp 7420 89
imp 7409 7421
imp 7422 89
imp 7423 89
all 7424
imp 7425 89
imp 361 7426
imp 7394 7427
imp 571 7428
imp 361 450
imp 326 7430
all 7431
= 5 5732
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 5731 7437
imp 7438 89
= 590 767
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
imp 764 7444
imp 7445 89
= 112 767
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 764 7451
imp 7452 89
imp 7446 7453
imp 589 7454
all 7455
all 7456
imp 7457 89
imp 7439 7458
imp 7459 89
imp 7460 89
all 7461
imp 7462 89
imp 445 7463
imp 7432 7464
imp 441 7465
all 7466
spec 629 1 1948
spec 628 5 7468
spec 7467 112 7469
spec 7429 17 7470
mp 322 7471 1948
mp 7387 7472 1948
= 7202 17
imp 7474 89
all 7475
imp 7476 89
= 113 1312
imp 7478 89
all 7479
imp 7480 89
= 128 3799
imp 7482 89
all 7483
imp 7484 89
+ 3799 1
= 7486 5
imp 7487 89
all 7488
imp 7489 89
imp 7490 710
imp 7485 7491
= 1721 17
imp 7493 89
all 7494
imp 7495 89
imp 108 7240
imp 7496 7497
all 7498
spec 125 17 1948
spec 7499 7188 7500
spec 7492 5 7501
+ 17 446
= 7503 7188
spec 7479 446 1948
+ 1 112
= 113 7506
spec 15 17 1948
spec 7507 446 7508
mp 7504 7505 7509
intro 7510
mp 7481 7502 7511
mp 7477 7512 1948
mp 117 7473 7513
= 2236 2152
imp 7515 89
all 7516
imp 7517 89
+ 2157 590
= 17 7519
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7518 7524
imp 7525 89
imp 6515 277
imp 2147 7527
all 7528
all 7529
imp 7530 89
imp 7526 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
spec 7537 1 1948
imp 807 7375
imp 948 7541
all 7542
all 7543
imp 7544 89
imp 7361 7545
imp 7546 89
spec 7343 17 1948
mp 7361 1948 1948
= 446 6416
imp 7550 89
all 7551
imp 7552 89
imp 7553 89
imp 6414 7554
imp 7555 89
= 127 6416
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 6414 7561
imp 7562 89
imp 7556 7563
imp 5601 7564
= 446 767
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 764 7570
imp 7571 89
imp 7446 7572
imp 2147 7573
all 7574
spec 7575 5 1948
spec 7565 1 7576
mp 948 7577 1948
* 380 798
s 7579
= 7 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 5
= 1036 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
imp 7593 7556
imp 5601 7594
imp 6515 7446
imp 2147 7596
all 7597
spec 7598 5 1948
spec 7595 1 7599
mp 948 7600 1948
mp 807 7601 1948
mp 7368 7578 7602
intro 7603
intro 7604
gen 7605
gen 7606
mp 7544 7549 7607
intro 7608
mp 7547 7548 7609
intro 7610
mp 7345 7540 7611
intro 7612
intro 7613
mp 7379 1948 1948
intro 7615
intro 7616
mp 7381 1948 7617
intro 7618
dne 7619
mp 7379 7614 7620
intro 7621
intro 7549
intro 7623
mp 7381 1948 7624
intro 7625
dne 7626
mp 7361 7622 7627
intro 7628
mp 7382 7629 1948
mp 7539 1948 7630
intro 7631
gen 7632
mp 7384 7514 7633
intro 7634
dne 7635
mp 7348 1948 7636
intro 7637
gen 7638
mp 7236 7323 7639
intro 7640
dne 7641
intro 7642
mp 7193 1948 1948
intro 7644
intro 7645
mp 7195 1948 7646
intro 7647
dne 7648
mp 7193 7643 7649
intro 7650
mp 7187 1948 1948
intro 7652
intro 7653
mp 7195 1948 7654
intro 7655
dne 7656
mp 7187 7651 7657
intro 7658
mp 7196 1948 1948
intro 7660
intro 7661
mp 7198 1948 7662
intro 7663
dne 7664
mp 7196 7659 7665
intro 7666
mp 326 1948 1948
intro 7668
intro 7669
mp 7198 1948 7670
intro 7671
dne 7672
mp 326 7667 7673
intro 7674
mp 7199 7675 1948
mp 7230 1948 7676
intro 7677
gen 7678
mp 7201 7217 7679
intro 7680
dne 7681
gen 7682
gen 7683
gen 7684
gen 7685
mp 791 7184 7686
intro 7687
= 169 127
imp 7689 89
all 7690
imp 7691 89
imp 774 7375
imp 7692 7693
all 7694
all 7695
imp 7696 89
all 7697
imp 7698 89
imp 361 7699
all 7700
= 25 17
imp 7702 89
all 7703
imp 7704 89
spec 7700 5 1948
spec 92 5 1948
mp 7705 7706 7707
intro 7708
= 169 636
imp 7710 89
all 7711
imp 7712 89
imp 7713 7693
all 7714
all 7715
imp 7716 89
all 7717
imp 7718 89
imp 501 7719
imp 7700 7720
all 7721
= 2 17
imp 7723 89
all 7724
imp 7725 89
imp 262 726
all 7727
all 7728
imp 7729 89
all 7730
imp 7731 89
imp 7726 7732
ind 7700
= 0 270
imp 7735 89
all 7736
imp 7737 89
imp 7738 89
imp 268 7739
imp 7740 89
imp 6135 7741
imp 262 7742
all 7743
all 7744
spec 7730 0 1948
= 169 17
imp 7747 89
all 7748
imp 7749 89
spec 181 5 1948
= 740 0
imp 7752 89
all 7753
imp 7754 89
imp 97 5609
imp 7755 7756
spec 5618 0 5619
spec 7757 5 7758
mp 262 7759 1948
spec 97 5 1948
mp 7726 7760 7761
mp 7750 7751 7762
intro 7763
dne 7764
intro 7765
intro 7766
gen 7767
gen 7768
mp 7745 7746 7769
intro 7770
intro 7771
mp 7733 7734 7772
mp 361 1948 1948
= 169 638
imp 7775 89
all 7776
imp 7777 89
imp 807 613
imp 7778 7779
all 7780
all 7781
imp 7782 89
all 7783
imp 7784 89
imp 6423 89
all 7786
imp 774 89
all 7788
imp 7789 89
= 798 270
imp 7791 89
all 7792
imp 7793 89
imp 7794 89
imp 268 7795
imp 7796 89
imp 7797 89
all 7798
imp 7799 89
all 7800
spec 417 446 1948
spec 7801 127 7802
spec 7790 5 7803
imp 6492 7453
imp 852 7805
all 7806
all 7807
imp 7808 89
all 7809
imp 7810 89
* 636 446
s 7812
= 169 7813
imp 7814 89
all 7815
imp 7816 89
* 1 7813
+ 7818 17
= 5 7819
imp 7820 89
all 7821
imp 7822 89
imp 7823 89
imp 7817 7824
imp 7825 89
imp 7572 7453
imp 758 7827
all 7828
all 7829
imp 7830 89
imp 7826 7831
imp 7832 89
imp 7833 89
all 7834
= 313 446
imp 7836 89
all 7837
imp 7838 89
= 59 590
imp 7840 89
all 7841
imp 7842 89
imp 3588 7843
imp 326 7844
all 7845
* 638 590
s 7847
= 169 7848
imp 7849 89
all 7850
imp 7851 89
* 1 7848
+ 7853 17
= 5 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7852 7859
imp 7860 89
= 590 800
imp 7862 89
all 7863
imp 7864 89
imp 7865 89
imp 797 7866
imp 7867 89
= 112 800
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
imp 797 7873
imp 7874 89
imp 7868 7875
imp 948 7876
all 7877
all 7878
imp 7879 89
imp 7861 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
imp 3588 7885
imp 7846 7886
imp 7839 7887
= 313 590
imp 7889 89
all 7890
imp 7891 89
= 59 597
imp 7893 89
all 7894
imp 7895 89
imp 361 7896
imp 326 7897
all 7898
= 5 7011
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7010 7904
imp 7905 89
= 597 6485
imp 7907 89
all 7908
imp 7909 89
imp 7910 89
imp 6483 7911
imp 7912 89
= 112 6485
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
imp 6483 7918
imp 7919 89
imp 7913 7920
imp 589 7921
all 7922
all 7923
imp 7924 89
imp 7906 7925
imp 7926 89
imp 7927 89
all 7928
imp 7929 89
imp 7391 7930
imp 7899 7931
imp 7892 7932
all 7933
= 765 599
imp 7935 89
all 7936
imp 7937 89
imp 7938 89
imp 596 7939
imp 7940 89
imp 7941 613
imp 589 7942
all 7943
all 7944
imp 7945 89
imp 585 7946
imp 7947 89
imp 7948 89
all 7949
imp 7950 89
imp 361 7951
imp 578 7952
imp 571 7953
all 7954
all 7955
spec 629 5 1948
spec 7956 112 7957
spec 7934 17 7958
spec 7888 1 7959
mp 441 7960 1948
= 8 597
imp 7962 89
all 7963
imp 7964 89
imp 7965 7843
imp 326 7966
spec 7967 1 1948
mp 326 7968 1948
= 25 446
imp 7970 89
all 7971
imp 7972 89
imp 7240 108
imp 7973 7974
spec 125 1 1948
spec 124 112 7976
spec 7975 446 7977
mp 445 7978 1948
mp 2245 7979 1948
mp 7391 7969 7980
intro 7981
intro 7982
gen 7983
mp 453 7961 7984
= 2519 127
imp 7986 89
all 7987
imp 7988 89
imp 5605 108
imp 6632 7990
spec 124 590 7976
spec 7991 112 7992
* 636 597
s 7994
= 7 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 5
= 765 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
= 8 765
imp 8009 89
all 8010
imp 8011 89
imp 8008 8012
= 8 798
imp 8014 89
all 8015
imp 8016 89
imp 807 8017
all 8018
= 8 1036
imp 8020 89
all 8021
imp 8022 89
imp 6999 8023
all 8024
all 8025
spec 634 590 1948
spec 8026 446 8027
spec 8019 17 8028
spec 8013 1 8029
mp 6423 8030 1948
mp 7965 7993 8031
mp 7989 8032 1948
mp 445 7985 8033
imp 6515 7875
imp 4999 8035
all 8036
all 8037
imp 8038 89
all 8039
imp 8040 89
spec 8039 1 1948
= 5 446
imp 8043 89
= 740 597
imp 8045 89
all 8046
imp 8047 89
= 590 7112
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 7111 8053
imp 8054 89
= 127 7112
imp 8056 89
all 8057
imp 8058 89
imp 8059 89
imp 7111 8060
imp 8061 89
imp 8055 8062
imp 8048 8063
= 446 6485
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
imp 6483 8069
imp 8070 89
imp 7913 8071
imp 1116 8072
all 8073
spec 8074 5 1948
spec 8064 1 8075
mp 758 8076 1948
* 380 1036
s 8078
= 7 8079
imp 8080 89
all 8081
imp 8082 89
* 1 8079
+ 8084 5
= 1179 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
imp 8083 8090
imp 8091 89
imp 8092 8055
imp 8048 8093
imp 6539 7913
imp 1116 8095
all 8096
spec 8097 5 1948
spec 8094 1 8098
mp 758 8099 1948
mp 6492 8100 1948
mp 7572 8077 8101
intro 8102
spec 6635 446 6636
spec 6642 446 6643
mp 852 8105 1948
mp 4486 8104 8106
mp 8044 8107 1948
mp 758 8103 8108
mp 7453 1948 8109
intro 8110
* 6 765
s 8112
= 169 8113
imp 8114 89
all 8115
imp 8116 89
* 1 8113
+ 8118 17
= 127 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 8117 8124
imp 8125 89
subst 5346 5 446 1948 5348
* 848 798
s 8128
= 7 8129
imp 8130 89
all 8131
imp 8132 89
* 1 8129
+ 8134 5
= 1036 8135
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
imp 8133 8140
imp 8141 89
* 1022 765
s 8143
= 7 8144
imp 8145 89
all 8146
imp 8147 89
* 1 8144
+ 8149 5
= 127 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8148 8155
imp 8156 89
= 637 8129
imp 8158 89
all 8159
imp 8160 89
+ 8134 127
= 1036 8162
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
imp 8161 8167
imp 8168 89
* 1022 1036
s 8170
= 1046 8171
imp 8172 89
all 8173
imp 8174 89
* 1 8171
+ 8176 446
= 1179 8177
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 8175 8182
imp 8183 89
= 7 8171
imp 8185 89
all 8186
imp 8187 89
+ 8176 5
= 1179 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8188 8194
imp 8195 89
imp 8196 3665
imp 8184 8197
* 1222 1179
s 8199
= 169 8200
imp 8201 89
all 8202
imp 8203 89
* 1 8200
+ 8205 17
= 1084 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8204 8211
imp 8212 89
= 7 8200
imp 8214 89
all 8215
imp 8216 89
+ 8205 5
= 1084 8218
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
imp 8217 8223
imp 8224 89
imp 8225 104
imp 8213 8226
all 8227
* 380 1084
s 8229
= 169 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 17
= 1047 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 7 8230
imp 8244 89
all 8245
imp 8246 89
+ 8235 5
= 1047 8248
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
imp 8247 8253
imp 8254 89
imp 8255 104
imp 8243 8256
all 8257
all 8258
= 1076 540
imp 8260 89
all 8261
imp 8262 89
imp 8263 89
imp 538 8264
imp 8265 89
= 1076 692
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
imp 691 8271
imp 8272 89
imp 8273 104
imp 8266 8274
all 8275
all 8276
all 8277
spec 705 798 1948
spec 8278 765 8279
spec 8259 446 8280
spec 8228 112 8281
spec 8198 1 8282
mp 8169 8283 1948
mp 8142 8284 1948
subst 8157 112 1 8285 1948
intro 8286
* 6 1036
s 8288
= 169 8289
imp 8290 89
all 8291
imp 8292 89
* 1 8289
+ 8294 17
= 1179 8295
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 8293 8300
imp 8301 89
subst 4683 446 5 8127 4744
subst 8302 5 446 8303 1948
mp 8142 8287 8304
subst 8126 446 5 8127 8305
mp 7453 1948 8306
intro 8307
mp 8044 8111 8308
intro 8309
dne 8310
intro 8311
intro 8312
gen 8313
gen 8314
mp 7808 8042 8315
intro 8316
intro 8317
mp 7830 1948 1948
intro 8319
intro 8320
mp 7832 1948 8321
intro 8322
dne 8323
mp 7830 8318 8324
intro 8325
mp 7826 1948 1948
intro 8327
intro 8328
mp 7832 1948 8329
intro 8330
dne 8331
mp 7826 8326 8332
intro 8333
mp 7833 8334 1948
mp 8041 1948 8335
intro 8336
gen 8337
mp 7835 8034 8338
intro 8339
dne 8340
mp 7811 1948 8341
intro 8342
gen 8343
mp 7787 7804 8344
intro 8345
dne 8346
mp 7785 1948 8347
intro 8348
gen 8349
mp 7698 7774 8350
intro 8351
dne 8352
intro 8353
= 25 168
imp 8355 89
all 8356
imp 8357 89
imp 186 108
imp 8358 8359
spec 124 193 7976
spec 8360 17 8361
spec 102 1 1948
mp 102 8362 8363
mp 501 8364 1948
mp 361 8354 8365
intro 8366
intro 8367
gen 8368
mp 7722 7773 8369
mp 7701 7709 8370
intro 8371
intro 8372
intro 8373
gen 8374
gen 8375
gen 8376
gen 8377
mp 739 7688 8378
intro 8379
+ 548 5
= 8381 446
imp 8382 89
all 8383
imp 8384 89
imp 8385 89
imp 691 8386
imp 8387 89
+ 548 17
= 8389 446
imp 8390 89
all 8391
imp 8392 89
imp 8393 89
imp 538 8394
imp 8395 89
= 740 7813
imp 8397 89
all 8398
imp 8399 89
* 7813 1
+ 8401 112
= 8402 590
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
imp 8400 8407
imp 8408 89
= 7 7813
imp 8410 89
all 8411
imp 8412 89
+ 8401 5
= 8414 590
imp 8415 89
all 8416
imp 8417 89
imp 8418 89
imp 8413 8419
imp 8420 89
imp 8421 1710
imp 8409 8422
* 7848 1
+ 8424 17
= 8425 597
imp 8426 89
all 8427
imp 8428 89
imp 8429 89
imp 7852 8430
imp 8431 89
= 7 7848
imp 8433 89
all 8434
imp 8435 89
+ 8424 5
= 8437 597
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8436 8442
imp 8443 89
imp 8444 104
imp 8432 8445
all 8446
= 662 765
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 661 8452
imp 8453 89
= 386 765
imp 8455 89
all 8456
imp 8457 89
imp 8458 89
imp 384 8459
imp 8460 89
imp 8461 104
imp 8454 8462
all 8463
all 8464
spec 681 127 1948
spec 8465 263 8466
spec 8447 5 8467
spec 8423 1 8468
+ 7818 5
= 590 8470
imp 8471 89
all 8472
imp 8473 89
imp 8474 89
imp 8413 8475
imp 8476 89
imp 8477 8421
* 592 1
+ 8479 5
= 8480 597
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
imp 596 8485
imp 8486 89
imp 606 8487
all 8488
= 765 270
imp 8490 89
all 8491
imp 8492 89
imp 8493 89
imp 268 8494
imp 8495 89
= 400 765
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 268 8501
imp 8502 89
imp 8496 8503
all 8504
all 8505
spec 686 127 1948
spec 8506 112 8507
spec 8489 17 8508
spec 8478 5 8509
mp 547 8510 1948
mp 8396 8469 8511
spec 8478 1 8509
mp 699 8513 1948
mp 8388 8512 8514
intro 8515
intro 8516
gen 8517
gen 8518
gen 8519
gen 8520
gen 8521
mp 706 8380 8522
intro 8523
mp 268 1948 1948
intro 8525
intro 8526
mp 276 1948 8527
intro 8528
dne 8529
mp 268 1948 8530
mp 274 1948 1948
intro 8532
intro 8533
mp 276 1948 8534
intro 8535
dne 8536
spec 8391 1 1948
* 506 5
+ 8539 17
= 8540 1
subst 4748 127 270 1948 4888
= 8540 42
= 548 539
spec 66 264 1948
spec 8544 1 8545
refl 400
law 8547
subst 8543 399 269 8546 8548
subst 8541 270 127 8542 8549
mp 401 8538 8550
intro 8551
mp 8393 1948 8552
intro 8553
gen 8554
mp 273 8537 8555
intro 8556
dne 8557
mp 404 8531 8558
intro 8559
intro 8560
gen 8561
gen 8562
gen 8563
gen 8564
mp 687 8524 8565
intro 8566
imp 648 89
all 8568
+ 643 17
= 644 8570
= 4863 7506
imp 8572 3597
spec 4872 17 4873
spec 8573 643 8574
+ 5230 127
= 8576 1
+ 5218 112
+ 5230 112
= 8578 8579
imp 361 1710
imp 121 8581
spec 214 5 1948
spec 8582 1 8583
= 740 638
imp 8585 89
all 8586
imp 8587 89
= 637 848
imp 8589 89
all 8590
imp 8591 89
+ 952 112
= 8593 590
+ 5218 127
= 8595 590
imp 8596 204
imp 8594 8597
imp 8592 8598
= 1046 1022
imp 8600 89
all 8601
imp 8602 89
+ 1120 127
= 8604 597
* 848 1
+ 8606 446
= 8607 597
imp 8608 204
imp 8605 8609
imp 8603 8610
all 8611
= 2236 1222
imp 8613 89
all 8614
imp 8615 89
+ 2151 446
= 8617 765
* 1022 1
+ 8619 17
= 8620 765
imp 8621 204
imp 8618 8622
imp 8616 8623
all 8624
all 8625
= 637 1187
imp 8627 89
all 8628
imp 8629 89
+ 1223 112
= 8631 798
* 1222 1
+ 8633 17
= 8634 798
imp 8635 204
imp 8632 8636
imp 8630 8637
all 8638
all 8639
all 8640
= 644 1036
= 647 1036
imp 8643 204
imp 8642 8644
imp 642 8645
all 8646
all 8647
all 8648
all 8649
spec 656 446 1948
spec 8650 127 8651
spec 8641 17 8652
spec 8626 112 8653
spec 8612 1 8654
spec 8599 5 8655
mp 8588 8656 1948
mp 648 8657 1948
mp 645 8658 1948
mp 108 8584 8659
= 1046 848
imp 8661 89
all 8662
imp 8663 89
= 8576 590
= 8578 590
imp 8666 361
imp 8665 8667
imp 8664 8668
= 2236 1022
imp 8670 89
all 8671
imp 8672 89
+ 1120 446
= 8674 597
+ 8606 127
= 8676 597
imp 8677 204
imp 8675 8678
imp 8673 8679
all 8680
= 1023 1222
imp 8682 89
all 8683
imp 8684 89
+ 2151 590
= 8686 765
imp 8687 8622
imp 8685 8688
all 8689
all 8690
spec 8641 112 8652
spec 8691 17 8692
spec 8681 5 8693
spec 8669 1 8694
mp 642 8695 1948
mp 645 8696 1948
mp 648 8697 1948
mp 204 8660 8698
subst 5346 5 1 8699 5348
subst 4444 1 5 8700 4518
refl 8570
law 8702
subst 8580 5 1 8701 8703
= 1 8593
refl 647
law 8706
subst 8705 647 446 1948 8707
subst 4732 647 8570 8704 8708
subst 8577 446 8570 8709 1948
mp 8571 8575 8710
mp 3596 1948 8711
intro 8712
gen 8713
mp 8569 1948 8714
intro 8715
dne 8716
mp 37 1948 8717
intro 8718
gen 8719
mp 665 1948 8720
intro 8721
dne 8722
intro 8723
mp 673 1948 1948
intro 8725
intro 8726
mp 675 1948 8727
intro 8728
dne 8729
mp 673 8724 8730
intro 8731
mp 384 1948 1948
intro 8733
intro 8734
mp 675 1948 8735
intro 8736
dne 8737
mp 384 8732 8738
intro 8739
mp 676 8740 1948
intro 8741
mp 666 1948 1948
intro 8743
intro 8744
mp 668 1948 8745
intro 8746
dne 8747
mp 666 8742 8748
intro 8749
mp 661 1948 1948
intro 8751
intro 8752
mp 668 1948 8753
intro 8754
dne 8755
mp 661 8750 8756
intro 8757
mp 669 8758 1948
intro 8759
intro 8760
gen 8761
gen 8762
gen 8763
gen 8764
mp 682 8567 8765
intro 8766
s 8576
+ 8768 1
= 8769 8576
imp 8770 89
all 8771
imp 8772 89
spec 181 644 1948
+ 8593 1
= 8775 8576
imp 8776 89
all 8777
imp 8778 89
= 8769 8593
imp 8780 89
all 8781
imp 8782 89
+ 5777 446
s 8784
+ 8785 1
* 848 17
+ 8787 127
= 8786 8788
imp 8789 89
all 8790
imp 8791 89
+ 8788 1
= 8793 5
imp 8794 89
all 8795
imp 8796 89
= 8786 5
imp 8798 89
all 8799
imp 8800 89
imp 8797 8801
imp 8792 8802
* 1022 127
+ 8804 590
s 8805
+ 8806 1
= 8807 17
imp 8808 89
all 8809
imp 8810 89
= 8807 5
imp 8812 89
all 8813
imp 8814 89
imp 108 8815
imp 8811 8816
all 8817
s 644
spec 125 8819 1948
spec 8818 647 8820
spec 8803 644 8821
+ 5230 638
+ 8823 1
= 8824 8593
imp 8825 89
all 8826
imp 8827 89
= 8769 8823
imp 8829 89
all 8830
imp 8831 89
+ 5777 848
= 8786 8833
imp 8834 89
all 8835
imp 8836 89
+ 8833 1
= 8838 5
imp 8839 89
all 8840
imp 8841 89
imp 8842 8801
imp 8837 8843
+ 643 636
spec 8818 8845 8820
spec 8844 647 8846
+ 5230 636
+ 8848 1
= 8849 8823
imp 8850 89
all 8851
imp 8852 89
= 8769 8848
imp 8854 89
all 8855
imp 8856 89
+ 5777 638
= 8786 8858
imp 8859 89
all 8860
imp 8861 89
+ 8858 1
= 8863 5
imp 8864 89
all 8865
imp 8866 89
imp 8867 8801
imp 8862 8868
+ 643 380
spec 8818 8870 8820
spec 8869 8845 8871
= 8819 8870
= 8768 1
imp 8874 8801
spec 110 8819 1948
spec 8875 8870 8876
= 1 8848
addS 643 112
law 8879
refl 8870
law 8881
subst 8878 8870 8819 8880 8882
mp 8873 8877 8883
mp 8857 8872 8884
+ 5230 1
= 8886 5230
imp 8887 89
all 8888
imp 8889 89
+ 5777 1
= 8891 5777
imp 8892 89
all 8893
imp 8894 89
+ 5777 5
= 8863 8896
imp 8897 89
all 8898
imp 8899 89
imp 3583 8900
imp 8895 8901
+ 8804 1
= 8903 8804
imp 8904 89
all 8905
imp 8906 89
+ 8804 17
+ 8908 1
+ 8804 5
= 8909 8910
imp 8911 89
all 8912
imp 8913 89
imp 108 8914
imp 8907 8915
all 8916
+ 6814 1
= 8918 112
imp 8919 89
all 8920
imp 8921 89
+ 6814 17
+ 8923 1
= 8924 135
imp 8925 89
all 8926
imp 8927 89
imp 108 8928
imp 8922 8929
all 8930
all 8931
spec 144 643 1948
spec 8932 643 8933
spec 8917 380 8934
spec 8902 636 8935
spec 92 643 1948
mp 8890 8936 8937
mp 642 8938 1948
mp 8853 8885 8939
mp 8832 8847 8940
+ 952 1
= 8942 8593
imp 8943 89
all 8944
imp 8945 89
= 8824 952
imp 8947 89
all 8948
imp 8949 89
= 8838 8787
imp 8951 89
all 8952
imp 8953 89
+ 8787 1
= 8955 5
imp 8956 89
all 8957
imp 8958 89
imp 8959 8842
imp 8954 8960
+ 8804 1022
+ 8962 1
= 8963 17
imp 8964 89
all 8965
imp 8966 89
= 8963 5
imp 8968 89
all 8969
imp 8970 89
imp 108 8971
imp 8967 8972
all 8973
spec 125 8845 1948
spec 8974 646 8975
spec 8961 647 8976
* 638 168
+ 8978 1
= 8979 952
imp 8980 89
all 8981
imp 8982 89
= 8824 8978
imp 8984 89
all 8985
imp 8986 89
* 848 380
= 8838 8988
imp 8989 89
all 8990
imp 8991 89
+ 8988 1
= 8993 5
imp 8994 89
all 8995
imp 8996 89
imp 8997 8842
imp 8992 8998
* 636 6
spec 8974 9000 8975
spec 8999 646 9001
= 8845 9000
= 8823 1
imp 9004 8842
spec 110 8845 1948
spec 9005 9000 9006
= 1 8978
mulS 636 5
law 9009
refl 9000
law 9011
subst 9008 9000 8845 9010 9012
mp 9003 9007 9013
mp 8987 9002 9014
= 8993 1120
imp 9016 89
all 9017
imp 9018 89
imp 5609 9019
imp 5776 9020
= 1023 1022
imp 9022 89
all 9023
imp 9024 89
* 1022 17
+ 9026 1
= 9027 2151
imp 9028 89
all 9029
imp 9030 89
imp 108 9031
imp 9025 9032
all 9033
= 2388 112
imp 9035 89
all 9036
imp 9037 89
* 1222 17
+ 9039 1
= 9040 148
imp 9041 89
all 9042
imp 9043 89
imp 108 9044
imp 9038 9045
all 9046
all 9047
spec 157 636 1948
spec 9048 636 9049
spec 9034 6 9050
spec 9021 1 9051
mp 5772 9052 5811
mp 186 9053 1948
mp 8983 9015 9054
mp 8950 8977 9055
= 647 647
spec 8944 17 1948
mp 9057 9058 8707
intro 9059
mp 8946 9056 9060
mp 8828 8941 9061
mp 8783 8822 9062
= 647 644
= 8593 1
imp 9065 8797
spec 110 647 1948
spec 9066 644 9067
= 1 8576
refl 644
law 9070
subst 9069 644 446 1948 9071
subst 9065 446 644 9072 1948
mp 9064 9068 9073
mp 8779 9063 9074
mp 8773 8774 9075
intro 9076
imp 204 89
spec 236 1 1948
spec 235 5 9079
mp 9078 9080 1948
mp 186 9077 9081
intro 9082
dne 9083
intro 9084
intro 9085
intro 9086
gen 9087
gen 9088
gen 9089
gen 9090
gen 9091
gen 9092
mp 657 8767 9093
intro 9094
+ 5 269
= 9096 127
spec 7971 269 1948
* 5 506
+ 17 9099
= 9100 1
= 25 42
spec 15 5 1948
spec 9102 269 9103
subst 9101 270 127 8542 9104
mp 9097 9098 9105
intro 9106
mp 7973 1948 9107
intro 9108
gen 9109
mp 273 8537 9110
intro 9111
dne 9112
intro 9113
gen 9114
gen 9115
gen 9116
gen 9117
mp 635 9095 9118
intro 9119
= 7 127
imp 9121 89
all 9122
imp 9123 89
* 6 446
s 9125
* 9126 1
* 7813 17
s 9128
= 9127 9129
imp 9130 89
all 9131
imp 9132 89
imp 9124 9133
all 9134
imp 9135 89
all 9136
imp 204 450
imp 326 9138
all 9139
* 6 590
s 9141
* 9142 1
* 6410 17
s 9144
= 9143 9145
imp 9146 89
all 9147
imp 9148 89
imp 501 9149
all 9150
imp 9151 89
all 9152
imp 9153 89
imp 9140 9154
imp 441 9155
spec 520 17 1948
spec 9156 5 9157
mp 571 9158 1948
mp 578 9159 1948
+ 7818 112
= 5 9161
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 8400 9166
imp 9167 89
imp 774 7453
imp 758 9169
all 9170
all 9171
imp 9172 89
imp 9168 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
s 8539
* 505 446
+ 9180 17
* 9179 9181
+ 446 9182
= 9183 540
imp 9184 89
all 9185
imp 9186 89
imp 9187 89
imp 538 9188
imp 9189 89
* 7848 112
s 9191
* 7847 597
+ 9193 127
* 9192 9194
+ 597 9195
= 9196 599
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 596 9201
imp 9202 89
imp 606 9203
imp 589 9204
all 9205
all 9206
imp 9207 89
imp 9190 9208
imp 9209 89
s 399
* 263 127
+ 9212 5
* 9211 9213
+ 127 9214
spec 9176 9215 1948
= 25 505
imp 9217 89
all 9218
imp 9219 89
imp 121 6641
spec 175 5 1948
spec 9221 263 9222
= 128 505
imp 9224 89
all 9225
imp 9226 89
imp 7240 121
imp 2189 9228
= 128 17
imp 9230 89
all 9231
imp 9232 89
imp 108 710
imp 9233 9234
all 9235
spec 125 5 1948
spec 9236 112 9237
spec 9229 263 9238
mp 1455 9239 1948
+ 6309 1
= 9241 505
imp 9242 89
all 9243
imp 9244 89
= 128 6309
imp 9246 89
all 9247
imp 9248 89
* 51 446
= 1721 9250
imp 9251 89
all 9252
imp 9253 89
+ 9250 1
= 9255 5
imp 9256 89
all 9257
imp 9258 89
imp 9259 7240
imp 9254 9260
= 1030 17
imp 9262 89
all 9263
imp 9264 89
imp 108 7247
imp 9265 9266
all 9267
spec 125 112 1948
spec 9268 5905 9269
spec 9261 263 9270
= 112 5905
imp 3665 7240
spec 110 112 1948
spec 9273 5905 9274
= 1 6309
spec 56 112 1948
refl 5905
law 9278
subst 9276 5905 112 9277 9279
mp 9272 9275 9280
mp 9249 9271 9281
= 128 127
imp 9283 89
all 9284
imp 9285 89
= 9255 643
imp 9287 89
all 9288
imp 9289 89
imp 7240 9290
imp 5357 9291
= 313 638
imp 9293 89
all 9294
imp 9295 89
+ 5497 1
= 9297 952
imp 9298 89
all 9299
imp 9300 89
imp 108 9301
imp 9296 9302
all 9303
= 9297 148
imp 9305 89
all 9306
imp 9307 89
imp 108 9308
imp 571 9309
all 9310
all 9311
spec 157 51 1948
spec 9312 168 9313
spec 9304 112 9314
spec 9292 112 9315
mp 5353 9316 5366
spec 92 112 1948
mp 9286 9317 9318
mp 9245 9282 9319
mp 9227 9240 9320
mp 9220 9223 9321
mp 538 1948 9322
* 1 9213
+ 9324 127
* 9325 264
+ 9326 5
= 9215 9327
spec 9185 9325 1948
s 548
* 9330 9181
+ 446 9331
* 1 9181
+ 9333 446
* 9334 506
+ 9335 17
= 9332 9336
s 8401
* 7812 590
+ 9339 5
* 9338 9340
+ 590 9341
* 1 9340
+ 9343 590
* 9344 7813
+ 9345 5
= 9342 9346
all 9347
s 8424
* 7847 17
+ 9350 5
* 9349 9351
+ 17 9352
* 1 9351
+ 9354 17
* 9355 7848
+ 9356 5
= 9353 9357
all 9358
all 9359
spec 533 263 1948
spec 9360 127 9361
spec 9348 5 9362
spec 9337 1 9363
mp 9328 9329 9364
intro 9365
mp 9187 9323 9366
intro 9367
mp 9190 1948 9368
= 8479 9195
imp 9370 89
all 9371
imp 9372 89
* 6974 1
= 9374 5
imp 9375 89
all 9376
imp 9377 89
+ 765 5
= 9379 7011
imp 9380 89
all 9381
imp 9382 89
imp 9383 89
imp 7010 9384
imp 9385 89
imp 9378 9386
imp 7018 9387
+ 9339 112
* 9129 9389
= 169 7020
imp 9391 89
all 9392
imp 9393 89
+ 7025 17
= 798 9395
imp 9396 89
all 9397
imp 9398 89
imp 9399 89
imp 9394 9400
imp 9401 89
* 7020 1
= 9403 5
imp 9404 89
all 9405
imp 9406 89
+ 798 5
= 9408 9395
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 9394 9413
imp 9414 89
imp 9407 9415
imp 9402 9416
all 9417
= 169 7580
imp 9419 89
all 9420
imp 9421 89
+ 7585 17
= 1036 9423
imp 9424 89
all 9425
imp 9426 89
imp 9427 89
imp 9422 9428
imp 9429 89
* 7580 1
= 9431 5
imp 9432 89
all 9433
imp 9434 89
+ 1036 5
= 9436 9423
imp 9437 89
all 9438
imp 9439 89
imp 9440 89
imp 9422 9441
imp 9442 89
imp 9435 9443
imp 9430 9444
all 9445
all 9446
= 1179 540
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 538 9452
imp 9453 89
+ 1179 5
= 9455 540
imp 9456 89
all 9457
imp 9458 89
imp 9459 89
imp 538 9460
imp 9461 89
imp 552 9462
imp 9454 9463
all 9464
all 9465
all 9466
spec 566 590 1948
spec 9467 446 9468
spec 9447 5 9469
spec 9418 1 9470
spec 9388 9390 9471
mp 606 9472 1948
= 8479 9192
imp 9474 89
all 9475
imp 9476 89
* 848 597
s 9478
* 9479 127
s 9480
= 9374 9481
imp 9482 89
all 9483
imp 9484 89
* 9481 5
= 9374 9486
imp 9487 89
all 9488
imp 9489 89
imp 9485 9490
= 9403 17
imp 9492 89
all 9493
imp 9494 89
= 9403 69
imp 9496 89
all 9497
imp 9498 89
imp 9495 9499
all 9500
spec 346 9126 1948
spec 9501 9129 9502
spec 9491 9389 9503
= 7 590
imp 9505 89
all 9506
imp 9507 89
* 6 597
s 9509
* 9510 1
= 9511 9481
imp 9512 89
all 9513
imp 9514 89
imp 9508 9515
spec 9516 5 1948
mp 589 9517 1948
mp 9477 9504 9518
mp 9373 9473 9519
intro 9520
intro 9521
gen 9522
gen 9523
mp 9207 9369 9524
intro 9525
mp 9210 9216 9526
intro 9527
mp 9178 1948 9528
intro 9529
gen 9530
mp 9137 9160 9531
intro 9532
dne 9533
intro 9534
intro 9535
intro 9536
gen 9537
gen 9538
gen 9539
gen 9540
mp 630 9120 9541
intro 9542
mp 538 1948 1948
intro 9544
intro 9545
mp 546 1948 9546
intro 9547
dne 9548
mp 538 1948 9549
mp 544 1948 1948
intro 9551
intro 9552
mp 546 1948 9553
intro 9554
dne 9555
+ 590 17
= 9557 9161
imp 9558 89
all 9559
imp 9560 89
= 8401 17
imp 9562 89
all 9563
+ 7853 127
= 1591 9565
imp 9566 89
all 9567
imp 9568 89
* 8 7813
+ 9570 112
= 9557 9571
spec 9567 8 1948
* 18 7848
+ 9574 127
= 7506 9575
* 5 7813
+ 9577 112
subst 4569 590 9578 1948 4678
* 17 7848
+ 9580 127
+ 9581 1
= 9582 9575
* 7848 5
= 1 9584
refl 8401
law 9586
subst 9585 8401 17 1948 9587
subst 5232 17 8401 9588 5240
+ 9581 9584
= 9590 1
* 127 446
* 1 9592
* 5 9592
+ 3690 112
+ 9594 9595
+ 5 9596
+ 4680 9597
+ 9593 9598
+ 1 9599
= 1 9575
= 9575 1
+ 9594 3690
+ 5 9603
+ 4680 9604
+ 9593 9605
+ 1 9606
+ 9607 112
* 446 590
* 5 9609
* 17 9609
+ 9611 3692
+ 17 9612
+ 4369 9613
+ 9610 9614
+ 5 9615
+ 9616 127
= 9617 1
+ 9606 112
+ 1 9619
+ 9615 127
+ 5 9621
= 9622 8
= 9621 1
+ 9605 112
+ 9593 9625
+ 9614 127
+ 9610 9627
+ 9610 1
= 9628 9629
= 9627 1
+ 9604 112
+ 4680 9632
+ 9613 127
+ 4369 9634
+ 4369 1
= 9635 9636
= 9634 1
+ 9603 112
+ 5 9639
+ 9612 127
+ 17 9641
= 9642 25
+ 9612 1
+ 3692 1
+ 9611 9645
= 9644 9646
* 590 597
* 112 9648
+ 9649 5
+ 9650 1
+ 9649 8
= 9651 9652
all 9653
spec 23 9594 1948
spec 9654 3690 9655
spec 9647 112 9656
refl 9640
law 9658
subst 9643 9639 9596 9657 9659
+ 9613 1
+ 17 9644
= 9661 9662
+ 112 8
= 159 9664
all 9665
spec 23 5 1948
spec 9666 9603 9667
spec 9663 112 9668
subst 9638 9640 9597 9660 9669
refl 9633
law 9671
subst 9637 9632 9597 9670 9672
+ 9614 1
+ 4369 9661
= 9674 9675
+ 4371 5
+ 9677 1
+ 4371 8
= 9678 9679
all 9680
spec 23 4680 1948
spec 9681 9604 9682
spec 9676 112 9683
subst 9631 9633 9598 9673 9684
refl 9626
law 9686
subst 9630 9625 9598 9685 9687
+ 9615 1
+ 9610 9674
= 9689 9690
* 17 9648
+ 9692 5
+ 9693 1
+ 9692 8
= 9694 9695
all 9696
spec 23 9593 1948
spec 9697 9605 9698
spec 9691 112 9699
subst 9624 9626 9599 9688 9700
refl 9620
law 9702
subst 9623 9619 9599 9701 9703
+ 9616 1
+ 5 9689
= 9705 9706
spec 23 1 1948
spec 22 9606 9708
spec 9707 112 9709
subst 9618 9620 9600 9704 9710
= 9575 4863
= 9574 1
+ 9592 446
+ 51 9714
* 13 9715
+ 5 17
+ 9609 590
+ 51 9718
* 9717 9719
= 9720 1
+ 9593 4680
+ 1 9722
+ 9723 9604
+ 9610 4369
+ 5 9725
+ 9726 9613
= 9727 1
+ 9722 9604
+ 1 9729
+ 9725 9613
+ 5 9731
= 9732 8
+ 9725 1
+ 9610 9636
= 9734 9735
spec 9697 4680 9698
spec 9736 9604 9737
refl 9730
law 9739
subst 9733 9729 9606 9738 9740
+ 9726 1
+ 5 9734
= 9742 9743
spec 22 9722 9708
spec 9744 9604 9745
subst 9728 9730 9607 9741 9746
* 1 9715
* 5 9715
+ 9748 9749
* 5 9719
* 17 9719
+ 9751 9752
= 9753 1
+ 9723 9749
+ 9726 9752
= 9756 9742
= 9752 1
* 5 51
* 5 9714
+ 9759 9760
* 17 51
* 17 9718
+ 9762 9763
= 9764 1
+ 5 9760
+ 17 9763
= 9767 25
+ 9609 1
* 17 9769
+ 9611 70
= 9770 9771
* 112 8
+ 148 335
= 9773 9774
all 9775
spec 74 5 1948
spec 9776 9592 9777
spec 9772 446 9778
refl 9766
law 9780
subst 9768 9760 9603 9779 9781
+ 1 9763
= 9764 9783
spec 53 5 1948
refl 9761
law 9786
subst 9784 9759 5 9785 9787
subst 9765 9766 9604 9782 9788
* 17 313
+ 9762 70
= 9790 9791
spec 9776 51 9777
spec 9792 9714 9793
subst 9758 9761 9604 9789 9794
refl 9755
law 9796
subst 9757 9749 9604 9795 9797
+ 1 9752
= 9753 9799
= 9751 1
* 1 9714
+ 52 9802
* 5 9718
+ 9759 9804
= 9805 1
+ 1 9802
+ 5 9804
= 9808 8
* 5 9769
+ 9610 59
= 9810 9811
spec 74 1 1948
spec 73 9592 9813
spec 9812 446 9814
refl 9807
law 9816
subst 9809 9802 9722 9815 9817
+ 1 9804
= 9805 9819
spec 53 1 1948
refl 9803
law 9822
subst 9820 52 1 9821 9823
subst 9806 9807 9723 9818 9824
* 5 313
+ 9759 59
= 9826 9827
spec 73 51 9813
spec 9828 9714 9829
subst 9801 9803 9723 9825 9830
refl 9750
law 9832
subst 9800 9748 9723 9831 9833
subst 9754 9755 9724 9798 9834
* 9717 1
+ 59 70
= 9836 9837
spec 80 1 1948
spec 79 5 9839
spec 9838 9715 9840
subst 9721 9750 9724 9835 9841
subst 9721 9724 9607 9747 9842
* 13 7813
* 9717 7848
= 9845 9836
= 7848 1
+ 9714 51
+ 9718 51
= 9849 1
+ 51 446
+ 9592 9851
+ 9609 313
+ 51 9769
= 9853 9854
+ 9648 8
+ 9648 1
+ 5 9857
= 9856 9858
all 9859
spec 34 9592 1948
spec 9860 51 9861
spec 9855 446 9862
+ 446 51
+ 9592 9864
+ 590 51
+ 9609 9866
= 9867 9769
spec 3066 51 3067
refl 9865
law 9870
subst 9868 9864 9851 9869 9871
+ 9718 1
+ 9609 1030
= 9873 9874
+ 9648 5
+ 9876 1
= 9877 9856
all 9878
spec 23 9592 1948
spec 9879 446 9880
spec 9875 51 9881
subst 9850 9865 9852 9872 9882
subst 9850 9852 9715 9863 9883
s 9714
= 1 9849
+ 9714 0
s 9887
+ 9718 0
s 9889
= 9890 193
add0 9714
law 9892
refl 9888
law 9894
subst 9891 9887 9714 9893 9895
addS 9714 0
law 9897
subst 9850 9888 9885 9896 9898
refl 9848
law 9900
subst 9886 9848 9885 9899 9901
= 7848 193
= 7847 1
+ 51 127
* 9905 446
* 9851 590
= 9907 1
+ 446 9592
spec 3066 9592 3067
+ 9250 9592
* 51 590
+ 9912 9609
+ 1 9609
= 9913 9914
spec 56 446 1948
refl 9911
law 9917
subst 9915 9250 446 9916 9918
* 9851 1
* 446 1
+ 55 9921
= 9920 9922
+ 51 5
* 9924 1
+ 55 59
= 9925 9926
all 9927
spec 80 51 1948
spec 9928 127 9929
spec 9923 446 9930
subst 9908 9911 9909 9919 9931
subst 9908 9909 9714 9910 9932
= 7847 3683
= 638 1
+ 127 51
= 1721 4868
spec 15 127 1948
spec 9937 51 9938
= 1 9864
= 9864 1
+ 127 0
s 9942
+ 446 0
s 9944
= 9945 193
add0 127
law 9947
refl 9943
law 9949
subst 9946 9942 127 9948 9950
addS 127 0
law 9952
subst 9941 9943 636 9951 9953
refl 9936
law 9955
subst 9940 9936 636 9954 9956
subst 9935 9936 9905 9939 9957
refl 7812
law 9959
subst 9934 636 9905 9958 9960
subst 9904 9906 9714 9933 9961
refl 7813
law 9963
subst 9903 7812 9714 9962 9964
subst 9847 9885 9848 9902 9965
subst 9847 9848 9715 9884 9966
refl 9844
law 9968
subst 9846 7813 9715 9967 9969
= 9574 7853
spec 9102 1 9103
refl 9570
law 9973
subst 9971 8 13 9972 9974
subst 9713 9844 9716 9970 9975
subst 9713 9716 9607 9843 9976
refl 9571
law 9978
subst 9712 9570 9607 9977 9979
subst 9602 9608 9600 9711 9980
subst 9601 9571 9600 9981 9979
+ 9597 9723
+ 3692 127
+ 9611 9984
+ 17 9985
+ 9986 9726
= 9987 1
+ 4680 9596
+ 9593 9989
+ 1 9990
+ 5 9991
+ 4369 9985
+ 9610 9993
+ 5 9994
+ 17 9995
= 9996 1
+ 5 9990
+ 1 9998
+ 17 9994
+ 5 10000
= 10001 8
= 10000 1
+ 5 9989
+ 9593 10004
+ 17 9993
+ 9610 10006
= 10007 9629
+ 17 9636
+ 4369 25
= 10009 10010
+ 5 113
= 9664 10012
all 10013
spec 34 5 1948
spec 10014 4680 10015
spec 10011 9596 10016
refl 10005
law 10018
subst 10008 10004 9598 10017 10019
+ 17 9629
+ 9610 25
= 10021 10022
spec 10014 9593 10015
spec 10023 9989 10024
subst 10003 10005 9599 10020 10025
refl 9999
law 10027
subst 10002 9998 9599 10026 10028
spec 10014 1 10015
spec 32 9990 10030
subst 9997 9999 9600 10029 10031
+ 9596 9723
+ 5 10033
+ 9985 9726
+ 17 10035
= 10036 25
= 10035 1
+ 4680 9595
+ 9593 10039
+ 1 10040
+ 9594 10041
+ 4369 9984
+ 9610 10043
+ 5 10044
+ 9611 10045
= 10046 1
+ 9594 10040
+ 1 10048
+ 9611 10044
+ 5 10050
= 10051 8
= 10050 1
+ 9594 10039
+ 9593 10054
+ 9611 10043
+ 9610 10056
= 10057 9629
+ 9611 9636
+ 9611 1
+ 4369 10060
= 10059 10061
+ 9649 1
+ 5 10063
= 9652 10064
all 10065
spec 34 9594 1948
spec 10066 4680 10067
spec 10062 9595 10068
refl 10055
law 10070
subst 10058 10054 9989 10069 10071
+ 9611 9629
+ 9610 10060
= 10073 10074
spec 10066 9593 10067
spec 10075 10039 10076
subst 10053 10055 9990 10072 10077
refl 10049
law 10079
subst 10052 10048 9990 10078 10080
+ 9611 8
+ 5 10060
= 10082 10083
spec 10066 1 10067
spec 10084 10040 10085
subst 10047 10049 9991 10081 10086
+ 9595 9723
+ 9594 10088
+ 9984 9726
+ 9611 10090
= 10091 10060
= 10090 1
+ 4680 112
+ 9593 10094
+ 1 10095
+ 3690 10096
+ 4369 127
+ 9610 10098
+ 5 10099
+ 3692 10100
= 10101 1
+ 3690 10095
+ 1 10103
+ 3692 10099
+ 5 10105
= 10106 8
= 10105 1
+ 3690 10094
+ 9593 10109
+ 3692 10098
+ 9610 10111
= 10112 9629
+ 3692 9636
+ 4369 9645
= 10114 10115
* 112 597
+ 10117 8
+ 10117 1
+ 5 10119
= 10118 10120
all 10121
spec 34 3690 1948
spec 10122 4680 10123
spec 10116 112 10124
refl 10110
law 10126
subst 10113 10109 10039 10125 10127
+ 3692 9629
+ 9610 9645
= 10129 10130
spec 10122 9593 10123
spec 10131 10094 10132
subst 10108 10110 10040 10128 10133
refl 10104
law 10135
subst 10107 10103 10040 10134 10136
+ 3692 8
+ 5 9645
= 10138 10139
spec 10122 1 10123
spec 10140 10095 10141
subst 10102 10104 10041 10137 10142
+ 112 9723
+ 3690 10144
+ 127 9726
+ 3692 10146
= 10147 9645
= 10146 1
+ 112 9722
+ 1 10150
+ 127 9725
+ 5 10152
= 10153 8
= 10152 1
+ 112 4680
+ 9593 10156
+ 127 4369
+ 9610 10158
= 10159 9629
= 128 4863
spec 15 112 1948
spec 10161 4680 10162
refl 10157
law 10164
subst 10160 10156 10094 10163 10165
+ 127 9629
+ 9610 128
= 10167 10168
+ 446 8
+ 5 1721
= 10170 10171
all 10172
spec 34 112 1948
spec 10173 9593 10174
spec 10169 4680 10175
subst 10155 10157 10095 10166 10176
refl 10151
law 10178
subst 10154 10150 10095 10177 10179
+ 127 8
+ 5 128
= 10181 10182
spec 10173 1 10174
spec 10183 9722 10184
subst 10149 10151 10096 10180 10185
refl 10145
law 10187
subst 10148 10144 10096 10186 10188
+ 9984 1
+ 3692 128
= 10190 10191
+ 10117 5
+ 10193 1
= 10194 10118
all 10195
spec 23 3690 1948
spec 10196 112 10197
spec 10192 9723 10198
subst 10093 10145 10097 10189 10199
subst 10093 10097 10041 10143 10200
refl 10089
law 10202
subst 10092 10088 10041 10201 10203
+ 9985 1
+ 9611 10190
= 10205 10206
spec 9654 9595 9655
spec 10207 9723 10208
subst 10038 10089 10042 10204 10209
subst 10038 10042 9991 10087 10210
refl 10034
law 10212
subst 10037 10033 9991 10211 10213
+ 9986 1
+ 17 10205
= 10215 10216
spec 9666 9596 9667
spec 10217 9723 10218
subst 9988 10034 9992 10214 10219
subst 9988 9992 9600 10032 10220
+ 9597 8401
+ 9986 9584
= 10223 10215
= 9584 1
* 9715 1
* 9719 5
= 10227 1
* 9714 1
+ 55 10229
* 9718 5
+ 244 10231
= 10232 1
+ 1 10229
+ 5 10231
= 10235 8
= 10231 1
* 9592 1
+ 10238 9921
* 9609 5
+ 10240 4377
= 10241 1
+ 9593 9921
+ 9610 4377
= 10244 9629
spec 3684 1 3685
refl 10243
law 10247
subst 10245 9921 4680 10246 10248
+ 1 4377
= 10241 10250
= 10240 1
* 127 4680
* 446 4369
= 10254 1
* 3397 446
* 3690 1
* 5 9921
= 10257 10258
spec 85 127 3394
spec 10259 446 10260
* 127 1
* 10262 446
* 3703 590
= 10264 3683
= 9921 4680
spec 66 127 1948
spec 10266 1 10267
refl 10263
law 10269
subst 10265 10262 3397 10268 10270
= 1 10264
* 3703 1
* 446 59
= 10273 10274
* 4377 1
* 590 59
= 10276 10277
all 10278
spec 86 127 1948
spec 10279 1 10280
spec 10275 446 10281
subst 10272 10263 10253 10282 10270
subst 10255 10263 10256 10271 10283
subst 10255 10256 9593 10261 10284
* 127 9921
* 446 4377
= 10287 9921
refl 10286
law 10289
subst 10288 9921 4680 10246 10290
* 9609 1
* 446 3657
= 10292 10293
spec 10279 446 10280
spec 10294 1 10295
subst 10252 10286 10253 10291 10296
subst 10252 10253 9593 10285 10297
refl 10239
law 10299
subst 10251 10238 9593 10298 10300
subst 10242 10243 9722 10249 10301
* 9718 1
+ 10292 3657
= 10303 10304
* 9876 1
* 9648 1
+ 10307 59
= 10306 10308
all 10309
spec 80 9592 1948
spec 10310 446 10311
spec 10305 1 10312
subst 10237 10239 9722 10302 10313
refl 10234
law 10315
subst 10236 10229 9722 10314 10316
+ 1 10231
= 10232 10318
spec 56 1 1948
refl 10230
law 10321
subst 10319 55 1 10320 10322
subst 10233 10234 9723 10317 10323
* 9719 1
+ 55 10303
= 10325 10326
spec 9928 9714 9929
spec 10327 1 10328
subst 10228 10230 9723 10324 10329
= 9584 64
subst 10331 7813 9715 9967 9587
subst 10225 10226 9723 10330 10332
refl 10222
law 10334
subst 10224 8401 9723 10333 10335
+ 1 9584
= 9590 10337
= 9581 1
= 9581 4863
= 9580 1
= 9580 70
refl 9577
law 10343
subst 10342 7813 9715 9967 10344
subst 10341 9749 9604 9795 10345
refl 9578
law 10347
subst 10340 9577 9604 10346 10348
subst 10339 9632 9597 9670 10349
+ 9578 8401
refl 10351
law 10352
subst 10338 9578 9597 10350 10353
subst 9591 10222 9983 10336 10354
subst 9591 9983 9600 10221 10355
subst 9591 9600 9571 9982 10356
subst 9583 8401 17 9589 10357
subst 9576 9578 590 9579 10358
mp 9572 9573 10359
intro 10360
mp 9569 1948 10361
intro 10362
gen 10363
mp 9564 1948 10364
intro 10365
dne 10366
mp 9561 1948 10367
intro 10368
gen 10369
mp 543 9556 10370
intro 10371
dne 10372
mp 557 9550 10373
intro 10374
intro 10375
intro 10376
gen 10377
gen 10378
gen 10379
gen 10380
gen 10381
mp 567 9543 10382
intro 10383
+ 4560 17
* 741 10385
+ 112 10386
= 10387 1
* 1 3675
* 112 112
* 17 10390
* 1 10391
+ 17 3675
+ 5 10393
+ 10392 10394
+ 10389 10395
+ 3387 10396
+ 64 10397
* 5 10385
+ 10399 112
* 10400 636
+ 10401 17
= 1 10402
= 10402 1
+ 10392 10393
+ 10389 10405
+ 3387 10406
+ 64 10407
+ 10408 5
* 17 127
* 5 10410
* 112 127
* 5 10412
* 127 127
* 112 10414
* 5 10415
+ 112 10412
+ 10416 10417
+ 10413 10418
+ 10411 10419
+ 3077 10420
+ 10421 17
= 10422 1
+ 10407 5
+ 64 10424
+ 10420 17
+ 3077 10426
+ 3077 1
= 10427 10428
= 10426 1
+ 10406 5
+ 3387 10431
+ 10419 17
+ 10411 10433
+ 10411 1
= 10434 10435
= 10433 1
+ 10405 5
+ 10389 10438
+ 10418 17
+ 10413 10440
+ 10413 1
= 10441 10442
= 10440 1
+ 10393 5
+ 10392 10445
+ 10417 17
+ 10416 10447
+ 10416 1
= 10448 10449
= 10447 1
+ 5 3675
+ 17 10452
+ 112 25
+ 17 113
= 10454 10455
all 10183
spec 34 17 1948
spec 10457 5 10458
spec 10456 3675 10459
+ 3675 5
+ 17 10461
+ 10412 17
+ 112 10463
= 10464 113
+ 10412 1
+ 1 10412
= 10466 10467
spec 15 3675 1948
spec 10468 5 10469
refl 10462
law 10471
subst 10465 10461 10452 10470 10472
+ 10417 1
+ 112 10466
= 10474 10475
+ 7311 1
= 10477 10181
all 10478
spec 23 17 1948
spec 10479 3675 10480
spec 10476 5 10481
subst 10451 10462 10453 10473 10482
subst 10451 10453 10394 10460 10483
refl 10446
law 10485
subst 10450 10445 10394 10484 10486
+ 10418 1
+ 10416 10474
= 10488 10489
* 446 446
* 127 10491
* 17 10492
+ 10493 5
+ 10494 1
+ 10493 8
= 10495 10496
all 10497
spec 23 10392 1948
spec 10498 10393 10499
spec 10490 5 10500
subst 10444 10446 10395 10487 10501
refl 10439
law 10503
subst 10443 10438 10395 10502 10504
+ 10419 1
+ 10413 10488
= 10506 10507
* 17 9592
+ 10509 5
+ 10510 1
+ 10509 8
= 10511 10512
all 10513
spec 23 10389 1948
spec 10514 10405 10515
spec 10508 5 10516
subst 10437 10439 10396 10505 10517
refl 10432
law 10519
subst 10436 10431 10396 10518 10520
+ 10420 1
+ 10411 10506
= 10522 10523
* 112 446
* 17 10525
+ 10526 5
+ 10527 1
+ 10526 8
= 10528 10529
all 10530
spec 23 3387 1948
spec 10531 10406 10532
spec 10524 5 10533
subst 10430 10432 10397 10521 10534
refl 10425
law 10536
subst 10429 10424 10397 10535 10537
+ 10421 1
+ 3077 10522
= 10539 10540
+ 10461 1
+ 3675 8
= 10542 10543
all 10544
spec 23 64 1948
spec 10545 10407 10546
spec 10541 5 10547
subst 10423 10425 10398 10538 10548
= 10402 42
= 10401 1
+ 10389 17
+ 64 10552
+ 51 112
* 10553 10554
+ 10413 112
+ 3077 10556
* 10557 9905
= 10558 1
+ 64 3387
+ 10560 10406
+ 3077 10411
+ 10562 1
+ 3077 10435
= 10563 10564
spec 10545 3387 10546
spec 10565 10406 10566
* 64 10554
* 10552 10554
+ 10568 10569
* 3077 9905
* 10556 9905
+ 10571 10572
= 10573 1
+ 10560 10569
+ 10562 10572
= 10576 10563
= 10572 1
+ 10389 10392
+ 10579 10393
+ 10413 10416
+ 10581 1
+ 10413 10449
= 10582 10583
spec 10514 10392 10515
spec 10584 10393 10585
* 10389 10554
* 17 10554
+ 10587 10588
* 10413 9905
* 112 9905
+ 10590 10591
= 10592 1
+ 10579 10588
+ 10581 10591
= 10595 10582
= 10591 1
+ 9762 3675
* 112 51
+ 10599 10412
= 10600 10467
spec 53 17 1948
refl 10598
law 10603
subst 10601 9762 17 10602 10604
* 112 313
+ 10599 335
= 10606 10607
* 127 8
* 127 5
+ 10610 10262
= 10609 10611
all 10612
spec 74 17 1948
spec 10613 51 10614
spec 10608 112 10615
subst 10597 10598 10393 10605 10616
refl 10594
law 10618
subst 10596 10588 10393 10617 10619
+ 1 10591
= 10592 10621
= 10590 1
* 10389 51
* 10389 112
+ 10624 10625
* 10413 51
* 10413 127
+ 10627 10628
= 10629 1
+ 10389 10625
+ 10413 10628
= 10632 10442
= 10628 1
* 3675 112
* 1 10635
* 10412 127
* 5 10637
= 10638 59
* 10412 1
* 112 10262
= 10640 10641
* 10610 1
* 127 59
= 10643 10644
all 10645
spec 86 17 1948
spec 10646 112 10647
spec 10642 112 10648
refl 10636
law 10650
subst 10639 10635 10391 10649 10651
* 10413 1
* 5 10640
= 10653 10654
spec 85 3675 3394
spec 10655 112 10656
subst 10634 10636 10392 10652 10657
refl 10631
law 10659
subst 10633 10625 10392 10658 10660
+ 1 10628
= 10629 10662
spec 53 10389 1948
refl 10626
law 10665
subst 10663 10624 10389 10664 10666
subst 10630 10631 10579 10661 10667
* 10413 313
+ 10627 10653
= 10669 10670
* 10509 8
* 10509 5
* 10509 1
+ 10673 10674
= 10672 10675
all 10676
spec 74 10389 1948
spec 10677 51 10678
spec 10671 112 10679
subst 10623 10626 10579 10668 10680
refl 10589
law 10682
subst 10622 10587 10579 10681 10683
subst 10593 10594 10580 10620 10684
* 10556 1
+ 10653 335
= 10686 10687
* 10510 1
+ 10674 59
= 10689 10690
all 10691
spec 80 10389 1948
spec 10692 17 10693
spec 10688 10554 10694
subst 10578 10589 10580 10685 10695
subst 10578 10580 10406 10586 10696
refl 10575
law 10698
subst 10577 10569 10406 10697 10699
+ 1 10572
= 10573 10701
= 10571 1
* 64 51
+ 10704 2333
* 3077 51
+ 10706 3078
= 10707 1
+ 64 2333
+ 3077 3078
= 10710 10428
refl 10709
law 10712
subst 10711 2333 3387 3396 10713
+ 1 3078
= 10707 10715
spec 53 64 1948
refl 10705
law 10718
subst 10716 10704 64 10717 10719
subst 10708 10709 10560 10714 10720
* 3077 313
+ 10706 3391
= 10722 10723
* 3675 8
* 3675 5
+ 10726 3739
= 10725 10727
all 10728
spec 74 64 1948
spec 10729 51 10730
spec 10724 112 10731
subst 10703 10705 10560 10721 10732
refl 10570
law 10734
subst 10702 10568 10560 10733 10735
subst 10574 10575 10561 10700 10736
* 10557 1
+ 3391 10686
= 10738 10739
* 10461 1
+ 3739 59
= 10741 10742
all 10743
spec 80 64 1948
spec 10744 10552 10745
spec 10740 10554 10746
subst 10559 10570 10561 10737 10747
subst 10559 10561 10408 10567 10748
* 10553 380
* 10557 636
= 10751 10738
= 636 1
+ 112 51
spec 10161 51 10162
= 1 9936
= 9936 1
+ 112 0
s 10758
= 9943 193
add0 112
law 10761
refl 10759
law 10763
subst 10760 10758 112 10762 10764
addS 112 0
law 10766
subst 10757 10759 380 10765 10767
refl 10754
law 10769
subst 10756 10754 380 10768 10770
subst 10753 10754 10554 10755 10771
refl 10750
law 10773
subst 10752 380 10554 10772 10774
* 1 636
= 10401 10776
= 10400 1
+ 64 10389
+ 10779 17
+ 3077 10413
+ 10781 1
+ 3077 10442
= 10782 10783
spec 10545 10389 10546
spec 10784 17 10785
= 10400 7506
= 10399 1
* 1 10452
* 5 25
+ 3077 59
= 10790 10791
spec 73 5 9813
spec 10792 3675 10793
= 10399 59
= 10385 1
= 10385 42
= 10262 3397
spec 66 112 1948
spec 10798 17 10799
refl 523
law 10801
subst 10797 430 3675 10800 10802
subst 10796 10461 10452 10470 10803
refl 526
law 10805
subst 10795 523 10452 10804 10806
subst 10788 10789 10779 10794 10807
refl 527
law 10809
subst 10787 526 10779 10808 10810
subst 10778 10780 10553 10786 10811
refl 528
law 10813
subst 10777 527 10553 10812 10814
subst 10551 10750 10555 10775 10815
subst 10551 10555 10408 10749 10816
refl 529
law 10818
subst 10550 528 10408 10817 10819
subst 10404 10409 10398 10549 10820
subst 10403 529 10398 10821 10819
+ 10392 10452
+ 10389 10823
+ 3387 10824
+ 64 10825
+ 17 10826
+ 17 10412
+ 10416 10828
+ 10413 10829
+ 10411 10830
+ 3077 10831
+ 112 10832
= 10833 1
+ 17 10825
+ 64 10835
+ 112 10831
+ 3077 10837
= 10838 10428
= 10837 1
+ 17 10824
+ 3387 10841
+ 112 10830
+ 10411 10843
= 10844 10435
= 10843 1
+ 17 10823
+ 10389 10847
+ 112 10829
+ 10413 10849
= 10850 10442
= 10849 1
+ 10392 10453
+ 112 10828
+ 10416 10854
= 10855 10449
refl 10853
law 10857
subst 10856 10453 10394 10460 10858
+ 112 10449
+ 10416 113
= 10860 10861
spec 10457 10392 10458
spec 10862 10452 10863
subst 10852 10853 10395 10859 10864
refl 10848
law 10866
subst 10851 10847 10395 10865 10867
+ 112 10442
+ 10413 113
= 10869 10870
spec 10457 10389 10458
spec 10871 10823 10872
subst 10846 10848 10396 10868 10873
refl 10842
law 10875
subst 10845 10841 10396 10874 10876
+ 112 10435
+ 10411 113
= 10878 10879
spec 10457 3387 10458
spec 10880 10824 10881
subst 10840 10842 10397 10877 10882
refl 10836
law 10884
subst 10839 10835 10397 10883 10885
+ 112 10428
+ 3077 113
= 10887 10888
spec 10457 64 10458
spec 10889 10825 10890
subst 10834 10836 10398 10886 10891
= 10387 113
= 10386 1
+ 1 3707
+ 51 10895
* 10896 10452
* 5 127
+ 5 10898
+ 51 10899
* 10900 10828
= 10901 1
+ 3387 10579
+ 64 10903
+ 10452 10904
+ 10411 10581
+ 3077 10906
+ 10828 10907
= 10908 1
+ 10392 3675
+ 10389 10910
+ 3387 10911
+ 64 10912
+ 5 10913
+ 10416 10412
+ 10413 10915
+ 10411 10916
+ 3077 10917
+ 17 10918
= 10919 1
+ 5 10912
+ 64 10921
+ 17 10917
+ 3077 10923
= 10924 10428
= 10923 1
+ 5 10911
+ 3387 10927
+ 17 10916
+ 10411 10929
= 10930 10435
= 10929 1
+ 5 10910
+ 10389 10933
+ 17 10915
+ 10413 10935
= 10936 10442
+ 17 10449
+ 10416 25
= 10938 10939
spec 10014 10392 10015
spec 10940 3675 10941
refl 10934
law 10943
subst 10937 10933 10823 10942 10944
+ 17 10442
+ 10413 25
= 10946 10947
spec 10014 10389 10015
spec 10948 10910 10949
subst 10932 10934 10824 10945 10950
refl 10928
law 10952
subst 10931 10927 10824 10951 10953
+ 17 10435
+ 10411 25
= 10955 10956
spec 10014 3387 10015
spec 10957 10911 10958
subst 10926 10928 10825 10954 10959
refl 10922
law 10961
subst 10925 10921 10825 10960 10962
+ 17 10428
+ 3077 25
= 10964 10965
spec 10014 64 10015
spec 10966 10912 10967
subst 10920 10922 10826 10963 10968
+ 3675 10904
+ 5 10970
+ 10412 10907
+ 17 10972
= 10973 25
= 10972 1
+ 3675 10903
+ 64 10976
+ 10412 10906
+ 3077 10978
= 10979 10428
= 10978 1
+ 3675 10579
+ 3387 10982
+ 10412 10581
+ 10411 10984
= 10985 10435
= 10984 1
+ 3675 10392
+ 10389 10988
+ 10412 10416
+ 10413 10990
= 10991 10442
spec 10468 10392 10469
refl 10989
law 10994
subst 10992 10988 10910 10993 10995
+ 10412 10442
+ 10413 10466
= 10997 10998
+ 9592 8
+ 9592 1
+ 5 11001
= 11000 11002
all 11003
spec 34 3675 1948
spec 11004 10389 11005
spec 10999 10392 11006
subst 10987 10989 10911 10996 11007
refl 10983
law 11009
subst 10986 10982 10911 11008 11010
+ 10412 10435
+ 10411 10466
= 11012 11013
spec 11004 3387 11005
spec 11014 10579 11015
subst 10981 10983 10912 11011 11016
refl 10977
law 11018
subst 10980 10976 10912 11017 11019
+ 10412 10428
+ 3077 10466
= 11021 11022
spec 11004 64 11005
spec 11023 10903 11024
subst 10975 10977 10913 11020 11025
refl 10971
law 11027
subst 10974 10970 10913 11026 11028
+ 10828 1
+ 17 10466
= 11030 11031
spec 9666 3675 9667
spec 11032 10904 11033
subst 10909 10971 10914 11029 11034
subst 10909 10914 10826 10969 11035
* 51 10452
* 10895 10452
+ 11037 11038
* 51 10828
* 10899 10828
+ 11040 11041
= 11042 1
+ 10452 11038
+ 10828 11041
= 11045 11030
= 11041 1
+ 3387 10392
+ 10779 11048
+ 10411 10416
+ 10781 11050
= 11051 1
+ 10389 11048
+ 64 11053
+ 10413 11050
+ 3077 11055
= 11056 10428
+ 10413 10435
+ 10411 10442
= 11058 11059
+ 10509 1
+ 5 11061
= 10512 11062
all 11063
spec 34 10389 1948
spec 11064 3387 11065
spec 11060 10392 11066
refl 11054
law 11068
subst 11057 11053 10903 11067 11069
spec 10784 11048 10785
subst 11052 11054 10904 11070 11071
* 3707 10452
+ 10789 11073
* 5 10828
* 10898 10828
+ 11075 11076
= 11077 1
+ 10779 11073
+ 10781 11076
= 11080 10782
= 11076 1
* 3707 5
* 3707 3675
+ 11083 11084
* 10898 17
* 10898 10412
+ 11086 11087
= 11088 1
+ 3387 11084
+ 10411 11087
= 11091 10435
= 11087 1
* 112 3675
* 1 11094
* 127 10412
* 5 11096
= 11097 59
= 11096 1
* 430 112
* 4560 127
= 11101 3397
refl 11100
law 11103
subst 11102 430 3675 10800 11104
= 1 11101
* 4560 1
* 127 335
= 11107 11108
all 10275
spec 86 112 1948
spec 11110 17 11111
spec 11109 112 11112
subst 11106 11100 11094 11113 11104
subst 11099 11100 10635 11105 11114
subst 11099 10635 10391 10649 11115
refl 11095
law 11117
subst 11098 11094 10391 11116 11118
* 10898 1
* 5 10262
= 11120 11121
spec 85 112 3394
spec 11122 3675 11123
subst 11093 11095 10392 11119 11124
refl 11090
law 11126
subst 11092 11084 10392 11125 11127
+ 1 11087
= 11088 11129
= 11086 1
* 1 148
* 5 146
= 11133 59
spec 10798 5 10799
refl 11132
law 11136
subst 11134 148 3386 11135 11137
spec 11122 5 11123
subst 11131 11132 3387 11138 11139
refl 11085
law 11141
subst 11130 11083 3387 11140 11142
subst 11089 11090 11048 11128 11143
* 10898 25
+ 11086 11120
= 11145 11146
* 3669 8
* 3669 5
* 3669 1
+ 11149 11150
= 11148 11151
all 11152
spec 74 3707 1948
spec 11153 5 11154
spec 11147 3675 11155
subst 11082 11085 11048 11144 11156
refl 11079
law 11158
subst 11081 11073 11048 11157 11159
+ 1 11076
= 11077 11161
refl 11074
law 11163
subst 11162 10789 10779 10794 11164
subst 11078 11079 11049 11160 11165
* 10899 1
+ 59 11120
= 11167 11168
spec 79 3707 9839
spec 11169 10452 11170
subst 11047 11074 11049 11166 11171
subst 11047 11049 10904 11072 11172
refl 11044
law 11174
subst 11046 11038 10904 11173 11175
+ 1 11041
= 11042 11177
= 11040 1
* 51 3675
+ 244 11180
* 51 10412
+ 5497 11182
= 11183 1
+ 5 11180
+ 17 11182
= 11186 25
spec 56 3675 1948
refl 11185
law 11189
subst 11187 11180 3675 11188 11190
+ 1 11182
= 11183 11192
spec 56 5 1948
refl 11181
law 11195
subst 11193 244 5 11194 11196
subst 11184 11185 10452 11191 11197
* 51 25
+ 5497 55
= 11199 11200
* 51 8
+ 244 55
= 11202 11203
all 11204
spec 74 51 1948
spec 11205 5 11206
spec 11201 3675 11207
subst 11179 11181 10452 11198 11208
refl 11039
law 11210
subst 11178 11037 10452 11209 11211
subst 11043 11044 10905 11176 11212
* 10900 1
+ 55 11167
= 11214 11215
spec 9928 10895 9929
spec 11216 10452 11217
subst 10902 11039 10905 11213 11218
subst 10902 10905 10826 11036 11219
* 10896 523
* 10900 10385
= 11222 11214
refl 11221
law 11224
subst 11223 523 10452 10804 11225
* 1 10385
= 10386 11227
= 741 1
+ 10895 51
+ 10899 51
= 11231 1
+ 51 3707
+ 1 11233
+ 5 313
+ 51 8
= 11235 11236
spec 34 1 1948
spec 33 51 11238
spec 11237 3707 11239
+ 3707 51
+ 1 11241
+ 10898 51
+ 5 11243
= 11244 8
+ 10898 1
+ 1 10898
= 11246 11247
spec 15 3707 1948
spec 11248 51 11249
refl 11242
law 11251
subst 11245 11241 11233 11250 11252
+ 10899 1
+ 5 11246
= 11254 11255
spec 22 3707 9708
spec 11256 51 11257
subst 11232 11242 11234 11253 11258
subst 11232 11234 10896 11240 11259
s 10895
= 1 11231
+ 10895 0
s 11263
+ 10899 0
s 11265
= 11266 193
add0 10895
law 11268
refl 11264
law 11270
subst 11267 11263 10895 11269 11271
addS 10895 0
law 11273
subst 11232 11264 11261 11272 11274
refl 11230
law 11276
subst 11262 11230 11261 11275 11277
= 741 193
= 643 1
* 10554 1
* 9905 5
= 11282 1
+ 55 335
+ 244 10610
= 11285 1
+ 1 335
+ 5 10610
= 11288 8
spec 10798 1 10799
refl 11287
law 11291
subst 11289 335 3707 11290 11292
+ 1 10610
= 11285 11294
refl 11284
law 11296
subst 11295 55 1 10320 11297
subst 11286 11287 10895 11293 11298
* 9905 1
+ 55 10262
= 11300 11301
spec 9928 112 9929
spec 11302 1 11303
subst 11283 11284 10895 11299 11304
= 643 64
refl 385
law 11307
subst 11306 380 10554 10772 11308
subst 11280 11281 10895 11305 11309
refl 522
law 11311
subst 11279 385 10895 11310 11312
subst 11229 11261 11230 11278 11313
subst 11229 11230 10896 11260 11314
refl 524
law 11316
subst 11228 522 10896 11315 11317
subst 10894 11221 10897 11226 11318
subst 10894 10897 10826 11220 11319
refl 525
law 11321
subst 10893 524 10826 11320 11322
subst 10388 10827 10398 10892 11323
subst 10388 10398 529 10822 11324
gen 11325
gen 11326
gen 11327
gen 11328
mp 534 10384 11329
intro 11330
imp 501 9133
all 11332
imp 11333 89
all 11334
imp 11335 89
imp 204 11336
all 11337
spec 11337 1 1948
spec 92 1 1948
mp 92 11339 11340
intro 11341
imp 384 9133
all 11343
imp 11344 89
all 11345
imp 11346 89
imp 234 11347
imp 11337 11348
all 11349
= 7 0
imp 11351 89
all 11352
imp 11353 89
imp 11354 512
all 11355
imp 11356 89
all 11357
imp 11358 89
imp 97 11359
ind 11337
* 6 112
s 11362
* 11363 1
* 264 0
s 11365
= 11364 11366
imp 11367 89
all 11368
imp 11369 89
imp 11354 11370
all 11371
spec 11357 0 1948
spec 181 1 1948
imp 97 186
imp 262 11375
imp 108 5609
imp 1267 11377
all 11378
spec 125 193 1948
spec 11379 0 11380
spec 11376 1 11381
mp 11354 11382 1948
spec 97 1 1948
mp 97 11383 11384
mp 180 11374 11385
intro 11386
dne 11387
intro 11388
gen 11389
mp 11372 11373 11390
intro 11391
intro 11392
mp 11360 11361 11393
spec 8360 5 8361
mp 102 11395 8363
mp 234 11396 1948
mp 204 1948 11397
= 7 636
imp 11399 89
all 11400
imp 11401 89
* 7848 17
s 11403
= 9143 11404
imp 11405 89
all 11406
imp 11407 89
imp 11402 11408
all 11409
imp 11410 89
all 11411
imp 11412 89
* 462 5
= 11414 9338
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
all 11419
= 113 112
imp 11421 89
all 11422
imp 11423 89
* 592 5
= 11425 9349
imp 11426 89
all 11427
imp 11428 89
imp 11429 89
all 11430
imp 11431 89
imp 9124 11432
imp 9286 11433
imp 7846 11434
imp 7839 11435
imp 7391 7896
imp 326 11437
all 11438
* 760 5
s 9374
= 11440 11441
imp 11442 89
all 11443
imp 11444 89
imp 11445 89
all 11446
imp 11447 89
imp 234 11448
imp 7973 11449
imp 11439 11450
imp 7892 11451
all 11452
= 313 597
imp 11454 89
all 11455
imp 11456 89
= 59 765
imp 11458 89
all 11459
imp 11460 89
imp 445 11461
imp 326 11462
all 11463
* 793 5
* 7094 1
s 11466
= 11465 11467
imp 11468 89
all 11469
imp 11470 89
imp 11471 89
all 11472
imp 11473 89
imp 234 11474
imp 457 11475
imp 11464 11476
imp 11457 11477
all 11478
all 11479
spec 478 112 1948
spec 11480 17 11481
spec 11453 17 11482
spec 11436 5 11483
mp 441 11484 1948
mp 453 11485 1948
spec 92 17 1948
mp 11424 11486 11487
mp 815 11488 1948
= 7 638
imp 11490 89
all 11491
imp 11492 89
* 9479 17
s 11494
= 9511 11495
imp 11496 89
all 11497
imp 11498 89
imp 11493 11499
all 11500
imp 11501 89
all 11502
imp 11503 89
= 7 848
imp 11505 89
all 11506
imp 11507 89
* 8113 1
* 8144 17
s 11510
= 11509 11511
imp 11512 89
all 11513
imp 11514 89
imp 11508 11515
all 11516
imp 11517 89
all 11518
imp 11519 89
* 127 11495
+ 11521 17
* 9479 11522
s 11523
= 9511 11524
imp 11525 89
all 11526
imp 11527 89
imp 11493 11528
all 11529
* 17 9338
+ 11531 1
spec 11518 11532 1948
* 793 1
= 11534 5
imp 11535 89
all 11536
imp 11537 89
s 9584
* 9192 11539
* 112 11539
+ 11541 5
* 7848 11542
s 11543
= 1 11524
* 9479 1
s 11546
* 127 11547
+ 11548 1
* 9479 11549
s 11550
* 9481 11547
= 11551 11552
* 8144 1
s 11554
* 5 11555
+ 11556 1
* 8144 11557
s 11558
* 8144 5
s 11560
* 11561 11555
= 11559 11562
all 11563
spec 489 7848 1948
spec 11564 112 11565
spec 11553 5 11566
refl 11544
law 11568
subst 11545 11544 11540 11567 11569
= 1 127
imp 11571 89
* 9481 11495
= 9511 11573
imp 11574 89
all 11575
imp 11576 89
* 8144 446
s 11578
= 11534 11579
imp 11580 89
all 11581
imp 11582 89
* 11579 5
= 11534 11584
imp 11585 89
all 11586
imp 11587 89
imp 11583 11588
= 9431 17
imp 11590 89
all 11591
imp 11592 89
= 9431 69
imp 11594 89
all 11595
imp 11596 89
imp 11593 11597
all 11598
* 193 590
s 11600
spec 346 11601 1948
spec 11599 9192 11602
spec 11589 11539 11603
= 7 446
imp 11605 89
all 11606
imp 11607 89
= 11509 11579
imp 11609 89
all 11610
imp 11611 89
imp 9508 11612
spec 11613 1 1948
spec 210 1 1948
spec 209 127 11615
spec 349 1 1948
spec 348 127 11617
mp 11493 11618 1948
mp 3588 11616 11619
mp 11572 11620 1948
mp 11608 11614 11621
mp 9515 11604 11622
mp 11577 1948 11623
intro 11624
* 8144 112
s 11626
* 11579 11627
= 11509 11628
imp 11629 89
all 11630
imp 11631 89
subst 4444 1 127 1948 4518
* 848 765
s 11634
* 11635 1
= 11636 5
imp 11637 89
all 11638
imp 11639 89
* 11539 9192
= 1 11573
* 9481 1
* 1 9481
= 11643 11644
spec 66 9192 1948
spec 11645 11539 11646
refl 11540
law 11648
subst 11642 11540 11641 11647 11649
* 7064 1
= 11651 11495
imp 11652 89
all 11653
imp 11654 89
= 11636 11627
imp 11656 89
all 11657
imp 11658 89
* 11627 5
= 11636 11660
imp 11661 89
all 11662
imp 11663 89
imp 11659 11664
* 1022 798
s 11666
* 11667 1
= 11668 17
imp 11669 89
all 11670
imp 11671 89
= 11668 69
imp 11673 89
all 11674
imp 11675 89
imp 11672 11676
all 11677
spec 346 7035 1948
spec 11678 11539 11679
spec 11665 9192 11680
* 7035 17
= 11682 11539
spec 11653 17 1948
mp 11683 11684 1948
intro 11685
mp 11655 11681 11686
subst 11640 11641 11540 11650 11687
subst 11632 127 1 11633 11688
mp 11577 1948 11689
intro 11690
mp 11572 11625 11691
intro 11692
dne 11693
subst 11538 11540 11544 11570 11694
intro 11695
gen 11696
mp 11530 11533 11697
intro 11698
mp 11520 1948 11699
intro 11700
gen 11701
mp 11417 1948 11702
intro 11703
dne 11704
mp 11504 1948 11705
intro 11706
gen 11707
mp 11420 11489 11708
intro 11709
dne 11710
mp 11413 1948 11711
intro 11712
gen 11713
mp 11335 11398 11714
intro 11715
dne 11716
intro 11717
intro 11718
gen 11719
mp 11350 11394 11720
mp 11338 11342 11721
intro 11722
intro 11723
gen 11724
gen 11725
mp 521 11331 11726
intro 11727
s 148
* 17 11729
+ 11730 5
* 112 11731
s 11732
= 11733 1
* 17 17
* 5 11735
* 1 11736
+ 3399 3077
+ 11737 11738
+ 51 11739
s 430
* 11741 11729
= 1 11742
= 11742 1
+ 51 3077
+ 51 3399
* 11745 11746
+ 51 3675
+ 51 3386
* 11748 11749
= 11750 1
+ 11737 3077
+ 11746 11752
* 5 10391
+ 11754 3675
+ 11749 11755
= 11756 1
+ 3399 11752
+ 51 11758
+ 3386 11755
+ 51 11760
= 11761 313
+ 11754 1
+ 3386 11763
+ 3386 1
+ 11754 11765
= 11764 11766
+ 10410 8
+ 10410 1
+ 5 11769
= 11768 11770
all 11771
spec 34 3399 1948
spec 11772 11737 11773
spec 11767 3077 11774
refl 11759
law 11776
subst 11762 11758 11739 11775 11777
+ 11749 1
+ 51 11765
= 11779 11780
+ 9924 1
= 11782 11236
all 11783
spec 23 51 1948
spec 11784 3399 11785
spec 11781 11752 11786
subst 11757 11759 11740 11778 11787
* 51 11746
* 3077 11746
+ 11789 11790
* 51 11749
* 3675 11749
+ 11792 11793
= 11794 1
+ 11746 11790
+ 11749 11793
= 11797 11779
= 11793 1
+ 3077 11737
+ 3675 1
+ 1 3675
= 11801 11802
spec 15 3077 1948
spec 11803 11737 11804
* 3077 3399
+ 10706 11806
* 3675 51
* 3675 3386
+ 11808 11809
= 11810 1
+ 3077 11806
+ 3675 11809
= 11813 11801
= 11809 1
* 1 11735
* 5 11816
* 5 10390
* 17 11818
= 11819 1
* 64 11735
spec 3393 11735 3395
* 59 11735
* 69 10390
* 1 10390
= 11824 11825
refl 11823
law 11827
subst 11826 59 64 3402 11828
= 1 11824
spec 3699 1 3700
spec 84 11735 11831
subst 11830 11823 11817 11832 11828
subst 11820 11823 11821 11829 11833
subst 11820 11821 11737 11822 11834
* 17 3399
* 5 11836
* 112 3386
* 17 11838
= 11839 70
= 11838 1
* 3399 17
* 3386 1
* 5 335
= 11843 11844
spec 85 17 3394
spec 11845 17 11846
* 70 17
* 148 112
= 11849 3707
spec 3730 1 3731
refl 11848
law 11852
subst 11850 70 3399 11851 11853
= 1 11849
spec 10646 1 10647
spec 3698 17 11856
subst 11855 11848 11836 11857 11853
subst 11841 11848 11842 11854 11858
subst 11841 11842 11816 11847 11859
refl 11837
law 11861
subst 11840 11836 11816 11860 11862
spec 3741 3399 3742
subst 11815 11837 11817 11863 11864
subst 11815 11817 11737 11835 11865
refl 11812
law 11867
subst 11814 11806 11737 11866 11868
+ 1 11809
= 11810 11870
spec 53 3077 1948
refl 11807
law 11873
subst 11871 10706 3077 11872 11874
subst 11811 11812 11800 11869 11875
* 3675 313
+ 11808 3739
= 11877 11878
* 10412 8
* 10412 5
+ 11881 10640
= 11880 11882
all 11883
spec 74 3077 1948
spec 11884 51 11885
spec 11879 3399 11886
subst 11799 11807 11800 11876 11887
subst 11799 11800 11752 11805 11888
refl 11796
law 11890
subst 11798 11790 11752 11889 11891
+ 1 11793
= 11794 11893
= 11792 1
* 51 51
* 51 3399
+ 11896 11897
* 51 3386
+ 11896 11899
= 11900 1
+ 51 11897
+ 51 11899
= 11903 313
spec 56 3399 1948
refl 11902
law 11906
subst 11904 11897 3399 11905 11907
+ 1 11899
= 11900 11909
spec 56 51 1948
refl 11898
law 11912
subst 11910 11896 51 11911 11913
subst 11901 11902 11746 11908 11914
* 51 313
+ 11896 55
= 11916 11917
spec 11205 51 11206
spec 11918 3399 11919
subst 11895 11898 11746 11915 11920
refl 11791
law 11922
subst 11894 11789 11746 11921 11923
subst 11795 11796 11753 11892 11924
* 11748 1
+ 55 3739
= 11926 11927
spec 9928 3077 9929
spec 11928 11746 11929
subst 11751 11791 11753 11925 11930
subst 11751 11753 11740 11788 11931
* 11745 480
* 11748 11729
= 11934 11926
= 11729 1
+ 3399 51
+ 1 3386
= 11765 11938
spec 15 3399 1948
spec 11939 51 11940
s 3399
+ 3386 51
= 1 11943
= 11943 1
+ 3399 0
s 11946
+ 3386 0
s 11948
= 11949 193
add0 3399
law 11951
refl 11947
law 11953
subst 11950 11946 3399 11952 11954
addS 3399 0
law 11956
subst 11945 11947 11942 11955 11957
refl 11937
law 11959
subst 11944 11937 11942 11958 11960
= 11729 193
refl 480
law 11963
subst 11962 70 3399 11851 11964
subst 11936 11942 11937 11961 11965
subst 11936 11937 11746 11941 11966
refl 11933
law 11968
subst 11935 480 11746 11967 11969
* 1 11729
= 11742 11971
= 11741 1
+ 3077 51
spec 11803 51 11804
s 3077
+ 3675 51
= 1 11977
= 11977 1
+ 3077 0
s 11980
+ 3675 0
s 11982
= 11983 193
add0 3077
law 11985
refl 11981
law 11987
subst 11984 11980 3077 11986 11988
addS 3077 0
law 11990
subst 11979 11981 11976 11989 11991
refl 11974
law 11993
subst 11978 11974 11976 11992 11994
= 11741 193
refl 485
law 11997
subst 11996 69 3077 3732 11998
subst 11973 11976 11974 11995 11999
subst 11973 11974 11745 11975 12000
refl 486
law 12002
subst 11972 485 11745 12001 12003
subst 11744 11933 11747 11970 12004
subst 11744 11747 11740 11932 12005
subst 11743 486 11740 12006 12003
+ 11739 51
+ 3386 3675
+ 11754 12009
+ 12010 51
= 12011 1
+ 51 11738
+ 11737 12013
+ 11754 313
+ 51 11763
= 12015 12016
* 17 10415
+ 12018 8
+ 12018 1
+ 5 12020
= 12019 12021
all 12022
spec 34 11737 1948
spec 12023 51 12024
spec 12017 11738 12025
+ 11738 51
+ 11737 12027
+ 12009 51
+ 11754 12029
= 12030 11763
= 12029 1
+ 3399 11745
+ 3386 313
= 12034 11780
spec 11772 51 11773
spec 12035 3077 12036
+ 3399 11974
+ 3386 11977
= 12039 11765
refl 12038
law 12041
subst 12040 11974 11745 11975 12042
+ 12009 1
+ 3386 11801
= 12044 12045
+ 10410 5
+ 12047 1
= 12048 11768
all 12049
spec 23 3399 1948
spec 12050 3077 12051
spec 12046 51 12052
subst 12032 12038 12033 12043 12053
subst 12032 12033 12013 12037 12054
refl 12028
law 12056
subst 12031 12027 12013 12055 12057
+ 12010 1
+ 11754 12044
= 12059 12060
+ 12018 5
+ 12062 1
= 12063 12019
all 12064
spec 23 11737 1948
spec 12065 11738 12066
spec 12061 51 12067
subst 12012 12028 12014 12058 12068
subst 12012 12014 11740 12026 12069
s 11739
= 1 12011
+ 11739 0
s 12073
+ 12010 0
s 12075
= 12076 193
add0 11739
law 12078
refl 12074
law 12080
subst 12077 12073 11739 12079 12081
addS 11739 0
law 12083
subst 12012 12074 12071 12082 12084
refl 12008
law 12086
subst 12072 12008 12071 12085 12087
= 11733 193
= 11732 1
* 1 3077
+ 12091 5
+ 1 12092
* 17 12093
* 5 3675
+ 12095 17
+ 5 12096
* 112 12097
= 12098 1
* 17 12092
+ 70 12100
* 112 12096
+ 148 12102
= 12103 1
+ 3399 12100
+ 3386 12102
= 12106 11765
= 12102 1
* 17 12091
+ 12109 69
* 112 12095
+ 12111 430
= 12112 1
+ 11737 69
+ 11754 430
= 12115 11763
refl 12114
law 12117
subst 12116 69 3077 3732 12118
+ 1 430
= 12112 12120
= 12111 1
* 17 3077
* 1 12123
* 5 11094
= 12125 59
= 11094 1
* 3077 17
spec 3741 17 3742
* 69 17
= 11100 3707
refl 12130
law 12132
subst 12131 69 3077 3732 12133
= 1 11100
* 430 1
* 112 70
= 12136 12137
spec 10646 5 10647
spec 12138 17 12139
subst 12135 12130 12123 12140 12133
subst 12127 12130 12128 12134 12141
subst 12127 12128 11736 12129 12142
refl 12124
law 12144
subst 12126 12123 11736 12143 12145
* 3399 3077
spec 11845 3077 11846
* 70 3077
* 148 3675
= 12150 10389
refl 12149
law 12152
subst 12151 70 3399 11851 12153
= 1 12150
spec 3698 3077 11856
subst 12155 12149 12109 12156 12153
subst 12122 12149 12147 12154 12157
subst 12122 12147 12124 12148 12158
subst 12122 12124 11737 12146 12159
refl 12110
law 12161
subst 12121 12109 11737 12160 12162
subst 12113 12114 11752 12119 12163
+ 12095 1
* 112 12165
+ 12111 335
= 12166 12167
spec 10613 12091 10614
spec 12168 5 12169
subst 12108 12110 11752 12164 12170
refl 12105
law 12172
subst 12107 12100 11752 12171 12173
+ 1 12102
= 12103 12175
refl 12101
law 12177
subst 12176 70 3399 11851 12178
subst 12104 12105 11758 12174 12179
spec 10613 1 10614
spec 9775 12092 12181
subst 12099 12101 11758 12180 12182
subst 12099 11758 11739 11775 12183
= 11732 335
= 11731 1
+ 12092 1
+ 12096 5
= 12188 1
+ 12091 13
+ 12095 8
+ 5 12165
= 12191 12192
* 17 10412
+ 12194 8
+ 12194 1
+ 5 12196
= 12195 12197
all 12198
spec 34 12091 1948
spec 12199 1 12200
spec 12193 5 12201
+ 12091 8
+ 12095 18
= 12204 12165
refl 12203
law 12206
subst 12205 8 13 9972 12207
+ 12096 1
+ 12095 25
= 12209 12210
+ 12194 5
+ 12212 1
= 12213 12195
all 12214
spec 23 12091 1948
spec 12215 5 12216
spec 12211 1 12217
subst 12189 12203 12190 12208 12218
subst 12189 12190 12093 12202 12219
= 11731 13
= 11730 1
* 5 11746
* 17 11749
= 12224 1
+ 5 12091
spec 9102 12091 9103
* 5 3399
+ 9759 12228
* 17 3386
+ 9762 12230
= 12231 1
+ 5 12228
+ 17 12230
= 12234 25
= 12230 1
* 64 17
spec 3393 17 3395
* 59 17
* 69 112
= 12240 3707
refl 12239
law 12242
subst 12241 59 64 3402 12243
= 1 12240
spec 84 17 11831
subst 12245 12239 12228 12246 12243
subst 12236 12239 12237 12244 12247
subst 12236 12237 12091 12238 12248
refl 12233
law 12250
subst 12235 12228 12091 12249 12251
+ 1 12230
= 12231 12253
refl 12229
law 12255
subst 12254 9759 5 9785 12256
subst 12232 12233 12226 12252 12257
spec 9792 3399 9793
subst 12225 12229 12226 12258 12259
subst 12225 12226 12092 12227 12260
= 11730 70
refl 481
law 12263
subst 12262 480 11746 11967 12264
subst 12222 12223 12092 12261 12265
refl 482
law 12267
subst 12221 481 12092 12266 12268
subst 12186 12187 12093 12220 12269
refl 483
law 12271
subst 12185 482 12093 12270 12272
subst 12090 12094 11739 12184 12273
refl 484
law 12275
subst 12089 483 11739 12274 12276
subst 11734 12071 12008 12088 12277
subst 11734 12008 11740 12070 12278
subst 11734 11740 486 12007 12279
gen 12280
gen 12281
gen 12282
mp 490 11728 12283
intro 12284
* 6410 5
* 7035 1
s 12287
= 12286 12288
imp 12289 89
all 12290
imp 12291 89
imp 12292 89
all 12293
imp 12294 89
= 58 446
imp 12296 89
all 12297
spec 7845 193 1948
spec 317 1 1948
mp 317 12299 12300
imp 710 186
imp 7692 12302
spec 11379 17 11380
spec 12303 112 12304
+ 193 5
= 12306 17
spec 499 5 1948
+ 6 17
= 12309 1
+ 51 13
+ 168 5
= 1 12312
= 12312 1
+ 51 17
+ 12315 5
= 12316 1
+ 51 18
= 12318 313
refl 11236
law 12320
subst 12319 8 13 9972 12321
+ 12315 1
+ 51 25
= 12323 12324
spec 11784 5 11785
spec 12325 1 12326
subst 12317 11236 12311 12322 12327
= 12312 13
= 168 1
+ 5 51
spec 9102 51 9103
+ 17 51
= 1 12333
= 12333 1
+ 5 0
s 12336
+ 17 0
s 12338
= 12339 193
add0 5
law 12341
refl 12337
law 12343
subst 12340 12336 5 12342 12344
addS 5 0
law 12346
subst 12335 12337 6 12345 12347
refl 12331
law 12349
subst 12334 12331 6 12348 12350
subst 12330 12331 9924 12332 12351
refl 7
law 12353
subst 12329 6 9924 12352 12354
subst 12314 11782 12311 12328 12355
subst 12313 7 12311 12356 12354
+ 313 5
spec 11784 1 11785
spec 11783 5 12359
= 12309 42
= 6 1
+ 1 51
spec 15 1 1948
spec 14 51 12364
= 1 12331
= 12331 1
+ 1 0
s 12368
= 12337 193
add0 1
law 12371
refl 12369
law 12373
subst 12370 12368 1 12372 12374
addS 1 0
law 12376
subst 12367 12369 193 12375 12377
refl 12363
law 12379
subst 12366 12363 193 12378 12380
subst 12362 12363 313 12365 12381
refl 12306
law 12383
subst 12361 193 313 12382 12384
subst 12310 12358 12311 12360 12385
subst 12310 12311 7 12357 12386
subst 12310 7 17 1948 12387
mp 12307 12308 12388
intro 12389
mp 501 12305 12390
mp 1311 12391 1948
mp 9124 12301 12392
* 7995 5
s 11651
= 12394 12395
imp 12396 89
all 12397
imp 12398 89
imp 12399 89
all 12400
imp 12401 89
* 6410 1
* 6409 6409
* 6409 12404
s 12405
= 12403 12406
imp 12407 89
all 12408
= 313 6409
imp 12410 89
all 12411
imp 12412 89
spec 428 458 1948
spec 5363 446 5364
mp 5353 12415 5366
mp 7892 12416 1948
mp 12413 12414 12417
* 638 765
s 12419
* 12420 5
s 11636
= 12421 12422
imp 12423 89
all 12424
imp 12425 89
imp 12426 89
all 12427
imp 12428 89
* 636 17
* 636 7994
* 12430 12431
+ 12432 5
* 7995 12433
= 12434 12395
imp 12435 89
all 12436
imp 12437 89
* 380 6409
* 4834 12439
+ 12440 1
spec 12427 12441 1948
* 6410 12441
* 7035 12440
s 12444
= 12443 12445
spec 12436 12440 1948
= 12434 1
* 6410 12440
+ 12449 12403
* 7995 12432
+ 12451 12394
= 12452 1
+ 12449 12406
* 7994 7994
* 7994 12455
s 12456
+ 12451 12457
= 12458 1
* 591 12440
s 12460
+ 12449 12461
* 6973 12432
s 12463
+ 12451 12464
= 12465 1
+ 6410 591
* 12467 12440
s 12468
+ 7995 6973
* 12470 12432
s 12471
* 1 12432
s 12473
= 12472 12474
= 1 7064
= 7064 1
+ 380 168
* 12478 590
s 12479
+ 636 380
* 12481 597
s 12482
= 12483 1
+ 6409 591
s 12485
= 1 12470
+ 7995 1
+ 7994 1
s 12489
= 12488 12490
spec 11 6409 1948
spec 12491 591 12492
refl 12467
law 12494
subst 12487 12467 12486 12493 12495
= 12483 193
* 12481 1
+ 646 385
= 12498 12499
+ 638 5
* 12501 1
+ 5218 59
= 12502 12503
all 12504
spec 80 380 1948
spec 12505 168 12506
spec 12500 590 12507
refl 12480
law 12509
subst 12497 12479 12485 12508 12510
subst 12484 12486 12467 12496 12511
s 4349
= 7064 12513
+ 380 17
s 12515
= 1 12481
addS 380 17
law 12518
refl 12478
law 12520
subst 12517 12478 12516 12519 12521
= 638 193
+ 636 112
= 1 12524
refl 12515
law 12526
subst 12525 12515 127 1948 12527
refl 636
law 12529
subst 12523 127 12515 12528 12530
subst 9935 12516 12478 12522 12531
refl 7035
law 12533
subst 12514 636 12478 12532 12534
subst 12477 12480 12467 12512 12535
subst 12476 7035 12467 12536 12534
refl 12469
law 12538
subst 12475 12467 7035 12537 12539
+ 12449 12460
s 12541
+ 12451 12463
s 12543
= 12544 193
= 1 12471
* 12470 1
* 7995 1
* 6973 1
+ 12548 12549
= 12547 12550
+ 12420 5
* 12552 1
* 12420 1
+ 12554 59
= 12553 12555
all 12556
spec 80 6410 1948
spec 12557 591 12558
spec 12551 12440 12559
refl 12468
law 12561
subst 12546 12468 12541 12560 12562
refl 12542
law 12564
subst 12545 12541 12468 12563 12565
addS 12449 12460
law 12567
subst 12466 12542 12469 12566 12568
subst 12466 12469 12445 12540 12569
+ 12451 193
= 12458 12571
= 1 12463
= 12463 1
* 168 4834
* 590 12439
* 12575 12576
* 597 12431
* 1 12578
= 12579 12456
* 380 12430
= 1 12581
= 12581 1
* 380 278
* 636 6161
= 12585 646
refl 12584
law 12587
subst 12586 278 590 1948 12588
+ 12095 3386
+ 3077 12590
+ 5 12591
= 1 12585
= 12585 1
+ 5 3077
* 10554 12595
* 9905 10393
= 12597 1
+ 12595 12590
+ 10393 1
+ 17 11801
= 12600 12601
spec 9666 3077 9667
spec 12602 12590 12603
* 51 12595
* 112 12595
+ 12605 12606
* 51 10393
* 127 10393
+ 12608 12609
= 12610 1
+ 12595 12606
+ 10393 12609
= 12613 12600
= 12609 1
+ 3386 12095
+ 1 10410
= 11769 12617
spec 15 3386 1948
spec 12618 12095 12619
* 112 3077
+ 148 12621
* 127 3675
+ 146 12623
= 12624 1
+ 3386 12621
+ 10410 12623
= 12627 11769
= 12623 1
* 5 430
* 17 4560
= 12631 70
refl 12630
law 12633
subst 12632 430 3675 10800 12634
* 3386 17
* 10410 1
* 17 10262
= 12637 12638
spec 3699 112 3700
spec 12639 17 12640
* 148 17
* 146 112
= 12643 3707
refl 12642
law 12645
subst 12644 148 3386 11135 12646
= 1 12643
* 146 1
* 127 70
= 12649 12650
spec 11110 5 11111
spec 12651 17 12652
subst 12648 12642 12621 12653 12646
subst 12629 12642 12636 12647 12654
subst 12629 12636 12630 12641 12655
subst 12629 12630 12095 12635 12656
refl 12626
law 12658
subst 12628 12621 12095 12657 12659
+ 1 12623
= 12624 12661
refl 12622
law 12663
subst 12662 148 3386 11135 12664
subst 12625 12626 12616 12660 12665
* 127 25
+ 146 10262
= 12667 12668
* 446 8
+ 3703 9921
= 12670 12671
all 12672
spec 74 112 1948
spec 12673 5 12674
spec 12669 3077 12675
subst 12615 12622 12616 12666 12676
subst 12615 12616 12590 12620 12677
refl 12612
law 12679
subst 12614 12606 12590 12678 12680
+ 1 12609
= 12610 12682
= 12608 1
* 51 3077
+ 244 12685
+ 5497 11180
= 12687 1
+ 5 12685
+ 17 11180
= 12690 25
spec 56 3077 1948
refl 12689
law 12693
subst 12691 12685 3077 12692 12694
+ 1 11180
= 12687 12696
refl 12686
law 12698
subst 12697 244 5 11194 12699
subst 12688 12689 12595 12695 12700
spec 11201 3077 11207
subst 12684 12686 12595 12701 12702
refl 12607
law 12704
subst 12683 12605 12595 12703 12705
subst 12611 12612 12599 12681 12706
spec 11302 12595 11303
subst 12598 12607 12599 12707 12708
subst 12598 12599 12592 12604 12709
* 10554 278
* 9905 6161
= 12712 11300
= 6161 1
* 12315 5
* 10554 17
= 12716 1
+ 244 69
+ 5497 430
= 12719 1
+ 5 69
+ 17 430
= 12722 25
refl 12721
law 12724
subst 12723 69 3077 3732 12725
= 12719 12120
refl 12718
law 12728
subst 12727 244 5 11194 12729
subst 12720 12721 12595 12726 12730
= 11281 11284
spec 9928 17 9929
spec 12732 5 12733
subst 12717 12718 12595 12731 12734
= 6161 3399
= 380 1
spec 7507 51 7508
= 1 10754
= 10754 1
= 10759 193
add0 17
law 12742
refl 12339
law 12744
subst 12741 12338 17 12743 12745
addS 17 0
law 12747
subst 12740 12339 168 12746 12748
refl 12333
law 12750
subst 12739 12333 168 12749 12751
subst 12737 12333 12315 12738 12752
refl 278
law 12754
subst 12736 168 12315 12753 12755
subst 12714 12715 12595 12735 12756
refl 12711
law 12758
subst 12713 278 12595 12757 12759
* 1 6161
= 12585 12761
subst 12762 380 10554 10772 12588
subst 12594 12711 12596 12760 12763
subst 12594 12596 12592 12710 12764
subst 12593 12584 12592 12765 12588
+ 5 3386
* 12315 12767
+ 17 10410
* 10554 12769
= 12770 1
+ 3077 12095
+ 12767 12772
+ 3675 12194
+ 12769 12774
= 12775 1
+ 3386 12772
+ 5 12777
+ 10410 12774
+ 17 12779
= 12780 25
= 12779 1
+ 3077 12616
+ 10410 12194
+ 3675 12784
= 12785 11801
refl 12783
law 12787
subst 12786 12616 12590 12620 12788
+ 10410 11801
+ 3675 11769
= 12790 12791
+ 10525 8
+ 10525 1
+ 5 12794
= 12793 12795
all 12796
spec 34 3386 1948
spec 12797 3077 12798
spec 12792 12095 12799
subst 12782 12783 12591 12789 12800
refl 12778
law 12802
subst 12781 12777 12591 12801 12803
+ 12769 1
+ 17 11769
= 12805 12806
spec 9666 3386 9667
spec 12807 12772 12808
subst 12776 12778 12592 12804 12809
* 51 12767
* 17 12767
+ 12811 12812
* 51 12769
* 112 12769
+ 12814 12815
= 12816 1
+ 12767 12812
+ 12769 12815
= 12819 12805
= 12815 1
+ 69 12230
* 112 10410
+ 430 12823
= 12824 1
+ 3077 12230
+ 3675 12823
= 12827 11801
= 12823 1
* 3077 112
spec 3741 112 3742
* 430 127
= 12832 3397
refl 12240
law 12834
subst 12833 69 3077 3732 12835
= 1 12832
spec 12138 112 12139
subst 12837 12240 12230 12838 12835
subst 12829 12240 12830 12836 12839
subst 12829 12830 12095 12831 12840
refl 12826
law 12842
subst 12828 12230 12095 12841 12843
+ 1 12823
= 12824 12845
refl 12822
law 12847
subst 12846 69 3077 3732 12848
subst 12825 12826 12772 12844 12849
* 112 25
+ 430 335
= 12851 12852
spec 10613 5 10614
spec 12853 3386 12854
subst 12821 12822 12772 12850 12855
refl 12818
law 12857
subst 12820 12812 12772 12856 12858
+ 1 12815
= 12816 12860
= 12814 1
+ 244 11899
* 51 10410
+ 5497 12864
= 12865 1
+ 5 11899
+ 17 12864
= 12868 25
spec 56 3386 1948
refl 12867
law 12871
subst 12869 11899 3386 12870 12872
+ 1 12864
= 12865 12874
refl 12863
law 12876
subst 12875 244 5 11194 12877
subst 12866 12867 12767 12873 12878
spec 11201 3386 11207
subst 12862 12863 12767 12879 12880
refl 12813
law 12882
subst 12861 12811 12767 12881 12883
subst 12817 12818 12773 12859 12884
spec 12732 12767 12733
subst 12771 12813 12773 12885 12886
subst 12771 12773 12592 12810 12887
* 12315 4834
* 10554 12430
= 12890 11281
= 12430 1
* 10554 5
* 9905 17
= 12894 1
+ 244 148
+ 5497 146
= 12897 1
+ 5 148
+ 17 146
= 12900 25
refl 12899
law 12902
subst 12901 148 3386 11135 12903
+ 1 146
= 12897 12905
refl 12896
law 12907
subst 12906 244 5 11194 12908
subst 12898 12899 12767 12904 12909
spec 11302 5 11303
subst 12895 12896 12767 12910 12911
= 12430 3399
refl 4834
law 12914
subst 12913 380 10554 10772 12915
subst 12892 12893 12767 12912 12916
refl 12889
law 12918
subst 12891 4834 12767 12917 12919
* 1 12430
= 12581 12921
refl 12575
law 12923
subst 12922 168 12315 12753 12924
subst 12583 12889 12768 12920 12925
subst 12583 12768 12592 12888 12926
subst 12583 12592 12584 12766 12927
subst 12583 12584 6409 12589 12928
subst 12582 12575 6409 12929 12924
* 7994 1
= 12931 12456
= 1 12578
= 12578 1
* 590 380
* 12935 6409
* 597 636
* 12937 7994
* 1 7994
= 12938 12939
spec 4363 380 4364
refl 12936
law 12942
subst 12940 12935 6409 12941 12943
= 1 12938
* 12937 1
* 597 646
= 12946 12947
spec 4394 380 4395
spec 12948 6409 12949
subst 12945 12936 12576 12950 12943
subst 12934 12936 12404 12944 12951
refl 12576
law 12953
subst 12933 12576 12404 12952 12954
refl 12405
law 12956
subst 12932 12404 12576 12955 12957
subst 12580 6409 12575 12930 12958
* 12430 1
* 6973 12960
* 12581 3656
= 12961 12962
* 7019 59
* 765 1
* 643 12965
= 12964 12966
all 12967
* 5230 59
* 952 70
= 12969 12970
all 12971
all 12972
spec 436 168 1948
spec 12973 590 12974
spec 12968 4834 12975
spec 12963 12439 12976
subst 12574 12577 12405 12959 12977
refl 12460
law 12979
subst 12573 12460 12405 12978 12980
refl 12454
law 12982
subst 12572 12405 12460 12981 12983
subst 12459 12462 12445 12570 12984
+ 12451 1
= 12452 12986
refl 12450
law 12988
subst 12987 12403 12406 1948 12989
subst 12453 12454 12445 12985 12990
+ 12432 1
* 7995 12992
+ 12451 12548
= 12993 12994
* 12420 8
+ 12421 12554
= 12996 12997
all 12998
spec 74 6410 1948
spec 12999 12440 13000
spec 12995 1 13001
subst 12448 12450 12445 12991 13002
mp 12446 12447 13003
intro 13004
mp 12438 12442 13005
intro 13006
mp 12429 1948 13007
intro 13008
gen 13009
mp 12409 12418 13010
intro 13011
dne 13012
mp 12402 1948 13013
intro 13014
gen 13015
mp 12298 12393 13016
intro 13017
dne 13018
mp 12295 1948 13019
intro 13020
gen 13021
mp 233 1948 13022
intro 13023
dne 13024
intro 13025
intro 13026
intro 13027
intro 13028
gen 13029
gen 13030
gen 13031
gen 13032
mp 479 12285 13033
intro 13034
* 4560 69
= 13036 1
* 112 83
* 112 69
* 127 13039
= 13040 1
* 112 3392
* 146 148
= 1 13043
spec 12651 70 12652
refl 432
law 13046
subst 13044 432 13042 13045 13047
= 13040 10262
= 13039 1
* 17 148
= 1 13051
= 13051 1
= 13051 70
refl 3392
law 13055
subst 13054 70 3399 11851 13056
subst 13053 12228 12091 12249 13057
subst 13052 3392 12091 13058 13056
* 17 64
= 12621 1
* 1 69
= 12630 59
refl 13062
law 13064
subst 13063 69 3077 3732 13065
* 3399 5
spec 11845 5 11846
* 70 5
= 12642 3399
refl 13069
law 13071
subst 13070 70 3399 11851 13072
= 1 12642
spec 3698 5 11856
subst 13074 13069 13060 13075 13072
subst 13061 13069 13067 13073 13076
subst 13061 13067 13062 13068 13077
subst 13061 13062 12091 13066 13078
= 13039 335
refl 83
law 13081
subst 13080 59 64 3402 13082
subst 13050 13060 12091 13079 13083
subst 13050 12091 3392 13059 13084
refl 13038
law 13086
subst 13049 83 3392 13085 13087
subst 13041 13042 432 13048 13088
spec 11109 59 11112
subst 13037 13038 432 13089 13090
gen 13091
gen 13092
gen 13093
gen 13094
mp 437 13035 13095
intro 13096
spec 419 1 1948
mp 326 13098 1948
* 17 11735
s 13100
= 979 13101
imp 13102 89
all 13103
imp 13104 89
s 59
* 6 13106
= 13107 423
spec 13103 13106 1948
s 64
* 193 13110
* 1 1
* 1 13112
s 13113
= 13111 13114
subst 5346 5 193 1948 5348
* 6 5
s 13117
* 6654 13118
= 13119 1
+ 13112 13113
+ 13112 13121
+ 13112 13122
+ 1 13123
+ 1 13124
+ 1 13125
+ 51 13126
+ 51 13127
* 193 193
* 193 13129
s 13130
* 6 6
* 6 13132
s 13133
= 1 13134
= 13134 1
+ 13127 51
+ 421 422
+ 421 13138
+ 421 13139
+ 5 13140
+ 5 13141
+ 5 13142
+ 51 13143
+ 13144 51
= 13145 1
+ 13126 51
+ 51 13147
+ 13143 51
+ 51 13149
= 13150 313
= 13149 1
+ 51 13125
+ 1 13153
spec 11237 13125 11239
+ 13125 51
+ 1 13156
+ 13142 51
+ 5 13158
= 13159 8
= 13158 1
+ 51 13124
+ 1 13162
spec 11237 13124 11239
+ 13124 51
+ 1 13165
+ 13141 51
+ 5 13167
= 13168 8
= 13167 1
+ 51 13123
+ 1 13171
spec 11237 13123 11239
+ 13123 51
+ 1 13174
+ 13140 51
+ 5 13176
= 13177 8
= 13176 1
+ 51 13122
+ 13112 13180
+ 421 313
+ 421 1
+ 51 13183
= 13182 13184
+ 11735 8
+ 11735 1
+ 5 13187
= 13186 13188
all 13189
spec 34 13112 1948
spec 13190 51 13191
spec 13185 13122 13192
+ 13122 51
+ 13112 13194
+ 13139 51
+ 421 13196
= 13197 13183
= 13196 1
+ 51 13121
+ 13112 13200
spec 13185 13121 13192
+ 13121 51
+ 13112 13203
+ 13138 51
+ 421 13205
= 13206 13183
= 13205 1
+ 51 13113
+ 13112 13209
spec 13185 13113 13192
+ 13113 51
+ 13112 13212
+ 422 51
+ 421 13214
= 13215 13183
+ 422 1
+ 1 422
= 13217 13218
spec 15 13113 1948
spec 13219 51 13220
refl 13213
law 13222
subst 13216 13212 13209 13221 13223
+ 13138 1
+ 421 13217
= 13225 13226
+ 11735 5
+ 13228 1
= 13229 13186
all 13230
spec 23 13112 1948
spec 13231 13113 13232
spec 13227 51 13233
subst 13208 13213 13210 13224 13234
subst 13208 13210 13200 13211 13235
refl 13204
law 13237
subst 13207 13203 13200 13236 13238
+ 13139 1
+ 421 13225
= 13240 13241
spec 13231 13121 13232
spec 13242 51 13243
subst 13199 13204 13201 13239 13244
subst 13199 13201 13180 13202 13245
refl 13195
law 13247
subst 13198 13194 13180 13246 13248
+ 13140 1
+ 421 13240
= 13250 13251
spec 13231 13122 13232
spec 13252 51 13253
subst 13179 13195 13181 13249 13254
subst 13179 13181 13171 13193 13255
refl 13175
law 13257
subst 13178 13174 13171 13256 13258
+ 13141 1
+ 5 13250
= 13260 13261
spec 22 13123 9708
spec 13262 51 13263
subst 13170 13175 13172 13259 13264
subst 13170 13172 13162 13173 13265
refl 13166
law 13267
subst 13169 13165 13162 13266 13268
+ 13142 1
+ 5 13260
= 13270 13271
spec 22 13124 9708
spec 13272 51 13273
subst 13161 13166 13163 13269 13274
subst 13161 13163 13153 13164 13275
refl 13157
law 13277
subst 13160 13156 13153 13276 13278
+ 13143 1
+ 5 13270
= 13280 13281
spec 22 13125 9708
spec 13282 51 13283
subst 13152 13157 13154 13279 13284
subst 13152 13154 13127 13155 13285
refl 13148
law 13287
subst 13151 13147 13127 13286 13288
+ 13144 1
+ 51 13280
= 13290 13291
spec 11784 13126 11785
spec 13292 51 13293
subst 13146 13148 13128 13289 13294
s 13127
= 1 13145
+ 13127 0
s 13298
+ 13144 0
s 13300
= 13301 193
add0 13127
law 13303
refl 13299
law 13305
subst 13302 13298 13127 13304 13306
addS 13127 0
law 13308
subst 13146 13299 13296 13307 13309
refl 13137
law 13311
subst 13297 13137 13296 13310 13312
= 13134 193
= 13133 1
+ 1 13112
+ 1 13316
+ 51 13317
* 313 13318
+ 5 421
+ 5 13320
+ 51 13321
* 9924 13322
= 13323 1
+ 1 13122
+ 13318 13325
+ 5 13139
+ 13322 13327
= 13328 1
+ 13317 13325
+ 51 13330
+ 13321 13327
+ 51 13332
= 13333 313
= 13332 1
+ 13316 13325
+ 1 13336
+ 13320 13327
+ 5 13338
= 13339 8
= 13338 1
+ 13112 13325
+ 1 13342
+ 421 13327
+ 5 13344
= 13345 8
+ 421 8
+ 5 13183
= 13347 13348
spec 13190 1 13191
spec 13349 13122 13350
refl 13343
law 13352
subst 13346 13342 13124 13351 13353
+ 13320 1
= 13355 13348
spec 22 13112 9708
spec 13356 13325 13357
subst 13341 13343 13125 13354 13358
refl 13337
law 13360
subst 13340 13336 13125 13359 13361
+ 13321 1
+ 5 13355
= 13363 13364
spec 22 13316 9708
spec 13365 13325 13366
subst 13335 13337 13126 13362 13367
refl 13331
law 13369
subst 13334 13330 13126 13368 13370
+ 13322 1
+ 51 13363
= 13372 13373
spec 11784 13317 11785
spec 13374 13325 13375
subst 13329 13331 13127 13371 13376
* 51 13318
* 1 13318
+ 13378 13379
* 51 13322
* 5 13322
+ 13381 13382
= 13383 1
+ 13318 13379
+ 13322 13382
= 13386 13372
= 13382 1
* 1 13317
+ 52 13389
* 5 13321
+ 9759 13391
= 13392 1
+ 1 13389
+ 5 13391
= 13395 8
= 13391 1
* 1 13316
+ 13112 13398
* 5 13320
+ 421 13400
= 13401 13183
* 5 8
+ 421 59
= 13403 13404
spec 73 1 9813
spec 13405 13112 13406
refl 13399
law 13408
subst 13402 13398 13121 13407 13409
spec 13405 13316 13406
subst 13397 13399 13122 13410 13411
refl 13394
law 13413
subst 13396 13389 13122 13412 13414
+ 1 13391
= 13392 13416
refl 13390
law 13418
subst 13417 52 1 9821 13419
subst 13393 13394 13325 13415 13420
spec 9828 13317 9829
subst 13388 13390 13325 13421 13422
refl 13385
law 13424
subst 13387 13379 13325 13423 13425
+ 1 13382
= 13383 13427
= 13381 1
* 51 13317
+ 11896 13430
* 51 13321
+ 11896 13432
= 13433 1
+ 51 13430
+ 51 13432
= 13436 313
= 13432 1
* 51 13316
+ 55 13439
* 51 13320
+ 244 13441
= 13442 1
+ 1 13439
+ 5 13441
= 13445 8
= 13441 1
* 51 13112
+ 55 13448
* 51 421
+ 244 13450
= 13451 1
+ 1 13448
+ 5 13450
= 13454 8
spec 56 13112 1948
refl 13453
law 13457
subst 13455 13448 13112 13456 13458
+ 1 13450
= 13451 13460
refl 13449
law 13462
subst 13461 55 1 10320 13463
subst 13452 13453 13316 13459 13464
spec 11205 1 11206
spec 11204 13112 13466
subst 13447 13449 13316 13465 13467
refl 13444
law 13469
subst 13446 13439 13316 13468 13470
+ 1 13441
= 13442 13472
refl 13440
law 13474
subst 13473 55 1 10320 13475
subst 13443 13444 13317 13471 13476
spec 11204 13316 13466
subst 13438 13440 13317 13477 13478
refl 13435
law 13480
subst 13437 13430 13317 13479 13481
+ 1 13432
= 13433 13483
refl 13431
law 13485
subst 13484 11896 51 11911 13486
subst 13434 13435 13318 13482 13487
spec 11918 13317 11919
subst 13429 13431 13318 13488 13489
refl 13380
law 13491
subst 13428 13378 13318 13490 13492
subst 13384 13385 13326 13426 13493
spec 9928 1 9929
spec 9927 13318 13495
subst 13324 13380 13326 13494 13496
subst 13324 13326 13127 13377 13497
* 313 13129
* 9924 13132
= 13500 9925
= 13132 1
* 313 313
* 9924 9924
= 13504 1
+ 313 13316
spec 11783 13316 12359
* 1 313
+ 11916 13508
* 51 9924
* 5 9924
+ 13510 13511
= 13512 1
+ 313 13508
+ 9924 13511
= 13515 11782
= 13511 1
+ 52 13112
+ 9759 421
+ 1 421
= 13519 13520
refl 13518
law 13522
subst 13521 52 1 9821 13523
spec 9828 1 9829
subst 13517 13518 13316 13524 13525
refl 13514
law 13527
subst 13516 13508 13316 13526 13528
+ 1 13511
= 13512 13530
= 13510 1
+ 11896 244
= 13533 1
+ 51 55
+ 51 244
= 13536 313
refl 13535
law 13538
subst 13537 55 1 10320 13539
+ 1 244
= 13533 13541
refl 11917
law 13543
subst 13542 11896 51 11911 13544
subst 13534 13535 313 13540 13545
spec 11918 1 11919
subst 13532 11917 313 13546 13547
refl 13509
law 13549
subst 13531 11916 313 13548 13550
subst 13513 13514 13506 13529 13551
spec 9927 313 13495
subst 13505 13509 13506 13552 13553
subst 13505 13506 13318 13507 13554
* 313 193
* 9924 6
= 13557 9925
refl 13556
law 13559
subst 13558 193 313 12382 13560
* 1 6
= 13132 13562
refl 13129
law 13564
subst 13563 193 313 12382 13565
subst 13502 13556 13503 13561 13566
subst 13502 13503 13318 13555 13567
refl 13499
law 13569
subst 13501 13129 13318 13568 13570
* 1 13132
= 13133 13572
refl 13130
law 13574
subst 13573 193 313 12382 13575
subst 13315 13499 13319 13571 13576
subst 13315 13319 13127 13498 13577
refl 13131
law 13579
subst 13314 13130 13127 13578 13580
subst 13136 13296 13137 13313 13581
subst 13136 13137 13128 13295 13582
subst 13135 13131 13128 13583 13580
+ 51 313
+ 51 13316
* 13585 13586
+ 51 9924
+ 51 13320
* 13588 13589
= 13590 1
+ 1 13325
+ 51 13592
+ 13586 13593
+ 5 13327
+ 51 13595
+ 13589 13596
= 13597 1
+ 13316 13593
+ 51 13599
+ 13320 13596
+ 51 13601
= 13602 313
= 13601 1
+ 13112 13593
+ 1 13605
+ 421 13596
+ 5 13607
= 13608 8
= 13607 1
+ 13112 13592
+ 51 13611
+ 421 13595
+ 51 13613
= 13614 313
= 13613 1
spec 13349 13325 13350
subst 13616 13343 13125 13354 13617
refl 13612
law 13619
subst 13615 13611 13125 13618 13620
spec 13185 13592 13192
subst 13610 13612 13153 13621 13622
refl 13606
law 13624
subst 13609 13605 13153 13623 13625
spec 13356 13593 13357
subst 13604 13606 13154 13626 13627
subst 13604 13154 13127 13155 13628
refl 13600
law 13630
subst 13603 13599 13127 13629 13631
+ 13589 1
+ 51 13355
= 13633 13634
spec 11784 13316 11785
spec 13635 13593 13636
subst 13598 13600 13128 13632 13637
* 51 13586
* 313 13586
+ 13639 13640
* 51 13589
* 9924 13589
+ 13642 13643
= 13644 1
+ 13586 13640
+ 13589 13643
= 13647 13633
= 13643 1
+ 1 13121
+ 13586 13650
+ 5 13138
+ 13589 13652
= 13653 1
+ 13316 13650
+ 51 13655
+ 13320 13652
+ 51 13657
= 13658 313
= 13657 1
+ 13112 13650
+ 1 13661
+ 421 13652
+ 5 13663
= 13664 8
spec 13349 13121 13350
refl 13662
law 13667
subst 13665 13661 13325 13666 13668
spec 13356 13650 13357
subst 13660 13662 13592 13669 13670
refl 13656
law 13672
subst 13659 13655 13592 13671 13673
spec 13635 13650 13636
subst 13654 13656 13593 13674 13675
* 1 13586
+ 13639 13677
* 5 13589
+ 13642 13679
= 13680 1
+ 13586 13677
+ 13589 13679
= 13683 13633
= 13679 1
+ 52 13398
+ 9759 13400
= 13687 1
+ 1 13398
+ 5 13400
= 13690 8
refl 13689
law 13692
subst 13691 13398 13121 13407 13693
+ 1 13400
= 13687 13695
refl 13686
law 13697
subst 13696 52 1 9821 13698
subst 13688 13689 13650 13694 13699
spec 9828 13316 9829
subst 13685 13686 13650 13700 13701
refl 13682
law 13703
subst 13684 13677 13650 13702 13704
+ 1 13679
= 13680 13706
= 13642 1
+ 11896 13439
+ 11896 13441
= 13710 1
+ 51 13439
+ 51 13441
= 13713 313
refl 13712
law 13715
subst 13714 13439 13316 13468 13716
= 13710 13472
refl 13709
law 13719
subst 13718 11896 51 11911 13720
subst 13711 13712 13586 13717 13721
spec 11918 13316 11919
subst 13708 13709 13586 13722 13723
refl 13678
law 13725
subst 13707 13639 13586 13724 13726
subst 13681 13682 13651 13705 13727
spec 9927 13586 13495
subst 13649 13678 13651 13728 13729
subst 13649 13651 13593 13676 13730
refl 13646
law 13732
subst 13648 13640 13593 13731 13733
+ 1 13643
= 13644 13735
refl 13641
law 13737
subst 13736 13639 13586 13724 13738
subst 13645 13646 13594 13734 13739
* 13588 1
+ 55 9925
= 13741 13742
spec 9928 313 9929
spec 13743 13586 13744
subst 13591 13641 13594 13740 13745
subst 13591 13594 13128 13638 13746
* 193 1
s 13748
* 13585 13749
* 13588 13118
= 13751 13741
= 13118 1
+ 13316 51
+ 13320 51
= 13755 1
+ 51 13112
+ 1 13757
spec 11237 13112 11239
+ 13112 51
+ 1 13760
+ 421 51
+ 5 13762
= 13763 8
= 13183 13520
spec 15 13112 1948
spec 13765 51 13766
refl 13761
law 13768
subst 13764 13760 13757 13767 13769
spec 13356 51 13357
subst 13756 13761 13758 13770 13771
subst 13756 13758 13586 13759 13772
s 13316
= 1 13755
+ 13316 0
s 13776
+ 13320 0
s 13778
= 13779 193
add0 13316
law 13781
refl 13777
law 13783
subst 13780 13776 13316 13782 13784
addS 13316 0
law 13786
subst 13756 13777 13774 13785 13787
refl 13754
law 13789
subst 13775 13754 13774 13788 13790
= 13118 193
= 13117 1
* 313 1
* 9924 5
= 13795 1
+ 55 13112
+ 244 421
= 13798 13520
refl 13797
law 13800
subst 13799 55 1 10320 13801
spec 9927 1 13495
subst 13796 13797 13316 13802 13803
= 13117 64
refl 13748
law 13806
subst 13805 193 313 12382 13807
subst 13793 13794 13316 13804 13808
refl 13749
law 13810
subst 13792 13748 13316 13809 13811
subst 13753 13774 13754 13791 13812
subst 13753 13754 13586 13773 13813
refl 13750
law 13815
subst 13752 13749 13586 13814 13816
* 1 13118
= 13119 13818
s 193
= 6654 1
+ 313 51
+ 9924 51
= 13823 1
+ 51 12363
+ 51 12331
= 13826 313
refl 13825
law 13828
subst 13827 12363 313 12365 13829
spec 11783 51 12359
subst 13824 13825 13585 13830 13831
s 313
= 1 13823
+ 313 0
s 13835
+ 9924 0
s 13837
= 13838 193
add0 313
law 13840
refl 13836
law 13842
subst 13839 13835 313 13841 13843
addS 313 0
law 13845
subst 13824 13836 13833 13844 13846
refl 13822
law 13848
subst 13834 13822 13833 13847 13849
= 6654 193
refl 13820
law 13852
subst 13851 193 313 12382 13853
subst 13821 13833 13822 13850 13854
subst 13821 13822 13585 13832 13855
* 13820 13749
refl 13857
law 13858
subst 13819 13820 13585 13856 13859
subst 13120 13750 13587 13817 13860
subst 13120 13587 13128 13747 13861
subst 13120 13128 13131 13584 13862
subst 13115 193 5 13116 13863
mp 13108 13109 13864
intro 13865
mp 13105 1948 13866
intro 13867
gen 13868
mp 196 13099 13869
intro 13870
dne 13871
intro 13872
gen 13873
mp 429 13097 13874
intro 13875
spec 198 1 1948
spec 3611 1 3612
mp 326 13878 1948
subst 4444 1 0 1948 4518
mp 3609 13879 13880
intro 13881
mp 192 13877 13882
intro 13883
gen 13884
mp 420 13876 13885
intro 13886
imp 407 89
all 13888
= 8381 17
imp 13890 89
all 13891
imp 13892 89
imp 13893 89
imp 691 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
* 193 5
spec 397 13900 1948
spec 13899 17 13901
imp 699 89
all 13903
imp 13904 89
spec 13903 1 1948
imp 8388 699
* 459 1
+ 13908 5
= 13909 590
imp 13910 89
all 13911
imp 13912 89
imp 13913 89
imp 6126 13914
imp 13915 89
imp 13916 6135
all 13917
= 400 597
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 268 13923
imp 13924 89
= 597 270
imp 13926 89
all 13927
imp 13928 89
imp 13929 89
imp 268 13930
imp 13931 89
imp 13925 13932
all 13933
all 13934
spec 411 112 1948
spec 13935 17 13936
spec 13918 5 13937
spec 13907 1 13938
mp 407 13939 1948
mp 277 13906 13940
intro 13941
mp 13905 1948 13942
intro 13943
gen 13944
mp 13889 13902 13945
intro 13946
dne 13947
gen 13948
gen 13949
gen 13950
mp 418 13887 13951
intro 13952
mp 406 1948 8527
intro 13954
dne 13955
mp 268 1948 13956
mp 404 1948 1948
intro 13958
intro 13959
mp 406 1948 13960
intro 13961
dne 13962
spec 542 1 1948
= 1 8540
subst 13965 400 127 1948 8548
subst 4797 400 270 8549 13966
mp 271 13964 13967
intro 13968
mp 544 1948 13969
intro 13970
gen 13971
mp 403 13963 13972
intro 13973
dne 13974
mp 274 13957 13975
intro 13976
intro 13977
gen 13978
gen 13979
gen 13980
gen 13981
mp 412 13953 13982
intro 13983
= 386 168
imp 13985 89
all 13986
imp 13987 89
imp 13988 89
imp 384 13989
imp 13990 89
imp 13991 89
all 13992
imp 13993 89
imp 396 13994
all 13995
= 7 168
imp 13997 89
all 13998
imp 13999 89
+ 979 5
= 14001 0
imp 14002 89
all 14003
imp 14004 89
imp 14005 89
imp 14000 14006
imp 14007 89
imp 14008 89
all 14009
imp 14010 89
ind 396
+ 58 0
= 14013 0
imp 14014 89
all 14015
imp 14016 89
imp 14017 89
imp 317 14018
imp 14019 89
spec 14009 0 1948
mp 317 1948 12300
* 193 0
+ 14023 0
= 14024 0
spec 14015 0 1948
* 6 0
+ 14027 0
= 14028 1
mul0 193
law 14030
add0 14023
law 14032
subst 14029 14023 0 14031 14033
mp 14025 14026 14034
intro 14035
mp 14017 14022 14036
intro 14037
mp 14020 14021 14038
intro 14039
mp 14011 14012 14040
+ 646 5
= 14042 380
imp 14043 89
all 14044
imp 14045 89
imp 14046 89
imp 11402 14047
imp 14048 89
imp 14049 89
all 14050
imp 14051 89
mp 390 1948 1948
intro 14053
intro 14054
mp 392 1948 14055
intro 14056
dne 14057
+ 5218 5
= 14059 636
imp 14060 89
all 14061
imp 14062 89
imp 14063 89
imp 11493 14064
imp 14065 89
imp 14066 89
all 14067
imp 14068 89
= 6 380
imp 14070 89
= 6349 636
imp 14072 89
all 14073
imp 14074 89
+ 646 168
= 14076 380
imp 14077 89
all 14078
imp 14079 89
imp 14080 89
imp 14075 14081
imp 14082 89
spec 14067 6 1948
imp 12330 89
= 6354 5
imp 14086 89
all 14087
imp 14088 89
imp 14085 14089
imp 5609 14090
spec 210 6 1948
spec 14091 380 14092
mp 7713 14093 1948
mp 14071 14094 1948
mp 14075 1948 14095
+ 385 6
= 14097 168
spec 14078 1 1948
+ 643 168
= 14100 1
s 386
s 8570
= 14103 193
refl 14102
law 14105
subst 14104 386 17 1948 14106
addS 385 5
law 14108
subst 14101 14102 168 14107 14109
mp 14098 14099 14110
intro 14111
mp 14080 14096 14112
intro 14113
mp 14083 14084 14114
intro 14115
mp 14069 1948 14116
intro 14117
+ 646 0
= 14119 380
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 5357 14124
imp 14125 89
spec 14067 0 1948
spec 317 112 1948
mp 5357 1948 14128
* 380 193
+ 14130 0
= 14131 168
spec 14121 193 1948
+ 9000 0
= 14134 1
+ 385 380
= 8845 1
+ 64 1
+ 64 168
= 14138 14139
= 1 636
= 1 168
refl 6
law 14143
subst 14142 6 380 1948 14144
refl 380
law 14146
subst 14141 380 6 14145 14147
+ 58 6
refl 14149
law 14150
subst 14140 6 380 14148 14151
subst 14137 14097 168 14110 14152
mulS 380 1
law 14154
add0 14130
law 14156
subst 14135 14130 14136 14155 14157
subst 14135 14136 168 14153 14158
mp 14132 14133 14159
intro 14160
mp 14123 14129 14161
intro 14162
mp 14126 14127 14163
intro 14164
mp 14069 1948 14165
intro 14166
mp 14071 14118 14167
intro 14168
dne 14169
mp 14069 1948 14170
intro 14171
gen 14172
mp 389 14058 14173
intro 14174
dne 14175
intro 14176
mp 392 1948 8735
intro 14178
dne 14179
mp 384 14177 14180
mp 14052 1948 14181
intro 14182
gen 14183
mp 395 1948 14184
intro 14185
dne 14186
intro 14187
gen 14188
mp 13996 14041 14189
gen 14190
mp 398 13984 14191
intro 14192
= 8 380
imp 14194 89
all 14195
imp 14196 89
imp 14197 365
imp 326 14198
all 14199
imp 14200 369
imp 14201 89
imp 14202 89
imp 326 14203
imp 14204 89
imp 14205 89
all 14206
imp 14207 89
imp 377 14208
all 14209
imp 216 89
all 14211
imp 14212 89
imp 14213 365
imp 326 14214
all 14215
imp 14216 200
imp 14217 89
imp 14218 89
imp 326 14219
imp 14220 89
imp 14221 89
all 14222
imp 14223 89
ind 377
= 59 168
imp 14226 89
all 14227
imp 14228 89
imp 14213 14229
imp 326 14230
all 14231
imp 102 89
imp 14232 14233
imp 14234 89
imp 14235 89
imp 317 14236
imp 14237 89
spec 14222 193 1948
= 313 0
imp 14240 89
all 14241
imp 14242 89
spec 181 0 1948
imp 108 326
imp 322 14245
all 14246
spec 125 51 1948
spec 14247 1 14248
spec 14246 0 14249
mp 326 14250 1948
mp 14213 14251 1948
mp 14243 14244 14252
intro 14253
dne 14254
intro 14255
intro 14256
gen 14257
mp 14232 1948 14258
mp 102 14259 8363
intro 14260
mp 14235 14022 14261
intro 14262
mp 14238 14239 14263
intro 14264
mp 14224 14225 14265
= 8 636
imp 14267 89
all 14268
imp 14269 89
imp 14270 365
imp 326 14271
all 14272
imp 710 89
imp 14273 14274
imp 14275 89
imp 14276 89
imp 326 14277
imp 14278 89
imp 14279 89
all 14280
imp 14281 89
* 5 168
= 313 14283
imp 14284 89
all 14285
imp 14286 89
* 17 380
= 59 14288
imp 14289 89
all 14290
imp 14291 89
imp 14197 14292
imp 326 14293
all 14294
= 113 14283
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14295 14300
imp 14301 89
imp 14302 89
imp 14287 14303
imp 14304 89
spec 14280 13562 1948
= 313 168
imp 14307 89
all 14308
imp 14309 89
spec 333 1 1948
spec 332 6 14311
mp 326 14312 1948
spec 317 5 1948
mp 14310 14313 14314
mp 14287 1948 14315
imp 14142 89
= 70 112
imp 14318 89
all 14319
imp 14320 89
= 70 148
imp 14322 89
all 14323
imp 14324 89
imp 14321 14325
spec 346 1 1948
spec 345 5 14327
spec 14326 168 14328
imp 445 494
imp 326 14330
spec 14331 1 1948
mp 326 14332 1948
spec 348 17 11617
spec 209 168 11615
mp 14197 14335 1948
mp 14317 14336 1948
mp 384 14334 14337
mp 361 14333 14338
mp 365 14329 14339
mp 14292 1948 14340
intro 14341
= 64 14283
spec 14290 5 1948
= 3399 14288
subst 4444 1 168 1948 4518
* 1 380
= 385 14347
spec 66 168 1948
spec 14348 5 14349
subst 14345 168 1 14346 14350
mp 14343 14344 14351
intro 14352
mp 14292 1948 14353
intro 14354
mp 14317 14342 14355
intro 14356
dne 14357
intro 14358
intro 14359
gen 14360
mp 14295 1948 14361
= 8 14283
imp 14363 89
all 14364
imp 14365 89
spec 7499 1 7500
spec 9235 13562 14367
mp 121 14368 1948
spec 356 1 1948
spec 355 6 14370
mp 14310 14371 14314
mp 14366 14369 14372
mp 14299 14362 14373
intro 14374
mp 14302 14316 14375
intro 14376
mp 14305 14306 14377
intro 14378
intro 14379
mp 121 1948 1948
intro 14381
intro 14382
mp 370 1948 14383
intro 14384
dne 14385
mp 121 14380 14386
intro 14387
mp 368 1948 1948
intro 14389
intro 14390
mp 370 1948 14391
intro 14392
dne 14393
mp 368 14388 14394
intro 14395
mp 371 1948 1948
intro 14397
intro 14398
mp 373 1948 14399
intro 14400
dne 14401
mp 371 14396 14402
intro 14403
mp 373 1948 7670
intro 14405
dne 14406
mp 326 14404 14407
intro 14408
mp 374 14409 1948
mp 14282 1948 14410
intro 14411
gen 14412
mp 376 1948 14413
intro 14414
dne 14415
intro 14416
gen 14417
mp 14210 14266 14418
gen 14419
mp 379 14193 14420
intro 14421
+ 9762 1
= 14423 69
imp 14424 89
all 14425
imp 14426 89
= 25 9762
imp 14428 89
all 14429
imp 14430 89
= 113 10599
imp 14432 89
all 14433
imp 14434 89
+ 10599 1
= 14436 5
imp 14437 89
all 14438
imp 14439 89
imp 14440 121
imp 14435 14441
spec 9236 9759 9237
spec 14442 59 14443
= 5 9759
imp 1710 121
spec 110 5 1948
spec 14446 9759 14447
= 1 9762
refl 9759
law 14450
subst 14449 9759 5 9785 14451
mp 14445 14448 14452
mp 14431 14444 14453
= 14436 148
imp 14455 89
all 14456
imp 14457 89
imp 326 14458
imp 11424 14459
= 147 10610
imp 14461 89
all 14462
imp 14463 89
imp 108 14464
imp 9286 14465
all 14466
= 1721 112
imp 14468 89
all 14469
imp 14470 89
+ 3678 1
= 14472 148
imp 14473 89
all 14474
imp 14475 89
imp 108 14476
imp 14471 14477
all 14478
all 14479
spec 157 5 1948
spec 14480 5 14481
spec 14467 51 14482
spec 14460 1 14483
mp 7705 14484 7707
mp 326 14485 1948
mp 14427 14454 14486
intro 14487
gen 14488
gen 14489
mp 357 14422 14490
intro 14491
+ 12333 1
= 14493 12331
imp 14494 89
all 14495
imp 14496 89
= 10477 18
imp 14498 89
all 14499
imp 14500 89
imp 14501 9233
all 14502
spec 166 5 1948
spec 14503 1 14504
spec 164 51 14505
= 169 12331
imp 14507 89
all 14508
imp 14509 89
= 14493 168
imp 14511 89
all 14512
imp 14513 89
+ 10754 1
= 14515 380
imp 14516 89
all 14517
imp 14518 89
= 14515 5
imp 14520 89
all 14521
imp 14522 89
imp 5609 14523
imp 14519 14524
+ 9936 1
= 14526 17
imp 14527 89
all 14528
imp 14529 89
= 14526 5
imp 14531 89
all 14532
imp 14533 89
imp 108 14534
imp 14530 14535
all 14536
spec 125 12331 1948
spec 14537 6 14538
spec 14525 12363 14539
= 12331 6
imp 12335 14523
spec 110 12331 1948
spec 14542 6 14543
subst 14142 6 9924 12352 14144
subst 12335 9924 6 14545 12332
mp 14541 14544 14546
mp 14514 14540 14547
= 7 12331
imp 14549 89
all 14550
imp 14551 89
= 740 168
imp 14553 89
all 14554
imp 14555 89
imp 186 5609
imp 14556 14557
spec 5618 193 5619
spec 14558 12363 14559
mp 173 14560 1948
= 193 12363
imp 12362 186
spec 110 193 1948
spec 14563 12363 14564
subst 12366 12363 313 12365 12380
subst 12362 313 12363 14566 12382
mp 14562 14565 14567
mp 14552 14561 14568
mp 14510 14548 14569
mp 14497 14506 14570
intro 14571
gen 14572
gen 14573
mp 350 14492 14574
intro 14575
= 10262 430
imp 14577 89
all 14578
imp 14579 89
* 112 64
= 14581 69
spec 14578 64 1948
* 127 3077
= 14584 1
* 335 5
* 10610 17
= 14587 3399
refl 14586
law 14589
subst 14588 335 17 1948 14590
= 1 14587
spec 11110 1 11111
spec 10645 5 14593
subst 14592 14586 14581 14594 14590
subst 14585 14586 69 14591 14595
mp 14582 14583 14596
intro 14597
mp 14580 1948 14598
intro 14599
gen 14600
mp 338 1948 14601
intro 14602
dne 14603
intro 14604
gen 14605
gen 14606
gen 14607
mp 347 14576 14608
intro 14609
+ 11896 1
= 14611 69
imp 14612 89
all 14613
imp 14614 89
= 313 11896
imp 14616 89
all 14617
imp 14618 89
= 14611 5
imp 14620 89
all 14621
imp 14622 89
imp 14623 326
imp 14619 14624
spec 14247 11896 14248
spec 14625 59 14626
= 51 11896
= 51 1
imp 14629 326
spec 110 51 1948
spec 14630 11896 14631
= 1 11896
refl 11896
law 14634
subst 14633 11896 51 11911 14635
mp 14628 14632 14636
mp 14619 14627 14637
= 14611 148
imp 14639 89
all 14640
imp 14641 89
imp 326 14642
imp 571 14643
= 9297 10610
imp 14645 89
all 14646
imp 14647 89
imp 108 14648
imp 441 14649
all 14650
spec 9312 5 9313
spec 14651 51 14652
spec 14644 1 14653
mp 322 14654 1948
mp 326 14655 1948
mp 14615 14638 14656
intro 14657
intro 14658
gen 14659
gen 14660
mp 334 14610 14661
intro 14662
imp 97 317
spec 175 0 1948
spec 14664 1 14665
mp 97 14666 11384
gen 14667
mp 318 14663 14668
intro 14669
= 51 251
imp 14671 89
all 14672
imp 14673 89
imp 14674 89
imp 249 14675
imp 14676 89
= 51 270
imp 14678 89
all 14679
imp 14680 89
imp 14681 89
imp 268 14682
imp 14683 89
= 51 289
imp 14685 89
all 14686
imp 14687 89
imp 14688 89
imp 287 14689
imp 14690 89
imp 14684 14691
imp 262 14692
all 14693
all 14694
imp 14677 89
imp 14695 14696
imp 14697 89
imp 14698 89
imp 14677 14699
imp 14700 89
imp 14701 89
all 14702
imp 14703 89
spec 310 51 1948
s 11896
= 243 14706
imp 14707 89
all 14708
imp 14709 89
* 1 14706
+ 14711 51
= 51 14712
imp 14713 89
all 14714
imp 14715 89
imp 14716 89
imp 14710 14717
imp 14718 89
* 168 51
s 14720
= 7 14721
imp 14722 89
all 14723
imp 14724 89
* 1 14721
+ 14726 5
= 51 14727
imp 14728 89
all 14729
imp 14730 89
imp 14731 89
imp 14725 14732
imp 14733 89
* 281 51
s 14735
= 280 14736
imp 14737 89
all 14738
imp 14739 89
* 1 14736
+ 14741 278
= 51 14742
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
imp 14740 14747
imp 14748 89
imp 14734 14749
imp 262 14750
all 14751
all 14752
imp 14719 89
imp 14753 14754
imp 14755 89
imp 14756 89
imp 14719 14757
imp 14758 89
spec 14702 51 1948
+ 242 0
= 14761 14706
spec 14708 0 1948
= 14761 1
+ 51 51
= 1 14706
= 14706 1
= 1 14765
= 14765 1
+ 51 0
s 14770
= 14771 193
add0 51
law 14773
refl 14771
law 14775
subst 14772 14770 51 14774 14776
addS 51 0
law 14778
subst 14769 14771 242 14777 14779
refl 14765
law 14781
subst 14768 14765 242 14780 14782
= 14706 193
refl 14706
law 14785
subst 14784 11896 51 11911 14786
subst 14767 242 14765 14783 14787
subst 14766 14706 14765 14788 14786
+ 14765 0
add0 14765
law 14791
= 14761 12368
refl 14761
law 14794
subst 14793 242 14765 14783 14795
subst 14764 14790 14765 14792 14796
subst 14764 14765 14706 14789 14797
mp 14762 14763 14798
intro 14799
mp 14710 1948 14800
* 0 14706
+ 14802 51
= 51 14803
spec 14714 0 1948
= 1 14803
= 14803 1
+ 0 51
spec 3 51 1948
= 14803 12363
= 14802 1
* 0 14765
spec 49 14765 1948
= 14802 48
refl 14802
law 14815
subst 14814 14706 14765 14788 14816
subst 14811 14812 0 14813 14817
refl 14803
law 14819
subst 14810 14802 0 14818 14820
subst 14807 14808 51 14809 14821
subst 14806 14803 51 14822 14820
mp 14804 14805 14823
intro 14824
mp 14716 14801 14825
intro 14826
mp 14719 1948 14827
mp 14753 1948 7769
mp 14719 14829 14827
intro 14830
mp 14756 14828 14831
intro 14832
mp 14759 14760 14833
intro 14834
mp 14704 14705 14835
intro 14836
mp 312 14670 14837
intro 14838
mp 186 1948 9081
intro 14840
dne 14841
intro 14842
gen 14843
gen 14844
mp 241 14839 14845
intro 14846
imp 4444 89
spec 209 5 11615
imp 369 361
spec 206 5 1948
spec 14850 1 14851
mp 200 14852 1948
mp 204 14849 14853
spec 14446 1 14447
subst 4444 1 5 1948 4518
mp 104 14855 14856
mp 108 1948 14857
intro 14858
mp 14848 14854 14859
intro 14860
gen 14861
gen 14862
mp 237 14847 14863
intro 14864
imp 117 89
= 221 220
* 112 193
= 220 14868
= 17 112
imp 14869 14870
imp 1311 14871
= 14868 221
= 112 5
imp 14873 14874
imp 9233 14875
all 14876
spec 226 5 1948
spec 14877 17 14878
spec 14872 1 14879
imp 14274 445
spec 206 17 1948
spec 14881 5 14882
mp 14866 14883 1948
mp 457 14880 14884
* 112 6
= 1 14886
refl 220
law 14888
subst 14887 220 221 1948 14889
mp 14867 14885 14890
subst 5346 5 17 14891 5348
mp 37 1948 14892
intro 14893
= 14868 220
imp 14895 3596
imp 132 14896
* 127 193
= 14898 221
= 127 5
imp 14899 14900
imp 7496 14901
all 14902
spec 226 17 1948
spec 14903 5 14904
spec 14897 1 14905
mp 117 14906 1948
mp 222 14907 1948
mp 37 1948 14908
intro 14909
mp 14866 14894 14910
intro 14911
dne 14912
intro 14913
gen 14914
gen 14915
gen 14916
mp 230 14865 14917
intro 14918
= 13562 0
= 127 128
= 1 9942
refl 10758
law 14923
subst 14922 10758 112 10762 14924
subst 14921 0 1 13880 14925
subst 3665 113 17 1948 14926
intro 14927
= 14138 0
= 10428 0
imp 14930 191
spec 218 64 1948
spec 14931 1 14932
+ 3077 5
= 14934 1
= 1 14283
mulS 1 5
law 14937
refl 13562
law 14939
subst 14936 13562 14138 14938 14940
subst 14935 13562 0 1948 14941
mp 14929 14933 14942
mp 191 14928 14943
intro 14944
+ 14886 13562
+ 14886 0
= 14946 14947
+ 1 14283
= 14949 12368
= 14283 0
imp 14950 14951
+ 1 14288
= 14953 13
= 14288 5
imp 14954 14955
all 14956
spec 46 13562 1948
spec 14957 0 14958
spec 14952 14886 14959
* 127 168
+ 14961 14283
= 14962 1
* 113 6
* 7311 168
= 14965 1
* 17 6
* 112 168
= 14968 1
+ 14961 0
= 1 14970
add0 14886
law 14972
refl 14947
law 14974
subst 14971 14947 14886 14973 14975
= 1 14961
refl 14886
law 14978
subst 14977 14886 14967 1948 14979
subst 14969 14886 14947 14976 14980
* 1 168
= 14965 14982
refl 14964
law 14984
subst 14983 113 17 1948 14985
subst 14966 14967 14947 14981 14986
+ 3386 112
+ 64 14988
+ 1 14989
= 1 14965
* 7506 9924
+ 5 127
* 14993 12315
= 14994 1
+ 1 64
+ 14996 14988
+ 12595 1
+ 5 10428
= 14998 14999
spec 22 64 9708
spec 15000 14988 15001
* 1 9924
* 112 9924
+ 15003 15004
* 5 12315
* 127 12315
+ 15006 15007
= 15008 1
+ 14996 15004
+ 12595 15007
= 15011 14998
= 15007 1
+ 112 3386
spec 10161 3386 10162
+ 10599 148
* 127 51
+ 15017 146
= 15018 1
+ 112 148
+ 127 146
= 15021 128
refl 15020
law 15023
subst 15022 148 3386 11135 15024
= 15018 12905
spec 53 112 1948
refl 15016
law 15028
subst 15026 10599 112 15027 15029
subst 15019 15020 15014 15025 15030
* 127 313
+ 15017 10262
= 15032 15033
spec 12673 51 12674
spec 15034 5 15035
subst 15013 15016 15014 15031 15036
subst 15013 15014 14988 15015 15037
refl 15010
law 15039
subst 15012 15004 14988 15038 15040
+ 1 15007
= 15008 15042
= 15006 1
+ 52 64
+ 9759 3077
+ 1 3077
= 15046 15047
refl 15045
law 15049
subst 15048 52 1 9821 15050
spec 9828 5 9829
subst 15044 15045 14996 15051 15052
refl 15005
law 15054
subst 15043 15003 14996 15053 15055
subst 15009 15010 14997 15041 15056
* 14993 1
+ 59 10262
= 15058 15059
spec 79 112 9839
spec 15060 9924 15061
subst 14995 15005 14997 15057 15062
subst 14995 14997 14990 15002 15063
* 7506 6
* 14993 168
= 15066 15058
refl 15065
law 15068
subst 15067 6 9924 12352 15069
spec 10161 1 10162
subst 14983 113 7506 15071 14985
subst 14966 15065 14992 15070 15072
subst 14966 14992 14990 15064 15073
subst 14991 14964 14990 15074 14985
+ 14988 14996
+ 10410 127
+ 15077 12595
= 15078 1
+ 64 112
+ 1 15080
+ 3386 15081
+ 3077 127
+ 5 15083
+ 10410 15084
= 15085 1
+ 3386 15080
+ 1 15087
+ 10410 15083
+ 5 15089
= 15090 8
+ 10410 10428
+ 3077 11769
= 15092 15093
spec 12797 64 12798
spec 15094 112 15095
refl 15088
law 15097
subst 15091 15087 14989 15096 15098
spec 12797 1 12798
spec 11771 15080 15100
subst 15086 15088 14990 15099 15101
+ 112 14996
+ 3386 15103
+ 127 12595
+ 10410 15105
= 15106 11769
= 15105 1
+ 112 64
+ 1 15109
+ 127 3077
+ 5 15111
= 15112 8
spec 10161 64 10162
refl 15110
law 15115
subst 15113 15109 15080 15114 15116
spec 10183 64 10184
subst 15108 15110 15081 15117 15118
refl 15104
law 15120
subst 15107 15103 15081 15119 15121
+ 15077 1
+ 10410 128
= 15123 15124
+ 10525 5
+ 15126 1
= 15127 12793
all 15128
spec 23 3386 1948
spec 15129 112 15130
spec 15125 14996 15131
subst 15079 15104 15082 15122 15132
subst 15079 15082 14990 15102 15133
+ 14988 13562
+ 15077 14283
= 15136 15123
= 14283 1
= 14283 59
subst 15139 6 9924 12352 14940
subst 15138 15003 14996 15053 15140
refl 15135
law 15142
subst 15137 13562 14996 15141 15143
= 14962 14949
= 14961 1
= 14961 10262
subst 15147 6 9924 12352 14979
subst 15146 15004 14988 15038 15148
refl 14946
law 15150
subst 15145 14886 14988 15149 15151
subst 14963 15135 15076 15144 15152
subst 14963 15076 14990 15134 15153
subst 14963 14990 14964 15075 15154
subst 14963 14964 14947 14987 15155
mp 14948 14960 15156
mp 14920 14945 15157
mp 3596 1948 15158
intro 15159
gen 15160
mp 116 1948 15161
intro 15162
dne 15163
intro 15164
intro 15165
gen 15166
gen 15167
gen 15168
mp 227 14919 15169
intro 15170
+ 5 193
= 15172 0
= 193 0
imp 15173 15174
imp 217 15175
all 15176
= 12368 0
= 0 0
imp 15178 15179
ind 217
refl 0
law 15182
intro 15183
mp 15180 15181 15184
= 9 0
nz 8
law 15187
s 18
= 15189 1
+ 17 6
= 1 15191
addS 5 1
law 15193
refl 15172
law 15195
subst 15192 15172 9 15194 15196
subst 15190 15172 0 1948 15197
mp 15186 15188 15198
intro 15199
dne 15200
intro 15201
intro 15202
gen 15203
mp 15177 15185 15204
gen 15205
mp 219 15171 15206
intro 15207
spec 5618 1 5619
spec 11378 5 15209
spec 6635 1 6636
mp 108 15211 1948
mp 187 15212 1948
mp 186 15210 15213
mp 204 15214 1948
mp 7750 7751 15215
intro 15216
dne 15217
intro 15218
intro 15219
gen 15220
gen 15221
mp 215 15208 15222
intro 15223
mp 192 13877 1948
spec 1303 1 1948
+ 636 5
= 15227 1
= 1 133
refl 135
law 15230
subst 15229 135 17 1948 15231
subst 5232 17 135 15232 5240
= 15227 128
+ 51 7506
+ 112 193
+ 127 6
= 1 15237
= 15237 1
+ 112 313
+ 127 9924
= 15241 1
+ 51 113
+ 51 7311
= 15244 313
refl 15243
law 15246
subst 15245 113 7506 15071 15247
+ 127 313
+ 51 128
= 15249 15250
spec 10173 51 10174
spec 15251 1 15252
subst 15242 15243 15235 15248 15253
= 15237 128
refl 15236
law 15256
subst 15255 193 313 12382 15257
subst 15239 15240 15235 15254 15258
subst 15238 15236 15235 15259 15257
+ 10554 1
+ 9905 5
= 15262 1
+ 9905 1
= 15264 15250
spec 11784 112 11785
spec 15265 1 15266
subst 15263 15243 15235 15248 15267
= 15227 13
refl 740
law 15270
subst 15269 380 10554 10772 15271
subst 15228 15261 15235 15268 15272
subst 15228 15235 15236 15260 15273
subst 15234 193 5 13116 15274
subst 15228 135 17 15233 15275
mp 1264 15226 15276
intro 15277
mp 1305 1948 15278
intro 15279
gen 15280
mp 196 15225 15281
intro 15282
dne 15283
mp 1267 1948 15284
intro 15285
= 112 113
= 1 10758
refl 12338
law 15289
subst 15288 12338 17 12743 15290
subst 15287 0 1 13880 15291
subst 5902 25 5 1948 15292
mp 37 1948 15293
intro 15294
dne 15295
mp 1267 1948 15296
intro 15297
mp 192 15286 15298
intro 15299
dne 15300
mp 1267 1948 15301
intro 15302
gen 15303
mp 107 1948 15304
intro 15305
dne 15306
intro 15307
intro 15308
gen 15309
gen 15310
mp 211 15224 15311
intro 15312
= 8 168
imp 15314 89
all 15315
imp 15316 89
imp 238 15317
all 15318
imp 206 15319
all 15320
imp 97 89
imp 15322 14213
all 15323
ind 206
mp 97 1948 11384
intro 15326
dne 15327
intro 15328
gen 15329
mp 15324 15325 15330
= 25 380
imp 15332 89
all 15333
imp 15334 89
spec 175 1 1948
spec 174 17 15336
spec 14881 1 1948
= 637 6
imp 15339 89
all 15340
imp 15341 89
imp 710 15342
spec 175 17 1948
spec 15343 1 15344
mp 121 15345 1948
subst 5615 193 5 13116 15346
mp 1267 1948 15347
intro 15348
mp 369 15338 15349
mp 361 15337 15350
subst 14270 193 5 13116 15351
mp 15335 1948 15352
intro 15353
gen 15354
mp 196 15225 15355
intro 15356
dne 15357
mp 15317 1948 15358
intro 15359
spec 97 6 1948
subst 14197 0 1 13880 15361
mp 15317 1948 15362
intro 15363
mp 192 15360 15364
intro 15365
dne 15366
intro 15367
gen 15368
intro 15369
gen 15370
mp 15321 15331 15371
mp 207 15313 15372
intro 15373
imp 15174 89
= 6 193
imp 15376 89
all 15377
imp 15378 89
imp 15375 15379
imp 198 15380
all 15381
imp 15179 89
= 0 193
imp 15384 89
all 15385
imp 15386 89
imp 15383 15387
ind 198
mp 15179 1948 15183
intro 15390
dne 15391
intro 15392
mp 15388 15389 15393
= 193 193
spec 15377 1 1948
refl 193
law 15397
mp 15395 15396 15398
intro 15399
intro 15400
intro 15401
gen 15402
mp 15382 15394 15403
mp 199 15374 15404
intro 15405
mp 186 15210 1948
spec 110 1 1948
spec 109 5 15408
subst 5346 5 1 1948 5348
mp 4444 15409 15410
mp 204 15407 15411
mp 7750 7751 15412
intro 15413
intro 15414
gen 15415
gen 15416
mp 190 15406 15417
intro 15418
nz 1
law 15420
= 15172 12336
+ 1 6
= 15423 12368
= 6 0
imp 15424 15425
+ 1 168
= 15427 13
= 168 5
imp 15428 15429
all 15430
spec 46 193 1948
spec 15431 0 15432
spec 15426 5 15433
= 15191 1
= 1 12338
refl 12336
law 15437
subst 15436 12336 5 12342 15438
subst 12314 5 12336 15439 1948
+ 17 9924
= 15441 1
+ 17 313
= 15443 12324
spec 10014 51 10015
spec 15444 1 15445
subst 15442 11236 12311 12322 15446
= 15191 25
subst 15448 193 313 12382 15196
subst 15435 11235 12311 15447 15449
subst 15435 12311 7 12357 15450
subst 15435 7 12336 15440 15451
mp 15422 15434 15452
mp 15174 15421 15453
mp 89 1948 15454
intro 15455
gen 15456
mp 179 1948 15457
intro 15458
dne 15459
intro 15460
gen 15461
mp 182 15419 15462
intro 15463
spec 14554 1 1948
+ 380 5
= 15466 193
= 1 135
refl 25
law 15469
subst 15468 25 5 1948 15470
subst 5346 5 25 15471 5348
= 15466 1
+ 51 42
s 25
s 135
= 1 15476
= 15476 1
+ 42 51
+ 5 112
+ 15480 51
= 15481 1
+ 1 12315
spec 11237 17 11239
+ 1 12333
+ 5 10754
= 15486 8
refl 15485
law 15488
subst 15487 12333 12315 12738 15489
+ 15480 1
= 15491 10012
spec 22 17 9708
spec 15492 51 15493
subst 15482 15485 15483 15490 15494
subst 15482 15483 15474 15484 15495
s 42
= 1 15481
+ 42 0
s 15499
+ 15480 0
s 15501
= 15502 193
add0 42
law 15504
refl 15500
law 15506
subst 15503 15499 42 15505 15507
addS 42 0
law 15509
subst 15482 15500 15497 15508 15510
refl 15479
law 15512
subst 15498 15479 15497 15511 15513
= 15476 193
spec 7507 1 7508
refl 15475
law 15517
subst 15515 25 42 15516 15518
subst 15478 15497 15479 15514 15519
subst 15478 15479 15474 15496 15520
subst 15477 15475 15474 15521 15518
+ 10554 5
= 15523 1
+ 51 135
= 15525 313
refl 12324
law 15527
subst 15526 25 42 15516 15528
= 15261 15243
spec 11784 17 11785
spec 15530 1 15531
subst 15524 12324 15474 15529 15532
= 15466 13
refl 169
law 15535
subst 15534 168 12315 12753 15536
subst 15473 12323 15474 15533 15537
subst 15473 15474 15475 15522 15538
subst 15467 25 5 15472 15539
mp 170 15465 15540
intro 15541
mp 14556 1948 15542
intro 15543
gen 15544
mp 107 1948 15545
intro 15546
dne 15547
intro 15548
gen 15549
gen 15550
mp 176 15464 15551
intro 15552
spec 130 1 1948
+ 113 5
= 15555 18
= 10477 113
= 7311 112
imp 15557 15558
= 7189 8
= 7188 5
imp 15560 15561
all 15562
spec 40 113 1948
spec 15563 17 15564
spec 15559 5 15565
+ 7311 17
= 15567 1
+ 1 15480
+ 133 5
= 1 15570
= 15570 1
+ 17 127
+ 15573 5
= 15574 1
+ 5 7506
spec 32 112 10030
+ 17 7311
= 15578 25
refl 10012
law 15580
subst 15579 113 7506 15071 15581
+ 15573 1
+ 17 128
= 15583 15584
spec 9666 112 9667
spec 15585 1 15586
subst 15575 10012 15576 15582 15587
subst 15575 15576 15569 15577 15588
= 15570 13
spec 10161 5 10162
refl 159
law 15592
subst 15590 135 15480 15591 15593
subst 15572 15491 15569 15589 15594
subst 15571 159 15569 15595 15593
+ 7506 5
+ 14993 17
= 15598 1
+ 1 135
+ 5 133
= 15601 8
refl 15600
law 15603
subst 15602 135 15480 15591 15604
+ 14993 1
= 15606 10182
spec 22 112 9708
spec 15607 5 15608
subst 15599 15600 15569 15605 15609
= 15567 42
refl 15555
law 15612
subst 15611 113 7506 15071 15613
subst 15568 15597 15569 15610 15614
subst 15568 15569 159 15596 15615
subst 15568 159 18 1948 15616
mp 15556 15566 15617
mp 114 15554 15618
intro 15619
mp 132 1948 15620
intro 15621
gen 15622
mp 162 1948 15623
intro 15624
dne 15625
intro 15626
gen 15627
gen 15628
gen 15629
mp 167 15553 15630
intro 15631
* 446 112
+ 15633 1
= 15634 146
imp 15635 89
all 15636
imp 15637 89
* 590 127
+ 15639 1
= 15640 15633
imp 15641 89
all 15642
imp 15643 89
+ 3386 10262
+ 15633 15645
= 15646 146
spec 15642 15645 1948
+ 10410 64
+ 15639 15649
= 15650 3707
= 1 9557
refl 553
law 15653
subst 15652 553 127 1948 15654
subst 4748 127 553 15655 4888
* 9557 5
+ 10410 15657
+ 15639 15658
* 9557 1
= 15659 15660
= 1 7311
refl 113
law 15663
subst 15662 113 17 1948 15664
subst 5232 17 113 15665 5240
= 15659 1
+ 3386 10525
+ 4680 15668
+ 64 15669
* 553 113
* 9557 7311
= 1 15672
= 15672 1
+ 5 446
* 15675 7506
+ 17 590
* 15677 14993
= 15678 1
+ 64 3386
+ 4680 10525
+ 15680 15681
+ 3077 10410
* 127 590
+ 4369 15684
+ 15683 15685
= 15686 1
+ 3386 15681
+ 64 15688
+ 10410 15685
+ 3077 15690
= 15691 10428
+ 10410 9636
+ 4369 11769
= 15693 15694
spec 12797 4680 12798
spec 15695 10525 15696
refl 15689
law 15698
subst 15692 15688 15669 15697 15699
+ 15683 1
= 15701 15093
spec 10545 3386 10546
spec 15702 15681 15703
subst 15687 15689 15670 15700 15704
* 5 7506
* 446 7506
+ 15706 15707
* 17 14993
* 590 14993
+ 15709 15710
= 15711 1
+ 15680 15707
+ 15683 15710
= 15714 15701
= 15710 1
+ 9921 15633
+ 4377 15639
= 15718 1
+ 4680 15633
+ 4369 15639
= 15721 9636
spec 3684 112 3685
refl 15720
law 15724
subst 15722 15633 10525 15723 15725
+ 1 15639
= 15718 15727
refl 15717
law 15729
subst 15728 9921 4680 10246 15730
subst 15719 15720 15681 15726 15731
* 590 8
+ 4377 3657
= 15733 15734
* 597 8
+ 3717 3656
= 15736 15737
all 15738
spec 74 446 1948
spec 15739 1 15740
spec 15735 112 15741
subst 15716 15717 15681 15732 15742
refl 15713
law 15744
subst 15715 15707 15681 15743 15745
+ 1 15710
= 15711 15747
= 15709 1
+ 59 3386
+ 69 10410
= 15751 12617
refl 15750
law 15753
subst 15752 59 64 3402 15754
spec 9776 1 9777
spec 72 112 15756
subst 15749 15750 15680 15755 15757
refl 15708
law 15759
subst 15748 15706 15680 15758 15760
subst 15712 15713 15682 15746 15761
* 15677 1
+ 70 3657
= 15763 15764
* 135 1
+ 335 59
= 15766 15767
all 15768
spec 80 5 1948
spec 15769 446 15770
spec 15765 7506 15771
subst 15679 15708 15682 15762 15772
subst 15679 15682 15670 15705 15773
* 15675 113
* 15677 7311
= 15776 15763
refl 15775
law 15778
subst 15777 113 7506 15071 15779
* 1 7311
= 15672 15781
spec 3066 5 3067
refl 15671
law 15784
subst 15782 553 15675 15783 15785
subst 15674 15775 15676 15780 15786
subst 15674 15676 15670 15774 15787
subst 15673 15671 15670 15788 15785
+ 4680 3386
+ 64 15790
+ 10525 15791
+ 4369 10410
+ 3077 15793
+ 15684 15794
= 15795 1
+ 10525 15790
+ 64 15797
+ 15684 15793
+ 3077 15799
= 15800 10428
= 15799 1
+ 10525 3386
+ 4680 15803
+ 15684 10410
+ 4369 15805
= 15806 9636
+ 15684 1
+ 1 15684
= 15808 15809
spec 15 10525 1948
spec 15810 3386 15811
refl 15804
law 15813
subst 15807 15803 15668 15812 15814
+ 15684 9636
+ 4369 15808
= 15816 15817
* 446 597
+ 15819 8
+ 15819 1
+ 5 15821
= 15820 15822
all 15823
spec 34 10525 1948
spec 15824 4680 15825
spec 15818 3386 15826
subst 15802 15804 15669 15815 15827
refl 15798
law 15829
subst 15801 15797 15669 15828 15830
+ 15684 10428
+ 3077 15808
= 15832 15833
spec 15824 64 15825
spec 15834 15790 15835
subst 15796 15798 15670 15831 15836
* 553 1
+ 3386 15838
+ 10525 15839
+ 15684 15658
= 15841 15808
= 15658 1
+ 64 4680
+ 3386 15844
+ 3077 4369
+ 10410 15846
= 15847 1
+ 3386 4680
+ 64 15849
+ 10410 4369
+ 3077 15851
= 15852 10428
spec 12618 4680 12619
refl 15850
law 15855
subst 15853 15849 15790 15854 15856
spec 15094 4680 15095
subst 15848 15850 15791 15857 15858
= 15658 11769
= 15657 1
* 15675 1
* 15677 5
= 15863 1
+ 59 9921
+ 69 4377
= 15866 1
+ 64 9921
+ 3077 4377
= 15869 10428
refl 15868
law 15871
subst 15870 9921 4680 10246 15872
= 15866 10250
refl 15865
law 15875
subst 15874 59 64 3402 15876
subst 15867 15868 15844 15873 15877
spec 15765 1 15771
subst 15864 15865 15844 15878 15879
= 15657 64
refl 15838
law 15882
subst 15881 553 15675 15783 15883
subst 15861 15862 15844 15880 15884
refl 15839
law 15886
subst 15860 15838 15844 15885 15887
subst 15843 15845 15791 15859 15888
refl 15840
law 15890
subst 15842 15839 15791 15889 15891
+ 1 15658
= 15659 15893
+ 15633 15839
refl 15895
law 15896
subst 15894 15633 10525 15723 15897
subst 15667 15840 15792 15892 15898
subst 15667 15792 15670 15837 15899
subst 15667 15670 15671 15789 15900
subst 15661 113 17 15666 15901
subst 15651 553 127 15656 15902
mp 15647 15648 15903
intro 15904
mp 15644 1948 15905
intro 15906
gen 15907
mp 116 1948 15908
intro 15909
dne 15910
mp 15638 1948 15911
intro 15912
gen 15913
mp 131 1948 15914
intro 15915
dne 15916
intro 15917
intro 15918
gen 15919
gen 15920
gen 15921
gen 15922
mp 158 15632 15923
intro 15924
+ 1177 1
= 15926 133
imp 15927 89
all 15928
imp 15929 89
+ 3521 1
= 15931 1177
imp 15932 89
all 15933
imp 15934 89
+ 1177 8
= 15936 133
spec 15933 8 1948
+ 3521 18
= 15939 7506
+ 9557 1
= 15939 15941
= 15939 1
+ 112 446
+ 5 15944
+ 1 15945
+ 553 113
+ 9557 7311
= 1 15948
= 15948 1
+ 15675 7506
+ 15677 14993
= 15952 1
+ 1 15944
+ 5 15954
spec 32 15944 10030
+ 446 7506
+ 5 15957
+ 590 14993
+ 17 15959
= 15960 25
= 15959 1
+ 1 1177
+ 5 3521
= 15964 8
spec 3066 112 3067
refl 15963
law 15967
subst 15965 1177 15944 15966 15968
+ 590 8
+ 5 1030
= 15970 15971
+ 597 8
+ 5 2519
= 15973 15974
all 15975
spec 34 446 1948
spec 15976 1 15977
spec 15972 112 15978
subst 15962 15963 15954 15969 15979
refl 15958
law 15981
subst 15961 15957 15954 15980 15982
+ 15677 1
+ 17 1030
= 15984 15985
spec 9666 446 9667
spec 15986 7506 15987
subst 15953 15958 15955 15983 15988
subst 15953 15955 15946 15956 15989
+ 15675 113
+ 15677 7311
= 15992 15984
refl 15991
law 15994
subst 15993 113 7506 15071 15995
+ 1 7311
= 15948 15997
refl 15947
law 15999
subst 15998 553 15675 15783 16000
subst 15950 15991 15951 15996 16001
subst 15950 15951 15946 15990 16002
subst 15949 15947 15946 16003 16000
+ 15944 13
+ 127 590
+ 16006 9717
= 16007 1
+ 1 15675
+ 112 16009
+ 5 15677
+ 127 16011
= 16012 1
+ 112 15675
+ 1 16014
+ 127 15677
+ 5 16016
= 16017 8
+ 127 25
= 16019 15584
spec 10173 5 10174
spec 16020 446 16021
refl 16015
law 16023
subst 16018 16014 15945 16022 16024
spec 10183 15675 10184
subst 16013 16015 15946 16025 16026
+ 446 13
+ 112 16028
+ 590 9717
+ 127 16030
= 16031 128
= 16030 1
+ 1 553
+ 5 9557
= 16035 8
refl 16034
law 16037
subst 16036 553 15675 15783 16038
spec 15972 5 15978
subst 16033 16034 16009 16039 16040
refl 16029
law 16042
subst 16032 16028 16009 16041 16043
+ 16006 1
+ 127 1030
= 16045 16046
+ 553 1
= 16048 10170
all 16049
spec 23 112 1948
spec 16050 446 16051
spec 16047 13 16052
subst 16008 16029 16010 16044 16053
subst 16008 16010 15946 16027 16054
+ 15944 8
+ 16006 18
= 16057 16045
refl 16056
law 16059
subst 16058 8 13 9972 16060
+ 1 18
= 15939 16062
refl 15936
law 16064
subst 16063 1177 15944 15966 16065
subst 15943 16056 16005 16061 16066
subst 15943 16005 15946 16055 16067
subst 15943 15946 15947 16004 16068
subst 15942 113 17 15666 16069
subst 15940 553 127 15656 16070
mp 15937 15938 16071
intro 16072
mp 15935 1948 16073
intro 16074
gen 16075
mp 116 1948 16076
intro 16077
dne 16078
mp 15930 1948 16079
intro 16080
gen 16081
mp 131 1948 16082
intro 16083
dne 16084
intro 16085
intro 16086
gen 16087
gen 16088
gen 16089
gen 16090
mp 145 15925 16091
intro 16092
= 10181 17
spec 14469 8 1948
+ 446 18
= 16096 1
= 16096 13
= 1 7188
subst 16099 7311 112 1948 7318
refl 112
law 16101
subst 11571 112 7311 16100 16102
+ 1 14993
+ 7188 5
= 1 16105
= 16105 1
+ 7503 5
= 16108 1
+ 5 4863
spec 32 127 10030
+ 17 553
= 16112 25
spec 9937 1 9938
refl 10182
law 16115
subst 16113 128 4863 16114 16116
+ 7503 1
+ 17 1721
= 16118 16119
spec 9666 127 9667
spec 16120 1 16121
subst 16109 10182 16110 16117 16122
subst 16109 16110 16104 16111 16123
= 16105 13
spec 9937 5 9938
refl 10477
law 16127
subst 16125 7311 14993 16126 16128
subst 16107 15606 16104 16124 16129
subst 16106 10477 16104 16130 16128
+ 127 13
+ 446 9717
= 16133 1
+ 5 7188
= 16135 8
refl 15997
law 16137
subst 16136 7311 14993 16126 16138
all 15972
spec 34 127 1948
spec 16140 1 16141
spec 10172 5 16142
subst 16134 15997 16104 16139 16143
= 16096 1721
refl 10181
law 16146
subst 16145 8 13 9972 16147
subst 16097 16132 16104 16144 16148
subst 16097 16104 10477 16131 16149
subst 16098 7311 112 16103 16150
subst 16097 113 17 15666 16151
mp 16094 16095 16152
intro 16153
mp 14471 1948 16154
intro 16155
gen 16156
mp 116 1948 16157
intro 16158
dne 16159
mp 9233 1948 16160
intro 16161
gen 16162
mp 116 1948 16163
intro 16164
dne 16165
intro 16166
intro 16167
gen 16168
gen 16169
gen 16170
mp 126 16093 16171
intro 16172
= 12336 1
spec 106 0 1948
= 12338 1
subst 16176 5 1 1948 12342
mp 16174 16175 16177
intro 16178
intro 16179
gen 16180
gen 16181
mp 111 16173 16182
intro 16183
= 12363 193
spec 100 51 1948
= 1 6
subst 16187 193 313 12382 15398
subst 12367 313 193 16188 12365
mp 16185 16186 16189
intro 16190
gen 16191
mp 103 16184 16192
intro 16193
spec 95 1 1948
spec 3 1 1948
mp 3 16195 16196
intro 16197
gen 16198
mp 98 16194 16199
intro 16200
= 12368 1
spec 90 0 1948
mp 16202 16203 12372
intro 16204
gen 16205
mp 93 16201 16206
intro 16207
* 69 193
* 17 221
= 16209 16210
imp 84 16211
all 16212
* 59 0
* 1 0
* 5 16215
= 16214 16216
ind 84
* 69 0
= 16219 1
* 5 0
* 17 0
= 16222 70
= 1 16221
mul0 1
law 16225
refl 16215
law 16227
subst 16224 16215 0 16226 16228
refl 16221
law 16230
subst 16223 0 16215 16229 16231
= 1 16222
mul0 5
law 16234
subst 16233 16221 0 16235 16231
subst 3609 16221 16216 16232 16236
mul0 59
law 16238
subst 16220 0 16216 16237 16239
mp 16217 16218 16240
* 430 6
= 16242 1
+ 82 69
* 430 5
+ 16245 430
= 16246 1
+ 83 69
+ 13039 430
= 16249 1
+ 59 5
* 17 16251
+ 69 17
* 112 16253
= 16254 335
= 1 14967
mulS 5 1
law 16257
refl 221
law 16259
subst 16256 221 16251 16258 16260
refl 16252
law 16262
subst 16255 16251 221 16261 16263
= 1 16254
+ 69 1
* 112 16266
+ 13039 335
= 16267 16268
spec 10613 59 10614
spec 16269 5 16270
subst 16265 16252 16248 16271 16263
subst 16250 16252 16210 16264 16272
= 16246 12120
refl 16244
law 16275
subst 16274 82 83 1948 16276
subst 16247 16248 16210 16273 16277
mulS 69 1
law 16279
subst 16243 16244 16210 16278 16280
intro 16281
gen 16282
mp 16213 16241 16283
gen 16284
gen 16285
mp 87 16208 16286
intro 16287
* 1947 5
= 16289 1
* 1 18
* 5 1947
= 16292 1
+ 3399 64
+ 3386 3077
= 16295 1
+ 70 64
+ 148 3077
+ 148 1
= 16298 16299
spec 66 1 1948
spec 65 5 16301
refl 16297
law 16303
subst 16300 64 59 16302 16304
= 16295 15047
spec 65 17 16301
refl 16294
law 16308
subst 16306 3399 70 16307 16309
subst 16296 16297 77 16305 16310
* 5 113
+ 3386 59
= 16312 16313
spec 73 17 9813
spec 16314 5 16315
subst 16293 16294 77 16311 16316
* 1947 1
* 1 1947
= 16318 16319
spec 66 18 1948
spec 16320 1 16321
subst 16290 16291 77 16317 16322
gen 16323
gen 16324
gen 16325
mp 81 16288 16326
intro 16327
* 17 15172
+ 69 220
= 16329 16330
imp 72 16331
all 16332
* 5 12368
+ 59 16221
= 16334 16335
ind 72
* 17 12336
= 16338 1
= 69 1
+ 59 0
+ 69 0
= 16342 16266
refl 16341
law 16344
subst 16343 0 16221 16236 16345
= 1 16342
add0 59
law 16348
subst 16347 16341 59 16349 16345
subst 16340 16341 16335 16346 16350
= 16338 70
refl 16334
law 16353
subst 16352 12368 1 12372 16354
subst 16339 59 16335 16351 16355
mp 16336 16337 16356
* 112 15191
= 16358 1
* 17 9
* 112 15189
= 16361 1
+ 68 17
* 112 18
+ 16364 112
= 16365 1
+ 71 17
+ 430 148
+ 16368 112
= 16369 1
+ 70 17
+ 69 16371
+ 148 112
+ 430 16373
+ 430 1
= 16374 16375
mulS 17 1
law 16377
subst 14887 220 16371 16378 14889
refl 16372
law 16380
subst 16376 16371 220 16379 16381
+ 16368 1
+ 430 16299
= 16383 16384
+ 4560 5
+ 16386 1
+ 4560 8
= 16387 16388
all 16389
spec 23 69 1948
spec 16390 70 16391
spec 16385 17 16392
subst 16370 16372 16330 16382 16393
= 16365 7506
refl 16363
law 16396
subst 16395 68 71 1948 16397
subst 16366 16367 16330 16394 16398
mulS 17 8
law 16400
subst 16362 16363 16330 16399 16401
= 16358 335
refl 16329
law 16404
subst 16403 15172 9 15194 16405
subst 16359 16360 16330 16402 16406
intro 16407
gen 16408
mp 16333 16357 16409
gen 16410
gen 16411
mp 75 16328 16412
intro 16413
= 221 13900
imp 65 16415
all 16416
= 16215 48
ind 65
= 16221 1
* 0 5
= 1 16421
spec 49 1 1948
refl 48
law 16424
subst 16422 48 0 16423 16425
subst 16420 0 48 16426 16226
mp 16418 16419 16427
= 14967 1
= 16253 1
+ 64 5
= 1 6651
spec 62 1 1948
spec 61 5 16433
refl 13900
law 16435
subst 16432 13900 16431 16434 16436
= 16253 42
refl 16251
law 16439
subst 16438 59 64 1948 16440
subst 16430 16431 13900 16437 16441
subst 16429 16251 13900 16442 16258
intro 16443
gen 16444
mp 16417 16428 16445
gen 16446
mp 67 16414 16447
intro 16448
* 6 193
+ 221 193
= 16450 16451
imp 61 16452
all 16453
+ 16215 0
= 14023 16455
ind 61
= 14027 1
+ 16221 0
= 1 16459
add0 16215
law 16461
refl 16455
law 16463
subst 16460 16455 16215 16462 16464
subst 3609 16215 16455 16465 16229
subst 16458 0 16455 16466 14031
mp 16456 16457 16467
* 168 6
= 16469 1
+ 278 168
= 16471 1
+ 60 6
+ 69 5
+ 16474 168
= 16475 1
+ 60 5
s 16477
+ 16474 17
s 16479
= 16480 1
+ 16251 1
s 16482
+ 16253 5
s 16484
= 16485 1
+ 16251 193
+ 16253 6
= 16488 15423
refl 16487
law 16490
subst 16489 16251 221 16261 16491
= 1 16488
addS 16251 1
law 16494
subst 16493 16487 16483 16495 16491
subst 16486 16487 16451 16492 16496
= 16480 193
+ 16474 1
+ 16266 5
= 16499 16500
+ 523 1
+ 16375 5
= 16502 16503
all 16504
spec 29 59 1948
spec 16505 1 16506
spec 16501 5 16507
refl 16478
law 16509
subst 16498 16477 16482 16508 16510
subst 16481 16483 16451 16497 16511
addS 60 5
law 16513
subst 16476 16478 16451 16512 16514
= 16471 15427
subst 16516 58 60 1948 14151
subst 16472 16473 16451 16515 16517
mulS 6 1
law 16519
subst 16470 14149 16451 16518 16520
intro 16521
gen 16522
mp 16454 16468 16523
gen 16524
mp 63 16449 16525
intro 16526
* 51 193
= 16528 193
imp 56 16529
all 16530
* 51 0
= 16532 0
ind 56
mul0 51
law 16535
mp 16533 16534 16536
* 51 6
= 16538 1
+ 55 51
+ 244 51
= 16541 1
+ 55 0
s 16543
+ 244 0
s 16545
= 16546 1
s 55
= 245 193
refl 16548
law 16550
subst 16549 55 1 1948 16551
= 16546 193
add0 55
law 16554
refl 16544
law 16556
subst 16553 16543 55 16555 16557
subst 16547 16548 193 16552 16558
addS 55 0
law 16560
subst 16542 16544 193 16559 16561
mulS 51 1
law 16563
subst 16539 16540 193 16562 16564
intro 16565
gen 16566
mp 16531 16537 16567
mp 57 16527 16568
intro 16569
= 9759 1
+ 16215 1
+ 16221 5
= 16573 1
= 16573 13
refl 16572
law 16576
subst 16575 16215 0 16226 16577
subst 16574 2 1 16196 16578
mulS 1 0
law 16580
subst 16571 16572 1 16579 16581
gen 16582
mp 54 16570 16583
intro 16584
* 0 193
= 16586 0
imp 49 16587
all 16588
* 0 0
= 16590 0
ind 49
mul0 0
law 16593
mp 16591 16592 16594
* 0 6
= 16596 1
+ 48 0
+ 16421 0
= 16599 1
add0 48
law 16601
subst 16600 48 0 1948 16602
mulS 0 1
law 16604
subst 16597 16598 0 16603 16605
intro 16606
gen 16607
mp 16589 16595 16608
mp 50 16585 16609
intro 16610
= 113 25
imp 16612 3596
= 128 8
imp 16614 14900
all 16615
spec 40 17 1948
spec 16616 5 16617
spec 16613 1 16618
= 135 1
= 15480 1
spec 14 5 12364
subst 16621 13 8 16622 1948
subst 16620 42 8 16623 15516
mp 36 16619 16624
intro 16625
gen 16626
gen 16627
gen 16628
mp 47 16611 16629
intro 16630
+ 17 193
= 16632 15172
imp 16633 37
imp 38 16634
all 16635
= 12336 12368
imp 16637 104
ind 38
subst 16176 12368 1 12372 1948
subst 1710 12336 1 16640 15439
intro 16641
mp 16638 16639 16642
= 15475 9
inj 25 8
law 16645
+ 112 6
= 16647 1
subst 16648 15172 9 15194 1948
= 1 16647
addS 17 1
law 16651
refl 16632
law 16653
subst 16650 16632 15475 16652 16654
subst 15478 16632 9 16649 16655
mp 16644 16646 16656
mp 36 1948 16657
intro 16658
intro 16659
gen 16660
mp 16636 16643 16661
gen 16662
gen 16663
mp 41 16631 16664
intro 16665
+ 112 18
= 16667 1
+ 1947 5
= 16669 1
+ 9717 1
+ 17 112
+ 16672 1
= 16673 10455
spec 9666 17 9667
spec 16674 1 16675
= 16669 13
spec 7507 5 7508
refl 19
law 16679
subst 16677 18 9717 16678 16680
subst 16670 16671 31 16676 16681
= 1 16669
+ 1947 1
= 16684 10454
spec 10479 5 10480
spec 16685 1 16686
subst 16683 19 20 16687 16680
subst 16668 19 31 16682 16688
gen 16689
gen 16690
gen 16691
mp 35 16666 16692
intro 16693
+ 17 13
+ 135 17
= 1 16696
spec 10479 1 10480
spec 9665 5 16698
refl 26
law 16700
subst 16697 26 16695 16699 16701
= 16667 113
refl 20
law 16704
subst 16703 8 13 9972 16705
subst 16668 16695 26 16702 16706
subst 16670 20 26 16707 16687
gen 16708
gen 16709
gen 16710
mp 30 16694 16711
intro 16712
+ 18 193
+ 17 15172
= 16714 16715
imp 21 16716
all 16717
+ 8 0
+ 5 12368
= 16719 16720
ind 21
+ 18 0
= 16723 1
= 18 25
= 1 12336
refl 12368
law 16727
subst 16726 12368 1 12372 16728
refl 8
law 16730
subst 16725 1 12368 16729 16731
add0 8
law 16733
subst 16724 8 16720 16732 16734
mp 16721 16722 16735
+ 1947 6
= 16737 1
s 19
s 16669
= 16740 1
s 20
s 16667
= 16743 1
+ 17 9
+ 112 15189
= 16746 113
refl 16745
law 16748
subst 16747 9 15172 15197 16749
= 1 16746
addS 17 8
law 16752
subst 16751 16745 16742 16753 16749
subst 16744 16745 16715 16750 16754
= 16740 193
refl 16739
law 16757
subst 16756 19 20 1948 16758
subst 16741 16742 16715 16755 16759
addS 18 1
law 16761
subst 16738 16739 16715 16760 16762
intro 16763
gen 16764
mp 16718 16736 16765
gen 16766
gen 16767
mp 24 16713 16768
intro 16769
= 15172 12306
imp 14 16771
all 16772
= 12368 2
ind 14
+ 0 5
= 1 16776
refl 2
law 16778
subst 16777 2 1 16196 16779
subst 16174 1 2 16780 12372
mp 16774 16775 16781
s 13
= 1 12309
spec 11 1 1948
spec 10 5 16785
subst 16784 12306 16783 16786 12384
= 15189 193
refl 9
law 16789
subst 16788 8 13 1948 16790
subst 15190 16783 12306 16787 16791
subst 15435 9 12306 16792 15194
intro 16793
gen 16794
mp 16773 16782 16795
gen 16796
mp 16 16770 16797
intro 16798
+ 6 193
s 15172
= 16800 16801
imp 10 16802
all 16803
+ 193 0
= 16805 12369
ind 10
+ 6 0
= 16808 1
subst 15376 1 12368 16729 15398
add0 193
law 16811
subst 16809 193 12369 16810 16812
mp 16806 16807 16813
+ 168 6
= 16815 1
s 7
s 12312
= 16818 1
s 9
s 15189
= 16821 193
refl 16820
law 16823
subst 16822 9 15172 15197 16824
= 16818 193
refl 16817
law 16827
subst 16826 7 9 1948 16828
subst 16819 16820 16801 16825 16829
addS 6 1
law 16831
subst 16816 16817 16801 16830 16832
intro 16833
gen 16834
mp 16804 16814 16835
gen 16836
mp 12 16799 16837
intro 16838
+ 0 193
= 16840 193
imp 3 16841
all 16842
+ 0 0
= 16844 0
ind 3
add0 0
law 16847
mp 16845 16846 16848
+ 0 6
= 16850 1
s 2
s 16776
= 16853 193
refl 16852
law 16855
subst 16854 2 1 1948 16856
addS 0 1
law 16858
subst 16851 16852 193 16857 16859
intro 16860
gen 16861
mp 16843 16849 16862
mp 4 16839 16863"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, (((n0 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n0 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n2) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ (n0 + n1)) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = (n0 + n1)) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = (n0 + n1)) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (n0 + n1)) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n2 = n3))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n0)) → (n2 = 0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n0 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n2) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ (n0 + n1)) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = (n0 + n1))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = (n0 + n1)) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (n0 + n1))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ (n0 + n1)) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (n0 + n1)) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → (n2 = n3))))))) :=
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
