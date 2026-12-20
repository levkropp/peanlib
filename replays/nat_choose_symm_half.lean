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
s 1
v n3
* 2 3
+ 4 1
s 5
v n0
+ 6 7
+ 3 1
= 8 9
bot
imp 10 11
all 12
imp 13 11
v n1
= 15 0
imp 14 16
+ 9 7
= 18 5
imp 19 11
all 20
imp 21 11
v n6
+ 23 1
+ 24 3
* 2 23
+ 26 1
= 25 27
+ 2 7
* 1 15
s 30
= 29 31
imp 32 11
all 33
imp 34 11
v n2
* 7 31
+ 37 1
= 36 38
imp 39 11
all 40
imp 41 11
imp 42 11
imp 35 43
imp 44 11
s 36
+ 46 7
v n11
* 2 48
+ 49 1
= 47 50
imp 51 11
all 52
imp 53 11
s 15
+ 55 7
* 46 3
s 57
= 56 58
imp 59 11
all 60
imp 61 11
v n4
* 7 58
+ 64 15
= 63 65
imp 66 11
all 67
imp 68 11
imp 69 11
imp 62 70
imp 71 11
* 46 15
s 73
+ 74 7
s 46
* 76 3
s 77
= 75 78
imp 79 11
all 80
imp 81 11
* 7 78
+ 83 73
= 63 84
imp 85 11
all 86
imp 87 11
imp 88 11
imp 82 89
imp 90 11
imp 72 91
imp 54 92
all 93
all 94
v n5
s 96
+ 97 7
v n9
* 2 99
+ 100 1
s 101
* 102 15
s 103
= 98 104
imp 105 11
all 106
imp 107 11
* 7 104
+ 109 96
= 36 110
imp 111 11
all 112
imp 113 11
imp 114 11
imp 108 115
imp 116 11
imp 117 11
imp 95 118
imp 119 11
imp 120 11
imp 45 121
imp 122 11
imp 123 11
all 124
imp 125 11
imp 126 11
all 127
imp 128 11
+ 48 1
= 47 130
imp 131 11
all 132
imp 133 11
imp 134 92
all 135
all 136
s 63
+ 138 7
+ 99 1
s 140
* 141 15
s 142
= 139 143
imp 144 11
all 145
imp 146 11
* 7 143
+ 148 63
= 36 149
imp 150 11
all 151
imp 152 11
imp 153 11
imp 147 154
imp 155 11
imp 156 11
imp 137 157
imp 158 11
imp 159 11
imp 45 160
imp 161 11
imp 162 11
all 163
imp 164 11
imp 165 11
all 166
imp 167 11
v n8
= 47 169
imp 170 11
all 171
imp 172 11
imp 173 92
all 174
all 175
s 3
+ 177 7
s 23
* 179 15
s 180
= 178 181
imp 182 11
all 183
imp 184 11
* 7 181
+ 186 3
= 36 187
imp 188 11
all 189
imp 190 11
imp 191 11
imp 185 192
imp 193 11
imp 194 11
imp 176 195
imp 196 11
imp 197 11
imp 45 198
imp 199 11
imp 200 11
all 201
imp 202 11
imp 203 11
all 204
imp 205 11
* 15 7
* 207 96
= 208 36
imp 209 11
imp 206 210
imp 211 11
imp 212 11
imp 168 213
imp 214 11
imp 215 11
imp 129 216
imp 217 11
imp 218 11
imp 28 219
imp 220 11
imp 221 11
all 222
imp 223 11
imp 224 11
all 225
imp 226 11
imp 227 11
all 228
imp 229 11
imp 230 11
all 231
imp 232 11
imp 22 233
imp 234 11
imp 17 235
imp 236 11
= 8 3
imp 238 11
all 239
imp 240 11
= 7 0
imp 241 242
+ 3 7
= 244 5
imp 245 11
all 246
imp 247 11
+ 23 3
= 249 27
= 47 48
imp 251 11
all 252
imp 253 11
imp 254 92
all 255
all 256
s 99
* 258 15
s 259
= 139 260
imp 261 11
all 262
imp 263 11
* 7 260
+ 265 63
= 36 266
imp 267 11
all 268
imp 269 11
imp 270 11
imp 264 271
imp 272 11
imp 273 11
imp 257 274
imp 275 11
imp 276 11
imp 45 277
imp 278 11
imp 279 11
all 280
imp 281 11
imp 282 11
all 283
imp 284 11
* 207 63
= 286 36
imp 287 11
imp 206 288
imp 289 11
imp 290 11
imp 285 291
imp 292 11
imp 293 11
imp 129 294
imp 295 11
imp 296 11
imp 250 297
imp 298 11
imp 299 11
all 300
imp 301 11
imp 302 11
all 303
imp 304 11
imp 305 11
all 306
imp 307 11
imp 308 11
all 309
imp 310 11
imp 248 311
imp 312 11
imp 243 313
imp 314 11
= 15 7
imp 315 316
imp 237 317
all 318
all 319
all 320"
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
* 242 112
+ 1484 51
s 1485
+ 1486 1
= 1487 112
imp 1488 89
all 1489
imp 1490 89
imp 1491 191
= 113 1485
imp 1493 89
all 1494
imp 1495 89
* 242 590
+ 1497 51
= 1312 1498
* 242 1179
+ 1500 51
= 169 1501
imp 1502 89
all 1503
imp 1504 89
imp 1505 297
all 1506
all 1507
* 242 798
+ 1509 51
s 1510
* 1511 5
s 1512
= 1046 1513
imp 1514 89
all 1515
imp 1516 89
* 1 1513
+ 1518 446
= 17 1519
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
imp 1517 1524
imp 1525 89
imp 1526 89
imp 1508 1527
imp 1528 89
imp 1529 89
imp 258 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 1538 1406
imp 1539 89
imp 1540 89
imp 1499 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1496 1555
imp 1556 89
imp 1492 1557
imp 1558 89
imp 1491 1306
imp 1538 1381
imp 1561 89
imp 1562 89
imp 1499 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
imp 1496 1577
imp 1578 89
imp 1560 1579
imp 1580 89
* 242 127
+ 1582 51
s 1583
+ 1584 1
= 1585 127
imp 1586 89
all 1587
imp 1588 89
= 17 0
imp 1589 1590
= 128 1583
imp 1592 89
all 1593
imp 1594 89
+ 597 112
* 242 597
+ 1597 51
= 1596 1598
* 242 1084
+ 1600 51
= 169 1601
imp 1602 89
all 1603
imp 1604 89
imp 1605 297
all 1606
all 1607
* 242 1036
+ 1609 51
s 1610
* 1611 5
s 1612
= 1046 1613
imp 1614 89
all 1615
imp 1616 89
* 1 1613
+ 1618 446
= 17 1619
imp 1620 89
all 1621
imp 1622 89
imp 1623 89
imp 1617 1624
imp 1625 89
imp 1626 89
imp 1608 1627
imp 1628 89
imp 1629 89
imp 258 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
= 637 1323
imp 1639 89
all 1640
imp 1641 89
+ 1328 127
= 17 1643
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
imp 1642 1648
imp 1649 89
imp 1650 89
imp 1320 1651
imp 1652 89
imp 1653 89
imp 258 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 1659 89
all 1660
imp 1661 89
* 59 590
= 1663 17
imp 1664 89
imp 1146 1665
imp 1666 89
imp 1667 89
imp 1662 1668
imp 1669 89
imp 1670 89
imp 1638 1671
imp 1672 89
imp 1673 89
imp 1599 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1595 1688
imp 1689 89
imp 1591 1690
imp 1691 89
imp 1589 191
imp 1662 1272
imp 1694 89
imp 1695 89
imp 1638 1696
imp 1697 89
imp 1698 89
imp 1599 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 89
all 1708
imp 1709 89
imp 1710 89
all 1711
imp 1712 89
imp 1595 1713
imp 1714 89
imp 1693 1715
imp 1716 89
= 17 1
imp 1717 1718
imp 1692 1719
* 242 446
+ 1721 51
s 1722
+ 1723 1
= 1724 446
imp 1725 89
all 1726
imp 1727 89
imp 1728 1306
+ 446 1
= 1730 1722
imp 1731 89
all 1732
imp 1733 89
+ 765 112
* 242 765
+ 1736 51
= 1735 1737
* 242 1047
+ 1739 51
= 169 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 297
all 1745
all 1746
s 1501
* 1748 5
s 1749
= 1046 1750
imp 1751 89
all 1752
imp 1753 89
* 1 1750
+ 1755 446
= 17 1756
imp 1757 89
all 1758
imp 1759 89
imp 1760 89
imp 1754 1761
imp 1762 89
imp 1763 89
imp 1747 1764
imp 1765 89
imp 1766 89
imp 258 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
= 169 1047
imp 1776 89
all 1777
imp 1778 89
imp 1779 297
all 1780
all 1781
s 1179
* 1783 5
s 1784
= 637 1785
imp 1786 89
all 1787
imp 1788 89
* 1 1785
+ 1790 127
= 17 1791
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
imp 1789 1796
imp 1797 89
imp 1798 89
imp 1782 1799
imp 1800 89
imp 1801 89
imp 258 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
imp 1807 89
all 1808
imp 1809 89
imp 1810 1378
imp 1811 89
imp 1812 89
imp 1775 1813
imp 1814 89
imp 1815 89
imp 1738 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1827 89
all 1828
imp 1829 89
imp 1734 1830
imp 1831 89
imp 1729 1832
imp 1833 89
imp 1728 191
imp 1810 1272
imp 1836 89
imp 1837 89
imp 1775 1838
imp 1839 89
imp 1840 89
imp 1738 1841
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1849 89
all 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1734 1855
imp 1856 89
imp 1835 1857
imp 1858 89
imp 1859 104
imp 1834 1860
all 1861
s 1498
+ 1863 1
= 1864 112
imp 1865 89
all 1866
imp 1867 89
imp 1868 1306
= 113 1498
imp 1870 89
all 1871
imp 1872 89
= 1312 1510
* 242 1076
+ 1875 51
= 169 1876
imp 1877 89
all 1878
imp 1879 89
imp 1880 297
all 1881
all 1882
s 1601
* 1884 5
s 1885
= 1046 1886
imp 1887 89
all 1888
imp 1889 89
* 1 1886
+ 1891 446
= 17 1892
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
imp 1890 1897
imp 1898 89
imp 1899 89
imp 1883 1900
imp 1901 89
imp 1902 89
imp 258 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 1381
imp 1912 89
imp 1913 89
imp 1874 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
all 1926
imp 1927 89
imp 1873 1928
imp 1929 89
imp 1869 1930
imp 1931 89
imp 1868 191
imp 1911 1406
imp 1934 89
imp 1935 89
imp 1874 1936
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
imp 1873 1950
imp 1951 89
imp 1933 1952
imp 1953 89
imp 1954 104
imp 1932 1955
all 1956
all 1957
* 242 17
+ 1959 51
hyp
spec 1432 1960 1961
spec 1958 17 1962
spec 1862 5 1963
spec 1720 1 1964
+ 112 51
= 1487 1966
imp 1967 89
all 1968
imp 1969 89
imp 1970 1306
+ 1966 1
= 1972 1485
imp 1973 89
all 1974
imp 1975 89
+ 590 51
+ 1977 112
= 1978 1498
+ 1179 51
= 169 1980
imp 1981 89
all 1982
imp 1983 89
imp 1984 297
all 1985
all 1986
+ 798 51
s 1988
* 1989 5
s 1990
= 637 1991
imp 1992 89
all 1993
imp 1994 89
* 1 1991
+ 1996 127
= 17 1997
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
imp 1995 2002
imp 2003 89
imp 2004 89
imp 1987 2005
imp 2006 89
imp 2007 89
imp 258 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 1378
imp 2017 89
imp 2018 89
imp 1538 2019
imp 2020 89
imp 2021 89
imp 1979 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
all 2034
imp 2035 89
imp 1976 2036
imp 2037 89
imp 1971 2038
imp 2039 89
+ 17 51
+ 2041 17
= 2042 1960
+ 1966 112
= 2044 1485
+ 127 51
= 1585 2046
imp 2047 89
all 2048
imp 2049 89
imp 2050 191
+ 2046 1
= 2052 1583
imp 2053 89
all 2054
imp 2055 89
+ 597 51
+ 2057 112
= 2058 1598
+ 1084 51
= 169 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 297
all 2065
all 2066
+ 1036 51
s 2068
* 2069 5
s 2070
= 637 2071
imp 2072 89
all 2073
imp 2074 89
* 1 2071
+ 2076 127
= 17 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2075 2082
imp 2083 89
imp 2084 89
imp 2067 2085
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
imp 2096 1272
imp 2097 89
imp 2098 89
imp 1638 2099
imp 2100 89
imp 2101 89
imp 2059 2102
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
imp 2113 89
all 2114
imp 2115 89
imp 2056 2116
imp 2117 89
imp 2051 2118
imp 2119 89
imp 2120 1717
imp 2045 2121
+ 2046 5
= 2123 1583
+ 446 51
= 1724 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 191
+ 2125 1
= 2131 1722
imp 2132 89
all 2133
imp 2134 89
+ 765 51
+ 2136 112
= 2137 1737
+ 1047 51
= 169 2139
imp 2140 89
all 2141
imp 2142 89
imp 2143 297
all 2144
all 2145
s 1980
* 2147 5
s 2148
= 637 2149
imp 2150 89
all 2151
imp 2152 89
* 1 2149
+ 2154 127
= 17 2155
imp 2156 89
all 2157
imp 2158 89
imp 2159 89
imp 2153 2160
imp 2161 89
imp 2162 89
imp 2146 2163
imp 2164 89
imp 2165 89
imp 258 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 1272
imp 2175 89
imp 2176 89
imp 1775 2177
imp 2178 89
imp 2179 89
imp 2138 2180
imp 2181 89
imp 2182 89
all 2183
imp 2184 89
imp 2185 89
all 2186
imp 2187 89
imp 2188 89
all 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2135 2194
imp 2195 89
imp 2130 2196
imp 2197 89
= 1724 17
imp 2199 89
all 2200
imp 2201 89
imp 2202 191
= 25 1722
imp 2204 89
all 2205
imp 2206 89
= 1177 1737
imp 1775 1275
imp 2209 89
imp 2210 89
imp 2208 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2207 2225
imp 2226 89
imp 2203 2227
imp 2228 89
imp 2198 2229
imp 2124 2230
all 2231
= 18 1722
= 1864 17
imp 2234 89
all 2235
imp 2236 89
imp 2237 191
= 25 1498
imp 2239 89
all 2240
imp 2241 89
= 1177 1510
imp 1911 1275
imp 2244 89
imp 2245 89
imp 2243 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2242 2260
imp 2261 89
imp 2238 2262
imp 2263 89
imp 1954 2264
imp 2233 2265
all 2266
all 2267
spec 1482 1960 1961
spec 2268 2041 2269
spec 2232 17 2270
spec 2122 5 2271
= 2044 1
+ 17 17
+ 51 2274
= 1 1485
= 1485 1
+ 2274 51
+ 112 112
+ 2279 51
= 2280 1
+ 51 17
+ 17 2282
+ 112 313
+ 51 113
= 2284 2285
+ 127 8
+ 5 128
= 2287 2288
all 2289
spec 34 17 1961
spec 2290 51 2291
spec 2286 17 2292
+ 17 2041
+ 112 1966
= 2295 113
+ 1 112
= 113 2297
spec 15 17 1961
spec 2298 51 2299
refl 2294
law 2301
subst 2296 2041 2282 2300 2302
+ 2279 1
+ 112 113
= 2304 2305
+ 127 5
+ 2307 1
= 2308 2287
all 2309
spec 23 17 1961
spec 2310 17 2311
spec 2306 51 2312
subst 2281 2294 2283 2303 2313
subst 2281 2283 2275 2293 2314
+ 1 51
= 1485 2316
= 1484 1
+ 51 51
* 2319 17
* 2319 112
= 2321 1
* 51 17
+ 2323 2323
* 51 112
+ 2325 2325
= 2326 1
+ 17 2323
+ 112 2325
= 2329 113
spec 56 17 1961
refl 2328
law 2332
subst 2330 2323 17 2331 2333
+ 1 2325
= 2326 2335
refl 2324
law 2337
subst 2336 2323 17 2331 2338
subst 2327 2328 2274 2334 2339
* 2319 1
+ 55 55
= 2341 2342
+ 51 5
* 2344 1
+ 55 59
= 2345 2346
all 2347
spec 80 51 1961
spec 2348 51 2349
spec 2343 17 2350
subst 2322 2324 2274 2340 2351
* 1 112
= 1484 2353
= 1 2319
= 2319 1
+ 51 0
s 2357
= 2358 193
add0 51
law 2360
refl 2358
law 2362
subst 2359 2357 51 2361 2363
addS 51 0
law 2365
subst 2356 2358 242 2364 2366
refl 2319
law 2368
subst 2355 2319 242 2367 2369
refl 1959
law 2371
subst 2354 242 2319 2370 2372
subst 2318 2320 2274 2352 2373
refl 1960
law 2375
subst 2317 1959 2274 2374 2376
subst 2277 2278 2275 2315 2377
subst 2276 1960 2275 2378 2376
+ 2282 17
+ 51 112
+ 2381 1
= 2382 2285
+ 2344 1
+ 51 8
= 2384 2385
all 2386
spec 23 51 1961
spec 2387 17 2388
spec 2383 17 2389
= 2044 2297
refl 2042
law 2392
subst 2391 2041 2282 2300 2393
subst 2273 2380 2275 2390 2394
subst 2273 2275 1960 2379 2395
mp 2043 2272 2396
mp 2040 2397 1961
mp 1581 1965 2398
mp 1559 2399 1961
intro 2400
intro 2401
gen 2402
gen 2403
gen 2404
intro 2405
= 169 798
imp 2407 89
all 2408
imp 2409 89
imp 2410 297
all 2411
all 2412
* 1022 5
s 2414
= 740 2415
imp 2416 89
all 2417
imp 2418 89
* 1 2415
+ 2420 112
= 17 2421
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 2419 2426
imp 2427 89
imp 2428 89
imp 2413 2429
imp 2430 89
imp 2431 89
imp 258 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
all 2441
spec 892 112 1961
= 1046 112
imp 2444 89
all 2445
imp 2446 89
imp 2447 1306
= 113 446
imp 2449 89
all 2450
imp 2451 89
= 1312 765
= 1046 1785
imp 2454 89
all 2455
imp 2456 89
+ 1790 446
= 17 2458
imp 2459 89
all 2460
imp 2461 89
imp 2462 89
imp 2457 2463
imp 2464 89
imp 2465 89
imp 1782 2466
imp 2467 89
imp 2468 89
imp 258 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 1381
imp 2478 89
imp 2479 89
imp 2453 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2488 89
all 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2452 2494
imp 2495 89
imp 2448 2496
imp 2497 89
+ 848 1
= 2499 127
imp 2500 89
all 2501
imp 2502 89
imp 2503 1590
= 128 590
imp 2505 89
all 2506
imp 2507 89
= 1596 798
= 1046 1087
imp 2510 89
all 2511
imp 2512 89
+ 1092 446
= 17 2514
imp 2515 89
all 2516
imp 2517 89
imp 2518 89
imp 2513 2519
imp 2520 89
imp 2521 89
imp 1083 2522
imp 2523 89
imp 2524 89
imp 258 2525
imp 2526 89
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 1671
imp 2534 89
imp 2535 89
imp 2509 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
imp 2544 89
all 2545
imp 2546 89
imp 2547 89
all 2548
imp 2549 89
imp 2508 2550
imp 2551 89
imp 2504 2552
imp 2553 89
= 1023 446
imp 2555 89
all 2556
imp 2557 89
= 112 0
imp 2558 2559
= 1730 597
imp 2561 89
all 2562
imp 2563 89
= 1735 1036
* 59 597
= 2566 17
imp 2567 89
imp 1146 2568
imp 2569 89
imp 2570 89
imp 1810 2571
imp 2572 89
imp 2573 89
imp 1075 2574
imp 2575 89
imp 2576 89
imp 2565 2577
imp 2578 89
imp 2579 89
all 2580
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2564 2591
imp 2592 89
imp 2560 2593
imp 2594 89
* 64 112
= 2596 17
+ 127 446
= 2598 590
+ 446 590
= 2600 597
= 2499 1323
imp 2602 89
all 2603
imp 2604 89
+ 1328 590
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 89
imp 1320 2614
imp 2615 89
imp 2616 89
imp 258 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
= 740 1189
imp 2626 89
all 2627
imp 2628 89
+ 1194 112
= 17 2630
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
imp 2629 2635
imp 2636 89
imp 2637 89
imp 1186 2638
imp 2639 89
imp 2640 89
imp 258 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
= 1250 112
+ 1222 1
= 2651 590
imp 2652 89
all 2653
imp 2654 89
imp 2655 1028
= 1030 765
imp 2657 89
all 2658
imp 2659 89
= 1035 1179
v n16
= 169 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 297
all 2667
all 2668
s 1076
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
imp 2697 1155
imp 2698 89
imp 2699 89
imp 2661 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
imp 2708 89
all 2709
imp 2710 89
imp 2711 89
all 2712
imp 2713 89
imp 2660 2714
imp 2715 89
imp 2656 2716
imp 2717 89
imp 2650 2718
imp 2649 2719
imp 1249 2720
imp 2625 2721
imp 2601 2722
+ 590 597
= 2724 765
= 1023 1785
imp 2726 89
all 2727
imp 2728 89
+ 1790 597
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2729 2735
imp 2736 89
imp 2737 89
imp 1782 2738
imp 2739 89
imp 2740 89
imp 258 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
= 740 1323
imp 2750 89
all 2751
imp 2752 89
+ 1328 112
= 17 2754
imp 2755 89
all 2756
imp 2757 89
imp 2758 89
imp 2753 2759
imp 2760 89
imp 2761 89
imp 1320 2762
imp 2763 89
imp 2764 89
imp 258 2765
imp 2766 89
imp 2767 89
all 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
= 1373 127
+ 1187 1
= 2775 597
imp 2776 89
all 2777
imp 2778 89
= 446 0
imp 2779 2780
+ 597 1
= 2782 798
imp 2783 89
all 2784
imp 2785 89
+ 1036 112
= 2787 1084
v n17
= 169 2789
imp 2790 89
all 2791
imp 2792 89
imp 2793 297
all 2794
all 2795
s 1038
* 2797 5
s 2798
= 1046 2799
imp 2800 89
all 2801
imp 2802 89
* 1 2799
+ 2804 446
= 17 2805
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 2803 2810
imp 2811 89
imp 2812 89
imp 2796 2813
imp 2814 89
imp 2815 89
imp 258 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
= 637 1050
imp 2825 89
all 2826
imp 2827 89
+ 1055 127
= 17 2829
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
imp 2828 2834
imp 2835 89
imp 2836 89
imp 1045 2837
imp 2838 89
imp 2839 89
imp 258 2840
imp 2841 89
imp 2842 89
all 2843
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
* 59 798
= 2849 17
imp 2850 89
imp 1146 2851
imp 2852 89
imp 2853 89
imp 2848 2854
imp 2855 89
imp 2856 89
imp 2824 2857
imp 2858 89
imp 2859 89
imp 2788 2860
imp 2861 89
imp 2862 89
all 2863
imp 2864 89
imp 2865 89
all 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2786 2874
imp 2875 89
imp 2781 2876
imp 2877 89
imp 2774 2878
imp 2773 2879
imp 1372 2880
imp 2749 2881
imp 2725 2882
all 2883
+ 597 765
= 2885 798
= 740 1785
imp 2887 89
all 2888
imp 2889 89
+ 1790 112
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2890 2896
imp 2897 89
imp 2898 89
imp 1782 2899
imp 2900 89
imp 2901 89
imp 258 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
+ 1321 1
= 2911 765
imp 2912 89
all 2913
imp 2914 89
= 590 0
imp 2915 2916
+ 765 1
= 2918 1036
imp 2919 89
all 2920
imp 2921 89
+ 1179 112
= 2923 1047
v n18
= 169 2925
imp 2926 89
all 2927
imp 2928 89
imp 2929 297
all 2930
all 2931
s 2662
* 2933 5
s 2934
= 1046 2935
imp 2936 89
all 2937
imp 2938 89
* 1 2935
+ 2940 446
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2939 2946
imp 2947 89
imp 2948 89
imp 2932 2949
imp 2950 89
imp 2951 89
imp 258 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 637 2672
imp 2961 89
all 2962
imp 2963 89
+ 2677 127
= 17 2965
imp 2966 89
all 2967
imp 2968 89
imp 2969 89
imp 2964 2970
imp 2971 89
imp 2972 89
imp 2669 2973
imp 2974 89
imp 2975 89
imp 258 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
* 59 1036
= 2985 17
imp 2986 89
imp 1146 2987
imp 2988 89
imp 2989 89
imp 2984 2990
imp 2991 89
imp 2992 89
imp 2960 2993
imp 2994 89
imp 2995 89
imp 2924 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 2922 3010
imp 3011 89
imp 2917 3012
imp 3013 89
imp 1664 3014
imp 2910 3015
imp 1662 3016
imp 2533 3017
imp 2886 3018
all 3019
all 3020
+ 1783 1
= 3022 798
imp 3023 89
all 3024
imp 3025 89
= 597 0
imp 3026 3027
+ 798 1
= 3029 1179
imp 3030 89
all 3031
imp 3032 89
+ 1084 112
= 3034 1076
v n19
= 169 3036
imp 3037 89
all 3038
imp 3039 89
imp 3040 297
all 3041
all 3042
s 2789
* 3044 5
s 3045
= 1046 3046
imp 3047 89
all 3048
imp 3049 89
* 1 3046
+ 3051 446
= 17 3052
imp 3053 89
all 3054
imp 3055 89
imp 3056 89
imp 3050 3057
imp 3058 89
imp 3059 89
imp 3043 3060
imp 3061 89
imp 3062 89
imp 258 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
= 637 2799
imp 3072 89
all 3073
imp 3074 89
+ 2804 127
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
imp 3083 89
imp 2796 3084
imp 3085 89
imp 3086 89
imp 258 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
* 59 1179
= 3096 17
imp 3097 89
imp 1146 3098
imp 3099 89
imp 3100 89
imp 3095 3101
imp 3102 89
imp 3103 89
imp 3071 3104
imp 3105 89
imp 3106 89
imp 3035 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3033 3121
imp 3122 89
imp 3028 3123
imp 3124 89
imp 2567 3125
imp 1146 3126
imp 1810 3127
imp 1075 3128
imp 2565 3129
all 3130
all 3131
all 3132
+ 1085 1
= 3134 1036
imp 3135 89
all 3136
imp 3137 89
imp 3138 1028
+ 1036 1
= 3140 1084
imp 3141 89
all 3142
imp 3143 89
+ 1047 112
= 3145 1038
v n20
= 169 3147
imp 3148 89
all 3149
imp 3150 89
imp 3151 297
all 3152
all 3153
s 2925
* 3155 5
s 3156
= 1046 3157
imp 3158 89
all 3159
imp 3160 89
* 1 3157
+ 3162 446
= 17 3163
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
imp 3161 3168
imp 3169 89
imp 3170 89
imp 3154 3171
imp 3172 89
imp 3173 89
imp 258 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
= 637 2935
imp 3183 89
all 3184
imp 3185 89
+ 2940 127
= 17 3187
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
imp 3186 3192
imp 3193 89
imp 3194 89
imp 2932 3195
imp 3196 89
imp 3197 89
imp 258 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 1152
imp 3207 89
imp 3208 89
imp 3182 3209
imp 3210 89
imp 3211 89
imp 3146 3212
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
imp 3223 89
all 3224
imp 3225 89
imp 3144 3226
imp 3227 89
imp 3139 3228
imp 3229 89
imp 1251 3230
imp 1146 3231
imp 1112 3232
imp 2697 3233
imp 2661 3234
all 3235
all 3236
all 3237
all 3238
= 1177 1084
+ 1048 1
= 3241 590
imp 3242 89
all 3243
imp 3244 89
imp 3245 1028
= 1030 1047
imp 3247 89
all 3248
imp 3249 89
= 1035 2662
v n21
= 169 3252
imp 3253 89
all 3254
imp 3255 89
imp 3256 297
all 3257
all 3258
s 3036
* 3260 5
s 3261
= 1046 3262
imp 3263 89
all 3264
imp 3265 89
* 1 3262
+ 3267 446
= 17 3268
imp 3269 89
all 3270
imp 3271 89
imp 3272 89
imp 3266 3273
imp 3274 89
imp 3275 89
imp 3259 3276
imp 3277 89
imp 3278 89
imp 258 3279
imp 3280 89
imp 3281 89
all 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
imp 3287 1155
imp 3288 89
imp 3289 89
imp 3251 3290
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
imp 3250 3304
imp 3305 89
imp 3246 3306
imp 3307 89
imp 1251 3308
imp 1146 3309
imp 1249 3310
imp 2824 3311
imp 3240 3312
all 3313
all 3314
all 3315
all 3316
all 3317
spec 1444 590 1961
spec 3318 127 3319
spec 3239 112 3320
spec 3133 446 3321
spec 3021 17 3322
spec 2884 1 3323
spec 2723 5 3324
= 2600 1
+ 446 127
+ 590 446
= 1 3328
+ 1 590
= 1030 3330
spec 15 446 1961
spec 3331 127 3332
refl 3327
law 3334
subst 3329 3327 2598 3333 3335
subst 3326 3327 590 1961 3336
mp 2599 3325 3337
mp 1214 3338 1961
mp 2440 3339 1961
mp 1249 3340 1961
* 5 17
* 3342 127
= 3343 1
* 59 112
= 3327 590
imp 1027 2559
imp 1112 2571
imp 3348 89
imp 3349 89
imp 1075 3350
imp 3351 89
imp 3352 89
imp 1037 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 1034 3367
imp 3368 89
imp 3347 3369
imp 3370 89
= 2651 597
imp 3372 89
all 3373
imp 3374 89
imp 3375 1028
= 2782 765
imp 3377 89
all 3378
imp 3379 89
= 2787 1179
imp 2848 1152
imp 3382 89
imp 3383 89
imp 2697 3384
imp 3385 89
imp 3386 89
imp 3381 3387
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
imp 3380 3401
imp 3402 89
imp 3376 3403
imp 3404 89
= 3328 597
= 740 1224
imp 3407 89
all 3408
imp 3409 89
+ 1229 112
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3410 3416
imp 3417 89
imp 3418 89
imp 1221 3419
imp 3420 89
imp 3421 89
imp 258 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
* 70 127
= 3431 112
imp 3430 3432
imp 1214 3433
imp 2625 3434
imp 3406 3435
imp 3405 3436
= 2775 765
imp 3438 89
all 3439
imp 3440 89
imp 3441 2780
= 2918 798
imp 3443 89
all 3444
imp 3445 89
= 2923 1084
imp 2984 2854
imp 3448 89
imp 3449 89
imp 2824 3450
imp 3451 89
imp 3452 89
imp 3447 3453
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
imp 3446 3467
imp 3468 89
imp 3442 3469
imp 3470 89
+ 597 590
= 3472 765
imp 2649 2774
imp 1662 3474
imp 2749 3475
imp 3473 3476
imp 3471 3477
all 3478
= 2911 798
imp 3480 89
all 3481
imp 3482 89
imp 3483 2916
= 3029 1036
imp 3485 89
all 3486
imp 3487 89
= 3034 1047
imp 3095 2990
imp 3490 89
imp 3491 89
imp 2960 3492
imp 3493 89
imp 3494 89
imp 3489 3495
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
imp 3506 89
all 3507
imp 3508 89
imp 3488 3509
imp 3510 89
imp 3484 3511
imp 3512 89
+ 765 597
= 3514 798
imp 2773 1664
imp 1810 3516
imp 2533 3517
imp 3515 3518
imp 3513 3519
all 3520
all 3521
= 3022 1036
imp 3523 89
all 3524
imp 3525 89
imp 3526 3027
= 3140 1179
imp 3528 89
all 3529
imp 3530 89
= 3145 1076
imp 3206 3101
imp 3533 89
imp 3534 89
imp 3071 3535
imp 3536 89
imp 3537 89
imp 3532 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3531 3552
imp 3553 89
imp 3527 3554
imp 3555 89
imp 1146 2567
imp 1112 3557
imp 1075 3558
imp 1037 3559
imp 3556 3560
all 3561
all 3562
all 3563
= 3134 1179
imp 3565 89
all 3566
imp 3567 89
imp 3568 1028
+ 1179 1
= 3570 1084
imp 3571 89
all 3572
imp 3573 89
+ 1076 112
= 3575 1038
= 637 3046
imp 3577 89
all 3578
imp 3579 89
+ 3051 127
= 17 3581
imp 3582 89
all 3583
imp 3584 89
imp 3585 89
imp 3580 3586
imp 3587 89
imp 3588 89
imp 3043 3589
imp 3590 89
imp 3591 89
imp 258 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
imp 3600 1152
imp 3601 89
imp 3602 89
imp 3182 3603
imp 3604 89
imp 3605 89
imp 3576 3606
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
imp 3617 89
all 3618
imp 3619 89
imp 3574 3620
imp 3621 89
imp 3569 3622
imp 3623 89
imp 2848 1252
imp 2697 3625
imp 3381 3626
imp 3624 3627
all 3628
all 3629
all 3630
all 3631
imp 2824 1253
imp 3240 3633
imp 3308 3634
all 3635
all 3636
all 3637
all 3638
all 3639
spec 1262 590 1961
spec 3640 446 3641
spec 3632 112 3642
spec 3564 127 3643
spec 3522 17 3644
spec 3479 5 3645
spec 3437 1 3646
mp 3371 3647 1961
mp 3346 3648 1961
mp 1214 3649 1961
mp 1249 3650 1961
mp 2440 3651 1961
* 5 112
* 1 3653
* 69 127
= 1 3655
= 3655 1
* 3342 1
* 5 70
= 3658 3659
spec 86 1 1961
spec 85 5 3661
spec 3660 112 3662
* 1 127
= 3655 3664
* 1 17
= 70 3666
spec 66 5 1961
spec 3667 1 3668
refl 3345
law 3670
subst 3665 59 64 3669 3671
subst 3657 2596 3654 3663 3672
subst 3656 3345 3654 3673 3671
subst 3344 3654 3345 3674 3663
subst 3344 3345 17 3652 3675
mp 2597 3341 3676
mp 2595 1961 3677
intro 3678
gen 3679
mp 2442 2443 3680
intro 3681
dne 3682
mp 2554 1961 3683
intro 3684
gen 3685
mp 2442 2443 3686
intro 3687
dne 3688
mp 2498 1961 3689
intro 3690
gen 3691
mp 2442 2443 3692
intro 3693
dne 3694
intro 3695
intro 3696
gen 3697
gen 3698
gen 3699
gen 3700
mp 1483 2406 3701
intro 3702
= 1023 597
imp 3704 89
all 3705
imp 3706 89
spec 181 590 1961
= 2782 5
imp 3709 89
all 3710
imp 3711 89
= 2651 5
imp 3713 89
all 3714
imp 3715 89
imp 3712 3716
imp 3375 3717
= 2775 17
imp 3719 89
all 3720
imp 3721 89
= 2775 5
imp 3723 89
all 3724
imp 3725 89
imp 108 3726
imp 3722 3727
all 3728
spec 125 848 1961
spec 3729 446 3730
spec 3718 590 3731
mp 1027 3732 1961
spec 1032 112 1961
mp 1178 3734 1961
intro 3735
mp 1034 3733 3736
mp 3707 3708 3737
intro 3738
dne 3739
intro 3740
mp 1029 1961 3741
+ 765 590
= 3743 798
imp 2649 2568
imp 3745 89
imp 3746 89
imp 1810 3747
imp 3748 89
imp 3749 89
imp 2533 3750
imp 3751 89
imp 3752 89
imp 3744 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3758 89
all 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
spec 1170 112 1961
+ 597 446
= 3766 765
= 1663 127
imp 3768 89
imp 3430 3769
imp 3770 89
imp 3771 89
imp 1662 3772
imp 3773 89
imp 3774 89
imp 2749 3775
imp 3776 89
imp 3777 89
imp 3767 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
spec 3762 17 1961
+ 590 127
= 3788 597
* 70 446
= 3790 112
imp 3791 89
imp 2440 3792
imp 3793 89
imp 3794 89
imp 1214 3795
imp 3796 89
imp 3797 89
imp 2625 3798
imp 3799 89
imp 3800 89
imp 3789 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
spec 3784 5 1961
spec 3804 1 1961
mp 1178 1961 1961
mp 1214 1961 1961
mp 1249 1961 1961
mp 1146 1961 1961
mp 1251 3812 1961
intro 3813
mp 1271 3811 3814
intro 3815
mp 1274 3810 3816
intro 3817
mp 1277 3809 3818
intro 3819
mp 1280 3808 3820
intro 3821
mp 3806 3807 3822
intro 3823
mp 3786 3787 3824
intro 3825
mp 3764 3765 3826
intro 3827
intro 3828
mp 1173 3742 3829
intro 3830
intro 3831
intro 3832
intro 3833
intro 3834
intro 3835
gen 3836
gen 3837
gen 3838
gen 3839
gen 3840
gen 3841
gen 3842
mp 1445 3703 3843
intro 3844
imp 1305 89
= 1046 5
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
= 8 446
imp 3852 89
all 3853
imp 3854 89
imp 3851 3855
spec 240 112 1961
spec 3856 17 3857
mp 3846 3858 1961
imp 3430 89
all 3860
spec 892 127 1961
= 112 17
= 127 112
imp 1146 89
all 3865
spec 892 17 1961
= 446 127
= 69 193
imp 3869 89
all 3870
= 59 0
imp 3872 89
spec 198 59 1961
= 0 59
= 0 1
imp 3876 89
imp 326 3877
spec 189 0 1961
spec 3878 59 3879
= 313 148
imp 3881 89
all 3882
imp 3883 89
imp 326 3884
imp 571 3885
spec 333 5 1961
spec 3886 1 3887
imp 2773 326
spec 991 590 1961
spec 3889 5 3890
mp 1372 3891 1961
mp 322 3888 3892
imp 2440 326
spec 991 112 1961
spec 3894 1 3895
mp 1146 3896 1961
mp 326 3893 3897
mp 330 3880 3898
= 1 69
refl 59
law 3901
subst 3900 59 0 1961 3902
mp 3875 3899 3903
intro 3904
mp 3873 3874 3905
= 590 446
* 590 193
* 446 193
= 3908 3909
* 597 193
= 3911 3908
= 597 590
imp 3912 3913
* 765 193
= 3915 221
= 765 5
imp 3916 3917
all 3918
spec 229 590 1961
spec 3919 446 3920
spec 3914 1 3921
* 597 1
* 590 1
= 3923 3924
* 597 430
= 3926 1
* 69 590
* 446 69
* 430 597
= 3930 1
= 127 1
* 69 446
* 430 590
= 3934 1
* 17 446
* 5 3936
* 590 430
= 1 3938
= 3938 1
* 446 3342
* 17 112
* 590 3942
= 3943 1
* 446 17
* 5 3945
* 590 112
* 17 3947
= 3948 70
* 1 590
= 3924 3950
spec 66 446 1961
spec 3951 17 3952
refl 3946
law 3954
subst 3949 3945 3936 3953 3955
* 5 446
* 3957 17
* 17 590
* 3959 1
* 17 3924
= 3960 3961
* 148 1
* 112 59
= 3963 3964
all 3965
spec 86 5 1961
spec 3966 446 3967
spec 3962 17 3968
* 446 5
* 3970 17
* 590 17
* 3972 112
= 3973 2353
spec 3951 5 3952
refl 3971
law 3976
subst 3974 3970 3957 3975 3977
= 1 3973
* 3972 1
* 590 70
= 3980 3981
* 597 5
* 3983 1
* 597 59
= 3984 3985
all 3986
spec 86 446 1961
spec 3987 5 3988
spec 3982 17 3989
subst 3979 3971 3941 3990 3977
subst 3944 3971 3958 3978 3991
subst 3944 3958 3946 3969 3992
subst 3944 3946 3937 3956 3993
= 3938 3924
= 335 2353
spec 66 17 1961
spec 3996 5 3997
refl 3929
law 3999
subst 3995 69 3342 3998 4000
subst 3940 3941 3937 3994 4001
subst 3939 3929 3937 4002 4000
* 3342 446
* 3942 1
* 17 335
= 4005 4006
spec 3966 17 3967
spec 4007 446 4008
= 3934 3950
refl 3933
law 4011
subst 4010 69 3342 3998 4012
subst 3935 4004 3937 4009 4013
subst 3935 3937 3929 4003 4014
= 1 3934
= 637 2415
imp 4017 89
all 4018
imp 4019 89
+ 2420 127
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 2413 4029
imp 4030 89
imp 4031 89
imp 258 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 2499 1785
imp 4041 89
all 4042
imp 4043 89
+ 1790 590
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 1782 4053
imp 4054 89
imp 4055 89
imp 258 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
+ 597 127
= 4065 765
+ 765 446
= 4067 798
= 1023 1087
imp 4069 89
all 4070
imp 4071 89
+ 1092 597
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 1083 4081
imp 4082 89
imp 4083 89
imp 258 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
* 335 590
= 4093 127
imp 3430 4094
imp 4064 4095
imp 4092 4096
imp 4068 4097
imp 3513 4098
+ 798 590
= 4100 1036
= 2651 1050
imp 4102 89
all 4103
imp 4104 89
+ 1055 765
= 17 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4105 4111
imp 4112 89
imp 4113 89
imp 1045 4114
imp 4115 89
imp 4116 89
imp 258 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
= 2566 446
imp 2649 4126
imp 1112 4127
imp 4125 4128
imp 4101 4129
imp 3556 4130
all 4131
= 765 0
imp 3568 4133
* 59 1084
= 4135 17
imp 4136 89
imp 1146 4137
imp 4138 89
imp 4139 89
imp 3600 4140
imp 4141 89
imp 4142 89
imp 3182 4143
imp 4144 89
imp 4145 89
imp 3576 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 3574 4160
imp 4161 89
imp 4134 4162
imp 4163 89
+ 1036 597
= 4165 1179
imp 2773 1148
imp 2848 4167
imp 2697 4168
imp 4166 4169
imp 4164 4170
all 4171
all 4172
= 3241 1084
imp 4174 89
all 4175
imp 4176 89
= 798 0
imp 4177 4178
+ 1084 1
= 4180 1047
imp 4181 89
all 4182
imp 4183 89
+ 1038 112
= 4185 2662
= 637 3157
imp 4187 89
all 4188
imp 4189 89
+ 3162 127
= 17 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
imp 4190 4196
imp 4197 89
imp 4198 89
imp 3154 4199
imp 4200 89
imp 4201 89
imp 258 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
* 59 1047
= 4211 17
imp 4212 89
imp 1146 4213
imp 4214 89
imp 4215 89
imp 4210 4216
imp 4217 89
imp 4218 89
imp 3287 4219
imp 4220 89
imp 4221 89
imp 4186 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 4233 89
all 4234
imp 4235 89
imp 4184 4236
imp 4237 89
imp 4179 4238
imp 4239 89
imp 1146 2850
imp 2984 4241
imp 2824 4242
imp 3447 4243
imp 4240 4244
all 4245
all 4246
all 4247
+ 2670 1
= 4249 1047
imp 4250 89
all 4251
imp 4252 89
imp 4253 1028
+ 1047 1
= 4255 1076
imp 4256 89
all 4257
imp 4258 89
+ 2662 112
= 4260 2789
v n22
= 169 4262
imp 4263 89
all 4264
imp 4265 89
imp 4266 297
all 4267
all 4268
s 3147
* 4270 5
s 4271
= 1046 4272
imp 4273 89
all 4274
imp 4275 89
* 1 4272
+ 4277 446
= 17 4278
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
imp 4276 4283
imp 4284 89
imp 4285 89
imp 4269 4286
imp 4287 89
imp 4288 89
imp 258 4289
imp 4290 89
imp 4291 89
all 4292
imp 4293 89
imp 4294 89
all 4295
imp 4296 89
= 637 3262
imp 4298 89
all 4299
imp 4300 89
+ 3267 127
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 3259 4310
imp 4311 89
imp 4312 89
imp 258 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 1152
imp 4322 89
imp 4323 89
imp 4297 4324
imp 4325 89
imp 4326 89
imp 4261 4327
imp 4328 89
imp 4329 89
all 4330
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
imp 4259 4341
imp 4342 89
imp 4254 4343
imp 4344 89
imp 3095 1252
imp 2960 4346
imp 3489 4347
imp 4345 4348
all 4349
all 4350
all 4351
all 4352
+ 2797 1
= 4354 590
imp 4355 89
all 4356
imp 4357 89
imp 4358 1028
= 1030 1038
imp 4360 89
all 4361
imp 4362 89
= 1035 2925
v n23
= 169 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 297
all 4370
all 4371
s 3252
* 4373 5
s 4374
= 1046 4375
imp 4376 89
all 4377
imp 4378 89
* 1 4375
+ 4380 446
= 17 4381
imp 4382 89
all 4383
imp 4384 89
imp 4385 89
imp 4379 4386
imp 4387 89
imp 4388 89
imp 4372 4389
imp 4390 89
imp 4391 89
imp 258 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 1155
imp 4401 89
imp 4402 89
imp 4364 4403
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
imp 4363 4417
imp 4418 89
imp 4359 4419
imp 4420 89
= 1177 1076
imp 3071 1253
imp 4422 4423
imp 4421 4424
all 4425
all 4426
all 4427
all 4428
all 4429
spec 1262 765 1961
spec 4430 597 4431
spec 4353 446 4432
spec 4248 127 4433
spec 4173 112 4434
spec 4132 17 4435
spec 4099 5 4436
mp 3471 4437 1961
mp 4066 4438 1961
mp 4064 4439 1961
mp 1348 4440 1961
mp 4040 4441 1961
subst 4016 3933 112 4442 4012
subst 3932 3933 3929 4015 4443
imp 3441 2916
imp 2824 2993
imp 4446 89
imp 4447 89
imp 3447 4448
imp 4449 89
imp 4450 89
all 4451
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
imp 3446 4462
imp 4463 89
imp 4445 4464
imp 4465 89
imp 3483 3027
imp 2960 3104
imp 4468 89
imp 4469 89
imp 3489 4470
imp 4471 89
imp 4472 89
all 4473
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
imp 3488 4484
imp 4485 89
imp 4467 4486
imp 4487 89
* 335 597
= 4489 127
imp 3430 4490
imp 4064 4491
imp 4092 4492
imp 4068 4493
imp 4488 4494
imp 3526 4133
imp 3206 4140
imp 4497 89
imp 4498 89
imp 3071 4499
imp 4500 89
imp 4501 89
imp 3532 4502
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
imp 3531 4516
imp 4517 89
imp 4496 4518
imp 4519 89
= 1147 446
imp 2649 4521
imp 1112 4522
imp 4125 4523
imp 4101 4524
imp 4520 4525
all 4526
imp 3568 4178
imp 3600 4216
imp 4529 89
imp 4530 89
imp 3182 4531
imp 4532 89
imp 4533 89
imp 3576 4534
imp 4535 89
imp 4536 89
all 4537
imp 4538 89
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 3574 4548
imp 4549 89
imp 4528 4550
imp 4551 89
imp 2773 2850
imp 2848 4553
imp 2697 4554
imp 4166 4555
imp 4552 4556
all 4557
all 4558
= 1036 0
imp 4177 4560
* 59 1076
= 4562 17
imp 4563 89
imp 1146 4564
imp 4565 89
imp 4566 89
imp 4210 4567
imp 4568 89
imp 4569 89
imp 3287 4570
imp 4571 89
imp 4572 89
imp 4186 4573
imp 4574 89
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
all 4579
imp 4580 89
imp 4581 89
all 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4184 4587
imp 4588 89
imp 4561 4589
imp 4590 89
imp 1146 2986
imp 2984 4592
imp 2824 4593
imp 3447 4594
imp 4591 4595
all 4596
all 4597
all 4598
spec 4353 590 4432
spec 4599 127 4600
spec 4559 112 4601
spec 4527 17 4602
spec 4495 5 4603
mp 4466 4604 1961
mp 4066 4605 1961
mp 4064 4606 1961
mp 1348 4607 1961
mp 4040 4608 1961
subst 3931 112 3929 4444 4609
* 5 3959
= 1 3930
* 3342 590
spec 4007 590 4008
* 1 597
= 3930 4615
refl 3928
law 4617
subst 4616 69 3342 3998 4618
subst 3931 4613 4611 4614 4619
subst 4612 3928 4611 4620 4618
* 590 3342
* 597 3942
= 4623 1
* 5 3972
* 597 112
* 17 4626
= 4627 70
= 3923 4615
spec 66 590 1961
spec 4629 17 4630
refl 4625
law 4632
subst 4628 3972 3959 4631 4633
* 5 590
* 4635 17
* 17 597
* 4637 1
* 17 3923
= 4638 4639
spec 3966 590 3967
spec 4640 17 4641
* 590 5
* 4643 17
* 597 17
* 4645 112
= 4646 2353
spec 4629 5 4630
refl 4644
law 4649
subst 4647 4643 4635 4648 4650
= 1 4646
* 4645 1
* 597 70
= 4653 4654
* 765 5
* 4656 1
* 765 59
= 4657 4658
all 4659
spec 86 590 1961
spec 4660 5 4661
spec 4655 17 4662
subst 4652 4644 4622 4663 4650
subst 4624 4644 4636 4651 4664
subst 4624 4636 4625 4642 4665
subst 4624 4625 4611 4634 4666
= 3926 3923
* 590 69
refl 4669
law 4670
subst 4668 69 3342 3998 4671
subst 3927 4622 4611 4667 4672
subst 3927 4611 3928 4621 4673
subst 3927 3928 3929 4610 4674
subst 3925 69 193 1961 4675
mp 3910 3922 4676
mp 3907 1961 4677
intro 4678
gen 4679
mp 3871 3906 4680
intro 4681
dne 4682
mp 3868 1961 4683
intro 4684
gen 4685
mp 3866 3867 4686
intro 4687
dne 4688
mp 3864 1961 4689
intro 4690
gen 4691
mp 3861 3862 4692
intro 4693
dne 4694
mp 3863 1961 4695
intro 4696
gen 4697
mp 3861 3862 4698
intro 4699
dne 4700
mp 37 1961 4701
intro 4702
gen 4703
mp 1310 3859 4704
intro 4705
dne 4706
mp 104 1961 4707
intro 4708
= 1 5
= 1046 127
imp 4711 89
all 4712
imp 4713 89
imp 4714 191
= 128 446
imp 4716 89
all 4717
imp 4718 89
= 1596 765
imp 2477 1696
imp 4721 89
imp 4722 89
imp 4720 4723
imp 4724 89
imp 4725 89
all 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4719 4737
imp 4738 89
imp 4715 4739
imp 4740 89
imp 4741 191
imp 4714 4742
= 2499 17
imp 4744 89
all 4745
imp 4746 89
imp 4747 191
= 25 590
imp 4749 89
all 4750
imp 4751 89
= 1177 798
imp 2533 1275
imp 4754 89
imp 4755 89
imp 4753 4756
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
imp 4752 4770
imp 4771 89
imp 4748 4772
imp 4773 89
imp 4774 191
imp 4747 4775
all 4776
spec 1300 112 1961
spec 4777 17 4778
spec 4743 1 4779
mp 1305 4780 1961
mp 1427 4781 1961
refl 1
law 4783
subst 4710 1 0 4782 4784
spec 4743 5 4779
mp 1305 4786 1961
mp 1402 4787 1961
subst 1718 0 1 4785 4788
mp 104 1961 4789
intro 4790
mp 3846 4709 4791
intro 4792
dne 4793
intro 4794
intro 4795
gen 4796
gen 4797
gen 4798
gen 4799
mp 1433 3845 4800
intro 4801
mp 1268 1961 1961
intro 4803
intro 4804
mp 1295 1961 4805
intro 4806
dne 4807
mp 1267 4808 1961
intro 4809
intro 4810
gen 4811
gen 4812
gen 4813
mp 1301 4802 4814
intro 4815
mp 1173 1961 1961
intro 4817
intro 4818
mp 1175 1961 4819
intro 4820
dne 4821
mp 1034 4822 3736
= 3933 112
= 3934 127
* 127 112
* 4826 597
= 4827 446
* 446 127
* 4829 765
= 4830 590
* 590 446
* 4832 798
= 4833 1
= 1 597
= 2775 1050
imp 4836 89
all 4837
imp 4838 89
+ 1055 798
= 17 4840
imp 4841 89
all 4842
imp 4843 89
imp 4844 89
imp 4839 4845
imp 4846 89
imp 4847 89
imp 1045 4848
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
= 2911 2672
imp 4860 89
all 4861
imp 4862 89
+ 2677 1036
= 17 4864
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
imp 4863 4869
imp 4870 89
imp 4871 89
imp 2669 4872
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
= 740 2672
imp 4884 89
all 4885
imp 4886 89
+ 2677 112
= 17 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
imp 4895 89
imp 2669 4896
imp 4897 89
imp 4898 89
imp 258 4899
imp 4900 89
imp 4901 89
all 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
= 597 1
imp 4907 4908
imp 4883 4909
= 740 2799
imp 4911 89
all 4912
imp 4913 89
+ 2804 112
= 17 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4914 4920
imp 4921 89
imp 4922 89
imp 2796 4923
imp 4924 89
imp 4925 89
imp 258 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 104
imp 3095 4935
all 4936
spec 1020 1036 1961
spec 4937 590 4938
spec 4910 17 4939
mp 4859 4940 1961
mp 1075 4941 1961
refl 590
law 4943
subst 4835 590 17 4942 4944
* 1 446
* 4946 798
= 4947 112
= 1 590
= 2651 1087
imp 4950 89
all 4951
imp 4952 89
+ 1092 765
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4953 4959
imp 4960 89
imp 4961 89
imp 1083 4962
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
= 740 1050
imp 4974 89
all 4975
imp 4976 89
+ 1055 112
= 17 4978
imp 4979 89
all 4980
imp 4981 89
imp 4982 89
imp 4977 4983
imp 4984 89
imp 4985 89
imp 1045 4986
imp 4987 89
imp 4988 89
imp 258 4989
imp 4990 89
imp 4991 89
all 4992
imp 4993 89
imp 4994 89
all 4995
imp 4996 89
= 590 1
imp 4997 4998
imp 4859 4999
imp 4907 104
imp 2984 5001
all 5002
spec 1020 798 1961
spec 5003 446 5004
spec 5000 5 5005
mp 4973 5006 1961
mp 1112 5007 1961
refl 446
law 5009
subst 4949 446 5 5008 5010
* 70 798
= 5012 112
= 1 446
= 1023 1323
imp 5015 89
all 5016
imp 5017 89
+ 1328 597
= 17 5019
imp 5020 89
all 5021
imp 5022 89
imp 5023 89
imp 5018 5024
imp 5025 89
imp 5026 89
imp 1320 5027
imp 5028 89
imp 5029 89
imp 258 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
= 2651 1785
imp 5039 89
all 5040
imp 5041 89
+ 1790 765
= 17 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
imp 5050 89
imp 1782 5051
imp 5052 89
imp 5053 89
imp 258 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
imp 5059 89
all 5060
imp 5061 89
= 446 1
imp 2910 5063
imp 5062 5064
= 740 1087
imp 5066 89
all 5067
imp 5068 89
+ 1092 112
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 1083 5078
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
imp 5089 104
imp 1112 5090
all 5091
spec 1020 597 1961
spec 5092 127 5093
spec 5065 1 5094
mp 5038 5095 1961
imp 589 297
all 5097
all 5098
* 380 5
s 5100
= 637 5101
imp 5102 89
all 5103
imp 5104 89
* 1 5101
+ 5106 127
= 17 5107
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 5105 5112
imp 5113 89
imp 5114 89
imp 5099 5115
imp 5116 89
imp 5117 89
imp 258 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
+ 798 597
= 1035 5127
+ 1 127
+ 1 765
= 5129 5130
= 127 765
imp 5131 5132
+ 1 446
= 5134 13
= 446 5
imp 5135 5136
all 5137
spec 46 112 1961
spec 5138 597 5139
spec 5133 798 5140
+ 1036 127
= 5142 1
+ 1036 765
= 1 5144
refl 5127
law 5146
subst 5145 5127 1036 1961 5147
subst 5143 1036 5127 5148 1961
mp 5128 5141 5149
subst 5126 112 597 5150 1961
mp 2773 5096 5151
refl 127
law 5153
subst 5014 127 1 5152 5154
subst 5013 1 127 5155 1961
subst 4948 5 446 5011 5156
subst 4834 17 590 4945 5157
intro 5158
mp 1148 1961 1961
intro 5160
intro 5161
mp 1150 1961 5162
intro 5163
dne 5164
mp 1148 5159 5165
intro 5166
intro 3812
intro 5168
mp 1150 1961 5169
intro 5170
dne 5171
mp 1146 5167 5172
intro 5173
mp 1151 1961 1961
intro 5175
intro 5176
mp 1153 1961 5177
intro 5178
dne 5179
mp 1151 5174 5180
intro 5181
mp 1112 1961 1961
intro 5183
intro 5184
mp 1153 1961 5185
intro 5186
dne 5187
mp 1112 5182 5188
intro 5189
mp 1154 1961 1961
intro 5191
intro 5192
mp 1156 1961 5193
intro 5194
dne 5195
mp 1154 5190 5196
intro 5197
mp 1075 1961 1961
intro 5199
intro 5200
mp 1156 1961 5201
intro 5202
dne 5203
mp 1075 5198 5204
intro 5205
mp 1157 1961 1961
intro 5207
intro 5208
mp 1159 1961 5209
intro 5210
dne 5211
mp 1157 5206 5212
intro 5213
mp 1037 1961 1961
intro 5215
intro 5216
mp 1159 1961 5217
intro 5218
dne 5219
mp 1037 5214 5220
intro 5221
mp 1160 5222 1961
mp 4831 1961 5223
intro 5224
gen 5225
mp 1162 1961 5226
intro 5227
dne 5228
mp 4828 1961 5229
intro 5230
gen 5231
mp 1165 1961 5232
intro 5233
dne 5234
mp 4825 1961 5235
intro 5236
gen 5237
mp 1168 1961 5238
intro 5239
dne 5240
mp 4824 1961 5241
intro 5242
gen 5243
mp 1171 4823 5244
intro 5245
dne 5246
intro 5247
intro 5248
intro 5249
intro 5250
intro 5251
gen 5252
gen 5253
gen 5254
gen 5255
gen 5256
gen 5257
gen 5258
mp 1263 4816 5259
intro 5260
= 169 1022
imp 5262 89
all 5263
imp 5264 89
imp 5265 297
all 5266
all 5267
s 638
* 5269 5
s 5270
= 637 5271
imp 5272 89
all 5273
imp 5274 89
* 1 5271
+ 5276 127
= 17 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5275 5282
imp 5283 89
imp 5284 89
imp 5268 5285
imp 5286 89
imp 5287 89
imp 258 5288
imp 5289 89
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
= 740 5271
imp 5297 89
all 5298
imp 5299 89
+ 5276 112
= 17 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
imp 5308 89
imp 5268 5309
imp 5310 89
imp 5311 89
imp 258 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
imp 5320 104
imp 5296 5321
all 5322
all 5323
imp 1020 5324
all 5325
= 637 245
imp 5327 89
all 5328
imp 5329 89
+ 250 127
= 17 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
imp 5338 89
imp 300 5339
imp 5340 89
imp 5341 89
imp 258 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 917 104
imp 5350 5351
all 5352
all 5353
ind 1020
spec 919 1 1961
mp 917 5356 1961
subst 4710 1 51 5357 4784
spec 919 5 1961
mp 5350 5359 1961
subst 1718 51 1 5358 5360
intro 5361
intro 5362
gen 5363
gen 5364
mp 5354 5355 5365
= 17 385
imp 5367 89
imp 1146 5368
imp 5369 89
imp 5370 89
all 5371
= 169 1222
imp 5373 89
all 5374
imp 5375 89
imp 5376 297
all 5377
all 5378
s 848
* 5380 5
s 5381
= 740 5382
imp 5383 89
all 5384
imp 5385 89
* 1 5382
+ 5387 112
= 17 5388
imp 5389 89
all 5390
imp 5391 89
imp 5392 89
imp 5386 5393
imp 5394 89
imp 5395 89
imp 5379 5396
imp 5397 89
imp 5398 89
imp 258 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
= 5 646
imp 5408 89
imp 2440 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
imp 5407 5414
spec 988 17 1961
spec 5415 5 5416
mp 5296 5417 1961
= 17 646
imp 5419 89
imp 2440 5420
imp 5421 89
imp 5422 89
all 5423
= 637 5382
imp 5425 89
all 5426
imp 5427 89
+ 5387 127
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5428 5434
imp 5435 89
imp 5436 89
imp 5379 5437
imp 5438 89
imp 5439 89
imp 258 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
= 169 1187
imp 5449 89
all 5450
imp 5451 89
imp 5452 297
all 5453
all 5454
s 1022
* 5456 5
s 5457
= 740 5458
imp 5459 89
all 5460
imp 5461 89
* 1 5458
+ 5463 112
= 17 5464
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
imp 5462 5469
imp 5470 89
imp 5471 89
imp 5455 5472
imp 5473 89
imp 5474 89
imp 258 5475
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
* 638 1
= 5 5484
imp 5485 89
imp 3430 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5483 5491
spec 988 112 1961
spec 5492 5 5493
mp 5448 5494 1961
* 638 17
= 5496 1
= 1 112
mp 5419 1961 1961
intro 5499
intro 5500
mp 5421 1961 5501
intro 5502
dne 5503
refl 17
law 5505
subst 5498 17 646 5504 5506
= 5496 5484
= 1046 1224
imp 5509 89
all 5510
imp 5511 89
+ 1229 446
= 17 5513
imp 5514 89
all 5515
imp 5516 89
imp 5517 89
imp 5512 5518
imp 5519 89
imp 5520 89
imp 1221 5521
imp 5522 89
imp 5523 89
imp 258 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 3430 1718
imp 5532 5533
imp 2649 104
imp 1372 5535
all 5536
spec 5537 5 1961
spec 5534 1 5538
= 112 643
imp 5540 89
imp 4040 5541
mp 4040 1961 1961
intro 5543
intro 5544
mp 5542 1961 5545
intro 5546
dne 5547
mp 4040 5539 5548
mp 2440 1961 1961
intro 5550
intro 5551
mp 5421 1961 5552
intro 5553
dne 5554
mp 2440 5549 5555
refl 643
law 5557
subst 5508 5 1 5556 5558
subst 5497 646 17 5507 5559
mp 5540 1961 1961
intro 5561
intro 5562
mp 5542 1961 5563
intro 5564
dne 5565
subst 3932 643 17 5560 5566
mp 3863 1961 5567
intro 5568
gen 5569
mp 5424 5495 5570
intro 5571
dne 5572
mp 37 1961 5573
intro 5574
gen 5575
mp 5372 5418 5576
intro 5577
dne 5578
intro 5579
intro 5580
gen 5581
gen 5582
intro 5583
gen 5584
mp 5326 5366 5585
mp 1021 5261 5586
intro 5587
imp 944 326
all 5589
imp 991 5590
all 5591
imp 917 326
all 5593
ind 991
spec 317 0 1961
subst 326 51 1 5358 5596
intro 5597
gen 5598
mp 5594 5595 5599
= 5 385
imp 5601 89
imp 1146 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5320 5607
spec 988 5 1961
spec 5608 1 5609
mp 944 5610 1961
= 1 17
refl 5
law 5613
subst 5612 5 979 1961 5614
= 313 380
imp 5616 89
all 5617
imp 5618 89
= 313 636
imp 5620 89
all 5621
imp 5622 89
= 313 643
imp 5624 89
all 5625
imp 5626 89
imp 326 5627
imp 5623 5628
spec 333 168 1961
spec 5629 1 5630
spec 317 17 1961
mp 5619 5631 5632
imp 1146 326
spec 5634 1 1961
mp 978 5635 1961
mp 326 5633 5636
subst 326 979 5 5615 5637
intro 5638
mp 980 1961 1961
intro 5640
intro 5641
mp 982 1961 5642
intro 5643
dne 5644
mp 980 5639 5645
intro 5646
mp 978 1961 1961
intro 5648
intro 5649
mp 982 1961 5650
intro 5651
dne 5652
mp 978 5647 5653
intro 5654
mp 983 5655 1961
mp 322 1961 5656
intro 5657
gen 5658
mp 985 5611 5659
intro 5660
dne 5661
intro 5662
gen 5663
intro 5664
gen 5665
mp 5592 5600 5666
mp 992 5588 5667
intro 5668
imp 5372 89
= 112 646
imp 5671 89
imp 2440 5672
imp 5673 89
imp 5674 89
all 5675
imp 5676 89
s 5496
= 7 5678
imp 5679 89
all 5680
imp 5681 89
* 1 5678
+ 5683 5
= 112 5684
imp 5685 89
all 5686
imp 5687 89
imp 5688 89
imp 5682 5689
imp 5690 89
imp 5691 89
all 5692
= 446 270
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 268 5698
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
all 5703
spec 417 5 1961
spec 5704 1 5705
spec 415 112 5706
= 127 5484
imp 5708 89
imp 3430 5709
imp 5710 89
imp 5711 89
all 5712
imp 5713 89
spec 5712 1 1961
= 127 251
imp 5716 89
all 5717
imp 5718 89
imp 5719 89
imp 249 5720
imp 5721 89
= 590 270
imp 5723 89
all 5724
imp 5725 89
imp 5726 89
imp 268 5727
imp 5728 89
= 590 289
imp 5730 89
all 5731
imp 5732 89
imp 5733 89
imp 287 5734
imp 5735 89
imp 5729 5736
imp 1116 5737
all 5738
all 5739
= 169 1121
imp 5741 89
all 5742
imp 5743 89
+ 1126 17
= 127 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
imp 5752 89
imp 5740 5753
imp 5754 89
imp 5755 89
imp 5722 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
spec 2438 17 1961
s 2323
= 243 5763
imp 5764 89
all 5765
imp 5766 89
* 1 5763
+ 5768 51
= 112 5769
imp 5770 89
all 5771
imp 5772 89
imp 5773 89
imp 5767 5774
imp 5775 89
* 281 127
s 5777
= 280 5778
imp 5779 89
all 5780
imp 5781 89
* 1 5778
+ 5783 278
= 446 5784
imp 5785 89
all 5786
imp 5787 89
imp 5788 89
imp 5782 5789
imp 5790 89
imp 822 5791
imp 948 5792
all 5793
all 5794
imp 5795 5692
imp 5796 89
imp 5797 89
imp 5776 5798
imp 5799 89
spec 5759 5 1961
mp 5776 1961 1961
= 740 1222
imp 5803 89
all 5804
imp 5805 89
= 7 462
imp 5807 89
all 5808
imp 5809 89
* 1 462
+ 5811 5
= 590 5812
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
imp 5810 5817
imp 5818 89
+ 5101 1
s 380
* 5821 446
s 5822
= 5820 5823
imp 5824 89
all 5825
imp 5826 89
* 1 5823
+ 5828 5100
= 590 5829
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
imp 5827 5834
imp 5835 89
imp 5819 5836
imp 5806 5837
* 281 590
s 5839
= 280 5840
imp 5841 89
all 5842
imp 5843 89
* 1 5840
+ 5845 278
= 597 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5844 5851
imp 5852 89
imp 606 5853
imp 5452 5854
all 5855
spec 5856 5 1961
spec 5838 1 5857
= 2782 1022
imp 5859 89
all 5860
imp 5861 89
= 740 765
imp 5863 89
all 5864
imp 5865 89
= 2918 5
imp 5867 89
all 5868
imp 5869 89
= 740 5
imp 5871 89
all 5872
imp 5873 89
imp 5870 5874
imp 5866 5875
= 637 5
imp 5877 89
all 5878
imp 5879 89
imp 108 5880
imp 1450 5881
all 5882
spec 125 6 1961
spec 5883 590 5884
spec 5876 848 5885
mp 948 5886 1961
spec 102 590 1961
mp 5862 5887 5888
mp 5265 5858 5889
mp 822 5890 1961
intro 5891
intro 5892
gen 5893
gen 5894
mp 5795 1961 5895
mp 5691 5896 1961
intro 5897
mp 5797 5802 5898
intro 5899
mp 5800 5801 5900
intro 5901
mp 5761 5762 5902
intro 5903
mp 2440 1961 5904
+ 953 1
* 5269 17
s 5907
= 5906 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 952
= 112 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
= 637 5908
imp 5922 89
all 5923
imp 5924 89
+ 5913 127
= 112 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 5925 5931
imp 5932 89
* 5380 112
s 5934
= 1046 5935
imp 5936 89
all 5937
imp 5938 89
* 1 5935
+ 5940 446
= 127 5941
imp 5942 89
all 5943
imp 5944 89
imp 5945 89
imp 5939 5946
imp 5947 89
= 7 5935
imp 5949 89
all 5950
imp 5951 89
+ 5940 5
= 127 5953
imp 5954 89
all 5955
imp 5956 89
imp 5957 89
imp 5952 5958
imp 5959 89
imp 5960 3932
imp 5948 5961
* 5456 127
s 5963
= 169 5964
imp 5965 89
all 5966
imp 5967 89
* 1 5964
+ 5969 17
= 446 5970
imp 5971 89
all 5972
imp 5973 89
imp 5974 89
imp 5968 5975
imp 5976 89
= 7 5964
imp 5978 89
all 5979
imp 5980 89
+ 5969 5
= 446 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5981 5987
imp 5988 89
imp 5989 104
imp 5977 5990
all 5991
= 169 462
imp 5993 89
all 5994
imp 5995 89
+ 5811 17
= 590 5997
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
imp 5996 6002
imp 6003 89
imp 5819 104
imp 6004 6005
all 6006
all 6007
= 597 540
imp 6009 89
all 6010
imp 6011 89
imp 6012 89
imp 538 6013
imp 6014 89
= 597 692
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 691 6020
imp 6021 89
imp 6022 104
imp 6015 6023
all 6024
all 6025
all 6026
spec 705 17 1961
spec 6027 5 6028
spec 6008 636 6029
spec 5992 112 6030
spec 5962 646 6031
mp 5933 6032 1961
= 1046 638
imp 6034 89
all 6035
imp 6036 89
= 2499 848
imp 6038 89
all 6039
imp 6040 89
* 848 112
s 6042
= 7 6043
imp 6044 89
all 6045
imp 6046 89
* 1 6043
+ 6048 5
= 127 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6047 6054
imp 6055 89
+ 1121 1
= 6057 5935
imp 6058 89
all 6059
imp 6060 89
+ 5940 1120
= 127 6062
imp 6063 89
all 6064
imp 6065 89
imp 6066 89
imp 6061 6067
imp 6068 89
imp 6056 6069
imp 6041 6070
imp 5265 5792
all 6072
spec 6073 127 1961
spec 6071 1 6074
spec 92 636 1961
mp 6037 6075 6076
mp 5691 6077 1961
mp 5921 6033 6078
mp 5671 5905 6079
intro 6080
mp 5674 5715 6081
intro 6082
mp 5714 1961 6083
intro 6084
gen 6085
mp 5693 5707 6086
intro 6087
dne 6088
intro 6089
mp 932 1961 1961
intro 6091
intro 6092
mp 934 1961 6093
intro 6094
dne 6095
mp 932 6090 6096
intro 6097
mp 855 1961 1961
intro 6099
intro 6100
mp 934 1961 6101
intro 6102
dne 6103
mp 855 6098 6104
intro 6105
mp 935 1961 1961
intro 6107
intro 6108
mp 937 1961 6109
intro 6110
dne 6111
mp 935 6106 6112
intro 6113
mp 258 1961 1961
intro 6115
intro 6116
mp 937 1961 6117
intro 6118
dne 6119
mp 258 6114 6120
intro 6121
mp 938 6122 1961
mp 5677 1961 6123
intro 6124
gen 6125
mp 940 1961 6126
intro 6127
dne 6128
mp 5670 1961 6129
intro 6130
gen 6131
mp 943 1961 6132
intro 6133
dne 6134
intro 6135
gen 6136
gen 6137
mp 989 5669 6138
intro 6139
= 5 51
= 17 51
= 637 5763
imp 6143 89
all 6144
imp 6145 89
+ 5768 127
= 112 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
= 7 5763
imp 6155 89
all 6156
imp 6157 89
+ 5768 5
= 112 6159
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
imp 6158 6164
imp 6165 89
= 112 1
imp 6166 6167
imp 6154 6168
s 2325
= 169 6170
imp 6171 89
all 6172
imp 6173 89
* 1 6170
+ 6175 17
= 127 6176
imp 6177 89
all 6178
imp 6179 89
imp 6180 89
imp 6174 6181
imp 6182 89
= 7 6170
imp 6184 89
all 6185
imp 6186 89
+ 6175 5
= 127 6188
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
imp 6187 6193
imp 6194 89
imp 6195 104
imp 6183 6196
all 6197
= 590 540
imp 6199 89
all 6200
imp 6201 89
imp 6202 89
imp 538 6203
imp 6204 89
= 590 692
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
imp 691 6210
imp 6211 89
imp 6212 104
imp 6205 6213
all 6214
all 6215
all 6216
spec 705 5 1961
spec 6217 1 6218
spec 703 0 6219
spec 6198 17 6220
spec 6169 51 6221
mp 905 6222 1961
mp 258 6223 1961
intro 6224
mp 905 1961 1961
intro 6226
intro 6227
mp 907 1961 6228
intro 6229
dne 6230
mp 905 6225 6231
intro 6232
mp 300 1961 1961
intro 6234
intro 6235
mp 907 1961 6236
intro 6237
dne 6238
mp 300 6233 6239
intro 6240
mp 908 1961 1961
intro 6242
intro 6243
mp 910 1961 6244
intro 6245
dne 6246
mp 908 6241 6247
intro 6248
mp 910 1961 6117
intro 6250
dne 6251
mp 258 6249 6252
intro 6253
mp 911 6254 1961
mp 6142 1961 6255
intro 6256
gen 6257
mp 913 1961 6258
intro 6259
dne 6260
mp 6141 1961 6261
intro 6262
gen 6263
mp 916 1961 6264
intro 6265
dne 6266
intro 6267
gen 6268
mp 920 6140 6269
intro 6270
imp 944 89
all 6272
imp 6273 89
imp 892 6274
all 6275
imp 917 89
all 6277
imp 6278 89
ind 892
spec 6277 51 1961
mp 312 6281 1961
intro 6282
mp 6279 6280 6283
imp 5320 89
all 6285
imp 6286 89
spec 6285 58 1961
* 638 112
s 6289
+ 6290 1
= 6291 5271
imp 6292 89
all 6293
imp 6294 89
+ 5276 6289
= 17 6296
imp 6297 89
all 6298
imp 6299 89
imp 6300 89
imp 6295 6301
imp 6302 89
imp 6303 89
imp 5268 6304
imp 6305 89
imp 6306 89
imp 258 6307
imp 6308 89
imp 6309 89
all 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 978 6315
spec 888 5 1961
spec 6316 1 6317
mp 847 6318 1961
mp 886 6288 6319
intro 6320
mp 6287 1961 6321
intro 6322
gen 6323
mp 891 1961 6324
intro 6325
dne 6326
intro 6327
gen 6328
mp 6276 6284 6329
mp 893 6271 6330
intro 6331
* 638 127
s 6333
+ 6334 1
= 6335 5271
imp 6336 89
all 6337
imp 6338 89
+ 5276 6333
= 17 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6339 6345
imp 6346 89
imp 6347 89
imp 5268 6348
imp 6349 89
imp 6350 89
imp 258 6351
imp 6352 89
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
* 848 446
s 6360
+ 6361 1
= 6362 5382
imp 6363 89
all 6364
imp 6365 89
+ 5387 6360
= 17 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6366 6372
imp 6373 89
imp 6374 89
imp 5379 6375
imp 6376 89
imp 6377 89
imp 258 6378
imp 6379 89
imp 6380 89
all 6381
imp 6382 89
imp 6383 89
all 6384
imp 6385 89
= 7 459
imp 6387 89
all 6388
imp 6389 89
* 1 459
+ 6391 5
= 590 6392
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
imp 6390 6397
imp 6398 89
imp 6399 277
imp 5376 6400
all 6401
all 6402
imp 6403 89
imp 6374 6404
imp 6405 89
imp 6406 89
all 6407
imp 6408 89
imp 6409 89
all 6410
imp 606 277
imp 5452 6412
all 6413
all 6414
imp 6415 89
imp 5471 6416
imp 6417 89
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
all 6422
imp 6423 89
* 380 17
= 798 767
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
imp 764 6430
imp 6431 89
imp 6432 277
imp 758 6433
all 6434
all 6435
imp 6436 89
imp 754 6437
imp 6438 89
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
all 6443
imp 6444 89
all 6445
all 6446
spec 790 5 1961
spec 6447 1 6448
spec 788 380 6449
spec 6424 6425 6450
* 1022 590
s 6452
+ 6453 1
= 6454 5458
imp 6455 89
all 6456
imp 6457 89
+ 5463 6452
= 17 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6458 6464
imp 6465 89
imp 6466 89
imp 5455 6467
imp 6468 89
imp 6469 89
imp 258 6470
imp 6471 89
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
all 6476
imp 6477 89
= 169 1321
imp 6479 89
all 6480
imp 6481 89
imp 6482 297
all 6483
all 6484
* 1222 597
s 6486
+ 6487 1
s 1222
* 6489 5
s 6490
= 6488 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 6486
= 17 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
imp 6504 89
imp 6485 6505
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
= 112 251
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 249 6521
imp 6522 89
= 446 289
imp 6524 89
all 6525
imp 6526 89
imp 6527 89
imp 287 6528
imp 6529 89
imp 5700 6530
imp 5452 6531
all 6532
all 6533
= 112 6459
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 6458 6539
imp 6540 89
imp 6541 89
imp 6534 6542
imp 6543 89
imp 6544 89
imp 6523 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
spec 6514 5 1961
spec 6548 1 1961
= 243 6170
imp 6553 89
all 6554
imp 6555 89
+ 6175 51
= 127 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
= 313 848
imp 6565 89
all 6566
imp 6567 89
= 313 1022
imp 6569 89
all 6570
imp 6571 89
* 51 127
s 6573
= 7 6574
imp 6575 89
all 6576
imp 6577 89
* 1 6574
+ 6579 5
= 446 6580
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
imp 6578 6585
imp 6586 89
imp 6587 6166
imp 6572 6588
spec 6402 0 1961
spec 6589 51 6590
spec 317 446 1961
mp 6568 6591 6592
mp 6564 6593 1961
mp 258 1961 6594
= 5 597
imp 6596 89
* 281 446
s 6598
= 280 6599
imp 6600 89
all 6601
imp 6602 89
* 1 6599
+ 6604 278
= 590 6605
imp 6606 89
all 6607
imp 6608 89
imp 6609 89
imp 6603 6610
imp 6611 89
+ 281 1
= 6613 1222
imp 6614 89
all 6615
imp 6616 89
+ 5821 1
= 6618 1187
imp 6619 89
all 6620
imp 6621 89
* 5821 590
s 6623
= 7 6624
imp 6625 89
all 6626
imp 6627 89
* 1 6624
+ 6629 5
= 597 6630
imp 6631 89
all 6632
imp 6633 89
imp 6634 89
imp 6628 6635
imp 6636 89
* 5821 127
s 6638
= 7 6639
imp 6640 89
all 6641
imp 6642 89
* 1 6639
+ 6644 5
= 446 6645
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
imp 6643 6650
imp 6651 89
imp 6637 6652
imp 6622 6653
imp 774 6399
imp 6482 6655
all 6656
spec 6657 6 1961
spec 6654 58 6658
= 6618 6
imp 6660 89
all 6661
imp 6662 89
imp 5874 6663
spec 175 6 1961
spec 6664 597 6665
mp 1116 6666 1961
mp 6617 6659 6667
= 740 798
imp 6669 89
all 6670
imp 6671 89
* 380 590
s 6673
= 7 6674
imp 6675 89
all 6676
imp 6677 89
* 1 6674
+ 6679 5
= 597 6680
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 6678 6685
imp 6686 89
= 5820 6624
imp 6688 89
all 6689
imp 6690 89
+ 6629 5100
= 597 6692
imp 6693 89
all 6694
imp 6695 89
imp 6696 89
imp 6691 6697
imp 6698 89
imp 6687 6699
imp 6672 6700
* 281 597
s 6702
= 280 6703
imp 6704 89
all 6705
imp 6706 89
* 1 6703
+ 6708 278
= 765 6709
imp 6710 89
all 6711
imp 6712 89
imp 6713 89
imp 6707 6714
imp 6715 89
imp 774 6716
imp 1218 6717
all 6718
spec 6719 5 1961
spec 6701 1 6720
mp 1116 6721 1961
all 6657
= 169 1783
imp 6724 89
all 6725
imp 6726 89
imp 6727 808
all 6728
all 6729
= 740 1187
imp 6731 89
all 6732
imp 6733 89
imp 699 6687
imp 6734 6735
imp 6730 6736
= 169 1085
imp 6738 89
all 6739
imp 6740 89
* 168 798
s 6742
= 7 6743
imp 6744 89
all 6745
imp 6746 89
* 1 6743
+ 6748 5
= 1036 6749
imp 6750 89
all 6751
imp 6752 89
imp 6753 89
imp 6747 6754
imp 6755 89
imp 6756 774
imp 6741 6757
all 6758
all 6759
imp 6399 774
imp 6482 6761
imp 6760 6762
all 6763
* 168 1036
s 6765
= 7 6766
imp 6767 89
all 6768
imp 6769 89
* 1 6766
+ 6771 5
= 1179 6772
imp 6773 89
all 6774
imp 6775 89
imp 6776 89
imp 6770 6777
imp 6778 89
imp 6779 807
imp 589 6780
all 6781
all 6782
imp 606 807
imp 815 6784
imp 6783 6785
all 6786
all 6787
* 168 1179
s 6789
= 7 6790
imp 6791 89
all 6792
imp 6793 89
* 1 6790
+ 6795 5
= 1084 6796
imp 6797 89
all 6798
imp 6799 89
imp 6800 89
imp 6794 6801
imp 6802 89
= 1036 599
imp 6804 89
all 6805
imp 6806 89
imp 6807 89
imp 596 6808
imp 6809 89
imp 6803 6810
imp 589 6811
all 6812
all 6813
= 765 718
imp 6815 89
all 6816
imp 6817 89
imp 6818 89
imp 716 6819
imp 6820 89
imp 6821 6756
imp 815 6822
imp 6814 6823
all 6824
all 6825
all 6826
* 168 1084
s 6828
= 7 6829
imp 6830 89
all 6831
imp 6832 89
* 1 6829
+ 6834 5
= 1047 6835
imp 6836 89
all 6837
imp 6838 89
imp 6839 89
imp 6833 6840
imp 6841 89
imp 6842 606
imp 589 6843
all 6844
all 6845
imp 822 6779
imp 815 6847
imp 6846 6848
all 6849
all 6850
all 6851
all 6852
= 1076 800
imp 6854 89
all 6855
imp 6856 89
imp 6857 89
imp 797 6858
imp 6859 89
imp 6860 606
imp 589 6861
all 6862
all 6863
= 1084 599
imp 6865 89
all 6866
imp 6867 89
imp 6868 89
imp 596 6869
imp 6870 89
imp 822 6871
imp 815 6872
imp 6864 6873
all 6874
all 6875
all 6876
all 6877
all 6878
spec 831 446 1961
spec 6879 127 6880
spec 6853 112 6881
spec 6827 17 6882
spec 6788 1022 6883
spec 6764 5 6884
spec 6737 1 6885
mp 6723 6886 1961
mp 5376 6887 1961
mp 277 6888 1961
mp 6399 6722 6889
mp 6612 6668 6890
intro 6891
= 25 765
imp 6893 89
all 6894
imp 6895 89
imp 1718 89
imp 6897 5874
imp 121 6898
spec 210 5 1961
spec 6899 597 6900
= 740 6
imp 6902 89
all 6903
imp 6904 89
imp 6905 121
spec 349 5 1961
spec 6906 597 6907
mp 5376 6908 1961
mp 6896 6901 6909
mp 6597 6910 1961
mp 1116 6892 6911
mp 296 1961 6912
intro 6913
* 6 17
s 6915
+ 6916 1
s 6
* 6918 127
s 6919
= 6917 6920
imp 6921 89
all 6922
imp 6923 89
* 1 6920
+ 6925 6915
= 446 6926
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 6924 6931
imp 6932 89
subst 5612 5 597 1961 5614
+ 1189 1
s 1187
* 6936 127
s 6937
= 6935 6938
imp 6939 89
all 6940
imp 6941 89
* 1 6938
+ 6943 1188
= 446 6944
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
imp 6942 6949
imp 6950 89
* 1222 112
s 6952
= 7 6953
imp 6954 89
all 6955
imp 6956 89
* 1 6953
+ 6958 5
= 127 6959
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
imp 6957 6964
imp 6965 89
= 1023 6953
imp 6967 89
all 6968
imp 6969 89
+ 6958 597
= 127 6971
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
imp 6970 6976
imp 6977 89
* 1187 127
s 6979
= 2651 6980
imp 6981 89
all 6982
imp 6983 89
* 1 6980
+ 6985 765
= 446 6986
imp 6987 89
all 6988
imp 6989 89
imp 6990 89
imp 6984 6991
imp 6992 89
= 7 6980
imp 6994 89
all 6995
imp 6996 89
+ 6985 5
= 446 6998
imp 6999 89
all 7000
imp 7001 89
imp 7002 89
imp 6997 7003
imp 7004 89
imp 7005 4908
imp 6993 7006
* 1321 446
s 7008
= 169 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 17
= 590 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
= 7 7009
imp 7023 89
all 7024
imp 7025 89
+ 7014 5
= 590 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
imp 7034 104
imp 7022 7035
all 7036
= 169 6674
imp 7038 89
all 7039
imp 7040 89
+ 6679 17
= 597 7042
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7041 7047
imp 7048 89
imp 6687 104
imp 7049 7050
all 7051
all 7052
= 765 540
imp 7054 89
all 7055
imp 7056 89
imp 7057 89
imp 538 7058
imp 7059 89
= 765 692
imp 7061 89
all 7062
imp 7063 89
imp 7064 89
imp 691 7065
imp 7066 89
imp 7067 104
imp 7060 7068
all 7069
all 7070
all 7071
spec 705 112 1961
spec 7072 17 7073
spec 7053 597 7074
spec 7037 590 7075
spec 7007 1 7076
* 1222 446
s 7078
= 1023 7079
imp 7080 89
all 7081
imp 7082 89
* 1 7079
+ 7084 597
= 590 7085
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
imp 7083 7090
imp 7091 89
= 2651 1222
imp 7093 89
all 7094
imp 7095 89
= 2775 1187
imp 7097 89
all 7098
imp 7099 89
* 1187 590
s 7101
= 7 7102
imp 7103 89
all 7104
imp 7105 89
* 1 7102
+ 7107 5
= 597 7108
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 7106 7113
imp 7114 89
imp 7115 7005
imp 7100 7116
spec 6657 597 1961
spec 7117 590 7118
spec 92 1022 1961
mp 7096 7119 7120
mp 7092 7121 1961
mp 6978 7077 7122
= 169 503
imp 7124 89
all 7125
imp 7126 89
* 1 503
+ 7128 17
= 446 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
subst 7136 5 597 1961 1961
mp 6966 7123 7137
subst 6951 590 1 7138 1961
subst 6933 597 5 6934 7139
mp 296 1961 7140
intro 7141
mp 6597 6914 7142
intro 7143
dne 7144
intro 7145
intro 7146
gen 7147
gen 7148
mp 5379 1961 7149
mp 6374 7150 1961
intro 7151
mp 6377 6595 7152
intro 7153
mp 6380 6552 7154
intro 7155
mp 6550 6551 7156
intro 7157
intro 7158
mp 6403 1961 1961
intro 7160
intro 7161
mp 6405 1961 7162
intro 7163
dne 7164
mp 6403 7159 7165
intro 7166
mp 6374 1961 1961
intro 7168
intro 7169
mp 6405 1961 7170
intro 7171
dne 7172
mp 6374 7167 7173
intro 7174
mp 6406 7175 1961
mp 6516 1961 7176
intro 7177
gen 7178
mp 6408 1961 7179
intro 7180
dne 7181
mp 6478 1961 7182
intro 7183
gen 7184
mp 6411 6451 7185
intro 7186
dne 7187
intro 7188
mp 754 1961 1961
intro 7190
intro 7191
mp 837 1961 7192
intro 7193
dne 7194
mp 754 7189 7195
intro 7196
mp 835 1961 1961
intro 7198
intro 7199
mp 837 1961 7200
intro 7201
dne 7202
mp 835 7197 7203
intro 7204
mp 838 1961 1961
intro 7206
intro 7207
mp 840 1961 7208
intro 7209
dne 7210
mp 838 7205 7211
intro 7212
mp 840 1961 6117
intro 7214
dne 7215
mp 258 7213 7216
intro 7217
mp 841 7218 1961
mp 6386 1961 7219
intro 7220
gen 7221
mp 843 1961 7222
intro 7223
dne 7224
mp 6359 1961 7225
intro 7226
gen 7227
mp 846 1961 7228
intro 7229
dne 7230
intro 7231
gen 7232
gen 7233
mp 889 6332 7234
intro 7235
* 380 597
s 7237
= 7 7238
imp 7239 89
all 7240
imp 7241 89
* 1 7238
+ 7243 5
= 765 7244
imp 7245 89
all 7246
imp 7247 89
imp 7248 89
imp 7242 7249
imp 7250 89
imp 7251 89
all 7252
imp 807 89
all 7254
imp 7255 89
= 1036 270
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 268 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
all 7266
spec 417 590 1961
spec 7267 446 7268
spec 7256 5 7269
= 169 7238
imp 7271 89
all 7272
imp 7273 89
+ 7243 17
= 765 7275
imp 7276 89
all 7277
imp 7278 89
imp 7279 89
imp 7274 7280
imp 7281 89
* 636 765
s 7283
= 7 7284
imp 7285 89
all 7286
imp 7287 89
* 1 7284
+ 7289 5
= 798 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7288 7295
imp 7296 89
* 636 590
s 7298
= 169 7299
imp 7300 89
all 7301
imp 7302 89
* 1 7299
+ 7304 17
= 597 7305
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 7303 7310
imp 7311 89
= 7 7299
imp 7313 89
all 7314
imp 7315 89
+ 7304 5
= 597 7317
imp 7318 89
all 7319
imp 7320 89
imp 7321 89
imp 7316 7322
imp 7323 89
imp 7324 104
imp 7312 7325
* 638 597
s 7327
= 169 7328
imp 7329 89
all 7330
imp 7331 89
* 1 7328
+ 7333 17
= 765 7334
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
imp 7332 7339
imp 7340 89
= 7 7328
imp 7342 89
all 7343
imp 7344 89
+ 7333 5
= 765 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7345 7351
imp 7352 89
imp 7353 104
imp 7341 7354
all 7355
* 380 765
s 7357
= 169 7358
imp 7359 89
all 7360
imp 7361 89
* 1 7358
+ 7363 17
= 798 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 89
imp 7362 7369
imp 7370 89
= 7 7358
imp 7372 89
all 7373
imp 7374 89
+ 7363 5
= 798 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7375 7381
imp 7382 89
imp 7383 104
imp 7371 7384
all 7385
all 7386
= 1036 540
imp 7388 89
all 7389
imp 7390 89
imp 7391 89
imp 538 7392
imp 7393 89
= 1036 692
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 691 7399
imp 7400 89
imp 7401 104
imp 7394 7402
all 7403
all 7404
all 7405
spec 705 446 1961
spec 7406 127 7407
spec 7387 17 7408
spec 7356 1 7409
spec 7326 5 7410
= 740 127
imp 7412 89
all 7413
imp 7414 89
= 637 446
imp 7416 89
all 7417
imp 7418 89
imp 7297 7324
imp 7419 7420
imp 758 6757
all 7422
spec 7423 17 1961
spec 7421 1 7424
mp 7415 7425 1961
mp 7251 7426 1961
mp 5819 7411 7427
mp 6004 7428 1961
subst 7297 1 5 7429 1961
mp 7282 1961 7430
intro 7431
gen 7432
mp 7253 7270 7433
intro 7434
dne 7435
intro 7436
intro 7437
intro 7438
gen 7439
gen 7440
gen 7441
gen 7442
gen 7443
gen 7444
gen 7445
mp 832 7236 7446
intro 7447
imp 445 365
imp 326 7449
all 7450
+ 446 17
+ 7452 1
= 7453 5
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7451 7458
imp 7459 89
imp 7460 89
imp 326 7461
imp 7462 89
imp 7463 89
all 7464
+ 1312 1
= 7466 5
imp 7467 89
all 7468
imp 7469 89
imp 7470 89
imp 368 7471
imp 7472 89
imp 7473 89
imp 326 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
spec 378 113 1961
spec 7479 5 7480
imp 807 277
imp 948 7482
all 7483
all 7484
imp 7485 89
imp 1004 7486
imp 7487 89
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 774 725
imp 758 7495
all 7496
all 7497
imp 7498 89
all 7499
= 1730 5
imp 7501 89
all 7502
imp 7503 89
imp 3855 365
imp 326 7505
all 7506
= 1030 5
imp 7508 89
all 7509
imp 7510 89
imp 807 725
imp 948 7512
all 7513
all 7514
imp 7515 89
all 7516
imp 7517 89
imp 7511 7518
imp 7507 7519
imp 326 7520
imp 6756 725
imp 589 7522
all 7523
all 7524
imp 7525 89
all 7526
imp 7527 89
imp 3712 7528
imp 368 7529
imp 326 7530
all 7531
= 1179 599
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
imp 596 7537
imp 7538 89
imp 7539 725
imp 589 7540
all 7541
all 7542
imp 7543 89
all 7544
imp 7545 89
imp 5870 7546
imp 368 7547
imp 326 7548
all 7549
all 7550
spec 738 127 1961
spec 7551 112 7552
spec 7532 17 7553
spec 7521 1 7554
mp 326 7555 1961
mp 7451 7556 1961
= 1730 7452
imp 7558 89
all 7559
imp 7560 89
= 1030 1312
imp 7562 89
all 7563
imp 7564 89
imp 7470 7511
imp 7565 7566
= 2782 17
imp 7568 89
all 7569
imp 7570 89
imp 108 3712
imp 7571 7572
all 7573
spec 125 127 1961
spec 7574 2307 7575
spec 7567 1 7576
= 2307 2307
spec 7559 5 1961
refl 2307
law 7580
mp 7578 7579 7581
intro 7582
mp 7561 7577 7583
mp 7457 7584 1961
mp 7504 7557 7585
= 1046 1121
imp 7587 89
all 7588
imp 7589 89
+ 1126 446
= 17 7591
imp 7592 89
all 7593
imp 7594 89
imp 7595 89
imp 7590 7596
imp 7597 89
imp 6756 277
imp 1116 7599
all 7600
all 7601
imp 7602 89
imp 7598 7603
imp 7604 89
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
= 637 6290
imp 7612 89
all 7613
imp 7614 89
* 1 6290
+ 7616 127
= 5 7617
imp 7618 89
all 7619
imp 7620 89
imp 7621 89
imp 7615 7622
imp 7623 89
= 127 6392
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 6390 7629
imp 7630 89
= 112 6392
imp 7632 89
all 7633
imp 7634 89
imp 7635 89
imp 6390 7636
imp 7637 89
imp 7631 7638
imp 948 7639
all 7640
all 7641
imp 7642 89
imp 7624 7643
imp 7644 89
imp 7645 89
all 7646
imp 3855 494
imp 326 7648
all 7649
= 8 590
imp 7651 89
all 7652
imp 7653 89
imp 7654 575
imp 326 7655
all 7656
* 848 127
s 7658
= 169 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 17
= 5 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
= 446 599
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 596 7677
imp 7678 89
imp 7679 613
imp 1116 7680
all 7681
all 7682
imp 7683 89
imp 7672 7684
imp 7685 89
imp 7686 89
all 7687
imp 7688 89
imp 361 7689
imp 7657 7690
imp 571 7691
imp 361 450
imp 326 7693
all 7694
= 5 5997
imp 7696 89
all 7697
imp 7698 89
imp 7699 89
imp 5996 7700
imp 7701 89
= 590 767
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 764 7707
imp 7708 89
= 112 767
imp 7710 89
all 7711
imp 7712 89
imp 7713 89
imp 764 7714
imp 7715 89
imp 7709 7716
imp 589 7717
all 7718
all 7719
imp 7720 89
imp 7702 7721
imp 7722 89
imp 7723 89
all 7724
imp 7725 89
imp 445 7726
imp 7695 7727
imp 441 7728
all 7729
spec 629 1 1961
spec 628 5 7731
spec 7730 112 7732
spec 7692 17 7733
mp 322 7734 1961
mp 7650 7735 1961
= 7466 17
imp 7737 89
all 7738
imp 7739 89
= 113 1312
imp 7741 89
all 7742
imp 7743 89
= 128 4065
imp 7745 89
all 7746
imp 7747 89
+ 4065 1
= 7749 5
imp 7750 89
all 7751
imp 7752 89
imp 7753 710
imp 7748 7754
= 1730 17
imp 7756 89
all 7757
imp 7758 89
imp 108 7504
imp 7759 7760
all 7761
spec 125 17 1961
spec 7762 7452 7763
spec 7755 5 7764
+ 17 446
= 7766 7452
spec 7742 446 1961
spec 2298 446 2299
mp 7767 7768 7769
intro 7770
mp 7744 7765 7771
mp 7740 7772 1961
mp 117 7736 7773
= 2499 2415
imp 7775 89
all 7776
imp 7777 89
+ 2420 590
= 17 7779
imp 7780 89
all 7781
imp 7782 89
imp 7783 89
imp 7778 7784
imp 7785 89
imp 6779 277
imp 2410 7787
all 7788
all 7789
imp 7790 89
imp 7786 7791
imp 7792 89
imp 7793 89
all 7794
imp 7795 89
imp 7796 89
all 7797
imp 7798 89
spec 7797 1 1961
imp 807 7638
imp 948 7801
all 7802
all 7803
imp 7804 89
imp 7624 7805
imp 7806 89
spec 7606 17 1961
mp 7624 1961 1961
= 446 6680
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 6678 7814
imp 7815 89
= 127 6680
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 6678 7821
imp 7822 89
imp 7816 7823
imp 5866 7824
= 446 767
imp 7826 89
all 7827
imp 7828 89
imp 7829 89
imp 764 7830
imp 7831 89
imp 7709 7832
imp 2410 7833
all 7834
spec 7835 5 1961
spec 7825 1 7836
mp 948 7837 1961
* 380 798
s 7839
= 7 7840
imp 7841 89
all 7842
imp 7843 89
* 1 7840
+ 7845 5
= 1036 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 7844 7851
imp 7852 89
imp 7853 7816
imp 5866 7854
imp 6779 7709
imp 2410 7856
all 7857
spec 7858 5 1961
spec 7855 1 7859
mp 948 7860 1961
mp 807 7861 1961
mp 7631 7838 7862
intro 7863
intro 7864
gen 7865
gen 7866
mp 7804 7809 7867
intro 7868
mp 7807 7808 7869
intro 7870
mp 7608 7800 7871
intro 7872
intro 7873
mp 7642 1961 1961
intro 7875
intro 7876
mp 7644 1961 7877
intro 7878
dne 7879
mp 7642 7874 7880
intro 7881
intro 7809
intro 7883
mp 7644 1961 7884
intro 7885
dne 7886
mp 7624 7882 7887
intro 7888
mp 7645 7889 1961
mp 7799 1961 7890
intro 7891
gen 7892
mp 7647 7774 7893
intro 7894
dne 7895
mp 7611 1961 7896
intro 7897
gen 7898
mp 7500 7586 7899
intro 7900
dne 7901
intro 7902
mp 7457 1961 1961
intro 7904
intro 7905
mp 7459 1961 7906
intro 7907
dne 7908
mp 7457 7903 7909
intro 7910
mp 7451 1961 1961
intro 7912
intro 7913
mp 7459 1961 7914
intro 7915
dne 7916
mp 7451 7911 7917
intro 7918
mp 7460 1961 1961
intro 7920
intro 7921
mp 7462 1961 7922
intro 7923
dne 7924
mp 7460 7919 7925
intro 7926
mp 326 1961 1961
intro 7928
intro 7929
mp 7462 1961 7930
intro 7931
dne 7932
mp 326 7927 7933
intro 7934
mp 7463 7935 1961
mp 7494 1961 7936
intro 7937
gen 7938
mp 7465 7481 7939
intro 7940
dne 7941
gen 7942
gen 7943
gen 7944
gen 7945
mp 791 7448 7946
intro 7947
= 169 127
imp 7949 89
all 7950
imp 7951 89
imp 774 7638
imp 7952 7953
all 7954
all 7955
imp 7956 89
all 7957
imp 7958 89
imp 361 7959
all 7960
= 25 17
imp 7962 89
all 7963
imp 7964 89
spec 7960 5 1961
spec 92 5 1961
mp 7965 7966 7967
intro 7968
= 169 636
imp 7970 89
all 7971
imp 7972 89
imp 7973 7953
all 7974
all 7975
imp 7976 89
all 7977
imp 7978 89
imp 501 7979
imp 7960 7980
all 7981
= 2 17
imp 7983 89
all 7984
imp 7985 89
imp 262 726
all 7987
all 7988
imp 7989 89
all 7990
imp 7991 89
imp 7986 7992
ind 7960
= 0 270
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 268 7999
imp 8000 89
imp 6399 8001
imp 262 8002
all 8003
all 8004
spec 7990 0 1961
= 169 17
imp 8007 89
all 8008
imp 8009 89
spec 181 5 1961
= 740 0
imp 8012 89
all 8013
imp 8014 89
imp 97 5874
imp 8015 8016
spec 5883 0 5884
spec 8017 5 8018
mp 262 8019 1961
spec 97 5 1961
mp 7986 8020 8021
mp 8010 8011 8022
intro 8023
dne 8024
intro 8025
intro 8026
gen 8027
gen 8028
mp 8005 8006 8029
intro 8030
intro 8031
mp 7993 7994 8032
mp 361 1961 1961
= 169 638
imp 8035 89
all 8036
imp 8037 89
imp 807 613
imp 8038 8039
all 8040
all 8041
imp 8042 89
all 8043
imp 8044 89
imp 6687 89
all 8046
imp 774 89
all 8048
imp 8049 89
= 798 270
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 268 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
all 8060
spec 417 446 1961
spec 8061 127 8062
spec 8050 5 8063
imp 6756 7716
imp 852 8065
all 8066
all 8067
imp 8068 89
all 8069
imp 8070 89
* 636 446
s 8072
= 169 8073
imp 8074 89
all 8075
imp 8076 89
* 1 8073
+ 8078 17
= 5 8079
imp 8080 89
all 8081
imp 8082 89
imp 8083 89
imp 8077 8084
imp 8085 89
imp 7832 7716
imp 758 8087
all 8088
all 8089
imp 8090 89
imp 8086 8091
imp 8092 89
imp 8093 89
all 8094
= 313 446
imp 8096 89
all 8097
imp 8098 89
= 59 590
imp 8100 89
all 8101
imp 8102 89
imp 3855 8103
imp 326 8104
all 8105
* 638 590
s 8107
= 169 8108
imp 8109 89
all 8110
imp 8111 89
* 1 8108
+ 8113 17
= 5 8114
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 8112 8119
imp 8120 89
= 590 800
imp 8122 89
all 8123
imp 8124 89
imp 8125 89
imp 797 8126
imp 8127 89
= 112 800
imp 8129 89
all 8130
imp 8131 89
imp 8132 89
imp 797 8133
imp 8134 89
imp 8128 8135
imp 948 8136
all 8137
all 8138
imp 8139 89
imp 8121 8140
imp 8141 89
imp 8142 89
all 8143
imp 8144 89
imp 3855 8145
imp 8106 8146
imp 8099 8147
= 313 590
imp 8149 89
all 8150
imp 8151 89
= 59 597
imp 8153 89
all 8154
imp 8155 89
imp 361 8156
imp 326 8157
all 8158
= 5 7275
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 7274 8164
imp 8165 89
= 597 6749
imp 8167 89
all 8168
imp 8169 89
imp 8170 89
imp 6747 8171
imp 8172 89
= 112 6749
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
imp 6747 8178
imp 8179 89
imp 8173 8180
imp 589 8181
all 8182
all 8183
imp 8184 89
imp 8166 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 7654 8190
imp 8159 8191
imp 8152 8192
all 8193
= 765 599
imp 8195 89
all 8196
imp 8197 89
imp 8198 89
imp 596 8199
imp 8200 89
imp 8201 613
imp 589 8202
all 8203
all 8204
imp 8205 89
imp 585 8206
imp 8207 89
imp 8208 89
all 8209
imp 8210 89
imp 361 8211
imp 578 8212
imp 571 8213
all 8214
all 8215
spec 629 5 1961
spec 8216 112 8217
spec 8194 17 8218
spec 8148 1 8219
mp 441 8220 1961
= 8 597
imp 8222 89
all 8223
imp 8224 89
imp 8225 8103
imp 326 8226
spec 8227 1 1961
mp 326 8228 1961
= 25 446
imp 8230 89
all 8231
imp 8232 89
imp 7504 108
imp 8233 8234
spec 125 1 1961
spec 124 112 8236
spec 8235 446 8237
mp 445 8238 1961
mp 2508 8239 1961
mp 7654 8229 8240
intro 8241
intro 8242
gen 8243
mp 453 8221 8244
= 2782 127
imp 8246 89
all 8247
imp 8248 89
imp 5870 108
imp 6896 8250
spec 124 590 8236
spec 8251 112 8252
* 636 597
s 8254
= 7 8255
imp 8256 89
all 8257
imp 8258 89
* 1 8255
+ 8260 5
= 765 8261
imp 8262 89
all 8263
imp 8264 89
imp 8265 89
imp 8259 8266
imp 8267 89
= 8 765
imp 8269 89
all 8270
imp 8271 89
imp 8268 8272
= 8 798
imp 8274 89
all 8275
imp 8276 89
imp 807 8277
all 8278
= 8 1036
imp 8280 89
all 8281
imp 8282 89
imp 7263 8283
all 8284
all 8285
spec 634 590 1961
spec 8286 446 8287
spec 8279 17 8288
spec 8273 1 8289
mp 6687 8290 1961
mp 8225 8253 8291
mp 8249 8292 1961
mp 445 8245 8293
imp 6779 8135
imp 5265 8295
all 8296
all 8297
imp 8298 89
all 8299
imp 8300 89
spec 8299 1 1961
= 5 446
imp 8303 89
= 740 597
imp 8305 89
all 8306
imp 8307 89
= 590 7376
imp 8309 89
all 8310
imp 8311 89
imp 8312 89
imp 7375 8313
imp 8314 89
= 127 7376
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 7375 8320
imp 8321 89
imp 8315 8322
imp 8308 8323
= 446 6749
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 6747 8329
imp 8330 89
imp 8173 8331
imp 1116 8332
all 8333
spec 8334 5 1961
spec 8324 1 8335
mp 758 8336 1961
* 380 1036
s 8338
= 7 8339
imp 8340 89
all 8341
imp 8342 89
* 1 8339
+ 8344 5
= 1179 8345
imp 8346 89
all 8347
imp 8348 89
imp 8349 89
imp 8343 8350
imp 8351 89
imp 8352 8315
imp 8308 8353
imp 6803 8173
imp 1116 8355
all 8356
spec 8357 5 1961
spec 8354 1 8358
mp 758 8359 1961
mp 6756 8360 1961
mp 7832 8337 8361
intro 8362
spec 6899 446 6900
spec 6906 446 6907
mp 852 8365 1961
mp 4752 8364 8366
mp 8304 8367 1961
mp 758 8363 8368
mp 7716 1961 8369
intro 8370
* 6 765
s 8372
= 169 8373
imp 8374 89
all 8375
imp 8376 89
* 1 8373
+ 8378 17
= 127 8379
imp 8380 89
all 8381
imp 8382 89
imp 8383 89
imp 8377 8384
imp 8385 89
subst 5612 5 446 1961 5614
* 848 798
s 8388
= 7 8389
imp 8390 89
all 8391
imp 8392 89
* 1 8389
+ 8394 5
= 1036 8395
imp 8396 89
all 8397
imp 8398 89
imp 8399 89
imp 8393 8400
imp 8401 89
* 1022 765
s 8403
= 7 8404
imp 8405 89
all 8406
imp 8407 89
* 1 8404
+ 8409 5
= 127 8410
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 8408 8415
imp 8416 89
= 637 8389
imp 8418 89
all 8419
imp 8420 89
+ 8394 127
= 1036 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8421 8427
imp 8428 89
* 1022 1036
s 8430
= 1046 8431
imp 8432 89
all 8433
imp 8434 89
* 1 8431
+ 8436 446
= 1179 8437
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 8435 8442
imp 8443 89
= 7 8431
imp 8445 89
all 8446
imp 8447 89
+ 8436 5
= 1179 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
imp 8456 3932
imp 8444 8457
* 1222 1179
s 8459
= 169 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 17
= 1084 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
= 7 8460
imp 8474 89
all 8475
imp 8476 89
+ 8465 5
= 1084 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8477 8483
imp 8484 89
imp 8485 104
imp 8473 8486
all 8487
* 380 1084
s 8489
= 169 8490
imp 8491 89
all 8492
imp 8493 89
* 1 8490
+ 8495 17
= 1047 8496
imp 8497 89
all 8498
imp 8499 89
imp 8500 89
imp 8494 8501
imp 8502 89
= 7 8490
imp 8504 89
all 8505
imp 8506 89
+ 8495 5
= 1047 8508
imp 8509 89
all 8510
imp 8511 89
imp 8512 89
imp 8507 8513
imp 8514 89
imp 8515 104
imp 8503 8516
all 8517
all 8518
= 1076 540
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 538 8524
imp 8525 89
= 1076 692
imp 8527 89
all 8528
imp 8529 89
imp 8530 89
imp 691 8531
imp 8532 89
imp 8533 104
imp 8526 8534
all 8535
all 8536
all 8537
spec 705 798 1961
spec 8538 765 8539
spec 8519 446 8540
spec 8488 112 8541
spec 8458 1 8542
mp 8429 8543 1961
mp 8402 8544 1961
subst 8417 112 1 8545 1961
intro 8546
* 6 1036
s 8548
= 169 8549
imp 8550 89
all 8551
imp 8552 89
* 1 8549
+ 8554 17
= 1179 8555
imp 8556 89
all 8557
imp 8558 89
imp 8559 89
imp 8553 8560
imp 8561 89
subst 4949 446 5 8387 5010
subst 8562 5 446 8563 1961
mp 8402 8547 8564
subst 8386 446 5 8387 8565
mp 7716 1961 8566
intro 8567
mp 8304 8371 8568
intro 8569
dne 8570
intro 8571
intro 8572
gen 8573
gen 8574
mp 8068 8302 8575
intro 8576
intro 8577
mp 8090 1961 1961
intro 8579
intro 8580
mp 8092 1961 8581
intro 8582
dne 8583
mp 8090 8578 8584
intro 8585
mp 8086 1961 1961
intro 8587
intro 8588
mp 8092 1961 8589
intro 8590
dne 8591
mp 8086 8586 8592
intro 8593
mp 8093 8594 1961
mp 8301 1961 8595
intro 8596
gen 8597
mp 8095 8294 8598
intro 8599
dne 8600
mp 8071 1961 8601
intro 8602
gen 8603
mp 8047 8064 8604
intro 8605
dne 8606
mp 8045 1961 8607
intro 8608
gen 8609
mp 7958 8034 8610
intro 8611
dne 8612
intro 8613
= 25 168
imp 8615 89
all 8616
imp 8617 89
imp 186 108
imp 8618 8619
spec 124 193 8236
spec 8620 17 8621
spec 102 1 1961
mp 102 8622 8623
mp 501 8624 1961
mp 361 8614 8625
intro 8626
intro 8627
gen 8628
mp 7982 8033 8629
mp 7961 7969 8630
intro 8631
intro 8632
intro 8633
gen 8634
gen 8635
gen 8636
gen 8637
mp 739 7948 8638
intro 8639
+ 548 5
= 8641 446
imp 8642 89
all 8643
imp 8644 89
imp 8645 89
imp 691 8646
imp 8647 89
+ 548 17
= 8649 446
imp 8650 89
all 8651
imp 8652 89
imp 8653 89
imp 538 8654
imp 8655 89
= 740 8073
imp 8657 89
all 8658
imp 8659 89
* 8073 1
+ 8661 112
= 8662 590
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 8660 8667
imp 8668 89
= 7 8073
imp 8670 89
all 8671
imp 8672 89
+ 8661 5
= 8674 590
imp 8675 89
all 8676
imp 8677 89
imp 8678 89
imp 8673 8679
imp 8680 89
imp 8681 1718
imp 8669 8682
* 8108 1
+ 8684 17
= 8685 597
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
imp 8112 8690
imp 8691 89
= 7 8108
imp 8693 89
all 8694
imp 8695 89
+ 8684 5
= 8697 597
imp 8698 89
all 8699
imp 8700 89
imp 8701 89
imp 8696 8702
imp 8703 89
imp 8704 104
imp 8692 8705
all 8706
= 662 765
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
imp 661 8712
imp 8713 89
= 386 765
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 384 8719
imp 8720 89
imp 8721 104
imp 8714 8722
all 8723
all 8724
spec 681 127 1961
spec 8725 263 8726
spec 8707 5 8727
spec 8683 1 8728
+ 8078 5
= 590 8730
imp 8731 89
all 8732
imp 8733 89
imp 8734 89
imp 8673 8735
imp 8736 89
imp 8737 8681
* 592 1
+ 8739 5
= 8740 597
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 596 8745
imp 8746 89
imp 606 8747
all 8748
= 765 270
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
imp 268 8754
imp 8755 89
= 400 765
imp 8757 89
all 8758
imp 8759 89
imp 8760 89
imp 268 8761
imp 8762 89
imp 8756 8763
all 8764
all 8765
spec 686 127 1961
spec 8766 112 8767
spec 8749 17 8768
spec 8738 5 8769
mp 547 8770 1961
mp 8656 8729 8771
spec 8738 1 8769
mp 699 8773 1961
mp 8648 8772 8774
intro 8775
intro 8776
gen 8777
gen 8778
gen 8779
gen 8780
gen 8781
mp 706 8640 8782
intro 8783
mp 268 1961 1961
intro 8785
intro 8786
mp 276 1961 8787
intro 8788
dne 8789
mp 268 1961 8790
mp 274 1961 1961
intro 8792
intro 8793
mp 276 1961 8794
intro 8795
dne 8796
spec 8651 1 1961
* 506 5
+ 8799 17
= 8800 1
subst 5014 127 270 1961 5154
= 8800 42
= 548 539
spec 66 264 1961
spec 8804 1 8805
refl 400
law 8807
subst 8803 399 269 8806 8808
subst 8801 270 127 8802 8809
mp 401 8798 8810
intro 8811
mp 8653 1961 8812
intro 8813
gen 8814
mp 273 8797 8815
intro 8816
dne 8817
mp 404 8791 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
mp 687 8784 8825
intro 8826
imp 648 89
all 8828
+ 643 17
= 644 8830
= 5129 2297
imp 8832 3864
spec 5138 17 5139
spec 8833 643 8834
+ 5496 127
= 8836 1
+ 5484 112
+ 5496 112
= 8838 8839
imp 361 1718
imp 121 8841
spec 214 5 1961
spec 8842 1 8843
= 740 638
imp 8845 89
all 8846
imp 8847 89
= 637 848
imp 8849 89
all 8850
imp 8851 89
+ 952 112
= 8853 590
+ 5484 127
= 8855 590
imp 8856 204
imp 8854 8857
imp 8852 8858
= 1046 1022
imp 8860 89
all 8861
imp 8862 89
+ 1120 127
= 8864 597
* 848 1
+ 8866 446
= 8867 597
imp 8868 204
imp 8865 8869
imp 8863 8870
all 8871
= 2499 1222
imp 8873 89
all 8874
imp 8875 89
+ 2414 446
= 8877 765
* 1022 1
+ 8879 17
= 8880 765
imp 8881 204
imp 8878 8882
imp 8876 8883
all 8884
all 8885
= 637 1187
imp 8887 89
all 8888
imp 8889 89
+ 1223 112
= 8891 798
* 1222 1
+ 8893 17
= 8894 798
imp 8895 204
imp 8892 8896
imp 8890 8897
all 8898
all 8899
all 8900
= 644 1036
= 647 1036
imp 8903 204
imp 8902 8904
imp 642 8905
all 8906
all 8907
all 8908
all 8909
spec 656 446 1961
spec 8910 127 8911
spec 8901 17 8912
spec 8886 112 8913
spec 8872 1 8914
spec 8859 5 8915
mp 8848 8916 1961
mp 648 8917 1961
mp 645 8918 1961
mp 108 8844 8919
= 1046 848
imp 8921 89
all 8922
imp 8923 89
= 8836 590
= 8838 590
imp 8926 361
imp 8925 8927
imp 8924 8928
= 2499 1022
imp 8930 89
all 8931
imp 8932 89
+ 1120 446
= 8934 597
+ 8866 127
= 8936 597
imp 8937 204
imp 8935 8938
imp 8933 8939
all 8940
= 1023 1222
imp 8942 89
all 8943
imp 8944 89
+ 2414 590
= 8946 765
imp 8947 8882
imp 8945 8948
all 8949
all 8950
spec 8901 112 8912
spec 8951 17 8952
spec 8941 5 8953
spec 8929 1 8954
mp 642 8955 1961
mp 645 8956 1961
mp 648 8957 1961
mp 204 8920 8958
subst 5612 5 1 8959 5614
subst 4710 1 5 8960 4784
refl 8830
law 8962
subst 8840 5 1 8961 8963
= 1 8853
refl 647
law 8966
subst 8965 647 446 1961 8967
subst 4998 647 8830 8964 8968
subst 8837 446 8830 8969 1961
mp 8831 8835 8970
mp 3863 1961 8971
intro 8972
gen 8973
mp 8829 1961 8974
intro 8975
dne 8976
mp 37 1961 8977
intro 8978
gen 8979
mp 665 1961 8980
intro 8981
dne 8982
intro 8983
mp 673 1961 1961
intro 8985
intro 8986
mp 675 1961 8987
intro 8988
dne 8989
mp 673 8984 8990
intro 8991
mp 384 1961 1961
intro 8993
intro 8994
mp 675 1961 8995
intro 8996
dne 8997
mp 384 8992 8998
intro 8999
mp 676 9000 1961
intro 9001
mp 666 1961 1961
intro 9003
intro 9004
mp 668 1961 9005
intro 9006
dne 9007
mp 666 9002 9008
intro 9009
mp 661 1961 1961
intro 9011
intro 9012
mp 668 1961 9013
intro 9014
dne 9015
mp 661 9010 9016
intro 9017
mp 669 9018 1961
intro 9019
intro 9020
gen 9021
gen 9022
gen 9023
gen 9024
mp 682 8827 9025
intro 9026
s 8836
+ 9028 1
= 9029 8836
imp 9030 89
all 9031
imp 9032 89
spec 181 644 1961
+ 8853 1
= 9035 8836
imp 9036 89
all 9037
imp 9038 89
= 9029 8853
imp 9040 89
all 9041
imp 9042 89
+ 6042 446
s 9044
+ 9045 1
* 848 17
+ 9047 127
= 9046 9048
imp 9049 89
all 9050
imp 9051 89
+ 9048 1
= 9053 5
imp 9054 89
all 9055
imp 9056 89
= 9046 5
imp 9058 89
all 9059
imp 9060 89
imp 9057 9061
imp 9052 9062
* 1022 127
+ 9064 590
s 9065
+ 9066 1
= 9067 17
imp 9068 89
all 9069
imp 9070 89
= 9067 5
imp 9072 89
all 9073
imp 9074 89
imp 108 9075
imp 9071 9076
all 9077
s 644
spec 125 9079 1961
spec 9078 647 9080
spec 9063 644 9081
+ 5496 638
+ 9083 1
= 9084 8853
imp 9085 89
all 9086
imp 9087 89
= 9029 9083
imp 9089 89
all 9090
imp 9091 89
+ 6042 848
= 9046 9093
imp 9094 89
all 9095
imp 9096 89
+ 9093 1
= 9098 5
imp 9099 89
all 9100
imp 9101 89
imp 9102 9061
imp 9097 9103
+ 643 636
spec 9078 9105 9080
spec 9104 647 9106
+ 5496 636
+ 9108 1
= 9109 9083
imp 9110 89
all 9111
imp 9112 89
= 9029 9108
imp 9114 89
all 9115
imp 9116 89
+ 6042 638
= 9046 9118
imp 9119 89
all 9120
imp 9121 89
+ 9118 1
= 9123 5
imp 9124 89
all 9125
imp 9126 89
imp 9127 9061
imp 9122 9128
+ 643 380
spec 9078 9130 9080
spec 9129 9105 9131
= 9079 9130
= 9028 1
imp 9134 9061
spec 110 9079 1961
spec 9135 9130 9136
= 1 9108
addS 643 112
law 9139
refl 9130
law 9141
subst 9138 9130 9079 9140 9142
mp 9133 9137 9143
mp 9117 9132 9144
+ 5496 1
= 9146 5496
imp 9147 89
all 9148
imp 9149 89
+ 6042 1
= 9151 6042
imp 9152 89
all 9153
imp 9154 89
+ 6042 5
= 9123 9156
imp 9157 89
all 9158
imp 9159 89
imp 3850 9160
imp 9155 9161
+ 9064 1
= 9163 9064
imp 9164 89
all 9165
imp 9166 89
+ 9064 17
+ 9168 1
+ 9064 5
= 9169 9170
imp 9171 89
all 9172
imp 9173 89
imp 108 9174
imp 9167 9175
all 9176
+ 7078 1
= 9178 112
imp 9179 89
all 9180
imp 9181 89
+ 7078 17
+ 9183 1
= 9184 135
imp 9185 89
all 9186
imp 9187 89
imp 108 9188
imp 9182 9189
all 9190
all 9191
spec 144 643 1961
spec 9192 643 9193
spec 9177 380 9194
spec 9162 636 9195
spec 92 643 1961
mp 9150 9196 9197
mp 642 9198 1961
mp 9113 9145 9199
mp 9092 9107 9200
+ 952 1
= 9202 8853
imp 9203 89
all 9204
imp 9205 89
= 9084 952
imp 9207 89
all 9208
imp 9209 89
= 9098 9047
imp 9211 89
all 9212
imp 9213 89
+ 9047 1
= 9215 5
imp 9216 89
all 9217
imp 9218 89
imp 9219 9102
imp 9214 9220
+ 9064 1022
+ 9222 1
= 9223 17
imp 9224 89
all 9225
imp 9226 89
= 9223 5
imp 9228 89
all 9229
imp 9230 89
imp 108 9231
imp 9227 9232
all 9233
spec 125 9105 1961
spec 9234 646 9235
spec 9221 647 9236
* 638 168
+ 9238 1
= 9239 952
imp 9240 89
all 9241
imp 9242 89
= 9084 9238
imp 9244 89
all 9245
imp 9246 89
* 848 380
= 9098 9248
imp 9249 89
all 9250
imp 9251 89
+ 9248 1
= 9253 5
imp 9254 89
all 9255
imp 9256 89
imp 9257 9102
imp 9252 9258
* 636 6
spec 9234 9260 9235
spec 9259 646 9261
= 9105 9260
= 9083 1
imp 9264 9102
spec 110 9105 1961
spec 9265 9260 9266
= 1 9238
mulS 636 5
law 9269
refl 9260
law 9271
subst 9268 9260 9105 9270 9272
mp 9263 9267 9273
mp 9247 9262 9274
= 9253 1120
imp 9276 89
all 9277
imp 9278 89
imp 5874 9279
imp 6041 9280
= 1023 1022
imp 9282 89
all 9283
imp 9284 89
* 1022 17
+ 9286 1
= 9287 2414
imp 9288 89
all 9289
imp 9290 89
imp 108 9291
imp 9285 9292
all 9293
= 2651 112
imp 9295 89
all 9296
imp 9297 89
* 1222 17
+ 9299 1
= 9300 148
imp 9301 89
all 9302
imp 9303 89
imp 108 9304
imp 9298 9305
all 9306
all 9307
spec 157 636 1961
spec 9308 636 9309
spec 9294 6 9310
spec 9281 1 9311
mp 6037 9312 6076
mp 186 9313 1961
mp 9243 9275 9314
mp 9210 9237 9315
= 647 647
spec 9204 17 1961
mp 9317 9318 8967
intro 9319
mp 9206 9316 9320
mp 9088 9201 9321
mp 9043 9082 9322
= 647 644
= 8853 1
imp 9325 9057
spec 110 647 1961
spec 9326 644 9327
= 1 8836
refl 644
law 9330
subst 9329 644 446 1961 9331
subst 9325 446 644 9332 1961
mp 9324 9328 9333
mp 9039 9323 9334
mp 9033 9034 9335
intro 9336
imp 204 89
spec 236 1 1961
spec 235 5 9339
mp 9338 9340 1961
mp 186 9337 9341
intro 9342
dne 9343
intro 9344
intro 9345
intro 9346
gen 9347
gen 9348
gen 9349
gen 9350
gen 9351
gen 9352
mp 657 9027 9353
intro 9354
+ 5 269
= 9356 127
spec 8231 269 1961
* 5 506
+ 17 9359
= 9360 1
= 25 42
spec 15 5 1961
spec 9362 269 9363
subst 9361 270 127 8802 9364
mp 9357 9358 9365
intro 9366
mp 8233 1961 9367
intro 9368
gen 9369
mp 273 8797 9370
intro 9371
dne 9372
intro 9373
gen 9374
gen 9375
gen 9376
gen 9377
mp 635 9355 9378
intro 9379
= 7 127
imp 9381 89
all 9382
imp 9383 89
* 6 446
s 9385
* 9386 1
* 8073 17
s 9388
= 9387 9389
imp 9390 89
all 9391
imp 9392 89
imp 9384 9393
all 9394
imp 9395 89
all 9396
imp 204 450
imp 326 9398
all 9399
* 6 590
s 9401
* 9402 1
* 6674 17
s 9404
= 9403 9405
imp 9406 89
all 9407
imp 9408 89
imp 501 9409
all 9410
imp 9411 89
all 9412
imp 9413 89
imp 9400 9414
imp 441 9415
spec 520 17 1961
spec 9416 5 9417
mp 571 9418 1961
mp 578 9419 1961
+ 8078 112
= 5 9421
imp 9422 89
all 9423
imp 9424 89
imp 9425 89
imp 8660 9426
imp 9427 89
imp 774 7716
imp 758 9429
all 9430
all 9431
imp 9432 89
imp 9428 9433
imp 9434 89
imp 9435 89
all 9436
imp 9437 89
s 8799
* 505 446
+ 9440 17
* 9439 9441
+ 446 9442
= 9443 540
imp 9444 89
all 9445
imp 9446 89
imp 9447 89
imp 538 9448
imp 9449 89
* 8108 112
s 9451
* 8107 597
+ 9453 127
* 9452 9454
+ 597 9455
= 9456 599
imp 9457 89
all 9458
imp 9459 89
imp 9460 89
imp 596 9461
imp 9462 89
imp 606 9463
imp 589 9464
all 9465
all 9466
imp 9467 89
imp 9450 9468
imp 9469 89
s 399
* 263 127
+ 9472 5
* 9471 9473
+ 127 9474
spec 9436 9475 1961
= 25 505
imp 9477 89
all 9478
imp 9479 89
imp 121 6905
spec 175 5 1961
spec 9481 263 9482
= 128 505
imp 9484 89
all 9485
imp 9486 89
imp 7504 121
imp 2452 9488
= 128 17
imp 9490 89
all 9491
imp 9492 89
imp 108 710
imp 9493 9494
all 9495
spec 125 5 1961
spec 9496 112 9497
spec 9489 263 9498
mp 1455 9499 1961
+ 6573 1
= 9501 505
imp 9502 89
all 9503
imp 9504 89
= 128 6573
imp 9506 89
all 9507
imp 9508 89
* 51 446
= 1730 9510
imp 9511 89
all 9512
imp 9513 89
+ 9510 1
= 9515 5
imp 9516 89
all 9517
imp 9518 89
imp 9519 7504
imp 9514 9520
= 1030 17
imp 9522 89
all 9523
imp 9524 89
imp 108 7511
imp 9525 9526
all 9527
spec 125 112 1961
spec 9528 2325 9529
spec 9521 263 9530
= 112 2325
imp 3932 7504
spec 110 112 1961
spec 9533 2325 9534
= 1 6573
spec 56 112 1961
refl 2325
law 9538
subst 9536 2325 112 9537 9539
mp 9532 9535 9540
mp 9509 9531 9541
= 128 127
imp 9543 89
all 9544
imp 9545 89
= 9515 643
imp 9547 89
all 9548
imp 9549 89
imp 7504 9550
imp 5623 9551
= 313 638
imp 9553 89
all 9554
imp 9555 89
+ 2323 1
= 9557 952
imp 9558 89
all 9559
imp 9560 89
imp 108 9561
imp 9556 9562
all 9563
= 9557 148
imp 9565 89
all 9566
imp 9567 89
imp 108 9568
imp 571 9569
all 9570
all 9571
spec 157 51 1961
spec 9572 168 9573
spec 9564 112 9574
spec 9552 112 9575
mp 5619 9576 5632
spec 92 112 1961
mp 9546 9577 9578
mp 9505 9542 9579
mp 9487 9500 9580
mp 9480 9483 9581
mp 538 1961 9582
* 1 9473
+ 9584 127
* 9585 264
+ 9586 5
= 9475 9587
spec 9445 9585 1961
s 548
* 9590 9441
+ 446 9591
* 1 9441
+ 9593 446
* 9594 506
+ 9595 17
= 9592 9596
s 8661
* 8072 590
+ 9599 5
* 9598 9600
+ 590 9601
* 1 9600
+ 9603 590
* 9604 8073
+ 9605 5
= 9602 9606
all 9607
s 8684
* 8107 17
+ 9610 5
* 9609 9611
+ 17 9612
* 1 9611
+ 9614 17
* 9615 8108
+ 9616 5
= 9613 9617
all 9618
all 9619
spec 533 263 1961
spec 9620 127 9621
spec 9608 5 9622
spec 9597 1 9623
mp 9588 9589 9624
intro 9625
mp 9447 9583 9626
intro 9627
mp 9450 1961 9628
= 8739 9455
imp 9630 89
all 9631
imp 9632 89
* 7238 1
= 9634 5
imp 9635 89
all 9636
imp 9637 89
+ 765 5
= 9639 7275
imp 9640 89
all 9641
imp 9642 89
imp 9643 89
imp 7274 9644
imp 9645 89
imp 9638 9646
imp 7282 9647
+ 9599 112
* 9389 9649
= 169 7284
imp 9651 89
all 9652
imp 9653 89
+ 7289 17
= 798 9655
imp 9656 89
all 9657
imp 9658 89
imp 9659 89
imp 9654 9660
imp 9661 89
* 7284 1
= 9663 5
imp 9664 89
all 9665
imp 9666 89
+ 798 5
= 9668 9655
imp 9669 89
all 9670
imp 9671 89
imp 9672 89
imp 9654 9673
imp 9674 89
imp 9667 9675
imp 9662 9676
all 9677
= 169 7840
imp 9679 89
all 9680
imp 9681 89
+ 7845 17
= 1036 9683
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
imp 9682 9688
imp 9689 89
* 7840 1
= 9691 5
imp 9692 89
all 9693
imp 9694 89
+ 1036 5
= 9696 9683
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 9682 9701
imp 9702 89
imp 9695 9703
imp 9690 9704
all 9705
all 9706
= 1179 540
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
imp 538 9712
imp 9713 89
+ 1179 5
= 9715 540
imp 9716 89
all 9717
imp 9718 89
imp 9719 89
imp 538 9720
imp 9721 89
imp 552 9722
imp 9714 9723
all 9724
all 9725
all 9726
spec 566 590 1961
spec 9727 446 9728
spec 9707 5 9729
spec 9678 1 9730
spec 9648 9650 9731
mp 606 9732 1961
= 8739 9452
imp 9734 89
all 9735
imp 9736 89
* 848 597
s 9738
* 9739 127
s 9740
= 9634 9741
imp 9742 89
all 9743
imp 9744 89
* 9741 5
= 9634 9746
imp 9747 89
all 9748
imp 9749 89
imp 9745 9750
= 9663 17
imp 9752 89
all 9753
imp 9754 89
= 9663 69
imp 9756 89
all 9757
imp 9758 89
imp 9755 9759
all 9760
spec 346 9386 1961
spec 9761 9389 9762
spec 9751 9649 9763
= 7 590
imp 9765 89
all 9766
imp 9767 89
* 6 597
s 9769
* 9770 1
= 9771 9741
imp 9772 89
all 9773
imp 9774 89
imp 9768 9775
spec 9776 5 1961
mp 589 9777 1961
mp 9737 9764 9778
mp 9633 9733 9779
intro 9780
intro 9781
gen 9782
gen 9783
mp 9467 9629 9784
intro 9785
mp 9470 9476 9786
intro 9787
mp 9438 1961 9788
intro 9789
gen 9790
mp 9397 9420 9791
intro 9792
dne 9793
intro 9794
intro 9795
intro 9796
gen 9797
gen 9798
gen 9799
gen 9800
mp 630 9380 9801
intro 9802
mp 538 1961 1961
intro 9804
intro 9805
mp 546 1961 9806
intro 9807
dne 9808
mp 538 1961 9809
mp 544 1961 1961
intro 9811
intro 9812
mp 546 1961 9813
intro 9814
dne 9815
+ 590 17
= 9817 9421
imp 9818 89
all 9819
imp 9820 89
= 8661 17
imp 9822 89
all 9823
+ 8113 127
= 1596 9825
imp 9826 89
all 9827
imp 9828 89
* 8 8073
+ 9830 112
= 9817 9831
spec 9827 8 1961
* 18 8108
+ 9834 127
= 2297 9835
* 5 8073
+ 9837 112
subst 4835 590 9838 1961 4944
* 17 8108
+ 9840 127
+ 9841 1
= 9842 9835
* 8108 5
= 1 9844
refl 8661
law 9846
subst 9845 8661 17 1961 9847
subst 5498 17 8661 9848 5506
+ 9841 9844
= 9850 1
* 127 446
* 1 9852
* 5 9852
+ 3957 112
+ 9854 9855
+ 5 9856
+ 4946 9857
+ 9853 9858
+ 1 9859
= 1 9835
= 9835 1
+ 9854 3957
+ 5 9863
+ 4946 9864
+ 9853 9865
+ 1 9866
+ 9867 112
* 446 590
* 5 9869
* 17 9869
+ 9871 3959
+ 17 9872
+ 4635 9873
+ 9870 9874
+ 5 9875
+ 9876 127
= 9877 1
+ 9866 112
+ 1 9879
+ 9875 127
+ 5 9881
= 9882 8
= 9881 1
+ 9865 112
+ 9853 9885
+ 9874 127
+ 9870 9887
+ 9870 1
= 9888 9889
= 9887 1
+ 9864 112
+ 4946 9892
+ 9873 127
+ 4635 9894
+ 4635 1
= 9895 9896
= 9894 1
+ 9863 112
+ 5 9899
+ 9872 127
+ 17 9901
= 9902 25
+ 9872 1
+ 3959 1
+ 9871 9905
= 9904 9906
* 590 597
* 112 9908
+ 9909 5
+ 9910 1
+ 9909 8
= 9911 9912
all 9913
spec 23 9854 1961
spec 9914 3957 9915
spec 9907 112 9916
refl 9900
law 9918
subst 9903 9899 9856 9917 9919
+ 9873 1
+ 17 9904
= 9921 9922
+ 112 8
= 159 9924
all 9925
spec 23 5 1961
spec 9926 9863 9927
spec 9923 112 9928
subst 9898 9900 9857 9920 9929
refl 9893
law 9931
subst 9897 9892 9857 9930 9932
+ 9874 1
+ 4635 9921
= 9934 9935
+ 4637 5
+ 9937 1
+ 4637 8
= 9938 9939
all 9940
spec 23 4946 1961
spec 9941 9864 9942
spec 9936 112 9943
subst 9891 9893 9858 9933 9944
refl 9886
law 9946
subst 9890 9885 9858 9945 9947
+ 9875 1
+ 9870 9934
= 9949 9950
* 17 9908
+ 9952 5
+ 9953 1
+ 9952 8
= 9954 9955
all 9956
spec 23 9853 1961
spec 9957 9865 9958
spec 9951 112 9959
subst 9884 9886 9859 9948 9960
refl 9880
law 9962
subst 9883 9879 9859 9961 9963
+ 9876 1
+ 5 9949
= 9965 9966
spec 23 1 1961
spec 22 9866 9968
spec 9967 112 9969
subst 9878 9880 9860 9964 9970
= 9835 5129
= 9834 1
+ 9852 446
+ 51 9974
* 13 9975
+ 5 17
+ 9869 590
+ 51 9978
* 9977 9979
= 9980 1
+ 9853 4946
+ 1 9982
+ 9983 9864
+ 9870 4635
+ 5 9985
+ 9986 9873
= 9987 1
+ 9982 9864
+ 1 9989
+ 9985 9873
+ 5 9991
= 9992 8
+ 9985 1
+ 9870 9896
= 9994 9995
spec 9957 4946 9958
spec 9996 9864 9997
refl 9990
law 9999
subst 9993 9989 9866 9998 10000
+ 9986 1
+ 5 9994
= 10002 10003
spec 22 9982 9968
spec 10004 9864 10005
subst 9988 9990 9867 10001 10006
* 1 9975
* 5 9975
+ 10008 10009
* 5 9979
* 17 9979
+ 10011 10012
= 10013 1
+ 9983 10009
+ 9986 10012
= 10016 10002
= 10012 1
* 5 51
* 5 9974
+ 10019 10020
* 17 51
* 17 9978
+ 10022 10023
= 10024 1
+ 5 10020
+ 17 10023
= 10027 25
+ 9869 1
* 17 10029
+ 9871 70
= 10030 10031
* 112 8
+ 148 335
= 10033 10034
all 10035
spec 74 5 1961
spec 10036 9852 10037
spec 10032 446 10038
refl 10026
law 10040
subst 10028 10020 9863 10039 10041
+ 1 10023
= 10024 10043
spec 53 5 1961
refl 10021
law 10046
subst 10044 10019 5 10045 10047
subst 10025 10026 9864 10042 10048
* 17 313
+ 10022 70
= 10050 10051
spec 10036 51 10037
spec 10052 9974 10053
subst 10018 10021 9864 10049 10054
refl 10015
law 10056
subst 10017 10009 9864 10055 10057
+ 1 10012
= 10013 10059
= 10011 1
* 1 9974
+ 52 10062
* 5 9978
+ 10019 10064
= 10065 1
+ 1 10062
+ 5 10064
= 10068 8
* 5 10029
+ 9870 59
= 10070 10071
spec 74 1 1961
spec 73 9852 10073
spec 10072 446 10074
refl 10067
law 10076
subst 10069 10062 9982 10075 10077
+ 1 10064
= 10065 10079
spec 53 1 1961
refl 10063
law 10082
subst 10080 52 1 10081 10083
subst 10066 10067 9983 10078 10084
* 5 313
+ 10019 59
= 10086 10087
spec 73 51 10073
spec 10088 9974 10089
subst 10061 10063 9983 10085 10090
refl 10010
law 10092
subst 10060 10008 9983 10091 10093
subst 10014 10015 9984 10058 10094
* 9977 1
+ 59 70
= 10096 10097
spec 80 1 1961
spec 79 5 10099
spec 10098 9975 10100
subst 9981 10010 9984 10095 10101
subst 9981 9984 9867 10007 10102
* 13 8073
* 9977 8108
= 10105 10096
= 8108 1
+ 9974 51
+ 9978 51
= 10109 1
+ 51 446
+ 9852 10111
+ 9869 313
+ 51 10029
= 10113 10114
+ 9908 8
+ 9908 1
+ 5 10117
= 10116 10118
all 10119
spec 34 9852 1961
spec 10120 51 10121
spec 10115 446 10122
+ 9852 2125
+ 9869 1977
= 10125 10029
spec 3331 51 3332
refl 10124
law 10128
subst 10126 2125 10111 10127 10129
+ 9978 1
+ 9869 1030
= 10131 10132
+ 9908 5
+ 10134 1
= 10135 10116
all 10136
spec 23 9852 1961
spec 10137 446 10138
spec 10133 51 10139
subst 10110 10124 10112 10130 10140
subst 10110 10112 9975 10123 10141
s 9974
= 1 10109
+ 9974 0
s 10145
+ 9978 0
s 10147
= 10148 193
add0 9974
law 10150
refl 10146
law 10152
subst 10149 10145 9974 10151 10153
addS 9974 0
law 10155
subst 10110 10146 10143 10154 10156
refl 10108
law 10158
subst 10144 10108 10143 10157 10159
= 8108 193
= 8107 1
+ 51 127
* 10163 446
* 10111 590
= 10165 1
+ 446 9852
spec 3331 9852 3332
+ 9510 9852
* 51 590
+ 10170 9869
+ 1 9869
= 10171 10172
spec 56 446 1961
refl 10169
law 10175
subst 10173 9510 446 10174 10176
* 10111 1
* 446 1
+ 55 10179
= 10178 10180
spec 2348 127 2349
spec 10181 446 10182
subst 10166 10169 10167 10177 10183
subst 10166 10167 9974 10168 10184
= 8107 3950
= 638 1
= 1730 5134
spec 15 127 1961
spec 10188 51 10189
= 1 2125
= 2125 1
+ 127 0
s 10193
+ 446 0
s 10195
= 10196 193
add0 127
law 10198
refl 10194
law 10200
subst 10197 10193 127 10199 10201
addS 127 0
law 10203
subst 10192 10194 636 10202 10204
refl 2046
law 10206
subst 10191 2046 636 10205 10207
subst 10187 2046 10163 10190 10208
refl 8072
law 10210
subst 10186 636 10163 10209 10211
subst 10162 10164 9974 10185 10212
refl 8073
law 10214
subst 10161 8072 9974 10213 10215
subst 10107 10143 10108 10160 10216
subst 10107 10108 9975 10142 10217
refl 10104
law 10219
subst 10106 8073 9975 10218 10220
= 9834 8113
spec 9362 1 9363
refl 9830
law 10224
subst 10222 8 13 10223 10225
subst 9973 10104 9976 10221 10226
subst 9973 9976 9867 10103 10227
refl 9831
law 10229
subst 9972 9830 9867 10228 10230
subst 9862 9868 9860 9971 10231
subst 9861 9831 9860 10232 10230
+ 9857 9983
+ 3959 127
+ 9871 10235
+ 17 10236
+ 10237 9986
= 10238 1
+ 4946 9856
+ 9853 10240
+ 1 10241
+ 5 10242
+ 4635 10236
+ 9870 10244
+ 5 10245
+ 17 10246
= 10247 1
+ 5 10241
+ 1 10249
+ 17 10245
+ 5 10251
= 10252 8
= 10251 1
+ 5 10240
+ 9853 10255
+ 17 10244
+ 9870 10257
= 10258 9889
+ 17 9896
+ 4635 25
= 10260 10261
+ 5 113
= 9924 10263
all 10264
spec 34 5 1961
spec 10265 4946 10266
spec 10262 9856 10267
refl 10256
law 10269
subst 10259 10255 9858 10268 10270
+ 17 9889
+ 9870 25
= 10272 10273
spec 10265 9853 10266
spec 10274 10240 10275
subst 10254 10256 9859 10271 10276
refl 10250
law 10278
subst 10253 10249 9859 10277 10279
spec 10265 1 10266
spec 32 10241 10281
subst 10248 10250 9860 10280 10282
+ 9856 9983
+ 5 10284
+ 10236 9986
+ 17 10286
= 10287 25
= 10286 1
+ 4946 9855
+ 9853 10290
+ 1 10291
+ 9854 10292
+ 4635 10235
+ 9870 10294
+ 5 10295
+ 9871 10296
= 10297 1
+ 9854 10291
+ 1 10299
+ 9871 10295
+ 5 10301
= 10302 8
= 10301 1
+ 9854 10290
+ 9853 10305
+ 9871 10294
+ 9870 10307
= 10308 9889
+ 9871 9896
+ 9871 1
+ 4635 10311
= 10310 10312
+ 9909 1
+ 5 10314
= 9912 10315
all 10316
spec 34 9854 1961
spec 10317 4946 10318
spec 10313 9855 10319
refl 10306
law 10321
subst 10309 10305 10240 10320 10322
+ 9871 9889
+ 9870 10311
= 10324 10325
spec 10317 9853 10318
spec 10326 10290 10327
subst 10304 10306 10241 10323 10328
refl 10300
law 10330
subst 10303 10299 10241 10329 10331
+ 9871 8
+ 5 10311
= 10333 10334
spec 10317 1 10318
spec 10335 10291 10336
subst 10298 10300 10242 10332 10337
+ 9855 9983
+ 9854 10339
+ 10235 9986
+ 9871 10341
= 10342 10311
= 10341 1
+ 4946 112
+ 9853 10345
+ 1 10346
+ 3957 10347
+ 4635 127
+ 9870 10349
+ 5 10350
+ 3959 10351
= 10352 1
+ 3957 10346
+ 1 10354
+ 3959 10350
+ 5 10356
= 10357 8
= 10356 1
+ 3957 10345
+ 9853 10360
+ 3959 10349
+ 9870 10362
= 10363 9889
+ 3959 9896
+ 4635 9905
= 10365 10366
* 112 597
+ 10368 8
+ 10368 1
+ 5 10370
= 10369 10371
all 10372
spec 34 3957 1961
spec 10373 4946 10374
spec 10367 112 10375
refl 10361
law 10377
subst 10364 10360 10290 10376 10378
+ 3959 9889
+ 9870 9905
= 10380 10381
spec 10373 9853 10374
spec 10382 10345 10383
subst 10359 10361 10291 10379 10384
refl 10355
law 10386
subst 10358 10354 10291 10385 10387
+ 3959 8
+ 5 9905
= 10389 10390
spec 10373 1 10374
spec 10391 10346 10392
subst 10353 10355 10292 10388 10393
+ 112 9983
+ 3957 10395
+ 127 9986
+ 3959 10397
= 10398 9905
= 10397 1
+ 112 9982
+ 1 10401
+ 127 9985
+ 5 10403
= 10404 8
= 10403 1
+ 112 4946
+ 9853 10407
+ 127 4635
+ 9870 10409
= 10410 9889
= 128 5129
spec 15 112 1961
spec 10412 4946 10413
refl 10408
law 10415
subst 10411 10407 10345 10414 10416
+ 127 9889
+ 9870 128
= 10418 10419
+ 446 8
+ 5 1730
= 10421 10422
all 10423
spec 34 112 1961
spec 10424 9853 10425
spec 10420 4946 10426
subst 10406 10408 10346 10417 10427
refl 10402
law 10429
subst 10405 10401 10346 10428 10430
spec 10424 1 10425
spec 2289 9982 10432
subst 10400 10402 10347 10431 10433
refl 10396
law 10435
subst 10399 10395 10347 10434 10436
+ 10235 1
+ 3959 128
= 10438 10439
+ 10368 5
+ 10441 1
= 10442 10369
all 10443
spec 23 3957 1961
spec 10444 112 10445
spec 10440 9983 10446
subst 10344 10396 10348 10437 10447
subst 10344 10348 10292 10394 10448
refl 10340
law 10450
subst 10343 10339 10292 10449 10451
+ 10236 1
+ 9871 10438
= 10453 10454
spec 9914 9855 9915
spec 10455 9983 10456
subst 10289 10340 10293 10452 10457
subst 10289 10293 10242 10338 10458
refl 10285
law 10460
subst 10288 10284 10242 10459 10461
+ 10237 1
+ 17 10453
= 10463 10464
spec 9926 9856 9927
spec 10465 9983 10466
subst 10239 10285 10243 10462 10467
subst 10239 10243 9860 10283 10468
+ 9857 8661
+ 10237 9844
= 10471 10463
= 9844 1
* 9975 1
* 9979 5
= 10475 1
* 9974 1
+ 55 10477
* 9978 5
+ 244 10479
= 10480 1
+ 1 10477
+ 5 10479
= 10483 8
= 10479 1
* 9852 1
+ 10486 10179
* 9869 5
+ 10488 4643
= 10489 1
+ 9853 10179
+ 9870 4643
= 10492 9889
spec 3951 1 3952
refl 10491
law 10495
subst 10493 10179 4946 10494 10496
+ 1 4643
= 10489 10498
= 10488 1
* 127 4946
* 446 4635
= 10502 1
* 3664 446
* 3957 1
* 5 10179
= 10505 10506
spec 85 127 3661
spec 10507 446 10508
* 127 1
* 10510 446
* 3970 590
= 10512 3950
= 10179 4946
spec 66 127 1961
spec 10514 1 10515
refl 10511
law 10517
subst 10513 10510 3664 10516 10518
= 1 10512
* 3970 1
* 446 59
= 10521 10522
* 4643 1
* 590 59
= 10524 10525
all 10526
spec 86 127 1961
spec 10527 1 10528
spec 10523 446 10529
subst 10520 10511 10501 10530 10518
subst 10503 10511 10504 10519 10531
subst 10503 10504 9853 10509 10532
* 127 10179
* 446 4643
= 10535 10179
refl 10534
law 10537
subst 10536 10179 4946 10494 10538
* 9869 1
* 446 3924
= 10540 10541
spec 10527 446 10528
spec 10542 1 10543
subst 10500 10534 10501 10539 10544
subst 10500 10501 9853 10533 10545
refl 10487
law 10547
subst 10499 10486 9853 10546 10548
subst 10490 10491 9982 10497 10549
* 9978 1
+ 10540 3924
= 10551 10552
* 10134 1
* 9908 1
+ 10555 59
= 10554 10556
all 10557
spec 80 9852 1961
spec 10558 446 10559
spec 10553 1 10560
subst 10485 10487 9982 10550 10561
refl 10482
law 10563
subst 10484 10477 9982 10562 10564
+ 1 10479
= 10480 10566
spec 56 1 1961
refl 10478
law 10569
subst 10567 55 1 10568 10570
subst 10481 10482 9983 10565 10571
* 9979 1
+ 55 10551
= 10573 10574
spec 2348 9974 2349
spec 10575 1 10576
subst 10476 10478 9983 10572 10577
= 9844 64
subst 10579 8073 9975 10218 9847
subst 10473 10474 9983 10578 10580
refl 10470
law 10582
subst 10472 8661 9983 10581 10583
+ 1 9844
= 9850 10585
= 9841 1
= 9841 5129
= 9840 1
= 9840 70
refl 9837
law 10591
subst 10590 8073 9975 10218 10592
subst 10589 10009 9864 10055 10593
refl 9838
law 10595
subst 10588 9837 9864 10594 10596
subst 10587 9892 9857 9930 10597
+ 9838 8661
refl 10599
law 10600
subst 10586 9838 9857 10598 10601
subst 9851 10470 10234 10584 10602
subst 9851 10234 9860 10469 10603
subst 9851 9860 9831 10233 10604
subst 9843 8661 17 9849 10605
subst 9836 9838 590 9839 10606
mp 9832 9833 10607
intro 10608
mp 9829 1961 10609
intro 10610
gen 10611
mp 9824 1961 10612
intro 10613
dne 10614
mp 9821 1961 10615
intro 10616
gen 10617
mp 543 9816 10618
intro 10619
dne 10620
mp 557 9810 10621
intro 10622
intro 10623
intro 10624
gen 10625
gen 10626
gen 10627
gen 10628
gen 10629
mp 567 9803 10630
intro 10631
+ 4826 17
* 741 10633
+ 112 10634
= 10635 1
* 1 3942
* 112 112
* 17 10638
* 1 10639
+ 17 3942
+ 5 10641
+ 10640 10642
+ 10637 10643
+ 3654 10644
+ 64 10645
* 5 10633
+ 10647 112
* 10648 636
+ 10649 17
= 1 10650
= 10650 1
+ 10640 10641
+ 10637 10653
+ 3654 10654
+ 64 10655
+ 10656 5
* 17 127
* 5 10658
* 112 127
* 5 10660
* 127 127
* 112 10662
* 5 10663
+ 112 10660
+ 10664 10665
+ 10661 10666
+ 10659 10667
+ 3342 10668
+ 10669 17
= 10670 1
+ 10655 5
+ 64 10672
+ 10668 17
+ 3342 10674
+ 3342 1
= 10675 10676
= 10674 1
+ 10654 5
+ 3654 10679
+ 10667 17
+ 10659 10681
+ 10659 1
= 10682 10683
= 10681 1
+ 10653 5
+ 10637 10686
+ 10666 17
+ 10661 10688
+ 10661 1
= 10689 10690
= 10688 1
+ 10641 5
+ 10640 10693
+ 10665 17
+ 10664 10695
+ 10664 1
= 10696 10697
= 10695 1
+ 5 3942
+ 17 10700
+ 112 25
+ 17 113
= 10702 10703
spec 2290 5 2291
spec 10704 3942 10705
+ 3942 5
+ 17 10707
+ 10660 17
+ 112 10709
= 10710 113
+ 10660 1
+ 1 10660
= 10712 10713
spec 15 3942 1961
spec 10714 5 10715
refl 10708
law 10717
subst 10711 10707 10700 10716 10718
+ 10665 1
+ 112 10712
= 10720 10721
spec 2310 3942 2311
spec 10722 5 10723
subst 10699 10708 10701 10719 10724
subst 10699 10701 10642 10706 10725
refl 10694
law 10727
subst 10698 10693 10642 10726 10728
+ 10666 1
+ 10664 10720
= 10730 10731
* 446 446
* 127 10733
* 17 10734
+ 10735 5
+ 10736 1
+ 10735 8
= 10737 10738
all 10739
spec 23 10640 1961
spec 10740 10641 10741
spec 10732 5 10742
subst 10692 10694 10643 10729 10743
refl 10687
law 10745
subst 10691 10686 10643 10744 10746
+ 10667 1
+ 10661 10730
= 10748 10749
* 17 9852
+ 10751 5
+ 10752 1
+ 10751 8
= 10753 10754
all 10755
spec 23 10637 1961
spec 10756 10653 10757
spec 10750 5 10758
subst 10685 10687 10644 10747 10759
refl 10680
law 10761
subst 10684 10679 10644 10760 10762
+ 10668 1
+ 10659 10748
= 10764 10765
* 112 446
* 17 10767
+ 10768 5
+ 10769 1
+ 10768 8
= 10770 10771
all 10772
spec 23 3654 1961
spec 10773 10654 10774
spec 10766 5 10775
subst 10678 10680 10645 10763 10776
refl 10673
law 10778
subst 10677 10672 10645 10777 10779
+ 10669 1
+ 3342 10764
= 10781 10782
+ 10707 1
+ 3942 8
= 10784 10785
all 10786
spec 23 64 1961
spec 10787 10655 10788
spec 10783 5 10789
subst 10671 10673 10646 10780 10790
= 10650 42
= 10649 1
+ 10637 17
+ 64 10794
* 10795 2381
+ 10661 112
+ 3342 10797
* 10798 10163
= 10799 1
+ 64 3654
+ 10801 10654
+ 3342 10659
+ 10803 1
+ 3342 10683
= 10804 10805
spec 10787 3654 10788
spec 10806 10654 10807
* 64 2381
* 10794 2381
+ 10809 10810
* 3342 10163
* 10797 10163
+ 10812 10813
= 10814 1
+ 10801 10810
+ 10803 10813
= 10817 10804
= 10813 1
+ 10637 10640
+ 10820 10641
+ 10661 10664
+ 10822 1
+ 10661 10697
= 10823 10824
spec 10756 10640 10757
spec 10825 10641 10826
* 10637 2381
* 17 2381
+ 10828 10829
* 10661 10163
* 112 10163
+ 10831 10832
= 10833 1
+ 10820 10829
+ 10822 10832
= 10836 10823
= 10832 1
+ 10022 3942
* 112 51
+ 10840 10660
= 10841 10713
spec 53 17 1961
refl 10839
law 10844
subst 10842 10022 17 10843 10845
* 112 313
+ 10840 335
= 10847 10848
* 127 8
* 127 5
+ 10851 10510
= 10850 10852
all 10853
spec 74 17 1961
spec 10854 51 10855
spec 10849 112 10856
subst 10838 10839 10641 10846 10857
refl 10835
law 10859
subst 10837 10829 10641 10858 10860
+ 1 10832
= 10833 10862
= 10831 1
* 10637 51
* 10637 112
+ 10865 10866
* 10661 51
* 10661 127
+ 10868 10869
= 10870 1
+ 10637 10866
+ 10661 10869
= 10873 10690
= 10869 1
* 3942 112
* 1 10876
* 10660 127
* 5 10878
= 10879 59
* 10660 1
* 112 10510
= 10881 10882
* 10851 1
* 127 59
= 10884 10885
all 10886
spec 86 17 1961
spec 10887 112 10888
spec 10883 112 10889
refl 10877
law 10891
subst 10880 10876 10639 10890 10892
* 10661 1
* 5 10881
= 10894 10895
spec 85 3942 3661
spec 10896 112 10897
subst 10875 10877 10640 10893 10898
refl 10872
law 10900
subst 10874 10866 10640 10899 10901
+ 1 10869
= 10870 10903
spec 53 10637 1961
refl 10867
law 10906
subst 10904 10865 10637 10905 10907
subst 10871 10872 10820 10902 10908
* 10661 313
+ 10868 10894
= 10910 10911
* 10751 8
* 10751 5
* 10751 1
+ 10914 10915
= 10913 10916
all 10917
spec 74 10637 1961
spec 10918 51 10919
spec 10912 112 10920
subst 10864 10867 10820 10909 10921
refl 10830
law 10923
subst 10863 10828 10820 10922 10924
subst 10834 10835 10821 10861 10925
* 10797 1
+ 10894 335
= 10927 10928
* 10752 1
+ 10915 59
= 10930 10931
all 10932
spec 80 10637 1961
spec 10933 17 10934
spec 10929 2381 10935
subst 10819 10830 10821 10926 10936
subst 10819 10821 10654 10827 10937
refl 10816
law 10939
subst 10818 10810 10654 10938 10940
+ 1 10813
= 10814 10942
= 10812 1
* 64 51
+ 10945 2596
* 3342 51
+ 10947 3343
= 10948 1
+ 64 2596
+ 3342 3343
= 10951 10676
refl 10950
law 10953
subst 10952 2596 3654 3663 10954
+ 1 3343
= 10948 10956
spec 53 64 1961
refl 10946
law 10959
subst 10957 10945 64 10958 10960
subst 10949 10950 10801 10955 10961
* 3342 313
+ 10947 3658
= 10963 10964
* 3942 8
* 3942 5
+ 10967 4005
= 10966 10968
all 10969
spec 74 64 1961
spec 10970 51 10971
spec 10965 112 10972
subst 10944 10946 10801 10962 10973
refl 10811
law 10975
subst 10943 10809 10801 10974 10976
subst 10815 10816 10802 10941 10977
* 10798 1
+ 3658 10927
= 10979 10980
* 10707 1
+ 4005 59
= 10982 10983
all 10984
spec 80 64 1961
spec 10985 10794 10986
spec 10981 2381 10987
subst 10800 10811 10802 10978 10988
subst 10800 10802 10656 10808 10989
* 10795 380
* 10798 636
= 10992 10979
= 636 1
spec 10412 51 10413
= 1 2046
= 2046 1
+ 112 0
s 10998
= 10194 193
add0 112
law 11001
refl 10999
law 11003
subst 11000 10998 112 11002 11004
addS 112 0
law 11006
subst 10997 10999 380 11005 11007
refl 1966
law 11009
subst 10996 1966 380 11008 11010
subst 10994 1966 2381 10995 11011
refl 10991
law 11013
subst 10993 380 2381 11012 11014
* 1 636
= 10649 11016
= 10648 1
+ 64 10637
+ 11019 17
+ 3342 10661
+ 11021 1
+ 3342 10690
= 11022 11023
spec 10787 10637 10788
spec 11024 17 11025
= 10648 2297
= 10647 1
* 1 10700
* 5 25
+ 3342 59
= 11030 11031
spec 73 5 10073
spec 11032 3942 11033
= 10647 59
= 10633 1
= 10633 42
= 10510 3664
spec 66 112 1961
spec 11038 17 11039
refl 523
law 11041
subst 11037 430 3942 11040 11042
subst 11036 10707 10700 10716 11043
refl 526
law 11045
subst 11035 523 10700 11044 11046
subst 11028 11029 11019 11034 11047
refl 527
law 11049
subst 11027 526 11019 11048 11050
subst 11018 11020 10795 11026 11051
refl 528
law 11053
subst 11017 527 10795 11052 11054
subst 10793 10991 10796 11015 11055
subst 10793 10796 10656 10990 11056
refl 529
law 11058
subst 10792 528 10656 11057 11059
subst 10652 10657 10646 10791 11060
subst 10651 529 10646 11061 11059
+ 10640 10700
+ 10637 11063
+ 3654 11064
+ 64 11065
+ 17 11066
+ 17 10660
+ 10664 11068
+ 10661 11069
+ 10659 11070
+ 3342 11071
+ 112 11072
= 11073 1
+ 17 11065
+ 64 11075
+ 112 11071
+ 3342 11077
= 11078 10676
= 11077 1
+ 17 11064
+ 3654 11081
+ 112 11070
+ 10659 11083
= 11084 10683
= 11083 1
+ 17 11063
+ 10637 11087
+ 112 11069
+ 10661 11089
= 11090 10690
= 11089 1
+ 10640 10701
+ 112 11068
+ 10664 11094
= 11095 10697
refl 11093
law 11097
subst 11096 10701 10642 10706 11098
+ 112 10697
+ 10664 113
= 11100 11101
spec 2290 10640 2291
spec 11102 10700 11103
subst 11092 11093 10643 11099 11104
refl 11088
law 11106
subst 11091 11087 10643 11105 11107
+ 112 10690
+ 10661 113
= 11109 11110
spec 2290 10637 2291
spec 11111 11063 11112
subst 11086 11088 10644 11108 11113
refl 11082
law 11115
subst 11085 11081 10644 11114 11116
+ 112 10683
+ 10659 113
= 11118 11119
spec 2290 3654 2291
spec 11120 11064 11121
subst 11080 11082 10645 11117 11122
refl 11076
law 11124
subst 11079 11075 10645 11123 11125
+ 112 10676
+ 3342 113
= 11127 11128
spec 2290 64 2291
spec 11129 11065 11130
subst 11074 11076 10646 11126 11131
= 10635 113
= 10634 1
+ 1 2353
+ 51 11135
* 11136 10700
* 5 127
+ 5 11138
+ 51 11139
* 11140 11068
= 11141 1
+ 3654 10820
+ 64 11143
+ 10700 11144
+ 10659 10822
+ 3342 11146
+ 11068 11147
= 11148 1
+ 10640 3942
+ 10637 11150
+ 3654 11151
+ 64 11152
+ 5 11153
+ 10664 10660
+ 10661 11155
+ 10659 11156
+ 3342 11157
+ 17 11158
= 11159 1
+ 5 11152
+ 64 11161
+ 17 11157
+ 3342 11163
= 11164 10676
= 11163 1
+ 5 11151
+ 3654 11167
+ 17 11156
+ 10659 11169
= 11170 10683
= 11169 1
+ 5 11150
+ 10637 11173
+ 17 11155
+ 10661 11175
= 11176 10690
+ 17 10697
+ 10664 25
= 11178 11179
spec 10265 10640 10266
spec 11180 3942 11181
refl 11174
law 11183
subst 11177 11173 11063 11182 11184
+ 17 10690
+ 10661 25
= 11186 11187
spec 10265 10637 10266
spec 11188 11150 11189
subst 11172 11174 11064 11185 11190
refl 11168
law 11192
subst 11171 11167 11064 11191 11193
+ 17 10683
+ 10659 25
= 11195 11196
spec 10265 3654 10266
spec 11197 11151 11198
subst 11166 11168 11065 11194 11199
refl 11162
law 11201
subst 11165 11161 11065 11200 11202
+ 17 10676
+ 3342 25
= 11204 11205
spec 10265 64 10266
spec 11206 11152 11207
subst 11160 11162 11066 11203 11208
+ 3942 11144
+ 5 11210
+ 10660 11147
+ 17 11212
= 11213 25
= 11212 1
+ 3942 11143
+ 64 11216
+ 10660 11146
+ 3342 11218
= 11219 10676
= 11218 1
+ 3942 10820
+ 3654 11222
+ 10660 10822
+ 10659 11224
= 11225 10683
= 11224 1
+ 3942 10640
+ 10637 11228
+ 10660 10664
+ 10661 11230
= 11231 10690
spec 10714 10640 10715
refl 11229
law 11234
subst 11232 11228 11150 11233 11235
+ 10660 10690
+ 10661 10712
= 11237 11238
+ 9852 8
+ 9852 1
+ 5 11241
= 11240 11242
all 11243
spec 34 3942 1961
spec 11244 10637 11245
spec 11239 10640 11246
subst 11227 11229 11151 11236 11247
refl 11223
law 11249
subst 11226 11222 11151 11248 11250
+ 10660 10683
+ 10659 10712
= 11252 11253
spec 11244 3654 11245
spec 11254 10820 11255
subst 11221 11223 11152 11251 11256
refl 11217
law 11258
subst 11220 11216 11152 11257 11259
+ 10660 10676
+ 3342 10712
= 11261 11262
spec 11244 64 11245
spec 11263 11143 11264
subst 11215 11217 11153 11260 11265
refl 11211
law 11267
subst 11214 11210 11153 11266 11268
+ 11068 1
+ 17 10712
= 11270 11271
spec 9926 3942 9927
spec 11272 11144 11273
subst 11149 11211 11154 11269 11274
subst 11149 11154 11066 11209 11275
* 51 10700
* 11135 10700
+ 11277 11278
* 51 11068
* 11139 11068
+ 11280 11281
= 11282 1
+ 10700 11278
+ 11068 11281
= 11285 11270
= 11281 1
+ 3654 10640
+ 11019 11288
+ 10659 10664
+ 11021 11290
= 11291 1
+ 10637 11288
+ 64 11293
+ 10661 11290
+ 3342 11295
= 11296 10676
+ 10661 10683
+ 10659 10690
= 11298 11299
+ 10751 1
+ 5 11301
= 10754 11302
all 11303
spec 34 10637 1961
spec 11304 3654 11305
spec 11300 10640 11306
refl 11294
law 11308
subst 11297 11293 11143 11307 11309
spec 11024 11288 11025
subst 11292 11294 11144 11310 11311
* 2353 10700
+ 11029 11313
* 5 11068
* 11138 11068
+ 11315 11316
= 11317 1
+ 11019 11313
+ 11021 11316
= 11320 11022
= 11316 1
* 2353 5
* 2353 3942
+ 11323 11324
* 11138 17
* 11138 10660
+ 11326 11327
= 11328 1
+ 3654 11324
+ 10659 11327
= 11331 10683
= 11327 1
* 112 3942
* 1 11334
* 127 10660
* 5 11336
= 11337 59
= 11336 1
* 430 112
* 4826 127
= 11341 3664
refl 11340
law 11343
subst 11342 430 3942 11040 11344
= 1 11341
* 4826 1
* 127 335
= 11347 11348
all 10523
spec 86 112 1961
spec 11350 17 11351
spec 11349 112 11352
subst 11346 11340 11334 11353 11344
subst 11339 11340 10876 11345 11354
subst 11339 10876 10639 10890 11355
refl 11335
law 11357
subst 11338 11334 10639 11356 11358
* 11138 1
* 5 10510
= 11360 11361
spec 85 112 3661
spec 11362 3942 11363
subst 11333 11335 10640 11359 11364
refl 11330
law 11366
subst 11332 11324 10640 11365 11367
+ 1 11327
= 11328 11369
= 11326 1
* 1 148
* 5 146
= 11373 59
spec 11038 5 11039
refl 11372
law 11376
subst 11374 148 3653 11375 11377
spec 11362 5 11363
subst 11371 11372 3654 11378 11379
refl 11325
law 11381
subst 11370 11323 3654 11380 11382
subst 11329 11330 11288 11368 11383
* 11138 25
+ 11326 11360
= 11385 11386
* 3936 8
* 3936 5
* 3936 1
+ 11389 11390
= 11388 11391
all 11392
spec 74 2353 1961
spec 11393 5 11394
spec 11387 3942 11395
subst 11322 11325 11288 11384 11396
refl 11319
law 11398
subst 11321 11313 11288 11397 11399
+ 1 11316
= 11317 11401
refl 11314
law 11403
subst 11402 11029 11019 11034 11404
subst 11318 11319 11289 11400 11405
* 11139 1
+ 59 11360
= 11407 11408
spec 79 2353 10099
spec 11409 10700 11410
subst 11287 11314 11289 11406 11411
subst 11287 11289 11144 11312 11412
refl 11284
law 11414
subst 11286 11278 11144 11413 11415
+ 1 11281
= 11282 11417
= 11280 1
* 51 3942
+ 244 11420
* 51 10660
+ 2323 11422
= 11423 1
+ 5 11420
+ 17 11422
= 11426 25
spec 56 3942 1961
refl 11425
law 11429
subst 11427 11420 3942 11428 11430
+ 1 11422
= 11423 11432
spec 56 5 1961
refl 11421
law 11435
subst 11433 244 5 11434 11436
subst 11424 11425 10700 11431 11437
* 51 25
+ 2323 55
= 11439 11440
* 51 8
+ 244 55
= 11442 11443
all 11444
spec 74 51 1961
spec 11445 5 11446
spec 11441 3942 11447
subst 11419 11421 10700 11438 11448
refl 11279
law 11450
subst 11418 11277 10700 11449 11451
subst 11283 11284 11145 11416 11452
* 11140 1
+ 55 11407
= 11454 11455
spec 2348 11135 2349
spec 11456 10700 11457
subst 11142 11279 11145 11453 11458
subst 11142 11145 11066 11276 11459
* 11136 523
* 11140 10633
= 11462 11454
refl 11461
law 11464
subst 11463 523 10700 11044 11465
* 1 10633
= 10634 11467
= 741 1
+ 11135 51
+ 11139 51
= 11471 1
+ 51 2353
+ 1 11473
+ 5 313
= 11475 2385
spec 34 1 1961
spec 33 51 11477
spec 11476 2353 11478
+ 2353 51
+ 1 11480
+ 11138 51
+ 5 11482
= 11483 8
+ 11138 1
+ 1 11138
= 11485 11486
spec 15 2353 1961
spec 11487 51 11488
refl 11481
law 11490
subst 11484 11480 11473 11489 11491
+ 11139 1
+ 5 11485
= 11493 11494
spec 22 2353 9968
spec 11495 51 11496
subst 11472 11481 11474 11492 11497
subst 11472 11474 11136 11479 11498
s 11135
= 1 11471
+ 11135 0
s 11502
+ 11139 0
s 11504
= 11505 193
add0 11135
law 11507
refl 11503
law 11509
subst 11506 11502 11135 11508 11510
addS 11135 0
law 11512
subst 11472 11503 11500 11511 11513
refl 11470
law 11515
subst 11501 11470 11500 11514 11516
= 741 193
= 643 1
* 2381 1
* 10163 5
= 11521 1
+ 55 335
+ 244 10851
= 11524 1
+ 1 335
+ 5 10851
= 11527 8
spec 11038 1 11039
refl 11526
law 11530
subst 11528 335 2353 11529 11531
+ 1 10851
= 11524 11533
refl 11523
law 11535
subst 11534 55 1 10568 11536
subst 11525 11526 11135 11532 11537
* 10163 1
+ 55 10510
= 11539 11540
spec 2348 112 2349
spec 11541 1 11542
subst 11522 11523 11135 11538 11543
= 643 64
refl 385
law 11546
subst 11545 380 2381 11012 11547
subst 11519 11520 11135 11544 11548
refl 522
law 11550
subst 11518 385 11135 11549 11551
subst 11469 11500 11470 11517 11552
subst 11469 11470 11136 11499 11553
refl 524
law 11555
subst 11468 522 11136 11554 11556
subst 11134 11461 11137 11466 11557
subst 11134 11137 11066 11460 11558
refl 525
law 11560
subst 11133 524 11066 11559 11561
subst 10636 11067 10646 11132 11562
subst 10636 10646 529 11062 11563
gen 11564
gen 11565
gen 11566
gen 11567
mp 534 10632 11568
intro 11569
imp 501 9393
all 11571
imp 11572 89
all 11573
imp 11574 89
imp 204 11575
all 11576
spec 11576 1 1961
spec 92 1 1961
mp 92 11578 11579
intro 11580
imp 384 9393
all 11582
imp 11583 89
all 11584
imp 11585 89
imp 234 11586
imp 11576 11587
all 11588
= 7 0
imp 11590 89
all 11591
imp 11592 89
imp 11593 512
all 11594
imp 11595 89
all 11596
imp 11597 89
imp 97 11598
ind 11576
* 6 112
s 11601
* 11602 1
* 264 0
s 11604
= 11603 11605
imp 11606 89
all 11607
imp 11608 89
imp 11593 11609
all 11610
spec 11596 0 1961
spec 181 1 1961
imp 97 186
imp 262 11614
imp 108 5874
imp 1267 11616
all 11617
spec 125 193 1961
spec 11618 0 11619
spec 11615 1 11620
mp 11593 11621 1961
spec 97 1 1961
mp 97 11622 11623
mp 180 11613 11624
intro 11625
dne 11626
intro 11627
gen 11628
mp 11611 11612 11629
intro 11630
intro 11631
mp 11599 11600 11632
spec 8620 5 8621
mp 102 11634 8623
mp 234 11635 1961
mp 204 1961 11636
= 7 636
imp 11638 89
all 11639
imp 11640 89
* 8108 17
s 11642
= 9403 11643
imp 11644 89
all 11645
imp 11646 89
imp 11641 11647
all 11648
imp 11649 89
all 11650
imp 11651 89
* 462 5
= 11653 9598
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
all 11658
= 113 112
imp 11660 89
all 11661
imp 11662 89
* 592 5
= 11664 9609
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 11670 89
imp 9384 11671
imp 9546 11672
imp 8106 11673
imp 8099 11674
imp 7654 8156
imp 326 11676
all 11677
* 760 5
s 9634
= 11679 11680
imp 11681 89
all 11682
imp 11683 89
imp 11684 89
all 11685
imp 11686 89
imp 234 11687
imp 8233 11688
imp 11678 11689
imp 8152 11690
all 11691
= 313 597
imp 11693 89
all 11694
imp 11695 89
= 59 765
imp 11697 89
all 11698
imp 11699 89
imp 445 11700
imp 326 11701
all 11702
* 793 5
* 7358 1
s 11705
= 11704 11706
imp 11707 89
all 11708
imp 11709 89
imp 11710 89
all 11711
imp 11712 89
imp 234 11713
imp 457 11714
imp 11703 11715
imp 11696 11716
all 11717
all 11718
spec 478 112 1961
spec 11719 17 11720
spec 11692 17 11721
spec 11675 5 11722
mp 441 11723 1961
mp 453 11724 1961
spec 92 17 1961
mp 11663 11725 11726
mp 815 11727 1961
= 7 638
imp 11729 89
all 11730
imp 11731 89
* 9739 17
s 11733
= 9771 11734
imp 11735 89
all 11736
imp 11737 89
imp 11732 11738
all 11739
imp 11740 89
all 11741
imp 11742 89
= 7 848
imp 11744 89
all 11745
imp 11746 89
* 8373 1
* 8404 17
s 11749
= 11748 11750
imp 11751 89
all 11752
imp 11753 89
imp 11747 11754
all 11755
imp 11756 89
all 11757
imp 11758 89
* 127 11734
+ 11760 17
* 9739 11761
s 11762
= 9771 11763
imp 11764 89
all 11765
imp 11766 89
imp 11732 11767
all 11768
* 17 9598
+ 11770 1
spec 11757 11771 1961
* 793 1
= 11773 5
imp 11774 89
all 11775
imp 11776 89
s 9844
* 9452 11778
* 112 11778
+ 11780 5
* 8108 11781
s 11782
= 1 11763
* 9739 1
s 11785
* 127 11786
+ 11787 1
* 9739 11788
s 11789
* 9741 11786
= 11790 11791
* 8404 1
s 11793
* 5 11794
+ 11795 1
* 8404 11796
s 11797
* 8404 5
s 11799
* 11800 11794
= 11798 11801
all 11802
spec 489 8108 1961
spec 11803 112 11804
spec 11792 5 11805
refl 11783
law 11807
subst 11784 11783 11779 11806 11808
= 1 127
imp 11810 89
* 9741 11734
= 9771 11812
imp 11813 89
all 11814
imp 11815 89
* 8404 446
s 11817
= 11773 11818
imp 11819 89
all 11820
imp 11821 89
* 11818 5
= 11773 11823
imp 11824 89
all 11825
imp 11826 89
imp 11822 11827
= 9691 17
imp 11829 89
all 11830
imp 11831 89
= 9691 69
imp 11833 89
all 11834
imp 11835 89
imp 11832 11836
all 11837
* 193 590
s 11839
spec 346 11840 1961
spec 11838 9452 11841
spec 11828 11778 11842
= 7 446
imp 11844 89
all 11845
imp 11846 89
= 11748 11818
imp 11848 89
all 11849
imp 11850 89
imp 9768 11851
spec 11852 1 1961
spec 210 1 1961
spec 209 127 11854
spec 349 1 1961
spec 348 127 11856
mp 11732 11857 1961
mp 3855 11855 11858
mp 11811 11859 1961
mp 11847 11853 11860
mp 9775 11843 11861
mp 11816 1961 11862
intro 11863
* 8404 112
s 11865
* 11818 11866
= 11748 11867
imp 11868 89
all 11869
imp 11870 89
subst 4710 1 127 1961 4784
* 848 765
s 11873
* 11874 1
= 11875 5
imp 11876 89
all 11877
imp 11878 89
* 11778 9452
= 1 11812
* 9741 1
* 1 9741
= 11882 11883
spec 66 9452 1961
spec 11884 11778 11885
refl 11779
law 11887
subst 11881 11779 11880 11886 11888
* 7328 1
= 11890 11734
imp 11891 89
all 11892
imp 11893 89
= 11875 11866
imp 11895 89
all 11896
imp 11897 89
* 11866 5
= 11875 11899
imp 11900 89
all 11901
imp 11902 89
imp 11898 11903
* 1022 798
s 11905
* 11906 1
= 11907 17
imp 11908 89
all 11909
imp 11910 89
= 11907 69
imp 11912 89
all 11913
imp 11914 89
imp 11911 11915
all 11916
spec 346 7299 1961
spec 11917 11778 11918
spec 11904 9452 11919
* 7299 17
= 11921 11778
spec 11892 17 1961
mp 11922 11923 1961
intro 11924
mp 11894 11920 11925
subst 11879 11880 11779 11889 11926
subst 11871 127 1 11872 11927
mp 11816 1961 11928
intro 11929
mp 11811 11864 11930
intro 11931
dne 11932
subst 11777 11779 11783 11809 11933
intro 11934
gen 11935
mp 11769 11772 11936
intro 11937
mp 11759 1961 11938
intro 11939
gen 11940
mp 11656 1961 11941
intro 11942
dne 11943
mp 11743 1961 11944
intro 11945
gen 11946
mp 11659 11728 11947
intro 11948
dne 11949
mp 11652 1961 11950
intro 11951
gen 11952
mp 11574 11637 11953
intro 11954
dne 11955
intro 11956
intro 11957
gen 11958
mp 11589 11633 11959
mp 11577 11581 11960
intro 11961
intro 11962
gen 11963
gen 11964
mp 521 11570 11965
intro 11966
s 148
* 17 11968
+ 11969 5
* 112 11970
s 11971
= 11972 1
* 17 17
* 5 11974
* 1 11975
+ 3666 3342
+ 11976 11977
+ 51 11978
s 430
* 11980 11968
= 1 11981
= 11981 1
+ 51 3342
+ 51 3666
* 11984 11985
+ 51 3942
+ 51 3653
* 11987 11988
= 11989 1
+ 11976 3342
+ 11985 11991
* 5 10639
+ 11993 3942
+ 11988 11994
= 11995 1
+ 3666 11991
+ 51 11997
+ 3653 11994
+ 51 11999
= 12000 313
+ 11993 1
+ 3653 12002
+ 3653 1
+ 11993 12004
= 12003 12005
+ 10658 8
+ 10658 1
+ 5 12008
= 12007 12009
all 12010
spec 34 3666 1961
spec 12011 11976 12012
spec 12006 3342 12013
refl 11998
law 12015
subst 12001 11997 11978 12014 12016
+ 11988 1
+ 51 12004
= 12018 12019
spec 2387 3666 2388
spec 12020 11991 12021
subst 11996 11998 11979 12017 12022
* 51 11985
* 3342 11985
+ 12024 12025
* 51 11988
* 3942 11988
+ 12027 12028
= 12029 1
+ 11985 12025
+ 11988 12028
= 12032 12018
= 12028 1
+ 3342 11976
+ 3942 1
+ 1 3942
= 12036 12037
spec 15 3342 1961
spec 12038 11976 12039
* 3342 3666
+ 10947 12041
* 3942 51
* 3942 3653
+ 12043 12044
= 12045 1
+ 3342 12041
+ 3942 12044
= 12048 12036
= 12044 1
* 1 11974
* 5 12051
* 5 10638
* 17 12053
= 12054 1
* 64 11974
spec 3660 11974 3662
* 59 11974
* 69 10638
* 1 10638
= 12059 12060
refl 12058
law 12062
subst 12061 59 64 3669 12063
= 1 12059
spec 3966 1 3967
spec 84 11974 12066
subst 12065 12058 12052 12067 12063
subst 12055 12058 12056 12064 12068
subst 12055 12056 11976 12057 12069
* 17 3666
* 5 12071
* 112 3653
* 17 12073
= 12074 70
= 12073 1
* 3666 17
* 3653 1
* 5 335
= 12078 12079
spec 85 17 3661
spec 12080 17 12081
* 70 17
* 148 112
= 12084 2353
spec 3996 1 3997
refl 12083
law 12087
subst 12085 70 3666 12086 12088
= 1 12084
spec 10887 1 10888
spec 3965 17 12091
subst 12090 12083 12071 12092 12088
subst 12076 12083 12077 12089 12093
subst 12076 12077 12051 12082 12094
refl 12072
law 12096
subst 12075 12071 12051 12095 12097
spec 4007 3666 4008
subst 12050 12072 12052 12098 12099
subst 12050 12052 11976 12070 12100
refl 12047
law 12102
subst 12049 12041 11976 12101 12103
+ 1 12044
= 12045 12105
spec 53 3342 1961
refl 12042
law 12108
subst 12106 10947 3342 12107 12109
subst 12046 12047 12035 12104 12110
* 3942 313
+ 12043 4005
= 12112 12113
* 10660 8
* 10660 5
+ 12116 10881
= 12115 12117
all 12118
spec 74 3342 1961
spec 12119 51 12120
spec 12114 3666 12121
subst 12034 12042 12035 12111 12122
subst 12034 12035 11991 12040 12123
refl 12031
law 12125
subst 12033 12025 11991 12124 12126
+ 1 12028
= 12029 12128
= 12027 1
* 51 51
* 51 3666
+ 12131 12132
* 51 3653
+ 12131 12134
= 12135 1
+ 51 12132
+ 51 12134
= 12138 313
spec 56 3666 1961
refl 12137
law 12141
subst 12139 12132 3666 12140 12142
+ 1 12134
= 12135 12144
spec 56 51 1961
refl 12133
law 12147
subst 12145 12131 51 12146 12148
subst 12136 12137 11985 12143 12149
* 51 313
+ 12131 55
= 12151 12152
spec 11445 51 11446
spec 12153 3666 12154
subst 12130 12133 11985 12150 12155
refl 12026
law 12157
subst 12129 12024 11985 12156 12158
subst 12030 12031 11992 12127 12159
* 11987 1
+ 55 4005
= 12161 12162
spec 2348 3342 2349
spec 12163 11985 12164
subst 11990 12026 11992 12160 12165
subst 11990 11992 11979 12023 12166
* 11984 480
* 11987 11968
= 12169 12161
= 11968 1
+ 3666 51
+ 1 3653
= 12004 12173
spec 15 3666 1961
spec 12174 51 12175
s 3666
+ 3653 51
= 1 12178
= 12178 1
+ 3666 0
s 12181
+ 3653 0
s 12183
= 12184 193
add0 3666
law 12186
refl 12182
law 12188
subst 12185 12181 3666 12187 12189
addS 3666 0
law 12191
subst 12180 12182 12177 12190 12192
refl 12172
law 12194
subst 12179 12172 12177 12193 12195
= 11968 193
refl 480
law 12198
subst 12197 70 3666 12086 12199
subst 12171 12177 12172 12196 12200
subst 12171 12172 11985 12176 12201
refl 12168
law 12203
subst 12170 480 11985 12202 12204
* 1 11968
= 11981 12206
= 11980 1
+ 3342 51
spec 12038 51 12039
s 3342
+ 3942 51
= 1 12212
= 12212 1
+ 3342 0
s 12215
+ 3942 0
s 12217
= 12218 193
add0 3342
law 12220
refl 12216
law 12222
subst 12219 12215 3342 12221 12223
addS 3342 0
law 12225
subst 12214 12216 12211 12224 12226
refl 12209
law 12228
subst 12213 12209 12211 12227 12229
= 11980 193
refl 485
law 12232
subst 12231 69 3342 3998 12233
subst 12208 12211 12209 12230 12234
subst 12208 12209 11984 12210 12235
refl 486
law 12237
subst 12207 485 11984 12236 12238
subst 11983 12168 11986 12205 12239
subst 11983 11986 11979 12167 12240
subst 11982 486 11979 12241 12238
+ 11978 51
+ 3653 3942
+ 11993 12244
+ 12245 51
= 12246 1
+ 51 11977
+ 11976 12248
+ 11993 313
+ 51 12002
= 12250 12251
* 17 10663
+ 12253 8
+ 12253 1
+ 5 12255
= 12254 12256
all 12257
spec 34 11976 1961
spec 12258 51 12259
spec 12252 11977 12260
+ 11977 51
+ 11976 12262
+ 12244 51
+ 11993 12264
= 12265 12002
= 12264 1
+ 3666 11984
+ 3653 313
= 12269 12019
spec 12011 51 12012
spec 12270 3342 12271
+ 3666 12209
+ 3653 12212
= 12274 12004
refl 12273
law 12276
subst 12275 12209 11984 12210 12277
+ 12244 1
+ 3653 12036
= 12279 12280
+ 10658 5
+ 12282 1
= 12283 12007
all 12284
spec 23 3666 1961
spec 12285 3342 12286
spec 12281 51 12287
subst 12267 12273 12268 12278 12288
subst 12267 12268 12248 12272 12289
refl 12263
law 12291
subst 12266 12262 12248 12290 12292
+ 12245 1
+ 11993 12279
= 12294 12295
+ 12253 5
+ 12297 1
= 12298 12254
all 12299
spec 23 11976 1961
spec 12300 11977 12301
spec 12296 51 12302
subst 12247 12263 12249 12293 12303
subst 12247 12249 11979 12261 12304
s 11978
= 1 12246
+ 11978 0
s 12308
+ 12245 0
s 12310
= 12311 193
add0 11978
law 12313
refl 12309
law 12315
subst 12312 12308 11978 12314 12316
addS 11978 0
law 12318
subst 12247 12309 12306 12317 12319
refl 12243
law 12321
subst 12307 12243 12306 12320 12322
= 11972 193
= 11971 1
* 1 3342
+ 12326 5
+ 1 12327
* 17 12328
* 5 3942
+ 12330 17
+ 5 12331
* 112 12332
= 12333 1
* 17 12327
+ 70 12335
* 112 12331
+ 148 12337
= 12338 1
+ 3666 12335
+ 3653 12337
= 12341 12004
= 12337 1
* 17 12326
+ 12344 69
* 112 12330
+ 12346 430
= 12347 1
+ 11976 69
+ 11993 430
= 12350 12002
refl 12349
law 12352
subst 12351 69 3342 3998 12353
+ 1 430
= 12347 12355
= 12346 1
* 17 3342
* 1 12358
* 5 11334
= 12360 59
= 11334 1
* 3342 17
spec 4007 17 4008
* 69 17
= 11340 2353
refl 12365
law 12367
subst 12366 69 3342 3998 12368
= 1 11340
* 430 1
* 112 70
= 12371 12372
spec 10887 5 10888
spec 12373 17 12374
subst 12370 12365 12358 12375 12368
subst 12362 12365 12363 12369 12376
subst 12362 12363 11975 12364 12377
refl 12359
law 12379
subst 12361 12358 11975 12378 12380
* 3666 3342
spec 12080 3342 12081
* 70 3342
* 148 3942
= 12385 10637
refl 12384
law 12387
subst 12386 70 3666 12086 12388
= 1 12385
spec 3965 3342 12091
subst 12390 12384 12344 12391 12388
subst 12357 12384 12382 12389 12392
subst 12357 12382 12359 12383 12393
subst 12357 12359 11976 12381 12394
refl 12345
law 12396
subst 12356 12344 11976 12395 12397
subst 12348 12349 11991 12354 12398
+ 12330 1
* 112 12400
+ 12346 335
= 12401 12402
spec 10854 12326 10855
spec 12403 5 12404
subst 12343 12345 11991 12399 12405
refl 12340
law 12407
subst 12342 12335 11991 12406 12408
+ 1 12337
= 12338 12410
refl 12336
law 12412
subst 12411 70 3666 12086 12413
subst 12339 12340 11997 12409 12414
spec 10854 1 10855
spec 10035 12327 12416
subst 12334 12336 11997 12415 12417
subst 12334 11997 11978 12014 12418
= 11971 335
= 11970 1
+ 12327 1
+ 12331 5
= 12423 1
+ 12326 13
+ 12330 8
+ 5 12400
= 12426 12427
* 17 10660
+ 12429 8
+ 12429 1
+ 5 12431
= 12430 12432
all 12433
spec 34 12326 1961
spec 12434 1 12435
spec 12428 5 12436
+ 12326 8
+ 12330 18
= 12439 12400
refl 12438
law 12441
subst 12440 8 13 10223 12442
+ 12331 1
+ 12330 25
= 12444 12445
+ 12429 5
+ 12447 1
= 12448 12430
all 12449
spec 23 12326 1961
spec 12450 5 12451
spec 12446 1 12452
subst 12424 12438 12425 12443 12453
subst 12424 12425 12328 12437 12454
= 11970 13
= 11969 1
* 5 11985
* 17 11988
= 12459 1
+ 5 12326
spec 9362 12326 9363
* 5 3666
+ 10019 12463
* 17 3653
+ 10022 12465
= 12466 1
+ 5 12463
+ 17 12465
= 12469 25
= 12465 1
* 64 17
spec 3660 17 3662
* 59 17
* 69 112
= 12475 2353
refl 12474
law 12477
subst 12476 59 64 3669 12478
= 1 12475
spec 84 17 12066
subst 12480 12474 12463 12481 12478
subst 12471 12474 12472 12479 12482
subst 12471 12472 12326 12473 12483
refl 12468
law 12485
subst 12470 12463 12326 12484 12486
+ 1 12465
= 12466 12488
refl 12464
law 12490
subst 12489 10019 5 10045 12491
subst 12467 12468 12461 12487 12492
spec 10052 3666 10053
subst 12460 12464 12461 12493 12494
subst 12460 12461 12327 12462 12495
= 11969 70
refl 481
law 12498
subst 12497 480 11985 12202 12499
subst 12457 12458 12327 12496 12500
refl 482
law 12502
subst 12456 481 12327 12501 12503
subst 12421 12422 12328 12455 12504
refl 483
law 12506
subst 12420 482 12328 12505 12507
subst 12325 12329 11978 12419 12508
refl 484
law 12510
subst 12324 483 11978 12509 12511
subst 11973 12306 12243 12323 12512
subst 11973 12243 11979 12305 12513
subst 11973 11979 486 12242 12514
gen 12515
gen 12516
gen 12517
mp 490 11967 12518
intro 12519
* 6674 5
* 7299 1
s 12522
= 12521 12523
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
all 12528
imp 12529 89
= 58 446
imp 12531 89
all 12532
spec 8105 193 1961
spec 317 1 1961
mp 317 12534 12535
imp 710 186
imp 7952 12537
spec 11618 17 11619
spec 12538 112 12539
+ 193 5
= 12541 17
spec 499 5 1961
+ 6 17
= 12544 1
+ 51 13
+ 168 5
= 1 12547
= 12547 1
+ 2282 5
= 12550 1
+ 51 18
= 12552 313
refl 2385
law 12554
subst 12553 8 13 10223 12555
+ 2282 1
+ 51 25
= 12557 12558
spec 2387 5 2388
spec 12559 1 12560
subst 12551 2385 12546 12556 12561
= 12547 13
= 168 1
+ 5 51
spec 9362 51 9363
= 1 2041
= 2041 1
+ 5 0
s 12569
+ 17 0
s 12571
= 12572 193
add0 5
law 12574
refl 12570
law 12576
subst 12573 12569 5 12575 12577
addS 5 0
law 12579
subst 12568 12570 6 12578 12580
refl 12565
law 12582
subst 12567 12565 6 12581 12583
subst 12564 12565 2344 12566 12584
refl 7
law 12586
subst 12563 6 2344 12585 12587
subst 12549 2384 12546 12562 12588
subst 12548 7 12546 12589 12587
+ 313 5
spec 2387 1 2388
spec 2386 5 12592
= 12544 42
= 6 1
spec 15 1 1961
spec 14 51 12596
= 1 12565
= 12565 1
+ 1 0
s 12600
= 12570 193
add0 1
law 12603
refl 12601
law 12605
subst 12602 12600 1 12604 12606
addS 1 0
law 12608
subst 12599 12601 193 12607 12609
refl 2316
law 12611
subst 12598 2316 193 12610 12612
subst 12595 2316 313 12597 12613
refl 12541
law 12615
subst 12594 193 313 12614 12616
subst 12545 12591 12546 12593 12617
subst 12545 12546 7 12590 12618
subst 12545 7 17 1961 12619
mp 12542 12543 12620
intro 12621
mp 501 12540 12622
mp 1311 12623 1961
mp 9384 12536 12624
* 8255 5
s 11890
= 12626 12627
imp 12628 89
all 12629
imp 12630 89
imp 12631 89
all 12632
imp 12633 89
* 6674 1
* 6673 6673
* 6673 12636
s 12637
= 12635 12638
imp 12639 89
all 12640
= 313 6673
imp 12642 89
all 12643
imp 12644 89
spec 428 458 1961
spec 5629 446 5630
mp 5619 12647 5632
mp 8152 12648 1961
mp 12645 12646 12649
* 638 765
s 12651
* 12652 5
s 11875
= 12653 12654
imp 12655 89
all 12656
imp 12657 89
imp 12658 89
all 12659
imp 12660 89
* 636 17
* 636 8254
* 12662 12663
+ 12664 5
* 8255 12665
= 12666 12627
imp 12667 89
all 12668
imp 12669 89
* 380 6673
* 5100 12671
+ 12672 1
spec 12659 12673 1961
* 6674 12673
* 7299 12672
s 12676
= 12675 12677
spec 12668 12672 1961
= 12666 1
* 6674 12672
+ 12681 12635
* 8255 12664
+ 12683 12626
= 12684 1
+ 12681 12638
* 8254 8254
* 8254 12687
s 12688
+ 12683 12689
= 12690 1
* 591 12672
s 12692
+ 12681 12693
* 7237 12664
s 12695
+ 12683 12696
= 12697 1
+ 6674 591
* 12699 12672
s 12700
+ 8255 7237
* 12702 12664
s 12703
* 1 12664
s 12705
= 12704 12706
= 1 7328
= 7328 1
+ 380 168
* 12710 590
s 12711
+ 636 380
* 12713 597
s 12714
= 12715 1
+ 6673 591
s 12717
= 1 12702
+ 8255 1
+ 8254 1
s 12721
= 12720 12722
spec 11 6673 1961
spec 12723 591 12724
refl 12699
law 12726
subst 12719 12699 12718 12725 12727
= 12715 193
* 12713 1
+ 646 385
= 12730 12731
+ 638 5
* 12733 1
+ 5484 59
= 12734 12735
all 12736
spec 80 380 1961
spec 12737 168 12738
spec 12732 590 12739
refl 12712
law 12741
subst 12729 12711 12717 12740 12742
subst 12716 12718 12699 12728 12743
s 4615
= 7328 12745
+ 380 17
s 12747
= 1 12713
addS 380 17
law 12750
refl 12710
law 12752
subst 12749 12710 12748 12751 12753
= 638 193
+ 636 112
= 1 12756
refl 12747
law 12758
subst 12757 12747 127 1961 12759
refl 636
law 12761
subst 12755 127 12747 12760 12762
subst 10187 12748 12710 12754 12763
refl 7299
law 12765
subst 12746 636 12710 12764 12766
subst 12709 12712 12699 12744 12767
subst 12708 7299 12699 12768 12766
refl 12701
law 12770
subst 12707 12699 7299 12769 12771
+ 12681 12692
s 12773
+ 12683 12695
s 12775
= 12776 193
= 1 12703
* 12702 1
* 8255 1
* 7237 1
+ 12780 12781
= 12779 12782
+ 12652 5
* 12784 1
* 12652 1
+ 12786 59
= 12785 12787
all 12788
spec 80 6674 1961
spec 12789 591 12790
spec 12783 12672 12791
refl 12700
law 12793
subst 12778 12700 12773 12792 12794
refl 12774
law 12796
subst 12777 12773 12700 12795 12797
addS 12681 12692
law 12799
subst 12698 12774 12701 12798 12800
subst 12698 12701 12677 12772 12801
+ 12683 193
= 12690 12803
= 1 12695
= 12695 1
* 168 5100
* 590 12671
* 12807 12808
* 597 12663
* 1 12810
= 12811 12688
* 380 12662
= 1 12813
= 12813 1
* 380 278
* 636 6425
= 12817 646
refl 12816
law 12819
subst 12818 278 590 1961 12820
+ 12330 3653
+ 3342 12822
+ 5 12823
= 1 12817
= 12817 1
+ 5 3342
* 2381 12827
* 10163 10641
= 12829 1
+ 12827 12822
+ 10641 1
+ 17 12036
= 12832 12833
spec 9926 3342 9927
spec 12834 12822 12835
* 51 12827
* 112 12827
+ 12837 12838
* 51 10641
* 127 10641
+ 12840 12841
= 12842 1
+ 12827 12838
+ 10641 12841
= 12845 12832
= 12841 1
+ 3653 12330
+ 1 10658
= 12008 12849
spec 15 3653 1961
spec 12850 12330 12851
* 112 3342
+ 148 12853
* 127 3942
+ 146 12855
= 12856 1
+ 3653 12853
+ 10658 12855
= 12859 12008
= 12855 1
* 5 430
* 17 4826
= 12863 70
refl 12862
law 12865
subst 12864 430 3942 11040 12866
* 3653 17
* 10658 1
* 17 10510
= 12869 12870
spec 3966 112 3967
spec 12871 17 12872
* 148 17
* 146 112
= 12875 2353
refl 12874
law 12877
subst 12876 148 3653 11375 12878
= 1 12875
* 146 1
* 127 70
= 12881 12882
spec 11350 5 11351
spec 12883 17 12884
subst 12880 12874 12853 12885 12878
subst 12861 12874 12868 12879 12886
subst 12861 12868 12862 12873 12887
subst 12861 12862 12330 12867 12888
refl 12858
law 12890
subst 12860 12853 12330 12889 12891
+ 1 12855
= 12856 12893
refl 12854
law 12895
subst 12894 148 3653 11375 12896
subst 12857 12858 12848 12892 12897
* 127 25
+ 146 10510
= 12899 12900
* 446 8
+ 3970 10179
= 12902 12903
all 12904
spec 74 112 1961
spec 12905 5 12906
spec 12901 3342 12907
subst 12847 12854 12848 12898 12908
subst 12847 12848 12822 12852 12909
refl 12844
law 12911
subst 12846 12838 12822 12910 12912
+ 1 12841
= 12842 12914
= 12840 1
* 51 3342
+ 244 12917
+ 2323 11420
= 12919 1
+ 5 12917
+ 17 11420
= 12922 25
spec 56 3342 1961
refl 12921
law 12925
subst 12923 12917 3342 12924 12926
+ 1 11420
= 12919 12928
refl 12918
law 12930
subst 12929 244 5 11434 12931
subst 12920 12921 12827 12927 12932
spec 11441 3342 11447
subst 12916 12918 12827 12933 12934
refl 12839
law 12936
subst 12915 12837 12827 12935 12937
subst 12843 12844 12831 12913 12938
spec 11541 12827 11542
subst 12830 12839 12831 12939 12940
subst 12830 12831 12824 12836 12941
* 2381 278
* 10163 6425
= 12944 11539
= 6425 1
* 2282 5
* 2381 17
= 12948 1
+ 244 69
+ 2323 430
= 12951 1
+ 5 69
+ 17 430
= 12954 25
refl 12953
law 12956
subst 12955 69 3342 3998 12957
= 12951 12355
refl 12950
law 12960
subst 12959 244 5 11434 12961
subst 12952 12953 12827 12958 12962
= 11520 11523
spec 2348 17 2349
spec 12964 5 12965
subst 12949 12950 12827 12963 12966
= 6425 3666
= 380 1
= 1 1966
= 1966 1
= 10999 193
add0 17
law 12973
refl 12572
law 12975
subst 12972 12571 17 12974 12976
addS 17 0
law 12978
subst 12971 12572 168 12977 12979
refl 2041
law 12981
subst 12970 2041 168 12980 12982
subst 12969 2041 2282 2300 12983
refl 278
law 12985
subst 12968 168 2282 12984 12986
subst 12946 12947 12827 12967 12987
refl 12943
law 12989
subst 12945 278 12827 12988 12990
* 1 6425
= 12817 12992
subst 12993 380 2381 11012 12820
subst 12826 12943 12828 12991 12994
subst 12826 12828 12824 12942 12995
subst 12825 12816 12824 12996 12820
+ 5 3653
* 2282 12998
+ 17 10658
* 2381 13000
= 13001 1
+ 3342 12330
+ 12998 13003
+ 3942 12429
+ 13000 13005
= 13006 1
+ 3653 13003
+ 5 13008
+ 10658 13005
+ 17 13010
= 13011 25
= 13010 1
+ 3342 12848
+ 10658 12429
+ 3942 13015
= 13016 12036
refl 13014
law 13018
subst 13017 12848 12822 12852 13019
+ 10658 12036
+ 3942 12008
= 13021 13022
+ 10767 8
+ 10767 1
+ 5 13025
= 13024 13026
all 13027
spec 34 3653 1961
spec 13028 3342 13029
spec 13023 12330 13030
subst 13013 13014 12823 13020 13031
refl 13009
law 13033
subst 13012 13008 12823 13032 13034
+ 13000 1
+ 17 12008
= 13036 13037
spec 9926 3653 9927
spec 13038 13003 13039
subst 13007 13009 12824 13035 13040
* 51 12998
* 17 12998
+ 13042 13043
* 51 13000
* 112 13000
+ 13045 13046
= 13047 1
+ 12998 13043
+ 13000 13046
= 13050 13036
= 13046 1
+ 69 12465
* 112 10658
+ 430 13054
= 13055 1
+ 3342 12465
+ 3942 13054
= 13058 12036
= 13054 1
* 3342 112
spec 4007 112 4008
* 430 127
= 13063 3664
refl 12475
law 13065
subst 13064 69 3342 3998 13066
= 1 13063
spec 12373 112 12374
subst 13068 12475 12465 13069 13066
subst 13060 12475 13061 13067 13070
subst 13060 13061 12330 13062 13071
refl 13057
law 13073
subst 13059 12465 12330 13072 13074
+ 1 13054
= 13055 13076
refl 13053
law 13078
subst 13077 69 3342 3998 13079
subst 13056 13057 13003 13075 13080
* 112 25
+ 430 335
= 13082 13083
spec 10854 5 10855
spec 13084 3653 13085
subst 13052 13053 13003 13081 13086
refl 13049
law 13088
subst 13051 13043 13003 13087 13089
+ 1 13046
= 13047 13091
= 13045 1
+ 244 12134
* 51 10658
+ 2323 13095
= 13096 1
+ 5 12134
+ 17 13095
= 13099 25
spec 56 3653 1961
refl 13098
law 13102
subst 13100 12134 3653 13101 13103
+ 1 13095
= 13096 13105
refl 13094
law 13107
subst 13106 244 5 11434 13108
subst 13097 13098 12998 13104 13109
spec 11441 3653 11447
subst 13093 13094 12998 13110 13111
refl 13044
law 13113
subst 13092 13042 12998 13112 13114
subst 13048 13049 13004 13090 13115
spec 12964 12998 12965
subst 13002 13044 13004 13116 13117
subst 13002 13004 12824 13041 13118
* 2282 5100
* 2381 12662
= 13121 11520
= 12662 1
* 2381 5
* 10163 17
= 13125 1
+ 244 148
+ 2323 146
= 13128 1
+ 5 148
+ 17 146
= 13131 25
refl 13130
law 13133
subst 13132 148 3653 11375 13134
+ 1 146
= 13128 13136
refl 13127
law 13138
subst 13137 244 5 11434 13139
subst 13129 13130 12998 13135 13140
spec 11541 5 11542
subst 13126 13127 12998 13141 13142
= 12662 3666
refl 5100
law 13145
subst 13144 380 2381 11012 13146
subst 13123 13124 12998 13143 13147
refl 13120
law 13149
subst 13122 5100 12998 13148 13150
* 1 12662
= 12813 13152
refl 12807
law 13154
subst 13153 168 2282 12984 13155
subst 12815 13120 12999 13151 13156
subst 12815 12999 12824 13119 13157
subst 12815 12824 12816 12997 13158
subst 12815 12816 6673 12821 13159
subst 12814 12807 6673 13160 13155
* 8254 1
= 13162 12688
= 1 12810
= 12810 1
* 590 380
* 13166 6673
* 597 636
* 13168 8254
* 1 8254
= 13169 13170
spec 4629 380 4630
refl 13167
law 13173
subst 13171 13166 6673 13172 13174
= 1 13169
* 13168 1
* 597 646
= 13177 13178
spec 4660 380 4661
spec 13179 6673 13180
subst 13176 13167 12808 13181 13174
subst 13165 13167 12636 13175 13182
refl 12808
law 13184
subst 13164 12808 12636 13183 13185
refl 12637
law 13187
subst 13163 12636 12808 13186 13188
subst 12812 6673 12807 13161 13189
* 12662 1
* 7237 13191
* 12813 3923
= 13192 13193
* 7283 59
* 765 1
* 643 13196
= 13195 13197
all 13198
* 5496 59
* 952 70
= 13200 13201
all 13202
all 13203
spec 436 168 1961
spec 13204 590 13205
spec 13199 5100 13206
spec 13194 12671 13207
subst 12806 12809 12637 13190 13208
refl 12692
law 13210
subst 12805 12692 12637 13209 13211
refl 12686
law 13213
subst 12804 12637 12692 13212 13214
subst 12691 12694 12677 12802 13215
+ 12683 1
= 12684 13217
refl 12682
law 13219
subst 13218 12635 12638 1961 13220
subst 12685 12686 12677 13216 13221
+ 12664 1
* 8255 13223
+ 12683 12780
= 13224 13225
* 12652 8
+ 12653 12786
= 13227 13228
all 13229
spec 74 6674 1961
spec 13230 12672 13231
spec 13226 1 13232
subst 12680 12682 12677 13222 13233
mp 12678 12679 13234
intro 13235
mp 12670 12674 13236
intro 13237
mp 12661 1961 13238
intro 13239
gen 13240
mp 12641 12650 13241
intro 13242
dne 13243
mp 12634 1961 13244
intro 13245
gen 13246
mp 12533 12625 13247
intro 13248
dne 13249
mp 12530 1961 13250
intro 13251
gen 13252
mp 233 1961 13253
intro 13254
dne 13255
intro 13256
intro 13257
intro 13258
intro 13259
gen 13260
gen 13261
gen 13262
gen 13263
mp 479 12520 13264
intro 13265
* 4826 69
= 13267 1
* 112 83
* 112 69
* 127 13270
= 13271 1
* 112 3659
* 146 148
= 1 13274
spec 12883 70 12884
refl 432
law 13277
subst 13275 432 13273 13276 13278
= 13271 10510
= 13270 1
* 17 148
= 1 13282
= 13282 1
= 13282 70
refl 3659
law 13286
subst 13285 70 3666 12086 13287
subst 13284 12463 12326 12484 13288
subst 13283 3659 12326 13289 13287
* 17 64
= 12853 1
* 1 69
= 12862 59
refl 13293
law 13295
subst 13294 69 3342 3998 13296
* 3666 5
spec 12080 5 12081
* 70 5
= 12874 3666
refl 13300
law 13302
subst 13301 70 3666 12086 13303
= 1 12874
spec 3965 5 12091
subst 13305 13300 13291 13306 13303
subst 13292 13300 13298 13304 13307
subst 13292 13298 13293 13299 13308
subst 13292 13293 12326 13297 13309
= 13270 335
refl 83
law 13312
subst 13311 59 64 3669 13313
subst 13281 13291 12326 13310 13314
subst 13281 12326 3659 13290 13315
refl 13269
law 13317
subst 13280 83 3659 13316 13318
subst 13272 13273 432 13279 13319
spec 11349 59 11352
subst 13268 13269 432 13320 13321
gen 13322
gen 13323
gen 13324
gen 13325
mp 437 13266 13326
intro 13327
spec 419 1 1961
mp 326 13329 1961
* 17 11974
s 13331
= 979 13332
imp 13333 89
all 13334
imp 13335 89
s 59
* 6 13337
= 13338 423
spec 13334 13337 1961
s 64
* 193 13341
* 1 1
* 1 13343
s 13344
= 13342 13345
subst 5612 5 193 1961 5614
* 6 5
s 13348
* 6918 13349
= 13350 1
+ 13343 13344
+ 13343 13352
+ 13343 13353
+ 1 13354
+ 1 13355
+ 1 13356
+ 51 13357
+ 51 13358
* 193 193
* 193 13360
s 13361
* 6 6
* 6 13363
s 13364
= 1 13365
= 13365 1
+ 13358 51
+ 421 422
+ 421 13369
+ 421 13370
+ 5 13371
+ 5 13372
+ 5 13373
+ 51 13374
+ 13375 51
= 13376 1
+ 13357 51
+ 51 13378
+ 13374 51
+ 51 13380
= 13381 313
= 13380 1
+ 51 13356
+ 1 13384
spec 11476 13356 11478
+ 13356 51
+ 1 13387
+ 13373 51
+ 5 13389
= 13390 8
= 13389 1
+ 51 13355
+ 1 13393
spec 11476 13355 11478
+ 13355 51
+ 1 13396
+ 13372 51
+ 5 13398
= 13399 8
= 13398 1
+ 51 13354
+ 1 13402
spec 11476 13354 11478
+ 13354 51
+ 1 13405
+ 13371 51
+ 5 13407
= 13408 8
= 13407 1
+ 51 13353
+ 13343 13411
+ 421 313
+ 421 1
+ 51 13414
= 13413 13415
+ 11974 8
+ 11974 1
+ 5 13418
= 13417 13419
all 13420
spec 34 13343 1961
spec 13421 51 13422
spec 13416 13353 13423
+ 13353 51
+ 13343 13425
+ 13370 51
+ 421 13427
= 13428 13414
= 13427 1
+ 51 13352
+ 13343 13431
spec 13416 13352 13423
+ 13352 51
+ 13343 13434
+ 13369 51
+ 421 13436
= 13437 13414
= 13436 1
+ 51 13344
+ 13343 13440
spec 13416 13344 13423
+ 13344 51
+ 13343 13443
+ 422 51
+ 421 13445
= 13446 13414
+ 422 1
+ 1 422
= 13448 13449
spec 15 13344 1961
spec 13450 51 13451
refl 13444
law 13453
subst 13447 13443 13440 13452 13454
+ 13369 1
+ 421 13448
= 13456 13457
+ 11974 5
+ 13459 1
= 13460 13417
all 13461
spec 23 13343 1961
spec 13462 13344 13463
spec 13458 51 13464
subst 13439 13444 13441 13455 13465
subst 13439 13441 13431 13442 13466
refl 13435
law 13468
subst 13438 13434 13431 13467 13469
+ 13370 1
+ 421 13456
= 13471 13472
spec 13462 13352 13463
spec 13473 51 13474
subst 13430 13435 13432 13470 13475
subst 13430 13432 13411 13433 13476
refl 13426
law 13478
subst 13429 13425 13411 13477 13479
+ 13371 1
+ 421 13471
= 13481 13482
spec 13462 13353 13463
spec 13483 51 13484
subst 13410 13426 13412 13480 13485
subst 13410 13412 13402 13424 13486
refl 13406
law 13488
subst 13409 13405 13402 13487 13489
+ 13372 1
+ 5 13481
= 13491 13492
spec 22 13354 9968
spec 13493 51 13494
subst 13401 13406 13403 13490 13495
subst 13401 13403 13393 13404 13496
refl 13397
law 13498
subst 13400 13396 13393 13497 13499
+ 13373 1
+ 5 13491
= 13501 13502
spec 22 13355 9968
spec 13503 51 13504
subst 13392 13397 13394 13500 13505
subst 13392 13394 13384 13395 13506
refl 13388
law 13508
subst 13391 13387 13384 13507 13509
+ 13374 1
+ 5 13501
= 13511 13512
spec 22 13356 9968
spec 13513 51 13514
subst 13383 13388 13385 13510 13515
subst 13383 13385 13358 13386 13516
refl 13379
law 13518
subst 13382 13378 13358 13517 13519
+ 13375 1
+ 51 13511
= 13521 13522
spec 2387 13357 2388
spec 13523 51 13524
subst 13377 13379 13359 13520 13525
s 13358
= 1 13376
+ 13358 0
s 13529
+ 13375 0
s 13531
= 13532 193
add0 13358
law 13534
refl 13530
law 13536
subst 13533 13529 13358 13535 13537
addS 13358 0
law 13539
subst 13377 13530 13527 13538 13540
refl 13368
law 13542
subst 13528 13368 13527 13541 13543
= 13365 193
= 13364 1
+ 1 13343
+ 1 13547
+ 51 13548
* 313 13549
+ 5 421
+ 5 13551
+ 51 13552
* 2344 13553
= 13554 1
+ 1 13353
+ 13549 13556
+ 5 13370
+ 13553 13558
= 13559 1
+ 13548 13556
+ 51 13561
+ 13552 13558
+ 51 13563
= 13564 313
= 13563 1
+ 13547 13556
+ 1 13567
+ 13551 13558
+ 5 13569
= 13570 8
= 13569 1
+ 13343 13556
+ 1 13573
+ 421 13558
+ 5 13575
= 13576 8
+ 421 8
+ 5 13414
= 13578 13579
spec 13421 1 13422
spec 13580 13353 13581
refl 13574
law 13583
subst 13577 13573 13355 13582 13584
+ 13551 1
= 13586 13579
spec 22 13343 9968
spec 13587 13556 13588
subst 13572 13574 13356 13585 13589
refl 13568
law 13591
subst 13571 13567 13356 13590 13592
+ 13552 1
+ 5 13586
= 13594 13595
spec 22 13547 9968
spec 13596 13556 13597
subst 13566 13568 13357 13593 13598
refl 13562
law 13600
subst 13565 13561 13357 13599 13601
+ 13553 1
+ 51 13594
= 13603 13604
spec 2387 13548 2388
spec 13605 13556 13606
subst 13560 13562 13358 13602 13607
* 51 13549
* 1 13549
+ 13609 13610
* 51 13553
* 5 13553
+ 13612 13613
= 13614 1
+ 13549 13610
+ 13553 13613
= 13617 13603
= 13613 1
* 1 13548
+ 52 13620
* 5 13552
+ 10019 13622
= 13623 1
+ 1 13620
+ 5 13622
= 13626 8
= 13622 1
* 1 13547
+ 13343 13629
* 5 13551
+ 421 13631
= 13632 13414
* 5 8
+ 421 59
= 13634 13635
spec 73 1 10073
spec 13636 13343 13637
refl 13630
law 13639
subst 13633 13629 13352 13638 13640
spec 13636 13547 13637
subst 13628 13630 13353 13641 13642
refl 13625
law 13644
subst 13627 13620 13353 13643 13645
+ 1 13622
= 13623 13647
refl 13621
law 13649
subst 13648 52 1 10081 13650
subst 13624 13625 13556 13646 13651
spec 10088 13548 10089
subst 13619 13621 13556 13652 13653
refl 13616
law 13655
subst 13618 13610 13556 13654 13656
+ 1 13613
= 13614 13658
= 13612 1
* 51 13548
+ 12131 13661
* 51 13552
+ 12131 13663
= 13664 1
+ 51 13661
+ 51 13663
= 13667 313
= 13663 1
* 51 13547
+ 55 13670
* 51 13551
+ 244 13672
= 13673 1
+ 1 13670
+ 5 13672
= 13676 8
= 13672 1
* 51 13343
+ 55 13679
* 51 421
+ 244 13681
= 13682 1
+ 1 13679
+ 5 13681
= 13685 8
spec 56 13343 1961
refl 13684
law 13688
subst 13686 13679 13343 13687 13689
+ 1 13681
= 13682 13691
refl 13680
law 13693
subst 13692 55 1 10568 13694
subst 13683 13684 13547 13690 13695
spec 11445 1 11446
spec 11444 13343 13697
subst 13678 13680 13547 13696 13698
refl 13675
law 13700
subst 13677 13670 13547 13699 13701
+ 1 13672
= 13673 13703
refl 13671
law 13705
subst 13704 55 1 10568 13706
subst 13674 13675 13548 13702 13707
spec 11444 13547 13697
subst 13669 13671 13548 13708 13709
refl 13666
law 13711
subst 13668 13661 13548 13710 13712
+ 1 13663
= 13664 13714
refl 13662
law 13716
subst 13715 12131 51 12146 13717
subst 13665 13666 13549 13713 13718
spec 12153 13548 12154
subst 13660 13662 13549 13719 13720
refl 13611
law 13722
subst 13659 13609 13549 13721 13723
subst 13615 13616 13557 13657 13724
spec 2348 1 2349
spec 2347 13549 13726
subst 13555 13611 13557 13725 13727
subst 13555 13557 13358 13608 13728
* 313 13360
* 2344 13363
= 13731 2345
= 13363 1
* 313 313
* 2344 2344
= 13735 1
+ 313 13547
spec 2386 13547 12592
* 1 313
+ 12151 13739
* 51 2344
* 5 2344
+ 13741 13742
= 13743 1
+ 313 13739
+ 2344 13742
= 13746 2384
= 13742 1
+ 52 13343
+ 10019 421
+ 1 421
= 13750 13751
refl 13749
law 13753
subst 13752 52 1 10081 13754
spec 10088 1 10089
subst 13748 13749 13547 13755 13756
refl 13745
law 13758
subst 13747 13739 13547 13757 13759
+ 1 13742
= 13743 13761
= 13741 1
+ 12131 244
= 13764 1
+ 51 55
+ 51 244
= 13767 313
refl 13766
law 13769
subst 13768 55 1 10568 13770
+ 1 244
= 13764 13772
refl 12152
law 13774
subst 13773 12131 51 12146 13775
subst 13765 13766 313 13771 13776
spec 12153 1 12154
subst 13763 12152 313 13777 13778
refl 13740
law 13780
subst 13762 12151 313 13779 13781
subst 13744 13745 13737 13760 13782
spec 2347 313 13726
subst 13736 13740 13737 13783 13784
subst 13736 13737 13549 13738 13785
* 313 193
* 2344 6
= 13788 2345
refl 13787
law 13790
subst 13789 193 313 12614 13791
* 1 6
= 13363 13793
refl 13360
law 13795
subst 13794 193 313 12614 13796
subst 13733 13787 13734 13792 13797
subst 13733 13734 13549 13786 13798
refl 13730
law 13800
subst 13732 13360 13549 13799 13801
* 1 13363
= 13364 13803
refl 13361
law 13805
subst 13804 193 313 12614 13806
subst 13546 13730 13550 13802 13807
subst 13546 13550 13358 13729 13808
refl 13362
law 13810
subst 13545 13361 13358 13809 13811
subst 13367 13527 13368 13544 13812
subst 13367 13368 13359 13526 13813
subst 13366 13362 13359 13814 13811
+ 51 313
+ 51 13547
* 13816 13817
+ 51 2344
+ 51 13551
* 13819 13820
= 13821 1
+ 1 13556
+ 51 13823
+ 13817 13824
+ 5 13558
+ 51 13826
+ 13820 13827
= 13828 1
+ 13547 13824
+ 51 13830
+ 13551 13827
+ 51 13832
= 13833 313
= 13832 1
+ 13343 13824
+ 1 13836
+ 421 13827
+ 5 13838
= 13839 8
= 13838 1
+ 13343 13823
+ 51 13842
+ 421 13826
+ 51 13844
= 13845 313
= 13844 1
spec 13580 13556 13581
subst 13847 13574 13356 13585 13848
refl 13843
law 13850
subst 13846 13842 13356 13849 13851
spec 13416 13823 13423
subst 13841 13843 13384 13852 13853
refl 13837
law 13855
subst 13840 13836 13384 13854 13856
spec 13587 13824 13588
subst 13835 13837 13385 13857 13858
subst 13835 13385 13358 13386 13859
refl 13831
law 13861
subst 13834 13830 13358 13860 13862
+ 13820 1
+ 51 13586
= 13864 13865
spec 2387 13547 2388
spec 13866 13824 13867
subst 13829 13831 13359 13863 13868
* 51 13817
* 313 13817
+ 13870 13871
* 51 13820
* 2344 13820
+ 13873 13874
= 13875 1
+ 13817 13871
+ 13820 13874
= 13878 13864
= 13874 1
+ 1 13352
+ 13817 13881
+ 5 13369
+ 13820 13883
= 13884 1
+ 13547 13881
+ 51 13886
+ 13551 13883
+ 51 13888
= 13889 313
= 13888 1
+ 13343 13881
+ 1 13892
+ 421 13883
+ 5 13894
= 13895 8
spec 13580 13352 13581
refl 13893
law 13898
subst 13896 13892 13556 13897 13899
spec 13587 13881 13588
subst 13891 13893 13823 13900 13901
refl 13887
law 13903
subst 13890 13886 13823 13902 13904
spec 13866 13881 13867
subst 13885 13887 13824 13905 13906
* 1 13817
+ 13870 13908
* 5 13820
+ 13873 13910
= 13911 1
+ 13817 13908
+ 13820 13910
= 13914 13864
= 13910 1
+ 52 13629
+ 10019 13631
= 13918 1
+ 1 13629
+ 5 13631
= 13921 8
refl 13920
law 13923
subst 13922 13629 13352 13638 13924
+ 1 13631
= 13918 13926
refl 13917
law 13928
subst 13927 52 1 10081 13929
subst 13919 13920 13881 13925 13930
spec 10088 13547 10089
subst 13916 13917 13881 13931 13932
refl 13913
law 13934
subst 13915 13908 13881 13933 13935
+ 1 13910
= 13911 13937
= 13873 1
+ 12131 13670
+ 12131 13672
= 13941 1
+ 51 13670
+ 51 13672
= 13944 313
refl 13943
law 13946
subst 13945 13670 13547 13699 13947
= 13941 13703
refl 13940
law 13950
subst 13949 12131 51 12146 13951
subst 13942 13943 13817 13948 13952
spec 12153 13547 12154
subst 13939 13940 13817 13953 13954
refl 13909
law 13956
subst 13938 13870 13817 13955 13957
subst 13912 13913 13882 13936 13958
spec 2347 13817 13726
subst 13880 13909 13882 13959 13960
subst 13880 13882 13824 13907 13961
refl 13877
law 13963
subst 13879 13871 13824 13962 13964
+ 1 13874
= 13875 13966
refl 13872
law 13968
subst 13967 13870 13817 13955 13969
subst 13876 13877 13825 13965 13970
* 13819 1
+ 55 2345
= 13972 13973
spec 2348 313 2349
spec 13974 13817 13975
subst 13822 13872 13825 13971 13976
subst 13822 13825 13359 13869 13977
* 193 1
s 13979
* 13816 13980
* 13819 13349
= 13982 13972
= 13349 1
+ 13547 51
+ 13551 51
= 13986 1
+ 51 13343
+ 1 13988
spec 11476 13343 11478
+ 13343 51
+ 1 13991
+ 421 51
+ 5 13993
= 13994 8
= 13414 13751
spec 15 13343 1961
spec 13996 51 13997
refl 13992
law 13999
subst 13995 13991 13988 13998 14000
spec 13587 51 13588
subst 13987 13992 13989 14001 14002
subst 13987 13989 13817 13990 14003
s 13547
= 1 13986
+ 13547 0
s 14007
+ 13551 0
s 14009
= 14010 193
add0 13547
law 14012
refl 14008
law 14014
subst 14011 14007 13547 14013 14015
addS 13547 0
law 14017
subst 13987 14008 14005 14016 14018
refl 13985
law 14020
subst 14006 13985 14005 14019 14021
= 13349 193
= 13348 1
* 313 1
* 2344 5
= 14026 1
+ 55 13343
+ 244 421
= 14029 13751
refl 14028
law 14031
subst 14030 55 1 10568 14032
spec 2347 1 13726
subst 14027 14028 13547 14033 14034
= 13348 64
refl 13979
law 14037
subst 14036 193 313 12614 14038
subst 14024 14025 13547 14035 14039
refl 13980
law 14041
subst 14023 13979 13547 14040 14042
subst 13984 14005 13985 14022 14043
subst 13984 13985 13817 14004 14044
refl 13981
law 14046
subst 13983 13980 13817 14045 14047
* 1 13349
= 13350 14049
s 193
= 6918 1
+ 313 51
+ 2344 51
= 14054 1
+ 51 2316
+ 51 12565
= 14057 313
refl 14056
law 14059
subst 14058 2316 313 12597 14060
spec 2386 51 12592
subst 14055 14056 13816 14061 14062
s 313
= 1 14054
+ 313 0
s 14066
+ 2344 0
s 14068
= 14069 193
add0 313
law 14071
refl 14067
law 14073
subst 14070 14066 313 14072 14074
addS 313 0
law 14076
subst 14055 14067 14064 14075 14077
refl 14053
law 14079
subst 14065 14053 14064 14078 14080
= 6918 193
refl 14051
law 14083
subst 14082 193 313 12614 14084
subst 14052 14064 14053 14081 14085
subst 14052 14053 13816 14063 14086
* 14051 13980
refl 14088
law 14089
subst 14050 14051 13816 14087 14090
subst 13351 13981 13818 14048 14091
subst 13351 13818 13359 13978 14092
subst 13351 13359 13362 13815 14093
subst 13346 193 5 13347 14094
mp 13339 13340 14095
intro 14096
mp 13336 1961 14097
intro 14098
gen 14099
mp 196 13330 14100
intro 14101
dne 14102
intro 14103
gen 14104
mp 429 13328 14105
intro 14106
spec 198 1 1961
spec 3878 1 3879
mp 326 14109 1961
subst 4710 1 0 1961 4784
mp 3876 14110 14111
intro 14112
mp 192 14108 14113
intro 14114
gen 14115
mp 420 14107 14116
intro 14117
imp 407 89
all 14119
= 8641 17
imp 14121 89
all 14122
imp 14123 89
imp 14124 89
imp 691 14125
imp 14126 89
imp 14127 89
all 14128
imp 14129 89
* 193 5
spec 397 14131 1961
spec 14130 17 14132
imp 699 89
all 14134
imp 14135 89
spec 14134 1 1961
imp 8648 699
* 459 1
+ 14139 5
= 14140 590
imp 14141 89
all 14142
imp 14143 89
imp 14144 89
imp 6390 14145
imp 14146 89
imp 14147 6399
all 14148
= 400 597
imp 14150 89
all 14151
imp 14152 89
imp 14153 89
imp 268 14154
imp 14155 89
= 597 270
imp 14157 89
all 14158
imp 14159 89
imp 14160 89
imp 268 14161
imp 14162 89
imp 14156 14163
all 14164
all 14165
spec 411 112 1961
spec 14166 17 14167
spec 14149 5 14168
spec 14138 1 14169
mp 407 14170 1961
mp 277 14137 14171
intro 14172
mp 14136 1961 14173
intro 14174
gen 14175
mp 14120 14133 14176
intro 14177
dne 14178
gen 14179
gen 14180
gen 14181
mp 418 14118 14182
intro 14183
mp 406 1961 8787
intro 14185
dne 14186
mp 268 1961 14187
mp 404 1961 1961
intro 14189
intro 14190
mp 406 1961 14191
intro 14192
dne 14193
spec 542 1 1961
= 1 8800
subst 14196 400 127 1961 8808
subst 5063 400 270 8809 14197
mp 271 14195 14198
intro 14199
mp 544 1961 14200
intro 14201
gen 14202
mp 403 14194 14203
intro 14204
dne 14205
mp 274 14188 14206
intro 14207
intro 14208
gen 14209
gen 14210
gen 14211
gen 14212
mp 412 14184 14213
intro 14214
= 386 168
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 384 14220
imp 14221 89
imp 14222 89
all 14223
imp 14224 89
imp 396 14225
all 14226
= 7 168
imp 14228 89
all 14229
imp 14230 89
+ 979 5
= 14232 0
imp 14233 89
all 14234
imp 14235 89
imp 14236 89
imp 14231 14237
imp 14238 89
imp 14239 89
all 14240
imp 14241 89
ind 396
+ 58 0
= 14244 0
imp 14245 89
all 14246
imp 14247 89
imp 14248 89
imp 317 14249
imp 14250 89
spec 14240 0 1961
mp 317 1961 12535
* 193 0
+ 14254 0
= 14255 0
spec 14246 0 1961
* 6 0
+ 14258 0
= 14259 1
mul0 193
law 14261
add0 14254
law 14263
subst 14260 14254 0 14262 14264
mp 14256 14257 14265
intro 14266
mp 14248 14253 14267
intro 14268
mp 14251 14252 14269
intro 14270
mp 14242 14243 14271
+ 646 5
= 14273 380
imp 14274 89
all 14275
imp 14276 89
imp 14277 89
imp 11641 14278
imp 14279 89
imp 14280 89
all 14281
imp 14282 89
mp 390 1961 1961
intro 14284
intro 14285
mp 392 1961 14286
intro 14287
dne 14288
+ 5484 5
= 14290 636
imp 14291 89
all 14292
imp 14293 89
imp 14294 89
imp 11732 14295
imp 14296 89
imp 14297 89
all 14298
imp 14299 89
= 6 380
imp 14301 89
= 6613 636
imp 14303 89
all 14304
imp 14305 89
+ 646 168
= 14307 380
imp 14308 89
all 14309
imp 14310 89
imp 14311 89
imp 14306 14312
imp 14313 89
spec 14298 6 1961
imp 12564 89
= 6618 5
imp 14317 89
all 14318
imp 14319 89
imp 14316 14320
imp 5874 14321
spec 210 6 1961
spec 14322 380 14323
mp 7973 14324 1961
mp 14302 14325 1961
mp 14306 1961 14326
+ 385 6
= 14328 168
spec 14309 1 1961
+ 643 168
= 14331 1
s 386
s 8830
= 14334 193
refl 14333
law 14336
subst 14335 386 17 1961 14337
addS 385 5
law 14339
subst 14332 14333 168 14338 14340
mp 14329 14330 14341
intro 14342
mp 14311 14327 14343
intro 14344
mp 14314 14315 14345
intro 14346
mp 14300 1961 14347
intro 14348
+ 646 0
= 14350 380
imp 14351 89
all 14352
imp 14353 89
imp 14354 89
imp 5623 14355
imp 14356 89
spec 14298 0 1961
spec 317 112 1961
mp 5623 1961 14359
* 380 193
+ 14361 0
= 14362 168
spec 14352 193 1961
+ 9260 0
= 14365 1
+ 385 380
= 9105 1
+ 64 1
+ 64 168
= 14369 14370
= 1 636
= 1 168
refl 6
law 14374
subst 14373 6 380 1961 14375
refl 380
law 14377
subst 14372 380 6 14376 14378
+ 58 6
refl 14380
law 14381
subst 14371 6 380 14379 14382
subst 14368 14328 168 14341 14383
mulS 380 1
law 14385
add0 14361
law 14387
subst 14366 14361 14367 14386 14388
subst 14366 14367 168 14384 14389
mp 14363 14364 14390
intro 14391
mp 14354 14360 14392
intro 14393
mp 14357 14358 14394
intro 14395
mp 14300 1961 14396
intro 14397
mp 14302 14349 14398
intro 14399
dne 14400
mp 14300 1961 14401
intro 14402
gen 14403
mp 389 14289 14404
intro 14405
dne 14406
intro 14407
mp 392 1961 8995
intro 14409
dne 14410
mp 384 14408 14411
mp 14283 1961 14412
intro 14413
gen 14414
mp 395 1961 14415
intro 14416
dne 14417
intro 14418
gen 14419
mp 14227 14272 14420
gen 14421
mp 398 14215 14422
intro 14423
= 8 380
imp 14425 89
all 14426
imp 14427 89
imp 14428 365
imp 326 14429
all 14430
imp 14431 369
imp 14432 89
imp 14433 89
imp 326 14434
imp 14435 89
imp 14436 89
all 14437
imp 14438 89
imp 377 14439
all 14440
imp 216 89
all 14442
imp 14443 89
imp 14444 365
imp 326 14445
all 14446
imp 14447 200
imp 14448 89
imp 14449 89
imp 326 14450
imp 14451 89
imp 14452 89
all 14453
imp 14454 89
ind 377
= 59 168
imp 14457 89
all 14458
imp 14459 89
imp 14444 14460
imp 326 14461
all 14462
imp 102 89
imp 14463 14464
imp 14465 89
imp 14466 89
imp 317 14467
imp 14468 89
spec 14453 193 1961
= 313 0
imp 14471 89
all 14472
imp 14473 89
spec 181 0 1961
imp 108 326
imp 322 14476
all 14477
spec 125 51 1961
spec 14478 1 14479
spec 14477 0 14480
mp 326 14481 1961
mp 14444 14482 1961
mp 14474 14475 14483
intro 14484
dne 14485
intro 14486
intro 14487
gen 14488
mp 14463 1961 14489
mp 102 14490 8623
intro 14491
mp 14466 14253 14492
intro 14493
mp 14469 14470 14494
intro 14495
mp 14455 14456 14496
= 8 636
imp 14498 89
all 14499
imp 14500 89
imp 14501 365
imp 326 14502
all 14503
imp 710 89
imp 14504 14505
imp 14506 89
imp 14507 89
imp 326 14508
imp 14509 89
imp 14510 89
all 14511
imp 14512 89
* 5 168
= 313 14514
imp 14515 89
all 14516
imp 14517 89
* 17 380
= 59 14519
imp 14520 89
all 14521
imp 14522 89
imp 14428 14523
imp 326 14524
all 14525
= 113 14514
imp 14527 89
all 14528
imp 14529 89
imp 14530 89
imp 14526 14531
imp 14532 89
imp 14533 89
imp 14518 14534
imp 14535 89
spec 14511 13793 1961
= 313 168
imp 14538 89
all 14539
imp 14540 89
spec 333 1 1961
spec 332 6 14542
mp 326 14543 1961
spec 317 5 1961
mp 14541 14544 14545
mp 14518 1961 14546
imp 14373 89
= 70 112
imp 14549 89
all 14550
imp 14551 89
= 70 148
imp 14553 89
all 14554
imp 14555 89
imp 14552 14556
spec 346 1 1961
spec 345 5 14558
spec 14557 168 14559
imp 445 494
imp 326 14561
spec 14562 1 1961
mp 326 14563 1961
spec 348 17 11856
spec 209 168 11854
mp 14428 14566 1961
mp 14548 14567 1961
mp 384 14565 14568
mp 361 14564 14569
mp 365 14560 14570
mp 14523 1961 14571
intro 14572
= 64 14514
spec 14521 5 1961
= 3666 14519
subst 4710 1 168 1961 4784
* 1 380
= 385 14578
spec 66 168 1961
spec 14579 5 14580
subst 14576 168 1 14577 14581
mp 14574 14575 14582
intro 14583
mp 14523 1961 14584
intro 14585
mp 14548 14573 14586
intro 14587
dne 14588
intro 14589
intro 14590
gen 14591
mp 14526 1961 14592
= 8 14514
imp 14594 89
all 14595
imp 14596 89
spec 7762 1 7763
spec 9495 13793 14598
mp 121 14599 1961
spec 356 1 1961
spec 355 6 14601
mp 14541 14602 14545
mp 14597 14600 14603
mp 14530 14593 14604
intro 14605
mp 14533 14547 14606
intro 14607
mp 14536 14537 14608
intro 14609
intro 14610
mp 121 1961 1961
intro 14612
intro 14613
mp 370 1961 14614
intro 14615
dne 14616
mp 121 14611 14617
intro 14618
mp 368 1961 1961
intro 14620
intro 14621
mp 370 1961 14622
intro 14623
dne 14624
mp 368 14619 14625
intro 14626
mp 371 1961 1961
intro 14628
intro 14629
mp 373 1961 14630
intro 14631
dne 14632
mp 371 14627 14633
intro 14634
mp 373 1961 7930
intro 14636
dne 14637
mp 326 14635 14638
intro 14639
mp 374 14640 1961
mp 14513 1961 14641
intro 14642
gen 14643
mp 376 1961 14644
intro 14645
dne 14646
intro 14647
gen 14648
mp 14441 14497 14649
gen 14650
mp 379 14424 14651
intro 14652
+ 10022 1
= 14654 69
imp 14655 89
all 14656
imp 14657 89
= 25 10022
imp 14659 89
all 14660
imp 14661 89
= 113 10840
imp 14663 89
all 14664
imp 14665 89
+ 10840 1
= 14667 5
imp 14668 89
all 14669
imp 14670 89
imp 14671 121
imp 14666 14672
spec 9496 10019 9497
spec 14673 59 14674
= 5 10019
imp 1718 121
spec 110 5 1961
spec 14677 10019 14678
= 1 10022
refl 10019
law 14681
subst 14680 10019 5 10045 14682
mp 14676 14679 14683
mp 14662 14675 14684
= 14667 148
imp 14686 89
all 14687
imp 14688 89
imp 326 14689
imp 11663 14690
= 147 10851
imp 14692 89
all 14693
imp 14694 89
imp 108 14695
imp 9546 14696
all 14697
= 1730 112
imp 14699 89
all 14700
imp 14701 89
+ 3945 1
= 14703 148
imp 14704 89
all 14705
imp 14706 89
imp 108 14707
imp 14702 14708
all 14709
all 14710
spec 157 5 1961
spec 14711 5 14712
spec 14698 51 14713
spec 14691 1 14714
mp 7965 14715 7967
mp 326 14716 1961
mp 14658 14685 14717
intro 14718
gen 14719
gen 14720
mp 357 14653 14721
intro 14722
+ 2041 1
= 14724 12565
imp 14725 89
all 14726
imp 14727 89
= 2308 18
imp 14729 89
all 14730
imp 14731 89
imp 14732 9493
all 14733
spec 166 5 1961
spec 14734 1 14735
spec 164 51 14736
= 169 12565
imp 14738 89
all 14739
imp 14740 89
= 14724 168
imp 14742 89
all 14743
imp 14744 89
= 1972 380
imp 14746 89
all 14747
imp 14748 89
= 1972 5
imp 14750 89
all 14751
imp 14752 89
imp 5874 14753
imp 14749 14754
= 2052 17
imp 14756 89
all 14757
imp 14758 89
= 2052 5
imp 14760 89
all 14761
imp 14762 89
imp 108 14763
imp 14759 14764
all 14765
spec 125 12565 1961
spec 14766 6 14767
spec 14755 2316 14768
= 12565 6
imp 12568 14753
spec 110 12565 1961
spec 14771 6 14772
subst 14373 6 2344 12585 14375
subst 12568 2344 6 14774 12566
mp 14770 14773 14775
mp 14745 14769 14776
= 7 12565
imp 14778 89
all 14779
imp 14780 89
= 740 168
imp 14782 89
all 14783
imp 14784 89
imp 186 5874
imp 14785 14786
spec 5883 193 5884
spec 14787 2316 14788
mp 173 14789 1961
= 193 2316
imp 12595 186
spec 110 193 1961
spec 14792 2316 14793
subst 12598 2316 313 12597 12612
subst 12595 313 2316 14795 12614
mp 14791 14794 14796
mp 14781 14790 14797
mp 14741 14777 14798
mp 14728 14737 14799
intro 14800
gen 14801
gen 14802
mp 350 14723 14803
intro 14804
= 10510 430
imp 14806 89
all 14807
imp 14808 89
* 112 64
= 14810 69
spec 14807 64 1961
* 127 3342
= 14813 1
* 335 5
* 10851 17
= 14816 3666
refl 14815
law 14818
subst 14817 335 17 1961 14819
= 1 14816
spec 11350 1 11351
spec 10886 5 14822
subst 14821 14815 14810 14823 14819
subst 14814 14815 69 14820 14824
mp 14811 14812 14825
intro 14826
mp 14809 1961 14827
intro 14828
gen 14829
mp 338 1961 14830
intro 14831
dne 14832
intro 14833
gen 14834
gen 14835
gen 14836
mp 347 14805 14837
intro 14838
+ 12131 1
= 14840 69
imp 14841 89
all 14842
imp 14843 89
= 313 12131
imp 14845 89
all 14846
imp 14847 89
= 14840 5
imp 14849 89
all 14850
imp 14851 89
imp 14852 326
imp 14848 14853
spec 14478 12131 14479
spec 14854 59 14855
= 51 12131
= 51 1
imp 14858 326
spec 110 51 1961
spec 14859 12131 14860
= 1 12131
refl 12131
law 14863
subst 14862 12131 51 12146 14864
mp 14857 14861 14865
mp 14848 14856 14866
= 14840 148
imp 14868 89
all 14869
imp 14870 89
imp 326 14871
imp 571 14872
= 9557 10851
imp 14874 89
all 14875
imp 14876 89
imp 108 14877
imp 441 14878
all 14879
spec 9572 5 9573
spec 14880 51 14881
spec 14873 1 14882
mp 322 14883 1961
mp 326 14884 1961
mp 14844 14867 14885
intro 14886
intro 14887
gen 14888
gen 14889
mp 334 14839 14890
intro 14891
imp 97 317
spec 175 0 1961
spec 14893 1 14894
mp 97 14895 11623
gen 14896
mp 318 14892 14897
intro 14898
= 51 251
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 249 14904
imp 14905 89
= 51 270
imp 14907 89
all 14908
imp 14909 89
imp 14910 89
imp 268 14911
imp 14912 89
= 51 289
imp 14914 89
all 14915
imp 14916 89
imp 14917 89
imp 287 14918
imp 14919 89
imp 14913 14920
imp 262 14921
all 14922
all 14923
imp 14906 89
imp 14924 14925
imp 14926 89
imp 14927 89
imp 14906 14928
imp 14929 89
imp 14930 89
all 14931
imp 14932 89
spec 310 51 1961
s 12131
= 243 14935
imp 14936 89
all 14937
imp 14938 89
* 1 14935
+ 14940 51
= 51 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14939 14946
imp 14947 89
* 168 51
s 14949
= 7 14950
imp 14951 89
all 14952
imp 14953 89
* 1 14950
+ 14955 5
= 51 14956
imp 14957 89
all 14958
imp 14959 89
imp 14960 89
imp 14954 14961
imp 14962 89
* 281 51
s 14964
= 280 14965
imp 14966 89
all 14967
imp 14968 89
* 1 14965
+ 14970 278
= 51 14971
imp 14972 89
all 14973
imp 14974 89
imp 14975 89
imp 14969 14976
imp 14977 89
imp 14963 14978
imp 262 14979
all 14980
all 14981
imp 14948 89
imp 14982 14983
imp 14984 89
imp 14985 89
imp 14948 14986
imp 14987 89
spec 14931 51 1961
+ 242 0
= 14990 14935
spec 14937 0 1961
= 14990 1
= 1 14935
= 14935 1
= 14935 193
refl 14935
law 14997
subst 14996 12131 51 12146 14998
subst 14995 242 2319 2370 14999
subst 14994 14935 2319 15000 14998
+ 2319 0
add0 2319
law 15003
= 14990 12600
refl 14990
law 15006
subst 15005 242 2319 2370 15007
subst 14993 15002 2319 15004 15008
subst 14993 2319 14935 15001 15009
mp 14991 14992 15010
intro 15011
mp 14939 1961 15012
* 0 14935
+ 15014 51
= 51 15015
spec 14943 0 1961
= 1 15015
= 15015 1
+ 0 51
spec 3 51 1961
= 15015 2316
= 15014 1
* 0 2319
spec 49 2319 1961
= 15014 48
refl 15014
law 15027
subst 15026 14935 2319 15000 15028
subst 15023 15024 0 15025 15029
refl 15015
law 15031
subst 15022 15014 0 15030 15032
subst 15019 15020 51 15021 15033
subst 15018 15015 51 15034 15032
mp 15016 15017 15035
intro 15036
mp 14945 15013 15037
intro 15038
mp 14948 1961 15039
mp 14982 1961 8029
mp 14948 15041 15039
intro 15042
mp 14985 15040 15043
intro 15044
mp 14988 14989 15045
intro 15046
mp 14933 14934 15047
intro 15048
mp 312 14899 15049
intro 15050
mp 186 1961 9341
intro 15052
dne 15053
intro 15054
gen 15055
gen 15056
mp 241 15051 15057
intro 15058
imp 4710 89
spec 209 5 11854
imp 369 361
spec 206 5 1961
spec 15062 1 15063
mp 200 15064 1961
mp 204 15061 15065
spec 14677 1 14678
subst 4710 1 5 1961 4784
mp 104 15067 15068
mp 108 1961 15069
intro 15070
mp 15060 15066 15071
intro 15072
gen 15073
gen 15074
mp 237 15059 15075
intro 15076
imp 117 89
= 221 220
* 112 193
= 220 15080
= 17 112
imp 15081 15082
imp 1311 15083
= 15080 221
= 112 5
imp 15085 15086
imp 9493 15087
all 15088
spec 226 5 1961
spec 15089 17 15090
spec 15084 1 15091
imp 14505 445
spec 206 17 1961
spec 15093 5 15094
mp 15078 15095 1961
mp 457 15092 15096
* 112 6
= 1 15098
refl 220
law 15100
subst 15099 220 221 1961 15101
mp 15079 15097 15102
subst 5612 5 17 15103 5614
mp 37 1961 15104
intro 15105
= 15080 220
imp 15107 3863
imp 132 15108
* 127 193
= 15110 221
= 127 5
imp 15111 15112
imp 7759 15113
all 15114
spec 226 17 1961
spec 15115 5 15116
spec 15109 1 15117
mp 117 15118 1961
mp 222 15119 1961
mp 37 1961 15120
intro 15121
mp 15078 15106 15122
intro 15123
dne 15124
intro 15125
gen 15126
gen 15127
gen 15128
mp 230 15077 15129
intro 15130
= 13793 0
= 127 128
= 1 10193
refl 10998
law 15135
subst 15134 10998 112 11002 15136
subst 15133 0 1 14111 15137
subst 3932 113 17 1961 15138
intro 15139
= 14369 0
= 10676 0
imp 15142 191
spec 218 64 1961
spec 15143 1 15144
+ 3342 5
= 15146 1
= 1 14514
mulS 1 5
law 15149
refl 13793
law 15151
subst 15148 13793 14369 15150 15152
subst 15147 13793 0 1961 15153
mp 15141 15145 15154
mp 191 15140 15155
intro 15156
+ 15098 13793
+ 15098 0
= 15158 15159
+ 1 14514
= 15161 12600
= 14514 0
imp 15162 15163
+ 1 14519
= 15165 13
= 14519 5
imp 15166 15167
all 15168
spec 46 13793 1961
spec 15169 0 15170
spec 15164 15098 15171
* 127 168
+ 15173 14514
= 15174 1
* 113 6
* 2307 168
= 15177 1
* 17 6
* 112 168
= 15180 1
+ 15173 0
= 1 15182
add0 15098
law 15184
refl 15159
law 15186
subst 15183 15159 15098 15185 15187
= 1 15173
refl 15098
law 15190
subst 15189 15098 15179 1961 15191
subst 15181 15098 15159 15188 15192
* 1 168
= 15177 15194
refl 15176
law 15196
subst 15195 113 17 1961 15197
subst 15178 15179 15159 15193 15198
+ 3653 112
+ 64 15200
+ 1 15201
= 1 15177
* 2297 2344
+ 5 127
* 15205 2282
= 15206 1
+ 1 64
+ 15208 15200
+ 12827 1
+ 5 10676
= 15210 15211
spec 22 64 9968
spec 15212 15200 15213
* 1 2344
* 112 2344
+ 15215 15216
* 5 2282
* 127 2282
+ 15218 15219
= 15220 1
+ 15208 15216
+ 12827 15219
= 15223 15210
= 15219 1
+ 112 3653
spec 10412 3653 10413
+ 10840 148
* 127 51
+ 15229 146
= 15230 1
+ 112 148
+ 127 146
= 15233 128
refl 15232
law 15235
subst 15234 148 3653 11375 15236
= 15230 13136
spec 53 112 1961
refl 15228
law 15240
subst 15238 10840 112 15239 15241
subst 15231 15232 15226 15237 15242
* 127 313
+ 15229 10510
= 15244 15245
spec 12905 51 12906
spec 15246 5 15247
subst 15225 15228 15226 15243 15248
subst 15225 15226 15200 15227 15249
refl 15222
law 15251
subst 15224 15216 15200 15250 15252
+ 1 15219
= 15220 15254
= 15218 1
+ 52 64
+ 10019 3342
+ 1 3342
= 15258 15259
refl 15257
law 15261
subst 15260 52 1 10081 15262
spec 10088 5 10089
subst 15256 15257 15208 15263 15264
refl 15217
law 15266
subst 15255 15215 15208 15265 15267
subst 15221 15222 15209 15253 15268
* 15205 1
+ 59 10510
= 15270 15271
spec 79 112 10099
spec 15272 2344 15273
subst 15207 15217 15209 15269 15274
subst 15207 15209 15202 15214 15275
* 2297 6
* 15205 168
= 15278 15270
refl 15277
law 15280
subst 15279 6 2344 12585 15281
spec 10412 1 10413
subst 15195 113 2297 15283 15197
subst 15178 15277 15204 15282 15284
subst 15178 15204 15202 15276 15285
subst 15203 15176 15202 15286 15197
+ 15200 15208
+ 10658 127
+ 15289 12827
= 15290 1
+ 64 112
+ 1 15292
+ 3653 15293
+ 3342 127
+ 5 15295
+ 10658 15296
= 15297 1
+ 3653 15292
+ 1 15299
+ 10658 15295
+ 5 15301
= 15302 8
+ 10658 10676
+ 3342 12008
= 15304 15305
spec 13028 64 13029
spec 15306 112 15307
refl 15300
law 15309
subst 15303 15299 15201 15308 15310
spec 13028 1 13029
spec 12010 15292 15312
subst 15298 15300 15202 15311 15313
+ 112 15208
+ 3653 15315
+ 127 12827
+ 10658 15317
= 15318 12008
= 15317 1
+ 112 64
+ 1 15321
+ 127 3342
+ 5 15323
= 15324 8
spec 10412 64 10413
refl 15322
law 15327
subst 15325 15321 15292 15326 15328
spec 2289 64 10432
subst 15320 15322 15293 15329 15330
refl 15316
law 15332
subst 15319 15315 15293 15331 15333
+ 15289 1
+ 10658 128
= 15335 15336
+ 10767 5
+ 15338 1
= 15339 13024
all 15340
spec 23 3653 1961
spec 15341 112 15342
spec 15337 15208 15343
subst 15291 15316 15294 15334 15344
subst 15291 15294 15202 15314 15345
+ 15200 13793
+ 15289 14514
= 15348 15335
= 14514 1
= 14514 59
subst 15351 6 2344 12585 15152
subst 15350 15215 15208 15265 15352
refl 15347
law 15354
subst 15349 13793 15208 15353 15355
= 15174 15161
= 15173 1
= 15173 10510
subst 15359 6 2344 12585 15191
subst 15358 15216 15200 15250 15360
refl 15158
law 15362
subst 15357 15098 15200 15361 15363
subst 15175 15347 15288 15356 15364
subst 15175 15288 15202 15346 15365
subst 15175 15202 15176 15287 15366
subst 15175 15176 15159 15199 15367
mp 15160 15172 15368
mp 15132 15157 15369
mp 3863 1961 15370
intro 15371
gen 15372
mp 116 1961 15373
intro 15374
dne 15375
intro 15376
intro 15377
gen 15378
gen 15379
gen 15380
mp 227 15131 15381
intro 15382
+ 5 193
= 15384 0
= 193 0
imp 15385 15386
imp 217 15387
all 15388
= 12600 0
= 0 0
imp 15390 15391
ind 217
refl 0
law 15394
intro 15395
mp 15392 15393 15396
= 9 0
nz 8
law 15399
s 18
= 15401 1
+ 17 6
= 1 15403
addS 5 1
law 15405
refl 15384
law 15407
subst 15404 15384 9 15406 15408
subst 15402 15384 0 1961 15409
mp 15398 15400 15410
intro 15411
dne 15412
intro 15413
intro 15414
gen 15415
mp 15389 15397 15416
gen 15417
mp 219 15383 15418
intro 15419
spec 5883 1 5884
spec 11617 5 15421
spec 6899 1 6900
mp 108 15423 1961
mp 187 15424 1961
mp 186 15422 15425
mp 204 15426 1961
mp 8010 8011 15427
intro 15428
dne 15429
intro 15430
intro 15431
gen 15432
gen 15433
mp 215 15420 15434
intro 15435
mp 192 14108 1961
spec 1303 1 1961
+ 636 5
= 15439 1
= 1 133
refl 135
law 15442
subst 15441 135 17 1961 15443
subst 5498 17 135 15444 5506
= 15439 128
+ 51 2297
+ 112 193
+ 127 6
= 1 15449
= 15449 1
+ 127 2344
= 15452 1
+ 51 2307
= 15454 313
refl 2285
law 15456
subst 15455 113 2297 15283 15457
+ 127 313
+ 51 128
= 15459 15460
spec 10424 51 10425
spec 15461 1 15462
subst 15453 2285 15447 15458 15463
= 15449 128
refl 15448
law 15466
subst 15465 193 313 12614 15467
subst 15451 2284 15447 15464 15468
subst 15450 15448 15447 15469 15467
+ 10163 5
= 15471 1
+ 10163 1
= 15473 15460
spec 2387 112 2388
spec 15474 1 15475
subst 15472 2285 15447 15458 15476
= 15439 13
refl 740
law 15479
subst 15478 380 2381 11012 15480
subst 15440 2382 15447 15477 15481
subst 15440 15447 15448 15470 15482
subst 15446 193 5 13347 15483
subst 15440 135 17 15445 15484
mp 1264 15438 15485
intro 15486
mp 1305 1961 15487
intro 15488
gen 15489
mp 196 15437 15490
intro 15491
dne 15492
mp 1267 1961 15493
intro 15494
= 112 113
= 1 10998
refl 12571
law 15498
subst 15497 12571 17 12974 15499
subst 15496 0 1 14111 15500
subst 6167 25 5 1961 15501
mp 37 1961 15502
intro 15503
dne 15504
mp 1267 1961 15505
intro 15506
mp 192 15495 15507
intro 15508
dne 15509
mp 1267 1961 15510
intro 15511
gen 15512
mp 107 1961 15513
intro 15514
dne 15515
intro 15516
intro 15517
gen 15518
gen 15519
mp 211 15436 15520
intro 15521
= 8 168
imp 15523 89
all 15524
imp 15525 89
imp 238 15526
all 15527
imp 206 15528
all 15529
imp 97 89
imp 15531 14444
all 15532
ind 206
mp 97 1961 11623
intro 15535
dne 15536
intro 15537
gen 15538
mp 15533 15534 15539
= 25 380
imp 15541 89
all 15542
imp 15543 89
spec 175 1 1961
spec 174 17 15545
spec 15093 1 1961
= 637 6
imp 15548 89
all 15549
imp 15550 89
imp 710 15551
spec 175 17 1961
spec 15552 1 15553
mp 121 15554 1961
subst 5880 193 5 13347 15555
mp 1267 1961 15556
intro 15557
mp 369 15547 15558
mp 361 15546 15559
subst 14501 193 5 13347 15560
mp 15544 1961 15561
intro 15562
gen 15563
mp 196 15437 15564
intro 15565
dne 15566
mp 15526 1961 15567
intro 15568
spec 97 6 1961
subst 14428 0 1 14111 15570
mp 15526 1961 15571
intro 15572
mp 192 15569 15573
intro 15574
dne 15575
intro 15576
gen 15577
intro 15578
gen 15579
mp 15530 15540 15580
mp 207 15522 15581
intro 15582
imp 15386 89
= 6 193
imp 15585 89
all 15586
imp 15587 89
imp 15584 15588
imp 198 15589
all 15590
imp 15391 89
= 0 193
imp 15593 89
all 15594
imp 15595 89
imp 15592 15596
ind 198
mp 15391 1961 15395
intro 15599
dne 15600
intro 15601
mp 15597 15598 15602
= 193 193
spec 15586 1 1961
refl 193
law 15606
mp 15604 15605 15607
intro 15608
intro 15609
intro 15610
gen 15611
mp 15591 15603 15612
mp 199 15583 15613
intro 15614
mp 186 15422 1961
spec 110 1 1961
spec 109 5 15617
subst 5612 5 1 1961 5614
mp 4710 15618 15619
mp 204 15616 15620
mp 8010 8011 15621
intro 15622
intro 15623
gen 15624
gen 15625
mp 190 15615 15626
intro 15627
nz 1
law 15629
= 15384 12569
+ 1 6
= 15632 12600
= 6 0
imp 15633 15634
+ 1 168
= 15636 13
= 168 5
imp 15637 15638
all 15639
spec 46 193 1961
spec 15640 0 15641
spec 15635 5 15642
= 15403 1
= 1 12571
refl 12569
law 15646
subst 15645 12569 5 12575 15647
subst 12549 5 12569 15648 1961
+ 17 2344
= 15650 1
+ 17 313
= 15652 12558
spec 10265 51 10266
spec 15653 1 15654
subst 15651 2385 12546 12556 15655
= 15403 25
subst 15657 193 313 12614 15408
subst 15644 11475 12546 15656 15658
subst 15644 12546 7 12590 15659
subst 15644 7 12569 15649 15660
mp 15631 15643 15661
mp 15386 15630 15662
mp 89 1961 15663
intro 15664
gen 15665
mp 179 1961 15666
intro 15667
dne 15668
intro 15669
gen 15670
mp 182 15628 15671
intro 15672
spec 14783 1 1961
+ 380 5
= 15675 193
= 1 135
refl 25
law 15678
subst 15677 25 5 1961 15679
subst 5612 5 25 15680 5614
= 15675 1
+ 51 42
s 25
s 135
= 1 15685
= 15685 1
+ 42 51
+ 5 112
+ 15689 51
= 15690 1
+ 1 2282
spec 11476 17 11478
+ 1 2041
+ 5 1966
= 15695 8
refl 15694
law 15697
subst 15696 2041 2282 2300 15698
+ 15689 1
= 15700 10263
spec 22 17 9968
spec 15701 51 15702
subst 15691 15694 15692 15699 15703
subst 15691 15692 15683 15693 15704
s 42
= 1 15690
+ 42 0
s 15708
+ 15689 0
s 15710
= 15711 193
add0 42
law 15713
refl 15709
law 15715
subst 15712 15708 42 15714 15716
addS 42 0
law 15718
subst 15691 15709 15706 15717 15719
refl 15688
law 15721
subst 15707 15688 15706 15720 15722
= 15685 193
spec 2298 1 2299
refl 15684
law 15726
subst 15724 25 42 15725 15727
subst 15687 15706 15688 15723 15728
subst 15687 15688 15683 15705 15729
subst 15686 15684 15683 15730 15727
+ 2381 5
= 15732 1
+ 51 135
= 15734 313
refl 12558
law 15736
subst 15735 25 42 15725 15737
spec 2383 1 2389
subst 15733 12558 15683 15738 15739
= 15675 13
refl 169
law 15742
subst 15741 168 2282 12984 15743
subst 15682 12557 15683 15740 15744
subst 15682 15683 15684 15731 15745
subst 15676 25 5 15681 15746
mp 170 15674 15747
intro 15748
mp 14785 1961 15749
intro 15750
gen 15751
mp 107 1961 15752
intro 15753
dne 15754
intro 15755
gen 15756
gen 15757
mp 176 15673 15758
intro 15759
spec 130 1 1961
+ 113 5
= 15762 18
= 2308 113
= 2307 112
imp 15764 15765
= 7453 8
= 7452 5
imp 15767 15768
all 15769
spec 40 113 1961
spec 15770 17 15771
spec 15766 5 15772
+ 2307 17
= 15774 1
+ 1 15689
+ 133 5
= 1 15777
= 15777 1
+ 17 127
+ 15780 5
= 15781 1
+ 5 2297
spec 32 112 10281
+ 17 2307
= 15785 25
refl 10263
law 15787
subst 15786 113 2297 15283 15788
+ 15780 1
+ 17 128
= 15790 15791
spec 9926 112 9927
spec 15792 1 15793
subst 15782 10263 15783 15789 15794
subst 15782 15783 15776 15784 15795
= 15777 13
spec 10412 5 10413
refl 159
law 15799
subst 15797 135 15689 15798 15800
subst 15779 15700 15776 15796 15801
subst 15778 159 15776 15802 15800
+ 2297 5
+ 15205 17
= 15805 1
+ 1 135
+ 5 133
= 15808 8
refl 15807
law 15810
subst 15809 135 15689 15798 15811
+ 15205 1
= 15813 2288
spec 22 112 9968
spec 15814 5 15815
subst 15806 15807 15776 15812 15816
= 15774 42
refl 15762
law 15819
subst 15818 113 2297 15283 15820
subst 15775 15804 15776 15817 15821
subst 15775 15776 159 15803 15822
subst 15775 159 18 1961 15823
mp 15763 15773 15824
mp 114 15761 15825
intro 15826
mp 132 1961 15827
intro 15828
gen 15829
mp 162 1961 15830
intro 15831
dne 15832
intro 15833
gen 15834
gen 15835
gen 15836
mp 167 15760 15837
intro 15838
* 446 112
+ 15840 1
= 15841 146
imp 15842 89
all 15843
imp 15844 89
* 590 127
+ 15846 1
= 15847 15840
imp 15848 89
all 15849
imp 15850 89
+ 3653 10510
+ 15840 15852
= 15853 146
spec 15849 15852 1961
+ 10658 64
+ 15846 15856
= 15857 2353
= 1 9817
refl 553
law 15860
subst 15859 553 127 1961 15861
subst 5014 127 553 15862 5154
* 9817 5
+ 10658 15864
+ 15846 15865
* 9817 1
= 15866 15867
= 1 2307
refl 113
law 15870
subst 15869 113 17 1961 15871
subst 5498 17 113 15872 5506
= 15866 1
+ 3653 10767
+ 4946 15875
+ 64 15876
* 553 113
* 9817 2307
= 1 15879
= 15879 1
+ 5 446
* 15882 2297
+ 17 590
* 15884 15205
= 15885 1
+ 64 3653
+ 4946 10767
+ 15887 15888
+ 3342 10658
* 127 590
+ 4635 15891
+ 15890 15892
= 15893 1
+ 3653 15888
+ 64 15895
+ 10658 15892
+ 3342 15897
= 15898 10676
+ 10658 9896
+ 4635 12008
= 15900 15901
spec 13028 4946 13029
spec 15902 10767 15903
refl 15896
law 15905
subst 15899 15895 15876 15904 15906
+ 15890 1
= 15908 15305
spec 10787 3653 10788
spec 15909 15888 15910
subst 15894 15896 15877 15907 15911
* 5 2297
* 446 2297
+ 15913 15914
* 17 15205
* 590 15205
+ 15916 15917
= 15918 1
+ 15887 15914
+ 15890 15917
= 15921 15908
= 15917 1
+ 10179 15840
+ 4643 15846
= 15925 1
+ 4946 15840
+ 4635 15846
= 15928 9896
spec 3951 112 3952
refl 15927
law 15931
subst 15929 15840 10767 15930 15932
+ 1 15846
= 15925 15934
refl 15924
law 15936
subst 15935 10179 4946 10494 15937
subst 15926 15927 15888 15933 15938
* 590 8
+ 4643 3924
= 15940 15941
* 597 8
+ 3983 3923
= 15943 15944
all 15945
spec 74 446 1961
spec 15946 1 15947
spec 15942 112 15948
subst 15923 15924 15888 15939 15949
refl 15920
law 15951
subst 15922 15914 15888 15950 15952
+ 1 15917
= 15918 15954
= 15916 1
+ 59 3653
+ 69 10658
= 15958 12849
refl 15957
law 15960
subst 15959 59 64 3669 15961
spec 10036 1 10037
spec 72 112 15963
subst 15956 15957 15887 15962 15964
refl 15915
law 15966
subst 15955 15913 15887 15965 15967
subst 15919 15920 15889 15953 15968
* 15884 1
+ 70 3924
= 15970 15971
* 135 1
+ 335 59
= 15973 15974
all 15975
spec 80 5 1961
spec 15976 446 15977
spec 15972 2297 15978
subst 15886 15915 15889 15969 15979
subst 15886 15889 15877 15912 15980
* 15882 113
* 15884 2307
= 15983 15970
refl 15982
law 15985
subst 15984 113 2297 15283 15986
* 1 2307
= 15879 15988
spec 3331 5 3332
refl 15878
law 15991
subst 15989 553 15882 15990 15992
subst 15881 15982 15883 15987 15993
subst 15881 15883 15877 15981 15994
subst 15880 15878 15877 15995 15992
+ 4946 3653
+ 64 15997
+ 10767 15998
+ 4635 10658
+ 3342 16000
+ 15891 16001
= 16002 1
+ 10767 15997
+ 64 16004
+ 15891 16000
+ 3342 16006
= 16007 10676
= 16006 1
+ 10767 3653
+ 4946 16010
+ 15891 10658
+ 4635 16012
= 16013 9896
+ 15891 1
+ 1 15891
= 16015 16016
spec 15 10767 1961
spec 16017 3653 16018
refl 16011
law 16020
subst 16014 16010 15875 16019 16021
+ 15891 9896
+ 4635 16015
= 16023 16024
* 446 597
+ 16026 8
+ 16026 1
+ 5 16028
= 16027 16029
all 16030
spec 34 10767 1961
spec 16031 4946 16032
spec 16025 3653 16033
subst 16009 16011 15876 16022 16034
refl 16005
law 16036
subst 16008 16004 15876 16035 16037
+ 15891 10676
+ 3342 16015
= 16039 16040
spec 16031 64 16032
spec 16041 15997 16042
subst 16003 16005 15877 16038 16043
* 553 1
+ 3653 16045
+ 10767 16046
+ 15891 15865
= 16048 16015
= 15865 1
+ 64 4946
+ 3653 16051
+ 3342 4635
+ 10658 16053
= 16054 1
+ 3653 4946
+ 64 16056
+ 10658 4635
+ 3342 16058
= 16059 10676
spec 12850 4946 12851
refl 16057
law 16062
subst 16060 16056 15997 16061 16063
spec 15306 4946 15307
subst 16055 16057 15998 16064 16065
= 15865 12008
= 15864 1
* 15882 1
* 15884 5
= 16070 1
+ 59 10179
+ 69 4643
= 16073 1
+ 64 10179
+ 3342 4643
= 16076 10676
refl 16075
law 16078
subst 16077 10179 4946 10494 16079
= 16073 10498
refl 16072
law 16082
subst 16081 59 64 3669 16083
subst 16074 16075 16051 16080 16084
spec 15972 1 15978
subst 16071 16072 16051 16085 16086
= 15864 64
refl 16045
law 16089
subst 16088 553 15882 15990 16090
subst 16068 16069 16051 16087 16091
refl 16046
law 16093
subst 16067 16045 16051 16092 16094
subst 16050 16052 15998 16066 16095
refl 16047
law 16097
subst 16049 16046 15998 16096 16098
+ 1 15865
= 15866 16100
+ 15840 16046
refl 16102
law 16103
subst 16101 15840 10767 15930 16104
subst 15874 16047 15999 16099 16105
subst 15874 15999 15877 16044 16106
subst 15874 15877 15878 15996 16107
subst 15868 113 17 15873 16108
subst 15858 553 127 15863 16109
mp 15854 15855 16110
intro 16111
mp 15851 1961 16112
intro 16113
gen 16114
mp 116 1961 16115
intro 16116
dne 16117
mp 15845 1961 16118
intro 16119
gen 16120
mp 131 1961 16121
intro 16122
dne 16123
intro 16124
intro 16125
gen 16126
gen 16127
gen 16128
gen 16129
mp 158 15839 16130
intro 16131
+ 1177 1
= 16133 133
imp 16134 89
all 16135
imp 16136 89
+ 3788 1
= 16138 1177
imp 16139 89
all 16140
imp 16141 89
+ 1177 8
= 16143 133
spec 16140 8 1961
+ 3788 18
= 16146 2297
+ 9817 1
= 16146 16148
= 16146 1
+ 112 446
+ 5 16151
+ 1 16152
+ 553 113
+ 9817 2307
= 1 16155
= 16155 1
+ 15882 2297
+ 15884 15205
= 16159 1
+ 1 16151
+ 5 16161
spec 32 16151 10281
+ 446 2297
+ 5 16164
+ 590 15205
+ 17 16166
= 16167 25
= 16166 1
+ 1 1177
+ 5 3788
= 16171 8
spec 3331 112 3332
refl 16170
law 16174
subst 16172 1177 16151 16173 16175
+ 590 8
+ 5 1030
= 16177 16178
+ 597 8
+ 5 2782
= 16180 16181
all 16182
spec 34 446 1961
spec 16183 1 16184
spec 16179 112 16185
subst 16169 16170 16161 16176 16186
refl 16165
law 16188
subst 16168 16164 16161 16187 16189
+ 15884 1
+ 17 1030
= 16191 16192
spec 9926 446 9927
spec 16193 2297 16194
subst 16160 16165 16162 16190 16195
subst 16160 16162 16153 16163 16196
+ 15882 113
+ 15884 2307
= 16199 16191
refl 16198
law 16201
subst 16200 113 2297 15283 16202
+ 1 2307
= 16155 16204
refl 16154
law 16206
subst 16205 553 15882 15990 16207
subst 16157 16198 16158 16203 16208
subst 16157 16158 16153 16197 16209
subst 16156 16154 16153 16210 16207
+ 16151 13
+ 127 590
+ 16213 9977
= 16214 1
+ 1 15882
+ 112 16216
+ 5 15884
+ 127 16218
= 16219 1
+ 112 15882
+ 1 16221
+ 127 15884
+ 5 16223
= 16224 8
+ 127 25
= 16226 15791
spec 10424 5 10425
spec 16227 446 16228
refl 16222
law 16230
subst 16225 16221 16152 16229 16231
spec 2289 15882 10432
subst 16220 16222 16153 16232 16233
+ 446 13
+ 112 16235
+ 590 9977
+ 127 16237
= 16238 128
= 16237 1
+ 1 553
+ 5 9817
= 16242 8
refl 16241
law 16244
subst 16243 553 15882 15990 16245
spec 16179 5 16185
subst 16240 16241 16216 16246 16247
refl 16236
law 16249
subst 16239 16235 16216 16248 16250
+ 16213 1
+ 127 1030
= 16252 16253
+ 553 1
= 16255 10421
all 16256
spec 23 112 1961
spec 16257 446 16258
spec 16254 13 16259
subst 16215 16236 16217 16251 16260
subst 16215 16217 16153 16234 16261
+ 16151 8
+ 16213 18
= 16264 16252
refl 16263
law 16266
subst 16265 8 13 10223 16267
+ 1 18
= 16146 16269
refl 16143
law 16271
subst 16270 1177 16151 16173 16272
subst 16150 16263 16212 16268 16273
subst 16150 16212 16153 16262 16274
subst 16150 16153 16154 16211 16275
subst 16149 113 17 15873 16276
subst 16147 553 127 15863 16277
mp 16144 16145 16278
intro 16279
mp 16142 1961 16280
intro 16281
gen 16282
mp 116 1961 16283
intro 16284
dne 16285
mp 16137 1961 16286
intro 16287
gen 16288
mp 131 1961 16289
intro 16290
dne 16291
intro 16292
intro 16293
gen 16294
gen 16295
gen 16296
gen 16297
mp 145 16132 16298
intro 16299
= 2287 17
spec 14700 8 1961
+ 446 18
= 16303 1
= 16303 13
= 1 7452
subst 16306 2307 112 1961 7581
refl 112
law 16308
subst 11810 112 2307 16307 16309
+ 1 15205
+ 7452 5
= 1 16312
= 16312 1
+ 7766 5
= 16315 1
+ 5 5129
spec 32 127 10281
+ 17 553
= 16319 25
spec 10188 1 10189
refl 2288
law 16322
subst 16320 128 5129 16321 16323
+ 7766 1
+ 17 1730
= 16325 16326
spec 9926 127 9927
spec 16327 1 16328
subst 16316 2288 16317 16324 16329
subst 16316 16317 16311 16318 16330
= 16312 13
spec 10188 5 10189
refl 2308
law 16334
subst 16332 2307 15205 16333 16335
subst 16314 15813 16311 16331 16336
subst 16313 2308 16311 16337 16335
+ 127 13
+ 446 9977
= 16340 1
+ 5 7452
= 16342 8
refl 16204
law 16344
subst 16343 2307 15205 16333 16345
all 16179
spec 34 127 1961
spec 16347 1 16348
spec 10423 5 16349
subst 16341 16204 16311 16346 16350
= 16303 1730
refl 2287
law 16353
subst 16352 8 13 10223 16354
subst 16304 16339 16311 16351 16355
subst 16304 16311 2308 16338 16356
subst 16305 2307 112 16310 16357
subst 16304 113 17 15873 16358
mp 16301 16302 16359
intro 16360
mp 14702 1961 16361
intro 16362
gen 16363
mp 116 1961 16364
intro 16365
dne 16366
mp 9493 1961 16367
intro 16368
gen 16369
mp 116 1961 16370
intro 16371
dne 16372
intro 16373
intro 16374
gen 16375
gen 16376
gen 16377
mp 126 16300 16378
intro 16379
= 12569 1
spec 106 0 1961
= 12571 1
subst 16383 5 1 1961 12575
mp 16381 16382 16384
intro 16385
intro 16386
gen 16387
gen 16388
mp 111 16380 16389
intro 16390
= 2316 193
spec 100 51 1961
= 1 6
subst 16394 193 313 12614 15607
subst 12599 313 193 16395 12597
mp 16392 16393 16396
intro 16397
gen 16398
mp 103 16391 16399
intro 16400
spec 95 1 1961
spec 3 1 1961
mp 3 16402 16403
intro 16404
gen 16405
mp 98 16401 16406
intro 16407
= 12600 1
spec 90 0 1961
mp 16409 16410 12604
intro 16411
gen 16412
mp 93 16408 16413
intro 16414
* 69 193
* 17 221
= 16416 16417
imp 84 16418
all 16419
* 59 0
* 1 0
* 5 16422
= 16421 16423
ind 84
* 69 0
= 16426 1
* 5 0
* 17 0
= 16429 70
= 1 16428
mul0 1
law 16432
refl 16422
law 16434
subst 16431 16422 0 16433 16435
refl 16428
law 16437
subst 16430 0 16422 16436 16438
= 1 16429
mul0 5
law 16441
subst 16440 16428 0 16442 16438
subst 3876 16428 16423 16439 16443
mul0 59
law 16445
subst 16427 0 16423 16444 16446
mp 16424 16425 16447
* 430 6
= 16449 1
+ 82 69
* 430 5
+ 16452 430
= 16453 1
+ 83 69
+ 13270 430
= 16456 1
+ 59 5
* 17 16458
+ 69 17
* 112 16460
= 16461 335
= 1 15179
mulS 5 1
law 16464
refl 221
law 16466
subst 16463 221 16458 16465 16467
refl 16459
law 16469
subst 16462 16458 221 16468 16470
= 1 16461
+ 69 1
* 112 16473
+ 13270 335
= 16474 16475
spec 10854 59 10855
spec 16476 5 16477
subst 16472 16459 16455 16478 16470
subst 16457 16459 16417 16471 16479
= 16453 12355
refl 16451
law 16482
subst 16481 82 83 1961 16483
subst 16454 16455 16417 16480 16484
mulS 69 1
law 16486
subst 16450 16451 16417 16485 16487
intro 16488
gen 16489
mp 16420 16448 16490
gen 16491
gen 16492
mp 87 16415 16493
intro 16494
+ 112 17
* 16496 5
= 16497 1
* 1 18
* 5 16496
= 16500 1
+ 3666 64
+ 3653 3342
= 16503 1
+ 70 64
+ 148 3342
+ 148 1
= 16506 16507
spec 66 1 1961
spec 65 5 16509
refl 16505
law 16511
subst 16508 64 59 16510 16512
= 16503 15259
spec 65 17 16509
refl 16502
law 16516
subst 16514 3666 70 16515 16517
subst 16504 16505 77 16513 16518
* 5 113
+ 3653 59
= 16520 16521
spec 73 17 10073
spec 16522 5 16523
subst 16501 16502 77 16519 16524
* 16496 1
* 1 16496
= 16526 16527
spec 66 18 1961
spec 16528 1 16529
subst 16498 16499 77 16525 16530
gen 16531
gen 16532
gen 16533
mp 81 16495 16534
intro 16535
* 17 15384
+ 69 220
= 16537 16538
imp 72 16539
all 16540
* 5 12600
+ 59 16428
= 16542 16543
ind 72
* 17 12569
= 16546 1
= 69 1
+ 59 0
+ 69 0
= 16550 16473
refl 16549
law 16552
subst 16551 0 16428 16443 16553
= 1 16550
add0 59
law 16556
subst 16555 16549 59 16557 16553
subst 16548 16549 16543 16554 16558
= 16546 70
refl 16542
law 16561
subst 16560 12600 1 12604 16562
subst 16547 59 16543 16559 16563
mp 16544 16545 16564
* 112 15403
= 16566 1
* 17 9
* 112 15401
= 16569 1
+ 68 17
* 112 18
+ 16572 112
= 16573 1
+ 71 17
+ 430 148
+ 16576 112
= 16577 1
+ 70 17
+ 69 16579
+ 148 112
+ 430 16581
+ 430 1
= 16582 16583
mulS 17 1
law 16585
subst 15099 220 16579 16586 15101
refl 16580
law 16588
subst 16584 16579 220 16587 16589
+ 16576 1
+ 430 16507
= 16591 16592
+ 4826 5
+ 16594 1
+ 4826 8
= 16595 16596
all 16597
spec 23 69 1961
spec 16598 70 16599
spec 16593 17 16600
subst 16578 16580 16538 16590 16601
= 16573 2297
refl 16571
law 16604
subst 16603 68 71 1961 16605
subst 16574 16575 16538 16602 16606
mulS 17 8
law 16608
subst 16570 16571 16538 16607 16609
= 16566 335
refl 16537
law 16612
subst 16611 15384 9 15406 16613
subst 16567 16568 16538 16610 16614
intro 16615
gen 16616
mp 16541 16565 16617
gen 16618
gen 16619
mp 75 16536 16620
intro 16621
= 221 14131
imp 65 16623
all 16624
= 16422 48
ind 65
= 16428 1
* 0 5
= 1 16629
spec 49 1 1961
refl 48
law 16632
subst 16630 48 0 16631 16633
subst 16628 0 48 16634 16433
mp 16626 16627 16635
= 15179 1
= 16460 1
+ 64 5
= 1 6915
spec 62 1 1961
spec 61 5 16641
refl 14131
law 16643
subst 16640 14131 16639 16642 16644
= 16460 42
refl 16458
law 16647
subst 16646 59 64 1961 16648
subst 16638 16639 14131 16645 16649
subst 16637 16458 14131 16650 16465
intro 16651
gen 16652
mp 16625 16636 16653
gen 16654
mp 67 16622 16655
intro 16656
* 6 193
+ 221 193
= 16658 16659
imp 61 16660
all 16661
+ 16422 0
= 14254 16663
ind 61
= 14258 1
+ 16428 0
= 1 16667
add0 16422
law 16669
refl 16663
law 16671
subst 16668 16663 16422 16670 16672
subst 3876 16422 16663 16673 16436
subst 16666 0 16663 16674 14262
mp 16664 16665 16675
* 168 6
= 16677 1
+ 278 168
= 16679 1
+ 60 6
+ 69 5
+ 16682 168
= 16683 1
+ 60 5
s 16685
+ 16682 17
s 16687
= 16688 1
+ 16458 1
s 16690
+ 16460 5
s 16692
= 16693 1
+ 16458 193
+ 16460 6
= 16696 15632
refl 16695
law 16698
subst 16697 16458 221 16468 16699
= 1 16696
addS 16458 1
law 16702
subst 16701 16695 16691 16703 16699
subst 16694 16695 16659 16700 16704
= 16688 193
+ 16682 1
+ 16473 5
= 16707 16708
+ 523 1
+ 16583 5
= 16710 16711
all 16712
spec 29 59 1961
spec 16713 1 16714
spec 16709 5 16715
refl 16686
law 16717
subst 16706 16685 16690 16716 16718
subst 16689 16691 16659 16705 16719
addS 60 5
law 16721
subst 16684 16686 16659 16720 16722
= 16679 15636
subst 16724 58 60 1961 14382
subst 16680 16681 16659 16723 16725
mulS 6 1
law 16727
subst 16678 14380 16659 16726 16728
intro 16729
gen 16730
mp 16662 16676 16731
gen 16732
mp 63 16657 16733
intro 16734
* 51 193
= 16736 193
imp 56 16737
all 16738
* 51 0
= 16740 0
ind 56
mul0 51
law 16743
mp 16741 16742 16744
* 51 6
= 16746 1
+ 55 51
+ 244 51
= 16749 1
+ 55 0
s 16751
+ 244 0
s 16753
= 16754 1
s 55
= 245 193
refl 16756
law 16758
subst 16757 55 1 1961 16759
= 16754 193
add0 55
law 16762
refl 16752
law 16764
subst 16761 16751 55 16763 16765
subst 16755 16756 193 16760 16766
addS 55 0
law 16768
subst 16750 16752 193 16767 16769
mulS 51 1
law 16771
subst 16747 16748 193 16770 16772
intro 16773
gen 16774
mp 16739 16745 16775
mp 57 16735 16776
intro 16777
= 10019 1
+ 16422 1
+ 16428 5
= 16781 1
= 16781 13
refl 16780
law 16784
subst 16783 16422 0 16433 16785
subst 16782 2 1 16403 16786
mulS 1 0
law 16788
subst 16779 16780 1 16787 16789
gen 16790
mp 54 16778 16791
intro 16792
* 0 193
= 16794 0
imp 49 16795
all 16796
* 0 0
= 16798 0
ind 49
mul0 0
law 16801
mp 16799 16800 16802
* 0 6
= 16804 1
+ 48 0
+ 16629 0
= 16807 1
add0 48
law 16809
subst 16808 48 0 1961 16810
mulS 0 1
law 16812
subst 16805 16806 0 16811 16813
intro 16814
gen 16815
mp 16797 16803 16816
mp 50 16793 16817
intro 16818
= 113 25
imp 16820 3863
= 128 8
imp 16822 15112
all 16823
spec 40 17 1961
spec 16824 5 16825
spec 16821 1 16826
= 135 1
= 15689 1
spec 14 5 12596
subst 16829 13 8 16830 1961
subst 16828 42 8 16831 15725
mp 36 16827 16832
intro 16833
gen 16834
gen 16835
gen 16836
mp 47 16819 16837
intro 16838
+ 17 193
= 16840 15384
imp 16841 37
imp 38 16842
all 16843
= 12569 12600
imp 16845 104
ind 38
subst 16383 12600 1 12604 1961
subst 1718 12569 1 16848 15648
intro 16849
mp 16846 16847 16850
= 15684 9
inj 25 8
law 16853
+ 112 6
= 16855 1
subst 16856 15384 9 15406 1961
= 1 16855
addS 17 1
law 16859
refl 16840
law 16861
subst 16858 16840 15684 16860 16862
subst 15687 16840 9 16857 16863
mp 16852 16854 16864
mp 36 1961 16865
intro 16866
intro 16867
gen 16868
mp 16844 16851 16869
gen 16870
gen 16871
mp 41 16839 16872
intro 16873
+ 112 18
= 16875 1
+ 16496 5
= 16877 1
+ 9977 1
+ 17 112
+ 16880 1
= 16881 10703
spec 9926 17 9927
spec 16882 1 16883
= 16877 13
spec 2298 5 2299
refl 19
law 16887
subst 16885 18 9977 16886 16888
subst 16878 16879 31 16884 16889
= 1 16877
+ 16496 1
= 16892 10702
spec 2310 5 2311
spec 16893 1 16894
subst 16891 19 20 16895 16888
subst 16876 19 31 16890 16896
gen 16897
gen 16898
gen 16899
mp 35 16874 16900
intro 16901
+ 17 13
+ 135 17
= 1 16904
spec 2310 1 2311
spec 9925 5 16906
refl 26
law 16908
subst 16905 26 16903 16907 16909
= 16875 113
refl 20
law 16912
subst 16911 8 13 10223 16913
subst 16876 16903 26 16910 16914
subst 16878 20 26 16915 16895
gen 16916
gen 16917
gen 16918
mp 30 16902 16919
intro 16920
+ 18 193
+ 17 15384
= 16922 16923
imp 21 16924
all 16925
+ 8 0
+ 5 12600
= 16927 16928
ind 21
+ 18 0
= 16931 1
= 18 25
= 1 12569
refl 12600
law 16935
subst 16934 12600 1 12604 16936
refl 8
law 16938
subst 16933 1 12600 16937 16939
add0 8
law 16941
subst 16932 8 16928 16940 16942
mp 16929 16930 16943
+ 16496 6
= 16945 1
s 19
s 16877
= 16948 1
s 20
s 16875
= 16951 1
+ 17 9
+ 112 15401
= 16954 113
refl 16953
law 16956
subst 16955 9 15384 15409 16957
= 1 16954
addS 17 8
law 16960
subst 16959 16953 16950 16961 16957
subst 16952 16953 16923 16958 16962
= 16948 193
refl 16947
law 16965
subst 16964 19 20 1961 16966
subst 16949 16950 16923 16963 16967
addS 18 1
law 16969
subst 16946 16947 16923 16968 16970
intro 16971
gen 16972
mp 16926 16944 16973
gen 16974
gen 16975
mp 24 16921 16976
intro 16977
= 15384 12541
imp 14 16979
all 16980
= 12600 2
ind 14
+ 0 5
= 1 16984
refl 2
law 16986
subst 16985 2 1 16403 16987
subst 16381 1 2 16988 12604
mp 16982 16983 16989
s 13
= 1 12544
spec 11 1 1961
spec 10 5 16993
subst 16992 12541 16991 16994 12616
= 15401 193
refl 9
law 16997
subst 16996 8 13 1961 16998
subst 15402 16991 12541 16995 16999
subst 15644 9 12541 17000 15406
intro 17001
gen 17002
mp 16981 16990 17003
gen 17004
mp 16 16978 17005
intro 17006
+ 6 193
s 15384
= 17008 17009
imp 10 17010
all 17011
+ 193 0
= 17013 12601
ind 10
+ 6 0
= 17016 1
subst 15585 1 12600 16937 15607
add0 193
law 17019
subst 17017 193 12601 17018 17020
mp 17014 17015 17021
+ 168 6
= 17023 1
s 7
s 12547
= 17026 1
s 9
s 15401
= 17029 193
refl 17028
law 17031
subst 17030 9 15384 15409 17032
= 17026 193
refl 17025
law 17035
subst 17034 7 9 1961 17036
subst 17027 17028 17009 17033 17037
addS 6 1
law 17039
subst 17024 17025 17009 17038 17040
intro 17041
gen 17042
mp 17012 17022 17043
gen 17044
mp 12 17007 17045
intro 17046
+ 0 193
= 17048 193
imp 3 17049
all 17050
+ 0 0
= 17052 0
ind 3
add0 0
law 17055
mp 17053 17054 17056
+ 0 6
= 17058 1
s 2
s 16984
= 17061 193
refl 17060
law 17063
subst 17062 2 1 1961 17064
addS 0 1
law 17066
subst 17059 17060 193 17065 17067
intro 17068
gen 17069
mp 17051 17057 17070
mp 4 17047 17071"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((((∀ n3 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = (n0 + (Nat.succ 0))) → False)) → False) → (n1 = 0)) → ((((∀ n3 : Nat, ((((n0 + (Nat.succ 0)) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, ((((((n0 + (Nat.succ 0)) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (n0 + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n1) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n3 : Nat, ((((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = n0) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, (((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n0) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n3) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n5 * n6) * n2) = n4) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n2)))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∃ n3 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = (n0 + (Nat.succ 0)))) → (n1 = 0)) ∧ ((∃ n3 : Nat, (((n0 + (Nat.succ 0)) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, ((((n0 + (Nat.succ 0)) + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (n0 + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (n0 + (Nat.succ 0))) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n1) = n4))))))))))) → ((((∃ n3 : Nat, (((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) + n3) = n0)) → (n2 = 0)) ∧ ((∃ n3 : Nat, ((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (((n0 + n3) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0)))) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (((Nat.succ (Nat.succ 0)) * n0) + (Nat.succ 0))) * n8))) + n4)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n0)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n0) * n8))) + n5)))))))) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n3)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ ((Nat.succ n9) * n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + ((Nat.succ n9) * n10))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))))))) ∧ (((n5 * n6) * n2) = n4))))))))))) → (n1 = n2)))))) :=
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
