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
s 0
v n0
+ 1 2
z
s 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
= 12 4
imp 11 13
+ 6 2
= 15 0
imp 16 8
all 17
imp 18 8
v n3
+ 6 20
v n7
= 21 22
v n1
* 5 24
s 25
= 15 26
imp 27 8
all 28
imp 29 8
* 2 26
+ 31 5
= 12 32
imp 33 8
all 34
imp 35 8
imp 36 8
imp 30 37
imp 38 8
s 12
+ 40 2
v n12
= 41 42
imp 43 8
all 44
imp 45 8
s 24
+ 47 2
* 40 20
s 49
= 48 50
imp 51 8
all 52
imp 53 8
* 2 50
+ 55 24
= 0 56
imp 57 8
all 58
imp 59 8
imp 60 8
imp 54 61
imp 62 8
* 40 24
s 64
+ 65 2
s 40
* 67 20
s 68
= 66 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 64
= 0 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
imp 63 82
imp 46 83
all 84
all 85
v n5
s 87
+ 88 2
v n10
s 90
* 91 24
s 92
= 89 93
imp 94 8
all 95
imp 96 8
* 2 93
+ 98 87
= 12 99
imp 100 8
all 101
imp 102 8
imp 103 8
imp 97 104
imp 105 8
imp 106 8
imp 86 107
imp 108 8
imp 109 8
imp 39 110
imp 111 8
imp 112 8
all 113
imp 114 8
imp 115 8
all 116
imp 117 8
= 41 6
imp 119 8
all 120
imp 121 8
imp 122 83
all 123
all 124
s 6
* 126 24
s 127
= 3 128
imp 129 8
all 130
imp 131 8
* 2 128
+ 133 0
= 12 134
imp 135 8
all 136
imp 137 8
imp 138 8
imp 132 139
imp 140 8
imp 141 8
imp 125 142
imp 143 8
imp 144 8
imp 39 145
imp 146 8
imp 147 8
all 148
imp 149 8
imp 150 8
all 151
imp 152 8
v n8
= 41 154
imp 155 8
all 156
imp 157 8
imp 158 83
all 159
all 160
s 20
+ 162 2
v n6
s 164
* 165 24
s 166
= 163 167
imp 168 8
all 169
imp 170 8
* 2 167
+ 172 20
= 12 173
imp 174 8
all 175
imp 176 8
imp 177 8
imp 171 178
imp 179 8
imp 180 8
imp 161 181
imp 182 8
imp 183 8
imp 39 184
imp 185 8
imp 186 8
all 187
imp 188 8
imp 189 8
all 190
imp 191 8
* 24 2
* 193 164
= 194 12
imp 195 8
imp 192 196
imp 197 8
imp 198 8
imp 153 199
imp 200 8
imp 201 8
imp 118 202
imp 203 8
imp 204 8
imp 23 205
imp 206 8
imp 207 8
all 208
imp 209 8
imp 210 8
all 211
imp 212 8
imp 213 8
all 214
imp 215 8
imp 216 8
all 217
imp 218 8
imp 19 219
imp 220 8
imp 14 221
imp 222 8
+ 5 2
= 224 0
imp 225 8
all 226
imp 227 8
+ 5 24
= 229 20
imp 228 230
+ 0 2
= 232 5
imp 233 8
all 234
imp 235 8
= 24 4
imp 236 237
imp 238 8
imp 231 239
imp 240 8
= 6 4
= 2 4
imp 242 243
= 224 6
imp 245 8
all 246
imp 247 8
= 48 6
imp 249 8
all 250
imp 251 8
* 6 24
+ 253 2
* 0 12
= 254 255
imp 256 8
imp 252 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 248 262
imp 263 8
imp 244 264
imp 265 8
= 12 2
imp 266 267
imp 241 268
imp 223 269
all 270
all 271
all 272
all 273"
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
+ 51 1
= 231 5
imp 232 89
all 233
imp 234 89
imp 235 197
all 236
= 7 17
imp 238 89
all 239
imp 240 89
imp 200 241
all 242
all 243
s 127
+ 245 1
v n5
s 247
= 246 248
imp 249 89
all 250
imp 251 89
* 245 5
+ 253 112
= 254 247
* 245 1
+ 256 17
= 257 247
imp 258 204
imp 255 259
imp 252 260
all 261
all 262
all 263
all 264
all 265
all 266
s 112
+ 268 1
= 269 247
imp 270 89
all 271
imp 272 89
* 127 112
+ 274 17
= 275 247
imp 276 89
imp 273 277
imp 278 89
= 7 247
imp 280 89
all 281
imp 282 89
* 127 5
+ 284 1
= 285 247
imp 286 89
imp 283 287
imp 288 89
= 112 5
= 17 1
imp 291 89
imp 290 292
imp 293 89
imp 289 294
imp 279 295
all 296
all 297
all 298
all 299
all 300
all 301
= 17 0
= 5 0
imp 303 304
= 231 112
imp 306 89
all 307
imp 308 89
= 7 127
imp 310 89
all 311
imp 312 89
* 112 17
+ 314 1
= 315 127
imp 316 89
imp 313 317
imp 318 89
imp 319 89
all 320
imp 321 89
imp 309 322
imp 323 89
imp 305 324
imp 325 89
imp 303 191
+ 148 1
= 328 127
imp 329 89
imp 313 330
imp 331 89
imp 332 89
all 333
imp 334 89
imp 309 335
imp 336 89
imp 327 337
imp 338 89
imp 339 104
imp 326 340
all 341
all 342
all 343
all 344
= 7 112
imp 346 89
all 347
imp 348 89
+ 69 1
= 350 112
imp 351 89
imp 349 352
imp 353 89
imp 354 326
all 355
all 356
all 357
all 358
= 231 6
imp 360 89
all 361
imp 362 89
all 363
imp 186 89
imp 365 204
all 366
all 367
s 51
+ 369 1
* 51 5
s 371
= 370 372
imp 373 89
all 374
imp 375 89
* 1 372
+ 377 51
= 17 378
imp 379 89
all 380
imp 381 89
imp 382 89
imp 376 383
imp 384 89
= 169 0
imp 386 89
all 387
imp 388 89
* 168 112
s 390
= 7 391
imp 392 89
all 393
imp 394 89
* 1 391
+ 396 5
= 127 397
imp 398 89
all 399
imp 400 89
imp 401 89
imp 395 402
imp 403 89
* 168 5
s 405
+ 406 1
s 168
* 408 112
s 409
= 407 410
imp 411 89
all 412
imp 413 89
* 1 410
+ 415 405
= 127 416
imp 417 89
all 418
imp 419 89
imp 420 89
imp 414 421
imp 422 89
imp 404 423
imp 389 424
all 425
all 426
imp 385 89
imp 427 428
imp 429 89
imp 430 89
imp 385 431
imp 432 89
imp 433 89
all 434
imp 435 89
imp 436 89
all 437
imp 438 89
= 231 17
imp 440 89
all 441
imp 442 89
= 231 69
imp 444 89
all 445
imp 446 89
imp 235 447
imp 443 448
all 449
all 450
* 112 1
= 452 17
imp 453 89
all 454
imp 455 89
= 452 69
imp 457 89
all 458
imp 459 89
imp 456 460
all 461
all 462
all 463
imp 173 108
all 465
all 466
= 25 69
imp 468 89
all 469
imp 470 89
imp 235 471
all 472
all 473
= 8 112
imp 475 89
all 476
imp 477 89
= 59 17
imp 479 89
all 480
imp 481 89
imp 478 482
imp 235 483
all 484
imp 121 89
imp 485 486
imp 487 89
imp 488 89
imp 235 489
imp 490 89
imp 491 89
all 492
imp 493 89
all 494
all 495
= 7 268
imp 497 89
all 498
imp 499 89
* 268 1
+ 501 5
= 502 17
imp 503 89
all 504
imp 505 89
imp 506 89
imp 500 507
imp 508 89
imp 509 89
all 510
imp 511 89
all 512
all 513
* 391 1
+ 515 5
= 516 127
imp 517 89
all 518
imp 519 89
imp 520 89
imp 395 521
imp 522 89
imp 523 404
all 524
all 525
all 526
all 527
imp 404 89
all 529
imp 530 89
all 531
all 532
all 533
* 5 5
* 5 535
s 536
= 58 537
imp 538 89
all 539
imp 540 89
imp 235 541
all 542
* 314 59
* 148 70
= 544 545
all 546
all 547
all 548
all 549
= 231 127
imp 551 89
all 552
imp 553 89
= 8 127
imp 555 89
all 556
imp 557 89
= 59 247
imp 559 89
all 560
imp 561 89
imp 558 562
imp 235 563
all 564
= 25 112
imp 566 89
all 567
imp 568 89
* 168 247
s 570
* 571 5
* 268 247
s 573
* 574 1
s 575
= 572 576
imp 577 89
all 578
imp 579 89
imp 580 89
all 581
imp 582 89
imp 241 583
imp 569 584
imp 565 585
imp 554 586
all 587
all 588
all 589
all 590
s 70
* 5 592
+ 593 1
* 17 594
s 595
s 69
* 597 592
= 596 598
all 599
all 600
all 601
= 59 112
imp 603 89
all 604
imp 605 89
imp 204 606
imp 235 607
all 608
* 6 127
s 610
* 611 1
* 268 127
s 613
* 614 17
s 615
= 612 616
imp 617 89
all 618
imp 619 89
imp 349 620
all 621
imp 622 89
all 623
imp 624 89
imp 609 625
imp 443 626
all 627
all 628
s 501
+ 314 5
* 630 631
+ 17 632
* 1 631
+ 634 17
* 635 268
+ 636 5
= 633 637
all 638
all 639
all 640
all 641
= 169 614
imp 643 89
all 644
imp 645 89
* 1 614
+ 647 17
= 247 648
imp 649 89
all 650
imp 651 89
imp 652 89
imp 646 653
imp 654 89
* 614 1
= 656 5
imp 657 89
all 658
imp 659 89
+ 247 5
= 661 648
imp 662 89
all 663
imp 664 89
imp 665 89
imp 646 666
imp 667 89
imp 660 668
imp 655 669
all 670
all 671
all 672
all 673
all 674
= 59 127
imp 676 89
all 677
imp 678 89
imp 478 679
imp 235 680
all 681
= 5 648
imp 683 89
all 684
imp 685 89
imp 686 89
imp 646 687
imp 688 89
= 169 247
imp 690 89
all 691
imp 692 89
v n6
* 168 694
s 695
= 7 696
imp 697 89
all 698
imp 699 89
v n7
* 1 696
+ 702 5
= 701 703
imp 704 89
all 705
imp 706 89
imp 707 89
imp 700 708
imp 709 89
= 112 703
imp 711 89
all 712
imp 713 89
imp 714 89
imp 700 715
imp 716 89
imp 710 717
imp 693 718
all 719
all 720
imp 721 89
imp 689 722
imp 723 89
imp 724 89
all 725
imp 726 89
imp 478 727
imp 682 728
imp 309 729
all 730
all 731
all 732
all 733
imp 404 558
all 735
all 736
all 737
all 738
= 169 268
imp 740 89
all 741
imp 742 89
+ 501 17
= 744 127
imp 745 89
all 746
imp 747 89
imp 748 89
imp 743 749
imp 750 89
= 502 127
imp 752 89
all 753
imp 754 89
imp 755 89
imp 500 756
imp 757 89
imp 758 104
imp 751 759
all 760
all 761
all 762
all 763
imp 404 523
all 765
all 766
all 767
all 768
= 7 614
imp 770 89
all 771
imp 772 89
+ 647 5
= 247 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 773 779
imp 780 89
imp 781 104
imp 655 782
all 783
all 784
all 785
all 786
all 787
= 128 5
imp 789 89
all 790
imp 791 89
* 168 127
s 793
= 7 794
imp 795 89
all 796
imp 797 89
* 1 794
+ 799 5
= 112 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 798 805
imp 806 89
imp 710 807
imp 693 808
all 809
all 810
imp 811 89
all 812
imp 813 89
imp 792 814
imp 485 815
imp 235 816
all 817
all 818
all 819
all 820
s 253
= 269 822
imp 823 89
all 824
imp 825 89
* 1 822
+ 827 112
= 17 828
imp 829 89
all 830
imp 831 89
imp 832 89
imp 826 833
imp 834 89
= 169 694
imp 836 89
all 837
imp 838 89
* 168 701
s 840
= 7 841
imp 842 89
all 843
imp 844 89
v n8
* 1 841
+ 847 5
= 846 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 845 853
imp 854 89
imp 855 404
imp 839 856
all 857
all 858
imp 859 89
imp 835 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 865 89
all 866
imp 867 89
all 868
all 869
all 870
all 871
* 168 846
s 873
= 7 874
imp 875 89
all 876
imp 877 89
v n9
* 1 874
+ 880 5
= 879 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 878 886
imp 887 89
imp 888 710
imp 693 889
all 890
all 891
= 169 112
imp 893 89
all 894
imp 895 89
= 247 800
imp 897 89
all 898
imp 899 89
imp 900 89
imp 798 901
imp 902 89
imp 903 710
imp 896 904
imp 892 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
imp 839 424
all 914
all 915
imp 835 89
imp 916 917
imp 918 89
imp 919 89
imp 385 920
imp 921 89
imp 922 89
all 923
imp 924 89
imp 925 89
all 926
imp 927 89
s 694
= 169 929
imp 930 89
all 931
imp 932 89
imp 933 424
all 934
all 935
* 245 112
s 937
+ 938 1
s 245
* 940 5
s 941
= 939 942
imp 943 89
all 944
imp 945 89
* 1 942
+ 947 937
= 17 948
imp 949 89
all 950
imp 951 89
imp 952 89
imp 946 953
imp 954 89
imp 955 89
imp 936 956
imp 957 89
imp 958 89
imp 385 959
imp 960 89
imp 961 89
all 962
imp 963 89
imp 964 89
all 965
imp 966 89
imp 928 967
all 968
all 969
imp 928 89
all 971
imp 972 89
all 973
= 269 372
imp 975 89
all 976
imp 977 89
+ 377 112
= 17 979
imp 980 89
all 981
imp 982 89
imp 983 89
imp 978 984
imp 985 89
imp 986 89
imp 427 987
imp 988 89
imp 989 89
imp 385 990
imp 991 89
imp 992 89
all 993
imp 994 89
imp 995 89
all 996
imp 997 89
= 1 51
imp 998 999
all 1000
= 269 942
imp 1002 89
all 1003
imp 1004 89
+ 947 112
= 17 1006
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
imp 1005 1011
imp 1012 89
imp 1013 89
imp 936 1014
imp 1015 89
imp 1016 89
imp 385 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
= 169 701
imp 1026 89
all 1027
imp 1028 89
imp 1029 424
all 1030
all 1031
* 248 5
s 1033
= 269 1034
imp 1035 89
all 1036
imp 1037 89
* 1 1034
+ 1039 112
= 17 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
imp 1038 1045
imp 1046 89
imp 1047 89
imp 1032 1048
imp 1049 89
imp 1050 89
imp 385 1051
imp 1052 89
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
* 168 1
= 5 1060
imp 1061 89
imp 1059 1062
imp 1063 89
imp 1064 89
all 1065
imp 1066 89
imp 1025 1067
all 1068
all 1069
imp 928 235
all 1071
all 1072
= 246 1034
imp 1074 89
all 1075
imp 1076 89
+ 1039 127
= 17 1078
imp 1079 89
all 1080
imp 1081 89
imp 1082 89
imp 1077 1083
imp 1084 89
imp 1085 89
imp 1032 1086
imp 1087 89
imp 1088 89
imp 385 1089
imp 1090 89
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
imp 1059 104
imp 1097 1098
all 1099
all 1100
all 1101
s 701
+ 1103 1
= 1104 694
imp 1105 89
all 1106
imp 1107 89
= 127 0
imp 1108 1109
+ 694 1
= 1111 701
imp 1112 89
all 1113
imp 1114 89
+ 879 112
v n10
= 1116 1117
v n15
= 169 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 424
all 1124
all 1125
+ 248 1
v n13
s 1128
* 1129 5
s 1130
= 1127 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 247
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
imp 1144 89
imp 1126 1145
imp 1146 89
imp 1147 89
imp 385 1148
imp 1149 89
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
all 1154
imp 1155 89
v n14
= 169 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 424
all 1162
all 1163
v n12
s 1165
* 1166 5
s 1167
= 246 1168
imp 1169 89
all 1170
imp 1171 89
* 1 1168
+ 1173 127
= 17 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 89
imp 1172 1179
imp 1180 89
imp 1181 89
imp 1164 1182
imp 1183 89
imp 1184 89
imp 385 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
all 1191
imp 1192 89
= 169 846
imp 1194 89
all 1195
imp 1196 89
imp 1197 424
all 1198
all 1199
* 929 5
s 1201
= 269 1202
imp 1203 89
all 1204
imp 1205 89
* 1 1202
+ 1207 112
= 17 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
imp 1206 1213
imp 1214 89
imp 1215 89
imp 1200 1216
imp 1217 89
imp 1218 89
imp 385 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
* 59 846
= 1228 17
imp 1229 89
imp 1227 1230
imp 1231 89
imp 1232 89
imp 1193 1233
imp 1234 89
imp 1235 89
imp 1156 1236
imp 1237 89
imp 1238 89
imp 1118 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
imp 1244 89
all 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1115 1253
imp 1254 89
imp 1110 1255
imp 1256 89
+ 247 112
= 1258 694
v n11
= 169 1260
imp 1261 89
all 1262
imp 1263 89
imp 1264 424
all 1265
all 1266
s 879
* 1268 5
s 1269
= 1127 1270
imp 1271 89
all 1272
imp 1273 89
* 1 1270
+ 1275 247
= 17 1276
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 1274 1281
imp 1282 89
imp 1283 89
imp 1267 1284
imp 1285 89
imp 1286 89
imp 385 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 1292 89
all 1293
imp 1294 89
= 169 1117
imp 1296 89
all 1297
imp 1298 89
imp 1299 424
all 1300
all 1301
s 846
* 1303 5
s 1304
= 246 1305
imp 1306 89
all 1307
imp 1308 89
* 1 1305
+ 1310 127
= 17 1311
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1309 1316
imp 1317 89
imp 1318 89
imp 1302 1319
imp 1320 89
imp 1321 89
imp 385 1322
imp 1323 89
imp 1324 89
all 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
* 59 127
= 1331 17
imp 1227 1332
imp 1330 1333
imp 1295 1334
imp 1259 1335
imp 1257 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
= 269 17
imp 1345 89
all 1346
imp 1347 89
imp 1348 191
imp 1332 89
imp 1227 1350
imp 1351 89
imp 1352 89
imp 1330 1353
imp 1354 89
imp 1355 89
imp 1295 1356
imp 1357 89
imp 1358 89
imp 1259 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 569 1373
imp 1374 89
imp 1349 1375
imp 1376 89
imp 1377 191
imp 1348 1378
all 1379
all 1380
all 1381
= 246 112
imp 1383 89
all 1384
imp 1385 89
imp 1386 304
= 113 127
imp 1388 89
all 1389
imp 1390 89
+ 694 112
= 1392 701
= 169 1165
imp 1394 89
all 1395
imp 1396 89
imp 1397 424
all 1398
all 1399
s 1117
* 1401 5
s 1402
= 1127 1403
imp 1404 89
all 1405
imp 1406 89
* 1 1403
+ 1408 247
= 17 1409
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
imp 1407 1414
imp 1415 89
imp 1416 89
imp 1400 1417
imp 1418 89
imp 1419 89
imp 385 1420
imp 1421 89
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
= 246 1270
imp 1429 89
all 1430
imp 1431 89
+ 1275 127
= 17 1433
imp 1434 89
all 1435
imp 1436 89
imp 1437 89
imp 1432 1438
imp 1439 89
imp 1440 89
imp 1267 1441
imp 1442 89
imp 1443 89
imp 385 1444
imp 1445 89
imp 1446 89
all 1447
imp 1448 89
imp 1449 89
all 1450
imp 1451 89
* 59 247
= 1453 17
imp 1454 89
imp 1227 1455
imp 1456 89
imp 1457 89
imp 1452 1458
imp 1459 89
imp 1460 89
imp 1428 1461
imp 1462 89
imp 1463 89
imp 1393 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1391 1478
imp 1479 89
imp 1387 1480
imp 1481 89
+ 940 1
= 1483 268
imp 1484 89
all 1485
imp 1486 89
imp 1487 191
= 269 245
imp 1489 89
all 1490
imp 1491 89
+ 929 112
= 1493 1103
= 169 1166
imp 1495 89
all 1496
imp 1497 89
imp 1498 424
all 1499
all 1500
s 1401
* 1502 5
s 1503
= 1127 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 247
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
imp 385 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
all 1527
imp 1528 89
s 1260
= 169 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 424
all 1535
all 1536
s 1268
* 1538 5
s 1539
= 246 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 127
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 89
imp 1537 1554
imp 1555 89
imp 1556 89
imp 385 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
imp 1565 1353
imp 1566 89
imp 1567 89
imp 1529 1568
imp 1569 89
imp 1570 89
imp 1494 1571
imp 1572 89
imp 1573 89
all 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
imp 1492 1585
imp 1586 89
imp 1488 1587
imp 1588 89
* 268 5
* 1 168
= 1590 1591
imp 1589 1592
imp 1482 1593
all 1594
all 1595
all 1596
all 1597
imp 1332 1257
imp 1227 1599
imp 1330 1600
imp 1295 1601
imp 1259 1602
all 1603
all 1604
all 1605
all 1606
all 1607
all 1608
all 1609
+ 268 17
= 1611 127
= 1127 127
imp 1613 89
all 1614
imp 1615 89
imp 1616 304
= 128 247
imp 1618 89
all 1619
imp 1620 89
+ 701 112
= 1622 846
= 169 1128
imp 1624 89
all 1625
imp 1626 89
imp 1627 424
all 1628
all 1629
* 1530 5
s 1631
= 1127 1632
imp 1633 89
all 1634
imp 1635 89
* 1 1632
+ 1637 247
= 17 1638
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
imp 1636 1643
imp 1644 89
imp 1645 89
imp 1630 1646
imp 1647 89
imp 1648 89
imp 385 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 246 1403
imp 1658 89
all 1659
imp 1660 89
+ 1408 127
= 17 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1669 89
imp 1400 1670
imp 1671 89
imp 1672 89
imp 385 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1681 1458
imp 1682 89
imp 1683 89
imp 1657 1684
imp 1685 89
imp 1686 89
imp 1623 1687
imp 1688 89
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
all 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1621 1701
imp 1702 89
imp 1617 1703
imp 1704 89
= 1127 245
imp 1706 89
all 1707
imp 1708 89
imp 1709 191
= 246 247
imp 1711 89
all 1712
imp 1713 89
+ 1103 112
= 1715 846
= 246 1504
imp 1717 89
all 1718
imp 1719 89
+ 1509 127
= 17 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1720 1726
imp 1727 89
imp 1728 89
imp 1501 1729
imp 1730 89
imp 1731 89
imp 385 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 1353
imp 1741 89
imp 1742 89
imp 1657 1743
imp 1744 89
imp 1745 89
imp 1716 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1714 1760
imp 1761 89
imp 1710 1762
imp 1763 89
s 248
+ 1765 1
= 1766 245
imp 1767 89
all 1768
imp 1769 89
imp 1770 216
= 1715 1303
= 169 1129
imp 1773 89
all 1774
imp 1775 89
imp 1776 424
all 1777
all 1778
s 1530
* 1780 5
s 1781
= 1127 1782
imp 1783 89
all 1784
imp 1785 89
* 1 1782
+ 1787 247
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1786 1793
imp 1794 89
imp 1795 89
imp 1779 1796
imp 1797 89
imp 1798 89
imp 385 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
+ 247 127
* 59 1808
= 1809 17
imp 1810 89
imp 1227 1811
imp 1812 89
imp 1813 89
imp 1740 1814
imp 1815 89
imp 1816 89
imp 1807 1817
imp 1818 89
imp 1819 89
imp 1772 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 252 1834
imp 1835 89
imp 1771 1836
imp 1837 89
imp 1764 1838
imp 1705 1839
imp 1612 1840
all 1841
all 1842
all 1843
all 1844
all 1845
imp 1386 191
imp 1452 1353
imp 1848 89
imp 1849 89
imp 1428 1850
imp 1851 89
imp 1852 89
imp 1393 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1391 1867
imp 1868 89
imp 1847 1869
imp 1870 89
imp 1871 104
imp 1482 1872
all 1873
all 1874
all 1875
all 1876
= 51 0
imp 180 1878
+ 127 112
= 1880 127
= 169 879
imp 1882 89
all 1883
imp 1884 89
imp 1885 424
all 1886
all 1887
* 1103 5
s 1889
= 1127 1890
imp 1891 89
all 1892
imp 1893 89
* 1 1890
+ 1895 247
= 17 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1894 1901
imp 1902 89
imp 1903 89
imp 1888 1904
imp 1905 89
imp 1906 89
imp 385 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 246 1890
imp 1916 89
all 1917
imp 1918 89
+ 1895 127
= 17 1920
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1888 1928
imp 1929 89
imp 1930 89
imp 385 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
* 59 51
= 1940 17
imp 1941 89
imp 1227 1942
imp 1943 89
imp 1944 89
imp 1939 1945
imp 1946 89
imp 1947 89
imp 1915 1948
imp 1949 89
imp 1950 89
imp 1881 1951
imp 1952 89
imp 1953 89
all 1954
imp 1955 89
imp 1956 89
all 1957
imp 1958 89
imp 1959 89
all 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 92 1965
imp 1966 89
imp 1879 1967
imp 1968 89
all 1969
= 0 0
imp 186 1971
= 1880 247
= 1127 1305
imp 1974 89
all 1975
imp 1976 89
+ 1310 247
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
imp 1985 89
imp 1302 1986
imp 1987 89
imp 1988 89
imp 385 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
* 59 0
= 1998 17
imp 1999 89
imp 1227 2000
imp 2001 89
imp 2002 89
imp 1939 2003
imp 2004 89
imp 2005 89
imp 1997 2006
imp 2007 89
imp 2008 89
imp 1973 2009
imp 2010 89
imp 2011 89
all 2012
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
imp 204 2023
imp 2024 89
imp 1972 2025
imp 2026 89
imp 186 2027
all 2028
all 2029
= 246 268
imp 2031 89
all 2032
imp 2033 89
imp 2034 191
= 269 127
imp 2036 89
all 2037
imp 2038 89
= 1493 701
imp 1428 1568
imp 2041 89
imp 2042 89
imp 2040 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 2054 89
all 2055
imp 2056 89
imp 2039 2057
imp 2058 89
imp 2035 2059
imp 2060 89
imp 1487 216
imp 1565 1814
imp 2063 89
imp 2064 89
imp 1529 2065
imp 2066 89
imp 2067 89
imp 1494 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
all 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1492 2082
imp 2083 89
imp 2062 2084
imp 2085 89
imp 2061 2086
imp 1482 2087
all 2088
all 2089
all 2090
all 2091
imp 1616 303
* 59 694
= 2094 17
imp 2095 89
imp 1227 2096
imp 2097 89
imp 2098 89
imp 1681 2099
imp 2100 89
imp 2101 89
imp 1657 2102
imp 2103 89
imp 2104 89
imp 1623 2105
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
imp 2116 89
all 2117
imp 2118 89
imp 1621 2119
imp 2120 89
imp 2093 2121
imp 2122 89
imp 1709 304
imp 1740 1458
imp 2125 89
imp 2126 89
imp 1657 2127
imp 2128 89
imp 2129 89
imp 1716 2130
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
imp 2141 89
all 2142
imp 2143 89
imp 1714 2144
imp 2145 89
imp 2124 2146
imp 2147 89
imp 1621 1388
+ 247 1
= 2150 127
imp 2151 89
all 2152
imp 2153 89
imp 2154 191
imp 2155 89
imp 2149 2156
imp 2157 89
* 5 268
= 2159 70
imp 2158 2160
imp 2148 2161
imp 2123 2162
all 2163
all 2164
all 2165
all 2166
all 2167
= 7 0
imp 2169 89
all 2170
imp 2171 89
imp 2172 1878
+ 0 112
= 2174 127
= 246 372
imp 2176 89
all 2177
imp 2178 89
+ 377 127
= 17 2180
imp 2181 89
all 2182
imp 2183 89
imp 2184 89
imp 2179 2185
imp 2186 89
imp 2187 89
imp 427 2188
imp 2189 89
imp 2190 89
imp 385 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 89
all 2197
imp 2198 89
imp 2199 1945
imp 2200 89
imp 2201 89
imp 1915 2202
imp 2203 89
imp 2204 89
imp 2175 2205
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
all 2214
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 97 2219
imp 2220 89
imp 2173 2221
imp 2222 89
all 2223
= 7 51
imp 2225 89
all 2226
imp 2227 89
imp 2228 191
+ 51 112
= 2230 127
= 169 51
imp 2232 89
all 2233
imp 2234 89
imp 2235 424
all 2236
all 2237
* 369 5
s 2239
= 246 2240
imp 2241 89
all 2242
imp 2243 89
* 1 2240
+ 2245 127
= 17 2246
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
imp 2244 2251
imp 2252 89
imp 2253 89
imp 2238 2254
imp 2255 89
imp 2256 89
imp 385 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 2262 89
all 2263
imp 2264 89
imp 2265 1353
imp 2266 89
imp 2267 89
imp 1915 2268
imp 2269 89
imp 2270 89
imp 2231 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 235 2285
imp 2286 89
imp 2229 2287
imp 2288 89
all 2289
= 369 0
imp 2291 191
= 231 369
imp 2293 89
all 2294
imp 2295 89
= 7 369
imp 2297 89
all 2298
imp 2299 89
+ 2239 1
= 2301 146
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2296 2308
imp 2309 89
imp 2292 2310
imp 2311 89
imp 2291 303
* 369 112
+ 2314 1
= 2315 146
imp 2316 89
imp 2300 2317
imp 2318 89
imp 2319 89
all 2320
imp 2321 89
imp 2296 2322
imp 2323 89
imp 2313 2324
imp 2325 89
= 112 0
imp 2291 2327
* 369 127
+ 2329 1
* 247 112
= 2330 2331
imp 2332 89
imp 2300 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2296 2338
imp 2339 89
imp 2328 2340
imp 2341 89
= 2301 2331
imp 2343 89
imp 2300 2344
imp 2345 89
imp 2346 89
all 2347
imp 2348 89
imp 2296 2349
imp 2350 89
imp 2292 2351
imp 2352 89
= 112 1
imp 2353 2354
imp 2342 2355
imp 2291 304
* 369 17
+ 2358 1
* 694 127
= 2359 2360
imp 2361 89
imp 2300 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2296 2367
imp 2368 89
imp 2357 2369
imp 2370 89
= 2301 2360
imp 2372 89
imp 2300 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2296 2378
imp 2379 89
imp 2292 2380
imp 2381 89
imp 2382 104
imp 2371 2383
all 2384
* 701 247
= 315 2386
imp 2387 89
imp 313 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 309 2393
imp 2394 89
imp 305 2395
imp 2396 89
= 328 2386
imp 2398 89
imp 313 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 309 2404
imp 2405 89
imp 327 2406
imp 2407 89
imp 2408 104
imp 2397 2409
all 2410
all 2411
hyp
spec 344 148 2413
spec 2412 369 2414
spec 2385 17 2415
spec 2356 1 2416
+ 2358 0
= 2418 148
imp 2419 89
imp 2296 2420
imp 2421 89
imp 2319 2342
imp 2346 2371
all 2424
= 350 2360
imp 2426 89
imp 349 2427
imp 2428 89
imp 2429 2397
all 2430
all 2431
spec 358 148 2413
spec 2432 369 2433
spec 2425 17 2434
spec 2423 0 2435
spec 363 51 2413
mp 2296 2413 2437
+ 2314 0
= 2439 1
= 2314 1
* 17 369
+ 51 5
= 2443 112
imp 554 2444
= 128 51
imp 2446 89
all 2447
imp 2448 89
imp 2449 304
imp 2450 89
imp 2445 2451
imp 2452 89
= 246 369
imp 2454 89
all 2455
imp 2456 89
imp 2457 303
= 370 127
imp 2459 89
all 2460
imp 2461 89
+ 369 112
= 2463 701
= 169 369
imp 2465 89
all 2466
imp 2467 89
imp 2468 424
all 2469
all 2470
s 369
* 2472 5
s 2473
= 246 2474
imp 2475 89
all 2476
imp 2477 89
* 1 2474
+ 2479 127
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
imp 385 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
all 2497
imp 2498 89
imp 2499 2099
imp 2500 89
imp 2501 89
imp 1428 2502
imp 2503 89
imp 2504 89
imp 2464 2505
imp 2506 89
imp 2507 89
all 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 2516 89
all 2517
imp 2518 89
imp 2462 2519
imp 2520 89
imp 2458 2521
imp 2522 89
= 246 51
imp 2524 89
all 2525
imp 2526 89
imp 2527 2327
= 2230 701
* 59 701
= 2530 17
imp 2531 89
imp 1227 2532
imp 2533 89
imp 2534 89
imp 2265 2535
imp 2536 89
imp 2537 89
imp 1428 2538
imp 2539 89
imp 2540 89
imp 2529 2541
imp 2542 89
imp 2543 89
all 2544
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
imp 554 2555
imp 2556 89
imp 2528 2557
imp 2558 89
= 1127 51
imp 2560 89
all 2561
imp 2562 89
imp 2563 1109
= 231 247
imp 2565 89
all 2566
imp 2567 89
= 2230 846
imp 2265 1233
imp 2570 89
imp 2571 89
imp 1657 2572
imp 2573 89
imp 2574 89
imp 2569 2575
imp 2576 89
imp 2577 89
all 2578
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
imp 2568 2589
imp 2590 89
imp 2564 2591
imp 2592 89
= 1127 369
imp 2594 89
all 2595
imp 2596 89
imp 2597 2327
= 370 247
imp 2599 89
all 2600
imp 2601 89
= 2463 846
imp 2499 2535
imp 2604 89
imp 2605 89
imp 1657 2606
imp 2607 89
imp 2608 89
imp 2603 2609
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2602 2623
imp 2624 89
imp 2598 2625
imp 2626 89
imp 2568 551
= 2150 51
imp 2629 89
all 2630
imp 2631 89
imp 2632 191
imp 2633 89
imp 2628 2634
imp 2635 89
* 112 369
* 127 1
= 2637 2638
imp 2636 2639
imp 2627 2640
imp 2593 2641
+ 929 1
= 2643 51
imp 2644 89
all 2645
imp 2646 89
= 247 0
imp 2647 2648
= 231 694
imp 2650 89
all 2651
imp 2652 89
= 2230 879
= 1127 1168
imp 2655 89
all 2656
imp 2657 89
+ 1173 247
= 17 2659
imp 2660 89
all 2661
imp 2662 89
imp 2663 89
imp 2658 2664
imp 2665 89
imp 2666 89
imp 1164 2667
imp 2668 89
imp 2669 89
imp 385 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
* 59 879
= 2679 17
imp 2680 89
imp 1227 2681
imp 2682 89
imp 2683 89
imp 2265 2684
imp 2685 89
imp 2686 89
imp 2678 2687
imp 2688 89
imp 2689 89
imp 2654 2690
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
imp 2653 2704
imp 2705 89
imp 2649 2706
imp 2707 89
= 2643 369
imp 2709 89
all 2710
imp 2711 89
imp 2712 304
= 370 694
imp 2714 89
all 2715
imp 2716 89
= 2463 879
imp 2499 1458
imp 2719 89
imp 2720 89
imp 2678 2721
imp 2722 89
imp 2723 89
imp 2718 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 89
all 2733
imp 2734 89
imp 2735 89
all 2736
imp 2737 89
imp 2717 2738
imp 2739 89
imp 2713 2740
imp 2741 89
imp 2653 2565
= 1111 51
imp 2744 89
all 2745
imp 2746 89
imp 2747 191
imp 2748 89
imp 2743 2749
imp 2750 89
* 5 369
* 247 1
= 2752 2753
imp 2751 2754
imp 2742 2755
imp 2708 2756
all 2757
= 1104 51
imp 2759 89
all 2760
imp 2761 89
imp 2762 303
= 231 701
imp 2764 89
all 2765
imp 2766 89
= 2230 1117
imp 2265 2099
imp 2769 89
imp 2770 89
imp 1156 2771
imp 2772 89
imp 2773 89
imp 2768 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2767 2788
imp 2789 89
imp 2763 2790
imp 2791 89
= 1104 369
imp 2793 89
all 2794
imp 2795 89
imp 2796 304
= 370 701
imp 2798 89
all 2799
imp 2800 89
= 2463 1117
imp 1156 2721
imp 2803 89
imp 2804 89
imp 2802 2805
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
imp 2801 2819
imp 2820 89
imp 2797 2821
imp 2822 89
imp 2767 2650
+ 701 1
= 2825 51
imp 2826 89
all 2827
imp 2828 89
imp 2829 191
imp 2830 89
imp 2824 2831
imp 2832 89
= 2752 70
imp 2833 2834
imp 2823 2835
imp 2792 2836
all 2837
all 2838
+ 1303 1
= 2840 127
imp 2841 89
all 2842
imp 2843 89
imp 2844 303
= 128 846
imp 2846 89
all 2847
imp 2848 89
= 1622 1260
v n16
= 169 2851
imp 2852 89
all 2853
imp 2854 89
imp 2855 424
all 2856
all 2857
s 1157
* 2859 5
s 2860
= 1127 2861
imp 2862 89
all 2863
imp 2864 89
* 1 2861
+ 2866 247
= 17 2867
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
imp 2865 2872
imp 2873 89
imp 2874 89
imp 2858 2875
imp 2876 89
imp 2877 89
imp 385 2878
imp 2879 89
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 2102
imp 2887 89
imp 2888 89
imp 2850 2889
imp 2890 89
imp 2891 89
all 2892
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
imp 2849 2903
imp 2904 89
imp 2845 2905
imp 2906 89
= 2840 245
imp 2908 89
all 2909
imp 2910 89
imp 2911 304
= 246 846
imp 2913 89
all 2914
imp 2915 89
= 1715 1260
imp 2886 2127
imp 2918 89
imp 2919 89
imp 2917 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
all 2932
imp 2933 89
imp 2916 2934
imp 2935 89
imp 2912 2936
imp 2937 89
= 113 701
imp 2849 2939
+ 846 1
= 2941 127
imp 2942 89
all 2943
imp 2944 89
imp 2945 191
imp 2946 89
imp 2940 2947
imp 2948 89
imp 2949 2160
imp 2938 2950
imp 2907 2951
all 2952
all 2953
all 2954
spec 2167 112 2413
spec 2955 51 2956
spec 2839 112 2957
spec 2758 17 2958
spec 2642 5 2959
spec 2289 112 2413
mp 2559 2960 2961
mp 2523 2962 2413
mp 2453 2963 2413
+ 17 17
= 1 2637
= 2637 1
+ 51 51
* 17 2968
* 112 2968
= 2970 1
* 17 51
+ 2972 2972
* 112 51
+ 2974 2974
= 2975 1
+ 17 2972
+ 112 2974
= 2978 113
spec 53 17 2413
refl 2977
law 2981
subst 2979 2972 17 2980 2982
+ 1 2974
= 2975 2984
refl 2973
law 2986
subst 2985 2972 17 2980 2987
subst 2976 2977 2965 2983 2988
* 112 231
+ 2974 452
= 2990 2991
* 127 8
+ 284 2638
= 2993 2994
all 2995
spec 74 17 2413
spec 2996 51 2997
spec 2992 51 2998
subst 2971 2973 2965 2989 2999
= 2637 452
= 1 2968
= 2968 1
+ 51 0
s 3004
= 3005 193
add0 51
law 3007
refl 3005
law 3009
subst 3006 3004 51 3008 3010
addS 51 0
law 3012
subst 3003 3005 369 3011 3013
refl 2968
law 3015
subst 3002 2968 369 3014 3016
refl 2442
law 3018
subst 3001 369 2968 3017 3019
subst 2967 2969 2965 3000 3020
subst 2966 2442 2965 3021 3019
* 2968 17
* 2968 112
= 3024 1
* 51 17
+ 3026 3026
* 51 112
+ 3028 3028
= 3029 1
+ 17 3026
+ 112 3028
= 3032 113
spec 56 17 2413
refl 3031
law 3035
subst 3033 3026 17 3034 3036
+ 1 3028
= 3029 3038
refl 3027
law 3040
subst 3039 3026 17 3034 3041
subst 3030 3031 2965 3037 3042
* 2968 1
+ 55 55
= 3044 3045
* 2443 1
+ 55 59
= 3047 3048
all 3049
spec 80 51 2413
spec 3050 51 3051
spec 3046 17 3052
subst 3025 3027 2965 3043 3053
* 1 112
= 2314 3055
refl 2358
law 3057
subst 3056 369 2968 3017 3058
subst 2441 3023 2965 3054 3059
subst 2441 2965 2442 3022 3060
subst 2441 2442 148 2964 3061
= 1 2314
subst 3063 2358 2965 3060 3058
+ 2965 0
add0 2965
law 3066
+ 1 0
= 2439 3068
refl 2418
law 3070
subst 3069 2358 2965 3060 3071
subst 2440 3065 2965 3067 3072
subst 2440 2965 2358 3064 3073
subst 2440 2358 148 3062 3074
mp 2419 2438 3075
intro 3076
mp 2422 2436 3077
mp 2326 2417 3078
mp 2312 3079 2413
intro 3080
intro 3081
intro 3082
gen 3083
gen 3084
gen 3085
gen 3086
intro 3087
s 6
+ 3089 1
= 3090 51
imp 3091 89
all 3092
imp 3093 89
= 193 0
imp 3094 3095
= 2230 245
= 169 1268
imp 3098 89
all 3099
imp 3100 89
imp 3101 424
all 3102
all 3103
s 1103
* 3105 5
s 3106
= 1127 3107
imp 3108 89
all 3109
imp 3110 89
* 1 3107
+ 3112 247
= 17 3113
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 3111 3118
imp 3119 89
imp 3120 89
imp 3104 3121
imp 3122 89
imp 3123 89
imp 385 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
* 59 245
= 3133 17
imp 3134 89
imp 1227 3135
imp 3136 89
imp 3137 89
imp 2265 3138
imp 3139 89
imp 3140 89
imp 3132 3141
imp 3142 89
imp 3143 89
imp 3097 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 363 3158
imp 3159 89
imp 3096 3160
imp 3161 89
imp 2289 3162
all 3163
= 231 51
imp 3165 89
all 3166
imp 3167 89
imp 3168 1971
= 231 0
imp 3170 89
all 3171
imp 3172 89
= 2230 0
= 1127 372
imp 3175 89
all 3176
imp 3177 89
+ 377 247
= 17 3179
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
imp 3178 3184
imp 3185 89
imp 3186 89
imp 427 3187
imp 3188 89
imp 3189 89
imp 385 3190
imp 3191 89
imp 3192 89
all 3193
imp 3194 89
imp 3195 89
all 3196
imp 3197 89
imp 2265 2003
imp 3199 89
imp 3200 89
imp 3198 3201
imp 3202 89
imp 3203 89
imp 3174 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
imp 3173 3218
imp 3219 89
imp 3169 3220
imp 3221 89
ind 2289
imp 235 1971
imp 216 89
all 3225
imp 3226 89
= 1880 0
imp 3198 2006
imp 3229 89
imp 3230 89
imp 3228 3231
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
imp 3227 3245
imp 3246 89
imp 3224 3247
imp 3248 89
imp 235 3249
spec 2029 0 2413
spec 3250 51 3251
spec 92 51 2413
mp 3168 3252 3253
mp 3222 3223 3254
+ 408 1
= 3256 51
imp 3257 89
all 3258
imp 3259 89
imp 3260 191
= 231 168
imp 3262 89
all 3263
imp 3264 89
= 2230 248
= 169 1401
imp 3267 89
all 3268
imp 3269 89
imp 3270 424
all 3271
all 3272
s 1303
* 3274 5
s 3275
= 1127 3276
imp 3277 89
all 3278
imp 3279 89
* 1 3276
+ 3281 247
= 17 3282
imp 3283 89
all 3284
imp 3285 89
imp 3286 89
imp 3280 3287
imp 3288 89
imp 3289 89
imp 3273 3290
imp 3291 89
imp 3292 89
imp 385 3293
imp 3294 89
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
all 3299
imp 3300 89
imp 3301 2268
imp 3302 89
imp 3303 89
imp 3266 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
imp 3315 89
all 3316
imp 3317 89
imp 3265 3318
imp 3319 89
imp 3261 3320
imp 3321 89
= 1 6
= 6 1
+ 1 51
spec 15 1 2413
spec 14 51 3326
+ 5 51
= 1 3328
= 3328 1
s 3068
+ 5 0
s 3332
= 3333 193
add0 1
law 3335
refl 3331
law 3337
subst 3334 3068 1 3336 3338
addS 1 0
law 3340
subst 3330 3331 193 3339 3341
refl 3325
law 3343
subst 3329 3325 193 3342 3344
subst 3324 3325 231 3327 3345
refl 193
law 3347
subst 3323 193 231 3346 3348
imp 389 1878
= 2 17
imp 3351 89
all 3352
imp 3353 89
= 2174 247
imp 1997 2202
imp 3356 89
imp 3357 89
imp 3355 3358
imp 3359 89
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 3369 89
all 3370
imp 3371 89
imp 3354 3372
imp 3373 89
imp 3350 3374
imp 3375 89
imp 2235 191
= 2230 247
imp 1997 2268
imp 3379 89
imp 3380 89
imp 3378 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 443 3395
imp 3396 89
imp 3377 3397
imp 3398 89
imp 3260 3170
+ 51 127
* 59 3401
= 3402 17
imp 3403 89
imp 1227 3404
imp 3405 89
imp 3406 89
imp 2265 3407
imp 3408 89
imp 3409 89
imp 3301 3410
imp 3411 89
imp 3412 89
imp 3266 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
imp 3418 89
all 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3265 3427
imp 3428 89
imp 3400 3429
imp 3430 89
imp 3399 3431
imp 3376 3432
= 269 0
imp 3434 89
all 3435
imp 3436 89
imp 3437 304
= 2 112
imp 3439 89
all 3440
imp 3441 89
= 2174 694
imp 2199 1458
imp 3444 89
imp 3445 89
imp 1295 3446
imp 3447 89
imp 3448 89
imp 3443 3449
imp 3450 89
imp 3451 89
all 3452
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
imp 3442 3463
imp 3464 89
imp 3438 3465
imp 3466 89
= 269 51
imp 3468 89
all 3469
imp 3470 89
imp 3471 191
= 2230 694
imp 1295 2268
imp 3474 89
imp 3475 89
imp 3473 3476
imp 3477 89
imp 3478 89
all 3479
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
imp 309 3490
imp 3491 89
imp 3472 3492
imp 3493 89
s 268
+ 3495 1
= 3496 51
imp 3497 89
all 3498
imp 3499 89
imp 3500 216
= 231 268
imp 3502 89
all 3503
imp 3504 89
= 2230 929
= 1127 1540
imp 3507 89
all 3508
imp 3509 89
+ 1545 247
= 17 3511
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
imp 3510 3516
imp 3517 89
imp 3518 89
imp 1537 3519
imp 3520 89
imp 3521 89
imp 385 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 2265 1814
imp 3531 89
imp 3532 89
imp 3530 3533
imp 3534 89
imp 3535 89
imp 3506 3536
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
imp 3547 89
all 3548
imp 3549 89
imp 3505 3550
imp 3551 89
imp 3501 3552
imp 3553 89
imp 3494 3554
imp 3467 3555
all 3556
spec 2091 1 2413
spec 2090 0 3558
spec 3557 51 3559
spec 3433 1 3560
spec 2223 1 2413
mp 2223 3561 3562
mp 2289 3563 2413
subst 3322 231 193 3349 3564
intro 3565
gen 3566
mp 3164 3255 3567
mp 2290 3088 3568
intro 3569
spec 973 1 2413
* 55 51
= 3572 1
+ 0 5
= 3574 5
+ 0 17
= 3576 17
= 3572 5
imp 3437 1878
imp 1295 2202
imp 3580 89
imp 3581 89
imp 3443 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3442 3596
imp 3597 89
imp 3579 3598
imp 3599 89
imp 3578 3600
imp 1059 3601
imp 439 3602
imp 1097 3603
imp 3577 3604
= 2174 112
= 1127 1202
imp 3607 89
all 3608
imp 3609 89
+ 1207 247
= 17 3611
imp 3612 89
all 3613
imp 3614 89
imp 3615 89
imp 3610 3616
imp 3617 89
imp 3618 89
imp 1200 3619
imp 3620 89
imp 3621 89
imp 385 3622
imp 3623 89
imp 3624 89
all 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
= 246 0
imp 3631 89
all 3632
imp 3633 89
imp 3634 1878
= 2 127
imp 3636 89
all 3637
imp 3638 89
= 2174 701
imp 1428 2202
imp 3641 89
imp 3642 89
imp 3640 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3639 3657
imp 3658 89
imp 3635 3659
imp 3660 89
imp 1941 3661
imp 1227 3662
imp 2199 3663
imp 3630 3664
imp 3606 3665
all 3666
+ 0 127
= 3668 127
= 269 1890
imp 3670 89
all 3671
imp 3672 89
+ 1895 112
= 17 3674
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
imp 3673 3679
imp 3680 89
imp 3681 89
imp 1888 3682
imp 3683 89
imp 3684 89
imp 385 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
= 1127 0
imp 3694 89
all 3695
imp 3696 89
imp 3697 1878
= 2 247
imp 3699 89
all 3700
imp 3701 89
= 2174 846
imp 1657 2202
imp 3704 89
imp 3705 89
imp 3703 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
all 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3702 3720
imp 3721 89
imp 3698 3722
imp 3723 89
imp 1941 3724
imp 3693 3725
imp 2199 3726
imp 1915 3727
imp 3669 3728
all 3729
all 3730
= 2643 0
imp 3732 89
all 3733
imp 3734 89
imp 3735 1878
= 2 694
imp 3737 89
all 3738
imp 3739 89
= 2174 879
imp 2678 2202
imp 3742 89
imp 3743 89
imp 3741 3744
imp 3745 89
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 3755 89
all 3756
imp 3757 89
imp 3740 3758
imp 3759 89
imp 3736 3760
imp 3761 89
imp 1941 3762
imp 1227 3763
imp 2199 3764
imp 1997 3765
imp 3355 3766
all 3767
all 3768
all 3769
= 1104 0
imp 3771 89
all 3772
imp 3773 89
imp 3774 1109
= 2 701
imp 3776 89
all 3777
imp 3778 89
= 2174 1117
imp 2199 1233
imp 3781 89
imp 3782 89
imp 1156 3783
imp 3784 89
imp 3785 89
imp 3780 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3779 3800
imp 3801 89
imp 3775 3802
imp 3803 89
imp 1332 3804
imp 1227 3805
imp 2199 3806
imp 1295 3807
imp 3443 3808
all 3809
all 3810
all 3811
all 3812
= 1258 701
= 2840 694
imp 3815 89
all 3816
imp 3817 89
imp 3818 1109
= 1111 846
imp 3820 89
all 3821
imp 3822 89
= 1116 1260
imp 2886 1236
imp 3825 89
imp 3826 89
imp 3824 3827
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
imp 3838 89
all 3839
imp 3840 89
imp 3823 3841
imp 3842 89
imp 3819 3843
imp 3844 89
imp 1332 3845
imp 1227 3846
imp 1330 3847
imp 1428 3848
imp 3814 3849
all 3850
all 3851
all 3852
all 3853
all 3854
spec 1609 5 2413
spec 3855 0 3856
spec 3813 51 3857
spec 3770 5 3858
spec 3731 1 3859
spec 3667 51 3860
spec 3605 1 3861
spec 3 5 2413
mp 3575 3862 3863
mp 928 3864 2413
mp 439 3865 2413
mp 928 3866 2413
* 371 51
= 3868 1
spec 53 1 2413
= 3868 52
spec 56 1 2413
refl 3572
law 3873
subst 3871 55 1 3872 3874
subst 3869 52 1 3870 3875
mp 3573 3867 3876
mp 3376 2413 3877
intro 3878
gen 3879
mp 972 3571 3880
intro 3881
dne 3882
gen 3883
mp 2224 3570 3884
intro 3885
imp 1616 89
* 17 268
+ 2159 3888
+ 70 3888
= 3889 3890
* 17 245
+ 3892 1
= 3893 328
= 3892 148
imp 3894 3895
* 112 248
+ 3897 1
= 3898 8
= 3897 5
imp 3899 3900
all 3901
spec 40 2159 2413
spec 3902 70 3903
spec 3896 3888 3904
* 112 245
+ 3892 3906
= 3907 1
* 18 268
+ 112 17
* 3910 245
= 3911 1
* 245 17
* 193 112
+ 148 3906
= 3914 3915
= 1 247
+ 127 5
= 1 3918
mp 2149 2413 2413
intro 3920
intro 3921
mp 2157 2413 3922
intro 3923
dne 3924
= 2643 5
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
= 8 694
imp 3931 89
all 3932
imp 3933 89
imp 3930 3934
spec 367 127 2413
spec 3935 112 3936
mp 3887 3937 2413
mp 1621 3925 3938
refl 113
law 3940
subst 3919 113 127 3939 3941
refl 127
law 3943
subst 3917 127 113 3942 3944
s 3918
* 3946 112
= 3947 1
* 1 17
* 17 112
+ 17 3950
+ 3949 3951
= 1 3915
= 3915 1
+ 3949 3888
* 5 112
+ 3956 3906
+ 3956 1
= 3957 3958
= 3906 1
* 17 2230
* 112 3401
= 3962 1
+ 2972 3950
* 112 127
+ 2974 3965
+ 1 3965
= 3966 3967
refl 3964
law 3969
subst 3968 2972 17 2980 3970
spec 2992 112 2998
subst 3963 3964 3951 3971 3972
= 3906 452
= 245 1
+ 112 51
+ 1 127
= 128 3977
spec 15 112 2413
spec 3978 51 3979
+ 127 51
= 1 3981
= 3981 1
+ 112 0
s 3984
+ 127 0
s 3986
= 3987 193
add0 112
law 3989
refl 3985
law 3991
subst 3988 3984 112 3990 3992
addS 112 0
law 3994
subst 3983 3985 268 3993 3995
refl 3976
law 3997
subst 3982 3976 268 3996 3998
subst 3975 3976 2230 3980 3999
refl 3888
law 4001
subst 3974 268 2230 4000 4002
subst 3960 3961 3951 3973 4003
refl 3955
law 4005
subst 3959 3888 3951 4004 4006
+ 1 3906
= 3915 4008
= 452 3055
spec 66 17 2413
spec 4010 1 4011
refl 3890
law 4013
subst 4009 70 3949 4012 4014
subst 3954 3955 3952 4007 4015
subst 3953 3890 3952 4016 4014
+ 1 112
+ 51 4018
* 4019 17
+ 5 127
+ 51 4021
* 4022 112
= 4023 1
+ 3949 3950
+ 17 4025
+ 112 3958
+ 3956 113
= 4027 4028
+ 127 8
+ 5 128
= 4030 4031
all 4032
spec 34 17 2413
spec 4033 3949 4034
spec 4029 3950 4035
* 4018 17
+ 3026 4037
* 4021 112
+ 3028 4039
= 4040 1
+ 17 4037
+ 112 4039
= 4043 113
= 4039 1
+ 3949 314
+ 3956 274
= 4047 3958
* 1 127
= 2638 4049
spec 66 112 2413
spec 4050 17 4051
refl 4046
law 4053
subst 4048 314 3950 4052 4054
* 4021 1
+ 59 2638
= 4056 4057
spec 80 1 2413
spec 79 112 4059
spec 4058 17 4060
subst 4045 4046 4025 4055 4061
refl 4042
law 4063
subst 4044 4037 4025 4062 4064
+ 1 4039
= 4040 4066
refl 4038
law 4068
subst 4067 3026 17 3034 4069
subst 4041 4042 4026 4065 4070
* 4022 1
+ 55 4056
= 4072 4073
spec 3050 4018 3051
spec 4074 17 4075
subst 4024 4038 4026 4071 4076
subst 4024 4026 3952 4036 4077
= 3947 3055
s 113
= 3946 1
+ 4018 51
+ 4021 51
= 4083 1
+ 1 2230
+ 5 231
+ 51 8
= 4086 4087
spec 34 1 2413
spec 33 51 4089
spec 4088 112 4090
+ 1 3976
+ 5 3981
= 4093 8
refl 4092
law 4095
subst 4094 3976 2230 3980 4096
+ 4021 1
= 4098 4031
spec 23 1 2413
spec 22 112 4100
spec 4099 51 4101
subst 4084 4092 4085 4097 4102
subst 4084 4085 4019 4091 4103
s 4018
= 1 4083
+ 4018 0
s 4107
+ 4021 0
s 4109
= 4110 193
add0 4018
law 4112
refl 4108
law 4114
subst 4111 4107 4018 4113 4115
addS 4018 0
law 4117
subst 4084 4108 4105 4116 4118
refl 4082
law 4120
subst 4106 4082 4105 4119 4121
= 3946 193
spec 3978 1 3979
refl 4080
law 4125
subst 4123 113 4018 4124 4126
subst 4081 4105 4082 4122 4127
subst 4081 4082 4019 4104 4128
* 4080 17
refl 4130
law 4131
subst 4079 4080 4019 4129 4132
subst 3948 4020 3952 4078 4133
subst 3948 3952 3890 4017 4134
subst 3916 113 127 3945 4135
* 248 112
= 1 4137
= 18 0
imp 1770 4139
+ 694 247
* 59 4141
= 4142 17
imp 4143 89
imp 1227 4144
imp 4145 89
imp 4146 89
imp 1740 4147
imp 4148 89
imp 4149 89
imp 1807 4150
imp 4151 89
imp 4152 89
imp 1772 4153
imp 4154 89
imp 4155 89
all 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 252 4167
imp 4168 89
imp 4140 4169
imp 4170 89
= 2643 247
imp 4172 89
all 4173
imp 4174 89
imp 4175 2327
= 2150 694
imp 4177 89
all 4178
imp 4179 89
+ 846 112
= 4181 879
= 246 1632
imp 4183 89
all 4184
imp 4185 89
+ 1637 127
= 17 4187
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
imp 4186 4192
imp 4193 89
imp 4194 89
imp 1630 4195
imp 4196 89
imp 4197 89
imp 385 4198
imp 4199 89
imp 4200 89
all 4201
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 2535
imp 4207 89
imp 4208 89
imp 2678 4209
imp 4210 89
imp 4211 89
imp 4182 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4180 4226
imp 4227 89
imp 4176 4228
imp 4229 89
s 929
+ 4231 1
= 4232 248
imp 4233 89
all 4234
imp 4235 89
imp 4236 191
= 1127 929
imp 4238 89
all 4239
imp 4240 89
+ 1303 112
= 4242 1268
= 169 2859
imp 4244 89
all 4245
imp 4246 89
imp 4247 424
all 4248
all 4249
s 1166
* 4251 5
s 4252
= 1127 4253
imp 4254 89
all 4255
imp 4256 89
* 1 4253
+ 4258 247
= 17 4259
imp 4260 89
all 4261
imp 4262 89
imp 4263 89
imp 4257 4264
imp 4265 89
imp 4266 89
imp 4250 4267
imp 4268 89
imp 4269 89
imp 385 4270
imp 4271 89
imp 4272 89
all 4273
imp 4274 89
imp 4275 89
all 4276
imp 4277 89
= 246 1782
imp 4279 89
all 4280
imp 4281 89
+ 1787 127
= 17 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
imp 4282 4288
imp 4289 89
imp 4290 89
imp 1779 4291
imp 4292 89
imp 4293 89
imp 385 4294
imp 4295 89
imp 4296 89
all 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 1353
imp 4303 89
imp 4304 89
imp 4278 4305
imp 4306 89
imp 4307 89
imp 4243 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 89
all 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
imp 4241 4322
imp 4323 89
imp 4237 4324
imp 4325 89
* 1 245
= 4137 4327
imp 4326 4328
imp 4230 4329
imp 1108 304
imp 1193 1458
imp 4332 89
imp 4333 89
imp 1156 4334
imp 4335 89
imp 4336 89
imp 1118 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 1115 4351
imp 4352 89
imp 4331 4353
imp 4354 89
+ 3105 1
= 4356 929
imp 4357 89
all 4358
imp 4359 89
imp 4360 191
= 2643 1103
imp 4362 89
all 4363
imp 4364 89
+ 1268 112
= 4366 1401
s 1119
= 169 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 424
all 4373
all 4374
s 1129
* 4376 5
s 4377
= 1127 4378
imp 4379 89
all 4380
imp 4381 89
* 1 4378
+ 4383 247
= 17 4384
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
imp 4382 4389
imp 4390 89
imp 4391 89
imp 4375 4392
imp 4393 89
imp 4394 89
imp 385 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
= 246 4253
imp 4404 89
all 4405
imp 4406 89
+ 4258 127
= 17 4408
imp 4409 89
all 4410
imp 4411 89
imp 4412 89
imp 4407 4413
imp 4414 89
imp 4415 89
imp 4250 4416
imp 4417 89
imp 4418 89
imp 385 4419
imp 4420 89
imp 4421 89
all 4422
imp 4423 89
imp 4424 89
all 4425
imp 4426 89
imp 4427 1353
imp 4428 89
imp 4429 89
imp 4403 4430
imp 4431 89
imp 4432 89
imp 4367 4433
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
imp 4444 89
all 4445
imp 4446 89
imp 4365 4447
imp 4448 89
imp 4361 4449
imp 4450 89
* 1 248
= 1201 4452
imp 4451 4453
imp 4355 4454
all 4455
= 2840 112
imp 4457 89
all 4458
imp 4459 89
imp 4460 304
= 113 846
imp 4462 89
all 4463
imp 4464 89
= 1392 1260
imp 2886 1461
imp 4467 89
imp 4468 89
imp 4466 4469
imp 4470 89
imp 4471 89
all 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 4465 4483
imp 4484 89
imp 4461 4485
imp 4486 89
+ 3274 1
= 4488 268
imp 4489 89
all 4490
imp 4491 89
imp 4492 191
= 269 1303
imp 4494 89
all 4495
imp 4496 89
= 1493 1530
s 2851
= 169 4499
imp 4500 89
all 4501
imp 4502 89
imp 4503 424
all 4504
all 4505
s 2859
* 4507 5
s 4508
= 1127 4509
imp 4510 89
all 4511
imp 4512 89
* 1 4509
+ 4514 247
= 17 4515
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
imp 4513 4520
imp 4521 89
imp 4522 89
imp 4506 4523
imp 4524 89
imp 4525 89
imp 385 4526
imp 4527 89
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
all 4532
imp 4533 89
imp 4534 1568
imp 4535 89
imp 4536 89
imp 4498 4537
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
imp 4548 89
all 4549
imp 4550 89
imp 4497 4551
imp 4552 89
imp 4493 4553
imp 4554 89
= 1889 1591
imp 4555 4556
imp 4487 4557
all 4558
all 4559
spec 1597 127 2413
spec 4560 112 4561
spec 4456 17 4562
spec 4330 18 4563
mp 2123 4564 2413
= 2643 248
imp 4566 89
all 4567
imp 4568 89
imp 4569 191
= 1127 694
imp 4571 89
all 4572
imp 4573 89
= 4242 879
imp 2678 4305
imp 4576 89
imp 4577 89
imp 4575 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4574 4592
imp 4593 89
imp 4570 4594
imp 4595 89
= 113 0
imp 4236 4597
+ 701 127
* 59 4599
= 4600 17
imp 4601 89
imp 1227 4602
imp 4603 89
imp 4604 89
imp 4302 4605
imp 4606 89
imp 4607 89
imp 4278 4608
imp 4609 89
imp 4610 89
imp 4243 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4241 4625
imp 4626 89
imp 4598 4627
imp 4628 89
imp 4596 4629
imp 4230 4630
= 1104 929
imp 4632 89
all 4633
imp 4634 89
imp 4635 191
= 2643 701
imp 4637 89
all 4638
imp 4639 89
= 4366 1117
imp 1156 4430
imp 4642 89
imp 4643 89
imp 4641 4644
imp 4645 89
imp 4646 89
all 4647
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
imp 4640 4658
imp 4659 89
imp 4636 4660
imp 4661 89
imp 4360 216
imp 4427 1814
imp 4664 89
imp 4665 89
imp 4403 4666
imp 4667 89
imp 4668 89
imp 4367 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
all 4675
imp 4676 89
imp 4677 89
all 4678
imp 4679 89
imp 4680 89
all 4681
imp 4682 89
imp 4365 4683
imp 4684 89
imp 4663 4685
imp 4686 89
imp 4662 4687
imp 4355 4688
all 4689
= 2840 268
imp 4691 89
all 4692
imp 4693 89
imp 4694 191
= 269 846
imp 4696 89
all 4697
imp 4698 89
= 1493 1260
imp 2886 1568
imp 4701 89
imp 4702 89
imp 4700 4703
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
imp 4699 4717
imp 4718 89
imp 4695 4719
imp 4720 89
imp 4492 216
imp 4534 2065
imp 4723 89
imp 4724 89
imp 4498 4725
imp 4726 89
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
all 4731
imp 4732 89
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
all 4737
imp 4738 89
imp 4497 4739
imp 4740 89
imp 4722 4741
imp 4742 89
imp 4721 4743
imp 4487 4744
all 4745
all 4746
spec 2091 127 2413
spec 4747 112 4748
spec 4690 17 4749
spec 4631 5 4750
mp 2123 4751 2413
mp 2148 4752 2413
mp 4171 4565 4753
refl 3913
law 4755
subst 4138 3913 3909 4754 4756
subst 3912 3913 3890 4136 4757
+ 3956 3951
+ 5 4759
= 1 3911
+ 5 17
* 4762 2230
+ 17 112
* 4764 3401
= 4765 1
+ 5 3956
+ 4767 3951
* 17 127
+ 17 4769
+ 4770 1
+ 4769 1
+ 17 4772
= 4771 4773
+ 112 8
= 159 4775
all 4776
spec 23 5 2413
spec 4777 3956 4778
spec 4774 3951 4779
* 5 2230
+ 4781 3961
* 17 3401
+ 4783 3962
= 4784 1
+ 4767 3961
+ 4770 3962
= 4787 4771
refl 4786
law 4789
subst 4788 3961 3951 3973 4790
+ 1 3962
= 4784 4792
= 4783 1
* 5 51
+ 4795 3956
+ 2972 4769
+ 1 4769
= 4797 4798
spec 53 5 2413
refl 4796
law 4801
subst 4799 4795 5 4800 4802
* 17 231
+ 2972 70
= 4804 4805
* 112 8
+ 148 452
= 4807 4808
all 4809
spec 74 5 2413
spec 4810 51 4811
spec 4806 112 4812
subst 4794 4796 4767 4803 4813
refl 4782
law 4815
subst 4793 4781 4767 4814 4816
subst 4785 4786 4768 4791 4817
* 4764 1
+ 70 452
= 4819 4820
* 135 1
+ 452 59
= 4822 4823
all 4824
spec 80 5 2413
spec 4825 17 4826
spec 4821 2230 4827
subst 4766 4782 4768 4818 4828
subst 4766 4768 4760 4780 4829
* 4762 268
* 4764 245
= 4832 4819
refl 4831
law 4834
subst 4833 268 2230 4000 4835
= 3911 4327
= 113 4018
spec 15 17 2413
spec 4838 5 4839
refl 3909
law 4841
subst 4837 18 4762 4840 4842
subst 3912 4831 4763 4836 4843
subst 3912 4763 4760 4830 4844
subst 4761 3909 4760 4845 4842
+ 4767 3888
+ 4770 3906
= 4848 4771
refl 4847
law 4850
subst 4849 3888 3951 4004 4851
= 3907 4008
= 3892 1
= 3892 70
refl 2159
law 4856
subst 4855 268 2230 4000 4857
subst 4854 4781 4767 4814 4858
refl 3889
law 4860
subst 4853 2159 4767 4859 4861
subst 3908 4847 4768 4852 4862
subst 3908 4768 4760 4780 4863
subst 3908 4760 3909 4846 4864
subst 3908 3909 3890 4758 4865
mp 3891 3905 4866
mp 2160 2413 4867
intro 4868
= 3892 64
= 1 112
imp 4175 191
imp 4206 1353
imp 4873 89
imp 4874 89
imp 2678 4875
imp 4876 89
imp 4877 89
imp 4182 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
all 4884
imp 4885 89
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
imp 4180 4892
imp 4893 89
imp 4872 4894
imp 4895 89
imp 4896 191
imp 4175 4897
= 1104 17
imp 4899 89
all 4900
imp 4901 89
imp 4902 191
= 25 701
imp 4904 89
all 4905
imp 4906 89
= 1258 1117
imp 1156 1356
imp 4909 89
imp 4910 89
imp 4908 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4907 4925
imp 4926 89
imp 4903 4927
imp 4928 89
imp 4929 191
imp 4902 4930
all 4931
spec 1381 127 2413
spec 4932 112 4933
spec 4898 17 4934
mp 1616 4935 2413
mp 2123 4936 2413
refl 17
law 4938
subst 4871 17 0 4937 4939
* 0 5
= 4327 4941
= 1 17
imp 4596 191
imp 4569 4944
spec 4932 268 4933
spec 4945 5 4946
= 128 245
imp 4948 89
all 4949
imp 4950 89
= 2150 5
imp 4952 89
all 4953
imp 4954 89
imp 4955 3929
imp 4175 4956
= 1104 5
imp 4958 89
all 4959
imp 4960 89
imp 108 4961
imp 4902 4962
all 4963
spec 125 245 2413
spec 4964 112 4965
spec 4957 268 4966
mp 1616 4967 2413
spec 102 112 2413
mp 4951 4968 4969
mp 1709 4947 4970
mp 2148 4971 2413
refl 5
law 4973
subst 4943 5 0 4972 4974
* 0 245
= 4976 1
= 1 4941
spec 49 1 2413
refl 48
law 4980
subst 4978 48 0 4979 4981
* 0 2230
spec 49 2230 2413
= 4976 48
* 0 268
refl 4986
law 4987
subst 4985 268 2230 4000 4988
subst 4977 4983 0 4984 4989
subst 4977 0 48 4982 4990
subst 4942 0 5 4975 4991
subst 4870 0 17 4940 4992
mp 2160 2413 4993
intro 4994
mp 3887 4869 4995
intro 4996
dne 4997
intro 4998
intro 4999
intro 5000
gen 5001
gen 5002
gen 5003
gen 5004
gen 5005
mp 2168 3886 5006
intro 5007
imp 1386 89
= 112 17
imp 5010 89
= 17 112
imp 5012 89
imp 2354 89
= 246 5
imp 5015 89
all 5016
imp 5017 89
imp 5014 5018
imp 792 5019
spec 210 17 2413
spec 5020 112 5021
= 1127 5
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
= 8 247
imp 5028 89
all 5029
imp 5030 89
imp 5027 5031
spec 367 112 2413
spec 5032 17 5033
mp 5009 5034 2413
mp 1391 5022 5035
subst 4871 17 112 2413 4939
mp 5010 2413 5037
intro 5038
mp 5013 5036 5039
+ 245 5
= 5041 247
imp 5042 4631
+ 248 17
= 5044 694
imp 5045 4689
all 5046
+ 929 17
= 5048 701
= 2840 701
imp 5050 89
all 5051
imp 5052 89
imp 5053 304
= 2825 846
imp 5055 89
all 5056
imp 5057 89
+ 1117 112
= 5059 1260
= 246 1131
imp 5061 89
all 5062
imp 5063 89
+ 1136 127
= 17 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5064 5070
imp 5071 89
imp 5072 89
imp 1126 5073
imp 5074 89
imp 5075 89
imp 385 5076
imp 5077 89
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
all 5082
imp 5083 89
imp 5084 1458
imp 5085 89
imp 5086 89
imp 2886 5087
imp 5088 89
imp 5089 89
imp 5060 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
all 5102
imp 5103 89
imp 5058 5104
imp 5105 89
imp 5054 5106
imp 5107 89
= 2840 1103
imp 5109 89
all 5110
imp 5111 89
imp 5112 191
= 1104 846
imp 5114 89
all 5115
imp 5116 89
+ 1401 112
= 5118 1260
= 246 4378
imp 5120 89
all 5121
imp 5122 89
+ 4383 127
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 4375 5132
imp 5133 89
imp 5134 89
imp 385 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 1353
imp 5144 89
imp 5145 89
imp 2886 5146
imp 5147 89
imp 5148 89
imp 5119 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 5160 89
all 5161
imp 5162 89
imp 5117 5163
imp 5164 89
imp 5113 5165
imp 5166 89
= 4488 1103
imp 5168 89
all 5169
imp 5170 89
imp 5171 216
= 1104 1303
imp 5173 89
all 5174
imp 5175 89
= 5118 1530
imp 5143 1814
imp 5178 89
imp 5179 89
imp 4534 5180
imp 5181 89
imp 5182 89
imp 5177 5183
imp 5184 89
imp 5185 89
all 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5176 5197
imp 5198 89
imp 5172 5199
imp 5200 89
imp 5167 5201
imp 5108 5202
imp 5049 5203
all 5204
all 5205
= 1611 846
+ 1268 1
= 5208 127
imp 5209 89
all 5210
imp 5211 89
imp 5212 304
= 128 879
imp 5214 89
all 5215
imp 5216 89
= 1622 1165
v n17
= 169 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 424
all 5224
all 5225
* 4368 5
s 5227
= 1127 5228
imp 5229 89
all 5230
imp 5231 89
* 1 5228
+ 5233 247
= 17 5234
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
imp 5232 5239
imp 5240 89
imp 5241 89
imp 5226 5242
imp 5243 89
imp 5244 89
imp 385 5245
imp 5246 89
imp 5247 89
all 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 1684
imp 5254 89
imp 5255 89
imp 5218 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 5261 89
all 5262
imp 5263 89
imp 5264 89
all 5265
imp 5266 89
imp 5267 89
all 5268
imp 5269 89
imp 5217 5270
imp 5271 89
imp 5213 5272
imp 5273 89
= 5208 245
imp 5275 89
all 5276
imp 5277 89
imp 5278 191
= 246 879
imp 5280 89
all 5281
imp 5282 89
= 1715 1165
imp 5253 1743
imp 5285 89
imp 5286 89
imp 5284 5287
imp 5288 89
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
all 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 5300 89
imp 5283 5301
imp 5302 89
imp 5279 5303
imp 5304 89
+ 1538 1
= 5306 245
imp 5307 89
all 5308
imp 5309 89
imp 5310 216
= 246 1268
imp 5312 89
all 5313
imp 5314 89
= 1715 1166
s 5219
= 169 5317
imp 5318 89
all 5319
imp 5320 89
imp 5321 424
all 5322
all 5323
s 4368
* 5325 5
s 5326
= 1127 5327
imp 5328 89
all 5329
imp 5330 89
* 1 5327
+ 5332 247
= 17 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
imp 5340 89
imp 5324 5341
imp 5342 89
imp 5343 89
imp 385 5344
imp 5345 89
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
all 5350
imp 5351 89
imp 5352 1817
imp 5353 89
imp 5354 89
imp 5316 5355
imp 5356 89
imp 5357 89
all 5358
imp 5359 89
imp 5360 89
all 5361
imp 5362 89
imp 5363 89
all 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5315 5369
imp 5370 89
imp 5311 5371
imp 5372 89
imp 5305 5373
imp 5274 5374
imp 5207 5375
all 5376
all 5377
all 5378
spec 1845 127 2413
spec 5379 112 5380
spec 5206 1 5381
spec 5047 17 5382
spec 5043 5 5383
mp 2036 5384 2413
mp 2123 5385 2413
mp 2148 5386 2413
mp 4171 2413 5387
intro 5388
gen 5389
mp 2038 5040 5390
intro 5391
dne 5392
mp 2086 2413 5393
intro 5394
imp 1770 191
imp 1807 1743
imp 5397 89
imp 5398 89
imp 1772 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 252 5413
imp 5414 89
imp 5396 5415
imp 5416 89
= 1 18
= 13 51
= 269 112
imp 5420 89
all 5421
imp 5422 89
imp 5423 1878
= 113 112
imp 5425 89
all 5426
imp 5427 89
= 1392 694
imp 1452 1945
imp 5430 89
imp 5431 89
imp 1295 5432
imp 5433 89
imp 5434 89
imp 5429 5435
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
imp 5428 5449
imp 5450 89
imp 5424 5451
imp 5452 89
imp 5423 304
imp 1295 1461
imp 5455 89
imp 5456 89
imp 5429 5457
imp 5458 89
imp 5459 89
all 5460
imp 5461 89
imp 5462 89
all 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 5428 5471
imp 5472 89
imp 5454 5473
imp 5474 89
= 246 127
imp 5476 89
all 5477
imp 5478 89
imp 5479 303
= 128 127
imp 5481 89
all 5482
imp 5483 89
= 1622 701
imp 1428 2102
imp 5486 89
imp 5487 89
imp 5485 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 89
all 5494
imp 5495 89
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5484 5502
imp 5503 89
imp 5480 5504
imp 5505 89
imp 5479 191
imp 1681 1353
imp 5508 89
imp 5509 89
imp 1428 5510
imp 5511 89
imp 5512 89
imp 5485 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
all 5519
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 5484 5527
imp 5528 89
imp 5507 5529
imp 5530 89
imp 5531 291
imp 5506 5532
= 1127 247
imp 5534 89
all 5535
imp 5536 89
imp 5537 304
= 2150 247
imp 5539 89
all 5540
imp 5541 89
= 4181 846
imp 4206 1458
imp 5544 89
imp 5545 89
imp 1657 5546
imp 5547 89
imp 5548 89
imp 5543 5549
imp 5550 89
imp 5551 89
all 5552
imp 5553 89
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
all 5558
imp 5559 89
imp 5560 89
all 5561
imp 5562 89
imp 5542 5563
imp 5564 89
imp 5538 5565
imp 5566 89
imp 5537 191
imp 1657 4875
imp 5569 89
imp 5570 89
imp 5543 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 89
all 5577
imp 5578 89
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5542 5585
imp 5586 89
imp 5568 5587
imp 5588 89
imp 5589 104
imp 5567 5590
all 5591
= 2643 112
imp 5593 89
all 5594
imp 5595 89
imp 5596 304
= 113 694
imp 5598 89
all 5599
imp 5600 89
= 1392 879
imp 2678 1461
imp 5603 89
imp 5604 89
imp 5602 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5601 5619
imp 5620 89
imp 5597 5621
imp 5622 89
imp 5596 191
imp 2678 1850
imp 5625 89
imp 5626 89
imp 5602 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5635 89
all 5636
imp 5637 89
imp 5638 89
all 5639
imp 5640 89
imp 5601 5641
imp 5642 89
imp 5624 5643
imp 5644 89
imp 5645 104
imp 5623 5646
all 5647
all 5648
spec 1876 17 2413
spec 5649 17 5650
spec 5592 5 5651
spec 5533 51 5652
imp 313 303
= 1622 127
imp 1915 2102
imp 5656 89
imp 5657 89
imp 5655 5658
imp 5659 89
imp 5660 89
all 5661
imp 5662 89
imp 5663 89
all 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 792 5672
imp 5673 89
imp 5654 5674
imp 5675 89
subst 5676 112 17 2413 2413
mp 5475 5653 5677
spec 1969 17 2413
mp 5453 5678 5679
subst 4943 5 51 5680 4974
= 1 5
imp 1764 191
imp 1709 5683
= 2643 17
imp 5685 89
all 5686
imp 5687 89
imp 5688 191
= 25 694
imp 5690 89
all 5691
imp 5692 89
= 1258 879
imp 2678 1356
imp 5695 89
imp 5696 89
imp 5694 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5693 5711
imp 5712 89
imp 5689 5713
imp 5714 89
imp 5715 191
imp 5688 5716
all 5717
spec 1381 112 2413
spec 5718 168 5719
spec 5684 1 5720
= 7 245
imp 5722 89
all 5723
imp 5724 89
= 1 127
refl 112
law 5727
subst 5726 112 17 2413 5728
spec 92 168 2413
subst 5725 17 112 5729 5730
mp 2034 5721 5731
mp 2061 5732 2413
refl 1
law 5734
subst 5682 1 0 5733 5735
subst 3165 0 1 5736 3008
subst 5419 51 5 5681 5737
refl 8
law 5739
subst 5418 8 51 5738 5740
imp 5725 1878
= 1715 127
imp 1740 1945
imp 5744 89
imp 5745 89
imp 1915 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
all 5755
imp 5756 89
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
all 5761
imp 5762 89
imp 5018 5763
imp 5764 89
imp 5742 5765
imp 5766 89
= 268 193
refl 168
law 5769
subst 5768 17 112 5729 5770
spec 1969 168 2413
subst 5767 168 268 5771 5772
subst 5417 51 8 5741 5773
mp 2086 2413 5774
intro 5775
mp 5011 5395 5776
intro 5777
dne 5778
mp 2086 2413 5779
intro 5780
= 13 0
imp 1616 191
imp 1657 5510
imp 5784 89
imp 5785 89
imp 1623 5786
imp 5787 89
imp 5788 89
all 5789
imp 5790 89
imp 5791 89
all 5792
imp 5793 89
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
all 5798
imp 5799 89
imp 1621 5800
imp 5801 89
imp 5783 5802
imp 5803 89
imp 5804 191
imp 1616 5805
spec 5718 17 5719
spec 5806 5 5807
mp 1386 5808 2413
mp 1482 5809 2413
subst 4943 5 0 5810 4974
= 2 0
= 113 268
imp 5813 89
all 5814
imp 5815 89
imp 792 5026
imp 1616 5817
imp 108 3929
imp 5688 5819
all 5820
spec 125 268 2413
spec 5821 17 5822
spec 5818 168 5823
mp 1386 5824 2413
spec 102 17 2413
mp 5816 5825 5826
mp 2034 5721 5827
mp 2061 5828 2413
subst 5682 1 0 5829 5735
add0 0
law 5831
subst 5812 0 1 5830 5832
subst 5782 0 5 5811 5833
subst 5418 8 0 5834 5740
= 1766 5
imp 5836 89
all 5837
imp 5838 89
imp 5839 1971
= 8 248
imp 5841 89
all 5842
imp 5843 89
= 1880 1303
imp 1807 2006
imp 5846 89
imp 5847 89
imp 5845 5848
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
imp 5859 89
all 5860
imp 5861 89
imp 5844 5862
imp 5863 89
imp 5840 5864
imp 5865 89
imp 5839 5866
spec 2029 268 2413
spec 5867 168 5868
= 1766 6
imp 5870 89
all 5871
imp 5872 89
imp 5026 5873
spec 175 268 2413
spec 5874 17 5875
mp 1386 5876 2413
mp 1487 5869 5877
subst 5417 0 8 5835 5878
mp 2086 2413 5879
intro 5880
mp 5009 5781 5881
intro 5882
dne 5883
intro 5884
intro 5885
gen 5886
gen 5887
gen 5888
gen 5889
mp 2092 5008 5890
intro 5891
refl 0
law 5893
intro 5894
mp 1972 2413 5895
= 169 17
imp 5897 89
all 5898
imp 5899 89
spec 181 5 2413
= 269 5
imp 5902 89
all 5903
imp 5904 89
imp 108 5905
imp 1348 5906
= 246 17
imp 5908 89
all 5909
imp 5910 89
imp 108 5018
imp 5911 5912
all 5913
spec 125 6 2413
spec 5914 1 5915
spec 5907 5 5916
mp 186 5917 2413
mp 204 5918 2413
mp 5900 5901 5919
intro 5920
dne 5921
intro 5922
mp 2024 5896 5923
intro 5924
intro 5925
gen 5926
gen 5927
mp 2030 5892 5928
intro 5929
imp 5900 1878
= 25 17
imp 5932 89
all 5933
imp 5934 89
= 1258 247
imp 1330 1945
imp 5937 89
imp 5938 89
imp 1997 5939
imp 5940 89
imp 5941 89
imp 5936 5942
imp 5943 89
imp 5944 89
all 5945
imp 5946 89
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
all 5951
imp 5952 89
imp 5953 89
all 5954
imp 5955 89
imp 5935 5956
imp 5957 89
imp 5931 5958
imp 5959 89
* 52 51
= 5961 1
= 3332 5
+ 17 0
= 5964 17
= 1940 5
imp 5966 5453
imp 998 5967
imp 1097 5968
imp 1097 5969
imp 5965 5970
= 3984 112
= 246 1202
imp 5973 89
all 5974
imp 5975 89
+ 1207 127
= 17 5977
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
imp 5976 5982
imp 5983 89
imp 5984 89
imp 1200 5985
imp 5986 89
imp 5987 89
imp 385 5988
imp 5989 89
imp 5990 89
all 5991
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5479 1878
imp 1681 1945
imp 5998 89
imp 5999 89
imp 1428 6000
imp 6001 89
imp 6002 89
imp 5485 6003
imp 6004 89
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
all 6012
imp 6013 89
imp 6014 89
all 6015
imp 6016 89
imp 5484 6017
imp 6018 89
imp 5997 6019
imp 6020 89
imp 1941 6021
imp 998 6022
imp 5996 6023
imp 3630 6024
imp 5972 6025
all 6026
= 3986 127
imp 5537 1878
imp 4206 1945
imp 6030 89
imp 6031 89
imp 1657 6032
imp 6033 89
imp 6034 89
imp 5543 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
imp 6040 89
all 6041
imp 6042 89
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 5542 6049
imp 6050 89
imp 6029 6051
imp 6052 89
imp 1941 6053
imp 998 6054
imp 1939 6055
imp 1915 6056
imp 6028 6057
all 6058
all 6059
= 2643 694
imp 6061 89
all 6062
imp 6063 89
imp 6064 1878
= 1111 694
imp 6066 89
all 6067
imp 6068 89
= 1116 879
imp 1193 1945
imp 6071 89
imp 6072 89
imp 2678 6073
imp 6074 89
imp 6075 89
imp 6070 6076
imp 6077 89
imp 6078 89
all 6079
imp 6080 89
imp 6081 89
all 6082
imp 6083 89
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
all 6088
imp 6089 89
imp 6069 6090
imp 6091 89
imp 6065 6092
imp 6093 89
imp 1941 6094
imp 1227 6095
imp 1330 6096
imp 1997 6097
imp 5936 6098
all 6099
all 6100
all 6101
= 1104 701
imp 6103 89
all 6104
imp 6105 89
imp 6106 1109
= 2825 701
imp 6108 89
all 6109
imp 6110 89
= 5059 1117
imp 5084 1233
imp 6113 89
imp 6114 89
imp 1156 6115
imp 6116 89
imp 6117 89
imp 6112 6118
imp 6119 89
imp 6120 89
all 6121
imp 6122 89
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
all 6127
imp 6128 89
imp 6129 89
all 6130
imp 6131 89
imp 6111 6132
imp 6133 89
imp 6107 6134
imp 6135 89
imp 1332 6136
imp 1227 6137
imp 1452 6138
imp 1295 6139
imp 5429 6140
all 6141
all 6142
all 6143
all 6144
spec 3855 5 3856
spec 6145 51 6146
spec 6102 0 6147
spec 6060 1 6148
spec 6027 1 6149
spec 5971 51 6150
add0 5
law 6152
mp 5963 6151 6153
mp 928 6154 2413
mp 928 6155 2413
mp 439 6156 2413
* 4795 51
= 6158 1
= 6158 52
refl 5961
law 6161
subst 6160 52 1 3870 6162
subst 6159 52 1 3870 6163
mp 5962 6157 6164
mp 5960 2413 6165
intro 6166
gen 6167
mp 972 3571 6168
intro 6169
dne 6170
gen 6171
mp 1970 5930 6172
intro 6173
= 269 1305
imp 6175 89
all 6176
imp 6177 89
+ 1310 112
= 17 6179
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 6178 6184
imp 6185 89
imp 6186 89
imp 1302 6187
imp 6188 89
imp 6189 89
imp 385 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
all 6199
spec 973 127 2413
= 127 112
imp 1227 89
all 6203
spec 973 17 2413
= 247 127
= 69 193
imp 6207 89
all 6208
= 59 0
imp 6210 89
spec 198 59 2413
= 0 59
= 0 1
imp 6214 89
imp 235 6215
spec 189 0 2413
spec 6216 59 6217
= 231 148
imp 6219 89
all 6220
imp 6221 89
imp 235 6222
imp 309 6223
spec 450 5 2413
spec 6224 1 6225
= 269 1403
imp 6227 89
all 6228
imp 6229 89
+ 1408 112
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 6238 89
imp 1400 6239
imp 6240 89
imp 6241 89
imp 385 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
imp 6250 235
spec 1072 694 2413
spec 6251 5 6252
mp 1452 6253 2413
mp 443 6226 6254
imp 3693 235
spec 1072 112 2413
spec 6256 1 6257
mp 1227 6258 2413
mp 235 6255 6259
mp 447 6218 6260
= 1 69
refl 59
law 6263
subst 6262 59 0 2413 6264
mp 6213 6261 6265
intro 6266
mp 6211 6212 6267
= 694 247
* 694 193
* 247 193
= 6270 6271
* 701 193
= 6273 6270
= 701 694
imp 6274 6275
* 846 193
= 6277 221
= 846 5
imp 6278 6279
all 6280
spec 229 694 2413
spec 6281 247 6282
spec 6276 1 6283
* 701 1
* 694 1
= 6285 6286
* 701 314
= 6288 1
* 69 694
* 247 69
* 314 701
= 6292 1
= 127 1
* 69 247
* 314 694
= 6296 1
* 17 247
* 5 6298
* 694 314
= 1 6300
= 6300 1
* 5 17
* 247 6303
* 694 3950
= 6305 1
* 247 17
* 5 6307
* 694 112
* 17 6309
= 6310 70
* 1 694
= 6286 6312
spec 66 247 2413
spec 6313 17 6314
refl 6308
law 6316
subst 6311 6307 6298 6315 6317
* 5 247
* 6319 17
* 17 694
* 6321 1
* 17 6286
= 6322 6323
* 148 1
* 112 59
= 6325 6326
all 6327
spec 86 5 2413
spec 6328 247 6329
spec 6324 17 6330
* 247 5
* 6332 17
* 694 17
* 6334 112
= 6335 3055
spec 6313 5 6314
refl 6333
law 6338
subst 6336 6332 6319 6337 6339
= 1 6335
* 6334 1
* 694 70
= 6342 6343
* 701 5
* 6345 1
* 701 59
= 6346 6347
all 6348
spec 86 247 2413
spec 6349 5 6350
spec 6344 17 6351
subst 6341 6333 6304 6352 6339
subst 6306 6333 6320 6340 6353
subst 6306 6320 6308 6331 6354
subst 6306 6308 6299 6318 6355
= 6300 6286
spec 4010 5 4011
refl 6291
law 6359
subst 6357 69 6303 6358 6360
subst 6302 6304 6299 6356 6361
subst 6301 6291 6299 6362 6360
* 6303 247
* 3950 1
* 17 452
= 6365 6366
spec 6328 17 6329
spec 6367 247 6368
= 6296 6312
refl 6295
law 6371
subst 6370 69 6303 6358 6372
subst 6297 6364 6299 6369 6373
subst 6297 6299 6291 6363 6374
= 1 6296
= 2643 1632
imp 6377 89
all 6378
imp 6379 89
+ 1637 694
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6388 89
imp 1630 6389
imp 6390 89
imp 6391 89
imp 385 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
= 4599 846
= 5208 846
imp 6402 89
all 6403
imp 6404 89
imp 6405 2648
= 2941 879
imp 6407 89
all 6408
imp 6409 89
+ 1260 112
= 6411 1165
= 246 2861
imp 6413 89
all 6414
imp 6415 89
+ 2866 127
= 17 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6416 6422
imp 6423 89
imp 6424 89
imp 2858 6425
imp 6426 89
imp 6427 89
imp 385 6428
imp 6429 89
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 6436 2684
imp 6437 89
imp 6438 89
imp 5253 6439
imp 6440 89
imp 6441 89
imp 6412 6442
imp 6443 89
imp 6444 89
all 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
imp 6453 89
all 6454
imp 6455 89
imp 6410 6456
imp 6457 89
imp 6406 6458
imp 6459 89
+ 1401 1
= 6461 879
imp 6462 89
all 6463
imp 6464 89
= 694 0
imp 6465 6466
+ 879 1
= 6468 1117
imp 6469 89
all 6470
imp 6471 89
+ 1165 112
= 6473 1128
v n18
= 169 6475
imp 6476 89
all 6477
imp 6478 89
imp 6479 424
all 6480
all 6481
* 4499 5
s 6483
= 1127 6484
imp 6485 89
all 6486
imp 6487 89
* 1 6484
+ 6489 247
= 17 6490
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
imp 6488 6495
imp 6496 89
imp 6497 89
imp 6482 6498
imp 6499 89
imp 6500 89
imp 385 6501
imp 6502 89
imp 6503 89
all 6504
imp 6505 89
imp 6506 89
all 6507
imp 6508 89
= 246 5228
imp 6510 89
all 6511
imp 6512 89
+ 5233 127
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 89
imp 5226 6522
imp 6523 89
imp 6524 89
imp 385 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
* 59 1117
= 6534 17
imp 6535 89
imp 1227 6536
imp 6537 89
imp 6538 89
imp 6533 6539
imp 6540 89
imp 6541 89
imp 6509 6542
imp 6543 89
imp 6544 89
imp 6474 6545
imp 6546 89
imp 6547 89
all 6548
imp 6549 89
imp 6550 89
all 6551
imp 6552 89
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6472 6559
imp 6560 89
imp 6467 6561
imp 6562 89
+ 846 247
= 6564 879
= 1104 1168
imp 6566 89
all 6567
imp 6568 89
+ 1173 701
= 17 6570
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
imp 6569 6575
imp 6576 89
imp 6577 89
imp 1164 6578
imp 6579 89
imp 6580 89
imp 385 6581
imp 6582 89
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
all 6587
imp 6588 89
* 452 694
= 6590 127
imp 6198 6591
imp 6400 6592
imp 6589 6593
imp 6565 6594
imp 6563 6595
+ 1530 1
= 6597 1117
imp 6598 89
all 6599
imp 6600 89
= 701 0
imp 6601 6602
+ 1117 1
= 6604 1260
imp 6605 89
all 6606
imp 6607 89
+ 1128 112
= 6609 1157
v n19
= 169 6611
imp 6612 89
all 6613
imp 6614 89
imp 6615 424
all 6616
all 6617
* 5317 5
s 6619
= 1127 6620
imp 6621 89
all 6622
imp 6623 89
* 1 6620
+ 6625 247
= 17 6626
imp 6627 89
all 6628
imp 6629 89
imp 6630 89
imp 6624 6631
imp 6632 89
imp 6633 89
imp 6618 6634
imp 6635 89
imp 6636 89
imp 385 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
imp 6642 89
all 6643
imp 6644 89
= 246 6484
imp 6646 89
all 6647
imp 6648 89
+ 6489 127
= 17 6650
imp 6651 89
all 6652
imp 6653 89
imp 6654 89
imp 6649 6655
imp 6656 89
imp 6657 89
imp 6482 6658
imp 6659 89
imp 6660 89
imp 385 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6666 89
all 6667
imp 6668 89
* 59 1260
= 6670 17
imp 6671 89
imp 1227 6672
imp 6673 89
imp 6674 89
imp 6669 6675
imp 6676 89
imp 6677 89
imp 6645 6678
imp 6679 89
imp 6680 89
imp 6610 6681
imp 6682 89
imp 6683 89
all 6684
imp 6685 89
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
all 6693
imp 6694 89
imp 6608 6695
imp 6696 89
imp 6603 6697
imp 6698 89
+ 879 694
= 6700 1117
= 2840 1131
imp 6702 89
all 6703
imp 6704 89
+ 1136 846
= 17 6706
imp 6707 89
all 6708
imp 6709 89
imp 6710 89
imp 6705 6711
imp 6712 89
imp 6713 89
imp 1126 6714
imp 6715 89
imp 6716 89
imp 385 6717
imp 6718 89
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
all 6723
imp 6724 89
= 269 1270
imp 6726 89
all 6727
imp 6728 89
+ 1275 112
= 17 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 89
imp 1267 6738
imp 6739 89
imp 6740 89
imp 385 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 89
all 6747
imp 6748 89
= 2530 247
imp 6749 6750
imp 1193 6751
imp 6725 6752
imp 6701 6753
imp 6699 6754
all 6755
+ 1166 1
= 6757 1260
imp 6758 89
all 6759
imp 6760 89
= 846 0
imp 6761 6762
+ 1260 1
= 6764 1165
imp 6765 89
all 6766
imp 6767 89
+ 1157 112
= 6769 1119
v n20
= 169 6771
imp 6772 89
all 6773
imp 6774 89
imp 6775 424
all 6776
all 6777
s 6475
* 6779 5
s 6780
= 1127 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 247
= 17 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
imp 6794 89
imp 6778 6795
imp 6796 89
imp 6797 89
imp 385 6798
imp 6799 89
imp 6800 89
all 6801
imp 6802 89
imp 6803 89
all 6804
imp 6805 89
= 246 6620
imp 6807 89
all 6808
imp 6809 89
+ 6625 127
= 17 6811
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 6810 6816
imp 6817 89
imp 6818 89
imp 6618 6819
imp 6820 89
imp 6821 89
imp 385 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
* 59 1165
= 6831 17
imp 6832 89
imp 1227 6833
imp 6834 89
imp 6835 89
imp 6830 6836
imp 6837 89
imp 6838 89
imp 6806 6839
imp 6840 89
imp 6841 89
imp 6770 6842
imp 6843 89
imp 6844 89
all 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 6853 89
all 6854
imp 6855 89
imp 6768 6856
imp 6857 89
imp 6763 6858
imp 6859 89
+ 1117 701
= 6861 1260
imp 6250 1229
imp 5084 6863
imp 2886 6864
imp 6862 6865
imp 6860 6866
all 6867
all 6868
+ 1129 1
= 6870 1165
imp 6871 89
all 6872
imp 6873 89
= 879 0
imp 6874 6875
+ 1165 1
= 6877 1128
imp 6878 89
all 6879
imp 6880 89
+ 1119 112
= 6882 2851
v n21
= 169 6884
imp 6885 89
all 6886
imp 6887 89
imp 6888 424
all 6889
all 6890
s 6611
* 6892 5
s 6893
= 1127 6894
imp 6895 89
all 6896
imp 6897 89
* 1 6894
+ 6899 247
= 17 6900
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
imp 6898 6905
imp 6906 89
imp 6907 89
imp 6891 6908
imp 6909 89
imp 6910 89
imp 385 6911
imp 6912 89
imp 6913 89
all 6914
imp 6915 89
imp 6916 89
all 6917
imp 6918 89
= 246 6781
imp 6920 89
all 6921
imp 6922 89
+ 6786 127
= 17 6924
imp 6925 89
all 6926
imp 6927 89
imp 6928 89
imp 6923 6929
imp 6930 89
imp 6931 89
imp 6778 6932
imp 6933 89
imp 6934 89
imp 385 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
* 59 1128
= 6944 17
imp 6945 89
imp 1227 6946
imp 6947 89
imp 6948 89
imp 6943 6949
imp 6950 89
imp 6951 89
imp 6919 6952
imp 6953 89
imp 6954 89
imp 6883 6955
imp 6956 89
imp 6957 89
all 6958
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
all 6967
imp 6968 89
imp 6881 6969
imp 6970 89
imp 6876 6971
imp 6972 89
imp 1227 2680
imp 6436 6974
imp 5253 6975
imp 6412 6976
imp 6973 6977
all 6978
all 6979
all 6980
+ 2859 1
= 6982 1128
imp 6983 89
all 6984
imp 6985 89
imp 6986 1109
+ 1128 1
= 6988 1157
imp 6989 89
all 6990
imp 6991 89
+ 2851 112
= 6993 5219
v n22
= 169 6995
imp 6996 89
all 6997
imp 6998 89
imp 6999 424
all 7000
all 7001
s 6771
* 7003 5
s 7004
= 1127 7005
imp 7006 89
all 7007
imp 7008 89
* 1 7005
+ 7010 247
= 17 7011
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
imp 7009 7016
imp 7017 89
imp 7018 89
imp 7002 7019
imp 7020 89
imp 7021 89
imp 385 7022
imp 7023 89
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
= 246 6894
imp 7031 89
all 7032
imp 7033 89
+ 6899 127
= 17 7035
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 7034 7040
imp 7041 89
imp 7042 89
imp 6891 7043
imp 7044 89
imp 7045 89
imp 385 7046
imp 7047 89
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
all 7052
imp 7053 89
imp 7054 1233
imp 7055 89
imp 7056 89
imp 7030 7057
imp 7058 89
imp 7059 89
imp 6994 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
all 7072
imp 7073 89
imp 6992 7074
imp 7075 89
imp 6987 7076
imp 7077 89
imp 6533 1333
imp 6509 7079
imp 6474 7080
imp 7078 7081
all 7082
all 7083
all 7084
all 7085
+ 4368 1
= 7087 694
imp 7088 89
all 7089
imp 7090 89
imp 7091 1109
= 1111 1119
imp 7093 89
all 7094
imp 7095 89
= 1116 6475
v n23
= 169 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 424
all 7103
all 7104
s 6884
* 7106 5
s 7107
= 1127 7108
imp 7109 89
all 7110
imp 7111 89
* 1 7108
+ 7113 247
= 17 7114
imp 7115 89
all 7116
imp 7117 89
imp 7118 89
imp 7112 7119
imp 7120 89
imp 7121 89
imp 7105 7122
imp 7123 89
imp 7124 89
imp 385 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
imp 7130 89
all 7131
imp 7132 89
imp 7133 1236
imp 7134 89
imp 7135 89
imp 7097 7136
imp 7137 89
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
all 7142
imp 7143 89
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
all 7148
imp 7149 89
imp 7096 7150
imp 7151 89
imp 7092 7152
imp 7153 89
= 1258 1157
imp 6645 1334
imp 7155 7156
imp 7154 7157
all 7158
all 7159
all 7160
all 7161
all 7162
spec 1343 846 2413
spec 7163 701 7164
spec 7086 247 7165
spec 6981 127 7166
spec 6869 112 7167
spec 6756 17 7168
spec 6596 5 7169
mp 6460 7170 2413
mp 6401 7171 2413
mp 6400 7172 2413
mp 1428 7173 2413
mp 1939 7174 2413
subst 6376 6295 112 7175 6372
subst 6294 6295 6291 6375 7176
imp 6405 6466
imp 6436 6539
imp 7179 89
imp 7180 89
imp 5253 7181
imp 7182 89
imp 7183 89
imp 6412 7184
imp 7185 89
imp 7186 89
all 7187
imp 7188 89
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 6410 7198
imp 7199 89
imp 7178 7200
imp 7201 89
imp 6465 6602
imp 6533 6675
imp 7204 89
imp 7205 89
imp 6509 7206
imp 7207 89
imp 7208 89
imp 6474 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 6472 7223
imp 7224 89
imp 7203 7225
imp 7226 89
* 452 701
= 7228 127
imp 6198 7229
imp 6400 7230
imp 6589 7231
imp 6565 7232
imp 7227 7233
imp 6601 6762
imp 6669 6836
imp 7236 89
imp 7237 89
imp 6645 7238
imp 7239 89
imp 7240 89
imp 6610 7241
imp 7242 89
imp 7243 89
all 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 7252 89
all 7253
imp 7254 89
imp 6608 7255
imp 7256 89
imp 7235 7257
imp 7258 89
= 1228 247
imp 6749 7260
imp 1193 7261
imp 6725 7262
imp 6701 7263
imp 7259 7264
all 7265
imp 6761 6875
imp 6830 6949
imp 7268 89
imp 7269 89
imp 6806 7270
imp 7271 89
imp 7272 89
imp 6770 7273
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
all 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 6768 7287
imp 7288 89
imp 7267 7289
imp 7290 89
imp 6250 2680
imp 5084 7292
imp 2886 7293
imp 6862 7294
imp 7291 7295
all 7296
all 7297
= 1117 0
imp 6874 7299
* 59 1157
= 7301 17
imp 7302 89
imp 1227 7303
imp 7304 89
imp 7305 89
imp 6943 7306
imp 7307 89
imp 7308 89
imp 6919 7309
imp 7310 89
imp 7311 89
imp 6883 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
imp 6881 7326
imp 7327 89
imp 7300 7328
imp 7329 89
imp 1227 6535
imp 6436 7331
imp 5253 7332
imp 6412 7333
imp 7330 7334
all 7335
all 7336
all 7337
spec 7086 694 7165
spec 7338 127 7339
spec 7298 112 7340
spec 7266 17 7341
spec 7234 5 7342
mp 7202 7343 2413
mp 6401 7344 2413
mp 6400 7345 2413
mp 1428 7346 2413
mp 1939 7347 2413
subst 6293 112 6291 7177 7348
* 5 6321
= 1 6292
* 6303 694
spec 6367 694 6368
* 1 701
= 6292 7354
refl 6290
law 7356
subst 7355 69 6303 6358 7357
subst 6293 7352 7350 7353 7358
subst 7351 6290 7350 7359 7357
* 694 6303
* 701 3950
= 7362 1
* 5 6334
* 701 112
* 17 7365
= 7366 70
= 6285 7354
spec 66 694 2413
spec 7368 17 7369
refl 7364
law 7371
subst 7367 6334 6321 7370 7372
* 5 694
* 7374 17
* 17 701
* 7376 1
* 17 6285
= 7377 7378
spec 6328 694 6329
spec 7379 17 7380
* 694 5
* 7382 17
* 701 17
* 7384 112
= 7385 3055
spec 7368 5 7369
refl 7383
law 7388
subst 7386 7382 7374 7387 7389
= 1 7385
* 7384 1
* 701 70
= 7392 7393
* 846 5
* 7395 1
* 846 59
= 7396 7397
all 7398
spec 86 694 2413
spec 7399 5 7400
spec 7394 17 7401
subst 7391 7383 7361 7402 7389
subst 7363 7383 7375 7390 7403
subst 7363 7375 7364 7381 7404
subst 7363 7364 7350 7373 7405
= 6288 6285
* 694 69
refl 7408
law 7409
subst 7407 69 6303 6358 7410
subst 6289 7361 7350 7406 7411
subst 6289 7350 6290 7360 7412
subst 6289 6290 6291 7349 7413
subst 6287 69 193 2413 7414
mp 6272 6284 7415
mp 6269 2413 7416
intro 7417
gen 7418
mp 6209 6268 7419
intro 7420
dne 7421
mp 6206 2413 7422
intro 7423
gen 7424
mp 6204 6205 7425
intro 7426
dne 7427
mp 6202 2413 7428
intro 7429
gen 7430
mp 6200 6201 7431
intro 7432
dne 7433
mp 5010 2413 7434
intro 7435
gen 7436
mp 6200 6201 7437
intro 7438
dne 7439
mp 37 2413 7440
intro 7441
gen 7442
mp 1390 5035 7443
intro 7444
dne 7445
mp 104 2413 7446
intro 7447
spec 5806 1 5807
mp 1386 7449 2413
mp 1871 7450 2413
subst 5682 1 0 7451 5735
subst 291 0 1 7452 5810
mp 104 2413 7453
intro 7454
mp 5009 7448 7455
intro 7456
dne 7457
intro 7458
intro 7459
gen 7460
gen 7461
gen 7462
gen 7463
mp 1877 6174 7464
intro 7465
imp 4236 4139
imp 4302 4147
imp 7468 89
imp 7469 89
imp 4278 7470
imp 7471 89
imp 7472 89
imp 4243 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
all 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 4241 7487
imp 7488 89
imp 7467 7489
imp 7490 89
= 3910 0
imp 4360 7492
+ 701 694
* 59 7494
= 7495 17
imp 7496 89
imp 1227 7497
imp 7498 89
imp 7499 89
imp 4427 7500
imp 7501 89
imp 7502 89
imp 4403 7503
imp 7504 89
imp 7505 89
imp 4367 7506
imp 7507 89
imp 7508 89
all 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
all 7518
imp 7519 89
imp 4365 7520
imp 7521 89
imp 7493 7522
imp 7523 89
imp 5171 3228
+ 846 701
* 59 7526
= 7527 17
imp 7528 89
imp 1227 7529
imp 7530 89
imp 7531 89
imp 5143 7532
imp 7533 89
imp 7534 89
imp 4534 7535
imp 7536 89
imp 7537 89
imp 5177 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
all 7550
imp 7551 89
imp 5176 7552
imp 7553 89
imp 7525 7554
imp 7555 89
* 248 1
* 1201 7557
* 7558 1880
* 1103 17
= 7559 7560
* 1303 112
s 7562
+ 7563 1
= 7564 3276
imp 7565 89
all 7566
imp 7567 89
+ 3281 7562
= 17 7569
imp 7570 89
all 7571
imp 7572 89
imp 7573 89
imp 7568 7574
imp 7575 89
imp 7576 89
imp 3273 7577
imp 7578 89
imp 7579 89
imp 385 7580
imp 7581 89
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
all 7586
imp 7587 89
* 1268 127
s 7589
+ 7590 1
= 7591 1540
imp 7592 89
all 7593
imp 7594 89
+ 1545 7589
= 17 7596
imp 7597 89
all 7598
imp 7599 89
imp 7600 89
imp 7595 7601
imp 7602 89
imp 7603 89
imp 1537 7604
imp 7605 89
imp 7606 89
imp 385 7607
imp 7608 89
imp 7609 89
all 7610
imp 7611 89
imp 7612 89
all 7613
imp 7614 89
* 1401 247
s 7616
+ 7617 1
= 7618 1504
imp 7619 89
all 7620
imp 7621 89
+ 1509 7616
= 17 7623
imp 7624 89
all 7625
imp 7626 89
imp 7627 89
imp 7622 7628
imp 7629 89
imp 7630 89
imp 1501 7631
imp 7632 89
imp 7633 89
imp 385 7634
imp 7635 89
imp 7636 89
all 7637
imp 7638 89
imp 7639 89
all 7640
imp 7641 89
+ 929 248
= 7643 1103
+ 1103 929
= 7645 1303
* 1530 694
s 7647
+ 7648 1
= 7649 1782
imp 7650 89
all 7651
imp 7652 89
+ 1787 7647
= 17 7654
imp 7655 89
all 7656
imp 7657 89
imp 7658 89
imp 7653 7659
imp 7660 89
imp 7661 89
imp 1779 7662
imp 7663 89
imp 7664 89
imp 385 7665
imp 7666 89
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
all 7671
imp 7672 89
= 269 1540
imp 7674 89
all 7675
imp 7676 89
+ 1545 112
= 17 7678
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
imp 7677 7683
imp 7684 89
imp 7685 89
imp 1537 7686
imp 7687 89
imp 7688 89
imp 385 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
all 7695
imp 7696 89
* 7560 1
* 7698 1808
= 7699 7562
= 5306 1303
imp 7701 89
all 7702
imp 7703 89
= 1808 0
imp 7704 7705
= 2840 1268
imp 7707 89
all 7708
imp 7709 89
+ 1530 112
= 7711 1166
= 246 4509
imp 7713 89
all 7714
imp 7715 89
+ 4514 127
= 17 7717
imp 7718 89
all 7719
imp 7720 89
imp 7721 89
imp 7716 7722
imp 7723 89
imp 7724 89
imp 4506 7725
imp 7726 89
imp 7727 89
imp 385 7728
imp 7729 89
imp 7730 89
all 7731
imp 7732 89
imp 7733 89
all 7734
imp 7735 89
+ 879 846
* 59 7737
= 7738 17
imp 7739 89
imp 1227 7740
imp 7741 89
imp 7742 89
imp 7736 7743
imp 7744 89
imp 7745 89
imp 5352 7746
imp 7747 89
imp 7748 89
imp 7712 7749
imp 7750 89
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7710 7763
imp 7764 89
imp 7706 7765
imp 7766 89
imp 7700 7767
imp 7697 7768
imp 7642 7769
imp 7673 7770
imp 7646 7771
+ 1303 1103
= 7773 1268
* 1166 701
s 7775
+ 7776 1
= 7777 4253
imp 7778 89
all 7779
imp 7780 89
+ 4258 7775
= 17 7782
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7789 89
imp 4250 7790
imp 7791 89
imp 7792 89
imp 385 7793
imp 7794 89
imp 7795 89
all 7796
imp 7797 89
imp 7798 89
all 7799
imp 7800 89
= 269 1504
imp 7802 89
all 7803
imp 7804 89
+ 1509 112
= 17 7806
imp 7807 89
all 7808
imp 7809 89
imp 7810 89
imp 7805 7811
imp 7812 89
imp 7813 89
imp 1501 7814
imp 7815 89
imp 7816 89
imp 385 7817
imp 7818 89
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
all 7823
imp 7824 89
= 4142 7589
+ 1502 1
= 7827 1268
imp 7828 89
all 7829
imp 7830 89
= 4141 0
imp 7831 7832
= 5208 1401
imp 7834 89
all 7835
imp 7836 89
+ 1166 112
= 7838 1129
= 169 6779
imp 7840 89
all 7841
imp 7842 89
imp 7843 424
all 7844
all 7845
s 4499
* 7847 5
s 7848
= 1127 7849
imp 7850 89
all 7851
imp 7852 89
* 1 7849
+ 7854 247
= 17 7855
imp 7856 89
all 7857
imp 7858 89
imp 7859 89
imp 7853 7860
imp 7861 89
imp 7862 89
imp 7846 7863
imp 7864 89
imp 7865 89
imp 385 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
= 246 5327
imp 7875 89
all 7876
imp 7877 89
+ 5332 127
= 17 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 7886 89
imp 5324 7887
imp 7888 89
imp 7889 89
imp 385 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
imp 7895 89
all 7896
imp 7897 89
+ 1117 879
* 59 7899
= 7900 17
imp 7901 89
imp 1227 7902
imp 7903 89
imp 7904 89
imp 7898 7905
imp 7906 89
imp 7907 89
imp 7874 7908
imp 7909 89
imp 7910 89
imp 7839 7911
imp 7912 89
imp 7913 89
all 7914
imp 7915 89
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
all 7920
imp 7921 89
imp 7922 89
all 7923
imp 7924 89
imp 7837 7925
imp 7926 89
imp 7833 7927
imp 7928 89
imp 7826 7929
imp 7825 7930
imp 4302 7931
imp 7801 7932
imp 7774 7933
all 7934
+ 1268 1303
= 7936 1401
= 269 1782
imp 7938 89
all 7939
imp 7940 89
+ 1787 112
= 17 7942
imp 7943 89
all 7944
imp 7945 89
imp 7946 89
imp 7941 7947
imp 7948 89
imp 7949 89
imp 1779 7950
imp 7951 89
imp 7952 89
imp 385 7953
imp 7954 89
imp 7955 89
all 7956
imp 7957 89
imp 7958 89
all 7959
imp 7960 89
+ 1780 1
= 7962 1401
imp 7963 89
all 7964
imp 7965 89
= 7494 0
imp 7966 7967
= 6461 1530
imp 7969 89
all 7970
imp 7971 89
+ 1129 112
= 7973 2859
= 169 6892
imp 7975 89
all 7976
imp 7977 89
imp 7978 424
all 7979
all 7980
s 5317
* 7982 5
s 7983
= 1127 7984
imp 7985 89
all 7986
imp 7987 89
* 1 7984
+ 7989 247
= 17 7990
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
imp 7988 7995
imp 7996 89
imp 7997 89
imp 7981 7998
imp 7999 89
imp 8000 89
imp 385 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
= 246 7849
imp 8010 89
all 8011
imp 8012 89
+ 7854 127
= 17 8014
imp 8015 89
all 8016
imp 8017 89
imp 8018 89
imp 8013 8019
imp 8020 89
imp 8021 89
imp 7846 8022
imp 8023 89
imp 8024 89
imp 385 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
imp 8030 89
all 8031
imp 8032 89
+ 1260 1117
* 59 8034
= 8035 17
imp 8036 89
imp 1227 8037
imp 8038 89
imp 8039 89
imp 8033 8040
imp 8041 89
imp 8042 89
imp 8009 8043
imp 8044 89
imp 8045 89
imp 7974 8046
imp 8047 89
imp 8048 89
all 8049
imp 8050 89
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
all 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 7972 8060
imp 8061 89
imp 7968 8062
imp 8063 89
imp 7496 8064
imp 7961 8065
imp 4427 8066
imp 4403 8067
imp 7937 8068
all 8069
all 8070
+ 4251 1
= 8072 1530
imp 8073 89
all 8074
imp 8075 89
= 7526 0
imp 8076 8077
= 6597 1166
imp 8079 89
all 8080
imp 8081 89
+ 2859 112
= 8083 4368
= 169 7003
imp 8085 89
all 8086
imp 8087 89
imp 8088 424
all 8089
all 8090
s 6779
* 8092 5
s 8093
= 1127 8094
imp 8095 89
all 8096
imp 8097 89
* 1 8094
+ 8099 247
= 17 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8098 8105
imp 8106 89
imp 8107 89
imp 8091 8108
imp 8109 89
imp 8110 89
imp 385 8111
imp 8112 89
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
= 246 7984
imp 8120 89
all 8121
imp 8122 89
+ 7989 127
= 17 8124
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
imp 8123 8129
imp 8130 89
imp 8131 89
imp 7981 8132
imp 8133 89
imp 8134 89
imp 385 8135
imp 8136 89
imp 8137 89
all 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
+ 1165 1260
* 59 8144
= 8145 17
imp 8146 89
imp 1227 8147
imp 8148 89
imp 8149 89
imp 8143 8150
imp 8151 89
imp 8152 89
imp 8119 8153
imp 8154 89
imp 8155 89
imp 8084 8156
imp 8157 89
imp 8158 89
all 8159
imp 8160 89
imp 8161 89
all 8162
imp 8163 89
imp 8164 89
all 8165
imp 8166 89
imp 8167 89
all 8168
imp 8169 89
imp 8082 8170
imp 8171 89
imp 8078 8172
imp 8173 89
imp 7528 8174
imp 1227 8175
imp 5143 8176
imp 4534 8177
imp 5177 8178
all 8179
all 8180
all 8181
+ 4376 1
= 8183 1166
imp 8184 89
all 8185
imp 8186 89
imp 8187 1109
= 6757 1129
imp 8189 89
all 8190
imp 8191 89
+ 4368 112
= 8193 4499
= 169 7106
imp 8195 89
all 8196
imp 8197 89
imp 8198 424
all 8199
all 8200
s 6892
* 8202 5
s 8203
= 1127 8204
imp 8205 89
all 8206
imp 8207 89
* 1 8204
+ 8209 247
= 17 8210
imp 8211 89
all 8212
imp 8213 89
imp 8214 89
imp 8208 8215
imp 8216 89
imp 8217 89
imp 8201 8218
imp 8219 89
imp 8220 89
imp 385 8221
imp 8222 89
imp 8223 89
all 8224
imp 8225 89
imp 8226 89
all 8227
imp 8228 89
= 246 8094
imp 8230 89
all 8231
imp 8232 89
+ 8099 127
= 17 8234
imp 8235 89
all 8236
imp 8237 89
imp 8238 89
imp 8233 8239
imp 8240 89
imp 8241 89
imp 8091 8242
imp 8243 89
imp 8244 89
imp 385 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 1233
imp 8254 89
imp 8255 89
imp 8229 8256
imp 8257 89
imp 8258 89
imp 8194 8259
imp 8260 89
imp 8261 89
all 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
all 8268
imp 8269 89
imp 8270 89
all 8271
imp 8272 89
imp 8192 8273
imp 8274 89
imp 8188 8275
imp 8276 89
imp 1332 8277
imp 1227 8278
imp 7736 8279
imp 5352 8280
imp 7712 8281
all 8282
all 8283
all 8284
all 8285
= 1258 1129
+ 4507 1
= 8288 694
imp 8289 89
all 8290
imp 8291 89
imp 8292 1109
= 1111 2859
imp 8294 89
all 8295
imp 8296 89
= 1116 5317
s 6995
= 169 8299
imp 8300 89
all 8301
imp 8302 89
imp 8303 424
all 8304
all 8305
s 7003
* 8307 5
s 8308
= 1127 8309
imp 8310 89
all 8311
imp 8312 89
* 1 8309
+ 8314 247
= 17 8315
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
imp 8313 8320
imp 8321 89
imp 8322 89
imp 8306 8323
imp 8324 89
imp 8325 89
imp 385 8326
imp 8327 89
imp 8328 89
all 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
imp 8334 1236
imp 8335 89
imp 8336 89
imp 8298 8337
imp 8338 89
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
imp 8297 8351
imp 8352 89
imp 8293 8353
imp 8354 89
imp 1332 8355
imp 1227 8356
imp 1330 8357
imp 7874 8358
imp 8287 8359
all 8360
all 8361
all 8362
all 8363
all 8364
spec 1609 1103 2413
spec 8365 929 8366
spec 8286 1880 8367
spec 8182 248 8368
spec 8071 7560 8369
spec 7935 1201 8370
spec 7772 7557 8371
= 7645 1
+ 929 247
s 8374
+ 1103 694
s 8376
= 8377 193
refl 8375
law 8379
subst 8378 8374 701 2413 8380
+ 247 694
+ 51 8382
+ 51 8383
= 1 8377
= 8377 1
+ 8383 51
+ 694 701
+ 51 8388
+ 8389 51
= 8390 1
+ 8382 51
+ 51 8392
+ 8388 51
+ 51 8394
= 8395 231
= 8394 1
+ 51 694
+ 247 8398
+ 694 231
+ 51 1111
= 8400 8401
+ 701 8
+ 5 2825
= 8403 8404
all 8405
spec 34 247 2413
spec 8406 51 8407
spec 8402 694 8408
+ 694 51
+ 247 8410
+ 701 51
+ 694 8412
= 8413 1111
+ 1 701
= 2825 8415
spec 15 694 2413
spec 8416 51 8417
refl 8411
law 8419
subst 8414 8410 8398 8418 8420
+ 8388 1
+ 694 2825
= 8422 8423
+ 701 5
+ 8425 1
= 8426 8403
all 8427
spec 23 247 2413
spec 8428 694 8429
spec 8424 51 8430
subst 8397 8411 8399 8421 8431
subst 8397 8399 8383 8409 8432
refl 8393
law 8434
subst 8396 8392 8383 8433 8435
+ 8389 1
+ 51 8422
= 8437 8438
+ 2443 1
= 8440 4087
all 8441
spec 23 51 2413
spec 8442 8382 8443
spec 8439 51 8444
subst 8391 8393 8384 8436 8445
s 8383
= 1 8390
+ 8383 0
s 8449
+ 8389 0
s 8451
= 8452 193
add0 8383
law 8454
refl 8450
law 8456
subst 8453 8449 8383 8455 8457
addS 8383 0
law 8459
subst 8391 8450 8447 8458 8460
refl 8387
law 8462
subst 8448 8387 8447 8461 8463
= 8376 1
+ 8398 247
+ 51 701
+ 8467 694
= 8468 1
+ 51 4141
+ 51 7494
= 8471 231
spec 8416 247 8417
refl 8470
law 8474
subst 8472 4141 8382 8473 8475
+ 8467 1
+ 51 2825
= 8477 8478
spec 8442 694 8443
spec 8479 247 8480
subst 8469 8470 8383 8476 8481
+ 1 694
= 8376 8483
= 1103 1
= 1 8412
= 8412 1
+ 694 0
s 8488
+ 701 0
s 8490
= 8491 193
add0 694
law 8493
refl 8489
law 8495
subst 8492 8488 694 8494 8496
addS 694 0
law 8498
subst 8487 8489 929 8497 8499
refl 8410
law 8501
subst 8486 8410 929 8500 8502
subst 8485 8410 8398 8418 8503
refl 8374
law 8505
subst 8484 929 8398 8504 8506
subst 8465 8466 8383 8482 8507
subst 8378 8374 8383 8508 8380
subst 8386 8447 8387 8464 8509
subst 8386 8387 8384 8446 8510
subst 8385 8375 8384 8511 8380
+ 51 247
+ 8398 8513
+ 8467 8398
= 8515 1
+ 694 8513
+ 51 8517
+ 701 8398
+ 51 8519
= 8520 231
= 8519 1
+ 701 231
= 8523 8478
+ 846 8
+ 5 2941
= 8525 8526
all 8527
spec 34 694 2413
spec 8528 51 8529
spec 8524 247 8530
subst 8522 8470 8383 8476 8531
refl 8518
law 8533
subst 8521 8517 8383 8532 8534
spec 8479 8513 8480
subst 8516 8518 8384 8535 8536
+ 8398 248
+ 8467 929
= 8539 8477
= 929 1
+ 247 51
= 1111 8483
spec 15 247 2413
spec 8543 51 8544
= 1 8410
= 8410 1
+ 247 0
s 8548
= 8489 193
add0 247
law 8551
refl 8549
law 8553
subst 8550 8548 247 8552 8554
addS 247 0
law 8556
subst 8547 8549 248 8555 8557
refl 8542
law 8559
subst 8546 8542 248 8558 8560
subst 8541 8542 8513 8545 8561
refl 8538
law 8563
subst 8540 248 8513 8562 8564
+ 1 929
= 7645 8566
refl 7643
law 8568
subst 8567 929 8398 8504 8569
subst 8373 8538 8514 8565 8570
subst 8373 8514 8384 8537 8571
subst 8373 8384 8375 8512 8572
subst 8373 8375 1103 8381 8573
mp 7644 8372 8574
= 269 1632
imp 8576 89
all 8577
imp 8578 89
+ 1637 112
= 17 8580
imp 8581 89
all 8582
imp 8583 89
imp 8584 89
imp 8579 8585
imp 8586 89
imp 8587 89
imp 1630 8588
imp 8589 89
imp 8590 89
imp 385 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
* 1530 112
s 8600
+ 8601 1
= 8602 1782
imp 8603 89
all 8604
imp 8605 89
+ 1787 8600
= 17 8607
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
imp 8606 8612
imp 8613 89
imp 8614 89
imp 1779 8615
imp 8616 89
imp 8617 89
imp 385 8618
imp 8619 89
imp 8620 89
all 8621
imp 8622 89
imp 8623 89
all 8624
imp 8625 89
imp 8599 8626
spec 969 701 2413
spec 8627 17 8628
mp 1428 8629 2413
mp 7642 8575 8630
* 1401 112
s 8632
+ 8633 1
= 8634 1504
imp 8635 89
all 8636
imp 8637 89
+ 1509 8632
= 17 8639
imp 8640 89
all 8641
imp 8642 89
imp 8643 89
imp 8638 8644
imp 8645 89
imp 8646 89
imp 1501 8647
imp 8648 89
imp 8649 89
imp 385 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 6250 8658
spec 969 694 2413
spec 8659 5 8660
mp 1452 8661 2413
mp 7615 8631 8662
* 1268 112
s 8664
+ 8665 1
= 8666 1540
imp 8667 89
all 8668
imp 8669 89
+ 1545 8664
= 17 8671
imp 8672 89
all 8673
imp 8674 89
imp 8675 89
imp 8670 8676
imp 8677 89
imp 8678 89
imp 1537 8679
imp 8680 89
imp 8681 89
imp 385 8682
imp 8683 89
imp 8684 89
all 8685
imp 8686 89
imp 8687 89
all 8688
imp 8689 89
imp 6749 8690
spec 969 247 2413
spec 8691 1 8692
mp 6198 8693 2413
mp 7588 8663 8694
* 7560 1201
* 8696 1808
= 8697 1
* 5 7557
* 8699 127
* 929 8700
* 1201 1
* 8702 112
* 248 8703
+ 8701 8704
* 17 1201
* 8706 247
* 1103 8707
* 7560 5
* 8709 127
* 929 8710
+ 8708 8711
= 8712 1
* 929 17
* 248 17
+ 8714 8715
* 1103 112
* 929 112
+ 8717 8718
= 8719 3914
= 1 846
= 1 8376
subst 8722 8374 701 2413 8506
refl 701
law 8724
subst 8721 701 8374 8723 8725
= 8719 1
+ 6298 6321
+ 17 8728
+ 17 8729
* 8375 17
* 8377 112
= 1 8732
= 8732 1
* 8384 17
+ 51 8389
* 8736 112
= 8737 1
* 8383 17
+ 3026 8739
* 8389 112
+ 3028 8741
= 8742 1
+ 17 8739
+ 112 8741
= 8745 113
= 8741 1
* 8382 17
+ 3026 8748
* 8388 112
+ 3028 8750
= 8751 1
+ 17 8748
+ 112 8750
= 8754 113
= 8750 1
+ 6307 6334
+ 6309 7365
= 8758 1
+ 6298 6334
* 112 694
+ 8761 7365
+ 8761 1
= 8762 8763
refl 8760
law 8765
subst 8764 6334 6321 7370 8766
+ 1 7365
= 8758 8768
refl 8757
law 8770
subst 8769 6307 6298 6315 8771
subst 8759 8760 8728 8767 8772
* 8388 1
+ 6286 6285
= 8774 8775
* 8425 1
+ 6285 59
= 8777 8778
all 8779
spec 80 247 2413
spec 8780 694 8781
spec 8776 17 8782
subst 8756 8757 8728 8773 8783
refl 8753
law 8785
subst 8755 8748 8728 8784 8786
+ 1 8750
= 8751 8788
refl 8749
law 8790
subst 8789 3026 17 3034 8791
subst 8752 8753 8729 8787 8792
* 8389 1
+ 55 8774
= 8794 8795
spec 3050 8382 3051
spec 8796 17 8797
subst 8747 8749 8729 8793 8798
refl 8744
law 8800
subst 8746 8739 8729 8799 8801
+ 1 8741
= 8742 8803
refl 8740
law 8805
subst 8804 3026 17 3034 8806
subst 8743 8744 8730 8802 8807
* 8736 1
+ 55 8794
= 8809 8810
spec 3050 8383 3051
spec 8811 17 8812
subst 8738 8740 8730 8808 8813
= 8732 3055
refl 8731
law 8816
subst 8815 8375 8384 8511 8817
subst 8734 8735 8730 8814 8818
subst 8733 8731 8730 8819 8817
+ 17 6321
+ 17 6298
+ 8821 8822
* 112 701
+ 112 8824
+ 112 8761
+ 8825 8826
= 8827 1
+ 6321 8822
+ 17 8829
+ 8824 8826
+ 112 8831
= 8832 113
= 8831 1
+ 6321 6298
+ 17 8835
+ 8824 8761
+ 112 8837
= 8838 113
+ 8824 1
+ 1 8824
= 8840 8841
spec 15 6321 2413
spec 8842 6298 8843
refl 8836
law 8845
subst 8839 8835 8728 8844 8846
+ 8824 113
+ 112 8840
= 8848 8849
* 127 846
+ 8851 8
+ 8851 1
+ 5 8853
= 8852 8854
all 8855
spec 34 6321 2413
spec 8856 17 8857
spec 8850 6298 8858
subst 8834 8836 8729 8847 8859
refl 8830
law 8861
subst 8833 8829 8729 8860 8862
+ 8825 1
= 8864 8849
+ 3918 1
= 8866 4030
all 8867
spec 23 17 2413
spec 8868 6321 8869
spec 8865 8822 8870
subst 8828 8830 8730 8863 8871
+ 8821 8715
+ 8825 8718
= 8874 8864
= 8718 1
* 8513 17
* 8398 112
= 8878 1
+ 3026 6307
+ 3028 6309
= 8881 1
+ 17 6307
+ 112 6309
= 8884 113
refl 8883
law 8886
subst 8885 6307 6298 6315 8887
+ 1 6309
= 8881 8889
refl 8880
law 8891
subst 8890 3026 17 3034 8892
subst 8882 8883 8822 8888 8893
* 8398 1
+ 55 6286
= 8895 8896
spec 3050 247 3051
spec 8897 17 8898
subst 8879 8880 8822 8894 8899
= 8718 3055
refl 8715
law 8902
subst 8901 248 8513 8562 8903
subst 8876 8877 8822 8900 8904
refl 8873
law 8906
subst 8875 8715 8822 8905 8907
+ 1 8718
= 8719 8909
= 8717 1
* 8398 17
* 8467 112
= 8913 1
+ 3026 6334
+ 3028 7365
= 8916 1
+ 17 6334
+ 112 7365
= 8919 113
refl 8918
law 8921
subst 8920 6334 6321 7370 8922
= 8916 8768
refl 8915
law 8925
subst 8924 3026 17 3034 8926
subst 8917 8918 8821 8923 8927
* 8467 1
+ 55 6285
= 8929 8930
spec 3050 694 3051
spec 8931 17 8932
subst 8914 8915 8821 8928 8933
= 8717 3055
refl 8714
law 8936
subst 8935 929 8398 8504 8937
subst 8911 8912 8821 8934 8938
refl 8716
law 8940
subst 8910 8714 8821 8939 8941
subst 8727 8873 8823 8908 8942
subst 8727 8823 8730 8872 8943
subst 8727 8730 8731 8820 8944
subst 8720 8374 701 8726 8945
* 1103 1
+ 8947 8711
= 8948 8719
= 1 8707
+ 694 248
= 8951 701
imp 5053 1109
imp 2886 6115
imp 8954 89
imp 8955 89
imp 5060 8956
imp 8957 89
imp 8958 89
all 8959
imp 8960 89
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
all 8968
imp 8969 89
imp 5058 8970
imp 8971 89
imp 8953 8972
imp 8973 89
+ 701 929
= 8975 846
* 70 247
= 8977 112
imp 7697 8978
imp 1428 8979
imp 6400 8980
imp 8976 8981
imp 6460 8982
+ 846 1103
= 8984 879
= 2094 127
imp 7825 8986
imp 4206 8987
imp 6589 8988
imp 8985 8989
imp 6563 8990
all 8991
+ 879 1303
= 8993 1117
imp 7961 2531
imp 1193 8995
imp 1156 8996
imp 8994 8997
imp 6699 8998
all 8999
all 9000
imp 1227 1229
imp 5084 9002
imp 2886 9003
imp 5060 9004
imp 6860 9005
all 9006
all 9007
all 9008
imp 6874 1109
imp 6943 1233
imp 9011 89
imp 9012 89
imp 6919 9013
imp 9014 89
imp 9015 89
imp 6883 9016
imp 9017 89
imp 9018 89
all 9019
imp 9020 89
imp 9021 89
all 9022
imp 9023 89
imp 9024 89
all 9025
imp 9026 89
imp 9027 89
all 9028
imp 9029 89
imp 6881 9030
imp 9031 89
imp 9010 9032
imp 9033 89
imp 6436 1333
imp 5253 9035
imp 6412 9036
imp 9034 9037
all 9038
all 9039
all 9040
all 9041
= 6982 694
imp 9043 89
all 9044
imp 9045 89
imp 9046 1109
= 1111 1157
imp 9048 89
all 9049
imp 9050 89
= 1116 5219
imp 7030 1236
imp 9053 89
imp 9054 89
imp 9052 9055
imp 9056 89
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
all 9061
imp 9062 89
imp 9063 89
all 9064
imp 9065 89
imp 9066 89
all 9067
imp 9068 89
imp 9051 9069
imp 9070 89
imp 9047 9071
imp 9072 89
= 1258 1128
imp 6509 1334
imp 9074 9075
imp 9073 9076
all 9077
all 9078
all 9079
all 9080
all 9081
spec 1343 701 2413
spec 9082 694 9083
spec 9042 127 9084
spec 9009 248 9085
spec 9001 17 9086
spec 8992 5 9087
spec 8983 7557 9088
mp 8974 9089 2413
= 8975 1
subst 8722 8374 8383 8508 8506
= 8975 2825
refl 8951
law 9094
subst 9093 248 8513 8562 9095
subst 9091 8517 8383 8532 9096
subst 9091 8383 8374 9092 9097
subst 9091 8374 701 2413 9098
mp 8952 9090 9099
mp 1428 9100 2413
mp 1452 9101 2413
mp 7588 9102 8694
refl 8700
law 9104
subst 8950 8700 17 9103 9105
* 929 1
+ 8717 9107
= 9108 8719
= 1 8710
= 8374 701
imp 5112 2327
imp 5143 2535
imp 9113 89
imp 9114 89
imp 2886 9115
imp 9116 89
imp 9117 89
imp 5119 9118
imp 9119 89
imp 9120 89
all 9121
imp 9122 89
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
all 9127
imp 9128 89
imp 9129 89
all 9130
imp 9131 89
imp 5117 9132
imp 9133 89
imp 9112 9134
imp 9135 89
= 5208 1303
imp 9137 89
all 9138
imp 9139 89
imp 9140 1109
= 2840 879
imp 9142 89
all 9143
imp 9144 89
= 7711 1165
imp 7736 1233
imp 9147 89
imp 9148 89
imp 5253 9149
imp 9150 89
imp 9151 89
imp 9146 9152
imp 9153 89
imp 9154 89
all 9155
imp 9156 89
imp 9157 89
all 9158
imp 9159 89
imp 9160 89
all 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9145 9166
imp 9167 89
imp 9141 9168
imp 9169 89
= 8376 846
* 7698 127
= 9172 112
imp 6749 9173
imp 7642 9174
imp 6400 9175
imp 9171 9176
imp 9170 9177
= 6461 1268
imp 9179 89
all 9180
imp 9181 89
imp 9182 2648
= 5208 1117
imp 9184 89
all 9185
imp 9186 89
= 7838 1128
imp 7898 2684
imp 9189 89
imp 9190 89
imp 6509 9191
imp 9192 89
imp 9193 89
imp 9188 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 9205 89
all 9206
imp 9207 89
imp 9187 9208
imp 9209 89
imp 9183 9210
imp 9211 89
+ 1303 701
= 9213 879
= 1453 127
imp 6250 9215
imp 4302 9216
imp 6589 9217
imp 9214 9218
imp 9212 9219
all 9220
= 6597 1401
imp 9222 89
all 9223
imp 9224 89
imp 9225 6466
= 6461 1260
imp 9227 89
all 9228
imp 9229 89
= 7973 1157
imp 8033 6539
imp 9232 89
imp 9233 89
imp 6645 9234
imp 9235 89
imp 9236 89
imp 9231 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
all 9249
imp 9250 89
imp 9230 9251
imp 9252 89
imp 9226 9253
imp 9254 89
+ 1268 846
= 9256 1117
imp 8599 2095
imp 4427 9258
imp 1156 9259
imp 9257 9260
imp 9255 9261
all 9262
all 9263
= 6757 1530
imp 9265 89
all 9266
imp 9267 89
imp 9268 6602
= 6597 1165
imp 9270 89
all 9271
imp 9272 89
= 8083 1119
imp 8143 6675
imp 9275 89
imp 9276 89
imp 6806 9277
imp 9278 89
imp 9279 89
imp 9274 9280
imp 9281 89
imp 9282 89
all 9283
imp 9284 89
imp 9285 89
all 9286
imp 9287 89
imp 9288 89
all 9289
imp 9290 89
imp 9291 89
all 9292
imp 9293 89
imp 9273 9294
imp 9295 89
imp 9269 9296
imp 9297 89
imp 1227 2531
imp 5143 9299
imp 2886 9300
imp 5119 9301
imp 9298 9302
all 9303
all 9304
all 9305
= 6870 1166
imp 9307 89
all 9308
imp 9309 89
imp 9310 1109
= 6757 1128
imp 9312 89
all 9313
imp 9314 89
= 8193 2851
imp 6919 8256
imp 9317 89
imp 9318 89
imp 9316 9319
imp 9320 89
imp 9321 89
all 9322
imp 9323 89
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
all 9328
imp 9329 89
imp 9330 89
all 9331
imp 9332 89
imp 9315 9333
imp 9334 89
imp 9311 9335
imp 9336 89
imp 7736 1333
imp 5253 9338
imp 9146 9339
imp 9337 9340
all 9341
all 9342
all 9343
all 9344
spec 9082 929 9083
spec 9345 112 9346
spec 9306 247 9347
spec 9264 17 9348
spec 9221 1201 9349
spec 9178 1 9350
mp 9136 9351 2413
mp 9111 9352 2413
mp 1428 9353 2413
mp 7615 9354 8662
mp 6198 9355 2413
refl 8703
law 9357
subst 9110 8703 17 9356 9358
subst 9109 17 8703 9359 8941
subst 8949 17 8700 9106 9360
subst 8713 8716 7560 8946 9361
* 1 3956
* 112 247
* 5 9364
* 1 9365
* 247 694
* 112 9367
* 5 9368
* 1 9369
* 5 8761
* 1 9371
* 5 127
* 1 9373
* 127 247
* 5 9375
* 1 9376
* 127 9367
* 5 9378
* 1 9379
* 127 694
* 5 9381
* 1 9382
+ 9380 9383
+ 9377 9384
+ 9374 9385
+ 9372 9386
+ 9370 9387
+ 9366 9388
+ 9363 9389
= 1 8712
+ 9370 9372
+ 9366 9392
+ 9363 9393
+ 9386 9394
* 17 9367
* 5 9396
* 694 701
* 247 9398
* 17 9399
* 5 9400
* 247 701
* 17 9402
* 5 9403
+ 9401 9404
+ 9397 9405
+ 6299 9406
* 5 4769
* 17 9381
* 5 9409
* 127 9398
* 17 9411
* 5 9412
* 127 701
* 17 9414
* 5 9415
+ 9413 9416
+ 9410 9417
+ 9408 9418
+ 9407 9419
= 9420 1
+ 9372 9385
+ 9370 9422
+ 9366 9423
+ 9363 9424
+ 9374 9425
+ 9416 9406
+ 9413 9427
+ 9410 9428
+ 9408 9429
+ 6299 9430
= 9431 1
+ 9374 9424
+ 9363 9433
+ 6299 9429
+ 9408 9435
+ 9408 1
= 9436 9437
= 9435 1
+ 9374 9423
+ 9366 9440
+ 6299 9428
+ 9410 9442
+ 9410 1
= 9443 9444
= 9442 1
+ 9374 9422
+ 9370 9447
+ 6299 9427
+ 9413 9449
+ 9413 1
= 9450 9451
+ 9416 1
+ 6299 9453
+ 6299 1
+ 9416 9455
= 9454 9456
* 17 8761
+ 9458 8
+ 9458 1
+ 5 9460
= 9459 9461
all 9462
spec 34 9374 2413
spec 9463 9372 9464
spec 9457 9385 9465
refl 9448
law 9467
subst 9452 9447 9387 9466 9468
+ 6299 9451
+ 9413 9455
= 9470 9471
spec 9463 9370 9464
spec 9472 9422 9473
subst 9446 9448 9388 9469 9474
refl 9441
law 9476
subst 9445 9440 9388 9475 9477
+ 6299 9444
+ 9410 9455
= 9479 9480
spec 9463 9366 9464
spec 9481 9423 9482
subst 9439 9441 9389 9478 9483
refl 9434
law 9485
subst 9438 9433 9389 9484 9486
+ 6299 9437
+ 9408 9455
= 9488 9489
spec 9463 9363 9464
spec 9490 9424 9491
subst 9432 9434 9390 9487 9492
+ 9385 9394
+ 9374 9494
+ 9406 9419
+ 6299 9496
= 9497 9455
= 9496 1
+ 9372 9384
+ 9370 9500
+ 9366 9501
+ 9363 9502
+ 9377 9503
+ 9416 9405
+ 9413 9505
+ 9410 9506
+ 9408 9507
+ 9397 9508
= 9509 1
+ 9377 9502
+ 9363 9511
+ 9397 9507
+ 9408 9513
= 9514 9437
= 9513 1
+ 9377 9501
+ 9366 9517
+ 9397 9506
+ 9410 9519
= 9520 9444
= 9519 1
+ 9377 9500
+ 9370 9523
+ 9397 9505
+ 9413 9525
= 9526 9451
+ 9397 9453
+ 9397 1
+ 9416 9529
= 9528 9530
* 112 9398
* 17 9532
+ 9533 8
+ 9533 1
+ 5 9535
= 9534 9536
all 9537
spec 34 9377 2413
spec 9538 9372 9539
spec 9531 9384 9540
refl 9524
law 9542
subst 9527 9523 9422 9541 9543
+ 9397 9451
+ 9413 9529
= 9545 9546
spec 9538 9370 9539
spec 9547 9500 9548
subst 9522 9524 9423 9544 9549
refl 9518
law 9551
subst 9521 9517 9423 9550 9552
+ 9397 9444
+ 9410 9529
= 9554 9555
spec 9538 9366 9539
spec 9556 9501 9557
subst 9516 9518 9424 9553 9558
refl 9512
law 9560
subst 9515 9511 9424 9559 9561
+ 9397 9437
+ 9408 9529
= 9563 9564
spec 9538 9363 9539
spec 9565 9502 9566
subst 9510 9512 9425 9562 9567
+ 9384 9394
+ 9377 9569
+ 9405 9419
+ 9397 9571
= 9572 9529
= 9571 1
+ 9372 9383
+ 9370 9575
+ 9366 9576
+ 9363 9577
+ 9380 9578
+ 9416 9404
+ 9413 9580
+ 9410 9581
+ 9408 9582
+ 9401 9583
= 9584 1
+ 9380 9577
+ 9363 9586
+ 9401 9582
+ 9408 9588
= 9589 9437
= 9588 1
+ 9380 9576
+ 9366 9592
+ 9401 9581
+ 9410 9594
= 9595 9444
= 9594 1
+ 9380 9575
+ 9370 9598
+ 9401 9580
+ 9413 9600
= 9601 9451
+ 9401 9453
+ 9401 1
+ 9416 9604
= 9603 9605
* 701 846
* 694 9607
* 112 9608
* 17 9609
+ 9610 8
+ 9610 1
+ 5 9612
= 9611 9613
all 9614
spec 34 9380 2413
spec 9615 9372 9616
spec 9606 9383 9617
refl 9599
law 9619
subst 9602 9598 9500 9618 9620
+ 9401 9451
+ 9413 9604
= 9622 9623
spec 9615 9370 9616
spec 9624 9575 9625
subst 9597 9599 9501 9621 9626
refl 9593
law 9628
subst 9596 9592 9501 9627 9629
+ 9401 9444
+ 9410 9604
= 9631 9632
spec 9615 9366 9616
spec 9633 9576 9634
subst 9591 9593 9502 9630 9635
refl 9587
law 9637
subst 9590 9586 9502 9636 9638
+ 9401 9437
+ 9408 9604
= 9640 9641
spec 9615 9363 9616
spec 9642 9577 9643
subst 9585 9587 9503 9639 9644
+ 9383 9394
+ 9380 9646
+ 9404 9419
+ 9401 9648
= 9649 9604
= 9648 1
+ 9383 9393
+ 9363 9652
+ 9404 9418
+ 9408 9654
= 9655 9437
= 9654 1
+ 9383 9392
+ 9366 9658
+ 9404 9417
+ 9410 9660
= 9661 9444
= 9660 1
+ 9383 9372
+ 9370 9664
+ 9404 9416
+ 9413 9666
= 9667 9451
+ 9404 1
+ 1 9404
= 9669 9670
spec 15 9383 2413
spec 9671 9372 9672
refl 9665
law 9674
subst 9668 9664 9575 9673 9675
+ 9404 9451
+ 9413 9669
= 9677 9678
* 694 846
* 112 9680
* 17 9681
+ 9682 8
+ 9682 1
+ 5 9684
= 9683 9685
all 9686
spec 34 9383 2413
spec 9687 9370 9688
spec 9679 9372 9689
subst 9663 9665 9576 9676 9690
refl 9659
law 9692
subst 9662 9658 9576 9691 9693
+ 9404 9444
+ 9410 9669
= 9695 9696
spec 9687 9366 9688
spec 9697 9392 9698
subst 9657 9659 9577 9694 9699
refl 9653
law 9701
subst 9656 9652 9577 9700 9702
+ 9404 9437
+ 9408 9669
= 9704 9705
spec 9687 9363 9688
spec 9706 9393 9707
subst 9651 9653 9578 9703 9708
refl 9647
law 9710
subst 9650 9646 9578 9709 9711
+ 9405 1
+ 9401 9669
= 9713 9714
+ 9610 5
+ 9716 1
= 9717 9611
all 9718
spec 23 9380 2413
spec 9719 9383 9720
spec 9715 9394 9721
subst 9574 9647 9579 9712 9722
subst 9574 9579 9503 9645 9723
refl 9570
law 9725
subst 9573 9569 9503 9724 9726
+ 9406 1
+ 9397 9713
= 9728 9729
+ 9533 5
+ 9731 1
= 9732 9534
all 9733
spec 23 9377 2413
spec 9734 9384 9735
spec 9730 9394 9736
subst 9499 9570 9504 9727 9737
subst 9499 9504 9425 9568 9738
refl 9495
law 9740
subst 9498 9494 9425 9739 9741
+ 9407 1
+ 6299 9728
= 9743 9744
+ 9458 5
+ 9746 1
= 9747 9459
all 9748
spec 23 9374 2413
spec 9749 9385 9750
spec 9745 9394 9751
subst 9421 9495 9426 9742 9752
subst 9421 9426 9390 9493 9753
+ 9386 8704
+ 9407 8711
= 9756 9743
= 8711 1
+ 9363 9372
* 8513 9759
+ 9408 9416
* 8398 9761
= 9762 1
+ 9366 9370
+ 9759 9764
+ 9410 9413
+ 9761 9766
= 9767 1
+ 9372 9764
+ 9363 9769
+ 9416 9766
+ 9408 9771
= 9772 9437
= 9771 1
+ 9372 9370
+ 9366 9775
+ 9416 9413
+ 9410 9777
= 9778 9444
+ 1 9416
= 9453 9780
spec 15 9372 2413
spec 9781 9370 9782
refl 9776
law 9784
subst 9779 9775 9392 9783 9785
+ 9416 9444
+ 9410 9453
= 9787 9788
* 247 846
* 112 9790
* 17 9791
+ 9792 8
+ 9792 1
+ 5 9794
= 9793 9795
all 9796
spec 34 9372 2413
spec 9797 9366 9798
spec 9789 9370 9799
subst 9774 9776 9393 9786 9800
refl 9770
law 9802
subst 9773 9769 9393 9801 9803
+ 9761 1
+ 9408 9453
= 9805 9806
* 17 9364
+ 9808 5
+ 9809 1
+ 9808 8
= 9810 9811
all 9812
spec 23 9363 2413
spec 9813 9372 9814
spec 9807 9764 9815
subst 9768 9770 9394 9804 9816
* 51 9759
* 247 9759
+ 9818 9819
* 51 9761
* 694 9761
+ 9821 9822
= 9823 1
+ 9759 9819
+ 9761 9822
= 9826 9805
= 9822 1
* 247 9363
* 247 9372
+ 9829 9830
* 694 9408
* 694 9416
+ 9832 9833
= 9834 1
+ 9366 9830
+ 9410 9833
= 9837 9444
= 9833 1
* 247 9371
* 1 9840
* 694 9415
* 5 9842
= 9843 59
= 9842 1
* 247 8761
* 5 9846
* 694 9414
* 17 9848
= 9849 70
= 9848 1
* 9364 694
* 9381 1
* 127 6286
= 9853 9854
* 6332 1
* 247 59
= 9856 9857
all 9858
spec 86 112 2413
spec 9859 247 9860
spec 9855 694 9861
* 2331 694
* 2360 701
= 9864 7354
spec 6313 112 6314
refl 9863
law 9867
subst 9865 2331 9364 9866 9868
= 1 9864
* 2360 1
* 694 2638
= 9871 9872
spec 6349 112 6350
spec 9873 694 9874
subst 9870 9863 9846 9875 9868
subst 9851 9863 9852 9869 9876
subst 9851 9852 9368 9862 9877
refl 9847
law 9879
subst 9850 9846 9368 9878 9880
* 6319 8761
spec 6324 8761 6330
* 6332 8761
* 6334 9414
* 1 9414
= 9885 9886
refl 9884
law 9888
subst 9887 6332 6319 6337 9889
= 1 9885
spec 6344 8761 6351
subst 9891 9884 9840 9892 9889
subst 9845 9884 9882 9890 9893
subst 9845 9882 9847 9883 9894
subst 9845 9847 9369 9881 9895
refl 9841
law 9897
subst 9844 9840 9369 9896 9898
* 1 247
* 9900 9371
* 7374 1
* 5 6286
= 9902 9903
spec 86 1 2413
spec 85 247 9905
spec 9904 9371 9906
* 2753 9371
* 7382 9415
* 1 9415
= 9909 9910
spec 6313 1 6314
refl 9908
law 9913
subst 9911 2753 9900 9912 9914
= 1 9909
* 7382 1
* 694 59
= 9917 9918
spec 6349 1 6350
spec 9919 9371 9920
subst 9916 9908 9830 9921 9914
subst 9839 9908 9901 9915 9922
subst 9839 9901 9841 9907 9923
subst 9839 9841 9370 9899 9924
refl 9836
law 9926
subst 9838 9830 9370 9925 9927
+ 1 9833
= 9834 9929
= 9832 1
* 247 3956
* 1 9932
* 694 4769
* 5 9934
= 9935 59
= 9934 1
* 5 2331
* 17 2360
= 9939 70
refl 9938
law 9941
subst 9940 2331 9364 9866 9942
* 6319 112
spec 6324 112 6330
* 6332 112
* 6334 127
= 9947 4049
refl 9946
law 9949
subst 9948 6332 6319 6337 9950
= 1 9947
spec 6344 112 6351
subst 9952 9946 9932 9953 9950
subst 9937 9946 9944 9951 9954
subst 9937 9944 9938 9945 9955
subst 9937 9938 9365 9943 9956
refl 9933
law 9958
subst 9936 9932 9365 9957 9959
* 9900 3956
spec 9904 3956 9906
* 2753 3956
* 7382 4769
* 1 4769
= 9964 9965
refl 9963
law 9967
subst 9966 2753 9900 9912 9968
= 1 9964
spec 9919 3956 9920
subst 9970 9963 9829 9971 9968
subst 9931 9963 9961 9969 9972
subst 9931 9961 9933 9962 9973
subst 9931 9933 9366 9960 9974
refl 9831
law 9976
subst 9930 9829 9366 9975 9977
subst 9835 9836 9764 9928 9978
* 694 9437
+ 9832 6286
= 9980 9981
* 701 8
+ 6345 6285
= 9983 9984
all 9985
spec 74 247 2413
spec 9986 9363 9987
spec 9982 9372 9988
subst 9828 9831 9764 9979 9989
refl 9825
law 9991
subst 9827 9819 9764 9990 9992
+ 1 9822
= 9823 9994
= 9821 1
* 51 9363
* 51 9372
+ 9997 9998
* 51 9408
* 51 9416
+ 10000 10001
= 10002 1
+ 9363 9998
+ 9408 10001
= 10005 9437
spec 56 9372 2413
refl 10004
law 10008
subst 10006 9998 9372 10007 10009
+ 1 10001
= 10002 10011
spec 56 9363 2413
refl 9999
law 10014
subst 10012 9997 9363 10013 10015
subst 10003 10004 9759 10010 10016
* 51 9437
+ 10000 55
= 10018 10019
* 51 8
+ 371 55
= 10021 10022
all 10023
spec 74 51 2413
spec 10024 9363 10025
spec 10020 9372 10026
subst 9996 9999 9759 10017 10027
refl 9820
law 10029
subst 9995 9818 9759 10028 10030
subst 9824 9825 9765 9993 10031
spec 8897 9759 8898
subst 9763 9820 9765 10032 10033
subst 9763 9765 9394 9817 10034
* 8513 8703
* 8398 8710
= 10037 8895
= 8710 1
* 1 7374
+ 64 10040
* 10041 112
* 5 7376
+ 6303 10043
* 10044 127
= 10045 1
* 64 112
* 10040 112
+ 10047 10048
* 6303 127
* 10043 127
+ 10050 10051
= 10052 1
+ 9363 10048
+ 9408 10051
= 10055 9437
= 10051 1
* 7374 112
* 1 10058
* 7376 127
* 5 10060
= 10061 59
= 10060 1
* 5 6309
* 701 127
* 17 10065
= 10066 70
spec 7368 112 7369
refl 10064
law 10069
subst 10067 6309 8761 10068 10070
spec 7379 112 7380
subst 10063 10064 9371 10071 10072
refl 10059
law 10074
subst 10062 10058 9371 10073 10075
* 10043 1
* 5 7377
= 10077 10078
spec 85 7374 9905
spec 10079 112 10080
subst 10057 10059 9372 10076 10081
refl 10054
law 10083
subst 10056 10048 9372 10082 10084
+ 1 10051
= 10052 10086
* 6303 1
* 5 70
= 10088 10089
spec 85 5 9905
spec 10090 112 10091
refl 10049
law 10093
subst 10087 10047 9363 10092 10094
subst 10053 10054 9759 10085 10095
* 10044 1
+ 10088 10077
= 10097 10098
+ 3950 5
* 10100 1
+ 6365 59
= 10101 10102
all 10103
spec 80 64 2413
spec 10104 10040 10105
spec 10099 112 10106
subst 10046 10049 9759 10096 10107
= 8710 4049
= 8709 1
+ 5 7374
* 10111 1
+ 17 7376
* 10113 5
= 10114 1
+ 59 9902
* 7376 5
+ 69 10117
= 10118 1
+ 64 9902
+ 6303 10117
+ 6303 1
= 10121 10122
= 10117 1
* 5 6312
* 5 701
* 17 10126
= 10127 1
* 64 694
spec 10090 694 10091
* 69 701
= 10131 7354
= 70 3949
spec 66 5 2413
spec 10133 1 10134
refl 2094
law 10136
subst 10132 59 64 10135 10137
= 1 10131
spec 6328 1 6329
spec 84 694 10140
subst 10139 2094 10125 10141 10137
subst 10128 2094 10129 10138 10142
subst 10128 10129 10040 10130 10143
* 17 6345
= 10145 70
spec 7368 1 7369
refl 9903
law 10148
subst 10146 6286 6312 10147 10149
spec 7379 1 7380
subst 10124 9903 10125 10150 10151
subst 10124 10125 10040 10144 10152
refl 10120
law 10154
subst 10123 9902 10040 10153 10155
+ 1 10117
= 10118 10157
refl 10116
law 10159
subst 10158 59 64 10135 10160
subst 10119 10120 10041 10156 10161
* 10113 1
+ 70 7377
= 10163 10164
spec 4825 7374 4826
spec 10165 1 10166
subst 10115 10116 10041 10162 10167
= 8709 64
= 7560 1
* 8398 5
* 8467 17
= 10172 1
+ 371 7382
+ 3026 7384
= 10175 1
+ 5 7382
+ 17 7384
= 10178 25
refl 10177
law 10180
subst 10179 7382 7374 7387 10181
+ 1 7384
= 10175 10183
spec 56 5 2413
refl 10174
law 10186
subst 10184 371 5 10185 10187
subst 10176 10177 10111 10182 10188
spec 8931 5 8932
subst 10173 10174 10111 10189 10190
= 7560 3949
refl 1201
law 10193
subst 10192 929 8398 8504 10194
subst 10170 10171 10111 10191 10195
refl 8702
law 10197
subst 10169 1201 10111 10196 10198
subst 10110 10112 10041 10168 10199
subst 10109 8702 10041 10200 9358
subst 10039 10042 9759 10108 10201
refl 10036
law 10203
subst 10038 8703 9759 10202 10204
* 1 8710
= 8711 10206
refl 8704
law 10208
subst 10207 248 8513 8562 10209
subst 9758 10036 9760 10205 10210
subst 9758 9760 9394 10035 10211
refl 9755
law 10213
subst 9757 8704 9394 10212 10214
+ 1 8711
= 8712 10216
= 8708 1
+ 9374 9377
* 8398 10219
+ 6299 9397
* 8467 10221
= 10222 1
+ 10219 9384
+ 10221 1
+ 6299 9529
= 10225 10226
spec 9749 9377 9750
spec 10227 9384 10228
* 51 10219
* 694 10219
+ 10230 10231
* 51 10221
* 701 10221
+ 10233 10234
= 10235 1
+ 10219 10231
+ 10221 10234
= 10238 10225
= 10234 1
+ 9383 9380
spec 9671 9380 9672
* 694 9374
* 694 9377
+ 10243 10244
* 701 6299
* 701 9397
+ 10246 10247
= 10248 1
+ 9383 10244
+ 9404 10247
= 10251 9669
= 10247 1
* 694 9376
* 1 10254
* 701 9396
* 5 10256
= 10257 59
= 10256 1
* 694 9375
* 5 10260
* 701 9367
* 17 10262
= 10263 70
= 10262 1
* 694 247
* 127 10266
* 701 694
* 247 10268
= 10269 2753
spec 7368 247 7369
refl 10267
law 10272
subst 10270 10266 9367 10271 10273
* 9381 247
* 9402 1
* 247 6285
= 10276 10277
all 9919
spec 86 127 2413
spec 10279 694 10280
spec 10278 247 10281
* 2360 247
* 2386 694
= 10284 6312
spec 7368 127 7369
refl 10283
law 10287
subst 10285 2360 9381 10286 10288
= 1 10284
* 2386 1
* 701 2753
= 10291 10292
spec 7399 127 7400
spec 10293 247 10294
subst 10290 10283 10260 10295 10288
subst 10265 10283 10275 10289 10296
subst 10265 10275 10267 10282 10297
subst 10265 10267 9378 10274 10298
refl 10261
law 10300
subst 10264 10260 9378 10299 10301
* 7374 9375
spec 7379 9375 7380
* 7382 9375
* 7384 9367
* 1 9367
= 10306 10307
refl 10305
law 10309
subst 10308 7382 7374 7387 10310
= 1 10306
spec 7394 9375 7401
subst 10312 10305 10254 10313 10310
subst 10259 10305 10303 10311 10314
subst 10259 10303 10261 10304 10315
subst 10259 10261 9379 10302 10316
refl 10255
law 10318
subst 10258 10254 9379 10317 10319
* 6312 9376
* 10126 1
* 5 6285
= 10322 10323
spec 85 694 9905
spec 10324 9376 10325
* 6286 9376
* 6345 9396
* 1 9396
= 10328 10329
refl 10327
law 10331
subst 10330 6286 6312 10147 10332
= 1 10328
spec 7399 1 7400
spec 6348 9376 10335
subst 10334 10327 10244 10336 10332
subst 10253 10327 10321 10333 10337
subst 10253 10321 10255 10326 10338
subst 10253 10255 9380 10320 10339
refl 10250
law 10341
subst 10252 10244 9380 10340 10342
+ 1 10247
= 10248 10344
= 10246 1
* 694 9373
* 1 10347
* 701 6298
* 5 10349
= 10350 59
= 10349 1
* 5 2360
* 17 2386
= 10354 70
refl 10353
law 10356
subst 10355 2360 9381 10286 10357
* 7374 127
spec 7379 127 7380
* 7382 127
* 7384 247
= 10362 9900
refl 10361
law 10364
subst 10363 7382 7374 7387 10365
= 1 10362
spec 7394 127 7401
subst 10367 10361 10347 10368 10365
subst 10352 10361 10359 10366 10369
subst 10352 10359 10353 10360 10370
subst 10352 10353 9382 10358 10371
refl 10348
law 10373
subst 10351 10347 9382 10372 10374
* 6312 9373
spec 10324 9373 10325
* 6286 9373
* 6345 6298
* 1 6298
= 10379 10380
refl 10378
law 10382
subst 10381 6286 6312 10147 10383
= 1 10379
spec 6348 9373 10335
subst 10385 10378 10243 10386 10383
subst 10346 10378 10376 10384 10387
subst 10346 10376 10348 10377 10388
subst 10346 10348 9383 10375 10389
refl 10245
law 10391
subst 10345 10243 9383 10390 10392
subst 10249 10250 10241 10343 10393
* 701 9455
+ 10246 6285
= 10395 10396
* 846 8
* 846 1
+ 7395 10399
= 10398 10400
all 10401
spec 74 694 2413
spec 10402 9374 10403
spec 10397 9377 10404
subst 10240 10245 10241 10394 10405
subst 10240 10241 9384 10242 10406
refl 10237
law 10408
subst 10239 10231 9384 10407 10409
+ 1 10234
= 10235 10411
= 10233 1
* 51 9374
* 51 9377
+ 10414 10415
* 51 6299
* 51 9397
+ 10417 10418
= 10419 1
+ 9374 10415
+ 6299 10418
= 10422 9455
spec 56 9377 2413
refl 10421
law 10425
subst 10423 10415 9377 10424 10426
+ 1 10418
= 10419 10428
spec 56 9374 2413
refl 10416
law 10431
subst 10429 10414 9374 10430 10432
subst 10420 10421 10219 10427 10433
* 51 9455
+ 10417 55
= 10435 10436
spec 10024 9374 10025
spec 10437 9377 10438
subst 10413 10416 10219 10434 10439
refl 10232
law 10441
subst 10412 10230 10219 10440 10442
subst 10236 10237 10224 10410 10443
spec 8931 10219 8932
subst 10223 10232 10224 10444 10445
subst 10223 10224 9386 10229 10446
* 8398 8700
* 8467 8707
= 10449 8929
= 8707 1
* 1 6319
+ 64 10452
* 10453 127
+ 6303 7350
* 10455 247
= 10456 1
* 64 127
* 10452 127
+ 10458 10459
* 7350 247
+ 6364 10461
= 10462 1
+ 9374 10459
+ 6299 10461
= 10465 9455
= 10461 1
* 6319 127
* 1 10468
* 6321 247
* 5 10470
= 10471 59
= 10470 1
* 247 127
* 5 10474
* 17 10266
= 10476 70
spec 6313 127 6314
refl 10475
law 10479
subst 10477 10474 9375 10478 10480
spec 6324 127 6330
subst 10473 10475 9376 10481 10482
refl 10469
law 10484
subst 10472 10468 9376 10483 10485
* 7350 1
* 5 6322
= 10487 10488
spec 85 6319 9905
spec 10489 127 10490
subst 10467 10469 9377 10486 10491
refl 10464
law 10493
subst 10466 10459 9377 10492 10494
+ 1 10461
= 10462 10496
spec 10090 127 10091
refl 10460
law 10499
subst 10497 10458 9374 10498 10500
subst 10463 10464 10219 10495 10501
* 10455 1
+ 10088 10487
= 10503 10504
spec 10104 10452 10105
spec 10505 127 10506
subst 10457 10460 10219 10502 10507
= 8707 9900
= 8706 1
+ 1 9900
* 5 10511
* 17 10111
= 10513 1
* 5 9900
+ 59 10515
* 17 7374
+ 69 10517
= 10518 1
+ 64 10515
+ 6303 10517
= 10521 10122
= 10517 1
* 64 247
spec 10090 247 10091
= 6290 6312
refl 1453
law 10527
subst 10526 59 64 10135 10528
= 1 6290
spec 84 247 10140
subst 10530 1453 10515 10531 10528
subst 10523 1453 10524 10529 10532
subst 10523 10524 10452 10525 10533
refl 10520
law 10535
subst 10522 10515 10452 10534 10536
+ 1 10517
= 10518 10538
refl 10516
law 10540
subst 10539 59 64 10135 10541
subst 10519 10520 10453 10537 10542
spec 4810 1 4811
spec 72 9900 10544
subst 10514 10516 10453 10543 10545
= 8706 70
= 1201 1
* 8513 1
= 10171 1
+ 55 2753
= 10174 1
+ 1 2753
= 10177 8
refl 10553
law 10555
subst 10554 2753 9900 9912 10556
+ 1 7382
= 10174 10558
refl 10551
law 10560
subst 10559 55 1 3872 10561
subst 10552 10553 10511 10557 10562
spec 8897 1 8898
subst 10550 10551 10511 10563 10564
= 1201 64
refl 7557
law 10567
subst 10566 248 8513 8562 10568
subst 10548 10549 10511 10565 10569
refl 8699
law 10571
subst 10547 7557 10511 10570 10572
subst 10510 10512 10453 10546 10573
subst 10509 8699 10453 10574 9105
subst 10451 10454 10219 10508 10575
refl 10448
law 10577
subst 10450 8700 10219 10576 10578
* 1 8707
= 8708 10580
refl 8701
law 10582
subst 10581 929 8398 8504 10583
subst 10218 10448 10220 10579 10584
subst 10218 10220 9386 10447 10585
refl 8705
law 10587
subst 10217 8701 9386 10586 10588
subst 8713 9755 9395 10215 10589
subst 8713 9395 9390 9754 10590
subst 9391 8705 9390 10591 10588
* 5 9367
* 1 10593
+ 10594 10040
+ 10452 10595
+ 64 10596
+ 112 127
* 10597 10598
* 17 9398
* 5 10600
+ 10601 10043
+ 7350 10602
+ 6303 10603
+ 127 247
* 10604 10605
= 10606 1
+ 9363 9374
+ 10608 9424
+ 9408 6299
+ 10610 9429
= 10611 1
+ 10610 1
= 10613 9489
spec 9813 9374 9814
spec 10614 9424 10615
subst 10612 9434 9390 9487 10616
* 64 10598
* 10596 10598
+ 10618 10619
* 6303 10605
* 10603 10605
+ 10621 10622
= 10623 1
+ 10608 10619
+ 10610 10622
= 10626 10613
= 10622 1
+ 9366 9377
+ 10629 9501
+ 9410 9397
+ 10631 9506
= 10632 1
+ 10631 1
= 10634 9555
* 112 9402
* 17 10636
+ 10637 5
+ 10638 1
+ 10637 8
= 10639 10640
all 10641
spec 23 9366 2413
spec 10642 9377 10643
spec 10635 9501 10644
subst 10633 9518 9424 9553 10645
* 10452 10598
* 10595 10598
+ 10647 10648
* 7350 10605
* 10602 10605
+ 10650 10651
= 10652 1
+ 10629 10648
+ 10631 10651
= 10655 10634
= 10651 1
+ 9370 9380
+ 10658 9575
+ 9413 9401
+ 10660 9580
= 10661 1
+ 10660 1
= 10663 9623
* 247 9607
* 112 10665
* 17 10666
+ 10667 5
+ 10668 1
+ 10667 8
= 10669 10670
all 10671
spec 23 9370 2413
spec 10672 9380 10673
spec 10664 9575 10674
subst 10662 9599 9501 9621 10675
* 10594 10598
* 10040 10598
+ 10677 10678
* 10601 10605
* 10043 10605
+ 10680 10681
= 10682 1
+ 10658 10678
+ 10660 10681
= 10685 10663
= 10681 1
* 10040 127
+ 10048 10688
* 10043 247
+ 10051 10690
= 10691 1
+ 9372 10688
+ 9416 10690
= 10694 9453
= 10690 1
* 1 10359
* 7376 247
* 5 10698
= 10699 59
= 10698 1
subst 10701 10353 9382 10358 10360
refl 10697
law 10703
subst 10700 10359 9382 10702 10704
spec 10079 127 10080
subst 10696 10697 9383 10705 10706
refl 10693
law 10708
subst 10695 10688 9383 10707 10709
+ 1 10690
= 10691 10711
refl 10689
law 10713
subst 10712 10048 9372 10082 10714
subst 10692 10693 9575 10710 10715
* 10043 128
+ 10051 10077
= 10717 10718
* 112 846
* 17 10720
* 10721 8
* 10721 5
* 10721 1
+ 10723 10724
= 10722 10725
all 10726
spec 74 10040 2413
spec 10727 112 10728
spec 10719 127 10729
subst 10687 10689 9575 10716 10730
refl 10684
law 10732
subst 10686 10678 9575 10731 10733
+ 1 10681
= 10682 10735
= 10680 1
* 10594 112
* 10594 127
+ 10738 10739
* 10601 127
* 10601 247
+ 10741 10742
= 10743 1
+ 9370 10739
+ 9413 10742
= 10746 9451
= 10742 1
* 10593 127
* 1 10749
* 10600 247
* 5 10751
= 10752 59
= 10751 1
* 9367 127
* 5 10755
* 9398 247
* 17 10757
= 10758 70
= 10757 1
* 247 9381
* 694 9402
= 10762 1
* 9375 694
* 9367 1
* 247 6286
= 10765 10766
spec 10279 247 10280
spec 10767 694 10768
* 10474 694
* 10266 701
= 10771 7354
refl 10770
law 10773
subst 10772 10474 9375 10478 10774
= 1 10771
* 10266 1
* 694 2753
= 10777 10778
spec 6349 127 6350
spec 10779 694 10780
subst 10776 10770 10761 10781 10774
subst 10763 10770 10764 10775 10782
subst 10763 10764 9378 10769 10783
* 247 2360
* 694 2386
= 10786 6286
refl 10785
law 10788
subst 10787 2360 9381 10286 10789
* 9398 1
* 694 6285
= 10791 10792
spec 6349 694 6350
spec 10793 127 10794
subst 10760 10785 10761 10790 10795
subst 10760 10761 9378 10784 10796
refl 10756
law 10798
subst 10759 10755 9378 10797 10799
* 10600 1
* 17 10791
= 10801 10802
spec 6328 9367 6329
spec 10803 127 10804
subst 10754 10756 9379 10800 10805
refl 10750
law 10807
subst 10753 10749 9379 10806 10808
* 10601 1
* 5 10801
= 10810 10811
spec 85 10593 9905
spec 10812 127 10813
subst 10748 10750 9380 10809 10814
refl 10745
law 10816
subst 10747 10739 9380 10815 10817
+ 1 10742
= 10743 10819
= 10741 1
* 10593 112
* 1 10822
* 10600 127
* 5 10824
= 10825 59
= 10824 1
* 9367 112
* 5 10828
* 9398 127
* 17 10830
= 10831 70
= 10830 1
* 247 6309
* 694 10065
= 10835 6286
refl 10834
law 10837
subst 10836 6309 8761 10068 10838
spec 10793 112 10794
subst 10833 10834 9846 10839 10840
subst 10833 9846 9368 9878 10841
refl 10829
law 10843
subst 10832 10828 9368 10842 10844
spec 10803 112 10804
subst 10827 10829 9369 10845 10846
refl 10823
law 10848
subst 10826 10822 9369 10847 10849
spec 10812 112 10813
subst 10821 10823 9370 10850 10851
refl 10740
law 10853
subst 10820 10738 9370 10852 10854
subst 10744 10745 10658 10818 10855
* 10601 128
+ 10741 10810
= 10857 10858
* 112 9607
* 17 10860
* 10861 8
* 10861 5
* 10861 1
+ 10863 10864
= 10862 10865
all 10866
spec 74 10594 2413
spec 10867 112 10868
spec 10859 127 10869
subst 10737 10740 10658 10856 10870
refl 10679
law 10872
subst 10736 10677 10658 10871 10873
subst 10683 10684 10659 10734 10874
* 10602 1
+ 10810 10077
= 10876 10877
+ 10861 5
* 10879 1
+ 10864 59
= 10880 10881
all 10882
spec 80 10594 2413
spec 10883 10040 10884
spec 10878 10598 10885
subst 10657 10679 10659 10875 10886
subst 10657 10659 9501 10676 10887
refl 10654
law 10889
subst 10656 10648 9501 10888 10890
+ 1 10651
= 10652 10892
= 10650 1
* 10452 112
+ 10895 10459
* 7350 127
+ 10897 10461
= 10898 1
+ 9366 10459
+ 9410 10461
= 10901 9444
refl 10900
law 10903
subst 10902 10459 9377 10492 10904
= 10898 10496
= 10897 1
* 1 9944
* 6321 127
* 5 10909
= 10910 59
= 10909 1
subst 10912 9938 9365 9943 9945
refl 10908
law 10914
subst 10911 9944 9365 10913 10915
spec 10489 112 10490
subst 10907 10908 9366 10916 10917
refl 10896
law 10919
subst 10906 10895 9366 10918 10920
subst 10899 10900 10629 10905 10921
* 7350 128
+ 10897 10487
= 10923 10924
* 17 8824
* 10926 8
* 10926 5
* 10926 1
+ 10928 10929
= 10927 10930
all 10931
spec 74 10452 2413
spec 10932 112 10933
spec 10925 127 10934
subst 10894 10896 10629 10922 10935
refl 10649
law 10937
subst 10893 10647 10629 10936 10938
subst 10653 10654 10630 10891 10939
* 10603 1
+ 10487 10876
= 10941 10942
+ 10926 5
* 10944 1
+ 10929 59
= 10945 10946
all 10947
spec 80 10452 2413
spec 10948 10595 10949
spec 10943 10598 10950
subst 10628 10649 10630 10940 10951
subst 10628 10630 9424 10646 10952
refl 10625
law 10954
subst 10627 10619 9424 10953 10955
+ 1 10622
= 10623 10957
= 10621 1
+ 10047 10458
+ 10050 6364
= 10961 1
+ 9363 10458
+ 9408 6364
= 10964 9437
refl 10963
law 10966
subst 10965 10458 9374 10498 10967
+ 1 6364
= 10961 10969
refl 10960
law 10971
subst 10970 10047 9363 10092 10972
subst 10962 10963 10608 10968 10973
* 6303 128
+ 10050 10088
= 10975 10976
* 3950 8
* 3950 5
+ 10979 6365
= 10978 10980
all 10981
spec 74 64 2413
spec 10982 112 10983
spec 10977 127 10984
subst 10959 10960 10608 10974 10985
refl 10620
law 10987
subst 10958 10618 10608 10986 10988
subst 10624 10625 10609 10956 10989
* 10604 1
+ 10088 10941
= 10991 10992
spec 10104 10596 10105
spec 10993 10598 10994
subst 10607 10620 10609 10990 10995
subst 10607 10609 9390 10617 10996
* 10597 1880
* 10604 1808
= 10999 10991
+ 1 247
= 2150 11001
spec 15 127 2413
spec 11002 112 11003
refl 10998
law 11005
subst 11000 1880 10598 11004 11006
* 1 1808
= 8697 11008
= 8696 1
* 10111 10511
* 10113 10111
= 11012 1
+ 10453 10595
+ 10455 1
+ 7350 1
+ 6303 11016
= 11015 11017
+ 10100 1
+ 3950 8
= 11019 11020
all 11021
spec 23 64 2413
spec 11022 10452 11023
spec 11018 10595 11024
* 7374 10511
+ 10512 11026
* 7376 10111
+ 10513 11028
= 11029 1
+ 10453 11026
+ 10455 11028
= 11032 11015
= 11028 1
+ 10040 10594
+ 10043 1
+ 1 10043
= 11036 11037
spec 15 10040 2413
spec 11038 10594 11039
* 7374 9900
+ 9902 11041
* 7376 7374
+ 10117 11043
= 11044 1
+ 10040 11041
+ 10043 11043
= 11047 11036
= 11043 1
* 5 10307
* 5 9398
* 17 11051
= 11052 1
* 64 9367
spec 10090 9367 10091
* 59 9367
* 69 9398
* 1 9398
= 11057 11058
refl 11056
law 11060
subst 11059 59 64 10135 11061
= 1 11057
spec 84 9367 10140
subst 11063 11056 11050 11064 11061
subst 11053 11056 11054 11062 11065
subst 11053 11054 10594 11055 11066
* 694 9900
* 5 11068
* 701 7374
* 17 11070
= 11071 70
= 11070 1
* 1 10266
* 5 10268
= 11075 59
refl 11074
law 11077
subst 11076 10266 9367 10271 11078
* 6312 247
spec 10324 247 10325
* 6286 247
* 6345 694
= 11083 6312
refl 11082
law 11085
subst 11084 6286 6312 10147 11086
= 1 11083
spec 6348 247 10335
subst 11088 11082 11068 11089 11086
subst 11073 11082 11080 11087 11090
subst 11073 11080 11074 11081 11091
subst 11073 11074 10307 11079 11092
refl 11069
law 11094
subst 11072 11068 10307 11093 11095
spec 7379 9900 7380
subst 11049 11069 11050 11096 11097
subst 11049 11050 10594 11067 11098
refl 11046
law 11100
subst 11048 11041 10594 11099 11101
+ 1 11043
= 11044 11103
refl 11042
law 11105
subst 11104 9902 10040 10153 11106
subst 11045 11046 11035 11102 11107
* 7376 8
+ 10117 7377
= 11109 11110
* 10720 8
* 10720 5
* 10720 1
+ 11113 11114
= 11112 11115
all 11116
spec 74 7374 2413
spec 11117 1 11118
spec 11111 9900 11119
subst 11034 11042 11035 11108 11120
subst 11034 11035 10595 11040 11121
refl 11031
law 11123
subst 11033 11026 10595 11122 11124
+ 1 11028
= 11029 11126
refl 11027
law 11128
subst 11127 10512 10453 10546 11129
subst 11030 11031 11014 11125 11130
spec 10165 10511 10166
subst 11013 11027 11014 11131 11132
subst 11013 11014 10597 11025 11133
* 10111 7557
* 10113 1201
= 11136 10163
refl 11135
law 11138
subst 11137 7557 10511 10570 11139
* 1 1201
= 8696 11141
refl 7558
law 11143
subst 11142 1201 10111 10196 11144
subst 11010 11135 11011 11140 11145
subst 11010 11011 10597 11134 11146
refl 7559
law 11148
subst 11009 7558 10597 11147 11149
subst 8698 10998 10599 11007 11150
subst 8698 10599 9390 10997 11151
subst 8698 9390 8705 10592 11152
subst 8698 8705 7560 9362 11153
mp 7561 8695 11154
mp 7556 2413 11155
intro 11156
gen 11157
mp 6200 6201 11158
intro 11159
dne 11160
mp 7524 2413 11161
intro 11162
gen 11163
mp 6200 6201 11164
intro 11165
dne 11166
mp 7491 2413 11167
intro 11168
gen 11169
mp 6200 6201 11170
intro 11171
dne 11172
intro 11173
intro 11174
intro 11175
gen 11176
gen 11177
gen 11178
gen 11179
gen 11180
mp 1846 7466 11181
intro 11182
spec 181 694 2413
= 2825 5
imp 11185 89
all 11186
imp 11187 89
= 2840 5
imp 11189 89
all 11190
imp 11191 89
imp 11188 11192
imp 5053 11193
= 5208 17
imp 11195 89
all 11196
imp 11197 89
= 5208 5
imp 11199 89
all 11200
imp 11201 89
imp 108 11202
imp 11198 11203
all 11204
spec 125 929 2413
spec 11205 247 11206
spec 11194 694 11207
mp 1108 11208 2413
spec 1113 112 2413
mp 1259 11210 2413
intro 11211
mp 1115 11209 11212
mp 6106 11184 11213
intro 11214
dne 11215
intro 11216
mp 1110 2413 11217
+ 846 694
= 11219 879
imp 6749 2532
imp 11221 89
imp 11222 89
imp 4206 11223
imp 11224 89
imp 11225 89
imp 2678 11226
imp 11227 89
imp 11228 89
imp 11220 11229
imp 11230 89
imp 11231 89
all 11232
imp 11233 89
imp 11234 89
all 11235
imp 11236 89
imp 11237 89
all 11238
imp 11239 89
spec 1251 112 2413
+ 701 247
= 11242 846
= 1104 1632
imp 11244 89
all 11245
imp 11246 89
+ 1637 701
= 17 11248
imp 11249 89
all 11250
imp 11251 89
imp 11252 89
imp 11247 11253
imp 11254 89
imp 11255 89
imp 1630 11256
imp 11257 89
imp 11258 89
imp 385 11259
imp 11260 89
imp 11261 89
all 11262
imp 11263 89
imp 11264 89
all 11265
imp 11266 89
imp 8986 89
imp 6198 11268
imp 11269 89
imp 11270 89
imp 1681 11271
imp 11272 89
imp 11273 89
imp 11267 11274
imp 11275 89
imp 11276 89
imp 11243 11277
imp 11278 89
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
all 11283
imp 11284 89
spec 11238 17 2413
+ 694 127
= 11287 701
= 2643 1403
imp 11289 89
all 11290
imp 11291 89
+ 1408 694
= 17 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11292 11298
imp 11299 89
imp 11300 89
imp 1400 11301
imp 11302 89
imp 11303 89
imp 385 11304
imp 11305 89
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 8978 89
imp 3693 11313
imp 11314 89
imp 11315 89
imp 1295 11316
imp 11317 89
imp 11318 89
imp 11312 11319
imp 11320 89
imp 11321 89
imp 11288 11322
imp 11323 89
imp 11324 89
all 11325
imp 11326 89
spec 11283 5 2413
spec 11325 1 2413
mp 1259 2413 2413
mp 1295 2413 2413
mp 1330 2413 2413
mp 1227 2413 2413
mp 1332 11333 2413
intro 11334
mp 1352 11332 11335
intro 11336
mp 1355 11331 11337
intro 11338
mp 1358 11330 11339
intro 11340
mp 1361 11329 11341
intro 11342
mp 11327 11328 11343
intro 11344
mp 11285 11286 11345
intro 11346
mp 11240 11241 11347
intro 11348
intro 11349
mp 1254 11218 11350
intro 11351
intro 11352
intro 11353
intro 11354
intro 11355
intro 11356
gen 11357
gen 11358
gen 11359
gen 11360
gen 11361
gen 11362
gen 11363
mp 1610 11183 11364
intro 11365
= 3913 2159
= 4137 3892
* 929 127
= 11369 3897
* 1103 247
* 127 929
= 11371 11372
* 1303 694
* 247 1103
= 11374 11375
* 11374 193
* 11375 193
= 11377 11378
* 1268 701
* 11380 193
* 694 1303
* 11382 193
= 11381 11383
= 11380 11382
imp 11384 11385
* 1401 846
* 11387 193
= 11388 221
= 11387 5
imp 11389 11390
all 11391
spec 229 11374 2413
spec 11392 11375 11393
spec 11386 1 11394
* 11380 1
* 11382 1
= 11396 11397
* 11380 314
= 11399 1
* 1303 6290
* 11375 69
* 1268 6292
= 11403 1
= 7589 1
* 8709 247
* 7562 17
* 11407 694
= 11408 1
+ 6299 9404
* 11382 314
= 1 11411
= 11411 1
+ 247 9402
* 11414 6303
+ 694 9680
* 11416 3950
= 11417 1
* 9402 6303
+ 6304 11419
* 9680 3950
+ 6305 11421
= 11422 1
+ 6299 11419
+ 9458 11421
= 11425 9460
= 11421 1
* 247 10043
* 694 10721
= 11429 1
* 247 7376
* 5 11431
* 694 10720
* 17 11433
= 11434 70
= 11433 1
* 6298 701
* 8761 1
* 112 6286
= 11438 11439
* 284 1
* 127 59
= 11441 11442
all 11443
spec 86 17 2413
spec 11444 247 11445
spec 11440 701 11446
* 6307 701
* 6309 846
* 1 846
= 11449 11450
refl 11448
law 11452
subst 11451 6307 6298 6315 11453
= 1 11449
* 6309 1
* 694 452
= 11456 11457
spec 6349 17 6350
spec 11458 701 11459
subst 11455 11448 11431 11460 11453
subst 11436 11448 11437 11454 11461
subst 11436 11437 9403 11447 11462
refl 11432
law 11464
subst 11435 11431 9403 11463 11465
* 6319 7376
spec 6324 7376 6330
* 6332 7376
* 6334 10720
* 1 10720
= 11470 11471
refl 11469
law 11473
subst 11472 6332 6319 6337 11474
= 1 11470
spec 6344 7376 6351
subst 11476 11469 11428 11477 11474
subst 11430 11469 11467 11475 11478
subst 11430 11467 11432 11468 11479
subst 11430 11432 9404 11466 11480
* 701 6303
* 247 11482
* 846 3950
* 694 11484
= 11485 6286
= 11484 1
* 5 7384
* 846 112
* 17 11489
= 11490 70
= 10399 11450
spec 66 701 2413
spec 11492 17 11493
refl 11488
law 11495
subst 11491 7384 7376 11494 11496
* 10126 17
* 17 846
* 11499 1
* 17 10399
= 11500 11501
spec 6328 701 6329
spec 11502 17 11503
* 6345 17
* 846 17
* 11506 112
= 11507 3055
spec 11492 5 11493
refl 11505
law 11510
subst 11508 6345 10126 11509 11511
= 1 11507
* 11506 1
* 846 70
= 11514 11515
* 879 5
* 11517 1
* 879 59
= 11518 11519
all 11520
spec 86 701 2413
spec 11521 5 11522
spec 11516 17 11523
subst 11513 11505 11482 11524 11511
subst 11487 11505 11498 11512 11525
subst 11487 11498 11488 11504 11526
subst 11487 11488 10043 11497 11527
refl 11483
law 11529
subst 11486 11482 10043 11528 11530
* 9680 1
* 694 10399
= 11532 11533
spec 6349 701 6350
spec 11534 6303 11535
subst 11427 11483 11428 11531 11536
subst 11427 11428 9404 11481 11537
refl 11424
law 11539
subst 11426 11419 9404 11538 11540
+ 1 11421
= 11422 11542
refl 11420
law 11544
subst 11543 6304 6299 6356 11545
subst 11423 11424 11410 11541 11546
* 11416 1
+ 6286 11532
= 11548 11549
spec 8780 9402 8781
spec 11550 6303 11551
subst 11418 11420 11410 11547 11552
* 11414 69
* 11416 314
= 11555 11548
refl 11554
law 11557
subst 11556 69 6303 6358 11558
* 1 314
= 11411 11560
= 11382 1
* 247 8467
+ 51 846
* 694 11564
= 11565 1
* 247 51
+ 11567 9402
* 694 51
+ 11569 9680
+ 1 9680
= 11570 11571
spec 53 247 2413
refl 11568
law 11574
subst 11572 11567 247 11573 11575
* 694 231
+ 11569 6286
= 11577 11578
spec 9986 51 9987
spec 11579 701 11580
subst 11566 11568 11414 11576 11581
= 11382 6286
= 1303 1
+ 1 846
= 2941 11585
spec 15 701 2413
spec 11586 51 11587
+ 846 51
= 1 11589
= 11589 1
+ 846 0
s 11592
= 11593 193
add0 701
law 11595
refl 8491
law 11597
subst 11594 8490 701 11596 11598
addS 701 0
law 11600
subst 11591 8491 1103 11599 11601
refl 8412
law 11603
subst 11590 8412 1103 11602 11604
subst 11584 8412 8467 11588 11605
refl 11375
law 11607
subst 11583 1103 8467 11606 11608
subst 11562 11563 11414 11582 11609
refl 11402
law 11611
subst 11561 11375 11414 11610 11612
subst 11413 11554 11415 11559 11613
subst 11413 11415 11410 11553 11614
subst 11412 11402 11410 11615 11612
* 10044 247
+ 3950 10721
* 11618 694
= 11619 1
+ 6364 10690
* 3950 694
* 10721 694
+ 11622 11623
= 11624 1
+ 6299 10690
+ 9458 11623
= 11627 9460
= 11623 1
* 10720 694
* 17 11630
= 11631 70
= 11630 1
* 846 694
* 112 11634
= 11635 452
spec 11492 247 11493
refl 10354
law 11638
subst 11636 2386 9402 11637 11639
* 112 10399
= 11114 11641
spec 11444 701 11445
spec 11642 247 11643
subst 11633 10354 9403 11640 11644
refl 10699
law 11646
subst 11632 10698 9403 11645 11647
* 17 11114
= 10724 11649
spec 6328 7376 6329
spec 11650 247 11651
subst 11629 10699 9404 11648 11652
refl 11626
law 11654
subst 11628 10690 9404 11653 11655
+ 1 11623
= 11624 11657
refl 11621
law 11659
subst 11658 6364 6299 6369 11660
subst 11625 11626 11410 11656 11661
* 11618 1
+ 6365 10724
= 11663 11664
+ 3965 5
* 11666 1
* 3965 1
+ 11668 59
= 11667 11669
all 11670
spec 80 6303 2413
spec 11671 10043 11672
spec 11665 247 11673
subst 11620 11621 11410 11662 11674
= 11408 6312
= 11407 1
+ 112 10720
* 11678 17
= 11679 1
* 10720 17
+ 314 11681
= 11682 1
+ 3950 11681
+ 3950 1
= 11684 11685
= 11681 1
* 112 11499
= 11688 1
* 6303 701
spec 6367 701 6368
* 314 846
= 11692 11450
refl 10131
law 11694
subst 11693 69 6303 6358 11695
= 1 11692
* 314 1
* 112 70
= 11698 11699
spec 11444 5 11445
spec 11700 701 11701
subst 11697 10131 10127 11702 11695
subst 11689 10131 11690 11696 11703
subst 11689 11690 10043 11691 11704
* 112 11506
= 11706 452
refl 10145
law 11708
subst 11707 6345 10126 11509 11709
spec 11642 5 11643
subst 11687 10145 10127 11710 11711
subst 11687 10127 10043 11705 11712
refl 10121
law 11714
subst 11686 10117 10043 11713 11715
+ 1 11681
= 11682 11717
refl 10118
law 11719
subst 11718 69 6303 6358 11720
subst 11683 10121 10044 11716 11721
* 11678 1
+ 452 11114
= 11723 11724
* 3918 1
+ 2638 59
= 11726 11727
all 11728
spec 80 17 2413
spec 11729 7376 11730
spec 11725 5 11731
subst 11680 10118 10044 11722 11732
= 11407 3949
= 7562 1
* 11564 112
= 11736 1
+ 3028 11489
= 11738 1
+ 112 11489
= 11740 113
refl 10178
law 11742
subst 11741 7384 7376 11494 11743
+ 1 11489
= 11738 11745
refl 10175
law 11747
subst 11746 3026 17 3034 11748
subst 11739 10178 10113 11744 11749
* 11564 1
+ 55 10399
= 11751 11752
spec 3050 701 3051
spec 11753 17 11754
subst 11737 10175 10113 11750 11755
= 7562 3055
refl 7560
law 11758
subst 11757 1103 8467 11606 11759
subst 11735 10172 10113 11756 11760
refl 8709
law 11762
subst 11734 7560 10113 11761 11763
subst 11677 10114 10044 11733 11764
refl 11406
law 11766
subst 11676 8709 10044 11765 11767
subst 11409 11617 11410 11675 11768
subst 11409 11410 11402 11616 11769
= 1 11408
+ 1103 127
= 11772 1303
imp 7704 2648
imp 7736 2684
imp 11775 89
imp 11776 89
imp 5352 11777
imp 11778 89
imp 11779 89
imp 7712 11780
imp 11781 89
imp 11782 89
all 11783
imp 11784 89
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 7710 11794
imp 11795 89
imp 11774 11796
imp 11797 89
imp 7831 6466
imp 7898 6539
imp 11800 89
imp 11801 89
imp 7874 11802
imp 11803 89
imp 11804 89
imp 7839 11805
imp 11806 89
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
all 11817
imp 11818 89
imp 7837 11819
imp 11820 89
imp 11799 11821
imp 11822 89
+ 1303 247
= 11824 1268
* 7562 1
* 11826 694
= 11827 7589
imp 6198 11828
imp 7673 11829
imp 7801 11830
imp 11825 11831
imp 11823 11832
imp 7966 6602
imp 8033 6675
imp 11835 89
imp 11836 89
imp 8009 11837
imp 11838 89
imp 11839 89
imp 7974 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
all 11846
imp 11847 89
imp 11848 89
all 11849
imp 11850 89
imp 11851 89
all 11852
imp 11853 89
imp 7972 11854
imp 11855 89
imp 11834 11856
imp 11857 89
+ 1268 694
= 11859 1401
* 1129 846
s 11861
+ 11862 1
= 11863 4378
imp 11864 89
all 11865
imp 11866 89
+ 4383 11861
= 17 11868
imp 11869 89
all 11870
imp 11871 89
imp 11872 89
imp 11867 11873
imp 11874 89
imp 11875 89
imp 4375 11876
imp 11877 89
imp 11878 89
imp 385 11879
imp 11880 89
imp 11881 89
all 11882
imp 11883 89
imp 11884 89
all 11885
imp 11886 89
= 2530 7616
imp 6749 11888
imp 4427 11889
imp 11887 11890
imp 11860 11891
imp 11858 11892
all 11893
imp 8076 6762
imp 8143 6836
imp 11896 89
imp 11897 89
imp 8119 11898
imp 11899 89
imp 11900 89
imp 8084 11901
imp 11902 89
imp 11903 89
all 11904
imp 11905 89
imp 11906 89
all 11907
imp 11908 89
imp 11909 89
all 11910
imp 11911 89
imp 11912 89
all 11913
imp 11914 89
imp 8082 11915
imp 11916 89
imp 11895 11917
imp 11918 89
+ 1401 701
= 11920 1530
imp 5143 6863
imp 4534 11922
imp 11921 11923
imp 11919 11924
all 11925
all 11926
imp 8187 6875
imp 8253 6949
imp 11929 89
imp 11930 89
imp 8229 11931
imp 11932 89
imp 11933 89
imp 8194 11934
imp 11935 89
imp 11936 89
all 11937
imp 11938 89
imp 11939 89
all 11940
imp 11941 89
imp 11942 89
all 11943
imp 11944 89
imp 11945 89
all 11946
imp 11947 89
imp 8192 11948
imp 11949 89
imp 11928 11950
imp 11951 89
imp 7736 6974
imp 5352 11953
imp 7712 11954
imp 11952 11955
all 11956
all 11957
all 11958
= 8288 1129
imp 11960 89
all 11961
imp 11962 89
imp 11963 1109
= 6870 2859
imp 11965 89
all 11966
imp 11967 89
+ 4499 112
= 11969 5317
= 246 8204
imp 11971 89
all 11972
imp 11973 89
+ 8209 127
= 17 11975
imp 11976 89
all 11977
imp 11978 89
imp 11979 89
imp 11974 11980
imp 11981 89
imp 11982 89
imp 8201 11983
imp 11984 89
imp 11985 89
imp 385 11986
imp 11987 89
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 1233
imp 11995 89
imp 11996 89
imp 8334 11997
imp 11998 89
imp 11999 89
imp 11970 12000
imp 12001 89
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 12008 89
all 12009
imp 12010 89
imp 12011 89
all 12012
imp 12013 89
imp 11968 12014
imp 12015 89
imp 11964 12016
imp 12017 89
imp 7898 1333
imp 7874 12019
imp 7839 12020
imp 12018 12021
all 12022
all 12023
all 12024
all 12025
+ 5325 1
= 12027 694
imp 12028 89
all 12029
imp 12030 89
imp 12031 1109
= 1111 4368
imp 12033 89
all 12034
imp 12035 89
= 1116 6779
s 7098
= 169 12038
imp 12039 89
all 12040
imp 12041 89
imp 12042 424
all 12043
all 12044
s 7106
* 12046 5
s 12047
= 1127 12048
imp 12049 89
all 12050
imp 12051 89
* 1 12048
+ 12053 247
= 17 12054
imp 12055 89
all 12056
imp 12057 89
imp 12058 89
imp 12052 12059
imp 12060 89
imp 12061 89
imp 12045 12062
imp 12063 89
imp 12064 89
imp 385 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 12070 89
all 12071
imp 12072 89
imp 12073 1236
imp 12074 89
imp 12075 89
imp 12037 12076
imp 12077 89
imp 12078 89
all 12079
imp 12080 89
imp 12081 89
all 12082
imp 12083 89
imp 12084 89
all 12085
imp 12086 89
imp 12087 89
all 12088
imp 12089 89
imp 12036 12090
imp 12091 89
imp 12032 12092
imp 12093 89
= 1258 2859
imp 8009 1334
imp 12095 12096
imp 12094 12097
all 12098
all 12099
all 12100
all 12101
all 12102
spec 1343 1303 2413
spec 12103 1103 12104
spec 12026 247 12105
spec 11959 127 12106
spec 11927 7562 12107
spec 11894 7560 12108
spec 11833 5 12109
mp 11798 12110 2413
= 11824 1
s 4599
s 6564
= 12114 193
refl 12113
law 12116
subst 12115 4599 846 2413 12117
+ 127 701
+ 51 12119
= 1 12114
= 12114 1
+ 12119 51
+ 247 846
+ 12124 51
= 12125 1
+ 127 8467
+ 247 231
+ 51 2150
= 12128 12129
+ 694 8
+ 5 1111
= 12131 12132
all 12133
spec 34 127 2413
spec 12134 51 12135
spec 12130 701 12136
+ 127 8412
+ 247 11589
= 12139 2150
refl 12138
law 12141
subst 12140 8412 8467 11588 12142
+ 12124 1
+ 247 2941
= 12144 12145
+ 694 5
+ 12147 1
= 12148 12131
all 12149
spec 23 127 2413
spec 12150 701 12151
spec 12146 51 12152
subst 12126 12138 12127 12143 12153
subst 12126 12127 12120 12137 12154
s 12119
= 1 12125
+ 12119 0
s 12158
+ 12124 0
s 12160
= 12161 193
add0 12119
law 12163
refl 12159
law 12165
subst 12162 12158 12119 12164 12166
addS 12119 0
law 12168
subst 12126 12159 12156 12167 12169
refl 12123
law 12171
subst 12157 12123 12156 12170 12172
spec 11586 127 11587
subst 12115 4599 12119 12174 12117
subst 12122 12156 12123 12173 12175
subst 12122 12123 12120 12155 12176
subst 12121 12113 12120 12177 12117
+ 8467 127
+ 11564 247
= 12180 1
+ 51 4599
+ 51 6564
= 12183 231
refl 12182
law 12185
subst 12184 4599 12119 12174 12186
+ 11564 1
+ 51 2941
= 12188 12189
spec 8442 701 8443
spec 12190 127 12191
subst 12181 12182 12120 12187 12192
= 11824 11001
refl 11772
law 12195
subst 12194 1103 8467 11606 12196
subst 12112 12179 12120 12193 12197
subst 12112 12120 12113 12178 12198
subst 12112 12113 1303 12118 12199
mp 11773 12111 12200
= 269 1168
imp 12202 89
all 12203
imp 12204 89
+ 1173 112
= 17 12206
imp 12207 89
all 12208
imp 12209 89
imp 12210 89
imp 12205 12211
imp 12212 89
imp 12213 89
imp 1164 12214
imp 12215 89
imp 12216 89
imp 385 12217
imp 12218 89
imp 12219 89
all 12220
imp 12221 89
imp 12222 89
all 12223
imp 12224 89
* 1166 112
s 12226
+ 12227 1
= 12228 4253
imp 12229 89
all 12230
imp 12231 89
+ 4258 12226
= 17 12233
imp 12234 89
all 12235
imp 12236 89
imp 12237 89
imp 12232 12238
imp 12239 89
imp 12240 89
imp 4250 12241
imp 12242 89
imp 12243 89
imp 385 12244
imp 12245 89
imp 12246 89
all 12247
imp 12248 89
imp 12249 89
all 12250
imp 12251 89
imp 12225 12252
spec 969 846 2413
spec 12253 112 12254
mp 6400 12255 2413
mp 7673 12201 12256
mp 7642 12257 8630
mp 1939 12258 2413
subst 11771 11406 7562 12259 11767
subst 11405 11406 11402 11770 12260
* 1268 1
= 11403 12262
refl 11401
law 12264
subst 12263 6290 112 7348 12265
subst 11404 7562 11402 12261 12266
* 17 9680
* 5 12268
+ 7350 12269
= 1 11403
* 11564 7350
+ 51 879
* 12273 10926
= 12274 1
* 51 7350
* 846 7350
+ 12276 12277
* 51 10926
* 879 10926
+ 12279 12280
= 12281 1
+ 7350 12277
+ 10926 12280
+ 10926 1
= 12284 12285
= 12280 1
* 846 6321
* 5 12288
* 879 8824
* 17 12290
= 12291 70
= 12290 1
* 17 11634
* 879 701
* 112 12295
= 12296 452
* 879 1
* 1 879
= 12298 12299
spec 66 846 2413
spec 12300 694 12301
refl 12294
law 12303
subst 12297 11634 9680 12302 12304
* 11499 694
* 112 879
* 12307 1
* 112 12298
= 12308 12309
spec 11444 846 11445
spec 12310 694 12311
* 11506 694
* 879 112
* 12314 701
= 12315 7354
spec 12300 17 12301
refl 12313
law 12318
subst 12316 11506 11499 12317 12319
= 1 12315
* 12314 1
* 879 452
= 12322 12323
* 1117 5
* 12325 1
* 1117 59
= 12326 12327
all 12328
spec 86 846 2413
spec 12329 17 12330
spec 12324 694 12331
subst 12321 12313 12288 12332 12319
subst 12293 12313 12306 12320 12333
subst 12293 12306 12294 12312 12334
subst 12293 12294 12268 12305 12335
refl 12289
law 12337
subst 12292 12288 12268 12336 12338
* 5 846
* 12340 6321
* 17 879
* 12342 1
* 17 12298
= 12343 12344
spec 6328 846 6329
spec 12345 6321 12346
* 7395 6321
* 879 17
* 12349 8824
* 1 8824
= 12350 12351
spec 12300 5 12301
refl 12348
law 12354
subst 12352 7395 12340 12353 12355
= 1 12350
* 12349 1
* 879 70
= 12358 12359
spec 12329 5 12330
spec 12360 6321 12361
subst 12357 12348 12277 12362 12355
subst 12287 12348 12341 12356 12363
subst 12287 12341 12289 12347 12364
subst 12287 12289 12269 12339 12365
refl 12283
law 12367
subst 12286 12277 12269 12366 12368
+ 1 12280
= 12281 12370
spec 56 7350 2413
refl 12278
law 12373
subst 12371 12276 7350 12372 12374
subst 12282 12283 12270 12369 12375
* 12273 1
+ 55 12298
= 12377 12378
spec 3050 846 3051
spec 12379 7350 12380
subst 12275 12278 12270 12376 12381
* 11564 6290
* 12273 6292
= 12384 12377
refl 12383
law 12386
subst 12385 6290 7350 7359 12387
* 1 6292
= 11403 12389
= 1268 1
+ 1 879
= 6468 12392
spec 15 846 2413
spec 12393 51 12394
+ 879 51
= 1 12396
= 12396 1
+ 879 0
s 12399
= 12400 193
add0 846
law 12402
refl 11593
law 12404
subst 12401 11592 846 12403 12405
addS 846 0
law 12407
subst 12398 11593 1303 12406 12408
refl 11589
law 12410
subst 12397 11589 1303 12409 12411
subst 12391 11589 11564 12395 12412
subst 12390 1303 11564 12413 12265
subst 11404 12383 12272 12388 12414
subst 11404 12272 12270 12382 12415
subst 12271 11401 12270 12416 12265
* 11416 6303
* 701 879
+ 701 12419
* 12420 3950
= 12421 1
* 9680 6303
+ 7361 12423
* 12419 3950
+ 7362 12425
= 12426 1
+ 7350 12423
+ 10926 12425
= 12429 12285
= 12425 1
* 5 11499
* 694 12432
* 17 12307
* 701 12434
= 12435 1
* 694 11499
* 5 12437
* 701 12307
* 17 12439
= 12440 70
= 12439 1
* 6321 846
* 8824 1
* 112 6285
= 12444 12445
spec 11444 694 11445
spec 12446 846 12447
* 6334 846
* 7365 879
= 12450 12299
refl 12449
law 12452
subst 12451 6334 6321 7370 12453
= 1 12450
* 7365 1
* 701 452
= 12456 12457
spec 7399 17 7400
spec 12458 846 12459
subst 12455 12449 12437 12460 12453
subst 12442 12449 12443 12454 12461
subst 12442 12443 12268 12448 12462
refl 12438
law 12464
subst 12441 12437 12268 12463 12465
* 7374 11499
spec 7379 11499 7380
* 7382 11499
* 7384 12307
* 1 12307
= 12470 12471
refl 12469
law 12473
subst 12472 7382 7374 7387 12474
= 1 12470
spec 7394 11499 7401
subst 12476 12469 12433 12477 12474
subst 12436 12469 12467 12475 12478
subst 12436 12467 12438 12468 12479
subst 12436 12438 12269 12466 12480
* 846 6303
* 694 12482
* 879 3950
* 701 12484
= 12485 6285
= 12484 1
* 5 11506
* 17 12314
= 12489 70
refl 12488
law 12491
subst 12490 11506 11499 12317 12492
* 12340 17
spec 12345 17 12346
* 7395 17
* 12349 112
= 12497 3055
refl 12496
law 12499
subst 12498 7395 12340 12353 12500
= 1 12497
spec 12360 17 12361
subst 12502 12496 12482 12503 12500
subst 12487 12496 12494 12501 12504
subst 12487 12494 12488 12495 12505
subst 12487 12488 12432 12493 12506
refl 12483
law 12508
subst 12486 12482 12432 12507 12509
* 12419 1
* 701 12298
= 12511 12512
spec 7399 846 7400
spec 12513 6303 12514
subst 12431 12483 12433 12510 12515
subst 12431 12433 12269 12481 12516
refl 12428
law 12518
subst 12430 12423 12269 12517 12519
+ 1 12425
= 12426 12521
refl 12424
law 12523
subst 12522 7361 7350 7406 12524
subst 12427 12428 12270 12520 12525
* 12420 1
+ 6285 12511
= 12527 12528
+ 846 5
* 12530 1
+ 10399 59
= 12531 12532
all 12533
spec 80 694 2413
spec 12534 9680 12535
spec 12529 6303 12536
subst 12422 12424 12270 12526 12537
* 11416 69
* 12420 314
= 12540 12527
refl 12539
law 12542
subst 12541 69 6303 6358 12543
= 11399 11560
= 11380 1
* 11564 694
* 12273 701
= 12548 1
* 51 694
+ 12550 11634
* 51 701
+ 12552 12295
= 12553 1
+ 694 11634
+ 701 12295
= 12556 2825
refl 12555
law 12558
subst 12557 11634 9680 12302 12559
+ 1 12295
= 12553 12561
spec 56 694 2413
refl 12551
law 12564
subst 12562 12550 694 12563 12565
subst 12554 12555 11416 12560 12566
spec 12379 694 12380
subst 12549 12551 11416 12567 12568
= 11380 7354
refl 11374
law 12571
subst 12570 1303 11564 12413 12572
subst 12546 12547 11416 12569 12573
* 11374 69
refl 12575
law 12576
subst 12545 11374 11416 12574 12577
subst 11400 12539 12418 12544 12578
subst 11400 12418 12270 12538 12579
subst 11400 12270 11401 12417 12580
subst 11400 11401 11402 12267 12581
subst 11398 69 193 2413 12582
mp 11379 11395 12583
mp 11376 2413 12584
intro 12585
gen 12586
mp 6209 6268 12587
intro 12588
dne 12589
mp 11373 2413 12590
intro 12591
gen 12592
mp 6204 6205 12593
intro 12594
dne 12595
mp 11370 2413 12596
intro 12597
gen 12598
mp 6200 6201 12599
intro 12600
dne 12601
mp 11368 2413 12602
intro 12603
gen 12604
mp 6200 6201 12605
intro 12606
dne 12607
mp 11367 2413 12608
intro 12609
gen 12610
mp 1390 5035 12611
intro 12612
dne 12613
mp 1592 2413 12614
intro 12615
= 256 2159
* 245 0
* 1 268
= 12618 12619
imp 5417 191
imp 1770 12621
= 4232 17
imp 12623 89
all 12624
imp 12625 89
imp 12626 191
= 25 929
imp 12628 89
all 12629
imp 12630 89
= 1258 1268
imp 4278 1356
imp 12633 89
imp 12634 89
imp 12632 12635
imp 12636 89
imp 12637 89
all 12638
imp 12639 89
imp 12640 89
all 12641
imp 12642 89
imp 12643 89
all 12644
imp 12645 89
imp 12646 89
all 12647
imp 12648 89
imp 12631 12649
imp 12650 89
imp 12627 12651
imp 12652 89
imp 12653 191
imp 12626 12654
all 12655
spec 1381 268 2413
spec 12656 168 12657
spec 12622 1 12658
mp 1487 12659 5877
mp 1589 12660 2413
subst 5682 1 0 12661 5735
= 12618 1
* 0 168
= 1 4986
= 4986 1
+ 51 17
* 0 12667
spec 49 12667 2413
= 4986 48
= 268 1
+ 17 51
spec 4838 51 4839
= 1 3976
= 3976 1
s 5964
= 3985 193
add0 17
law 12678
refl 12676
law 12680
subst 12677 5964 17 12679 12681
addS 17 0
law 12683
subst 12675 12676 168 12682 12684
refl 12672
law 12686
subst 12674 12672 168 12685 12687
subst 12671 12672 12667 12673 12688
refl 12664
law 12690
subst 12670 168 12667 12689 12691
subst 12666 12668 0 12669 12692
subst 12665 12664 0 12693 12691
* 2230 0
mul0 2230
law 12696
* 1 0
= 12618 12698
* 268 0
refl 12700
law 12701
subst 12699 268 2230 4000 12702
subst 12663 12695 0 12697 12703
subst 12663 0 12664 12694 12704
subst 12620 0 1 12662 12705
subst 12617 0 5 5811 12706
mp 1592 2413 12707
intro 12708
mp 5009 12616 12709
intro 12710
dne 12711
intro 12712
intro 12713
gen 12714
gen 12715
gen 12716
gen 12717
mp 1598 11366 12718
intro 12719
mp 1349 2413 2413
intro 12721
intro 12722
mp 1376 2413 12723
intro 12724
dne 12725
mp 1348 12726 2413
intro 12727
intro 12728
gen 12729
gen 12730
gen 12731
mp 1382 12720 12732
intro 12733
mp 1254 2413 2413
intro 12735
intro 12736
mp 1256 2413 12737
intro 12738
dne 12739
mp 1115 12740 11212
= 6295 112
= 6296 127
* 274 701
= 12744 247
* 10474 846
= 12746 694
* 10266 879
= 12748 1
= 1 701
= 5208 1131
imp 12751 89
all 12752
imp 12753 89
+ 1136 879
= 17 12755
imp 12756 89
all 12757
imp 12758 89
imp 12759 89
imp 12754 12760
imp 12761 89
imp 12762 89
imp 1126 12763
imp 12764 89
imp 12765 89
imp 385 12766
imp 12767 89
imp 12768 89
all 12769
imp 12770 89
imp 12771 89
all 12772
imp 12773 89
= 6461 2861
imp 12775 89
all 12776
imp 12777 89
+ 2866 1117
= 17 12779
imp 12780 89
all 12781
imp 12782 89
imp 12783 89
imp 12778 12784
imp 12785 89
imp 12786 89
imp 2858 12787
imp 12788 89
imp 12789 89
imp 385 12790
imp 12791 89
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
all 12796
imp 12797 89
= 269 2861
imp 12799 89
all 12800
imp 12801 89
+ 2866 112
= 17 12803
imp 12804 89
all 12805
imp 12806 89
imp 12807 89
imp 12802 12808
imp 12809 89
imp 12810 89
imp 2858 12811
imp 12812 89
imp 12813 89
imp 385 12814
imp 12815 89
imp 12816 89
all 12817
imp 12818 89
imp 12819 89
all 12820
imp 12821 89
= 701 1
imp 12822 12823
imp 12798 12824
= 269 5228
imp 12826 89
all 12827
imp 12828 89
+ 5233 112
= 17 12830
imp 12831 89
all 12832
imp 12833 89
imp 12834 89
imp 12829 12835
imp 12836 89
imp 12837 89
imp 5226 12838
imp 12839 89
imp 12840 89
imp 385 12841
imp 12842 89
imp 12843 89
all 12844
imp 12845 89
imp 12846 89
all 12847
imp 12848 89
imp 12849 104
imp 6533 12850
all 12851
spec 1101 1117 2413
spec 12852 694 12853
spec 12825 17 12854
mp 12774 12855 2413
mp 1156 12856 2413
refl 694
law 12858
subst 12750 694 17 12857 12859
* 9900 879
= 12861 112
= 1 694
= 2840 1168
imp 12864 89
all 12865
imp 12866 89
+ 1173 846
= 17 12868
imp 12869 89
all 12870
imp 12871 89
imp 12872 89
imp 12867 12873
imp 12874 89
imp 12875 89
imp 1164 12876
imp 12877 89
imp 12878 89
imp 385 12879
imp 12880 89
imp 12881 89
all 12882
imp 12883 89
imp 12884 89
all 12885
imp 12886 89
= 269 1131
imp 12888 89
all 12889
imp 12890 89
+ 1136 112
= 17 12892
imp 12893 89
all 12894
imp 12895 89
imp 12896 89
imp 12891 12897
imp 12898 89
imp 12899 89
imp 1126 12900
imp 12901 89
imp 12902 89
imp 385 12903
imp 12904 89
imp 12905 89
all 12906
imp 12907 89
imp 12908 89
all 12909
imp 12910 89
= 694 1
imp 12911 12912
imp 12774 12913
imp 12822 104
imp 6436 12915
all 12916
spec 1101 879 2413
spec 12917 247 12918
spec 12914 5 12919
mp 12887 12920 2413
mp 1193 12921 2413
refl 247
law 12923
subst 12863 247 5 12922 12924
* 70 879
= 12926 112
= 1104 1403
imp 12928 89
all 12929
imp 12930 89
+ 1408 701
= 17 12932
imp 12933 89
all 12934
imp 12935 89
imp 12936 89
imp 12931 12937
imp 12938 89
imp 12939 89
imp 1400 12940
imp 12941 89
imp 12942 89
imp 385 12943
imp 12944 89
imp 12945 89
all 12946
imp 12947 89
imp 12948 89
all 12949
imp 12950 89
= 2840 1632
imp 12952 89
all 12953
imp 12954 89
+ 1637 846
= 17 12956
imp 12957 89
all 12958
imp 12959 89
imp 12960 89
imp 12955 12961
imp 12962 89
imp 12963 89
imp 1630 12964
imp 12965 89
imp 12966 89
imp 385 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 12972 89
all 12973
imp 12974 89
= 247 1
imp 8599 12976
imp 12975 12977
imp 12225 104
imp 1193 12979
all 12980
spec 1101 701 2413
spec 12981 127 12982
spec 12978 1 12983
mp 12951 12984 2413
imp 693 424
all 12986
all 12987
s 1590
= 246 12989
imp 12990 89
all 12991
imp 12992 89
* 1 12989
+ 12994 127
= 17 12995
imp 12996 89
all 12997
imp 12998 89
imp 12999 89
imp 12993 13000
imp 13001 89
imp 13002 89
imp 12988 13003
imp 13004 89
imp 13005 89
imp 385 13006
imp 13007 89
imp 13008 89
all 13009
imp 13010 89
imp 13011 89
all 13012
imp 13013 89
+ 879 701
= 1116 13015
= 3977 11585
= 127 846
imp 13017 13018
= 11001 13
= 247 5
imp 13020 13021
all 13022
spec 46 112 2413
spec 13023 701 13024
spec 13019 879 13025
+ 1117 127
= 13027 1
+ 1117 846
= 1 13029
refl 13015
law 13031
subst 13030 13015 1117 2413 13032
subst 13028 1117 13015 13033 2413
mp 13016 13026 13034
subst 13014 112 701 13035 2413
mp 6250 12985 13036
subst 3917 127 1 13037 3944
subst 12927 1 127 13038 2413
subst 12862 5 247 12925 13039
subst 12749 17 694 12860 13040
intro 13041
mp 1229 2413 2413
intro 13043
intro 13044
mp 1231 2413 13045
intro 13046
dne 13047
mp 1229 13042 13048
intro 13049
intro 11333
intro 13051
mp 1231 2413 13052
intro 13053
dne 13054
mp 1227 13050 13055
intro 13056
mp 1232 2413 2413
intro 13058
intro 13059
mp 1234 2413 13060
intro 13061
dne 13062
mp 1232 13057 13063
intro 13064
mp 1193 2413 2413
intro 13066
intro 13067
mp 1234 2413 13068
intro 13069
dne 13070
mp 1193 13065 13071
intro 13072
mp 1235 2413 2413
intro 13074
intro 13075
mp 1237 2413 13076
intro 13077
dne 13078
mp 1235 13073 13079
intro 13080
mp 1156 2413 2413
intro 13082
intro 13083
mp 1237 2413 13084
intro 13085
dne 13086
mp 1156 13081 13087
intro 13088
mp 1238 2413 2413
intro 13090
intro 13091
mp 1240 2413 13092
intro 13093
dne 13094
mp 1238 13089 13095
intro 13096
mp 1118 2413 2413
intro 13098
intro 13099
mp 1240 2413 13100
intro 13101
dne 13102
mp 1118 13097 13103
intro 13104
mp 1241 13105 2413
mp 12747 2413 13106
intro 13107
gen 13108
mp 1243 2413 13109
intro 13110
dne 13111
mp 12745 2413 13112
intro 13113
gen 13114
mp 1246 2413 13115
intro 13116
dne 13117
mp 12743 2413 13118
intro 13119
gen 13120
mp 1249 2413 13121
intro 13122
dne 13123
mp 12742 2413 13124
intro 13125
gen 13126
mp 1252 12741 13127
intro 13128
dne 13129
intro 13130
intro 13131
intro 13132
intro 13133
intro 13134
gen 13135
gen 13136
gen 13137
gen 13138
gen 13139
gen 13140
gen 13141
mp 1344 12734 13142
intro 13143
= 169 1103
imp 13145 89
all 13146
imp 13147 89
imp 13148 424
all 13149
all 13150
* 1765 5
s 13152
= 246 13153
imp 13154 89
all 13155
imp 13156 89
* 1 13153
+ 13158 127
= 17 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13157 13164
imp 13165 89
imp 13166 89
imp 13151 13167
imp 13168 89
imp 13169 89
imp 385 13170
imp 13171 89
imp 13172 89
all 13173
imp 13174 89
imp 13175 89
all 13176
imp 13177 89
= 269 13153
imp 13179 89
all 13180
imp 13181 89
+ 13158 112
= 17 13183
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 13182 13188
imp 13189 89
imp 13190 89
imp 13151 13191
imp 13192 89
imp 13193 89
imp 385 13194
imp 13195 89
imp 13196 89
all 13197
imp 13198 89
imp 13199 89
all 13200
imp 13201 89
imp 13202 104
imp 13178 13203
all 13204
all 13205
imp 1101 13206
all 13207
imp 998 104
imp 2199 13209
all 13210
all 13211
ind 1101
spec 1000 1 2413
mp 998 13214 2413
subst 5682 1 51 13215 5735
spec 1000 5 2413
mp 2199 13217 2413
subst 291 51 1 13216 13218
intro 13219
intro 13220
gen 13221
gen 13222
mp 13212 13213 13223
= 17 501
imp 13225 89
imp 1227 13226
imp 13227 89
imp 13228 89
all 13229
= 169 1303
imp 13231 89
all 13232
imp 13233 89
imp 13234 424
all 13235
all 13236
* 4231 5
s 13238
= 269 13239
imp 13240 89
all 13241
imp 13242 89
* 1 13239
+ 13244 112
= 17 13245
imp 13246 89
all 13247
imp 13248 89
imp 13249 89
imp 13243 13250
imp 13251 89
imp 13252 89
imp 13237 13253
imp 13254 89
imp 13255 89
imp 385 13256
imp 13257 89
imp 13258 89
all 13259
imp 13260 89
imp 13261 89
all 13262
imp 13263 89
= 5 256
imp 13265 89
imp 3693 13266
imp 13267 89
imp 13268 89
all 13269
imp 13270 89
imp 13264 13271
spec 1069 17 2413
spec 13272 5 13273
mp 13178 13274 2413
= 17 256
imp 13276 89
imp 3693 13277
imp 13278 89
imp 13279 89
all 13280
= 246 13239
imp 13282 89
all 13283
imp 13284 89
+ 13244 127
= 17 13286
imp 13287 89
all 13288
imp 13289 89
imp 13290 89
imp 13285 13291
imp 13292 89
imp 13293 89
imp 13237 13294
imp 13295 89
imp 13296 89
imp 385 13297
imp 13298 89
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
all 13303
imp 13304 89
= 269 3107
imp 13306 89
all 13307
imp 13308 89
+ 3112 112
= 17 13310
imp 13311 89
all 13312
imp 13313 89
imp 13314 89
imp 13309 13315
imp 13316 89
imp 13317 89
imp 3104 13318
imp 13319 89
imp 13320 89
imp 385 13321
imp 13322 89
imp 13323 89
all 13324
imp 13325 89
imp 13326 89
all 13327
imp 13328 89
= 5 7557
imp 13330 89
imp 6198 13331
imp 13332 89
imp 13333 89
all 13334
imp 13335 89
imp 13329 13336
spec 1069 112 2413
spec 13337 5 13338
mp 13305 13339 2413
= 8715 1
mp 13276 2413 2413
intro 13342
intro 13343
mp 13278 2413 13344
intro 13345
dne 13346
subst 4871 17 256 13347 4939
= 8715 7557
imp 6198 291
imp 1997 13350
imp 6749 104
imp 1452 13352
all 13353
spec 13354 5 2413
spec 13351 1 13355
= 112 253
imp 13357 89
imp 1939 13358
mp 1939 2413 2413
intro 13360
intro 13361
mp 13359 2413 13362
intro 13363
dne 13364
mp 1939 13356 13365
mp 3693 2413 2413
intro 13367
intro 13368
mp 13278 2413 13369
intro 13370
dne 13371
mp 3693 13366 13372
refl 253
law 13374
subst 13349 5 1 13373 13375
subst 13341 256 17 13348 13376
mp 13357 2413 2413
intro 13378
intro 13379
mp 13359 2413 13380
intro 13381
dne 13382
subst 6294 253 17 13377 13383
mp 5010 2413 13384
intro 13385
gen 13386
mp 13281 13340 13387
intro 13388
dne 13389
mp 37 2413 13390
intro 13391
gen 13392
mp 13230 13275 13393
intro 13394
dne 13395
intro 13396
intro 13397
gen 13398
gen 13399
intro 13400
gen 13401
mp 13208 13224 13402
mp 1102 13144 13403
intro 13404
imp 1025 235
all 13406
imp 1072 13407
all 13408
imp 998 235
all 13410
ind 1072
spec 363 0 2413
subst 235 51 1 13216 13413
intro 13414
gen 13415
mp 13411 13412 13416
= 5 501
imp 13418 89
imp 1227 13419
imp 13420 89
imp 13421 89
all 13422
imp 13423 89
imp 13202 13424
spec 1069 5 2413
spec 13425 1 13426
mp 1025 13427 2413
subst 4943 5 1060 2413 4974
= 231 245
imp 13430 89
all 13431
imp 13432 89
= 231 253
imp 13434 89
all 13435
imp 13436 89
imp 235 13437
imp 13433 13438
spec 450 168 2413
spec 13439 1 13440
spec 363 17 2413
mp 3505 13441 13442
imp 1227 235
spec 13444 1 2413
mp 1059 13445 2413
mp 235 13443 13446
subst 235 1060 5 13429 13447
intro 13448
mp 1061 2413 2413
intro 13450
intro 13451
mp 1063 2413 13452
intro 13453
dne 13454
mp 1061 13449 13455
intro 13456
mp 1059 2413 2413
intro 13458
intro 13459
mp 1063 2413 13460
intro 13461
dne 13462
mp 1059 13457 13463
intro 13464
mp 1064 13465 2413
mp 443 2413 13466
intro 13467
gen 13468
mp 1066 13428 13469
intro 13470
dne 13471
intro 13472
gen 13473
intro 13474
gen 13475
mp 13409 13417 13476
mp 1073 13405 13477
intro 13478
imp 13230 89
= 112 256
imp 13481 89
imp 3693 13482
imp 13483 89
imp 13484 89
all 13485
imp 13486 89
s 8715
= 7 13488
imp 13489 89
all 13490
imp 13491 89
* 1 13488
+ 13493 5
= 112 13494
imp 13495 89
all 13496
imp 13497 89
imp 13498 89
imp 13492 13499
imp 13500 89
imp 13501 89
all 13502
= 247 397
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 395 13508
imp 13509 89
imp 13510 89
all 13511
imp 13512 89
all 13513
spec 533 5 2413
spec 13514 1 13515
spec 531 112 13516
= 127 7557
imp 13518 89
imp 6198 13519
imp 13520 89
imp 13521 89
all 13522
imp 13523 89
spec 13522 1 2413
= 127 378
imp 13526 89
all 13527
imp 13528 89
imp 13529 89
imp 376 13530
imp 13531 89
= 694 397
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 395 13537
imp 13538 89
= 694 416
imp 13540 89
all 13541
imp 13542 89
imp 13543 89
imp 414 13544
imp 13545 89
imp 13539 13546
imp 1197 13547
all 13548
all 13549
= 169 1202
imp 13551 89
all 13552
imp 13553 89
+ 1207 17
= 127 13555
imp 13556 89
all 13557
imp 13558 89
imp 13559 89
imp 13554 13560
imp 13561 89
imp 13562 89
imp 13550 13563
imp 13564 89
imp 13565 89
imp 13532 13566
imp 13567 89
imp 13568 89
all 13569
imp 13570 89
spec 3691 17 2413
s 3026
= 370 13573
imp 13574 89
all 13575
imp 13576 89
* 1 13573
+ 13578 51
= 112 13579
imp 13580 89
all 13581
imp 13582 89
imp 13583 89
imp 13577 13584
imp 13585 89
* 408 127
s 13587
= 407 13588
imp 13589 89
all 13590
imp 13591 89
* 1 13588
+ 13593 405
= 247 13594
imp 13595 89
all 13596
imp 13597 89
imp 13598 89
imp 13592 13599
imp 13600 89
imp 903 13601
imp 1029 13602
all 13603
all 13604
imp 13605 13502
imp 13606 89
imp 13607 89
imp 13586 13608
imp 13609 89
spec 13569 5 2413
mp 13586 2413 2413
= 7 574
imp 13613 89
all 13614
imp 13615 89
* 1 574
+ 13617 5
= 694 13618
imp 13619 89
all 13620
imp 13621 89
imp 13622 89
imp 13616 13623
imp 13624 89
+ 12989 1
* 3495 247
s 13627
= 13626 13628
imp 13629 89
all 13630
imp 13631 89
* 1 13628
+ 13633 1590
= 694 13634
imp 13635 89
all 13636
imp 13637 89
imp 13638 89
imp 13632 13639
imp 13640 89
imp 13625 13641
imp 4497 13642
* 408 694
s 13644
= 407 13645
imp 13646 89
all 13647
imp 13648 89
* 1 13645
+ 13650 405
= 701 13651
imp 13652 89
all 13653
imp 13654 89
imp 13655 89
imp 13649 13656
imp 13657 89
imp 710 13658
imp 3101 13659
all 13660
spec 13661 5 2413
spec 13643 1 13662
= 2825 1103
imp 13664 89
all 13665
imp 13666 89
= 2941 5
imp 13668 89
all 13669
imp 13670 89
imp 13671 5905
imp 4699 13672
spec 5914 694 5915
spec 13673 929 13674
mp 1029 13675 2413
spec 102 694 2413
mp 13667 13676 13677
mp 13148 13663 13678
mp 903 13679 2413
intro 13680
intro 13681
gen 13682
gen 13683
mp 13605 2413 13684
mp 13501 13685 2413
intro 13686
mp 13607 13612 13687
intro 13688
mp 13610 13611 13689
intro 13690
mp 13571 13572 13691
intro 13692
mp 3693 2413 13693
+ 1034 1
* 1765 17
s 13696
= 13695 13697
imp 13698 89
all 13699
imp 13700 89
* 1 13697
+ 13702 1033
= 112 13703
imp 13704 89
all 13705
imp 13706 89
imp 13707 89
imp 13701 13708
imp 13709 89
= 246 13697
imp 13711 89
all 13712
imp 13713 89
+ 13702 127
= 112 13715
imp 13716 89
all 13717
imp 13718 89
imp 13719 89
imp 13714 13720
imp 13721 89
* 4231 112
s 13723
= 1127 13724
imp 13725 89
all 13726
imp 13727 89
* 1 13724
+ 13729 247
= 127 13730
imp 13731 89
all 13732
imp 13733 89
imp 13734 89
imp 13728 13735
imp 13736 89
= 7 13724
imp 13738 89
all 13739
imp 13740 89
+ 13729 5
= 127 13742
imp 13743 89
all 13744
imp 13745 89
imp 13746 89
imp 13741 13747
imp 13748 89
imp 13749 6294
imp 13737 13750
* 3105 127
s 13752
= 169 13753
imp 13754 89
all 13755
imp 13756 89
* 1 13753
+ 13758 17
= 247 13759
imp 13760 89
all 13761
imp 13762 89
imp 13763 89
imp 13757 13764
imp 13765 89
= 7 13753
imp 13767 89
all 13768
imp 13769 89
+ 13758 5
= 247 13771
imp 13772 89
all 13773
imp 13774 89
imp 13775 89
imp 13770 13776
imp 13777 89
imp 13778 104
imp 13766 13779
all 13780
= 169 574
imp 13782 89
all 13783
imp 13784 89
+ 13617 17
= 694 13786
imp 13787 89
all 13788
imp 13789 89
imp 13790 89
imp 13785 13791
imp 13792 89
imp 13625 104
imp 13793 13794
all 13795
all 13796
= 701 648
imp 13798 89
all 13799
imp 13800 89
imp 13801 89
imp 646 13802
imp 13803 89
= 701 774
imp 13805 89
all 13806
imp 13807 89
imp 13808 89
imp 773 13809
imp 13810 89
imp 13811 104
imp 13804 13812
all 13813
all 13814
all 13815
spec 787 17 2413
spec 13816 5 13817
spec 13797 245 13818
spec 13781 112 13819
spec 13751 256 13820
mp 13722 13821 2413
= 1127 248
imp 13823 89
all 13824
imp 13825 89
= 2643 929
imp 13827 89
all 13828
imp 13829 89
s 8718
= 7 13831
imp 13832 89
all 13833
imp 13834 89
* 1 13831
+ 13836 5
= 127 13837
imp 13838 89
all 13839
imp 13840 89
imp 13841 89
imp 13835 13842
imp 13843 89
+ 1202 1
= 13845 13724
imp 13846 89
all 13847
imp 13848 89
+ 13729 1201
= 127 13850
imp 13851 89
all 13852
imp 13853 89
imp 13854 89
imp 13849 13855
imp 13856 89
imp 13844 13857
imp 13830 13858
imp 13148 13602
all 13860
spec 13861 127 2413
spec 13859 1 13862
spec 92 245 2413
mp 13826 13863 13864
mp 13501 13865 2413
mp 13710 13822 13866
mp 13481 13694 13867
intro 13868
mp 13484 13525 13869
intro 13870
mp 13524 2413 13871
intro 13872
gen 13873
mp 13503 13517 13874
intro 13875
dne 13876
intro 13877
mp 1013 2413 2413
intro 13879
intro 13880
mp 1015 2413 13881
intro 13882
dne 13883
mp 1013 13878 13884
intro 13885
mp 936 2413 2413
intro 13887
intro 13888
mp 1015 2413 13889
intro 13890
dne 13891
mp 936 13886 13892
intro 13893
mp 1016 2413 2413
intro 13895
intro 13896
mp 1018 2413 13897
intro 13898
dne 13899
mp 1016 13894 13900
intro 13901
mp 385 2413 2413
intro 13903
intro 13904
mp 1018 2413 13905
intro 13906
dne 13907
mp 385 13902 13908
intro 13909
mp 1019 13910 2413
mp 13487 2413 13911
intro 13912
gen 13913
mp 1021 2413 13914
intro 13915
dne 13916
mp 13480 2413 13917
intro 13918
gen 13919
mp 1024 2413 13920
intro 13921
dne 13922
intro 13923
gen 13924
gen 13925
mp 1070 13479 13926
intro 13927
= 5 51
= 17 51
= 246 13573
imp 13931 89
all 13932
imp 13933 89
+ 13578 127
= 112 13935
imp 13936 89
all 13937
imp 13938 89
imp 13939 89
imp 13934 13940
imp 13941 89
= 7 13573
imp 13943 89
all 13944
imp 13945 89
+ 13578 5
= 112 13947
imp 13948 89
all 13949
imp 13950 89
imp 13951 89
imp 13946 13952
imp 13953 89
imp 13954 2354
imp 13942 13955
s 3028
= 169 13957
imp 13958 89
all 13959
imp 13960 89
* 1 13957
+ 13962 17
= 127 13963
imp 13964 89
all 13965
imp 13966 89
imp 13967 89
imp 13961 13968
imp 13969 89
= 7 13957
imp 13971 89
all 13972
imp 13973 89
+ 13962 5
= 127 13975
imp 13976 89
all 13977
imp 13978 89
imp 13979 89
imp 13974 13980
imp 13981 89
imp 13982 104
imp 13970 13983
all 13984
= 694 648
imp 13986 89
all 13987
imp 13988 89
imp 13989 89
imp 646 13990
imp 13991 89
= 694 774
imp 13993 89
all 13994
imp 13995 89
imp 13996 89
imp 773 13997
imp 13998 89
imp 13999 104
imp 13992 14000
all 14001
all 14002
all 14003
spec 787 5 2413
spec 14004 1 14005
spec 785 0 14006
spec 13985 17 14007
spec 13956 51 14008
mp 986 14009 2413
mp 385 14010 2413
intro 14011
mp 986 2413 2413
intro 14013
intro 14014
mp 988 2413 14015
intro 14016
dne 14017
mp 986 14012 14018
intro 14019
mp 427 2413 2413
intro 14021
intro 14022
mp 988 2413 14023
intro 14024
dne 14025
mp 427 14020 14026
intro 14027
mp 989 2413 2413
intro 14029
intro 14030
mp 991 2413 14031
intro 14032
dne 14033
mp 989 14028 14034
intro 14035
mp 991 2413 13905
intro 14037
dne 14038
mp 385 14036 14039
intro 14040
mp 992 14041 2413
mp 13930 2413 14042
intro 14043
gen 14044
mp 994 2413 14045
intro 14046
dne 14047
mp 13929 2413 14048
intro 14049
gen 14050
mp 997 2413 14051
intro 14052
dne 14053
intro 14054
gen 14055
mp 1001 13928 14056
intro 14057
imp 1025 89
all 14059
imp 14060 89
imp 973 14061
all 14062
imp 998 89
all 14064
imp 14065 89
ind 973
spec 14064 51 2413
mp 439 14068 2413
intro 14069
mp 14066 14067 14070
imp 13202 89
all 14072
imp 14073 89
spec 14072 58 2413
s 4137
+ 14076 1
= 14077 13153
imp 14078 89
all 14079
imp 14080 89
+ 13158 4137
= 17 14082
imp 14083 89
all 14084
imp 14085 89
imp 14086 89
imp 14081 14087
imp 14088 89
imp 14089 89
imp 13151 14090
imp 14091 89
imp 14092 89
imp 385 14093
imp 14094 89
imp 14095 89
all 14096
imp 14097 89
imp 14098 89
all 14099
imp 14100 89
imp 1059 14101
spec 969 5 2413
spec 14102 1 14103
mp 928 14104 2413
mp 967 14075 14105
intro 14106
mp 14074 2413 14107
intro 14108
gen 14109
mp 972 2413 14110
intro 14111
dne 14112
intro 14113
gen 14114
mp 14063 14071 14115
mp 974 14058 14116
intro 14117
* 248 127
s 14119
+ 14120 1
= 14121 13153
imp 14122 89
all 14123
imp 14124 89
+ 13158 14119
= 17 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
imp 14133 89
imp 13151 14134
imp 14135 89
imp 14136 89
imp 385 14137
imp 14138 89
imp 14139 89
all 14140
imp 14141 89
imp 14142 89
all 14143
imp 14144 89
* 929 247
s 14146
+ 14147 1
= 14148 13239
imp 14149 89
all 14150
imp 14151 89
+ 13244 14146
= 17 14153
imp 14154 89
all 14155
imp 14156 89
imp 14157 89
imp 14152 14158
imp 14159 89
imp 14160 89
imp 13237 14161
imp 14162 89
imp 14163 89
imp 385 14164
imp 14165 89
imp 14166 89
all 14167
imp 14168 89
imp 14169 89
all 14170
imp 14171 89
= 7 571
imp 14173 89
all 14174
imp 14175 89
* 1 571
+ 14177 5
= 694 14178
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 14176 14183
imp 14184 89
imp 14185 404
imp 13234 14186
all 14187
all 14188
imp 14189 89
imp 14160 14190
imp 14191 89
imp 14192 89
all 14193
imp 14194 89
imp 14195 89
all 14196
imp 710 404
imp 3101 14198
all 14199
all 14200
imp 14201 89
imp 13317 14202
imp 14203 89
imp 14204 89
all 14205
imp 14206 89
imp 14207 89
all 14208
imp 14209 89
* 268 17
= 879 848
imp 14212 89
all 14213
imp 14214 89
imp 14215 89
imp 845 14216
imp 14217 89
imp 14218 404
imp 839 14219
all 14220
all 14221
imp 14222 89
imp 835 14223
imp 14224 89
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
all 14229
imp 14230 89
all 14231
all 14232
spec 871 5 2413
spec 14233 1 14234
spec 869 268 14235
spec 14210 14211 14236
* 1103 694
s 14238
+ 14239 1
= 14240 3107
imp 14241 89
all 14242
imp 14243 89
+ 3112 14238
= 17 14245
imp 14246 89
all 14247
imp 14248 89
imp 14249 89
imp 14244 14250
imp 14251 89
imp 14252 89
imp 3104 14253
imp 14254 89
imp 14255 89
imp 385 14256
imp 14257 89
imp 14258 89
all 14259
imp 14260 89
imp 14261 89
all 14262
imp 14263 89
* 1303 701
s 14265
+ 14266 1
= 14267 3276
imp 14268 89
all 14269
imp 14270 89
+ 3281 14265
= 17 14272
imp 14273 89
all 14274
imp 14275 89
imp 14276 89
imp 14271 14277
imp 14278 89
imp 14279 89
imp 3273 14280
imp 14281 89
imp 14282 89
imp 385 14283
imp 14284 89
imp 14285 89
all 14286
imp 14287 89
imp 14288 89
all 14289
imp 14290 89
= 112 378
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
imp 376 14296
imp 14297 89
= 247 416
imp 14299 89
all 14300
imp 14301 89
imp 14302 89
imp 414 14303
imp 14304 89
imp 13510 14305
imp 3101 14306
all 14307
all 14308
= 112 14245
imp 14310 89
all 14311
imp 14312 89
imp 14313 89
imp 14244 14314
imp 14315 89
imp 14316 89
imp 14309 14317
imp 14318 89
imp 14319 89
imp 14298 14320
imp 14321 89
imp 14322 89
all 14323
imp 14324 89
spec 14289 5 2413
spec 14323 1 2413
= 370 13957
imp 14328 89
all 14329
imp 14330 89
+ 13962 51
= 127 14332
imp 14333 89
all 14334
imp 14335 89
imp 14336 89
imp 14331 14337
imp 14338 89
= 231 929
imp 14340 89
all 14341
imp 14342 89
= 231 1103
imp 14344 89
all 14345
imp 14346 89
* 51 127
s 14348
= 7 14349
imp 14350 89
all 14351
imp 14352 89
* 1 14349
+ 14354 5
= 247 14355
imp 14356 89
all 14357
imp 14358 89
imp 14359 89
imp 14353 14360
imp 14361 89
imp 14362 13954
imp 14347 14363
spec 14188 0 2413
spec 14364 51 14365
spec 363 247 2413
mp 14343 14366 14367
mp 14339 14368 2413
mp 385 2413 14369
= 5 701
imp 14371 89
* 408 247
s 14373
= 407 14374
imp 14375 89
all 14376
imp 14377 89
* 1 14374
+ 14379 405
= 694 14380
imp 14381 89
all 14382
imp 14383 89
imp 14384 89
imp 14378 14385
imp 14386 89
= 3256 1303
imp 14388 89
all 14389
imp 14390 89
= 3496 1268
imp 14392 89
all 14393
imp 14394 89
* 3495 694
s 14396
= 7 14397
imp 14398 89
all 14399
imp 14400 89
* 1 14397
+ 14402 5
= 701 14403
imp 14404 89
all 14405
imp 14406 89
imp 14407 89
imp 14401 14408
imp 14409 89
* 3495 127
s 14411
= 7 14412
imp 14413 89
all 14414
imp 14415 89
* 1 14412
+ 14417 5
= 247 14418
imp 14419 89
all 14420
imp 14421 89
imp 14422 89
imp 14416 14423
imp 14424 89
imp 14410 14425
imp 14395 14426
imp 855 14185
imp 3270 14428
all 14429
spec 14430 6 2413
spec 14427 58 14431
= 3496 6
imp 14433 89
all 14434
imp 14435 89
imp 5905 14436
spec 175 6 2413
spec 14437 701 14438
mp 1197 14439 2413
mp 14391 14432 14440
= 269 879
imp 14442 89
all 14443
imp 14444 89
* 268 694
s 14446
= 7 14447
imp 14448 89
all 14449
imp 14450 89
* 1 14447
+ 14452 5
= 701 14453
imp 14454 89
all 14455
imp 14456 89
imp 14457 89
imp 14451 14458
imp 14459 89
= 13626 14397
imp 14461 89
all 14462
imp 14463 89
+ 14402 1590
= 701 14465
imp 14466 89
all 14467
imp 14468 89
imp 14469 89
imp 14464 14470
imp 14471 89
imp 14460 14472
imp 14445 14473
* 408 701
s 14475
= 407 14476
imp 14477 89
all 14478
imp 14479 89
* 1 14476
+ 14481 405
= 846 14482
imp 14483 89
all 14484
imp 14485 89
imp 14486 89
imp 14480 14487
imp 14488 89
imp 855 14489
imp 1299 14490
all 14491
spec 14492 5 2413
spec 14474 1 14493
mp 1197 14494 2413
all 14430
imp 1534 889
all 14497
all 14498
= 269 1268
imp 14500 89
all 14501
imp 14502 89
imp 781 14460
imp 14503 14504
imp 14499 14505
* 168 879
s 14507
= 7 14508
imp 14509 89
all 14510
imp 14511 89
* 1 14508
+ 14513 5
= 1117 14514
imp 14515 89
all 14516
imp 14517 89
imp 14518 89
imp 14512 14519
imp 14520 89
imp 14521 855
imp 1498 14522
all 14523
all 14524
imp 14185 855
imp 3270 14526
imp 14525 14527
all 14528
* 168 1117
s 14530
= 7 14531
imp 14532 89
all 14533
imp 14534 89
* 1 14531
+ 14536 5
= 1260 14537
imp 14538 89
all 14539
imp 14540 89
imp 14541 89
imp 14535 14542
imp 14543 89
imp 14544 888
imp 693 14545
all 14546
all 14547
imp 710 888
imp 896 14549
imp 14548 14550
all 14551
all 14552
* 168 1260
s 14554
= 7 14555
imp 14556 89
all 14557
imp 14558 89
* 1 14555
+ 14560 5
= 1165 14561
imp 14562 89
all 14563
imp 14564 89
imp 14565 89
imp 14559 14566
imp 14567 89
= 1117 703
imp 14569 89
all 14570
imp 14571 89
imp 14572 89
imp 700 14573
imp 14574 89
imp 14568 14575
imp 693 14576
all 14577
all 14578
= 846 800
imp 14580 89
all 14581
imp 14582 89
imp 14583 89
imp 798 14584
imp 14585 89
imp 14586 14521
imp 896 14587
imp 14579 14588
all 14589
all 14590
all 14591
* 168 1165
s 14593
= 7 14594
imp 14595 89
all 14596
imp 14597 89
* 1 14594
+ 14599 5
= 1128 14600
imp 14601 89
all 14602
imp 14603 89
imp 14604 89
imp 14598 14605
imp 14606 89
imp 14607 710
imp 693 14608
all 14609
all 14610
imp 903 14544
imp 896 14612
imp 14611 14613
all 14614
all 14615
all 14616
all 14617
= 1157 881
imp 14619 89
all 14620
imp 14621 89
imp 14622 89
imp 878 14623
imp 14624 89
imp 14625 710
imp 693 14626
all 14627
all 14628
= 1165 703
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
imp 700 14634
imp 14635 89
imp 903 14636
imp 896 14637
imp 14629 14638
all 14639
all 14640
all 14641
all 14642
all 14643
spec 912 247 2413
spec 14644 127 14645
spec 14618 112 14646
spec 14592 17 14647
spec 14553 1103 14648
spec 14529 5 14649
spec 14506 1 14650
mp 14496 14651 2413
mp 13234 14652 2413
mp 404 14653 2413
mp 14185 14495 14654
mp 14387 14441 14655
intro 14656
= 25 846
imp 14658 89
all 14659
imp 14660 89
imp 292 5905
imp 121 14662
spec 210 5 2413
spec 14663 701 14664
= 269 6
imp 14666 89
all 14667
imp 14668 89
imp 14669 121
spec 466 5 2413
spec 14670 701 14671
mp 13234 14672 2413
mp 14661 14665 14673
mp 14372 14674 2413
mp 1197 14657 14675
mp 423 2413 14676
intro 14677
* 6 17
s 14679
+ 14680 1
* 3089 127
s 14682
= 14681 14683
imp 14684 89
all 14685
imp 14686 89
* 1 14683
+ 14688 14679
= 247 14689
imp 14690 89
all 14691
imp 14692 89
imp 14693 89
imp 14687 14694
imp 14695 89
subst 4943 5 701 2413 4974
+ 1270 1
* 1538 127
s 14699
= 14698 14700
imp 14701 89
all 14702
imp 14703 89
* 1 14700
+ 14705 1269
= 247 14706
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 14704 14711
imp 14712 89
= 7 7563
imp 14714 89
all 14715
imp 14716 89
* 1 7563
+ 14718 5
= 127 14719
imp 14720 89
all 14721
imp 14722 89
imp 14723 89
imp 14717 14724
imp 14725 89
= 1104 7563
imp 14727 89
all 14728
imp 14729 89
+ 14718 701
= 127 14731
imp 14732 89
all 14733
imp 14734 89
imp 14735 89
imp 14730 14736
imp 14737 89
= 2840 7590
imp 14739 89
all 14740
imp 14741 89
* 1 7590
+ 14743 846
= 247 14744
imp 14745 89
all 14746
imp 14747 89
imp 14748 89
imp 14742 14749
imp 14750 89
= 7 7590
imp 14752 89
all 14753
imp 14754 89
+ 14743 5
= 247 14756
imp 14757 89
all 14758
imp 14759 89
imp 14760 89
imp 14755 14761
imp 14762 89
imp 14763 12823
imp 14751 14764
= 169 7617
imp 14766 89
all 14767
imp 14768 89
* 1 7617
+ 14770 17
= 694 14771
imp 14772 89
all 14773
imp 14774 89
imp 14775 89
imp 14769 14776
imp 14777 89
= 7 7617
imp 14779 89
all 14780
imp 14781 89
+ 14770 5
= 694 14783
imp 14784 89
all 14785
imp 14786 89
imp 14787 89
imp 14782 14788
imp 14789 89
imp 14790 104
imp 14778 14791
all 14792
= 169 14447
imp 14794 89
all 14795
imp 14796 89
+ 14452 17
= 701 14798
imp 14799 89
all 14800
imp 14801 89
imp 14802 89
imp 14797 14803
imp 14804 89
imp 14460 104
imp 14805 14806
all 14807
all 14808
= 846 648
imp 14810 89
all 14811
imp 14812 89
imp 14813 89
imp 646 14814
imp 14815 89
= 846 774
imp 14817 89
all 14818
imp 14819 89
imp 14820 89
imp 773 14821
imp 14822 89
imp 14823 104
imp 14816 14824
all 14825
all 14826
all 14827
spec 787 112 2413
spec 14828 17 14829
spec 14809 701 14830
spec 14793 694 14831
spec 14765 1 14832
* 1303 247
s 14834
= 1104 14835
imp 14836 89
all 14837
imp 14838 89
* 1 14835
+ 14840 701
= 694 14841
imp 14842 89
all 14843
imp 14844 89
imp 14845 89
imp 14839 14846
imp 14847 89
= 2840 1303
imp 14849 89
all 14850
imp 14851 89
= 5208 1268
imp 14853 89
all 14854
imp 14855 89
* 1268 694
s 14857
= 7 14858
imp 14859 89
all 14860
imp 14861 89
* 1 14858
+ 14863 5
= 701 14864
imp 14865 89
all 14866
imp 14867 89
imp 14868 89
imp 14862 14869
imp 14870 89
imp 14871 14763
imp 14856 14872
spec 14430 701 2413
spec 14873 694 14874
spec 92 1103 2413
mp 14852 14875 14876
mp 14848 14877 2413
mp 14738 14833 14878
= 169 611
imp 14880 89
all 14881
imp 14882 89
* 1 611
+ 14884 17
= 247 14885
imp 14886 89
all 14887
imp 14888 89
imp 14889 89
imp 14883 14890
imp 14891 89
subst 14892 5 701 2413 2413
mp 14726 14879 14893
subst 14713 694 1 14894 2413
subst 14696 701 5 14697 14895
mp 423 2413 14896
intro 14897
mp 14372 14678 14898
intro 14899
dne 14900
intro 14901
intro 14902
gen 14903
gen 14904
mp 13237 2413 14905
mp 14160 14906 2413
intro 14907
mp 14163 14370 14908
intro 14909
mp 14166 14327 14910
intro 14911
mp 14325 14326 14912
intro 14913
intro 14914
mp 14189 2413 2413
intro 14916
intro 14917
mp 14191 2413 14918
intro 14919
dne 14920
mp 14189 14915 14921
intro 14922
mp 14160 2413 2413
intro 14924
intro 14925
mp 14191 2413 14926
intro 14927
dne 14928
mp 14160 14923 14929
intro 14930
mp 14192 14931 2413
mp 14291 2413 14932
intro 14933
gen 14934
mp 14194 2413 14935
intro 14936
dne 14937
mp 14264 2413 14938
intro 14939
gen 14940
mp 14197 14237 14941
intro 14942
dne 14943
intro 14944
mp 835 2413 2413
intro 14946
intro 14947
mp 918 2413 14948
intro 14949
dne 14950
mp 835 14945 14951
intro 14952
mp 916 2413 2413
intro 14954
intro 14955
mp 918 2413 14956
intro 14957
dne 14958
mp 916 14953 14959
intro 14960
mp 919 2413 2413
intro 14962
intro 14963
mp 921 2413 14964
intro 14965
dne 14966
mp 919 14961 14967
intro 14968
mp 921 2413 13905
intro 14970
dne 14971
mp 385 14969 14972
intro 14973
mp 922 14974 2413
mp 14172 2413 14975
intro 14976
gen 14977
mp 924 2413 14978
intro 14979
dne 14980
mp 14145 2413 14981
intro 14982
gen 14983
mp 927 2413 14984
intro 14985
dne 14986
intro 14987
gen 14988
gen 14989
mp 970 14118 14990
intro 14991
* 268 701
s 14993
= 7 14994
imp 14995 89
all 14996
imp 14997 89
* 1 14994
+ 14999 5
= 846 15000
imp 15001 89
all 15002
imp 15003 89
imp 15004 89
imp 14998 15005
imp 15006 89
imp 15007 89
all 15008
imp 888 89
all 15010
imp 15011 89
= 1117 397
imp 15013 89
all 15014
imp 15015 89
imp 15016 89
imp 395 15017
imp 15018 89
imp 15019 89
all 15020
imp 15021 89
all 15022
spec 533 694 2413
spec 15023 247 15024
spec 15012 5 15025
= 169 14994
imp 15027 89
all 15028
imp 15029 89
+ 14999 17
= 846 15031
imp 15032 89
all 15033
imp 15034 89
imp 15035 89
imp 15030 15036
imp 15037 89
* 245 846
s 15039
= 7 15040
imp 15041 89
all 15042
imp 15043 89
* 1 15040
+ 15045 5
= 879 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15044 15051
imp 15052 89
* 245 694
s 15054
= 169 15055
imp 15056 89
all 15057
imp 15058 89
* 1 15055
+ 15060 17
= 701 15061
imp 15062 89
all 15063
imp 15064 89
imp 15065 89
imp 15059 15066
imp 15067 89
= 7 15055
imp 15069 89
all 15070
imp 15071 89
+ 15060 5
= 701 15073
imp 15074 89
all 15075
imp 15076 89
imp 15077 89
imp 15072 15078
imp 15079 89
imp 15080 104
imp 15068 15081
* 248 701
s 15083
= 169 15084
imp 15085 89
all 15086
imp 15087 89
* 1 15084
+ 15089 17
= 846 15090
imp 15091 89
all 15092
imp 15093 89
imp 15094 89
imp 15088 15095
imp 15096 89
= 7 15084
imp 15098 89
all 15099
imp 15100 89
+ 15089 5
= 846 15102
imp 15103 89
all 15104
imp 15105 89
imp 15106 89
imp 15101 15107
imp 15108 89
imp 15109 104
imp 15097 15110
all 15111
* 268 846
s 15113
= 169 15114
imp 15115 89
all 15116
imp 15117 89
* 1 15114
+ 15119 17
= 879 15120
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
imp 15118 15125
imp 15126 89
= 7 15114
imp 15128 89
all 15129
imp 15130 89
+ 15119 5
= 879 15132
imp 15133 89
all 15134
imp 15135 89
imp 15136 89
imp 15131 15137
imp 15138 89
imp 15139 104
imp 15127 15140
all 15141
all 15142
= 1117 648
imp 15144 89
all 15145
imp 15146 89
imp 15147 89
imp 646 15148
imp 15149 89
= 1117 774
imp 15151 89
all 15152
imp 15153 89
imp 15154 89
imp 773 15155
imp 15156 89
imp 15157 104
imp 15150 15158
all 15159
all 15160
all 15161
spec 787 247 2413
spec 15162 127 15163
spec 15143 17 15164
spec 15112 1 15165
spec 15082 5 15166
imp 15053 15080
imp 1714 15168
imp 839 14522
all 15170
spec 15171 17 2413
spec 15169 1 15172
mp 2039 15173 2413
mp 15007 15174 2413
mp 13625 15167 15175
mp 13793 15176 2413
subst 15053 1 5 15177 2413
mp 15038 2413 15178
intro 15179
gen 15180
mp 15009 15026 15181
intro 15182
dne 15183
intro 15184
intro 15185
intro 15186
gen 15187
gen 15188
gen 15189
gen 15190
gen 15191
gen 15192
gen 15193
mp 913 14992 15194
intro 15195
imp 558 482
imp 235 15197
all 15198
+ 247 17
+ 15200 1
= 15201 5
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
imp 15199 15206
imp 15207 89
imp 15208 89
imp 235 15209
imp 15210 89
imp 15211 89
all 15212
+ 1392 1
= 15214 5
imp 15215 89
all 15216
imp 15217 89
imp 15218 89
imp 485 15219
imp 15220 89
imp 15221 89
imp 235 15222
imp 15223 89
imp 15224 89
all 15225
imp 15226 89
spec 495 113 2413
spec 15227 5 15228
imp 888 404
imp 1029 15230
all 15231
all 15232
imp 15233 89
imp 1085 15234
imp 15235 89
imp 15236 89
all 15237
imp 15238 89
imp 15239 89
all 15240
imp 15241 89
imp 855 807
imp 839 15243
all 15244
all 15245
imp 15246 89
all 15247
imp 5031 482
imp 235 15249
all 15250
= 1111 5
imp 15252 89
all 15253
imp 15254 89
imp 888 807
imp 1029 15256
all 15257
all 15258
imp 15259 89
all 15260
imp 15261 89
imp 15255 15262
imp 15251 15263
imp 235 15264
imp 14521 807
imp 693 15266
all 15267
all 15268
imp 15269 89
all 15270
imp 15271 89
imp 11188 15272
imp 485 15273
imp 235 15274
all 15275
= 1260 703
imp 15277 89
all 15278
imp 15279 89
imp 15280 89
imp 700 15281
imp 15282 89
imp 15283 807
imp 693 15284
all 15285
all 15286
imp 15287 89
all 15288
imp 15289 89
imp 13671 15290
imp 485 15291
imp 235 15292
all 15293
all 15294
spec 820 127 2413
spec 15295 112 15296
spec 15276 17 15297
spec 15265 1 15298
mp 235 15299 2413
mp 15199 15300 2413
= 2150 15200
imp 15302 89
all 15303
imp 15304 89
= 1111 1392
imp 15306 89
all 15307
imp 15308 89
imp 15218 15255
imp 15309 15310
= 2825 17
imp 15312 89
all 15313
imp 15314 89
imp 108 11188
imp 15315 15316
all 15317
spec 125 127 2413
spec 15318 3918 15319
spec 15311 1 15320
= 3918 3918
spec 15303 5 2413
refl 3918
law 15324
mp 15322 15323 15325
intro 15326
mp 15305 15321 15327
mp 15205 15328 2413
mp 4955 15301 15329
imp 14521 404
imp 1197 15331
all 15332
all 15333
imp 15334 89
imp 3618 15335
imp 15336 89
imp 15337 89
all 15338
imp 15339 89
imp 15340 89
all 15341
imp 15342 89
= 246 14076
imp 15344 89
all 15345
imp 15346 89
* 1 14076
+ 15348 127
= 5 15349
imp 15350 89
all 15351
imp 15352 89
imp 15353 89
imp 15347 15354
imp 15355 89
= 127 14178
imp 15357 89
all 15358
imp 15359 89
imp 15360 89
imp 14176 15361
imp 15362 89
= 112 14178
imp 15364 89
all 15365
imp 15366 89
imp 15367 89
imp 14176 15368
imp 15369 89
imp 15363 15370
imp 1029 15371
all 15372
all 15373
imp 15374 89
imp 15356 15375
imp 15376 89
imp 15377 89
all 15378
imp 5031 606
imp 235 15380
all 15381
imp 3934 679
imp 235 15383
all 15384
s 11369
= 169 15386
imp 15387 89
all 15388
imp 15389 89
* 1 15386
+ 15391 17
= 5 15392
imp 15393 89
all 15394
imp 15395 89
imp 15396 89
imp 15390 15397
imp 15398 89
= 247 703
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 700 15404
imp 15405 89
imp 15406 717
imp 1197 15407
all 15408
all 15409
imp 15410 89
imp 15399 15411
imp 15412 89
imp 15413 89
all 15414
imp 15415 89
imp 478 15416
imp 15385 15417
imp 309 15418
imp 478 562
imp 235 15420
all 15421
= 5 13786
imp 15423 89
all 15424
imp 15425 89
imp 15426 89
imp 13785 15427
imp 15428 89
= 694 848
imp 15430 89
all 15431
imp 15432 89
imp 15433 89
imp 845 15434
imp 15435 89
= 112 848
imp 15437 89
all 15438
imp 15439 89
imp 15440 89
imp 845 15441
imp 15442 89
imp 15436 15443
imp 693 15444
all 15445
all 15446
imp 15447 89
imp 15429 15448
imp 15449 89
imp 15450 89
all 15451
imp 15452 89
imp 558 15453
imp 15422 15454
imp 554 15455
all 15456
spec 733 1 2413
spec 732 5 15458
spec 15457 112 15459
spec 15419 17 15460
mp 443 15461 2413
mp 15382 15462 2413
= 15214 17
imp 15464 89
all 15465
imp 15466 89
= 113 1392
imp 15468 89
all 15469
imp 15470 89
= 128 4599
imp 15472 89
all 15473
imp 15474 89
+ 4599 1
= 15476 5
imp 15477 89
all 15478
imp 15479 89
imp 15480 792
imp 15475 15481
= 2150 17
imp 15483 89
all 15484
imp 15485 89
imp 108 4955
imp 15486 15487
all 15488
spec 125 17 2413
spec 15489 15200 15490
spec 15482 5 15491
+ 17 247
= 15493 15200
spec 15469 247 2413
spec 4838 247 4839
mp 15494 15495 15496
intro 15497
mp 15471 15492 15498
mp 15467 15499 2413
mp 117 15463 15500
= 2643 1890
imp 15502 89
all 15503
imp 15504 89
+ 1895 694
= 17 15506
imp 15507 89
all 15508
imp 15509 89
imp 15510 89
imp 15505 15511
imp 15512 89
imp 14544 404
imp 1885 15514
all 15515
all 15516
imp 15517 89
imp 15513 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
imp 15523 89
all 15524
imp 15525 89
spec 15524 1 2413
imp 888 15370
imp 1029 15528
all 15529
all 15530
imp 15531 89
imp 15356 15532
imp 15533 89
spec 15338 17 2413
mp 15356 2413 2413
= 247 14453
imp 15537 89
all 15538
imp 15539 89
imp 15540 89
imp 14451 15541
imp 15542 89
= 127 14453
imp 15544 89
all 15545
imp 15546 89
imp 15547 89
imp 14451 15548
imp 15549 89
imp 15543 15550
imp 4699 15551
= 247 848
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 845 15557
imp 15558 89
imp 15436 15559
imp 1885 15560
all 15561
spec 15562 5 2413
spec 15552 1 15563
mp 1029 15564 2413
* 268 879
s 15566
= 7 15567
imp 15568 89
all 15569
imp 15570 89
* 1 15567
+ 15572 5
= 1117 15573
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 15571 15578
imp 15579 89
imp 15580 15543
imp 4699 15581
imp 14544 15436
imp 1885 15583
all 15584
spec 15585 5 2413
spec 15582 1 15586
mp 1029 15587 2413
mp 888 15588 2413
mp 15363 15565 15589
intro 15590
intro 15591
gen 15592
gen 15593
mp 15531 15536 15594
intro 15595
mp 15534 15535 15596
intro 15597
mp 15340 15527 15598
intro 15599
intro 15600
mp 15374 2413 2413
intro 15602
intro 15603
mp 15376 2413 15604
intro 15605
dne 15606
mp 15374 15601 15607
intro 15608
intro 15536
intro 15610
mp 15376 2413 15611
intro 15612
dne 15613
mp 15356 15609 15614
intro 15615
mp 15377 15616 2413
mp 15526 2413 15617
intro 15618
gen 15619
mp 15379 15501 15620
intro 15621
dne 15622
mp 15343 2413 15623
intro 15624
gen 15625
mp 15248 15330 15626
intro 15627
dne 15628
intro 15629
mp 15205 2413 2413
intro 15631
intro 15632
mp 15207 2413 15633
intro 15634
dne 15635
mp 15205 15630 15636
intro 15637
mp 15199 2413 2413
intro 15639
intro 15640
mp 15207 2413 15641
intro 15642
dne 15643
mp 15199 15638 15644
intro 15645
mp 15208 2413 2413
intro 15647
intro 15648
mp 15210 2413 15649
intro 15650
dne 15651
mp 15208 15646 15652
intro 15653
mp 235 2413 2413
intro 15655
intro 15656
mp 15210 2413 15657
intro 15658
dne 15659
mp 235 15654 15660
intro 15661
mp 15211 15662 2413
mp 15242 2413 15663
intro 15664
gen 15665
mp 15213 15229 15666
intro 15667
dne 15668
gen 15669
gen 15670
gen 15671
gen 15672
mp 872 15196 15673
intro 15674
= 169 127
imp 15676 89
all 15677
imp 15678 89
imp 855 15370
imp 15679 15680
all 15681
all 15682
imp 15683 89
all 15684
imp 15685 89
imp 478 15686
all 15687
spec 15687 5 2413
spec 92 5 2413
mp 5935 15689 15690
intro 15691
= 169 245
imp 15693 89
all 15694
imp 15695 89
imp 15696 15680
all 15697
all 15698
imp 15699 89
all 15700
imp 15701 89
imp 349 15702
imp 15687 15703
all 15704
imp 389 808
all 15706
all 15707
imp 15708 89
all 15709
imp 15710 89
imp 3354 15711
ind 15687
= 0 397
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 395 15718
imp 15719 89
imp 14185 15720
imp 389 15721
all 15722
all 15723
spec 15709 0 2413
imp 97 5905
imp 3437 15726
spec 5914 0 5915
spec 15727 5 15728
mp 389 15729 2413
spec 97 5 2413
mp 3354 15730 15731
mp 5900 5901 15732
intro 15733
dne 15734
intro 15735
intro 15736
gen 15737
gen 15738
mp 15724 15725 15739
intro 15740
intro 15741
mp 15712 15713 15742
mp 478 2413 2413
= 169 248
imp 15745 89
all 15746
imp 15747 89
imp 888 717
imp 15748 15749
all 15750
all 15751
imp 15752 89
all 15753
imp 15754 89
imp 14460 89
all 15756
imp 855 89
all 15758
imp 15759 89
= 879 397
imp 15761 89
all 15762
imp 15763 89
imp 15764 89
imp 395 15765
imp 15766 89
imp 15767 89
all 15768
imp 15769 89
all 15770
spec 533 247 2413
spec 15771 127 15772
spec 15760 5 15773
imp 14521 15443
imp 933 15775
all 15776
all 15777
imp 15778 89
all 15779
imp 15780 89
* 245 247
s 15782
= 169 15783
imp 15784 89
all 15785
imp 15786 89
* 1 15783
+ 15788 17
= 5 15789
imp 15790 89
all 15791
imp 15792 89
imp 15793 89
imp 15787 15794
imp 15795 89
imp 15559 15443
imp 839 15797
all 15798
all 15799
imp 15800 89
imp 15796 15801
imp 15802 89
imp 15803 89
all 15804
= 59 694
imp 15806 89
all 15807
imp 15808 89
imp 5031 15809
imp 235 15810
all 15811
* 248 694
s 15813
= 169 15814
imp 15815 89
all 15816
imp 15817 89
* 1 15814
+ 15819 17
= 5 15820
imp 15821 89
all 15822
imp 15823 89
imp 15824 89
imp 15818 15825
imp 15826 89
= 694 881
imp 15828 89
all 15829
imp 15830 89
imp 15831 89
imp 878 15832
imp 15833 89
= 112 881
imp 15835 89
all 15836
imp 15837 89
imp 15838 89
imp 878 15839
imp 15840 89
imp 15834 15841
imp 1029 15842
all 15843
all 15844
imp 15845 89
imp 15827 15846
imp 15847 89
imp 15848 89
all 15849
imp 15850 89
imp 5031 15851
imp 15812 15852
imp 2568 15853
= 59 701
imp 15855 89
all 15856
imp 15857 89
imp 478 15858
imp 235 15859
all 15860
= 5 15031
imp 15862 89
all 15863
imp 15864 89
imp 15865 89
imp 15030 15866
imp 15867 89
= 701 14514
imp 15869 89
all 15870
imp 15871 89
imp 15872 89
imp 14512 15873
imp 15874 89
= 112 14514
imp 15876 89
all 15877
imp 15878 89
imp 15879 89
imp 14512 15880
imp 15881 89
imp 15875 15882
imp 693 15883
all 15884
all 15885
imp 15886 89
imp 15868 15887
imp 15888 89
imp 15889 89
all 15890
imp 15891 89
imp 3934 15892
imp 15861 15893
imp 2653 15894
all 15895
= 846 703
imp 15897 89
all 15898
imp 15899 89
imp 15900 89
imp 700 15901
imp 15902 89
imp 15903 717
imp 693 15904
all 15905
all 15906
imp 15907 89
imp 689 15908
imp 15909 89
imp 15910 89
all 15911
imp 15912 89
imp 478 15913
imp 682 15914
imp 309 15915
all 15916
all 15917
spec 733 5 2413
spec 15918 112 15919
spec 15896 17 15920
spec 15854 1 15921
mp 554 15922 2413
= 8 701
imp 15924 89
all 15925
imp 15926 89
imp 15927 15809
imp 235 15928
spec 15929 1 2413
mp 235 15930 2413
= 128 694
imp 15932 89
all 15933
imp 15934 89
= 25 247
imp 15936 89
all 15937
imp 15938 89
imp 4955 108
imp 15939 15940
spec 125 1 2413
spec 124 112 15942
spec 15941 247 15943
mp 558 15944 2413
mp 15935 15945 2413
mp 3934 15931 15946
intro 15947
intro 15948
gen 15949
mp 565 15923 15950
= 2825 127
imp 15952 89
all 15953
imp 15954 89
imp 13671 108
imp 14661 15956
spec 124 694 15942
spec 15957 112 15958
* 245 701
s 15960
= 7 15961
imp 15962 89
all 15963
imp 15964 89
* 1 15961
+ 15966 5
= 846 15967
imp 15968 89
all 15969
imp 15970 89
imp 15971 89
imp 15965 15972
imp 15973 89
= 8 846
imp 15975 89
all 15976
imp 15977 89
imp 15974 15978
= 8 879
imp 15980 89
all 15981
imp 15982 89
imp 888 15983
all 15984
= 8 1117
imp 15986 89
all 15987
imp 15988 89
imp 15019 15989
all 15990
all 15991
spec 738 694 2413
spec 15992 247 15993
spec 15985 17 15994
spec 15979 1 15995
mp 14460 15996 2413
mp 15927 15959 15997
mp 15955 15998 2413
mp 558 15951 15999
imp 14544 15841
imp 13148 16001
all 16002
all 16003
imp 16004 89
all 16005
imp 16006 89
spec 16005 1 2413
= 5 247
imp 16009 89
= 269 701
imp 16011 89
all 16012
imp 16013 89
= 694 15132
imp 16015 89
all 16016
imp 16017 89
imp 16018 89
imp 15131 16019
imp 16020 89
= 127 15132
imp 16022 89
all 16023
imp 16024 89
imp 16025 89
imp 15131 16026
imp 16027 89
imp 16021 16028
imp 16014 16029
= 247 14514
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 14512 16035
imp 16036 89
imp 15875 16037
imp 1197 16038
all 16039
spec 16040 5 2413
spec 16030 1 16041
mp 839 16042 2413
* 268 1117
s 16044
= 7 16045
imp 16046 89
all 16047
imp 16048 89
* 1 16045
+ 16050 5
= 1260 16051
imp 16052 89
all 16053
imp 16054 89
imp 16055 89
imp 16049 16056
imp 16057 89
imp 16058 16021
imp 16014 16059
imp 14568 15875
imp 1197 16061
all 16062
spec 16063 5 2413
spec 16060 1 16064
mp 839 16065 2413
mp 14521 16066 2413
mp 15559 16043 16067
intro 16068
spec 14663 247 14664
spec 14670 247 14671
mp 933 16071 2413
mp 5693 16070 16072
mp 16010 16073 2413
mp 839 16069 16074
mp 15443 2413 16075
intro 16076
* 6 846
s 16078
= 169 16079
imp 16080 89
all 16081
imp 16082 89
* 1 16079
+ 16084 17
= 127 16085
imp 16086 89
all 16087
imp 16088 89
imp 16089 89
imp 16083 16090
imp 16091 89
subst 4943 5 247 2413 4974
* 929 879
s 16094
= 7 16095
imp 16096 89
all 16097
imp 16098 89
* 1 16095
+ 16100 5
= 1117 16101
imp 16102 89
all 16103
imp 16104 89
imp 16105 89
imp 16099 16106
imp 16107 89
* 1103 846
s 16109
= 7 16110
imp 16111 89
all 16112
imp 16113 89
* 1 16110
+ 16115 5
= 127 16116
imp 16117 89
all 16118
imp 16119 89
imp 16120 89
imp 16114 16121
imp 16122 89
= 246 16095
imp 16124 89
all 16125
imp 16126 89
+ 16100 127
= 1117 16128
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
imp 16127 16133
imp 16134 89
* 1103 1117
s 16136
= 1127 16137
imp 16138 89
all 16139
imp 16140 89
* 1 16137
+ 16142 247
= 1260 16143
imp 16144 89
all 16145
imp 16146 89
imp 16147 89
imp 16141 16148
imp 16149 89
= 7 16137
imp 16151 89
all 16152
imp 16153 89
+ 16142 5
= 1260 16155
imp 16156 89
all 16157
imp 16158 89
imp 16159 89
imp 16154 16160
imp 16161 89
imp 16162 6294
imp 16150 16163
* 1303 1260
s 16165
= 169 16166
imp 16167 89
all 16168
imp 16169 89
* 1 16166
+ 16171 17
= 1165 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
imp 16170 16177
imp 16178 89
= 7 16166
imp 16180 89
all 16181
imp 16182 89
+ 16171 5
= 1165 16184
imp 16185 89
all 16186
imp 16187 89
imp 16188 89
imp 16183 16189
imp 16190 89
imp 16191 104
imp 16179 16192
all 16193
* 268 1165
s 16195
= 169 16196
imp 16197 89
all 16198
imp 16199 89
* 1 16196
+ 16201 17
= 1128 16202
imp 16203 89
all 16204
imp 16205 89
imp 16206 89
imp 16200 16207
imp 16208 89
= 7 16196
imp 16210 89
all 16211
imp 16212 89
+ 16201 5
= 1128 16214
imp 16215 89
all 16216
imp 16217 89
imp 16218 89
imp 16213 16219
imp 16220 89
imp 16221 104
imp 16209 16222
all 16223
all 16224
= 1157 648
imp 16226 89
all 16227
imp 16228 89
imp 16229 89
imp 646 16230
imp 16231 89
= 1157 774
imp 16233 89
all 16234
imp 16235 89
imp 16236 89
imp 773 16237
imp 16238 89
imp 16239 104
imp 16232 16240
all 16241
all 16242
all 16243
spec 787 879 2413
spec 16244 846 16245
spec 16225 247 16246
spec 16194 112 16247
spec 16164 1 16248
mp 16135 16249 2413
mp 16108 16250 2413
subst 16123 112 1 16251 2413
intro 16252
* 6 1117
s 16254
= 169 16255
imp 16256 89
all 16257
imp 16258 89
* 1 16255
+ 16260 17
= 1260 16261
imp 16262 89
all 16263
imp 16264 89
imp 16265 89
imp 16259 16266
imp 16267 89
subst 12863 247 5 16093 12924
subst 16268 5 247 16269 2413
mp 16108 16253 16270
subst 16092 247 5 16093 16271
mp 15443 2413 16272
intro 16273
mp 16010 16077 16274
intro 16275
dne 16276
intro 16277
intro 16278
gen 16279
gen 16280
mp 15778 16008 16281
intro 16282
intro 16283
mp 15800 2413 2413
intro 16285
intro 16286
mp 15802 2413 16287
intro 16288
dne 16289
mp 15800 16284 16290
intro 16291
mp 15796 2413 2413
intro 16293
intro 16294
mp 15802 2413 16295
intro 16296
dne 16297
mp 15796 16292 16298
intro 16299
mp 15803 16300 2413
mp 16007 2413 16301
intro 16302
gen 16303
mp 15805 16000 16304
intro 16305
dne 16306
mp 15781 2413 16307
intro 16308
gen 16309
mp 15757 15774 16310
intro 16311
dne 16312
mp 15755 2413 16313
intro 16314
gen 16315
mp 15685 15744 16316
intro 16317
dne 16318
intro 16319
= 25 168
imp 16321 89
all 16322
imp 16323 89
imp 186 108
imp 16324 16325
spec 124 193 15942
spec 16326 17 16327
spec 102 1 2413
mp 102 16328 16329
mp 349 16330 2413
mp 478 16320 16331
intro 16332
intro 16333
gen 16334
mp 15705 15743 16335
mp 15688 15692 16336
intro 16337
intro 16338
intro 16339
gen 16340
gen 16341
gen 16342
gen 16343
mp 821 15675 16344
intro 16345
+ 656 5
= 16347 247
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 773 16352
imp 16353 89
+ 656 17
= 16355 247
imp 16356 89
all 16357
imp 16358 89
imp 16359 89
imp 646 16360
imp 16361 89
= 269 15783
imp 16363 89
all 16364
imp 16365 89
* 15783 1
+ 16367 112
= 16368 694
imp 16369 89
all 16370
imp 16371 89
imp 16372 89
imp 16366 16373
imp 16374 89
= 7 15783
imp 16376 89
all 16377
imp 16378 89
+ 16367 5
= 16380 694
imp 16381 89
all 16382
imp 16383 89
imp 16384 89
imp 16379 16385
imp 16386 89
imp 16387 291
imp 16375 16388
* 15814 1
+ 16390 17
= 16391 701
imp 16392 89
all 16393
imp 16394 89
imp 16395 89
imp 15818 16396
imp 16397 89
= 7 15814
imp 16399 89
all 16400
imp 16401 89
+ 16390 5
= 16403 701
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16402 16408
imp 16409 89
imp 16410 104
imp 16398 16411
all 16412
= 744 846
imp 16414 89
all 16415
imp 16416 89
imp 16417 89
imp 743 16418
imp 16419 89
= 502 846
imp 16421 89
all 16422
imp 16423 89
imp 16424 89
imp 500 16425
imp 16426 89
imp 16427 104
imp 16420 16428
all 16429
all 16430
spec 763 127 2413
spec 16431 390 16432
spec 16413 5 16433
spec 16389 1 16434
+ 15788 5
= 694 16436
imp 16437 89
all 16438
imp 16439 89
imp 16440 89
imp 16379 16441
imp 16442 89
imp 16443 16387
* 696 1
+ 16445 5
= 16446 701
imp 16447 89
all 16448
imp 16449 89
imp 16450 89
imp 700 16451
imp 16452 89
imp 710 16453
all 16454
= 846 397
imp 16456 89
all 16457
imp 16458 89
imp 16459 89
imp 395 16460
imp 16461 89
= 516 846
imp 16463 89
all 16464
imp 16465 89
imp 16466 89
imp 395 16467
imp 16468 89
imp 16462 16469
all 16470
all 16471
spec 768 127 2413
spec 16472 112 16473
spec 16455 17 16474
spec 16444 5 16475
mp 655 16476 2413
mp 16362 16435 16477
spec 16444 1 16475
mp 781 16479 2413
mp 16354 16478 16480
intro 16481
intro 16482
gen 16483
gen 16484
gen 16485
gen 16486
gen 16487
mp 788 16346 16488
intro 16489
mp 395 2413 2413
intro 16491
intro 16492
mp 403 2413 16493
intro 16494
dne 16495
mp 395 2413 16496
mp 401 2413 2413
intro 16498
intro 16499
mp 403 2413 16500
intro 16501
dne 16502
spec 16357 1 2413
* 614 5
+ 16505 17
= 16506 1
subst 3917 127 397 2413 3944
= 16506 42
= 656 647
spec 66 391 2413
spec 16510 1 16511
refl 516
law 16513
subst 16509 515 396 16512 16514
subst 16507 397 127 16508 16515
mp 517 16504 16516
intro 16517
mp 16359 2413 16518
intro 16519
gen 16520
mp 400 16503 16521
intro 16522
dne 16523
mp 520 16497 16524
intro 16525
intro 16526
gen 16527
gen 16528
gen 16529
gen 16530
mp 769 16490 16531
intro 16532
imp 258 89
all 16534
+ 253 17
= 254 16536
= 3977 4018
imp 16538 6202
spec 13023 17 13024
spec 16539 253 16540
+ 8715 127
= 16542 1
+ 7557 112
+ 8715 112
= 16544 16545
imp 478 291
imp 121 16547
spec 214 5 2413
spec 16548 1 16549
= 269 248
imp 16551 89
all 16552
imp 16553 89
= 246 929
imp 16555 89
all 16556
imp 16557 89
+ 1033 112
= 16559 694
+ 7557 127
= 16561 694
imp 16562 204
imp 16560 16563
imp 16558 16564
= 1127 1103
imp 16566 89
all 16567
imp 16568 89
+ 1201 127
= 16570 701
+ 9107 247
= 16572 701
imp 16573 204
imp 16571 16574
imp 16569 16575
all 16576
= 2643 1303
imp 16578 89
all 16579
imp 16580 89
+ 1889 247
= 16582 846
+ 8947 17
= 16584 846
imp 16585 204
imp 16583 16586
imp 16581 16587
all 16588
all 16589
+ 1304 112
= 16591 879
* 1303 1
+ 16593 17
= 16594 879
imp 16595 204
imp 16592 16596
imp 5315 16597
all 16598
all 16599
all 16600
= 254 1117
= 257 1117
imp 16603 204
imp 16602 16604
imp 252 16605
all 16606
all 16607
all 16608
all 16609
spec 266 247 2413
spec 16610 127 16611
spec 16601 17 16612
spec 16590 112 16613
spec 16577 1 16614
spec 16565 5 16615
mp 16554 16616 2413
mp 258 16617 2413
mp 255 16618 2413
mp 108 16550 16619
= 16542 694
= 16544 694
imp 16622 478
imp 16621 16623
imp 4241 16624
+ 1201 247
= 16626 701
+ 9107 127
= 16628 701
imp 16629 204
imp 16627 16630
imp 4365 16631
all 16632
+ 1889 694
= 16634 846
imp 16635 16586
imp 5176 16636
all 16637
all 16638
spec 16601 112 16612
spec 16639 17 16640
spec 16633 5 16641
spec 16625 1 16642
mp 252 16643 2413
mp 255 16644 2413
mp 258 16645 2413
mp 204 16620 16646
subst 4943 5 1 16647 4974
subst 5682 1 5 16648 5735
refl 16536
law 16650
subst 16546 5 1 16649 16651
= 1 16559
refl 257
law 16654
subst 16653 257 247 2413 16655
subst 12912 257 16536 16652 16656
subst 16543 247 16536 16657 2413
mp 16537 16541 16658
mp 5010 2413 16659
intro 16660
gen 16661
mp 16535 2413 16662
intro 16663
dne 16664
mp 37 2413 16665
intro 16666
gen 16667
mp 747 2413 16668
intro 16669
dne 16670
intro 16671
mp 755 2413 2413
intro 16673
intro 16674
mp 757 2413 16675
intro 16676
dne 16677
mp 755 16672 16678
intro 16679
mp 500 2413 2413
intro 16681
intro 16682
mp 757 2413 16683
intro 16684
dne 16685
mp 500 16680 16686
intro 16687
mp 758 16688 2413
intro 16689
mp 748 2413 2413
intro 16691
intro 16692
mp 750 2413 16693
intro 16694
dne 16695
mp 748 16690 16696
intro 16697
mp 743 2413 2413
intro 16699
intro 16700
mp 750 2413 16701
intro 16702
dne 16703
mp 743 16698 16704
intro 16705
mp 751 16706 2413
intro 16707
intro 16708
gen 16709
gen 16710
gen 16711
gen 16712
mp 764 16533 16713
intro 16714
+ 5 396
= 16716 127
spec 15937 396 2413
* 5 614
+ 17 16719
= 16720 1
= 25 42
spec 15 5 2413
spec 16722 396 16723
subst 16721 397 127 16508 16724
mp 16717 16718 16725
intro 16726
mp 15939 2413 16727
intro 16728
gen 16729
mp 400 16503 16730
intro 16731
dne 16732
intro 16733
gen 16734
gen 16735
gen 16736
gen 16737
mp 739 16715 16738
intro 16739
* 6 247
s 16741
* 16742 1
* 15783 17
s 16744
= 16743 16745
imp 16746 89
all 16747
imp 16748 89
imp 313 16749
all 16750
imp 16751 89
all 16752
imp 204 562
imp 235 16754
all 16755
* 6 694
s 16757
* 16758 1
* 14447 17
s 16760
= 16759 16761
imp 16762 89
all 16763
imp 16764 89
imp 349 16765
all 16766
imp 16767 89
all 16768
imp 16769 89
imp 16756 16770
imp 554 16771
spec 628 17 2413
spec 16772 5 16773
mp 309 16774 2413
mp 682 16775 2413
+ 15788 112
= 5 16777
imp 16778 89
all 16779
imp 16780 89
imp 16781 89
imp 16366 16782
imp 16783 89
imp 855 15443
imp 839 16785
all 16786
all 16787
imp 16788 89
imp 16784 16789
imp 16790 89
imp 16791 89
all 16792
imp 16793 89
s 16505
* 613 247
+ 16796 17
* 16795 16797
+ 247 16798
= 16799 648
imp 16800 89
all 16801
imp 16802 89
imp 16803 89
imp 646 16804
imp 16805 89
* 15814 112
s 16807
* 15813 701
+ 16809 127
* 16808 16810
+ 701 16811
= 16812 703
imp 16813 89
all 16814
imp 16815 89
imp 16816 89
imp 700 16817
imp 16818 89
imp 710 16819
imp 693 16820
all 16821
all 16822
imp 16823 89
imp 16806 16824
imp 16825 89
s 515
* 390 127
+ 16828 5
* 16827 16829
+ 127 16830
spec 16792 16831 2413
= 25 613
imp 16833 89
all 16834
imp 16835 89
imp 121 14669
spec 175 5 2413
spec 16837 390 16838
= 128 613
imp 16840 89
all 16841
imp 16842 89
= 25 127
imp 16844 89
all 16845
imp 16846 89
= 113 247
imp 16848 89
all 16849
imp 16850 89
imp 4955 121
imp 16851 16852
= 128 17
imp 16854 89
all 16855
imp 16856 89
imp 108 792
imp 16857 16858
all 16859
spec 125 5 2413
spec 16860 112 16861
spec 16853 390 16862
mp 16847 16863 2413
+ 14348 1
= 16865 613
imp 16866 89
all 16867
imp 16868 89
= 128 14348
imp 16870 89
all 16871
imp 16872 89
* 51 247
= 2150 16874
imp 16875 89
all 16876
imp 16877 89
+ 16874 1
= 16879 5
imp 16880 89
all 16881
imp 16882 89
imp 16883 4955
imp 16878 16884
= 1111 17
imp 16886 89
all 16887
imp 16888 89
imp 108 15255
imp 16889 16890
all 16891
spec 125 112 2413
spec 16892 3028 16893
spec 16885 390 16894
= 112 3028
imp 6294 4955
spec 110 112 2413
spec 16897 3028 16898
= 1 14348
spec 56 112 2413
refl 3028
law 16902
subst 16900 3028 112 16901 16903
mp 16896 16899 16904
mp 16873 16895 16905
= 16879 253
imp 16907 89
all 16908
imp 16909 89
imp 4955 16910
imp 13433 16911
= 231 248
imp 16913 89
all 16914
imp 16915 89
+ 3026 1
= 16917 1033
imp 16918 89
all 16919
imp 16920 89
imp 108 16921
imp 16916 16922
all 16923
= 16917 148
imp 16925 89
all 16926
imp 16927 89
imp 108 16928
imp 309 16929
all 16930
all 16931
spec 157 51 2413
spec 16932 168 16933
spec 16924 112 16934
spec 16912 112 16935
mp 3505 16936 13442
spec 92 112 2413
mp 5484 16937 16938
mp 16869 16906 16939
mp 16843 16864 16940
mp 16836 16839 16941
mp 646 2413 16942
* 1 16829
+ 16944 127
* 16945 391
+ 16946 5
= 16831 16947
spec 16801 16945 2413
s 656
* 16950 16797
+ 247 16951
* 1 16797
+ 16953 247
* 16954 614
+ 16955 17
= 16952 16956
s 16367
* 15782 694
+ 16959 5
* 16958 16960
+ 694 16961
* 1 16960
+ 16963 694
* 16964 15783
+ 16965 5
= 16962 16966
all 16967
s 16390
* 15813 17
+ 16970 5
* 16969 16971
+ 17 16972
* 1 16971
+ 16974 17
* 16975 15814
+ 16976 5
= 16973 16977
all 16978
all 16979
spec 641 390 2413
spec 16980 127 16981
spec 16968 5 16982
spec 16957 1 16983
mp 16948 16949 16984
intro 16985
mp 16803 16943 16986
intro 16987
mp 16806 2413 16988
= 16445 16811
imp 16990 89
all 16991
imp 16992 89
* 14994 1
= 16994 5
imp 16995 89
all 16996
imp 16997 89
= 12530 15031
imp 16999 89
all 17000
imp 17001 89
imp 17002 89
imp 15030 17003
imp 17004 89
imp 16998 17005
imp 15038 17006
+ 16959 112
* 16745 17008
= 169 15040
imp 17010 89
all 17011
imp 17012 89
+ 15045 17
= 879 17014
imp 17015 89
all 17016
imp 17017 89
imp 17018 89
imp 17013 17019
imp 17020 89
* 15040 1
= 17022 5
imp 17023 89
all 17024
imp 17025 89
+ 879 5
= 17027 17014
imp 17028 89
all 17029
imp 17030 89
imp 17031 89
imp 17013 17032
imp 17033 89
imp 17026 17034
imp 17021 17035
all 17036
= 169 15567
imp 17038 89
all 17039
imp 17040 89
+ 15572 17
= 1117 17042
imp 17043 89
all 17044
imp 17045 89
imp 17046 89
imp 17041 17047
imp 17048 89
* 15567 1
= 17050 5
imp 17051 89
all 17052
imp 17053 89
+ 1117 5
= 17055 17042
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17041 17060
imp 17061 89
imp 17054 17062
imp 17049 17063
all 17064
all 17065
= 1260 648
imp 17067 89
all 17068
imp 17069 89
imp 17070 89
imp 646 17071
imp 17072 89
+ 1260 5
= 17074 648
imp 17075 89
all 17076
imp 17077 89
imp 17078 89
imp 646 17079
imp 17080 89
imp 660 17081
imp 17073 17082
all 17083
all 17084
all 17085
spec 674 694 2413
spec 17086 247 17087
spec 17066 5 17088
spec 17037 1 17089
spec 17007 17009 17090
mp 710 17091 2413
= 16445 16808
imp 17093 89
all 17094
imp 17095 89
* 929 701
s 17097
* 17098 127
s 17099
= 16994 17100
imp 17101 89
all 17102
imp 17103 89
* 17100 5
= 16994 17105
imp 17106 89
all 17107
imp 17108 89
imp 17104 17109
= 17022 17
imp 17111 89
all 17112
imp 17113 89
= 17022 69
imp 17115 89
all 17116
imp 17117 89
imp 17114 17118
all 17119
spec 463 16742 2413
spec 17120 16745 17121
spec 17110 17008 17122
= 7 694
imp 17124 89
all 17125
imp 17126 89
* 6 701
s 17128
* 17129 1
= 17130 17100
imp 17131 89
all 17132
imp 17133 89
imp 17127 17134
spec 17135 5 2413
mp 693 17136 2413
mp 17096 17123 17137
mp 16993 17092 17138
intro 17139
intro 17140
gen 17141
gen 17142
mp 16823 16989 17143
intro 17144
mp 16826 16832 17145
intro 17146
mp 16794 2413 17147
intro 17148
gen 17149
mp 16753 16776 17150
intro 17151
dne 17152
intro 17153
intro 17154
intro 17155
gen 17156
gen 17157
gen 17158
gen 17159
mp 734 16740 17160
intro 17161
mp 646 2413 2413
intro 17163
intro 17164
mp 654 2413 17165
intro 17166
dne 17167
mp 646 2413 17168
mp 652 2413 2413
intro 17170
intro 17171
mp 654 2413 17172
intro 17173
dne 17174
+ 694 17
= 17176 16777
imp 17177 89
all 17178
imp 17179 89
= 16367 17
imp 17181 89
all 17182
+ 15819 127
= 1622 17184
imp 17185 89
all 17186
imp 17187 89
* 8 15783
+ 17189 112
= 17176 17190
spec 17186 8 2413
* 18 15814
+ 17193 127
= 4018 17194
* 5 15783
+ 17196 112
subst 12750 694 17197 2413 12859
* 17 15814
+ 17199 127
+ 17200 1
= 17201 17194
* 15814 5
= 1 17203
refl 16367
law 17205
subst 17204 16367 17 2413 17206
subst 4871 17 16367 17207 4939
+ 17200 17203
= 17209 1
* 1 9375
+ 6319 112
+ 9376 17212
+ 5 17213
+ 9900 17214
+ 17211 17215
+ 1 17216
= 1 17194
= 17194 1
+ 9376 6319
+ 5 17220
+ 9900 17221
+ 17211 17222
+ 1 17223
+ 17224 112
+ 9396 6321
+ 17 17226
+ 7374 17227
+ 10593 17228
+ 5 17229
+ 17230 127
= 17231 1
+ 17223 112
+ 1 17233
+ 17229 127
+ 5 17235
= 17236 8
= 17235 1
+ 17222 112
+ 17211 17239
+ 17228 127
+ 10593 17241
+ 10593 1
= 17242 17243
= 17241 1
+ 17221 112
+ 9900 17246
+ 17227 127
+ 7374 17248
+ 7374 1
= 17249 17250
= 17248 1
+ 17220 112
+ 5 17253
+ 17226 127
+ 17 17255
= 17256 25
+ 17226 1
+ 6321 1
+ 9396 17259
= 17258 17260
+ 9532 5
+ 17262 1
+ 9532 8
= 17263 17264
all 17265
spec 23 9376 2413
spec 17266 6319 17267
spec 17261 112 17268
refl 17254
law 17270
subst 17257 17253 17213 17269 17271
+ 17227 1
+ 17 17258
= 17273 17274
spec 4777 17220 4778
spec 17275 112 17276
subst 17252 17254 17214 17272 17277
refl 17247
law 17279
subst 17251 17246 17214 17278 17280
+ 17228 1
+ 7374 17273
= 17282 17283
+ 7376 5
+ 17285 1
+ 7376 8
= 17286 17287
all 17288
spec 23 9900 2413
spec 17289 17221 17290
spec 17284 112 17291
subst 17245 17247 17215 17281 17292
refl 17240
law 17294
subst 17244 17239 17215 17293 17295
+ 17229 1
+ 10593 17282
= 17297 17298
+ 10600 5
+ 17300 1
+ 10600 8
= 17301 17302
all 17303
spec 23 17211 2413
spec 17304 17222 17305
spec 17299 112 17306
subst 17238 17240 17216 17296 17307
refl 17234
law 17309
subst 17237 17233 17216 17308 17310
+ 17230 1
+ 5 17297
= 17312 17313
spec 22 17223 4100
spec 17314 112 17315
subst 17232 17234 17217 17311 17316
= 17194 3977
= 17193 1
+ 9375 247
+ 51 17320
* 13 17321
+ 9367 694
+ 51 17323
* 4762 17324
= 17325 1
+ 17211 9900
+ 1 17327
+ 17328 17221
+ 10593 7374
+ 5 17330
+ 17331 17227
= 17332 1
+ 17327 17221
+ 1 17334
+ 17330 17227
+ 5 17336
= 17337 8
+ 17330 1
+ 10593 17250
= 17339 17340
spec 17304 9900 17305
spec 17341 17221 17342
refl 17335
law 17344
subst 17338 17334 17223 17343 17345
+ 17331 1
+ 5 17339
= 17347 17348
spec 22 17327 4100
spec 17349 17221 17350
subst 17333 17335 17224 17346 17351
* 1 17321
* 5 17321
+ 17353 17354
* 5 17324
* 17 17324
+ 17356 17357
= 17358 1
+ 17328 17354
+ 17331 17357
= 17361 17347
= 17357 1
* 5 17320
+ 4795 17364
* 17 17323
+ 2972 17366
= 17367 1
+ 5 17364
+ 17 17366
= 17370 25
+ 9367 1
* 17 17372
+ 9396 70
= 17373 17374
spec 4810 9375 4811
spec 17375 247 17376
refl 17369
law 17378
subst 17371 17364 17220 17377 17379
+ 1 17366
= 17367 17381
refl 17365
law 17383
subst 17382 4795 5 4800 17384
subst 17368 17369 17221 17380 17385
spec 4806 17320 4812
subst 17363 17365 17221 17386 17387
refl 17360
law 17389
subst 17362 17354 17221 17388 17390
+ 1 17357
= 17358 17392
= 17356 1
* 1 17320
+ 52 17395
* 5 17323
+ 4795 17397
= 17398 1
+ 1 17395
+ 5 17397
= 17401 8
* 5 17372
+ 10593 59
= 17403 17404
spec 74 1 2413
spec 73 9375 17406
spec 17405 247 17407
refl 17400
law 17409
subst 17402 17395 17327 17408 17410
+ 1 17397
= 17398 17412
refl 17396
law 17414
subst 17413 52 1 3870 17415
subst 17399 17400 17328 17411 17416
* 5 231
+ 4795 59
= 17418 17419
spec 73 51 17406
spec 17420 17320 17421
subst 17394 17396 17328 17417 17422
refl 17355
law 17424
subst 17393 17353 17328 17423 17425
subst 17359 17360 17329 17391 17426
* 4762 1
+ 59 70
= 17428 17429
spec 79 5 4059
spec 17430 17321 17431
subst 17326 17355 17329 17427 17432
subst 17326 17329 17224 17352 17433
* 13 15783
* 4762 15814
= 17436 17428
= 15814 1
+ 17320 51
+ 17323 51
= 17440 1
+ 9375 8513
+ 9367 231
+ 51 17372
= 17443 17444
+ 9398 8
+ 9398 1
+ 5 17447
= 17446 17448
all 17449
spec 34 9375 2413
spec 17450 51 17451
spec 17445 247 17452
+ 9375 8542
+ 9367 8410
= 17455 17372
refl 17454
law 17457
subst 17456 8542 8513 8545 17458
+ 17323 1
+ 9367 1111
= 17460 17461
+ 9398 5
+ 17463 1
= 17464 17446
all 17465
spec 23 9375 2413
spec 17466 247 17467
spec 17462 51 17468
subst 17441 17454 17442 17459 17469
subst 17441 17442 17321 17453 17470
s 17320
= 1 17440
+ 17320 0
s 17474
+ 17323 0
s 17476
= 17477 193
add0 17320
law 17479
refl 17475
law 17481
subst 17478 17474 17320 17480 17482
addS 17320 0
law 17484
subst 17441 17475 17472 17483 17485
refl 17439
law 17487
subst 17473 17439 17472 17486 17488
= 15814 193
= 15813 1
* 3401 247
* 8513 694
= 17493 1
+ 247 9375
spec 8543 9375 8544
+ 16874 9375
+ 12550 9367
+ 1 9367
= 17498 17499
spec 56 247 2413
refl 17497
law 17502
subst 17500 16874 247 17501 17503
= 10549 10551
spec 3050 127 3051
spec 17505 247 17506
subst 17494 17497 17495 17504 17507
subst 17494 17495 17320 17496 17508
= 15813 6312
= 248 1
spec 11002 51 11003
= 1 8542
= 8542 1
= 8549 193
add0 127
law 17516
refl 3987
law 17518
subst 17515 3986 127 17517 17519
addS 127 0
law 17521
subst 17514 3987 245 17520 17522
refl 3981
law 17524
subst 17513 3981 245 17523 17525
subst 17511 3981 3401 17512 17526
refl 15782
law 17528
subst 17510 245 3401 17527 17529
subst 17491 17492 17320 17509 17530
refl 15783
law 17532
subst 17490 15782 17320 17531 17533
subst 17438 17472 17439 17489 17534
subst 17438 17439 17321 17471 17535
refl 17435
law 17537
subst 17437 15783 17321 17536 17538
= 17193 15819
spec 16722 1 16723
refl 17189
law 17542
subst 17540 8 13 17541 17543
subst 17319 17435 17322 17539 17544
subst 17319 17322 17224 17434 17545
refl 17190
law 17547
subst 17318 17189 17224 17546 17548
subst 17219 17225 17217 17317 17549
subst 17218 17190 17217 17550 17548
+ 17214 17328
+ 6321 127
+ 9396 17553
+ 17 17554
+ 17555 17331
= 17556 1
+ 9900 17213
+ 17211 17558
+ 1 17559
+ 5 17560
+ 7374 17554
+ 10593 17562
+ 5 17563
+ 17 17564
= 17565 1
+ 5 17559
+ 1 17567
+ 17 17563
+ 5 17569
= 17570 8
= 17569 1
+ 5 17558
+ 17211 17573
+ 17 17562
+ 10593 17575
= 17576 17243
+ 17 17250
+ 7374 25
= 17578 17579
+ 5 113
= 4775 17581
all 17582
spec 34 5 2413
spec 17583 9900 17584
spec 17580 17213 17585
refl 17574
law 17587
subst 17577 17573 17215 17586 17588
+ 17 17243
+ 10593 25
= 17590 17591
spec 17583 17211 17584
spec 17592 17558 17593
subst 17572 17574 17216 17589 17594
refl 17568
law 17596
subst 17571 17567 17216 17595 17597
spec 17583 1 17584
spec 32 17559 17599
subst 17566 17568 17217 17598 17600
+ 17213 17328
+ 5 17602
+ 17554 17331
+ 17 17604
= 17605 25
= 17604 1
+ 9900 17212
+ 17211 17608
+ 1 17609
+ 9376 17610
+ 7374 17553
+ 10593 17612
+ 5 17613
+ 9396 17614
= 17615 1
+ 9376 17609
+ 1 17617
+ 9396 17613
+ 5 17619
= 17620 8
= 17619 1
+ 9376 17608
+ 17211 17623
+ 9396 17612
+ 10593 17625
= 17626 17243
+ 9396 17250
+ 9396 1
+ 7374 17629
= 17628 17630
+ 9532 1
+ 5 17632
= 17264 17633
all 17634
spec 34 9376 2413
spec 17635 9900 17636
spec 17631 17212 17637
refl 17624
law 17639
subst 17627 17623 17558 17638 17640
+ 9396 17243
+ 10593 17629
= 17642 17643
spec 17635 17211 17636
spec 17644 17608 17645
subst 17622 17624 17559 17641 17646
refl 17618
law 17648
subst 17621 17617 17559 17647 17649
+ 9396 8
+ 5 17629
= 17651 17652
spec 17635 1 17636
spec 17653 17609 17654
subst 17616 17618 17560 17650 17655
+ 17212 17328
+ 9376 17657
+ 17553 17331
+ 9396 17659
= 17660 17629
= 17659 1
+ 9900 112
+ 17211 17663
+ 1 17664
+ 6319 17665
+ 7374 127
+ 10593 17667
+ 5 17668
+ 6321 17669
= 17670 1
+ 6319 17664
+ 1 17672
+ 6321 17668
+ 5 17674
= 17675 8
= 17674 1
+ 6319 17663
+ 17211 17678
+ 6321 17667
+ 10593 17680
= 17681 17243
+ 6321 17250
+ 7374 17259
= 17683 17684
+ 8824 8
+ 5 8840
= 17686 17687
all 17688
spec 34 6319 2413
spec 17689 9900 17690
spec 17685 112 17691
refl 17679
law 17693
subst 17682 17678 17608 17692 17694
+ 6321 17243
+ 10593 17259
= 17696 17697
spec 17689 17211 17690
spec 17698 17663 17699
subst 17677 17679 17609 17695 17700
refl 17673
law 17702
subst 17676 17672 17609 17701 17703
+ 6321 8
+ 5 17259
= 17705 17706
spec 17689 1 17690
spec 17707 17664 17708
subst 17671 17673 17610 17704 17709
+ 112 17328
+ 6319 17711
+ 127 17331
+ 6321 17713
= 17714 17259
= 17713 1
+ 112 17327
+ 1 17717
+ 127 17330
+ 5 17719
= 17720 8
= 17719 1
+ 112 9900
+ 17211 17723
+ 127 7374
+ 10593 17725
= 17726 17243
spec 3978 9900 3979
refl 17724
law 17729
subst 17727 17723 17663 17728 17730
+ 127 17243
+ 10593 128
= 17732 17733
+ 247 8
+ 5 2150
= 17735 17736
all 17737
spec 34 112 2413
spec 17738 17211 17739
spec 17734 9900 17740
subst 17722 17724 17664 17731 17741
refl 17718
law 17743
subst 17721 17717 17664 17742 17744
spec 17738 1 17739
spec 4032 17327 17746
subst 17716 17718 17665 17745 17747
refl 17712
law 17749
subst 17715 17711 17665 17748 17750
+ 17553 1
+ 6321 128
= 17752 17753
+ 8824 5
+ 17755 1
= 17756 17686
all 17757
spec 23 6319 2413
spec 17758 112 17759
spec 17754 17328 17760
subst 17662 17712 17666 17751 17761
subst 17662 17666 17610 17710 17762
refl 17658
law 17764
subst 17661 17657 17610 17763 17765
+ 17554 1
+ 9396 17752
= 17767 17768
spec 17266 17212 17267
spec 17769 17328 17770
subst 17607 17658 17611 17766 17771
subst 17607 17611 17560 17656 17772
refl 17603
law 17774
subst 17606 17602 17560 17773 17775
+ 17555 1
+ 17 17767
= 17777 17778
spec 4777 17213 4778
spec 17779 17328 17780
subst 17557 17603 17561 17776 17781
subst 17557 17561 17217 17601 17782
+ 17214 16367
+ 17555 17203
= 17785 17777
= 17203 1
* 17321 1
* 17324 5
= 17789 1
* 17320 1
+ 55 17791
* 17323 5
+ 371 17793
= 17794 1
+ 1 17791
+ 5 17793
= 17797 8
= 17793 1
* 9375 1
+ 17800 2753
* 9367 5
+ 17802 7382
= 17803 1
+ 17211 2753
+ 10593 7382
= 17806 17243
refl 17805
law 17808
subst 17807 2753 9900 9912 17809
= 17803 10558
= 17802 1
* 127 9900
* 247 7374
= 17814 1
* 4049 247
* 6319 1
* 5 2753
= 17817 17818
spec 85 127 9905
spec 17819 247 17820
* 2638 247
* 6332 694
= 17823 6312
= 2753 9900
spec 66 127 2413
spec 17825 1 17826
refl 17822
law 17828
subst 17824 2638 4049 17827 17829
= 1 17823
spec 10279 1 10280
spec 9858 247 17832
subst 17831 17822 17813 17833 17829
subst 17815 17822 17816 17830 17834
subst 17815 17816 17211 17821 17835
* 127 2753
* 247 7382
= 17838 2753
refl 17837
law 17840
subst 17839 2753 9900 9912 17841
spec 10767 1 10768
subst 17812 17837 17813 17842 17843
subst 17812 17813 17211 17836 17844
refl 17801
law 17846
subst 17811 17800 17211 17845 17847
subst 17804 17805 17327 17810 17848
* 17323 1
+ 10765 6286
= 17850 17851
* 17463 1
+ 10791 59
= 17853 17854
all 17855
spec 80 9375 2413
spec 17856 247 17857
spec 17852 1 17858
subst 17799 17801 17327 17849 17859
refl 17796
law 17861
subst 17798 17791 17327 17860 17862
+ 1 17793
= 17794 17864
refl 17792
law 17866
subst 17865 55 1 3872 17867
subst 17795 17796 17328 17863 17868
* 17324 1
+ 55 17850
= 17870 17871
spec 3050 17320 3051
spec 17872 1 17873
subst 17790 17792 17328 17869 17874
= 17203 64
subst 17876 15783 17321 17536 17206
subst 17787 17788 17328 17875 17877
refl 17784
law 17879
subst 17786 16367 17328 17878 17880
+ 1 17203
= 17209 17882
= 17200 1
= 17200 3977
= 17199 1
= 17199 70
refl 17196
law 17888
subst 17887 15783 17321 17536 17889
subst 17886 17354 17221 17388 17890
refl 17197
law 17892
subst 17885 17196 17221 17891 17893
subst 17884 17246 17214 17278 17894
+ 17197 16367
refl 17896
law 17897
subst 17883 17197 17214 17895 17898
subst 17210 17784 17552 17881 17899
subst 17210 17552 17217 17783 17900
subst 17210 17217 17190 17551 17901
subst 17202 16367 17 17208 17902
subst 17195 17197 694 17198 17903
mp 17191 17192 17904
intro 17905
mp 17188 2413 17906
intro 17907
gen 17908
mp 17183 2413 17909
intro 17910
dne 17911
mp 17180 2413 17912
intro 17913
gen 17914
mp 651 17175 17915
intro 17916
dne 17917
mp 665 17169 17918
intro 17919
intro 17920
intro 17921
gen 17922
gen 17923
gen 17924
gen 17925
gen 17926
mp 675 17162 17927
intro 17928
* 822 275
+ 112 17930
= 17931 1
* 1 3950
* 112 112
* 17 17934
* 1 17935
+ 5 3951
+ 17936 17937
+ 17933 17938
+ 9363 17939
+ 64 17940
* 5 275
+ 17942 112
* 17943 245
+ 17944 17
= 1 17945
= 17945 1
+ 17936 3951
+ 17933 17948
+ 9363 17949
+ 64 17950
+ 17951 5
* 5 3965
* 127 127
* 112 17954
* 5 17955
+ 112 3965
+ 17956 17957
+ 17953 17958
+ 9408 17959
+ 6303 17960
+ 17961 17
= 17962 1
+ 17950 5
+ 64 17964
+ 17960 17
+ 6303 17966
= 17967 10122
= 17966 1
+ 17949 5
+ 9363 17970
+ 17959 17
+ 9408 17972
= 17973 9437
= 17972 1
+ 17948 5
+ 17933 17976
+ 17958 17
+ 17953 17978
+ 17953 1
= 17979 17980
= 17978 1
+ 3951 5
+ 17936 17983
+ 17957 17
+ 17956 17985
+ 17956 1
= 17986 17987
= 17985 1
+ 5 3950
+ 17 17990
+ 112 25
+ 17 113
= 17992 17993
spec 4033 5 4034
spec 17994 3950 17995
+ 17 10100
+ 3965 17
+ 112 17998
= 17999 113
+ 3965 1
= 18001 3967
spec 15 3950 2413
spec 18002 5 18003
refl 17997
law 18005
subst 18000 10100 17990 18004 18006
+ 17957 1
+ 112 18001
= 18008 18009
spec 8868 3950 8869
spec 18010 5 18011
subst 17989 17997 17991 18007 18012
subst 17989 17991 17937 17996 18013
refl 17984
law 18015
subst 17988 17983 17937 18014 18016
+ 17958 1
+ 17956 18008
= 18018 18019
* 247 247
* 127 18021
* 17 18022
+ 18023 5
+ 18024 1
+ 18023 8
= 18025 18026
all 18027
spec 23 17936 2413
spec 18028 3951 18029
spec 18020 5 18030
subst 17982 17984 17938 18017 18031
refl 17977
law 18033
subst 17981 17976 17938 18032 18034
+ 17959 1
+ 17953 18018
= 18036 18037
* 17 9375
+ 18039 5
+ 18040 1
+ 18039 8
= 18041 18042
all 18043
spec 23 17933 2413
spec 18044 17948 18045
spec 18038 5 18046
subst 17975 17977 17939 18035 18047
refl 17971
law 18049
subst 17974 17970 17939 18048 18050
+ 17960 1
+ 9408 18036
= 18052 18053
spec 9813 17949 9814
spec 18054 5 18055
subst 17969 17971 17940 18051 18056
refl 17965
law 18058
subst 17968 17964 17940 18057 18059
+ 17961 1
+ 6303 18052
= 18061 18062
spec 11022 17950 11023
spec 18063 5 18064
subst 17963 17965 17941 18060 18065
= 17945 42
= 17944 1
+ 17933 17
+ 64 18069
* 18070 2230
+ 17953 112
+ 6303 18072
* 18073 3401
= 18074 1
+ 64 9363
+ 18076 17949
+ 6303 9408
+ 18078 1
+ 6303 9437
= 18079 18080
spec 11022 9363 11023
spec 18081 17949 18082
* 64 2230
* 18069 2230
+ 18084 18085
* 6303 3401
* 18072 3401
+ 18087 18088
= 18089 1
+ 18076 18085
+ 18078 18088
= 18092 18079
= 18088 1
+ 17933 17936
+ 18095 3951
+ 17953 17956
+ 18097 1
+ 17953 17987
= 18098 18099
spec 18044 17936 18045
spec 18100 3951 18101
* 17933 2230
+ 18103 3961
* 17953 3401
+ 18105 3962
= 18106 1
+ 18095 3961
+ 18097 3962
= 18109 18098
refl 18108
law 18111
subst 18110 3961 3951 3973 18112
= 18106 4792
= 18105 1
* 17933 51
* 17933 112
+ 18116 18117
* 17953 51
* 17953 127
+ 18119 18120
= 18121 1
+ 17933 18117
+ 17953 18120
= 18124 17980
= 18120 1
* 3950 112
* 1 18127
* 3965 127
* 5 18129
= 18130 59
* 112 2638
= 11668 18132
spec 11444 112 11445
spec 18133 112 18134
refl 18128
law 18136
subst 18131 18127 17935 18135 18137
* 17953 1
* 5 11668
= 18139 18140
spec 85 3950 9905
spec 18141 112 18142
subst 18126 18128 17936 18138 18143
refl 18123
law 18145
subst 18125 18117 17936 18144 18146
+ 1 18120
= 18121 18148
spec 53 17933 2413
refl 18118
law 18151
subst 18149 18116 17933 18150 18152
subst 18122 18123 18095 18147 18153
* 17953 231
+ 18119 18139
= 18155 18156
* 18039 8
* 18039 5
* 18039 1
+ 18159 18160
= 18158 18161
all 18162
spec 74 17933 2413
spec 18163 51 18164
spec 18157 112 18165
subst 18115 18118 18095 18154 18166
refl 18104
law 18168
subst 18114 18103 18095 18167 18169
subst 18107 18108 18096 18113 18170
* 18072 1
+ 18139 452
= 18172 18173
* 18040 1
+ 18160 59
= 18175 18176
all 18177
spec 80 17933 2413
spec 18178 17 18179
spec 18174 2230 18180
subst 18094 18104 18096 18171 18181
subst 18094 18096 17949 18102 18182
refl 18091
law 18184
subst 18093 18085 17949 18183 18185
+ 1 18088
= 18089 18187
= 18087 1
* 64 51
+ 18190 10047
* 6303 51
+ 18192 10050
= 18193 1
+ 64 10047
+ 6303 10050
= 18196 10122
refl 18195
law 18198
subst 18197 10047 9363 10092 18199
+ 1 10050
= 18193 18201
spec 53 64 2413
refl 18191
law 18204
subst 18202 18190 64 18203 18205
subst 18194 18195 18076 18200 18206
* 6303 231
+ 18192 10088
= 18208 18209
spec 10982 51 10983
spec 18210 112 18211
subst 18189 18191 18076 18207 18212
refl 18086
law 18214
subst 18188 18084 18076 18213 18215
subst 18090 18091 18077 18186 18216
* 18073 1
+ 10088 18172
= 18218 18219
spec 10104 18069 10105
spec 18220 2230 18221
subst 18075 18086 18077 18217 18222
subst 18075 18077 17951 18083 18223
* 18070 268
* 18073 245
= 18226 18218
refl 18225
law 18228
subst 18227 268 2230 4000 18229
= 17944 4327
= 17943 1
+ 64 17933
+ 18233 17
+ 6303 17953
+ 18235 1
+ 6303 17980
= 18236 18237
spec 11022 17933 11023
spec 18238 17 18239
= 17943 4018
= 17942 1
* 1 17990
* 5 25
+ 6303 59
= 18244 18245
spec 73 5 17406
spec 18246 3950 18247
= 17942 59
= 275 1
= 275 42
refl 631
law 18252
subst 18251 314 3950 4052 18253
subst 18250 10100 17990 18004 18254
refl 634
law 18256
subst 18249 631 17990 18255 18257
subst 18242 18243 18233 18248 18258
refl 635
law 18260
subst 18241 634 18233 18259 18261
subst 18232 18234 18070 18240 18262
refl 636
law 18264
subst 18231 635 18070 18263 18265
subst 18068 18225 18071 18230 18266
subst 18068 18071 17951 18224 18267
refl 637
law 18269
subst 18067 636 17951 18268 18270
subst 17947 17952 17941 18066 18271
subst 17946 637 17941 18272 18270
+ 17936 17990
+ 17933 18274
+ 9363 18275
+ 64 18276
+ 17 18277
+ 17 3965
+ 17956 18279
+ 17953 18280
+ 9408 18281
+ 6303 18282
+ 112 18283
= 18284 1
+ 17 18276
+ 64 18286
+ 112 18282
+ 6303 18288
= 18289 10122
= 18288 1
+ 17 18275
+ 9363 18292
+ 112 18281
+ 9408 18294
= 18295 9437
= 18294 1
+ 17 18274
+ 17933 18298
+ 112 18280
+ 17953 18300
= 18301 17980
= 18300 1
+ 17936 17991
+ 112 18279
+ 17956 18305
= 18306 17987
refl 18304
law 18308
subst 18307 17991 17937 17996 18309
+ 112 17987
+ 17956 113
= 18311 18312
spec 4033 17936 4034
spec 18313 17990 18314
subst 18303 18304 17938 18310 18315
refl 18299
law 18317
subst 18302 18298 17938 18316 18318
+ 112 17980
+ 17953 113
= 18320 18321
spec 4033 17933 4034
spec 18322 18274 18323
subst 18297 18299 17939 18319 18324
refl 18293
law 18326
subst 18296 18292 17939 18325 18327
+ 112 9437
+ 9408 113
= 18329 18330
spec 4033 9363 4034
spec 18331 18275 18332
subst 18291 18293 17940 18328 18333
refl 18287
law 18335
subst 18290 18286 17940 18334 18336
+ 112 10122
+ 6303 113
= 18338 18339
spec 4033 64 4034
spec 18340 18276 18341
subst 18285 18287 17941 18337 18342
= 17931 113
= 17930 1
+ 1 3055
+ 51 18346
* 18347 17990
+ 5 9373
+ 51 18349
* 18350 18279
= 18351 1
+ 9363 18095
+ 64 18353
+ 17990 18354
+ 9408 18097
+ 6303 18356
+ 18279 18357
= 18358 1
+ 17936 3950
+ 17933 18360
+ 9363 18361
+ 64 18362
+ 5 18363
+ 17956 3965
+ 17953 18365
+ 9408 18366
+ 6303 18367
+ 17 18368
= 18369 1
+ 5 18362
+ 64 18371
+ 17 18367
+ 6303 18373
= 18374 10122
= 18373 1
+ 5 18361
+ 9363 18377
+ 17 18366
+ 9408 18379
= 18380 9437
= 18379 1
+ 5 18360
+ 17933 18383
+ 17 18365
+ 17953 18385
= 18386 17980
+ 17 17987
+ 17956 25
= 18388 18389
spec 17583 17936 17584
spec 18390 3950 18391
refl 18384
law 18393
subst 18387 18383 18274 18392 18394
+ 17 17980
+ 17953 25
= 18396 18397
spec 17583 17933 17584
spec 18398 18360 18399
subst 18382 18384 18275 18395 18400
refl 18378
law 18402
subst 18381 18377 18275 18401 18403
+ 17 9437
+ 9408 25
= 18405 18406
spec 17583 9363 17584
spec 18407 18361 18408
subst 18376 18378 18276 18404 18409
refl 18372
law 18411
subst 18375 18371 18276 18410 18412
+ 17 10122
+ 6303 25
= 18414 18415
spec 17583 64 17584
spec 18416 18362 18417
subst 18370 18372 18277 18413 18418
+ 3950 18354
+ 5 18420
+ 3965 18357
+ 17 18422
= 18423 25
= 18422 1
+ 3950 18353
+ 64 18426
+ 3965 18356
+ 6303 18428
= 18429 10122
= 18428 1
+ 3950 18095
+ 9363 18432
+ 3965 18097
+ 9408 18434
= 18435 9437
= 18434 1
+ 3950 17936
+ 17933 18438
+ 3965 17956
+ 17953 18440
= 18441 17980
spec 18002 17936 18003
refl 18439
law 18444
subst 18442 18438 18360 18443 18445
+ 3965 17980
+ 17953 18001
= 18447 18448
+ 9375 8
+ 9375 1
+ 5 18451
= 18450 18452
all 18453
spec 34 3950 2413
spec 18454 17933 18455
spec 18449 17936 18456
subst 18437 18439 18361 18446 18457
refl 18433
law 18459
subst 18436 18432 18361 18458 18460
+ 3965 9437
+ 9408 18001
= 18462 18463
spec 18454 9363 18455
spec 18464 18095 18465
subst 18431 18433 18362 18461 18466
refl 18427
law 18468
subst 18430 18426 18362 18467 18469
+ 3965 10122
+ 6303 18001
= 18471 18472
spec 18454 64 18455
spec 18473 18353 18474
subst 18425 18427 18363 18470 18475
refl 18421
law 18477
subst 18424 18420 18363 18476 18478
+ 18279 1
+ 17 18001
= 18480 18481
spec 4777 3950 4778
spec 18482 18354 18483
subst 18359 18421 18364 18479 18484
subst 18359 18364 18277 18419 18485
* 51 17990
* 18346 17990
+ 18487 18488
* 51 18279
* 18349 18279
+ 18490 18491
= 18492 1
+ 17990 18488
+ 18279 18491
= 18495 18480
= 18491 1
+ 9363 17936
+ 18233 18498
+ 9408 17956
+ 18235 18500
= 18501 1
+ 17933 18498
+ 64 18503
+ 17953 18500
+ 6303 18505
= 18506 10122
+ 17953 9437
+ 9408 17980
= 18508 18509
+ 18039 1
+ 5 18511
= 18042 18512
all 18513
spec 34 17933 2413
spec 18514 9363 18515
spec 18510 17936 18516
refl 18504
law 18518
subst 18507 18503 18353 18517 18519
spec 18238 18498 18239
subst 18502 18504 18354 18520 18521
* 3055 17990
+ 18243 18523
* 5 18279
* 9373 18279
+ 18525 18526
= 18527 1
+ 18233 18523
+ 18235 18526
= 18530 18236
= 18526 1
* 3055 5
* 3055 3950
+ 18533 18534
* 9373 17
* 9373 3965
+ 18536 18537
= 18538 1
+ 9363 18534
+ 9408 18537
= 18541 9437
= 18537 1
* 112 3950
* 1 18544
* 127 3965
* 5 18546
= 18547 59
= 18546 1
* 314 112
* 274 127
= 18551 4049
refl 18550
law 18553
subst 18552 314 3950 4052 18554
= 1 18551
* 274 1
* 127 452
= 18557 18558
spec 9859 17 9860
spec 18559 112 18560
subst 18556 18550 18544 18561 18554
subst 18549 18550 18127 18555 18562
subst 18549 18127 17935 18135 18563
refl 18545
law 18565
subst 18548 18544 17935 18564 18566
* 9373 1
* 5 2638
= 18568 18569
spec 85 112 9905
spec 18570 3950 18571
subst 18543 18545 17936 18567 18572
refl 18540
law 18574
subst 18542 18534 17936 18573 18575
+ 1 18537
= 18538 18577
= 18536 1
* 1 148
* 5 146
= 18581 59
spec 4050 5 4051
refl 18580
law 18584
subst 18582 148 3956 18583 18585
spec 18570 5 18571
subst 18579 18580 9363 18586 18587
refl 18535
law 18589
subst 18578 18533 9363 18588 18590
subst 18539 18540 18498 18576 18591
* 9373 25
+ 18536 18568
= 18593 18594
* 6298 8
* 6298 5
* 6298 1
+ 18597 18598
= 18596 18599
all 18600
spec 74 3055 2413
spec 18601 5 18602
spec 18595 3950 18603
subst 18532 18535 18498 18592 18604
refl 18529
law 18606
subst 18531 18523 18498 18605 18607
+ 1 18526
= 18527 18609
refl 18524
law 18611
subst 18610 18243 18233 18248 18612
subst 18528 18529 18499 18608 18613
* 18349 1
+ 59 18568
= 18615 18616
spec 79 3055 4059
spec 18617 17990 18618
subst 18497 18524 18499 18614 18619
subst 18497 18499 18354 18522 18620
refl 18494
law 18622
subst 18496 18488 18354 18621 18623
+ 1 18491
= 18492 18625
= 18490 1
* 51 3950
+ 371 18628
* 51 3965
+ 3026 18630
= 18631 1
+ 5 18628
+ 17 18630
= 18634 25
spec 56 3950 2413
refl 18633
law 18637
subst 18635 18628 3950 18636 18638
+ 1 18630
= 18631 18640
refl 18629
law 18642
subst 18641 371 5 10185 18643
subst 18632 18633 17990 18639 18644
* 51 25
+ 3026 55
= 18646 18647
spec 10024 5 10025
spec 18648 3950 18649
subst 18627 18629 17990 18645 18650
refl 18489
law 18652
subst 18626 18487 17990 18651 18653
subst 18493 18494 18355 18624 18654
* 18350 1
+ 55 18615
= 18656 18657
spec 3050 18346 3051
spec 18658 17990 18659
subst 18352 18489 18355 18655 18660
subst 18352 18355 18277 18486 18661
* 18347 631
* 18350 275
= 18664 18656
refl 18663
law 18666
subst 18665 631 17990 18255 18667
* 1 275
= 17930 18669
= 822 1
+ 18346 51
+ 18349 51
= 18673 1
+ 51 3055
+ 1 18675
spec 4088 3055 4090
+ 3055 51
+ 1 18678
+ 9373 51
+ 5 18680
= 18681 8
+ 9373 1
+ 1 9373
= 18683 18684
spec 15 3055 2413
spec 18685 51 18686
refl 18679
law 18688
subst 18682 18678 18675 18687 18689
+ 18349 1
+ 5 18683
= 18691 18692
spec 22 3055 4100
spec 18693 51 18694
subst 18674 18679 18676 18690 18695
subst 18674 18676 18347 18677 18696
s 18346
= 1 18673
+ 18346 0
s 18700
+ 18349 0
s 18702
= 18703 193
add0 18346
law 18705
refl 18701
law 18707
subst 18704 18700 18346 18706 18708
addS 18346 0
law 18710
subst 18674 18701 18698 18709 18711
refl 18672
law 18713
subst 18699 18672 18698 18712 18714
= 822 193
= 253 1
* 2230 1
* 3401 5
= 18719 1
+ 55 452
+ 371 284
= 18722 1
+ 1 452
+ 5 284
= 18725 8
spec 4050 1 4051
refl 18724
law 18728
subst 18726 452 3055 18727 18729
+ 1 284
= 18722 18731
refl 18721
law 18733
subst 18732 55 1 3872 18734
subst 18723 18724 18346 18730 18735
* 3401 1
+ 55 2638
= 18737 18738
spec 3050 112 3051
spec 18739 1 18740
subst 18720 18721 18346 18736 18741
= 253 64
refl 501
law 18744
subst 18743 268 2230 4000 18745
subst 18717 18718 18346 18742 18746
refl 630
law 18748
subst 18716 501 18346 18747 18749
subst 18671 18698 18672 18715 18750
subst 18671 18672 18347 18697 18751
refl 632
law 18753
subst 18670 630 18347 18752 18754
subst 18345 18663 18348 18668 18755
subst 18345 18348 18277 18662 18756
refl 633
law 18758
subst 18344 632 18277 18757 18759
subst 17932 18278 17941 18343 18760
subst 17932 17941 637 18273 18761
gen 18762
gen 18763
gen 18764
gen 18765
mp 642 17929 18766
intro 18767
imp 349 16749
all 18769
imp 18770 89
all 18771
imp 18772 89
imp 204 18773
all 18774
spec 18774 1 2413
spec 92 1 2413
mp 92 18776 18777
intro 18778
imp 500 16749
all 18780
imp 18781 89
all 18782
imp 18783 89
imp 241 18784
imp 18774 18785
all 18786
imp 2172 620
all 18788
imp 18789 89
all 18790
imp 18791 89
imp 97 18792
ind 18774
* 6 112
s 18795
* 18796 1
* 391 0
s 18798
= 18797 18799
imp 18800 89
all 18801
imp 18802 89
imp 2172 18803
all 18804
spec 18790 0 2413
spec 181 1 2413
imp 97 186
imp 389 18808
all 5907
spec 125 193 2413
spec 18810 0 18811
spec 18809 1 18812
mp 2172 18813 2413
spec 97 1 2413
mp 97 18814 18815
mp 180 18807 18816
intro 18817
dne 18818
intro 18819
gen 18820
mp 18805 18806 18821
intro 18822
intro 18823
mp 18793 18794 18824
spec 16326 5 16327
mp 102 18826 16329
mp 241 18827 2413
mp 204 2413 18828
* 15814 17
s 18830
= 16759 18831
imp 18832 89
all 18833
imp 18834 89
imp 5725 18835
all 18836
imp 18837 89
all 18838
imp 18839 89
* 574 5
= 18841 16958
imp 18842 89
all 18843
imp 18844 89
imp 18845 89
all 18846
* 696 5
= 18848 16969
imp 18849 89
all 18850
imp 18851 89
imp 18852 89
all 18853
imp 18854 89
imp 313 18855
imp 5484 18856
imp 15812 18857
imp 2568 18858
imp 3934 15858
imp 235 18860
all 18861
* 841 5
s 16994
= 18863 18864
imp 18865 89
all 18866
imp 18867 89
imp 18868 89
all 18869
imp 18870 89
imp 241 18871
imp 15939 18872
imp 18862 18873
imp 2653 18874
all 18875
= 59 846
imp 18877 89
all 18878
imp 18879 89
imp 558 18880
imp 235 18881
all 18882
* 874 5
* 15114 1
s 18885
= 18884 18886
imp 18887 89
all 18888
imp 18889 89
imp 18890 89
all 18891
imp 18892 89
imp 241 18893
imp 569 18894
imp 18883 18895
imp 2767 18896
all 18897
all 18898
spec 590 112 2413
spec 18899 17 18900
spec 18876 17 18901
spec 18859 5 18902
mp 554 18903 2413
mp 565 18904 2413
spec 92 17 2413
mp 5428 18905 18906
mp 896 18907 2413
= 7 248
imp 18909 89
all 18910
imp 18911 89
* 17098 17
s 18913
= 17130 18914
imp 18915 89
all 18916
imp 18917 89
imp 18912 18918
all 18919
imp 18920 89
all 18921
imp 18922 89
= 7 929
imp 18924 89
all 18925
imp 18926 89
* 16079 1
* 16110 17
s 18929
= 18928 18930
imp 18931 89
all 18932
imp 18933 89
imp 18927 18934
all 18935
imp 18936 89
all 18937
imp 18938 89
* 127 18914
+ 18940 17
* 17098 18941
s 18942
= 17130 18943
imp 18944 89
all 18945
imp 18946 89
imp 18912 18947
all 18948
* 17 16958
+ 18950 1
spec 18937 18951 2413
* 874 1
= 18953 5
imp 18954 89
all 18955
imp 18956 89
s 17203
* 16808 18958
* 112 18958
+ 18960 5
* 15814 18961
s 18962
= 1 18943
* 17098 1
s 18965
* 127 18966
+ 18967 1
* 17098 18968
s 18969
* 17100 18966
= 18970 18971
* 16110 1
s 18973
* 5 18974
+ 18975 1
* 16110 18976
s 18977
* 16110 5
s 18979
* 18980 18974
= 18978 18981
all 18982
spec 601 15814 2413
spec 18983 112 18984
spec 18972 5 18985
refl 18963
law 18987
subst 18964 18963 18959 18986 18988
imp 5726 89
* 17100 18914
= 17130 18991
imp 18992 89
all 18993
imp 18994 89
* 16110 247
s 18996
= 18953 18997
imp 18998 89
all 18999
imp 19000 89
* 18997 5
= 18953 19002
imp 19003 89
all 19004
imp 19005 89
imp 19001 19006
= 17050 17
imp 19008 89
all 19009
imp 19010 89
= 17050 69
imp 19012 89
all 19013
imp 19014 89
imp 19011 19015
all 19016
* 193 694
s 19018
spec 463 19019 2413
spec 19017 16808 19020
spec 19007 18958 19021
= 18928 18997
imp 19023 89
all 19024
imp 19025 89
imp 17127 19026
spec 19027 1 2413
spec 210 1 2413
spec 209 127 19029
spec 466 1 2413
spec 465 127 19031
mp 18912 19032 2413
mp 5031 19030 19033
mp 18990 19034 2413
mp 283 19028 19035
mp 17134 19022 19036
mp 18995 2413 19037
intro 19038
* 16110 112
s 19040
* 18997 19041
= 18928 19042
imp 19043 89
all 19044
imp 19045 89
subst 5682 1 127 2413 5735
* 929 846
s 19048
* 19049 1
= 19050 5
imp 19051 89
all 19052
imp 19053 89
* 18958 16808
= 1 18991
* 17100 1
* 1 17100
= 19057 19058
spec 66 16808 2413
spec 19059 18958 19060
refl 18959
law 19062
subst 19056 18959 19055 19061 19063
* 15084 1
= 19065 18914
imp 19066 89
all 19067
imp 19068 89
= 19050 19041
imp 19070 89
all 19071
imp 19072 89
* 19041 5
= 19050 19074
imp 19075 89
all 19076
imp 19077 89
imp 19073 19078
* 1103 879
s 19080
* 19081 1
= 19082 17
imp 19083 89
all 19084
imp 19085 89
= 19082 69
imp 19087 89
all 19088
imp 19089 89
imp 19086 19090
all 19091
spec 463 15055 2413
spec 19092 18958 19093
spec 19079 16808 19094
* 15055 17
= 19096 18958
spec 19067 17 2413
mp 19097 19098 2413
intro 19099
mp 19069 19095 19100
subst 19054 19055 18959 19064 19101
subst 19046 127 1 19047 19102
mp 18995 2413 19103
intro 19104
mp 18990 19039 19105
intro 19106
dne 19107
subst 18957 18959 18963 18989 19108
intro 19109
gen 19110
mp 18949 18952 19111
intro 19112
mp 18939 2413 19113
intro 19114
gen 19115
mp 18844 2413 19116
intro 19117
dne 19118
mp 18923 2413 19119
intro 19120
gen 19121
mp 18847 18908 19122
intro 19123
dne 19124
mp 18840 2413 19125
intro 19126
gen 19127
mp 18772 18829 19128
intro 19129
dne 19130
intro 19131
intro 19132
gen 19133
mp 18787 18825 19134
mp 18775 18779 19135
intro 19136
intro 19137
gen 19138
gen 19139
mp 629 18768 19140
intro 19141
s 148
* 17 19143
+ 19144 5
* 112 19145
s 19146
= 19147 1
* 17 17
* 5 19149
* 1 19150
+ 3949 6303
+ 19151 19152
+ 51 19153
s 314
* 19155 19143
= 1 19156
= 19156 1
+ 51 6303
+ 51 3949
* 19159 19160
+ 51 3950
+ 51 3956
* 19162 19163
= 19164 1
+ 19151 6303
+ 19160 19166
* 5 17935
+ 19168 3950
+ 19163 19169
= 19170 1
+ 3949 19166
+ 51 19172
+ 3956 19169
+ 51 19174
= 19175 231
+ 19168 1
+ 3956 19177
+ 19168 3958
= 19178 19179
+ 4769 8
+ 5 4772
= 19181 19182
all 19183
spec 34 3949 2413
spec 19184 19151 19185
spec 19180 6303 19186
refl 19173
law 19188
subst 19176 19172 19153 19187 19189
+ 19163 1
+ 51 3958
= 19191 19192
spec 8442 3949 8443
spec 19193 19166 19194
subst 19171 19173 19154 19190 19195
* 51 19160
* 6303 19160
+ 19197 19198
* 51 19163
* 3950 19163
+ 19200 19201
= 19202 1
+ 19160 19198
+ 19163 19201
= 19205 19191
= 19201 1
+ 6303 19151
+ 1 3950
= 11685 19209
spec 15 6303 2413
spec 19210 19151 19211
* 6303 3949
+ 18192 19213
* 3950 51
* 3950 3956
+ 19215 19216
= 19217 1
+ 6303 19213
+ 3950 19216
= 19220 11685
= 19216 1
* 1 19149
* 5 19223
* 5 17934
* 17 19225
= 19226 1
* 64 19149
spec 10090 19149 10091
* 59 19149
* 69 17934
* 1 17934
= 19231 19232
refl 19230
law 19234
subst 19233 59 64 10135 19235
= 1 19231
spec 84 19149 10140
subst 19237 19230 19224 19238 19235
subst 19227 19230 19228 19236 19239
subst 19227 19228 19151 19229 19240
* 17 3949
* 5 19242
* 112 3956
* 17 19244
= 19245 70
= 19244 1
* 3949 17
* 3956 1
* 5 452
= 19249 19250
spec 85 17 9905
spec 19251 17 19252
* 70 17
* 148 112
= 19255 3055
refl 19254
law 19257
subst 19256 70 3949 4012 19258
= 1 19255
spec 11444 1 11445
spec 6327 17 19261
subst 19260 19254 19242 19262 19258
subst 19247 19254 19248 19259 19263
subst 19247 19248 19223 19253 19264
refl 19243
law 19266
subst 19246 19242 19223 19265 19267
spec 6367 3949 6368
subst 19222 19243 19224 19268 19269
subst 19222 19224 19151 19241 19270
refl 19219
law 19272
subst 19221 19213 19151 19271 19273
+ 1 19216
= 19217 19275
spec 53 6303 2413
refl 19214
law 19278
subst 19276 18192 6303 19277 19279
subst 19218 19219 19208 19274 19280
* 3950 231
+ 19215 6365
= 19282 19283
* 3965 8
* 3965 5
+ 19286 11668
= 19285 19287
all 19288
spec 74 6303 2413
spec 19289 51 19290
spec 19284 3949 19291
subst 19207 19214 19208 19281 19292
subst 19207 19208 19166 19212 19293
refl 19204
law 19295
subst 19206 19198 19166 19294 19296
+ 1 19201
= 19202 19298
= 19200 1
* 51 51
* 51 3949
+ 19301 19302
* 51 3956
+ 19301 19304
= 19305 1
+ 51 19302
+ 51 19304
= 19308 231
spec 56 3949 2413
refl 19307
law 19311
subst 19309 19302 3949 19310 19312
+ 1 19304
= 19305 19314
spec 56 51 2413
refl 19303
law 19317
subst 19315 19301 51 19316 19318
subst 19306 19307 19160 19313 19319
* 51 231
+ 19301 55
= 19321 19322
spec 10024 51 10025
spec 19323 3949 19324
subst 19300 19303 19160 19320 19325
refl 19199
law 19327
subst 19299 19197 19160 19326 19328
subst 19203 19204 19167 19297 19329
* 19162 1
+ 55 6365
= 19331 19332
spec 3050 6303 3051
spec 19333 19160 19334
subst 19165 19199 19167 19330 19335
subst 19165 19167 19154 19196 19336
* 19159 592
* 19162 19143
= 19339 19331
= 19143 1
+ 3949 51
+ 1 3956
= 3958 19343
spec 15 3949 2413
spec 19344 51 19345
s 3949
+ 3956 51
= 1 19348
= 19348 1
+ 3949 0
s 19351
+ 3956 0
s 19353
= 19354 193
add0 3949
law 19356
refl 19352
law 19358
subst 19355 19351 3949 19357 19359
addS 3949 0
law 19361
subst 19350 19352 19347 19360 19362
refl 19342
law 19364
subst 19349 19342 19347 19363 19365
= 19143 193
refl 592
law 19368
subst 19367 70 3949 4012 19369
subst 19341 19347 19342 19366 19370
subst 19341 19342 19160 19346 19371
refl 19338
law 19373
subst 19340 592 19160 19372 19374
* 1 19143
= 19156 19376
= 19155 1
+ 6303 51
spec 19210 51 19211
s 6303
+ 3950 51
= 1 19382
= 19382 1
+ 6303 0
s 19385
+ 3950 0
s 19387
= 19388 193
add0 6303
law 19390
refl 19386
law 19392
subst 19389 19385 6303 19391 19393
addS 6303 0
law 19395
subst 19384 19386 19381 19394 19396
refl 19379
law 19398
subst 19383 19379 19381 19397 19399
= 19155 193
refl 597
law 19402
subst 19401 69 6303 6358 19403
subst 19378 19381 19379 19400 19404
subst 19378 19379 19159 19380 19405
refl 598
law 19407
subst 19377 597 19159 19406 19408
subst 19158 19338 19161 19375 19409
subst 19158 19161 19154 19337 19410
subst 19157 598 19154 19411 19408
+ 19153 51
+ 3956 3950
+ 19168 19414
+ 19415 51
= 19416 1
+ 51 19152
+ 19151 19418
+ 19168 231
+ 51 19177
= 19420 19421
* 17 17955
+ 19423 8
+ 19423 1
+ 5 19425
= 19424 19426
all 19427
spec 34 19151 2413
spec 19428 51 19429
spec 19422 19152 19430
+ 19152 51
+ 19151 19432
+ 19414 51
+ 19168 19434
= 19435 19177
= 19434 1
+ 3949 19159
+ 3956 231
= 19439 19192
spec 19184 51 19185
spec 19440 6303 19441
+ 3949 19379
+ 3956 19382
= 19444 3958
refl 19443
law 19446
subst 19445 19379 19159 19380 19447
+ 19414 1
+ 3956 11685
= 19449 19450
+ 4769 5
+ 19452 1
= 19453 19181
all 19454
spec 23 3949 2413
spec 19455 6303 19456
spec 19451 51 19457
subst 19437 19443 19438 19448 19458
subst 19437 19438 19418 19442 19459
refl 19433
law 19461
subst 19436 19432 19418 19460 19462
+ 19415 1
+ 19168 19449
= 19464 19465
+ 19423 5
+ 19467 1
= 19468 19424
all 19469
spec 23 19151 2413
spec 19470 19152 19471
spec 19466 51 19472
subst 19417 19433 19419 19463 19473
subst 19417 19419 19154 19431 19474
s 19153
= 1 19416
+ 19153 0
s 19478
+ 19415 0
s 19480
= 19481 193
add0 19153
law 19483
refl 19479
law 19485
subst 19482 19478 19153 19484 19486
addS 19153 0
law 19488
subst 19417 19479 19476 19487 19489
refl 19413
law 19491
subst 19477 19413 19476 19490 19492
= 19147 193
= 19146 1
* 1 6303
+ 19496 5
+ 1 19497
* 17 19498
* 5 3950
+ 19500 17
+ 5 19501
* 112 19502
= 19503 1
* 17 19497
+ 70 19505
* 112 19501
+ 148 19507
= 19508 1
+ 3949 19505
+ 3956 19507
= 19511 3958
= 19507 1
* 17 19496
+ 19514 69
* 112 19500
+ 19516 314
= 19517 1
+ 19151 69
+ 19168 314
= 19520 19177
refl 19519
law 19522
subst 19521 69 6303 6358 19523
+ 1 314
= 19517 19525
= 19516 1
* 17 6303
* 1 19528
* 5 18544
= 19530 59
= 18544 1
* 6303 17
spec 6367 17 6368
* 69 17
= 18550 3055
refl 19535
law 19537
subst 19536 69 6303 6358 19538
= 1 18550
spec 11700 17 11701
subst 19540 19535 19528 19541 19538
subst 19532 19535 19533 19539 19542
subst 19532 19533 19150 19534 19543
refl 19529
law 19545
subst 19531 19528 19150 19544 19546
* 3949 6303
spec 19251 6303 19252
* 70 6303
* 148 3950
= 19551 17933
refl 19550
law 19553
subst 19552 70 3949 4012 19554
= 1 19551
spec 6327 6303 19261
subst 19556 19550 19514 19557 19554
subst 19527 19550 19548 19555 19558
subst 19527 19548 19529 19549 19559
subst 19527 19529 19151 19547 19560
refl 19515
law 19562
subst 19526 19514 19151 19561 19563
subst 19518 19519 19166 19524 19564
+ 19500 1
* 112 19566
+ 19516 452
= 19567 19568
spec 2996 19496 2997
spec 19569 5 19570
subst 19513 19515 19166 19565 19571
refl 19510
law 19573
subst 19512 19505 19166 19572 19574
+ 1 19507
= 19508 19576
refl 19506
law 19578
subst 19577 70 3949 4012 19579
subst 19509 19510 19172 19575 19580
spec 2996 1 2997
spec 4809 19497 19582
subst 19504 19506 19172 19581 19583
subst 19504 19172 19153 19187 19584
= 19146 452
= 19145 1
+ 19497 1
+ 19501 5
= 19589 1
+ 19496 13
+ 19500 8
+ 5 19566
= 19592 19593
* 17 3965
+ 19595 8
+ 19595 1
+ 5 19597
= 19596 19598
all 19599
spec 34 19496 2413
spec 19600 1 19601
spec 19594 5 19602
+ 19496 8
+ 19500 18
= 19605 19566
refl 19604
law 19607
subst 19606 8 13 17541 19608
+ 19501 1
+ 19500 25
= 19610 19611
+ 19595 5
+ 19613 1
= 19614 19596
all 19615
spec 23 19496 2413
spec 19616 5 19617
spec 19612 1 19618
subst 19590 19604 19591 19609 19619
subst 19590 19591 19498 19603 19620
= 19145 13
= 19144 1
* 5 19160
* 17 19163
= 19625 1
+ 5 19496
spec 16722 19496 16723
* 5 3949
+ 4795 19629
* 17 3956
+ 2972 19631
= 19632 1
+ 5 19629
+ 17 19631
= 19635 25
= 19631 1
* 64 17
spec 10090 17 10091
* 59 17
* 69 112
= 19641 3055
refl 19640
law 19643
subst 19642 59 64 10135 19644
= 1 19641
spec 84 17 10140
subst 19646 19640 19629 19647 19644
subst 19637 19640 19638 19645 19648
subst 19637 19638 19496 19639 19649
refl 19634
law 19651
subst 19636 19629 19496 19650 19652
+ 1 19631
= 19632 19654
refl 19630
law 19656
subst 19655 4795 5 4800 19657
subst 19633 19634 19627 19653 19658
spec 4806 3949 4812
subst 19626 19630 19627 19659 19660
subst 19626 19627 19497 19628 19661
= 19144 70
refl 593
law 19664
subst 19663 592 19160 19372 19665
subst 19623 19624 19497 19662 19666
refl 594
law 19668
subst 19622 593 19497 19667 19669
subst 19587 19588 19498 19621 19670
refl 595
law 19672
subst 19586 594 19498 19671 19673
subst 19495 19499 19153 19585 19674
refl 596
law 19676
subst 19494 595 19153 19675 19677
subst 19148 19476 19413 19493 19678
subst 19148 19413 19154 19475 19679
subst 19148 19154 598 19412 19680
gen 19681
gen 19682
gen 19683
mp 602 19142 19684
intro 19685
* 14447 5
* 15055 1
s 19688
= 19687 19689
imp 19690 89
all 19691
imp 19692 89
imp 19693 89
all 19694
imp 19695 89
= 58 247
imp 19697 89
all 19698
spec 15811 193 2413
spec 363 1 2413
mp 363 19700 19701
imp 792 186
imp 15679 19703
spec 18810 17 18811
spec 19704 112 19705
+ 193 5
= 19707 17
spec 347 5 2413
+ 6 17
= 19710 1
+ 51 13
+ 168 5
= 1 19713
= 19713 1
+ 12667 5
= 19716 1
+ 51 18
= 19718 231
refl 4087
law 19720
subst 19719 8 13 17541 19721
+ 12667 1
+ 51 25
= 19723 19724
spec 8442 5 8443
spec 19725 1 19726
subst 19717 4087 19712 19722 19727
= 19713 13
= 168 1
spec 16722 51 16723
= 1 12672
= 12672 1
= 12676 193
refl 3333
law 19735
subst 19734 3332 5 6153 19736
addS 5 0
law 19738
subst 19733 3333 6 19737 19739
refl 3328
law 19741
subst 19732 3328 6 19740 19742
subst 19730 3328 2443 19731 19743
refl 7
law 19745
subst 19729 6 2443 19744 19746
subst 19715 8440 19712 19728 19747
subst 19714 7 19712 19748 19746
+ 231 5
spec 8442 1 8443
spec 8441 5 19751
= 19710 42
refl 19707
law 19754
subst 19753 193 231 3346 19755
subst 19711 19750 19712 19752 19756
subst 19711 19712 7 19749 19757
subst 19711 7 17 2413 19758
mp 19708 19709 19759
intro 19760
mp 349 19706 19761
mp 1391 19762 2413
mp 313 19702 19763
* 15961 5
s 19065
= 19765 19766
imp 19767 89
all 19768
imp 19769 89
imp 19770 89
all 19771
imp 19772 89
* 14447 1
* 14446 14446
* 14446 19775
s 19776
= 19774 19777
imp 19778 89
all 19779
= 231 14446
imp 19781 89
all 19782
imp 19783 89
spec 542 570 2413
spec 13439 247 13440
mp 3505 19786 13442
mp 2653 19787 2413
mp 19784 19785 19788
* 248 846
s 19790
* 19791 5
s 19050
= 19792 19793
imp 19794 89
all 19795
imp 19796 89
imp 19797 89
all 19798
imp 19799 89
* 245 15960
* 3913 19801
+ 19802 5
* 15961 19803
= 19804 19766
imp 19805 89
all 19806
imp 19807 89
* 268 14446
* 1590 19809
+ 19810 1
spec 19798 19811 2413
* 14447 19811
* 15055 19810
s 19814
= 19813 19815
spec 19806 19810 2413
= 19804 1
* 14447 19810
+ 19819 19774
* 15961 19802
+ 19821 19765
= 19822 1
+ 19819 19777
* 15960 15960
* 15960 19825
s 19826
+ 19821 19827
= 19828 1
* 695 19810
s 19830
+ 19819 19831
* 14993 19802
s 19833
+ 19821 19834
= 19835 1
+ 14447 695
* 19837 19810
s 19838
+ 15961 14993
* 19840 19802
s 19841
* 1 19802
s 19843
= 19842 19844
= 1 15084
= 15084 1
+ 268 168
* 19848 694
s 19849
+ 245 268
* 19851 701
s 19852
= 19853 1
+ 14446 695
s 19855
= 1 19840
+ 15961 1
+ 15960 1
s 19859
= 19858 19860
spec 11 14446 2413
spec 19861 695 19862
refl 19837
law 19864
subst 19857 19837 19856 19863 19865
= 19853 193
* 19851 1
+ 256 501
= 19868 19869
+ 248 5
* 19871 1
+ 7557 59
= 19872 19873
all 19874
spec 80 268 2413
spec 19875 168 19876
spec 19870 694 19877
refl 19850
law 19879
subst 19867 19849 19855 19878 19880
subst 19854 19856 19837 19866 19881
s 7354
= 15084 19883
s 1611
= 1 19851
addS 268 17
law 19887
refl 19848
law 19889
subst 19886 19848 19885 19888 19890
= 248 193
+ 245 112
= 1 19893
refl 1611
law 19895
subst 19894 1611 127 2413 19896
refl 245
law 19898
subst 19892 127 1611 19897 19899
subst 17511 19885 19848 19891 19900
refl 15055
law 19902
subst 19884 245 19848 19901 19903
subst 19847 19850 19837 19882 19904
subst 19846 15055 19837 19905 19903
refl 19839
law 19907
subst 19845 19837 15055 19906 19908
+ 19819 19830
s 19910
+ 19821 19833
s 19912
= 19913 193
= 1 19841
* 19840 1
* 15961 1
* 14993 1
+ 19917 19918
= 19916 19919
+ 19791 5
* 19921 1
* 19791 1
+ 19923 59
= 19922 19924
all 19925
spec 80 14447 2413
spec 19926 695 19927
spec 19920 19810 19928
refl 19838
law 19930
subst 19915 19838 19910 19929 19931
refl 19911
law 19933
subst 19914 19910 19838 19932 19934
addS 19819 19830
law 19936
subst 19836 19911 19839 19935 19937
subst 19836 19839 19815 19909 19938
+ 19821 193
= 19828 19940
= 1 19833
= 19833 1
* 168 1590
* 694 19809
* 19944 19945
* 701 19801
* 1 19947
= 19948 19826
* 268 3913
= 1 19950
= 19950 1
* 268 405
* 245 14211
= 19954 256
refl 19953
law 19956
subst 19955 405 694 2413 19957
+ 19500 3956
+ 6303 19959
+ 5 19960
= 1 19954
= 19954 1
+ 5 6303
* 2230 19964
* 3401 3951
= 19966 1
+ 19964 19959
+ 3951 1
+ 17 11685
= 19969 19970
spec 4777 6303 4778
spec 19971 19959 19972
* 51 19964
* 112 19964
+ 19974 19975
* 51 3951
* 127 3951
+ 19977 19978
= 19979 1
+ 19964 19975
+ 3951 19978
= 19982 19969
= 19978 1
+ 3956 19500
= 4772 4798
spec 15 3956 2413
spec 19986 19500 19987
* 112 6303
+ 148 19989
* 127 3950
+ 146 19991
= 19992 1
+ 3956 19989
+ 4769 19991
= 19995 4772
= 19991 1
* 5 314
* 17 274
= 19999 70
refl 19998
law 20001
subst 20000 314 3950 4052 20002
* 3956 17
* 4769 1
* 17 2638
= 20005 20006
spec 6328 112 6329
spec 20007 17 20008
* 148 17
* 146 112
= 20011 3055
refl 20010
law 20013
subst 20012 148 3956 18583 20014
= 1 20011
* 146 1
* 127 70
= 20017 20018
spec 9859 5 9860
spec 20019 17 20020
subst 20016 20010 19989 20021 20014
subst 19997 20010 20004 20015 20022
subst 19997 20004 19998 20009 20023
subst 19997 19998 19500 20003 20024
refl 19994
law 20026
subst 19996 19989 19500 20025 20027
+ 1 19991
= 19992 20029
refl 19990
law 20031
subst 20030 148 3956 18583 20032
subst 19993 19994 19985 20028 20033
* 127 25
+ 146 2638
= 20035 20036
* 247 8
+ 6332 2753
= 20038 20039
all 20040
spec 74 112 2413
spec 20041 5 20042
spec 20037 6303 20043
subst 19984 19990 19985 20034 20044
subst 19984 19985 19959 19988 20045
refl 19981
law 20047
subst 19983 19975 19959 20046 20048
+ 1 19978
= 19979 20050
= 19977 1
* 51 6303
+ 371 20053
+ 3026 18628
= 20055 1
+ 5 20053
+ 17 18628
= 20058 25
spec 56 6303 2413
refl 20057
law 20061
subst 20059 20053 6303 20060 20062
+ 1 18628
= 20055 20064
refl 20054
law 20066
subst 20065 371 5 10185 20067
subst 20056 20057 19964 20063 20068
spec 18648 6303 18649
subst 20052 20054 19964 20069 20070
refl 19976
law 20072
subst 20051 19974 19964 20071 20073
subst 19980 19981 19968 20049 20074
spec 18739 19964 18740
subst 19967 19976 19968 20075 20076
subst 19967 19968 19961 19973 20077
* 2230 405
* 3401 14211
= 20080 18737
= 14211 1
* 12667 5
* 2230 17
= 20084 1
+ 371 69
+ 3026 314
= 20087 1
+ 5 69
+ 17 314
= 20090 25
refl 20089
law 20092
subst 20091 69 6303 6358 20093
= 20087 19525
refl 20086
law 20096
subst 20095 371 5 10185 20097
subst 20088 20089 19964 20094 20098
= 18718 18721
spec 3050 17 3051
spec 20100 5 20101
subst 20085 20086 19964 20099 20102
= 14211 3949
refl 405
law 20105
subst 20104 168 12667 12689 20106
subst 20082 20083 19964 20103 20107
refl 20079
law 20109
subst 20081 405 19964 20108 20110
* 1 14211
= 19954 20112
subst 20113 268 2230 4000 19957
subst 19963 20079 19965 20111 20114
subst 19963 19965 19961 20078 20115
subst 19962 19953 19961 20116 19957
* 12667 4767
* 2230 4770
= 20119 1
+ 6303 19500
+ 4767 20121
+ 3950 19595
+ 4770 20123
= 20124 1
+ 3956 20121
+ 5 20126
+ 4769 20123
+ 17 20128
= 20129 25
= 20128 1
+ 6303 19985
+ 4769 19595
+ 3950 20133
= 20134 11685
refl 20132
law 20136
subst 20135 19985 19959 19988 20137
+ 4769 11685
+ 3950 4772
= 20139 20140
+ 9364 8
+ 9364 1
+ 5 20143
= 20142 20144
all 20145
spec 34 3956 2413
spec 20146 6303 20147
spec 20141 19500 20148
subst 20131 20132 19960 20138 20149
refl 20127
law 20151
subst 20130 20126 19960 20150 20152
spec 4774 20121 4779
subst 20125 20127 19961 20153 20154
* 51 4767
* 17 4767
+ 20156 20157
* 51 4770
* 112 4770
+ 20159 20160
= 20161 1
+ 4767 20157
+ 4770 20160
= 20164 4771
= 20160 1
+ 69 19631
* 112 4769
+ 314 20168
= 20169 1
+ 6303 19631
+ 3950 20168
= 20172 11685
= 20168 1
* 6303 112
spec 6367 112 6368
* 314 127
= 20177 4049
refl 19641
law 20179
subst 20178 69 6303 6358 20180
= 1 20177
spec 11700 112 11701
subst 20182 19641 19631 20183 20180
subst 20174 19641 20175 20181 20184
subst 20174 20175 19500 20176 20185
refl 20171
law 20187
subst 20173 19631 19500 20186 20188
+ 1 20168
= 20169 20190
refl 20167
law 20192
subst 20191 69 6303 6358 20193
subst 20170 20171 20121 20189 20194
* 112 25
+ 314 452
= 20196 20197
spec 2996 5 2997
spec 20198 3956 20199
subst 20166 20167 20121 20195 20200
refl 20163
law 20202
subst 20165 20157 20121 20201 20203
+ 1 20160
= 20161 20205
= 20159 1
+ 371 19304
* 51 4769
+ 3026 20209
= 20210 1
+ 5 19304
+ 17 20209
= 20213 25
spec 56 3956 2413
refl 20212
law 20216
subst 20214 19304 3956 20215 20217
+ 1 20209
= 20210 20219
refl 20208
law 20221
subst 20220 371 5 10185 20222
subst 20211 20212 4767 20218 20223
spec 18648 3956 18649
subst 20207 20208 4767 20224 20225
refl 20158
law 20227
subst 20206 20156 4767 20226 20228
subst 20162 20163 20122 20204 20229
spec 20100 4767 20101
subst 20120 20158 20122 20230 20231
subst 20120 20122 19961 20155 20232
* 12667 1590
* 2230 3913
= 20235 18718
= 3913 1
* 2230 5
* 3401 17
= 20239 1
+ 371 148
+ 3026 146
= 20242 1
+ 5 148
+ 17 146
= 20245 25
refl 20244
law 20247
subst 20246 148 3956 18583 20248
+ 1 146
= 20242 20250
refl 20241
law 20252
subst 20251 371 5 10185 20253
subst 20243 20244 4767 20249 20254
spec 18739 5 18740
subst 20240 20241 4767 20255 20256
= 3913 3949
refl 1590
law 20259
subst 20258 268 2230 4000 20260
subst 20237 20238 4767 20257 20261
refl 20234
law 20263
subst 20236 1590 4767 20262 20264
* 1 3913
= 19950 20266
refl 19944
law 20268
subst 20267 168 12667 12689 20269
subst 19952 20234 20118 20265 20270
subst 19952 20118 19961 20233 20271
subst 19952 19961 19953 20117 20272
subst 19952 19953 14446 19958 20273
subst 19951 19944 14446 20274 20269
* 15960 1
= 20276 19826
= 1 19947
= 19947 1
* 694 268
* 20280 14446
* 701 245
* 20282 15960
* 1 15960
= 20283 20284
spec 7368 268 7369
refl 20281
law 20287
subst 20285 20280 14446 20286 20288
= 1 20283
* 20282 1
* 701 256
= 20291 20292
spec 7399 268 7400
spec 20293 14446 20294
subst 20290 20281 19945 20295 20288
subst 20279 20281 19775 20289 20296
refl 19945
law 20298
subst 20278 19945 19775 20297 20299
refl 19776
law 20301
subst 20277 19775 19945 20300 20302
subst 19949 14446 19944 20275 20303
* 3913 1
* 14993 20305
* 19950 6285
= 20306 20307
* 15039 59
* 253 10399
= 20309 20310
all 20311
* 8715 59
* 1033 70
= 20313 20314
all 20315
all 20316
spec 549 168 2413
spec 20317 694 20318
spec 20312 1590 20319
spec 20308 19809 20320
subst 19943 19946 19776 20304 20321
refl 19830
law 20323
subst 19942 19830 19776 20322 20324
refl 19824
law 20326
subst 19941 19776 19830 20325 20327
subst 19829 19832 19815 19939 20328
+ 19821 1
= 19822 20330
refl 19820
law 20332
subst 20331 19774 19777 2413 20333
subst 19823 19824 19815 20329 20334
+ 19802 1
* 15961 20336
+ 19821 19917
= 20337 20338
* 19791 8
+ 19792 19923
= 20340 20341
all 20342
spec 74 14447 2413
spec 20343 19810 20344
spec 20339 1 20345
subst 19818 19820 19815 20335 20346
mp 19816 19817 20347
intro 20348
mp 19808 19812 20349
intro 20350
mp 19800 2413 20351
intro 20352
gen 20353
mp 19780 19789 20354
intro 20355
dne 20356
mp 19773 2413 20357
intro 20358
gen 20359
mp 19699 19764 20360
intro 20361
dne 20362
mp 19696 2413 20363
intro 20364
gen 20365
mp 240 2413 20366
intro 20367
dne 20368
intro 20369
intro 20370
intro 20371
intro 20372
gen 20373
gen 20374
gen 20375
gen 20376
mp 591 19686 20377
intro 20378
* 274 69
= 20380 1
* 112 83
* 112 69
* 127 20383
= 20384 1
* 112 10089
* 146 148
= 1 20387
spec 20019 70 20020
refl 545
law 20390
subst 20388 545 20386 20389 20391
= 20384 2638
= 20383 1
* 17 148
= 1 20395
= 20395 1
= 20395 70
refl 10089
law 20399
subst 20398 70 3949 4012 20400
subst 20397 19629 19496 19650 20401
subst 20396 10089 19496 20402 20400
* 17 64
= 19989 1
* 1 69
= 19998 59
refl 20406
law 20408
subst 20407 69 6303 6358 20409
* 3949 5
spec 19251 5 19252
* 70 5
= 20010 3949
refl 20413
law 20415
subst 20414 70 3949 4012 20416
= 1 20010
spec 6327 5 19261
subst 20418 20413 20404 20419 20416
subst 20405 20413 20411 20417 20420
subst 20405 20411 20406 20412 20421
subst 20405 20406 19496 20410 20422
= 20383 452
refl 83
law 20425
subst 20424 59 64 10135 20426
subst 20394 20404 19496 20423 20427
subst 20394 19496 10089 20403 20428
refl 20382
law 20430
subst 20393 83 10089 20429 20431
subst 20385 20386 545 20392 20432
spec 18559 59 18560
subst 20381 20382 545 20433 20434
gen 20435
gen 20436
gen 20437
gen 20438
mp 550 20379 20439
intro 20440
spec 236 1 2413
mp 235 20442 2413
* 17 19149
s 20444
= 1060 20445
imp 20446 89
all 20447
imp 20448 89
s 59
* 6 20450
= 20451 537
spec 20447 20450 2413
s 64
* 193 20454
* 1 1
* 1 20456
s 20457
= 20455 20458
subst 4943 5 193 2413 4974
* 6 5
s 20461
* 3089 20462
= 20463 1
+ 20456 20457
+ 20456 20465
+ 20456 20466
+ 1 20467
+ 1 20468
+ 1 20469
+ 51 20470
+ 51 20471
* 193 193
* 193 20473
s 20474
* 6 6
* 6 20476
s 20477
= 1 20478
= 20478 1
+ 20471 51
+ 535 536
+ 535 20482
+ 535 20483
+ 5 20484
+ 5 20485
+ 5 20486
+ 51 20487
+ 20488 51
= 20489 1
+ 20470 51
+ 51 20491
+ 20487 51
+ 51 20493
= 20494 231
= 20493 1
+ 51 20469
+ 1 20497
spec 4088 20469 4090
+ 20469 51
+ 1 20500
+ 20486 51
+ 5 20502
= 20503 8
= 20502 1
+ 51 20468
+ 1 20506
spec 4088 20468 4090
+ 20468 51
+ 1 20509
+ 20485 51
+ 5 20511
= 20512 8
= 20511 1
+ 51 20467
+ 1 20515
spec 4088 20467 4090
+ 20467 51
+ 1 20518
+ 20484 51
+ 5 20520
= 20521 8
= 20520 1
+ 51 20466
+ 20456 20524
+ 535 231
+ 535 1
+ 51 20527
= 20526 20528
+ 19149 8
+ 19149 1
+ 5 20531
= 20530 20532
all 20533
spec 34 20456 2413
spec 20534 51 20535
spec 20529 20466 20536
+ 20466 51
+ 20456 20538
+ 20483 51
+ 535 20540
= 20541 20527
= 20540 1
+ 51 20465
+ 20456 20544
spec 20529 20465 20536
+ 20465 51
+ 20456 20547
+ 20482 51
+ 535 20549
= 20550 20527
= 20549 1
+ 51 20457
+ 20456 20553
spec 20529 20457 20536
+ 20457 51
+ 20456 20556
+ 536 51
+ 535 20558
= 20559 20527
+ 536 1
+ 1 536
= 20561 20562
spec 15 20457 2413
spec 20563 51 20564
refl 20557
law 20566
subst 20560 20556 20553 20565 20567
+ 20482 1
+ 535 20561
= 20569 20570
+ 19149 5
+ 20572 1
= 20573 20530
all 20574
spec 23 20456 2413
spec 20575 20457 20576
spec 20571 51 20577
subst 20552 20557 20554 20568 20578
subst 20552 20554 20544 20555 20579
refl 20548
law 20581
subst 20551 20547 20544 20580 20582
+ 20483 1
+ 535 20569
= 20584 20585
spec 20575 20465 20576
spec 20586 51 20587
subst 20543 20548 20545 20583 20588
subst 20543 20545 20524 20546 20589
refl 20539
law 20591
subst 20542 20538 20524 20590 20592
+ 20484 1
+ 535 20584
= 20594 20595
spec 20575 20466 20576
spec 20596 51 20597
subst 20523 20539 20525 20593 20598
subst 20523 20525 20515 20537 20599
refl 20519
law 20601
subst 20522 20518 20515 20600 20602
+ 20485 1
+ 5 20594
= 20604 20605
spec 22 20467 4100
spec 20606 51 20607
subst 20514 20519 20516 20603 20608
subst 20514 20516 20506 20517 20609
refl 20510
law 20611
subst 20513 20509 20506 20610 20612
+ 20486 1
+ 5 20604
= 20614 20615
spec 22 20468 4100
spec 20616 51 20617
subst 20505 20510 20507 20613 20618
subst 20505 20507 20497 20508 20619
refl 20501
law 20621
subst 20504 20500 20497 20620 20622
+ 20487 1
+ 5 20614
= 20624 20625
spec 22 20469 4100
spec 20626 51 20627
subst 20496 20501 20498 20623 20628
subst 20496 20498 20471 20499 20629
refl 20492
law 20631
subst 20495 20491 20471 20630 20632
+ 20488 1
+ 51 20624
= 20634 20635
spec 8442 20470 8443
spec 20636 51 20637
subst 20490 20492 20472 20633 20638
s 20471
= 1 20489
+ 20471 0
s 20642
+ 20488 0
s 20644
= 20645 193
add0 20471
law 20647
refl 20643
law 20649
subst 20646 20642 20471 20648 20650
addS 20471 0
law 20652
subst 20490 20643 20640 20651 20653
refl 20481
law 20655
subst 20641 20481 20640 20654 20656
= 20478 193
= 20477 1
+ 1 20456
+ 1 20660
+ 51 20661
* 231 20662
+ 5 535
+ 5 20664
+ 51 20665
* 2443 20666
= 20667 1
+ 1 20466
+ 20662 20669
+ 5 20483
+ 20666 20671
= 20672 1
+ 20661 20669
+ 51 20674
+ 20665 20671
+ 51 20676
= 20677 231
= 20676 1
+ 20660 20669
+ 1 20680
+ 20664 20671
+ 5 20682
= 20683 8
= 20682 1
+ 20456 20669
+ 1 20686
+ 535 20671
+ 5 20688
= 20689 8
+ 535 8
+ 5 20527
= 20691 20692
spec 20534 1 20535
spec 20693 20466 20694
refl 20687
law 20696
subst 20690 20686 20468 20695 20697
+ 20664 1
= 20699 20692
spec 22 20456 4100
spec 20700 20669 20701
subst 20685 20687 20469 20698 20702
refl 20681
law 20704
subst 20684 20680 20469 20703 20705
+ 20665 1
+ 5 20699
= 20707 20708
spec 22 20660 4100
spec 20709 20669 20710
subst 20679 20681 20470 20706 20711
refl 20675
law 20713
subst 20678 20674 20470 20712 20714
+ 20666 1
+ 51 20707
= 20716 20717
spec 8442 20661 8443
spec 20718 20669 20719
subst 20673 20675 20471 20715 20720
* 51 20662
* 1 20662
+ 20722 20723
* 51 20666
* 5 20666
+ 20725 20726
= 20727 1
+ 20662 20723
+ 20666 20726
= 20730 20716
= 20726 1
* 1 20661
+ 52 20733
* 5 20665
+ 4795 20735
= 20736 1
+ 1 20733
+ 5 20735
= 20739 8
= 20735 1
* 1 20660
+ 20456 20742
* 5 20664
+ 535 20744
= 20745 20527
* 5 8
+ 535 59
= 20747 20748
spec 73 1 17406
spec 20749 20456 20750
refl 20743
law 20752
subst 20746 20742 20465 20751 20753
spec 20749 20660 20750
subst 20741 20743 20466 20754 20755
refl 20738
law 20757
subst 20740 20733 20466 20756 20758
+ 1 20735
= 20736 20760
refl 20734
law 20762
subst 20761 52 1 3870 20763
subst 20737 20738 20669 20759 20764
spec 17420 20661 17421
subst 20732 20734 20669 20765 20766
refl 20729
law 20768
subst 20731 20723 20669 20767 20769
+ 1 20726
= 20727 20771
= 20725 1
* 51 20661
+ 19301 20774
* 51 20665
+ 19301 20776
= 20777 1
+ 51 20774
+ 51 20776
= 20780 231
= 20776 1
* 51 20660
+ 55 20783
* 51 20664
+ 371 20785
= 20786 1
+ 1 20783
+ 5 20785
= 20789 8
= 20785 1
* 51 20456
+ 55 20792
* 51 535
+ 371 20794
= 20795 1
+ 1 20792
+ 5 20794
= 20798 8
spec 56 20456 2413
refl 20797
law 20801
subst 20799 20792 20456 20800 20802
+ 1 20794
= 20795 20804
refl 20793
law 20806
subst 20805 55 1 3872 20807
subst 20796 20797 20660 20803 20808
spec 10024 1 10025
spec 10023 20456 20810
subst 20791 20793 20660 20809 20811
refl 20788
law 20813
subst 20790 20783 20660 20812 20814
+ 1 20785
= 20786 20816
refl 20784
law 20818
subst 20817 55 1 3872 20819
subst 20787 20788 20661 20815 20820
spec 10023 20660 20810
subst 20782 20784 20661 20821 20822
refl 20779
law 20824
subst 20781 20774 20661 20823 20825
+ 1 20776
= 20777 20827
refl 20775
law 20829
subst 20828 19301 51 19316 20830
subst 20778 20779 20662 20826 20831
spec 19323 20661 19324
subst 20773 20775 20662 20832 20833
refl 20724
law 20835
subst 20772 20722 20662 20834 20836
subst 20728 20729 20670 20770 20837
spec 3050 1 3051
spec 3049 20662 20839
subst 20668 20724 20670 20838 20840
subst 20668 20670 20471 20721 20841
* 231 20473
* 2443 20476
= 20844 3047
= 20476 1
* 231 231
* 2443 2443
= 20848 1
+ 231 20660
spec 8441 20660 19751
* 1 231
+ 19321 20852
* 51 2443
* 5 2443
+ 20854 20855
= 20856 1
+ 231 20852
+ 2443 20855
= 20859 8440
= 20855 1
+ 52 20456
+ 4795 535
+ 1 535
= 20863 20864
refl 20862
law 20866
subst 20865 52 1 3870 20867
spec 17420 1 17421
subst 20861 20862 20660 20868 20869
refl 20858
law 20871
subst 20860 20852 20660 20870 20872
+ 1 20855
= 20856 20874
= 20854 1
+ 19301 371
= 20877 1
+ 51 55
+ 51 371
= 20880 231
refl 20879
law 20882
subst 20881 55 1 3872 20883
+ 1 371
= 20877 20885
refl 19322
law 20887
subst 20886 19301 51 19316 20888
subst 20878 20879 231 20884 20889
spec 19323 1 19324
subst 20876 19322 231 20890 20891
refl 20853
law 20893
subst 20875 19321 231 20892 20894
subst 20857 20858 20850 20873 20895
spec 3049 231 20839
subst 20849 20853 20850 20896 20897
subst 20849 20850 20662 20851 20898
* 231 193
* 2443 6
= 20901 3047
refl 20900
law 20903
subst 20902 193 231 3346 20904
* 1 6
= 20476 20906
refl 20473
law 20908
subst 20907 193 231 3346 20909
subst 20846 20900 20847 20905 20910
subst 20846 20847 20662 20899 20911
refl 20843
law 20913
subst 20845 20473 20662 20912 20914
* 1 20476
= 20477 20916
refl 20474
law 20918
subst 20917 193 231 3346 20919
subst 20659 20843 20663 20915 20920
subst 20659 20663 20471 20842 20921
refl 20475
law 20923
subst 20658 20474 20471 20922 20924
subst 20480 20640 20481 20657 20925
subst 20480 20481 20472 20639 20926
subst 20479 20475 20472 20927 20924
+ 51 231
+ 51 20660
* 20929 20930
+ 51 2443
+ 51 20664
* 20932 20933
= 20934 1
+ 1 20669
+ 51 20936
+ 20930 20937
+ 5 20671
+ 51 20939
+ 20933 20940
= 20941 1
+ 20660 20937
+ 51 20943
+ 20664 20940
+ 51 20945
= 20946 231
= 20945 1
+ 20456 20937
+ 1 20949
+ 535 20940
+ 5 20951
= 20952 8
= 20951 1
+ 20456 20936
+ 51 20955
+ 535 20939
+ 51 20957
= 20958 231
= 20957 1
spec 20693 20669 20694
subst 20960 20687 20469 20698 20961
refl 20956
law 20963
subst 20959 20955 20469 20962 20964
spec 20529 20936 20536
subst 20954 20956 20497 20965 20966
refl 20950
law 20968
subst 20953 20949 20497 20967 20969
spec 20700 20937 20701
subst 20948 20950 20498 20970 20971
subst 20948 20498 20471 20499 20972
refl 20944
law 20974
subst 20947 20943 20471 20973 20975
+ 20933 1
+ 51 20699
= 20977 20978
spec 8442 20660 8443
spec 20979 20937 20980
subst 20942 20944 20472 20976 20981
* 51 20930
* 231 20930
+ 20983 20984
* 51 20933
* 2443 20933
+ 20986 20987
= 20988 1
+ 20930 20984
+ 20933 20987
= 20991 20977
= 20987 1
+ 1 20465
+ 20930 20994
+ 5 20482
+ 20933 20996
= 20997 1
+ 20660 20994
+ 51 20999
+ 20664 20996
+ 51 21001
= 21002 231
= 21001 1
+ 20456 20994
+ 1 21005
+ 535 20996
+ 5 21007
= 21008 8
spec 20693 20465 20694
refl 21006
law 21011
subst 21009 21005 20669 21010 21012
spec 20700 20994 20701
subst 21004 21006 20936 21013 21014
refl 21000
law 21016
subst 21003 20999 20936 21015 21017
spec 20979 20994 20980
subst 20998 21000 20937 21018 21019
* 1 20930
+ 20983 21021
* 5 20933
+ 20986 21023
= 21024 1
+ 20930 21021
+ 20933 21023
= 21027 20977
= 21023 1
+ 52 20742
+ 4795 20744
= 21031 1
+ 1 20742
+ 5 20744
= 21034 8
refl 21033
law 21036
subst 21035 20742 20465 20751 21037
+ 1 20744
= 21031 21039
refl 21030
law 21041
subst 21040 52 1 3870 21042
subst 21032 21033 20994 21038 21043
spec 17420 20660 17421
subst 21029 21030 20994 21044 21045
refl 21026
law 21047
subst 21028 21021 20994 21046 21048
+ 1 21023
= 21024 21050
= 20986 1
+ 19301 20783
+ 19301 20785
= 21054 1
+ 51 20783
+ 51 20785
= 21057 231
refl 21056
law 21059
subst 21058 20783 20660 20812 21060
= 21054 20816
refl 21053
law 21063
subst 21062 19301 51 19316 21064
subst 21055 21056 20930 21061 21065
spec 19323 20660 19324
subst 21052 21053 20930 21066 21067
refl 21022
law 21069
subst 21051 20983 20930 21068 21070
subst 21025 21026 20995 21049 21071
spec 3049 20930 20839
subst 20993 21022 20995 21072 21073
subst 20993 20995 20937 21020 21074
refl 20990
law 21076
subst 20992 20984 20937 21075 21077
+ 1 20987
= 20988 21079
refl 20985
law 21081
subst 21080 20983 20930 21068 21082
subst 20989 20990 20938 21078 21083
* 20932 1
+ 55 3047
= 21085 21086
spec 3050 231 3051
spec 21087 20930 21088
subst 20935 20985 20938 21084 21089
subst 20935 20938 20472 20982 21090
* 193 1
s 21092
* 20929 21093
* 20932 20462
= 21095 21085
= 20462 1
+ 20660 51
+ 20664 51
= 21099 1
+ 51 20456
+ 1 21101
spec 4088 20456 4090
+ 20456 51
+ 1 21104
+ 535 51
+ 5 21106
= 21107 8
= 20527 20864
spec 15 20456 2413
spec 21109 51 21110
refl 21105
law 21112
subst 21108 21104 21101 21111 21113
spec 20700 51 20701
subst 21100 21105 21102 21114 21115
subst 21100 21102 20930 21103 21116
s 20660
= 1 21099
+ 20660 0
s 21120
+ 20664 0
s 21122
= 21123 193
add0 20660
law 21125
refl 21121
law 21127
subst 21124 21120 20660 21126 21128
addS 20660 0
law 21130
subst 21100 21121 21118 21129 21131
refl 21098
law 21133
subst 21119 21098 21118 21132 21134
= 20462 193
= 20461 1
* 231 1
* 2443 5
= 21139 1
+ 55 20456
+ 371 535
= 21142 20864
refl 21141
law 21144
subst 21143 55 1 3872 21145
spec 3049 1 20839
subst 21140 21141 20660 21146 21147
= 20461 64
refl 21092
law 21150
subst 21149 193 231 3346 21151
subst 21137 21138 20660 21148 21152
refl 21093
law 21154
subst 21136 21092 20660 21153 21155
subst 21097 21118 21098 21135 21156
subst 21097 21098 20930 21117 21157
refl 21094
law 21159
subst 21096 21093 20930 21158 21160
* 1 20462
= 20463 21162
s 193
= 3089 1
+ 231 51
+ 2443 51
= 21167 1
+ 51 3325
+ 51 3328
= 21170 231
refl 21169
law 21172
subst 21171 3325 231 3327 21173
spec 8441 51 19751
subst 21168 21169 20929 21174 21175
s 231
= 1 21167
+ 231 0
s 21179
+ 2443 0
s 21181
= 21182 193
add0 231
law 21184
refl 21180
law 21186
subst 21183 21179 231 21185 21187
addS 231 0
law 21189
subst 21168 21180 21177 21188 21190
refl 21166
law 21192
subst 21178 21166 21177 21191 21193
= 3089 193
refl 21164
law 21196
subst 21195 193 231 3346 21197
subst 21165 21177 21166 21194 21198
subst 21165 21166 20929 21176 21199
* 21164 21093
refl 21201
law 21202
subst 21163 21164 20929 21200 21203
subst 20464 21094 20931 21161 21204
subst 20464 20931 20472 21091 21205
subst 20464 20472 20475 20928 21206
subst 20459 193 5 20460 21207
mp 20452 20453 21208
intro 21209
mp 20449 2413 21210
intro 21211
gen 21212
mp 196 20443 21213
intro 21214
dne 21215
intro 21216
gen 21217
mp 543 20441 21218
intro 21219
imp 523 89
all 21221
= 16347 17
imp 21223 89
all 21224
imp 21225 89
imp 21226 89
imp 773 21227
imp 21228 89
imp 21229 89
all 21230
imp 21231 89
* 193 5
spec 513 21233 2413
spec 21232 17 21234
imp 781 89
all 21236
imp 21237 89
spec 21236 1 2413
imp 16354 781
* 571 1
+ 21241 5
= 21242 694
imp 21243 89
all 21244
imp 21245 89
imp 21246 89
imp 14176 21247
imp 21248 89
imp 21249 14185
all 21250
= 516 701
imp 21252 89
all 21253
imp 21254 89
imp 21255 89
imp 395 21256
imp 21257 89
= 701 397
imp 21259 89
all 21260
imp 21261 89
imp 21262 89
imp 395 21263
imp 21264 89
imp 21258 21265
all 21266
all 21267
spec 527 112 2413
spec 21268 17 21269
spec 21251 5 21270
spec 21240 1 21271
mp 523 21272 2413
mp 404 21239 21273
intro 21274
mp 21238 2413 21275
intro 21276
gen 21277
mp 21222 21235 21278
intro 21279
dne 21280
gen 21281
gen 21282
gen 21283
mp 534 21220 21284
intro 21285
mp 522 2413 16493
intro 21287
dne 21288
mp 395 2413 21289
mp 520 2413 2413
intro 21291
intro 21292
mp 522 2413 21293
intro 21294
dne 21295
spec 650 1 2413
= 1 16506
subst 21298 516 127 2413 16514
subst 12976 516 397 16515 21299
mp 398 21297 21300
intro 21301
mp 652 2413 21302
intro 21303
gen 21304
mp 519 21296 21305
intro 21306
dne 21307
mp 401 21290 21308
intro 21309
intro 21310
gen 21311
gen 21312
gen 21313
gen 21314
mp 528 21286 21315
intro 21316
= 502 168
imp 21318 89
all 21319
imp 21320 89
imp 21321 89
imp 500 21322
imp 21323 89
imp 21324 89
all 21325
imp 21326 89
imp 512 21327
all 21328
= 7 168
imp 21330 89
all 21331
imp 21332 89
+ 1060 5
= 21334 0
imp 21335 89
all 21336
imp 21337 89
imp 21338 89
imp 21333 21339
imp 21340 89
imp 21341 89
all 21342
imp 21343 89
ind 512
+ 58 0
= 21346 0
imp 21347 89
all 21348
imp 21349 89
imp 21350 89
imp 363 21351
imp 21352 89
spec 21342 0 2413
mp 363 2413 19701
* 193 0
+ 21356 0
= 21357 0
spec 21348 0 2413
* 6 0
+ 21360 0
= 21361 1
mul0 193
law 21363
add0 21356
law 21365
subst 21362 21356 0 21364 21366
mp 21358 21359 21367
intro 21368
mp 21350 21355 21369
intro 21370
mp 21353 21354 21371
intro 21372
mp 21344 21345 21373
+ 256 5
= 21375 268
imp 21376 89
all 21377
imp 21378 89
imp 21379 89
imp 5725 21380
imp 21381 89
imp 21382 89
all 21383
imp 21384 89
mp 506 2413 2413
intro 21386
intro 21387
mp 508 2413 21388
intro 21389
dne 21390
+ 7557 5
= 21392 245
imp 21393 89
all 21394
imp 21395 89
imp 21396 89
imp 18912 21397
imp 21398 89
imp 21399 89
all 21400
imp 21401 89
= 6 268
imp 21403 89
= 3256 245
imp 21405 89
all 21406
imp 21407 89
+ 256 168
= 21409 268
imp 21410 89
all 21411
imp 21412 89
imp 21413 89
imp 21408 21414
imp 21415 89
spec 21400 6 2413
imp 19730 89
= 3496 5
imp 21419 89
all 21420
imp 21421 89
imp 21418 21422
imp 5905 21423
spec 210 6 2413
spec 21424 268 21425
mp 15696 21426 2413
mp 21404 21427 2413
mp 21408 2413 21428
+ 501 6
= 21430 168
spec 21411 1 2413
+ 253 168
= 21433 1
s 502
s 16536
= 21436 193
refl 21435
law 21438
subst 21437 502 17 2413 21439
addS 501 5
law 21441
subst 21434 21435 168 21440 21442
mp 21431 21432 21443
intro 21444
mp 21413 21429 21445
intro 21446
mp 21416 21417 21447
intro 21448
mp 21402 2413 21449
intro 21450
+ 256 0
= 21452 268
imp 21453 89
all 21454
imp 21455 89
imp 21456 89
imp 13433 21457
imp 21458 89
spec 21400 0 2413
spec 363 112 2413
mp 13433 2413 21461
* 268 193
+ 21463 0
= 21464 168
spec 21454 193 2413
* 245 6
+ 21467 0
= 21468 1
+ 501 268
+ 253 245
= 21471 1
+ 64 1
+ 64 168
= 21473 21474
= 1 245
= 1 168
refl 6
law 21478
subst 21477 6 268 2413 21479
refl 268
law 21481
subst 21476 268 6 21480 21482
+ 58 6
refl 21484
law 21485
subst 21475 6 268 21483 21486
subst 21472 21430 168 21443 21487
mulS 268 1
law 21489
add0 21463
law 21491
subst 21469 21463 21470 21490 21492
subst 21469 21470 168 21488 21493
mp 21465 21466 21494
intro 21495
mp 21456 21462 21496
intro 21497
mp 21459 21460 21498
intro 21499
mp 21402 2413 21500
intro 21501
mp 21404 21451 21502
intro 21503
dne 21504
mp 21402 2413 21505
intro 21506
gen 21507
mp 505 21391 21508
intro 21509
dne 21510
intro 21511
mp 508 2413 16683
intro 21513
dne 21514
mp 500 21512 21515
mp 21385 2413 21516
intro 21517
gen 21518
mp 511 2413 21519
intro 21520
dne 21521
intro 21522
gen 21523
mp 21329 21374 21524
gen 21525
mp 514 21317 21526
intro 21527
= 8 268
imp 21529 89
all 21530
imp 21531 89
imp 21532 482
imp 235 21533
all 21534
imp 21535 486
imp 21536 89
imp 21537 89
imp 235 21538
imp 21539 89
imp 21540 89
all 21541
imp 21542 89
imp 494 21543
all 21544
imp 3227 482
imp 235 21546
all 21547
imp 21548 200
imp 21549 89
imp 21550 89
imp 235 21551
imp 21552 89
imp 21553 89
all 21554
imp 21555 89
ind 494
= 59 168
imp 21558 89
all 21559
imp 21560 89
imp 3227 21561
imp 235 21562
all 21563
imp 102 89
imp 21564 21565
imp 21566 89
imp 21567 89
imp 363 21568
imp 21569 89
spec 21554 193 2413
spec 181 0 2413
imp 108 235
imp 443 21573
all 21574
spec 125 51 2413
spec 21575 1 21576
spec 21574 0 21577
mp 235 21578 2413
mp 3227 21579 2413
mp 3173 21572 21580
intro 21581
dne 21582
intro 21583
intro 21584
gen 21585
mp 21564 2413 21586
mp 102 21587 16329
intro 21588
mp 21567 21355 21589
intro 21590
mp 21570 21571 21591
intro 21592
mp 21556 21557 21593
= 8 245
imp 21595 89
all 21596
imp 21597 89
imp 21598 482
imp 235 21599
all 21600
imp 792 89
imp 21601 21602
imp 21603 89
imp 21604 89
imp 235 21605
imp 21606 89
imp 21607 89
all 21608
imp 21609 89
* 5 168
= 231 21611
imp 21612 89
all 21613
imp 21614 89
= 59 3888
imp 21616 89
all 21617
imp 21618 89
imp 21532 21619
imp 235 21620
all 21621
= 113 21611
imp 21623 89
all 21624
imp 21625 89
imp 21626 89
imp 21622 21627
imp 21628 89
imp 21629 89
imp 21615 21630
imp 21631 89
spec 21608 20906 2413
spec 450 1 2413
spec 449 6 21634
mp 235 21635 2413
spec 363 5 2413
mp 3265 21636 21637
mp 21615 2413 21638
imp 21477 89
= 70 112
imp 21641 89
all 21642
imp 21643 89
= 70 148
imp 21645 89
all 21646
imp 21647 89
imp 21644 21648
spec 463 1 2413
spec 462 5 21650
spec 21649 168 21651
imp 558 606
imp 235 21653
spec 21654 1 2413
mp 235 21655 2413
spec 465 17 19031
spec 209 168 19029
mp 21532 21658 2413
mp 21640 21659 2413
mp 500 21657 21660
mp 478 21656 21661
mp 482 21652 21662
mp 21619 2413 21663
intro 21664
= 64 21611
spec 21617 5 2413
= 3949 3888
subst 5682 1 168 2413 5735
= 501 12619
spec 66 168 2413
spec 21670 5 21671
subst 21668 168 1 21669 21672
mp 21666 21667 21673
intro 21674
mp 21619 2413 21675
intro 21676
mp 21640 21665 21677
intro 21678
dne 21679
intro 21680
intro 21681
gen 21682
mp 21622 2413 21683
= 8 21611
imp 21685 89
all 21686
imp 21687 89
spec 15489 1 15490
spec 16859 20906 21689
mp 121 21690 2413
spec 473 1 2413
spec 472 6 21692
mp 3265 21693 21637
mp 21688 21691 21694
mp 21626 21684 21695
intro 21696
mp 21629 21639 21697
intro 21698
mp 21632 21633 21699
intro 21700
intro 21701
mp 121 2413 2413
intro 21703
intro 21704
mp 487 2413 21705
intro 21706
dne 21707
mp 121 21702 21708
intro 21709
mp 485 2413 2413
intro 21711
intro 21712
mp 487 2413 21713
intro 21714
dne 21715
mp 485 21710 21716
intro 21717
mp 488 2413 2413
intro 21719
intro 21720
mp 490 2413 21721
intro 21722
dne 21723
mp 488 21718 21724
intro 21725
mp 490 2413 15657
intro 21727
dne 21728
mp 235 21726 21729
intro 21730
mp 491 21731 2413
mp 21610 2413 21732
intro 21733
gen 21734
mp 493 2413 21735
intro 21736
dne 21737
intro 21738
gen 21739
mp 21545 21594 21740
gen 21741
mp 496 21528 21742
intro 21743
+ 2972 1
= 21745 69
imp 21746 89
all 21747
imp 21748 89
= 25 2972
imp 21750 89
all 21751
imp 21752 89
= 113 2974
imp 21754 89
all 21755
imp 21756 89
+ 2974 1
= 21758 5
imp 21759 89
all 21760
imp 21761 89
imp 21762 121
imp 21757 21763
spec 16860 4795 16861
spec 21764 59 21765
= 5 4795
imp 291 121
spec 110 5 2413
spec 21768 4795 21769
= 1 2972
refl 4795
law 21772
subst 21771 4795 5 4800 21773
mp 21767 21770 21774
mp 21753 21766 21775
= 21758 148
imp 21777 89
all 21778
imp 21779 89
imp 235 21780
imp 5428 21781
= 147 284
imp 21783 89
all 21784
imp 21785 89
imp 108 21786
imp 5484 21787
all 21788
= 2150 112
imp 21790 89
all 21791
imp 21792 89
+ 6307 1
= 21794 148
imp 21795 89
all 21796
imp 21797 89
imp 108 21798
imp 21793 21799
all 21800
all 21801
spec 157 5 2413
spec 21802 5 21803
spec 21789 51 21804
spec 21782 1 21805
mp 5935 21806 15690
mp 235 21807 2413
mp 21749 21776 21808
intro 21809
gen 21810
gen 21811
mp 474 21744 21812
intro 21813
+ 12672 1
= 21815 3328
imp 21816 89
all 21817
imp 21818 89
= 8866 18
imp 21820 89
all 21821
imp 21822 89
imp 21823 16857
all 21824
spec 166 5 2413
spec 21825 1 21826
spec 164 51 21827
= 169 3328
imp 21829 89
all 21830
imp 21831 89
= 21815 168
imp 21833 89
all 21834
imp 21835 89
+ 3976 1
= 21837 268
imp 21838 89
all 21839
imp 21840 89
= 21837 5
imp 21842 89
all 21843
imp 21844 89
imp 5905 21845
imp 21841 21846
+ 3981 1
= 21848 17
imp 21849 89
all 21850
imp 21851 89
= 21848 5
imp 21853 89
all 21854
imp 21855 89
imp 108 21856
imp 21852 21857
all 21858
spec 125 3328 2413
spec 21859 6 21860
spec 21847 3325 21861
= 3328 6
imp 19733 21845
spec 110 3328 2413
spec 21864 6 21865
subst 21477 6 2443 19744 21479
subst 19733 2443 6 21867 19731
mp 21863 21866 21868
mp 21836 21862 21869
= 7 3328
imp 21871 89
all 21872
imp 21873 89
= 269 168
imp 21875 89
all 21876
imp 21877 89
imp 186 5905
imp 21878 21879
spec 5914 193 5915
spec 21880 3325 21881
mp 173 21882 2413
= 193 3325
imp 3324 186
spec 110 193 2413
spec 21885 3325 21886
subst 3329 3325 231 3327 3344
subst 3324 231 3325 21888 3346
mp 21884 21887 21889
mp 21874 21883 21890
mp 21832 21870 21891
mp 21819 21828 21892
intro 21893
gen 21894
gen 21895
mp 467 21814 21896
intro 21897
= 2638 314
imp 21899 89
all 21900
imp 21901 89
* 112 64
= 21903 69
spec 21900 64 2413
* 127 6303
= 21906 1
* 452 5
* 284 17
= 21909 3949
refl 21908
law 21911
subst 21910 452 17 2413 21912
= 1 21909
spec 9859 1 9860
spec 11443 5 21915
subst 21914 21908 21903 21916 21912
subst 21907 21908 69 21913 21917
mp 21904 21905 21918
intro 21919
mp 21902 2413 21920
intro 21921
gen 21922
mp 455 2413 21923
intro 21924
dne 21925
intro 21926
gen 21927
gen 21928
gen 21929
mp 464 21898 21930
intro 21931
+ 19301 1
= 21933 69
imp 21934 89
all 21935
imp 21936 89
= 231 19301
imp 21938 89
all 21939
imp 21940 89
= 21933 5
imp 21942 89
all 21943
imp 21944 89
imp 21945 235
imp 21941 21946
spec 21575 19301 21576
spec 21947 59 21948
= 51 19301
= 51 1
imp 21951 235
spec 110 51 2413
spec 21952 19301 21953
= 1 19301
refl 19301
law 21956
subst 21955 19301 51 19316 21957
mp 21950 21954 21958
mp 21941 21949 21959
= 21933 148
imp 21961 89
all 21962
imp 21963 89
imp 235 21964
imp 309 21965
= 16917 284
imp 21967 89
all 21968
imp 21969 89
imp 108 21970
imp 554 21971
all 21972
spec 16932 5 16933
spec 21973 51 21974
spec 21966 1 21975
mp 443 21976 2413
mp 235 21977 2413
mp 21937 21960 21978
intro 21979
intro 21980
gen 21981
gen 21982
mp 451 21932 21983
intro 21984
= 51 378
imp 21986 89
all 21987
imp 21988 89
imp 21989 89
imp 376 21990
imp 21991 89
= 51 397
imp 21993 89
all 21994
imp 21995 89
imp 21996 89
imp 395 21997
imp 21998 89
= 51 416
imp 22000 89
all 22001
imp 22002 89
imp 22003 89
imp 414 22004
imp 22005 89
imp 21999 22006
imp 389 22007
all 22008
all 22009
imp 21992 89
imp 22010 22011
imp 22012 89
imp 22013 89
imp 21992 22014
imp 22015 89
imp 22016 89
all 22017
imp 22018 89
spec 437 51 2413
s 19301
= 370 22021
imp 22022 89
all 22023
imp 22024 89
* 1 22021
+ 22026 51
= 51 22027
imp 22028 89
all 22029
imp 22030 89
imp 22031 89
imp 22025 22032
imp 22033 89
* 168 51
s 22035
= 7 22036
imp 22037 89
all 22038
imp 22039 89
* 1 22036
+ 22041 5
= 51 22042
imp 22043 89
all 22044
imp 22045 89
imp 22046 89
imp 22040 22047
imp 22048 89
* 408 51
s 22050
= 407 22051
imp 22052 89
all 22053
imp 22054 89
* 1 22051
+ 22056 405
= 51 22057
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
imp 22055 22062
imp 22063 89
imp 22049 22064
imp 389 22065
all 22066
all 22067
imp 22034 89
imp 22068 22069
imp 22070 89
imp 22071 89
imp 22034 22072
imp 22073 89
spec 22017 51 2413
+ 369 0
= 22076 22021
spec 22023 0 2413
= 22076 1
= 1 22021
= 22021 1
= 22021 193
refl 22021
law 22083
subst 22082 19301 51 19316 22084
subst 22081 369 2968 3017 22085
subst 22080 22021 2968 22086 22084
+ 2968 0
add0 2968
law 22089
= 22076 3068
refl 22076
law 22092
subst 22091 369 2968 3017 22093
subst 22079 22088 2968 22090 22094
subst 22079 2968 22021 22087 22095
mp 22077 22078 22096
intro 22097
mp 22025 2413 22098
* 0 22021
+ 22100 51
= 51 22101
spec 22029 0 2413
= 1 22101
= 22101 1
+ 0 51
spec 3 51 2413
= 22101 3325
= 22100 1
* 0 2968
spec 49 2968 2413
= 22100 48
refl 22100
law 22113
subst 22112 22021 2968 22086 22114
subst 22109 22110 0 22111 22115
refl 22101
law 22117
subst 22108 22100 0 22116 22118
subst 22105 22106 51 22107 22119
subst 22104 22101 51 22120 22118
mp 22102 22103 22121
intro 22122
mp 22031 22099 22123
intro 22124
mp 22034 2413 22125
mp 22068 2413 15739
mp 22034 22127 22125
intro 22128
mp 22071 22126 22129
intro 22130
mp 22074 22075 22131
intro 22132
mp 22019 22020 22133
intro 22134
mp 439 21985 22135
intro 22136
imp 204 89
spec 243 1 2413
spec 242 5 22139
mp 22138 22140 2413
mp 186 2413 22141
intro 22142
dne 22143
intro 22144
gen 22145
gen 22146
mp 368 22137 22147
intro 22148
imp 97 363
spec 175 0 2413
spec 22150 1 22151
mp 97 22152 18815
gen 22153
mp 364 22149 22154
intro 22155
= 0 17
spec 6216 17 6217
imp 186 235
imp 3265 22159
spec 21575 193 21576
spec 22160 17 22161
mp 363 22162 22153
mp 349 2413 2413
intro 22164
intro 22165
mp 353 2413 22166
intro 22167
dne 22168
mp 349 22163 22169
mp 309 22158 22170
subst 4871 17 0 2413 4939
mp 22157 22171 22172
intro 22173
dne 22174
intro 22175
mp 305 2413 22176
spec 320 1 2413
mp 354 22178 2413
intro 22179
intro 22180
mp 323 22177 22181
intro 22182
intro 22183
gen 22184
gen 22185
gen 22186
gen 22187
mp 359 22156 22188
intro 22189
imp 303 89
mp 323 2413 2413
intro 22192
intro 22193
mp 325 2413 22194
intro 22195
dne 22196
imp 22157 89
imp 6215 235
imp 97 22199
spec 210 0 2413
spec 22200 17 22201
spec 97 17 2413
mp 3442 22202 22203
subst 191 0 17 2413 5894
mp 303 2413 22205
intro 22206
mp 22198 22204 22207
mp 309 22197 22208
= 147 247
imp 22210 89
imp 283 22211
imp 22212 89
imp 22213 89
all 22214
imp 2327 304
imp 22215 89
imp 554 22217
imp 22218 89
imp 22216 22219
mp 22218 2413 2413
intro 22221
intro 22222
mp 22220 2413 22223
intro 22224
dne 22225
= 0 112
imp 22227 89
spec 22200 112 22201
spec 97 112 2413
mp 3639 22229 22230
subst 191 0 112 2413 5894
mp 2327 2413 22232
intro 22233
mp 22228 22231 22234
mp 554 22226 22235
imp 5010 187
+ 274 5
= 22238 247
imp 22239 89
imp 693 22240
imp 22241 89
= 269 694
imp 22243 89
all 22244
imp 22245 89
+ 10474 17
= 22247 694
imp 22248 89
imp 22246 22249
imp 22250 89
+ 2331 1
= 22252 694
imp 22253 89
imp 17127 22254
imp 22255 89
imp 6202 292
imp 22257 89
imp 22256 22258
imp 22251 22259
= 246 701
imp 22261 89
all 22262
imp 22263 89
+ 10266 112
= 22265 701
imp 22266 89
imp 22264 22267
imp 22268 89
= 7 701
imp 22270 89
all 22271
imp 22272 89
+ 7382 1
= 22274 701
imp 22275 89
imp 22273 22276
imp 22277 89
imp 13021 5014
imp 22279 89
imp 22278 22280
imp 22269 22281
all 22282
+ 10268 17
= 22284 846
imp 22285 89
imp 4699 22286
imp 22287 89
= 7 846
imp 22289 89
all 22290
imp 22291 89
+ 6345 1
= 22293 846
imp 22294 89
imp 22292 22295
imp 22296 89
= 694 5
imp 22298 292
imp 22299 89
imp 22297 22300
imp 22288 22301
all 22302
all 22303
+ 11489 17
= 22305 879
imp 22306 89
imp 14445 22307
imp 22308 89
= 7 879
imp 22310 89
all 22311
imp 22312 89
+ 7395 1
= 22314 879
imp 22315 89
imp 22313 22316
imp 22317 89
imp 22318 294
imp 22309 22319
all 22320
all 22321
all 22322
= 275 1117
imp 22324 89
imp 273 22325
imp 22326 89
= 285 1117
imp 22328 89
imp 283 22329
imp 22330 89
imp 22331 294
imp 22327 22332
all 22333
all 22334
all 22335
all 22336
spec 301 247 2413
spec 22337 127 22338
spec 22323 112 22339
spec 22304 5 22340
spec 22283 17 22341
spec 22260 1 22342
mp 22242 22343 2413
mp 22213 22344 2413
mp 5010 2413 2413
intro 22346
intro 22347
mp 22237 22345 22348
intro 22349
dne 22350
intro 22351
mp 22210 2413 2413
intro 22353
intro 22354
mp 22212 2413 22355
intro 22356
dne 22357
mp 22210 22352 22358
intro 22359
mp 283 2413 2413
intro 22361
intro 22362
mp 22212 2413 22363
intro 22364
dne 22365
mp 283 22360 22366
intro 22367
mp 22213 22368 2413
mp 5010 2413 22369
intro 22370
gen 22371
mp 22215 22236 22372
intro 22373
dne 22374
intro 22375
mp 316 2413 2413
intro 22377
intro 22378
mp 318 2413 22379
intro 22380
dne 22381
mp 316 22376 22382
intro 22383
mp 313 2413 2413
intro 22385
intro 22386
mp 318 2413 22387
intro 22388
dne 22389
mp 313 22384 22390
intro 22391
mp 319 22392 2413
mp 37 2413 22393
intro 22394
gen 22395
mp 321 22209 22396
intro 22397
dne 22398
mp 104 2413 22399
intro 22400
mp 327 2413 2413
intro 22402
intro 22403
mp 338 2413 22404
intro 22405
dne 22406
mp 303 22407 2413
subst 5682 1 0 22408 5735
mp 305 2413 2413
intro 22410
intro 22411
mp 325 2413 22412
intro 22413
dne 22414
mp 303 22415 2413
subst 291 0 1 22409 22416
mp 104 2413 22417
intro 22418
mp 22191 22401 22419
intro 22420
dne 22421
intro 22422
intro 22423
gen 22424
gen 22425
gen 22426
gen 22427
mp 345 22190 22428
intro 22429
= 247 193
imp 22431 89
all 22432
spec 236 127 2413
imp 5018 235
imp 13433 22435
spec 21575 168 21576
spec 22436 127 22437
spec 22150 17 22151
mp 3442 22439 22203
mp 3505 22438 22440
mp 273 2413 2413
intro 22442
intro 22443
mp 278 2413 22444
intro 22445
dne 22446
mp 273 22441 22447
mp 2568 22434 22448
= 127 17
imp 290 89
imp 22450 22451
imp 22452 89
= 246 6
imp 22454 89
all 22455
imp 22456 89
* 193 127
+ 22458 112
= 22459 694
imp 22460 89
imp 22457 22461
imp 22462 89
* 193 17
+ 22464 5
= 22465 694
imp 22466 89
imp 173 22467
imp 22468 89
imp 3934 12976
imp 15255 22470
spec 214 127 2413
spec 22471 17 22472
+ 18795 17
= 22474 701
+ 58 127
= 22476 701
imp 22477 558
imp 22475 22478
imp 21878 22479
+ 405 112
= 22481 846
+ 1060 247
= 22483 846
imp 22484 204
imp 22482 22485
imp 2034 22486
all 22487
+ 1590 127
= 22489 879
= 744 879
imp 22491 204
imp 22490 22492
imp 1709 22493
all 22494
all 22495
= 254 1260
= 257 1260
imp 22498 204
imp 22497 22499
imp 252 22500
all 22501
all 22502
all 22503
all 22504
spec 266 694 2413
spec 22505 1 22506
spec 16609 5 22507
spec 22496 112 22508
spec 22488 17 22509
spec 22480 127 22510
mp 173 22511 2413
mp 22466 22512 2413
mp 22460 22513 2413
mp 21793 22473 22514
= 1127 168
imp 22516 89
all 22517
imp 22518 89
+ 16741 127
= 22520 701
+ 58 17
= 22522 701
imp 22523 3934
imp 22521 22524
imp 22519 22525
= 2643 268
imp 22527 89
all 22528
imp 22529 89
+ 405 247
= 22531 846
+ 1060 112
= 22533 846
imp 22534 204
imp 22532 22535
imp 22530 22536
all 22537
= 1104 245
imp 22539 89
all 22540
imp 22541 89
+ 1590 694
= 22543 879
imp 22544 22492
imp 22542 22545
all 22546
all 22547
spec 16609 112 22507
spec 22548 5 22549
spec 22538 127 22550
spec 22526 17 22551
mp 22457 22552 2413
mp 22460 22553 2413
mp 22466 22554 2413
mp 16851 22515 22555
mp 22450 2413 22556
+ 22458 5
= 22459 22558
= 3977 42
imp 22560 22450
spec 13023 5 13024
spec 22561 22458 22562
= 22520 1
= 22474 22522
subst 3917 127 17 22556 3944
refl 22465
law 22567
subst 22565 17 127 22566 22568
= 1 22474
subst 22570 22465 694 2413 22568
subst 12823 22465 22558 22569 22571
subst 22564 694 22558 22572 2413
mp 22559 22563 22573
mp 290 22557 22574
intro 22575
intro 22576
mp 22466 2413 2413
intro 22578
intro 22579
mp 22468 2413 22580
intro 22581
dne 22582
mp 22466 22577 22583
intro 22584
mp 173 2413 2413
intro 22586
intro 22587
mp 22468 2413 22588
intro 22589
dne 22590
mp 173 22585 22591
intro 22592
+ 3055 17
= 22594 701
imp 22595 89
imp 5905 22596
imp 22597 89
subst 22598 247 193 2413 2413
mp 22469 22593 22599
intro 22600
mp 22460 2413 2413
intro 22602
intro 22603
mp 22462 2413 22604
intro 22605
dne 22606
mp 22460 22601 22607
intro 22608
mp 22457 2413 2413
intro 22610
intro 22611
mp 22462 2413 22612
intro 22613
dne 22614
mp 22457 22609 22615
intro 22616
+ 9900 127
= 22618 701
imp 22619 89
imp 5026 22620
imp 22621 89
subst 22622 247 193 2413 2413
mp 22463 22617 22623
mp 22453 2413 22624
intro 22625
gen 22626
mp 22433 22449 22627
intro 22628
dne 22629
intro 22630
intro 22631
gen 22632
gen 22633
gen 22634
gen 22635
gen 22636
gen 22637
mp 302 22430 22638
intro 22639
s 16542
+ 22641 1
= 22642 16542
imp 22643 89
all 22644
imp 22645 89
spec 181 254 2413
+ 16559 1
= 22648 16542
imp 22649 89
all 22650
imp 22651 89
= 22642 16559
imp 22653 89
all 22654
imp 22655 89
+ 8718 247
s 22657
+ 22658 1
+ 8714 127
= 22659 22660
imp 22661 89
all 22662
imp 22663 89
+ 22660 1
= 22665 5
imp 22666 89
all 22667
imp 22668 89
= 22659 5
imp 22670 89
all 22671
imp 22672 89
imp 22669 22673
imp 22664 22674
* 1103 127
+ 22676 694
s 22677
+ 22678 1
= 22679 17
imp 22680 89
all 22681
imp 22682 89
= 22679 5
imp 22684 89
all 22685
imp 22686 89
imp 108 22687
imp 22683 22688
all 22689
s 254
spec 125 22691 2413
spec 22690 257 22692
spec 22675 254 22693
+ 8715 248
+ 22695 1
= 22696 16559
imp 22697 89
all 22698
imp 22699 89
= 22642 22695
imp 22701 89
all 22702
imp 22703 89
+ 8718 929
= 22659 22705
imp 22706 89
all 22707
imp 22708 89
+ 22705 1
= 22710 5
imp 22711 89
all 22712
imp 22713 89
imp 22714 22673
imp 22709 22715
spec 22690 21471 22692
spec 22716 257 22717
+ 8715 245
+ 22719 1
= 22720 22695
imp 22721 89
all 22722
imp 22723 89
= 22642 22719
imp 22725 89
all 22726
imp 22727 89
+ 8718 248
= 22659 22729
imp 22730 89
all 22731
imp 22732 89
+ 22729 1
= 22734 5
imp 22735 89
all 22736
imp 22737 89
imp 22738 22673
imp 22733 22739
+ 253 268
spec 22690 22741 22692
spec 22740 21471 22742
= 22691 22741
= 22641 1
imp 22745 22673
spec 110 22691 2413
spec 22746 22741 22747
= 1 22719
addS 253 112
law 22750
refl 22741
law 22752
subst 22749 22741 22691 22751 22753
mp 22744 22748 22754
mp 22728 22743 22755
+ 8715 1
= 22757 8715
imp 22758 89
all 22759
imp 22760 89
+ 8718 1
= 22762 8718
imp 22763 89
all 22764
imp 22765 89
+ 8718 5
= 22734 22767
imp 22768 89
all 22769
imp 22770 89
imp 5026 22771
imp 22766 22772
+ 22676 1
= 22774 22676
imp 22775 89
all 22776
imp 22777 89
+ 22676 17
+ 22779 1
+ 22676 5
= 22780 22781
imp 22782 89
all 22783
imp 22784 89
imp 108 22785
imp 22778 22786
all 22787
+ 14834 1
= 22789 112
imp 22790 89
all 22791
imp 22792 89
+ 14834 17
+ 22794 1
= 22795 135
imp 22796 89
all 22797
imp 22798 89
imp 108 22799
imp 22793 22800
all 22801
all 22802
spec 144 253 2413
spec 22803 253 22804
spec 22788 268 22805
spec 22773 245 22806
spec 92 253 2413
mp 22761 22807 22808
mp 252 22809 2413
mp 22724 22756 22810
mp 22704 22718 22811
+ 1033 1
= 22813 16559
imp 22814 89
all 22815
imp 22816 89
= 22696 1033
imp 22818 89
all 22819
imp 22820 89
= 22710 8714
imp 22822 89
all 22823
imp 22824 89
+ 8714 1
= 22826 5
imp 22827 89
all 22828
imp 22829 89
imp 22830 22714
imp 22825 22831
+ 22676 1103
+ 22833 1
= 22834 17
imp 22835 89
all 22836
imp 22837 89
= 22834 5
imp 22839 89
all 22840
imp 22841 89
imp 108 22842
imp 22838 22843
all 22844
spec 125 21471 2413
spec 22845 256 22846
spec 22832 257 22847
* 248 168
+ 22849 1
= 22850 1033
imp 22851 89
all 22852
imp 22853 89
= 22696 22849
imp 22855 89
all 22856
imp 22857 89
* 929 268
= 22710 22859
imp 22860 89
all 22861
imp 22862 89
+ 22859 1
= 22864 5
imp 22865 89
all 22866
imp 22867 89
imp 22868 22714
imp 22863 22869
spec 22845 21467 22846
spec 22870 256 22871
= 21471 21467
= 22695 1
imp 22874 22714
spec 110 21471 2413
spec 22875 21467 22876
= 1 22849
mulS 245 5
law 22879
refl 21467
law 22881
subst 22878 21467 21471 22880 22882
mp 22873 22877 22883
mp 22858 22872 22884
= 22864 1201
imp 22886 89
all 22887
imp 22888 89
imp 5905 22889
imp 13830 22890
= 1104 1103
imp 22892 89
all 22893
imp 22894 89
+ 7560 1
= 22896 1889
imp 22897 89
all 22898
imp 22899 89
imp 108 22900
imp 22895 22901
all 22902
* 1303 17
+ 22904 1
= 22905 148
imp 22906 89
all 22907
imp 22908 89
imp 108 22909
imp 4460 22910
all 22911
all 22912
spec 157 245 2413
spec 22913 245 22914
spec 22903 6 22915
spec 22891 1 22916
mp 13826 22917 13864
mp 186 22918 2413
mp 22854 22885 22919
mp 22821 22848 22920
= 257 257
spec 22815 17 2413
mp 22922 22923 16655
intro 22924
mp 22817 22921 22925
mp 22700 22812 22926
mp 22656 22694 22927
= 257 254
= 16559 1
imp 22930 22669
spec 110 257 2413
spec 22931 254 22932
= 1 16542
refl 254
law 22935
subst 22934 254 247 2413 22936
subst 22930 247 254 22937 2413
mp 22929 22933 22938
mp 22652 22928 22939
mp 22646 22647 22940
intro 22941
mp 186 22942 22141
intro 22943
dne 22944
intro 22945
intro 22946
intro 22947
gen 22948
gen 22949
gen 22950
gen 22951
gen 22952
gen 22953
mp 267 22640 22954
intro 22955
imp 5682 89
spec 209 5 19029
imp 486 478
spec 206 5 2413
spec 22959 1 22960
mp 200 22961 2413
mp 204 22958 22962
spec 21768 1 21769
subst 5682 1 5 2413 5735
mp 104 22964 22965
mp 108 2413 22966
intro 22967
mp 22957 22963 22968
intro 22969
gen 22970
gen 22971
mp 244 22956 22972
intro 22973
spec 198 1 2413
spec 6216 1 6217
mp 235 22976 2413
subst 5682 1 0 2413 5735
mp 6214 22977 22978
intro 22979
mp 192 22975 22980
intro 22981
gen 22982
mp 237 22974 22983
intro 22984
imp 117 89
= 221 220
* 112 193
= 220 22988
imp 22989 5012
imp 1391 22990
= 22988 221
imp 22992 290
imp 16857 22993
all 22994
spec 226 5 2413
spec 22995 17 22996
spec 22991 1 22997
imp 21602 558
spec 206 17 2413
spec 22999 5 23000
mp 22986 23001 2413
mp 569 22998 23002
* 112 6
= 1 23004
refl 220
law 23006
subst 23005 220 221 2413 23007
mp 22987 23003 23008
subst 4943 5 17 23009 4974
mp 37 2413 23010
intro 23011
= 22988 220
imp 23013 5010
imp 132 23014
* 127 193
= 23016 221
= 127 5
imp 23017 23018
imp 15486 23019
all 23020
spec 226 17 2413
spec 23021 5 23022
spec 23015 1 23023
mp 117 23024 2413
mp 222 23025 2413
mp 37 2413 23026
intro 23027
mp 22986 23012 23028
intro 23029
dne 23030
intro 23031
gen 23032
gen 23033
gen 23034
mp 230 22985 23035
intro 23036
= 20906 0
= 127 128
= 1 3986
refl 3984
law 23041
subst 23040 3984 112 3990 23042
subst 23039 0 1 22978 23043
subst 6294 113 17 2413 23044
intro 23045
= 21473 0
= 10122 0
imp 23048 191
spec 218 64 2413
spec 23049 1 23050
+ 6303 5
= 23052 1
= 1 21611
mulS 1 5
law 23055
refl 20906
law 23057
subst 23054 20906 21473 23056 23058
subst 23053 20906 0 2413 23059
mp 23047 23051 23060
mp 191 23046 23061
intro 23062
+ 23004 20906
+ 23004 0
= 23064 23065
+ 1 21611
= 23067 3068
= 21611 0
imp 23068 23069
+ 1 3888
= 23071 13
= 3888 5
imp 23072 23073
all 23074
spec 46 20906 2413
spec 23075 0 23076
spec 23070 23004 23077
* 127 168
+ 23079 21611
= 23080 1
* 113 6
* 3918 168
= 23083 1
* 17 6
* 112 168
= 23086 1
+ 23079 0
= 1 23088
add0 23004
law 23090
refl 23065
law 23092
subst 23089 23065 23004 23091 23093
= 1 23079
refl 23004
law 23096
subst 23095 23004 23085 2413 23097
subst 23087 23004 23065 23094 23098
= 23083 1591
refl 23082
law 23101
subst 23100 113 17 2413 23102
subst 23084 23085 23065 23099 23103
+ 3956 112
+ 64 23105
+ 1 23106
= 1 23083
* 4018 2443
* 4021 12667
= 23110 1
+ 1 64
+ 23112 23105
+ 19964 1
+ 5 10122
= 23114 23115
spec 22 64 4100
spec 23116 23105 23117
* 1 2443
* 112 2443
+ 23119 23120
* 5 12667
* 127 12667
+ 23122 23123
= 23124 1
+ 23112 23120
+ 19964 23123
= 23127 23114
= 23123 1
+ 112 3956
spec 3978 3956 3979
+ 2974 148
* 127 51
+ 23133 146
= 23134 1
+ 112 148
+ 127 146
= 23137 128
refl 23136
law 23139
subst 23138 148 3956 18583 23140
= 23134 20250
spec 53 112 2413
refl 23132
law 23144
subst 23142 2974 112 23143 23145
subst 23135 23136 23130 23141 23146
* 127 231
+ 23133 2638
= 23148 23149
spec 20041 51 20042
spec 23150 5 23151
subst 23129 23132 23130 23147 23152
subst 23129 23130 23105 23131 23153
refl 23126
law 23155
subst 23128 23120 23105 23154 23156
+ 1 23123
= 23124 23158
= 23122 1
+ 52 64
+ 4795 6303
+ 1 6303
= 23162 23163
refl 23161
law 23165
subst 23164 52 1 3870 23166
spec 17420 5 17421
subst 23160 23161 23112 23167 23168
refl 23121
law 23170
subst 23159 23119 23112 23169 23171
subst 23125 23126 23113 23157 23172
spec 4058 2443 4060
subst 23111 23121 23113 23173 23174
subst 23111 23113 23107 23118 23175
* 4018 6
* 4021 168
= 23178 4056
refl 23177
law 23180
subst 23179 6 2443 19744 23181
subst 23100 113 4018 4124 23102
subst 23084 23177 23109 23182 23183
subst 23084 23109 23107 23176 23184
subst 23108 23082 23107 23185 23102
+ 23105 23112
+ 4769 127
+ 23188 19964
= 23189 1
+ 64 112
+ 1 23191
+ 3956 23192
+ 6303 127
+ 5 23194
+ 4769 23195
= 23196 1
+ 3956 23191
+ 1 23198
+ 4769 23194
+ 5 23200
= 23201 8
+ 4769 10122
+ 6303 4772
= 23203 23204
spec 20146 64 20147
spec 23205 112 23206
refl 23199
law 23208
subst 23202 23198 23106 23207 23209
spec 20146 1 20147
spec 19183 23191 23211
subst 23197 23199 23107 23210 23212
+ 112 23112
+ 3956 23214
+ 127 19964
+ 4769 23216
= 23217 4772
= 23216 1
+ 112 64
+ 1 23220
+ 127 6303
+ 5 23222
= 23223 8
spec 3978 64 3979
refl 23221
law 23226
subst 23224 23220 23191 23225 23227
spec 4032 64 17746
subst 23219 23221 23192 23228 23229
refl 23215
law 23231
subst 23218 23214 23192 23230 23232
+ 23188 1
+ 4769 128
= 23234 23235
+ 9364 5
+ 23237 1
= 23238 20142
all 23239
spec 23 3956 2413
spec 23240 112 23241
spec 23236 23112 23242
subst 23190 23215 23193 23233 23243
subst 23190 23193 23107 23213 23244
+ 23105 20906
+ 23188 21611
= 23247 23234
= 21611 1
= 21611 59
subst 23250 6 2443 19744 23058
subst 23249 23119 23112 23169 23251
refl 23246
law 23253
subst 23248 20906 23112 23252 23254
= 23080 23067
= 23079 1
= 23079 2638
subst 23258 6 2443 19744 23097
subst 23257 23120 23105 23154 23259
refl 23064
law 23261
subst 23256 23004 23105 23260 23262
subst 23081 23246 23187 23255 23263
subst 23081 23187 23107 23245 23264
subst 23081 23107 23082 23186 23265
subst 23081 23082 23065 23104 23266
mp 23066 23078 23267
mp 23038 23063 23268
mp 5010 2413 23269
intro 23270
gen 23271
mp 116 2413 23272
intro 23273
dne 23274
intro 23275
intro 23276
gen 23277
gen 23278
gen 23279
mp 227 23037 23280
intro 23281
+ 5 193
= 23283 0
imp 23284 3095
imp 217 23285
all 23286
= 3068 0
imp 23288 1971
ind 217
mp 23289 23290 5895
= 9 0
nz 8
law 23293
s 18
= 23295 1
+ 17 6
= 1 23297
addS 5 1
law 23299
refl 23283
law 23301
subst 23298 23283 9 23300 23302
subst 23296 23283 0 2413 23303
mp 23292 23294 23304
intro 23305
dne 23306
intro 23307
intro 23308
gen 23309
mp 23287 23291 23310
gen 23311
mp 219 23282 23312
intro 23313
spec 14663 1 14664
mp 108 23315 2413
mp 187 23316 2413
mp 186 5917 23317
mp 204 23318 2413
mp 5900 5901 23319
intro 23320
dne 23321
intro 23322
intro 23323
gen 23324
gen 23325
mp 215 23314 23326
intro 23327
mp 192 22975 2413
spec 1384 1 2413
= 5041 1
= 1 133
refl 135
law 23333
subst 23332 135 17 2413 23334
subst 4871 17 135 23335 4939
= 5041 128
+ 112 193
+ 127 6
= 1 23339
= 23339 1
+ 112 231
+ 127 2443
= 23343 1
+ 51 113
+ 51 3918
= 23346 231
refl 23345
law 23348
subst 23347 113 4018 4124 23349
+ 127 231
+ 51 128
= 23351 23352
spec 17738 51 17739
spec 23353 1 23354
subst 23344 23345 4019 23350 23355
= 23339 128
refl 23338
law 23358
subst 23357 193 231 3346 23359
subst 23341 23342 4019 23356 23360
subst 23340 23338 4019 23361 23359
+ 2230 1
+ 3401 5
= 23364 1
+ 3401 1
= 23366 23352
spec 8442 112 8443
spec 23367 1 23368
subst 23365 23345 4019 23350 23369
= 5041 13
refl 269
law 23372
subst 23371 268 2230 4000 23373
subst 23331 23363 4019 23370 23374
subst 23331 4019 23338 23362 23375
subst 23337 193 5 20460 23376
subst 23331 135 17 23336 23377
mp 1345 23330 23378
intro 23379
mp 1386 2413 23380
intro 23381
gen 23382
mp 196 23329 23383
intro 23384
dne 23385
mp 1348 2413 23386
intro 23387
= 112 113
= 1 3984
refl 5964
law 23391
subst 23390 5964 17 12679 23392
subst 23389 0 1 22978 23393
subst 2354 25 5 2413 23394
mp 37 2413 23395
intro 23396
dne 23397
mp 1348 2413 23398
intro 23399
mp 192 23388 23400
intro 23401
dne 23402
mp 1348 2413 23403
intro 23404
gen 23405
mp 107 2413 23406
intro 23407
dne 23408
intro 23409
intro 23410
gen 23411
gen 23412
mp 211 23328 23413
intro 23414
= 8 168
imp 23416 89
all 23417
imp 23418 89
imp 365 23419
all 23420
imp 206 23421
all 23422
imp 97 89
imp 23424 3227
all 23425
ind 206
mp 97 2413 18815
intro 23428
dne 23429
intro 23430
gen 23431
mp 23426 23427 23432
= 25 268
imp 23434 89
all 23435
imp 23436 89
spec 175 1 2413
spec 174 17 23438
spec 22999 1 2413
imp 792 22457
spec 175 17 2413
spec 23441 1 23442
mp 121 23443 2413
subst 5018 193 5 20460 23444
mp 1348 2413 23445
intro 23446
mp 486 23440 23447
mp 478 23439 23448
subst 21598 193 5 20460 23449
mp 23437 2413 23450
intro 23451
gen 23452
mp 196 23329 23453
intro 23454
dne 23455
mp 23419 2413 23456
intro 23457
spec 97 6 2413
subst 21532 0 1 22978 23459
mp 23419 2413 23460
intro 23461
mp 192 23458 23462
intro 23463
dne 23464
intro 23465
gen 23466
intro 23467
gen 23468
mp 23423 23433 23469
mp 207 23415 23470
intro 23471
imp 3095 89
= 6 193
imp 23474 89
all 23475
imp 23476 89
imp 23473 23477
imp 198 23478
all 23479
imp 1971 89
= 0 193
imp 23482 89
all 23483
imp 23484 89
imp 23481 23485
ind 198
mp 1971 2413 5894
intro 23488
dne 23489
intro 23490
mp 23486 23487 23491
= 193 193
spec 23475 1 2413
mp 23493 23494 3348
intro 23495
intro 23496
intro 23497
gen 23498
mp 23480 23492 23499
mp 199 23472 23500
intro 23501
spec 110 1 2413
spec 109 5 23503
subst 4943 5 1 2413 4974
mp 5682 23504 23505
mp 204 5918 23506
mp 5900 5901 23507
intro 23508
intro 23509
gen 23510
gen 23511
mp 190 23502 23512
intro 23513
nz 1
law 23515
= 23283 3332
+ 1 6
= 23518 3068
= 6 0
imp 23519 23520
+ 1 168
= 23522 13
= 168 5
imp 23523 23524
all 23525
spec 46 193 2413
spec 23526 0 23527
spec 23521 5 23528
= 23297 1
= 1 5964
refl 3332
law 23532
subst 23531 3332 5 6153 23533
subst 19715 5 3332 23534 2413
+ 17 2443
= 23536 1
+ 17 231
= 23538 19724
spec 17583 51 17584
spec 23539 1 23540
subst 23537 4087 19712 19722 23541
= 23297 25
subst 23543 193 231 3346 23302
subst 23530 4086 19712 23542 23544
subst 23530 19712 7 19749 23545
subst 23530 7 3332 23535 23546
mp 23517 23529 23547
mp 3095 23516 23548
mp 89 2413 23549
intro 23550
gen 23551
mp 179 2413 23552
intro 23553
dne 23554
intro 23555
gen 23556
mp 182 23514 23557
intro 23558
spec 21876 1 2413
+ 268 5
= 23561 193
= 1 135
refl 25
law 23564
subst 23563 25 5 2413 23565
subst 4943 5 25 23566 4974
= 23561 1
+ 51 42
s 25
s 135
= 1 23571
= 23571 1
+ 42 51
+ 5 112
+ 23575 51
= 23576 1
+ 1 12667
spec 4088 17 4090
+ 1 12672
+ 5 3976
= 23581 8
refl 23580
law 23583
subst 23582 12672 12667 12673 23584
+ 23575 1
= 23586 17581
spec 22 17 4100
spec 23587 51 23588
subst 23577 23580 23578 23585 23589
subst 23577 23578 23569 23579 23590
s 42
= 1 23576
+ 42 0
s 23594
+ 23575 0
s 23596
= 23597 193
add0 42
law 23599
refl 23595
law 23601
subst 23598 23594 42 23600 23602
addS 42 0
law 23604
subst 23577 23595 23592 23603 23605
refl 23574
law 23607
subst 23593 23574 23592 23606 23608
= 23571 193
spec 4838 1 4839
refl 23570
law 23612
subst 23610 25 42 23611 23613
subst 23573 23592 23574 23609 23614
subst 23573 23574 23569 23591 23615
subst 23572 23570 23569 23616 23613
+ 2230 5
= 23618 1
+ 51 135
= 23620 231
refl 19724
law 23622
subst 23621 25 42 23611 23623
= 23363 23345
spec 8442 17 8443
spec 23625 1 23626
subst 23619 19724 23569 23624 23627
= 23561 13
refl 169
law 23630
subst 23629 168 12667 12689 23631
subst 23568 19723 23569 23628 23632
subst 23568 23569 23570 23617 23633
subst 23562 25 5 23567 23634
mp 170 23560 23635
intro 23636
mp 21878 2413 23637
intro 23638
gen 23639
mp 107 2413 23640
intro 23641
dne 23642
intro 23643
gen 23644
gen 23645
mp 176 23559 23646
intro 23647
spec 130 1 2413
+ 113 5
= 23650 18
= 8866 113
= 3918 112
imp 23652 23653
= 15201 8
= 15200 5
imp 23655 23656
all 23657
spec 40 113 2413
spec 23658 17 23659
spec 23654 5 23660
+ 3918 17
= 23662 1
+ 1 23575
+ 133 5
= 1 23665
= 23665 1
+ 17 127
+ 23668 5
= 23669 1
+ 5 4018
spec 32 112 17599
+ 17 3918
= 23673 25
refl 17581
law 23675
subst 23674 113 4018 4124 23676
+ 23668 1
+ 17 128
= 23678 23679
spec 4777 112 4778
spec 23680 1 23681
subst 23670 17581 23671 23677 23682
subst 23670 23671 23664 23672 23683
= 23665 13
spec 3978 5 3979
refl 159
law 23687
subst 23685 135 23575 23686 23688
subst 23667 23586 23664 23684 23689
subst 23666 159 23664 23690 23688
+ 4018 5
+ 4021 17
= 23693 1
+ 1 135
+ 5 133
= 23696 8
refl 23695
law 23698
subst 23697 135 23575 23686 23699
spec 4099 5 4101
subst 23694 23695 23664 23700 23701
= 23662 42
refl 23650
law 23704
subst 23703 113 4018 4124 23705
subst 23663 23692 23664 23702 23706
subst 23663 23664 159 23691 23707
subst 23663 159 18 2413 23708
mp 23651 23661 23709
mp 114 23649 23710
intro 23711
mp 132 2413 23712
intro 23713
gen 23714
mp 162 2413 23715
intro 23716
dne 23717
intro 23718
gen 23719
gen 23720
gen 23721
mp 167 23648 23722
intro 23723
= 22252 146
imp 23725 89
all 23726
imp 23727 89
+ 2360 1
= 23729 2331
imp 23730 89
all 23731
imp 23732 89
+ 3956 2638
+ 2331 23734
= 23735 146
spec 23731 23734 2413
+ 4769 64
+ 2360 23738
= 23739 3055
= 1 17176
refl 661
law 23742
subst 23741 661 127 2413 23743
subst 3917 127 661 23744 3944
* 17176 5
+ 4769 23746
+ 2360 23747
* 17176 1
= 23748 23749
subst 3919 113 17 2413 3941
subst 4871 17 113 23751 4939
= 23748 1
+ 3956 9364
+ 9900 23754
+ 64 23755
* 661 113
* 17176 3918
= 1 23758
= 23758 1
+ 5 247
* 23761 4018
+ 17 694
* 23763 4021
= 23764 1
+ 64 3956
+ 9900 9364
+ 23766 23767
+ 6303 4769
+ 7374 9381
+ 23769 23770
= 23771 1
+ 3956 23767
+ 64 23773
+ 4769 23770
+ 6303 23775
= 23776 10122
+ 4769 17250
+ 7374 4772
= 23778 23779
spec 20146 9900 20147
spec 23780 9364 23781
refl 23774
law 23783
subst 23777 23773 23755 23782 23784
+ 23769 1
= 23786 23204
spec 11022 3956 11023
spec 23787 23767 23788
subst 23772 23774 23756 23785 23789
* 5 4018
* 247 4018
+ 23791 23792
* 17 4021
* 694 4021
+ 23794 23795
= 23796 1
+ 23766 23792
+ 23769 23795
= 23799 23786
= 23795 1
+ 2753 2331
+ 7382 2360
= 23803 1
+ 9900 2331
+ 7374 2360
= 23806 17250
refl 23805
law 23808
subst 23807 2331 9364 9866 23809
+ 1 2360
= 23803 23811
refl 23802
law 23813
subst 23812 2753 9900 9912 23814
subst 23804 23805 23767 23810 23815
* 694 8
+ 7382 6286
= 23817 23818
spec 9986 1 9987
spec 23819 112 23820
subst 23801 23802 23767 23816 23821
refl 23798
law 23823
subst 23800 23792 23767 23822 23824
+ 1 23795
= 23796 23826
= 23794 1
+ 59 3956
+ 69 4769
= 23830 4798
refl 23829
law 23832
subst 23831 59 64 10135 23833
spec 72 112 10544
subst 23828 23829 23766 23834 23835
refl 23793
law 23837
subst 23827 23791 23766 23836 23838
subst 23797 23798 23768 23825 23839
* 23763 1
+ 70 6286
= 23841 23842
spec 4825 247 4826
spec 23843 4018 23844
subst 23765 23793 23768 23840 23845
subst 23765 23768 23756 23790 23846
* 23761 113
* 23763 3918
= 23849 23841
refl 23848
law 23851
subst 23850 113 4018 4124 23852
* 1 3918
= 23758 23854
spec 8543 5 8544
refl 23757
law 23857
subst 23855 661 23761 23856 23858
subst 23760 23848 23762 23853 23859
subst 23760 23762 23756 23847 23860
subst 23759 23757 23756 23861 23858
+ 9900 3956
+ 64 23863
+ 9364 23864
+ 7374 4769
+ 6303 23866
+ 9381 23867
= 23868 1
+ 9364 23863
+ 64 23870
+ 9381 23866
+ 6303 23872
= 23873 10122
= 23872 1
+ 9364 3956
+ 9900 23876
+ 9381 4769
+ 7374 23878
= 23879 17250
+ 9381 1
+ 1 9381
= 23881 23882
spec 15 9364 2413
spec 23883 3956 23884
refl 23877
law 23886
subst 23880 23876 23754 23885 23887
+ 9381 17250
+ 7374 23881
= 23889 23890
+ 9402 8
+ 9402 1
+ 5 23893
= 23892 23894
all 23895
spec 34 9364 2413
spec 23896 9900 23897
spec 23891 3956 23898
subst 23875 23877 23755 23888 23899
refl 23871
law 23901
subst 23874 23870 23755 23900 23902
+ 9381 10122
+ 6303 23881
= 23904 23905
spec 23896 64 23897
spec 23906 23863 23907
subst 23869 23871 23756 23903 23908
* 661 1
+ 3956 23910
+ 9364 23911
+ 9381 23747
= 23913 23881
= 23747 1
+ 64 9900
+ 3956 23916
+ 6303 7374
+ 4769 23918
= 23919 1
+ 3956 9900
+ 64 23921
+ 4769 7374
+ 6303 23923
= 23924 10122
spec 19986 9900 19987
refl 23922
law 23927
subst 23925 23921 23863 23926 23928
spec 23205 9900 23206
subst 23920 23922 23864 23929 23930
= 23747 4772
= 23746 1
* 23761 1
* 23763 5
= 23935 1
+ 59 2753
+ 69 7382
= 23938 1
+ 64 2753
+ 6303 7382
= 23941 10122
refl 23940
law 23943
subst 23942 2753 9900 9912 23944
= 23938 10558
refl 23937
law 23947
subst 23946 59 64 10135 23948
subst 23939 23940 23916 23945 23949
spec 23843 1 23844
subst 23936 23937 23916 23950 23951
= 23746 64
refl 23910
law 23954
subst 23953 661 23761 23856 23955
subst 23933 23934 23916 23952 23956
refl 23911
law 23958
subst 23932 23910 23916 23957 23959
subst 23915 23917 23864 23931 23960
refl 23912
law 23962
subst 23914 23911 23864 23961 23963
+ 1 23747
= 23748 23965
+ 2331 23911
refl 23967
law 23968
subst 23966 2331 9364 9866 23969
subst 23753 23912 23865 23964 23970
subst 23753 23865 23756 23909 23971
subst 23753 23756 23757 23862 23972
subst 23750 113 17 23752 23973
subst 23740 661 127 23745 23974
mp 23736 23737 23975
intro 23976
mp 23733 2413 23977
intro 23978
gen 23979
mp 116 2413 23980
intro 23981
dne 23982
mp 23728 2413 23983
intro 23984
gen 23985
mp 131 2413 23986
intro 23987
dne 23988
intro 23989
intro 23990
gen 23991
gen 23992
gen 23993
gen 23994
mp 158 23724 23995
intro 23996
+ 1258 1
= 23998 133
imp 23999 89
all 24000
imp 24001 89
+ 11287 1
= 24003 1258
imp 24004 89
all 24005
imp 24006 89
+ 1258 8
= 24008 133
spec 24005 8 2413
+ 11287 18
= 24011 4018
+ 17176 1
= 24011 24013
= 24011 1
+ 112 247
+ 5 24016
+ 1 24017
+ 661 113
+ 17176 3918
= 1 24020
= 24020 1
+ 23761 4018
+ 23763 4021
= 24024 1
+ 1 24016
+ 5 24026
spec 32 24016 17599
+ 247 4018
+ 5 24029
+ 694 4021
+ 17 24031
= 24032 25
= 24031 1
+ 1 1258
+ 5 11287
= 24036 8
spec 8543 112 8544
refl 24035
law 24039
subst 24037 1258 24016 24038 24040
spec 8406 1 8407
spec 12133 112 24042
subst 24034 24035 24026 24041 24043
refl 24030
law 24045
subst 24033 24029 24026 24044 24046
+ 23763 1
+ 17 1111
= 24048 24049
spec 4777 247 4778
spec 24050 4018 24051
subst 24025 24030 24027 24047 24052
subst 24025 24027 24018 24028 24053
+ 23761 113
+ 23763 3918
= 24056 24048
refl 24055
law 24058
subst 24057 113 4018 4124 24059
+ 1 3918
= 24020 24061
refl 24019
law 24063
subst 24062 661 23761 23856 24064
subst 24022 24055 24023 24060 24065
subst 24022 24023 24018 24054 24066
subst 24021 24019 24018 24067 24064
+ 24016 13
+ 127 694
+ 24070 4762
= 24071 1
+ 1 23761
+ 112 24073
+ 5 23763
+ 127 24075
= 24076 1
+ 112 23761
+ 1 24078
+ 127 23763
+ 5 24080
= 24081 8
+ 127 25
= 24083 23679
spec 17738 5 17739
spec 24084 247 24085
refl 24079
law 24087
subst 24082 24078 24017 24086 24088
spec 4032 23761 17746
subst 24077 24079 24018 24089 24090
+ 247 13
+ 112 24092
+ 694 4762
+ 127 24094
= 24095 128
= 24094 1
+ 1 661
+ 5 17176
= 24099 8
refl 24098
law 24101
subst 24100 661 23761 23856 24102
spec 12133 5 24042
subst 24097 24098 24073 24103 24104
refl 24093
law 24106
subst 24096 24092 24073 24105 24107
+ 24070 1
+ 127 1111
= 24109 24110
+ 661 1
= 24112 17735
all 24113
spec 23 112 2413
spec 24114 247 24115
spec 24111 13 24116
subst 24072 24093 24074 24108 24117
subst 24072 24074 24018 24091 24118
+ 24016 8
+ 24070 18
= 24121 24109
refl 24120
law 24123
subst 24122 8 13 17541 24124
+ 1 18
= 24011 24126
refl 24008
law 24128
subst 24127 1258 24016 24038 24129
subst 24015 24120 24069 24125 24130
subst 24015 24069 24018 24119 24131
subst 24015 24018 24019 24068 24132
subst 24014 113 17 23752 24133
subst 24012 661 127 23745 24134
mp 24009 24010 24135
intro 24136
mp 24007 2413 24137
intro 24138
gen 24139
mp 116 2413 24140
intro 24141
dne 24142
mp 24002 2413 24143
intro 24144
gen 24145
mp 131 2413 24146
intro 24147
dne 24148
intro 24149
intro 24150
gen 24151
gen 24152
gen 24153
gen 24154
mp 145 23997 24155
intro 24156
= 4030 17
spec 21791 8 2413
+ 247 18
= 24160 1
= 24160 13
= 1 15200
subst 24163 3918 112 2413 15325
subst 5726 112 3918 24164 5728
+ 1 4021
+ 15200 5
= 1 24167
= 24167 1
+ 15493 5
= 24170 1
+ 5 3977
spec 32 127 17599
+ 17 661
= 24174 25
spec 11002 1 11003
refl 4031
law 24177
subst 24175 128 3977 24176 24178
+ 15493 1
+ 17 2150
= 24180 24181
spec 4777 127 4778
spec 24182 1 24183
subst 24171 4031 24172 24179 24184
subst 24171 24172 24166 24173 24185
= 24167 13
spec 11002 5 11003
refl 8866
law 24189
subst 24187 3918 4021 24188 24190
subst 24169 4098 24166 24186 24191
subst 24168 8866 24166 24192 24190
+ 127 13
+ 247 4762
= 24195 1
+ 5 15200
= 24197 8
refl 24061
law 24199
subst 24198 3918 4021 24188 24200
spec 12134 1 12135
spec 17737 5 24202
subst 24196 24061 24166 24201 24203
= 24160 2150
refl 4030
law 24206
subst 24205 8 13 17541 24207
subst 24161 24194 24166 24204 24208
subst 24161 24166 8866 24193 24209
subst 24162 3918 112 24165 24210
subst 24161 113 17 23752 24211
mp 24158 24159 24212
intro 24213
mp 21793 2413 24214
intro 24215
gen 24216
mp 116 2413 24217
intro 24218
dne 24219
mp 16857 2413 24220
intro 24221
gen 24222
mp 116 2413 24223
intro 24224
dne 24225
intro 24226
intro 24227
gen 24228
gen 24229
gen 24230
mp 126 24157 24231
intro 24232
= 3332 1
spec 106 0 2413
= 5964 1
subst 24236 5 1 2413 6153
mp 24234 24235 24237
intro 24238
intro 24239
gen 24240
gen 24241
mp 111 24233 24242
intro 24243
= 3325 193
spec 100 51 2413
subst 3330 231 193 3349 3327
mp 24245 24246 24247
intro 24248
gen 24249
mp 103 24244 24250
intro 24251
spec 95 1 2413
spec 3 1 2413
mp 3 24253 24254
intro 24255
gen 24256
mp 98 24252 24257
intro 24258
= 3068 1
spec 90 0 2413
mp 24260 24261 3336
intro 24262
gen 24263
mp 93 24259 24264
intro 24265
* 69 193
* 17 221
= 24267 24268
imp 84 24269
all 24270
* 5 12698
= 1998 24272
ind 84
* 69 0
= 24275 1
* 5 0
* 17 0
= 24278 70
= 1 24277
mul0 1
law 24281
refl 12698
law 24283
subst 24280 12698 0 24282 24284
refl 24277
law 24286
subst 24279 0 12698 24285 24287
= 1 24278
mul0 5
law 24290
subst 24289 24277 0 24291 24287
subst 6214 24277 24272 24288 24292
mul0 59
law 24294
subst 24276 0 24272 24293 24295
mp 24273 24274 24296
* 314 6
= 24298 1
+ 82 69
* 314 5
+ 24301 314
= 24302 1
+ 83 69
+ 20383 314
= 24305 1
+ 59 5
* 17 24307
+ 69 17
* 112 24309
= 24310 452
= 1 23085
mulS 5 1
law 24313
refl 221
law 24315
subst 24312 221 24307 24314 24316
refl 24308
law 24318
subst 24311 24307 221 24317 24319
= 1 24310
* 112 350
+ 20383 452
= 24322 24323
spec 2996 59 2997
spec 24324 5 24325
subst 24321 24308 24304 24326 24319
subst 24306 24308 24268 24320 24327
= 24302 19525
refl 24300
law 24330
subst 24329 82 83 2413 24331
subst 24303 24304 24268 24328 24332
mulS 69 1
law 24334
subst 24299 24300 24268 24333 24335
intro 24336
gen 24337
mp 24271 24297 24338
gen 24339
gen 24340
mp 87 24266 24341
intro 24342
* 3910 5
= 24344 1
* 1 18
* 5 3910
= 24347 1
+ 3949 64
+ 3956 6303
= 24350 1
+ 70 64
+ 148 6303
= 24353 328
spec 66 1 2413
spec 65 5 24355
refl 24352
law 24357
subst 24354 64 59 24356 24358
= 24350 23163
spec 65 17 24355
refl 24349
law 24362
subst 24360 3949 70 24361 24363
subst 24351 24352 77 24359 24364
* 5 113
+ 3956 59
= 24366 24367
spec 73 17 17406
spec 24368 5 24369
subst 24348 24349 77 24365 24370
* 3910 1
* 1 3910
= 24372 24373
spec 66 18 2413
spec 24374 1 24375
subst 24345 24346 77 24371 24376
gen 24377
gen 24378
gen 24379
mp 81 24343 24380
intro 24381
* 17 23283
+ 69 220
= 24383 24384
imp 72 24385
all 24386
* 5 3068
+ 59 24277
= 24388 24389
ind 72
* 17 3332
= 24392 1
= 69 1
+ 59 0
+ 69 0
= 24396 350
refl 24395
law 24398
subst 24397 0 24277 24292 24399
= 1 24396
add0 59
law 24402
subst 24401 24395 59 24403 24399
subst 24394 24395 24389 24400 24404
= 24392 70
refl 24388
law 24407
subst 24406 3068 1 3336 24408
subst 24393 59 24389 24405 24409
mp 24390 24391 24410
* 112 23297
= 24412 1
* 17 9
* 112 23295
= 24415 1
+ 68 17
* 112 18
+ 24418 112
= 24419 1
+ 71 17
+ 314 148
+ 24422 112
= 24423 1
+ 70 17
+ 69 24425
+ 148 112
+ 314 24427
= 24428 315
mulS 17 1
law 24430
subst 23005 220 24425 24431 23007
refl 24426
law 24433
subst 24429 24425 220 24432 24434
+ 24422 1
+ 314 328
= 24436 24437
+ 22238 1
+ 274 8
= 24439 24440
all 24441
spec 23 69 2413
spec 24442 70 24443
spec 24438 17 24444
subst 24424 24426 24384 24435 24445
= 24419 4018
refl 24417
law 24448
subst 24447 68 71 2413 24449
subst 24420 24421 24384 24446 24450
mulS 17 8
law 24452
subst 24416 24417 24384 24451 24453
= 24412 452
refl 24383
law 24456
subst 24455 23283 9 23300 24457
subst 24413 24414 24384 24454 24458
intro 24459
gen 24460
mp 24387 24411 24461
gen 24462
gen 24463
mp 75 24382 24464
intro 24465
= 221 21233
imp 65 24467
all 24468
= 12698 48
ind 65
= 24277 1
subst 24472 0 48 4982 24282
mp 24470 24471 24473
= 23085 1
= 24309 1
+ 64 5
= 1 14679
spec 62 1 2413
spec 61 5 24479
refl 21233
law 24481
subst 24478 21233 24477 24480 24482
= 24309 42
refl 24307
law 24485
subst 24484 59 64 2413 24486
subst 24476 24477 21233 24483 24487
subst 24475 24307 21233 24488 24314
intro 24489
gen 24490
mp 24469 24474 24491
gen 24492
mp 67 24466 24493
intro 24494
* 6 193
+ 221 193
= 24496 24497
imp 61 24498
all 24499
+ 12698 0
= 21356 24501
ind 61
= 21360 1
+ 24277 0
= 1 24505
add0 12698
law 24507
refl 24501
law 24509
subst 24506 24501 12698 24508 24510
subst 6214 12698 24501 24511 24285
subst 24504 0 24501 24512 21364
mp 24502 24503 24513
* 168 6
= 24515 1
+ 405 168
= 24517 1
+ 60 6
+ 69 5
+ 24520 168
= 24521 1
+ 60 5
s 24523
+ 24520 17
s 24525
= 24526 1
+ 24307 1
s 24528
+ 24309 5
s 24530
= 24531 1
+ 24307 193
+ 24309 6
= 24534 23518
refl 24533
law 24536
subst 24535 24307 221 24317 24537
= 1 24534
addS 24307 1
law 24540
subst 24539 24533 24529 24541 24537
subst 24532 24533 24497 24538 24542
= 24526 193
+ 24520 1
+ 350 5
= 24545 24546
+ 631 1
+ 315 5
= 24548 24549
all 24550
spec 29 59 2413
spec 24551 1 24552
spec 24547 5 24553
refl 24524
law 24555
subst 24544 24523 24528 24554 24556
subst 24527 24529 24497 24543 24557
addS 60 5
law 24559
subst 24522 24524 24497 24558 24560
= 24517 23522
subst 24562 58 60 2413 21486
subst 24518 24519 24497 24561 24563
mulS 6 1
law 24565
subst 24516 21484 24497 24564 24566
intro 24567
gen 24568
mp 24500 24514 24569
gen 24570
mp 63 24495 24571
intro 24572
* 51 193
= 24574 193
imp 56 24575
all 24576
* 51 0
= 24578 0
ind 56
mul0 51
law 24581
mp 24579 24580 24582
* 51 6
= 24584 1
+ 55 51
+ 371 51
= 24587 1
+ 55 0
s 24589
+ 371 0
s 24591
= 24592 1
s 55
= 372 193
refl 24594
law 24596
subst 24595 55 1 2413 24597
= 24592 193
add0 55
law 24600
refl 24590
law 24602
subst 24599 24589 55 24601 24603
subst 24593 24594 193 24598 24604
addS 55 0
law 24606
subst 24588 24590 193 24605 24607
mulS 51 1
law 24609
subst 24585 24586 193 24608 24610
intro 24611
gen 24612
mp 24577 24583 24613
mp 57 24573 24614
intro 24615
= 4795 1
+ 12698 1
+ 24277 5
= 24619 1
= 24619 13
refl 24618
law 24622
subst 24621 12698 0 24282 24623
subst 24620 2 1 24254 24624
mulS 1 0
law 24626
subst 24617 24618 1 24625 24627
gen 24628
mp 54 24616 24629
intro 24630
* 0 193
= 24632 0
imp 49 24633
all 24634
* 0 0
= 24636 0
ind 49
mul0 0
law 24639
mp 24637 24638 24640
* 0 6
= 24642 1
+ 48 0
+ 4941 0
= 24645 1
add0 48
law 24647
subst 24646 48 0 2413 24648
mulS 0 1
law 24650
subst 24643 24644 0 24649 24651
intro 24652
gen 24653
mp 24635 24641 24654
mp 50 24631 24655
intro 24656
= 113 25
imp 24658 5010
= 128 8
imp 24660 23018
all 24661
spec 40 17 2413
spec 24662 5 24663
spec 24659 1 24664
= 135 1
= 23575 1
spec 14 5 3326
subst 24667 13 8 24668 2413
subst 24666 42 8 24669 23611
mp 36 24665 24670
intro 24671
gen 24672
gen 24673
gen 24674
mp 47 24657 24675
intro 24676
+ 17 193
= 24678 23283
imp 24679 37
imp 38 24680
all 24681
= 3332 3068
imp 24683 104
ind 38
subst 24236 3068 1 3336 2413
subst 291 3332 1 24686 23534
intro 24687
mp 24684 24685 24688
= 23570 9
inj 25 8
law 24691
+ 112 6
= 24693 1
subst 24694 23283 9 23300 2413
= 1 24693
addS 17 1
law 24697
refl 24678
law 24699
subst 24696 24678 23570 24698 24700
subst 23573 24678 9 24695 24701
mp 24690 24692 24702
mp 36 2413 24703
intro 24704
intro 24705
gen 24706
mp 24682 24689 24707
gen 24708
gen 24709
mp 41 24677 24710
intro 24711
+ 112 18
= 24713 1
+ 3910 5
= 24715 1
+ 4762 1
+ 4764 1
= 24718 17993
spec 4777 17 4778
spec 24719 1 24720
= 24715 13
refl 19
law 24723
subst 24722 18 4762 4840 24724
subst 24716 24717 31 24721 24725
= 1 24715
+ 3910 1
= 24728 17992
spec 8868 5 8869
spec 24729 1 24730
subst 24727 19 20 24731 24724
subst 24714 19 31 24726 24732
gen 24733
gen 24734
gen 24735
mp 35 24712 24736
intro 24737
+ 17 13
+ 135 17
= 1 24740
spec 8868 1 8869
spec 4776 5 24742
refl 26
law 24744
subst 24741 26 24739 24743 24745
= 24713 113
refl 20
law 24748
subst 24747 8 13 17541 24749
subst 24714 24739 26 24746 24750
subst 24716 20 26 24751 24731
gen 24752
gen 24753
gen 24754
mp 30 24738 24755
intro 24756
+ 18 193
+ 17 23283
= 24758 24759
imp 21 24760
all 24761
+ 8 0
+ 5 3068
= 24763 24764
ind 21
+ 18 0
= 24767 1
= 18 25
= 1 3332
refl 3068
law 24771
subst 24770 3068 1 3336 24772
subst 24769 1 3068 24773 5740
add0 8
law 24775
subst 24768 8 24764 24774 24776
mp 24765 24766 24777
+ 3910 6
= 24779 1
s 19
s 24715
= 24782 1
s 20
s 24713
= 24785 1
+ 17 9
+ 112 23295
= 24788 113
refl 24787
law 24790
subst 24789 9 23283 23303 24791
= 1 24788
addS 17 8
law 24794
subst 24793 24787 24784 24795 24791
subst 24786 24787 24759 24792 24796
= 24782 193
refl 24781
law 24799
subst 24798 19 20 2413 24800
subst 24783 24784 24759 24797 24801
addS 18 1
law 24803
subst 24780 24781 24759 24802 24804
intro 24805
gen 24806
mp 24762 24778 24807
gen 24808
gen 24809
mp 24 24757 24810
intro 24811
= 23283 19707
imp 14 24813
all 24814
= 3068 2
ind 14
= 1 3574
refl 2
law 24819
subst 24818 2 1 24254 24820
subst 24234 1 2 24821 3336
mp 24816 24817 24822
s 13
= 1 19710
spec 11 1 2413
spec 10 5 24826
subst 24825 19707 24824 24827 19755
= 23295 193
refl 9
law 24830
subst 24829 8 13 2413 24831
subst 23296 24824 19707 24828 24832
subst 23530 9 19707 24833 23300
intro 24834
gen 24835
mp 24815 24823 24836
gen 24837
mp 16 24812 24838
intro 24839
+ 6 193
s 23283
= 24841 24842
imp 10 24843
all 24844
+ 193 0
= 24846 3331
ind 10
+ 6 0
= 24849 1
subst 23474 1 3068 24773 3348
add0 193
law 24852
subst 24850 193 3331 24851 24853
mp 24847 24848 24854
+ 168 6
= 24856 1
s 7
s 19713
= 24859 1
s 9
s 23295
= 24862 193
refl 24861
law 24864
subst 24863 9 23283 23303 24865
= 24859 193
refl 24858
law 24868
subst 24867 7 9 2413 24869
subst 24860 24861 24842 24866 24870
addS 6 1
law 24872
subst 24857 24858 24842 24871 24873
intro 24874
gen 24875
mp 24845 24855 24876
gen 24877
mp 12 24840 24878
intro 24879
+ 0 193
= 24881 193
imp 3 24882
all 24883
+ 0 0
= 24885 0
ind 3
mp 24886 24887 5832
+ 0 6
= 24889 1
s 2
s 3574
= 24892 193
refl 24891
law 24894
subst 24893 2 1 2413 24895
addS 0 1
law 24897
subst 24890 24891 193 24896 24898
intro 24899
gen 24900
mp 24884 24888 24901
mp 4 24880 24902"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 13
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 10
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 5
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 4
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 6
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 1
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take Peanis.Theory.pa part12.rest 6
theorem result13 : part13.passed := by decide +kernel
noncomputable def part14 := take Peanis.Theory.pa part13.rest 1
theorem result14 : part14.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part14.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 13 result1
    (link Peanis.Theory.pa target part1.rest 10 result2
    (link Peanis.Theory.pa target part2.rest 5 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 4 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 6 result9
    (link Peanis.Theory.pa target part9.rest 1 result10
    (link Peanis.Theory.pa target part10.rest 1 result11
    (link Peanis.Theory.pa target part11.rest 1 result12
    (link Peanis.Theory.pa target part12.rest 6 result13
    (link Peanis.Theory.pa target part13.rest 1 result14 bodyOk)))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → (n1 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, ((((((Nat.succ (Nat.succ 0)) + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n1) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n0) → False)) → False) → (((Nat.succ 0) + n2) = n0)) → ((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0))) → False)) → False) → (((((Nat.succ (Nat.succ 0)) * n3) + n4) = (n0 * n2)) → False)) → False) → False)) → False)) → False)) → False) → (n1 = n3)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = (Nat.succ (Nat.succ 0)))) → (n1 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ (Nat.succ 0)))) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ (Nat.succ 0))) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n1) = n5))))))))))) → ((((∃ n4 : Nat, (((Nat.succ 0) + n4) = n0)) → (((Nat.succ 0) + n2) = n0)) ∧ ((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0))) → (((((Nat.succ (Nat.succ 0)) = 0) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ 0) + n4) = (Nat.succ (Nat.succ 0)))) → (∃ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n4) + n5) = (Nat.succ (Nat.succ 0)))) ∧ ((((Nat.succ (Nat.succ 0)) * n3) + n4) = (n0 * n2)))))) → (n1 = n3)))))))) :=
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
