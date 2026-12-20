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
s 0
v n0
+ 1 2
z
= 3 4
bot
imp 5 6
all 7
imp 8 6
= 2 4
imp 9 10
+ 4 2
= 12 0
imp 13 6
all 14
imp 15 6
v n3
+ 4 17
v n5
= 18 19
s 4
s 21
+ 22 2
v n1
* 21 24
s 25
= 23 26
imp 27 6
all 28
imp 29 6
* 2 26
+ 31 21
= 0 32
imp 33 6
all 34
imp 35 6
imp 36 6
imp 30 37
imp 38 6
v n10
= 3 40
imp 41 6
all 42
imp 43 6
s 24
+ 45 2
* 1 17
s 47
= 46 48
imp 49 6
all 50
imp 51 6
v n4
* 2 48
+ 54 24
= 53 55
imp 56 6
all 57
imp 58 6
imp 59 6
imp 52 60
imp 61 6
* 1 24
s 63
+ 64 2
s 1
* 66 17
s 67
= 65 68
imp 69 6
all 70
imp 71 6
* 2 68
+ 73 63
= 53 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 72 79
imp 80 6
imp 62 81
imp 44 82
all 83
all 84
s 19
+ 86 2
v n8
s 88
* 89 24
s 90
= 87 91
imp 92 6
all 93
imp 94 6
* 2 91
+ 96 19
= 0 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 95 102
imp 103 6
imp 104 6
imp 85 105
imp 106 6
imp 107 6
imp 39 108
imp 109 6
imp 110 6
all 111
imp 112 6
imp 113 6
all 114
imp 115 6
imp 9 82
all 117
all 118
s 53
+ 120 2
= 121 26
imp 122 6
all 123
imp 124 6
+ 31 53
= 0 126
imp 127 6
all 128
imp 129 6
imp 130 6
imp 125 131
imp 132 6
imp 133 6
imp 119 134
imp 135 6
imp 136 6
imp 39 137
imp 138 6
imp 139 6
all 140
imp 141 6
imp 142 6
all 143
imp 144 6
= 3 88
imp 146 6
all 147
imp 148 6
imp 149 82
all 150
all 151
s 17
+ 153 2
v n6
s 155
* 156 24
s 157
= 154 158
imp 159 6
all 160
imp 161 6
* 2 158
+ 163 17
= 0 164
imp 165 6
all 166
imp 167 6
imp 168 6
imp 162 169
imp 170 6
imp 171 6
imp 152 172
imp 173 6
imp 174 6
imp 39 175
imp 176 6
imp 177 6
all 178
imp 179 6
imp 180 6
all 181
imp 182 6
* 24 2
* 184 53
= 185 0
imp 186 6
imp 183 187
imp 188 6
imp 189 6
imp 145 190
imp 191 6
imp 192 6
imp 116 193
imp 194 6
imp 195 6
imp 20 196
imp 197 6
imp 198 6
all 199
imp 200 6
imp 201 6
all 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
imp 16 210
imp 211 6
imp 11 212
imp 213 6
= 2 21
imp 214 215
all 216
all 217"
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
= 7 0
imp 1446 89
all 1447
imp 1448 89
= 51 0
imp 1449 1450
+ 0 112
= 1452 127
= 169 798
imp 1454 89
all 1455
imp 1456 89
imp 1457 297
all 1458
all 1459
* 1022 5
s 1461
= 1046 1462
imp 1463 89
all 1464
imp 1465 89
* 1 1462
+ 1467 446
= 17 1468
imp 1469 89
all 1470
imp 1471 89
imp 1472 89
imp 1466 1473
imp 1474 89
imp 1475 89
imp 1460 1476
imp 1477 89
imp 1478 89
imp 258 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
= 637 245
imp 1488 89
all 1489
imp 1490 89
+ 250 127
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 300 1500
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
* 59 51
= 1512 17
imp 1513 89
imp 1146 1514
imp 1515 89
imp 1516 89
imp 1511 1517
imp 1518 89
imp 1519 89
imp 1487 1520
imp 1521 89
imp 1522 89
imp 1453 1523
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
imp 97 1537
imp 1538 89
imp 1451 1539
imp 1540 89
all 1541
imp 262 1450
= 2 17
imp 1544 89
all 1545
imp 1546 89
= 1452 446
= 1046 1224
imp 1549 89
all 1550
imp 1551 89
+ 1229 446
= 17 1553
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1552 1558
imp 1559 89
imp 1560 89
imp 1221 1561
imp 1562 89
imp 1563 89
imp 258 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
all 1570
imp 1571 89
imp 1572 1520
imp 1573 89
imp 1574 89
imp 1548 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1547 1589
imp 1590 89
imp 1543 1591
imp 1592 89
imp 262 191
imp 1511 1272
imp 1595 89
imp 1596 89
imp 1572 1597
imp 1598 89
imp 1599 89
imp 1548 1600
imp 1601 89
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
all 1609
imp 1610 89
imp 1611 89
all 1612
imp 1613 89
imp 1547 1614
imp 1615 89
imp 1594 1616
imp 1617 89
= 740 0
imp 1619 89
all 1620
imp 1621 89
imp 1622 1306
= 2 112
imp 1624 89
all 1625
imp 1626 89
= 1452 590
imp 1511 1378
imp 1629 89
imp 1630 89
imp 1214 1631
imp 1632 89
imp 1633 89
imp 1628 1634
imp 1635 89
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
all 1640
imp 1641 89
imp 1642 89
all 1643
imp 1644 89
imp 1645 89
all 1646
imp 1647 89
imp 1627 1648
imp 1649 89
imp 1623 1650
imp 1651 89
imp 1622 191
imp 1214 1597
imp 1654 89
imp 1655 89
imp 1628 1656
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
imp 1627 1670
imp 1671 89
imp 1653 1672
imp 1673 89
imp 1674 104
imp 1652 1675
= 637 0
imp 1677 89
all 1678
imp 1679 89
imp 1680 1306
= 2 127
imp 1682 89
all 1683
imp 1684 89
= 1452 597
imp 1348 1631
imp 1687 89
imp 1688 89
imp 1686 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1685 1703
imp 1704 89
imp 1681 1705
imp 1706 89
imp 1680 191
imp 1348 1597
imp 1709 89
imp 1710 89
imp 1686 1711
imp 1712 89
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1685 1725
imp 1726 89
imp 1708 1727
imp 1728 89
imp 1729 104
imp 1707 1730
all 1731
= 1046 112
imp 1733 89
all 1734
imp 1735 89
imp 1736 1306
= 113 446
imp 1738 89
all 1739
imp 1740 89
= 1312 765
= 169 1047
imp 1743 89
all 1744
imp 1745 89
imp 1746 297
all 1747
all 1748
s 1179
* 1750 5
s 1751
= 1046 1752
imp 1753 89
all 1754
imp 1755 89
* 1 1752
+ 1757 446
= 17 1758
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
imp 1756 1763
imp 1764 89
imp 1765 89
imp 1749 1766
imp 1767 89
imp 1768 89
imp 258 1769
imp 1770 89
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
all 1775
imp 1776 89
imp 1777 1381
imp 1778 89
imp 1779 89
imp 1742 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1741 1794
imp 1795 89
imp 1737 1796
imp 1797 89
imp 1736 191
imp 1777 1406
imp 1800 89
imp 1801 89
imp 1742 1802
imp 1803 89
imp 1804 89
all 1805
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
imp 1741 1816
imp 1817 89
imp 1799 1818
imp 1819 89
imp 1820 104
imp 1798 1821
all 1822
all 1823
hyp
spec 1432 5 1825
spec 1824 0 1826
spec 1732 1 1827
spec 1676 51 1828
mp 1618 1829 1825
spec 1541 5 1825
mp 1593 1830 1831
intro 1832
gen 1833
gen 1834
intro 1835
spec 892 1 1825
* 55 51
= 1838 1
+ 0 5
= 1840 5
+ 0 17
= 1842 17
= 1838 5
imp 1622 1450
imp 1214 1520
imp 1846 89
imp 1847 89
imp 1628 1848
imp 1849 89
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1627 1862
imp 1863 89
imp 1845 1864
imp 1865 89
imp 1844 1866
imp 978 1867
imp 312 1868
imp 1016 1869
imp 1843 1870
= 1452 112
= 1046 1121
imp 1873 89
all 1874
imp 1875 89
+ 1126 446
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1119 1885
imp 1886 89
imp 1887 89
imp 258 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1680 1450
imp 1348 1520
imp 1898 89
imp 1899 89
imp 1686 1900
imp 1901 89
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
imp 1911 89
all 1912
imp 1913 89
imp 1685 1914
imp 1915 89
imp 1897 1916
imp 1917 89
imp 1513 1918
imp 1146 1919
imp 1511 1920
imp 1896 1921
imp 1872 1922
all 1923
+ 0 127
= 1925 127
= 740 1462
imp 1927 89
all 1928
imp 1929 89
+ 1467 112
= 17 1931
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1460 1939
imp 1940 89
imp 1941 89
imp 258 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
= 1046 0
imp 1951 89
all 1952
imp 1953 89
imp 1954 1450
= 2 446
imp 1956 89
all 1957
imp 1958 89
= 1452 765
imp 1777 1520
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
imp 1513 1981
imp 1950 1982
imp 1511 1983
imp 1487 1984
imp 1926 1985
all 1986
all 1987
+ 848 1
= 1989 0
imp 1990 89
all 1991
imp 1992 89
imp 1993 1450
= 2 590
imp 1995 89
all 1996
imp 1997 89
= 1452 798
= 1046 1087
imp 2000 89
all 2001
imp 2002 89
+ 1092 446
= 17 2004
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
imp 2003 2009
imp 2010 89
imp 2011 89
imp 1083 2012
imp 2013 89
imp 2014 89
imp 258 2015
imp 2016 89
imp 2017 89
all 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 1520
imp 2024 89
imp 2025 89
imp 1999 2026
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
imp 1998 2040
imp 2041 89
imp 1994 2042
imp 2043 89
imp 1513 2044
imp 1146 2045
imp 1511 2046
imp 1572 2047
imp 1548 2048
all 2049
all 2050
all 2051
= 1023 0
imp 2053 89
all 2054
imp 2055 89
imp 2056 1028
= 2 597
imp 2058 89
all 2059
imp 2060 89
= 1452 1036
imp 1511 1152
imp 2063 89
imp 2064 89
imp 1075 2065
imp 2066 89
imp 2067 89
imp 2062 2068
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
imp 2061 2082
imp 2083 89
imp 2057 2084
imp 2085 89
imp 1251 2086
imp 1146 2087
imp 1511 2088
imp 1214 2089
imp 1628 2090
all 2091
all 2092
all 2093
all 2094
= 1177 597
+ 1222 1
= 2097 590
imp 2098 89
all 2099
imp 2100 89
imp 2101 1028
= 1030 765
imp 2103 89
all 2104
imp 2105 89
= 1035 1179
v n16
= 169 2108
imp 2109 89
all 2110
imp 2111 89
imp 2112 297
all 2113
all 2114
s 1076
* 2116 5
s 2117
= 1046 2118
imp 2119 89
all 2120
imp 2121 89
* 1 2118
+ 2123 446
= 17 2124
imp 2125 89
all 2126
imp 2127 89
imp 2128 89
imp 2122 2129
imp 2130 89
imp 2131 89
imp 2115 2132
imp 2133 89
imp 2134 89
imp 258 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 1155
imp 2144 89
imp 2145 89
imp 2107 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
imp 2151 89
all 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2106 2160
imp 2161 89
imp 2102 2162
imp 2163 89
imp 1251 2164
imp 1146 2165
imp 1249 2166
imp 1348 2167
imp 2096 2168
all 2169
all 2170
all 2171
all 2172
all 2173
spec 1444 5 1825
spec 2174 0 2175
spec 2095 51 2176
spec 2052 5 2177
spec 1988 1 2178
spec 1924 51 2179
spec 1871 1 2180
spec 3 5 1825
mp 1841 2181 2182
mp 847 2183 1825
mp 312 2184 1825
mp 847 2185 1825
* 244 51
= 2187 1
spec 53 1 1825
= 2187 52
spec 56 1 1825
refl 1838
law 2192
subst 2190 55 1 2191 2193
subst 2188 52 1 2189 2194
mp 1839 2186 2195
mp 1593 1825 2196
intro 2197
gen 2198
mp 891 1837 2199
intro 2200
dne 2201
gen 2202
mp 1542 1836 2203
intro 2204
= 1023 597
imp 2206 89
all 2207
imp 2208 89
spec 181 590 1825
= 2097 597
imp 2211 89
all 2212
imp 2213 89
+ 597 1
= 2215 5
imp 2216 89
all 2217
imp 2218 89
= 2097 5
imp 2220 89
all 2221
imp 2222 89
imp 2219 2223
imp 2214 2224
+ 1187 1
= 2226 17
imp 2227 89
all 2228
imp 2229 89
= 2226 5
imp 2231 89
all 2232
imp 2233 89
imp 108 2234
imp 2230 2235
all 2236
spec 125 848 1825
spec 2237 446 2238
spec 2225 590 2239
mp 1027 2240 1825
spec 1032 112 1825
mp 1178 2242 1825
intro 2243
mp 1034 2241 2244
mp 2209 2210 2245
intro 2246
dne 2247
intro 2248
mp 1029 1825 2249
+ 765 590
= 2251 798
= 637 1752
imp 2253 89
all 2254
imp 2255 89
+ 1757 127
= 17 2257
imp 2258 89
all 2259
imp 2260 89
imp 2261 89
imp 2256 2262
imp 2263 89
imp 2264 89
imp 1749 2265
imp 2266 89
imp 2267 89
imp 258 2268
imp 2269 89
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
all 2274
imp 2275 89
= 740 1189
imp 2277 89
all 2278
imp 2279 89
+ 1194 112
= 17 2281
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
imp 2280 2286
imp 2287 89
imp 2288 89
imp 1186 2289
imp 2290 89
imp 2291 89
imp 258 2292
imp 2293 89
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
all 2298
imp 2299 89
* 59 597
= 2301 17
imp 2302 89
imp 2300 2303
imp 2304 89
imp 2305 89
imp 2276 2306
imp 2307 89
imp 2308 89
imp 2023 2309
imp 2310 89
imp 2311 89
imp 2252 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
spec 1170 112 1825
+ 597 446
= 2325 765
= 1023 1752
imp 2327 89
all 2328
imp 2329 89
+ 1757 597
= 17 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 89
imp 2330 2336
imp 2337 89
imp 2338 89
imp 1749 2339
imp 2340 89
imp 2341 89
imp 258 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
= 637 1323
imp 2351 89
all 2352
imp 2353 89
+ 1328 127
= 17 2355
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2354 2360
imp 2361 89
imp 2362 89
imp 1320 2363
imp 2364 89
imp 2365 89
imp 258 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
= 740 1224
imp 2375 89
all 2376
imp 2377 89
+ 1229 112
= 17 2379
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
imp 2378 2384
imp 2385 89
imp 2386 89
imp 1221 2387
imp 2388 89
imp 2389 89
imp 258 2390
imp 2391 89
imp 2392 89
all 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
* 59 590
= 2399 127
imp 2400 89
imp 2398 2401
imp 2402 89
imp 2403 89
imp 2374 2404
imp 2405 89
imp 2406 89
imp 2350 2407
imp 2408 89
imp 2409 89
imp 2326 2410
imp 2411 89
imp 2412 89
all 2413
imp 2414 89
imp 2415 89
all 2416
imp 2417 89
spec 2321 17 1825
+ 590 127
= 2420 597
= 1989 1323
imp 2422 89
all 2423
imp 2424 89
+ 1328 590
= 17 2426
imp 2427 89
all 2428
imp 2429 89
imp 2430 89
imp 2425 2431
imp 2432 89
imp 2433 89
imp 1320 2434
imp 2435 89
imp 2436 89
imp 258 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
* 70 446
= 2446 112
imp 2447 89
imp 1950 2448
imp 2449 89
imp 2450 89
imp 1214 2451
imp 2452 89
imp 2453 89
imp 2445 2454
imp 2455 89
imp 2456 89
imp 2421 2457
imp 2458 89
imp 2459 89
all 2460
imp 2461 89
spec 2416 5 1825
spec 2460 1 1825
mp 1178 1825 1825
mp 1214 1825 1825
mp 1249 1825 1825
mp 1146 1825 1825
mp 1251 2468 1825
intro 2469
mp 1271 2467 2470
intro 2471
mp 1274 2466 2472
intro 2473
mp 1277 2465 2474
intro 2475
mp 1280 2464 2476
intro 2477
mp 2462 2463 2478
intro 2479
mp 2418 2419 2480
intro 2481
mp 2323 2324 2482
intro 2483
intro 2484
mp 1173 2250 2485
intro 2486
intro 2487
intro 2488
intro 2489
intro 2490
intro 2491
gen 2492
gen 2493
gen 2494
gen 2495
gen 2496
gen 2497
gen 2498
mp 1445 2205 2499
intro 2500
imp 1305 89
= 1046 5
imp 2503 89
all 2504
imp 2505 89
imp 2506 89
= 8 446
imp 2508 89
all 2509
imp 2510 89
imp 2507 2511
spec 240 112 1825
spec 2512 17 2513
mp 2502 2514 1825
imp 2398 89
all 2516
spec 892 127 1825
= 112 17
= 127 112
imp 1146 89
all 2521
spec 892 17 1825
= 446 127
= 69 193
imp 2525 89
all 2526
= 59 0
imp 2528 89
spec 198 59 1825
= 0 59
= 0 1
imp 2532 89
imp 326 2533
spec 189 0 1825
spec 2534 59 2535
= 313 148
imp 2537 89
all 2538
imp 2539 89
imp 326 2540
imp 571 2541
spec 333 5 1825
spec 2542 1 2543
= 740 1323
imp 2545 89
all 2546
imp 2547 89
+ 1328 112
= 17 2549
imp 2550 89
all 2551
imp 2552 89
imp 2553 89
imp 2548 2554
imp 2555 89
imp 2556 89
imp 1320 2557
imp 2558 89
imp 2559 89
imp 258 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
imp 2568 326
spec 991 590 1825
spec 2569 5 2570
mp 1372 2571 1825
mp 322 2544 2572
imp 1950 326
spec 991 112 1825
spec 2574 1 2575
mp 1146 2576 1825
mp 326 2573 2577
mp 330 2536 2578
= 1 69
refl 59
law 2581
subst 2580 59 0 1825 2582
mp 2531 2579 2583
intro 2584
mp 2529 2530 2585
= 590 446
* 590 193
* 446 193
= 2588 2589
* 597 193
= 2591 2588
= 597 590
imp 2592 2593
* 765 193
= 2595 221
= 765 5
imp 2596 2597
all 2598
spec 229 590 1825
spec 2599 446 2600
spec 2594 1 2601
* 597 1
* 590 1
= 2603 2604
* 597 430
= 2606 1
* 69 590
* 446 69
* 430 597
= 2610 1
= 127 1
* 69 446
* 430 590
= 2614 1
* 17 446
* 5 2616
* 590 430
= 1 2618
= 2618 1
* 5 17
* 446 2621
* 17 112
* 590 2623
= 2624 1
* 446 17
* 5 2626
* 590 112
* 17 2628
= 2629 70
* 1 590
= 2604 2631
spec 66 446 1825
spec 2632 17 2633
refl 2627
law 2635
subst 2630 2626 2616 2634 2636
* 5 446
* 2638 17
* 17 590
* 2640 1
* 17 2604
= 2641 2642
* 148 1
* 112 59
= 2644 2645
all 2646
spec 86 5 1825
spec 2647 446 2648
spec 2643 17 2649
* 446 5
* 2651 17
* 590 17
* 2653 112
* 1 112
= 2654 2655
spec 2632 5 2633
refl 2652
law 2658
subst 2656 2651 2638 2657 2659
= 1 2654
* 2653 1
* 590 70
= 2662 2663
* 597 5
* 2665 1
* 597 59
= 2666 2667
all 2668
spec 86 446 1825
spec 2669 5 2670
spec 2664 17 2671
subst 2661 2652 2622 2672 2659
subst 2625 2652 2639 2660 2673
subst 2625 2639 2627 2650 2674
subst 2625 2627 2617 2637 2675
= 2618 2604
= 335 2655
spec 66 17 1825
spec 2678 5 2679
refl 2609
law 2681
subst 2677 69 2621 2680 2682
subst 2620 2622 2617 2676 2683
subst 2619 2609 2617 2684 2682
* 2621 446
* 2623 1
* 17 335
= 2687 2688
spec 2647 17 2648
spec 2689 446 2690
= 2614 2631
refl 2613
law 2693
subst 2692 69 2621 2680 2694
subst 2615 2686 2617 2691 2695
subst 2615 2617 2609 2685 2696
= 1 2614
= 637 1462
imp 2699 89
all 2700
imp 2701 89
+ 1467 127
= 17 2703
imp 2704 89
all 2705
imp 2706 89
imp 2707 89
imp 2702 2708
imp 2709 89
imp 2710 89
imp 1460 2711
imp 2712 89
imp 2713 89
imp 258 2714
imp 2715 89
imp 2716 89
all 2717
imp 2718 89
imp 2719 89
all 2720
imp 2721 89
= 1989 1752
imp 2723 89
all 2724
imp 2725 89
+ 1757 590
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2726 2732
imp 2733 89
imp 2734 89
imp 1749 2735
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
+ 597 127
= 2747 765
= 2226 765
imp 2749 89
all 2750
imp 2751 89
= 446 0
imp 2752 2753
+ 765 1
= 2755 798
imp 2756 89
all 2757
imp 2758 89
+ 1179 112
= 2760 1084
v n17
= 169 2762
imp 2763 89
all 2764
imp 2765 89
imp 2766 297
all 2767
all 2768
s 1038
* 2770 5
s 2771
= 1046 2772
imp 2773 89
all 2774
imp 2775 89
* 1 2772
+ 2777 446
= 17 2778
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
imp 2776 2783
imp 2784 89
imp 2785 89
imp 2769 2786
imp 2787 89
imp 2788 89
imp 258 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 89
all 2795
imp 2796 89
= 637 2118
imp 2798 89
all 2799
imp 2800 89
+ 2123 127
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2801 2807
imp 2808 89
imp 2809 89
imp 2115 2810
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
* 59 798
= 2822 17
imp 2823 89
imp 1146 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2829 89
imp 2797 2830
imp 2831 89
imp 2832 89
imp 2761 2833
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
imp 2844 89
all 2845
imp 2846 89
imp 2759 2847
imp 2848 89
imp 2754 2849
imp 2850 89
+ 1321 1
= 2852 798
imp 2853 89
all 2854
imp 2855 89
= 590 0
imp 2856 2857
+ 798 1
= 2859 1036
imp 2860 89
all 2861
imp 2862 89
+ 1084 112
= 2864 1047
v n18
= 169 2866
imp 2867 89
all 2868
imp 2869 89
imp 2870 297
all 2871
all 2872
s 2108
* 2874 5
s 2875
= 1046 2876
imp 2877 89
all 2878
imp 2879 89
* 1 2876
+ 2881 446
= 17 2882
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
imp 2880 2887
imp 2888 89
imp 2889 89
imp 2873 2890
imp 2891 89
imp 2892 89
imp 258 2893
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
= 637 2772
imp 2902 89
all 2903
imp 2904 89
+ 2777 127
= 17 2906
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 2905 2911
imp 2912 89
imp 2913 89
imp 2769 2914
imp 2915 89
imp 2916 89
imp 258 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
* 59 1036
= 2926 17
imp 2927 89
imp 1146 2928
imp 2929 89
imp 2930 89
imp 2925 2931
imp 2932 89
imp 2933 89
imp 2901 2934
imp 2935 89
imp 2936 89
imp 2865 2937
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
imp 2948 89
all 2949
imp 2950 89
imp 2863 2951
imp 2952 89
imp 2858 2953
imp 2954 89
+ 765 446
= 2956 798
= 1023 1087
imp 2958 89
all 2959
imp 2960 89
+ 1092 597
= 17 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 89
imp 2961 2967
imp 2968 89
imp 2969 89
imp 1083 2970
imp 2971 89
imp 2972 89
imp 258 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
all 2979
imp 2980 89
* 335 590
= 2982 127
imp 2398 2983
imp 2746 2984
imp 2981 2985
imp 2957 2986
imp 2955 2987
+ 1750 1
= 2989 1036
imp 2990 89
all 2991
imp 2992 89
= 597 0
imp 2993 2994
+ 1036 1
= 2996 1179
imp 2997 89
all 2998
imp 2999 89
+ 1047 112
= 3001 1076
v n19
= 169 3003
imp 3004 89
all 3005
imp 3006 89
imp 3007 297
all 3008
all 3009
s 2762
* 3011 5
s 3012
= 1046 3013
imp 3014 89
all 3015
imp 3016 89
* 1 3013
+ 3018 446
= 17 3019
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
imp 3017 3024
imp 3025 89
imp 3026 89
imp 3010 3027
imp 3028 89
imp 3029 89
imp 258 3030
imp 3031 89
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
= 637 2876
imp 3039 89
all 3040
imp 3041 89
+ 2881 127
= 17 3043
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
imp 3042 3048
imp 3049 89
imp 3050 89
imp 2873 3051
imp 3052 89
imp 3053 89
imp 258 3054
imp 3055 89
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
all 3060
imp 3061 89
* 59 1179
= 3063 17
imp 3064 89
imp 1146 3065
imp 3066 89
imp 3067 89
imp 3062 3068
imp 3069 89
imp 3070 89
imp 3038 3071
imp 3072 89
imp 3073 89
imp 3002 3074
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
imp 3085 89
all 3086
imp 3087 89
imp 3000 3088
imp 3089 89
imp 2995 3090
imp 3091 89
+ 798 590
= 3093 1036
= 2097 1050
imp 3095 89
all 3096
imp 3097 89
+ 1055 765
= 17 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 3098 3104
imp 3105 89
imp 3106 89
imp 1045 3107
imp 3108 89
imp 3109 89
imp 258 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
= 2301 446
imp 2300 3119
imp 1112 3120
imp 3118 3121
imp 3094 3122
imp 3092 3123
all 3124
+ 1085 1
= 3126 1179
imp 3127 89
all 3128
imp 3129 89
= 765 0
imp 3130 3131
+ 1179 1
= 3133 1084
imp 3134 89
all 3135
imp 3136 89
+ 1076 112
= 3138 1038
v n20
= 169 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 297
all 3145
all 3146
s 2866
* 3148 5
s 3149
= 1046 3150
imp 3151 89
all 3152
imp 3153 89
* 1 3150
+ 3155 446
= 17 3156
imp 3157 89
all 3158
imp 3159 89
imp 3160 89
imp 3154 3161
imp 3162 89
imp 3163 89
imp 3147 3164
imp 3165 89
imp 3166 89
imp 258 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
= 637 3013
imp 3176 89
all 3177
imp 3178 89
+ 3018 127
= 17 3180
imp 3181 89
all 3182
imp 3183 89
imp 3184 89
imp 3179 3185
imp 3186 89
imp 3187 89
imp 3010 3188
imp 3189 89
imp 3190 89
imp 258 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 3196 89
all 3197
imp 3198 89
* 59 1084
= 3200 17
imp 3201 89
imp 1146 3202
imp 3203 89
imp 3204 89
imp 3199 3205
imp 3206 89
imp 3207 89
imp 3175 3208
imp 3209 89
imp 3210 89
imp 3139 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3137 3225
imp 3226 89
imp 3132 3227
imp 3228 89
+ 1036 597
= 3230 1179
= 637 1050
imp 3232 89
all 3233
imp 3234 89
+ 1055 127
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 1045 3244
imp 3245 89
imp 3246 89
imp 258 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 2568 1148
imp 3255 3256
imp 2143 3257
imp 3231 3258
imp 3229 3259
all 3260
all 3261
+ 1048 1
= 3263 1084
imp 3264 89
all 3265
imp 3266 89
= 798 0
imp 3267 3268
+ 1084 1
= 3270 1047
imp 3271 89
all 3272
imp 3273 89
+ 1038 112
= 3275 2108
v n21
= 169 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 297
all 3282
all 3283
s 3003
* 3285 5
s 3286
= 1046 3287
imp 3288 89
all 3289
imp 3290 89
* 1 3287
+ 3292 446
= 17 3293
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
imp 3291 3298
imp 3299 89
imp 3300 89
imp 3284 3301
imp 3302 89
imp 3303 89
imp 258 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
= 637 3150
imp 3313 89
all 3314
imp 3315 89
+ 3155 127
= 17 3317
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
imp 3316 3322
imp 3323 89
imp 3324 89
imp 3147 3325
imp 3326 89
imp 3327 89
imp 258 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
* 59 1047
= 3337 17
imp 3338 89
imp 1146 3339
imp 3340 89
imp 3341 89
imp 3336 3342
imp 3343 89
imp 3344 89
imp 3312 3345
imp 3346 89
imp 3347 89
imp 3276 3348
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
imp 3359 89
all 3360
imp 3361 89
imp 3274 3362
imp 3363 89
imp 3269 3364
imp 3365 89
imp 1146 2823
imp 2821 3367
imp 2797 3368
imp 2761 3369
imp 3366 3370
all 3371
all 3372
all 3373
+ 2116 1
= 3375 1047
imp 3376 89
all 3377
imp 3378 89
imp 3379 1028
+ 1047 1
= 3381 1076
imp 3382 89
all 3383
imp 3384 89
+ 2108 112
= 3386 2762
v n22
= 169 3388
imp 3389 89
all 3390
imp 3391 89
imp 3392 297
all 3393
all 3394
s 3140
* 3396 5
s 3397
= 1046 3398
imp 3399 89
all 3400
imp 3401 89
* 1 3398
+ 3403 446
= 17 3404
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
imp 3402 3409
imp 3410 89
imp 3411 89
imp 3395 3412
imp 3413 89
imp 3414 89
imp 258 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
imp 3420 89
all 3421
imp 3422 89
= 637 3287
imp 3424 89
all 3425
imp 3426 89
+ 3292 127
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 3284 3436
imp 3437 89
imp 3438 89
imp 258 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
imp 3447 1152
imp 3448 89
imp 3449 89
imp 3423 3450
imp 3451 89
imp 3452 89
imp 3387 3453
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
imp 3385 3467
imp 3468 89
imp 3380 3469
imp 3470 89
imp 2925 1252
imp 2901 3472
imp 2865 3473
imp 3471 3474
all 3475
all 3476
all 3477
all 3478
+ 2770 1
= 3480 590
imp 3481 89
all 3482
imp 3483 89
imp 3484 1028
= 1030 1038
imp 3486 89
all 3487
imp 3488 89
= 1035 2866
v n23
= 169 3491
imp 3492 89
all 3493
imp 3494 89
imp 3495 297
all 3496
all 3497
s 3277
* 3499 5
s 3500
= 1046 3501
imp 3502 89
all 3503
imp 3504 89
* 1 3501
+ 3506 446
= 17 3507
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
imp 3505 3512
imp 3513 89
imp 3514 89
imp 3498 3515
imp 3516 89
imp 3517 89
imp 258 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3523 89
all 3524
imp 3525 89
imp 3526 1155
imp 3527 89
imp 3528 89
imp 3490 3529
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
imp 3540 89
all 3541
imp 3542 89
imp 3489 3543
imp 3544 89
imp 3485 3545
imp 3546 89
= 1177 1076
imp 3038 1253
imp 3548 3549
imp 3547 3550
all 3551
all 3552
all 3553
all 3554
all 3555
spec 1262 765 1825
spec 3556 597 3557
spec 3479 446 3558
spec 3374 127 3559
spec 3262 112 3560
spec 3125 17 3561
spec 2988 5 3562
mp 2851 3563 1825
mp 2748 3564 1825
mp 2746 3565 1825
mp 1348 3566 1825
mp 2722 3567 1825
subst 2698 2613 112 3568 2694
subst 2612 2613 2609 2697 3569
imp 2752 2857
imp 2821 2931
imp 3572 89
imp 3573 89
imp 2797 3574
imp 3575 89
imp 3576 89
imp 2761 3577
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
imp 3588 89
all 3589
imp 3590 89
imp 2759 3591
imp 3592 89
imp 3571 3593
imp 3594 89
imp 2856 2994
imp 2925 3068
imp 3597 89
imp 3598 89
imp 2901 3599
imp 3600 89
imp 3601 89
imp 2865 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 2863 3616
imp 3617 89
imp 3596 3618
imp 3619 89
* 335 597
= 3621 127
imp 2398 3622
imp 2746 3623
imp 2981 3624
imp 2957 3625
imp 3620 3626
imp 2993 3131
imp 3062 3205
imp 3629 89
imp 3630 89
imp 3038 3631
imp 3632 89
imp 3633 89
imp 3002 3634
imp 3635 89
imp 3636 89
all 3637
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
imp 3000 3648
imp 3649 89
imp 3628 3650
imp 3651 89
= 1147 446
imp 2300 3653
imp 1112 3654
imp 3118 3655
imp 3094 3656
imp 3652 3657
all 3658
imp 3130 3268
imp 3199 3342
imp 3661 89
imp 3662 89
imp 3175 3663
imp 3664 89
imp 3665 89
imp 3139 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3137 3680
imp 3681 89
imp 3660 3682
imp 3683 89
imp 2568 2823
imp 3255 3685
imp 2143 3686
imp 3231 3687
imp 3684 3688
all 3689
all 3690
= 1036 0
imp 3267 3692
* 59 1076
= 3694 17
imp 3695 89
imp 1146 3696
imp 3697 89
imp 3698 89
imp 3336 3699
imp 3700 89
imp 3701 89
imp 3312 3702
imp 3703 89
imp 3704 89
imp 3276 3705
imp 3706 89
imp 3707 89
all 3708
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
imp 3274 3719
imp 3720 89
imp 3693 3721
imp 3722 89
imp 1146 2927
imp 2821 3724
imp 2797 3725
imp 2761 3726
imp 3723 3727
all 3728
all 3729
all 3730
spec 3479 590 3558
spec 3731 127 3732
spec 3691 112 3733
spec 3659 17 3734
spec 3627 5 3735
mp 3595 3736 1825
mp 2748 3737 1825
mp 2746 3738 1825
mp 1348 3739 1825
mp 2722 3740 1825
subst 2611 112 2609 3570 3741
* 5 2640
= 1 2610
* 2621 590
spec 2689 590 2690
* 1 597
= 2610 3747
refl 2608
law 3749
subst 3748 69 2621 2680 3750
subst 2611 3745 3743 3746 3751
subst 3744 2608 3743 3752 3750
* 590 2621
* 597 2623
= 3755 1
* 5 2653
* 597 112
* 17 3758
= 3759 70
= 2603 3747
spec 66 590 1825
spec 3761 17 3762
refl 3757
law 3764
subst 3760 2653 2640 3763 3765
* 5 590
* 3767 17
* 17 597
* 3769 1
* 17 2603
= 3770 3771
spec 2647 590 2648
spec 3772 17 3773
* 590 5
* 3775 17
* 597 17
* 3777 112
= 3778 2655
spec 3761 5 3762
refl 3776
law 3781
subst 3779 3775 3767 3780 3782
= 1 3778
* 3777 1
* 597 70
= 3785 3786
* 765 5
* 3788 1
* 765 59
= 3789 3790
all 3791
spec 86 590 1825
spec 3792 5 3793
spec 3787 17 3794
subst 3784 3776 3754 3795 3782
subst 3756 3776 3768 3783 3796
subst 3756 3768 3757 3774 3797
subst 3756 3757 3743 3766 3798
= 2606 2603
* 590 69
refl 3801
law 3802
subst 3800 69 2621 2680 3803
subst 2607 3754 3743 3799 3804
subst 2607 3743 2608 3753 3805
subst 2607 2608 2609 3742 3806
subst 2605 69 193 1825 3807
mp 2590 2602 3808
mp 2587 1825 3809
intro 3810
gen 3811
mp 2527 2586 3812
intro 3813
dne 3814
mp 2524 1825 3815
intro 3816
gen 3817
mp 2522 2523 3818
intro 3819
dne 3820
mp 2520 1825 3821
intro 3822
gen 3823
mp 2517 2518 3824
intro 3825
dne 3826
mp 2519 1825 3827
intro 3828
gen 3829
mp 2517 2518 3830
intro 3831
dne 3832
mp 37 1825 3833
intro 3834
gen 3835
mp 1310 2515 3836
intro 3837
dne 3838
mp 104 1825 3839
intro 3840
= 17 1
= 1 5
= 1046 127
imp 3844 89
all 3845
imp 3846 89
imp 3847 191
= 128 446
imp 3849 89
all 3850
imp 3851 89
+ 597 112
= 3853 765
imp 2374 1272
imp 3855 89
imp 3856 89
imp 1777 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3852 3874
imp 3875 89
imp 3848 3876
imp 3877 89
imp 3878 191
imp 3847 3879
= 1989 17
imp 3881 89
all 3882
imp 3883 89
imp 3884 191
= 25 590
imp 3886 89
all 3887
imp 3888 89
= 1177 798
imp 2023 1275
imp 3891 89
imp 3892 89
imp 3890 3893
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
imp 3904 89
all 3905
imp 3906 89
imp 3889 3907
imp 3908 89
imp 3885 3909
imp 3910 89
imp 3911 191
imp 3884 3912
all 3913
spec 1300 112 1825
spec 3914 17 3915
spec 3880 1 3916
mp 1305 3917 1825
mp 1427 3918 1825
refl 1
law 3920
subst 3843 1 0 3919 3921
spec 3880 5 3916
mp 1305 3923 1825
mp 1402 3924 1825
subst 3842 0 1 3922 3925
mp 104 1825 3926
intro 3927
mp 2502 3841 3928
intro 3929
dne 3930
intro 3931
intro 3932
gen 3933
gen 3934
gen 3935
gen 3936
mp 1433 2501 3937
intro 3938
mp 1268 1825 1825
intro 3940
intro 3941
mp 1295 1825 3942
intro 3943
dne 3944
mp 1267 3945 1825
intro 3946
intro 3947
gen 3948
gen 3949
gen 3950
mp 1301 3939 3951
intro 3952
mp 1173 1825 1825
intro 3954
intro 3955
mp 1175 1825 3956
intro 3957
dne 3958
mp 1034 3959 2244
= 2613 112
= 2614 127
* 127 112
* 3963 597
= 3964 446
* 446 127
* 3966 765
= 3967 590
* 590 446
* 3969 798
= 3970 1
= 1 597
= 2226 1050
imp 3973 89
all 3974
imp 3975 89
+ 1055 798
= 17 3977
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 3976 3982
imp 3983 89
imp 3984 89
imp 1045 3985
imp 3986 89
imp 3987 89
imp 258 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
= 2852 2118
imp 3997 89
all 3998
imp 3999 89
+ 2123 1036
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 4000 4006
imp 4007 89
imp 4008 89
imp 2115 4009
imp 4010 89
imp 4011 89
imp 258 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
= 740 2118
imp 4021 89
all 4022
imp 4023 89
+ 2123 112
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4024 4030
imp 4031 89
imp 4032 89
imp 2115 4033
imp 4034 89
imp 4035 89
imp 258 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
= 597 1
imp 4044 4045
imp 4020 4046
= 740 2772
imp 4048 89
all 4049
imp 4050 89
+ 2777 112
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 2769 4060
imp 4061 89
imp 4062 89
imp 258 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 104
imp 2925 4072
all 4073
spec 1020 1036 1825
spec 4074 590 4075
spec 4047 17 4076
mp 3996 4077 1825
mp 1075 4078 1825
refl 590
law 4080
subst 3972 590 17 4079 4081
* 1 446
* 4083 798
= 4084 112
= 1 590
= 2097 1087
imp 4087 89
all 4088
imp 4089 89
+ 1092 765
= 17 4091
imp 4092 89
all 4093
imp 4094 89
imp 4095 89
imp 4090 4096
imp 4097 89
imp 4098 89
imp 1083 4099
imp 4100 89
imp 4101 89
imp 258 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
= 740 1050
imp 4111 89
all 4112
imp 4113 89
+ 1055 112
= 17 4115
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4114 4120
imp 4121 89
imp 4122 89
imp 1045 4123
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
= 590 1
imp 4134 4135
imp 3996 4136
imp 4044 104
imp 2821 4138
all 4139
spec 1020 798 1825
spec 4140 446 4141
spec 4137 5 4142
mp 4110 4143 1825
mp 1112 4144 1825
refl 446
law 4146
subst 4086 446 5 4145 4147
* 70 798
= 4149 112
= 1 446
= 1023 1323
imp 4152 89
all 4153
imp 4154 89
+ 1328 597
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4155 4161
imp 4162 89
imp 4163 89
imp 1320 4164
imp 4165 89
imp 4166 89
imp 258 4167
imp 4168 89
imp 4169 89
all 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
= 2097 1752
imp 4176 89
all 4177
imp 4178 89
+ 1757 765
= 17 4180
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
imp 4179 4185
imp 4186 89
imp 4187 89
imp 1749 4188
imp 4189 89
imp 4190 89
imp 258 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 4196 89
all 4197
imp 4198 89
= 740 1752
imp 4200 89
all 4201
imp 4202 89
+ 1757 112
= 17 4204
imp 4205 89
all 4206
imp 4207 89
imp 4208 89
imp 4203 4209
imp 4210 89
imp 4211 89
imp 1749 4212
imp 4213 89
imp 4214 89
imp 258 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
= 446 1
imp 4223 4224
imp 4199 4225
= 740 1087
imp 4227 89
all 4228
imp 4229 89
+ 1092 112
= 17 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
imp 4230 4236
imp 4237 89
imp 4238 89
imp 1083 4239
imp 4240 89
imp 4241 89
imp 258 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 89
all 4248
imp 4249 89
imp 4250 104
imp 1112 4251
all 4252
spec 1020 597 1825
spec 4253 127 4254
spec 4226 1 4255
mp 4175 4256 1825
imp 589 297
all 4258
all 4259
* 380 5
s 4261
= 637 4262
imp 4263 89
all 4264
imp 4265 89
* 1 4262
+ 4267 127
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4266 4273
imp 4274 89
imp 4275 89
imp 4260 4276
imp 4277 89
imp 4278 89
imp 258 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
+ 798 597
= 1035 4288
+ 1 127
+ 1 765
= 4290 4291
= 127 765
imp 4292 4293
+ 1 446
= 4295 13
= 446 5
imp 4296 4297
all 4298
spec 46 112 1825
spec 4299 597 4300
spec 4294 798 4301
+ 1036 127
= 4303 1
+ 1036 765
= 1 4305
refl 4288
law 4307
subst 4306 4288 1036 1825 4308
subst 4304 1036 4288 4309 1825
mp 4289 4302 4310
subst 4287 112 597 4311 1825
mp 2568 4257 4312
refl 127
law 4314
subst 4151 127 1 4313 4315
subst 4150 1 127 4316 1825
subst 4085 5 446 4148 4317
subst 3971 17 590 4082 4318
intro 4319
mp 1148 1825 1825
intro 4321
intro 4322
mp 1150 1825 4323
intro 4324
dne 4325
mp 1148 4320 4326
intro 4327
intro 2468
intro 4329
mp 1150 1825 4330
intro 4331
dne 4332
mp 1146 4328 4333
intro 4334
mp 1151 1825 1825
intro 4336
intro 4337
mp 1153 1825 4338
intro 4339
dne 4340
mp 1151 4335 4341
intro 4342
mp 1112 1825 1825
intro 4344
intro 4345
mp 1153 1825 4346
intro 4347
dne 4348
mp 1112 4343 4349
intro 4350
mp 1154 1825 1825
intro 4352
intro 4353
mp 1156 1825 4354
intro 4355
dne 4356
mp 1154 4351 4357
intro 4358
mp 1075 1825 1825
intro 4360
intro 4361
mp 1156 1825 4362
intro 4363
dne 4364
mp 1075 4359 4365
intro 4366
mp 1157 1825 1825
intro 4368
intro 4369
mp 1159 1825 4370
intro 4371
dne 4372
mp 1157 4367 4373
intro 4374
mp 1037 1825 1825
intro 4376
intro 4377
mp 1159 1825 4378
intro 4379
dne 4380
mp 1037 4375 4381
intro 4382
mp 1160 4383 1825
mp 3968 1825 4384
intro 4385
gen 4386
mp 1162 1825 4387
intro 4388
dne 4389
mp 3965 1825 4390
intro 4391
gen 4392
mp 1165 1825 4393
intro 4394
dne 4395
mp 3962 1825 4396
intro 4397
gen 4398
mp 1168 1825 4399
intro 4400
dne 4401
mp 3961 1825 4402
intro 4403
gen 4404
mp 1171 3960 4405
intro 4406
dne 4407
intro 4408
intro 4409
intro 4410
intro 4411
intro 4412
gen 4413
gen 4414
gen 4415
gen 4416
gen 4417
gen 4418
gen 4419
mp 1263 3953 4420
intro 4421
= 169 1022
imp 4423 89
all 4424
imp 4425 89
imp 4426 297
all 4427
all 4428
s 638
* 4430 5
s 4431
= 637 4432
imp 4433 89
all 4434
imp 4435 89
* 1 4432
+ 4437 127
= 17 4438
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
imp 4436 4443
imp 4444 89
imp 4445 89
imp 4429 4446
imp 4447 89
imp 4448 89
imp 258 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
= 740 4432
imp 4458 89
all 4459
imp 4460 89
+ 4437 112
= 17 4462
imp 4463 89
all 4464
imp 4465 89
imp 4466 89
imp 4461 4467
imp 4468 89
imp 4469 89
imp 4429 4470
imp 4471 89
imp 4472 89
imp 258 4473
imp 4474 89
imp 4475 89
all 4476
imp 4477 89
imp 4478 89
all 4479
imp 4480 89
imp 4481 104
imp 4457 4482
all 4483
all 4484
imp 1020 4485
all 4486
imp 917 104
imp 1511 4488
all 4489
all 4490
ind 1020
spec 919 1 1825
mp 917 4493 1825
subst 3843 1 51 4494 3921
spec 919 5 1825
mp 1511 4496 1825
subst 3842 51 1 4495 4497
intro 4498
intro 4499
gen 4500
gen 4501
mp 4491 4492 4502
= 17 385
imp 4504 89
imp 1146 4505
imp 4506 89
imp 4507 89
all 4508
= 169 1222
imp 4510 89
all 4511
imp 4512 89
imp 4513 297
all 4514
all 4515
s 848
* 4517 5
s 4518
= 740 4519
imp 4520 89
all 4521
imp 4522 89
* 1 4519
+ 4524 112
= 17 4525
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
imp 4523 4530
imp 4531 89
imp 4532 89
imp 4516 4533
imp 4534 89
imp 4535 89
imp 258 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
= 5 646
imp 4545 89
imp 1950 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4544 4551
spec 988 17 1825
spec 4552 5 4553
mp 4457 4554 1825
= 17 646
imp 4556 89
imp 1950 4557
imp 4558 89
imp 4559 89
all 4560
= 637 4519
imp 4562 89
all 4563
imp 4564 89
+ 4524 127
= 17 4566
imp 4567 89
all 4568
imp 4569 89
imp 4570 89
imp 4565 4571
imp 4572 89
imp 4573 89
imp 4516 4574
imp 4575 89
imp 4576 89
imp 258 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
= 169 1187
imp 4586 89
all 4587
imp 4588 89
imp 4589 297
all 4590
all 4591
s 1022
* 4593 5
s 4594
= 740 4595
imp 4596 89
all 4597
imp 4598 89
* 1 4595
+ 4600 112
= 17 4601
imp 4602 89
all 4603
imp 4604 89
imp 4605 89
imp 4599 4606
imp 4607 89
imp 4608 89
imp 4592 4609
imp 4610 89
imp 4611 89
imp 258 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
* 638 1
= 5 4621
imp 4622 89
imp 2398 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4620 4628
spec 988 112 1825
spec 4629 5 4630
mp 4585 4631 1825
* 638 17
= 4633 1
= 1 112
mp 4556 1825 1825
intro 4636
intro 4637
mp 4558 1825 4638
intro 4639
dne 4640
refl 17
law 4642
subst 4635 17 646 4641 4643
= 4633 4621
imp 2398 3842
imp 1572 4646
imp 2300 104
imp 1372 4648
all 4649
spec 4650 5 1825
spec 4647 1 4651
= 112 643
imp 4653 89
imp 2722 4654
mp 2722 1825 1825
intro 4656
intro 4657
mp 4655 1825 4658
intro 4659
dne 4660
mp 2722 4652 4661
mp 1950 1825 1825
intro 4663
intro 4664
mp 4558 1825 4665
intro 4666
dne 4667
mp 1950 4662 4668
refl 643
law 4670
subst 4645 5 1 4669 4671
subst 4634 646 17 4644 4672
mp 4653 1825 1825
intro 4674
intro 4675
mp 4655 1825 4676
intro 4677
dne 4678
subst 2612 643 17 4673 4679
mp 2519 1825 4680
intro 4681
gen 4682
mp 4561 4632 4683
intro 4684
dne 4685
mp 37 1825 4686
intro 4687
gen 4688
mp 4509 4555 4689
intro 4690
dne 4691
intro 4692
intro 4693
gen 4694
gen 4695
intro 4696
gen 4697
mp 4487 4503 4698
mp 1021 4422 4699
intro 4700
imp 944 326
all 4702
imp 991 4703
all 4704
imp 917 326
all 4706
ind 991
spec 317 0 1825
subst 326 51 1 4495 4709
intro 4710
gen 4711
mp 4707 4708 4712
= 5 385
imp 4714 89
imp 1146 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4481 4720
spec 988 5 1825
spec 4721 1 4722
mp 944 4723 1825
= 1 17
refl 5
law 4726
subst 4725 5 979 1825 4727
= 313 380
imp 4729 89
all 4730
imp 4731 89
= 313 636
imp 4733 89
all 4734
imp 4735 89
= 313 643
imp 4737 89
all 4738
imp 4739 89
imp 326 4740
imp 4736 4741
spec 333 168 1825
spec 4742 1 4743
spec 317 17 1825
mp 4732 4744 4745
imp 1146 326
spec 4747 1 1825
mp 978 4748 1825
mp 326 4746 4749
subst 326 979 5 4728 4750
intro 4751
mp 980 1825 1825
intro 4753
intro 4754
mp 982 1825 4755
intro 4756
dne 4757
mp 980 4752 4758
intro 4759
mp 978 1825 1825
intro 4761
intro 4762
mp 982 1825 4763
intro 4764
dne 4765
mp 978 4760 4766
intro 4767
mp 983 4768 1825
mp 322 1825 4769
intro 4770
gen 4771
mp 985 4724 4772
intro 4773
dne 4774
intro 4775
gen 4776
intro 4777
gen 4778
mp 4705 4713 4779
mp 992 4701 4780
intro 4781
imp 4509 89
= 112 646
imp 4784 89
imp 1950 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
s 4633
= 7 4791
imp 4792 89
all 4793
imp 4794 89
* 1 4791
+ 4796 5
= 112 4797
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
imp 4795 4802
imp 4803 89
imp 4804 89
all 4805
= 446 270
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
imp 268 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
all 4816
spec 417 5 1825
spec 4817 1 4818
spec 415 112 4819
= 127 4621
imp 4821 89
imp 2398 4822
imp 4823 89
imp 4824 89
all 4825
imp 4826 89
spec 4825 1 1825
= 127 251
imp 4829 89
all 4830
imp 4831 89
imp 4832 89
imp 249 4833
imp 4834 89
= 590 270
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 268 4840
imp 4841 89
= 590 289
imp 4843 89
all 4844
imp 4845 89
imp 4846 89
imp 287 4847
imp 4848 89
imp 4842 4849
imp 1116 4850
all 4851
all 4852
= 169 1121
imp 4854 89
all 4855
imp 4856 89
+ 1126 17
= 127 4858
imp 4859 89
all 4860
imp 4861 89
imp 4862 89
imp 4857 4863
imp 4864 89
imp 4865 89
imp 4853 4866
imp 4867 89
imp 4868 89
imp 4835 4869
imp 4870 89
imp 4871 89
all 4872
imp 4873 89
spec 1948 17 1825
* 51 17
s 4876
= 243 4877
imp 4878 89
all 4879
imp 4880 89
* 1 4877
+ 4882 51
= 112 4883
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
imp 4881 4888
imp 4889 89
* 281 127
s 4891
= 280 4892
imp 4893 89
all 4894
imp 4895 89
* 1 4892
+ 4897 278
= 446 4898
imp 4899 89
all 4900
imp 4901 89
imp 4902 89
imp 4896 4903
imp 4904 89
imp 822 4905
imp 948 4906
all 4907
all 4908
imp 4909 4805
imp 4910 89
imp 4911 89
imp 4890 4912
imp 4913 89
spec 4872 5 1825
mp 4890 1825 1825
= 740 1222
imp 4917 89
all 4918
imp 4919 89
= 7 462
imp 4921 89
all 4922
imp 4923 89
* 1 462
+ 4925 5
= 590 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4924 4931
imp 4932 89
+ 4262 1
s 380
* 4935 446
s 4936
= 4934 4937
imp 4938 89
all 4939
imp 4940 89
* 1 4937
+ 4942 4261
= 590 4943
imp 4944 89
all 4945
imp 4946 89
imp 4947 89
imp 4941 4948
imp 4949 89
imp 4933 4950
imp 4920 4951
* 281 590
s 4953
= 280 4954
imp 4955 89
all 4956
imp 4957 89
* 1 4954
+ 4959 278
= 597 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4958 4965
imp 4966 89
imp 606 4967
imp 4589 4968
all 4969
spec 4970 5 1825
spec 4952 1 4971
= 2215 1022
imp 4973 89
all 4974
imp 4975 89
= 740 765
imp 4977 89
all 4978
imp 4979 89
= 2755 5
imp 4981 89
all 4982
imp 4983 89
= 740 5
imp 4985 89
all 4986
imp 4987 89
imp 4984 4988
imp 4980 4989
= 637 17
imp 4991 89
all 4992
imp 4993 89
= 637 5
imp 4995 89
all 4996
imp 4997 89
imp 108 4998
imp 4994 4999
all 5000
spec 125 6 1825
spec 5001 590 5002
spec 4990 848 5003
mp 948 5004 1825
spec 102 590 1825
mp 4976 5005 5006
mp 4426 4972 5007
mp 822 5008 1825
intro 5009
intro 5010
gen 5011
gen 5012
mp 4909 1825 5013
mp 4804 5014 1825
intro 5015
mp 4911 4916 5016
intro 5017
mp 4914 4915 5018
intro 5019
mp 4874 4875 5020
intro 5021
mp 1950 1825 5022
+ 953 1
* 4430 17
s 5025
= 5024 5026
imp 5027 89
all 5028
imp 5029 89
* 1 5026
+ 5031 952
= 112 5032
imp 5033 89
all 5034
imp 5035 89
imp 5036 89
imp 5030 5037
imp 5038 89
= 637 5026
imp 5040 89
all 5041
imp 5042 89
+ 5031 127
= 112 5044
imp 5045 89
all 5046
imp 5047 89
imp 5048 89
imp 5043 5049
imp 5050 89
* 4517 112
s 5052
= 1046 5053
imp 5054 89
all 5055
imp 5056 89
* 1 5053
+ 5058 446
= 127 5059
imp 5060 89
all 5061
imp 5062 89
imp 5063 89
imp 5057 5064
imp 5065 89
= 7 5053
imp 5067 89
all 5068
imp 5069 89
+ 5058 5
= 127 5071
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
imp 5070 5076
imp 5077 89
imp 5078 2612
imp 5066 5079
* 4593 127
s 5081
= 169 5082
imp 5083 89
all 5084
imp 5085 89
* 1 5082
+ 5087 17
= 446 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
imp 5086 5093
imp 5094 89
= 7 5082
imp 5096 89
all 5097
imp 5098 89
+ 5087 5
= 446 5100
imp 5101 89
all 5102
imp 5103 89
imp 5104 89
imp 5099 5105
imp 5106 89
imp 5107 104
imp 5095 5108
all 5109
= 169 462
imp 5111 89
all 5112
imp 5113 89
+ 4925 17
= 590 5115
imp 5116 89
all 5117
imp 5118 89
imp 5119 89
imp 5114 5120
imp 5121 89
imp 4933 104
imp 5122 5123
all 5124
all 5125
= 597 540
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
imp 538 5131
imp 5132 89
= 597 692
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
imp 691 5138
imp 5139 89
imp 5140 104
imp 5133 5141
all 5142
all 5143
all 5144
spec 705 17 1825
spec 5145 5 5146
spec 5126 636 5147
spec 5110 112 5148
spec 5080 646 5149
mp 5051 5150 1825
= 1046 638
imp 5152 89
all 5153
imp 5154 89
= 1989 848
imp 5156 89
all 5157
imp 5158 89
* 848 112
s 5160
= 7 5161
imp 5162 89
all 5163
imp 5164 89
* 1 5161
+ 5166 5
= 127 5167
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
imp 5165 5172
imp 5173 89
+ 1121 1
= 5175 5053
imp 5176 89
all 5177
imp 5178 89
+ 5058 1120
= 127 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5174 5187
imp 5159 5188
imp 4426 4906
all 5190
spec 5191 127 1825
spec 5189 1 5192
spec 92 636 1825
mp 5155 5193 5194
mp 4804 5195 1825
mp 5039 5151 5196
mp 4784 5023 5197
intro 5198
mp 4787 4828 5199
intro 5200
mp 4827 1825 5201
intro 5202
gen 5203
mp 4806 4820 5204
intro 5205
dne 5206
intro 5207
mp 932 1825 1825
intro 5209
intro 5210
mp 934 1825 5211
intro 5212
dne 5213
mp 932 5208 5214
intro 5215
mp 855 1825 1825
intro 5217
intro 5218
mp 934 1825 5219
intro 5220
dne 5221
mp 855 5216 5222
intro 5223
mp 935 1825 1825
intro 5225
intro 5226
mp 937 1825 5227
intro 5228
dne 5229
mp 935 5224 5230
intro 5231
mp 258 1825 1825
intro 5233
intro 5234
mp 937 1825 5235
intro 5236
dne 5237
mp 258 5232 5238
intro 5239
mp 938 5240 1825
mp 4790 1825 5241
intro 5242
gen 5243
mp 940 1825 5244
intro 5245
dne 5246
mp 4783 1825 5247
intro 5248
gen 5249
mp 943 1825 5250
intro 5251
dne 5252
intro 5253
gen 5254
gen 5255
mp 989 4782 5256
intro 5257
= 5 51
= 17 51
= 637 4877
imp 5261 89
all 5262
imp 5263 89
+ 4882 127
= 112 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
= 7 4877
imp 5273 89
all 5274
imp 5275 89
+ 4882 5
= 112 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
imp 5276 5282
imp 5283 89
= 112 1
imp 5284 5285
imp 5272 5286
* 51 112
s 5288
= 169 5289
imp 5290 89
all 5291
imp 5292 89
* 1 5289
+ 5294 17
= 127 5295
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
imp 5293 5300
imp 5301 89
= 7 5289
imp 5303 89
all 5304
imp 5305 89
+ 5294 5
= 127 5307
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 5306 5312
imp 5313 89
imp 5314 104
imp 5302 5315
all 5316
= 590 540
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
imp 538 5322
imp 5323 89
= 590 692
imp 5325 89
all 5326
imp 5327 89
imp 5328 89
imp 691 5329
imp 5330 89
imp 5331 104
imp 5324 5332
all 5333
all 5334
all 5335
spec 705 5 1825
spec 5336 1 5337
spec 703 0 5338
spec 5317 17 5339
spec 5287 51 5340
mp 905 5341 1825
mp 258 5342 1825
intro 5343
mp 905 1825 1825
intro 5345
intro 5346
mp 907 1825 5347
intro 5348
dne 5349
mp 905 5344 5350
intro 5351
mp 300 1825 1825
intro 5353
intro 5354
mp 907 1825 5355
intro 5356
dne 5357
mp 300 5352 5358
intro 5359
mp 908 1825 1825
intro 5361
intro 5362
mp 910 1825 5363
intro 5364
dne 5365
mp 908 5360 5366
intro 5367
mp 910 1825 5235
intro 5369
dne 5370
mp 258 5368 5371
intro 5372
mp 911 5373 1825
mp 5260 1825 5374
intro 5375
gen 5376
mp 913 1825 5377
intro 5378
dne 5379
mp 5259 1825 5380
intro 5381
gen 5382
mp 916 1825 5383
intro 5384
dne 5385
intro 5386
gen 5387
mp 920 5258 5388
intro 5389
imp 944 89
all 5391
imp 5392 89
imp 892 5393
all 5394
imp 917 89
all 5396
imp 5397 89
ind 892
spec 5396 51 1825
mp 312 5400 1825
intro 5401
mp 5398 5399 5402
imp 4481 89
all 5404
imp 5405 89
spec 5404 58 1825
* 638 112
s 5408
+ 5409 1
= 5410 4432
imp 5411 89
all 5412
imp 5413 89
+ 4437 5408
= 17 5415
imp 5416 89
all 5417
imp 5418 89
imp 5419 89
imp 5414 5420
imp 5421 89
imp 5422 89
imp 4429 5423
imp 5424 89
imp 5425 89
imp 258 5426
imp 5427 89
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
all 5432
imp 5433 89
imp 978 5434
spec 888 5 1825
spec 5435 1 5436
mp 847 5437 1825
mp 886 5407 5438
intro 5439
mp 5406 1825 5440
intro 5441
gen 5442
mp 891 1825 5443
intro 5444
dne 5445
intro 5446
gen 5447
mp 5395 5403 5448
mp 893 5390 5449
intro 5450
* 638 127
s 5452
+ 5453 1
= 5454 4432
imp 5455 89
all 5456
imp 5457 89
+ 4437 5452
= 17 5459
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
imp 5458 5464
imp 5465 89
imp 5466 89
imp 4429 5467
imp 5468 89
imp 5469 89
imp 258 5470
imp 5471 89
imp 5472 89
all 5473
imp 5474 89
imp 5475 89
all 5476
imp 5477 89
* 848 446
s 5479
+ 5480 1
= 5481 4519
imp 5482 89
all 5483
imp 5484 89
+ 4524 5479
= 17 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5485 5491
imp 5492 89
imp 5493 89
imp 4516 5494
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
= 7 459
imp 5506 89
all 5507
imp 5508 89
* 1 459
+ 5510 5
= 590 5511
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
imp 5509 5516
imp 5517 89
imp 5518 277
imp 4513 5519
all 5520
all 5521
imp 5522 89
imp 5493 5523
imp 5524 89
imp 5525 89
all 5526
imp 5527 89
imp 5528 89
all 5529
imp 606 277
imp 4589 5531
all 5532
all 5533
imp 5534 89
imp 4608 5535
imp 5536 89
imp 5537 89
all 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
* 380 17
= 798 767
imp 5545 89
all 5546
imp 5547 89
imp 5548 89
imp 764 5549
imp 5550 89
imp 5551 277
imp 758 5552
all 5553
all 5554
imp 5555 89
imp 754 5556
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
all 5564
all 5565
spec 790 5 1825
spec 5566 1 5567
spec 788 380 5568
spec 5543 5544 5569
* 1022 590
s 5571
+ 5572 1
= 5573 4595
imp 5574 89
all 5575
imp 5576 89
+ 4600 5571
= 17 5578
imp 5579 89
all 5580
imp 5581 89
imp 5582 89
imp 5577 5583
imp 5584 89
imp 5585 89
imp 4592 5586
imp 5587 89
imp 5588 89
imp 258 5589
imp 5590 89
imp 5591 89
all 5592
imp 5593 89
imp 5594 89
all 5595
imp 5596 89
= 169 1321
imp 5598 89
all 5599
imp 5600 89
imp 5601 297
all 5602
all 5603
* 1222 597
s 5605
+ 5606 1
s 1222
* 5608 5
s 5609
= 5607 5610
imp 5611 89
all 5612
imp 5613 89
* 1 5610
+ 5615 5605
= 17 5616
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
imp 5614 5621
imp 5622 89
imp 5623 89
imp 5604 5624
imp 5625 89
imp 5626 89
imp 258 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
= 112 251
imp 5636 89
all 5637
imp 5638 89
imp 5639 89
imp 249 5640
imp 5641 89
= 446 289
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 287 5647
imp 5648 89
imp 4813 5649
imp 4589 5650
all 5651
all 5652
= 112 5578
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
imp 5577 5658
imp 5659 89
imp 5660 89
imp 5653 5661
imp 5662 89
imp 5663 89
imp 5642 5664
imp 5665 89
imp 5666 89
all 5667
imp 5668 89
spec 5633 5 1825
spec 5667 1 1825
= 243 5289
imp 5672 89
all 5673
imp 5674 89
+ 5294 51
= 127 5676
imp 5677 89
all 5678
imp 5679 89
imp 5680 89
imp 5675 5681
imp 5682 89
= 313 848
imp 5684 89
all 5685
imp 5686 89
= 313 1022
imp 5688 89
all 5689
imp 5690 89
* 51 127
s 5692
= 7 5693
imp 5694 89
all 5695
imp 5696 89
* 1 5693
+ 5698 5
= 446 5699
imp 5700 89
all 5701
imp 5702 89
imp 5703 89
imp 5697 5704
imp 5705 89
imp 5706 5284
imp 5691 5707
spec 5521 0 1825
spec 5708 51 5709
spec 317 446 1825
mp 5687 5710 5711
mp 5683 5712 1825
mp 258 1825 5713
= 5 597
imp 5715 89
* 281 446
s 5717
= 280 5718
imp 5719 89
all 5720
imp 5721 89
* 1 5718
+ 5723 278
= 590 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5722 5729
imp 5730 89
+ 281 1
= 5732 1222
imp 5733 89
all 5734
imp 5735 89
+ 4935 1
= 5737 1187
imp 5738 89
all 5739
imp 5740 89
* 4935 590
s 5742
= 7 5743
imp 5744 89
all 5745
imp 5746 89
* 1 5743
+ 5748 5
= 597 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5747 5754
imp 5755 89
* 4935 127
s 5757
= 7 5758
imp 5759 89
all 5760
imp 5761 89
* 1 5758
+ 5763 5
= 446 5764
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 5762 5769
imp 5770 89
imp 5756 5771
imp 5741 5772
imp 774 5518
imp 5601 5774
all 5775
spec 5776 6 1825
spec 5773 58 5777
= 5737 6
imp 5779 89
all 5780
imp 5781 89
imp 4988 5782
spec 175 6 1825
spec 5783 597 5784
mp 1116 5785 1825
mp 5736 5778 5786
= 740 798
imp 5788 89
all 5789
imp 5790 89
* 380 590
s 5792
= 7 5793
imp 5794 89
all 5795
imp 5796 89
* 1 5793
+ 5798 5
= 597 5799
imp 5800 89
all 5801
imp 5802 89
imp 5803 89
imp 5797 5804
imp 5805 89
= 4934 5743
imp 5807 89
all 5808
imp 5809 89
+ 5748 4261
= 597 5811
imp 5812 89
all 5813
imp 5814 89
imp 5815 89
imp 5810 5816
imp 5817 89
imp 5806 5818
imp 5791 5819
* 281 597
s 5821
= 280 5822
imp 5823 89
all 5824
imp 5825 89
* 1 5822
+ 5827 278
= 765 5828
imp 5829 89
all 5830
imp 5831 89
imp 5832 89
imp 5826 5833
imp 5834 89
imp 774 5835
imp 1218 5836
all 5837
spec 5838 5 1825
spec 5820 1 5839
mp 1116 5840 1825
all 5776
= 169 1750
imp 5843 89
all 5844
imp 5845 89
imp 5846 808
all 5847
all 5848
= 740 1187
imp 5850 89
all 5851
imp 5852 89
imp 699 5806
imp 5853 5854
imp 5849 5855
= 169 1085
imp 5857 89
all 5858
imp 5859 89
* 168 798
s 5861
= 7 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5
= 1036 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 774
imp 5860 5876
all 5877
all 5878
imp 5518 774
imp 5601 5880
imp 5879 5881
all 5882
* 168 1036
s 5884
= 7 5885
imp 5886 89
all 5887
imp 5888 89
* 1 5885
+ 5890 5
= 1179 5891
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
imp 5889 5896
imp 5897 89
imp 5898 807
imp 589 5899
all 5900
all 5901
imp 606 807
imp 815 5903
imp 5902 5904
all 5905
all 5906
* 168 1179
s 5908
= 7 5909
imp 5910 89
all 5911
imp 5912 89
* 1 5909
+ 5914 5
= 1084 5915
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
imp 5913 5920
imp 5921 89
= 1036 599
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 596 5927
imp 5928 89
imp 5922 5929
imp 589 5930
all 5931
all 5932
= 765 718
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 716 5938
imp 5939 89
imp 5940 5875
imp 815 5941
imp 5933 5942
all 5943
all 5944
all 5945
* 168 1084
s 5947
= 7 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 5
= 1047 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 5961 606
imp 589 5962
all 5963
all 5964
imp 822 5898
imp 815 5966
imp 5965 5967
all 5968
all 5969
all 5970
all 5971
= 1076 800
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
imp 797 5977
imp 5978 89
imp 5979 606
imp 589 5980
all 5981
all 5982
= 1084 599
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
imp 596 5988
imp 5989 89
imp 822 5990
imp 815 5991
imp 5983 5992
all 5993
all 5994
all 5995
all 5996
all 5997
spec 831 446 1825
spec 5998 127 5999
spec 5972 112 6000
spec 5946 17 6001
spec 5907 1022 6002
spec 5883 5 6003
spec 5856 1 6004
mp 5842 6005 1825
mp 4513 6006 1825
mp 277 6007 1825
mp 5518 5841 6008
mp 5731 5787 6009
intro 6010
= 25 765
imp 6012 89
all 6013
imp 6014 89
imp 3842 89
imp 6016 4988
imp 121 6017
spec 210 5 1825
spec 6018 597 6019
= 740 6
imp 6021 89
all 6022
imp 6023 89
imp 6024 121
spec 349 5 1825
spec 6025 597 6026
mp 4513 6027 1825
mp 6015 6020 6028
mp 5716 6029 1825
mp 1116 6011 6030
mp 296 1825 6031
intro 6032
* 6 17
s 6034
+ 6035 1
s 6
* 6037 127
s 6038
= 6036 6039
imp 6040 89
all 6041
imp 6042 89
* 1 6039
+ 6044 6034
= 446 6045
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
imp 6043 6050
imp 6051 89
subst 4725 5 597 1825 4727
+ 1189 1
s 1187
* 6055 127
s 6056
= 6054 6057
imp 6058 89
all 6059
imp 6060 89
* 1 6057
+ 6062 1188
= 446 6063
imp 6064 89
all 6065
imp 6066 89
imp 6067 89
imp 6061 6068
imp 6069 89
* 1222 112
s 6071
= 7 6072
imp 6073 89
all 6074
imp 6075 89
* 1 6072
+ 6077 5
= 127 6078
imp 6079 89
all 6080
imp 6081 89
imp 6082 89
imp 6076 6083
imp 6084 89
= 1023 6072
imp 6086 89
all 6087
imp 6088 89
+ 6077 597
= 127 6090
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 6089 6095
imp 6096 89
* 1187 127
s 6098
= 2097 6099
imp 6100 89
all 6101
imp 6102 89
* 1 6099
+ 6104 765
= 446 6105
imp 6106 89
all 6107
imp 6108 89
imp 6109 89
imp 6103 6110
imp 6111 89
= 7 6099
imp 6113 89
all 6114
imp 6115 89
+ 6104 5
= 446 6117
imp 6118 89
all 6119
imp 6120 89
imp 6121 89
imp 6116 6122
imp 6123 89
imp 6124 4045
imp 6112 6125
* 1321 446
s 6127
= 169 6128
imp 6129 89
all 6130
imp 6131 89
* 1 6128
+ 6133 17
= 590 6134
imp 6135 89
all 6136
imp 6137 89
imp 6138 89
imp 6132 6139
imp 6140 89
= 7 6128
imp 6142 89
all 6143
imp 6144 89
+ 6133 5
= 590 6146
imp 6147 89
all 6148
imp 6149 89
imp 6150 89
imp 6145 6151
imp 6152 89
imp 6153 104
imp 6141 6154
all 6155
= 169 5793
imp 6157 89
all 6158
imp 6159 89
+ 5798 17
= 597 6161
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 6160 6166
imp 6167 89
imp 5806 104
imp 6168 6169
all 6170
all 6171
= 765 540
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 538 6177
imp 6178 89
= 765 692
imp 6180 89
all 6181
imp 6182 89
imp 6183 89
imp 691 6184
imp 6185 89
imp 6186 104
imp 6179 6187
all 6188
all 6189
all 6190
spec 705 112 1825
spec 6191 17 6192
spec 6172 597 6193
spec 6156 590 6194
spec 6126 1 6195
* 1222 446
s 6197
= 1023 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 597
= 590 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
= 2097 1222
imp 6212 89
all 6213
imp 6214 89
= 2226 1187
imp 6216 89
all 6217
imp 6218 89
* 1187 590
s 6220
= 7 6221
imp 6222 89
all 6223
imp 6224 89
* 1 6221
+ 6226 5
= 597 6227
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
imp 6234 6124
imp 6219 6235
spec 5776 597 1825
spec 6236 590 6237
spec 92 1022 1825
mp 6215 6238 6239
mp 6211 6240 1825
mp 6097 6196 6241
= 169 503
imp 6243 89
all 6244
imp 6245 89
* 1 503
+ 6247 17
= 446 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
subst 6255 5 597 1825 1825
mp 6085 6242 6256
subst 6070 590 1 6257 1825
subst 6052 597 5 6053 6258
mp 296 1825 6259
intro 6260
mp 5716 6033 6261
intro 6262
dne 6263
intro 6264
intro 6265
gen 6266
gen 6267
mp 4516 1825 6268
mp 5493 6269 1825
intro 6270
mp 5496 5714 6271
intro 6272
mp 5499 5671 6273
intro 6274
mp 5669 5670 6275
intro 6276
intro 6277
mp 5522 1825 1825
intro 6279
intro 6280
mp 5524 1825 6281
intro 6282
dne 6283
mp 5522 6278 6284
intro 6285
mp 5493 1825 1825
intro 6287
intro 6288
mp 5524 1825 6289
intro 6290
dne 6291
mp 5493 6286 6292
intro 6293
mp 5525 6294 1825
mp 5635 1825 6295
intro 6296
gen 6297
mp 5527 1825 6298
intro 6299
dne 6300
mp 5597 1825 6301
intro 6302
gen 6303
mp 5530 5570 6304
intro 6305
dne 6306
intro 6307
mp 754 1825 1825
intro 6309
intro 6310
mp 837 1825 6311
intro 6312
dne 6313
mp 754 6308 6314
intro 6315
mp 835 1825 1825
intro 6317
intro 6318
mp 837 1825 6319
intro 6320
dne 6321
mp 835 6316 6322
intro 6323
mp 838 1825 1825
intro 6325
intro 6326
mp 840 1825 6327
intro 6328
dne 6329
mp 838 6324 6330
intro 6331
mp 840 1825 5235
intro 6333
dne 6334
mp 258 6332 6335
intro 6336
mp 841 6337 1825
mp 5505 1825 6338
intro 6339
gen 6340
mp 843 1825 6341
intro 6342
dne 6343
mp 5478 1825 6344
intro 6345
gen 6346
mp 846 1825 6347
intro 6348
dne 6349
intro 6350
gen 6351
gen 6352
mp 889 5451 6353
intro 6354
* 380 597
s 6356
= 7 6357
imp 6358 89
all 6359
imp 6360 89
* 1 6357
+ 6362 5
= 765 6363
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
imp 6361 6368
imp 6369 89
imp 6370 89
all 6371
imp 807 89
all 6373
imp 6374 89
= 1036 270
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 268 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
all 6385
spec 417 590 1825
spec 6386 446 6387
spec 6375 5 6388
= 169 6357
imp 6390 89
all 6391
imp 6392 89
+ 6362 17
= 765 6394
imp 6395 89
all 6396
imp 6397 89
imp 6398 89
imp 6393 6399
imp 6400 89
* 636 765
s 6402
= 7 6403
imp 6404 89
all 6405
imp 6406 89
* 1 6403
+ 6408 5
= 798 6409
imp 6410 89
all 6411
imp 6412 89
imp 6413 89
imp 6407 6414
imp 6415 89
* 636 590
s 6417
= 169 6418
imp 6419 89
all 6420
imp 6421 89
* 1 6418
+ 6423 17
= 597 6424
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
imp 6422 6429
imp 6430 89
= 7 6418
imp 6432 89
all 6433
imp 6434 89
+ 6423 5
= 597 6436
imp 6437 89
all 6438
imp 6439 89
imp 6440 89
imp 6435 6441
imp 6442 89
imp 6443 104
imp 6431 6444
* 638 597
s 6446
= 169 6447
imp 6448 89
all 6449
imp 6450 89
* 1 6447
+ 6452 17
= 765 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6451 6458
imp 6459 89
= 7 6447
imp 6461 89
all 6462
imp 6463 89
+ 6452 5
= 765 6465
imp 6466 89
all 6467
imp 6468 89
imp 6469 89
imp 6464 6470
imp 6471 89
imp 6472 104
imp 6460 6473
all 6474
* 380 765
s 6476
= 169 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 17
= 798 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
= 7 6477
imp 6491 89
all 6492
imp 6493 89
+ 6482 5
= 798 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6494 6500
imp 6501 89
imp 6502 104
imp 6490 6503
all 6504
all 6505
= 1036 540
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 538 6511
imp 6512 89
= 1036 692
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 691 6518
imp 6519 89
imp 6520 104
imp 6513 6521
all 6522
all 6523
all 6524
spec 705 446 1825
spec 6525 127 6526
spec 6506 17 6527
spec 6475 1 6528
spec 6445 5 6529
= 740 127
imp 6531 89
all 6532
imp 6533 89
= 637 446
imp 6535 89
all 6536
imp 6537 89
imp 6416 6443
imp 6538 6539
imp 758 5876
all 6541
spec 6542 17 1825
spec 6540 1 6543
mp 6534 6544 1825
mp 6370 6545 1825
mp 4933 6530 6546
mp 5122 6547 1825
subst 6416 1 5 6548 1825
mp 6401 1825 6549
intro 6550
gen 6551
mp 6372 6389 6552
intro 6553
dne 6554
intro 6555
intro 6556
intro 6557
gen 6558
gen 6559
gen 6560
gen 6561
gen 6562
gen 6563
gen 6564
mp 832 6355 6565
intro 6566
imp 445 365
imp 326 6568
all 6569
+ 446 17
+ 6571 1
= 6572 5
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
imp 6579 89
imp 326 6580
imp 6581 89
imp 6582 89
all 6583
+ 1312 1
= 6585 5
imp 6586 89
all 6587
imp 6588 89
imp 6589 89
imp 368 6590
imp 6591 89
imp 6592 89
imp 326 6593
imp 6594 89
imp 6595 89
all 6596
imp 6597 89
spec 378 113 1825
spec 6598 5 6599
imp 807 277
imp 948 6601
all 6602
all 6603
imp 6604 89
imp 1004 6605
imp 6606 89
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
all 6611
imp 6612 89
imp 774 725
imp 758 6614
all 6615
all 6616
imp 6617 89
all 6618
+ 446 1
= 6620 5
imp 6621 89
all 6622
imp 6623 89
imp 2511 365
imp 326 6625
all 6626
= 1030 5
imp 6628 89
all 6629
imp 6630 89
imp 807 725
imp 948 6632
all 6633
all 6634
imp 6635 89
all 6636
imp 6637 89
imp 6631 6638
imp 6627 6639
imp 326 6640
imp 5875 725
imp 589 6642
all 6643
all 6644
imp 6645 89
all 6646
imp 6647 89
imp 2219 6648
imp 368 6649
imp 326 6650
all 6651
= 1179 599
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 596 6657
imp 6658 89
imp 6659 725
imp 589 6660
all 6661
all 6662
imp 6663 89
all 6664
imp 6665 89
imp 4984 6666
imp 368 6667
imp 326 6668
all 6669
all 6670
spec 738 127 1825
spec 6671 112 6672
spec 6652 17 6673
spec 6641 1 6674
mp 326 6675 1825
mp 6570 6676 1825
= 6620 6571
imp 6678 89
all 6679
imp 6680 89
= 1030 1312
imp 6682 89
all 6683
imp 6684 89
imp 6589 6631
imp 6685 6686
= 2215 17
imp 6688 89
all 6689
imp 6690 89
imp 108 2219
imp 6691 6692
all 6693
+ 127 5
spec 125 127 1825
spec 6694 6695 6696
spec 6687 1 6697
= 6695 6695
spec 6679 5 1825
refl 6695
law 6701
mp 6699 6700 6702
intro 6703
mp 6681 6698 6704
mp 6576 6705 1825
mp 6624 6677 6706
imp 5875 277
imp 1116 6708
all 6709
all 6710
imp 6711 89
imp 1884 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
= 637 5409
imp 6721 89
all 6722
imp 6723 89
* 1 5409
+ 6725 127
= 5 6726
imp 6727 89
all 6728
imp 6729 89
imp 6730 89
imp 6724 6731
imp 6732 89
= 127 5511
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
imp 5509 6738
imp 6739 89
= 112 5511
imp 6741 89
all 6742
imp 6743 89
imp 6744 89
imp 5509 6745
imp 6746 89
imp 6740 6747
imp 948 6748
all 6749
all 6750
imp 6751 89
imp 6733 6752
imp 6753 89
imp 6754 89
all 6755
imp 2511 494
imp 326 6757
all 6758
= 8 590
imp 6760 89
all 6761
imp 6762 89
imp 6763 575
imp 326 6764
all 6765
* 848 127
s 6767
= 169 6768
imp 6769 89
all 6770
imp 6771 89
* 1 6768
+ 6773 17
= 5 6774
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
imp 6772 6779
imp 6780 89
= 446 599
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
imp 596 6786
imp 6787 89
imp 6788 613
imp 1116 6789
all 6790
all 6791
imp 6792 89
imp 6781 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 361 6798
imp 6766 6799
imp 571 6800
imp 361 450
imp 326 6802
all 6803
= 5 5115
imp 6805 89
all 6806
imp 6807 89
imp 6808 89
imp 5114 6809
imp 6810 89
= 590 767
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
imp 764 6816
imp 6817 89
= 112 767
imp 6819 89
all 6820
imp 6821 89
imp 6822 89
imp 764 6823
imp 6824 89
imp 6818 6825
imp 589 6826
all 6827
all 6828
imp 6829 89
imp 6811 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 445 6835
imp 6804 6836
imp 441 6837
all 6838
spec 629 1 1825
spec 628 5 6840
spec 6839 112 6841
spec 6801 17 6842
mp 322 6843 1825
mp 6759 6844 1825
= 6585 17
imp 6846 89
all 6847
imp 6848 89
= 113 1312
imp 6850 89
all 6851
imp 6852 89
= 128 2747
imp 6854 89
all 6855
imp 6856 89
+ 2747 1
= 6858 5
imp 6859 89
all 6860
imp 6861 89
imp 6862 710
imp 6857 6863
= 6620 17
imp 6865 89
all 6866
imp 6867 89
imp 108 6624
imp 6868 6869
all 6870
spec 125 17 1825
spec 6871 6571 6872
spec 6864 5 6873
+ 17 446
= 6875 6571
spec 6851 446 1825
+ 1 112
= 113 6878
spec 15 17 1825
spec 6879 446 6880
mp 6876 6877 6881
intro 6882
mp 6853 6874 6883
mp 6849 6884 1825
mp 117 6845 6885
= 1989 1462
imp 6887 89
all 6888
imp 6889 89
+ 1467 590
= 17 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
imp 5898 277
imp 1457 6899
all 6900
all 6901
imp 6902 89
imp 6898 6903
imp 6904 89
imp 6905 89
all 6906
imp 6907 89
imp 6908 89
all 6909
imp 6910 89
spec 6909 1 1825
imp 807 6747
imp 948 6913
all 6914
all 6915
imp 6916 89
imp 6733 6917
imp 6918 89
spec 6715 17 1825
mp 6733 1825 1825
= 446 5799
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 5797 6926
imp 6927 89
= 127 5799
imp 6929 89
all 6930
imp 6931 89
imp 6932 89
imp 5797 6933
imp 6934 89
imp 6928 6935
imp 4980 6936
= 446 767
imp 6938 89
all 6939
imp 6940 89
imp 6941 89
imp 764 6942
imp 6943 89
imp 6818 6944
imp 1457 6945
all 6946
spec 6947 5 1825
spec 6937 1 6948
mp 948 6949 1825
* 380 798
s 6951
= 7 6952
imp 6953 89
all 6954
imp 6955 89
* 1 6952
+ 6957 5
= 1036 6958
imp 6959 89
all 6960
imp 6961 89
imp 6962 89
imp 6956 6963
imp 6964 89
imp 6965 6928
imp 4980 6966
imp 5898 6818
imp 1457 6968
all 6969
spec 6970 5 1825
spec 6967 1 6971
mp 948 6972 1825
mp 807 6973 1825
mp 6740 6950 6974
intro 6975
intro 6976
gen 6977
gen 6978
mp 6916 6921 6979
intro 6980
mp 6919 6920 6981
intro 6982
mp 6717 6912 6983
intro 6984
intro 6985
mp 6751 1825 1825
intro 6987
intro 6988
mp 6753 1825 6989
intro 6990
dne 6991
mp 6751 6986 6992
intro 6993
intro 6921
intro 6995
mp 6753 1825 6996
intro 6997
dne 6998
mp 6733 6994 6999
intro 7000
mp 6754 7001 1825
mp 6911 1825 7002
intro 7003
gen 7004
mp 6756 6886 7005
intro 7006
dne 7007
mp 6720 1825 7008
intro 7009
gen 7010
mp 6619 6707 7011
intro 7012
dne 7013
intro 7014
mp 6576 1825 1825
intro 7016
intro 7017
mp 6578 1825 7018
intro 7019
dne 7020
mp 6576 7015 7021
intro 7022
mp 6570 1825 1825
intro 7024
intro 7025
mp 6578 1825 7026
intro 7027
dne 7028
mp 6570 7023 7029
intro 7030
mp 6579 1825 1825
intro 7032
intro 7033
mp 6581 1825 7034
intro 7035
dne 7036
mp 6579 7031 7037
intro 7038
mp 326 1825 1825
intro 7040
intro 7041
mp 6581 1825 7042
intro 7043
dne 7044
mp 326 7039 7045
intro 7046
mp 6582 7047 1825
mp 6613 1825 7048
intro 7049
gen 7050
mp 6584 6600 7051
intro 7052
dne 7053
gen 7054
gen 7055
gen 7056
gen 7057
mp 791 6567 7058
intro 7059
= 169 127
imp 7061 89
all 7062
imp 7063 89
imp 774 6747
imp 7064 7065
all 7066
all 7067
imp 7068 89
all 7069
imp 7070 89
imp 361 7071
all 7072
= 25 17
imp 7074 89
all 7075
imp 7076 89
spec 7072 5 1825
spec 92 5 1825
mp 7077 7078 7079
intro 7080
= 169 636
imp 7082 89
all 7083
imp 7084 89
imp 7085 7065
all 7086
all 7087
imp 7088 89
all 7089
imp 7090 89
imp 501 7091
imp 7072 7092
all 7093
imp 262 726
all 7095
all 7096
imp 7097 89
all 7098
imp 7099 89
imp 1547 7100
ind 7072
= 0 270
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 268 7107
imp 7108 89
imp 5518 7109
imp 262 7110
all 7111
all 7112
spec 7098 0 1825
= 169 17
imp 7115 89
all 7116
imp 7117 89
spec 181 5 1825
imp 97 4988
imp 1622 7120
spec 5001 0 5002
spec 7121 5 7122
mp 262 7123 1825
spec 97 5 1825
mp 1547 7124 7125
mp 7118 7119 7126
intro 7127
dne 7128
intro 7129
intro 7130
gen 7131
gen 7132
mp 7113 7114 7133
intro 7134
intro 7135
mp 7101 7102 7136
mp 361 1825 1825
= 169 638
imp 7139 89
all 7140
imp 7141 89
imp 807 613
imp 7142 7143
all 7144
all 7145
imp 7146 89
all 7147
imp 7148 89
imp 5806 89
all 7150
imp 774 89
all 7152
imp 7153 89
= 798 270
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 268 7159
imp 7160 89
imp 7161 89
all 7162
imp 7163 89
all 7164
spec 417 446 1825
spec 7165 127 7166
spec 7154 5 7167
imp 5875 6825
imp 852 7169
all 7170
all 7171
imp 7172 89
all 7173
imp 7174 89
* 636 446
s 7176
= 169 7177
imp 7178 89
all 7179
imp 7180 89
* 1 7177
+ 7182 17
= 5 7183
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 7181 7188
imp 7189 89
imp 6944 6825
imp 758 7191
all 7192
all 7193
imp 7194 89
imp 7190 7195
imp 7196 89
imp 7197 89
all 7198
= 313 446
imp 7200 89
all 7201
imp 7202 89
= 59 590
imp 7204 89
all 7205
imp 7206 89
imp 2511 7207
imp 326 7208
all 7209
* 638 590
s 7211
= 169 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 17
= 5 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
= 590 800
imp 7226 89
all 7227
imp 7228 89
imp 7229 89
imp 797 7230
imp 7231 89
= 112 800
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 797 7237
imp 7238 89
imp 7232 7239
imp 948 7240
all 7241
all 7242
imp 7243 89
imp 7225 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 2511 7249
imp 7210 7250
imp 7203 7251
= 313 590
imp 7253 89
all 7254
imp 7255 89
= 59 597
imp 7257 89
all 7258
imp 7259 89
imp 361 7260
imp 326 7261
all 7262
= 5 6394
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 6393 7268
imp 7269 89
= 597 5868
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 5866 7275
imp 7276 89
= 112 5868
imp 7278 89
all 7279
imp 7280 89
imp 7281 89
imp 5866 7282
imp 7283 89
imp 7277 7284
imp 589 7285
all 7286
all 7287
imp 7288 89
imp 7270 7289
imp 7290 89
imp 7291 89
all 7292
imp 7293 89
imp 6763 7294
imp 7263 7295
imp 7256 7296
all 7297
= 765 599
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 596 7303
imp 7304 89
imp 7305 613
imp 589 7306
all 7307
all 7308
imp 7309 89
imp 585 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 361 7315
imp 578 7316
imp 571 7317
all 7318
all 7319
spec 629 5 1825
spec 7320 112 7321
spec 7298 17 7322
spec 7252 1 7323
mp 441 7324 1825
= 8 597
imp 7326 89
all 7327
imp 7328 89
imp 7329 7207
imp 326 7330
spec 7331 1 1825
mp 326 7332 1825
= 128 590
imp 7334 89
all 7335
imp 7336 89
= 25 446
imp 7338 89
all 7339
imp 7340 89
imp 6624 108
imp 7341 7342
spec 125 1 1825
spec 124 112 7344
spec 7343 446 7345
mp 445 7346 1825
mp 7337 7347 1825
mp 6763 7333 7348
intro 7349
intro 7350
gen 7351
mp 453 7325 7352
= 2215 127
imp 7354 89
all 7355
imp 7356 89
imp 4984 108
imp 6015 7358
spec 124 590 7344
spec 7359 112 7360
* 636 597
s 7362
= 7 7363
imp 7364 89
all 7365
imp 7366 89
* 1 7363
+ 7368 5
= 765 7369
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 7367 7374
imp 7375 89
= 8 765
imp 7377 89
all 7378
imp 7379 89
imp 7376 7380
= 8 798
imp 7382 89
all 7383
imp 7384 89
imp 807 7385
all 7386
= 8 1036
imp 7388 89
all 7389
imp 7390 89
imp 6382 7391
all 7392
all 7393
spec 634 590 1825
spec 7394 446 7395
spec 7387 17 7396
spec 7381 1 7397
mp 5806 7398 1825
mp 7329 7361 7399
mp 7357 7400 1825
mp 445 7353 7401
imp 5898 7239
imp 4426 7403
all 7404
all 7405
imp 7406 89
all 7407
imp 7408 89
spec 7407 1 1825
= 5 446
imp 7411 89
= 740 597
imp 7413 89
all 7414
imp 7415 89
= 590 6495
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 6494 7421
imp 7422 89
= 127 6495
imp 7424 89
all 7425
imp 7426 89
imp 7427 89
imp 6494 7428
imp 7429 89
imp 7423 7430
imp 7416 7431
= 446 5868
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 5866 7437
imp 7438 89
imp 7277 7439
imp 1116 7440
all 7441
spec 7442 5 1825
spec 7432 1 7443
mp 758 7444 1825
* 380 1036
s 7446
= 7 7447
imp 7448 89
all 7449
imp 7450 89
* 1 7447
+ 7452 5
= 1179 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7451 7458
imp 7459 89
imp 7460 7423
imp 7416 7461
imp 5922 7277
imp 1116 7463
all 7464
spec 7465 5 1825
spec 7462 1 7466
mp 758 7467 1825
mp 5875 7468 1825
mp 6944 7445 7469
intro 7470
spec 6018 446 6019
spec 6025 446 6026
mp 852 7473 1825
mp 3889 7472 7474
mp 7412 7475 1825
mp 758 7471 7476
mp 6825 1825 7477
intro 7478
* 6 765
s 7480
= 169 7481
imp 7482 89
all 7483
imp 7484 89
* 1 7481
+ 7486 17
= 127 7487
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 7485 7492
imp 7493 89
subst 4725 5 446 1825 4727
* 848 798
s 7496
= 7 7497
imp 7498 89
all 7499
imp 7500 89
* 1 7497
+ 7502 5
= 1036 7503
imp 7504 89
all 7505
imp 7506 89
imp 7507 89
imp 7501 7508
imp 7509 89
* 1022 765
s 7511
= 7 7512
imp 7513 89
all 7514
imp 7515 89
* 1 7512
+ 7517 5
= 127 7518
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7516 7523
imp 7524 89
= 637 7497
imp 7526 89
all 7527
imp 7528 89
+ 7502 127
= 1036 7530
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
imp 7529 7535
imp 7536 89
* 1022 1036
s 7538
= 1046 7539
imp 7540 89
all 7541
imp 7542 89
* 1 7539
+ 7544 446
= 1179 7545
imp 7546 89
all 7547
imp 7548 89
imp 7549 89
imp 7543 7550
imp 7551 89
= 7 7539
imp 7553 89
all 7554
imp 7555 89
+ 7544 5
= 1179 7557
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 7556 7562
imp 7563 89
imp 7564 2612
imp 7552 7565
* 1222 1179
s 7567
= 169 7568
imp 7569 89
all 7570
imp 7571 89
* 1 7568
+ 7573 17
= 1084 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7572 7579
imp 7580 89
= 7 7568
imp 7582 89
all 7583
imp 7584 89
+ 7573 5
= 1084 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7585 7591
imp 7592 89
imp 7593 104
imp 7581 7594
all 7595
* 380 1084
s 7597
= 169 7598
imp 7599 89
all 7600
imp 7601 89
* 1 7598
+ 7603 17
= 1047 7604
imp 7605 89
all 7606
imp 7607 89
imp 7608 89
imp 7602 7609
imp 7610 89
= 7 7598
imp 7612 89
all 7613
imp 7614 89
+ 7603 5
= 1047 7616
imp 7617 89
all 7618
imp 7619 89
imp 7620 89
imp 7615 7621
imp 7622 89
imp 7623 104
imp 7611 7624
all 7625
all 7626
= 1076 540
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 538 7632
imp 7633 89
= 1076 692
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 691 7639
imp 7640 89
imp 7641 104
imp 7634 7642
all 7643
all 7644
all 7645
spec 705 798 1825
spec 7646 765 7647
spec 7627 446 7648
spec 7596 112 7649
spec 7566 1 7650
mp 7537 7651 1825
mp 7510 7652 1825
subst 7525 112 1 7653 1825
intro 7654
* 6 1036
s 7656
= 169 7657
imp 7658 89
all 7659
imp 7660 89
* 1 7657
+ 7662 17
= 1179 7663
imp 7664 89
all 7665
imp 7666 89
imp 7667 89
imp 7661 7668
imp 7669 89
subst 4086 446 5 7495 4147
subst 7670 5 446 7671 1825
mp 7510 7655 7672
subst 7494 446 5 7495 7673
mp 6825 1825 7674
intro 7675
mp 7412 7479 7676
intro 7677
dne 7678
intro 7679
intro 7680
gen 7681
gen 7682
mp 7172 7410 7683
intro 7684
intro 7685
mp 7194 1825 1825
intro 7687
intro 7688
mp 7196 1825 7689
intro 7690
dne 7691
mp 7194 7686 7692
intro 7693
mp 7190 1825 1825
intro 7695
intro 7696
mp 7196 1825 7697
intro 7698
dne 7699
mp 7190 7694 7700
intro 7701
mp 7197 7702 1825
mp 7409 1825 7703
intro 7704
gen 7705
mp 7199 7402 7706
intro 7707
dne 7708
mp 7175 1825 7709
intro 7710
gen 7711
mp 7151 7168 7712
intro 7713
dne 7714
mp 7149 1825 7715
intro 7716
gen 7717
mp 7070 7138 7718
intro 7719
dne 7720
intro 7721
= 25 168
imp 7723 89
all 7724
imp 7725 89
imp 186 108
imp 7726 7727
spec 124 193 7344
spec 7728 17 7729
spec 102 1 1825
mp 102 7730 7731
mp 501 7732 1825
mp 361 7722 7733
intro 7734
intro 7735
gen 7736
mp 7094 7137 7737
mp 7073 7081 7738
intro 7739
intro 7740
intro 7741
gen 7742
gen 7743
gen 7744
gen 7745
mp 739 7060 7746
intro 7747
+ 548 5
= 7749 446
imp 7750 89
all 7751
imp 7752 89
imp 7753 89
imp 691 7754
imp 7755 89
+ 548 17
= 7757 446
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 538 7762
imp 7763 89
= 740 7177
imp 7765 89
all 7766
imp 7767 89
* 7177 1
+ 7769 112
= 7770 590
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
= 7 7177
imp 7778 89
all 7779
imp 7780 89
+ 7769 5
= 7782 590
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 7781 7787
imp 7788 89
imp 7789 3842
imp 7777 7790
* 7212 1
+ 7792 17
= 7793 597
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7216 7798
imp 7799 89
= 7 7212
imp 7801 89
all 7802
imp 7803 89
+ 7792 5
= 7805 597
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
imp 7804 7810
imp 7811 89
imp 7812 104
imp 7800 7813
all 7814
= 662 765
imp 7816 89
all 7817
imp 7818 89
imp 7819 89
imp 661 7820
imp 7821 89
= 386 765
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 384 7827
imp 7828 89
imp 7829 104
imp 7822 7830
all 7831
all 7832
spec 681 127 1825
spec 7833 263 7834
spec 7815 5 7835
spec 7791 1 7836
+ 7182 5
= 590 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7781 7843
imp 7844 89
imp 7845 7789
* 592 1
+ 7847 5
= 7848 597
imp 7849 89
all 7850
imp 7851 89
imp 7852 89
imp 596 7853
imp 7854 89
imp 606 7855
all 7856
= 765 270
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
imp 268 7862
imp 7863 89
= 400 765
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
imp 268 7869
imp 7870 89
imp 7864 7871
all 7872
all 7873
spec 686 127 1825
spec 7874 112 7875
spec 7857 17 7876
spec 7846 5 7877
mp 547 7878 1825
mp 7764 7837 7879
spec 7846 1 7877
mp 699 7881 1825
mp 7756 7880 7882
intro 7883
intro 7884
gen 7885
gen 7886
gen 7887
gen 7888
gen 7889
mp 706 7748 7890
intro 7891
mp 268 1825 1825
intro 7893
intro 7894
mp 276 1825 7895
intro 7896
dne 7897
mp 268 1825 7898
mp 274 1825 1825
intro 7900
intro 7901
mp 276 1825 7902
intro 7903
dne 7904
spec 7759 1 1825
* 506 5
+ 7907 17
= 7908 1
subst 4151 127 270 1825 4315
= 7908 42
= 548 539
spec 66 264 1825
spec 7912 1 7913
refl 400
law 7915
subst 7911 399 269 7914 7916
subst 7909 270 127 7910 7917
mp 401 7906 7918
intro 7919
mp 7761 1825 7920
intro 7921
gen 7922
mp 273 7905 7923
intro 7924
dne 7925
mp 404 7899 7926
intro 7927
intro 7928
gen 7929
gen 7930
gen 7931
gen 7932
mp 687 7892 7933
intro 7934
imp 648 89
all 7936
+ 643 17
= 644 7938
= 4290 6878
imp 7940 2520
spec 4299 17 4300
spec 7941 643 7942
+ 4633 127
= 7944 1
+ 4621 112
+ 4633 112
= 7946 7947
imp 361 3842
imp 121 7949
spec 214 5 1825
spec 7950 1 7951
= 740 638
imp 7953 89
all 7954
imp 7955 89
= 637 848
imp 7957 89
all 7958
imp 7959 89
+ 952 112
= 7961 590
+ 4621 127
= 7963 590
imp 7964 204
imp 7962 7965
imp 7960 7966
= 1046 1022
imp 7968 89
all 7969
imp 7970 89
+ 1120 127
= 7972 597
* 848 1
+ 7974 446
= 7975 597
imp 7976 204
imp 7973 7977
imp 7971 7978
all 7979
= 1989 1222
imp 7981 89
all 7982
imp 7983 89
+ 1461 446
= 7985 765
* 1022 1
+ 7987 17
= 7988 765
imp 7989 204
imp 7986 7990
imp 7984 7991
all 7992
all 7993
= 637 1187
imp 7995 89
all 7996
imp 7997 89
+ 1223 112
= 7999 798
* 1222 1
+ 8001 17
= 8002 798
imp 8003 204
imp 8000 8004
imp 7998 8005
all 8006
all 8007
all 8008
= 644 1036
= 647 1036
imp 8011 204
imp 8010 8012
imp 642 8013
all 8014
all 8015
all 8016
all 8017
spec 656 446 1825
spec 8018 127 8019
spec 8009 17 8020
spec 7994 112 8021
spec 7980 1 8022
spec 7967 5 8023
mp 7956 8024 1825
mp 648 8025 1825
mp 645 8026 1825
mp 108 7952 8027
= 1046 848
imp 8029 89
all 8030
imp 8031 89
= 7944 590
= 7946 590
imp 8034 361
imp 8033 8035
imp 8032 8036
= 1989 1022
imp 8038 89
all 8039
imp 8040 89
+ 1120 446
= 8042 597
+ 7974 127
= 8044 597
imp 8045 204
imp 8043 8046
imp 8041 8047
all 8048
= 1023 1222
imp 8050 89
all 8051
imp 8052 89
+ 1461 590
= 8054 765
imp 8055 7990
imp 8053 8056
all 8057
all 8058
spec 8009 112 8020
spec 8059 17 8060
spec 8049 5 8061
spec 8037 1 8062
mp 642 8063 1825
mp 645 8064 1825
mp 648 8065 1825
mp 204 8028 8066
subst 4725 5 1 8067 4727
subst 3843 1 5 8068 3921
refl 7938
law 8070
subst 7948 5 1 8069 8071
= 1 7961
refl 647
law 8074
subst 8073 647 446 1825 8075
subst 4135 647 7938 8072 8076
subst 7945 446 7938 8077 1825
mp 7939 7943 8078
mp 2519 1825 8079
intro 8080
gen 8081
mp 7937 1825 8082
intro 8083
dne 8084
mp 37 1825 8085
intro 8086
gen 8087
mp 665 1825 8088
intro 8089
dne 8090
intro 8091
mp 673 1825 1825
intro 8093
intro 8094
mp 675 1825 8095
intro 8096
dne 8097
mp 673 8092 8098
intro 8099
mp 384 1825 1825
intro 8101
intro 8102
mp 675 1825 8103
intro 8104
dne 8105
mp 384 8100 8106
intro 8107
mp 676 8108 1825
intro 8109
mp 666 1825 1825
intro 8111
intro 8112
mp 668 1825 8113
intro 8114
dne 8115
mp 666 8110 8116
intro 8117
mp 661 1825 1825
intro 8119
intro 8120
mp 668 1825 8121
intro 8122
dne 8123
mp 661 8118 8124
intro 8125
mp 669 8126 1825
intro 8127
intro 8128
gen 8129
gen 8130
gen 8131
gen 8132
mp 682 7935 8133
intro 8134
s 7944
+ 8136 1
= 8137 7944
imp 8138 89
all 8139
imp 8140 89
spec 181 644 1825
+ 7961 1
= 8143 7944
imp 8144 89
all 8145
imp 8146 89
= 8137 7961
imp 8148 89
all 8149
imp 8150 89
+ 5160 446
s 8152
+ 8153 1
* 848 17
+ 8155 127
= 8154 8156
imp 8157 89
all 8158
imp 8159 89
+ 8156 1
= 8161 5
imp 8162 89
all 8163
imp 8164 89
= 8154 5
imp 8166 89
all 8167
imp 8168 89
imp 8165 8169
imp 8160 8170
* 1022 127
+ 8172 590
s 8173
+ 8174 1
= 8175 17
imp 8176 89
all 8177
imp 8178 89
= 8175 5
imp 8180 89
all 8181
imp 8182 89
imp 108 8183
imp 8179 8184
all 8185
s 644
spec 125 8187 1825
spec 8186 647 8188
spec 8171 644 8189
+ 4633 638
+ 8191 1
= 8192 7961
imp 8193 89
all 8194
imp 8195 89
= 8137 8191
imp 8197 89
all 8198
imp 8199 89
+ 5160 848
= 8154 8201
imp 8202 89
all 8203
imp 8204 89
+ 8201 1
= 8206 5
imp 8207 89
all 8208
imp 8209 89
imp 8210 8169
imp 8205 8211
+ 643 636
spec 8186 8213 8188
spec 8212 647 8214
+ 4633 636
+ 8216 1
= 8217 8191
imp 8218 89
all 8219
imp 8220 89
= 8137 8216
imp 8222 89
all 8223
imp 8224 89
+ 5160 638
= 8154 8226
imp 8227 89
all 8228
imp 8229 89
+ 8226 1
= 8231 5
imp 8232 89
all 8233
imp 8234 89
imp 8235 8169
imp 8230 8236
+ 643 380
spec 8186 8238 8188
spec 8237 8213 8239
= 8187 8238
= 8136 1
imp 8242 8169
spec 110 8187 1825
spec 8243 8238 8244
= 1 8216
addS 643 112
law 8247
refl 8238
law 8249
subst 8246 8238 8187 8248 8250
mp 8241 8245 8251
mp 8225 8240 8252
+ 4633 1
= 8254 4633
imp 8255 89
all 8256
imp 8257 89
+ 5160 1
= 8259 5160
imp 8260 89
all 8261
imp 8262 89
+ 5160 5
= 8231 8264
imp 8265 89
all 8266
imp 8267 89
imp 2506 8268
imp 8263 8269
+ 8172 1
= 8271 8172
imp 8272 89
all 8273
imp 8274 89
+ 8172 17
+ 8276 1
+ 8172 5
= 8277 8278
imp 8279 89
all 8280
imp 8281 89
imp 108 8282
imp 8275 8283
all 8284
+ 6197 1
= 8286 112
imp 8287 89
all 8288
imp 8289 89
+ 6197 17
+ 8291 1
= 8292 135
imp 8293 89
all 8294
imp 8295 89
imp 108 8296
imp 8290 8297
all 8298
all 8299
spec 144 643 1825
spec 8300 643 8301
spec 8285 380 8302
spec 8270 636 8303
spec 92 643 1825
mp 8258 8304 8305
mp 642 8306 1825
mp 8221 8253 8307
mp 8200 8215 8308
+ 952 1
= 8310 7961
imp 8311 89
all 8312
imp 8313 89
= 8192 952
imp 8315 89
all 8316
imp 8317 89
= 8206 8155
imp 8319 89
all 8320
imp 8321 89
+ 8155 1
= 8323 5
imp 8324 89
all 8325
imp 8326 89
imp 8327 8210
imp 8322 8328
+ 8172 1022
+ 8330 1
= 8331 17
imp 8332 89
all 8333
imp 8334 89
= 8331 5
imp 8336 89
all 8337
imp 8338 89
imp 108 8339
imp 8335 8340
all 8341
spec 125 8213 1825
spec 8342 646 8343
spec 8329 647 8344
* 638 168
+ 8346 1
= 8347 952
imp 8348 89
all 8349
imp 8350 89
= 8192 8346
imp 8352 89
all 8353
imp 8354 89
* 848 380
= 8206 8356
imp 8357 89
all 8358
imp 8359 89
+ 8356 1
= 8361 5
imp 8362 89
all 8363
imp 8364 89
imp 8365 8210
imp 8360 8366
* 636 6
spec 8342 8368 8343
spec 8367 646 8369
= 8213 8368
= 8191 1
imp 8372 8210
spec 110 8213 1825
spec 8373 8368 8374
= 1 8346
mulS 636 5
law 8377
refl 8368
law 8379
subst 8376 8368 8213 8378 8380
mp 8371 8375 8381
mp 8355 8370 8382
= 8361 1120
imp 8384 89
all 8385
imp 8386 89
imp 4988 8387
imp 5159 8388
= 1023 1022
imp 8390 89
all 8391
imp 8392 89
* 1022 17
+ 8394 1
= 8395 1461
imp 8396 89
all 8397
imp 8398 89
imp 108 8399
imp 8393 8400
all 8401
= 2097 112
imp 8403 89
all 8404
imp 8405 89
* 1222 17
+ 8407 1
= 8408 148
imp 8409 89
all 8410
imp 8411 89
imp 108 8412
imp 8406 8413
all 8414
all 8415
spec 157 636 1825
spec 8416 636 8417
spec 8402 6 8418
spec 8389 1 8419
mp 5155 8420 5194
mp 186 8421 1825
mp 8351 8383 8422
mp 8318 8345 8423
= 647 647
spec 8312 17 1825
mp 8425 8426 8075
intro 8427
mp 8314 8424 8428
mp 8196 8309 8429
mp 8151 8190 8430
= 647 644
= 7961 1
imp 8433 8165
spec 110 647 1825
spec 8434 644 8435
= 1 7944
refl 644
law 8438
subst 8437 644 446 1825 8439
subst 8433 446 644 8440 1825
mp 8432 8436 8441
mp 8147 8431 8442
mp 8141 8142 8443
intro 8444
imp 204 89
spec 236 1 1825
spec 235 5 8447
mp 8446 8448 1825
mp 186 8445 8449
intro 8450
dne 8451
intro 8452
intro 8453
intro 8454
gen 8455
gen 8456
gen 8457
gen 8458
gen 8459
gen 8460
mp 657 8135 8461
intro 8462
+ 5 269
= 8464 127
spec 7339 269 1825
* 5 506
+ 17 8467
= 8468 1
= 25 42
spec 15 5 1825
spec 8470 269 8471
subst 8469 270 127 7910 8472
mp 8465 8466 8473
intro 8474
mp 7341 1825 8475
intro 8476
gen 8477
mp 273 7905 8478
intro 8479
dne 8480
intro 8481
gen 8482
gen 8483
gen 8484
gen 8485
mp 635 8463 8486
intro 8487
= 7 127
imp 8489 89
all 8490
imp 8491 89
* 6 446
s 8493
* 8494 1
* 7177 17
s 8496
= 8495 8497
imp 8498 89
all 8499
imp 8500 89
imp 8492 8501
all 8502
imp 8503 89
all 8504
imp 204 450
imp 326 8506
all 8507
* 6 590
s 8509
* 8510 1
* 5793 17
s 8512
= 8511 8513
imp 8514 89
all 8515
imp 8516 89
imp 501 8517
all 8518
imp 8519 89
all 8520
imp 8521 89
imp 8508 8522
imp 441 8523
spec 520 17 1825
spec 8524 5 8525
mp 571 8526 1825
mp 578 8527 1825
+ 7182 112
= 5 8529
imp 8530 89
all 8531
imp 8532 89
imp 8533 89
imp 7768 8534
imp 8535 89
imp 774 6825
imp 758 8537
all 8538
all 8539
imp 8540 89
imp 8536 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
s 7907
* 505 446
+ 8548 17
* 8547 8549
+ 446 8550
= 8551 540
imp 8552 89
all 8553
imp 8554 89
imp 8555 89
imp 538 8556
imp 8557 89
* 7212 112
s 8559
* 7211 597
+ 8561 127
* 8560 8562
+ 597 8563
= 8564 599
imp 8565 89
all 8566
imp 8567 89
imp 8568 89
imp 596 8569
imp 8570 89
imp 606 8571
imp 589 8572
all 8573
all 8574
imp 8575 89
imp 8558 8576
imp 8577 89
s 399
* 263 127
+ 8580 5
* 8579 8581
+ 127 8582
spec 8544 8583 1825
= 25 505
imp 8585 89
all 8586
imp 8587 89
imp 121 6024
spec 175 5 1825
spec 8589 263 8590
= 128 505
imp 8592 89
all 8593
imp 8594 89
= 25 127
imp 8596 89
all 8597
imp 8598 89
imp 6624 121
imp 1741 8600
= 128 17
imp 8602 89
all 8603
imp 8604 89
imp 108 710
imp 8605 8606
all 8607
spec 125 5 1825
spec 8608 112 8609
spec 8601 263 8610
mp 8599 8611 1825
+ 5692 1
= 8613 505
imp 8614 89
all 8615
imp 8616 89
= 128 5692
imp 8618 89
all 8619
imp 8620 89
* 51 446
= 6620 8622
imp 8623 89
all 8624
imp 8625 89
+ 8622 1
= 8627 5
imp 8628 89
all 8629
imp 8630 89
imp 8631 6624
imp 8626 8632
= 1030 17
imp 8634 89
all 8635
imp 8636 89
imp 108 6631
imp 8637 8638
all 8639
spec 125 112 1825
spec 8640 5288 8641
spec 8633 263 8642
= 112 5288
imp 2612 6624
spec 110 112 1825
spec 8645 5288 8646
= 1 5692
spec 56 112 1825
refl 5288
law 8650
subst 8648 5288 112 8649 8651
mp 8644 8647 8652
mp 8621 8643 8653
= 128 127
imp 8655 89
all 8656
imp 8657 89
= 8627 643
imp 8659 89
all 8660
imp 8661 89
imp 6624 8662
imp 4736 8663
= 313 638
imp 8665 89
all 8666
imp 8667 89
+ 4876 1
= 8669 952
imp 8670 89
all 8671
imp 8672 89
imp 108 8673
imp 8668 8674
all 8675
= 8669 148
imp 8677 89
all 8678
imp 8679 89
imp 108 8680
imp 571 8681
all 8682
all 8683
spec 157 51 1825
spec 8684 168 8685
spec 8676 112 8686
spec 8664 112 8687
mp 4732 8688 4745
spec 92 112 1825
mp 8658 8689 8690
mp 8617 8654 8691
mp 8595 8612 8692
mp 8588 8591 8693
mp 538 1825 8694
* 1 8581
+ 8696 127
* 8697 264
+ 8698 5
= 8583 8699
spec 8553 8697 1825
s 548
* 8702 8549
+ 446 8703
* 1 8549
+ 8705 446
* 8706 506
+ 8707 17
= 8704 8708
s 7769
* 7176 590
+ 8711 5
* 8710 8712
+ 590 8713
* 1 8712
+ 8715 590
* 8716 7177
+ 8717 5
= 8714 8718
all 8719
s 7792
* 7211 17
+ 8722 5
* 8721 8723
+ 17 8724
* 1 8723
+ 8726 17
* 8727 7212
+ 8728 5
= 8725 8729
all 8730
all 8731
spec 533 263 1825
spec 8732 127 8733
spec 8720 5 8734
spec 8709 1 8735
mp 8700 8701 8736
intro 8737
mp 8555 8695 8738
intro 8739
mp 8558 1825 8740
= 7847 8563
imp 8742 89
all 8743
imp 8744 89
* 6357 1
= 8746 5
imp 8747 89
all 8748
imp 8749 89
+ 765 5
= 8751 6394
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
imp 6393 8756
imp 8757 89
imp 8750 8758
imp 6401 8759
+ 8711 112
* 8497 8761
= 169 6403
imp 8763 89
all 8764
imp 8765 89
+ 6408 17
= 798 8767
imp 8768 89
all 8769
imp 8770 89
imp 8771 89
imp 8766 8772
imp 8773 89
* 6403 1
= 8775 5
imp 8776 89
all 8777
imp 8778 89
+ 798 5
= 8780 8767
imp 8781 89
all 8782
imp 8783 89
imp 8784 89
imp 8766 8785
imp 8786 89
imp 8779 8787
imp 8774 8788
all 8789
= 169 6952
imp 8791 89
all 8792
imp 8793 89
+ 6957 17
= 1036 8795
imp 8796 89
all 8797
imp 8798 89
imp 8799 89
imp 8794 8800
imp 8801 89
* 6952 1
= 8803 5
imp 8804 89
all 8805
imp 8806 89
+ 1036 5
= 8808 8795
imp 8809 89
all 8810
imp 8811 89
imp 8812 89
imp 8794 8813
imp 8814 89
imp 8807 8815
imp 8802 8816
all 8817
all 8818
= 1179 540
imp 8820 89
all 8821
imp 8822 89
imp 8823 89
imp 538 8824
imp 8825 89
+ 1179 5
= 8827 540
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 538 8832
imp 8833 89
imp 552 8834
imp 8826 8835
all 8836
all 8837
all 8838
spec 566 590 1825
spec 8839 446 8840
spec 8819 5 8841
spec 8790 1 8842
spec 8760 8762 8843
mp 606 8844 1825
= 7847 8560
imp 8846 89
all 8847
imp 8848 89
* 848 597
s 8850
* 8851 127
s 8852
= 8746 8853
imp 8854 89
all 8855
imp 8856 89
* 8853 5
= 8746 8858
imp 8859 89
all 8860
imp 8861 89
imp 8857 8862
= 8775 17
imp 8864 89
all 8865
imp 8866 89
= 8775 69
imp 8868 89
all 8869
imp 8870 89
imp 8867 8871
all 8872
spec 346 8494 1825
spec 8873 8497 8874
spec 8863 8761 8875
= 7 590
imp 8877 89
all 8878
imp 8879 89
* 6 597
s 8881
* 8882 1
= 8883 8853
imp 8884 89
all 8885
imp 8886 89
imp 8880 8887
spec 8888 5 1825
mp 589 8889 1825
mp 8849 8876 8890
mp 8745 8845 8891
intro 8892
intro 8893
gen 8894
gen 8895
mp 8575 8741 8896
intro 8897
mp 8578 8584 8898
intro 8899
mp 8546 1825 8900
intro 8901
gen 8902
mp 8505 8528 8903
intro 8904
dne 8905
intro 8906
intro 8907
intro 8908
gen 8909
gen 8910
gen 8911
gen 8912
mp 630 8488 8913
intro 8914
mp 538 1825 1825
intro 8916
intro 8917
mp 546 1825 8918
intro 8919
dne 8920
mp 538 1825 8921
mp 544 1825 1825
intro 8923
intro 8924
mp 546 1825 8925
intro 8926
dne 8927
+ 590 17
= 8929 8529
imp 8930 89
all 8931
imp 8932 89
= 7769 17
imp 8934 89
all 8935
+ 7217 127
= 3853 8937
imp 8938 89
all 8939
imp 8940 89
* 8 7177
+ 8942 112
= 8929 8943
spec 8939 8 1825
* 18 7212
+ 8946 127
= 6878 8947
* 5 7177
+ 8949 112
subst 3972 590 8950 1825 4081
* 17 7212
+ 8952 127
+ 8953 1
= 8954 8947
* 7212 5
= 1 8956
refl 7769
law 8958
subst 8957 7769 17 1825 8959
subst 4635 17 7769 8960 4643
+ 8953 8956
= 8962 1
* 127 446
* 1 8964
* 5 8964
+ 2638 112
+ 8966 8967
+ 5 8968
+ 4083 8969
+ 8965 8970
+ 1 8971
= 1 8947
= 8947 1
+ 8966 2638
+ 5 8975
+ 4083 8976
+ 8965 8977
+ 1 8978
+ 8979 112
* 446 590
* 5 8981
* 17 8981
+ 8983 2640
+ 17 8984
+ 3767 8985
+ 8982 8986
+ 5 8987
+ 8988 127
= 8989 1
+ 8978 112
+ 1 8991
+ 8987 127
+ 5 8993
= 8994 8
= 8993 1
+ 8977 112
+ 8965 8997
+ 8986 127
+ 8982 8999
+ 8982 1
= 9000 9001
= 8999 1
+ 8976 112
+ 4083 9004
+ 8985 127
+ 3767 9006
+ 3767 1
= 9007 9008
= 9006 1
+ 8975 112
+ 5 9011
+ 8984 127
+ 17 9013
= 9014 25
+ 8984 1
+ 2640 1
+ 8983 9017
= 9016 9018
* 590 597
* 112 9020
+ 9021 5
+ 9022 1
+ 9021 8
= 9023 9024
all 9025
spec 23 8966 1825
spec 9026 2638 9027
spec 9019 112 9028
refl 9012
law 9030
subst 9015 9011 8968 9029 9031
+ 8985 1
+ 17 9016
= 9033 9034
+ 112 8
= 159 9036
all 9037
spec 23 5 1825
spec 9038 8975 9039
spec 9035 112 9040
subst 9010 9012 8969 9032 9041
refl 9005
law 9043
subst 9009 9004 8969 9042 9044
+ 8986 1
+ 3767 9033
= 9046 9047
+ 3769 5
+ 9049 1
+ 3769 8
= 9050 9051
all 9052
spec 23 4083 1825
spec 9053 8976 9054
spec 9048 112 9055
subst 9003 9005 8970 9045 9056
refl 8998
law 9058
subst 9002 8997 8970 9057 9059
+ 8987 1
+ 8982 9046
= 9061 9062
* 17 9020
+ 9064 5
+ 9065 1
+ 9064 8
= 9066 9067
all 9068
spec 23 8965 1825
spec 9069 8977 9070
spec 9063 112 9071
subst 8996 8998 8971 9060 9072
refl 8992
law 9074
subst 8995 8991 8971 9073 9075
+ 8988 1
+ 5 9061
= 9077 9078
spec 23 1 1825
spec 22 8978 9080
spec 9079 112 9081
subst 8990 8992 8972 9076 9082
= 8947 4290
= 8946 1
+ 8964 446
+ 51 9086
* 13 9087
+ 5 17
+ 8981 590
+ 51 9090
* 9089 9091
= 9092 1
+ 8965 4083
+ 1 9094
+ 9095 8976
+ 8982 3767
+ 5 9097
+ 9098 8985
= 9099 1
+ 9094 8976
+ 1 9101
+ 9097 8985
+ 5 9103
= 9104 8
+ 9097 1
+ 8982 9008
= 9106 9107
spec 9069 4083 9070
spec 9108 8976 9109
refl 9102
law 9111
subst 9105 9101 8978 9110 9112
+ 9098 1
+ 5 9106
= 9114 9115
spec 22 9094 9080
spec 9116 8976 9117
subst 9100 9102 8979 9113 9118
* 1 9087
* 5 9087
+ 9120 9121
* 5 9091
* 17 9091
+ 9123 9124
= 9125 1
+ 9095 9121
+ 9098 9124
= 9128 9114
= 9124 1
* 5 51
* 5 9086
+ 9131 9132
* 17 51
* 17 9090
+ 9134 9135
= 9136 1
+ 5 9132
+ 17 9135
= 9139 25
+ 8981 1
* 17 9141
+ 8983 70
= 9142 9143
* 112 8
+ 148 335
= 9145 9146
all 9147
spec 74 5 1825
spec 9148 8964 9149
spec 9144 446 9150
refl 9138
law 9152
subst 9140 9132 8975 9151 9153
+ 1 9135
= 9136 9155
spec 53 5 1825
refl 9133
law 9158
subst 9156 9131 5 9157 9159
subst 9137 9138 8976 9154 9160
* 17 313
+ 9134 70
= 9162 9163
spec 9148 51 9149
spec 9164 9086 9165
subst 9130 9133 8976 9161 9166
refl 9127
law 9168
subst 9129 9121 8976 9167 9169
+ 1 9124
= 9125 9171
= 9123 1
* 1 9086
+ 52 9174
* 5 9090
+ 9131 9176
= 9177 1
+ 1 9174
+ 5 9176
= 9180 8
* 5 9141
+ 8982 59
= 9182 9183
spec 74 1 1825
spec 73 8964 9185
spec 9184 446 9186
refl 9179
law 9188
subst 9181 9174 9094 9187 9189
+ 1 9176
= 9177 9191
refl 9175
law 9193
subst 9192 52 1 2189 9194
subst 9178 9179 9095 9190 9195
* 5 313
+ 9131 59
= 9197 9198
spec 73 51 9185
spec 9199 9086 9200
subst 9173 9175 9095 9196 9201
refl 9122
law 9203
subst 9172 9120 9095 9202 9204
subst 9126 9127 9096 9170 9205
* 9089 1
+ 59 70
= 9207 9208
spec 80 1 1825
spec 79 5 9210
spec 9209 9087 9211
subst 9093 9122 9096 9206 9212
subst 9093 9096 8979 9119 9213
* 13 7177
* 9089 7212
= 9216 9207
= 7212 1
+ 9086 51
+ 9090 51
= 9220 1
+ 51 446
+ 8964 9222
+ 8981 313
+ 51 9141
= 9224 9225
+ 9020 8
+ 9020 1
+ 5 9228
= 9227 9229
all 9230
spec 34 8964 1825
spec 9231 51 9232
spec 9226 446 9233
+ 446 51
+ 8964 9235
+ 590 51
+ 8981 9237
= 9238 9141
+ 1 590
= 1030 9240
spec 15 446 1825
spec 9241 51 9242
refl 9236
law 9244
subst 9239 9235 9222 9243 9245
+ 9090 1
+ 8981 1030
= 9247 9248
+ 9020 5
+ 9250 1
= 9251 9227
all 9252
spec 23 8964 1825
spec 9253 446 9254
spec 9249 51 9255
subst 9221 9236 9223 9246 9256
subst 9221 9223 9087 9234 9257
s 9086
= 1 9220
+ 9086 0
s 9261
+ 9090 0
s 9263
= 9264 193
add0 9086
law 9266
refl 9262
law 9268
subst 9265 9261 9086 9267 9269
addS 9086 0
law 9271
subst 9221 9262 9259 9270 9272
refl 9219
law 9274
subst 9260 9219 9259 9273 9275
= 7212 193
= 7211 1
+ 51 127
* 9279 446
* 9222 590
= 9281 1
+ 446 8964
spec 9241 8964 9242
+ 8622 8964
* 51 590
+ 9286 8981
+ 1 8981
= 9287 9288
spec 56 446 1825
refl 9285
law 9291
subst 9289 8622 446 9290 9292
* 9222 1
* 446 1
+ 55 9295
= 9294 9296
+ 51 5
* 9298 1
+ 55 59
= 9299 9300
all 9301
spec 80 51 1825
spec 9302 127 9303
spec 9297 446 9304
subst 9282 9285 9283 9293 9305
subst 9282 9283 9086 9284 9306
= 7211 2631
= 638 1
+ 127 51
= 6620 4295
spec 15 127 1825
spec 9311 51 9312
= 1 9235
= 9235 1
+ 127 0
s 9316
+ 446 0
s 9318
= 9319 193
add0 127
law 9321
refl 9317
law 9323
subst 9320 9316 127 9322 9324
addS 127 0
law 9326
subst 9315 9317 636 9325 9327
refl 9310
law 9329
subst 9314 9310 636 9328 9330
subst 9309 9310 9279 9313 9331
refl 7176
law 9333
subst 9308 636 9279 9332 9334
subst 9278 9280 9086 9307 9335
refl 7177
law 9337
subst 9277 7176 9086 9336 9338
subst 9218 9259 9219 9276 9339
subst 9218 9219 9087 9258 9340
refl 9215
law 9342
subst 9217 7177 9087 9341 9343
= 8946 7217
spec 8470 1 8471
refl 8942
law 9347
subst 9345 8 13 9346 9348
subst 9085 9215 9088 9344 9349
subst 9085 9088 8979 9214 9350
refl 8943
law 9352
subst 9084 8942 8979 9351 9353
subst 8974 8980 8972 9083 9354
subst 8973 8943 8972 9355 9353
+ 8969 9095
+ 2640 127
+ 8983 9358
+ 17 9359
+ 9360 9098
= 9361 1
+ 4083 8968
+ 8965 9363
+ 1 9364
+ 5 9365
+ 3767 9359
+ 8982 9367
+ 5 9368
+ 17 9369
= 9370 1
+ 5 9364
+ 1 9372
+ 17 9368
+ 5 9374
= 9375 8
= 9374 1
+ 5 9363
+ 8965 9378
+ 17 9367
+ 8982 9380
= 9381 9001
+ 17 9008
+ 3767 25
= 9383 9384
+ 5 113
= 9036 9386
all 9387
spec 34 5 1825
spec 9388 4083 9389
spec 9385 8968 9390
refl 9379
law 9392
subst 9382 9378 8970 9391 9393
+ 17 9001
+ 8982 25
= 9395 9396
spec 9388 8965 9389
spec 9397 9363 9398
subst 9377 9379 8971 9394 9399
refl 9373
law 9401
subst 9376 9372 8971 9400 9402
spec 9388 1 9389
spec 32 9364 9404
subst 9371 9373 8972 9403 9405
+ 8968 9095
+ 5 9407
+ 9359 9098
+ 17 9409
= 9410 25
= 9409 1
+ 4083 8967
+ 8965 9413
+ 1 9414
+ 8966 9415
+ 3767 9358
+ 8982 9417
+ 5 9418
+ 8983 9419
= 9420 1
+ 8966 9414
+ 1 9422
+ 8983 9418
+ 5 9424
= 9425 8
= 9424 1
+ 8966 9413
+ 8965 9428
+ 8983 9417
+ 8982 9430
= 9431 9001
+ 8983 9008
+ 8983 1
+ 3767 9434
= 9433 9435
+ 9021 1
+ 5 9437
= 9024 9438
all 9439
spec 34 8966 1825
spec 9440 4083 9441
spec 9436 8967 9442
refl 9429
law 9444
subst 9432 9428 9363 9443 9445
+ 8983 9001
+ 8982 9434
= 9447 9448
spec 9440 8965 9441
spec 9449 9413 9450
subst 9427 9429 9364 9446 9451
refl 9423
law 9453
subst 9426 9422 9364 9452 9454
+ 8983 8
+ 5 9434
= 9456 9457
spec 9440 1 9441
spec 9458 9414 9459
subst 9421 9423 9365 9455 9460
+ 8967 9095
+ 8966 9462
+ 9358 9098
+ 8983 9464
= 9465 9434
= 9464 1
+ 4083 112
+ 8965 9468
+ 1 9469
+ 2638 9470
+ 3767 127
+ 8982 9472
+ 5 9473
+ 2640 9474
= 9475 1
+ 2638 9469
+ 1 9477
+ 2640 9473
+ 5 9479
= 9480 8
= 9479 1
+ 2638 9468
+ 8965 9483
+ 2640 9472
+ 8982 9485
= 9486 9001
+ 2640 9008
+ 3767 9017
= 9488 9489
* 112 597
+ 9491 8
+ 9491 1
+ 5 9493
= 9492 9494
all 9495
spec 34 2638 1825
spec 9496 4083 9497
spec 9490 112 9498
refl 9484
law 9500
subst 9487 9483 9413 9499 9501
+ 2640 9001
+ 8982 9017
= 9503 9504
spec 9496 8965 9497
spec 9505 9468 9506
subst 9482 9484 9414 9502 9507
refl 9478
law 9509
subst 9481 9477 9414 9508 9510
+ 2640 8
+ 5 9017
= 9512 9513
spec 9496 1 9497
spec 9514 9469 9515
subst 9476 9478 9415 9511 9516
+ 112 9095
+ 2638 9518
+ 127 9098
+ 2640 9520
= 9521 9017
= 9520 1
+ 112 9094
+ 1 9524
+ 127 9097
+ 5 9526
= 9527 8
= 9526 1
+ 112 4083
+ 8965 9530
+ 127 3767
+ 8982 9532
= 9533 9001
= 128 4290
spec 15 112 1825
spec 9535 4083 9536
refl 9531
law 9538
subst 9534 9530 9468 9537 9539
+ 127 9001
+ 8982 128
= 9541 9542
+ 446 8
+ 5 6620
= 9544 9545
all 9546
spec 34 112 1825
spec 9547 8965 9548
spec 9543 4083 9549
subst 9529 9531 9469 9540 9550
refl 9525
law 9552
subst 9528 9524 9469 9551 9553
+ 127 8
+ 5 128
= 9555 9556
spec 9547 1 9548
spec 9557 9094 9558
subst 9523 9525 9470 9554 9559
refl 9519
law 9561
subst 9522 9518 9470 9560 9562
+ 9358 1
+ 2640 128
= 9564 9565
+ 9491 5
+ 9567 1
= 9568 9492
all 9569
spec 23 2638 1825
spec 9570 112 9571
spec 9566 9095 9572
subst 9467 9519 9471 9563 9573
subst 9467 9471 9415 9517 9574
refl 9463
law 9576
subst 9466 9462 9415 9575 9577
+ 9359 1
+ 8983 9564
= 9579 9580
spec 9026 8967 9027
spec 9581 9095 9582
subst 9412 9463 9416 9578 9583
subst 9412 9416 9365 9461 9584
refl 9408
law 9586
subst 9411 9407 9365 9585 9587
+ 9360 1
+ 17 9579
= 9589 9590
spec 9038 8968 9039
spec 9591 9095 9592
subst 9362 9408 9366 9588 9593
subst 9362 9366 8972 9406 9594
+ 8969 7769
+ 9360 8956
= 9597 9589
= 8956 1
* 9087 1
* 9091 5
= 9601 1
* 9086 1
+ 55 9603
* 9090 5
+ 244 9605
= 9606 1
+ 1 9603
+ 5 9605
= 9609 8
= 9605 1
* 8964 1
+ 9612 9295
* 8981 5
+ 9614 3775
= 9615 1
+ 8965 9295
+ 8982 3775
= 9618 9001
spec 2632 1 2633
refl 9617
law 9621
subst 9619 9295 4083 9620 9622
+ 1 3775
= 9615 9624
= 9614 1
* 127 4083
* 446 3767
= 9628 1
* 1 127
* 9630 446
* 2638 1
* 5 9295
= 9632 9633
spec 86 1 1825
spec 85 127 9635
spec 9634 446 9636
* 127 1
* 9638 446
* 2651 590
= 9640 2631
= 9295 4083
spec 66 127 1825
spec 9642 1 9643
refl 9639
law 9645
subst 9641 9638 9630 9644 9646
= 1 9640
* 2651 1
* 446 59
= 9649 9650
* 3775 1
* 590 59
= 9652 9653
all 9654
spec 86 127 1825
spec 9655 1 9656
spec 9651 446 9657
subst 9648 9639 9627 9658 9646
subst 9629 9639 9631 9647 9659
subst 9629 9631 8965 9637 9660
* 127 9295
* 446 3775
= 9663 9295
refl 9662
law 9665
subst 9664 9295 4083 9620 9666
* 8981 1
* 446 2604
= 9668 9669
spec 9655 446 9656
spec 9670 1 9671
subst 9626 9662 9627 9667 9672
subst 9626 9627 8965 9661 9673
refl 9613
law 9675
subst 9625 9612 8965 9674 9676
subst 9616 9617 9094 9623 9677
* 9090 1
+ 9668 2604
= 9679 9680
* 9250 1
* 9020 1
+ 9683 59
= 9682 9684
all 9685
spec 80 8964 1825
spec 9686 446 9687
spec 9681 1 9688
subst 9611 9613 9094 9678 9689
refl 9608
law 9691
subst 9610 9603 9094 9690 9692
+ 1 9605
= 9606 9694
refl 9604
law 9696
subst 9695 55 1 2191 9697
subst 9607 9608 9095 9693 9698
* 9091 1
+ 55 9679
= 9700 9701
spec 9302 9086 9303
spec 9702 1 9703
subst 9602 9604 9095 9699 9704
= 8956 64
subst 9706 7177 9087 9341 8959
subst 9599 9600 9095 9705 9707
refl 9596
law 9709
subst 9598 7769 9095 9708 9710
+ 1 8956
= 8962 9712
= 8953 1
= 8953 4290
= 8952 1
= 8952 70
refl 8949
law 9718
subst 9717 7177 9087 9341 9719
subst 9716 9121 8976 9167 9720
refl 8950
law 9722
subst 9715 8949 8976 9721 9723
subst 9714 9004 8969 9042 9724
+ 8950 7769
refl 9726
law 9727
subst 9713 8950 8969 9725 9728
subst 8963 9596 9357 9711 9729
subst 8963 9357 8972 9595 9730
subst 8963 8972 8943 9356 9731
subst 8955 7769 17 8961 9732
subst 8948 8950 590 8951 9733
mp 8944 8945 9734
intro 9735
mp 8941 1825 9736
intro 9737
gen 9738
mp 8936 1825 9739
intro 9740
dne 9741
mp 8933 1825 9742
intro 9743
gen 9744
mp 543 8928 9745
intro 9746
dne 9747
mp 557 8922 9748
intro 9749
intro 9750
intro 9751
gen 9752
gen 9753
gen 9754
gen 9755
gen 9756
mp 567 8915 9757
intro 9758
+ 3963 17
* 741 9760
+ 112 9761
= 9762 1
* 5 112
* 1 9764
* 1 2623
* 112 112
* 17 9767
* 1 9768
+ 17 2623
+ 5 9770
+ 9769 9771
+ 9766 9772
+ 9765 9773
+ 64 9774
* 5 9760
+ 9776 112
* 9777 636
+ 9778 17
= 1 9779
= 9779 1
+ 9769 9770
+ 9766 9782
+ 9765 9783
+ 64 9784
+ 9785 5
* 17 127
* 5 9787
* 112 127
* 5 9789
* 127 127
* 112 9791
* 5 9792
+ 112 9789
+ 9793 9794
+ 9790 9795
+ 9788 9796
+ 2621 9797
+ 9798 17
= 9799 1
+ 9784 5
+ 64 9801
+ 9797 17
+ 2621 9803
+ 2621 1
= 9804 9805
= 9803 1
+ 9783 5
+ 9765 9808
+ 9796 17
+ 9788 9810
+ 9788 1
= 9811 9812
= 9810 1
+ 9782 5
+ 9766 9815
+ 9795 17
+ 9790 9817
+ 9790 1
= 9818 9819
= 9817 1
+ 9770 5
+ 9769 9822
+ 9794 17
+ 9793 9824
+ 9793 1
= 9825 9826
= 9824 1
+ 5 2623
+ 17 9829
+ 112 25
+ 17 113
= 9831 9832
all 9557
spec 34 17 1825
spec 9834 5 9835
spec 9833 2623 9836
+ 2623 5
+ 17 9838
+ 9789 17
+ 112 9840
= 9841 113
+ 9789 1
+ 1 9789
= 9843 9844
spec 15 2623 1825
spec 9845 5 9846
refl 9839
law 9848
subst 9842 9838 9829 9847 9849
+ 9794 1
+ 112 9843
= 9851 9852
+ 6695 1
= 9854 9555
all 9855
spec 23 17 1825
spec 9856 2623 9857
spec 9853 5 9858
subst 9828 9839 9830 9850 9859
subst 9828 9830 9771 9837 9860
refl 9823
law 9862
subst 9827 9822 9771 9861 9863
+ 9795 1
+ 9793 9851
= 9865 9866
* 446 446
* 127 9868
* 17 9869
+ 9870 5
+ 9871 1
+ 9870 8
= 9872 9873
all 9874
spec 23 9769 1825
spec 9875 9770 9876
spec 9867 5 9877
subst 9821 9823 9772 9864 9878
refl 9816
law 9880
subst 9820 9815 9772 9879 9881
+ 9796 1
+ 9790 9865
= 9883 9884
* 17 8964
+ 9886 5
+ 9887 1
+ 9886 8
= 9888 9889
all 9890
spec 23 9766 1825
spec 9891 9782 9892
spec 9885 5 9893
subst 9814 9816 9773 9882 9894
refl 9809
law 9896
subst 9813 9808 9773 9895 9897
+ 9797 1
+ 9788 9883
= 9899 9900
* 112 446
* 17 9902
+ 9903 5
+ 9904 1
+ 9903 8
= 9905 9906
all 9907
spec 23 9765 1825
spec 9908 9783 9909
spec 9901 5 9910
subst 9807 9809 9774 9898 9911
refl 9802
law 9913
subst 9806 9801 9774 9912 9914
+ 9798 1
+ 2621 9899
= 9916 9917
+ 9838 1
+ 2623 8
= 9919 9920
all 9921
spec 23 64 1825
spec 9922 9784 9923
spec 9918 5 9924
subst 9800 9802 9775 9915 9925
= 9779 42
= 9778 1
+ 9766 17
+ 64 9929
+ 51 112
* 9930 9931
+ 9790 112
+ 2621 9933
* 9934 9279
= 9935 1
+ 64 9765
+ 9937 9783
+ 2621 9788
+ 9939 1
+ 2621 9812
= 9940 9941
spec 9922 9765 9923
spec 9942 9783 9943
* 64 9931
* 9929 9931
+ 9945 9946
* 2621 9279
* 9933 9279
+ 9948 9949
= 9950 1
+ 9937 9946
+ 9939 9949
= 9953 9940
= 9949 1
+ 9766 9769
+ 9956 9770
+ 9790 9793
+ 9958 1
+ 9790 9826
= 9959 9960
spec 9891 9769 9892
spec 9961 9770 9962
* 9766 9931
* 17 9931
+ 9964 9965
* 9790 9279
* 112 9279
+ 9967 9968
= 9969 1
+ 9956 9965
+ 9958 9968
= 9972 9959
= 9968 1
+ 9134 2623
* 112 51
+ 9976 9789
= 9977 9844
spec 53 17 1825
refl 9975
law 9980
subst 9978 9134 17 9979 9981
* 112 313
+ 9976 335
= 9983 9984
* 127 8
* 127 5
+ 9987 9638
= 9986 9988
all 9989
spec 74 17 1825
spec 9990 51 9991
spec 9985 112 9992
subst 9974 9975 9770 9982 9993
refl 9971
law 9995
subst 9973 9965 9770 9994 9996
+ 1 9968
= 9969 9998
= 9967 1
* 9766 51
* 9766 112
+ 10001 10002
* 9790 51
* 9790 127
+ 10004 10005
= 10006 1
+ 9766 10002
+ 9790 10005
= 10009 9819
= 10005 1
* 2623 112
* 1 10012
* 9789 127
* 5 10014
= 10015 59
* 9789 1
* 112 9638
= 10017 10018
* 9987 1
* 127 59
= 10020 10021
all 10022
spec 86 17 1825
spec 10023 112 10024
spec 10019 112 10025
refl 10013
law 10027
subst 10016 10012 9768 10026 10028
* 9790 1
* 5 10017
= 10030 10031
spec 85 2623 9635
spec 10032 112 10033
subst 10011 10013 9769 10029 10034
refl 10008
law 10036
subst 10010 10002 9769 10035 10037
+ 1 10005
= 10006 10039
spec 53 9766 1825
refl 10003
law 10042
subst 10040 10001 9766 10041 10043
subst 10007 10008 9956 10038 10044
* 9790 313
+ 10004 10030
= 10046 10047
* 9886 8
* 9886 5
* 9886 1
+ 10050 10051
= 10049 10052
all 10053
spec 74 9766 1825
spec 10054 51 10055
spec 10048 112 10056
subst 10000 10003 9956 10045 10057
refl 9966
law 10059
subst 9999 9964 9956 10058 10060
subst 9970 9971 9957 9997 10061
* 9933 1
+ 10030 335
= 10063 10064
* 9887 1
+ 10051 59
= 10066 10067
all 10068
spec 80 9766 1825
spec 10069 17 10070
spec 10065 9931 10071
subst 9955 9966 9957 10062 10072
subst 9955 9957 9783 9963 10073
refl 9952
law 10075
subst 9954 9946 9783 10074 10076
+ 1 9949
= 9950 10078
= 9948 1
* 64 51
* 64 112
+ 10081 10082
* 2621 51
* 2621 127
+ 10084 10085
= 10086 1
+ 64 10082
+ 2621 10085
= 10089 9805
* 2621 1
* 5 70
= 10091 10092
spec 85 5 9635
spec 10093 112 10094
refl 10088
law 10096
subst 10090 10082 9765 10095 10097
+ 1 10085
= 10086 10099
spec 53 64 1825
refl 10083
law 10102
subst 10100 10081 64 10101 10103
subst 10087 10088 9937 10098 10104
* 2621 313
+ 10084 10091
= 10106 10107
* 2623 8
* 2623 5
+ 10110 2687
= 10109 10111
all 10112
spec 74 64 1825
spec 10113 51 10114
spec 10108 112 10115
subst 10080 10083 9937 10105 10116
refl 9947
law 10118
subst 10079 9945 9937 10117 10119
subst 9951 9952 9938 10077 10120
* 9934 1
+ 10091 10063
= 10122 10123
* 9838 1
+ 2687 59
= 10125 10126
all 10127
spec 80 64 1825
spec 10128 9929 10129
spec 10124 9931 10130
subst 9936 9947 9938 10121 10131
subst 9936 9938 9785 9944 10132
* 9930 380
* 9934 636
= 10135 10122
= 636 1
+ 112 51
spec 9535 51 9536
= 1 9310
= 9310 1
+ 112 0
s 10142
= 9317 193
add0 112
law 10145
refl 10143
law 10147
subst 10144 10142 112 10146 10148
addS 112 0
law 10150
subst 10141 10143 380 10149 10151
refl 10138
law 10153
subst 10140 10138 380 10152 10154
subst 10137 10138 9931 10139 10155
refl 10134
law 10157
subst 10136 380 9931 10156 10158
* 1 636
= 9778 10160
= 9777 1
+ 64 9766
+ 10163 17
+ 2621 9790
+ 10165 1
+ 2621 9819
= 10166 10167
spec 9922 9766 9923
spec 10168 17 10169
= 9777 6878
= 9776 1
* 1 9829
* 5 25
+ 2621 59
= 10174 10175
spec 73 5 9185
spec 10176 2623 10177
= 9776 59
= 9760 1
= 9760 42
= 9638 9630
spec 66 112 1825
spec 10182 17 10183
refl 523
law 10185
subst 10181 430 2623 10184 10186
subst 10180 9838 9829 9847 10187
refl 526
law 10189
subst 10179 523 9829 10188 10190
subst 10172 10173 10163 10178 10191
refl 527
law 10193
subst 10171 526 10163 10192 10194
subst 10162 10164 9930 10170 10195
refl 528
law 10197
subst 10161 527 9930 10196 10198
subst 9928 10134 9932 10159 10199
subst 9928 9932 9785 10133 10200
refl 529
law 10202
subst 9927 528 9785 10201 10203
subst 9781 9786 9775 9926 10204
subst 9780 529 9775 10205 10203
+ 9769 9829
+ 9766 10207
+ 9765 10208
+ 64 10209
+ 17 10210
+ 17 9789
+ 9793 10212
+ 9790 10213
+ 9788 10214
+ 2621 10215
+ 112 10216
= 10217 1
+ 17 10209
+ 64 10219
+ 112 10215
+ 2621 10221
= 10222 9805
= 10221 1
+ 17 10208
+ 9765 10225
+ 112 10214
+ 9788 10227
= 10228 9812
= 10227 1
+ 17 10207
+ 9766 10231
+ 112 10213
+ 9790 10233
= 10234 9819
= 10233 1
+ 9769 9830
+ 112 10212
+ 9793 10238
= 10239 9826
refl 10237
law 10241
subst 10240 9830 9771 9837 10242
+ 112 9826
+ 9793 113
= 10244 10245
spec 9834 9769 9835
spec 10246 9829 10247
subst 10236 10237 9772 10243 10248
refl 10232
law 10250
subst 10235 10231 9772 10249 10251
+ 112 9819
+ 9790 113
= 10253 10254
spec 9834 9766 9835
spec 10255 10207 10256
subst 10230 10232 9773 10252 10257
refl 10226
law 10259
subst 10229 10225 9773 10258 10260
+ 112 9812
+ 9788 113
= 10262 10263
spec 9834 9765 9835
spec 10264 10208 10265
subst 10224 10226 9774 10261 10266
refl 10220
law 10268
subst 10223 10219 9774 10267 10269
+ 112 9805
+ 2621 113
= 10271 10272
spec 9834 64 9835
spec 10273 10209 10274
subst 10218 10220 9775 10270 10275
= 9762 113
= 9761 1
+ 1 2655
+ 51 10279
* 10280 9829
* 5 127
+ 5 10282
+ 51 10283
* 10284 10212
= 10285 1
+ 9765 9956
+ 64 10287
+ 9829 10288
+ 9788 9958
+ 2621 10290
+ 10212 10291
= 10292 1
+ 9769 2623
+ 9766 10294
+ 9765 10295
+ 64 10296
+ 5 10297
+ 9793 9789
+ 9790 10299
+ 9788 10300
+ 2621 10301
+ 17 10302
= 10303 1
+ 5 10296
+ 64 10305
+ 17 10301
+ 2621 10307
= 10308 9805
= 10307 1
+ 5 10295
+ 9765 10311
+ 17 10300
+ 9788 10313
= 10314 9812
= 10313 1
+ 5 10294
+ 9766 10317
+ 17 10299
+ 9790 10319
= 10320 9819
+ 17 9826
+ 9793 25
= 10322 10323
spec 9388 9769 9389
spec 10324 2623 10325
refl 10318
law 10327
subst 10321 10317 10207 10326 10328
+ 17 9819
+ 9790 25
= 10330 10331
spec 9388 9766 9389
spec 10332 10294 10333
subst 10316 10318 10208 10329 10334
refl 10312
law 10336
subst 10315 10311 10208 10335 10337
+ 17 9812
+ 9788 25
= 10339 10340
spec 9388 9765 9389
spec 10341 10295 10342
subst 10310 10312 10209 10338 10343
refl 10306
law 10345
subst 10309 10305 10209 10344 10346
+ 17 9805
+ 2621 25
= 10348 10349
spec 9388 64 9389
spec 10350 10296 10351
subst 10304 10306 10210 10347 10352
+ 2623 10288
+ 5 10354
+ 9789 10291
+ 17 10356
= 10357 25
= 10356 1
+ 2623 10287
+ 64 10360
+ 9789 10290
+ 2621 10362
= 10363 9805
= 10362 1
+ 2623 9956
+ 9765 10366
+ 9789 9958
+ 9788 10368
= 10369 9812
= 10368 1
+ 2623 9769
+ 9766 10372
+ 9789 9793
+ 9790 10374
= 10375 9819
spec 9845 9769 9846
refl 10373
law 10378
subst 10376 10372 10294 10377 10379
+ 9789 9819
+ 9790 9843
= 10381 10382
+ 8964 8
+ 8964 1
+ 5 10385
= 10384 10386
all 10387
spec 34 2623 1825
spec 10388 9766 10389
spec 10383 9769 10390
subst 10371 10373 10295 10380 10391
refl 10367
law 10393
subst 10370 10366 10295 10392 10394
+ 9789 9812
+ 9788 9843
= 10396 10397
spec 10388 9765 10389
spec 10398 9956 10399
subst 10365 10367 10296 10395 10400
refl 10361
law 10402
subst 10364 10360 10296 10401 10403
+ 9789 9805
+ 2621 9843
= 10405 10406
spec 10388 64 10389
spec 10407 10287 10408
subst 10359 10361 10297 10404 10409
refl 10355
law 10411
subst 10358 10354 10297 10410 10412
+ 10212 1
+ 17 9843
= 10414 10415
spec 9038 2623 9039
spec 10416 10288 10417
subst 10293 10355 10298 10413 10418
subst 10293 10298 10210 10353 10419
* 51 9829
* 10279 9829
+ 10421 10422
* 51 10212
* 10283 10212
+ 10424 10425
= 10426 1
+ 9829 10422
+ 10212 10425
= 10429 10414
= 10425 1
+ 9765 9769
+ 10163 10432
+ 9788 9793
+ 10165 10434
= 10435 1
+ 9766 10432
+ 64 10437
+ 9790 10434
+ 2621 10439
= 10440 9805
+ 9790 9812
+ 9788 9819
= 10442 10443
+ 9886 1
+ 5 10445
= 9889 10446
all 10447
spec 34 9766 1825
spec 10448 9765 10449
spec 10444 9769 10450
refl 10438
law 10452
subst 10441 10437 10287 10451 10453
spec 10168 10432 10169
subst 10436 10438 10288 10454 10455
* 2655 9829
+ 10173 10457
* 5 10212
* 10282 10212
+ 10459 10460
= 10461 1
+ 10163 10457
+ 10165 10460
= 10464 10166
= 10460 1
* 2655 5
* 2655 2623
+ 10467 10468
* 10282 17
* 10282 9789
+ 10470 10471
= 10472 1
+ 9765 10468
+ 9788 10471
= 10475 9812
= 10471 1
* 112 2623
* 1 10478
* 127 9789
* 5 10480
= 10481 59
= 10480 1
* 430 112
* 3963 127
= 10485 9630
refl 10484
law 10487
subst 10486 430 2623 10184 10488
= 1 10485
* 3963 1
* 127 335
= 10491 10492
all 9651
spec 86 112 1825
spec 10494 17 10495
spec 10493 112 10496
subst 10490 10484 10478 10497 10488
subst 10483 10484 10012 10489 10498
subst 10483 10012 9768 10026 10499
refl 10479
law 10501
subst 10482 10478 9768 10500 10502
* 10282 1
* 5 9638
= 10504 10505
spec 85 112 9635
spec 10506 2623 10507
subst 10477 10479 9769 10503 10508
refl 10474
law 10510
subst 10476 10468 9769 10509 10511
+ 1 10471
= 10472 10513
= 10470 1
* 1 148
* 5 146
= 10517 59
spec 10182 5 10183
refl 10516
law 10520
subst 10518 148 9764 10519 10521
spec 10506 5 10507
subst 10515 10516 9765 10522 10523
refl 10469
law 10525
subst 10514 10467 9765 10524 10526
subst 10473 10474 10432 10512 10527
* 10282 25
+ 10470 10504
= 10529 10530
* 2616 8
* 2616 5
* 2616 1
+ 10533 10534
= 10532 10535
all 10536
spec 74 2655 1825
spec 10537 5 10538
spec 10531 2623 10539
subst 10466 10469 10432 10528 10540
refl 10463
law 10542
subst 10465 10457 10432 10541 10543
+ 1 10460
= 10461 10545
refl 10458
law 10547
subst 10546 10173 10163 10178 10548
subst 10462 10463 10433 10544 10549
* 10283 1
+ 59 10504
= 10551 10552
spec 79 2655 9210
spec 10553 9829 10554
subst 10431 10458 10433 10550 10555
subst 10431 10433 10288 10456 10556
refl 10428
law 10558
subst 10430 10422 10288 10557 10559
+ 1 10425
= 10426 10561
= 10424 1
* 51 2623
+ 244 10564
* 51 9789
+ 4876 10566
= 10567 1
+ 5 10564
+ 17 10566
= 10570 25
spec 56 2623 1825
refl 10569
law 10573
subst 10571 10564 2623 10572 10574
+ 1 10566
= 10567 10576
spec 56 5 1825
refl 10565
law 10579
subst 10577 244 5 10578 10580
subst 10568 10569 9829 10575 10581
* 51 25
+ 4876 55
= 10583 10584
* 51 8
+ 244 55
= 10586 10587
all 10588
spec 74 51 1825
spec 10589 5 10590
spec 10585 2623 10591
subst 10563 10565 9829 10582 10592
refl 10423
law 10594
subst 10562 10421 9829 10593 10595
subst 10427 10428 10289 10560 10596
* 10284 1
+ 55 10551
= 10598 10599
spec 9302 10279 9303
spec 10600 9829 10601
subst 10286 10423 10289 10597 10602
subst 10286 10289 10210 10420 10603
* 10280 523
* 10284 9760
= 10606 10598
refl 10605
law 10608
subst 10607 523 9829 10188 10609
* 1 9760
= 9761 10611
= 741 1
+ 10279 51
+ 10283 51
= 10615 1
+ 51 2655
+ 1 10617
+ 5 313
+ 51 8
= 10619 10620
spec 34 1 1825
spec 33 51 10622
spec 10621 2655 10623
+ 2655 51
+ 1 10625
+ 10282 51
+ 5 10627
= 10628 8
+ 10282 1
+ 1 10282
= 10630 10631
spec 15 2655 1825
spec 10632 51 10633
refl 10626
law 10635
subst 10629 10625 10617 10634 10636
+ 10283 1
+ 5 10630
= 10638 10639
spec 22 2655 9080
spec 10640 51 10641
subst 10616 10626 10618 10637 10642
subst 10616 10618 10280 10624 10643
s 10279
= 1 10615
+ 10279 0
s 10647
+ 10283 0
s 10649
= 10650 193
add0 10279
law 10652
refl 10648
law 10654
subst 10651 10647 10279 10653 10655
addS 10279 0
law 10657
subst 10616 10648 10645 10656 10658
refl 10614
law 10660
subst 10646 10614 10645 10659 10661
= 741 193
= 643 1
* 9931 1
* 9279 5
= 10666 1
+ 55 335
+ 244 9987
= 10669 1
+ 1 335
+ 5 9987
= 10672 8
spec 10182 1 10183
refl 10671
law 10675
subst 10673 335 2655 10674 10676
+ 1 9987
= 10669 10678
refl 10668
law 10680
subst 10679 55 1 2191 10681
subst 10670 10671 10279 10677 10682
* 9279 1
+ 55 9638
= 10684 10685
spec 9302 112 9303
spec 10686 1 10687
subst 10667 10668 10279 10683 10688
= 643 64
refl 385
law 10691
subst 10690 380 9931 10156 10692
subst 10664 10665 10279 10689 10693
refl 522
law 10695
subst 10663 385 10279 10694 10696
subst 10613 10645 10614 10662 10697
subst 10613 10614 10280 10644 10698
refl 524
law 10700
subst 10612 522 10280 10699 10701
subst 10278 10605 10281 10610 10702
subst 10278 10281 10210 10604 10703
refl 525
law 10705
subst 10277 524 10210 10704 10706
subst 9763 10211 9775 10276 10707
subst 9763 9775 529 10206 10708
gen 10709
gen 10710
gen 10711
gen 10712
mp 534 9759 10713
intro 10714
imp 501 8501
all 10716
imp 10717 89
all 10718
imp 10719 89
imp 204 10720
all 10721
spec 10721 1 1825
spec 92 1 1825
mp 92 10723 10724
intro 10725
imp 384 8501
all 10727
imp 10728 89
all 10729
imp 10730 89
imp 234 10731
imp 10721 10732
all 10733
imp 1449 512
all 10735
imp 10736 89
all 10737
imp 10738 89
imp 97 10739
ind 10721
* 6 112
s 10742
* 10743 1
* 264 0
s 10745
= 10744 10746
imp 10747 89
all 10748
imp 10749 89
imp 1449 10750
all 10751
spec 10737 0 1825
spec 181 1 1825
imp 97 186
imp 262 10755
imp 108 4988
imp 1267 10757
all 10758
spec 125 193 1825
spec 10759 0 10760
spec 10756 1 10761
mp 1449 10762 1825
spec 97 1 1825
mp 97 10763 10764
mp 180 10754 10765
intro 10766
dne 10767
intro 10768
gen 10769
mp 10752 10753 10770
intro 10771
intro 10772
mp 10740 10741 10773
spec 7728 5 7729
mp 102 10775 7731
mp 234 10776 1825
mp 204 1825 10777
= 7 636
imp 10779 89
all 10780
imp 10781 89
* 7212 17
s 10783
= 8511 10784
imp 10785 89
all 10786
imp 10787 89
imp 10782 10788
all 10789
imp 10790 89
all 10791
imp 10792 89
* 462 5
= 10794 8710
imp 10795 89
all 10796
imp 10797 89
imp 10798 89
all 10799
= 113 112
imp 10801 89
all 10802
imp 10803 89
* 592 5
= 10805 8721
imp 10806 89
all 10807
imp 10808 89
imp 10809 89
all 10810
imp 10811 89
imp 8492 10812
imp 8658 10813
imp 7210 10814
imp 7203 10815
imp 6763 7260
imp 326 10817
all 10818
* 760 5
s 8746
= 10820 10821
imp 10822 89
all 10823
imp 10824 89
imp 10825 89
all 10826
imp 10827 89
imp 234 10828
imp 7341 10829
imp 10819 10830
imp 7256 10831
all 10832
= 313 597
imp 10834 89
all 10835
imp 10836 89
= 59 765
imp 10838 89
all 10839
imp 10840 89
imp 445 10841
imp 326 10842
all 10843
* 793 5
* 6477 1
s 10846
= 10845 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
all 10852
imp 10853 89
imp 234 10854
imp 457 10855
imp 10844 10856
imp 10837 10857
all 10858
all 10859
spec 478 112 1825
spec 10860 17 10861
spec 10833 17 10862
spec 10816 5 10863
mp 441 10864 1825
mp 453 10865 1825
spec 92 17 1825
mp 10804 10866 10867
mp 815 10868 1825
= 7 638
imp 10870 89
all 10871
imp 10872 89
* 8851 17
s 10874
= 8883 10875
imp 10876 89
all 10877
imp 10878 89
imp 10873 10879
all 10880
imp 10881 89
all 10882
imp 10883 89
= 7 848
imp 10885 89
all 10886
imp 10887 89
* 7481 1
* 7512 17
s 10890
= 10889 10891
imp 10892 89
all 10893
imp 10894 89
imp 10888 10895
all 10896
imp 10897 89
all 10898
imp 10899 89
* 127 10875
+ 10901 17
* 8851 10902
s 10903
= 8883 10904
imp 10905 89
all 10906
imp 10907 89
imp 10873 10908
all 10909
* 17 8710
+ 10911 1
spec 10898 10912 1825
* 793 1
= 10914 5
imp 10915 89
all 10916
imp 10917 89
s 8956
* 8560 10919
* 112 10919
+ 10921 5
* 7212 10922
s 10923
= 1 10904
* 8851 1
s 10926
* 127 10927
+ 10928 1
* 8851 10929
s 10930
* 8853 10927
= 10931 10932
* 7512 1
s 10934
* 5 10935
+ 10936 1
* 7512 10937
s 10938
* 7512 5
s 10940
* 10941 10935
= 10939 10942
all 10943
spec 489 7212 1825
spec 10944 112 10945
spec 10933 5 10946
refl 10924
law 10948
subst 10925 10924 10920 10947 10949
= 1 127
imp 10951 89
* 8853 10875
= 8883 10953
imp 10954 89
all 10955
imp 10956 89
* 7512 446
s 10958
= 10914 10959
imp 10960 89
all 10961
imp 10962 89
* 10959 5
= 10914 10964
imp 10965 89
all 10966
imp 10967 89
imp 10963 10968
= 8803 17
imp 10970 89
all 10971
imp 10972 89
= 8803 69
imp 10974 89
all 10975
imp 10976 89
imp 10973 10977
all 10978
* 193 590
s 10980
spec 346 10981 1825
spec 10979 8560 10982
spec 10969 10919 10983
= 7 446
imp 10985 89
all 10986
imp 10987 89
= 10889 10959
imp 10989 89
all 10990
imp 10991 89
imp 8880 10992
spec 10993 1 1825
spec 210 1 1825
spec 209 127 10995
spec 349 1 1825
spec 348 127 10997
mp 10873 10998 1825
mp 2511 10996 10999
mp 10952 11000 1825
mp 10988 10994 11001
mp 8887 10984 11002
mp 10957 1825 11003
intro 11004
* 7512 112
s 11006
* 10959 11007
= 10889 11008
imp 11009 89
all 11010
imp 11011 89
subst 3843 1 127 1825 3921
* 848 765
s 11014
* 11015 1
= 11016 5
imp 11017 89
all 11018
imp 11019 89
* 10919 8560
= 1 10953
* 8853 1
* 1 8853
= 11023 11024
spec 66 8560 1825
spec 11025 10919 11026
refl 10920
law 11028
subst 11022 10920 11021 11027 11029
* 6447 1
= 11031 10875
imp 11032 89
all 11033
imp 11034 89
= 11016 11007
imp 11036 89
all 11037
imp 11038 89
* 11007 5
= 11016 11040
imp 11041 89
all 11042
imp 11043 89
imp 11039 11044
* 1022 798
s 11046
* 11047 1
= 11048 17
imp 11049 89
all 11050
imp 11051 89
= 11048 69
imp 11053 89
all 11054
imp 11055 89
imp 11052 11056
all 11057
spec 346 6418 1825
spec 11058 10919 11059
spec 11045 8560 11060
* 6418 17
= 11062 10919
spec 11033 17 1825
mp 11063 11064 1825
intro 11065
mp 11035 11061 11066
subst 11020 11021 10920 11030 11067
subst 11012 127 1 11013 11068
mp 10957 1825 11069
intro 11070
mp 10952 11005 11071
intro 11072
dne 11073
subst 10918 10920 10924 10950 11074
intro 11075
gen 11076
mp 10910 10913 11077
intro 11078
mp 10900 1825 11079
intro 11080
gen 11081
mp 10797 1825 11082
intro 11083
dne 11084
mp 10884 1825 11085
intro 11086
gen 11087
mp 10800 10869 11088
intro 11089
dne 11090
mp 10793 1825 11091
intro 11092
gen 11093
mp 10719 10778 11094
intro 11095
dne 11096
intro 11097
intro 11098
gen 11099
mp 10734 10774 11100
mp 10722 10726 11101
intro 11102
intro 11103
gen 11104
gen 11105
mp 521 10715 11106
intro 11107
s 148
* 17 11109
+ 11110 5
* 112 11111
s 11112
= 11113 1
* 17 17
* 5 11115
* 1 11116
* 1 17
+ 11118 2621
+ 11117 11119
+ 51 11120
s 430
* 11122 11109
= 1 11123
= 11123 1
+ 51 2621
+ 51 11118
* 11126 11127
+ 51 2623
+ 51 9764
* 11129 11130
= 11131 1
+ 11117 2621
+ 11127 11133
* 5 9768
+ 11135 2623
+ 11130 11136
= 11137 1
+ 11118 11133
+ 51 11139
+ 9764 11136
+ 51 11141
= 11142 313
+ 11135 1
+ 9764 11144
+ 9764 1
+ 11135 11146
= 11145 11147
+ 9787 8
+ 9787 1
+ 5 11150
= 11149 11151
all 11152
spec 34 11118 1825
spec 11153 11117 11154
spec 11148 2621 11155
refl 11140
law 11157
subst 11143 11139 11120 11156 11158
+ 11130 1
+ 51 11146
= 11160 11161
+ 9298 1
= 11163 10620
all 11164
spec 23 51 1825
spec 11165 11118 11166
spec 11162 11133 11167
subst 11138 11140 11121 11159 11168
* 51 11127
* 2621 11127
+ 11170 11171
* 51 11130
* 2623 11130
+ 11173 11174
= 11175 1
+ 11127 11171
+ 11130 11174
= 11178 11160
= 11174 1
+ 2621 11117
+ 2623 1
+ 1 2623
= 11182 11183
spec 15 2621 1825
spec 11184 11117 11185
* 2621 11118
+ 10084 11187
* 2623 51
* 2623 9764
+ 11189 11190
= 11191 1
+ 2621 11187
+ 2623 11190
= 11194 11182
= 11190 1
* 1 11115
* 5 11197
* 5 9767
* 17 11199
= 11200 1
* 64 11115
spec 10093 11115 10094
* 59 11115
* 69 9767
* 1 9767
= 11205 11206
= 70 11118
spec 66 5 1825
spec 11208 1 11209
refl 11204
law 11211
subst 11207 59 64 11210 11212
= 1 11205
spec 2647 1 2648
spec 84 11115 11215
subst 11214 11204 11198 11216 11212
subst 11201 11204 11202 11213 11217
subst 11201 11202 11117 11203 11218
* 17 11118
* 5 11220
* 112 9764
* 17 11222
= 11223 70
= 11222 1
* 11118 17
* 9764 1
* 5 335
= 11227 11228
spec 85 17 9635
spec 11229 17 11230
* 70 17
* 148 112
= 11233 2655
spec 2678 1 2679
refl 11232
law 11236
subst 11234 70 11118 11235 11237
= 1 11233
spec 10023 1 10024
spec 2646 17 11240
subst 11239 11232 11220 11241 11237
subst 11225 11232 11226 11238 11242
subst 11225 11226 11197 11231 11243
refl 11221
law 11245
subst 11224 11220 11197 11244 11246
spec 2689 11118 2690
subst 11196 11221 11198 11247 11248
subst 11196 11198 11117 11219 11249
refl 11193
law 11251
subst 11195 11187 11117 11250 11252
+ 1 11190
= 11191 11254
spec 53 2621 1825
refl 11188
law 11257
subst 11255 10084 2621 11256 11258
subst 11192 11193 11181 11253 11259
* 2623 313
+ 11189 2687
= 11261 11262
* 9789 8
* 9789 5
+ 11265 10017
= 11264 11266
all 11267
spec 74 2621 1825
spec 11268 51 11269
spec 11263 11118 11270
subst 11180 11188 11181 11260 11271
subst 11180 11181 11133 11186 11272
refl 11177
law 11274
subst 11179 11171 11133 11273 11275
+ 1 11174
= 11175 11277
= 11173 1
* 51 51
* 51 11118
+ 11280 11281
* 51 9764
+ 11280 11283
= 11284 1
+ 51 11281
+ 51 11283
= 11287 313
spec 56 11118 1825
refl 11286
law 11290
subst 11288 11281 11118 11289 11291
+ 1 11283
= 11284 11293
spec 56 51 1825
refl 11282
law 11296
subst 11294 11280 51 11295 11297
subst 11285 11286 11127 11292 11298
* 51 313
+ 11280 55
= 11300 11301
spec 10589 51 10590
spec 11302 11118 11303
subst 11279 11282 11127 11299 11304
refl 11172
law 11306
subst 11278 11170 11127 11305 11307
subst 11176 11177 11134 11276 11308
* 11129 1
+ 55 2687
= 11310 11311
spec 9302 2621 9303
spec 11312 11127 11313
subst 11132 11172 11134 11309 11314
subst 11132 11134 11121 11169 11315
* 11126 480
* 11129 11109
= 11318 11310
= 11109 1
+ 11118 51
+ 1 9764
= 11146 11322
spec 15 11118 1825
spec 11323 51 11324
s 11118
+ 9764 51
= 1 11327
= 11327 1
+ 11118 0
s 11330
+ 9764 0
s 11332
= 11333 193
add0 11118
law 11335
refl 11331
law 11337
subst 11334 11330 11118 11336 11338
addS 11118 0
law 11340
subst 11329 11331 11326 11339 11341
refl 11321
law 11343
subst 11328 11321 11326 11342 11344
= 11109 193
refl 480
law 11347
subst 11346 70 11118 11235 11348
subst 11320 11326 11321 11345 11349
subst 11320 11321 11127 11325 11350
refl 11317
law 11352
subst 11319 480 11127 11351 11353
* 1 11109
= 11123 11355
= 11122 1
+ 2621 51
spec 11184 51 11185
s 2621
+ 2623 51
= 1 11361
= 11361 1
+ 2621 0
s 11364
+ 2623 0
s 11366
= 11367 193
add0 2621
law 11369
refl 11365
law 11371
subst 11368 11364 2621 11370 11372
addS 2621 0
law 11374
subst 11363 11365 11360 11373 11375
refl 11358
law 11377
subst 11362 11358 11360 11376 11378
= 11122 193
refl 485
law 11381
subst 11380 69 2621 2680 11382
subst 11357 11360 11358 11379 11383
subst 11357 11358 11126 11359 11384
refl 486
law 11386
subst 11356 485 11126 11385 11387
subst 11125 11317 11128 11354 11388
subst 11125 11128 11121 11316 11389
subst 11124 486 11121 11390 11387
+ 11120 51
+ 9764 2623
+ 11135 11393
+ 11394 51
= 11395 1
+ 51 11119
+ 11117 11397
+ 11135 313
+ 51 11144
= 11399 11400
* 17 9792
+ 11402 8
+ 11402 1
+ 5 11404
= 11403 11405
all 11406
spec 34 11117 1825
spec 11407 51 11408
spec 11401 11119 11409
+ 11119 51
+ 11117 11411
+ 11393 51
+ 11135 11413
= 11414 11144
= 11413 1
+ 11118 11126
+ 9764 313
= 11418 11161
spec 11153 51 11154
spec 11419 2621 11420
+ 11118 11358
+ 9764 11361
= 11423 11146
refl 11422
law 11425
subst 11424 11358 11126 11359 11426
+ 11393 1
+ 9764 11182
= 11428 11429
+ 9787 5
+ 11431 1
= 11432 11149
all 11433
spec 23 11118 1825
spec 11434 2621 11435
spec 11430 51 11436
subst 11416 11422 11417 11427 11437
subst 11416 11417 11397 11421 11438
refl 11412
law 11440
subst 11415 11411 11397 11439 11441
+ 11394 1
+ 11135 11428
= 11443 11444
+ 11402 5
+ 11446 1
= 11447 11403
all 11448
spec 23 11117 1825
spec 11449 11119 11450
spec 11445 51 11451
subst 11396 11412 11398 11442 11452
subst 11396 11398 11121 11410 11453
s 11120
= 1 11395
+ 11120 0
s 11457
+ 11394 0
s 11459
= 11460 193
add0 11120
law 11462
refl 11458
law 11464
subst 11461 11457 11120 11463 11465
addS 11120 0
law 11467
subst 11396 11458 11455 11466 11468
refl 11392
law 11470
subst 11456 11392 11455 11469 11471
= 11113 193
= 11112 1
* 1 2621
+ 11475 5
+ 1 11476
* 17 11477
* 5 2623
+ 11479 17
+ 5 11480
* 112 11481
= 11482 1
* 17 11476
+ 70 11484
* 112 11480
+ 148 11486
= 11487 1
+ 11118 11484
+ 9764 11486
= 11490 11146
= 11486 1
* 17 11475
+ 11493 69
* 112 11479
+ 11495 430
= 11496 1
+ 11117 69
+ 11135 430
= 11499 11144
refl 11498
law 11501
subst 11500 69 2621 2680 11502
+ 1 430
= 11496 11504
= 11495 1
* 17 2621
* 1 11507
* 5 10478
= 11509 59
= 10478 1
* 2621 17
spec 2689 17 2690
* 69 17
= 10484 2655
refl 11514
law 11516
subst 11515 69 2621 2680 11517
= 1 10484
* 430 1
* 112 70
= 11520 11521
spec 10023 5 10024
spec 11522 17 11523
subst 11519 11514 11507 11524 11517
subst 11511 11514 11512 11518 11525
subst 11511 11512 11116 11513 11526
refl 11508
law 11528
subst 11510 11507 11116 11527 11529
* 11118 2621
spec 11229 2621 11230
* 70 2621
* 148 2623
= 11534 9766
refl 11533
law 11536
subst 11535 70 11118 11235 11537
= 1 11534
spec 2646 2621 11240
subst 11539 11533 11493 11540 11537
subst 11506 11533 11531 11538 11541
subst 11506 11531 11508 11532 11542
subst 11506 11508 11117 11530 11543
refl 11494
law 11545
subst 11505 11493 11117 11544 11546
subst 11497 11498 11133 11503 11547
+ 11479 1
* 112 11549
+ 11495 335
= 11550 11551
spec 9990 11475 9991
spec 11552 5 11553
subst 11492 11494 11133 11548 11554
refl 11489
law 11556
subst 11491 11484 11133 11555 11557
+ 1 11486
= 11487 11559
refl 11485
law 11561
subst 11560 70 11118 11235 11562
subst 11488 11489 11139 11558 11563
spec 9990 1 9991
spec 9147 11476 11565
subst 11483 11485 11139 11564 11566
subst 11483 11139 11120 11156 11567
= 11112 335
= 11111 1
+ 11476 1
+ 11480 5
= 11572 1
+ 11475 13
+ 11479 8
+ 5 11549
= 11575 11576
* 17 9789
+ 11578 8
+ 11578 1
+ 5 11580
= 11579 11581
all 11582
spec 34 11475 1825
spec 11583 1 11584
spec 11577 5 11585
+ 11475 8
+ 11479 18
= 11588 11549
refl 11587
law 11590
subst 11589 8 13 9346 11591
+ 11480 1
+ 11479 25
= 11593 11594
+ 11578 5
+ 11596 1
= 11597 11579
all 11598
spec 23 11475 1825
spec 11599 5 11600
spec 11595 1 11601
subst 11573 11587 11574 11592 11602
subst 11573 11574 11477 11586 11603
= 11111 13
= 11110 1
* 5 11127
* 17 11130
= 11608 1
+ 5 11475
spec 8470 11475 8471
* 5 11118
+ 9131 11612
* 17 9764
+ 9134 11614
= 11615 1
+ 5 11612
+ 17 11614
= 11618 25
= 11614 1
* 64 17
spec 10093 17 10094
* 59 17
* 69 112
= 11624 2655
refl 11623
law 11626
subst 11625 59 64 11210 11627
= 1 11624
spec 84 17 11215
subst 11629 11623 11612 11630 11627
subst 11620 11623 11621 11628 11631
subst 11620 11621 11475 11622 11632
refl 11617
law 11634
subst 11619 11612 11475 11633 11635
+ 1 11614
= 11615 11637
refl 11613
law 11639
subst 11638 9131 5 9157 11640
subst 11616 11617 11610 11636 11641
spec 9164 11118 9165
subst 11609 11613 11610 11642 11643
subst 11609 11610 11476 11611 11644
= 11110 70
refl 481
law 11647
subst 11646 480 11127 11351 11648
subst 11606 11607 11476 11645 11649
refl 482
law 11651
subst 11605 481 11476 11650 11652
subst 11570 11571 11477 11604 11653
refl 483
law 11655
subst 11569 482 11477 11654 11656
subst 11474 11478 11120 11568 11657
refl 484
law 11659
subst 11473 483 11120 11658 11660
subst 11114 11455 11392 11472 11661
subst 11114 11392 11121 11454 11662
subst 11114 11121 486 11391 11663
gen 11664
gen 11665
gen 11666
mp 490 11108 11667
intro 11668
* 5793 5
* 6418 1
s 11671
= 11670 11672
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
all 11677
imp 11678 89
= 58 446
imp 11680 89
all 11681
spec 7209 193 1825
spec 317 1 1825
mp 317 11683 11684
imp 710 186
imp 7064 11686
spec 10759 17 10760
spec 11687 112 11688
+ 193 5
= 11690 17
spec 499 5 1825
+ 6 17
= 11693 1
+ 51 13
+ 168 5
= 1 11696
= 11696 1
+ 51 17
+ 11699 5
= 11700 1
+ 51 18
= 11702 313
refl 10620
law 11704
subst 11703 8 13 9346 11705
+ 11699 1
+ 51 25
= 11707 11708
spec 11165 5 11166
spec 11709 1 11710
subst 11701 10620 11695 11706 11711
= 11696 13
= 168 1
+ 5 51
spec 8470 51 8471
+ 17 51
= 1 11717
= 11717 1
+ 5 0
s 11720
+ 17 0
s 11722
= 11723 193
add0 5
law 11725
refl 11721
law 11727
subst 11724 11720 5 11726 11728
addS 5 0
law 11730
subst 11719 11721 6 11729 11731
refl 11715
law 11733
subst 11718 11715 6 11732 11734
subst 11714 11715 9298 11716 11735
refl 7
law 11737
subst 11713 6 9298 11736 11738
subst 11698 11163 11695 11712 11739
subst 11697 7 11695 11740 11738
+ 313 5
spec 11165 1 11166
spec 11164 5 11743
= 11693 42
= 6 1
+ 1 51
spec 15 1 1825
spec 14 51 11748
= 1 11715
= 11715 1
+ 1 0
s 11752
= 11721 193
add0 1
law 11755
refl 11753
law 11757
subst 11754 11752 1 11756 11758
addS 1 0
law 11760
subst 11751 11753 193 11759 11761
refl 11747
law 11763
subst 11750 11747 193 11762 11764
subst 11746 11747 313 11749 11765
refl 11690
law 11767
subst 11745 193 313 11766 11768
subst 11694 11742 11695 11744 11769
subst 11694 11695 7 11741 11770
subst 11694 7 17 1825 11771
mp 11691 11692 11772
intro 11773
mp 501 11689 11774
mp 1311 11775 1825
mp 8492 11685 11776
* 7363 5
s 11031
= 11778 11779
imp 11780 89
all 11781
imp 11782 89
imp 11783 89
all 11784
imp 11785 89
* 5793 1
* 5792 5792
* 5792 11788
s 11789
= 11787 11790
imp 11791 89
all 11792
= 313 5792
imp 11794 89
all 11795
imp 11796 89
spec 428 458 1825
spec 4742 446 4743
mp 4732 11799 4745
mp 7256 11800 1825
mp 11797 11798 11801
* 638 765
s 11803
* 11804 5
s 11016
= 11805 11806
imp 11807 89
all 11808
imp 11809 89
imp 11810 89
all 11811
imp 11812 89
* 636 17
* 636 7362
* 11814 11815
+ 11816 5
* 7363 11817
= 11818 11779
imp 11819 89
all 11820
imp 11821 89
* 380 5792
* 4261 11823
+ 11824 1
spec 11811 11825 1825
* 5793 11825
* 6418 11824
s 11828
= 11827 11829
spec 11820 11824 1825
= 11818 1
* 5793 11824
+ 11833 11787
* 7363 11816
+ 11835 11778
= 11836 1
+ 11833 11790
* 7362 7362
* 7362 11839
s 11840
+ 11835 11841
= 11842 1
* 591 11824
s 11844
+ 11833 11845
* 6356 11816
s 11847
+ 11835 11848
= 11849 1
+ 5793 591
* 11851 11824
s 11852
+ 7363 6356
* 11854 11816
s 11855
* 1 11816
s 11857
= 11856 11858
= 1 6447
= 6447 1
+ 380 168
* 11862 590
s 11863
+ 636 380
* 11865 597
s 11866
= 11867 1
+ 5792 591
s 11869
= 1 11854
+ 7363 1
+ 7362 1
s 11873
= 11872 11874
spec 11 5792 1825
spec 11875 591 11876
refl 11851
law 11878
subst 11871 11851 11870 11877 11879
= 11867 193
* 11865 1
+ 646 385
= 11882 11883
+ 638 5
* 11885 1
+ 4621 59
= 11886 11887
all 11888
spec 80 380 1825
spec 11889 168 11890
spec 11884 590 11891
refl 11864
law 11893
subst 11881 11863 11869 11892 11894
subst 11868 11870 11851 11880 11895
s 3747
= 6447 11897
+ 380 17
s 11899
= 1 11865
addS 380 17
law 11902
refl 11862
law 11904
subst 11901 11862 11900 11903 11905
= 638 193
+ 636 112
= 1 11908
refl 11899
law 11910
subst 11909 11899 127 1825 11911
refl 636
law 11913
subst 11907 127 11899 11912 11914
subst 9309 11900 11862 11906 11915
refl 6418
law 11917
subst 11898 636 11862 11916 11918
subst 11861 11864 11851 11896 11919
subst 11860 6418 11851 11920 11918
refl 11853
law 11922
subst 11859 11851 6418 11921 11923
+ 11833 11844
s 11925
+ 11835 11847
s 11927
= 11928 193
= 1 11855
* 11854 1
* 7363 1
* 6356 1
+ 11932 11933
= 11931 11934
+ 11804 5
* 11936 1
* 11804 1
+ 11938 59
= 11937 11939
all 11940
spec 80 5793 1825
spec 11941 591 11942
spec 11935 11824 11943
refl 11852
law 11945
subst 11930 11852 11925 11944 11946
refl 11926
law 11948
subst 11929 11925 11852 11947 11949
addS 11833 11844
law 11951
subst 11850 11926 11853 11950 11952
subst 11850 11853 11829 11924 11953
+ 11835 193
= 11842 11955
= 1 11847
= 11847 1
* 168 4261
* 590 11823
* 11959 11960
* 597 11815
* 1 11962
= 11963 11840
* 380 11814
= 1 11965
= 11965 1
* 380 278
* 636 5544
= 11969 646
refl 11968
law 11971
subst 11970 278 590 1825 11972
+ 11479 9764
+ 2621 11974
+ 5 11975
= 1 11969
= 11969 1
+ 5 2621
* 9931 11979
* 9279 9770
= 11981 1
+ 11979 11974
+ 9770 1
+ 17 11182
= 11984 11985
spec 9038 2621 9039
spec 11986 11974 11987
* 51 11979
* 112 11979
+ 11989 11990
* 51 9770
* 127 9770
+ 11992 11993
= 11994 1
+ 11979 11990
+ 9770 11993
= 11997 11984
= 11993 1
+ 9764 11479
+ 1 9787
= 11150 12001
spec 15 9764 1825
spec 12002 11479 12003
* 112 2621
+ 148 12005
* 127 2623
+ 146 12007
= 12008 1
+ 9764 12005
+ 9787 12007
= 12011 11150
= 12007 1
* 5 430
* 17 3963
= 12015 70
refl 12014
law 12017
subst 12016 430 2623 10184 12018
* 9764 17
* 9787 1
* 17 9638
= 12021 12022
spec 2647 112 2648
spec 12023 17 12024
* 148 17
* 146 112
= 12027 2655
refl 12026
law 12029
subst 12028 148 9764 10519 12030
= 1 12027
* 146 1
* 127 70
= 12033 12034
spec 10494 5 10495
spec 12035 17 12036
subst 12032 12026 12005 12037 12030
subst 12013 12026 12020 12031 12038
subst 12013 12020 12014 12025 12039
subst 12013 12014 11479 12019 12040
refl 12010
law 12042
subst 12012 12005 11479 12041 12043
+ 1 12007
= 12008 12045
refl 12006
law 12047
subst 12046 148 9764 10519 12048
subst 12009 12010 12000 12044 12049
* 127 25
+ 146 9638
= 12051 12052
* 446 8
+ 2651 9295
= 12054 12055
all 12056
spec 74 112 1825
spec 12057 5 12058
spec 12053 2621 12059
subst 11999 12006 12000 12050 12060
subst 11999 12000 11974 12004 12061
refl 11996
law 12063
subst 11998 11990 11974 12062 12064
+ 1 11993
= 11994 12066
= 11992 1
* 51 2621
+ 244 12069
+ 4876 10564
= 12071 1
+ 5 12069
+ 17 10564
= 12074 25
spec 56 2621 1825
refl 12073
law 12077
subst 12075 12069 2621 12076 12078
+ 1 10564
= 12071 12080
refl 12070
law 12082
subst 12081 244 5 10578 12083
subst 12072 12073 11979 12079 12084
spec 10585 2621 10591
subst 12068 12070 11979 12085 12086
refl 11991
law 12088
subst 12067 11989 11979 12087 12089
subst 11995 11996 11983 12065 12090
spec 10686 11979 10687
subst 11982 11991 11983 12091 12092
subst 11982 11983 11976 11988 12093
* 9931 278
* 9279 5544
= 12096 10684
= 5544 1
* 11699 5
* 9931 17
= 12100 1
+ 244 69
+ 4876 430
= 12103 1
+ 5 69
+ 17 430
= 12106 25
refl 12105
law 12108
subst 12107 69 2621 2680 12109
= 12103 11504
refl 12102
law 12112
subst 12111 244 5 10578 12113
subst 12104 12105 11979 12110 12114
= 10665 10668
spec 9302 17 9303
spec 12116 5 12117
subst 12101 12102 11979 12115 12118
= 5544 11118
= 380 1
spec 6879 51 6880
= 1 10138
= 10138 1
= 10143 193
add0 17
law 12126
refl 11723
law 12128
subst 12125 11722 17 12127 12129
addS 17 0
law 12131
subst 12124 11723 168 12130 12132
refl 11717
law 12134
subst 12123 11717 168 12133 12135
subst 12121 11717 11699 12122 12136
refl 278
law 12138
subst 12120 168 11699 12137 12139
subst 12098 12099 11979 12119 12140
refl 12095
law 12142
subst 12097 278 11979 12141 12143
* 1 5544
= 11969 12145
subst 12146 380 9931 10156 11972
subst 11978 12095 11980 12144 12147
subst 11978 11980 11976 12094 12148
subst 11977 11968 11976 12149 11972
+ 5 9764
* 11699 12151
+ 17 9787
* 9931 12153
= 12154 1
+ 2621 11479
+ 12151 12156
+ 2623 11578
+ 12153 12158
= 12159 1
+ 9764 12156
+ 5 12161
+ 9787 12158
+ 17 12163
= 12164 25
= 12163 1
+ 2621 12000
+ 9787 11578
+ 2623 12168
= 12169 11182
refl 12167
law 12171
subst 12170 12000 11974 12004 12172
+ 9787 11182
+ 2623 11150
= 12174 12175
+ 9902 8
+ 9902 1
+ 5 12178
= 12177 12179
all 12180
spec 34 9764 1825
spec 12181 2621 12182
spec 12176 11479 12183
subst 12166 12167 11975 12173 12184
refl 12162
law 12186
subst 12165 12161 11975 12185 12187
+ 12153 1
+ 17 11150
= 12189 12190
spec 9038 9764 9039
spec 12191 12156 12192
subst 12160 12162 11976 12188 12193
* 51 12151
* 17 12151
+ 12195 12196
* 51 12153
* 112 12153
+ 12198 12199
= 12200 1
+ 12151 12196
+ 12153 12199
= 12203 12189
= 12199 1
+ 69 11614
* 112 9787
+ 430 12207
= 12208 1
+ 2621 11614
+ 2623 12207
= 12211 11182
= 12207 1
* 2621 112
spec 2689 112 2690
* 430 127
= 12216 9630
refl 11624
law 12218
subst 12217 69 2621 2680 12219
= 1 12216
spec 11522 112 11523
subst 12221 11624 11614 12222 12219
subst 12213 11624 12214 12220 12223
subst 12213 12214 11479 12215 12224
refl 12210
law 12226
subst 12212 11614 11479 12225 12227
+ 1 12207
= 12208 12229
refl 12206
law 12231
subst 12230 69 2621 2680 12232
subst 12209 12210 12156 12228 12233
* 112 25
+ 430 335
= 12235 12236
spec 9990 5 9991
spec 12237 9764 12238
subst 12205 12206 12156 12234 12239
refl 12202
law 12241
subst 12204 12196 12156 12240 12242
+ 1 12199
= 12200 12244
= 12198 1
+ 244 11283
* 51 9787
+ 4876 12248
= 12249 1
+ 5 11283
+ 17 12248
= 12252 25
spec 56 9764 1825
refl 12251
law 12255
subst 12253 11283 9764 12254 12256
+ 1 12248
= 12249 12258
refl 12247
law 12260
subst 12259 244 5 10578 12261
subst 12250 12251 12151 12257 12262
spec 10585 9764 10591
subst 12246 12247 12151 12263 12264
refl 12197
law 12266
subst 12245 12195 12151 12265 12267
subst 12201 12202 12157 12243 12268
spec 12116 12151 12117
subst 12155 12197 12157 12269 12270
subst 12155 12157 11976 12194 12271
* 11699 4261
* 9931 11814
= 12274 10665
= 11814 1
* 9931 5
* 9279 17
= 12278 1
+ 244 148
+ 4876 146
= 12281 1
+ 5 148
+ 17 146
= 12284 25
refl 12283
law 12286
subst 12285 148 9764 10519 12287
+ 1 146
= 12281 12289
refl 12280
law 12291
subst 12290 244 5 10578 12292
subst 12282 12283 12151 12288 12293
spec 10686 5 10687
subst 12279 12280 12151 12294 12295
= 11814 11118
refl 4261
law 12298
subst 12297 380 9931 10156 12299
subst 12276 12277 12151 12296 12300
refl 12273
law 12302
subst 12275 4261 12151 12301 12303
* 1 11814
= 11965 12305
refl 11959
law 12307
subst 12306 168 11699 12137 12308
subst 11967 12273 12152 12304 12309
subst 11967 12152 11976 12272 12310
subst 11967 11976 11968 12150 12311
subst 11967 11968 5792 11973 12312
subst 11966 11959 5792 12313 12308
* 7362 1
= 12315 11840
= 1 11962
= 11962 1
* 590 380
* 12319 5792
* 597 636
* 12321 7362
* 1 7362
= 12322 12323
spec 3761 380 3762
refl 12320
law 12326
subst 12324 12319 5792 12325 12327
= 1 12322
* 12321 1
* 597 646
= 12330 12331
spec 3792 380 3793
spec 12332 5792 12333
subst 12329 12320 11960 12334 12327
subst 12318 12320 11788 12328 12335
refl 11960
law 12337
subst 12317 11960 11788 12336 12338
refl 11789
law 12340
subst 12316 11788 11960 12339 12341
subst 11964 5792 11959 12314 12342
* 11814 1
* 6356 12344
* 11965 2603
= 12345 12346
* 6402 59
* 765 1
* 643 12349
= 12348 12350
all 12351
* 4633 59
* 952 70
= 12353 12354
all 12355
all 12356
spec 436 168 1825
spec 12357 590 12358
spec 12352 4261 12359
spec 12347 11823 12360
subst 11958 11961 11789 12343 12361
refl 11844
law 12363
subst 11957 11844 11789 12362 12364
refl 11838
law 12366
subst 11956 11789 11844 12365 12367
subst 11843 11846 11829 11954 12368
+ 11835 1
= 11836 12370
refl 11834
law 12372
subst 12371 11787 11790 1825 12373
subst 11837 11838 11829 12369 12374
+ 11816 1
* 7363 12376
+ 11835 11932
= 12377 12378
* 11804 8
+ 11805 11938
= 12380 12381
all 12382
spec 74 5793 1825
spec 12383 11824 12384
spec 12379 1 12385
subst 11832 11834 11829 12375 12386
mp 11830 11831 12387
intro 12388
mp 11822 11826 12389
intro 12390
mp 11813 1825 12391
intro 12392
gen 12393
mp 11793 11802 12394
intro 12395
dne 12396
mp 11786 1825 12397
intro 12398
gen 12399
mp 11682 11777 12400
intro 12401
dne 12402
mp 11679 1825 12403
intro 12404
gen 12405
mp 233 1825 12406
intro 12407
dne 12408
intro 12409
intro 12410
intro 12411
intro 12412
gen 12413
gen 12414
gen 12415
gen 12416
mp 479 11669 12417
intro 12418
* 3963 69
= 12420 1
* 112 83
* 112 69
* 127 12423
= 12424 1
* 112 10092
* 146 148
= 1 12427
spec 12035 70 12036
refl 432
law 12430
subst 12428 432 12426 12429 12431
= 12424 9638
= 12423 1
* 17 148
= 1 12435
= 12435 1
= 12435 70
refl 10092
law 12439
subst 12438 70 11118 11235 12440
subst 12437 11612 11475 11633 12441
subst 12436 10092 11475 12442 12440
* 17 64
= 12005 1
* 1 69
= 12014 59
refl 12446
law 12448
subst 12447 69 2621 2680 12449
* 11118 5
spec 11229 5 11230
* 70 5
= 12026 11118
refl 12453
law 12455
subst 12454 70 11118 11235 12456
= 1 12026
spec 2646 5 11240
subst 12458 12453 12444 12459 12456
subst 12445 12453 12451 12457 12460
subst 12445 12451 12446 12452 12461
subst 12445 12446 11475 12450 12462
= 12423 335
refl 83
law 12465
subst 12464 59 64 11210 12466
subst 12434 12444 11475 12463 12467
subst 12434 11475 10092 12443 12468
refl 12422
law 12470
subst 12433 83 10092 12469 12471
subst 12425 12426 432 12432 12472
spec 10493 59 10496
subst 12421 12422 432 12473 12474
gen 12475
gen 12476
gen 12477
gen 12478
mp 437 12419 12479
intro 12480
spec 419 1 1825
mp 326 12482 1825
* 17 11115
s 12484
= 979 12485
imp 12486 89
all 12487
imp 12488 89
s 59
* 6 12490
= 12491 423
spec 12487 12490 1825
s 64
* 193 12494
* 1 1
* 1 12496
s 12497
= 12495 12498
subst 4725 5 193 1825 4727
* 6 5
s 12501
* 6037 12502
= 12503 1
+ 12496 12497
+ 12496 12505
+ 12496 12506
+ 1 12507
+ 1 12508
+ 1 12509
+ 51 12510
+ 51 12511
* 193 193
* 193 12513
s 12514
* 6 6
* 6 12516
s 12517
= 1 12518
= 12518 1
+ 12511 51
+ 421 422
+ 421 12522
+ 421 12523
+ 5 12524
+ 5 12525
+ 5 12526
+ 51 12527
+ 12528 51
= 12529 1
+ 12510 51
+ 51 12531
+ 12527 51
+ 51 12533
= 12534 313
= 12533 1
+ 51 12509
+ 1 12537
spec 10621 12509 10623
+ 12509 51
+ 1 12540
+ 12526 51
+ 5 12542
= 12543 8
= 12542 1
+ 51 12508
+ 1 12546
spec 10621 12508 10623
+ 12508 51
+ 1 12549
+ 12525 51
+ 5 12551
= 12552 8
= 12551 1
+ 51 12507
+ 1 12555
spec 10621 12507 10623
+ 12507 51
+ 1 12558
+ 12524 51
+ 5 12560
= 12561 8
= 12560 1
+ 51 12506
+ 12496 12564
+ 421 313
+ 421 1
+ 51 12567
= 12566 12568
+ 11115 8
+ 11115 1
+ 5 12571
= 12570 12572
all 12573
spec 34 12496 1825
spec 12574 51 12575
spec 12569 12506 12576
+ 12506 51
+ 12496 12578
+ 12523 51
+ 421 12580
= 12581 12567
= 12580 1
+ 51 12505
+ 12496 12584
spec 12569 12505 12576
+ 12505 51
+ 12496 12587
+ 12522 51
+ 421 12589
= 12590 12567
= 12589 1
+ 51 12497
+ 12496 12593
spec 12569 12497 12576
+ 12497 51
+ 12496 12596
+ 422 51
+ 421 12598
= 12599 12567
+ 422 1
+ 1 422
= 12601 12602
spec 15 12497 1825
spec 12603 51 12604
refl 12597
law 12606
subst 12600 12596 12593 12605 12607
+ 12522 1
+ 421 12601
= 12609 12610
+ 11115 5
+ 12612 1
= 12613 12570
all 12614
spec 23 12496 1825
spec 12615 12497 12616
spec 12611 51 12617
subst 12592 12597 12594 12608 12618
subst 12592 12594 12584 12595 12619
refl 12588
law 12621
subst 12591 12587 12584 12620 12622
+ 12523 1
+ 421 12609
= 12624 12625
spec 12615 12505 12616
spec 12626 51 12627
subst 12583 12588 12585 12623 12628
subst 12583 12585 12564 12586 12629
refl 12579
law 12631
subst 12582 12578 12564 12630 12632
+ 12524 1
+ 421 12624
= 12634 12635
spec 12615 12506 12616
spec 12636 51 12637
subst 12563 12579 12565 12633 12638
subst 12563 12565 12555 12577 12639
refl 12559
law 12641
subst 12562 12558 12555 12640 12642
+ 12525 1
+ 5 12634
= 12644 12645
spec 22 12507 9080
spec 12646 51 12647
subst 12554 12559 12556 12643 12648
subst 12554 12556 12546 12557 12649
refl 12550
law 12651
subst 12553 12549 12546 12650 12652
+ 12526 1
+ 5 12644
= 12654 12655
spec 22 12508 9080
spec 12656 51 12657
subst 12545 12550 12547 12653 12658
subst 12545 12547 12537 12548 12659
refl 12541
law 12661
subst 12544 12540 12537 12660 12662
+ 12527 1
+ 5 12654
= 12664 12665
spec 22 12509 9080
spec 12666 51 12667
subst 12536 12541 12538 12663 12668
subst 12536 12538 12511 12539 12669
refl 12532
law 12671
subst 12535 12531 12511 12670 12672
+ 12528 1
+ 51 12664
= 12674 12675
spec 11165 12510 11166
spec 12676 51 12677
subst 12530 12532 12512 12673 12678
s 12511
= 1 12529
+ 12511 0
s 12682
+ 12528 0
s 12684
= 12685 193
add0 12511
law 12687
refl 12683
law 12689
subst 12686 12682 12511 12688 12690
addS 12511 0
law 12692
subst 12530 12683 12680 12691 12693
refl 12521
law 12695
subst 12681 12521 12680 12694 12696
= 12518 193
= 12517 1
+ 1 12496
+ 1 12700
+ 51 12701
* 313 12702
+ 5 421
+ 5 12704
+ 51 12705
* 9298 12706
= 12707 1
+ 1 12506
+ 12702 12709
+ 5 12523
+ 12706 12711
= 12712 1
+ 12701 12709
+ 51 12714
+ 12705 12711
+ 51 12716
= 12717 313
= 12716 1
+ 12700 12709
+ 1 12720
+ 12704 12711
+ 5 12722
= 12723 8
= 12722 1
+ 12496 12709
+ 1 12726
+ 421 12711
+ 5 12728
= 12729 8
+ 421 8
+ 5 12567
= 12731 12732
spec 12574 1 12575
spec 12733 12506 12734
refl 12727
law 12736
subst 12730 12726 12508 12735 12737
+ 12704 1
= 12739 12732
spec 22 12496 9080
spec 12740 12709 12741
subst 12725 12727 12509 12738 12742
refl 12721
law 12744
subst 12724 12720 12509 12743 12745
+ 12705 1
+ 5 12739
= 12747 12748
spec 22 12700 9080
spec 12749 12709 12750
subst 12719 12721 12510 12746 12751
refl 12715
law 12753
subst 12718 12714 12510 12752 12754
+ 12706 1
+ 51 12747
= 12756 12757
spec 11165 12701 11166
spec 12758 12709 12759
subst 12713 12715 12511 12755 12760
* 51 12702
* 1 12702
+ 12762 12763
* 51 12706
* 5 12706
+ 12765 12766
= 12767 1
+ 12702 12763
+ 12706 12766
= 12770 12756
= 12766 1
* 1 12701
+ 52 12773
* 5 12705
+ 9131 12775
= 12776 1
+ 1 12773
+ 5 12775
= 12779 8
= 12775 1
* 1 12700
+ 12496 12782
* 5 12704
+ 421 12784
= 12785 12567
* 5 8
+ 421 59
= 12787 12788
spec 73 1 9185
spec 12789 12496 12790
refl 12783
law 12792
subst 12786 12782 12505 12791 12793
spec 12789 12700 12790
subst 12781 12783 12506 12794 12795
refl 12778
law 12797
subst 12780 12773 12506 12796 12798
+ 1 12775
= 12776 12800
refl 12774
law 12802
subst 12801 52 1 2189 12803
subst 12777 12778 12709 12799 12804
spec 9199 12701 9200
subst 12772 12774 12709 12805 12806
refl 12769
law 12808
subst 12771 12763 12709 12807 12809
+ 1 12766
= 12767 12811
= 12765 1
* 51 12701
+ 11280 12814
* 51 12705
+ 11280 12816
= 12817 1
+ 51 12814
+ 51 12816
= 12820 313
= 12816 1
* 51 12700
+ 55 12823
* 51 12704
+ 244 12825
= 12826 1
+ 1 12823
+ 5 12825
= 12829 8
= 12825 1
* 51 12496
+ 55 12832
* 51 421
+ 244 12834
= 12835 1
+ 1 12832
+ 5 12834
= 12838 8
spec 56 12496 1825
refl 12837
law 12841
subst 12839 12832 12496 12840 12842
+ 1 12834
= 12835 12844
refl 12833
law 12846
subst 12845 55 1 2191 12847
subst 12836 12837 12700 12843 12848
spec 10589 1 10590
spec 10588 12496 12850
subst 12831 12833 12700 12849 12851
refl 12828
law 12853
subst 12830 12823 12700 12852 12854
+ 1 12825
= 12826 12856
refl 12824
law 12858
subst 12857 55 1 2191 12859
subst 12827 12828 12701 12855 12860
spec 10588 12700 12850
subst 12822 12824 12701 12861 12862
refl 12819
law 12864
subst 12821 12814 12701 12863 12865
+ 1 12816
= 12817 12867
refl 12815
law 12869
subst 12868 11280 51 11295 12870
subst 12818 12819 12702 12866 12871
spec 11302 12701 11303
subst 12813 12815 12702 12872 12873
refl 12764
law 12875
subst 12812 12762 12702 12874 12876
subst 12768 12769 12710 12810 12877
spec 9302 1 9303
spec 9301 12702 12879
subst 12708 12764 12710 12878 12880
subst 12708 12710 12511 12761 12881
* 313 12513
* 9298 12516
= 12884 9299
= 12516 1
* 313 313
* 9298 9298
= 12888 1
+ 313 12700
spec 11164 12700 11743
* 1 313
+ 11300 12892
* 51 9298
* 5 9298
+ 12894 12895
= 12896 1
+ 313 12892
+ 9298 12895
= 12899 11163
= 12895 1
+ 52 12496
+ 9131 421
+ 1 421
= 12903 12904
refl 12902
law 12906
subst 12905 52 1 2189 12907
spec 9199 1 9200
subst 12901 12902 12700 12908 12909
refl 12898
law 12911
subst 12900 12892 12700 12910 12912
+ 1 12895
= 12896 12914
= 12894 1
+ 11280 244
= 12917 1
+ 51 55
+ 51 244
= 12920 313
refl 12919
law 12922
subst 12921 55 1 2191 12923
+ 1 244
= 12917 12925
refl 11301
law 12927
subst 12926 11280 51 11295 12928
subst 12918 12919 313 12924 12929
spec 11302 1 11303
subst 12916 11301 313 12930 12931
refl 12893
law 12933
subst 12915 11300 313 12932 12934
subst 12897 12898 12890 12913 12935
spec 9301 313 12879
subst 12889 12893 12890 12936 12937
subst 12889 12890 12702 12891 12938
* 313 193
* 9298 6
= 12941 9299
refl 12940
law 12943
subst 12942 193 313 11766 12944
* 1 6
= 12516 12946
refl 12513
law 12948
subst 12947 193 313 11766 12949
subst 12886 12940 12887 12945 12950
subst 12886 12887 12702 12939 12951
refl 12883
law 12953
subst 12885 12513 12702 12952 12954
* 1 12516
= 12517 12956
refl 12514
law 12958
subst 12957 193 313 11766 12959
subst 12699 12883 12703 12955 12960
subst 12699 12703 12511 12882 12961
refl 12515
law 12963
subst 12698 12514 12511 12962 12964
subst 12520 12680 12521 12697 12965
subst 12520 12521 12512 12679 12966
subst 12519 12515 12512 12967 12964
+ 51 313
+ 51 12700
* 12969 12970
+ 51 9298
+ 51 12704
* 12972 12973
= 12974 1
+ 1 12709
+ 51 12976
+ 12970 12977
+ 5 12711
+ 51 12979
+ 12973 12980
= 12981 1
+ 12700 12977
+ 51 12983
+ 12704 12980
+ 51 12985
= 12986 313
= 12985 1
+ 12496 12977
+ 1 12989
+ 421 12980
+ 5 12991
= 12992 8
= 12991 1
+ 12496 12976
+ 51 12995
+ 421 12979
+ 51 12997
= 12998 313
= 12997 1
spec 12733 12709 12734
subst 13000 12727 12509 12738 13001
refl 12996
law 13003
subst 12999 12995 12509 13002 13004
spec 12569 12976 12576
subst 12994 12996 12537 13005 13006
refl 12990
law 13008
subst 12993 12989 12537 13007 13009
spec 12740 12977 12741
subst 12988 12990 12538 13010 13011
subst 12988 12538 12511 12539 13012
refl 12984
law 13014
subst 12987 12983 12511 13013 13015
+ 12973 1
+ 51 12739
= 13017 13018
spec 11165 12700 11166
spec 13019 12977 13020
subst 12982 12984 12512 13016 13021
* 51 12970
* 313 12970
+ 13023 13024
* 51 12973
* 9298 12973
+ 13026 13027
= 13028 1
+ 12970 13024
+ 12973 13027
= 13031 13017
= 13027 1
+ 1 12505
+ 12970 13034
+ 5 12522
+ 12973 13036
= 13037 1
+ 12700 13034
+ 51 13039
+ 12704 13036
+ 51 13041
= 13042 313
= 13041 1
+ 12496 13034
+ 1 13045
+ 421 13036
+ 5 13047
= 13048 8
spec 12733 12505 12734
refl 13046
law 13051
subst 13049 13045 12709 13050 13052
spec 12740 13034 12741
subst 13044 13046 12976 13053 13054
refl 13040
law 13056
subst 13043 13039 12976 13055 13057
spec 13019 13034 13020
subst 13038 13040 12977 13058 13059
* 1 12970
+ 13023 13061
* 5 12973
+ 13026 13063
= 13064 1
+ 12970 13061
+ 12973 13063
= 13067 13017
= 13063 1
+ 52 12782
+ 9131 12784
= 13071 1
+ 1 12782
+ 5 12784
= 13074 8
refl 13073
law 13076
subst 13075 12782 12505 12791 13077
+ 1 12784
= 13071 13079
refl 13070
law 13081
subst 13080 52 1 2189 13082
subst 13072 13073 13034 13078 13083
spec 9199 12700 9200
subst 13069 13070 13034 13084 13085
refl 13066
law 13087
subst 13068 13061 13034 13086 13088
+ 1 13063
= 13064 13090
= 13026 1
+ 11280 12823
+ 11280 12825
= 13094 1
+ 51 12823
+ 51 12825
= 13097 313
refl 13096
law 13099
subst 13098 12823 12700 12852 13100
= 13094 12856
refl 13093
law 13103
subst 13102 11280 51 11295 13104
subst 13095 13096 12970 13101 13105
spec 11302 12700 11303
subst 13092 13093 12970 13106 13107
refl 13062
law 13109
subst 13091 13023 12970 13108 13110
subst 13065 13066 13035 13089 13111
spec 9301 12970 12879
subst 13033 13062 13035 13112 13113
subst 13033 13035 12977 13060 13114
refl 13030
law 13116
subst 13032 13024 12977 13115 13117
+ 1 13027
= 13028 13119
refl 13025
law 13121
subst 13120 13023 12970 13108 13122
subst 13029 13030 12978 13118 13123
* 12972 1
+ 55 9299
= 13125 13126
spec 9302 313 9303
spec 13127 12970 13128
subst 12975 13025 12978 13124 13129
subst 12975 12978 12512 13022 13130
* 193 1
s 13132
* 12969 13133
* 12972 12502
= 13135 13125
= 12502 1
+ 12700 51
+ 12704 51
= 13139 1
+ 51 12496
+ 1 13141
spec 10621 12496 10623
+ 12496 51
+ 1 13144
+ 421 51
+ 5 13146
= 13147 8
= 12567 12904
spec 15 12496 1825
spec 13149 51 13150
refl 13145
law 13152
subst 13148 13144 13141 13151 13153
spec 12740 51 12741
subst 13140 13145 13142 13154 13155
subst 13140 13142 12970 13143 13156
s 12700
= 1 13139
+ 12700 0
s 13160
+ 12704 0
s 13162
= 13163 193
add0 12700
law 13165
refl 13161
law 13167
subst 13164 13160 12700 13166 13168
addS 12700 0
law 13170
subst 13140 13161 13158 13169 13171
refl 13138
law 13173
subst 13159 13138 13158 13172 13174
= 12502 193
= 12501 1
* 313 1
* 9298 5
= 13179 1
+ 55 12496
+ 244 421
= 13182 12904
refl 13181
law 13184
subst 13183 55 1 2191 13185
spec 9301 1 12879
subst 13180 13181 12700 13186 13187
= 12501 64
refl 13132
law 13190
subst 13189 193 313 11766 13191
subst 13177 13178 12700 13188 13192
refl 13133
law 13194
subst 13176 13132 12700 13193 13195
subst 13137 13158 13138 13175 13196
subst 13137 13138 12970 13157 13197
refl 13134
law 13199
subst 13136 13133 12970 13198 13200
* 1 12502
= 12503 13202
s 193
= 6037 1
+ 313 51
+ 9298 51
= 13207 1
+ 51 11747
+ 51 11715
= 13210 313
refl 13209
law 13212
subst 13211 11747 313 11749 13213
spec 11164 51 11743
subst 13208 13209 12969 13214 13215
s 313
= 1 13207
+ 313 0
s 13219
+ 9298 0
s 13221
= 13222 193
add0 313
law 13224
refl 13220
law 13226
subst 13223 13219 313 13225 13227
addS 313 0
law 13229
subst 13208 13220 13217 13228 13230
refl 13206
law 13232
subst 13218 13206 13217 13231 13233
= 6037 193
refl 13204
law 13236
subst 13235 193 313 11766 13237
subst 13205 13217 13206 13234 13238
subst 13205 13206 12969 13216 13239
* 13204 13133
refl 13241
law 13242
subst 13203 13204 12969 13240 13243
subst 12504 13134 12971 13201 13244
subst 12504 12971 12512 13131 13245
subst 12504 12512 12515 12968 13246
subst 12499 193 5 12500 13247
mp 12492 12493 13248
intro 13249
mp 12489 1825 13250
intro 13251
gen 13252
mp 196 12483 13253
intro 13254
dne 13255
intro 13256
gen 13257
mp 429 12481 13258
intro 13259
spec 198 1 1825
spec 2534 1 2535
mp 326 13262 1825
subst 3843 1 0 1825 3921
mp 2532 13263 13264
intro 13265
mp 192 13261 13266
intro 13267
gen 13268
mp 420 13260 13269
intro 13270
imp 407 89
all 13272
= 7749 17
imp 13274 89
all 13275
imp 13276 89
imp 13277 89
imp 691 13278
imp 13279 89
imp 13280 89
all 13281
imp 13282 89
* 193 5
spec 397 13284 1825
spec 13283 17 13285
imp 699 89
all 13287
imp 13288 89
spec 13287 1 1825
imp 7756 699
* 459 1
+ 13292 5
= 13293 590
imp 13294 89
all 13295
imp 13296 89
imp 13297 89
imp 5509 13298
imp 13299 89
imp 13300 5518
all 13301
= 400 597
imp 13303 89
all 13304
imp 13305 89
imp 13306 89
imp 268 13307
imp 13308 89
= 597 270
imp 13310 89
all 13311
imp 13312 89
imp 13313 89
imp 268 13314
imp 13315 89
imp 13309 13316
all 13317
all 13318
spec 411 112 1825
spec 13319 17 13320
spec 13302 5 13321
spec 13291 1 13322
mp 407 13323 1825
mp 277 13290 13324
intro 13325
mp 13289 1825 13326
intro 13327
gen 13328
mp 13273 13286 13329
intro 13330
dne 13331
gen 13332
gen 13333
gen 13334
mp 418 13271 13335
intro 13336
mp 406 1825 7895
intro 13338
dne 13339
mp 268 1825 13340
mp 404 1825 1825
intro 13342
intro 13343
mp 406 1825 13344
intro 13345
dne 13346
spec 542 1 1825
= 1 7908
subst 13349 400 127 1825 7916
subst 4224 400 270 7917 13350
mp 271 13348 13351
intro 13352
mp 544 1825 13353
intro 13354
gen 13355
mp 403 13347 13356
intro 13357
dne 13358
mp 274 13341 13359
intro 13360
intro 13361
gen 13362
gen 13363
gen 13364
gen 13365
mp 412 13337 13366
intro 13367
= 386 168
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
imp 384 13373
imp 13374 89
imp 13375 89
all 13376
imp 13377 89
imp 396 13378
all 13379
= 7 168
imp 13381 89
all 13382
imp 13383 89
+ 979 5
= 13385 0
imp 13386 89
all 13387
imp 13388 89
imp 13389 89
imp 13384 13390
imp 13391 89
imp 13392 89
all 13393
imp 13394 89
ind 396
+ 58 0
= 13397 0
imp 13398 89
all 13399
imp 13400 89
imp 13401 89
imp 317 13402
imp 13403 89
spec 13393 0 1825
mp 317 1825 11684
* 193 0
+ 13407 0
= 13408 0
spec 13399 0 1825
* 6 0
+ 13411 0
= 13412 1
mul0 193
law 13414
add0 13407
law 13416
subst 13413 13407 0 13415 13417
mp 13409 13410 13418
intro 13419
mp 13401 13406 13420
intro 13421
mp 13404 13405 13422
intro 13423
mp 13395 13396 13424
+ 646 5
= 13426 380
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 10782 13431
imp 13432 89
imp 13433 89
all 13434
imp 13435 89
mp 390 1825 1825
intro 13437
intro 13438
mp 392 1825 13439
intro 13440
dne 13441
+ 4621 5
= 13443 636
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
imp 10873 13448
imp 13449 89
imp 13450 89
all 13451
imp 13452 89
= 6 380
imp 13454 89
= 5732 636
imp 13456 89
all 13457
imp 13458 89
+ 646 168
= 13460 380
imp 13461 89
all 13462
imp 13463 89
imp 13464 89
imp 13459 13465
imp 13466 89
spec 13451 6 1825
imp 11714 89
= 5737 5
imp 13470 89
all 13471
imp 13472 89
imp 13469 13473
imp 4988 13474
spec 210 6 1825
spec 13475 380 13476
mp 7085 13477 1825
mp 13455 13478 1825
mp 13459 1825 13479
+ 385 6
= 13481 168
spec 13462 1 1825
+ 643 168
= 13484 1
s 386
s 7938
= 13487 193
refl 13486
law 13489
subst 13488 386 17 1825 13490
addS 385 5
law 13492
subst 13485 13486 168 13491 13493
mp 13482 13483 13494
intro 13495
mp 13464 13480 13496
intro 13497
mp 13467 13468 13498
intro 13499
mp 13453 1825 13500
intro 13501
+ 646 0
= 13503 380
imp 13504 89
all 13505
imp 13506 89
imp 13507 89
imp 4736 13508
imp 13509 89
spec 13451 0 1825
spec 317 112 1825
mp 4736 1825 13512
* 380 193
+ 13514 0
= 13515 168
spec 13505 193 1825
+ 8368 0
= 13518 1
+ 385 380
= 8213 1
+ 64 1
+ 64 168
= 13522 13523
= 1 636
= 1 168
refl 6
law 13527
subst 13526 6 380 1825 13528
refl 380
law 13530
subst 13525 380 6 13529 13531
+ 58 6
refl 13533
law 13534
subst 13524 6 380 13532 13535
subst 13521 13481 168 13494 13536
mulS 380 1
law 13538
add0 13514
law 13540
subst 13519 13514 13520 13539 13541
subst 13519 13520 168 13537 13542
mp 13516 13517 13543
intro 13544
mp 13507 13513 13545
intro 13546
mp 13510 13511 13547
intro 13548
mp 13453 1825 13549
intro 13550
mp 13455 13502 13551
intro 13552
dne 13553
mp 13453 1825 13554
intro 13555
gen 13556
mp 389 13442 13557
intro 13558
dne 13559
intro 13560
mp 392 1825 8103
intro 13562
dne 13563
mp 384 13561 13564
mp 13436 1825 13565
intro 13566
gen 13567
mp 395 1825 13568
intro 13569
dne 13570
intro 13571
gen 13572
mp 13380 13425 13573
gen 13574
mp 398 13368 13575
intro 13576
= 8 380
imp 13578 89
all 13579
imp 13580 89
imp 13581 365
imp 326 13582
all 13583
imp 13584 369
imp 13585 89
imp 13586 89
imp 326 13587
imp 13588 89
imp 13589 89
all 13590
imp 13591 89
imp 377 13592
all 13593
imp 216 89
all 13595
imp 13596 89
imp 13597 365
imp 326 13598
all 13599
imp 13600 200
imp 13601 89
imp 13602 89
imp 326 13603
imp 13604 89
imp 13605 89
all 13606
imp 13607 89
ind 377
= 59 168
imp 13610 89
all 13611
imp 13612 89
imp 13597 13613
imp 326 13614
all 13615
imp 102 89
imp 13616 13617
imp 13618 89
imp 13619 89
imp 317 13620
imp 13621 89
spec 13606 193 1825
= 313 0
imp 13624 89
all 13625
imp 13626 89
spec 181 0 1825
imp 108 326
imp 322 13629
all 13630
spec 125 51 1825
spec 13631 1 13632
spec 13630 0 13633
mp 326 13634 1825
mp 13597 13635 1825
mp 13627 13628 13636
intro 13637
dne 13638
intro 13639
intro 13640
gen 13641
mp 13616 1825 13642
mp 102 13643 7731
intro 13644
mp 13619 13406 13645
intro 13646
mp 13622 13623 13647
intro 13648
mp 13608 13609 13649
= 8 636
imp 13651 89
all 13652
imp 13653 89
imp 13654 365
imp 326 13655
all 13656
imp 710 89
imp 13657 13658
imp 13659 89
imp 13660 89
imp 326 13661
imp 13662 89
imp 13663 89
all 13664
imp 13665 89
* 5 168
= 313 13667
imp 13668 89
all 13669
imp 13670 89
* 17 380
= 59 13672
imp 13673 89
all 13674
imp 13675 89
imp 13581 13676
imp 326 13677
all 13678
= 113 13667
imp 13680 89
all 13681
imp 13682 89
imp 13683 89
imp 13679 13684
imp 13685 89
imp 13686 89
imp 13671 13687
imp 13688 89
spec 13664 12946 1825
= 313 168
imp 13691 89
all 13692
imp 13693 89
spec 333 1 1825
spec 332 6 13695
mp 326 13696 1825
spec 317 5 1825
mp 13694 13697 13698
mp 13671 1825 13699
imp 13526 89
= 70 112
imp 13702 89
all 13703
imp 13704 89
= 70 148
imp 13706 89
all 13707
imp 13708 89
imp 13705 13709
spec 346 1 1825
spec 345 5 13711
spec 13710 168 13712
imp 445 494
imp 326 13714
spec 13715 1 1825
mp 326 13716 1825
spec 348 17 10997
spec 209 168 10995
mp 13581 13719 1825
mp 13701 13720 1825
mp 384 13718 13721
mp 361 13717 13722
mp 365 13713 13723
mp 13676 1825 13724
intro 13725
= 64 13667
spec 13674 5 1825
= 11118 13672
subst 3843 1 168 1825 3921
* 1 380
= 385 13731
spec 66 168 1825
spec 13732 5 13733
subst 13729 168 1 13730 13734
mp 13727 13728 13735
intro 13736
mp 13676 1825 13737
intro 13738
mp 13701 13726 13739
intro 13740
dne 13741
intro 13742
intro 13743
gen 13744
mp 13679 1825 13745
= 8 13667
imp 13747 89
all 13748
imp 13749 89
spec 6871 1 6872
spec 8607 12946 13751
mp 121 13752 1825
spec 356 1 1825
spec 355 6 13754
mp 13694 13755 13698
mp 13750 13753 13756
mp 13683 13746 13757
intro 13758
mp 13686 13700 13759
intro 13760
mp 13689 13690 13761
intro 13762
intro 13763
mp 121 1825 1825
intro 13765
intro 13766
mp 370 1825 13767
intro 13768
dne 13769
mp 121 13764 13770
intro 13771
mp 368 1825 1825
intro 13773
intro 13774
mp 370 1825 13775
intro 13776
dne 13777
mp 368 13772 13778
intro 13779
mp 371 1825 1825
intro 13781
intro 13782
mp 373 1825 13783
intro 13784
dne 13785
mp 371 13780 13786
intro 13787
mp 373 1825 7042
intro 13789
dne 13790
mp 326 13788 13791
intro 13792
mp 374 13793 1825
mp 13666 1825 13794
intro 13795
gen 13796
mp 376 1825 13797
intro 13798
dne 13799
intro 13800
gen 13801
mp 13594 13650 13802
gen 13803
mp 379 13577 13804
intro 13805
+ 9134 1
= 13807 69
imp 13808 89
all 13809
imp 13810 89
= 25 9134
imp 13812 89
all 13813
imp 13814 89
= 113 9976
imp 13816 89
all 13817
imp 13818 89
+ 9976 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
imp 13824 121
imp 13819 13825
spec 8608 9131 8609
spec 13826 59 13827
= 5 9131
imp 3842 121
spec 110 5 1825
spec 13830 9131 13831
= 1 9134
refl 9131
law 13834
subst 13833 9131 5 9157 13835
mp 13829 13832 13836
mp 13815 13828 13837
= 13820 148
imp 13839 89
all 13840
imp 13841 89
imp 326 13842
imp 10804 13843
= 147 9987
imp 13845 89
all 13846
imp 13847 89
imp 108 13848
imp 8658 13849
all 13850
= 6620 112
imp 13852 89
all 13853
imp 13854 89
+ 2626 1
= 13856 148
imp 13857 89
all 13858
imp 13859 89
imp 108 13860
imp 13855 13861
all 13862
all 13863
spec 157 5 1825
spec 13864 5 13865
spec 13851 51 13866
spec 13844 1 13867
mp 7077 13868 7079
mp 326 13869 1825
mp 13811 13838 13870
intro 13871
gen 13872
gen 13873
mp 357 13806 13874
intro 13875
+ 11717 1
= 13877 11715
imp 13878 89
all 13879
imp 13880 89
= 9854 18
imp 13882 89
all 13883
imp 13884 89
imp 13885 8605
all 13886
spec 166 5 1825
spec 13887 1 13888
spec 164 51 13889
= 169 11715
imp 13891 89
all 13892
imp 13893 89
= 13877 168
imp 13895 89
all 13896
imp 13897 89
+ 10138 1
= 13899 380
imp 13900 89
all 13901
imp 13902 89
= 13899 5
imp 13904 89
all 13905
imp 13906 89
imp 4988 13907
imp 13903 13908
+ 9310 1
= 13910 17
imp 13911 89
all 13912
imp 13913 89
= 13910 5
imp 13915 89
all 13916
imp 13917 89
imp 108 13918
imp 13914 13919
all 13920
spec 125 11715 1825
spec 13921 6 13922
spec 13909 11747 13923
= 11715 6
imp 11719 13907
spec 110 11715 1825
spec 13926 6 13927
subst 13526 6 9298 11736 13528
subst 11719 9298 6 13929 11716
mp 13925 13928 13930
mp 13898 13924 13931
= 7 11715
imp 13933 89
all 13934
imp 13935 89
= 740 168
imp 13937 89
all 13938
imp 13939 89
imp 186 4988
imp 13940 13941
spec 5001 193 5002
spec 13942 11747 13943
mp 173 13944 1825
= 193 11747
imp 11746 186
spec 110 193 1825
spec 13947 11747 13948
subst 11750 11747 313 11749 11764
subst 11746 313 11747 13950 11766
mp 13946 13949 13951
mp 13936 13945 13952
mp 13894 13932 13953
mp 13881 13890 13954
intro 13955
gen 13956
gen 13957
mp 350 13876 13958
intro 13959
= 9638 430
imp 13961 89
all 13962
imp 13963 89
* 112 64
= 13965 69
spec 13962 64 1825
* 127 2621
= 13968 1
* 335 5
* 9987 17
= 13971 11118
refl 13970
law 13973
subst 13972 335 17 1825 13974
= 1 13971
spec 10494 1 10495
spec 10022 5 13977
subst 13976 13970 13965 13978 13974
subst 13969 13970 69 13975 13979
mp 13966 13967 13980
intro 13981
mp 13964 1825 13982
intro 13983
gen 13984
mp 338 1825 13985
intro 13986
dne 13987
intro 13988
gen 13989
gen 13990
gen 13991
mp 347 13960 13992
intro 13993
+ 11280 1
= 13995 69
imp 13996 89
all 13997
imp 13998 89
= 313 11280
imp 14000 89
all 14001
imp 14002 89
= 13995 5
imp 14004 89
all 14005
imp 14006 89
imp 14007 326
imp 14003 14008
spec 13631 11280 13632
spec 14009 59 14010
= 51 11280
= 51 1
imp 14013 326
spec 110 51 1825
spec 14014 11280 14015
= 1 11280
refl 11280
law 14018
subst 14017 11280 51 11295 14019
mp 14012 14016 14020
mp 14003 14011 14021
= 13995 148
imp 14023 89
all 14024
imp 14025 89
imp 326 14026
imp 571 14027
= 8669 9987
imp 14029 89
all 14030
imp 14031 89
imp 108 14032
imp 441 14033
all 14034
spec 8684 5 8685
spec 14035 51 14036
spec 14028 1 14037
mp 322 14038 1825
mp 326 14039 1825
mp 13999 14022 14040
intro 14041
intro 14042
gen 14043
gen 14044
mp 334 13994 14045
intro 14046
imp 97 317
spec 175 0 1825
spec 14048 1 14049
mp 97 14050 10764
gen 14051
mp 318 14047 14052
intro 14053
= 51 251
imp 14055 89
all 14056
imp 14057 89
imp 14058 89
imp 249 14059
imp 14060 89
= 51 270
imp 14062 89
all 14063
imp 14064 89
imp 14065 89
imp 268 14066
imp 14067 89
= 51 289
imp 14069 89
all 14070
imp 14071 89
imp 14072 89
imp 287 14073
imp 14074 89
imp 14068 14075
imp 262 14076
all 14077
all 14078
imp 14061 89
imp 14079 14080
imp 14081 89
imp 14082 89
imp 14061 14083
imp 14084 89
imp 14085 89
all 14086
imp 14087 89
spec 310 51 1825
s 11280
= 243 14090
imp 14091 89
all 14092
imp 14093 89
* 1 14090
+ 14095 51
= 51 14096
imp 14097 89
all 14098
imp 14099 89
imp 14100 89
imp 14094 14101
imp 14102 89
* 168 51
s 14104
= 7 14105
imp 14106 89
all 14107
imp 14108 89
* 1 14105
+ 14110 5
= 51 14111
imp 14112 89
all 14113
imp 14114 89
imp 14115 89
imp 14109 14116
imp 14117 89
* 281 51
s 14119
= 280 14120
imp 14121 89
all 14122
imp 14123 89
* 1 14120
+ 14125 278
= 51 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14124 14131
imp 14132 89
imp 14118 14133
imp 262 14134
all 14135
all 14136
imp 14103 89
imp 14137 14138
imp 14139 89
imp 14140 89
imp 14103 14141
imp 14142 89
spec 14086 51 1825
+ 242 0
= 14145 14090
spec 14092 0 1825
= 14145 1
+ 51 51
= 1 14090
= 14090 1
= 1 14149
= 14149 1
+ 51 0
s 14154
= 14155 193
add0 51
law 14157
refl 14155
law 14159
subst 14156 14154 51 14158 14160
addS 51 0
law 14162
subst 14153 14155 242 14161 14163
refl 14149
law 14165
subst 14152 14149 242 14164 14166
= 14090 193
refl 14090
law 14169
subst 14168 11280 51 11295 14170
subst 14151 242 14149 14167 14171
subst 14150 14090 14149 14172 14170
+ 14149 0
add0 14149
law 14175
= 14145 11752
refl 14145
law 14178
subst 14177 242 14149 14167 14179
subst 14148 14174 14149 14176 14180
subst 14148 14149 14090 14173 14181
mp 14146 14147 14182
intro 14183
mp 14094 1825 14184
* 0 14090
+ 14186 51
= 51 14187
spec 14098 0 1825
= 1 14187
= 14187 1
+ 0 51
spec 3 51 1825
= 14187 11747
= 14186 1
* 0 14149
spec 49 14149 1825
= 14186 48
refl 14186
law 14199
subst 14198 14090 14149 14172 14200
subst 14195 14196 0 14197 14201
refl 14187
law 14203
subst 14194 14186 0 14202 14204
subst 14191 14192 51 14193 14205
subst 14190 14187 51 14206 14204
mp 14188 14189 14207
intro 14208
mp 14100 14185 14209
intro 14210
mp 14103 1825 14211
mp 14137 1825 7133
mp 14103 14213 14211
intro 14214
mp 14140 14212 14215
intro 14216
mp 14143 14144 14217
intro 14218
mp 14088 14089 14219
intro 14220
mp 312 14054 14221
intro 14222
mp 186 1825 8449
intro 14224
dne 14225
intro 14226
gen 14227
gen 14228
mp 241 14223 14229
intro 14230
imp 3843 89
spec 209 5 10995
imp 369 361
spec 206 5 1825
spec 14234 1 14235
mp 200 14236 1825
mp 204 14233 14237
spec 13830 1 13831
subst 3843 1 5 1825 3921
mp 104 14239 14240
mp 108 1825 14241
intro 14242
mp 14232 14238 14243
intro 14244
gen 14245
gen 14246
mp 237 14231 14247
intro 14248
imp 117 89
= 221 220
* 112 193
= 220 14252
= 17 112
imp 14253 14254
imp 1311 14255
= 14252 221
= 112 5
imp 14257 14258
imp 8605 14259
all 14260
spec 226 5 1825
spec 14261 17 14262
spec 14256 1 14263
imp 13658 445
spec 206 17 1825
spec 14265 5 14266
mp 14250 14267 1825
mp 457 14264 14268
* 112 6
= 1 14270
refl 220
law 14272
subst 14271 220 221 1825 14273
mp 14251 14269 14274
subst 4725 5 17 14275 4727
mp 37 1825 14276
intro 14277
= 14252 220
imp 14279 2519
imp 132 14280
* 127 193
= 14282 221
= 127 5
imp 14283 14284
imp 6868 14285
all 14286
spec 226 17 1825
spec 14287 5 14288
spec 14281 1 14289
mp 117 14290 1825
mp 222 14291 1825
mp 37 1825 14292
intro 14293
mp 14250 14278 14294
intro 14295
dne 14296
intro 14297
gen 14298
gen 14299
gen 14300
mp 230 14249 14301
intro 14302
= 12946 0
= 127 128
= 1 9316
refl 10142
law 14307
subst 14306 10142 112 10146 14308
subst 14305 0 1 13264 14309
subst 2612 113 17 1825 14310
intro 14311
= 13522 0
= 9805 0
imp 14314 191
spec 218 64 1825
spec 14315 1 14316
+ 2621 5
= 14318 1
= 1 13667
mulS 1 5
law 14321
refl 12946
law 14323
subst 14320 12946 13522 14322 14324
subst 14319 12946 0 1825 14325
mp 14313 14317 14326
mp 191 14312 14327
intro 14328
+ 14270 12946
+ 14270 0
= 14330 14331
+ 1 13667
= 14333 11752
= 13667 0
imp 14334 14335
+ 1 13672
= 14337 13
= 13672 5
imp 14338 14339
all 14340
spec 46 12946 1825
spec 14341 0 14342
spec 14336 14270 14343
* 127 168
+ 14345 13667
= 14346 1
* 113 6
* 6695 168
= 14349 1
* 17 6
* 112 168
= 14352 1
+ 14345 0
= 1 14354
add0 14270
law 14356
refl 14331
law 14358
subst 14355 14331 14270 14357 14359
= 1 14345
refl 14270
law 14362
subst 14361 14270 14351 1825 14363
subst 14353 14270 14331 14360 14364
* 1 168
= 14349 14366
refl 14348
law 14368
subst 14367 113 17 1825 14369
subst 14350 14351 14331 14365 14370
+ 9764 112
+ 64 14372
+ 1 14373
= 1 14349
* 6878 9298
+ 5 127
* 14377 11699
= 14378 1
+ 1 64
+ 14380 14372
+ 11979 1
+ 5 9805
= 14382 14383
spec 22 64 9080
spec 14384 14372 14385
* 1 9298
* 112 9298
+ 14387 14388
* 5 11699
* 127 11699
+ 14390 14391
= 14392 1
+ 14380 14388
+ 11979 14391
= 14395 14382
= 14391 1
+ 112 9764
spec 9535 9764 9536
+ 9976 148
* 127 51
+ 14401 146
= 14402 1
+ 112 148
+ 127 146
= 14405 128
refl 14404
law 14407
subst 14406 148 9764 10519 14408
= 14402 12289
spec 53 112 1825
refl 14400
law 14412
subst 14410 9976 112 14411 14413
subst 14403 14404 14398 14409 14414
* 127 313
+ 14401 9638
= 14416 14417
spec 12057 51 12058
spec 14418 5 14419
subst 14397 14400 14398 14415 14420
subst 14397 14398 14372 14399 14421
refl 14394
law 14423
subst 14396 14388 14372 14422 14424
+ 1 14391
= 14392 14426
= 14390 1
+ 52 64
+ 9131 2621
+ 1 2621
= 14430 14431
refl 14429
law 14433
subst 14432 52 1 2189 14434
spec 9199 5 9200
subst 14428 14429 14380 14435 14436
refl 14389
law 14438
subst 14427 14387 14380 14437 14439
subst 14393 14394 14381 14425 14440
* 14377 1
+ 59 9638
= 14442 14443
spec 79 112 9210
spec 14444 9298 14445
subst 14379 14389 14381 14441 14446
subst 14379 14381 14374 14386 14447
* 6878 6
* 14377 168
= 14450 14442
refl 14449
law 14452
subst 14451 6 9298 11736 14453
spec 9535 1 9536
subst 14367 113 6878 14455 14369
subst 14350 14449 14376 14454 14456
subst 14350 14376 14374 14448 14457
subst 14375 14348 14374 14458 14369
+ 14372 14380
+ 9787 127
+ 14461 11979
= 14462 1
+ 64 112
+ 1 14464
+ 9764 14465
+ 2621 127
+ 5 14467
+ 9787 14468
= 14469 1
+ 9764 14464
+ 1 14471
+ 9787 14467
+ 5 14473
= 14474 8
+ 9787 9805
+ 2621 11150
= 14476 14477
spec 12181 64 12182
spec 14478 112 14479
refl 14472
law 14481
subst 14475 14471 14373 14480 14482
spec 12181 1 12182
spec 11152 14464 14484
subst 14470 14472 14374 14483 14485
+ 112 14380
+ 9764 14487
+ 127 11979
+ 9787 14489
= 14490 11150
= 14489 1
+ 112 64
+ 1 14493
+ 127 2621
+ 5 14495
= 14496 8
spec 9535 64 9536
refl 14494
law 14499
subst 14497 14493 14464 14498 14500
spec 9557 64 9558
subst 14492 14494 14465 14501 14502
refl 14488
law 14504
subst 14491 14487 14465 14503 14505
+ 14461 1
+ 9787 128
= 14507 14508
+ 9902 5
+ 14510 1
= 14511 12177
all 14512
spec 23 9764 1825
spec 14513 112 14514
spec 14509 14380 14515
subst 14463 14488 14466 14506 14516
subst 14463 14466 14374 14486 14517
+ 14372 12946
+ 14461 13667
= 14520 14507
= 13667 1
= 13667 59
subst 14523 6 9298 11736 14324
subst 14522 14387 14380 14437 14524
refl 14519
law 14526
subst 14521 12946 14380 14525 14527
= 14346 14333
= 14345 1
= 14345 9638
subst 14531 6 9298 11736 14363
subst 14530 14388 14372 14422 14532
refl 14330
law 14534
subst 14529 14270 14372 14533 14535
subst 14347 14519 14460 14528 14536
subst 14347 14460 14374 14518 14537
subst 14347 14374 14348 14459 14538
subst 14347 14348 14331 14371 14539
mp 14332 14344 14540
mp 14304 14329 14541
mp 2519 1825 14542
intro 14543
gen 14544
mp 116 1825 14545
intro 14546
dne 14547
intro 14548
intro 14549
gen 14550
gen 14551
gen 14552
mp 227 14303 14553
intro 14554
+ 5 193
= 14556 0
= 193 0
imp 14557 14558
imp 217 14559
all 14560
= 11752 0
= 0 0
imp 14562 14563
ind 217
refl 0
law 14566
intro 14567
mp 14564 14565 14568
= 9 0
nz 8
law 14571
s 18
= 14573 1
+ 17 6
= 1 14575
addS 5 1
law 14577
refl 14556
law 14579
subst 14576 14556 9 14578 14580
subst 14574 14556 0 1825 14581
mp 14570 14572 14582
intro 14583
dne 14584
intro 14585
intro 14586
gen 14587
mp 14561 14569 14588
gen 14589
mp 219 14555 14590
intro 14591
spec 5001 1 5002
spec 10758 5 14593
spec 6018 1 6019
mp 108 14595 1825
mp 187 14596 1825
mp 186 14594 14597
mp 204 14598 1825
mp 7118 7119 14599
intro 14600
dne 14601
intro 14602
intro 14603
gen 14604
gen 14605
mp 215 14592 14606
intro 14607
mp 192 13261 1825
spec 1303 1 1825
+ 636 5
= 14611 1
= 1 133
refl 135
law 14614
subst 14613 135 17 1825 14615
subst 4635 17 135 14616 4643
= 14611 128
+ 51 6878
+ 112 193
+ 127 6
= 1 14621
= 14621 1
+ 112 313
+ 127 9298
= 14625 1
+ 51 113
+ 51 6695
= 14628 313
refl 14627
law 14630
subst 14629 113 6878 14455 14631
+ 127 313
+ 51 128
= 14633 14634
spec 9547 51 9548
spec 14635 1 14636
subst 14626 14627 14619 14632 14637
= 14621 128
refl 14620
law 14640
subst 14639 193 313 11766 14641
subst 14623 14624 14619 14638 14642
subst 14622 14620 14619 14643 14641
+ 9931 1
+ 9279 5
= 14646 1
+ 9279 1
= 14648 14634
spec 11165 112 11166
spec 14649 1 14650
subst 14647 14627 14619 14632 14651
= 14611 13
refl 740
law 14654
subst 14653 380 9931 10156 14655
subst 14612 14645 14619 14652 14656
subst 14612 14619 14620 14644 14657
subst 14618 193 5 12500 14658
subst 14612 135 17 14617 14659
mp 1264 14610 14660
intro 14661
mp 1305 1825 14662
intro 14663
gen 14664
mp 196 14609 14665
intro 14666
dne 14667
mp 1267 1825 14668
intro 14669
= 112 113
= 1 10142
refl 11722
law 14673
subst 14672 11722 17 12127 14674
subst 14671 0 1 13264 14675
subst 5285 25 5 1825 14676
mp 37 1825 14677
intro 14678
dne 14679
mp 1267 1825 14680
intro 14681
mp 192 14670 14682
intro 14683
dne 14684
mp 1267 1825 14685
intro 14686
gen 14687
mp 107 1825 14688
intro 14689
dne 14690
intro 14691
intro 14692
gen 14693
gen 14694
mp 211 14608 14695
intro 14696
= 8 168
imp 14698 89
all 14699
imp 14700 89
imp 238 14701
all 14702
imp 206 14703
all 14704
imp 97 89
imp 14706 13597
all 14707
ind 206
mp 97 1825 10764
intro 14710
dne 14711
intro 14712
gen 14713
mp 14708 14709 14714
= 25 380
imp 14716 89
all 14717
imp 14718 89
spec 175 1 1825
spec 174 17 14720
spec 14265 1 1825
= 637 6
imp 14723 89
all 14724
imp 14725 89
imp 710 14726
spec 175 17 1825
spec 14727 1 14728
mp 121 14729 1825
subst 4998 193 5 12500 14730
mp 1267 1825 14731
intro 14732
mp 369 14722 14733
mp 361 14721 14734
subst 13654 193 5 12500 14735
mp 14719 1825 14736
intro 14737
gen 14738
mp 196 14609 14739
intro 14740
dne 14741
mp 14701 1825 14742
intro 14743
spec 97 6 1825
subst 13581 0 1 13264 14745
mp 14701 1825 14746
intro 14747
mp 192 14744 14748
intro 14749
dne 14750
intro 14751
gen 14752
intro 14753
gen 14754
mp 14705 14715 14755
mp 207 14697 14756
intro 14757
imp 14558 89
= 6 193
imp 14760 89
all 14761
imp 14762 89
imp 14759 14763
imp 198 14764
all 14765
imp 14563 89
= 0 193
imp 14768 89
all 14769
imp 14770 89
imp 14767 14771
ind 198
mp 14563 1825 14567
intro 14774
dne 14775
intro 14776
mp 14772 14773 14777
= 193 193
spec 14761 1 1825
refl 193
law 14781
mp 14779 14780 14782
intro 14783
intro 14784
intro 14785
gen 14786
mp 14766 14778 14787
mp 199 14758 14788
intro 14789
mp 186 14594 1825
spec 110 1 1825
spec 109 5 14792
subst 4725 5 1 1825 4727
mp 3843 14793 14794
mp 204 14791 14795
mp 7118 7119 14796
intro 14797
intro 14798
gen 14799
gen 14800
mp 190 14790 14801
intro 14802
nz 1
law 14804
= 14556 11720
+ 1 6
= 14807 11752
= 6 0
imp 14808 14809
+ 1 168
= 14811 13
= 168 5
imp 14812 14813
all 14814
spec 46 193 1825
spec 14815 0 14816
spec 14810 5 14817
= 14575 1
= 1 11722
refl 11720
law 14821
subst 14820 11720 5 11726 14822
subst 11698 5 11720 14823 1825
+ 17 9298
= 14825 1
+ 17 313
= 14827 11708
spec 9388 51 9389
spec 14828 1 14829
subst 14826 10620 11695 11706 14830
= 14575 25
subst 14832 193 313 11766 14580
subst 14819 10619 11695 14831 14833
subst 14819 11695 7 11741 14834
subst 14819 7 11720 14824 14835
mp 14806 14818 14836
mp 14558 14805 14837
mp 89 1825 14838
intro 14839
gen 14840
mp 179 1825 14841
intro 14842
dne 14843
intro 14844
gen 14845
mp 182 14803 14846
intro 14847
spec 13938 1 1825
+ 380 5
= 14850 193
= 1 135
refl 25
law 14853
subst 14852 25 5 1825 14854
subst 4725 5 25 14855 4727
= 14850 1
+ 51 42
s 25
s 135
= 1 14860
= 14860 1
+ 42 51
+ 5 112
+ 14864 51
= 14865 1
+ 1 11699
spec 10621 17 10623
+ 1 11717
+ 5 10138
= 14870 8
refl 14869
law 14872
subst 14871 11717 11699 12122 14873
+ 14864 1
= 14875 9386
spec 22 17 9080
spec 14876 51 14877
subst 14866 14869 14867 14874 14878
subst 14866 14867 14858 14868 14879
s 42
= 1 14865
+ 42 0
s 14883
+ 14864 0
s 14885
= 14886 193
add0 42
law 14888
refl 14884
law 14890
subst 14887 14883 42 14889 14891
addS 42 0
law 14893
subst 14866 14884 14881 14892 14894
refl 14863
law 14896
subst 14882 14863 14881 14895 14897
= 14860 193
spec 6879 1 6880
refl 14859
law 14901
subst 14899 25 42 14900 14902
subst 14862 14881 14863 14898 14903
subst 14862 14863 14858 14880 14904
subst 14861 14859 14858 14905 14902
+ 9931 5
= 14907 1
+ 51 135
= 14909 313
refl 11708
law 14911
subst 14910 25 42 14900 14912
= 14645 14627
spec 11165 17 11166
spec 14914 1 14915
subst 14908 11708 14858 14913 14916
= 14850 13
refl 169
law 14919
subst 14918 168 11699 12137 14920
subst 14857 11707 14858 14917 14921
subst 14857 14858 14859 14906 14922
subst 14851 25 5 14856 14923
mp 170 14849 14924
intro 14925
mp 13940 1825 14926
intro 14927
gen 14928
mp 107 1825 14929
intro 14930
dne 14931
intro 14932
gen 14933
gen 14934
mp 176 14848 14935
intro 14936
spec 130 1 1825
+ 113 5
= 14939 18
= 9854 113
= 6695 112
imp 14941 14942
= 6572 8
= 6571 5
imp 14944 14945
all 14946
spec 40 113 1825
spec 14947 17 14948
spec 14943 5 14949
+ 6695 17
= 14951 1
+ 1 14864
+ 133 5
= 1 14954
= 14954 1
+ 17 127
+ 14957 5
= 14958 1
+ 5 6878
spec 32 112 9404
+ 17 6695
= 14962 25
refl 9386
law 14964
subst 14963 113 6878 14455 14965
+ 14957 1
+ 17 128
= 14967 14968
spec 9038 112 9039
spec 14969 1 14970
subst 14959 9386 14960 14966 14971
subst 14959 14960 14953 14961 14972
= 14954 13
spec 9535 5 9536
refl 159
law 14976
subst 14974 135 14864 14975 14977
subst 14956 14875 14953 14973 14978
subst 14955 159 14953 14979 14977
+ 6878 5
+ 14377 17
= 14982 1
+ 1 135
+ 5 133
= 14985 8
refl 14984
law 14987
subst 14986 135 14864 14975 14988
+ 14377 1
= 14990 9556
spec 22 112 9080
spec 14991 5 14992
subst 14983 14984 14953 14989 14993
= 14951 42
refl 14939
law 14996
subst 14995 113 6878 14455 14997
subst 14952 14981 14953 14994 14998
subst 14952 14953 159 14980 14999
subst 14952 159 18 1825 15000
mp 14940 14950 15001
mp 114 14938 15002
intro 15003
mp 132 1825 15004
intro 15005
gen 15006
mp 162 1825 15007
intro 15008
dne 15009
intro 15010
gen 15011
gen 15012
gen 15013
mp 167 14937 15014
intro 15015
* 446 112
+ 15017 1
= 15018 146
imp 15019 89
all 15020
imp 15021 89
* 590 127
+ 15023 1
= 15024 15017
imp 15025 89
all 15026
imp 15027 89
+ 9764 9638
+ 15017 15029
= 15030 146
spec 15026 15029 1825
+ 9787 64
+ 15023 15033
= 15034 2655
= 1 8929
refl 553
law 15037
subst 15036 553 127 1825 15038
subst 4151 127 553 15039 4315
* 8929 5
+ 9787 15041
+ 15023 15042
* 8929 1
= 15043 15044
= 1 6695
refl 113
law 15047
subst 15046 113 17 1825 15048
subst 4635 17 113 15049 4643
= 15043 1
+ 9764 9902
+ 4083 15052
+ 64 15053
* 553 113
* 8929 6695
= 1 15056
= 15056 1
+ 5 446
* 15059 6878
+ 17 590
* 15061 14377
= 15062 1
+ 64 9764
+ 4083 9902
+ 15064 15065
+ 2621 9787
* 127 590
+ 3767 15068
+ 15067 15069
= 15070 1
+ 9764 15065
+ 64 15072
+ 9787 15069
+ 2621 15074
= 15075 9805
+ 9787 9008
+ 3767 11150
= 15077 15078
spec 12181 4083 12182
spec 15079 9902 15080
refl 15073
law 15082
subst 15076 15072 15053 15081 15083
+ 15067 1
= 15085 14477
spec 9922 9764 9923
spec 15086 15065 15087
subst 15071 15073 15054 15084 15088
* 5 6878
* 446 6878
+ 15090 15091
* 17 14377
* 590 14377
+ 15093 15094
= 15095 1
+ 15064 15091
+ 15067 15094
= 15098 15085
= 15094 1
+ 9295 15017
+ 3775 15023
= 15102 1
+ 4083 15017
+ 3767 15023
= 15105 9008
spec 2632 112 2633
refl 15104
law 15108
subst 15106 15017 9902 15107 15109
+ 1 15023
= 15102 15111
refl 15101
law 15113
subst 15112 9295 4083 9620 15114
subst 15103 15104 15065 15110 15115
* 590 8
+ 3775 2604
= 15117 15118
* 597 8
+ 2665 2603
= 15120 15121
all 15122
spec 74 446 1825
spec 15123 1 15124
spec 15119 112 15125
subst 15100 15101 15065 15116 15126
refl 15097
law 15128
subst 15099 15091 15065 15127 15129
+ 1 15094
= 15095 15131
= 15093 1
+ 59 9764
+ 69 9787
= 15135 12001
refl 15134
law 15137
subst 15136 59 64 11210 15138
spec 9148 1 9149
spec 72 112 15140
subst 15133 15134 15064 15139 15141
refl 15092
law 15143
subst 15132 15090 15064 15142 15144
subst 15096 15097 15066 15130 15145
* 15061 1
+ 70 2604
= 15147 15148
* 135 1
+ 335 59
= 15150 15151
all 15152
spec 80 5 1825
spec 15153 446 15154
spec 15149 6878 15155
subst 15063 15092 15066 15146 15156
subst 15063 15066 15054 15089 15157
* 15059 113
* 15061 6695
= 15160 15147
refl 15159
law 15162
subst 15161 113 6878 14455 15163
* 1 6695
= 15056 15165
spec 9241 5 9242
refl 15055
law 15168
subst 15166 553 15059 15167 15169
subst 15058 15159 15060 15164 15170
subst 15058 15060 15054 15158 15171
subst 15057 15055 15054 15172 15169
+ 4083 9764
+ 64 15174
+ 9902 15175
+ 3767 9787
+ 2621 15177
+ 15068 15178
= 15179 1
+ 9902 15174
+ 64 15181
+ 15068 15177
+ 2621 15183
= 15184 9805
= 15183 1
+ 9902 9764
+ 4083 15187
+ 15068 9787
+ 3767 15189
= 15190 9008
+ 15068 1
+ 1 15068
= 15192 15193
spec 15 9902 1825
spec 15194 9764 15195
refl 15188
law 15197
subst 15191 15187 15052 15196 15198
+ 15068 9008
+ 3767 15192
= 15200 15201
* 446 597
+ 15203 8
+ 15203 1
+ 5 15205
= 15204 15206
all 15207
spec 34 9902 1825
spec 15208 4083 15209
spec 15202 9764 15210
subst 15186 15188 15053 15199 15211
refl 15182
law 15213
subst 15185 15181 15053 15212 15214
+ 15068 9805
+ 2621 15192
= 15216 15217
spec 15208 64 15209
spec 15218 15174 15219
subst 15180 15182 15054 15215 15220
* 553 1
+ 9764 15222
+ 9902 15223
+ 15068 15042
= 15225 15192
= 15042 1
+ 64 4083
+ 9764 15228
+ 2621 3767
+ 9787 15230
= 15231 1
+ 9764 4083
+ 64 15233
+ 9787 3767
+ 2621 15235
= 15236 9805
spec 12002 4083 12003
refl 15234
law 15239
subst 15237 15233 15174 15238 15240
spec 14478 4083 14479
subst 15232 15234 15175 15241 15242
= 15042 11150
= 15041 1
* 15059 1
* 15061 5
= 15247 1
+ 59 9295
+ 69 3775
= 15250 1
+ 64 9295
+ 2621 3775
= 15253 9805
refl 15252
law 15255
subst 15254 9295 4083 9620 15256
= 15250 9624
refl 15249
law 15259
subst 15258 59 64 11210 15260
subst 15251 15252 15228 15257 15261
spec 15149 1 15155
subst 15248 15249 15228 15262 15263
= 15041 64
refl 15222
law 15266
subst 15265 553 15059 15167 15267
subst 15245 15246 15228 15264 15268
refl 15223
law 15270
subst 15244 15222 15228 15269 15271
subst 15227 15229 15175 15243 15272
refl 15224
law 15274
subst 15226 15223 15175 15273 15275
+ 1 15042
= 15043 15277
+ 15017 15223
refl 15279
law 15280
subst 15278 15017 9902 15107 15281
subst 15051 15224 15176 15276 15282
subst 15051 15176 15054 15221 15283
subst 15051 15054 15055 15173 15284
subst 15045 113 17 15050 15285
subst 15035 553 127 15040 15286
mp 15031 15032 15287
intro 15288
mp 15028 1825 15289
intro 15290
gen 15291
mp 116 1825 15292
intro 15293
dne 15294
mp 15022 1825 15295
intro 15296
gen 15297
mp 131 1825 15298
intro 15299
dne 15300
intro 15301
intro 15302
gen 15303
gen 15304
gen 15305
gen 15306
mp 158 15016 15307
intro 15308
+ 1177 1
= 15310 133
imp 15311 89
all 15312
imp 15313 89
+ 2420 1
= 15315 1177
imp 15316 89
all 15317
imp 15318 89
+ 1177 8
= 15320 133
spec 15317 8 1825
+ 2420 18
= 15323 6878
+ 8929 1
= 15323 15325
= 15323 1
+ 112 446
+ 5 15328
+ 1 15329
+ 553 113
+ 8929 6695
= 1 15332
= 15332 1
+ 15059 6878
+ 15061 14377
= 15336 1
+ 1 15328
+ 5 15338
spec 32 15328 9404
+ 446 6878
+ 5 15341
+ 590 14377
+ 17 15343
= 15344 25
= 15343 1
+ 1 1177
+ 5 2420
= 15348 8
spec 9241 112 9242
refl 15347
law 15351
subst 15349 1177 15328 15350 15352
+ 590 8
+ 5 1030
= 15354 15355
+ 597 8
+ 5 2215
= 15357 15358
all 15359
spec 34 446 1825
spec 15360 1 15361
spec 15356 112 15362
subst 15346 15347 15338 15353 15363
refl 15342
law 15365
subst 15345 15341 15338 15364 15366
+ 15061 1
+ 17 1030
= 15368 15369
spec 9038 446 9039
spec 15370 6878 15371
subst 15337 15342 15339 15367 15372
subst 15337 15339 15330 15340 15373
+ 15059 113
+ 15061 6695
= 15376 15368
refl 15375
law 15378
subst 15377 113 6878 14455 15379
+ 1 6695
= 15332 15381
refl 15331
law 15383
subst 15382 553 15059 15167 15384
subst 15334 15375 15335 15380 15385
subst 15334 15335 15330 15374 15386
subst 15333 15331 15330 15387 15384
+ 15328 13
+ 127 590
+ 15390 9089
= 15391 1
+ 1 15059
+ 112 15393
+ 5 15061
+ 127 15395
= 15396 1
+ 112 15059
+ 1 15398
+ 127 15061
+ 5 15400
= 15401 8
+ 127 25
= 15403 14968
spec 9547 5 9548
spec 15404 446 15405
refl 15399
law 15407
subst 15402 15398 15329 15406 15408
spec 9557 15059 9558
subst 15397 15399 15330 15409 15410
+ 446 13
+ 112 15412
+ 590 9089
+ 127 15414
= 15415 128
= 15414 1
+ 1 553
+ 5 8929
= 15419 8
refl 15418
law 15421
subst 15420 553 15059 15167 15422
spec 15356 5 15362
subst 15417 15418 15393 15423 15424
refl 15413
law 15426
subst 15416 15412 15393 15425 15427
+ 15390 1
+ 127 1030
= 15429 15430
+ 553 1
= 15432 9544
all 15433
spec 23 112 1825
spec 15434 446 15435
spec 15431 13 15436
subst 15392 15413 15394 15428 15437
subst 15392 15394 15330 15411 15438
+ 15328 8
+ 15390 18
= 15441 15429
refl 15440
law 15443
subst 15442 8 13 9346 15444
+ 1 18
= 15323 15446
refl 15320
law 15448
subst 15447 1177 15328 15350 15449
subst 15327 15440 15389 15445 15450
subst 15327 15389 15330 15439 15451
subst 15327 15330 15331 15388 15452
subst 15326 113 17 15050 15453
subst 15324 553 127 15040 15454
mp 15321 15322 15455
intro 15456
mp 15319 1825 15457
intro 15458
gen 15459
mp 116 1825 15460
intro 15461
dne 15462
mp 15314 1825 15463
intro 15464
gen 15465
mp 131 1825 15466
intro 15467
dne 15468
intro 15469
intro 15470
gen 15471
gen 15472
gen 15473
gen 15474
mp 145 15309 15475
intro 15476
= 9555 17
spec 13853 8 1825
+ 446 18
= 15480 1
= 15480 13
= 1 6571
subst 15483 6695 112 1825 6702
refl 112
law 15485
subst 10951 112 6695 15484 15486
+ 1 14377
+ 6571 5
= 1 15489
= 15489 1
+ 6875 5
= 15492 1
+ 5 4290
spec 32 127 9404
+ 17 553
= 15496 25
spec 9311 1 9312
refl 9556
law 15499
subst 15497 128 4290 15498 15500
+ 6875 1
+ 17 6620
= 15502 15503
spec 9038 127 9039
spec 15504 1 15505
subst 15493 9556 15494 15501 15506
subst 15493 15494 15488 15495 15507
= 15489 13
spec 9311 5 9312
refl 9854
law 15511
subst 15509 6695 14377 15510 15512
subst 15491 14990 15488 15508 15513
subst 15490 9854 15488 15514 15512
+ 127 13
+ 446 9089
= 15517 1
+ 5 6571
= 15519 8
refl 15381
law 15521
subst 15520 6695 14377 15510 15522
all 15356
spec 34 127 1825
spec 15524 1 15525
spec 9546 5 15526
subst 15518 15381 15488 15523 15527
= 15480 6620
refl 9555
law 15530
subst 15529 8 13 9346 15531
subst 15481 15516 15488 15528 15532
subst 15481 15488 9854 15515 15533
subst 15482 6695 112 15487 15534
subst 15481 113 17 15050 15535
mp 15478 15479 15536
intro 15537
mp 13855 1825 15538
intro 15539
gen 15540
mp 116 1825 15541
intro 15542
dne 15543
mp 8605 1825 15544
intro 15545
gen 15546
mp 116 1825 15547
intro 15548
dne 15549
intro 15550
intro 15551
gen 15552
gen 15553
gen 15554
mp 126 15477 15555
intro 15556
= 11720 1
spec 106 0 1825
= 11722 1
subst 15560 5 1 1825 11726
mp 15558 15559 15561
intro 15562
intro 15563
gen 15564
gen 15565
mp 111 15557 15566
intro 15567
= 11747 193
spec 100 51 1825
= 1 6
subst 15571 193 313 11766 14782
subst 11751 313 193 15572 11749
mp 15569 15570 15573
intro 15574
gen 15575
mp 103 15568 15576
intro 15577
spec 95 1 1825
spec 3 1 1825
mp 3 15579 15580
intro 15581
gen 15582
mp 98 15578 15583
intro 15584
= 11752 1
spec 90 0 1825
mp 15586 15587 11756
intro 15588
gen 15589
mp 93 15585 15590
intro 15591
* 69 193
* 17 221
= 15593 15594
imp 84 15595
all 15596
* 59 0
* 1 0
* 5 15599
= 15598 15600
ind 84
* 69 0
= 15603 1
* 5 0
* 17 0
= 15606 70
= 1 15605
mul0 1
law 15609
refl 15599
law 15611
subst 15608 15599 0 15610 15612
refl 15605
law 15614
subst 15607 0 15599 15613 15615
= 1 15606
mul0 5
law 15618
subst 15617 15605 0 15619 15615
subst 2532 15605 15600 15616 15620
mul0 59
law 15622
subst 15604 0 15600 15621 15623
mp 15601 15602 15624
* 430 6
= 15626 1
+ 82 69
* 430 5
+ 15629 430
= 15630 1
+ 83 69
+ 12423 430
= 15633 1
+ 59 5
* 17 15635
+ 69 17
* 112 15637
= 15638 335
= 1 14351
mulS 5 1
law 15641
refl 221
law 15643
subst 15640 221 15635 15642 15644
refl 15636
law 15646
subst 15639 15635 221 15645 15647
= 1 15638
+ 69 1
* 112 15650
+ 12423 335
= 15651 15652
spec 9990 59 9991
spec 15653 5 15654
subst 15649 15636 15632 15655 15647
subst 15634 15636 15594 15648 15656
= 15630 11504
refl 15628
law 15659
subst 15658 82 83 1825 15660
subst 15631 15632 15594 15657 15661
mulS 69 1
law 15663
subst 15627 15628 15594 15662 15664
intro 15665
gen 15666
mp 15597 15625 15667
gen 15668
gen 15669
mp 87 15592 15670
intro 15671
+ 112 17
* 15673 5
= 15674 1
* 1 18
* 5 15673
= 15677 1
+ 11118 64
+ 9764 2621
= 15680 1
+ 70 64
+ 148 2621
+ 148 1
= 15683 15684
spec 66 1 1825
spec 65 5 15686
refl 15682
law 15688
subst 15685 64 59 15687 15689
= 15680 14431
spec 65 17 15686
refl 15679
law 15693
subst 15691 11118 70 15692 15694
subst 15681 15682 77 15690 15695
* 5 113
+ 9764 59
= 15697 15698
spec 73 17 9185
spec 15699 5 15700
subst 15678 15679 77 15696 15701
* 15673 1
* 1 15673
= 15703 15704
spec 66 18 1825
spec 15705 1 15706
subst 15675 15676 77 15702 15707
gen 15708
gen 15709
gen 15710
mp 81 15672 15711
intro 15712
* 17 14556
+ 69 220
= 15714 15715
imp 72 15716
all 15717
* 5 11752
+ 59 15605
= 15719 15720
ind 72
* 17 11720
= 15723 1
= 69 1
+ 59 0
+ 69 0
= 15727 15650
refl 15726
law 15729
subst 15728 0 15605 15620 15730
= 1 15727
add0 59
law 15733
subst 15732 15726 59 15734 15730
subst 15725 15726 15720 15731 15735
= 15723 70
refl 15719
law 15738
subst 15737 11752 1 11756 15739
subst 15724 59 15720 15736 15740
mp 15721 15722 15741
* 112 14575
= 15743 1
* 17 9
* 112 14573
= 15746 1
+ 68 17
* 112 18
+ 15749 112
= 15750 1
+ 71 17
+ 430 148
+ 15753 112
= 15754 1
+ 70 17
+ 69 15756
+ 148 112
+ 430 15758
+ 430 1
= 15759 15760
mulS 17 1
law 15762
subst 14271 220 15756 15763 14273
refl 15757
law 15765
subst 15761 15756 220 15764 15766
+ 15753 1
+ 430 15684
= 15768 15769
+ 3963 5
+ 15771 1
+ 3963 8
= 15772 15773
all 15774
spec 23 69 1825
spec 15775 70 15776
spec 15770 17 15777
subst 15755 15757 15715 15767 15778
= 15750 6878
refl 15748
law 15781
subst 15780 68 71 1825 15782
subst 15751 15752 15715 15779 15783
mulS 17 8
law 15785
subst 15747 15748 15715 15784 15786
= 15743 335
refl 15714
law 15789
subst 15788 14556 9 14578 15790
subst 15744 15745 15715 15787 15791
intro 15792
gen 15793
mp 15718 15742 15794
gen 15795
gen 15796
mp 75 15713 15797
intro 15798
= 221 13284
imp 65 15800
all 15801
= 15599 48
ind 65
= 15605 1
* 0 5
= 1 15806
spec 49 1 1825
refl 48
law 15809
subst 15807 48 0 15808 15810
subst 15805 0 48 15811 15610
mp 15803 15804 15812
= 14351 1
= 15637 1
+ 64 5
= 1 6034
spec 62 1 1825
spec 61 5 15818
refl 13284
law 15820
subst 15817 13284 15816 15819 15821
= 15637 42
refl 15635
law 15824
subst 15823 59 64 1825 15825
subst 15815 15816 13284 15822 15826
subst 15814 15635 13284 15827 15642
intro 15828
gen 15829
mp 15802 15813 15830
gen 15831
mp 67 15799 15832
intro 15833
* 6 193
+ 221 193
= 15835 15836
imp 61 15837
all 15838
+ 15599 0
= 13407 15840
ind 61
= 13411 1
+ 15605 0
= 1 15844
add0 15599
law 15846
refl 15840
law 15848
subst 15845 15840 15599 15847 15849
subst 2532 15599 15840 15850 15613
subst 15843 0 15840 15851 13415
mp 15841 15842 15852
* 168 6
= 15854 1
+ 278 168
= 15856 1
+ 60 6
+ 69 5
+ 15859 168
= 15860 1
+ 60 5
s 15862
+ 15859 17
s 15864
= 15865 1
+ 15635 1
s 15867
+ 15637 5
s 15869
= 15870 1
+ 15635 193
+ 15637 6
= 15873 14807
refl 15872
law 15875
subst 15874 15635 221 15645 15876
= 1 15873
addS 15635 1
law 15879
subst 15878 15872 15868 15880 15876
subst 15871 15872 15836 15877 15881
= 15865 193
+ 15859 1
+ 15650 5
= 15884 15885
+ 523 1
+ 15760 5
= 15887 15888
all 15889
spec 29 59 1825
spec 15890 1 15891
spec 15886 5 15892
refl 15863
law 15894
subst 15883 15862 15867 15893 15895
subst 15866 15868 15836 15882 15896
addS 60 5
law 15898
subst 15861 15863 15836 15897 15899
= 15856 14811
subst 15901 58 60 1825 13535
subst 15857 15858 15836 15900 15902
mulS 6 1
law 15904
subst 15855 13533 15836 15903 15905
intro 15906
gen 15907
mp 15839 15853 15908
gen 15909
mp 63 15834 15910
intro 15911
* 51 193
= 15913 193
imp 56 15914
all 15915
* 51 0
= 15917 0
ind 56
mul0 51
law 15920
mp 15918 15919 15921
* 51 6
= 15923 1
+ 55 51
+ 244 51
= 15926 1
+ 55 0
s 15928
+ 244 0
s 15930
= 15931 1
s 55
= 245 193
refl 15933
law 15935
subst 15934 55 1 1825 15936
= 15931 193
add0 55
law 15939
refl 15929
law 15941
subst 15938 15928 55 15940 15942
subst 15932 15933 193 15937 15943
addS 55 0
law 15945
subst 15927 15929 193 15944 15946
mulS 51 1
law 15948
subst 15924 15925 193 15947 15949
intro 15950
gen 15951
mp 15916 15922 15952
mp 57 15912 15953
intro 15954
= 9131 1
+ 15599 1
+ 15605 5
= 15958 1
= 15958 13
refl 15957
law 15961
subst 15960 15599 0 15610 15962
subst 15959 2 1 15580 15963
mulS 1 0
law 15965
subst 15956 15957 1 15964 15966
gen 15967
mp 54 15955 15968
intro 15969
* 0 193
= 15971 0
imp 49 15972
all 15973
* 0 0
= 15975 0
ind 49
mul0 0
law 15978
mp 15976 15977 15979
* 0 6
= 15981 1
+ 48 0
+ 15806 0
= 15984 1
add0 48
law 15986
subst 15985 48 0 1825 15987
mulS 0 1
law 15989
subst 15982 15983 0 15988 15990
intro 15991
gen 15992
mp 15974 15980 15993
mp 50 15970 15994
intro 15995
= 113 25
imp 15997 2519
= 128 8
imp 15999 14284
all 16000
spec 40 17 1825
spec 16001 5 16002
spec 15998 1 16003
= 135 1
= 14864 1
spec 14 5 11748
subst 16006 13 8 16007 1825
subst 16005 42 8 16008 14900
mp 36 16004 16009
intro 16010
gen 16011
gen 16012
gen 16013
mp 47 15996 16014
intro 16015
+ 17 193
= 16017 14556
imp 16018 37
imp 38 16019
all 16020
= 11720 11752
imp 16022 104
ind 38
subst 15560 11752 1 11756 1825
subst 3842 11720 1 16025 14823
intro 16026
mp 16023 16024 16027
= 14859 9
inj 25 8
law 16030
+ 112 6
= 16032 1
subst 16033 14556 9 14578 1825
= 1 16032
addS 17 1
law 16036
refl 16017
law 16038
subst 16035 16017 14859 16037 16039
subst 14862 16017 9 16034 16040
mp 16029 16031 16041
mp 36 1825 16042
intro 16043
intro 16044
gen 16045
mp 16021 16028 16046
gen 16047
gen 16048
mp 41 16016 16049
intro 16050
+ 112 18
= 16052 1
+ 15673 5
= 16054 1
+ 9089 1
+ 17 112
+ 16057 1
= 16058 9832
spec 9038 17 9039
spec 16059 1 16060
= 16054 13
spec 6879 5 6880
refl 19
law 16064
subst 16062 18 9089 16063 16065
subst 16055 16056 31 16061 16066
= 1 16054
+ 15673 1
= 16069 9831
spec 9856 5 9857
spec 16070 1 16071
subst 16068 19 20 16072 16065
subst 16053 19 31 16067 16073
gen 16074
gen 16075
gen 16076
mp 35 16051 16077
intro 16078
+ 17 13
+ 135 17
= 1 16081
spec 9856 1 9857
spec 9037 5 16083
refl 26
law 16085
subst 16082 26 16080 16084 16086
= 16052 113
refl 20
law 16089
subst 16088 8 13 9346 16090
subst 16053 16080 26 16087 16091
subst 16055 20 26 16092 16072
gen 16093
gen 16094
gen 16095
mp 30 16079 16096
intro 16097
+ 18 193
+ 17 14556
= 16099 16100
imp 21 16101
all 16102
+ 8 0
+ 5 11752
= 16104 16105
ind 21
+ 18 0
= 16108 1
= 18 25
= 1 11720
refl 11752
law 16112
subst 16111 11752 1 11756 16113
refl 8
law 16115
subst 16110 1 11752 16114 16116
add0 8
law 16118
subst 16109 8 16105 16117 16119
mp 16106 16107 16120
+ 15673 6
= 16122 1
s 19
s 16054
= 16125 1
s 20
s 16052
= 16128 1
+ 17 9
+ 112 14573
= 16131 113
refl 16130
law 16133
subst 16132 9 14556 14581 16134
= 1 16131
addS 17 8
law 16137
subst 16136 16130 16127 16138 16134
subst 16129 16130 16100 16135 16139
= 16125 193
refl 16124
law 16142
subst 16141 19 20 1825 16143
subst 16126 16127 16100 16140 16144
addS 18 1
law 16146
subst 16123 16124 16100 16145 16147
intro 16148
gen 16149
mp 16103 16121 16150
gen 16151
gen 16152
mp 24 16098 16153
intro 16154
= 14556 11690
imp 14 16156
all 16157
= 11752 2
ind 14
= 1 1840
refl 2
law 16162
subst 16161 2 1 15580 16163
subst 15558 1 2 16164 11756
mp 16159 16160 16165
s 13
= 1 11693
spec 11 1 1825
spec 10 5 16169
subst 16168 11690 16167 16170 11768
= 14573 193
refl 9
law 16173
subst 16172 8 13 1825 16174
subst 14574 16167 11690 16171 16175
subst 14819 9 11690 16176 14578
intro 16177
gen 16178
mp 16158 16166 16179
gen 16180
mp 16 16155 16181
intro 16182
+ 6 193
s 14556
= 16184 16185
imp 10 16186
all 16187
+ 193 0
= 16189 11753
ind 10
+ 6 0
= 16192 1
subst 14760 1 11752 16114 14782
add0 193
law 16195
subst 16193 193 11753 16194 16196
mp 16190 16191 16197
+ 168 6
= 16199 1
s 7
s 11696
= 16202 1
s 9
s 14573
= 16205 193
refl 16204
law 16207
subst 16206 9 14556 14581 16208
= 16202 193
refl 16201
law 16211
subst 16210 7 9 1825 16212
subst 16203 16204 16185 16209 16213
addS 6 1
law 16215
subst 16200 16201 16185 16214 16216
intro 16217
gen 16218
mp 16188 16198 16219
gen 16220
mp 12 16183 16221
intro 16222
+ 0 193
= 16224 193
imp 3 16225
all 16226
+ 0 0
= 16228 0
ind 3
add0 0
law 16231
mp 16229 16230 16232
+ 0 6
= 16234 1
s 2
s 1840
= 16237 193
refl 16236
law 16239
subst 16238 2 1 1825 16240
addS 0 1
law 16242
subst 16235 16236 193 16241 16243
intro 16244
gen 16245
mp 16227 16233 16246
mp 4 16223 16247"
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
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = 0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((0 + n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((0 + n2) = n0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = (Nat.succ 0))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ n0) + n2) = 0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((0 + n2) = n0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((0 + n2) = n0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = (Nat.succ 0))))) :=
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
