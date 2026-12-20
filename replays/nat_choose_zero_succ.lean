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


namespace Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n2
s 4
= 3 5
bot
imp 6 7
all 8
imp 9 7
= 2 0
imp 10 11
+ 5 2
= 13 0
imp 14 7
all 15
imp 16 7
v n5
s 18
v n3
+ 19 20
= 21 0
s 1
+ 23 2
v n1
* 1 25
s 26
= 24 27
imp 28 7
all 29
imp 30 7
* 2 27
+ 32 1
= 4 33
imp 34 7
all 35
imp 36 7
imp 37 7
imp 31 38
imp 39 7
s 25
+ 41 2
* 5 20
s 43
= 42 44
imp 45 7
all 46
imp 47 7
v n4
* 2 44
+ 50 25
= 49 51
imp 52 7
all 53
imp 54 7
imp 55 7
imp 48 56
imp 57 7
* 5 25
s 59
+ 60 2
s 5
* 62 20
s 63
= 61 64
imp 65 7
all 66
imp 67 7
* 2 64
+ 69 59
= 49 70
imp 71 7
all 72
imp 73 7
imp 74 7
imp 68 75
imp 76 7
imp 58 77
imp 17 78
all 79
all 80
+ 19 2
= 82 27
imp 83 7
all 84
imp 85 7
+ 32 18
= 4 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 86 92
imp 93 7
imp 94 7
imp 81 95
imp 96 7
imp 97 7
imp 40 98
imp 99 7
imp 100 7
all 101
imp 102 7
imp 103 7
all 104
imp 105 7
v n10
s 107
= 13 108
imp 109 7
all 110
imp 111 7
imp 112 78
all 113
all 114
s 49
+ 116 2
v n8
s 118
s 119
* 120 25
s 121
= 117 122
imp 123 7
all 124
imp 125 7
* 2 122
+ 127 49
= 4 128
imp 129 7
all 130
imp 131 7
imp 132 7
imp 126 133
imp 134 7
imp 135 7
imp 115 136
imp 137 7
imp 138 7
imp 40 139
imp 140 7
imp 141 7
all 142
imp 143 7
imp 144 7
all 145
imp 146 7
= 13 118
imp 148 7
all 149
imp 150 7
imp 151 78
all 152
all 153
s 20
+ 155 2
v n6
s 157
* 158 25
s 159
= 156 160
imp 161 7
all 162
imp 163 7
* 2 160
+ 165 20
= 4 166
imp 167 7
all 168
imp 169 7
imp 170 7
imp 164 171
imp 172 7
imp 173 7
imp 154 174
imp 175 7
imp 176 7
imp 40 177
imp 178 7
imp 179 7
all 180
imp 181 7
imp 182 7
all 183
imp 184 7
* 25 2
* 186 49
= 187 4
imp 188 7
imp 185 189
imp 190 7
imp 191 7
imp 147 192
imp 193 7
imp 194 7
imp 106 195
imp 196 7
imp 197 7
imp 22 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 203 7
all 204
imp 205 7
imp 206 7
all 207
imp 208 7
imp 209 7
all 210
imp 211 7
imp 17 212
imp 213 7
imp 12 214
imp 215 7
imp 216 11
all 217
all 218"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
= 2 5
bot
imp 76 77
all 78
imp 79 77
all 80
= 25 5
imp 82 77
all 83
imp 84 77
s 17
+ 86 1
= 87 6
imp 88 77
all 89
imp 90 77
imp 85 91
all 92
all 93
v n3
s 95
+ 96 1
= 97 17
imp 98 77
all 99
imp 100 77
= 1 0
imp 101 102
= 25 95
imp 104 77
all 105
imp 106 77
v n5
+ 108 95
v n6
= 109 110
s 39
+ 112 1
* 39 5
s 114
= 113 115
imp 116 77
all 117
imp 118 77
* 1 115
+ 120 39
= 17 121
imp 122 77
all 123
imp 124 77
imp 125 77
imp 119 126
imp 127 77
v n11
= 87 129
imp 130 77
all 131
imp 132 77
* 86 95
s 134
= 7 135
imp 136 77
all 137
imp 138 77
v n4
* 1 135
+ 141 5
= 140 142
imp 143 77
all 144
imp 145 77
imp 146 77
imp 139 147
imp 148 77
* 86 5
s 150
+ 151 1
s 86
* 153 95
s 154
= 152 155
imp 156 77
all 157
imp 158 77
* 1 155
+ 160 150
= 140 161
imp 162 77
all 163
imp 164 77
imp 165 77
imp 159 166
imp 167 77
imp 149 168
imp 133 169
all 170
all 171
s 108
+ 173 1
v n9
s 175
* 176 5
s 177
= 174 178
imp 179 77
all 180
imp 181 77
* 1 178
+ 183 108
= 17 184
imp 185 77
all 186
imp 187 77
imp 188 77
imp 182 189
imp 190 77
imp 191 77
imp 172 192
imp 193 77
imp 194 77
imp 128 195
imp 196 77
imp 197 77
all 198
imp 199 77
imp 200 77
all 201
imp 202 77
v n10
= 87 204
imp 205 77
all 206
imp 207 77
imp 208 169
all 209
all 210
s 140
+ 212 1
v n8
s 214
* 215 5
s 216
= 213 217
imp 218 77
all 219
imp 220 77
* 1 217
+ 222 140
= 17 223
imp 224 77
all 225
imp 226 77
imp 227 77
imp 221 228
imp 229 77
imp 230 77
imp 211 231
imp 232 77
imp 233 77
imp 128 234
imp 235 77
imp 236 77
all 237
imp 238 77
imp 239 77
all 240
imp 241 77
= 87 214
imp 243 77
all 244
imp 245 77
imp 246 169
all 247
all 248
s 110
* 250 5
s 251
= 97 252
imp 253 77
all 254
imp 255 77
* 1 252
+ 257 95
= 17 258
imp 259 77
all 260
imp 261 77
imp 262 77
imp 256 263
imp 264 77
imp 265 77
imp 249 266
imp 267 77
imp 268 77
imp 128 269
imp 270 77
imp 271 77
all 272
imp 273 77
imp 274 77
all 275
imp 276 77
* 47 140
= 278 17
imp 279 77
imp 277 280
imp 281 77
imp 282 77
imp 242 283
imp 284 77
imp 285 77
imp 203 286
imp 287 77
imp 288 77
imp 111 289
imp 290 77
imp 291 77
all 292
imp 293 77
imp 294 77
all 295
imp 296 77
imp 297 77
all 298
imp 299 77
imp 300 77
all 301
imp 302 77
imp 107 303
imp 304 77
imp 103 305
imp 306 77
imp 307 102
imp 101 308
all 309
all 310
all 311
+ 39 1
= 313 6
imp 314 77
all 315
imp 316 77
all 317
= 313 86
imp 319 77
all 320
imp 321 77
imp 322 102
= 87 0
imp 324 77
all 325
imp 326 77
+ 173 95
= 328 0
imp 327 169
all 330
all 331
= 174 115
imp 333 77
all 334
imp 335 77
+ 120 108
= 17 337
imp 338 77
all 339
imp 340 77
imp 341 77
imp 336 342
imp 343 77
imp 344 77
imp 332 345
imp 346 77
imp 347 77
imp 128 348
imp 349 77
imp 350 77
all 351
imp 352 77
imp 353 77
all 354
imp 355 77
s 204
= 87 357
imp 358 77
all 359
imp 360 77
imp 361 169
all 362
all 363
s 215
* 365 5
s 366
= 213 367
imp 368 77
all 369
imp 370 77
* 1 367
+ 372 140
= 17 373
imp 374 77
all 375
imp 376 77
imp 377 77
imp 371 378
imp 379 77
imp 380 77
imp 364 381
imp 382 77
imp 383 77
imp 128 384
imp 385 77
imp 386 77
all 387
imp 388 77
imp 389 77
all 390
imp 391 77
imp 392 283
imp 393 77
imp 394 77
imp 356 395
imp 396 77
imp 397 77
imp 329 398
imp 399 77
imp 400 77
all 401
imp 402 77
imp 403 77
all 404
imp 405 77
imp 406 77
all 407
imp 408 77
imp 409 77
all 410
imp 411 77
imp 327 412
imp 413 77
imp 323 414
imp 415 77
= 313 96
imp 417 77
all 418
imp 419 77
imp 420 102
= 97 0
imp 422 77
all 423
imp 424 77
+ 250 95
= 426 0
s 129
= 87 428
imp 429 77
all 430
imp 431 77
imp 432 169
all 433
all 434
s 176
* 436 5
s 437
= 213 438
imp 439 77
all 440
imp 441 77
* 1 438
+ 443 140
= 17 444
imp 445 77
all 446
imp 447 77
imp 448 77
imp 442 449
imp 450 77
imp 451 77
imp 435 452
imp 453 77
imp 454 77
imp 128 455
imp 456 77
imp 457 77
all 458
imp 459 77
imp 460 77
all 461
imp 462 77
imp 463 283
imp 464 77
imp 465 77
imp 356 466
imp 467 77
imp 468 77
imp 427 469
imp 470 77
imp 471 77
all 472
imp 473 77
imp 474 77
all 475
imp 476 77
imp 477 77
all 478
imp 479 77
imp 480 77
all 481
imp 482 77
imp 425 483
imp 484 77
imp 421 485
imp 486 77
imp 487 102
imp 420 488
= 313 17
imp 490 77
all 491
imp 492 77
imp 493 102
= 25 0
imp 495 77
all 496
imp 497 77
= 109 0
imp 356 286
imp 500 77
imp 501 77
imp 499 502
imp 503 77
imp 504 77
all 505
imp 506 77
imp 507 77
all 508
imp 509 77
imp 510 77
all 511
imp 512 77
imp 513 77
all 514
imp 515 77
imp 498 516
imp 517 77
imp 494 518
imp 519 77
imp 520 102
imp 493 521
all 522
hyp
spec 311 0 524
spec 523 6 525
spec 489 1 526
spec 317 5 524
mp 322 527 528
mp 416 529 524
intro 530
gen 531
gen 532
intro 533
imp 80 317
spec 93 0 524
spec 535 1 536
spec 80 1 524
mp 80 537 538
gen 539
mp 318 534 540
intro 541
mp 103 524 524
intro 543
intro 544
mp 306 524 545
intro 546
dne 547
mp 101 548 524
intro 549
intro 550
gen 551
gen 552
gen 553
mp 312 542 554
intro 555
= 97 86
imp 557 77
all 558
imp 559 77
spec 558 1 524
+ 96 5
s 1
= 562 563
= 1 17
+ 95 5
= 1 566
refl 25
law 568
subst 567 25 5 524 569
refl 5
law 571
subst 565 5 25 570 572
= 562 1
+ 1 17
+ 39 575
s 25
s 566
= 1 578
= 578 1
+ 575 39
+ 5 95
+ 582 39
= 583 1
+ 39 17
+ 1 585
+ 5 313
+ 39 8
= 587 588
spec 34 1 524
spec 33 39 590
spec 589 17 591
+ 17 39
+ 1 593
+ 95 39
+ 5 595
= 596 8
+ 95 1
+ 1 95
= 598 599
spec 15 17 524
spec 600 39 601
refl 594
law 603
subst 597 593 585 602 604
+ 582 1
+ 5 598
= 606 607
spec 23 1 524
spec 22 17 609
spec 608 39 610
subst 584 594 586 605 611
subst 584 586 576 592 612
s 575
= 1 583
+ 575 0
s 616
+ 582 0
s 618
= 619 563
add0 575
law 621
refl 617
law 623
subst 620 616 575 622 624
addS 575 0
law 626
subst 584 617 614 625 627
refl 581
law 629
subst 615 581 614 628 630
= 578 563
spec 600 1 601
refl 577
law 634
subst 632 25 575 633 635
subst 580 614 581 631 636
subst 580 581 576 613 637
subst 579 577 576 638 635
+ 585 1
+ 39 95
+ 641 5
= 642 1
+ 39 25
+ 39 566
= 645 313
refl 644
law 647
subst 646 25 575 633 648
+ 641 1
+ 39 598
= 650 651
+ 39 5
+ 653 1
= 654 588
all 655
spec 23 39 524
spec 656 17 657
spec 652 1 658
subst 643 644 576 649 659
= 562 13
= 96 1
= 1 595
= 595 1
+ 17 0
s 665
+ 95 0
s 667
= 668 563
add0 17
law 670
refl 666
law 672
subst 669 665 17 671 673
addS 17 0
law 675
subst 664 666 86 674 676
refl 593
law 678
subst 663 593 86 677 679
subst 662 593 585 602 680
refl 87
law 682
subst 661 86 585 681 683
subst 574 640 576 660 684
subst 574 576 577 639 685
subst 564 25 5 573 686
mp 88 561 687
intro 688
mp 560 524 689
intro 690
gen 691
mp 84 524 692
intro 693
dne 694
intro 695
gen 696
gen 697
mp 94 556 698
intro 699
spec 78 1 524
spec 3 1 524
mp 3 701 702
intro 703
gen 704
mp 81 700 705
intro 706
* 57 563
* 5 563
* 17 709
= 708 710
imp 72 711
all 712
* 47 0
* 1 0
* 5 715
= 714 716
ind 72
* 57 0
= 719 1
= 0 1
* 5 0
* 17 0
= 723 58
= 1 722
mul0 1
law 726
refl 715
law 728
subst 725 715 0 727 729
refl 722
law 731
subst 724 0 715 730 732
= 1 723
mul0 5
law 735
subst 734 722 0 736 732
subst 721 722 716 733 737
mul0 47
law 739
subst 720 0 716 738 740
mp 717 718 741
* 95 17
* 743 6
= 744 1
+ 70 57
* 743 5
+ 747 743
= 748 1
+ 71 57
* 95 57
+ 751 743
= 752 1
+ 47 5
* 17 754
+ 57 17
* 95 756
* 95 1
= 757 758
* 17 6
= 1 760
mulS 5 1
law 762
refl 709
law 764
subst 761 709 754 763 765
refl 755
law 767
subst 759 754 709 766 768
= 1 757
+ 57 1
* 95 771
+ 751 758
= 772 773
* 140 8
* 140 5
* 140 1
+ 776 777
= 775 778
all 779
spec 62 17 524
spec 780 47 781
spec 774 5 782
subst 770 755 750 783 768
subst 753 755 710 769 784
+ 1 743
= 748 786
refl 746
law 788
subst 787 70 71 524 789
subst 749 750 710 785 790
mulS 57 1
law 792
subst 745 746 710 791 793
intro 794
gen 795
mp 713 742 796
gen 797
gen 798
mp 75 707 799
intro 800
+ 95 17
* 802 5
= 803 1
* 1 18
* 5 802
= 806 1
* 1 17
+ 808 52
* 5 95
* 5 17
+ 810 811
= 812 1
+ 58 52
* 95 5
+ 815 811
+ 815 1
= 816 817
spec 54 1 524
spec 53 5 819
refl 814
law 821
subst 818 52 47 820 822
+ 1 811
= 812 824
spec 53 17 819
refl 809
law 827
subst 825 808 58 826 828
subst 813 814 65 823 829
* 5 598
+ 810 47
= 831 832
spec 62 1 524
spec 61 17 834
spec 833 5 835
subst 807 809 65 830 836
* 802 1
* 1 802
= 838 839
spec 54 18 524
spec 840 1 841
subst 804 805 65 837 842
gen 843
gen 844
gen 845
mp 69 801 846
intro 847
+ 5 563
* 17 849
* 17 563
+ 57 851
= 850 852
imp 60 853
all 854
+ 1 0
* 5 856
+ 47 722
= 857 858
ind 60
+ 5 0
* 17 861
= 862 1
= 57 1
+ 47 0
+ 57 0
= 866 771
refl 865
law 868
subst 867 0 722 737 869
= 1 866
add0 47
law 872
subst 871 865 47 873 869
subst 864 865 858 870 874
= 862 58
add0 1
law 877
refl 857
law 879
subst 876 856 1 878 880
subst 863 47 858 875 881
mp 859 860 882
+ 17 6
* 95 884
= 885 1
* 17 9
s 18
* 95 888
= 889 1
+ 56 17
* 95 18
+ 892 95
= 893 1
+ 59 17
+ 743 815
+ 896 95
= 897 1
+ 58 17
+ 57 899
+ 815 95
+ 743 901
+ 743 1
= 902 903
* 95 6
= 1 905
mulS 17 1
law 907
refl 851
law 909
subst 906 851 899 908 910
refl 900
law 912
subst 904 899 851 911 913
+ 896 1
+ 743 817
= 915 916
* 140 95
+ 918 5
+ 919 1
+ 918 8
= 920 921
all 922
spec 23 57 524
spec 923 58 924
spec 917 17 925
subst 898 900 852 914 926
= 893 599
refl 891
law 929
subst 928 56 59 524 930
subst 894 895 852 927 931
mulS 17 8
law 933
subst 890 891 852 932 934
= 885 758
addS 5 1
law 937
refl 850
law 939
subst 936 849 9 938 940
subst 886 887 852 935 941
intro 942
gen 943
mp 855 883 944
gen 945
gen 946
mp 63 848 947
intro 948
* 563 5
= 709 950
imp 53 951
all 952
= 715 36
ind 53
= 722 1
* 0 5
= 1 957
spec 37 1 524
refl 36
law 960
subst 958 36 0 959 961
subst 956 0 36 962 727
mp 954 955 963
= 760 1
= 756 1
+ 52 5
* 6 17
= 1 968
spec 50 1 524
spec 49 5 970
refl 950
law 972
subst 969 950 967 971 973
= 756 575
refl 754
law 976
subst 975 47 52 524 977
subst 966 967 950 974 978
subst 965 754 950 979 763
intro 980
gen 981
mp 953 964 982
gen 983
mp 55 949 984
intro 985
* 6 563
+ 709 563
= 987 988
imp 49 989
all 990
* 563 0
+ 715 0
= 992 993
ind 49
* 6 0
= 996 1
+ 722 0
= 1 998
add0 715
law 1000
refl 993
law 1002
subst 999 993 715 1001 1003
subst 721 715 993 1004 730
mul0 563
law 1006
subst 997 0 993 1005 1007
mp 994 995 1008
* 86 6
= 1010 1
+ 46 6
+ 150 86
= 1013 1
+ 48 6
+ 57 5
+ 1016 86
= 1017 1
+ 48 5
s 1019
+ 1016 17
s 1021
= 1022 1
+ 754 1
s 1024
+ 756 5
s 1026
= 1027 1
+ 754 563
+ 756 6
+ 1 6
= 1030 1031
refl 1029
law 1033
subst 1032 754 709 766 1034
= 1 1030
addS 754 1
law 1037
subst 1036 1029 1025 1038 1034
subst 1028 1029 988 1035 1039
= 1022 563
+ 1016 1
+ 771 5
= 1042 1043
+ 743 5
+ 1045 1
+ 903 5
= 1046 1047
all 1048
spec 29 47 524
spec 1049 1 1050
spec 1044 5 1051
refl 1020
law 1053
subst 1041 1019 1024 1052 1054
subst 1023 1025 988 1040 1055
addS 48 5
law 1057
subst 1018 1020 988 1056 1058
+ 1 86
= 1013 1060
refl 1012
law 1062
subst 1061 46 48 524 1063
subst 1014 1015 988 1059 1064
mulS 6 1
law 1066
subst 1011 1012 988 1065 1067
intro 1068
gen 1069
mp 991 1009 1070
gen 1071
mp 51 986 1072
intro 1073
* 39 563
= 1075 563
imp 44 1076
all 1077
* 39 0
= 1079 0
ind 44
mul0 39
law 1082
mp 1080 1081 1083
* 39 6
= 1085 1
+ 43 39
+ 114 39
= 1088 1
+ 43 0
s 1090
+ 114 0
s 1092
= 1093 1
s 43
= 115 563
refl 1095
law 1097
subst 1096 43 1 524 1098
= 1093 563
add0 43
law 1101
refl 1091
law 1103
subst 1100 1090 43 1102 1104
subst 1094 1095 563 1099 1105
addS 43 0
law 1107
subst 1089 1091 563 1106 1108
mulS 39 1
law 1110
subst 1086 1087 563 1109 1111
intro 1112
gen 1113
mp 1078 1084 1114
mp 45 1074 1115
intro 1116
* 5 39
= 1118 1
+ 715 1
+ 722 5
= 1121 1
= 1121 13
refl 1120
law 1124
subst 1123 715 0 727 1125
subst 1122 2 1 702 1126
mulS 1 0
law 1128
subst 1119 1120 1 1127 1129
gen 1130
mp 42 1117 1131
intro 1132
* 0 563
= 1134 0
imp 37 1135
all 1136
* 0 0
= 1138 0
ind 37
mul0 0
law 1141
mp 1139 1140 1142
* 0 6
= 1144 1
+ 36 0
+ 957 0
= 1147 1
add0 36
law 1149
subst 1148 36 0 524 1150
mulS 0 1
law 1152
subst 1145 1146 0 1151 1153
intro 1154
gen 1155
mp 1137 1143 1156
mp 38 1133 1157
intro 1158
+ 95 18
= 1160 1
+ 802 5
= 1162 1
+ 5 17
+ 1164 1
+ 17 95
+ 1166 1
+ 17 598
= 1167 1168
+ 566 1
+ 95 8
= 1170 1171
all 1172
spec 23 5 524
spec 1173 17 1174
spec 1169 1 1175
= 1162 13
spec 600 5 601
refl 19
law 1179
subst 1177 18 1164 1178 1180
subst 1163 1165 31 1176 1181
= 1 1162
+ 802 1
+ 95 25
= 1184 1185
+ 140 5
+ 1187 1
+ 140 8
= 1188 1189
all 1190
spec 23 17 524
spec 1191 5 1192
spec 1186 1 1193
subst 1183 19 20 1194 1180
subst 1161 19 31 1182 1195
gen 1196
gen 1197
gen 1198
mp 35 1159 1199
intro 1200
+ 17 13
+ 566 17
= 1 1203
spec 1191 1 1192
spec 1172 5 1205
refl 26
law 1207
subst 1204 26 1202 1206 1208
= 1160 598
= 25 575
spec 15 5 524
spec 1211 1 1212
refl 20
law 1214
subst 1210 8 13 1213 1215
subst 1161 1202 26 1209 1216
subst 1163 20 26 1217 1194
gen 1218
gen 1219
gen 1220
mp 30 1201 1221
intro 1222
+ 18 563
+ 17 849
= 1224 1225
imp 21 1226
all 1227
+ 8 0
+ 5 856
= 1229 1230
ind 21
+ 18 0
= 1233 1
= 18 25
= 1 861
refl 856
law 1237
subst 1236 856 1 878 1238
refl 8
law 1240
subst 1235 1 856 1239 1241
add0 8
law 1243
subst 1234 8 1230 1242 1244
mp 1231 1232 1245
+ 802 6
= 1247 1
s 19
s 1162
= 1250 1
s 20
s 1160
= 1253 1
+ 17 9
+ 95 888
= 1256 598
= 1 884
refl 849
law 1259
subst 1258 849 9 938 1260
refl 1255
law 1262
subst 1257 9 849 1261 1263
= 1 1256
addS 17 8
law 1266
subst 1265 1255 1252 1267 1263
subst 1254 1255 1225 1264 1268
= 1250 563
refl 1249
law 1271
subst 1270 19 20 524 1272
subst 1251 1252 1225 1269 1273
addS 18 1
law 1275
subst 1248 1249 1225 1274 1276
intro 1277
gen 1278
mp 1228 1246 1279
gen 1280
gen 1281
mp 24 1223 1282
intro 1283
+ 563 5
= 849 1285
imp 14 1286
all 1287
= 856 2
ind 14
= 861 1
+ 0 5
= 1 1292
refl 2
law 1294
subst 1293 2 1 702 1295
subst 1291 1 2 1296 878
mp 1289 1290 1297
= 884 1
= 888 1
s 13
+ 6 17
= 1 1302
spec 11 1 524
spec 10 5 1304
refl 1285
law 1306
subst 1303 1285 1301 1305 1307
= 888 563
refl 9
law 1310
subst 1309 8 13 524 1311
subst 1300 1301 1285 1308 1312
subst 1299 9 1285 1313 938
intro 1314
gen 1315
mp 1288 1298 1316
gen 1317
mp 16 1284 1318
intro 1319
+ 6 563
s 849
= 1321 1322
imp 10 1323
all 1324
+ 563 0
s 856
= 1326 1327
ind 10
+ 6 0
= 1330 1
= 6 563
refl 563
law 1333
subst 1332 1 856 1239 1334
add0 563
law 1336
subst 1331 563 1327 1335 1337
mp 1328 1329 1338
+ 86 6
= 1340 1
s 7
+ 86 5
s 1343
= 1344 1
s 9
s 888
= 1347 563
refl 1346
law 1349
subst 1348 9 849 1261 1350
= 1344 563
refl 1342
law 1353
subst 1352 7 9 524 1354
subst 1345 1346 1322 1351 1355
addS 6 1
law 1357
subst 1341 1342 1322 1356 1358
intro 1359
gen 1360
mp 1325 1339 1361
gen 1362
mp 12 1320 1363
intro 1364
+ 0 563
= 1366 563
imp 3 1367
all 1368
+ 0 0
= 1370 0
ind 3
add0 0
law 1373
mp 1371 1372 1374
+ 0 6
= 1376 1
s 2
s 1292
= 1379 563
refl 1378
law 1381
subst 1380 2 1 524 1382
addS 0 1
law 1384
subst 1377 1378 563 1383 1385
intro 1386
gen 1387
mp 1369 1375 1388
mp 4 1365 1389"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ 0) + n2) = (Nat.succ n0)) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, ((((Nat.succ n0) + n2) = 0) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((((Nat.succ n0) + n2) = 0) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = 0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (n1 = 0)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ 0) + n2) = (Nat.succ n0))) → (n1 = 0)) ∧ ((∃ n2 : Nat, (((Nat.succ n0) + n2) = 0)) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, ((((Nat.succ n0) + n2) = 0) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = 0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (n1 = 0)))) :=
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
