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
v n0
+ 2 3
v n2
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n3
= 11 12
imp 13 7
all 14
imp 15 7
v n5
+ 17 3
= 18 1
imp 19 7
all 20
imp 21 7
v n1
= 23 0
imp 22 24
+ 12 3
= 26 1
imp 27 7
all 28
imp 29 7
imp 30 24
= 4 17
imp 32 7
all 33
imp 34 7
= 4 12
imp 36 7
all 37
imp 38 7
s 23
= 40 12
* 1 23
s 42
= 4 43
imp 44 7
all 45
imp 46 7
* 3 43
+ 48 1
= 5 49
imp 50 7
all 51
imp 52 7
imp 53 7
imp 47 54
imp 55 7
s 5
+ 57 3
v n6
= 58 59
imp 60 7
all 61
imp 62 7
+ 40 3
* 57 12
s 65
= 64 66
imp 67 7
all 68
imp 69 7
v n4
* 3 66
+ 72 23
= 71 73
imp 74 7
all 75
imp 76 7
imp 77 7
imp 70 78
imp 79 7
v n11
* 23 81
s 82
+ 83 3
s 57
* 85 12
s 86
= 84 87
imp 88 7
all 89
imp 90 7
* 3 87
+ 92 82
= 71 93
imp 94 7
all 95
imp 96 7
imp 97 7
imp 91 98
imp 99 7
imp 80 100
imp 63 101
all 102
all 103
s 12
+ 105 3
s 71
* 107 23
s 108
= 106 109
imp 110 7
all 111
imp 112 7
* 3 109
+ 114 12
= 5 115
imp 116 7
all 117
imp 118 7
imp 119 7
imp 113 120
imp 121 7
imp 122 7
imp 104 123
imp 124 7
imp 125 7
imp 56 126
imp 127 7
imp 128 7
all 129
imp 130 7
imp 131 7
all 132
imp 133 7
= 64 17
imp 135 7
all 136
imp 137 7
v n7
* 23 139
= 18 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 138 145
imp 146 7
imp 147 7
imp 134 148
imp 149 7
imp 150 7
imp 41 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 39 159
imp 35 160
imp 161 7
imp 31 162
imp 163 7
imp 164 7
imp 25 165
imp 166 7
+ 71 3
= 168 1
imp 169 7
all 170
imp 171 7
= 3 0
imp 172 173
imp 30 173
= 4 71
imp 176 7
all 177
imp 178 7
= 40 5
v n10
* 23 181
s 182
+ 183 3
= 184 87
imp 185 7
all 186
imp 187 7
+ 92 182
= 71 189
imp 190 7
all 191
imp 192 7
imp 193 7
imp 188 194
imp 195 7
imp 80 196
imp 63 197
all 198
all 199
imp 200 123
imp 201 7
imp 202 7
imp 56 203
imp 204 7
imp 205 7
all 206
imp 207 7
imp 208 7
all 209
imp 210 7
* 23 59
= 18 212
imp 213 7
all 214
imp 215 7
imp 216 7
imp 138 217
imp 218 7
imp 219 7
imp 211 220
imp 221 7
imp 222 7
imp 180 223
imp 224 7
imp 225 7
all 226
imp 227 7
imp 228 7
all 229
imp 230 7
imp 39 231
imp 179 232
imp 233 7
imp 175 234
imp 235 7
imp 236 7
imp 174 237
imp 238 7
= 11 23
imp 240 7
all 241
imp 242 7
imp 239 243
imp 167 244
all 245
all 246
imp 16 247
imp 10 248
all 249
all 250
all 251"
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
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
v n5
* 5 252
s 253
+ 254 1
s 168
* 256 112
s 257
= 255 258
imp 259 89
all 260
imp 261 89
* 1 258
+ 263 253
= 127 264
imp 265 89
all 266
imp 267 89
imp 268 89
imp 262 269
imp 270 89
imp 251 271
imp 236 272
all 273
all 274
imp 232 89
imp 275 276
imp 277 89
imp 278 89
imp 232 279
imp 280 89
imp 281 89
all 282
imp 283 89
imp 284 89
all 285
imp 286 89
all 287
+ 51 1
= 289 6
imp 290 89
all 291
imp 292 89
all 293
= 289 17
imp 295 89
all 296
imp 297 89
= 289 5
imp 299 89
all 300
imp 301 89
= 289 69
imp 303 89
all 304
imp 305 89
imp 302 306
imp 298 307
all 308
all 309
* 112 1
= 311 17
imp 312 89
all 313
imp 314 89
= 311 69
imp 316 89
all 317
imp 318 89
imp 315 319
all 320
all 321
all 322
imp 173 108
all 324
all 325
= 25 69
imp 327 89
all 328
imp 329 89
imp 302 330
all 331
all 332
= 8 112
imp 334 89
all 335
imp 336 89
= 59 17
imp 338 89
all 339
imp 340 89
imp 337 341
imp 302 342
all 343
imp 121 89
imp 344 345
imp 346 89
imp 347 89
imp 302 348
imp 349 89
imp 350 89
all 351
imp 352 89
all 353
all 354
s 112
= 7 356
imp 357 89
all 358
imp 359 89
* 356 1
+ 361 5
= 362 17
imp 363 89
all 364
imp 365 89
imp 366 89
imp 360 367
imp 368 89
imp 369 89
all 370
imp 371 89
all 372
all 373
* 238 1
+ 375 5
= 376 127
imp 377 89
all 378
imp 379 89
imp 380 89
imp 242 381
imp 382 89
imp 383 251
all 384
all 385
all 386
all 387
imp 251 89
all 389
imp 390 89
all 391
all 392
all 393
imp 302 197
all 395
* 5 5
* 5 397
s 398
= 58 399
imp 400 89
all 401
imp 402 89
imp 302 403
all 404
* 112 17
* 406 59
* 148 70
= 407 408
all 409
all 410
all 411
all 412
= 289 127
imp 414 89
all 415
imp 416 89
= 8 127
imp 418 89
all 419
imp 420 89
= 59 252
imp 422 89
all 423
imp 424 89
imp 421 425
imp 302 426
all 427
= 25 112
imp 429 89
all 430
imp 431 89
= 7 17
imp 433 89
all 434
imp 435 89
* 168 252
s 437
* 438 5
* 356 252
s 440
* 441 1
s 442
= 439 443
imp 444 89
all 445
imp 446 89
imp 447 89
all 448
imp 449 89
imp 436 450
imp 432 451
imp 428 452
imp 417 453
all 454
all 455
all 456
all 457
s 70
* 5 459
+ 460 1
* 17 461
s 462
s 69
* 464 459
= 463 465
all 466
all 467
all 468
= 59 112
imp 470 89
all 471
imp 472 89
imp 204 473
imp 302 474
all 475
= 7 112
imp 477 89
all 478
imp 479 89
* 6 127
s 481
* 482 1
* 356 127
s 484
* 485 17
s 486
= 483 487
imp 488 89
all 489
imp 490 89
imp 480 491
all 492
imp 493 89
all 494
imp 495 89
imp 476 496
imp 298 497
all 498
all 499
s 361
+ 406 5
* 501 502
+ 17 503
* 1 502
+ 505 17
* 506 356
+ 507 5
= 504 508
all 509
all 510
all 511
all 512
= 169 485
imp 514 89
all 515
imp 516 89
* 1 485
+ 518 17
= 252 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
* 485 1
= 527 5
imp 528 89
all 529
imp 530 89
+ 252 5
= 532 519
imp 533 89
all 534
imp 535 89
imp 536 89
imp 517 537
imp 538 89
imp 531 539
imp 526 540
all 541
all 542
all 543
all 544
all 545
= 289 112
imp 547 89
all 548
imp 549 89
= 59 127
imp 551 89
all 552
imp 553 89
imp 337 554
imp 302 555
all 556
= 5 519
imp 558 89
all 559
imp 560 89
imp 561 89
imp 517 562
imp 563 89
= 169 252
imp 565 89
all 566
imp 567 89
v n6
* 168 569
s 570
= 7 571
imp 572 89
all 573
imp 574 89
v n7
* 1 571
+ 577 5
= 576 578
imp 579 89
all 580
imp 581 89
imp 582 89
imp 575 583
imp 584 89
= 112 578
imp 586 89
all 587
imp 588 89
imp 589 89
imp 575 590
imp 591 89
imp 585 592
imp 568 593
all 594
all 595
imp 596 89
imp 564 597
imp 598 89
imp 599 89
all 600
imp 601 89
imp 337 602
imp 557 603
imp 550 604
all 605
all 606
all 607
all 608
imp 251 421
all 610
all 611
all 612
all 613
imp 200 436
all 615
all 616
s 127
+ 618 1
s 252
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 252
* 618 1
+ 628 17
= 629 252
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 356
imp 640 89
all 641
imp 642 89
+ 361 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 362 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 360 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 251 383
all 665
all 666
all 667
all 668
= 7 485
imp 670 89
all 671
imp 672 89
+ 518 5
= 252 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 526 682
all 683
all 684
all 685
all 686
all 687
= 128 5
imp 689 89
all 690
imp 691 89
* 168 127
s 693
= 7 694
imp 695 89
all 696
imp 697 89
* 1 694
+ 699 5
= 112 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 698 705
imp 706 89
imp 585 707
imp 568 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 344 715
imp 302 716
all 717
all 718
all 719
all 720
+ 356 1
s 625
= 722 723
imp 724 89
all 725
imp 726 89
* 1 723
+ 728 112
= 17 729
imp 730 89
all 731
imp 732 89
imp 733 89
imp 727 734
imp 735 89
= 169 569
imp 737 89
all 738
imp 739 89
* 168 576
s 741
= 7 742
imp 743 89
all 744
imp 745 89
v n8
* 1 742
+ 748 5
= 747 749
imp 750 89
all 751
imp 752 89
imp 753 89
imp 746 754
imp 755 89
imp 756 251
imp 740 757
all 758
all 759
imp 760 89
imp 736 761
imp 762 89
imp 763 89
all 764
imp 765 89
imp 766 89
all 767
imp 768 89
all 769
all 770
all 771
all 772
* 168 747
s 774
= 7 775
imp 776 89
all 777
imp 778 89
v n9
* 1 775
+ 781 5
= 780 782
imp 783 89
all 784
imp 785 89
imp 786 89
imp 779 787
imp 788 89
imp 789 585
imp 568 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 252 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 585
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 576
s 815
+ 816 1
= 817 258
imp 818 89
all 819
imp 820 89
+ 263 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 251 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 232 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 569
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 252
s 854
+ 855 1
s 618
* 857 5
s 858
= 856 859
imp 860 89
all 861
imp 862 89
* 1 859
+ 864 854
= 17 865
imp 866 89
all 867
imp 868 89
imp 869 89
imp 863 870
imp 871 89
imp 872 89
imp 853 873
imp 874 89
imp 875 89
imp 232 876
imp 877 89
imp 878 89
all 879
imp 880 89
imp 881 89
all 882
imp 883 89
imp 845 884
all 885
all 886
all 887
imp 845 89
all 889
imp 890 89
all 891
all 892
imp 186 89
imp 894 204
all 895
all 896
= 217 112
imp 898 89
all 899
imp 900 89
= 217 17
imp 902 89
all 903
imp 904 89
= 113 51
imp 906 89
all 907
imp 908 89
imp 909 191
= 25 51
imp 911 89
all 912
imp 913 89
imp 914 191
= 6 17
* 5 780
s 917
+ 918 1
= 919 258
imp 920 89
all 921
imp 922 89
+ 263 917
= 127 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 923 929
imp 930 89
imp 251 931
imp 740 932
all 933
all 934
imp 935 834
imp 936 89
imp 937 89
imp 232 938
imp 939 89
imp 940 89
all 941
imp 942 89
imp 943 89
all 944
imp 945 89
= 7 127
imp 947 89
all 948
imp 949 89
= 128 253
imp 951 89
all 952
imp 953 89
imp 954 89
imp 950 955
imp 956 89
imp 957 89
imp 946 958
imp 959 89
imp 960 89
imp 916 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 89
all 967
imp 968 89
imp 905 969
imp 901 970
imp 971 89
imp 915 972
imp 973 89
imp 974 89
imp 910 975
imp 976 89
imp 977 969
imp 905 978
imp 901 979
all 980
all 981
all 982
= 70 5
imp 984 89
all 985
imp 986 89
imp 192 108
imp 987 988
all 989
all 990
* 5 569
s 992
+ 993 1
= 994 258
imp 995 89
all 996
imp 997 89
+ 263 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 251 1006
imp 236 1007
all 1008
all 1009
= 722 219
imp 1011 89
all 1012
imp 1013 89
+ 224 112
= 17 1015
imp 1016 89
all 1017
imp 1018 89
imp 1019 89
imp 1014 1020
imp 1021 89
imp 1022 89
imp 1010 1023
imp 1024 89
imp 1025 89
imp 232 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
imp 1031 89
all 1032
imp 1033 89
= 1 51
imp 1034 1035
all 1036
all 1037
= 722 859
imp 1039 89
all 1040
imp 1041 89
+ 864 112
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 853 1051
imp 1052 89
imp 1053 89
imp 232 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 576
imp 1063 89
all 1064
imp 1065 89
* 5 747
s 1067
+ 1068 1
= 1069 258
imp 1070 89
all 1071
imp 1072 89
+ 263 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 251 1081
imp 1066 1082
all 1083
all 1084
* 620 5
s 1086
= 722 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 112
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1085 1101
imp 1102 89
imp 1103 89
imp 232 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
* 1 112
= 5 1113
imp 1114 89
imp 1112 1115
imp 1116 89
imp 1117 89
all 1118
imp 1119 89
imp 1062 1120
all 1121
all 1122
all 1123
= 619 1087
imp 1125 89
all 1126
imp 1127 89
+ 1092 127
= 17 1129
imp 1130 89
all 1131
imp 1132 89
imp 1133 89
imp 1128 1134
imp 1135 89
imp 1136 89
imp 1085 1137
imp 1138 89
imp 1139 89
imp 232 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
imp 1112 104
imp 1148 1149
all 1150
all 1151
all 1152
all 1153
+ 747 569
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 932
all 1160
all 1161
* 252 112
s 1163
+ 1164 1
+ 569 127
s 1166
* 1167 5
s 1168
= 1165 1169
imp 1170 89
all 1171
imp 1172 89
* 1 1169
+ 1174 1163
= 17 1175
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1173 1180
imp 1181 89
imp 1182 89
imp 1162 1183
imp 1184 89
imp 1185 89
imp 232 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 946 1194
all 1195
all 1196
imp 845 1197
all 1198
all 1199
all 1200
= 169 747
imp 1202 89
all 1203
imp 1204 89
imp 1205 932
all 1206
all 1207
* 846 5
s 1209
= 619 1210
imp 1211 89
all 1212
imp 1213 89
* 1 1210
+ 1215 127
= 17 1216
imp 1217 89
all 1218
imp 1219 89
imp 1220 89
imp 1214 1221
imp 1222 89
imp 1223 89
imp 1208 1224
imp 1225 89
imp 1226 89
imp 232 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1066 932
all 1236
all 1237
imp 1238 1101
imp 1239 89
imp 1240 89
imp 232 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 987
imp 1235 1250
imp 132 1251
all 1252
all 1253
all 1254
all 1255
all 1256
imp 845 302
all 1258
all 1259
imp 302 1260
all 1261
= 289 252
imp 1263 89
all 1264
imp 1265 89
imp 1249 108
imp 1235 1267
imp 132 1268
imp 1266 1269
all 1270
all 1271
all 1272
all 1273
all 1274
imp 977 191
imp 914 1276
all 1277
all 1278
all 1279
imp 909 1276
all 1281
all 1282
all 1283
+ 252 1
= 1285 51
imp 1286 89
all 1287
imp 1288 89
= 17 0
imp 1289 1290
= 128 51
imp 1292 89
all 1293
imp 1294 89
imp 1295 1290
= 217 252
imp 1297 89
all 1298
imp 1299 89
= 217 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 258
imp 1310 89
all 1311
imp 1312 89
+ 263 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 251 1321
imp 740 1322
all 1323
all 1324
imp 1325 834
imp 1326 89
imp 1327 89
imp 232 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 569
imp 1337 89
all 1338
imp 1339 89
+ 569 1
= 1341 815
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
imp 1340 1346
imp 1347 89
imp 1348 89
imp 1336 1349
imp 1350 89
imp 1351 89
imp 1305 1352
imp 1353 89
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1304 1360
imp 1300 1361
imp 1362 89
imp 1296 1363
imp 1364 89
imp 1365 89
imp 1291 1366
imp 1367 89
imp 946 950
imp 797 1369
imp 1368 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 692 117
imp 946 1377
imp 1368 1378
all 1379
all 1380
all 1381
all 1382
all 1383
imp 946 692
imp 117 1385
imp 1368 1386
imp 1300 1387
all 1388
all 1389
all 1390
all 1391
all 1392
imp 1238 1137
imp 1394 89
imp 1395 89
imp 232 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1112 108
imp 1404 1405
all 1406
all 1407
all 1408
imp 108 1409
all 1410
all 1411
= 128 252
imp 1413 89
all 1414
imp 1415 89
= 5 0
imp 1289 1417
imp 909 1417
= 6 112
= 7 252
imp 1421 89
all 1422
imp 1423 89
= 1285 815
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
imp 1424 1429
imp 1430 89
imp 1431 89
imp 1336 1432
imp 1433 89
imp 1434 89
imp 1420 1435
imp 1436 89
imp 1437 89
all 1438
imp 1439 89
imp 1440 89
all 1441
imp 1442 89
imp 901 1443
imp 1300 1444
imp 1445 89
imp 1419 1446
imp 1447 89
imp 1448 89
imp 1418 1449
imp 1450 89
imp 1295 191
v n10
* 5 1453
s 1454
+ 1455 1
= 1456 258
imp 1457 89
all 1458
imp 1459 89
+ 263 1454
= 127 1461
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
imp 1460 1466
imp 1467 89
imp 251 1468
imp 740 1469
all 1470
all 1471
imp 1472 834
imp 1473 89
imp 1474 89
imp 232 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
= 1285 992
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 1424 1488
imp 1489 89
imp 1490 89
imp 1483 1491
imp 1492 89
imp 1493 89
imp 916 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 901 1502
imp 1304 1503
imp 1504 89
imp 910 1505
imp 1506 89
imp 1507 89
imp 1452 1508
imp 1509 89
imp 1510 108
imp 1451 1511
imp 1416 1512
imp 1304 1513
all 1514
all 1515
all 1516
all 1517
all 1518
= 1285 569
imp 1520 89
all 1521
imp 1522 89
= 1341 51
imp 1524 89
all 1525
imp 1526 89
imp 1527 1290
= 217 569
imp 1529 89
all 1530
imp 1531 89
v n12
* 5 1533
s 1534
+ 1535 1
= 1536 258
imp 1537 89
all 1538
imp 1539 89
+ 263 1534
= 127 1541
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
imp 1540 1546
imp 1547 89
imp 251 1548
imp 740 1549
all 1550
all 1551
imp 1552 834
imp 1553 89
imp 1554 89
imp 232 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
= 1341 1067
imp 1564 89
all 1565
imp 1566 89
imp 1567 89
imp 1340 1568
imp 1569 89
imp 1570 89
imp 1563 1571
imp 1572 89
imp 1573 89
imp 1305 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1304 1582
imp 1532 1583
imp 1584 89
imp 1296 1585
imp 1586 89
imp 1587 89
imp 1528 1588
imp 1589 89
imp 1289 191
imp 916 1352
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
imp 1596 89
all 1597
imp 1598 89
imp 1304 1599
imp 1300 1600
imp 1601 89
imp 1452 1602
imp 1603 89
imp 1604 89
imp 1591 1605
imp 1606 89
imp 1607 121
imp 1590 1608
imp 1523 1609
imp 1300 1610
= 1341 576
imp 1612 89
all 1613
imp 1614 89
+ 576 1
= 1616 51
imp 1617 89
all 1618
imp 1619 89
imp 1620 1417
= 217 576
imp 1622 89
all 1623
imp 1624 89
v n13
* 5 1626
s 1627
+ 1628 1
= 1629 258
imp 1630 89
all 1631
imp 1632 89
+ 263 1627
= 127 1634
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
imp 1633 1639
imp 1640 89
imp 251 1641
imp 740 1642
all 1643
all 1644
imp 1645 834
imp 1646 89
imp 1647 89
imp 232 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
= 7 576
imp 1657 89
all 1658
imp 1659 89
= 1616 917
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1660 1665
imp 1666 89
imp 1667 89
imp 1656 1668
imp 1669 89
imp 1670 89
imp 1420 1671
imp 1672 89
imp 1673 89
all 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1300 1679
imp 1625 1680
imp 1681 89
imp 1418 1682
imp 1683 89
imp 1684 89
imp 1621 1685
imp 1686 89
imp 1527 191
= 1616 1067
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1660 1693
imp 1694 89
imp 1695 89
imp 1563 1696
imp 1697 89
imp 1698 89
imp 916 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1300 1707
imp 1532 1708
imp 1709 89
imp 1591 1710
imp 1711 89
imp 1712 89
imp 1688 1713
imp 1714 89
imp 1715 108
imp 1687 1716
imp 1615 1717
imp 1532 1718
all 1719
= 1616 747
imp 1721 89
all 1722
imp 1723 89
+ 747 1
= 1725 51
imp 1726 89
all 1727
imp 1728 89
imp 1729 1417
= 217 747
imp 1731 89
all 1732
imp 1733 89
v n14
* 5 1735
s 1736
+ 1737 1
= 1738 258
imp 1739 89
all 1740
imp 1741 89
+ 263 1736
= 127 1743
imp 1744 89
all 1745
imp 1746 89
imp 1747 89
imp 1742 1748
imp 1749 89
imp 251 1750
imp 740 1751
all 1752
all 1753
imp 1754 834
imp 1755 89
imp 1756 89
imp 232 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
= 1285 1454
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 1424 1770
imp 1771 89
imp 1772 89
imp 1765 1773
imp 1774 89
imp 1775 89
imp 1420 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 89
all 1782
imp 1783 89
imp 901 1784
imp 1734 1785
imp 1786 89
imp 1419 1787
imp 1788 89
imp 1789 89
imp 1730 1790
imp 1791 89
imp 1620 191
= 1285 917
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
imp 1424 1798
imp 1799 89
imp 1800 89
imp 1656 1801
imp 1802 89
imp 1803 89
imp 916 1804
imp 1805 89
imp 1806 89
all 1807
imp 1808 89
imp 1809 89
all 1810
imp 1811 89
imp 901 1812
imp 1625 1813
imp 1814 89
imp 910 1815
imp 1816 89
imp 1817 89
imp 1793 1818
imp 1819 89
imp 1820 108
imp 1792 1821
imp 1724 1822
imp 1625 1823
all 1824
all 1825
= 128 780
imp 1827 89
all 1828
imp 1829 89
+ 780 1
= 1831 51
imp 1832 89
all 1833
imp 1834 89
imp 1835 1417
= 217 780
imp 1837 89
all 1838
imp 1839 89
v n15
* 5 1841
s 1842
+ 1843 1
= 1844 258
imp 1845 89
all 1846
imp 1847 89
+ 263 1842
= 127 1849
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 251 1856
imp 740 1857
all 1858
all 1859
imp 1860 834
imp 1861 89
imp 1862 89
imp 232 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
= 1285 1307
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1424 1876
imp 1877 89
imp 1878 89
imp 1871 1879
imp 1880 89
imp 1881 89
imp 1420 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 901 1890
imp 1840 1891
imp 1892 89
imp 1419 1893
imp 1894 89
imp 1895 89
imp 1836 1896
imp 1897 89
imp 1898 1511
imp 1830 1899
imp 1304 1900
all 1901
all 1902
all 1903
hyp
spec 1518 127 1905
spec 1904 112 1906
spec 1826 17 1907
spec 1720 5 1908
spec 1611 1 1909
mp 1304 1910 1905
mp 1416 1911 1905
mp 1451 1912 1905
mp 1510 1913 1905
intro 1914
intro 1915
gen 1916
gen 1917
intro 1918
intro 1919
gen 1920
gen 1921
gen 1922
intro 1923
imp 1483 89
all 1925
imp 1336 89
all 1927
imp 1928 89
spec 892 127 1905
spec 1929 1 1930
imp 1066 1469
all 1932
all 1933
imp 1934 1101
imp 1935 89
imp 1936 89
imp 232 1937
imp 1938 89
imp 1939 89
all 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
spec 1929 5 1930
= 1285 17
imp 1949 89
all 1950
imp 1951 89
imp 1066 1322
all 1953
all 1954
imp 1955 1137
imp 1956 89
imp 1957 89
imp 232 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
= 112 0
imp 1620 1967
imp 1289 1967
= 6 252
imp 1970 1671
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 89
all 1976
imp 1977 89
imp 1300 1978
imp 1625 1979
imp 1980 89
imp 1969 1981
imp 1982 89
imp 1983 89
imp 1968 1984
imp 1985 89
= 127 0
imp 1729 1987
imp 1527 1987
= 6 569
= 7 747
imp 1991 89
all 1992
imp 1993 89
= 1725 1454
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1994 1999
imp 2000 89
imp 2001 89
imp 1765 2002
imp 2003 89
imp 2004 89
imp 1990 2005
imp 2006 89
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 1532 2013
imp 1734 2014
imp 2015 89
imp 1989 2016
imp 2017 89
imp 2018 89
imp 1988 2019
imp 2020 89
imp 1205 1549
all 2022
all 2023
= 722 1210
imp 2025 89
all 2026
imp 2027 89
+ 1215 112
= 17 2029
imp 2030 89
all 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 2024 2037
imp 2038 89
imp 2039 89
imp 232 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
= 1341 5
imp 2049 89
all 2050
imp 2051 89
= 1285 127
imp 2053 89
all 2054
imp 2055 89
imp 2052 2056
imp 2048 2057
imp 2021 2058
= 252 0
imp 1835 2060
imp 1620 2060
= 6 576
= 7 780
imp 2064 89
all 2065
imp 2066 89
= 1831 1307
imp 2068 89
all 2069
imp 2070 89
imp 2071 89
imp 2067 2072
imp 2073 89
imp 2074 89
imp 1871 2075
imp 2076 89
imp 2077 89
imp 2063 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 1625 2086
imp 1840 2087
imp 2088 89
imp 2062 2089
imp 2090 89
imp 2091 89
imp 2061 2092
imp 2093 89
= 1616 5
imp 2095 89
all 2096
imp 2097 89
= 1341 17
imp 2099 89
all 2100
imp 2101 89
imp 2098 2102
imp 1656 2103
imp 2094 2104
all 2105
+ 1453 1
= 2107 51
imp 2108 89
all 2109
imp 2110 89
imp 2111 1290
imp 1729 1290
= 217 1453
imp 2114 89
all 2115
imp 2116 89
v n16
* 5 2118
s 2119
+ 2120 1
= 2121 258
imp 2122 89
all 2123
imp 2124 89
+ 263 2119
= 127 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 251 2133
imp 740 2134
all 2135
all 2136
imp 2137 834
imp 2138 89
imp 2139 89
imp 232 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
= 7 1453
imp 2149 89
all 2150
imp 2151 89
= 2107 1534
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
imp 2152 2157
imp 2158 89
imp 2159 89
imp 2148 2160
imp 2161 89
imp 2162 89
imp 1305 2163
imp 2164 89
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 1734 2171
imp 2117 2172
imp 2173 89
imp 2113 2174
imp 2175 89
imp 2176 89
imp 2112 2177
imp 2178 89
= 1725 5
imp 2180 89
all 2181
imp 2182 89
imp 2183 117
imp 1765 2184
imp 2179 2185
all 2186
all 2187
+ 1306 1
= 2189 51
imp 2190 89
all 2191
imp 2192 89
imp 2193 1290
= 217 1306
imp 2195 89
all 2196
imp 2197 89
v n17
* 5 2199
s 2200
+ 2201 1
= 2202 258
imp 2203 89
all 2204
imp 2205 89
+ 263 2200
= 127 2207
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
imp 2206 2212
imp 2213 89
imp 251 2214
imp 740 2215
all 2216
all 2217
imp 2218 834
imp 2219 89
imp 2220 89
imp 232 2221
imp 2222 89
imp 2223 89
all 2224
imp 2225 89
imp 2226 89
all 2227
imp 2228 89
= 1341 1627
imp 2230 89
all 2231
imp 2232 89
imp 2233 89
imp 1340 2234
imp 2235 89
imp 2236 89
imp 2229 2237
imp 2238 89
imp 2239 89
imp 1305 2240
imp 2241 89
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 1304 2248
imp 2198 2249
imp 2250 89
imp 1296 2251
imp 2252 89
imp 2253 89
imp 2194 2254
imp 2255 89
imp 1871 1377
imp 2256 2257
all 2258
all 2259
all 2260
spec 1383 569 1905
spec 2261 127 2262
spec 2188 112 2263
spec 2106 17 2264
spec 2059 5 2265
mp 1986 2266 1905
mp 1966 2267 1905
= 1285 5
imp 2269 89
all 2270
imp 2271 89
imp 108 2052
imp 2102 2273
= 1616 17
imp 2275 89
all 2276
imp 2277 89
imp 108 2098
imp 2278 2279
all 2280
spec 125 127 1905
spec 2281 1 2282
spec 2274 5 2283
= 113 112
imp 2285 89
all 2286
imp 2287 89
imp 1305 1699
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 1300 2296
imp 1532 2297
imp 2298 89
imp 1291 2299
imp 2300 89
imp 2301 89
imp 1528 2302
imp 2303 89
imp 1527 1967
= 1725 917
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
imp 1994 2310
imp 2311 89
imp 2312 89
imp 1656 2313
imp 2314 89
imp 2315 89
imp 1970 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 1532 2324
imp 1625 2325
imp 2326 89
imp 2305 2327
imp 2328 89
imp 2329 89
imp 1968 2330
imp 2331 89
= 128 127
imp 2333 89
all 2334
imp 2335 89
imp 1205 1322
all 2337
all 2338
imp 2339 2037
imp 2340 89
imp 2341 89
imp 232 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2350 2052
imp 2336 2351
imp 2332 2352
imp 1625 2353
imp 1620 1987
= 1831 1454
imp 2356 89
all 2357
imp 2358 89
imp 2359 89
imp 2067 2360
imp 2361 89
imp 2362 89
imp 1765 2363
imp 2364 89
imp 2365 89
imp 1990 2366
imp 2367 89
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
all 2372
imp 2373 89
imp 1625 2374
imp 1734 2375
imp 2376 89
imp 2355 2377
imp 2378 89
imp 2379 89
imp 1988 2380
imp 2381 89
imp 1563 2098
imp 1952 2383
imp 2382 2384
imp 1734 2385
all 2386
imp 1835 1290
= 2107 1307
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2152 2393
imp 2394 89
imp 2395 89
imp 1871 2396
imp 2397 89
imp 2398 89
imp 1305 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
imp 1734 2407
imp 1840 2408
imp 2409 89
imp 2113 2410
imp 2411 89
imp 2412 89
imp 2388 2413
imp 2414 89
imp 1656 2183
imp 117 2416
imp 2415 2417
imp 1840 2418
all 2419
all 2420
= 1341 1534
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
imp 1340 2426
imp 2427 89
imp 2428 89
imp 2148 2429
imp 2430 89
imp 2431 89
imp 1305 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 89
all 2438
imp 2439 89
imp 1304 2440
imp 2117 2441
imp 2442 89
imp 1296 2443
imp 2444 89
imp 2445 89
imp 2112 2446
imp 2447 89
imp 1765 692
imp 117 2449
imp 2448 2450
imp 2117 2451
all 2452
all 2453
all 2454
spec 1392 252 1905
spec 2455 127 2456
spec 2421 17 2457
spec 2387 17 2458
spec 2354 1 2459
mp 1532 2460 1905
mp 2304 2461 1905
spec 92 17 1905
mp 2288 2462 2463
mp 1945 2464 1905
mp 2272 2284 2465
imp 2339 1224
imp 2467 89
imp 2468 89
imp 232 2469
imp 2470 89
imp 2471 89
all 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2048 108
imp 2477 2478
= 169 780
imp 2480 89
all 2481
imp 2482 89
imp 2483 1549
all 2484
all 2485
s 576
* 2487 5
s 2488
= 619 2489
imp 2490 89
all 2491
imp 2492 89
* 1 2489
+ 2494 127
= 17 2495
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
imp 2493 2500
imp 2501 89
imp 2502 89
imp 2486 2503
imp 2504 89
imp 2505 89
imp 232 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2483 1642
all 2515
all 2516
= 722 2489
imp 2518 89
all 2519
imp 2520 89
+ 2494 112
= 17 2522
imp 2523 89
all 2524
imp 2525 89
imp 2526 89
imp 2521 2527
imp 2528 89
imp 2529 89
imp 2517 2530
imp 2531 89
imp 2532 89
imp 232 2533
imp 2534 89
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 108
imp 2514 2542
all 2543
imp 1066 1642
all 2545
all 2546
imp 2547 1137
imp 2548 89
imp 2549 89
imp 232 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 1066 1751
all 2559
all 2560
imp 2561 1101
imp 2562 89
imp 2563 89
imp 232 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 108
imp 2558 2573
all 2574
all 2575
imp 2561 1137
imp 2577 89
imp 2578 89
imp 232 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2587 1405
all 2588
all 2589
all 2590
imp 2098 2591
spec 1411 252 1905
spec 2592 569 2593
mp 1615 2594 1905
spec 2576 17 2595
spec 2544 1 2596
spec 2479 5 2597
mp 1945 2598 1905
mp 1966 2599 1905
mp 204 2466 2600
mp 1952 2268 2601
mp 132 1905 2602
intro 2603
gen 2604
mp 1947 1948 2605
intro 2606
dne 2607
mp 117 1905 2608
intro 2609
gen 2610
mp 1926 1931 2611
intro 2612
dne 2613
intro 2614
intro 2615
intro 2616
intro 2617
gen 2618
gen 2619
gen 2620
gen 2621
gen 2622
mp 1519 1924 2623
intro 2624
= 169 2487
imp 2626 89
all 2627
imp 2628 89
imp 2629 932
all 2630
all 2631
s 620
* 2633 5
s 2634
= 619 2635
imp 2636 89
all 2637
imp 2638 89
* 1 2635
+ 2640 127
= 17 2641
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
imp 2639 2646
imp 2647 89
imp 2648 89
imp 2632 2649
imp 2650 89
imp 2651 89
imp 232 2652
imp 2653 89
imp 2654 89
all 2655
imp 2656 89
imp 2657 89
all 2658
imp 2659 89
imp 2629 1082
all 2661
all 2662
= 722 2635
imp 2664 89
all 2665
imp 2666 89
+ 2640 112
= 17 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2675 89
imp 2663 2676
imp 2677 89
imp 2678 89
imp 232 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 2684 89
all 2685
imp 2686 89
imp 2687 108
imp 2660 2688
all 2689
all 2690
imp 1408 2691
all 2692
imp 236 1082
all 2694
all 2695
= 619 219
imp 2697 89
all 2698
imp 2699 89
+ 224 127
= 17 2701
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 2700 2706
imp 2707 89
imp 2708 89
imp 2696 2709
imp 2710 89
imp 2711 89
imp 232 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 236 830
all 2721
all 2722
imp 2723 1023
imp 2724 89
imp 2725 89
imp 232 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 108
imp 2720 2735
all 2736
all 2737
ind 1408
= 17 1
imp 2740 121
spec 110 5 1905
spec 2741 1 2742
= 1 5
= 1 17
imp 236 932
all 2746
all 2747
imp 2748 1023
imp 2749 89
imp 2750 89
imp 232 2751
imp 2752 89
imp 2753 89
all 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 1035
spec 1037 112 1905
spec 2760 5 2761
mp 2720 2762 1905
refl 5
law 2764
subst 2745 5 51 2763 2765
= 51 1
imp 2696 1023
imp 2768 89
imp 2769 89
imp 232 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
imp 2778 1035
spec 1037 17 1905
spec 2779 1 2780
mp 2734 2781 1905
refl 1
law 2783
subst 2744 1 51 2782 2784
refl 51
law 2786
subst 2767 51 1 2785 2787
subst 2744 51 5 2766 2788
mp 104 2743 2789
intro 2790
intro 2791
gen 2792
gen 2793
mp 2738 2739 2794
imp 1205 1469
all 2796
all 2797
imp 2798 2037
imp 2799 89
imp 2800 89
imp 232 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
* 1 252
= 17 2810
imp 2811 89
imp 2809 2812
imp 2813 89
imp 2814 89
all 2815
s 747
= 169 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 1469
all 2822
all 2823
s 846
* 2825 5
s 2826
= 722 2827
imp 2828 89
all 2829
imp 2830 89
* 1 2827
+ 2832 112
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2831 2838
imp 2839 89
imp 2840 89
imp 2824 2841
imp 2842 89
imp 2843 89
imp 232 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 2483 1322
all 2853
all 2854
imp 2855 2530
imp 2856 89
imp 2857 89
imp 232 2858
imp 2859 89
imp 2860 89
all 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
* 1 569
= 5 2867
imp 2868 89
imp 2866 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
imp 2852 2874
imp 850 1322
all 2876
all 2877
imp 2878 1051
imp 2879 89
imp 2880 89
imp 232 2881
imp 2882 89
imp 2883 89
all 2884
imp 2885 89
imp 2886 89
all 2887
imp 2888 89
imp 1066 1549
all 2890
all 2891
imp 2892 1101
imp 2893 89
imp 2894 89
imp 232 2895
imp 2896 89
imp 2897 89
all 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
* 1 576
= 5 2904
imp 2905 89
imp 2903 2906
imp 2907 89
imp 2908 89
all 2909
imp 2910 89
imp 2889 2911
all 2912
spec 1123 127 1905
spec 2913 17 2914
spec 2875 5 2915
mp 2660 2916 1905
imp 2483 1469
all 2918
all 2919
imp 2920 2530
imp 2921 89
imp 2922 89
imp 232 2923
imp 2924 89
imp 2925 89
all 2926
imp 2927 89
imp 2928 89
all 2929
imp 2930 89
imp 2931 2812
imp 2932 89
imp 2933 89
all 2934
imp 2821 932
all 2936
all 2937
= 619 2827
imp 2939 89
all 2940
imp 2941 89
+ 2832 127
= 17 2943
imp 2944 89
all 2945
imp 2946 89
imp 2947 89
imp 2942 2948
imp 2949 89
imp 2950 89
imp 2938 2951
imp 2952 89
imp 2953 89
imp 232 2954
imp 2955 89
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
all 2960
imp 2961 89
s 780
= 169 2963
imp 2964 89
all 2965
imp 2966 89
imp 2967 1469
all 2968
all 2969
s 2487
* 2971 5
s 2972
= 722 2973
imp 2974 89
all 2975
imp 2976 89
* 1 2973
+ 2978 112
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2977 2984
imp 2985 89
imp 2986 89
imp 2970 2987
imp 2988 89
imp 2989 89
imp 232 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
= 169 1453
imp 2999 89
all 3000
imp 3001 89
imp 3002 1322
all 3003
all 3004
* 2817 5
s 3006
= 722 3007
imp 3008 89
all 3009
imp 3010 89
* 1 3007
+ 3012 112
= 17 3013
imp 3014 89
all 3015
imp 3016 89
imp 3017 89
imp 3011 3018
imp 3019 89
imp 3020 89
imp 3005 3021
imp 3022 89
imp 3023 89
imp 232 3024
imp 3025 89
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
all 3030
imp 3031 89
imp 3032 2869
imp 3033 89
imp 3034 89
all 3035
imp 3036 89
imp 2998 3037
spec 2913 112 2914
spec 3038 5 3039
mp 2962 3040 1905
* 17 576
+ 3042 1
= 3043 112
imp 3044 89
all 3045
imp 3046 89
= 128 3042
imp 3048 89
all 3049
imp 3050 89
* 112 747
= 1285 3052
imp 3053 89
all 3054
imp 3055 89
+ 3052 1
= 3057 5
imp 3058 89
all 3059
imp 3060 89
imp 3061 2272
imp 3056 3062
all 2274
spec 125 112 1905
spec 3064 992 3065
spec 3063 17 3066
= 112 992
= 127 1
imp 3069 2272
spec 110 112 1905
spec 3070 992 3071
mp 3068 3072 1905
mp 3051 3067 3073
+ 992 1
= 3075 112
imp 3076 89
all 3077
imp 3078 89
= 3043 992
imp 3080 89
all 3081
imp 3082 89
= 3057 3042
imp 3084 89
all 3085
imp 3086 89
= 3043 5
imp 3088 89
all 3089
imp 3090 89
imp 3091 3061
imp 3087 3092
* 127 780
+ 3094 1
= 3095 17
imp 3096 89
all 3097
imp 3098 89
= 3095 5
imp 3100 89
all 3101
imp 3102 89
imp 108 3103
imp 3099 3104
all 3105
spec 125 992 1905
spec 3106 2810 3107
spec 3093 17 3108
= 1616 569
imp 3110 89
all 3111
imp 3112 89
= 3057 69
imp 3114 89
all 3115
imp 3116 89
imp 2183 3117
imp 117 3118
= 1285 112
imp 3120 89
all 3121
imp 3122 89
* 252 17
+ 3124 1
= 3125 148
imp 3126 89
all 3127
imp 3128 89
imp 108 3129
imp 3123 3130
all 3131
all 3132
spec 157 5 1905
spec 3133 1 3134
spec 155 569 3135
spec 3119 252 3136
imp 2855 2503
imp 3138 89
imp 3139 89
imp 232 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3002 1549
all 3149
all 3150
+ 620 1
= 3152 3007
imp 3153 89
all 3154
imp 3155 89
+ 3012 252
= 17 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 89
imp 3156 3162
imp 3163 89
imp 3164 89
imp 3151 3165
imp 3166 89
imp 3167 89
imp 232 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3032 121
imp 3176 3177
= 169 1306
imp 3179 89
all 3180
imp 3181 89
imp 3182 1642
all 3183
all 3184
* 2963 5
s 3186
= 619 3187
imp 3188 89
all 3189
imp 3190 89
* 1 3187
+ 3192 127
= 17 3193
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
imp 3191 3198
imp 3199 89
imp 3200 89
imp 3185 3201
imp 3202 89
imp 3203 89
imp 232 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
imp 3182 1549
all 3213
all 3214
= 722 3187
imp 3216 89
all 3217
imp 3218 89
+ 3192 112
= 17 3220
imp 3221 89
all 3222
imp 3223 89
imp 3224 89
imp 3219 3225
imp 3226 89
imp 3227 89
imp 3215 3228
imp 3229 89
imp 3230 89
imp 232 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
imp 3236 89
all 3237
imp 3238 89
imp 3239 108
imp 3212 3240
all 3241
spec 3242 5 1905
spec 3178 1 3243
mp 3148 3244 1905
mp 2931 3245 1905
mp 108 3137 3246
mp 3113 3247 1905
mp 3083 3109 3248
= 2810 17
= 992 1
imp 3251 3091
spec 110 2810 1905
spec 3252 17 3253
= 1 112
refl 17
law 3256
subst 3255 17 2810 1905 3257
mp 3250 3254 3258
mp 3079 3249 3259
mp 3047 3074 3260
intro 3261
mp 2811 1905 1905
intro 3263
intro 3264
mp 2932 1905 3265
intro 3266
dne 3267
mp 2811 3262 3268
intro 3269
mp 2931 1905 1905
intro 3271
intro 3272
mp 2932 1905 3273
intro 3274
dne 3275
mp 2931 3270 3276
intro 3277
mp 2933 3278 1905
mp 132 1905 3279
intro 3280
gen 3281
mp 2935 3041 3282
intro 3283
dne 3284
intro 3285
mp 2813 1905 3265
intro 3287
dne 3288
mp 2811 3286 3289
intro 3290
mp 2809 1905 1905
intro 3292
intro 3293
mp 2813 1905 3294
intro 3295
dne 3296
mp 2809 3291 3297
intro 3298
mp 2814 3299 1905
mp 117 1905 3300
intro 3301
gen 3302
mp 2816 2917 3303
intro 3304
dne 3305
intro 3306
intro 3307
gen 3308
gen 3309
intro 3310
gen 3311
mp 2693 2795 3312
intro 3313
gen 3314
gen 3315
mp 1412 2625 3316
intro 3317
imp 1295 89
imp 1715 1707
imp 1300 3320
imp 1532 3321
= 128 917
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
imp 950 3327
imp 3328 89
imp 3329 89
imp 1656 3330
imp 3331 89
imp 3332 89
imp 916 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 89
all 3339
imp 3340 89
imp 905 3341
imp 1625 3342
imp 3343 89
imp 915 3344
imp 3345 89
imp 3346 89
imp 1793 3347
imp 3348 89
imp 3349 3341
imp 905 3350
imp 1625 3351
all 3352
spec 982 127 1905
spec 3353 112 3354
spec 3322 17 3355
mp 1300 3356 1905
imp 2272 89
imp 3358 1424
spec 616 112 1905
spec 3359 51 3360
mp 3319 3361 1905
mp 1304 3357 3362
mp 1368 3363 1905
= 1341 112
imp 3365 89
all 3366
imp 3367 89
+ 815 1
= 3369 112
imp 3370 89
all 3371
imp 3372 89
* 17 747
= 1616 3374
imp 3375 89
all 3376
imp 3377 89
+ 3374 1
= 3379 5
imp 3380 89
all 3381
imp 3382 89
imp 3383 2098
imp 3378 3384
= 1725 17
imp 3386 89
all 3387
imp 3388 89
imp 108 2183
imp 3389 3390
all 3391
spec 125 252 1905
spec 3392 2867 3393
spec 3385 17 3394
mp 1345 3395 1905
= 3152 1210
imp 3397 89
all 3398
imp 3399 89
+ 1215 252
= 17 3401
imp 3402 89
all 3403
imp 3404 89
imp 3405 89
imp 3400 3406
imp 3407 89
imp 3408 89
imp 2339 3409
imp 3410 89
imp 3411 89
imp 232 3412
imp 3413 89
imp 3414 89
all 3415
imp 3416 89
imp 3417 89
all 3418
imp 3419 89
* 112 780
s 3421
+ 3422 1
= 3423 859
imp 3424 89
all 3425
imp 3426 89
+ 864 3421
= 17 3428
imp 3429 89
all 3430
imp 3431 89
imp 3432 89
imp 3427 3433
imp 3434 89
imp 3435 89
imp 2878 3436
imp 3437 89
imp 3438 89
imp 232 3439
imp 3440 89
imp 3441 89
all 3442
imp 3443 89
imp 3444 89
all 3445
imp 3446 89
= 169 127
imp 3448 89
all 3449
imp 3450 89
= 289 576
imp 3452 89
all 3453
imp 3454 89
= 289 747
imp 3456 89
all 3457
imp 3458 89
= 722 252
imp 3460 89
all 3461
imp 3462 89
imp 2629 1549
all 3464
all 3465
* 127 1453
s 3467
+ 3468 1
= 3469 2635
imp 3470 89
all 3471
imp 3472 89
+ 2640 3467
= 17 3474
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
imp 3473 3479
imp 3480 89
imp 3481 89
imp 3466 3482
imp 3483 89
imp 3484 89
imp 232 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 3490 89
all 3491
imp 3492 89
imp 2486 2530
imp 3494 89
imp 3495 89
imp 232 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 3501 89
all 3502
imp 3503 89
imp 3504 3383
imp 3493 3505
imp 3463 3506
imp 3459 3507
= 289 780
imp 3509 89
all 3510
imp 3511 89
= 619 569
imp 3513 89
all 3514
imp 3515 89
imp 2821 1642
all 3517
all 3518
imp 3519 2951
imp 3520 89
imp 3521 89
imp 232 3522
imp 3523 89
imp 3524 89
all 3525
imp 3526 89
imp 3527 89
all 3528
imp 3529 89
imp 3002 1642
all 3531
all 3532
imp 3533 3021
imp 3534 89
imp 3535 89
imp 232 3536
imp 3537 89
imp 3538 89
all 3539
imp 3540 89
imp 3541 89
all 3542
imp 3543 89
imp 3544 108
imp 3530 3545
imp 3516 3546
imp 3512 3547
all 3548
= 289 1453
imp 3550 89
all 3551
imp 3552 89
= 3152 112
imp 3554 89
all 3555
imp 3556 89
imp 2967 1751
all 3558
all 3559
= 619 2973
imp 3561 89
all 3562
imp 3563 89
+ 2978 127
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3564 3570
imp 3571 89
imp 3572 89
imp 3560 3573
imp 3574 89
imp 3575 89
imp 232 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 2573
imp 3557 3585
imp 3553 3586
all 3587
all 3588
= 289 1306
imp 3590 89
all 3591
imp 3592 89
imp 1205 1857
all 3594
all 3595
imp 3596 1224
imp 3597 89
imp 3598 89
imp 232 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 3604 89
all 3605
imp 3606 89
imp 1066 1857
all 3608
all 3609
imp 3610 1101
imp 3611 89
imp 3612 89
imp 232 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 108
imp 3607 3622
imp 132 3623
imp 3593 3624
all 3625
all 3626
all 3627
spec 1274 569 1905
spec 3628 6 3629
spec 3589 112 3630
spec 3549 2867 3631
spec 3508 17 3632
= 289 216
imp 3634 89
all 3635
imp 3636 89
= 217 5
imp 3638 89
all 3639
imp 3640 89
imp 3641 302
imp 3637 3642
imp 108 302
imp 298 3644
all 3645
spec 125 51 1905
spec 3646 216 3647
spec 3643 569 3648
spec 102 51 1905
mp 3637 3649 3650
mp 1625 3651 1905
mp 3455 3633 3652
= 8 252
imp 3654 89
all 3655
imp 3656 89
= 1 168
refl 6
law 3659
subst 3658 6 127 1905 3660
subst 3657 127 6 3661 1905
mp 3451 3653 3662
* 112 1453
s 3664
+ 3665 1
= 3666 2635
imp 3667 89
all 3668
imp 3669 89
+ 2640 3664
= 17 3671
imp 3672 89
all 3673
imp 3674 89
imp 3675 89
imp 3670 3676
imp 3677 89
imp 3678 89
imp 3466 3679
imp 3680 89
imp 3681 89
imp 232 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 2903 3690
imp 850 1642
all 3692
all 3693
* 112 1306
s 3695
+ 3696 1
= 3697 859
imp 3698 89
all 3699
imp 3700 89
+ 864 3695
= 17 3702
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
imp 3701 3707
imp 3708 89
imp 3709 89
imp 3694 3710
imp 3711 89
imp 3712 89
imp 232 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
imp 3718 89
all 3719
imp 3720 89
imp 1656 3721
all 3722
spec 887 569 1905
spec 3723 5 3724
spec 3691 1 3725
mp 1336 3726 1905
mp 3447 3663 3727
mp 3420 3728 1905
mp 3373 3396 3729
intro 3730
mp 1345 1905 1905
intro 3732
intro 3733
mp 1347 1905 3734
intro 3735
dne 3736
mp 1345 3731 3737
intro 3738
mp 1340 1905 1905
intro 3740
intro 3741
mp 1347 1905 3742
intro 3743
dne 3744
mp 1340 3739 3745
intro 3746
mp 1348 1905 1905
intro 3748
intro 3749
mp 1350 1905 3750
intro 3751
dne 3752
mp 1348 3747 3753
intro 3754
mp 1336 1905 1905
intro 3756
intro 3757
mp 1350 1905 3758
intro 3759
dne 3760
mp 1336 3755 3761
intro 3762
mp 1351 1905 1905
intro 3764
intro 3765
mp 1353 1905 3766
intro 3767
dne 3768
mp 1351 3763 3769
intro 3770
mp 1305 1905 1905
intro 3772
intro 3773
mp 1353 1905 3774
intro 3775
dne 3776
mp 1305 3771 3777
intro 3778
mp 1354 3779 1905
mp 3368 1905 3780
intro 3781
gen 3782
mp 1356 1905 3783
intro 3784
dne 3785
mp 1952 1905 3786
intro 3787
gen 3788
mp 1359 3364 3789
intro 3790
dne 3791
mp 692 1905 3792
intro 3793
imp 302 2272
imp 1289 3795
spec 3064 51 3065
spec 3796 1 3797
mp 1295 3798 1905
imp 1945 302
imp 1336 302
all 3801
spec 1261 127 1905
spec 3643 127 3648
mp 3637 3804 3650
mp 1300 3805 1905
mp 1266 3803 3806
spec 3802 5 3807
spec 3800 1 3808
mp 946 3809 1905
mp 302 3799 3810
mp 692 1905 3811
intro 3812
mp 3319 3794 3813
intro 3814
dne 3815
intro 3816
intro 3817
intro 3818
intro 3819
gen 3820
gen 3821
gen 3822
gen 3823
gen 3824
mp 1393 3318 3825
intro 3826
imp 797 89
= 722 5
imp 3829 89
all 3830
imp 3831 89
imp 3832 89
imp 3833 337
spec 896 5 1905
spec 3834 17 3835
spec 181 1 1905
imp 2272 186
imp 568 3838
= 722 17
imp 3840 89
all 3841
imp 3842 89
imp 108 3832
imp 3843 3844
all 3845
spec 125 193 1905
spec 3846 112 3847
spec 3839 1 3848
imp 1970 1699
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 3854 89
all 3855
imp 3856 89
imp 1300 3857
imp 1532 3858
imp 3859 89
imp 1969 3860
imp 3861 89
imp 3862 89
imp 2305 3863
imp 3864 89
= 722 127
imp 3866 89
all 3867
imp 3868 89
imp 1945 1424
imp 3869 3870
imp 3865 3871
imp 1990 2316
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 1532 3880
imp 1625 3881
imp 3882 89
imp 1989 3883
imp 3884 89
imp 3885 89
imp 2355 3886
imp 3887 89
imp 1336 1340
imp 568 3889
imp 3888 3890
all 3891
imp 1620 1290
imp 1305 2366
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 1625 3901
imp 1734 3902
imp 3903 89
imp 3893 3904
imp 3905 89
imp 3906 89
imp 2113 3907
imp 3908 89
imp 1563 1660
imp 797 3910
imp 3909 3911
all 3912
all 3913
= 1341 1307
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
imp 1340 3919
imp 3920 89
imp 3921 89
imp 1871 3922
imp 3923 89
imp 3924 89
imp 1305 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3930 89
all 3931
imp 3932 89
imp 1304 3933
imp 1840 3934
imp 3935 89
imp 1296 3936
imp 3937 89
imp 3938 89
imp 2388 3939
imp 3940 89
imp 1656 950
imp 797 3942
imp 3941 3943
all 3944
all 3945
all 3946
spec 1375 127 1905
spec 3947 112 3948
spec 3914 17 3949
spec 3892 5 3950
spec 3872 1 3951
mp 1368 3952 1905
mp 797 3953 1905
mp 946 3954 1905
mp 950 3849 3955
mp 692 3956 1905
mp 180 3837 3957
intro 3958
mp 3828 3836 3959
intro 3960
intro 3961
intro 3962
gen 3963
gen 3964
gen 3965
gen 3966
gen 3967
mp 1384 3827 3968
intro 3969
imp 1289 89
= 722 569
imp 3972 89
all 3973
imp 3974 89
= 722 6
imp 3976 89
all 3977
imp 3978 89
= 619 168
imp 3980 89
all 3981
imp 3982 89
= 619 5
imp 3984 89
all 3985
imp 3986 89
imp 186 3987
imp 3983 3988
= 3152 17
imp 3990 89
all 3991
imp 3992 89
= 3152 5
imp 3994 89
all 3995
imp 3996 89
imp 108 3997
imp 3993 3998
all 3999
spec 125 168 1905
spec 4000 193 4001
spec 3989 252 4002
= 619 6
imp 4004 89
all 4005
imp 4006 89
imp 692 4007
spec 175 17 1905
spec 4008 1 4009
= 128 17
imp 4011 89
all 4012
imp 4013 89
+ 846 1
= 4015 2489
imp 4016 89
all 4017
imp 4018 89
+ 2494 569
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
imp 4027 89
imp 2486 4028
imp 4029 89
imp 4030 89
imp 232 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 2903 692
imp 4039 4040
imp 3123 4041
imp 3459 4042
= 1341 127
imp 4044 89
all 4045
imp 4046 89
= 619 3007
imp 4048 89
all 4049
imp 4050 89
+ 3012 127
= 17 4052
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
imp 4051 4057
imp 4058 89
imp 4059 89
imp 3533 4060
imp 4061 89
imp 4062 89
imp 232 4063
imp 4064 89
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 1205 1642
all 4072
all 4073
imp 4074 2037
imp 4075 89
imp 4076 89
imp 232 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 4082 89
all 4083
imp 4084 89
imp 4085 108
imp 4071 4086
imp 4047 4087
imp 3512 4088
all 4089
= 1616 112
imp 4091 89
all 4092
imp 4093 89
imp 3182 1751
all 4095
all 4096
imp 4097 3201
imp 4098 89
imp 4099 89
imp 232 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 2573
imp 4094 4109
imp 3553 4110
all 4111
all 4112
spec 3628 112 3629
spec 4113 5 4114
spec 4090 17 4115
spec 4043 1 4116
mp 3455 4117 3652
= 3152 6
imp 4119 89
all 4120
imp 4121 89
imp 4122 2272
spec 325 112 1905
spec 4123 5 4124
subst 3997 127 6 3661 1905
mp 3983 4125 4126
mp 4014 4118 4127
mp 3420 4128 1905
mp 1336 4129 1905
mp 121 4010 4130
mp 3979 4003 4131
mp 1340 4132 1905
intro 4133
mp 1345 4134 3737
intro 4135
mp 1340 4136 3745
intro 4137
mp 1348 4138 3753
intro 4139
mp 1336 4140 3761
intro 4141
mp 1351 4142 3769
intro 4143
mp 1305 4144 3777
intro 4145
mp 1354 4146 1905
mp 3975 1905 4147
intro 4148
gen 4149
mp 1356 1905 4150
intro 4151
dne 4152
mp 568 1905 4153
intro 4154
gen 4155
mp 1359 3364 4156
intro 4157
dne 4158
intro 4159
imp 2052 89
imp 4161 1340
spec 616 127 1905
spec 4162 51 4163
mp 3971 4164 1905
mp 1300 4160 4165
mp 950 1905 4166
intro 4167
= 169 17
imp 4169 89
all 4170
imp 4171 89
spec 181 5 1905
imp 692 3832
imp 3869 4174
= 619 17
imp 4176 89
all 4177
imp 4178 89
imp 108 3987
imp 4179 4180
all 4181
spec 125 6 1905
spec 4182 17 4183
spec 4175 5 4184
mp 797 4185 1905
imp 1715 191
imp 1289 4187
imp 3349 191
imp 914 4189
all 4190
spec 1279 127 1905
spec 4191 112 4192
spec 4188 17 4193
mp 1295 4194 1905
mp 1368 4195 1905
subst 3255 17 0 4196 3257
spec 97 5 1905
subst 337 0 17 4197 4198
mp 117 4186 4199
mp 4172 4173 4200
intro 4201
dne 4202
mp 950 1905 4203
intro 4204
mp 3319 4168 4205
intro 4206
dne 4207
mp 950 1905 4208
intro 4209
imp 1527 4187
imp 1620 4189
all 4212
spec 1283 127 1905
spec 4213 112 4214
spec 4211 17 4215
mp 1289 4216 1905
mp 1368 4217 1905
subst 3255 17 0 4218 3257
subst 337 0 17 4219 4198
mp 117 4186 4220
mp 4172 4173 4221
intro 4222
dne 4223
mp 950 1905 4224
intro 4225
mp 3971 4210 4226
intro 4227
dne 4228
intro 4229
intro 4230
intro 4231
gen 4232
gen 4233
gen 4234
gen 4235
gen 4236
mp 1376 3970 4237
intro 4238
mp 910 1905 1905
intro 4240
intro 4241
mp 976 1905 4242
intro 4243
dne 4244
mp 909 4245 1905
intro 4246
intro 4247
gen 4248
gen 4249
gen 4250
mp 1284 4239 4251
intro 4252
mp 974 1905 1905
intro 4254
intro 4255
mp 976 1905 4256
intro 4257
dne 4258
mp 915 1905 1905
intro 4260
intro 4261
mp 973 4259 4262
intro 4263
dne 4264
mp 914 4265 1905
intro 4266
intro 4267
gen 4268
gen 4269
gen 4270
mp 1280 4253 4271
intro 4272
= 311 5
imp 4274 89
all 4275
imp 4276 89
imp 192 121
imp 4277 4278
spec 990 5 1905
spec 4279 1 4280
= 3152 2489
imp 4282 89
all 4283
imp 4284 89
+ 2494 252
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4285 4291
imp 4292 89
imp 4293 89
imp 2920 4294
imp 4295 89
imp 4296 89
imp 232 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
imp 2809 4277
imp 4305 4306
imp 2056 4307
= 1341 252
imp 4309 89
all 4310
imp 4311 89
imp 3005 4060
imp 4313 89
imp 4314 89
imp 232 4315
imp 4316 89
imp 4317 89
all 4318
imp 4319 89
imp 4320 89
all 4321
imp 4322 89
imp 2866 987
imp 4323 4324
imp 4312 4325
all 4326
imp 3215 3201
imp 4328 89
imp 4329 89
imp 232 4330
imp 4331 89
imp 4332 89
all 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 2903 987
imp 4338 4339
imp 4094 4340
all 4341
all 4342
imp 4074 1224
imp 4344 89
imp 4345 89
imp 232 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 2547 1101
imp 4355 89
imp 4356 89
imp 232 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4365 987
imp 4354 4366
imp 132 4367
all 4368
all 4369
all 4370
spec 1256 127 1905
spec 4371 112 4372
spec 4343 17 4373
spec 4327 5 4374
spec 4308 1 4375
mp 132 4376 1905
mp 1235 4377 1905
mp 1249 4378 1905
mp 987 4281 4379
= 0 1
imp 4381 89
imp 302 4382
spec 189 0 1905
spec 4383 1 4384
imp 2809 302
mp 1266 3803 1905
spec 3802 17 4387
spec 4386 1 4388
mp 1249 4389 1905
mp 302 4385 4390
subst 2744 1 0 1905 2784
mp 4381 4391 4392
intro 4393
mp 192 4380 4394
intro 4395
intro 4396
intro 4397
intro 4398
gen 4399
gen 4400
gen 4401
gen 4402
gen 4403
mp 1275 4273 4404
intro 4405
imp 1062 302
all 4407
imp 1259 4408
all 4409
imp 1034 302
all 4411
ind 1259
imp 2734 1035
spec 1037 5 1905
spec 4414 1 4415
mp 1034 4416 1905
subst 2744 1 51 4417 2784
spec 92 51 1905
subst 302 51 1 4418 4419
intro 4420
gen 4421
mp 4412 4413 4422
imp 1208 2037
imp 4424 89
imp 4425 89
imp 232 4426
imp 4427 89
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
all 4432
imp 4433 89
* 1 127
= 5 4435
imp 4436 89
imp 4434 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 2687 4442
imp 850 932
all 4444
all 4445
imp 4446 1051
imp 4447 89
imp 4448 89
imp 232 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
= 5 2810
imp 4458 89
imp 1945 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
imp 4457 4464
all 4465
spec 1123 17 1905
spec 4466 5 4467
spec 4443 1 4468
mp 1062 4469 1905
mp 1114 1905 1905
intro 4471
intro 4472
mp 1116 1905 4473
intro 4474
dne 4475
subst 2745 5 1113 4476 2765
spec 309 1 1905
spec 308 112 4478
imp 4434 302
spec 4480 1 1905
mp 1112 1905 1905
intro 4482
intro 4483
mp 1116 1905 4484
intro 4485
dne 4486
mp 1112 4481 4487
mp 302 4479 4488
mp 417 4489 1905
subst 302 1113 5 4477 4490
mp 298 1905 4491
intro 4492
gen 4493
mp 1119 4470 4494
intro 4495
dne 4496
intro 4497
gen 4498
intro 4499
gen 4500
mp 4410 4423 4501
intro 4502
gen 4503
mp 1262 4406 4504
intro 4505
imp 1563 89
all 4507
imp 4508 89
spec 892 252 1905
spec 4509 1 4510
* 127 1
= 4512 112
imp 4513 89
all 4514
imp 4515 89
* 252 1
= 4517 5
imp 4518 89
all 4519
imp 4520 89
imp 2855 4294
imp 4522 89
imp 4523 89
imp 232 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
imp 4529 89
all 4530
imp 4531 89
* 569 112
s 4533
+ 4534 1
= 4535 2489
imp 4536 89
all 4537
imp 4538 89
+ 2494 4533
= 17 4540
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
imp 4539 4545
imp 4546 89
imp 4547 89
imp 2855 4548
imp 4549 89
imp 4550 89
imp 232 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
* 576 127
s 4560
+ 4561 1
= 4562 3007
imp 4563 89
all 4564
imp 4565 89
+ 3012 4560
= 17 4567
imp 4568 89
all 4569
imp 4570 89
imp 4571 89
imp 4566 4572
imp 4573 89
imp 4574 89
imp 3151 4575
imp 4576 89
imp 4577 89
imp 232 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
all 4584
imp 4585 89
imp 3151 3021
imp 4587 89
imp 4588 89
imp 232 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
* 127 5
= 4598 1
imp 4597 4599
imp 4586 4600
imp 3185 3228
imp 4602 89
imp 4603 89
imp 232 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 104
imp 3212 4613
all 4614
imp 2572 104
imp 2587 4616
all 4617
all 4618
spec 1153 569 1905
spec 4619 127 4620
spec 4615 311 4621
spec 4601 17 4622
imp 568 1549
all 4624
all 4625
* 356 5
s 4627
= 4562 4628
imp 4629 89
all 4630
imp 4631 89
* 1 4628
+ 4633 4560
= 17 4634
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
imp 4632 4639
imp 4640 89
imp 4641 89
imp 4626 4642
imp 4643 89
imp 4644 89
imp 232 4645
imp 4646 89
imp 4647 89
all 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
+ 1306 576
= 169 4654
imp 4655 89
all 4656
imp 4657 89
imp 4658 1549
all 4659
all 4660
* 576 112
s 4662
+ 4663 1
+ 780 252
s 4665
* 4666 5
s 4667
= 4664 4668
imp 4669 89
all 4670
imp 4671 89
* 1 4668
+ 4673 4662
= 17 4674
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
imp 4672 4679
imp 4680 89
imp 4681 89
imp 4661 4682
imp 4683 89
imp 4684 89
imp 232 4685
imp 4686 89
imp 4687 89
all 4688
imp 4689 89
imp 4690 89
all 4691
imp 4692 89
imp 2903 4693
+ 1533 569
= 169 4695
imp 4696 89
all 4697
imp 4698 89
imp 4699 1642
all 4700
all 4701
* 747 112
s 4703
+ 4704 1
+ 1453 127
s 4706
* 4707 5
s 4708
= 4705 4709
imp 4710 89
all 4711
imp 4712 89
* 1 4709
+ 4714 4703
= 17 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 89
imp 4713 4720
imp 4721 89
imp 4722 89
imp 4702 4723
imp 4724 89
imp 4725 89
imp 232 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
imp 1656 4734
all 4735
= 4015 3007
imp 4737 89
all 4738
imp 4739 89
+ 3012 569
= 17 4741
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
imp 4740 4746
imp 4747 89
imp 4748 89
imp 3005 4749
imp 4750 89
imp 4751 89
imp 232 4752
imp 4753 89
imp 4754 89
all 4755
imp 4756 89
imp 4757 89
all 4758
imp 4759 89
+ 1626 569
= 169 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 1751
all 4766
all 4767
+ 1306 127
s 4769
* 4770 5
s 4771
= 1165 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 1163
= 17 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
imp 4785 89
imp 4768 4786
imp 4787 89
imp 4788 89
imp 232 4789
imp 4790 89
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
all 4795
imp 4796 89
imp 1765 4797
all 4798
all 4799
imp 3239 4800
imp 1159 1857
all 4802
all 4803
imp 4804 1183
imp 4805 89
imp 4806 89
imp 232 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 1871 4815
all 4816
all 4817
imp 1656 4818
all 4819
spec 1200 569 1905
spec 4820 252 4821
spec 4801 112 4822
mp 4760 4823 1905
spec 4736 5 4824
spec 4694 1 4825
mp 1336 4826 1905
subst 4653 532 127 1905 4827
mp 4559 4623 4828
mp 4532 4829 1905
= 311 311
= 4512 4598
imp 4832 89
spec 4833 1 1905
refl 311
law 4835
mp 4831 4834 4836
intro 4837
subst 4521 311 17 4830 4838
mp 4516 1905 4839
intro 4840
gen 4841
mp 1928 4511 4842
intro 4843
dne 4844
mp 315 1905 4845
intro 4846
gen 4847
mp 131 1905 4848
intro 4849
dne 4850
intro 4851
intro 4852
intro 4853
gen 4854
gen 4855
gen 4856
gen 4857
gen 4858
mp 1257 4506 4859
intro 4860
+ 747 846
= 169 4862
imp 4863 89
all 4864
imp 4865 89
imp 4866 932
all 4867
all 4868
+ 569 618
s 4870
* 4871 5
s 4872
= 1165 4873
imp 4874 89
all 4875
imp 4876 89
* 1 4873
+ 4878 1163
= 17 4879
imp 4880 89
all 4881
imp 4882 89
imp 4883 89
imp 4877 4884
imp 4885 89
imp 4886 89
imp 4869 4887
imp 4888 89
imp 4889 89
imp 232 4890
imp 4891 89
imp 4892 89
all 4893
imp 4894 89
imp 4895 89
all 4896
imp 4897 89
imp 4457 4898
all 4899
imp 1196 4900
all 4901
+ 576 0
= 169 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 1082
all 4908
all 4909
* 127 112
s 4911
+ 4912 1
+ 252 0
s 4914
* 4915 5
s 4916
= 4913 4917
imp 4918 89
all 4919
imp 4920 89
* 1 4917
+ 4922 4911
= 17 4923
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
imp 4921 4928
imp 4929 89
imp 4930 89
imp 4910 4931
imp 4932 89
imp 4933 89
imp 232 4934
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 2778 4942
all 4943
ind 1196
+ 747 0
= 169 4946
imp 4947 89
all 4948
imp 4949 89
imp 4950 932
all 4951
all 4952
+ 569 0
s 4954
* 4955 5
s 4956
= 722 4957
imp 4958 89
all 4959
imp 4960 89
* 1 4957
+ 4962 112
= 17 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
imp 4961 4968
imp 4969 89
imp 4970 89
imp 4953 4971
imp 4972 89
imp 4973 89
imp 232 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
= 1 69
= 70 17
spec 2760 1 2761
mp 2778 4985 1905
subst 2744 1 51 4986 2784
spec 53 5 1905
subst 4984 51 1 4987 4988
refl 59
law 4990
subst 4983 59 5 4989 4991
imp 568 932
all 4993
all 4994
= 3152 4628
imp 4996 89
all 4997
imp 4998 89
+ 4633 252
= 17 5000
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
imp 4999 5005
imp 5006 89
imp 5007 89
imp 4995 5008
imp 5009 89
imp 5010 89
imp 232 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 5016 89
all 5017
imp 5018 89
+ 17 0
+ 112 0
= 1 5021
add0 17
law 5023
refl 5020
law 5025
subst 5022 5020 17 5024 5026
subst 5019 17 5020 5027 1905
subst 4982 5 59 4992 5028
intro 5029
gen 5030
mp 4944 4945 5031
imp 2629 1469
all 5033
all 5034
imp 5035 2676
imp 5036 89
imp 5037 89
imp 232 5038
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5043 89
all 5044
imp 5045 89
imp 2350 2869
imp 5047 89
imp 5048 89
all 5049
imp 5050 89
imp 5046 5051
spec 2913 5 2914
spec 5052 1 5053
mp 4457 5054 1905
+ 780 2487
= 169 5056
imp 5057 89
all 5058
imp 5059 89
imp 5060 1469
all 5061
all 5062
* 569 127
s 5064
+ 5065 1
+ 576 620
s 5067
* 5068 5
s 5069
= 5066 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 5064
= 17 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
imp 5083 89
imp 5063 5084
imp 5085 89
imp 5086 89
imp 232 5087
imp 5088 89
imp 5089 89
all 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
+ 1453 2817
= 169 5096
imp 5097 89
all 5098
imp 5099 89
imp 5100 1322
all 5101
all 5102
s 4862
* 5104 5
s 5105
= 722 5106
imp 5107 89
all 5108
imp 5109 89
* 1 5106
+ 5111 112
= 17 5112
imp 5113 89
all 5114
imp 5115 89
imp 5116 89
imp 5110 5117
imp 5118 89
imp 5119 89
imp 5103 5120
imp 5121 89
imp 5122 89
imp 232 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
* 311 252
* 4598 569
= 5133 1
* 112 2810
* 127 992
= 5136 4512
subst 2745 5 2810 1905 2765
refl 5135
law 5139
subst 5137 2810 5 5138 5140
* 1 854
= 1 5136
= 5136 1
* 1113 252
* 5 127
* 5146 1
* 5 4512
= 5147 5148
spec 86 1 1905
spec 85 112 5150
spec 5149 252 5151
= 5133 2867
= 4512 4435
spec 66 112 1905
spec 5154 1 5155
refl 5132
law 5157
subst 5153 311 1113 5156 5158
= 1 5133
* 4598 1
* 127 59
= 5161 5162
* 252 5
* 5164 1
* 252 59
= 5165 5166
all 5167
spec 86 112 1905
spec 5168 1 5169
spec 5163 252 5170
subst 5160 5132 5135 5171 5158
subst 5144 5132 5145 5159 5172
subst 5144 5145 5142 5152 5173
subst 5143 5135 5142 5174 5140
subst 5134 5145 5142 5152 5159
subst 5134 5142 5135 5175 5176
subst 5134 5135 148 5141 5177
imp 568 1322
all 5179
all 5180
* 4560 780
s 5182
+ 5183 1
= 5184 4628
imp 5185 89
all 5186
imp 5187 89
+ 4633 5182
= 17 5189
imp 5190 89
all 5191
imp 5192 89
imp 5193 89
imp 5188 5194
imp 5195 89
imp 5196 89
imp 5181 5197
imp 5198 89
imp 5199 89
imp 232 5200
imp 5201 89
imp 5202 89
all 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
s 133
+ 127 168
+ 252 112
s 5211
= 5212 1
+ 17 127
+ 51 5214
+ 252 356
= 1 5216
= 5216 1
+ 51 17
+ 127 5219
+ 51 112
+ 252 5221
= 5222 1
+ 51 133
+ 51 5211
= 5225 289
+ 1 252
= 1285 5227
spec 15 127 1905
spec 5228 17 5229
refl 5224
law 5231
subst 5226 133 5214 5230 5232
+ 252 289
+ 51 1285
= 5234 5235
+ 569 8
+ 5 1341
= 5237 5238
all 5239
spec 34 127 1905
spec 5240 51 5241
spec 5236 17 5242
subst 5223 5224 5215 5233 5243
= 5216 1285
= 356 1
+ 17 51
+ 1 112
= 113 5248
spec 15 17 1905
spec 5249 51 5250
+ 112 51
= 1 5252
= 5252 1
s 5020
s 5021
= 5256 193
refl 5255
law 5258
subst 5257 5020 17 5024 5259
addS 17 0
law 5261
subst 5254 5255 168 5260 5262
refl 5247
law 5264
subst 5253 5247 168 5263 5265
subst 5246 5247 5219 5251 5266
refl 5210
law 5268
subst 5245 168 5219 5267 5269
subst 5218 5220 5215 5244 5270
subst 5217 5210 5215 5271 5269
+ 5214 51
+ 112 252
+ 5274 51
= 5275 1
+ 51 127
+ 17 5277
+ 112 289
+ 51 113
= 5279 5280
+ 127 8
+ 5 128
= 5282 5283
all 5284
spec 34 17 1905
spec 5285 51 5286
spec 5281 127 5287
+ 127 51
+ 17 5289
+ 252 51
+ 112 5291
= 5292 113
spec 5228 51 5229
refl 5290
law 5295
subst 5293 5289 5277 5294 5296
+ 5274 1
+ 112 1285
= 5298 5299
+ 127 5
+ 5301 1
= 5302 5282
all 5303
spec 23 17 1905
spec 5304 127 5305
spec 5300 51 5306
subst 5276 5290 5278 5297 5307
subst 5276 5278 5215 5288 5308
s 5214
= 1 5275
+ 5214 0
s 5312
+ 5274 0
s 5314
= 5315 193
add0 5214
law 5317
refl 5313
law 5319
subst 5316 5312 5214 5318 5320
addS 5214 0
law 5322
subst 5276 5313 5310 5321 5323
refl 5273
law 5325
subst 5311 5273 5310 5324 5326
= 5212 193
refl 5209
law 5329
subst 5328 133 5214 5230 5330
subst 5213 5310 5273 5327 5331
subst 5213 5273 5215 5309 5332
subst 5213 5215 5210 5272 5333
+ 780 576
= 169 5335
imp 5336 89
all 5337
imp 5338 89
imp 5339 1469
all 5340
all 5341
+ 576 252
s 5343
* 5344 5
s 5345
= 4535 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 4533
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
imp 5359 89
imp 5342 5360
imp 5361 89
imp 5362 89
imp 232 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
+ 1453 747
= 169 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 1322
all 5377
all 5378
s 1155
* 5380 5
s 5381
= 722 5382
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
imp 232 5399
imp 5400 89
imp 5401 89
all 5402
imp 5403 89
imp 5404 89
all 5405
imp 5406 89
s 5372
= 169 5408
imp 5409 89
all 5410
imp 5411 89
imp 5412 1322
all 5413
all 5414
s 5380
* 5416 5
s 5417
= 3423 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 3421
= 17 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
imp 5431 89
imp 5415 5432
imp 5433 89
imp 5434 89
imp 232 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
all 5441
imp 5442 89
imp 5407 5443
imp 850 1549
all 5445
all 5446
= 3666 859
imp 5448 89
all 5449
imp 5450 89
+ 864 3664
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
imp 5459 89
imp 5447 5460
imp 5461 89
imp 5462 89
imp 232 5463
imp 5464 89
imp 5465 89
all 5466
imp 5467 89
imp 5468 89
all 5469
imp 5470 89
imp 1563 5471
all 5472
spec 887 252 1905
spec 5473 133 5474
spec 5444 311 5475
= 4664 5382
imp 5477 89
all 5478
imp 5479 89
+ 5387 4662
= 17 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5480 5486
imp 5487 89
imp 5488 89
imp 5379 5489
imp 5490 89
imp 5491 89
imp 232 5492
imp 5493 89
imp 5494 89
all 5495
imp 5496 89
imp 5497 89
all 5498
imp 5499 89
imp 2350 5500
spec 5501 1 1905
mp 1945 5502 1905
mp 5371 5476 5503
subst 5208 5209 5210 5334 5504
subst 5131 5132 148 5178 5505
intro 5506
mp 4458 1905 1905
intro 5508
intro 5509
mp 4460 1905 5510
intro 5511
dne 5512
mp 4458 5507 5513
intro 5514
mp 1945 1905 1905
intro 5516
intro 5517
mp 4460 1905 5518
intro 5519
dne 5520
mp 1945 5515 5521
intro 5522
mp 4461 5523 1905
mp 5095 1905 5524
intro 5525
gen 5526
mp 4463 5055 5527
intro 5528
dne 5529
intro 5530
gen 5531
intro 5532
gen 5533
mp 4902 5032 5534
intro 5535
gen 5536
gen 5537
gen 5538
mp 1201 4861 5539
intro 5540
imp 2663 2649
imp 5542 89
imp 5543 89
imp 232 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
imp 5549 89
all 5550
imp 5551 89
imp 2687 104
imp 5552 5553
all 5554
all 5555
imp 1152 5556
all 5557
imp 2723 2709
imp 5559 89
imp 5560 89
imp 232 5561
imp 5562 89
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 2734 104
imp 5569 5570
all 5571
all 5572
ind 1152
spec 2779 5 2780
mp 5569 5575 1905
subst 2740 51 1 2785 5576
intro 5577
intro 5578
gen 5579
gen 5580
mp 5573 5574 5581
= 17 4435
imp 5583 89
imp 4434 5584
imp 5585 89
imp 5586 89
all 5587
imp 2938 2841
imp 5589 89
imp 5590 89
imp 232 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 5596 89
all 5597
imp 5598 89
imp 2931 4459
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5599 5604
imp 850 1469
all 5606
all 5607
imp 5608 1051
imp 5609 89
imp 5610 89
imp 232 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 1955 1101
imp 5620 89
imp 5621 89
imp 232 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 2869
imp 5631 89
imp 5632 89
all 5633
imp 5634 89
imp 5619 5635
all 5636
spec 1123 112 1905
spec 5637 17 5638
spec 5605 5 5639
mp 5552 5640 1905
= 112 17
* 17 569
= 5643 1
subst 3255 17 2810 3268 3257
= 5643 2867
imp 2920 2503
imp 5647 89
imp 5648 89
imp 232 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 3005 3165
imp 5658 89
imp 5659 89
imp 232 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
all 5666
imp 5667 89
imp 3032 2740
imp 5668 5669
imp 3239 104
imp 4338 5671
all 5672
spec 5673 5 1905
spec 5670 1 5674
= 112 253
imp 5676 89
imp 5657 5677
mp 5657 1905 1905
intro 5679
intro 5680
mp 5678 1905 5681
intro 5682
dne 5683
mp 5657 5675 5684
mp 2931 5685 3276
refl 253
law 5687
subst 5646 5 1 5686 5688
subst 5644 2810 17 5645 5689
mp 5676 1905 1905
intro 5691
intro 5692
mp 5678 1905 5693
intro 5694
dne 5695
subst 3069 253 17 5690 5696
mp 5642 1905 5697
intro 5698
gen 5699
mp 2935 3041 5700
intro 5701
dne 5702
mp 37 1905 5703
intro 5704
gen 5705
mp 5588 5641 5706
intro 5707
dne 5708
intro 5709
intro 5710
gen 5711
gen 5712
intro 5713
gen 5714
mp 5558 5582 5715
gen 5716
mp 1154 5541 5717
intro 5718
imp 5588 89
= 112 2810
imp 5721 89
imp 2931 5722
imp 5723 89
imp 5724 89
all 5725
imp 5726 89
* 620 17
s 5728
= 7 5729
imp 5730 89
all 5731
imp 5732 89
* 1 5729
+ 5734 5
= 112 5735
imp 5736 89
all 5737
imp 5738 89
imp 5739 89
imp 5733 5740
imp 5741 89
imp 5742 89
all 5743
= 252 244
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 242 5749
imp 5750 89
imp 5751 89
all 5752
imp 5753 89
all 5754
spec 393 5 1905
spec 5755 1 5756
spec 391 112 5757
= 127 2867
imp 5759 89
imp 3032 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
spec 5763 1 1905
= 127 225
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 223 5771
imp 5772 89
= 569 244
imp 5774 89
all 5775
imp 5776 89
imp 5777 89
imp 242 5778
imp 5779 89
= 569 924
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 923 5785
imp 5786 89
imp 5780 5787
imp 1205 5788
all 5789
all 5790
= 169 1210
imp 5792 89
all 5793
imp 5794 89
+ 1215 17
= 127 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 5791 5804
imp 5805 89
imp 5806 89
imp 5773 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
spec 2929 17 1905
* 51 17
s 5814
= 217 5815
imp 5816 89
all 5817
imp 5818 89
* 1 5815
+ 5820 51
= 112 5821
imp 5822 89
all 5823
imp 5824 89
imp 5825 89
imp 5819 5826
imp 5827 89
* 256 127
s 5829
= 1069 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 1067
= 252 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
imp 804 5843
imp 1066 5844
all 5845
all 5846
imp 5847 5743
imp 5848 89
imp 5849 89
imp 5828 5850
imp 5851 89
spec 5810 5 1905
mp 5828 1905 1905
= 722 2817
imp 5855 89
all 5856
imp 5857 89
= 7 441
imp 5859 89
all 5860
imp 5861 89
* 1 441
+ 5863 5
= 569 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5862 5869
imp 5870 89
s 356
* 5872 252
s 5873
= 919 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 917
= 569 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
imp 5871 5887
imp 5858 5888
* 256 569
s 5890
= 1456 5891
imp 5892 89
all 5893
imp 5894 89
* 1 5891
+ 5896 1454
= 576 5897
imp 5898 89
all 5899
imp 5900 89
imp 5901 89
imp 5895 5902
imp 5903 89
imp 585 5904
imp 2967 5905
all 5906
spec 5907 5 1905
spec 5889 1 5908
= 1616 2487
imp 5910 89
all 5911
imp 5912 89
= 722 747
imp 5914 89
all 5915
imp 5916 89
imp 2183 3832
imp 5917 5918
spec 4182 569 4183
spec 5919 846 5920
mp 1066 5921 1905
spec 102 569 1905
mp 5913 5922 5923
mp 2629 5909 5924
mp 804 5925 1905
intro 5926
intro 5927
gen 5928
gen 5929
mp 5847 1905 5930
mp 5742 5931 1905
intro 5932
mp 5849 5854 5933
intro 5934
mp 5852 5853 5935
intro 5936
mp 5812 5813 5937
intro 5938
mp 2931 1905 5939
* 2633 17
s 5941
= 994 5942
imp 5943 89
all 5944
imp 5945 89
* 1 5942
+ 5947 992
= 112 5948
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 5946 5953
imp 5954 89
= 619 5942
imp 5956 89
all 5957
imp 5958 89
+ 5947 127
= 112 5960
imp 5961 89
all 5962
imp 5963 89
imp 5964 89
imp 5959 5965
imp 5966 89
* 2825 112
s 5968
= 3152 5969
imp 5970 89
all 5971
imp 5972 89
* 1 5969
+ 5974 252
= 127 5975
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
imp 5973 5980
imp 5981 89
= 7 5969
imp 5983 89
all 5984
imp 5985 89
+ 5974 5
= 127 5987
imp 5988 89
all 5989
imp 5990 89
imp 5991 89
imp 5986 5992
imp 5993 89
imp 5994 3069
imp 5982 5995
* 2971 127
s 5997
= 169 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 17
= 252 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
= 7 5998
imp 6012 89
all 6013
imp 6014 89
+ 6003 5
= 252 6016
imp 6017 89
all 6018
imp 6019 89
imp 6020 89
imp 6015 6021
imp 6022 89
imp 6023 104
imp 6011 6024
all 6025
= 169 441
imp 6027 89
all 6028
imp 6029 89
+ 5863 17
= 569 6031
imp 6032 89
all 6033
imp 6034 89
imp 6035 89
imp 6030 6036
imp 6037 89
imp 5871 104
imp 6038 6039
all 6040
all 6041
= 576 519
imp 6043 89
all 6044
imp 6045 89
imp 6046 89
imp 517 6047
imp 6048 89
= 576 674
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 673 6054
imp 6055 89
imp 6056 104
imp 6049 6057
all 6058
all 6059
all 6060
spec 687 17 1905
spec 6061 5 6062
spec 6042 618 6063
spec 6026 112 6064
spec 5996 2810 6065
mp 5967 6066 1905
= 3152 620
imp 6068 89
all 6069
imp 6070 89
= 4015 846
imp 6072 89
all 6073
imp 6074 89
* 846 112
s 6076
= 7 6077
imp 6078 89
all 6079
imp 6080 89
* 1 6077
+ 6082 5
= 127 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6081 6088
imp 6089 89
= 817 5969
imp 6091 89
all 6092
imp 6093 89
+ 5974 815
= 127 6095
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
imp 6094 6100
imp 6101 89
imp 6090 6102
imp 6075 6103
imp 2629 5844
all 6105
spec 6106 127 1905
spec 6104 1 6107
spec 92 618 1905
mp 6071 6108 6109
mp 5742 6110 1905
mp 5955 6067 6111
mp 5721 5940 6112
intro 6113
mp 5724 5766 6114
intro 6115
mp 5765 1905 6116
intro 6117
gen 6118
mp 5744 5758 6119
intro 6120
dne 6121
intro 6122
mp 1050 1905 1905
intro 6124
intro 6125
mp 1052 1905 6126
intro 6127
dne 6128
mp 1050 6123 6129
intro 6130
mp 853 1905 1905
intro 6132
intro 6133
mp 1052 1905 6134
intro 6135
dne 6136
mp 853 6131 6137
intro 6138
mp 1053 1905 1905
intro 6140
intro 6141
mp 1055 1905 6142
intro 6143
dne 6144
mp 1053 6139 6145
intro 6146
mp 232 1905 1905
intro 6148
intro 6149
mp 1055 1905 6150
intro 6151
dne 6152
mp 232 6147 6153
intro 6154
mp 1056 6155 1905
mp 5727 1905 6156
intro 6157
gen 6158
mp 1058 1905 6159
intro 6160
dne 6161
mp 5720 1905 6162
intro 6163
gen 6164
mp 1061 1905 6165
intro 6166
dne 6167
intro 6168
gen 6169
gen 6170
gen 6171
mp 1124 5719 6172
intro 6173
= 5 51
= 17 51
= 619 5815
imp 6177 89
all 6178
imp 6179 89
+ 5820 127
= 112 6181
imp 6182 89
all 6183
imp 6184 89
imp 6185 89
imp 6180 6186
imp 6187 89
= 7 5815
imp 6189 89
all 6190
imp 6191 89
+ 5820 5
= 112 6193
imp 6194 89
all 6195
imp 6196 89
imp 6197 89
imp 6192 6198
imp 6199 89
= 112 1
imp 6200 6201
imp 6188 6202
* 51 112
s 6204
= 169 6205
imp 6206 89
all 6207
imp 6208 89
* 1 6205
+ 6210 17
= 127 6211
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
imp 6209 6216
imp 6217 89
= 7 6205
imp 6219 89
all 6220
imp 6221 89
+ 6210 5
= 127 6223
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 6222 6228
imp 6229 89
imp 6230 104
imp 6218 6231
all 6232
= 569 519
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
imp 517 6238
imp 6239 89
= 569 674
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 673 6245
imp 6246 89
imp 6247 104
imp 6240 6248
all 6249
all 6250
all 6251
spec 687 5 1905
spec 6252 1 6253
spec 685 0 6254
spec 6233 17 6255
spec 6203 51 6256
mp 1022 6257 1905
mp 232 6258 1905
intro 6259
mp 1022 1905 1905
intro 6261
intro 6262
mp 1024 1905 6263
intro 6264
dne 6265
mp 1022 6260 6266
intro 6267
mp 1010 1905 1905
intro 6269
intro 6270
mp 1024 1905 6271
intro 6272
dne 6273
mp 1010 6268 6274
intro 6275
mp 1025 1905 1905
intro 6277
intro 6278
mp 1027 1905 6279
intro 6280
dne 6281
mp 1025 6276 6282
intro 6283
mp 1027 1905 6150
intro 6285
dne 6286
mp 232 6284 6287
intro 6288
mp 1028 6289 1905
mp 6176 1905 6290
intro 6291
gen 6292
mp 1030 1905 6293
intro 6294
dne 6295
mp 6175 1905 6296
intro 6297
gen 6298
mp 1033 1905 6299
intro 6300
dne 6301
intro 6302
gen 6303
gen 6304
mp 1038 6174 6305
intro 6306
+ 148 1
= 6308 17
imp 6309 89
all 6310
imp 6311 89
= 113 148
imp 6313 89
all 6314
imp 6315 89
= 128 146
imp 6317 89
all 6318
imp 6319 89
= 147 5
imp 6321 89
all 6322
imp 6323 89
imp 6324 692
imp 6320 6325
imp 108 2272
imp 1952 6327
all 6328
spec 125 17 1905
spec 6329 70 6330
spec 6326 5 6331
= 128 4598
imp 6333 89
all 6334
imp 6335 89
imp 302 6336
spec 332 17 1905
spec 6337 1 6338
imp 4382 302
imp 97 6340
spec 210 0 1905
spec 6341 1 6342
spec 97 1 1905
mp 97 6343 6344
refl 0
law 6346
subst 191 0 1 1905 6347
mp 191 1905 6348
intro 6349
mp 4382 6345 6350
mp 302 6339 6351
mp 6316 6332 6352
= 148 1
imp 6354 6324
spec 110 70 1905
spec 6355 5 6356
mp 984 6357 1905
mp 6312 6353 6358
intro 6359
* 17 0
mul0 17
law 6362
= 148 311
refl 70
law 6365
subst 6364 1 0 1905 6366
subst 6354 6361 0 6363 6367
= 1 148
subst 6369 70 5 1905 6366
subst 2740 70 0 6368 6370
mp 1417 1905 6371
intro 6372
mp 192 6360 6373
mp 117 1905 6374
intro 6375
gen 6376
mp 986 1905 6377
intro 6378
dne 6379
intro 6380
intro 6381
gen 6382
gen 6383
mp 991 6307 6384
intro 6385
mp 971 1905 1905
intro 6387
intro 6388
mp 973 4259 6389
intro 6390
dne 6391
mp 901 6392 1905
mp 905 6393 1905
intro 6394
intro 6395
intro 6396
gen 6397
gen 6398
gen 6399
mp 983 6386 6400
intro 6401
imp 204 89
spec 616 1 1905
spec 615 5 6404
mp 6403 6405 1905
mp 186 1905 6406
intro 6407
dne 6408
intro 6409
gen 6410
gen 6411
mp 897 6402 6412
intro 6413
imp 1062 89
all 6415
imp 6416 89
imp 891 6417
all 6418
imp 1034 89
all 6420
imp 6421 89
ind 891
spec 6420 51 1905
spec 287 1 1905
mp 287 6424 6425
intro 6426
mp 6422 6423 6427
imp 2687 89
all 6429
imp 6430 89
* 1 17
spec 6429 6432 1905
* 112 569
s 6434
+ 6435 1
= 6436 2635
imp 6437 89
all 6438
imp 6439 89
+ 2640 6434
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 2663 6449
imp 6450 89
imp 6451 89
imp 232 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 1112 6460
* 112 576
s 6462
+ 6463 1
= 6464 859
imp 6465 89
all 6466
imp 6467 89
+ 864 6462
= 17 6469
imp 6470 89
all 6471
imp 6472 89
imp 6473 89
imp 6468 6474
imp 6475 89
imp 6476 89
imp 4446 6477
imp 6478 89
imp 6479 89
imp 232 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
all 6486
imp 6487 89
imp 946 6488
all 6489
spec 887 17 1905
spec 6490 5 6491
spec 6461 1 6492
mp 845 6493 1905
mp 884 6433 6494
intro 6495
mp 6431 1905 6496
intro 6497
gen 6498
mp 890 1905 6499
intro 6500
dne 6501
intro 6502
gen 6503
mp 6419 6428 6504
gen 6505
mp 893 6414 6506
intro 6507
* 127 569
s 6509
+ 6510 1
= 6511 2635
imp 6512 89
all 6513
imp 6514 89
+ 2640 6509
= 17 6516
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
imp 6515 6521
imp 6522 89
imp 6523 89
imp 2663 6524
imp 6525 89
imp 6526 89
imp 232 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6532 89
all 6533
imp 6534 89
* 252 576
s 6536
+ 6537 1
= 6538 2827
imp 6539 89
all 6540
imp 6541 89
+ 2832 6536
= 17 6543
imp 6544 89
all 6545
imp 6546 89
imp 6547 89
imp 6542 6548
imp 6549 89
imp 6550 89
imp 2938 6551
imp 6552 89
imp 6553 89
imp 232 6554
imp 6555 89
imp 6556 89
all 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
= 7 438
imp 6563 89
all 6564
imp 6565 89
* 1 438
+ 6567 5
= 569 6568
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
imp 6566 6573
imp 6574 89
imp 6575 251
imp 2821 6576
all 6577
all 6578
imp 6579 89
imp 6550 6580
imp 6581 89
imp 6582 89
all 6583
imp 6584 89
imp 6585 89
all 6586
imp 585 251
imp 2967 6588
all 6589
all 6590
imp 6591 89
imp 2986 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
* 17 127
= 780 749
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 746 6606
imp 6607 89
imp 6608 251
imp 740 6609
all 6610
all 6611
imp 6612 89
imp 736 6613
imp 6614 89
imp 6615 89
all 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
all 6621
all 6622
spec 772 5 1905
spec 6623 1 6624
spec 770 356 6625
spec 6600 6601 6626
* 569 747
s 6628
+ 6629 1
= 6630 2973
imp 6631 89
all 6632
imp 6633 89
+ 2978 6628
= 17 6635
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
imp 6634 6640
imp 6641 89
imp 6642 89
imp 2970 6643
imp 6644 89
imp 6645 89
imp 232 6646
imp 6647 89
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
all 6652
imp 6653 89
s 1453
= 169 6655
imp 6656 89
all 6657
imp 6658 89
imp 6659 1322
all 6660
all 6661
* 576 780
s 6663
+ 6664 1
s 2817
* 6666 5
s 6667
= 6665 6668
imp 6669 89
all 6670
imp 6671 89
* 1 6668
+ 6673 6663
= 17 6674
imp 6675 89
all 6676
imp 6677 89
imp 6678 89
imp 6672 6679
imp 6680 89
imp 6681 89
imp 6662 6682
imp 6683 89
imp 6684 89
imp 232 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
all 6691
imp 6692 89
= 112 225
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 223 6698
imp 6699 89
= 252 1461
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 1460 6705
imp 6706 89
imp 5751 6707
imp 2967 6708
all 6709
all 6710
= 112 6635
imp 6712 89
all 6713
imp 6714 89
imp 6715 89
imp 6634 6716
imp 6717 89
imp 6718 89
imp 6711 6719
imp 6720 89
imp 6721 89
imp 6700 6722
imp 6723 89
imp 6724 89
all 6725
imp 6726 89
spec 6691 5 1905
spec 6725 1 1905
= 217 6205
imp 6730 89
all 6731
imp 6732 89
+ 6210 51
= 127 6734
imp 6735 89
all 6736
imp 6737 89
imp 6738 89
imp 6733 6739
imp 6740 89
= 289 846
imp 6742 89
all 6743
imp 6744 89
= 289 2487
imp 6746 89
all 6747
imp 6748 89
* 51 127
s 6750
= 7 6751
imp 6752 89
all 6753
imp 6754 89
* 1 6751
+ 6756 5
= 252 6757
imp 6758 89
all 6759
imp 6760 89
imp 6761 89
imp 6755 6762
imp 6763 89
imp 6764 6200
imp 6749 6765
spec 6578 0 1905
spec 6766 51 6767
spec 293 252 1905
mp 6745 6768 6769
mp 6741 6770 1905
mp 232 1905 6771
= 5 576
imp 6773 89
* 256 252
s 6775
= 919 6776
imp 6777 89
all 6778
imp 6779 89
* 1 6776
+ 6781 917
= 569 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6780 6787
imp 6788 89
+ 256 1
= 6790 2817
imp 6791 89
all 6792
imp 6793 89
+ 5872 1
= 6795 2963
imp 6796 89
all 6797
imp 6798 89
* 5872 569
s 6800
= 7 6801
imp 6802 89
all 6803
imp 6804 89
* 1 6801
+ 6806 5
= 576 6807
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 6805 6812
imp 6813 89
* 5872 127
s 6815
= 7 6816
imp 6817 89
all 6818
imp 6819 89
* 1 6816
+ 6821 5
= 252 6822
imp 6823 89
all 6824
imp 6825 89
imp 6826 89
imp 6820 6827
imp 6828 89
imp 6814 6829
imp 6799 6830
* 1 747
imp 756 6575
imp 6659 6833
all 6834
spec 6835 6 1905
spec 6831 6832 6836
= 6795 6
imp 6838 89
all 6839
imp 6840 89
imp 3832 6841
spec 175 6 1905
spec 6842 576 6843
mp 1205 6844 1905
mp 6794 6837 6845
= 722 780
imp 6847 89
all 6848
imp 6849 89
* 356 569
s 6851
= 7 6852
imp 6853 89
all 6854
imp 6855 89
* 1 6852
+ 6857 5
= 576 6858
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 6856 6863
imp 6864 89
= 1456 6801
imp 6866 89
all 6867
imp 6868 89
+ 6806 1454
= 576 6870
imp 6871 89
all 6872
imp 6873 89
imp 6874 89
imp 6869 6875
imp 6876 89
imp 6865 6877
imp 6850 6878
* 256 576
s 6880
= 1309 6881
imp 6882 89
all 6883
imp 6884 89
* 1 6881
+ 6886 1307
= 747 6887
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 6885 6892
imp 6893 89
imp 756 6894
imp 3002 6895
all 6896
spec 6897 5 1905
spec 6879 1 6898
mp 1205 6899 1905
all 6835
s 1306
= 169 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 790
all 6907
all 6908
= 722 2963
imp 6910 89
all 6911
imp 6912 89
imp 681 6865
imp 6913 6914
imp 6909 6915
s 1533
= 169 6917
imp 6918 89
all 6919
imp 6920 89
* 168 780
s 6922
= 7 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 5
= 1453 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
imp 6936 756
imp 6921 6937
all 6938
all 6939
imp 6575 756
imp 6659 6941
imp 6940 6942
all 6943
* 168 1453
s 6945
= 7 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 5
= 1306 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6959 789
imp 568 6960
all 6961
all 6962
imp 585 789
imp 797 6964
imp 6963 6965
all 6966
all 6967
* 168 1306
s 6969
= 7 6970
imp 6971 89
all 6972
imp 6973 89
* 1 6970
+ 6975 5
= 1533 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6974 6981
imp 6982 89
= 1453 578
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 575 6988
imp 6989 89
imp 6983 6990
imp 568 6991
all 6992
all 6993
= 747 700
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 698 6999
imp 7000 89
imp 7001 6936
imp 797 7002
imp 6994 7003
all 7004
all 7005
all 7006
* 168 1533
s 7008
= 7 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 5
= 1626 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
imp 7022 585
imp 568 7023
all 7024
all 7025
imp 804 6959
imp 797 7027
imp 7026 7028
all 7029
all 7030
all 7031
all 7032
= 1735 782
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 779 7038
imp 7039 89
imp 7040 585
imp 568 7041
all 7042
all 7043
= 1533 578
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 575 7049
imp 7050 89
imp 804 7051
imp 797 7052
imp 7044 7053
all 7054
all 7055
all 7056
all 7057
all 7058
spec 813 252 1905
spec 7059 127 7060
spec 7033 112 7061
spec 7007 17 7062
spec 6968 2487 7063
spec 6944 5 7064
spec 6916 1 7065
mp 6901 7066 1905
mp 2821 7067 1905
mp 251 7068 1905
mp 6575 6900 7069
mp 6789 6846 7070
intro 7071
= 25 747
imp 7073 89
all 7074
imp 7075 89
imp 2740 89
imp 7077 3832
imp 121 7078
spec 210 5 1905
spec 7079 576 7080
imp 3979 121
spec 325 5 1905
spec 7082 576 7083
mp 2821 7084 1905
mp 7076 7081 7085
mp 6774 7086 1905
mp 1205 7072 7087
mp 931 1905 7088
intro 7089
* 17 1453
s 7091
+ 7092 1
s 6
* 7094 127
s 7095
= 7093 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 7091
= 252 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
subst 2745 5 576 1905 2765
s 2963
* 7111 127
s 7112
= 1456 7113
imp 7114 89
all 7115
imp 7116 89
* 1 7113
+ 7118 1454
= 252 7119
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
imp 7117 7124
imp 7125 89
* 2817 112
s 7127
= 7 7128
imp 7129 89
all 7130
imp 7131 89
* 1 7128
+ 7133 5
= 127 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
+ 2487 1
= 7142 7128
imp 7143 89
all 7144
imp 7145 89
+ 7133 576
= 127 7147
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 7146 7152
imp 7153 89
+ 2817 1
* 2963 127
s 7156
= 7155 7157
imp 7158 89
all 7159
imp 7160 89
* 1 7157
+ 7162 747
= 252 7163
imp 7164 89
all 7165
imp 7166 89
imp 7167 89
imp 7161 7168
imp 7169 89
= 7 7157
imp 7171 89
all 7172
imp 7173 89
+ 7162 5
= 252 7175
imp 7176 89
all 7177
imp 7178 89
imp 7179 89
imp 7174 7180
imp 7181 89
= 576 1
imp 7182 7183
imp 7170 7184
* 6655 252
s 7186
= 169 7187
imp 7188 89
all 7189
imp 7190 89
* 1 7187
+ 7192 17
= 569 7193
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 7191 7198
imp 7199 89
= 7 7187
imp 7201 89
all 7202
imp 7203 89
+ 7192 5
= 569 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7204 7210
imp 7211 89
imp 7212 104
imp 7200 7213
all 7214
= 169 6852
imp 7216 89
all 7217
imp 7218 89
+ 6857 17
= 576 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7219 7225
imp 7226 89
imp 6865 104
imp 7227 7228
all 7229
all 7230
= 747 519
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 517 7236
imp 7237 89
= 747 674
imp 7239 89
all 7240
imp 7241 89
imp 7242 89
imp 673 7243
imp 7244 89
imp 7245 104
imp 7238 7246
all 7247
all 7248
all 7249
spec 687 112 1905
spec 7250 17 7251
spec 7231 576 7252
spec 7215 569 7253
spec 7185 1 7254
* 2817 252
s 7256
= 7142 7257
imp 7258 89
all 7259
imp 7260 89
* 1 7257
+ 7262 576
= 569 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7261 7268
imp 7269 89
= 7155 2817
imp 7271 89
all 7272
imp 7273 89
+ 2963 1
= 7275 2963
imp 7276 89
all 7277
imp 7278 89
* 2963 569
s 7280
= 7 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 5
= 576 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
imp 7294 7182
imp 7279 7295
spec 6835 576 1905
spec 7296 569 7297
spec 92 2487 1905
mp 7274 7298 7299
mp 7270 7300 1905
mp 7154 7255 7301
= 169 482
imp 7303 89
all 7304
imp 7305 89
* 1 482
+ 7307 17
= 252 7308
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
imp 7306 7313
imp 7314 89
subst 7315 5 576 1905 1905
mp 7141 7302 7316
subst 7126 569 1 7317 1905
subst 7109 576 5 7110 7318
mp 931 1905 7319
intro 7320
mp 6774 7090 7321
intro 7322
dne 7323
intro 7324
intro 7325
gen 7326
gen 7327
mp 2938 1905 7328
mp 6550 7329 1905
intro 7330
mp 6553 6772 7331
intro 7332
mp 6556 6729 7333
intro 7334
mp 6727 6728 7335
intro 7336
intro 7337
mp 6579 1905 1905
intro 7339
intro 7340
mp 6581 1905 7341
intro 7342
dne 7343
mp 6579 7338 7344
intro 7345
mp 6550 1905 1905
intro 7347
intro 7348
mp 6581 1905 7349
intro 7350
dne 7351
mp 6550 7346 7352
intro 7353
mp 6582 7354 1905
mp 6693 1905 7355
intro 7356
gen 7357
mp 6584 1905 7358
intro 7359
dne 7360
mp 6654 1905 7361
intro 7362
gen 7363
mp 6587 6627 7364
intro 7365
dne 7366
intro 7367
mp 736 1905 1905
intro 7369
intro 7370
mp 835 1905 7371
intro 7372
dne 7373
mp 736 7368 7374
intro 7375
mp 833 1905 1905
intro 7377
intro 7378
mp 835 1905 7379
intro 7380
dne 7381
mp 833 7376 7382
intro 7383
mp 836 1905 1905
intro 7385
intro 7386
mp 838 1905 7387
intro 7388
dne 7389
mp 836 7384 7390
intro 7391
mp 838 1905 6150
intro 7393
dne 7394
mp 232 7392 7395
intro 7396
mp 839 7397 1905
mp 6562 1905 7398
intro 7399
gen 7400
mp 841 1905 7401
intro 7402
dne 7403
mp 6535 1905 7404
intro 7405
gen 7406
mp 844 1905 7407
intro 7408
dne 7409
intro 7410
gen 7411
gen 7412
gen 7413
mp 888 6508 7414
intro 7415
* 356 576
s 7417
= 7 7418
imp 7419 89
all 7420
imp 7421 89
* 1 7418
+ 7423 5
= 747 7424
imp 7425 89
all 7426
imp 7427 89
imp 7428 89
imp 7422 7429
imp 7430 89
imp 7431 89
all 7432
imp 789 89
all 7434
imp 7435 89
= 1453 244
imp 7437 89
all 7438
imp 7439 89
imp 7440 89
imp 242 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
all 7446
spec 393 569 1905
spec 7447 252 7448
spec 7436 5 7449
= 169 7418
imp 7451 89
all 7452
imp 7453 89
+ 7423 17
= 747 7455
imp 7456 89
all 7457
imp 7458 89
imp 7459 89
imp 7454 7460
imp 7461 89
* 618 747
s 7463
= 7 7464
imp 7465 89
all 7466
imp 7467 89
* 1 7464
+ 7469 5
= 780 7470
imp 7471 89
all 7472
imp 7473 89
imp 7474 89
imp 7468 7475
imp 7476 89
* 618 569
s 7478
= 169 7479
imp 7480 89
all 7481
imp 7482 89
* 1 7479
+ 7484 17
= 576 7485
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 7483 7490
imp 7491 89
= 7 7479
imp 7493 89
all 7494
imp 7495 89
+ 7484 5
= 576 7497
imp 7498 89
all 7499
imp 7500 89
imp 7501 89
imp 7496 7502
imp 7503 89
imp 7504 104
imp 7492 7505
* 620 576
s 7507
= 169 7508
imp 7509 89
all 7510
imp 7511 89
* 1 7508
+ 7513 17
= 747 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7512 7519
imp 7520 89
= 7 7508
imp 7522 89
all 7523
imp 7524 89
+ 7513 5
= 747 7526
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 7525 7531
imp 7532 89
imp 7533 104
imp 7521 7534
all 7535
* 356 747
s 7537
= 169 7538
imp 7539 89
all 7540
imp 7541 89
* 1 7538
+ 7543 17
= 780 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
imp 7542 7549
imp 7550 89
= 7 7538
imp 7552 89
all 7553
imp 7554 89
+ 7543 5
= 780 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 89
imp 7555 7561
imp 7562 89
imp 7563 104
imp 7551 7564
all 7565
all 7566
= 1453 519
imp 7568 89
all 7569
imp 7570 89
imp 7571 89
imp 517 7572
imp 7573 89
= 1453 674
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 673 7579
imp 7580 89
imp 7581 104
imp 7574 7582
all 7583
all 7584
all 7585
spec 687 252 1905
spec 7586 127 7587
spec 7567 17 7588
spec 7536 1 7589
spec 7506 5 7590
= 619 252
imp 7592 89
all 7593
imp 7594 89
imp 7477 7504
imp 7595 7596
imp 740 6937
all 7598
spec 7599 17 1905
spec 7597 1 7600
mp 3869 7601 1905
mp 7431 7602 1905
mp 5871 7591 7603
mp 6038 7604 1905
subst 7477 1 5 7605 1905
mp 7462 1905 7606
intro 7607
gen 7608
mp 7433 7450 7609
intro 7610
dne 7611
intro 7612
intro 7613
intro 7614
gen 7615
gen 7616
gen 7617
gen 7618
gen 7619
gen 7620
gen 7621
mp 814 7416 7622
intro 7623
imp 421 341
imp 302 7625
all 7626
+ 252 17
+ 7628 1
= 7629 5
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 7627 7634
imp 7635 89
imp 7636 89
imp 302 7637
imp 7638 89
imp 7639 89
all 7640
+ 569 112
+ 7642 1
= 7643 5
imp 7644 89
all 7645
imp 7646 89
imp 7647 89
imp 344 7648
imp 7649 89
imp 7650 89
imp 302 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
spec 354 113 1905
spec 7656 5 7657
imp 789 251
imp 1066 7659
all 7660
all 7661
imp 7662 89
imp 1136 7663
imp 7664 89
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
all 7669
imp 7670 89
imp 756 707
imp 740 7672
all 7673
all 7674
imp 7675 89
all 7676
imp 3657 341
imp 302 7678
all 7679
imp 789 707
imp 1066 7681
all 7682
all 7683
imp 7684 89
all 7685
imp 7686 89
imp 2052 7687
imp 7680 7688
imp 302 7689
imp 6936 707
imp 568 7691
all 7692
all 7693
imp 7694 89
all 7695
imp 7696 89
imp 2098 7697
imp 344 7698
imp 302 7699
all 7700
= 1306 578
imp 7702 89
all 7703
imp 7704 89
imp 7705 89
imp 575 7706
imp 7707 89
imp 7708 707
imp 568 7709
all 7710
all 7711
imp 7712 89
all 7713
imp 7714 89
imp 2183 7715
imp 344 7716
imp 302 7717
all 7718
all 7719
spec 720 127 1905
spec 7720 112 7721
spec 7701 17 7722
spec 7690 1 7723
mp 302 7724 1905
mp 7627 7725 1905
= 1285 7628
imp 7727 89
all 7728
imp 7729 89
= 1341 7642
imp 7731 89
all 7732
imp 7733 89
imp 7647 2052
imp 7734 7735
spec 2281 5301 2282
spec 7736 1 7737
= 5301 5301
spec 7728 5 1905
refl 5301
law 7741
mp 7739 7740 7742
intro 7743
mp 7730 7738 7744
mp 7633 7745 1905
mp 2272 7726 7746
imp 6936 251
imp 1205 7748
all 7749
all 7750
imp 7751 89
imp 3408 7752
imp 7753 89
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
all 7758
imp 7759 89
* 620 112
s 7761
= 619 7762
imp 7763 89
all 7764
imp 7765 89
* 1 7762
+ 7767 127
= 5 7768
imp 7769 89
all 7770
imp 7771 89
imp 7772 89
imp 7766 7773
imp 7774 89
= 127 6568
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 6566 7780
imp 7781 89
= 112 6568
imp 7783 89
all 7784
imp 7785 89
imp 7786 89
imp 6566 7787
imp 7788 89
imp 7782 7789
imp 1066 7790
all 7791
all 7792
imp 7793 89
imp 7775 7794
imp 7795 89
imp 7796 89
all 7797
imp 3657 473
imp 302 7799
all 7800
= 8 569
imp 7802 89
all 7803
imp 7804 89
imp 7805 554
imp 302 7806
all 7807
* 846 127
s 7809
= 169 7810
imp 7811 89
all 7812
imp 7813 89
* 1 7810
+ 7815 17
= 5 7816
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 7814 7821
imp 7822 89
= 252 578
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
imp 575 7828
imp 7829 89
imp 7830 592
imp 1205 7831
all 7832
all 7833
imp 7834 89
imp 7823 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 337 7840
imp 7808 7841
imp 550 7842
imp 337 425
imp 302 7844
all 7845
= 5 6031
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
imp 6030 7851
imp 7852 89
= 569 749
imp 7854 89
all 7855
imp 7856 89
imp 7857 89
imp 746 7858
imp 7859 89
= 112 749
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
imp 746 7865
imp 7866 89
imp 7860 7867
imp 568 7868
all 7869
all 7870
imp 7871 89
imp 7853 7872
imp 7873 89
imp 7874 89
all 7875
imp 7876 89
imp 421 7877
imp 7846 7878
imp 417 7879
all 7880
spec 608 1 1905
spec 607 5 7882
spec 7881 112 7883
spec 7843 17 7884
mp 298 7885 1905
mp 7801 7886 1905
= 7643 17
imp 7888 89
all 7889
imp 7890 89
= 113 7642
imp 7892 89
all 7893
imp 7894 89
+ 576 127
= 128 7896
imp 7897 89
all 7898
imp 7899 89
+ 7896 1
= 7901 5
imp 7902 89
all 7903
imp 7904 89
imp 7905 692
imp 7900 7906
spec 6329 7628 6330
spec 7907 5 7908
+ 17 252
= 7910 7628
spec 7893 252 1905
spec 5249 252 5250
mp 7911 7912 7913
intro 7914
mp 7895 7909 7915
mp 7891 7916 1905
mp 117 7887 7917
imp 6959 251
imp 2483 7919
all 7920
all 7921
imp 7922 89
imp 4027 7923
imp 7924 89
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
all 7929
imp 7930 89
spec 7929 1 1905
imp 789 7789
imp 1066 7933
all 7934
all 7935
imp 7936 89
imp 7775 7937
imp 7938 89
spec 7755 17 1905
mp 7775 1905 1905
= 252 6858
imp 7942 89
all 7943
imp 7944 89
imp 7945 89
imp 6856 7946
imp 7947 89
= 127 6858
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
imp 6856 7953
imp 7954 89
imp 7948 7955
imp 5917 7956
= 252 749
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 746 7962
imp 7963 89
imp 7860 7964
imp 2483 7965
all 7966
spec 7967 5 1905
spec 7957 1 7968
mp 1066 7969 1905
* 356 780
s 7971
= 7 7972
imp 7973 89
all 7974
imp 7975 89
* 1 7972
+ 7977 5
= 1453 7978
imp 7979 89
all 7980
imp 7981 89
imp 7982 89
imp 7976 7983
imp 7984 89
imp 7985 7948
imp 5917 7986
imp 6959 7860
imp 2483 7988
all 7989
spec 7990 5 1905
spec 7987 1 7991
mp 1066 7992 1905
mp 789 7993 1905
mp 7782 7970 7994
intro 7995
intro 7996
gen 7997
gen 7998
mp 7936 7941 7999
intro 8000
mp 7939 7940 8001
intro 8002
mp 7757 7932 8003
intro 8004
intro 8005
mp 7793 1905 1905
intro 8007
intro 8008
mp 7795 1905 8009
intro 8010
dne 8011
mp 7793 8006 8012
intro 8013
intro 7941
intro 8015
mp 7795 1905 8016
intro 8017
dne 8018
mp 7775 8014 8019
intro 8020
mp 7796 8021 1905
mp 7931 1905 8022
intro 8023
gen 8024
mp 7798 7918 8025
intro 8026
dne 8027
mp 7760 1905 8028
intro 8029
gen 8030
mp 7677 7747 8031
intro 8032
dne 8033
intro 8034
mp 7633 1905 1905
intro 8036
intro 8037
mp 7635 1905 8038
intro 8039
dne 8040
mp 7633 8035 8041
intro 8042
mp 7627 1905 1905
intro 8044
intro 8045
mp 7635 1905 8046
intro 8047
dne 8048
mp 7627 8043 8049
intro 8050
mp 7636 1905 1905
intro 8052
intro 8053
mp 7638 1905 8054
intro 8055
dne 8056
mp 7636 8051 8057
intro 8058
mp 302 1905 1905
intro 8060
intro 8061
mp 7638 1905 8062
intro 8063
dne 8064
mp 302 8059 8065
intro 8066
mp 7639 8067 1905
mp 7671 1905 8068
intro 8069
gen 8070
mp 7641 7658 8071
intro 8072
dne 8073
gen 8074
gen 8075
gen 8076
gen 8077
mp 773 7624 8078
intro 8079
imp 756 7789
imp 3451 8081
all 8082
all 8083
imp 8084 89
all 8085
imp 8086 89
imp 337 8087
all 8088
= 25 17
imp 8090 89
all 8091
imp 8092 89
spec 8088 5 1905
spec 92 5 1905
mp 8093 8094 8095
intro 8096
= 169 618
imp 8098 89
all 8099
imp 8100 89
imp 8101 8081
all 8102
all 8103
imp 8104 89
all 8105
imp 8106 89
imp 480 8107
imp 8088 8108
all 8109
= 2 17
imp 8111 89
all 8112
imp 8113 89
imp 236 708
all 8115
all 8116
imp 8117 89
all 8118
imp 8119 89
imp 8114 8120
ind 8088
= 0 244
imp 8123 89
all 8124
imp 8125 89
imp 8126 89
imp 242 8127
imp 8128 89
imp 6575 8129
imp 236 8130
all 8131
all 8132
spec 8118 0 1905
= 722 0
imp 8135 89
all 8136
imp 8137 89
imp 97 3832
imp 8138 8139
spec 4182 0 4183
spec 8140 5 8141
mp 236 8142 1905
mp 8114 8143 4198
mp 4172 4173 8144
intro 8145
dne 8146
intro 8147
intro 8148
gen 8149
gen 8150
mp 8133 8134 8151
intro 8152
intro 8153
mp 8121 8122 8154
mp 337 1905 1905
= 169 620
imp 8157 89
all 8158
imp 8159 89
imp 789 592
imp 8160 8161
all 8162
all 8163
imp 8164 89
all 8165
imp 8166 89
imp 6865 89
all 8168
imp 756 89
all 8170
imp 8171 89
= 780 244
imp 8173 89
all 8174
imp 8175 89
imp 8176 89
imp 242 8177
imp 8178 89
imp 8179 89
all 8180
imp 8181 89
all 8182
spec 393 252 1905
spec 8183 127 8184
spec 8172 5 8185
imp 6936 7867
imp 850 8187
all 8188
all 8189
imp 8190 89
all 8191
imp 8192 89
* 618 252
s 8194
= 169 8195
imp 8196 89
all 8197
imp 8198 89
* 1 8195
+ 8200 17
= 5 8201
imp 8202 89
all 8203
imp 8204 89
imp 8205 89
imp 8199 8206
imp 8207 89
imp 7964 7867
imp 740 8209
all 8210
all 8211
imp 8212 89
imp 8208 8213
imp 8214 89
imp 8215 89
all 8216
= 59 569
imp 8218 89
all 8219
imp 8220 89
imp 3657 8221
imp 302 8222
all 8223
* 620 569
s 8225
= 169 8226
imp 8227 89
all 8228
imp 8229 89
* 1 8226
+ 8231 17
= 5 8232
imp 8233 89
all 8234
imp 8235 89
imp 8236 89
imp 8230 8237
imp 8238 89
= 569 782
imp 8240 89
all 8241
imp 8242 89
imp 8243 89
imp 779 8244
imp 8245 89
= 112 782
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
imp 779 8251
imp 8252 89
imp 8246 8253
imp 1066 8254
all 8255
all 8256
imp 8257 89
imp 8239 8258
imp 8259 89
imp 8260 89
all 8261
imp 8262 89
imp 3657 8263
imp 8224 8264
imp 1266 8265
= 289 569
imp 8267 89
all 8268
imp 8269 89
= 59 576
imp 8271 89
all 8272
imp 8273 89
imp 337 8274
imp 302 8275
all 8276
= 5 7455
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 7454 8282
imp 8283 89
= 576 6929
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 6927 8289
imp 8290 89
= 112 6929
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 6927 8296
imp 8297 89
imp 8291 8298
imp 568 8299
all 8300
all 8301
imp 8302 89
imp 8284 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 7805 8308
imp 8277 8309
imp 8270 8310
all 8311
= 747 578
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 575 8317
imp 8318 89
imp 8319 592
imp 568 8320
all 8321
all 8322
imp 8323 89
imp 564 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 337 8329
imp 557 8330
imp 550 8331
all 8332
all 8333
spec 608 5 1905
spec 8334 112 8335
spec 8312 17 8336
spec 8266 1 8337
mp 417 8338 1905
= 8 576
imp 8340 89
all 8341
imp 8342 89
imp 8343 8221
imp 302 8344
spec 8345 1 1905
mp 302 8346 1905
= 128 569
imp 8348 89
all 8349
imp 8350 89
= 25 252
imp 8352 89
all 8353
imp 8354 89
imp 2272 108
imp 8355 8356
spec 125 1 1905
spec 124 112 8358
spec 8357 252 8359
mp 421 8360 1905
mp 8351 8361 1905
mp 7805 8347 8362
intro 8363
intro 8364
gen 8365
mp 428 8339 8366
= 1616 127
imp 8368 89
all 8369
imp 8370 89
imp 2183 108
imp 7076 8372
spec 124 569 8358
spec 8373 112 8374
* 618 576
s 8376
= 7 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 5
= 747 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 8 747
imp 8391 89
all 8392
imp 8393 89
imp 8390 8394
= 8 780
imp 8396 89
all 8397
imp 8398 89
imp 789 8399
all 8400
= 8 1453
imp 8402 89
all 8403
imp 8404 89
imp 7443 8405
all 8406
all 8407
spec 613 569 1905
spec 8408 252 8409
spec 8401 17 8410
spec 8395 1 8411
mp 6865 8412 1905
mp 8343 8375 8413
mp 8371 8414 1905
mp 421 8367 8415
imp 6959 8253
imp 2629 8417
all 8418
all 8419
imp 8420 89
all 8421
imp 8422 89
spec 8421 1 1905
= 5 252
imp 8425 89
= 722 576
imp 8427 89
all 8428
imp 8429 89
= 569 7556
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 7555 8435
imp 8436 89
= 127 7556
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 7555 8442
imp 8443 89
imp 8437 8444
imp 8430 8445
= 252 6929
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 6927 8451
imp 8452 89
imp 8291 8453
imp 1205 8454
all 8455
spec 8456 5 1905
spec 8446 1 8457
mp 740 8458 1905
* 356 1453
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 1306 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8474 8437
imp 8430 8475
imp 6983 8291
imp 1205 8477
all 8478
spec 8479 5 1905
spec 8476 1 8480
mp 740 8481 1905
mp 6936 8482 1905
mp 7964 8459 8483
intro 8484
= 25 569
imp 8486 89
all 8487
imp 8488 89
spec 7079 252 7080
spec 7082 252 7083
mp 850 8491 1905
mp 8489 8490 8492
mp 8426 8493 1905
mp 740 8485 8494
mp 7867 1905 8495
intro 8496
* 6 747
s 8498
= 169 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 17
= 127 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
subst 2745 5 252 1905 2765
* 846 780
s 8514
= 7 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 5
= 1453 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
* 2487 747
s 8529
= 7 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 5
= 127 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
= 619 8515
imp 8544 89
all 8545
imp 8546 89
+ 8520 127
= 1453 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8547 8553
imp 8554 89
* 2487 1453
s 8556
= 3152 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 252
= 1306 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
= 7 8557
imp 8571 89
all 8572
imp 8573 89
+ 8562 5
= 1306 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 3069
imp 8570 8583
* 2817 1306
s 8585
= 169 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 17
= 1533 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
= 7 8586
imp 8600 89
all 8601
imp 8602 89
+ 8591 5
= 1533 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 104
imp 8599 8612
all 8613
* 356 1533
s 8615
= 169 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 17
= 1626 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
= 7 8616
imp 8630 89
all 8631
imp 8632 89
+ 8621 5
= 1626 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8633 8639
imp 8640 89
imp 8641 104
imp 8629 8642
all 8643
all 8644
= 1735 519
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 517 8650
imp 8651 89
= 1735 674
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 673 8657
imp 8658 89
imp 8659 104
imp 8652 8660
all 8661
all 8662
all 8663
spec 687 780 1905
spec 8664 747 8665
spec 8645 252 8666
spec 8614 112 8667
spec 8584 1 8668
mp 8555 8669 1905
mp 8528 8670 1905
subst 8543 112 1 8671 1905
intro 8672
* 6 1453
s 8674
= 169 8675
imp 8676 89
all 8677
imp 8678 89
* 1 8675
+ 8680 17
= 1306 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
= 1 569
refl 252
law 8690
subst 8689 252 5 8513 8691
subst 8688 5 252 8692 1905
mp 8528 8673 8693
subst 8512 252 5 8513 8694
mp 7867 1905 8695
intro 8696
mp 8426 8497 8697
intro 8698
dne 8699
intro 8700
intro 8701
gen 8702
gen 8703
mp 8190 8424 8704
intro 8705
intro 8706
mp 8212 1905 1905
intro 8708
intro 8709
mp 8214 1905 8710
intro 8711
dne 8712
mp 8212 8707 8713
intro 8714
mp 8208 1905 1905
intro 8716
intro 8717
mp 8214 1905 8718
intro 8719
dne 8720
mp 8208 8715 8721
intro 8722
mp 8215 8723 1905
mp 8423 1905 8724
intro 8725
gen 8726
mp 8217 8416 8727
intro 8728
dne 8729
mp 8193 1905 8730
intro 8731
gen 8732
mp 8169 8186 8733
intro 8734
dne 8735
mp 8167 1905 8736
intro 8737
gen 8738
mp 8086 8156 8739
intro 8740
dne 8741
intro 8742
= 25 168
imp 8744 89
all 8745
imp 8746 89
imp 186 108
imp 8747 8748
spec 124 193 8358
spec 8749 17 8750
spec 102 1 1905
mp 102 8751 8752
mp 480 8753 1905
mp 337 8743 8754
intro 8755
intro 8756
gen 8757
mp 8110 8155 8758
mp 8089 8097 8759
intro 8760
intro 8761
intro 8762
gen 8763
gen 8764
gen 8765
gen 8766
mp 721 8080 8767
intro 8768
+ 527 5
= 8770 252
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 673 8775
imp 8776 89
+ 527 17
= 8778 252
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 517 8783
imp 8784 89
= 722 8195
imp 8786 89
all 8787
imp 8788 89
* 8195 1
+ 8790 112
= 8791 569
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8789 8796
imp 8797 89
= 7 8195
imp 8799 89
all 8800
imp 8801 89
+ 8790 5
= 8803 569
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8802 8808
imp 8809 89
imp 8810 2740
imp 8798 8811
* 8226 1
+ 8813 17
= 8814 576
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8230 8819
imp 8820 89
= 7 8226
imp 8822 89
all 8823
imp 8824 89
+ 8813 5
= 8826 576
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
imp 8833 104
imp 8821 8834
all 8835
= 644 747
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 643 8841
imp 8842 89
= 362 747
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 360 8848
imp 8849 89
imp 8850 104
imp 8843 8851
all 8852
all 8853
spec 663 127 1905
spec 8854 237 8855
spec 8836 5 8856
spec 8812 1 8857
+ 8200 5
= 569 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8802 8864
imp 8865 89
imp 8866 8810
* 571 1
+ 8868 5
= 8869 576
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 575 8874
imp 8875 89
imp 585 8876
all 8877
= 747 244
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 242 8883
imp 8884 89
= 376 747
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 242 8890
imp 8891 89
imp 8885 8892
all 8893
all 8894
spec 668 127 1905
spec 8895 112 8896
spec 8878 17 8897
spec 8867 5 8898
mp 526 8899 1905
mp 8785 8858 8900
spec 8867 1 8898
mp 681 8902 1905
mp 8777 8901 8903
intro 8904
intro 8905
gen 8906
gen 8907
gen 8908
gen 8909
gen 8910
mp 688 8769 8911
intro 8912
mp 242 1905 1905
intro 8914
intro 8915
mp 250 1905 8916
intro 8917
dne 8918
mp 242 1905 8919
mp 248 1905 1905
intro 8921
intro 8922
mp 250 1905 8923
intro 8924
dne 8925
spec 8780 1 1905
* 485 5
+ 8928 17
= 8929 1
= 1 252
refl 127
law 8932
subst 8931 127 244 1905 8933
= 8929 42
= 527 518
spec 66 238 1905
spec 8936 1 8937
refl 376
law 8939
subst 8935 375 243 8938 8940
subst 8930 244 127 8934 8941
mp 377 8927 8942
intro 8943
mp 8782 1905 8944
intro 8945
gen 8946
mp 247 8926 8947
intro 8948
dne 8949
mp 380 8920 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
mp 669 8913 8957
intro 8958
imp 630 89
all 8960
+ 625 17
= 626 8962
+ 1 127
= 8964 5248
= 127 112
imp 8965 8966
= 5227 13
= 252 5
imp 8968 8969
all 8970
spec 46 112 1905
spec 8971 17 8972
spec 8967 625 8973
+ 5728 127
= 8975 1
= 569 1
* 620 1
+ 8978 112
+ 5728 112
= 8979 8980
imp 337 2740
imp 121 8982
spec 214 5 1905
spec 8983 1 8984
= 722 620
imp 8986 89
all 8987
imp 8988 89
= 619 846
imp 8990 89
all 8991
imp 8992 89
+ 1086 112
= 8994 569
+ 8978 127
= 8996 569
imp 8997 204
imp 8995 8998
imp 8993 8999
= 3152 2487
imp 9001 89
all 9002
imp 9003 89
+ 1209 127
= 9005 576
* 846 1
+ 9007 252
= 9008 576
imp 9009 204
imp 9006 9010
imp 9004 9011
all 9012
= 4015 2817
imp 9014 89
all 9015
imp 9016 89
+ 2488 252
= 9018 747
* 2487 1
+ 9020 17
= 9021 747
imp 9022 204
imp 9019 9023
imp 9017 9024
all 9025
all 9026
= 619 2963
imp 9028 89
all 9029
imp 9030 89
+ 3006 112
= 9032 780
* 2817 1
+ 9034 17
= 9035 780
imp 9036 204
imp 9033 9037
imp 9031 9038
all 9039
all 9040
all 9041
= 626 1453
= 629 1453
imp 9044 204
imp 9043 9045
imp 624 9046
all 9047
all 9048
all 9049
all 9050
spec 638 252 1905
spec 9051 127 9052
spec 9042 17 9053
spec 9027 112 9054
spec 9013 1 9055
spec 9000 5 9056
mp 8989 9057 1905
mp 630 9058 1905
mp 627 9059 1905
mp 108 8985 9060
= 3152 846
imp 9062 89
all 9063
imp 9064 89
= 8975 569
= 8979 569
imp 9067 337
imp 9066 9068
imp 9065 9069
= 4015 2487
imp 9071 89
all 9072
imp 9073 89
+ 1209 252
= 9075 576
+ 9007 127
= 9077 576
imp 9078 204
imp 9076 9079
imp 9074 9080
all 9081
= 7142 2817
imp 9083 89
all 9084
imp 9085 89
+ 2488 569
= 9087 747
imp 9088 9023
imp 9086 9089
all 9090
all 9091
spec 9042 112 9053
spec 9092 17 9093
spec 9082 5 9094
spec 9070 1 9095
mp 624 9096 1905
mp 627 9097 1905
mp 630 9098 1905
mp 204 9061 9099
subst 2745 5 1 9100 2765
subst 2744 1 5 9101 2784
refl 8962
law 9103
subst 8981 5 1 9102 9104
= 1 8994
refl 629
law 9107
subst 9106 629 252 1905 9108
subst 8977 629 8962 9105 9109
subst 8976 252 8962 9110 1905
mp 8963 8974 9111
mp 5642 1905 9112
intro 9113
gen 9114
mp 8961 1905 9115
intro 9116
dne 9117
mp 37 1905 9118
intro 9119
gen 9120
mp 647 1905 9121
intro 9122
dne 9123
intro 9124
mp 655 1905 1905
intro 9126
intro 9127
mp 657 1905 9128
intro 9129
dne 9130
mp 655 9125 9131
intro 9132
mp 360 1905 1905
intro 9134
intro 9135
mp 657 1905 9136
intro 9137
dne 9138
mp 360 9133 9139
intro 9140
mp 658 9141 1905
intro 9142
mp 648 1905 1905
intro 9144
intro 9145
mp 650 1905 9146
intro 9147
dne 9148
mp 648 9143 9149
intro 9150
mp 643 1905 1905
intro 9152
intro 9153
mp 650 1905 9154
intro 9155
dne 9156
mp 643 9151 9157
intro 9158
mp 651 9159 1905
intro 9160
intro 9161
gen 9162
gen 9163
gen 9164
gen 9165
mp 664 8959 9166
intro 9167
s 8975
+ 9169 1
= 9170 8975
imp 9171 89
all 9172
imp 9173 89
spec 181 626 1905
+ 8994 1
= 9176 8975
imp 9177 89
all 9178
imp 9179 89
= 9170 8994
imp 9181 89
all 9182
imp 9183 89
+ 6076 252
s 9185
+ 9186 1
* 846 17
+ 9188 127
= 9187 9189
imp 9190 89
all 9191
imp 9192 89
+ 9189 1
= 9194 5
imp 9195 89
all 9196
imp 9197 89
= 9187 5
imp 9199 89
all 9200
imp 9201 89
imp 9198 9202
imp 9193 9203
* 2487 127
+ 9205 569
s 9206
+ 9207 1
= 9208 17
imp 9209 89
all 9210
imp 9211 89
= 9208 5
imp 9213 89
all 9214
imp 9215 89
imp 108 9216
imp 9212 9217
all 9218
s 626
spec 125 9220 1905
spec 9219 629 9221
spec 9204 626 9222
+ 5728 620
+ 9224 1
= 9225 8994
imp 9226 89
all 9227
imp 9228 89
= 9170 9224
imp 9230 89
all 9231
imp 9232 89
+ 6076 846
= 9187 9234
imp 9235 89
all 9236
imp 9237 89
+ 9234 1
= 9239 5
imp 9240 89
all 9241
imp 9242 89
imp 9243 9202
imp 9238 9244
+ 625 618
spec 9219 9246 9221
spec 9245 629 9247
+ 5728 618
+ 9249 1
= 9250 9224
imp 9251 89
all 9252
imp 9253 89
= 9170 9249
imp 9255 89
all 9256
imp 9257 89
+ 6076 620
= 9187 9259
imp 9260 89
all 9261
imp 9262 89
+ 9259 1
= 9264 5
imp 9265 89
all 9266
imp 9267 89
imp 9268 9202
imp 9263 9269
+ 625 356
spec 9219 9271 9221
spec 9270 9246 9272
= 9220 9271
= 9169 1
imp 9275 9202
spec 110 9220 1905
spec 9276 9271 9277
= 1 9249
addS 625 112
law 9280
refl 9271
law 9282
subst 9279 9271 9220 9281 9283
mp 9274 9278 9284
mp 9258 9273 9285
+ 5728 1
= 9287 5728
imp 9288 89
all 9289
imp 9290 89
+ 6076 1
= 9292 6076
imp 9293 89
all 9294
imp 9295 89
+ 6076 5
= 9264 9297
imp 9298 89
all 9299
imp 9300 89
imp 3997 9301
imp 9296 9302
+ 9205 1
= 9304 9205
imp 9305 89
all 9306
imp 9307 89
+ 9205 17
+ 9309 1
+ 9205 5
= 9310 9311
imp 9312 89
all 9313
imp 9314 89
imp 108 9315
imp 9308 9316
all 9317
+ 7256 1
= 9319 112
imp 9320 89
all 9321
imp 9322 89
+ 7256 17
+ 9324 1
= 9325 135
imp 9326 89
all 9327
imp 9328 89
imp 108 9329
imp 9323 9330
all 9331
all 9332
spec 144 625 1905
spec 9333 625 9334
spec 9318 356 9335
spec 9303 618 9336
spec 92 625 1905
mp 9291 9337 9338
mp 624 9339 1905
mp 9254 9286 9340
mp 9233 9248 9341
+ 1086 1
= 9343 8994
imp 9344 89
all 9345
imp 9346 89
= 9225 1086
imp 9348 89
all 9349
imp 9350 89
= 9239 9188
imp 9352 89
all 9353
imp 9354 89
+ 9188 1
= 9356 5
imp 9357 89
all 9358
imp 9359 89
imp 9360 9243
imp 9355 9361
+ 9205 2487
+ 9363 1
= 9364 17
imp 9365 89
all 9366
imp 9367 89
= 9364 5
imp 9369 89
all 9370
imp 9371 89
imp 108 9372
imp 9368 9373
all 9374
spec 125 9246 1905
spec 9375 628 9376
spec 9362 629 9377
* 620 168
+ 9379 1
= 9380 1086
imp 9381 89
all 9382
imp 9383 89
= 9225 9379
imp 9385 89
all 9386
imp 9387 89
* 846 356
= 9239 9389
imp 9390 89
all 9391
imp 9392 89
+ 9389 1
= 9394 5
imp 9395 89
all 9396
imp 9397 89
imp 9398 9243
imp 9393 9399
* 618 6
spec 9375 9401 9376
spec 9400 628 9402
= 9246 9401
= 9224 1
imp 9405 9243
spec 110 9246 1905
spec 9406 9401 9407
= 1 9379
mulS 618 5
law 9410
refl 9401
law 9412
subst 9409 9401 9246 9411 9413
mp 9404 9408 9414
mp 9388 9403 9415
= 9394 1209
imp 9417 89
all 9418
imp 9419 89
imp 3832 9420
imp 6075 9421
= 7142 2487
imp 9423 89
all 9424
imp 9425 89
* 2487 17
+ 9427 1
= 9428 2488
imp 9429 89
all 9430
imp 9431 89
imp 108 9432
imp 9426 9433
all 9434
= 7155 112
imp 9436 89
all 9437
imp 9438 89
* 2817 17
+ 9440 1
= 9441 148
imp 9442 89
all 9443
imp 9444 89
imp 108 9445
imp 9439 9446
all 9447
all 9448
spec 157 618 1905
spec 9449 618 9450
spec 9435 6 9451
spec 9422 1 9452
mp 6071 9453 6109
mp 186 9454 1905
mp 9384 9416 9455
mp 9351 9378 9456
= 629 629
spec 9345 17 1905
mp 9458 9459 9108
intro 9460
mp 9347 9457 9461
mp 9229 9342 9462
mp 9184 9223 9463
= 629 626
= 8994 1
imp 9466 9198
spec 110 629 1905
spec 9467 626 9468
= 1 8975
refl 626
law 9471
subst 9470 626 252 1905 9472
subst 9466 252 626 9473 1905
mp 9465 9469 9474
mp 9180 9464 9475
mp 9174 9175 9476
intro 9477
mp 186 9478 6406
intro 9479
dne 9480
intro 9481
intro 9482
intro 9483
gen 9484
gen 9485
gen 9486
gen 9487
gen 9488
gen 9489
mp 639 9168 9490
intro 9491
imp 2744 89
spec 210 1 1905
spec 209 5 9494
imp 345 337
spec 206 5 1905
spec 9496 1 9497
mp 200 9498 1905
mp 204 9495 9499
subst 2744 1 5 1905 2784
mp 104 2743 9501
mp 108 1905 9502
intro 9503
mp 9493 9500 9504
intro 9505
gen 9506
gen 9507
mp 617 9492 9508
intro 9509
+ 5 243
= 9511 127
spec 8353 243 1905
* 5 485
+ 17 9514
= 9515 1
= 25 42
spec 15 5 1905
spec 9517 243 9518
subst 9516 244 127 8934 9519
mp 9512 9513 9520
intro 9521
mp 8355 1905 9522
intro 9523
gen 9524
mp 247 8926 9525
intro 9526
dne 9527
intro 9528
gen 9529
gen 9530
gen 9531
gen 9532
mp 614 9510 9533
intro 9534
* 6 252
s 9536
* 9537 1
* 8195 17
s 9539
= 9538 9540
imp 9541 89
all 9542
imp 9543 89
imp 950 9544
all 9545
imp 9546 89
all 9547
imp 204 425
imp 302 9549
all 9550
* 6 569
s 9552
* 9553 1
* 6852 17
s 9555
= 9554 9556
imp 9557 89
all 9558
imp 9559 89
imp 480 9560
all 9561
imp 9562 89
all 9563
imp 9564 89
imp 9551 9565
imp 417 9566
spec 499 17 1905
spec 9567 5 9568
mp 550 9569 1905
mp 557 9570 1905
+ 8200 112
= 5 9572
imp 9573 89
all 9574
imp 9575 89
imp 9576 89
imp 8789 9577
imp 9578 89
imp 756 7867
imp 740 9580
all 9581
all 9582
imp 9583 89
imp 9579 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
s 8928
* 484 252
+ 9591 17
* 9590 9592
+ 252 9593
= 9594 519
imp 9595 89
all 9596
imp 9597 89
imp 9598 89
imp 517 9599
imp 9600 89
* 8226 112
s 9602
* 8225 576
+ 9604 127
* 9603 9605
+ 576 9606
= 9607 578
imp 9608 89
all 9609
imp 9610 89
imp 9611 89
imp 575 9612
imp 9613 89
imp 585 9614
imp 568 9615
all 9616
all 9617
imp 9618 89
imp 9601 9619
imp 9620 89
s 375
* 237 127
+ 9623 5
* 9622 9624
+ 127 9625
spec 9587 9626 1905
= 25 484
imp 9628 89
all 9629
imp 9630 89
imp 121 3979
spec 175 5 1905
spec 9632 237 9633
= 128 484
imp 9635 89
all 9636
imp 9637 89
= 25 127
imp 9639 89
all 9640
imp 9641 89
= 113 252
imp 9643 89
all 9644
imp 9645 89
imp 2272 121
imp 9646 9647
imp 108 692
imp 4014 9649
all 9650
spec 125 5 1905
spec 9651 112 9652
spec 9648 237 9653
mp 9642 9654 1905
+ 6750 1
= 9656 484
imp 9657 89
all 9658
imp 9659 89
= 128 6750
imp 9661 89
all 9662
imp 9663 89
* 51 252
= 1285 9665
imp 9666 89
all 9667
imp 9668 89
+ 9665 1
= 9670 5
imp 9671 89
all 9672
imp 9673 89
imp 9674 2272
imp 9669 9675
spec 3064 6204 3065
spec 9676 237 9677
= 112 6204
spec 3070 6204 3071
= 1 6750
spec 56 112 1905
refl 6204
law 9683
subst 9681 6204 112 9682 9684
mp 9679 9680 9685
mp 9664 9678 9686
= 289 356
imp 9688 89
all 9689
imp 9690 89
= 289 618
imp 9692 89
all 9693
imp 9694 89
= 9670 625
imp 9696 89
all 9697
imp 9698 89
imp 2272 9699
imp 9695 9700
= 289 620
imp 9702 89
all 9703
imp 9704 89
+ 5814 1
= 9706 1086
imp 9707 89
all 9708
imp 9709 89
imp 108 9710
imp 9705 9711
all 9712
= 9706 148
imp 9714 89
all 9715
imp 9716 89
imp 108 9717
imp 550 9718
all 9719
all 9720
spec 157 51 1905
spec 9721 168 9722
spec 9713 112 9723
spec 9701 112 9724
spec 293 17 1905
mp 9691 9725 9726
spec 92 112 1905
mp 2336 9727 9728
mp 9660 9687 9729
mp 9638 9655 9730
mp 9631 9634 9731
mp 517 1905 9732
* 1 9624
+ 9734 127
* 9735 238
+ 9736 5
= 9626 9737
spec 9596 9735 1905
s 527
* 9740 9592
+ 252 9741
* 1 9592
+ 9743 252
* 9744 485
+ 9745 17
= 9742 9746
s 8790
* 8194 569
+ 9749 5
* 9748 9750
+ 569 9751
* 1 9750
+ 9753 569
* 9754 8195
+ 9755 5
= 9752 9756
all 9757
s 8813
* 8225 17
+ 9760 5
* 9759 9761
+ 17 9762
* 1 9761
+ 9764 17
* 9765 8226
+ 9766 5
= 9763 9767
all 9768
all 9769
spec 512 237 1905
spec 9770 127 9771
spec 9758 5 9772
spec 9747 1 9773
mp 9738 9739 9774
intro 9775
mp 9598 9733 9776
intro 9777
mp 9601 1905 9778
= 8868 9606
imp 9780 89
all 9781
imp 9782 89
* 7418 1
= 9784 5
imp 9785 89
all 9786
imp 9787 89
+ 747 5
= 9789 7455
imp 9790 89
all 9791
imp 9792 89
imp 9793 89
imp 7454 9794
imp 9795 89
imp 9788 9796
imp 7462 9797
+ 9749 112
* 9540 9799
= 169 7464
imp 9801 89
all 9802
imp 9803 89
+ 7469 17
= 780 9805
imp 9806 89
all 9807
imp 9808 89
imp 9809 89
imp 9804 9810
imp 9811 89
* 7464 1
= 9813 5
imp 9814 89
all 9815
imp 9816 89
+ 780 5
= 9818 9805
imp 9819 89
all 9820
imp 9821 89
imp 9822 89
imp 9804 9823
imp 9824 89
imp 9817 9825
imp 9812 9826
all 9827
= 169 7972
imp 9829 89
all 9830
imp 9831 89
+ 7977 17
= 1453 9833
imp 9834 89
all 9835
imp 9836 89
imp 9837 89
imp 9832 9838
imp 9839 89
* 7972 1
= 9841 5
imp 9842 89
all 9843
imp 9844 89
+ 1453 5
= 9846 9833
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9832 9851
imp 9852 89
imp 9845 9853
imp 9840 9854
all 9855
all 9856
= 1306 519
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 517 9862
imp 9863 89
+ 1306 5
= 9865 519
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 517 9870
imp 9871 89
imp 531 9872
imp 9864 9873
all 9874
all 9875
all 9876
spec 545 569 1905
spec 9877 252 9878
spec 9857 5 9879
spec 9828 1 9880
spec 9798 9800 9881
mp 585 9882 1905
= 8868 9603
imp 9884 89
all 9885
imp 9886 89
* 846 576
s 9888
* 9889 127
s 9890
= 9784 9891
imp 9892 89
all 9893
imp 9894 89
* 9891 5
= 9784 9896
imp 9897 89
all 9898
imp 9899 89
imp 9895 9900
= 9813 17
imp 9902 89
all 9903
imp 9904 89
= 9813 69
imp 9906 89
all 9907
imp 9908 89
imp 9905 9909
all 9910
spec 322 9537 1905
spec 9911 9540 9912
spec 9901 9799 9913
* 6 576
s 9915
* 9916 1
= 9917 9891
imp 9918 89
all 9919
imp 9920 89
imp 1340 9921
spec 9922 5 1905
mp 568 9923 1905
mp 9887 9914 9924
mp 9783 9883 9925
intro 9926
intro 9927
gen 9928
gen 9929
mp 9618 9779 9930
intro 9931
mp 9621 9627 9932
intro 9933
mp 9589 1905 9934
intro 9935
gen 9936
mp 9548 9571 9937
intro 9938
dne 9939
intro 9940
intro 9941
intro 9942
gen 9943
gen 9944
gen 9945
gen 9946
mp 609 9535 9947
intro 9948
mp 517 1905 1905
intro 9950
intro 9951
mp 525 1905 9952
intro 9953
dne 9954
mp 517 1905 9955
mp 523 1905 1905
intro 9957
intro 9958
mp 525 1905 9959
intro 9960
dne 9961
+ 569 17
= 9963 9572
imp 9964 89
all 9965
imp 9966 89
= 8790 17
imp 9968 89
all 9969
+ 576 112
+ 8231 127
= 9971 9972
imp 9973 89
all 9974
imp 9975 89
* 8 8195
+ 9977 112
= 9963 9978
spec 9974 8 1905
* 18 8226
+ 9981 127
= 5248 9982
* 5 8195
+ 9984 112
= 1 576
refl 569
law 9987
subst 9986 569 9985 1905 9988
* 17 8226
+ 9990 127
+ 9991 1
= 9992 9982
* 8226 5
= 1 9994
refl 8790
law 9996
subst 9995 8790 17 1905 9997
subst 3255 17 8790 9998 3257
+ 9991 9994
= 10000 1
* 127 252
* 1 10002
* 5 10002
+ 253 112
+ 10004 10005
+ 5 10006
+ 2810 10007
+ 10003 10008
+ 1 10009
= 1 9982
= 9982 1
+ 10004 253
+ 5 10013
+ 2810 10014
+ 10003 10015
+ 1 10016
+ 10017 112
* 252 569
* 5 10019
* 17 10019
+ 10021 5643
+ 17 10022
+ 992 10023
+ 10020 10024
+ 5 10025
+ 10026 127
= 10027 1
+ 10016 112
+ 1 10029
+ 10025 127
+ 5 10031
= 10032 8
= 10031 1
+ 10015 112
+ 10003 10035
+ 10024 127
+ 10020 10037
+ 10020 1
= 10038 10039
= 10037 1
+ 10014 112
+ 2810 10042
+ 10023 127
+ 992 10044
= 10045 3075
= 10044 1
+ 10013 112
+ 5 10048
+ 10022 127
+ 17 10050
= 10051 25
+ 10022 1
+ 5643 1
+ 10021 10054
= 10053 10055
* 569 576
* 112 10057
+ 10058 5
+ 10059 1
+ 10058 8
= 10060 10061
all 10062
spec 23 10004 1905
spec 10063 253 10064
spec 10056 112 10065
refl 10049
law 10067
subst 10052 10048 10006 10066 10068
+ 10023 1
+ 17 10053
= 10070 10071
+ 112 8
= 159 10073
all 10074
spec 23 5 1905
spec 10075 10013 10076
spec 10072 112 10077
subst 10047 10049 10007 10069 10078
refl 10043
law 10080
subst 10046 10042 10007 10079 10081
+ 10024 1
+ 992 10070
= 10083 10084
+ 3042 5
+ 10086 1
+ 3042 8
= 10087 10088
all 10089
spec 23 2810 1905
spec 10090 10014 10091
spec 10085 112 10092
subst 10041 10043 10008 10082 10093
refl 10036
law 10095
subst 10040 10035 10008 10094 10096
+ 10025 1
+ 10020 10083
= 10098 10099
* 17 10057
+ 10101 5
+ 10102 1
+ 10101 8
= 10103 10104
all 10105
spec 23 10003 1905
spec 10106 10015 10107
spec 10100 112 10108
subst 10034 10036 10009 10097 10109
refl 10030
law 10111
subst 10033 10029 10009 10110 10112
+ 10026 1
+ 5 10098
= 10114 10115
spec 23 1 1905
spec 22 10016 10117
spec 10116 112 10118
subst 10028 10030 10010 10113 10119
= 9982 8964
= 9981 1
+ 10002 252
+ 51 10123
* 13 10124
+ 5 17
+ 10019 569
+ 51 10127
* 10126 10128
= 10129 1
+ 10003 2810
+ 1 10131
+ 10132 10014
+ 10020 992
+ 5 10134
+ 10135 10023
= 10136 1
+ 10131 10014
+ 1 10138
+ 10134 10023
+ 5 10140
= 10141 8
+ 10134 1
+ 10020 3075
= 10143 10144
spec 10106 2810 10107
spec 10145 10014 10146
refl 10139
law 10148
subst 10142 10138 10016 10147 10149
+ 10135 1
+ 5 10143
= 10151 10152
spec 22 10131 10117
spec 10153 10014 10154
subst 10137 10139 10017 10150 10155
* 1 10124
* 5 10124
+ 10157 10158
* 5 10128
* 17 10128
+ 10160 10161
= 10162 1
+ 10132 10158
+ 10135 10161
= 10165 10151
= 10161 1
* 5 51
* 5 10123
+ 10168 10169
* 17 51
* 17 10127
+ 10171 10172
= 10173 1
+ 5 10169
+ 17 10172
= 10176 25
+ 10019 1
* 17 10178
+ 10021 70
= 10179 10180
* 112 8
+ 148 311
= 10182 10183
all 10184
spec 74 5 1905
spec 10185 10002 10186
spec 10181 252 10187
refl 10175
law 10189
subst 10177 10169 10013 10188 10190
+ 1 10172
= 10173 10192
refl 10170
law 10194
subst 10193 10168 5 4988 10195
subst 10174 10175 10014 10191 10196
* 17 289
+ 10171 70
= 10198 10199
spec 10185 51 10186
spec 10200 10123 10201
subst 10167 10170 10014 10197 10202
refl 10164
law 10204
subst 10166 10158 10014 10203 10205
+ 1 10161
= 10162 10207
= 10160 1
* 1 10123
+ 52 10210
* 5 10127
+ 10168 10212
= 10213 1
+ 1 10210
+ 5 10212
= 10216 8
* 5 10178
+ 10020 59
= 10218 10219
spec 74 1 1905
spec 73 10002 10221
spec 10220 252 10222
refl 10215
law 10224
subst 10217 10210 10131 10223 10225
+ 1 10212
= 10213 10227
spec 53 1 1905
refl 10211
law 10230
subst 10228 52 1 10229 10231
subst 10214 10215 10132 10226 10232
* 5 289
+ 10168 59
= 10234 10235
spec 73 51 10221
spec 10236 10123 10237
subst 10209 10211 10132 10233 10238
refl 10159
law 10240
subst 10208 10157 10132 10239 10241
subst 10163 10164 10133 10206 10242
* 10126 1
+ 59 70
= 10244 10245
spec 80 1 1905
spec 79 5 10247
spec 10246 10124 10248
subst 10130 10159 10133 10243 10249
subst 10130 10133 10017 10156 10250
* 13 8195
* 10126 8226
= 10253 10244
= 8226 1
+ 10123 51
+ 10127 51
= 10257 1
+ 51 252
+ 10002 10259
+ 10019 289
+ 51 10178
= 10261 10262
+ 10057 8
+ 10057 1
+ 5 10265
= 10264 10266
all 10267
spec 34 10002 1905
spec 10268 51 10269
spec 10263 252 10270
+ 10002 5291
+ 569 51
+ 10019 10273
= 10274 10178
+ 1 569
= 1341 10276
spec 15 252 1905
spec 10277 51 10278
refl 10272
law 10280
subst 10275 5291 10259 10279 10281
+ 10127 1
+ 10019 1341
= 10283 10284
+ 10057 5
+ 10286 1
= 10287 10264
all 10288
spec 23 10002 1905
spec 10289 252 10290
spec 10285 51 10291
subst 10258 10272 10260 10282 10292
subst 10258 10260 10124 10271 10293
s 10123
= 1 10257
+ 10123 0
s 10297
+ 10127 0
s 10299
= 10300 193
add0 10123
law 10302
refl 10298
law 10304
subst 10301 10297 10123 10303 10305
addS 10123 0
law 10307
subst 10258 10298 10295 10306 10308
refl 10256
law 10310
subst 10296 10256 10295 10309 10311
= 8226 193
= 8225 1
* 5277 252
* 10259 569
= 10316 1
+ 252 10002
spec 10277 10002 10278
+ 9665 10002
* 51 569
+ 10321 10019
+ 1 10019
= 10322 10323
spec 56 252 1905
refl 10320
law 10326
subst 10324 9665 252 10325 10327
* 10259 1
+ 55 4517
= 10329 10330
+ 51 5
* 10332 1
+ 55 59
= 10333 10334
all 10335
spec 80 51 1905
spec 10336 127 10337
spec 10331 252 10338
subst 10317 10320 10318 10328 10339
subst 10317 10318 10123 10319 10340
= 8225 2867
= 620 1
= 1 5291
= 5291 1
+ 127 0
s 10346
= 4915 193
add0 127
law 10349
refl 10347
law 10351
subst 10348 10346 127 10350 10352
addS 127 0
law 10354
subst 10345 10347 618 10353 10355
refl 5289
law 10357
subst 10344 5289 618 10356 10358
subst 10343 5289 5277 5294 10359
refl 8194
law 10361
subst 10342 618 5277 10360 10362
subst 10314 10315 10123 10341 10363
refl 8195
law 10365
subst 10313 8194 10123 10364 10366
subst 10255 10295 10256 10312 10367
subst 10255 10256 10124 10294 10368
refl 10252
law 10370
subst 10254 8195 10124 10369 10371
= 9981 8231
spec 9517 1 9518
refl 9977
law 10375
subst 10373 8 13 10374 10376
subst 10122 10252 10125 10372 10377
subst 10122 10125 10017 10251 10378
refl 9978
law 10380
subst 10121 9977 10017 10379 10381
subst 10012 10018 10010 10120 10382
subst 10011 9978 10010 10383 10381
+ 10007 10132
+ 5643 127
+ 10021 10386
+ 17 10387
+ 10388 10135
= 10389 1
+ 2810 10006
+ 10003 10391
+ 1 10392
+ 5 10393
+ 992 10387
+ 10020 10395
+ 5 10396
+ 17 10397
= 10398 1
+ 5 10392
+ 1 10400
+ 17 10396
+ 5 10402
= 10403 8
= 10402 1
+ 5 10391
+ 10003 10406
+ 17 10395
+ 10020 10408
= 10409 10039
+ 17 3075
+ 992 25
= 10411 10412
+ 5 113
= 10073 10414
all 10415
spec 34 5 1905
spec 10416 2810 10417
spec 10413 10006 10418
refl 10407
law 10420
subst 10410 10406 10008 10419 10421
+ 17 10039
+ 10020 25
= 10423 10424
spec 10416 10003 10417
spec 10425 10391 10426
subst 10405 10407 10009 10422 10427
refl 10401
law 10429
subst 10404 10400 10009 10428 10430
spec 10416 1 10417
spec 32 10392 10432
subst 10399 10401 10010 10431 10433
+ 10006 10132
+ 5 10435
+ 10387 10135
+ 17 10437
= 10438 25
= 10437 1
+ 2810 10005
+ 10003 10441
+ 1 10442
+ 10004 10443
+ 992 10386
+ 10020 10445
+ 5 10446
+ 10021 10447
= 10448 1
+ 10004 10442
+ 1 10450
+ 10021 10446
+ 5 10452
= 10453 8
= 10452 1
+ 10004 10441
+ 10003 10456
+ 10021 10445
+ 10020 10458
= 10459 10039
+ 10021 3075
+ 10021 1
+ 992 10462
= 10461 10463
+ 10058 1
+ 5 10465
= 10061 10466
all 10467
spec 34 10004 1905
spec 10468 2810 10469
spec 10464 10005 10470
refl 10457
law 10472
subst 10460 10456 10391 10471 10473
+ 10021 10039
+ 10020 10462
= 10475 10476
spec 10468 10003 10469
spec 10477 10441 10478
subst 10455 10457 10392 10474 10479
refl 10451
law 10481
subst 10454 10450 10392 10480 10482
+ 10021 8
+ 5 10462
= 10484 10485
spec 10468 1 10469
spec 10486 10442 10487
subst 10449 10451 10393 10483 10488
+ 10005 10132
+ 10004 10490
+ 10386 10135
+ 10021 10492
= 10493 10462
= 10492 1
+ 2810 112
+ 10003 10496
+ 1 10497
+ 253 10498
+ 992 127
+ 10020 10500
+ 5 10501
+ 5643 10502
= 10503 1
+ 253 10497
+ 1 10505
+ 5643 10501
+ 5 10507
= 10508 8
= 10507 1
+ 253 10496
+ 10003 10511
+ 5643 10500
+ 10020 10513
= 10514 10039
+ 5643 3075
+ 992 10054
= 10516 10517
+ 6462 8
+ 6462 1
+ 5 10520
= 10519 10521
all 10522
spec 34 253 1905
spec 10523 2810 10524
spec 10518 112 10525
refl 10512
law 10527
subst 10515 10511 10441 10526 10528
+ 5643 10039
+ 10020 10054
= 10530 10531
spec 10523 10003 10524
spec 10532 10496 10533
subst 10510 10512 10442 10529 10534
refl 10506
law 10536
subst 10509 10505 10442 10535 10537
+ 5643 8
+ 5 10054
= 10539 10540
spec 10523 1 10524
spec 10541 10497 10542
subst 10504 10506 10443 10538 10543
+ 112 10132
+ 253 10545
+ 127 10135
+ 5643 10547
= 10548 10054
= 10547 1
+ 112 10131
+ 1 10551
+ 127 10134
+ 5 10553
= 10554 8
= 10553 1
+ 112 2810
+ 10003 10557
+ 127 992
+ 10020 10559
= 10560 10039
= 128 8964
spec 15 112 1905
spec 10562 2810 10563
refl 10558
law 10565
subst 10561 10557 10496 10564 10566
+ 127 10039
+ 10020 128
= 10568 10569
+ 252 8
+ 5 1285
= 10571 10572
all 10573
spec 34 112 1905
spec 10574 10003 10575
spec 10570 2810 10576
subst 10556 10558 10497 10567 10577
refl 10552
law 10579
subst 10555 10551 10497 10578 10580
spec 10574 1 10575
spec 5284 10131 10582
subst 10550 10552 10498 10581 10583
refl 10546
law 10585
subst 10549 10545 10498 10584 10586
+ 10386 1
+ 5643 128
= 10588 10589
+ 6462 5
+ 10591 1
= 10592 10519
all 10593
spec 23 253 1905
spec 10594 112 10595
spec 10590 10132 10596
subst 10495 10546 10499 10587 10597
subst 10495 10499 10443 10544 10598
refl 10491
law 10600
subst 10494 10490 10443 10599 10601
+ 10387 1
+ 10021 10588
= 10603 10604
spec 10063 10005 10064
spec 10605 10132 10606
subst 10440 10491 10444 10602 10607
subst 10440 10444 10393 10489 10608
refl 10436
law 10610
subst 10439 10435 10393 10609 10611
+ 10388 1
+ 17 10603
= 10613 10614
spec 10075 10006 10076
spec 10615 10132 10616
subst 10390 10436 10394 10612 10617
subst 10390 10394 10010 10434 10618
+ 10007 8790
+ 10388 9994
= 10621 10613
= 9994 1
* 10124 1
* 10128 5
= 10625 1
* 10123 1
+ 55 10627
* 10127 5
+ 218 10629
= 10630 1
+ 1 10627
+ 5 10629
= 10633 8
= 10629 1
* 10002 1
+ 10636 4517
* 10019 5
* 569 5
+ 10638 10639
= 10640 1
+ 10003 4517
+ 10020 10639
= 10643 10039
* 569 1
= 10645 2867
spec 66 252 1905
spec 10646 1 10647
refl 10642
law 10649
subst 10644 4517 2810 10648 10650
+ 1 10639
= 10640 10652
= 10638 1
* 127 2810
* 252 992
= 10656 1
* 4435 252
* 253 1
* 5 4517
= 10659 10660
spec 85 127 5150
spec 10661 252 10662
* 4512 252
* 5164 569
= 10665 2867
= 4517 2810
spec 66 127 1905
spec 10667 1 10668
refl 10664
law 10670
subst 10666 4512 4435 10669 10671
= 1 10665
* 10639 1
* 569 59
= 10674 10675
all 10676
spec 86 127 1905
spec 10677 1 10678
spec 5167 252 10679
subst 10673 10664 10655 10680 10671
subst 10657 10664 10658 10672 10681
subst 10657 10658 10003 10663 10682
* 127 4517
* 252 10639
= 10685 4517
refl 10684
law 10687
subst 10686 4517 2810 10648 10688
* 10019 1
* 252 10645
= 10690 10691
spec 10677 252 10678
spec 10692 1 10693
subst 10654 10684 10655 10689 10694
subst 10654 10655 10003 10683 10695
refl 10637
law 10697
subst 10653 10636 10003 10696 10698
subst 10641 10642 10131 10651 10699
* 10127 1
+ 10690 10645
= 10701 10702
* 10286 1
* 10057 1
+ 10705 59
= 10704 10706
all 10707
spec 80 10002 1905
spec 10708 252 10709
spec 10703 1 10710
subst 10635 10637 10131 10700 10711
refl 10632
law 10713
subst 10634 10627 10131 10712 10714
+ 1 10629
= 10630 10716
spec 56 1 1905
refl 10628
law 10719
subst 10717 55 1 10718 10720
subst 10631 10632 10132 10715 10721
* 10128 1
+ 55 10701
= 10723 10724
spec 10336 10123 10337
spec 10725 1 10726
subst 10626 10628 10132 10722 10727
= 9994 64
subst 10729 8195 10124 10369 9997
subst 10623 10624 10132 10728 10730
refl 10620
law 10732
subst 10622 8790 10132 10731 10733
+ 1 9994
= 10000 10735
= 9991 1
= 9991 8964
= 9990 1
= 9990 70
refl 9984
law 10741
subst 10740 8195 10124 10369 10742
subst 10739 10158 10014 10203 10743
refl 9985
law 10745
subst 10738 9984 10014 10744 10746
subst 10737 10042 10007 10079 10747
+ 9985 8790
refl 10749
law 10750
subst 10736 9985 10007 10748 10751
subst 10001 10620 10385 10734 10752
subst 10001 10385 10010 10619 10753
subst 10001 10010 9978 10384 10754
subst 9993 8790 17 9999 10755
subst 9983 9985 569 9989 10756
mp 9979 9980 10757
intro 10758
mp 9976 1905 10759
intro 10760
gen 10761
mp 9970 1905 10762
intro 10763
dne 10764
mp 9967 1905 10765
intro 10766
gen 10767
mp 522 9962 10768
intro 10769
dne 10770
mp 536 9956 10771
intro 10772
intro 10773
intro 10774
gen 10775
gen 10776
gen 10777
gen 10778
gen 10779
mp 546 9949 10780
intro 10781
+ 4911 17
* 723 10783
+ 112 10784
= 10785 1
* 5 112
* 1 10787
* 17 112
* 1 10789
* 112 112
* 17 10791
* 1 10792
+ 17 10789
+ 5 10794
+ 10793 10795
+ 10790 10796
+ 10788 10797
+ 64 10798
* 5 10783
+ 10800 112
* 10801 618
+ 10802 17
= 1 10803
= 10803 1
+ 10793 10794
+ 10790 10806
+ 10788 10807
+ 64 10808
+ 10809 5
* 5 17
* 5 6601
* 112 127
* 5 10813
* 127 127
* 112 10815
* 5 10816
+ 112 10813
+ 10817 10818
+ 10814 10819
+ 10812 10820
+ 10811 10821
+ 10822 17
= 10823 1
+ 10808 5
+ 64 10825
+ 10821 17
+ 10811 10827
+ 10811 1
= 10828 10829
= 10827 1
+ 10807 5
+ 10788 10832
+ 10820 17
+ 10812 10834
+ 10812 1
= 10835 10836
= 10834 1
+ 10806 5
+ 10790 10839
+ 10819 17
+ 10814 10841
+ 10814 1
= 10842 10843
= 10841 1
+ 10794 5
+ 10793 10846
+ 10818 17
+ 10817 10848
+ 10817 1
= 10849 10850
= 10848 1
+ 5 10789
+ 17 10853
+ 112 25
+ 17 113
= 10855 10856
spec 5285 5 5286
spec 10857 10789 10858
+ 10789 5
+ 17 10860
+ 10813 17
+ 112 10862
= 10863 113
+ 10813 1
+ 1 10813
= 10865 10866
spec 15 10789 1905
spec 10867 5 10868
refl 10861
law 10870
subst 10864 10860 10853 10869 10871
+ 10818 1
+ 112 10865
= 10873 10874
spec 5304 10789 5305
spec 10875 5 10876
subst 10852 10861 10854 10872 10877
subst 10852 10854 10795 10859 10878
refl 10847
law 10880
subst 10851 10846 10795 10879 10881
+ 10819 1
+ 10817 10873
= 10883 10884
* 252 252
* 127 10886
* 17 10887
+ 10888 5
+ 10889 1
+ 10888 8
= 10890 10891
all 10892
spec 23 10793 1905
spec 10893 10794 10894
spec 10885 5 10895
subst 10845 10847 10796 10882 10896
refl 10840
law 10898
subst 10844 10839 10796 10897 10899
+ 10820 1
+ 10814 10883
= 10901 10902
* 17 10002
+ 10904 5
+ 10905 1
+ 10904 8
= 10906 10907
all 10908
spec 23 10790 1905
spec 10909 10806 10910
spec 10903 5 10911
subst 10838 10840 10797 10900 10912
refl 10833
law 10914
subst 10837 10832 10797 10913 10915
+ 10821 1
+ 10812 10901
= 10917 10918
* 17 854
+ 10920 5
+ 10921 1
+ 10920 8
= 10922 10923
all 10924
spec 23 10788 1905
spec 10925 10807 10926
spec 10919 5 10927
subst 10831 10833 10798 10916 10928
refl 10826
law 10930
subst 10830 10825 10798 10929 10931
+ 10822 1
+ 10811 10917
= 10933 10934
+ 10860 1
+ 10789 8
= 10936 10937
all 10938
spec 23 64 1905
spec 10939 10808 10940
spec 10935 5 10941
subst 10824 10826 10799 10932 10942
= 10803 42
= 10802 1
+ 10790 17
+ 64 10946
* 10947 5221
+ 10814 112
+ 10811 10949
* 10950 5277
= 10951 1
+ 64 10788
+ 10953 10807
+ 10811 10812
+ 10955 1
+ 10811 10836
= 10956 10957
spec 10939 10788 10940
spec 10958 10807 10959
* 64 5221
* 10946 5221
+ 10961 10962
* 10811 5277
* 10949 5277
+ 10964 10965
= 10966 1
+ 10953 10962
+ 10955 10965
= 10969 10956
= 10965 1
+ 10790 10793
+ 10972 10794
+ 10814 10817
+ 10974 1
+ 10814 10850
= 10975 10976
spec 10909 10793 10910
spec 10977 10794 10978
* 10790 5221
* 17 5221
+ 10980 10981
* 10814 5277
* 112 5277
+ 10983 10984
= 10985 1
+ 10972 10981
+ 10974 10984
= 10988 10975
= 10984 1
+ 10171 10789
* 112 51
+ 10992 10813
= 10993 10866
spec 53 17 1905
refl 10991
law 10996
subst 10994 10171 17 10995 10997
* 112 289
+ 10992 311
= 10999 11000
* 127 8
+ 4598 4512
= 11002 11003
all 11004
spec 74 17 1905
spec 11005 51 11006
spec 11001 112 11007
subst 10990 10991 10794 10998 11008
refl 10987
law 11010
subst 10989 10981 10794 11009 11011
+ 1 10984
= 10985 11013
= 10983 1
* 10790 51
* 10790 112
+ 11016 11017
* 10814 51
* 10814 127
+ 11019 11020
= 11021 1
+ 10790 11017
+ 10814 11020
= 11024 10843
= 11020 1
* 10789 112
* 1 11027
* 10813 127
* 5 11029
= 11030 59
* 10813 1
* 112 4512
= 11032 11033
all 5163
spec 86 17 1905
spec 11035 112 11036
spec 11034 112 11037
refl 11028
law 11039
subst 11031 11027 10792 11038 11040
* 10814 1
* 5 11032
= 11042 11043
spec 85 10789 5150
spec 11044 112 11045
subst 11026 11028 10793 11041 11046
refl 11023
law 11048
subst 11025 11017 10793 11047 11049
+ 1 11020
= 11021 11051
spec 53 10790 1905
refl 11018
law 11054
subst 11052 11016 10790 11053 11055
subst 11022 11023 10972 11050 11056
* 10814 289
+ 11019 11042
= 11058 11059
* 10904 8
* 10904 5
* 10904 1
+ 11062 11063
= 11061 11064
all 11065
spec 74 10790 1905
spec 11066 51 11067
spec 11060 112 11068
subst 11015 11018 10972 11057 11069
refl 10982
law 11071
subst 11014 10980 10972 11070 11072
subst 10986 10987 10973 11012 11073
* 10949 1
+ 11042 311
= 11075 11076
* 10905 1
+ 11063 59
= 11078 11079
all 11080
spec 80 10790 1905
spec 11081 17 11082
spec 11077 5221 11083
subst 10971 10982 10973 11074 11084
subst 10971 10973 10807 10979 11085
refl 10968
law 11087
subst 10970 10962 10807 11086 11088
+ 1 10965
= 10966 11090
= 10964 1
* 64 51
* 64 112
+ 11093 11094
* 10811 51
* 10811 127
+ 11096 11097
= 11098 1
+ 64 11094
+ 10811 11097
= 11101 10829
* 10811 1
* 5 70
= 11103 11104
spec 85 5 5150
spec 11105 112 11106
refl 11100
law 11108
subst 11102 11094 10788 11107 11109
+ 1 11097
= 11098 11111
spec 53 64 1905
refl 11095
law 11114
subst 11112 11093 64 11113 11115
subst 11099 11100 10953 11110 11116
* 10811 289
+ 11096 11103
= 11118 11119
* 10789 8
* 10789 5
* 10789 1
+ 11122 11123
= 11121 11124
all 11125
spec 74 64 1905
spec 11126 51 11127
spec 11120 112 11128
subst 11092 11095 10953 11117 11129
refl 10963
law 11131
subst 11091 10961 10953 11130 11132
subst 10967 10968 10954 11089 11133
* 10950 1
+ 11103 11075
= 11135 11136
* 10860 1
+ 11123 59
= 11138 11139
all 11140
spec 80 64 1905
spec 11141 10946 11142
spec 11137 5221 11143
subst 10952 10963 10954 11134 11144
subst 10952 10954 10809 10960 11145
* 10947 356
* 10950 618
= 11148 11135
= 618 1
spec 10562 51 10563
= 1 5289
= 5289 1
= 10347 193
add0 112
law 11155
refl 5256
law 11157
subst 11154 5021 112 11156 11158
addS 112 0
law 11160
subst 11153 5256 356 11159 11161
refl 5252
law 11163
subst 11152 5252 356 11162 11164
subst 11150 5252 5221 11151 11165
refl 11147
law 11167
subst 11149 356 5221 11166 11168
* 1 618
= 10802 11170
= 10801 1
+ 64 10790
+ 11173 17
+ 10811 10814
+ 11175 1
+ 10811 10843
= 11176 11177
spec 10939 10790 10940
spec 11178 17 11179
= 10801 5248
= 10800 1
* 1 10853
* 5 25
+ 10811 59
= 11184 11185
spec 73 5 10221
spec 11186 10789 11187
= 10800 59
= 10783 1
= 10783 42
spec 5154 17 5155
refl 502
law 11193
subst 11191 406 10789 11192 11194
subst 11190 10860 10853 10869 11195
refl 505
law 11197
subst 11189 502 10853 11196 11198
subst 11182 11183 11173 11188 11199
refl 506
law 11201
subst 11181 505 11173 11200 11202
subst 11172 11174 10947 11180 11203
refl 507
law 11205
subst 11171 506 10947 11204 11206
subst 10945 11147 10948 11169 11207
subst 10945 10948 10809 11146 11208
refl 508
law 11210
subst 10944 507 10809 11209 11211
subst 10805 10810 10799 10943 11212
subst 10804 508 10799 11213 11211
+ 10793 10853
+ 10790 11215
+ 10788 11216
+ 64 11217
+ 17 11218
+ 17 10813
+ 10817 11220
+ 10814 11221
+ 10812 11222
+ 10811 11223
+ 112 11224
= 11225 1
+ 17 11217
+ 64 11227
+ 112 11223
+ 10811 11229
= 11230 10829
= 11229 1
+ 17 11216
+ 10788 11233
+ 112 11222
+ 10812 11235
= 11236 10836
= 11235 1
+ 17 11215
+ 10790 11239
+ 112 11221
+ 10814 11241
= 11242 10843
= 11241 1
+ 10793 10854
+ 112 11220
+ 10817 11246
= 11247 10850
refl 11245
law 11249
subst 11248 10854 10795 10859 11250
+ 112 10850
+ 10817 113
= 11252 11253
spec 5285 10793 5286
spec 11254 10853 11255
subst 11244 11245 10796 11251 11256
refl 11240
law 11258
subst 11243 11239 10796 11257 11259
+ 112 10843
+ 10814 113
= 11261 11262
spec 5285 10790 5286
spec 11263 11215 11264
subst 11238 11240 10797 11260 11265
refl 11234
law 11267
subst 11237 11233 10797 11266 11268
+ 112 10836
+ 10812 113
= 11270 11271
spec 5285 10788 5286
spec 11272 11216 11273
subst 11232 11234 10798 11269 11274
refl 11228
law 11276
subst 11231 11227 10798 11275 11277
+ 112 10829
+ 10811 113
= 11279 11280
spec 5285 64 5286
spec 11281 11217 11282
subst 11226 11228 10799 11278 11283
= 10785 113
= 10784 1
+ 1 1113
+ 51 11287
* 11288 10853
+ 5 5146
+ 51 11290
* 11291 11220
= 11292 1
+ 10788 10972
+ 64 11294
+ 10853 11295
+ 10812 10974
+ 10811 11297
+ 11220 11298
= 11299 1
+ 10793 10789
+ 10790 11301
+ 10788 11302
+ 64 11303
+ 5 11304
+ 10817 10813
+ 10814 11306
+ 10812 11307
+ 10811 11308
+ 17 11309
= 11310 1
+ 5 11303
+ 64 11312
+ 17 11308
+ 10811 11314
= 11315 10829
= 11314 1
+ 5 11302
+ 10788 11318
+ 17 11307
+ 10812 11320
= 11321 10836
= 11320 1
+ 5 11301
+ 10790 11324
+ 17 11306
+ 10814 11326
= 11327 10843
+ 17 10850
+ 10817 25
= 11329 11330
spec 10416 10793 10417
spec 11331 10789 11332
refl 11325
law 11334
subst 11328 11324 11215 11333 11335
+ 17 10843
+ 10814 25
= 11337 11338
spec 10416 10790 10417
spec 11339 11301 11340
subst 11323 11325 11216 11336 11341
refl 11319
law 11343
subst 11322 11318 11216 11342 11344
+ 17 10836
+ 10812 25
= 11346 11347
spec 10416 10788 10417
spec 11348 11302 11349
subst 11317 11319 11217 11345 11350
refl 11313
law 11352
subst 11316 11312 11217 11351 11353
+ 17 10829
+ 10811 25
= 11355 11356
spec 10416 64 10417
spec 11357 11303 11358
subst 11311 11313 11218 11354 11359
+ 10789 11295
+ 5 11361
+ 10813 11298
+ 17 11363
= 11364 25
= 11363 1
+ 10789 11294
+ 64 11367
+ 10813 11297
+ 10811 11369
= 11370 10829
= 11369 1
+ 10789 10972
+ 10788 11373
+ 10813 10974
+ 10812 11375
= 11376 10836
= 11375 1
+ 10789 10793
+ 10790 11379
+ 10813 10817
+ 10814 11381
= 11382 10843
spec 10867 10793 10868
refl 11380
law 11385
subst 11383 11379 11301 11384 11386
+ 10813 10843
+ 10814 10865
= 11388 11389
+ 10002 8
+ 10002 1
+ 5 11392
= 11391 11393
all 11394
spec 34 10789 1905
spec 11395 10790 11396
spec 11390 10793 11397
subst 11378 11380 11302 11387 11398
refl 11374
law 11400
subst 11377 11373 11302 11399 11401
+ 10813 10836
+ 10812 10865
= 11403 11404
spec 11395 10788 11396
spec 11405 10972 11406
subst 11372 11374 11303 11402 11407
refl 11368
law 11409
subst 11371 11367 11303 11408 11410
+ 10813 10829
+ 10811 10865
= 11412 11413
spec 11395 64 11396
spec 11414 11294 11415
subst 11366 11368 11304 11411 11416
refl 11362
law 11418
subst 11365 11361 11304 11417 11419
+ 11220 1
+ 17 10865
= 11421 11422
spec 10075 10789 10076
spec 11423 11295 11424
subst 11300 11362 11305 11420 11425
subst 11300 11305 11218 11360 11426
* 51 10853
* 11287 10853
+ 11428 11429
* 51 11220
* 11290 11220
+ 11431 11432
= 11433 1
+ 10853 11429
+ 11220 11432
= 11436 11421
= 11432 1
+ 10788 10793
+ 11173 11439
+ 10812 10817
+ 11175 11441
= 11442 1
+ 10790 11439
+ 64 11444
+ 10814 11441
+ 10811 11446
= 11447 10829
+ 10814 10836
+ 10812 10843
= 11449 11450
+ 10904 1
+ 5 11452
= 10907 11453
all 11454
spec 34 10790 1905
spec 11455 10788 11456
spec 11451 10793 11457
refl 11445
law 11459
subst 11448 11444 11294 11458 11460
spec 11178 11439 11179
subst 11443 11445 11295 11461 11462
* 1113 10853
+ 11183 11464
* 5 11220
* 5146 11220
+ 11466 11467
= 11468 1
+ 11173 11464
+ 11175 11467
= 11471 11176
= 11467 1
* 1113 5
* 1113 10789
+ 11474 11475
* 5146 17
* 5146 10813
+ 11477 11478
= 11479 1
+ 10788 11475
+ 10812 11478
= 11482 10836
= 11478 1
* 112 10789
* 1 11485
* 127 10813
* 5 11487
= 11488 59
= 11487 1
* 406 112
* 4911 127
= 11492 4435
refl 11491
law 11494
subst 11493 406 10789 11192 11495
= 1 11492
* 4911 1
* 127 311
= 11498 11499
spec 5168 17 5169
spec 11500 112 11501
subst 11497 11491 11485 11502 11495
subst 11490 11491 11027 11496 11503
subst 11490 11027 10792 11038 11504
refl 11486
law 11506
subst 11489 11485 10792 11505 11507
spec 5149 10789 5151
subst 11484 11486 10793 11508 11509
refl 11481
law 11511
subst 11483 11475 10793 11510 11512
+ 1 11478
= 11479 11514
= 11477 1
* 1 148
* 5 146
= 11518 59
spec 5154 5 5155
refl 11517
law 11521
subst 11519 148 10787 11520 11522
spec 5149 5 5151
subst 11516 11517 10788 11523 11524
refl 11476
law 11526
subst 11515 11474 10788 11525 11527
subst 11480 11481 11439 11513 11528
* 5146 25
+ 11477 5147
= 11530 11531
* 17 252
* 11533 8
* 11533 5
* 11533 1
+ 11535 11536
= 11534 11537
all 11538
spec 74 1113 1905
spec 11539 5 11540
spec 11532 10789 11541
subst 11473 11476 11439 11529 11542
refl 11470
law 11544
subst 11472 11464 11439 11543 11545
+ 1 11467
= 11468 11547
refl 11465
law 11549
subst 11548 11183 11173 11188 11550
subst 11469 11470 11440 11546 11551
* 11290 1
+ 59 5147
= 11553 11554
spec 79 1113 10247
spec 11555 10853 11556
subst 11438 11465 11440 11552 11557
subst 11438 11440 11295 11463 11558
refl 11435
law 11560
subst 11437 11429 11295 11559 11561
+ 1 11432
= 11433 11563
= 11431 1
* 51 10789
+ 218 11566
* 51 10813
+ 5814 11568
= 11569 1
+ 5 11566
+ 17 11568
= 11572 25
spec 56 10789 1905
refl 11571
law 11575
subst 11573 11566 10789 11574 11576
+ 1 11568
= 11569 11578
spec 56 5 1905
refl 11567
law 11581
subst 11579 218 5 11580 11582
subst 11570 11571 10853 11577 11583
* 51 25
+ 5814 55
= 11585 11586
* 51 8
+ 218 55
= 11588 11589
all 11590
spec 74 51 1905
spec 11591 5 11592
spec 11587 10789 11593
subst 11565 11567 10853 11584 11594
refl 11430
law 11596
subst 11564 11428 10853 11595 11597
subst 11434 11435 11296 11562 11598
* 11291 1
+ 55 11553
= 11600 11601
spec 10336 11287 10337
spec 11602 10853 11603
subst 11293 11430 11296 11599 11604
subst 11293 11296 11218 11427 11605
* 11288 502
* 11291 10783
= 11608 11600
refl 11607
law 11610
subst 11609 502 10853 11196 11611
* 1 10783
= 10784 11613
= 723 1
+ 11287 51
+ 11290 51
= 11617 1
+ 51 1113
+ 1 11619
+ 5 289
+ 51 8
= 11621 11622
spec 34 1 1905
spec 33 51 11624
spec 11623 1113 11625
+ 1113 51
+ 1 11627
+ 5146 51
+ 5 11629
= 11630 8
+ 5146 1
+ 1 5146
= 11632 11633
spec 15 1113 1905
spec 11634 51 11635
refl 11628
law 11637
subst 11631 11627 11619 11636 11638
+ 11290 1
+ 5 11632
= 11640 11641
spec 22 1113 10117
spec 11642 51 11643
subst 11618 11628 11620 11639 11644
subst 11618 11620 11288 11626 11645
s 11287
= 1 11617
+ 11287 0
s 11649
+ 11290 0
s 11651
= 11652 193
add0 11287
law 11654
refl 11650
law 11656
subst 11653 11649 11287 11655 11657
addS 11287 0
law 11659
subst 11618 11650 11647 11658 11660
refl 11616
law 11662
subst 11648 11616 11647 11661 11663
= 723 193
= 625 1
* 5221 1
* 5277 5
= 11668 1
+ 55 311
+ 218 4598
= 11671 1
+ 1 311
+ 5 4598
= 11674 8
refl 11673
law 11676
subst 11675 311 1113 5156 11677
+ 1 4598
= 11671 11679
refl 11670
law 11681
subst 11680 55 1 10718 11682
subst 11672 11673 11287 11678 11683
* 5277 1
+ 55 4512
= 11685 11686
spec 10336 112 10337
spec 11687 1 11688
subst 11669 11670 11287 11684 11689
= 625 64
refl 361
law 11692
subst 11691 356 5221 11166 11693
subst 11666 11667 11287 11690 11694
refl 501
law 11696
subst 11665 361 11287 11695 11697
subst 11615 11647 11616 11664 11698
subst 11615 11616 11288 11646 11699
refl 503
law 11701
subst 11614 501 11288 11700 11702
subst 11286 11607 11289 11612 11703
subst 11286 11289 11218 11606 11704
refl 504
law 11706
subst 11285 503 11218 11705 11707
subst 10786 11219 10799 11284 11708
subst 10786 10799 508 11214 11709
gen 11710
gen 11711
gen 11712
gen 11713
mp 513 10782 11714
intro 11715
imp 480 9544
all 11717
imp 11718 89
all 11719
imp 11720 89
imp 204 11721
all 11722
spec 11722 1 1905
spec 92 1 1905
mp 92 11724 11725
intro 11726
imp 360 9544
all 11728
imp 11729 89
all 11730
imp 11731 89
imp 436 11732
imp 11722 11733
all 11734
= 7 0
imp 11736 89
all 11737
imp 11738 89
imp 11739 491
all 11740
imp 11741 89
all 11742
imp 11743 89
imp 97 11744
ind 11722
* 6 112
s 11747
* 11748 1
* 238 0
s 11750
= 11749 11751
imp 11752 89
all 11753
imp 11754 89
imp 11739 11755
all 11756
spec 11742 0 1905
imp 97 186
imp 236 11759
spec 3846 0 3847
spec 11760 1 11761
mp 11739 11762 1905
mp 97 11763 6344
mp 180 3837 11764
intro 11765
dne 11766
intro 11767
gen 11768
mp 11757 11758 11769
intro 11770
intro 11771
mp 11745 11746 11772
spec 8749 5 8750
mp 102 11774 8752
mp 436 11775 1905
mp 204 1905 11776
= 7 618
imp 11778 89
all 11779
imp 11780 89
* 8226 17
s 11782
= 9554 11783
imp 11784 89
all 11785
imp 11786 89
imp 11781 11787
all 11788
imp 11789 89
all 11790
imp 11791 89
* 441 5
= 11793 9748
imp 11794 89
all 11795
imp 11796 89
imp 11797 89
all 11798
* 571 5
= 11800 9759
imp 11801 89
all 11802
imp 11803 89
imp 11804 89
all 11805
imp 11806 89
imp 950 11807
imp 2336 11808
imp 8224 11809
imp 1266 11810
imp 7805 8274
imp 302 11812
all 11813
* 742 5
s 9784
= 11815 11816
imp 11817 89
all 11818
imp 11819 89
imp 11820 89
all 11821
imp 11822 89
imp 436 11823
imp 8355 11824
imp 11814 11825
imp 8270 11826
all 11827
= 59 747
imp 11829 89
all 11830
imp 11831 89
imp 421 11832
imp 302 11833
all 11834
* 775 5
* 7538 1
s 11837
= 11836 11838
imp 11839 89
all 11840
imp 11841 89
imp 11842 89
all 11843
imp 11844 89
imp 436 11845
imp 432 11846
imp 11835 11847
imp 3455 11848
all 11849
all 11850
spec 457 112 1905
spec 11851 17 11852
spec 11828 17 11853
spec 11811 5 11854
mp 417 11855 1905
mp 428 11856 1905
mp 2288 11857 2463
mp 797 11858 1905
= 7 620
imp 11860 89
all 11861
imp 11862 89
* 9889 17
s 11864
= 9917 11865
imp 11866 89
all 11867
imp 11868 89
imp 11863 11869
all 11870
imp 11871 89
all 11872
imp 11873 89
= 7 846
imp 11875 89
all 11876
imp 11877 89
* 8499 1
* 8530 17
s 11880
= 11879 11881
imp 11882 89
all 11883
imp 11884 89
imp 11878 11885
all 11886
imp 11887 89
all 11888
imp 11889 89
* 127 11865
+ 11891 17
* 9889 11892
s 11893
= 9917 11894
imp 11895 89
all 11896
imp 11897 89
imp 11863 11898
all 11899
* 17 9748
+ 11901 1
spec 11888 11902 1905
* 775 1
= 11904 5
imp 11905 89
all 11906
imp 11907 89
s 9994
* 9603 11909
* 112 11909
+ 11911 5
* 8226 11912
s 11913
= 1 11894
* 9889 1
s 11916
* 127 11917
+ 11918 1
* 9889 11919
s 11920
* 9891 11917
= 11921 11922
* 8530 1
s 11924
* 5 11925
+ 11926 1
* 8530 11927
s 11928
* 8530 5
s 11930
* 11931 11925
= 11929 11932
all 11933
spec 468 8226 1905
spec 11934 112 11935
spec 11923 5 11936
refl 11914
law 11938
subst 11915 11914 11910 11937 11939
= 1 127
imp 11941 89
* 9891 11865
= 9917 11943
imp 11944 89
all 11945
imp 11946 89
* 8530 252
s 11948
= 11904 11949
imp 11950 89
all 11951
imp 11952 89
* 11949 5
= 11904 11954
imp 11955 89
all 11956
imp 11957 89
imp 11953 11958
= 9841 17
imp 11960 89
all 11961
imp 11962 89
= 9841 69
imp 11964 89
all 11965
imp 11966 89
imp 11963 11967
all 11968
* 193 569
s 11970
spec 322 11971 1905
spec 11969 9603 11972
spec 11959 11909 11973
= 11879 11949
imp 11975 89
all 11976
imp 11977 89
imp 1340 11978
spec 11979 1 1905
spec 209 127 9494
spec 325 1 1905
spec 324 127 11982
mp 11863 11983 1905
mp 3657 11981 11984
mp 11942 11985 1905
mp 1424 11980 11986
mp 9921 11974 11987
mp 11947 1905 11988
intro 11989
* 8530 112
s 11991
* 11949 11992
= 11879 11993
imp 11994 89
all 11995
imp 11996 89
subst 2744 1 127 1905 2784
* 846 747
s 11999
* 12000 1
= 12001 5
imp 12002 89
all 12003
imp 12004 89
* 11909 9603
= 1 11943
* 9891 1
* 1 9891
= 12008 12009
spec 66 9603 1905
spec 12010 11909 12011
refl 11910
law 12013
subst 12007 11910 12006 12012 12014
* 7508 1
= 12016 11865
imp 12017 89
all 12018
imp 12019 89
= 12001 11992
imp 12021 89
all 12022
imp 12023 89
* 11992 5
= 12001 12025
imp 12026 89
all 12027
imp 12028 89
imp 12024 12029
* 2487 780
s 12031
* 12032 1
= 12033 17
imp 12034 89
all 12035
imp 12036 89
= 12033 69
imp 12038 89
all 12039
imp 12040 89
imp 12037 12041
all 12042
spec 322 7479 1905
spec 12043 11909 12044
spec 12030 9603 12045
* 7479 17
= 12047 11909
spec 12018 17 1905
mp 12048 12049 1905
intro 12050
mp 12020 12046 12051
subst 12005 12006 11910 12015 12052
subst 11997 127 1 11998 12053
mp 11947 1905 12054
intro 12055
mp 11942 11990 12056
intro 12057
dne 12058
subst 11908 11910 11914 11940 12059
intro 12060
gen 12061
mp 11900 11903 12062
intro 12063
mp 11890 1905 12064
intro 12065
gen 12066
mp 11796 1905 12067
intro 12068
dne 12069
mp 11874 1905 12070
intro 12071
gen 12072
mp 11799 11859 12073
intro 12074
dne 12075
mp 11792 1905 12076
intro 12077
gen 12078
mp 11720 11777 12079
intro 12080
dne 12081
intro 12082
intro 12083
gen 12084
mp 11735 11773 12085
mp 11723 11727 12086
intro 12087
intro 12088
gen 12089
gen 12090
mp 500 11716 12091
intro 12092
s 148
* 17 12094
+ 12095 5
* 112 12096
s 12097
= 12098 1
* 17 17
* 5 12100
* 1 12101
+ 6432 10811
+ 12102 12103
+ 51 12104
s 406
* 12106 12094
= 1 12107
= 12107 1
+ 51 10811
+ 51 6432
* 12110 12111
+ 51 10789
+ 51 10787
* 12113 12114
= 12115 1
+ 12102 10811
+ 12111 12117
* 5 10792
+ 12119 10789
+ 12114 12120
= 12121 1
+ 6432 12117
+ 51 12123
+ 10787 12120
+ 51 12125
= 12126 289
+ 12119 1
+ 10787 12128
+ 10787 1
+ 12119 12130
= 12129 12131
+ 6601 8
+ 6601 1
+ 5 12134
= 12133 12135
all 12136
spec 34 6432 1905
spec 12137 12102 12138
spec 12132 10811 12139
refl 12124
law 12141
subst 12127 12123 12104 12140 12142
+ 12114 1
+ 51 12130
= 12144 12145
+ 10332 1
= 12147 11622
all 12148
spec 23 51 1905
spec 12149 6432 12150
spec 12146 12117 12151
subst 12122 12124 12105 12143 12152
* 51 12111
* 10811 12111
+ 12154 12155
* 51 12114
* 10789 12114
+ 12157 12158
= 12159 1
+ 12111 12155
+ 12114 12158
= 12162 12144
= 12158 1
+ 10811 12102
+ 10789 1
+ 1 10789
= 12166 12167
spec 15 10811 1905
spec 12168 12102 12169
* 10811 6432
+ 11096 12171
* 10789 51
* 10789 10787
+ 12173 12174
= 12175 1
+ 10811 12171
+ 10789 12174
= 12178 12166
= 12174 1
* 1 12100
* 5 12181
* 5 10791
* 17 12183
= 12184 1
* 64 12100
spec 11105 12100 11106
* 59 12100
* 69 10791
* 1 10791
= 12189 12190
= 70 6432
spec 66 5 1905
spec 12192 1 12193
refl 12188
law 12195
subst 12191 59 64 12194 12196
= 1 12189
* 148 1
* 112 59
= 12199 12200
all 12201
spec 86 5 1905
spec 12202 1 12203
spec 84 12100 12204
subst 12198 12188 12182 12205 12196
subst 12185 12188 12186 12197 12206
subst 12185 12186 12102 12187 12207
* 17 6432
* 5 12209
* 112 10787
* 17 12211
= 12212 70
= 12211 1
* 6432 17
* 10787 1
* 5 311
= 12216 12217
spec 85 17 5150
spec 12218 17 12219
* 70 17
* 148 112
= 12222 1113
= 311 1113
spec 66 17 1905
spec 12224 1 12225
refl 12221
law 12227
subst 12223 70 6432 12226 12228
= 1 12222
spec 11035 1 11036
spec 12201 17 12231
subst 12230 12221 12209 12232 12228
subst 12214 12221 12215 12229 12233
subst 12214 12215 12181 12220 12234
refl 12210
law 12236
subst 12213 12209 12181 12235 12237
* 17 311
= 11123 12239
spec 12202 17 12203
spec 12240 6432 12241
subst 12180 12210 12182 12238 12242
subst 12180 12182 12102 12208 12243
refl 12177
law 12245
subst 12179 12171 12102 12244 12246
+ 1 12174
= 12175 12248
spec 53 10811 1905
refl 12172
law 12251
subst 12249 11096 10811 12250 12252
subst 12176 12177 12165 12247 12253
* 10789 289
+ 12173 11123
= 12255 12256
* 10813 8
* 10813 5
+ 12259 11032
= 12258 12260
all 12261
spec 74 10811 1905
spec 12262 51 12263
spec 12257 6432 12264
subst 12164 12172 12165 12254 12265
subst 12164 12165 12117 12170 12266
refl 12161
law 12268
subst 12163 12155 12117 12267 12269
+ 1 12158
= 12159 12271
= 12157 1
* 51 51
* 51 6432
+ 12274 12275
* 51 10787
+ 12274 12277
= 12278 1
+ 51 12275
+ 51 12277
= 12281 289
spec 56 6432 1905
refl 12280
law 12284
subst 12282 12275 6432 12283 12285
+ 1 12277
= 12278 12287
spec 56 51 1905
refl 12276
law 12290
subst 12288 12274 51 12289 12291
subst 12279 12280 12111 12286 12292
* 51 289
+ 12274 55
= 12294 12295
spec 11591 51 11592
spec 12296 6432 12297
subst 12273 12276 12111 12293 12298
refl 12156
law 12300
subst 12272 12154 12111 12299 12301
subst 12160 12161 12118 12270 12302
* 12113 1
+ 55 11123
= 12304 12305
spec 10336 10811 10337
spec 12306 12111 12307
subst 12116 12156 12118 12303 12308
subst 12116 12118 12105 12153 12309
* 12110 459
* 12113 12094
= 12312 12304
= 12094 1
+ 6432 51
+ 1 10787
= 12130 12316
spec 15 6432 1905
spec 12317 51 12318
s 6432
+ 10787 51
= 1 12321
= 12321 1
+ 6432 0
s 12324
+ 10787 0
s 12326
= 12327 193
add0 6432
law 12329
refl 12325
law 12331
subst 12328 12324 6432 12330 12332
addS 6432 0
law 12334
subst 12323 12325 12320 12333 12335
refl 12315
law 12337
subst 12322 12315 12320 12336 12338
= 12094 193
refl 459
law 12341
subst 12340 70 6432 12226 12342
subst 12314 12320 12315 12339 12343
subst 12314 12315 12111 12319 12344
refl 12311
law 12346
subst 12313 459 12111 12345 12347
* 1 12094
= 12107 12349
= 12106 1
+ 10811 51
spec 12168 51 12169
s 10811
+ 10789 51
= 1 12355
= 12355 1
+ 10811 0
s 12358
+ 10789 0
s 12360
= 12361 193
add0 10811
law 12363
refl 12359
law 12365
subst 12362 12358 10811 12364 12366
addS 10811 0
law 12368
subst 12357 12359 12354 12367 12369
refl 12352
law 12371
subst 12356 12352 12354 12370 12372
= 12106 193
spec 12224 5 12225
refl 464
law 12376
subst 12374 69 10811 12375 12377
subst 12351 12354 12352 12373 12378
subst 12351 12352 12110 12353 12379
refl 465
law 12381
subst 12350 464 12110 12380 12382
subst 12109 12311 12112 12348 12383
subst 12109 12112 12105 12310 12384
subst 12108 465 12105 12385 12382
+ 12104 51
+ 10787 10789
+ 12119 12388
+ 12389 51
= 12390 1
+ 51 12103
+ 12102 12392
+ 12119 289
+ 51 12128
= 12394 12395
* 17 10816
+ 12397 8
+ 12397 1
+ 5 12399
= 12398 12400
all 12401
spec 34 12102 1905
spec 12402 51 12403
spec 12396 12103 12404
+ 12103 51
+ 12102 12406
+ 12388 51
+ 12119 12408
= 12409 12128
= 12408 1
+ 6432 12110
+ 10787 289
= 12413 12145
spec 12137 51 12138
spec 12414 10811 12415
+ 6432 12352
+ 10787 12355
= 12418 12130
refl 12417
law 12420
subst 12419 12352 12110 12353 12421
+ 12388 1
+ 10787 12166
= 12423 12424
+ 6601 5
+ 12426 1
= 12427 12133
all 12428
spec 23 6432 1905
spec 12429 10811 12430
spec 12425 51 12431
subst 12411 12417 12412 12422 12432
subst 12411 12412 12392 12416 12433
refl 12407
law 12435
subst 12410 12406 12392 12434 12436
+ 12389 1
+ 12119 12423
= 12438 12439
+ 12397 5
+ 12441 1
= 12442 12398
all 12443
spec 23 12102 1905
spec 12444 12103 12445
spec 12440 51 12446
subst 12391 12407 12393 12437 12447
subst 12391 12393 12105 12405 12448
s 12104
= 1 12390
+ 12104 0
s 12452
+ 12389 0
s 12454
= 12455 193
add0 12104
law 12457
refl 12453
law 12459
subst 12456 12452 12104 12458 12460
addS 12104 0
law 12462
subst 12391 12453 12450 12461 12463
refl 12387
law 12465
subst 12451 12387 12450 12464 12466
= 12098 193
= 12097 1
* 1 10811
+ 12470 5
+ 1 12471
* 17 12472
* 5 10789
+ 12474 17
+ 5 12475
* 112 12476
= 12477 1
* 17 12471
+ 70 12479
* 112 12475
+ 148 12481
= 12482 1
+ 6432 12479
+ 10787 12481
= 12485 12130
= 12481 1
* 17 12470
+ 12488 69
* 112 12474
+ 12490 406
= 12491 1
+ 12102 69
+ 12119 406
= 12494 12128
refl 12493
law 12496
subst 12495 69 10811 12375 12497
+ 1 406
= 12491 12499
= 12490 1
* 17 10811
* 1 12502
* 5 11485
= 12504 59
= 11485 1
* 10811 17
spec 12240 17 12241
* 69 17
= 11491 1113
refl 12509
law 12511
subst 12510 69 10811 12375 12512
= 1 11491
* 406 1
* 112 70
= 12515 12516
spec 11035 5 11036
spec 12517 17 12518
subst 12514 12509 12502 12519 12512
subst 12506 12509 12507 12513 12520
subst 12506 12507 12101 12508 12521
refl 12503
law 12523
subst 12505 12502 12101 12522 12524
* 6432 10811
spec 12218 10811 12219
* 70 10811
* 148 10789
= 12529 10790
refl 12528
law 12531
subst 12530 70 6432 12226 12532
= 1 12529
spec 12201 10811 12231
subst 12534 12528 12488 12535 12532
subst 12501 12528 12526 12533 12536
subst 12501 12526 12503 12527 12537
subst 12501 12503 12102 12525 12538
refl 12489
law 12540
subst 12500 12488 12102 12539 12541
subst 12492 12493 12117 12498 12542
+ 12474 1
* 112 12544
+ 12490 311
= 12545 12546
spec 11005 12470 11006
spec 12547 5 12548
subst 12487 12489 12117 12543 12549
refl 12484
law 12551
subst 12486 12479 12117 12550 12552
+ 1 12481
= 12482 12554
refl 12480
law 12556
subst 12555 70 6432 12226 12557
subst 12483 12484 12123 12553 12558
spec 11005 1 11006
spec 10184 12471 12560
subst 12478 12480 12123 12559 12561
subst 12478 12123 12104 12140 12562
= 12097 311
= 12096 1
+ 12471 1
+ 12475 5
= 12567 1
+ 12470 13
+ 12474 8
+ 5 12544
= 12570 12571
* 17 10813
+ 12573 8
+ 12573 1
+ 5 12575
= 12574 12576
all 12577
spec 34 12470 1905
spec 12578 1 12579
spec 12572 5 12580
+ 12470 8
+ 12474 18
= 12583 12544
refl 12582
law 12585
subst 12584 8 13 10374 12586
+ 12475 1
+ 12474 25
= 12588 12589
+ 12573 5
+ 12591 1
= 12592 12574
all 12593
spec 23 12470 1905
spec 12594 5 12595
spec 12590 1 12596
subst 12568 12582 12569 12587 12597
subst 12568 12569 12472 12581 12598
= 12096 13
= 12095 1
* 5 12111
* 17 12114
= 12603 1
+ 5 12470
spec 9517 12470 9518
* 5 6432
+ 10168 12607
* 17 10787
+ 10171 12609
= 12610 1
+ 5 12607
+ 17 12609
= 12613 25
= 12609 1
* 64 17
spec 11105 17 11106
* 59 17
* 69 112
= 12619 1113
refl 12618
law 12621
subst 12620 59 64 12194 12622
= 1 12619
spec 84 17 12204
subst 12624 12618 12607 12625 12622
subst 12615 12618 12616 12623 12626
subst 12615 12616 12470 12617 12627
refl 12612
law 12629
subst 12614 12607 12470 12628 12630
+ 1 12609
= 12610 12632
refl 12608
law 12634
subst 12633 10168 5 4988 12635
subst 12611 12612 12605 12631 12636
spec 10200 6432 10201
subst 12604 12608 12605 12637 12638
subst 12604 12605 12471 12606 12639
= 12095 70
refl 460
law 12642
subst 12641 459 12111 12345 12643
subst 12601 12602 12471 12640 12644
refl 461
law 12646
subst 12600 460 12471 12645 12647
subst 12565 12566 12472 12599 12648
refl 462
law 12650
subst 12564 461 12472 12649 12651
subst 12469 12473 12104 12563 12652
refl 463
law 12654
subst 12468 462 12104 12653 12655
subst 12099 12450 12387 12467 12656
subst 12099 12387 12105 12449 12657
subst 12099 12105 465 12386 12658
gen 12659
gen 12660
gen 12661
mp 469 12093 12662
intro 12663
* 6852 5
* 7479 1
s 12666
= 12665 12667
imp 12668 89
all 12669
imp 12670 89
imp 12671 89
all 12672
imp 12673 89
= 58 252
imp 12675 89
all 12676
spec 8223 193 1905
spec 293 1 1905
mp 293 12678 12679
= 113 127
imp 12681 89
all 12682
imp 12683 89
imp 692 186
imp 3451 12685
spec 3846 17 3847
spec 12686 112 12687
+ 193 5
= 12689 17
spec 478 5 1905
+ 6 17
= 12692 1
+ 51 13
+ 168 5
= 1 12695
= 12695 1
+ 5219 5
= 12698 1
+ 51 18
= 12700 289
refl 11622
law 12702
subst 12701 8 13 10374 12703
+ 5219 1
+ 51 25
= 12705 12706
spec 12149 5 12150
spec 12707 1 12708
subst 12699 11622 12694 12704 12709
= 12695 13
= 168 1
+ 5 51
spec 9517 51 9518
= 1 5247
= 5247 1
+ 5 0
s 12717
= 5255 193
add0 5
law 12720
refl 12718
law 12722
subst 12719 12717 5 12721 12723
addS 5 0
law 12725
subst 12716 12718 6 12724 12726
refl 12713
law 12728
subst 12715 12713 6 12727 12729
subst 12712 12713 10332 12714 12730
refl 7
law 12732
subst 12711 6 10332 12731 12733
subst 12697 12147 12694 12710 12734
subst 12696 7 12694 12735 12733
+ 289 5
spec 12149 1 12150
spec 12148 5 12738
= 12692 42
= 6 1
+ 1 51
spec 15 1 1905
spec 14 51 12743
= 1 12713
= 12713 1
+ 1 0
s 12747
= 12718 193
add0 1
law 12750
refl 12748
law 12752
subst 12749 12747 1 12751 12753
addS 1 0
law 12755
subst 12746 12748 193 12754 12756
refl 12742
law 12758
subst 12745 12742 193 12757 12759
subst 12741 12742 289 12744 12760
refl 12689
law 12762
subst 12740 193 289 12761 12763
subst 12693 12737 12694 12739 12764
subst 12693 12694 7 12736 12765
subst 12693 7 17 1905 12766
mp 12690 12691 12767
intro 12768
mp 480 12688 12769
mp 12684 12770 1905
mp 950 12680 12771
* 8377 5
s 12016
= 12773 12774
imp 12775 89
all 12776
imp 12777 89
imp 12778 89
all 12779
imp 12780 89
* 6852 1
* 6851 6851
* 6851 12783
s 12784
= 12782 12785
imp 12786 89
all 12787
= 289 6851
imp 12789 89
all 12790
imp 12791 89
spec 404 437 1905
= 289 625
imp 12794 89
all 12795
imp 12796 89
imp 302 12797
imp 9695 12798
spec 309 168 1905
spec 12799 252 12800
mp 9691 12801 9726
mp 8270 12802 1905
mp 12792 12793 12803
* 620 747
s 12805
* 12806 5
s 12001
= 12807 12808
imp 12809 89
all 12810
imp 12811 89
imp 12812 89
all 12813
imp 12814 89
* 618 17
* 618 8376
* 12816 12817
+ 12818 5
* 8377 12819
= 12820 12774
imp 12821 89
all 12822
imp 12823 89
* 356 6851
* 4627 12825
+ 12826 1
spec 12813 12827 1905
* 6852 12827
* 7479 12826
s 12830
= 12829 12831
spec 12822 12826 1905
= 12820 1
* 6852 12826
+ 12835 12782
* 8377 12818
+ 12837 12773
= 12838 1
+ 12835 12785
* 8376 8376
* 8376 12841
s 12842
+ 12837 12843
= 12844 1
* 570 12826
s 12846
+ 12835 12847
* 7417 12818
s 12849
+ 12837 12850
= 12851 1
+ 6852 570
* 12853 12826
s 12854
+ 8377 7417
* 12856 12818
s 12857
* 1 12818
s 12859
= 12858 12860
= 1 7508
= 7508 1
+ 356 168
* 12864 569
s 12865
+ 618 356
* 12867 576
s 12868
= 12869 1
+ 6851 570
s 12871
= 1 12856
+ 8377 1
+ 8376 1
s 12875
= 12874 12876
spec 11 6851 1905
spec 12877 570 12878
refl 12853
law 12880
subst 12873 12853 12872 12879 12881
= 12869 193
* 12867 1
+ 628 361
= 12884 12885
+ 620 5
* 12887 1
+ 8978 59
= 12888 12889
all 12890
spec 80 356 1905
spec 12891 168 12892
spec 12886 569 12893
refl 12866
law 12895
subst 12883 12865 12871 12894 12896
subst 12870 12872 12853 12882 12897
s 2904
= 7508 12899
+ 356 17
s 12901
= 1 12867
addS 356 17
law 12904
refl 12864
law 12906
subst 12903 12864 12902 12905 12907
= 620 193
+ 618 112
= 1 12910
refl 12901
law 12912
subst 12911 12901 127 1905 12913
refl 618
law 12915
subst 12909 127 12901 12914 12916
subst 10343 12902 12864 12908 12917
refl 7479
law 12919
subst 12900 618 12864 12918 12920
subst 12863 12866 12853 12898 12921
subst 12862 7479 12853 12922 12920
refl 12855
law 12924
subst 12861 12853 7479 12923 12925
+ 12835 12846
s 12927
+ 12837 12849
s 12929
= 12930 193
= 1 12857
* 12856 1
* 8377 1
* 7417 1
+ 12934 12935
= 12933 12936
+ 12806 5
* 12938 1
* 12806 1
+ 12940 59
= 12939 12941
all 12942
spec 80 6852 1905
spec 12943 570 12944
spec 12937 12826 12945
refl 12854
law 12947
subst 12932 12854 12927 12946 12948
refl 12928
law 12950
subst 12931 12927 12854 12949 12951
addS 12835 12846
law 12953
subst 12852 12928 12855 12952 12954
subst 12852 12855 12831 12926 12955
+ 12837 193
= 12844 12957
= 1 12849
= 12849 1
* 168 4627
* 569 12825
* 12961 12962
* 576 12817
* 1 12964
= 12965 12842
* 356 12816
= 1 12967
= 12967 1
* 168 5
* 356 12970
* 356 17
* 618 12972
= 12973 628
refl 12971
law 12975
subst 12974 12970 569 1905 12976
+ 12474 10787
+ 10811 12978
+ 5 12979
= 1 12973
= 12973 1
+ 5 10811
* 5221 12983
* 5277 10794
= 12985 1
+ 12983 12978
+ 10794 1
+ 17 12166
= 12988 12989
spec 10075 10811 10076
spec 12990 12978 12991
* 51 12983
* 112 12983
+ 12993 12994
* 51 10794
* 127 10794
+ 12996 12997
= 12998 1
+ 12983 12994
+ 10794 12997
= 13001 12988
= 12997 1
+ 10787 12474
+ 1 6601
= 12134 13005
spec 15 10787 1905
spec 13006 12474 13007
* 112 10811
+ 148 13009
* 127 10789
+ 146 13011
= 13012 1
+ 10787 13009
+ 6601 13011
= 13015 12134
= 13011 1
* 5 406
* 17 4911
= 13019 70
refl 13018
law 13021
subst 13020 406 10789 11192 13022
* 10787 17
* 6601 1
* 17 4512
= 13025 13026
spec 12202 112 12203
spec 13027 17 13028
* 148 17
* 146 112
= 13031 1113
refl 13030
law 13033
subst 13032 148 10787 11520 13034
= 1 13031
* 146 1
* 127 70
= 13037 13038
spec 5168 5 5169
spec 13039 17 13040
subst 13036 13030 13009 13041 13034
subst 13017 13030 13024 13035 13042
subst 13017 13024 13018 13029 13043
subst 13017 13018 12474 13023 13044
refl 13014
law 13046
subst 13016 13009 12474 13045 13047
+ 1 13011
= 13012 13049
refl 13010
law 13051
subst 13050 148 10787 11520 13052
subst 13013 13014 13004 13048 13053
* 127 25
+ 146 4512
= 13055 13056
* 252 8
+ 5164 4517
= 13058 13059
all 13060
spec 74 112 1905
spec 13061 5 13062
spec 13057 10811 13063
subst 13003 13010 13004 13054 13064
subst 13003 13004 12978 13008 13065
refl 13000
law 13067
subst 13002 12994 12978 13066 13068
+ 1 12997
= 12998 13070
= 12996 1
* 51 10811
+ 218 13073
+ 5814 11566
= 13075 1
+ 5 13073
+ 17 11566
= 13078 25
spec 56 10811 1905
refl 13077
law 13081
subst 13079 13073 10811 13080 13082
+ 1 11566
= 13075 13084
refl 13074
law 13086
subst 13085 218 5 11580 13087
subst 13076 13077 12983 13083 13088
spec 11587 10811 11593
subst 13072 13074 12983 13089 13090
refl 12995
law 13092
subst 13071 12993 12983 13091 13093
subst 12999 13000 12987 13069 13094
spec 11687 12983 11688
subst 12986 12995 12987 13095 13096
subst 12986 12987 12980 12992 13097
* 5221 12970
* 5277 12972
= 13100 11685
= 12972 1
* 5219 5
* 5221 17
= 13104 1
+ 218 69
+ 5814 406
= 13107 1
+ 5 69
+ 17 406
= 13110 25
refl 13109
law 13112
subst 13111 69 10811 12375 13113
= 13107 12499
refl 13106
law 13116
subst 13115 218 5 11580 13117
subst 13108 13109 12983 13114 13118
= 11667 11670
spec 10336 17 10337
spec 13120 5 13121
subst 13105 13106 12983 13119 13122
= 12972 6432
refl 12970
law 13125
subst 13124 168 5219 5267 13126
subst 13102 13103 12983 13123 13127
refl 13099
law 13129
subst 13101 12970 12983 13128 13130
* 1 12972
= 12973 13132
subst 13133 356 5221 11166 12976
subst 12982 13099 12984 13131 13134
subst 12982 12984 12980 13098 13135
subst 12981 12971 12980 13136 12976
+ 5 10787
* 5219 13138
+ 17 6601
* 5221 13140
= 13141 1
+ 10811 12474
+ 13138 13143
+ 10789 12573
+ 13140 13145
= 13146 1
+ 10787 13143
+ 5 13148
+ 6601 13145
+ 17 13150
= 13151 25
= 13150 1
+ 10811 13004
+ 6601 12573
+ 10789 13155
= 13156 12166
refl 13154
law 13158
subst 13157 13004 12978 13008 13159
+ 6601 12166
+ 10789 12134
= 13161 13162
+ 854 8
+ 854 1
+ 5 13165
= 13164 13166
all 13167
spec 34 10787 1905
spec 13168 10811 13169
spec 13163 12474 13170
subst 13153 13154 12979 13160 13171
refl 13149
law 13173
subst 13152 13148 12979 13172 13174
+ 13140 1
+ 17 12134
= 13176 13177
spec 10075 10787 10076
spec 13178 13143 13179
subst 13147 13149 12980 13175 13180
* 51 13138
* 17 13138
+ 13182 13183
* 51 13140
* 112 13140
+ 13185 13186
= 13187 1
+ 13138 13183
+ 13140 13186
= 13190 13176
= 13186 1
+ 69 12609
* 112 6601
+ 406 13194
= 13195 1
+ 10811 12609
+ 10789 13194
= 13198 12166
= 13194 1
* 10811 112
spec 12240 112 12241
* 406 127
= 13203 4435
refl 12619
law 13205
subst 13204 69 10811 12375 13206
= 1 13203
spec 12517 112 12518
subst 13208 12619 12609 13209 13206
subst 13200 12619 13201 13207 13210
subst 13200 13201 12474 13202 13211
refl 13197
law 13213
subst 13199 12609 12474 13212 13214
+ 1 13194
= 13195 13216
refl 13193
law 13218
subst 13217 69 10811 12375 13219
subst 13196 13197 13143 13215 13220
* 112 25
+ 406 311
= 13222 13223
spec 11005 5 11006
spec 13224 10787 13225
subst 13192 13193 13143 13221 13226
refl 13189
law 13228
subst 13191 13183 13143 13227 13229
+ 1 13186
= 13187 13231
= 13185 1
+ 218 12277
* 51 6601
+ 5814 13235
= 13236 1
+ 5 12277
+ 17 13235
= 13239 25
spec 56 10787 1905
refl 13238
law 13242
subst 13240 12277 10787 13241 13243
+ 1 13235
= 13236 13245
refl 13234
law 13247
subst 13246 218 5 11580 13248
subst 13237 13238 13138 13244 13249
spec 11587 10787 11593
subst 13233 13234 13138 13250 13251
refl 13184
law 13253
subst 13232 13182 13138 13252 13254
subst 13188 13189 13144 13230 13255
spec 13120 13138 13121
subst 13142 13184 13144 13256 13257
subst 13142 13144 12980 13181 13258
* 5219 4627
* 5221 12816
= 13261 11667
= 12816 1
* 5221 5
* 5277 17
= 13265 1
+ 218 148
+ 5814 146
= 13268 1
+ 5 148
+ 17 146
= 13271 25
refl 13270
law 13273
subst 13272 148 10787 11520 13274
+ 1 146
= 13268 13276
refl 13267
law 13278
subst 13277 218 5 11580 13279
subst 13269 13270 13138 13275 13280
spec 11687 5 11688
subst 13266 13267 13138 13281 13282
= 12816 6432
refl 4627
law 13285
subst 13284 356 5221 11166 13286
subst 13263 13264 13138 13283 13287
refl 13260
law 13289
subst 13262 4627 13138 13288 13290
* 1 12816
= 12967 13292
refl 12961
law 13294
subst 13293 168 5219 5267 13295
subst 12969 13260 13139 13291 13296
subst 12969 13139 12980 13259 13297
subst 12969 12980 12971 13137 13298
subst 12969 12971 6851 12977 13299
subst 12968 12961 6851 13300 13295
* 8376 1
= 13302 12842
= 1 12964
= 12964 1
* 569 356
* 13306 6851
* 576 618
* 13308 8376
* 1 8376
= 13309 13310
* 576 1
= 13312 2904
spec 66 569 1905
spec 13313 356 13314
refl 13307
law 13316
subst 13311 13306 6851 13315 13317
= 1 13309
* 13308 1
* 576 628
= 13320 13321
* 747 5
* 13323 1
* 747 59
= 13324 13325
all 13326
spec 86 569 1905
spec 13327 356 13328
spec 13322 6851 13329
subst 13319 13307 12962 13330 13317
subst 13305 13307 12783 13318 13331
refl 12962
law 13333
subst 13304 12962 12783 13332 13334
refl 12784
law 13336
subst 13303 12783 12962 13335 13337
subst 12966 6851 12961 13301 13338
* 12816 1
* 7417 13340
* 12967 13312
= 13341 13342
* 7463 59
* 747 1
* 625 13345
= 13344 13346
all 13347
* 5728 59
* 1086 70
= 13349 13350
all 13351
all 13352
spec 412 168 1905
spec 13353 569 13354
spec 13348 4627 13355
spec 13343 12825 13356
subst 12960 12963 12784 13339 13357
refl 12846
law 13359
subst 12959 12846 12784 13358 13360
refl 12840
law 13362
subst 12958 12784 12846 13361 13363
subst 12845 12848 12831 12956 13364
+ 12837 1
= 12838 13366
refl 12836
law 13368
subst 13367 12782 12785 1905 13369
subst 12839 12840 12831 13365 13370
+ 12818 1
* 8377 13372
+ 12837 12934
= 13373 13374
* 12806 8
+ 12807 12940
= 13376 13377
all 13378
spec 74 6852 1905
spec 13379 12826 13380
spec 13375 1 13381
subst 12834 12836 12831 13371 13382
mp 12832 12833 13383
intro 13384
mp 12824 12828 13385
intro 13386
mp 12815 1905 13387
intro 13388
gen 13389
mp 12788 12804 13390
intro 13391
dne 13392
mp 12781 1905 13393
intro 13394
gen 13395
mp 12677 12772 13396
intro 13397
dne 13398
mp 12674 1905 13399
intro 13400
gen 13401
mp 435 1905 13402
intro 13403
dne 13404
intro 13405
intro 13406
intro 13407
intro 13408
gen 13409
gen 13410
gen 13411
gen 13412
mp 458 12664 13413
intro 13414
* 4911 69
= 13416 1
* 112 83
* 112 69
* 127 13419
= 13420 1
* 112 11104
* 146 148
= 1 13423
spec 13039 70 13040
refl 408
law 13426
subst 13424 408 13422 13425 13427
= 13420 4512
= 13419 1
* 17 148
= 1 13431
= 13431 1
= 13431 70
refl 11104
law 13435
subst 13434 70 6432 12226 13436
subst 13433 12607 12470 12628 13437
subst 13432 11104 12470 13438 13436
* 17 64
= 13009 1
* 1 69
= 13018 59
refl 13442
law 13444
subst 13443 69 10811 12375 13445
* 6432 5
spec 12218 5 12219
* 70 5
= 13030 6432
refl 13449
law 13451
subst 13450 70 6432 12226 13452
= 1 13030
spec 12201 5 12231
subst 13454 13449 13440 13455 13452
subst 13441 13449 13447 13453 13456
subst 13441 13447 13442 13448 13457
subst 13441 13442 12470 13446 13458
= 13419 311
refl 83
law 13461
subst 13460 59 64 12194 13462
subst 13430 13440 12470 13459 13463
subst 13430 12470 11104 13439 13464
refl 13418
law 13466
subst 13429 83 11104 13465 13467
subst 13421 13422 408 13428 13468
spec 11500 59 11501
subst 13417 13418 408 13469 13470
gen 13471
gen 13472
gen 13473
gen 13474
mp 413 13415 13475
intro 13476
spec 395 1 1905
mp 302 13478 1905
* 168 1
* 17 12100
s 13481
= 13480 13482
imp 13483 89
all 13484
imp 13485 89
s 59
* 6 13487
= 13488 399
spec 13484 13487 1905
s 64
* 193 13491
* 1 1
* 1 13493
s 13494
= 13492 13495
subst 2745 5 193 1905 2765
* 6 5
s 13498
* 7094 13499
= 13500 1
+ 13493 13494
+ 13493 13502
+ 13493 13503
+ 1 13504
+ 1 13505
+ 1 13506
+ 51 13507
+ 51 13508
* 193 193
* 193 13510
s 13511
* 6 6
* 6 13513
s 13514
= 1 13515
= 13515 1
+ 13508 51
+ 397 398
+ 397 13519
+ 397 13520
+ 5 13521
+ 5 13522
+ 5 13523
+ 51 13524
+ 13525 51
= 13526 1
+ 13507 51
+ 51 13528
+ 13524 51
+ 51 13530
= 13531 289
= 13530 1
+ 51 13506
+ 1 13534
spec 11623 13506 11625
+ 13506 51
+ 1 13537
+ 13523 51
+ 5 13539
= 13540 8
= 13539 1
+ 51 13505
+ 1 13543
spec 11623 13505 11625
+ 13505 51
+ 1 13546
+ 13522 51
+ 5 13548
= 13549 8
= 13548 1
+ 51 13504
+ 1 13552
spec 11623 13504 11625
+ 13504 51
+ 1 13555
+ 13521 51
+ 5 13557
= 13558 8
= 13557 1
+ 51 13503
+ 13493 13561
+ 397 289
+ 397 1
+ 51 13564
= 13563 13565
+ 12100 8
+ 12100 1
+ 5 13568
= 13567 13569
all 13570
spec 34 13493 1905
spec 13571 51 13572
spec 13566 13503 13573
+ 13503 51
+ 13493 13575
+ 13520 51
+ 397 13577
= 13578 13564
= 13577 1
+ 51 13502
+ 13493 13581
spec 13566 13502 13573
+ 13502 51
+ 13493 13584
+ 13519 51
+ 397 13586
= 13587 13564
= 13586 1
+ 51 13494
+ 13493 13590
spec 13566 13494 13573
+ 13494 51
+ 13493 13593
+ 398 51
+ 397 13595
= 13596 13564
+ 398 1
+ 1 398
= 13598 13599
spec 15 13494 1905
spec 13600 51 13601
refl 13594
law 13603
subst 13597 13593 13590 13602 13604
+ 13519 1
+ 397 13598
= 13606 13607
+ 12100 5
+ 13609 1
= 13610 13567
all 13611
spec 23 13493 1905
spec 13612 13494 13613
spec 13608 51 13614
subst 13589 13594 13591 13605 13615
subst 13589 13591 13581 13592 13616
refl 13585
law 13618
subst 13588 13584 13581 13617 13619
+ 13520 1
+ 397 13606
= 13621 13622
spec 13612 13502 13613
spec 13623 51 13624
subst 13580 13585 13582 13620 13625
subst 13580 13582 13561 13583 13626
refl 13576
law 13628
subst 13579 13575 13561 13627 13629
+ 13521 1
+ 397 13621
= 13631 13632
spec 13612 13503 13613
spec 13633 51 13634
subst 13560 13576 13562 13630 13635
subst 13560 13562 13552 13574 13636
refl 13556
law 13638
subst 13559 13555 13552 13637 13639
+ 13522 1
+ 5 13631
= 13641 13642
spec 22 13504 10117
spec 13643 51 13644
subst 13551 13556 13553 13640 13645
subst 13551 13553 13543 13554 13646
refl 13547
law 13648
subst 13550 13546 13543 13647 13649
+ 13523 1
+ 5 13641
= 13651 13652
spec 22 13505 10117
spec 13653 51 13654
subst 13542 13547 13544 13650 13655
subst 13542 13544 13534 13545 13656
refl 13538
law 13658
subst 13541 13537 13534 13657 13659
+ 13524 1
+ 5 13651
= 13661 13662
spec 22 13506 10117
spec 13663 51 13664
subst 13533 13538 13535 13660 13665
subst 13533 13535 13508 13536 13666
refl 13529
law 13668
subst 13532 13528 13508 13667 13669
+ 13525 1
+ 51 13661
= 13671 13672
spec 12149 13507 12150
spec 13673 51 13674
subst 13527 13529 13509 13670 13675
s 13508
= 1 13526
+ 13508 0
s 13679
+ 13525 0
s 13681
= 13682 193
add0 13508
law 13684
refl 13680
law 13686
subst 13683 13679 13508 13685 13687
addS 13508 0
law 13689
subst 13527 13680 13677 13688 13690
refl 13518
law 13692
subst 13678 13518 13677 13691 13693
= 13515 193
= 13514 1
+ 1 13493
+ 1 13697
+ 51 13698
* 289 13699
+ 5 397
+ 5 13701
+ 51 13702
* 10332 13703
= 13704 1
+ 1 13503
+ 13699 13706
+ 5 13520
+ 13703 13708
= 13709 1
+ 13698 13706
+ 51 13711
+ 13702 13708
+ 51 13713
= 13714 289
= 13713 1
+ 13697 13706
+ 1 13717
+ 13701 13708
+ 5 13719
= 13720 8
= 13719 1
+ 13493 13706
+ 1 13723
+ 397 13708
+ 5 13725
= 13726 8
+ 397 8
+ 5 13564
= 13728 13729
spec 13571 1 13572
spec 13730 13503 13731
refl 13724
law 13733
subst 13727 13723 13505 13732 13734
+ 13701 1
= 13736 13729
spec 22 13493 10117
spec 13737 13706 13738
subst 13722 13724 13506 13735 13739
refl 13718
law 13741
subst 13721 13717 13506 13740 13742
+ 13702 1
+ 5 13736
= 13744 13745
spec 22 13697 10117
spec 13746 13706 13747
subst 13716 13718 13507 13743 13748
refl 13712
law 13750
subst 13715 13711 13507 13749 13751
+ 13703 1
+ 51 13744
= 13753 13754
spec 12149 13698 12150
spec 13755 13706 13756
subst 13710 13712 13508 13752 13757
* 51 13699
* 1 13699
+ 13759 13760
* 51 13703
* 5 13703
+ 13762 13763
= 13764 1
+ 13699 13760
+ 13703 13763
= 13767 13753
= 13763 1
* 1 13698
+ 52 13770
* 5 13702
+ 10168 13772
= 13773 1
+ 1 13770
+ 5 13772
= 13776 8
= 13772 1
* 1 13697
+ 13493 13779
* 5 13701
+ 397 13781
= 13782 13564
* 5 8
+ 397 59
= 13784 13785
spec 73 1 10221
spec 13786 13493 13787
refl 13780
law 13789
subst 13783 13779 13502 13788 13790
spec 13786 13697 13787
subst 13778 13780 13503 13791 13792
refl 13775
law 13794
subst 13777 13770 13503 13793 13795
+ 1 13772
= 13773 13797
refl 13771
law 13799
subst 13798 52 1 10229 13800
subst 13774 13775 13706 13796 13801
spec 10236 13698 10237
subst 13769 13771 13706 13802 13803
refl 13766
law 13805
subst 13768 13760 13706 13804 13806
+ 1 13763
= 13764 13808
= 13762 1
* 51 13698
+ 12274 13811
* 51 13702
+ 12274 13813
= 13814 1
+ 51 13811
+ 51 13813
= 13817 289
= 13813 1
* 51 13697
+ 55 13820
* 51 13701
+ 218 13822
= 13823 1
+ 1 13820
+ 5 13822
= 13826 8
= 13822 1
* 51 13493
+ 55 13829
* 51 397
+ 218 13831
= 13832 1
+ 1 13829
+ 5 13831
= 13835 8
spec 56 13493 1905
refl 13834
law 13838
subst 13836 13829 13493 13837 13839
+ 1 13831
= 13832 13841
refl 13830
law 13843
subst 13842 55 1 10718 13844
subst 13833 13834 13697 13840 13845
spec 11591 1 11592
spec 11590 13493 13847
subst 13828 13830 13697 13846 13848
refl 13825
law 13850
subst 13827 13820 13697 13849 13851
+ 1 13822
= 13823 13853
refl 13821
law 13855
subst 13854 55 1 10718 13856
subst 13824 13825 13698 13852 13857
spec 11590 13697 13847
subst 13819 13821 13698 13858 13859
refl 13816
law 13861
subst 13818 13811 13698 13860 13862
+ 1 13813
= 13814 13864
refl 13812
law 13866
subst 13865 12274 51 12289 13867
subst 13815 13816 13699 13863 13868
spec 12296 13698 12297
subst 13810 13812 13699 13869 13870
refl 13761
law 13872
subst 13809 13759 13699 13871 13873
subst 13765 13766 13707 13807 13874
spec 10336 1 10337
spec 10335 13699 13876
subst 13705 13761 13707 13875 13877
subst 13705 13707 13508 13758 13878
* 289 13510
* 10332 13513
= 13881 10333
= 13513 1
* 289 289
* 10332 10332
= 13885 1
+ 289 13697
spec 12148 13697 12738
* 1 289
+ 12294 13889
* 51 10332
* 5 10332
+ 13891 13892
= 13893 1
+ 289 13889
+ 10332 13892
= 13896 12147
= 13892 1
+ 52 13493
+ 10168 397
+ 1 397
= 13900 13901
refl 13899
law 13903
subst 13902 52 1 10229 13904
spec 10236 1 10237
subst 13898 13899 13697 13905 13906
refl 13895
law 13908
subst 13897 13889 13697 13907 13909
+ 1 13892
= 13893 13911
= 13891 1
+ 12274 218
= 13914 1
+ 51 55
+ 51 218
= 13917 289
refl 13916
law 13919
subst 13918 55 1 10718 13920
+ 1 218
= 13914 13922
refl 12295
law 13924
subst 13923 12274 51 12289 13925
subst 13915 13916 289 13921 13926
spec 12296 1 12297
subst 13913 12295 289 13927 13928
refl 13890
law 13930
subst 13912 12294 289 13929 13931
subst 13894 13895 13887 13910 13932
spec 10335 289 13876
subst 13886 13890 13887 13933 13934
subst 13886 13887 13699 13888 13935
* 289 193
* 10332 6
= 13938 10333
refl 13937
law 13940
subst 13939 193 289 12761 13941
* 1 6
= 13513 13943
refl 13510
law 13945
subst 13944 193 289 12761 13946
subst 13883 13937 13884 13942 13947
subst 13883 13884 13699 13936 13948
refl 13880
law 13950
subst 13882 13510 13699 13949 13951
* 1 13513
= 13514 13953
refl 13511
law 13955
subst 13954 193 289 12761 13956
subst 13696 13880 13700 13952 13957
subst 13696 13700 13508 13879 13958
refl 13512
law 13960
subst 13695 13511 13508 13959 13961
subst 13517 13677 13518 13694 13962
subst 13517 13518 13509 13676 13963
subst 13516 13512 13509 13964 13961
+ 51 289
+ 51 13697
* 13966 13967
+ 51 10332
+ 51 13701
* 13969 13970
= 13971 1
+ 1 13706
+ 51 13973
+ 13967 13974
+ 5 13708
+ 51 13976
+ 13970 13977
= 13978 1
+ 13697 13974
+ 51 13980
+ 13701 13977
+ 51 13982
= 13983 289
= 13982 1
+ 13493 13974
+ 1 13986
+ 397 13977
+ 5 13988
= 13989 8
= 13988 1
+ 13493 13973
+ 51 13992
+ 397 13976
+ 51 13994
= 13995 289
= 13994 1
spec 13730 13706 13731
subst 13997 13724 13506 13735 13998
refl 13993
law 14000
subst 13996 13992 13506 13999 14001
spec 13566 13973 13573
subst 13991 13993 13534 14002 14003
refl 13987
law 14005
subst 13990 13986 13534 14004 14006
spec 13737 13974 13738
subst 13985 13987 13535 14007 14008
subst 13985 13535 13508 13536 14009
refl 13981
law 14011
subst 13984 13980 13508 14010 14012
+ 13970 1
+ 51 13736
= 14014 14015
spec 12149 13697 12150
spec 14016 13974 14017
subst 13979 13981 13509 14013 14018
* 51 13967
* 289 13967
+ 14020 14021
* 51 13970
* 10332 13970
+ 14023 14024
= 14025 1
+ 13967 14021
+ 13970 14024
= 14028 14014
= 14024 1
+ 1 13502
+ 13967 14031
+ 5 13519
+ 13970 14033
= 14034 1
+ 13697 14031
+ 51 14036
+ 13701 14033
+ 51 14038
= 14039 289
= 14038 1
+ 13493 14031
+ 1 14042
+ 397 14033
+ 5 14044
= 14045 8
spec 13730 13502 13731
refl 14043
law 14048
subst 14046 14042 13706 14047 14049
spec 13737 14031 13738
subst 14041 14043 13973 14050 14051
refl 14037
law 14053
subst 14040 14036 13973 14052 14054
spec 14016 14031 14017
subst 14035 14037 13974 14055 14056
* 1 13967
+ 14020 14058
* 5 13970
+ 14023 14060
= 14061 1
+ 13967 14058
+ 13970 14060
= 14064 14014
= 14060 1
+ 52 13779
+ 10168 13781
= 14068 1
+ 1 13779
+ 5 13781
= 14071 8
refl 14070
law 14073
subst 14072 13779 13502 13788 14074
+ 1 13781
= 14068 14076
refl 14067
law 14078
subst 14077 52 1 10229 14079
subst 14069 14070 14031 14075 14080
spec 10236 13697 10237
subst 14066 14067 14031 14081 14082
refl 14063
law 14084
subst 14065 14058 14031 14083 14085
+ 1 14060
= 14061 14087
= 14023 1
+ 12274 13820
+ 12274 13822
= 14091 1
+ 51 13820
+ 51 13822
= 14094 289
refl 14093
law 14096
subst 14095 13820 13697 13849 14097
= 14091 13853
refl 14090
law 14100
subst 14099 12274 51 12289 14101
subst 14092 14093 13967 14098 14102
spec 12296 13697 12297
subst 14089 14090 13967 14103 14104
refl 14059
law 14106
subst 14088 14020 13967 14105 14107
subst 14062 14063 14032 14086 14108
spec 10335 13967 13876
subst 14030 14059 14032 14109 14110
subst 14030 14032 13974 14057 14111
refl 14027
law 14113
subst 14029 14021 13974 14112 14114
+ 1 14024
= 14025 14116
refl 14022
law 14118
subst 14117 14020 13967 14105 14119
subst 14026 14027 13975 14115 14120
* 13969 1
+ 55 10333
= 14122 14123
spec 10336 289 10337
spec 14124 13967 14125
subst 13972 14022 13975 14121 14126
subst 13972 13975 13509 14019 14127
* 193 1
s 14129
* 13966 14130
* 13969 13499
= 14132 14122
= 13499 1
+ 13697 51
+ 13701 51
= 14136 1
+ 51 13493
+ 1 14138
spec 11623 13493 11625
+ 13493 51
+ 1 14141
+ 397 51
+ 5 14143
= 14144 8
= 13564 13901
spec 15 13493 1905
spec 14146 51 14147
refl 14142
law 14149
subst 14145 14141 14138 14148 14150
spec 13737 51 13738
subst 14137 14142 14139 14151 14152
subst 14137 14139 13967 14140 14153
s 13697
= 1 14136
+ 13697 0
s 14157
+ 13701 0
s 14159
= 14160 193
add0 13697
law 14162
refl 14158
law 14164
subst 14161 14157 13697 14163 14165
addS 13697 0
law 14167
subst 14137 14158 14155 14166 14168
refl 14135
law 14170
subst 14156 14135 14155 14169 14171
= 13499 193
= 13498 1
* 289 1
* 10332 5
= 14176 1
+ 55 13493
+ 218 397
= 14179 13901
refl 14178
law 14181
subst 14180 55 1 10718 14182
spec 10335 1 13876
subst 14177 14178 13697 14183 14184
= 13498 64
refl 14129
law 14187
subst 14186 193 289 12761 14188
subst 14174 14175 13697 14185 14189
refl 14130
law 14191
subst 14173 14129 13697 14190 14192
subst 14134 14155 14135 14172 14193
subst 14134 14135 13967 14154 14194
refl 14131
law 14196
subst 14133 14130 13967 14195 14197
* 1 13499
= 13500 14199
s 193
= 7094 1
+ 289 51
+ 10332 51
= 14204 1
+ 51 12742
+ 51 12713
= 14207 289
refl 14206
law 14209
subst 14208 12742 289 12744 14210
spec 12148 51 12738
subst 14205 14206 13966 14211 14212
s 289
= 1 14204
+ 289 0
s 14216
+ 10332 0
s 14218
= 14219 193
add0 289
law 14221
refl 14217
law 14223
subst 14220 14216 289 14222 14224
addS 289 0
law 14226
subst 14205 14217 14214 14225 14227
refl 14203
law 14229
subst 14215 14203 14214 14228 14230
= 7094 193
refl 14201
law 14233
subst 14232 193 289 12761 14234
subst 14202 14214 14203 14231 14235
subst 14202 14203 13966 14213 14236
* 14201 14130
refl 14238
law 14239
subst 14200 14201 13966 14237 14240
subst 13501 14131 13968 14198 14241
subst 13501 13968 13509 14128 14242
subst 13501 13509 13512 13965 14243
subst 13496 193 5 13497 14244
mp 13489 13490 14245
intro 14246
mp 13486 1905 14247
intro 14248
gen 14249
mp 196 13479 14250
intro 14251
dne 14252
intro 14253
gen 14254
mp 405 13477 14255
intro 14256
spec 198 1 1905
mp 302 4385 1905
mp 4381 14259 4392
intro 14260
mp 192 14258 14261
intro 14262
gen 14263
mp 396 14257 14264
intro 14265
imp 383 89
all 14267
= 8770 17
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 673 14273
imp 14274 89
imp 14275 89
all 14276
imp 14277 89
* 193 5
spec 373 14279 1905
spec 14278 17 14280
imp 681 89
all 14282
imp 14283 89
spec 14282 1 1905
imp 8777 681
* 438 1
+ 14287 5
= 14288 569
imp 14289 89
all 14290
imp 14291 89
imp 14292 89
imp 6566 14293
imp 14294 89
imp 14295 6575
all 14296
= 376 576
imp 14298 89
all 14299
imp 14300 89
imp 14301 89
imp 242 14302
imp 14303 89
= 576 244
imp 14305 89
all 14306
imp 14307 89
imp 14308 89
imp 242 14309
imp 14310 89
imp 14304 14311
all 14312
all 14313
spec 387 112 1905
spec 14314 17 14315
spec 14297 5 14316
spec 14286 1 14317
mp 383 14318 1905
mp 251 14285 14319
intro 14320
mp 14284 1905 14321
intro 14322
gen 14323
mp 14268 14281 14324
intro 14325
dne 14326
gen 14327
gen 14328
gen 14329
mp 394 14266 14330
intro 14331
mp 382 1905 8916
intro 14333
dne 14334
mp 242 1905 14335
mp 380 1905 1905
intro 14337
intro 14338
mp 382 1905 14339
intro 14340
dne 14341
spec 521 1 1905
= 252 1
= 1 8929
subst 14345 376 127 1905 8940
subst 14344 376 244 8941 14346
mp 245 14343 14347
intro 14348
mp 523 1905 14349
intro 14350
gen 14351
mp 379 14342 14352
intro 14353
dne 14354
mp 248 14336 14355
intro 14356
intro 14357
gen 14358
gen 14359
gen 14360
gen 14361
mp 388 14332 14362
intro 14363
= 362 168
imp 14365 89
all 14366
imp 14367 89
imp 14368 89
imp 360 14369
imp 14370 89
imp 14371 89
all 14372
imp 14373 89
imp 372 14374
all 14375
= 7 168
imp 14377 89
all 14378
imp 14379 89
+ 13480 5
= 14381 0
imp 14382 89
all 14383
imp 14384 89
imp 14385 89
imp 14380 14386
imp 14387 89
imp 14388 89
all 14389
imp 14390 89
ind 372
+ 58 0
= 14393 0
imp 14394 89
all 14395
imp 14396 89
imp 14397 89
imp 293 14398
imp 14399 89
spec 14389 0 1905
mp 293 1905 12679
* 193 0
+ 14403 0
= 14404 0
spec 14395 0 1905
* 6 0
+ 14407 0
= 14408 1
mul0 193
law 14410
add0 14403
law 14412
subst 14409 14403 0 14411 14413
mp 14405 14406 14414
intro 14415
mp 14397 14402 14416
intro 14417
mp 14400 14401 14418
intro 14419
mp 14391 14392 14420
+ 628 5
= 14422 356
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 11781 14427
imp 14428 89
imp 14429 89
all 14430
imp 14431 89
mp 366 1905 1905
intro 14433
intro 14434
mp 368 1905 14435
intro 14436
dne 14437
+ 8978 5
= 14439 618
imp 14440 89
all 14441
imp 14442 89
imp 14443 89
imp 11863 14444
imp 14445 89
imp 14446 89
all 14447
imp 14448 89
= 6 356
imp 14450 89
= 6790 618
imp 14452 89
all 14453
imp 14454 89
+ 628 168
= 14456 356
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14455 14461
imp 14462 89
spec 14447 6 1905
imp 12712 89
= 6795 5
imp 14466 89
all 14467
imp 14468 89
imp 14465 14469
imp 3832 14470
spec 210 6 1905
spec 14471 356 14472
mp 8101 14473 1905
mp 14451 14474 1905
mp 14455 1905 14475
+ 361 6
= 14477 168
spec 14458 1 1905
+ 625 168
= 14480 1
s 362
s 8962
= 14483 193
refl 14482
law 14485
subst 14484 362 17 1905 14486
addS 361 5
law 14488
subst 14481 14482 168 14487 14489
mp 14478 14479 14490
intro 14491
mp 14460 14476 14492
intro 14493
mp 14463 14464 14494
intro 14495
mp 14449 1905 14496
intro 14497
+ 628 0
= 14499 356
imp 14500 89
all 14501
imp 14502 89
imp 14503 89
imp 9695 14504
imp 14505 89
spec 14447 0 1905
spec 293 112 1905
mp 9695 1905 14508
* 356 193
+ 14510 0
= 14511 168
spec 14501 193 1905
+ 9401 0
= 14514 1
+ 361 356
= 9246 1
+ 64 1
+ 64 168
= 14518 14519
= 1 618
subst 3658 6 356 1905 3660
refl 356
law 14523
subst 14521 356 6 14522 14524
+ 58 6
refl 14526
law 14527
subst 14520 6 356 14525 14528
subst 14517 14477 168 14490 14529
mulS 356 1
law 14531
add0 14510
law 14533
subst 14515 14510 14516 14532 14534
subst 14515 14516 168 14530 14535
mp 14512 14513 14536
intro 14537
mp 14503 14509 14538
intro 14539
mp 14506 14507 14540
intro 14541
mp 14449 1905 14542
intro 14543
mp 14451 14498 14544
intro 14545
dne 14546
mp 14449 1905 14547
intro 14548
gen 14549
mp 365 14438 14550
intro 14551
dne 14552
intro 14553
mp 368 1905 9136
intro 14555
dne 14556
mp 360 14554 14557
mp 14432 1905 14558
intro 14559
gen 14560
mp 371 1905 14561
intro 14562
dne 14563
intro 14564
gen 14565
mp 14376 14421 14566
gen 14567
mp 374 14364 14568
intro 14569
= 8 356
imp 14571 89
all 14572
imp 14573 89
imp 14574 341
imp 302 14575
all 14576
imp 14577 345
imp 14578 89
imp 14579 89
imp 302 14580
imp 14581 89
imp 14582 89
all 14583
imp 14584 89
imp 353 14585
all 14586
= 8 0
imp 14588 89
all 14589
imp 14590 89
imp 14591 341
imp 302 14592
all 14593
imp 14594 200
imp 14595 89
imp 14596 89
imp 302 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
ind 353
= 59 168
imp 14604 89
all 14605
imp 14606 89
imp 14591 14607
imp 302 14608
all 14609
imp 102 89
imp 14610 14611
imp 14612 89
imp 14613 89
imp 293 14614
imp 14615 89
spec 14600 193 1905
= 289 0
imp 14618 89
all 14619
imp 14620 89
spec 181 0 1905
spec 3646 1 3647
spec 3645 0 14623
mp 302 14624 1905
mp 14591 14625 1905
mp 14621 14622 14626
intro 14627
dne 14628
intro 14629
intro 14630
gen 14631
mp 14610 1905 14632
mp 102 14633 8752
intro 14634
mp 14613 14402 14635
intro 14636
mp 14616 14617 14637
intro 14638
mp 14602 14603 14639
= 8 618
imp 14641 89
all 14642
imp 14643 89
imp 14644 341
imp 302 14645
all 14646
imp 692 89
imp 14647 14648
imp 14649 89
imp 14650 89
imp 302 14651
imp 14652 89
imp 14653 89
all 14654
imp 14655 89
* 5 168
= 289 14657
imp 14658 89
all 14659
imp 14660 89
* 17 356
= 59 14662
imp 14663 89
all 14664
imp 14665 89
imp 14574 14666
imp 302 14667
all 14668
= 113 14657
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
imp 14669 14674
imp 14675 89
imp 14676 89
imp 14661 14677
imp 14678 89
spec 14654 13943 1905
= 289 168
imp 14681 89
all 14682
imp 14683 89
spec 308 6 4478
mp 302 14685 1905
spec 293 5 1905
mp 14684 14686 14687
mp 14661 1905 14688
imp 3658 89
= 70 112
imp 14691 89
all 14692
imp 14693 89
= 70 148
imp 14695 89
all 14696
imp 14697 89
imp 14694 14698
spec 322 1 1905
spec 321 5 14700
spec 14699 168 14701
imp 421 473
imp 302 14703
spec 14704 1 1905
mp 302 14705 1905
spec 324 17 11982
spec 209 168 9494
mp 14574 14708 1905
mp 14690 14709 1905
mp 360 14707 14710
mp 337 14706 14711
mp 341 14702 14712
mp 14666 1905 14713
intro 14714
= 64 14657
spec 14664 5 1905
= 6432 14662
subst 2744 1 168 1905 2784
* 1 356
= 361 14720
spec 66 168 1905
spec 14721 5 14722
subst 14718 168 1 14719 14723
mp 14716 14717 14724
intro 14725
mp 14666 1905 14726
intro 14727
mp 14690 14715 14728
intro 14729
dne 14730
intro 14731
intro 14732
gen 14733
mp 14669 1905 14734
= 8 14657
imp 14736 89
all 14737
imp 14738 89
spec 6329 1 6330
spec 9650 13943 14740
mp 121 14741 1905
spec 332 1 1905
spec 331 6 14743
mp 14684 14744 14687
mp 14739 14742 14745
mp 14673 14735 14746
intro 14747
mp 14676 14689 14748
intro 14749
mp 14679 14680 14750
intro 14751
intro 14752
mp 121 1905 1905
intro 14754
intro 14755
mp 346 1905 14756
intro 14757
dne 14758
mp 121 14753 14759
intro 14760
mp 344 1905 1905
intro 14762
intro 14763
mp 346 1905 14764
intro 14765
dne 14766
mp 344 14761 14767
intro 14768
mp 347 1905 1905
intro 14770
intro 14771
mp 349 1905 14772
intro 14773
dne 14774
mp 347 14769 14775
intro 14776
mp 349 1905 8062
intro 14778
dne 14779
mp 302 14777 14780
intro 14781
mp 350 14782 1905
mp 14656 1905 14783
intro 14784
gen 14785
mp 352 1905 14786
intro 14787
dne 14788
intro 14789
gen 14790
mp 14587 14640 14791
gen 14792
mp 355 14570 14793
intro 14794
+ 10171 1
= 14796 69
imp 14797 89
all 14798
imp 14799 89
= 25 10171
imp 14801 89
all 14802
imp 14803 89
= 113 10992
imp 14805 89
all 14806
imp 14807 89
+ 10992 1
= 14809 5
imp 14810 89
all 14811
imp 14812 89
imp 14813 121
imp 14808 14814
spec 9651 10168 9652
spec 14815 59 14816
= 5 10168
spec 2741 10168 2742
= 1 10171
refl 10168
law 14821
subst 14820 10168 5 4988 14822
mp 14818 14819 14823
mp 14804 14817 14824
= 14809 148
imp 14826 89
all 14827
imp 14828 89
imp 302 14829
imp 2288 14830
= 147 4598
imp 14832 89
all 14833
imp 14834 89
imp 108 14835
imp 2336 14836
all 14837
spec 3133 5 3134
spec 14838 51 14839
spec 14831 1 14840
mp 8093 14841 8095
mp 302 14842 1905
mp 14800 14825 14843
intro 14844
gen 14845
gen 14846
mp 333 14795 14847
intro 14848
+ 5247 1
= 14850 12713
imp 14851 89
all 14852
imp 14853 89
= 5302 18
imp 14855 89
all 14856
imp 14857 89
imp 14858 4014
all 14859
spec 166 5 1905
spec 14860 1 14861
spec 164 51 14862
= 169 12713
imp 14864 89
all 14865
imp 14866 89
= 14850 168
imp 14868 89
all 14869
imp 14870 89
+ 5252 1
= 14872 356
imp 14873 89
all 14874
imp 14875 89
= 14872 5
imp 14877 89
all 14878
imp 14879 89
imp 3832 14880
imp 14876 14881
+ 5289 1
= 14883 17
imp 14884 89
all 14885
imp 14886 89
= 14883 5
imp 14888 89
all 14889
imp 14890 89
imp 108 14891
imp 14887 14892
all 14893
spec 125 12713 1905
spec 14894 6 14895
spec 14882 12742 14896
= 12713 6
imp 12716 14880
spec 110 12713 1905
spec 14899 6 14900
subst 3658 6 10332 12731 3660
subst 12716 10332 6 14902 12714
mp 14898 14901 14903
mp 14871 14897 14904
= 7 12713
imp 14906 89
all 14907
imp 14908 89
= 722 168
imp 14910 89
all 14911
imp 14912 89
imp 186 3832
imp 14913 14914
spec 4182 193 4183
spec 14915 12742 14916
mp 173 14917 1905
= 193 12742
imp 12741 186
spec 110 193 1905
spec 14920 12742 14921
subst 12745 12742 289 12744 12759
subst 12741 289 12742 14923 12761
mp 14919 14922 14924
mp 14909 14918 14925
mp 14867 14905 14926
mp 14854 14863 14927
intro 14928
gen 14929
gen 14930
mp 326 14849 14931
intro 14932
= 4512 406
imp 14934 89
all 14935
imp 14936 89
* 112 64
= 14938 69
spec 14935 64 1905
* 127 10811
= 14941 1
* 311 5
* 4598 17
= 14944 6432
refl 14943
law 14946
subst 14945 311 17 1905 14947
= 1 14944
spec 5163 5 5170
subst 14949 14943 14938 14950 14947
subst 14942 14943 69 14948 14951
mp 14939 14940 14952
intro 14953
mp 14937 1905 14954
intro 14955
gen 14956
mp 314 1905 14957
intro 14958
dne 14959
intro 14960
gen 14961
gen 14962
gen 14963
mp 323 14933 14964
intro 14965
+ 12274 1
= 14967 69
imp 14968 89
all 14969
imp 14970 89
= 289 12274
imp 14972 89
all 14973
imp 14974 89
= 14967 5
imp 14976 89
all 14977
imp 14978 89
imp 14979 302
imp 14975 14980
spec 3646 12274 3647
spec 14981 59 14982
= 51 12274
imp 2767 302
spec 110 51 1905
spec 14985 12274 14986
= 1 12274
refl 12274
law 14989
subst 14988 12274 51 12289 14990
mp 14984 14987 14991
mp 14975 14983 14992
= 14967 148
imp 14994 89
all 14995
imp 14996 89
imp 302 14997
imp 550 14998
= 9706 4598
imp 15000 89
all 15001
imp 15002 89
imp 108 15003
imp 417 15004
all 15005
spec 9721 5 9722
spec 15006 51 15007
spec 14999 1 15008
mp 298 15009 1905
mp 302 15010 1905
mp 14971 14993 15011
intro 15012
intro 15013
gen 15014
gen 15015
mp 310 14966 15016
intro 15017
imp 97 293
spec 175 0 1905
spec 15019 1 15020
mp 97 15021 6344
gen 15022
mp 294 15018 15023
intro 15024
= 51 225
imp 15026 89
all 15027
imp 15028 89
imp 15029 89
imp 223 15030
imp 15031 89
= 51 244
imp 15033 89
all 15034
imp 15035 89
imp 15036 89
imp 242 15037
imp 15038 89
s 5146
+ 15040 1
= 15041 258
imp 15042 89
all 15043
imp 15044 89
+ 263 5146
= 51 15046
imp 15047 89
all 15048
imp 15049 89
imp 15050 89
imp 15045 15051
imp 15052 89
imp 15039 15053
imp 236 15054
all 15055
all 15056
imp 15032 89
imp 15057 15058
imp 15059 89
imp 15060 89
imp 15032 15061
imp 15062 89
imp 15063 89
all 15064
imp 15065 89
spec 285 51 1905
s 12274
= 217 15068
imp 15069 89
all 15070
imp 15071 89
* 1 15068
+ 15073 51
= 51 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15072 15079
imp 15080 89
* 168 51
s 15082
= 7 15083
imp 15084 89
all 15085
imp 15086 89
* 1 15083
+ 15088 5
= 51 15089
imp 15090 89
all 15091
imp 15092 89
imp 15093 89
imp 15087 15094
imp 15095 89
s 10787
+ 15097 1
* 256 51
s 15099
= 15098 15100
imp 15101 89
all 15102
imp 15103 89
* 1 15100
+ 15105 10787
= 51 15106
imp 15107 89
all 15108
imp 15109 89
imp 15110 89
imp 15104 15111
imp 15112 89
imp 15096 15113
imp 236 15114
all 15115
all 15116
imp 15081 89
imp 15117 15118
imp 15119 89
imp 15120 89
imp 15081 15121
imp 15122 89
spec 15064 51 1905
+ 216 0
= 15125 15068
spec 15070 0 1905
= 15125 1
+ 51 51
= 1 15068
= 15068 1
= 1 15129
= 15129 1
+ 51 0
s 15134
= 15135 193
add0 51
law 15137
refl 15135
law 15139
subst 15136 15134 51 15138 15140
addS 51 0
law 15142
subst 15133 15135 216 15141 15143
refl 15129
law 15145
subst 15132 15129 216 15144 15146
= 15068 193
refl 15068
law 15149
subst 15148 12274 51 12289 15150
subst 15131 216 15129 15147 15151
subst 15130 15068 15129 15152 15150
+ 15129 0
add0 15129
law 15155
= 15125 12747
refl 15125
law 15158
subst 15157 216 15129 15147 15159
subst 15128 15154 15129 15156 15160
subst 15128 15129 15068 15153 15161
mp 15126 15127 15162
intro 15163
mp 15072 1905 15164
* 0 15068
+ 15166 51
= 51 15167
spec 15076 0 1905
= 1 15167
= 15167 1
+ 0 51
spec 3 51 1905
= 15167 12742
= 15166 1
* 0 15129
spec 49 15129 1905
= 15166 48
refl 15166
law 15179
subst 15178 15068 15129 15152 15180
subst 15175 15176 0 15177 15181
refl 15167
law 15183
subst 15174 15166 0 15182 15184
subst 15171 15172 51 15173 15185
subst 15170 15167 51 15186 15184
mp 15168 15169 15187
intro 15188
mp 15078 15165 15189
intro 15190
mp 15081 1905 15191
mp 15117 1905 8151
mp 15081 15193 15191
intro 15194
mp 15120 15192 15195
intro 15196
mp 15123 15124 15197
intro 15198
mp 15066 15067 15199
intro 15200
gen 15201
mp 288 15025 15202
intro 15203
spec 4182 1 4183
spec 3845 5 15205
spec 7079 1 7080
mp 108 15207 1905
mp 187 15208 1905
mp 186 15206 15209
mp 204 15210 1905
mp 4172 4173 15211
intro 15212
dne 15213
intro 15214
intro 15215
gen 15216
gen 15217
mp 215 15204 15218
intro 15219
mp 192 14258 1905
= 619 112
imp 15222 89
all 15223
imp 15224 89
spec 15223 1 1905
+ 618 5
= 15227 1
= 1 133
refl 135
law 15230
subst 15229 135 17 1905 15231
subst 3255 17 135 15232 3257
= 15227 128
+ 51 5248
+ 112 193
+ 127 6
= 1 15237
= 15237 1
+ 127 10332
= 15240 1
+ 51 5301
= 15242 289
spec 10562 1 10563
refl 5280
law 15245
subst 15243 113 5248 15244 15246
+ 127 289
+ 51 128
= 15248 15249
spec 10574 51 10575
spec 15250 1 15251
subst 15241 5280 15235 15247 15252
= 15237 128
refl 15236
law 15255
subst 15254 193 289 12761 15256
subst 15239 5279 15235 15253 15257
subst 15238 15236 15235 15258 15256
+ 5221 1
+ 5277 5
= 15261 1
+ 5277 1
= 15263 15249
spec 12149 112 12150
spec 15264 1 15265
subst 15262 5280 15235 15247 15266
= 15227 13
refl 722
law 15269
subst 15268 356 5221 11166 15270
subst 15228 15260 15235 15267 15271
subst 15228 15235 15236 15259 15272
subst 15234 193 5 13497 15273
subst 15228 135 17 15233 15274
mp 3840 15226 15275
intro 15276
mp 15225 1905 15277
intro 15278
gen 15279
mp 196 15221 15280
intro 15281
dne 15282
mp 3843 1905 15283
intro 15284
= 112 113
subst 15286 0 1 4392 5027
subst 6201 25 5 1905 15287
mp 37 1905 15288
intro 15289
dne 15290
mp 3843 1905 15291
intro 15292
mp 192 15285 15293
intro 15294
dne 15295
mp 3843 1905 15296
intro 15297
gen 15298
mp 107 1905 15299
intro 15300
dne 15301
intro 15302
intro 15303
gen 15304
gen 15305
mp 211 15220 15306
intro 15307
= 8 168
imp 15309 89
all 15310
imp 15311 89
imp 894 15312
all 15313
imp 206 15314
all 15315
imp 97 89
imp 15317 14591
all 15318
ind 206
mp 97 1905 6344
intro 15321
dne 15322
intro 15323
gen 15324
mp 15319 15320 15325
= 25 356
imp 15327 89
all 15328
imp 15329 89
spec 175 1 1905
spec 174 17 15331
imp 14648 421
spec 15333 1 1905
mp 121 4010 1905
subst 3987 193 5 13497 15335
mp 3843 1905 15336
intro 15337
mp 345 15334 15338
mp 337 15332 15339
subst 14644 193 5 13497 15340
mp 15330 1905 15341
intro 15342
gen 15343
mp 196 15221 15344
intro 15345
dne 15346
mp 15312 1905 15347
intro 15348
spec 97 6 1905
subst 14574 0 1 4392 15350
mp 15312 1905 15351
intro 15352
mp 192 15349 15353
intro 15354
dne 15355
intro 15356
gen 15357
intro 15358
gen 15359
mp 15316 15326 15360
mp 207 15308 15361
intro 15362
= 193 0
imp 15364 89
= 6 193
imp 15366 89
all 15367
imp 15368 89
imp 15365 15369
imp 198 15370
all 15371
= 0 0
imp 15373 89
= 0 193
imp 15375 89
all 15376
imp 15377 89
imp 15374 15378
ind 198
mp 15373 1905 6347
intro 15381
dne 15382
intro 15383
mp 15379 15380 15384
= 193 193
spec 15367 1 1905
refl 193
law 15388
mp 15386 15387 15389
intro 15390
intro 15391
intro 15392
gen 15393
mp 15372 15385 15394
mp 199 15363 15395
intro 15396
mp 186 15206 1905
spec 110 1 1905
spec 109 5 15399
subst 2745 5 1 1905 2765
mp 2744 15400 15401
mp 204 15398 15402
mp 4172 4173 15403
intro 15404
intro 15405
gen 15406
gen 15407
mp 190 15397 15408
intro 15409
nz 1
law 15411
+ 5 193
= 15413 12717
+ 1 6
= 15415 12747
= 6 0
imp 15416 15417
+ 1 168
= 15419 13
= 168 5
imp 15420 15421
all 15422
spec 46 193 1905
spec 15423 0 15424
spec 15418 5 15425
+ 17 6
= 15427 1
= 1 5020
refl 12717
law 15430
subst 15429 12717 5 12721 15431
subst 12697 5 12717 15432 1905
+ 17 10332
= 15434 1
+ 17 289
= 15436 12706
spec 10416 51 10417
spec 15437 1 15438
subst 15435 11622 12694 12704 15439
= 15427 25
refl 15413
law 15442
subst 15441 193 289 12761 15443
subst 15428 11621 12694 15440 15444
subst 15428 12694 7 12736 15445
subst 15428 7 12717 15433 15446
mp 15414 15426 15447
mp 15364 15412 15448
mp 89 1905 15449
intro 15450
gen 15451
mp 179 1905 15452
intro 15453
dne 15454
intro 15455
gen 15456
mp 182 15410 15457
intro 15458
spec 14911 1 1905
+ 356 5
= 15461 193
= 1 135
refl 25
law 15464
subst 15463 25 5 1905 15465
subst 2745 5 25 15466 2765
= 15461 1
+ 51 42
s 25
s 135
= 1 15471
= 15471 1
+ 42 51
+ 5 112
+ 15475 51
= 15476 1
+ 1 5219
spec 11623 17 11625
+ 1 5247
+ 5 5252
= 15481 8
refl 15480
law 15483
subst 15482 5247 5219 5251 15484
+ 15475 1
= 15486 10414
spec 22 17 10117
spec 15487 51 15488
subst 15477 15480 15478 15485 15489
subst 15477 15478 15469 15479 15490
s 42
= 1 15476
+ 42 0
s 15494
+ 15475 0
s 15496
= 15497 193
add0 42
law 15499
refl 15495
law 15501
subst 15498 15494 42 15500 15502
addS 42 0
law 15504
subst 15477 15495 15492 15503 15505
refl 15474
law 15507
subst 15493 15474 15492 15506 15508
= 15471 193
spec 5249 1 5250
refl 15470
law 15512
subst 15510 25 42 15511 15513
subst 15473 15492 15474 15509 15514
subst 15473 15474 15469 15491 15515
subst 15472 15470 15469 15516 15513
+ 5221 5
= 15518 1
+ 51 135
= 15520 289
refl 12706
law 15522
subst 15521 25 42 15511 15523
= 15260 5280
spec 12149 17 12150
spec 15525 1 15526
subst 15519 12706 15469 15524 15527
= 15461 13
refl 169
law 15530
subst 15529 168 5219 5267 15531
subst 15468 12705 15469 15528 15532
subst 15468 15469 15470 15517 15533
subst 15462 25 5 15467 15534
mp 170 15460 15535
intro 15536
mp 14913 1905 15537
intro 15538
gen 15539
mp 107 1905 15540
intro 15541
dne 15542
intro 15543
gen 15544
gen 15545
mp 176 15459 15546
intro 15547
spec 130 1 1905
+ 113 5
= 15550 18
= 5302 113
= 5301 112
imp 15552 15553
= 7629 8
= 7628 5
imp 15555 15556
all 15557
spec 40 113 1905
spec 15558 17 15559
spec 15554 5 15560
+ 5301 17
= 15562 1
+ 1 15475
+ 133 5
= 1 15565
= 15565 1
+ 5214 5
= 15568 1
+ 5 5248
spec 32 112 10432
+ 17 5301
= 15572 25
refl 10414
law 15574
subst 15573 113 5248 15244 15575
+ 5214 1
+ 17 128
= 15577 15578
spec 10075 112 10076
spec 15579 1 15580
subst 15569 10414 15570 15576 15581
subst 15569 15570 15564 15571 15582
= 15565 13
spec 10562 5 10563
refl 159
law 15586
subst 15584 135 15475 15585 15587
subst 15567 15486 15564 15583 15588
subst 15566 159 15564 15589 15587
+ 5248 5
+ 5 127
+ 15592 17
= 15593 1
+ 1 135
+ 5 133
= 15596 8
refl 15595
law 15598
subst 15597 135 15475 15585 15599
+ 15592 1
= 15601 5283
spec 22 112 10117
spec 15602 5 15603
subst 15594 15595 15564 15600 15604
= 15562 42
refl 15550
law 15607
subst 15606 113 5248 15244 15608
subst 15563 15591 15564 15605 15609
subst 15563 15564 159 15590 15610
subst 15563 159 18 1905 15611
mp 15551 15561 15612
mp 114 15549 15613
intro 15614
mp 132 1905 15615
intro 15616
gen 15617
mp 162 1905 15618
intro 15619
dne 15620
intro 15621
gen 15622
gen 15623
gen 15624
mp 167 15548 15625
intro 15626
+ 1163 1
= 15628 146
imp 15629 89
all 15630
imp 15631 89
+ 5064 1
= 15633 1163
imp 15634 89
all 15635
imp 15636 89
+ 10787 4512
+ 1163 15638
= 15639 146
spec 15635 15638 1905
+ 6601 64
+ 5064 15642
= 15643 1113
= 1 9963
refl 532
law 15646
subst 15645 532 127 1905 15647
subst 8931 127 532 15648 8933
* 9963 5
+ 6601 15650
+ 5064 15651
* 9963 1
= 15652 15653
= 1 5301
refl 113
law 15656
subst 15655 113 17 1905 15657
subst 3255 17 113 15658 3257
= 15652 1
+ 10787 854
+ 2810 15661
+ 64 15662
* 532 113
* 9963 5301
= 1 15665
= 15665 1
+ 5 252
* 15668 5248
+ 17 569
* 15670 15592
= 15671 1
+ 64 10787
+ 2810 854
+ 15673 15674
+ 10811 6601
+ 992 6509
+ 15676 15677
= 15678 1
+ 10787 15674
+ 64 15680
+ 6601 15677
+ 10811 15682
= 15683 10829
+ 6601 3075
+ 992 12134
= 15685 15686
spec 13168 2810 13169
spec 15687 854 15688
refl 15681
law 15690
subst 15684 15680 15662 15689 15691
+ 15676 1
+ 10811 12134
= 15693 15694
spec 10939 10787 10940
spec 15695 15674 15696
subst 15679 15681 15663 15692 15697
* 5 5248
* 252 5248
+ 15699 15700
* 17 15592
* 569 15592
+ 15702 15703
= 15704 1
+ 15673 15700
+ 15676 15703
= 15707 15693
= 15703 1
+ 4517 1163
+ 10639 5064
= 15711 1
+ 2810 1163
+ 992 5064
= 15714 3075
spec 10646 112 10647
refl 15713
law 15717
subst 15715 1163 854 15716 15718
+ 1 5064
= 15711 15720
refl 15710
law 15722
subst 15721 4517 2810 10648 15723
subst 15712 15713 15674 15719 15724
* 569 8
+ 10639 10645
= 15726 15727
* 576 8
* 576 5
+ 15730 13312
= 15729 15731
all 15732
spec 74 252 1905
spec 15733 1 15734
spec 15728 112 15735
subst 15709 15710 15674 15725 15736
refl 15706
law 15738
subst 15708 15700 15674 15737 15739
+ 1 15703
= 15704 15741
= 15702 1
+ 59 10787
+ 69 6601
= 15745 13005
refl 15744
law 15747
subst 15746 59 64 12194 15748
spec 10185 1 10186
spec 72 112 15750
subst 15743 15744 15673 15749 15751
refl 15701
law 15753
subst 15742 15699 15673 15752 15754
subst 15705 15706 15675 15740 15755
* 15670 1
+ 70 10645
= 15757 15758
* 135 1
+ 311 59
= 15760 15761
all 15762
spec 80 5 1905
spec 15763 252 15764
spec 15759 5248 15765
subst 15672 15701 15675 15756 15766
subst 15672 15675 15663 15698 15767
* 15668 113
* 15670 5301
= 15770 15757
refl 15769
law 15772
subst 15771 113 5248 15244 15773
* 1 5301
= 15665 15775
spec 10277 5 10278
refl 15664
law 15778
subst 15776 532 15668 15777 15779
subst 15667 15769 15669 15774 15780
subst 15667 15669 15663 15768 15781
subst 15666 15664 15663 15782 15779
+ 2810 10787
+ 64 15784
+ 854 15785
+ 992 6601
+ 10811 15787
+ 6509 15788
= 15789 1
+ 854 15784
+ 64 15791
+ 6509 15787
+ 10811 15793
= 15794 10829
= 15793 1
+ 854 10787
+ 2810 15797
+ 6509 6601
+ 992 15799
= 15800 3075
+ 6509 1
+ 1 6509
= 15802 15803
spec 15 854 1905
spec 15804 10787 15805
refl 15798
law 15807
subst 15801 15797 15661 15806 15808
+ 6509 3075
+ 992 15802
= 15810 15811
+ 6536 8
+ 6536 1
+ 5 15814
= 15813 15815
all 15816
spec 34 854 1905
spec 15817 2810 15818
spec 15812 10787 15819
subst 15796 15798 15662 15809 15820
refl 15792
law 15822
subst 15795 15791 15662 15821 15823
+ 6509 10829
+ 10811 15802
= 15825 15826
spec 15817 64 15818
spec 15827 15784 15828
subst 15790 15792 15663 15824 15829
* 532 1
+ 10787 15831
+ 854 15832
+ 6509 15651
= 15834 15802
= 15651 1
+ 64 2810
+ 10787 15837
+ 10811 992
+ 6601 15839
= 15840 1
+ 10787 2810
+ 64 15842
+ 6601 992
+ 10811 15844
= 15845 10829
spec 13006 2810 13007
refl 15843
law 15848
subst 15846 15842 15784 15847 15849
+ 6601 10829
= 15851 15694
spec 13168 64 13169
spec 15852 2810 15853
subst 15841 15843 15785 15850 15854
= 15651 12134
= 15650 1
* 15668 1
* 15670 5
= 15859 1
+ 59 4517
+ 69 10639
= 15862 1
+ 64 4517
+ 10811 10639
= 15865 10829
refl 15864
law 15867
subst 15866 4517 2810 10648 15868
= 15862 10652
refl 15861
law 15871
subst 15870 59 64 12194 15872
subst 15863 15864 15837 15869 15873
spec 15759 1 15765
subst 15860 15861 15837 15874 15875
= 15650 64
refl 15831
law 15878
subst 15877 532 15668 15777 15879
subst 15857 15858 15837 15876 15880
refl 15832
law 15882
subst 15856 15831 15837 15881 15883
subst 15836 15838 15785 15855 15884
refl 15833
law 15886
subst 15835 15832 15785 15885 15887
+ 1 15651
= 15652 15889
+ 1163 15832
refl 15891
law 15892
subst 15890 1163 854 15716 15893
subst 15660 15833 15786 15888 15894
subst 15660 15786 15663 15830 15895
subst 15660 15663 15664 15783 15896
subst 15654 113 17 15659 15897
subst 15644 532 127 15649 15898
mp 15640 15641 15899
intro 15900
mp 15637 1905 15901
intro 15902
gen 15903
mp 116 1905 15904
intro 15905
dne 15906
mp 15632 1905 15907
intro 15908
gen 15909
mp 131 1905 15910
intro 15911
dne 15912
intro 15913
intro 15914
gen 15915
gen 15916
gen 15917
gen 15918
mp 158 15627 15919
intro 15920
+ 5211 1
= 15922 133
imp 15923 89
all 15924
imp 15925 89
+ 1166 1
= 15927 5211
imp 15928 89
all 15929
imp 15930 89
+ 5211 8
= 15932 133
spec 15929 8 1905
+ 1166 18
= 15935 5248
+ 9963 1
= 15935 15937
= 15935 1
+ 5 5274
+ 1 15940
+ 532 113
+ 9963 5301
= 1 15943
= 15943 1
+ 15668 5248
+ 15670 15592
= 15947 1
+ 1 5274
+ 5 15949
spec 32 5274 10432
+ 252 5248
+ 5 15952
+ 569 15592
+ 17 15954
= 15955 25
= 15954 1
+ 1 5211
+ 5 1166
= 15959 8
spec 10277 112 10278
refl 15958
law 15962
subst 15960 5211 5274 15961 15963
+ 576 8
+ 5 1616
= 15965 15966
all 15967
spec 34 252 1905
spec 15968 1 15969
spec 5239 112 15970
subst 15957 15958 15949 15964 15971
refl 15953
law 15973
subst 15956 15952 15949 15972 15974
+ 15670 1
+ 17 1341
= 15976 15977
spec 10075 252 10076
spec 15978 5248 15979
subst 15948 15953 15950 15975 15980
subst 15948 15950 15941 15951 15981
+ 15668 113
+ 15670 5301
= 15984 15976
refl 15983
law 15986
subst 15985 113 5248 15244 15987
+ 1 5301
= 15943 15989
refl 15942
law 15991
subst 15990 532 15668 15777 15992
subst 15945 15983 15946 15988 15993
subst 15945 15946 15941 15982 15994
subst 15944 15942 15941 15995 15992
+ 5274 13
+ 127 569
+ 15998 10126
= 15999 1
+ 1 15668
+ 112 16001
+ 5 15670
+ 127 16003
= 16004 1
+ 112 15668
+ 1 16006
+ 127 15670
+ 5 16008
= 16009 8
+ 127 25
= 16011 15578
spec 10574 5 10575
spec 16012 252 16013
refl 16007
law 16015
subst 16010 16006 15940 16014 16016
spec 5284 15668 10582
subst 16005 16007 15941 16017 16018
+ 252 13
+ 112 16020
+ 569 10126
+ 127 16022
= 16023 128
= 16022 1
+ 1 532
+ 5 9963
= 16027 8
refl 16026
law 16029
subst 16028 532 15668 15777 16030
spec 5239 5 15970
subst 16025 16026 16001 16031 16032
refl 16021
law 16034
subst 16024 16020 16001 16033 16035
+ 15998 1
+ 127 1341
= 16037 16038
+ 532 1
= 16040 10571
all 16041
spec 23 112 1905
spec 16042 252 16043
spec 16039 13 16044
subst 16000 16021 16002 16036 16045
subst 16000 16002 15941 16019 16046
+ 5274 8
+ 15998 18
= 16049 16037
refl 16048
law 16051
subst 16050 8 13 10374 16052
+ 1 18
= 15935 16054
refl 15932
law 16056
subst 16055 5211 5274 15961 16057
subst 15939 16048 15997 16053 16058
subst 15939 15997 15941 16047 16059
subst 15939 15941 15942 15996 16060
subst 15938 113 17 15659 16061
subst 15936 532 127 15649 16062
mp 15933 15934 16063
intro 16064
mp 15931 1905 16065
intro 16066
gen 16067
mp 116 1905 16068
intro 16069
dne 16070
mp 15926 1905 16071
intro 16072
gen 16073
mp 131 1905 16074
intro 16075
dne 16076
intro 16077
intro 16078
gen 16079
gen 16080
gen 16081
gen 16082
mp 145 15921 16083
intro 16084
= 5282 17
spec 3121 8 1905
+ 252 18
= 16088 1
= 16088 13
= 1 7628
subst 16091 5301 112 1905 7742
refl 112
law 16093
subst 11941 112 5301 16092 16094
+ 1 15592
+ 7628 5
= 1 16097
= 16097 1
+ 7910 5
= 16100 1
+ 5 8964
spec 32 127 10432
+ 17 532
= 16104 25
spec 5228 1 5229
refl 5283
law 16107
subst 16105 128 8964 16106 16108
+ 7910 1
+ 17 1285
= 16110 16111
spec 10075 127 10076
spec 16112 1 16113
subst 16101 5283 16102 16109 16114
subst 16101 16102 16096 16103 16115
= 16097 13
spec 5228 5 5229
refl 5302
law 16119
subst 16117 5301 15592 16118 16120
subst 16099 15601 16096 16116 16121
subst 16098 5302 16096 16122 16120
+ 127 13
+ 252 10126
= 16125 1
+ 5 7628
= 16127 8
refl 15989
law 16129
subst 16128 5301 15592 16118 16130
spec 5240 1 5241
spec 10573 5 16132
subst 16126 15989 16096 16131 16133
= 16088 1285
refl 5282
law 16136
subst 16135 8 13 10374 16137
subst 16089 16124 16096 16134 16138
subst 16089 16096 5302 16123 16139
subst 16090 5301 112 16095 16140
subst 16089 113 17 15659 16141
mp 16086 16087 16142
intro 16143
mp 3123 1905 16144
intro 16145
gen 16146
mp 116 1905 16147
intro 16148
dne 16149
mp 4014 1905 16150
intro 16151
gen 16152
mp 116 1905 16153
intro 16154
dne 16155
intro 16156
intro 16157
gen 16158
gen 16159
gen 16160
mp 126 16085 16161
intro 16162
= 12717 1
spec 106 0 1905
= 5020 1
subst 16166 5 1 1905 12721
mp 16164 16165 16167
intro 16168
intro 16169
gen 16170
gen 16171
mp 111 16163 16172
intro 16173
= 12742 193
spec 100 51 1905
= 1 6
subst 16177 193 289 12761 15389
subst 12746 289 193 16178 12744
mp 16175 16176 16179
intro 16180
gen 16181
mp 103 16174 16182
intro 16183
spec 95 1 1905
spec 3 1 1905
mp 3 16185 16186
intro 16187
gen 16188
mp 98 16184 16189
intro 16190
= 12747 1
spec 90 0 1905
mp 16192 16193 12751
intro 16194
gen 16195
mp 93 16191 16196
intro 16197
* 69 193
* 5 193
* 17 16200
= 16199 16201
imp 84 16202
all 16203
* 59 0
* 1 0
* 5 16206
= 16205 16207
ind 84
* 69 0
= 16210 1
* 5 0
= 6361 70
= 1 16212
mul0 1
law 16215
refl 16206
law 16217
subst 16214 16206 0 16216 16218
refl 16212
law 16220
subst 16213 0 16206 16219 16221
= 1 6361
mul0 5
law 16224
subst 16223 16212 0 16225 16221
subst 4381 16212 16207 16222 16226
mul0 59
law 16228
subst 16211 0 16207 16227 16229
mp 16208 16209 16230
* 406 6
= 16232 1
+ 82 69
* 406 5
+ 16235 406
= 16236 1
+ 83 69
+ 13419 406
= 16239 1
+ 59 5
* 17 16241
+ 69 17
* 112 16243
= 16244 311
* 17 6
= 1 16246
mulS 5 1
law 16248
refl 16200
law 16250
subst 16247 16200 16241 16249 16251
refl 16242
law 16253
subst 16245 16241 16200 16252 16254
= 1 16244
+ 69 1
* 112 16257
+ 13419 311
= 16258 16259
spec 11005 59 11006
spec 16260 5 16261
subst 16256 16242 16238 16262 16254
subst 16240 16242 16201 16255 16263
= 16236 12499
refl 16234
law 16266
subst 16265 82 83 1905 16267
subst 16237 16238 16201 16264 16268
mulS 69 1
law 16270
subst 16233 16234 16201 16269 16271
intro 16272
gen 16273
mp 16204 16231 16274
gen 16275
gen 16276
mp 87 16198 16277
intro 16278
+ 112 17
* 16280 5
= 16281 1
* 1 18
* 5 16280
= 16284 1
+ 6432 64
+ 10787 10811
= 16287 1
+ 70 64
+ 148 10811
= 16290 6308
spec 66 1 1905
spec 65 5 16292
refl 16289
law 16294
subst 16291 64 59 16293 16295
+ 1 10811
= 16287 16297
spec 65 17 16292
refl 16286
law 16300
subst 16298 6432 70 16299 16301
subst 16288 16289 77 16296 16302
* 5 113
+ 10787 59
= 16304 16305
spec 73 17 10221
spec 16306 5 16307
subst 16285 16286 77 16303 16308
* 16280 1
* 1 16280
= 16310 16311
spec 66 18 1905
spec 16312 1 16313
subst 16282 16283 77 16309 16314
gen 16315
gen 16316
gen 16317
mp 81 16279 16318
intro 16319
* 17 15413
* 17 193
+ 69 16322
= 16321 16323
imp 72 16324
all 16325
* 5 12747
+ 59 16212
= 16327 16328
ind 72
* 17 12717
= 16331 1
= 69 1
+ 59 0
+ 69 0
= 16335 16257
refl 16334
law 16337
subst 16336 0 16212 16226 16338
= 1 16335
add0 59
law 16341
subst 16340 16334 59 16342 16338
subst 16333 16334 16328 16339 16343
= 16331 70
refl 16327
law 16346
subst 16345 12747 1 12751 16347
subst 16332 59 16328 16344 16348
mp 16329 16330 16349
* 112 15427
= 16351 1
* 17 9
s 18
* 112 16354
= 16355 1
+ 68 17
* 112 18
+ 16358 112
= 16359 1
+ 71 17
+ 406 148
+ 16362 112
= 16363 1
+ 70 17
+ 69 16365
+ 148 112
+ 406 16367
+ 406 1
= 16368 16369
* 112 6
= 1 16371
mulS 17 1
law 16373
refl 16322
law 16375
subst 16372 16322 16365 16374 16376
refl 16366
law 16378
subst 16370 16365 16322 16377 16379
+ 16362 1
+ 406 6308
= 16381 16382
+ 4911 5
+ 16384 1
+ 4911 8
= 16385 16386
all 16387
spec 23 69 1905
spec 16388 70 16389
spec 16383 17 16390
subst 16364 16366 16323 16380 16391
= 16359 5248
refl 16357
law 16394
subst 16393 68 71 1905 16395
subst 16360 16361 16323 16392 16396
mulS 17 8
law 16398
subst 16356 16357 16323 16397 16399
= 16351 311
addS 5 1
law 16402
refl 16321
law 16404
subst 16401 15413 9 16403 16405
subst 16352 16353 16323 16400 16406
intro 16407
gen 16408
mp 16326 16350 16409
gen 16410
gen 16411
mp 75 16320 16412
intro 16413
= 16200 14279
imp 65 16415
all 16416
= 16206 48
ind 65
= 16212 1
* 0 5
= 1 16421
spec 49 1 1905
refl 48
law 16424
subst 16422 48 0 16423 16425
subst 16420 0 48 16426 16216
mp 16418 16419 16427
= 16246 1
= 16243 1
+ 64 5
* 6 17
= 1 16432
spec 62 1 1905
spec 61 5 16434
refl 14279
law 16436
subst 16433 14279 16431 16435 16437
= 16243 42
refl 16241
law 16440
subst 16439 59 64 1905 16441
subst 16430 16431 14279 16438 16442
subst 16429 16241 14279 16443 16249
intro 16444
gen 16445
mp 16417 16428 16446
gen 16447
mp 67 16414 16448
intro 16449
* 6 193
+ 16200 193
= 16451 16452
imp 61 16453
all 16454
+ 16206 0
= 14403 16456
ind 61
= 14407 1
+ 16212 0
= 1 16460
add0 16206
law 16462
refl 16456
law 16464
subst 16461 16456 16206 16463 16465
subst 4381 16206 16456 16466 16219
subst 16459 0 16456 16467 14411
mp 16457 16458 16468
* 168 6
= 16470 1
+ 12970 168
= 16472 1
+ 60 6
+ 69 5
+ 16475 168
= 16476 1
+ 60 5
s 16478
+ 16475 17
s 16480
= 16481 1
+ 16241 1
s 16483
+ 16243 5
s 16485
= 16486 1
+ 16241 193
+ 16243 6
= 16489 15415
refl 16488
law 16491
subst 16490 16241 16200 16252 16492
= 1 16489
addS 16241 1
law 16495
subst 16494 16488 16484 16496 16492
subst 16487 16488 16452 16493 16497
= 16481 193
+ 16475 1
+ 16257 5
= 16500 16501
+ 502 1
+ 16369 5
= 16503 16504
all 16505
spec 29 59 1905
spec 16506 1 16507
spec 16502 5 16508
refl 16479
law 16510
subst 16499 16478 16483 16509 16511
subst 16482 16484 16452 16498 16512
addS 60 5
law 16514
subst 16477 16479 16452 16513 16515
= 16472 15419
subst 16517 58 60 1905 14528
subst 16473 16474 16452 16516 16518
mulS 6 1
law 16520
subst 16471 14526 16452 16519 16521
intro 16522
gen 16523
mp 16455 16469 16524
gen 16525
mp 63 16450 16526
intro 16527
* 51 193
= 16529 193
imp 56 16530
all 16531
* 51 0
= 16533 0
ind 56
mul0 51
law 16536
mp 16534 16535 16537
* 51 6
= 16539 1
+ 55 51
+ 218 51
= 16542 1
+ 55 0
s 16544
+ 218 0
s 16546
= 16547 1
s 55
= 219 193
refl 16549
law 16551
subst 16550 55 1 1905 16552
= 16547 193
add0 55
law 16555
refl 16545
law 16557
subst 16554 16544 55 16556 16558
subst 16548 16549 193 16553 16559
addS 55 0
law 16561
subst 16543 16545 193 16560 16562
mulS 51 1
law 16564
subst 16540 16541 193 16563 16565
intro 16566
gen 16567
mp 16532 16538 16568
mp 57 16528 16569
intro 16570
= 10168 1
+ 16206 1
+ 16212 5
= 16574 1
= 16574 13
refl 16573
law 16577
subst 16576 16206 0 16216 16578
subst 16575 2 1 16186 16579
mulS 1 0
law 16581
subst 16572 16573 1 16580 16582
gen 16583
mp 54 16571 16584
intro 16585
* 0 193
= 16587 0
imp 49 16588
all 16589
* 0 0
= 16591 0
ind 49
mul0 0
law 16594
mp 16592 16593 16595
* 0 6
= 16597 1
+ 48 0
+ 16421 0
= 16600 1
add0 48
law 16602
subst 16601 48 0 1905 16603
mulS 0 1
law 16605
subst 16598 16599 0 16604 16606
intro 16607
gen 16608
mp 16590 16596 16609
mp 50 16586 16610
intro 16611
= 113 25
imp 16613 5642
= 128 8
= 127 5
imp 16615 16616
all 16617
spec 40 17 1905
spec 16618 5 16619
spec 16614 1 16620
= 135 1
= 15475 1
spec 14 5 12743
subst 16623 13 8 16624 1905
subst 16622 42 8 16625 15511
mp 36 16621 16626
intro 16627
gen 16628
gen 16629
gen 16630
mp 47 16612 16631
intro 16632
+ 17 193
= 16634 15413
imp 16635 37
imp 38 16636
all 16637
= 12717 12747
imp 16639 104
ind 38
subst 16166 12747 1 12751 1905
subst 2740 12717 1 16642 15432
intro 16643
mp 16640 16641 16644
= 15470 9
inj 25 8
law 16647
+ 112 6
= 16649 1
subst 16650 15413 9 16403 1905
= 1 16649
addS 17 1
law 16653
refl 16634
law 16655
subst 16652 16634 15470 16654 16656
subst 15473 16634 9 16651 16657
mp 16646 16648 16658
mp 36 1905 16659
intro 16660
intro 16661
gen 16662
mp 16638 16645 16663
gen 16664
gen 16665
mp 41 16633 16666
intro 16667
+ 112 18
= 16669 1
+ 16280 5
= 16671 1
+ 10126 1
+ 17 112
+ 16674 1
= 16675 10856
spec 10075 17 10076
spec 16676 1 16677
= 16671 13
spec 5249 5 5250
refl 19
law 16681
subst 16679 18 10126 16680 16682
subst 16672 16673 31 16678 16683
= 1 16671
+ 16280 1
= 16686 10855
spec 5304 5 5305
spec 16687 1 16688
subst 16685 19 20 16689 16682
subst 16670 19 31 16684 16690
gen 16691
gen 16692
gen 16693
mp 35 16668 16694
intro 16695
+ 17 13
+ 135 17
= 1 16698
spec 5304 1 5305
spec 10074 5 16700
refl 26
law 16702
subst 16699 26 16697 16701 16703
= 16669 113
refl 20
law 16706
subst 16705 8 13 10374 16707
subst 16670 16697 26 16704 16708
subst 16672 20 26 16709 16689
gen 16710
gen 16711
gen 16712
mp 30 16696 16713
intro 16714
+ 18 193
+ 17 15413
= 16716 16717
imp 21 16718
all 16719
+ 8 0
+ 5 12747
= 16721 16722
ind 21
+ 18 0
= 16725 1
= 18 25
= 1 12717
refl 12747
law 16729
subst 16728 12747 1 12751 16730
refl 8
law 16732
subst 16727 1 12747 16731 16733
add0 8
law 16735
subst 16726 8 16722 16734 16736
mp 16723 16724 16737
+ 16280 6
= 16739 1
s 19
s 16671
= 16742 1
s 20
s 16669
= 16745 1
+ 17 9
+ 112 16354
= 16748 113
= 1 15427
subst 16750 15413 9 16403 15443
refl 16747
law 16752
subst 16749 9 15413 16751 16753
= 1 16748
addS 17 8
law 16756
subst 16755 16747 16744 16757 16753
subst 16746 16747 16717 16754 16758
= 16742 193
refl 16741
law 16761
subst 16760 19 20 1905 16762
subst 16743 16744 16717 16759 16763
addS 18 1
law 16765
subst 16740 16741 16717 16764 16766
intro 16767
gen 16768
mp 16720 16738 16769
gen 16770
gen 16771
mp 24 16715 16772
intro 16773
= 15413 12689
imp 14 16775
all 16776
= 12747 2
ind 14
+ 0 5
= 1 16780
refl 2
law 16782
subst 16781 2 1 16186 16783
subst 16164 1 2 16784 12751
mp 16778 16779 16785
= 16354 1
s 13
= 1 12692
spec 11 1 1905
spec 10 5 16790
subst 16789 12689 16788 16791 12763
= 16354 193
refl 9
law 16794
subst 16793 8 13 1905 16795
subst 16787 16788 12689 16792 16796
subst 15428 9 12689 16797 16403
intro 16798
gen 16799
mp 16777 16786 16800
gen 16801
mp 16 16774 16802
intro 16803
+ 6 193
s 15413
= 16805 16806
imp 10 16807
all 16808
+ 193 0
= 16810 12748
ind 10
+ 6 0
= 16813 1
subst 15366 1 12747 16731 15389
add0 193
law 16816
subst 16814 193 12748 16815 16817
mp 16811 16812 16818
+ 168 6
= 16820 1
s 7
s 12695
= 16823 1
s 9
s 16354
= 16826 193
refl 16825
law 16828
subst 16827 9 15413 16751 16829
= 16823 193
refl 16822
law 16832
subst 16831 7 9 1905 16833
subst 16824 16825 16806 16830 16834
addS 6 1
law 16836
subst 16821 16822 16806 16835 16837
intro 16838
gen 16839
mp 16809 16819 16840
gen 16841
mp 12 16804 16842
intro 16843
+ 0 193
= 16845 193
imp 3 16846
all 16847
+ 0 0
= 16849 0
ind 3
add0 0
law 16852
mp 16850 16851 16853
+ 0 6
= 16855 1
s 2
s 16780
= 16858 193
refl 16857
law 16860
subst 16859 2 1 1905 16861
addS 0 1
law 16863
subst 16856 16857 193 16862 16864
intro 16865
gen 16866
mp 16848 16854 16867
mp 4 16844 16868"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 14
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 3
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 14 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 5 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 3 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → (((∀ n3 : Nat, (((n1 + n3) = n0) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n3) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False)))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → ((∃ n3 : Nat, ((n1 + n3) = n0)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n3) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n0)))))))))))) → ((((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n1)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n1))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n1)))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4))))))))))) :=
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
