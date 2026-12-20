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
v n4
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
v n1
= 17 0
imp 16 18
v n3
+ 20 3
= 21 1
imp 22 7
all 23
imp 24 7
imp 25 18
= 4 11
imp 27 7
all 28
imp 29 7
= 4 20
imp 31 7
all 32
imp 33 7
s 17
= 35 20
* 1 17
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 5 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 5
+ 52 3
v n6
= 53 54
imp 55 7
all 56
imp 57 7
+ 35 3
* 52 20
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 17
= 11 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n10
* 17 75
s 76
+ 77 3
s 52
* 79 20
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 11 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 74 94
imp 58 95
all 96
all 97
s 20
+ 99 3
s 11
* 101 17
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 20
= 5 109
imp 110 7
all 111
imp 112 7
imp 113 7
imp 107 114
imp 115 7
imp 116 7
imp 98 117
imp 118 7
imp 119 7
imp 51 120
imp 121 7
imp 122 7
all 123
imp 124 7
imp 125 7
all 126
imp 127 7
v n5
= 59 129
imp 130 7
all 131
imp 132 7
+ 129 3
* 17 54
= 134 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 133 140
imp 141 7
imp 142 7
imp 128 143
imp 144 7
imp 145 7
imp 36 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 34 154
imp 30 155
imp 156 7
imp 26 157
imp 158 7
imp 159 7
imp 19 160
imp 161 7
= 3 0
imp 16 163
+ 20 1
+ 165 3
= 166 1
imp 167 7
all 168
imp 169 7
imp 170 163
= 4 165
imp 172 7
all 173
imp 174 7
= 35 5
+ 129 1
= 59 177
imp 178 7
all 179
imp 180 7
+ 177 3
= 182 135
imp 183 7
all 184
imp 185 7
imp 186 7
imp 181 187
imp 188 7
imp 189 7
imp 128 190
imp 191 7
imp 192 7
imp 176 193
imp 194 7
imp 195 7
all 196
imp 197 7
imp 198 7
all 199
imp 200 7
imp 175 201
imp 30 202
imp 203 7
imp 171 204
imp 205 7
imp 206 7
imp 164 207
imp 208 7
= 17 3
imp 209 210
imp 162 211
all 212
all 213
v n8
* 17 215
s 216
+ 217 3
= 218 81
imp 219 7
all 220
imp 221 7
+ 86 216
= 11 223
imp 224 7
all 225
imp 226 7
imp 227 7
imp 222 228
imp 229 7
imp 74 230
imp 58 231
all 232
all 233
imp 234 117
imp 235 7
imp 236 7
imp 51 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
all 243
imp 244 7
= 3 5
imp 245 246
imp 162 247
all 248
all 249
imp 250 7
imp 214 251
imp 251 214
imp 253 7
imp 252 254
imp 255 7
imp 10 256
all 257
all 258"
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
= 7 17
imp 216 89
all 217
imp 218 89
imp 200 219
all 220
all 221
+ 51 1
= 223 5
imp 224 89
all 225
imp 226 89
imp 227 197
all 228
s 51
+ 230 1
* 51 5
s 232
= 231 233
imp 234 89
all 235
imp 236 89
* 1 233
+ 238 51
= 17 239
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
= 169 0
imp 247 89
all 248
imp 249 89
* 168 112
s 251
= 7 252
imp 253 89
all 254
imp 255 89
* 1 252
+ 257 5
= 127 258
imp 259 89
all 260
imp 261 89
imp 262 89
imp 256 263
imp 264 89
v n5
* 5 266
s 267
+ 268 1
s 168
* 270 112
s 271
= 269 272
imp 273 89
all 274
imp 275 89
* 1 272
+ 277 267
= 127 278
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 265 285
imp 250 286
all 287
all 288
imp 246 89
imp 289 290
imp 291 89
imp 292 89
imp 246 293
imp 294 89
imp 295 89
all 296
imp 297 89
imp 298 89
all 299
imp 300 89
all 301
= 25 51
imp 303 89
all 304
imp 305 89
= 0 0
imp 306 307
imp 191 307
= 231 17
imp 310 89
all 311
imp 312 89
v n7
* 5 314
s 315
+ 316 1
= 317 272
imp 318 89
all 319
imp 320 89
+ 277 315
= 127 322
imp 323 89
all 324
imp 325 89
imp 326 89
imp 321 327
imp 328 89
imp 265 329
imp 250 330
all 331
all 332
s 112
+ 334 1
= 335 233
imp 336 89
all 337
imp 338 89
+ 238 112
= 17 340
imp 341 89
all 342
imp 343 89
imp 344 89
imp 339 345
imp 346 89
imp 347 89
imp 333 348
imp 349 89
imp 350 89
imp 246 351
imp 352 89
imp 353 89
all 354
imp 355 89
imp 356 89
all 357
imp 358 89
* 5 112
= 169 360
imp 361 89
all 362
imp 363 89
imp 364 89
imp 204 365
imp 366 89
imp 367 89
imp 359 368
imp 369 89
imp 370 89
all 371
imp 372 89
imp 227 373
imp 313 374
imp 375 89
imp 309 376
imp 377 89
imp 378 89
imp 308 379
imp 380 89
imp 219 381
all 382
all 383
= 231 112
imp 385 89
all 386
imp 387 89
= 223 17
imp 389 89
all 390
imp 391 89
= 113 51
imp 393 89
all 394
imp 395 89
imp 396 191
= 5 0
imp 398 191
v n6
= 169 400
imp 401 89
all 402
imp 403 89
v n8
* 5 405
s 406
+ 407 1
= 408 272
imp 409 89
all 410
imp 411 89
+ 277 406
= 127 413
imp 414 89
all 415
imp 416 89
imp 417 89
imp 412 418
imp 419 89
imp 265 420
imp 404 421
all 422
all 423
s 127
* 425 5
s 426
= 335 427
imp 428 89
all 429
imp 430 89
* 1 427
+ 432 112
= 17 433
imp 434 89
all 435
imp 436 89
imp 437 89
imp 431 438
imp 439 89
imp 440 89
imp 424 441
imp 442 89
imp 443 89
imp 246 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 449 89
all 450
imp 451 89
= 8 112
imp 453 89
all 454
imp 455 89
* 5 127
= 335 457
imp 458 89
all 459
imp 460 89
imp 461 89
imp 456 462
imp 463 89
imp 464 89
imp 452 465
imp 466 89
imp 467 89
all 468
imp 469 89
imp 392 470
imp 388 471
imp 472 89
imp 399 473
imp 474 89
imp 475 89
imp 397 476
imp 477 89
imp 478 470
imp 392 479
imp 388 480
all 481
all 482
all 483
= 223 6
imp 485 89
all 486
imp 487 89
all 488
imp 186 89
imp 490 204
all 491
all 492
= 231 127
imp 494 89
all 495
imp 496 89
= 223 112
imp 498 89
all 499
imp 500 89
= 128 51
imp 502 89
all 503
imp 504 89
imp 505 398
= 17 0
imp 507 398
= 169 314
imp 509 89
all 510
imp 511 89
v n9
* 5 513
s 514
+ 515 1
= 516 272
imp 517 89
all 518
imp 519 89
+ 277 514
= 127 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 520 526
imp 527 89
imp 265 528
imp 512 529
all 530
all 531
s 266
* 533 5
s 534
= 335 535
imp 536 89
all 537
imp 538 89
* 1 535
+ 540 112
= 17 541
imp 542 89
all 543
imp 544 89
imp 545 89
imp 539 546
imp 547 89
imp 548 89
imp 532 549
imp 550 89
imp 551 89
imp 246 552
imp 553 89
imp 554 89
all 555
imp 556 89
imp 557 89
all 558
imp 559 89
= 8 127
imp 561 89
all 562
imp 563 89
+ 425 1
= 565 267
imp 566 89
all 567
imp 568 89
imp 569 89
imp 564 570
imp 571 89
imp 572 89
imp 560 573
imp 574 89
imp 575 89
all 576
imp 577 89
imp 501 578
imp 497 579
imp 580 89
imp 508 581
imp 582 89
imp 583 89
imp 506 584
imp 585 89
imp 461 586
imp 456 587
imp 452 588
imp 501 589
imp 497 590
all 591
all 592
all 593
all 594
= 565 533
imp 596 89
all 597
imp 598 89
+ 426 112
= 600 266
* 425 1
+ 602 17
= 603 266
imp 604 204
imp 601 605
imp 599 606
all 607
all 608
all 609
all 610
all 611
all 612
= 169 334
imp 614 89
all 615
imp 616 89
* 334 1
+ 618 17
= 619 127
imp 620 89
all 621
imp 622 89
imp 623 89
imp 617 624
imp 625 89
= 7 334
imp 627 89
all 628
imp 629 89
+ 618 5
= 631 127
imp 632 89
all 633
imp 634 89
imp 635 89
imp 630 636
imp 637 89
imp 638 104
imp 626 639
all 640
all 641
all 642
all 643
* 252 1
+ 645 5
= 646 127
imp 647 89
all 648
imp 649 89
imp 650 89
imp 256 651
imp 652 89
imp 265 653
all 654
all 655
all 656
all 657
* 334 127
s 659
= 169 660
imp 661 89
all 662
imp 663 89
* 1 660
+ 665 17
= 266 666
imp 667 89
all 668
imp 669 89
imp 670 89
imp 664 671
imp 672 89
= 7 660
imp 674 89
all 675
imp 676 89
+ 665 5
= 266 678
imp 679 89
all 680
imp 681 89
imp 682 89
imp 677 683
imp 684 89
imp 685 104
imp 673 686
all 687
all 688
all 689
all 690
all 691
* 5 400
s 693
+ 694 1
= 695 272
imp 696 89
all 697
imp 698 89
+ 277 693
= 127 700
imp 701 89
all 702
imp 703 89
imp 704 89
imp 699 705
imp 706 89
imp 265 707
imp 250 708
all 709
all 710
imp 711 348
imp 712 89
imp 713 89
imp 246 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
= 1 51
imp 722 723
all 724
all 725
= 631 17
imp 727 89
all 728
imp 729 89
imp 730 89
imp 630 731
imp 732 89
imp 733 89
all 734
imp 735 89
all 736
all 737
imp 653 265
all 739
all 740
all 741
all 742
imp 265 89
all 744
imp 745 89
all 746
all 747
all 748
s 400
= 169 750
imp 751 89
all 752
imp 753 89
imp 754 330
all 755
all 756
s 425
* 758 5
s 759
= 335 760
imp 761 89
all 762
imp 763 89
* 1 760
+ 765 112
= 17 766
imp 767 89
all 768
imp 769 89
imp 770 89
imp 764 771
imp 772 89
imp 773 89
imp 757 774
imp 775 89
imp 776 89
imp 246 777
imp 778 89
imp 779 89
all 780
imp 781 89
imp 782 89
all 783
imp 784 89
imp 512 421
all 786
all 787
imp 788 549
imp 789 89
imp 790 89
imp 246 791
imp 792 89
imp 793 89
all 794
imp 795 89
imp 796 89
all 797
imp 798 89
* 1 112
= 5 800
imp 801 89
imp 799 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 785 807
all 808
all 809
all 810
= 223 69
imp 812 89
all 813
imp 814 89
imp 227 815
imp 392 816
all 817
all 818
imp 404 330
all 820
all 821
imp 822 441
imp 823 89
imp 824 89
imp 246 825
imp 826 89
imp 827 89
all 828
imp 829 89
imp 830 89
all 831
imp 832 89
imp 833 227
all 834
all 835
imp 227 836
all 837
= 565 112
imp 839 89
all 840
imp 841 89
s 146
+ 843 1
= 844 148
imp 845 89
all 846
imp 847 89
imp 108 848
imp 392 849
imp 842 850
all 851
all 852
all 853
all 854
imp 396 398
imp 191 398
= 169 457
imp 858 89
all 859
imp 860 89
imp 861 89
imp 204 862
imp 863 89
imp 864 89
imp 799 865
imp 866 89
imp 867 89
all 868
imp 869 89
imp 227 870
imp 388 871
imp 872 89
imp 857 873
imp 874 89
imp 875 89
imp 856 876
imp 877 89
imp 833 878
imp 388 879
all 880
all 881
all 882
* 112 1
= 884 17
imp 885 89
all 886
imp 887 89
= 884 69
imp 889 89
all 890
imp 891 89
imp 888 892
all 893
all 894
all 895
imp 173 108
all 897
all 898
= 25 69
imp 900 89
all 901
imp 902 89
imp 227 903
all 904
all 905
= 59 17
imp 907 89
all 908
imp 909 89
imp 456 910
imp 227 911
all 912
imp 121 89
imp 913 914
imp 915 89
imp 916 89
imp 227 917
imp 918 89
imp 919 89
all 920
imp 921 89
all 922
all 923
* 5 5
* 5 925
s 926
= 58 927
imp 928 89
all 929
imp 930 89
imp 227 931
all 932
* 112 17
* 934 59
* 148 70
= 935 936
all 937
all 938
all 939
all 940
= 223 127
imp 942 89
all 943
imp 944 89
= 59 266
imp 946 89
all 947
imp 948 89
imp 564 949
imp 227 950
all 951
= 25 112
imp 953 89
all 954
imp 955 89
* 168 266
s 957
* 958 5
* 334 266
s 960
* 961 1
s 962
= 959 963
imp 964 89
all 965
imp 966 89
imp 967 89
all 968
imp 969 89
imp 219 970
imp 956 971
imp 952 972
imp 945 973
all 974
all 975
all 976
all 977
s 70
* 5 979
+ 980 1
* 17 981
s 982
s 69
* 984 979
= 983 985
all 986
all 987
all 988
= 59 112
imp 990 89
all 991
imp 992 89
imp 204 993
imp 227 994
all 995
= 7 112
imp 997 89
all 998
imp 999 89
* 6 127
s 1001
* 1002 1
* 660 17
s 1004
= 1003 1005
imp 1006 89
all 1007
imp 1008 89
imp 1000 1009
all 1010
imp 1011 89
all 1012
imp 1013 89
imp 996 1014
imp 392 1015
all 1016
all 1017
s 618
+ 934 5
* 1019 1020
+ 17 1021
* 1 1020
+ 1023 17
* 1024 334
+ 1025 5
= 1022 1026
all 1027
all 1028
all 1029
all 1030
* 660 1
= 1032 5
imp 1033 89
all 1034
imp 1035 89
+ 266 5
= 1037 666
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 664 1042
imp 1043 89
imp 1036 1044
imp 673 1045
all 1046
all 1047
all 1048
all 1049
all 1050
= 59 127
imp 1052 89
all 1053
imp 1054 89
imp 456 1055
imp 227 1056
all 1057
= 5 666
imp 1059 89
all 1060
imp 1061 89
imp 1062 89
imp 664 1063
imp 1064 89
= 169 266
imp 1066 89
all 1067
imp 1068 89
* 168 400
s 1070
= 7 1071
imp 1072 89
all 1073
imp 1074 89
* 1 1071
+ 1076 5
= 314 1077
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
imp 1075 1082
imp 1083 89
= 112 1077
imp 1085 89
all 1086
imp 1087 89
imp 1088 89
imp 1075 1089
imp 1090 89
imp 1084 1091
imp 1069 1092
all 1093
all 1094
imp 1095 89
imp 1065 1096
imp 1097 89
imp 1098 89
all 1099
imp 1100 89
imp 456 1101
imp 1058 1102
imp 501 1103
all 1104
all 1105
all 1106
all 1107
imp 265 564
all 1109
all 1110
all 1111
all 1112
= 128 5
imp 1114 89
all 1115
imp 1116 89
* 168 127
s 1118
= 7 1119
imp 1120 89
all 1121
imp 1122 89
* 1 1119
+ 1124 5
= 112 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1123 1130
imp 1131 89
imp 1084 1132
imp 1069 1133
all 1134
all 1135
imp 1136 89
all 1137
imp 1138 89
imp 1117 1139
imp 913 1140
imp 227 1141
all 1142
all 1143
all 1144
all 1145
* 168 314
s 1147
= 7 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 5
= 405 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 265
imp 404 1162
all 1163
all 1164
imp 1165 89
imp 440 1166
imp 1167 89
imp 1168 89
all 1169
imp 1170 89
imp 1171 89
all 1172
imp 1173 89
all 1174
all 1175
all 1176
all 1177
* 168 405
s 1179
= 7 1180
imp 1181 89
all 1182
imp 1183 89
* 1 1180
+ 1185 5
= 513 1186
imp 1187 89
all 1188
imp 1189 89
imp 1190 89
imp 1184 1191
imp 1192 89
imp 1193 1084
imp 1069 1194
all 1195
all 1196
= 169 112
imp 1198 89
all 1199
imp 1200 89
= 266 1125
imp 1202 89
all 1203
imp 1204 89
imp 1205 89
imp 1123 1206
imp 1207 89
imp 1208 1084
imp 1201 1209
imp 1197 1210
all 1211
all 1212
all 1213
all 1214
all 1215
all 1216
all 1217
* 112 266
s 1219
+ 1220 1
= 1221 760
imp 1222 89
all 1223
imp 1224 89
+ 765 1219
= 17 1226
imp 1227 89
all 1228
imp 1229 89
imp 1230 89
imp 1225 1231
imp 1232 89
imp 1233 89
imp 757 1234
imp 1235 89
imp 1236 89
imp 246 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 833 1245
all 1246
all 1247
all 1248
= 231 5
imp 1250 89
all 1251
imp 1252 89
= 6 0
imp 1254 191
= 223 168
imp 1256 89
all 1257
imp 1258 89
= 8 334
imp 1260 89
all 1261
imp 1262 89
s 334
+ 1264 1
= 1265 457
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
imp 1263 1270
imp 1271 89
imp 1272 89
imp 452 1273
imp 1274 89
imp 1275 89
all 1276
imp 1277 89
imp 1259 1278
imp 388 1279
imp 1280 89
imp 1255 1281
imp 1282 89
imp 1283 89
imp 397 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
all 1289
imp 1253 1290
all 1291
= 8 51
imp 1293 89
all 1294
imp 1295 89
imp 1296 307
imp 307 307
= 223 0
imp 1299 89
all 1300
imp 1301 89
= 8 0
imp 1303 89
all 1304
imp 1305 89
* 5 17
= 223 1307
imp 1308 89
all 1309
imp 1310 89
imp 1311 89
imp 1306 1312
imp 1313 89
imp 1314 89
imp 722 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1302 1320
imp 1253 1321
imp 1322 89
imp 1298 1323
imp 1324 89
imp 1325 89
imp 1297 1326
imp 1327 89
all 1328
imp 306 381
all 1330
all 1331
imp 478 89
all 1333
imp 1334 89
all 1335
all 1336
= 113 457
imp 1338 89
all 1339
imp 1340 89
imp 505 1254
imp 396 1254
= 6 334
v n10
* 5 1345
s 1346
+ 1347 1
= 1348 272
imp 1349 89
all 1350
imp 1351 89
+ 277 1346
= 127 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 265 1360
imp 404 1361
all 1362
all 1363
imp 1364 441
imp 1365 89
imp 1366 89
imp 246 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
= 7 266
imp 1376 89
all 1377
imp 1378 89
+ 266 1
= 1380 693
imp 1381 89
all 1382
imp 1383 89
imp 1384 89
imp 1379 1385
imp 1386 89
imp 1387 89
imp 1375 1388
imp 1389 89
imp 1390 89
imp 1344 1391
imp 1392 89
imp 1393 89
all 1394
imp 1395 89
imp 1396 89
all 1397
imp 1398 89
imp 388 1399
imp 497 1400
imp 1401 89
imp 1343 1402
imp 1403 89
imp 1404 89
imp 1342 1405
imp 1406 89
imp 1341 1407
imp 1000 1408
imp 452 1409
imp 388 1410
imp 497 1411
all 1412
all 1413
all 1414
all 1415
imp 1341 89
imp 1000 1417
imp 1418 89
imp 1419 89
imp 452 1420
imp 1421 89
imp 1422 89
imp 1254 1423
imp 1424 89
imp 1425 89
all 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1253 1431
imp 313 1432
imp 1433 89
imp 1297 1434
imp 1435 89
imp 1436 89
imp 308 1437
imp 1438 89
imp 1296 1439
all 1440
all 1441
imp 306 1439
all 1443
all 1444
imp 306 191
= 6 17
imp 404 529
all 1448
all 1449
imp 1450 441
imp 1451 89
imp 1452 89
imp 246 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
imp 1458 89
all 1459
imp 1460 89
= 7 127
imp 1462 89
all 1463
imp 1464 89
= 128 267
imp 1466 89
all 1467
imp 1468 89
imp 1469 89
imp 1465 1470
imp 1471 89
imp 1472 89
imp 1461 1473
imp 1474 89
imp 1475 89
imp 1447 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 313 1484
imp 388 1485
imp 1486 89
imp 1446 1487
imp 1488 89
imp 1489 89
imp 397 1490
imp 1491 89
imp 1492 89
all 1493
imp 1494 89
all 1495
all 1496
imp 833 89
all 1498
imp 1499 89
all 1500
all 1501
imp 1492 1484
imp 313 1503
imp 388 1504
all 1505
all 1506
all 1507
= 70 5
imp 1509 89
all 1510
imp 1511 89
imp 192 108
imp 1512 1513
all 1514
all 1515
= 565 535
imp 1517 89
all 1518
imp 1519 89
+ 540 127
= 17 1521
imp 1522 89
all 1523
imp 1524 89
imp 1525 89
imp 1520 1526
imp 1527 89
imp 1528 89
imp 788 1529
imp 1530 89
imp 1531 89
imp 246 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 799 104
imp 1540 1541
all 1542
all 1543
all 1544
all 1545
+ 405 400
= 169 1547
imp 1548 89
all 1549
imp 1550 89
imp 1551 529
all 1552
all 1553
* 266 112
s 1555
+ 1556 1
+ 400 127
s 1558
* 1559 5
s 1560
= 1557 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 1555
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1554 1575
imp 1576 89
imp 1577 89
imp 246 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
imp 1461 1586
all 1587
all 1588
imp 833 1589
all 1590
all 1591
all 1592
= 169 405
imp 1594 89
all 1595
imp 1596 89
imp 1597 529
all 1598
all 1599
* 750 5
s 1601
= 565 1602
imp 1603 89
all 1604
imp 1605 89
* 1 1602
+ 1607 127
= 17 1608
imp 1609 89
all 1610
imp 1611 89
imp 1612 89
imp 1606 1613
imp 1614 89
imp 1615 89
imp 1600 1616
imp 1617 89
imp 1618 89
imp 246 1619
imp 1620 89
imp 1621 89
all 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 560 1512
imp 1627 1628
imp 132 1629
all 1630
all 1631
all 1632
all 1633
all 1634
= 223 266
imp 1636 89
all 1637
imp 1638 89
imp 560 108
imp 1627 1640
imp 132 1641
imp 1639 1642
all 1643
all 1644
all 1645
all 1646
all 1647
= 231 266
imp 1649 89
all 1650
imp 1651 89
= 1380 51
imp 1653 89
all 1654
imp 1655 89
imp 1656 507
imp 505 507
= 6 127
v n11
* 5 1660
s 1661
+ 1662 1
= 1663 272
imp 1664 89
all 1665
imp 1666 89
+ 277 1661
= 127 1668
imp 1669 89
all 1670
imp 1671 89
imp 1672 89
imp 1667 1673
imp 1674 89
imp 265 1675
imp 404 1676
all 1677
all 1678
imp 1679 441
imp 1680 89
imp 1681 89
imp 246 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
= 7 400
imp 1691 89
all 1692
imp 1693 89
+ 400 1
= 1695 315
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1694 1700
imp 1701 89
imp 1702 89
imp 1690 1703
imp 1704 89
imp 1705 89
imp 1659 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 497 1714
imp 1652 1715
imp 1716 89
imp 1658 1717
imp 1718 89
imp 1719 89
imp 1657 1720
imp 1721 89
imp 1461 1117
imp 117 1723
imp 1722 1724
imp 1652 1725
all 1726
all 1727
all 1728
all 1729
all 1730
imp 1465 1201
imp 1461 1732
imp 1722 1733
imp 1652 1734
all 1735
all 1736
all 1737
all 1738
all 1739
imp 1492 191
imp 306 1741
all 1742
all 1743
all 1744
imp 396 1741
all 1746
all 1747
all 1748
imp 1461 1465
imp 1201 1750
imp 1722 1751
all 1752
all 1753
all 1754
all 1755
all 1756
imp 1117 117
imp 1461 1758
imp 1722 1759
all 1760
all 1761
all 1762
all 1763
all 1764
imp 1656 398
= 6 112
imp 1767 1706
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 497 1775
imp 1652 1776
imp 1777 89
imp 506 1778
imp 1779 89
imp 1780 89
imp 1766 1781
imp 1782 89
imp 1656 191
= 1380 315
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1379 1789
imp 1790 89
imp 1791 89
imp 1690 1792
imp 1793 89
imp 1794 89
imp 1447 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 388 1803
imp 1652 1804
imp 1805 89
imp 397 1806
imp 1807 89
imp 1808 89
imp 1784 1809
imp 1810 89
imp 1811 108
imp 1783 1812
imp 132 1813
all 1814
all 1815
all 1816
all 1817
all 1818
imp 1767 1391
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 388 1827
imp 497 1828
imp 1829 89
imp 856 1830
imp 1831 89
imp 1832 89
imp 506 1833
imp 1834 89
imp 505 191
imp 1447 1391
imp 1837 89
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
all 1842
imp 1843 89
imp 388 1844
imp 497 1845
imp 1846 89
imp 397 1847
imp 1848 89
imp 1849 89
imp 1836 1850
imp 1851 89
imp 1852 104
imp 1835 1853
all 1854
all 1855
all 1856
all 1857
= 1 17
imp 452 1859
imp 1835 1860
all 1861
all 1862
imp 1863 89
+ 112 51
+ 1865 1
= 1866 51
imp 1867 89
all 1868
imp 1869 89
imp 1870 191
= 231 1865
imp 1872 89
all 1873
imp 1874 89
+ 266 51
= 7 1876
imp 1877 89
all 1878
imp 1879 89
+ 1876 1
= 1881 693
imp 1882 89
all 1883
imp 1884 89
imp 1885 89
imp 1880 1886
imp 1887 89
imp 1888 89
imp 1375 1889
imp 1890 89
imp 1891 89
imp 1447 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1875 1900
imp 497 1901
imp 1902 89
imp 1871 1903
imp 1904 89
imp 1905 89
imp 1836 1906
imp 1907 89
imp 1908 104
imp 1835 1909
all 1910
all 1911
imp 1864 1912
imp 1912 1864
hyp
= 128 693
imp 1916 89
all 1917
imp 1918 89
imp 1919 89
imp 1465 1920
imp 1921 89
imp 1922 89
imp 1375 1923
imp 1924 89
imp 1925 89
imp 1447 1926
imp 1927 89
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 313 1934
imp 497 1935
imp 1936 89
imp 1446 1937
imp 1938 89
imp 1939 89
imp 1836 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
spec 1496 5 1915
spec 1945 1 1946
imp 1908 89
all 1948
= 128 315
imp 1950 89
all 1951
imp 1952 89
imp 1953 89
imp 1465 1954
imp 1955 89
imp 1956 89
imp 1690 1957
imp 1958 89
imp 1959 89
imp 1447 1960
imp 1961 89
imp 1962 89
all 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 313 1968
imp 1652 1969
imp 1970 89
imp 1446 1971
imp 1972 89
imp 1973 89
imp 1784 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
+ 5 51
spec 1496 17 1915
spec 1979 1980 1981
= 335 5
imp 1983 89
all 1984
imp 1985 89
= 17 1
imp 1987 89
imp 1986 1988
spec 189 5 1915
spec 1989 1 1990
imp 560 89
all 1992
imp 1375 89
all 1994
imp 1995 89
spec 1501 112 1915
spec 1996 5 1997
= 335 17
imp 1999 89
all 2000
imp 2001 89
+ 127 51
= 7 2003
imp 2004 89
all 2005
imp 2006 89
+ 2003 1
= 2008 51
imp 2009 89
all 2010
imp 2011 89
imp 2012 398
= 231 2003
imp 2014 89
all 2015
imp 2016 89
+ 400 51
= 7 2018
imp 2019 89
all 2020
imp 2021 89
+ 2018 1
= 2023 315
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
imp 1690 2031
imp 2032 89
imp 2033 89
imp 1767 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2017 2042
imp 1652 2043
imp 2044 89
imp 2013 2045
imp 2046 89
imp 2047 89
imp 1766 2048
imp 2049 89
= 231 400
imp 2051 89
all 2052
imp 2053 89
= 1695 51
imp 2055 89
all 2056
imp 2057 89
imp 2058 507
= 1881 51
imp 2060 89
all 2061
imp 2062 89
imp 2063 507
= 231 1876
imp 2065 89
all 2066
imp 2067 89
v n12
* 5 2069
s 2070
+ 2071 1
= 2072 272
imp 2073 89
all 2074
imp 2075 89
+ 277 2070
= 127 2077
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
imp 2076 2082
imp 2083 89
imp 265 2084
imp 404 2085
all 2086
all 2087
imp 2088 441
imp 2089 89
imp 2090 89
imp 246 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
+ 314 51
= 7 2100
imp 2101 89
all 2102
imp 2103 89
+ 2100 1
= 2105 406
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
imp 2104 2110
imp 2111 89
imp 2112 89
imp 2099 2113
imp 2114 89
imp 2115 89
imp 1659 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 2068 2124
imp 2054 2125
imp 2126 89
imp 2064 2127
imp 2128 89
imp 2129 89
imp 2059 2130
imp 2131 89
imp 1597 1361
all 2133
all 2134
= 335 1602
imp 2136 89
all 2137
imp 2138 89
+ 1607 112
= 17 2140
imp 2141 89
all 2142
imp 2143 89
imp 2144 89
imp 2139 2145
imp 2146 89
imp 2147 89
imp 2135 2148
imp 2149 89
imp 2150 89
imp 246 2151
imp 2152 89
imp 2153 89
all 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 1880 842
imp 2159 2160
imp 2132 2161
imp 2054 2162
= 231 314
imp 2164 89
all 2165
imp 2166 89
+ 314 1
= 2168 51
imp 2169 89
all 2170
imp 2171 89
= 112 0
imp 2172 2173
= 2023 51
imp 2175 89
all 2176
imp 2177 89
imp 2178 2173
= 231 2018
imp 2180 89
all 2181
imp 2182 89
= 6 266
v n13
* 5 2185
s 2186
+ 2187 1
= 2188 272
imp 2189 89
all 2190
imp 2191 89
+ 277 2186
= 127 2193
imp 2194 89
all 2195
imp 2196 89
imp 2197 89
imp 2192 2198
imp 2199 89
imp 265 2200
imp 404 2201
all 2202
all 2203
imp 2204 441
imp 2205 89
imp 2206 89
imp 246 2207
imp 2208 89
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
all 2213
imp 2214 89
+ 405 51
= 7 2216
imp 2217 89
all 2218
imp 2219 89
+ 2216 1
= 2221 514
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
imp 2220 2226
imp 2227 89
imp 2228 89
imp 2215 2229
imp 2230 89
imp 2231 89
imp 2184 2232
imp 2233 89
imp 2234 89
all 2235
imp 2236 89
imp 2237 89
all 2238
imp 2239 89
imp 2183 2240
imp 2167 2241
imp 2242 89
imp 2179 2243
imp 2244 89
imp 2245 89
imp 2174 2246
imp 2247 89
= 169 127
imp 2249 89
all 2250
imp 2251 89
imp 2022 2252
imp 1690 2253
imp 2248 2254
imp 2167 2255
all 2256
= 231 405
imp 2258 89
all 2259
imp 2260 89
+ 405 1
= 2262 51
imp 2263 89
all 2264
imp 2265 89
imp 2266 507
= 2105 51
imp 2268 89
all 2269
imp 2270 89
imp 2271 507
= 231 2100
imp 2273 89
all 2274
imp 2275 89
v n14
* 5 2277
s 2278
+ 2279 1
= 2280 272
imp 2281 89
all 2282
imp 2283 89
+ 277 2278
= 127 2285
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
imp 2284 2290
imp 2291 89
imp 265 2292
imp 404 2293
all 2294
all 2295
imp 2296 441
imp 2297 89
imp 2298 89
imp 246 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
+ 513 51
= 7 2308
imp 2309 89
all 2310
imp 2311 89
+ 2308 1
= 2313 1346
imp 2314 89
all 2315
imp 2316 89
imp 2317 89
imp 2312 2318
imp 2319 89
imp 2320 89
imp 2307 2321
imp 2322 89
imp 2323 89
imp 1659 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2276 2332
imp 2261 2333
imp 2334 89
imp 2272 2335
imp 2336 89
imp 2337 89
imp 2267 2338
imp 2339 89
imp 2104 1201
imp 2099 2341
imp 2340 2342
imp 2261 2343
all 2344
all 2345
= 231 513
imp 2347 89
all 2348
imp 2349 89
+ 513 1
= 2351 51
imp 2352 89
all 2353
imp 2354 89
imp 2355 507
v n15
* 5 2357
s 2358
+ 2359 1
= 2360 272
imp 2361 89
all 2362
imp 2363 89
+ 277 2358
= 127 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2364 2370
imp 2371 89
imp 265 2372
imp 404 2373
all 2374
all 2375
imp 2376 441
imp 2377 89
imp 2378 89
imp 246 2379
imp 2380 89
imp 2381 89
all 2382
imp 2383 89
imp 2384 89
all 2385
imp 2386 89
= 1695 1661
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 1694 2392
imp 2393 89
imp 2394 89
imp 2387 2395
imp 2396 89
imp 2397 89
imp 1659 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 497 2406
imp 2350 2407
imp 2408 89
imp 1658 2409
imp 2410 89
imp 2411 89
imp 2356 2412
imp 2413 89
imp 2215 1732
imp 2414 2415
imp 2350 2416
all 2417
all 2418
all 2419
spec 1739 127 1915
spec 2420 1865 2421
spec 2346 5 2422
spec 2257 17 2423
spec 2163 1 2424
mp 1652 2425 1915
mp 2050 2426 1915
mp 560 2427 1915
= 193 1865
= 6 1
imp 2430 186
spec 110 193 1915
spec 2431 1865 2432
= 193 2003
= 1 5
imp 2058 2173
imp 1656 2173
= 7 314
imp 2438 89
all 2439
imp 2440 89
= 2168 406
imp 2442 89
all 2443
imp 2444 89
imp 2445 89
imp 2441 2446
imp 2447 89
imp 2448 89
imp 2099 2449
imp 2450 89
imp 2451 89
imp 2184 2452
imp 2453 89
imp 2454 89
all 2455
imp 2456 89
imp 2457 89
all 2458
imp 2459 89
imp 1652 2460
imp 2054 2461
imp 2462 89
imp 2437 2463
imp 2464 89
imp 2465 89
imp 2436 2466
imp 2467 89
= 1 127
imp 2159 2469
imp 2468 2470
imp 2172 398
imp 2058 398
= 7 405
imp 2474 89
all 2475
imp 2476 89
= 2262 514
imp 2478 89
all 2479
imp 2480 89
imp 2481 89
imp 2477 2482
imp 2483 89
imp 2484 89
imp 2215 2485
imp 2486 89
imp 2487 89
imp 1767 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
all 2494
imp 2495 89
imp 2054 2496
imp 2167 2497
imp 2498 89
imp 2473 2499
imp 2500 89
imp 2501 89
imp 2472 2502
imp 2503 89
= 1 266
imp 1690 2505
imp 2504 2506
all 2507
spec 2508 17 1915
spec 2471 1 2509
mp 1722 2510 1915
mp 560 2511 1915
refl 1
law 2513
subst 2435 1 112 2512 2514
= 425 1
+ 51 112
= 1 2003
+ 1 127
= 128 2519
spec 15 112 1915
spec 2520 51 2521
refl 1865
law 2523
subst 2518 1865 2517 2522 2524
= 2003 1
+ 112 0
s 2527
+ 127 0
s 2529
= 2530 193
add0 112
law 2532
refl 2528
law 2534
subst 2531 2527 112 2533 2535
addS 112 0
law 2537
subst 2526 2528 334 2536 2538
subst 2518 1865 334 2539 2524
subst 2516 1865 2517 2522 2540
subst 2516 2517 1865 2525 2541
subst 2434 112 1 2515 2542
mp 2429 2433 2543
mp 2007 2428 2544
mp 2002 1915 2545
intro 2546
gen 2547
mp 1993 1998 2548
intro 2549
dne 2550
mp 186 1991 2551
imp 2012 191
imp 1447 2034
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2017 2561
imp 1652 2562
imp 2563 89
imp 2553 2564
imp 2565 89
imp 2566 89
imp 1784 2567
imp 2568 89
imp 2569 1987
imp 1722 2570
imp 1767 2452
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 1652 2579
imp 2054 2580
imp 2581 89
imp 1766 2582
imp 2583 89
imp 2584 89
imp 2473 2585
imp 2586 89
imp 2058 191
imp 2063 191
imp 1447 2116
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
all 2595
imp 2596 89
imp 2068 2597
imp 2054 2598
imp 2599 89
imp 2589 2600
imp 2601 89
imp 2602 89
imp 2588 2603
imp 2604 89
imp 2605 104
imp 2587 2606
all 2607
spec 2608 5 1915
spec 2571 1 2609
mp 1835 2610 1915
mp 1908 2611 1915
mp 104 2552 2612
mp 89 1915 2613
intro 2614
gen 2615
mp 1949 1982 2616
intro 2617
dne 2618
mp 89 1915 2619
intro 2620
gen 2621
mp 1494 1947 2622
intro 2623
dne 2624
intro 2625
intro 2626
mp 1914 1915 2627
imp 456 1987
imp 121 2629
spec 214 5 1915
spec 2630 1 2631
= 113 1865
imp 2633 89
all 2634
imp 2635 89
= 128 2003
imp 2637 89
all 2638
imp 2639 89
imp 2569 121
imp 1722 2641
imp 2640 2642
= 1380 1876
imp 2644 89
all 2645
imp 2646 89
imp 2605 108
imp 2587 2648
imp 2647 2649
all 2650
= 1695 112
imp 2652 89
all 2653
imp 2654 89
imp 2172 191
= 1380 514
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 1379 2661
imp 2662 89
imp 2663 89
imp 2215 2664
imp 2665 89
imp 2666 89
imp 1447 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 388 2675
imp 2167 2676
imp 2677 89
imp 397 2678
imp 2679 89
imp 2680 89
imp 2656 2681
imp 2682 89
imp 2683 108
imp 2504 2684
imp 2655 2685
all 2686
all 2687
+ 17 51
imp 2266 398
= 1695 1346
imp 2691 89
all 2692
imp 2693 89
imp 2694 89
imp 1694 2695
imp 2696 89
imp 2697 89
imp 2307 2698
imp 2699 89
imp 2700 89
imp 1767 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 497 2709
imp 2261 2710
imp 2711 89
imp 506 2712
imp 2713 89
imp 2714 89
imp 2690 2715
imp 2716 89
imp 2266 191
= 1380 1346
imp 2719 89
all 2720
imp 2721 89
imp 2722 89
imp 1379 2723
imp 2724 89
imp 2725 89
imp 2307 2726
imp 2727 89
imp 2728 89
imp 1447 2729
imp 2730 89
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
all 2735
imp 2736 89
imp 388 2737
imp 2261 2738
imp 2739 89
imp 397 2740
imp 2741 89
imp 2742 89
imp 2718 2743
imp 2744 89
imp 2745 108
imp 2717 2746
imp 132 2747
all 2748
all 2749
all 2750
spec 1818 112 1915
spec 2751 17 2752
spec 2688 2689 2753
spec 2651 5 2754
spec 2643 1 2755
= 2689 2689
spec 2634 51 1915
refl 2689
law 2759
mp 2757 2758 2760
intro 2761
mp 2636 2756 2762
mp 1835 2763 1915
mp 1908 2764 1915
mp 108 2632 2765
imp 1986 89
imp 2767 456
spec 492 5 1915
spec 2768 1 2769
imp 1375 2469
imp 2587 2771
all 2772
all 2773
= 1380 5
imp 2775 89
all 2776
imp 2777 89
= 8 266
imp 2779 89
all 2780
imp 2781 89
spec 214 1 1915
spec 213 127 2783
= 7 533
imp 2785 89
all 2786
imp 2787 89
spec 898 1 1915
spec 897 127 2789
= 1876 1
+ 51 127
= 1 533
= 533 1
+ 1 266
= 1380 2795
spec 15 127 1915
spec 2796 51 2797
= 1 1876
+ 266 0
s 2800
= 2801 193
add0 127
law 2803
refl 2530
law 2805
subst 2802 2529 127 2804 2806
addS 127 0
law 2808
subst 2791 2530 425 2807 2809
refl 2003
law 2811
subst 2799 2003 425 2810 2812
subst 2794 2003 2792 2798 2813
refl 425
law 2815
subst 2793 425 2792 2814 2816
subst 2791 2792 425 2817 2798
= 335 127
imp 2819 89
all 2820
imp 2821 89
imp 512 1676
all 2823
all 2824
imp 2825 549
imp 2826 89
imp 2827 89
imp 246 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2836 2022
imp 2822 2837
imp 2248 2838
= 127 0
imp 2266 2840
imp 2271 2840
= 6 400
imp 2843 2324
imp 2844 89
imp 2845 89
all 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2276 2851
imp 2261 2852
imp 2853 89
imp 2842 2854
imp 2855 89
imp 2856 89
imp 2841 2857
imp 2858 89
imp 2099 2104
imp 1069 2860
imp 2859 2861
all 2862
= 2221 51
imp 2864 89
all 2865
imp 2866 89
imp 2867 507
= 231 2216
imp 2869 89
all 2870
imp 2871 89
+ 1345 51
= 7 2873
imp 2874 89
all 2875
imp 2876 89
+ 2873 1
= 2878 1661
imp 2879 89
all 2880
imp 2881 89
imp 2882 89
imp 2877 2883
imp 2884 89
imp 2885 89
imp 2387 2886
imp 2887 89
imp 2888 89
imp 1659 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
imp 2872 2897
imp 2350 2898
imp 2899 89
imp 2868 2900
imp 2901 89
imp 2902 89
imp 2356 2903
imp 2904 89
imp 2215 2220
imp 1201 2906
imp 2905 2907
all 2908
all 2909
+ 1345 1
= 2911 51
imp 2912 89
all 2913
imp 2914 89
imp 2915 507
= 231 1345
imp 2917 89
all 2918
imp 2919 89
v n16
* 5 2921
s 2922
+ 2923 1
= 2924 272
imp 2925 89
all 2926
imp 2927 89
+ 277 2922
= 127 2929
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
imp 2928 2934
imp 2935 89
imp 265 2936
imp 404 2937
all 2938
all 2939
imp 2940 441
imp 2941 89
imp 2942 89
imp 246 2943
imp 2944 89
imp 2945 89
all 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
= 1695 2070
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 1694 2956
imp 2957 89
imp 2958 89
imp 2951 2959
imp 2960 89
imp 2961 89
imp 1659 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 497 2970
imp 2920 2971
imp 2972 89
imp 1658 2973
imp 2974 89
imp 2975 89
imp 2916 2976
imp 2977 89
imp 2307 1465
imp 1201 2979
imp 2978 2980
all 2981
all 2982
all 2983
spec 1756 266 1915
spec 2984 2003 2985
spec 2910 17 2986
spec 2863 5 2987
spec 2839 1 2988
mp 2132 2989 1915
imp 2172 2840
imp 2058 2840
imp 2843 2488
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
imp 2054 3000
imp 2167 3001
imp 3002 89
imp 2992 3003
imp 3004 89
imp 3005 89
imp 2991 3006
imp 3007 89
imp 1447 2488
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 2054 3016
imp 2167 3017
imp 3018 89
imp 2588 3019
imp 3020 89
imp 3021 89
imp 2656 3022
imp 3023 89
= 127 1
imp 3024 3025
imp 3008 3026
= 7 513
imp 3028 89
all 3029
imp 3030 89
= 2351 1346
imp 3032 89
all 3033
imp 3034 89
imp 3035 89
imp 3031 3036
imp 3037 89
imp 3038 89
imp 2307 3039
imp 3040 89
imp 3041 89
imp 1767 3042
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 2167 3050
imp 2261 3051
imp 3052 89
imp 2472 3053
imp 3054 89
imp 3055 89
imp 2690 3056
imp 3057 89
imp 1447 3042
imp 3059 89
imp 3060 89
all 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 2167 3066
imp 2261 3067
imp 3068 89
imp 2656 3069
imp 3070 89
imp 3071 89
imp 2718 3072
imp 3073 89
imp 3074 104
imp 3058 3075
all 3076
imp 2355 398
= 1380 1661
imp 3079 89
all 3080
imp 3081 89
imp 3082 89
imp 1379 3083
imp 3084 89
imp 3085 89
imp 2387 3086
imp 3087 89
imp 3088 89
imp 1767 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 388 3097
imp 2350 3098
imp 3099 89
imp 856 3100
imp 3101 89
imp 3102 89
imp 3078 3103
imp 3104 89
imp 2355 191
imp 1447 3089
imp 3107 89
imp 3108 89
all 3109
imp 3110 89
imp 3111 89
all 3112
imp 3113 89
imp 388 3114
imp 2350 3115
imp 3116 89
imp 397 3117
imp 3118 89
imp 3119 89
imp 3106 3120
imp 3121 89
imp 3122 104
imp 3105 3123
all 3124
all 3125
spec 1857 266 1915
spec 3126 127 3127
spec 3077 112 3128
spec 3027 5 3129
mp 2468 3130 1915
mp 2587 3131 1915
subst 1465 112 5 3132 1915
mp 1201 2990 3133
mp 1375 3134 1915
subst 186 2003 425 2818 3135
mp 2788 2790 3136
mp 2782 2784 3137
= 25 17
imp 3139 89
all 3140
imp 3141 89
imp 2172 507
imp 1659 2488
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 2054 3151
imp 2167 3152
imp 3153 89
imp 2059 3154
imp 3155 89
imp 3156 89
imp 3143 3157
imp 3158 89
= 113 112
imp 3160 89
all 3161
imp 3162 89
= 1695 5
imp 3164 89
all 3165
imp 3166 89
imp 2836 3167
imp 3163 3168
imp 3159 3169
imp 2167 3170
imp 2266 2173
imp 2184 3042
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
imp 3177 89
all 3178
imp 3179 89
imp 2167 3180
imp 2261 3181
imp 3182 89
imp 2174 3183
imp 3184 89
imp 3185 89
imp 3172 3186
imp 3187 89
= 128 17
imp 3189 89
all 3190
imp 3191 89
= 2168 5
imp 3193 89
all 3194
imp 3195 89
imp 2099 3196
imp 3192 3197
imp 3188 3198
imp 2261 3199
all 3200
= 7 1345
imp 3202 89
all 3203
imp 3204 89
= 2911 1661
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
imp 3205 3210
imp 3211 89
imp 3212 89
imp 2387 3213
imp 3214 89
imp 3215 89
imp 1659 3216
imp 3217 89
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
all 3222
imp 3223 89
imp 2261 3224
imp 2350 3225
imp 3226 89
imp 2267 3227
imp 3228 89
imp 3229 89
imp 2356 3230
imp 3231 89
= 2262 5
imp 3233 89
all 3234
imp 3235 89
imp 2215 3236
imp 117 3237
imp 3232 3238
imp 2350 3239
all 3240
all 3241
imp 2307 1117
imp 117 3243
imp 2978 3244
imp 2920 3245
all 3246
all 3247
all 3248
spec 1730 266 1915
spec 3249 127 3250
spec 3242 5 3251
spec 3201 5 3252
spec 3171 1 3253
mp 2054 3254 1915
mp 2587 3255 1915
spec 92 5 1915
mp 3142 3256 3257
mp 1375 3258 1915
mp 2778 3138 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 2774 1915 3264
intro 3265
mp 490 2770 3266
mp 204 2766 3267
intro 3268
intro 3269
gen 3270
gen 3271
intro 3272
mp 1913 2628 3273
intro 3274
intro 3275
gen 3276
gen 3277
intro 3278
imp 505 89
imp 1461 89
all 3281
spec 1996 1 1997
imp 512 1361
all 3284
all 3285
imp 3286 549
imp 3287 89
imp 3288 89
imp 246 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 2778 132
imp 3297 3298
imp 2468 3299
= 1380 17
imp 3301 89
all 3302
imp 3303 89
imp 3167 3304
imp 1690 3305
imp 3008 3306
all 3307
imp 1659 3042
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 2167 3316
imp 2261 3317
imp 3318 89
imp 3143 3319
imp 3320 89
imp 3321 89
imp 2267 3322
imp 3323 89
imp 3196 117
imp 2099 3325
imp 3324 3326
all 3327
all 3328
imp 2215 1758
imp 2414 3330
all 3331
all 3332
all 3333
spec 1764 127 1915
spec 3334 112 3335
spec 3329 17 3336
spec 3308 5 3337
spec 3300 1 3338
mp 1722 3339 1915
mp 1461 3340 1915
imp 1659 2452
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
imp 1652 3349
imp 2054 3350
imp 3351 89
imp 1657 3352
imp 3353 89
imp 3354 89
imp 2059 3355
imp 3356 89
imp 3297 2778
imp 3163 3358
imp 3357 3359
imp 2054 3360
imp 2184 2488
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 2054 3369
imp 2167 3370
imp 3371 89
imp 2436 3372
imp 3373 89
imp 3374 89
imp 2174 3375
imp 3376 89
imp 1690 3167
imp 3192 3378
imp 3377 3379
imp 2167 3380
all 3381
imp 117 3197
imp 3324 3383
imp 2261 3384
all 3385
all 3386
imp 2215 1117
imp 117 3388
imp 2414 3389
imp 2350 3390
all 3391
all 3392
all 3393
spec 1730 127 1915
spec 3394 112 3395
spec 3387 5 3396
spec 3382 5 3397
spec 3361 1 3398
mp 1652 3399 1915
mp 1783 3400 1915
mp 3142 3401 3257
mp 1461 3402 1915
mp 1117 3341 3403
mp 117 1915 3404
intro 3405
gen 3406
mp 3282 3283 3407
intro 3408
dne 3409
mp 108 2632 3410
= 113 127
imp 3412 89
all 3413
imp 3414 89
imp 2778 3415
imp 2159 3416
imp 3357 3417
imp 3167 3192
imp 1690 3419
imp 3377 3420
all 3421
spec 3329 5 3336
spec 3422 17 3423
spec 3418 1 3424
mp 1783 3425 1915
mp 560 3426 1915
= 128 127
imp 3428 89
all 3429
imp 3430 89
imp 2159 2778
imp 3431 3432
imp 2468 3433
imp 2054 3434
imp 3304 3378
imp 3008 3436
imp 2167 3437
all 3438
spec 3387 17 3396
spec 3439 17 3440
spec 3435 1 3441
mp 1652 3442 1915
mp 1722 3443 1915
spec 92 17 1915
mp 3163 3444 3445
mp 560 3446 1915
mp 1117 3427 3447
mp 956 1915 3448
intro 3449
gen 3450
mp 1993 1998 3451
intro 3452
dne 3453
mp 204 3411 3454
intro 3455
imp 2778 89
imp 3457 1379
spec 221 112 1915
spec 3458 51 3459
mp 3280 3460 1915
mp 497 3456 3461
mp 104 1915 3462
intro 3463
imp 1447 1706
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 497 3472
imp 1652 3473
imp 3474 89
imp 1836 3475
imp 3476 89
imp 3477 89
imp 1784 3478
imp 3479 89
imp 3480 191
imp 1656 3481
= 128 406
imp 3483 89
all 3484
imp 3485 89
imp 3486 89
imp 1465 3487
imp 3488 89
imp 3489 89
imp 2099 3490
imp 3491 89
imp 3492 89
imp 1447 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
imp 313 3501
imp 2054 3502
imp 3503 89
imp 1446 3504
imp 3505 89
imp 3506 89
imp 2588 3507
imp 3508 89
imp 3509 191
imp 2058 3510
all 3511
spec 1748 112 1915
spec 3512 17 3513
spec 3482 1 3514
mp 505 3515 1915
mp 1852 3516 1915
subst 2435 1 0 3517 2514
spec 3482 5 3514
mp 505 3519 1915
mp 1835 3520 1915
subst 1987 0 1 3518 3521
mp 104 1915 3522
intro 3523
mp 3280 3464 3524
intro 3525
dne 3526
intro 3527
intro 3528
gen 3529
gen 3530
gen 3531
gen 3532
mp 1858 3279 3533
intro 3534
imp 1656 89
imp 1690 89
all 3537
imp 3538 89
spec 1501 127 1915
spec 3539 1 3540
imp 3167 132
imp 2836 3542
imp 3377 3543
imp 2843 3042
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 2167 3552
imp 2261 3553
imp 3554 89
imp 2991 3555
imp 3556 89
imp 3557 89
imp 2841 3558
imp 3559 89
imp 3196 3304
imp 2099 3561
imp 3560 3562
all 3563
imp 3236 117
imp 2215 3565
imp 3232 3566
all 3567
all 3568
imp 2307 1758
imp 2978 3570
all 3571
all 3572
all 3573
spec 1764 266 1915
spec 3574 127 3575
spec 3569 17 3576
spec 3564 5 3577
spec 3544 1 3578
mp 3357 3579 1915
mp 1375 3580 1915
= 1380 127
imp 3582 89
all 3583
imp 3584 89
= 1695 266
imp 3586 89
all 3587
imp 3588 89
imp 2778 3167
imp 3589 3590
= 2168 17
imp 3592 89
all 3593
imp 3594 89
imp 108 3196
imp 3595 3596
all 3597
spec 125 127 1915
spec 3598 112 3599
spec 3591 1 3600
mp 3585 3601 1915
= 1695 406
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
imp 1694 3607
imp 3608 89
imp 3609 89
imp 2099 3610
imp 3611 89
imp 3612 89
imp 1767 3613
imp 3614 89
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 497 3621
imp 2054 3622
imp 3623 89
imp 506 3624
imp 3625 89
imp 3626 89
imp 2473 3627
imp 3628 89
= 2168 514
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
imp 2441 3634
imp 3635 89
imp 3636 89
imp 2215 3637
imp 3638 89
imp 3639 89
imp 1659 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 1652 3648
imp 2167 3649
imp 3650 89
imp 1657 3651
imp 3652 89
imp 3653 89
imp 3143 3654
imp 3655 89
imp 2836 2778
imp 3163 3657
imp 3656 3658
imp 2167 3659
= 2262 1346
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 2477 3665
imp 3666 89
imp 3667 89
imp 2307 3668
imp 3669 89
imp 3670 89
imp 2184 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 2054 3679
imp 2261 3680
imp 3681 89
imp 2436 3682
imp 3683 89
imp 3684 89
imp 3172 3685
imp 3686 89
imp 2099 3167
imp 3192 3688
imp 3687 3689
imp 2261 3690
all 3691
= 2351 1661
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
imp 3031 3697
imp 3698 89
imp 3699 89
imp 2387 3700
imp 3701 89
imp 3702 89
imp 1659 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
all 3709
imp 3710 89
imp 2167 3711
imp 2350 3712
imp 3713 89
imp 3143 3714
imp 3715 89
imp 3716 89
imp 2356 3717
imp 3718 89
imp 2215 3196
imp 117 3720
imp 3719 3721
imp 2350 3722
all 3723
all 3724
spec 3249 112 3250
spec 3725 5 3726
spec 3692 5 3727
spec 3660 1 3728
imp 2058 89
imp 3196 89
imp 3731 2441
spec 221 266 1915
spec 3732 51 3733
mp 3730 3734 1915
mp 2054 3729 3735
mp 3629 3736 1915
mp 3142 3737 3257
mp 1375 3738 1915
mp 1117 3602 3739
mp 2778 3581 3740
mp 117 1915 3741
intro 3742
gen 3743
mp 1995 3541 3744
intro 3745
dne 3746
mp 108 1915 3747
intro 3748
imp 1447 2452
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 1652 3757
imp 2054 3758
imp 3759 89
imp 1784 3760
imp 3761 89
imp 3762 89
imp 2588 3763
imp 3764 89
imp 3765 191
imp 2058 3766
= 128 514
imp 3768 89
all 3769
imp 3770 89
imp 3771 89
imp 1465 3772
imp 3773 89
imp 3774 89
imp 2215 3775
imp 3776 89
imp 3777 89
imp 1447 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
all 3784
imp 3785 89
imp 313 3786
imp 2167 3787
imp 3788 89
imp 1446 3789
imp 3790 89
imp 3791 89
imp 2656 3792
imp 3793 89
imp 3794 191
imp 2172 3795
all 3796
spec 1748 127 1915
spec 3797 112 3798
spec 3767 5 3799
mp 1656 3800 1915
mp 1783 3801 1915
refl 5
law 3803
subst 1859 5 0 3802 3804
spec 97 1 1915
subst 204 0 5 3805 3806
mp 108 1915 3807
intro 3808
mp 3536 3749 3809
intro 3810
dne 3811
intro 3812
intro 3813
intro 3814
gen 3815
gen 3816
gen 3817
gen 3818
gen 3819
mp 1819 3535 3820
intro 3821
imp 1201 89
spec 2768 17 2769
spec 181 1 1915
imp 2778 186
imp 1069 3826
imp 108 1986
imp 2002 3828
all 3829
spec 125 193 1915
spec 3830 112 3831
spec 3827 1 3832
imp 3297 1379
imp 2822 3834
imp 2468 3835
imp 1690 1694
imp 1069 3837
imp 3008 3838
all 3839
imp 2099 2441
imp 1201 3841
imp 3324 3842
all 3843
all 3844
imp 2215 1465
imp 1201 3846
imp 2414 3847
all 3848
all 3849
all 3850
spec 1756 127 1915
spec 3851 112 3852
spec 3845 17 3853
spec 3840 5 3854
spec 3836 1 3855
mp 1722 3856 1915
mp 1201 3857 1915
mp 1461 3858 1915
mp 1465 3833 3859
mp 1117 3860 1915
mp 180 3825 3861
intro 3862
mp 3823 3824 3863
intro 3864
intro 3865
intro 3866
gen 3867
gen 3868
gen 3869
gen 3870
gen 3871
mp 1765 3822 3872
intro 3873
imp 3765 3757
imp 1652 3875
imp 2054 3876
imp 3794 3786
imp 313 3878
imp 2167 3879
all 3880
spec 1507 127 1915
spec 3881 112 3882
spec 3877 17 3883
mp 1652 3884 1915
mp 497 3885 3461
mp 1722 3886 1915
= 335 400
imp 3888 89
all 3889
imp 3890 89
= 335 6
imp 3892 89
all 3893
imp 3894 89
= 565 168
imp 3896 89
all 3897
imp 3898 89
= 565 5
imp 3900 89
all 3901
imp 3902 89
imp 186 3903
imp 3899 3904
+ 533 1
= 3906 17
imp 3907 89
all 3908
imp 3909 89
= 3906 5
imp 3911 89
all 3912
imp 3913 89
imp 108 3914
imp 3910 3915
all 3916
spec 125 168 1915
spec 3917 193 3918
spec 3905 266 3919
= 565 6
imp 3921 89
all 3922
imp 3923 89
imp 1117 3924
spec 175 17 1915
spec 3925 1 3926
imp 1597 1676
all 3928
all 3929
= 3906 1602
imp 3931 89
all 3932
imp 3933 89
+ 1607 266
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3934 3940
imp 3941 89
imp 3942 89
imp 3930 3943
imp 3944 89
imp 3945 89
imp 246 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
= 223 314
imp 3955 89
all 3956
imp 3957 89
= 223 405
imp 3959 89
all 3960
imp 3961 89
= 1380 112
imp 3963 89
all 3964
imp 3965 89
= 169 513
imp 3967 89
all 3968
imp 3969 89
imp 3970 2085
all 3971
all 3972
+ 750 1
s 314
* 3975 5
s 3976
= 3974 3977
imp 3978 89
all 3979
imp 3980 89
* 1 3977
+ 3982 400
= 17 3983
imp 3984 89
all 3985
imp 3986 89
imp 3987 89
imp 3981 3988
imp 3989 89
imp 3990 89
imp 3973 3991
imp 3992 89
imp 3993 89
imp 246 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
imp 512 2085
all 4003
all 4004
imp 4005 549
imp 4006 89
imp 4007 89
imp 246 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 1117
imp 4002 4017
imp 3966 4018
imp 3962 4019
= 223 513
imp 4021 89
all 4022
imp 4023 89
= 1695 127
imp 4025 89
all 4026
imp 4027 89
= 169 1345
imp 4029 89
all 4030
imp 4031 89
imp 4032 2201
all 4033
all 4034
s 405
* 4036 5
s 4037
= 565 4038
imp 4039 89
all 4040
imp 4041 89
* 1 4038
+ 4043 127
= 17 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
imp 4042 4049
imp 4050 89
imp 4051 89
imp 4035 4052
imp 4053 89
imp 4054 89
imp 246 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 1597 2201
all 4064
all 4065
imp 4066 2148
imp 4067 89
imp 4068 89
imp 246 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 108
imp 4063 4078
imp 4028 4079
imp 4024 4080
all 4081
= 223 1345
imp 4083 89
all 4084
imp 4085 89
= 2168 112
imp 4087 89
all 4088
imp 4089 89
= 169 1660
imp 4091 89
all 4092
imp 4093 89
imp 4094 2293
all 4095
all 4096
s 513
* 4098 5
s 4099
= 565 4100
imp 4101 89
all 4102
imp 4103 89
* 1 4100
+ 4105 127
= 17 4106
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
imp 4104 4111
imp 4112 89
imp 4113 89
imp 4097 4114
imp 4115 89
imp 4116 89
imp 246 4117
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 89
all 4123
imp 4124 89
imp 512 2293
all 4126
all 4127
imp 4128 549
imp 4129 89
imp 4130 89
imp 246 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 108
imp 4125 4140
imp 4090 4141
imp 4086 4142
all 4143
all 4144
= 223 1660
imp 4146 89
all 4147
imp 4148 89
imp 1597 2373
all 4150
all 4151
imp 4152 1616
imp 4153 89
imp 4154 89
imp 246 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 512 2373
all 4164
all 4165
imp 4166 549
imp 4167 89
imp 4168 89
imp 246 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 89
all 4175
imp 4176 89
imp 4177 108
imp 4163 4178
imp 132 4179
imp 4149 4180
all 4181
all 4182
all 4183
spec 1647 400 1915
spec 4184 112 4185
spec 4145 5 4186
spec 4082 17 4187
spec 4020 1 4188
= 223 230
imp 4190 89
all 4191
imp 4192 89
imp 1253 227
imp 4193 4194
imp 108 227
imp 392 4196
all 4197
spec 125 51 1915
spec 4198 230 4199
spec 4195 400 4200
spec 102 51 1915
mp 4193 4201 4202
mp 2167 4203 1915
mp 3958 4189 4204
= 3906 6
imp 4206 89
all 4207
imp 4208 89
imp 4209 2778
spec 898 112 1915
spec 4210 5 4211
= 1 168
refl 6
law 4214
subst 4213 6 127 1915 4215
subst 3914 127 6 4216 1915
mp 3899 4212 4217
mp 3192 4205 4218
mp 3954 4219 1915
mp 1690 4220 1915
mp 121 3927 4221
mp 3895 3920 4222
mp 1694 4223 1915
intro 4224
mp 1699 1915 1915
intro 4226
intro 4227
mp 1701 1915 4228
intro 4229
dne 4230
mp 1699 4225 4231
intro 4232
mp 1694 1915 1915
intro 4234
intro 4235
mp 1701 1915 4236
intro 4237
dne 4238
mp 1694 4233 4239
intro 4240
mp 1702 1915 1915
intro 4242
intro 4243
mp 1704 1915 4244
intro 4245
dne 4246
mp 1702 4241 4247
intro 4248
mp 1690 1915 1915
intro 4250
intro 4251
mp 1704 1915 4252
intro 4253
dne 4254
mp 1690 4249 4255
intro 4256
mp 1705 1915 1915
intro 4258
intro 4259
mp 1707 1915 4260
intro 4261
dne 4262
mp 1705 4257 4263
intro 4264
mp 1659 1915 1915
intro 4266
intro 4267
mp 1707 1915 4268
intro 4269
dne 4270
mp 1659 4265 4271
intro 4272
mp 1708 4273 1915
mp 3891 1915 4274
intro 4275
gen 4276
mp 1710 1915 4277
intro 4278
dne 4279
mp 1069 1915 4280
intro 4281
gen 4282
mp 1713 3887 4283
intro 4284
dne 4285
intro 4286
imp 3167 89
imp 4288 1694
spec 221 127 1915
spec 4289 51 4290
mp 3536 4291 1915
mp 1652 4287 4292
mp 1465 1915 4293
intro 4294
= 169 17
imp 4296 89
all 4297
imp 4298 89
spec 181 5 1915
imp 1117 1986
imp 2822 4301
= 565 17
imp 4303 89
all 4304
imp 4305 89
imp 108 3903
imp 4306 4307
all 4308
spec 125 6 1915
spec 4309 17 4310
spec 4302 5 4311
mp 1201 4312 1915
= 1 112
imp 1656 3766
imp 306 3795
all 4316
spec 1744 127 1915
spec 4317 112 4318
spec 4315 17 4319
mp 505 4320 1915
mp 1722 4321 1915
refl 17
law 4323
subst 4314 17 0 4322 4324
spec 97 5 1915
subst 456 0 17 4325 4326
mp 117 4313 4327
mp 4299 4300 4328
intro 4329
dne 4330
mp 1465 1915 4331
intro 4332
mp 3280 4295 4333
intro 4334
dne 4335
mp 1465 1915 4336
intro 4337
spec 3767 17 3799
mp 1656 4339 1915
mp 1722 4340 1915
subst 4314 17 0 4341 4324
subst 456 0 17 4342 4326
mp 117 4313 4343
mp 4299 4300 4344
intro 4345
dne 4346
mp 1465 1915 4347
intro 4348
mp 3536 4338 4349
intro 4350
dne 4351
intro 4352
intro 4353
intro 4354
gen 4355
gen 4356
gen 4357
gen 4358
gen 4359
mp 1757 3874 4360
intro 4361
mp 397 1915 1915
intro 4363
intro 4364
mp 1491 1915 4365
intro 4366
dne 4367
mp 396 4368 1915
intro 4369
intro 4370
gen 4371
gen 4372
gen 4373
mp 1749 4362 4374
intro 4375
mp 1489 1915 1915
intro 4377
intro 4378
mp 1491 1915 4379
intro 4380
dne 4381
mp 1446 1915 1915
intro 4383
intro 4384
mp 1488 4382 4385
intro 4386
dne 4387
mp 306 4388 1915
intro 4389
intro 4390
gen 4391
gen 4392
gen 4393
mp 1745 4376 4394
intro 4395
imp 117 89
imp 1117 89
imp 4398 1465
spec 221 17 1915
spec 4399 5 4400
mp 1465 3833 1915
imp 132 3358
imp 2468 4403
imp 2054 4404
spec 3439 5 3440
spec 4405 1 4406
mp 1652 4407 1915
mp 1722 4408 1915
mp 117 4409 1915
mp 1461 4410 1915
mp 1117 4402 4411
mp 180 3825 4412
intro 4413
mp 4397 4401 4414
intro 4415
intro 4416
intro 4417
intro 4418
gen 4419
gen 4420
gen 4421
gen 4422
gen 4423
mp 1740 4396 4424
intro 4425
+ 315 1
= 4427 112
imp 4428 89
all 4429
imp 4430 89
* 17 405
= 2168 4432
imp 4433 89
all 4434
imp 4435 89
+ 4432 1
= 4437 5
imp 4438 89
all 4439
imp 4440 89
imp 4441 3196
imp 4436 4442
= 2262 17
imp 4444 89
all 4445
imp 4446 89
imp 108 3236
imp 4447 4448
all 4449
* 1 400
spec 125 266 1915
spec 4450 4451 4452
spec 4443 17 4453
mp 1699 4454 1915
imp 754 1676
all 4456
all 4457
* 112 513
s 4459
+ 4460 1
= 4461 760
imp 4462 89
all 4463
imp 4464 89
+ 765 4459
= 17 4466
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
imp 4465 4471
imp 4472 89
imp 4473 89
imp 4458 4474
imp 4475 89
imp 4476 89
imp 246 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
imp 4482 89
all 4483
imp 4484 89
= 335 266
imp 4486 89
all 4487
imp 4488 89
= 169 3975
imp 4490 89
all 4491
imp 4492 89
imp 4493 2085
all 4494
all 4495
* 127 1345
s 4497
+ 4498 1
s 533
* 4500 5
s 4501
= 4499 4502
imp 4503 89
all 4504
imp 4505 89
* 1 4502
+ 4507 4497
= 17 4508
imp 4509 89
all 4510
imp 4511 89
imp 4512 89
imp 4506 4513
imp 4514 89
imp 4515 89
imp 4496 4516
imp 4517 89
imp 4518 89
imp 246 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
= 335 3977
imp 4528 89
all 4529
imp 4530 89
+ 3982 112
= 17 4532
imp 4533 89
all 4534
imp 4535 89
imp 4536 89
imp 4531 4537
imp 4538 89
imp 4539 89
imp 3973 4540
imp 4541 89
imp 4542 89
imp 246 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 4548 89
all 4549
imp 4550 89
imp 4551 4441
imp 4527 4552
imp 4489 4553
imp 3962 4554
= 565 400
imp 4556 89
all 4557
imp 4558 89
= 169 4036
imp 4560 89
all 4561
imp 4562 89
imp 4563 2201
all 4564
all 4565
s 750
* 4567 5
s 4568
= 565 4569
imp 4570 89
all 4571
imp 4572 89
* 1 4569
+ 4574 127
= 17 4575
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
imp 4573 4580
imp 4581 89
imp 4582 89
imp 4566 4583
imp 4584 89
imp 4585 89
imp 246 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
= 335 4038
imp 4595 89
all 4596
imp 4597 89
+ 4043 112
= 17 4599
imp 4600 89
all 4601
imp 4602 89
imp 4603 89
imp 4598 4604
imp 4605 89
imp 4606 89
imp 4035 4607
imp 4608 89
imp 4609 89
imp 246 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 108
imp 4594 4619
imp 4559 4620
imp 4024 4621
all 4622
= 3906 112
imp 4624 89
all 4625
imp 4626 89
= 169 4098
imp 4628 89
all 4629
imp 4630 89
imp 4631 2293
all 4632
all 4633
s 3975
* 4635 5
s 4636
= 565 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 127
= 17 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
imp 4650 89
imp 4634 4651
imp 4652 89
imp 4653 89
imp 246 4654
imp 4655 89
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
all 4660
imp 4661 89
imp 4662 4140
imp 4627 4663
imp 4086 4664
all 4665
all 4666
spec 4184 6 4185
spec 4667 112 4668
spec 4623 4451 4669
spec 4555 17 4670
mp 3958 4671 4204
subst 2782 127 6 4216 1915
mp 2252 4672 4673
* 112 1345
s 4675
+ 4676 1
= 4677 4502
imp 4678 89
all 4679
imp 4680 89
+ 4507 4675
= 17 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 89
imp 4496 4690
imp 4691 89
imp 4692 89
imp 246 4693
imp 4694 89
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
all 4699
imp 4700 89
imp 4016 4701
imp 754 2201
all 4703
all 4704
* 112 1660
s 4706
+ 4707 1
= 4708 760
imp 4709 89
all 4710
imp 4711 89
+ 765 4706
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 4705 4721
imp 4722 89
imp 4723 89
imp 246 4724
imp 4725 89
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 2215 4732
all 4733
spec 1248 400 1915
spec 4734 5 4735
spec 4702 1 4736
mp 1690 4737 1915
mp 4485 4674 4738
mp 3954 4739 1915
mp 4431 4455 4740
intro 4741
mp 1699 4742 4231
intro 4743
mp 1694 4744 4239
intro 4745
mp 1702 4746 4247
intro 4747
mp 1690 4748 4255
intro 4749
mp 1705 4750 4263
intro 4751
mp 1659 4752 4271
intro 4753
mp 1708 4754 1915
mp 2655 1915 4755
intro 4756
gen 4757
mp 1710 1915 4758
intro 4759
dne 4760
mp 3304 1915 4761
intro 4762
gen 4763
mp 1713 3887 4764
intro 4765
dne 4766
mp 1117 1915 4767
intro 4768
imp 227 2778
imp 1656 4770
= 1695 17
imp 4772 89
all 4773
imp 4774 89
imp 108 3167
imp 4775 4776
all 4777
spec 125 112 1915
spec 4778 51 4779
spec 4771 1 4780
mp 505 4781 1915
imp 3297 227
imp 1690 227
all 4784
spec 837 127 1915
spec 4195 127 4200
mp 4193 4787 4202
mp 1652 4788 1915
mp 1639 4786 4789
spec 4785 5 4790
spec 4783 1 4791
mp 1461 4792 1915
mp 227 4782 4793
mp 1117 1915 4794
intro 4795
mp 3280 4769 4796
intro 4797
dne 4798
intro 4799
intro 4800
intro 4801
intro 4802
gen 4803
gen 4804
gen 4805
gen 4806
gen 4807
mp 1731 4426 4808
intro 4809
= 884 5
imp 4811 89
all 4812
imp 4813 89
imp 192 121
imp 4814 4815
spec 1515 5 1915
spec 4816 1 4817
imp 3970 1361
all 4819
all 4820
= 3906 3977
imp 4822 89
all 4823
imp 4824 89
+ 3982 266
= 17 4826
imp 4827 89
all 4828
imp 4829 89
imp 4830 89
imp 4825 4831
imp 4832 89
imp 4833 89
imp 4821 4834
imp 4835 89
imp 4836 89
imp 246 4837
imp 4838 89
imp 4839 89
all 4840
imp 4841 89
imp 4842 89
all 4843
imp 4844 89
imp 2159 4814
imp 4845 4846
imp 3585 4847
imp 4032 1676
all 4849
all 4850
imp 4851 4052
imp 4852 89
imp 4853 89
imp 246 4854
imp 4855 89
imp 4856 89
all 4857
imp 4858 89
imp 4859 89
all 4860
imp 4861 89
imp 3970 1676
all 4863
all 4864
imp 4865 4540
imp 4866 89
imp 4867 89
imp 246 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 1512
imp 4862 4877
imp 3589 4878
all 4879
imp 4094 2085
all 4881
all 4882
imp 4883 4114
imp 4884 89
imp 4885 89
imp 246 4886
imp 4887 89
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
all 4892
imp 4893 89
imp 4016 1512
imp 4894 4895
imp 4090 4896
all 4897
all 4898
imp 4066 1616
imp 4900 89
imp 4901 89
imp 246 4902
imp 4903 89
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 512 2201
all 4911
all 4912
imp 4913 549
imp 4914 89
imp 4915 89
imp 246 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 1512
imp 4910 4925
imp 132 4926
all 4927
all 4928
all 4929
spec 1634 127 1915
spec 4930 112 4931
spec 4899 17 4932
spec 4880 5 4933
spec 4848 1 4934
mp 132 4935 1915
mp 1627 4936 1915
mp 560 4937 1915
mp 1512 4818 4938
= 0 1
imp 4940 89
imp 227 4941
spec 189 0 1915
spec 4942 1 4943
imp 2159 227
mp 1639 4786 1915
spec 4785 17 4946
spec 4945 1 4947
mp 560 4948 1915
mp 227 4944 4949
subst 2435 1 0 1915 2514
mp 4940 4950 4951
intro 4952
mp 192 4939 4953
intro 4954
intro 4955
intro 4956
intro 4957
gen 4958
gen 4959
gen 4960
gen 4961
gen 4962
mp 1648 4810 4963
intro 4964
imp 2099 89
all 4966
imp 4967 89
spec 1501 266 1915
spec 4968 1 4969
* 127 1
= 4971 112
imp 4972 89
all 4973
imp 4974 89
* 266 1
= 4976 5
imp 4977 89
all 4978
imp 4979 89
imp 4865 4834
imp 4981 89
imp 4982 89
imp 246 4983
imp 4984 89
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
all 4989
imp 4990 89
* 400 112
s 4992
+ 4993 1
= 4994 3977
imp 4995 89
all 4996
imp 4997 89
+ 3982 4992
= 17 4999
imp 5000 89
all 5001
imp 5002 89
imp 5003 89
imp 4998 5004
imp 5005 89
imp 5006 89
imp 4865 5007
imp 5008 89
imp 5009 89
imp 246 5010
imp 5011 89
imp 5012 89
all 5013
imp 5014 89
imp 5015 89
all 5016
imp 5017 89
imp 4032 2085
all 5019
all 5020
* 314 127
s 5022
+ 5023 1
= 5024 4038
imp 5025 89
all 5026
imp 5027 89
+ 4043 5022
= 17 5029
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
imp 5028 5034
imp 5035 89
imp 5036 89
imp 5021 5037
imp 5038 89
imp 5039 89
imp 246 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 5021 4607
imp 5049 89
imp 5050 89
imp 246 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
* 127 5
= 5060 1
imp 5059 5061
imp 5048 5062
imp 4094 2201
all 5064
all 5065
imp 5066 4114
imp 5067 89
imp 5068 89
imp 246 5069
imp 5070 89
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
= 335 4100
imp 5078 89
all 5079
imp 5080 89
+ 4105 112
= 17 5082
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
imp 5081 5087
imp 5088 89
imp 5089 89
imp 5066 5090
imp 5091 89
imp 5092 89
imp 246 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 5101 104
imp 5077 5102
all 5103
imp 4128 1529
imp 5105 89
imp 5106 89
imp 246 5107
imp 5108 89
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
all 5113
imp 5114 89
imp 4139 104
imp 5115 5116
all 5117
all 5118
spec 1545 400 1915
spec 5119 127 5120
spec 5104 884 5121
spec 5063 17 5122
imp 1069 2085
all 5124
all 5125
* 334 5
s 5127
= 5024 5128
imp 5129 89
all 5130
imp 5131 89
* 1 5128
+ 5133 5022
= 17 5134
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
imp 5132 5139
imp 5140 89
imp 5141 89
imp 5126 5142
imp 5143 89
imp 5144 89
imp 246 5145
imp 5146 89
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
+ 1660 314
= 169 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 2085
all 5159
all 5160
* 314 112
s 5162
+ 5163 1
+ 513 266
s 5165
* 5166 5
s 5167
= 5164 5168
imp 5169 89
all 5170
imp 5171 89
* 1 5168
+ 5173 5162
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5172 5179
imp 5180 89
imp 5181 89
imp 5161 5182
imp 5183 89
imp 5184 89
imp 246 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 4016 5193
+ 2069 400
= 169 5195
imp 5196 89
all 5197
imp 5198 89
imp 5199 2201
all 5200
all 5201
* 405 112
s 5203
+ 5204 1
+ 1345 127
s 5206
* 5207 5
s 5208
= 5205 5209
imp 5210 89
all 5211
imp 5212 89
* 1 5209
+ 5214 5203
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5213 5220
imp 5221 89
imp 5222 89
imp 5202 5223
imp 5224 89
imp 5225 89
imp 246 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
imp 2215 5234
all 5235
= 3974 4038
imp 5237 89
all 5238
imp 5239 89
+ 4043 400
= 17 5241
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
imp 5240 5246
imp 5247 89
imp 5248 89
imp 4851 5249
imp 5250 89
imp 5251 89
imp 246 5252
imp 5253 89
imp 5254 89
all 5255
imp 5256 89
imp 5257 89
all 5258
imp 5259 89
imp 4883 5090
imp 5261 89
imp 5262 89
imp 246 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
+ 2185 400
= 169 5272
imp 5273 89
all 5274
imp 5275 89
imp 5276 2293
all 5277
all 5278
+ 1660 127
s 5280
* 5281 5
s 5282
= 1557 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 1555
= 17 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
imp 5296 89
imp 5279 5297
imp 5298 89
imp 5299 89
imp 246 5300
imp 5301 89
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
imp 2307 5308
all 5309
all 5310
imp 5271 5311
imp 1551 2373
all 5313
all 5314
imp 5315 1575
imp 5316 89
imp 5317 89
imp 246 5318
imp 5319 89
imp 5320 89
all 5321
imp 5322 89
imp 5323 89
all 5324
imp 5325 89
imp 2387 5326
all 5327
all 5328
imp 2215 5329
all 5330
spec 1592 400 1915
spec 5331 266 5332
spec 5312 112 5333
mp 5260 5334 1915
spec 5236 5 5335
spec 5194 1 5336
mp 1690 5337 1915
subst 5153 1037 127 1915 5338
mp 5018 5123 5339
mp 4991 5340 1915
= 884 884
= 4971 5060
imp 5343 89
spec 5344 1 1915
refl 884
law 5346
mp 5342 5345 5347
intro 5348
subst 4980 884 17 5341 5349
mp 4975 1915 5350
intro 5351
gen 5352
mp 3538 4970 5353
intro 5354
dne 5355
mp 888 1915 5356
intro 5357
gen 5358
mp 131 1915 5359
intro 5360
dne 5361
intro 5362
intro 5363
intro 5364
gen 5365
gen 5366
gen 5367
gen 5368
gen 5369
mp 1635 4965 5370
intro 5371
imp 754 529
all 5373
all 5374
imp 5375 774
imp 5376 89
imp 5377 89
imp 246 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
+ 405 750
= 169 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 529
all 5392
all 5393
+ 400 425
s 5395
* 5396 5
s 5397
= 1557 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 1555
= 17 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
imp 5411 89
imp 5394 5412
imp 5413 89
imp 5414 89
imp 246 5415
imp 5416 89
imp 5417 89
all 5418
imp 5419 89
imp 5420 89
all 5421
imp 5422 89
imp 5386 5423
all 5424
imp 1588 5425
all 5426
imp 250 421
all 5428
all 5429
imp 5430 348
imp 5431 89
imp 5432 89
imp 246 5433
imp 5434 89
imp 5435 89
all 5436
imp 5437 89
imp 5438 89
all 5439
imp 5440 89
+ 314 0
= 169 5442
imp 5443 89
all 5444
imp 5445 89
imp 5446 421
all 5447
all 5448
* 127 112
s 5450
+ 5451 1
* 2801 5
s 5453
= 5452 5454
imp 5455 89
all 5456
imp 5457 89
* 1 5454
+ 5459 5450
= 17 5460
imp 5461 89
all 5462
imp 5463 89
imp 5464 89
imp 5458 5465
imp 5466 89
imp 5467 89
imp 5449 5468
imp 5469 89
imp 5470 89
imp 246 5471
imp 5472 89
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
all 5477
imp 5478 89
imp 5441 5479
all 5480
ind 1588
+ 405 0
= 169 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 529
all 5488
all 5489
+ 400 0
s 5491
* 5492 5
s 5493
= 335 5494
imp 5495 89
all 5496
imp 5497 89
* 1 5494
+ 5499 112
= 17 5500
imp 5501 89
all 5502
imp 5503 89
imp 5504 89
imp 5498 5505
imp 5506 89
imp 5507 89
imp 5490 5508
imp 5509 89
imp 5510 89
imp 246 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
= 1 69
= 70 17
imp 250 529
all 5522
all 5523
imp 5524 348
imp 5525 89
imp 5526 89
imp 246 5527
imp 5528 89
imp 5529 89
all 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 723
spec 725 112 1915
spec 5536 1 5537
mp 5441 5538 1915
subst 2435 1 51 5539 2514
spec 53 5 1915
subst 5521 51 1 5540 5541
refl 59
law 5543
subst 5520 59 5 5542 5544
imp 1069 529
all 5546
all 5547
= 3906 5128
imp 5549 89
all 5550
imp 5551 89
+ 5133 266
= 17 5553
imp 5554 89
all 5555
imp 5556 89
imp 5557 89
imp 5552 5558
imp 5559 89
imp 5560 89
imp 5548 5561
imp 5562 89
imp 5563 89
imp 246 5564
imp 5565 89
imp 5566 89
all 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
+ 17 0
= 1 2527
add0 17
law 5575
refl 5573
law 5577
subst 5574 5573 17 5576 5578
subst 5572 17 5573 5579 1915
subst 5519 5 59 5545 5580
intro 5581
gen 5582
mp 5481 5482 5583
* 1 266
= 5 5585
imp 5586 89
imp 3297 5587
imp 5588 89
imp 5589 89
all 5590
imp 4493 1361
all 5592
all 5593
= 335 4502
imp 5595 89
all 5596
imp 5597 89
+ 4507 112
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 5594 5607
imp 5608 89
imp 5609 89
imp 246 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 3930 2148
imp 5619 89
imp 5620 89
imp 246 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
= 5 4451
imp 5630 89
imp 5629 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5618 5636
imp 4458 774
imp 5638 89
imp 5639 89
imp 246 5640
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
* 1 314
= 5 5649
imp 5650 89
imp 4016 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5648 5656
all 5657
spec 810 127 1915
spec 5658 5 5659
spec 5637 1 5660
mp 5386 5661 1915
+ 513 3975
= 169 5663
imp 5664 89
all 5665
imp 5666 89
imp 5667 1361
all 5668
all 5669
* 400 127
s 5671
+ 5672 1
+ 314 533
s 5674
* 5675 5
s 5676
= 5673 5677
imp 5678 89
all 5679
imp 5680 89
* 1 5677
+ 5682 5671
= 17 5683
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 5681 5688
imp 5689 89
imp 5690 89
imp 5670 5691
imp 5692 89
imp 5693 89
imp 246 5694
imp 5695 89
imp 5696 89
all 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
+ 1345 4036
= 169 5703
imp 5704 89
all 5705
imp 5706 89
imp 5707 1676
all 5708
all 5709
s 5387
* 5711 5
s 5712
= 335 5713
imp 5714 89
all 5715
imp 5716 89
* 1 5713
+ 5718 112
= 17 5719
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
imp 5717 5724
imp 5725 89
imp 5726 89
imp 5710 5727
imp 5728 89
imp 5729 89
imp 246 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
all 5736
imp 5737 89
* 884 266
* 5060 400
= 5740 1
* 112 5585
* 127 693
= 5743 4971
subst 1859 5 5585 1915 3804
refl 5742
law 5746
subst 5744 5585 5 5745 5747
* 1 1219
= 1 5743
= 5743 1
* 800 266
* 457 1
* 5 4971
= 5753 5754
spec 86 1 1915
spec 85 112 5756
spec 5755 266 5757
= 5740 4451
* 1 127
= 4971 5760
spec 66 112 1915
spec 5761 1 5762
refl 5739
law 5764
subst 5759 884 800 5763 5765
= 1 5740
* 5060 1
* 127 59
= 5768 5769
* 266 5
* 5771 1
* 266 59
= 5772 5773
all 5774
spec 86 112 1915
spec 5775 1 5776
spec 5770 266 5777
subst 5767 5739 5742 5778 5765
subst 5751 5739 5752 5766 5779
subst 5751 5752 5749 5758 5780
subst 5750 5742 5749 5781 5747
subst 5741 5752 5749 5758 5766
subst 5741 5749 5742 5782 5783
subst 5741 5742 148 5748 5784
imp 1069 1676
all 5786
all 5787
* 5022 513
s 5789
+ 5790 1
= 5791 5128
imp 5792 89
all 5793
imp 5794 89
+ 5133 5789
= 17 5796
imp 5797 89
all 5798
imp 5799 89
imp 5800 89
imp 5795 5801
imp 5802 89
imp 5803 89
imp 5788 5804
imp 5805 89
imp 5806 89
imp 246 5807
imp 5808 89
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
all 5813
imp 5814 89
s 133
+ 127 168
+ 266 112
s 5818
= 5819 1
+ 17 127
+ 51 5821
+ 266 334
= 1 5823
= 5823 1
+ 51 17
+ 127 5826
+ 266 2517
= 5828 1
+ 51 133
+ 51 5818
= 5831 223
spec 2796 17 2797
refl 5830
law 5834
subst 5832 133 5821 5833 5835
+ 266 223
+ 51 1380
= 5837 5838
+ 400 8
+ 5 1695
= 5840 5841
all 5842
spec 34 127 1915
spec 5843 51 5844
spec 5839 17 5845
subst 5829 5830 5822 5836 5846
= 5823 1380
= 334 1
+ 1 112
= 113 5850
spec 15 17 1915
spec 5851 51 5852
= 1 1865
= 1865 1
s 5573
= 2528 193
refl 5856
law 5858
subst 5857 5573 17 5576 5859
addS 17 0
law 5861
subst 5855 5856 168 5860 5862
subst 5854 2689 168 5863 2760
subst 5849 2689 5826 5853 5864
refl 5817
law 5866
subst 5848 168 5826 5865 5867
subst 5825 5827 5822 5847 5868
subst 5824 5817 5822 5869 5867
+ 5821 51
+ 112 266
+ 5872 51
= 5873 1
+ 17 2792
+ 112 223
+ 51 113
= 5876 5877
+ 127 8
+ 5 128
= 5879 5880
all 5881
spec 34 17 1915
spec 5882 51 5883
spec 5878 127 5884
+ 17 2003
+ 112 1876
= 5887 113
refl 5886
law 5889
subst 5888 2003 2792 2798 5890
+ 5872 1
+ 112 1380
= 5892 5893
+ 127 5
+ 5895 1
= 5896 5879
all 5897
spec 23 17 1915
spec 5898 127 5899
spec 5894 51 5900
subst 5874 5886 5875 5891 5901
subst 5874 5875 5822 5885 5902
s 5821
= 1 5873
+ 5821 0
s 5906
+ 5872 0
s 5908
= 5909 193
add0 5821
law 5911
refl 5907
law 5913
subst 5910 5906 5821 5912 5914
addS 5821 0
law 5916
subst 5874 5907 5904 5915 5917
refl 5871
law 5919
subst 5905 5871 5904 5918 5920
= 5819 193
refl 5816
law 5923
subst 5922 133 5821 5833 5924
subst 5820 5904 5871 5921 5925
subst 5820 5871 5822 5903 5926
subst 5820 5822 5817 5870 5927
+ 513 314
= 169 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 1361
all 5934
all 5935
+ 314 266
s 5937
* 5938 5
s 5939
= 4994 5940
imp 5941 89
all 5942
imp 5943 89
* 1 5940
+ 5945 4992
= 17 5946
imp 5947 89
all 5948
imp 5949 89
imp 5950 89
imp 5944 5951
imp 5952 89
imp 5953 89
imp 5936 5954
imp 5955 89
imp 5956 89
imp 246 5957
imp 5958 89
imp 5959 89
all 5960
imp 5961 89
imp 5962 89
all 5963
imp 5964 89
+ 1345 405
= 169 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 1676
all 5971
all 5972
s 1547
* 5974 5
s 5975
= 335 5976
imp 5977 89
all 5978
imp 5979 89
* 1 5976
+ 5981 112
= 17 5982
imp 5983 89
all 5984
imp 5985 89
imp 5986 89
imp 5980 5987
imp 5988 89
imp 5989 89
imp 5973 5990
imp 5991 89
imp 5992 89
imp 246 5993
imp 5994 89
imp 5995 89
all 5996
imp 5997 89
imp 5998 89
all 5999
imp 6000 89
s 5966
= 169 6002
imp 6003 89
all 6004
imp 6005 89
imp 6006 1676
all 6007
all 6008
s 5974
* 6010 5
s 6011
= 4461 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 4459
= 17 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
imp 6025 89
imp 6009 6026
imp 6027 89
imp 6028 89
imp 246 6029
imp 6030 89
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
all 6035
imp 6036 89
imp 6001 6037
imp 754 2085
all 6039
all 6040
= 4677 760
imp 6042 89
all 6043
imp 6044 89
+ 765 4675
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 89
imp 6041 6054
imp 6055 89
imp 6056 89
imp 246 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 2099 6065
all 6066
spec 1248 266 1915
spec 6067 133 6068
spec 6038 884 6069
= 5164 5976
imp 6071 89
all 6072
imp 6073 89
+ 5981 5162
= 17 6075
imp 6076 89
all 6077
imp 6078 89
imp 6079 89
imp 6074 6080
imp 6081 89
imp 6082 89
imp 5973 6083
imp 6084 89
imp 6085 89
imp 246 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 5629 6094
spec 6095 1 1915
mp 3297 6096 1915
mp 5965 6070 6097
subst 5815 5816 5817 5928 6098
subst 5738 5739 148 5785 6099
intro 6100
mp 5586 1915 1915
intro 6102
intro 6103
mp 5588 1915 6104
intro 6105
dne 6106
mp 5586 6101 6107
intro 6108
mp 3297 1915 1915
intro 6110
intro 6111
mp 5588 1915 6112
intro 6113
dne 6114
mp 3297 6109 6115
intro 6116
mp 5589 6117 1915
mp 5702 1915 6118
intro 6119
gen 6120
mp 5591 5662 6121
intro 6122
dne 6123
intro 6124
gen 6125
intro 6126
gen 6127
mp 5427 5584 6128
intro 6129
gen 6130
gen 6131
gen 6132
mp 1593 5372 6133
intro 6134
imp 4493 421
all 6136
all 6137
= 565 4502
imp 6139 89
all 6140
imp 6141 89
+ 4507 127
= 17 6143
imp 6144 89
all 6145
imp 6146 89
imp 6147 89
imp 6142 6148
imp 6149 89
imp 6150 89
imp 6138 6151
imp 6152 89
imp 6153 89
imp 246 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 6138 5607
imp 6163 89
imp 6164 89
imp 246 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6170 89
all 6171
imp 6172 89
imp 6173 104
imp 6162 6174
all 6175
all 6176
imp 1544 6177
all 6178
= 565 233
imp 6180 89
all 6181
imp 6182 89
+ 238 127
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 333 6192
imp 6193 89
imp 6194 89
imp 246 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
imp 359 104
imp 6203 6204
all 6205
all 6206
ind 1544
imp 5441 723
spec 725 17 1915
spec 6209 1 6210
mp 359 6211 1915
subst 2435 1 51 6212 2514
spec 6209 5 6210
mp 6203 6214 1915
subst 1987 51 1 6213 6215
intro 6216
intro 6217
gen 6218
gen 6219
mp 6207 6208 6220
imp 1600 2148
imp 6222 89
imp 6223 89
imp 246 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
all 6230
imp 6231 89
= 17 5760
imp 6233 89
imp 6232 6234
imp 6235 89
imp 6236 89
all 6237
imp 4563 529
all 6239
all 6240
= 335 4569
imp 6242 89
all 6243
imp 6244 89
+ 4574 112
= 17 6246
imp 6247 89
all 6248
imp 6249 89
imp 6250 89
imp 6245 6251
imp 6252 89
imp 6253 89
imp 6241 6254
imp 6255 89
imp 6256 89
imp 246 6257
imp 6258 89
imp 6259 89
all 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 4821 4540
imp 6266 89
imp 6267 89
imp 246 6268
imp 6269 89
imp 6270 89
all 6271
imp 6272 89
imp 6273 89
all 6274
imp 6275 89
imp 6276 5587
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6265 6281
imp 754 1361
all 6283
all 6284
imp 6285 774
imp 6286 89
imp 6287 89
imp 246 6288
imp 6289 89
imp 6290 89
all 6291
imp 6292 89
imp 6293 89
all 6294
imp 6295 89
imp 2836 5631
imp 6297 89
imp 6298 89
all 6299
imp 6300 89
imp 6296 6301
all 6302
spec 810 112 1915
spec 6303 17 6304
spec 6282 5 6305
mp 6162 6306 1915
= 17 5585
imp 6308 89
imp 6276 6309
imp 6310 89
imp 6311 89
all 6312
imp 6241 4583
imp 6314 89
imp 6315 89
imp 246 6316
imp 6317 89
imp 6318 89
all 6319
imp 6320 89
imp 6321 89
all 6322
imp 6323 89
imp 4631 1361
all 6325
all 6326
= 335 4637
imp 6328 89
all 6329
imp 6330 89
+ 4642 112
= 17 6332
imp 6333 89
all 6334
imp 6335 89
imp 6336 89
imp 6331 6337
imp 6338 89
imp 6339 89
imp 6327 6340
imp 6341 89
imp 6342 89
imp 246 6343
imp 6344 89
imp 6345 89
all 6346
imp 6347 89
imp 6348 89
all 6349
imp 6350 89
imp 4851 4607
imp 6352 89
imp 6353 89
imp 246 6354
imp 6355 89
imp 6356 89
all 6357
imp 6358 89
imp 6359 89
all 6360
imp 6361 89
imp 6362 5631
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6351 6367
spec 5658 112 5659
spec 6368 5 6369
mp 6324 6370 1915
= 112 17
* 17 400
= 6373 1
mp 6308 1915 1915
intro 6375
intro 6376
mp 6310 1915 6377
intro 6378
dne 6379
subst 4314 17 5585 6380 4324
= 6373 4451
= 565 3977
imp 6383 89
all 6384
imp 6385 89
+ 3982 127
= 17 6387
imp 6388 89
all 6389
imp 6390 89
imp 6391 89
imp 6386 6392
imp 6393 89
imp 6394 89
imp 4821 6395
imp 6396 89
imp 6397 89
imp 246 6398
imp 6399 89
imp 6400 89
all 6401
imp 6402 89
imp 6403 89
all 6404
imp 6405 89
= 3906 4038
imp 6407 89
all 6408
imp 6409 89
+ 4043 266
= 17 6411
imp 6412 89
all 6413
imp 6414 89
imp 6415 89
imp 6410 6416
imp 6417 89
imp 6418 89
imp 4851 6419
imp 6420 89
imp 6421 89
imp 246 6422
imp 6423 89
imp 6424 89
all 6425
imp 6426 89
imp 6427 89
all 6428
imp 6429 89
imp 6362 1987
imp 6430 6431
imp 5271 104
imp 4894 6433
all 6434
spec 6435 5 1915
spec 6432 1 6436
= 112 267
imp 6438 89
imp 6406 6439
mp 6406 1915 1915
intro 6441
intro 6442
mp 6440 1915 6443
intro 6444
dne 6445
mp 6406 6437 6446
mp 6276 1915 1915
intro 6448
intro 6449
mp 6310 1915 6450
intro 6451
dne 6452
mp 6276 6447 6453
refl 267
law 6455
subst 6382 5 1 6454 6456
subst 6374 5585 17 6381 6457
mp 6438 1915 1915
intro 6459
intro 6460
mp 6440 1915 6461
intro 6462
dne 6463
subst 3025 267 17 6458 6464
mp 6372 1915 6465
intro 6466
gen 6467
mp 6313 6371 6468
intro 6469
dne 6470
mp 37 1915 6471
intro 6472
gen 6473
mp 6238 6307 6474
intro 6475
dne 6476
intro 6477
intro 6478
gen 6479
gen 6480
intro 6481
gen 6482
mp 6179 6221 6483
gen 6484
mp 1546 6135 6485
intro 6486
+ 148 1
= 6488 17
imp 6489 89
all 6490
imp 6491 89
= 113 148
imp 6493 89
all 6494
imp 6495 89
= 128 146
imp 6497 89
all 6498
imp 6499 89
= 147 5
imp 6501 89
all 6502
imp 6503 89
imp 6504 1117
imp 6500 6505
imp 108 2778
imp 3304 6507
all 6508
spec 125 17 1915
spec 6509 70 6510
spec 6506 5 6511
= 128 5060
imp 6513 89
all 6514
imp 6515 89
imp 227 6516
spec 905 17 1915
spec 6517 1 6518
imp 4941 227
imp 97 6520
spec 210 0 1915
spec 6521 1 6522
mp 97 6523 3806
refl 0
law 6525
subst 191 0 1 1915 6526
mp 191 1915 6527
intro 6528
mp 4941 6524 6529
mp 227 6519 6530
mp 6496 6512 6531
= 148 1
imp 6533 6504
spec 110 70 1915
spec 6534 5 6535
mp 1509 6536 1915
mp 6492 6532 6537
intro 6538
* 17 0
mul0 17
law 6541
= 148 884
refl 70
law 6544
subst 6543 1 0 1915 6545
subst 6533 6540 0 6542 6546
= 1 148
subst 6548 70 5 1915 6545
subst 1987 70 0 6547 6549
mp 398 1915 6550
intro 6551
mp 192 6539 6552
mp 117 1915 6553
intro 6554
gen 6555
mp 1511 1915 6556
intro 6557
dne 6558
intro 6559
intro 6560
gen 6561
gen 6562
mp 1516 6487 6563
intro 6564
mp 1486 1915 1915
intro 6566
intro 6567
mp 1488 4382 6568
intro 6569
dne 6570
mp 388 6571 1915
mp 313 6572 1915
intro 6573
intro 6574
intro 6575
gen 6576
gen 6577
gen 6578
mp 1508 6565 6579
intro 6580
imp 785 89
all 6582
imp 6583 89
imp 1500 6584
all 6585
imp 722 89
all 6587
imp 6588 89
ind 1500
spec 6587 51 1915
spec 301 1 1915
mp 301 6591 6592
intro 6593
mp 6589 6590 6594
imp 6173 89
all 6596
imp 6597 89
* 1 17
spec 6596 6599 1915
* 112 400
s 6601
+ 6602 1
= 6603 4502
imp 6604 89
all 6605
imp 6606 89
+ 4507 6601
= 17 6608
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 6607 6613
imp 6614 89
imp 6615 89
imp 6138 6616
imp 6617 89
imp 6618 89
imp 246 6619
imp 6620 89
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
all 6625
imp 6626 89
imp 799 6627
* 112 314
s 6629
+ 6630 1
= 6631 760
imp 6632 89
all 6633
imp 6634 89
+ 765 6629
= 17 6636
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
imp 6635 6641
imp 6642 89
imp 6643 89
imp 5375 6644
imp 6645 89
imp 6646 89
imp 246 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
imp 6652 89
all 6653
imp 6654 89
imp 1461 6655
all 6656
spec 1248 17 1915
spec 6657 5 6658
spec 6628 1 6659
mp 833 6660 1915
mp 1245 6600 6661
intro 6662
mp 6598 1915 6663
intro 6664
gen 6665
mp 1499 1915 6666
intro 6667
dne 6668
intro 6669
gen 6670
mp 6586 6595 6671
gen 6672
mp 1502 6581 6673
intro 6674
imp 306 89
imp 1296 89
spec 228 1 1915
spec 4195 1 4200
mp 4193 6679 4202
mp 1253 6680 1915
mp 227 6678 6681
imp 1852 89
all 6683
imp 6684 89
= 335 267
imp 6686 89
all 6687
imp 6688 89
imp 6689 89
imp 456 6690
imp 6691 89
imp 6692 89
imp 1461 6693
imp 6694 89
imp 6695 89
all 6696
imp 6697 89
imp 392 6698
imp 497 6699
imp 6700 89
imp 399 6701
imp 6702 89
imp 6703 89
imp 1836 6704
imp 6705 89
imp 6706 89
all 6707
= 335 693
imp 6709 89
all 6710
imp 6711 89
imp 6712 89
imp 456 6713
imp 6714 89
imp 6715 89
imp 1375 6716
imp 6717 89
imp 6718 89
all 6719
imp 6720 89
imp 392 6721
imp 1652 6722
imp 6723 89
imp 399 6724
imp 6725 89
imp 6726 89
imp 1784 6727
imp 6728 89
imp 6729 89
all 6730
imp 6731 89
spec 1336 17 1915
spec 6732 1 6733
imp 3480 89
all 6735
imp 6736 89
imp 507 191
= 565 693
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 564 6743
imp 6744 89
imp 6745 89
imp 1375 6746
imp 6747 89
imp 6748 89
all 6749
imp 6750 89
imp 501 6751
imp 1652 6752
imp 6753 89
imp 6738 6754
imp 6755 89
imp 6756 89
imp 1784 6757
imp 6758 89
imp 6759 6751
imp 501 6760
imp 1652 6761
= 335 315
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 456 6767
imp 6768 89
imp 6769 89
imp 1690 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
imp 392 6775
imp 2054 6776
imp 6777 89
imp 399 6778
imp 6779 89
imp 6780 89
imp 2588 6781
imp 6782 89
imp 6783 6775
imp 392 6784
imp 2054 6785
all 6786
spec 483 112 1915
spec 6787 5 6788
spec 6762 1 6789
mp 497 6790 1915
= 231 168
imp 6792 89
all 6793
imp 6794 89
= 231 6
imp 6796 89
all 6797
imp 6798 89
imp 6799 227
spec 898 51 1915
spec 6800 5 6801
subst 1253 17 6 1915 1915
mp 6795 6802 6803
mp 392 6791 6804
mp 6706 6805 1915
imp 3765 89
all 6807
imp 6808 89
imp 1656 1254
imp 1344 1706
imp 6811 89
imp 6812 89
all 6813
imp 6814 89
imp 6815 89
all 6816
imp 6817 89
imp 497 6818
imp 1652 6819
imp 6820 89
imp 1342 6821
imp 6822 89
imp 6823 89
imp 6810 6824
imp 6825 89
spec 6807 6 1915
= 168 0
imp 2058 6828
imp 1656 6828
= 6 425
imp 6831 2452
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
imp 1652 6839
imp 2054 6840
imp 6841 89
imp 6830 6842
imp 6843 89
imp 6844 89
imp 6829 6845
imp 6846 89
imp 1384 6847
imp 1379 6848
imp 3297 6849
imp 1652 6850
imp 2054 6851
imp 2172 1254
imp 2058 1254
imp 1344 2488
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 2054 6862
imp 2167 6863
imp 6864 89
imp 6854 6865
imp 6866 89
imp 6867 89
imp 6853 6868
imp 6869 89
imp 1699 6870
imp 1694 6871
imp 1690 6872
imp 2054 6873
imp 2167 6874
all 6875
= 113 406
imp 6877 89
all 6878
imp 6879 89
imp 2266 1254
imp 1344 2729
imp 6882 89
imp 6883 89
all 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
imp 388 6889
imp 2261 6890
imp 6891 89
imp 1343 6892
imp 6893 89
imp 6894 89
imp 6881 6895
imp 6896 89
imp 6880 6897
imp 1000 6898
imp 2099 6899
imp 388 6900
imp 2261 6901
all 6902
all 6903
spec 1415 127 1915
spec 6904 112 6905
spec 6876 5 6906
spec 6852 1 6907
mp 1652 6908 1915
mp 497 6909 1915
mp 1461 6910 1915
refl 112
law 6912
subst 2469 112 168 1915 6913
spec 175 1 1915
spec 174 17 6915
mp 456 6916 1915
subst 186 168 112 6914 6917
mp 1465 6911 6918
= 8 6373
imp 6920 89
all 6921
imp 6922 89
subst 6923 168 112 6914 1915
mp 1469 6919 6924
mp 6826 6827 6925
intro 6926
intro 6927
mp 6689 1915 1915
intro 6929
intro 6930
mp 6691 1915 6931
intro 6932
dne 6933
mp 6689 6928 6934
intro 6935
mp 456 1915 1915
intro 6937
intro 6938
mp 6691 1915 6939
intro 6940
dne 6941
mp 456 6936 6942
intro 6943
mp 6692 1915 1915
intro 6945
intro 6946
mp 6694 1915 6947
intro 6948
dne 6949
mp 6692 6944 6950
intro 6951
mp 1461 1915 1915
intro 6953
intro 6954
mp 6694 1915 6955
intro 6956
dne 6957
mp 1461 6952 6958
intro 6959
mp 6695 6960 1915
mp 6809 1915 6961
intro 6962
gen 6963
mp 6697 6806 6964
intro 6965
dne 6966
mp 6737 1915 6967
intro 6968
gen 6969
mp 6708 6734 6970
intro 6971
dne 6972
mp 6685 1915 6973
intro 6974
gen 6975
mp 196 6682 6976
intro 6977
dne 6978
intro 6979
spec 221 1 1915
spec 220 51 6981
mp 6677 6982 1915
mp 1253 6980 6983
intro 6984
imp 914 1000
spec 221 5 1915
spec 6986 51 6987
mp 6676 6988 1915
mp 313 6985 6989
mp 1495 1915 6990
intro 6991
spec 1493 0 1915
imp 396 307
= 113 267
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 1000 6999
imp 7000 89
imp 7001 89
imp 1461 7002
imp 7003 89
imp 7004 89
imp 1254 7005
imp 7006 89
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
all 7011
imp 7012 89
imp 1253 7013
imp 388 7014
imp 7015 89
imp 1297 7016
imp 7017 89
imp 7018 89
imp 6994 7019
imp 7020 89
imp 1296 7021
spec 1441 5 1915
spec 7022 1 7023
mp 1296 7024 1915
mp 1439 6993 7025
intro 7026
mp 1495 1915 7027
intro 7028
mp 6677 6992 7029
intro 7030
dne 7031
mp 1495 1915 7032
intro 7033
imp 396 7021
spec 1444 5 1915
spec 7035 1 7036
mp 306 7037 1915
mp 1439 6993 7038
intro 7039
mp 1495 1915 7040
intro 7041
mp 6676 7034 7042
intro 7043
dne 7044
gen 7045
gen 7046
mp 1497 6675 7047
intro 7048
intro 6526
mp 308 1915 7050
mp 1297 1915 7050
= 231 51
imp 7053 89
all 7054
imp 7055 89
spec 181 51 1915
imp 121 1253
imp 388 7058
imp 108 1253
imp 313 7060
all 7061
spec 125 230 1915
spec 7062 5 7063
spec 7059 51 7064
mp 313 7065 1915
mp 306 7066 1915
mp 7056 7057 7067
intro 7068
dne 7069
intro 7070
intro 7071
mp 1433 7052 7072
intro 7073
mp 1436 7051 7074
intro 7075
intro 7076
gen 7077
gen 7078
mp 1445 7049 7079
intro 7080
spec 7062 1 7063
spec 7061 51 7082
mp 1253 7083 1915
mp 1296 7084 1915
mp 7056 7057 7085
intro 7086
dne 7087
intro 7088
intro 7089
mp 1433 7052 7090
intro 7091
mp 1436 7051 7092
intro 7093
intro 7094
gen 7095
gen 7096
mp 1442 7081 7097
intro 7098
imp 2778 1253
imp 1652 7100
spec 7062 112 7063
spec 7101 51 7102
mp 497 7103 1915
mp 505 7104 1915
mp 7056 7057 7105
intro 7106
dne 7107
intro 7108
mp 1342 1915 7109
imp 1117 1253
imp 497 7111
spec 7062 17 7063
spec 7112 51 7113
mp 388 7114 1915
mp 396 7115 1915
mp 7056 7057 7116
intro 7117
dne 7118
intro 7119
mp 1343 1915 7120
= 168 168
imp 560 1473
imp 7123 89
imp 7124 89
imp 7122 7125
imp 7126 89
imp 7127 89
all 7128
imp 7129 89
spec 1397 5 1915
= 6 6
imp 7132 1423
imp 7133 89
spec 7128 1 1915
mp 7132 1915 4215
mp 452 1915 1915
mp 1000 1915 1915
mp 1341 7138 1915
intro 7139
mp 1419 7137 7140
intro 7141
mp 1422 7136 7142
intro 7143
mp 7134 7135 7144
intro 7145
mp 7130 7131 7146
intro 7147
intro 7148
intro 7149
mp 1401 7121 7150
intro 7151
mp 1404 7110 7152
intro 7153
intro 7154
intro 7155
intro 7156
intro 7157
intro 7158
gen 7159
gen 7160
gen 7161
gen 7162
mp 1416 7099 7163
intro 7164
spec 198 1 1915
mp 192 7166 1915
imp 1461 573
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 501 7172
imp 497 7173
imp 7174 89
imp 6738 7175
imp 7176 89
imp 7177 89
imp 1836 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
subst 1859 5 193 1915 3804
= 1265 693
imp 7185 89
all 7186
imp 7187 89
imp 7188 89
imp 1263 7189
imp 7190 89
imp 7191 89
imp 1375 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 1259 7197
imp 1652 7198
imp 7199 89
imp 1255 7200
imp 7201 89
imp 7202 89
imp 1784 7203
imp 7204 89
imp 7205 89
all 7206
imp 7207 89
spec 1291 17 1915
imp 396 89
spec 4399 51 4400
mp 7210 7211 1915
mp 388 7209 7212
spec 7208 1 7213
subst 6732 193 5 7184 7214
mp 7183 1915 7215
intro 7216
gen 7217
mp 196 7167 7218
intro 7219
dne 7220
mp 1335 1915 7221
intro 7222
spec 1333 0 1915
imp 5441 865
imp 7225 89
imp 7226 89
all 7227
imp 7228 89
imp 227 7229
imp 388 7230
imp 7231 89
imp 309 7232
imp 7233 89
imp 7234 89
imp 6994 7235
imp 7236 89
spec 1328 5 1915
subst 7237 0 1 4951 7238
mp 381 7224 7239
intro 7240
mp 1335 1915 7241
intro 7242
mp 192 7223 7243
intro 7244
dne 7245
mp 1335 1915 7246
intro 7247
imp 396 7237
spec 1331 5 1915
spec 7249 1 7250
mp 306 7251 1915
mp 381 7224 7252
intro 7253
mp 1335 1915 7254
intro 7255
mp 6676 7248 7256
intro 7257
dne 7258
gen 7259
gen 7260
mp 1337 7165 7261
intro 7262
mp 309 1915 7050
mp 375 7264 7072
intro 7265
mp 378 7051 7266
intro 7267
intro 7268
gen 7269
gen 7270
mp 1332 7263 7271
intro 7272
mp 1298 1915 7050
spec 181 0 1915
= 2 0
imp 7276 89
all 7277
imp 7278 89
imp 97 227
imp 1302 7280
spec 4198 0 4199
spec 7281 0 7282
mp 1302 7283 1915
spec 92 0 1915
mp 7279 7284 7285
mp 1302 7275 7286
intro 7287
dne 7288
intro 7289
intro 7290
mp 1322 7274 7291
intro 7292
mp 1325 7052 7293
intro 7294
gen 7295
mp 1329 7273 7296
intro 7297
s 6
= 7299 0
imp 7300 191
= 223 270
imp 7302 89
all 7303
imp 7304 89
= 8 1264
imp 7306 89
all 7307
imp 7308 89
s 1264
+ 7310 1
= 7311 457
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
imp 7309 7316
imp 7317 89
imp 7318 89
imp 452 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7305 7324
imp 388 7325
imp 7326 89
imp 7301 7327
imp 7328 89
imp 7329 89
imp 397 7330
imp 7331 89
imp 7332 89
all 7333
imp 7334 89
imp 1289 7335
all 7336
= 51 0
imp 7338 191
= 223 51
imp 7340 89
all 7341
imp 7342 89
= 231 360
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 1296 7348
imp 7349 89
imp 7350 89
imp 833 7351
imp 7352 89
imp 7353 89
all 7354
imp 7355 89
imp 7343 7356
imp 313 7357
imp 7358 89
imp 7339 7359
imp 7360 89
imp 7361 89
imp 1446 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
ind 1289
imp 7338 307
= 231 1307
imp 7370 89
all 7371
imp 7372 89
imp 7373 89
imp 1296 7374
imp 7375 89
imp 7376 89
imp 722 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7343 7382
imp 1253 7383
imp 7384 89
imp 7369 7385
imp 7386 89
imp 7387 89
imp 1297 7388
imp 7389 89
spec 7365 0 1915
spec 383 1 1915
spec 382 51 7392
mp 1253 7393 1915
mp 7390 7391 7394
intro 7395
mp 7367 7368 7396
= 270 0
imp 7398 191
= 223 1264
imp 7400 89
all 7401
imp 7402 89
= 8 758
imp 7404 89
all 7405
imp 7406 89
s 758
+ 7408 1
= 7409 267
imp 7410 89
all 7411
imp 7412 89
imp 7413 89
imp 7407 7414
imp 7415 89
imp 7416 89
imp 1461 7417
imp 7418 89
imp 7419 89
all 7420
imp 7421 89
imp 7403 7422
imp 497 7423
imp 7424 89
imp 7399 7425
imp 7426 89
imp 7427 89
imp 1836 7428
imp 7429 89
imp 7430 89
all 7431
imp 7432 89
= 223 334
imp 7434 89
all 7435
imp 7436 89
imp 6828 191
= 8 425
imp 7439 89
all 7440
imp 7441 89
+ 758 1
= 7443 267
imp 7444 89
all 7445
imp 7446 89
imp 7447 89
imp 7442 7448
imp 7449 89
imp 7450 89
imp 1461 7451
imp 7452 89
imp 7453 89
all 7454
imp 7455 89
imp 7437 7456
imp 497 7457
imp 7458 89
imp 7438 7459
imp 7460 89
imp 7461 89
imp 1836 7462
imp 7463 89
imp 7464 7456
imp 7437 7465
imp 497 7466
imp 6729 6721
imp 392 7468
imp 1652 7469
all 7470
spec 483 17 1915
spec 7471 6 7472
spec 7467 1 7473
mp 388 7474 1915
spec 488 5 1915
mp 1259 7475 7476
mp 1286 7477 1915
= 1264 0
imp 7479 191
= 223 758
imp 7481 89
all 7482
imp 7483 89
= 8 4500
imp 7485 89
all 7486
imp 7487 89
s 4500
+ 7489 1
= 7490 693
imp 7491 89
all 7492
imp 7493 89
imp 7494 89
imp 7488 7495
imp 7496 89
imp 7497 89
imp 1375 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7484 7503
imp 1652 7504
imp 7505 89
imp 7480 7506
imp 7507 89
imp 7508 89
imp 1784 7509
imp 7510 89
imp 7511 89
all 7512
imp 7513 89
imp 7398 1254
imp 4493 529
all 7516
all 7517
imp 7518 5607
imp 7519 89
imp 7520 89
imp 246 7521
imp 7522 89
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
all 7527
imp 7528 89
imp 7529 7417
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7403 7534
imp 497 7535
imp 7536 89
imp 7515 7537
imp 7538 89
imp 7539 89
imp 1342 7540
imp 7541 89
spec 7512 6 1915
imp 191 6828
imp 4563 1361
all 7545
all 7546
imp 7547 6254
imp 7548 89
imp 7549 89
imp 246 7550
imp 7551 89
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
all 7556
imp 7557 89
= 169 693
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 204 7563
imp 7564 89
imp 7565 89
imp 7558 7566
imp 7567 89
imp 7568 89
all 7569
imp 7570 89
imp 227 7571
imp 1652 7572
imp 7573 89
imp 7544 7574
imp 7575 89
imp 7576 89
imp 6830 7577
imp 7578 89
+ 457 1
= 7580 1264
imp 7581 89
all 7582
imp 7583 89
* 17 266
+ 7585 1
= 7586 5
imp 7587 89
all 7588
imp 7589 89
= 8 7585
imp 7591 89
all 7592
imp 7593 89
= 457 1
imp 7594 7595
imp 7590 7596
spec 214 800 1915
spec 7597 270 7598
= 7409 5
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7604 7407
spec 492 270 1915
spec 7605 800 7606
mp 7316 7607 1915
mp 7584 7599 7608
mp 1269 7609 1915
imp 754 421
all 7611
all 7612
= 6603 760
imp 7614 89
all 7615
imp 7616 89
+ 765 6601
= 17 7618
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7617 7623
imp 7624 89
imp 7625 89
imp 7613 7626
imp 7627 89
imp 7628 89
imp 246 7629
imp 7630 89
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
all 7635
imp 7636 89
imp 7529 7579
imp 1652 7638
= 169 315
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 204 7644
imp 7645 89
imp 7646 89
imp 2836 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
imp 227 7652
imp 2054 7653
imp 7654 89
imp 857 7655
imp 7656 89
imp 7657 89
imp 2473 7658
imp 7659 89
imp 1375 7660
imp 2054 7661
all 7662
spec 882 112 1915
spec 7663 6 7664
spec 7639 800 7665
mp 497 7666 1915
= 6631 4502
imp 7668 89
all 7669
imp 7670 89
+ 4507 6629
= 17 7672
imp 7673 89
all 7674
imp 7675 89
imp 7676 89
imp 7671 7677
imp 7678 89
imp 7679 89
imp 7518 7680
imp 7681 89
imp 7682 89
imp 246 7683
imp 7684 89
imp 7685 89
all 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 560 7691
* 112 405
s 7693
+ 7694 1
= 7695 760
imp 7696 89
all 7697
imp 7698 89
+ 765 7693
= 17 7700
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 7699 7705
imp 7706 89
imp 7707 89
imp 6285 7708
imp 7709 89
imp 7710 89
imp 246 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 1375 7719
all 7720
spec 1248 112 1915
spec 7721 5 7722
spec 7692 1 7723
mp 452 7724 1915
mp 7637 7667 7725
subst 7579 800 270 7610 7726
mp 7542 7543 7727
intro 7728
mp 7514 1915 7729
intro 7730
imp 7398 398
imp 560 7417
imp 7733 89
imp 7734 89
all 7735
imp 7736 89
imp 7403 7737
imp 497 7738
imp 7739 89
imp 7732 7740
imp 7741 89
imp 7742 89
imp 506 7743
imp 7744 89
spec 7512 5 1915
imp 7479 507
imp 2159 7498
imp 7748 89
imp 7749 89
all 7750
imp 7751 89
imp 7484 7752
imp 1652 7753
imp 7754 89
imp 7747 7755
imp 7756 89
imp 7757 89
imp 1657 7758
imp 7759 89
imp 7413 7760
imp 7407 7761
imp 560 7762
imp 7484 7763
imp 1652 7764
= 223 4500
imp 7766 89
all 7767
imp 7768 89
= 758 0
imp 7770 398
= 8 4567
imp 7772 89
all 7773
imp 7774 89
s 4567
+ 7776 1
= 7777 315
imp 7778 89
all 7779
imp 7780 89
imp 7781 89
imp 7775 7782
imp 7783 89
imp 7784 89
imp 2836 7785
imp 7786 89
imp 7787 89
all 7788
imp 7789 89
imp 7769 7790
imp 2054 7791
imp 7792 89
imp 7771 7793
imp 7794 89
imp 7795 89
imp 2473 7796
imp 7797 89
imp 7494 7798
imp 7488 7799
imp 1375 7800
imp 7769 7801
imp 2054 7802
all 7803
= 565 406
imp 7805 89
all 7806
imp 7807 89
imp 7808 89
imp 564 7809
imp 7810 89
imp 7811 89
imp 4016 7812
imp 7813 89
imp 7814 89
all 7815
imp 7816 89
imp 501 7817
imp 2167 7818
imp 7819 89
imp 508 7820
imp 7821 89
imp 7822 89
imp 2472 7823
imp 7824 89
imp 6766 7825
imp 456 7826
imp 1690 7827
imp 501 7828
imp 2167 7829
all 7830
all 7831
spec 594 112 1915
spec 7832 270 7833
spec 7804 5 7834
spec 7765 1 7835
mp 497 7836 1915
spec 488 168 1915
mp 7403 7837 7838
mp 452 7839 1915
= 335 1264
imp 7841 89
all 7842
imp 7843 89
= 25 425
imp 7845 89
all 7846
imp 7847 89
imp 3903 108
imp 7848 7849
spec 125 1 1915
spec 124 168 7851
spec 7850 270 7852
mp 1263 7853 1915
spec 102 168 1915
mp 7844 7854 7855
mp 7309 7840 7856
mp 7315 7857 1915
mp 7745 7746 7858
intro 7859
mp 7514 1915 7860
intro 7861
mp 7316 7731 7862
intro 7863
dne 7864
intro 7865
mp 1269 1915 1915
intro 7867
intro 7868
mp 1271 1915 7869
intro 7870
dne 7871
mp 1269 7866 7872
intro 7873
mp 1263 1915 1915
intro 7875
intro 7876
mp 1271 1915 7877
intro 7878
dne 7879
mp 1263 7874 7880
intro 7881
mp 1272 1915 1915
intro 7883
intro 7884
mp 1274 1915 7885
intro 7886
dne 7887
mp 1272 7882 7888
intro 7889
intro 7137
intro 7891
mp 1274 1915 7892
intro 7893
dne 7894
mp 452 7890 7895
intro 7896
mp 1275 7897 1915
mp 7514 1915 7898
intro 7899
gen 7900
mp 1277 7478 7901
intro 7902
dne 7903
mp 7433 1915 7904
intro 7905
gen 7906
mp 1288 1915 7907
intro 7908
dne 7909
intro 7910
gen 7911
mp 7337 7397 7912
intro 7913
gen 7914
mp 1292 7298 7915
intro 7916
* 127 400
s 7918
+ 7919 1
= 7920 4502
imp 7921 89
all 7922
imp 7923 89
+ 4507 7918
= 17 7925
imp 7926 89
all 7927
imp 7928 89
imp 7929 89
imp 7924 7930
imp 7931 89
imp 7932 89
imp 6138 7933
imp 7934 89
imp 7935 89
imp 246 7936
imp 7937 89
imp 7938 89
all 7939
imp 7940 89
imp 7941 89
all 7942
imp 7943 89
* 266 314
s 7945
+ 7946 1
= 7947 4569
imp 7948 89
all 7949
imp 7950 89
+ 4574 7945
= 17 7952
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
imp 7951 7957
imp 7958 89
imp 7959 89
imp 6241 7960
imp 7961 89
imp 7962 89
imp 246 7963
imp 7964 89
imp 7965 89
all 7966
imp 7967 89
imp 7968 89
all 7969
imp 7970 89
= 7 958
imp 7972 89
all 7973
imp 7974 89
* 1 958
+ 7976 5
= 400 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
imp 7975 7982
imp 7983 89
imp 7984 265
imp 4563 7985
all 7986
all 7987
imp 7988 89
imp 7959 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 1084 265
imp 4631 7997
all 7998
all 7999
imp 8000 89
imp 6339 8001
imp 8002 89
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
all 8007
imp 8008 89
* 17 127
= 513 1154
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
imp 1152 8015
imp 8016 89
imp 8017 265
imp 404 8018
all 8019
all 8020
imp 8021 89
imp 440 8022
imp 8023 89
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
all 8028
imp 8029 89
all 8030
all 8031
spec 1177 5 1915
spec 8032 1 8033
spec 1175 334 8034
spec 8009 8010 8035
* 400 405
s 8037
+ 8038 1
= 8039 4637
imp 8040 89
all 8041
imp 8042 89
+ 4642 8037
= 17 8044
imp 8045 89
all 8046
imp 8047 89
imp 8048 89
imp 8043 8049
imp 8050 89
imp 8051 89
imp 6327 8052
imp 8053 89
imp 8054 89
imp 246 8055
imp 8056 89
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
all 8061
imp 8062 89
s 1345
= 169 8064
imp 8065 89
all 8066
imp 8067 89
imp 8068 1676
all 8069
all 8070
* 314 513
s 8072
+ 8073 1
s 4036
* 8075 5
s 8076
= 8074 8077
imp 8078 89
all 8079
imp 8080 89
* 1 8077
+ 8082 8072
= 17 8083
imp 8084 89
all 8085
imp 8086 89
imp 8087 89
imp 8081 8088
imp 8089 89
imp 8090 89
imp 8071 8091
imp 8092 89
imp 8093 89
imp 246 8094
imp 8095 89
imp 8096 89
all 8097
imp 8098 89
imp 8099 89
all 8100
imp 8101 89
= 112 239
imp 8103 89
all 8104
imp 8105 89
imp 8106 89
imp 237 8107
imp 8108 89
= 266 258
imp 8110 89
all 8111
imp 8112 89
imp 8113 89
imp 256 8114
imp 8115 89
= 266 1353
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 1352 8121
imp 8122 89
imp 8116 8123
imp 4631 8124
all 8125
all 8126
= 112 8044
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8043 8132
imp 8133 89
imp 8134 89
imp 8127 8135
imp 8136 89
imp 8137 89
imp 8109 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
spec 8100 5 1915
spec 8141 1 1915
* 51 112
s 8146
= 231 8147
imp 8148 89
all 8149
imp 8150 89
* 1 8147
+ 8152 51
= 127 8153
imp 8154 89
all 8155
imp 8156 89
imp 8157 89
imp 8151 8158
imp 8159 89
= 223 750
imp 8161 89
all 8162
imp 8163 89
= 223 3975
imp 8165 89
all 8166
imp 8167 89
* 51 127
s 8169
= 7 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 5
= 266 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
* 51 17
s 8184
= 7 8185
imp 8186 89
all 8187
imp 8188 89
* 1 8185
+ 8190 5
= 112 8191
imp 8192 89
all 8193
imp 8194 89
imp 8195 89
imp 8189 8196
imp 8197 89
imp 8183 8198
imp 8168 8199
spec 7987 0 1915
spec 8200 51 8201
spec 488 266 1915
mp 8164 8202 8203
mp 8160 8204 1915
mp 246 1915 8205
= 5 314
imp 8207 89
* 270 266
s 8209
= 516 8210
imp 8211 89
all 8212
imp 8213 89
* 1 8210
+ 8215 514
= 400 8216
imp 8217 89
all 8218
imp 8219 89
imp 8220 89
imp 8214 8221
imp 8222 89
+ 270 1
= 8224 4036
imp 8225 89
all 8226
imp 8227 89
= 1265 4098
imp 8229 89
all 8230
imp 8231 89
* 1264 400
s 8233
= 7 8234
imp 8235 89
all 8236
imp 8237 89
* 1 8234
+ 8239 5
= 314 8240
imp 8241 89
all 8242
imp 8243 89
imp 8244 89
imp 8238 8245
imp 8246 89
* 1264 127
s 8248
= 7 8249
imp 8250 89
all 8251
imp 8252 89
* 1 8249
+ 8254 5
= 266 8255
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
imp 8253 8260
imp 8261 89
imp 8247 8262
imp 8232 8263
* 1 405
imp 1161 7984
imp 8068 8266
all 8267
spec 8268 6 1915
spec 8264 8265 8269
= 1265 6
imp 8271 89
all 8272
imp 8273 89
imp 1986 8274
spec 175 6 1915
spec 8275 314 8276
mp 1597 8277 1915
mp 8228 8270 8278
= 335 513
imp 8280 89
all 8281
imp 8282 89
* 334 400
s 8284
= 7 8285
imp 8286 89
all 8287
imp 8288 89
* 1 8285
+ 8290 5
= 314 8291
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 8289 8296
imp 8297 89
= 1348 8234
imp 8299 89
all 8300
imp 8301 89
+ 8239 1346
= 314 8303
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 8302 8308
imp 8309 89
imp 8298 8310
imp 8283 8311
* 270 314
s 8313
= 1663 8314
imp 8315 89
all 8316
imp 8317 89
* 1 8314
+ 8319 1661
= 405 8320
imp 8321 89
all 8322
imp 8323 89
imp 8324 89
imp 8318 8325
imp 8326 89
imp 1161 8327
imp 4032 8328
all 8329
spec 8330 5 1915
spec 8312 1 8331
mp 1597 8332 1915
all 8268
s 1660
= 169 8335
imp 8336 89
all 8337
imp 8338 89
imp 8339 1194
all 8340
all 8341
= 335 4098
imp 8343 89
all 8344
imp 8345 89
imp 685 8298
imp 8346 8347
imp 8342 8348
s 2069
= 169 8350
imp 8351 89
all 8352
imp 8353 89
* 168 513
s 8355
= 7 8356
imp 8357 89
all 8358
imp 8359 89
* 1 8356
+ 8361 5
= 1345 8362
imp 8363 89
all 8364
imp 8365 89
imp 8366 89
imp 8360 8367
imp 8368 89
imp 8369 1161
imp 8354 8370
all 8371
all 8372
imp 7984 1161
imp 8068 8374
imp 8373 8375
all 8376
* 168 1345
s 8378
= 7 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 5
= 1660 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
imp 8392 1193
imp 1069 8393
all 8394
all 8395
imp 1084 1193
imp 1201 8397
imp 8396 8398
all 8399
all 8400
* 168 1660
s 8402
= 7 8403
imp 8404 89
all 8405
imp 8406 89
* 1 8403
+ 8408 5
= 2069 8409
imp 8410 89
all 8411
imp 8412 89
imp 8413 89
imp 8407 8414
imp 8415 89
= 1345 1077
imp 8417 89
all 8418
imp 8419 89
imp 8420 89
imp 1075 8421
imp 8422 89
imp 8416 8423
imp 1069 8424
all 8425
all 8426
= 405 1125
imp 8428 89
all 8429
imp 8430 89
imp 8431 89
imp 1123 8432
imp 8433 89
imp 8434 8369
imp 1201 8435
imp 8427 8436
all 8437
all 8438
all 8439
* 168 2069
s 8441
= 7 8442
imp 8443 89
all 8444
imp 8445 89
* 1 8442
+ 8447 5
= 2185 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8446 8453
imp 8454 89
imp 8455 1084
imp 1069 8456
all 8457
all 8458
imp 1208 8392
imp 1201 8460
imp 8459 8461
all 8462
all 8463
all 8464
all 8465
= 2277 1186
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 1184 8471
imp 8472 89
imp 8473 1084
imp 1069 8474
all 8475
all 8476
= 2069 1077
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 1075 8482
imp 8483 89
imp 1208 8484
imp 1201 8485
imp 8477 8486
all 8487
all 8488
all 8489
all 8490
all 8491
spec 1217 266 1915
spec 8492 127 8493
spec 8466 112 8494
spec 8440 17 8495
spec 8401 3975 8496
spec 8377 5 8497
spec 8349 1 8498
mp 8334 8499 1915
mp 4563 8500 1915
mp 265 8501 1915
mp 7984 8333 8502
mp 8223 8279 8503
intro 8504
= 25 405
imp 8506 89
all 8507
imp 8508 89
imp 1988 1986
imp 121 8510
spec 210 5 1915
spec 8511 314 8512
imp 3895 121
spec 898 5 1915
spec 8514 314 8515
mp 4563 8516 1915
mp 8509 8513 8517
mp 8208 8518 1915
mp 1597 8505 8519
mp 528 1915 8520
intro 8521
* 17 1345
s 8523
+ 8524 1
* 7299 127
s 8526
= 8525 8527
imp 8528 89
all 8529
imp 8530 89
* 1 8527
+ 8532 8523
= 266 8533
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 8531 8538
imp 8539 89
subst 1859 5 314 1915 3804
s 4098
* 8542 127
s 8543
= 1348 8544
imp 8545 89
all 8546
imp 8547 89
* 1 8544
+ 8549 1346
= 266 8550
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8548 8555
imp 8556 89
* 4036 112
s 8558
= 7 8559
imp 8560 89
all 8561
imp 8562 89
* 1 8559
+ 8564 5
= 127 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8563 8570
imp 8571 89
+ 3975 1
= 8573 8559
imp 8574 89
all 8575
imp 8576 89
+ 8564 314
= 127 8578
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8577 8583
imp 8584 89
+ 4036 1
* 4098 127
s 8587
= 8586 8588
imp 8589 89
all 8590
imp 8591 89
* 1 8588
+ 8593 405
= 266 8594
imp 8595 89
all 8596
imp 8597 89
imp 8598 89
imp 8592 8599
imp 8600 89
= 7 8588
imp 8602 89
all 8603
imp 8604 89
+ 8593 5
= 266 8606
imp 8607 89
all 8608
imp 8609 89
imp 8610 89
imp 8605 8611
imp 8612 89
= 314 1
imp 8613 8614
imp 8601 8615
* 8064 266
s 8617
= 169 8618
imp 8619 89
all 8620
imp 8621 89
* 1 8618
+ 8623 17
= 400 8624
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 8622 8629
imp 8630 89
= 7 8618
imp 8632 89
all 8633
imp 8634 89
+ 8623 5
= 400 8636
imp 8637 89
all 8638
imp 8639 89
imp 8640 89
imp 8635 8641
imp 8642 89
imp 8643 104
imp 8631 8644
all 8645
= 169 8285
imp 8647 89
all 8648
imp 8649 89
+ 8290 17
= 314 8651
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
imp 8650 8656
imp 8657 89
imp 8298 104
imp 8658 8659
all 8660
all 8661
= 405 666
imp 8663 89
all 8664
imp 8665 89
imp 8666 89
imp 664 8667
imp 8668 89
= 405 678
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 677 8674
imp 8675 89
imp 8676 104
imp 8669 8677
all 8678
all 8679
all 8680
spec 691 112 1915
spec 8681 17 8682
spec 8662 314 8683
spec 8646 400 8684
spec 8616 1 8685
* 4036 266
s 8687
= 8573 8688
imp 8689 89
all 8690
imp 8691 89
* 1 8688
+ 8693 314
= 400 8694
imp 8695 89
all 8696
imp 8697 89
imp 8698 89
imp 8692 8699
imp 8700 89
= 8586 4036
imp 8702 89
all 8703
imp 8704 89
+ 4098 1
= 8706 4098
imp 8707 89
all 8708
imp 8709 89
* 4098 400
s 8711
= 7 8712
imp 8713 89
all 8714
imp 8715 89
* 1 8712
+ 8717 5
= 314 8718
imp 8719 89
all 8720
imp 8721 89
imp 8722 89
imp 8716 8723
imp 8724 89
imp 8725 8613
imp 8710 8726
spec 8268 314 1915
spec 8727 400 8728
spec 92 3975 1915
mp 8705 8729 8730
mp 8701 8731 1915
mp 8585 8686 8732
= 169 1002
imp 8734 89
all 8735
imp 8736 89
* 1 1002
+ 8738 17
= 266 8739
imp 8740 89
all 8741
imp 8742 89
imp 8743 89
imp 8737 8744
imp 8745 89
subst 8746 5 314 1915 1915
mp 8572 8733 8747
subst 8557 400 1 8748 1915
subst 8540 314 5 8541 8749
mp 528 1915 8750
intro 8751
mp 8208 8522 8752
intro 8753
dne 8754
intro 8755
intro 8756
gen 8757
gen 8758
mp 6241 1915 8759
mp 7959 8760 1915
intro 8761
mp 7962 8206 8762
intro 8763
mp 7965 8145 8764
intro 8765
mp 8143 8144 8766
intro 8767
intro 8768
mp 7988 1915 1915
intro 8770
intro 8771
mp 7990 1915 8772
intro 8773
dne 8774
mp 7988 8769 8775
intro 8776
mp 7959 1915 1915
intro 8778
intro 8779
mp 7990 1915 8780
intro 8781
dne 8782
mp 7959 8777 8783
intro 8784
mp 7991 8785 1915
mp 8102 1915 8786
intro 8787
gen 8788
mp 7993 1915 8789
intro 8790
dne 8791
mp 8063 1915 8792
intro 8793
gen 8794
mp 7996 8036 8795
intro 8796
dne 8797
intro 8798
mp 440 1915 1915
intro 8800
intro 8801
mp 823 1915 8802
intro 8803
dne 8804
mp 440 8799 8805
intro 8806
mp 822 1915 1915
intro 8808
intro 8809
mp 823 1915 8810
intro 8811
dne 8812
mp 822 8807 8813
intro 8814
mp 824 1915 1915
intro 8816
intro 8817
mp 826 1915 8818
intro 8819
dne 8820
mp 824 8815 8821
intro 8822
mp 246 1915 1915
intro 8824
intro 8825
mp 826 1915 8826
intro 8827
dne 8828
mp 246 8823 8829
intro 8830
mp 827 8831 1915
mp 7971 1915 8832
intro 8833
gen 8834
mp 829 1915 8835
intro 8836
dne 8837
mp 7944 1915 8838
intro 8839
gen 8840
mp 832 1915 8841
intro 8842
dne 8843
intro 8844
gen 8845
gen 8846
gen 8847
mp 1249 7917 8848
intro 8849
* 334 314
s 8851
= 7 8852
imp 8853 89
all 8854
imp 8855 89
* 1 8852
+ 8857 5
= 405 8858
imp 8859 89
all 8860
imp 8861 89
imp 8862 89
imp 8856 8863
imp 8864 89
imp 8865 89
all 8866
imp 1193 89
all 8868
imp 8869 89
= 1345 258
imp 8871 89
all 8872
imp 8873 89
imp 8874 89
imp 256 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
all 8880
spec 748 400 1915
spec 8881 266 8882
spec 8870 5 8883
= 169 8852
imp 8885 89
all 8886
imp 8887 89
+ 8857 17
= 405 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
* 425 405
s 8897
= 7 8898
imp 8899 89
all 8900
imp 8901 89
* 1 8898
+ 8903 5
= 513 8904
imp 8905 89
all 8906
imp 8907 89
imp 8908 89
imp 8902 8909
imp 8910 89
= 169 961
imp 8912 89
all 8913
imp 8914 89
* 1 961
+ 8916 17
= 400 8917
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 8915 8922
imp 8923 89
= 7 961
imp 8925 89
all 8926
imp 8927 89
+ 8916 5
= 400 8929
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
imp 8928 8934
imp 8935 89
* 425 400
s 8937
= 169 8938
imp 8939 89
all 8940
imp 8941 89
* 1 8938
+ 8943 17
= 314 8944
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 8942 8949
imp 8950 89
= 7 8938
imp 8952 89
all 8953
imp 8954 89
+ 8943 5
= 314 8956
imp 8957 89
all 8958
imp 8959 89
imp 8960 89
imp 8955 8961
imp 8962 89
imp 8963 104
imp 8951 8964
* 533 314
s 8966
= 169 8967
imp 8968 89
all 8969
imp 8970 89
* 1 8967
+ 8972 17
= 405 8973
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
imp 8971 8978
imp 8979 89
= 7 8967
imp 8981 89
all 8982
imp 8983 89
+ 8972 5
= 405 8985
imp 8986 89
all 8987
imp 8988 89
imp 8989 89
imp 8984 8990
imp 8991 89
imp 8992 104
imp 8980 8993
all 8994
* 334 405
s 8996
= 169 8997
imp 8998 89
all 8999
imp 9000 89
* 1 8997
+ 9002 17
= 513 9003
imp 9004 89
all 9005
imp 9006 89
imp 9007 89
imp 9001 9008
imp 9009 89
= 7 8997
imp 9011 89
all 9012
imp 9013 89
+ 9002 5
= 513 9015
imp 9016 89
all 9017
imp 9018 89
imp 9019 89
imp 9014 9020
imp 9021 89
imp 9022 104
imp 9010 9023
all 9024
all 9025
= 1345 666
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 664 9031
imp 9032 89
= 1345 678
imp 9034 89
all 9035
imp 9036 89
imp 9037 89
imp 677 9038
imp 9039 89
imp 9040 104
imp 9033 9041
all 9042
all 9043
all 9044
spec 691 266 1915
spec 9045 127 9046
spec 9026 17 9047
spec 8995 1 9048
spec 8965 5 9049
= 565 266
imp 9051 89
all 9052
imp 9053 89
imp 8911 8963
imp 9054 9055
imp 404 8370
all 9057
spec 9058 17 1915
spec 9056 1 9059
mp 2822 9060 1915
mp 8865 9061 1915
mp 8936 9050 9062
mp 8924 9063 1915
subst 8911 1 5 9064 1915
mp 8896 1915 9065
intro 9066
gen 9067
mp 8867 8884 9068
intro 9069
dne 9070
intro 9071
intro 9072
intro 9073
gen 9074
gen 9075
gen 9076
gen 9077
gen 9078
gen 9079
gen 9080
mp 1218 8850 9081
intro 9082
imp 564 910
imp 227 9084
all 9085
+ 266 17
+ 9087 1
= 9088 5
imp 9089 89
all 9090
imp 9091 89
imp 9092 89
imp 9086 9093
imp 9094 89
imp 9095 89
imp 227 9096
imp 9097 89
imp 9098 89
all 9099
+ 400 112
+ 9101 1
= 9102 5
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 913 9107
imp 9108 89
imp 9109 89
imp 227 9110
imp 9111 89
imp 9112 89
all 9113
imp 9114 89
spec 923 113 1915
spec 9115 5 9116
imp 1193 265
imp 512 9118
all 9119
all 9120
imp 9121 89
imp 1528 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
imp 9127 89
all 9128
imp 9129 89
imp 1161 1132
imp 404 9131
all 9132
all 9133
imp 9134 89
all 9135
imp 2782 910
imp 227 9137
all 9138
imp 1193 1132
imp 512 9140
all 9141
all 9142
imp 9143 89
all 9144
imp 9145 89
imp 3167 9146
imp 9139 9147
imp 227 9148
imp 8369 1132
imp 1069 9150
all 9151
all 9152
imp 9153 89
all 9154
imp 9155 89
imp 3196 9156
imp 913 9157
imp 227 9158
all 9159
= 1660 1077
imp 9161 89
all 9162
imp 9163 89
imp 9164 89
imp 1075 9165
imp 9166 89
imp 9167 1132
imp 1069 9168
all 9169
all 9170
imp 9171 89
all 9172
imp 9173 89
imp 3236 9174
imp 913 9175
imp 227 9176
all 9177
all 9178
spec 1145 127 1915
spec 9179 112 9180
spec 9160 17 9181
spec 9149 1 9182
mp 227 9183 1915
mp 9086 9184 1915
= 1380 9087
imp 9186 89
all 9187
imp 9188 89
= 1695 9101
imp 9190 89
all 9191
imp 9192 89
imp 9106 3167
imp 9193 9194
spec 3598 5895 3599
spec 9195 1 9196
= 5895 5895
spec 9187 5 1915
refl 5895
law 9200
mp 9198 9199 9201
intro 9202
mp 9189 9197 9203
mp 9092 9204 1915
mp 2778 9185 9205
imp 8369 265
imp 1597 9207
all 9208
all 9209
imp 9210 89
imp 3942 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
* 533 112
s 9220
= 565 9221
imp 9222 89
all 9223
imp 9224 89
* 1 9221
+ 9226 127
= 5 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9225 9232
imp 9233 89
= 127 7977
imp 9235 89
all 9236
imp 9237 89
imp 9238 89
imp 7975 9239
imp 9240 89
= 112 7977
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
imp 7975 9246
imp 9247 89
imp 9241 9248
imp 512 9249
all 9250
all 9251
imp 9252 89
imp 9234 9253
imp 9254 89
imp 9255 89
all 9256
imp 2782 993
imp 227 9258
all 9259
= 8 400
imp 9261 89
all 9262
imp 9263 89
imp 9264 1055
imp 227 9265
all 9266
* 750 127
s 9268
= 169 9269
imp 9270 89
all 9271
imp 9272 89
* 1 9269
+ 9274 17
= 5 9275
imp 9276 89
all 9277
imp 9278 89
imp 9279 89
imp 9273 9280
imp 9281 89
= 266 1077
imp 9283 89
all 9284
imp 9285 89
imp 9286 89
imp 1075 9287
imp 9288 89
imp 9289 1091
imp 1597 9290
all 9291
all 9292
imp 9293 89
imp 9282 9294
imp 9295 89
imp 9296 89
all 9297
imp 9298 89
imp 456 9299
imp 9267 9300
imp 501 9301
imp 456 949
imp 227 9303
all 9304
= 5 8917
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
imp 8915 9310
imp 9311 89
= 400 1154
imp 9313 89
all 9314
imp 9315 89
imp 9316 89
imp 1152 9317
imp 9318 89
= 112 1154
imp 9320 89
all 9321
imp 9322 89
imp 9323 89
imp 1152 9324
imp 9325 89
imp 9319 9326
imp 1069 9327
all 9328
all 9329
imp 9330 89
imp 9312 9331
imp 9332 89
imp 9333 89
all 9334
imp 9335 89
imp 564 9336
imp 9305 9337
imp 945 9338
all 9339
spec 1107 1 1915
spec 1106 5 9341
spec 9340 112 9342
spec 9302 17 9343
mp 392 9344 1915
mp 9260 9345 1915
= 9102 17
imp 9347 89
all 9348
imp 9349 89
= 113 9101
imp 9351 89
all 9352
imp 9353 89
+ 314 127
= 128 9355
imp 9356 89
all 9357
imp 9358 89
+ 9355 1
= 9360 5
imp 9361 89
all 9362
imp 9363 89
imp 9364 1117
imp 9359 9365
spec 6509 9087 6510
spec 9366 5 9367
+ 17 266
= 9369 9087
spec 9352 266 1915
spec 5851 266 5852
mp 9370 9371 9372
intro 9373
mp 9354 9368 9374
mp 9350 9375 1915
mp 117 9346 9376
imp 8392 265
imp 3970 9378
all 9379
all 9380
imp 9381 89
imp 3990 9382
imp 9383 89
imp 9384 89
all 9385
imp 9386 89
imp 9387 89
all 9388
imp 9389 89
spec 9388 1 1915
imp 1193 9248
imp 512 9392
all 9393
all 9394
imp 9395 89
imp 9234 9396
imp 9397 89
spec 9214 17 1915
mp 9234 1915 1915
= 335 405
imp 9401 89
all 9402
imp 9403 89
= 266 8291
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
imp 8289 9409
imp 9410 89
= 127 8291
imp 9412 89
all 9413
imp 9414 89
imp 9415 89
imp 8289 9416
imp 9417 89
imp 9411 9418
imp 9404 9419
= 266 1154
imp 9421 89
all 9422
imp 9423 89
imp 9424 89
imp 1152 9425
imp 9426 89
imp 9319 9427
imp 3970 9428
all 9429
spec 9430 5 1915
spec 9420 1 9431
mp 512 9432 1915
* 334 513
s 9434
= 7 9435
imp 9436 89
all 9437
imp 9438 89
* 1 9435
+ 9440 5
= 1345 9441
imp 9442 89
all 9443
imp 9444 89
imp 9445 89
imp 9439 9446
imp 9447 89
imp 9448 9411
imp 9404 9449
imp 8392 9319
imp 3970 9451
all 9452
spec 9453 5 1915
spec 9450 1 9454
mp 512 9455 1915
mp 1193 9456 1915
mp 9241 9433 9457
intro 9458
intro 9459
gen 9460
gen 9461
mp 9395 9400 9462
intro 9463
mp 9398 9399 9464
intro 9465
mp 9216 9391 9466
intro 9467
intro 9468
mp 9252 1915 1915
intro 9470
intro 9471
mp 9254 1915 9472
intro 9473
dne 9474
mp 9252 9469 9475
intro 9476
intro 9400
intro 9478
mp 9254 1915 9479
intro 9480
dne 9481
mp 9234 9477 9482
intro 9483
mp 9255 9484 1915
mp 9390 1915 9485
intro 9486
gen 9487
mp 9257 9377 9488
intro 9489
dne 9490
mp 9219 1915 9491
intro 9492
gen 9493
mp 9136 9206 9494
intro 9495
dne 9496
intro 9497
mp 9092 1915 1915
intro 9499
intro 9500
mp 9094 1915 9501
intro 9502
dne 9503
mp 9092 9498 9504
intro 9505
mp 9086 1915 1915
intro 9507
intro 9508
mp 9094 1915 9509
intro 9510
dne 9511
mp 9086 9506 9512
intro 9513
mp 9095 1915 1915
intro 9515
intro 9516
mp 9097 1915 9517
intro 9518
dne 9519
mp 9095 9514 9520
intro 9521
mp 227 1915 1915
intro 9523
intro 9524
mp 9097 1915 9525
intro 9526
dne 9527
mp 227 9522 9528
intro 9529
mp 9098 9530 1915
mp 9130 1915 9531
intro 9532
gen 9533
mp 9100 9117 9534
intro 9535
dne 9536
gen 9537
gen 9538
gen 9539
gen 9540
mp 1178 9083 9541
intro 9542
imp 1161 9248
imp 2252 9544
all 9545
all 9546
imp 9547 89
all 9548
imp 9549 89
imp 456 9550
all 9551
spec 9551 5 1915
mp 3142 9553 3257
intro 9554
= 169 425
imp 9556 89
all 9557
imp 9558 89
imp 9559 9544
all 9560
all 9561
imp 9562 89
all 9563
imp 9564 89
imp 1000 9565
imp 9551 9566
all 9567
= 2 17
imp 9569 89
all 9570
imp 9571 89
imp 250 1133
all 9573
all 9574
imp 9575 89
all 9576
imp 9577 89
imp 9572 9578
ind 9551
= 0 258
imp 9581 89
all 9582
imp 9583 89
imp 9584 89
imp 256 9585
imp 9586 89
imp 7984 9587
imp 250 9588
all 9589
all 9590
spec 9576 0 1915
= 335 0
imp 9593 89
all 9594
imp 9595 89
imp 97 1986
imp 9596 9597
spec 4309 0 4310
spec 9598 5 9599
mp 250 9600 1915
mp 9572 9601 4326
mp 4299 4300 9602
intro 9603
dne 9604
intro 9605
intro 9606
gen 9607
gen 9608
mp 9591 9592 9609
intro 9610
intro 9611
mp 9579 9580 9612
= 169 533
imp 9614 89
all 9615
imp 9616 89
imp 1193 1091
imp 9617 9618
all 9619
all 9620
imp 9621 89
all 9622
imp 9623 89
imp 8298 89
all 9625
imp 1161 89
all 9627
imp 9628 89
= 513 258
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 256 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
all 9639
spec 748 266 1915
spec 9640 127 9641
spec 9629 5 9642
imp 8369 9326
imp 754 9644
all 9645
all 9646
imp 9647 89
all 9648
imp 9649 89
* 425 266
s 9651
= 169 9652
imp 9653 89
all 9654
imp 9655 89
* 1 9652
+ 9657 17
= 5 9658
imp 9659 89
all 9660
imp 9661 89
imp 9662 89
imp 9656 9663
imp 9664 89
imp 9427 9326
imp 404 9666
all 9667
all 9668
imp 9669 89
imp 9665 9670
imp 9671 89
imp 9672 89
all 9673
= 59 400
imp 9675 89
all 9676
imp 9677 89
imp 2782 9678
imp 227 9679
all 9680
* 533 400
s 9682
= 169 9683
imp 9684 89
all 9685
imp 9686 89
* 1 9683
+ 9688 17
= 5 9689
imp 9690 89
all 9691
imp 9692 89
imp 9693 89
imp 9687 9694
imp 9695 89
= 400 1186
imp 9697 89
all 9698
imp 9699 89
imp 9700 89
imp 1184 9701
imp 9702 89
= 112 1186
imp 9704 89
all 9705
imp 9706 89
imp 9707 89
imp 1184 9708
imp 9709 89
imp 9703 9710
imp 512 9711
all 9712
all 9713
imp 9714 89
imp 9696 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 2782 9720
imp 9681 9721
imp 1639 9722
= 223 400
imp 9724 89
all 9725
imp 9726 89
= 59 314
imp 9728 89
all 9729
imp 9730 89
imp 456 9731
imp 227 9732
all 9733
= 5 8889
imp 9735 89
all 9736
imp 9737 89
imp 9738 89
imp 8888 9739
imp 9740 89
= 314 8362
imp 9742 89
all 9743
imp 9744 89
imp 9745 89
imp 8360 9746
imp 9747 89
= 112 8362
imp 9749 89
all 9750
imp 9751 89
imp 9752 89
imp 8360 9753
imp 9754 89
imp 9748 9755
imp 1069 9756
all 9757
all 9758
imp 9759 89
imp 9741 9760
imp 9761 89
imp 9762 89
all 9763
imp 9764 89
imp 9264 9765
imp 9734 9766
imp 9727 9767
all 9768
= 405 1077
imp 9770 89
all 9771
imp 9772 89
imp 9773 89
imp 1075 9774
imp 9775 89
imp 9776 1091
imp 1069 9777
all 9778
all 9779
imp 9780 89
imp 1065 9781
imp 9782 89
imp 9783 89
all 9784
imp 9785 89
imp 456 9786
imp 1058 9787
imp 501 9788
all 9789
all 9790
spec 1107 5 1915
spec 9791 112 9792
spec 9769 17 9793
spec 9723 1 9794
mp 945 9795 1915
= 8 314
imp 9797 89
all 9798
imp 9799 89
imp 9800 9678
imp 227 9801
spec 9802 1 1915
mp 227 9803 1915
= 128 400
imp 9805 89
all 9806
imp 9807 89
= 25 266
imp 9809 89
all 9810
imp 9811 89
imp 2778 108
imp 9812 9813
spec 124 112 7851
spec 9814 266 9815
mp 564 9816 1915
mp 9808 9817 1915
mp 9264 9804 9818
intro 9819
intro 9820
gen 9821
mp 952 9796 9822
= 2168 127
imp 9824 89
all 9825
imp 9826 89
imp 3236 108
imp 8509 9828
spec 124 400 7851
spec 9829 112 9830
* 425 314
s 9832
= 7 9833
imp 9834 89
all 9835
imp 9836 89
* 1 9833
+ 9838 5
= 405 9839
imp 9840 89
all 9841
imp 9842 89
imp 9843 89
imp 9837 9844
imp 9845 89
= 8 405
imp 9847 89
all 9848
imp 9849 89
imp 9846 9850
= 8 513
imp 9852 89
all 9853
imp 9854 89
imp 1193 9855
all 9856
= 8 1345
imp 9858 89
all 9859
imp 9860 89
imp 8877 9861
all 9862
all 9863
spec 1112 400 1915
spec 9864 266 9865
spec 9857 17 9866
spec 9851 1 9867
mp 8298 9868 1915
mp 9800 9831 9869
mp 9827 9870 1915
mp 564 9823 9871
imp 8392 9710
imp 4493 9873
all 9874
all 9875
imp 9876 89
all 9877
imp 9878 89
spec 9877 1 1915
= 5 266
imp 9881 89
= 335 314
imp 9883 89
all 9884
imp 9885 89
= 400 9015
imp 9887 89
all 9888
imp 9889 89
imp 9890 89
imp 9014 9891
imp 9892 89
= 127 9015
imp 9894 89
all 9895
imp 9896 89
imp 9897 89
imp 9014 9898
imp 9899 89
imp 9893 9900
imp 9886 9901
= 266 8362
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 8360 9907
imp 9908 89
imp 9748 9909
imp 1597 9910
all 9911
spec 9912 5 1915
spec 9902 1 9913
mp 404 9914 1915
* 334 1345
s 9916
= 7 9917
imp 9918 89
all 9919
imp 9920 89
* 1 9917
+ 9922 5
= 1660 9923
imp 9924 89
all 9925
imp 9926 89
imp 9927 89
imp 9921 9928
imp 9929 89
imp 9930 9893
imp 9886 9931
imp 8416 9748
imp 1597 9933
all 9934
spec 9935 5 1915
spec 9932 1 9936
mp 404 9937 1915
mp 8369 9938 1915
mp 9427 9915 9939
intro 9940
= 25 400
imp 9942 89
all 9943
imp 9944 89
spec 8511 266 8512
spec 8514 266 8515
mp 754 9947 1915
mp 9945 9946 9948
mp 9882 9949 1915
mp 404 9941 9950
mp 9326 1915 9951
intro 9952
* 6 405
s 9954
= 169 9955
imp 9956 89
all 9957
imp 9958 89
* 1 9955
+ 9960 17
= 127 9961
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
imp 9959 9966
imp 9967 89
subst 1859 5 266 1915 3804
* 750 513
s 9970
= 7 9971
imp 9972 89
all 9973
imp 9974 89
* 1 9971
+ 9976 5
= 1345 9977
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
imp 9975 9982
imp 9983 89
* 3975 405
s 9985
= 7 9986
imp 9987 89
all 9988
imp 9989 89
* 1 9986
+ 9991 5
= 127 9992
imp 9993 89
all 9994
imp 9995 89
imp 9996 89
imp 9990 9997
imp 9998 89
= 565 9971
imp 10000 89
all 10001
imp 10002 89
+ 9976 127
= 1345 10004
imp 10005 89
all 10006
imp 10007 89
imp 10008 89
imp 10003 10009
imp 10010 89
* 3975 1345
s 10012
= 3906 10013
imp 10014 89
all 10015
imp 10016 89
* 1 10013
+ 10018 266
= 1660 10019
imp 10020 89
all 10021
imp 10022 89
imp 10023 89
imp 10017 10024
imp 10025 89
= 7 10013
imp 10027 89
all 10028
imp 10029 89
+ 10018 5
= 1660 10031
imp 10032 89
all 10033
imp 10034 89
imp 10035 89
imp 10030 10036
imp 10037 89
imp 10038 3025
imp 10026 10039
* 4036 1660
s 10041
= 169 10042
imp 10043 89
all 10044
imp 10045 89
* 1 10042
+ 10047 17
= 2069 10048
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 10046 10053
imp 10054 89
= 7 10042
imp 10056 89
all 10057
imp 10058 89
+ 10047 5
= 2069 10060
imp 10061 89
all 10062
imp 10063 89
imp 10064 89
imp 10059 10065
imp 10066 89
imp 10067 104
imp 10055 10068
all 10069
* 334 2069
s 10071
= 169 10072
imp 10073 89
all 10074
imp 10075 89
* 1 10072
+ 10077 17
= 2185 10078
imp 10079 89
all 10080
imp 10081 89
imp 10082 89
imp 10076 10083
imp 10084 89
= 7 10072
imp 10086 89
all 10087
imp 10088 89
+ 10077 5
= 2185 10090
imp 10091 89
all 10092
imp 10093 89
imp 10094 89
imp 10089 10095
imp 10096 89
imp 10097 104
imp 10085 10098
all 10099
all 10100
= 2277 666
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 664 10106
imp 10107 89
= 2277 678
imp 10109 89
all 10110
imp 10111 89
imp 10112 89
imp 677 10113
imp 10114 89
imp 10115 104
imp 10108 10116
all 10117
all 10118
all 10119
spec 691 513 1915
spec 10120 405 10121
spec 10101 266 10122
spec 10070 112 10123
spec 10040 1 10124
mp 10011 10125 1915
mp 9984 10126 1915
subst 9999 112 1 10127 1915
intro 10128
* 6 1345
s 10130
= 169 10131
imp 10132 89
all 10133
imp 10134 89
* 1 10131
+ 10136 17
= 1660 10137
imp 10138 89
all 10139
imp 10140 89
imp 10141 89
imp 10135 10142
imp 10143 89
= 1 400
refl 266
law 10146
subst 10145 266 5 9969 10147
subst 10144 5 266 10148 1915
mp 9984 10129 10149
subst 9968 266 5 9969 10150
mp 9326 1915 10151
intro 10152
mp 9882 9953 10153
intro 10154
dne 10155
intro 10156
intro 10157
gen 10158
gen 10159
mp 9647 9880 10160
intro 10161
intro 10162
mp 9669 1915 1915
intro 10164
intro 10165
mp 9671 1915 10166
intro 10167
dne 10168
mp 9669 10163 10169
intro 10170
mp 9665 1915 1915
intro 10172
intro 10173
mp 9671 1915 10174
intro 10175
dne 10176
mp 9665 10171 10177
intro 10178
mp 9672 10179 1915
mp 9879 1915 10180
intro 10181
gen 10182
mp 9674 9872 10183
intro 10184
dne 10185
mp 9650 1915 10186
intro 10187
gen 10188
mp 9626 9643 10189
intro 10190
dne 10191
mp 9624 1915 10192
intro 10193
gen 10194
mp 9549 6937 10195
intro 10196
dne 10197
intro 10198
= 25 168
imp 10200 89
all 10201
imp 10202 89
imp 186 108
imp 10203 10204
spec 124 193 7851
spec 10205 17 10206
spec 102 1 1915
mp 102 10207 10208
mp 1000 10209 1915
mp 456 10199 10210
intro 10211
intro 10212
gen 10213
mp 9568 9613 10214
mp 9552 9555 10215
intro 10216
intro 10217
intro 10218
gen 10219
gen 10220
gen 10221
gen 10222
mp 1146 9543 10223
intro 10224
mp 262 1915 1915
intro 10226
intro 10227
mp 264 1915 10228
intro 10229
dne 10230
+ 5 257
= 10232 127
spec 9810 257 1915
* 5 660
+ 17 10235
= 10236 1
refl 127
law 10238
subst 2505 127 258 1915 10239
= 25 42
spec 15 5 1915
spec 10241 257 10242
subst 10237 258 127 10240 10243
mp 10233 10234 10244
intro 10245
mp 9812 1915 10246
intro 10247
gen 10248
mp 261 10231 10249
intro 10250
dne 10251
intro 10252
gen 10253
gen 10254
gen 10255
gen 10256
mp 1113 10225 10257
intro 10258
* 6 266
s 10260
* 10261 1
* 9652 17
s 10263
= 10262 10264
imp 10265 89
all 10266
imp 10267 89
imp 1465 10268
all 10269
imp 10270 89
all 10271
imp 204 949
imp 227 10273
all 10274
* 6 400
s 10276
* 10277 1
* 8285 17
s 10279
= 10278 10280
imp 10281 89
all 10282
imp 10283 89
imp 1000 10284
all 10285
imp 10286 89
all 10287
imp 10288 89
imp 10275 10289
imp 945 10290
spec 1017 17 1915
spec 10291 5 10292
mp 501 10293 1915
mp 1058 10294 1915
= 335 9652
imp 10296 89
all 10297
imp 10298 89
+ 9657 112
= 5 10300
imp 10301 89
all 10302
imp 10303 89
imp 10304 89
imp 10299 10305
imp 10306 89
imp 1161 9326
imp 404 10308
all 10309
all 10310
imp 10311 89
imp 10307 10312
imp 10313 89
imp 10314 89
all 10315
imp 10316 89
* 660 5
s 10318
* 659 266
+ 10320 17
* 10319 10321
+ 266 10322
= 10323 666
imp 10324 89
all 10325
imp 10326 89
imp 10327 89
imp 664 10328
imp 10329 89
* 9683 112
s 10331
* 9682 314
+ 10333 127
* 10332 10334
+ 314 10335
= 10336 1077
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 1075 10341
imp 10342 89
imp 1084 10343
imp 1069 10344
all 10345
all 10346
imp 10347 89
imp 10330 10348
imp 10349 89
s 645
* 251 127
+ 10352 5
* 10351 10353
+ 127 10354
spec 10315 10355 1915
= 25 659
imp 10357 89
all 10358
imp 10359 89
imp 121 3895
spec 175 5 1915
spec 10361 251 10362
= 128 659
imp 10364 89
all 10365
imp 10366 89
= 25 127
imp 10368 89
all 10369
imp 10370 89
= 113 266
imp 10372 89
all 10373
imp 10374 89
imp 2778 121
imp 10375 10376
imp 108 1117
imp 3192 10378
all 10379
spec 125 5 1915
spec 10380 112 10381
spec 10377 251 10382
mp 10371 10383 1915
+ 8169 1
= 10385 659
imp 10386 89
all 10387
imp 10388 89
= 128 8169
imp 10390 89
all 10391
imp 10392 89
* 51 266
= 1380 10394
imp 10395 89
all 10396
imp 10397 89
+ 10394 1
= 10399 5
imp 10400 89
all 10401
imp 10402 89
imp 10403 2778
imp 10398 10404
spec 4778 8146 4779
spec 10405 251 10406
= 112 8146
imp 3025 2778
spec 110 112 1915
spec 10409 8146 10410
= 1 8169
spec 56 112 1915
refl 8146
law 10414
subst 10412 8146 112 10413 10415
mp 10408 10411 10416
mp 10393 10407 10417
= 223 425
imp 10419 89
all 10420
imp 10421 89
= 10399 426
imp 10423 89
all 10424
imp 10425 89
imp 2778 10426
imp 10422 10427
= 223 533
imp 10429 89
all 10430
imp 10431 89
+ 8184 1
= 10433 534
imp 10434 89
all 10435
imp 10436 89
imp 108 10437
imp 10432 10438
all 10439
= 10433 148
imp 10441 89
all 10442
imp 10443 89
imp 108 10444
imp 501 10445
all 10446
all 10447
spec 157 51 1915
spec 10448 168 10449
spec 10440 112 10450
spec 10428 112 10451
spec 488 17 1915
mp 7437 10452 10453
spec 92 112 1915
mp 3431 10454 10455
mp 10389 10418 10456
mp 10367 10384 10457
mp 10360 10363 10458
mp 664 1915 10459
* 1 10353
+ 10461 127
* 10462 252
+ 10463 5
= 10355 10464
spec 10325 10462 1915
s 1032
* 10467 10321
+ 266 10468
* 1 10321
+ 10470 266
* 10471 660
+ 10472 17
= 10469 10473
* 9652 1
s 10475
* 9651 400
+ 10477 5
* 10476 10478
+ 400 10479
* 1 10478
+ 10481 400
* 10482 9652
+ 10483 5
= 10480 10484
all 10485
* 9683 1
s 10487
* 9682 17
+ 10489 5
* 10488 10490
+ 17 10491
* 1 10490
+ 10493 17
* 10494 9683
+ 10495 5
= 10492 10496
all 10497
all 10498
spec 1030 251 1915
spec 10499 127 10500
spec 10486 5 10501
spec 10474 1 10502
mp 10465 10466 10503
intro 10504
mp 10327 10460 10505
intro 10506
mp 10330 1915 10507
* 1071 1
= 10509 10335
imp 10510 89
all 10511
imp 10512 89
* 8852 1
= 10514 5
imp 10515 89
all 10516
imp 10517 89
+ 405 5
= 10519 8889
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 8888 10524
imp 10525 89
imp 10518 10526
imp 8896 10527
+ 10477 112
* 10264 10529
= 169 8898
imp 10531 89
all 10532
imp 10533 89
+ 8903 17
= 513 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10534 10540
imp 10541 89
* 8898 1
= 10543 5
imp 10544 89
all 10545
imp 10546 89
+ 513 5
= 10548 10535
imp 10549 89
all 10550
imp 10551 89
imp 10552 89
imp 10534 10553
imp 10554 89
imp 10547 10555
imp 10542 10556
all 10557
= 169 9435
imp 10559 89
all 10560
imp 10561 89
+ 9440 17
= 1345 10563
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
imp 10562 10568
imp 10569 89
* 9435 1
= 10571 5
imp 10572 89
all 10573
imp 10574 89
+ 1345 5
= 10576 10563
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
imp 10562 10581
imp 10582 89
imp 10575 10583
imp 10570 10584
all 10585
all 10586
= 1660 666
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 664 10592
imp 10593 89
+ 1660 5
= 10595 666
imp 10596 89
all 10597
imp 10598 89
imp 10599 89
imp 664 10600
imp 10601 89
imp 1036 10602
imp 10594 10603
all 10604
all 10605
all 10606
spec 1050 400 1915
spec 10607 266 10608
spec 10587 5 10609
spec 10558 1 10610
spec 10528 10530 10611
mp 1084 10612 1915
= 10509 10332
imp 10614 89
all 10615
imp 10616 89
* 750 314
s 10618
* 10619 127
s 10620
= 10514 10621
imp 10622 89
all 10623
imp 10624 89
* 10621 5
= 10514 10626
imp 10627 89
all 10628
imp 10629 89
imp 10625 10630
= 10543 17
imp 10632 89
all 10633
imp 10634 89
= 10543 69
imp 10636 89
all 10637
imp 10638 89
imp 10635 10639
all 10640
spec 895 10261 1915
spec 10641 10264 10642
spec 10631 10529 10643
* 6 314
s 10645
* 10646 1
= 10647 10621
imp 10648 89
all 10649
imp 10650 89
imp 1694 10651
spec 10652 5 1915
mp 1069 10653 1915
mp 10617 10644 10654
mp 10513 10613 10655
intro 10656
intro 10657
gen 10658
gen 10659
mp 10347 10508 10660
intro 10661
mp 10350 10356 10662
intro 10663
mp 10317 1915 10664
intro 10665
gen 10666
mp 10272 10295 10667
intro 10668
dne 10669
intro 10670
intro 10671
intro 10672
gen 10673
gen 10674
gen 10675
gen 10676
mp 1108 10259 10677
intro 10678
mp 664 1915 1915
intro 10680
intro 10681
mp 672 1915 10682
intro 10683
dne 10684
mp 664 1915 10685
mp 670 1915 1915
intro 10687
intro 10688
mp 672 1915 10689
intro 10690
dne 10691
+ 400 17
= 10693 10300
imp 10694 89
all 10695
imp 10696 89
= 10475 17
imp 10698 89
all 10699
+ 314 112
+ 9688 127
= 10701 10702
imp 10703 89
all 10704
imp 10705 89
* 8 9652
+ 10707 112
= 10693 10708
spec 10704 8 1915
* 18 9683
+ 10711 127
= 5850 10712
* 5 9652
+ 10714 112
= 1 314
refl 400
law 10717
subst 10716 400 10715 1915 10718
* 17 9683
+ 10720 127
+ 10721 1
= 10722 10712
* 9683 5
= 1 10724
refl 10475
law 10726
subst 10725 10475 17 1915 10727
subst 4314 17 10475 10728 4324
+ 10721 10724
= 10730 1
* 127 266
* 1 10732
* 5 10732
+ 267 112
+ 10734 10735
+ 5 10736
+ 5585 10737
+ 10733 10738
+ 1 10739
= 1 10712
= 10712 1
+ 10734 267
+ 5 10743
+ 5585 10744
+ 10733 10745
+ 1 10746
+ 10747 112
* 266 400
* 5 10749
* 17 10749
+ 10751 6373
+ 17 10752
+ 693 10753
+ 10750 10754
+ 5 10755
+ 10756 127
= 10757 1
+ 10746 112
+ 1 10759
+ 10755 127
+ 5 10761
= 10762 8
= 10761 1
+ 10745 112
+ 10733 10765
+ 10754 127
+ 10750 10767
+ 10750 1
= 10768 10769
= 10767 1
+ 10744 112
+ 5585 10772
+ 10753 127
+ 693 10774
+ 693 1
= 10775 10776
= 10774 1
+ 10743 112
+ 5 10779
+ 10752 127
+ 17 10781
= 10782 25
+ 10752 1
+ 6373 1
+ 10751 10785
= 10784 10786
* 400 314
* 112 10788
+ 10789 5
+ 10790 1
+ 10789 8
= 10791 10792
all 10793
spec 23 10734 1915
spec 10794 267 10795
spec 10787 112 10796
refl 10780
law 10798
subst 10783 10779 10736 10797 10799
+ 10753 1
+ 17 10784
= 10801 10802
+ 112 8
= 159 10804
all 10805
spec 23 5 1915
spec 10806 10743 10807
spec 10803 112 10808
subst 10778 10780 10737 10800 10809
refl 10773
law 10811
subst 10777 10772 10737 10810 10812
+ 10754 1
+ 693 10801
= 10814 10815
* 17 314
+ 10817 5
+ 10818 1
+ 10817 8
= 10819 10820
all 10821
spec 23 5585 1915
spec 10822 10744 10823
spec 10816 112 10824
subst 10771 10773 10738 10813 10825
refl 10766
law 10827
subst 10770 10765 10738 10826 10828
+ 10755 1
+ 10750 10814
= 10830 10831
* 17 10788
+ 10833 5
+ 10834 1
+ 10833 8
= 10835 10836
all 10837
spec 23 10733 1915
spec 10838 10745 10839
spec 10832 112 10840
subst 10764 10766 10739 10829 10841
refl 10760
law 10843
subst 10763 10759 10739 10842 10844
+ 10756 1
+ 5 10830
= 10846 10847
spec 23 1 1915
spec 22 10746 10849
spec 10848 112 10850
subst 10758 10760 10740 10845 10851
= 10712 2519
= 10711 1
+ 10732 266
+ 51 10855
* 13 10856
+ 5 17
+ 10749 400
+ 51 10859
* 10858 10860
= 10861 1
+ 10733 5585
+ 1 10863
+ 10864 10744
+ 10750 693
+ 5 10866
+ 10867 10753
= 10868 1
+ 10863 10744
+ 1 10870
+ 10866 10753
+ 5 10872
= 10873 8
+ 10866 1
+ 10750 10776
= 10875 10876
spec 10838 5585 10839
spec 10877 10744 10878
refl 10871
law 10880
subst 10874 10870 10746 10879 10881
+ 10867 1
+ 5 10875
= 10883 10884
spec 22 10863 10849
spec 10885 10744 10886
subst 10869 10871 10747 10882 10887
* 1 10856
* 5 10856
+ 10889 10890
* 5 10860
* 17 10860
+ 10892 10893
= 10894 1
+ 10864 10890
+ 10867 10893
= 10897 10883
= 10893 1
* 5 51
* 5 10855
+ 10900 10901
* 17 51
* 17 10859
+ 10903 10904
= 10905 1
+ 5 10901
+ 17 10904
= 10908 25
+ 10749 1
* 17 10910
+ 10751 70
= 10911 10912
* 112 8
+ 148 884
= 10914 10915
all 10916
spec 74 5 1915
spec 10917 10732 10918
spec 10913 266 10919
refl 10907
law 10921
subst 10909 10901 10743 10920 10922
+ 1 10904
= 10905 10924
refl 10902
law 10926
subst 10925 10900 5 5541 10927
subst 10906 10907 10744 10923 10928
* 17 223
+ 10903 70
= 10930 10931
spec 10917 51 10918
spec 10932 10855 10933
subst 10899 10902 10744 10929 10934
refl 10896
law 10936
subst 10898 10890 10744 10935 10937
+ 1 10893
= 10894 10939
= 10892 1
* 1 10855
+ 52 10942
* 5 10859
+ 10900 10944
= 10945 1
+ 1 10942
+ 5 10944
= 10948 8
* 5 10910
+ 10750 59
= 10950 10951
spec 74 1 1915
spec 73 10732 10953
spec 10952 266 10954
refl 10947
law 10956
subst 10949 10942 10863 10955 10957
+ 1 10944
= 10945 10959
spec 53 1 1915
refl 10943
law 10962
subst 10960 52 1 10961 10963
subst 10946 10947 10864 10958 10964
* 5 223
+ 10900 59
= 10966 10967
spec 73 51 10953
spec 10968 10855 10969
subst 10941 10943 10864 10965 10970
refl 10891
law 10972
subst 10940 10889 10864 10971 10973
subst 10895 10896 10865 10938 10974
* 10858 1
+ 59 70
= 10976 10977
spec 80 1 1915
spec 79 5 10979
spec 10978 10856 10980
subst 10862 10891 10865 10975 10981
subst 10862 10865 10747 10888 10982
* 13 9652
* 10858 9683
= 10985 10976
= 9683 1
+ 10855 51
+ 10859 51
= 10989 1
+ 51 266
+ 10732 10991
+ 10749 223
+ 51 10910
= 10993 10994
+ 10788 8
+ 10788 1
+ 5 10997
= 10996 10998
all 10999
spec 34 10732 1915
spec 11000 51 11001
spec 10995 266 11002
+ 10732 1876
+ 10749 2018
= 11005 10910
+ 1 400
= 1695 11007
spec 15 266 1915
spec 11008 51 11009
refl 11004
law 11011
subst 11006 1876 10991 11010 11012
+ 10859 1
+ 10749 1695
= 11014 11015
+ 10788 5
+ 11017 1
= 11018 10996
all 11019
spec 23 10732 1915
spec 11020 266 11021
spec 11016 51 11022
subst 10990 11004 10992 11013 11023
subst 10990 10992 10856 11003 11024
s 10855
= 1 10989
+ 10855 0
s 11028
+ 10859 0
s 11030
= 11031 193
add0 10855
law 11033
refl 11029
law 11035
subst 11032 11028 10855 11034 11036
addS 10855 0
law 11038
subst 10990 11029 11026 11037 11039
refl 10988
law 11041
subst 11027 10988 11026 11040 11042
= 9683 193
= 9682 1
* 2792 266
* 10991 400
= 11047 1
+ 266 10732
spec 11008 10732 11009
+ 10394 10732
* 51 400
+ 11052 10749
+ 1 10749
= 11053 11054
spec 56 266 1915
refl 11051
law 11057
subst 11055 10394 266 11056 11058
* 10991 1
+ 55 4976
= 11060 11061
+ 51 5
* 11063 1
+ 55 59
= 11064 11065
all 11066
spec 80 51 1915
spec 11067 127 11068
spec 11062 266 11069
subst 11048 11051 11049 11059 11070
subst 11048 11049 10855 11050 11071
= 9682 4451
refl 9651
law 11074
subst 11073 425 2792 2814 11075
subst 11045 11046 10855 11072 11076
refl 9652
law 11078
subst 11044 9651 10855 11077 11079
subst 10987 11026 10988 11043 11080
subst 10987 10988 10856 11025 11081
refl 10984
law 11083
subst 10986 9652 10856 11082 11084
= 10711 9688
spec 10241 1 10242
refl 10707
law 11088
subst 11086 8 13 11087 11089
subst 10854 10984 10857 11085 11090
subst 10854 10857 10747 10983 11091
refl 10708
law 11093
subst 10853 10707 10747 11092 11094
subst 10742 10748 10740 10852 11095
subst 10741 10708 10740 11096 11094
+ 10737 10864
+ 6373 127
+ 10751 11099
+ 17 11100
+ 11101 10867
= 11102 1
+ 5585 10736
+ 10733 11104
+ 1 11105
+ 5 11106
+ 693 11100
+ 10750 11108
+ 5 11109
+ 17 11110
= 11111 1
+ 5 11105
+ 1 11113
+ 17 11109
+ 5 11115
= 11116 8
= 11115 1
+ 5 11104
+ 10733 11119
+ 17 11108
+ 10750 11121
= 11122 10769
+ 17 10776
+ 693 25
= 11124 11125
+ 5 113
= 10804 11127
all 11128
spec 34 5 1915
spec 11129 5585 11130
spec 11126 10736 11131
refl 11120
law 11133
subst 11123 11119 10738 11132 11134
+ 17 10769
+ 10750 25
= 11136 11137
spec 11129 10733 11130
spec 11138 11104 11139
subst 11118 11120 10739 11135 11140
refl 11114
law 11142
subst 11117 11113 10739 11141 11143
spec 11129 1 11130
spec 32 11105 11145
subst 11112 11114 10740 11144 11146
+ 10736 10864
+ 5 11148
+ 11100 10867
+ 17 11150
= 11151 25
= 11150 1
+ 5585 10735
+ 10733 11154
+ 1 11155
+ 10734 11156
+ 693 11099
+ 10750 11158
+ 5 11159
+ 10751 11160
= 11161 1
+ 10734 11155
+ 1 11163
+ 10751 11159
+ 5 11165
= 11166 8
= 11165 1
+ 10734 11154
+ 10733 11169
+ 10751 11158
+ 10750 11171
= 11172 10769
+ 10751 10776
+ 10751 1
+ 693 11175
= 11174 11176
+ 10789 1
+ 5 11178
= 10792 11179
all 11180
spec 34 10734 1915
spec 11181 5585 11182
spec 11177 10735 11183
refl 11170
law 11185
subst 11173 11169 11104 11184 11186
+ 10751 10769
+ 10750 11175
= 11188 11189
spec 11181 10733 11182
spec 11190 11154 11191
subst 11168 11170 11105 11187 11192
refl 11164
law 11194
subst 11167 11163 11105 11193 11195
+ 10751 8
+ 5 11175
= 11197 11198
spec 11181 1 11182
spec 11199 11155 11200
subst 11162 11164 11106 11196 11201
+ 10735 10864
+ 10734 11203
+ 11099 10867
+ 10751 11205
= 11206 11175
= 11205 1
+ 5585 112
+ 10733 11209
+ 1 11210
+ 267 11211
+ 693 127
+ 10750 11213
+ 5 11214
+ 6373 11215
= 11216 1
+ 267 11210
+ 1 11218
+ 6373 11214
+ 5 11220
= 11221 8
= 11220 1
+ 267 11209
+ 10733 11224
+ 6373 11213
+ 10750 11226
= 11227 10769
+ 6373 10776
+ 693 10785
= 11229 11230
+ 6629 8
+ 6629 1
+ 5 11233
= 11232 11234
all 11235
spec 34 267 1915
spec 11236 5585 11237
spec 11231 112 11238
refl 11225
law 11240
subst 11228 11224 11154 11239 11241
+ 6373 10769
+ 10750 10785
= 11243 11244
spec 11236 10733 11237
spec 11245 11209 11246
subst 11223 11225 11155 11242 11247
refl 11219
law 11249
subst 11222 11218 11155 11248 11250
+ 6373 8
+ 5 10785
= 11252 11253
spec 11236 1 11237
spec 11254 11210 11255
subst 11217 11219 11156 11251 11256
+ 112 10864
+ 267 11258
+ 127 10867
+ 6373 11260
= 11261 10785
= 11260 1
+ 112 10863
+ 1 11264
+ 127 10866
+ 5 11266
= 11267 8
= 11266 1
+ 112 5585
+ 10733 11270
+ 127 693
+ 10750 11272
= 11273 10769
spec 2520 5585 2521
refl 11271
law 11276
subst 11274 11270 11209 11275 11277
+ 127 10769
+ 10750 128
= 11279 11280
+ 266 8
+ 5 1380
= 11282 11283
all 11284
spec 34 112 1915
spec 11285 10733 11286
spec 11281 5585 11287
subst 11269 11271 11210 11278 11288
refl 11265
law 11290
subst 11268 11264 11210 11289 11291
spec 11285 1 11286
spec 5881 10863 11293
subst 11263 11265 11211 11292 11294
refl 11259
law 11296
subst 11262 11258 11211 11295 11297
+ 11099 1
+ 6373 128
= 11299 11300
+ 6629 5
+ 11302 1
= 11303 11232
all 11304
spec 23 267 1915
spec 11305 112 11306
spec 11301 10864 11307
subst 11208 11259 11212 11298 11308
subst 11208 11212 11156 11257 11309
refl 11204
law 11311
subst 11207 11203 11156 11310 11312
+ 11100 1
+ 10751 11299
= 11314 11315
spec 10794 10735 10795
spec 11316 10864 11317
subst 11153 11204 11157 11313 11318
subst 11153 11157 11106 11202 11319
refl 11149
law 11321
subst 11152 11148 11106 11320 11322
+ 11101 1
+ 17 11314
= 11324 11325
spec 10806 10736 10807
spec 11326 10864 11327
subst 11103 11149 11107 11323 11328
subst 11103 11107 10740 11147 11329
+ 10737 10475
+ 11101 10724
= 11332 11324
= 10724 1
* 10856 1
* 10860 5
= 11336 1
* 10855 1
+ 55 11338
* 10859 5
+ 232 11340
= 11341 1
+ 1 11338
+ 5 11340
= 11344 8
= 11340 1
* 10732 1
+ 11347 4976
* 10749 5
* 400 5
+ 11349 11350
= 11351 1
+ 10733 4976
+ 10750 11350
= 11354 10769
* 400 1
= 11356 4451
spec 66 266 1915
spec 11357 1 11358
refl 11353
law 11360
subst 11355 4976 5585 11359 11361
+ 1 11350
= 11351 11363
= 11349 1
* 127 5585
* 266 693
= 11367 1
* 5760 266
* 267 1
* 5 4976
= 11370 11371
spec 85 127 5756
spec 11372 266 11373
* 4971 266
* 5771 400
= 11376 4451
= 4976 5585
spec 66 127 1915
spec 11378 1 11379
refl 11375
law 11381
subst 11377 4971 5760 11380 11382
= 1 11376
* 11350 1
* 400 59
= 11385 11386
all 11387
spec 86 127 1915
spec 11388 1 11389
spec 5774 266 11390
subst 11384 11375 11366 11391 11382
subst 11368 11375 11369 11383 11392
subst 11368 11369 10733 11374 11393
* 127 4976
* 266 11350
= 11396 4976
refl 11395
law 11398
subst 11397 4976 5585 11359 11399
* 10749 1
* 266 11356
= 11401 11402
spec 11388 266 11389
spec 11403 1 11404
subst 11365 11395 11366 11400 11405
subst 11365 11366 10733 11394 11406
refl 11348
law 11408
subst 11364 11347 10733 11407 11409
subst 11352 11353 10863 11362 11410
* 10859 1
+ 11401 11356
= 11412 11413
* 11017 1
* 10788 1
+ 11416 59
= 11415 11417
all 11418
spec 80 10732 1915
spec 11419 266 11420
spec 11414 1 11421
subst 11346 11348 10863 11411 11422
refl 11343
law 11424
subst 11345 11338 10863 11423 11425
+ 1 11340
= 11341 11427
spec 56 1 1915
refl 11339
law 11430
subst 11428 55 1 11429 11431
subst 11342 11343 10864 11426 11432
* 10860 1
+ 55 11412
= 11434 11435
spec 11067 10855 11068
spec 11436 1 11437
subst 11337 11339 10864 11433 11438
= 10724 64
subst 11440 9652 10856 11082 10727
subst 11334 11335 10864 11439 11441
refl 11331
law 11443
subst 11333 10475 10864 11442 11444
+ 1 10724
= 10730 11446
= 10721 1
= 10721 2519
= 10720 1
= 10720 70
refl 10714
law 11452
subst 11451 9652 10856 11082 11453
subst 11450 10890 10744 10935 11454
refl 10715
law 11456
subst 11449 10714 10744 11455 11457
subst 11448 10772 10737 10810 11458
+ 10715 10475
refl 11460
law 11461
subst 11447 10715 10737 11459 11462
subst 10731 11331 11098 11445 11463
subst 10731 11098 10740 11330 11464
subst 10731 10740 10708 11097 11465
subst 10723 10475 17 10729 11466
subst 10713 10715 400 10719 11467
mp 10709 10710 11468
intro 11469
mp 10706 1915 11470
intro 11471
gen 11472
mp 10700 1915 11473
intro 11474
dne 11475
mp 10697 1915 11476
intro 11477
gen 11478
mp 669 10692 11479
intro 11480
dne 11481
mp 1041 10686 11482
intro 11483
intro 11484
intro 11485
gen 11486
gen 11487
gen 11488
gen 11489
gen 11490
mp 1051 10679 11491
intro 11492
+ 5450 17
* 427 11494
+ 112 11495
= 11496 1
* 1 360
* 17 112
* 1 11499
* 112 112
* 17 11501
* 1 11502
+ 17 11499
+ 5 11504
+ 11503 11505
+ 11500 11506
+ 11498 11507
+ 64 11508
* 5 11494
+ 11510 112
* 11511 425
+ 11512 17
= 1 11513
= 11513 1
+ 11503 11504
+ 11500 11516
+ 11498 11517
+ 64 11518
+ 11519 5
* 5 8010
* 112 127
* 5 11522
* 127 127
* 112 11524
* 5 11525
+ 112 11522
+ 11526 11527
+ 11523 11528
+ 11521 11529
+ 1307 11530
+ 11531 17
= 11532 1
+ 11518 5
+ 64 11534
+ 11530 17
+ 1307 11536
+ 1307 1
= 11537 11538
= 11536 1
+ 11517 5
+ 11498 11541
+ 11529 17
+ 11521 11543
+ 11521 1
= 11544 11545
= 11543 1
+ 11516 5
+ 11500 11548
+ 11528 17
+ 11523 11550
+ 11523 1
= 11551 11552
= 11550 1
+ 11504 5
+ 11503 11555
+ 11527 17
+ 11526 11557
+ 11526 1
= 11558 11559
= 11557 1
+ 5 11499
+ 17 11562
+ 112 25
+ 17 113
= 11564 11565
spec 5882 5 5883
spec 11566 11499 11567
+ 11499 5
+ 17 11569
+ 11522 17
+ 112 11571
= 11572 113
+ 11522 1
+ 1 11522
= 11574 11575
spec 15 11499 1915
spec 11576 5 11577
refl 11570
law 11579
subst 11573 11569 11562 11578 11580
+ 11527 1
+ 112 11574
= 11582 11583
spec 5898 11499 5899
spec 11584 5 11585
subst 11561 11570 11563 11581 11586
subst 11561 11563 11505 11568 11587
refl 11556
law 11589
subst 11560 11555 11505 11588 11590
+ 11528 1
+ 11526 11582
= 11592 11593
* 266 266
* 127 11595
* 17 11596
+ 11597 5
+ 11598 1
+ 11597 8
= 11599 11600
all 11601
spec 23 11503 1915
spec 11602 11504 11603
spec 11594 5 11604
subst 11554 11556 11506 11591 11605
refl 11549
law 11607
subst 11553 11548 11506 11606 11608
+ 11529 1
+ 11523 11592
= 11610 11611
* 17 10732
+ 11613 5
+ 11614 1
+ 11613 8
= 11615 11616
all 11617
spec 23 11500 1915
spec 11618 11516 11619
spec 11612 5 11620
subst 11547 11549 11507 11609 11621
refl 11542
law 11623
subst 11546 11541 11507 11622 11624
+ 11530 1
+ 11521 11610
= 11626 11627
* 17 1219
+ 11629 5
+ 11630 1
+ 11629 8
= 11631 11632
all 11633
spec 23 11498 1915
spec 11634 11517 11635
spec 11628 5 11636
subst 11540 11542 11508 11625 11637
refl 11535
law 11639
subst 11539 11534 11508 11638 11640
+ 11531 1
+ 1307 11626
= 11642 11643
+ 11569 1
+ 11499 8
= 11645 11646
all 11647
spec 23 64 1915
spec 11648 11518 11649
spec 11644 5 11650
subst 11533 11535 11509 11641 11651
= 11513 42
= 11512 1
+ 11500 17
+ 64 11655
* 11656 2517
+ 11523 112
+ 1307 11658
* 11659 2792
= 11660 1
+ 64 11498
+ 11662 11517
+ 1307 11521
+ 11664 1
+ 1307 11545
= 11665 11666
spec 11648 11498 11649
spec 11667 11517 11668
* 64 2517
* 11655 2517
+ 11670 11671
* 1307 2792
* 11658 2792
+ 11673 11674
= 11675 1
+ 11662 11671
+ 11664 11674
= 11678 11665
= 11674 1
+ 11500 11503
+ 11681 11504
+ 11523 11526
+ 11683 1
+ 11523 11559
= 11684 11685
spec 11618 11503 11619
spec 11686 11504 11687
* 11500 2517
* 17 2517
+ 11689 11690
* 11523 2792
* 112 2792
+ 11692 11693
= 11694 1
+ 11681 11690
+ 11683 11693
= 11697 11684
= 11693 1
+ 10903 11499
* 112 51
+ 11701 11522
= 11702 11575
spec 53 17 1915
refl 11700
law 11705
subst 11703 10903 17 11704 11706
* 112 223
+ 11701 884
= 11708 11709
* 127 8
+ 5060 4971
= 11711 11712
all 11713
spec 74 17 1915
spec 11714 51 11715
spec 11710 112 11716
subst 11699 11700 11504 11707 11717
refl 11696
law 11719
subst 11698 11690 11504 11718 11720
+ 1 11693
= 11694 11722
= 11692 1
* 11500 51
* 11500 112
+ 11725 11726
* 11523 51
* 11523 127
+ 11728 11729
= 11730 1
+ 11500 11726
+ 11523 11729
= 11733 11552
= 11729 1
* 11499 112
* 1 11736
* 11522 127
* 5 11738
= 11739 59
* 11522 1
* 112 4971
= 11741 11742
all 5770
spec 86 17 1915
spec 11744 112 11745
spec 11743 112 11746
refl 11737
law 11748
subst 11740 11736 11502 11747 11749
* 11523 1
* 5 11741
= 11751 11752
spec 85 11499 5756
spec 11753 112 11754
subst 11735 11737 11503 11750 11755
refl 11732
law 11757
subst 11734 11726 11503 11756 11758
+ 1 11729
= 11730 11760
spec 53 11500 1915
refl 11727
law 11763
subst 11761 11725 11500 11762 11764
subst 11731 11732 11681 11759 11765
* 11523 223
+ 11728 11751
= 11767 11768
* 11613 8
* 11613 5
* 11613 1
+ 11771 11772
= 11770 11773
all 11774
spec 74 11500 1915
spec 11775 51 11776
spec 11769 112 11777
subst 11724 11727 11681 11766 11778
refl 11691
law 11780
subst 11723 11689 11681 11779 11781
subst 11695 11696 11682 11721 11782
* 11658 1
+ 11751 884
= 11784 11785
* 11614 1
+ 11772 59
= 11787 11788
all 11789
spec 80 11500 1915
spec 11790 17 11791
spec 11786 2517 11792
subst 11680 11691 11682 11783 11793
subst 11680 11682 11517 11688 11794
refl 11677
law 11796
subst 11679 11671 11517 11795 11797
+ 1 11674
= 11675 11799
= 11673 1
* 64 51
* 64 112
+ 11802 11803
* 1307 51
* 1307 127
+ 11805 11806
= 11807 1
+ 64 11803
+ 1307 11806
= 11810 11538
* 1307 1
* 5 70
= 11812 11813
spec 85 5 5756
spec 11814 112 11815
refl 11809
law 11817
subst 11811 11803 11498 11816 11818
+ 1 11806
= 11807 11820
spec 53 64 1915
refl 11804
law 11823
subst 11821 11802 64 11822 11824
subst 11808 11809 11662 11819 11825
* 1307 223
+ 11805 11812
= 11827 11828
* 11499 8
* 11499 5
* 11499 1
+ 11831 11832
= 11830 11833
all 11834
spec 74 64 1915
spec 11835 51 11836
spec 11829 112 11837
subst 11801 11804 11662 11826 11838
refl 11672
law 11840
subst 11800 11670 11662 11839 11841
subst 11676 11677 11663 11798 11842
* 11659 1
+ 11812 11784
= 11844 11845
* 11569 1
+ 11832 59
= 11847 11848
all 11849
spec 80 64 1915
spec 11850 11655 11851
spec 11846 2517 11852
subst 11661 11672 11663 11843 11853
subst 11661 11663 11519 11669 11854
* 11656 334
* 11659 425
= 11857 11844
refl 11856
law 11859
subst 11858 334 2517 2541 11860
* 1 425
= 11512 11862
= 11511 1
+ 64 11500
+ 11865 17
+ 1307 11523
+ 11867 1
+ 1307 11552
= 11868 11869
spec 11648 11500 11649
spec 11870 17 11871
= 11511 5850
= 11510 1
* 1 11562
* 5 25
+ 1307 59
= 11876 11877
spec 73 5 10953
spec 11878 11499 11879
= 11510 59
= 11494 1
= 11494 42
spec 5761 17 5762
refl 1020
law 11885
subst 11883 934 11499 11884 11886
subst 11882 11569 11562 11578 11887
refl 1023
law 11889
subst 11881 1020 11562 11888 11890
subst 11874 11875 11865 11880 11891
refl 1024
law 11893
subst 11873 1023 11865 11892 11894
subst 11864 11866 11656 11872 11895
refl 1025
law 11897
subst 11863 1024 11656 11896 11898
subst 11654 11856 11657 11861 11899
subst 11654 11657 11519 11855 11900
refl 1026
law 11902
subst 11653 1025 11519 11901 11903
subst 11515 11520 11509 11652 11904
subst 11514 1026 11509 11905 11903
+ 11503 11562
+ 11500 11907
+ 11498 11908
+ 64 11909
+ 17 11910
+ 17 11522
+ 11526 11912
+ 11523 11913
+ 11521 11914
+ 1307 11915
+ 112 11916
= 11917 1
+ 17 11909
+ 64 11919
+ 112 11915
+ 1307 11921
= 11922 11538
= 11921 1
+ 17 11908
+ 11498 11925
+ 112 11914
+ 11521 11927
= 11928 11545
= 11927 1
+ 17 11907
+ 11500 11931
+ 112 11913
+ 11523 11933
= 11934 11552
= 11933 1
+ 11503 11563
+ 112 11912
+ 11526 11938
= 11939 11559
refl 11937
law 11941
subst 11940 11563 11505 11568 11942
+ 112 11559
+ 11526 113
= 11944 11945
spec 5882 11503 5883
spec 11946 11562 11947
subst 11936 11937 11506 11943 11948
refl 11932
law 11950
subst 11935 11931 11506 11949 11951
+ 112 11552
+ 11523 113
= 11953 11954
spec 5882 11500 5883
spec 11955 11907 11956
subst 11930 11932 11507 11952 11957
refl 11926
law 11959
subst 11929 11925 11507 11958 11960
+ 112 11545
+ 11521 113
= 11962 11963
spec 5882 11498 5883
spec 11964 11908 11965
subst 11924 11926 11508 11961 11966
refl 11920
law 11968
subst 11923 11919 11508 11967 11969
+ 112 11538
+ 1307 113
= 11971 11972
spec 5882 64 5883
spec 11973 11909 11974
subst 11918 11920 11509 11970 11975
= 11496 113
= 11495 1
+ 1 800
+ 51 11979
* 11980 11562
+ 5 457
+ 51 11982
* 11983 11912
= 11984 1
+ 11498 11681
+ 64 11986
+ 11562 11987
+ 11521 11683
+ 1307 11989
+ 11912 11990
= 11991 1
+ 11503 11499
+ 11500 11993
+ 11498 11994
+ 64 11995
+ 5 11996
+ 11526 11522
+ 11523 11998
+ 11521 11999
+ 1307 12000
+ 17 12001
= 12002 1
+ 5 11995
+ 64 12004
+ 17 12000
+ 1307 12006
= 12007 11538
= 12006 1
+ 5 11994
+ 11498 12010
+ 17 11999
+ 11521 12012
= 12013 11545
= 12012 1
+ 5 11993
+ 11500 12016
+ 17 11998
+ 11523 12018
= 12019 11552
+ 17 11559
+ 11526 25
= 12021 12022
spec 11129 11503 11130
spec 12023 11499 12024
refl 12017
law 12026
subst 12020 12016 11907 12025 12027
+ 17 11552
+ 11523 25
= 12029 12030
spec 11129 11500 11130
spec 12031 11993 12032
subst 12015 12017 11908 12028 12033
refl 12011
law 12035
subst 12014 12010 11908 12034 12036
+ 17 11545
+ 11521 25
= 12038 12039
spec 11129 11498 11130
spec 12040 11994 12041
subst 12009 12011 11909 12037 12042
refl 12005
law 12044
subst 12008 12004 11909 12043 12045
+ 17 11538
+ 1307 25
= 12047 12048
spec 11129 64 11130
spec 12049 11995 12050
subst 12003 12005 11910 12046 12051
+ 11499 11987
+ 5 12053
+ 11522 11990
+ 17 12055
= 12056 25
= 12055 1
+ 11499 11986
+ 64 12059
+ 11522 11989
+ 1307 12061
= 12062 11538
= 12061 1
+ 11499 11681
+ 11498 12065
+ 11522 11683
+ 11521 12067
= 12068 11545
= 12067 1
+ 11499 11503
+ 11500 12071
+ 11522 11526
+ 11523 12073
= 12074 11552
spec 11576 11503 11577
refl 12072
law 12077
subst 12075 12071 11993 12076 12078
+ 11522 11552
+ 11523 11574
= 12080 12081
+ 10732 8
+ 10732 1
+ 5 12084
= 12083 12085
all 12086
spec 34 11499 1915
spec 12087 11500 12088
spec 12082 11503 12089
subst 12070 12072 11994 12079 12090
refl 12066
law 12092
subst 12069 12065 11994 12091 12093
+ 11522 11545
+ 11521 11574
= 12095 12096
spec 12087 11498 12088
spec 12097 11681 12098
subst 12064 12066 11995 12094 12099
refl 12060
law 12101
subst 12063 12059 11995 12100 12102
+ 11522 11538
+ 1307 11574
= 12104 12105
spec 12087 64 12088
spec 12106 11986 12107
subst 12058 12060 11996 12103 12108
refl 12054
law 12110
subst 12057 12053 11996 12109 12111
+ 11912 1
+ 17 11574
= 12113 12114
spec 10806 11499 10807
spec 12115 11987 12116
subst 11992 12054 11997 12112 12117
subst 11992 11997 11910 12052 12118
* 51 11562
* 11979 11562
+ 12120 12121
* 51 11912
* 11982 11912
+ 12123 12124
= 12125 1
+ 11562 12121
+ 11912 12124
= 12128 12113
= 12124 1
+ 11498 11503
+ 11865 12131
+ 11521 11526
+ 11867 12133
= 12134 1
+ 11500 12131
+ 64 12136
+ 11523 12133
+ 1307 12138
= 12139 11538
+ 11523 11545
+ 11521 11552
= 12141 12142
+ 11613 1
+ 5 12144
= 11616 12145
all 12146
spec 34 11500 1915
spec 12147 11498 12148
spec 12143 11503 12149
refl 12137
law 12151
subst 12140 12136 11986 12150 12152
spec 11870 12131 11871
subst 12135 12137 11987 12153 12154
* 800 11562
+ 11875 12156
* 5 11912
* 457 11912
+ 12158 12159
= 12160 1
+ 11865 12156
+ 11867 12159
= 12163 11868
= 12159 1
* 800 5
* 800 11499
+ 12166 12167
* 457 17
* 457 11522
+ 12169 12170
= 12171 1
+ 11498 12167
+ 11521 12170
= 12174 11545
= 12170 1
* 112 11499
* 1 12177
* 127 11522
* 5 12179
= 12180 59
= 12179 1
* 934 112
* 5450 127
= 12184 5760
refl 12183
law 12186
subst 12185 934 11499 11884 12187
= 1 12184
* 5450 1
* 127 884
= 12190 12191
spec 5775 17 5776
spec 12192 112 12193
subst 12189 12183 12177 12194 12187
subst 12182 12183 11736 12188 12195
subst 12182 11736 11502 11747 12196
refl 12178
law 12198
subst 12181 12177 11502 12197 12199
spec 5755 11499 5757
subst 12176 12178 11503 12200 12201
refl 12173
law 12203
subst 12175 12167 11503 12202 12204
+ 1 12170
= 12171 12206
= 12169 1
* 1 148
* 5 146
= 12210 59
spec 5761 5 5762
refl 12209
law 12213
subst 12211 148 360 12212 12214
spec 5755 5 5757
subst 12208 12209 11498 12215 12216
refl 12168
law 12218
subst 12207 12166 11498 12217 12219
subst 12172 12173 12131 12205 12220
* 457 25
+ 12169 5753
= 12222 12223
* 7585 8
* 7585 5
* 7585 1
+ 12226 12227
= 12225 12228
all 12229
spec 74 800 1915
spec 12230 5 12231
spec 12224 11499 12232
subst 12165 12168 12131 12221 12233
refl 12162
law 12235
subst 12164 12156 12131 12234 12236
+ 1 12159
= 12160 12238
refl 12157
law 12240
subst 12239 11875 11865 11880 12241
subst 12161 12162 12132 12237 12242
* 11982 1
+ 59 5753
= 12244 12245
spec 79 800 10979
spec 12246 11562 12247
subst 12130 12157 12132 12243 12248
subst 12130 12132 11987 12155 12249
refl 12127
law 12251
subst 12129 12121 11987 12250 12252
+ 1 12124
= 12125 12254
= 12123 1
* 51 11499
+ 232 12257
* 51 11522
+ 8184 12259
= 12260 1
+ 5 12257
+ 17 12259
= 12263 25
spec 56 11499 1915
refl 12262
law 12266
subst 12264 12257 11499 12265 12267
+ 1 12259
= 12260 12269
spec 56 5 1915
refl 12258
law 12272
subst 12270 232 5 12271 12273
subst 12261 12262 11562 12268 12274
* 51 25
+ 8184 55
= 12276 12277
* 51 8
+ 232 55
= 12279 12280
all 12281
spec 74 51 1915
spec 12282 5 12283
spec 12278 11499 12284
subst 12256 12258 11562 12275 12285
refl 12122
law 12287
subst 12255 12120 11562 12286 12288
subst 12126 12127 11988 12253 12289
* 11983 1
+ 55 12244
= 12291 12292
spec 11067 11979 11068
spec 12293 11562 12294
subst 11985 12122 11988 12290 12295
subst 11985 11988 11910 12119 12296
* 11980 1020
* 11983 11494
= 12299 12291
refl 12298
law 12301
subst 12300 1020 11562 11888 12302
* 1 11494
= 11495 12304
= 427 1
+ 11979 51
+ 11982 51
= 12308 1
+ 51 800
+ 1 12310
+ 5 223
+ 51 8
= 12312 12313
spec 34 1 1915
spec 33 51 12315
spec 12314 800 12316
+ 800 51
+ 1 12318
+ 457 51
+ 5 12320
= 12321 8
+ 1 457
= 7580 12323
spec 15 800 1915
spec 12324 51 12325
refl 12319
law 12327
subst 12322 12318 12310 12326 12328
+ 11982 1
+ 5 7580
= 12330 12331
spec 22 800 10849
spec 12332 51 12333
subst 12309 12319 12311 12329 12334
subst 12309 12311 11980 12317 12335
s 11979
= 1 12308
+ 11979 0
s 12339
+ 11982 0
s 12341
= 12342 193
add0 11979
law 12344
refl 12340
law 12346
subst 12343 12339 11979 12345 12347
addS 11979 0
law 12349
subst 12309 12340 12337 12348 12350
refl 12307
law 12352
subst 12338 12307 12337 12351 12353
= 427 193
= 426 1
* 2517 1
* 2792 5
= 12358 1
+ 55 884
+ 232 5060
= 12361 1
+ 1 884
+ 5 5060
= 12364 8
refl 12363
law 12366
subst 12365 884 800 5763 12367
+ 1 5060
= 12361 12369
refl 12360
law 12371
subst 12370 55 1 11429 12372
subst 12362 12363 11979 12368 12373
* 2792 1
+ 55 4971
= 12375 12376
spec 11067 112 11068
spec 12377 1 12378
subst 12359 12360 11979 12374 12379
= 426 64
refl 618
law 12382
subst 12381 334 2517 2541 12383
subst 12356 12357 11979 12380 12384
refl 1019
law 12386
subst 12355 618 11979 12385 12387
subst 12306 12337 12307 12354 12388
subst 12306 12307 11980 12336 12389
refl 1021
law 12391
subst 12305 1019 11980 12390 12392
subst 11978 12298 11981 12303 12393
subst 11978 11981 11910 12297 12394
refl 1022
law 12396
subst 11977 1021 11910 12395 12397
subst 11497 11911 11509 11976 12398
subst 11497 11509 1026 11906 12399
gen 12400
gen 12401
gen 12402
gen 12403
mp 1031 11493 12404
intro 12405
imp 1000 10268
all 12407
imp 12408 89
all 12409
imp 12410 89
imp 204 12411
all 12412
spec 12412 1 1915
spec 92 1 1915
mp 92 12414 12415
intro 12416
imp 630 10268
all 12418
imp 12419 89
all 12420
imp 12421 89
imp 219 12422
imp 12412 12423
all 12424
= 7 0
imp 12426 89
all 12427
imp 12428 89
imp 12429 1009
all 12430
imp 12431 89
all 12432
imp 12433 89
imp 97 12434
ind 12412
* 6 112
s 12437
* 12438 1
* 252 0
s 12440
= 12439 12441
imp 12442 89
all 12443
imp 12444 89
imp 12429 12445
all 12446
spec 12432 0 1915
imp 97 186
imp 250 12449
spec 3830 0 3831
spec 12450 1 12451
mp 12429 12452 1915
mp 97 12453 3806
mp 180 3825 12454
intro 12455
dne 12456
intro 12457
gen 12458
mp 12447 12448 12459
intro 12460
intro 12461
mp 12435 12436 12462
spec 10205 5 10206
mp 102 12464 10208
mp 219 12465 1915
mp 204 1915 12466
= 7 425
imp 12468 89
all 12469
imp 12470 89
* 9683 17
s 12472
= 10278 12473
imp 12474 89
all 12475
imp 12476 89
imp 12471 12477
all 12478
imp 12479 89
all 12480
imp 12481 89
* 961 5
= 12483 10476
imp 12484 89
all 12485
imp 12486 89
imp 12487 89
all 12488
* 1071 5
= 12490 10488
imp 12491 89
all 12492
imp 12493 89
imp 12494 89
all 12495
imp 12496 89
imp 1465 12497
imp 3431 12498
imp 9681 12499
imp 1639 12500
imp 9264 9731
imp 227 12502
all 12503
* 1148 5
s 10514
= 12505 12506
imp 12507 89
all 12508
imp 12509 89
imp 12510 89
all 12511
imp 12512 89
imp 219 12513
imp 9812 12514
imp 12504 12515
imp 9727 12516
all 12517
= 59 405
imp 12519 89
all 12520
imp 12521 89
imp 564 12522
imp 227 12523
all 12524
* 1180 5
* 8997 1
s 12527
= 12526 12528
imp 12529 89
all 12530
imp 12531 89
imp 12532 89
all 12533
imp 12534 89
imp 219 12535
imp 956 12536
imp 12525 12537
imp 3958 12538
all 12539
all 12540
spec 977 112 1915
spec 12541 17 12542
spec 12518 17 12543
spec 12501 5 12544
mp 945 12545 1915
mp 952 12546 1915
mp 3163 12547 3445
mp 1201 12548 1915
* 10619 17
s 12550
= 10647 12551
imp 12552 89
all 12553
imp 12554 89
imp 2788 12555
all 12556
imp 12557 89
all 12558
imp 12559 89
= 7 750
imp 12561 89
all 12562
imp 12563 89
* 9955 1
* 9986 17
s 12566
= 12565 12567
imp 12568 89
all 12569
imp 12570 89
imp 12564 12571
all 12572
imp 12573 89
all 12574
imp 12575 89
* 127 12551
+ 12577 17
* 10619 12578
s 12579
= 10647 12580
imp 12581 89
all 12582
imp 12583 89
imp 2788 12584
all 12585
* 17 10476
+ 12587 1
spec 12574 12588 1915
* 1180 1
= 12590 5
imp 12591 89
all 12592
imp 12593 89
s 10724
* 10332 12595
* 112 12595
+ 12597 5
* 9683 12598
s 12599
= 1 12580
* 10619 1
s 12602
* 127 12603
+ 12604 1
* 10619 12605
s 12606
* 10621 12603
= 12607 12608
* 9986 1
s 12610
* 5 12611
+ 12612 1
* 9986 12613
s 12614
* 9986 5
s 12616
* 12617 12611
= 12615 12618
all 12619
spec 988 9683 1915
spec 12620 112 12621
spec 12609 5 12622
refl 12600
law 12624
subst 12601 12600 12596 12623 12625
imp 2469 89
* 10621 12551
= 10647 12628
imp 12629 89
all 12630
imp 12631 89
* 9986 266
s 12633
= 12590 12634
imp 12635 89
all 12636
imp 12637 89
* 12634 5
= 12590 12639
imp 12640 89
all 12641
imp 12642 89
imp 12638 12643
= 10571 17
imp 12645 89
all 12646
imp 12647 89
= 10571 69
imp 12649 89
all 12650
imp 12651 89
imp 12648 12652
all 12653
* 193 400
s 12655
spec 895 12656 1915
spec 12654 10332 12657
spec 12644 12595 12658
= 12565 12634
imp 12660 89
all 12661
imp 12662 89
imp 1694 12663
spec 12664 1 1915
spec 210 1 1915
spec 209 127 12666
mp 2788 2790 1915
mp 2782 12667 12668
mp 12627 12669 1915
mp 1379 12665 12670
mp 10651 12659 12671
mp 12632 1915 12672
intro 12673
* 9986 112
s 12675
* 12634 12676
= 12565 12677
imp 12678 89
all 12679
imp 12680 89
subst 2435 1 127 1915 2514
* 750 405
s 12683
* 12684 1
= 12685 5
imp 12686 89
all 12687
imp 12688 89
* 12595 10332
= 1 12628
* 10621 1
* 1 10621
= 12692 12693
spec 66 10332 1915
spec 12694 12595 12695
refl 12596
law 12697
subst 12691 12596 12690 12696 12698
* 8967 1
= 12700 12551
imp 12701 89
all 12702
imp 12703 89
= 12685 12676
imp 12705 89
all 12706
imp 12707 89
* 12676 5
= 12685 12709
imp 12710 89
all 12711
imp 12712 89
imp 12708 12713
* 3975 513
s 12715
* 12716 1
= 12717 17
imp 12718 89
all 12719
imp 12720 89
= 12717 69
imp 12722 89
all 12723
imp 12724 89
imp 12721 12725
all 12726
spec 895 8938 1915
spec 12727 12595 12728
spec 12714 10332 12729
* 8938 17
= 12731 12595
spec 12702 17 1915
mp 12732 12733 1915
intro 12734
mp 12704 12730 12735
subst 12689 12690 12596 12699 12736
subst 12681 127 1 12682 12737
mp 12632 1915 12738
intro 12739
mp 12627 12674 12740
intro 12741
dne 12742
subst 12594 12596 12600 12626 12743
intro 12744
gen 12745
mp 12586 12589 12746
intro 12747
mp 12576 1915 12748
intro 12749
gen 12750
mp 12486 1915 12751
intro 12752
dne 12753
mp 12560 1915 12754
intro 12755
gen 12756
mp 12489 12549 12757
intro 12758
dne 12759
mp 12482 1915 12760
intro 12761
gen 12762
mp 12410 12467 12763
intro 12764
dne 12765
intro 12766
intro 12767
gen 12768
mp 12425 12463 12769
mp 12413 12417 12770
intro 12771
intro 12772
gen 12773
gen 12774
mp 1018 12406 12775
intro 12776
s 148
* 17 12778
+ 12779 5
* 112 12780
s 12781
= 12782 1
* 17 17
* 5 12784
* 1 12785
+ 6599 1307
+ 12786 12787
+ 51 12788
s 934
* 12790 12778
= 1 12791
= 12791 1
+ 51 1307
+ 51 6599
* 12794 12795
+ 51 11499
+ 51 360
* 12797 12798
= 12799 1
+ 12786 1307
+ 12795 12801
* 5 11502
+ 12803 11499
+ 12798 12804
= 12805 1
+ 6599 12801
+ 51 12807
+ 360 12804
+ 51 12809
= 12810 223
+ 12803 1
+ 360 12812
+ 360 1
+ 12803 12814
= 12813 12815
+ 8010 8
+ 8010 1
+ 5 12818
= 12817 12819
all 12820
spec 34 6599 1915
spec 12821 12786 12822
spec 12816 1307 12823
refl 12808
law 12825
subst 12811 12807 12788 12824 12826
+ 12798 1
+ 51 12814
= 12828 12829
+ 11063 1
= 12831 12313
all 12832
spec 23 51 1915
spec 12833 6599 12834
spec 12830 12801 12835
subst 12806 12808 12789 12827 12836
* 51 12795
* 1307 12795
+ 12838 12839
* 51 12798
* 11499 12798
+ 12841 12842
= 12843 1
+ 12795 12839
+ 12798 12842
= 12846 12828
= 12842 1
+ 1307 12786
+ 11499 1
+ 1 11499
= 12850 12851
spec 15 1307 1915
spec 12852 12786 12853
* 1307 6599
+ 11805 12855
* 11499 51
* 11499 360
+ 12857 12858
= 12859 1
+ 1307 12855
+ 11499 12858
= 12862 12850
= 12858 1
* 1 12784
* 5 12865
* 5 11501
* 17 12867
= 12868 1
* 64 12784
spec 11814 12784 11815
* 59 12784
* 69 11501
* 1 11501
= 12873 12874
= 70 6599
spec 66 5 1915
spec 12876 1 12877
refl 12872
law 12879
subst 12875 59 64 12878 12880
= 1 12873
* 148 1
* 112 59
= 12883 12884
all 12885
spec 86 5 1915
spec 12886 1 12887
spec 84 12784 12888
subst 12882 12872 12866 12889 12880
subst 12869 12872 12870 12881 12890
subst 12869 12870 12786 12871 12891
* 17 6599
* 5 12893
* 112 360
* 17 12895
= 12896 70
= 12895 1
* 6599 17
* 360 1
* 5 884
= 12900 12901
spec 85 17 5756
spec 12902 17 12903
* 70 17
* 148 112
= 12906 800
= 884 800
spec 66 17 1915
spec 12908 1 12909
refl 12905
law 12911
subst 12907 70 6599 12910 12912
= 1 12906
spec 11744 1 11745
spec 12885 17 12915
subst 12914 12905 12893 12916 12912
subst 12898 12905 12899 12913 12917
subst 12898 12899 12865 12904 12918
refl 12894
law 12920
subst 12897 12893 12865 12919 12921
* 17 884
= 11832 12923
spec 12886 17 12887
spec 12924 6599 12925
subst 12864 12894 12866 12922 12926
subst 12864 12866 12786 12892 12927
refl 12861
law 12929
subst 12863 12855 12786 12928 12930
+ 1 12858
= 12859 12932
spec 53 1307 1915
refl 12856
law 12935
subst 12933 11805 1307 12934 12936
subst 12860 12861 12849 12931 12937
* 11499 223
+ 12857 11832
= 12939 12940
* 11522 8
* 11522 5
+ 12943 11741
= 12942 12944
all 12945
spec 74 1307 1915
spec 12946 51 12947
spec 12941 6599 12948
subst 12848 12856 12849 12938 12949
subst 12848 12849 12801 12854 12950
refl 12845
law 12952
subst 12847 12839 12801 12951 12953
+ 1 12842
= 12843 12955
= 12841 1
* 51 51
* 51 6599
+ 12958 12959
* 51 360
+ 12958 12961
= 12962 1
+ 51 12959
+ 51 12961
= 12965 223
spec 56 6599 1915
refl 12964
law 12968
subst 12966 12959 6599 12967 12969
+ 1 12961
= 12962 12971
spec 56 51 1915
refl 12960
law 12974
subst 12972 12958 51 12973 12975
subst 12963 12964 12795 12970 12976
* 51 223
+ 12958 55
= 12978 12979
spec 12282 51 12283
spec 12980 6599 12981
subst 12957 12960 12795 12977 12982
refl 12840
law 12984
subst 12956 12838 12795 12983 12985
subst 12844 12845 12802 12954 12986
* 12797 1
+ 55 11832
= 12988 12989
spec 11067 1307 11068
spec 12990 12795 12991
subst 12800 12840 12802 12987 12992
subst 12800 12802 12789 12837 12993
* 12794 979
* 12797 12778
= 12996 12988
= 12778 1
+ 6599 51
+ 1 360
= 12814 13000
spec 15 6599 1915
spec 13001 51 13002
s 6599
+ 360 51
= 1 13005
= 13005 1
+ 6599 0
s 13008
+ 360 0
s 13010
= 13011 193
add0 6599
law 13013
refl 13009
law 13015
subst 13012 13008 6599 13014 13016
addS 6599 0
law 13018
subst 13007 13009 13004 13017 13019
refl 12999
law 13021
subst 13006 12999 13004 13020 13022
= 12778 193
refl 979
law 13025
subst 13024 70 6599 12910 13026
subst 12998 13004 12999 13023 13027
subst 12998 12999 12795 13003 13028
refl 12995
law 13030
subst 12997 979 12795 13029 13031
* 1 12778
= 12791 13033
= 12790 1
+ 1307 51
spec 12852 51 12853
s 1307
+ 11499 51
= 1 13039
= 13039 1
+ 1307 0
s 13042
+ 11499 0
s 13044
= 13045 193
add0 1307
law 13047
refl 13043
law 13049
subst 13046 13042 1307 13048 13050
addS 1307 0
law 13052
subst 13041 13043 13038 13051 13053
refl 13036
law 13055
subst 13040 13036 13038 13054 13056
= 12790 193
spec 12908 5 12909
refl 984
law 13060
subst 13058 69 1307 13059 13061
subst 13035 13038 13036 13057 13062
subst 13035 13036 12794 13037 13063
refl 985
law 13065
subst 13034 984 12794 13064 13066
subst 12793 12995 12796 13032 13067
subst 12793 12796 12789 12994 13068
subst 12792 985 12789 13069 13066
+ 12788 51
+ 360 11499
+ 12803 13072
+ 13073 51
= 13074 1
+ 51 12787
+ 12786 13076
+ 12803 223
+ 51 12812
= 13078 13079
* 17 11525
+ 13081 8
+ 13081 1
+ 5 13083
= 13082 13084
all 13085
spec 34 12786 1915
spec 13086 51 13087
spec 13080 12787 13088
+ 12787 51
+ 12786 13090
+ 13072 51
+ 12803 13092
= 13093 12812
= 13092 1
+ 6599 12794
+ 360 223
= 13097 12829
spec 12821 51 12822
spec 13098 1307 13099
+ 6599 13036
+ 360 13039
= 13102 12814
refl 13101
law 13104
subst 13103 13036 12794 13037 13105
+ 13072 1
+ 360 12850
= 13107 13108
+ 8010 5
+ 13110 1
= 13111 12817
all 13112
spec 23 6599 1915
spec 13113 1307 13114
spec 13109 51 13115
subst 13095 13101 13096 13106 13116
subst 13095 13096 13076 13100 13117
refl 13091
law 13119
subst 13094 13090 13076 13118 13120
+ 13073 1
+ 12803 13107
= 13122 13123
+ 13081 5
+ 13125 1
= 13126 13082
all 13127
spec 23 12786 1915
spec 13128 12787 13129
spec 13124 51 13130
subst 13075 13091 13077 13121 13131
subst 13075 13077 12789 13089 13132
s 12788
= 1 13074
+ 12788 0
s 13136
+ 13073 0
s 13138
= 13139 193
add0 12788
law 13141
refl 13137
law 13143
subst 13140 13136 12788 13142 13144
addS 12788 0
law 13146
subst 13075 13137 13134 13145 13147
refl 13071
law 13149
subst 13135 13071 13134 13148 13150
= 12782 193
= 12781 1
* 1 1307
+ 13154 5
+ 1 13155
* 17 13156
* 5 11499
+ 13158 17
+ 5 13159
* 112 13160
= 13161 1
* 17 13155
+ 70 13163
* 112 13159
+ 148 13165
= 13166 1
+ 6599 13163
+ 360 13165
= 13169 12814
= 13165 1
* 17 13154
+ 13172 69
* 112 13158
+ 13174 934
= 13175 1
+ 12786 69
+ 12803 934
= 13178 12812
refl 13177
law 13180
subst 13179 69 1307 13059 13181
+ 1 934
= 13175 13183
= 13174 1
* 17 1307
* 1 13186
* 5 12177
= 13188 59
= 12177 1
* 1307 17
spec 12924 17 12925
* 69 17
= 12183 800
refl 13193
law 13195
subst 13194 69 1307 13059 13196
= 1 12183
* 934 1
* 112 70
= 13199 13200
spec 11744 5 11745
spec 13201 17 13202
subst 13198 13193 13186 13203 13196
subst 13190 13193 13191 13197 13204
subst 13190 13191 12785 13192 13205
refl 13187
law 13207
subst 13189 13186 12785 13206 13208
* 6599 1307
spec 12902 1307 12903
* 70 1307
* 148 11499
= 13213 11500
refl 13212
law 13215
subst 13214 70 6599 12910 13216
= 1 13213
spec 12885 1307 12915
subst 13218 13212 13172 13219 13216
subst 13185 13212 13210 13217 13220
subst 13185 13210 13187 13211 13221
subst 13185 13187 12786 13209 13222
refl 13173
law 13224
subst 13184 13172 12786 13223 13225
subst 13176 13177 12801 13182 13226
+ 13158 1
* 112 13228
+ 13174 884
= 13229 13230
spec 11714 13154 11715
spec 13231 5 13232
subst 13171 13173 12801 13227 13233
refl 13168
law 13235
subst 13170 13163 12801 13234 13236
+ 1 13165
= 13166 13238
refl 13164
law 13240
subst 13239 70 6599 12910 13241
subst 13167 13168 12807 13237 13242
spec 11714 1 11715
spec 10916 13155 13244
subst 13162 13164 12807 13243 13245
subst 13162 12807 12788 12824 13246
= 12781 884
= 12780 1
+ 13155 1
+ 13159 5
= 13251 1
+ 13154 13
+ 13158 8
+ 5 13228
= 13254 13255
* 17 11522
+ 13257 8
+ 13257 1
+ 5 13259
= 13258 13260
all 13261
spec 34 13154 1915
spec 13262 1 13263
spec 13256 5 13264
+ 13154 8
+ 13158 18
= 13267 13228
refl 13266
law 13269
subst 13268 8 13 11087 13270
+ 13159 1
+ 13158 25
= 13272 13273
+ 13257 5
+ 13275 1
= 13276 13258
all 13277
spec 23 13154 1915
spec 13278 5 13279
spec 13274 1 13280
subst 13252 13266 13253 13271 13281
subst 13252 13253 13156 13265 13282
= 12780 13
= 12779 1
* 5 12795
* 17 12798
= 13287 1
+ 5 13154
spec 10241 13154 10242
* 5 6599
+ 10900 13291
* 17 360
+ 10903 13293
= 13294 1
+ 5 13291
+ 17 13293
= 13297 25
= 13293 1
* 64 17
spec 11814 17 11815
* 59 17
* 69 112
= 13303 800
refl 13302
law 13305
subst 13304 59 64 12878 13306
= 1 13303
spec 84 17 12888
subst 13308 13302 13291 13309 13306
subst 13299 13302 13300 13307 13310
subst 13299 13300 13154 13301 13311
refl 13296
law 13313
subst 13298 13291 13154 13312 13314
+ 1 13293
= 13294 13316
refl 13292
law 13318
subst 13317 10900 5 5541 13319
subst 13295 13296 13289 13315 13320
spec 10932 6599 10933
subst 13288 13292 13289 13321 13322
subst 13288 13289 13155 13290 13323
= 12779 70
refl 980
law 13326
subst 13325 979 12795 13029 13327
subst 13285 13286 13155 13324 13328
refl 981
law 13330
subst 13284 980 13155 13329 13331
subst 13249 13250 13156 13283 13332
refl 982
law 13334
subst 13248 981 13156 13333 13335
subst 13153 13157 12788 13247 13336
refl 983
law 13338
subst 13152 982 12788 13337 13339
subst 12783 13134 13071 13151 13340
subst 12783 13071 12789 13133 13341
subst 12783 12789 985 13070 13342
gen 13343
gen 13344
gen 13345
mp 989 12777 13346
intro 13347
* 8285 5
* 8938 1
s 13350
= 13349 13351
imp 13352 89
all 13353
imp 13354 89
imp 13355 89
all 13356
imp 13357 89
= 58 266
imp 13359 89
all 13360
spec 9680 193 1915
spec 488 1 1915
mp 488 13362 13363
imp 1117 186
imp 2252 13365
spec 3830 17 3831
spec 13366 112 13367
+ 193 5
= 13369 17
spec 998 5 1915
+ 6 17
= 13372 1
+ 51 13
+ 168 5
= 1 13375
= 13375 1
+ 5826 5
= 13378 1
+ 51 18
= 13380 223
refl 12313
law 13382
subst 13381 8 13 11087 13383
+ 5826 1
+ 51 25
= 13385 13386
spec 12833 5 12834
spec 13387 1 13388
subst 13379 12313 13374 13384 13389
= 13375 13
= 168 1
spec 10241 51 10242
= 1 2689
= 2689 1
+ 5 0
s 13396
= 5856 193
add0 5
law 13399
refl 13397
law 13401
subst 13398 13396 5 13400 13402
addS 5 0
law 13404
subst 13395 13397 6 13403 13405
refl 1980
law 13407
subst 13394 1980 6 13406 13408
subst 13392 1980 11063 13393 13409
refl 7
law 13411
subst 13391 6 11063 13410 13412
subst 13377 12831 13374 13390 13413
subst 13376 7 13374 13414 13412
+ 223 5
spec 12833 1 12834
spec 12832 5 13417
= 13372 42
+ 1 51
spec 15 1 1915
spec 14 51 13421
= 1 1980
= 1980 1
+ 1 0
s 13425
= 13397 193
add0 1
law 13428
refl 13426
law 13430
subst 13427 13425 1 13429 13431
addS 1 0
law 13433
subst 13424 13426 193 13432 13434
refl 13420
law 13436
subst 13423 13420 193 13435 13437
subst 2430 13420 223 13422 13438
refl 13369
law 13440
subst 13419 193 223 13439 13441
subst 13373 13416 13374 13418 13442
subst 13373 13374 7 13415 13443
subst 13373 7 17 1915 13444
mp 13370 13371 13445
intro 13446
mp 1000 13368 13447
mp 3415 13448 1915
mp 1465 13364 13449
* 9833 5
s 12700
= 13451 13452
imp 13453 89
all 13454
imp 13455 89
imp 13456 89
all 13457
imp 13458 89
* 8285 1
* 8284 8284
* 8284 13461
s 13462
= 13460 13463
imp 13464 89
all 13465
= 223 8284
imp 13467 89
all 13468
imp 13469 89
spec 932 957 1915
= 223 426
imp 13472 89
all 13473
imp 13474 89
imp 227 13475
imp 10422 13476
spec 818 168 1915
spec 13477 266 13478
mp 7437 13479 10453
mp 9727 13480 1915
mp 13470 13471 13481
* 533 405
s 13483
* 13484 5
s 12685
= 13485 13486
imp 13487 89
all 13488
imp 13489 89
imp 13490 89
all 13491
imp 13492 89
* 425 17
* 425 9832
* 13494 13495
+ 13496 5
* 9833 13497
= 13498 13452
imp 13499 89
all 13500
imp 13501 89
* 334 8284
* 5127 13503
+ 13504 1
spec 13491 13505 1915
* 8285 13505
* 8938 13504
s 13508
= 13507 13509
spec 13500 13504 1915
= 13498 1
* 8285 13504
+ 13513 13460
* 9833 13496
+ 13515 13451
= 13516 1
+ 13513 13463
* 9832 9832
* 9832 13519
s 13520
+ 13515 13521
= 13522 1
* 1070 13504
s 13524
+ 13513 13525
* 8851 13496
s 13527
+ 13515 13528
= 13529 1
+ 8285 1070
* 13531 13504
s 13532
+ 9833 8851
* 13534 13496
s 13535
* 1 13496
s 13537
= 13536 13538
= 1 8967
= 8967 1
+ 334 168
* 13542 400
s 13543
+ 425 334
* 13545 314
s 13546
= 13547 1
+ 8284 1070
s 13549
= 1 13534
+ 9833 1
+ 9832 1
s 13553
= 13552 13554
spec 11 8284 1915
spec 13555 1070 13556
refl 13531
law 13558
subst 13551 13531 13550 13557 13559
= 13547 193
* 13545 1
+ 602 618
= 13562 13563
+ 533 5
* 13565 1
* 533 1
+ 13567 59
= 13566 13568
all 13569
spec 80 334 1915
spec 13570 168 13571
spec 13564 400 13572
refl 13544
law 13574
subst 13561 13543 13549 13573 13575
subst 13548 13550 13531 13560 13576
s 5649
= 8967 13578
+ 334 17
s 13580
= 1 13545
addS 334 17
law 13583
refl 13542
law 13585
subst 13582 13542 13581 13584 13586
= 533 193
+ 425 112
= 1 13589
refl 13580
law 13591
subst 13590 13580 127 1915 13592
subst 13588 127 13580 13593 2816
subst 2794 13581 13542 13587 13594
refl 8938
law 13596
subst 13579 425 13542 13595 13597
subst 13541 13544 13531 13577 13598
subst 13540 8938 13531 13599 13597
refl 13533
law 13601
subst 13539 13531 8938 13600 13602
+ 13513 13524
s 13604
+ 13515 13527
s 13606
= 13607 193
= 1 13535
* 13534 1
* 9833 1
* 8851 1
+ 13611 13612
= 13610 13613
+ 13484 5
* 13615 1
* 13484 1
+ 13617 59
= 13616 13618
all 13619
spec 80 8285 1915
spec 13620 1070 13621
spec 13614 13504 13622
refl 13532
law 13624
subst 13609 13532 13604 13623 13625
refl 13605
law 13627
subst 13608 13604 13532 13626 13628
addS 13513 13524
law 13630
subst 13530 13605 13533 13629 13631
subst 13530 13533 13509 13603 13632
+ 13515 193
= 13522 13634
= 1 13527
= 13527 1
* 168 5127
* 400 13503
* 13638 13639
* 314 13495
* 1 13641
= 13642 13520
* 334 13494
= 1 13644
= 13644 1
* 168 5
* 334 13647
* 334 17
* 425 13649
= 13650 602
refl 13648
law 13652
subst 13651 13647 400 1915 13653
+ 13158 360
+ 1307 13655
+ 5 13656
= 1 13650
= 13650 1
+ 5 1307
* 2517 13660
* 2792 11504
= 13662 1
+ 13660 13655
+ 11504 1
+ 17 12850
= 13665 13666
spec 10806 1307 10807
spec 13667 13655 13668
* 51 13660
* 112 13660
+ 13670 13671
* 51 11504
* 127 11504
+ 13673 13674
= 13675 1
+ 13660 13671
+ 11504 13674
= 13678 13665
= 13674 1
+ 360 13158
+ 1 8010
= 12818 13682
spec 15 360 1915
spec 13683 13158 13684
* 112 1307
+ 148 13686
* 127 11499
+ 146 13688
= 13689 1
+ 360 13686
+ 8010 13688
= 13692 12818
= 13688 1
* 5 934
* 17 5450
= 13696 70
refl 13695
law 13698
subst 13697 934 11499 11884 13699
* 360 17
* 8010 1
* 17 4971
= 13702 13703
spec 12886 112 12887
spec 13704 17 13705
* 148 17
* 146 112
= 13708 800
refl 13707
law 13710
subst 13709 148 360 12212 13711
= 1 13708
* 146 1
* 127 70
= 13714 13715
spec 5775 5 5776
spec 13716 17 13717
subst 13713 13707 13686 13718 13711
subst 13694 13707 13701 13712 13719
subst 13694 13701 13695 13706 13720
subst 13694 13695 13158 13700 13721
refl 13691
law 13723
subst 13693 13686 13158 13722 13724
+ 1 13688
= 13689 13726
refl 13687
law 13728
subst 13727 148 360 12212 13729
subst 13690 13691 13681 13725 13730
* 127 25
+ 146 4971
= 13732 13733
* 266 8
+ 5771 4976
= 13735 13736
all 13737
spec 74 112 1915
spec 13738 5 13739
spec 13734 1307 13740
subst 13680 13687 13681 13731 13741
subst 13680 13681 13655 13685 13742
refl 13677
law 13744
subst 13679 13671 13655 13743 13745
+ 1 13674
= 13675 13747
= 13673 1
* 51 1307
+ 232 13750
+ 8184 12257
= 13752 1
+ 5 13750
+ 17 12257
= 13755 25
spec 56 1307 1915
refl 13754
law 13758
subst 13756 13750 1307 13757 13759
+ 1 12257
= 13752 13761
refl 13751
law 13763
subst 13762 232 5 12271 13764
subst 13753 13754 13660 13760 13765
spec 12278 1307 12284
subst 13749 13751 13660 13766 13767
refl 13672
law 13769
subst 13748 13670 13660 13768 13770
subst 13676 13677 13664 13746 13771
spec 12377 13660 12378
subst 13663 13672 13664 13772 13773
subst 13663 13664 13657 13669 13774
* 2517 13647
* 2792 13649
= 13777 12375
= 13649 1
* 5826 5
* 2517 17
= 13781 1
+ 232 69
+ 8184 934
= 13784 1
+ 5 69
+ 17 934
= 13787 25
refl 13786
law 13789
subst 13788 69 1307 13059 13790
= 13784 13183
refl 13783
law 13793
subst 13792 232 5 12271 13794
subst 13785 13786 13660 13791 13795
= 12357 12360
spec 11067 17 11068
spec 13797 5 13798
subst 13782 13783 13660 13796 13799
= 13649 6599
refl 13647
law 13802
subst 13801 168 5826 5865 13803
subst 13779 13780 13660 13800 13804
refl 13776
law 13806
subst 13778 13647 13660 13805 13807
* 1 13649
= 13650 13809
subst 13810 334 2517 2541 13653
subst 13659 13776 13661 13808 13811
subst 13659 13661 13657 13775 13812
subst 13658 13648 13657 13813 13653
+ 5 360
* 5826 13815
+ 17 8010
* 2517 13817
= 13818 1
+ 1307 13158
+ 13815 13820
+ 11499 13257
+ 13817 13822
= 13823 1
+ 360 13820
+ 5 13825
+ 8010 13822
+ 17 13827
= 13828 25
= 13827 1
+ 1307 13681
+ 8010 13257
+ 11499 13832
= 13833 12850
refl 13831
law 13835
subst 13834 13681 13655 13685 13836
+ 8010 12850
+ 11499 12818
= 13838 13839
+ 1219 8
+ 1219 1
+ 5 13842
= 13841 13843
all 13844
spec 34 360 1915
spec 13845 1307 13846
spec 13840 13158 13847
subst 13830 13831 13656 13837 13848
refl 13826
law 13850
subst 13829 13825 13656 13849 13851
+ 13817 1
+ 17 12818
= 13853 13854
spec 10806 360 10807
spec 13855 13820 13856
subst 13824 13826 13657 13852 13857
* 51 13815
* 17 13815
+ 13859 13860
* 51 13817
* 112 13817
+ 13862 13863
= 13864 1
+ 13815 13860
+ 13817 13863
= 13867 13853
= 13863 1
+ 69 13293
* 112 8010
+ 934 13871
= 13872 1
+ 1307 13293
+ 11499 13871
= 13875 12850
= 13871 1
* 1307 112
spec 12924 112 12925
* 934 127
= 13880 5760
refl 13303
law 13882
subst 13881 69 1307 13059 13883
= 1 13880
spec 13201 112 13202
subst 13885 13303 13293 13886 13883
subst 13877 13303 13878 13884 13887
subst 13877 13878 13158 13879 13888
refl 13874
law 13890
subst 13876 13293 13158 13889 13891
+ 1 13871
= 13872 13893
refl 13870
law 13895
subst 13894 69 1307 13059 13896
subst 13873 13874 13820 13892 13897
* 112 25
+ 934 884
= 13899 13900
spec 11714 5 11715
spec 13901 360 13902
subst 13869 13870 13820 13898 13903
refl 13866
law 13905
subst 13868 13860 13820 13904 13906
+ 1 13863
= 13864 13908
= 13862 1
+ 232 12961
* 51 8010
+ 8184 13912
= 13913 1
+ 5 12961
+ 17 13912
= 13916 25
spec 56 360 1915
refl 13915
law 13919
subst 13917 12961 360 13918 13920
+ 1 13912
= 13913 13922
refl 13911
law 13924
subst 13923 232 5 12271 13925
subst 13914 13915 13815 13921 13926
spec 12278 360 12284
subst 13910 13911 13815 13927 13928
refl 13861
law 13930
subst 13909 13859 13815 13929 13931
subst 13865 13866 13821 13907 13932
spec 13797 13815 13798
subst 13819 13861 13821 13933 13934
subst 13819 13821 13657 13858 13935
* 5826 5127
* 2517 13494
= 13938 12357
= 13494 1
* 2517 5
* 2792 17
= 13942 1
+ 232 148
+ 8184 146
= 13945 1
+ 5 148
+ 17 146
= 13948 25
refl 13947
law 13950
subst 13949 148 360 12212 13951
+ 1 146
= 13945 13953
refl 13944
law 13955
subst 13954 232 5 12271 13956
subst 13946 13947 13815 13952 13957
spec 12377 5 12378
subst 13943 13944 13815 13958 13959
= 13494 6599
refl 5127
law 13962
subst 13961 334 2517 2541 13963
subst 13940 13941 13815 13960 13964
refl 13937
law 13966
subst 13939 5127 13815 13965 13967
* 1 13494
= 13644 13969
refl 13638
law 13971
subst 13970 168 5826 5865 13972
subst 13646 13937 13816 13968 13973
subst 13646 13816 13657 13936 13974
subst 13646 13657 13648 13814 13975
subst 13646 13648 8284 13654 13976
subst 13645 13638 8284 13977 13972
* 9832 1
= 13979 13520
= 1 13641
= 13641 1
* 400 334
* 13983 8284
* 314 425
* 13985 9832
* 1 9832
= 13986 13987
* 314 1
= 13989 5649
spec 66 400 1915
spec 13990 334 13991
refl 13984
law 13993
subst 13988 13983 8284 13992 13994
= 1 13986
* 13985 1
* 314 602
= 13997 13998
* 405 5
* 14000 1
* 405 59
= 14001 14002
all 14003
spec 86 400 1915
spec 14004 334 14005
spec 13999 8284 14006
subst 13996 13984 13639 14007 13994
subst 13982 13984 13461 13995 14008
refl 13639
law 14010
subst 13981 13639 13461 14009 14011
refl 13462
law 14013
subst 13980 13461 13639 14012 14014
subst 13643 8284 13638 13978 14015
* 13494 1
* 8851 14017
* 13644 13989
= 14018 14019
* 8897 59
* 405 1
* 426 14022
= 14021 14023
all 14024
* 533 17
* 14026 59
* 534 70
= 14027 14028
all 14029
all 14030
spec 940 168 1915
spec 14031 400 14032
spec 14025 5127 14033
spec 14020 13503 14034
subst 13637 13640 13462 14016 14035
refl 13524
law 14037
subst 13636 13524 13462 14036 14038
refl 13518
law 14040
subst 13635 13462 13524 14039 14041
subst 13523 13526 13509 13633 14042
+ 13515 1
= 13516 14044
refl 13514
law 14046
subst 14045 13460 13463 1915 14047
subst 13517 13518 13509 14043 14048
+ 13496 1
* 9833 14050
+ 13515 13611
= 14051 14052
* 13484 8
+ 13485 13617
= 14054 14055
all 14056
spec 74 8285 1915
spec 14057 13504 14058
spec 14053 1 14059
subst 13512 13514 13509 14049 14060
mp 13510 13511 14061
intro 14062
mp 13502 13506 14063
intro 14064
mp 13493 1915 14065
intro 14066
gen 14067
mp 13466 13482 14068
intro 14069
dne 14070
mp 13459 1915 14071
intro 14072
gen 14073
mp 13361 13450 14074
intro 14075
dne 14076
mp 13358 1915 14077
intro 14078
gen 14079
mp 218 1915 14080
intro 14081
dne 14082
intro 14083
intro 14084
intro 14085
intro 14086
gen 14087
gen 14088
gen 14089
gen 14090
mp 978 13348 14091
intro 14092
* 5450 69
= 14094 1
* 112 83
* 112 69
* 127 14097
= 14098 1
* 112 11813
* 146 148
= 1 14101
spec 13716 70 13717
refl 936
law 14104
subst 14102 936 14100 14103 14105
= 14098 4971
= 14097 1
* 17 148
= 1 14109
= 14109 1
= 14109 70
refl 11813
law 14113
subst 14112 70 6599 12910 14114
subst 14111 13291 13154 13312 14115
subst 14110 11813 13154 14116 14114
* 17 64
= 13686 1
* 1 69
= 13695 59
refl 14120
law 14122
subst 14121 69 1307 13059 14123
* 6599 5
spec 12902 5 12903
* 70 5
= 13707 6599
refl 14127
law 14129
subst 14128 70 6599 12910 14130
= 1 13707
spec 12885 5 12915
subst 14132 14127 14118 14133 14130
subst 14119 14127 14125 14131 14134
subst 14119 14125 14120 14126 14135
subst 14119 14120 13154 14124 14136
= 14097 884
refl 83
law 14139
subst 14138 59 64 12878 14140
subst 14108 14118 13154 14137 14141
subst 14108 13154 11813 14117 14142
refl 14096
law 14144
subst 14107 83 11813 14143 14145
subst 14099 14100 936 14106 14146
spec 12192 59 12193
subst 14095 14096 936 14147 14148
gen 14149
gen 14150
gen 14151
gen 14152
mp 941 14093 14153
intro 14154
mp 227 6678 1915
* 168 1
* 17 12784
s 14158
= 14157 14159
imp 14160 89
all 14161
imp 14162 89
s 59
* 6 14164
= 14165 927
spec 14161 14164 1915
s 64
* 193 14168
* 1 1
* 1 14170
s 14171
= 14169 14172
* 6 5
s 14174
* 7299 14175
= 14176 1
+ 14170 14171
+ 14170 14178
+ 14170 14179
+ 1 14180
+ 1 14181
+ 1 14182
+ 51 14183
+ 51 14184
* 193 193
* 193 14186
s 14187
* 6 6
* 6 14189
s 14190
= 1 14191
= 14191 1
+ 14184 51
+ 925 926
+ 925 14195
+ 925 14196
+ 5 14197
+ 5 14198
+ 5 14199
+ 51 14200
+ 14201 51
= 14202 1
+ 14183 51
+ 51 14204
+ 14200 51
+ 51 14206
= 14207 223
= 14206 1
+ 51 14182
+ 1 14210
spec 12314 14182 12316
+ 14182 51
+ 1 14213
+ 14199 51
+ 5 14215
= 14216 8
= 14215 1
+ 51 14181
+ 1 14219
spec 12314 14181 12316
+ 14181 51
+ 1 14222
+ 14198 51
+ 5 14224
= 14225 8
= 14224 1
+ 51 14180
+ 1 14228
spec 12314 14180 12316
+ 14180 51
+ 1 14231
+ 14197 51
+ 5 14233
= 14234 8
= 14233 1
+ 51 14179
+ 14170 14237
+ 925 223
+ 925 1
+ 51 14240
= 14239 14241
+ 12784 8
+ 12784 1
+ 5 14244
= 14243 14245
all 14246
spec 34 14170 1915
spec 14247 51 14248
spec 14242 14179 14249
+ 14179 51
+ 14170 14251
+ 14196 51
+ 925 14253
= 14254 14240
= 14253 1
+ 51 14178
+ 14170 14257
spec 14242 14178 14249
+ 14178 51
+ 14170 14260
+ 14195 51
+ 925 14262
= 14263 14240
= 14262 1
+ 51 14171
+ 14170 14266
spec 14242 14171 14249
+ 14171 51
+ 14170 14269
+ 926 51
+ 925 14271
= 14272 14240
+ 926 1
+ 1 926
= 14274 14275
spec 15 14171 1915
spec 14276 51 14277
refl 14270
law 14279
subst 14273 14269 14266 14278 14280
+ 14195 1
+ 925 14274
= 14282 14283
+ 12784 5
+ 14285 1
= 14286 14243
all 14287
spec 23 14170 1915
spec 14288 14171 14289
spec 14284 51 14290
subst 14265 14270 14267 14281 14291
subst 14265 14267 14257 14268 14292
refl 14261
law 14294
subst 14264 14260 14257 14293 14295
+ 14196 1
+ 925 14282
= 14297 14298
spec 14288 14178 14289
spec 14299 51 14300
subst 14256 14261 14258 14296 14301
subst 14256 14258 14237 14259 14302
refl 14252
law 14304
subst 14255 14251 14237 14303 14305
+ 14197 1
+ 925 14297
= 14307 14308
spec 14288 14179 14289
spec 14309 51 14310
subst 14236 14252 14238 14306 14311
subst 14236 14238 14228 14250 14312
refl 14232
law 14314
subst 14235 14231 14228 14313 14315
+ 14198 1
+ 5 14307
= 14317 14318
spec 22 14180 10849
spec 14319 51 14320
subst 14227 14232 14229 14316 14321
subst 14227 14229 14219 14230 14322
refl 14223
law 14324
subst 14226 14222 14219 14323 14325
+ 14199 1
+ 5 14317
= 14327 14328
spec 22 14181 10849
spec 14329 51 14330
subst 14218 14223 14220 14326 14331
subst 14218 14220 14210 14221 14332
refl 14214
law 14334
subst 14217 14213 14210 14333 14335
+ 14200 1
+ 5 14327
= 14337 14338
spec 22 14182 10849
spec 14339 51 14340
subst 14209 14214 14211 14336 14341
subst 14209 14211 14184 14212 14342
refl 14205
law 14344
subst 14208 14204 14184 14343 14345
+ 14201 1
+ 51 14337
= 14347 14348
spec 12833 14183 12834
spec 14349 51 14350
subst 14203 14205 14185 14346 14351
s 14184
= 1 14202
+ 14184 0
s 14355
+ 14201 0
s 14357
= 14358 193
add0 14184
law 14360
refl 14356
law 14362
subst 14359 14355 14184 14361 14363
addS 14184 0
law 14365
subst 14203 14356 14353 14364 14366
refl 14194
law 14368
subst 14354 14194 14353 14367 14369
= 14191 193
= 14190 1
+ 1 14170
+ 1 14373
+ 51 14374
* 223 14375
+ 5 925
+ 5 14377
+ 51 14378
* 11063 14379
= 14380 1
+ 1 14179
+ 14375 14382
+ 5 14196
+ 14379 14384
= 14385 1
+ 14374 14382
+ 51 14387
+ 14378 14384
+ 51 14389
= 14390 223
= 14389 1
+ 14373 14382
+ 1 14393
+ 14377 14384
+ 5 14395
= 14396 8
= 14395 1
+ 14170 14382
+ 1 14399
+ 925 14384
+ 5 14401
= 14402 8
+ 925 8
+ 5 14240
= 14404 14405
spec 14247 1 14248
spec 14406 14179 14407
refl 14400
law 14409
subst 14403 14399 14181 14408 14410
+ 14377 1
= 14412 14405
spec 22 14170 10849
spec 14413 14382 14414
subst 14398 14400 14182 14411 14415
refl 14394
law 14417
subst 14397 14393 14182 14416 14418
+ 14378 1
+ 5 14412
= 14420 14421
spec 22 14373 10849
spec 14422 14382 14423
subst 14392 14394 14183 14419 14424
refl 14388
law 14426
subst 14391 14387 14183 14425 14427
+ 14379 1
+ 51 14420
= 14429 14430
spec 12833 14374 12834
spec 14431 14382 14432
subst 14386 14388 14184 14428 14433
* 51 14375
* 1 14375
+ 14435 14436
* 51 14379
* 5 14379
+ 14438 14439
= 14440 1
+ 14375 14436
+ 14379 14439
= 14443 14429
= 14439 1
* 1 14374
+ 52 14446
* 5 14378
+ 10900 14448
= 14449 1
+ 1 14446
+ 5 14448
= 14452 8
= 14448 1
* 1 14373
+ 14170 14455
* 5 14377
+ 925 14457
= 14458 14240
* 5 8
+ 925 59
= 14460 14461
spec 73 1 10953
spec 14462 14170 14463
refl 14456
law 14465
subst 14459 14455 14178 14464 14466
spec 14462 14373 14463
subst 14454 14456 14179 14467 14468
refl 14451
law 14470
subst 14453 14446 14179 14469 14471
+ 1 14448
= 14449 14473
refl 14447
law 14475
subst 14474 52 1 10961 14476
subst 14450 14451 14382 14472 14477
spec 10968 14374 10969
subst 14445 14447 14382 14478 14479
refl 14442
law 14481
subst 14444 14436 14382 14480 14482
+ 1 14439
= 14440 14484
= 14438 1
* 51 14374
+ 12958 14487
* 51 14378
+ 12958 14489
= 14490 1
+ 51 14487
+ 51 14489
= 14493 223
= 14489 1
* 51 14373
+ 55 14496
* 51 14377
+ 232 14498
= 14499 1
+ 1 14496
+ 5 14498
= 14502 8
= 14498 1
* 51 14170
+ 55 14505
* 51 925
+ 232 14507
= 14508 1
+ 1 14505
+ 5 14507
= 14511 8
spec 56 14170 1915
refl 14510
law 14514
subst 14512 14505 14170 14513 14515
+ 1 14507
= 14508 14517
refl 14506
law 14519
subst 14518 55 1 11429 14520
subst 14509 14510 14373 14516 14521
spec 12282 1 12283
spec 12281 14170 14523
subst 14504 14506 14373 14522 14524
refl 14501
law 14526
subst 14503 14496 14373 14525 14527
+ 1 14498
= 14499 14529
refl 14497
law 14531
subst 14530 55 1 11429 14532
subst 14500 14501 14374 14528 14533
spec 12281 14373 14523
subst 14495 14497 14374 14534 14535
refl 14492
law 14537
subst 14494 14487 14374 14536 14538
+ 1 14489
= 14490 14540
refl 14488
law 14542
subst 14541 12958 51 12973 14543
subst 14491 14492 14375 14539 14544
spec 12980 14374 12981
subst 14486 14488 14375 14545 14546
refl 14437
law 14548
subst 14485 14435 14375 14547 14549
subst 14441 14442 14383 14483 14550
spec 11067 1 11068
spec 11066 14375 14552
subst 14381 14437 14383 14551 14553
subst 14381 14383 14184 14434 14554
* 223 14186
* 11063 14189
= 14557 11064
= 14189 1
* 223 223
* 11063 11063
= 14561 1
+ 223 14373
spec 12832 14373 13417
* 1 223
+ 12978 14565
* 51 11063
* 5 11063
+ 14567 14568
= 14569 1
+ 223 14565
+ 11063 14568
= 14572 12831
= 14568 1
+ 52 14170
+ 10900 925
+ 1 925
= 14576 14577
refl 14575
law 14579
subst 14578 52 1 10961 14580
spec 10968 1 10969
subst 14574 14575 14373 14581 14582
refl 14571
law 14584
subst 14573 14565 14373 14583 14585
+ 1 14568
= 14569 14587
= 14567 1
+ 12958 232
= 14590 1
+ 51 55
+ 51 232
= 14593 223
refl 14592
law 14595
subst 14594 55 1 11429 14596
+ 1 232
= 14590 14598
refl 12979
law 14600
subst 14599 12958 51 12973 14601
subst 14591 14592 223 14597 14602
spec 12980 1 12981
subst 14589 12979 223 14603 14604
refl 14566
law 14606
subst 14588 12978 223 14605 14607
subst 14570 14571 14563 14586 14608
spec 11066 223 14552
subst 14562 14566 14563 14609 14610
subst 14562 14563 14375 14564 14611
* 223 193
* 11063 6
= 14614 11064
refl 14613
law 14616
subst 14615 193 223 13439 14617
* 1 6
= 14189 14619
refl 14186
law 14621
subst 14620 193 223 13439 14622
subst 14559 14613 14560 14618 14623
subst 14559 14560 14375 14612 14624
refl 14556
law 14626
subst 14558 14186 14375 14625 14627
* 1 14189
= 14190 14629
refl 14187
law 14631
subst 14630 193 223 13439 14632
subst 14372 14556 14376 14628 14633
subst 14372 14376 14184 14555 14634
refl 14188
law 14636
subst 14371 14187 14184 14635 14637
subst 14193 14353 14194 14370 14638
subst 14193 14194 14185 14352 14639
subst 14192 14188 14185 14640 14637
+ 51 223
+ 51 14373
* 14642 14643
+ 51 11063
+ 51 14377
* 14645 14646
= 14647 1
+ 1 14382
+ 51 14649
+ 14643 14650
+ 5 14384
+ 51 14652
+ 14646 14653
= 14654 1
+ 14373 14650
+ 51 14656
+ 14377 14653
+ 51 14658
= 14659 223
= 14658 1
+ 14170 14650
+ 1 14662
+ 925 14653
+ 5 14664
= 14665 8
= 14664 1
+ 14170 14649
+ 51 14668
+ 925 14652
+ 51 14670
= 14671 223
= 14670 1
spec 14406 14382 14407
subst 14673 14400 14182 14411 14674
refl 14669
law 14676
subst 14672 14668 14182 14675 14677
spec 14242 14649 14249
subst 14667 14669 14210 14678 14679
refl 14663
law 14681
subst 14666 14662 14210 14680 14682
spec 14413 14650 14414
subst 14661 14663 14211 14683 14684
subst 14661 14211 14184 14212 14685
refl 14657
law 14687
subst 14660 14656 14184 14686 14688
+ 14646 1
+ 51 14412
= 14690 14691
spec 12833 14373 12834
spec 14692 14650 14693
subst 14655 14657 14185 14689 14694
* 51 14643
* 223 14643
+ 14696 14697
* 51 14646
* 11063 14646
+ 14699 14700
= 14701 1
+ 14643 14697
+ 14646 14700
= 14704 14690
= 14700 1
+ 1 14178
+ 14643 14707
+ 5 14195
+ 14646 14709
= 14710 1
+ 14373 14707
+ 51 14712
+ 14377 14709
+ 51 14714
= 14715 223
= 14714 1
+ 14170 14707
+ 1 14718
+ 925 14709
+ 5 14720
= 14721 8
spec 14406 14178 14407
refl 14719
law 14724
subst 14722 14718 14382 14723 14725
spec 14413 14707 14414
subst 14717 14719 14649 14726 14727
refl 14713
law 14729
subst 14716 14712 14649 14728 14730
spec 14692 14707 14693
subst 14711 14713 14650 14731 14732
* 1 14643
+ 14696 14734
* 5 14646
+ 14699 14736
= 14737 1
+ 14643 14734
+ 14646 14736
= 14740 14690
= 14736 1
+ 52 14455
+ 10900 14457
= 14744 1
+ 1 14455
+ 5 14457
= 14747 8
refl 14746
law 14749
subst 14748 14455 14178 14464 14750
+ 1 14457
= 14744 14752
refl 14743
law 14754
subst 14753 52 1 10961 14755
subst 14745 14746 14707 14751 14756
spec 10968 14373 10969
subst 14742 14743 14707 14757 14758
refl 14739
law 14760
subst 14741 14734 14707 14759 14761
+ 1 14736
= 14737 14763
= 14699 1
+ 12958 14496
+ 12958 14498
= 14767 1
+ 51 14496
+ 51 14498
= 14770 223
refl 14769
law 14772
subst 14771 14496 14373 14525 14773
= 14767 14529
refl 14766
law 14776
subst 14775 12958 51 12973 14777
subst 14768 14769 14643 14774 14778
spec 12980 14373 12981
subst 14765 14766 14643 14779 14780
refl 14735
law 14782
subst 14764 14696 14643 14781 14783
subst 14738 14739 14708 14762 14784
spec 11066 14643 14552
subst 14706 14735 14708 14785 14786
subst 14706 14708 14650 14733 14787
refl 14703
law 14789
subst 14705 14697 14650 14788 14790
+ 1 14700
= 14701 14792
refl 14698
law 14794
subst 14793 14696 14643 14781 14795
subst 14702 14703 14651 14791 14796
* 14645 1
+ 55 11064
= 14798 14799
spec 11067 223 11068
spec 14800 14643 14801
subst 14648 14698 14651 14797 14802
subst 14648 14651 14185 14695 14803
* 193 1
s 14805
* 14642 14806
* 14645 14175
= 14808 14798
= 14175 1
+ 14373 51
+ 14377 51
= 14812 1
+ 51 14170
+ 1 14814
spec 12314 14170 12316
+ 14170 51
+ 1 14817
+ 925 51
+ 5 14819
= 14820 8
= 14240 14577
spec 15 14170 1915
spec 14822 51 14823
refl 14818
law 14825
subst 14821 14817 14814 14824 14826
spec 14413 51 14414
subst 14813 14818 14815 14827 14828
subst 14813 14815 14643 14816 14829
s 14373
= 1 14812
+ 14373 0
s 14833
+ 14377 0
s 14835
= 14836 193
add0 14373
law 14838
refl 14834
law 14840
subst 14837 14833 14373 14839 14841
addS 14373 0
law 14843
subst 14813 14834 14831 14842 14844
refl 14811
law 14846
subst 14832 14811 14831 14845 14847
= 14175 193
= 14174 1
* 223 1
* 11063 5
= 14852 1
+ 55 14170
+ 232 925
= 14855 14577
refl 14854
law 14857
subst 14856 55 1 11429 14858
spec 11066 1 14552
subst 14853 14854 14373 14859 14860
= 14174 64
refl 14805
law 14863
subst 14862 193 223 13439 14864
subst 14850 14851 14373 14861 14865
refl 14806
law 14867
subst 14849 14805 14373 14866 14868
subst 14810 14831 14811 14848 14869
subst 14810 14811 14643 14830 14870
refl 14807
law 14872
subst 14809 14806 14643 14871 14873
* 1 14175
= 14176 14875
s 193
= 7299 1
+ 223 51
+ 11063 51
= 14880 1
+ 51 13420
+ 51 1980
= 14883 223
refl 14882
law 14885
subst 14884 13420 223 13422 14886
spec 12832 51 13417
subst 14881 14882 14642 14887 14888
s 223
= 1 14880
+ 223 0
s 14892
+ 11063 0
s 14894
= 14895 193
add0 223
law 14897
refl 14893
law 14899
subst 14896 14892 223 14898 14900
addS 223 0
law 14902
subst 14881 14893 14890 14901 14903
refl 14879
law 14905
subst 14891 14879 14890 14904 14906
= 7299 193
refl 14877
law 14909
subst 14908 193 223 13439 14910
subst 14878 14890 14879 14907 14911
subst 14878 14879 14642 14889 14912
* 14877 14806
refl 14914
law 14915
subst 14876 14877 14642 14913 14916
subst 14177 14807 14644 14874 14917
subst 14177 14644 14185 14804 14918
subst 14177 14185 14188 14641 14919
subst 14173 193 5 7184 14920
mp 14166 14167 14921
intro 14922
mp 14163 1915 14923
intro 14924
gen 14925
mp 196 14156 14926
intro 14927
dne 14928
intro 14929
gen 14930
mp 933 14155 14931
intro 14932
imp 1263 910
imp 227 14934
all 14935
imp 14936 914
imp 14937 89
imp 14938 89
imp 227 14939
imp 14940 89
imp 14941 89
all 14942
imp 14943 89
imp 922 14944
all 14945
imp 1306 910
imp 227 14947
all 14948
imp 14949 200
imp 14950 89
imp 14951 89
imp 227 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
ind 922
= 59 168
imp 14959 89
all 14960
imp 14961 89
imp 1306 14962
imp 227 14963
all 14964
imp 102 89
imp 14965 14966
imp 14967 89
imp 14968 89
imp 488 14969
imp 14970 89
spec 14955 193 1915
mp 488 1915 13363
spec 4198 1 4199
spec 4197 0 14974
mp 227 14975 1915
mp 1306 14976 1915
mp 1302 7275 14977
intro 14978
dne 14979
intro 14980
intro 14981
gen 14982
mp 14965 1915 14983
mp 102 14984 10208
intro 14985
mp 14968 14973 14986
intro 14987
mp 14971 14972 14988
intro 14989
mp 14957 14958 14990
imp 7442 910
imp 227 14992
all 14993
imp 14994 4398
imp 14995 89
imp 14996 89
imp 227 14997
imp 14998 89
imp 14999 89
all 15000
imp 15001 89
* 5 168
= 223 15003
imp 15004 89
all 15005
imp 15006 89
* 17 334
= 59 15008
imp 15009 89
all 15010
imp 15011 89
imp 1263 15012
imp 227 15013
all 15014
= 113 15003
imp 15016 89
all 15017
imp 15018 89
imp 15019 89
imp 15015 15020
imp 15021 89
imp 15022 89
imp 15007 15023
imp 15024 89
spec 15000 14619 1915
spec 818 1 1915
spec 817 6 15027
mp 227 15028 1915
mp 1259 15029 7476
mp 15007 1915 15030
imp 4213 89
= 70 112
imp 15033 89
all 15034
imp 15035 89
= 70 148
imp 15037 89
all 15038
imp 15039 89
imp 15036 15040
spec 895 1 1915
spec 894 5 15042
spec 15041 168 15043
imp 564 993
imp 227 15045
spec 15046 1 1915
mp 227 15047 1915
spec 897 17 2789
spec 209 168 12666
mp 1263 15050 1915
mp 15032 15051 1915
mp 630 15049 15052
mp 456 15048 15053
mp 910 15044 15054
mp 15012 1915 15055
intro 15056
= 64 15003
spec 15010 5 1915
= 6599 15008
subst 2435 1 168 1915 2514
* 1 334
= 618 15062
spec 66 168 1915
spec 15063 5 15064
subst 15060 168 1 15061 15065
mp 15058 15059 15066
intro 15067
mp 15012 1915 15068
intro 15069
mp 15032 15057 15070
intro 15071
dne 15072
intro 15073
intro 15074
gen 15075
mp 15015 1915 15076
= 8 15003
imp 15078 89
all 15079
imp 15080 89
spec 6509 1 6510
spec 10379 14619 15082
mp 121 15083 1915
spec 905 1 1915
spec 904 6 15085
mp 1259 15086 7476
mp 15081 15084 15087
mp 15019 15077 15088
intro 15089
mp 15022 15031 15090
intro 15091
mp 15025 15026 15092
intro 15093
intro 15094
mp 121 1915 1915
intro 15096
intro 15097
mp 915 1915 15098
intro 15099
dne 15100
mp 121 15095 15101
intro 15102
mp 913 1915 1915
intro 15104
intro 15105
mp 915 1915 15106
intro 15107
dne 15108
mp 913 15103 15109
intro 15110
mp 916 1915 1915
intro 15112
intro 15113
mp 918 1915 15114
intro 15115
dne 15116
mp 916 15111 15117
intro 15118
mp 918 1915 9525
intro 15120
dne 15121
mp 227 15119 15122
intro 15123
mp 919 15124 1915
mp 15002 1915 15125
intro 15126
gen 15127
mp 921 1915 15128
intro 15129
dne 15130
intro 15131
gen 15132
mp 14946 14991 15133
gen 15134
mp 924 14933 15135
intro 15136
+ 10903 1
= 15138 69
imp 15139 89
all 15140
imp 15141 89
= 25 10903
imp 15143 89
all 15144
imp 15145 89
= 113 11701
imp 15147 89
all 15148
imp 15149 89
+ 11701 1
= 15151 5
imp 15152 89
all 15153
imp 15154 89
imp 15155 121
imp 15150 15156
spec 10380 10900 10381
spec 15157 59 15158
= 5 10900
imp 1987 121
spec 110 5 1915
spec 15161 10900 15162
= 1 10903
refl 10900
law 15165
subst 15164 10900 5 5541 15166
mp 15160 15163 15167
mp 15146 15159 15168
= 15151 148
imp 15170 89
all 15171
imp 15172 89
imp 227 15173
imp 3163 15174
= 147 5060
imp 15176 89
all 15177
imp 15178 89
imp 108 15179
imp 3431 15180
all 15181
* 266 17
+ 15183 1
= 15184 148
imp 15185 89
all 15186
imp 15187 89
imp 108 15188
imp 3966 15189
all 15190
all 15191
spec 157 5 1915
spec 15192 5 15193
spec 15182 51 15194
spec 15175 1 15195
mp 3142 15196 3257
mp 227 15197 1915
mp 15142 15169 15198
intro 15199
gen 15200
gen 15201
mp 906 15137 15202
intro 15203
+ 2689 1
= 15205 1980
imp 15206 89
all 15207
imp 15208 89
= 5896 18
imp 15210 89
all 15211
imp 15212 89
imp 15213 3192
all 15214
spec 166 5 1915
spec 15215 1 15216
spec 164 51 15217
= 169 1980
imp 15219 89
all 15220
imp 15221 89
= 15205 168
imp 15223 89
all 15224
imp 15225 89
= 1866 334
imp 15227 89
all 15228
imp 15229 89
= 1866 5
imp 15231 89
all 15232
imp 15233 89
imp 1986 15234
imp 15230 15235
= 2008 17
imp 15237 89
all 15238
imp 15239 89
= 2008 5
imp 15241 89
all 15242
imp 15243 89
imp 108 15244
imp 15240 15245
all 15246
spec 125 1980 1915
spec 15247 6 15248
spec 15236 13420 15249
= 1980 6
imp 13395 15234
spec 110 1980 1915
spec 15252 6 15253
subst 4213 6 11063 13410 4215
subst 13395 11063 6 15255 13393
mp 15251 15254 15256
mp 15226 15250 15257
= 7 1980
imp 15259 89
all 15260
imp 15261 89
= 335 168
imp 15263 89
all 15264
imp 15265 89
imp 186 1986
imp 15266 15267
spec 4309 193 4310
spec 15268 13420 15269
mp 173 15270 1915
= 193 13420
spec 2431 13420 2432
subst 13423 13420 223 13422 13437
subst 2430 223 13420 15274 13439
mp 15272 15273 15275
mp 15262 15271 15276
mp 15222 15258 15277
mp 15209 15218 15278
intro 15279
gen 15280
gen 15281
mp 899 15204 15282
intro 15283
= 4971 934
imp 15285 89
all 15286
imp 15287 89
* 112 64
= 15289 69
spec 15286 64 1915
* 127 1307
= 15292 1
* 884 5
* 5060 17
= 15295 6599
refl 15294
law 15297
subst 15296 884 17 1915 15298
= 1 15295
spec 5770 5 5777
subst 15300 15294 15289 15301 15298
subst 15293 15294 69 15299 15302
mp 15290 15291 15303
intro 15304
mp 15288 1915 15305
intro 15306
gen 15307
mp 887 1915 15308
intro 15309
dne 15310
intro 15311
gen 15312
gen 15313
gen 15314
mp 896 15284 15315
intro 15316
= 7 360
imp 15318 89
all 15319
imp 15320 89
imp 398 507
imp 6232 6693
imp 15323 89
imp 15324 89
all 15325
imp 15326 89
imp 392 15327
imp 497 15328
imp 15329 89
imp 15322 15330
imp 15331 89
imp 15332 89
imp 1658 15333
imp 15334 89
imp 861 15335
imp 204 15336
imp 799 15337
imp 392 15338
imp 497 15339
imp 3297 6746
imp 15341 89
imp 15342 89
all 15343
imp 15344 89
imp 501 15345
imp 1652 15346
imp 15347 89
imp 508 15348
imp 15349 89
imp 15350 89
imp 1766 15351
imp 15352 89
imp 6689 15353
imp 456 15354
imp 1461 15355
imp 501 15356
imp 1652 15357
all 15358
= 565 315
imp 15360 89
all 15361
imp 15362 89
imp 15363 89
imp 564 15364
imp 15365 89
imp 15366 89
imp 2836 15367
imp 15368 89
imp 15369 89
all 15370
imp 15371 89
imp 501 15372
imp 2054 15373
imp 15374 89
imp 508 15375
imp 15376 89
imp 15377 89
imp 2473 15378
imp 15379 89
imp 6712 15380
imp 456 15381
imp 1375 15382
imp 501 15383
imp 2054 15384
all 15385
all 15386
spec 594 17 1915
spec 15387 1 15388
spec 15359 5 15389
spec 15340 1 15390
mp 388 15391 1915
imp 799 227
imp 1461 227
all 15394
spec 837 17 1915
spec 4195 17 4200
mp 4193 15397 4202
mp 388 15398 1915
mp 501 15396 15399
spec 15395 5 15400
spec 15393 1 15401
mp 833 15402 1915
mp 227 15392 15403
mp 833 15404 1915
mp 92 15405 12415
+ 233 1
= 15407 360
imp 15408 89
all 15409
imp 15410 89
= 7 233
imp 15412 89
all 15413
imp 15414 89
= 169 8185
imp 15416 89
all 15417
imp 15418 89
+ 8185 1
= 15420 5
imp 15421 89
all 15422
imp 15423 89
imp 15424 186
imp 15419 15425
s 55
spec 3830 15427 3831
spec 15426 6599 15428
= 193 15427
spec 2431 15427 2432
= 1 233
= 233 1
= 233 193
refl 15427
law 15435
subst 15434 55 1 11429 15436
subst 15433 193 13420 13438 15437
subst 15433 13420 223 13422 15438
subst 15432 15427 223 15439 15436
subst 2430 223 15427 15440 13439
mp 15430 15431 15441
mp 15415 15429 15442
= 6488 360
imp 15444 89
all 15445
imp 15446 89
= 15407 148
imp 15448 89
all 15449
imp 15450 89
= 15420 146
imp 15452 89
all 15453
imp 15454 89
imp 6504 15424
imp 15455 15456
+ 8147 1
= 15458 17
imp 15459 89
all 15460
imp 15461 89
= 15458 5
imp 15463 89
all 15464
imp 15465 89
imp 108 15466
imp 15462 15467
all 15468
spec 125 15427 1915
spec 15469 70 15470
spec 15457 6599 15471
= 15420 5060
imp 15473 89
all 15474
imp 15475 89
imp 108 15476
imp 392 15477
imp 497 15478
= 15420 5771
imp 15480 89
all 15481
imp 15482 89
imp 108 15483
imp 392 15484
imp 1652 15485
all 15486
= 15420 148
imp 15488 89
all 15489
imp 15490 89
imp 108 15491
imp 392 15492
imp 388 15493
all 15494
all 15495
spec 854 51 1915
spec 15496 17 15497
spec 15487 1 15498
spec 15479 1 15499
mp 388 15500 1915
mp 227 15501 15403
mp 92 15502 12415
mp 15451 15472 15503
spec 6534 6599 6535
mp 12876 15505 12910
mp 15447 15504 15506
mp 15411 15443 15507
mp 15321 15406 15508
intro 15509
intro 15510
gen 15511
gen 15512
gen 15513
mp 883 15317 15514
intro 15515
+ 13494 1
= 15517 148
imp 15518 89
all 15519
imp 15520 89
= 844 13494
imp 15522 89
all 15523
imp 15524 89
= 1557 9220
imp 15526 89
all 15527
imp 15528 89
+ 9220 1
= 15530 5
imp 15531 89
all 15532
imp 15533 89
= 1557 5
imp 15535 89
all 15536
imp 15537 89
imp 15534 15538
imp 15529 15539
= 5673 17
imp 15541 89
all 15542
imp 15543 89
= 5673 5
imp 15545 89
all 15546
imp 15547 89
imp 108 15548
imp 15544 15549
all 15550
spec 125 12778 1915
spec 15551 5127 15552
spec 15540 70 15553
+ 146 51
+ 15555 1
= 15556 13494
imp 15557 89
all 15558
imp 15559 89
= 844 15555
imp 15561 89
all 15562
imp 15563 89
+ 1555 51
= 1557 15565
imp 15566 89
all 15567
imp 15568 89
+ 15565 1
= 15570 5
imp 15571 89
all 15572
imp 15573 89
imp 15574 15538
imp 15569 15575
+ 148 51
spec 15551 15577 15552
spec 15576 5127 15578
= 12778 15577
= 843 1
imp 15581 15538
spec 110 12778 1915
spec 15582 15577 15583
= 1 15555
= 15555 1
spec 13683 51 13684
= 15555 13420
refl 15577
law 15589
subst 15588 148 360 12212 15590
subst 15586 13005 12798 15587 15591
subst 15585 15577 12798 15592 15590
s 360
+ 8010 51
= 1 15595
= 15595 1
+ 8010 0
s 15598
= 15599 193
add0 360
law 15601
refl 13011
law 15603
subst 15600 13010 360 15602 15604
addS 360 0
law 15606
subst 15597 13011 15594 15605 15607
refl 13005
law 15609
subst 15596 13005 15594 15608 15610
= 843 193
refl 12778
law 15613
subst 15612 148 360 12212 15614
subst 15581 15594 13005 15611 15615
subst 15581 13005 12798 15587 15616
subst 15581 12798 15577 15593 15617
mp 15580 15584 15618
mp 15564 15579 15619
+ 146 17
+ 15621 1
= 15622 13494
imp 15623 89
all 15624
imp 15625 89
= 15556 15621
imp 15627 89
all 15628
imp 15629 89
+ 1555 112
= 15570 15631
imp 15632 89
all 15633
imp 15634 89
+ 15631 1
= 15636 5
imp 15637 89
all 15638
imp 15639 89
imp 15640 15574
imp 15635 15641
+ 5671 51
+ 15643 1
= 15644 17
imp 15645 89
all 15646
imp 15647 89
= 15644 5
imp 15649 89
all 15650
imp 15651 89
imp 108 15652
imp 15648 15653
all 15654
+ 148 5
spec 125 15577 1915
spec 15655 15656 15657
spec 15642 5127 15658
= 147 146
imp 15660 89
all 15661
imp 15662 89
+ 1555 1
= 15664 1555
imp 15665 89
all 15666
imp 15667 89
+ 1555 5
= 15570 15669
imp 15670 89
all 15671
imp 15672 89
imp 227 15673
imp 15668 15674
+ 5671 1
= 15676 5671
imp 15677 89
all 15678
imp 15679 89
+ 5671 17
+ 15681 1
+ 5671 5
= 15682 15683
imp 15684 89
all 15685
imp 15686 89
imp 108 15687
imp 15680 15688
all 15689
* 314 266
+ 15691 1
= 15692 112
imp 15693 89
all 15694
imp 15695 89
+ 15691 17
+ 15697 1
= 15698 135
imp 15699 89
all 15700
imp 15701 89
imp 108 15702
imp 15696 15703
all 15704
all 15705
spec 144 148 1915
spec 15706 148 15707
spec 15690 51 15708
spec 15675 5 15709
spec 92 148 1915
mp 15663 15710 15711
mp 392 15712 1915
mp 15630 15659 15713
= 15656 5127
= 15621 1
imp 15716 15640
spec 110 15656 1915
spec 15717 5127 15718
= 1 13494
subst 15720 5127 13815 13965 13963
+ 360 5
spec 13683 5 13684
= 15621 42
refl 15656
law 15725
subst 15724 148 360 12212 15726
subst 15716 15722 13815 15723 15727
subst 15716 13815 5127 15721 15728
mp 15715 15719 15729
mp 15626 15714 15730
mp 15560 15620 15731
mp 15525 15554 15732
= 3906 127
imp 15734 89
all 15735
imp 15736 89
= 15530 5060
imp 15738 89
all 15739
imp 15740 89
imp 121 15741
imp 15737 15742
= 3974 266
imp 15744 89
all 15745
imp 15746 89
* 750 17
+ 15748 1
= 15749 5771
imp 15750 89
all 15751
imp 15752 89
imp 108 15753
imp 15747 15754
all 15755
= 8573 112
imp 15757 89
all 15758
imp 15759 89
* 3975 17
+ 15761 1
= 15762 148
imp 15763 89
all 15764
imp 15765 89
imp 108 15766
imp 15760 15767
all 15768
all 15769
spec 157 334 1915
spec 15770 17 15771
spec 15756 5 15772
spec 15743 1 15773
mp 842 15774 1915
mp 108 15775 1915
mp 15521 15733 15776
intro 15777
intro 15778
intro 15779
gen 15780
gen 15781
gen 15782
gen 15783
mp 855 15516 15784
intro 15785
imp 785 227
all 15787
imp 835 15788
all 15789
imp 722 227
all 15791
ind 835
imp 359 723
spec 725 5 1915
spec 15794 1 15795
mp 722 15796 1915
subst 2435 1 51 15797 2514
spec 92 51 1915
subst 227 51 1 15798 15799
intro 15800
gen 15801
mp 15792 15793 15802
= 5 5760
imp 15804 89
imp 6232 15805
imp 15806 89
imp 15807 89
all 15808
imp 15809 89
imp 6173 15810
imp 5591 89
imp 5386 15812
all 15813
spec 810 17 1915
spec 15814 5 15815
spec 15811 1 15816
mp 785 15817 1915
mp 801 1915 1915
intro 15819
intro 15820
mp 803 1915 15821
intro 15822
dne 15823
subst 1859 5 800 15824 3804
spec 817 112 15027
imp 6232 227
spec 15827 1 1915
mp 799 1915 1915
intro 15829
intro 15830
mp 803 1915 15831
intro 15832
dne 15833
mp 799 15828 15834
mp 227 15826 15835
mp 945 15836 1915
subst 227 800 5 15825 15837
mp 392 1915 15838
intro 15839
gen 15840
mp 806 15818 15841
intro 15842
dne 15843
intro 15844
gen 15845
intro 15846
gen 15847
mp 15790 15803 15848
intro 15849
gen 15850
mp 838 15786 15851
intro 15852
+ 12958 1
= 15854 69
imp 15855 89
all 15856
imp 15857 89
= 223 12958
imp 15859 89
all 15860
imp 15861 89
= 15854 5
imp 15863 89
all 15864
imp 15865 89
imp 15866 227
imp 15862 15867
spec 4198 12958 4199
spec 15868 59 15869
= 51 12958
= 51 1
imp 15872 227
spec 110 51 1915
spec 15873 12958 15874
= 1 12958
refl 12958
law 15877
subst 15876 12958 51 12973 15878
mp 15871 15875 15879
mp 15862 15870 15880
= 15854 148
imp 15882 89
all 15883
imp 15884 89
imp 227 15885
imp 501 15886
= 10433 5060
imp 15888 89
all 15889
imp 15890 89
imp 108 15891
imp 945 15892
all 15893
spec 10448 5 10449
spec 15894 51 15895
spec 15887 1 15896
mp 392 15897 1915
mp 227 15898 1915
mp 15858 15881 15899
intro 15900
intro 15901
gen 15902
gen 15903
mp 819 15853 15904
intro 15905
imp 6238 89
= 112 5585
imp 15908 89
imp 6276 15909
imp 15910 89
imp 15911 89
all 15912
imp 15913 89
s 14026
= 7 15915
imp 15916 89
all 15917
imp 15918 89
* 1 15915
+ 15920 5
= 112 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15919 15926
imp 15927 89
imp 15928 89
all 15929
imp 8116 89
all 15931
imp 15932 89
all 15933
spec 748 5 1915
spec 15934 1 15935
spec 746 112 15936
= 127 4451
imp 15938 89
imp 6362 15939
imp 15940 89
imp 15941 89
all 15942
imp 15943 89
spec 15942 1 1915
= 127 239
imp 15946 89
all 15947
imp 15948 89
imp 15949 89
imp 237 15950
imp 15951 89
= 400 258
imp 15953 89
all 15954
imp 15955 89
imp 15956 89
imp 256 15957
imp 15958 89
= 400 521
imp 15960 89
all 15961
imp 15962 89
imp 15963 89
imp 520 15964
imp 15965 89
imp 15959 15966
imp 1597 15967
all 15968
all 15969
= 169 1602
imp 15971 89
all 15972
imp 15973 89
+ 1607 17
= 127 15975
imp 15976 89
all 15977
imp 15978 89
imp 15979 89
imp 15974 15980
imp 15981 89
imp 15982 89
imp 15970 15983
imp 15984 89
imp 15985 89
imp 15952 15986
imp 15987 89
imp 15988 89
all 15989
imp 15990 89
spec 6274 17 1915
= 231 8185
imp 15993 89
all 15994
imp 15995 89
+ 8190 51
= 112 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
* 270 127
s 16005
= 408 16006
imp 16007 89
all 16008
imp 16009 89
* 1 16006
+ 16011 406
= 266 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16010 16017
imp 16018 89
imp 1208 16019
imp 512 16020
all 16021
all 16022
imp 16023 15929
imp 16024 89
imp 16025 89
imp 16004 16026
imp 16027 89
spec 15989 5 1915
mp 16004 1915 1915
= 335 4036
imp 16031 89
all 16032
imp 16033 89
* 1264 266
s 16035
= 516 16036
imp 16037 89
all 16038
imp 16039 89
* 1 16036
+ 16041 514
= 400 16042
imp 16043 89
all 16044
imp 16045 89
imp 16046 89
imp 16040 16047
imp 16048 89
imp 8936 16049
imp 16034 16050
* 270 400
s 16052
= 1348 16053
imp 16054 89
all 16055
imp 16056 89
* 1 16053
+ 16058 1346
= 314 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16057 16064
imp 16065 89
imp 1084 16066
imp 4631 16067
all 16068
spec 16069 5 1915
spec 16051 1 16070
= 2168 3975
imp 16072 89
all 16073
imp 16074 89
imp 3236 1986
imp 9404 16076
spec 4309 400 4310
spec 16077 750 16078
mp 512 16079 1915
spec 102 400 1915
mp 16075 16080 16081
mp 4493 16071 16082
mp 1208 16083 1915
intro 16084
intro 16085
gen 16086
gen 16087
mp 16023 1915 16088
mp 15928 16089 1915
intro 16090
mp 16025 16030 16091
intro 16092
mp 16028 16029 16093
intro 16094
mp 15991 15992 16095
intro 16096
mp 6276 1915 16097
* 4500 17
s 16099
= 695 16100
imp 16101 89
all 16102
imp 16103 89
* 1 16100
+ 16105 693
= 112 16106
imp 16107 89
all 16108
imp 16109 89
imp 16110 89
imp 16104 16111
imp 16112 89
= 565 16100
imp 16114 89
all 16115
imp 16116 89
+ 16105 127
= 112 16118
imp 16119 89
all 16120
imp 16121 89
imp 16122 89
imp 16117 16123
imp 16124 89
* 4567 112
s 16126
= 3906 16127
imp 16128 89
all 16129
imp 16130 89
* 1 16127
+ 16132 266
= 127 16133
imp 16134 89
all 16135
imp 16136 89
imp 16137 89
imp 16131 16138
imp 16139 89
= 7 16127
imp 16141 89
all 16142
imp 16143 89
+ 16132 5
= 127 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16144 16150
imp 16151 89
imp 16152 3025
imp 16140 16153
* 4635 127
s 16155
= 169 16156
imp 16157 89
all 16158
imp 16159 89
* 1 16156
+ 16161 17
= 266 16162
imp 16163 89
all 16164
imp 16165 89
imp 16166 89
imp 16160 16167
imp 16168 89
= 7 16156
imp 16170 89
all 16171
imp 16172 89
+ 16161 5
= 266 16174
imp 16175 89
all 16176
imp 16177 89
imp 16178 89
imp 16173 16179
imp 16180 89
imp 16181 104
imp 16169 16182
all 16183
imp 8936 104
imp 8924 16185
all 16186
all 16187
= 314 666
imp 16189 89
all 16190
imp 16191 89
imp 16192 89
imp 664 16193
imp 16194 89
= 314 678
imp 16196 89
all 16197
imp 16198 89
imp 16199 89
imp 677 16200
imp 16201 89
imp 16202 104
imp 16195 16203
all 16204
all 16205
all 16206
spec 691 17 1915
spec 16207 5 16208
spec 16188 425 16209
spec 16184 112 16210
spec 16154 5585 16211
mp 16125 16212 1915
= 3906 533
imp 16214 89
all 16215
imp 16216 89
= 3974 750
imp 16218 89
all 16219
imp 16220 89
* 750 112
s 16222
= 7 16223
imp 16224 89
all 16225
imp 16226 89
* 1 16223
+ 16228 5
= 127 16229
imp 16230 89
all 16231
imp 16232 89
imp 16233 89
imp 16227 16234
imp 16235 89
= 317 16127
imp 16237 89
all 16238
imp 16239 89
+ 16132 315
= 127 16241
imp 16242 89
all 16243
imp 16244 89
imp 16245 89
imp 16240 16246
imp 16247 89
imp 16236 16248
imp 16221 16249
imp 4493 16020
all 16251
spec 16252 127 1915
spec 16250 1 16253
spec 92 425 1915
mp 16217 16254 16255
mp 15928 16256 1915
mp 16113 16213 16257
mp 15908 16098 16258
intro 16259
mp 15911 15945 16260
intro 16261
mp 15944 1915 16262
intro 16263
gen 16264
mp 15930 15937 16265
intro 16266
dne 16267
intro 16268
mp 773 1915 1915
intro 16270
intro 16271
mp 775 1915 16272
intro 16273
dne 16274
mp 773 16269 16275
intro 16276
mp 757 1915 1915
intro 16278
intro 16279
mp 775 1915 16280
intro 16281
dne 16282
mp 757 16277 16283
intro 16284
mp 776 1915 1915
intro 16286
intro 16287
mp 778 1915 16288
intro 16289
dne 16290
mp 776 16285 16291
intro 16292
mp 778 1915 8826
intro 16294
dne 16295
mp 246 16293 16296
intro 16297
mp 779 16298 1915
mp 15914 1915 16299
intro 16300
gen 16301
mp 781 1915 16302
intro 16303
dne 16304
mp 15907 1915 16305
intro 16306
gen 16307
mp 784 1915 16308
intro 16309
dne 16310
intro 16311
gen 16312
gen 16313
gen 16314
mp 811 15906 16315
intro 16316
imp 653 89
all 16318
+ 1032 5
= 16320 17
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 677 16325
imp 16326 89
imp 16327 89
all 16328
imp 16329 89
* 193 5
spec 737 16331 1915
spec 16330 17 16332
imp 685 89
all 16334
imp 16335 89
spec 16334 1 1915
= 16320 266
imp 16338 89
all 16339
imp 16340 89
imp 16341 89
imp 677 16342
imp 16343 89
imp 16344 685
* 958 1
+ 16346 5
= 16347 400
imp 16348 89
all 16349
imp 16350 89
imp 16351 89
imp 7975 16352
imp 16353 89
imp 16354 7984
all 16355
= 646 314
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 256 16361
imp 16362 89
= 314 258
imp 16364 89
all 16365
imp 16366 89
imp 16367 89
imp 256 16368
imp 16369 89
imp 16363 16370
all 16371
all 16372
spec 742 112 1915
spec 16373 17 16374
spec 16356 5 16375
spec 16345 1 16376
mp 653 16377 1915
mp 265 16337 16378
intro 16379
mp 16336 1915 16380
intro 16381
gen 16382
mp 16319 16333 16383
intro 16384
dne 16385
gen 16386
gen 16387
gen 16388
mp 749 16317 16389
intro 16390
mp 256 1915 1915
intro 16392
intro 16393
mp 652 1915 16394
intro 16395
dne 16396
mp 256 1915 16397
mp 650 1915 1915
intro 16399
intro 16400
mp 652 1915 16401
intro 16402
dne 16403
spec 668 1 1915
= 266 1
+ 10318 17
= 16407 42
= 1032 665
spec 66 252 1915
spec 16409 1 16410
refl 646
law 16412
subst 16408 645 257 16411 16413
= 1 16407
subst 16415 646 127 1915 16413
subst 16406 646 258 16414 16416
mp 259 16405 16417
intro 16418
mp 670 1915 16419
intro 16420
gen 16421
mp 649 16404 16422
intro 16423
dne 16424
mp 262 16398 16425
intro 16426
intro 16427
gen 16428
gen 16429
gen 16430
gen 16431
mp 743 16391 16432
intro 16433
= 631 168
imp 16435 89
all 16436
imp 16437 89
imp 16438 89
imp 630 16439
imp 16440 89
imp 16441 89
all 16442
imp 16443 89
imp 736 16444
all 16445
= 7 168
imp 16447 89
all 16448
imp 16449 89
+ 14157 5
= 16451 0
imp 16452 89
all 16453
imp 16454 89
imp 16455 89
imp 16450 16456
imp 16457 89
imp 16458 89
all 16459
imp 16460 89
ind 736
+ 58 0
= 16463 0
imp 16464 89
all 16465
imp 16466 89
imp 16467 89
imp 488 16468
imp 16469 89
spec 16459 0 1915
* 193 0
+ 16472 0
= 16473 0
spec 16465 0 1915
* 6 0
+ 16476 0
= 16477 1
mul0 193
law 16479
add0 16472
law 16481
subst 16478 16472 0 16480 16482
mp 16474 16475 16483
intro 16484
mp 16467 14973 16485
intro 16486
mp 16470 16471 16487
intro 16488
mp 16461 16462 16489
+ 602 5
= 16491 334
imp 16492 89
all 16493
imp 16494 89
imp 16495 89
imp 12471 16496
imp 16497 89
imp 16498 89
all 16499
imp 16500 89
mp 730 1915 1915
intro 16502
intro 16503
mp 732 1915 16504
intro 16505
dne 16506
+ 13567 5
= 16508 425
imp 16509 89
all 16510
imp 16511 89
imp 16512 89
imp 2788 16513
imp 16514 89
imp 16515 89
all 16516
imp 16517 89
imp 1344 89
= 8224 425
imp 16520 89
all 16521
imp 16522 89
+ 602 168
= 16524 334
imp 16525 89
all 16526
imp 16527 89
imp 16528 89
imp 16523 16529
imp 16530 89
spec 16516 6 1915
imp 13392 89
= 1265 5
imp 16534 89
all 16535
imp 16536 89
imp 16533 16537
imp 1986 16538
spec 210 6 1915
spec 16539 334 16540
mp 9559 16541 1915
mp 16519 16542 1915
mp 16523 1915 16543
+ 618 6
= 16545 168
spec 16526 1 1915
+ 426 168
= 16548 1
s 631
+ 426 17
s 16551
= 16552 193
refl 16550
law 16554
subst 16553 631 17 1915 16555
addS 618 5
law 16557
subst 16549 16550 168 16556 16558
mp 16546 16547 16559
intro 16560
mp 16528 16544 16561
intro 16562
mp 16531 16532 16563
intro 16564
mp 16518 1915 16565
intro 16566
+ 602 0
= 16568 334
imp 16569 89
all 16570
imp 16571 89
imp 16572 89
imp 10422 16573
imp 16574 89
spec 16516 0 1915
spec 488 112 1915
mp 10422 1915 16577
* 334 193
+ 16579 0
= 16580 168
spec 16570 193 1915
* 425 6
+ 16583 0
= 16584 1
+ 618 334
+ 426 425
= 16587 1
+ 64 1
+ 64 168
= 16589 16590
= 1 425
subst 4213 6 334 1915 4215
refl 334
law 16594
subst 16592 334 6 16593 16595
+ 58 6
refl 16597
law 16598
subst 16591 6 334 16596 16599
subst 16588 16545 168 16559 16600
mulS 334 1
law 16602
add0 16579
law 16604
subst 16585 16579 16586 16603 16605
subst 16585 16586 168 16601 16606
mp 16581 16582 16607
intro 16608
mp 16572 16578 16609
intro 16610
mp 16575 16576 16611
intro 16612
mp 16518 1915 16613
intro 16614
mp 16519 16567 16615
intro 16616
dne 16617
mp 16518 1915 16618
intro 16619
gen 16620
mp 729 16507 16621
intro 16622
dne 16623
intro 16624
mp 630 1915 1915
intro 16626
intro 16627
mp 732 1915 16628
intro 16629
dne 16630
mp 630 16625 16631
mp 16501 1915 16632
intro 16633
gen 16634
mp 735 1915 16635
intro 16636
dne 16637
intro 16638
gen 16639
mp 16446 16490 16640
gen 16641
mp 738 16434 16642
intro 16643
= 5 51
= 17 51
= 565 8185
imp 16647 89
all 16648
imp 16649 89
+ 8190 127
= 112 16651
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 16650 16656
imp 16657 89
= 112 1
imp 8198 16659
imp 16658 16660
= 169 8147
imp 16662 89
all 16663
imp 16664 89
+ 8152 17
= 127 16666
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 16665 16671
imp 16672 89
= 7 8147
imp 16674 89
all 16675
imp 16676 89
+ 8152 5
= 127 16678
imp 16679 89
all 16680
imp 16681 89
imp 16682 89
imp 16677 16683
imp 16684 89
imp 16685 104
imp 16673 16686
all 16687
= 400 666
imp 16689 89
all 16690
imp 16691 89
imp 16692 89
imp 664 16693
imp 16694 89
= 400 678
imp 16696 89
all 16697
imp 16698 89
imp 16699 89
imp 677 16700
imp 16701 89
imp 16702 104
imp 16695 16703
all 16704
all 16705
all 16706
spec 691 5 1915
spec 16707 1 16708
spec 689 0 16709
spec 16688 17 16710
spec 16661 51 16711
mp 347 16712 1915
mp 246 16713 1915
intro 16714
mp 347 1915 1915
intro 16716
intro 16717
mp 712 1915 16718
intro 16719
dne 16720
mp 347 16715 16721
intro 16722
mp 711 1915 1915
intro 16724
intro 16725
mp 712 1915 16726
intro 16727
dne 16728
mp 711 16723 16729
intro 16730
mp 713 1915 1915
intro 16732
intro 16733
mp 715 1915 16734
intro 16735
dne 16736
mp 713 16731 16737
intro 16738
mp 715 1915 8826
intro 16740
dne 16741
mp 246 16739 16742
intro 16743
mp 716 16744 1915
mp 16646 1915 16745
intro 16746
gen 16747
mp 718 1915 16748
intro 16749
dne 16750
mp 16645 1915 16751
intro 16752
gen 16753
mp 721 1915 16754
intro 16755
dne 16756
intro 16757
gen 16758
gen 16759
mp 726 16644 16760
intro 16761
+ 1032 17
= 16763 266
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
imp 664 16768
imp 16769 89
+ 10475 112
= 16771 400
imp 16772 89
all 16773
imp 16774 89
imp 16775 89
imp 10299 16776
imp 16777 89
= 7 9652
imp 16779 89
all 16780
imp 16781 89
+ 10475 5
= 16783 400
imp 16784 89
all 16785
imp 16786 89
imp 16787 89
imp 16782 16788
imp 16789 89
imp 16790 1987
imp 16778 16791
+ 10487 17
= 16793 314
imp 16794 89
all 16795
imp 16796 89
imp 16797 89
imp 9687 16798
imp 16799 89
= 7 9683
imp 16801 89
all 16802
imp 16803 89
+ 10487 5
= 16805 314
imp 16806 89
all 16807
imp 16808 89
imp 16809 89
imp 16804 16810
imp 16811 89
imp 16812 104
imp 16800 16813
all 16814
= 619 405
imp 16816 89
all 16817
imp 16818 89
imp 16819 89
imp 617 16820
imp 16821 89
= 631 405
imp 16823 89
all 16824
imp 16825 89
imp 16826 89
imp 630 16827
imp 16828 89
imp 16829 104
imp 16822 16830
all 16831
all 16832
spec 643 127 1915
spec 16833 251 16834
spec 16815 5 16835
spec 16792 1 16836
+ 9657 5
= 400 16838
imp 16839 89
all 16840
imp 16841 89
imp 16842 89
imp 16782 16843
imp 16844 89
imp 16845 16790
+ 10509 5
= 16847 314
imp 16848 89
all 16849
imp 16850 89
imp 16851 89
imp 1075 16852
imp 16853 89
imp 1084 16854
all 16855
= 405 258
imp 16857 89
all 16858
imp 16859 89
imp 16860 89
imp 256 16861
imp 16862 89
= 646 405
imp 16864 89
all 16865
imp 16866 89
imp 16867 89
imp 256 16868
imp 16869 89
imp 16863 16870
all 16871
all 16872
spec 657 127 1915
spec 16873 112 16874
spec 16856 17 16875
spec 16846 5 16876
mp 673 16877 1915
mp 16770 16837 16878
spec 16846 1 16876
mp 685 16880 1915
mp 16344 16879 16881
intro 16882
intro 16883
gen 16884
gen 16885
gen 16886
gen 16887
gen 16888
mp 692 16762 16889
intro 16890
mp 264 1915 16394
intro 16892
dne 16893
mp 256 1915 16894
spec 16765 1 1915
= 16407 1
subst 16897 258 127 10240 16414
mp 647 16896 16898
intro 16899
mp 16767 1915 16900
intro 16901
gen 16902
mp 261 10231 16903
intro 16904
dne 16905
mp 650 16895 16906
intro 16907
intro 16908
gen 16909
gen 16910
gen 16911
gen 16912
mp 658 16891 16913
intro 16914
imp 604 89
all 16916
= 600 16551
= 2519 5850
= 127 112
imp 16919 16920
= 2795 13
= 266 5
imp 16922 16923
all 16924
spec 46 112 1915
spec 16925 17 16926
spec 16921 426 16927
+ 14026 127
= 16929 1
= 400 1
+ 13567 112
+ 14026 112
= 16932 16933
= 335 533
imp 16935 89
all 16936
imp 16937 89
= 565 750
imp 16939 89
all 16940
imp 16941 89
+ 534 112
= 16943 400
+ 13567 127
= 16945 400
imp 16946 204
imp 16944 16947
imp 16942 16948
= 3906 3975
imp 16950 89
all 16951
imp 16952 89
+ 1601 127
= 16954 314
* 750 1
+ 16956 266
= 16957 314
imp 16958 204
imp 16955 16959
imp 16953 16960
all 16961
= 3974 4036
imp 16963 89
all 16964
imp 16965 89
+ 3976 266
= 16967 405
* 3975 1
+ 16969 17
= 16970 405
imp 16971 204
imp 16968 16972
imp 16966 16973
all 16974
all 16975
= 565 4098
imp 16977 89
all 16978
imp 16979 89
+ 4037 112
= 16981 513
* 4036 1
+ 16983 17
= 16984 513
imp 16985 204
imp 16982 16986
imp 16980 16987
all 16988
all 16989
all 16990
= 600 1345
= 603 1345
imp 16993 204
imp 16992 16994
imp 599 16995
all 16996
all 16997
all 16998
all 16999
spec 612 266 1915
spec 17000 127 17001
spec 16991 17 17002
spec 16976 112 17003
spec 16962 1 17004
spec 16949 5 17005
mp 16938 17006 1915
mp 604 17007 1915
mp 601 17008 1915
mp 108 2632 17009
= 3906 750
imp 17011 89
all 17012
imp 17013 89
= 16929 400
= 16932 400
imp 17016 456
imp 17015 17017
imp 17014 17018
= 3974 3975
imp 17020 89
all 17021
imp 17022 89
+ 1601 266
= 17024 314
+ 16956 127
= 17026 314
imp 17027 204
imp 17025 17028
imp 17023 17029
all 17030
= 8573 4036
imp 17032 89
all 17033
imp 17034 89
+ 3976 400
= 17036 405
imp 17037 16972
imp 17035 17038
all 17039
all 17040
spec 16991 112 17002
spec 17041 17 17042
spec 17031 5 17043
spec 17019 1 17044
mp 599 17045 1915
mp 601 17046 1915
mp 604 17047 1915
mp 204 17010 17048
subst 1859 5 1 17049 3804
subst 2435 1 5 17050 2514
refl 16551
law 17052
subst 16934 5 1 17051 17053
= 1 16943
refl 603
law 17056
subst 17055 603 266 1915 17057
subst 16931 603 16551 17054 17058
subst 16930 266 16551 17059 1915
mp 16918 16928 17060
mp 6372 1915 17061
intro 17062
gen 17063
mp 16917 1915 17064
intro 17065
dne 17066
mp 37 1915 17067
intro 17068
gen 17069
mp 622 1915 17070
intro 17071
dne 17072
intro 17073
mp 635 1915 1915
intro 17075
intro 17076
mp 637 1915 17077
intro 17078
dne 17079
mp 635 17074 17080
intro 17081
mp 637 1915 16628
intro 17083
dne 17084
mp 630 17082 17085
intro 17086
mp 638 17087 1915
intro 17088
mp 623 1915 1915
intro 17090
intro 17091
mp 625 1915 17092
intro 17093
dne 17094
mp 623 17089 17095
intro 17096
mp 617 1915 1915
intro 17098
intro 17099
mp 625 1915 17100
intro 17101
dne 17102
mp 617 17097 17103
intro 17104
mp 626 17105 1915
intro 17106
intro 17107
gen 17108
gen 17109
gen 17110
gen 17111
mp 644 16915 17112
intro 17113
s 16929
+ 17115 1
= 17116 16929
imp 17117 89
all 17118
imp 17119 89
spec 181 600 1915
+ 16943 1
= 17122 16929
imp 17123 89
all 17124
imp 17125 89
= 17116 16943
imp 17127 89
all 17128
imp 17129 89
+ 16222 266
s 17131
+ 17132 1
+ 15748 127
= 17133 17134
imp 17135 89
all 17136
imp 17137 89
+ 17134 1
= 17139 5
imp 17140 89
all 17141
imp 17142 89
= 17133 5
imp 17144 89
all 17145
imp 17146 89
imp 17143 17147
imp 17138 17148
* 3975 127
+ 17150 400
s 17151
+ 17152 1
= 17153 17
imp 17154 89
all 17155
imp 17156 89
= 17153 5
imp 17158 89
all 17159
imp 17160 89
imp 108 17161
imp 17157 17162
all 17163
s 600
spec 125 17165 1915
spec 17164 603 17166
spec 17149 600 17167
+ 14026 533
+ 17169 1
= 17170 16943
imp 17171 89
all 17172
imp 17173 89
= 17116 17169
imp 17175 89
all 17176
imp 17177 89
+ 16222 750
= 17133 17179
imp 17180 89
all 17181
imp 17182 89
+ 17179 1
= 17184 5
imp 17185 89
all 17186
imp 17187 89
imp 17188 17147
imp 17183 17189
spec 17164 16587 17166
spec 17190 603 17191
+ 14026 425
+ 17193 1
= 17194 17169
imp 17195 89
all 17196
imp 17197 89
= 17116 17193
imp 17199 89
all 17200
imp 17201 89
+ 16222 533
= 17133 17203
imp 17204 89
all 17205
imp 17206 89
+ 17203 1
= 17208 5
imp 17209 89
all 17210
imp 17211 89
imp 17212 17147
imp 17207 17213
+ 426 334
spec 17164 17215 17166
spec 17214 16587 17216
= 17165 17215
= 17115 1
imp 17219 17147
spec 110 17165 1915
spec 17220 17215 17221
= 1 17193
addS 426 112
law 17224
refl 17215
law 17226
subst 17223 17215 17165 17225 17227
mp 17218 17222 17228
mp 17202 17217 17229
+ 14026 1
= 17231 14026
imp 17232 89
all 17233
imp 17234 89
+ 16222 1
= 17236 16222
imp 17237 89
all 17238
imp 17239 89
+ 16222 5
= 17208 17241
imp 17242 89
all 17243
imp 17244 89
imp 3914 17245
imp 17240 17246
+ 17150 1
= 17248 17150
imp 17249 89
all 17250
imp 17251 89
+ 17150 17
+ 17253 1
+ 17150 5
= 17254 17255
imp 17256 89
all 17257
imp 17258 89
imp 108 17259
imp 17252 17260
all 17261
+ 8687 1
= 17263 112
imp 17264 89
all 17265
imp 17266 89
+ 8687 17
+ 17268 1
= 17269 135
imp 17270 89
all 17271
imp 17272 89
imp 108 17273
imp 17267 17274
all 17275
all 17276
spec 144 426 1915
spec 17277 426 17278
spec 17262 334 17279
spec 17247 425 17280
spec 92 426 1915
mp 17235 17281 17282
mp 599 17283 1915
mp 17198 17230 17284
mp 17178 17192 17285
+ 534 1
= 17287 16943
imp 17288 89
all 17289
imp 17290 89
= 17170 534
imp 17292 89
all 17293
imp 17294 89
= 17184 15748
imp 17296 89
all 17297
imp 17298 89
= 15749 5
imp 17300 89
all 17301
imp 17302 89
imp 17303 17188
imp 17299 17304
+ 17150 3975
+ 17306 1
= 17307 17
imp 17308 89
all 17309
imp 17310 89
= 17307 5
imp 17312 89
all 17313
imp 17314 89
imp 108 17315
imp 17311 17316
all 17317
spec 125 16587 1915
spec 17318 602 17319
spec 17305 603 17320
* 533 168
+ 17322 1
= 17323 534
imp 17324 89
all 17325
imp 17326 89
= 17170 17322
imp 17328 89
all 17329
imp 17330 89
* 750 334
= 17184 17332
imp 17333 89
all 17334
imp 17335 89
+ 17332 1
= 17337 5
imp 17338 89
all 17339
imp 17340 89
imp 17341 17188
imp 17336 17342
spec 17318 16583 17319
spec 17343 602 17344
= 16587 16583
= 17169 1
imp 17347 17188
spec 110 16587 1915
spec 17348 16583 17349
= 1 17322
mulS 425 5
law 17352
refl 16583
law 17354
subst 17351 16583 16587 17353 17355
mp 17346 17350 17356
mp 17331 17345 17357
= 17337 1601
imp 17359 89
all 17360
imp 17361 89
imp 1986 17362
imp 16221 17363
= 8573 3975
imp 17365 89
all 17366
imp 17367 89
= 15762 3976
imp 17369 89
all 17370
imp 17371 89
imp 108 17372
imp 17368 17373
all 17374
= 8586 112
imp 17376 89
all 17377
imp 17378 89
* 4036 17
+ 17380 1
= 17381 148
imp 17382 89
all 17383
imp 17384 89
imp 108 17385
imp 17379 17386
all 17387
all 17388
spec 157 425 1915
spec 17389 425 17390
spec 17375 6 17391
spec 17364 1 17392
mp 16217 17393 16255
mp 186 17394 1915
mp 17327 17358 17395
mp 17295 17321 17396
= 603 603
spec 17289 17 1915
mp 17398 17399 17057
intro 17400
mp 17291 17397 17401
mp 17174 17286 17402
mp 17130 17168 17403
= 603 600
= 16943 1
imp 17406 17143
spec 110 603 1915
spec 17407 600 17408
= 1 16929
refl 600
law 17411
subst 17410 600 266 1915 17412
subst 17406 266 600 17413 1915
mp 17405 17409 17414
mp 17126 17404 17415
mp 17120 17121 17416
intro 17417
imp 204 89
spec 220 5 6981
mp 17419 17420 1915
mp 186 17418 17421
intro 17422
dne 17423
intro 17424
intro 17425
intro 17426
gen 17427
gen 17428
gen 17429
gen 17430
gen 17431
gen 17432
mp 613 17114 17433
intro 17434
mp 506 1915 7109
= 113 0
imp 17437 89
all 17438
imp 17439 89
imp 1117 227
imp 945 17441
spec 4198 17 4199
spec 17442 0 17443
mp 501 17444 1915
imp 16659 1117
spec 110 17 1915
spec 17446 0 17447
mp 507 17448 1915
mp 17440 17445 17449
mp 1302 7275 17450
intro 17451
dne 17452
intro 17453
mp 508 1915 17454
spec 576 1 1915
mp 461 6937 1915
intro 17457
mp 464 7137 17458
intro 17459
mp 467 17456 17460
intro 17461
intro 17462
intro 17463
mp 580 17455 17464
intro 17465
mp 583 17436 17466
intro 17467
intro 17468
intro 17469
intro 17470
intro 17471
intro 17472
gen 17473
gen 17474
gen 17475
gen 17476
mp 595 17435 17477
intro 17478
mp 186 1915 17421
intro 17480
dne 17481
intro 17482
gen 17483
gen 17484
mp 493 17479 17485
intro 17486
imp 97 488
spec 175 0 1915
spec 17488 1 17489
mp 97 17490 3806
gen 17491
mp 489 17487 17492
intro 17493
mp 475 1915 1915
intro 17495
intro 17496
mp 477 1915 17497
intro 17498
dne 17499
mp 472 1915 1915
intro 17501
intro 17502
mp 474 17500 17503
intro 17504
dne 17505
mp 388 17506 1915
mp 392 17507 1915
intro 17508
intro 17509
intro 17510
gen 17511
gen 17512
gen 17513
mp 484 17494 17514
intro 17515
imp 711 290
imp 17517 89
imp 17518 89
imp 246 17519
imp 17520 89
imp 17521 89
all 17522
imp 17523 89
imp 17524 89
all 17525
imp 17526 89
= 7 8184
imp 17528 89
all 17529
imp 17530 89
imp 17531 89
imp 227 17532
imp 17533 89
imp 17534 89
imp 17527 17535
imp 17536 89
spec 371 51 1915
spec 301 5 1915
mp 17527 1915 17539
= 1 8184
refl 232
law 17542
subst 17541 232 5 12271 17543
subst 186 5 232 17544 1915
mp 17531 9523 17545
intro 17546
mp 17534 17540 17547
intro 17548
mp 17537 17538 17549
intro 17550
intro 17551
intro 17552
mp 375 7264 17553
intro 17554
mp 378 7051 17555
intro 17556
intro 17557
gen 17558
gen 17559
mp 384 17516 17560
intro 17561
= 51 239
imp 17563 89
all 17564
imp 17565 89
imp 17566 89
imp 237 17567
imp 17568 89
= 51 258
imp 17570 89
all 17571
imp 17572 89
imp 17573 89
imp 256 17574
imp 17575 89
s 457
+ 17577 1
= 17578 272
imp 17579 89
all 17580
imp 17581 89
+ 277 457
= 51 17583
imp 17584 89
all 17585
imp 17586 89
imp 17587 89
imp 17582 17588
imp 17589 89
imp 17576 17590
imp 250 17591
all 17592
all 17593
imp 17569 89
imp 17594 17595
imp 17596 89
imp 17597 89
imp 17569 17598
imp 17599 89
imp 17600 89
all 17601
imp 17602 89
spec 299 51 1915
s 12958
= 231 17605
imp 17606 89
all 17607
imp 17608 89
* 1 17605
+ 17610 51
= 51 17611
imp 17612 89
all 17613
imp 17614 89
imp 17615 89
imp 17609 17616
imp 17617 89
* 168 51
s 17619
= 7 17620
imp 17621 89
all 17622
imp 17623 89
* 1 17620
+ 17625 5
= 51 17626
imp 17627 89
all 17628
imp 17629 89
imp 17630 89
imp 17624 17631
imp 17632 89
+ 15594 1
* 270 51
s 17635
= 17634 17636
imp 17637 89
all 17638
imp 17639 89
* 1 17636
+ 17641 360
= 51 17642
imp 17643 89
all 17644
imp 17645 89
imp 17646 89
imp 17640 17647
imp 17648 89
imp 17633 17649
imp 250 17650
all 17651
all 17652
imp 17618 89
imp 17653 17654
imp 17655 89
imp 17656 89
imp 17618 17657
imp 17658 89
spec 17601 51 1915
+ 230 0
= 17661 17605
spec 17607 0 1915
= 17661 1
+ 51 51
= 1 17605
= 17605 1
= 1 17665
= 17665 1
+ 51 0
s 17670
= 17671 193
add0 51
law 17673
refl 17671
law 17675
subst 17672 17670 51 17674 17676
addS 51 0
law 17678
subst 17669 17671 230 17677 17679
refl 17665
law 17681
subst 17668 17665 230 17680 17682
= 17605 193
refl 17605
law 17685
subst 17684 12958 51 12973 17686
subst 17667 230 17665 17683 17687
subst 17666 17605 17665 17688 17686
+ 17665 0
add0 17665
law 17691
= 17661 13425
refl 17661
law 17694
subst 17693 230 17665 17683 17695
subst 17664 17690 17665 17692 17696
subst 17664 17665 17605 17689 17697
mp 17662 17663 17698
intro 17699
mp 17609 1915 17700
* 0 17605
+ 17702 51
= 51 17703
spec 17613 0 1915
= 1 17703
= 17703 1
+ 0 51
spec 3 51 1915
= 17703 13420
= 17702 1
* 0 17665
spec 49 17665 1915
= 17702 48
refl 17702
law 17715
subst 17714 17605 17665 17688 17716
subst 17711 17712 0 17713 17717
refl 17703
law 17719
subst 17710 17702 0 17718 17720
subst 17707 17708 51 17709 17721
subst 17706 17703 51 17722 17720
mp 17704 17705 17723
intro 17724
mp 17615 17701 17725
intro 17726
mp 17618 1915 17727
mp 17653 1915 9609
mp 17618 17729 17727
intro 17730
mp 17656 17728 17731
intro 17732
mp 17659 17660 17733
intro 17734
mp 17603 17604 17735
intro 17736
gen 17737
mp 302 17562 17738
intro 17739
mp 227 4944 1915
mp 4940 17741 4951
intro 17742
mp 192 7166 17743
intro 17744
gen 17745
mp 229 17740 17746
intro 17747
imp 2435 89
spec 209 5 12666
imp 914 456
spec 206 5 1915
spec 17751 1 17752
mp 200 17753 1915
mp 204 17750 17754
spec 15161 1 15162
subst 2435 1 5 1915 2514
mp 104 17756 17757
mp 108 1915 17758
intro 17759
mp 17749 17755 17760
intro 17761
gen 17762
gen 17763
mp 222 17748 17764
intro 17765
spec 4309 1 4310
spec 3829 5 17767
spec 8511 1 8512
mp 108 17769 1915
mp 187 17770 1915
mp 186 17768 17771
mp 204 17772 1915
mp 4299 4300 17773
intro 17774
dne 17775
intro 17776
intro 17777
gen 17778
gen 17779
mp 215 17766 17780
intro 17781
spec 840 1 1915
+ 425 5
= 17784 1
= 1 133
refl 135
law 17787
subst 17786 135 17 1915 17788
subst 4314 17 135 17789 4324
= 17784 128
+ 51 5850
+ 112 193
+ 127 6
= 1 17794
= 17794 1
+ 127 11063
= 17797 1
+ 51 5895
= 17799 223
spec 2520 1 2521
refl 5877
law 17802
subst 17800 113 5850 17801 17803
+ 127 223
+ 51 128
= 17805 17806
spec 11285 51 11286
spec 17807 1 17808
subst 17798 5877 17792 17804 17809
= 17794 128
refl 17793
law 17812
subst 17811 193 223 13439 17813
subst 17796 5876 17792 17810 17814
subst 17795 17793 17792 17815 17813
+ 2517 1
+ 2792 5
= 17818 1
+ 2792 1
= 17820 17806
spec 12833 112 12834
spec 17821 1 17822
subst 17819 5877 17792 17804 17823
= 17784 13
refl 335
law 17826
subst 17825 334 2517 2541 17827
subst 17785 17817 17792 17824 17828
subst 17785 17792 17793 17816 17829
subst 17791 193 5 7184 17830
subst 17785 135 17 17790 17831
mp 1999 17783 17832
intro 17833
mp 842 1915 17834
intro 17835
gen 17836
mp 196 7167 17837
intro 17838
dne 17839
mp 2002 1915 17840
intro 17841
= 112 113
subst 17843 0 1 4951 5579
subst 16659 25 5 1915 17844
mp 37 1915 17845
intro 17846
dne 17847
mp 2002 1915 17848
intro 17849
mp 192 17842 17850
intro 17851
dne 17852
mp 2002 1915 17853
intro 17854
gen 17855
mp 107 1915 17856
intro 17857
dne 17858
intro 17859
intro 17860
gen 17861
gen 17862
mp 211 17782 17863
intro 17864
= 8 168
imp 17866 89
all 17867
imp 17868 89
imp 490 17869
all 17870
imp 206 17871
all 17872
imp 97 89
imp 17874 1306
all 17875
ind 206
mp 97 1915 3806
intro 17878
dne 17879
intro 17880
gen 17881
mp 17876 17877 17882
= 25 334
imp 17884 89
all 17885
imp 17886 89
imp 4398 564
spec 17888 1 1915
mp 121 3927 1915
subst 3903 193 5 7184 17890
mp 2002 1915 17891
intro 17892
mp 914 17889 17893
mp 456 6916 17894
subst 7442 193 5 7184 17895
mp 17887 1915 17896
intro 17897
gen 17898
mp 196 7167 17899
intro 17900
dne 17901
mp 17869 1915 17902
intro 17903
spec 97 6 1915
subst 1263 0 1 4951 17905
mp 17869 1915 17906
intro 17907
mp 192 17904 17908
intro 17909
dne 17910
intro 17911
gen 17912
intro 17913
gen 17914
mp 17873 17883 17915
mp 207 17865 17916
intro 17917
= 193 0
imp 17919 89
= 6 193
imp 17921 89
all 17922
imp 17923 89
imp 17920 17924
imp 198 17925
all 17926
imp 307 89
= 0 193
imp 17929 89
all 17930
imp 17931 89
imp 17928 17932
ind 198
mp 307 1915 6526
intro 17935
dne 17936
intro 17937
mp 17933 17934 17938
= 193 193
spec 17922 1 1915
refl 193
law 17942
mp 17940 17941 17943
intro 17944
intro 17945
intro 17946
gen 17947
mp 17927 17939 17948
mp 199 17918 17949
intro 17950
mp 186 17768 1915
spec 110 1 1915
spec 109 5 17953
subst 1859 5 1 1915 3804
mp 2435 17954 17955
mp 204 17952 17956
mp 4299 4300 17957
intro 17958
intro 17959
gen 17960
gen 17961
mp 190 17951 17962
intro 17963
nz 1
law 17965
+ 5 193
= 17967 13396
+ 1 6
= 17969 13425
imp 17970 1254
+ 1 168
= 17972 13
= 168 5
imp 17973 17974
all 17975
spec 46 193 1915
spec 17976 0 17977
spec 17971 5 17978
+ 17 6
= 17980 1
= 1 5573
refl 13396
law 17983
subst 17982 13396 5 13400 17984
subst 13377 5 13396 17985 1915
+ 17 11063
= 17987 1
+ 17 223
= 17989 13386
spec 11129 51 11130
spec 17990 1 17991
subst 17988 12313 13374 13384 17992
= 17980 25
refl 17967
law 17995
subst 17994 193 223 13439 17996
subst 17981 12312 13374 17993 17997
subst 17981 13374 7 13415 17998
subst 17981 7 13396 17986 17999
mp 17968 17979 18000
mp 17919 17966 18001
mp 89 1915 18002
intro 18003
gen 18004
mp 179 1915 18005
intro 18006
dne 18007
intro 18008
gen 18009
mp 182 17964 18010
intro 18011
spec 15264 1 1915
+ 334 5
= 18014 193
= 1 135
refl 25
law 18017
subst 18016 25 5 1915 18018
subst 1859 5 25 18019 3804
= 18014 1
+ 51 42
s 25
s 135
= 1 18024
= 18024 1
+ 42 51
+ 5 112
+ 18028 51
= 18029 1
+ 1 5826
spec 12314 17 12316
+ 1 2689
+ 5 1865
= 18034 8
refl 18033
law 18036
subst 18035 2689 5826 5853 18037
+ 18028 1
= 18039 11127
spec 22 17 10849
spec 18040 51 18041
subst 18030 18033 18031 18038 18042
subst 18030 18031 18022 18032 18043
s 42
= 1 18029
+ 42 0
s 18047
+ 18028 0
s 18049
= 18050 193
add0 42
law 18052
refl 18048
law 18054
subst 18051 18047 42 18053 18055
addS 42 0
law 18057
subst 18030 18048 18045 18056 18058
refl 18027
law 18060
subst 18046 18027 18045 18059 18061
= 18024 193
spec 5851 1 5852
refl 18023
law 18065
subst 18063 25 42 18064 18066
subst 18026 18045 18027 18062 18067
subst 18026 18027 18022 18044 18068
subst 18025 18023 18022 18069 18066
+ 2517 5
= 18071 1
+ 51 135
= 18073 223
refl 13386
law 18075
subst 18074 25 42 18064 18076
= 17817 5877
spec 12833 17 12834
spec 18078 1 18079
subst 18072 13386 18022 18077 18080
= 18014 13
refl 169
law 18083
subst 18082 168 5826 5865 18084
subst 18021 13385 18022 18081 18085
subst 18021 18022 18023 18070 18086
subst 18015 25 5 18020 18087
mp 170 18013 18088
intro 18089
mp 15266 1915 18090
intro 18091
gen 18092
mp 107 1915 18093
intro 18094
dne 18095
intro 18096
gen 18097
gen 18098
mp 176 18012 18099
intro 18100
spec 130 1 1915
+ 113 5
= 18103 18
= 5896 113
= 5895 112
imp 18105 18106
= 9088 8
= 9087 5
imp 18108 18109
all 18110
spec 40 113 1915
spec 18111 17 18112
spec 18107 5 18113
+ 5895 17
= 18115 1
+ 1 18028
+ 133 5
= 1 18118
= 18118 1
+ 5821 5
= 18121 1
+ 5 5850
spec 32 112 11145
+ 17 5895
= 18125 25
refl 11127
law 18127
subst 18126 113 5850 17801 18128
+ 5821 1
+ 17 128
= 18130 18131
spec 10806 112 10807
spec 18132 1 18133
subst 18122 11127 18123 18129 18134
subst 18122 18123 18117 18124 18135
= 18118 13
spec 2520 5 2521
refl 159
law 18139
subst 18137 135 18028 18138 18140
subst 18120 18039 18117 18136 18141
subst 18119 159 18117 18142 18140
+ 5850 5
+ 5 127
+ 18145 17
= 18146 1
+ 1 135
+ 5 133
= 18149 8
refl 18148
law 18151
subst 18150 135 18028 18138 18152
+ 18145 1
= 18154 5880
spec 22 112 10849
spec 18155 5 18156
subst 18147 18148 18117 18153 18157
= 18115 42
refl 18103
law 18160
subst 18159 113 5850 17801 18161
subst 18116 18144 18117 18158 18162
subst 18116 18117 159 18143 18163
subst 18116 159 18 1915 18164
mp 18104 18114 18165
mp 114 18102 18166
intro 18167
mp 132 1915 18168
intro 18169
gen 18170
mp 162 1915 18171
intro 18172
dne 18173
intro 18174
gen 18175
gen 18176
gen 18177
mp 167 18101 18178
intro 18179
= 15664 146
imp 18181 89
all 18182
imp 18183 89
= 15676 1555
imp 18185 89
all 18186
imp 18187 89
+ 360 4971
+ 1555 18189
= 18190 146
spec 18186 18189 1915
+ 8010 64
+ 5671 18193
= 18194 800
= 1 10693
refl 1037
law 18197
subst 18196 1037 127 1915 18198
subst 2505 127 1037 18199 10239
* 10693 5
+ 8010 18201
+ 5671 18202
* 10693 1
= 18203 18204
= 1 5895
refl 113
law 18207
subst 18206 113 17 1915 18208
subst 4314 17 113 18209 4324
= 18203 1
+ 360 1219
+ 5585 18212
+ 64 18213
* 1037 113
* 10693 5895
= 1 18216
= 18216 1
+ 5 266
* 18219 5850
+ 17 400
* 18221 18145
= 18222 1
+ 64 360
+ 5585 1219
+ 18224 18225
+ 1307 8010
+ 693 7918
+ 18227 18228
= 18229 1
+ 360 18225
+ 64 18231
+ 8010 18228
+ 1307 18233
= 18234 11538
+ 8010 10776
+ 693 12818
= 18236 18237
spec 13845 5585 13846
spec 18238 1219 18239
refl 18232
law 18241
subst 18235 18231 18213 18240 18242
+ 18227 1
+ 1307 12818
= 18244 18245
spec 11648 360 11649
spec 18246 18225 18247
subst 18230 18232 18214 18243 18248
* 5 5850
* 266 5850
+ 18250 18251
* 17 18145
* 400 18145
+ 18253 18254
= 18255 1
+ 18224 18251
+ 18227 18254
= 18258 18244
= 18254 1
+ 4976 1555
+ 11350 5671
= 18262 1
+ 5585 1555
+ 693 5671
= 18265 10776
spec 11357 112 11358
refl 18264
law 18268
subst 18266 1555 1219 18267 18269
+ 1 5671
= 18262 18271
refl 18261
law 18273
subst 18272 4976 5585 11359 18274
subst 18263 18264 18225 18270 18275
* 400 8
+ 11350 11356
= 18277 18278
* 314 8
* 314 5
+ 18281 13989
= 18280 18282
all 18283
spec 74 266 1915
spec 18284 1 18285
spec 18279 112 18286
subst 18260 18261 18225 18276 18287
refl 18257
law 18289
subst 18259 18251 18225 18288 18290
+ 1 18254
= 18255 18292
= 18253 1
+ 59 360
+ 69 8010
= 18296 13682
refl 18295
law 18298
subst 18297 59 64 12878 18299
spec 10917 1 10918
spec 72 112 18301
subst 18294 18295 18224 18300 18302
refl 18252
law 18304
subst 18293 18250 18224 18303 18305
subst 18256 18257 18226 18291 18306
* 18221 1
+ 70 11356
= 18308 18309
* 135 1
+ 884 59
= 18311 18312
all 18313
spec 80 5 1915
spec 18314 266 18315
spec 18310 5850 18316
subst 18223 18252 18226 18307 18317
subst 18223 18226 18214 18249 18318
* 18219 113
* 18221 5895
= 18321 18308
refl 18320
law 18323
subst 18322 113 5850 17801 18324
* 1 5895
= 18216 18326
spec 11008 5 11009
refl 18215
law 18329
subst 18327 1037 18219 18328 18330
subst 18218 18320 18220 18325 18331
subst 18218 18220 18214 18319 18332
subst 18217 18215 18214 18333 18330
+ 5585 360
+ 64 18335
+ 1219 18336
+ 693 8010
+ 1307 18338
+ 7918 18339
= 18340 1
+ 1219 18335
+ 64 18342
+ 7918 18338
+ 1307 18344
= 18345 11538
= 18344 1
+ 1219 360
+ 5585 18348
+ 7918 8010
+ 693 18350
= 18351 10776
+ 7918 1
+ 1 7918
= 18353 18354
spec 15 1219 1915
spec 18355 360 18356
refl 18349
law 18358
subst 18352 18348 18212 18357 18359
+ 7918 10776
+ 693 18353
= 18361 18362
+ 7945 8
+ 7945 1
+ 5 18365
= 18364 18366
all 18367
spec 34 1219 1915
spec 18368 5585 18369
spec 18363 360 18370
subst 18347 18349 18213 18360 18371
refl 18343
law 18373
subst 18346 18342 18213 18372 18374
+ 7918 11538
+ 1307 18353
= 18376 18377
spec 18368 64 18369
spec 18378 18335 18379
subst 18341 18343 18214 18375 18380
* 1037 1
+ 360 18382
+ 1219 18383
+ 7918 18202
= 18385 18353
= 18202 1
+ 64 5585
+ 360 18388
+ 1307 693
+ 8010 18390
= 18391 1
+ 360 5585
+ 64 18393
+ 8010 693
+ 1307 18395
= 18396 11538
spec 13683 5585 13684
refl 18394
law 18399
subst 18397 18393 18335 18398 18400
+ 8010 11538
= 18402 18245
spec 13845 64 13846
spec 18403 5585 18404
subst 18392 18394 18336 18401 18405
= 18202 12818
= 18201 1
* 18219 1
* 18221 5
= 18410 1
+ 59 4976
+ 69 11350
= 18413 1
+ 64 4976
+ 1307 11350
= 18416 11538
refl 18415
law 18418
subst 18417 4976 5585 11359 18419
= 18413 11363
refl 18412
law 18422
subst 18421 59 64 12878 18423
subst 18414 18415 18388 18420 18424
spec 18310 1 18316
subst 18411 18412 18388 18425 18426
= 18201 64
refl 18382
law 18429
subst 18428 1037 18219 18328 18430
subst 18408 18409 18388 18427 18431
refl 18383
law 18433
subst 18407 18382 18388 18432 18434
subst 18387 18389 18336 18406 18435
refl 18384
law 18437
subst 18386 18383 18336 18436 18438
+ 1 18202
= 18203 18440
+ 1555 18383
refl 18442
law 18443
subst 18441 1555 1219 18267 18444
subst 18211 18384 18337 18439 18445
subst 18211 18337 18214 18381 18446
subst 18211 18214 18215 18334 18447
subst 18205 113 17 18210 18448
subst 18195 1037 127 18200 18449
mp 18191 18192 18450
intro 18451
mp 18188 1915 18452
intro 18453
gen 18454
mp 116 1915 18455
intro 18456
dne 18457
mp 18184 1915 18458
intro 18459
gen 18460
mp 131 1915 18461
intro 18462
dne 18463
intro 18464
intro 18465
gen 18466
gen 18467
gen 18468
gen 18469
mp 158 18180 18470
intro 18471
+ 5818 1
= 18473 133
imp 18474 89
all 18475
imp 18476 89
+ 1558 1
= 18478 5818
imp 18479 89
all 18480
imp 18481 89
+ 5818 8
= 18483 133
spec 18480 8 1915
+ 1558 18
= 18486 5850
+ 10693 1
= 18486 18488
= 18486 1
+ 5 5872
+ 1 18491
+ 1037 113
+ 10693 5895
= 1 18494
= 18494 1
+ 18219 5850
+ 18221 18145
= 18498 1
+ 1 5872
+ 5 18500
spec 32 5872 11145
+ 266 5850
+ 5 18503
+ 400 18145
+ 17 18505
= 18506 25
= 18505 1
+ 1 5818
+ 5 1558
= 18510 8
spec 11008 112 11009
refl 18509
law 18513
subst 18511 5818 5872 18512 18514
+ 314 8
+ 5 2168
= 18516 18517
all 18518
spec 34 266 1915
spec 18519 1 18520
spec 5842 112 18521
subst 18508 18509 18500 18515 18522
refl 18504
law 18524
subst 18507 18503 18500 18523 18525
+ 18221 1
+ 17 1695
= 18527 18528
spec 10806 266 10807
spec 18529 5850 18530
subst 18499 18504 18501 18526 18531
subst 18499 18501 18492 18502 18532
+ 18219 113
+ 18221 5895
= 18535 18527
refl 18534
law 18537
subst 18536 113 5850 17801 18538
+ 1 5895
= 18494 18540
refl 18493
law 18542
subst 18541 1037 18219 18328 18543
subst 18496 18534 18497 18539 18544
subst 18496 18497 18492 18533 18545
subst 18495 18493 18492 18546 18543
+ 5872 13
+ 127 400
+ 18549 10858
= 18550 1
+ 1 18219
+ 112 18552
+ 5 18221
+ 127 18554
= 18555 1
+ 112 18219
+ 1 18557
+ 127 18221
+ 5 18559
= 18560 8
+ 127 25
= 18562 18131
spec 11285 5 11286
spec 18563 266 18564
refl 18558
law 18566
subst 18561 18557 18491 18565 18567
spec 5881 18219 11293
subst 18556 18558 18492 18568 18569
+ 266 13
+ 112 18571
+ 400 10858
+ 127 18573
= 18574 128
= 18573 1
+ 1 1037
+ 5 10693
= 18578 8
refl 18577
law 18580
subst 18579 1037 18219 18328 18581
spec 5842 5 18521
subst 18576 18577 18552 18582 18583
refl 18572
law 18585
subst 18575 18571 18552 18584 18586
+ 18549 1
+ 127 1695
= 18588 18589
+ 1037 1
= 18591 11282
all 18592
spec 23 112 1915
spec 18593 266 18594
spec 18590 13 18595
subst 18551 18572 18553 18587 18596
subst 18551 18553 18492 18570 18597
+ 5872 8
+ 18549 18
= 18600 18588
refl 18599
law 18602
subst 18601 8 13 11087 18603
+ 1 18
= 18486 18605
refl 18483
law 18607
subst 18606 5818 5872 18512 18608
subst 18490 18599 18548 18604 18609
subst 18490 18548 18492 18598 18610
subst 18490 18492 18493 18547 18611
subst 18489 113 17 18210 18612
subst 18487 1037 127 18200 18613
mp 18484 18485 18614
intro 18615
mp 18482 1915 18616
intro 18617
gen 18618
mp 116 1915 18619
intro 18620
dne 18621
mp 18477 1915 18622
intro 18623
gen 18624
mp 131 1915 18625
intro 18626
dne 18627
intro 18628
intro 18629
gen 18630
gen 18631
gen 18632
gen 18633
mp 145 18472 18634
intro 18635
= 5879 17
spec 3964 8 1915
+ 266 18
= 18639 1
= 18639 13
= 1 9087
subst 18642 5895 112 1915 9201
subst 2469 112 5895 18643 6913
+ 1 18145
+ 9087 5
= 1 18646
= 18646 1
+ 9369 5
= 18649 1
+ 5 2519
spec 32 127 11145
+ 17 1037
= 18653 25
spec 2796 1 2797
refl 5880
law 18656
subst 18654 128 2519 18655 18657
+ 9369 1
+ 17 1380
= 18659 18660
spec 10806 127 10807
spec 18661 1 18662
subst 18650 5880 18651 18658 18663
subst 18650 18651 18645 18652 18664
= 18646 13
spec 2796 5 2797
refl 5896
law 18668
subst 18666 5895 18145 18667 18669
subst 18648 18154 18645 18665 18670
subst 18647 5896 18645 18671 18669
+ 127 13
+ 266 10858
= 18674 1
+ 5 9087
= 18676 8
refl 18540
law 18678
subst 18677 5895 18145 18667 18679
spec 5843 1 5844
spec 11284 5 18681
subst 18675 18540 18645 18680 18682
= 18639 1380
refl 5879
law 18685
subst 18684 8 13 11087 18686
subst 18640 18673 18645 18683 18687
subst 18640 18645 5896 18672 18688
subst 18641 5895 112 18644 18689
subst 18640 113 17 18210 18690
mp 18637 18638 18691
intro 18692
mp 3966 1915 18693
intro 18694
gen 18695
mp 116 1915 18696
intro 18697
dne 18698
mp 3192 1915 18699
intro 18700
gen 18701
mp 116 1915 18702
intro 18703
dne 18704
intro 18705
intro 18706
gen 18707
gen 18708
gen 18709
mp 126 18636 18710
intro 18711
= 13396 1
spec 106 0 1915
= 5573 1
subst 18715 5 1 1915 13400
mp 18713 18714 18716
intro 18717
intro 18718
gen 18719
gen 18720
mp 111 18712 18721
intro 18722
= 13420 193
spec 100 51 1915
= 1 6
subst 18726 193 223 13439 17943
subst 13424 223 193 18727 13422
mp 18724 18725 18728
intro 18729
gen 18730
mp 103 18723 18731
intro 18732
spec 95 1 1915
spec 3 1 1915
mp 3 18734 18735
intro 18736
gen 18737
mp 98 18733 18738
intro 18739
= 13425 1
spec 90 0 1915
mp 18741 18742 13429
intro 18743
gen 18744
mp 93 18740 18745
intro 18746
* 69 193
* 5 193
* 17 18749
= 18748 18750
imp 84 18751
all 18752
* 59 0
* 1 0
* 5 18755
= 18754 18756
ind 84
* 69 0
= 18759 1
* 5 0
= 6540 70
= 1 18761
mul0 1
law 18764
refl 18755
law 18766
subst 18763 18755 0 18765 18767
refl 18761
law 18769
subst 18762 0 18755 18768 18770
= 1 6540
mul0 5
law 18773
subst 18772 18761 0 18774 18770
subst 4940 18761 18756 18771 18775
mul0 59
law 18777
subst 18760 0 18756 18776 18778
mp 18757 18758 18779
* 934 6
= 18781 1
+ 82 69
* 934 5
+ 18784 934
= 18785 1
+ 83 69
+ 14097 934
= 18788 1
+ 59 5
* 17 18790
+ 69 17
* 112 18792
= 18793 884
* 17 6
= 1 18795
mulS 5 1
law 18797
refl 18749
law 18799
subst 18796 18749 18790 18798 18800
refl 18791
law 18802
subst 18794 18790 18749 18801 18803
= 1 18793
+ 69 1
* 112 18806
+ 14097 884
= 18807 18808
spec 11714 59 11715
spec 18809 5 18810
subst 18805 18791 18787 18811 18803
subst 18789 18791 18750 18804 18812
= 18785 13183
refl 18783
law 18815
subst 18814 82 83 1915 18816
subst 18786 18787 18750 18813 18817
mulS 69 1
law 18819
subst 18782 18783 18750 18818 18820
intro 18821
gen 18822
mp 18753 18780 18823
gen 18824
gen 18825
mp 87 18747 18826
intro 18827
+ 112 17
* 18829 5
= 18830 1
* 1 18
* 5 18829
= 18833 1
+ 6599 64
+ 360 1307
= 18836 1
+ 70 64
+ 148 1307
= 18839 6488
spec 66 1 1915
spec 65 5 18841
refl 18838
law 18843
subst 18840 64 59 18842 18844
+ 1 1307
= 18836 18846
spec 65 17 18841
refl 18835
law 18849
subst 18847 6599 70 18848 18850
subst 18837 18838 77 18845 18851
* 5 113
+ 360 59
= 18853 18854
spec 73 17 10953
spec 18855 5 18856
subst 18834 18835 77 18852 18857
* 18829 1
* 1 18829
= 18859 18860
spec 66 18 1915
spec 18861 1 18862
subst 18831 18832 77 18858 18863
gen 18864
gen 18865
gen 18866
mp 81 18828 18867
intro 18868
* 17 17967
* 17 193
+ 69 18871
= 18870 18872
imp 72 18873
all 18874
* 5 13425
+ 59 18761
= 18876 18877
ind 72
* 17 13396
= 18880 1
= 69 1
+ 59 0
+ 69 0
= 18884 18806
refl 18883
law 18886
subst 18885 0 18761 18775 18887
= 1 18884
add0 59
law 18890
subst 18889 18883 59 18891 18887
subst 18882 18883 18877 18888 18892
= 18880 70
refl 18876
law 18895
subst 18894 13425 1 13429 18896
subst 18881 59 18877 18893 18897
mp 18878 18879 18898
* 112 17980
= 18900 1
* 17 9
s 18
* 112 18903
= 18904 1
+ 68 17
* 112 18
+ 18907 112
= 18908 1
+ 71 17
+ 934 148
+ 18911 112
= 18912 1
+ 70 17
+ 69 18914
+ 148 112
+ 934 18916
+ 934 1
= 18917 18918
* 112 6
= 1 18920
mulS 17 1
law 18922
refl 18871
law 18924
subst 18921 18871 18914 18923 18925
refl 18915
law 18927
subst 18919 18914 18871 18926 18928
+ 18911 1
+ 934 6488
= 18930 18931
+ 5450 5
+ 18933 1
+ 5450 8
= 18934 18935
all 18936
spec 23 69 1915
spec 18937 70 18938
spec 18932 17 18939
subst 18913 18915 18872 18929 18940
= 18908 5850
refl 18906
law 18943
subst 18942 68 71 1915 18944
subst 18909 18910 18872 18941 18945
mulS 17 8
law 18947
subst 18905 18906 18872 18946 18948
= 18900 884
addS 5 1
law 18951
refl 18870
law 18953
subst 18950 17967 9 18952 18954
subst 18901 18902 18872 18949 18955
intro 18956
gen 18957
mp 18875 18899 18958
gen 18959
gen 18960
mp 75 18869 18961
intro 18962
= 18749 16331
imp 65 18964
all 18965
= 18755 48
ind 65
= 18761 1
* 0 5
= 1 18970
spec 49 1 1915
refl 48
law 18973
subst 18971 48 0 18972 18974
subst 18969 0 48 18975 18765
mp 18967 18968 18976
= 18795 1
= 18792 1
+ 64 5
* 6 17
= 1 18981
spec 62 1 1915
spec 61 5 18983
refl 16331
law 18985
subst 18982 16331 18980 18984 18986
= 18792 42
refl 18790
law 18989
subst 18988 59 64 1915 18990
subst 18979 18980 16331 18987 18991
subst 18978 18790 16331 18992 18798
intro 18993
gen 18994
mp 18966 18977 18995
gen 18996
mp 67 18963 18997
intro 18998
* 6 193
+ 18749 193
= 19000 19001
imp 61 19002
all 19003
+ 18755 0
= 16472 19005
ind 61
= 16476 1
+ 18761 0
= 1 19009
add0 18755
law 19011
refl 19005
law 19013
subst 19010 19005 18755 19012 19014
subst 4940 18755 19005 19015 18768
subst 19008 0 19005 19016 16480
mp 19006 19007 19017
* 168 6
= 19019 1
+ 13647 168
= 19021 1
+ 60 6
+ 69 5
+ 19024 168
= 19025 1
+ 60 5
s 19027
+ 19024 17
s 19029
= 19030 1
+ 18790 1
s 19032
+ 18792 5
s 19034
= 19035 1
+ 18790 193
+ 18792 6
= 19038 17969
refl 19037
law 19040
subst 19039 18790 18749 18801 19041
= 1 19038
addS 18790 1
law 19044
subst 19043 19037 19033 19045 19041
subst 19036 19037 19001 19042 19046
= 19030 193
+ 19024 1
+ 18806 5
= 19049 19050
+ 1020 1
+ 18918 5
= 19052 19053
all 19054
spec 29 59 1915
spec 19055 1 19056
spec 19051 5 19057
refl 19028
law 19059
subst 19048 19027 19032 19058 19060
subst 19031 19033 19001 19047 19061
addS 60 5
law 19063
subst 19026 19028 19001 19062 19064
= 19021 17972
subst 19066 58 60 1915 16599
subst 19022 19023 19001 19065 19067
mulS 6 1
law 19069
subst 19020 16597 19001 19068 19070
intro 19071
gen 19072
mp 19004 19018 19073
gen 19074
mp 63 18999 19075
intro 19076
* 51 193
= 19078 193
imp 56 19079
all 19080
* 51 0
= 19082 0
ind 56
mul0 51
law 19085
mp 19083 19084 19086
* 51 6
= 19088 1
+ 55 51
+ 232 51
= 19091 1
+ 55 0
s 19093
+ 232 0
s 19095
= 19096 1
subst 15434 55 1 1915 15436
= 19096 193
add0 55
law 19100
refl 19094
law 19102
subst 19099 19093 55 19101 19103
subst 19097 15427 193 19098 19104
addS 55 0
law 19106
subst 19092 19094 193 19105 19107
mulS 51 1
law 19109
subst 19089 19090 193 19108 19110
intro 19111
gen 19112
mp 19081 19087 19113
mp 57 19077 19114
intro 19115
= 10900 1
+ 18755 1
+ 18761 5
= 19119 1
= 19119 13
refl 19118
law 19122
subst 19121 18755 0 18765 19123
subst 19120 2 1 18735 19124
mulS 1 0
law 19126
subst 19117 19118 1 19125 19127
gen 19128
mp 54 19116 19129
intro 19130
* 0 193
= 19132 0
imp 49 19133
all 19134
* 0 0
= 19136 0
ind 49
mul0 0
law 19139
mp 19137 19138 19140
* 0 6
= 19142 1
+ 48 0
+ 18970 0
= 19145 1
add0 48
law 19147
subst 19146 48 0 1915 19148
mulS 0 1
law 19150
subst 19143 19144 0 19149 19151
intro 19152
gen 19153
mp 19135 19141 19154
mp 50 19131 19155
intro 19156
= 113 25
imp 19158 6372
= 128 8
= 127 5
imp 19160 19161
all 19162
spec 40 17 1915
spec 19163 5 19164
spec 19159 1 19165
= 135 1
= 18028 1
spec 14 5 13421
subst 19168 13 8 19169 1915
subst 19167 42 8 19170 18064
mp 36 19166 19171
intro 19172
gen 19173
gen 19174
gen 19175
mp 47 19157 19176
intro 19177
+ 17 193
= 19179 17967
imp 19180 37
imp 38 19181
all 19182
= 13396 13425
imp 19184 104
ind 38
subst 18715 13425 1 13429 1915
subst 1987 13396 1 19187 17985
intro 19188
mp 19185 19186 19189
= 18023 9
inj 25 8
law 19192
+ 112 6
= 19194 1
subst 19195 17967 9 18952 1915
= 1 19194
addS 17 1
law 19198
refl 19179
law 19200
subst 19197 19179 18023 19199 19201
subst 18026 19179 9 19196 19202
mp 19191 19193 19203
mp 36 1915 19204
intro 19205
intro 19206
gen 19207
mp 19183 19190 19208
gen 19209
gen 19210
mp 41 19178 19211
intro 19212
+ 112 18
= 19214 1
+ 18829 5
= 19216 1
+ 10858 1
+ 17 112
+ 19219 1
= 19220 11565
spec 10806 17 10807
spec 19221 1 19222
= 19216 13
spec 5851 5 5852
refl 19
law 19226
subst 19224 18 10858 19225 19227
subst 19217 19218 31 19223 19228
= 1 19216
+ 18829 1
= 19231 11564
spec 5898 5 5899
spec 19232 1 19233
subst 19230 19 20 19234 19227
subst 19215 19 31 19229 19235
gen 19236
gen 19237
gen 19238
mp 35 19213 19239
intro 19240
+ 17 13
+ 135 17
= 1 19243
spec 5898 1 5899
spec 10805 5 19245
refl 26
law 19247
subst 19244 26 19242 19246 19248
= 19214 113
refl 20
law 19251
subst 19250 8 13 11087 19252
subst 19215 19242 26 19249 19253
subst 19217 20 26 19254 19234
gen 19255
gen 19256
gen 19257
mp 30 19241 19258
intro 19259
+ 18 193
+ 17 17967
= 19261 19262
imp 21 19263
all 19264
+ 8 0
+ 5 13425
= 19266 19267
ind 21
+ 18 0
= 19270 1
= 18 25
= 1 13396
refl 13425
law 19274
subst 19273 13425 1 13429 19275
refl 8
law 19277
subst 19272 1 13425 19276 19278
add0 8
law 19280
subst 19271 8 19267 19279 19281
mp 19268 19269 19282
+ 18829 6
= 19284 1
s 19
s 19216
= 19287 1
s 20
s 19214
= 19290 1
+ 17 9
+ 112 18903
= 19293 113
= 1 17980
subst 19295 17967 9 18952 17996
refl 19292
law 19297
subst 19294 9 17967 19296 19298
= 1 19293
addS 17 8
law 19301
subst 19300 19292 19289 19302 19298
subst 19291 19292 19262 19299 19303
= 19287 193
refl 19286
law 19306
subst 19305 19 20 1915 19307
subst 19288 19289 19262 19304 19308
addS 18 1
law 19310
subst 19285 19286 19262 19309 19311
intro 19312
gen 19313
mp 19265 19283 19314
gen 19315
gen 19316
mp 24 19260 19317
intro 19318
= 17967 13369
imp 14 19320
all 19321
= 13425 2
ind 14
+ 0 5
= 1 19325
refl 2
law 19327
subst 19326 2 1 18735 19328
subst 18713 1 2 19329 13429
mp 19323 19324 19330
= 18903 1
s 13
= 1 13372
spec 11 1 1915
spec 10 5 19335
subst 19334 13369 19333 19336 13441
= 18903 193
refl 9
law 19339
subst 19338 8 13 1915 19340
subst 19332 19333 13369 19337 19341
subst 17981 9 13369 19342 18952
intro 19343
gen 19344
mp 19322 19331 19345
gen 19346
mp 16 19319 19347
intro 19348
+ 6 193
s 17967
= 19350 19351
imp 10 19352
all 19353
+ 193 0
= 19355 13426
ind 10
+ 6 0
= 19358 1
subst 17921 1 13425 19276 17943
add0 193
law 19361
subst 19359 193 13426 19360 19362
mp 19356 19357 19363
+ 168 6
= 19365 1
s 7
s 13375
= 19368 1
s 9
s 18903
= 19371 193
refl 19370
law 19373
subst 19372 9 17967 19296 19374
= 19368 193
refl 19367
law 19377
subst 19376 7 9 1915 19378
subst 19369 19370 19351 19375 19379
addS 6 1
law 19381
subst 19366 19367 19351 19380 19382
intro 19383
gen 19384
mp 19354 19364 19385
gen 19386
mp 12 19349 19387
intro 19388
+ 0 193
= 19390 193
imp 3 19391
all 19392
+ 0 0
= 19394 0
ind 3
add0 0
law 19397
mp 19395 19396 19398
+ 0 6
= 19400 1
s 2
s 19325
= 19403 193
refl 19402
law 19405
subst 19404 2 1 1915 19406
addS 0 1
law 19408
subst 19401 19402 193 19407 19409
intro 19410
gen 19411
mp 19393 19399 19412
mp 4 19389 19413"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 6
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take Peanis.Theory.pa part5.rest 2
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take Peanis.Theory.pa part6.rest 3
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take Peanis.Theory.pa part7.rest 4
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 11
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 4
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 11 result2
    (link Peanis.Theory.pa target part2.rest 6 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 2 result6
    (link Peanis.Theory.pa target part6.rest 3 result7
    (link Peanis.Theory.pa target part7.rest 4 result8
    (link Peanis.Theory.pa target part8.rest 11 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 4 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3))))) → ((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1))))) → False)) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = n3)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n5 * n0)))))))))))) → (n2 = n3))))) → ((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n1))))) → False)) ∧ (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n1))))) → False) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n5 * n0)))))))))))) → (n2 = n3)))))))))) :=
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
