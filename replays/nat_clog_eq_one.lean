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
v n1
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n2
= 11 12
imp 13 7
all 14
imp 15 7
v n3
+ 17 3
= 18 1
imp 19 7
all 20
imp 21 7
= 3 0
imp 22 23
+ 12 3
= 25 1
imp 26 7
all 27
imp 28 7
imp 29 23
= 4 17
imp 31 7
all 32
imp 33 7
= 4 12
imp 35 7
all 36
imp 37 7
s 5
= 39 12
* 1 5
s 41
= 4 42
imp 43 7
all 44
imp 45 7
* 3 42
+ 47 1
= 12 48
imp 49 7
all 50
imp 51 7
imp 52 7
imp 46 53
imp 54 7
s 12
+ 56 3
v n6
= 57 58
imp 59 7
all 60
imp 61 7
+ 39 3
* 56 17
s 64
= 63 65
imp 66 7
all 67
imp 68 7
v n4
* 3 65
+ 71 5
= 70 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 69 77
imp 78 7
v n9
* 5 80
s 81
+ 82 3
s 56
* 84 17
s 85
= 83 86
imp 87 7
all 88
imp 89 7
* 3 86
+ 91 81
= 70 92
imp 93 7
all 94
imp 95 7
imp 96 7
imp 90 97
imp 98 7
imp 79 99
imp 62 100
all 101
all 102
s 17
+ 104 3
s 70
* 106 5
s 107
= 105 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 17
= 12 114
imp 115 7
all 116
imp 117 7
imp 118 7
imp 112 119
imp 120 7
imp 121 7
imp 103 122
imp 123 7
imp 124 7
imp 55 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
= 63 70
imp 134 7
all 135
imp 136 7
+ 70 3
v n5
* 5 139
= 138 140
imp 141 7
all 142
imp 143 7
imp 144 7
imp 137 145
imp 146 7
imp 147 7
imp 133 148
imp 149 7
imp 150 7
imp 40 151
imp 152 7
imp 153 7
all 154
imp 155 7
imp 156 7
all 157
imp 158 7
imp 38 159
imp 34 160
imp 161 7
imp 30 162
imp 163 7
imp 164 7
imp 24 165
imp 166 7
= 3 1
imp 167 168
all 169
imp 16 170
imp 10 171
all 172
all 173"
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
imp 186 89
imp 223 204
all 224
all 225
s 51
+ 227 1
= 228 112
imp 229 89
all 230
imp 231 89
= 228 17
imp 233 89
all 234
imp 235 89
= 113 51
imp 237 89
all 238
imp 239 89
imp 240 191
= 25 51
imp 242 89
all 243
imp 244 89
imp 245 191
= 6 17
* 51 5
s 248
= 228 249
imp 250 89
all 251
imp 252 89
* 1 249
+ 254 51
= 17 255
imp 256 89
all 257
imp 258 89
imp 259 89
imp 253 260
imp 261 89
v n6
= 169 263
imp 264 89
all 265
imp 266 89
* 168 112
s 268
= 7 269
imp 270 89
all 271
imp 272 89
* 1 269
+ 274 5
= 127 275
imp 276 89
all 277
imp 278 89
imp 279 89
imp 273 280
imp 281 89
v n9
* 5 283
s 284
+ 285 1
s 168
* 287 112
s 288
= 286 289
imp 290 89
all 291
imp 292 89
* 1 289
+ 294 284
= 127 295
imp 296 89
all 297
imp 298 89
imp 299 89
imp 293 300
imp 301 89
imp 282 302
imp 267 303
all 304
all 305
s 112
+ 307 1
s 127
* 309 5
s 310
= 308 311
imp 312 89
all 313
imp 314 89
* 1 311
+ 316 112
= 17 317
imp 318 89
all 319
imp 320 89
imp 321 89
imp 315 322
imp 323 89
imp 324 89
imp 306 325
imp 326 89
imp 327 89
imp 262 328
imp 329 89
imp 330 89
all 331
imp 332 89
imp 333 89
all 334
imp 335 89
= 7 127
imp 337 89
all 338
imp 339 89
v n5
* 5 341
= 128 342
imp 343 89
all 344
imp 345 89
imp 346 89
imp 340 347
imp 348 89
imp 349 89
imp 336 350
imp 351 89
imp 352 89
imp 247 353
imp 354 89
imp 355 89
all 356
imp 357 89
imp 358 89
all 359
imp 360 89
imp 236 361
imp 232 362
imp 363 89
imp 246 364
imp 365 89
imp 366 89
imp 241 367
imp 368 89
imp 369 361
imp 236 370
imp 232 371
all 372
all 373
all 374
+ 51 1
= 376 5
imp 377 89
all 378
imp 379 89
= 25 69
imp 381 89
all 382
imp 383 89
imp 380 384
all 385
all 386
= 70 5
imp 388 89
all 389
imp 390 89
imp 192 108
imp 391 392
all 393
all 394
= 169 0
imp 396 89
all 397
imp 398 89
s 342
+ 400 1
= 401 289
imp 402 89
all 403
imp 404 89
+ 294 342
= 127 406
imp 407 89
all 408
imp 409 89
imp 410 89
imp 405 411
imp 412 89
imp 282 413
imp 399 414
all 415
all 416
imp 262 89
imp 417 418
imp 419 89
imp 420 89
imp 262 421
imp 422 89
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
all 429
= 376 6
imp 431 89
all 432
imp 433 89
all 434
= 376 17
imp 436 89
all 437
imp 438 89
= 376 69
imp 440 89
all 441
imp 442 89
imp 380 443
imp 439 444
all 445
all 446
* 112 1
= 448 17
imp 449 89
all 450
imp 451 89
= 448 69
imp 453 89
all 454
imp 455 89
imp 452 456
all 457
all 458
all 459
imp 173 108
all 461
all 462
= 8 112
imp 464 89
all 465
imp 466 89
= 59 17
imp 468 89
all 469
imp 470 89
imp 467 471
imp 380 472
all 473
imp 121 89
imp 474 475
imp 476 89
imp 477 89
imp 380 478
imp 479 89
imp 480 89
all 481
imp 482 89
all 483
all 484
= 7 307
imp 486 89
all 487
imp 488 89
* 307 1
+ 490 5
= 491 17
imp 492 89
all 493
imp 494 89
imp 495 89
imp 489 496
imp 497 89
imp 498 89
all 499
imp 500 89
all 501
all 502
* 269 1
+ 504 5
= 505 127
imp 506 89
all 507
imp 508 89
imp 509 89
imp 273 510
imp 511 89
imp 512 282
all 513
all 514
all 515
all 516
imp 282 89
all 518
imp 519 89
all 520
all 521
all 522
imp 380 197
all 524
* 5 5
* 5 526
s 527
= 58 528
imp 529 89
all 530
imp 531 89
imp 380 532
all 533
* 112 17
* 535 59
* 148 70
= 536 537
all 538
all 539
all 540
all 541
= 376 127
imp 543 89
all 544
imp 545 89
= 8 127
imp 547 89
all 548
imp 549 89
= 59 341
imp 551 89
all 552
imp 553 89
imp 550 554
imp 380 555
all 556
= 25 112
imp 558 89
all 559
imp 560 89
* 168 341
s 562
* 563 5
* 307 341
s 565
* 566 1
s 567
= 564 568
imp 569 89
all 570
imp 571 89
imp 572 89
all 573
imp 574 89
imp 219 575
imp 561 576
imp 557 577
imp 546 578
all 579
all 580
all 581
all 582
s 70
* 5 584
+ 585 1
* 17 586
s 587
s 69
* 589 584
= 588 590
all 591
all 592
all 593
= 59 112
imp 595 89
all 596
imp 597 89
imp 204 598
imp 380 599
all 600
= 7 112
imp 602 89
all 603
imp 604 89
* 6 127
s 606
* 607 1
* 307 127
s 609
* 610 17
s 611
= 608 612
imp 613 89
all 614
imp 615 89
imp 605 616
all 617
imp 618 89
all 619
imp 620 89
imp 601 621
imp 439 622
all 623
all 624
s 490
+ 535 5
* 626 627
+ 17 628
* 1 627
+ 630 17
* 631 307
+ 632 5
= 629 633
all 634
all 635
all 636
all 637
= 169 610
imp 639 89
all 640
imp 641 89
* 1 610
+ 643 17
= 341 644
imp 645 89
all 646
imp 647 89
imp 648 89
imp 642 649
imp 650 89
* 610 1
= 652 5
imp 653 89
all 654
imp 655 89
+ 341 5
= 657 644
imp 658 89
all 659
imp 660 89
imp 661 89
imp 642 662
imp 663 89
imp 656 664
imp 651 665
all 666
all 667
all 668
all 669
all 670
= 376 112
imp 672 89
all 673
imp 674 89
= 59 127
imp 676 89
all 677
imp 678 89
imp 467 679
imp 380 680
all 681
= 5 644
imp 683 89
all 684
imp 685 89
imp 686 89
imp 642 687
imp 688 89
= 169 341
imp 690 89
all 691
imp 692 89
* 168 263
s 694
= 7 695
imp 696 89
all 697
imp 698 89
v n7
* 1 695
+ 701 5
= 700 702
imp 703 89
all 704
imp 705 89
imp 706 89
imp 699 707
imp 708 89
= 112 702
imp 710 89
all 711
imp 712 89
imp 713 89
imp 699 714
imp 715 89
imp 709 716
imp 693 717
all 718
all 719
imp 720 89
imp 689 721
imp 722 89
imp 723 89
all 724
imp 725 89
imp 467 726
imp 682 727
imp 675 728
all 729
all 730
all 731
all 732
imp 282 550
all 734
all 735
all 736
all 737
+ 309 1
s 341
= 739 740
imp 741 89
all 742
imp 743 89
+ 310 112
= 745 341
* 309 1
+ 747 17
= 748 341
imp 749 204
imp 746 750
imp 744 751
all 752
all 753
all 754
all 755
all 756
all 757
= 169 307
imp 759 89
all 760
imp 761 89
+ 490 17
= 763 127
imp 764 89
all 765
imp 766 89
imp 767 89
imp 762 768
imp 769 89
= 491 127
imp 771 89
all 772
imp 773 89
imp 774 89
imp 489 775
imp 776 89
imp 777 104
imp 770 778
all 779
all 780
all 781
all 782
imp 282 512
all 784
all 785
all 786
all 787
= 7 610
imp 789 89
all 790
imp 791 89
+ 643 5
= 341 793
imp 794 89
all 795
imp 796 89
imp 797 89
imp 792 798
imp 799 89
imp 800 104
imp 651 801
all 802
all 803
all 804
all 805
all 806
= 128 5
imp 808 89
all 809
imp 810 89
* 168 127
s 812
= 7 813
imp 814 89
all 815
imp 816 89
* 1 813
+ 818 5
= 112 819
imp 820 89
all 821
imp 822 89
imp 823 89
imp 817 824
imp 825 89
imp 709 826
imp 693 827
all 828
all 829
imp 830 89
all 831
imp 832 89
imp 811 833
imp 474 834
imp 380 835
all 836
all 837
all 838
all 839
* 168 700
s 841
= 7 842
imp 843 89
all 844
imp 845 89
v n8
* 1 842
+ 848 5
= 847 849
imp 850 89
all 851
imp 852 89
imp 853 89
imp 846 854
imp 855 89
imp 856 282
imp 267 857
all 858
all 859
imp 860 89
imp 324 861
imp 862 89
imp 863 89
all 864
imp 865 89
imp 866 89
all 867
imp 868 89
all 869
all 870
all 871
all 872
* 168 847
s 874
= 7 875
imp 876 89
all 877
imp 878 89
* 1 875
+ 880 5
= 283 881
imp 882 89
all 883
imp 884 89
imp 885 89
imp 879 886
imp 887 89
imp 888 709
imp 693 889
all 890
all 891
= 169 112
imp 893 89
all 894
imp 895 89
= 341 819
imp 897 89
all 898
imp 899 89
imp 900 89
imp 817 901
imp 902 89
imp 903 709
imp 896 904
imp 892 905
all 906
all 907
all 908
all 909
all 910
all 911
all 912
* 5 700
s 914
+ 915 1
= 916 289
imp 917 89
all 918
imp 919 89
+ 294 914
= 127 921
imp 922 89
all 923
imp 924 89
imp 925 89
imp 920 926
imp 927 89
imp 282 928
imp 267 929
all 930
all 931
imp 932 325
imp 933 89
imp 934 89
imp 262 935
imp 936 89
imp 937 89
all 938
imp 939 89
imp 940 89
all 941
imp 942 89
s 263
= 169 944
imp 945 89
all 946
imp 947 89
imp 948 929
all 949
all 950
* 112 341
s 952
+ 953 1
s 309
* 955 5
s 956
= 954 957
imp 958 89
all 959
imp 960 89
* 1 957
+ 962 952
= 17 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 961 968
imp 969 89
imp 970 89
imp 951 971
imp 972 89
imp 973 89
imp 262 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
all 980
imp 981 89
imp 943 982
all 983
all 984
all 985
imp 943 89
all 987
imp 988 89
all 989
all 990
* 5 263
s 992
+ 993 1
= 994 289
imp 995 89
all 996
imp 997 89
+ 294 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 282 1006
imp 399 1007
all 1008
all 1009
= 308 249
imp 1011 89
all 1012
imp 1013 89
+ 254 112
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
imp 262 1026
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
= 308 957
imp 1039 89
all 1040
imp 1041 89
+ 962 112
= 17 1043
imp 1044 89
all 1045
imp 1046 89
imp 1047 89
imp 1042 1048
imp 1049 89
imp 1050 89
imp 951 1051
imp 1052 89
imp 1053 89
imp 262 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 700
imp 1063 89
all 1064
imp 1065 89
* 5 847
s 1067
+ 1068 1
= 1069 289
imp 1070 89
all 1071
imp 1072 89
+ 294 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 282 1081
imp 1066 1082
all 1083
all 1084
* 740 5
s 1086
= 308 1087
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
imp 262 1104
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
= 739 1087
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
imp 262 1140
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
+ 847 263
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 303
all 1160
all 1161
* 341 112
s 1163
+ 1164 1
+ 263 127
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
imp 262 1186
imp 1187 89
imp 1188 89
all 1189
imp 1190 89
imp 1191 89
all 1192
imp 1193 89
imp 336 1194
all 1195
all 1196
imp 943 1197
all 1198
all 1199
all 1200
= 169 847
imp 1202 89
all 1203
imp 1204 89
imp 1205 303
all 1206
all 1207
* 944 5
s 1209
= 739 1210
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
imp 262 1227
imp 1228 89
imp 1229 89
all 1230
imp 1231 89
imp 1232 89
all 1233
imp 1234 89
imp 1066 303
all 1236
all 1237
imp 1238 1101
imp 1239 89
imp 1240 89
imp 262 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
imp 1249 391
imp 1235 1250
imp 132 1251
all 1252
all 1253
all 1254
all 1255
all 1256
imp 943 380
all 1258
all 1259
imp 380 1260
all 1261
= 376 341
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
imp 369 191
imp 245 1276
all 1277
all 1278
all 1279
imp 240 1276
all 1281
all 1282
all 1283
+ 341 1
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
= 228 341
imp 1297 89
all 1298
imp 1299 89
= 228 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 289
imp 1310 89
all 1311
imp 1312 89
+ 294 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 282 1321
imp 267 1322
all 1323
all 1324
imp 1325 325
imp 1326 89
imp 1327 89
imp 262 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 263
imp 1337 89
all 1338
imp 1339 89
+ 263 1
= 1341 914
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
imp 336 340
imp 896 1369
imp 1368 1370
all 1371
all 1372
all 1373
all 1374
all 1375
imp 811 117
imp 336 1377
imp 1368 1378
all 1379
all 1380
all 1381
all 1382
all 1383
= 169 51
imp 1385 89
all 1386
imp 1387 89
imp 1388 414
all 1389
all 1390
* 227 5
s 1392
= 308 1393
imp 1394 89
all 1395
imp 1396 89
* 1 1393
+ 1398 112
= 17 1399
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
imp 1397 1404
imp 1405 89
imp 1406 89
imp 1391 1407
imp 1408 89
imp 1409 89
imp 262 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1415 89
all 1416
imp 1417 89
all 1418
imp 336 811
imp 117 1420
imp 1368 1421
imp 1300 1422
all 1423
all 1424
all 1425
all 1426
all 1427
imp 340 896
imp 336 1429
imp 1368 1430
imp 1300 1431
all 1432
all 1433
all 1434
all 1435
all 1436
imp 369 380
imp 236 1438
imp 232 1439
all 1440
all 1441
all 1442
= 8 51
imp 1444 89
all 1445
imp 1446 89
hyp
spec 214 1 1448
spec 213 51 1449
imp 1388 929
all 1451
all 1452
+ 740 1
= 1454 1393
imp 1455 89
all 1456
imp 1457 89
+ 1398 341
= 17 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1458 1464
imp 1465 89
imp 1466 89
imp 1453 1467
imp 1468 89
imp 1469 89
imp 262 1470
imp 1471 89
imp 1472 89
all 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
= 5 0
imp 1295 1479
imp 240 1479
= 6 112
v n10
* 5 1483
s 1484
+ 1485 1
= 1486 289
imp 1487 89
all 1488
imp 1489 89
+ 294 1484
= 127 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1490 1496
imp 1497 89
imp 282 1498
imp 267 1499
all 1500
all 1501
imp 1502 325
imp 1503 89
imp 1504 89
imp 262 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
= 7 341
imp 1514 89
all 1515
imp 1516 89
= 1285 992
imp 1518 89
all 1519
imp 1520 89
imp 1521 89
imp 1517 1522
imp 1523 89
imp 1524 89
imp 1513 1525
imp 1526 89
imp 1527 89
imp 1482 1528
imp 1529 89
imp 1530 89
all 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 232 1536
imp 1304 1537
imp 1538 89
imp 1481 1539
imp 1540 89
imp 1541 89
imp 1480 1542
imp 1543 89
imp 1388 1082
all 1545
all 1546
imp 1547 1407
imp 1548 89
imp 1549 89
imp 262 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
imp 1557 89
imp 121 245
imp 1558 1559
imp 1544 1560
= 1341 51
imp 1562 89
all 1563
imp 1564 89
imp 1565 1290
= 228 263
imp 1567 89
all 1568
imp 1569 89
v n12
* 5 1571
s 1572
+ 1573 1
= 1574 289
imp 1575 89
all 1576
imp 1577 89
+ 294 1572
= 127 1579
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
imp 1578 1584
imp 1585 89
imp 282 1586
imp 267 1587
all 1588
all 1589
imp 1590 325
imp 1591 89
imp 1592 89
imp 262 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
= 7 700
imp 1602 89
all 1603
imp 1604 89
+ 700 1
= 1606 1067
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
imp 1605 1611
imp 1612 89
imp 1613 89
imp 1601 1614
imp 1615 89
imp 1616 89
imp 1305 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
imp 1622 89
all 1623
imp 1624 89
imp 1300 1625
imp 1570 1626
imp 1627 89
imp 1291 1628
imp 1629 89
imp 1630 89
imp 1566 1631
imp 1632 89
= 1285 5
imp 1634 89
all 1635
imp 1636 89
imp 1637 117
imp 1513 1638
imp 1633 1639
all 1640
all 1641
= 1606 51
imp 1643 89
all 1644
imp 1645 89
imp 1646 1290
= 228 700
imp 1648 89
all 1649
imp 1650 89
v n13
* 5 1652
s 1653
+ 1654 1
= 1655 289
imp 1656 89
all 1657
imp 1658 89
+ 294 1653
= 127 1660
imp 1661 89
all 1662
imp 1663 89
imp 1664 89
imp 1659 1665
imp 1666 89
imp 282 1667
imp 267 1668
all 1669
all 1670
imp 1671 325
imp 1672 89
imp 1673 89
imp 262 1674
imp 1675 89
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
all 1680
imp 1681 89
= 1341 284
imp 1683 89
all 1684
imp 1685 89
imp 1686 89
imp 1340 1687
imp 1688 89
imp 1689 89
imp 1682 1690
imp 1691 89
imp 1692 89
imp 1305 1693
imp 1694 89
imp 1695 89
all 1696
imp 1697 89
imp 1698 89
all 1699
imp 1700 89
imp 1304 1701
imp 1651 1702
imp 1703 89
imp 1296 1704
imp 1705 89
imp 1706 89
imp 1647 1707
imp 1708 89
imp 1336 1377
imp 1709 1710
all 1711
all 1712
all 1713
spec 1383 17 1448
spec 1714 5 1715
spec 1642 1 1716
spec 1380 51 1717
spec 1561 17 1718
mp 369 1719 1448
spec 1418 17 1448
mp 1478 1720 1721
mp 561 1722 1448
mp 1447 1450 1723
imp 1295 191
imp 247 1528
imp 1726 89
imp 1727 89
all 1728
imp 1729 89
imp 1730 89
all 1731
imp 1732 89
imp 232 1733
imp 1304 1734
imp 1735 89
imp 241 1736
imp 1737 89
imp 1738 89
imp 1725 1739
imp 1740 89
imp 1741 380
imp 232 1742
imp 1304 1743
imp 1289 191
= 128 914
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
imp 340 1750
imp 1751 89
imp 1752 89
imp 1336 1753
imp 1754 89
imp 1755 89
imp 247 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 236 1764
imp 1300 1765
imp 1766 89
imp 246 1767
imp 1768 89
imp 1769 89
imp 1745 1770
imp 1771 89
imp 1772 380
imp 236 1773
imp 1300 1774
all 1775
spec 1442 17 1448
spec 1776 5 1777
spec 1744 1 1778
= 228 5
imp 1780 89
all 1781
imp 1782 89
imp 121 1783
imp 232 1784
imp 108 1783
imp 236 1786
all 1787
spec 125 227 1448
spec 1788 5 1789
spec 1785 17 1790
mp 236 1791 1448
mp 561 1792 1448
mp 232 1779 1793
mp 236 1794 1448
mp 369 1795 1448
mp 380 1724 1796
intro 1797
gen 1798
intro 1799
intro 1800
gen 1801
gen 1802
intro 1803
imp 399 929
all 1805
all 1806
imp 1807 418
imp 1808 89
imp 1809 89
imp 262 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 399 1082
all 1819
all 1820
imp 1821 1023
imp 1822 89
imp 1823 89
imp 262 1824
imp 1825 89
imp 1826 89
all 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 605 439
imp 1832 1833
imp 1544 1834
imp 1304 1835
imp 1517 896
imp 1513 1837
imp 1633 1838
imp 1570 1839
all 1840
all 1841
imp 1336 1429
imp 1709 1843
imp 1651 1844
all 1845
all 1846
all 1847
spec 1436 17 1448
spec 1848 5 1849
spec 1842 1 1850
spec 1433 0 1851
spec 1836 51 1852
mp 232 1853 1448
mp 369 1854 1448
spec 429 17 1448
mp 1818 1855 1856
mp 236 1857 1448
intro 1858
intro 1859
intro 1860
gen 1861
gen 1862
gen 1863
mp 1443 1804 1864
intro 1865
imp 117 89
imp 811 89
imp 1868 340
spec 221 17 1448
spec 1869 5 1870
spec 181 1 1448
imp 1637 186
imp 693 1873
= 308 17
imp 1875 89
all 1876
imp 1877 89
= 308 5
imp 1879 89
all 1880
imp 1881 89
imp 108 1882
imp 1878 1883
all 1884
spec 125 193 1448
spec 1885 112 1886
spec 1874 1 1887
mp 340 1888 1448
= 112 0
imp 1565 1890
imp 1289 1890
= 6 341
imp 1893 1617
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
imp 1300 1901
imp 1570 1902
imp 1903 89
imp 1892 1904
imp 1905 89
imp 1906 89
imp 1891 1907
imp 1908 89
imp 1066 1499
all 1910
all 1911
imp 1912 1101
imp 1913 89
imp 1914 89
imp 262 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 1637
imp 132 1924
imp 1909 1925
imp 1570 1926
= 127 0
imp 1646 1928
imp 1565 1928
= 6 263
= 7 847
imp 1932 89
all 1933
imp 1934 89
+ 847 1
= 1936 284
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
imp 1935 1941
imp 1942 89
imp 1943 89
imp 1682 1944
imp 1945 89
imp 1946 89
imp 1931 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
all 1953
imp 1954 89
imp 1570 1955
imp 1651 1956
imp 1957 89
imp 1930 1958
imp 1959 89
imp 1960 89
imp 1929 1961
imp 1962 89
= 1285 17
imp 1964 89
all 1965
imp 1966 89
= 1341 5
imp 1968 89
all 1969
imp 1970 89
imp 1336 1971
imp 1967 1972
imp 1963 1973
imp 1651 1974
all 1975
= 228 847
imp 1977 89
all 1978
imp 1979 89
= 1936 51
imp 1981 89
all 1982
imp 1983 89
imp 1984 1290
v n14
* 5 1986
s 1987
+ 1988 1
= 1989 289
imp 1990 89
all 1991
imp 1992 89
+ 294 1987
= 127 1994
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
imp 1993 1999
imp 2000 89
imp 282 2001
imp 267 2002
all 2003
all 2004
imp 2005 325
imp 2006 89
imp 2007 89
imp 262 2008
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
= 7 283
imp 2017 89
all 2018
imp 2019 89
+ 283 1
= 2021 1484
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
imp 2016 2029
imp 2030 89
imp 2031 89
imp 1305 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1651 2040
imp 1980 2041
imp 2042 89
imp 1647 2043
imp 2044 89
imp 2045 89
imp 1985 2046
imp 2047 89
= 1606 5
imp 2049 89
all 2050
imp 2051 89
imp 1601 2052
imp 117 2053
imp 2048 2054
imp 1980 2055
all 2056
all 2057
= 228 283
imp 2059 89
all 2060
imp 2061 89
= 2021 51
imp 2063 89
all 2064
imp 2065 89
imp 2066 1290
v n15
* 5 2068
s 2069
+ 2070 1
= 2071 289
imp 2072 89
all 2073
imp 2074 89
+ 294 2069
= 127 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 282 2083
imp 267 2084
all 2085
all 2086
imp 2087 325
imp 2088 89
imp 2089 89
imp 262 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 89
all 2096
imp 2097 89
= 1341 1307
imp 2099 89
all 2100
imp 2101 89
imp 2102 89
imp 1340 2103
imp 2104 89
imp 2105 89
imp 2098 2106
imp 2107 89
imp 2108 89
imp 1305 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
imp 1304 2117
imp 2062 2118
imp 2119 89
imp 1296 2120
imp 2121 89
imp 2122 89
imp 2067 2123
imp 2124 89
imp 1682 811
imp 117 2126
imp 2125 2127
imp 2062 2128
all 2129
all 2130
all 2131
spec 1427 127 1448
spec 2132 112 2133
spec 2058 17 2134
spec 1976 5 2135
spec 1927 1 2136
mp 1300 2137 1448
mp 1368 2138 1448
mp 117 2139 1448
mp 336 2140 1448
mp 811 1889 2141
mp 180 1872 2142
intro 2143
mp 1867 1871 2144
intro 2145
intro 2146
intro 2147
intro 2148
gen 2149
gen 2150
gen 2151
gen 2152
gen 2153
mp 1437 1866 2154
intro 2155
imp 1295 89
imp 1565 191
imp 247 1617
imp 2159 89
imp 2160 89
all 2161
imp 2162 89
imp 2163 89
all 2164
imp 2165 89
imp 1300 2166
imp 1570 2167
imp 2168 89
imp 1745 2169
imp 2170 89
imp 2171 89
imp 2158 2172
imp 2173 89
imp 2174 2166
imp 1300 2175
imp 1570 2176
imp 1646 191
= 128 284
imp 2179 89
all 2180
imp 2181 89
imp 2182 89
imp 340 2183
imp 2184 89
imp 2185 89
imp 1682 2186
imp 2187 89
imp 2188 89
imp 247 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
imp 236 2197
imp 1651 2198
imp 2199 89
imp 246 2200
imp 2201 89
imp 2202 89
imp 2178 2203
imp 2204 89
imp 2205 2197
imp 236 2206
imp 1651 2207
all 2208
spec 374 127 1448
spec 2209 112 2210
spec 2177 17 2211
mp 1300 2212 1448
imp 1637 89
imp 2214 1517
spec 221 112 1448
spec 2215 51 2216
mp 2157 2217 1448
mp 1304 2213 2218
mp 1368 2219 1448
= 1341 112
imp 2221 89
all 2222
imp 2223 89
+ 914 1
= 2225 112
imp 2226 89
all 2227
imp 2228 89
* 17 847
= 1606 2230
imp 2231 89
all 2232
imp 2233 89
+ 2230 1
= 2235 5
imp 2236 89
all 2237
imp 2238 89
imp 2239 2052
imp 2234 2240
= 1936 17
imp 2242 89
all 2243
imp 2244 89
= 1936 5
imp 2246 89
all 2247
imp 2248 89
imp 108 2249
imp 2245 2250
all 2251
* 1 263
spec 125 341 1448
spec 2252 2253 2254
spec 2241 17 2255
mp 1345 2256 1448
imp 1205 1322
all 2258
all 2259
= 1454 1210
imp 2261 89
all 2262
imp 2263 89
+ 1215 341
= 17 2265
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
imp 2264 2270
imp 2271 89
imp 2272 89
imp 2260 2273
imp 2274 89
imp 2275 89
imp 262 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 89
all 2282
imp 2283 89
imp 948 1322
all 2285
all 2286
* 112 283
s 2288
+ 2289 1
= 2290 957
imp 2291 89
all 2292
imp 2293 89
+ 962 2288
= 17 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 2302 89
imp 2287 2303
imp 2304 89
imp 2305 89
imp 262 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
= 169 127
imp 2315 89
all 2316
imp 2317 89
= 376 700
imp 2319 89
all 2320
imp 2321 89
= 376 847
imp 2323 89
all 2324
imp 2325 89
= 308 341
imp 2327 89
all 2328
imp 2329 89
s 700
= 169 2331
imp 2332 89
all 2333
imp 2334 89
imp 2335 1587
all 2336
all 2337
* 127 1483
s 2339
+ 2340 1
s 740
* 2342 5
s 2343
= 2341 2344
imp 2345 89
all 2346
imp 2347 89
* 1 2344
+ 2349 2339
= 17 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 89
imp 2348 2355
imp 2356 89
imp 2357 89
imp 2338 2358
imp 2359 89
imp 2360 89
imp 262 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
= 169 283
imp 2370 89
all 2371
imp 2372 89
imp 2373 1587
all 2374
all 2375
* 2331 5
s 2377
= 308 2378
imp 2379 89
all 2380
imp 2381 89
* 1 2378
+ 2383 112
= 17 2384
imp 2385 89
all 2386
imp 2387 89
imp 2388 89
imp 2382 2389
imp 2390 89
imp 2391 89
imp 2376 2392
imp 2393 89
imp 2394 89
imp 262 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 2400 89
all 2401
imp 2402 89
imp 2403 2239
imp 2369 2404
imp 2330 2405
imp 2326 2406
= 376 283
imp 2408 89
all 2409
imp 2410 89
= 739 263
imp 2412 89
all 2413
imp 2414 89
s 847
= 169 2416
imp 2417 89
all 2418
imp 2419 89
imp 2420 1668
all 2421
all 2422
s 944
* 2424 5
s 2425
= 739 2426
imp 2427 89
all 2428
imp 2429 89
* 1 2426
+ 2431 127
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2430 2437
imp 2438 89
imp 2439 89
imp 2423 2440
imp 2441 89
imp 2442 89
imp 262 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
= 169 1483
imp 2452 89
all 2453
imp 2454 89
imp 2455 1668
all 2456
all 2457
* 2416 5
s 2459
= 308 2460
imp 2461 89
all 2462
imp 2463 89
* 1 2460
+ 2465 112
= 17 2466
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 2464 2471
imp 2472 89
imp 2473 89
imp 2458 2474
imp 2475 89
imp 2476 89
imp 262 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 108
imp 2451 2486
imp 2415 2487
imp 2411 2488
all 2489
= 376 1483
imp 2491 89
all 2492
imp 2493 89
= 1454 112
imp 2495 89
all 2496
imp 2497 89
s 283
= 169 2499
imp 2500 89
all 2501
imp 2502 89
imp 2503 2002
all 2504
all 2505
s 2331
* 2507 5
s 2508
= 739 2509
imp 2510 89
all 2511
imp 2512 89
* 1 2509
+ 2514 127
= 17 2515
imp 2516 89
all 2517
imp 2518 89
imp 2519 89
imp 2513 2520
imp 2521 89
imp 2522 89
imp 2506 2523
imp 2524 89
imp 2525 89
imp 262 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 1066 2002
all 2535
all 2536
imp 2537 1101
imp 2538 89
imp 2539 89
imp 262 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 108
imp 2534 2549
imp 2498 2550
imp 2494 2551
all 2552
all 2553
= 376 1306
imp 2555 89
all 2556
imp 2557 89
imp 1205 2084
all 2559
all 2560
imp 2561 1224
imp 2562 89
imp 2563 89
imp 262 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 1066 2084
all 2573
all 2574
imp 2575 1101
imp 2576 89
imp 2577 89
imp 262 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2586 108
imp 2572 2587
imp 132 2588
imp 2558 2589
all 2590
all 2591
all 2592
spec 1274 263 1448
spec 2593 6 2594
spec 2554 112 2595
spec 2490 2253 2596
spec 2407 17 2597
= 376 227
imp 2599 89
all 2600
imp 2601 89
imp 1783 380
imp 2602 2603
imp 108 380
imp 439 2605
all 2606
spec 125 51 1448
spec 2607 227 2608
spec 2604 263 2609
spec 102 51 1448
mp 2602 2610 2611
mp 1651 2612 1448
mp 2322 2598 2613
= 8 341
imp 2615 89
all 2616
imp 2617 89
= 1 168
refl 6
law 2620
subst 2619 6 127 1448 2621
subst 2618 127 6 2622 1448
mp 2318 2614 2623
imp 1066 1587
all 2625
all 2626
imp 2627 1101
imp 2628 89
imp 2629 89
imp 262 2630
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
* 112 1483
s 2639
+ 2640 1
= 2641 2344
imp 2642 89
all 2643
imp 2644 89
+ 2349 2639
= 17 2646
imp 2647 89
all 2648
imp 2649 89
imp 2650 89
imp 2645 2651
imp 2652 89
imp 2653 89
imp 2338 2654
imp 2655 89
imp 2656 89
imp 262 2657
imp 2658 89
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
all 2663
imp 2664 89
imp 2638 2665
imp 948 1668
all 2667
all 2668
* 112 1306
s 2670
+ 2671 1
= 2672 957
imp 2673 89
all 2674
imp 2675 89
+ 962 2670
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2683 89
imp 2684 89
imp 2669 2685
imp 2686 89
imp 2687 89
imp 262 2688
imp 2689 89
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
all 2694
imp 2695 89
imp 1682 2696
all 2697
spec 985 263 1448
spec 2698 5 2699
spec 2666 1 2700
mp 1336 2701 1448
mp 2314 2624 2702
mp 2284 2703 1448
mp 2229 2257 2704
intro 2705
mp 1345 1448 1448
intro 2707
intro 2708
mp 1347 1448 2709
intro 2710
dne 2711
mp 1345 2706 2712
intro 2713
mp 1340 1448 1448
intro 2715
intro 2716
mp 1347 1448 2717
intro 2718
dne 2719
mp 1340 2714 2720
intro 2721
mp 1348 1448 1448
intro 2723
intro 2724
mp 1350 1448 2725
intro 2726
dne 2727
mp 1348 2722 2728
intro 2729
mp 1336 1448 1448
intro 2731
intro 2732
mp 1350 1448 2733
intro 2734
dne 2735
mp 1336 2730 2736
intro 2737
mp 1351 1448 1448
intro 2739
intro 2740
mp 1353 1448 2741
intro 2742
dne 2743
mp 1351 2738 2744
intro 2745
mp 1305 1448 1448
intro 2747
intro 2748
mp 1353 1448 2749
intro 2750
dne 2751
mp 1305 2746 2752
intro 2753
mp 1354 2754 1448
mp 2224 1448 2755
intro 2756
gen 2757
mp 1356 1448 2758
intro 2759
dne 2760
mp 1967 1448 2761
intro 2762
gen 2763
mp 1359 2220 2764
intro 2765
dne 2766
mp 811 1448 2767
intro 2768
imp 380 1637
imp 1289 2770
= 1341 17
imp 2772 89
all 2773
imp 2774 89
imp 108 1971
imp 2775 2776
all 2777
spec 125 112 1448
spec 2778 51 2779
spec 2771 1 2780
mp 1295 2781 1448
imp 1923 380
imp 1336 380
all 2784
spec 1261 127 1448
spec 2604 127 2609
mp 2602 2787 2611
mp 1300 2788 1448
mp 1266 2786 2789
spec 2785 5 2790
spec 2783 1 2791
mp 336 2792 1448
mp 380 2782 2793
mp 811 1448 2794
intro 2795
mp 2157 2769 2796
intro 2797
dne 2798
intro 2799
intro 2800
intro 2801
intro 2802
gen 2803
gen 2804
gen 2805
gen 2806
gen 2807
mp 1428 2156 2808
intro 2809
imp 1388 1007
all 2811
all 2812
imp 2813 1407
imp 2814 89
imp 2815 89
imp 262 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
spec 56 1 1448
* 112 127
s 2826
+ 2827 1
= 2828 1393
imp 2829 89
all 2830
imp 2831 89
+ 1398 2826
= 17 2833
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 2832 2838
imp 2839 89
imp 2840 89
imp 2813 2841
imp 2842 89
imp 2843 89
imp 262 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 1034 2852
spec 985 1 1448
spec 984 0 2854
spec 2853 51 2855
spec 429 1 1448
mp 429 2856 2857
subst 2824 55 1 2825 2858
gen 2859
mp 1419 2810 2860
intro 2861
imp 896 89
imp 1882 89
imp 2864 467
spec 225 5 1448
spec 2865 17 2866
= 308 127
imp 2868 89
all 2869
imp 2870 89
imp 1923 1517
imp 2871 2872
imp 1909 2873
imp 1336 1340
imp 693 2875
imp 1963 2876
all 2877
imp 1601 1605
imp 896 2879
imp 2048 2880
all 2881
all 2882
imp 1682 340
imp 896 2884
imp 2125 2885
all 2886
all 2887
all 2888
spec 1375 127 1448
spec 2889 112 2890
spec 2883 17 2891
spec 2878 5 2892
spec 2874 1 2893
mp 1368 2894 1448
mp 896 2895 1448
mp 336 2896 1448
mp 340 1888 2897
mp 811 2898 1448
mp 180 1872 2899
intro 2900
mp 2863 2867 2901
intro 2902
intro 2903
intro 2904
gen 2905
gen 2906
gen 2907
gen 2908
gen 2909
mp 1384 2862 2910
intro 2911
imp 1289 89
= 308 263
imp 2914 89
all 2915
imp 2916 89
= 308 6
imp 2918 89
all 2919
imp 2920 89
= 739 168
imp 2922 89
all 2923
imp 2924 89
= 739 5
imp 2926 89
all 2927
imp 2928 89
imp 186 2929
imp 2925 2930
= 1454 17
imp 2932 89
all 2933
imp 2934 89
= 1454 5
imp 2936 89
all 2937
imp 2938 89
imp 108 2939
imp 2935 2940
all 2941
spec 125 168 1448
spec 2942 193 2943
spec 2931 341 2944
= 739 6
imp 2946 89
all 2947
imp 2948 89
imp 811 2949
spec 175 17 1448
spec 2950 1 2951
= 128 17
imp 2953 89
all 2954
imp 2955 89
= 1285 112
imp 2957 89
all 2958
imp 2959 89
+ 944 1
= 2961 2378
imp 2962 89
all 2963
imp 2964 89
+ 2383 263
= 17 2966
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
imp 2965 2971
imp 2972 89
imp 2973 89
imp 2376 2974
imp 2975 89
imp 2976 89
imp 262 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2638 811
imp 2985 2986
imp 2960 2987
imp 2326 2988
= 1341 127
imp 2990 89
all 2991
imp 2992 89
= 739 2460
imp 2994 89
all 2995
imp 2996 89
+ 2465 127
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 89
imp 2458 3006
imp 3007 89
imp 3008 89
imp 262 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
imp 1205 1668
all 3018
all 3019
= 308 1210
imp 3021 89
all 3022
imp 3023 89
+ 1215 112
= 17 3025
imp 3026 89
all 3027
imp 3028 89
imp 3029 89
imp 3024 3030
imp 3031 89
imp 3032 89
imp 3020 3033
imp 3034 89
imp 3035 89
imp 262 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 89
all 3042
imp 3043 89
imp 3044 108
imp 3017 3045
imp 2993 3046
imp 2411 3047
all 3048
= 1606 112
imp 3050 89
all 3051
imp 3052 89
= 169 1306
imp 3054 89
all 3055
imp 3056 89
imp 3057 2002
all 3058
all 3059
* 2499 5
s 3061
= 739 3062
imp 3063 89
all 3064
imp 3065 89
* 1 3062
+ 3067 127
= 17 3068
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
imp 3066 3073
imp 3074 89
imp 3075 89
imp 3060 3076
imp 3077 89
imp 3078 89
imp 262 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 3084 89
all 3085
imp 3086 89
imp 3087 2549
imp 3053 3088
imp 2494 3089
all 3090
all 3091
spec 2593 112 2594
spec 3092 5 3093
spec 3049 17 3094
spec 2989 1 3095
mp 2322 3096 2613
= 1454 6
imp 3098 89
all 3099
imp 3100 89
imp 3101 1637
spec 462 112 1448
spec 3102 5 3103
subst 2939 127 6 2622 1448
mp 2925 3104 3105
mp 2956 3097 3106
mp 2284 3107 1448
mp 1336 3108 1448
mp 121 2952 3109
mp 2921 2945 3110
mp 1340 3111 1448
intro 3112
mp 1345 3113 2712
intro 3114
mp 1340 3115 2720
intro 3116
mp 1348 3117 2728
intro 3118
mp 1336 3119 2736
intro 3120
mp 1351 3121 2744
intro 3122
mp 1305 3123 2752
intro 3124
mp 1354 3125 1448
mp 2917 1448 3126
intro 3127
gen 3128
mp 1356 1448 3129
intro 3130
dne 3131
mp 693 1448 3132
intro 3133
gen 3134
mp 1359 2220 3135
intro 3136
dne 3137
intro 3138
imp 1971 89
imp 3140 1340
spec 221 127 1448
spec 3141 51 3142
mp 2913 3143 1448
mp 1300 3139 3144
mp 340 1448 3145
intro 3146
= 169 17
imp 3148 89
all 3149
imp 3150 89
spec 181 5 1448
imp 811 1882
imp 2871 3153
= 739 17
imp 3155 89
all 3156
imp 3157 89
imp 108 2929
imp 3158 3159
all 3160
spec 125 6 1448
spec 3161 17 3162
spec 3154 5 3163
mp 896 3164 1448
= 1 112
imp 2174 191
imp 1289 3167
imp 2205 191
imp 245 3169
all 3170
spec 1279 127 1448
spec 3171 112 3172
spec 3168 17 3173
mp 1295 3174 1448
mp 1368 3175 1448
refl 17
law 3177
subst 3166 17 0 3176 3178
spec 97 5 1448
subst 467 0 17 3179 3180
mp 117 3165 3181
mp 3151 3152 3182
intro 3183
dne 3184
mp 340 1448 3185
intro 3186
mp 2157 3147 3187
intro 3188
dne 3189
mp 340 1448 3190
intro 3191
imp 1565 3167
imp 1646 3169
all 3194
spec 1283 127 1448
spec 3195 112 3196
spec 3193 17 3197
mp 1289 3198 1448
mp 1368 3199 1448
subst 3166 17 0 3200 3178
subst 467 0 17 3201 3180
mp 117 3165 3202
mp 3151 3152 3203
intro 3204
dne 3205
mp 340 1448 3206
intro 3207
mp 2913 3192 3208
intro 3209
dne 3210
intro 3211
intro 3212
intro 3213
gen 3214
gen 3215
gen 3216
gen 3217
gen 3218
mp 1376 2912 3219
intro 3220
mp 241 1448 1448
intro 3222
intro 3223
mp 368 1448 3224
intro 3225
dne 3226
mp 240 3227 1448
intro 3228
intro 3229
gen 3230
gen 3231
gen 3232
mp 1284 3221 3233
intro 3234
mp 366 1448 1448
intro 3236
intro 3237
mp 368 1448 3238
intro 3239
dne 3240
mp 246 1448 1448
intro 3242
intro 3243
mp 365 3241 3244
intro 3245
dne 3246
mp 245 3247 1448
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
mp 1280 3235 3253
intro 3254
= 448 5
imp 3256 89
all 3257
imp 3258 89
imp 192 121
imp 3259 3260
spec 394 5 1448
spec 3261 1 3262
= 1285 127
imp 3264 89
all 3265
imp 3266 89
imp 2373 1499
all 3268
all 3269
= 1454 2378
imp 3271 89
all 3272
imp 3273 89
+ 2383 341
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3274 3280
imp 3281 89
imp 3282 89
imp 3270 3283
imp 3284 89
imp 3285 89
imp 262 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 1205 1499
all 3295
all 3296
imp 3297 3033
imp 3298 89
imp 3299 89
imp 262 3300
imp 3301 89
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 3259
imp 3294 3309
imp 3267 3310
= 1341 341
imp 3312 89
all 3313
imp 3314 89
imp 2455 1322
all 3316
all 3317
imp 3318 3006
imp 3319 89
imp 3320 89
imp 262 3321
imp 3322 89
imp 3323 89
all 3324
imp 3325 89
imp 3326 89
all 3327
imp 3328 89
imp 2373 1322
all 3330
all 3331
imp 3332 2392
imp 3333 89
imp 3334 89
imp 262 3335
imp 3336 89
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 391
imp 3329 3344
imp 3315 3345
all 3346
imp 3057 1587
all 3348
all 3349
imp 3350 3076
imp 3351 89
imp 3352 89
imp 262 3353
imp 3354 89
imp 3355 89
all 3356
imp 3357 89
imp 3358 89
all 3359
imp 3360 89
imp 2638 391
imp 3361 3362
imp 3053 3363
all 3364
all 3365
imp 3020 1224
imp 3367 89
imp 3368 89
imp 262 3369
imp 3370 89
imp 3371 89
all 3372
imp 3373 89
imp 3374 89
all 3375
imp 3376 89
imp 1066 1668
all 3378
all 3379
imp 3380 1101
imp 3381 89
imp 3382 89
imp 262 3383
imp 3384 89
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
all 3389
imp 3390 89
imp 3391 391
imp 3377 3392
imp 132 3393
all 3394
all 3395
all 3396
spec 1256 127 1448
spec 3397 112 3398
spec 3366 17 3399
spec 3347 5 3400
spec 3311 1 3401
mp 132 3402 1448
mp 1235 3403 1448
mp 1249 3404 1448
mp 391 3263 3405
= 0 1
imp 3407 89
imp 380 3408
spec 189 0 1448
spec 3409 1 3410
imp 3308 380
mp 1266 2786 1448
spec 2785 17 3413
spec 3412 1 3414
mp 1249 3415 1448
mp 380 3411 3416
= 1 5
refl 1
law 3419
subst 3418 1 0 1448 3420
mp 3407 3417 3421
intro 3422
mp 192 3406 3423
intro 3424
intro 3425
intro 3426
intro 3427
gen 3428
gen 3429
gen 3430
gen 3431
gen 3432
mp 1275 3255 3433
intro 3434
imp 1062 380
all 3436
imp 1259 3437
all 3438
imp 1034 380
all 3440
ind 1259
imp 1807 1023
imp 3443 89
imp 3444 89
imp 262 3445
imp 3446 89
imp 3447 89
all 3448
imp 3449 89
imp 3450 89
all 3451
imp 3452 89
imp 3453 1035
spec 1037 5 1448
spec 3454 1 3455
mp 1034 3456 1448
subst 3418 1 51 3457 3420
spec 92 51 1448
subst 380 51 1 3458 3459
intro 3460
gen 3461
mp 3441 3442 3462
imp 2335 1082
all 3464
all 3465
= 308 2344
imp 3467 89
all 3468
imp 3469 89
+ 2349 112
= 17 3471
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
imp 3470 3476
imp 3477 89
imp 3478 89
imp 3466 3479
imp 3480 89
imp 3481 89
imp 262 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1208 3033
imp 3491 89
imp 3492 89
imp 262 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 3498 89
all 3499
imp 3500 89
* 1 127
= 5 3502
imp 3503 89
imp 3501 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3490 3509
imp 948 303
all 3511
all 3512
imp 3513 1051
imp 3514 89
imp 3515 89
imp 262 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 3521 89
all 3522
imp 3523 89
* 1 341
= 5 3525
imp 3526 89
imp 1923 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3524 3532
all 3533
spec 1123 17 1448
spec 3534 5 3535
spec 3510 1 3536
mp 1062 3537 1448
= 1 17
mp 1114 1448 1448
intro 3540
intro 3541
mp 1116 1448 3542
intro 3543
dne 3544
refl 5
law 3546
subst 3539 5 1113 3545 3547
spec 446 1 1448
spec 445 112 3549
imp 3501 380
spec 3551 1 1448
mp 1112 1448 1448
intro 3553
intro 3554
mp 1116 1448 3555
intro 3556
dne 3557
mp 1112 3552 3558
mp 380 3550 3559
mp 546 3560 1448
subst 380 1113 5 3548 3561
mp 439 1448 3562
intro 3563
gen 3564
mp 1119 3538 3565
intro 3566
dne 3567
intro 3568
gen 3569
intro 3570
gen 3571
mp 3439 3463 3572
intro 3573
gen 3574
mp 1262 3435 3575
intro 3576
imp 1336 89
all 3578
imp 1601 89
all 3580
imp 3581 89
spec 990 341 1448
spec 3582 1 3583
* 127 1
= 3585 112
imp 3586 89
all 3587
imp 3588 89
* 341 1
= 3590 5
imp 3591 89
all 3592
imp 3593 89
imp 3332 3283
imp 3595 89
imp 3596 89
imp 262 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
* 263 112
s 3606
+ 3607 1
= 3608 2378
imp 3609 89
all 3610
imp 3611 89
+ 2383 3606
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 3332 3621
imp 3622 89
imp 3623 89
imp 262 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 2455 1587
all 3633
all 3634
* 700 127
s 3636
+ 3637 1
= 3638 2460
imp 3639 89
all 3640
imp 3641 89
+ 2465 3636
= 17 3643
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
imp 3642 3648
imp 3649 89
imp 3650 89
imp 3635 3651
imp 3652 89
imp 3653 89
imp 262 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3635 2474
imp 3663 89
imp 3664 89
imp 262 3665
imp 3666 89
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
* 127 5
= 3674 1
imp 3673 3675
imp 3662 3676
imp 3057 1668
all 3678
all 3679
imp 3680 3076
imp 3681 89
imp 3682 89
imp 262 3683
imp 3684 89
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
= 308 3062
imp 3692 89
all 3693
imp 3694 89
+ 3067 112
= 17 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
imp 3695 3701
imp 3702 89
imp 3703 89
imp 3680 3704
imp 3705 89
imp 3706 89
imp 262 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 104
imp 3691 3716
all 3717
imp 2537 1137
imp 3719 89
imp 3720 89
imp 262 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 2548 104
imp 3729 3730
all 3731
all 3732
spec 1153 263 1448
spec 3733 127 3734
spec 3718 448 3735
spec 3677 17 3736
imp 693 1587
all 3738
all 3739
* 307 5
s 3741
= 3638 3742
imp 3743 89
all 3744
imp 3745 89
* 1 3742
+ 3747 3636
= 17 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3746 3753
imp 3754 89
imp 3755 89
imp 3740 3756
imp 3757 89
imp 3758 89
imp 262 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
+ 1306 700
= 169 3768
imp 3769 89
all 3770
imp 3771 89
imp 3772 1587
all 3773
all 3774
* 700 112
s 3776
+ 3777 1
+ 283 341
s 3779
* 3780 5
s 3781
= 3778 3782
imp 3783 89
all 3784
imp 3785 89
* 1 3782
+ 3787 3776
= 17 3788
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
imp 3786 3793
imp 3794 89
imp 3795 89
imp 3775 3796
imp 3797 89
imp 3798 89
imp 262 3799
imp 3800 89
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 2638 3807
+ 1571 263
= 169 3809
imp 3810 89
all 3811
imp 3812 89
imp 3813 1668
all 3814
all 3815
* 847 112
s 3817
+ 3818 1
+ 1483 127
s 3820
* 3821 5
s 3822
= 3819 3823
imp 3824 89
all 3825
imp 3826 89
* 1 3823
+ 3828 3817
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3827 3834
imp 3835 89
imp 3836 89
imp 3816 3837
imp 3838 89
imp 3839 89
imp 262 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 1682 3848
all 3849
= 2961 2460
imp 3851 89
all 3852
imp 3853 89
+ 2465 263
= 17 3855
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
imp 3854 3860
imp 3861 89
imp 3862 89
imp 3318 3863
imp 3864 89
imp 3865 89
imp 262 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
imp 3871 89
all 3872
imp 3873 89
imp 3350 3704
imp 3875 89
imp 3876 89
imp 262 3877
imp 3878 89
imp 3879 89
all 3880
imp 3881 89
imp 3882 89
all 3883
imp 3884 89
+ 1652 263
= 169 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 2002
all 3891
all 3892
+ 1306 127
s 3894
* 3895 5
s 3896
= 1165 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 1163
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
imp 3910 89
imp 3893 3911
imp 3912 89
imp 3913 89
imp 262 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
all 3920
imp 3921 89
imp 2016 3922
all 3923
all 3924
imp 3885 3925
imp 1159 2084
all 3927
all 3928
imp 3929 1183
imp 3930 89
imp 3931 89
imp 262 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3937 89
all 3938
imp 3939 89
imp 2098 3940
all 3941
all 3942
imp 1682 3943
all 3944
spec 1200 263 1448
spec 3945 341 3946
spec 3926 112 3947
mp 3874 3948 1448
spec 3850 5 3949
spec 3808 1 3950
mp 1336 3951 1448
subst 3767 657 127 1448 3952
mp 3632 3737 3953
mp 3605 3954 1448
= 448 448
= 3585 3674
imp 3957 89
spec 3958 1 1448
refl 448
law 3960
mp 3956 3959 3961
intro 3962
subst 3594 448 17 3955 3963
mp 3589 1448 3964
intro 3965
gen 3966
mp 3579 3584 3967
intro 3968
dne 3969
mp 452 1448 3970
intro 3971
gen 3972
mp 131 1448 3973
intro 3974
dne 3975
intro 3976
intro 3977
intro 3978
gen 3979
gen 3980
gen 3981
gen 3982
gen 3983
mp 1257 3577 3984
intro 3985
+ 847 944
= 169 3987
imp 3988 89
all 3989
imp 3990 89
imp 3991 303
all 3992
all 3993
+ 263 309
s 3995
* 3996 5
s 3997
= 1165 3998
imp 3999 89
all 4000
imp 4001 89
* 1 3998
+ 4003 1163
= 17 4004
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
imp 4002 4009
imp 4010 89
imp 4011 89
imp 3994 4012
imp 4013 89
imp 4014 89
imp 262 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 3524 4023
all 4024
imp 1196 4025
all 4026
+ 700 0
= 169 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 1082
all 4033
all 4034
* 127 112
s 4036
+ 4037 1
+ 341 0
s 4039
* 4040 5
s 4041
= 4038 4042
imp 4043 89
all 4044
imp 4045 89
* 1 4042
+ 4047 4036
= 17 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 89
imp 4046 4053
imp 4054 89
imp 4055 89
imp 4035 4056
imp 4057 89
imp 4058 89
imp 262 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 1832 4067
all 4068
ind 1196
+ 847 0
= 169 4071
imp 4072 89
all 4073
imp 4074 89
imp 4075 303
all 4076
all 4077
+ 263 0
s 4079
* 4080 5
s 4081
= 308 4082
imp 4083 89
all 4084
imp 4085 89
* 1 4082
+ 4087 112
= 17 4088
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
imp 4086 4093
imp 4094 89
imp 4095 89
imp 4078 4096
imp 4097 89
imp 4098 89
imp 262 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
= 1 69
= 70 17
imp 399 303
all 4110
all 4111
imp 4112 1023
imp 4113 89
imp 4114 89
imp 262 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4123 1035
spec 1037 112 1448
spec 4124 1 4125
mp 1832 4126 1448
subst 3418 1 51 4127 3420
spec 53 5 1448
subst 4109 51 1 4128 4129
refl 59
law 4131
subst 4108 59 5 4130 4132
imp 693 303
all 4134
all 4135
= 1454 3742
imp 4137 89
all 4138
imp 4139 89
+ 3747 341
= 17 4141
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
imp 4140 4146
imp 4147 89
imp 4148 89
imp 4136 4149
imp 4150 89
imp 4151 89
imp 262 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
+ 17 0
+ 112 0
= 1 4162
add0 17
law 4164
refl 4161
law 4166
subst 4163 4161 17 4165 4167
subst 4160 17 4161 4168 1448
subst 4107 5 59 4133 4169
intro 4170
gen 4171
mp 4069 4070 4172
imp 2335 1499
all 4174
all 4175
imp 4176 3479
imp 4177 89
imp 4178 89
imp 262 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4184 89
all 4185
imp 4186 89
imp 2260 3033
imp 4188 89
imp 4189 89
imp 262 4190
imp 4191 89
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
= 5 2253
imp 4199 89
imp 4198 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 4187 4205
imp 2287 1051
imp 4207 89
imp 4208 89
imp 262 4209
imp 4210 89
imp 4211 89
all 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
* 1 700
= 5 4218
imp 4219 89
imp 2638 4220
imp 4221 89
imp 4222 89
all 4223
imp 4224 89
imp 4217 4225
all 4226
spec 1123 127 1448
spec 4227 5 4228
spec 4206 1 4229
mp 3524 4230 1448
+ 283 2331
= 169 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 1499
all 4237
all 4238
* 263 127
s 4240
+ 4241 1
+ 700 740
s 4243
* 4244 5
s 4245
= 4242 4246
imp 4247 89
all 4248
imp 4249 89
* 1 4246
+ 4251 4240
= 17 4252
imp 4253 89
all 4254
imp 4255 89
imp 4256 89
imp 4250 4257
imp 4258 89
imp 4259 89
imp 4239 4260
imp 4261 89
imp 4262 89
imp 262 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
+ 1483 2416
= 169 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 1322
all 4277
all 4278
s 3987
* 4280 5
s 4281
= 308 4282
imp 4283 89
all 4284
imp 4285 89
* 1 4282
+ 4287 112
= 17 4288
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4286 4293
imp 4294 89
imp 4295 89
imp 4279 4296
imp 4297 89
imp 4298 89
imp 262 4299
imp 4300 89
imp 4301 89
all 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
* 448 341
* 3674 263
= 4309 1
* 112 3525
* 127 992
= 4312 3585
subst 3539 5 3525 1448 3547
refl 4311
law 4315
subst 4313 3525 5 4314 4316
* 1 952
= 1 4312
= 4312 1
* 1113 341
* 5 127
* 4322 1
* 5 3585
= 4323 4324
spec 86 1 1448
spec 85 112 4326
spec 4325 341 4327
= 4309 2253
= 3585 3502
spec 66 112 1448
spec 4330 1 4331
refl 4308
law 4333
subst 4329 448 1113 4332 4334
= 1 4309
* 3674 1
* 127 59
= 4337 4338
* 341 5
* 4340 1
* 341 59
= 4341 4342
all 4343
spec 86 112 1448
spec 4344 1 4345
spec 4339 341 4346
subst 4336 4308 4311 4347 4334
subst 4320 4308 4321 4335 4348
subst 4320 4321 4318 4328 4349
subst 4319 4311 4318 4350 4316
subst 4310 4321 4318 4328 4335
subst 4310 4318 4311 4351 4352
subst 4310 4311 148 4317 4353
imp 693 1322
all 4355
all 4356
* 3636 283
s 4358
+ 4359 1
= 4360 3742
imp 4361 89
all 4362
imp 4363 89
+ 3747 4358
= 17 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
imp 4364 4370
imp 4371 89
imp 4372 89
imp 4357 4373
imp 4374 89
imp 4375 89
imp 262 4376
imp 4377 89
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
s 133
+ 127 168
+ 341 112
s 4387
= 4388 1
+ 17 127
+ 51 4390
+ 341 307
= 1 4392
= 4392 1
+ 51 17
+ 127 4395
+ 51 112
+ 341 4397
= 4398 1
+ 51 133
+ 51 4387
= 4401 376
+ 1 341
= 1285 4403
spec 15 127 1448
spec 4404 17 4405
refl 4400
law 4407
subst 4402 133 4390 4406 4408
+ 341 376
+ 51 1285
= 4410 4411
+ 263 8
+ 5 1341
= 4413 4414
all 4415
spec 34 127 1448
spec 4416 51 4417
spec 4412 17 4418
subst 4399 4400 4391 4409 4419
= 4392 1285
= 307 1
+ 17 51
+ 1 112
= 113 4424
spec 15 17 1448
spec 4425 51 4426
+ 112 51
= 1 4428
= 4428 1
s 4161
s 4162
= 4432 193
refl 4431
law 4434
subst 4433 4161 17 4165 4435
addS 17 0
law 4437
subst 4430 4431 168 4436 4438
refl 4423
law 4440
subst 4429 4423 168 4439 4441
subst 4422 4423 4395 4427 4442
refl 4386
law 4444
subst 4421 168 4395 4443 4445
subst 4394 4396 4391 4420 4446
subst 4393 4386 4391 4447 4445
+ 4390 51
+ 112 341
+ 4450 51
= 4451 1
+ 51 127
+ 17 4453
+ 112 376
+ 51 113
= 4455 4456
+ 127 8
+ 5 128
= 4458 4459
all 4460
spec 34 17 1448
spec 4461 51 4462
spec 4457 127 4463
+ 127 51
+ 17 4465
+ 341 51
+ 112 4467
= 4468 113
spec 4404 51 4405
refl 4466
law 4471
subst 4469 4465 4453 4470 4472
+ 4450 1
+ 112 1285
= 4474 4475
+ 127 5
+ 4477 1
= 4478 4458
all 4479
spec 23 17 1448
spec 4480 127 4481
spec 4476 51 4482
subst 4452 4466 4454 4473 4483
subst 4452 4454 4391 4464 4484
s 4390
= 1 4451
+ 4390 0
s 4488
+ 4450 0
s 4490
= 4491 193
add0 4390
law 4493
refl 4489
law 4495
subst 4492 4488 4390 4494 4496
addS 4390 0
law 4498
subst 4452 4489 4486 4497 4499
refl 4449
law 4501
subst 4487 4449 4486 4500 4502
= 4388 193
refl 4385
law 4505
subst 4504 133 4390 4406 4506
subst 4389 4486 4449 4503 4507
subst 4389 4449 4391 4485 4508
subst 4389 4391 4386 4448 4509
+ 283 700
= 169 4511
imp 4512 89
all 4513
imp 4514 89
imp 4515 1499
all 4516
all 4517
+ 700 341
s 4519
* 4520 5
s 4521
= 3608 4522
imp 4523 89
all 4524
imp 4525 89
* 1 4522
+ 4527 3606
= 17 4528
imp 4529 89
all 4530
imp 4531 89
imp 4532 89
imp 4526 4533
imp 4534 89
imp 4535 89
imp 4518 4536
imp 4537 89
imp 4538 89
imp 262 4539
imp 4540 89
imp 4541 89
all 4542
imp 4543 89
imp 4544 89
all 4545
imp 4546 89
+ 1483 847
= 169 4548
imp 4549 89
all 4550
imp 4551 89
imp 4552 1322
all 4553
all 4554
s 1155
* 4556 5
s 4557
= 308 4558
imp 4559 89
all 4560
imp 4561 89
* 1 4558
+ 4563 112
= 17 4564
imp 4565 89
all 4566
imp 4567 89
imp 4568 89
imp 4562 4569
imp 4570 89
imp 4571 89
imp 4555 4572
imp 4573 89
imp 4574 89
imp 262 4575
imp 4576 89
imp 4577 89
all 4578
imp 4579 89
imp 4580 89
all 4581
imp 4582 89
s 4548
= 169 4584
imp 4585 89
all 4586
imp 4587 89
imp 4588 1322
all 4589
all 4590
s 4556
* 4592 5
s 4593
= 2290 4594
imp 4595 89
all 4596
imp 4597 89
* 1 4594
+ 4599 2288
= 17 4600
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
imp 4598 4605
imp 4606 89
imp 4607 89
imp 4591 4608
imp 4609 89
imp 4610 89
imp 262 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4583 4619
imp 948 1587
all 4621
all 4622
= 2641 957
imp 4624 89
all 4625
imp 4626 89
+ 962 2639
= 17 4628
imp 4629 89
all 4630
imp 4631 89
imp 4632 89
imp 4627 4633
imp 4634 89
imp 4635 89
imp 4623 4636
imp 4637 89
imp 4638 89
imp 262 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
imp 1601 4647
all 4648
spec 985 341 1448
spec 4649 133 4650
spec 4620 448 4651
= 3778 4558
imp 4653 89
all 4654
imp 4655 89
+ 4563 3776
= 17 4657
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
imp 4656 4662
imp 4663 89
imp 4664 89
imp 4555 4665
imp 4666 89
imp 4667 89
imp 262 4668
imp 4669 89
imp 4670 89
all 4671
imp 4672 89
imp 4673 89
all 4674
imp 4675 89
imp 4198 4676
spec 4677 1 1448
mp 1923 4678 1448
mp 4547 4652 4679
subst 4384 4385 4386 4510 4680
subst 4307 4308 148 4354 4681
intro 4682
mp 3526 1448 1448
intro 4684
intro 4685
mp 3528 1448 4686
intro 4687
dne 4688
mp 3526 4683 4689
intro 4690
mp 1923 1448 1448
intro 4692
intro 4693
mp 3528 1448 4694
intro 4695
dne 4696
mp 1923 4691 4697
intro 4698
mp 3529 4699 1448
mp 4271 1448 4700
intro 4701
gen 4702
mp 3531 4231 4703
intro 4704
dne 4705
intro 4706
gen 4707
intro 4708
gen 4709
mp 4027 4173 4710
intro 4711
gen 4712
gen 4713
gen 4714
mp 1201 3986 4715
intro 4716
= 739 2344
imp 4718 89
all 4719
imp 4720 89
+ 2349 127
= 17 4722
imp 4723 89
all 4724
imp 4725 89
imp 4726 89
imp 4721 4727
imp 4728 89
imp 4729 89
imp 3466 4730
imp 4731 89
imp 4732 89
imp 262 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 3490 104
imp 4741 4742
all 4743
all 4744
imp 1152 4745
all 4746
= 739 249
imp 4748 89
all 4749
imp 4750 89
+ 254 127
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4751 4757
imp 4758 89
imp 4759 89
imp 1807 4760
imp 4761 89
imp 4762 89
imp 262 4763
imp 4764 89
imp 4765 89
all 4766
imp 4767 89
imp 4768 89
all 4769
imp 4770 89
imp 3453 104
imp 4771 4772
all 4773
all 4774
ind 1152
= 17 1
imp 1832 1035
spec 1037 17 1448
spec 4778 1 4779
mp 3453 4780 1448
subst 3418 1 51 4781 3420
spec 4778 5 4779
mp 4771 4783 1448
subst 4777 51 1 4782 4784
intro 4785
intro 4786
gen 4787
gen 4788
mp 4775 4776 4789
= 17 3502
imp 4791 89
imp 3501 4792
imp 4793 89
imp 4794 89
all 4795
imp 2420 303
all 4797
all 4798
= 308 2426
imp 4800 89
all 4801
imp 4802 89
+ 2431 112
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4803 4809
imp 4810 89
imp 4811 89
imp 4799 4812
imp 4813 89
imp 4814 89
imp 262 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 3270 2392
imp 4824 89
imp 4825 89
imp 262 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
imp 4831 89
all 4832
imp 4833 89
imp 4834 3527
imp 4835 89
imp 4836 89
all 4837
imp 4838 89
imp 4823 4839
imp 948 1499
all 4841
all 4842
imp 4843 1051
imp 4844 89
imp 4845 89
imp 262 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 1066 1322
all 4855
all 4856
imp 4857 1101
imp 4858 89
imp 4859 89
imp 262 4860
imp 4861 89
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 4200
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4854 4873
all 4874
spec 1123 112 1448
spec 4875 17 4876
spec 4840 5 4877
mp 4741 4878 1448
= 17 3525
imp 4880 89
imp 4834 4881
imp 4882 89
imp 4883 89
all 4884
imp 4799 2440
imp 4886 89
imp 4887 89
imp 262 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 2503 1499
all 4897
all 4898
= 308 2509
imp 4900 89
all 4901
imp 4902 89
+ 2514 112
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4903 4909
imp 4910 89
imp 4911 89
imp 4899 4912
imp 4913 89
imp 4914 89
imp 262 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 3318 2474
imp 4924 89
imp 4925 89
imp 262 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 4200
imp 4935 89
imp 4936 89
all 4937
imp 4938 89
imp 4923 4939
spec 4227 112 4228
spec 4940 5 4941
mp 4896 4942 1448
= 112 17
= 127 1
* 17 263
= 4946 1
mp 4880 1448 1448
intro 4948
intro 4949
mp 4882 1448 4950
intro 4951
dne 4952
subst 3166 17 3525 4953 3178
= 4946 2253
= 739 2378
imp 4956 89
all 4957
imp 4958 89
+ 2383 127
= 17 4960
imp 4961 89
all 4962
imp 4963 89
imp 4964 89
imp 4959 4965
imp 4966 89
imp 4967 89
imp 3270 4968
imp 4969 89
imp 4970 89
imp 262 4971
imp 4972 89
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
= 1454 2460
imp 4980 89
all 4981
imp 4982 89
+ 2465 341
= 17 4984
imp 4985 89
all 4986
imp 4987 89
imp 4988 89
imp 4983 4989
imp 4990 89
imp 4991 89
imp 3318 4992
imp 4993 89
imp 4994 89
imp 262 4995
imp 4996 89
imp 4997 89
all 4998
imp 4999 89
imp 5000 89
all 5001
imp 5002 89
imp 4934 4777
imp 5003 5004
imp 3885 104
imp 3361 5006
all 5007
spec 5008 5 1448
spec 5005 1 5009
= 112 342
imp 5011 89
imp 4979 5012
mp 4979 1448 1448
intro 5014
intro 5015
mp 5013 1448 5016
intro 5017
dne 5018
mp 4979 5010 5019
mp 4834 1448 1448
intro 5021
intro 5022
mp 4882 1448 5023
intro 5024
dne 5025
mp 4834 5020 5026
refl 342
law 5028
subst 4955 5 1 5027 5029
subst 4947 3525 17 4954 5030
mp 5011 1448 1448
intro 5032
intro 5033
mp 5013 1448 5034
intro 5035
dne 5036
subst 4945 342 17 5031 5037
mp 4944 1448 5038
intro 5039
gen 5040
mp 4885 4943 5041
intro 5042
dne 5043
mp 37 1448 5044
intro 5045
gen 5046
mp 4796 4879 5047
intro 5048
dne 5049
intro 5050
intro 5051
gen 5052
gen 5053
intro 5054
gen 5055
mp 4747 4790 5056
gen 5057
mp 1154 4717 5058
intro 5059
imp 4796 89
= 112 3525
imp 5062 89
imp 4834 5063
imp 5064 89
imp 5065 89
all 5066
imp 5067 89
* 740 17
s 5069
= 7 5070
imp 5071 89
all 5072
imp 5073 89
* 1 5070
+ 5075 5
= 112 5076
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
imp 5074 5081
imp 5082 89
imp 5083 89
all 5084
= 341 275
imp 5086 89
all 5087
imp 5088 89
imp 5089 89
imp 273 5090
imp 5091 89
imp 5092 89
all 5093
imp 5094 89
all 5095
spec 522 5 1448
spec 5096 1 5097
spec 520 112 5098
= 127 2253
imp 5100 89
imp 4934 5101
imp 5102 89
imp 5103 89
all 5104
imp 5105 89
spec 5104 1 1448
= 127 255
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
imp 253 5112
imp 5113 89
= 263 275
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 273 5119
imp 5120 89
= 263 295
imp 5122 89
all 5123
imp 5124 89
imp 5125 89
imp 293 5126
imp 5127 89
imp 5121 5128
imp 1205 5129
all 5130
all 5131
= 169 1210
imp 5133 89
all 5134
imp 5135 89
+ 1215 17
= 127 5137
imp 5138 89
all 5139
imp 5140 89
imp 5141 89
imp 5136 5142
imp 5143 89
imp 5144 89
imp 5132 5145
imp 5146 89
imp 5147 89
imp 5114 5148
imp 5149 89
imp 5150 89
all 5151
imp 5152 89
spec 4832 17 1448
* 51 17
s 5155
= 228 5156
imp 5157 89
all 5158
imp 5159 89
* 1 5156
+ 5161 51
= 112 5162
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
imp 5160 5167
imp 5168 89
* 287 127
s 5170
= 1069 5171
imp 5172 89
all 5173
imp 5174 89
* 1 5171
+ 5176 1067
= 341 5177
imp 5178 89
all 5179
imp 5180 89
imp 5181 89
imp 5175 5182
imp 5183 89
imp 903 5184
imp 1066 5185
all 5186
all 5187
imp 5188 5084
imp 5189 89
imp 5190 89
imp 5169 5191
imp 5192 89
spec 5151 5 1448
mp 5169 1448 1448
= 308 2416
imp 5196 89
all 5197
imp 5198 89
= 7 566
imp 5200 89
all 5201
imp 5202 89
* 1 566
+ 5204 5
= 263 5205
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
imp 5203 5210
imp 5211 89
s 307
* 5213 341
s 5214
= 286 5215
imp 5216 89
all 5217
imp 5218 89
* 1 5215
+ 5220 284
= 263 5221
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
imp 5219 5226
imp 5227 89
imp 5212 5228
imp 5199 5229
* 287 263
s 5231
= 1486 5232
imp 5233 89
all 5234
imp 5235 89
* 1 5232
+ 5237 1484
= 700 5238
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
imp 5236 5243
imp 5244 89
imp 709 5245
imp 2503 5246
all 5247
spec 5248 5 1448
spec 5230 1 5249
= 1606 2331
imp 5251 89
all 5252
imp 5253 89
= 308 847
imp 5255 89
all 5256
imp 5257 89
imp 2249 1882
imp 5258 5259
spec 3161 263 3162
spec 5260 944 5261
mp 1066 5262 1448
spec 102 263 1448
mp 5254 5263 5264
mp 2335 5250 5265
mp 903 5266 1448
intro 5267
intro 5268
gen 5269
gen 5270
mp 5188 1448 5271
mp 5083 5272 1448
intro 5273
mp 5190 5195 5274
intro 5275
mp 5193 5194 5276
intro 5277
mp 5153 5154 5278
intro 5279
mp 4834 1448 5280
* 2342 17
s 5282
= 994 5283
imp 5284 89
all 5285
imp 5286 89
* 1 5283
+ 5288 992
= 112 5289
imp 5290 89
all 5291
imp 5292 89
imp 5293 89
imp 5287 5294
imp 5295 89
= 739 5283
imp 5297 89
all 5298
imp 5299 89
+ 5288 127
= 112 5301
imp 5302 89
all 5303
imp 5304 89
imp 5305 89
imp 5300 5306
imp 5307 89
* 2424 112
s 5309
= 1454 5310
imp 5311 89
all 5312
imp 5313 89
* 1 5310
+ 5315 341
= 127 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5314 5321
imp 5322 89
= 7 5310
imp 5324 89
all 5325
imp 5326 89
+ 5315 5
= 127 5328
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
imp 5327 5333
imp 5334 89
imp 5335 4945
imp 5323 5336
* 2507 127
s 5338
= 169 5339
imp 5340 89
all 5341
imp 5342 89
* 1 5339
+ 5344 17
= 341 5345
imp 5346 89
all 5347
imp 5348 89
imp 5349 89
imp 5343 5350
imp 5351 89
= 7 5339
imp 5353 89
all 5354
imp 5355 89
+ 5344 5
= 341 5357
imp 5358 89
all 5359
imp 5360 89
imp 5361 89
imp 5356 5362
imp 5363 89
imp 5364 104
imp 5352 5365
all 5366
= 169 566
imp 5368 89
all 5369
imp 5370 89
+ 5204 17
= 263 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5212 104
imp 5379 5380
all 5381
all 5382
= 700 644
imp 5384 89
all 5385
imp 5386 89
imp 5387 89
imp 642 5388
imp 5389 89
= 700 793
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
imp 792 5395
imp 5396 89
imp 5397 104
imp 5390 5398
all 5399
all 5400
all 5401
spec 806 17 1448
spec 5402 5 5403
spec 5383 309 5404
spec 5367 112 5405
spec 5337 3525 5406
mp 5308 5407 1448
= 1454 740
imp 5409 89
all 5410
imp 5411 89
= 2961 944
imp 5413 89
all 5414
imp 5415 89
* 944 112
s 5417
= 7 5418
imp 5419 89
all 5420
imp 5421 89
* 1 5418
+ 5423 5
= 127 5424
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5422 5429
imp 5430 89
= 916 5310
imp 5432 89
all 5433
imp 5434 89
+ 5315 914
= 127 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5431 5443
imp 5416 5444
imp 2335 5185
all 5446
spec 5447 127 1448
spec 5445 1 5448
spec 92 309 1448
mp 5412 5449 5450
mp 5083 5451 1448
mp 5296 5408 5452
mp 5062 5281 5453
intro 5454
mp 5065 5107 5455
intro 5456
mp 5106 1448 5457
intro 5458
gen 5459
mp 5085 5099 5460
intro 5461
dne 5462
intro 5463
mp 1050 1448 1448
intro 5465
intro 5466
mp 1052 1448 5467
intro 5468
dne 5469
mp 1050 5464 5470
intro 5471
mp 951 1448 1448
intro 5473
intro 5474
mp 1052 1448 5475
intro 5476
dne 5477
mp 951 5472 5478
intro 5479
mp 1053 1448 1448
intro 5481
intro 5482
mp 1055 1448 5483
intro 5484
dne 5485
mp 1053 5480 5486
intro 5487
mp 262 1448 1448
intro 5489
intro 5490
mp 1055 1448 5491
intro 5492
dne 5493
mp 262 5488 5494
intro 5495
mp 1056 5496 1448
mp 5068 1448 5497
intro 5498
gen 5499
mp 1058 1448 5500
intro 5501
dne 5502
mp 5061 1448 5503
intro 5504
gen 5505
mp 1061 1448 5506
intro 5507
dne 5508
intro 5509
gen 5510
gen 5511
gen 5512
mp 1124 5060 5513
intro 5514
= 5 51
= 17 51
= 739 5156
imp 5518 89
all 5519
imp 5520 89
+ 5161 127
= 112 5522
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
imp 5521 5527
imp 5528 89
= 7 5156
imp 5530 89
all 5531
imp 5532 89
+ 5161 5
= 112 5534
imp 5535 89
all 5536
imp 5537 89
imp 5538 89
imp 5533 5539
imp 5540 89
= 112 1
imp 5541 5542
imp 5529 5543
* 51 112
s 5545
= 169 5546
imp 5547 89
all 5548
imp 5549 89
* 1 5546
+ 5551 17
= 127 5552
imp 5553 89
all 5554
imp 5555 89
imp 5556 89
imp 5550 5557
imp 5558 89
= 7 5546
imp 5560 89
all 5561
imp 5562 89
+ 5551 5
= 127 5564
imp 5565 89
all 5566
imp 5567 89
imp 5568 89
imp 5563 5569
imp 5570 89
imp 5571 104
imp 5559 5572
all 5573
= 263 644
imp 5575 89
all 5576
imp 5577 89
imp 5578 89
imp 642 5579
imp 5580 89
= 263 793
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
imp 792 5586
imp 5587 89
imp 5588 104
imp 5581 5589
all 5590
all 5591
all 5592
spec 806 5 1448
spec 5593 1 5594
spec 804 0 5595
spec 5574 17 5596
spec 5544 51 5597
mp 1022 5598 1448
mp 262 5599 1448
intro 5600
mp 1022 1448 1448
intro 5602
intro 5603
mp 1024 1448 5604
intro 5605
dne 5606
mp 1022 5601 5607
intro 5608
mp 1010 1448 1448
intro 5610
intro 5611
mp 1024 1448 5612
intro 5613
dne 5614
mp 1010 5609 5615
intro 5616
mp 1025 1448 1448
intro 5618
intro 5619
mp 1027 1448 5620
intro 5621
dne 5622
mp 1025 5617 5623
intro 5624
mp 1027 1448 5491
intro 5626
dne 5627
mp 262 5625 5628
intro 5629
mp 1028 5630 1448
mp 5517 1448 5631
intro 5632
gen 5633
mp 1030 1448 5634
intro 5635
dne 5636
mp 5516 1448 5637
intro 5638
gen 5639
mp 1033 1448 5640
intro 5641
dne 5642
intro 5643
gen 5644
gen 5645
mp 1038 5515 5646
intro 5647
imp 1062 89
all 5649
imp 5650 89
imp 989 5651
all 5652
imp 1034 89
all 5654
imp 5655 89
ind 989
spec 5654 51 1448
mp 429 5658 2857
intro 5659
mp 5656 5657 5660
imp 3490 89
all 5662
imp 5663 89
* 1 17
spec 5662 5665 1448
* 112 263
s 5667
+ 5668 1
= 5669 2344
imp 5670 89
all 5671
imp 5672 89
+ 2349 5667
= 17 5674
imp 5675 89
all 5676
imp 5677 89
imp 5678 89
imp 5673 5679
imp 5680 89
imp 5681 89
imp 3466 5682
imp 5683 89
imp 5684 89
imp 262 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 1112 5693
* 112 700
s 5695
+ 5696 1
= 5697 957
imp 5698 89
all 5699
imp 5700 89
+ 962 5695
= 17 5702
imp 5703 89
all 5704
imp 5705 89
imp 5706 89
imp 5701 5707
imp 5708 89
imp 5709 89
imp 3513 5710
imp 5711 89
imp 5712 89
imp 262 5713
imp 5714 89
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 336 5721
all 5722
spec 985 17 1448
spec 5723 5 5724
spec 5694 1 5725
mp 943 5726 1448
mp 982 5666 5727
intro 5728
mp 5664 1448 5729
intro 5730
gen 5731
mp 988 1448 5732
intro 5733
dne 5734
intro 5735
gen 5736
mp 5653 5661 5737
gen 5738
mp 991 5648 5739
intro 5740
* 127 263
s 5742
+ 5743 1
= 5744 2344
imp 5745 89
all 5746
imp 5747 89
+ 2349 5742
= 17 5749
imp 5750 89
all 5751
imp 5752 89
imp 5753 89
imp 5748 5754
imp 5755 89
imp 5756 89
imp 3466 5757
imp 5758 89
imp 5759 89
imp 262 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
imp 5767 89
* 341 700
s 5769
+ 5770 1
= 5771 2426
imp 5772 89
all 5773
imp 5774 89
+ 2431 5769
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 4799 5784
imp 5785 89
imp 5786 89
imp 262 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
= 7 563
imp 5796 89
all 5797
imp 5798 89
* 1 563
+ 5800 5
= 263 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
imp 5808 282
imp 2420 5809
all 5810
all 5811
imp 5812 89
imp 5783 5813
imp 5814 89
imp 5815 89
all 5816
imp 5817 89
imp 5818 89
all 5819
imp 709 282
imp 2503 5821
all 5822
all 5823
imp 5824 89
imp 4911 5825
imp 5826 89
imp 5827 89
all 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
* 17 127
= 283 849
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 846 5839
imp 5840 89
imp 5841 282
imp 267 5842
all 5843
all 5844
imp 5845 89
imp 324 5846
imp 5847 89
imp 5848 89
all 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
all 5854
all 5855
spec 872 5 1448
spec 5856 1 5857
spec 870 307 5858
spec 5833 5834 5859
* 263 847
s 5861
+ 5862 1
= 5863 2509
imp 5864 89
all 5865
imp 5866 89
+ 2514 5861
= 17 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5867 5873
imp 5874 89
imp 5875 89
imp 4899 5876
imp 5877 89
imp 5878 89
imp 262 5879
imp 5880 89
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
s 1483
= 169 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 1322
all 5893
all 5894
* 700 283
s 5896
+ 5897 1
s 2416
* 5899 5
s 5900
= 5898 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 5896
= 17 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
imp 5914 89
imp 5895 5915
imp 5916 89
imp 5917 89
imp 262 5918
imp 5919 89
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
all 5924
imp 5925 89
= 112 255
imp 5927 89
all 5928
imp 5929 89
imp 5930 89
imp 253 5931
imp 5932 89
= 341 1491
imp 5934 89
all 5935
imp 5936 89
imp 5937 89
imp 1490 5938
imp 5939 89
imp 5092 5940
imp 2503 5941
all 5942
all 5943
= 112 5868
imp 5945 89
all 5946
imp 5947 89
imp 5948 89
imp 5867 5949
imp 5950 89
imp 5951 89
imp 5944 5952
imp 5953 89
imp 5954 89
imp 5933 5955
imp 5956 89
imp 5957 89
all 5958
imp 5959 89
spec 5924 5 1448
spec 5958 1 1448
= 228 5546
imp 5963 89
all 5964
imp 5965 89
+ 5551 51
= 127 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5966 5972
imp 5973 89
= 376 944
imp 5975 89
all 5976
imp 5977 89
= 376 2331
imp 5979 89
all 5980
imp 5981 89
* 51 127
s 5983
= 7 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 5
= 341 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 5541
imp 5982 5998
spec 5811 0 1448
spec 5999 51 6000
spec 434 341 1448
mp 5978 6001 6002
mp 5974 6003 1448
mp 262 1448 6004
= 5 700
imp 6006 89
* 287 341
s 6008
= 286 6009
imp 6010 89
all 6011
imp 6012 89
* 1 6009
+ 6014 284
= 263 6015
imp 6016 89
all 6017
imp 6018 89
imp 6019 89
imp 6013 6020
imp 6021 89
+ 287 1
= 6023 2416
imp 6024 89
all 6025
imp 6026 89
+ 5213 1
= 6028 2499
imp 6029 89
all 6030
imp 6031 89
* 5213 263
s 6033
= 7 6034
imp 6035 89
all 6036
imp 6037 89
* 1 6034
+ 6039 5
= 700 6040
imp 6041 89
all 6042
imp 6043 89
imp 6044 89
imp 6038 6045
imp 6046 89
* 5213 127
s 6048
= 7 6049
imp 6050 89
all 6051
imp 6052 89
* 1 6049
+ 6054 5
= 341 6055
imp 6056 89
all 6057
imp 6058 89
imp 6059 89
imp 6053 6060
imp 6061 89
imp 6047 6062
imp 6032 6063
* 1 847
imp 856 5808
imp 5892 6066
all 6067
spec 6068 6 1448
spec 6064 6065 6069
= 6028 6
imp 6071 89
all 6072
imp 6073 89
imp 1882 6074
spec 175 6 1448
spec 6075 700 6076
mp 1205 6077 1448
mp 6027 6070 6078
= 308 283
imp 6080 89
all 6081
imp 6082 89
* 307 263
s 6084
= 7 6085
imp 6086 89
all 6087
imp 6088 89
* 1 6085
+ 6090 5
= 700 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6089 6096
imp 6097 89
= 1486 6034
imp 6099 89
all 6100
imp 6101 89
+ 6039 1484
= 700 6103
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 6102 6108
imp 6109 89
imp 6098 6110
imp 6083 6111
* 287 700
s 6113
= 1309 6114
imp 6115 89
all 6116
imp 6117 89
* 1 6114
+ 6119 1307
= 847 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6118 6125
imp 6126 89
imp 856 6127
imp 2455 6128
all 6129
spec 6130 5 1448
spec 6112 1 6131
mp 1205 6132 1448
all 6068
s 1306
= 169 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 889
all 6140
all 6141
= 308 2499
imp 6143 89
all 6144
imp 6145 89
imp 800 6098
imp 6146 6147
imp 6142 6148
s 1571
= 169 6150
imp 6151 89
all 6152
imp 6153 89
* 168 283
s 6155
= 7 6156
imp 6157 89
all 6158
imp 6159 89
* 1 6156
+ 6161 5
= 1483 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6160 6167
imp 6168 89
imp 6169 856
imp 6154 6170
all 6171
all 6172
imp 5808 856
imp 5892 6174
imp 6173 6175
all 6176
* 168 1483
s 6178
= 7 6179
imp 6180 89
all 6181
imp 6182 89
* 1 6179
+ 6184 5
= 1306 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 89
imp 6183 6190
imp 6191 89
imp 6192 888
imp 693 6193
all 6194
all 6195
imp 709 888
imp 896 6197
imp 6196 6198
all 6199
all 6200
* 168 1306
s 6202
= 7 6203
imp 6204 89
all 6205
imp 6206 89
* 1 6203
+ 6208 5
= 1571 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6207 6214
imp 6215 89
= 1483 702
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
imp 699 6221
imp 6222 89
imp 6216 6223
imp 693 6224
all 6225
all 6226
= 847 819
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 817 6232
imp 6233 89
imp 6234 6169
imp 896 6235
imp 6227 6236
all 6237
all 6238
all 6239
* 168 1571
s 6241
= 7 6242
imp 6243 89
all 6244
imp 6245 89
* 1 6242
+ 6247 5
= 1652 6248
imp 6249 89
all 6250
imp 6251 89
imp 6252 89
imp 6246 6253
imp 6254 89
imp 6255 709
imp 693 6256
all 6257
all 6258
imp 903 6192
imp 896 6260
imp 6259 6261
all 6262
all 6263
all 6264
all 6265
= 1986 881
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 879 6271
imp 6272 89
imp 6273 709
imp 693 6274
all 6275
all 6276
= 1571 702
imp 6278 89
all 6279
imp 6280 89
imp 6281 89
imp 699 6282
imp 6283 89
imp 903 6284
imp 896 6285
imp 6277 6286
all 6287
all 6288
all 6289
all 6290
all 6291
spec 912 341 1448
spec 6292 127 6293
spec 6266 112 6294
spec 6240 17 6295
spec 6201 2331 6296
spec 6177 5 6297
spec 6149 1 6298
mp 6134 6299 1448
mp 2420 6300 1448
mp 282 6301 1448
mp 5808 6133 6302
mp 6022 6079 6303
intro 6304
= 25 847
imp 6306 89
all 6307
imp 6308 89
imp 4777 89
imp 6310 1882
imp 121 6311
spec 210 5 1448
spec 6312 700 6313
imp 2921 121
spec 462 5 1448
spec 6315 700 6316
mp 2420 6317 1448
mp 6309 6314 6318
mp 6007 6319 1448
mp 1205 6305 6320
mp 302 1448 6321
intro 6322
* 17 1483
s 6324
+ 6325 1
s 6
* 6327 127
s 6328
= 6326 6329
imp 6330 89
all 6331
imp 6332 89
* 1 6329
+ 6334 6324
= 341 6335
imp 6336 89
all 6337
imp 6338 89
imp 6339 89
imp 6333 6340
imp 6341 89
subst 3539 5 700 1448 3547
s 2499
* 6344 127
s 6345
= 1486 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 1484
= 341 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
* 2416 112
s 6360
= 7 6361
imp 6362 89
all 6363
imp 6364 89
* 1 6361
+ 6366 5
= 127 6367
imp 6368 89
all 6369
imp 6370 89
imp 6371 89
imp 6365 6372
imp 6373 89
+ 2331 1
= 6375 6361
imp 6376 89
all 6377
imp 6378 89
+ 6366 700
= 127 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
+ 2416 1
* 2499 127
s 6389
= 6388 6390
imp 6391 89
all 6392
imp 6393 89
* 1 6390
+ 6395 847
= 341 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
= 7 6390
imp 6404 89
all 6405
imp 6406 89
+ 6395 5
= 341 6408
imp 6409 89
all 6410
imp 6411 89
imp 6412 89
imp 6407 6413
imp 6414 89
= 700 1
imp 6415 6416
imp 6403 6417
* 5888 341
s 6419
= 169 6420
imp 6421 89
all 6422
imp 6423 89
* 1 6420
+ 6425 17
= 263 6426
imp 6427 89
all 6428
imp 6429 89
imp 6430 89
imp 6424 6431
imp 6432 89
= 7 6420
imp 6434 89
all 6435
imp 6436 89
+ 6425 5
= 263 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 104
imp 6433 6446
all 6447
= 169 6085
imp 6449 89
all 6450
imp 6451 89
+ 6090 17
= 700 6453
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
imp 6452 6458
imp 6459 89
imp 6098 104
imp 6460 6461
all 6462
all 6463
= 847 644
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
imp 642 6469
imp 6470 89
= 847 793
imp 6472 89
all 6473
imp 6474 89
imp 6475 89
imp 792 6476
imp 6477 89
imp 6478 104
imp 6471 6479
all 6480
all 6481
all 6482
spec 806 112 1448
spec 6483 17 6484
spec 6464 700 6485
spec 6448 263 6486
spec 6418 1 6487
* 2416 341
s 6489
= 6375 6490
imp 6491 89
all 6492
imp 6493 89
* 1 6490
+ 6495 700
= 263 6496
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
imp 6494 6501
imp 6502 89
= 6388 2416
imp 6504 89
all 6505
imp 6506 89
+ 2499 1
= 6508 2499
imp 6509 89
all 6510
imp 6511 89
* 2499 263
s 6513
= 7 6514
imp 6515 89
all 6516
imp 6517 89
* 1 6514
+ 6519 5
= 700 6520
imp 6521 89
all 6522
imp 6523 89
imp 6524 89
imp 6518 6525
imp 6526 89
imp 6527 6415
imp 6512 6528
spec 6068 700 1448
spec 6529 263 6530
spec 92 2331 1448
mp 6507 6531 6532
mp 6503 6533 1448
mp 6387 6488 6534
= 169 607
imp 6536 89
all 6537
imp 6538 89
* 1 607
+ 6540 17
= 341 6541
imp 6542 89
all 6543
imp 6544 89
imp 6545 89
imp 6539 6546
imp 6547 89
subst 6548 5 700 1448 1448
mp 6374 6535 6549
subst 6359 263 1 6550 1448
subst 6342 700 5 6343 6551
mp 302 1448 6552
intro 6553
mp 6007 6323 6554
intro 6555
dne 6556
intro 6557
intro 6558
gen 6559
gen 6560
mp 4799 1448 6561
mp 5783 6562 1448
intro 6563
mp 5786 6005 6564
intro 6565
mp 5789 5962 6566
intro 6567
mp 5960 5961 6568
intro 6569
intro 6570
mp 5812 1448 1448
intro 6572
intro 6573
mp 5814 1448 6574
intro 6575
dne 6576
mp 5812 6571 6577
intro 6578
mp 5783 1448 1448
intro 6580
intro 6581
mp 5814 1448 6582
intro 6583
dne 6584
mp 5783 6579 6585
intro 6586
mp 5815 6587 1448
mp 5926 1448 6588
intro 6589
gen 6590
mp 5817 1448 6591
intro 6592
dne 6593
mp 5887 1448 6594
intro 6595
gen 6596
mp 5820 5860 6597
intro 6598
dne 6599
intro 6600
mp 324 1448 1448
intro 6602
intro 6603
mp 933 1448 6604
intro 6605
dne 6606
mp 324 6601 6607
intro 6608
mp 932 1448 1448
intro 6610
intro 6611
mp 933 1448 6612
intro 6613
dne 6614
mp 932 6609 6615
intro 6616
mp 934 1448 1448
intro 6618
intro 6619
mp 936 1448 6620
intro 6621
dne 6622
mp 934 6617 6623
intro 6624
mp 936 1448 5491
intro 6626
dne 6627
mp 262 6625 6628
intro 6629
mp 937 6630 1448
mp 5795 1448 6631
intro 6632
gen 6633
mp 939 1448 6634
intro 6635
dne 6636
mp 5768 1448 6637
intro 6638
gen 6639
mp 942 1448 6640
intro 6641
dne 6642
intro 6643
gen 6644
gen 6645
gen 6646
mp 986 5741 6647
intro 6648
* 307 700
s 6650
= 7 6651
imp 6652 89
all 6653
imp 6654 89
* 1 6651
+ 6656 5
= 847 6657
imp 6658 89
all 6659
imp 6660 89
imp 6661 89
imp 6655 6662
imp 6663 89
imp 6664 89
all 6665
imp 888 89
all 6667
imp 6668 89
= 1483 275
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 273 6674
imp 6675 89
imp 6676 89
all 6677
imp 6678 89
all 6679
spec 522 263 1448
spec 6680 341 6681
spec 6669 5 6682
= 169 6651
imp 6684 89
all 6685
imp 6686 89
+ 6656 17
= 847 6688
imp 6689 89
all 6690
imp 6691 89
imp 6692 89
imp 6687 6693
imp 6694 89
* 309 847
s 6696
= 7 6697
imp 6698 89
all 6699
imp 6700 89
* 1 6697
+ 6702 5
= 283 6703
imp 6704 89
all 6705
imp 6706 89
imp 6707 89
imp 6701 6708
imp 6709 89
* 309 263
s 6711
= 169 6712
imp 6713 89
all 6714
imp 6715 89
* 1 6712
+ 6717 17
= 700 6718
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6716 6723
imp 6724 89
= 7 6712
imp 6726 89
all 6727
imp 6728 89
+ 6717 5
= 700 6730
imp 6731 89
all 6732
imp 6733 89
imp 6734 89
imp 6729 6735
imp 6736 89
imp 6737 104
imp 6725 6738
* 740 700
s 6740
= 169 6741
imp 6742 89
all 6743
imp 6744 89
* 1 6741
+ 6746 17
= 847 6747
imp 6748 89
all 6749
imp 6750 89
imp 6751 89
imp 6745 6752
imp 6753 89
= 7 6741
imp 6755 89
all 6756
imp 6757 89
+ 6746 5
= 847 6759
imp 6760 89
all 6761
imp 6762 89
imp 6763 89
imp 6758 6764
imp 6765 89
imp 6766 104
imp 6754 6767
all 6768
* 307 847
s 6770
= 169 6771
imp 6772 89
all 6773
imp 6774 89
* 1 6771
+ 6776 17
= 283 6777
imp 6778 89
all 6779
imp 6780 89
imp 6781 89
imp 6775 6782
imp 6783 89
= 7 6771
imp 6785 89
all 6786
imp 6787 89
+ 6776 5
= 283 6789
imp 6790 89
all 6791
imp 6792 89
imp 6793 89
imp 6788 6794
imp 6795 89
imp 6796 104
imp 6784 6797
all 6798
all 6799
= 1483 644
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
imp 642 6805
imp 6806 89
= 1483 793
imp 6808 89
all 6809
imp 6810 89
imp 6811 89
imp 792 6812
imp 6813 89
imp 6814 104
imp 6807 6815
all 6816
all 6817
all 6818
spec 806 341 1448
spec 6819 127 6820
spec 6800 17 6821
spec 6769 1 6822
spec 6739 5 6823
= 739 341
imp 6825 89
all 6826
imp 6827 89
imp 6710 6737
imp 6828 6829
imp 267 6170
all 6831
spec 6832 17 1448
spec 6830 1 6833
mp 2871 6834 1448
mp 6664 6835 1448
mp 5212 6824 6836
mp 5379 6837 1448
subst 6710 1 5 6838 1448
mp 6695 1448 6839
intro 6840
gen 6841
mp 6666 6683 6842
intro 6843
dne 6844
intro 6845
intro 6846
intro 6847
gen 6848
gen 6849
gen 6850
gen 6851
gen 6852
gen 6853
gen 6854
mp 913 6649 6855
intro 6856
imp 550 471
imp 380 6858
all 6859
+ 341 17
+ 6861 1
= 6862 5
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
imp 6860 6867
imp 6868 89
imp 6869 89
imp 380 6870
imp 6871 89
imp 6872 89
all 6873
+ 263 112
+ 6875 1
= 6876 5
imp 6877 89
all 6878
imp 6879 89
imp 6880 89
imp 474 6881
imp 6882 89
imp 6883 89
imp 380 6884
imp 6885 89
imp 6886 89
all 6887
imp 6888 89
spec 484 113 1448
spec 6889 5 6890
imp 888 282
imp 1066 6892
all 6893
all 6894
imp 6895 89
imp 1136 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 856 826
imp 267 6905
all 6906
all 6907
imp 6908 89
all 6909
imp 2618 471
imp 380 6911
all 6912
imp 888 826
imp 1066 6914
all 6915
all 6916
imp 6917 89
all 6918
imp 6919 89
imp 1971 6920
imp 6913 6921
imp 380 6922
imp 6169 826
imp 693 6924
all 6925
all 6926
imp 6927 89
all 6928
imp 6929 89
imp 2052 6930
imp 474 6931
imp 380 6932
all 6933
= 1306 702
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
imp 699 6939
imp 6940 89
imp 6941 826
imp 693 6942
all 6943
all 6944
imp 6945 89
all 6946
imp 6947 89
imp 2249 6948
imp 474 6949
imp 380 6950
all 6951
all 6952
spec 839 127 1448
spec 6953 112 6954
spec 6934 17 6955
spec 6923 1 6956
mp 380 6957 1448
mp 6860 6958 1448
= 1285 6861
imp 6960 89
all 6961
imp 6962 89
= 1341 6875
imp 6964 89
all 6965
imp 6966 89
imp 6880 1971
imp 6967 6968
= 1606 17
imp 6970 89
all 6971
imp 6972 89
imp 108 2052
imp 6973 6974
all 6975
spec 125 127 1448
spec 6976 4477 6977
spec 6969 1 6978
= 4477 4477
spec 6961 5 1448
refl 4477
law 6982
mp 6980 6981 6983
intro 6984
mp 6963 6979 6985
mp 6866 6986 1448
mp 1637 6959 6987
imp 6169 282
imp 1205 6989
all 6990
all 6991
imp 6992 89
imp 2272 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
all 6999
imp 7000 89
* 740 112
s 7002
= 739 7003
imp 7004 89
all 7005
imp 7006 89
* 1 7003
+ 7008 127
= 5 7009
imp 7010 89
all 7011
imp 7012 89
imp 7013 89
imp 7007 7014
imp 7015 89
= 127 5801
imp 7017 89
all 7018
imp 7019 89
imp 7020 89
imp 5799 7021
imp 7022 89
= 112 5801
imp 7024 89
all 7025
imp 7026 89
imp 7027 89
imp 5799 7028
imp 7029 89
imp 7023 7030
imp 1066 7031
all 7032
all 7033
imp 7034 89
imp 7016 7035
imp 7036 89
imp 7037 89
all 7038
imp 2618 598
imp 380 7040
all 7041
= 8 263
imp 7043 89
all 7044
imp 7045 89
imp 7046 679
imp 380 7047
all 7048
* 944 127
s 7050
= 169 7051
imp 7052 89
all 7053
imp 7054 89
* 1 7051
+ 7056 17
= 5 7057
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
imp 7055 7062
imp 7063 89
= 341 702
imp 7065 89
all 7066
imp 7067 89
imp 7068 89
imp 699 7069
imp 7070 89
imp 7071 716
imp 1205 7072
all 7073
all 7074
imp 7075 89
imp 7064 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 467 7081
imp 7049 7082
imp 675 7083
imp 467 554
imp 380 7085
all 7086
= 5 5372
imp 7088 89
all 7089
imp 7090 89
imp 7091 89
imp 5371 7092
imp 7093 89
= 263 849
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 846 7099
imp 7100 89
= 112 849
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 846 7106
imp 7107 89
imp 7101 7108
imp 693 7109
all 7110
all 7111
imp 7112 89
imp 7094 7113
imp 7114 89
imp 7115 89
all 7116
imp 7117 89
imp 550 7118
imp 7087 7119
imp 546 7120
all 7121
spec 732 1 1448
spec 731 5 7123
spec 7122 112 7124
spec 7084 17 7125
mp 439 7126 1448
mp 7042 7127 1448
= 6876 17
imp 7129 89
all 7130
imp 7131 89
= 113 6875
imp 7133 89
all 7134
imp 7135 89
+ 700 127
= 128 7137
imp 7138 89
all 7139
imp 7140 89
+ 7137 1
= 7142 5
imp 7143 89
all 7144
imp 7145 89
imp 7146 811
imp 7141 7147
imp 108 1637
imp 1967 7149
all 7150
spec 125 17 1448
spec 7151 6861 7152
spec 7148 5 7153
+ 17 341
= 7155 6861
spec 7134 341 1448
spec 4425 341 4426
mp 7156 7157 7158
intro 7159
mp 7136 7154 7160
mp 7132 7161 1448
mp 117 7128 7162
imp 6192 282
imp 2373 7164
all 7165
all 7166
imp 7167 89
imp 2973 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 7173 89
all 7174
imp 7175 89
spec 7174 1 1448
imp 888 7030
imp 1066 7178
all 7179
all 7180
imp 7181 89
imp 7016 7182
imp 7183 89
spec 6996 17 1448
mp 7016 1448 1448
= 341 6091
imp 7187 89
all 7188
imp 7189 89
imp 7190 89
imp 6089 7191
imp 7192 89
= 127 6091
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
imp 6089 7198
imp 7199 89
imp 7193 7200
imp 5258 7201
= 341 849
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 846 7207
imp 7208 89
imp 7101 7209
imp 2373 7210
all 7211
spec 7212 5 1448
spec 7202 1 7213
mp 1066 7214 1448
* 307 283
s 7216
= 7 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 5
= 1483 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
imp 7230 7193
imp 5258 7231
imp 6192 7101
imp 2373 7233
all 7234
spec 7235 5 1448
spec 7232 1 7236
mp 1066 7237 1448
mp 888 7238 1448
mp 7023 7215 7239
intro 7240
intro 7241
gen 7242
gen 7243
mp 7181 7186 7244
intro 7245
mp 7184 7185 7246
intro 7247
mp 6998 7177 7248
intro 7249
intro 7250
mp 7034 1448 1448
intro 7252
intro 7253
mp 7036 1448 7254
intro 7255
dne 7256
mp 7034 7251 7257
intro 7258
intro 7186
intro 7260
mp 7036 1448 7261
intro 7262
dne 7263
mp 7016 7259 7264
intro 7265
mp 7037 7266 1448
mp 7176 1448 7267
intro 7268
gen 7269
mp 7039 7163 7270
intro 7271
dne 7272
mp 7001 1448 7273
intro 7274
gen 7275
mp 6910 6988 7276
intro 7277
dne 7278
intro 7279
mp 6866 1448 1448
intro 7281
intro 7282
mp 6868 1448 7283
intro 7284
dne 7285
mp 6866 7280 7286
intro 7287
mp 6860 1448 1448
intro 7289
intro 7290
mp 6868 1448 7291
intro 7292
dne 7293
mp 6860 7288 7294
intro 7295
mp 6869 1448 1448
intro 7297
intro 7298
mp 6871 1448 7299
intro 7300
dne 7301
mp 6869 7296 7302
intro 7303
mp 380 1448 1448
intro 7305
intro 7306
mp 6871 1448 7307
intro 7308
dne 7309
mp 380 7304 7310
intro 7311
mp 6872 7312 1448
mp 6904 1448 7313
intro 7314
gen 7315
mp 6874 6891 7316
intro 7317
dne 7318
gen 7319
gen 7320
gen 7321
gen 7322
mp 873 6857 7323
intro 7324
imp 856 7030
imp 2318 7326
all 7327
all 7328
imp 7329 89
all 7330
imp 7331 89
imp 467 7332
all 7333
= 25 17
imp 7335 89
all 7336
imp 7337 89
spec 7333 5 1448
spec 92 5 1448
mp 7338 7339 7340
intro 7341
= 169 309
imp 7343 89
all 7344
imp 7345 89
imp 7346 7326
all 7347
all 7348
imp 7349 89
all 7350
imp 7351 89
imp 605 7352
imp 7333 7353
all 7354
= 2 17
imp 7356 89
all 7357
imp 7358 89
imp 399 827
all 7360
all 7361
imp 7362 89
all 7363
imp 7364 89
imp 7359 7365
ind 7333
= 0 275
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 273 7372
imp 7373 89
imp 5808 7374
imp 399 7375
all 7376
all 7377
spec 7363 0 1448
= 308 0
imp 7380 89
all 7381
imp 7382 89
imp 97 1882
imp 7383 7384
spec 3161 0 3162
spec 7385 5 7386
mp 399 7387 1448
mp 7359 7388 3180
mp 3151 3152 7389
intro 7390
dne 7391
intro 7392
intro 7393
gen 7394
gen 7395
mp 7378 7379 7396
intro 7397
intro 7398
mp 7366 7367 7399
mp 467 1448 1448
= 169 740
imp 7402 89
all 7403
imp 7404 89
imp 888 716
imp 7405 7406
all 7407
all 7408
imp 7409 89
all 7410
imp 7411 89
imp 6098 89
all 7413
imp 856 89
all 7415
imp 7416 89
= 283 275
imp 7418 89
all 7419
imp 7420 89
imp 7421 89
imp 273 7422
imp 7423 89
imp 7424 89
all 7425
imp 7426 89
all 7427
spec 522 341 1448
spec 7428 127 7429
spec 7417 5 7430
imp 6169 7108
imp 948 7432
all 7433
all 7434
imp 7435 89
all 7436
imp 7437 89
* 309 341
s 7439
= 169 7440
imp 7441 89
all 7442
imp 7443 89
* 1 7440
+ 7445 17
= 5 7446
imp 7447 89
all 7448
imp 7449 89
imp 7450 89
imp 7444 7451
imp 7452 89
imp 7209 7108
imp 267 7454
all 7455
all 7456
imp 7457 89
imp 7453 7458
imp 7459 89
imp 7460 89
all 7461
= 59 263
imp 7463 89
all 7464
imp 7465 89
imp 2618 7466
imp 380 7467
all 7468
* 740 263
s 7470
= 169 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 17
= 5 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
= 263 881
imp 7485 89
all 7486
imp 7487 89
imp 7488 89
imp 879 7489
imp 7490 89
= 112 881
imp 7492 89
all 7493
imp 7494 89
imp 7495 89
imp 879 7496
imp 7497 89
imp 7491 7498
imp 1066 7499
all 7500
all 7501
imp 7502 89
imp 7484 7503
imp 7504 89
imp 7505 89
all 7506
imp 7507 89
imp 2618 7508
imp 7469 7509
imp 1266 7510
= 376 263
imp 7512 89
all 7513
imp 7514 89
= 59 700
imp 7516 89
all 7517
imp 7518 89
imp 467 7519
imp 380 7520
all 7521
= 5 6688
imp 7523 89
all 7524
imp 7525 89
imp 7526 89
imp 6687 7527
imp 7528 89
= 700 6162
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 6160 7534
imp 7535 89
= 112 6162
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
imp 6160 7541
imp 7542 89
imp 7536 7543
imp 693 7544
all 7545
all 7546
imp 7547 89
imp 7529 7548
imp 7549 89
imp 7550 89
all 7551
imp 7552 89
imp 7046 7553
imp 7522 7554
imp 7515 7555
all 7556
= 847 702
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
imp 699 7562
imp 7563 89
imp 7564 716
imp 693 7565
all 7566
all 7567
imp 7568 89
imp 689 7569
imp 7570 89
imp 7571 89
all 7572
imp 7573 89
imp 467 7574
imp 682 7575
imp 675 7576
all 7577
all 7578
spec 732 5 1448
spec 7579 112 7580
spec 7557 17 7581
spec 7511 1 7582
mp 546 7583 1448
= 8 700
imp 7585 89
all 7586
imp 7587 89
imp 7588 7466
imp 380 7589
spec 7590 1 1448
mp 380 7591 1448
= 128 263
imp 7593 89
all 7594
imp 7595 89
= 25 341
imp 7597 89
all 7598
imp 7599 89
imp 1637 108
imp 7600 7601
spec 125 1 1448
spec 124 112 7603
spec 7602 341 7604
mp 550 7605 1448
mp 7596 7606 1448
mp 7046 7592 7607
intro 7608
intro 7609
gen 7610
mp 557 7584 7611
= 1606 127
imp 7613 89
all 7614
imp 7615 89
imp 2249 108
imp 6309 7617
spec 124 263 7603
spec 7618 112 7619
* 309 700
s 7621
= 7 7622
imp 7623 89
all 7624
imp 7625 89
* 1 7622
+ 7627 5
= 847 7628
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 7626 7633
imp 7634 89
= 8 847
imp 7636 89
all 7637
imp 7638 89
imp 7635 7639
= 8 283
imp 7641 89
all 7642
imp 7643 89
imp 888 7644
all 7645
= 8 1483
imp 7647 89
all 7648
imp 7649 89
imp 6676 7650
all 7651
all 7652
spec 737 263 1448
spec 7653 341 7654
spec 7646 17 7655
spec 7640 1 7656
mp 6098 7657 1448
mp 7588 7620 7658
mp 7616 7659 1448
mp 550 7612 7660
imp 6192 7498
imp 2335 7662
all 7663
all 7664
imp 7665 89
all 7666
imp 7667 89
spec 7666 1 1448
= 5 341
imp 7670 89
= 308 700
imp 7672 89
all 7673
imp 7674 89
= 263 6789
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 6788 7680
imp 7681 89
= 127 6789
imp 7683 89
all 7684
imp 7685 89
imp 7686 89
imp 6788 7687
imp 7688 89
imp 7682 7689
imp 7675 7690
= 341 6162
imp 7692 89
all 7693
imp 7694 89
imp 7695 89
imp 6160 7696
imp 7697 89
imp 7536 7698
imp 1205 7699
all 7700
spec 7701 5 1448
spec 7691 1 7702
mp 267 7703 1448
* 307 1483
s 7705
= 7 7706
imp 7707 89
all 7708
imp 7709 89
* 1 7706
+ 7711 5
= 1306 7712
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
imp 7710 7717
imp 7718 89
imp 7719 7682
imp 7675 7720
imp 6216 7536
imp 1205 7722
all 7723
spec 7724 5 1448
spec 7721 1 7725
mp 267 7726 1448
mp 6169 7727 1448
mp 7209 7704 7728
intro 7729
= 25 263
imp 7731 89
all 7732
imp 7733 89
spec 6312 341 6313
spec 6315 341 6316
mp 948 7736 1448
mp 7734 7735 7737
mp 7671 7738 1448
mp 267 7730 7739
mp 7108 1448 7740
intro 7741
* 6 847
s 7743
= 169 7744
imp 7745 89
all 7746
imp 7747 89
* 1 7744
+ 7749 17
= 127 7750
imp 7751 89
all 7752
imp 7753 89
imp 7754 89
imp 7748 7755
imp 7756 89
subst 3539 5 341 1448 3547
* 944 283
s 7759
= 7 7760
imp 7761 89
all 7762
imp 7763 89
* 1 7760
+ 7765 5
= 1483 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7764 7771
imp 7772 89
* 2331 847
s 7774
= 7 7775
imp 7776 89
all 7777
imp 7778 89
* 1 7775
+ 7780 5
= 127 7781
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
imp 7779 7786
imp 7787 89
= 739 7760
imp 7789 89
all 7790
imp 7791 89
+ 7765 127
= 1483 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
* 2331 1483
s 7801
= 1454 7802
imp 7803 89
all 7804
imp 7805 89
* 1 7802
+ 7807 341
= 1306 7808
imp 7809 89
all 7810
imp 7811 89
imp 7812 89
imp 7806 7813
imp 7814 89
= 7 7802
imp 7816 89
all 7817
imp 7818 89
+ 7807 5
= 1306 7820
imp 7821 89
all 7822
imp 7823 89
imp 7824 89
imp 7819 7825
imp 7826 89
imp 7827 4945
imp 7815 7828
* 2416 1306
s 7830
= 169 7831
imp 7832 89
all 7833
imp 7834 89
* 1 7831
+ 7836 17
= 1571 7837
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 7835 7842
imp 7843 89
= 7 7831
imp 7845 89
all 7846
imp 7847 89
+ 7836 5
= 1571 7849
imp 7850 89
all 7851
imp 7852 89
imp 7853 89
imp 7848 7854
imp 7855 89
imp 7856 104
imp 7844 7857
all 7858
* 307 1571
s 7860
= 169 7861
imp 7862 89
all 7863
imp 7864 89
* 1 7861
+ 7866 17
= 1652 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
imp 7865 7872
imp 7873 89
= 7 7861
imp 7875 89
all 7876
imp 7877 89
+ 7866 5
= 1652 7879
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7878 7884
imp 7885 89
imp 7886 104
imp 7874 7887
all 7888
all 7889
= 1986 644
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 642 7895
imp 7896 89
= 1986 793
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
imp 792 7902
imp 7903 89
imp 7904 104
imp 7897 7905
all 7906
all 7907
all 7908
spec 806 283 1448
spec 7909 847 7910
spec 7890 341 7911
spec 7859 112 7912
spec 7829 1 7913
mp 7800 7914 1448
mp 7773 7915 1448
subst 7788 112 1 7916 1448
intro 7917
* 6 1483
s 7919
= 169 7920
imp 7921 89
all 7922
imp 7923 89
* 1 7920
+ 7925 17
= 1306 7926
imp 7927 89
all 7928
imp 7929 89
imp 7930 89
imp 7924 7931
imp 7932 89
= 1 263
refl 341
law 7935
subst 7934 341 5 7758 7936
subst 7933 5 341 7937 1448
mp 7773 7918 7938
subst 7757 341 5 7758 7939
mp 7108 1448 7940
intro 7941
mp 7671 7742 7942
intro 7943
dne 7944
intro 7945
intro 7946
gen 7947
gen 7948
mp 7435 7669 7949
intro 7950
intro 7951
mp 7457 1448 1448
intro 7953
intro 7954
mp 7459 1448 7955
intro 7956
dne 7957
mp 7457 7952 7958
intro 7959
mp 7453 1448 1448
intro 7961
intro 7962
mp 7459 1448 7963
intro 7964
dne 7965
mp 7453 7960 7966
intro 7967
mp 7460 7968 1448
mp 7668 1448 7969
intro 7970
gen 7971
mp 7462 7661 7972
intro 7973
dne 7974
mp 7438 1448 7975
intro 7976
gen 7977
mp 7414 7431 7978
intro 7979
dne 7980
mp 7412 1448 7981
intro 7982
gen 7983
mp 7331 7401 7984
intro 7985
dne 7986
intro 7987
= 25 168
imp 7989 89
all 7990
imp 7991 89
imp 186 108
imp 7992 7993
spec 124 193 7603
spec 7994 17 7995
spec 102 1 1448
mp 102 7996 7997
mp 605 7998 1448
mp 467 7988 7999
intro 8000
intro 8001
gen 8002
mp 7355 7400 8003
mp 7334 7342 8004
intro 8005
intro 8006
intro 8007
gen 8008
gen 8009
gen 8010
gen 8011
mp 840 7325 8012
intro 8013
+ 652 5
= 8015 341
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
imp 792 8020
imp 8021 89
+ 652 17
= 8023 341
imp 8024 89
all 8025
imp 8026 89
imp 8027 89
imp 642 8028
imp 8029 89
= 308 7440
imp 8031 89
all 8032
imp 8033 89
* 7440 1
+ 8035 112
= 8036 263
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
imp 8034 8041
imp 8042 89
= 7 7440
imp 8044 89
all 8045
imp 8046 89
+ 8035 5
= 8048 263
imp 8049 89
all 8050
imp 8051 89
imp 8052 89
imp 8047 8053
imp 8054 89
imp 8055 4777
imp 8043 8056
* 7471 1
+ 8058 17
= 8059 700
imp 8060 89
all 8061
imp 8062 89
imp 8063 89
imp 7475 8064
imp 8065 89
= 7 7471
imp 8067 89
all 8068
imp 8069 89
+ 8058 5
= 8071 700
imp 8072 89
all 8073
imp 8074 89
imp 8075 89
imp 8070 8076
imp 8077 89
imp 8078 104
imp 8066 8079
all 8080
= 763 847
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 762 8086
imp 8087 89
= 491 847
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 489 8093
imp 8094 89
imp 8095 104
imp 8088 8096
all 8097
all 8098
spec 782 127 1448
spec 8099 268 8100
spec 8081 5 8101
spec 8057 1 8102
+ 7445 5
= 263 8104
imp 8105 89
all 8106
imp 8107 89
imp 8108 89
imp 8047 8109
imp 8110 89
imp 8111 8055
* 695 1
+ 8113 5
= 8114 700
imp 8115 89
all 8116
imp 8117 89
imp 8118 89
imp 699 8119
imp 8120 89
imp 709 8121
all 8122
= 847 275
imp 8124 89
all 8125
imp 8126 89
imp 8127 89
imp 273 8128
imp 8129 89
= 505 847
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 273 8135
imp 8136 89
imp 8130 8137
all 8138
all 8139
spec 787 127 1448
spec 8140 112 8141
spec 8123 17 8142
spec 8112 5 8143
mp 651 8144 1448
mp 8030 8103 8145
spec 8112 1 8143
mp 800 8147 1448
mp 8022 8146 8148
intro 8149
intro 8150
gen 8151
gen 8152
gen 8153
gen 8154
gen 8155
mp 807 8014 8156
intro 8157
mp 273 1448 1448
intro 8159
intro 8160
mp 281 1448 8161
intro 8162
dne 8163
mp 273 1448 8164
mp 279 1448 1448
intro 8166
intro 8167
mp 281 1448 8168
intro 8169
dne 8170
spec 8025 1 1448
* 610 5
+ 8173 17
= 8174 1
= 1 341
refl 127
law 8177
subst 8176 127 275 1448 8178
= 8174 42
= 652 643
spec 66 269 1448
spec 8181 1 8182
refl 505
law 8184
subst 8180 504 274 8183 8185
subst 8175 275 127 8179 8186
mp 506 8172 8187
intro 8188
mp 8027 1448 8189
intro 8190
gen 8191
mp 278 8171 8192
intro 8193
dne 8194
mp 509 8165 8195
intro 8196
intro 8197
gen 8198
gen 8199
gen 8200
gen 8201
mp 788 8158 8202
intro 8203
imp 749 89
all 8205
+ 310 17
= 745 8207
+ 1 127
= 8209 4424
= 127 112
imp 8210 8211
= 4403 13
= 341 5
imp 8213 8214
all 8215
spec 46 112 1448
spec 8216 17 8217
spec 8212 310 8218
+ 5069 127
= 8220 1
= 263 1
* 740 1
+ 8223 112
+ 5069 112
= 8224 8225
imp 467 4777
imp 121 8227
spec 214 5 1448
spec 8228 1 8229
= 308 740
imp 8231 89
all 8232
imp 8233 89
= 739 944
imp 8235 89
all 8236
imp 8237 89
+ 1086 112
= 8239 263
+ 8223 127
= 8241 263
imp 8242 204
imp 8240 8243
imp 8238 8244
= 1454 2331
imp 8246 89
all 8247
imp 8248 89
+ 1209 127
= 8250 700
* 944 1
+ 8252 341
= 8253 700
imp 8254 204
imp 8251 8255
imp 8249 8256
all 8257
= 2961 2416
imp 8259 89
all 8260
imp 8261 89
+ 2377 341
= 8263 847
* 2331 1
+ 8265 17
= 8266 847
imp 8267 204
imp 8264 8268
imp 8262 8269
all 8270
all 8271
= 739 2499
imp 8273 89
all 8274
imp 8275 89
+ 2459 112
= 8277 283
* 2416 1
+ 8279 17
= 8280 283
imp 8281 204
imp 8278 8282
imp 8276 8283
all 8284
all 8285
all 8286
= 745 1483
= 748 1483
imp 8289 204
imp 8288 8290
imp 744 8291
all 8292
all 8293
all 8294
all 8295
spec 757 341 1448
spec 8296 127 8297
spec 8287 17 8298
spec 8272 112 8299
spec 8258 1 8300
spec 8245 5 8301
mp 8234 8302 1448
mp 749 8303 1448
mp 746 8304 1448
mp 108 8230 8305
= 1454 944
imp 8307 89
all 8308
imp 8309 89
= 8220 263
= 8224 263
imp 8312 467
imp 8311 8313
imp 8310 8314
= 2961 2331
imp 8316 89
all 8317
imp 8318 89
+ 1209 341
= 8320 700
+ 8252 127
= 8322 700
imp 8323 204
imp 8321 8324
imp 8319 8325
all 8326
= 6375 2416
imp 8328 89
all 8329
imp 8330 89
+ 2377 263
= 8332 847
imp 8333 8268
imp 8331 8334
all 8335
all 8336
spec 8287 112 8298
spec 8337 17 8338
spec 8327 5 8339
spec 8315 1 8340
mp 744 8341 1448
mp 746 8342 1448
mp 749 8343 1448
mp 204 8306 8344
subst 3539 5 1 8345 3547
subst 3418 1 5 8346 3420
refl 8207
law 8348
subst 8226 5 1 8347 8349
= 1 8239
refl 748
law 8352
subst 8351 748 341 1448 8353
subst 8222 748 8207 8350 8354
subst 8221 341 8207 8355 1448
mp 8208 8219 8356
mp 4944 1448 8357
intro 8358
gen 8359
mp 8206 1448 8360
intro 8361
dne 8362
mp 37 1448 8363
intro 8364
gen 8365
mp 766 1448 8366
intro 8367
dne 8368
intro 8369
mp 774 1448 1448
intro 8371
intro 8372
mp 776 1448 8373
intro 8374
dne 8375
mp 774 8370 8376
intro 8377
mp 489 1448 1448
intro 8379
intro 8380
mp 776 1448 8381
intro 8382
dne 8383
mp 489 8378 8384
intro 8385
mp 777 8386 1448
intro 8387
mp 767 1448 1448
intro 8389
intro 8390
mp 769 1448 8391
intro 8392
dne 8393
mp 767 8388 8394
intro 8395
mp 762 1448 1448
intro 8397
intro 8398
mp 769 1448 8399
intro 8400
dne 8401
mp 762 8396 8402
intro 8403
mp 770 8404 1448
intro 8405
intro 8406
gen 8407
gen 8408
gen 8409
gen 8410
mp 783 8204 8411
intro 8412
s 8220
+ 8414 1
= 8415 8220
imp 8416 89
all 8417
imp 8418 89
spec 181 745 1448
+ 8239 1
= 8421 8220
imp 8422 89
all 8423
imp 8424 89
= 8415 8239
imp 8426 89
all 8427
imp 8428 89
+ 5417 341
s 8430
+ 8431 1
* 944 17
+ 8433 127
= 8432 8434
imp 8435 89
all 8436
imp 8437 89
+ 8434 1
= 8439 5
imp 8440 89
all 8441
imp 8442 89
= 8432 5
imp 8444 89
all 8445
imp 8446 89
imp 8443 8447
imp 8438 8448
* 2331 127
+ 8450 263
s 8451
+ 8452 1
= 8453 17
imp 8454 89
all 8455
imp 8456 89
= 8453 5
imp 8458 89
all 8459
imp 8460 89
imp 108 8461
imp 8457 8462
all 8463
s 745
spec 125 8465 1448
spec 8464 748 8466
spec 8449 745 8467
+ 5069 740
+ 8469 1
= 8470 8239
imp 8471 89
all 8472
imp 8473 89
= 8415 8469
imp 8475 89
all 8476
imp 8477 89
+ 5417 944
= 8432 8479
imp 8480 89
all 8481
imp 8482 89
+ 8479 1
= 8484 5
imp 8485 89
all 8486
imp 8487 89
imp 8488 8447
imp 8483 8489
+ 310 309
spec 8464 8491 8466
spec 8490 748 8492
+ 5069 309
+ 8494 1
= 8495 8469
imp 8496 89
all 8497
imp 8498 89
= 8415 8494
imp 8500 89
all 8501
imp 8502 89
+ 5417 740
= 8432 8504
imp 8505 89
all 8506
imp 8507 89
+ 8504 1
= 8509 5
imp 8510 89
all 8511
imp 8512 89
imp 8513 8447
imp 8508 8514
+ 310 307
spec 8464 8516 8466
spec 8515 8491 8517
= 8465 8516
= 8414 1
imp 8520 8447
spec 110 8465 1448
spec 8521 8516 8522
= 1 8494
addS 310 112
law 8525
refl 8516
law 8527
subst 8524 8516 8465 8526 8528
mp 8519 8523 8529
mp 8503 8518 8530
+ 5069 1
= 8532 5069
imp 8533 89
all 8534
imp 8535 89
+ 5417 1
= 8537 5417
imp 8538 89
all 8539
imp 8540 89
+ 5417 5
= 8509 8542
imp 8543 89
all 8544
imp 8545 89
imp 2939 8546
imp 8541 8547
+ 8450 1
= 8549 8450
imp 8550 89
all 8551
imp 8552 89
+ 8450 17
+ 8554 1
+ 8450 5
= 8555 8556
imp 8557 89
all 8558
imp 8559 89
imp 108 8560
imp 8553 8561
all 8562
+ 6489 1
= 8564 112
imp 8565 89
all 8566
imp 8567 89
+ 6489 17
+ 8569 1
= 8570 135
imp 8571 89
all 8572
imp 8573 89
imp 108 8574
imp 8568 8575
all 8576
all 8577
spec 144 310 1448
spec 8578 310 8579
spec 8563 307 8580
spec 8548 309 8581
spec 92 310 1448
mp 8536 8582 8583
mp 744 8584 1448
mp 8499 8531 8585
mp 8478 8493 8586
+ 1086 1
= 8588 8239
imp 8589 89
all 8590
imp 8591 89
= 8470 1086
imp 8593 89
all 8594
imp 8595 89
= 8484 8433
imp 8597 89
all 8598
imp 8599 89
+ 8433 1
= 8601 5
imp 8602 89
all 8603
imp 8604 89
imp 8605 8488
imp 8600 8606
+ 8450 2331
+ 8608 1
= 8609 17
imp 8610 89
all 8611
imp 8612 89
= 8609 5
imp 8614 89
all 8615
imp 8616 89
imp 108 8617
imp 8613 8618
all 8619
spec 125 8491 1448
spec 8620 747 8621
spec 8607 748 8622
* 740 168
+ 8624 1
= 8625 1086
imp 8626 89
all 8627
imp 8628 89
= 8470 8624
imp 8630 89
all 8631
imp 8632 89
* 944 307
= 8484 8634
imp 8635 89
all 8636
imp 8637 89
+ 8634 1
= 8639 5
imp 8640 89
all 8641
imp 8642 89
imp 8643 8488
imp 8638 8644
* 309 6
spec 8620 8646 8621
spec 8645 747 8647
= 8491 8646
= 8469 1
imp 8650 8488
spec 110 8491 1448
spec 8651 8646 8652
= 1 8624
mulS 309 5
law 8655
refl 8646
law 8657
subst 8654 8646 8491 8656 8658
mp 8649 8653 8659
mp 8633 8648 8660
= 8639 1209
imp 8662 89
all 8663
imp 8664 89
imp 1882 8665
imp 5416 8666
= 6375 2331
imp 8668 89
all 8669
imp 8670 89
* 2331 17
+ 8672 1
= 8673 2377
imp 8674 89
all 8675
imp 8676 89
imp 108 8677
imp 8671 8678
all 8679
= 6388 112
imp 8681 89
all 8682
imp 8683 89
* 2416 17
+ 8685 1
= 8686 148
imp 8687 89
all 8688
imp 8689 89
imp 108 8690
imp 8684 8691
all 8692
all 8693
spec 157 309 1448
spec 8694 309 8695
spec 8680 6 8696
spec 8667 1 8697
mp 5412 8698 5450
mp 186 8699 1448
mp 8629 8661 8700
mp 8596 8623 8701
= 748 748
spec 8590 17 1448
mp 8703 8704 8353
intro 8705
mp 8592 8702 8706
mp 8474 8587 8707
mp 8429 8468 8708
= 748 745
= 8239 1
imp 8711 8443
spec 110 748 1448
spec 8712 745 8713
= 1 8220
refl 745
law 8716
subst 8715 745 341 1448 8717
subst 8711 341 745 8718 1448
mp 8710 8714 8719
mp 8425 8709 8720
mp 8419 8420 8721
intro 8722
imp 204 89
spec 221 1 1448
spec 220 5 8725
mp 8724 8726 1448
mp 186 8723 8727
intro 8728
dne 8729
intro 8730
intro 8731
intro 8732
gen 8733
gen 8734
gen 8735
gen 8736
gen 8737
gen 8738
mp 758 8413 8739
intro 8740
+ 5 274
= 8742 127
spec 7598 274 1448
* 5 610
+ 17 8745
= 8746 1
= 25 42
spec 15 5 1448
spec 8748 274 8749
subst 8747 275 127 8179 8750
mp 8743 8744 8751
intro 8752
mp 7600 1448 8753
intro 8754
gen 8755
mp 278 8171 8756
intro 8757
dne 8758
intro 8759
gen 8760
gen 8761
gen 8762
gen 8763
mp 738 8741 8764
intro 8765
* 6 341
s 8767
* 8768 1
* 7440 17
s 8770
= 8769 8771
imp 8772 89
all 8773
imp 8774 89
imp 340 8775
all 8776
imp 8777 89
all 8778
imp 204 554
imp 380 8780
all 8781
* 6 263
s 8783
* 8784 1
* 6085 17
s 8786
= 8785 8787
imp 8788 89
all 8789
imp 8790 89
imp 605 8791
all 8792
imp 8793 89
all 8794
imp 8795 89
imp 8782 8796
imp 546 8797
spec 624 17 1448
spec 8798 5 8799
mp 675 8800 1448
mp 682 8801 1448
+ 7445 112
= 5 8803
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8034 8808
imp 8809 89
imp 856 7108
imp 267 8811
all 8812
all 8813
imp 8814 89
imp 8810 8815
imp 8816 89
imp 8817 89
all 8818
imp 8819 89
s 8173
* 609 341
+ 8822 17
* 8821 8823
+ 341 8824
= 8825 644
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
imp 642 8830
imp 8831 89
* 7471 112
s 8833
* 7470 700
+ 8835 127
* 8834 8836
+ 700 8837
= 8838 702
imp 8839 89
all 8840
imp 8841 89
imp 8842 89
imp 699 8843
imp 8844 89
imp 709 8845
imp 693 8846
all 8847
all 8848
imp 8849 89
imp 8832 8850
imp 8851 89
s 504
* 268 127
+ 8854 5
* 8853 8855
+ 127 8856
spec 8818 8857 1448
= 25 609
imp 8859 89
all 8860
imp 8861 89
imp 121 2921
spec 175 5 1448
spec 8863 268 8864
= 128 609
imp 8866 89
all 8867
imp 8868 89
= 25 127
imp 8870 89
all 8871
imp 8872 89
= 113 341
imp 8874 89
all 8875
imp 8876 89
imp 1637 121
imp 8877 8878
imp 108 811
imp 2956 8880
all 8881
spec 125 5 1448
spec 8882 112 8883
spec 8879 268 8884
mp 8873 8885 1448
+ 5983 1
= 8887 609
imp 8888 89
all 8889
imp 8890 89
= 128 5983
imp 8892 89
all 8893
imp 8894 89
* 51 341
= 1285 8896
imp 8897 89
all 8898
imp 8899 89
+ 8896 1
= 8901 5
imp 8902 89
all 8903
imp 8904 89
imp 8905 1637
imp 8900 8906
spec 2778 5545 2779
spec 8907 268 8908
= 112 5545
imp 4945 1637
spec 110 112 1448
spec 8911 5545 8912
= 1 5983
spec 56 112 1448
refl 5545
law 8916
subst 8914 5545 112 8915 8917
mp 8910 8913 8918
mp 8895 8909 8919
= 128 127
imp 8921 89
all 8922
imp 8923 89
= 376 307
imp 8925 89
all 8926
imp 8927 89
= 376 309
imp 8929 89
all 8930
imp 8931 89
= 8901 310
imp 8933 89
all 8934
imp 8935 89
imp 1637 8936
imp 8932 8937
= 376 740
imp 8939 89
all 8940
imp 8941 89
+ 5155 1
= 8943 1086
imp 8944 89
all 8945
imp 8946 89
imp 108 8947
imp 8942 8948
all 8949
= 8943 148
imp 8951 89
all 8952
imp 8953 89
imp 108 8954
imp 675 8955
all 8956
all 8957
spec 157 51 1448
spec 8958 168 8959
spec 8950 112 8960
spec 8938 112 8961
spec 434 17 1448
mp 8928 8962 8963
spec 92 112 1448
mp 8924 8964 8965
mp 8891 8920 8966
mp 8869 8886 8967
mp 8862 8865 8968
mp 642 1448 8969
* 1 8855
+ 8971 127
* 8972 269
+ 8973 5
= 8857 8974
spec 8827 8972 1448
s 652
* 8977 8823
+ 341 8978
* 1 8823
+ 8980 341
* 8981 610
+ 8982 17
= 8979 8983
s 8035
* 7439 263
+ 8986 5
* 8985 8987
+ 263 8988
* 1 8987
+ 8990 263
* 8991 7440
+ 8992 5
= 8989 8993
all 8994
s 8058
* 7470 17
+ 8997 5
* 8996 8998
+ 17 8999
* 1 8998
+ 9001 17
* 9002 7471
+ 9003 5
= 9000 9004
all 9005
all 9006
spec 637 268 1448
spec 9007 127 9008
spec 8995 5 9009
spec 8984 1 9010
mp 8975 8976 9011
intro 9012
mp 8829 8970 9013
intro 9014
mp 8832 1448 9015
= 8113 8837
imp 9017 89
all 9018
imp 9019 89
* 6651 1
= 9021 5
imp 9022 89
all 9023
imp 9024 89
+ 847 5
= 9026 6688
imp 9027 89
all 9028
imp 9029 89
imp 9030 89
imp 6687 9031
imp 9032 89
imp 9025 9033
imp 6695 9034
+ 8986 112
* 8771 9036
= 169 6697
imp 9038 89
all 9039
imp 9040 89
+ 6702 17
= 283 9042
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
imp 9041 9047
imp 9048 89
* 6697 1
= 9050 5
imp 9051 89
all 9052
imp 9053 89
+ 283 5
= 9055 9042
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 9041 9060
imp 9061 89
imp 9054 9062
imp 9049 9063
all 9064
= 169 7217
imp 9066 89
all 9067
imp 9068 89
+ 7222 17
= 1483 9070
imp 9071 89
all 9072
imp 9073 89
imp 9074 89
imp 9069 9075
imp 9076 89
* 7217 1
= 9078 5
imp 9079 89
all 9080
imp 9081 89
+ 1483 5
= 9083 9070
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 9069 9088
imp 9089 89
imp 9082 9090
imp 9077 9091
all 9092
all 9093
= 1306 644
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 642 9099
imp 9100 89
+ 1306 5
= 9102 644
imp 9103 89
all 9104
imp 9105 89
imp 9106 89
imp 642 9107
imp 9108 89
imp 656 9109
imp 9101 9110
all 9111
all 9112
all 9113
spec 670 263 1448
spec 9114 341 9115
spec 9094 5 9116
spec 9065 1 9117
spec 9035 9037 9118
mp 709 9119 1448
= 8113 8834
imp 9121 89
all 9122
imp 9123 89
* 944 700
s 9125
* 9126 127
s 9127
= 9021 9128
imp 9129 89
all 9130
imp 9131 89
* 9128 5
= 9021 9133
imp 9134 89
all 9135
imp 9136 89
imp 9132 9137
= 9050 17
imp 9139 89
all 9140
imp 9141 89
= 9050 69
imp 9143 89
all 9144
imp 9145 89
imp 9142 9146
all 9147
spec 459 8768 1448
spec 9148 8771 9149
spec 9138 9036 9150
* 6 700
s 9152
* 9153 1
= 9154 9128
imp 9155 89
all 9156
imp 9157 89
imp 1340 9158
spec 9159 5 1448
mp 693 9160 1448
mp 9124 9151 9161
mp 9020 9120 9162
intro 9163
intro 9164
gen 9165
gen 9166
mp 8849 9016 9167
intro 9168
mp 8852 8858 9169
intro 9170
mp 8820 1448 9171
intro 9172
gen 9173
mp 8779 8802 9174
intro 9175
dne 9176
intro 9177
intro 9178
intro 9179
gen 9180
gen 9181
gen 9182
gen 9183
mp 733 8766 9184
intro 9185
mp 642 1448 1448
intro 9187
intro 9188
mp 650 1448 9189
intro 9190
dne 9191
mp 642 1448 9192
mp 648 1448 1448
intro 9194
intro 9195
mp 650 1448 9196
intro 9197
dne 9198
+ 263 17
= 9200 8803
imp 9201 89
all 9202
imp 9203 89
= 8035 17
imp 9205 89
all 9206
+ 700 112
+ 7476 127
= 9208 9209
imp 9210 89
all 9211
imp 9212 89
* 8 7440
+ 9214 112
= 9200 9215
spec 9211 8 1448
* 18 7471
+ 9218 127
= 4424 9219
* 5 7440
+ 9221 112
= 1 700
refl 263
law 9224
subst 9223 263 9222 1448 9225
* 17 7471
+ 9227 127
+ 9228 1
= 9229 9219
* 7471 5
= 1 9231
refl 8035
law 9233
subst 9232 8035 17 1448 9234
subst 3166 17 8035 9235 3178
+ 9228 9231
= 9237 1
* 127 341
* 1 9239
* 5 9239
+ 342 112
+ 9241 9242
+ 5 9243
+ 3525 9244
+ 9240 9245
+ 1 9246
= 1 9219
= 9219 1
+ 9241 342
+ 5 9250
+ 3525 9251
+ 9240 9252
+ 1 9253
+ 9254 112
* 341 263
* 5 9256
* 17 9256
+ 9258 4946
+ 17 9259
+ 992 9260
+ 9257 9261
+ 5 9262
+ 9263 127
= 9264 1
+ 9253 112
+ 1 9266
+ 9262 127
+ 5 9268
= 9269 8
= 9268 1
+ 9252 112
+ 9240 9272
+ 9261 127
+ 9257 9274
+ 9257 1
= 9275 9276
= 9274 1
+ 9251 112
+ 3525 9279
+ 9260 127
+ 992 9281
+ 992 1
= 9282 9283
= 9281 1
+ 9250 112
+ 5 9286
+ 9259 127
+ 17 9288
= 9289 25
+ 9259 1
+ 4946 1
+ 9258 9292
= 9291 9293
* 263 700
* 112 9295
+ 9296 5
+ 9297 1
+ 9296 8
= 9298 9299
all 9300
spec 23 9241 1448
spec 9301 342 9302
spec 9294 112 9303
refl 9287
law 9305
subst 9290 9286 9243 9304 9306
+ 9260 1
+ 17 9291
= 9308 9309
+ 112 8
= 159 9311
all 9312
spec 23 5 1448
spec 9313 9250 9314
spec 9310 112 9315
subst 9285 9287 9244 9307 9316
refl 9280
law 9318
subst 9284 9279 9244 9317 9319
+ 9261 1
+ 992 9308
= 9321 9322
* 17 700
+ 9324 5
+ 9325 1
+ 9324 8
= 9326 9327
all 9328
spec 23 3525 1448
spec 9329 9251 9330
spec 9323 112 9331
subst 9278 9280 9245 9320 9332
refl 9273
law 9334
subst 9277 9272 9245 9333 9335
+ 9262 1
+ 9257 9321
= 9337 9338
* 17 9295
+ 9340 5
+ 9341 1
+ 9340 8
= 9342 9343
all 9344
spec 23 9240 1448
spec 9345 9252 9346
spec 9339 112 9347
subst 9271 9273 9246 9336 9348
refl 9267
law 9350
subst 9270 9266 9246 9349 9351
+ 9263 1
+ 5 9337
= 9353 9354
spec 23 1 1448
spec 22 9253 9356
spec 9355 112 9357
subst 9265 9267 9247 9352 9358
= 9219 8209
= 9218 1
+ 9239 341
+ 51 9362
* 13 9363
+ 5 17
+ 9256 263
+ 51 9366
* 9365 9367
= 9368 1
+ 9240 3525
+ 1 9370
+ 9371 9251
+ 9257 992
+ 5 9373
+ 9374 9260
= 9375 1
+ 9370 9251
+ 1 9377
+ 9373 9260
+ 5 9379
= 9380 8
+ 9373 1
+ 9257 9283
= 9382 9383
spec 9345 3525 9346
spec 9384 9251 9385
refl 9378
law 9387
subst 9381 9377 9253 9386 9388
+ 9374 1
+ 5 9382
= 9390 9391
spec 22 9370 9356
spec 9392 9251 9393
subst 9376 9378 9254 9389 9394
* 1 9363
* 5 9363
+ 9396 9397
* 5 9367
* 17 9367
+ 9399 9400
= 9401 1
+ 9371 9397
+ 9374 9400
= 9404 9390
= 9400 1
* 5 51
* 5 9362
+ 9407 9408
* 17 51
* 17 9366
+ 9410 9411
= 9412 1
+ 5 9408
+ 17 9411
= 9415 25
+ 9256 1
* 17 9417
+ 9258 70
= 9418 9419
* 112 8
+ 148 448
= 9421 9422
all 9423
spec 74 5 1448
spec 9424 9239 9425
spec 9420 341 9426
refl 9414
law 9428
subst 9416 9408 9250 9427 9429
+ 1 9411
= 9412 9431
refl 9409
law 9433
subst 9432 9407 5 4129 9434
subst 9413 9414 9251 9430 9435
* 17 376
+ 9410 70
= 9437 9438
spec 9424 51 9425
spec 9439 9362 9440
subst 9406 9409 9251 9436 9441
refl 9403
law 9443
subst 9405 9397 9251 9442 9444
+ 1 9400
= 9401 9446
= 9399 1
* 1 9362
+ 52 9449
* 5 9366
+ 9407 9451
= 9452 1
+ 1 9449
+ 5 9451
= 9455 8
* 5 9417
+ 9257 59
= 9457 9458
spec 74 1 1448
spec 73 9239 9460
spec 9459 341 9461
refl 9454
law 9463
subst 9456 9449 9370 9462 9464
+ 1 9451
= 9452 9466
spec 53 1 1448
refl 9450
law 9469
subst 9467 52 1 9468 9470
subst 9453 9454 9371 9465 9471
* 5 376
+ 9407 59
= 9473 9474
spec 73 51 9460
spec 9475 9362 9476
subst 9448 9450 9371 9472 9477
refl 9398
law 9479
subst 9447 9396 9371 9478 9480
subst 9402 9403 9372 9445 9481
* 9365 1
+ 59 70
= 9483 9484
spec 80 1 1448
spec 79 5 9486
spec 9485 9363 9487
subst 9369 9398 9372 9482 9488
subst 9369 9372 9254 9395 9489
* 13 7440
* 9365 7471
= 9492 9483
= 7471 1
+ 9362 51
+ 9366 51
= 9496 1
+ 51 341
+ 9239 9498
+ 9256 376
+ 51 9417
= 9500 9501
+ 9295 8
+ 9295 1
+ 5 9504
= 9503 9505
all 9506
spec 34 9239 1448
spec 9507 51 9508
spec 9502 341 9509
+ 9239 4467
+ 263 51
+ 9256 9512
= 9513 9417
+ 1 263
= 1341 9515
spec 15 341 1448
spec 9516 51 9517
refl 9511
law 9519
subst 9514 4467 9498 9518 9520
+ 9366 1
+ 9256 1341
= 9522 9523
+ 9295 5
+ 9525 1
= 9526 9503
all 9527
spec 23 9239 1448
spec 9528 341 9529
spec 9524 51 9530
subst 9497 9511 9499 9521 9531
subst 9497 9499 9363 9510 9532
s 9362
= 1 9496
+ 9362 0
s 9536
+ 9366 0
s 9538
= 9539 193
add0 9362
law 9541
refl 9537
law 9543
subst 9540 9536 9362 9542 9544
addS 9362 0
law 9546
subst 9497 9537 9534 9545 9547
refl 9495
law 9549
subst 9535 9495 9534 9548 9550
= 7471 193
= 7470 1
* 4453 341
* 9498 263
= 9555 1
+ 341 9239
spec 9516 9239 9517
+ 8896 9239
* 51 263
+ 9560 9256
+ 1 9256
= 9561 9562
spec 56 341 1448
refl 9559
law 9565
subst 9563 8896 341 9564 9566
* 9498 1
+ 55 3590
= 9568 9569
+ 51 5
* 9571 1
+ 55 59
= 9572 9573
all 9574
spec 80 51 1448
spec 9575 127 9576
spec 9570 341 9577
subst 9556 9559 9557 9567 9578
subst 9556 9557 9362 9558 9579
= 7470 2253
= 740 1
= 1 4467
= 4467 1
+ 127 0
s 9585
= 4040 193
add0 127
law 9588
refl 9586
law 9590
subst 9587 9585 127 9589 9591
addS 127 0
law 9593
subst 9584 9586 309 9592 9594
refl 4465
law 9596
subst 9583 4465 309 9595 9597
subst 9582 4465 4453 4470 9598
refl 7439
law 9600
subst 9581 309 4453 9599 9601
subst 9553 9554 9362 9580 9602
refl 7440
law 9604
subst 9552 7439 9362 9603 9605
subst 9494 9534 9495 9551 9606
subst 9494 9495 9363 9533 9607
refl 9491
law 9609
subst 9493 7440 9363 9608 9610
= 9218 7476
spec 8748 1 8749
refl 9214
law 9614
subst 9612 8 13 9613 9615
subst 9361 9491 9364 9611 9616
subst 9361 9364 9254 9490 9617
refl 9215
law 9619
subst 9360 9214 9254 9618 9620
subst 9249 9255 9247 9359 9621
subst 9248 9215 9247 9622 9620
+ 9244 9371
+ 4946 127
+ 9258 9625
+ 17 9626
+ 9627 9374
= 9628 1
+ 3525 9243
+ 9240 9630
+ 1 9631
+ 5 9632
+ 992 9626
+ 9257 9634
+ 5 9635
+ 17 9636
= 9637 1
+ 5 9631
+ 1 9639
+ 17 9635
+ 5 9641
= 9642 8
= 9641 1
+ 5 9630
+ 9240 9645
+ 17 9634
+ 9257 9647
= 9648 9276
+ 17 9283
+ 992 25
= 9650 9651
+ 5 113
= 9311 9653
all 9654
spec 34 5 1448
spec 9655 3525 9656
spec 9652 9243 9657
refl 9646
law 9659
subst 9649 9645 9245 9658 9660
+ 17 9276
+ 9257 25
= 9662 9663
spec 9655 9240 9656
spec 9664 9630 9665
subst 9644 9646 9246 9661 9666
refl 9640
law 9668
subst 9643 9639 9246 9667 9669
spec 9655 1 9656
spec 32 9631 9671
subst 9638 9640 9247 9670 9672
+ 9243 9371
+ 5 9674
+ 9626 9374
+ 17 9676
= 9677 25
= 9676 1
+ 3525 9242
+ 9240 9680
+ 1 9681
+ 9241 9682
+ 992 9625
+ 9257 9684
+ 5 9685
+ 9258 9686
= 9687 1
+ 9241 9681
+ 1 9689
+ 9258 9685
+ 5 9691
= 9692 8
= 9691 1
+ 9241 9680
+ 9240 9695
+ 9258 9684
+ 9257 9697
= 9698 9276
+ 9258 9283
+ 9258 1
+ 992 9701
= 9700 9702
+ 9296 1
+ 5 9704
= 9299 9705
all 9706
spec 34 9241 1448
spec 9707 3525 9708
spec 9703 9242 9709
refl 9696
law 9711
subst 9699 9695 9630 9710 9712
+ 9258 9276
+ 9257 9701
= 9714 9715
spec 9707 9240 9708
spec 9716 9680 9717
subst 9694 9696 9631 9713 9718
refl 9690
law 9720
subst 9693 9689 9631 9719 9721
+ 9258 8
+ 5 9701
= 9723 9724
spec 9707 1 9708
spec 9725 9681 9726
subst 9688 9690 9632 9722 9727
+ 9242 9371
+ 9241 9729
+ 9625 9374
+ 9258 9731
= 9732 9701
= 9731 1
+ 3525 112
+ 9240 9735
+ 1 9736
+ 342 9737
+ 992 127
+ 9257 9739
+ 5 9740
+ 4946 9741
= 9742 1
+ 342 9736
+ 1 9744
+ 4946 9740
+ 5 9746
= 9747 8
= 9746 1
+ 342 9735
+ 9240 9750
+ 4946 9739
+ 9257 9752
= 9753 9276
+ 4946 9283
+ 992 9292
= 9755 9756
+ 5695 8
+ 5695 1
+ 5 9759
= 9758 9760
all 9761
spec 34 342 1448
spec 9762 3525 9763
spec 9757 112 9764
refl 9751
law 9766
subst 9754 9750 9680 9765 9767
+ 4946 9276
+ 9257 9292
= 9769 9770
spec 9762 9240 9763
spec 9771 9735 9772
subst 9749 9751 9681 9768 9773
refl 9745
law 9775
subst 9748 9744 9681 9774 9776
+ 4946 8
+ 5 9292
= 9778 9779
spec 9762 1 9763
spec 9780 9736 9781
subst 9743 9745 9682 9777 9782
+ 112 9371
+ 342 9784
+ 127 9374
+ 4946 9786
= 9787 9292
= 9786 1
+ 112 9370
+ 1 9790
+ 127 9373
+ 5 9792
= 9793 8
= 9792 1
+ 112 3525
+ 9240 9796
+ 127 992
+ 9257 9798
= 9799 9276
= 128 8209
spec 15 112 1448
spec 9801 3525 9802
refl 9797
law 9804
subst 9800 9796 9735 9803 9805
+ 127 9276
+ 9257 128
= 9807 9808
+ 341 8
+ 5 1285
= 9810 9811
all 9812
spec 34 112 1448
spec 9813 9240 9814
spec 9809 3525 9815
subst 9795 9797 9736 9806 9816
refl 9791
law 9818
subst 9794 9790 9736 9817 9819
spec 9813 1 9814
spec 4460 9370 9821
subst 9789 9791 9737 9820 9822
refl 9785
law 9824
subst 9788 9784 9737 9823 9825
+ 9625 1
+ 4946 128
= 9827 9828
+ 5695 5
+ 9830 1
= 9831 9758
all 9832
spec 23 342 1448
spec 9833 112 9834
spec 9829 9371 9835
subst 9734 9785 9738 9826 9836
subst 9734 9738 9682 9783 9837
refl 9730
law 9839
subst 9733 9729 9682 9838 9840
+ 9626 1
+ 9258 9827
= 9842 9843
spec 9301 9242 9302
spec 9844 9371 9845
subst 9679 9730 9683 9841 9846
subst 9679 9683 9632 9728 9847
refl 9675
law 9849
subst 9678 9674 9632 9848 9850
+ 9627 1
+ 17 9842
= 9852 9853
spec 9313 9243 9314
spec 9854 9371 9855
subst 9629 9675 9633 9851 9856
subst 9629 9633 9247 9673 9857
+ 9244 8035
+ 9627 9231
= 9860 9852
= 9231 1
* 9363 1
* 9367 5
= 9864 1
* 9362 1
+ 55 9866
* 9366 5
+ 248 9868
= 9869 1
+ 1 9866
+ 5 9868
= 9872 8
= 9868 1
* 9239 1
+ 9875 3590
* 9256 5
* 263 5
+ 9877 9878
= 9879 1
+ 9240 3590
+ 9257 9878
= 9882 9276
* 263 1
= 9884 2253
spec 66 341 1448
spec 9885 1 9886
refl 9881
law 9888
subst 9883 3590 3525 9887 9889
+ 1 9878
= 9879 9891
= 9877 1
* 127 3525
* 341 992
= 9895 1
* 3502 341
* 342 1
* 5 3590
= 9898 9899
spec 85 127 4326
spec 9900 341 9901
* 3585 341
* 4340 263
= 9904 2253
= 3590 3525
spec 66 127 1448
spec 9906 1 9907
refl 9903
law 9909
subst 9905 3585 3502 9908 9910
= 1 9904
* 9878 1
* 263 59
= 9913 9914
all 9915
spec 86 127 1448
spec 9916 1 9917
spec 4343 341 9918
subst 9912 9903 9894 9919 9910
subst 9896 9903 9897 9911 9920
subst 9896 9897 9240 9902 9921
* 127 3590
* 341 9878
= 9924 3590
refl 9923
law 9926
subst 9925 3590 3525 9887 9927
* 9256 1
* 341 9884
= 9929 9930
spec 9916 341 9917
spec 9931 1 9932
subst 9893 9923 9894 9928 9933
subst 9893 9894 9240 9922 9934
refl 9876
law 9936
subst 9892 9875 9240 9935 9937
subst 9880 9881 9370 9890 9938
* 9366 1
+ 9929 9884
= 9940 9941
* 9525 1
* 9295 1
+ 9944 59
= 9943 9945
all 9946
spec 80 9239 1448
spec 9947 341 9948
spec 9942 1 9949
subst 9874 9876 9370 9939 9950
refl 9871
law 9952
subst 9873 9866 9370 9951 9953
+ 1 9868
= 9869 9955
refl 9867
law 9957
subst 9956 55 1 2825 9958
subst 9870 9871 9371 9954 9959
* 9367 1
+ 55 9940
= 9961 9962
spec 9575 9362 9576
spec 9963 1 9964
subst 9865 9867 9371 9960 9965
= 9231 64
subst 9967 7440 9363 9608 9234
subst 9862 9863 9371 9966 9968
refl 9859
law 9970
subst 9861 8035 9371 9969 9971
+ 1 9231
= 9237 9973
= 9228 1
= 9228 8209
= 9227 1
= 9227 70
refl 9221
law 9979
subst 9978 7440 9363 9608 9980
subst 9977 9397 9251 9442 9981
refl 9222
law 9983
subst 9976 9221 9251 9982 9984
subst 9975 9279 9244 9317 9985
+ 9222 8035
refl 9987
law 9988
subst 9974 9222 9244 9986 9989
subst 9238 9859 9624 9972 9990
subst 9238 9624 9247 9858 9991
subst 9238 9247 9215 9623 9992
subst 9230 8035 17 9236 9993
subst 9220 9222 263 9226 9994
mp 9216 9217 9995
intro 9996
mp 9213 1448 9997
intro 9998
gen 9999
mp 9207 1448 10000
intro 10001
dne 10002
mp 9204 1448 10003
intro 10004
gen 10005
mp 647 9199 10006
intro 10007
dne 10008
mp 661 9193 10009
intro 10010
intro 10011
intro 10012
gen 10013
gen 10014
gen 10015
gen 10016
gen 10017
mp 671 9186 10018
intro 10019
+ 4036 17
* 311 10021
+ 112 10022
= 10023 1
* 5 112
* 1 10025
* 17 112
* 1 10027
* 112 112
* 17 10029
* 1 10030
+ 17 10027
+ 5 10032
+ 10031 10033
+ 10028 10034
+ 10026 10035
+ 64 10036
* 5 10021
+ 10038 112
* 10039 309
+ 10040 17
= 1 10041
= 10041 1
+ 10031 10032
+ 10028 10044
+ 10026 10045
+ 64 10046
+ 10047 5
* 5 17
* 5 5834
* 5 2826
* 127 127
* 112 10052
* 5 10053
+ 112 2826
+ 10054 10055
+ 10051 10056
+ 10050 10057
+ 10049 10058
+ 10059 17
= 10060 1
+ 10046 5
+ 64 10062
+ 10058 17
+ 10049 10064
+ 10049 1
= 10065 10066
= 10064 1
+ 10045 5
+ 10026 10069
+ 10057 17
+ 10050 10071
+ 10050 1
= 10072 10073
= 10071 1
+ 10044 5
+ 10028 10076
+ 10056 17
+ 10051 10078
+ 10051 1
= 10079 10080
= 10078 1
+ 10032 5
+ 10031 10083
+ 10055 17
+ 10054 10085
+ 10054 1
= 10086 10087
= 10085 1
+ 5 10027
+ 17 10090
+ 112 25
+ 17 113
= 10092 10093
spec 4461 5 4462
spec 10094 10027 10095
+ 10027 5
+ 17 10097
+ 2826 17
+ 112 10099
= 10100 113
+ 2826 1
+ 1 2826
= 10102 10103
spec 15 10027 1448
spec 10104 5 10105
refl 10098
law 10107
subst 10101 10097 10090 10106 10108
+ 10055 1
+ 112 10102
= 10110 10111
spec 4480 10027 4481
spec 10112 5 10113
subst 10089 10098 10091 10109 10114
subst 10089 10091 10033 10096 10115
refl 10084
law 10117
subst 10088 10083 10033 10116 10118
+ 10056 1
+ 10054 10110
= 10120 10121
* 341 341
* 127 10123
* 17 10124
+ 10125 5
+ 10126 1
+ 10125 8
= 10127 10128
all 10129
spec 23 10031 1448
spec 10130 10032 10131
spec 10122 5 10132
subst 10082 10084 10034 10119 10133
refl 10077
law 10135
subst 10081 10076 10034 10134 10136
+ 10057 1
+ 10051 10120
= 10138 10139
* 17 9239
+ 10141 5
+ 10142 1
+ 10141 8
= 10143 10144
all 10145
spec 23 10028 1448
spec 10146 10044 10147
spec 10140 5 10148
subst 10075 10077 10035 10137 10149
refl 10070
law 10151
subst 10074 10069 10035 10150 10152
+ 10058 1
+ 10050 10138
= 10154 10155
* 17 952
+ 10157 5
+ 10158 1
+ 10157 8
= 10159 10160
all 10161
spec 23 10026 1448
spec 10162 10045 10163
spec 10156 5 10164
subst 10068 10070 10036 10153 10165
refl 10063
law 10167
subst 10067 10062 10036 10166 10168
+ 10059 1
+ 10049 10154
= 10170 10171
+ 10097 1
+ 10027 8
= 10173 10174
all 10175
spec 23 64 1448
spec 10176 10046 10177
spec 10172 5 10178
subst 10061 10063 10037 10169 10179
= 10041 42
= 10040 1
+ 10028 17
+ 64 10183
* 10184 4397
+ 10051 112
+ 10049 10186
* 10187 4453
= 10188 1
+ 64 10026
+ 10190 10045
+ 10049 10050
+ 10192 1
+ 10049 10073
= 10193 10194
spec 10176 10026 10177
spec 10195 10045 10196
* 64 4397
* 10183 4397
+ 10198 10199
* 10049 4453
* 10186 4453
+ 10201 10202
= 10203 1
+ 10190 10199
+ 10192 10202
= 10206 10193
= 10202 1
+ 10028 10031
+ 10209 10032
+ 10051 10054
+ 10211 1
+ 10051 10087
= 10212 10213
spec 10146 10031 10147
spec 10214 10032 10215
* 10028 4397
* 17 4397
+ 10217 10218
* 10051 4453
* 112 4453
+ 10220 10221
= 10222 1
+ 10209 10218
+ 10211 10221
= 10225 10212
= 10221 1
+ 9410 10027
* 112 51
+ 10229 2826
= 10230 10103
spec 53 17 1448
refl 10228
law 10233
subst 10231 9410 17 10232 10234
* 112 376
+ 10229 448
= 10236 10237
* 127 8
+ 3674 3585
= 10239 10240
all 10241
spec 74 17 1448
spec 10242 51 10243
spec 10238 112 10244
subst 10227 10228 10032 10235 10245
refl 10224
law 10247
subst 10226 10218 10032 10246 10248
+ 1 10221
= 10222 10250
= 10220 1
* 10028 51
* 10028 112
+ 10253 10254
* 10051 51
* 10051 127
+ 10256 10257
= 10258 1
+ 10028 10254
+ 10051 10257
= 10261 10080
= 10257 1
* 10027 112
* 1 10264
* 2826 127
* 5 10266
= 10267 59
* 2826 1
* 112 3585
= 10269 10270
all 4339
spec 86 17 1448
spec 10272 112 10273
spec 10271 112 10274
refl 10265
law 10276
subst 10268 10264 10030 10275 10277
* 10051 1
* 5 10269
= 10279 10280
spec 85 10027 4326
spec 10281 112 10282
subst 10263 10265 10031 10278 10283
refl 10260
law 10285
subst 10262 10254 10031 10284 10286
+ 1 10257
= 10258 10288
spec 53 10028 1448
refl 10255
law 10291
subst 10289 10253 10028 10290 10292
subst 10259 10260 10209 10287 10293
* 10051 376
+ 10256 10279
= 10295 10296
* 10141 8
* 10141 5
* 10141 1
+ 10299 10300
= 10298 10301
all 10302
spec 74 10028 1448
spec 10303 51 10304
spec 10297 112 10305
subst 10252 10255 10209 10294 10306
refl 10219
law 10308
subst 10251 10217 10209 10307 10309
subst 10223 10224 10210 10249 10310
* 10186 1
+ 10279 448
= 10312 10313
* 10142 1
+ 10300 59
= 10315 10316
all 10317
spec 80 10028 1448
spec 10318 17 10319
spec 10314 4397 10320
subst 10208 10219 10210 10311 10321
subst 10208 10210 10045 10216 10322
refl 10205
law 10324
subst 10207 10199 10045 10323 10325
+ 1 10202
= 10203 10327
= 10201 1
* 64 51
* 64 112
+ 10330 10331
* 10049 51
* 10049 127
+ 10333 10334
= 10335 1
+ 64 10331
+ 10049 10334
= 10338 10066
* 10049 1
* 5 70
= 10340 10341
spec 85 5 4326
spec 10342 112 10343
refl 10337
law 10345
subst 10339 10331 10026 10344 10346
+ 1 10334
= 10335 10348
spec 53 64 1448
refl 10332
law 10351
subst 10349 10330 64 10350 10352
subst 10336 10337 10190 10347 10353
* 10049 376
+ 10333 10340
= 10355 10356
* 10027 8
* 10027 5
* 10027 1
+ 10359 10360
= 10358 10361
all 10362
spec 74 64 1448
spec 10363 51 10364
spec 10357 112 10365
subst 10329 10332 10190 10354 10366
refl 10200
law 10368
subst 10328 10198 10190 10367 10369
subst 10204 10205 10191 10326 10370
* 10187 1
+ 10340 10312
= 10372 10373
* 10097 1
+ 10360 59
= 10375 10376
all 10377
spec 80 64 1448
spec 10378 10183 10379
spec 10374 4397 10380
subst 10189 10200 10191 10371 10381
subst 10189 10191 10047 10197 10382
* 10184 307
* 10187 309
= 10385 10372
= 309 1
spec 9801 51 9802
= 1 4465
= 4465 1
= 9586 193
add0 112
law 10392
refl 4432
law 10394
subst 10391 4162 112 10393 10395
addS 112 0
law 10397
subst 10390 4432 307 10396 10398
refl 4428
law 10400
subst 10389 4428 307 10399 10401
subst 10387 4428 4397 10388 10402
refl 10384
law 10404
subst 10386 307 4397 10403 10405
* 1 309
= 10040 10407
= 10039 1
+ 64 10028
+ 10410 17
+ 10049 10051
+ 10412 1
+ 10049 10080
= 10413 10414
spec 10176 10028 10177
spec 10415 17 10416
= 10039 4424
= 10038 1
* 1 10090
* 5 25
+ 10049 59
= 10421 10422
spec 73 5 9460
spec 10423 10027 10424
= 10038 59
= 10021 1
= 10021 42
spec 4330 17 4331
refl 627
law 10430
subst 10428 535 10027 10429 10431
subst 10427 10097 10090 10106 10432
refl 630
law 10434
subst 10426 627 10090 10433 10435
subst 10419 10420 10410 10425 10436
refl 631
law 10438
subst 10418 630 10410 10437 10439
subst 10409 10411 10184 10417 10440
refl 632
law 10442
subst 10408 631 10184 10441 10443
subst 10182 10384 10185 10406 10444
subst 10182 10185 10047 10383 10445
refl 633
law 10447
subst 10181 632 10047 10446 10448
subst 10043 10048 10037 10180 10449
subst 10042 633 10037 10450 10448
+ 10031 10090
+ 10028 10452
+ 10026 10453
+ 64 10454
+ 17 10455
+ 17 2826
+ 10054 10457
+ 10051 10458
+ 10050 10459
+ 10049 10460
+ 112 10461
= 10462 1
+ 17 10454
+ 64 10464
+ 112 10460
+ 10049 10466
= 10467 10066
= 10466 1
+ 17 10453
+ 10026 10470
+ 112 10459
+ 10050 10472
= 10473 10073
= 10472 1
+ 17 10452
+ 10028 10476
+ 112 10458
+ 10051 10478
= 10479 10080
= 10478 1
+ 10031 10091
+ 112 10457
+ 10054 10483
= 10484 10087
refl 10482
law 10486
subst 10485 10091 10033 10096 10487
+ 112 10087
+ 10054 113
= 10489 10490
spec 4461 10031 4462
spec 10491 10090 10492
subst 10481 10482 10034 10488 10493
refl 10477
law 10495
subst 10480 10476 10034 10494 10496
+ 112 10080
+ 10051 113
= 10498 10499
spec 4461 10028 4462
spec 10500 10452 10501
subst 10475 10477 10035 10497 10502
refl 10471
law 10504
subst 10474 10470 10035 10503 10505
+ 112 10073
+ 10050 113
= 10507 10508
spec 4461 10026 4462
spec 10509 10453 10510
subst 10469 10471 10036 10506 10511
refl 10465
law 10513
subst 10468 10464 10036 10512 10514
+ 112 10066
+ 10049 113
= 10516 10517
spec 4461 64 4462
spec 10518 10454 10519
subst 10463 10465 10037 10515 10520
= 10023 113
= 10022 1
+ 1 1113
+ 51 10524
* 10525 10090
+ 5 4322
+ 51 10527
* 10528 10457
= 10529 1
+ 10026 10209
+ 64 10531
+ 10090 10532
+ 10050 10211
+ 10049 10534
+ 10457 10535
= 10536 1
+ 10031 10027
+ 10028 10538
+ 10026 10539
+ 64 10540
+ 5 10541
+ 10054 2826
+ 10051 10543
+ 10050 10544
+ 10049 10545
+ 17 10546
= 10547 1
+ 5 10540
+ 64 10549
+ 17 10545
+ 10049 10551
= 10552 10066
= 10551 1
+ 5 10539
+ 10026 10555
+ 17 10544
+ 10050 10557
= 10558 10073
= 10557 1
+ 5 10538
+ 10028 10561
+ 17 10543
+ 10051 10563
= 10564 10080
+ 17 10087
+ 10054 25
= 10566 10567
spec 9655 10031 9656
spec 10568 10027 10569
refl 10562
law 10571
subst 10565 10561 10452 10570 10572
+ 17 10080
+ 10051 25
= 10574 10575
spec 9655 10028 9656
spec 10576 10538 10577
subst 10560 10562 10453 10573 10578
refl 10556
law 10580
subst 10559 10555 10453 10579 10581
+ 17 10073
+ 10050 25
= 10583 10584
spec 9655 10026 9656
spec 10585 10539 10586
subst 10554 10556 10454 10582 10587
refl 10550
law 10589
subst 10553 10549 10454 10588 10590
+ 17 10066
+ 10049 25
= 10592 10593
spec 9655 64 9656
spec 10594 10540 10595
subst 10548 10550 10455 10591 10596
+ 10027 10532
+ 5 10598
+ 2826 10535
+ 17 10600
= 10601 25
= 10600 1
+ 10027 10531
+ 64 10604
+ 2826 10534
+ 10049 10606
= 10607 10066
= 10606 1
+ 10027 10209
+ 10026 10610
+ 2826 10211
+ 10050 10612
= 10613 10073
= 10612 1
+ 10027 10031
+ 10028 10616
+ 2826 10054
+ 10051 10618
= 10619 10080
spec 10104 10031 10105
refl 10617
law 10622
subst 10620 10616 10538 10621 10623
+ 2826 10080
+ 10051 10102
= 10625 10626
+ 9239 8
+ 9239 1
+ 5 10629
= 10628 10630
all 10631
spec 34 10027 1448
spec 10632 10028 10633
spec 10627 10031 10634
subst 10615 10617 10539 10624 10635
refl 10611
law 10637
subst 10614 10610 10539 10636 10638
+ 2826 10073
+ 10050 10102
= 10640 10641
spec 10632 10026 10633
spec 10642 10209 10643
subst 10609 10611 10540 10639 10644
refl 10605
law 10646
subst 10608 10604 10540 10645 10647
+ 2826 10066
+ 10049 10102
= 10649 10650
spec 10632 64 10633
spec 10651 10531 10652
subst 10603 10605 10541 10648 10653
refl 10599
law 10655
subst 10602 10598 10541 10654 10656
+ 10457 1
+ 17 10102
= 10658 10659
spec 9313 10027 9314
spec 10660 10532 10661
subst 10537 10599 10542 10657 10662
subst 10537 10542 10455 10597 10663
* 51 10090
* 10524 10090
+ 10665 10666
* 51 10457
* 10527 10457
+ 10668 10669
= 10670 1
+ 10090 10666
+ 10457 10669
= 10673 10658
= 10669 1
+ 10026 10031
+ 10410 10676
+ 10050 10054
+ 10412 10678
= 10679 1
+ 10028 10676
+ 64 10681
+ 10051 10678
+ 10049 10683
= 10684 10066
+ 10051 10073
+ 10050 10080
= 10686 10687
+ 10141 1
+ 5 10689
= 10144 10690
all 10691
spec 34 10028 1448
spec 10692 10026 10693
spec 10688 10031 10694
refl 10682
law 10696
subst 10685 10681 10531 10695 10697
spec 10415 10676 10416
subst 10680 10682 10532 10698 10699
* 1113 10090
+ 10420 10701
* 5 10457
* 4322 10457
+ 10703 10704
= 10705 1
+ 10410 10701
+ 10412 10704
= 10708 10413
= 10704 1
* 1113 5
* 1113 10027
+ 10711 10712
* 4322 17
* 4322 2826
+ 10714 10715
= 10716 1
+ 10026 10712
+ 10050 10715
= 10719 10073
= 10715 1
* 112 10027
* 1 10722
* 127 2826
* 5 10724
= 10725 59
= 10724 1
* 535 112
* 4036 127
= 10729 3502
refl 10728
law 10731
subst 10730 535 10027 10429 10732
= 1 10729
* 4036 1
* 127 448
= 10735 10736
spec 4344 17 4345
spec 10737 112 10738
subst 10734 10728 10722 10739 10732
subst 10727 10728 10264 10733 10740
subst 10727 10264 10030 10275 10741
refl 10723
law 10743
subst 10726 10722 10030 10742 10744
spec 4325 10027 4327
subst 10721 10723 10031 10745 10746
refl 10718
law 10748
subst 10720 10712 10031 10747 10749
+ 1 10715
= 10716 10751
= 10714 1
* 1 148
* 5 146
= 10755 59
spec 4330 5 4331
refl 10754
law 10758
subst 10756 148 10025 10757 10759
spec 4325 5 4327
subst 10753 10754 10026 10760 10761
refl 10713
law 10763
subst 10752 10711 10026 10762 10764
subst 10717 10718 10676 10750 10765
* 4322 25
+ 10714 4323
= 10767 10768
* 17 341
* 10770 8
* 10770 5
* 10770 1
+ 10772 10773
= 10771 10774
all 10775
spec 74 1113 1448
spec 10776 5 10777
spec 10769 10027 10778
subst 10710 10713 10676 10766 10779
refl 10707
law 10781
subst 10709 10701 10676 10780 10782
+ 1 10704
= 10705 10784
refl 10702
law 10786
subst 10785 10420 10410 10425 10787
subst 10706 10707 10677 10783 10788
* 10527 1
+ 59 4323
= 10790 10791
spec 79 1113 9486
spec 10792 10090 10793
subst 10675 10702 10677 10789 10794
subst 10675 10677 10532 10700 10795
refl 10672
law 10797
subst 10674 10666 10532 10796 10798
+ 1 10669
= 10670 10800
= 10668 1
* 51 10027
+ 248 10803
* 51 2826
+ 5155 10805
= 10806 1
+ 5 10803
+ 17 10805
= 10809 25
spec 56 10027 1448
refl 10808
law 10812
subst 10810 10803 10027 10811 10813
+ 1 10805
= 10806 10815
spec 56 5 1448
refl 10804
law 10818
subst 10816 248 5 10817 10819
subst 10807 10808 10090 10814 10820
* 51 25
+ 5155 55
= 10822 10823
* 51 8
+ 248 55
= 10825 10826
all 10827
spec 74 51 1448
spec 10828 5 10829
spec 10824 10027 10830
subst 10802 10804 10090 10821 10831
refl 10667
law 10833
subst 10801 10665 10090 10832 10834
subst 10671 10672 10533 10799 10835
* 10528 1
+ 55 10790
= 10837 10838
spec 9575 10524 9576
spec 10839 10090 10840
subst 10530 10667 10533 10836 10841
subst 10530 10533 10455 10664 10842
* 10525 627
* 10528 10021
= 10845 10837
refl 10844
law 10847
subst 10846 627 10090 10433 10848
* 1 10021
= 10022 10850
= 311 1
+ 10524 51
+ 10527 51
= 10854 1
+ 51 1113
+ 1 10856
+ 5 376
+ 51 8
= 10858 10859
spec 34 1 1448
spec 33 51 10861
spec 10860 1113 10862
+ 1113 51
+ 1 10864
+ 4322 51
+ 5 10866
= 10867 8
+ 4322 1
+ 1 4322
= 10869 10870
spec 15 1113 1448
spec 10871 51 10872
refl 10865
law 10874
subst 10868 10864 10856 10873 10875
+ 10527 1
+ 5 10869
= 10877 10878
spec 22 1113 9356
spec 10879 51 10880
subst 10855 10865 10857 10876 10881
subst 10855 10857 10525 10863 10882
s 10524
= 1 10854
+ 10524 0
s 10886
+ 10527 0
s 10888
= 10889 193
add0 10524
law 10891
refl 10887
law 10893
subst 10890 10886 10524 10892 10894
addS 10524 0
law 10896
subst 10855 10887 10884 10895 10897
refl 10853
law 10899
subst 10885 10853 10884 10898 10900
= 311 193
= 310 1
* 4397 1
* 4453 5
= 10905 1
+ 55 448
+ 248 3674
= 10908 1
+ 1 448
+ 5 3674
= 10911 8
refl 10910
law 10913
subst 10912 448 1113 4332 10914
+ 1 3674
= 10908 10916
refl 10907
law 10918
subst 10917 55 1 2825 10919
subst 10909 10910 10524 10915 10920
* 4453 1
+ 55 3585
= 10922 10923
spec 9575 112 9576
spec 10924 1 10925
subst 10906 10907 10524 10921 10926
= 310 64
refl 490
law 10929
subst 10928 307 4397 10403 10930
subst 10903 10904 10524 10927 10931
refl 626
law 10933
subst 10902 490 10524 10932 10934
subst 10852 10884 10853 10901 10935
subst 10852 10853 10525 10883 10936
refl 628
law 10938
subst 10851 626 10525 10937 10939
subst 10523 10844 10526 10849 10940
subst 10523 10526 10455 10843 10941
refl 629
law 10943
subst 10522 628 10455 10942 10944
subst 10024 10456 10037 10521 10945
subst 10024 10037 633 10451 10946
gen 10947
gen 10948
gen 10949
gen 10950
mp 638 10020 10951
intro 10952
imp 605 8775
all 10954
imp 10955 89
all 10956
imp 10957 89
imp 204 10958
all 10959
spec 10959 1 1448
spec 92 1 1448
mp 92 10961 10962
intro 10963
imp 489 8775
all 10965
imp 10966 89
all 10967
imp 10968 89
imp 219 10969
imp 10959 10970
all 10971
= 7 0
imp 10973 89
all 10974
imp 10975 89
imp 10976 616
all 10977
imp 10978 89
all 10979
imp 10980 89
imp 97 10981
ind 10959
* 6 112
s 10984
* 10985 1
* 269 0
s 10987
= 10986 10988
imp 10989 89
all 10990
imp 10991 89
imp 10976 10992
all 10993
spec 10979 0 1448
imp 97 186
imp 399 10996
spec 1885 0 1886
spec 10997 1 10998
mp 10976 10999 1448
spec 97 1 1448
mp 97 11000 11001
mp 180 1872 11002
intro 11003
dne 11004
intro 11005
gen 11006
mp 10994 10995 11007
intro 11008
intro 11009
mp 10982 10983 11010
spec 7994 5 7995
mp 102 11012 7997
mp 219 11013 1448
mp 204 1448 11014
= 7 309
imp 11016 89
all 11017
imp 11018 89
* 7471 17
s 11020
= 8785 11021
imp 11022 89
all 11023
imp 11024 89
imp 11019 11025
all 11026
imp 11027 89
all 11028
imp 11029 89
* 566 5
= 11031 8985
imp 11032 89
all 11033
imp 11034 89
imp 11035 89
all 11036
= 113 112
imp 11038 89
all 11039
imp 11040 89
* 695 5
= 11042 8996
imp 11043 89
all 11044
imp 11045 89
imp 11046 89
all 11047
imp 11048 89
imp 340 11049
imp 8924 11050
imp 7469 11051
imp 1266 11052
imp 7046 7519
imp 380 11054
all 11055
* 842 5
s 9021
= 11057 11058
imp 11059 89
all 11060
imp 11061 89
imp 11062 89
all 11063
imp 11064 89
imp 219 11065
imp 7600 11066
imp 11056 11067
imp 7515 11068
all 11069
= 59 847
imp 11071 89
all 11072
imp 11073 89
imp 550 11074
imp 380 11075
all 11076
* 875 5
* 6771 1
s 11079
= 11078 11080
imp 11081 89
all 11082
imp 11083 89
imp 11084 89
all 11085
imp 11086 89
imp 219 11087
imp 561 11088
imp 11077 11089
imp 2322 11090
all 11091
all 11092
spec 582 112 1448
spec 11093 17 11094
spec 11070 17 11095
spec 11053 5 11096
mp 546 11097 1448
mp 557 11098 1448
spec 92 17 1448
mp 11041 11099 11100
mp 896 11101 1448
= 7 740
imp 11103 89
all 11104
imp 11105 89
* 9126 17
s 11107
= 9154 11108
imp 11109 89
all 11110
imp 11111 89
imp 11106 11112
all 11113
imp 11114 89
all 11115
imp 11116 89
= 7 944
imp 11118 89
all 11119
imp 11120 89
* 7744 1
* 7775 17
s 11123
= 11122 11124
imp 11125 89
all 11126
imp 11127 89
imp 11121 11128
all 11129
imp 11130 89
all 11131
imp 11132 89
* 127 11108
+ 11134 17
* 9126 11135
s 11136
= 9154 11137
imp 11138 89
all 11139
imp 11140 89
imp 11106 11141
all 11142
* 17 8985
+ 11144 1
spec 11131 11145 1448
* 875 1
= 11147 5
imp 11148 89
all 11149
imp 11150 89
s 9231
* 8834 11152
* 112 11152
+ 11154 5
* 7471 11155
s 11156
= 1 11137
* 9126 1
s 11159
* 127 11160
+ 11161 1
* 9126 11162
s 11163
* 9128 11160
= 11164 11165
* 7775 1
s 11167
* 5 11168
+ 11169 1
* 7775 11170
s 11171
* 7775 5
s 11173
* 11174 11168
= 11172 11175
all 11176
spec 593 7471 1448
spec 11177 112 11178
spec 11166 5 11179
refl 11157
law 11181
subst 11158 11157 11153 11180 11182
= 1 127
imp 11184 89
* 9128 11108
= 9154 11186
imp 11187 89
all 11188
imp 11189 89
* 7775 341
s 11191
= 11147 11192
imp 11193 89
all 11194
imp 11195 89
* 11192 5
= 11147 11197
imp 11198 89
all 11199
imp 11200 89
imp 11196 11201
= 9078 17
imp 11203 89
all 11204
imp 11205 89
= 9078 69
imp 11207 89
all 11208
imp 11209 89
imp 11206 11210
all 11211
* 193 263
s 11213
spec 459 11214 1448
spec 11212 8834 11215
spec 11202 11152 11216
= 11122 11192
imp 11218 89
all 11219
imp 11220 89
imp 1340 11221
spec 11222 1 1448
spec 210 1 1448
spec 209 127 11224
spec 462 1 1448
spec 461 127 11226
mp 11106 11227 1448
mp 2618 11225 11228
mp 11185 11229 1448
mp 1517 11223 11230
mp 9158 11217 11231
mp 11190 1448 11232
intro 11233
* 7775 112
s 11235
* 11192 11236
= 11122 11237
imp 11238 89
all 11239
imp 11240 89
subst 3418 1 127 1448 3420
* 944 847
s 11243
* 11244 1
= 11245 5
imp 11246 89
all 11247
imp 11248 89
* 11152 8834
= 1 11186
* 9128 1
* 1 9128
= 11252 11253
spec 66 8834 1448
spec 11254 11152 11255
refl 11153
law 11257
subst 11251 11153 11250 11256 11258
* 6741 1
= 11260 11108
imp 11261 89
all 11262
imp 11263 89
= 11245 11236
imp 11265 89
all 11266
imp 11267 89
* 11236 5
= 11245 11269
imp 11270 89
all 11271
imp 11272 89
imp 11268 11273
* 2331 283
s 11275
* 11276 1
= 11277 17
imp 11278 89
all 11279
imp 11280 89
= 11277 69
imp 11282 89
all 11283
imp 11284 89
imp 11281 11285
all 11286
spec 459 6712 1448
spec 11287 11152 11288
spec 11274 8834 11289
* 6712 17
= 11291 11152
spec 11262 17 1448
mp 11292 11293 1448
intro 11294
mp 11264 11290 11295
subst 11249 11250 11153 11259 11296
subst 11241 127 1 11242 11297
mp 11190 1448 11298
intro 11299
mp 11185 11234 11300
intro 11301
dne 11302
subst 11151 11153 11157 11183 11303
intro 11304
gen 11305
mp 11143 11146 11306
intro 11307
mp 11133 1448 11308
intro 11309
gen 11310
mp 11034 1448 11311
intro 11312
dne 11313
mp 11117 1448 11314
intro 11315
gen 11316
mp 11037 11102 11317
intro 11318
dne 11319
mp 11030 1448 11320
intro 11321
gen 11322
mp 10957 11015 11323
intro 11324
dne 11325
intro 11326
intro 11327
gen 11328
mp 10972 11011 11329
mp 10960 10964 11330
intro 11331
intro 11332
gen 11333
gen 11334
mp 625 10953 11335
intro 11336
s 148
* 17 11338
+ 11339 5
* 112 11340
s 11341
= 11342 1
* 17 17
* 5 11344
* 1 11345
+ 5665 10049
+ 11346 11347
+ 51 11348
s 535
* 11350 11338
= 1 11351
= 11351 1
+ 51 10049
+ 51 5665
* 11354 11355
+ 51 10027
+ 51 10025
* 11357 11358
= 11359 1
+ 11346 10049
+ 11355 11361
* 5 10030
+ 11363 10027
+ 11358 11364
= 11365 1
+ 5665 11361
+ 51 11367
+ 10025 11364
+ 51 11369
= 11370 376
+ 11363 1
+ 10025 11372
+ 10025 1
+ 11363 11374
= 11373 11375
+ 5834 8
+ 5834 1
+ 5 11378
= 11377 11379
all 11380
spec 34 5665 1448
spec 11381 11346 11382
spec 11376 10049 11383
refl 11368
law 11385
subst 11371 11367 11348 11384 11386
+ 11358 1
+ 51 11374
= 11388 11389
+ 9571 1
= 11391 10859
all 11392
spec 23 51 1448
spec 11393 5665 11394
spec 11390 11361 11395
subst 11366 11368 11349 11387 11396
* 51 11355
* 10049 11355
+ 11398 11399
* 51 11358
* 10027 11358
+ 11401 11402
= 11403 1
+ 11355 11399
+ 11358 11402
= 11406 11388
= 11402 1
+ 10049 11346
+ 10027 1
+ 1 10027
= 11410 11411
spec 15 10049 1448
spec 11412 11346 11413
* 10049 5665
+ 10333 11415
* 10027 51
* 10027 10025
+ 11417 11418
= 11419 1
+ 10049 11415
+ 10027 11418
= 11422 11410
= 11418 1
* 1 11344
* 5 11425
* 5 10029
* 17 11427
= 11428 1
* 64 11344
spec 10342 11344 10343
* 59 11344
* 69 10029
* 1 10029
= 11433 11434
= 70 5665
spec 66 5 1448
spec 11436 1 11437
refl 11432
law 11439
subst 11435 59 64 11438 11440
= 1 11433
* 148 1
* 112 59
= 11443 11444
all 11445
spec 86 5 1448
spec 11446 1 11447
spec 84 11344 11448
subst 11442 11432 11426 11449 11440
subst 11429 11432 11430 11441 11450
subst 11429 11430 11346 11431 11451
* 17 5665
* 5 11453
* 112 10025
* 17 11455
= 11456 70
= 11455 1
* 5665 17
* 10025 1
* 5 448
= 11460 11461
spec 85 17 4326
spec 11462 17 11463
* 70 17
* 148 112
= 11466 1113
= 448 1113
spec 66 17 1448
spec 11468 1 11469
refl 11465
law 11471
subst 11467 70 5665 11470 11472
= 1 11466
spec 10272 1 10273
spec 11445 17 11475
subst 11474 11465 11453 11476 11472
subst 11458 11465 11459 11473 11477
subst 11458 11459 11425 11464 11478
refl 11454
law 11480
subst 11457 11453 11425 11479 11481
* 17 448
= 10360 11483
spec 11446 17 11447
spec 11484 5665 11485
subst 11424 11454 11426 11482 11486
subst 11424 11426 11346 11452 11487
refl 11421
law 11489
subst 11423 11415 11346 11488 11490
+ 1 11418
= 11419 11492
spec 53 10049 1448
refl 11416
law 11495
subst 11493 10333 10049 11494 11496
subst 11420 11421 11409 11491 11497
* 10027 376
+ 11417 10360
= 11499 11500
* 2826 8
* 2826 5
+ 11503 10269
= 11502 11504
all 11505
spec 74 10049 1448
spec 11506 51 11507
spec 11501 5665 11508
subst 11408 11416 11409 11498 11509
subst 11408 11409 11361 11414 11510
refl 11405
law 11512
subst 11407 11399 11361 11511 11513
+ 1 11402
= 11403 11515
= 11401 1
* 51 51
* 51 5665
+ 11518 11519
* 51 10025
+ 11518 11521
= 11522 1
+ 51 11519
+ 51 11521
= 11525 376
spec 56 5665 1448
refl 11524
law 11528
subst 11526 11519 5665 11527 11529
+ 1 11521
= 11522 11531
spec 56 51 1448
refl 11520
law 11534
subst 11532 11518 51 11533 11535
subst 11523 11524 11355 11530 11536
* 51 376
+ 11518 55
= 11538 11539
spec 10828 51 10829
spec 11540 5665 11541
subst 11517 11520 11355 11537 11542
refl 11400
law 11544
subst 11516 11398 11355 11543 11545
subst 11404 11405 11362 11514 11546
* 11357 1
+ 55 10360
= 11548 11549
spec 9575 10049 9576
spec 11550 11355 11551
subst 11360 11400 11362 11547 11552
subst 11360 11362 11349 11397 11553
* 11354 584
* 11357 11338
= 11556 11548
= 11338 1
+ 5665 51
+ 1 10025
= 11374 11560
spec 15 5665 1448
spec 11561 51 11562
s 5665
+ 10025 51
= 1 11565
= 11565 1
+ 5665 0
s 11568
+ 10025 0
s 11570
= 11571 193
add0 5665
law 11573
refl 11569
law 11575
subst 11572 11568 5665 11574 11576
addS 5665 0
law 11578
subst 11567 11569 11564 11577 11579
refl 11559
law 11581
subst 11566 11559 11564 11580 11582
= 11338 193
refl 584
law 11585
subst 11584 70 5665 11470 11586
subst 11558 11564 11559 11583 11587
subst 11558 11559 11355 11563 11588
refl 11555
law 11590
subst 11557 584 11355 11589 11591
* 1 11338
= 11351 11593
= 11350 1
+ 10049 51
spec 11412 51 11413
s 10049
+ 10027 51
= 1 11599
= 11599 1
+ 10049 0
s 11602
+ 10027 0
s 11604
= 11605 193
add0 10049
law 11607
refl 11603
law 11609
subst 11606 11602 10049 11608 11610
addS 10049 0
law 11612
subst 11601 11603 11598 11611 11613
refl 11596
law 11615
subst 11600 11596 11598 11614 11616
= 11350 193
spec 11468 5 11469
refl 589
law 11620
subst 11618 69 10049 11619 11621
subst 11595 11598 11596 11617 11622
subst 11595 11596 11354 11597 11623
refl 590
law 11625
subst 11594 589 11354 11624 11626
subst 11353 11555 11356 11592 11627
subst 11353 11356 11349 11554 11628
subst 11352 590 11349 11629 11626
+ 11348 51
+ 10025 10027
+ 11363 11632
+ 11633 51
= 11634 1
+ 51 11347
+ 11346 11636
+ 11363 376
+ 51 11372
= 11638 11639
* 17 10053
+ 11641 8
+ 11641 1
+ 5 11643
= 11642 11644
all 11645
spec 34 11346 1448
spec 11646 51 11647
spec 11640 11347 11648
+ 11347 51
+ 11346 11650
+ 11632 51
+ 11363 11652
= 11653 11372
= 11652 1
+ 5665 11354
+ 10025 376
= 11657 11389
spec 11381 51 11382
spec 11658 10049 11659
+ 5665 11596
+ 10025 11599
= 11662 11374
refl 11661
law 11664
subst 11663 11596 11354 11597 11665
+ 11632 1
+ 10025 11410
= 11667 11668
+ 5834 5
+ 11670 1
= 11671 11377
all 11672
spec 23 5665 1448
spec 11673 10049 11674
spec 11669 51 11675
subst 11655 11661 11656 11666 11676
subst 11655 11656 11636 11660 11677
refl 11651
law 11679
subst 11654 11650 11636 11678 11680
+ 11633 1
+ 11363 11667
= 11682 11683
+ 11641 5
+ 11685 1
= 11686 11642
all 11687
spec 23 11346 1448
spec 11688 11347 11689
spec 11684 51 11690
subst 11635 11651 11637 11681 11691
subst 11635 11637 11349 11649 11692
s 11348
= 1 11634
+ 11348 0
s 11696
+ 11633 0
s 11698
= 11699 193
add0 11348
law 11701
refl 11697
law 11703
subst 11700 11696 11348 11702 11704
addS 11348 0
law 11706
subst 11635 11697 11694 11705 11707
refl 11631
law 11709
subst 11695 11631 11694 11708 11710
= 11342 193
= 11341 1
* 1 10049
+ 11714 5
+ 1 11715
* 17 11716
* 5 10027
+ 11718 17
+ 5 11719
* 112 11720
= 11721 1
* 17 11715
+ 70 11723
* 112 11719
+ 148 11725
= 11726 1
+ 5665 11723
+ 10025 11725
= 11729 11374
= 11725 1
* 17 11714
+ 11732 69
* 112 11718
+ 11734 535
= 11735 1
+ 11346 69
+ 11363 535
= 11738 11372
refl 11737
law 11740
subst 11739 69 10049 11619 11741
+ 1 535
= 11735 11743
= 11734 1
* 17 10049
* 1 11746
* 5 10722
= 11748 59
= 10722 1
* 10049 17
spec 11484 17 11485
* 69 17
= 10728 1113
refl 11753
law 11755
subst 11754 69 10049 11619 11756
= 1 10728
* 535 1
* 112 70
= 11759 11760
spec 10272 5 10273
spec 11761 17 11762
subst 11758 11753 11746 11763 11756
subst 11750 11753 11751 11757 11764
subst 11750 11751 11345 11752 11765
refl 11747
law 11767
subst 11749 11746 11345 11766 11768
* 5665 10049
spec 11462 10049 11463
* 70 10049
* 148 10027
= 11773 10028
refl 11772
law 11775
subst 11774 70 5665 11470 11776
= 1 11773
spec 11445 10049 11475
subst 11778 11772 11732 11779 11776
subst 11745 11772 11770 11777 11780
subst 11745 11770 11747 11771 11781
subst 11745 11747 11346 11769 11782
refl 11733
law 11784
subst 11744 11732 11346 11783 11785
subst 11736 11737 11361 11742 11786
+ 11718 1
* 112 11788
+ 11734 448
= 11789 11790
spec 10242 11714 10243
spec 11791 5 11792
subst 11731 11733 11361 11787 11793
refl 11728
law 11795
subst 11730 11723 11361 11794 11796
+ 1 11725
= 11726 11798
refl 11724
law 11800
subst 11799 70 5665 11470 11801
subst 11727 11728 11367 11797 11802
spec 10242 1 10243
spec 9423 11715 11804
subst 11722 11724 11367 11803 11805
subst 11722 11367 11348 11384 11806
= 11341 448
= 11340 1
+ 11715 1
+ 11719 5
= 11811 1
+ 11714 13
+ 11718 8
+ 5 11788
= 11814 11815
* 17 2826
+ 11817 8
+ 11817 1
+ 5 11819
= 11818 11820
all 11821
spec 34 11714 1448
spec 11822 1 11823
spec 11816 5 11824
+ 11714 8
+ 11718 18
= 11827 11788
refl 11826
law 11829
subst 11828 8 13 9613 11830
+ 11719 1
+ 11718 25
= 11832 11833
+ 11817 5
+ 11835 1
= 11836 11818
all 11837
spec 23 11714 1448
spec 11838 5 11839
spec 11834 1 11840
subst 11812 11826 11813 11831 11841
subst 11812 11813 11716 11825 11842
= 11340 13
= 11339 1
* 5 11355
* 17 11358
= 11847 1
+ 5 11714
spec 8748 11714 8749
* 5 5665
+ 9407 11851
* 17 10025
+ 9410 11853
= 11854 1
+ 5 11851
+ 17 11853
= 11857 25
= 11853 1
* 64 17
spec 10342 17 10343
* 59 17
* 69 112
= 11863 1113
refl 11862
law 11865
subst 11864 59 64 11438 11866
= 1 11863
spec 84 17 11448
subst 11868 11862 11851 11869 11866
subst 11859 11862 11860 11867 11870
subst 11859 11860 11714 11861 11871
refl 11856
law 11873
subst 11858 11851 11714 11872 11874
+ 1 11853
= 11854 11876
refl 11852
law 11878
subst 11877 9407 5 4129 11879
subst 11855 11856 11849 11875 11880
spec 9439 5665 9440
subst 11848 11852 11849 11881 11882
subst 11848 11849 11715 11850 11883
= 11339 70
refl 585
law 11886
subst 11885 584 11355 11589 11887
subst 11845 11846 11715 11884 11888
refl 586
law 11890
subst 11844 585 11715 11889 11891
subst 11809 11810 11716 11843 11892
refl 587
law 11894
subst 11808 586 11716 11893 11895
subst 11713 11717 11348 11807 11896
refl 588
law 11898
subst 11712 587 11348 11897 11899
subst 11343 11694 11631 11711 11900
subst 11343 11631 11349 11693 11901
subst 11343 11349 590 11630 11902
gen 11903
gen 11904
gen 11905
mp 594 11337 11906
intro 11907
* 6085 5
* 6712 1
s 11910
= 11909 11911
imp 11912 89
all 11913
imp 11914 89
imp 11915 89
all 11916
imp 11917 89
= 58 341
imp 11919 89
all 11920
spec 7468 193 1448
spec 434 1 1448
mp 434 11922 11923
= 113 127
imp 11925 89
all 11926
imp 11927 89
imp 811 186
imp 2318 11929
spec 1885 17 1886
spec 11930 112 11931
+ 193 5
= 11933 17
spec 603 5 1448
+ 6 17
= 11936 1
+ 51 13
+ 168 5
= 1 11939
= 11939 1
+ 4395 5
= 11942 1
+ 51 18
= 11944 376
refl 10859
law 11946
subst 11945 8 13 9613 11947
+ 4395 1
+ 51 25
= 11949 11950
spec 11393 5 11394
spec 11951 1 11952
subst 11943 10859 11938 11948 11953
= 11939 13
= 168 1
+ 5 51
spec 8748 51 8749
= 1 4423
= 4423 1
+ 5 0
s 11961
= 4431 193
add0 5
law 11964
refl 11962
law 11966
subst 11963 11961 5 11965 11967
addS 5 0
law 11969
subst 11960 11962 6 11968 11970
refl 11957
law 11972
subst 11959 11957 6 11971 11973
subst 11956 11957 9571 11958 11974
refl 7
law 11976
subst 11955 6 9571 11975 11977
subst 11941 11391 11938 11954 11978
subst 11940 7 11938 11979 11977
+ 376 5
spec 11393 1 11394
spec 11392 5 11982
= 11936 42
= 6 1
+ 1 51
spec 15 1 1448
spec 14 51 11987
= 1 11957
= 11957 1
+ 1 0
s 11991
= 11962 193
add0 1
law 11994
refl 11992
law 11996
subst 11993 11991 1 11995 11997
addS 1 0
law 11999
subst 11990 11992 193 11998 12000
refl 11986
law 12002
subst 11989 11986 193 12001 12003
subst 11985 11986 376 11988 12004
refl 11933
law 12006
subst 11984 193 376 12005 12007
subst 11937 11981 11938 11983 12008
subst 11937 11938 7 11980 12009
subst 11937 7 17 1448 12010
mp 11934 11935 12011
intro 12012
mp 605 11932 12013
mp 11928 12014 1448
mp 340 11924 12015
* 7622 5
s 11260
= 12017 12018
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
all 12023
imp 12024 89
* 6085 1
* 6084 6084
* 6084 12027
s 12028
= 12026 12029
imp 12030 89
all 12031
= 376 6084
imp 12033 89
all 12034
imp 12035 89
spec 533 562 1448
= 376 310
imp 12038 89
all 12039
imp 12040 89
imp 380 12041
imp 8932 12042
spec 446 168 1448
spec 12043 341 12044
mp 8928 12045 8963
mp 7515 12046 1448
mp 12036 12037 12047
* 740 847
s 12049
* 12050 5
s 11245
= 12051 12052
imp 12053 89
all 12054
imp 12055 89
imp 12056 89
all 12057
imp 12058 89
* 309 17
* 309 7621
* 12060 12061
+ 12062 5
* 7622 12063
= 12064 12018
imp 12065 89
all 12066
imp 12067 89
* 307 6084
* 3741 12069
+ 12070 1
spec 12057 12071 1448
* 6085 12071
* 6712 12070
s 12074
= 12073 12075
spec 12066 12070 1448
= 12064 1
* 6085 12070
+ 12079 12026
* 7622 12062
+ 12081 12017
= 12082 1
+ 12079 12029
* 7621 7621
* 7621 12085
s 12086
+ 12081 12087
= 12088 1
* 694 12070
s 12090
+ 12079 12091
* 6650 12062
s 12093
+ 12081 12094
= 12095 1
+ 6085 694
* 12097 12070
s 12098
+ 7622 6650
* 12100 12062
s 12101
* 1 12062
s 12103
= 12102 12104
= 1 6741
= 6741 1
+ 307 168
* 12108 263
s 12109
+ 309 307
* 12111 700
s 12112
= 12113 1
+ 6084 694
s 12115
= 1 12100
+ 7622 1
+ 7621 1
s 12119
= 12118 12120
spec 11 6084 1448
spec 12121 694 12122
refl 12097
law 12124
subst 12117 12097 12116 12123 12125
= 12113 193
* 12111 1
+ 747 490
= 12128 12129
+ 740 5
* 12131 1
+ 8223 59
= 12132 12133
all 12134
spec 80 307 1448
spec 12135 168 12136
spec 12130 263 12137
refl 12110
law 12139
subst 12127 12109 12115 12138 12140
subst 12114 12116 12097 12126 12141
s 4218
= 6741 12143
+ 307 17
s 12145
= 1 12111
addS 307 17
law 12148
refl 12108
law 12150
subst 12147 12108 12146 12149 12151
= 740 193
+ 309 112
= 1 12154
refl 12145
law 12156
subst 12155 12145 127 1448 12157
refl 309
law 12159
subst 12153 127 12145 12158 12160
subst 9582 12146 12108 12152 12161
refl 6712
law 12163
subst 12144 309 12108 12162 12164
subst 12107 12110 12097 12142 12165
subst 12106 6712 12097 12166 12164
refl 12099
law 12168
subst 12105 12097 6712 12167 12169
+ 12079 12090
s 12171
+ 12081 12093
s 12173
= 12174 193
= 1 12101
* 12100 1
* 7622 1
* 6650 1
+ 12178 12179
= 12177 12180
+ 12050 5
* 12182 1
* 12050 1
+ 12184 59
= 12183 12185
all 12186
spec 80 6085 1448
spec 12187 694 12188
spec 12181 12070 12189
refl 12098
law 12191
subst 12176 12098 12171 12190 12192
refl 12172
law 12194
subst 12175 12171 12098 12193 12195
addS 12079 12090
law 12197
subst 12096 12172 12099 12196 12198
subst 12096 12099 12075 12170 12199
+ 12081 193
= 12088 12201
= 1 12093
= 12093 1
* 168 3741
* 263 12069
* 12205 12206
* 700 12061
* 1 12208
= 12209 12086
* 307 12060
= 1 12211
= 12211 1
* 168 5
* 307 12214
* 307 17
* 309 12216
= 12217 747
refl 12215
law 12219
subst 12218 12214 263 1448 12220
+ 11718 10025
+ 10049 12222
+ 5 12223
= 1 12217
= 12217 1
+ 5 10049
* 4397 12227
* 4453 10032
= 12229 1
+ 12227 12222
+ 10032 1
+ 17 11410
= 12232 12233
spec 9313 10049 9314
spec 12234 12222 12235
* 51 12227
* 112 12227
+ 12237 12238
* 51 10032
* 127 10032
+ 12240 12241
= 12242 1
+ 12227 12238
+ 10032 12241
= 12245 12232
= 12241 1
+ 10025 11718
+ 1 5834
= 11378 12249
spec 15 10025 1448
spec 12250 11718 12251
* 112 10049
+ 148 12253
* 127 10027
+ 146 12255
= 12256 1
+ 10025 12253
+ 5834 12255
= 12259 11378
= 12255 1
* 5 535
* 17 4036
= 12263 70
refl 12262
law 12265
subst 12264 535 10027 10429 12266
* 10025 17
* 5834 1
* 17 3585
= 12269 12270
spec 11446 112 11447
spec 12271 17 12272
* 148 17
* 146 112
= 12275 1113
refl 12274
law 12277
subst 12276 148 10025 10757 12278
= 1 12275
* 146 1
* 127 70
= 12281 12282
spec 4344 5 4345
spec 12283 17 12284
subst 12280 12274 12253 12285 12278
subst 12261 12274 12268 12279 12286
subst 12261 12268 12262 12273 12287
subst 12261 12262 11718 12267 12288
refl 12258
law 12290
subst 12260 12253 11718 12289 12291
+ 1 12255
= 12256 12293
refl 12254
law 12295
subst 12294 148 10025 10757 12296
subst 12257 12258 12248 12292 12297
* 127 25
+ 146 3585
= 12299 12300
* 341 8
+ 4340 3590
= 12302 12303
all 12304
spec 74 112 1448
spec 12305 5 12306
spec 12301 10049 12307
subst 12247 12254 12248 12298 12308
subst 12247 12248 12222 12252 12309
refl 12244
law 12311
subst 12246 12238 12222 12310 12312
+ 1 12241
= 12242 12314
= 12240 1
* 51 10049
+ 248 12317
+ 5155 10803
= 12319 1
+ 5 12317
+ 17 10803
= 12322 25
spec 56 10049 1448
refl 12321
law 12325
subst 12323 12317 10049 12324 12326
+ 1 10803
= 12319 12328
refl 12318
law 12330
subst 12329 248 5 10817 12331
subst 12320 12321 12227 12327 12332
spec 10824 10049 10830
subst 12316 12318 12227 12333 12334
refl 12239
law 12336
subst 12315 12237 12227 12335 12337
subst 12243 12244 12231 12313 12338
spec 10924 12227 10925
subst 12230 12239 12231 12339 12340
subst 12230 12231 12224 12236 12341
* 4397 12214
* 4453 12216
= 12344 10922
= 12216 1
* 4395 5
* 4397 17
= 12348 1
+ 248 69
+ 5155 535
= 12351 1
+ 5 69
+ 17 535
= 12354 25
refl 12353
law 12356
subst 12355 69 10049 11619 12357
= 12351 11743
refl 12350
law 12360
subst 12359 248 5 10817 12361
subst 12352 12353 12227 12358 12362
= 10904 10907
spec 9575 17 9576
spec 12364 5 12365
subst 12349 12350 12227 12363 12366
= 12216 5665
refl 12214
law 12369
subst 12368 168 4395 4443 12370
subst 12346 12347 12227 12367 12371
refl 12343
law 12373
subst 12345 12214 12227 12372 12374
* 1 12216
= 12217 12376
subst 12377 307 4397 10403 12220
subst 12226 12343 12228 12375 12378
subst 12226 12228 12224 12342 12379
subst 12225 12215 12224 12380 12220
+ 5 10025
* 4395 12382
+ 17 5834
* 4397 12384
= 12385 1
+ 10049 11718
+ 12382 12387
+ 10027 11817
+ 12384 12389
= 12390 1
+ 10025 12387
+ 5 12392
+ 5834 12389
+ 17 12394
= 12395 25
= 12394 1
+ 10049 12248
+ 5834 11817
+ 10027 12399
= 12400 11410
refl 12398
law 12402
subst 12401 12248 12222 12252 12403
+ 5834 11410
+ 10027 11378
= 12405 12406
+ 952 8
+ 952 1
+ 5 12409
= 12408 12410
all 12411
spec 34 10025 1448
spec 12412 10049 12413
spec 12407 11718 12414
subst 12397 12398 12223 12404 12415
refl 12393
law 12417
subst 12396 12392 12223 12416 12418
+ 12384 1
+ 17 11378
= 12420 12421
spec 9313 10025 9314
spec 12422 12387 12423
subst 12391 12393 12224 12419 12424
* 51 12382
* 17 12382
+ 12426 12427
* 51 12384
* 112 12384
+ 12429 12430
= 12431 1
+ 12382 12427
+ 12384 12430
= 12434 12420
= 12430 1
+ 69 11853
* 112 5834
+ 535 12438
= 12439 1
+ 10049 11853
+ 10027 12438
= 12442 11410
= 12438 1
* 10049 112
spec 11484 112 11485
* 535 127
= 12447 3502
refl 11863
law 12449
subst 12448 69 10049 11619 12450
= 1 12447
spec 11761 112 11762
subst 12452 11863 11853 12453 12450
subst 12444 11863 12445 12451 12454
subst 12444 12445 11718 12446 12455
refl 12441
law 12457
subst 12443 11853 11718 12456 12458
+ 1 12438
= 12439 12460
refl 12437
law 12462
subst 12461 69 10049 11619 12463
subst 12440 12441 12387 12459 12464
* 112 25
+ 535 448
= 12466 12467
spec 10242 5 10243
spec 12468 10025 12469
subst 12436 12437 12387 12465 12470
refl 12433
law 12472
subst 12435 12427 12387 12471 12473
+ 1 12430
= 12431 12475
= 12429 1
+ 248 11521
* 51 5834
+ 5155 12479
= 12480 1
+ 5 11521
+ 17 12479
= 12483 25
spec 56 10025 1448
refl 12482
law 12486
subst 12484 11521 10025 12485 12487
+ 1 12479
= 12480 12489
refl 12478
law 12491
subst 12490 248 5 10817 12492
subst 12481 12482 12382 12488 12493
spec 10824 10025 10830
subst 12477 12478 12382 12494 12495
refl 12428
law 12497
subst 12476 12426 12382 12496 12498
subst 12432 12433 12388 12474 12499
spec 12364 12382 12365
subst 12386 12428 12388 12500 12501
subst 12386 12388 12224 12425 12502
* 4395 3741
* 4397 12060
= 12505 10904
= 12060 1
* 4397 5
* 4453 17
= 12509 1
+ 248 148
+ 5155 146
= 12512 1
+ 5 148
+ 17 146
= 12515 25
refl 12514
law 12517
subst 12516 148 10025 10757 12518
+ 1 146
= 12512 12520
refl 12511
law 12522
subst 12521 248 5 10817 12523
subst 12513 12514 12382 12519 12524
spec 10924 5 10925
subst 12510 12511 12382 12525 12526
= 12060 5665
refl 3741
law 12529
subst 12528 307 4397 10403 12530
subst 12507 12508 12382 12527 12531
refl 12504
law 12533
subst 12506 3741 12382 12532 12534
* 1 12060
= 12211 12536
refl 12205
law 12538
subst 12537 168 4395 4443 12539
subst 12213 12504 12383 12535 12540
subst 12213 12383 12224 12503 12541
subst 12213 12224 12215 12381 12542
subst 12213 12215 6084 12221 12543
subst 12212 12205 6084 12544 12539
* 7621 1
= 12546 12086
= 1 12208
= 12208 1
* 263 307
* 12550 6084
* 700 309
* 12552 7621
* 1 7621
= 12553 12554
* 700 1
= 12556 4218
spec 66 263 1448
spec 12557 307 12558
refl 12551
law 12560
subst 12555 12550 6084 12559 12561
= 1 12553
* 12552 1
* 700 747
= 12564 12565
* 847 5
* 12567 1
* 847 59
= 12568 12569
all 12570
spec 86 263 1448
spec 12571 307 12572
spec 12566 6084 12573
subst 12563 12551 12206 12574 12561
subst 12549 12551 12027 12562 12575
refl 12206
law 12577
subst 12548 12206 12027 12576 12578
refl 12028
law 12580
subst 12547 12027 12206 12579 12581
subst 12210 6084 12205 12545 12582
* 12060 1
* 6650 12584
* 12211 12556
= 12585 12586
* 6696 59
* 847 1
* 310 12589
= 12588 12590
all 12591
* 5069 59
* 1086 70
= 12593 12594
all 12595
all 12596
spec 541 168 1448
spec 12597 263 12598
spec 12592 3741 12599
spec 12587 12069 12600
subst 12204 12207 12028 12583 12601
refl 12090
law 12603
subst 12203 12090 12028 12602 12604
refl 12084
law 12606
subst 12202 12028 12090 12605 12607
subst 12089 12092 12075 12200 12608
+ 12081 1
= 12082 12610
refl 12080
law 12612
subst 12611 12026 12029 1448 12613
subst 12083 12084 12075 12609 12614
+ 12062 1
* 7622 12616
+ 12081 12178
= 12617 12618
* 12050 8
+ 12051 12184
= 12620 12621
all 12622
spec 74 6085 1448
spec 12623 12070 12624
spec 12619 1 12625
subst 12078 12080 12075 12615 12626
mp 12076 12077 12627
intro 12628
mp 12068 12072 12629
intro 12630
mp 12059 1448 12631
intro 12632
gen 12633
mp 12032 12048 12634
intro 12635
dne 12636
mp 12025 1448 12637
intro 12638
gen 12639
mp 11921 12016 12640
intro 12641
dne 12642
mp 11918 1448 12643
intro 12644
gen 12645
mp 218 1448 12646
intro 12647
dne 12648
intro 12649
intro 12650
intro 12651
intro 12652
gen 12653
gen 12654
gen 12655
gen 12656
mp 583 11908 12657
intro 12658
* 4036 69
= 12660 1
* 112 83
* 112 69
* 127 12663
= 12664 1
* 112 10341
* 146 148
= 1 12667
spec 12283 70 12284
refl 537
law 12670
subst 12668 537 12666 12669 12671
= 12664 3585
= 12663 1
* 17 148
= 1 12675
= 12675 1
= 12675 70
refl 10341
law 12679
subst 12678 70 5665 11470 12680
subst 12677 11851 11714 11872 12681
subst 12676 10341 11714 12682 12680
* 17 64
= 12253 1
* 1 69
= 12262 59
refl 12686
law 12688
subst 12687 69 10049 11619 12689
* 5665 5
spec 11462 5 11463
* 70 5
= 12274 5665
refl 12693
law 12695
subst 12694 70 5665 11470 12696
= 1 12274
spec 11445 5 11475
subst 12698 12693 12684 12699 12696
subst 12685 12693 12691 12697 12700
subst 12685 12691 12686 12692 12701
subst 12685 12686 11714 12690 12702
= 12663 448
refl 83
law 12705
subst 12704 59 64 11438 12706
subst 12674 12684 11714 12703 12707
subst 12674 11714 10341 12683 12708
refl 12662
law 12710
subst 12673 83 10341 12709 12711
subst 12665 12666 537 12672 12712
spec 10737 59 10738
subst 12661 12662 537 12713 12714
gen 12715
gen 12716
gen 12717
gen 12718
mp 542 12659 12719
intro 12720
spec 524 1 1448
mp 380 12722 1448
* 168 1
* 17 11344
s 12725
= 12724 12726
imp 12727 89
all 12728
imp 12729 89
s 59
* 6 12731
= 12732 528
spec 12728 12731 1448
s 64
* 193 12735
* 1 1
* 1 12737
s 12738
= 12736 12739
subst 3539 5 193 1448 3547
* 6 5
s 12742
* 6327 12743
= 12744 1
+ 12737 12738
+ 12737 12746
+ 12737 12747
+ 1 12748
+ 1 12749
+ 1 12750
+ 51 12751
+ 51 12752
* 193 193
* 193 12754
s 12755
* 6 6
* 6 12757
s 12758
= 1 12759
= 12759 1
+ 12752 51
+ 526 527
+ 526 12763
+ 526 12764
+ 5 12765
+ 5 12766
+ 5 12767
+ 51 12768
+ 12769 51
= 12770 1
+ 12751 51
+ 51 12772
+ 12768 51
+ 51 12774
= 12775 376
= 12774 1
+ 51 12750
+ 1 12778
spec 10860 12750 10862
+ 12750 51
+ 1 12781
+ 12767 51
+ 5 12783
= 12784 8
= 12783 1
+ 51 12749
+ 1 12787
spec 10860 12749 10862
+ 12749 51
+ 1 12790
+ 12766 51
+ 5 12792
= 12793 8
= 12792 1
+ 51 12748
+ 1 12796
spec 10860 12748 10862
+ 12748 51
+ 1 12799
+ 12765 51
+ 5 12801
= 12802 8
= 12801 1
+ 51 12747
+ 12737 12805
+ 526 376
+ 526 1
+ 51 12808
= 12807 12809
+ 11344 8
+ 11344 1
+ 5 12812
= 12811 12813
all 12814
spec 34 12737 1448
spec 12815 51 12816
spec 12810 12747 12817
+ 12747 51
+ 12737 12819
+ 12764 51
+ 526 12821
= 12822 12808
= 12821 1
+ 51 12746
+ 12737 12825
spec 12810 12746 12817
+ 12746 51
+ 12737 12828
+ 12763 51
+ 526 12830
= 12831 12808
= 12830 1
+ 51 12738
+ 12737 12834
spec 12810 12738 12817
+ 12738 51
+ 12737 12837
+ 527 51
+ 526 12839
= 12840 12808
+ 527 1
+ 1 527
= 12842 12843
spec 15 12738 1448
spec 12844 51 12845
refl 12838
law 12847
subst 12841 12837 12834 12846 12848
+ 12763 1
+ 526 12842
= 12850 12851
+ 11344 5
+ 12853 1
= 12854 12811
all 12855
spec 23 12737 1448
spec 12856 12738 12857
spec 12852 51 12858
subst 12833 12838 12835 12849 12859
subst 12833 12835 12825 12836 12860
refl 12829
law 12862
subst 12832 12828 12825 12861 12863
+ 12764 1
+ 526 12850
= 12865 12866
spec 12856 12746 12857
spec 12867 51 12868
subst 12824 12829 12826 12864 12869
subst 12824 12826 12805 12827 12870
refl 12820
law 12872
subst 12823 12819 12805 12871 12873
+ 12765 1
+ 526 12865
= 12875 12876
spec 12856 12747 12857
spec 12877 51 12878
subst 12804 12820 12806 12874 12879
subst 12804 12806 12796 12818 12880
refl 12800
law 12882
subst 12803 12799 12796 12881 12883
+ 12766 1
+ 5 12875
= 12885 12886
spec 22 12748 9356
spec 12887 51 12888
subst 12795 12800 12797 12884 12889
subst 12795 12797 12787 12798 12890
refl 12791
law 12892
subst 12794 12790 12787 12891 12893
+ 12767 1
+ 5 12885
= 12895 12896
spec 22 12749 9356
spec 12897 51 12898
subst 12786 12791 12788 12894 12899
subst 12786 12788 12778 12789 12900
refl 12782
law 12902
subst 12785 12781 12778 12901 12903
+ 12768 1
+ 5 12895
= 12905 12906
spec 22 12750 9356
spec 12907 51 12908
subst 12777 12782 12779 12904 12909
subst 12777 12779 12752 12780 12910
refl 12773
law 12912
subst 12776 12772 12752 12911 12913
+ 12769 1
+ 51 12905
= 12915 12916
spec 11393 12751 11394
spec 12917 51 12918
subst 12771 12773 12753 12914 12919
s 12752
= 1 12770
+ 12752 0
s 12923
+ 12769 0
s 12925
= 12926 193
add0 12752
law 12928
refl 12924
law 12930
subst 12927 12923 12752 12929 12931
addS 12752 0
law 12933
subst 12771 12924 12921 12932 12934
refl 12762
law 12936
subst 12922 12762 12921 12935 12937
= 12759 193
= 12758 1
+ 1 12737
+ 1 12941
+ 51 12942
* 376 12943
+ 5 526
+ 5 12945
+ 51 12946
* 9571 12947
= 12948 1
+ 1 12747
+ 12943 12950
+ 5 12764
+ 12947 12952
= 12953 1
+ 12942 12950
+ 51 12955
+ 12946 12952
+ 51 12957
= 12958 376
= 12957 1
+ 12941 12950
+ 1 12961
+ 12945 12952
+ 5 12963
= 12964 8
= 12963 1
+ 12737 12950
+ 1 12967
+ 526 12952
+ 5 12969
= 12970 8
+ 526 8
+ 5 12808
= 12972 12973
spec 12815 1 12816
spec 12974 12747 12975
refl 12968
law 12977
subst 12971 12967 12749 12976 12978
+ 12945 1
= 12980 12973
spec 22 12737 9356
spec 12981 12950 12982
subst 12966 12968 12750 12979 12983
refl 12962
law 12985
subst 12965 12961 12750 12984 12986
+ 12946 1
+ 5 12980
= 12988 12989
spec 22 12941 9356
spec 12990 12950 12991
subst 12960 12962 12751 12987 12992
refl 12956
law 12994
subst 12959 12955 12751 12993 12995
+ 12947 1
+ 51 12988
= 12997 12998
spec 11393 12942 11394
spec 12999 12950 13000
subst 12954 12956 12752 12996 13001
* 51 12943
* 1 12943
+ 13003 13004
* 51 12947
* 5 12947
+ 13006 13007
= 13008 1
+ 12943 13004
+ 12947 13007
= 13011 12997
= 13007 1
* 1 12942
+ 52 13014
* 5 12946
+ 9407 13016
= 13017 1
+ 1 13014
+ 5 13016
= 13020 8
= 13016 1
* 1 12941
+ 12737 13023
* 5 12945
+ 526 13025
= 13026 12808
* 5 8
+ 526 59
= 13028 13029
spec 73 1 9460
spec 13030 12737 13031
refl 13024
law 13033
subst 13027 13023 12746 13032 13034
spec 13030 12941 13031
subst 13022 13024 12747 13035 13036
refl 13019
law 13038
subst 13021 13014 12747 13037 13039
+ 1 13016
= 13017 13041
refl 13015
law 13043
subst 13042 52 1 9468 13044
subst 13018 13019 12950 13040 13045
spec 9475 12942 9476
subst 13013 13015 12950 13046 13047
refl 13010
law 13049
subst 13012 13004 12950 13048 13050
+ 1 13007
= 13008 13052
= 13006 1
* 51 12942
+ 11518 13055
* 51 12946
+ 11518 13057
= 13058 1
+ 51 13055
+ 51 13057
= 13061 376
= 13057 1
* 51 12941
+ 55 13064
* 51 12945
+ 248 13066
= 13067 1
+ 1 13064
+ 5 13066
= 13070 8
= 13066 1
* 51 12737
+ 55 13073
* 51 526
+ 248 13075
= 13076 1
+ 1 13073
+ 5 13075
= 13079 8
spec 56 12737 1448
refl 13078
law 13082
subst 13080 13073 12737 13081 13083
+ 1 13075
= 13076 13085
refl 13074
law 13087
subst 13086 55 1 2825 13088
subst 13077 13078 12941 13084 13089
spec 10828 1 10829
spec 10827 12737 13091
subst 13072 13074 12941 13090 13092
refl 13069
law 13094
subst 13071 13064 12941 13093 13095
+ 1 13066
= 13067 13097
refl 13065
law 13099
subst 13098 55 1 2825 13100
subst 13068 13069 12942 13096 13101
spec 10827 12941 13091
subst 13063 13065 12942 13102 13103
refl 13060
law 13105
subst 13062 13055 12942 13104 13106
+ 1 13057
= 13058 13108
refl 13056
law 13110
subst 13109 11518 51 11533 13111
subst 13059 13060 12943 13107 13112
spec 11540 12942 11541
subst 13054 13056 12943 13113 13114
refl 13005
law 13116
subst 13053 13003 12943 13115 13117
subst 13009 13010 12951 13051 13118
spec 9575 1 9576
spec 9574 12943 13120
subst 12949 13005 12951 13119 13121
subst 12949 12951 12752 13002 13122
* 376 12754
* 9571 12757
= 13125 9572
= 12757 1
* 376 376
* 9571 9571
= 13129 1
+ 376 12941
spec 11392 12941 11982
* 1 376
+ 11538 13133
* 51 9571
* 5 9571
+ 13135 13136
= 13137 1
+ 376 13133
+ 9571 13136
= 13140 11391
= 13136 1
+ 52 12737
+ 9407 526
+ 1 526
= 13144 13145
refl 13143
law 13147
subst 13146 52 1 9468 13148
spec 9475 1 9476
subst 13142 13143 12941 13149 13150
refl 13139
law 13152
subst 13141 13133 12941 13151 13153
+ 1 13136
= 13137 13155
= 13135 1
+ 11518 248
= 13158 1
+ 51 55
+ 51 248
= 13161 376
refl 13160
law 13163
subst 13162 55 1 2825 13164
+ 1 248
= 13158 13166
refl 11539
law 13168
subst 13167 11518 51 11533 13169
subst 13159 13160 376 13165 13170
spec 11540 1 11541
subst 13157 11539 376 13171 13172
refl 13134
law 13174
subst 13156 11538 376 13173 13175
subst 13138 13139 13131 13154 13176
spec 9574 376 13120
subst 13130 13134 13131 13177 13178
subst 13130 13131 12943 13132 13179
* 376 193
* 9571 6
= 13182 9572
refl 13181
law 13184
subst 13183 193 376 12005 13185
* 1 6
= 12757 13187
refl 12754
law 13189
subst 13188 193 376 12005 13190
subst 13127 13181 13128 13186 13191
subst 13127 13128 12943 13180 13192
refl 13124
law 13194
subst 13126 12754 12943 13193 13195
* 1 12757
= 12758 13197
refl 12755
law 13199
subst 13198 193 376 12005 13200
subst 12940 13124 12944 13196 13201
subst 12940 12944 12752 13123 13202
refl 12756
law 13204
subst 12939 12755 12752 13203 13205
subst 12761 12921 12762 12938 13206
subst 12761 12762 12753 12920 13207
subst 12760 12756 12753 13208 13205
+ 51 376
+ 51 12941
* 13210 13211
+ 51 9571
+ 51 12945
* 13213 13214
= 13215 1
+ 1 12950
+ 51 13217
+ 13211 13218
+ 5 12952
+ 51 13220
+ 13214 13221
= 13222 1
+ 12941 13218
+ 51 13224
+ 12945 13221
+ 51 13226
= 13227 376
= 13226 1
+ 12737 13218
+ 1 13230
+ 526 13221
+ 5 13232
= 13233 8
= 13232 1
+ 12737 13217
+ 51 13236
+ 526 13220
+ 51 13238
= 13239 376
= 13238 1
spec 12974 12950 12975
subst 13241 12968 12750 12979 13242
refl 13237
law 13244
subst 13240 13236 12750 13243 13245
spec 12810 13217 12817
subst 13235 13237 12778 13246 13247
refl 13231
law 13249
subst 13234 13230 12778 13248 13250
spec 12981 13218 12982
subst 13229 13231 12779 13251 13252
subst 13229 12779 12752 12780 13253
refl 13225
law 13255
subst 13228 13224 12752 13254 13256
+ 13214 1
+ 51 12980
= 13258 13259
spec 11393 12941 11394
spec 13260 13218 13261
subst 13223 13225 12753 13257 13262
* 51 13211
* 376 13211
+ 13264 13265
* 51 13214
* 9571 13214
+ 13267 13268
= 13269 1
+ 13211 13265
+ 13214 13268
= 13272 13258
= 13268 1
+ 1 12746
+ 13211 13275
+ 5 12763
+ 13214 13277
= 13278 1
+ 12941 13275
+ 51 13280
+ 12945 13277
+ 51 13282
= 13283 376
= 13282 1
+ 12737 13275
+ 1 13286
+ 526 13277
+ 5 13288
= 13289 8
spec 12974 12746 12975
refl 13287
law 13292
subst 13290 13286 12950 13291 13293
spec 12981 13275 12982
subst 13285 13287 13217 13294 13295
refl 13281
law 13297
subst 13284 13280 13217 13296 13298
spec 13260 13275 13261
subst 13279 13281 13218 13299 13300
* 1 13211
+ 13264 13302
* 5 13214
+ 13267 13304
= 13305 1
+ 13211 13302
+ 13214 13304
= 13308 13258
= 13304 1
+ 52 13023
+ 9407 13025
= 13312 1
+ 1 13023
+ 5 13025
= 13315 8
refl 13314
law 13317
subst 13316 13023 12746 13032 13318
+ 1 13025
= 13312 13320
refl 13311
law 13322
subst 13321 52 1 9468 13323
subst 13313 13314 13275 13319 13324
spec 9475 12941 9476
subst 13310 13311 13275 13325 13326
refl 13307
law 13328
subst 13309 13302 13275 13327 13329
+ 1 13304
= 13305 13331
= 13267 1
+ 11518 13064
+ 11518 13066
= 13335 1
+ 51 13064
+ 51 13066
= 13338 376
refl 13337
law 13340
subst 13339 13064 12941 13093 13341
= 13335 13097
refl 13334
law 13344
subst 13343 11518 51 11533 13345
subst 13336 13337 13211 13342 13346
spec 11540 12941 11541
subst 13333 13334 13211 13347 13348
refl 13303
law 13350
subst 13332 13264 13211 13349 13351
subst 13306 13307 13276 13330 13352
spec 9574 13211 13120
subst 13274 13303 13276 13353 13354
subst 13274 13276 13218 13301 13355
refl 13271
law 13357
subst 13273 13265 13218 13356 13358
+ 1 13268
= 13269 13360
refl 13266
law 13362
subst 13361 13264 13211 13349 13363
subst 13270 13271 13219 13359 13364
* 13213 1
+ 55 9572
= 13366 13367
spec 9575 376 9576
spec 13368 13211 13369
subst 13216 13266 13219 13365 13370
subst 13216 13219 12753 13263 13371
* 193 1
s 13373
* 13210 13374
* 13213 12743
= 13376 13366
= 12743 1
+ 12941 51
+ 12945 51
= 13380 1
+ 51 12737
+ 1 13382
spec 10860 12737 10862
+ 12737 51
+ 1 13385
+ 526 51
+ 5 13387
= 13388 8
= 12808 13145
spec 15 12737 1448
spec 13390 51 13391
refl 13386
law 13393
subst 13389 13385 13382 13392 13394
spec 12981 51 12982
subst 13381 13386 13383 13395 13396
subst 13381 13383 13211 13384 13397
s 12941
= 1 13380
+ 12941 0
s 13401
+ 12945 0
s 13403
= 13404 193
add0 12941
law 13406
refl 13402
law 13408
subst 13405 13401 12941 13407 13409
addS 12941 0
law 13411
subst 13381 13402 13399 13410 13412
refl 13379
law 13414
subst 13400 13379 13399 13413 13415
= 12743 193
= 12742 1
* 376 1
* 9571 5
= 13420 1
+ 55 12737
+ 248 526
= 13423 13145
refl 13422
law 13425
subst 13424 55 1 2825 13426
spec 9574 1 13120
subst 13421 13422 12941 13427 13428
= 12742 64
refl 13373
law 13431
subst 13430 193 376 12005 13432
subst 13418 13419 12941 13429 13433
refl 13374
law 13435
subst 13417 13373 12941 13434 13436
subst 13378 13399 13379 13416 13437
subst 13378 13379 13211 13398 13438
refl 13375
law 13440
subst 13377 13374 13211 13439 13441
* 1 12743
= 12744 13443
s 193
= 6327 1
+ 376 51
+ 9571 51
= 13448 1
+ 51 11986
+ 51 11957
= 13451 376
refl 13450
law 13453
subst 13452 11986 376 11988 13454
spec 11392 51 11982
subst 13449 13450 13210 13455 13456
s 376
= 1 13448
+ 376 0
s 13460
+ 9571 0
s 13462
= 13463 193
add0 376
law 13465
refl 13461
law 13467
subst 13464 13460 376 13466 13468
addS 376 0
law 13470
subst 13449 13461 13458 13469 13471
refl 13447
law 13473
subst 13459 13447 13458 13472 13474
= 6327 193
refl 13445
law 13477
subst 13476 193 376 12005 13478
subst 13446 13458 13447 13475 13479
subst 13446 13447 13210 13457 13480
* 13445 13374
refl 13482
law 13483
subst 13444 13445 13210 13481 13484
subst 12745 13375 13212 13442 13485
subst 12745 13212 12753 13372 13486
subst 12745 12753 12756 13209 13487
subst 12740 193 5 12741 13488
mp 12733 12734 13489
intro 13490
mp 12730 1448 13491
intro 13492
gen 13493
mp 196 12723 13494
intro 13495
dne 13496
intro 13497
gen 13498
mp 534 12721 13499
intro 13500
spec 198 1 1448
mp 380 3411 1448
mp 3407 13503 3421
intro 13504
mp 192 13502 13505
intro 13506
gen 13507
mp 525 13501 13508
intro 13509
imp 512 89
all 13511
= 8015 17
imp 13513 89
all 13514
imp 13515 89
imp 13516 89
imp 792 13517
imp 13518 89
imp 13519 89
all 13520
imp 13521 89
* 193 5
spec 502 13523 1448
spec 13522 17 13524
imp 800 89
all 13526
imp 13527 89
spec 13526 1 1448
imp 8022 800
* 563 1
+ 13531 5
= 13532 263
imp 13533 89
all 13534
imp 13535 89
imp 13536 89
imp 5799 13537
imp 13538 89
imp 13539 5808
all 13540
= 505 700
imp 13542 89
all 13543
imp 13544 89
imp 13545 89
imp 273 13546
imp 13547 89
= 700 275
imp 13549 89
all 13550
imp 13551 89
imp 13552 89
imp 273 13553
imp 13554 89
imp 13548 13555
all 13556
all 13557
spec 516 112 1448
spec 13558 17 13559
spec 13541 5 13560
spec 13530 1 13561
mp 512 13562 1448
mp 282 13529 13563
intro 13564
mp 13528 1448 13565
intro 13566
gen 13567
mp 13512 13525 13568
intro 13569
dne 13570
gen 13571
gen 13572
gen 13573
mp 523 13510 13574
intro 13575
mp 511 1448 8161
intro 13577
dne 13578
mp 273 1448 13579
mp 509 1448 1448
intro 13581
intro 13582
mp 511 1448 13583
intro 13584
dne 13585
spec 646 1 1448
= 341 1
= 1 8174
subst 13589 505 127 1448 8185
subst 13588 505 275 8186 13590
mp 276 13587 13591
intro 13592
mp 648 1448 13593
intro 13594
gen 13595
mp 508 13586 13596
intro 13597
dne 13598
mp 279 13580 13599
intro 13600
intro 13601
gen 13602
gen 13603
gen 13604
gen 13605
mp 517 13576 13606
intro 13607
= 491 168
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
imp 489 13613
imp 13614 89
imp 13615 89
all 13616
imp 13617 89
imp 501 13618
all 13619
= 7 168
imp 13621 89
all 13622
imp 13623 89
+ 12724 5
= 13625 0
imp 13626 89
all 13627
imp 13628 89
imp 13629 89
imp 13624 13630
imp 13631 89
imp 13632 89
all 13633
imp 13634 89
ind 501
+ 58 0
= 13637 0
imp 13638 89
all 13639
imp 13640 89
imp 13641 89
imp 434 13642
imp 13643 89
spec 13633 0 1448
mp 434 1448 11923
* 193 0
+ 13647 0
= 13648 0
spec 13639 0 1448
* 6 0
+ 13651 0
= 13652 1
mul0 193
law 13654
add0 13647
law 13656
subst 13653 13647 0 13655 13657
mp 13649 13650 13658
intro 13659
mp 13641 13646 13660
intro 13661
mp 13644 13645 13662
intro 13663
mp 13635 13636 13664
+ 747 5
= 13666 307
imp 13667 89
all 13668
imp 13669 89
imp 13670 89
imp 11019 13671
imp 13672 89
imp 13673 89
all 13674
imp 13675 89
mp 495 1448 1448
intro 13677
intro 13678
mp 497 1448 13679
intro 13680
dne 13681
+ 8223 5
= 13683 309
imp 13684 89
all 13685
imp 13686 89
imp 13687 89
imp 11106 13688
imp 13689 89
imp 13690 89
all 13691
imp 13692 89
= 6 307
imp 13694 89
= 6023 309
imp 13696 89
all 13697
imp 13698 89
+ 747 168
= 13700 307
imp 13701 89
all 13702
imp 13703 89
imp 13704 89
imp 13699 13705
imp 13706 89
spec 13691 6 1448
imp 11956 89
= 6028 5
imp 13710 89
all 13711
imp 13712 89
imp 13709 13713
imp 1882 13714
spec 210 6 1448
spec 13715 307 13716
mp 7346 13717 1448
mp 13695 13718 1448
mp 13699 1448 13719
+ 490 6
= 13721 168
spec 13702 1 1448
+ 310 168
= 13724 1
s 491
s 8207
= 13727 193
refl 13726
law 13729
subst 13728 491 17 1448 13730
addS 490 5
law 13732
subst 13725 13726 168 13731 13733
mp 13722 13723 13734
intro 13735
mp 13704 13720 13736
intro 13737
mp 13707 13708 13738
intro 13739
mp 13693 1448 13740
intro 13741
+ 747 0
= 13743 307
imp 13744 89
all 13745
imp 13746 89
imp 13747 89
imp 8932 13748
imp 13749 89
spec 13691 0 1448
spec 434 112 1448
mp 8932 1448 13752
* 307 193
+ 13754 0
= 13755 168
spec 13745 193 1448
+ 8646 0
= 13758 1
+ 490 307
= 8491 1
+ 64 1
+ 64 168
= 13762 13763
= 1 309
subst 2619 6 307 1448 2621
refl 307
law 13767
subst 13765 307 6 13766 13768
+ 58 6
refl 13770
law 13771
subst 13764 6 307 13769 13772
subst 13761 13721 168 13734 13773
mulS 307 1
law 13775
add0 13754
law 13777
subst 13759 13754 13760 13776 13778
subst 13759 13760 168 13774 13779
mp 13756 13757 13780
intro 13781
mp 13747 13753 13782
intro 13783
mp 13750 13751 13784
intro 13785
mp 13693 1448 13786
intro 13787
mp 13695 13742 13788
intro 13789
dne 13790
mp 13693 1448 13791
intro 13792
gen 13793
mp 494 13682 13794
intro 13795
dne 13796
intro 13797
mp 497 1448 8381
intro 13799
dne 13800
mp 489 13798 13801
mp 13676 1448 13802
intro 13803
gen 13804
mp 500 1448 13805
intro 13806
dne 13807
intro 13808
gen 13809
mp 13620 13665 13810
gen 13811
mp 503 13608 13812
intro 13813
= 8 307
imp 13815 89
all 13816
imp 13817 89
imp 13818 471
imp 380 13819
all 13820
imp 13821 475
imp 13822 89
imp 13823 89
imp 380 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
imp 483 13829
all 13830
= 8 0
imp 13832 89
all 13833
imp 13834 89
imp 13835 471
imp 380 13836
all 13837
imp 13838 200
imp 13839 89
imp 13840 89
imp 380 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
ind 483
= 59 168
imp 13848 89
all 13849
imp 13850 89
imp 13835 13851
imp 380 13852
all 13853
imp 102 89
imp 13854 13855
imp 13856 89
imp 13857 89
imp 434 13858
imp 13859 89
spec 13844 193 1448
= 376 0
imp 13862 89
all 13863
imp 13864 89
spec 181 0 1448
spec 2607 1 2608
spec 2606 0 13867
mp 380 13868 1448
mp 13835 13869 1448
mp 13865 13866 13870
intro 13871
dne 13872
intro 13873
intro 13874
gen 13875
mp 13854 1448 13876
mp 102 13877 7997
intro 13878
mp 13857 13646 13879
intro 13880
mp 13860 13861 13881
intro 13882
mp 13846 13847 13883
= 8 309
imp 13885 89
all 13886
imp 13887 89
imp 13888 471
imp 380 13889
all 13890
imp 13891 1868
imp 13892 89
imp 13893 89
imp 380 13894
imp 13895 89
imp 13896 89
all 13897
imp 13898 89
* 5 168
= 376 13900
imp 13901 89
all 13902
imp 13903 89
* 17 307
= 59 13905
imp 13906 89
all 13907
imp 13908 89
imp 13818 13909
imp 380 13910
all 13911
= 113 13900
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13912 13917
imp 13918 89
imp 13919 89
imp 13904 13920
imp 13921 89
spec 13897 13187 1448
= 376 168
imp 13924 89
all 13925
imp 13926 89
spec 445 6 3549
mp 380 13928 1448
spec 434 5 1448
mp 13927 13929 13930
mp 13904 1448 13931
imp 2619 89
= 70 112
imp 13934 89
all 13935
imp 13936 89
= 70 148
imp 13938 89
all 13939
imp 13940 89
imp 13937 13941
spec 459 1 1448
spec 458 5 13943
spec 13942 168 13944
imp 550 598
imp 380 13946
spec 13947 1 1448
mp 380 13948 1448
spec 461 17 11226
spec 209 168 11224
mp 13818 13951 1448
mp 13933 13952 1448
mp 489 13950 13953
mp 467 13949 13954
mp 471 13945 13955
mp 13909 1448 13956
intro 13957
= 64 13900
spec 13907 5 1448
= 5665 13905
subst 3418 1 168 1448 3420
* 1 307
= 490 13963
spec 66 168 1448
spec 13964 5 13965
subst 13961 168 1 13962 13966
mp 13959 13960 13967
intro 13968
mp 13909 1448 13969
intro 13970
mp 13933 13958 13971
intro 13972
dne 13973
intro 13974
intro 13975
gen 13976
mp 13912 1448 13977
= 8 13900
imp 13979 89
all 13980
imp 13981 89
spec 7151 1 7152
spec 8881 13187 13983
mp 121 13984 1448
spec 386 1 1448
spec 385 6 13986
mp 13927 13987 13930
mp 13982 13985 13988
mp 13916 13978 13989
intro 13990
mp 13919 13932 13991
intro 13992
mp 13922 13923 13993
intro 13994
intro 13995
mp 121 1448 1448
intro 13997
intro 13998
mp 476 1448 13999
intro 14000
dne 14001
mp 121 13996 14002
intro 14003
mp 474 1448 1448
intro 14005
intro 14006
mp 476 1448 14007
intro 14008
dne 14009
mp 474 14004 14010
intro 14011
mp 477 1448 1448
intro 14013
intro 14014
mp 479 1448 14015
intro 14016
dne 14017
mp 477 14012 14018
intro 14019
mp 479 1448 7307
intro 14021
dne 14022
mp 380 14020 14023
intro 14024
mp 480 14025 1448
mp 13899 1448 14026
intro 14027
gen 14028
mp 482 1448 14029
intro 14030
dne 14031
intro 14032
gen 14033
mp 13831 13884 14034
gen 14035
mp 485 13814 14036
intro 14037
+ 4423 1
= 14039 11957
imp 14040 89
all 14041
imp 14042 89
= 4478 18
imp 14044 89
all 14045
imp 14046 89
imp 14047 2956
all 14048
spec 166 5 1448
spec 14049 1 14050
spec 164 51 14051
= 169 11957
imp 14053 89
all 14054
imp 14055 89
= 14039 168
imp 14057 89
all 14058
imp 14059 89
+ 4428 1
= 14061 307
imp 14062 89
all 14063
imp 14064 89
= 14061 5
imp 14066 89
all 14067
imp 14068 89
imp 1882 14069
imp 14065 14070
+ 4465 1
= 14072 17
imp 14073 89
all 14074
imp 14075 89
= 14072 5
imp 14077 89
all 14078
imp 14079 89
imp 108 14080
imp 14076 14081
all 14082
spec 125 11957 1448
spec 14083 6 14084
spec 14071 11986 14085
= 11957 6
imp 11960 14069
spec 110 11957 1448
spec 14088 6 14089
subst 2619 6 9571 11975 2621
subst 11960 9571 6 14091 11958
mp 14087 14090 14092
mp 14060 14086 14093
= 7 11957
imp 14095 89
all 14096
imp 14097 89
= 308 168
imp 14099 89
all 14100
imp 14101 89
imp 186 1882
imp 14102 14103
spec 3161 193 3162
spec 14104 11986 14105
mp 173 14106 1448
= 193 11986
imp 11985 186
spec 110 193 1448
spec 14109 11986 14110
subst 11989 11986 376 11988 12003
subst 11985 376 11986 14112 12005
mp 14108 14111 14113
mp 14098 14107 14114
mp 14056 14094 14115
mp 14043 14052 14116
intro 14117
gen 14118
gen 14119
mp 463 14038 14120
intro 14121
= 3585 535
imp 14123 89
all 14124
imp 14125 89
* 112 64
= 14127 69
spec 14124 64 1448
* 127 10049
= 14130 1
* 448 5
* 3674 17
= 14133 5665
refl 14132
law 14135
subst 14134 448 17 1448 14136
= 1 14133
spec 4339 5 4346
subst 14138 14132 14127 14139 14136
subst 14131 14132 69 14137 14140
mp 14128 14129 14141
intro 14142
mp 14126 1448 14143
intro 14144
gen 14145
mp 451 1448 14146
intro 14147
dne 14148
intro 14149
gen 14150
gen 14151
gen 14152
mp 460 14122 14153
intro 14154
+ 11518 1
= 14156 69
imp 14157 89
all 14158
imp 14159 89
= 376 11518
imp 14161 89
all 14162
imp 14163 89
= 14156 5
imp 14165 89
all 14166
imp 14167 89
imp 14168 380
imp 14164 14169
spec 2607 11518 2608
spec 14170 59 14171
= 51 11518
= 51 1
imp 14174 380
spec 110 51 1448
spec 14175 11518 14176
= 1 11518
refl 11518
law 14179
subst 14178 11518 51 11533 14180
mp 14173 14177 14181
mp 14164 14172 14182
= 14156 148
imp 14184 89
all 14185
imp 14186 89
imp 380 14187
imp 675 14188
= 8943 3674
imp 14190 89
all 14191
imp 14192 89
imp 108 14193
imp 546 14194
all 14195
spec 8958 5 8959
spec 14196 51 14197
spec 14189 1 14198
mp 439 14199 1448
mp 380 14200 1448
mp 14160 14183 14201
intro 14202
intro 14203
gen 14204
gen 14205
mp 447 14155 14206
intro 14207
imp 97 434
spec 175 0 1448
spec 14209 1 14210
mp 97 14211 11001
gen 14212
mp 435 14208 14213
intro 14214
= 51 255
imp 14216 89
all 14217
imp 14218 89
imp 14219 89
imp 253 14220
imp 14221 89
= 51 275
imp 14223 89
all 14224
imp 14225 89
imp 14226 89
imp 273 14227
imp 14228 89
s 4322
+ 14230 1
= 14231 289
imp 14232 89
all 14233
imp 14234 89
+ 294 4322
= 51 14236
imp 14237 89
all 14238
imp 14239 89
imp 14240 89
imp 14235 14241
imp 14242 89
imp 14229 14243
imp 399 14244
all 14245
all 14246
imp 14222 89
imp 14247 14248
imp 14249 89
imp 14250 89
imp 14222 14251
imp 14252 89
imp 14253 89
all 14254
imp 14255 89
spec 427 51 1448
s 11518
= 228 14258
imp 14259 89
all 14260
imp 14261 89
* 1 14258
+ 14263 51
= 51 14264
imp 14265 89
all 14266
imp 14267 89
imp 14268 89
imp 14262 14269
imp 14270 89
* 168 51
s 14272
= 7 14273
imp 14274 89
all 14275
imp 14276 89
* 1 14273
+ 14278 5
= 51 14279
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 14277 14284
imp 14285 89
s 10025
+ 14287 1
* 287 51
s 14289
= 14288 14290
imp 14291 89
all 14292
imp 14293 89
* 1 14290
+ 14295 10025
= 51 14296
imp 14297 89
all 14298
imp 14299 89
imp 14300 89
imp 14294 14301
imp 14302 89
imp 14286 14303
imp 399 14304
all 14305
all 14306
imp 14271 89
imp 14307 14308
imp 14309 89
imp 14310 89
imp 14271 14311
imp 14312 89
spec 14254 51 1448
+ 227 0
= 14315 14258
spec 14260 0 1448
= 14315 1
+ 51 51
= 1 14258
= 14258 1
= 1 14319
= 14319 1
+ 51 0
s 14324
= 14325 193
add0 51
law 14327
refl 14325
law 14329
subst 14326 14324 51 14328 14330
addS 51 0
law 14332
subst 14323 14325 227 14331 14333
refl 14319
law 14335
subst 14322 14319 227 14334 14336
= 14258 193
refl 14258
law 14339
subst 14338 11518 51 11533 14340
subst 14321 227 14319 14337 14341
subst 14320 14258 14319 14342 14340
+ 14319 0
add0 14319
law 14345
= 14315 11991
refl 14315
law 14348
subst 14347 227 14319 14337 14349
subst 14318 14344 14319 14346 14350
subst 14318 14319 14258 14343 14351
mp 14316 14317 14352
intro 14353
mp 14262 1448 14354
* 0 14258
+ 14356 51
= 51 14357
spec 14266 0 1448
= 1 14357
= 14357 1
+ 0 51
spec 3 51 1448
= 14357 11986
= 14356 1
* 0 14319
spec 49 14319 1448
= 14356 48
refl 14356
law 14369
subst 14368 14258 14319 14342 14370
subst 14365 14366 0 14367 14371
refl 14357
law 14373
subst 14364 14356 0 14372 14374
subst 14361 14362 51 14363 14375
subst 14360 14357 51 14376 14374
mp 14358 14359 14377
intro 14378
mp 14268 14355 14379
intro 14380
mp 14271 1448 14381
mp 14307 1448 7396
mp 14271 14383 14381
intro 14384
mp 14310 14382 14385
intro 14386
mp 14313 14314 14387
intro 14388
mp 14256 14257 14389
intro 14390
gen 14391
mp 430 14215 14392
intro 14393
+ 148 1
= 14395 17
imp 14396 89
all 14397
imp 14398 89
= 113 148
imp 14400 89
all 14401
imp 14402 89
= 128 146
imp 14404 89
all 14405
imp 14406 89
= 147 5
imp 14408 89
all 14409
imp 14410 89
imp 14411 811
imp 14407 14412
spec 7151 70 7152
spec 14413 5 14414
= 128 3674
imp 14416 89
all 14417
imp 14418 89
imp 380 14419
spec 386 17 1448
spec 14420 1 14421
imp 3408 380
imp 97 14423
spec 210 0 1448
spec 14424 1 14425
mp 97 14426 11001
refl 0
law 14428
subst 191 0 1 1448 14429
mp 191 1448 14430
intro 14431
mp 3408 14427 14432
mp 380 14422 14433
mp 14403 14415 14434
= 148 1
imp 14436 14411
spec 110 70 1448
spec 14437 5 14438
mp 388 14439 1448
mp 14399 14435 14440
intro 14441
* 17 0
mul0 17
law 14444
= 148 448
refl 70
law 14447
subst 14446 1 0 1448 14448
subst 14436 14443 0 14445 14449
= 1 148
subst 14451 70 5 1448 14448
subst 4777 70 0 14450 14452
mp 1479 1448 14453
intro 14454
mp 192 14442 14455
mp 117 1448 14456
intro 14457
gen 14458
mp 390 1448 14459
intro 14460
dne 14461
intro 14462
intro 14463
gen 14464
gen 14465
mp 395 14394 14466
intro 14467
+ 9410 1
= 14469 69
imp 14470 89
all 14471
imp 14472 89
= 25 9410
imp 14474 89
all 14475
imp 14476 89
= 113 10229
imp 14478 89
all 14479
imp 14480 89
+ 10229 1
= 14482 5
imp 14483 89
all 14484
imp 14485 89
imp 14486 121
imp 14481 14487
spec 8882 9407 8883
spec 14488 59 14489
= 5 9407
imp 4777 121
spec 110 5 1448
spec 14492 9407 14493
= 1 9410
refl 9407
law 14496
subst 14495 9407 5 4129 14497
mp 14491 14494 14498
mp 14477 14490 14499
= 14482 148
imp 14501 89
all 14502
imp 14503 89
imp 380 14504
imp 11041 14505
= 147 3674
imp 14507 89
all 14508
imp 14509 89
imp 108 14510
imp 8924 14511
all 14512
* 341 17
+ 14514 1
= 14515 148
imp 14516 89
all 14517
imp 14518 89
imp 108 14519
imp 2960 14520
all 14521
all 14522
spec 157 5 1448
spec 14523 5 14524
spec 14513 51 14525
spec 14506 1 14526
mp 7338 14527 7340
mp 380 14528 1448
mp 14473 14500 14529
intro 14530
gen 14531
gen 14532
mp 387 14468 14533
intro 14534
mp 363 1448 1448
intro 14536
intro 14537
mp 365 3241 14538
intro 14539
dne 14540
mp 232 14541 1448
mp 236 14542 1448
intro 14543
intro 14544
intro 14545
gen 14546
gen 14547
gen 14548
mp 375 14535 14549
intro 14550
mp 186 1448 8727
intro 14552
dne 14553
intro 14554
gen 14555
gen 14556
mp 226 14551 14557
intro 14558
imp 3418 89
spec 209 5 11224
imp 475 467
spec 206 5 1448
spec 14562 1 14563
mp 200 14564 1448
mp 204 14561 14565
spec 14492 1 14493
subst 3418 1 5 1448 3420
mp 104 14567 14568
mp 108 1448 14569
intro 14570
mp 14560 14566 14571
intro 14572
gen 14573
gen 14574
mp 222 14559 14575
intro 14576
spec 3161 1 3162
spec 1884 5 14578
spec 6312 1 6313
mp 108 14580 1448
mp 187 14581 1448
mp 186 14579 14582
mp 204 14583 1448
mp 3151 3152 14584
intro 14585
dne 14586
intro 14587
intro 14588
gen 14589
gen 14590
mp 215 14577 14591
intro 14592
mp 192 13502 1448
= 739 112
imp 14595 89
all 14596
imp 14597 89
spec 14596 1 1448
+ 309 5
= 14600 1
= 1 133
refl 135
law 14603
subst 14602 135 17 1448 14604
subst 3166 17 135 14605 3178
= 14600 128
+ 51 4424
+ 112 193
+ 127 6
= 1 14610
= 14610 1
+ 127 9571
= 14613 1
+ 51 4477
= 14615 376
spec 9801 1 9802
refl 4456
law 14618
subst 14616 113 4424 14617 14619
+ 127 376
+ 51 128
= 14621 14622
spec 9813 51 9814
spec 14623 1 14624
subst 14614 4456 14608 14620 14625
= 14610 128
refl 14609
law 14628
subst 14627 193 376 12005 14629
subst 14612 4455 14608 14626 14630
subst 14611 14609 14608 14631 14629
+ 4397 1
+ 4453 5
= 14634 1
+ 4453 1
= 14636 14622
spec 11393 112 11394
spec 14637 1 14638
subst 14635 4456 14608 14620 14639
= 14600 13
refl 308
law 14642
subst 14641 307 4397 10403 14643
subst 14601 14633 14608 14640 14644
subst 14601 14608 14609 14632 14645
subst 14607 193 5 12741 14646
subst 14601 135 17 14606 14647
mp 1875 14599 14648
intro 14649
mp 14598 1448 14650
intro 14651
gen 14652
mp 196 14594 14653
intro 14654
dne 14655
mp 1878 1448 14656
intro 14657
= 112 113
subst 14659 0 1 3421 4168
subst 5542 25 5 1448 14660
mp 37 1448 14661
intro 14662
dne 14663
mp 1878 1448 14664
intro 14665
mp 192 14658 14666
intro 14667
dne 14668
mp 1878 1448 14669
intro 14670
gen 14671
mp 107 1448 14672
intro 14673
dne 14674
intro 14675
intro 14676
gen 14677
gen 14678
mp 211 14593 14679
intro 14680
= 8 168
imp 14682 89
all 14683
imp 14684 89
imp 223 14685
all 14686
imp 206 14687
all 14688
imp 97 89
imp 14690 13835
all 14691
ind 206
mp 97 1448 11001
intro 14694
dne 14695
intro 14696
gen 14697
mp 14692 14693 14698
= 25 307
imp 14700 89
all 14701
imp 14702 89
spec 175 1 1448
spec 174 17 14704
imp 1868 550
spec 14706 1 1448
mp 121 2952 1448
subst 2929 193 5 12741 14708
mp 1878 1448 14709
intro 14710
mp 475 14707 14711
mp 467 14705 14712
subst 13888 193 5 12741 14713
mp 14703 1448 14714
intro 14715
gen 14716
mp 196 14594 14717
intro 14718
dne 14719
mp 14685 1448 14720
intro 14721
spec 97 6 1448
subst 13818 0 1 3421 14723
mp 14685 1448 14724
intro 14725
mp 192 14722 14726
intro 14727
dne 14728
intro 14729
gen 14730
intro 14731
gen 14732
mp 14689 14699 14733
mp 207 14681 14734
intro 14735
= 193 0
imp 14737 89
= 6 193
imp 14739 89
all 14740
imp 14741 89
imp 14738 14742
imp 198 14743
all 14744
= 0 0
imp 14746 89
= 0 193
imp 14748 89
all 14749
imp 14750 89
imp 14747 14751
ind 198
mp 14746 1448 14429
intro 14754
dne 14755
intro 14756
mp 14752 14753 14757
= 193 193
spec 14740 1 1448
refl 193
law 14761
mp 14759 14760 14762
intro 14763
intro 14764
intro 14765
gen 14766
mp 14745 14758 14767
mp 199 14736 14768
intro 14769
mp 186 14579 1448
spec 110 1 1448
spec 109 5 14772
subst 3539 5 1 1448 3547
mp 3418 14773 14774
mp 204 14771 14775
mp 3151 3152 14776
intro 14777
intro 14778
gen 14779
gen 14780
mp 190 14770 14781
intro 14782
nz 1
law 14784
+ 5 193
= 14786 11961
+ 1 6
= 14788 11991
= 6 0
imp 14789 14790
+ 1 168
= 14792 13
= 168 5
imp 14793 14794
all 14795
spec 46 193 1448
spec 14796 0 14797
spec 14791 5 14798
+ 17 6
= 14800 1
= 1 4161
refl 11961
law 14803
subst 14802 11961 5 11965 14804
subst 11941 5 11961 14805 1448
+ 17 9571
= 14807 1
+ 17 376
= 14809 11950
spec 9655 51 9656
spec 14810 1 14811
subst 14808 10859 11938 11948 14812
= 14800 25
refl 14786
law 14815
subst 14814 193 376 12005 14816
subst 14801 10858 11938 14813 14817
subst 14801 11938 7 11980 14818
subst 14801 7 11961 14806 14819
mp 14787 14799 14820
mp 14737 14785 14821
mp 89 1448 14822
intro 14823
gen 14824
mp 179 1448 14825
intro 14826
dne 14827
intro 14828
gen 14829
mp 182 14783 14830
intro 14831
spec 14100 1 1448
+ 307 5
= 14834 193
= 1 135
refl 25
law 14837
subst 14836 25 5 1448 14838
subst 3539 5 25 14839 3547
= 14834 1
+ 51 42
s 25
s 135
= 1 14844
= 14844 1
+ 42 51
+ 5 112
+ 14848 51
= 14849 1
+ 1 4395
spec 10860 17 10862
+ 1 4423
+ 5 4428
= 14854 8
refl 14853
law 14856
subst 14855 4423 4395 4427 14857
+ 14848 1
= 14859 9653
spec 22 17 9356
spec 14860 51 14861
subst 14850 14853 14851 14858 14862
subst 14850 14851 14842 14852 14863
s 42
= 1 14849
+ 42 0
s 14867
+ 14848 0
s 14869
= 14870 193
add0 42
law 14872
refl 14868
law 14874
subst 14871 14867 42 14873 14875
addS 42 0
law 14877
subst 14850 14868 14865 14876 14878
refl 14847
law 14880
subst 14866 14847 14865 14879 14881
= 14844 193
spec 4425 1 4426
refl 14843
law 14885
subst 14883 25 42 14884 14886
subst 14846 14865 14847 14882 14887
subst 14846 14847 14842 14864 14888
subst 14845 14843 14842 14889 14886
+ 4397 5
= 14891 1
+ 51 135
= 14893 376
refl 11950
law 14895
subst 14894 25 42 14884 14896
= 14633 4456
spec 11393 17 11394
spec 14898 1 14899
subst 14892 11950 14842 14897 14900
= 14834 13
refl 169
law 14903
subst 14902 168 4395 4443 14904
subst 14841 11949 14842 14901 14905
subst 14841 14842 14843 14890 14906
subst 14835 25 5 14840 14907
mp 170 14833 14908
intro 14909
mp 14102 1448 14910
intro 14911
gen 14912
mp 107 1448 14913
intro 14914
dne 14915
intro 14916
gen 14917
gen 14918
mp 176 14832 14919
intro 14920
spec 130 1 1448
+ 113 5
= 14923 18
= 4478 113
= 4477 112
imp 14925 14926
= 6862 8
= 6861 5
imp 14928 14929
all 14930
spec 40 113 1448
spec 14931 17 14932
spec 14927 5 14933
+ 4477 17
= 14935 1
+ 1 14848
+ 133 5
= 1 14938
= 14938 1
+ 4390 5
= 14941 1
+ 5 4424
spec 32 112 9671
+ 17 4477
= 14945 25
refl 9653
law 14947
subst 14946 113 4424 14617 14948
+ 4390 1
+ 17 128
= 14950 14951
spec 9313 112 9314
spec 14952 1 14953
subst 14942 9653 14943 14949 14954
subst 14942 14943 14937 14944 14955
= 14938 13
spec 9801 5 9802
refl 159
law 14959
subst 14957 135 14848 14958 14960
subst 14940 14859 14937 14956 14961
subst 14939 159 14937 14962 14960
+ 4424 5
+ 5 127
+ 14965 17
= 14966 1
+ 1 135
+ 5 133
= 14969 8
refl 14968
law 14971
subst 14970 135 14848 14958 14972
+ 14965 1
= 14974 4459
spec 22 112 9356
spec 14975 5 14976
subst 14967 14968 14937 14973 14977
= 14935 42
refl 14923
law 14980
subst 14979 113 4424 14617 14981
subst 14936 14964 14937 14978 14982
subst 14936 14937 159 14963 14983
subst 14936 159 18 1448 14984
mp 14924 14934 14985
mp 114 14922 14986
intro 14987
mp 132 1448 14988
intro 14989
gen 14990
mp 162 1448 14991
intro 14992
dne 14993
intro 14994
gen 14995
gen 14996
gen 14997
mp 167 14921 14998
intro 14999
+ 1163 1
= 15001 146
imp 15002 89
all 15003
imp 15004 89
+ 4240 1
= 15006 1163
imp 15007 89
all 15008
imp 15009 89
+ 10025 3585
+ 1163 15011
= 15012 146
spec 15008 15011 1448
+ 5834 64
+ 4240 15015
= 15016 1113
= 1 9200
refl 657
law 15019
subst 15018 657 127 1448 15020
subst 8176 127 657 15021 8178
* 9200 5
+ 5834 15023
+ 4240 15024
* 9200 1
= 15025 15026
= 1 4477
refl 113
law 15029
subst 15028 113 17 1448 15030
subst 3166 17 113 15031 3178
= 15025 1
+ 10025 952
+ 3525 15034
+ 64 15035
* 657 113
* 9200 4477
= 1 15038
= 15038 1
+ 5 341
* 15041 4424
+ 17 263
* 15043 14965
= 15044 1
+ 64 10025
+ 3525 952
+ 15046 15047
+ 10049 5834
+ 992 5742
+ 15049 15050
= 15051 1
+ 10025 15047
+ 64 15053
+ 5834 15050
+ 10049 15055
= 15056 10066
+ 5834 9283
+ 992 11378
= 15058 15059
spec 12412 3525 12413
spec 15060 952 15061
refl 15054
law 15063
subst 15057 15053 15035 15062 15064
+ 15049 1
+ 10049 11378
= 15066 15067
spec 10176 10025 10177
spec 15068 15047 15069
subst 15052 15054 15036 15065 15070
* 5 4424
* 341 4424
+ 15072 15073
* 17 14965
* 263 14965
+ 15075 15076
= 15077 1
+ 15046 15073
+ 15049 15076
= 15080 15066
= 15076 1
+ 3590 1163
+ 9878 4240
= 15084 1
+ 3525 1163
+ 992 4240
= 15087 9283
spec 9885 112 9886
refl 15086
law 15090
subst 15088 1163 952 15089 15091
+ 1 4240
= 15084 15093
refl 15083
law 15095
subst 15094 3590 3525 9887 15096
subst 15085 15086 15047 15092 15097
* 263 8
+ 9878 9884
= 15099 15100
* 700 8
* 700 5
+ 15103 12556
= 15102 15104
all 15105
spec 74 341 1448
spec 15106 1 15107
spec 15101 112 15108
subst 15082 15083 15047 15098 15109
refl 15079
law 15111
subst 15081 15073 15047 15110 15112
+ 1 15076
= 15077 15114
= 15075 1
+ 59 10025
+ 69 5834
= 15118 12249
refl 15117
law 15120
subst 15119 59 64 11438 15121
spec 9424 1 9425
spec 72 112 15123
subst 15116 15117 15046 15122 15124
refl 15074
law 15126
subst 15115 15072 15046 15125 15127
subst 15078 15079 15048 15113 15128
* 15043 1
+ 70 9884
= 15130 15131
* 135 1
+ 448 59
= 15133 15134
all 15135
spec 80 5 1448
spec 15136 341 15137
spec 15132 4424 15138
subst 15045 15074 15048 15129 15139
subst 15045 15048 15036 15071 15140
* 15041 113
* 15043 4477
= 15143 15130
refl 15142
law 15145
subst 15144 113 4424 14617 15146
* 1 4477
= 15038 15148
spec 9516 5 9517
refl 15037
law 15151
subst 15149 657 15041 15150 15152
subst 15040 15142 15042 15147 15153
subst 15040 15042 15036 15141 15154
subst 15039 15037 15036 15155 15152
+ 3525 10025
+ 64 15157
+ 952 15158
+ 992 5834
+ 10049 15160
+ 5742 15161
= 15162 1
+ 952 15157
+ 64 15164
+ 5742 15160
+ 10049 15166
= 15167 10066
= 15166 1
+ 952 10025
+ 3525 15170
+ 5742 5834
+ 992 15172
= 15173 9283
+ 5742 1
+ 1 5742
= 15175 15176
spec 15 952 1448
spec 15177 10025 15178
refl 15171
law 15180
subst 15174 15170 15034 15179 15181
+ 5742 9283
+ 992 15175
= 15183 15184
+ 5769 8
+ 5769 1
+ 5 15187
= 15186 15188
all 15189
spec 34 952 1448
spec 15190 3525 15191
spec 15185 10025 15192
subst 15169 15171 15035 15182 15193
refl 15165
law 15195
subst 15168 15164 15035 15194 15196
+ 5742 10066
+ 10049 15175
= 15198 15199
spec 15190 64 15191
spec 15200 15157 15201
subst 15163 15165 15036 15197 15202
* 657 1
+ 10025 15204
+ 952 15205
+ 5742 15024
= 15207 15175
= 15024 1
+ 64 3525
+ 10025 15210
+ 10049 992
+ 5834 15212
= 15213 1
+ 10025 3525
+ 64 15215
+ 5834 992
+ 10049 15217
= 15218 10066
spec 12250 3525 12251
refl 15216
law 15221
subst 15219 15215 15157 15220 15222
+ 5834 10066
= 15224 15067
spec 12412 64 12413
spec 15225 3525 15226
subst 15214 15216 15158 15223 15227
= 15024 11378
= 15023 1
* 15041 1
* 15043 5
= 15232 1
+ 59 3590
+ 69 9878
= 15235 1
+ 64 3590
+ 10049 9878
= 15238 10066
refl 15237
law 15240
subst 15239 3590 3525 9887 15241
= 15235 9891
refl 15234
law 15244
subst 15243 59 64 11438 15245
subst 15236 15237 15210 15242 15246
spec 15132 1 15138
subst 15233 15234 15210 15247 15248
= 15023 64
refl 15204
law 15251
subst 15250 657 15041 15150 15252
subst 15230 15231 15210 15249 15253
refl 15205
law 15255
subst 15229 15204 15210 15254 15256
subst 15209 15211 15158 15228 15257
refl 15206
law 15259
subst 15208 15205 15158 15258 15260
+ 1 15024
= 15025 15262
+ 1163 15205
refl 15264
law 15265
subst 15263 1163 952 15089 15266
subst 15033 15206 15159 15261 15267
subst 15033 15159 15036 15203 15268
subst 15033 15036 15037 15156 15269
subst 15027 113 17 15032 15270
subst 15017 657 127 15022 15271
mp 15013 15014 15272
intro 15273
mp 15010 1448 15274
intro 15275
gen 15276
mp 116 1448 15277
intro 15278
dne 15279
mp 15005 1448 15280
intro 15281
gen 15282
mp 131 1448 15283
intro 15284
dne 15285
intro 15286
intro 15287
gen 15288
gen 15289
gen 15290
gen 15291
mp 158 15000 15292
intro 15293
+ 4387 1
= 15295 133
imp 15296 89
all 15297
imp 15298 89
+ 1166 1
= 15300 4387
imp 15301 89
all 15302
imp 15303 89
+ 4387 8
= 15305 133
spec 15302 8 1448
+ 1166 18
= 15308 4424
+ 9200 1
= 15308 15310
= 15308 1
+ 5 4450
+ 1 15313
+ 657 113
+ 9200 4477
= 1 15316
= 15316 1
+ 15041 4424
+ 15043 14965
= 15320 1
+ 1 4450
+ 5 15322
spec 32 4450 9671
+ 341 4424
+ 5 15325
+ 263 14965
+ 17 15327
= 15328 25
= 15327 1
+ 1 4387
+ 5 1166
= 15332 8
spec 9516 112 9517
refl 15331
law 15335
subst 15333 4387 4450 15334 15336
+ 700 8
+ 5 1606
= 15338 15339
all 15340
spec 34 341 1448
spec 15341 1 15342
spec 4415 112 15343
subst 15330 15331 15322 15337 15344
refl 15326
law 15346
subst 15329 15325 15322 15345 15347
+ 15043 1
+ 17 1341
= 15349 15350
spec 9313 341 9314
spec 15351 4424 15352
subst 15321 15326 15323 15348 15353
subst 15321 15323 15314 15324 15354
+ 15041 113
+ 15043 4477
= 15357 15349
refl 15356
law 15359
subst 15358 113 4424 14617 15360
+ 1 4477
= 15316 15362
refl 15315
law 15364
subst 15363 657 15041 15150 15365
subst 15318 15356 15319 15361 15366
subst 15318 15319 15314 15355 15367
subst 15317 15315 15314 15368 15365
+ 4450 13
+ 127 263
+ 15371 9365
= 15372 1
+ 1 15041
+ 112 15374
+ 5 15043
+ 127 15376
= 15377 1
+ 112 15041
+ 1 15379
+ 127 15043
+ 5 15381
= 15382 8
+ 127 25
= 15384 14951
spec 9813 5 9814
spec 15385 341 15386
refl 15380
law 15388
subst 15383 15379 15313 15387 15389
spec 4460 15041 9821
subst 15378 15380 15314 15390 15391
+ 341 13
+ 112 15393
+ 263 9365
+ 127 15395
= 15396 128
= 15395 1
+ 1 657
+ 5 9200
= 15400 8
refl 15399
law 15402
subst 15401 657 15041 15150 15403
spec 4415 5 15343
subst 15398 15399 15374 15404 15405
refl 15394
law 15407
subst 15397 15393 15374 15406 15408
+ 15371 1
+ 127 1341
= 15410 15411
+ 657 1
= 15413 9810
all 15414
spec 23 112 1448
spec 15415 341 15416
spec 15412 13 15417
subst 15373 15394 15375 15409 15418
subst 15373 15375 15314 15392 15419
+ 4450 8
+ 15371 18
= 15422 15410
refl 15421
law 15424
subst 15423 8 13 9613 15425
+ 1 18
= 15308 15427
refl 15305
law 15429
subst 15428 4387 4450 15334 15430
subst 15312 15421 15370 15426 15431
subst 15312 15370 15314 15420 15432
subst 15312 15314 15315 15369 15433
subst 15311 113 17 15032 15434
subst 15309 657 127 15022 15435
mp 15306 15307 15436
intro 15437
mp 15304 1448 15438
intro 15439
gen 15440
mp 116 1448 15441
intro 15442
dne 15443
mp 15299 1448 15444
intro 15445
gen 15446
mp 131 1448 15447
intro 15448
dne 15449
intro 15450
intro 15451
gen 15452
gen 15453
gen 15454
gen 15455
mp 145 15294 15456
intro 15457
= 4458 17
spec 2958 8 1448
+ 341 18
= 15461 1
= 15461 13
= 1 6861
subst 15464 4477 112 1448 6983
refl 112
law 15466
subst 11184 112 4477 15465 15467
+ 1 14965
+ 6861 5
= 1 15470
= 15470 1
+ 7155 5
= 15473 1
+ 5 8209
spec 32 127 9671
+ 17 657
= 15477 25
spec 4404 1 4405
refl 4459
law 15480
subst 15478 128 8209 15479 15481
+ 7155 1
+ 17 1285
= 15483 15484
spec 9313 127 9314
spec 15485 1 15486
subst 15474 4459 15475 15482 15487
subst 15474 15475 15469 15476 15488
= 15470 13
spec 4404 5 4405
refl 4478
law 15492
subst 15490 4477 14965 15491 15493
subst 15472 14974 15469 15489 15494
subst 15471 4478 15469 15495 15493
+ 127 13
+ 341 9365
= 15498 1
+ 5 6861
= 15500 8
refl 15362
law 15502
subst 15501 4477 14965 15491 15503
spec 4416 1 4417
spec 9812 5 15505
subst 15499 15362 15469 15504 15506
= 15461 1285
refl 4458
law 15509
subst 15508 8 13 9613 15510
subst 15462 15497 15469 15507 15511
subst 15462 15469 4478 15496 15512
subst 15463 4477 112 15468 15513
subst 15462 113 17 15032 15514
mp 15459 15460 15515
intro 15516
mp 2960 1448 15517
intro 15518
gen 15519
mp 116 1448 15520
intro 15521
dne 15522
mp 2956 1448 15523
intro 15524
gen 15525
mp 116 1448 15526
intro 15527
dne 15528
intro 15529
intro 15530
gen 15531
gen 15532
gen 15533
mp 126 15458 15534
intro 15535
= 11961 1
spec 106 0 1448
= 4161 1
subst 15539 5 1 1448 11965
mp 15537 15538 15540
intro 15541
intro 15542
gen 15543
gen 15544
mp 111 15536 15545
intro 15546
= 11986 193
spec 100 51 1448
= 1 6
subst 15550 193 376 12005 14762
subst 11990 376 193 15551 11988
mp 15548 15549 15552
intro 15553
gen 15554
mp 103 15547 15555
intro 15556
spec 95 1 1448
spec 3 1 1448
mp 3 15558 15559
intro 15560
gen 15561
mp 98 15557 15562
intro 15563
= 11991 1
spec 90 0 1448
mp 15565 15566 11995
intro 15567
gen 15568
mp 93 15564 15569
intro 15570
* 69 193
* 5 193
* 17 15573
= 15572 15574
imp 84 15575
all 15576
* 59 0
* 1 0
* 5 15579
= 15578 15580
ind 84
* 69 0
= 15583 1
* 5 0
= 14443 70
= 1 15585
mul0 1
law 15588
refl 15579
law 15590
subst 15587 15579 0 15589 15591
refl 15585
law 15593
subst 15586 0 15579 15592 15594
= 1 14443
mul0 5
law 15597
subst 15596 15585 0 15598 15594
subst 3407 15585 15580 15595 15599
mul0 59
law 15601
subst 15584 0 15580 15600 15602
mp 15581 15582 15603
* 535 6
= 15605 1
+ 82 69
* 535 5
+ 15608 535
= 15609 1
+ 83 69
+ 12663 535
= 15612 1
+ 59 5
* 17 15614
+ 69 17
* 112 15616
= 15617 448
* 17 6
= 1 15619
mulS 5 1
law 15621
refl 15573
law 15623
subst 15620 15573 15614 15622 15624
refl 15615
law 15626
subst 15618 15614 15573 15625 15627
= 1 15617
+ 69 1
* 112 15630
+ 12663 448
= 15631 15632
spec 10242 59 10243
spec 15633 5 15634
subst 15629 15615 15611 15635 15627
subst 15613 15615 15574 15628 15636
= 15609 11743
refl 15607
law 15639
subst 15638 82 83 1448 15640
subst 15610 15611 15574 15637 15641
mulS 69 1
law 15643
subst 15606 15607 15574 15642 15644
intro 15645
gen 15646
mp 15577 15604 15647
gen 15648
gen 15649
mp 87 15571 15650
intro 15651
+ 112 17
* 15653 5
= 15654 1
* 1 18
* 5 15653
= 15657 1
+ 5665 64
+ 10025 10049
= 15660 1
+ 70 64
+ 148 10049
= 15663 14395
spec 66 1 1448
spec 65 5 15665
refl 15662
law 15667
subst 15664 64 59 15666 15668
+ 1 10049
= 15660 15670
spec 65 17 15665
refl 15659
law 15673
subst 15671 5665 70 15672 15674
subst 15661 15662 77 15669 15675
* 5 113
+ 10025 59
= 15677 15678
spec 73 17 9460
spec 15679 5 15680
subst 15658 15659 77 15676 15681
* 15653 1
* 1 15653
= 15683 15684
spec 66 18 1448
spec 15685 1 15686
subst 15655 15656 77 15682 15687
gen 15688
gen 15689
gen 15690
mp 81 15652 15691
intro 15692
* 17 14786
* 17 193
+ 69 15695
= 15694 15696
imp 72 15697
all 15698
* 5 11991
+ 59 15585
= 15700 15701
ind 72
* 17 11961
= 15704 1
= 69 1
+ 59 0
+ 69 0
= 15708 15630
refl 15707
law 15710
subst 15709 0 15585 15599 15711
= 1 15708
add0 59
law 15714
subst 15713 15707 59 15715 15711
subst 15706 15707 15701 15712 15716
= 15704 70
refl 15700
law 15719
subst 15718 11991 1 11995 15720
subst 15705 59 15701 15717 15721
mp 15702 15703 15722
* 112 14800
= 15724 1
* 17 9
s 18
* 112 15727
= 15728 1
+ 68 17
* 112 18
+ 15731 112
= 15732 1
+ 71 17
+ 535 148
+ 15735 112
= 15736 1
+ 70 17
+ 69 15738
+ 148 112
+ 535 15740
+ 535 1
= 15741 15742
* 112 6
= 1 15744
mulS 17 1
law 15746
refl 15695
law 15748
subst 15745 15695 15738 15747 15749
refl 15739
law 15751
subst 15743 15738 15695 15750 15752
+ 15735 1
+ 535 14395
= 15754 15755
+ 4036 5
+ 15757 1
+ 4036 8
= 15758 15759
all 15760
spec 23 69 1448
spec 15761 70 15762
spec 15756 17 15763
subst 15737 15739 15696 15753 15764
= 15732 4424
refl 15730
law 15767
subst 15766 68 71 1448 15768
subst 15733 15734 15696 15765 15769
mulS 17 8
law 15771
subst 15729 15730 15696 15770 15772
= 15724 448
addS 5 1
law 15775
refl 15694
law 15777
subst 15774 14786 9 15776 15778
subst 15725 15726 15696 15773 15779
intro 15780
gen 15781
mp 15699 15723 15782
gen 15783
gen 15784
mp 75 15693 15785
intro 15786
= 15573 13523
imp 65 15788
all 15789
= 15579 48
ind 65
= 15585 1
* 0 5
= 1 15794
spec 49 1 1448
refl 48
law 15797
subst 15795 48 0 15796 15798
subst 15793 0 48 15799 15589
mp 15791 15792 15800
= 15619 1
= 15616 1
+ 64 5
* 6 17
= 1 15805
spec 62 1 1448
spec 61 5 15807
refl 13523
law 15809
subst 15806 13523 15804 15808 15810
= 15616 42
refl 15614
law 15813
subst 15812 59 64 1448 15814
subst 15803 15804 13523 15811 15815
subst 15802 15614 13523 15816 15622
intro 15817
gen 15818
mp 15790 15801 15819
gen 15820
mp 67 15787 15821
intro 15822
* 6 193
+ 15573 193
= 15824 15825
imp 61 15826
all 15827
+ 15579 0
= 13647 15829
ind 61
= 13651 1
+ 15585 0
= 1 15833
add0 15579
law 15835
refl 15829
law 15837
subst 15834 15829 15579 15836 15838
subst 3407 15579 15829 15839 15592
subst 15832 0 15829 15840 13655
mp 15830 15831 15841
* 168 6
= 15843 1
+ 12214 168
= 15845 1
+ 60 6
+ 69 5
+ 15848 168
= 15849 1
+ 60 5
s 15851
+ 15848 17
s 15853
= 15854 1
+ 15614 1
s 15856
+ 15616 5
s 15858
= 15859 1
+ 15614 193
+ 15616 6
= 15862 14788
refl 15861
law 15864
subst 15863 15614 15573 15625 15865
= 1 15862
addS 15614 1
law 15868
subst 15867 15861 15857 15869 15865
subst 15860 15861 15825 15866 15870
= 15854 193
+ 15848 1
+ 15630 5
= 15873 15874
+ 627 1
+ 15742 5
= 15876 15877
all 15878
spec 29 59 1448
spec 15879 1 15880
spec 15875 5 15881
refl 15852
law 15883
subst 15872 15851 15856 15882 15884
subst 15855 15857 15825 15871 15885
addS 60 5
law 15887
subst 15850 15852 15825 15886 15888
= 15845 14792
subst 15890 58 60 1448 13772
subst 15846 15847 15825 15889 15891
mulS 6 1
law 15893
subst 15844 13770 15825 15892 15894
intro 15895
gen 15896
mp 15828 15842 15897
gen 15898
mp 63 15823 15899
intro 15900
* 51 193
= 15902 193
imp 56 15903
all 15904
* 51 0
= 15906 0
ind 56
mul0 51
law 15909
mp 15907 15908 15910
* 51 6
= 15912 1
+ 55 51
+ 248 51
= 15915 1
+ 55 0
s 15917
+ 248 0
s 15919
= 15920 1
s 55
= 249 193
refl 15922
law 15924
subst 15923 55 1 1448 15925
= 15920 193
add0 55
law 15928
refl 15918
law 15930
subst 15927 15917 55 15929 15931
subst 15921 15922 193 15926 15932
addS 55 0
law 15934
subst 15916 15918 193 15933 15935
mulS 51 1
law 15937
subst 15913 15914 193 15936 15938
intro 15939
gen 15940
mp 15905 15911 15941
mp 57 15901 15942
intro 15943
= 9407 1
+ 15579 1
+ 15585 5
= 15947 1
= 15947 13
refl 15946
law 15950
subst 15949 15579 0 15589 15951
subst 15948 2 1 15559 15952
mulS 1 0
law 15954
subst 15945 15946 1 15953 15955
gen 15956
mp 54 15944 15957
intro 15958
* 0 193
= 15960 0
imp 49 15961
all 15962
* 0 0
= 15964 0
ind 49
mul0 0
law 15967
mp 15965 15966 15968
* 0 6
= 15970 1
+ 48 0
+ 15794 0
= 15973 1
add0 48
law 15975
subst 15974 48 0 1448 15976
mulS 0 1
law 15978
subst 15971 15972 0 15977 15979
intro 15980
gen 15981
mp 15963 15969 15982
mp 50 15959 15983
intro 15984
= 113 25
imp 15986 4944
= 128 8
= 127 5
imp 15988 15989
all 15990
spec 40 17 1448
spec 15991 5 15992
spec 15987 1 15993
= 135 1
= 14848 1
spec 14 5 11987
subst 15996 13 8 15997 1448
subst 15995 42 8 15998 14884
mp 36 15994 15999
intro 16000
gen 16001
gen 16002
gen 16003
mp 47 15985 16004
intro 16005
+ 17 193
= 16007 14786
imp 16008 37
imp 38 16009
all 16010
= 11961 11991
imp 16012 104
ind 38
subst 15539 11991 1 11995 1448
subst 4777 11961 1 16015 14805
intro 16016
mp 16013 16014 16017
= 14843 9
inj 25 8
law 16020
+ 112 6
= 16022 1
subst 16023 14786 9 15776 1448
= 1 16022
addS 17 1
law 16026
refl 16007
law 16028
subst 16025 16007 14843 16027 16029
subst 14846 16007 9 16024 16030
mp 16019 16021 16031
mp 36 1448 16032
intro 16033
intro 16034
gen 16035
mp 16011 16018 16036
gen 16037
gen 16038
mp 41 16006 16039
intro 16040
+ 112 18
= 16042 1
+ 15653 5
= 16044 1
+ 9365 1
+ 17 112
+ 16047 1
= 16048 10093
spec 9313 17 9314
spec 16049 1 16050
= 16044 13
spec 4425 5 4426
refl 19
law 16054
subst 16052 18 9365 16053 16055
subst 16045 16046 31 16051 16056
= 1 16044
+ 15653 1
= 16059 10092
spec 4480 5 4481
spec 16060 1 16061
subst 16058 19 20 16062 16055
subst 16043 19 31 16057 16063
gen 16064
gen 16065
gen 16066
mp 35 16041 16067
intro 16068
+ 17 13
+ 135 17
= 1 16071
spec 4480 1 4481
spec 9312 5 16073
refl 26
law 16075
subst 16072 26 16070 16074 16076
= 16042 113
refl 20
law 16079
subst 16078 8 13 9613 16080
subst 16043 16070 26 16077 16081
subst 16045 20 26 16082 16062
gen 16083
gen 16084
gen 16085
mp 30 16069 16086
intro 16087
+ 18 193
+ 17 14786
= 16089 16090
imp 21 16091
all 16092
+ 8 0
+ 5 11991
= 16094 16095
ind 21
+ 18 0
= 16098 1
= 18 25
= 1 11961
refl 11991
law 16102
subst 16101 11991 1 11995 16103
refl 8
law 16105
subst 16100 1 11991 16104 16106
add0 8
law 16108
subst 16099 8 16095 16107 16109
mp 16096 16097 16110
+ 15653 6
= 16112 1
s 19
s 16044
= 16115 1
s 20
s 16042
= 16118 1
+ 17 9
+ 112 15727
= 16121 113
= 1 14800
subst 16123 14786 9 15776 14816
refl 16120
law 16125
subst 16122 9 14786 16124 16126
= 1 16121
addS 17 8
law 16129
subst 16128 16120 16117 16130 16126
subst 16119 16120 16090 16127 16131
= 16115 193
refl 16114
law 16134
subst 16133 19 20 1448 16135
subst 16116 16117 16090 16132 16136
addS 18 1
law 16138
subst 16113 16114 16090 16137 16139
intro 16140
gen 16141
mp 16093 16111 16142
gen 16143
gen 16144
mp 24 16088 16145
intro 16146
= 14786 11933
imp 14 16148
all 16149
= 11991 2
ind 14
+ 0 5
= 1 16153
refl 2
law 16155
subst 16154 2 1 15559 16156
subst 15537 1 2 16157 11995
mp 16151 16152 16158
= 15727 1
s 13
= 1 11936
spec 11 1 1448
spec 10 5 16163
subst 16162 11933 16161 16164 12007
= 15727 193
refl 9
law 16167
subst 16166 8 13 1448 16168
subst 16160 16161 11933 16165 16169
subst 14801 9 11933 16170 15776
intro 16171
gen 16172
mp 16150 16159 16173
gen 16174
mp 16 16147 16175
intro 16176
+ 6 193
s 14786
= 16178 16179
imp 10 16180
all 16181
+ 193 0
= 16183 11992
ind 10
+ 6 0
= 16186 1
subst 14739 1 11991 16104 14762
add0 193
law 16189
subst 16187 193 11992 16188 16190
mp 16184 16185 16191
+ 168 6
= 16193 1
s 7
s 11939
= 16196 1
s 9
s 15727
= 16199 193
refl 16198
law 16201
subst 16200 9 14786 16124 16202
= 16196 193
refl 16195
law 16205
subst 16204 7 9 1448 16206
subst 16197 16198 16179 16203 16207
addS 6 1
law 16209
subst 16194 16195 16179 16208 16210
intro 16211
gen 16212
mp 16182 16192 16213
gen 16214
mp 12 16177 16215
intro 16216
+ 0 193
= 16218 193
imp 3 16219
all 16220
+ 0 0
= 16222 0
ind 3
add0 0
law 16225
mp 16223 16224 16226
+ 0 6
= 16228 1
s 2
s 16153
= 16231 193
refl 16230
law 16233
subst 16232 2 1 1448 16234
addS 0 1
law 16236
subst 16229 16230 193 16235 16237
intro 16238
gen 16239
mp 16221 16227 16240
mp 4 16217 16241"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 7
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 7
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 10
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 7 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 10 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (((∀ n2 : Nat, (((n1 + n2) = n0) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ n3) = n2) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (Nat.succ 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → ((∃ n2 : Nat, ((n1 + n2) = n0)) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (((Nat.succ n3) = n2) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, ((n1 + n5) = (n4 * n0)))))))))))) → (n2 = (Nat.succ 0)))))))) :=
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
