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
v n4
+ 11 3
= 12 1
imp 13 7
all 14
imp 15 7
= 3 0
imp 16 17
v n3
+ 19 3
= 20 1
imp 21 7
all 22
imp 23 7
imp 24 17
= 4 11
imp 26 7
all 27
imp 28 7
= 4 19
imp 30 7
all 31
imp 32 7
s 5
v n2
= 34 35
* 1 5
s 37
= 4 38
imp 39 7
all 40
imp 41 7
* 3 38
+ 43 1
= 35 44
imp 45 7
all 46
imp 47 7
imp 48 7
imp 42 49
imp 50 7
s 35
+ 52 3
v n6
= 53 54
imp 55 7
all 56
imp 57 7
+ 34 3
* 52 19
s 60
= 59 61
imp 62 7
all 63
imp 64 7
* 3 61
+ 66 5
= 11 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 65 72
imp 73 7
v n10
* 5 75
s 76
+ 77 3
s 52
* 79 19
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
s 19
+ 99 3
s 11
* 101 5
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 19
= 35 109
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
* 5 54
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
imp 33 154
imp 29 155
imp 156 7
imp 25 157
imp 158 7
imp 159 7
imp 18 160
imp 161 7
+ 5 3
= 163 35
imp 164 7
all 165
imp 166 7
imp 162 167
all 168
v n8
* 5 170
s 171
+ 172 3
= 173 81
imp 174 7
all 175
imp 176 7
+ 86 171
= 11 178
imp 179 7
all 180
imp 181 7
imp 182 7
imp 177 183
imp 184 7
imp 74 185
imp 58 186
all 187
all 188
imp 189 117
imp 190 7
imp 191 7
imp 51 192
imp 193 7
imp 194 7
all 195
imp 196 7
imp 197 7
all 198
imp 199 7
= 20 5
imp 201 7
all 202
imp 203 7
imp 200 204
all 205
imp 169 206
imp 206 169
imp 208 7
imp 207 209
imp 210 7
all 211
all 212
imp 10 213
all 214"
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
imp 1492 1484
imp 313 1498
imp 388 1499
all 1500
all 1501
all 1502
= 70 5
imp 1504 89
all 1505
imp 1506 89
imp 192 108
imp 1507 1508
all 1509
all 1510
imp 833 89
all 1512
imp 1513 89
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
imp 560 1507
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
imp 1492 191
imp 306 1732
all 1733
all 1734
all 1735
imp 396 1732
all 1737
all 1738
all 1739
imp 1461 1465
imp 1201 1741
imp 1722 1742
all 1743
all 1744
all 1745
all 1746
all 1747
imp 1117 117
imp 1461 1749
imp 1722 1750
all 1751
all 1752
all 1753
all 1754
all 1755
imp 452 121
all 1757
imp 505 191
imp 1447 1391
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 388 1767
imp 497 1768
imp 1769 89
imp 397 1770
imp 1771 89
imp 1772 89
imp 1759 1773
imp 1774 89
imp 1775 204
all 1776
imp 1758 1777
imp 1777 1758
hyp
imp 1656 191
imp 1447 1706
imp 1782 89
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 497 1789
imp 1652 1790
imp 1791 89
imp 1759 1792
imp 1793 89
imp 1794 89
imp 1781 1795
imp 1796 89
imp 1797 89
all 1798
= 1695 51
imp 1800 89
all 1801
imp 1802 89
imp 1803 191
= 231 400
imp 1805 89
all 1806
imp 1807 89
v n12
* 5 1809
s 1810
+ 1811 1
= 1812 272
imp 1813 89
all 1814
imp 1815 89
+ 277 1810
= 127 1817
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 1816 1822
imp 1823 89
imp 265 1824
imp 404 1825
all 1826
all 1827
imp 1828 441
imp 1829 89
imp 1830 89
imp 246 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
= 128 406
imp 1840 89
all 1841
imp 1842 89
imp 1843 89
imp 1465 1844
imp 1845 89
imp 1846 89
imp 1839 1847
imp 1848 89
imp 1849 89
imp 1447 1850
imp 1851 89
imp 1852 89
all 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 313 1858
imp 1808 1859
imp 1860 89
imp 1446 1861
imp 1862 89
imp 1863 89
imp 1804 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
spec 1496 112 1780
spec 1869 17 1870
= 128 17
imp 1872 89
all 1873
imp 1874 89
imp 532 1529
imp 1876 89
imp 1877 89
imp 246 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1803 398
imp 1656 398
= 6 112
= 7 314
imp 1890 89
all 1891
imp 1892 89
+ 314 1
= 1894 406
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
imp 1901 89
imp 1839 1902
imp 1903 89
imp 1904 89
imp 1889 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1652 1913
imp 1808 1914
imp 1915 89
imp 1888 1916
imp 1917 89
imp 1918 89
imp 1887 1919
imp 1920 89
= 25 127
imp 1922 89
all 1923
imp 1924 89
imp 1597 1361
all 1926
all 1927
= 335 1602
imp 1929 89
all 1930
imp 1931 89
+ 1607 112
= 17 1933
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
imp 1932 1938
imp 1939 89
imp 1940 89
imp 1928 1941
imp 1942 89
imp 1943 89
imp 246 1944
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
= 1380 5
imp 1953 89
all 1954
imp 1955 89
imp 1952 1956
imp 1925 1957
imp 1921 1958
imp 1808 1959
= 231 314
imp 1961 89
all 1962
imp 1963 89
= 1894 51
imp 1965 89
all 1966
imp 1967 89
imp 1968 507
imp 1803 507
v n13
* 5 1971
s 1972
+ 1973 1
= 1974 272
imp 1975 89
all 1976
imp 1977 89
+ 277 1972
= 127 1979
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
imp 1978 1984
imp 1985 89
imp 265 1986
imp 404 1987
all 1988
all 1989
imp 1990 441
imp 1991 89
imp 1992 89
imp 246 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
= 7 405
imp 2002 89
all 2003
imp 2004 89
+ 405 1
= 2006 514
imp 2007 89
all 2008
imp 2009 89
imp 2010 89
imp 2005 2011
imp 2012 89
imp 2013 89
imp 2001 2014
imp 2015 89
imp 2016 89
imp 1659 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 1808 2025
imp 1964 2026
imp 2027 89
imp 1970 2028
imp 2029 89
imp 2030 89
imp 1969 2031
imp 2032 89
= 1695 5
imp 2034 89
all 2035
imp 2036 89
imp 1690 2037
imp 117 2038
imp 2033 2039
imp 1964 2040
all 2041
= 231 405
imp 2043 89
all 2044
imp 2045 89
= 2006 51
imp 2047 89
all 2048
imp 2049 89
imp 2050 507
v n14
* 5 2052
s 2053
+ 2054 1
= 2055 272
imp 2056 89
all 2057
imp 2058 89
+ 277 2053
= 127 2060
imp 2061 89
all 2062
imp 2063 89
imp 2064 89
imp 2059 2065
imp 2066 89
imp 265 2067
imp 404 2068
all 2069
all 2070
imp 2071 441
imp 2072 89
imp 2073 89
imp 246 2074
imp 2075 89
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
= 7 513
imp 2083 89
all 2084
imp 2085 89
+ 513 1
= 2087 1346
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2086 2092
imp 2093 89
imp 2094 89
imp 2082 2095
imp 2096 89
imp 2097 89
imp 1659 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1964 2106
imp 2046 2107
imp 2108 89
imp 1969 2109
imp 2110 89
imp 2111 89
imp 2051 2112
imp 2113 89
= 1894 5
imp 2115 89
all 2116
imp 2117 89
imp 1839 2118
imp 117 2119
imp 2114 2120
imp 2046 2121
all 2122
all 2123
= 231 513
imp 2125 89
all 2126
imp 2127 89
= 2087 51
imp 2129 89
all 2130
imp 2131 89
imp 2132 507
v n15
* 5 2134
s 2135
+ 2136 1
= 2137 272
imp 2138 89
all 2139
imp 2140 89
+ 277 2135
= 127 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
imp 265 2149
imp 404 2150
all 2151
all 2152
imp 2153 441
imp 2154 89
imp 2155 89
imp 246 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
= 1695 1661
imp 2165 89
all 2166
imp 2167 89
imp 2168 89
imp 1694 2169
imp 2170 89
imp 2171 89
imp 2164 2172
imp 2173 89
imp 2174 89
imp 1659 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 497 2183
imp 2128 2184
imp 2185 89
imp 1658 2186
imp 2187 89
imp 2188 89
imp 2133 2189
imp 2190 89
imp 2001 1117
imp 117 2192
imp 2191 2193
imp 2128 2194
all 2195
all 2196
all 2197
spec 1730 127 1780
spec 2198 112 2199
spec 2124 1 2200
spec 2042 17 2201
spec 1960 5 2202
mp 1652 2203 1780
mp 1797 2204 1780
imp 1447 1905
imp 2206 89
imp 2207 89
all 2208
imp 2209 89
imp 2210 89
all 2211
imp 2212 89
imp 1652 2213
imp 1808 2214
imp 2215 89
imp 1781 2216
imp 2217 89
imp 2218 89
imp 1804 2219
imp 2220 89
imp 2221 564
spec 2222 1 1780
mp 1797 2223 1780
mp 456 2205 2224
mp 1886 2225 1780
mp 1875 1780 2226
intro 2227
gen 2228
mp 1799 1871 2229
intro 2230
dne 2231
intro 2232
gen 2233
intro 2234
mp 1779 1780 2235
imp 560 89
all 2237
imp 1375 89
all 2239
imp 2240 89
spec 1515 112 1780
spec 2241 5 2242
imp 1889 1706
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 497 2251
imp 1652 2252
imp 2253 89
imp 506 2254
imp 2255 89
imp 2256 89
imp 1888 2257
imp 2258 89
imp 1659 1905
imp 2260 89
imp 2261 89
all 2262
imp 2263 89
imp 2264 89
all 2265
imp 2266 89
imp 1652 2267
imp 1808 2268
imp 2269 89
imp 1657 2270
imp 2271 89
imp 2272 89
imp 1970 2273
imp 2274 89
= 113 127
imp 2276 89
all 2277
imp 2278 89
imp 1956 2279
imp 1952 2280
imp 2275 2281
= 112 0
imp 1968 2283
imp 1803 2283
= 6 266
imp 2286 2017
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
all 2292
imp 2293 89
imp 1808 2294
imp 1964 2295
imp 2296 89
imp 2285 2297
imp 2298 89
imp 2299 89
imp 2284 2300
imp 2301 89
imp 2037 1875
imp 1690 2303
imp 2302 2304
all 2305
imp 2118 117
imp 1839 2307
imp 2114 2308
all 2309
all 2310
imp 2001 1749
imp 2191 2312
all 2313
all 2314
all 2315
spec 1755 127 1780
spec 2316 112 2317
spec 2311 5 2318
spec 2306 17 2319
spec 2282 1 2320
mp 2259 2321 1780
mp 560 2322 1780
spec 1957 1 1780
mp 560 2324 1780
mp 1117 2323 2325
mp 956 1780 2326
intro 2327
gen 2328
mp 2238 2243 2329
intro 2330
dne 2331
intro 2332
gen 2333
intro 2334
mp 1778 2236 2335
intro 2336
gen 2337
gen 2338
intro 2339
gen 2340
intro 2341
imp 1201 89
= 335 5
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
imp 2348 456
spec 492 5 1780
spec 2349 17 2350
spec 181 1 1780
imp 1956 186
imp 1069 2353
= 335 17
imp 2355 89
all 2356
imp 2357 89
imp 108 2347
imp 2358 2359
all 2360
spec 125 193 1780
spec 2361 112 2362
spec 2354 1 2363
imp 1656 2283
imp 2286 1905
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 1652 2373
imp 1808 2374
imp 2375 89
imp 2365 2376
imp 2377 89
imp 2378 89
imp 2285 2379
imp 2380 89
= 335 127
imp 2382 89
all 2383
imp 2384 89
imp 512 1361
all 2386
all 2387
imp 2388 549
imp 2389 89
imp 2390 89
imp 246 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 1379
imp 2385 2400
imp 2381 2401
= 127 0
imp 1968 2403
imp 1803 2403
= 6 400
imp 2406 2017
imp 2407 89
imp 2408 89
all 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 1808 2414
imp 1964 2415
imp 2416 89
imp 2405 2417
imp 2418 89
imp 2419 89
imp 2404 2420
imp 2421 89
imp 1690 1694
imp 1069 2423
imp 2422 2424
all 2425
imp 1839 1893
imp 1201 2427
imp 2114 2428
all 2429
all 2430
imp 2001 1465
imp 1201 2432
imp 2191 2433
all 2434
all 2435
all 2436
spec 1747 127 1780
spec 2437 112 2438
spec 2431 17 2439
spec 2426 5 2440
spec 2402 1 2441
mp 1722 2442 1780
mp 1201 2443 1780
mp 1461 2444 1780
mp 1465 2364 2445
mp 1117 2446 1780
mp 180 2352 2447
intro 2448
mp 2343 2351 2449
intro 2450
intro 2451
intro 2452
gen 2453
gen 2454
gen 2455
gen 2456
gen 2457
mp 1756 2342 2458
intro 2459
imp 1656 89
imp 505 89
imp 2221 2213
imp 1652 2463
imp 1808 2464
imp 1968 191
= 128 514
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
imp 1465 2471
imp 2472 89
imp 2473 89
imp 2001 2474
imp 2475 89
imp 2476 89
imp 1447 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 313 2485
imp 1964 2486
imp 2487 89
imp 1446 2488
imp 2489 89
imp 2490 89
imp 2466 2491
imp 2492 89
imp 2493 2485
imp 313 2494
imp 1964 2495
all 2496
spec 1502 127 1780
spec 2497 112 2498
spec 2465 17 2499
mp 1652 2500 1780
imp 1956 89
imp 2502 1379
spec 221 112 1780
spec 2503 51 2504
mp 2462 2505 1780
mp 497 2501 2506
mp 1722 2507 1780
= 335 400
imp 2509 89
all 2510
imp 2511 89
= 335 6
imp 2513 89
all 2514
imp 2515 89
= 565 168
imp 2517 89
all 2518
imp 2519 89
= 565 5
imp 2521 89
all 2522
imp 2523 89
imp 186 2524
imp 2520 2525
+ 533 1
= 2527 17
imp 2528 89
all 2529
imp 2530 89
= 2527 5
imp 2532 89
all 2533
imp 2534 89
imp 108 2535
imp 2531 2536
all 2537
spec 125 168 1780
spec 2538 193 2539
spec 2526 266 2540
= 565 6
imp 2542 89
all 2543
imp 2544 89
imp 1117 2545
spec 175 17 1780
spec 2546 1 2547
imp 1597 1676
all 2549
all 2550
= 2527 1602
imp 2552 89
all 2553
imp 2554 89
+ 1607 266
= 17 2556
imp 2557 89
all 2558
imp 2559 89
imp 2560 89
imp 2555 2561
imp 2562 89
imp 2563 89
imp 2551 2564
imp 2565 89
imp 2566 89
imp 246 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
= 223 314
imp 2576 89
all 2577
imp 2578 89
= 223 405
imp 2580 89
all 2581
imp 2582 89
= 1380 112
imp 2584 89
all 2585
imp 2586 89
= 169 513
imp 2588 89
all 2589
imp 2590 89
imp 2591 1825
all 2592
all 2593
+ 750 1
s 314
* 2596 5
s 2597
= 2595 2598
imp 2599 89
all 2600
imp 2601 89
* 1 2598
+ 2603 400
= 17 2604
imp 2605 89
all 2606
imp 2607 89
imp 2608 89
imp 2602 2609
imp 2610 89
imp 2611 89
imp 2594 2612
imp 2613 89
imp 2614 89
imp 246 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 512 1825
all 2624
all 2625
imp 2626 549
imp 2627 89
imp 2628 89
imp 246 2629
imp 2630 89
imp 2631 89
all 2632
imp 2633 89
imp 2634 89
all 2635
imp 2636 89
imp 2637 1117
imp 2623 2638
imp 2587 2639
imp 2583 2640
= 223 513
imp 2642 89
all 2643
imp 2644 89
= 1695 127
imp 2646 89
all 2647
imp 2648 89
= 169 1345
imp 2650 89
all 2651
imp 2652 89
imp 2653 1987
all 2654
all 2655
s 405
* 2657 5
s 2658
= 565 2659
imp 2660 89
all 2661
imp 2662 89
* 1 2659
+ 2664 127
= 17 2665
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
imp 2663 2670
imp 2671 89
imp 2672 89
imp 2656 2673
imp 2674 89
imp 2675 89
imp 246 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
all 2682
imp 2683 89
imp 1597 1987
all 2685
all 2686
imp 2687 1941
imp 2688 89
imp 2689 89
imp 246 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 108
imp 2684 2699
imp 2649 2700
imp 2645 2701
all 2702
= 223 1345
imp 2704 89
all 2705
imp 2706 89
= 1894 112
imp 2708 89
all 2709
imp 2710 89
= 169 1660
imp 2712 89
all 2713
imp 2714 89
imp 2715 2068
all 2716
all 2717
s 513
* 2719 5
s 2720
= 565 2721
imp 2722 89
all 2723
imp 2724 89
* 1 2721
+ 2726 127
= 17 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 89
imp 2725 2732
imp 2733 89
imp 2734 89
imp 2718 2735
imp 2736 89
imp 2737 89
imp 246 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 512 2068
all 2747
all 2748
imp 2749 549
imp 2750 89
imp 2751 89
imp 246 2752
imp 2753 89
imp 2754 89
all 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 108
imp 2746 2761
imp 2711 2762
imp 2707 2763
all 2764
all 2765
= 223 1660
imp 2767 89
all 2768
imp 2769 89
imp 1597 2150
all 2771
all 2772
imp 2773 1616
imp 2774 89
imp 2775 89
imp 246 2776
imp 2777 89
imp 2778 89
all 2779
imp 2780 89
imp 2781 89
all 2782
imp 2783 89
imp 512 2150
all 2785
all 2786
imp 2787 549
imp 2788 89
imp 2789 89
imp 246 2790
imp 2791 89
imp 2792 89
all 2793
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 108
imp 2784 2799
imp 132 2800
imp 2770 2801
all 2802
all 2803
all 2804
spec 1647 400 1780
spec 2805 112 2806
spec 2766 5 2807
spec 2703 17 2808
spec 2641 1 2809
= 223 230
imp 2811 89
all 2812
imp 2813 89
imp 1253 227
imp 2814 2815
imp 108 227
imp 392 2817
all 2818
spec 125 51 1780
spec 2819 230 2820
spec 2816 400 2821
spec 102 51 1780
mp 2814 2822 2823
mp 1964 2824 1780
mp 2579 2810 2825
= 2527 6
imp 2827 89
all 2828
imp 2829 89
imp 2830 1956
spec 898 112 1780
spec 2831 5 2832
= 1 168
refl 6
law 2835
subst 2834 6 127 1780 2836
subst 2535 127 6 2837 1780
mp 2520 2833 2838
mp 1875 2826 2839
mp 2575 2840 1780
mp 1690 2841 1780
mp 121 2548 2842
mp 2516 2541 2843
mp 1694 2844 1780
intro 2845
mp 1699 1780 1780
intro 2847
intro 2848
mp 1701 1780 2849
intro 2850
dne 2851
mp 1699 2846 2852
intro 2853
mp 1694 1780 1780
intro 2855
intro 2856
mp 1701 1780 2857
intro 2858
dne 2859
mp 1694 2854 2860
intro 2861
mp 1702 1780 1780
intro 2863
intro 2864
mp 1704 1780 2865
intro 2866
dne 2867
mp 1702 2862 2868
intro 2869
mp 1690 1780 1780
intro 2871
intro 2872
mp 1704 1780 2873
intro 2874
dne 2875
mp 1690 2870 2876
intro 2877
mp 1705 1780 1780
intro 2879
intro 2880
mp 1707 1780 2881
intro 2882
dne 2883
mp 1705 2878 2884
intro 2885
mp 1659 1780 1780
intro 2887
intro 2888
mp 1707 1780 2889
intro 2890
dne 2891
mp 1659 2886 2892
intro 2893
mp 1708 2894 1780
mp 2512 1780 2895
intro 2896
gen 2897
mp 1710 1780 2898
intro 2899
dne 2900
mp 1069 1780 2901
intro 2902
gen 2903
mp 1713 2508 2904
intro 2905
dne 2906
intro 2907
imp 2037 89
imp 2909 1694
spec 221 127 1780
spec 2910 51 2911
mp 2461 2912 1780
mp 1652 2908 2913
mp 1465 1780 2914
intro 2915
= 169 17
imp 2917 89
all 2918
imp 2919 89
spec 181 5 1780
imp 1117 2347
imp 2385 2922
= 565 17
imp 2924 89
all 2925
imp 2926 89
imp 108 2524
imp 2927 2928
all 2929
spec 125 6 1780
spec 2930 17 2931
spec 2923 5 2932
mp 1201 2933 1780
= 1 112
imp 2221 191
imp 1656 2936
imp 2493 191
imp 306 2938
all 2939
spec 1735 127 1780
spec 2940 112 2941
spec 2937 17 2942
mp 505 2943 1780
mp 1722 2944 1780
refl 17
law 2946
subst 2935 17 0 2945 2947
spec 97 5 1780
subst 456 0 17 2948 2949
mp 117 2934 2950
mp 2920 2921 2951
intro 2952
dne 2953
mp 1465 1780 2954
intro 2955
mp 2462 2916 2956
intro 2957
dne 2958
mp 1465 1780 2959
intro 2960
imp 1803 2936
imp 1968 2938
all 2963
spec 1739 127 1780
spec 2964 112 2965
spec 2962 17 2966
mp 1656 2967 1780
mp 1722 2968 1780
subst 2935 17 0 2969 2947
subst 456 0 17 2970 2949
mp 117 2934 2971
mp 2920 2921 2972
intro 2973
dne 2974
mp 1465 1780 2975
intro 2976
mp 2461 2961 2977
intro 2978
dne 2979
intro 2980
intro 2981
intro 2982
gen 2983
gen 2984
gen 2985
gen 2986
gen 2987
mp 1748 2460 2988
intro 2989
mp 397 1780 1780
intro 2991
intro 2992
mp 1491 1780 2993
intro 2994
dne 2995
mp 396 2996 1780
intro 2997
intro 2998
gen 2999
gen 3000
gen 3001
mp 1740 2990 3002
intro 3003
mp 1489 1780 1780
intro 3005
intro 3006
mp 1491 1780 3007
intro 3008
dne 3009
mp 1446 1780 1780
intro 3011
intro 3012
mp 1488 3010 3013
intro 3014
dne 3015
mp 306 3016 1780
intro 3017
intro 3018
gen 3019
gen 3020
gen 3021
mp 1736 3004 3022
intro 3023
= 1380 17
imp 3025 89
all 3026
imp 3027 89
= 1695 112
imp 3029 89
all 3030
imp 3031 89
+ 315 1
= 3033 112
imp 3034 89
all 3035
imp 3036 89
* 17 405
= 1894 3038
imp 3039 89
all 3040
imp 3041 89
+ 3038 1
= 3043 5
imp 3044 89
all 3045
imp 3046 89
imp 3047 2118
imp 3042 3048
= 2006 17
imp 3050 89
all 3051
imp 3052 89
= 2006 5
imp 3054 89
all 3055
imp 3056 89
imp 108 3057
imp 3053 3058
all 3059
* 1 400
spec 125 266 1780
spec 3060 3061 3062
spec 3049 17 3063
mp 1699 3064 1780
imp 754 1676
all 3066
all 3067
* 112 513
s 3069
+ 3070 1
= 3071 760
imp 3072 89
all 3073
imp 3074 89
+ 765 3069
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
imp 3083 89
imp 3068 3084
imp 3085 89
imp 3086 89
imp 246 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
= 169 127
imp 3096 89
all 3097
imp 3098 89
= 335 266
imp 3100 89
all 3101
imp 3102 89
= 169 2596
imp 3104 89
all 3105
imp 3106 89
imp 3107 1825
all 3108
all 3109
* 127 1345
s 3111
+ 3112 1
s 533
* 3114 5
s 3115
= 3113 3116
imp 3117 89
all 3118
imp 3119 89
* 1 3116
+ 3121 3111
= 17 3122
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
imp 3120 3127
imp 3128 89
imp 3129 89
imp 3110 3130
imp 3131 89
imp 3132 89
imp 246 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
= 335 2598
imp 3142 89
all 3143
imp 3144 89
+ 2603 112
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 2594 3154
imp 3155 89
imp 3156 89
imp 246 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
imp 3165 3047
imp 3141 3166
imp 3103 3167
imp 2583 3168
= 565 400
imp 3170 89
all 3171
imp 3172 89
= 169 2657
imp 3174 89
all 3175
imp 3176 89
imp 3177 1987
all 3178
all 3179
s 750
* 3181 5
s 3182
= 565 3183
imp 3184 89
all 3185
imp 3186 89
* 1 3183
+ 3188 127
= 17 3189
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
imp 3187 3194
imp 3195 89
imp 3196 89
imp 3180 3197
imp 3198 89
imp 3199 89
imp 246 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
= 335 2659
imp 3209 89
all 3210
imp 3211 89
+ 2664 112
= 17 3213
imp 3214 89
all 3215
imp 3216 89
imp 3217 89
imp 3212 3218
imp 3219 89
imp 3220 89
imp 2656 3221
imp 3222 89
imp 3223 89
imp 246 3224
imp 3225 89
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
imp 3232 108
imp 3208 3233
imp 3173 3234
imp 2645 3235
all 3236
= 2527 112
imp 3238 89
all 3239
imp 3240 89
= 169 2719
imp 3242 89
all 3243
imp 3244 89
imp 3245 2068
all 3246
all 3247
s 2596
* 3249 5
s 3250
= 565 3251
imp 3252 89
all 3253
imp 3254 89
* 1 3251
+ 3256 127
= 17 3257
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
imp 3255 3262
imp 3263 89
imp 3264 89
imp 3248 3265
imp 3266 89
imp 3267 89
imp 246 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 2761
imp 3241 3277
imp 2707 3278
all 3279
all 3280
spec 2805 6 2806
spec 3281 112 3282
spec 3237 3061 3283
spec 3169 17 3284
mp 2579 3285 2825
= 8 266
imp 3287 89
all 3288
imp 3289 89
subst 3290 127 6 2837 1780
mp 3099 3286 3291
* 112 1345
s 3293
+ 3294 1
= 3295 3116
imp 3296 89
all 3297
imp 3298 89
+ 3121 3293
= 17 3300
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
imp 3299 3305
imp 3306 89
imp 3307 89
imp 3110 3308
imp 3309 89
imp 3310 89
imp 246 3311
imp 3312 89
imp 3313 89
all 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 2637 3319
imp 754 1987
all 3321
all 3322
* 112 1660
s 3324
+ 3325 1
= 3326 760
imp 3327 89
all 3328
imp 3329 89
+ 765 3324
= 17 3331
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
imp 3330 3336
imp 3337 89
imp 3338 89
imp 3323 3339
imp 3340 89
imp 3341 89
imp 246 3342
imp 3343 89
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 2001 3350
all 3351
spec 1248 400 1780
spec 3352 5 3353
spec 3320 1 3354
mp 1690 3355 1780
mp 3095 3292 3356
mp 2575 3357 1780
mp 3037 3065 3358
intro 3359
mp 1699 3360 2852
intro 3361
mp 1694 3362 2860
intro 3363
mp 1702 3364 2868
intro 3365
mp 1690 3366 2876
intro 3367
mp 1705 3368 2884
intro 3369
mp 1659 3370 2892
intro 3371
mp 1708 3372 1780
mp 3032 1780 3373
intro 3374
gen 3375
mp 1710 1780 3376
intro 3377
dne 3378
mp 3028 1780 3379
intro 3380
gen 3381
mp 1713 2508 3382
intro 3383
dne 3384
mp 1117 1780 3385
intro 3386
imp 227 1956
imp 1656 3388
= 1695 17
imp 3390 89
all 3391
imp 3392 89
imp 108 2037
imp 3393 3394
all 3395
spec 125 112 1780
spec 3396 51 3397
spec 3389 1 3398
mp 505 3399 1780
imp 2399 227
imp 1690 227
all 3402
spec 837 127 1780
spec 2816 127 2821
mp 2814 3405 2823
mp 1652 3406 1780
mp 1639 3404 3407
spec 3403 5 3408
spec 3401 1 3409
mp 1461 3410 1780
mp 227 3400 3411
mp 1117 1780 3412
intro 3413
mp 2462 3387 3414
intro 3415
dne 3416
intro 3417
intro 3418
intro 3419
intro 3420
gen 3421
gen 3422
gen 3423
gen 3424
gen 3425
mp 1731 3024 3426
intro 3427
= 884 5
imp 3429 89
all 3430
imp 3431 89
imp 192 121
imp 3432 3433
spec 1510 5 1780
spec 3434 1 3435
= 1380 127
imp 3437 89
all 3438
imp 3439 89
imp 2591 1361
all 3441
all 3442
= 2527 2598
imp 3444 89
all 3445
imp 3446 89
+ 2603 266
= 17 3448
imp 3449 89
all 3450
imp 3451 89
imp 3452 89
imp 3447 3453
imp 3454 89
imp 3455 89
imp 3443 3456
imp 3457 89
imp 3458 89
imp 246 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 89
all 3465
imp 3466 89
imp 1952 3432
imp 3467 3468
imp 3440 3469
= 1695 266
imp 3471 89
all 3472
imp 3473 89
imp 2653 1676
all 3475
all 3476
imp 3477 2673
imp 3478 89
imp 3479 89
imp 246 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 2591 1676
all 3489
all 3490
imp 3491 3154
imp 3492 89
imp 3493 89
imp 246 3494
imp 3495 89
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
all 3500
imp 3501 89
imp 3502 1507
imp 3488 3503
imp 3474 3504
all 3505
imp 2715 1825
all 3507
all 3508
imp 3509 2735
imp 3510 89
imp 3511 89
imp 246 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 2637 1507
imp 3520 3521
imp 2711 3522
all 3523
all 3524
imp 2687 1616
imp 3526 89
imp 3527 89
imp 246 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
imp 3533 89
all 3534
imp 3535 89
imp 512 1987
all 3537
all 3538
imp 3539 549
imp 3540 89
imp 3541 89
imp 246 3542
imp 3543 89
imp 3544 89
all 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 1507
imp 3536 3551
imp 132 3552
all 3553
all 3554
all 3555
spec 1634 127 1780
spec 3556 112 3557
spec 3525 17 3558
spec 3506 5 3559
spec 3470 1 3560
mp 132 3561 1780
mp 1627 3562 1780
mp 560 3563 1780
mp 1507 3436 3564
= 0 1
imp 3566 89
imp 227 3567
spec 189 0 1780
spec 3568 1 3569
imp 1952 227
mp 1639 3404 1780
spec 3403 17 3572
spec 3571 1 3573
mp 560 3574 1780
mp 227 3570 3575
= 1 5
refl 1
law 3578
subst 3577 1 0 1780 3579
mp 3566 3576 3580
intro 3581
mp 192 3565 3582
intro 3583
intro 3584
intro 3585
intro 3586
gen 3587
gen 3588
gen 3589
gen 3590
gen 3591
mp 1648 3428 3592
intro 3593
imp 1690 89
all 3595
imp 1839 89
all 3597
imp 3598 89
spec 1515 266 1780
spec 3599 1 3600
* 127 1
= 3602 112
imp 3603 89
all 3604
imp 3605 89
* 266 1
= 3607 5
imp 3608 89
all 3609
imp 3610 89
imp 3491 3456
imp 3612 89
imp 3613 89
imp 246 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
* 400 112
s 3623
+ 3624 1
= 3625 2598
imp 3626 89
all 3627
imp 3628 89
+ 2603 3623
= 17 3630
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
imp 3629 3635
imp 3636 89
imp 3637 89
imp 3491 3638
imp 3639 89
imp 3640 89
imp 246 3641
imp 3642 89
imp 3643 89
all 3644
imp 3645 89
imp 3646 89
all 3647
imp 3648 89
imp 2653 1825
all 3650
all 3651
* 314 127
s 3653
+ 3654 1
= 3655 2659
imp 3656 89
all 3657
imp 3658 89
+ 2664 3653
= 17 3660
imp 3661 89
all 3662
imp 3663 89
imp 3664 89
imp 3659 3665
imp 3666 89
imp 3667 89
imp 3652 3668
imp 3669 89
imp 3670 89
imp 246 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
all 3677
imp 3678 89
imp 3652 3221
imp 3680 89
imp 3681 89
imp 246 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
* 127 5
= 3691 1
imp 3690 3692
imp 3679 3693
imp 2715 1987
all 3695
all 3696
imp 3697 2735
imp 3698 89
imp 3699 89
imp 246 3700
imp 3701 89
imp 3702 89
all 3703
imp 3704 89
imp 3705 89
all 3706
imp 3707 89
= 335 2721
imp 3709 89
all 3710
imp 3711 89
+ 2726 112
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3712 3718
imp 3719 89
imp 3720 89
imp 3697 3721
imp 3722 89
imp 3723 89
imp 246 3724
imp 3725 89
imp 3726 89
all 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 104
imp 3708 3733
all 3734
imp 2749 1529
imp 3736 89
imp 3737 89
imp 246 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 2760 104
imp 3746 3747
all 3748
all 3749
spec 1545 400 1780
spec 3750 127 3751
spec 3735 884 3752
spec 3694 17 3753
imp 1069 1825
all 3755
all 3756
* 334 5
s 3758
= 3655 3759
imp 3760 89
all 3761
imp 3762 89
* 1 3759
+ 3764 3653
= 17 3765
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
imp 3763 3770
imp 3771 89
imp 3772 89
imp 3757 3773
imp 3774 89
imp 3775 89
imp 246 3776
imp 3777 89
imp 3778 89
all 3779
imp 3780 89
imp 3781 89
all 3782
imp 3783 89
+ 1660 314
= 169 3785
imp 3786 89
all 3787
imp 3788 89
imp 3789 1825
all 3790
all 3791
* 314 112
s 3793
+ 3794 1
+ 513 266
s 3796
* 3797 5
s 3798
= 3795 3799
imp 3800 89
all 3801
imp 3802 89
* 1 3799
+ 3804 3793
= 17 3805
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
imp 3803 3810
imp 3811 89
imp 3812 89
imp 3792 3813
imp 3814 89
imp 3815 89
imp 246 3816
imp 3817 89
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 2637 3824
+ 1809 400
= 169 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 1987
all 3831
all 3832
* 405 112
s 3834
+ 3835 1
+ 1345 127
s 3837
* 3838 5
s 3839
= 3836 3840
imp 3841 89
all 3842
imp 3843 89
* 1 3840
+ 3845 3834
= 17 3846
imp 3847 89
all 3848
imp 3849 89
imp 3850 89
imp 3844 3851
imp 3852 89
imp 3853 89
imp 3833 3854
imp 3855 89
imp 3856 89
imp 246 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 2001 3865
all 3866
= 2595 2659
imp 3868 89
all 3869
imp 3870 89
+ 2664 400
= 17 3872
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
imp 3871 3877
imp 3878 89
imp 3879 89
imp 3477 3880
imp 3881 89
imp 3882 89
imp 246 3883
imp 3884 89
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
all 3889
imp 3890 89
imp 3509 3721
imp 3892 89
imp 3893 89
imp 246 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
+ 1971 400
= 169 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 2068
all 3908
all 3909
+ 1660 127
s 3911
* 3912 5
s 3913
= 1557 3914
imp 3915 89
all 3916
imp 3917 89
* 1 3914
+ 3919 1555
= 17 3920
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 3918 3925
imp 3926 89
imp 3927 89
imp 3910 3928
imp 3929 89
imp 3930 89
imp 246 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 2082 3939
all 3940
all 3941
imp 3902 3942
imp 1551 2150
all 3944
all 3945
imp 3946 1575
imp 3947 89
imp 3948 89
imp 246 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 2164 3957
all 3958
all 3959
imp 2001 3960
all 3961
spec 1592 400 1780
spec 3962 266 3963
spec 3943 112 3964
mp 3891 3965 1780
spec 3867 5 3966
spec 3825 1 3967
mp 1690 3968 1780
subst 3784 1037 127 1780 3969
mp 3649 3754 3970
mp 3622 3971 1780
= 884 884
= 3602 3691
imp 3974 89
spec 3975 1 1780
refl 884
law 3977
mp 3973 3976 3978
intro 3979
subst 3611 884 17 3972 3980
mp 3606 1780 3981
intro 3982
gen 3983
mp 3596 3601 3984
intro 3985
dne 3986
mp 888 1780 3987
intro 3988
gen 3989
mp 131 1780 3990
intro 3991
dne 3992
intro 3993
intro 3994
intro 3995
gen 3996
gen 3997
gen 3998
gen 3999
gen 4000
mp 1635 3594 4001
intro 4002
imp 754 529
all 4004
all 4005
imp 4006 774
imp 4007 89
imp 4008 89
imp 246 4009
imp 4010 89
imp 4011 89
all 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
+ 405 750
= 169 4018
imp 4019 89
all 4020
imp 4021 89
imp 4022 529
all 4023
all 4024
+ 400 425
s 4026
* 4027 5
s 4028
= 1557 4029
imp 4030 89
all 4031
imp 4032 89
* 1 4029
+ 4034 1555
= 17 4035
imp 4036 89
all 4037
imp 4038 89
imp 4039 89
imp 4033 4040
imp 4041 89
imp 4042 89
imp 4025 4043
imp 4044 89
imp 4045 89
imp 246 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
imp 4051 89
all 4052
imp 4053 89
imp 4017 4054
all 4055
imp 1588 4056
all 4057
imp 250 421
all 4059
all 4060
imp 4061 348
imp 4062 89
imp 4063 89
imp 246 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
+ 314 0
= 169 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 421
all 4078
all 4079
* 127 112
s 4081
+ 4082 1
+ 266 0
s 4084
* 4085 5
s 4086
= 4083 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 4081
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
imp 4100 89
imp 4080 4101
imp 4102 89
imp 4103 89
imp 246 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 4072 4112
all 4113
ind 1588
+ 405 0
= 169 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 529
all 4121
all 4122
+ 400 0
s 4124
* 4125 5
s 4126
= 335 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 112
= 17 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 4140 89
imp 4123 4141
imp 4142 89
imp 4143 89
imp 246 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
= 1 69
= 70 17
imp 250 529
all 4155
all 4156
imp 4157 348
imp 4158 89
imp 4159 89
imp 246 4160
imp 4161 89
imp 4162 89
all 4163
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4168 723
spec 725 112 1780
spec 4169 1 4170
mp 4072 4171 1780
subst 3577 1 51 4172 3579
spec 53 5 1780
subst 4154 51 1 4173 4174
refl 59
law 4176
subst 4153 59 5 4175 4177
imp 1069 529
all 4179
all 4180
= 2527 3759
imp 4182 89
all 4183
imp 4184 89
+ 3764 266
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 4193 89
imp 4181 4194
imp 4195 89
imp 4196 89
imp 246 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
+ 17 0
+ 112 0
= 1 4207
add0 17
law 4209
refl 4206
law 4211
subst 4208 4206 17 4210 4212
subst 4205 17 4206 4213 1780
subst 4152 5 59 4178 4214
intro 4215
gen 4216
mp 4114 4115 4217
* 1 266
= 5 4219
imp 4220 89
imp 2399 4221
imp 4222 89
imp 4223 89
all 4224
imp 3107 1361
all 4226
all 4227
= 335 3116
imp 4229 89
all 4230
imp 4231 89
+ 3121 112
= 17 4233
imp 4234 89
all 4235
imp 4236 89
imp 4237 89
imp 4232 4238
imp 4239 89
imp 4240 89
imp 4228 4241
imp 4242 89
imp 4243 89
imp 246 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4249 89
all 4250
imp 4251 89
imp 2551 1941
imp 4253 89
imp 4254 89
imp 246 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 5 3061
imp 4264 89
imp 4263 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4252 4270
imp 3068 774
imp 4272 89
imp 4273 89
imp 246 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
* 1 314
= 5 4283
imp 4284 89
imp 2637 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
imp 4282 4290
all 4291
spec 810 127 1780
spec 4292 5 4293
spec 4271 1 4294
mp 4017 4295 1780
+ 513 2596
= 169 4297
imp 4298 89
all 4299
imp 4300 89
imp 4301 1361
all 4302
all 4303
* 400 127
s 4305
+ 4306 1
+ 314 533
s 4308
* 4309 5
s 4310
= 4307 4311
imp 4312 89
all 4313
imp 4314 89
* 1 4311
+ 4316 4305
= 17 4317
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
imp 4315 4322
imp 4323 89
imp 4324 89
imp 4304 4325
imp 4326 89
imp 4327 89
imp 246 4328
imp 4329 89
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
all 4334
imp 4335 89
+ 1345 2657
= 169 4337
imp 4338 89
all 4339
imp 4340 89
imp 4341 1676
all 4342
all 4343
s 4018
* 4345 5
s 4346
= 335 4347
imp 4348 89
all 4349
imp 4350 89
* 1 4347
+ 4352 112
= 17 4353
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
imp 4351 4358
imp 4359 89
imp 4360 89
imp 4344 4361
imp 4362 89
imp 4363 89
imp 246 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
* 884 266
* 3691 400
= 4374 1
* 112 4219
* 127 693
= 4377 3602
= 1 17
refl 5
law 4380
subst 4379 5 4219 1780 4381
refl 4376
law 4383
subst 4378 4219 5 4382 4384
* 1 1219
= 1 4377
= 4377 1
* 800 266
* 457 1
* 5 3602
= 4390 4391
spec 86 1 1780
spec 85 112 4393
spec 4392 266 4394
= 4374 3061
* 1 127
= 3602 4397
spec 66 112 1780
spec 4398 1 4399
refl 4373
law 4401
subst 4396 884 800 4400 4402
= 1 4374
* 3691 1
* 127 59
= 4405 4406
* 266 5
* 4408 1
* 266 59
= 4409 4410
all 4411
spec 86 112 1780
spec 4412 1 4413
spec 4407 266 4414
subst 4404 4373 4376 4415 4402
subst 4388 4373 4389 4403 4416
subst 4388 4389 4386 4395 4417
subst 4387 4376 4386 4418 4384
subst 4375 4389 4386 4395 4403
subst 4375 4386 4376 4419 4420
subst 4375 4376 148 4385 4421
imp 1069 1676
all 4423
all 4424
* 3653 513
s 4426
+ 4427 1
= 4428 3759
imp 4429 89
all 4430
imp 4431 89
+ 3764 4426
= 17 4433
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
imp 4432 4438
imp 4439 89
imp 4440 89
imp 4425 4441
imp 4442 89
imp 4443 89
imp 246 4444
imp 4445 89
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
all 4450
imp 4451 89
s 133
+ 127 168
+ 266 112
s 4455
= 4456 1
+ 17 127
+ 51 4458
+ 266 334
= 1 4460
= 4460 1
+ 51 17
+ 127 4463
+ 51 112
+ 266 4465
= 4466 1
+ 51 133
+ 51 4455
= 4469 223
+ 1 266
= 1380 4471
spec 15 127 1780
spec 4472 17 4473
refl 4468
law 4475
subst 4470 133 4458 4474 4476
+ 266 223
+ 51 1380
= 4478 4479
+ 400 8
+ 5 1695
= 4481 4482
all 4483
spec 34 127 1780
spec 4484 51 4485
spec 4480 17 4486
subst 4467 4468 4459 4477 4487
= 4460 1380
= 334 1
+ 17 51
+ 1 112
= 113 4492
spec 15 17 1780
spec 4493 51 4494
+ 112 51
= 1 4496
= 4496 1
s 4206
s 4207
= 4500 193
refl 4499
law 4502
subst 4501 4206 17 4210 4503
addS 17 0
law 4505
subst 4498 4499 168 4504 4506
refl 4491
law 4508
subst 4497 4491 168 4507 4509
subst 4490 4491 4463 4495 4510
refl 4454
law 4512
subst 4489 168 4463 4511 4513
subst 4462 4464 4459 4488 4514
subst 4461 4454 4459 4515 4513
+ 4458 51
+ 112 266
+ 4518 51
= 4519 1
+ 51 127
+ 17 4521
+ 112 223
+ 51 113
= 4523 4524
+ 127 8
+ 5 128
= 4526 4527
all 4528
spec 34 17 1780
spec 4529 51 4530
spec 4525 127 4531
+ 127 51
+ 17 4533
+ 266 51
+ 112 4535
= 4536 113
spec 4472 51 4473
refl 4534
law 4539
subst 4537 4533 4521 4538 4540
+ 4518 1
+ 112 1380
= 4542 4543
+ 127 5
+ 4545 1
= 4546 4526
all 4547
spec 23 17 1780
spec 4548 127 4549
spec 4544 51 4550
subst 4520 4534 4522 4541 4551
subst 4520 4522 4459 4532 4552
s 4458
= 1 4519
+ 4458 0
s 4556
+ 4518 0
s 4558
= 4559 193
add0 4458
law 4561
refl 4557
law 4563
subst 4560 4556 4458 4562 4564
addS 4458 0
law 4566
subst 4520 4557 4554 4565 4567
refl 4517
law 4569
subst 4555 4517 4554 4568 4570
= 4456 193
refl 4453
law 4573
subst 4572 133 4458 4474 4574
subst 4457 4554 4517 4571 4575
subst 4457 4517 4459 4553 4576
subst 4457 4459 4454 4516 4577
+ 513 314
= 169 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 1361
all 4584
all 4585
+ 314 266
s 4587
* 4588 5
s 4589
= 3625 4590
imp 4591 89
all 4592
imp 4593 89
* 1 4590
+ 4595 3623
= 17 4596
imp 4597 89
all 4598
imp 4599 89
imp 4600 89
imp 4594 4601
imp 4602 89
imp 4603 89
imp 4586 4604
imp 4605 89
imp 4606 89
imp 246 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
+ 1345 405
= 169 4616
imp 4617 89
all 4618
imp 4619 89
imp 4620 1676
all 4621
all 4622
s 1547
* 4624 5
s 4625
= 335 4626
imp 4627 89
all 4628
imp 4629 89
* 1 4626
+ 4631 112
= 17 4632
imp 4633 89
all 4634
imp 4635 89
imp 4636 89
imp 4630 4637
imp 4638 89
imp 4639 89
imp 4623 4640
imp 4641 89
imp 4642 89
imp 246 4643
imp 4644 89
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
all 4649
imp 4650 89
s 4616
= 169 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 1676
all 4657
all 4658
s 4624
* 4660 5
s 4661
= 3071 4662
imp 4663 89
all 4664
imp 4665 89
* 1 4662
+ 4667 3069
= 17 4668
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
imp 4666 4673
imp 4674 89
imp 4675 89
imp 4659 4676
imp 4677 89
imp 4678 89
imp 246 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4651 4687
imp 754 1825
all 4689
all 4690
= 3295 760
imp 4692 89
all 4693
imp 4694 89
+ 765 3293
= 17 4696
imp 4697 89
all 4698
imp 4699 89
imp 4700 89
imp 4695 4701
imp 4702 89
imp 4703 89
imp 4691 4704
imp 4705 89
imp 4706 89
imp 246 4707
imp 4708 89
imp 4709 89
all 4710
imp 4711 89
imp 4712 89
all 4713
imp 4714 89
imp 1839 4715
all 4716
spec 1248 266 1780
spec 4717 133 4718
spec 4688 884 4719
= 3795 4626
imp 4721 89
all 4722
imp 4723 89
+ 4631 3793
= 17 4725
imp 4726 89
all 4727
imp 4728 89
imp 4729 89
imp 4724 4730
imp 4731 89
imp 4732 89
imp 4623 4733
imp 4734 89
imp 4735 89
imp 246 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4263 4744
spec 4745 1 1780
mp 2399 4746 1780
mp 4615 4720 4747
subst 4452 4453 4454 4578 4748
subst 4372 4373 148 4422 4749
intro 4750
mp 4220 1780 1780
intro 4752
intro 4753
mp 4222 1780 4754
intro 4755
dne 4756
mp 4220 4751 4757
intro 4758
mp 2399 1780 1780
intro 4760
intro 4761
mp 4222 1780 4762
intro 4763
dne 4764
mp 2399 4759 4765
intro 4766
mp 4223 4767 1780
mp 4336 1780 4768
intro 4769
gen 4770
mp 4225 4296 4771
intro 4772
dne 4773
intro 4774
gen 4775
intro 4776
gen 4777
mp 4058 4218 4778
intro 4779
gen 4780
gen 4781
gen 4782
mp 1593 4003 4783
intro 4784
imp 3107 421
all 4786
all 4787
= 565 3116
imp 4789 89
all 4790
imp 4791 89
+ 3121 127
= 17 4793
imp 4794 89
all 4795
imp 4796 89
imp 4797 89
imp 4792 4798
imp 4799 89
imp 4800 89
imp 4788 4801
imp 4802 89
imp 4803 89
imp 246 4804
imp 4805 89
imp 4806 89
all 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4788 4241
imp 4813 89
imp 4814 89
imp 246 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4823 104
imp 4812 4824
all 4825
all 4826
imp 1544 4827
all 4828
= 565 233
imp 4830 89
all 4831
imp 4832 89
+ 238 127
= 17 4834
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
imp 4833 4839
imp 4840 89
imp 4841 89
imp 333 4842
imp 4843 89
imp 4844 89
imp 246 4845
imp 4846 89
imp 4847 89
all 4848
imp 4849 89
imp 4850 89
all 4851
imp 4852 89
imp 359 104
imp 4853 4854
all 4855
all 4856
ind 1544
= 17 1
imp 4072 723
spec 725 17 1780
spec 4860 1 4861
mp 359 4862 1780
subst 3577 1 51 4863 3579
spec 4860 5 4861
mp 4853 4865 1780
subst 4859 51 1 4864 4866
intro 4867
intro 4868
gen 4869
gen 4870
mp 4857 4858 4871
imp 1600 1941
imp 4873 89
imp 4874 89
imp 246 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
all 4881
imp 4882 89
= 17 4397
imp 4884 89
imp 4883 4885
imp 4886 89
imp 4887 89
all 4888
imp 3177 529
all 4890
all 4891
= 335 3183
imp 4893 89
all 4894
imp 4895 89
+ 3188 112
= 17 4897
imp 4898 89
all 4899
imp 4900 89
imp 4901 89
imp 4896 4902
imp 4903 89
imp 4904 89
imp 4892 4905
imp 4906 89
imp 4907 89
imp 246 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4913 89
all 4914
imp 4915 89
imp 3443 3154
imp 4917 89
imp 4918 89
imp 246 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 4221
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4916 4932
imp 754 1361
all 4934
all 4935
imp 4936 774
imp 4937 89
imp 4938 89
imp 246 4939
imp 4940 89
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
all 4945
imp 4946 89
imp 512 1676
all 4948
all 4949
imp 4950 549
imp 4951 89
imp 4952 89
imp 246 4953
imp 4954 89
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
all 4959
imp 4960 89
imp 4961 4265
imp 4962 89
imp 4963 89
all 4964
imp 4965 89
imp 4947 4966
all 4967
spec 810 112 1780
spec 4968 17 4969
spec 4933 5 4970
mp 4812 4971 1780
= 17 4219
imp 4973 89
imp 4927 4974
imp 4975 89
imp 4976 89
all 4977
imp 4892 3197
imp 4979 89
imp 4980 89
imp 246 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 89
all 4987
imp 4988 89
imp 3245 1361
all 4990
all 4991
= 335 3251
imp 4993 89
all 4994
imp 4995 89
+ 3256 112
= 17 4997
imp 4998 89
all 4999
imp 5000 89
imp 5001 89
imp 4996 5002
imp 5003 89
imp 5004 89
imp 4992 5005
imp 5006 89
imp 5007 89
imp 246 5008
imp 5009 89
imp 5010 89
all 5011
imp 5012 89
imp 5013 89
all 5014
imp 5015 89
imp 3477 3221
imp 5017 89
imp 5018 89
imp 246 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 4265
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5016 5032
spec 4292 112 4293
spec 5033 5 5034
mp 4989 5035 1780
= 112 17
= 127 1
* 17 400
= 5039 1
mp 4973 1780 1780
intro 5041
intro 5042
mp 4975 1780 5043
intro 5044
dne 5045
subst 2935 17 4219 5046 2947
= 5039 3061
= 565 2598
imp 5049 89
all 5050
imp 5051 89
+ 2603 127
= 17 5053
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 5052 5058
imp 5059 89
imp 5060 89
imp 3443 5061
imp 5062 89
imp 5063 89
imp 246 5064
imp 5065 89
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
all 5070
imp 5071 89
= 2527 2659
imp 5073 89
all 5074
imp 5075 89
+ 2664 266
= 17 5077
imp 5078 89
all 5079
imp 5080 89
imp 5081 89
imp 5076 5082
imp 5083 89
imp 5084 89
imp 3477 5085
imp 5086 89
imp 5087 89
imp 246 5088
imp 5089 89
imp 5090 89
all 5091
imp 5092 89
imp 5093 89
all 5094
imp 5095 89
imp 5027 4859
imp 5096 5097
imp 3902 104
imp 3520 5099
all 5100
spec 5101 5 1780
spec 5098 1 5102
= 112 267
imp 5104 89
imp 5072 5105
mp 5072 1780 1780
intro 5107
intro 5108
mp 5106 1780 5109
intro 5110
dne 5111
mp 5072 5103 5112
mp 4927 1780 1780
intro 5114
intro 5115
mp 4975 1780 5116
intro 5117
dne 5118
mp 4927 5113 5119
refl 267
law 5121
subst 5048 5 1 5120 5122
subst 5040 4219 17 5047 5123
mp 5104 1780 1780
intro 5125
intro 5126
mp 5106 1780 5127
intro 5128
dne 5129
subst 5038 267 17 5124 5130
mp 5037 1780 5131
intro 5132
gen 5133
mp 4978 5036 5134
intro 5135
dne 5136
mp 37 1780 5137
intro 5138
gen 5139
mp 4889 4972 5140
intro 5141
dne 5142
intro 5143
intro 5144
gen 5145
gen 5146
intro 5147
gen 5148
mp 4829 4872 5149
gen 5150
mp 1546 4785 5151
intro 5152
imp 785 89
all 5154
imp 5155 89
imp 1514 5156
all 5157
imp 722 89
all 5159
imp 5160 89
ind 1514
spec 5159 51 1780
spec 301 1 1780
mp 301 5163 5164
intro 5165
mp 5161 5162 5166
imp 4823 89
all 5168
imp 5169 89
* 1 17
spec 5168 5171 1780
* 112 400
s 5173
+ 5174 1
= 5175 3116
imp 5176 89
all 5177
imp 5178 89
+ 3121 5173
= 17 5180
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
imp 5179 5185
imp 5186 89
imp 5187 89
imp 4788 5188
imp 5189 89
imp 5190 89
imp 246 5191
imp 5192 89
imp 5193 89
all 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 799 5199
* 112 314
s 5201
+ 5202 1
= 5203 760
imp 5204 89
all 5205
imp 5206 89
+ 765 5201
= 17 5208
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
imp 5207 5213
imp 5214 89
imp 5215 89
imp 4006 5216
imp 5217 89
imp 5218 89
imp 246 5219
imp 5220 89
imp 5221 89
all 5222
imp 5223 89
imp 5224 89
all 5225
imp 5226 89
imp 1461 5227
all 5228
spec 1248 17 1780
spec 5229 5 5230
spec 5200 1 5231
mp 833 5232 1780
mp 1245 5172 5233
intro 5234
mp 5170 1780 5235
intro 5236
gen 5237
mp 1513 1780 5238
intro 5239
dne 5240
intro 5241
gen 5242
mp 5158 5167 5243
gen 5244
mp 1516 5153 5245
intro 5246
+ 148 1
= 5248 17
imp 5249 89
all 5250
imp 5251 89
= 113 148
imp 5253 89
all 5254
imp 5255 89
= 128 146
imp 5257 89
all 5258
imp 5259 89
= 147 5
imp 5261 89
all 5262
imp 5263 89
imp 5264 1117
imp 5260 5265
imp 108 1956
imp 3028 5267
all 5268
spec 125 17 1780
spec 5269 70 5270
spec 5266 5 5271
= 128 3691
imp 5273 89
all 5274
imp 5275 89
imp 227 5276
spec 905 17 1780
spec 5277 1 5278
imp 3567 227
imp 97 5280
spec 210 0 1780
spec 5281 1 5282
spec 97 1 1780
mp 97 5283 5284
refl 0
law 5286
subst 191 0 1 1780 5287
mp 191 1780 5288
intro 5289
mp 3567 5285 5290
mp 227 5279 5291
mp 5256 5272 5292
= 148 1
imp 5294 5264
spec 110 70 1780
spec 5295 5 5296
mp 1504 5297 1780
mp 5252 5293 5298
intro 5299
* 17 0
mul0 17
law 5302
= 148 884
refl 70
law 5305
subst 5304 1 0 1780 5306
subst 5294 5301 0 5303 5307
= 1 148
subst 5309 70 5 1780 5306
subst 4859 70 0 5308 5310
mp 398 1780 5311
intro 5312
mp 192 5300 5313
mp 117 1780 5314
intro 5315
gen 5316
mp 1506 1780 5317
intro 5318
dne 5319
intro 5320
intro 5321
gen 5322
gen 5323
mp 1511 5247 5324
intro 5325
mp 1486 1780 1780
intro 5327
intro 5328
mp 1488 3010 5329
intro 5330
dne 5331
mp 388 5332 1780
mp 313 5333 1780
intro 5334
intro 5335
intro 5336
gen 5337
gen 5338
gen 5339
mp 1503 5326 5340
intro 5341
imp 306 89
imp 1296 89
spec 228 1 1780
spec 2816 1 2821
mp 2814 5346 2823
mp 1253 5347 1780
mp 227 5345 5348
imp 1775 89
all 5350
imp 5351 89
= 335 267
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 456 5357
imp 5358 89
imp 5359 89
imp 1461 5360
imp 5361 89
imp 5362 89
all 5363
imp 5364 89
imp 392 5365
imp 497 5366
imp 5367 89
imp 399 5368
imp 5369 89
imp 5370 89
imp 1759 5371
imp 5372 89
imp 5373 89
all 5374
= 335 693
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 456 5380
imp 5381 89
imp 5382 89
imp 1375 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 392 5388
imp 1652 5389
imp 5390 89
imp 399 5391
imp 5392 89
imp 5393 89
imp 1781 5394
imp 5395 89
imp 5396 89
all 5397
imp 5398 89
spec 1336 17 1780
spec 5399 1 5400
imp 1799 89
imp 507 191
= 565 693
imp 5404 89
all 5405
imp 5406 89
imp 5407 89
imp 564 5408
imp 5409 89
imp 5410 89
imp 1375 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 501 5416
imp 1652 5417
imp 5418 89
imp 5403 5419
imp 5420 89
imp 5421 89
imp 1781 5422
imp 5423 89
imp 5424 5416
imp 501 5425
imp 1652 5426
= 335 315
imp 5428 89
all 5429
imp 5430 89
imp 5431 89
imp 456 5432
imp 5433 89
imp 5434 89
imp 1690 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
imp 392 5440
imp 1808 5441
imp 5442 89
imp 399 5443
imp 5444 89
imp 5445 89
imp 1804 5446
imp 5447 89
imp 5448 5440
imp 392 5449
imp 1808 5450
all 5451
spec 483 112 1780
spec 5452 5 5453
spec 5427 1 5454
mp 497 5455 1780
= 231 168
imp 5457 89
all 5458
imp 5459 89
= 231 6
imp 5461 89
all 5462
imp 5463 89
imp 5464 227
spec 898 51 1780
spec 5465 5 5466
subst 1253 17 6 1780 1780
mp 5460 5467 5468
mp 392 5456 5469
mp 5373 5470 1780
imp 2221 89
all 5472
imp 5473 89
imp 1656 1254
imp 1344 1706
imp 5476 89
imp 5477 89
all 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 497 5483
imp 1652 5484
imp 5485 89
imp 1342 5486
imp 5487 89
imp 5488 89
imp 5475 5489
imp 5490 89
spec 5472 6 1780
= 168 0
imp 1803 5493
imp 1656 5493
= 6 425
imp 5496 1905
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 1652 5504
imp 1808 5505
imp 5506 89
imp 5495 5507
imp 5508 89
imp 5509 89
imp 5494 5510
imp 5511 89
imp 1384 5512
imp 1379 5513
imp 2399 5514
imp 1652 5515
imp 1808 5516
imp 1968 1254
imp 1803 1254
imp 1344 2017
imp 5520 89
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
all 5525
imp 5526 89
imp 1808 5527
imp 1964 5528
imp 5529 89
imp 5519 5530
imp 5531 89
imp 5532 89
imp 5518 5533
imp 5534 89
imp 1699 5535
imp 1694 5536
imp 1690 5537
imp 1808 5538
imp 1964 5539
all 5540
= 113 406
imp 5542 89
all 5543
imp 5544 89
imp 2050 1254
= 1380 1346
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 1379 5551
imp 5552 89
imp 5553 89
imp 2082 5554
imp 5555 89
imp 5556 89
imp 1344 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 5562 89
all 5563
imp 5564 89
imp 388 5565
imp 2046 5566
imp 5567 89
imp 1343 5568
imp 5569 89
imp 5570 89
imp 5546 5571
imp 5572 89
imp 5545 5573
imp 1000 5574
imp 1839 5575
imp 388 5576
imp 2046 5577
all 5578
all 5579
spec 1415 127 1780
spec 5580 112 5581
spec 5541 5 5582
spec 5517 1 5583
mp 1652 5584 1780
mp 497 5585 1780
mp 1461 5586 1780
= 1 127
refl 112
law 5589
subst 5588 112 168 1780 5590
spec 175 1 1780
spec 174 17 5592
mp 456 5593 1780
subst 186 168 112 5591 5594
mp 1465 5587 5595
= 8 5039
imp 5597 89
all 5598
imp 5599 89
subst 5600 168 112 5591 1780
mp 1469 5596 5601
mp 5491 5492 5602
intro 5603
intro 5604
mp 5356 1780 1780
intro 5606
intro 5607
mp 5358 1780 5608
intro 5609
dne 5610
mp 5356 5605 5611
intro 5612
mp 456 1780 1780
intro 5614
intro 5615
mp 5358 1780 5616
intro 5617
dne 5618
mp 456 5613 5619
intro 5620
mp 5359 1780 1780
intro 5622
intro 5623
mp 5361 1780 5624
intro 5625
dne 5626
mp 5359 5621 5627
intro 5628
mp 1461 1780 1780
intro 5630
intro 5631
mp 5361 1780 5632
intro 5633
dne 5634
mp 1461 5629 5635
intro 5636
mp 5362 5637 1780
mp 5474 1780 5638
intro 5639
gen 5640
mp 5364 5471 5641
intro 5642
dne 5643
mp 5402 1780 5644
intro 5645
gen 5646
mp 5375 5401 5647
intro 5648
dne 5649
mp 5352 1780 5650
intro 5651
gen 5652
mp 196 5349 5653
intro 5654
dne 5655
intro 5656
spec 221 1 1780
spec 220 51 5658
mp 5344 5659 1780
mp 1253 5657 5660
intro 5661
imp 914 1000
spec 221 5 1780
spec 5663 51 5664
mp 5343 5665 1780
mp 313 5662 5666
mp 1495 1780 5667
intro 5668
spec 1493 0 1780
imp 396 307
= 113 267
imp 5672 89
all 5673
imp 5674 89
imp 5675 89
imp 1000 5676
imp 5677 89
imp 5678 89
imp 1461 5679
imp 5680 89
imp 5681 89
imp 1254 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 1253 5690
imp 388 5691
imp 5692 89
imp 1297 5693
imp 5694 89
imp 5695 89
imp 5671 5696
imp 5697 89
imp 1296 5698
spec 1441 5 1780
spec 5699 1 5700
mp 1296 5701 1780
mp 1439 5670 5702
intro 5703
mp 1495 1780 5704
intro 5705
mp 5344 5669 5706
intro 5707
dne 5708
mp 1495 1780 5709
intro 5710
imp 396 5698
spec 1444 5 1780
spec 5712 1 5713
mp 306 5714 1780
mp 1439 5670 5715
intro 5716
mp 1495 1780 5717
intro 5718
mp 5343 5711 5719
intro 5720
dne 5721
gen 5722
gen 5723
mp 1497 5342 5724
intro 5725
intro 5287
mp 308 1780 5727
mp 1297 1780 5727
= 231 51
imp 5730 89
all 5731
imp 5732 89
spec 181 51 1780
imp 121 1253
imp 388 5735
imp 108 1253
imp 313 5737
all 5738
spec 125 230 1780
spec 5739 5 5740
spec 5736 51 5741
mp 313 5742 1780
mp 306 5743 1780
mp 5733 5734 5744
intro 5745
dne 5746
intro 5747
intro 5748
mp 1433 5729 5749
intro 5750
mp 1436 5728 5751
intro 5752
intro 5753
gen 5754
gen 5755
mp 1445 5726 5756
intro 5757
spec 5739 1 5740
spec 5738 51 5759
mp 1253 5760 1780
mp 1296 5761 1780
mp 5733 5734 5762
intro 5763
dne 5764
intro 5765
intro 5766
mp 1433 5729 5767
intro 5768
mp 1436 5728 5769
intro 5770
intro 5771
gen 5772
gen 5773
mp 1442 5758 5774
intro 5775
imp 1956 1253
imp 1652 5777
spec 5739 112 5740
spec 5778 51 5779
mp 497 5780 1780
mp 505 5781 1780
mp 5733 5734 5782
intro 5783
dne 5784
intro 5785
mp 1342 1780 5786
imp 1117 1253
imp 497 5788
spec 5739 17 5740
spec 5789 51 5790
mp 388 5791 1780
mp 396 5792 1780
mp 5733 5734 5793
intro 5794
dne 5795
intro 5796
mp 1343 1780 5797
= 168 168
imp 560 1473
imp 5800 89
imp 5801 89
imp 5799 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
spec 1397 5 1780
= 6 6
imp 5809 1423
imp 5810 89
spec 5805 1 1780
mp 5809 1780 2836
mp 452 1780 1780
mp 1000 1780 1780
mp 1341 5815 1780
intro 5816
mp 1419 5814 5817
intro 5818
mp 1422 5813 5819
intro 5820
mp 5811 5812 5821
intro 5822
mp 5807 5808 5823
intro 5824
intro 5825
intro 5826
mp 1401 5798 5827
intro 5828
mp 1404 5787 5829
intro 5830
intro 5831
intro 5832
intro 5833
intro 5834
intro 5835
gen 5836
gen 5837
gen 5838
gen 5839
mp 1416 5776 5840
intro 5841
spec 198 1 1780
mp 192 5843 1780
imp 1461 573
imp 5845 89
imp 5846 89
all 5847
imp 5848 89
imp 501 5849
imp 497 5850
imp 5851 89
imp 5403 5852
imp 5853 89
imp 5854 89
imp 1759 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
subst 4379 5 193 1780 4381
= 1265 693
imp 5862 89
all 5863
imp 5864 89
imp 5865 89
imp 1263 5866
imp 5867 89
imp 5868 89
imp 1375 5869
imp 5870 89
imp 5871 89
all 5872
imp 5873 89
imp 1259 5874
imp 1652 5875
imp 5876 89
imp 1255 5877
imp 5878 89
imp 5879 89
imp 1781 5880
imp 5881 89
imp 5882 89
all 5883
imp 5884 89
spec 1291 17 1780
imp 396 89
imp 1117 89
imp 5888 1465
spec 221 17 1780
spec 5889 51 5890
mp 5887 5891 1780
mp 388 5886 5892
spec 5885 1 5893
subst 5399 193 5 5861 5894
mp 5860 1780 5895
intro 5896
gen 5897
mp 196 5844 5898
intro 5899
dne 5900
mp 1335 1780 5901
intro 5902
spec 1333 0 1780
imp 4072 865
imp 5905 89
imp 5906 89
all 5907
imp 5908 89
imp 227 5909
imp 388 5910
imp 5911 89
imp 309 5912
imp 5913 89
imp 5914 89
imp 5671 5915
imp 5916 89
spec 1328 5 1780
subst 5917 0 1 3580 5918
mp 381 5904 5919
intro 5920
mp 1335 1780 5921
intro 5922
mp 192 5903 5923
intro 5924
dne 5925
mp 1335 1780 5926
intro 5927
imp 396 5917
spec 1331 5 1780
spec 5929 1 5930
mp 306 5931 1780
mp 381 5904 5932
intro 5933
mp 1335 1780 5934
intro 5935
mp 5343 5928 5936
intro 5937
dne 5938
gen 5939
gen 5940
mp 1337 5842 5941
intro 5942
mp 309 1780 5727
mp 375 5944 5749
intro 5945
mp 378 5728 5946
intro 5947
intro 5948
gen 5949
gen 5950
mp 1332 5943 5951
intro 5952
mp 1298 1780 5727
spec 181 0 1780
= 2 0
imp 5956 89
all 5957
imp 5958 89
imp 97 227
imp 1302 5960
spec 2819 0 2820
spec 5961 0 5962
mp 1302 5963 1780
spec 92 0 1780
mp 5959 5964 5965
mp 1302 5955 5966
intro 5967
dne 5968
intro 5969
intro 5970
mp 1322 5954 5971
intro 5972
mp 1325 5729 5973
intro 5974
gen 5975
mp 1329 5953 5976
intro 5977
s 6
= 5979 0
imp 5980 191
= 223 270
imp 5982 89
all 5983
imp 5984 89
= 8 1264
imp 5986 89
all 5987
imp 5988 89
s 1264
+ 5990 1
= 5991 457
imp 5992 89
all 5993
imp 5994 89
imp 5995 89
imp 5989 5996
imp 5997 89
imp 5998 89
imp 452 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 5985 6004
imp 388 6005
imp 6006 89
imp 5981 6007
imp 6008 89
imp 6009 89
imp 397 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 1289 6015
all 6016
= 51 0
imp 6018 191
= 223 51
imp 6020 89
all 6021
imp 6022 89
= 231 360
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 1296 6028
imp 6029 89
imp 6030 89
imp 833 6031
imp 6032 89
imp 6033 89
all 6034
imp 6035 89
imp 6023 6036
imp 313 6037
imp 6038 89
imp 6019 6039
imp 6040 89
imp 6041 89
imp 1446 6042
imp 6043 89
imp 6044 89
all 6045
imp 6046 89
ind 1289
imp 6018 307
= 231 1307
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 1296 6054
imp 6055 89
imp 6056 89
imp 722 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6023 6062
imp 1253 6063
imp 6064 89
imp 6049 6065
imp 6066 89
imp 6067 89
imp 1297 6068
imp 6069 89
spec 6045 0 1780
spec 383 1 1780
spec 382 51 6072
mp 1253 6073 1780
mp 6070 6071 6074
intro 6075
mp 6047 6048 6076
= 270 0
imp 6078 191
= 223 1264
imp 6080 89
all 6081
imp 6082 89
= 8 758
imp 6084 89
all 6085
imp 6086 89
s 758
+ 6088 1
= 6089 267
imp 6090 89
all 6091
imp 6092 89
imp 6093 89
imp 6087 6094
imp 6095 89
imp 6096 89
imp 1461 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 6083 6102
imp 497 6103
imp 6104 89
imp 6079 6105
imp 6106 89
imp 6107 89
imp 1759 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
= 223 334
imp 6114 89
all 6115
imp 6116 89
imp 5493 191
= 8 425
imp 6119 89
all 6120
imp 6121 89
+ 758 1
= 6123 267
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6122 6128
imp 6129 89
imp 6130 89
imp 1461 6131
imp 6132 89
imp 6133 89
all 6134
imp 6135 89
imp 6117 6136
imp 497 6137
imp 6138 89
imp 6118 6139
imp 6140 89
imp 6141 89
imp 1759 6142
imp 6143 89
imp 6144 6136
imp 6117 6145
imp 497 6146
imp 5396 5388
imp 392 6148
imp 1652 6149
all 6150
spec 483 17 1780
spec 6151 6 6152
spec 6147 1 6153
mp 388 6154 1780
spec 488 5 1780
mp 1259 6155 6156
mp 1286 6157 1780
= 1264 0
imp 6159 191
= 223 758
imp 6161 89
all 6162
imp 6163 89
= 8 3114
imp 6165 89
all 6166
imp 6167 89
s 3114
+ 6169 1
= 6170 693
imp 6171 89
all 6172
imp 6173 89
imp 6174 89
imp 6168 6175
imp 6176 89
imp 6177 89
imp 1375 6178
imp 6179 89
imp 6180 89
all 6181
imp 6182 89
imp 6164 6183
imp 1652 6184
imp 6185 89
imp 6160 6186
imp 6187 89
imp 6188 89
imp 1781 6189
imp 6190 89
imp 6191 89
all 6192
imp 6193 89
imp 6078 1254
imp 3107 529
all 6196
all 6197
imp 6198 4241
imp 6199 89
imp 6200 89
imp 246 6201
imp 6202 89
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 6097
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6083 6214
imp 497 6215
imp 6216 89
imp 6195 6217
imp 6218 89
imp 6219 89
imp 1342 6220
imp 6221 89
spec 6192 6 1780
imp 191 5493
imp 3177 1361
all 6225
all 6226
imp 6227 4905
imp 6228 89
imp 6229 89
imp 246 6230
imp 6231 89
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
all 6236
imp 6237 89
= 169 693
imp 6239 89
all 6240
imp 6241 89
imp 6242 89
imp 204 6243
imp 6244 89
imp 6245 89
imp 6238 6246
imp 6247 89
imp 6248 89
all 6249
imp 6250 89
imp 227 6251
imp 1652 6252
imp 6253 89
imp 6224 6254
imp 6255 89
imp 6256 89
imp 5495 6257
imp 6258 89
+ 457 1
= 6260 1264
imp 6261 89
all 6262
imp 6263 89
* 17 266
+ 6265 1
= 6266 5
imp 6267 89
all 6268
imp 6269 89
= 8 6265
imp 6271 89
all 6272
imp 6273 89
= 457 1
imp 6274 6275
imp 6270 6276
spec 214 800 1780
spec 6277 270 6278
= 6089 5
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
imp 6284 6087
spec 492 270 1780
spec 6285 800 6286
mp 5996 6287 1780
mp 6264 6279 6288
mp 1269 6289 1780
imp 754 421
all 6291
all 6292
= 5175 760
imp 6294 89
all 6295
imp 6296 89
+ 765 5173
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 6293 6306
imp 6307 89
imp 6308 89
imp 246 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6209 6259
imp 1652 6318
= 169 315
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
imp 204 6324
imp 6325 89
imp 6326 89
imp 4961 6327
imp 6328 89
imp 6329 89
all 6330
imp 6331 89
imp 227 6332
imp 1808 6333
imp 6334 89
imp 857 6335
imp 6336 89
imp 6337 89
imp 1887 6338
imp 6339 89
imp 1375 6340
imp 1808 6341
all 6342
spec 882 112 1780
spec 6343 6 6344
spec 6319 800 6345
mp 497 6346 1780
= 5203 3116
imp 6348 89
all 6349
imp 6350 89
+ 3121 5201
= 17 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 89
imp 6198 6360
imp 6361 89
imp 6362 89
imp 246 6363
imp 6364 89
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
all 6369
imp 6370 89
imp 560 6371
* 112 405
s 6373
+ 6374 1
= 6375 760
imp 6376 89
all 6377
imp 6378 89
+ 765 6373
= 17 6380
imp 6381 89
all 6382
imp 6383 89
imp 6384 89
imp 6379 6385
imp 6386 89
imp 6387 89
imp 4936 6388
imp 6389 89
imp 6390 89
imp 246 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 1375 6399
all 6400
spec 1248 112 1780
spec 6401 5 6402
spec 6372 1 6403
mp 452 6404 1780
mp 6317 6347 6405
subst 6259 800 270 6290 6406
mp 6222 6223 6407
intro 6408
mp 6194 1780 6409
intro 6410
imp 6078 398
imp 560 6097
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6083 6417
imp 497 6418
imp 6419 89
imp 6412 6420
imp 6421 89
imp 6422 89
imp 506 6423
imp 6424 89
spec 6192 5 1780
imp 6159 507
imp 1952 6178
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 6164 6432
imp 1652 6433
imp 6434 89
imp 6427 6435
imp 6436 89
imp 6437 89
imp 1657 6438
imp 6439 89
imp 6093 6440
imp 6087 6441
imp 560 6442
imp 6164 6443
imp 1652 6444
= 223 3114
imp 6446 89
all 6447
imp 6448 89
= 758 0
imp 6450 398
= 8 3181
imp 6452 89
all 6453
imp 6454 89
s 3181
+ 6456 1
= 6457 315
imp 6458 89
all 6459
imp 6460 89
imp 6461 89
imp 6455 6462
imp 6463 89
imp 6464 89
imp 4961 6465
imp 6466 89
imp 6467 89
all 6468
imp 6469 89
imp 6449 6470
imp 1808 6471
imp 6472 89
imp 6451 6473
imp 6474 89
imp 6475 89
imp 1887 6476
imp 6477 89
imp 6174 6478
imp 6168 6479
imp 1375 6480
imp 6449 6481
imp 1808 6482
all 6483
imp 1968 398
= 565 406
imp 6486 89
all 6487
imp 6488 89
imp 6489 89
imp 564 6490
imp 6491 89
imp 6492 89
imp 2637 6493
imp 6494 89
imp 6495 89
all 6496
imp 6497 89
imp 501 6498
imp 1964 6499
imp 6500 89
imp 508 6501
imp 6502 89
imp 6503 89
imp 6485 6504
imp 6505 89
imp 5431 6506
imp 456 6507
imp 1690 6508
imp 501 6509
imp 1964 6510
all 6511
all 6512
spec 594 112 1780
spec 6513 270 6514
spec 6484 5 6515
spec 6445 1 6516
mp 497 6517 1780
spec 488 168 1780
mp 6083 6518 6519
mp 452 6520 1780
= 335 1264
imp 6522 89
all 6523
imp 6524 89
= 25 425
imp 6526 89
all 6527
imp 6528 89
imp 2524 108
imp 6529 6530
spec 125 1 1780
spec 124 168 6532
spec 6531 270 6533
mp 1263 6534 1780
spec 102 168 1780
mp 6525 6535 6536
mp 5989 6521 6537
mp 5995 6538 1780
mp 6425 6426 6539
intro 6540
mp 6194 1780 6541
intro 6542
mp 5996 6411 6543
intro 6544
dne 6545
intro 6546
mp 1269 1780 1780
intro 6548
intro 6549
mp 1271 1780 6550
intro 6551
dne 6552
mp 1269 6547 6553
intro 6554
mp 1263 1780 1780
intro 6556
intro 6557
mp 1271 1780 6558
intro 6559
dne 6560
mp 1263 6555 6561
intro 6562
mp 1272 1780 1780
intro 6564
intro 6565
mp 1274 1780 6566
intro 6567
dne 6568
mp 1272 6563 6569
intro 6570
intro 5814
intro 6572
mp 1274 1780 6573
intro 6574
dne 6575
mp 452 6571 6576
intro 6577
mp 1275 6578 1780
mp 6194 1780 6579
intro 6580
gen 6581
mp 1277 6158 6582
intro 6583
dne 6584
mp 6113 1780 6585
intro 6586
gen 6587
mp 1288 1780 6588
intro 6589
dne 6590
intro 6591
gen 6592
mp 6017 6077 6593
intro 6594
gen 6595
mp 1292 5978 6596
intro 6597
* 127 400
s 6599
+ 6600 1
= 6601 3116
imp 6602 89
all 6603
imp 6604 89
+ 3121 6599
= 17 6606
imp 6607 89
all 6608
imp 6609 89
imp 6610 89
imp 6605 6611
imp 6612 89
imp 6613 89
imp 4788 6614
imp 6615 89
imp 6616 89
imp 246 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
* 266 314
s 6626
+ 6627 1
= 6628 3183
imp 6629 89
all 6630
imp 6631 89
+ 3188 6626
= 17 6633
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
imp 6632 6638
imp 6639 89
imp 6640 89
imp 4892 6641
imp 6642 89
imp 6643 89
imp 246 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 6649 89
all 6650
imp 6651 89
= 7 958
imp 6653 89
all 6654
imp 6655 89
* 1 958
+ 6657 5
= 400 6658
imp 6659 89
all 6660
imp 6661 89
imp 6662 89
imp 6656 6663
imp 6664 89
imp 6665 265
imp 3177 6666
all 6667
all 6668
imp 6669 89
imp 6640 6670
imp 6671 89
imp 6672 89
all 6673
imp 6674 89
imp 6675 89
all 6676
imp 1084 265
imp 3245 6678
all 6679
all 6680
imp 6681 89
imp 5004 6682
imp 6683 89
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
all 6688
imp 6689 89
* 17 127
= 513 1154
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 1152 6696
imp 6697 89
imp 6698 265
imp 404 6699
all 6700
all 6701
imp 6702 89
imp 440 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 89
all 6709
imp 6710 89
all 6711
all 6712
spec 1177 5 1780
spec 6713 1 6714
spec 1175 334 6715
spec 6690 6691 6716
* 400 405
s 6718
+ 6719 1
= 6720 3251
imp 6721 89
all 6722
imp 6723 89
+ 3256 6718
= 17 6725
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 6724 6730
imp 6731 89
imp 6732 89
imp 4992 6733
imp 6734 89
imp 6735 89
imp 246 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
s 1345
= 169 6745
imp 6746 89
all 6747
imp 6748 89
imp 6749 1676
all 6750
all 6751
* 314 513
s 6753
+ 6754 1
s 2657
* 6756 5
s 6757
= 6755 6758
imp 6759 89
all 6760
imp 6761 89
* 1 6758
+ 6763 6753
= 17 6764
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
imp 6762 6769
imp 6770 89
imp 6771 89
imp 6752 6772
imp 6773 89
imp 6774 89
imp 246 6775
imp 6776 89
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
all 6781
imp 6782 89
= 112 239
imp 6784 89
all 6785
imp 6786 89
imp 6787 89
imp 237 6788
imp 6789 89
= 266 258
imp 6791 89
all 6792
imp 6793 89
imp 6794 89
imp 256 6795
imp 6796 89
= 266 1353
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
imp 1352 6802
imp 6803 89
imp 6797 6804
imp 3245 6805
all 6806
all 6807
= 112 6725
imp 6809 89
all 6810
imp 6811 89
imp 6812 89
imp 6724 6813
imp 6814 89
imp 6815 89
imp 6808 6816
imp 6817 89
imp 6818 89
imp 6790 6819
imp 6820 89
imp 6821 89
all 6822
imp 6823 89
spec 6781 5 1780
spec 6822 1 1780
* 51 112
s 6827
= 231 6828
imp 6829 89
all 6830
imp 6831 89
* 1 6828
+ 6833 51
= 127 6834
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
imp 6832 6839
imp 6840 89
= 223 750
imp 6842 89
all 6843
imp 6844 89
= 223 2596
imp 6846 89
all 6847
imp 6848 89
* 51 127
s 6850
= 7 6851
imp 6852 89
all 6853
imp 6854 89
* 1 6851
+ 6856 5
= 266 6857
imp 6858 89
all 6859
imp 6860 89
imp 6861 89
imp 6855 6862
imp 6863 89
* 51 17
s 6865
= 7 6866
imp 6867 89
all 6868
imp 6869 89
* 1 6866
+ 6871 5
= 112 6872
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
imp 6870 6877
imp 6878 89
imp 6864 6879
imp 6849 6880
spec 6668 0 1780
spec 6881 51 6882
spec 488 266 1780
mp 6845 6883 6884
mp 6841 6885 1780
mp 246 1780 6886
= 5 314
imp 6888 89
* 270 266
s 6890
= 516 6891
imp 6892 89
all 6893
imp 6894 89
* 1 6891
+ 6896 514
= 400 6897
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
imp 6895 6902
imp 6903 89
+ 270 1
= 6905 2657
imp 6906 89
all 6907
imp 6908 89
= 1265 2719
imp 6910 89
all 6911
imp 6912 89
* 1264 400
s 6914
= 7 6915
imp 6916 89
all 6917
imp 6918 89
* 1 6915
+ 6920 5
= 314 6921
imp 6922 89
all 6923
imp 6924 89
imp 6925 89
imp 6919 6926
imp 6927 89
* 1264 127
s 6929
= 7 6930
imp 6931 89
all 6932
imp 6933 89
* 1 6930
+ 6935 5
= 266 6936
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
imp 6934 6941
imp 6942 89
imp 6928 6943
imp 6913 6944
* 1 405
imp 1161 6665
imp 6749 6947
all 6948
spec 6949 6 1780
spec 6945 6946 6950
= 1265 6
imp 6952 89
all 6953
imp 6954 89
imp 2347 6955
spec 175 6 1780
spec 6956 314 6957
mp 1597 6958 1780
mp 6909 6951 6959
= 335 513
imp 6961 89
all 6962
imp 6963 89
* 334 400
s 6965
= 7 6966
imp 6967 89
all 6968
imp 6969 89
* 1 6966
+ 6971 5
= 314 6972
imp 6973 89
all 6974
imp 6975 89
imp 6976 89
imp 6970 6977
imp 6978 89
= 1348 6915
imp 6980 89
all 6981
imp 6982 89
+ 6920 1346
= 314 6984
imp 6985 89
all 6986
imp 6987 89
imp 6988 89
imp 6983 6989
imp 6990 89
imp 6979 6991
imp 6964 6992
* 270 314
s 6994
= 1663 6995
imp 6996 89
all 6997
imp 6998 89
* 1 6995
+ 7000 1661
= 405 7001
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
imp 6999 7006
imp 7007 89
imp 1161 7008
imp 2653 7009
all 7010
spec 7011 5 1780
spec 6993 1 7012
mp 1597 7013 1780
all 6949
s 1660
= 169 7016
imp 7017 89
all 7018
imp 7019 89
imp 7020 1194
all 7021
all 7022
= 335 2719
imp 7024 89
all 7025
imp 7026 89
imp 685 6979
imp 7027 7028
imp 7023 7029
s 1809
= 169 7031
imp 7032 89
all 7033
imp 7034 89
* 168 513
s 7036
= 7 7037
imp 7038 89
all 7039
imp 7040 89
* 1 7037
+ 7042 5
= 1345 7043
imp 7044 89
all 7045
imp 7046 89
imp 7047 89
imp 7041 7048
imp 7049 89
imp 7050 1161
imp 7035 7051
all 7052
all 7053
imp 6665 1161
imp 6749 7055
imp 7054 7056
all 7057
* 168 1345
s 7059
= 7 7060
imp 7061 89
all 7062
imp 7063 89
* 1 7060
+ 7065 5
= 1660 7066
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
imp 7064 7071
imp 7072 89
imp 7073 1193
imp 1069 7074
all 7075
all 7076
imp 1084 1193
imp 1201 7078
imp 7077 7079
all 7080
all 7081
* 168 1660
s 7083
= 7 7084
imp 7085 89
all 7086
imp 7087 89
* 1 7084
+ 7089 5
= 1809 7090
imp 7091 89
all 7092
imp 7093 89
imp 7094 89
imp 7088 7095
imp 7096 89
= 1345 1077
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 1075 7102
imp 7103 89
imp 7097 7104
imp 1069 7105
all 7106
all 7107
= 405 1125
imp 7109 89
all 7110
imp 7111 89
imp 7112 89
imp 1123 7113
imp 7114 89
imp 7115 7050
imp 1201 7116
imp 7108 7117
all 7118
all 7119
all 7120
* 168 1809
s 7122
= 7 7123
imp 7124 89
all 7125
imp 7126 89
* 1 7123
+ 7128 5
= 1971 7129
imp 7130 89
all 7131
imp 7132 89
imp 7133 89
imp 7127 7134
imp 7135 89
imp 7136 1084
imp 1069 7137
all 7138
all 7139
imp 1208 7073
imp 1201 7141
imp 7140 7142
all 7143
all 7144
all 7145
all 7146
= 2052 1186
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
imp 1184 7152
imp 7153 89
imp 7154 1084
imp 1069 7155
all 7156
all 7157
= 1809 1077
imp 7159 89
all 7160
imp 7161 89
imp 7162 89
imp 1075 7163
imp 7164 89
imp 1208 7165
imp 1201 7166
imp 7158 7167
all 7168
all 7169
all 7170
all 7171
all 7172
spec 1217 266 1780
spec 7173 127 7174
spec 7147 112 7175
spec 7121 17 7176
spec 7082 2596 7177
spec 7058 5 7178
spec 7030 1 7179
mp 7015 7180 1780
mp 3177 7181 1780
mp 265 7182 1780
mp 6665 7014 7183
mp 6904 6960 7184
intro 7185
= 25 405
imp 7187 89
all 7188
imp 7189 89
imp 4859 89
imp 7191 2347
imp 121 7192
spec 210 5 1780
spec 7193 314 7194
imp 2516 121
spec 898 5 1780
spec 7196 314 7197
mp 3177 7198 1780
mp 7190 7195 7199
mp 6889 7200 1780
mp 1597 7186 7201
mp 528 1780 7202
intro 7203
* 17 1345
s 7205
+ 7206 1
* 5979 127
s 7208
= 7207 7209
imp 7210 89
all 7211
imp 7212 89
* 1 7209
+ 7214 7205
= 266 7215
imp 7216 89
all 7217
imp 7218 89
imp 7219 89
imp 7213 7220
imp 7221 89
subst 4379 5 314 1780 4381
s 2719
* 7224 127
s 7225
= 1348 7226
imp 7227 89
all 7228
imp 7229 89
* 1 7226
+ 7231 1346
= 266 7232
imp 7233 89
all 7234
imp 7235 89
imp 7236 89
imp 7230 7237
imp 7238 89
* 2657 112
s 7240
= 7 7241
imp 7242 89
all 7243
imp 7244 89
* 1 7241
+ 7246 5
= 127 7247
imp 7248 89
all 7249
imp 7250 89
imp 7251 89
imp 7245 7252
imp 7253 89
+ 2596 1
= 7255 7241
imp 7256 89
all 7257
imp 7258 89
+ 7246 314
= 127 7260
imp 7261 89
all 7262
imp 7263 89
imp 7264 89
imp 7259 7265
imp 7266 89
+ 2657 1
* 2719 127
s 7269
= 7268 7270
imp 7271 89
all 7272
imp 7273 89
* 1 7270
+ 7275 405
= 266 7276
imp 7277 89
all 7278
imp 7279 89
imp 7280 89
imp 7274 7281
imp 7282 89
= 7 7270
imp 7284 89
all 7285
imp 7286 89
+ 7275 5
= 266 7288
imp 7289 89
all 7290
imp 7291 89
imp 7292 89
imp 7287 7293
imp 7294 89
= 314 1
imp 7295 7296
imp 7283 7297
* 6745 266
s 7299
= 169 7300
imp 7301 89
all 7302
imp 7303 89
* 1 7300
+ 7305 17
= 400 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
= 7 7300
imp 7314 89
all 7315
imp 7316 89
+ 7305 5
= 400 7318
imp 7319 89
all 7320
imp 7321 89
imp 7322 89
imp 7317 7323
imp 7324 89
imp 7325 104
imp 7313 7326
all 7327
= 169 6966
imp 7329 89
all 7330
imp 7331 89
+ 6971 17
= 314 7333
imp 7334 89
all 7335
imp 7336 89
imp 7337 89
imp 7332 7338
imp 7339 89
imp 6979 104
imp 7340 7341
all 7342
all 7343
= 405 666
imp 7345 89
all 7346
imp 7347 89
imp 7348 89
imp 664 7349
imp 7350 89
= 405 678
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 677 7356
imp 7357 89
imp 7358 104
imp 7351 7359
all 7360
all 7361
all 7362
spec 691 112 1780
spec 7363 17 7364
spec 7344 314 7365
spec 7328 400 7366
spec 7298 1 7367
* 2657 266
s 7369
= 7255 7370
imp 7371 89
all 7372
imp 7373 89
* 1 7370
+ 7375 314
= 400 7376
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 7374 7381
imp 7382 89
= 7268 2657
imp 7384 89
all 7385
imp 7386 89
+ 2719 1
= 7388 2719
imp 7389 89
all 7390
imp 7391 89
* 2719 400
s 7393
= 7 7394
imp 7395 89
all 7396
imp 7397 89
* 1 7394
+ 7399 5
= 314 7400
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 7398 7405
imp 7406 89
imp 7407 7295
imp 7392 7408
spec 6949 314 1780
spec 7409 400 7410
spec 92 2596 1780
mp 7387 7411 7412
mp 7383 7413 1780
mp 7267 7368 7414
= 169 1002
imp 7416 89
all 7417
imp 7418 89
* 1 1002
+ 7420 17
= 266 7421
imp 7422 89
all 7423
imp 7424 89
imp 7425 89
imp 7419 7426
imp 7427 89
subst 7428 5 314 1780 1780
mp 7254 7415 7429
subst 7239 400 1 7430 1780
subst 7222 314 5 7223 7431
mp 528 1780 7432
intro 7433
mp 6889 7204 7434
intro 7435
dne 7436
intro 7437
intro 7438
gen 7439
gen 7440
mp 4892 1780 7441
mp 6640 7442 1780
intro 7443
mp 6643 6887 7444
intro 7445
mp 6646 6826 7446
intro 7447
mp 6824 6825 7448
intro 7449
intro 7450
mp 6669 1780 1780
intro 7452
intro 7453
mp 6671 1780 7454
intro 7455
dne 7456
mp 6669 7451 7457
intro 7458
mp 6640 1780 1780
intro 7460
intro 7461
mp 6671 1780 7462
intro 7463
dne 7464
mp 6640 7459 7465
intro 7466
mp 6672 7467 1780
mp 6783 1780 7468
intro 7469
gen 7470
mp 6674 1780 7471
intro 7472
dne 7473
mp 6744 1780 7474
intro 7475
gen 7476
mp 6677 6717 7477
intro 7478
dne 7479
intro 7480
mp 440 1780 1780
intro 7482
intro 7483
mp 823 1780 7484
intro 7485
dne 7486
mp 440 7481 7487
intro 7488
mp 822 1780 1780
intro 7490
intro 7491
mp 823 1780 7492
intro 7493
dne 7494
mp 822 7489 7495
intro 7496
mp 824 1780 1780
intro 7498
intro 7499
mp 826 1780 7500
intro 7501
dne 7502
mp 824 7497 7503
intro 7504
mp 246 1780 1780
intro 7506
intro 7507
mp 826 1780 7508
intro 7509
dne 7510
mp 246 7505 7511
intro 7512
mp 827 7513 1780
mp 6652 1780 7514
intro 7515
gen 7516
mp 829 1780 7517
intro 7518
dne 7519
mp 6625 1780 7520
intro 7521
gen 7522
mp 832 1780 7523
intro 7524
dne 7525
intro 7526
gen 7527
gen 7528
gen 7529
mp 1249 6598 7530
intro 7531
* 334 314
s 7533
= 7 7534
imp 7535 89
all 7536
imp 7537 89
* 1 7534
+ 7539 5
= 405 7540
imp 7541 89
all 7542
imp 7543 89
imp 7544 89
imp 7538 7545
imp 7546 89
imp 7547 89
all 7548
imp 1193 89
all 7550
imp 7551 89
= 1345 258
imp 7553 89
all 7554
imp 7555 89
imp 7556 89
imp 256 7557
imp 7558 89
imp 7559 89
all 7560
imp 7561 89
all 7562
spec 748 400 1780
spec 7563 266 7564
spec 7552 5 7565
= 169 7534
imp 7567 89
all 7568
imp 7569 89
+ 7539 17
= 405 7571
imp 7572 89
all 7573
imp 7574 89
imp 7575 89
imp 7570 7576
imp 7577 89
* 425 405
s 7579
= 7 7580
imp 7581 89
all 7582
imp 7583 89
* 1 7580
+ 7585 5
= 513 7586
imp 7587 89
all 7588
imp 7589 89
imp 7590 89
imp 7584 7591
imp 7592 89
= 169 961
imp 7594 89
all 7595
imp 7596 89
* 1 961
+ 7598 17
= 400 7599
imp 7600 89
all 7601
imp 7602 89
imp 7603 89
imp 7597 7604
imp 7605 89
= 7 961
imp 7607 89
all 7608
imp 7609 89
+ 7598 5
= 400 7611
imp 7612 89
all 7613
imp 7614 89
imp 7615 89
imp 7610 7616
imp 7617 89
* 425 400
s 7619
= 169 7620
imp 7621 89
all 7622
imp 7623 89
* 1 7620
+ 7625 17
= 314 7626
imp 7627 89
all 7628
imp 7629 89
imp 7630 89
imp 7624 7631
imp 7632 89
= 7 7620
imp 7634 89
all 7635
imp 7636 89
+ 7625 5
= 314 7638
imp 7639 89
all 7640
imp 7641 89
imp 7642 89
imp 7637 7643
imp 7644 89
imp 7645 104
imp 7633 7646
* 533 314
s 7648
= 169 7649
imp 7650 89
all 7651
imp 7652 89
* 1 7649
+ 7654 17
= 405 7655
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
imp 7653 7660
imp 7661 89
= 7 7649
imp 7663 89
all 7664
imp 7665 89
+ 7654 5
= 405 7667
imp 7668 89
all 7669
imp 7670 89
imp 7671 89
imp 7666 7672
imp 7673 89
imp 7674 104
imp 7662 7675
all 7676
* 334 405
s 7678
= 169 7679
imp 7680 89
all 7681
imp 7682 89
* 1 7679
+ 7684 17
= 513 7685
imp 7686 89
all 7687
imp 7688 89
imp 7689 89
imp 7683 7690
imp 7691 89
= 7 7679
imp 7693 89
all 7694
imp 7695 89
+ 7684 5
= 513 7697
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 7696 7702
imp 7703 89
imp 7704 104
imp 7692 7705
all 7706
all 7707
= 1345 666
imp 7709 89
all 7710
imp 7711 89
imp 7712 89
imp 664 7713
imp 7714 89
= 1345 678
imp 7716 89
all 7717
imp 7718 89
imp 7719 89
imp 677 7720
imp 7721 89
imp 7722 104
imp 7715 7723
all 7724
all 7725
all 7726
spec 691 266 1780
spec 7727 127 7728
spec 7708 17 7729
spec 7677 1 7730
spec 7647 5 7731
= 565 266
imp 7733 89
all 7734
imp 7735 89
imp 7593 7645
imp 7736 7737
imp 404 7051
all 7739
spec 7740 17 1780
spec 7738 1 7741
mp 2385 7742 1780
mp 7547 7743 1780
mp 7618 7732 7744
mp 7606 7745 1780
subst 7593 1 5 7746 1780
mp 7578 1780 7747
intro 7748
gen 7749
mp 7549 7566 7750
intro 7751
dne 7752
intro 7753
intro 7754
intro 7755
gen 7756
gen 7757
gen 7758
gen 7759
gen 7760
gen 7761
gen 7762
mp 1218 7532 7763
intro 7764
imp 564 910
imp 227 7766
all 7767
+ 266 17
+ 7769 1
= 7770 5
imp 7771 89
all 7772
imp 7773 89
imp 7774 89
imp 7768 7775
imp 7776 89
imp 7777 89
imp 227 7778
imp 7779 89
imp 7780 89
all 7781
+ 400 112
+ 7783 1
= 7784 5
imp 7785 89
all 7786
imp 7787 89
imp 7788 89
imp 913 7789
imp 7790 89
imp 7791 89
imp 227 7792
imp 7793 89
imp 7794 89
all 7795
imp 7796 89
spec 923 113 1780
spec 7797 5 7798
imp 1193 265
imp 512 7800
all 7801
all 7802
imp 7803 89
imp 1528 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
imp 1161 1132
imp 404 7813
all 7814
all 7815
imp 7816 89
all 7817
imp 3290 910
imp 227 7819
all 7820
imp 1193 1132
imp 512 7822
all 7823
all 7824
imp 7825 89
all 7826
imp 7827 89
imp 2037 7828
imp 7821 7829
imp 227 7830
imp 7050 1132
imp 1069 7832
all 7833
all 7834
imp 7835 89
all 7836
imp 7837 89
imp 2118 7838
imp 913 7839
imp 227 7840
all 7841
= 1660 1077
imp 7843 89
all 7844
imp 7845 89
imp 7846 89
imp 1075 7847
imp 7848 89
imp 7849 1132
imp 1069 7850
all 7851
all 7852
imp 7853 89
all 7854
imp 7855 89
imp 3057 7856
imp 913 7857
imp 227 7858
all 7859
all 7860
spec 1145 127 1780
spec 7861 112 7862
spec 7842 17 7863
spec 7831 1 7864
mp 227 7865 1780
mp 7768 7866 1780
= 1380 7769
imp 7868 89
all 7869
imp 7870 89
= 1695 7783
imp 7872 89
all 7873
imp 7874 89
imp 7788 2037
imp 7875 7876
= 1894 17
imp 7878 89
all 7879
imp 7880 89
imp 108 2118
imp 7881 7882
all 7883
spec 125 127 1780
spec 7884 4545 7885
spec 7877 1 7886
= 4545 4545
spec 7869 5 1780
refl 4545
law 7890
mp 7888 7889 7891
intro 7892
mp 7871 7887 7893
mp 7774 7894 1780
mp 1956 7867 7895
imp 7050 265
imp 1597 7897
all 7898
all 7899
imp 7900 89
imp 2563 7901
imp 7902 89
imp 7903 89
all 7904
imp 7905 89
imp 7906 89
all 7907
imp 7908 89
* 533 112
s 7910
= 565 7911
imp 7912 89
all 7913
imp 7914 89
* 1 7911
+ 7916 127
= 5 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7915 7922
imp 7923 89
= 127 6658
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 6656 7929
imp 7930 89
= 112 6658
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
imp 6656 7936
imp 7937 89
imp 7931 7938
imp 512 7939
all 7940
all 7941
imp 7942 89
imp 7924 7943
imp 7944 89
imp 7945 89
all 7946
imp 3290 993
imp 227 7948
all 7949
= 8 400
imp 7951 89
all 7952
imp 7953 89
imp 7954 1055
imp 227 7955
all 7956
* 750 127
s 7958
= 169 7959
imp 7960 89
all 7961
imp 7962 89
* 1 7959
+ 7964 17
= 5 7965
imp 7966 89
all 7967
imp 7968 89
imp 7969 89
imp 7963 7970
imp 7971 89
= 266 1077
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 1075 7977
imp 7978 89
imp 7979 1091
imp 1597 7980
all 7981
all 7982
imp 7983 89
imp 7972 7984
imp 7985 89
imp 7986 89
all 7987
imp 7988 89
imp 456 7989
imp 7957 7990
imp 501 7991
imp 456 949
imp 227 7993
all 7994
= 5 7599
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
imp 7597 8000
imp 8001 89
= 400 1154
imp 8003 89
all 8004
imp 8005 89
imp 8006 89
imp 1152 8007
imp 8008 89
= 112 1154
imp 8010 89
all 8011
imp 8012 89
imp 8013 89
imp 1152 8014
imp 8015 89
imp 8009 8016
imp 1069 8017
all 8018
all 8019
imp 8020 89
imp 8002 8021
imp 8022 89
imp 8023 89
all 8024
imp 8025 89
imp 564 8026
imp 7995 8027
imp 945 8028
all 8029
spec 1107 1 1780
spec 1106 5 8031
spec 8030 112 8032
spec 7992 17 8033
mp 392 8034 1780
mp 7950 8035 1780
= 7784 17
imp 8037 89
all 8038
imp 8039 89
= 113 7783
imp 8041 89
all 8042
imp 8043 89
+ 314 127
= 128 8045
imp 8046 89
all 8047
imp 8048 89
+ 8045 1
= 8050 5
imp 8051 89
all 8052
imp 8053 89
imp 8054 1117
imp 8049 8055
spec 5269 7769 5270
spec 8056 5 8057
+ 17 266
= 8059 7769
spec 8042 266 1780
spec 4493 266 4494
mp 8060 8061 8062
intro 8063
mp 8044 8058 8064
mp 8040 8065 1780
mp 117 8036 8066
imp 7073 265
imp 2591 8068
all 8069
all 8070
imp 8071 89
imp 2611 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
spec 8078 1 1780
imp 1193 7938
imp 512 8082
all 8083
all 8084
imp 8085 89
imp 7924 8086
imp 8087 89
spec 7904 17 1780
mp 7924 1780 1780
= 335 405
imp 8091 89
all 8092
imp 8093 89
= 266 6972
imp 8095 89
all 8096
imp 8097 89
imp 8098 89
imp 6970 8099
imp 8100 89
= 127 6972
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 6970 8106
imp 8107 89
imp 8101 8108
imp 8094 8109
= 266 1154
imp 8111 89
all 8112
imp 8113 89
imp 8114 89
imp 1152 8115
imp 8116 89
imp 8009 8117
imp 2591 8118
all 8119
spec 8120 5 1780
spec 8110 1 8121
mp 512 8122 1780
* 334 513
s 8124
= 7 8125
imp 8126 89
all 8127
imp 8128 89
* 1 8125
+ 8130 5
= 1345 8131
imp 8132 89
all 8133
imp 8134 89
imp 8135 89
imp 8129 8136
imp 8137 89
imp 8138 8101
imp 8094 8139
imp 7073 8009
imp 2591 8141
all 8142
spec 8143 5 1780
spec 8140 1 8144
mp 512 8145 1780
mp 1193 8146 1780
mp 7931 8123 8147
intro 8148
intro 8149
gen 8150
gen 8151
mp 8085 8090 8152
intro 8153
mp 8088 8089 8154
intro 8155
mp 7906 8081 8156
intro 8157
intro 8158
mp 7942 1780 1780
intro 8160
intro 8161
mp 7944 1780 8162
intro 8163
dne 8164
mp 7942 8159 8165
intro 8166
intro 8090
intro 8168
mp 7944 1780 8169
intro 8170
dne 8171
mp 7924 8167 8172
intro 8173
mp 7945 8174 1780
mp 8080 1780 8175
intro 8176
gen 8177
mp 7947 8067 8178
intro 8179
dne 8180
mp 7909 1780 8181
intro 8182
gen 8183
mp 7818 7896 8184
intro 8185
dne 8186
intro 8187
mp 7774 1780 1780
intro 8189
intro 8190
mp 7776 1780 8191
intro 8192
dne 8193
mp 7774 8188 8194
intro 8195
mp 7768 1780 1780
intro 8197
intro 8198
mp 7776 1780 8199
intro 8200
dne 8201
mp 7768 8196 8202
intro 8203
mp 7777 1780 1780
intro 8205
intro 8206
mp 7779 1780 8207
intro 8208
dne 8209
mp 7777 8204 8210
intro 8211
mp 227 1780 1780
intro 8213
intro 8214
mp 7779 1780 8215
intro 8216
dne 8217
mp 227 8212 8218
intro 8219
mp 7780 8220 1780
mp 7812 1780 8221
intro 8222
gen 8223
mp 7782 7799 8224
intro 8225
dne 8226
gen 8227
gen 8228
gen 8229
gen 8230
mp 1178 7765 8231
intro 8232
imp 1161 7938
imp 3099 8234
all 8235
all 8236
imp 8237 89
all 8238
imp 8239 89
imp 456 8240
all 8241
= 25 17
imp 8243 89
all 8244
imp 8245 89
spec 8241 5 1780
spec 92 5 1780
mp 8246 8247 8248
intro 8249
= 169 425
imp 8251 89
all 8252
imp 8253 89
imp 8254 8234
all 8255
all 8256
imp 8257 89
all 8258
imp 8259 89
imp 1000 8260
imp 8241 8261
all 8262
= 2 17
imp 8264 89
all 8265
imp 8266 89
imp 250 1133
all 8268
all 8269
imp 8270 89
all 8271
imp 8272 89
imp 8267 8273
ind 8241
= 0 258
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
imp 256 8280
imp 8281 89
imp 6665 8282
imp 250 8283
all 8284
all 8285
spec 8271 0 1780
= 335 0
imp 8288 89
all 8289
imp 8290 89
imp 97 2347
imp 8291 8292
spec 2930 0 2931
spec 8293 5 8294
mp 250 8295 1780
mp 8267 8296 2949
mp 2920 2921 8297
intro 8298
dne 8299
intro 8300
intro 8301
gen 8302
gen 8303
mp 8286 8287 8304
intro 8305
intro 8306
mp 8274 8275 8307
= 169 533
imp 8309 89
all 8310
imp 8311 89
imp 1193 1091
imp 8312 8313
all 8314
all 8315
imp 8316 89
all 8317
imp 8318 89
imp 6979 89
all 8320
imp 1161 89
all 8322
imp 8323 89
= 513 258
imp 8325 89
all 8326
imp 8327 89
imp 8328 89
imp 256 8329
imp 8330 89
imp 8331 89
all 8332
imp 8333 89
all 8334
spec 748 266 1780
spec 8335 127 8336
spec 8324 5 8337
imp 7050 8016
imp 754 8339
all 8340
all 8341
imp 8342 89
all 8343
imp 8344 89
* 425 266
s 8346
= 169 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 17
= 5 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
imp 8117 8016
imp 404 8361
all 8362
all 8363
imp 8364 89
imp 8360 8365
imp 8366 89
imp 8367 89
all 8368
= 59 400
imp 8370 89
all 8371
imp 8372 89
imp 3290 8373
imp 227 8374
all 8375
* 533 400
s 8377
= 169 8378
imp 8379 89
all 8380
imp 8381 89
* 1 8378
+ 8383 17
= 5 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8382 8389
imp 8390 89
= 400 1186
imp 8392 89
all 8393
imp 8394 89
imp 8395 89
imp 1184 8396
imp 8397 89
= 112 1186
imp 8399 89
all 8400
imp 8401 89
imp 8402 89
imp 1184 8403
imp 8404 89
imp 8398 8405
imp 512 8406
all 8407
all 8408
imp 8409 89
imp 8391 8410
imp 8411 89
imp 8412 89
all 8413
imp 8414 89
imp 3290 8415
imp 8376 8416
imp 1639 8417
= 223 400
imp 8419 89
all 8420
imp 8421 89
= 59 314
imp 8423 89
all 8424
imp 8425 89
imp 456 8426
imp 227 8427
all 8428
= 5 7571
imp 8430 89
all 8431
imp 8432 89
imp 8433 89
imp 7570 8434
imp 8435 89
= 314 7043
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 7041 8441
imp 8442 89
= 112 7043
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
imp 7041 8448
imp 8449 89
imp 8443 8450
imp 1069 8451
all 8452
all 8453
imp 8454 89
imp 8436 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 7954 8460
imp 8429 8461
imp 8422 8462
all 8463
= 405 1077
imp 8465 89
all 8466
imp 8467 89
imp 8468 89
imp 1075 8469
imp 8470 89
imp 8471 1091
imp 1069 8472
all 8473
all 8474
imp 8475 89
imp 1065 8476
imp 8477 89
imp 8478 89
all 8479
imp 8480 89
imp 456 8481
imp 1058 8482
imp 501 8483
all 8484
all 8485
spec 1107 5 1780
spec 8486 112 8487
spec 8464 17 8488
spec 8418 1 8489
mp 945 8490 1780
= 8 314
imp 8492 89
all 8493
imp 8494 89
imp 8495 8373
imp 227 8496
spec 8497 1 1780
mp 227 8498 1780
= 128 400
imp 8500 89
all 8501
imp 8502 89
= 25 266
imp 8504 89
all 8505
imp 8506 89
imp 1956 108
imp 8507 8508
spec 124 112 6532
spec 8509 266 8510
mp 564 8511 1780
mp 8503 8512 1780
mp 7954 8499 8513
intro 8514
intro 8515
gen 8516
mp 952 8491 8517
= 1894 127
imp 8519 89
all 8520
imp 8521 89
imp 3057 108
imp 7190 8523
spec 124 400 6532
spec 8524 112 8525
* 425 314
s 8527
= 7 8528
imp 8529 89
all 8530
imp 8531 89
* 1 8528
+ 8533 5
= 405 8534
imp 8535 89
all 8536
imp 8537 89
imp 8538 89
imp 8532 8539
imp 8540 89
= 8 405
imp 8542 89
all 8543
imp 8544 89
imp 8541 8545
= 8 513
imp 8547 89
all 8548
imp 8549 89
imp 1193 8550
all 8551
= 8 1345
imp 8553 89
all 8554
imp 8555 89
imp 7559 8556
all 8557
all 8558
spec 1112 400 1780
spec 8559 266 8560
spec 8552 17 8561
spec 8546 1 8562
mp 6979 8563 1780
mp 8495 8526 8564
mp 8522 8565 1780
mp 564 8518 8566
imp 7073 8405
imp 3107 8568
all 8569
all 8570
imp 8571 89
all 8572
imp 8573 89
spec 8572 1 1780
= 5 266
imp 8576 89
= 335 314
imp 8578 89
all 8579
imp 8580 89
= 400 7697
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 7696 8586
imp 8587 89
= 127 7697
imp 8589 89
all 8590
imp 8591 89
imp 8592 89
imp 7696 8593
imp 8594 89
imp 8588 8595
imp 8581 8596
= 266 7043
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 7041 8602
imp 8603 89
imp 8443 8604
imp 1597 8605
all 8606
spec 8607 5 1780
spec 8597 1 8608
mp 404 8609 1780
* 334 1345
s 8611
= 7 8612
imp 8613 89
all 8614
imp 8615 89
* 1 8612
+ 8617 5
= 1660 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8616 8623
imp 8624 89
imp 8625 8588
imp 8581 8626
imp 7097 8443
imp 1597 8628
all 8629
spec 8630 5 1780
spec 8627 1 8631
mp 404 8632 1780
mp 7050 8633 1780
mp 8117 8610 8634
intro 8635
= 25 400
imp 8637 89
all 8638
imp 8639 89
spec 7193 266 7194
spec 7196 266 7197
mp 754 8642 1780
mp 8640 8641 8643
mp 8577 8644 1780
mp 404 8636 8645
mp 8016 1780 8646
intro 8647
* 6 405
s 8649
= 169 8650
imp 8651 89
all 8652
imp 8653 89
* 1 8650
+ 8655 17
= 127 8656
imp 8657 89
all 8658
imp 8659 89
imp 8660 89
imp 8654 8661
imp 8662 89
subst 4379 5 266 1780 4381
* 750 513
s 8665
= 7 8666
imp 8667 89
all 8668
imp 8669 89
* 1 8666
+ 8671 5
= 1345 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8670 8677
imp 8678 89
* 2596 405
s 8680
= 7 8681
imp 8682 89
all 8683
imp 8684 89
* 1 8681
+ 8686 5
= 127 8687
imp 8688 89
all 8689
imp 8690 89
imp 8691 89
imp 8685 8692
imp 8693 89
= 565 8666
imp 8695 89
all 8696
imp 8697 89
+ 8671 127
= 1345 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
imp 8698 8704
imp 8705 89
* 2596 1345
s 8707
= 2527 8708
imp 8709 89
all 8710
imp 8711 89
* 1 8708
+ 8713 266
= 1660 8714
imp 8715 89
all 8716
imp 8717 89
imp 8718 89
imp 8712 8719
imp 8720 89
= 7 8708
imp 8722 89
all 8723
imp 8724 89
+ 8713 5
= 1660 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8725 8731
imp 8732 89
imp 8733 5038
imp 8721 8734
* 2657 1660
s 8736
= 169 8737
imp 8738 89
all 8739
imp 8740 89
* 1 8737
+ 8742 17
= 1809 8743
imp 8744 89
all 8745
imp 8746 89
imp 8747 89
imp 8741 8748
imp 8749 89
= 7 8737
imp 8751 89
all 8752
imp 8753 89
+ 8742 5
= 1809 8755
imp 8756 89
all 8757
imp 8758 89
imp 8759 89
imp 8754 8760
imp 8761 89
imp 8762 104
imp 8750 8763
all 8764
* 334 1809
s 8766
= 169 8767
imp 8768 89
all 8769
imp 8770 89
* 1 8767
+ 8772 17
= 1971 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8771 8778
imp 8779 89
= 7 8767
imp 8781 89
all 8782
imp 8783 89
+ 8772 5
= 1971 8785
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 8784 8790
imp 8791 89
imp 8792 104
imp 8780 8793
all 8794
all 8795
= 2052 666
imp 8797 89
all 8798
imp 8799 89
imp 8800 89
imp 664 8801
imp 8802 89
= 2052 678
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 677 8808
imp 8809 89
imp 8810 104
imp 8803 8811
all 8812
all 8813
all 8814
spec 691 513 1780
spec 8815 405 8816
spec 8796 266 8817
spec 8765 112 8818
spec 8735 1 8819
mp 8706 8820 1780
mp 8679 8821 1780
subst 8694 112 1 8822 1780
intro 8823
* 6 1345
s 8825
= 169 8826
imp 8827 89
all 8828
imp 8829 89
* 1 8826
+ 8831 17
= 1660 8832
imp 8833 89
all 8834
imp 8835 89
imp 8836 89
imp 8830 8837
imp 8838 89
= 1 400
refl 266
law 8841
subst 8840 266 5 8664 8842
subst 8839 5 266 8843 1780
mp 8679 8824 8844
subst 8663 266 5 8664 8845
mp 8016 1780 8846
intro 8847
mp 8577 8648 8848
intro 8849
dne 8850
intro 8851
intro 8852
gen 8853
gen 8854
mp 8342 8575 8855
intro 8856
intro 8857
mp 8364 1780 1780
intro 8859
intro 8860
mp 8366 1780 8861
intro 8862
dne 8863
mp 8364 8858 8864
intro 8865
mp 8360 1780 1780
intro 8867
intro 8868
mp 8366 1780 8869
intro 8870
dne 8871
mp 8360 8866 8872
intro 8873
mp 8367 8874 1780
mp 8574 1780 8875
intro 8876
gen 8877
mp 8369 8567 8878
intro 8879
dne 8880
mp 8345 1780 8881
intro 8882
gen 8883
mp 8321 8338 8884
intro 8885
dne 8886
mp 8319 1780 8887
intro 8888
gen 8889
mp 8239 5614 8890
intro 8891
dne 8892
intro 8893
= 25 168
imp 8895 89
all 8896
imp 8897 89
imp 186 108
imp 8898 8899
spec 124 193 6532
spec 8900 17 8901
spec 102 1 1780
mp 102 8902 8903
mp 1000 8904 1780
mp 456 8894 8905
intro 8906
intro 8907
gen 8908
mp 8263 8308 8909
mp 8242 8250 8910
intro 8911
intro 8912
intro 8913
gen 8914
gen 8915
gen 8916
gen 8917
mp 1146 8233 8918
intro 8919
mp 262 1780 1780
intro 8921
intro 8922
mp 264 1780 8923
intro 8924
dne 8925
+ 5 257
= 8927 127
spec 8505 257 1780
* 5 660
+ 17 8930
= 8931 1
= 1 266
refl 127
law 8934
subst 8933 127 258 1780 8935
= 25 42
spec 15 5 1780
spec 8937 257 8938
subst 8932 258 127 8936 8939
mp 8928 8929 8940
intro 8941
mp 8507 1780 8942
intro 8943
gen 8944
mp 261 8926 8945
intro 8946
dne 8947
intro 8948
gen 8949
gen 8950
gen 8951
gen 8952
mp 1113 8920 8953
intro 8954
* 6 266
s 8956
* 8957 1
* 8347 17
s 8959
= 8958 8960
imp 8961 89
all 8962
imp 8963 89
imp 1465 8964
all 8965
imp 8966 89
all 8967
imp 204 949
imp 227 8969
all 8970
* 6 400
s 8972
* 8973 1
* 6966 17
s 8975
= 8974 8976
imp 8977 89
all 8978
imp 8979 89
imp 1000 8980
all 8981
imp 8982 89
all 8983
imp 8984 89
imp 8971 8985
imp 945 8986
spec 1017 17 1780
spec 8987 5 8988
mp 501 8989 1780
mp 1058 8990 1780
= 335 8347
imp 8992 89
all 8993
imp 8994 89
+ 8352 112
= 5 8996
imp 8997 89
all 8998
imp 8999 89
imp 9000 89
imp 8995 9001
imp 9002 89
imp 1161 8016
imp 404 9004
all 9005
all 9006
imp 9007 89
imp 9003 9008
imp 9009 89
imp 9010 89
all 9011
imp 9012 89
* 660 5
s 9014
* 659 266
+ 9016 17
* 9015 9017
+ 266 9018
= 9019 666
imp 9020 89
all 9021
imp 9022 89
imp 9023 89
imp 664 9024
imp 9025 89
* 8378 112
s 9027
* 8377 314
+ 9029 127
* 9028 9030
+ 314 9031
= 9032 1077
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
imp 1075 9037
imp 9038 89
imp 1084 9039
imp 1069 9040
all 9041
all 9042
imp 9043 89
imp 9026 9044
imp 9045 89
s 645
* 251 127
+ 9048 5
* 9047 9049
+ 127 9050
spec 9011 9051 1780
= 25 659
imp 9053 89
all 9054
imp 9055 89
imp 121 2516
spec 175 5 1780
spec 9057 251 9058
= 128 659
imp 9060 89
all 9061
imp 9062 89
= 113 266
imp 9064 89
all 9065
imp 9066 89
imp 1956 121
imp 9067 9068
imp 108 1117
imp 1875 9070
all 9071
spec 125 5 1780
spec 9072 112 9073
spec 9069 251 9074
mp 1925 9075 1780
+ 6850 1
= 9077 659
imp 9078 89
all 9079
imp 9080 89
= 128 6850
imp 9082 89
all 9083
imp 9084 89
* 51 266
= 1380 9086
imp 9087 89
all 9088
imp 9089 89
+ 9086 1
= 9091 5
imp 9092 89
all 9093
imp 9094 89
imp 9095 1956
imp 9090 9096
spec 3396 6827 3397
spec 9097 251 9098
= 112 6827
imp 5038 1956
spec 110 112 1780
spec 9101 6827 9102
= 1 6850
spec 56 112 1780
refl 6827
law 9106
subst 9104 6827 112 9105 9107
mp 9100 9103 9108
mp 9085 9099 9109
= 128 127
imp 9111 89
all 9112
imp 9113 89
= 223 425
imp 9115 89
all 9116
imp 9117 89
= 9091 426
imp 9119 89
all 9120
imp 9121 89
imp 1956 9122
imp 9118 9123
= 223 533
imp 9125 89
all 9126
imp 9127 89
+ 6865 1
= 9129 534
imp 9130 89
all 9131
imp 9132 89
imp 108 9133
imp 9128 9134
all 9135
= 9129 148
imp 9137 89
all 9138
imp 9139 89
imp 108 9140
imp 501 9141
all 9142
all 9143
spec 157 51 1780
spec 9144 168 9145
spec 9136 112 9146
spec 9124 112 9147
spec 488 17 1780
mp 6117 9148 9149
spec 92 112 1780
mp 9114 9150 9151
mp 9081 9110 9152
mp 9063 9076 9153
mp 9056 9059 9154
mp 664 1780 9155
* 1 9049
+ 9157 127
* 9158 252
+ 9159 5
= 9051 9160
spec 9021 9158 1780
s 1032
* 9163 9017
+ 266 9164
* 1 9017
+ 9166 266
* 9167 660
+ 9168 17
= 9165 9169
* 8347 1
s 9171
* 8346 400
+ 9173 5
* 9172 9174
+ 400 9175
* 1 9174
+ 9177 400
* 9178 8347
+ 9179 5
= 9176 9180
all 9181
* 8378 1
s 9183
* 8377 17
+ 9185 5
* 9184 9186
+ 17 9187
* 1 9186
+ 9189 17
* 9190 8378
+ 9191 5
= 9188 9192
all 9193
all 9194
spec 1030 251 1780
spec 9195 127 9196
spec 9182 5 9197
spec 9170 1 9198
mp 9161 9162 9199
intro 9200
mp 9023 9156 9201
intro 9202
mp 9026 1780 9203
* 1071 1
= 9205 9031
imp 9206 89
all 9207
imp 9208 89
* 7534 1
= 9210 5
imp 9211 89
all 9212
imp 9213 89
+ 405 5
= 9215 7571
imp 9216 89
all 9217
imp 9218 89
imp 9219 89
imp 7570 9220
imp 9221 89
imp 9214 9222
imp 7578 9223
+ 9173 112
* 8960 9225
= 169 7580
imp 9227 89
all 9228
imp 9229 89
+ 7585 17
= 513 9231
imp 9232 89
all 9233
imp 9234 89
imp 9235 89
imp 9230 9236
imp 9237 89
* 7580 1
= 9239 5
imp 9240 89
all 9241
imp 9242 89
+ 513 5
= 9244 9231
imp 9245 89
all 9246
imp 9247 89
imp 9248 89
imp 9230 9249
imp 9250 89
imp 9243 9251
imp 9238 9252
all 9253
= 169 8125
imp 9255 89
all 9256
imp 9257 89
+ 8130 17
= 1345 9259
imp 9260 89
all 9261
imp 9262 89
imp 9263 89
imp 9258 9264
imp 9265 89
* 8125 1
= 9267 5
imp 9268 89
all 9269
imp 9270 89
+ 1345 5
= 9272 9259
imp 9273 89
all 9274
imp 9275 89
imp 9276 89
imp 9258 9277
imp 9278 89
imp 9271 9279
imp 9266 9280
all 9281
all 9282
= 1660 666
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 664 9288
imp 9289 89
+ 1660 5
= 9291 666
imp 9292 89
all 9293
imp 9294 89
imp 9295 89
imp 664 9296
imp 9297 89
imp 1036 9298
imp 9290 9299
all 9300
all 9301
all 9302
spec 1050 400 1780
spec 9303 266 9304
spec 9283 5 9305
spec 9254 1 9306
spec 9224 9226 9307
mp 1084 9308 1780
= 9205 9028
imp 9310 89
all 9311
imp 9312 89
* 750 314
s 9314
* 9315 127
s 9316
= 9210 9317
imp 9318 89
all 9319
imp 9320 89
* 9317 5
= 9210 9322
imp 9323 89
all 9324
imp 9325 89
imp 9321 9326
= 9239 17
imp 9328 89
all 9329
imp 9330 89
= 9239 69
imp 9332 89
all 9333
imp 9334 89
imp 9331 9335
all 9336
spec 895 8957 1780
spec 9337 8960 9338
spec 9327 9225 9339
* 6 314
s 9341
* 9342 1
= 9343 9317
imp 9344 89
all 9345
imp 9346 89
imp 1694 9347
spec 9348 5 1780
mp 1069 9349 1780
mp 9313 9340 9350
mp 9209 9309 9351
intro 9352
intro 9353
gen 9354
gen 9355
mp 9043 9204 9356
intro 9357
mp 9046 9052 9358
intro 9359
mp 9013 1780 9360
intro 9361
gen 9362
mp 8968 8991 9363
intro 9364
dne 9365
intro 9366
intro 9367
intro 9368
gen 9369
gen 9370
gen 9371
gen 9372
mp 1108 8955 9373
intro 9374
mp 664 1780 1780
intro 9376
intro 9377
mp 672 1780 9378
intro 9379
dne 9380
mp 664 1780 9381
mp 670 1780 1780
intro 9383
intro 9384
mp 672 1780 9385
intro 9386
dne 9387
+ 400 17
= 9389 8996
imp 9390 89
all 9391
imp 9392 89
= 9171 17
imp 9394 89
all 9395
+ 314 112
+ 8383 127
= 9397 9398
imp 9399 89
all 9400
imp 9401 89
* 8 8347
+ 9403 112
= 9389 9404
spec 9400 8 1780
* 18 8378
+ 9407 127
= 4492 9408
* 5 8347
+ 9410 112
= 1 314
refl 400
law 9413
subst 9412 400 9411 1780 9414
* 17 8378
+ 9416 127
+ 9417 1
= 9418 9408
* 8378 5
= 1 9420
refl 9171
law 9422
subst 9421 9171 17 1780 9423
subst 2935 17 9171 9424 2947
+ 9417 9420
= 9426 1
* 127 266
* 1 9428
* 5 9428
+ 267 112
+ 9430 9431
+ 5 9432
+ 4219 9433
+ 9429 9434
+ 1 9435
= 1 9408
= 9408 1
+ 9430 267
+ 5 9439
+ 4219 9440
+ 9429 9441
+ 1 9442
+ 9443 112
* 266 400
* 5 9445
* 17 9445
+ 9447 5039
+ 17 9448
+ 693 9449
+ 9446 9450
+ 5 9451
+ 9452 127
= 9453 1
+ 9442 112
+ 1 9455
+ 9451 127
+ 5 9457
= 9458 8
= 9457 1
+ 9441 112
+ 9429 9461
+ 9450 127
+ 9446 9463
+ 9446 1
= 9464 9465
= 9463 1
+ 9440 112
+ 4219 9468
+ 9449 127
+ 693 9470
+ 693 1
= 9471 9472
= 9470 1
+ 9439 112
+ 5 9475
+ 9448 127
+ 17 9477
= 9478 25
+ 9448 1
+ 5039 1
+ 9447 9481
= 9480 9482
* 400 314
* 112 9484
+ 9485 5
+ 9486 1
+ 9485 8
= 9487 9488
all 9489
spec 23 9430 1780
spec 9490 267 9491
spec 9483 112 9492
refl 9476
law 9494
subst 9479 9475 9432 9493 9495
+ 9449 1
+ 17 9480
= 9497 9498
+ 112 8
= 159 9500
all 9501
spec 23 5 1780
spec 9502 9439 9503
spec 9499 112 9504
subst 9474 9476 9433 9496 9505
refl 9469
law 9507
subst 9473 9468 9433 9506 9508
+ 9450 1
+ 693 9497
= 9510 9511
* 17 314
+ 9513 5
+ 9514 1
+ 9513 8
= 9515 9516
all 9517
spec 23 4219 1780
spec 9518 9440 9519
spec 9512 112 9520
subst 9467 9469 9434 9509 9521
refl 9462
law 9523
subst 9466 9461 9434 9522 9524
+ 9451 1
+ 9446 9510
= 9526 9527
* 17 9484
+ 9529 5
+ 9530 1
+ 9529 8
= 9531 9532
all 9533
spec 23 9429 1780
spec 9534 9441 9535
spec 9528 112 9536
subst 9460 9462 9435 9525 9537
refl 9456
law 9539
subst 9459 9455 9435 9538 9540
+ 9452 1
+ 5 9526
= 9542 9543
spec 23 1 1780
spec 22 9442 9545
spec 9544 112 9546
subst 9454 9456 9436 9541 9547
+ 1 127
= 9408 9549
= 9407 1
+ 9428 266
+ 51 9552
* 13 9553
+ 5 17
+ 9445 400
+ 51 9556
* 9555 9557
= 9558 1
+ 9429 4219
+ 1 9560
+ 9561 9440
+ 9446 693
+ 5 9563
+ 9564 9449
= 9565 1
+ 9560 9440
+ 1 9567
+ 9563 9449
+ 5 9569
= 9570 8
+ 9563 1
+ 9446 9472
= 9572 9573
spec 9534 4219 9535
spec 9574 9440 9575
refl 9568
law 9577
subst 9571 9567 9442 9576 9578
+ 9564 1
+ 5 9572
= 9580 9581
spec 22 9560 9545
spec 9582 9440 9583
subst 9566 9568 9443 9579 9584
* 1 9553
* 5 9553
+ 9586 9587
* 5 9557
* 17 9557
+ 9589 9590
= 9591 1
+ 9561 9587
+ 9564 9590
= 9594 9580
= 9590 1
* 5 51
* 5 9552
+ 9597 9598
* 17 51
* 17 9556
+ 9600 9601
= 9602 1
+ 5 9598
+ 17 9601
= 9605 25
+ 9445 1
* 17 9607
+ 9447 70
= 9608 9609
* 112 8
+ 148 884
= 9611 9612
all 9613
spec 74 5 1780
spec 9614 9428 9615
spec 9610 266 9616
refl 9604
law 9618
subst 9606 9598 9439 9617 9619
+ 1 9601
= 9602 9621
refl 9599
law 9623
subst 9622 9597 5 4174 9624
subst 9603 9604 9440 9620 9625
* 17 223
+ 9600 70
= 9627 9628
spec 9614 51 9615
spec 9629 9552 9630
subst 9596 9599 9440 9626 9631
refl 9593
law 9633
subst 9595 9587 9440 9632 9634
+ 1 9590
= 9591 9636
= 9589 1
* 1 9552
+ 52 9639
* 5 9556
+ 9597 9641
= 9642 1
+ 1 9639
+ 5 9641
= 9645 8
* 5 9607
+ 9446 59
= 9647 9648
spec 74 1 1780
spec 73 9428 9650
spec 9649 266 9651
refl 9644
law 9653
subst 9646 9639 9560 9652 9654
+ 1 9641
= 9642 9656
spec 53 1 1780
refl 9640
law 9659
subst 9657 52 1 9658 9660
subst 9643 9644 9561 9655 9661
* 5 223
+ 9597 59
= 9663 9664
spec 73 51 9650
spec 9665 9552 9666
subst 9638 9640 9561 9662 9667
refl 9588
law 9669
subst 9637 9586 9561 9668 9670
subst 9592 9593 9562 9635 9671
* 9555 1
+ 59 70
= 9673 9674
spec 80 1 1780
spec 79 5 9676
spec 9675 9553 9677
subst 9559 9588 9562 9672 9678
subst 9559 9562 9443 9585 9679
* 13 8347
* 9555 8378
= 9682 9673
= 8378 1
+ 9552 51
+ 9556 51
= 9686 1
+ 51 266
+ 9428 9688
+ 9445 223
+ 51 9607
= 9690 9691
+ 9484 8
+ 9484 1
+ 5 9694
= 9693 9695
all 9696
spec 34 9428 1780
spec 9697 51 9698
spec 9692 266 9699
+ 9428 4535
+ 400 51
+ 9445 9702
= 9703 9607
+ 1 400
= 1695 9705
spec 15 266 1780
spec 9706 51 9707
refl 9701
law 9709
subst 9704 4535 9688 9708 9710
+ 9556 1
+ 9445 1695
= 9712 9713
+ 9484 5
+ 9715 1
= 9716 9693
all 9717
spec 23 9428 1780
spec 9718 266 9719
spec 9714 51 9720
subst 9687 9701 9689 9711 9721
subst 9687 9689 9553 9700 9722
s 9552
= 1 9686
+ 9552 0
s 9726
+ 9556 0
s 9728
= 9729 193
add0 9552
law 9731
refl 9727
law 9733
subst 9730 9726 9552 9732 9734
addS 9552 0
law 9736
subst 9687 9727 9724 9735 9737
refl 9685
law 9739
subst 9725 9685 9724 9738 9740
= 8378 193
= 8377 1
* 4521 266
* 9688 400
= 9745 1
+ 266 9428
spec 9706 9428 9707
+ 9086 9428
* 51 400
+ 9750 9445
+ 1 9445
= 9751 9752
spec 56 266 1780
refl 9749
law 9755
subst 9753 9086 266 9754 9756
* 9688 1
+ 55 3607
= 9758 9759
+ 51 5
* 9761 1
+ 55 59
= 9762 9763
all 9764
spec 80 51 1780
spec 9765 127 9766
spec 9760 266 9767
subst 9746 9749 9747 9757 9768
subst 9746 9747 9552 9748 9769
= 8377 3061
= 533 1
= 1 4535
= 4535 1
+ 127 0
s 9775
= 4085 193
add0 127
law 9778
refl 9776
law 9780
subst 9777 9775 127 9779 9781
addS 127 0
law 9783
subst 9774 9776 425 9782 9784
refl 4533
law 9786
subst 9773 4533 425 9785 9787
subst 9772 4533 4521 4538 9788
refl 8346
law 9790
subst 9771 425 4521 9789 9791
subst 9743 9744 9552 9770 9792
refl 8347
law 9794
subst 9742 8346 9552 9793 9795
subst 9684 9724 9685 9741 9796
subst 9684 9685 9553 9723 9797
refl 9681
law 9799
subst 9683 8347 9553 9798 9800
= 9407 8383
spec 8937 1 8938
refl 9403
law 9804
subst 9802 8 13 9803 9805
subst 9551 9681 9554 9801 9806
subst 9551 9554 9443 9680 9807
refl 9404
law 9809
subst 9550 9403 9443 9808 9810
subst 9438 9444 9436 9548 9811
subst 9437 9404 9436 9812 9810
+ 9433 9561
+ 5039 127
+ 9447 9815
+ 17 9816
+ 9817 9564
= 9818 1
+ 4219 9432
+ 9429 9820
+ 1 9821
+ 5 9822
+ 693 9816
+ 9446 9824
+ 5 9825
+ 17 9826
= 9827 1
+ 5 9821
+ 1 9829
+ 17 9825
+ 5 9831
= 9832 8
= 9831 1
+ 5 9820
+ 9429 9835
+ 17 9824
+ 9446 9837
= 9838 9465
+ 17 9472
+ 693 25
= 9840 9841
+ 5 113
= 9500 9843
all 9844
spec 34 5 1780
spec 9845 4219 9846
spec 9842 9432 9847
refl 9836
law 9849
subst 9839 9835 9434 9848 9850
+ 17 9465
+ 9446 25
= 9852 9853
spec 9845 9429 9846
spec 9854 9820 9855
subst 9834 9836 9435 9851 9856
refl 9830
law 9858
subst 9833 9829 9435 9857 9859
spec 9845 1 9846
spec 32 9821 9861
subst 9828 9830 9436 9860 9862
+ 9432 9561
+ 5 9864
+ 9816 9564
+ 17 9866
= 9867 25
= 9866 1
+ 4219 9431
+ 9429 9870
+ 1 9871
+ 9430 9872
+ 693 9815
+ 9446 9874
+ 5 9875
+ 9447 9876
= 9877 1
+ 9430 9871
+ 1 9879
+ 9447 9875
+ 5 9881
= 9882 8
= 9881 1
+ 9430 9870
+ 9429 9885
+ 9447 9874
+ 9446 9887
= 9888 9465
+ 9447 9472
+ 9447 1
+ 693 9891
= 9890 9892
+ 9485 1
+ 5 9894
= 9488 9895
all 9896
spec 34 9430 1780
spec 9897 4219 9898
spec 9893 9431 9899
refl 9886
law 9901
subst 9889 9885 9820 9900 9902
+ 9447 9465
+ 9446 9891
= 9904 9905
spec 9897 9429 9898
spec 9906 9870 9907
subst 9884 9886 9821 9903 9908
refl 9880
law 9910
subst 9883 9879 9821 9909 9911
+ 9447 8
+ 5 9891
= 9913 9914
spec 9897 1 9898
spec 9915 9871 9916
subst 9878 9880 9822 9912 9917
+ 9431 9561
+ 9430 9919
+ 9815 9564
+ 9447 9921
= 9922 9891
= 9921 1
+ 4219 112
+ 9429 9925
+ 1 9926
+ 267 9927
+ 693 127
+ 9446 9929
+ 5 9930
+ 5039 9931
= 9932 1
+ 267 9926
+ 1 9934
+ 5039 9930
+ 5 9936
= 9937 8
= 9936 1
+ 267 9925
+ 9429 9940
+ 5039 9929
+ 9446 9942
= 9943 9465
+ 5039 9472
+ 693 9481
= 9945 9946
+ 5201 8
+ 5201 1
+ 5 9949
= 9948 9950
all 9951
spec 34 267 1780
spec 9952 4219 9953
spec 9947 112 9954
refl 9941
law 9956
subst 9944 9940 9870 9955 9957
+ 5039 9465
+ 9446 9481
= 9959 9960
spec 9952 9429 9953
spec 9961 9925 9962
subst 9939 9941 9871 9958 9963
refl 9935
law 9965
subst 9938 9934 9871 9964 9966
+ 5039 8
+ 5 9481
= 9968 9969
spec 9952 1 9953
spec 9970 9926 9971
subst 9933 9935 9872 9967 9972
+ 112 9561
+ 267 9974
+ 127 9564
+ 5039 9976
= 9977 9481
= 9976 1
+ 112 9560
+ 1 9980
+ 127 9563
+ 5 9982
= 9983 8
= 9982 1
+ 112 4219
+ 9429 9986
+ 127 693
+ 9446 9988
= 9989 9465
= 128 9549
spec 15 112 1780
spec 9991 4219 9992
refl 9987
law 9994
subst 9990 9986 9925 9993 9995
+ 127 9465
+ 9446 128
= 9997 9998
+ 266 8
+ 5 1380
= 10000 10001
all 10002
spec 34 112 1780
spec 10003 9429 10004
spec 9999 4219 10005
subst 9985 9987 9926 9996 10006
refl 9981
law 10008
subst 9984 9980 9926 10007 10009
spec 10003 1 10004
spec 4528 9560 10011
subst 9979 9981 9927 10010 10012
refl 9975
law 10014
subst 9978 9974 9927 10013 10015
+ 9815 1
+ 5039 128
= 10017 10018
+ 5201 5
+ 10020 1
= 10021 9948
all 10022
spec 23 267 1780
spec 10023 112 10024
spec 10019 9561 10025
subst 9924 9975 9928 10016 10026
subst 9924 9928 9872 9973 10027
refl 9920
law 10029
subst 9923 9919 9872 10028 10030
+ 9816 1
+ 9447 10017
= 10032 10033
spec 9490 9431 9491
spec 10034 9561 10035
subst 9869 9920 9873 10031 10036
subst 9869 9873 9822 9918 10037
refl 9865
law 10039
subst 9868 9864 9822 10038 10040
+ 9817 1
+ 17 10032
= 10042 10043
spec 9502 9432 9503
spec 10044 9561 10045
subst 9819 9865 9823 10041 10046
subst 9819 9823 9436 9863 10047
+ 9433 9171
+ 9817 9420
= 10050 10042
= 9420 1
* 9553 1
* 9557 5
= 10054 1
* 9552 1
+ 55 10056
* 9556 5
+ 232 10058
= 10059 1
+ 1 10056
+ 5 10058
= 10062 8
= 10058 1
* 9428 1
+ 10065 3607
* 9445 5
* 400 5
+ 10067 10068
= 10069 1
+ 9429 3607
+ 9446 10068
= 10072 9465
* 400 1
= 10074 3061
spec 66 266 1780
spec 10075 1 10076
refl 10071
law 10078
subst 10073 3607 4219 10077 10079
+ 1 10068
= 10069 10081
= 10067 1
* 127 4219
* 266 693
= 10085 1
* 4397 266
* 267 1
* 5 3607
= 10088 10089
spec 85 127 4393
spec 10090 266 10091
* 3602 266
* 4408 400
= 10094 3061
= 3607 4219
spec 66 127 1780
spec 10096 1 10097
refl 10093
law 10099
subst 10095 3602 4397 10098 10100
= 1 10094
* 10068 1
* 400 59
= 10103 10104
all 10105
spec 86 127 1780
spec 10106 1 10107
spec 4411 266 10108
subst 10102 10093 10084 10109 10100
subst 10086 10093 10087 10101 10110
subst 10086 10087 9429 10092 10111
* 127 3607
* 266 10068
= 10114 3607
refl 10113
law 10116
subst 10115 3607 4219 10077 10117
* 9445 1
* 266 10074
= 10119 10120
spec 10106 266 10107
spec 10121 1 10122
subst 10083 10113 10084 10118 10123
subst 10083 10084 9429 10112 10124
refl 10066
law 10126
subst 10082 10065 9429 10125 10127
subst 10070 10071 9560 10080 10128
* 9556 1
+ 10119 10074
= 10130 10131
* 9715 1
* 9484 1
+ 10134 59
= 10133 10135
all 10136
spec 80 9428 1780
spec 10137 266 10138
spec 10132 1 10139
subst 10064 10066 9560 10129 10140
refl 10061
law 10142
subst 10063 10056 9560 10141 10143
+ 1 10058
= 10059 10145
spec 56 1 1780
refl 10057
law 10148
subst 10146 55 1 10147 10149
subst 10060 10061 9561 10144 10150
* 9557 1
+ 55 10130
= 10152 10153
spec 9765 9552 9766
spec 10154 1 10155
subst 10055 10057 9561 10151 10156
= 9420 64
subst 10158 8347 9553 9798 9423
subst 10052 10053 9561 10157 10159
refl 10049
law 10161
subst 10051 9171 9561 10160 10162
+ 1 9420
= 9426 10164
= 9417 1
= 9417 9549
= 9416 1
= 9416 70
refl 9410
law 10170
subst 10169 8347 9553 9798 10171
subst 10168 9587 9440 9632 10172
refl 9411
law 10174
subst 10167 9410 9440 10173 10175
subst 10166 9468 9433 9506 10176
+ 9411 9171
refl 10178
law 10179
subst 10165 9411 9433 10177 10180
subst 9427 10049 9814 10163 10181
subst 9427 9814 9436 10048 10182
subst 9427 9436 9404 9813 10183
subst 9419 9171 17 9425 10184
subst 9409 9411 400 9415 10185
mp 9405 9406 10186
intro 10187
mp 9402 1780 10188
intro 10189
gen 10190
mp 9396 1780 10191
intro 10192
dne 10193
mp 9393 1780 10194
intro 10195
gen 10196
mp 669 9388 10197
intro 10198
dne 10199
mp 1041 9382 10200
intro 10201
intro 10202
intro 10203
gen 10204
gen 10205
gen 10206
gen 10207
gen 10208
mp 1051 9375 10209
intro 10210
+ 4081 17
* 427 10212
+ 112 10213
= 10214 1
* 1 360
* 17 112
* 1 10217
* 112 112
* 17 10219
* 1 10220
+ 17 10217
+ 5 10222
+ 10221 10223
+ 10218 10224
+ 10216 10225
+ 64 10226
* 5 10212
+ 10228 112
* 10229 425
+ 10230 17
= 1 10231
= 10231 1
+ 10221 10222
+ 10218 10234
+ 10216 10235
+ 64 10236
+ 10237 5
* 5 6691
* 112 127
* 5 10240
* 127 127
* 112 10242
* 5 10243
+ 112 10240
+ 10244 10245
+ 10241 10246
+ 10239 10247
+ 1307 10248
+ 10249 17
= 10250 1
+ 10236 5
+ 64 10252
+ 10248 17
+ 1307 10254
+ 1307 1
= 10255 10256
= 10254 1
+ 10235 5
+ 10216 10259
+ 10247 17
+ 10239 10261
+ 10239 1
= 10262 10263
= 10261 1
+ 10234 5
+ 10218 10266
+ 10246 17
+ 10241 10268
+ 10241 1
= 10269 10270
= 10268 1
+ 10222 5
+ 10221 10273
+ 10245 17
+ 10244 10275
+ 10244 1
= 10276 10277
= 10275 1
+ 5 10217
+ 17 10280
+ 112 25
+ 17 113
= 10282 10283
spec 4529 5 4530
spec 10284 10217 10285
+ 10217 5
+ 17 10287
+ 10240 17
+ 112 10289
= 10290 113
+ 10240 1
+ 1 10240
= 10292 10293
spec 15 10217 1780
spec 10294 5 10295
refl 10288
law 10297
subst 10291 10287 10280 10296 10298
+ 10245 1
+ 112 10292
= 10300 10301
spec 4548 10217 4549
spec 10302 5 10303
subst 10279 10288 10281 10299 10304
subst 10279 10281 10223 10286 10305
refl 10274
law 10307
subst 10278 10273 10223 10306 10308
+ 10246 1
+ 10244 10300
= 10310 10311
* 266 266
* 127 10313
* 17 10314
+ 10315 5
+ 10316 1
+ 10315 8
= 10317 10318
all 10319
spec 23 10221 1780
spec 10320 10222 10321
spec 10312 5 10322
subst 10272 10274 10224 10309 10323
refl 10267
law 10325
subst 10271 10266 10224 10324 10326
+ 10247 1
+ 10241 10310
= 10328 10329
* 17 9428
+ 10331 5
+ 10332 1
+ 10331 8
= 10333 10334
all 10335
spec 23 10218 1780
spec 10336 10234 10337
spec 10330 5 10338
subst 10265 10267 10225 10327 10339
refl 10260
law 10341
subst 10264 10259 10225 10340 10342
+ 10248 1
+ 10239 10328
= 10344 10345
* 17 1219
+ 10347 5
+ 10348 1
+ 10347 8
= 10349 10350
all 10351
spec 23 10216 1780
spec 10352 10235 10353
spec 10346 5 10354
subst 10258 10260 10226 10343 10355
refl 10253
law 10357
subst 10257 10252 10226 10356 10358
+ 10249 1
+ 1307 10344
= 10360 10361
+ 10287 1
+ 10217 8
= 10363 10364
all 10365
spec 23 64 1780
spec 10366 10236 10367
spec 10362 5 10368
subst 10251 10253 10227 10359 10369
= 10231 42
= 10230 1
+ 10218 17
+ 64 10373
* 10374 4465
+ 10241 112
+ 1307 10376
* 10377 4521
= 10378 1
+ 64 10216
+ 10380 10235
+ 1307 10239
+ 10382 1
+ 1307 10263
= 10383 10384
spec 10366 10216 10367
spec 10385 10235 10386
* 64 4465
* 10373 4465
+ 10388 10389
* 1307 4521
* 10376 4521
+ 10391 10392
= 10393 1
+ 10380 10389
+ 10382 10392
= 10396 10383
= 10392 1
+ 10218 10221
+ 10399 10222
+ 10241 10244
+ 10401 1
+ 10241 10277
= 10402 10403
spec 10336 10221 10337
spec 10404 10222 10405
* 10218 4465
* 17 4465
+ 10407 10408
* 10241 4521
* 112 4521
+ 10410 10411
= 10412 1
+ 10399 10408
+ 10401 10411
= 10415 10402
= 10411 1
+ 9600 10217
* 112 51
+ 10419 10240
= 10420 10293
spec 53 17 1780
refl 10418
law 10423
subst 10421 9600 17 10422 10424
* 112 223
+ 10419 884
= 10426 10427
* 127 8
+ 3691 3602
= 10429 10430
all 10431
spec 74 17 1780
spec 10432 51 10433
spec 10428 112 10434
subst 10417 10418 10222 10425 10435
refl 10414
law 10437
subst 10416 10408 10222 10436 10438
+ 1 10411
= 10412 10440
= 10410 1
* 10218 51
* 10218 112
+ 10443 10444
* 10241 51
* 10241 127
+ 10446 10447
= 10448 1
+ 10218 10444
+ 10241 10447
= 10451 10270
= 10447 1
* 10217 112
* 1 10454
* 10240 127
* 5 10456
= 10457 59
* 10240 1
* 112 3602
= 10459 10460
all 4407
spec 86 17 1780
spec 10462 112 10463
spec 10461 112 10464
refl 10455
law 10466
subst 10458 10454 10220 10465 10467
* 10241 1
* 5 10459
= 10469 10470
spec 85 10217 4393
spec 10471 112 10472
subst 10453 10455 10221 10468 10473
refl 10450
law 10475
subst 10452 10444 10221 10474 10476
+ 1 10447
= 10448 10478
spec 53 10218 1780
refl 10445
law 10481
subst 10479 10443 10218 10480 10482
subst 10449 10450 10399 10477 10483
* 10241 223
+ 10446 10469
= 10485 10486
* 10331 8
* 10331 5
* 10331 1
+ 10489 10490
= 10488 10491
all 10492
spec 74 10218 1780
spec 10493 51 10494
spec 10487 112 10495
subst 10442 10445 10399 10484 10496
refl 10409
law 10498
subst 10441 10407 10399 10497 10499
subst 10413 10414 10400 10439 10500
* 10376 1
+ 10469 884
= 10502 10503
* 10332 1
+ 10490 59
= 10505 10506
all 10507
spec 80 10218 1780
spec 10508 17 10509
spec 10504 4465 10510
subst 10398 10409 10400 10501 10511
subst 10398 10400 10235 10406 10512
refl 10395
law 10514
subst 10397 10389 10235 10513 10515
+ 1 10392
= 10393 10517
= 10391 1
* 64 51
* 64 112
+ 10520 10521
* 1307 51
* 1307 127
+ 10523 10524
= 10525 1
+ 64 10521
+ 1307 10524
= 10528 10256
* 1307 1
* 5 70
= 10530 10531
spec 85 5 4393
spec 10532 112 10533
refl 10527
law 10535
subst 10529 10521 10216 10534 10536
+ 1 10524
= 10525 10538
spec 53 64 1780
refl 10522
law 10541
subst 10539 10520 64 10540 10542
subst 10526 10527 10380 10537 10543
* 1307 223
+ 10523 10530
= 10545 10546
* 10217 8
* 10217 5
* 10217 1
+ 10549 10550
= 10548 10551
all 10552
spec 74 64 1780
spec 10553 51 10554
spec 10547 112 10555
subst 10519 10522 10380 10544 10556
refl 10390
law 10558
subst 10518 10388 10380 10557 10559
subst 10394 10395 10381 10516 10560
* 10377 1
+ 10530 10502
= 10562 10563
* 10287 1
+ 10550 59
= 10565 10566
all 10567
spec 80 64 1780
spec 10568 10373 10569
spec 10564 4465 10570
subst 10379 10390 10381 10561 10571
subst 10379 10381 10237 10387 10572
* 10374 334
* 10377 425
= 10575 10562
= 425 1
spec 9991 51 9992
= 1 4533
= 4533 1
= 9776 193
add0 112
law 10582
refl 4500
law 10584
subst 10581 4207 112 10583 10585
addS 112 0
law 10587
subst 10580 4500 334 10586 10588
refl 4496
law 10590
subst 10579 4496 334 10589 10591
subst 10577 4496 4465 10578 10592
refl 10574
law 10594
subst 10576 334 4465 10593 10595
* 1 425
= 10230 10597
= 10229 1
+ 64 10218
+ 10600 17
+ 1307 10241
+ 10602 1
+ 1307 10270
= 10603 10604
spec 10366 10218 10367
spec 10605 17 10606
= 10229 4492
= 10228 1
* 1 10280
* 5 25
+ 1307 59
= 10611 10612
spec 73 5 9650
spec 10613 10217 10614
= 10228 59
= 10212 1
= 10212 42
spec 4398 17 4399
refl 1020
law 10620
subst 10618 934 10217 10619 10621
subst 10617 10287 10280 10296 10622
refl 1023
law 10624
subst 10616 1020 10280 10623 10625
subst 10609 10610 10600 10615 10626
refl 1024
law 10628
subst 10608 1023 10600 10627 10629
subst 10599 10601 10374 10607 10630
refl 1025
law 10632
subst 10598 1024 10374 10631 10633
subst 10372 10574 10375 10596 10634
subst 10372 10375 10237 10573 10635
refl 1026
law 10637
subst 10371 1025 10237 10636 10638
subst 10233 10238 10227 10370 10639
subst 10232 1026 10227 10640 10638
+ 10221 10280
+ 10218 10642
+ 10216 10643
+ 64 10644
+ 17 10645
+ 17 10240
+ 10244 10647
+ 10241 10648
+ 10239 10649
+ 1307 10650
+ 112 10651
= 10652 1
+ 17 10644
+ 64 10654
+ 112 10650
+ 1307 10656
= 10657 10256
= 10656 1
+ 17 10643
+ 10216 10660
+ 112 10649
+ 10239 10662
= 10663 10263
= 10662 1
+ 17 10642
+ 10218 10666
+ 112 10648
+ 10241 10668
= 10669 10270
= 10668 1
+ 10221 10281
+ 112 10647
+ 10244 10673
= 10674 10277
refl 10672
law 10676
subst 10675 10281 10223 10286 10677
+ 112 10277
+ 10244 113
= 10679 10680
spec 4529 10221 4530
spec 10681 10280 10682
subst 10671 10672 10224 10678 10683
refl 10667
law 10685
subst 10670 10666 10224 10684 10686
+ 112 10270
+ 10241 113
= 10688 10689
spec 4529 10218 4530
spec 10690 10642 10691
subst 10665 10667 10225 10687 10692
refl 10661
law 10694
subst 10664 10660 10225 10693 10695
+ 112 10263
+ 10239 113
= 10697 10698
spec 4529 10216 4530
spec 10699 10643 10700
subst 10659 10661 10226 10696 10701
refl 10655
law 10703
subst 10658 10654 10226 10702 10704
+ 112 10256
+ 1307 113
= 10706 10707
spec 4529 64 4530
spec 10708 10644 10709
subst 10653 10655 10227 10705 10710
= 10214 113
= 10213 1
+ 1 800
+ 51 10714
* 10715 10280
+ 5 457
+ 51 10717
* 10718 10647
= 10719 1
+ 10216 10399
+ 64 10721
+ 10280 10722
+ 10239 10401
+ 1307 10724
+ 10647 10725
= 10726 1
+ 10221 10217
+ 10218 10728
+ 10216 10729
+ 64 10730
+ 5 10731
+ 10244 10240
+ 10241 10733
+ 10239 10734
+ 1307 10735
+ 17 10736
= 10737 1
+ 5 10730
+ 64 10739
+ 17 10735
+ 1307 10741
= 10742 10256
= 10741 1
+ 5 10729
+ 10216 10745
+ 17 10734
+ 10239 10747
= 10748 10263
= 10747 1
+ 5 10728
+ 10218 10751
+ 17 10733
+ 10241 10753
= 10754 10270
+ 17 10277
+ 10244 25
= 10756 10757
spec 9845 10221 9846
spec 10758 10217 10759
refl 10752
law 10761
subst 10755 10751 10642 10760 10762
+ 17 10270
+ 10241 25
= 10764 10765
spec 9845 10218 9846
spec 10766 10728 10767
subst 10750 10752 10643 10763 10768
refl 10746
law 10770
subst 10749 10745 10643 10769 10771
+ 17 10263
+ 10239 25
= 10773 10774
spec 9845 10216 9846
spec 10775 10729 10776
subst 10744 10746 10644 10772 10777
refl 10740
law 10779
subst 10743 10739 10644 10778 10780
+ 17 10256
+ 1307 25
= 10782 10783
spec 9845 64 9846
spec 10784 10730 10785
subst 10738 10740 10645 10781 10786
+ 10217 10722
+ 5 10788
+ 10240 10725
+ 17 10790
= 10791 25
= 10790 1
+ 10217 10721
+ 64 10794
+ 10240 10724
+ 1307 10796
= 10797 10256
= 10796 1
+ 10217 10399
+ 10216 10800
+ 10240 10401
+ 10239 10802
= 10803 10263
= 10802 1
+ 10217 10221
+ 10218 10806
+ 10240 10244
+ 10241 10808
= 10809 10270
spec 10294 10221 10295
refl 10807
law 10812
subst 10810 10806 10728 10811 10813
+ 10240 10270
+ 10241 10292
= 10815 10816
+ 9428 8
+ 9428 1
+ 5 10819
= 10818 10820
all 10821
spec 34 10217 1780
spec 10822 10218 10823
spec 10817 10221 10824
subst 10805 10807 10729 10814 10825
refl 10801
law 10827
subst 10804 10800 10729 10826 10828
+ 10240 10263
+ 10239 10292
= 10830 10831
spec 10822 10216 10823
spec 10832 10399 10833
subst 10799 10801 10730 10829 10834
refl 10795
law 10836
subst 10798 10794 10730 10835 10837
+ 10240 10256
+ 1307 10292
= 10839 10840
spec 10822 64 10823
spec 10841 10721 10842
subst 10793 10795 10731 10838 10843
refl 10789
law 10845
subst 10792 10788 10731 10844 10846
+ 10647 1
+ 17 10292
= 10848 10849
spec 9502 10217 9503
spec 10850 10722 10851
subst 10727 10789 10732 10847 10852
subst 10727 10732 10645 10787 10853
* 51 10280
* 10714 10280
+ 10855 10856
* 51 10647
* 10717 10647
+ 10858 10859
= 10860 1
+ 10280 10856
+ 10647 10859
= 10863 10848
= 10859 1
+ 10216 10221
+ 10600 10866
+ 10239 10244
+ 10602 10868
= 10869 1
+ 10218 10866
+ 64 10871
+ 10241 10868
+ 1307 10873
= 10874 10256
+ 10241 10263
+ 10239 10270
= 10876 10877
+ 10331 1
+ 5 10879
= 10334 10880
all 10881
spec 34 10218 1780
spec 10882 10216 10883
spec 10878 10221 10884
refl 10872
law 10886
subst 10875 10871 10721 10885 10887
spec 10605 10866 10606
subst 10870 10872 10722 10888 10889
* 800 10280
+ 10610 10891
* 5 10647
* 457 10647
+ 10893 10894
= 10895 1
+ 10600 10891
+ 10602 10894
= 10898 10603
= 10894 1
* 800 5
* 800 10217
+ 10901 10902
* 457 17
* 457 10240
+ 10904 10905
= 10906 1
+ 10216 10902
+ 10239 10905
= 10909 10263
= 10905 1
* 112 10217
* 1 10912
* 127 10240
* 5 10914
= 10915 59
= 10914 1
* 934 112
* 4081 127
= 10919 4397
refl 10918
law 10921
subst 10920 934 10217 10619 10922
= 1 10919
* 4081 1
* 127 884
= 10925 10926
spec 4412 17 4413
spec 10927 112 10928
subst 10924 10918 10912 10929 10922
subst 10917 10918 10454 10923 10930
subst 10917 10454 10220 10465 10931
refl 10913
law 10933
subst 10916 10912 10220 10932 10934
spec 4392 10217 4394
subst 10911 10913 10221 10935 10936
refl 10908
law 10938
subst 10910 10902 10221 10937 10939
+ 1 10905
= 10906 10941
= 10904 1
* 1 148
* 5 146
= 10945 59
spec 4398 5 4399
refl 10944
law 10948
subst 10946 148 360 10947 10949
spec 4392 5 4394
subst 10943 10944 10216 10950 10951
refl 10903
law 10953
subst 10942 10901 10216 10952 10954
subst 10907 10908 10866 10940 10955
* 457 25
+ 10904 4390
= 10957 10958
* 6265 8
* 6265 5
* 6265 1
+ 10961 10962
= 10960 10963
all 10964
spec 74 800 1780
spec 10965 5 10966
spec 10959 10217 10967
subst 10900 10903 10866 10956 10968
refl 10897
law 10970
subst 10899 10891 10866 10969 10971
+ 1 10894
= 10895 10973
refl 10892
law 10975
subst 10974 10610 10600 10615 10976
subst 10896 10897 10867 10972 10977
* 10717 1
+ 59 4390
= 10979 10980
spec 79 800 9676
spec 10981 10280 10982
subst 10865 10892 10867 10978 10983
subst 10865 10867 10722 10890 10984
refl 10862
law 10986
subst 10864 10856 10722 10985 10987
+ 1 10859
= 10860 10989
= 10858 1
* 51 10217
+ 232 10992
* 51 10240
+ 6865 10994
= 10995 1
+ 5 10992
+ 17 10994
= 10998 25
spec 56 10217 1780
refl 10997
law 11001
subst 10999 10992 10217 11000 11002
+ 1 10994
= 10995 11004
spec 56 5 1780
refl 10993
law 11007
subst 11005 232 5 11006 11008
subst 10996 10997 10280 11003 11009
* 51 25
+ 6865 55
= 11011 11012
* 51 8
+ 232 55
= 11014 11015
all 11016
spec 74 51 1780
spec 11017 5 11018
spec 11013 10217 11019
subst 10991 10993 10280 11010 11020
refl 10857
law 11022
subst 10990 10855 10280 11021 11023
subst 10861 10862 10723 10988 11024
* 10718 1
+ 55 10979
= 11026 11027
spec 9765 10714 9766
spec 11028 10280 11029
subst 10720 10857 10723 11025 11030
subst 10720 10723 10645 10854 11031
* 10715 1020
* 10718 10212
= 11034 11026
refl 11033
law 11036
subst 11035 1020 10280 10623 11037
* 1 10212
= 10213 11039
= 427 1
+ 10714 51
+ 10717 51
= 11043 1
+ 51 800
+ 1 11045
+ 5 223
+ 51 8
= 11047 11048
spec 34 1 1780
spec 33 51 11050
spec 11049 800 11051
+ 800 51
+ 1 11053
+ 457 51
+ 5 11055
= 11056 8
+ 1 457
= 6260 11058
spec 15 800 1780
spec 11059 51 11060
refl 11054
law 11062
subst 11057 11053 11045 11061 11063
+ 10717 1
+ 5 6260
= 11065 11066
spec 22 800 9545
spec 11067 51 11068
subst 11044 11054 11046 11064 11069
subst 11044 11046 10715 11052 11070
s 10714
= 1 11043
+ 10714 0
s 11074
+ 10717 0
s 11076
= 11077 193
add0 10714
law 11079
refl 11075
law 11081
subst 11078 11074 10714 11080 11082
addS 10714 0
law 11084
subst 11044 11075 11072 11083 11085
refl 11042
law 11087
subst 11073 11042 11072 11086 11088
= 427 193
= 426 1
* 4465 1
* 4521 5
= 11093 1
+ 55 884
+ 232 3691
= 11096 1
+ 1 884
+ 5 3691
= 11099 8
refl 11098
law 11101
subst 11100 884 800 4400 11102
+ 1 3691
= 11096 11104
refl 11095
law 11106
subst 11105 55 1 10147 11107
subst 11097 11098 10714 11103 11108
* 4521 1
+ 55 3602
= 11110 11111
spec 9765 112 9766
spec 11112 1 11113
subst 11094 11095 10714 11109 11114
= 426 64
refl 618
law 11117
subst 11116 334 4465 10593 11118
subst 11091 11092 10714 11115 11119
refl 1019
law 11121
subst 11090 618 10714 11120 11122
subst 11041 11072 11042 11089 11123
subst 11041 11042 10715 11071 11124
refl 1021
law 11126
subst 11040 1019 10715 11125 11127
subst 10713 11033 10716 11038 11128
subst 10713 10716 10645 11032 11129
refl 1022
law 11131
subst 10712 1021 10645 11130 11132
subst 10215 10646 10227 10711 11133
subst 10215 10227 1026 10641 11134
gen 11135
gen 11136
gen 11137
gen 11138
mp 1031 10211 11139
intro 11140
imp 1000 8964
all 11142
imp 11143 89
all 11144
imp 11145 89
imp 204 11146
all 11147
spec 11147 1 1780
spec 92 1 1780
mp 92 11149 11150
intro 11151
imp 630 8964
all 11153
imp 11154 89
all 11155
imp 11156 89
imp 219 11157
imp 11147 11158
all 11159
= 7 0
imp 11161 89
all 11162
imp 11163 89
imp 11164 1009
all 11165
imp 11166 89
all 11167
imp 11168 89
imp 97 11169
ind 11147
* 6 112
s 11172
* 11173 1
* 252 0
s 11175
= 11174 11176
imp 11177 89
all 11178
imp 11179 89
imp 11164 11180
all 11181
spec 11167 0 1780
imp 97 186
imp 250 11184
spec 2361 0 2362
spec 11185 1 11186
mp 11164 11187 1780
mp 97 11188 5284
mp 180 2352 11189
intro 11190
dne 11191
intro 11192
gen 11193
mp 11182 11183 11194
intro 11195
intro 11196
mp 11170 11171 11197
spec 8900 5 8901
mp 102 11199 8903
mp 219 11200 1780
mp 204 1780 11201
= 7 425
imp 11203 89
all 11204
imp 11205 89
* 8378 17
s 11207
= 8974 11208
imp 11209 89
all 11210
imp 11211 89
imp 11206 11212
all 11213
imp 11214 89
all 11215
imp 11216 89
* 961 5
= 11218 9172
imp 11219 89
all 11220
imp 11221 89
imp 11222 89
all 11223
= 113 112
imp 11225 89
all 11226
imp 11227 89
* 1071 5
= 11229 9184
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
all 11234
imp 11235 89
imp 1465 11236
imp 9114 11237
imp 8376 11238
imp 1639 11239
imp 7954 8426
imp 227 11241
all 11242
* 1148 5
s 9210
= 11244 11245
imp 11246 89
all 11247
imp 11248 89
imp 11249 89
all 11250
imp 11251 89
imp 219 11252
imp 8507 11253
imp 11243 11254
imp 8422 11255
all 11256
= 59 405
imp 11258 89
all 11259
imp 11260 89
imp 564 11261
imp 227 11262
all 11263
* 1180 5
* 7679 1
s 11266
= 11265 11267
imp 11268 89
all 11269
imp 11270 89
imp 11271 89
all 11272
imp 11273 89
imp 219 11274
imp 956 11275
imp 11264 11276
imp 2579 11277
all 11278
all 11279
spec 977 112 1780
spec 11280 17 11281
spec 11257 17 11282
spec 11240 5 11283
mp 945 11284 1780
mp 952 11285 1780
spec 92 17 1780
mp 11228 11286 11287
mp 1201 11288 1780
= 7 533
imp 11290 89
all 11291
imp 11292 89
* 9315 17
s 11294
= 9343 11295
imp 11296 89
all 11297
imp 11298 89
imp 11293 11299
all 11300
imp 11301 89
all 11302
imp 11303 89
= 7 750
imp 11305 89
all 11306
imp 11307 89
* 8650 1
* 8681 17
s 11310
= 11309 11311
imp 11312 89
all 11313
imp 11314 89
imp 11308 11315
all 11316
imp 11317 89
all 11318
imp 11319 89
* 127 11295
+ 11321 17
* 9315 11322
s 11323
= 9343 11324
imp 11325 89
all 11326
imp 11327 89
imp 11293 11328
all 11329
* 17 9172
+ 11331 1
spec 11318 11332 1780
* 1180 1
= 11334 5
imp 11335 89
all 11336
imp 11337 89
s 9420
* 9028 11339
* 112 11339
+ 11341 5
* 8378 11342
s 11343
= 1 11324
* 9315 1
s 11346
* 127 11347
+ 11348 1
* 9315 11349
s 11350
* 9317 11347
= 11351 11352
* 8681 1
s 11354
* 5 11355
+ 11356 1
* 8681 11357
s 11358
* 8681 5
s 11360
* 11361 11355
= 11359 11362
all 11363
spec 988 8378 1780
spec 11364 112 11365
spec 11353 5 11366
refl 11344
law 11368
subst 11345 11344 11340 11367 11369
imp 5588 89
* 9317 11295
= 9343 11372
imp 11373 89
all 11374
imp 11375 89
* 8681 266
s 11377
= 11334 11378
imp 11379 89
all 11380
imp 11381 89
* 11378 5
= 11334 11383
imp 11384 89
all 11385
imp 11386 89
imp 11382 11387
= 9267 17
imp 11389 89
all 11390
imp 11391 89
= 9267 69
imp 11393 89
all 11394
imp 11395 89
imp 11392 11396
all 11397
* 193 400
s 11399
spec 895 11400 1780
spec 11398 9028 11401
spec 11388 11339 11402
= 11309 11378
imp 11404 89
all 11405
imp 11406 89
imp 1694 11407
spec 11408 1 1780
spec 210 1 1780
spec 209 127 11410
spec 898 1 1780
spec 897 127 11412
mp 11293 11413 1780
mp 3290 11411 11414
mp 11371 11415 1780
mp 1379 11409 11416
mp 9347 11403 11417
mp 11376 1780 11418
intro 11419
* 8681 112
s 11421
* 11378 11422
= 11309 11423
imp 11424 89
all 11425
imp 11426 89
subst 3577 1 127 1780 3579
* 750 405
s 11429
* 11430 1
= 11431 5
imp 11432 89
all 11433
imp 11434 89
* 11339 9028
= 1 11372
* 9317 1
* 1 9317
= 11438 11439
spec 66 9028 1780
spec 11440 11339 11441
refl 11340
law 11443
subst 11437 11340 11436 11442 11444
* 7649 1
= 11446 11295
imp 11447 89
all 11448
imp 11449 89
= 11431 11422
imp 11451 89
all 11452
imp 11453 89
* 11422 5
= 11431 11455
imp 11456 89
all 11457
imp 11458 89
imp 11454 11459
* 2596 513
s 11461
* 11462 1
= 11463 17
imp 11464 89
all 11465
imp 11466 89
= 11463 69
imp 11468 89
all 11469
imp 11470 89
imp 11467 11471
all 11472
spec 895 7620 1780
spec 11473 11339 11474
spec 11460 9028 11475
* 7620 17
= 11477 11339
spec 11448 17 1780
mp 11478 11479 1780
intro 11480
mp 11450 11476 11481
subst 11435 11436 11340 11445 11482
subst 11427 127 1 11428 11483
mp 11376 1780 11484
intro 11485
mp 11371 11420 11486
intro 11487
dne 11488
subst 11338 11340 11344 11370 11489
intro 11490
gen 11491
mp 11330 11333 11492
intro 11493
mp 11320 1780 11494
intro 11495
gen 11496
mp 11221 1780 11497
intro 11498
dne 11499
mp 11304 1780 11500
intro 11501
gen 11502
mp 11224 11289 11503
intro 11504
dne 11505
mp 11217 1780 11506
intro 11507
gen 11508
mp 11145 11202 11509
intro 11510
dne 11511
intro 11512
intro 11513
gen 11514
mp 11160 11198 11515
mp 11148 11152 11516
intro 11517
intro 11518
gen 11519
gen 11520
mp 1018 11141 11521
intro 11522
s 148
* 17 11524
+ 11525 5
* 112 11526
s 11527
= 11528 1
* 17 17
* 5 11530
* 1 11531
+ 5171 1307
+ 11532 11533
+ 51 11534
s 934
* 11536 11524
= 1 11537
= 11537 1
+ 51 1307
+ 51 5171
* 11540 11541
+ 51 10217
+ 51 360
* 11543 11544
= 11545 1
+ 11532 1307
+ 11541 11547
* 5 10220
+ 11549 10217
+ 11544 11550
= 11551 1
+ 5171 11547
+ 51 11553
+ 360 11550
+ 51 11555
= 11556 223
+ 11549 1
+ 360 11558
+ 360 1
+ 11549 11560
= 11559 11561
+ 6691 8
+ 6691 1
+ 5 11564
= 11563 11565
all 11566
spec 34 5171 1780
spec 11567 11532 11568
spec 11562 1307 11569
refl 11554
law 11571
subst 11557 11553 11534 11570 11572
+ 11544 1
+ 51 11560
= 11574 11575
+ 9761 1
= 11577 11048
all 11578
spec 23 51 1780
spec 11579 5171 11580
spec 11576 11547 11581
subst 11552 11554 11535 11573 11582
* 51 11541
* 1307 11541
+ 11584 11585
* 51 11544
* 10217 11544
+ 11587 11588
= 11589 1
+ 11541 11585
+ 11544 11588
= 11592 11574
= 11588 1
+ 1307 11532
+ 10217 1
+ 1 10217
= 11596 11597
spec 15 1307 1780
spec 11598 11532 11599
* 1307 5171
+ 10523 11601
* 10217 51
* 10217 360
+ 11603 11604
= 11605 1
+ 1307 11601
+ 10217 11604
= 11608 11596
= 11604 1
* 1 11530
* 5 11611
* 5 10219
* 17 11613
= 11614 1
* 64 11530
spec 10532 11530 10533
* 59 11530
* 69 10219
* 1 10219
= 11619 11620
= 70 5171
spec 66 5 1780
spec 11622 1 11623
refl 11618
law 11625
subst 11621 59 64 11624 11626
= 1 11619
* 148 1
* 112 59
= 11629 11630
all 11631
spec 86 5 1780
spec 11632 1 11633
spec 84 11530 11634
subst 11628 11618 11612 11635 11626
subst 11615 11618 11616 11627 11636
subst 11615 11616 11532 11617 11637
* 17 5171
* 5 11639
* 112 360
* 17 11641
= 11642 70
= 11641 1
* 5171 17
* 360 1
* 5 884
= 11646 11647
spec 85 17 4393
spec 11648 17 11649
* 70 17
* 148 112
= 11652 800
= 884 800
spec 66 17 1780
spec 11654 1 11655
refl 11651
law 11657
subst 11653 70 5171 11656 11658
= 1 11652
spec 10462 1 10463
spec 11631 17 11661
subst 11660 11651 11639 11662 11658
subst 11644 11651 11645 11659 11663
subst 11644 11645 11611 11650 11664
refl 11640
law 11666
subst 11643 11639 11611 11665 11667
* 17 884
= 10550 11669
spec 11632 17 11633
spec 11670 5171 11671
subst 11610 11640 11612 11668 11672
subst 11610 11612 11532 11638 11673
refl 11607
law 11675
subst 11609 11601 11532 11674 11676
+ 1 11604
= 11605 11678
spec 53 1307 1780
refl 11602
law 11681
subst 11679 10523 1307 11680 11682
subst 11606 11607 11595 11677 11683
* 10217 223
+ 11603 10550
= 11685 11686
* 10240 8
* 10240 5
+ 11689 10459
= 11688 11690
all 11691
spec 74 1307 1780
spec 11692 51 11693
spec 11687 5171 11694
subst 11594 11602 11595 11684 11695
subst 11594 11595 11547 11600 11696
refl 11591
law 11698
subst 11593 11585 11547 11697 11699
+ 1 11588
= 11589 11701
= 11587 1
* 51 51
* 51 5171
+ 11704 11705
* 51 360
+ 11704 11707
= 11708 1
+ 51 11705
+ 51 11707
= 11711 223
spec 56 5171 1780
refl 11710
law 11714
subst 11712 11705 5171 11713 11715
+ 1 11707
= 11708 11717
spec 56 51 1780
refl 11706
law 11720
subst 11718 11704 51 11719 11721
subst 11709 11710 11541 11716 11722
* 51 223
+ 11704 55
= 11724 11725
spec 11017 51 11018
spec 11726 5171 11727
subst 11703 11706 11541 11723 11728
refl 11586
law 11730
subst 11702 11584 11541 11729 11731
subst 11590 11591 11548 11700 11732
* 11543 1
+ 55 10550
= 11734 11735
spec 9765 1307 9766
spec 11736 11541 11737
subst 11546 11586 11548 11733 11738
subst 11546 11548 11535 11583 11739
* 11540 979
* 11543 11524
= 11742 11734
= 11524 1
+ 5171 51
+ 1 360
= 11560 11746
spec 15 5171 1780
spec 11747 51 11748
s 5171
+ 360 51
= 1 11751
= 11751 1
+ 5171 0
s 11754
+ 360 0
s 11756
= 11757 193
add0 5171
law 11759
refl 11755
law 11761
subst 11758 11754 5171 11760 11762
addS 5171 0
law 11764
subst 11753 11755 11750 11763 11765
refl 11745
law 11767
subst 11752 11745 11750 11766 11768
= 11524 193
refl 979
law 11771
subst 11770 70 5171 11656 11772
subst 11744 11750 11745 11769 11773
subst 11744 11745 11541 11749 11774
refl 11741
law 11776
subst 11743 979 11541 11775 11777
* 1 11524
= 11537 11779
= 11536 1
+ 1307 51
spec 11598 51 11599
s 1307
+ 10217 51
= 1 11785
= 11785 1
+ 1307 0
s 11788
+ 10217 0
s 11790
= 11791 193
add0 1307
law 11793
refl 11789
law 11795
subst 11792 11788 1307 11794 11796
addS 1307 0
law 11798
subst 11787 11789 11784 11797 11799
refl 11782
law 11801
subst 11786 11782 11784 11800 11802
= 11536 193
spec 11654 5 11655
refl 984
law 11806
subst 11804 69 1307 11805 11807
subst 11781 11784 11782 11803 11808
subst 11781 11782 11540 11783 11809
refl 985
law 11811
subst 11780 984 11540 11810 11812
subst 11539 11741 11542 11778 11813
subst 11539 11542 11535 11740 11814
subst 11538 985 11535 11815 11812
+ 11534 51
+ 360 10217
+ 11549 11818
+ 11819 51
= 11820 1
+ 51 11533
+ 11532 11822
+ 11549 223
+ 51 11558
= 11824 11825
* 17 10243
+ 11827 8
+ 11827 1
+ 5 11829
= 11828 11830
all 11831
spec 34 11532 1780
spec 11832 51 11833
spec 11826 11533 11834
+ 11533 51
+ 11532 11836
+ 11818 51
+ 11549 11838
= 11839 11558
= 11838 1
+ 5171 11540
+ 360 223
= 11843 11575
spec 11567 51 11568
spec 11844 1307 11845
+ 5171 11782
+ 360 11785
= 11848 11560
refl 11847
law 11850
subst 11849 11782 11540 11783 11851
+ 11818 1
+ 360 11596
= 11853 11854
+ 6691 5
+ 11856 1
= 11857 11563
all 11858
spec 23 5171 1780
spec 11859 1307 11860
spec 11855 51 11861
subst 11841 11847 11842 11852 11862
subst 11841 11842 11822 11846 11863
refl 11837
law 11865
subst 11840 11836 11822 11864 11866
+ 11819 1
+ 11549 11853
= 11868 11869
+ 11827 5
+ 11871 1
= 11872 11828
all 11873
spec 23 11532 1780
spec 11874 11533 11875
spec 11870 51 11876
subst 11821 11837 11823 11867 11877
subst 11821 11823 11535 11835 11878
s 11534
= 1 11820
+ 11534 0
s 11882
+ 11819 0
s 11884
= 11885 193
add0 11534
law 11887
refl 11883
law 11889
subst 11886 11882 11534 11888 11890
addS 11534 0
law 11892
subst 11821 11883 11880 11891 11893
refl 11817
law 11895
subst 11881 11817 11880 11894 11896
= 11528 193
= 11527 1
* 1 1307
+ 11900 5
+ 1 11901
* 17 11902
* 5 10217
+ 11904 17
+ 5 11905
* 112 11906
= 11907 1
* 17 11901
+ 70 11909
* 112 11905
+ 148 11911
= 11912 1
+ 5171 11909
+ 360 11911
= 11915 11560
= 11911 1
* 17 11900
+ 11918 69
* 112 11904
+ 11920 934
= 11921 1
+ 11532 69
+ 11549 934
= 11924 11558
refl 11923
law 11926
subst 11925 69 1307 11805 11927
+ 1 934
= 11921 11929
= 11920 1
* 17 1307
* 1 11932
* 5 10912
= 11934 59
= 10912 1
* 1307 17
spec 11670 17 11671
* 69 17
= 10918 800
refl 11939
law 11941
subst 11940 69 1307 11805 11942
= 1 10918
* 934 1
* 112 70
= 11945 11946
spec 10462 5 10463
spec 11947 17 11948
subst 11944 11939 11932 11949 11942
subst 11936 11939 11937 11943 11950
subst 11936 11937 11531 11938 11951
refl 11933
law 11953
subst 11935 11932 11531 11952 11954
* 5171 1307
spec 11648 1307 11649
* 70 1307
* 148 10217
= 11959 10218
refl 11958
law 11961
subst 11960 70 5171 11656 11962
= 1 11959
spec 11631 1307 11661
subst 11964 11958 11918 11965 11962
subst 11931 11958 11956 11963 11966
subst 11931 11956 11933 11957 11967
subst 11931 11933 11532 11955 11968
refl 11919
law 11970
subst 11930 11918 11532 11969 11971
subst 11922 11923 11547 11928 11972
+ 11904 1
* 112 11974
+ 11920 884
= 11975 11976
spec 10432 11900 10433
spec 11977 5 11978
subst 11917 11919 11547 11973 11979
refl 11914
law 11981
subst 11916 11909 11547 11980 11982
+ 1 11911
= 11912 11984
refl 11910
law 11986
subst 11985 70 5171 11656 11987
subst 11913 11914 11553 11983 11988
spec 10432 1 10433
spec 9613 11901 11990
subst 11908 11910 11553 11989 11991
subst 11908 11553 11534 11570 11992
= 11527 884
= 11526 1
+ 11901 1
+ 11905 5
= 11997 1
+ 11900 13
+ 11904 8
+ 5 11974
= 12000 12001
* 17 10240
+ 12003 8
+ 12003 1
+ 5 12005
= 12004 12006
all 12007
spec 34 11900 1780
spec 12008 1 12009
spec 12002 5 12010
+ 11900 8
+ 11904 18
= 12013 11974
refl 12012
law 12015
subst 12014 8 13 9803 12016
+ 11905 1
+ 11904 25
= 12018 12019
+ 12003 5
+ 12021 1
= 12022 12004
all 12023
spec 23 11900 1780
spec 12024 5 12025
spec 12020 1 12026
subst 11998 12012 11999 12017 12027
subst 11998 11999 11902 12011 12028
= 11526 13
= 11525 1
* 5 11541
* 17 11544
= 12033 1
+ 5 11900
spec 8937 11900 8938
* 5 5171
+ 9597 12037
* 17 360
+ 9600 12039
= 12040 1
+ 5 12037
+ 17 12039
= 12043 25
= 12039 1
* 64 17
spec 10532 17 10533
* 59 17
* 69 112
= 12049 800
refl 12048
law 12051
subst 12050 59 64 11624 12052
= 1 12049
spec 84 17 11634
subst 12054 12048 12037 12055 12052
subst 12045 12048 12046 12053 12056
subst 12045 12046 11900 12047 12057
refl 12042
law 12059
subst 12044 12037 11900 12058 12060
+ 1 12039
= 12040 12062
refl 12038
law 12064
subst 12063 9597 5 4174 12065
subst 12041 12042 12035 12061 12066
spec 9629 5171 9630
subst 12034 12038 12035 12067 12068
subst 12034 12035 11901 12036 12069
= 11525 70
refl 980
law 12072
subst 12071 979 11541 11775 12073
subst 12031 12032 11901 12070 12074
refl 981
law 12076
subst 12030 980 11901 12075 12077
subst 11995 11996 11902 12029 12078
refl 982
law 12080
subst 11994 981 11902 12079 12081
subst 11899 11903 11534 11993 12082
refl 983
law 12084
subst 11898 982 11534 12083 12085
subst 11529 11880 11817 11897 12086
subst 11529 11817 11535 11879 12087
subst 11529 11535 985 11816 12088
gen 12089
gen 12090
gen 12091
mp 989 11523 12092
intro 12093
* 6966 5
* 7620 1
s 12096
= 12095 12097
imp 12098 89
all 12099
imp 12100 89
imp 12101 89
all 12102
imp 12103 89
= 58 266
imp 12105 89
all 12106
spec 8375 193 1780
spec 488 1 1780
mp 488 12108 12109
imp 1117 186
imp 3099 12111
spec 2361 17 2362
spec 12112 112 12113
+ 193 5
= 12115 17
spec 998 5 1780
+ 6 17
= 12118 1
+ 51 13
+ 168 5
= 1 12121
= 12121 1
+ 4463 5
= 12124 1
+ 51 18
= 12126 223
refl 11048
law 12128
subst 12127 8 13 9803 12129
+ 4463 1
+ 51 25
= 12131 12132
spec 11579 5 11580
spec 12133 1 12134
subst 12125 11048 12120 12130 12135
= 12121 13
= 168 1
+ 5 51
spec 8937 51 8938
= 1 4491
= 4491 1
+ 5 0
s 12143
= 4499 193
add0 5
law 12146
refl 12144
law 12148
subst 12145 12143 5 12147 12149
addS 5 0
law 12151
subst 12142 12144 6 12150 12152
refl 12139
law 12154
subst 12141 12139 6 12153 12155
subst 12138 12139 9761 12140 12156
refl 7
law 12158
subst 12137 6 9761 12157 12159
subst 12123 11577 12120 12136 12160
subst 12122 7 12120 12161 12159
+ 223 5
spec 11579 1 11580
spec 11578 5 12164
= 12118 42
= 6 1
+ 1 51
spec 15 1 1780
spec 14 51 12169
= 1 12139
= 12139 1
+ 1 0
s 12173
= 12144 193
add0 1
law 12176
refl 12174
law 12178
subst 12175 12173 1 12177 12179
addS 1 0
law 12181
subst 12172 12174 193 12180 12182
refl 12168
law 12184
subst 12171 12168 193 12183 12185
subst 12167 12168 223 12170 12186
refl 12115
law 12188
subst 12166 193 223 12187 12189
subst 12119 12163 12120 12165 12190
subst 12119 12120 7 12162 12191
subst 12119 7 17 1780 12192
mp 12116 12117 12193
intro 12194
mp 1000 12114 12195
mp 2279 12196 1780
mp 1465 12110 12197
* 8528 5
s 11446
= 12199 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
all 12205
imp 12206 89
* 6966 1
* 6965 6965
* 6965 12209
s 12210
= 12208 12211
imp 12212 89
all 12213
= 223 6965
imp 12215 89
all 12216
imp 12217 89
spec 932 957 1780
= 223 426
imp 12220 89
all 12221
imp 12222 89
imp 227 12223
imp 9118 12224
spec 818 168 1780
spec 12225 266 12226
mp 6117 12227 9149
mp 8422 12228 1780
mp 12218 12219 12229
* 533 405
s 12231
* 12232 5
s 11431
= 12233 12234
imp 12235 89
all 12236
imp 12237 89
imp 12238 89
all 12239
imp 12240 89
* 425 17
* 425 8527
* 12242 12243
+ 12244 5
* 8528 12245
= 12246 12200
imp 12247 89
all 12248
imp 12249 89
* 334 6965
* 3758 12251
+ 12252 1
spec 12239 12253 1780
* 6966 12253
* 7620 12252
s 12256
= 12255 12257
spec 12248 12252 1780
= 12246 1
* 6966 12252
+ 12261 12208
* 8528 12244
+ 12263 12199
= 12264 1
+ 12261 12211
* 8527 8527
* 8527 12267
s 12268
+ 12263 12269
= 12270 1
* 1070 12252
s 12272
+ 12261 12273
* 7533 12244
s 12275
+ 12263 12276
= 12277 1
+ 6966 1070
* 12279 12252
s 12280
+ 8528 7533
* 12282 12244
s 12283
* 1 12244
s 12285
= 12284 12286
= 1 7649
= 7649 1
+ 334 168
* 12290 400
s 12291
+ 425 334
* 12293 314
s 12294
= 12295 1
+ 6965 1070
s 12297
= 1 12282
+ 8528 1
+ 8527 1
s 12301
= 12300 12302
spec 11 6965 1780
spec 12303 1070 12304
refl 12279
law 12306
subst 12299 12279 12298 12305 12307
= 12295 193
* 12293 1
+ 602 618
= 12310 12311
+ 533 5
* 12313 1
* 533 1
+ 12315 59
= 12314 12316
all 12317
spec 80 334 1780
spec 12318 168 12319
spec 12312 400 12320
refl 12292
law 12322
subst 12309 12291 12297 12321 12323
subst 12296 12298 12279 12308 12324
s 4283
= 7649 12326
+ 334 17
s 12328
= 1 12293
addS 334 17
law 12331
refl 12290
law 12333
subst 12330 12290 12329 12332 12334
= 533 193
+ 425 112
= 1 12337
refl 12328
law 12339
subst 12338 12328 127 1780 12340
refl 425
law 12342
subst 12336 127 12328 12341 12343
subst 9772 12329 12290 12335 12344
refl 7620
law 12346
subst 12327 425 12290 12345 12347
subst 12289 12292 12279 12325 12348
subst 12288 7620 12279 12349 12347
refl 12281
law 12351
subst 12287 12279 7620 12350 12352
+ 12261 12272
s 12354
+ 12263 12275
s 12356
= 12357 193
= 1 12283
* 12282 1
* 8528 1
* 7533 1
+ 12361 12362
= 12360 12363
+ 12232 5
* 12365 1
* 12232 1
+ 12367 59
= 12366 12368
all 12369
spec 80 6966 1780
spec 12370 1070 12371
spec 12364 12252 12372
refl 12280
law 12374
subst 12359 12280 12354 12373 12375
refl 12355
law 12377
subst 12358 12354 12280 12376 12378
addS 12261 12272
law 12380
subst 12278 12355 12281 12379 12381
subst 12278 12281 12257 12353 12382
+ 12263 193
= 12270 12384
= 1 12275
= 12275 1
* 168 3758
* 400 12251
* 12388 12389
* 314 12243
* 1 12391
= 12392 12268
* 334 12242
= 1 12394
= 12394 1
* 168 5
* 334 12397
* 334 17
* 425 12399
= 12400 602
refl 12398
law 12402
subst 12401 12397 400 1780 12403
+ 11904 360
+ 1307 12405
+ 5 12406
= 1 12400
= 12400 1
+ 5 1307
* 4465 12410
* 4521 10222
= 12412 1
+ 12410 12405
+ 10222 1
+ 17 11596
= 12415 12416
spec 9502 1307 9503
spec 12417 12405 12418
* 51 12410
* 112 12410
+ 12420 12421
* 51 10222
* 127 10222
+ 12423 12424
= 12425 1
+ 12410 12421
+ 10222 12424
= 12428 12415
= 12424 1
+ 360 11904
+ 1 6691
= 11564 12432
spec 15 360 1780
spec 12433 11904 12434
* 112 1307
+ 148 12436
* 127 10217
+ 146 12438
= 12439 1
+ 360 12436
+ 6691 12438
= 12442 11564
= 12438 1
* 5 934
* 17 4081
= 12446 70
refl 12445
law 12448
subst 12447 934 10217 10619 12449
* 360 17
* 6691 1
* 17 3602
= 12452 12453
spec 11632 112 11633
spec 12454 17 12455
* 148 17
* 146 112
= 12458 800
refl 12457
law 12460
subst 12459 148 360 10947 12461
= 1 12458
* 146 1
* 127 70
= 12464 12465
spec 4412 5 4413
spec 12466 17 12467
subst 12463 12457 12436 12468 12461
subst 12444 12457 12451 12462 12469
subst 12444 12451 12445 12456 12470
subst 12444 12445 11904 12450 12471
refl 12441
law 12473
subst 12443 12436 11904 12472 12474
+ 1 12438
= 12439 12476
refl 12437
law 12478
subst 12477 148 360 10947 12479
subst 12440 12441 12431 12475 12480
* 127 25
+ 146 3602
= 12482 12483
* 266 8
+ 4408 3607
= 12485 12486
all 12487
spec 74 112 1780
spec 12488 5 12489
spec 12484 1307 12490
subst 12430 12437 12431 12481 12491
subst 12430 12431 12405 12435 12492
refl 12427
law 12494
subst 12429 12421 12405 12493 12495
+ 1 12424
= 12425 12497
= 12423 1
* 51 1307
+ 232 12500
+ 6865 10992
= 12502 1
+ 5 12500
+ 17 10992
= 12505 25
spec 56 1307 1780
refl 12504
law 12508
subst 12506 12500 1307 12507 12509
+ 1 10992
= 12502 12511
refl 12501
law 12513
subst 12512 232 5 11006 12514
subst 12503 12504 12410 12510 12515
spec 11013 1307 11019
subst 12499 12501 12410 12516 12517
refl 12422
law 12519
subst 12498 12420 12410 12518 12520
subst 12426 12427 12414 12496 12521
spec 11112 12410 11113
subst 12413 12422 12414 12522 12523
subst 12413 12414 12407 12419 12524
* 4465 12397
* 4521 12399
= 12527 11110
= 12399 1
* 4463 5
* 4465 17
= 12531 1
+ 232 69
+ 6865 934
= 12534 1
+ 5 69
+ 17 934
= 12537 25
refl 12536
law 12539
subst 12538 69 1307 11805 12540
= 12534 11929
refl 12533
law 12543
subst 12542 232 5 11006 12544
subst 12535 12536 12410 12541 12545
= 11092 11095
spec 9765 17 9766
spec 12547 5 12548
subst 12532 12533 12410 12546 12549
= 12399 5171
refl 12397
law 12552
subst 12551 168 4463 4511 12553
subst 12529 12530 12410 12550 12554
refl 12526
law 12556
subst 12528 12397 12410 12555 12557
* 1 12399
= 12400 12559
subst 12560 334 4465 10593 12403
subst 12409 12526 12411 12558 12561
subst 12409 12411 12407 12525 12562
subst 12408 12398 12407 12563 12403
+ 5 360
* 4463 12565
+ 17 6691
* 4465 12567
= 12568 1
+ 1307 11904
+ 12565 12570
+ 10217 12003
+ 12567 12572
= 12573 1
+ 360 12570
+ 5 12575
+ 6691 12572
+ 17 12577
= 12578 25
= 12577 1
+ 1307 12431
+ 6691 12003
+ 10217 12582
= 12583 11596
refl 12581
law 12585
subst 12584 12431 12405 12435 12586
+ 6691 11596
+ 10217 11564
= 12588 12589
+ 1219 8
+ 1219 1
+ 5 12592
= 12591 12593
all 12594
spec 34 360 1780
spec 12595 1307 12596
spec 12590 11904 12597
subst 12580 12581 12406 12587 12598
refl 12576
law 12600
subst 12579 12575 12406 12599 12601
+ 12567 1
+ 17 11564
= 12603 12604
spec 9502 360 9503
spec 12605 12570 12606
subst 12574 12576 12407 12602 12607
* 51 12565
* 17 12565
+ 12609 12610
* 51 12567
* 112 12567
+ 12612 12613
= 12614 1
+ 12565 12610
+ 12567 12613
= 12617 12603
= 12613 1
+ 69 12039
* 112 6691
+ 934 12621
= 12622 1
+ 1307 12039
+ 10217 12621
= 12625 11596
= 12621 1
* 1307 112
spec 11670 112 11671
* 934 127
= 12630 4397
refl 12049
law 12632
subst 12631 69 1307 11805 12633
= 1 12630
spec 11947 112 11948
subst 12635 12049 12039 12636 12633
subst 12627 12049 12628 12634 12637
subst 12627 12628 11904 12629 12638
refl 12624
law 12640
subst 12626 12039 11904 12639 12641
+ 1 12621
= 12622 12643
refl 12620
law 12645
subst 12644 69 1307 11805 12646
subst 12623 12624 12570 12642 12647
* 112 25
+ 934 884
= 12649 12650
spec 10432 5 10433
spec 12651 360 12652
subst 12619 12620 12570 12648 12653
refl 12616
law 12655
subst 12618 12610 12570 12654 12656
+ 1 12613
= 12614 12658
= 12612 1
+ 232 11707
* 51 6691
+ 6865 12662
= 12663 1
+ 5 11707
+ 17 12662
= 12666 25
spec 56 360 1780
refl 12665
law 12669
subst 12667 11707 360 12668 12670
+ 1 12662
= 12663 12672
refl 12661
law 12674
subst 12673 232 5 11006 12675
subst 12664 12665 12565 12671 12676
spec 11013 360 11019
subst 12660 12661 12565 12677 12678
refl 12611
law 12680
subst 12659 12609 12565 12679 12681
subst 12615 12616 12571 12657 12682
spec 12547 12565 12548
subst 12569 12611 12571 12683 12684
subst 12569 12571 12407 12608 12685
* 4463 3758
* 4465 12242
= 12688 11092
= 12242 1
* 4465 5
* 4521 17
= 12692 1
+ 232 148
+ 6865 146
= 12695 1
+ 5 148
+ 17 146
= 12698 25
refl 12697
law 12700
subst 12699 148 360 10947 12701
+ 1 146
= 12695 12703
refl 12694
law 12705
subst 12704 232 5 11006 12706
subst 12696 12697 12565 12702 12707
spec 11112 5 11113
subst 12693 12694 12565 12708 12709
= 12242 5171
refl 3758
law 12712
subst 12711 334 4465 10593 12713
subst 12690 12691 12565 12710 12714
refl 12687
law 12716
subst 12689 3758 12565 12715 12717
* 1 12242
= 12394 12719
refl 12388
law 12721
subst 12720 168 4463 4511 12722
subst 12396 12687 12566 12718 12723
subst 12396 12566 12407 12686 12724
subst 12396 12407 12398 12564 12725
subst 12396 12398 6965 12404 12726
subst 12395 12388 6965 12727 12722
* 8527 1
= 12729 12268
= 1 12391
= 12391 1
* 400 334
* 12733 6965
* 314 425
* 12735 8527
* 1 8527
= 12736 12737
* 314 1
= 12739 4283
spec 66 400 1780
spec 12740 334 12741
refl 12734
law 12743
subst 12738 12733 6965 12742 12744
= 1 12736
* 12735 1
* 314 602
= 12747 12748
* 405 5
* 12750 1
* 405 59
= 12751 12752
all 12753
spec 86 400 1780
spec 12754 334 12755
spec 12749 6965 12756
subst 12746 12734 12389 12757 12744
subst 12732 12734 12209 12745 12758
refl 12389
law 12760
subst 12731 12389 12209 12759 12761
refl 12210
law 12763
subst 12730 12209 12389 12762 12764
subst 12393 6965 12388 12728 12765
* 12242 1
* 7533 12767
* 12394 12739
= 12768 12769
* 7579 59
* 405 1
* 426 12772
= 12771 12773
all 12774
* 533 17
* 12776 59
* 534 70
= 12777 12778
all 12779
all 12780
spec 940 168 1780
spec 12781 400 12782
spec 12775 3758 12783
spec 12770 12251 12784
subst 12387 12390 12210 12766 12785
refl 12272
law 12787
subst 12386 12272 12210 12786 12788
refl 12266
law 12790
subst 12385 12210 12272 12789 12791
subst 12271 12274 12257 12383 12792
+ 12263 1
= 12264 12794
refl 12262
law 12796
subst 12795 12208 12211 1780 12797
subst 12265 12266 12257 12793 12798
+ 12244 1
* 8528 12800
+ 12263 12361
= 12801 12802
* 12232 8
+ 12233 12367
= 12804 12805
all 12806
spec 74 6966 1780
spec 12807 12252 12808
spec 12803 1 12809
subst 12260 12262 12257 12799 12810
mp 12258 12259 12811
intro 12812
mp 12250 12254 12813
intro 12814
mp 12241 1780 12815
intro 12816
gen 12817
mp 12214 12230 12818
intro 12819
dne 12820
mp 12207 1780 12821
intro 12822
gen 12823
mp 12107 12198 12824
intro 12825
dne 12826
mp 12104 1780 12827
intro 12828
gen 12829
mp 218 1780 12830
intro 12831
dne 12832
intro 12833
intro 12834
intro 12835
intro 12836
gen 12837
gen 12838
gen 12839
gen 12840
mp 978 12094 12841
intro 12842
* 4081 69
= 12844 1
* 112 83
* 112 69
* 127 12847
= 12848 1
* 112 10531
* 146 148
= 1 12851
spec 12466 70 12467
refl 936
law 12854
subst 12852 936 12850 12853 12855
= 12848 3602
= 12847 1
* 17 148
= 1 12859
= 12859 1
= 12859 70
refl 10531
law 12863
subst 12862 70 5171 11656 12864
subst 12861 12037 11900 12058 12865
subst 12860 10531 11900 12866 12864
* 17 64
= 12436 1
* 1 69
= 12445 59
refl 12870
law 12872
subst 12871 69 1307 11805 12873
* 5171 5
spec 11648 5 11649
* 70 5
= 12457 5171
refl 12877
law 12879
subst 12878 70 5171 11656 12880
= 1 12457
spec 11631 5 11661
subst 12882 12877 12868 12883 12880
subst 12869 12877 12875 12881 12884
subst 12869 12875 12870 12876 12885
subst 12869 12870 11900 12874 12886
= 12847 884
refl 83
law 12889
subst 12888 59 64 11624 12890
subst 12858 12868 11900 12887 12891
subst 12858 11900 10531 12867 12892
refl 12846
law 12894
subst 12857 83 10531 12893 12895
subst 12849 12850 936 12856 12896
spec 10927 59 10928
subst 12845 12846 936 12897 12898
gen 12899
gen 12900
gen 12901
gen 12902
mp 941 12843 12903
intro 12904
mp 227 5345 1780
* 168 1
* 17 11530
s 12908
= 12907 12909
imp 12910 89
all 12911
imp 12912 89
s 59
* 6 12914
= 12915 927
spec 12911 12914 1780
s 64
* 193 12918
* 1 1
* 1 12920
s 12921
= 12919 12922
* 6 5
s 12924
* 5979 12925
= 12926 1
+ 12920 12921
+ 12920 12928
+ 12920 12929
+ 1 12930
+ 1 12931
+ 1 12932
+ 51 12933
+ 51 12934
* 193 193
* 193 12936
s 12937
* 6 6
* 6 12939
s 12940
= 1 12941
= 12941 1
+ 12934 51
+ 925 926
+ 925 12945
+ 925 12946
+ 5 12947
+ 5 12948
+ 5 12949
+ 51 12950
+ 12951 51
= 12952 1
+ 12933 51
+ 51 12954
+ 12950 51
+ 51 12956
= 12957 223
= 12956 1
+ 51 12932
+ 1 12960
spec 11049 12932 11051
+ 12932 51
+ 1 12963
+ 12949 51
+ 5 12965
= 12966 8
= 12965 1
+ 51 12931
+ 1 12969
spec 11049 12931 11051
+ 12931 51
+ 1 12972
+ 12948 51
+ 5 12974
= 12975 8
= 12974 1
+ 51 12930
+ 1 12978
spec 11049 12930 11051
+ 12930 51
+ 1 12981
+ 12947 51
+ 5 12983
= 12984 8
= 12983 1
+ 51 12929
+ 12920 12987
+ 925 223
+ 925 1
+ 51 12990
= 12989 12991
+ 11530 8
+ 11530 1
+ 5 12994
= 12993 12995
all 12996
spec 34 12920 1780
spec 12997 51 12998
spec 12992 12929 12999
+ 12929 51
+ 12920 13001
+ 12946 51
+ 925 13003
= 13004 12990
= 13003 1
+ 51 12928
+ 12920 13007
spec 12992 12928 12999
+ 12928 51
+ 12920 13010
+ 12945 51
+ 925 13012
= 13013 12990
= 13012 1
+ 51 12921
+ 12920 13016
spec 12992 12921 12999
+ 12921 51
+ 12920 13019
+ 926 51
+ 925 13021
= 13022 12990
+ 926 1
+ 1 926
= 13024 13025
spec 15 12921 1780
spec 13026 51 13027
refl 13020
law 13029
subst 13023 13019 13016 13028 13030
+ 12945 1
+ 925 13024
= 13032 13033
+ 11530 5
+ 13035 1
= 13036 12993
all 13037
spec 23 12920 1780
spec 13038 12921 13039
spec 13034 51 13040
subst 13015 13020 13017 13031 13041
subst 13015 13017 13007 13018 13042
refl 13011
law 13044
subst 13014 13010 13007 13043 13045
+ 12946 1
+ 925 13032
= 13047 13048
spec 13038 12928 13039
spec 13049 51 13050
subst 13006 13011 13008 13046 13051
subst 13006 13008 12987 13009 13052
refl 13002
law 13054
subst 13005 13001 12987 13053 13055
+ 12947 1
+ 925 13047
= 13057 13058
spec 13038 12929 13039
spec 13059 51 13060
subst 12986 13002 12988 13056 13061
subst 12986 12988 12978 13000 13062
refl 12982
law 13064
subst 12985 12981 12978 13063 13065
+ 12948 1
+ 5 13057
= 13067 13068
spec 22 12930 9545
spec 13069 51 13070
subst 12977 12982 12979 13066 13071
subst 12977 12979 12969 12980 13072
refl 12973
law 13074
subst 12976 12972 12969 13073 13075
+ 12949 1
+ 5 13067
= 13077 13078
spec 22 12931 9545
spec 13079 51 13080
subst 12968 12973 12970 13076 13081
subst 12968 12970 12960 12971 13082
refl 12964
law 13084
subst 12967 12963 12960 13083 13085
+ 12950 1
+ 5 13077
= 13087 13088
spec 22 12932 9545
spec 13089 51 13090
subst 12959 12964 12961 13086 13091
subst 12959 12961 12934 12962 13092
refl 12955
law 13094
subst 12958 12954 12934 13093 13095
+ 12951 1
+ 51 13087
= 13097 13098
spec 11579 12933 11580
spec 13099 51 13100
subst 12953 12955 12935 13096 13101
s 12934
= 1 12952
+ 12934 0
s 13105
+ 12951 0
s 13107
= 13108 193
add0 12934
law 13110
refl 13106
law 13112
subst 13109 13105 12934 13111 13113
addS 12934 0
law 13115
subst 12953 13106 13103 13114 13116
refl 12944
law 13118
subst 13104 12944 13103 13117 13119
= 12941 193
= 12940 1
+ 1 12920
+ 1 13123
+ 51 13124
* 223 13125
+ 5 925
+ 5 13127
+ 51 13128
* 9761 13129
= 13130 1
+ 1 12929
+ 13125 13132
+ 5 12946
+ 13129 13134
= 13135 1
+ 13124 13132
+ 51 13137
+ 13128 13134
+ 51 13139
= 13140 223
= 13139 1
+ 13123 13132
+ 1 13143
+ 13127 13134
+ 5 13145
= 13146 8
= 13145 1
+ 12920 13132
+ 1 13149
+ 925 13134
+ 5 13151
= 13152 8
+ 925 8
+ 5 12990
= 13154 13155
spec 12997 1 12998
spec 13156 12929 13157
refl 13150
law 13159
subst 13153 13149 12931 13158 13160
+ 13127 1
= 13162 13155
spec 22 12920 9545
spec 13163 13132 13164
subst 13148 13150 12932 13161 13165
refl 13144
law 13167
subst 13147 13143 12932 13166 13168
+ 13128 1
+ 5 13162
= 13170 13171
spec 22 13123 9545
spec 13172 13132 13173
subst 13142 13144 12933 13169 13174
refl 13138
law 13176
subst 13141 13137 12933 13175 13177
+ 13129 1
+ 51 13170
= 13179 13180
spec 11579 13124 11580
spec 13181 13132 13182
subst 13136 13138 12934 13178 13183
* 51 13125
* 1 13125
+ 13185 13186
* 51 13129
* 5 13129
+ 13188 13189
= 13190 1
+ 13125 13186
+ 13129 13189
= 13193 13179
= 13189 1
* 1 13124
+ 52 13196
* 5 13128
+ 9597 13198
= 13199 1
+ 1 13196
+ 5 13198
= 13202 8
= 13198 1
* 1 13123
+ 12920 13205
* 5 13127
+ 925 13207
= 13208 12990
* 5 8
+ 925 59
= 13210 13211
spec 73 1 9650
spec 13212 12920 13213
refl 13206
law 13215
subst 13209 13205 12928 13214 13216
spec 13212 13123 13213
subst 13204 13206 12929 13217 13218
refl 13201
law 13220
subst 13203 13196 12929 13219 13221
+ 1 13198
= 13199 13223
refl 13197
law 13225
subst 13224 52 1 9658 13226
subst 13200 13201 13132 13222 13227
spec 9665 13124 9666
subst 13195 13197 13132 13228 13229
refl 13192
law 13231
subst 13194 13186 13132 13230 13232
+ 1 13189
= 13190 13234
= 13188 1
* 51 13124
+ 11704 13237
* 51 13128
+ 11704 13239
= 13240 1
+ 51 13237
+ 51 13239
= 13243 223
= 13239 1
* 51 13123
+ 55 13246
* 51 13127
+ 232 13248
= 13249 1
+ 1 13246
+ 5 13248
= 13252 8
= 13248 1
* 51 12920
+ 55 13255
* 51 925
+ 232 13257
= 13258 1
+ 1 13255
+ 5 13257
= 13261 8
spec 56 12920 1780
refl 13260
law 13264
subst 13262 13255 12920 13263 13265
+ 1 13257
= 13258 13267
refl 13256
law 13269
subst 13268 55 1 10147 13270
subst 13259 13260 13123 13266 13271
spec 11017 1 11018
spec 11016 12920 13273
subst 13254 13256 13123 13272 13274
refl 13251
law 13276
subst 13253 13246 13123 13275 13277
+ 1 13248
= 13249 13279
refl 13247
law 13281
subst 13280 55 1 10147 13282
subst 13250 13251 13124 13278 13283
spec 11016 13123 13273
subst 13245 13247 13124 13284 13285
refl 13242
law 13287
subst 13244 13237 13124 13286 13288
+ 1 13239
= 13240 13290
refl 13238
law 13292
subst 13291 11704 51 11719 13293
subst 13241 13242 13125 13289 13294
spec 11726 13124 11727
subst 13236 13238 13125 13295 13296
refl 13187
law 13298
subst 13235 13185 13125 13297 13299
subst 13191 13192 13133 13233 13300
spec 9765 1 9766
spec 9764 13125 13302
subst 13131 13187 13133 13301 13303
subst 13131 13133 12934 13184 13304
* 223 12936
* 9761 12939
= 13307 9762
= 12939 1
* 223 223
* 9761 9761
= 13311 1
+ 223 13123
spec 11578 13123 12164
* 1 223
+ 11724 13315
* 51 9761
* 5 9761
+ 13317 13318
= 13319 1
+ 223 13315
+ 9761 13318
= 13322 11577
= 13318 1
+ 52 12920
+ 9597 925
+ 1 925
= 13326 13327
refl 13325
law 13329
subst 13328 52 1 9658 13330
spec 9665 1 9666
subst 13324 13325 13123 13331 13332
refl 13321
law 13334
subst 13323 13315 13123 13333 13335
+ 1 13318
= 13319 13337
= 13317 1
+ 11704 232
= 13340 1
+ 51 55
+ 51 232
= 13343 223
refl 13342
law 13345
subst 13344 55 1 10147 13346
+ 1 232
= 13340 13348
refl 11725
law 13350
subst 13349 11704 51 11719 13351
subst 13341 13342 223 13347 13352
spec 11726 1 11727
subst 13339 11725 223 13353 13354
refl 13316
law 13356
subst 13338 11724 223 13355 13357
subst 13320 13321 13313 13336 13358
spec 9764 223 13302
subst 13312 13316 13313 13359 13360
subst 13312 13313 13125 13314 13361
* 223 193
* 9761 6
= 13364 9762
refl 13363
law 13366
subst 13365 193 223 12187 13367
* 1 6
= 12939 13369
refl 12936
law 13371
subst 13370 193 223 12187 13372
subst 13309 13363 13310 13368 13373
subst 13309 13310 13125 13362 13374
refl 13306
law 13376
subst 13308 12936 13125 13375 13377
* 1 12939
= 12940 13379
refl 12937
law 13381
subst 13380 193 223 12187 13382
subst 13122 13306 13126 13378 13383
subst 13122 13126 12934 13305 13384
refl 12938
law 13386
subst 13121 12937 12934 13385 13387
subst 12943 13103 12944 13120 13388
subst 12943 12944 12935 13102 13389
subst 12942 12938 12935 13390 13387
+ 51 223
+ 51 13123
* 13392 13393
+ 51 9761
+ 51 13127
* 13395 13396
= 13397 1
+ 1 13132
+ 51 13399
+ 13393 13400
+ 5 13134
+ 51 13402
+ 13396 13403
= 13404 1
+ 13123 13400
+ 51 13406
+ 13127 13403
+ 51 13408
= 13409 223
= 13408 1
+ 12920 13400
+ 1 13412
+ 925 13403
+ 5 13414
= 13415 8
= 13414 1
+ 12920 13399
+ 51 13418
+ 925 13402
+ 51 13420
= 13421 223
= 13420 1
spec 13156 13132 13157
subst 13423 13150 12932 13161 13424
refl 13419
law 13426
subst 13422 13418 12932 13425 13427
spec 12992 13399 12999
subst 13417 13419 12960 13428 13429
refl 13413
law 13431
subst 13416 13412 12960 13430 13432
spec 13163 13400 13164
subst 13411 13413 12961 13433 13434
subst 13411 12961 12934 12962 13435
refl 13407
law 13437
subst 13410 13406 12934 13436 13438
+ 13396 1
+ 51 13162
= 13440 13441
spec 11579 13123 11580
spec 13442 13400 13443
subst 13405 13407 12935 13439 13444
* 51 13393
* 223 13393
+ 13446 13447
* 51 13396
* 9761 13396
+ 13449 13450
= 13451 1
+ 13393 13447
+ 13396 13450
= 13454 13440
= 13450 1
+ 1 12928
+ 13393 13457
+ 5 12945
+ 13396 13459
= 13460 1
+ 13123 13457
+ 51 13462
+ 13127 13459
+ 51 13464
= 13465 223
= 13464 1
+ 12920 13457
+ 1 13468
+ 925 13459
+ 5 13470
= 13471 8
spec 13156 12928 13157
refl 13469
law 13474
subst 13472 13468 13132 13473 13475
spec 13163 13457 13164
subst 13467 13469 13399 13476 13477
refl 13463
law 13479
subst 13466 13462 13399 13478 13480
spec 13442 13457 13443
subst 13461 13463 13400 13481 13482
* 1 13393
+ 13446 13484
* 5 13396
+ 13449 13486
= 13487 1
+ 13393 13484
+ 13396 13486
= 13490 13440
= 13486 1
+ 52 13205
+ 9597 13207
= 13494 1
+ 1 13205
+ 5 13207
= 13497 8
refl 13496
law 13499
subst 13498 13205 12928 13214 13500
+ 1 13207
= 13494 13502
refl 13493
law 13504
subst 13503 52 1 9658 13505
subst 13495 13496 13457 13501 13506
spec 9665 13123 9666
subst 13492 13493 13457 13507 13508
refl 13489
law 13510
subst 13491 13484 13457 13509 13511
+ 1 13486
= 13487 13513
= 13449 1
+ 11704 13246
+ 11704 13248
= 13517 1
+ 51 13246
+ 51 13248
= 13520 223
refl 13519
law 13522
subst 13521 13246 13123 13275 13523
= 13517 13279
refl 13516
law 13526
subst 13525 11704 51 11719 13527
subst 13518 13519 13393 13524 13528
spec 11726 13123 11727
subst 13515 13516 13393 13529 13530
refl 13485
law 13532
subst 13514 13446 13393 13531 13533
subst 13488 13489 13458 13512 13534
spec 9764 13393 13302
subst 13456 13485 13458 13535 13536
subst 13456 13458 13400 13483 13537
refl 13453
law 13539
subst 13455 13447 13400 13538 13540
+ 1 13450
= 13451 13542
refl 13448
law 13544
subst 13543 13446 13393 13531 13545
subst 13452 13453 13401 13541 13546
* 13395 1
+ 55 9762
= 13548 13549
spec 9765 223 9766
spec 13550 13393 13551
subst 13398 13448 13401 13547 13552
subst 13398 13401 12935 13445 13553
* 193 1
s 13555
* 13392 13556
* 13395 12925
= 13558 13548
= 12925 1
+ 13123 51
+ 13127 51
= 13562 1
+ 51 12920
+ 1 13564
spec 11049 12920 11051
+ 12920 51
+ 1 13567
+ 925 51
+ 5 13569
= 13570 8
= 12990 13327
spec 15 12920 1780
spec 13572 51 13573
refl 13568
law 13575
subst 13571 13567 13564 13574 13576
spec 13163 51 13164
subst 13563 13568 13565 13577 13578
subst 13563 13565 13393 13566 13579
s 13123
= 1 13562
+ 13123 0
s 13583
+ 13127 0
s 13585
= 13586 193
add0 13123
law 13588
refl 13584
law 13590
subst 13587 13583 13123 13589 13591
addS 13123 0
law 13593
subst 13563 13584 13581 13592 13594
refl 13561
law 13596
subst 13582 13561 13581 13595 13597
= 12925 193
= 12924 1
* 223 1
* 9761 5
= 13602 1
+ 55 12920
+ 232 925
= 13605 13327
refl 13604
law 13607
subst 13606 55 1 10147 13608
spec 9764 1 13302
subst 13603 13604 13123 13609 13610
= 12924 64
refl 13555
law 13613
subst 13612 193 223 12187 13614
subst 13600 13601 13123 13611 13615
refl 13556
law 13617
subst 13599 13555 13123 13616 13618
subst 13560 13581 13561 13598 13619
subst 13560 13561 13393 13580 13620
refl 13557
law 13622
subst 13559 13556 13393 13621 13623
* 1 12925
= 12926 13625
s 193
= 5979 1
+ 223 51
+ 9761 51
= 13630 1
+ 51 12168
+ 51 12139
= 13633 223
refl 13632
law 13635
subst 13634 12168 223 12170 13636
spec 11578 51 12164
subst 13631 13632 13392 13637 13638
s 223
= 1 13630
+ 223 0
s 13642
+ 9761 0
s 13644
= 13645 193
add0 223
law 13647
refl 13643
law 13649
subst 13646 13642 223 13648 13650
addS 223 0
law 13652
subst 13631 13643 13640 13651 13653
refl 13629
law 13655
subst 13641 13629 13640 13654 13656
= 5979 193
refl 13627
law 13659
subst 13658 193 223 12187 13660
subst 13628 13640 13629 13657 13661
subst 13628 13629 13392 13639 13662
* 13627 13556
refl 13664
law 13665
subst 13626 13627 13392 13663 13666
subst 12927 13557 13394 13624 13667
subst 12927 13394 12935 13554 13668
subst 12927 12935 12938 13391 13669
subst 12923 193 5 5861 13670
mp 12916 12917 13671
intro 13672
mp 12913 1780 13673
intro 13674
gen 13675
mp 196 12906 13676
intro 13677
dne 13678
intro 13679
gen 13680
mp 933 12905 13681
intro 13682
imp 1263 910
imp 227 13684
all 13685
imp 13686 914
imp 13687 89
imp 13688 89
imp 227 13689
imp 13690 89
imp 13691 89
all 13692
imp 13693 89
imp 922 13694
all 13695
imp 1306 910
imp 227 13697
all 13698
imp 13699 200
imp 13700 89
imp 13701 89
imp 227 13702
imp 13703 89
imp 13704 89
all 13705
imp 13706 89
ind 922
= 59 168
imp 13709 89
all 13710
imp 13711 89
imp 1306 13712
imp 227 13713
all 13714
imp 102 89
imp 13715 13716
imp 13717 89
imp 13718 89
imp 488 13719
imp 13720 89
spec 13705 193 1780
mp 488 1780 12109
spec 2819 1 2820
spec 2818 0 13724
mp 227 13725 1780
mp 1306 13726 1780
mp 1302 5955 13727
intro 13728
dne 13729
intro 13730
intro 13731
gen 13732
mp 13715 1780 13733
mp 102 13734 8903
intro 13735
mp 13718 13723 13736
intro 13737
mp 13721 13722 13738
intro 13739
mp 13707 13708 13740
imp 6122 910
imp 227 13742
all 13743
imp 13744 5888
imp 13745 89
imp 13746 89
imp 227 13747
imp 13748 89
imp 13749 89
all 13750
imp 13751 89
* 5 168
= 223 13753
imp 13754 89
all 13755
imp 13756 89
* 17 334
= 59 13758
imp 13759 89
all 13760
imp 13761 89
imp 1263 13762
imp 227 13763
all 13764
= 113 13753
imp 13766 89
all 13767
imp 13768 89
imp 13769 89
imp 13765 13770
imp 13771 89
imp 13772 89
imp 13757 13773
imp 13774 89
spec 13750 13369 1780
spec 818 1 1780
spec 817 6 13777
mp 227 13778 1780
mp 1259 13779 6156
mp 13757 1780 13780
imp 2834 89
= 70 112
imp 13783 89
all 13784
imp 13785 89
= 70 148
imp 13787 89
all 13788
imp 13789 89
imp 13786 13790
spec 895 1 1780
spec 894 5 13792
spec 13791 168 13793
imp 564 993
imp 227 13795
spec 13796 1 1780
mp 227 13797 1780
spec 897 17 11412
spec 209 168 11410
mp 1263 13800 1780
mp 13782 13801 1780
mp 630 13799 13802
mp 456 13798 13803
mp 910 13794 13804
mp 13762 1780 13805
intro 13806
= 64 13753
spec 13760 5 1780
= 5171 13758
subst 3577 1 168 1780 3579
* 1 334
= 618 13812
spec 66 168 1780
spec 13813 5 13814
subst 13810 168 1 13811 13815
mp 13808 13809 13816
intro 13817
mp 13762 1780 13818
intro 13819
mp 13782 13807 13820
intro 13821
dne 13822
intro 13823
intro 13824
gen 13825
mp 13765 1780 13826
= 8 13753
imp 13828 89
all 13829
imp 13830 89
spec 5269 1 5270
spec 9071 13369 13832
mp 121 13833 1780
spec 905 1 1780
spec 904 6 13835
mp 1259 13836 6156
mp 13831 13834 13837
mp 13769 13827 13838
intro 13839
mp 13772 13781 13840
intro 13841
mp 13775 13776 13842
intro 13843
intro 13844
mp 121 1780 1780
intro 13846
intro 13847
mp 915 1780 13848
intro 13849
dne 13850
mp 121 13845 13851
intro 13852
mp 913 1780 1780
intro 13854
intro 13855
mp 915 1780 13856
intro 13857
dne 13858
mp 913 13853 13859
intro 13860
mp 916 1780 1780
intro 13862
intro 13863
mp 918 1780 13864
intro 13865
dne 13866
mp 916 13861 13867
intro 13868
mp 918 1780 8215
intro 13870
dne 13871
mp 227 13869 13872
intro 13873
mp 919 13874 1780
mp 13752 1780 13875
intro 13876
gen 13877
mp 921 1780 13878
intro 13879
dne 13880
intro 13881
gen 13882
mp 13696 13741 13883
gen 13884
mp 924 13683 13885
intro 13886
+ 9600 1
= 13888 69
imp 13889 89
all 13890
imp 13891 89
= 25 9600
imp 13893 89
all 13894
imp 13895 89
= 113 10419
imp 13897 89
all 13898
imp 13899 89
+ 10419 1
= 13901 5
imp 13902 89
all 13903
imp 13904 89
imp 13905 121
imp 13900 13906
spec 9072 9597 9073
spec 13907 59 13908
= 5 9597
imp 4859 121
spec 110 5 1780
spec 13911 9597 13912
= 1 9600
refl 9597
law 13915
subst 13914 9597 5 4174 13916
mp 13910 13913 13917
mp 13896 13909 13918
= 13901 148
imp 13920 89
all 13921
imp 13922 89
imp 227 13923
imp 11228 13924
= 147 3691
imp 13926 89
all 13927
imp 13928 89
imp 108 13929
imp 9114 13930
all 13931
* 266 17
+ 13933 1
= 13934 148
imp 13935 89
all 13936
imp 13937 89
imp 108 13938
imp 2587 13939
all 13940
all 13941
spec 157 5 1780
spec 13942 5 13943
spec 13932 51 13944
spec 13925 1 13945
mp 8246 13946 8248
mp 227 13947 1780
mp 13892 13919 13948
intro 13949
gen 13950
gen 13951
mp 906 13887 13952
intro 13953
+ 4491 1
= 13955 12139
imp 13956 89
all 13957
imp 13958 89
= 4546 18
imp 13960 89
all 13961
imp 13962 89
imp 13963 1875
all 13964
spec 166 5 1780
spec 13965 1 13966
spec 164 51 13967
= 169 12139
imp 13969 89
all 13970
imp 13971 89
= 13955 168
imp 13973 89
all 13974
imp 13975 89
+ 4496 1
= 13977 334
imp 13978 89
all 13979
imp 13980 89
= 13977 5
imp 13982 89
all 13983
imp 13984 89
imp 2347 13985
imp 13981 13986
+ 4533 1
= 13988 17
imp 13989 89
all 13990
imp 13991 89
= 13988 5
imp 13993 89
all 13994
imp 13995 89
imp 108 13996
imp 13992 13997
all 13998
spec 125 12139 1780
spec 13999 6 14000
spec 13987 12168 14001
= 12139 6
imp 12142 13985
spec 110 12139 1780
spec 14004 6 14005
subst 2834 6 9761 12157 2836
subst 12142 9761 6 14007 12140
mp 14003 14006 14008
mp 13976 14002 14009
= 7 12139
imp 14011 89
all 14012
imp 14013 89
= 335 168
imp 14015 89
all 14016
imp 14017 89
imp 186 2347
imp 14018 14019
spec 2930 193 2931
spec 14020 12168 14021
mp 173 14022 1780
= 193 12168
imp 12167 186
spec 110 193 1780
spec 14025 12168 14026
subst 12171 12168 223 12170 12185
subst 12167 223 12168 14028 12187
mp 14024 14027 14029
mp 14014 14023 14030
mp 13972 14010 14031
mp 13959 13968 14032
intro 14033
gen 14034
gen 14035
mp 899 13954 14036
intro 14037
= 3602 934
imp 14039 89
all 14040
imp 14041 89
* 112 64
= 14043 69
spec 14040 64 1780
* 127 1307
= 14046 1
* 884 5
* 3691 17
= 14049 5171
refl 14048
law 14051
subst 14050 884 17 1780 14052
= 1 14049
spec 4407 5 4414
subst 14054 14048 14043 14055 14052
subst 14047 14048 69 14053 14056
mp 14044 14045 14057
intro 14058
mp 14042 1780 14059
intro 14060
gen 14061
mp 887 1780 14062
intro 14063
dne 14064
intro 14065
gen 14066
gen 14067
gen 14068
mp 896 14038 14069
intro 14070
= 7 360
imp 14072 89
all 14073
imp 14074 89
imp 398 507
imp 4883 5360
imp 14077 89
imp 14078 89
all 14079
imp 14080 89
imp 392 14081
imp 497 14082
imp 14083 89
imp 14076 14084
imp 14085 89
imp 14086 89
imp 1658 14087
imp 14088 89
imp 861 14089
imp 204 14090
imp 799 14091
imp 392 14092
imp 497 14093
imp 2399 5411
imp 14095 89
imp 14096 89
all 14097
imp 14098 89
imp 501 14099
imp 1652 14100
imp 14101 89
imp 508 14102
imp 14103 89
imp 14104 89
imp 1888 14105
imp 14106 89
imp 5356 14107
imp 456 14108
imp 1461 14109
imp 501 14110
imp 1652 14111
all 14112
= 565 315
imp 14114 89
all 14115
imp 14116 89
imp 14117 89
imp 564 14118
imp 14119 89
imp 14120 89
imp 4961 14121
imp 14122 89
imp 14123 89
all 14124
imp 14125 89
imp 501 14126
imp 1808 14127
imp 14128 89
imp 508 14129
imp 14130 89
imp 14131 89
imp 1887 14132
imp 14133 89
imp 5379 14134
imp 456 14135
imp 1375 14136
imp 501 14137
imp 1808 14138
all 14139
all 14140
spec 594 17 1780
spec 14141 1 14142
spec 14113 5 14143
spec 14094 1 14144
mp 388 14145 1780
imp 799 227
imp 1461 227
all 14148
spec 837 17 1780
spec 2816 17 2821
mp 2814 14151 2823
mp 388 14152 1780
mp 501 14150 14153
spec 14149 5 14154
spec 14147 1 14155
mp 833 14156 1780
mp 227 14146 14157
mp 833 14158 1780
mp 92 14159 11150
+ 233 1
= 14161 360
imp 14162 89
all 14163
imp 14164 89
= 7 233
imp 14166 89
all 14167
imp 14168 89
= 169 6866
imp 14170 89
all 14171
imp 14172 89
+ 6866 1
= 14174 5
imp 14175 89
all 14176
imp 14177 89
imp 14178 186
imp 14173 14179
s 55
spec 2361 14181 2362
spec 14180 5171 14182
= 193 14181
spec 14025 14181 14026
= 1 233
= 233 1
= 233 193
refl 14181
law 14189
subst 14188 55 1 10147 14190
subst 14187 193 12168 12186 14191
subst 14187 12168 223 12170 14192
subst 14186 14181 223 14193 14190
subst 12167 223 14181 14194 12187
mp 14184 14185 14195
mp 14169 14183 14196
= 5248 360
imp 14198 89
all 14199
imp 14200 89
= 14161 148
imp 14202 89
all 14203
imp 14204 89
= 14174 146
imp 14206 89
all 14207
imp 14208 89
imp 5264 14178
imp 14209 14210
+ 6828 1
= 14212 17
imp 14213 89
all 14214
imp 14215 89
= 14212 5
imp 14217 89
all 14218
imp 14219 89
imp 108 14220
imp 14216 14221
all 14222
spec 125 14181 1780
spec 14223 70 14224
spec 14211 5171 14225
= 14174 3691
imp 14227 89
all 14228
imp 14229 89
imp 108 14230
imp 392 14231
imp 497 14232
= 14174 4408
imp 14234 89
all 14235
imp 14236 89
imp 108 14237
imp 392 14238
imp 1652 14239
all 14240
= 14174 148
imp 14242 89
all 14243
imp 14244 89
imp 108 14245
imp 392 14246
imp 388 14247
all 14248
all 14249
spec 854 51 1780
spec 14250 17 14251
spec 14241 1 14252
spec 14233 1 14253
mp 388 14254 1780
mp 227 14255 14157
mp 92 14256 11150
mp 14205 14226 14257
spec 5295 5171 5296
mp 11622 14259 11656
mp 14201 14258 14260
mp 14165 14197 14261
mp 14075 14160 14262
intro 14263
intro 14264
gen 14265
gen 14266
gen 14267
mp 883 14071 14268
intro 14269
+ 12242 1
= 14271 148
imp 14272 89
all 14273
imp 14274 89
= 844 12242
imp 14276 89
all 14277
imp 14278 89
= 1557 7910
imp 14280 89
all 14281
imp 14282 89
+ 7910 1
= 14284 5
imp 14285 89
all 14286
imp 14287 89
= 1557 5
imp 14289 89
all 14290
imp 14291 89
imp 14288 14292
imp 14283 14293
= 4307 17
imp 14295 89
all 14296
imp 14297 89
= 4307 5
imp 14299 89
all 14300
imp 14301 89
imp 108 14302
imp 14298 14303
all 14304
spec 125 11524 1780
spec 14305 3758 14306
spec 14294 70 14307
+ 146 51
+ 14309 1
= 14310 12242
imp 14311 89
all 14312
imp 14313 89
= 844 14309
imp 14315 89
all 14316
imp 14317 89
+ 1555 51
= 1557 14319
imp 14320 89
all 14321
imp 14322 89
+ 14319 1
= 14324 5
imp 14325 89
all 14326
imp 14327 89
imp 14328 14292
imp 14323 14329
+ 148 51
spec 14305 14331 14306
spec 14330 3758 14332
= 11524 14331
= 843 1
imp 14335 14292
spec 110 11524 1780
spec 14336 14331 14337
= 1 14309
= 14309 1
spec 12433 51 12434
= 14309 12168
refl 14331
law 14343
subst 14342 148 360 10947 14344
subst 14340 11751 11544 14341 14345
subst 14339 14331 11544 14346 14344
s 360
+ 6691 51
= 1 14349
= 14349 1
+ 6691 0
s 14352
= 14353 193
add0 360
law 14355
refl 11757
law 14357
subst 14354 11756 360 14356 14358
addS 360 0
law 14360
subst 14351 11757 14348 14359 14361
refl 11751
law 14363
subst 14350 11751 14348 14362 14364
= 843 193
refl 11524
law 14367
subst 14366 148 360 10947 14368
subst 14335 14348 11751 14365 14369
subst 14335 11751 11544 14341 14370
subst 14335 11544 14331 14347 14371
mp 14334 14338 14372
mp 14318 14333 14373
+ 146 17
+ 14375 1
= 14376 12242
imp 14377 89
all 14378
imp 14379 89
= 14310 14375
imp 14381 89
all 14382
imp 14383 89
+ 1555 112
= 14324 14385
imp 14386 89
all 14387
imp 14388 89
+ 14385 1
= 14390 5
imp 14391 89
all 14392
imp 14393 89
imp 14394 14328
imp 14389 14395
+ 4305 51
+ 14397 1
= 14398 17
imp 14399 89
all 14400
imp 14401 89
= 14398 5
imp 14403 89
all 14404
imp 14405 89
imp 108 14406
imp 14402 14407
all 14408
+ 148 5
spec 125 14331 1780
spec 14409 14410 14411
spec 14396 3758 14412
= 147 146
imp 14414 89
all 14415
imp 14416 89
+ 1555 1
= 14418 1555
imp 14419 89
all 14420
imp 14421 89
+ 1555 5
= 14324 14423
imp 14424 89
all 14425
imp 14426 89
imp 227 14427
imp 14422 14428
+ 4305 1
= 14430 4305
imp 14431 89
all 14432
imp 14433 89
+ 4305 17
+ 14435 1
+ 4305 5
= 14436 14437
imp 14438 89
all 14439
imp 14440 89
imp 108 14441
imp 14434 14442
all 14443
* 314 266
+ 14445 1
= 14446 112
imp 14447 89
all 14448
imp 14449 89
+ 14445 17
+ 14451 1
= 14452 135
imp 14453 89
all 14454
imp 14455 89
imp 108 14456
imp 14450 14457
all 14458
all 14459
spec 144 148 1780
spec 14460 148 14461
spec 14444 51 14462
spec 14429 5 14463
spec 92 148 1780
mp 14417 14464 14465
mp 392 14466 1780
mp 14384 14413 14467
= 14410 3758
= 14375 1
imp 14470 14394
spec 110 14410 1780
spec 14471 3758 14472
= 1 12242
subst 14474 3758 12565 12715 12713
+ 360 5
spec 12433 5 12434
= 14375 42
refl 14410
law 14479
subst 14478 148 360 10947 14480
subst 14470 14476 12565 14477 14481
subst 14470 12565 3758 14475 14482
mp 14469 14473 14483
mp 14380 14468 14484
mp 14314 14374 14485
mp 14279 14308 14486
= 2527 127
imp 14488 89
all 14489
imp 14490 89
= 14284 3691
imp 14492 89
all 14493
imp 14494 89
imp 121 14495
imp 14491 14496
= 2595 266
imp 14498 89
all 14499
imp 14500 89
* 750 17
+ 14502 1
= 14503 4408
imp 14504 89
all 14505
imp 14506 89
imp 108 14507
imp 14501 14508
all 14509
= 7255 112
imp 14511 89
all 14512
imp 14513 89
* 2596 17
+ 14515 1
= 14516 148
imp 14517 89
all 14518
imp 14519 89
imp 108 14520
imp 14514 14521
all 14522
all 14523
spec 157 334 1780
spec 14524 17 14525
spec 14510 5 14526
spec 14497 1 14527
mp 842 14528 1780
mp 108 14529 1780
mp 14275 14487 14530
intro 14531
intro 14532
intro 14533
gen 14534
gen 14535
gen 14536
gen 14537
mp 855 14270 14538
intro 14539
imp 785 227
all 14541
imp 835 14542
all 14543
imp 722 227
all 14545
ind 835
imp 359 723
spec 725 5 1780
spec 14548 1 14549
mp 722 14550 1780
subst 3577 1 51 14551 3579
spec 92 51 1780
subst 227 51 1 14552 14553
intro 14554
gen 14555
mp 14546 14547 14556
= 5 4397
imp 14558 89
imp 4883 14559
imp 14560 89
imp 14561 89
all 14562
imp 14563 89
imp 4823 14564
imp 4225 89
imp 4017 14566
all 14567
spec 810 17 1780
spec 14568 5 14569
spec 14565 1 14570
mp 785 14571 1780
mp 801 1780 1780
intro 14573
intro 14574
mp 803 1780 14575
intro 14576
dne 14577
subst 4379 5 800 14578 4381
spec 817 112 13777
imp 4883 227
spec 14581 1 1780
mp 799 1780 1780
intro 14583
intro 14584
mp 803 1780 14585
intro 14586
dne 14587
mp 799 14582 14588
mp 227 14580 14589
mp 945 14590 1780
subst 227 800 5 14579 14591
mp 392 1780 14592
intro 14593
gen 14594
mp 806 14572 14595
intro 14596
dne 14597
intro 14598
gen 14599
intro 14600
gen 14601
mp 14544 14557 14602
intro 14603
gen 14604
mp 838 14540 14605
intro 14606
+ 11704 1
= 14608 69
imp 14609 89
all 14610
imp 14611 89
= 223 11704
imp 14613 89
all 14614
imp 14615 89
= 14608 5
imp 14617 89
all 14618
imp 14619 89
imp 14620 227
imp 14616 14621
spec 2819 11704 2820
spec 14622 59 14623
= 51 11704
= 51 1
imp 14626 227
spec 110 51 1780
spec 14627 11704 14628
= 1 11704
refl 11704
law 14631
subst 14630 11704 51 11719 14632
mp 14625 14629 14633
mp 14616 14624 14634
= 14608 148
imp 14636 89
all 14637
imp 14638 89
imp 227 14639
imp 501 14640
= 9129 3691
imp 14642 89
all 14643
imp 14644 89
imp 108 14645
imp 945 14646
all 14647
spec 9144 5 9145
spec 14648 51 14649
spec 14641 1 14650
mp 392 14651 1780
mp 227 14652 1780
mp 14612 14635 14653
intro 14654
intro 14655
gen 14656
gen 14657
mp 819 14607 14658
intro 14659
imp 4889 89
= 112 4219
imp 14662 89
imp 4927 14663
imp 14664 89
imp 14665 89
all 14666
imp 14667 89
s 12776
= 7 14669
imp 14670 89
all 14671
imp 14672 89
* 1 14669
+ 14674 5
= 112 14675
imp 14676 89
all 14677
imp 14678 89
imp 14679 89
imp 14673 14680
imp 14681 89
imp 14682 89
all 14683
imp 6797 89
all 14685
imp 14686 89
all 14687
spec 748 5 1780
spec 14688 1 14689
spec 746 112 14690
= 127 3061
imp 14692 89
imp 5027 14693
imp 14694 89
imp 14695 89
all 14696
imp 14697 89
spec 14696 1 1780
= 127 239
imp 14700 89
all 14701
imp 14702 89
imp 14703 89
imp 237 14704
imp 14705 89
= 400 258
imp 14707 89
all 14708
imp 14709 89
imp 14710 89
imp 256 14711
imp 14712 89
= 400 521
imp 14714 89
all 14715
imp 14716 89
imp 14717 89
imp 520 14718
imp 14719 89
imp 14713 14720
imp 1597 14721
all 14722
all 14723
= 169 1602
imp 14725 89
all 14726
imp 14727 89
+ 1607 17
= 127 14729
imp 14730 89
all 14731
imp 14732 89
imp 14733 89
imp 14728 14734
imp 14735 89
imp 14736 89
imp 14724 14737
imp 14738 89
imp 14739 89
imp 14706 14740
imp 14741 89
imp 14742 89
all 14743
imp 14744 89
spec 4925 17 1780
= 231 6866
imp 14747 89
all 14748
imp 14749 89
+ 6871 51
= 112 14751
imp 14752 89
all 14753
imp 14754 89
imp 14755 89
imp 14750 14756
imp 14757 89
* 270 127
s 14759
= 408 14760
imp 14761 89
all 14762
imp 14763 89
* 1 14760
+ 14765 406
= 266 14766
imp 14767 89
all 14768
imp 14769 89
imp 14770 89
imp 14764 14771
imp 14772 89
imp 1208 14773
imp 512 14774
all 14775
all 14776
imp 14777 14683
imp 14778 89
imp 14779 89
imp 14758 14780
imp 14781 89
spec 14743 5 1780
mp 14758 1780 1780
= 335 2657
imp 14785 89
all 14786
imp 14787 89
* 1264 266
s 14789
= 516 14790
imp 14791 89
all 14792
imp 14793 89
* 1 14790
+ 14795 514
= 400 14796
imp 14797 89
all 14798
imp 14799 89
imp 14800 89
imp 14794 14801
imp 14802 89
imp 7618 14803
imp 14788 14804
* 270 400
s 14806
= 1348 14807
imp 14808 89
all 14809
imp 14810 89
* 1 14807
+ 14812 1346
= 314 14813
imp 14814 89
all 14815
imp 14816 89
imp 14817 89
imp 14811 14818
imp 14819 89
imp 1084 14820
imp 3245 14821
all 14822
spec 14823 5 1780
spec 14805 1 14824
= 1894 2596
imp 14826 89
all 14827
imp 14828 89
imp 3057 2347
imp 8094 14830
spec 2930 400 2931
spec 14831 750 14832
mp 512 14833 1780
spec 102 400 1780
mp 14829 14834 14835
mp 3107 14825 14836
mp 1208 14837 1780
intro 14838
intro 14839
gen 14840
gen 14841
mp 14777 1780 14842
mp 14682 14843 1780
intro 14844
mp 14779 14784 14845
intro 14846
mp 14782 14783 14847
intro 14848
mp 14745 14746 14849
intro 14850
mp 4927 1780 14851
* 3114 17
s 14853
= 695 14854
imp 14855 89
all 14856
imp 14857 89
* 1 14854
+ 14859 693
= 112 14860
imp 14861 89
all 14862
imp 14863 89
imp 14864 89
imp 14858 14865
imp 14866 89
= 565 14854
imp 14868 89
all 14869
imp 14870 89
+ 14859 127
= 112 14872
imp 14873 89
all 14874
imp 14875 89
imp 14876 89
imp 14871 14877
imp 14878 89
* 3181 112
s 14880
= 2527 14881
imp 14882 89
all 14883
imp 14884 89
* 1 14881
+ 14886 266
= 127 14887
imp 14888 89
all 14889
imp 14890 89
imp 14891 89
imp 14885 14892
imp 14893 89
= 7 14881
imp 14895 89
all 14896
imp 14897 89
+ 14886 5
= 127 14899
imp 14900 89
all 14901
imp 14902 89
imp 14903 89
imp 14898 14904
imp 14905 89
imp 14906 5038
imp 14894 14907
* 3249 127
s 14909
= 169 14910
imp 14911 89
all 14912
imp 14913 89
* 1 14910
+ 14915 17
= 266 14916
imp 14917 89
all 14918
imp 14919 89
imp 14920 89
imp 14914 14921
imp 14922 89
= 7 14910
imp 14924 89
all 14925
imp 14926 89
+ 14915 5
= 266 14928
imp 14929 89
all 14930
imp 14931 89
imp 14932 89
imp 14927 14933
imp 14934 89
imp 14935 104
imp 14923 14936
all 14937
imp 7618 104
imp 7606 14939
all 14940
all 14941
= 314 666
imp 14943 89
all 14944
imp 14945 89
imp 14946 89
imp 664 14947
imp 14948 89
= 314 678
imp 14950 89
all 14951
imp 14952 89
imp 14953 89
imp 677 14954
imp 14955 89
imp 14956 104
imp 14949 14957
all 14958
all 14959
all 14960
spec 691 17 1780
spec 14961 5 14962
spec 14942 425 14963
spec 14938 112 14964
spec 14908 4219 14965
mp 14879 14966 1780
= 2527 533
imp 14968 89
all 14969
imp 14970 89
= 2595 750
imp 14972 89
all 14973
imp 14974 89
* 750 112
s 14976
= 7 14977
imp 14978 89
all 14979
imp 14980 89
* 1 14977
+ 14982 5
= 127 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14981 14988
imp 14989 89
= 317 14881
imp 14991 89
all 14992
imp 14993 89
+ 14886 315
= 127 14995
imp 14996 89
all 14997
imp 14998 89
imp 14999 89
imp 14994 15000
imp 15001 89
imp 14990 15002
imp 14975 15003
imp 3107 14774
all 15005
spec 15006 127 1780
spec 15004 1 15007
spec 92 425 1780
mp 14971 15008 15009
mp 14682 15010 1780
mp 14867 14967 15011
mp 14662 14852 15012
intro 15013
mp 14665 14699 15014
intro 15015
mp 14698 1780 15016
intro 15017
gen 15018
mp 14684 14691 15019
intro 15020
dne 15021
intro 15022
mp 773 1780 1780
intro 15024
intro 15025
mp 775 1780 15026
intro 15027
dne 15028
mp 773 15023 15029
intro 15030
mp 757 1780 1780
intro 15032
intro 15033
mp 775 1780 15034
intro 15035
dne 15036
mp 757 15031 15037
intro 15038
mp 776 1780 1780
intro 15040
intro 15041
mp 778 1780 15042
intro 15043
dne 15044
mp 776 15039 15045
intro 15046
mp 778 1780 7508
intro 15048
dne 15049
mp 246 15047 15050
intro 15051
mp 779 15052 1780
mp 14668 1780 15053
intro 15054
gen 15055
mp 781 1780 15056
intro 15057
dne 15058
mp 14661 1780 15059
intro 15060
gen 15061
mp 784 1780 15062
intro 15063
dne 15064
intro 15065
gen 15066
gen 15067
gen 15068
mp 811 14660 15069
intro 15070
imp 653 89
all 15072
+ 1032 5
= 15074 17
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 677 15079
imp 15080 89
imp 15081 89
all 15082
imp 15083 89
* 193 5
spec 737 15085 1780
spec 15084 17 15086
imp 685 89
all 15088
imp 15089 89
spec 15088 1 1780
= 15074 266
imp 15092 89
all 15093
imp 15094 89
imp 15095 89
imp 677 15096
imp 15097 89
imp 15098 685
* 958 1
+ 15100 5
= 15101 400
imp 15102 89
all 15103
imp 15104 89
imp 15105 89
imp 6656 15106
imp 15107 89
imp 15108 6665
all 15109
= 646 314
imp 15111 89
all 15112
imp 15113 89
imp 15114 89
imp 256 15115
imp 15116 89
= 314 258
imp 15118 89
all 15119
imp 15120 89
imp 15121 89
imp 256 15122
imp 15123 89
imp 15117 15124
all 15125
all 15126
spec 742 112 1780
spec 15127 17 15128
spec 15110 5 15129
spec 15099 1 15130
mp 653 15131 1780
mp 265 15091 15132
intro 15133
mp 15090 1780 15134
intro 15135
gen 15136
mp 15073 15087 15137
intro 15138
dne 15139
gen 15140
gen 15141
gen 15142
mp 749 15071 15143
intro 15144
mp 256 1780 1780
intro 15146
intro 15147
mp 652 1780 15148
intro 15149
dne 15150
mp 256 1780 15151
mp 650 1780 1780
intro 15153
intro 15154
mp 652 1780 15155
intro 15156
dne 15157
spec 668 1 1780
= 266 1
+ 9014 17
= 15161 42
= 1032 665
spec 66 252 1780
spec 15163 1 15164
refl 646
law 15166
subst 15162 645 257 15165 15167
= 1 15161
subst 15169 646 127 1780 15167
subst 15160 646 258 15168 15170
mp 259 15159 15171
intro 15172
mp 670 1780 15173
intro 15174
gen 15175
mp 649 15158 15176
intro 15177
dne 15178
mp 262 15152 15179
intro 15180
intro 15181
gen 15182
gen 15183
gen 15184
gen 15185
mp 743 15145 15186
intro 15187
= 631 168
imp 15189 89
all 15190
imp 15191 89
imp 15192 89
imp 630 15193
imp 15194 89
imp 15195 89
all 15196
imp 15197 89
imp 736 15198
all 15199
= 7 168
imp 15201 89
all 15202
imp 15203 89
+ 12907 5
= 15205 0
imp 15206 89
all 15207
imp 15208 89
imp 15209 89
imp 15204 15210
imp 15211 89
imp 15212 89
all 15213
imp 15214 89
ind 736
+ 58 0
= 15217 0
imp 15218 89
all 15219
imp 15220 89
imp 15221 89
imp 488 15222
imp 15223 89
spec 15213 0 1780
* 193 0
+ 15226 0
= 15227 0
spec 15219 0 1780
* 6 0
+ 15230 0
= 15231 1
mul0 193
law 15233
add0 15226
law 15235
subst 15232 15226 0 15234 15236
mp 15228 15229 15237
intro 15238
mp 15221 13723 15239
intro 15240
mp 15224 15225 15241
intro 15242
mp 15215 15216 15243
+ 602 5
= 15245 334
imp 15246 89
all 15247
imp 15248 89
imp 15249 89
imp 11206 15250
imp 15251 89
imp 15252 89
all 15253
imp 15254 89
mp 730 1780 1780
intro 15256
intro 15257
mp 732 1780 15258
intro 15259
dne 15260
+ 12315 5
= 15262 425
imp 15263 89
all 15264
imp 15265 89
imp 15266 89
imp 11293 15267
imp 15268 89
imp 15269 89
all 15270
imp 15271 89
imp 1344 89
= 6905 425
imp 15274 89
all 15275
imp 15276 89
+ 602 168
= 15278 334
imp 15279 89
all 15280
imp 15281 89
imp 15282 89
imp 15277 15283
imp 15284 89
spec 15270 6 1780
imp 12138 89
= 1265 5
imp 15288 89
all 15289
imp 15290 89
imp 15287 15291
imp 2347 15292
spec 210 6 1780
spec 15293 334 15294
mp 8254 15295 1780
mp 15273 15296 1780
mp 15277 1780 15297
+ 618 6
= 15299 168
spec 15280 1 1780
+ 426 168
= 15302 1
s 631
+ 426 17
s 15305
= 15306 193
refl 15304
law 15308
subst 15307 631 17 1780 15309
addS 618 5
law 15311
subst 15303 15304 168 15310 15312
mp 15300 15301 15313
intro 15314
mp 15282 15298 15315
intro 15316
mp 15285 15286 15317
intro 15318
mp 15272 1780 15319
intro 15320
+ 602 0
= 15322 334
imp 15323 89
all 15324
imp 15325 89
imp 15326 89
imp 9118 15327
imp 15328 89
spec 15270 0 1780
spec 488 112 1780
mp 9118 1780 15331
* 334 193
+ 15333 0
= 15334 168
spec 15324 193 1780
* 425 6
+ 15337 0
= 15338 1
+ 618 334
+ 426 425
= 15341 1
+ 64 1
+ 64 168
= 15343 15344
= 1 425
subst 2834 6 334 1780 2836
refl 334
law 15348
subst 15346 334 6 15347 15349
+ 58 6
refl 15351
law 15352
subst 15345 6 334 15350 15353
subst 15342 15299 168 15313 15354
mulS 334 1
law 15356
add0 15333
law 15358
subst 15339 15333 15340 15357 15359
subst 15339 15340 168 15355 15360
mp 15335 15336 15361
intro 15362
mp 15326 15332 15363
intro 15364
mp 15329 15330 15365
intro 15366
mp 15272 1780 15367
intro 15368
mp 15273 15321 15369
intro 15370
dne 15371
mp 15272 1780 15372
intro 15373
gen 15374
mp 729 15261 15375
intro 15376
dne 15377
intro 15378
mp 630 1780 1780
intro 15380
intro 15381
mp 732 1780 15382
intro 15383
dne 15384
mp 630 15379 15385
mp 15255 1780 15386
intro 15387
gen 15388
mp 735 1780 15389
intro 15390
dne 15391
intro 15392
gen 15393
mp 15200 15244 15394
gen 15395
mp 738 15188 15396
intro 15397
= 5 51
= 17 51
= 565 6866
imp 15401 89
all 15402
imp 15403 89
+ 6871 127
= 112 15405
imp 15406 89
all 15407
imp 15408 89
imp 15409 89
imp 15404 15410
imp 15411 89
= 112 1
imp 6879 15413
imp 15412 15414
= 169 6828
imp 15416 89
all 15417
imp 15418 89
+ 6833 17
= 127 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15419 15425
imp 15426 89
= 7 6828
imp 15428 89
all 15429
imp 15430 89
+ 6833 5
= 127 15432
imp 15433 89
all 15434
imp 15435 89
imp 15436 89
imp 15431 15437
imp 15438 89
imp 15439 104
imp 15427 15440
all 15441
= 400 666
imp 15443 89
all 15444
imp 15445 89
imp 15446 89
imp 664 15447
imp 15448 89
= 400 678
imp 15450 89
all 15451
imp 15452 89
imp 15453 89
imp 677 15454
imp 15455 89
imp 15456 104
imp 15449 15457
all 15458
all 15459
all 15460
spec 691 5 1780
spec 15461 1 15462
spec 689 0 15463
spec 15442 17 15464
spec 15415 51 15465
mp 347 15466 1780
mp 246 15467 1780
intro 15468
mp 347 1780 1780
intro 15470
intro 15471
mp 712 1780 15472
intro 15473
dne 15474
mp 347 15469 15475
intro 15476
mp 711 1780 1780
intro 15478
intro 15479
mp 712 1780 15480
intro 15481
dne 15482
mp 711 15477 15483
intro 15484
mp 713 1780 1780
intro 15486
intro 15487
mp 715 1780 15488
intro 15489
dne 15490
mp 713 15485 15491
intro 15492
mp 715 1780 7508
intro 15494
dne 15495
mp 246 15493 15496
intro 15497
mp 716 15498 1780
mp 15400 1780 15499
intro 15500
gen 15501
mp 718 1780 15502
intro 15503
dne 15504
mp 15399 1780 15505
intro 15506
gen 15507
mp 721 1780 15508
intro 15509
dne 15510
intro 15511
gen 15512
gen 15513
mp 726 15398 15514
intro 15515
+ 1032 17
= 15517 266
imp 15518 89
all 15519
imp 15520 89
imp 15521 89
imp 664 15522
imp 15523 89
+ 9171 112
= 15525 400
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 8995 15530
imp 15531 89
= 7 8347
imp 15533 89
all 15534
imp 15535 89
+ 9171 5
= 15537 400
imp 15538 89
all 15539
imp 15540 89
imp 15541 89
imp 15536 15542
imp 15543 89
imp 15544 4859
imp 15532 15545
+ 9183 17
= 15547 314
imp 15548 89
all 15549
imp 15550 89
imp 15551 89
imp 8382 15552
imp 15553 89
= 7 8378
imp 15555 89
all 15556
imp 15557 89
+ 9183 5
= 15559 314
imp 15560 89
all 15561
imp 15562 89
imp 15563 89
imp 15558 15564
imp 15565 89
imp 15566 104
imp 15554 15567
all 15568
= 619 405
imp 15570 89
all 15571
imp 15572 89
imp 15573 89
imp 617 15574
imp 15575 89
= 631 405
imp 15577 89
all 15578
imp 15579 89
imp 15580 89
imp 630 15581
imp 15582 89
imp 15583 104
imp 15576 15584
all 15585
all 15586
spec 643 127 1780
spec 15587 251 15588
spec 15569 5 15589
spec 15546 1 15590
+ 8352 5
= 400 15592
imp 15593 89
all 15594
imp 15595 89
imp 15596 89
imp 15536 15597
imp 15598 89
imp 15599 15544
+ 9205 5
= 15601 314
imp 15602 89
all 15603
imp 15604 89
imp 15605 89
imp 1075 15606
imp 15607 89
imp 1084 15608
all 15609
= 405 258
imp 15611 89
all 15612
imp 15613 89
imp 15614 89
imp 256 15615
imp 15616 89
= 646 405
imp 15618 89
all 15619
imp 15620 89
imp 15621 89
imp 256 15622
imp 15623 89
imp 15617 15624
all 15625
all 15626
spec 657 127 1780
spec 15627 112 15628
spec 15610 17 15629
spec 15600 5 15630
mp 673 15631 1780
mp 15524 15591 15632
spec 15600 1 15630
mp 685 15634 1780
mp 15098 15633 15635
intro 15636
intro 15637
gen 15638
gen 15639
gen 15640
gen 15641
gen 15642
mp 692 15516 15643
intro 15644
mp 264 1780 15148
intro 15646
dne 15647
mp 256 1780 15648
spec 15519 1 1780
= 15161 1
subst 15651 258 127 8936 15168
mp 647 15650 15652
intro 15653
mp 15521 1780 15654
intro 15655
gen 15656
mp 261 8926 15657
intro 15658
dne 15659
mp 650 15649 15660
intro 15661
intro 15662
gen 15663
gen 15664
gen 15665
gen 15666
mp 658 15645 15667
intro 15668
imp 604 89
all 15670
= 600 15305
= 9549 4492
= 127 112
imp 15673 15674
= 4471 13
= 266 5
imp 15676 15677
all 15678
spec 46 112 1780
spec 15679 17 15680
spec 15675 426 15681
+ 12776 127
= 15683 1
= 400 1
+ 12315 112
+ 12776 112
= 15686 15687
imp 456 4859
imp 121 15689
spec 214 5 1780
spec 15690 1 15691
= 335 533
imp 15693 89
all 15694
imp 15695 89
= 565 750
imp 15697 89
all 15698
imp 15699 89
+ 534 112
= 15701 400
+ 12315 127
= 15703 400
imp 15704 204
imp 15702 15705
imp 15700 15706
= 2527 2596
imp 15708 89
all 15709
imp 15710 89
+ 1601 127
= 15712 314
* 750 1
+ 15714 266
= 15715 314
imp 15716 204
imp 15713 15717
imp 15711 15718
all 15719
= 2595 2657
imp 15721 89
all 15722
imp 15723 89
+ 2597 266
= 15725 405
* 2596 1
+ 15727 17
= 15728 405
imp 15729 204
imp 15726 15730
imp 15724 15731
all 15732
all 15733
= 565 2719
imp 15735 89
all 15736
imp 15737 89
+ 2658 112
= 15739 513
* 2657 1
+ 15741 17
= 15742 513
imp 15743 204
imp 15740 15744
imp 15738 15745
all 15746
all 15747
all 15748
= 600 1345
= 603 1345
imp 15751 204
imp 15750 15752
imp 599 15753
all 15754
all 15755
all 15756
all 15757
spec 612 266 1780
spec 15758 127 15759
spec 15749 17 15760
spec 15734 112 15761
spec 15720 1 15762
spec 15707 5 15763
mp 15696 15764 1780
mp 604 15765 1780
mp 601 15766 1780
mp 108 15692 15767
= 2527 750
imp 15769 89
all 15770
imp 15771 89
= 15683 400
= 15686 400
imp 15774 456
imp 15773 15775
imp 15772 15776
= 2595 2596
imp 15778 89
all 15779
imp 15780 89
+ 1601 266
= 15782 314
+ 15714 127
= 15784 314
imp 15785 204
imp 15783 15786
imp 15781 15787
all 15788
= 7255 2657
imp 15790 89
all 15791
imp 15792 89
+ 2597 400
= 15794 405
imp 15795 15730
imp 15793 15796
all 15797
all 15798
spec 15749 112 15760
spec 15799 17 15800
spec 15789 5 15801
spec 15777 1 15802
mp 599 15803 1780
mp 601 15804 1780
mp 604 15805 1780
mp 204 15768 15806
subst 4379 5 1 15807 4381
subst 3577 1 5 15808 3579
refl 15305
law 15810
subst 15688 5 1 15809 15811
= 1 15701
refl 603
law 15814
subst 15813 603 266 1780 15815
subst 15685 603 15305 15812 15816
subst 15684 266 15305 15817 1780
mp 15672 15682 15818
mp 5037 1780 15819
intro 15820
gen 15821
mp 15671 1780 15822
intro 15823
dne 15824
mp 37 1780 15825
intro 15826
gen 15827
mp 622 1780 15828
intro 15829
dne 15830
intro 15831
mp 635 1780 1780
intro 15833
intro 15834
mp 637 1780 15835
intro 15836
dne 15837
mp 635 15832 15838
intro 15839
mp 637 1780 15382
intro 15841
dne 15842
mp 630 15840 15843
intro 15844
mp 638 15845 1780
intro 15846
mp 623 1780 1780
intro 15848
intro 15849
mp 625 1780 15850
intro 15851
dne 15852
mp 623 15847 15853
intro 15854
mp 617 1780 1780
intro 15856
intro 15857
mp 625 1780 15858
intro 15859
dne 15860
mp 617 15855 15861
intro 15862
mp 626 15863 1780
intro 15864
intro 15865
gen 15866
gen 15867
gen 15868
gen 15869
mp 644 15669 15870
intro 15871
s 15683
+ 15873 1
= 15874 15683
imp 15875 89
all 15876
imp 15877 89
spec 181 600 1780
+ 15701 1
= 15880 15683
imp 15881 89
all 15882
imp 15883 89
= 15874 15701
imp 15885 89
all 15886
imp 15887 89
+ 14976 266
s 15889
+ 15890 1
+ 14502 127
= 15891 15892
imp 15893 89
all 15894
imp 15895 89
+ 15892 1
= 15897 5
imp 15898 89
all 15899
imp 15900 89
= 15891 5
imp 15902 89
all 15903
imp 15904 89
imp 15901 15905
imp 15896 15906
* 2596 127
+ 15908 400
s 15909
+ 15910 1
= 15911 17
imp 15912 89
all 15913
imp 15914 89
= 15911 5
imp 15916 89
all 15917
imp 15918 89
imp 108 15919
imp 15915 15920
all 15921
s 600
spec 125 15923 1780
spec 15922 603 15924
spec 15907 600 15925
+ 12776 533
+ 15927 1
= 15928 15701
imp 15929 89
all 15930
imp 15931 89
= 15874 15927
imp 15933 89
all 15934
imp 15935 89
+ 14976 750
= 15891 15937
imp 15938 89
all 15939
imp 15940 89
+ 15937 1
= 15942 5
imp 15943 89
all 15944
imp 15945 89
imp 15946 15905
imp 15941 15947
spec 15922 15341 15924
spec 15948 603 15949
+ 12776 425
+ 15951 1
= 15952 15927
imp 15953 89
all 15954
imp 15955 89
= 15874 15951
imp 15957 89
all 15958
imp 15959 89
+ 14976 533
= 15891 15961
imp 15962 89
all 15963
imp 15964 89
+ 15961 1
= 15966 5
imp 15967 89
all 15968
imp 15969 89
imp 15970 15905
imp 15965 15971
+ 426 334
spec 15922 15973 15924
spec 15972 15341 15974
= 15923 15973
= 15873 1
imp 15977 15905
spec 110 15923 1780
spec 15978 15973 15979
= 1 15951
addS 426 112
law 15982
refl 15973
law 15984
subst 15981 15973 15923 15983 15985
mp 15976 15980 15986
mp 15960 15975 15987
+ 12776 1
= 15989 12776
imp 15990 89
all 15991
imp 15992 89
+ 14976 1
= 15994 14976
imp 15995 89
all 15996
imp 15997 89
+ 14976 5
= 15966 15999
imp 16000 89
all 16001
imp 16002 89
imp 2535 16003
imp 15998 16004
+ 15908 1
= 16006 15908
imp 16007 89
all 16008
imp 16009 89
+ 15908 17
+ 16011 1
+ 15908 5
= 16012 16013
imp 16014 89
all 16015
imp 16016 89
imp 108 16017
imp 16010 16018
all 16019
+ 7369 1
= 16021 112
imp 16022 89
all 16023
imp 16024 89
+ 7369 17
+ 16026 1
= 16027 135
imp 16028 89
all 16029
imp 16030 89
imp 108 16031
imp 16025 16032
all 16033
all 16034
spec 144 426 1780
spec 16035 426 16036
spec 16020 334 16037
spec 16005 425 16038
spec 92 426 1780
mp 15993 16039 16040
mp 599 16041 1780
mp 15956 15988 16042
mp 15936 15950 16043
+ 534 1
= 16045 15701
imp 16046 89
all 16047
imp 16048 89
= 15928 534
imp 16050 89
all 16051
imp 16052 89
= 15942 14502
imp 16054 89
all 16055
imp 16056 89
= 14503 5
imp 16058 89
all 16059
imp 16060 89
imp 16061 15946
imp 16057 16062
+ 15908 2596
+ 16064 1
= 16065 17
imp 16066 89
all 16067
imp 16068 89
= 16065 5
imp 16070 89
all 16071
imp 16072 89
imp 108 16073
imp 16069 16074
all 16075
spec 125 15341 1780
spec 16076 602 16077
spec 16063 603 16078
* 533 168
+ 16080 1
= 16081 534
imp 16082 89
all 16083
imp 16084 89
= 15928 16080
imp 16086 89
all 16087
imp 16088 89
* 750 334
= 15942 16090
imp 16091 89
all 16092
imp 16093 89
+ 16090 1
= 16095 5
imp 16096 89
all 16097
imp 16098 89
imp 16099 15946
imp 16094 16100
spec 16076 15337 16077
spec 16101 602 16102
= 15341 15337
= 15927 1
imp 16105 15946
spec 110 15341 1780
spec 16106 15337 16107
= 1 16080
mulS 425 5
law 16110
refl 15337
law 16112
subst 16109 15337 15341 16111 16113
mp 16104 16108 16114
mp 16089 16103 16115
= 16095 1601
imp 16117 89
all 16118
imp 16119 89
imp 2347 16120
imp 14975 16121
= 7255 2596
imp 16123 89
all 16124
imp 16125 89
= 14516 2597
imp 16127 89
all 16128
imp 16129 89
imp 108 16130
imp 16126 16131
all 16132
= 7268 112
imp 16134 89
all 16135
imp 16136 89
* 2657 17
+ 16138 1
= 16139 148
imp 16140 89
all 16141
imp 16142 89
imp 108 16143
imp 16137 16144
all 16145
all 16146
spec 157 425 1780
spec 16147 425 16148
spec 16133 6 16149
spec 16122 1 16150
mp 14971 16151 15009
mp 186 16152 1780
mp 16085 16116 16153
mp 16053 16079 16154
= 603 603
spec 16047 17 1780
mp 16156 16157 15815
intro 16158
mp 16049 16155 16159
mp 15932 16044 16160
mp 15888 15926 16161
= 603 600
= 15701 1
imp 16164 15901
spec 110 603 1780
spec 16165 600 16166
= 1 15683
refl 600
law 16169
subst 16168 600 266 1780 16170
subst 16164 266 600 16171 1780
mp 16163 16167 16172
mp 15884 16162 16173
mp 15878 15879 16174
intro 16175
imp 204 89
spec 220 5 5658
mp 16177 16178 1780
mp 186 16176 16179
intro 16180
dne 16181
intro 16182
intro 16183
intro 16184
gen 16185
gen 16186
gen 16187
gen 16188
gen 16189
gen 16190
mp 613 15872 16191
intro 16192
mp 506 1780 5786
= 113 0
imp 16195 89
all 16196
imp 16197 89
imp 1117 227
imp 945 16199
spec 2819 17 2820
spec 16200 0 16201
mp 501 16202 1780
imp 15413 1117
spec 110 17 1780
spec 16204 0 16205
mp 507 16206 1780
mp 16198 16203 16207
mp 1302 5955 16208
intro 16209
dne 16210
intro 16211
mp 508 1780 16212
spec 576 1 1780
mp 461 5614 1780
intro 16215
mp 464 5814 16216
intro 16217
mp 467 16214 16218
intro 16219
intro 16220
intro 16221
mp 580 16213 16222
intro 16223
mp 583 16194 16224
intro 16225
intro 16226
intro 16227
intro 16228
intro 16229
intro 16230
gen 16231
gen 16232
gen 16233
gen 16234
mp 595 16193 16235
intro 16236
mp 186 1780 16179
intro 16238
dne 16239
intro 16240
gen 16241
gen 16242
mp 493 16237 16243
intro 16244
imp 97 488
spec 175 0 1780
spec 16246 1 16247
mp 97 16248 5284
gen 16249
mp 489 16245 16250
intro 16251
mp 475 1780 1780
intro 16253
intro 16254
mp 477 1780 16255
intro 16256
dne 16257
mp 472 1780 1780
intro 16259
intro 16260
mp 474 16258 16261
intro 16262
dne 16263
mp 388 16264 1780
mp 392 16265 1780
intro 16266
intro 16267
intro 16268
gen 16269
gen 16270
gen 16271
mp 484 16252 16272
intro 16273
imp 711 290
imp 16275 89
imp 16276 89
imp 246 16277
imp 16278 89
imp 16279 89
all 16280
imp 16281 89
imp 16282 89
all 16283
imp 16284 89
= 7 6865
imp 16286 89
all 16287
imp 16288 89
imp 16289 89
imp 227 16290
imp 16291 89
imp 16292 89
imp 16285 16293
imp 16294 89
spec 371 51 1780
spec 301 5 1780
mp 16285 1780 16297
= 1 6865
refl 232
law 16300
subst 16299 232 5 11006 16301
subst 186 5 232 16302 1780
mp 16289 8213 16303
intro 16304
mp 16292 16298 16305
intro 16306
mp 16295 16296 16307
intro 16308
intro 16309
intro 16310
mp 375 5944 16311
intro 16312
mp 378 5728 16313
intro 16314
intro 16315
gen 16316
gen 16317
mp 384 16274 16318
intro 16319
= 51 239
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 237 16325
imp 16326 89
= 51 258
imp 16328 89
all 16329
imp 16330 89
imp 16331 89
imp 256 16332
imp 16333 89
s 457
+ 16335 1
= 16336 272
imp 16337 89
all 16338
imp 16339 89
+ 277 457
= 51 16341
imp 16342 89
all 16343
imp 16344 89
imp 16345 89
imp 16340 16346
imp 16347 89
imp 16334 16348
imp 250 16349
all 16350
all 16351
imp 16327 89
imp 16352 16353
imp 16354 89
imp 16355 89
imp 16327 16356
imp 16357 89
imp 16358 89
all 16359
imp 16360 89
spec 299 51 1780
s 11704
= 231 16363
imp 16364 89
all 16365
imp 16366 89
* 1 16363
+ 16368 51
= 51 16369
imp 16370 89
all 16371
imp 16372 89
imp 16373 89
imp 16367 16374
imp 16375 89
* 168 51
s 16377
= 7 16378
imp 16379 89
all 16380
imp 16381 89
* 1 16378
+ 16383 5
= 51 16384
imp 16385 89
all 16386
imp 16387 89
imp 16388 89
imp 16382 16389
imp 16390 89
+ 14348 1
* 270 51
s 16393
= 16392 16394
imp 16395 89
all 16396
imp 16397 89
* 1 16394
+ 16399 360
= 51 16400
imp 16401 89
all 16402
imp 16403 89
imp 16404 89
imp 16398 16405
imp 16406 89
imp 16391 16407
imp 250 16408
all 16409
all 16410
imp 16376 89
imp 16411 16412
imp 16413 89
imp 16414 89
imp 16376 16415
imp 16416 89
spec 16359 51 1780
+ 230 0
= 16419 16363
spec 16365 0 1780
= 16419 1
+ 51 51
= 1 16363
= 16363 1
= 1 16423
= 16423 1
+ 51 0
s 16428
= 16429 193
add0 51
law 16431
refl 16429
law 16433
subst 16430 16428 51 16432 16434
addS 51 0
law 16436
subst 16427 16429 230 16435 16437
refl 16423
law 16439
subst 16426 16423 230 16438 16440
= 16363 193
refl 16363
law 16443
subst 16442 11704 51 11719 16444
subst 16425 230 16423 16441 16445
subst 16424 16363 16423 16446 16444
+ 16423 0
add0 16423
law 16449
= 16419 12173
refl 16419
law 16452
subst 16451 230 16423 16441 16453
subst 16422 16448 16423 16450 16454
subst 16422 16423 16363 16447 16455
mp 16420 16421 16456
intro 16457
mp 16367 1780 16458
* 0 16363
+ 16460 51
= 51 16461
spec 16371 0 1780
= 1 16461
= 16461 1
+ 0 51
spec 3 51 1780
= 16461 12168
= 16460 1
* 0 16423
spec 49 16423 1780
= 16460 48
refl 16460
law 16473
subst 16472 16363 16423 16446 16474
subst 16469 16470 0 16471 16475
refl 16461
law 16477
subst 16468 16460 0 16476 16478
subst 16465 16466 51 16467 16479
subst 16464 16461 51 16480 16478
mp 16462 16463 16481
intro 16482
mp 16373 16459 16483
intro 16484
mp 16376 1780 16485
mp 16411 1780 8304
mp 16376 16487 16485
intro 16488
mp 16414 16486 16489
intro 16490
mp 16417 16418 16491
intro 16492
mp 16361 16362 16493
intro 16494
gen 16495
mp 302 16320 16496
intro 16497
mp 227 3570 1780
mp 3566 16499 3580
intro 16500
mp 192 5843 16501
intro 16502
gen 16503
mp 229 16498 16504
intro 16505
imp 3577 89
spec 209 5 11410
imp 914 456
spec 206 5 1780
spec 16509 1 16510
mp 200 16511 1780
mp 204 16508 16512
spec 13911 1 13912
subst 3577 1 5 1780 3579
mp 104 16514 16515
mp 108 1780 16516
intro 16517
mp 16507 16513 16518
intro 16519
gen 16520
gen 16521
mp 222 16506 16522
intro 16523
spec 2930 1 2931
spec 2360 5 16525
spec 7193 1 7194
mp 108 16527 1780
mp 187 16528 1780
mp 186 16526 16529
mp 204 16530 1780
mp 2920 2921 16531
intro 16532
dne 16533
intro 16534
intro 16535
gen 16536
gen 16537
mp 215 16524 16538
intro 16539
spec 840 1 1780
+ 425 5
= 16542 1
= 1 133
refl 135
law 16545
subst 16544 135 17 1780 16546
subst 2935 17 135 16547 2947
= 16542 128
+ 51 4492
+ 112 193
+ 127 6
= 1 16552
= 16552 1
+ 127 9761
= 16555 1
+ 51 4545
= 16557 223
spec 9991 1 9992
refl 4524
law 16560
subst 16558 113 4492 16559 16561
+ 127 223
+ 51 128
= 16563 16564
spec 10003 51 10004
spec 16565 1 16566
subst 16556 4524 16550 16562 16567
= 16552 128
refl 16551
law 16570
subst 16569 193 223 12187 16571
subst 16554 4523 16550 16568 16572
subst 16553 16551 16550 16573 16571
+ 4465 1
+ 4521 5
= 16576 1
+ 4521 1
= 16578 16564
spec 11579 112 11580
spec 16579 1 16580
subst 16577 4524 16550 16562 16581
= 16542 13
refl 335
law 16584
subst 16583 334 4465 10593 16585
subst 16543 16575 16550 16582 16586
subst 16543 16550 16551 16574 16587
subst 16549 193 5 5861 16588
subst 16543 135 17 16548 16589
mp 2355 16541 16590
intro 16591
mp 842 1780 16592
intro 16593
gen 16594
mp 196 5844 16595
intro 16596
dne 16597
mp 2358 1780 16598
intro 16599
= 112 113
subst 16601 0 1 3580 4213
subst 15413 25 5 1780 16602
mp 37 1780 16603
intro 16604
dne 16605
mp 2358 1780 16606
intro 16607
mp 192 16600 16608
intro 16609
dne 16610
mp 2358 1780 16611
intro 16612
gen 16613
mp 107 1780 16614
intro 16615
dne 16616
intro 16617
intro 16618
gen 16619
gen 16620
mp 211 16540 16621
intro 16622
= 8 168
imp 16624 89
all 16625
imp 16626 89
imp 490 16627
all 16628
imp 206 16629
all 16630
imp 97 89
imp 16632 1306
all 16633
ind 206
mp 97 1780 5284
intro 16636
dne 16637
intro 16638
gen 16639
mp 16634 16635 16640
= 25 334
imp 16642 89
all 16643
imp 16644 89
imp 5888 564
spec 16646 1 1780
mp 121 2548 1780
subst 2524 193 5 5861 16648
mp 2358 1780 16649
intro 16650
mp 914 16647 16651
mp 456 5593 16652
subst 6122 193 5 5861 16653
mp 16645 1780 16654
intro 16655
gen 16656
mp 196 5844 16657
intro 16658
dne 16659
mp 16627 1780 16660
intro 16661
spec 97 6 1780
subst 1263 0 1 3580 16663
mp 16627 1780 16664
intro 16665
mp 192 16662 16666
intro 16667
dne 16668
intro 16669
gen 16670
intro 16671
gen 16672
mp 16631 16641 16673
mp 207 16623 16674
intro 16675
= 193 0
imp 16677 89
= 6 193
imp 16679 89
all 16680
imp 16681 89
imp 16678 16682
imp 198 16683
all 16684
imp 307 89
= 0 193
imp 16687 89
all 16688
imp 16689 89
imp 16686 16690
ind 198
mp 307 1780 5287
intro 16693
dne 16694
intro 16695
mp 16691 16692 16696
= 193 193
spec 16680 1 1780
refl 193
law 16700
mp 16698 16699 16701
intro 16702
intro 16703
intro 16704
gen 16705
mp 16685 16697 16706
mp 199 16676 16707
intro 16708
mp 186 16526 1780
spec 110 1 1780
spec 109 5 16711
subst 4379 5 1 1780 4381
mp 3577 16712 16713
mp 204 16710 16714
mp 2920 2921 16715
intro 16716
intro 16717
gen 16718
gen 16719
mp 190 16709 16720
intro 16721
nz 1
law 16723
+ 5 193
= 16725 12143
+ 1 6
= 16727 12173
imp 16728 1254
+ 1 168
= 16730 13
= 168 5
imp 16731 16732
all 16733
spec 46 193 1780
spec 16734 0 16735
spec 16729 5 16736
+ 17 6
= 16738 1
= 1 4206
refl 12143
law 16741
subst 16740 12143 5 12147 16742
subst 12123 5 12143 16743 1780
+ 17 9761
= 16745 1
+ 17 223
= 16747 12132
spec 9845 51 9846
spec 16748 1 16749
subst 16746 11048 12120 12130 16750
= 16738 25
refl 16725
law 16753
subst 16752 193 223 12187 16754
subst 16739 11047 12120 16751 16755
subst 16739 12120 7 12162 16756
subst 16739 7 12143 16744 16757
mp 16726 16737 16758
mp 16677 16724 16759
mp 89 1780 16760
intro 16761
gen 16762
mp 179 1780 16763
intro 16764
dne 16765
intro 16766
gen 16767
mp 182 16722 16768
intro 16769
spec 14016 1 1780
+ 334 5
= 16772 193
= 1 135
refl 25
law 16775
subst 16774 25 5 1780 16776
subst 4379 5 25 16777 4381
= 16772 1
+ 51 42
s 25
s 135
= 1 16782
= 16782 1
+ 42 51
+ 5 112
+ 16786 51
= 16787 1
+ 1 4463
spec 11049 17 11051
+ 1 4491
+ 5 4496
= 16792 8
refl 16791
law 16794
subst 16793 4491 4463 4495 16795
+ 16786 1
= 16797 9843
spec 22 17 9545
spec 16798 51 16799
subst 16788 16791 16789 16796 16800
subst 16788 16789 16780 16790 16801
s 42
= 1 16787
+ 42 0
s 16805
+ 16786 0
s 16807
= 16808 193
add0 42
law 16810
refl 16806
law 16812
subst 16809 16805 42 16811 16813
addS 42 0
law 16815
subst 16788 16806 16803 16814 16816
refl 16785
law 16818
subst 16804 16785 16803 16817 16819
= 16782 193
spec 4493 1 4494
refl 16781
law 16823
subst 16821 25 42 16822 16824
subst 16784 16803 16785 16820 16825
subst 16784 16785 16780 16802 16826
subst 16783 16781 16780 16827 16824
+ 4465 5
= 16829 1
+ 51 135
= 16831 223
refl 12132
law 16833
subst 16832 25 42 16822 16834
= 16575 4524
spec 11579 17 11580
spec 16836 1 16837
subst 16830 12132 16780 16835 16838
= 16772 13
refl 169
law 16841
subst 16840 168 4463 4511 16842
subst 16779 12131 16780 16839 16843
subst 16779 16780 16781 16828 16844
subst 16773 25 5 16778 16845
mp 170 16771 16846
intro 16847
mp 14018 1780 16848
intro 16849
gen 16850
mp 107 1780 16851
intro 16852
dne 16853
intro 16854
gen 16855
gen 16856
mp 176 16770 16857
intro 16858
spec 130 1 1780
+ 113 5
= 16861 18
= 4546 113
= 4545 112
imp 16863 16864
= 7770 8
= 7769 5
imp 16866 16867
all 16868
spec 40 113 1780
spec 16869 17 16870
spec 16865 5 16871
+ 4545 17
= 16873 1
+ 1 16786
+ 133 5
= 1 16876
= 16876 1
+ 4458 5
= 16879 1
+ 5 4492
spec 32 112 9861
+ 17 4545
= 16883 25
refl 9843
law 16885
subst 16884 113 4492 16559 16886
+ 4458 1
+ 17 128
= 16888 16889
spec 9502 112 9503
spec 16890 1 16891
subst 16880 9843 16881 16887 16892
subst 16880 16881 16875 16882 16893
= 16876 13
spec 9991 5 9992
refl 159
law 16897
subst 16895 135 16786 16896 16898
subst 16878 16797 16875 16894 16899
subst 16877 159 16875 16900 16898
+ 4492 5
+ 5 127
+ 16903 17
= 16904 1
+ 1 135
+ 5 133
= 16907 8
refl 16906
law 16909
subst 16908 135 16786 16896 16910
+ 16903 1
= 16912 4527
spec 22 112 9545
spec 16913 5 16914
subst 16905 16906 16875 16911 16915
= 16873 42
refl 16861
law 16918
subst 16917 113 4492 16559 16919
subst 16874 16902 16875 16916 16920
subst 16874 16875 159 16901 16921
subst 16874 159 18 1780 16922
mp 16862 16872 16923
mp 114 16860 16924
intro 16925
mp 132 1780 16926
intro 16927
gen 16928
mp 162 1780 16929
intro 16930
dne 16931
intro 16932
gen 16933
gen 16934
gen 16935
mp 167 16859 16936
intro 16937
= 14418 146
imp 16939 89
all 16940
imp 16941 89
= 14430 1555
imp 16943 89
all 16944
imp 16945 89
+ 360 3602
+ 1555 16947
= 16948 146
spec 16944 16947 1780
+ 6691 64
+ 4305 16951
= 16952 800
= 1 9389
refl 1037
law 16955
subst 16954 1037 127 1780 16956
subst 8933 127 1037 16957 8935
* 9389 5
+ 6691 16959
+ 4305 16960
* 9389 1
= 16961 16962
= 1 4545
refl 113
law 16965
subst 16964 113 17 1780 16966
subst 2935 17 113 16967 2947
= 16961 1
+ 360 1219
+ 4219 16970
+ 64 16971
* 1037 113
* 9389 4545
= 1 16974
= 16974 1
+ 5 266
* 16977 4492
+ 17 400
* 16979 16903
= 16980 1
+ 64 360
+ 4219 1219
+ 16982 16983
+ 1307 6691
+ 693 6599
+ 16985 16986
= 16987 1
+ 360 16983
+ 64 16989
+ 6691 16986
+ 1307 16991
= 16992 10256
+ 6691 9472
+ 693 11564
= 16994 16995
spec 12595 4219 12596
spec 16996 1219 16997
refl 16990
law 16999
subst 16993 16989 16971 16998 17000
+ 16985 1
+ 1307 11564
= 17002 17003
spec 10366 360 10367
spec 17004 16983 17005
subst 16988 16990 16972 17001 17006
* 5 4492
* 266 4492
+ 17008 17009
* 17 16903
* 400 16903
+ 17011 17012
= 17013 1
+ 16982 17009
+ 16985 17012
= 17016 17002
= 17012 1
+ 3607 1555
+ 10068 4305
= 17020 1
+ 4219 1555
+ 693 4305
= 17023 9472
spec 10075 112 10076
refl 17022
law 17026
subst 17024 1555 1219 17025 17027
+ 1 4305
= 17020 17029
refl 17019
law 17031
subst 17030 3607 4219 10077 17032
subst 17021 17022 16983 17028 17033
* 400 8
+ 10068 10074
= 17035 17036
* 314 8
* 314 5
+ 17039 12739
= 17038 17040
all 17041
spec 74 266 1780
spec 17042 1 17043
spec 17037 112 17044
subst 17018 17019 16983 17034 17045
refl 17015
law 17047
subst 17017 17009 16983 17046 17048
+ 1 17012
= 17013 17050
= 17011 1
+ 59 360
+ 69 6691
= 17054 12432
refl 17053
law 17056
subst 17055 59 64 11624 17057
spec 9614 1 9615
spec 72 112 17059
subst 17052 17053 16982 17058 17060
refl 17010
law 17062
subst 17051 17008 16982 17061 17063
subst 17014 17015 16984 17049 17064
* 16979 1
+ 70 10074
= 17066 17067
* 135 1
+ 884 59
= 17069 17070
all 17071
spec 80 5 1780
spec 17072 266 17073
spec 17068 4492 17074
subst 16981 17010 16984 17065 17075
subst 16981 16984 16972 17007 17076
* 16977 113
* 16979 4545
= 17079 17066
refl 17078
law 17081
subst 17080 113 4492 16559 17082
* 1 4545
= 16974 17084
spec 9706 5 9707
refl 16973
law 17087
subst 17085 1037 16977 17086 17088
subst 16976 17078 16978 17083 17089
subst 16976 16978 16972 17077 17090
subst 16975 16973 16972 17091 17088
+ 4219 360
+ 64 17093
+ 1219 17094
+ 693 6691
+ 1307 17096
+ 6599 17097
= 17098 1
+ 1219 17093
+ 64 17100
+ 6599 17096
+ 1307 17102
= 17103 10256
= 17102 1
+ 1219 360
+ 4219 17106
+ 6599 6691
+ 693 17108
= 17109 9472
+ 6599 1
+ 1 6599
= 17111 17112
spec 15 1219 1780
spec 17113 360 17114
refl 17107
law 17116
subst 17110 17106 16970 17115 17117
+ 6599 9472
+ 693 17111
= 17119 17120
+ 6626 8
+ 6626 1
+ 5 17123
= 17122 17124
all 17125
spec 34 1219 1780
spec 17126 4219 17127
spec 17121 360 17128
subst 17105 17107 16971 17118 17129
refl 17101
law 17131
subst 17104 17100 16971 17130 17132
+ 6599 10256
+ 1307 17111
= 17134 17135
spec 17126 64 17127
spec 17136 17093 17137
subst 17099 17101 16972 17133 17138
* 1037 1
+ 360 17140
+ 1219 17141
+ 6599 16960
= 17143 17111
= 16960 1
+ 64 4219
+ 360 17146
+ 1307 693
+ 6691 17148
= 17149 1
+ 360 4219
+ 64 17151
+ 6691 693
+ 1307 17153
= 17154 10256
spec 12433 4219 12434
refl 17152
law 17157
subst 17155 17151 17093 17156 17158
+ 6691 10256
= 17160 17003
spec 12595 64 12596
spec 17161 4219 17162
subst 17150 17152 17094 17159 17163
= 16960 11564
= 16959 1
* 16977 1
* 16979 5
= 17168 1
+ 59 3607
+ 69 10068
= 17171 1
+ 64 3607
+ 1307 10068
= 17174 10256
refl 17173
law 17176
subst 17175 3607 4219 10077 17177
= 17171 10081
refl 17170
law 17180
subst 17179 59 64 11624 17181
subst 17172 17173 17146 17178 17182
spec 17068 1 17074
subst 17169 17170 17146 17183 17184
= 16959 64
refl 17140
law 17187
subst 17186 1037 16977 17086 17188
subst 17166 17167 17146 17185 17189
refl 17141
law 17191
subst 17165 17140 17146 17190 17192
subst 17145 17147 17094 17164 17193
refl 17142
law 17195
subst 17144 17141 17094 17194 17196
+ 1 16960
= 16961 17198
+ 1555 17141
refl 17200
law 17201
subst 17199 1555 1219 17025 17202
subst 16969 17142 17095 17197 17203
subst 16969 17095 16972 17139 17204
subst 16969 16972 16973 17092 17205
subst 16963 113 17 16968 17206
subst 16953 1037 127 16958 17207
mp 16949 16950 17208
intro 17209
mp 16946 1780 17210
intro 17211
gen 17212
mp 116 1780 17213
intro 17214
dne 17215
mp 16942 1780 17216
intro 17217
gen 17218
mp 131 1780 17219
intro 17220
dne 17221
intro 17222
intro 17223
gen 17224
gen 17225
gen 17226
gen 17227
mp 158 16938 17228
intro 17229
+ 4455 1
= 17231 133
imp 17232 89
all 17233
imp 17234 89
+ 1558 1
= 17236 4455
imp 17237 89
all 17238
imp 17239 89
+ 4455 8
= 17241 133
spec 17238 8 1780
+ 1558 18
= 17244 4492
+ 9389 1
= 17244 17246
= 17244 1
+ 5 4518
+ 1 17249
+ 1037 113
+ 9389 4545
= 1 17252
= 17252 1
+ 16977 4492
+ 16979 16903
= 17256 1
+ 1 4518
+ 5 17258
spec 32 4518 9861
+ 266 4492
+ 5 17261
+ 400 16903
+ 17 17263
= 17264 25
= 17263 1
+ 1 4455
+ 5 1558
= 17268 8
spec 9706 112 9707
refl 17267
law 17271
subst 17269 4455 4518 17270 17272
+ 314 8
+ 5 1894
= 17274 17275
all 17276
spec 34 266 1780
spec 17277 1 17278
spec 4483 112 17279
subst 17266 17267 17258 17273 17280
refl 17262
law 17282
subst 17265 17261 17258 17281 17283
+ 16979 1
+ 17 1695
= 17285 17286
spec 9502 266 9503
spec 17287 4492 17288
subst 17257 17262 17259 17284 17289
subst 17257 17259 17250 17260 17290
+ 16977 113
+ 16979 4545
= 17293 17285
refl 17292
law 17295
subst 17294 113 4492 16559 17296
+ 1 4545
= 17252 17298
refl 17251
law 17300
subst 17299 1037 16977 17086 17301
subst 17254 17292 17255 17297 17302
subst 17254 17255 17250 17291 17303
subst 17253 17251 17250 17304 17301
+ 4518 13
+ 127 400
+ 17307 9555
= 17308 1
+ 1 16977
+ 112 17310
+ 5 16979
+ 127 17312
= 17313 1
+ 112 16977
+ 1 17315
+ 127 16979
+ 5 17317
= 17318 8
+ 127 25
= 17320 16889
spec 10003 5 10004
spec 17321 266 17322
refl 17316
law 17324
subst 17319 17315 17249 17323 17325
spec 4528 16977 10011
subst 17314 17316 17250 17326 17327
+ 266 13
+ 112 17329
+ 400 9555
+ 127 17331
= 17332 128
= 17331 1
+ 1 1037
+ 5 9389
= 17336 8
refl 17335
law 17338
subst 17337 1037 16977 17086 17339
spec 4483 5 17279
subst 17334 17335 17310 17340 17341
refl 17330
law 17343
subst 17333 17329 17310 17342 17344
+ 17307 1
+ 127 1695
= 17346 17347
+ 1037 1
= 17349 10000
all 17350
spec 23 112 1780
spec 17351 266 17352
spec 17348 13 17353
subst 17309 17330 17311 17345 17354
subst 17309 17311 17250 17328 17355
+ 4518 8
+ 17307 18
= 17358 17346
refl 17357
law 17360
subst 17359 8 13 9803 17361
+ 1 18
= 17244 17363
refl 17241
law 17365
subst 17364 4455 4518 17270 17366
subst 17248 17357 17306 17362 17367
subst 17248 17306 17250 17356 17368
subst 17248 17250 17251 17305 17369
subst 17247 113 17 16968 17370
subst 17245 1037 127 16958 17371
mp 17242 17243 17372
intro 17373
mp 17240 1780 17374
intro 17375
gen 17376
mp 116 1780 17377
intro 17378
dne 17379
mp 17235 1780 17380
intro 17381
gen 17382
mp 131 1780 17383
intro 17384
dne 17385
intro 17386
intro 17387
gen 17388
gen 17389
gen 17390
gen 17391
mp 145 17230 17392
intro 17393
= 4526 17
spec 2585 8 1780
+ 266 18
= 17397 1
= 17397 13
= 1 7769
subst 17400 4545 112 1780 7891
subst 5588 112 4545 17401 5590
+ 1 16903
+ 7769 5
= 1 17404
= 17404 1
+ 8059 5
= 17407 1
+ 5 9549
spec 32 127 9861
+ 17 1037
= 17411 25
spec 4472 1 4473
refl 4527
law 17414
subst 17412 128 9549 17413 17415
+ 8059 1
+ 17 1380
= 17417 17418
spec 9502 127 9503
spec 17419 1 17420
subst 17408 4527 17409 17416 17421
subst 17408 17409 17403 17410 17422
= 17404 13
spec 4472 5 4473
refl 4546
law 17426
subst 17424 4545 16903 17425 17427
subst 17406 16912 17403 17423 17428
subst 17405 4546 17403 17429 17427
+ 127 13
+ 266 9555
= 17432 1
+ 5 7769
= 17434 8
refl 17298
law 17436
subst 17435 4545 16903 17425 17437
spec 4484 1 4485
spec 10002 5 17439
subst 17433 17298 17403 17438 17440
= 17397 1380
refl 4526
law 17443
subst 17442 8 13 9803 17444
subst 17398 17431 17403 17441 17445
subst 17398 17403 4546 17430 17446
subst 17399 4545 112 17402 17447
subst 17398 113 17 16968 17448
mp 17395 17396 17449
intro 17450
mp 2587 1780 17451
intro 17452
gen 17453
mp 116 1780 17454
intro 17455
dne 17456
mp 1875 1780 17457
intro 17458
gen 17459
mp 116 1780 17460
intro 17461
dne 17462
intro 17463
intro 17464
gen 17465
gen 17466
gen 17467
mp 126 17394 17468
intro 17469
= 12143 1
spec 106 0 1780
= 4206 1
subst 17473 5 1 1780 12147
mp 17471 17472 17474
intro 17475
intro 17476
gen 17477
gen 17478
mp 111 17470 17479
intro 17480
= 12168 193
spec 100 51 1780
= 1 6
subst 17484 193 223 12187 16701
subst 12172 223 193 17485 12170
mp 17482 17483 17486
intro 17487
gen 17488
mp 103 17481 17489
intro 17490
spec 95 1 1780
spec 3 1 1780
mp 3 17492 17493
intro 17494
gen 17495
mp 98 17491 17496
intro 17497
= 12173 1
spec 90 0 1780
mp 17499 17500 12177
intro 17501
gen 17502
mp 93 17498 17503
intro 17504
* 69 193
* 5 193
* 17 17507
= 17506 17508
imp 84 17509
all 17510
* 59 0
* 1 0
* 5 17513
= 17512 17514
ind 84
* 69 0
= 17517 1
* 5 0
= 5301 70
= 1 17519
mul0 1
law 17522
refl 17513
law 17524
subst 17521 17513 0 17523 17525
refl 17519
law 17527
subst 17520 0 17513 17526 17528
= 1 5301
mul0 5
law 17531
subst 17530 17519 0 17532 17528
subst 3566 17519 17514 17529 17533
mul0 59
law 17535
subst 17518 0 17514 17534 17536
mp 17515 17516 17537
* 934 6
= 17539 1
+ 82 69
* 934 5
+ 17542 934
= 17543 1
+ 83 69
+ 12847 934
= 17546 1
+ 59 5
* 17 17548
+ 69 17
* 112 17550
= 17551 884
* 17 6
= 1 17553
mulS 5 1
law 17555
refl 17507
law 17557
subst 17554 17507 17548 17556 17558
refl 17549
law 17560
subst 17552 17548 17507 17559 17561
= 1 17551
+ 69 1
* 112 17564
+ 12847 884
= 17565 17566
spec 10432 59 10433
spec 17567 5 17568
subst 17563 17549 17545 17569 17561
subst 17547 17549 17508 17562 17570
= 17543 11929
refl 17541
law 17573
subst 17572 82 83 1780 17574
subst 17544 17545 17508 17571 17575
mulS 69 1
law 17577
subst 17540 17541 17508 17576 17578
intro 17579
gen 17580
mp 17511 17538 17581
gen 17582
gen 17583
mp 87 17505 17584
intro 17585
+ 112 17
* 17587 5
= 17588 1
* 1 18
* 5 17587
= 17591 1
+ 5171 64
+ 360 1307
= 17594 1
+ 70 64
+ 148 1307
= 17597 5248
spec 66 1 1780
spec 65 5 17599
refl 17596
law 17601
subst 17598 64 59 17600 17602
+ 1 1307
= 17594 17604
spec 65 17 17599
refl 17593
law 17607
subst 17605 5171 70 17606 17608
subst 17595 17596 77 17603 17609
* 5 113
+ 360 59
= 17611 17612
spec 73 17 9650
spec 17613 5 17614
subst 17592 17593 77 17610 17615
* 17587 1
* 1 17587
= 17617 17618
spec 66 18 1780
spec 17619 1 17620
subst 17589 17590 77 17616 17621
gen 17622
gen 17623
gen 17624
mp 81 17586 17625
intro 17626
* 17 16725
* 17 193
+ 69 17629
= 17628 17630
imp 72 17631
all 17632
* 5 12173
+ 59 17519
= 17634 17635
ind 72
* 17 12143
= 17638 1
= 69 1
+ 59 0
+ 69 0
= 17642 17564
refl 17641
law 17644
subst 17643 0 17519 17533 17645
= 1 17642
add0 59
law 17648
subst 17647 17641 59 17649 17645
subst 17640 17641 17635 17646 17650
= 17638 70
refl 17634
law 17653
subst 17652 12173 1 12177 17654
subst 17639 59 17635 17651 17655
mp 17636 17637 17656
* 112 16738
= 17658 1
* 17 9
s 18
* 112 17661
= 17662 1
+ 68 17
* 112 18
+ 17665 112
= 17666 1
+ 71 17
+ 934 148
+ 17669 112
= 17670 1
+ 70 17
+ 69 17672
+ 148 112
+ 934 17674
+ 934 1
= 17675 17676
* 112 6
= 1 17678
mulS 17 1
law 17680
refl 17629
law 17682
subst 17679 17629 17672 17681 17683
refl 17673
law 17685
subst 17677 17672 17629 17684 17686
+ 17669 1
+ 934 5248
= 17688 17689
+ 4081 5
+ 17691 1
+ 4081 8
= 17692 17693
all 17694
spec 23 69 1780
spec 17695 70 17696
spec 17690 17 17697
subst 17671 17673 17630 17687 17698
= 17666 4492
refl 17664
law 17701
subst 17700 68 71 1780 17702
subst 17667 17668 17630 17699 17703
mulS 17 8
law 17705
subst 17663 17664 17630 17704 17706
= 17658 884
addS 5 1
law 17709
refl 17628
law 17711
subst 17708 16725 9 17710 17712
subst 17659 17660 17630 17707 17713
intro 17714
gen 17715
mp 17633 17657 17716
gen 17717
gen 17718
mp 75 17627 17719
intro 17720
= 17507 15085
imp 65 17722
all 17723
= 17513 48
ind 65
= 17519 1
* 0 5
= 1 17728
spec 49 1 1780
refl 48
law 17731
subst 17729 48 0 17730 17732
subst 17727 0 48 17733 17523
mp 17725 17726 17734
= 17553 1
= 17550 1
+ 64 5
* 6 17
= 1 17739
spec 62 1 1780
spec 61 5 17741
refl 15085
law 17743
subst 17740 15085 17738 17742 17744
= 17550 42
refl 17548
law 17747
subst 17746 59 64 1780 17748
subst 17737 17738 15085 17745 17749
subst 17736 17548 15085 17750 17556
intro 17751
gen 17752
mp 17724 17735 17753
gen 17754
mp 67 17721 17755
intro 17756
* 6 193
+ 17507 193
= 17758 17759
imp 61 17760
all 17761
+ 17513 0
= 15226 17763
ind 61
= 15230 1
+ 17519 0
= 1 17767
add0 17513
law 17769
refl 17763
law 17771
subst 17768 17763 17513 17770 17772
subst 3566 17513 17763 17773 17526
subst 17766 0 17763 17774 15234
mp 17764 17765 17775
* 168 6
= 17777 1
+ 12397 168
= 17779 1
+ 60 6
+ 69 5
+ 17782 168
= 17783 1
+ 60 5
s 17785
+ 17782 17
s 17787
= 17788 1
+ 17548 1
s 17790
+ 17550 5
s 17792
= 17793 1
+ 17548 193
+ 17550 6
= 17796 16727
refl 17795
law 17798
subst 17797 17548 17507 17559 17799
= 1 17796
addS 17548 1
law 17802
subst 17801 17795 17791 17803 17799
subst 17794 17795 17759 17800 17804
= 17788 193
+ 17782 1
+ 17564 5
= 17807 17808
+ 1020 1
+ 17676 5
= 17810 17811
all 17812
spec 29 59 1780
spec 17813 1 17814
spec 17809 5 17815
refl 17786
law 17817
subst 17806 17785 17790 17816 17818
subst 17789 17791 17759 17805 17819
addS 60 5
law 17821
subst 17784 17786 17759 17820 17822
= 17779 16730
subst 17824 58 60 1780 15353
subst 17780 17781 17759 17823 17825
mulS 6 1
law 17827
subst 17778 15351 17759 17826 17828
intro 17829
gen 17830
mp 17762 17776 17831
gen 17832
mp 63 17757 17833
intro 17834
* 51 193
= 17836 193
imp 56 17837
all 17838
* 51 0
= 17840 0
ind 56
mul0 51
law 17843
mp 17841 17842 17844
* 51 6
= 17846 1
+ 55 51
+ 232 51
= 17849 1
+ 55 0
s 17851
+ 232 0
s 17853
= 17854 1
subst 14188 55 1 1780 14190
= 17854 193
add0 55
law 17858
refl 17852
law 17860
subst 17857 17851 55 17859 17861
subst 17855 14181 193 17856 17862
addS 55 0
law 17864
subst 17850 17852 193 17863 17865
mulS 51 1
law 17867
subst 17847 17848 193 17866 17868
intro 17869
gen 17870
mp 17839 17845 17871
mp 57 17835 17872
intro 17873
= 9597 1
+ 17513 1
+ 17519 5
= 17877 1
= 17877 13
refl 17876
law 17880
subst 17879 17513 0 17523 17881
subst 17878 2 1 17493 17882
mulS 1 0
law 17884
subst 17875 17876 1 17883 17885
gen 17886
mp 54 17874 17887
intro 17888
* 0 193
= 17890 0
imp 49 17891
all 17892
* 0 0
= 17894 0
ind 49
mul0 0
law 17897
mp 17895 17896 17898
* 0 6
= 17900 1
+ 48 0
+ 17728 0
= 17903 1
add0 48
law 17905
subst 17904 48 0 1780 17906
mulS 0 1
law 17908
subst 17901 17902 0 17907 17909
intro 17910
gen 17911
mp 17893 17899 17912
mp 50 17889 17913
intro 17914
= 113 25
imp 17916 5037
= 128 8
= 127 5
imp 17918 17919
all 17920
spec 40 17 1780
spec 17921 5 17922
spec 17917 1 17923
= 135 1
= 16786 1
spec 14 5 12169
subst 17926 13 8 17927 1780
subst 17925 42 8 17928 16822
mp 36 17924 17929
intro 17930
gen 17931
gen 17932
gen 17933
mp 47 17915 17934
intro 17935
+ 17 193
= 17937 16725
imp 17938 37
imp 38 17939
all 17940
= 12143 12173
imp 17942 104
ind 38
subst 17473 12173 1 12177 1780
subst 4859 12143 1 17945 16743
intro 17946
mp 17943 17944 17947
= 16781 9
inj 25 8
law 17950
+ 112 6
= 17952 1
subst 17953 16725 9 17710 1780
= 1 17952
addS 17 1
law 17956
refl 17937
law 17958
subst 17955 17937 16781 17957 17959
subst 16784 17937 9 17954 17960
mp 17949 17951 17961
mp 36 1780 17962
intro 17963
intro 17964
gen 17965
mp 17941 17948 17966
gen 17967
gen 17968
mp 41 17936 17969
intro 17970
+ 112 18
= 17972 1
+ 17587 5
= 17974 1
+ 9555 1
+ 17 112
+ 17977 1
= 17978 10283
spec 9502 17 9503
spec 17979 1 17980
= 17974 13
spec 4493 5 4494
refl 19
law 17984
subst 17982 18 9555 17983 17985
subst 17975 17976 31 17981 17986
= 1 17974
+ 17587 1
= 17989 10282
spec 4548 5 4549
spec 17990 1 17991
subst 17988 19 20 17992 17985
subst 17973 19 31 17987 17993
gen 17994
gen 17995
gen 17996
mp 35 17971 17997
intro 17998
+ 17 13
+ 135 17
= 1 18001
spec 4548 1 4549
spec 9501 5 18003
refl 26
law 18005
subst 18002 26 18000 18004 18006
= 17972 113
refl 20
law 18009
subst 18008 8 13 9803 18010
subst 17973 18000 26 18007 18011
subst 17975 20 26 18012 17992
gen 18013
gen 18014
gen 18015
mp 30 17999 18016
intro 18017
+ 18 193
+ 17 16725
= 18019 18020
imp 21 18021
all 18022
+ 8 0
+ 5 12173
= 18024 18025
ind 21
+ 18 0
= 18028 1
= 18 25
= 1 12143
refl 12173
law 18032
subst 18031 12173 1 12177 18033
refl 8
law 18035
subst 18030 1 12173 18034 18036
add0 8
law 18038
subst 18029 8 18025 18037 18039
mp 18026 18027 18040
+ 17587 6
= 18042 1
s 19
s 17974
= 18045 1
s 20
s 17972
= 18048 1
+ 17 9
+ 112 17661
= 18051 113
= 1 16738
subst 18053 16725 9 17710 16754
refl 18050
law 18055
subst 18052 9 16725 18054 18056
= 1 18051
addS 17 8
law 18059
subst 18058 18050 18047 18060 18056
subst 18049 18050 18020 18057 18061
= 18045 193
refl 18044
law 18064
subst 18063 19 20 1780 18065
subst 18046 18047 18020 18062 18066
addS 18 1
law 18068
subst 18043 18044 18020 18067 18069
intro 18070
gen 18071
mp 18023 18041 18072
gen 18073
gen 18074
mp 24 18018 18075
intro 18076
= 16725 12115
imp 14 18078
all 18079
= 12173 2
ind 14
+ 0 5
= 1 18083
refl 2
law 18085
subst 18084 2 1 17493 18086
subst 17471 1 2 18087 12177
mp 18081 18082 18088
= 17661 1
s 13
= 1 12118
spec 11 1 1780
spec 10 5 18093
subst 18092 12115 18091 18094 12189
= 17661 193
refl 9
law 18097
subst 18096 8 13 1780 18098
subst 18090 18091 12115 18095 18099
subst 16739 9 12115 18100 17710
intro 18101
gen 18102
mp 18080 18089 18103
gen 18104
mp 16 18077 18105
intro 18106
+ 6 193
s 16725
= 18108 18109
imp 10 18110
all 18111
+ 193 0
= 18113 12174
ind 10
+ 6 0
= 18116 1
subst 16679 1 12173 18034 16701
add0 193
law 18119
subst 18117 193 12174 18118 18120
mp 18114 18115 18121
+ 168 6
= 18123 1
s 7
s 12121
= 18126 1
s 9
s 17661
= 18129 193
refl 18128
law 18131
subst 18130 9 16725 18054 18132
= 18126 193
refl 18125
law 18135
subst 18134 7 9 1780 18136
subst 18127 18128 18109 18133 18137
addS 6 1
law 18139
subst 18124 18125 18109 18138 18140
intro 18141
gen 18142
mp 18112 18122 18143
gen 18144
mp 12 18107 18145
intro 18146
+ 0 193
= 18148 193
imp 3 18149
all 18150
+ 0 0
= 18152 0
ind 3
add0 0
law 18155
mp 18153 18154 18156
+ 0 6
= 18158 1
s 2
s 18083
= 18161 193
refl 18160
law 18163
subst 18162 2 1 1780 18164
addS 0 1
law 18166
subst 18159 18160 193 18165 18167
intro 18168
gen 18169
mp 18151 18157 18170
mp 4 18147 18171"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 7
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 2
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
    (link Peanis.Theory.pa target part9.rest 7 result10
    (link Peanis.Theory.pa target part10.rest 2 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (((∀ n1 : Nat, ((((Nat.succ (Nat.succ 0)) + n1) = n0) → False)) → False) → (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False)))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False)))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, (((Nat.succ (Nat.succ 0)) + n1) = n0)) → (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 + n4) = n3))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))))) :=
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
