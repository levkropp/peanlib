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
* 1 5
s 6
= 4 7
bot
imp 8 9
all 10
imp 11 9
v n2
* 3 7
+ 14 1
= 13 15
imp 16 9
all 17
imp 18 9
imp 19 9
imp 12 20
imp 21 9
s 13
+ 23 3
v n6
= 24 25
imp 26 9
all 27
imp 28 9
s 5
+ 30 3
v n3
* 23 32
s 33
= 31 34
imp 35 9
all 36
imp 37 9
v n4
* 3 34
+ 40 5
= 39 41
imp 42 9
all 43
imp 44 9
imp 45 9
imp 38 46
imp 47 9
v n8
* 5 49
s 50
+ 51 3
s 23
* 53 32
s 54
= 52 55
imp 56 9
all 57
imp 58 9
* 3 55
+ 60 50
= 39 61
imp 62 9
all 63
imp 64 9
imp 65 9
imp 59 66
imp 67 9
imp 48 68
imp 29 69
all 70
all 71
s 32
+ 73 3
s 39
* 75 5
s 76
= 74 77
imp 78 9
all 79
imp 80 9
* 3 77
+ 82 32
= 13 83
imp 84 9
all 85
imp 86 9
imp 87 9
imp 81 88
imp 89 9
imp 90 9
imp 72 91
imp 92 9
imp 93 9
imp 22 94
imp 95 9
imp 96 9
all 97
imp 98 9
imp 99 9
all 100
imp 101 9
+ 32 3
= 103 5
imp 104 9
all 105
imp 106 9
imp 102 107
all 108
+ 39 3
= 110 1
imp 111 9
all 112
imp 113 9
= 3 0
imp 114 115
= 103 1
imp 117 9
all 118
imp 119 9
imp 120 115
= 4 39
imp 122 9
all 123
imp 124 9
= 4 32
imp 126 9
all 127
imp 128 9
= 30 13
v n10
* 5 131
s 132
+ 133 3
= 134 55
imp 135 9
all 136
imp 137 9
+ 60 132
= 39 139
imp 140 9
all 141
imp 142 9
imp 143 9
imp 138 144
imp 145 9
imp 48 146
imp 29 147
all 148
all 149
imp 150 91
imp 151 9
imp 152 9
imp 22 153
imp 154 9
imp 155 9
all 156
imp 157 9
imp 158 9
all 159
imp 160 9
v n5
= 31 162
imp 163 9
all 164
imp 165 9
+ 162 3
* 5 25
= 167 168
imp 169 9
all 170
imp 171 9
imp 172 9
imp 166 173
imp 174 9
imp 175 9
imp 161 176
imp 177 9
imp 178 9
imp 130 179
imp 180 9
imp 181 9
all 182
imp 183 9
imp 184 9
all 185
imp 186 9
imp 129 187
imp 125 188
imp 189 9
imp 121 190
imp 191 9
imp 192 9
imp 116 193
imp 194 9
+ 5 3
= 196 13
imp 197 9
all 198
imp 199 9
imp 195 200
all 201
imp 109 202
all 203
all 204
all 205"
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
imp 1249 89
all 1385
v n10
* 5 1387
s 1388
+ 1389 1
= 1390 258
imp 1391 89
all 1392
imp 1393 89
+ 263 1388
= 127 1395
imp 1396 89
all 1397
imp 1398 89
imp 1399 89
imp 1394 1400
imp 1401 89
imp 251 1402
imp 740 1403
all 1404
all 1405
imp 1406 834
imp 1407 89
imp 1408 89
imp 232 1409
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
hyp
spec 892 112 1421
spec 1420 5 1422
= 5 0
imp 1289 1424
imp 1295 1424
= 6 112
imp 1427 1352
imp 1428 89
imp 1429 89
all 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 1304 1435
imp 1300 1436
imp 1437 89
imp 1426 1438
imp 1439 89
imp 1440 89
imp 1425 1441
imp 1442 89
= 1341 51
imp 1444 89
all 1445
imp 1446 89
imp 1447 1290
= 217 569
imp 1449 89
all 1450
imp 1451 89
v n12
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
= 7 576
imp 1484 89
all 1485
imp 1486 89
+ 576 1
= 1488 1067
imp 1489 89
all 1490
imp 1491 89
imp 1492 89
imp 1487 1493
imp 1494 89
imp 1495 89
imp 1483 1496
imp 1497 89
imp 1498 89
imp 1305 1499
imp 1500 89
imp 1501 89
all 1502
imp 1503 89
imp 1504 89
all 1505
imp 1506 89
imp 1300 1507
imp 1452 1508
imp 1509 89
imp 1291 1510
imp 1511 89
imp 1512 89
imp 1448 1513
imp 1514 89
imp 1205 1403
all 1516
all 1517
= 722 1210
imp 1519 89
all 1520
imp 1521 89
+ 1215 112
= 17 1523
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
imp 1522 1528
imp 1529 89
imp 1530 89
imp 1518 1531
imp 1532 89
imp 1533 89
imp 232 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 1539 89
all 1540
imp 1541 89
= 1285 5
imp 1543 89
all 1544
imp 1545 89
= 113 127
imp 1547 89
all 1548
imp 1549 89
imp 1546 1550
imp 1542 1551
imp 1515 1552
= 1488 51
imp 1554 89
all 1555
imp 1556 89
= 112 0
imp 1557 1558
imp 1447 1558
= 217 576
imp 1561 89
all 1562
imp 1563 89
= 6 252
v n13
* 5 1566
s 1567
+ 1568 1
= 1569 258
imp 1570 89
all 1571
imp 1572 89
+ 263 1567
= 127 1574
imp 1575 89
all 1576
imp 1577 89
imp 1578 89
imp 1573 1579
imp 1580 89
imp 251 1581
imp 740 1582
all 1583
all 1584
imp 1585 834
imp 1586 89
imp 1587 89
imp 232 1588
imp 1589 89
imp 1590 89
all 1591
imp 1592 89
imp 1593 89
all 1594
imp 1595 89
= 7 747
imp 1597 89
all 1598
imp 1599 89
+ 747 1
= 1601 917
imp 1602 89
all 1603
imp 1604 89
imp 1605 89
imp 1600 1606
imp 1607 89
imp 1608 89
imp 1596 1609
imp 1610 89
imp 1611 89
imp 1565 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1452 1620
imp 1564 1621
imp 1622 89
imp 1560 1623
imp 1624 89
imp 1625 89
imp 1559 1626
imp 1627 89
= 1341 5
imp 1629 89
all 1630
imp 1631 89
= 128 17
imp 1633 89
all 1634
imp 1635 89
imp 1632 1636
imp 1336 1637
imp 1628 1638
all 1639
= 1601 51
imp 1641 89
all 1642
imp 1643 89
imp 1644 1290
imp 1557 1290
= 217 747
imp 1647 89
all 1648
imp 1649 89
v n14
* 5 1651
s 1652
+ 1653 1
= 1654 258
imp 1655 89
all 1656
imp 1657 89
+ 263 1652
= 127 1659
imp 1660 89
all 1661
imp 1662 89
imp 1663 89
imp 1658 1664
imp 1665 89
imp 251 1666
imp 740 1667
all 1668
all 1669
imp 1670 834
imp 1671 89
imp 1672 89
imp 232 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
= 7 780
imp 1682 89
all 1683
imp 1684 89
+ 780 1
= 1686 1388
imp 1687 89
all 1688
imp 1689 89
imp 1690 89
imp 1685 1691
imp 1692 89
imp 1693 89
imp 1681 1694
imp 1695 89
imp 1696 89
imp 1305 1697
imp 1698 89
imp 1699 89
all 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1564 1705
imp 1650 1706
imp 1707 89
imp 1646 1708
imp 1709 89
imp 1710 89
imp 1645 1711
imp 1712 89
= 1488 5
imp 1714 89
all 1715
imp 1716 89
imp 1717 117
imp 1483 1718
imp 1713 1719
all 1720
all 1721
= 1686 51
imp 1723 89
all 1724
imp 1725 89
imp 1726 1290
= 217 780
imp 1728 89
all 1729
imp 1730 89
v n15
* 5 1732
s 1733
+ 1734 1
= 1735 258
imp 1736 89
all 1737
imp 1738 89
+ 263 1733
= 127 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1739 1745
imp 1746 89
imp 251 1747
imp 740 1748
all 1749
all 1750
imp 1751 834
imp 1752 89
imp 1753 89
imp 232 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
= 1341 1307
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1340 1767
imp 1768 89
imp 1769 89
imp 1762 1770
imp 1771 89
imp 1772 89
imp 1305 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1304 1781
imp 1731 1782
imp 1783 89
imp 1296 1784
imp 1785 89
imp 1786 89
imp 1727 1787
imp 1788 89
imp 1596 1377
imp 1789 1790
all 1791
all 1792
all 1793
spec 1383 127 1421
spec 1794 112 1795
spec 1722 5 1796
spec 1640 17 1797
spec 1553 1 1798
mp 1443 1799 1421
mp 1249 1800 1421
imp 1542 1546
spec 1802 1 1421
mp 1249 1803 1421
mp 692 1801 1804
mp 432 1421 1805
intro 1806
gen 1807
mp 1386 1423 1808
intro 1809
dne 1810
intro 1811
gen 1812
intro 1813
gen 1814
gen 1815
gen 1816
intro 1817
imp 797 89
= 722 5
imp 1820 89
all 1821
imp 1822 89
imp 1823 89
imp 1824 337
spec 896 5 1421
spec 1825 17 1826
spec 181 1 1421
imp 1546 186
imp 568 1829
= 722 17
imp 1831 89
all 1832
imp 1833 89
imp 108 1823
imp 1834 1835
all 1836
spec 125 193 1421
spec 1837 112 1838
spec 1830 1 1839
imp 1289 1558
imp 1565 1499
imp 1842 89
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
all 1847
imp 1848 89
imp 1300 1849
imp 1452 1850
imp 1851 89
imp 1841 1852
imp 1853 89
imp 1854 89
imp 1560 1855
imp 1856 89
= 722 127
imp 1858 89
all 1859
imp 1860 89
imp 1066 1403
all 1862
all 1863
imp 1864 1101
imp 1865 89
imp 1866 89
imp 232 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
= 7 252
imp 1876 89
all 1877
imp 1878 89
imp 1875 1879
imp 1861 1880
imp 1857 1881
= 127 0
imp 1557 1883
imp 1447 1883
= 6 569
imp 1886 1612
imp 1887 89
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1452 1894
imp 1564 1895
imp 1896 89
imp 1885 1897
imp 1898 89
imp 1899 89
imp 1884 1900
imp 1901 89
imp 1336 1340
imp 568 1903
imp 1902 1904
all 1905
imp 1483 1487
imp 797 1907
imp 1713 1908
all 1909
all 1910
imp 1596 950
imp 797 1912
imp 1789 1913
all 1914
all 1915
all 1916
spec 1375 127 1421
spec 1917 112 1918
spec 1911 17 1919
spec 1906 5 1920
spec 1882 1 1921
mp 1368 1922 1421
mp 797 1923 1421
mp 946 1924 1421
mp 950 1840 1925
mp 692 1926 1421
mp 180 1828 1927
intro 1928
mp 1819 1827 1929
intro 1930
intro 1931
intro 1932
gen 1933
gen 1934
gen 1935
gen 1936
gen 1937
mp 1384 1818 1938
intro 1939
imp 1289 89
imp 1295 89
imp 1447 191
imp 1289 191
imp 916 1499
imp 1945 89
imp 1946 89
all 1947
imp 1948 89
imp 1949 89
all 1950
imp 1951 89
imp 1300 1952
imp 1452 1953
imp 1954 89
imp 1944 1955
imp 1956 89
imp 1957 89
imp 1943 1958
imp 1959 89
imp 1960 1952
imp 1300 1961
imp 1452 1962
imp 1557 191
= 128 917
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
imp 950 1969
imp 1970 89
imp 1971 89
imp 1596 1972
imp 1973 89
imp 1974 89
imp 916 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 905 1983
imp 1564 1984
imp 1985 89
imp 915 1986
imp 1987 89
imp 1988 89
imp 1964 1989
imp 1990 89
imp 1991 1983
imp 905 1992
imp 1564 1993
all 1994
spec 982 127 1421
spec 1995 112 1996
spec 1963 17 1997
mp 1300 1998 1421
imp 1546 89
imp 2000 1879
spec 616 112 1421
spec 2001 51 2002
mp 1942 2003 1421
mp 1304 1999 2004
mp 1368 2005 1421
= 722 569
imp 2007 89
all 2008
imp 2009 89
= 722 6
imp 2011 89
all 2012
imp 2013 89
= 619 168
imp 2015 89
all 2016
imp 2017 89
= 619 5
imp 2019 89
all 2020
imp 2021 89
imp 186 2022
imp 2018 2023
+ 620 1
= 2025 17
imp 2026 89
all 2027
imp 2028 89
= 2025 5
imp 2030 89
all 2031
imp 2032 89
imp 108 2033
imp 2029 2034
all 2035
spec 125 168 1421
spec 2036 193 2037
spec 2024 252 2038
= 619 6
imp 2040 89
all 2041
imp 2042 89
imp 692 2043
spec 175 17 1421
spec 2044 1 2045
imp 1205 1322
all 2047
all 2048
= 2025 1210
imp 2050 89
all 2051
imp 2052 89
+ 1215 252
= 17 2054
imp 2055 89
all 2056
imp 2057 89
imp 2058 89
imp 2053 2059
imp 2060 89
imp 2061 89
imp 2049 2062
imp 2063 89
imp 2064 89
imp 232 2065
imp 2066 89
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
= 289 576
imp 2074 89
all 2075
imp 2076 89
= 289 747
imp 2078 89
all 2079
imp 2080 89
= 1285 112
imp 2082 89
all 2083
imp 2084 89
= 169 780
imp 2086 89
all 2087
imp 2088 89
imp 2089 1469
all 2090
all 2091
+ 846 1
s 576
* 2094 5
s 2095
= 2093 2096
imp 2097 89
all 2098
imp 2099 89
* 1 2096
+ 2101 569
= 17 2102
imp 2103 89
all 2104
imp 2105 89
imp 2106 89
imp 2100 2107
imp 2108 89
imp 2109 89
imp 2092 2110
imp 2111 89
imp 2112 89
imp 232 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 1066 1469
all 2122
all 2123
imp 2124 1101
imp 2125 89
imp 2126 89
imp 232 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 2135 692
imp 2121 2136
imp 2085 2137
imp 2081 2138
= 289 780
imp 2140 89
all 2141
imp 2142 89
= 1341 127
imp 2144 89
all 2145
imp 2146 89
= 169 1387
imp 2148 89
all 2149
imp 2150 89
imp 2151 1582
all 2152
all 2153
s 747
* 2155 5
s 2156
= 619 2157
imp 2158 89
all 2159
imp 2160 89
* 1 2157
+ 2162 127
= 17 2163
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
imp 2161 2168
imp 2169 89
imp 2170 89
imp 2154 2171
imp 2172 89
imp 2173 89
imp 232 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
imp 1205 1582
all 2183
all 2184
imp 2185 1531
imp 2186 89
imp 2187 89
imp 232 2188
imp 2189 89
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
all 2194
imp 2195 89
imp 2196 108
imp 2182 2197
imp 2147 2198
imp 2143 2199
all 2200
= 289 1387
imp 2202 89
all 2203
imp 2204 89
= 1488 112
imp 2206 89
all 2207
imp 2208 89
= 169 1306
imp 2210 89
all 2211
imp 2212 89
imp 2213 1667
all 2214
all 2215
s 780
* 2217 5
s 2218
= 619 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 127
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2216 2233
imp 2234 89
imp 2235 89
imp 232 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 1066 1667
all 2245
all 2246
imp 2247 1101
imp 2248 89
imp 2249 89
imp 232 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 108
imp 2244 2259
imp 2209 2260
imp 2205 2261
all 2262
all 2263
= 289 1306
imp 2265 89
all 2266
imp 2267 89
imp 1205 1748
all 2269
all 2270
imp 2271 1224
imp 2272 89
imp 2273 89
imp 232 2274
imp 2275 89
imp 2276 89
all 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 1066 1748
all 2283
all 2284
imp 2285 1101
imp 2286 89
imp 2287 89
imp 232 2288
imp 2289 89
imp 2290 89
all 2291
imp 2292 89
imp 2293 89
all 2294
imp 2295 89
imp 2296 108
imp 2282 2297
imp 132 2298
imp 2268 2299
all 2300
all 2301
all 2302
spec 1274 569 1421
spec 2303 112 2304
spec 2264 5 2305
spec 2201 17 2306
spec 2139 1 2307
= 289 216
imp 2309 89
all 2310
imp 2311 89
= 217 5
imp 2313 89
all 2314
imp 2315 89
imp 2316 302
imp 2312 2317
imp 108 302
imp 298 2319
all 2320
spec 125 51 1421
spec 2321 216 2322
spec 2318 569 2323
spec 102 51 1421
mp 2312 2324 2325
mp 1564 2326 1421
mp 2077 2308 2327
= 2025 6
imp 2329 89
all 2330
imp 2331 89
imp 2332 1546
spec 325 112 1421
spec 2333 5 2334
= 1 168
refl 6
law 2337
subst 2336 6 127 1421 2338
subst 2033 127 6 2339 1421
mp 2018 2335 2340
mp 1636 2328 2341
mp 2073 2342 1421
mp 1336 2343 1421
mp 121 2046 2344
mp 2014 2039 2345
mp 1340 2346 1421
intro 2347
mp 1345 1421 1421
intro 2349
intro 2350
mp 1347 1421 2351
intro 2352
dne 2353
mp 1345 2348 2354
intro 2355
mp 1340 1421 1421
intro 2357
intro 2358
mp 1347 1421 2359
intro 2360
dne 2361
mp 1340 2356 2362
intro 2363
mp 1348 1421 1421
intro 2365
intro 2366
mp 1350 1421 2367
intro 2368
dne 2369
mp 1348 2364 2370
intro 2371
mp 1336 1421 1421
intro 2373
intro 2374
mp 1350 1421 2375
intro 2376
dne 2377
mp 1336 2372 2378
intro 2379
mp 1351 1421 1421
intro 2381
intro 2382
mp 1353 1421 2383
intro 2384
dne 2385
mp 1351 2380 2386
intro 2387
mp 1305 1421 1421
intro 2389
intro 2390
mp 1353 1421 2391
intro 2392
dne 2393
mp 1305 2388 2394
intro 2395
mp 1354 2396 1421
mp 2010 1421 2397
intro 2398
gen 2399
mp 1356 1421 2400
intro 2401
dne 2402
mp 568 1421 2403
intro 2404
gen 2405
mp 1359 2006 2406
intro 2407
dne 2408
intro 2409
imp 1632 89
imp 2411 1340
spec 616 127 1421
spec 2412 51 2413
mp 1941 2414 1421
mp 1300 2410 2415
mp 950 1421 2416
intro 2417
= 169 17
imp 2419 89
all 2420
imp 2421 89
spec 181 5 1421
imp 692 1823
imp 1861 2424
= 619 17
imp 2426 89
all 2427
imp 2428 89
imp 108 2022
imp 2429 2430
all 2431
spec 125 6 1421
spec 2432 17 2433
spec 2425 5 2434
mp 797 2435 1421
= 1 112
imp 1960 191
imp 1289 2438
imp 1991 191
imp 914 2440
all 2441
spec 1279 127 1421
spec 2442 112 2443
spec 2439 17 2444
mp 1295 2445 1421
mp 1368 2446 1421
refl 17
law 2448
subst 2437 17 0 2447 2449
spec 97 5 1421
subst 337 0 17 2450 2451
mp 117 2436 2452
mp 2422 2423 2453
intro 2454
dne 2455
mp 950 1421 2456
intro 2457
mp 1942 2418 2458
intro 2459
dne 2460
mp 950 1421 2461
intro 2462
imp 1447 2438
imp 1557 2440
all 2465
spec 1283 127 1421
spec 2466 112 2467
spec 2464 17 2468
mp 1289 2469 1421
mp 1368 2470 1421
subst 2437 17 0 2471 2449
subst 337 0 17 2472 2451
mp 117 2436 2473
mp 2422 2423 2474
intro 2475
dne 2476
mp 950 1421 2477
intro 2478
mp 1941 2463 2479
intro 2480
dne 2481
intro 2482
intro 2483
intro 2484
gen 2485
gen 2486
gen 2487
gen 2488
gen 2489
mp 1376 1940 2490
intro 2491
mp 910 1421 1421
intro 2493
intro 2494
mp 976 1421 2495
intro 2496
dne 2497
mp 909 2498 1421
intro 2499
intro 2500
gen 2501
gen 2502
gen 2503
mp 1284 2492 2504
intro 2505
mp 974 1421 1421
intro 2507
intro 2508
mp 976 1421 2509
intro 2510
dne 2511
mp 915 1421 1421
intro 2513
intro 2514
mp 973 2512 2515
intro 2516
dne 2517
mp 914 2518 1421
intro 2519
intro 2520
gen 2521
gen 2522
gen 2523
mp 1280 2506 2524
intro 2525
= 311 5
imp 2527 89
all 2528
imp 2529 89
imp 192 121
imp 2530 2531
spec 990 5 1421
spec 2532 1 2533
= 1285 127
imp 2535 89
all 2536
imp 2537 89
imp 2089 1403
all 2539
all 2540
= 2025 2096
imp 2542 89
all 2543
imp 2544 89
+ 2101 252
= 17 2546
imp 2547 89
all 2548
imp 2549 89
imp 2550 89
imp 2545 2551
imp 2552 89
imp 2553 89
imp 2541 2554
imp 2555 89
imp 2556 89
imp 232 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 1542 2530
imp 2565 2566
imp 2538 2567
= 1341 252
imp 2569 89
all 2570
imp 2571 89
imp 2151 1322
all 2573
all 2574
imp 2575 2171
imp 2576 89
imp 2577 89
imp 232 2578
imp 2579 89
imp 2580 89
all 2581
imp 2582 89
imp 2583 89
all 2584
imp 2585 89
imp 2089 1322
all 2587
all 2588
= 722 2096
imp 2590 89
all 2591
imp 2592 89
+ 2101 112
= 17 2594
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 2593 2599
imp 2600 89
imp 2601 89
imp 2589 2602
imp 2603 89
imp 2604 89
imp 232 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 987
imp 2586 2614
imp 2572 2615
all 2616
imp 2213 1469
all 2618
all 2619
imp 2620 2233
imp 2621 89
imp 2622 89
imp 232 2623
imp 2624 89
imp 2625 89
all 2626
imp 2627 89
imp 2628 89
all 2629
imp 2630 89
imp 2135 987
imp 2631 2632
imp 2209 2633
all 2634
all 2635
imp 2185 1224
imp 2637 89
imp 2638 89
imp 232 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 1066 1582
all 2648
all 2649
imp 2650 1101
imp 2651 89
imp 2652 89
imp 232 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 987
imp 2647 2662
imp 132 2663
all 2664
all 2665
all 2666
spec 1256 127 1421
spec 2667 112 2668
spec 2636 17 2669
spec 2617 5 2670
spec 2568 1 2671
mp 132 2672 1421
mp 1235 2673 1421
mp 1249 2674 1421
mp 987 2534 2675
= 0 1
imp 2677 89
imp 302 2678
spec 189 0 1421
spec 2679 1 2680
imp 1542 302
imp 1336 302
all 2683
spec 1261 127 1421
mp 1266 2685 1421
spec 2684 17 2686
spec 2682 1 2687
mp 1249 2688 1421
mp 302 2681 2689
= 1 5
refl 1
law 2692
subst 2691 1 0 1421 2693
mp 2677 2690 2694
intro 2695
mp 192 2676 2696
intro 2697
intro 2698
intro 2699
intro 2700
gen 2701
gen 2702
gen 2703
gen 2704
gen 2705
mp 1275 2526 2706
intro 2707
imp 1062 302
all 2709
imp 1259 2710
all 2711
imp 1034 302
all 2713
ind 1259
imp 236 830
all 2716
all 2717
imp 2718 1023
imp 2719 89
imp 2720 89
imp 232 2721
imp 2722 89
imp 2723 89
all 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 1035
spec 1037 5 1421
spec 2730 1 2731
mp 1034 2732 1421
subst 2691 1 51 2733 2693
spec 92 51 1421
subst 302 51 1 2734 2735
intro 2736
gen 2737
mp 2714 2715 2738
= 169 2094
imp 2740 89
all 2741
imp 2742 89
imp 2743 1082
all 2744
all 2745
s 620
* 2747 5
s 2748
= 722 2749
imp 2750 89
all 2751
imp 2752 89
* 1 2749
+ 2754 112
= 17 2755
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
imp 2753 2760
imp 2761 89
imp 2762 89
imp 2746 2763
imp 2764 89
imp 2765 89
imp 232 2766
imp 2767 89
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 1208 1531
imp 2775 89
imp 2776 89
imp 232 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
* 1 127
= 5 2786
imp 2787 89
imp 2785 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2774 2793
imp 850 932
all 2795
all 2796
imp 2797 1051
imp 2798 89
imp 2799 89
imp 232 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2805 89
all 2806
imp 2807 89
* 1 252
= 5 2809
imp 2810 89
imp 1875 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2808 2816
all 2817
spec 1123 17 1421
spec 2818 5 2819
spec 2794 1 2820
mp 1062 2821 1421
= 1 17
mp 1114 1421 1421
intro 2824
intro 2825
mp 1116 1421 2826
intro 2827
dne 2828
refl 5
law 2830
subst 2823 5 1113 2829 2831
spec 309 1 1421
spec 308 112 2833
imp 2785 302
spec 2835 1 1421
mp 1112 1421 1421
intro 2837
intro 2838
mp 1116 1421 2839
intro 2840
dne 2841
mp 1112 2836 2842
mp 302 2834 2843
mp 417 2844 1421
subst 302 1113 5 2832 2845
mp 298 1421 2846
intro 2847
gen 2848
mp 1119 2822 2849
intro 2850
dne 2851
intro 2852
gen 2853
intro 2854
gen 2855
mp 2712 2739 2856
intro 2857
gen 2858
mp 1262 2708 2859
intro 2860
imp 1336 89
all 2862
imp 1483 89
all 2864
imp 2865 89
spec 892 252 1421
spec 2866 1 2867
* 127 1
= 2869 112
imp 2870 89
all 2871
imp 2872 89
* 252 1
= 2874 5
imp 2875 89
all 2876
imp 2877 89
imp 2589 2554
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
* 569 112
s 2890
+ 2891 1
= 2892 2096
imp 2893 89
all 2894
imp 2895 89
+ 2101 2890
= 17 2897
imp 2898 89
all 2899
imp 2900 89
imp 2901 89
imp 2896 2902
imp 2903 89
imp 2904 89
imp 2589 2905
imp 2906 89
imp 2907 89
imp 232 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2151 1469
all 2917
all 2918
* 576 127
s 2920
+ 2921 1
= 2922 2157
imp 2923 89
all 2924
imp 2925 89
+ 2162 2920
= 17 2927
imp 2928 89
all 2929
imp 2930 89
imp 2931 89
imp 2926 2932
imp 2933 89
imp 2934 89
imp 2919 2935
imp 2936 89
imp 2937 89
imp 232 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
= 722 2157
imp 2947 89
all 2948
imp 2949 89
+ 2162 112
= 17 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
imp 2950 2956
imp 2957 89
imp 2958 89
imp 2919 2959
imp 2960 89
imp 2961 89
imp 232 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
* 127 5
= 2971 1
imp 2970 2972
imp 2946 2973
imp 2213 1582
all 2975
all 2976
imp 2977 2233
imp 2978 89
imp 2979 89
imp 232 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
= 722 2219
imp 2989 89
all 2990
imp 2991 89
+ 2224 112
= 17 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2992 2998
imp 2999 89
imp 3000 89
imp 2977 3001
imp 3002 89
imp 3003 89
imp 232 3004
imp 3005 89
imp 3006 89
all 3007
imp 3008 89
imp 3009 89
all 3010
imp 3011 89
imp 3012 104
imp 2988 3013
all 3014
imp 2247 1137
imp 3016 89
imp 3017 89
imp 232 3018
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 2258 104
imp 3026 3027
all 3028
all 3029
spec 1153 569 1421
spec 3030 127 3031
spec 3015 311 3032
spec 2974 17 3033
imp 568 1469
all 3035
all 3036
* 356 5
s 3038
= 2922 3039
imp 3040 89
all 3041
imp 3042 89
* 1 3039
+ 3044 2920
= 17 3045
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
imp 3043 3050
imp 3051 89
imp 3052 89
imp 3037 3053
imp 3054 89
imp 3055 89
imp 232 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 3061 89
all 3062
imp 3063 89
+ 1306 576
= 169 3065
imp 3066 89
all 3067
imp 3068 89
imp 3069 1469
all 3070
all 3071
* 576 112
s 3073
+ 3074 1
+ 780 252
s 3076
* 3077 5
s 3078
= 3075 3079
imp 3080 89
all 3081
imp 3082 89
* 1 3079
+ 3084 3073
= 17 3085
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
imp 3083 3090
imp 3091 89
imp 3092 89
imp 3072 3093
imp 3094 89
imp 3095 89
imp 232 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
all 3102
imp 3103 89
imp 2135 3104
+ 1453 569
= 169 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 1582
all 3111
all 3112
* 747 112
s 3114
+ 3115 1
+ 1387 127
s 3117
* 3118 5
s 3119
= 3116 3120
imp 3121 89
all 3122
imp 3123 89
* 1 3120
+ 3125 3114
= 17 3126
imp 3127 89
all 3128
imp 3129 89
imp 3130 89
imp 3124 3131
imp 3132 89
imp 3133 89
imp 3113 3134
imp 3135 89
imp 3136 89
imp 232 3137
imp 3138 89
imp 3139 89
all 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 1596 3145
all 3146
= 2093 2157
imp 3148 89
all 3149
imp 3150 89
+ 2162 569
= 17 3152
imp 3153 89
all 3154
imp 3155 89
imp 3156 89
imp 3151 3157
imp 3158 89
imp 3159 89
imp 2575 3160
imp 3161 89
imp 3162 89
imp 232 3163
imp 3164 89
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
all 3169
imp 3170 89
imp 2620 3001
imp 3172 89
imp 3173 89
imp 232 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 89
all 3180
imp 3181 89
+ 1566 569
= 169 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 1667
all 3188
all 3189
+ 1306 127
s 3191
* 3192 5
s 3193
= 1165 3194
imp 3195 89
all 3196
imp 3197 89
* 1 3194
+ 3199 1163
= 17 3200
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
imp 3198 3205
imp 3206 89
imp 3207 89
imp 3190 3208
imp 3209 89
imp 3210 89
imp 232 3211
imp 3212 89
imp 3213 89
all 3214
imp 3215 89
imp 3216 89
all 3217
imp 3218 89
imp 1681 3219
all 3220
all 3221
imp 3182 3222
imp 1159 1748
all 3224
all 3225
imp 3226 1183
imp 3227 89
imp 3228 89
imp 232 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 1762 3237
all 3238
all 3239
imp 1596 3240
all 3241
spec 1200 569 1421
spec 3242 252 3243
spec 3223 112 3244
mp 3171 3245 1421
spec 3147 5 3246
spec 3105 1 3247
mp 1336 3248 1421
subst 3064 532 127 1421 3249
mp 2916 3034 3250
mp 2889 3251 1421
= 311 311
= 2869 2971
imp 3254 89
spec 3255 1 1421
refl 311
law 3257
mp 3253 3256 3258
intro 3259
subst 2878 311 17 3252 3260
mp 2873 1421 3261
intro 3262
gen 3263
mp 2863 2868 3264
intro 3265
dne 3266
mp 315 1421 3267
intro 3268
gen 3269
mp 131 1421 3270
intro 3271
dne 3272
intro 3273
intro 3274
intro 3275
gen 3276
gen 3277
gen 3278
gen 3279
gen 3280
mp 1257 2861 3281
intro 3282
+ 747 846
= 169 3284
imp 3285 89
all 3286
imp 3287 89
imp 3288 932
all 3289
all 3290
+ 569 618
s 3292
* 3293 5
s 3294
= 1165 3295
imp 3296 89
all 3297
imp 3298 89
* 1 3295
+ 3300 1163
= 17 3301
imp 3302 89
all 3303
imp 3304 89
imp 3305 89
imp 3299 3306
imp 3307 89
imp 3308 89
imp 3291 3309
imp 3310 89
imp 3311 89
imp 232 3312
imp 3313 89
imp 3314 89
all 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 2808 3320
all 3321
imp 1196 3322
all 3323
imp 236 1082
all 3325
all 3326
imp 3327 1023
imp 3328 89
imp 3329 89
imp 232 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
+ 576 0
= 169 3339
imp 3340 89
all 3341
imp 3342 89
imp 3343 1082
all 3344
all 3345
* 127 112
s 3347
+ 3348 1
+ 252 0
s 3350
* 3351 5
s 3352
= 3349 3353
imp 3354 89
all 3355
imp 3356 89
* 1 3353
+ 3358 3347
= 17 3359
imp 3360 89
all 3361
imp 3362 89
imp 3363 89
imp 3357 3364
imp 3365 89
imp 3366 89
imp 3346 3367
imp 3368 89
imp 3369 89
imp 232 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3338 3378
all 3379
ind 1196
+ 747 0
= 169 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 932
all 3387
all 3388
+ 569 0
s 3390
* 3391 5
s 3392
= 722 3393
imp 3394 89
all 3395
imp 3396 89
* 1 3393
+ 3398 112
= 17 3399
imp 3400 89
all 3401
imp 3402 89
imp 3403 89
imp 3397 3404
imp 3405 89
imp 3406 89
imp 3389 3407
imp 3408 89
imp 3409 89
imp 232 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
= 1 69
= 70 17
imp 236 932
all 3421
all 3422
imp 3423 1023
imp 3424 89
imp 3425 89
imp 232 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 1035
spec 1037 112 1421
spec 3435 1 3436
mp 3338 3437 1421
subst 2691 1 51 3438 2693
spec 53 5 1421
subst 3420 51 1 3439 3440
refl 59
law 3442
subst 3419 59 5 3441 3443
imp 568 932
all 3445
all 3446
= 2025 3039
imp 3448 89
all 3449
imp 3450 89
+ 3044 252
= 17 3452
imp 3453 89
all 3454
imp 3455 89
imp 3456 89
imp 3451 3457
imp 3458 89
imp 3459 89
imp 3447 3460
imp 3461 89
imp 3462 89
imp 232 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
+ 17 0
+ 112 0
= 1 3473
add0 17
law 3475
refl 3472
law 3477
subst 3474 3472 17 3476 3478
subst 3471 17 3472 3479 1421
subst 3418 5 59 3444 3480
intro 3481
gen 3482
mp 3380 3381 3483
imp 2743 1403
all 3485
all 3486
imp 3487 2763
imp 3488 89
imp 3489 89
imp 232 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 89
all 3496
imp 3497 89
imp 2049 1531
imp 3499 89
imp 3500 89
imp 232 3501
imp 3502 89
imp 3503 89
all 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
* 1 569
= 5 3510
imp 3511 89
imp 3509 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3498 3517
imp 850 1322
all 3519
all 3520
imp 3521 1051
imp 3522 89
imp 3523 89
imp 232 3524
imp 3525 89
imp 3526 89
all 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
* 1 576
= 5 3533
imp 3534 89
imp 2135 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3532 3540
all 3541
spec 1123 127 1421
spec 3542 5 3543
spec 3518 1 3544
mp 2808 3545 1421
+ 780 2094
= 169 3547
imp 3548 89
all 3549
imp 3550 89
imp 3551 1403
all 3552
all 3553
* 569 127
s 3555
+ 3556 1
+ 576 620
s 3558
* 3559 5
s 3560
= 3557 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 3555
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3554 3575
imp 3576 89
imp 3577 89
imp 232 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
+ 1387 2155
= 169 3587
imp 3588 89
all 3589
imp 3590 89
imp 3591 1322
all 3592
all 3593
s 3284
* 3595 5
s 3596
= 722 3597
imp 3598 89
all 3599
imp 3600 89
* 1 3597
+ 3602 112
= 17 3603
imp 3604 89
all 3605
imp 3606 89
imp 3607 89
imp 3601 3608
imp 3609 89
imp 3610 89
imp 3594 3611
imp 3612 89
imp 3613 89
imp 232 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
* 311 252
* 2971 569
= 3624 1
* 112 2809
* 127 992
= 3627 2869
subst 2823 5 2809 1421 2831
refl 3626
law 3630
subst 3628 2809 5 3629 3631
* 1 854
= 1 3627
= 3627 1
* 1113 252
* 5 127
* 3637 1
* 5 2869
= 3638 3639
spec 86 1 1421
spec 85 112 3641
spec 3640 252 3642
= 3624 3510
= 2869 2786
spec 66 112 1421
spec 3645 1 3646
refl 3623
law 3648
subst 3644 311 1113 3647 3649
= 1 3624
* 2971 1
* 127 59
= 3652 3653
* 252 5
* 3655 1
* 252 59
= 3656 3657
all 3658
spec 86 112 1421
spec 3659 1 3660
spec 3654 252 3661
subst 3651 3623 3626 3662 3649
subst 3635 3623 3636 3650 3663
subst 3635 3636 3633 3643 3664
subst 3634 3626 3633 3665 3631
subst 3625 3636 3633 3643 3650
subst 3625 3633 3626 3666 3667
subst 3625 3626 148 3632 3668
imp 568 1322
all 3670
all 3671
* 2920 780
s 3673
+ 3674 1
= 3675 3039
imp 3676 89
all 3677
imp 3678 89
+ 3044 3673
= 17 3680
imp 3681 89
all 3682
imp 3683 89
imp 3684 89
imp 3679 3685
imp 3686 89
imp 3687 89
imp 3672 3688
imp 3689 89
imp 3690 89
imp 232 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
s 133
+ 127 168
+ 252 112
s 3702
= 3703 1
+ 17 127
+ 51 3705
+ 252 356
= 1 3707
= 3707 1
+ 51 17
+ 127 3710
+ 51 112
+ 252 3712
= 3713 1
+ 51 133
+ 51 3702
= 3716 289
+ 1 252
= 1285 3718
spec 15 127 1421
spec 3719 17 3720
refl 3715
law 3722
subst 3717 133 3705 3721 3723
+ 252 289
+ 51 1285
= 3725 3726
+ 569 8
+ 5 1341
= 3728 3729
all 3730
spec 34 127 1421
spec 3731 51 3732
spec 3727 17 3733
subst 3714 3715 3706 3724 3734
= 3707 1285
= 356 1
+ 17 51
+ 1 112
= 113 3739
spec 15 17 1421
spec 3740 51 3741
+ 112 51
= 1 3743
= 3743 1
s 3472
s 3473
= 3747 193
refl 3746
law 3749
subst 3748 3472 17 3476 3750
addS 17 0
law 3752
subst 3745 3746 168 3751 3753
refl 3738
law 3755
subst 3744 3738 168 3754 3756
subst 3737 3738 3710 3742 3757
refl 3701
law 3759
subst 3736 168 3710 3758 3760
subst 3709 3711 3706 3735 3761
subst 3708 3701 3706 3762 3760
+ 3705 51
+ 112 252
+ 3765 51
= 3766 1
+ 51 127
+ 17 3768
+ 112 289
+ 51 113
= 3770 3771
+ 127 8
+ 5 128
= 3773 3774
all 3775
spec 34 17 1421
spec 3776 51 3777
spec 3772 127 3778
+ 127 51
+ 17 3780
+ 252 51
+ 112 3782
= 3783 113
spec 3719 51 3720
refl 3781
law 3786
subst 3784 3780 3768 3785 3787
+ 3765 1
+ 112 1285
= 3789 3790
+ 127 5
+ 3792 1
= 3793 3773
all 3794
spec 23 17 1421
spec 3795 127 3796
spec 3791 51 3797
subst 3767 3781 3769 3788 3798
subst 3767 3769 3706 3779 3799
s 3705
= 1 3766
+ 3705 0
s 3803
+ 3765 0
s 3805
= 3806 193
add0 3705
law 3808
refl 3804
law 3810
subst 3807 3803 3705 3809 3811
addS 3705 0
law 3813
subst 3767 3804 3801 3812 3814
refl 3764
law 3816
subst 3802 3764 3801 3815 3817
= 3703 193
refl 3700
law 3820
subst 3819 133 3705 3721 3821
subst 3704 3801 3764 3818 3822
subst 3704 3764 3706 3800 3823
subst 3704 3706 3701 3763 3824
+ 780 576
= 169 3826
imp 3827 89
all 3828
imp 3829 89
imp 3830 1403
all 3831
all 3832
+ 576 252
s 3834
* 3835 5
s 3836
= 2892 3837
imp 3838 89
all 3839
imp 3840 89
* 1 3837
+ 3842 2890
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3841 3848
imp 3849 89
imp 3850 89
imp 3833 3851
imp 3852 89
imp 3853 89
imp 232 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
+ 1387 747
= 169 3863
imp 3864 89
all 3865
imp 3866 89
imp 3867 1322
all 3868
all 3869
s 1155
* 3871 5
s 3872
= 722 3873
imp 3874 89
all 3875
imp 3876 89
* 1 3873
+ 3878 112
= 17 3879
imp 3880 89
all 3881
imp 3882 89
imp 3883 89
imp 3877 3884
imp 3885 89
imp 3886 89
imp 3870 3887
imp 3888 89
imp 3889 89
imp 232 3890
imp 3891 89
imp 3892 89
all 3893
imp 3894 89
imp 3895 89
all 3896
imp 3897 89
s 3863
= 169 3899
imp 3900 89
all 3901
imp 3902 89
imp 3903 1322
all 3904
all 3905
* 112 780
s 3907
+ 3908 1
s 3871
* 3910 5
s 3911
= 3909 3912
imp 3913 89
all 3914
imp 3915 89
* 1 3912
+ 3917 3907
= 17 3918
imp 3919 89
all 3920
imp 3921 89
imp 3922 89
imp 3916 3923
imp 3924 89
imp 3925 89
imp 3906 3926
imp 3927 89
imp 3928 89
imp 232 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 3934 89
all 3935
imp 3936 89
imp 3898 3937
imp 850 1469
all 3939
all 3940
* 112 1387
s 3942
+ 3943 1
= 3944 859
imp 3945 89
all 3946
imp 3947 89
+ 864 3942
= 17 3949
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 3948 3954
imp 3955 89
imp 3956 89
imp 3941 3957
imp 3958 89
imp 3959 89
imp 232 3960
imp 3961 89
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 1483 3968
all 3969
spec 887 252 1421
spec 3970 133 3971
spec 3938 311 3972
= 3075 3873
imp 3974 89
all 3975
imp 3976 89
+ 3878 3073
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3977 3983
imp 3984 89
imp 3985 89
imp 3870 3986
imp 3987 89
imp 3988 89
imp 232 3989
imp 3990 89
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
all 3995
imp 3996 89
imp 3509 3997
spec 3998 1 1421
mp 1875 3999 1421
mp 3862 3973 4000
subst 3699 3700 3701 3825 4001
subst 3622 3623 148 3669 4002
intro 4003
mp 2810 1421 1421
intro 4005
intro 4006
mp 2812 1421 4007
intro 4008
dne 4009
mp 2810 4004 4010
intro 4011
mp 1875 1421 1421
intro 4013
intro 4014
mp 2812 1421 4015
intro 4016
dne 4017
mp 1875 4012 4018
intro 4019
mp 2813 4020 1421
mp 3586 1421 4021
intro 4022
gen 4023
mp 2815 3546 4024
intro 4025
dne 4026
intro 4027
gen 4028
intro 4029
gen 4030
mp 3324 3484 4031
intro 4032
gen 4033
gen 4034
gen 4035
mp 1201 3283 4036
intro 4037
= 619 2749
imp 4039 89
all 4040
imp 4041 89
+ 2754 127
= 17 4043
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
imp 4042 4048
imp 4049 89
imp 4050 89
imp 2746 4051
imp 4052 89
imp 4053 89
imp 232 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 2774 104
imp 4062 4063
all 4064
all 4065
imp 1152 4066
all 4067
= 619 219
imp 4069 89
all 4070
imp 4071 89
+ 224 127
= 17 4073
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
imp 4072 4078
imp 4079 89
imp 4080 89
imp 2718 4081
imp 4082 89
imp 4083 89
imp 232 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 2729 104
imp 4092 4093
all 4094
all 4095
ind 1152
= 17 1
imp 3338 1035
spec 1037 17 1421
spec 4099 1 4100
mp 2729 4101 1421
subst 2691 1 51 4102 2693
spec 4099 5 4100
mp 4092 4104 1421
subst 4098 51 1 4103 4105
intro 4106
intro 4107
gen 4108
gen 4109
mp 4096 4097 4110
= 17 2786
imp 4112 89
imp 2785 4113
imp 4114 89
imp 4115 89
all 4116
= 169 2155
imp 4118 89
all 4119
imp 4120 89
imp 4121 932
all 4122
all 4123
s 846
* 4125 5
s 4126
= 722 4127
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
imp 4124 4141
imp 4142 89
imp 4143 89
imp 232 4144
imp 4145 89
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 2541 2602
imp 4153 89
imp 4154 89
imp 232 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 4163 2811
imp 4164 89
imp 4165 89
all 4166
imp 4167 89
imp 4152 4168
imp 850 1403
all 4170
all 4171
imp 4172 1051
imp 4173 89
imp 4174 89
imp 232 4175
imp 4176 89
imp 4177 89
all 4178
imp 4179 89
imp 4180 89
all 4181
imp 4182 89
imp 1066 1322
all 4184
all 4185
imp 4186 1101
imp 4187 89
imp 4188 89
imp 232 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
imp 4194 89
all 4195
imp 4196 89
imp 4197 3512
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4183 4202
all 4203
spec 1123 112 1421
spec 4204 17 4205
spec 4169 5 4206
mp 4062 4207 1421
= 17 2809
imp 4209 89
imp 4163 4210
imp 4211 89
imp 4212 89
all 4213
= 619 4127
imp 4215 89
all 4216
imp 4217 89
+ 4132 127
= 17 4219
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
imp 4218 4224
imp 4225 89
imp 4226 89
imp 4124 4227
imp 4228 89
imp 4229 89
imp 232 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
= 169 2217
imp 4239 89
all 4240
imp 4241 89
imp 4242 1403
all 4243
all 4244
s 2094
* 4246 5
s 4247
= 722 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 112
= 17 4254
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
imp 4252 4259
imp 4260 89
imp 4261 89
imp 4245 4262
imp 4263 89
imp 4264 89
imp 232 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 2575 2959
imp 4274 89
imp 4275 89
imp 232 4276
imp 4277 89
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 3512
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
imp 4273 4289
spec 3542 112 3543
spec 4290 5 4291
mp 4238 4292 1421
= 112 17
= 127 1
* 17 569
= 4296 1
mp 4209 1421 1421
intro 4298
intro 4299
mp 4211 1421 4300
intro 4301
dne 4302
subst 2437 17 2809 4303 2449
= 4296 3510
= 619 2096
imp 4306 89
all 4307
imp 4308 89
+ 2101 127
= 17 4310
imp 4311 89
all 4312
imp 4313 89
imp 4314 89
imp 4309 4315
imp 4316 89
imp 4317 89
imp 2541 4318
imp 4319 89
imp 4320 89
imp 232 4321
imp 4322 89
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
= 2025 2157
imp 4330 89
all 4331
imp 4332 89
+ 2162 252
= 17 4334
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
imp 4333 4339
imp 4340 89
imp 4341 89
imp 2575 4342
imp 4343 89
imp 4344 89
imp 232 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 4284 4098
imp 4353 4354
imp 3182 104
imp 2631 4356
all 4357
spec 4358 5 1421
spec 4355 1 4359
= 112 253
imp 4361 89
imp 4329 4362
mp 4329 1421 1421
intro 4364
intro 4365
mp 4363 1421 4366
intro 4367
dne 4368
mp 4329 4360 4369
mp 4163 1421 1421
intro 4371
intro 4372
mp 4211 1421 4373
intro 4374
dne 4375
mp 4163 4370 4376
refl 253
law 4378
subst 4305 5 1 4377 4379
subst 4297 2809 17 4304 4380
mp 4361 1421 1421
intro 4382
intro 4383
mp 4363 1421 4384
intro 4385
dne 4386
subst 4295 253 17 4381 4387
mp 4294 1421 4388
intro 4389
gen 4390
mp 4214 4293 4391
intro 4392
dne 4393
mp 37 1421 4394
intro 4395
gen 4396
mp 4117 4208 4397
intro 4398
dne 4399
intro 4400
intro 4401
gen 4402
gen 4403
intro 4404
gen 4405
mp 4068 4111 4406
gen 4407
mp 1154 4038 4408
intro 4409
imp 4117 89
= 112 2809
imp 4412 89
imp 4163 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
* 620 17
s 4419
= 7 4420
imp 4421 89
all 4422
imp 4423 89
* 1 4420
+ 4425 5
= 112 4426
imp 4427 89
all 4428
imp 4429 89
imp 4430 89
imp 4424 4431
imp 4432 89
imp 4433 89
all 4434
= 252 244
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
imp 242 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
all 4445
spec 393 5 1421
spec 4446 1 4447
spec 391 112 4448
= 127 3510
imp 4450 89
imp 4284 4451
imp 4452 89
imp 4453 89
all 4454
imp 4455 89
spec 4454 1 1421
= 127 225
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
imp 223 4462
imp 4463 89
= 569 244
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 242 4469
imp 4470 89
= 569 924
imp 4472 89
all 4473
imp 4474 89
imp 4475 89
imp 923 4476
imp 4477 89
imp 4471 4478
imp 1205 4479
all 4480
all 4481
= 169 1210
imp 4483 89
all 4484
imp 4485 89
+ 1215 17
= 127 4487
imp 4488 89
all 4489
imp 4490 89
imp 4491 89
imp 4486 4492
imp 4493 89
imp 4494 89
imp 4482 4495
imp 4496 89
imp 4497 89
imp 4464 4498
imp 4499 89
imp 4500 89
all 4501
imp 4502 89
spec 4161 17 1421
* 51 17
s 4505
= 217 4506
imp 4507 89
all 4508
imp 4509 89
* 1 4506
+ 4511 51
= 112 4512
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 4510 4517
imp 4518 89
* 256 127
s 4520
= 1069 4521
imp 4522 89
all 4523
imp 4524 89
* 1 4521
+ 4526 1067
= 252 4527
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4525 4532
imp 4533 89
imp 804 4534
imp 1066 4535
all 4536
all 4537
imp 4538 4434
imp 4539 89
imp 4540 89
imp 4519 4541
imp 4542 89
spec 4501 5 1421
mp 4519 1421 1421
= 722 2155
imp 4546 89
all 4547
imp 4548 89
= 7 441
imp 4550 89
all 4551
imp 4552 89
* 1 441
+ 4554 5
= 569 4555
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
imp 4553 4560
imp 4561 89
s 356
* 4563 252
s 4564
= 919 4565
imp 4566 89
all 4567
imp 4568 89
* 1 4565
+ 4570 917
= 569 4571
imp 4572 89
all 4573
imp 4574 89
imp 4575 89
imp 4569 4576
imp 4577 89
imp 4562 4578
imp 4549 4579
* 256 569
s 4581
= 1390 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 1388
= 576 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 585 4595
imp 4242 4596
all 4597
spec 4598 5 1421
spec 4580 1 4599
= 1488 2094
imp 4601 89
all 4602
imp 4603 89
= 722 747
imp 4605 89
all 4606
imp 4607 89
= 1601 5
imp 4609 89
all 4610
imp 4611 89
imp 4612 1823
imp 4608 4613
spec 2432 569 2433
spec 4614 846 4615
mp 1066 4616 1421
spec 102 569 1421
mp 4604 4617 4618
mp 2743 4600 4619
mp 804 4620 1421
intro 4621
intro 4622
gen 4623
gen 4624
mp 4538 1421 4625
mp 4433 4626 1421
intro 4627
mp 4540 4545 4628
intro 4629
mp 4543 4544 4630
intro 4631
mp 4503 4504 4632
intro 4633
mp 4163 1421 4634
* 2747 17
s 4636
= 994 4637
imp 4638 89
all 4639
imp 4640 89
* 1 4637
+ 4642 992
= 112 4643
imp 4644 89
all 4645
imp 4646 89
imp 4647 89
imp 4641 4648
imp 4649 89
= 619 4637
imp 4651 89
all 4652
imp 4653 89
+ 4642 127
= 112 4655
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 4654 4660
imp 4661 89
* 4125 112
s 4663
= 2025 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 252
= 127 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 127 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 4295
imp 4677 4690
* 4246 127
s 4692
= 169 4693
imp 4694 89
all 4695
imp 4696 89
* 1 4693
+ 4698 17
= 252 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4697 4704
imp 4705 89
= 7 4693
imp 4707 89
all 4708
imp 4709 89
+ 4698 5
= 252 4711
imp 4712 89
all 4713
imp 4714 89
imp 4715 89
imp 4710 4716
imp 4717 89
imp 4718 104
imp 4706 4719
all 4720
= 169 441
imp 4722 89
all 4723
imp 4724 89
+ 4554 17
= 569 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4562 104
imp 4733 4734
all 4735
all 4736
= 576 519
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
imp 517 4742
imp 4743 89
= 576 674
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
imp 673 4749
imp 4750 89
imp 4751 104
imp 4744 4752
all 4753
all 4754
all 4755
spec 687 17 1421
spec 4756 5 4757
spec 4737 618 4758
spec 4721 112 4759
spec 4691 2809 4760
mp 4662 4761 1421
= 2025 620
imp 4763 89
all 4764
imp 4765 89
= 2093 846
imp 4767 89
all 4768
imp 4769 89
* 846 112
s 4771
= 7 4772
imp 4773 89
all 4774
imp 4775 89
* 1 4772
+ 4777 5
= 127 4778
imp 4779 89
all 4780
imp 4781 89
imp 4782 89
imp 4776 4783
imp 4784 89
= 817 4664
imp 4786 89
all 4787
imp 4788 89
+ 4669 815
= 127 4790
imp 4791 89
all 4792
imp 4793 89
imp 4794 89
imp 4789 4795
imp 4796 89
imp 4785 4797
imp 4770 4798
imp 2743 4535
all 4800
spec 4801 127 1421
spec 4799 1 4802
spec 92 618 1421
mp 4766 4803 4804
mp 4433 4805 1421
mp 4650 4762 4806
mp 4412 4635 4807
intro 4808
mp 4415 4457 4809
intro 4810
mp 4456 1421 4811
intro 4812
gen 4813
mp 4435 4449 4814
intro 4815
dne 4816
intro 4817
mp 1050 1421 1421
intro 4819
intro 4820
mp 1052 1421 4821
intro 4822
dne 4823
mp 1050 4818 4824
intro 4825
mp 853 1421 1421
intro 4827
intro 4828
mp 1052 1421 4829
intro 4830
dne 4831
mp 853 4826 4832
intro 4833
mp 1053 1421 1421
intro 4835
intro 4836
mp 1055 1421 4837
intro 4838
dne 4839
mp 1053 4834 4840
intro 4841
mp 232 1421 1421
intro 4843
intro 4844
mp 1055 1421 4845
intro 4846
dne 4847
mp 232 4842 4848
intro 4849
mp 1056 4850 1421
mp 4418 1421 4851
intro 4852
gen 4853
mp 1058 1421 4854
intro 4855
dne 4856
mp 4411 1421 4857
intro 4858
gen 4859
mp 1061 1421 4860
intro 4861
dne 4862
intro 4863
gen 4864
gen 4865
gen 4866
mp 1124 4410 4867
intro 4868
= 5 51
= 17 51
= 619 4506
imp 4872 89
all 4873
imp 4874 89
+ 4511 127
= 112 4876
imp 4877 89
all 4878
imp 4879 89
imp 4880 89
imp 4875 4881
imp 4882 89
= 7 4506
imp 4884 89
all 4885
imp 4886 89
+ 4511 5
= 112 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 89
imp 4887 4893
imp 4894 89
= 112 1
imp 4895 4896
imp 4883 4897
* 51 112
s 4899
= 169 4900
imp 4901 89
all 4902
imp 4903 89
* 1 4900
+ 4905 17
= 127 4906
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 4904 4911
imp 4912 89
= 7 4900
imp 4914 89
all 4915
imp 4916 89
+ 4905 5
= 127 4918
imp 4919 89
all 4920
imp 4921 89
imp 4922 89
imp 4917 4923
imp 4924 89
imp 4925 104
imp 4913 4926
all 4927
= 569 519
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
imp 517 4933
imp 4934 89
= 569 674
imp 4936 89
all 4937
imp 4938 89
imp 4939 89
imp 673 4940
imp 4941 89
imp 4942 104
imp 4935 4943
all 4944
all 4945
all 4946
spec 687 5 1421
spec 4947 1 4948
spec 685 0 4949
spec 4928 17 4950
spec 4898 51 4951
mp 1022 4952 1421
mp 232 4953 1421
intro 4954
mp 1022 1421 1421
intro 4956
intro 4957
mp 1024 1421 4958
intro 4959
dne 4960
mp 1022 4955 4961
intro 4962
mp 1010 1421 1421
intro 4964
intro 4965
mp 1024 1421 4966
intro 4967
dne 4968
mp 1010 4963 4969
intro 4970
mp 1025 1421 1421
intro 4972
intro 4973
mp 1027 1421 4974
intro 4975
dne 4976
mp 1025 4971 4977
intro 4978
mp 1027 1421 4845
intro 4980
dne 4981
mp 232 4979 4982
intro 4983
mp 1028 4984 1421
mp 4871 1421 4985
intro 4986
gen 4987
mp 1030 1421 4988
intro 4989
dne 4990
mp 4870 1421 4991
intro 4992
gen 4993
mp 1033 1421 4994
intro 4995
dne 4996
intro 4997
gen 4998
gen 4999
mp 1038 4869 5000
intro 5001
+ 148 1
= 5003 17
imp 5004 89
all 5005
imp 5006 89
= 113 148
imp 5008 89
all 5009
imp 5010 89
= 128 146
imp 5012 89
all 5013
imp 5014 89
= 147 5
imp 5016 89
all 5017
imp 5018 89
imp 5019 692
imp 5015 5020
= 1285 17
imp 5022 89
all 5023
imp 5024 89
imp 108 1546
imp 5025 5026
all 5027
spec 125 17 1421
spec 5028 70 5029
spec 5021 5 5030
= 128 2971
imp 5032 89
all 5033
imp 5034 89
imp 302 5035
spec 332 17 1421
spec 5036 1 5037
imp 2678 302
imp 97 5039
spec 210 0 1421
spec 5040 1 5041
spec 97 1 1421
mp 97 5042 5043
refl 0
law 5045
subst 191 0 1 1421 5046
mp 191 1421 5047
intro 5048
mp 2678 5044 5049
mp 302 5038 5050
mp 5011 5031 5051
= 148 1
imp 5053 5019
spec 110 70 1421
spec 5054 5 5055
mp 984 5056 1421
mp 5007 5052 5057
intro 5058
* 17 0
mul0 17
law 5061
= 148 311
refl 70
law 5064
subst 5063 1 0 1421 5065
subst 5053 5060 0 5062 5066
= 1 148
subst 5068 70 5 1421 5065
subst 4098 70 0 5067 5069
mp 1424 1421 5070
intro 5071
mp 192 5059 5072
mp 117 1421 5073
intro 5074
gen 5075
mp 986 1421 5076
intro 5077
dne 5078
intro 5079
intro 5080
gen 5081
gen 5082
mp 991 5002 5083
intro 5084
mp 971 1421 1421
intro 5086
intro 5087
mp 973 2512 5088
intro 5089
dne 5090
mp 901 5091 1421
mp 905 5092 1421
intro 5093
intro 5094
intro 5095
gen 5096
gen 5097
gen 5098
mp 983 5085 5099
intro 5100
imp 204 89
spec 616 1 1421
spec 615 5 5103
mp 5102 5104 1421
mp 186 1421 5105
intro 5106
dne 5107
intro 5108
gen 5109
gen 5110
mp 897 5101 5111
intro 5112
imp 1062 89
all 5114
imp 5115 89
imp 891 5116
all 5117
imp 1034 89
all 5119
imp 5120 89
ind 891
spec 5119 51 1421
spec 287 1 1421
mp 287 5123 5124
intro 5125
mp 5121 5122 5126
imp 2774 89
all 5128
imp 5129 89
* 1 17
spec 5128 5131 1421
* 112 569
s 5133
+ 5134 1
= 5135 2749
imp 5136 89
all 5137
imp 5138 89
+ 2754 5133
= 17 5140
imp 5141 89
all 5142
imp 5143 89
imp 5144 89
imp 5139 5145
imp 5146 89
imp 5147 89
imp 2746 5148
imp 5149 89
imp 5150 89
imp 232 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 1112 5159
* 112 576
s 5161
+ 5162 1
= 5163 859
imp 5164 89
all 5165
imp 5166 89
+ 864 5161
= 17 5168
imp 5169 89
all 5170
imp 5171 89
imp 5172 89
imp 5167 5173
imp 5174 89
imp 5175 89
imp 2797 5176
imp 5177 89
imp 5178 89
imp 232 5179
imp 5180 89
imp 5181 89
all 5182
imp 5183 89
imp 5184 89
all 5185
imp 5186 89
imp 946 5187
all 5188
spec 887 17 1421
spec 5189 5 5190
spec 5160 1 5191
mp 845 5192 1421
mp 884 5132 5193
intro 5194
mp 5130 1421 5195
intro 5196
gen 5197
mp 890 1421 5198
intro 5199
dne 5200
intro 5201
gen 5202
mp 5118 5127 5203
gen 5204
mp 893 5113 5205
intro 5206
* 127 569
s 5208
+ 5209 1
= 5210 2749
imp 5211 89
all 5212
imp 5213 89
+ 2754 5208
= 17 5215
imp 5216 89
all 5217
imp 5218 89
imp 5219 89
imp 5214 5220
imp 5221 89
imp 5222 89
imp 2746 5223
imp 5224 89
imp 5225 89
imp 232 5226
imp 5227 89
imp 5228 89
all 5229
imp 5230 89
imp 5231 89
all 5232
imp 5233 89
* 252 576
s 5235
+ 5236 1
= 5237 4127
imp 5238 89
all 5239
imp 5240 89
+ 4132 5235
= 17 5242
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 5241 5247
imp 5248 89
imp 5249 89
imp 4124 5250
imp 5251 89
imp 5252 89
imp 232 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
= 7 438
imp 5262 89
all 5263
imp 5264 89
* 1 438
+ 5266 5
= 569 5267
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
imp 5265 5272
imp 5273 89
imp 5274 251
imp 4121 5275
all 5276
all 5277
imp 5278 89
imp 5249 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
imp 5284 89
all 5285
imp 585 251
imp 4242 5287
all 5288
all 5289
imp 5290 89
imp 4261 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
* 17 127
= 780 749
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
imp 746 5305
imp 5306 89
imp 5307 251
imp 740 5308
all 5309
all 5310
imp 5311 89
imp 736 5312
imp 5313 89
imp 5314 89
all 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
all 5320
all 5321
spec 772 5 1421
spec 5322 1 5323
spec 770 356 5324
spec 5299 5300 5325
* 569 747
s 5327
+ 5328 1
= 5329 4248
imp 5330 89
all 5331
imp 5332 89
+ 4253 5327
= 17 5334
imp 5335 89
all 5336
imp 5337 89
imp 5338 89
imp 5333 5339
imp 5340 89
imp 5341 89
imp 4245 5342
imp 5343 89
imp 5344 89
imp 232 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5350 89
all 5351
imp 5352 89
s 1387
= 169 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 1322
all 5359
all 5360
* 576 780
s 5362
+ 5363 1
s 2155
* 5365 5
s 5366
= 5364 5367
imp 5368 89
all 5369
imp 5370 89
* 1 5367
+ 5372 5362
= 17 5373
imp 5374 89
all 5375
imp 5376 89
imp 5377 89
imp 5371 5378
imp 5379 89
imp 5380 89
imp 5361 5381
imp 5382 89
imp 5383 89
imp 232 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
= 112 225
imp 5393 89
all 5394
imp 5395 89
imp 5396 89
imp 223 5397
imp 5398 89
= 252 1395
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
imp 1394 5404
imp 5405 89
imp 4442 5406
imp 4242 5407
all 5408
all 5409
= 112 5334
imp 5411 89
all 5412
imp 5413 89
imp 5414 89
imp 5333 5415
imp 5416 89
imp 5417 89
imp 5410 5418
imp 5419 89
imp 5420 89
imp 5399 5421
imp 5422 89
imp 5423 89
all 5424
imp 5425 89
spec 5390 5 1421
spec 5424 1 1421
= 217 4900
imp 5429 89
all 5430
imp 5431 89
+ 4905 51
= 127 5433
imp 5434 89
all 5435
imp 5436 89
imp 5437 89
imp 5432 5438
imp 5439 89
= 289 846
imp 5441 89
all 5442
imp 5443 89
= 289 2094
imp 5445 89
all 5446
imp 5447 89
* 51 127
s 5449
= 7 5450
imp 5451 89
all 5452
imp 5453 89
* 1 5450
+ 5455 5
= 252 5456
imp 5457 89
all 5458
imp 5459 89
imp 5460 89
imp 5454 5461
imp 5462 89
imp 5463 4895
imp 5448 5464
spec 5277 0 1421
spec 5465 51 5466
spec 293 252 1421
mp 5444 5467 5468
mp 5440 5469 1421
mp 232 1421 5470
= 5 576
imp 5472 89
* 256 252
s 5474
= 919 5475
imp 5476 89
all 5477
imp 5478 89
* 1 5475
+ 5480 917
= 569 5481
imp 5482 89
all 5483
imp 5484 89
imp 5485 89
imp 5479 5486
imp 5487 89
+ 256 1
= 5489 2155
imp 5490 89
all 5491
imp 5492 89
+ 4563 1
= 5494 2217
imp 5495 89
all 5496
imp 5497 89
* 4563 569
s 5499
= 7 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 5
= 576 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
* 4563 127
s 5514
= 7 5515
imp 5516 89
all 5517
imp 5518 89
* 1 5515
+ 5520 5
= 252 5521
imp 5522 89
all 5523
imp 5524 89
imp 5525 89
imp 5519 5526
imp 5527 89
imp 5513 5528
imp 5498 5529
* 1 747
imp 756 5274
imp 5358 5532
all 5533
spec 5534 6 1421
spec 5530 5531 5535
= 5494 6
imp 5537 89
all 5538
imp 5539 89
imp 1823 5540
spec 175 6 1421
spec 5541 576 5542
mp 1205 5543 1421
mp 5493 5536 5544
= 722 780
imp 5546 89
all 5547
imp 5548 89
* 356 569
s 5550
= 7 5551
imp 5552 89
all 5553
imp 5554 89
* 1 5551
+ 5556 5
= 576 5557
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
imp 5555 5562
imp 5563 89
= 1390 5500
imp 5565 89
all 5566
imp 5567 89
+ 5505 1388
= 576 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 5564 5576
imp 5549 5577
* 256 576
s 5579
= 1309 5580
imp 5581 89
all 5582
imp 5583 89
* 1 5580
+ 5585 1307
= 747 5586
imp 5587 89
all 5588
imp 5589 89
imp 5590 89
imp 5584 5591
imp 5592 89
imp 756 5593
imp 2151 5594
all 5595
spec 5596 5 1421
spec 5578 1 5597
mp 1205 5598 1421
all 5534
s 1306
= 169 5601
imp 5602 89
all 5603
imp 5604 89
imp 5605 790
all 5606
all 5607
= 722 2217
imp 5609 89
all 5610
imp 5611 89
imp 681 5564
imp 5612 5613
imp 5608 5614
s 1453
= 169 5616
imp 5617 89
all 5618
imp 5619 89
* 168 780
s 5621
= 7 5622
imp 5623 89
all 5624
imp 5625 89
* 1 5622
+ 5627 5
= 1387 5628
imp 5629 89
all 5630
imp 5631 89
imp 5632 89
imp 5626 5633
imp 5634 89
imp 5635 756
imp 5620 5636
all 5637
all 5638
imp 5274 756
imp 5358 5640
imp 5639 5641
all 5642
* 168 1387
s 5644
= 7 5645
imp 5646 89
all 5647
imp 5648 89
* 1 5645
+ 5650 5
= 1306 5651
imp 5652 89
all 5653
imp 5654 89
imp 5655 89
imp 5649 5656
imp 5657 89
imp 5658 789
imp 568 5659
all 5660
all 5661
imp 585 789
imp 797 5663
imp 5662 5664
all 5665
all 5666
* 168 1306
s 5668
= 7 5669
imp 5670 89
all 5671
imp 5672 89
* 1 5669
+ 5674 5
= 1453 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5673 5680
imp 5681 89
= 1387 578
imp 5683 89
all 5684
imp 5685 89
imp 5686 89
imp 575 5687
imp 5688 89
imp 5682 5689
imp 568 5690
all 5691
all 5692
= 747 700
imp 5694 89
all 5695
imp 5696 89
imp 5697 89
imp 698 5698
imp 5699 89
imp 5700 5635
imp 797 5701
imp 5693 5702
all 5703
all 5704
all 5705
* 168 1453
s 5707
= 7 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 5
= 1566 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 585
imp 568 5722
all 5723
all 5724
imp 804 5658
imp 797 5726
imp 5725 5727
all 5728
all 5729
all 5730
all 5731
= 1651 782
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
imp 779 5737
imp 5738 89
imp 5739 585
imp 568 5740
all 5741
all 5742
= 1453 578
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
imp 575 5748
imp 5749 89
imp 804 5750
imp 797 5751
imp 5743 5752
all 5753
all 5754
all 5755
all 5756
all 5757
spec 813 252 1421
spec 5758 127 5759
spec 5732 112 5760
spec 5706 17 5761
spec 5667 2094 5762
spec 5643 5 5763
spec 5615 1 5764
mp 5600 5765 1421
mp 4121 5766 1421
mp 251 5767 1421
mp 5274 5599 5768
mp 5488 5545 5769
intro 5770
= 25 747
imp 5772 89
all 5773
imp 5774 89
imp 4098 89
imp 5776 1823
imp 121 5777
spec 210 5 1421
spec 5778 576 5779
imp 2014 121
spec 325 5 1421
spec 5781 576 5782
mp 4121 5783 1421
mp 5775 5780 5784
mp 5473 5785 1421
mp 1205 5771 5786
mp 931 1421 5787
intro 5788
* 17 1387
s 5790
+ 5791 1
s 6
* 5793 127
s 5794
= 5792 5795
imp 5796 89
all 5797
imp 5798 89
* 1 5795
+ 5800 5790
= 252 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5799 5806
imp 5807 89
subst 2823 5 576 1421 2831
s 2217
* 5810 127
s 5811
= 1390 5812
imp 5813 89
all 5814
imp 5815 89
* 1 5812
+ 5817 1388
= 252 5818
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
imp 5816 5823
imp 5824 89
* 2155 112
s 5826
= 7 5827
imp 5828 89
all 5829
imp 5830 89
* 1 5827
+ 5832 5
= 127 5833
imp 5834 89
all 5835
imp 5836 89
imp 5837 89
imp 5831 5838
imp 5839 89
+ 2094 1
= 5841 5827
imp 5842 89
all 5843
imp 5844 89
+ 5832 576
= 127 5846
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
imp 5845 5851
imp 5852 89
+ 2155 1
* 2217 127
s 5855
= 5854 5856
imp 5857 89
all 5858
imp 5859 89
* 1 5856
+ 5861 747
= 252 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5860 5867
imp 5868 89
= 7 5856
imp 5870 89
all 5871
imp 5872 89
+ 5861 5
= 252 5874
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 5873 5879
imp 5880 89
= 576 1
imp 5881 5882
imp 5869 5883
* 5354 252
s 5885
= 169 5886
imp 5887 89
all 5888
imp 5889 89
* 1 5886
+ 5891 17
= 569 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5890 5897
imp 5898 89
= 7 5886
imp 5900 89
all 5901
imp 5902 89
+ 5891 5
= 569 5904
imp 5905 89
all 5906
imp 5907 89
imp 5908 89
imp 5903 5909
imp 5910 89
imp 5911 104
imp 5899 5912
all 5913
= 169 5551
imp 5915 89
all 5916
imp 5917 89
+ 5556 17
= 576 5919
imp 5920 89
all 5921
imp 5922 89
imp 5923 89
imp 5918 5924
imp 5925 89
imp 5564 104
imp 5926 5927
all 5928
all 5929
= 747 519
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 517 5935
imp 5936 89
= 747 674
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 673 5942
imp 5943 89
imp 5944 104
imp 5937 5945
all 5946
all 5947
all 5948
spec 687 112 1421
spec 5949 17 5950
spec 5930 576 5951
spec 5914 569 5952
spec 5884 1 5953
* 2155 252
s 5955
= 5841 5956
imp 5957 89
all 5958
imp 5959 89
* 1 5956
+ 5961 576
= 569 5962
imp 5963 89
all 5964
imp 5965 89
imp 5966 89
imp 5960 5967
imp 5968 89
= 5854 2155
imp 5970 89
all 5971
imp 5972 89
+ 2217 1
= 5974 2217
imp 5975 89
all 5976
imp 5977 89
* 2217 569
s 5979
= 7 5980
imp 5981 89
all 5982
imp 5983 89
* 1 5980
+ 5985 5
= 576 5986
imp 5987 89
all 5988
imp 5989 89
imp 5990 89
imp 5984 5991
imp 5992 89
imp 5993 5881
imp 5978 5994
spec 5534 576 1421
spec 5995 569 5996
spec 92 2094 1421
mp 5973 5997 5998
mp 5969 5999 1421
mp 5853 5954 6000
= 169 482
imp 6002 89
all 6003
imp 6004 89
* 1 482
+ 6006 17
= 252 6007
imp 6008 89
all 6009
imp 6010 89
imp 6011 89
imp 6005 6012
imp 6013 89
subst 6014 5 576 1421 1421
mp 5840 6001 6015
subst 5825 569 1 6016 1421
subst 5808 576 5 5809 6017
mp 931 1421 6018
intro 6019
mp 5473 5789 6020
intro 6021
dne 6022
intro 6023
intro 6024
gen 6025
gen 6026
mp 4124 1421 6027
mp 5249 6028 1421
intro 6029
mp 5252 5471 6030
intro 6031
mp 5255 5428 6032
intro 6033
mp 5426 5427 6034
intro 6035
intro 6036
mp 5278 1421 1421
intro 6038
intro 6039
mp 5280 1421 6040
intro 6041
dne 6042
mp 5278 6037 6043
intro 6044
mp 5249 1421 1421
intro 6046
intro 6047
mp 5280 1421 6048
intro 6049
dne 6050
mp 5249 6045 6051
intro 6052
mp 5281 6053 1421
mp 5392 1421 6054
intro 6055
gen 6056
mp 5283 1421 6057
intro 6058
dne 6059
mp 5353 1421 6060
intro 6061
gen 6062
mp 5286 5326 6063
intro 6064
dne 6065
intro 6066
mp 736 1421 1421
intro 6068
intro 6069
mp 835 1421 6070
intro 6071
dne 6072
mp 736 6067 6073
intro 6074
mp 833 1421 1421
intro 6076
intro 6077
mp 835 1421 6078
intro 6079
dne 6080
mp 833 6075 6081
intro 6082
mp 836 1421 1421
intro 6084
intro 6085
mp 838 1421 6086
intro 6087
dne 6088
mp 836 6083 6089
intro 6090
mp 838 1421 4845
intro 6092
dne 6093
mp 232 6091 6094
intro 6095
mp 839 6096 1421
mp 5261 1421 6097
intro 6098
gen 6099
mp 841 1421 6100
intro 6101
dne 6102
mp 5234 1421 6103
intro 6104
gen 6105
mp 844 1421 6106
intro 6107
dne 6108
intro 6109
gen 6110
gen 6111
gen 6112
mp 888 5207 6113
intro 6114
* 356 576
s 6116
= 7 6117
imp 6118 89
all 6119
imp 6120 89
* 1 6117
+ 6122 5
= 747 6123
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
imp 6121 6128
imp 6129 89
imp 6130 89
all 6131
imp 789 89
all 6133
imp 6134 89
= 1387 244
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 242 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
all 6145
spec 393 569 1421
spec 6146 252 6147
spec 6135 5 6148
= 169 6117
imp 6150 89
all 6151
imp 6152 89
+ 6122 17
= 747 6154
imp 6155 89
all 6156
imp 6157 89
imp 6158 89
imp 6153 6159
imp 6160 89
* 618 747
s 6162
= 7 6163
imp 6164 89
all 6165
imp 6166 89
* 1 6163
+ 6168 5
= 780 6169
imp 6170 89
all 6171
imp 6172 89
imp 6173 89
imp 6167 6174
imp 6175 89
* 618 569
s 6177
= 169 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 17
= 576 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
= 7 6178
imp 6192 89
all 6193
imp 6194 89
+ 6183 5
= 576 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
imp 6203 104
imp 6191 6204
* 620 576
s 6206
= 169 6207
imp 6208 89
all 6209
imp 6210 89
* 1 6207
+ 6212 17
= 747 6213
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 6211 6218
imp 6219 89
= 7 6207
imp 6221 89
all 6222
imp 6223 89
+ 6212 5
= 747 6225
imp 6226 89
all 6227
imp 6228 89
imp 6229 89
imp 6224 6230
imp 6231 89
imp 6232 104
imp 6220 6233
all 6234
* 356 747
s 6236
= 169 6237
imp 6238 89
all 6239
imp 6240 89
* 1 6237
+ 6242 17
= 780 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6241 6248
imp 6249 89
= 7 6237
imp 6251 89
all 6252
imp 6253 89
+ 6242 5
= 780 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
imp 6262 104
imp 6250 6263
all 6264
all 6265
= 1387 519
imp 6267 89
all 6268
imp 6269 89
imp 6270 89
imp 517 6271
imp 6272 89
= 1387 674
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 673 6278
imp 6279 89
imp 6280 104
imp 6273 6281
all 6282
all 6283
all 6284
spec 687 252 1421
spec 6285 127 6286
spec 6266 17 6287
spec 6235 1 6288
spec 6205 5 6289
= 619 252
imp 6291 89
all 6292
imp 6293 89
imp 6176 6203
imp 6294 6295
imp 740 5636
all 6297
spec 6298 17 1421
spec 6296 1 6299
mp 1861 6300 1421
mp 6130 6301 1421
mp 4562 6290 6302
mp 4733 6303 1421
subst 6176 1 5 6304 1421
mp 6161 1421 6305
intro 6306
gen 6307
mp 6132 6149 6308
intro 6309
dne 6310
intro 6311
intro 6312
intro 6313
gen 6314
gen 6315
gen 6316
gen 6317
gen 6318
gen 6319
gen 6320
mp 814 6115 6321
intro 6322
imp 421 341
imp 302 6324
all 6325
+ 252 17
+ 6327 1
= 6328 5
imp 6329 89
all 6330
imp 6331 89
imp 6332 89
imp 6326 6333
imp 6334 89
imp 6335 89
imp 302 6336
imp 6337 89
imp 6338 89
all 6339
+ 569 112
+ 6341 1
= 6342 5
imp 6343 89
all 6344
imp 6345 89
imp 6346 89
imp 344 6347
imp 6348 89
imp 6349 89
imp 302 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
spec 354 113 1421
spec 6355 5 6356
imp 789 251
imp 1066 6358
all 6359
all 6360
imp 6361 89
imp 1136 6362
imp 6363 89
imp 6364 89
all 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 756 707
imp 740 6371
all 6372
all 6373
imp 6374 89
all 6375
= 8 252
imp 6377 89
all 6378
imp 6379 89
imp 6380 341
imp 302 6381
all 6382
imp 789 707
imp 1066 6384
all 6385
all 6386
imp 6387 89
all 6388
imp 6389 89
imp 1632 6390
imp 6383 6391
imp 302 6392
imp 5635 707
imp 568 6394
all 6395
all 6396
imp 6397 89
all 6398
imp 6399 89
imp 1717 6400
imp 344 6401
imp 302 6402
all 6403
= 1306 578
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
imp 575 6409
imp 6410 89
imp 6411 707
imp 568 6412
all 6413
all 6414
imp 6415 89
all 6416
imp 6417 89
imp 4612 6418
imp 344 6419
imp 302 6420
all 6421
all 6422
spec 720 127 1421
spec 6423 112 6424
spec 6404 17 6425
spec 6393 1 6426
mp 302 6427 1421
mp 6326 6428 1421
= 1285 6327
imp 6430 89
all 6431
imp 6432 89
= 1341 6341
imp 6434 89
all 6435
imp 6436 89
imp 6346 1632
imp 6437 6438
= 1488 17
imp 6440 89
all 6441
imp 6442 89
imp 108 1717
imp 6443 6444
all 6445
spec 125 127 1421
spec 6446 3792 6447
spec 6439 1 6448
= 3792 3792
spec 6431 5 1421
refl 3792
law 6452
mp 6450 6451 6453
intro 6454
mp 6433 6449 6455
mp 6332 6456 1421
mp 1546 6429 6457
imp 5635 251
imp 1205 6459
all 6460
all 6461
imp 6462 89
imp 2061 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
* 620 112
s 6472
= 619 6473
imp 6474 89
all 6475
imp 6476 89
* 1 6473
+ 6478 127
= 5 6479
imp 6480 89
all 6481
imp 6482 89
imp 6483 89
imp 6477 6484
imp 6485 89
= 127 5267
imp 6487 89
all 6488
imp 6489 89
imp 6490 89
imp 5265 6491
imp 6492 89
= 112 5267
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
imp 5265 6498
imp 6499 89
imp 6493 6500
imp 1066 6501
all 6502
all 6503
imp 6504 89
imp 6486 6505
imp 6506 89
imp 6507 89
all 6508
imp 6380 473
imp 302 6510
all 6511
= 8 569
imp 6513 89
all 6514
imp 6515 89
imp 6516 554
imp 302 6517
all 6518
* 846 127
s 6520
= 169 6521
imp 6522 89
all 6523
imp 6524 89
* 1 6521
+ 6526 17
= 5 6527
imp 6528 89
all 6529
imp 6530 89
imp 6531 89
imp 6525 6532
imp 6533 89
= 252 578
imp 6535 89
all 6536
imp 6537 89
imp 6538 89
imp 575 6539
imp 6540 89
imp 6541 592
imp 1205 6542
all 6543
all 6544
imp 6545 89
imp 6534 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 337 6551
imp 6519 6552
imp 550 6553
imp 337 425
imp 302 6555
all 6556
= 5 4726
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 4725 6562
imp 6563 89
= 569 749
imp 6565 89
all 6566
imp 6567 89
imp 6568 89
imp 746 6569
imp 6570 89
= 112 749
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 746 6576
imp 6577 89
imp 6571 6578
imp 568 6579
all 6580
all 6581
imp 6582 89
imp 6564 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 421 6588
imp 6557 6589
imp 417 6590
all 6591
spec 608 1 1421
spec 607 5 6593
spec 6592 112 6594
spec 6554 17 6595
mp 298 6596 1421
mp 6512 6597 1421
= 6342 17
imp 6599 89
all 6600
imp 6601 89
= 113 6341
imp 6603 89
all 6604
imp 6605 89
+ 576 127
= 128 6607
imp 6608 89
all 6609
imp 6610 89
+ 6607 1
= 6612 5
imp 6613 89
all 6614
imp 6615 89
imp 6616 692
imp 6611 6617
spec 5028 6327 5029
spec 6618 5 6619
+ 17 252
= 6621 6327
spec 6604 252 1421
spec 3740 252 3741
mp 6622 6623 6624
intro 6625
mp 6606 6620 6626
mp 6602 6627 1421
mp 117 6598 6628
imp 5658 251
imp 2089 6630
all 6631
all 6632
imp 6633 89
imp 2109 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
imp 6639 89
all 6640
imp 6641 89
spec 6640 1 1421
imp 789 6500
imp 1066 6644
all 6645
all 6646
imp 6647 89
imp 6486 6648
imp 6649 89
spec 6466 17 1421
mp 6486 1421 1421
= 252 5557
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
imp 5555 6657
imp 6658 89
= 127 5557
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
imp 5555 6664
imp 6665 89
imp 6659 6666
imp 4608 6667
= 252 749
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 746 6673
imp 6674 89
imp 6571 6675
imp 2089 6676
all 6677
spec 6678 5 1421
spec 6668 1 6679
mp 1066 6680 1421
* 356 780
s 6682
= 7 6683
imp 6684 89
all 6685
imp 6686 89
* 1 6683
+ 6688 5
= 1387 6689
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 6687 6694
imp 6695 89
imp 6696 6659
imp 4608 6697
imp 5658 6571
imp 2089 6699
all 6700
spec 6701 5 1421
spec 6698 1 6702
mp 1066 6703 1421
mp 789 6704 1421
mp 6493 6681 6705
intro 6706
intro 6707
gen 6708
gen 6709
mp 6647 6652 6710
intro 6711
mp 6650 6651 6712
intro 6713
mp 6468 6643 6714
intro 6715
intro 6716
mp 6504 1421 1421
intro 6718
intro 6719
mp 6506 1421 6720
intro 6721
dne 6722
mp 6504 6717 6723
intro 6724
intro 6652
intro 6726
mp 6506 1421 6727
intro 6728
dne 6729
mp 6486 6725 6730
intro 6731
mp 6507 6732 1421
mp 6642 1421 6733
intro 6734
gen 6735
mp 6509 6629 6736
intro 6737
dne 6738
mp 6471 1421 6739
intro 6740
gen 6741
mp 6376 6458 6742
intro 6743
dne 6744
intro 6745
mp 6332 1421 1421
intro 6747
intro 6748
mp 6334 1421 6749
intro 6750
dne 6751
mp 6332 6746 6752
intro 6753
mp 6326 1421 1421
intro 6755
intro 6756
mp 6334 1421 6757
intro 6758
dne 6759
mp 6326 6754 6760
intro 6761
mp 6335 1421 1421
intro 6763
intro 6764
mp 6337 1421 6765
intro 6766
dne 6767
mp 6335 6762 6768
intro 6769
mp 302 1421 1421
intro 6771
intro 6772
mp 6337 1421 6773
intro 6774
dne 6775
mp 302 6770 6776
intro 6777
mp 6338 6778 1421
mp 6370 1421 6779
intro 6780
gen 6781
mp 6340 6357 6782
intro 6783
dne 6784
gen 6785
gen 6786
gen 6787
gen 6788
mp 773 6323 6789
intro 6790
= 169 127
imp 6792 89
all 6793
imp 6794 89
imp 756 6500
imp 6795 6796
all 6797
all 6798
imp 6799 89
all 6800
imp 6801 89
imp 337 6802
all 6803
= 25 17
imp 6805 89
all 6806
imp 6807 89
spec 6803 5 1421
spec 92 5 1421
mp 6808 6809 6810
intro 6811
= 169 618
imp 6813 89
all 6814
imp 6815 89
imp 6816 6796
all 6817
all 6818
imp 6819 89
all 6820
imp 6821 89
imp 480 6822
imp 6803 6823
all 6824
= 2 17
imp 6826 89
all 6827
imp 6828 89
imp 236 708
all 6830
all 6831
imp 6832 89
all 6833
imp 6834 89
imp 6829 6835
ind 6803
= 0 244
imp 6838 89
all 6839
imp 6840 89
imp 6841 89
imp 242 6842
imp 6843 89
imp 5274 6844
imp 236 6845
all 6846
all 6847
spec 6833 0 1421
= 722 0
imp 6850 89
all 6851
imp 6852 89
imp 97 1823
imp 6853 6854
spec 2432 0 2433
spec 6855 5 6856
mp 236 6857 1421
mp 6829 6858 2451
mp 2422 2423 6859
intro 6860
dne 6861
intro 6862
intro 6863
gen 6864
gen 6865
mp 6848 6849 6866
intro 6867
intro 6868
mp 6836 6837 6869
mp 337 1421 1421
= 169 620
imp 6872 89
all 6873
imp 6874 89
imp 789 592
imp 6875 6876
all 6877
all 6878
imp 6879 89
all 6880
imp 6881 89
imp 5564 89
all 6883
imp 756 89
all 6885
imp 6886 89
= 780 244
imp 6888 89
all 6889
imp 6890 89
imp 6891 89
imp 242 6892
imp 6893 89
imp 6894 89
all 6895
imp 6896 89
all 6897
spec 393 252 1421
spec 6898 127 6899
spec 6887 5 6900
imp 5635 6578
imp 850 6902
all 6903
all 6904
imp 6905 89
all 6906
imp 6907 89
* 618 252
s 6909
= 169 6910
imp 6911 89
all 6912
imp 6913 89
* 1 6910
+ 6915 17
= 5 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 89
imp 6914 6921
imp 6922 89
imp 6675 6578
imp 740 6924
all 6925
all 6926
imp 6927 89
imp 6923 6928
imp 6929 89
imp 6930 89
all 6931
= 59 569
imp 6933 89
all 6934
imp 6935 89
imp 6380 6936
imp 302 6937
all 6938
* 620 569
s 6940
= 169 6941
imp 6942 89
all 6943
imp 6944 89
* 1 6941
+ 6946 17
= 5 6947
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
imp 6945 6952
imp 6953 89
= 569 782
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 779 6959
imp 6960 89
= 112 782
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
imp 779 6966
imp 6967 89
imp 6961 6968
imp 1066 6969
all 6970
all 6971
imp 6972 89
imp 6954 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6380 6978
imp 6939 6979
imp 1266 6980
= 289 569
imp 6982 89
all 6983
imp 6984 89
= 59 576
imp 6986 89
all 6987
imp 6988 89
imp 337 6989
imp 302 6990
all 6991
= 5 6154
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 6153 6997
imp 6998 89
= 576 5628
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 5626 7004
imp 7005 89
= 112 5628
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 5626 7011
imp 7012 89
imp 7006 7013
imp 568 7014
all 7015
all 7016
imp 7017 89
imp 6999 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 6516 7023
imp 6992 7024
imp 6985 7025
all 7026
= 747 578
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 575 7032
imp 7033 89
imp 7034 592
imp 568 7035
all 7036
all 7037
imp 7038 89
imp 564 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 337 7044
imp 557 7045
imp 550 7046
all 7047
all 7048
spec 608 5 1421
spec 7049 112 7050
spec 7027 17 7051
spec 6981 1 7052
mp 417 7053 1421
= 8 576
imp 7055 89
all 7056
imp 7057 89
imp 7058 6936
imp 302 7059
spec 7060 1 1421
mp 302 7061 1421
= 128 569
imp 7063 89
all 7064
imp 7065 89
= 25 252
imp 7067 89
all 7068
imp 7069 89
imp 1546 108
imp 7070 7071
spec 125 1 1421
spec 124 112 7073
spec 7072 252 7074
mp 421 7075 1421
mp 7066 7076 1421
mp 6516 7062 7077
intro 7078
intro 7079
gen 7080
mp 428 7054 7081
= 1488 127
imp 7083 89
all 7084
imp 7085 89
imp 4612 108
imp 5775 7087
spec 124 569 7073
spec 7088 112 7089
* 618 576
s 7091
= 7 7092
imp 7093 89
all 7094
imp 7095 89
* 1 7092
+ 7097 5
= 747 7098
imp 7099 89
all 7100
imp 7101 89
imp 7102 89
imp 7096 7103
imp 7104 89
= 8 747
imp 7106 89
all 7107
imp 7108 89
imp 7105 7109
= 8 780
imp 7111 89
all 7112
imp 7113 89
imp 789 7114
all 7115
= 8 1387
imp 7117 89
all 7118
imp 7119 89
imp 6142 7120
all 7121
all 7122
spec 613 569 1421
spec 7123 252 7124
spec 7116 17 7125
spec 7110 1 7126
mp 5564 7127 1421
mp 7058 7090 7128
mp 7086 7129 1421
mp 421 7082 7130
imp 5658 6968
imp 2743 7132
all 7133
all 7134
imp 7135 89
all 7136
imp 7137 89
spec 7136 1 1421
= 5 252
imp 7140 89
= 722 576
imp 7142 89
all 7143
imp 7144 89
= 569 6255
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 6254 7150
imp 7151 89
= 127 6255
imp 7153 89
all 7154
imp 7155 89
imp 7156 89
imp 6254 7157
imp 7158 89
imp 7152 7159
imp 7145 7160
= 252 5628
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 5626 7166
imp 7167 89
imp 7006 7168
imp 1205 7169
all 7170
spec 7171 5 1421
spec 7161 1 7172
mp 740 7173 1421
* 356 1387
s 7175
= 7 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 5
= 1306 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
imp 7189 7152
imp 7145 7190
imp 5682 7006
imp 1205 7192
all 7193
spec 7194 5 1421
spec 7191 1 7195
mp 740 7196 1421
mp 5635 7197 1421
mp 6675 7174 7198
intro 7199
= 25 569
imp 7201 89
all 7202
imp 7203 89
spec 5778 252 5779
spec 5781 252 5782
mp 850 7206 1421
mp 7204 7205 7207
mp 7141 7208 1421
mp 740 7200 7209
mp 6578 1421 7210
intro 7211
* 6 747
s 7213
= 169 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 17
= 127 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
subst 2823 5 252 1421 2831
* 846 780
s 7229
= 7 7230
imp 7231 89
all 7232
imp 7233 89
* 1 7230
+ 7235 5
= 1387 7236
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 7234 7241
imp 7242 89
* 2094 747
s 7244
= 7 7245
imp 7246 89
all 7247
imp 7248 89
* 1 7245
+ 7250 5
= 127 7251
imp 7252 89
all 7253
imp 7254 89
imp 7255 89
imp 7249 7256
imp 7257 89
= 619 7230
imp 7259 89
all 7260
imp 7261 89
+ 7235 127
= 1387 7263
imp 7264 89
all 7265
imp 7266 89
imp 7267 89
imp 7262 7268
imp 7269 89
* 2094 1387
s 7271
= 2025 7272
imp 7273 89
all 7274
imp 7275 89
* 1 7272
+ 7277 252
= 1306 7278
imp 7279 89
all 7280
imp 7281 89
imp 7282 89
imp 7276 7283
imp 7284 89
= 7 7272
imp 7286 89
all 7287
imp 7288 89
+ 7277 5
= 1306 7290
imp 7291 89
all 7292
imp 7293 89
imp 7294 89
imp 7289 7295
imp 7296 89
imp 7297 4295
imp 7285 7298
* 2155 1306
s 7300
= 169 7301
imp 7302 89
all 7303
imp 7304 89
* 1 7301
+ 7306 17
= 1453 7307
imp 7308 89
all 7309
imp 7310 89
imp 7311 89
imp 7305 7312
imp 7313 89
= 7 7301
imp 7315 89
all 7316
imp 7317 89
+ 7306 5
= 1453 7319
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
imp 7318 7324
imp 7325 89
imp 7326 104
imp 7314 7327
all 7328
* 356 1453
s 7330
= 169 7331
imp 7332 89
all 7333
imp 7334 89
* 1 7331
+ 7336 17
= 1566 7337
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
imp 7335 7342
imp 7343 89
= 7 7331
imp 7345 89
all 7346
imp 7347 89
+ 7336 5
= 1566 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7348 7354
imp 7355 89
imp 7356 104
imp 7344 7357
all 7358
all 7359
= 1651 519
imp 7361 89
all 7362
imp 7363 89
imp 7364 89
imp 517 7365
imp 7366 89
= 1651 674
imp 7368 89
all 7369
imp 7370 89
imp 7371 89
imp 673 7372
imp 7373 89
imp 7374 104
imp 7367 7375
all 7376
all 7377
all 7378
spec 687 780 1421
spec 7379 747 7380
spec 7360 252 7381
spec 7329 112 7382
spec 7299 1 7383
mp 7270 7384 1421
mp 7243 7385 1421
subst 7258 112 1 7386 1421
intro 7387
* 6 1387
s 7389
= 169 7390
imp 7391 89
all 7392
imp 7393 89
* 1 7390
+ 7395 17
= 1306 7396
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 7394 7401
imp 7402 89
= 1 569
refl 252
law 7405
subst 7404 252 5 7228 7406
subst 7403 5 252 7407 1421
mp 7243 7388 7408
subst 7227 252 5 7228 7409
mp 6578 1421 7410
intro 7411
mp 7141 7212 7412
intro 7413
dne 7414
intro 7415
intro 7416
gen 7417
gen 7418
mp 6905 7139 7419
intro 7420
intro 7421
mp 6927 1421 1421
intro 7423
intro 7424
mp 6929 1421 7425
intro 7426
dne 7427
mp 6927 7422 7428
intro 7429
mp 6923 1421 1421
intro 7431
intro 7432
mp 6929 1421 7433
intro 7434
dne 7435
mp 6923 7430 7436
intro 7437
mp 6930 7438 1421
mp 7138 1421 7439
intro 7440
gen 7441
mp 6932 7131 7442
intro 7443
dne 7444
mp 6908 1421 7445
intro 7446
gen 7447
mp 6884 6901 7448
intro 7449
dne 7450
mp 6882 1421 7451
intro 7452
gen 7453
mp 6801 6871 7454
intro 7455
dne 7456
intro 7457
= 25 168
imp 7459 89
all 7460
imp 7461 89
imp 186 108
imp 7462 7463
spec 124 193 7073
spec 7464 17 7465
spec 102 1 1421
mp 102 7466 7467
mp 480 7468 1421
mp 337 7458 7469
intro 7470
intro 7471
gen 7472
mp 6825 6870 7473
mp 6804 6812 7474
intro 7475
intro 7476
intro 7477
gen 7478
gen 7479
gen 7480
gen 7481
mp 721 6791 7482
intro 7483
+ 527 5
= 7485 252
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
imp 673 7490
imp 7491 89
+ 527 17
= 7493 252
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 517 7498
imp 7499 89
= 722 6910
imp 7501 89
all 7502
imp 7503 89
* 6910 1
+ 7505 112
= 7506 569
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 7504 7511
imp 7512 89
= 7 6910
imp 7514 89
all 7515
imp 7516 89
+ 7505 5
= 7518 569
imp 7519 89
all 7520
imp 7521 89
imp 7522 89
imp 7517 7523
imp 7524 89
imp 7525 4098
imp 7513 7526
* 6941 1
+ 7528 17
= 7529 576
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 6945 7534
imp 7535 89
= 7 6941
imp 7537 89
all 7538
imp 7539 89
+ 7528 5
= 7541 576
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7540 7546
imp 7547 89
imp 7548 104
imp 7536 7549
all 7550
= 644 747
imp 7552 89
all 7553
imp 7554 89
imp 7555 89
imp 643 7556
imp 7557 89
= 362 747
imp 7559 89
all 7560
imp 7561 89
imp 7562 89
imp 360 7563
imp 7564 89
imp 7565 104
imp 7558 7566
all 7567
all 7568
spec 663 127 1421
spec 7569 237 7570
spec 7551 5 7571
spec 7527 1 7572
+ 6915 5
= 569 7574
imp 7575 89
all 7576
imp 7577 89
imp 7578 89
imp 7517 7579
imp 7580 89
imp 7581 7525
* 571 1
+ 7583 5
= 7584 576
imp 7585 89
all 7586
imp 7587 89
imp 7588 89
imp 575 7589
imp 7590 89
imp 585 7591
all 7592
= 747 244
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 242 7598
imp 7599 89
= 376 747
imp 7601 89
all 7602
imp 7603 89
imp 7604 89
imp 242 7605
imp 7606 89
imp 7600 7607
all 7608
all 7609
spec 668 127 1421
spec 7610 112 7611
spec 7593 17 7612
spec 7582 5 7613
mp 526 7614 1421
mp 7500 7573 7615
spec 7582 1 7613
mp 681 7617 1421
mp 7492 7616 7618
intro 7619
intro 7620
gen 7621
gen 7622
gen 7623
gen 7624
gen 7625
mp 688 7484 7626
intro 7627
mp 242 1421 1421
intro 7629
intro 7630
mp 250 1421 7631
intro 7632
dne 7633
mp 242 1421 7634
mp 248 1421 1421
intro 7636
intro 7637
mp 250 1421 7638
intro 7639
dne 7640
spec 7495 1 1421
* 485 5
+ 7643 17
= 7644 1
= 1 252
refl 127
law 7647
subst 7646 127 244 1421 7648
= 7644 42
= 527 518
spec 66 238 1421
spec 7651 1 7652
refl 376
law 7654
subst 7650 375 243 7653 7655
subst 7645 244 127 7649 7656
mp 377 7642 7657
intro 7658
mp 7497 1421 7659
intro 7660
gen 7661
mp 247 7641 7662
intro 7663
dne 7664
mp 380 7635 7665
intro 7666
intro 7667
gen 7668
gen 7669
gen 7670
gen 7671
mp 669 7628 7672
intro 7673
imp 630 89
all 7675
+ 625 17
= 626 7677
+ 1 127
= 7679 3739
= 127 112
imp 7680 7681
= 3718 13
= 252 5
imp 7683 7684
all 7685
spec 46 112 1421
spec 7686 17 7687
spec 7682 625 7688
+ 4419 127
= 7690 1
= 569 1
* 620 1
+ 7693 112
+ 4419 112
= 7694 7695
imp 337 4098
imp 121 7697
spec 214 5 1421
spec 7698 1 7699
= 722 620
imp 7701 89
all 7702
imp 7703 89
= 619 846
imp 7705 89
all 7706
imp 7707 89
+ 1086 112
= 7709 569
+ 7693 127
= 7711 569
imp 7712 204
imp 7710 7713
imp 7708 7714
= 2025 2094
imp 7716 89
all 7717
imp 7718 89
+ 1209 127
= 7720 576
* 846 1
+ 7722 252
= 7723 576
imp 7724 204
imp 7721 7725
imp 7719 7726
all 7727
= 2093 2155
imp 7729 89
all 7730
imp 7731 89
+ 2095 252
= 7733 747
* 2094 1
+ 7735 17
= 7736 747
imp 7737 204
imp 7734 7738
imp 7732 7739
all 7740
all 7741
= 619 2217
imp 7743 89
all 7744
imp 7745 89
+ 2156 112
= 7747 780
* 2155 1
+ 7749 17
= 7750 780
imp 7751 204
imp 7748 7752
imp 7746 7753
all 7754
all 7755
all 7756
= 626 1387
= 629 1387
imp 7759 204
imp 7758 7760
imp 624 7761
all 7762
all 7763
all 7764
all 7765
spec 638 252 1421
spec 7766 127 7767
spec 7757 17 7768
spec 7742 112 7769
spec 7728 1 7770
spec 7715 5 7771
mp 7704 7772 1421
mp 630 7773 1421
mp 627 7774 1421
mp 108 7700 7775
= 2025 846
imp 7777 89
all 7778
imp 7779 89
= 7690 569
= 7694 569
imp 7782 337
imp 7781 7783
imp 7780 7784
= 2093 2094
imp 7786 89
all 7787
imp 7788 89
+ 1209 252
= 7790 576
+ 7722 127
= 7792 576
imp 7793 204
imp 7791 7794
imp 7789 7795
all 7796
= 5841 2155
imp 7798 89
all 7799
imp 7800 89
+ 2095 569
= 7802 747
imp 7803 7738
imp 7801 7804
all 7805
all 7806
spec 7757 112 7768
spec 7807 17 7808
spec 7797 5 7809
spec 7785 1 7810
mp 624 7811 1421
mp 627 7812 1421
mp 630 7813 1421
mp 204 7776 7814
subst 2823 5 1 7815 2831
subst 2691 1 5 7816 2693
refl 7677
law 7818
subst 7696 5 1 7817 7819
= 1 7709
refl 629
law 7822
subst 7821 629 252 1421 7823
subst 7692 629 7677 7820 7824
subst 7691 252 7677 7825 1421
mp 7678 7689 7826
mp 4294 1421 7827
intro 7828
gen 7829
mp 7676 1421 7830
intro 7831
dne 7832
mp 37 1421 7833
intro 7834
gen 7835
mp 647 1421 7836
intro 7837
dne 7838
intro 7839
mp 655 1421 1421
intro 7841
intro 7842
mp 657 1421 7843
intro 7844
dne 7845
mp 655 7840 7846
intro 7847
mp 360 1421 1421
intro 7849
intro 7850
mp 657 1421 7851
intro 7852
dne 7853
mp 360 7848 7854
intro 7855
mp 658 7856 1421
intro 7857
mp 648 1421 1421
intro 7859
intro 7860
mp 650 1421 7861
intro 7862
dne 7863
mp 648 7858 7864
intro 7865
mp 643 1421 1421
intro 7867
intro 7868
mp 650 1421 7869
intro 7870
dne 7871
mp 643 7866 7872
intro 7873
mp 651 7874 1421
intro 7875
intro 7876
gen 7877
gen 7878
gen 7879
gen 7880
mp 664 7674 7881
intro 7882
s 7690
+ 7884 1
= 7885 7690
imp 7886 89
all 7887
imp 7888 89
spec 181 626 1421
+ 7709 1
= 7891 7690
imp 7892 89
all 7893
imp 7894 89
= 7885 7709
imp 7896 89
all 7897
imp 7898 89
+ 4771 252
s 7900
+ 7901 1
* 846 17
+ 7903 127
= 7902 7904
imp 7905 89
all 7906
imp 7907 89
+ 7904 1
= 7909 5
imp 7910 89
all 7911
imp 7912 89
= 7902 5
imp 7914 89
all 7915
imp 7916 89
imp 7913 7917
imp 7908 7918
* 2094 127
+ 7920 569
s 7921
+ 7922 1
= 7923 17
imp 7924 89
all 7925
imp 7926 89
= 7923 5
imp 7928 89
all 7929
imp 7930 89
imp 108 7931
imp 7927 7932
all 7933
s 626
spec 125 7935 1421
spec 7934 629 7936
spec 7919 626 7937
+ 4419 620
+ 7939 1
= 7940 7709
imp 7941 89
all 7942
imp 7943 89
= 7885 7939
imp 7945 89
all 7946
imp 7947 89
+ 4771 846
= 7902 7949
imp 7950 89
all 7951
imp 7952 89
+ 7949 1
= 7954 5
imp 7955 89
all 7956
imp 7957 89
imp 7958 7917
imp 7953 7959
+ 625 618
spec 7934 7961 7936
spec 7960 629 7962
+ 4419 618
+ 7964 1
= 7965 7939
imp 7966 89
all 7967
imp 7968 89
= 7885 7964
imp 7970 89
all 7971
imp 7972 89
+ 4771 620
= 7902 7974
imp 7975 89
all 7976
imp 7977 89
+ 7974 1
= 7979 5
imp 7980 89
all 7981
imp 7982 89
imp 7983 7917
imp 7978 7984
+ 625 356
spec 7934 7986 7936
spec 7985 7961 7987
= 7935 7986
= 7884 1
imp 7990 7917
spec 110 7935 1421
spec 7991 7986 7992
= 1 7964
addS 625 112
law 7995
refl 7986
law 7997
subst 7994 7986 7935 7996 7998
mp 7989 7993 7999
mp 7973 7988 8000
+ 4419 1
= 8002 4419
imp 8003 89
all 8004
imp 8005 89
+ 4771 1
= 8007 4771
imp 8008 89
all 8009
imp 8010 89
+ 4771 5
= 7979 8012
imp 8013 89
all 8014
imp 8015 89
imp 2033 8016
imp 8011 8017
+ 7920 1
= 8019 7920
imp 8020 89
all 8021
imp 8022 89
+ 7920 17
+ 8024 1
+ 7920 5
= 8025 8026
imp 8027 89
all 8028
imp 8029 89
imp 108 8030
imp 8023 8031
all 8032
+ 5955 1
= 8034 112
imp 8035 89
all 8036
imp 8037 89
+ 5955 17
+ 8039 1
= 8040 135
imp 8041 89
all 8042
imp 8043 89
imp 108 8044
imp 8038 8045
all 8046
all 8047
spec 144 625 1421
spec 8048 625 8049
spec 8033 356 8050
spec 8018 618 8051
spec 92 625 1421
mp 8006 8052 8053
mp 624 8054 1421
mp 7969 8001 8055
mp 7948 7963 8056
+ 1086 1
= 8058 7709
imp 8059 89
all 8060
imp 8061 89
= 7940 1086
imp 8063 89
all 8064
imp 8065 89
= 7954 7903
imp 8067 89
all 8068
imp 8069 89
+ 7903 1
= 8071 5
imp 8072 89
all 8073
imp 8074 89
imp 8075 7958
imp 8070 8076
+ 7920 2094
+ 8078 1
= 8079 17
imp 8080 89
all 8081
imp 8082 89
= 8079 5
imp 8084 89
all 8085
imp 8086 89
imp 108 8087
imp 8083 8088
all 8089
spec 125 7961 1421
spec 8090 628 8091
spec 8077 629 8092
* 620 168
+ 8094 1
= 8095 1086
imp 8096 89
all 8097
imp 8098 89
= 7940 8094
imp 8100 89
all 8101
imp 8102 89
* 846 356
= 7954 8104
imp 8105 89
all 8106
imp 8107 89
+ 8104 1
= 8109 5
imp 8110 89
all 8111
imp 8112 89
imp 8113 7958
imp 8108 8114
* 618 6
spec 8090 8116 8091
spec 8115 628 8117
= 7961 8116
= 7939 1
imp 8120 7958
spec 110 7961 1421
spec 8121 8116 8122
= 1 8094
mulS 618 5
law 8125
refl 8116
law 8127
subst 8124 8116 7961 8126 8128
mp 8119 8123 8129
mp 8103 8118 8130
= 8109 1209
imp 8132 89
all 8133
imp 8134 89
imp 1823 8135
imp 4770 8136
= 5841 2094
imp 8138 89
all 8139
imp 8140 89
* 2094 17
+ 8142 1
= 8143 2095
imp 8144 89
all 8145
imp 8146 89
imp 108 8147
imp 8141 8148
all 8149
= 5854 112
imp 8151 89
all 8152
imp 8153 89
* 2155 17
+ 8155 1
= 8156 148
imp 8157 89
all 8158
imp 8159 89
imp 108 8160
imp 8154 8161
all 8162
all 8163
spec 157 618 1421
spec 8164 618 8165
spec 8150 6 8166
spec 8137 1 8167
mp 4766 8168 4804
mp 186 8169 1421
mp 8099 8131 8170
mp 8066 8093 8171
= 629 629
spec 8060 17 1421
mp 8173 8174 7823
intro 8175
mp 8062 8172 8176
mp 7944 8057 8177
mp 7899 7938 8178
= 629 626
= 7709 1
imp 8181 7913
spec 110 629 1421
spec 8182 626 8183
= 1 7690
refl 626
law 8186
subst 8185 626 252 1421 8187
subst 8181 252 626 8188 1421
mp 8180 8184 8189
mp 7895 8179 8190
mp 7889 7890 8191
intro 8192
mp 186 8193 5105
intro 8194
dne 8195
intro 8196
intro 8197
intro 8198
gen 8199
gen 8200
gen 8201
gen 8202
gen 8203
gen 8204
mp 639 7883 8205
intro 8206
imp 2691 89
spec 210 1 1421
spec 209 5 8209
imp 345 337
spec 206 5 1421
spec 8211 1 8212
mp 200 8213 1421
mp 204 8210 8214
imp 4098 121
spec 110 5 1421
spec 8216 1 8217
subst 2691 1 5 1421 2693
mp 104 8218 8219
mp 108 1421 8220
intro 8221
mp 8208 8215 8222
intro 8223
gen 8224
gen 8225
mp 617 8207 8226
intro 8227
+ 5 243
= 8229 127
spec 7068 243 1421
* 5 485
+ 17 8232
= 8233 1
= 25 42
spec 15 5 1421
spec 8235 243 8236
subst 8234 244 127 7649 8237
mp 8230 8231 8238
intro 8239
mp 7070 1421 8240
intro 8241
gen 8242
mp 247 7641 8243
intro 8244
dne 8245
intro 8246
gen 8247
gen 8248
gen 8249
gen 8250
mp 614 8228 8251
intro 8252
* 6 252
s 8254
* 8255 1
* 6910 17
s 8257
= 8256 8258
imp 8259 89
all 8260
imp 8261 89
imp 950 8262
all 8263
imp 8264 89
all 8265
imp 204 425
imp 302 8267
all 8268
* 6 569
s 8270
* 8271 1
* 5551 17
s 8273
= 8272 8274
imp 8275 89
all 8276
imp 8277 89
imp 480 8278
all 8279
imp 8280 89
all 8281
imp 8282 89
imp 8269 8283
imp 417 8284
spec 499 17 1421
spec 8285 5 8286
mp 550 8287 1421
mp 557 8288 1421
+ 6915 112
= 5 8290
imp 8291 89
all 8292
imp 8293 89
imp 8294 89
imp 7504 8295
imp 8296 89
imp 756 6578
imp 740 8298
all 8299
all 8300
imp 8301 89
imp 8297 8302
imp 8303 89
imp 8304 89
all 8305
imp 8306 89
s 7643
* 484 252
+ 8309 17
* 8308 8310
+ 252 8311
= 8312 519
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 517 8317
imp 8318 89
* 6941 112
s 8320
* 6940 576
+ 8322 127
* 8321 8323
+ 576 8324
= 8325 578
imp 8326 89
all 8327
imp 8328 89
imp 8329 89
imp 575 8330
imp 8331 89
imp 585 8332
imp 568 8333
all 8334
all 8335
imp 8336 89
imp 8319 8337
imp 8338 89
s 375
* 237 127
+ 8341 5
* 8340 8342
+ 127 8343
spec 8305 8344 1421
= 25 484
imp 8346 89
all 8347
imp 8348 89
imp 121 2014
spec 175 5 1421
spec 8350 237 8351
= 128 484
imp 8353 89
all 8354
imp 8355 89
= 25 127
imp 8357 89
all 8358
imp 8359 89
= 113 252
imp 8361 89
all 8362
imp 8363 89
imp 1546 121
imp 8364 8365
imp 108 692
imp 1636 8367
all 8368
spec 125 5 1421
spec 8369 112 8370
spec 8366 237 8371
mp 8360 8372 1421
+ 5449 1
= 8374 484
imp 8375 89
all 8376
imp 8377 89
= 128 5449
imp 8379 89
all 8380
imp 8381 89
* 51 252
= 1285 8383
imp 8384 89
all 8385
imp 8386 89
+ 8383 1
= 8388 5
imp 8389 89
all 8390
imp 8391 89
imp 8392 1546
imp 8387 8393
= 1341 17
imp 8395 89
all 8396
imp 8397 89
imp 108 1632
imp 8398 8399
all 8400
spec 125 112 1421
spec 8401 4899 8402
spec 8394 237 8403
= 112 4899
imp 4295 1546
spec 110 112 1421
spec 8406 4899 8407
= 1 5449
spec 56 112 1421
refl 4899
law 8411
subst 8409 4899 112 8410 8412
mp 8405 8408 8413
mp 8382 8404 8414
= 128 127
imp 8416 89
all 8417
imp 8418 89
= 289 356
imp 8420 89
all 8421
imp 8422 89
= 289 618
imp 8424 89
all 8425
imp 8426 89
= 8388 625
imp 8428 89
all 8429
imp 8430 89
imp 1546 8431
imp 8427 8432
= 289 620
imp 8434 89
all 8435
imp 8436 89
+ 4505 1
= 8438 1086
imp 8439 89
all 8440
imp 8441 89
imp 108 8442
imp 8437 8443
all 8444
= 8438 148
imp 8446 89
all 8447
imp 8448 89
imp 108 8449
imp 550 8450
all 8451
all 8452
spec 157 51 1421
spec 8453 168 8454
spec 8445 112 8455
spec 8433 112 8456
spec 293 17 1421
mp 8423 8457 8458
spec 92 112 1421
mp 8419 8459 8460
mp 8378 8415 8461
mp 8356 8373 8462
mp 8349 8352 8463
mp 517 1421 8464
* 1 8342
+ 8466 127
* 8467 238
+ 8468 5
= 8344 8469
spec 8314 8467 1421
s 527
* 8472 8310
+ 252 8473
* 1 8310
+ 8475 252
* 8476 485
+ 8477 17
= 8474 8478
s 7505
* 6909 569
+ 8481 5
* 8480 8482
+ 569 8483
* 1 8482
+ 8485 569
* 8486 6910
+ 8487 5
= 8484 8488
all 8489
s 7528
* 6940 17
+ 8492 5
* 8491 8493
+ 17 8494
* 1 8493
+ 8496 17
* 8497 6941
+ 8498 5
= 8495 8499
all 8500
all 8501
spec 512 237 1421
spec 8502 127 8503
spec 8490 5 8504
spec 8479 1 8505
mp 8470 8471 8506
intro 8507
mp 8316 8465 8508
intro 8509
mp 8319 1421 8510
= 7583 8324
imp 8512 89
all 8513
imp 8514 89
* 6117 1
= 8516 5
imp 8517 89
all 8518
imp 8519 89
+ 747 5
= 8521 6154
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 6153 8526
imp 8527 89
imp 8520 8528
imp 6161 8529
+ 8481 112
* 8258 8531
= 169 6163
imp 8533 89
all 8534
imp 8535 89
+ 6168 17
= 780 8537
imp 8538 89
all 8539
imp 8540 89
imp 8541 89
imp 8536 8542
imp 8543 89
* 6163 1
= 8545 5
imp 8546 89
all 8547
imp 8548 89
+ 780 5
= 8550 8537
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
imp 8536 8555
imp 8556 89
imp 8549 8557
imp 8544 8558
all 8559
= 169 6683
imp 8561 89
all 8562
imp 8563 89
+ 6688 17
= 1387 8565
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
imp 8564 8570
imp 8571 89
* 6683 1
= 8573 5
imp 8574 89
all 8575
imp 8576 89
+ 1387 5
= 8578 8565
imp 8579 89
all 8580
imp 8581 89
imp 8582 89
imp 8564 8583
imp 8584 89
imp 8577 8585
imp 8572 8586
all 8587
all 8588
= 1306 519
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
imp 517 8594
imp 8595 89
+ 1306 5
= 8597 519
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 517 8602
imp 8603 89
imp 531 8604
imp 8596 8605
all 8606
all 8607
all 8608
spec 545 569 1421
spec 8609 252 8610
spec 8589 5 8611
spec 8560 1 8612
spec 8530 8532 8613
mp 585 8614 1421
= 7583 8321
imp 8616 89
all 8617
imp 8618 89
* 846 576
s 8620
* 8621 127
s 8622
= 8516 8623
imp 8624 89
all 8625
imp 8626 89
* 8623 5
= 8516 8628
imp 8629 89
all 8630
imp 8631 89
imp 8627 8632
= 8545 17
imp 8634 89
all 8635
imp 8636 89
= 8545 69
imp 8638 89
all 8639
imp 8640 89
imp 8637 8641
all 8642
spec 322 8255 1421
spec 8643 8258 8644
spec 8633 8531 8645
* 6 576
s 8647
* 8648 1
= 8649 8623
imp 8650 89
all 8651
imp 8652 89
imp 1340 8653
spec 8654 5 1421
mp 568 8655 1421
mp 8619 8646 8656
mp 8515 8615 8657
intro 8658
intro 8659
gen 8660
gen 8661
mp 8336 8511 8662
intro 8663
mp 8339 8345 8664
intro 8665
mp 8307 1421 8666
intro 8667
gen 8668
mp 8266 8289 8669
intro 8670
dne 8671
intro 8672
intro 8673
intro 8674
gen 8675
gen 8676
gen 8677
gen 8678
mp 609 8253 8679
intro 8680
mp 517 1421 1421
intro 8682
intro 8683
mp 525 1421 8684
intro 8685
dne 8686
mp 517 1421 8687
mp 523 1421 1421
intro 8689
intro 8690
mp 525 1421 8691
intro 8692
dne 8693
+ 569 17
= 8695 8290
imp 8696 89
all 8697
imp 8698 89
= 7505 17
imp 8700 89
all 8701
+ 576 112
+ 6946 127
= 8703 8704
imp 8705 89
all 8706
imp 8707 89
* 8 6910
+ 8709 112
= 8695 8710
spec 8706 8 1421
* 18 6941
+ 8713 127
= 3739 8714
* 5 6910
+ 8716 112
= 1 576
refl 569
law 8719
subst 8718 569 8717 1421 8720
* 17 6941
+ 8722 127
+ 8723 1
= 8724 8714
* 6941 5
= 1 8726
refl 7505
law 8728
subst 8727 7505 17 1421 8729
subst 2437 17 7505 8730 2449
+ 8723 8726
= 8732 1
* 127 252
* 1 8734
* 5 8734
+ 253 112
+ 8736 8737
+ 5 8738
+ 2809 8739
+ 8735 8740
+ 1 8741
= 1 8714
= 8714 1
+ 8736 253
+ 5 8745
+ 2809 8746
+ 8735 8747
+ 1 8748
+ 8749 112
* 252 569
* 5 8751
* 17 8751
+ 8753 4296
+ 17 8754
+ 992 8755
+ 8752 8756
+ 5 8757
+ 8758 127
= 8759 1
+ 8748 112
+ 1 8761
+ 8757 127
+ 5 8763
= 8764 8
= 8763 1
+ 8747 112
+ 8735 8767
+ 8756 127
+ 8752 8769
+ 8752 1
= 8770 8771
= 8769 1
+ 8746 112
+ 2809 8774
+ 8755 127
+ 992 8776
+ 992 1
= 8777 8778
= 8776 1
+ 8745 112
+ 5 8781
+ 8754 127
+ 17 8783
= 8784 25
+ 8754 1
+ 4296 1
+ 8753 8787
= 8786 8788
* 569 576
* 112 8790
+ 8791 5
+ 8792 1
+ 8791 8
= 8793 8794
all 8795
spec 23 8736 1421
spec 8796 253 8797
spec 8789 112 8798
refl 8782
law 8800
subst 8785 8781 8738 8799 8801
+ 8755 1
+ 17 8786
= 8803 8804
+ 112 8
= 159 8806
all 8807
spec 23 5 1421
spec 8808 8745 8809
spec 8805 112 8810
subst 8780 8782 8739 8802 8811
refl 8775
law 8813
subst 8779 8774 8739 8812 8814
+ 8756 1
+ 992 8803
= 8816 8817
* 17 576
+ 8819 5
+ 8820 1
+ 8819 8
= 8821 8822
all 8823
spec 23 2809 1421
spec 8824 8746 8825
spec 8818 112 8826
subst 8773 8775 8740 8815 8827
refl 8768
law 8829
subst 8772 8767 8740 8828 8830
+ 8757 1
+ 8752 8816
= 8832 8833
* 17 8790
+ 8835 5
+ 8836 1
+ 8835 8
= 8837 8838
all 8839
spec 23 8735 1421
spec 8840 8747 8841
spec 8834 112 8842
subst 8766 8768 8741 8831 8843
refl 8762
law 8845
subst 8765 8761 8741 8844 8846
+ 8758 1
+ 5 8832
= 8848 8849
spec 23 1 1421
spec 22 8748 8851
spec 8850 112 8852
subst 8760 8762 8742 8847 8853
= 8714 7679
= 8713 1
+ 8734 252
+ 51 8857
* 13 8858
+ 5 17
+ 8751 569
+ 51 8861
* 8860 8862
= 8863 1
+ 8735 2809
+ 1 8865
+ 8866 8746
+ 8752 992
+ 5 8868
+ 8869 8755
= 8870 1
+ 8865 8746
+ 1 8872
+ 8868 8755
+ 5 8874
= 8875 8
+ 8868 1
+ 8752 8778
= 8877 8878
spec 8840 2809 8841
spec 8879 8746 8880
refl 8873
law 8882
subst 8876 8872 8748 8881 8883
+ 8869 1
+ 5 8877
= 8885 8886
spec 22 8865 8851
spec 8887 8746 8888
subst 8871 8873 8749 8884 8889
* 1 8858
* 5 8858
+ 8891 8892
* 5 8862
* 17 8862
+ 8894 8895
= 8896 1
+ 8866 8892
+ 8869 8895
= 8899 8885
= 8895 1
* 5 51
* 5 8857
+ 8902 8903
* 17 51
* 17 8861
+ 8905 8906
= 8907 1
+ 5 8903
+ 17 8906
= 8910 25
+ 8751 1
* 17 8912
+ 8753 70
= 8913 8914
* 112 8
+ 148 311
= 8916 8917
all 8918
spec 74 5 1421
spec 8919 8734 8920
spec 8915 252 8921
refl 8909
law 8923
subst 8911 8903 8745 8922 8924
+ 1 8906
= 8907 8926
refl 8904
law 8928
subst 8927 8902 5 3440 8929
subst 8908 8909 8746 8925 8930
* 17 289
+ 8905 70
= 8932 8933
spec 8919 51 8920
spec 8934 8857 8935
subst 8901 8904 8746 8931 8936
refl 8898
law 8938
subst 8900 8892 8746 8937 8939
+ 1 8895
= 8896 8941
= 8894 1
* 1 8857
+ 52 8944
* 5 8861
+ 8902 8946
= 8947 1
+ 1 8944
+ 5 8946
= 8950 8
* 5 8912
+ 8752 59
= 8952 8953
spec 74 1 1421
spec 73 8734 8955
spec 8954 252 8956
refl 8949
law 8958
subst 8951 8944 8865 8957 8959
+ 1 8946
= 8947 8961
spec 53 1 1421
refl 8945
law 8964
subst 8962 52 1 8963 8965
subst 8948 8949 8866 8960 8966
* 5 289
+ 8902 59
= 8968 8969
spec 73 51 8955
spec 8970 8857 8971
subst 8943 8945 8866 8967 8972
refl 8893
law 8974
subst 8942 8891 8866 8973 8975
subst 8897 8898 8867 8940 8976
* 8860 1
+ 59 70
= 8978 8979
spec 80 1 1421
spec 79 5 8981
spec 8980 8858 8982
subst 8864 8893 8867 8977 8983
subst 8864 8867 8749 8890 8984
* 13 6910
* 8860 6941
= 8987 8978
= 6941 1
+ 8857 51
+ 8861 51
= 8991 1
+ 51 252
+ 8734 8993
+ 8751 289
+ 51 8912
= 8995 8996
+ 8790 8
+ 8790 1
+ 5 8999
= 8998 9000
all 9001
spec 34 8734 1421
spec 9002 51 9003
spec 8997 252 9004
+ 8734 3782
+ 569 51
+ 8751 9007
= 9008 8912
+ 1 569
= 1341 9010
spec 15 252 1421
spec 9011 51 9012
refl 9006
law 9014
subst 9009 3782 8993 9013 9015
+ 8861 1
+ 8751 1341
= 9017 9018
+ 8790 5
+ 9020 1
= 9021 8998
all 9022
spec 23 8734 1421
spec 9023 252 9024
spec 9019 51 9025
subst 8992 9006 8994 9016 9026
subst 8992 8994 8858 9005 9027
s 8857
= 1 8991
+ 8857 0
s 9031
+ 8861 0
s 9033
= 9034 193
add0 8857
law 9036
refl 9032
law 9038
subst 9035 9031 8857 9037 9039
addS 8857 0
law 9041
subst 8992 9032 9029 9040 9042
refl 8990
law 9044
subst 9030 8990 9029 9043 9045
= 6941 193
= 6940 1
* 3768 252
* 8993 569
= 9050 1
+ 252 8734
spec 9011 8734 9012
+ 8383 8734
* 51 569
+ 9055 8751
+ 1 8751
= 9056 9057
spec 56 252 1421
refl 9054
law 9060
subst 9058 8383 252 9059 9061
* 8993 1
+ 55 2874
= 9063 9064
+ 51 5
* 9066 1
+ 55 59
= 9067 9068
all 9069
spec 80 51 1421
spec 9070 127 9071
spec 9065 252 9072
subst 9051 9054 9052 9062 9073
subst 9051 9052 8857 9053 9074
= 6940 3510
= 620 1
= 1 3782
= 3782 1
+ 127 0
s 9080
= 3351 193
add0 127
law 9083
refl 9081
law 9085
subst 9082 9080 127 9084 9086
addS 127 0
law 9088
subst 9079 9081 618 9087 9089
refl 3780
law 9091
subst 9078 3780 618 9090 9092
subst 9077 3780 3768 3785 9093
refl 6909
law 9095
subst 9076 618 3768 9094 9096
subst 9048 9049 8857 9075 9097
refl 6910
law 9099
subst 9047 6909 8857 9098 9100
subst 8989 9029 8990 9046 9101
subst 8989 8990 8858 9028 9102
refl 8986
law 9104
subst 8988 6910 8858 9103 9105
= 8713 6946
spec 8235 1 8236
refl 8709
law 9109
subst 9107 8 13 9108 9110
subst 8856 8986 8859 9106 9111
subst 8856 8859 8749 8985 9112
refl 8710
law 9114
subst 8855 8709 8749 9113 9115
subst 8744 8750 8742 8854 9116
subst 8743 8710 8742 9117 9115
+ 8739 8866
+ 4296 127
+ 8753 9120
+ 17 9121
+ 9122 8869
= 9123 1
+ 2809 8738
+ 8735 9125
+ 1 9126
+ 5 9127
+ 992 9121
+ 8752 9129
+ 5 9130
+ 17 9131
= 9132 1
+ 5 9126
+ 1 9134
+ 17 9130
+ 5 9136
= 9137 8
= 9136 1
+ 5 9125
+ 8735 9140
+ 17 9129
+ 8752 9142
= 9143 8771
+ 17 8778
+ 992 25
= 9145 9146
+ 5 113
= 8806 9148
all 9149
spec 34 5 1421
spec 9150 2809 9151
spec 9147 8738 9152
refl 9141
law 9154
subst 9144 9140 8740 9153 9155
+ 17 8771
+ 8752 25
= 9157 9158
spec 9150 8735 9151
spec 9159 9125 9160
subst 9139 9141 8741 9156 9161
refl 9135
law 9163
subst 9138 9134 8741 9162 9164
spec 9150 1 9151
spec 32 9126 9166
subst 9133 9135 8742 9165 9167
+ 8738 8866
+ 5 9169
+ 9121 8869
+ 17 9171
= 9172 25
= 9171 1
+ 2809 8737
+ 8735 9175
+ 1 9176
+ 8736 9177
+ 992 9120
+ 8752 9179
+ 5 9180
+ 8753 9181
= 9182 1
+ 8736 9176
+ 1 9184
+ 8753 9180
+ 5 9186
= 9187 8
= 9186 1
+ 8736 9175
+ 8735 9190
+ 8753 9179
+ 8752 9192
= 9193 8771
+ 8753 8778
+ 8753 1
+ 992 9196
= 9195 9197
+ 8791 1
+ 5 9199
= 8794 9200
all 9201
spec 34 8736 1421
spec 9202 2809 9203
spec 9198 8737 9204
refl 9191
law 9206
subst 9194 9190 9125 9205 9207
+ 8753 8771
+ 8752 9196
= 9209 9210
spec 9202 8735 9203
spec 9211 9175 9212
subst 9189 9191 9126 9208 9213
refl 9185
law 9215
subst 9188 9184 9126 9214 9216
+ 8753 8
+ 5 9196
= 9218 9219
spec 9202 1 9203
spec 9220 9176 9221
subst 9183 9185 9127 9217 9222
+ 8737 8866
+ 8736 9224
+ 9120 8869
+ 8753 9226
= 9227 9196
= 9226 1
+ 2809 112
+ 8735 9230
+ 1 9231
+ 253 9232
+ 992 127
+ 8752 9234
+ 5 9235
+ 4296 9236
= 9237 1
+ 253 9231
+ 1 9239
+ 4296 9235
+ 5 9241
= 9242 8
= 9241 1
+ 253 9230
+ 8735 9245
+ 4296 9234
+ 8752 9247
= 9248 8771
+ 4296 8778
+ 992 8787
= 9250 9251
+ 5161 8
+ 5161 1
+ 5 9254
= 9253 9255
all 9256
spec 34 253 1421
spec 9257 2809 9258
spec 9252 112 9259
refl 9246
law 9261
subst 9249 9245 9175 9260 9262
+ 4296 8771
+ 8752 8787
= 9264 9265
spec 9257 8735 9258
spec 9266 9230 9267
subst 9244 9246 9176 9263 9268
refl 9240
law 9270
subst 9243 9239 9176 9269 9271
+ 4296 8
+ 5 8787
= 9273 9274
spec 9257 1 9258
spec 9275 9231 9276
subst 9238 9240 9177 9272 9277
+ 112 8866
+ 253 9279
+ 127 8869
+ 4296 9281
= 9282 8787
= 9281 1
+ 112 8865
+ 1 9285
+ 127 8868
+ 5 9287
= 9288 8
= 9287 1
+ 112 2809
+ 8735 9291
+ 127 992
+ 8752 9293
= 9294 8771
= 128 7679
spec 15 112 1421
spec 9296 2809 9297
refl 9292
law 9299
subst 9295 9291 9230 9298 9300
+ 127 8771
+ 8752 128
= 9302 9303
+ 252 8
+ 5 1285
= 9305 9306
all 9307
spec 34 112 1421
spec 9308 8735 9309
spec 9304 2809 9310
subst 9290 9292 9231 9301 9311
refl 9286
law 9313
subst 9289 9285 9231 9312 9314
spec 9308 1 9309
spec 3775 8865 9316
subst 9284 9286 9232 9315 9317
refl 9280
law 9319
subst 9283 9279 9232 9318 9320
+ 9120 1
+ 4296 128
= 9322 9323
+ 5161 5
+ 9325 1
= 9326 9253
all 9327
spec 23 253 1421
spec 9328 112 9329
spec 9324 8866 9330
subst 9229 9280 9233 9321 9331
subst 9229 9233 9177 9278 9332
refl 9225
law 9334
subst 9228 9224 9177 9333 9335
+ 9121 1
+ 8753 9322
= 9337 9338
spec 8796 8737 8797
spec 9339 8866 9340
subst 9174 9225 9178 9336 9341
subst 9174 9178 9127 9223 9342
refl 9170
law 9344
subst 9173 9169 9127 9343 9345
+ 9122 1
+ 17 9337
= 9347 9348
spec 8808 8738 8809
spec 9349 8866 9350
subst 9124 9170 9128 9346 9351
subst 9124 9128 8742 9168 9352
+ 8739 7505
+ 9122 8726
= 9355 9347
= 8726 1
* 8858 1
* 8862 5
= 9359 1
* 8857 1
+ 55 9361
* 8861 5
+ 218 9363
= 9364 1
+ 1 9361
+ 5 9363
= 9367 8
= 9363 1
* 8734 1
+ 9370 2874
* 8751 5
* 569 5
+ 9372 9373
= 9374 1
+ 8735 2874
+ 8752 9373
= 9377 8771
* 569 1
= 9379 3510
spec 66 252 1421
spec 9380 1 9381
refl 9376
law 9383
subst 9378 2874 2809 9382 9384
+ 1 9373
= 9374 9386
= 9372 1
* 127 2809
* 252 992
= 9390 1
* 2786 252
* 253 1
* 5 2874
= 9393 9394
spec 85 127 3641
spec 9395 252 9396
* 2869 252
* 3655 569
= 9399 3510
= 2874 2809
spec 66 127 1421
spec 9401 1 9402
refl 9398
law 9404
subst 9400 2869 2786 9403 9405
= 1 9399
* 9373 1
* 569 59
= 9408 9409
all 9410
spec 86 127 1421
spec 9411 1 9412
spec 3658 252 9413
subst 9407 9398 9389 9414 9405
subst 9391 9398 9392 9406 9415
subst 9391 9392 8735 9397 9416
* 127 2874
* 252 9373
= 9419 2874
refl 9418
law 9421
subst 9420 2874 2809 9382 9422
* 8751 1
* 252 9379
= 9424 9425
spec 9411 252 9412
spec 9426 1 9427
subst 9388 9418 9389 9423 9428
subst 9388 9389 8735 9417 9429
refl 9371
law 9431
subst 9387 9370 8735 9430 9432
subst 9375 9376 8865 9385 9433
* 8861 1
+ 9424 9379
= 9435 9436
* 9020 1
* 8790 1
+ 9439 59
= 9438 9440
all 9441
spec 80 8734 1421
spec 9442 252 9443
spec 9437 1 9444
subst 9369 9371 8865 9434 9445
refl 9366
law 9447
subst 9368 9361 8865 9446 9448
+ 1 9363
= 9364 9450
spec 56 1 1421
refl 9362
law 9453
subst 9451 55 1 9452 9454
subst 9365 9366 8866 9449 9455
* 8862 1
+ 55 9435
= 9457 9458
spec 9070 8857 9071
spec 9459 1 9460
subst 9360 9362 8866 9456 9461
= 8726 64
subst 9463 6910 8858 9103 8729
subst 9357 9358 8866 9462 9464
refl 9354
law 9466
subst 9356 7505 8866 9465 9467
+ 1 8726
= 8732 9469
= 8723 1
= 8723 7679
= 8722 1
= 8722 70
refl 8716
law 9475
subst 9474 6910 8858 9103 9476
subst 9473 8892 8746 8937 9477
refl 8717
law 9479
subst 9472 8716 8746 9478 9480
subst 9471 8774 8739 8812 9481
+ 8717 7505
refl 9483
law 9484
subst 9470 8717 8739 9482 9485
subst 8733 9354 9119 9468 9486
subst 8733 9119 8742 9353 9487
subst 8733 8742 8710 9118 9488
subst 8725 7505 17 8731 9489
subst 8715 8717 569 8721 9490
mp 8711 8712 9491
intro 9492
mp 8708 1421 9493
intro 9494
gen 9495
mp 8702 1421 9496
intro 9497
dne 9498
mp 8699 1421 9499
intro 9500
gen 9501
mp 522 8694 9502
intro 9503
dne 9504
mp 536 8688 9505
intro 9506
intro 9507
intro 9508
gen 9509
gen 9510
gen 9511
gen 9512
gen 9513
mp 546 8681 9514
intro 9515
+ 3347 17
* 723 9517
+ 112 9518
= 9519 1
* 5 112
* 1 9521
* 17 112
* 1 9523
* 112 112
* 17 9525
* 1 9526
+ 17 9523
+ 5 9528
+ 9527 9529
+ 9524 9530
+ 9522 9531
+ 64 9532
* 5 9517
+ 9534 112
* 9535 618
+ 9536 17
= 1 9537
= 9537 1
+ 9527 9528
+ 9524 9540
+ 9522 9541
+ 64 9542
+ 9543 5
* 5 17
* 5 5300
* 112 127
* 5 9547
* 127 127
* 112 9549
* 5 9550
+ 112 9547
+ 9551 9552
+ 9548 9553
+ 9546 9554
+ 9545 9555
+ 9556 17
= 9557 1
+ 9542 5
+ 64 9559
+ 9555 17
+ 9545 9561
+ 9545 1
= 9562 9563
= 9561 1
+ 9541 5
+ 9522 9566
+ 9554 17
+ 9546 9568
+ 9546 1
= 9569 9570
= 9568 1
+ 9540 5
+ 9524 9573
+ 9553 17
+ 9548 9575
+ 9548 1
= 9576 9577
= 9575 1
+ 9528 5
+ 9527 9580
+ 9552 17
+ 9551 9582
+ 9551 1
= 9583 9584
= 9582 1
+ 5 9523
+ 17 9587
+ 112 25
+ 17 113
= 9589 9590
spec 3776 5 3777
spec 9591 9523 9592
+ 9523 5
+ 17 9594
+ 9547 17
+ 112 9596
= 9597 113
+ 9547 1
+ 1 9547
= 9599 9600
spec 15 9523 1421
spec 9601 5 9602
refl 9595
law 9604
subst 9598 9594 9587 9603 9605
+ 9552 1
+ 112 9599
= 9607 9608
spec 3795 9523 3796
spec 9609 5 9610
subst 9586 9595 9588 9606 9611
subst 9586 9588 9529 9593 9612
refl 9581
law 9614
subst 9585 9580 9529 9613 9615
+ 9553 1
+ 9551 9607
= 9617 9618
* 252 252
* 127 9620
* 17 9621
+ 9622 5
+ 9623 1
+ 9622 8
= 9624 9625
all 9626
spec 23 9527 1421
spec 9627 9528 9628
spec 9619 5 9629
subst 9579 9581 9530 9616 9630
refl 9574
law 9632
subst 9578 9573 9530 9631 9633
+ 9554 1
+ 9548 9617
= 9635 9636
* 17 8734
+ 9638 5
+ 9639 1
+ 9638 8
= 9640 9641
all 9642
spec 23 9524 1421
spec 9643 9540 9644
spec 9637 5 9645
subst 9572 9574 9531 9634 9646
refl 9567
law 9648
subst 9571 9566 9531 9647 9649
+ 9555 1
+ 9546 9635
= 9651 9652
* 17 854
+ 9654 5
+ 9655 1
+ 9654 8
= 9656 9657
all 9658
spec 23 9522 1421
spec 9659 9541 9660
spec 9653 5 9661
subst 9565 9567 9532 9650 9662
refl 9560
law 9664
subst 9564 9559 9532 9663 9665
+ 9556 1
+ 9545 9651
= 9667 9668
+ 9594 1
+ 9523 8
= 9670 9671
all 9672
spec 23 64 1421
spec 9673 9542 9674
spec 9669 5 9675
subst 9558 9560 9533 9666 9676
= 9537 42
= 9536 1
+ 9524 17
+ 64 9680
* 9681 3712
+ 9548 112
+ 9545 9683
* 9684 3768
= 9685 1
+ 64 9522
+ 9687 9541
+ 9545 9546
+ 9689 1
+ 9545 9570
= 9690 9691
spec 9673 9522 9674
spec 9692 9541 9693
* 64 3712
* 9680 3712
+ 9695 9696
* 9545 3768
* 9683 3768
+ 9698 9699
= 9700 1
+ 9687 9696
+ 9689 9699
= 9703 9690
= 9699 1
+ 9524 9527
+ 9706 9528
+ 9548 9551
+ 9708 1
+ 9548 9584
= 9709 9710
spec 9643 9527 9644
spec 9711 9528 9712
* 9524 3712
* 17 3712
+ 9714 9715
* 9548 3768
* 112 3768
+ 9717 9718
= 9719 1
+ 9706 9715
+ 9708 9718
= 9722 9709
= 9718 1
+ 8905 9523
* 112 51
+ 9726 9547
= 9727 9600
spec 53 17 1421
refl 9725
law 9730
subst 9728 8905 17 9729 9731
* 112 289
+ 9726 311
= 9733 9734
* 127 8
+ 2971 2869
= 9736 9737
all 9738
spec 74 17 1421
spec 9739 51 9740
spec 9735 112 9741
subst 9724 9725 9528 9732 9742
refl 9721
law 9744
subst 9723 9715 9528 9743 9745
+ 1 9718
= 9719 9747
= 9717 1
* 9524 51
* 9524 112
+ 9750 9751
* 9548 51
* 9548 127
+ 9753 9754
= 9755 1
+ 9524 9751
+ 9548 9754
= 9758 9577
= 9754 1
* 9523 112
* 1 9761
* 9547 127
* 5 9763
= 9764 59
* 9547 1
* 112 2869
= 9766 9767
all 3654
spec 86 17 1421
spec 9769 112 9770
spec 9768 112 9771
refl 9762
law 9773
subst 9765 9761 9526 9772 9774
* 9548 1
* 5 9766
= 9776 9777
spec 85 9523 3641
spec 9778 112 9779
subst 9760 9762 9527 9775 9780
refl 9757
law 9782
subst 9759 9751 9527 9781 9783
+ 1 9754
= 9755 9785
spec 53 9524 1421
refl 9752
law 9788
subst 9786 9750 9524 9787 9789
subst 9756 9757 9706 9784 9790
* 9548 289
+ 9753 9776
= 9792 9793
* 9638 8
* 9638 5
* 9638 1
+ 9796 9797
= 9795 9798
all 9799
spec 74 9524 1421
spec 9800 51 9801
spec 9794 112 9802
subst 9749 9752 9706 9791 9803
refl 9716
law 9805
subst 9748 9714 9706 9804 9806
subst 9720 9721 9707 9746 9807
* 9683 1
+ 9776 311
= 9809 9810
* 9639 1
+ 9797 59
= 9812 9813
all 9814
spec 80 9524 1421
spec 9815 17 9816
spec 9811 3712 9817
subst 9705 9716 9707 9808 9818
subst 9705 9707 9541 9713 9819
refl 9702
law 9821
subst 9704 9696 9541 9820 9822
+ 1 9699
= 9700 9824
= 9698 1
* 64 51
* 64 112
+ 9827 9828
* 9545 51
* 9545 127
+ 9830 9831
= 9832 1
+ 64 9828
+ 9545 9831
= 9835 9563
* 9545 1
* 5 70
= 9837 9838
spec 85 5 3641
spec 9839 112 9840
refl 9834
law 9842
subst 9836 9828 9522 9841 9843
+ 1 9831
= 9832 9845
spec 53 64 1421
refl 9829
law 9848
subst 9846 9827 64 9847 9849
subst 9833 9834 9687 9844 9850
* 9545 289
+ 9830 9837
= 9852 9853
* 9523 8
* 9523 5
* 9523 1
+ 9856 9857
= 9855 9858
all 9859
spec 74 64 1421
spec 9860 51 9861
spec 9854 112 9862
subst 9826 9829 9687 9851 9863
refl 9697
law 9865
subst 9825 9695 9687 9864 9866
subst 9701 9702 9688 9823 9867
* 9684 1
+ 9837 9809
= 9869 9870
* 9594 1
+ 9857 59
= 9872 9873
all 9874
spec 80 64 1421
spec 9875 9680 9876
spec 9871 3712 9877
subst 9686 9697 9688 9868 9878
subst 9686 9688 9543 9694 9879
* 9681 356
* 9684 618
= 9882 9869
= 618 1
spec 9296 51 9297
= 1 3780
= 3780 1
= 9081 193
add0 112
law 9889
refl 3747
law 9891
subst 9888 3473 112 9890 9892
addS 112 0
law 9894
subst 9887 3747 356 9893 9895
refl 3743
law 9897
subst 9886 3743 356 9896 9898
subst 9884 3743 3712 9885 9899
refl 9881
law 9901
subst 9883 356 3712 9900 9902
* 1 618
= 9536 9904
= 9535 1
+ 64 9524
+ 9907 17
+ 9545 9548
+ 9909 1
+ 9545 9577
= 9910 9911
spec 9673 9524 9674
spec 9912 17 9913
= 9535 3739
= 9534 1
* 1 9587
* 5 25
+ 9545 59
= 9918 9919
spec 73 5 8955
spec 9920 9523 9921
= 9534 59
= 9517 1
= 9517 42
spec 3645 17 3646
refl 502
law 9927
subst 9925 406 9523 9926 9928
subst 9924 9594 9587 9603 9929
refl 505
law 9931
subst 9923 502 9587 9930 9932
subst 9916 9917 9907 9922 9933
refl 506
law 9935
subst 9915 505 9907 9934 9936
subst 9906 9908 9681 9914 9937
refl 507
law 9939
subst 9905 506 9681 9938 9940
subst 9679 9881 9682 9903 9941
subst 9679 9682 9543 9880 9942
refl 508
law 9944
subst 9678 507 9543 9943 9945
subst 9539 9544 9533 9677 9946
subst 9538 508 9533 9947 9945
+ 9527 9587
+ 9524 9949
+ 9522 9950
+ 64 9951
+ 17 9952
+ 17 9547
+ 9551 9954
+ 9548 9955
+ 9546 9956
+ 9545 9957
+ 112 9958
= 9959 1
+ 17 9951
+ 64 9961
+ 112 9957
+ 9545 9963
= 9964 9563
= 9963 1
+ 17 9950
+ 9522 9967
+ 112 9956
+ 9546 9969
= 9970 9570
= 9969 1
+ 17 9949
+ 9524 9973
+ 112 9955
+ 9548 9975
= 9976 9577
= 9975 1
+ 9527 9588
+ 112 9954
+ 9551 9980
= 9981 9584
refl 9979
law 9983
subst 9982 9588 9529 9593 9984
+ 112 9584
+ 9551 113
= 9986 9987
spec 3776 9527 3777
spec 9988 9587 9989
subst 9978 9979 9530 9985 9990
refl 9974
law 9992
subst 9977 9973 9530 9991 9993
+ 112 9577
+ 9548 113
= 9995 9996
spec 3776 9524 3777
spec 9997 9949 9998
subst 9972 9974 9531 9994 9999
refl 9968
law 10001
subst 9971 9967 9531 10000 10002
+ 112 9570
+ 9546 113
= 10004 10005
spec 3776 9522 3777
spec 10006 9950 10007
subst 9966 9968 9532 10003 10008
refl 9962
law 10010
subst 9965 9961 9532 10009 10011
+ 112 9563
+ 9545 113
= 10013 10014
spec 3776 64 3777
spec 10015 9951 10016
subst 9960 9962 9533 10012 10017
= 9519 113
= 9518 1
+ 1 1113
+ 51 10021
* 10022 9587
+ 5 3637
+ 51 10024
* 10025 9954
= 10026 1
+ 9522 9706
+ 64 10028
+ 9587 10029
+ 9546 9708
+ 9545 10031
+ 9954 10032
= 10033 1
+ 9527 9523
+ 9524 10035
+ 9522 10036
+ 64 10037
+ 5 10038
+ 9551 9547
+ 9548 10040
+ 9546 10041
+ 9545 10042
+ 17 10043
= 10044 1
+ 5 10037
+ 64 10046
+ 17 10042
+ 9545 10048
= 10049 9563
= 10048 1
+ 5 10036
+ 9522 10052
+ 17 10041
+ 9546 10054
= 10055 9570
= 10054 1
+ 5 10035
+ 9524 10058
+ 17 10040
+ 9548 10060
= 10061 9577
+ 17 9584
+ 9551 25
= 10063 10064
spec 9150 9527 9151
spec 10065 9523 10066
refl 10059
law 10068
subst 10062 10058 9949 10067 10069
+ 17 9577
+ 9548 25
= 10071 10072
spec 9150 9524 9151
spec 10073 10035 10074
subst 10057 10059 9950 10070 10075
refl 10053
law 10077
subst 10056 10052 9950 10076 10078
+ 17 9570
+ 9546 25
= 10080 10081
spec 9150 9522 9151
spec 10082 10036 10083
subst 10051 10053 9951 10079 10084
refl 10047
law 10086
subst 10050 10046 9951 10085 10087
+ 17 9563
+ 9545 25
= 10089 10090
spec 9150 64 9151
spec 10091 10037 10092
subst 10045 10047 9952 10088 10093
+ 9523 10029
+ 5 10095
+ 9547 10032
+ 17 10097
= 10098 25
= 10097 1
+ 9523 10028
+ 64 10101
+ 9547 10031
+ 9545 10103
= 10104 9563
= 10103 1
+ 9523 9706
+ 9522 10107
+ 9547 9708
+ 9546 10109
= 10110 9570
= 10109 1
+ 9523 9527
+ 9524 10113
+ 9547 9551
+ 9548 10115
= 10116 9577
spec 9601 9527 9602
refl 10114
law 10119
subst 10117 10113 10035 10118 10120
+ 9547 9577
+ 9548 9599
= 10122 10123
+ 8734 8
+ 8734 1
+ 5 10126
= 10125 10127
all 10128
spec 34 9523 1421
spec 10129 9524 10130
spec 10124 9527 10131
subst 10112 10114 10036 10121 10132
refl 10108
law 10134
subst 10111 10107 10036 10133 10135
+ 9547 9570
+ 9546 9599
= 10137 10138
spec 10129 9522 10130
spec 10139 9706 10140
subst 10106 10108 10037 10136 10141
refl 10102
law 10143
subst 10105 10101 10037 10142 10144
+ 9547 9563
+ 9545 9599
= 10146 10147
spec 10129 64 10130
spec 10148 10028 10149
subst 10100 10102 10038 10145 10150
refl 10096
law 10152
subst 10099 10095 10038 10151 10153
+ 9954 1
+ 17 9599
= 10155 10156
spec 8808 9523 8809
spec 10157 10029 10158
subst 10034 10096 10039 10154 10159
subst 10034 10039 9952 10094 10160
* 51 9587
* 10021 9587
+ 10162 10163
* 51 9954
* 10024 9954
+ 10165 10166
= 10167 1
+ 9587 10163
+ 9954 10166
= 10170 10155
= 10166 1
+ 9522 9527
+ 9907 10173
+ 9546 9551
+ 9909 10175
= 10176 1
+ 9524 10173
+ 64 10178
+ 9548 10175
+ 9545 10180
= 10181 9563
+ 9548 9570
+ 9546 9577
= 10183 10184
+ 9638 1
+ 5 10186
= 9641 10187
all 10188
spec 34 9524 1421
spec 10189 9522 10190
spec 10185 9527 10191
refl 10179
law 10193
subst 10182 10178 10028 10192 10194
spec 9912 10173 9913
subst 10177 10179 10029 10195 10196
* 1113 9587
+ 9917 10198
* 5 9954
* 3637 9954
+ 10200 10201
= 10202 1
+ 9907 10198
+ 9909 10201
= 10205 9910
= 10201 1
* 1113 5
* 1113 9523
+ 10208 10209
* 3637 17
* 3637 9547
+ 10211 10212
= 10213 1
+ 9522 10209
+ 9546 10212
= 10216 9570
= 10212 1
* 112 9523
* 1 10219
* 127 9547
* 5 10221
= 10222 59
= 10221 1
* 406 112
* 3347 127
= 10226 2786
refl 10225
law 10228
subst 10227 406 9523 9926 10229
= 1 10226
* 3347 1
* 127 311
= 10232 10233
spec 3659 17 3660
spec 10234 112 10235
subst 10231 10225 10219 10236 10229
subst 10224 10225 9761 10230 10237
subst 10224 9761 9526 9772 10238
refl 10220
law 10240
subst 10223 10219 9526 10239 10241
spec 3640 9523 3642
subst 10218 10220 9527 10242 10243
refl 10215
law 10245
subst 10217 10209 9527 10244 10246
+ 1 10212
= 10213 10248
= 10211 1
* 1 148
* 5 146
= 10252 59
spec 3645 5 3646
refl 10251
law 10255
subst 10253 148 9521 10254 10256
spec 3640 5 3642
subst 10250 10251 9522 10257 10258
refl 10210
law 10260
subst 10249 10208 9522 10259 10261
subst 10214 10215 10173 10247 10262
* 3637 25
+ 10211 3638
= 10264 10265
* 17 252
* 10267 8
* 10267 5
* 10267 1
+ 10269 10270
= 10268 10271
all 10272
spec 74 1113 1421
spec 10273 5 10274
spec 10266 9523 10275
subst 10207 10210 10173 10263 10276
refl 10204
law 10278
subst 10206 10198 10173 10277 10279
+ 1 10201
= 10202 10281
refl 10199
law 10283
subst 10282 9917 9907 9922 10284
subst 10203 10204 10174 10280 10285
* 10024 1
+ 59 3638
= 10287 10288
spec 79 1113 8981
spec 10289 9587 10290
subst 10172 10199 10174 10286 10291
subst 10172 10174 10029 10197 10292
refl 10169
law 10294
subst 10171 10163 10029 10293 10295
+ 1 10166
= 10167 10297
= 10165 1
* 51 9523
+ 218 10300
* 51 9547
+ 4505 10302
= 10303 1
+ 5 10300
+ 17 10302
= 10306 25
spec 56 9523 1421
refl 10305
law 10309
subst 10307 10300 9523 10308 10310
+ 1 10302
= 10303 10312
spec 56 5 1421
refl 10301
law 10315
subst 10313 218 5 10314 10316
subst 10304 10305 9587 10311 10317
* 51 25
+ 4505 55
= 10319 10320
* 51 8
+ 218 55
= 10322 10323
all 10324
spec 74 51 1421
spec 10325 5 10326
spec 10321 9523 10327
subst 10299 10301 9587 10318 10328
refl 10164
law 10330
subst 10298 10162 9587 10329 10331
subst 10168 10169 10030 10296 10332
* 10025 1
+ 55 10287
= 10334 10335
spec 9070 10021 9071
spec 10336 9587 10337
subst 10027 10164 10030 10333 10338
subst 10027 10030 9952 10161 10339
* 10022 502
* 10025 9517
= 10342 10334
refl 10341
law 10344
subst 10343 502 9587 9930 10345
* 1 9517
= 9518 10347
= 723 1
+ 10021 51
+ 10024 51
= 10351 1
+ 51 1113
+ 1 10353
+ 5 289
+ 51 8
= 10355 10356
spec 34 1 1421
spec 33 51 10358
spec 10357 1113 10359
+ 1113 51
+ 1 10361
+ 3637 51
+ 5 10363
= 10364 8
+ 3637 1
+ 1 3637
= 10366 10367
spec 15 1113 1421
spec 10368 51 10369
refl 10362
law 10371
subst 10365 10361 10353 10370 10372
+ 10024 1
+ 5 10366
= 10374 10375
spec 22 1113 8851
spec 10376 51 10377
subst 10352 10362 10354 10373 10378
subst 10352 10354 10022 10360 10379
s 10021
= 1 10351
+ 10021 0
s 10383
+ 10024 0
s 10385
= 10386 193
add0 10021
law 10388
refl 10384
law 10390
subst 10387 10383 10021 10389 10391
addS 10021 0
law 10393
subst 10352 10384 10381 10392 10394
refl 10350
law 10396
subst 10382 10350 10381 10395 10397
= 723 193
= 625 1
* 3712 1
* 3768 5
= 10402 1
+ 55 311
+ 218 2971
= 10405 1
+ 1 311
+ 5 2971
= 10408 8
refl 10407
law 10410
subst 10409 311 1113 3647 10411
+ 1 2971
= 10405 10413
refl 10404
law 10415
subst 10414 55 1 9452 10416
subst 10406 10407 10021 10412 10417
* 3768 1
+ 55 2869
= 10419 10420
spec 9070 112 9071
spec 10421 1 10422
subst 10403 10404 10021 10418 10423
= 625 64
refl 361
law 10426
subst 10425 356 3712 9900 10427
subst 10400 10401 10021 10424 10428
refl 501
law 10430
subst 10399 361 10021 10429 10431
subst 10349 10381 10350 10398 10432
subst 10349 10350 10022 10380 10433
refl 503
law 10435
subst 10348 501 10022 10434 10436
subst 10020 10341 10023 10346 10437
subst 10020 10023 9952 10340 10438
refl 504
law 10440
subst 10019 503 9952 10439 10441
subst 9520 9953 9533 10018 10442
subst 9520 9533 508 9948 10443
gen 10444
gen 10445
gen 10446
gen 10447
mp 513 9516 10448
intro 10449
imp 480 8262
all 10451
imp 10452 89
all 10453
imp 10454 89
imp 204 10455
all 10456
spec 10456 1 1421
spec 92 1 1421
mp 92 10458 10459
intro 10460
imp 360 8262
all 10462
imp 10463 89
all 10464
imp 10465 89
imp 436 10466
imp 10456 10467
all 10468
= 7 0
imp 10470 89
all 10471
imp 10472 89
imp 10473 491
all 10474
imp 10475 89
all 10476
imp 10477 89
imp 97 10478
ind 10456
* 6 112
s 10481
* 10482 1
* 238 0
s 10484
= 10483 10485
imp 10486 89
all 10487
imp 10488 89
imp 10473 10489
all 10490
spec 10476 0 1421
imp 97 186
imp 236 10493
spec 1837 0 1838
spec 10494 1 10495
mp 10473 10496 1421
mp 97 10497 5043
mp 180 1828 10498
intro 10499
dne 10500
intro 10501
gen 10502
mp 10491 10492 10503
intro 10504
intro 10505
mp 10479 10480 10506
spec 7464 5 7465
mp 102 10508 7467
mp 436 10509 1421
mp 204 1421 10510
= 7 618
imp 10512 89
all 10513
imp 10514 89
* 6941 17
s 10516
= 8272 10517
imp 10518 89
all 10519
imp 10520 89
imp 10515 10521
all 10522
imp 10523 89
all 10524
imp 10525 89
* 441 5
= 10527 8480
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
= 113 112
imp 10534 89
all 10535
imp 10536 89
* 571 5
= 10538 8491
imp 10539 89
all 10540
imp 10541 89
imp 10542 89
all 10543
imp 10544 89
imp 950 10545
imp 8419 10546
imp 6939 10547
imp 1266 10548
imp 6516 6989
imp 302 10550
all 10551
* 742 5
s 8516
= 10553 10554
imp 10555 89
all 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 436 10561
imp 7070 10562
imp 10552 10563
imp 6985 10564
all 10565
= 59 747
imp 10567 89
all 10568
imp 10569 89
imp 421 10570
imp 302 10571
all 10572
* 775 5
* 6237 1
s 10575
= 10574 10576
imp 10577 89
all 10578
imp 10579 89
imp 10580 89
all 10581
imp 10582 89
imp 436 10583
imp 432 10584
imp 10573 10585
imp 2077 10586
all 10587
all 10588
spec 457 112 1421
spec 10589 17 10590
spec 10566 17 10591
spec 10549 5 10592
mp 417 10593 1421
mp 428 10594 1421
spec 92 17 1421
mp 10537 10595 10596
mp 797 10597 1421
= 7 620
imp 10599 89
all 10600
imp 10601 89
* 8621 17
s 10603
= 8649 10604
imp 10605 89
all 10606
imp 10607 89
imp 10602 10608
all 10609
imp 10610 89
all 10611
imp 10612 89
= 7 846
imp 10614 89
all 10615
imp 10616 89
* 7214 1
* 7245 17
s 10619
= 10618 10620
imp 10621 89
all 10622
imp 10623 89
imp 10617 10624
all 10625
imp 10626 89
all 10627
imp 10628 89
* 127 10604
+ 10630 17
* 8621 10631
s 10632
= 8649 10633
imp 10634 89
all 10635
imp 10636 89
imp 10602 10637
all 10638
* 17 8480
+ 10640 1
spec 10627 10641 1421
* 775 1
= 10643 5
imp 10644 89
all 10645
imp 10646 89
s 8726
* 8321 10648
* 112 10648
+ 10650 5
* 6941 10651
s 10652
= 1 10633
* 8621 1
s 10655
* 127 10656
+ 10657 1
* 8621 10658
s 10659
* 8623 10656
= 10660 10661
* 7245 1
s 10663
* 5 10664
+ 10665 1
* 7245 10666
s 10667
* 7245 5
s 10669
* 10670 10664
= 10668 10671
all 10672
spec 468 6941 1421
spec 10673 112 10674
spec 10662 5 10675
refl 10653
law 10677
subst 10654 10653 10649 10676 10678
= 1 127
imp 10680 89
* 8623 10604
= 8649 10682
imp 10683 89
all 10684
imp 10685 89
* 7245 252
s 10687
= 10643 10688
imp 10689 89
all 10690
imp 10691 89
* 10688 5
= 10643 10693
imp 10694 89
all 10695
imp 10696 89
imp 10692 10697
= 8573 17
imp 10699 89
all 10700
imp 10701 89
= 8573 69
imp 10703 89
all 10704
imp 10705 89
imp 10702 10706
all 10707
* 193 569
s 10709
spec 322 10710 1421
spec 10708 8321 10711
spec 10698 10648 10712
= 10618 10688
imp 10714 89
all 10715
imp 10716 89
imp 1340 10717
spec 10718 1 1421
spec 209 127 8209
spec 325 1 1421
spec 324 127 10721
mp 10602 10722 1421
mp 6380 10720 10723
mp 10681 10724 1421
mp 1879 10719 10725
mp 8653 10713 10726
mp 10686 1421 10727
intro 10728
* 7245 112
s 10730
* 10688 10731
= 10618 10732
imp 10733 89
all 10734
imp 10735 89
subst 2691 1 127 1421 2693
* 846 747
s 10738
* 10739 1
= 10740 5
imp 10741 89
all 10742
imp 10743 89
* 10648 8321
= 1 10682
* 8623 1
* 1 8623
= 10747 10748
spec 66 8321 1421
spec 10749 10648 10750
refl 10649
law 10752
subst 10746 10649 10745 10751 10753
* 6207 1
= 10755 10604
imp 10756 89
all 10757
imp 10758 89
= 10740 10731
imp 10760 89
all 10761
imp 10762 89
* 10731 5
= 10740 10764
imp 10765 89
all 10766
imp 10767 89
imp 10763 10768
* 2094 780
s 10770
* 10771 1
= 10772 17
imp 10773 89
all 10774
imp 10775 89
= 10772 69
imp 10777 89
all 10778
imp 10779 89
imp 10776 10780
all 10781
spec 322 6178 1421
spec 10782 10648 10783
spec 10769 8321 10784
* 6178 17
= 10786 10648
spec 10757 17 1421
mp 10787 10788 1421
intro 10789
mp 10759 10785 10790
subst 10744 10745 10649 10754 10791
subst 10736 127 1 10737 10792
mp 10686 1421 10793
intro 10794
mp 10681 10729 10795
intro 10796
dne 10797
subst 10647 10649 10653 10679 10798
intro 10799
gen 10800
mp 10639 10642 10801
intro 10802
mp 10629 1421 10803
intro 10804
gen 10805
mp 10530 1421 10806
intro 10807
dne 10808
mp 10613 1421 10809
intro 10810
gen 10811
mp 10533 10598 10812
intro 10813
dne 10814
mp 10526 1421 10815
intro 10816
gen 10817
mp 10454 10511 10818
intro 10819
dne 10820
intro 10821
intro 10822
gen 10823
mp 10469 10507 10824
mp 10457 10461 10825
intro 10826
intro 10827
gen 10828
gen 10829
mp 500 10450 10830
intro 10831
s 148
* 17 10833
+ 10834 5
* 112 10835
s 10836
= 10837 1
* 17 17
* 5 10839
* 1 10840
+ 5131 9545
+ 10841 10842
+ 51 10843
s 406
* 10845 10833
= 1 10846
= 10846 1
+ 51 9545
+ 51 5131
* 10849 10850
+ 51 9523
+ 51 9521
* 10852 10853
= 10854 1
+ 10841 9545
+ 10850 10856
* 5 9526
+ 10858 9523
+ 10853 10859
= 10860 1
+ 5131 10856
+ 51 10862
+ 9521 10859
+ 51 10864
= 10865 289
+ 10858 1
+ 9521 10867
+ 9521 1
+ 10858 10869
= 10868 10870
+ 5300 8
+ 5300 1
+ 5 10873
= 10872 10874
all 10875
spec 34 5131 1421
spec 10876 10841 10877
spec 10871 9545 10878
refl 10863
law 10880
subst 10866 10862 10843 10879 10881
+ 10853 1
+ 51 10869
= 10883 10884
+ 9066 1
= 10886 10356
all 10887
spec 23 51 1421
spec 10888 5131 10889
spec 10885 10856 10890
subst 10861 10863 10844 10882 10891
* 51 10850
* 9545 10850
+ 10893 10894
* 51 10853
* 9523 10853
+ 10896 10897
= 10898 1
+ 10850 10894
+ 10853 10897
= 10901 10883
= 10897 1
+ 9545 10841
+ 9523 1
+ 1 9523
= 10905 10906
spec 15 9545 1421
spec 10907 10841 10908
* 9545 5131
+ 9830 10910
* 9523 51
* 9523 9521
+ 10912 10913
= 10914 1
+ 9545 10910
+ 9523 10913
= 10917 10905
= 10913 1
* 1 10839
* 5 10920
* 5 9525
* 17 10922
= 10923 1
* 64 10839
spec 9839 10839 9840
* 59 10839
* 69 9525
* 1 9525
= 10928 10929
= 70 5131
spec 66 5 1421
spec 10931 1 10932
refl 10927
law 10934
subst 10930 59 64 10933 10935
= 1 10928
* 148 1
* 112 59
= 10938 10939
all 10940
spec 86 5 1421
spec 10941 1 10942
spec 84 10839 10943
subst 10937 10927 10921 10944 10935
subst 10924 10927 10925 10936 10945
subst 10924 10925 10841 10926 10946
* 17 5131
* 5 10948
* 112 9521
* 17 10950
= 10951 70
= 10950 1
* 5131 17
* 9521 1
* 5 311
= 10955 10956
spec 85 17 3641
spec 10957 17 10958
* 70 17
* 148 112
= 10961 1113
= 311 1113
spec 66 17 1421
spec 10963 1 10964
refl 10960
law 10966
subst 10962 70 5131 10965 10967
= 1 10961
spec 9769 1 9770
spec 10940 17 10970
subst 10969 10960 10948 10971 10967
subst 10953 10960 10954 10968 10972
subst 10953 10954 10920 10959 10973
refl 10949
law 10975
subst 10952 10948 10920 10974 10976
* 17 311
= 9857 10978
spec 10941 17 10942
spec 10979 5131 10980
subst 10919 10949 10921 10977 10981
subst 10919 10921 10841 10947 10982
refl 10916
law 10984
subst 10918 10910 10841 10983 10985
+ 1 10913
= 10914 10987
spec 53 9545 1421
refl 10911
law 10990
subst 10988 9830 9545 10989 10991
subst 10915 10916 10904 10986 10992
* 9523 289
+ 10912 9857
= 10994 10995
* 9547 8
* 9547 5
+ 10998 9766
= 10997 10999
all 11000
spec 74 9545 1421
spec 11001 51 11002
spec 10996 5131 11003
subst 10903 10911 10904 10993 11004
subst 10903 10904 10856 10909 11005
refl 10900
law 11007
subst 10902 10894 10856 11006 11008
+ 1 10897
= 10898 11010
= 10896 1
* 51 51
* 51 5131
+ 11013 11014
* 51 9521
+ 11013 11016
= 11017 1
+ 51 11014
+ 51 11016
= 11020 289
spec 56 5131 1421
refl 11019
law 11023
subst 11021 11014 5131 11022 11024
+ 1 11016
= 11017 11026
spec 56 51 1421
refl 11015
law 11029
subst 11027 11013 51 11028 11030
subst 11018 11019 10850 11025 11031
* 51 289
+ 11013 55
= 11033 11034
spec 10325 51 10326
spec 11035 5131 11036
subst 11012 11015 10850 11032 11037
refl 10895
law 11039
subst 11011 10893 10850 11038 11040
subst 10899 10900 10857 11009 11041
* 10852 1
+ 55 9857
= 11043 11044
spec 9070 9545 9071
spec 11045 10850 11046
subst 10855 10895 10857 11042 11047
subst 10855 10857 10844 10892 11048
* 10849 459
* 10852 10833
= 11051 11043
= 10833 1
+ 5131 51
+ 1 9521
= 10869 11055
spec 15 5131 1421
spec 11056 51 11057
s 5131
+ 9521 51
= 1 11060
= 11060 1
+ 5131 0
s 11063
+ 9521 0
s 11065
= 11066 193
add0 5131
law 11068
refl 11064
law 11070
subst 11067 11063 5131 11069 11071
addS 5131 0
law 11073
subst 11062 11064 11059 11072 11074
refl 11054
law 11076
subst 11061 11054 11059 11075 11077
= 10833 193
refl 459
law 11080
subst 11079 70 5131 10965 11081
subst 11053 11059 11054 11078 11082
subst 11053 11054 10850 11058 11083
refl 11050
law 11085
subst 11052 459 10850 11084 11086
* 1 10833
= 10846 11088
= 10845 1
+ 9545 51
spec 10907 51 10908
s 9545
+ 9523 51
= 1 11094
= 11094 1
+ 9545 0
s 11097
+ 9523 0
s 11099
= 11100 193
add0 9545
law 11102
refl 11098
law 11104
subst 11101 11097 9545 11103 11105
addS 9545 0
law 11107
subst 11096 11098 11093 11106 11108
refl 11091
law 11110
subst 11095 11091 11093 11109 11111
= 10845 193
spec 10963 5 10964
refl 464
law 11115
subst 11113 69 9545 11114 11116
subst 11090 11093 11091 11112 11117
subst 11090 11091 10849 11092 11118
refl 465
law 11120
subst 11089 464 10849 11119 11121
subst 10848 11050 10851 11087 11122
subst 10848 10851 10844 11049 11123
subst 10847 465 10844 11124 11121
+ 10843 51
+ 9521 9523
+ 10858 11127
+ 11128 51
= 11129 1
+ 51 10842
+ 10841 11131
+ 10858 289
+ 51 10867
= 11133 11134
* 17 9550
+ 11136 8
+ 11136 1
+ 5 11138
= 11137 11139
all 11140
spec 34 10841 1421
spec 11141 51 11142
spec 11135 10842 11143
+ 10842 51
+ 10841 11145
+ 11127 51
+ 10858 11147
= 11148 10867
= 11147 1
+ 5131 10849
+ 9521 289
= 11152 10884
spec 10876 51 10877
spec 11153 9545 11154
+ 5131 11091
+ 9521 11094
= 11157 10869
refl 11156
law 11159
subst 11158 11091 10849 11092 11160
+ 11127 1
+ 9521 10905
= 11162 11163
+ 5300 5
+ 11165 1
= 11166 10872
all 11167
spec 23 5131 1421
spec 11168 9545 11169
spec 11164 51 11170
subst 11150 11156 11151 11161 11171
subst 11150 11151 11131 11155 11172
refl 11146
law 11174
subst 11149 11145 11131 11173 11175
+ 11128 1
+ 10858 11162
= 11177 11178
+ 11136 5
+ 11180 1
= 11181 11137
all 11182
spec 23 10841 1421
spec 11183 10842 11184
spec 11179 51 11185
subst 11130 11146 11132 11176 11186
subst 11130 11132 10844 11144 11187
s 10843
= 1 11129
+ 10843 0
s 11191
+ 11128 0
s 11193
= 11194 193
add0 10843
law 11196
refl 11192
law 11198
subst 11195 11191 10843 11197 11199
addS 10843 0
law 11201
subst 11130 11192 11189 11200 11202
refl 11126
law 11204
subst 11190 11126 11189 11203 11205
= 10837 193
= 10836 1
* 1 9545
+ 11209 5
+ 1 11210
* 17 11211
* 5 9523
+ 11213 17
+ 5 11214
* 112 11215
= 11216 1
* 17 11210
+ 70 11218
* 112 11214
+ 148 11220
= 11221 1
+ 5131 11218
+ 9521 11220
= 11224 10869
= 11220 1
* 17 11209
+ 11227 69
* 112 11213
+ 11229 406
= 11230 1
+ 10841 69
+ 10858 406
= 11233 10867
refl 11232
law 11235
subst 11234 69 9545 11114 11236
+ 1 406
= 11230 11238
= 11229 1
* 17 9545
* 1 11241
* 5 10219
= 11243 59
= 10219 1
* 9545 17
spec 10979 17 10980
* 69 17
= 10225 1113
refl 11248
law 11250
subst 11249 69 9545 11114 11251
= 1 10225
* 406 1
* 112 70
= 11254 11255
spec 9769 5 9770
spec 11256 17 11257
subst 11253 11248 11241 11258 11251
subst 11245 11248 11246 11252 11259
subst 11245 11246 10840 11247 11260
refl 11242
law 11262
subst 11244 11241 10840 11261 11263
* 5131 9545
spec 10957 9545 10958
* 70 9545
* 148 9523
= 11268 9524
refl 11267
law 11270
subst 11269 70 5131 10965 11271
= 1 11268
spec 10940 9545 10970
subst 11273 11267 11227 11274 11271
subst 11240 11267 11265 11272 11275
subst 11240 11265 11242 11266 11276
subst 11240 11242 10841 11264 11277
refl 11228
law 11279
subst 11239 11227 10841 11278 11280
subst 11231 11232 10856 11237 11281
+ 11213 1
* 112 11283
+ 11229 311
= 11284 11285
spec 9739 11209 9740
spec 11286 5 11287
subst 11226 11228 10856 11282 11288
refl 11223
law 11290
subst 11225 11218 10856 11289 11291
+ 1 11220
= 11221 11293
refl 11219
law 11295
subst 11294 70 5131 10965 11296
subst 11222 11223 10862 11292 11297
spec 9739 1 9740
spec 8918 11210 11299
subst 11217 11219 10862 11298 11300
subst 11217 10862 10843 10879 11301
= 10836 311
= 10835 1
+ 11210 1
+ 11214 5
= 11306 1
+ 11209 13
+ 11213 8
+ 5 11283
= 11309 11310
* 17 9547
+ 11312 8
+ 11312 1
+ 5 11314
= 11313 11315
all 11316
spec 34 11209 1421
spec 11317 1 11318
spec 11311 5 11319
+ 11209 8
+ 11213 18
= 11322 11283
refl 11321
law 11324
subst 11323 8 13 9108 11325
+ 11214 1
+ 11213 25
= 11327 11328
+ 11312 5
+ 11330 1
= 11331 11313
all 11332
spec 23 11209 1421
spec 11333 5 11334
spec 11329 1 11335
subst 11307 11321 11308 11326 11336
subst 11307 11308 11211 11320 11337
= 10835 13
= 10834 1
* 5 10850
* 17 10853
= 11342 1
+ 5 11209
spec 8235 11209 8236
* 5 5131
+ 8902 11346
* 17 9521
+ 8905 11348
= 11349 1
+ 5 11346
+ 17 11348
= 11352 25
= 11348 1
* 64 17
spec 9839 17 9840
* 59 17
* 69 112
= 11358 1113
refl 11357
law 11360
subst 11359 59 64 10933 11361
= 1 11358
spec 84 17 10943
subst 11363 11357 11346 11364 11361
subst 11354 11357 11355 11362 11365
subst 11354 11355 11209 11356 11366
refl 11351
law 11368
subst 11353 11346 11209 11367 11369
+ 1 11348
= 11349 11371
refl 11347
law 11373
subst 11372 8902 5 3440 11374
subst 11350 11351 11344 11370 11375
spec 8934 5131 8935
subst 11343 11347 11344 11376 11377
subst 11343 11344 11210 11345 11378
= 10834 70
refl 460
law 11381
subst 11380 459 10850 11084 11382
subst 11340 11341 11210 11379 11383
refl 461
law 11385
subst 11339 460 11210 11384 11386
subst 11304 11305 11211 11338 11387
refl 462
law 11389
subst 11303 461 11211 11388 11390
subst 11208 11212 10843 11302 11391
refl 463
law 11393
subst 11207 462 10843 11392 11394
subst 10838 11189 11126 11206 11395
subst 10838 11126 10844 11188 11396
subst 10838 10844 465 11125 11397
gen 11398
gen 11399
gen 11400
mp 469 10832 11401
intro 11402
* 5551 5
* 6178 1
s 11405
= 11404 11406
imp 11407 89
all 11408
imp 11409 89
imp 11410 89
all 11411
imp 11412 89
= 58 252
imp 11414 89
all 11415
spec 6938 193 1421
spec 293 1 1421
mp 293 11417 11418
imp 692 186
imp 6795 11420
spec 1837 17 1838
spec 11421 112 11422
+ 193 5
= 11424 17
spec 478 5 1421
+ 6 17
= 11427 1
+ 51 13
+ 168 5
= 1 11430
= 11430 1
+ 3710 5
= 11433 1
+ 51 18
= 11435 289
refl 10356
law 11437
subst 11436 8 13 9108 11438
+ 3710 1
+ 51 25
= 11440 11441
spec 10888 5 10889
spec 11442 1 11443
subst 11434 10356 11429 11439 11444
= 11430 13
= 168 1
+ 5 51
spec 8235 51 8236
= 1 3738
= 3738 1
+ 5 0
s 11452
= 3746 193
add0 5
law 11455
refl 11453
law 11457
subst 11454 11452 5 11456 11458
addS 5 0
law 11460
subst 11451 11453 6 11459 11461
refl 11448
law 11463
subst 11450 11448 6 11462 11464
subst 11447 11448 9066 11449 11465
refl 7
law 11467
subst 11446 6 9066 11466 11468
subst 11432 10886 11429 11445 11469
subst 11431 7 11429 11470 11468
+ 289 5
spec 10888 1 10889
spec 10887 5 11473
= 11427 42
= 6 1
+ 1 51
spec 15 1 1421
spec 14 51 11478
= 1 11448
= 11448 1
+ 1 0
s 11482
= 11453 193
add0 1
law 11485
refl 11483
law 11487
subst 11484 11482 1 11486 11488
addS 1 0
law 11490
subst 11481 11483 193 11489 11491
refl 11477
law 11493
subst 11480 11477 193 11492 11494
subst 11476 11477 289 11479 11495
refl 11424
law 11497
subst 11475 193 289 11496 11498
subst 11428 11472 11429 11474 11499
subst 11428 11429 7 11471 11500
subst 11428 7 17 1421 11501
mp 11425 11426 11502
intro 11503
mp 480 11423 11504
mp 1550 11505 1421
mp 950 11419 11506
* 7092 5
s 10755
= 11508 11509
imp 11510 89
all 11511
imp 11512 89
imp 11513 89
all 11514
imp 11515 89
* 5551 1
* 5550 5550
* 5550 11518
s 11519
= 11517 11520
imp 11521 89
all 11522
= 289 5550
imp 11524 89
all 11525
imp 11526 89
spec 404 437 1421
= 289 625
imp 11529 89
all 11530
imp 11531 89
imp 302 11532
imp 8427 11533
spec 309 168 1421
spec 11534 252 11535
mp 8423 11536 8458
mp 6985 11537 1421
mp 11527 11528 11538
* 620 747
s 11540
* 11541 5
s 10740
= 11542 11543
imp 11544 89
all 11545
imp 11546 89
imp 11547 89
all 11548
imp 11549 89
* 618 17
* 618 7091
* 11551 11552
+ 11553 5
* 7092 11554
= 11555 11509
imp 11556 89
all 11557
imp 11558 89
* 356 5550
* 3038 11560
+ 11561 1
spec 11548 11562 1421
* 5551 11562
* 6178 11561
s 11565
= 11564 11566
spec 11557 11561 1421
= 11555 1
* 5551 11561
+ 11570 11517
* 7092 11553
+ 11572 11508
= 11573 1
+ 11570 11520
* 7091 7091
* 7091 11576
s 11577
+ 11572 11578
= 11579 1
* 570 11561
s 11581
+ 11570 11582
* 6116 11553
s 11584
+ 11572 11585
= 11586 1
+ 5551 570
* 11588 11561
s 11589
+ 7092 6116
* 11591 11553
s 11592
* 1 11553
s 11594
= 11593 11595
= 1 6207
= 6207 1
+ 356 168
* 11599 569
s 11600
+ 618 356
* 11602 576
s 11603
= 11604 1
+ 5550 570
s 11606
= 1 11591
+ 7092 1
+ 7091 1
s 11610
= 11609 11611
spec 11 5550 1421
spec 11612 570 11613
refl 11588
law 11615
subst 11608 11588 11607 11614 11616
= 11604 193
* 11602 1
+ 628 361
= 11619 11620
+ 620 5
* 11622 1
+ 7693 59
= 11623 11624
all 11625
spec 80 356 1421
spec 11626 168 11627
spec 11621 569 11628
refl 11601
law 11630
subst 11618 11600 11606 11629 11631
subst 11605 11607 11588 11617 11632
s 3533
= 6207 11634
+ 356 17
s 11636
= 1 11602
addS 356 17
law 11639
refl 11599
law 11641
subst 11638 11599 11637 11640 11642
= 620 193
+ 618 112
= 1 11645
refl 11636
law 11647
subst 11646 11636 127 1421 11648
refl 618
law 11650
subst 11644 127 11636 11649 11651
subst 9077 11637 11599 11643 11652
refl 6178
law 11654
subst 11635 618 11599 11653 11655
subst 11598 11601 11588 11633 11656
subst 11597 6178 11588 11657 11655
refl 11590
law 11659
subst 11596 11588 6178 11658 11660
+ 11570 11581
s 11662
+ 11572 11584
s 11664
= 11665 193
= 1 11592
* 11591 1
* 7092 1
* 6116 1
+ 11669 11670
= 11668 11671
+ 11541 5
* 11673 1
* 11541 1
+ 11675 59
= 11674 11676
all 11677
spec 80 5551 1421
spec 11678 570 11679
spec 11672 11561 11680
refl 11589
law 11682
subst 11667 11589 11662 11681 11683
refl 11663
law 11685
subst 11666 11662 11589 11684 11686
addS 11570 11581
law 11688
subst 11587 11663 11590 11687 11689
subst 11587 11590 11566 11661 11690
+ 11572 193
= 11579 11692
= 1 11584
= 11584 1
* 168 3038
* 569 11560
* 11696 11697
* 576 11552
* 1 11699
= 11700 11577
* 356 11551
= 1 11702
= 11702 1
* 168 5
* 356 11705
* 356 17
* 618 11707
= 11708 628
refl 11706
law 11710
subst 11709 11705 569 1421 11711
+ 11213 9521
+ 9545 11713
+ 5 11714
= 1 11708
= 11708 1
+ 5 9545
* 3712 11718
* 3768 9528
= 11720 1
+ 11718 11713
+ 9528 1
+ 17 10905
= 11723 11724
spec 8808 9545 8809
spec 11725 11713 11726
* 51 11718
* 112 11718
+ 11728 11729
* 51 9528
* 127 9528
+ 11731 11732
= 11733 1
+ 11718 11729
+ 9528 11732
= 11736 11723
= 11732 1
+ 9521 11213
+ 1 5300
= 10873 11740
spec 15 9521 1421
spec 11741 11213 11742
* 112 9545
+ 148 11744
* 127 9523
+ 146 11746
= 11747 1
+ 9521 11744
+ 5300 11746
= 11750 10873
= 11746 1
* 5 406
* 17 3347
= 11754 70
refl 11753
law 11756
subst 11755 406 9523 9926 11757
* 9521 17
* 5300 1
* 17 2869
= 11760 11761
spec 10941 112 10942
spec 11762 17 11763
* 148 17
* 146 112
= 11766 1113
refl 11765
law 11768
subst 11767 148 9521 10254 11769
= 1 11766
* 146 1
* 127 70
= 11772 11773
spec 3659 5 3660
spec 11774 17 11775
subst 11771 11765 11744 11776 11769
subst 11752 11765 11759 11770 11777
subst 11752 11759 11753 11764 11778
subst 11752 11753 11213 11758 11779
refl 11749
law 11781
subst 11751 11744 11213 11780 11782
+ 1 11746
= 11747 11784
refl 11745
law 11786
subst 11785 148 9521 10254 11787
subst 11748 11749 11739 11783 11788
* 127 25
+ 146 2869
= 11790 11791
* 252 8
+ 3655 2874
= 11793 11794
all 11795
spec 74 112 1421
spec 11796 5 11797
spec 11792 9545 11798
subst 11738 11745 11739 11789 11799
subst 11738 11739 11713 11743 11800
refl 11735
law 11802
subst 11737 11729 11713 11801 11803
+ 1 11732
= 11733 11805
= 11731 1
* 51 9545
+ 218 11808
+ 4505 10300
= 11810 1
+ 5 11808
+ 17 10300
= 11813 25
spec 56 9545 1421
refl 11812
law 11816
subst 11814 11808 9545 11815 11817
+ 1 10300
= 11810 11819
refl 11809
law 11821
subst 11820 218 5 10314 11822
subst 11811 11812 11718 11818 11823
spec 10321 9545 10327
subst 11807 11809 11718 11824 11825
refl 11730
law 11827
subst 11806 11728 11718 11826 11828
subst 11734 11735 11722 11804 11829
spec 10421 11718 10422
subst 11721 11730 11722 11830 11831
subst 11721 11722 11715 11727 11832
* 3712 11705
* 3768 11707
= 11835 10419
= 11707 1
* 3710 5
* 3712 17
= 11839 1
+ 218 69
+ 4505 406
= 11842 1
+ 5 69
+ 17 406
= 11845 25
refl 11844
law 11847
subst 11846 69 9545 11114 11848
= 11842 11238
refl 11841
law 11851
subst 11850 218 5 10314 11852
subst 11843 11844 11718 11849 11853
= 10401 10404
spec 9070 17 9071
spec 11855 5 11856
subst 11840 11841 11718 11854 11857
= 11707 5131
refl 11705
law 11860
subst 11859 168 3710 3758 11861
subst 11837 11838 11718 11858 11862
refl 11834
law 11864
subst 11836 11705 11718 11863 11865
* 1 11707
= 11708 11867
subst 11868 356 3712 9900 11711
subst 11717 11834 11719 11866 11869
subst 11717 11719 11715 11833 11870
subst 11716 11706 11715 11871 11711
+ 5 9521
* 3710 11873
+ 17 5300
* 3712 11875
= 11876 1
+ 9545 11213
+ 11873 11878
+ 9523 11312
+ 11875 11880
= 11881 1
+ 9521 11878
+ 5 11883
+ 5300 11880
+ 17 11885
= 11886 25
= 11885 1
+ 9545 11739
+ 5300 11312
+ 9523 11890
= 11891 10905
refl 11889
law 11893
subst 11892 11739 11713 11743 11894
+ 5300 10905
+ 9523 10873
= 11896 11897
+ 854 8
+ 854 1
+ 5 11900
= 11899 11901
all 11902
spec 34 9521 1421
spec 11903 9545 11904
spec 11898 11213 11905
subst 11888 11889 11714 11895 11906
refl 11884
law 11908
subst 11887 11883 11714 11907 11909
+ 11875 1
+ 17 10873
= 11911 11912
spec 8808 9521 8809
spec 11913 11878 11914
subst 11882 11884 11715 11910 11915
* 51 11873
* 17 11873
+ 11917 11918
* 51 11875
* 112 11875
+ 11920 11921
= 11922 1
+ 11873 11918
+ 11875 11921
= 11925 11911
= 11921 1
+ 69 11348
* 112 5300
+ 406 11929
= 11930 1
+ 9545 11348
+ 9523 11929
= 11933 10905
= 11929 1
* 9545 112
spec 10979 112 10980
* 406 127
= 11938 2786
refl 11358
law 11940
subst 11939 69 9545 11114 11941
= 1 11938
spec 11256 112 11257
subst 11943 11358 11348 11944 11941
subst 11935 11358 11936 11942 11945
subst 11935 11936 11213 11937 11946
refl 11932
law 11948
subst 11934 11348 11213 11947 11949
+ 1 11929
= 11930 11951
refl 11928
law 11953
subst 11952 69 9545 11114 11954
subst 11931 11932 11878 11950 11955
* 112 25
+ 406 311
= 11957 11958
spec 9739 5 9740
spec 11959 9521 11960
subst 11927 11928 11878 11956 11961
refl 11924
law 11963
subst 11926 11918 11878 11962 11964
+ 1 11921
= 11922 11966
= 11920 1
+ 218 11016
* 51 5300
+ 4505 11970
= 11971 1
+ 5 11016
+ 17 11970
= 11974 25
spec 56 9521 1421
refl 11973
law 11977
subst 11975 11016 9521 11976 11978
+ 1 11970
= 11971 11980
refl 11969
law 11982
subst 11981 218 5 10314 11983
subst 11972 11973 11873 11979 11984
spec 10321 9521 10327
subst 11968 11969 11873 11985 11986
refl 11919
law 11988
subst 11967 11917 11873 11987 11989
subst 11923 11924 11879 11965 11990
spec 11855 11873 11856
subst 11877 11919 11879 11991 11992
subst 11877 11879 11715 11916 11993
* 3710 3038
* 3712 11551
= 11996 10401
= 11551 1
* 3712 5
* 3768 17
= 12000 1
+ 218 148
+ 4505 146
= 12003 1
+ 5 148
+ 17 146
= 12006 25
refl 12005
law 12008
subst 12007 148 9521 10254 12009
+ 1 146
= 12003 12011
refl 12002
law 12013
subst 12012 218 5 10314 12014
subst 12004 12005 11873 12010 12015
spec 10421 5 10422
subst 12001 12002 11873 12016 12017
= 11551 5131
refl 3038
law 12020
subst 12019 356 3712 9900 12021
subst 11998 11999 11873 12018 12022
refl 11995
law 12024
subst 11997 3038 11873 12023 12025
* 1 11551
= 11702 12027
refl 11696
law 12029
subst 12028 168 3710 3758 12030
subst 11704 11995 11874 12026 12031
subst 11704 11874 11715 11994 12032
subst 11704 11715 11706 11872 12033
subst 11704 11706 5550 11712 12034
subst 11703 11696 5550 12035 12030
* 7091 1
= 12037 11577
= 1 11699
= 11699 1
* 569 356
* 12041 5550
* 576 618
* 12043 7091
* 1 7091
= 12044 12045
* 576 1
= 12047 3533
spec 66 569 1421
spec 12048 356 12049
refl 12042
law 12051
subst 12046 12041 5550 12050 12052
= 1 12044
* 12043 1
* 576 628
= 12055 12056
* 747 5
* 12058 1
* 747 59
= 12059 12060
all 12061
spec 86 569 1421
spec 12062 356 12063
spec 12057 5550 12064
subst 12054 12042 11697 12065 12052
subst 12040 12042 11518 12053 12066
refl 11697
law 12068
subst 12039 11697 11518 12067 12069
refl 11519
law 12071
subst 12038 11518 11697 12070 12072
subst 11701 5550 11696 12036 12073
* 11551 1
* 6116 12075
* 11702 12047
= 12076 12077
* 6162 59
* 747 1
* 625 12080
= 12079 12081
all 12082
* 4419 59
* 1086 70
= 12084 12085
all 12086
all 12087
spec 412 168 1421
spec 12088 569 12089
spec 12083 3038 12090
spec 12078 11560 12091
subst 11695 11698 11519 12074 12092
refl 11581
law 12094
subst 11694 11581 11519 12093 12095
refl 11575
law 12097
subst 11693 11519 11581 12096 12098
subst 11580 11583 11566 11691 12099
+ 11572 1
= 11573 12101
refl 11571
law 12103
subst 12102 11517 11520 1421 12104
subst 11574 11575 11566 12100 12105
+ 11553 1
* 7092 12107
+ 11572 11669
= 12108 12109
* 11541 8
+ 11542 11675
= 12111 12112
all 12113
spec 74 5551 1421
spec 12114 11561 12115
spec 12110 1 12116
subst 11569 11571 11566 12106 12117
mp 11567 11568 12118
intro 12119
mp 11559 11563 12120
intro 12121
mp 11550 1421 12122
intro 12123
gen 12124
mp 11523 11539 12125
intro 12126
dne 12127
mp 11516 1421 12128
intro 12129
gen 12130
mp 11416 11507 12131
intro 12132
dne 12133
mp 11413 1421 12134
intro 12135
gen 12136
mp 435 1421 12137
intro 12138
dne 12139
intro 12140
intro 12141
intro 12142
intro 12143
gen 12144
gen 12145
gen 12146
gen 12147
mp 458 11403 12148
intro 12149
* 3347 69
= 12151 1
* 112 83
* 112 69
* 127 12154
= 12155 1
* 112 9838
* 146 148
= 1 12158
spec 11774 70 11775
refl 408
law 12161
subst 12159 408 12157 12160 12162
= 12155 2869
= 12154 1
* 17 148
= 1 12166
= 12166 1
= 12166 70
refl 9838
law 12170
subst 12169 70 5131 10965 12171
subst 12168 11346 11209 11367 12172
subst 12167 9838 11209 12173 12171
* 17 64
= 11744 1
* 1 69
= 11753 59
refl 12177
law 12179
subst 12178 69 9545 11114 12180
* 5131 5
spec 10957 5 10958
* 70 5
= 11765 5131
refl 12184
law 12186
subst 12185 70 5131 10965 12187
= 1 11765
spec 10940 5 10970
subst 12189 12184 12175 12190 12187
subst 12176 12184 12182 12188 12191
subst 12176 12182 12177 12183 12192
subst 12176 12177 11209 12181 12193
= 12154 311
refl 83
law 12196
subst 12195 59 64 10933 12197
subst 12165 12175 11209 12194 12198
subst 12165 11209 9838 12174 12199
refl 12153
law 12201
subst 12164 83 9838 12200 12202
subst 12156 12157 408 12163 12203
spec 10234 59 10235
subst 12152 12153 408 12204 12205
gen 12206
gen 12207
gen 12208
gen 12209
mp 413 12150 12210
intro 12211
spec 395 1 1421
mp 302 12213 1421
* 168 1
* 17 10839
s 12216
= 12215 12217
imp 12218 89
all 12219
imp 12220 89
s 59
* 6 12222
= 12223 399
spec 12219 12222 1421
s 64
* 193 12226
* 1 1
* 1 12228
s 12229
= 12227 12230
subst 2823 5 193 1421 2831
* 6 5
s 12233
* 5793 12234
= 12235 1
+ 12228 12229
+ 12228 12237
+ 12228 12238
+ 1 12239
+ 1 12240
+ 1 12241
+ 51 12242
+ 51 12243
* 193 193
* 193 12245
s 12246
* 6 6
* 6 12248
s 12249
= 1 12250
= 12250 1
+ 12243 51
+ 397 398
+ 397 12254
+ 397 12255
+ 5 12256
+ 5 12257
+ 5 12258
+ 51 12259
+ 12260 51
= 12261 1
+ 12242 51
+ 51 12263
+ 12259 51
+ 51 12265
= 12266 289
= 12265 1
+ 51 12241
+ 1 12269
spec 10357 12241 10359
+ 12241 51
+ 1 12272
+ 12258 51
+ 5 12274
= 12275 8
= 12274 1
+ 51 12240
+ 1 12278
spec 10357 12240 10359
+ 12240 51
+ 1 12281
+ 12257 51
+ 5 12283
= 12284 8
= 12283 1
+ 51 12239
+ 1 12287
spec 10357 12239 10359
+ 12239 51
+ 1 12290
+ 12256 51
+ 5 12292
= 12293 8
= 12292 1
+ 51 12238
+ 12228 12296
+ 397 289
+ 397 1
+ 51 12299
= 12298 12300
+ 10839 8
+ 10839 1
+ 5 12303
= 12302 12304
all 12305
spec 34 12228 1421
spec 12306 51 12307
spec 12301 12238 12308
+ 12238 51
+ 12228 12310
+ 12255 51
+ 397 12312
= 12313 12299
= 12312 1
+ 51 12237
+ 12228 12316
spec 12301 12237 12308
+ 12237 51
+ 12228 12319
+ 12254 51
+ 397 12321
= 12322 12299
= 12321 1
+ 51 12229
+ 12228 12325
spec 12301 12229 12308
+ 12229 51
+ 12228 12328
+ 398 51
+ 397 12330
= 12331 12299
+ 398 1
+ 1 398
= 12333 12334
spec 15 12229 1421
spec 12335 51 12336
refl 12329
law 12338
subst 12332 12328 12325 12337 12339
+ 12254 1
+ 397 12333
= 12341 12342
+ 10839 5
+ 12344 1
= 12345 12302
all 12346
spec 23 12228 1421
spec 12347 12229 12348
spec 12343 51 12349
subst 12324 12329 12326 12340 12350
subst 12324 12326 12316 12327 12351
refl 12320
law 12353
subst 12323 12319 12316 12352 12354
+ 12255 1
+ 397 12341
= 12356 12357
spec 12347 12237 12348
spec 12358 51 12359
subst 12315 12320 12317 12355 12360
subst 12315 12317 12296 12318 12361
refl 12311
law 12363
subst 12314 12310 12296 12362 12364
+ 12256 1
+ 397 12356
= 12366 12367
spec 12347 12238 12348
spec 12368 51 12369
subst 12295 12311 12297 12365 12370
subst 12295 12297 12287 12309 12371
refl 12291
law 12373
subst 12294 12290 12287 12372 12374
+ 12257 1
+ 5 12366
= 12376 12377
spec 22 12239 8851
spec 12378 51 12379
subst 12286 12291 12288 12375 12380
subst 12286 12288 12278 12289 12381
refl 12282
law 12383
subst 12285 12281 12278 12382 12384
+ 12258 1
+ 5 12376
= 12386 12387
spec 22 12240 8851
spec 12388 51 12389
subst 12277 12282 12279 12385 12390
subst 12277 12279 12269 12280 12391
refl 12273
law 12393
subst 12276 12272 12269 12392 12394
+ 12259 1
+ 5 12386
= 12396 12397
spec 22 12241 8851
spec 12398 51 12399
subst 12268 12273 12270 12395 12400
subst 12268 12270 12243 12271 12401
refl 12264
law 12403
subst 12267 12263 12243 12402 12404
+ 12260 1
+ 51 12396
= 12406 12407
spec 10888 12242 10889
spec 12408 51 12409
subst 12262 12264 12244 12405 12410
s 12243
= 1 12261
+ 12243 0
s 12414
+ 12260 0
s 12416
= 12417 193
add0 12243
law 12419
refl 12415
law 12421
subst 12418 12414 12243 12420 12422
addS 12243 0
law 12424
subst 12262 12415 12412 12423 12425
refl 12253
law 12427
subst 12413 12253 12412 12426 12428
= 12250 193
= 12249 1
+ 1 12228
+ 1 12432
+ 51 12433
* 289 12434
+ 5 397
+ 5 12436
+ 51 12437
* 9066 12438
= 12439 1
+ 1 12238
+ 12434 12441
+ 5 12255
+ 12438 12443
= 12444 1
+ 12433 12441
+ 51 12446
+ 12437 12443
+ 51 12448
= 12449 289
= 12448 1
+ 12432 12441
+ 1 12452
+ 12436 12443
+ 5 12454
= 12455 8
= 12454 1
+ 12228 12441
+ 1 12458
+ 397 12443
+ 5 12460
= 12461 8
+ 397 8
+ 5 12299
= 12463 12464
spec 12306 1 12307
spec 12465 12238 12466
refl 12459
law 12468
subst 12462 12458 12240 12467 12469
+ 12436 1
= 12471 12464
spec 22 12228 8851
spec 12472 12441 12473
subst 12457 12459 12241 12470 12474
refl 12453
law 12476
subst 12456 12452 12241 12475 12477
+ 12437 1
+ 5 12471
= 12479 12480
spec 22 12432 8851
spec 12481 12441 12482
subst 12451 12453 12242 12478 12483
refl 12447
law 12485
subst 12450 12446 12242 12484 12486
+ 12438 1
+ 51 12479
= 12488 12489
spec 10888 12433 10889
spec 12490 12441 12491
subst 12445 12447 12243 12487 12492
* 51 12434
* 1 12434
+ 12494 12495
* 51 12438
* 5 12438
+ 12497 12498
= 12499 1
+ 12434 12495
+ 12438 12498
= 12502 12488
= 12498 1
* 1 12433
+ 52 12505
* 5 12437
+ 8902 12507
= 12508 1
+ 1 12505
+ 5 12507
= 12511 8
= 12507 1
* 1 12432
+ 12228 12514
* 5 12436
+ 397 12516
= 12517 12299
* 5 8
+ 397 59
= 12519 12520
spec 73 1 8955
spec 12521 12228 12522
refl 12515
law 12524
subst 12518 12514 12237 12523 12525
spec 12521 12432 12522
subst 12513 12515 12238 12526 12527
refl 12510
law 12529
subst 12512 12505 12238 12528 12530
+ 1 12507
= 12508 12532
refl 12506
law 12534
subst 12533 52 1 8963 12535
subst 12509 12510 12441 12531 12536
spec 8970 12433 8971
subst 12504 12506 12441 12537 12538
refl 12501
law 12540
subst 12503 12495 12441 12539 12541
+ 1 12498
= 12499 12543
= 12497 1
* 51 12433
+ 11013 12546
* 51 12437
+ 11013 12548
= 12549 1
+ 51 12546
+ 51 12548
= 12552 289
= 12548 1
* 51 12432
+ 55 12555
* 51 12436
+ 218 12557
= 12558 1
+ 1 12555
+ 5 12557
= 12561 8
= 12557 1
* 51 12228
+ 55 12564
* 51 397
+ 218 12566
= 12567 1
+ 1 12564
+ 5 12566
= 12570 8
spec 56 12228 1421
refl 12569
law 12573
subst 12571 12564 12228 12572 12574
+ 1 12566
= 12567 12576
refl 12565
law 12578
subst 12577 55 1 9452 12579
subst 12568 12569 12432 12575 12580
spec 10325 1 10326
spec 10324 12228 12582
subst 12563 12565 12432 12581 12583
refl 12560
law 12585
subst 12562 12555 12432 12584 12586
+ 1 12557
= 12558 12588
refl 12556
law 12590
subst 12589 55 1 9452 12591
subst 12559 12560 12433 12587 12592
spec 10324 12432 12582
subst 12554 12556 12433 12593 12594
refl 12551
law 12596
subst 12553 12546 12433 12595 12597
+ 1 12548
= 12549 12599
refl 12547
law 12601
subst 12600 11013 51 11028 12602
subst 12550 12551 12434 12598 12603
spec 11035 12433 11036
subst 12545 12547 12434 12604 12605
refl 12496
law 12607
subst 12544 12494 12434 12606 12608
subst 12500 12501 12442 12542 12609
spec 9070 1 9071
spec 9069 12434 12611
subst 12440 12496 12442 12610 12612
subst 12440 12442 12243 12493 12613
* 289 12245
* 9066 12248
= 12616 9067
= 12248 1
* 289 289
* 9066 9066
= 12620 1
+ 289 12432
spec 10887 12432 11473
* 1 289
+ 11033 12624
* 51 9066
* 5 9066
+ 12626 12627
= 12628 1
+ 289 12624
+ 9066 12627
= 12631 10886
= 12627 1
+ 52 12228
+ 8902 397
+ 1 397
= 12635 12636
refl 12634
law 12638
subst 12637 52 1 8963 12639
spec 8970 1 8971
subst 12633 12634 12432 12640 12641
refl 12630
law 12643
subst 12632 12624 12432 12642 12644
+ 1 12627
= 12628 12646
= 12626 1
+ 11013 218
= 12649 1
+ 51 55
+ 51 218
= 12652 289
refl 12651
law 12654
subst 12653 55 1 9452 12655
+ 1 218
= 12649 12657
refl 11034
law 12659
subst 12658 11013 51 11028 12660
subst 12650 12651 289 12656 12661
spec 11035 1 11036
subst 12648 11034 289 12662 12663
refl 12625
law 12665
subst 12647 11033 289 12664 12666
subst 12629 12630 12622 12645 12667
spec 9069 289 12611
subst 12621 12625 12622 12668 12669
subst 12621 12622 12434 12623 12670
* 289 193
* 9066 6
= 12673 9067
refl 12672
law 12675
subst 12674 193 289 11496 12676
* 1 6
= 12248 12678
refl 12245
law 12680
subst 12679 193 289 11496 12681
subst 12618 12672 12619 12677 12682
subst 12618 12619 12434 12671 12683
refl 12615
law 12685
subst 12617 12245 12434 12684 12686
* 1 12248
= 12249 12688
refl 12246
law 12690
subst 12689 193 289 11496 12691
subst 12431 12615 12435 12687 12692
subst 12431 12435 12243 12614 12693
refl 12247
law 12695
subst 12430 12246 12243 12694 12696
subst 12252 12412 12253 12429 12697
subst 12252 12253 12244 12411 12698
subst 12251 12247 12244 12699 12696
+ 51 289
+ 51 12432
* 12701 12702
+ 51 9066
+ 51 12436
* 12704 12705
= 12706 1
+ 1 12441
+ 51 12708
+ 12702 12709
+ 5 12443
+ 51 12711
+ 12705 12712
= 12713 1
+ 12432 12709
+ 51 12715
+ 12436 12712
+ 51 12717
= 12718 289
= 12717 1
+ 12228 12709
+ 1 12721
+ 397 12712
+ 5 12723
= 12724 8
= 12723 1
+ 12228 12708
+ 51 12727
+ 397 12711
+ 51 12729
= 12730 289
= 12729 1
spec 12465 12441 12466
subst 12732 12459 12241 12470 12733
refl 12728
law 12735
subst 12731 12727 12241 12734 12736
spec 12301 12708 12308
subst 12726 12728 12269 12737 12738
refl 12722
law 12740
subst 12725 12721 12269 12739 12741
spec 12472 12709 12473
subst 12720 12722 12270 12742 12743
subst 12720 12270 12243 12271 12744
refl 12716
law 12746
subst 12719 12715 12243 12745 12747
+ 12705 1
+ 51 12471
= 12749 12750
spec 10888 12432 10889
spec 12751 12709 12752
subst 12714 12716 12244 12748 12753
* 51 12702
* 289 12702
+ 12755 12756
* 51 12705
* 9066 12705
+ 12758 12759
= 12760 1
+ 12702 12756
+ 12705 12759
= 12763 12749
= 12759 1
+ 1 12237
+ 12702 12766
+ 5 12254
+ 12705 12768
= 12769 1
+ 12432 12766
+ 51 12771
+ 12436 12768
+ 51 12773
= 12774 289
= 12773 1
+ 12228 12766
+ 1 12777
+ 397 12768
+ 5 12779
= 12780 8
spec 12465 12237 12466
refl 12778
law 12783
subst 12781 12777 12441 12782 12784
spec 12472 12766 12473
subst 12776 12778 12708 12785 12786
refl 12772
law 12788
subst 12775 12771 12708 12787 12789
spec 12751 12766 12752
subst 12770 12772 12709 12790 12791
* 1 12702
+ 12755 12793
* 5 12705
+ 12758 12795
= 12796 1
+ 12702 12793
+ 12705 12795
= 12799 12749
= 12795 1
+ 52 12514
+ 8902 12516
= 12803 1
+ 1 12514
+ 5 12516
= 12806 8
refl 12805
law 12808
subst 12807 12514 12237 12523 12809
+ 1 12516
= 12803 12811
refl 12802
law 12813
subst 12812 52 1 8963 12814
subst 12804 12805 12766 12810 12815
spec 8970 12432 8971
subst 12801 12802 12766 12816 12817
refl 12798
law 12819
subst 12800 12793 12766 12818 12820
+ 1 12795
= 12796 12822
= 12758 1
+ 11013 12555
+ 11013 12557
= 12826 1
+ 51 12555
+ 51 12557
= 12829 289
refl 12828
law 12831
subst 12830 12555 12432 12584 12832
= 12826 12588
refl 12825
law 12835
subst 12834 11013 51 11028 12836
subst 12827 12828 12702 12833 12837
spec 11035 12432 11036
subst 12824 12825 12702 12838 12839
refl 12794
law 12841
subst 12823 12755 12702 12840 12842
subst 12797 12798 12767 12821 12843
spec 9069 12702 12611
subst 12765 12794 12767 12844 12845
subst 12765 12767 12709 12792 12846
refl 12762
law 12848
subst 12764 12756 12709 12847 12849
+ 1 12759
= 12760 12851
refl 12757
law 12853
subst 12852 12755 12702 12840 12854
subst 12761 12762 12710 12850 12855
* 12704 1
+ 55 9067
= 12857 12858
spec 9070 289 9071
spec 12859 12702 12860
subst 12707 12757 12710 12856 12861
subst 12707 12710 12244 12754 12862
* 193 1
s 12864
* 12701 12865
* 12704 12234
= 12867 12857
= 12234 1
+ 12432 51
+ 12436 51
= 12871 1
+ 51 12228
+ 1 12873
spec 10357 12228 10359
+ 12228 51
+ 1 12876
+ 397 51
+ 5 12878
= 12879 8
= 12299 12636
spec 15 12228 1421
spec 12881 51 12882
refl 12877
law 12884
subst 12880 12876 12873 12883 12885
spec 12472 51 12473
subst 12872 12877 12874 12886 12887
subst 12872 12874 12702 12875 12888
s 12432
= 1 12871
+ 12432 0
s 12892
+ 12436 0
s 12894
= 12895 193
add0 12432
law 12897
refl 12893
law 12899
subst 12896 12892 12432 12898 12900
addS 12432 0
law 12902
subst 12872 12893 12890 12901 12903
refl 12870
law 12905
subst 12891 12870 12890 12904 12906
= 12234 193
= 12233 1
* 289 1
* 9066 5
= 12911 1
+ 55 12228
+ 218 397
= 12914 12636
refl 12913
law 12916
subst 12915 55 1 9452 12917
spec 9069 1 12611
subst 12912 12913 12432 12918 12919
= 12233 64
refl 12864
law 12922
subst 12921 193 289 11496 12923
subst 12909 12910 12432 12920 12924
refl 12865
law 12926
subst 12908 12864 12432 12925 12927
subst 12869 12890 12870 12907 12928
subst 12869 12870 12702 12889 12929
refl 12866
law 12931
subst 12868 12865 12702 12930 12932
* 1 12234
= 12235 12934
s 193
= 5793 1
+ 289 51
+ 9066 51
= 12939 1
+ 51 11477
+ 51 11448
= 12942 289
refl 12941
law 12944
subst 12943 11477 289 11479 12945
spec 10887 51 11473
subst 12940 12941 12701 12946 12947
s 289
= 1 12939
+ 289 0
s 12951
+ 9066 0
s 12953
= 12954 193
add0 289
law 12956
refl 12952
law 12958
subst 12955 12951 289 12957 12959
addS 289 0
law 12961
subst 12940 12952 12949 12960 12962
refl 12938
law 12964
subst 12950 12938 12949 12963 12965
= 5793 193
refl 12936
law 12968
subst 12967 193 289 11496 12969
subst 12937 12949 12938 12966 12970
subst 12937 12938 12701 12948 12971
* 12936 12865
refl 12973
law 12974
subst 12935 12936 12701 12972 12975
subst 12236 12866 12703 12933 12976
subst 12236 12703 12244 12863 12977
subst 12236 12244 12247 12700 12978
subst 12231 193 5 12232 12979
mp 12224 12225 12980
intro 12981
mp 12221 1421 12982
intro 12983
gen 12984
mp 196 12214 12985
intro 12986
dne 12987
intro 12988
gen 12989
mp 405 12212 12990
intro 12991
spec 198 1 1421
mp 302 2681 1421
mp 2677 12994 2694
intro 12995
mp 192 12993 12996
intro 12997
gen 12998
mp 396 12992 12999
intro 13000
imp 383 89
all 13002
= 7485 17
imp 13004 89
all 13005
imp 13006 89
imp 13007 89
imp 673 13008
imp 13009 89
imp 13010 89
all 13011
imp 13012 89
* 193 5
spec 373 13014 1421
spec 13013 17 13015
imp 681 89
all 13017
imp 13018 89
spec 13017 1 1421
imp 7492 681
* 438 1
+ 13022 5
= 13023 569
imp 13024 89
all 13025
imp 13026 89
imp 13027 89
imp 5265 13028
imp 13029 89
imp 13030 5274
all 13031
= 376 576
imp 13033 89
all 13034
imp 13035 89
imp 13036 89
imp 242 13037
imp 13038 89
= 576 244
imp 13040 89
all 13041
imp 13042 89
imp 13043 89
imp 242 13044
imp 13045 89
imp 13039 13046
all 13047
all 13048
spec 387 112 1421
spec 13049 17 13050
spec 13032 5 13051
spec 13021 1 13052
mp 383 13053 1421
mp 251 13020 13054
intro 13055
mp 13019 1421 13056
intro 13057
gen 13058
mp 13003 13016 13059
intro 13060
dne 13061
gen 13062
gen 13063
gen 13064
mp 394 13001 13065
intro 13066
mp 382 1421 7631
intro 13068
dne 13069
mp 242 1421 13070
mp 380 1421 1421
intro 13072
intro 13073
mp 382 1421 13074
intro 13075
dne 13076
spec 521 1 1421
= 252 1
= 1 7644
subst 13080 376 127 1421 7655
subst 13079 376 244 7656 13081
mp 245 13078 13082
intro 13083
mp 523 1421 13084
intro 13085
gen 13086
mp 379 13077 13087
intro 13088
dne 13089
mp 248 13071 13090
intro 13091
intro 13092
gen 13093
gen 13094
gen 13095
gen 13096
mp 388 13067 13097
intro 13098
= 362 168
imp 13100 89
all 13101
imp 13102 89
imp 13103 89
imp 360 13104
imp 13105 89
imp 13106 89
all 13107
imp 13108 89
imp 372 13109
all 13110
= 7 168
imp 13112 89
all 13113
imp 13114 89
+ 12215 5
= 13116 0
imp 13117 89
all 13118
imp 13119 89
imp 13120 89
imp 13115 13121
imp 13122 89
imp 13123 89
all 13124
imp 13125 89
ind 372
+ 58 0
= 13128 0
imp 13129 89
all 13130
imp 13131 89
imp 13132 89
imp 293 13133
imp 13134 89
spec 13124 0 1421
mp 293 1421 11418
* 193 0
+ 13138 0
= 13139 0
spec 13130 0 1421
* 6 0
+ 13142 0
= 13143 1
mul0 193
law 13145
add0 13138
law 13147
subst 13144 13138 0 13146 13148
mp 13140 13141 13149
intro 13150
mp 13132 13137 13151
intro 13152
mp 13135 13136 13153
intro 13154
mp 13126 13127 13155
+ 628 5
= 13157 356
imp 13158 89
all 13159
imp 13160 89
imp 13161 89
imp 10515 13162
imp 13163 89
imp 13164 89
all 13165
imp 13166 89
mp 366 1421 1421
intro 13168
intro 13169
mp 368 1421 13170
intro 13171
dne 13172
+ 7693 5
= 13174 618
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 10602 13179
imp 13180 89
imp 13181 89
all 13182
imp 13183 89
= 6 356
imp 13185 89
= 5489 618
imp 13187 89
all 13188
imp 13189 89
+ 628 168
= 13191 356
imp 13192 89
all 13193
imp 13194 89
imp 13195 89
imp 13190 13196
imp 13197 89
spec 13182 6 1421
imp 11447 89
= 5494 5
imp 13201 89
all 13202
imp 13203 89
imp 13200 13204
imp 1823 13205
spec 210 6 1421
spec 13206 356 13207
mp 6816 13208 1421
mp 13186 13209 1421
mp 13190 1421 13210
+ 361 6
= 13212 168
spec 13193 1 1421
+ 625 168
= 13215 1
s 362
s 7677
= 13218 193
refl 13217
law 13220
subst 13219 362 17 1421 13221
addS 361 5
law 13223
subst 13216 13217 168 13222 13224
mp 13213 13214 13225
intro 13226
mp 13195 13211 13227
intro 13228
mp 13198 13199 13229
intro 13230
mp 13184 1421 13231
intro 13232
+ 628 0
= 13234 356
imp 13235 89
all 13236
imp 13237 89
imp 13238 89
imp 8427 13239
imp 13240 89
spec 13182 0 1421
spec 293 112 1421
mp 8427 1421 13243
* 356 193
+ 13245 0
= 13246 168
spec 13236 193 1421
+ 8116 0
= 13249 1
+ 361 356
= 7961 1
+ 64 1
+ 64 168
= 13253 13254
= 1 618
subst 2336 6 356 1421 2338
refl 356
law 13258
subst 13256 356 6 13257 13259
+ 58 6
refl 13261
law 13262
subst 13255 6 356 13260 13263
subst 13252 13212 168 13225 13264
mulS 356 1
law 13266
add0 13245
law 13268
subst 13250 13245 13251 13267 13269
subst 13250 13251 168 13265 13270
mp 13247 13248 13271
intro 13272
mp 13238 13244 13273
intro 13274
mp 13241 13242 13275
intro 13276
mp 13184 1421 13277
intro 13278
mp 13186 13233 13279
intro 13280
dne 13281
mp 13184 1421 13282
intro 13283
gen 13284
mp 365 13173 13285
intro 13286
dne 13287
intro 13288
mp 368 1421 7851
intro 13290
dne 13291
mp 360 13289 13292
mp 13167 1421 13293
intro 13294
gen 13295
mp 371 1421 13296
intro 13297
dne 13298
intro 13299
gen 13300
mp 13111 13156 13301
gen 13302
mp 374 13099 13303
intro 13304
= 8 356
imp 13306 89
all 13307
imp 13308 89
imp 13309 341
imp 302 13310
all 13311
imp 13312 345
imp 13313 89
imp 13314 89
imp 302 13315
imp 13316 89
imp 13317 89
all 13318
imp 13319 89
imp 353 13320
all 13321
= 8 0
imp 13323 89
all 13324
imp 13325 89
imp 13326 341
imp 302 13327
all 13328
imp 13329 200
imp 13330 89
imp 13331 89
imp 302 13332
imp 13333 89
imp 13334 89
all 13335
imp 13336 89
ind 353
= 59 168
imp 13339 89
all 13340
imp 13341 89
imp 13326 13342
imp 302 13343
all 13344
imp 102 89
imp 13345 13346
imp 13347 89
imp 13348 89
imp 293 13349
imp 13350 89
spec 13335 193 1421
= 289 0
imp 13353 89
all 13354
imp 13355 89
spec 181 0 1421
spec 2321 1 2322
spec 2320 0 13358
mp 302 13359 1421
mp 13326 13360 1421
mp 13356 13357 13361
intro 13362
dne 13363
intro 13364
intro 13365
gen 13366
mp 13345 1421 13367
mp 102 13368 7467
intro 13369
mp 13348 13137 13370
intro 13371
mp 13351 13352 13372
intro 13373
mp 13337 13338 13374
= 8 618
imp 13376 89
all 13377
imp 13378 89
imp 13379 341
imp 302 13380
all 13381
imp 692 89
imp 13382 13383
imp 13384 89
imp 13385 89
imp 302 13386
imp 13387 89
imp 13388 89
all 13389
imp 13390 89
* 5 168
= 289 13392
imp 13393 89
all 13394
imp 13395 89
* 17 356
= 59 13397
imp 13398 89
all 13399
imp 13400 89
imp 13309 13401
imp 302 13402
all 13403
= 113 13392
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13404 13409
imp 13410 89
imp 13411 89
imp 13396 13412
imp 13413 89
spec 13389 12678 1421
= 289 168
imp 13416 89
all 13417
imp 13418 89
spec 308 6 2833
mp 302 13420 1421
spec 293 5 1421
mp 13419 13421 13422
mp 13396 1421 13423
imp 2336 89
= 70 112
imp 13426 89
all 13427
imp 13428 89
= 70 148
imp 13430 89
all 13431
imp 13432 89
imp 13429 13433
spec 322 1 1421
spec 321 5 13435
spec 13434 168 13436
imp 421 473
imp 302 13438
spec 13439 1 1421
mp 302 13440 1421
spec 324 17 10721
spec 209 168 8209
mp 13309 13443 1421
mp 13425 13444 1421
mp 360 13442 13445
mp 337 13441 13446
mp 341 13437 13447
mp 13401 1421 13448
intro 13449
= 64 13392
spec 13399 5 1421
= 5131 13397
subst 2691 1 168 1421 2693
* 1 356
= 361 13455
spec 66 168 1421
spec 13456 5 13457
subst 13453 168 1 13454 13458
mp 13451 13452 13459
intro 13460
mp 13401 1421 13461
intro 13462
mp 13425 13450 13463
intro 13464
dne 13465
intro 13466
intro 13467
gen 13468
mp 13404 1421 13469
= 8 13392
imp 13471 89
all 13472
imp 13473 89
spec 5028 1 5029
spec 8368 12678 13475
mp 121 13476 1421
spec 332 1 1421
spec 331 6 13478
mp 13419 13479 13422
mp 13474 13477 13480
mp 13408 13470 13481
intro 13482
mp 13411 13424 13483
intro 13484
mp 13414 13415 13485
intro 13486
intro 13487
mp 121 1421 1421
intro 13489
intro 13490
mp 346 1421 13491
intro 13492
dne 13493
mp 121 13488 13494
intro 13495
mp 344 1421 1421
intro 13497
intro 13498
mp 346 1421 13499
intro 13500
dne 13501
mp 344 13496 13502
intro 13503
mp 347 1421 1421
intro 13505
intro 13506
mp 349 1421 13507
intro 13508
dne 13509
mp 347 13504 13510
intro 13511
mp 349 1421 6773
intro 13513
dne 13514
mp 302 13512 13515
intro 13516
mp 350 13517 1421
mp 13391 1421 13518
intro 13519
gen 13520
mp 352 1421 13521
intro 13522
dne 13523
intro 13524
gen 13525
mp 13322 13375 13526
gen 13527
mp 355 13305 13528
intro 13529
+ 8905 1
= 13531 69
imp 13532 89
all 13533
imp 13534 89
= 25 8905
imp 13536 89
all 13537
imp 13538 89
= 113 9726
imp 13540 89
all 13541
imp 13542 89
+ 9726 1
= 13544 5
imp 13545 89
all 13546
imp 13547 89
imp 13548 121
imp 13543 13549
spec 8369 8902 8370
spec 13550 59 13551
= 5 8902
spec 8216 8902 8217
= 1 8905
refl 8902
law 13556
subst 13555 8902 5 3440 13557
mp 13553 13554 13558
mp 13539 13552 13559
= 13544 148
imp 13561 89
all 13562
imp 13563 89
imp 302 13564
imp 10537 13565
= 147 2971
imp 13567 89
all 13568
imp 13569 89
imp 108 13570
imp 8419 13571
all 13572
* 252 17
+ 13574 1
= 13575 148
imp 13576 89
all 13577
imp 13578 89
imp 108 13579
imp 2085 13580
all 13581
all 13582
spec 157 5 1421
spec 13583 5 13584
spec 13573 51 13585
spec 13566 1 13586
mp 6808 13587 6810
mp 302 13588 1421
mp 13535 13560 13589
intro 13590
gen 13591
gen 13592
mp 333 13530 13593
intro 13594
+ 3738 1
= 13596 11448
imp 13597 89
all 13598
imp 13599 89
= 3793 18
imp 13601 89
all 13602
imp 13603 89
imp 13604 1636
all 13605
spec 166 5 1421
spec 13606 1 13607
spec 164 51 13608
= 169 11448
imp 13610 89
all 13611
imp 13612 89
= 13596 168
imp 13614 89
all 13615
imp 13616 89
+ 3743 1
= 13618 356
imp 13619 89
all 13620
imp 13621 89
= 13618 5
imp 13623 89
all 13624
imp 13625 89
imp 1823 13626
imp 13622 13627
+ 3780 1
= 13629 17
imp 13630 89
all 13631
imp 13632 89
= 13629 5
imp 13634 89
all 13635
imp 13636 89
imp 108 13637
imp 13633 13638
all 13639
spec 125 11448 1421
spec 13640 6 13641
spec 13628 11477 13642
= 11448 6
imp 11451 13626
spec 110 11448 1421
spec 13645 6 13646
subst 2336 6 9066 11466 2338
subst 11451 9066 6 13648 11449
mp 13644 13647 13649
mp 13617 13643 13650
= 7 11448
imp 13652 89
all 13653
imp 13654 89
= 722 168
imp 13656 89
all 13657
imp 13658 89
imp 186 1823
imp 13659 13660
spec 2432 193 2433
spec 13661 11477 13662
mp 173 13663 1421
= 193 11477
imp 11476 186
spec 110 193 1421
spec 13666 11477 13667
subst 11480 11477 289 11479 11494
subst 11476 289 11477 13669 11496
mp 13665 13668 13670
mp 13655 13664 13671
mp 13613 13651 13672
mp 13600 13609 13673
intro 13674
gen 13675
gen 13676
mp 326 13595 13677
intro 13678
= 2869 406
imp 13680 89
all 13681
imp 13682 89
* 112 64
= 13684 69
spec 13681 64 1421
* 127 9545
= 13687 1
* 311 5
* 2971 17
= 13690 5131
refl 13689
law 13692
subst 13691 311 17 1421 13693
= 1 13690
spec 3654 5 3661
subst 13695 13689 13684 13696 13693
subst 13688 13689 69 13694 13697
mp 13685 13686 13698
intro 13699
mp 13683 1421 13700
intro 13701
gen 13702
mp 314 1421 13703
intro 13704
dne 13705
intro 13706
gen 13707
gen 13708
gen 13709
mp 323 13679 13710
intro 13711
+ 11013 1
= 13713 69
imp 13714 89
all 13715
imp 13716 89
= 289 11013
imp 13718 89
all 13719
imp 13720 89
= 13713 5
imp 13722 89
all 13723
imp 13724 89
imp 13725 302
imp 13721 13726
spec 2321 11013 2322
spec 13727 59 13728
= 51 11013
= 51 1
imp 13731 302
spec 110 51 1421
spec 13732 11013 13733
= 1 11013
refl 11013
law 13736
subst 13735 11013 51 11028 13737
mp 13730 13734 13738
mp 13721 13729 13739
= 13713 148
imp 13741 89
all 13742
imp 13743 89
imp 302 13744
imp 550 13745
= 8438 2971
imp 13747 89
all 13748
imp 13749 89
imp 108 13750
imp 417 13751
all 13752
spec 8453 5 8454
spec 13753 51 13754
spec 13746 1 13755
mp 298 13756 1421
mp 302 13757 1421
mp 13717 13740 13758
intro 13759
intro 13760
gen 13761
gen 13762
mp 310 13712 13763
intro 13764
imp 97 293
spec 175 0 1421
spec 13766 1 13767
mp 97 13768 5043
gen 13769
mp 294 13765 13770
intro 13771
= 51 225
imp 13773 89
all 13774
imp 13775 89
imp 13776 89
imp 223 13777
imp 13778 89
= 51 244
imp 13780 89
all 13781
imp 13782 89
imp 13783 89
imp 242 13784
imp 13785 89
s 3637
+ 13787 1
= 13788 258
imp 13789 89
all 13790
imp 13791 89
+ 263 3637
= 51 13793
imp 13794 89
all 13795
imp 13796 89
imp 13797 89
imp 13792 13798
imp 13799 89
imp 13786 13800
imp 236 13801
all 13802
all 13803
imp 13779 89
imp 13804 13805
imp 13806 89
imp 13807 89
imp 13779 13808
imp 13809 89
imp 13810 89
all 13811
imp 13812 89
spec 285 51 1421
s 11013
= 217 13815
imp 13816 89
all 13817
imp 13818 89
* 1 13815
+ 13820 51
= 51 13821
imp 13822 89
all 13823
imp 13824 89
imp 13825 89
imp 13819 13826
imp 13827 89
* 168 51
s 13829
= 7 13830
imp 13831 89
all 13832
imp 13833 89
* 1 13830
+ 13835 5
= 51 13836
imp 13837 89
all 13838
imp 13839 89
imp 13840 89
imp 13834 13841
imp 13842 89
s 9521
+ 13844 1
* 256 51
s 13846
= 13845 13847
imp 13848 89
all 13849
imp 13850 89
* 1 13847
+ 13852 9521
= 51 13853
imp 13854 89
all 13855
imp 13856 89
imp 13857 89
imp 13851 13858
imp 13859 89
imp 13843 13860
imp 236 13861
all 13862
all 13863
imp 13828 89
imp 13864 13865
imp 13866 89
imp 13867 89
imp 13828 13868
imp 13869 89
spec 13811 51 1421
+ 216 0
= 13872 13815
spec 13817 0 1421
= 13872 1
+ 51 51
= 1 13815
= 13815 1
= 1 13876
= 13876 1
+ 51 0
s 13881
= 13882 193
add0 51
law 13884
refl 13882
law 13886
subst 13883 13881 51 13885 13887
addS 51 0
law 13889
subst 13880 13882 216 13888 13890
refl 13876
law 13892
subst 13879 13876 216 13891 13893
= 13815 193
refl 13815
law 13896
subst 13895 11013 51 11028 13897
subst 13878 216 13876 13894 13898
subst 13877 13815 13876 13899 13897
+ 13876 0
add0 13876
law 13902
= 13872 11482
refl 13872
law 13905
subst 13904 216 13876 13894 13906
subst 13875 13901 13876 13903 13907
subst 13875 13876 13815 13900 13908
mp 13873 13874 13909
intro 13910
mp 13819 1421 13911
* 0 13815
+ 13913 51
= 51 13914
spec 13823 0 1421
= 1 13914
= 13914 1
+ 0 51
spec 3 51 1421
= 13914 11477
= 13913 1
* 0 13876
spec 49 13876 1421
= 13913 48
refl 13913
law 13926
subst 13925 13815 13876 13899 13927
subst 13922 13923 0 13924 13928
refl 13914
law 13930
subst 13921 13913 0 13929 13931
subst 13918 13919 51 13920 13932
subst 13917 13914 51 13933 13931
mp 13915 13916 13934
intro 13935
mp 13825 13912 13936
intro 13937
mp 13828 1421 13938
mp 13864 1421 6866
mp 13828 13940 13938
intro 13941
mp 13867 13939 13942
intro 13943
mp 13870 13871 13944
intro 13945
mp 13813 13814 13946
intro 13947
gen 13948
mp 288 13772 13949
intro 13950
spec 2432 1 2433
spec 1836 5 13952
spec 5778 1 5779
mp 108 13954 1421
mp 187 13955 1421
mp 186 13953 13956
mp 204 13957 1421
mp 2422 2423 13958
intro 13959
dne 13960
intro 13961
intro 13962
gen 13963
gen 13964
mp 215 13951 13965
intro 13966
mp 192 12993 1421
= 619 112
imp 13969 89
all 13970
imp 13971 89
spec 13970 1 1421
+ 618 5
= 13974 1
= 1 133
refl 135
law 13977
subst 13976 135 17 1421 13978
subst 2437 17 135 13979 2449
= 13974 128
+ 51 3739
+ 112 193
+ 127 6
= 1 13984
= 13984 1
+ 127 9066
= 13987 1
+ 51 3792
= 13989 289
spec 9296 1 9297
refl 3771
law 13992
subst 13990 113 3739 13991 13993
+ 127 289
+ 51 128
= 13995 13996
spec 9308 51 9309
spec 13997 1 13998
subst 13988 3771 13982 13994 13999
= 13984 128
refl 13983
law 14002
subst 14001 193 289 11496 14003
subst 13986 3770 13982 14000 14004
subst 13985 13983 13982 14005 14003
+ 3712 1
+ 3768 5
= 14008 1
+ 3768 1
= 14010 13996
spec 10888 112 10889
spec 14011 1 14012
subst 14009 3771 13982 13994 14013
= 13974 13
refl 722
law 14016
subst 14015 356 3712 9900 14017
subst 13975 14007 13982 14014 14018
subst 13975 13982 13983 14006 14019
subst 13981 193 5 12232 14020
subst 13975 135 17 13980 14021
mp 1831 13973 14022
intro 14023
mp 13972 1421 14024
intro 14025
gen 14026
mp 196 13968 14027
intro 14028
dne 14029
mp 1834 1421 14030
intro 14031
= 112 113
subst 14033 0 1 2694 3479
subst 4896 25 5 1421 14034
mp 37 1421 14035
intro 14036
dne 14037
mp 1834 1421 14038
intro 14039
mp 192 14032 14040
intro 14041
dne 14042
mp 1834 1421 14043
intro 14044
gen 14045
mp 107 1421 14046
intro 14047
dne 14048
intro 14049
intro 14050
gen 14051
gen 14052
mp 211 13967 14053
intro 14054
= 8 168
imp 14056 89
all 14057
imp 14058 89
imp 894 14059
all 14060
imp 206 14061
all 14062
imp 97 89
imp 14064 13326
all 14065
ind 206
mp 97 1421 5043
intro 14068
dne 14069
intro 14070
gen 14071
mp 14066 14067 14072
= 25 356
imp 14074 89
all 14075
imp 14076 89
spec 175 1 1421
spec 174 17 14078
imp 13383 421
spec 14080 1 1421
mp 121 2046 1421
subst 2022 193 5 12232 14082
mp 1834 1421 14083
intro 14084
mp 345 14081 14085
mp 337 14079 14086
subst 13379 193 5 12232 14087
mp 14077 1421 14088
intro 14089
gen 14090
mp 196 13968 14091
intro 14092
dne 14093
mp 14059 1421 14094
intro 14095
spec 97 6 1421
subst 13309 0 1 2694 14097
mp 14059 1421 14098
intro 14099
mp 192 14096 14100
intro 14101
dne 14102
intro 14103
gen 14104
intro 14105
gen 14106
mp 14063 14073 14107
mp 207 14055 14108
intro 14109
= 193 0
imp 14111 89
= 6 193
imp 14113 89
all 14114
imp 14115 89
imp 14112 14116
imp 198 14117
all 14118
= 0 0
imp 14120 89
= 0 193
imp 14122 89
all 14123
imp 14124 89
imp 14121 14125
ind 198
mp 14120 1421 5046
intro 14128
dne 14129
intro 14130
mp 14126 14127 14131
= 193 193
spec 14114 1 1421
refl 193
law 14135
mp 14133 14134 14136
intro 14137
intro 14138
intro 14139
gen 14140
mp 14119 14132 14141
mp 199 14110 14142
intro 14143
mp 186 13953 1421
spec 110 1 1421
spec 109 5 14146
subst 2823 5 1 1421 2831
mp 2691 14147 14148
mp 204 14145 14149
mp 2422 2423 14150
intro 14151
intro 14152
gen 14153
gen 14154
mp 190 14144 14155
intro 14156
nz 1
law 14158
+ 5 193
= 14160 11452
+ 1 6
= 14162 11482
= 6 0
imp 14163 14164
+ 1 168
= 14166 13
= 168 5
imp 14167 14168
all 14169
spec 46 193 1421
spec 14170 0 14171
spec 14165 5 14172
+ 17 6
= 14174 1
= 1 3472
refl 11452
law 14177
subst 14176 11452 5 11456 14178
subst 11432 5 11452 14179 1421
+ 17 9066
= 14181 1
+ 17 289
= 14183 11441
spec 9150 51 9151
spec 14184 1 14185
subst 14182 10356 11429 11439 14186
= 14174 25
refl 14160
law 14189
subst 14188 193 289 11496 14190
subst 14175 10355 11429 14187 14191
subst 14175 11429 7 11471 14192
subst 14175 7 11452 14180 14193
mp 14161 14173 14194
mp 14111 14159 14195
mp 89 1421 14196
intro 14197
gen 14198
mp 179 1421 14199
intro 14200
dne 14201
intro 14202
gen 14203
mp 182 14157 14204
intro 14205
spec 13657 1 1421
+ 356 5
= 14208 193
= 1 135
refl 25
law 14211
subst 14210 25 5 1421 14212
subst 2823 5 25 14213 2831
= 14208 1
+ 51 42
s 25
s 135
= 1 14218
= 14218 1
+ 42 51
+ 5 112
+ 14222 51
= 14223 1
+ 1 3710
spec 10357 17 10359
+ 1 3738
+ 5 3743
= 14228 8
refl 14227
law 14230
subst 14229 3738 3710 3742 14231
+ 14222 1
= 14233 9148
spec 22 17 8851
spec 14234 51 14235
subst 14224 14227 14225 14232 14236
subst 14224 14225 14216 14226 14237
s 42
= 1 14223
+ 42 0
s 14241
+ 14222 0
s 14243
= 14244 193
add0 42
law 14246
refl 14242
law 14248
subst 14245 14241 42 14247 14249
addS 42 0
law 14251
subst 14224 14242 14239 14250 14252
refl 14221
law 14254
subst 14240 14221 14239 14253 14255
= 14218 193
spec 3740 1 3741
refl 14217
law 14259
subst 14257 25 42 14258 14260
subst 14220 14239 14221 14256 14261
subst 14220 14221 14216 14238 14262
subst 14219 14217 14216 14263 14260
+ 3712 5
= 14265 1
+ 51 135
= 14267 289
refl 11441
law 14269
subst 14268 25 42 14258 14270
= 14007 3771
spec 10888 17 10889
spec 14272 1 14273
subst 14266 11441 14216 14271 14274
= 14208 13
refl 169
law 14277
subst 14276 168 3710 3758 14278
subst 14215 11440 14216 14275 14279
subst 14215 14216 14217 14264 14280
subst 14209 25 5 14214 14281
mp 170 14207 14282
intro 14283
mp 13659 1421 14284
intro 14285
gen 14286
mp 107 1421 14287
intro 14288
dne 14289
intro 14290
gen 14291
gen 14292
mp 176 14206 14293
intro 14294
spec 130 1 1421
+ 113 5
= 14297 18
= 3793 113
= 3792 112
imp 14299 14300
= 6328 8
= 6327 5
imp 14302 14303
all 14304
spec 40 113 1421
spec 14305 17 14306
spec 14301 5 14307
+ 3792 17
= 14309 1
+ 1 14222
+ 133 5
= 1 14312
= 14312 1
+ 3705 5
= 14315 1
+ 5 3739
spec 32 112 9166
+ 17 3792
= 14319 25
refl 9148
law 14321
subst 14320 113 3739 13991 14322
+ 3705 1
+ 17 128
= 14324 14325
spec 8808 112 8809
spec 14326 1 14327
subst 14316 9148 14317 14323 14328
subst 14316 14317 14311 14318 14329
= 14312 13
spec 9296 5 9297
refl 159
law 14333
subst 14331 135 14222 14332 14334
subst 14314 14233 14311 14330 14335
subst 14313 159 14311 14336 14334
+ 3739 5
+ 5 127
+ 14339 17
= 14340 1
+ 1 135
+ 5 133
= 14343 8
refl 14342
law 14345
subst 14344 135 14222 14332 14346
+ 14339 1
= 14348 3774
spec 22 112 8851
spec 14349 5 14350
subst 14341 14342 14311 14347 14351
= 14309 42
refl 14297
law 14354
subst 14353 113 3739 13991 14355
subst 14310 14338 14311 14352 14356
subst 14310 14311 159 14337 14357
subst 14310 159 18 1421 14358
mp 14298 14308 14359
mp 114 14296 14360
intro 14361
mp 132 1421 14362
intro 14363
gen 14364
mp 162 1421 14365
intro 14366
dne 14367
intro 14368
gen 14369
gen 14370
gen 14371
mp 167 14295 14372
intro 14373
+ 1163 1
= 14375 146
imp 14376 89
all 14377
imp 14378 89
+ 3555 1
= 14380 1163
imp 14381 89
all 14382
imp 14383 89
+ 9521 2869
+ 1163 14385
= 14386 146
spec 14382 14385 1421
+ 5300 64
+ 3555 14389
= 14390 1113
= 1 8695
refl 532
law 14393
subst 14392 532 127 1421 14394
subst 7646 127 532 14395 7648
* 8695 5
+ 5300 14397
+ 3555 14398
* 8695 1
= 14399 14400
= 1 3792
refl 113
law 14403
subst 14402 113 17 1421 14404
subst 2437 17 113 14405 2449
= 14399 1
+ 9521 854
+ 2809 14408
+ 64 14409
* 532 113
* 8695 3792
= 1 14412
= 14412 1
+ 5 252
* 14415 3739
+ 17 569
* 14417 14339
= 14418 1
+ 64 9521
+ 2809 854
+ 14420 14421
+ 9545 5300
+ 992 5208
+ 14423 14424
= 14425 1
+ 9521 14421
+ 64 14427
+ 5300 14424
+ 9545 14429
= 14430 9563
+ 5300 8778
+ 992 10873
= 14432 14433
spec 11903 2809 11904
spec 14434 854 14435
refl 14428
law 14437
subst 14431 14427 14409 14436 14438
+ 14423 1
+ 9545 10873
= 14440 14441
spec 9673 9521 9674
spec 14442 14421 14443
subst 14426 14428 14410 14439 14444
* 5 3739
* 252 3739
+ 14446 14447
* 17 14339
* 569 14339
+ 14449 14450
= 14451 1
+ 14420 14447
+ 14423 14450
= 14454 14440
= 14450 1
+ 2874 1163
+ 9373 3555
= 14458 1
+ 2809 1163
+ 992 3555
= 14461 8778
spec 9380 112 9381
refl 14460
law 14464
subst 14462 1163 854 14463 14465
+ 1 3555
= 14458 14467
refl 14457
law 14469
subst 14468 2874 2809 9382 14470
subst 14459 14460 14421 14466 14471
* 569 8
+ 9373 9379
= 14473 14474
* 576 8
* 576 5
+ 14477 12047
= 14476 14478
all 14479
spec 74 252 1421
spec 14480 1 14481
spec 14475 112 14482
subst 14456 14457 14421 14472 14483
refl 14453
law 14485
subst 14455 14447 14421 14484 14486
+ 1 14450
= 14451 14488
= 14449 1
+ 59 9521
+ 69 5300
= 14492 11740
refl 14491
law 14494
subst 14493 59 64 10933 14495
spec 8919 1 8920
spec 72 112 14497
subst 14490 14491 14420 14496 14498
refl 14448
law 14500
subst 14489 14446 14420 14499 14501
subst 14452 14453 14422 14487 14502
* 14417 1
+ 70 9379
= 14504 14505
* 135 1
+ 311 59
= 14507 14508
all 14509
spec 80 5 1421
spec 14510 252 14511
spec 14506 3739 14512
subst 14419 14448 14422 14503 14513
subst 14419 14422 14410 14445 14514
* 14415 113
* 14417 3792
= 14517 14504
refl 14516
law 14519
subst 14518 113 3739 13991 14520
* 1 3792
= 14412 14522
spec 9011 5 9012
refl 14411
law 14525
subst 14523 532 14415 14524 14526
subst 14414 14516 14416 14521 14527
subst 14414 14416 14410 14515 14528
subst 14413 14411 14410 14529 14526
+ 2809 9521
+ 64 14531
+ 854 14532
+ 992 5300
+ 9545 14534
+ 5208 14535
= 14536 1
+ 854 14531
+ 64 14538
+ 5208 14534
+ 9545 14540
= 14541 9563
= 14540 1
+ 854 9521
+ 2809 14544
+ 5208 5300
+ 992 14546
= 14547 8778
+ 5208 1
+ 1 5208
= 14549 14550
spec 15 854 1421
spec 14551 9521 14552
refl 14545
law 14554
subst 14548 14544 14408 14553 14555
+ 5208 8778
+ 992 14549
= 14557 14558
+ 5235 8
+ 5235 1
+ 5 14561
= 14560 14562
all 14563
spec 34 854 1421
spec 14564 2809 14565
spec 14559 9521 14566
subst 14543 14545 14409 14556 14567
refl 14539
law 14569
subst 14542 14538 14409 14568 14570
+ 5208 9563
+ 9545 14549
= 14572 14573
spec 14564 64 14565
spec 14574 14531 14575
subst 14537 14539 14410 14571 14576
* 532 1
+ 9521 14578
+ 854 14579
+ 5208 14398
= 14581 14549
= 14398 1
+ 64 2809
+ 9521 14584
+ 9545 992
+ 5300 14586
= 14587 1
+ 9521 2809
+ 64 14589
+ 5300 992
+ 9545 14591
= 14592 9563
spec 11741 2809 11742
refl 14590
law 14595
subst 14593 14589 14531 14594 14596
+ 5300 9563
= 14598 14441
spec 11903 64 11904
spec 14599 2809 14600
subst 14588 14590 14532 14597 14601
= 14398 10873
= 14397 1
* 14415 1
* 14417 5
= 14606 1
+ 59 2874
+ 69 9373
= 14609 1
+ 64 2874
+ 9545 9373
= 14612 9563
refl 14611
law 14614
subst 14613 2874 2809 9382 14615
= 14609 9386
refl 14608
law 14618
subst 14617 59 64 10933 14619
subst 14610 14611 14584 14616 14620
spec 14506 1 14512
subst 14607 14608 14584 14621 14622
= 14397 64
refl 14578
law 14625
subst 14624 532 14415 14524 14626
subst 14604 14605 14584 14623 14627
refl 14579
law 14629
subst 14603 14578 14584 14628 14630
subst 14583 14585 14532 14602 14631
refl 14580
law 14633
subst 14582 14579 14532 14632 14634
+ 1 14398
= 14399 14636
+ 1163 14579
refl 14638
law 14639
subst 14637 1163 854 14463 14640
subst 14407 14580 14533 14635 14641
subst 14407 14533 14410 14577 14642
subst 14407 14410 14411 14530 14643
subst 14401 113 17 14406 14644
subst 14391 532 127 14396 14645
mp 14387 14388 14646
intro 14647
mp 14384 1421 14648
intro 14649
gen 14650
mp 116 1421 14651
intro 14652
dne 14653
mp 14379 1421 14654
intro 14655
gen 14656
mp 131 1421 14657
intro 14658
dne 14659
intro 14660
intro 14661
gen 14662
gen 14663
gen 14664
gen 14665
mp 158 14374 14666
intro 14667
+ 3702 1
= 14669 133
imp 14670 89
all 14671
imp 14672 89
+ 1166 1
= 14674 3702
imp 14675 89
all 14676
imp 14677 89
+ 3702 8
= 14679 133
spec 14676 8 1421
+ 1166 18
= 14682 3739
+ 8695 1
= 14682 14684
= 14682 1
+ 5 3765
+ 1 14687
+ 532 113
+ 8695 3792
= 1 14690
= 14690 1
+ 14415 3739
+ 14417 14339
= 14694 1
+ 1 3765
+ 5 14696
spec 32 3765 9166
+ 252 3739
+ 5 14699
+ 569 14339
+ 17 14701
= 14702 25
= 14701 1
+ 1 3702
+ 5 1166
= 14706 8
spec 9011 112 9012
refl 14705
law 14709
subst 14707 3702 3765 14708 14710
+ 576 8
+ 5 1488
= 14712 14713
all 14714
spec 34 252 1421
spec 14715 1 14716
spec 3730 112 14717
subst 14704 14705 14696 14711 14718
refl 14700
law 14720
subst 14703 14699 14696 14719 14721
+ 14417 1
+ 17 1341
= 14723 14724
spec 8808 252 8809
spec 14725 3739 14726
subst 14695 14700 14697 14722 14727
subst 14695 14697 14688 14698 14728
+ 14415 113
+ 14417 3792
= 14731 14723
refl 14730
law 14733
subst 14732 113 3739 13991 14734
+ 1 3792
= 14690 14736
refl 14689
law 14738
subst 14737 532 14415 14524 14739
subst 14692 14730 14693 14735 14740
subst 14692 14693 14688 14729 14741
subst 14691 14689 14688 14742 14739
+ 3765 13
+ 127 569
+ 14745 8860
= 14746 1
+ 1 14415
+ 112 14748
+ 5 14417
+ 127 14750
= 14751 1
+ 112 14415
+ 1 14753
+ 127 14417
+ 5 14755
= 14756 8
+ 127 25
= 14758 14325
spec 9308 5 9309
spec 14759 252 14760
refl 14754
law 14762
subst 14757 14753 14687 14761 14763
spec 3775 14415 9316
subst 14752 14754 14688 14764 14765
+ 252 13
+ 112 14767
+ 569 8860
+ 127 14769
= 14770 128
= 14769 1
+ 1 532
+ 5 8695
= 14774 8
refl 14773
law 14776
subst 14775 532 14415 14524 14777
spec 3730 5 14717
subst 14772 14773 14748 14778 14779
refl 14768
law 14781
subst 14771 14767 14748 14780 14782
+ 14745 1
+ 127 1341
= 14784 14785
+ 532 1
= 14787 9305
all 14788
spec 23 112 1421
spec 14789 252 14790
spec 14786 13 14791
subst 14747 14768 14749 14783 14792
subst 14747 14749 14688 14766 14793
+ 3765 8
+ 14745 18
= 14796 14784
refl 14795
law 14798
subst 14797 8 13 9108 14799
+ 1 18
= 14682 14801
refl 14679
law 14803
subst 14802 3702 3765 14708 14804
subst 14686 14795 14744 14800 14805
subst 14686 14744 14688 14794 14806
subst 14686 14688 14689 14743 14807
subst 14685 113 17 14406 14808
subst 14683 532 127 14396 14809
mp 14680 14681 14810
intro 14811
mp 14678 1421 14812
intro 14813
gen 14814
mp 116 1421 14815
intro 14816
dne 14817
mp 14673 1421 14818
intro 14819
gen 14820
mp 131 1421 14821
intro 14822
dne 14823
intro 14824
intro 14825
gen 14826
gen 14827
gen 14828
gen 14829
mp 145 14668 14830
intro 14831
= 3773 17
spec 2083 8 1421
+ 252 18
= 14835 1
= 14835 13
= 1 6327
subst 14838 3792 112 1421 6453
refl 112
law 14840
subst 10680 112 3792 14839 14841
+ 1 14339
+ 6327 5
= 1 14844
= 14844 1
+ 6621 5
= 14847 1
+ 5 7679
spec 32 127 9166
+ 17 532
= 14851 25
spec 3719 1 3720
refl 3774
law 14854
subst 14852 128 7679 14853 14855
+ 6621 1
+ 17 1285
= 14857 14858
spec 8808 127 8809
spec 14859 1 14860
subst 14848 3774 14849 14856 14861
subst 14848 14849 14843 14850 14862
= 14844 13
spec 3719 5 3720
refl 3793
law 14866
subst 14864 3792 14339 14865 14867
subst 14846 14348 14843 14863 14868
subst 14845 3793 14843 14869 14867
+ 127 13
+ 252 8860
= 14872 1
+ 5 6327
= 14874 8
refl 14736
law 14876
subst 14875 3792 14339 14865 14877
spec 3731 1 3732
spec 9307 5 14879
subst 14873 14736 14843 14878 14880
= 14835 1285
refl 3773
law 14883
subst 14882 8 13 9108 14884
subst 14836 14871 14843 14881 14885
subst 14836 14843 3793 14870 14886
subst 14837 3792 112 14842 14887
subst 14836 113 17 14406 14888
mp 14833 14834 14889
intro 14890
mp 2085 1421 14891
intro 14892
gen 14893
mp 116 1421 14894
intro 14895
dne 14896
mp 1636 1421 14897
intro 14898
gen 14899
mp 116 1421 14900
intro 14901
dne 14902
intro 14903
intro 14904
gen 14905
gen 14906
gen 14907
mp 126 14832 14908
intro 14909
= 11452 1
spec 106 0 1421
= 3472 1
subst 14913 5 1 1421 11456
mp 14911 14912 14914
intro 14915
intro 14916
gen 14917
gen 14918
mp 111 14910 14919
intro 14920
= 11477 193
spec 100 51 1421
= 1 6
subst 14924 193 289 11496 14136
subst 11481 289 193 14925 11479
mp 14922 14923 14926
intro 14927
gen 14928
mp 103 14921 14929
intro 14930
spec 95 1 1421
spec 3 1 1421
mp 3 14932 14933
intro 14934
gen 14935
mp 98 14931 14936
intro 14937
= 11482 1
spec 90 0 1421
mp 14939 14940 11486
intro 14941
gen 14942
mp 93 14938 14943
intro 14944
* 69 193
* 5 193
* 17 14947
= 14946 14948
imp 84 14949
all 14950
* 59 0
* 1 0
* 5 14953
= 14952 14954
ind 84
* 69 0
= 14957 1
* 5 0
= 5060 70
= 1 14959
mul0 1
law 14962
refl 14953
law 14964
subst 14961 14953 0 14963 14965
refl 14959
law 14967
subst 14960 0 14953 14966 14968
= 1 5060
mul0 5
law 14971
subst 14970 14959 0 14972 14968
subst 2677 14959 14954 14969 14973
mul0 59
law 14975
subst 14958 0 14954 14974 14976
mp 14955 14956 14977
* 406 6
= 14979 1
+ 82 69
* 406 5
+ 14982 406
= 14983 1
+ 83 69
+ 12154 406
= 14986 1
+ 59 5
* 17 14988
+ 69 17
* 112 14990
= 14991 311
* 17 6
= 1 14993
mulS 5 1
law 14995
refl 14947
law 14997
subst 14994 14947 14988 14996 14998
refl 14989
law 15000
subst 14992 14988 14947 14999 15001
= 1 14991
+ 69 1
* 112 15004
+ 12154 311
= 15005 15006
spec 9739 59 9740
spec 15007 5 15008
subst 15003 14989 14985 15009 15001
subst 14987 14989 14948 15002 15010
= 14983 11238
refl 14981
law 15013
subst 15012 82 83 1421 15014
subst 14984 14985 14948 15011 15015
mulS 69 1
law 15017
subst 14980 14981 14948 15016 15018
intro 15019
gen 15020
mp 14951 14978 15021
gen 15022
gen 15023
mp 87 14945 15024
intro 15025
+ 112 17
* 15027 5
= 15028 1
* 1 18
* 5 15027
= 15031 1
+ 5131 64
+ 9521 9545
= 15034 1
+ 70 64
+ 148 9545
= 15037 5003
spec 66 1 1421
spec 65 5 15039
refl 15036
law 15041
subst 15038 64 59 15040 15042
+ 1 9545
= 15034 15044
spec 65 17 15039
refl 15033
law 15047
subst 15045 5131 70 15046 15048
subst 15035 15036 77 15043 15049
* 5 113
+ 9521 59
= 15051 15052
spec 73 17 8955
spec 15053 5 15054
subst 15032 15033 77 15050 15055
* 15027 1
* 1 15027
= 15057 15058
spec 66 18 1421
spec 15059 1 15060
subst 15029 15030 77 15056 15061
gen 15062
gen 15063
gen 15064
mp 81 15026 15065
intro 15066
* 17 14160
* 17 193
+ 69 15069
= 15068 15070
imp 72 15071
all 15072
* 5 11482
+ 59 14959
= 15074 15075
ind 72
* 17 11452
= 15078 1
= 69 1
+ 59 0
+ 69 0
= 15082 15004
refl 15081
law 15084
subst 15083 0 14959 14973 15085
= 1 15082
add0 59
law 15088
subst 15087 15081 59 15089 15085
subst 15080 15081 15075 15086 15090
= 15078 70
refl 15074
law 15093
subst 15092 11482 1 11486 15094
subst 15079 59 15075 15091 15095
mp 15076 15077 15096
* 112 14174
= 15098 1
* 17 9
s 18
* 112 15101
= 15102 1
+ 68 17
* 112 18
+ 15105 112
= 15106 1
+ 71 17
+ 406 148
+ 15109 112
= 15110 1
+ 70 17
+ 69 15112
+ 148 112
+ 406 15114
+ 406 1
= 15115 15116
* 112 6
= 1 15118
mulS 17 1
law 15120
refl 15069
law 15122
subst 15119 15069 15112 15121 15123
refl 15113
law 15125
subst 15117 15112 15069 15124 15126
+ 15109 1
+ 406 5003
= 15128 15129
+ 3347 5
+ 15131 1
+ 3347 8
= 15132 15133
all 15134
spec 23 69 1421
spec 15135 70 15136
spec 15130 17 15137
subst 15111 15113 15070 15127 15138
= 15106 3739
refl 15104
law 15141
subst 15140 68 71 1421 15142
subst 15107 15108 15070 15139 15143
mulS 17 8
law 15145
subst 15103 15104 15070 15144 15146
= 15098 311
addS 5 1
law 15149
refl 15068
law 15151
subst 15148 14160 9 15150 15152
subst 15099 15100 15070 15147 15153
intro 15154
gen 15155
mp 15073 15097 15156
gen 15157
gen 15158
mp 75 15067 15159
intro 15160
= 14947 13014
imp 65 15162
all 15163
= 14953 48
ind 65
= 14959 1
* 0 5
= 1 15168
spec 49 1 1421
refl 48
law 15171
subst 15169 48 0 15170 15172
subst 15167 0 48 15173 14963
mp 15165 15166 15174
= 14993 1
= 14990 1
+ 64 5
* 6 17
= 1 15179
spec 62 1 1421
spec 61 5 15181
refl 13014
law 15183
subst 15180 13014 15178 15182 15184
= 14990 42
refl 14988
law 15187
subst 15186 59 64 1421 15188
subst 15177 15178 13014 15185 15189
subst 15176 14988 13014 15190 14996
intro 15191
gen 15192
mp 15164 15175 15193
gen 15194
mp 67 15161 15195
intro 15196
* 6 193
+ 14947 193
= 15198 15199
imp 61 15200
all 15201
+ 14953 0
= 13138 15203
ind 61
= 13142 1
+ 14959 0
= 1 15207
add0 14953
law 15209
refl 15203
law 15211
subst 15208 15203 14953 15210 15212
subst 2677 14953 15203 15213 14966
subst 15206 0 15203 15214 13146
mp 15204 15205 15215
* 168 6
= 15217 1
+ 11705 168
= 15219 1
+ 60 6
+ 69 5
+ 15222 168
= 15223 1
+ 60 5
s 15225
+ 15222 17
s 15227
= 15228 1
+ 14988 1
s 15230
+ 14990 5
s 15232
= 15233 1
+ 14988 193
+ 14990 6
= 15236 14162
refl 15235
law 15238
subst 15237 14988 14947 14999 15239
= 1 15236
addS 14988 1
law 15242
subst 15241 15235 15231 15243 15239
subst 15234 15235 15199 15240 15244
= 15228 193
+ 15222 1
+ 15004 5
= 15247 15248
+ 502 1
+ 15116 5
= 15250 15251
all 15252
spec 29 59 1421
spec 15253 1 15254
spec 15249 5 15255
refl 15226
law 15257
subst 15246 15225 15230 15256 15258
subst 15229 15231 15199 15245 15259
addS 60 5
law 15261
subst 15224 15226 15199 15260 15262
= 15219 14166
subst 15264 58 60 1421 13263
subst 15220 15221 15199 15263 15265
mulS 6 1
law 15267
subst 15218 13261 15199 15266 15268
intro 15269
gen 15270
mp 15202 15216 15271
gen 15272
mp 63 15197 15273
intro 15274
* 51 193
= 15276 193
imp 56 15277
all 15278
* 51 0
= 15280 0
ind 56
mul0 51
law 15283
mp 15281 15282 15284
* 51 6
= 15286 1
+ 55 51
+ 218 51
= 15289 1
+ 55 0
s 15291
+ 218 0
s 15293
= 15294 1
s 55
= 219 193
refl 15296
law 15298
subst 15297 55 1 1421 15299
= 15294 193
add0 55
law 15302
refl 15292
law 15304
subst 15301 15291 55 15303 15305
subst 15295 15296 193 15300 15306
addS 55 0
law 15308
subst 15290 15292 193 15307 15309
mulS 51 1
law 15311
subst 15287 15288 193 15310 15312
intro 15313
gen 15314
mp 15279 15285 15315
mp 57 15275 15316
intro 15317
= 8902 1
+ 14953 1
+ 14959 5
= 15321 1
= 15321 13
refl 15320
law 15324
subst 15323 14953 0 14963 15325
subst 15322 2 1 14933 15326
mulS 1 0
law 15328
subst 15319 15320 1 15327 15329
gen 15330
mp 54 15318 15331
intro 15332
* 0 193
= 15334 0
imp 49 15335
all 15336
* 0 0
= 15338 0
ind 49
mul0 0
law 15341
mp 15339 15340 15342
* 0 6
= 15344 1
+ 48 0
+ 15168 0
= 15347 1
add0 48
law 15349
subst 15348 48 0 1421 15350
mulS 0 1
law 15352
subst 15345 15346 0 15351 15353
intro 15354
gen 15355
mp 15337 15343 15356
mp 50 15333 15357
intro 15358
= 113 25
imp 15360 4294
= 128 8
= 127 5
imp 15362 15363
all 15364
spec 40 17 1421
spec 15365 5 15366
spec 15361 1 15367
= 135 1
= 14222 1
spec 14 5 11478
subst 15370 13 8 15371 1421
subst 15369 42 8 15372 14258
mp 36 15368 15373
intro 15374
gen 15375
gen 15376
gen 15377
mp 47 15359 15378
intro 15379
+ 17 193
= 15381 14160
imp 15382 37
imp 38 15383
all 15384
= 11452 11482
imp 15386 104
ind 38
subst 14913 11482 1 11486 1421
subst 4098 11452 1 15389 14179
intro 15390
mp 15387 15388 15391
= 14217 9
inj 25 8
law 15394
+ 112 6
= 15396 1
subst 15397 14160 9 15150 1421
= 1 15396
addS 17 1
law 15400
refl 15381
law 15402
subst 15399 15381 14217 15401 15403
subst 14220 15381 9 15398 15404
mp 15393 15395 15405
mp 36 1421 15406
intro 15407
intro 15408
gen 15409
mp 15385 15392 15410
gen 15411
gen 15412
mp 41 15380 15413
intro 15414
+ 112 18
= 15416 1
+ 15027 5
= 15418 1
+ 8860 1
+ 17 112
+ 15421 1
= 15422 9590
spec 8808 17 8809
spec 15423 1 15424
= 15418 13
spec 3740 5 3741
refl 19
law 15428
subst 15426 18 8860 15427 15429
subst 15419 15420 31 15425 15430
= 1 15418
+ 15027 1
= 15433 9589
spec 3795 5 3796
spec 15434 1 15435
subst 15432 19 20 15436 15429
subst 15417 19 31 15431 15437
gen 15438
gen 15439
gen 15440
mp 35 15415 15441
intro 15442
+ 17 13
+ 135 17
= 1 15445
spec 3795 1 3796
spec 8807 5 15447
refl 26
law 15449
subst 15446 26 15444 15448 15450
= 15416 113
refl 20
law 15453
subst 15452 8 13 9108 15454
subst 15417 15444 26 15451 15455
subst 15419 20 26 15456 15436
gen 15457
gen 15458
gen 15459
mp 30 15443 15460
intro 15461
+ 18 193
+ 17 14160
= 15463 15464
imp 21 15465
all 15466
+ 8 0
+ 5 11482
= 15468 15469
ind 21
+ 18 0
= 15472 1
= 18 25
= 1 11452
refl 11482
law 15476
subst 15475 11482 1 11486 15477
refl 8
law 15479
subst 15474 1 11482 15478 15480
add0 8
law 15482
subst 15473 8 15469 15481 15483
mp 15470 15471 15484
+ 15027 6
= 15486 1
s 19
s 15418
= 15489 1
s 20
s 15416
= 15492 1
+ 17 9
+ 112 15101
= 15495 113
= 1 14174
subst 15497 14160 9 15150 14190
refl 15494
law 15499
subst 15496 9 14160 15498 15500
= 1 15495
addS 17 8
law 15503
subst 15502 15494 15491 15504 15500
subst 15493 15494 15464 15501 15505
= 15489 193
refl 15488
law 15508
subst 15507 19 20 1421 15509
subst 15490 15491 15464 15506 15510
addS 18 1
law 15512
subst 15487 15488 15464 15511 15513
intro 15514
gen 15515
mp 15467 15485 15516
gen 15517
gen 15518
mp 24 15462 15519
intro 15520
= 14160 11424
imp 14 15522
all 15523
= 11482 2
ind 14
+ 0 5
= 1 15527
refl 2
law 15529
subst 15528 2 1 14933 15530
subst 14911 1 2 15531 11486
mp 15525 15526 15532
= 15101 1
s 13
= 1 11427
spec 11 1 1421
spec 10 5 15537
subst 15536 11424 15535 15538 11498
= 15101 193
refl 9
law 15541
subst 15540 8 13 1421 15542
subst 15534 15535 11424 15539 15543
subst 14175 9 11424 15544 15150
intro 15545
gen 15546
mp 15524 15533 15547
gen 15548
mp 16 15521 15549
intro 15550
+ 6 193
s 14160
= 15552 15553
imp 10 15554
all 15555
+ 193 0
= 15557 11483
ind 10
+ 6 0
= 15560 1
subst 14113 1 11482 15478 14136
add0 193
law 15563
subst 15561 193 11483 15562 15564
mp 15558 15559 15565
+ 168 6
= 15567 1
s 7
s 11430
= 15570 1
s 9
s 15101
= 15573 193
refl 15572
law 15575
subst 15574 9 14160 15498 15576
= 15570 193
refl 15569
law 15579
subst 15578 7 9 1421 15580
subst 15571 15572 15553 15577 15581
addS 6 1
law 15583
subst 15568 15569 15553 15582 15584
intro 15585
gen 15586
mp 15556 15566 15587
gen 15588
mp 12 15551 15589
intro 15590
+ 0 193
= 15592 193
imp 3 15593
all 15594
+ 0 0
= 15596 0
ind 3
add0 0
law 15599
mp 15597 15598 15600
+ 0 6
= 15602 1
s 2
s 15527
= 15605 193
refl 15604
law 15607
subst 15606 2 1 1421 15608
addS 0 1
law 15610
subst 15603 15604 193 15609 15611
intro 15612
gen 15613
mp 15595 15601 15614
mp 4 15591 15615"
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
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n1 + n4) = n3) → False)) → False))) → (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (∃ n4 : Nat, ((n1 + n4) = n3)))) → (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, ((n3 + n4) = n2)))))))) :=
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
