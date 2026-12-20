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
= 53 17
imp 210 7
all 211
imp 212 7
imp 209 213
imp 162 214
all 215
all 216
v n8
* 17 218
s 219
+ 220 3
= 221 81
imp 222 7
all 223
imp 224 7
+ 86 219
= 11 226
imp 227 7
all 228
imp 229 7
imp 230 7
imp 225 231
imp 232 7
imp 74 233
imp 58 234
all 235
all 236
imp 237 117
imp 238 7
imp 239 7
imp 51 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 245 7
all 246
imp 247 7
= 3 5
imp 248 249
imp 162 250
all 251
all 252
imp 217 253
imp 253 217
imp 255 7
imp 254 256
imp 257 7
imp 10 258
all 259
all 260"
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
imp 1492 191
imp 306 1649
all 1650
all 1651
all 1652
imp 396 1649
all 1654
all 1655
all 1656
= 1380 51
imp 1658 89
all 1659
imp 1660 89
imp 1661 507
imp 505 507
= 231 266
imp 1664 89
all 1665
imp 1666 89
= 6 127
v n11
* 5 1669
s 1670
+ 1671 1
= 1672 272
imp 1673 89
all 1674
imp 1675 89
+ 277 1670
= 127 1677
imp 1678 89
all 1679
imp 1680 89
imp 1681 89
imp 1676 1682
imp 1683 89
imp 265 1684
imp 404 1685
all 1686
all 1687
imp 1688 441
imp 1689 89
imp 1690 89
imp 246 1691
imp 1692 89
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
all 1697
imp 1698 89
= 7 400
imp 1700 89
all 1701
imp 1702 89
+ 400 1
= 1704 315
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
imp 1703 1709
imp 1710 89
imp 1711 89
imp 1699 1712
imp 1713 89
imp 1714 89
imp 1668 1715
imp 1716 89
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
all 1721
imp 1722 89
imp 497 1723
imp 1667 1724
imp 1725 89
imp 1663 1726
imp 1727 89
imp 1728 89
imp 1662 1729
imp 1730 89
imp 1461 1465
imp 1201 1732
imp 1731 1733
all 1734
all 1735
all 1736
all 1737
all 1738
imp 1461 1117
imp 117 1740
imp 1731 1741
imp 1667 1742
all 1743
all 1744
all 1745
all 1746
all 1747
imp 1465 1201
imp 1461 1749
imp 1731 1750
imp 1667 1751
all 1752
all 1753
all 1754
all 1755
all 1756
= 6 112
imp 1758 1391
imp 1759 89
imp 1760 89
all 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 388 1766
imp 497 1767
imp 1768 89
imp 856 1769
imp 1770 89
imp 1771 89
imp 506 1772
imp 1773 89
= 1 17
imp 452 1775
imp 1774 1776
all 1777
all 1778
imp 505 191
+ 112 51
+ 1781 1
= 1782 51
imp 1783 89
all 1784
imp 1785 89
imp 1786 191
= 231 1781
imp 1788 89
all 1789
imp 1790 89
+ 266 51
= 7 1792
imp 1793 89
all 1794
imp 1795 89
+ 1792 1
= 1797 693
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
imp 1796 1802
imp 1803 89
imp 1804 89
imp 1375 1805
imp 1806 89
imp 1807 89
imp 1447 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1791 1816
imp 497 1817
imp 1818 89
imp 1787 1819
imp 1820 89
imp 1821 89
imp 1780 1822
imp 1823 89
imp 1824 186
imp 1774 1825
all 1826
all 1827
imp 1779 1828
imp 1828 1779
hyp
imp 1661 191
+ 127 51
+ 1833 1
= 1834 51
imp 1835 89
all 1836
imp 1837 89
imp 1838 191
= 231 1833
imp 1840 89
all 1841
imp 1842 89
+ 400 51
= 7 1844
imp 1845 89
all 1846
imp 1847 89
+ 1844 1
= 1849 315
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1848 1854
imp 1855 89
imp 1856 89
imp 1699 1857
imp 1858 89
imp 1859 89
imp 1447 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1843 1868
imp 1667 1869
imp 1870 89
imp 1839 1871
imp 1872 89
imp 1873 89
imp 1832 1874
imp 1875 89
imp 1876 89
all 1877
= 1704 51
imp 1879 89
all 1880
imp 1881 89
imp 1882 191
= 231 400
imp 1884 89
all 1885
imp 1886 89
v n12
* 5 1888
s 1889
+ 1890 1
= 1891 272
imp 1892 89
all 1893
imp 1894 89
+ 277 1889
= 127 1896
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
imp 1895 1901
imp 1902 89
imp 265 1903
imp 404 1904
all 1905
all 1906
imp 1907 441
imp 1908 89
imp 1909 89
imp 246 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
imp 1915 89
all 1916
imp 1917 89
= 128 406
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1465 1923
imp 1924 89
imp 1925 89
imp 1918 1926
imp 1927 89
imp 1928 89
imp 1447 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 313 1937
imp 1887 1938
imp 1939 89
imp 1446 1940
imp 1941 89
imp 1942 89
imp 1883 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
+ 17 51
spec 1496 112 1831
spec 1948 1949 1950
= 5 112
= 128 17
imp 1953 89
all 1954
imp 1955 89
= 25 127
imp 1957 89
all 1958
imp 1959 89
= 17 1
imp 456 1961
imp 121 1962
spec 214 5 1831
spec 1963 112 1964
= 169 425
imp 1966 89
all 1967
imp 1968 89
= 335 6
imp 1970 89
all 1971
imp 1972 89
imp 1973 121
spec 898 5 1831
spec 1974 112 1975
= 335 5
imp 1977 89
all 1978
imp 1979 89
= 1833 1
+ 51 112
= 1 425
= 425 1
+ 1 127
= 128 1985
spec 15 112 1831
spec 1986 51 1987
= 1 1833
+ 112 0
s 1990
+ 127 0
s 1992
= 1993 193
add0 112
law 1995
refl 1991
law 1997
subst 1994 1990 112 1996 1998
addS 112 0
law 2000
subst 1981 1991 334 1999 2001
refl 1781
law 2003
subst 1989 1781 334 2002 2004
subst 1984 1781 1982 1988 2005
refl 334
law 2007
subst 1983 334 1982 2006 2008
subst 1981 1982 334 2009 1988
imp 532 1529
imp 2011 89
imp 2012 89
imp 246 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
all 2019
imp 2020 89
imp 1882 398
= 1797 51
imp 2023 89
all 2024
imp 2025 89
imp 2026 398
= 231 1792
imp 2028 89
all 2029
imp 2030 89
+ 314 51
= 7 2032
imp 2033 89
all 2034
imp 2035 89
+ 2032 1
= 2037 406
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2036 2042
imp 2043 89
imp 2044 89
imp 1918 2045
imp 2046 89
imp 2047 89
imp 1758 2048
imp 2049 89
imp 2050 89
all 2051
imp 2052 89
imp 2053 89
all 2054
imp 2055 89
imp 2031 2056
imp 1887 2057
imp 2058 89
imp 2027 2059
imp 2060 89
imp 2061 89
imp 2022 2062
imp 2063 89
= 565 17
imp 2065 89
all 2066
imp 2067 89
imp 1597 1361
all 2069
all 2070
= 335 1602
imp 2072 89
all 2073
imp 2074 89
+ 1607 112
= 17 2076
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
imp 2075 2081
imp 2082 89
imp 2083 89
imp 2071 2084
imp 2085 89
imp 2086 89
imp 246 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2095 1796
imp 2068 2096
imp 2064 2097
+ 314 1
= 2099 51
imp 2100 89
all 2101
imp 2102 89
imp 2103 507
= 1849 51
imp 2105 89
all 2106
imp 2107 89
imp 2108 507
= 231 314
imp 2110 89
all 2111
imp 2112 89
= 231 1844
imp 2114 89
all 2115
imp 2116 89
v n13
* 5 2118
s 2119
+ 2120 1
= 2121 272
imp 2122 89
all 2123
imp 2124 89
+ 277 2119
= 127 2126
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2125 2131
imp 2132 89
imp 265 2133
imp 404 2134
all 2135
all 2136
imp 2137 441
imp 2138 89
imp 2139 89
imp 246 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
+ 405 51
= 7 2149
imp 2150 89
all 2151
imp 2152 89
+ 2149 1
= 2154 514
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
imp 2153 2159
imp 2160 89
imp 2161 89
imp 2148 2162
imp 2163 89
imp 2164 89
imp 1668 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 2170 89
all 2171
imp 2172 89
imp 2117 2173
imp 2113 2174
imp 2175 89
imp 2109 2176
imp 2177 89
imp 2178 89
imp 2104 2179
imp 2180 89
imp 1699 1848
imp 1201 2182
imp 2181 2183
all 2184
+ 405 1
= 2186 51
imp 2187 89
all 2188
imp 2189 89
imp 2190 507
= 2037 51
imp 2192 89
all 2193
imp 2194 89
imp 2195 507
= 231 405
imp 2197 89
all 2198
imp 2199 89
= 231 2032
imp 2201 89
all 2202
imp 2203 89
v n14
* 5 2205
s 2206
+ 2207 1
= 2208 272
imp 2209 89
all 2210
imp 2211 89
+ 277 2206
= 127 2213
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
imp 2212 2218
imp 2219 89
imp 265 2220
imp 404 2221
all 2222
all 2223
imp 2224 441
imp 2225 89
imp 2226 89
imp 246 2227
imp 2228 89
imp 2229 89
all 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
+ 513 51
= 7 2236
imp 2237 89
all 2238
imp 2239 89
+ 2236 1
= 2241 1346
imp 2242 89
all 2243
imp 2244 89
imp 2245 89
imp 2240 2246
imp 2247 89
imp 2248 89
imp 2235 2249
imp 2250 89
imp 2251 89
imp 1668 2252
imp 2253 89
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
all 2258
imp 2259 89
imp 2204 2260
imp 2200 2261
imp 2262 89
imp 2196 2263
imp 2264 89
imp 2265 89
imp 2191 2266
imp 2267 89
imp 1918 2036
imp 1201 2269
imp 2268 2270
all 2271
all 2272
+ 513 1
= 2274 51
imp 2275 89
all 2276
imp 2277 89
imp 2278 507
= 231 513
imp 2280 89
all 2281
imp 2282 89
v n15
* 5 2284
s 2285
+ 2286 1
= 2287 272
imp 2288 89
all 2289
imp 2290 89
+ 277 2285
= 127 2292
imp 2293 89
all 2294
imp 2295 89
imp 2296 89
imp 2291 2297
imp 2298 89
imp 265 2299
imp 404 2300
all 2301
all 2302
imp 2303 441
imp 2304 89
imp 2305 89
imp 246 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
= 1704 1670
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 1703 2319
imp 2320 89
imp 2321 89
imp 2314 2322
imp 2323 89
imp 2324 89
imp 1668 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 497 2333
imp 2283 2334
imp 2335 89
imp 1663 2336
imp 2337 89
imp 2338 89
imp 2279 2339
imp 2340 89
imp 2148 1465
imp 1201 2342
imp 2341 2343
all 2344
all 2345
all 2346
spec 1738 127 1831
spec 2347 1781 2348
spec 2273 1 2349
spec 2185 17 2350
spec 2098 5 2351
mp 1876 2352 1831
= 112 0
imp 1882 2354
imp 1661 2354
= 6 266
= 7 314
imp 2358 89
all 2359
imp 2360 89
= 2099 406
imp 2362 89
all 2363
imp 2364 89
imp 2365 89
imp 2361 2366
imp 2367 89
imp 2368 89
imp 1918 2369
imp 2370 89
imp 2371 89
imp 2357 2372
imp 2373 89
imp 2374 89
all 2375
imp 2376 89
imp 2377 89
all 2378
imp 2379 89
imp 1667 2380
imp 1887 2381
imp 2382 89
imp 2356 2383
imp 2384 89
imp 2385 89
imp 2355 2386
imp 2387 89
imp 2026 191
imp 1447 2048
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2031 2397
imp 1887 2398
imp 2399 89
imp 2389 2400
imp 2401 89
imp 2402 89
imp 1883 2403
imp 2404 89
= 565 5
imp 2406 89
all 2407
imp 2408 89
imp 2405 2409
imp 2388 2410
imp 2103 398
= 7 405
imp 2413 89
all 2414
imp 2415 89
= 2186 514
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
imp 2416 2421
imp 2422 89
imp 2423 89
imp 2148 2424
imp 2425 89
imp 2426 89
imp 1758 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 1887 2435
imp 2113 2436
imp 2437 89
imp 2022 2438
imp 2439 89
imp 2440 89
imp 2412 2441
imp 2442 89
imp 2103 191
imp 2108 191
imp 1447 2165
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
imp 2117 2453
imp 2113 2454
imp 2455 89
imp 2445 2456
imp 2457 89
imp 2458 89
imp 2444 2459
imp 2460 89
imp 2461 186
imp 2443 2462
all 2463
spec 2464 17 1831
spec 2411 1 2465
mp 1731 2466 1831
mp 1876 2467 1831
mp 1980 2353 2468
mp 2021 2469 1831
subst 1980 1781 334 2010 2470
mp 1969 1976 2471
mp 1960 1965 2472
= 113 112
imp 2474 89
all 2475
imp 2476 89
= 128 127
imp 2478 89
all 2479
imp 2480 89
= 1380 5
imp 2482 89
all 2483
imp 2484 89
imp 2095 2485
imp 2481 2486
imp 2388 2487
imp 1887 2488
= 127 0
imp 2103 2490
imp 1882 2490
= 6 400
imp 2493 2427
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
imp 1887 2501
imp 2113 2502
imp 2503 89
imp 2492 2504
imp 2505 89
imp 2506 89
imp 2491 2507
imp 2508 89
= 1380 17
imp 2510 89
all 2511
imp 2512 89
= 1704 5
imp 2514 89
all 2515
imp 2516 89
imp 1699 2517
imp 2513 2518
imp 2509 2519
imp 2113 2520
all 2521
= 7 513
imp 2523 89
all 2524
imp 2525 89
= 2274 1346
imp 2527 89
all 2528
imp 2529 89
imp 2530 89
imp 2526 2531
imp 2532 89
imp 2533 89
imp 2235 2534
imp 2535 89
imp 2536 89
imp 1668 2537
imp 2538 89
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2113 2545
imp 2200 2546
imp 2547 89
imp 2104 2548
imp 2549 89
imp 2550 89
imp 2191 2551
imp 2552 89
= 2099 5
imp 2554 89
all 2555
imp 2556 89
imp 1918 2557
imp 117 2558
imp 2553 2559
imp 2200 2560
all 2561
all 2562
imp 2148 1117
imp 117 2564
imp 2341 2565
imp 2283 2566
all 2567
all 2568
all 2569
spec 1747 127 1831
spec 2570 112 2571
spec 2563 17 2572
spec 2522 17 2573
spec 2489 5 2574
mp 1667 2575 1831
mp 1731 2576 1831
spec 92 17 1831
mp 2477 2577 2578
mp 2021 2579 1831
mp 1956 2473 2580
mp 1952 1831 2581
intro 2582
gen 2583
mp 1878 1951 2584
intro 2585
dne 2586
intro 2587
intro 2588
gen 2589
gen 2590
intro 2591
mp 1830 1831 2592
imp 560 89
all 2594
imp 1375 89
all 2596
imp 2597 89
spec 1515 112 1831
spec 2598 5 2599
= 335 17
imp 2601 89
all 2602
imp 2603 89
= 7 1833
imp 2605 89
all 2606
imp 2607 89
imp 1661 398
imp 1838 398
imp 1758 1860
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
imp 1843 2618
imp 1667 2619
imp 2620 89
imp 2610 2621
imp 2622 89
imp 2623 89
imp 2609 2624
imp 2625 89
imp 1882 507
imp 2026 507
imp 1668 2048
imp 2629 89
imp 2630 89
all 2631
imp 2632 89
imp 2633 89
all 2634
imp 2635 89
imp 2031 2636
imp 1887 2637
imp 2638 89
imp 2628 2639
imp 2640 89
imp 2641 89
imp 2627 2642
imp 2643 89
imp 1796 842
imp 2095 2645
imp 2644 2646
imp 1887 2647
imp 2103 2354
imp 2108 2354
imp 2357 2165
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2117 2658
imp 2113 2659
imp 2660 89
imp 2650 2661
imp 2662 89
imp 2663 89
imp 2649 2664
imp 2665 89
= 169 127
imp 2667 89
all 2668
imp 2669 89
imp 1848 2670
imp 1699 2671
imp 2666 2672
imp 2113 2673
all 2674
imp 2036 1201
imp 1918 2676
imp 2268 2677
imp 2200 2678
all 2679
all 2680
imp 2148 1749
imp 2341 2682
imp 2283 2683
all 2684
all 2685
all 2686
spec 1756 127 1831
spec 2687 1781 2688
spec 2681 5 2689
spec 2675 17 2690
spec 2648 1 2691
mp 1667 2692 1831
mp 2626 2693 1831
mp 560 2694 1831
= 193 1781
= 6 1
imp 2697 186
spec 110 193 1831
spec 2698 1781 2699
= 193 1833
= 1 5
= 1 127
imp 2095 2703
imp 2388 2704
= 1 266
imp 1699 2706
imp 2443 2707
all 2708
spec 2709 17 1831
spec 2705 1 2710
mp 1731 2711 1831
mp 560 2712 1831
refl 1
law 2714
subst 2702 1 112 2713 2715
subst 1989 1781 1982 1988 2004
subst 1984 1982 1781 2717 2006
subst 2701 112 1 2716 2718
mp 2696 2700 2719
mp 2608 2695 2720
mp 2604 1831 2721
intro 2722
gen 2723
mp 2595 2600 2724
intro 2725
dne 2726
intro 2727
intro 2728
gen 2729
gen 2730
intro 2731
mp 1829 2593 2732
intro 2733
intro 2734
gen 2735
gen 2736
intro 2737
imp 117 89
imp 1117 89
imp 2740 1465
spec 221 17 1831
spec 2741 5 2742
spec 181 1 1831
imp 2485 186
imp 1069 2745
imp 108 1980
imp 2604 2747
all 2748
spec 125 193 1831
spec 2749 112 2750
spec 2746 1 2751
mp 1465 2752 1831
imp 512 1361
all 2754
all 2755
imp 2756 549
imp 2757 89
imp 2758 89
imp 246 2759
imp 2760 89
imp 2761 89
all 2762
imp 2763 89
imp 2764 89
all 2765
imp 2766 89
imp 2767 2485
imp 132 2768
imp 2388 2769
imp 1887 2770
spec 2522 5 2573
spec 2771 1 2772
mp 1667 2773 1831
mp 1731 2774 1831
mp 117 2775 1831
mp 1461 2776 1831
mp 1117 2753 2777
mp 180 2744 2778
intro 2779
mp 2739 2743 2780
intro 2781
intro 2782
intro 2783
intro 2784
gen 2785
gen 2786
gen 2787
gen 2788
gen 2789
mp 1757 2738 2790
intro 2791
imp 505 89
imp 1447 2372
imp 2794 89
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
all 2799
imp 2800 89
imp 1667 2801
imp 1887 2802
imp 2803 89
imp 1832 2804
imp 2805 89
imp 2806 89
imp 1883 2807
imp 2808 89
imp 2809 2801
imp 1667 2810
imp 1887 2811
= 128 514
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
imp 1465 2817
imp 2818 89
imp 2819 89
imp 2148 2820
imp 2821 89
imp 2822 89
imp 1447 2823
imp 2824 89
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
all 2829
imp 2830 89
imp 313 2831
imp 2113 2832
imp 2833 89
imp 1446 2834
imp 2835 89
imp 2836 89
imp 2444 2837
imp 2838 89
imp 2839 2831
imp 313 2840
imp 2113 2841
all 2842
spec 1502 127 1831
spec 2843 112 2844
spec 2812 17 2845
mp 1667 2846 1831
imp 2485 89
imp 2848 1379
spec 221 112 1831
spec 2849 51 2850
mp 2793 2851 1831
mp 497 2847 2852
mp 1731 2853 1831
= 1704 112
imp 2855 89
all 2856
imp 2857 89
+ 315 1
= 2859 112
imp 2860 89
all 2861
imp 2862 89
* 17 405
= 2099 2864
imp 2865 89
all 2866
imp 2867 89
+ 2864 1
= 2869 5
imp 2870 89
all 2871
imp 2872 89
imp 2873 2557
imp 2868 2874
= 2186 17
imp 2876 89
all 2877
imp 2878 89
= 2186 5
imp 2880 89
all 2881
imp 2882 89
imp 108 2883
imp 2879 2884
all 2885
* 1 400
spec 125 266 1831
spec 2886 2887 2888
spec 2875 17 2889
mp 1708 2890 1831
imp 1597 1685
all 2892
all 2893
+ 533 1
= 2895 1602
imp 2896 89
all 2897
imp 2898 89
+ 1607 266
= 17 2900
imp 2901 89
all 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 2894 2908
imp 2909 89
imp 2910 89
imp 246 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 754 1685
all 2920
all 2921
* 112 513
s 2923
+ 2924 1
= 2925 760
imp 2926 89
all 2927
imp 2928 89
+ 765 2923
= 17 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
imp 2929 2935
imp 2936 89
imp 2937 89
imp 2922 2938
imp 2939 89
imp 2940 89
imp 246 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
= 223 314
imp 2950 89
all 2951
imp 2952 89
= 223 405
imp 2954 89
all 2955
imp 2956 89
= 335 266
imp 2958 89
all 2959
imp 2960 89
s 314
= 169 2962
imp 2963 89
all 2964
imp 2965 89
imp 2966 1904
all 2967
all 2968
* 127 1345
s 2970
+ 2971 1
s 533
* 2973 5
s 2974
= 2972 2975
imp 2976 89
all 2977
imp 2978 89
* 1 2975
+ 2980 2970
= 17 2981
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
imp 2979 2986
imp 2987 89
imp 2988 89
imp 2969 2989
imp 2990 89
imp 2991 89
imp 246 2992
imp 2993 89
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
all 2998
imp 2999 89
= 169 513
imp 3001 89
all 3002
imp 3003 89
imp 3004 1904
all 3005
all 3006
* 2962 5
s 3008
= 335 3009
imp 3010 89
all 3011
imp 3012 89
* 1 3009
+ 3014 112
= 17 3015
imp 3016 89
all 3017
imp 3018 89
imp 3019 89
imp 3013 3020
imp 3021 89
imp 3022 89
imp 3007 3023
imp 3024 89
imp 3025 89
imp 246 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 2873
imp 3000 3035
imp 2961 3036
imp 2957 3037
= 223 513
imp 3039 89
all 3040
imp 3041 89
= 565 400
imp 3043 89
all 3044
imp 3045 89
s 405
= 169 3047
imp 3048 89
all 3049
imp 3050 89
imp 3051 2134
all 3052
all 3053
s 750
* 3055 5
s 3056
= 565 3057
imp 3058 89
all 3059
imp 3060 89
* 1 3057
+ 3062 127
= 17 3063
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
imp 3061 3068
imp 3069 89
imp 3070 89
imp 3054 3071
imp 3072 89
imp 3073 89
imp 246 3074
imp 3075 89
imp 3076 89
all 3077
imp 3078 89
imp 3079 89
all 3080
imp 3081 89
= 169 1345
imp 3083 89
all 3084
imp 3085 89
imp 3086 2134
all 3087
all 3088
* 3047 5
s 3090
= 335 3091
imp 3092 89
all 3093
imp 3094 89
* 1 3091
+ 3096 112
= 17 3097
imp 3098 89
all 3099
imp 3100 89
imp 3101 89
imp 3095 3102
imp 3103 89
imp 3104 89
imp 3089 3105
imp 3106 89
imp 3107 89
imp 246 3108
imp 3109 89
imp 3110 89
all 3111
imp 3112 89
imp 3113 89
all 3114
imp 3115 89
imp 3116 108
imp 3082 3117
imp 3046 3118
imp 3042 3119
all 3120
= 223 1345
imp 3122 89
all 3123
imp 3124 89
= 2895 112
imp 3126 89
all 3127
imp 3128 89
s 513
= 169 3130
imp 3131 89
all 3132
imp 3133 89
imp 3134 2221
all 3135
all 3136
s 2962
* 3138 5
s 3139
= 565 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 127
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 89
imp 3137 3154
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
imp 512 2221
all 3166
all 3167
imp 3168 549
imp 3169 89
imp 3170 89
imp 246 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 3179 108
imp 3165 3180
imp 3129 3181
imp 3125 3182
all 3183
all 3184
= 223 1669
imp 3186 89
all 3187
imp 3188 89
imp 1597 2300
all 3190
all 3191
imp 3192 1616
imp 3193 89
imp 3194 89
imp 246 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 512 2300
all 3204
all 3205
imp 3206 549
imp 3207 89
imp 3208 89
imp 246 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 108
imp 3203 3218
imp 132 3219
imp 3189 3220
all 3221
all 3222
all 3223
spec 1647 400 1831
spec 3224 6 3225
spec 3185 112 3226
spec 3121 2887 3227
spec 3038 17 3228
= 223 230
imp 3230 89
all 3231
imp 3232 89
imp 1253 227
imp 3233 3234
imp 108 227
imp 392 3236
all 3237
spec 125 51 1831
spec 3238 230 3239
spec 3235 400 3240
spec 102 51 1831
mp 3233 3241 3242
mp 2113 3243 1831
mp 2953 3229 3244
= 8 266
imp 3246 89
all 3247
imp 3248 89
= 1 168
refl 6
law 3251
subst 3250 6 127 1831 3252
subst 3249 127 6 3253 1831
mp 2670 3245 3254
imp 512 1904
all 3256
all 3257
imp 3258 549
imp 3259 89
imp 3260 89
imp 246 3261
imp 3262 89
imp 3263 89
all 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
* 112 1345
s 3270
+ 3271 1
= 3272 2975
imp 3273 89
all 3274
imp 3275 89
+ 2980 3270
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3276 3282
imp 3283 89
imp 3284 89
imp 2969 3285
imp 3286 89
imp 3287 89
imp 246 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3269 3296
imp 754 2134
all 3298
all 3299
* 112 1669
s 3301
+ 3302 1
= 3303 760
imp 3304 89
all 3305
imp 3306 89
+ 765 3301
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3307 3313
imp 3314 89
imp 3315 89
imp 3300 3316
imp 3317 89
imp 3318 89
imp 246 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 2148 3327
all 3328
spec 1248 400 1831
spec 3329 5 3330
spec 3297 1 3331
mp 1699 3332 1831
mp 2949 3255 3333
mp 2919 3334 1831
mp 2863 2891 3335
intro 3336
mp 1708 1831 1831
intro 3338
intro 3339
mp 1710 1831 3340
intro 3341
dne 3342
mp 1708 3337 3343
intro 3344
mp 1703 1831 1831
intro 3346
intro 3347
mp 1710 1831 3348
intro 3349
dne 3350
mp 1703 3345 3351
intro 3352
mp 1711 1831 1831
intro 3354
intro 3355
mp 1713 1831 3356
intro 3357
dne 3358
mp 1711 3353 3359
intro 3360
mp 1699 1831 1831
intro 3362
intro 3363
mp 1713 1831 3364
intro 3365
dne 3366
mp 1699 3361 3367
intro 3368
mp 1714 1831 1831
intro 3370
intro 3371
mp 1716 1831 3372
intro 3373
dne 3374
mp 1714 3369 3375
intro 3376
mp 1668 1831 1831
intro 3378
intro 3379
mp 1716 1831 3380
intro 3381
dne 3382
mp 1668 3377 3383
intro 3384
mp 1717 3385 1831
mp 2858 1831 3386
intro 3387
gen 3388
mp 1719 1831 3389
intro 3390
dne 3391
mp 2513 1831 3392
intro 3393
gen 3394
mp 1722 2854 3395
intro 3396
dne 3397
mp 1117 1831 3398
intro 3399
imp 227 2485
imp 1661 3401
= 1704 17
imp 3403 89
all 3404
imp 3405 89
imp 108 2517
imp 3406 3407
all 3408
spec 125 112 1831
spec 3409 51 3410
spec 3402 1 3411
mp 505 3412 1831
imp 2767 227
imp 1699 227
all 3415
spec 837 127 1831
spec 3235 127 3240
mp 3233 3418 3242
mp 1667 3419 1831
mp 1639 3417 3420
spec 3416 5 3421
spec 3414 1 3422
mp 1461 3423 1831
mp 227 3413 3424
mp 1117 1831 3425
intro 3426
mp 2793 3400 3427
intro 3428
dne 3429
intro 3430
intro 3431
intro 3432
intro 3433
gen 3434
gen 3435
gen 3436
gen 3437
gen 3438
mp 1748 2792 3439
intro 3440
imp 1661 89
= 335 400
imp 3443 89
all 3444
imp 3445 89
= 565 168
imp 3447 89
all 3448
imp 3449 89
imp 186 2409
imp 3450 3451
= 2895 17
imp 3453 89
all 3454
imp 3455 89
= 2895 5
imp 3457 89
all 3458
imp 3459 89
imp 108 3460
imp 3456 3461
all 3462
spec 125 168 1831
spec 3463 193 3464
spec 3452 266 3465
= 565 6
imp 3467 89
all 3468
imp 3469 89
imp 1117 3470
spec 175 17 1831
spec 3471 1 3472
= 1380 112
imp 3474 89
all 3475
imp 3476 89
+ 750 1
= 3478 3009
imp 3479 89
all 3480
imp 3481 89
+ 3014 400
= 17 3483
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
imp 3482 3488
imp 3489 89
imp 3490 89
imp 3007 3491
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
imp 3269 1117
imp 3502 3503
imp 3477 3504
imp 2957 3505
= 1704 127
imp 3507 89
all 3508
imp 3509 89
= 565 3091
imp 3511 89
all 3512
imp 3513 89
+ 3096 127
= 17 3515
imp 3516 89
all 3517
imp 3518 89
imp 3519 89
imp 3514 3520
imp 3521 89
imp 3522 89
imp 3089 3523
imp 3524 89
imp 3525 89
imp 246 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 1597 2134
all 3535
all 3536
imp 3537 2084
imp 3538 89
imp 3539 89
imp 246 3540
imp 3541 89
imp 3542 89
all 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 108
imp 3534 3549
imp 3510 3550
imp 3042 3551
all 3552
= 2099 112
imp 3554 89
all 3555
imp 3556 89
= 169 1669
imp 3558 89
all 3559
imp 3560 89
imp 3561 2221
all 3562
all 3563
* 3130 5
s 3565
= 565 3566
imp 3567 89
all 3568
imp 3569 89
* 1 3566
+ 3571 127
= 17 3572
imp 3573 89
all 3574
imp 3575 89
imp 3576 89
imp 3570 3577
imp 3578 89
imp 3579 89
imp 3564 3580
imp 3581 89
imp 3582 89
imp 246 3583
imp 3584 89
imp 3585 89
all 3586
imp 3587 89
imp 3588 89
all 3589
imp 3590 89
imp 3591 3180
imp 3557 3592
imp 3125 3593
all 3594
all 3595
spec 3224 112 3225
spec 3596 5 3597
spec 3553 17 3598
spec 3506 1 3599
mp 2953 3600 3244
= 2895 6
imp 3602 89
all 3603
imp 3604 89
imp 3605 2485
spec 898 112 1831
spec 3606 5 3607
subst 3460 127 6 3253 1831
mp 3450 3608 3609
mp 1956 3601 3610
mp 2919 3611 1831
mp 1699 3612 1831
mp 121 3473 3613
mp 1973 3466 3614
mp 1703 3615 1831
intro 3616
mp 1708 3617 3343
intro 3618
mp 1703 3619 3351
intro 3620
mp 1711 3621 3359
intro 3622
mp 1699 3623 3367
intro 3624
mp 1714 3625 3375
intro 3626
mp 1668 3627 3383
intro 3628
mp 1717 3629 1831
mp 3446 1831 3630
intro 3631
gen 3632
mp 1719 1831 3633
intro 3634
dne 3635
mp 1069 1831 3636
intro 3637
gen 3638
mp 1722 2854 3639
intro 3640
dne 3641
intro 3642
imp 2517 89
imp 3644 1703
spec 221 127 1831
spec 3645 51 3646
mp 3442 3647 1831
mp 1667 3643 3648
mp 1465 1831 3649
intro 3650
= 169 17
imp 3652 89
all 3653
imp 3654 89
spec 181 5 1831
= 335 127
imp 3657 89
all 3658
imp 3659 89
imp 1117 1980
imp 3660 3661
imp 108 2409
imp 2068 3663
all 3664
spec 125 6 1831
spec 3665 17 3666
spec 3662 5 3667
mp 1201 3668 1831
= 1 112
imp 2809 191
imp 1661 3671
imp 2839 191
imp 306 3673
all 3674
spec 1652 127 1831
spec 3675 112 3676
spec 3672 17 3677
mp 505 3678 1831
mp 1731 3679 1831
refl 17
law 3681
subst 3670 17 0 3680 3682
spec 97 5 1831
subst 456 0 17 3683 3684
mp 117 3669 3685
mp 3655 3656 3686
intro 3687
dne 3688
mp 1465 1831 3689
intro 3690
mp 2793 3651 3691
intro 3692
dne 3693
mp 1465 1831 3694
intro 3695
imp 1882 3671
imp 2103 3673
all 3698
spec 1656 127 1831
spec 3699 112 3700
spec 3697 17 3701
mp 1661 3702 1831
mp 1731 3703 1831
subst 3670 17 0 3704 3682
subst 456 0 17 3705 3684
mp 117 3669 3706
mp 3655 3656 3707
intro 3708
dne 3709
mp 1465 1831 3710
intro 3711
mp 3442 3696 3712
intro 3713
dne 3714
intro 3715
intro 3716
intro 3717
gen 3718
gen 3719
gen 3720
gen 3721
gen 3722
mp 1739 3441 3723
intro 3724
mp 397 1831 1831
intro 3726
intro 3727
mp 1491 1831 3728
intro 3729
dne 3730
mp 396 3731 1831
intro 3732
intro 3733
gen 3734
gen 3735
gen 3736
mp 1657 3725 3737
intro 3738
mp 1489 1831 1831
intro 3740
intro 3741
mp 1491 1831 3742
intro 3743
dne 3744
mp 1446 1831 1831
intro 3746
intro 3747
mp 1488 3745 3748
intro 3749
dne 3750
mp 306 3751 1831
intro 3752
intro 3753
gen 3754
gen 3755
gen 3756
mp 1653 3739 3757
intro 3758
= 884 5
imp 3760 89
all 3761
imp 3762 89
imp 192 121
imp 3763 3764
spec 1510 5 1831
spec 3765 1 3766
= 1380 127
imp 3768 89
all 3769
imp 3770 89
imp 3004 1361
all 3772
all 3773
= 2895 3009
imp 3775 89
all 3776
imp 3777 89
+ 3014 266
= 17 3779
imp 3780 89
all 3781
imp 3782 89
imp 3783 89
imp 3778 3784
imp 3785 89
imp 3786 89
imp 3774 3787
imp 3788 89
imp 3789 89
imp 246 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
imp 3795 89
all 3796
imp 3797 89
imp 2095 3763
imp 3798 3799
imp 3771 3800
= 1704 266
imp 3802 89
all 3803
imp 3804 89
imp 3086 1685
all 3806
all 3807
imp 3808 3523
imp 3809 89
imp 3810 89
imp 246 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3004 1685
all 3820
all 3821
imp 3822 3023
imp 3823 89
imp 3824 89
imp 246 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 1507
imp 3819 3834
imp 3805 3835
all 3836
imp 3561 1904
all 3838
all 3839
imp 3840 3580
imp 3841 89
imp 3842 89
imp 246 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
imp 3848 89
all 3849
imp 3850 89
imp 3269 1507
imp 3851 3852
imp 3557 3853
all 3854
all 3855
imp 3537 1616
imp 3857 89
imp 3858 89
imp 246 3859
imp 3860 89
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 512 2134
all 3868
all 3869
imp 3870 549
imp 3871 89
imp 3872 89
imp 246 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
imp 3881 1507
imp 3867 3882
imp 132 3883
all 3884
all 3885
all 3886
spec 1634 127 1831
spec 3887 112 3888
spec 3856 17 3889
spec 3837 5 3890
spec 3801 1 3891
mp 132 3892 1831
mp 1627 3893 1831
mp 560 3894 1831
mp 1507 3767 3895
= 0 1
imp 3897 89
imp 227 3898
spec 189 0 1831
spec 3899 1 3900
imp 2095 227
mp 1639 3417 1831
spec 3416 17 3903
spec 3902 1 3904
mp 560 3905 1831
mp 227 3901 3906
subst 2702 1 0 1831 2715
mp 3897 3907 3908
intro 3909
mp 192 3896 3910
intro 3911
intro 3912
intro 3913
intro 3914
gen 3915
gen 3916
gen 3917
gen 3918
gen 3919
mp 1648 3759 3920
intro 3921
imp 1699 89
all 3923
imp 1918 89
all 3925
imp 3926 89
spec 1515 266 1831
spec 3927 1 3928
* 127 1
= 3930 112
imp 3931 89
all 3932
imp 3933 89
* 266 1
= 3935 5
imp 3936 89
all 3937
imp 3938 89
imp 3822 3787
imp 3940 89
imp 3941 89
imp 246 3942
imp 3943 89
imp 3944 89
all 3945
imp 3946 89
imp 3947 89
all 3948
imp 3949 89
* 400 112
s 3951
+ 3952 1
= 3953 3009
imp 3954 89
all 3955
imp 3956 89
+ 3014 3951
= 17 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 89
imp 3957 3963
imp 3964 89
imp 3965 89
imp 3822 3966
imp 3967 89
imp 3968 89
imp 246 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3086 1904
all 3978
all 3979
* 314 127
s 3981
+ 3982 1
= 3983 3091
imp 3984 89
all 3985
imp 3986 89
+ 3096 3981
= 17 3988
imp 3989 89
all 3990
imp 3991 89
imp 3992 89
imp 3987 3993
imp 3994 89
imp 3995 89
imp 3980 3996
imp 3997 89
imp 3998 89
imp 246 3999
imp 4000 89
imp 4001 89
all 4002
imp 4003 89
imp 4004 89
all 4005
imp 4006 89
imp 3980 3105
imp 4008 89
imp 4009 89
imp 246 4010
imp 4011 89
imp 4012 89
all 4013
imp 4014 89
imp 4015 89
all 4016
imp 4017 89
* 127 5
= 4019 1
imp 4018 4020
imp 4007 4021
imp 3561 2134
all 4023
all 4024
imp 4025 3580
imp 4026 89
imp 4027 89
imp 246 4028
imp 4029 89
imp 4030 89
all 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
= 335 3566
imp 4037 89
all 4038
imp 4039 89
+ 3571 112
= 17 4041
imp 4042 89
all 4043
imp 4044 89
imp 4045 89
imp 4040 4046
imp 4047 89
imp 4048 89
imp 4025 4049
imp 4050 89
imp 4051 89
imp 246 4052
imp 4053 89
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
imp 4060 104
imp 4036 4061
all 4062
imp 3168 1529
imp 4064 89
imp 4065 89
imp 246 4066
imp 4067 89
imp 4068 89
all 4069
imp 4070 89
imp 4071 89
all 4072
imp 4073 89
imp 3179 104
imp 4074 4075
all 4076
all 4077
spec 1545 400 1831
spec 4078 127 4079
spec 4063 884 4080
spec 4022 17 4081
imp 1069 1904
all 4083
all 4084
* 334 5
s 4086
= 3983 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 3981
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
imp 4100 89
imp 4085 4101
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
+ 1669 314
= 169 4113
imp 4114 89
all 4115
imp 4116 89
imp 4117 1904
all 4118
all 4119
* 314 112
s 4121
+ 4122 1
+ 513 266
s 4124
* 4125 5
s 4126
= 4123 4127
imp 4128 89
all 4129
imp 4130 89
* 1 4127
+ 4132 4121
= 17 4133
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
imp 4131 4138
imp 4139 89
imp 4140 89
imp 4120 4141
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
imp 3269 4152
+ 1888 400
= 169 4154
imp 4155 89
all 4156
imp 4157 89
imp 4158 2134
all 4159
all 4160
* 405 112
s 4162
+ 4163 1
+ 1345 127
s 4165
* 4166 5
s 4167
= 4164 4168
imp 4169 89
all 4170
imp 4171 89
* 1 4168
+ 4173 4162
= 17 4174
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
imp 4172 4179
imp 4180 89
imp 4181 89
imp 4161 4182
imp 4183 89
imp 4184 89
imp 246 4185
imp 4186 89
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 2148 4193
all 4194
= 3478 3091
imp 4196 89
all 4197
imp 4198 89
+ 3096 400
= 17 4200
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
imp 4199 4205
imp 4206 89
imp 4207 89
imp 3808 4208
imp 4209 89
imp 4210 89
imp 246 4211
imp 4212 89
imp 4213 89
all 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 3840 4049
imp 4220 89
imp 4221 89
imp 246 4222
imp 4223 89
imp 4224 89
all 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
+ 2118 400
= 169 4231
imp 4232 89
all 4233
imp 4234 89
imp 4235 2221
all 4236
all 4237
+ 1669 127
s 4239
* 4240 5
s 4241
= 1557 4242
imp 4243 89
all 4244
imp 4245 89
* 1 4242
+ 4247 1555
= 17 4248
imp 4249 89
all 4250
imp 4251 89
imp 4252 89
imp 4246 4253
imp 4254 89
imp 4255 89
imp 4238 4256
imp 4257 89
imp 4258 89
imp 246 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 2235 4267
all 4268
all 4269
imp 4230 4270
imp 1551 2300
all 4272
all 4273
imp 4274 1575
imp 4275 89
imp 4276 89
imp 246 4277
imp 4278 89
imp 4279 89
all 4280
imp 4281 89
imp 4282 89
all 4283
imp 4284 89
imp 2314 4285
all 4286
all 4287
imp 2148 4288
all 4289
spec 1592 400 1831
spec 4290 266 4291
spec 4271 112 4292
mp 4219 4293 1831
spec 4195 5 4294
spec 4153 1 4295
mp 1699 4296 1831
subst 4112 1037 127 1831 4297
mp 3977 4082 4298
mp 3950 4299 1831
= 884 884
= 3930 4019
imp 4302 89
spec 4303 1 1831
refl 884
law 4305
mp 4301 4304 4306
intro 4307
subst 3939 884 17 4300 4308
mp 3934 1831 4309
intro 4310
gen 4311
mp 3924 3929 4312
intro 4313
dne 4314
mp 888 1831 4315
intro 4316
gen 4317
mp 131 1831 4318
intro 4319
dne 4320
intro 4321
intro 4322
intro 4323
gen 4324
gen 4325
gen 4326
gen 4327
gen 4328
mp 1635 3922 4329
intro 4330
imp 754 529
all 4332
all 4333
imp 4334 774
imp 4335 89
imp 4336 89
imp 246 4337
imp 4338 89
imp 4339 89
all 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
+ 405 750
= 169 4346
imp 4347 89
all 4348
imp 4349 89
imp 4350 529
all 4351
all 4352
+ 400 425
s 4354
* 4355 5
s 4356
= 1557 4357
imp 4358 89
all 4359
imp 4360 89
* 1 4357
+ 4362 1555
= 17 4363
imp 4364 89
all 4365
imp 4366 89
imp 4367 89
imp 4361 4368
imp 4369 89
imp 4370 89
imp 4353 4371
imp 4372 89
imp 4373 89
imp 246 4374
imp 4375 89
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
all 4380
imp 4381 89
imp 4345 4382
all 4383
imp 1588 4384
all 4385
imp 250 421
all 4387
all 4388
imp 4389 348
imp 4390 89
imp 4391 89
imp 246 4392
imp 4393 89
imp 4394 89
all 4395
imp 4396 89
imp 4397 89
all 4398
imp 4399 89
+ 314 0
= 169 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 421
all 4406
all 4407
* 127 112
s 4409
+ 4410 1
+ 266 0
s 4412
* 4413 5
s 4414
= 4411 4415
imp 4416 89
all 4417
imp 4418 89
* 1 4415
+ 4420 4409
= 17 4421
imp 4422 89
all 4423
imp 4424 89
imp 4425 89
imp 4419 4426
imp 4427 89
imp 4428 89
imp 4408 4429
imp 4430 89
imp 4431 89
imp 246 4432
imp 4433 89
imp 4434 89
all 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4400 4440
all 4441
ind 1588
+ 405 0
= 169 4444
imp 4445 89
all 4446
imp 4447 89
imp 4448 529
all 4449
all 4450
+ 400 0
s 4452
* 4453 5
s 4454
= 335 4455
imp 4456 89
all 4457
imp 4458 89
* 1 4455
+ 4460 112
= 17 4461
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 4459 4466
imp 4467 89
imp 4468 89
imp 4451 4469
imp 4470 89
imp 4471 89
imp 246 4472
imp 4473 89
imp 4474 89
all 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
= 1 69
= 70 17
imp 250 529
all 4483
all 4484
imp 4485 348
imp 4486 89
imp 4487 89
imp 246 4488
imp 4489 89
imp 4490 89
all 4491
imp 4492 89
imp 4493 89
all 4494
imp 4495 89
imp 4496 723
spec 725 112 1831
spec 4497 1 4498
mp 4400 4499 1831
subst 2702 1 51 4500 2715
spec 53 5 1831
subst 4482 51 1 4501 4502
refl 59
law 4504
subst 4481 59 5 4503 4505
imp 1069 529
all 4507
all 4508
= 2895 4087
imp 4510 89
all 4511
imp 4512 89
+ 4092 266
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 4509 4522
imp 4523 89
imp 4524 89
imp 246 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
+ 17 0
= 1 1990
add0 17
law 4536
refl 4534
law 4538
subst 4535 4534 17 4537 4539
subst 4533 17 4534 4540 1831
subst 4480 5 59 4506 4541
intro 4542
gen 4543
mp 4442 4443 4544
* 1 266
= 5 4546
imp 4547 89
imp 2767 4548
imp 4549 89
imp 4550 89
all 4551
imp 2966 1361
all 4553
all 4554
= 335 2975
imp 4556 89
all 4557
imp 4558 89
+ 2980 112
= 17 4560
imp 4561 89
all 4562
imp 4563 89
imp 4564 89
imp 4559 4565
imp 4566 89
imp 4567 89
imp 4555 4568
imp 4569 89
imp 4570 89
imp 246 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 2894 2084
imp 4580 89
imp 4581 89
imp 246 4582
imp 4583 89
imp 4584 89
all 4585
imp 4586 89
imp 4587 89
all 4588
imp 4589 89
= 5 2887
imp 4591 89
imp 4590 4592
imp 4593 89
imp 4594 89
all 4595
imp 4596 89
imp 4579 4597
imp 2922 774
imp 4599 89
imp 4600 89
imp 246 4601
imp 4602 89
imp 4603 89
all 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
* 1 314
= 5 4610
imp 4611 89
imp 3269 4612
imp 4613 89
imp 4614 89
all 4615
imp 4616 89
imp 4609 4617
all 4618
spec 810 127 1831
spec 4619 5 4620
spec 4598 1 4621
mp 4345 4622 1831
+ 513 2962
= 169 4624
imp 4625 89
all 4626
imp 4627 89
imp 4628 1361
all 4629
all 4630
* 400 127
s 4632
+ 4633 1
+ 314 533
s 4635
* 4636 5
s 4637
= 4634 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 4632
= 17 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 4651 89
imp 4631 4652
imp 4653 89
imp 4654 89
imp 246 4655
imp 4656 89
imp 4657 89
all 4658
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
+ 1345 3047
= 169 4664
imp 4665 89
all 4666
imp 4667 89
imp 4668 1685
all 4669
all 4670
s 4346
* 4672 5
s 4673
= 335 4674
imp 4675 89
all 4676
imp 4677 89
* 1 4674
+ 4679 112
= 17 4680
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
imp 4678 4685
imp 4686 89
imp 4687 89
imp 4671 4688
imp 4689 89
imp 4690 89
imp 246 4691
imp 4692 89
imp 4693 89
all 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
* 884 266
* 4019 400
= 4701 1
* 112 4546
* 127 693
= 4704 3930
refl 5
law 4706
subst 1775 5 4546 1831 4707
refl 4703
law 4709
subst 4705 4546 5 4708 4710
* 1 1219
= 1 4704
= 4704 1
* 800 266
* 457 1
* 5 3930
= 4716 4717
spec 86 1 1831
spec 85 112 4719
spec 4718 266 4720
= 4701 2887
* 1 127
= 3930 4723
spec 66 112 1831
spec 4724 1 4725
refl 4700
law 4727
subst 4722 884 800 4726 4728
= 1 4701
* 4019 1
* 127 59
= 4731 4732
* 266 5
* 4734 1
* 266 59
= 4735 4736
all 4737
spec 86 112 1831
spec 4738 1 4739
spec 4733 266 4740
subst 4730 4700 4703 4741 4728
subst 4714 4700 4715 4729 4742
subst 4714 4715 4712 4721 4743
subst 4713 4703 4712 4744 4710
subst 4702 4715 4712 4721 4729
subst 4702 4712 4703 4745 4746
subst 4702 4703 148 4711 4747
imp 1069 1685
all 4749
all 4750
* 3981 513
s 4752
+ 4753 1
= 4754 4087
imp 4755 89
all 4756
imp 4757 89
+ 4092 4752
= 17 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4758 4764
imp 4765 89
imp 4766 89
imp 4751 4767
imp 4768 89
imp 4769 89
imp 246 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
imp 4775 89
all 4776
imp 4777 89
s 133
+ 127 168
+ 266 112
s 4781
= 4782 1
+ 17 127
+ 51 4784
+ 266 334
= 1 4786
= 4786 1
+ 51 17
+ 127 4789
+ 266 1982
= 4791 1
+ 51 133
+ 51 4781
= 4794 223
+ 1 266
= 1380 4796
spec 15 127 1831
spec 4797 17 4798
refl 4793
law 4800
subst 4795 133 4784 4799 4801
+ 266 223
+ 51 1380
= 4803 4804
+ 400 8
+ 5 1704
= 4806 4807
all 4808
spec 34 127 1831
spec 4809 51 4810
spec 4805 17 4811
subst 4792 4793 4785 4802 4812
= 4786 1380
= 334 1
+ 1 112
= 113 4816
spec 15 17 1831
spec 4817 51 4818
= 1 1781
= 1781 1
s 4534
= 1991 193
refl 4822
law 4824
subst 4823 4534 17 4537 4825
addS 17 0
law 4827
subst 4821 4822 168 4826 4828
refl 1949
law 4830
subst 4820 1949 168 4829 4831
subst 4815 1949 4789 4819 4832
refl 4780
law 4834
subst 4814 168 4789 4833 4835
subst 4788 4790 4785 4813 4836
subst 4787 4780 4785 4837 4835
+ 4784 51
+ 112 266
+ 4840 51
= 4841 1
+ 51 127
+ 17 4843
+ 112 223
+ 51 113
= 4845 4846
+ 127 8
+ 5 128
= 4848 4849
all 4850
spec 34 17 1831
spec 4851 51 4852
spec 4847 127 4853
+ 17 1833
+ 112 1792
= 4856 113
spec 4797 51 4798
refl 4855
law 4859
subst 4857 1833 4843 4858 4860
+ 4840 1
+ 112 1380
= 4862 4863
+ 127 5
+ 4865 1
= 4866 4848
all 4867
spec 23 17 1831
spec 4868 127 4869
spec 4864 51 4870
subst 4842 4855 4844 4861 4871
subst 4842 4844 4785 4854 4872
s 4784
= 1 4841
+ 4784 0
s 4876
+ 4840 0
s 4878
= 4879 193
add0 4784
law 4881
refl 4877
law 4883
subst 4880 4876 4784 4882 4884
addS 4784 0
law 4886
subst 4842 4877 4874 4885 4887
refl 4839
law 4889
subst 4875 4839 4874 4888 4890
= 4782 193
refl 4779
law 4893
subst 4892 133 4784 4799 4894
subst 4783 4874 4839 4891 4895
subst 4783 4839 4785 4873 4896
subst 4783 4785 4780 4838 4897
+ 513 314
= 169 4899
imp 4900 89
all 4901
imp 4902 89
imp 4903 1361
all 4904
all 4905
+ 314 266
s 4907
* 4908 5
s 4909
= 3953 4910
imp 4911 89
all 4912
imp 4913 89
* 1 4910
+ 4915 3951
= 17 4916
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
imp 4914 4921
imp 4922 89
imp 4923 89
imp 4906 4924
imp 4925 89
imp 4926 89
imp 246 4927
imp 4928 89
imp 4929 89
all 4930
imp 4931 89
imp 4932 89
all 4933
imp 4934 89
+ 1345 405
= 169 4936
imp 4937 89
all 4938
imp 4939 89
imp 4940 1685
all 4941
all 4942
s 1547
* 4944 5
s 4945
= 335 4946
imp 4947 89
all 4948
imp 4949 89
* 1 4946
+ 4951 112
= 17 4952
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
imp 4950 4957
imp 4958 89
imp 4959 89
imp 4943 4960
imp 4961 89
imp 4962 89
imp 246 4963
imp 4964 89
imp 4965 89
all 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
s 4936
= 169 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 1685
all 4977
all 4978
s 4944
* 4980 5
s 4981
= 2925 4982
imp 4983 89
all 4984
imp 4985 89
* 1 4982
+ 4987 2923
= 17 4988
imp 4989 89
all 4990
imp 4991 89
imp 4992 89
imp 4986 4993
imp 4994 89
imp 4995 89
imp 4979 4996
imp 4997 89
imp 4998 89
imp 246 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 4971 5007
imp 754 1904
all 5009
all 5010
= 3272 760
imp 5012 89
all 5013
imp 5014 89
+ 765 3270
= 17 5016
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
imp 5015 5021
imp 5022 89
imp 5023 89
imp 5011 5024
imp 5025 89
imp 5026 89
imp 246 5027
imp 5028 89
imp 5029 89
all 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 1918 5035
all 5036
spec 1248 266 1831
spec 5037 133 5038
spec 5008 884 5039
= 4123 4946
imp 5041 89
all 5042
imp 5043 89
+ 4951 4121
= 17 5045
imp 5046 89
all 5047
imp 5048 89
imp 5049 89
imp 5044 5050
imp 5051 89
imp 5052 89
imp 4943 5053
imp 5054 89
imp 5055 89
imp 246 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 5061 89
all 5062
imp 5063 89
imp 4590 5064
spec 5065 1 1831
mp 2767 5066 1831
mp 4935 5040 5067
subst 4778 4779 4780 4898 5068
subst 4699 4700 148 4748 5069
intro 5070
mp 4547 1831 1831
intro 5072
intro 5073
mp 4549 1831 5074
intro 5075
dne 5076
mp 4547 5071 5077
intro 5078
mp 2767 1831 1831
intro 5080
intro 5081
mp 4549 1831 5082
intro 5083
dne 5084
mp 2767 5079 5085
intro 5086
mp 4550 5087 1831
mp 4663 1831 5088
intro 5089
gen 5090
mp 4552 4623 5091
intro 5092
dne 5093
intro 5094
gen 5095
intro 5096
gen 5097
mp 4386 4545 5098
intro 5099
gen 5100
gen 5101
gen 5102
mp 1593 4331 5103
intro 5104
imp 2966 421
all 5106
all 5107
= 565 2975
imp 5109 89
all 5110
imp 5111 89
+ 2980 127
= 17 5113
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
imp 5112 5118
imp 5119 89
imp 5120 89
imp 5108 5121
imp 5122 89
imp 5123 89
imp 246 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5129 89
all 5130
imp 5131 89
imp 5108 4568
imp 5133 89
imp 5134 89
imp 246 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 104
imp 5132 5144
all 5145
all 5146
imp 1544 5147
all 5148
= 565 233
imp 5150 89
all 5151
imp 5152 89
+ 238 127
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 333 5162
imp 5163 89
imp 5164 89
imp 246 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 359 104
imp 5173 5174
all 5175
all 5176
ind 1544
imp 4400 723
spec 725 17 1831
spec 5179 1 5180
mp 359 5181 1831
subst 2702 1 51 5182 2715
spec 5179 5 5180
mp 5173 5184 1831
subst 1961 51 1 5183 5185
intro 5186
intro 5187
gen 5188
gen 5189
mp 5177 5178 5190
imp 1600 2084
imp 5192 89
imp 5193 89
imp 246 5194
imp 5195 89
imp 5196 89
all 5197
imp 5198 89
imp 5199 89
all 5200
imp 5201 89
= 17 4723
imp 5203 89
imp 5202 5204
imp 5205 89
imp 5206 89
all 5207
imp 3051 529
all 5209
all 5210
= 335 3057
imp 5212 89
all 5213
imp 5214 89
+ 3062 112
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5215 5221
imp 5222 89
imp 5223 89
imp 5211 5224
imp 5225 89
imp 5226 89
imp 246 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 3774 3023
imp 5236 89
imp 5237 89
imp 246 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 4548
imp 5247 89
imp 5248 89
all 5249
imp 5250 89
imp 5235 5251
imp 754 1361
all 5253
all 5254
imp 5255 774
imp 5256 89
imp 5257 89
imp 246 5258
imp 5259 89
imp 5260 89
all 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 512 1685
all 5267
all 5268
imp 5269 549
imp 5270 89
imp 5271 89
imp 246 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 4592
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
imp 5266 5285
all 5286
spec 810 112 1831
spec 5287 17 5288
spec 5252 5 5289
mp 5132 5290 1831
= 17 4546
imp 5292 89
imp 5246 5293
imp 5294 89
imp 5295 89
all 5296
imp 5211 3071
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
imp 3134 1361
all 5309
all 5310
= 335 3140
imp 5312 89
all 5313
imp 5314 89
+ 3145 112
= 17 5316
imp 5317 89
all 5318
imp 5319 89
imp 5320 89
imp 5315 5321
imp 5322 89
imp 5323 89
imp 5311 5324
imp 5325 89
imp 5326 89
imp 246 5327
imp 5328 89
imp 5329 89
all 5330
imp 5331 89
imp 5332 89
all 5333
imp 5334 89
imp 3808 3105
imp 5336 89
imp 5337 89
imp 246 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
imp 5343 89
all 5344
imp 5345 89
imp 5346 4592
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 5335 5351
spec 4619 112 4620
spec 5352 5 5353
mp 5308 5354 1831
= 112 17
= 127 1
* 17 400
= 5358 1
mp 5292 1831 1831
intro 5360
intro 5361
mp 5294 1831 5362
intro 5363
dne 5364
subst 3670 17 4546 5365 3682
= 5358 2887
= 565 3009
imp 5368 89
all 5369
imp 5370 89
+ 3014 127
= 17 5372
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
imp 5371 5377
imp 5378 89
imp 5379 89
imp 3774 5380
imp 5381 89
imp 5382 89
imp 246 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
= 2895 3091
imp 5392 89
all 5393
imp 5394 89
+ 3096 266
= 17 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5395 5401
imp 5402 89
imp 5403 89
imp 3808 5404
imp 5405 89
imp 5406 89
imp 246 5407
imp 5408 89
imp 5409 89
all 5410
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5346 1961
imp 5415 5416
imp 4230 104
imp 3851 5418
all 5419
spec 5420 5 1831
spec 5417 1 5421
= 112 267
imp 5423 89
imp 5391 5424
mp 5391 1831 1831
intro 5426
intro 5427
mp 5425 1831 5428
intro 5429
dne 5430
mp 5391 5422 5431
mp 5246 1831 1831
intro 5433
intro 5434
mp 5294 1831 5435
intro 5436
dne 5437
mp 5246 5432 5438
refl 267
law 5440
subst 5367 5 1 5439 5441
subst 5359 4546 17 5366 5442
mp 5423 1831 1831
intro 5444
intro 5445
mp 5425 1831 5446
intro 5447
dne 5448
subst 5357 267 17 5443 5449
mp 5356 1831 5450
intro 5451
gen 5452
mp 5297 5355 5453
intro 5454
dne 5455
mp 37 1831 5456
intro 5457
gen 5458
mp 5208 5291 5459
intro 5460
dne 5461
intro 5462
intro 5463
gen 5464
gen 5465
intro 5466
gen 5467
mp 5149 5191 5468
gen 5469
mp 1546 5105 5470
intro 5471
imp 785 89
all 5473
imp 5474 89
imp 1514 5475
all 5476
imp 722 89
all 5478
imp 5479 89
ind 1514
spec 5478 51 1831
spec 301 1 1831
mp 301 5482 5483
intro 5484
mp 5480 5481 5485
imp 5143 89
all 5487
imp 5488 89
* 1 17
spec 5487 5490 1831
* 112 400
s 5492
+ 5493 1
= 5494 2975
imp 5495 89
all 5496
imp 5497 89
+ 2980 5492
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 5108 5507
imp 5508 89
imp 5509 89
imp 246 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 799 5518
* 112 314
s 5520
+ 5521 1
= 5522 760
imp 5523 89
all 5524
imp 5525 89
+ 765 5520
= 17 5527
imp 5528 89
all 5529
imp 5530 89
imp 5531 89
imp 5526 5532
imp 5533 89
imp 5534 89
imp 4334 5535
imp 5536 89
imp 5537 89
imp 246 5538
imp 5539 89
imp 5540 89
all 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 1461 5546
all 5547
spec 1248 17 1831
spec 5548 5 5549
spec 5519 1 5550
mp 833 5551 1831
mp 1245 5491 5552
intro 5553
mp 5489 1831 5554
intro 5555
gen 5556
mp 1513 1831 5557
intro 5558
dne 5559
intro 5560
gen 5561
mp 5477 5486 5562
gen 5563
mp 1516 5472 5564
intro 5565
+ 148 1
= 5567 17
imp 5568 89
all 5569
imp 5570 89
= 113 148
imp 5572 89
all 5573
imp 5574 89
= 128 146
imp 5576 89
all 5577
imp 5578 89
= 147 5
imp 5580 89
all 5581
imp 5582 89
imp 5583 1117
imp 5579 5584
imp 108 2485
imp 2513 5586
all 5587
spec 125 17 1831
spec 5588 70 5589
spec 5585 5 5590
= 128 4019
imp 5592 89
all 5593
imp 5594 89
imp 227 5595
spec 905 17 1831
spec 5596 1 5597
imp 3898 227
imp 97 5599
spec 210 0 1831
spec 5600 1 5601
spec 97 1 1831
mp 97 5602 5603
refl 0
law 5605
subst 191 0 1 1831 5606
mp 191 1831 5607
intro 5608
mp 3898 5604 5609
mp 227 5598 5610
mp 5575 5591 5611
= 148 1
imp 5613 5583
spec 110 70 1831
spec 5614 5 5615
mp 1504 5616 1831
mp 5571 5612 5617
intro 5618
* 17 0
mul0 17
law 5621
= 148 884
refl 70
law 5624
subst 5623 1 0 1831 5625
subst 5613 5620 0 5622 5626
= 1 148
subst 5628 70 5 1831 5625
subst 1961 70 0 5627 5629
mp 398 1831 5630
intro 5631
mp 192 5619 5632
mp 117 1831 5633
intro 5634
gen 5635
mp 1506 1831 5636
intro 5637
dne 5638
intro 5639
intro 5640
gen 5641
gen 5642
mp 1511 5566 5643
intro 5644
mp 1486 1831 1831
intro 5646
intro 5647
mp 1488 3745 5648
intro 5649
dne 5650
mp 388 5651 1831
mp 313 5652 1831
intro 5653
intro 5654
intro 5655
gen 5656
gen 5657
gen 5658
mp 1503 5645 5659
intro 5660
imp 306 89
imp 1296 89
spec 228 1 1831
spec 3235 1 3240
mp 3233 5665 3242
mp 1253 5666 1831
mp 227 5664 5667
imp 1447 1391
imp 5669 89
imp 5670 89
all 5671
imp 5672 89
imp 5673 89
all 5674
imp 5675 89
imp 388 5676
imp 497 5677
imp 5678 89
imp 397 5679
imp 5680 89
imp 5681 89
imp 1780 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
= 335 267
imp 5688 89
all 5689
imp 5690 89
imp 5691 89
imp 456 5692
imp 5693 89
imp 5694 89
imp 1461 5695
imp 5696 89
imp 5697 89
all 5698
imp 5699 89
imp 392 5700
imp 497 5701
imp 5702 89
imp 399 5703
imp 5704 89
imp 5705 89
imp 1780 5706
imp 5707 89
imp 5708 89
all 5709
= 335 693
imp 5711 89
all 5712
imp 5713 89
imp 5714 89
imp 456 5715
imp 5716 89
imp 5717 89
imp 1375 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 392 5723
imp 1667 5724
imp 5725 89
imp 399 5726
imp 5727 89
imp 5728 89
imp 1832 5729
imp 5730 89
imp 5731 89
all 5732
imp 5733 89
spec 1336 17 1831
spec 5734 1 5735
imp 1447 1715
imp 5737 89
imp 5738 89
all 5739
imp 5740 89
imp 5741 89
all 5742
imp 5743 89
imp 497 5744
imp 1667 5745
imp 5746 89
imp 1780 5747
imp 5748 89
imp 5749 89
imp 1832 5750
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 507 191
= 565 693
imp 5757 89
all 5758
imp 5759 89
imp 5760 89
imp 564 5761
imp 5762 89
imp 5763 89
imp 1375 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
imp 501 5769
imp 1667 5770
imp 5771 89
imp 5756 5772
imp 5773 89
imp 5774 89
imp 1832 5775
imp 5776 89
imp 5777 5769
imp 501 5778
imp 1667 5779
= 335 315
imp 5781 89
all 5782
imp 5783 89
imp 5784 89
imp 456 5785
imp 5786 89
imp 5787 89
imp 1699 5788
imp 5789 89
imp 5790 89
all 5791
imp 5792 89
imp 392 5793
imp 1887 5794
imp 5795 89
imp 399 5796
imp 5797 89
imp 5798 89
imp 1883 5799
imp 5800 89
imp 5801 5793
imp 392 5802
imp 1887 5803
all 5804
spec 483 112 1831
spec 5805 5 5806
spec 5780 1 5807
mp 497 5808 1831
= 231 168
imp 5810 89
all 5811
imp 5812 89
= 231 6
imp 5814 89
all 5815
imp 5816 89
imp 5817 227
spec 898 51 1831
spec 5818 5 5819
subst 1253 17 6 1831 1831
mp 5813 5820 5821
mp 392 5809 5822
mp 5708 5823 1831
imp 2809 89
all 5825
imp 5826 89
imp 1661 1254
imp 1344 1715
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 497 5836
imp 1667 5837
imp 5838 89
imp 1342 5839
imp 5840 89
imp 5841 89
imp 5828 5842
imp 5843 89
spec 5825 6 1831
= 168 0
imp 1882 5846
imp 1661 5846
= 6 425
imp 5849 2372
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
imp 1667 5857
imp 1887 5858
imp 5859 89
imp 5848 5860
imp 5861 89
imp 5862 89
imp 5847 5863
imp 5864 89
imp 1384 5865
imp 1379 5866
imp 2767 5867
imp 1667 5868
imp 1887 5869
imp 2103 1254
imp 1882 1254
imp 1344 2427
imp 5873 89
imp 5874 89
all 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 1887 5880
imp 2113 5881
imp 5882 89
imp 5872 5883
imp 5884 89
imp 5885 89
imp 5871 5886
imp 5887 89
imp 1708 5888
imp 1703 5889
imp 1699 5890
imp 1887 5891
imp 2113 5892
all 5893
= 113 406
imp 5895 89
all 5896
imp 5897 89
imp 2190 1254
= 1380 1346
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 1379 5904
imp 5905 89
imp 5906 89
imp 2235 5907
imp 5908 89
imp 5909 89
imp 1344 5910
imp 5911 89
imp 5912 89
all 5913
imp 5914 89
imp 5915 89
all 5916
imp 5917 89
imp 388 5918
imp 2200 5919
imp 5920 89
imp 1343 5921
imp 5922 89
imp 5923 89
imp 5899 5924
imp 5925 89
imp 5898 5926
imp 1000 5927
imp 1918 5928
imp 388 5929
imp 2200 5930
all 5931
all 5932
spec 1415 127 1831
spec 5933 112 5934
spec 5894 5 5935
spec 5870 1 5936
mp 1667 5937 1831
mp 497 5938 1831
mp 1461 5939 1831
refl 112
law 5941
subst 2703 112 168 1831 5942
spec 175 1 1831
spec 174 17 5944
mp 456 5945 1831
subst 186 168 112 5943 5946
mp 1465 5940 5947
= 8 5358
imp 5949 89
all 5950
imp 5951 89
subst 5952 168 112 5943 1831
mp 1469 5948 5953
mp 5844 5845 5954
intro 5955
intro 5956
mp 5691 1831 1831
intro 5958
intro 5959
mp 5693 1831 5960
intro 5961
dne 5962
mp 5691 5957 5963
intro 5964
mp 456 1831 1831
intro 5966
intro 5967
mp 5693 1831 5968
intro 5969
dne 5970
mp 456 5965 5971
intro 5972
mp 5694 1831 1831
intro 5974
intro 5975
mp 5696 1831 5976
intro 5977
dne 5978
mp 5694 5973 5979
intro 5980
mp 1461 1831 1831
intro 5982
intro 5983
mp 5696 1831 5984
intro 5985
dne 5986
mp 1461 5981 5987
intro 5988
mp 5697 5989 1831
mp 5827 1831 5990
intro 5991
gen 5992
mp 5699 5824 5993
intro 5994
dne 5995
mp 5755 1831 5996
intro 5997
gen 5998
mp 5710 5736 5999
intro 6000
dne 6001
mp 5687 1831 6002
intro 6003
gen 6004
mp 196 5668 6005
intro 6006
dne 6007
intro 6008
spec 221 1 1831
spec 220 51 6010
mp 5663 6011 1831
mp 1253 6009 6012
intro 6013
imp 914 1000
spec 221 5 1831
spec 6015 51 6016
mp 5662 6017 1831
mp 313 6014 6018
mp 1495 1831 6019
intro 6020
spec 1493 0 1831
imp 396 307
= 113 267
imp 6024 89
all 6025
imp 6026 89
imp 6027 89
imp 1000 6028
imp 6029 89
imp 6030 89
imp 1461 6031
imp 6032 89
imp 6033 89
imp 1254 6034
imp 6035 89
imp 6036 89
all 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 1253 6042
imp 388 6043
imp 6044 89
imp 1297 6045
imp 6046 89
imp 6047 89
imp 6023 6048
imp 6049 89
imp 1296 6050
spec 1441 5 1831
spec 6051 1 6052
mp 1296 6053 1831
mp 1439 6022 6054
intro 6055
mp 1495 1831 6056
intro 6057
mp 5663 6021 6058
intro 6059
dne 6060
mp 1495 1831 6061
intro 6062
imp 396 6050
spec 1444 5 1831
spec 6064 1 6065
mp 306 6066 1831
mp 1439 6022 6067
intro 6068
mp 1495 1831 6069
intro 6070
mp 5662 6063 6071
intro 6072
dne 6073
gen 6074
gen 6075
mp 1497 5661 6076
intro 6077
intro 5606
mp 308 1831 6079
mp 1297 1831 6079
= 231 51
imp 6082 89
all 6083
imp 6084 89
spec 181 51 1831
imp 121 1253
imp 388 6087
imp 108 1253
imp 313 6089
all 6090
spec 125 230 1831
spec 6091 5 6092
spec 6088 51 6093
mp 313 6094 1831
mp 306 6095 1831
mp 6085 6086 6096
intro 6097
dne 6098
intro 6099
intro 6100
mp 1433 6081 6101
intro 6102
mp 1436 6080 6103
intro 6104
intro 6105
gen 6106
gen 6107
mp 1445 6078 6108
intro 6109
spec 6091 1 6092
spec 6090 51 6111
mp 1253 6112 1831
mp 1296 6113 1831
mp 6085 6086 6114
intro 6115
dne 6116
intro 6117
intro 6118
mp 1433 6081 6119
intro 6120
mp 1436 6080 6121
intro 6122
intro 6123
gen 6124
gen 6125
mp 1442 6110 6126
intro 6127
imp 2485 1253
imp 1667 6129
spec 6091 112 6092
spec 6130 51 6131
mp 497 6132 1831
mp 505 6133 1831
mp 6085 6086 6134
intro 6135
dne 6136
intro 6137
mp 1342 1831 6138
imp 1117 1253
imp 497 6140
spec 6091 17 6092
spec 6141 51 6142
mp 388 6143 1831
mp 396 6144 1831
mp 6085 6086 6145
intro 6146
dne 6147
intro 6148
mp 1343 1831 6149
= 168 168
imp 560 1473
imp 6152 89
imp 6153 89
imp 6151 6154
imp 6155 89
imp 6156 89
all 6157
imp 6158 89
spec 1397 5 1831
= 6 6
imp 6161 1423
imp 6162 89
spec 6157 1 1831
mp 6161 1831 3252
mp 452 1831 1831
mp 1000 1831 1831
mp 1341 6167 1831
intro 6168
mp 1419 6166 6169
intro 6170
mp 1422 6165 6171
intro 6172
mp 6163 6164 6173
intro 6174
mp 6159 6160 6175
intro 6176
intro 6177
intro 6178
mp 1401 6150 6179
intro 6180
mp 1404 6139 6181
intro 6182
intro 6183
intro 6184
intro 6185
intro 6186
intro 6187
gen 6188
gen 6189
gen 6190
gen 6191
mp 1416 6128 6192
intro 6193
spec 198 1 1831
mp 192 6195 1831
imp 1461 573
imp 6197 89
imp 6198 89
all 6199
imp 6200 89
imp 501 6201
imp 497 6202
imp 6203 89
imp 5756 6204
imp 6205 89
imp 6206 89
imp 1780 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
subst 1775 5 193 1831 4707
= 1265 693
imp 6214 89
all 6215
imp 6216 89
imp 6217 89
imp 1263 6218
imp 6219 89
imp 6220 89
imp 1375 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 1259 6226
imp 1667 6227
imp 6228 89
imp 1255 6229
imp 6230 89
imp 6231 89
imp 1832 6232
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
spec 1291 17 1831
imp 396 89
spec 2741 51 2742
mp 6239 6240 1831
mp 388 6238 6241
spec 6237 1 6242
subst 5734 193 5 6213 6243
mp 6212 1831 6244
intro 6245
gen 6246
mp 196 6196 6247
intro 6248
dne 6249
mp 1335 1831 6250
intro 6251
spec 1333 0 1831
imp 4400 865
imp 6254 89
imp 6255 89
all 6256
imp 6257 89
imp 227 6258
imp 388 6259
imp 6260 89
imp 309 6261
imp 6262 89
imp 6263 89
imp 6023 6264
imp 6265 89
spec 1328 5 1831
subst 6266 0 1 3908 6267
mp 381 6253 6268
intro 6269
mp 1335 1831 6270
intro 6271
mp 192 6252 6272
intro 6273
dne 6274
mp 1335 1831 6275
intro 6276
imp 396 6266
spec 1331 5 1831
spec 6278 1 6279
mp 306 6280 1831
mp 381 6253 6281
intro 6282
mp 1335 1831 6283
intro 6284
mp 5662 6277 6285
intro 6286
dne 6287
gen 6288
gen 6289
mp 1337 6194 6290
intro 6291
mp 309 1831 6079
mp 375 6293 6101
intro 6294
mp 378 6080 6295
intro 6296
intro 6297
gen 6298
gen 6299
mp 1332 6292 6300
intro 6301
mp 1298 1831 6079
spec 181 0 1831
= 2 0
imp 6305 89
all 6306
imp 6307 89
imp 97 227
imp 1302 6309
spec 3238 0 3239
spec 6310 0 6311
mp 1302 6312 1831
spec 92 0 1831
mp 6308 6313 6314
mp 1302 6304 6315
intro 6316
dne 6317
intro 6318
intro 6319
mp 1322 6303 6320
intro 6321
mp 1325 6081 6322
intro 6323
gen 6324
mp 1329 6302 6325
intro 6326
s 6
= 6328 0
imp 6329 191
= 223 270
imp 6331 89
all 6332
imp 6333 89
= 8 1264
imp 6335 89
all 6336
imp 6337 89
s 1264
+ 6339 1
= 6340 457
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
imp 6347 89
imp 452 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6334 6353
imp 388 6354
imp 6355 89
imp 6330 6356
imp 6357 89
imp 6358 89
imp 397 6359
imp 6360 89
imp 6361 89
all 6362
imp 6363 89
imp 1289 6364
all 6365
= 51 0
imp 6367 191
= 223 51
imp 6369 89
all 6370
imp 6371 89
= 231 360
imp 6373 89
all 6374
imp 6375 89
imp 6376 89
imp 1296 6377
imp 6378 89
imp 6379 89
imp 833 6380
imp 6381 89
imp 6382 89
all 6383
imp 6384 89
imp 6372 6385
imp 313 6386
imp 6387 89
imp 6368 6388
imp 6389 89
imp 6390 89
imp 1446 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
ind 1289
imp 6367 307
= 231 1307
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
imp 1296 6403
imp 6404 89
imp 6405 89
imp 722 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6372 6411
imp 1253 6412
imp 6413 89
imp 6398 6414
imp 6415 89
imp 6416 89
imp 1297 6417
imp 6418 89
spec 6394 0 1831
spec 383 1 1831
spec 382 51 6421
mp 1253 6422 1831
mp 6419 6420 6423
intro 6424
mp 6396 6397 6425
= 270 0
imp 6427 191
= 223 1264
imp 6429 89
all 6430
imp 6431 89
= 8 758
imp 6433 89
all 6434
imp 6435 89
s 758
+ 6437 1
= 6438 267
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6436 6443
imp 6444 89
imp 6445 89
imp 1461 6446
imp 6447 89
imp 6448 89
all 6449
imp 6450 89
imp 6432 6451
imp 497 6452
imp 6453 89
imp 6428 6454
imp 6455 89
imp 6456 89
imp 1780 6457
imp 6458 89
imp 6459 89
all 6460
imp 6461 89
= 223 334
imp 6463 89
all 6464
imp 6465 89
imp 5846 191
= 8 425
imp 6468 89
all 6469
imp 6470 89
+ 758 1
= 6472 267
imp 6473 89
all 6474
imp 6475 89
imp 6476 89
imp 6471 6477
imp 6478 89
imp 6479 89
imp 1461 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 6466 6485
imp 497 6486
imp 6487 89
imp 6467 6488
imp 6489 89
imp 6490 89
imp 1780 6491
imp 6492 89
imp 6493 6485
imp 6466 6494
imp 497 6495
imp 5731 5723
imp 392 6497
imp 1667 6498
all 6499
spec 483 17 1831
spec 6500 6 6501
spec 6496 1 6502
mp 388 6503 1831
spec 488 5 1831
mp 1259 6504 6505
mp 1286 6506 1831
= 1264 0
imp 6508 191
= 223 758
imp 6510 89
all 6511
imp 6512 89
= 8 2973
imp 6514 89
all 6515
imp 6516 89
s 2973
+ 6518 1
= 6519 693
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
imp 6517 6524
imp 6525 89
imp 6526 89
imp 1375 6527
imp 6528 89
imp 6529 89
all 6530
imp 6531 89
imp 6513 6532
imp 1667 6533
imp 6534 89
imp 6509 6535
imp 6536 89
imp 6537 89
imp 1832 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6427 1254
imp 2966 529
all 6545
all 6546
imp 6547 4568
imp 6548 89
imp 6549 89
imp 246 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 6446
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6432 6563
imp 497 6564
imp 6565 89
imp 6544 6566
imp 6567 89
imp 6568 89
imp 1342 6569
imp 6570 89
spec 6541 6 1831
imp 191 5846
imp 3051 1361
all 6574
all 6575
imp 6576 5224
imp 6577 89
imp 6578 89
imp 246 6579
imp 6580 89
imp 6581 89
all 6582
imp 6583 89
imp 6584 89
all 6585
imp 6586 89
= 169 693
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
imp 204 6592
imp 6593 89
imp 6594 89
imp 6587 6595
imp 6596 89
imp 6597 89
all 6598
imp 6599 89
imp 227 6600
imp 1667 6601
imp 6602 89
imp 6573 6603
imp 6604 89
imp 6605 89
imp 5848 6606
imp 6607 89
+ 457 1
= 6609 1264
imp 6610 89
all 6611
imp 6612 89
* 17 266
+ 6614 1
= 6615 5
imp 6616 89
all 6617
imp 6618 89
= 8 6614
imp 6620 89
all 6621
imp 6622 89
= 457 1
imp 6623 6624
imp 6619 6625
spec 214 800 1831
spec 6626 270 6627
= 6438 5
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6633 6436
spec 492 270 1831
spec 6634 800 6635
mp 6345 6636 1831
mp 6613 6628 6637
mp 1269 6638 1831
imp 754 421
all 6640
all 6641
= 5494 760
imp 6643 89
all 6644
imp 6645 89
+ 765 5492
= 17 6647
imp 6648 89
all 6649
imp 6650 89
imp 6651 89
imp 6646 6652
imp 6653 89
imp 6654 89
imp 6642 6655
imp 6656 89
imp 6657 89
imp 246 6658
imp 6659 89
imp 6660 89
all 6661
imp 6662 89
imp 6663 89
all 6664
imp 6665 89
imp 6558 6608
imp 1667 6667
= 169 315
imp 6669 89
all 6670
imp 6671 89
imp 6672 89
imp 204 6673
imp 6674 89
imp 6675 89
imp 5280 6676
imp 6677 89
imp 6678 89
all 6679
imp 6680 89
imp 227 6681
imp 1887 6682
imp 6683 89
imp 857 6684
imp 6685 89
imp 6686 89
imp 2022 6687
imp 6688 89
imp 1375 6689
imp 1887 6690
all 6691
spec 882 112 1831
spec 6692 6 6693
spec 6668 800 6694
mp 497 6695 1831
= 5522 2975
imp 6697 89
all 6698
imp 6699 89
+ 2980 5520
= 17 6701
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
imp 6700 6706
imp 6707 89
imp 6708 89
imp 6547 6709
imp 6710 89
imp 6711 89
imp 246 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 560 6720
* 112 405
s 6722
+ 6723 1
= 6724 760
imp 6725 89
all 6726
imp 6727 89
+ 765 6722
= 17 6729
imp 6730 89
all 6731
imp 6732 89
imp 6733 89
imp 6728 6734
imp 6735 89
imp 6736 89
imp 5255 6737
imp 6738 89
imp 6739 89
imp 246 6740
imp 6741 89
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
all 6746
imp 6747 89
imp 1375 6748
all 6749
spec 1248 112 1831
spec 6750 5 6751
spec 6721 1 6752
mp 452 6753 1831
mp 6666 6696 6754
subst 6608 800 270 6639 6755
mp 6571 6572 6756
intro 6757
mp 6543 1831 6758
intro 6759
imp 6427 398
imp 560 6446
imp 6762 89
imp 6763 89
all 6764
imp 6765 89
imp 6432 6766
imp 497 6767
imp 6768 89
imp 6761 6769
imp 6770 89
imp 6771 89
imp 506 6772
imp 6773 89
spec 6541 5 1831
imp 6508 507
imp 2095 6527
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
imp 6513 6781
imp 1667 6782
imp 6783 89
imp 6776 6784
imp 6785 89
imp 6786 89
imp 1662 6787
imp 6788 89
imp 6442 6789
imp 6436 6790
imp 560 6791
imp 6513 6792
imp 1667 6793
= 223 2973
imp 6795 89
all 6796
imp 6797 89
= 758 0
imp 6799 398
= 8 3055
imp 6801 89
all 6802
imp 6803 89
s 3055
+ 6805 1
= 6806 315
imp 6807 89
all 6808
imp 6809 89
imp 6810 89
imp 6804 6811
imp 6812 89
imp 6813 89
imp 5280 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6798 6819
imp 1887 6820
imp 6821 89
imp 6800 6822
imp 6823 89
imp 6824 89
imp 2022 6825
imp 6826 89
imp 6523 6827
imp 6517 6828
imp 1375 6829
imp 6798 6830
imp 1887 6831
all 6832
= 565 406
imp 6834 89
all 6835
imp 6836 89
imp 6837 89
imp 564 6838
imp 6839 89
imp 6840 89
imp 3269 6841
imp 6842 89
imp 6843 89
all 6844
imp 6845 89
imp 501 6846
imp 2113 6847
imp 6848 89
imp 508 6849
imp 6850 89
imp 6851 89
imp 2412 6852
imp 6853 89
imp 5784 6854
imp 456 6855
imp 1699 6856
imp 501 6857
imp 2113 6858
all 6859
all 6860
spec 594 112 1831
spec 6861 270 6862
spec 6833 5 6863
spec 6794 1 6864
mp 497 6865 1831
spec 488 168 1831
mp 6432 6866 6867
mp 452 6868 1831
= 335 1264
imp 6870 89
all 6871
imp 6872 89
= 25 425
imp 6874 89
all 6875
imp 6876 89
imp 2409 108
imp 6877 6878
spec 125 1 1831
spec 124 168 6880
spec 6879 270 6881
mp 1263 6882 1831
spec 102 168 1831
mp 6873 6883 6884
mp 6338 6869 6885
mp 6344 6886 1831
mp 6774 6775 6887
intro 6888
mp 6543 1831 6889
intro 6890
mp 6345 6760 6891
intro 6892
dne 6893
intro 6894
mp 1269 1831 1831
intro 6896
intro 6897
mp 1271 1831 6898
intro 6899
dne 6900
mp 1269 6895 6901
intro 6902
mp 1263 1831 1831
intro 6904
intro 6905
mp 1271 1831 6906
intro 6907
dne 6908
mp 1263 6903 6909
intro 6910
mp 1272 1831 1831
intro 6912
intro 6913
mp 1274 1831 6914
intro 6915
dne 6916
mp 1272 6911 6917
intro 6918
intro 6166
intro 6920
mp 1274 1831 6921
intro 6922
dne 6923
mp 452 6919 6924
intro 6925
mp 1275 6926 1831
mp 6543 1831 6927
intro 6928
gen 6929
mp 1277 6507 6930
intro 6931
dne 6932
mp 6462 1831 6933
intro 6934
gen 6935
mp 1288 1831 6936
intro 6937
dne 6938
intro 6939
gen 6940
mp 6366 6426 6941
intro 6942
gen 6943
mp 1292 6327 6944
intro 6945
* 127 400
s 6947
+ 6948 1
= 6949 2975
imp 6950 89
all 6951
imp 6952 89
+ 2980 6947
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 5108 6962
imp 6963 89
imp 6964 89
imp 246 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
* 266 314
s 6974
+ 6975 1
= 6976 3057
imp 6977 89
all 6978
imp 6979 89
+ 3062 6974
= 17 6981
imp 6982 89
all 6983
imp 6984 89
imp 6985 89
imp 6980 6986
imp 6987 89
imp 6988 89
imp 5211 6989
imp 6990 89
imp 6991 89
imp 246 6992
imp 6993 89
imp 6994 89
all 6995
imp 6996 89
imp 6997 89
all 6998
imp 6999 89
= 7 958
imp 7001 89
all 7002
imp 7003 89
* 1 958
+ 7005 5
= 400 7006
imp 7007 89
all 7008
imp 7009 89
imp 7010 89
imp 7004 7011
imp 7012 89
imp 7013 265
imp 3051 7014
all 7015
all 7016
imp 7017 89
imp 6988 7018
imp 7019 89
imp 7020 89
all 7021
imp 7022 89
imp 7023 89
all 7024
imp 1084 265
imp 3134 7026
all 7027
all 7028
imp 7029 89
imp 5323 7030
imp 7031 89
imp 7032 89
all 7033
imp 7034 89
imp 7035 89
all 7036
imp 7037 89
* 17 127
= 513 1154
imp 7040 89
all 7041
imp 7042 89
imp 7043 89
imp 1152 7044
imp 7045 89
imp 7046 265
imp 404 7047
all 7048
all 7049
imp 7050 89
imp 440 7051
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
all 7059
all 7060
spec 1177 5 1831
spec 7061 1 7062
spec 1175 334 7063
spec 7038 7039 7064
* 400 405
s 7066
+ 7067 1
= 7068 3140
imp 7069 89
all 7070
imp 7071 89
+ 3145 7066
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 5311 7081
imp 7082 89
imp 7083 89
imp 246 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
s 1345
= 169 7093
imp 7094 89
all 7095
imp 7096 89
imp 7097 1685
all 7098
all 7099
* 314 513
s 7101
+ 7102 1
s 3047
* 7104 5
s 7105
= 7103 7106
imp 7107 89
all 7108
imp 7109 89
* 1 7106
+ 7111 7101
= 17 7112
imp 7113 89
all 7114
imp 7115 89
imp 7116 89
imp 7110 7117
imp 7118 89
imp 7119 89
imp 7100 7120
imp 7121 89
imp 7122 89
imp 246 7123
imp 7124 89
imp 7125 89
all 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
= 112 239
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 237 7136
imp 7137 89
= 266 258
imp 7139 89
all 7140
imp 7141 89
imp 7142 89
imp 256 7143
imp 7144 89
= 266 1353
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 1352 7150
imp 7151 89
imp 7145 7152
imp 3134 7153
all 7154
all 7155
= 112 7073
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
imp 7072 7161
imp 7162 89
imp 7163 89
imp 7156 7164
imp 7165 89
imp 7166 89
imp 7138 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
spec 7129 5 1831
spec 7170 1 1831
* 51 112
s 7175
= 231 7176
imp 7177 89
all 7178
imp 7179 89
* 1 7176
+ 7181 51
= 127 7182
imp 7183 89
all 7184
imp 7185 89
imp 7186 89
imp 7180 7187
imp 7188 89
= 223 750
imp 7190 89
all 7191
imp 7192 89
= 223 2962
imp 7194 89
all 7195
imp 7196 89
* 51 127
s 7198
= 7 7199
imp 7200 89
all 7201
imp 7202 89
* 1 7199
+ 7204 5
= 266 7205
imp 7206 89
all 7207
imp 7208 89
imp 7209 89
imp 7203 7210
imp 7211 89
* 51 17
s 7213
= 7 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 5
= 112 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7212 7227
imp 7197 7228
spec 7016 0 1831
spec 7229 51 7230
spec 488 266 1831
mp 7193 7231 7232
mp 7189 7233 1831
mp 246 1831 7234
= 5 314
imp 7236 89
* 270 266
s 7238
= 516 7239
imp 7240 89
all 7241
imp 7242 89
* 1 7239
+ 7244 514
= 400 7245
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
imp 7243 7250
imp 7251 89
+ 270 1
= 7253 3047
imp 7254 89
all 7255
imp 7256 89
= 1265 3130
imp 7258 89
all 7259
imp 7260 89
* 1264 400
s 7262
= 7 7263
imp 7264 89
all 7265
imp 7266 89
* 1 7263
+ 7268 5
= 314 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7267 7274
imp 7275 89
* 1264 127
s 7277
= 7 7278
imp 7279 89
all 7280
imp 7281 89
* 1 7278
+ 7283 5
= 266 7284
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
imp 7282 7289
imp 7290 89
imp 7276 7291
imp 7261 7292
* 1 405
imp 1161 7013
imp 7097 7295
all 7296
spec 7297 6 1831
spec 7293 7294 7298
= 1265 6
imp 7300 89
all 7301
imp 7302 89
imp 1980 7303
spec 175 6 1831
spec 7304 314 7305
mp 1597 7306 1831
mp 7257 7299 7307
= 335 513
imp 7309 89
all 7310
imp 7311 89
* 334 400
s 7313
= 7 7314
imp 7315 89
all 7316
imp 7317 89
* 1 7314
+ 7319 5
= 314 7320
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
imp 7318 7325
imp 7326 89
= 1348 7263
imp 7328 89
all 7329
imp 7330 89
+ 7268 1346
= 314 7332
imp 7333 89
all 7334
imp 7335 89
imp 7336 89
imp 7331 7337
imp 7338 89
imp 7327 7339
imp 7312 7340
* 270 314
s 7342
= 1672 7343
imp 7344 89
all 7345
imp 7346 89
* 1 7343
+ 7348 1670
= 405 7349
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7347 7354
imp 7355 89
imp 1161 7356
imp 3086 7357
all 7358
spec 7359 5 1831
spec 7341 1 7360
mp 1597 7361 1831
all 7297
s 1669
= 169 7364
imp 7365 89
all 7366
imp 7367 89
imp 7368 1194
all 7369
all 7370
= 335 3130
imp 7372 89
all 7373
imp 7374 89
imp 685 7327
imp 7375 7376
imp 7371 7377
s 1888
= 169 7379
imp 7380 89
all 7381
imp 7382 89
* 168 513
s 7384
= 7 7385
imp 7386 89
all 7387
imp 7388 89
* 1 7385
+ 7390 5
= 1345 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7389 7396
imp 7397 89
imp 7398 1161
imp 7383 7399
all 7400
all 7401
imp 7013 1161
imp 7097 7403
imp 7402 7404
all 7405
* 168 1345
s 7407
= 7 7408
imp 7409 89
all 7410
imp 7411 89
* 1 7408
+ 7413 5
= 1669 7414
imp 7415 89
all 7416
imp 7417 89
imp 7418 89
imp 7412 7419
imp 7420 89
imp 7421 1193
imp 1069 7422
all 7423
all 7424
imp 1084 1193
imp 1201 7426
imp 7425 7427
all 7428
all 7429
* 168 1669
s 7431
= 7 7432
imp 7433 89
all 7434
imp 7435 89
* 1 7432
+ 7437 5
= 1888 7438
imp 7439 89
all 7440
imp 7441 89
imp 7442 89
imp 7436 7443
imp 7444 89
= 1345 1077
imp 7446 89
all 7447
imp 7448 89
imp 7449 89
imp 1075 7450
imp 7451 89
imp 7445 7452
imp 1069 7453
all 7454
all 7455
= 405 1125
imp 7457 89
all 7458
imp 7459 89
imp 7460 89
imp 1123 7461
imp 7462 89
imp 7463 7398
imp 1201 7464
imp 7456 7465
all 7466
all 7467
all 7468
* 168 1888
s 7470
= 7 7471
imp 7472 89
all 7473
imp 7474 89
* 1 7471
+ 7476 5
= 2118 7477
imp 7478 89
all 7479
imp 7480 89
imp 7481 89
imp 7475 7482
imp 7483 89
imp 7484 1084
imp 1069 7485
all 7486
all 7487
imp 1208 7421
imp 1201 7489
imp 7488 7490
all 7491
all 7492
all 7493
all 7494
= 2205 1186
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 1184 7500
imp 7501 89
imp 7502 1084
imp 1069 7503
all 7504
all 7505
= 1888 1077
imp 7507 89
all 7508
imp 7509 89
imp 7510 89
imp 1075 7511
imp 7512 89
imp 1208 7513
imp 1201 7514
imp 7506 7515
all 7516
all 7517
all 7518
all 7519
all 7520
spec 1217 266 1831
spec 7521 127 7522
spec 7495 112 7523
spec 7469 17 7524
spec 7430 2962 7525
spec 7406 5 7526
spec 7378 1 7527
mp 7363 7528 1831
mp 3051 7529 1831
mp 265 7530 1831
mp 7013 7362 7531
mp 7252 7308 7532
intro 7533
= 25 405
imp 7535 89
all 7536
imp 7537 89
imp 1961 89
imp 7539 1980
imp 121 7540
spec 210 5 1831
spec 7541 314 7542
spec 1974 314 1975
mp 3051 7544 1831
mp 7538 7543 7545
mp 7237 7546 1831
mp 1597 7534 7547
mp 528 1831 7548
intro 7549
* 17 1345
s 7551
+ 7552 1
* 6328 127
s 7554
= 7553 7555
imp 7556 89
all 7557
imp 7558 89
* 1 7555
+ 7560 7551
= 266 7561
imp 7562 89
all 7563
imp 7564 89
imp 7565 89
imp 7559 7566
imp 7567 89
subst 1775 5 314 1831 4707
s 3130
* 7570 127
s 7571
= 1348 7572
imp 7573 89
all 7574
imp 7575 89
* 1 7572
+ 7577 1346
= 266 7578
imp 7579 89
all 7580
imp 7581 89
imp 7582 89
imp 7576 7583
imp 7584 89
* 3047 112
s 7586
= 7 7587
imp 7588 89
all 7589
imp 7590 89
* 1 7587
+ 7592 5
= 127 7593
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
imp 7591 7598
imp 7599 89
+ 2962 1
= 7601 7587
imp 7602 89
all 7603
imp 7604 89
+ 7592 314
= 127 7606
imp 7607 89
all 7608
imp 7609 89
imp 7610 89
imp 7605 7611
imp 7612 89
+ 3047 1
* 3130 127
s 7615
= 7614 7616
imp 7617 89
all 7618
imp 7619 89
* 1 7616
+ 7621 405
= 266 7622
imp 7623 89
all 7624
imp 7625 89
imp 7626 89
imp 7620 7627
imp 7628 89
= 7 7616
imp 7630 89
all 7631
imp 7632 89
+ 7621 5
= 266 7634
imp 7635 89
all 7636
imp 7637 89
imp 7638 89
imp 7633 7639
imp 7640 89
= 314 1
imp 7641 7642
imp 7629 7643
* 7093 266
s 7645
= 169 7646
imp 7647 89
all 7648
imp 7649 89
* 1 7646
+ 7651 17
= 400 7652
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
imp 7650 7657
imp 7658 89
= 7 7646
imp 7660 89
all 7661
imp 7662 89
+ 7651 5
= 400 7664
imp 7665 89
all 7666
imp 7667 89
imp 7668 89
imp 7663 7669
imp 7670 89
imp 7671 104
imp 7659 7672
all 7673
= 169 7314
imp 7675 89
all 7676
imp 7677 89
+ 7319 17
= 314 7679
imp 7680 89
all 7681
imp 7682 89
imp 7683 89
imp 7678 7684
imp 7685 89
imp 7327 104
imp 7686 7687
all 7688
all 7689
= 405 666
imp 7691 89
all 7692
imp 7693 89
imp 7694 89
imp 664 7695
imp 7696 89
= 405 678
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 677 7702
imp 7703 89
imp 7704 104
imp 7697 7705
all 7706
all 7707
all 7708
spec 691 112 1831
spec 7709 17 7710
spec 7690 314 7711
spec 7674 400 7712
spec 7644 1 7713
* 3047 266
s 7715
= 7601 7716
imp 7717 89
all 7718
imp 7719 89
* 1 7716
+ 7721 314
= 400 7722
imp 7723 89
all 7724
imp 7725 89
imp 7726 89
imp 7720 7727
imp 7728 89
= 7614 3047
imp 7730 89
all 7731
imp 7732 89
+ 3130 1
= 7734 3130
imp 7735 89
all 7736
imp 7737 89
* 3130 400
s 7739
= 7 7740
imp 7741 89
all 7742
imp 7743 89
* 1 7740
+ 7745 5
= 314 7746
imp 7747 89
all 7748
imp 7749 89
imp 7750 89
imp 7744 7751
imp 7752 89
imp 7753 7641
imp 7738 7754
spec 7297 314 1831
spec 7755 400 7756
spec 92 2962 1831
mp 7733 7757 7758
mp 7729 7759 1831
mp 7613 7714 7760
= 169 1002
imp 7762 89
all 7763
imp 7764 89
* 1 1002
+ 7766 17
= 266 7767
imp 7768 89
all 7769
imp 7770 89
imp 7771 89
imp 7765 7772
imp 7773 89
subst 7774 5 314 1831 1831
mp 7600 7761 7775
subst 7585 400 1 7776 1831
subst 7568 314 5 7569 7777
mp 528 1831 7778
intro 7779
mp 7237 7550 7780
intro 7781
dne 7782
intro 7783
intro 7784
gen 7785
gen 7786
mp 5211 1831 7787
mp 6988 7788 1831
intro 7789
mp 6991 7235 7790
intro 7791
mp 6994 7174 7792
intro 7793
mp 7172 7173 7794
intro 7795
intro 7796
mp 7017 1831 1831
intro 7798
intro 7799
mp 7019 1831 7800
intro 7801
dne 7802
mp 7017 7797 7803
intro 7804
mp 6988 1831 1831
intro 7806
intro 7807
mp 7019 1831 7808
intro 7809
dne 7810
mp 6988 7805 7811
intro 7812
mp 7020 7813 1831
mp 7131 1831 7814
intro 7815
gen 7816
mp 7022 1831 7817
intro 7818
dne 7819
mp 7092 1831 7820
intro 7821
gen 7822
mp 7025 7065 7823
intro 7824
dne 7825
intro 7826
mp 440 1831 1831
intro 7828
intro 7829
mp 823 1831 7830
intro 7831
dne 7832
mp 440 7827 7833
intro 7834
mp 822 1831 1831
intro 7836
intro 7837
mp 823 1831 7838
intro 7839
dne 7840
mp 822 7835 7841
intro 7842
mp 824 1831 1831
intro 7844
intro 7845
mp 826 1831 7846
intro 7847
dne 7848
mp 824 7843 7849
intro 7850
mp 246 1831 1831
intro 7852
intro 7853
mp 826 1831 7854
intro 7855
dne 7856
mp 246 7851 7857
intro 7858
mp 827 7859 1831
mp 7000 1831 7860
intro 7861
gen 7862
mp 829 1831 7863
intro 7864
dne 7865
mp 6973 1831 7866
intro 7867
gen 7868
mp 832 1831 7869
intro 7870
dne 7871
intro 7872
gen 7873
gen 7874
gen 7875
mp 1249 6946 7876
intro 7877
* 334 314
s 7879
= 7 7880
imp 7881 89
all 7882
imp 7883 89
* 1 7880
+ 7885 5
= 405 7886
imp 7887 89
all 7888
imp 7889 89
imp 7890 89
imp 7884 7891
imp 7892 89
imp 7893 89
all 7894
imp 1193 89
all 7896
imp 7897 89
= 1345 258
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 256 7903
imp 7904 89
imp 7905 89
all 7906
imp 7907 89
all 7908
spec 748 400 1831
spec 7909 266 7910
spec 7898 5 7911
= 169 7880
imp 7913 89
all 7914
imp 7915 89
+ 7885 17
= 405 7917
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 7916 7922
imp 7923 89
* 425 405
s 7925
= 7 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 5
= 513 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
= 169 961
imp 7940 89
all 7941
imp 7942 89
* 1 961
+ 7944 17
= 400 7945
imp 7946 89
all 7947
imp 7948 89
imp 7949 89
imp 7943 7950
imp 7951 89
= 7 961
imp 7953 89
all 7954
imp 7955 89
+ 7944 5
= 400 7957
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 7956 7962
imp 7963 89
* 425 400
s 7965
= 169 7966
imp 7967 89
all 7968
imp 7969 89
* 1 7966
+ 7971 17
= 314 7972
imp 7973 89
all 7974
imp 7975 89
imp 7976 89
imp 7970 7977
imp 7978 89
= 7 7966
imp 7980 89
all 7981
imp 7982 89
+ 7971 5
= 314 7984
imp 7985 89
all 7986
imp 7987 89
imp 7988 89
imp 7983 7989
imp 7990 89
imp 7991 104
imp 7979 7992
* 533 314
s 7994
= 169 7995
imp 7996 89
all 7997
imp 7998 89
* 1 7995
+ 8000 17
= 405 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
imp 7999 8006
imp 8007 89
= 7 7995
imp 8009 89
all 8010
imp 8011 89
+ 8000 5
= 405 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8012 8018
imp 8019 89
imp 8020 104
imp 8008 8021
all 8022
* 334 405
s 8024
= 169 8025
imp 8026 89
all 8027
imp 8028 89
* 1 8025
+ 8030 17
= 513 8031
imp 8032 89
all 8033
imp 8034 89
imp 8035 89
imp 8029 8036
imp 8037 89
= 7 8025
imp 8039 89
all 8040
imp 8041 89
+ 8030 5
= 513 8043
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
imp 8042 8048
imp 8049 89
imp 8050 104
imp 8038 8051
all 8052
all 8053
= 1345 666
imp 8055 89
all 8056
imp 8057 89
imp 8058 89
imp 664 8059
imp 8060 89
= 1345 678
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 677 8066
imp 8067 89
imp 8068 104
imp 8061 8069
all 8070
all 8071
all 8072
spec 691 266 1831
spec 8073 127 8074
spec 8054 17 8075
spec 8023 1 8076
spec 7993 5 8077
= 565 266
imp 8079 89
all 8080
imp 8081 89
imp 7939 7991
imp 8082 8083
imp 404 7399
all 8085
spec 8086 17 1831
spec 8084 1 8087
mp 3660 8088 1831
mp 7893 8089 1831
mp 7964 8078 8090
mp 7952 8091 1831
subst 7939 1 5 8092 1831
mp 7924 1831 8093
intro 8094
gen 8095
mp 7895 7912 8096
intro 8097
dne 8098
intro 8099
intro 8100
intro 8101
gen 8102
gen 8103
gen 8104
gen 8105
gen 8106
gen 8107
gen 8108
mp 1218 7878 8109
intro 8110
imp 564 910
imp 227 8112
all 8113
+ 266 17
+ 8115 1
= 8116 5
imp 8117 89
all 8118
imp 8119 89
imp 8120 89
imp 8114 8121
imp 8122 89
imp 8123 89
imp 227 8124
imp 8125 89
imp 8126 89
all 8127
+ 400 112
+ 8129 1
= 8130 5
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
imp 913 8135
imp 8136 89
imp 8137 89
imp 227 8138
imp 8139 89
imp 8140 89
all 8141
imp 8142 89
spec 923 113 1831
spec 8143 5 8144
imp 1193 265
imp 512 8146
all 8147
all 8148
imp 8149 89
imp 1528 8150
imp 8151 89
imp 8152 89
all 8153
imp 8154 89
imp 8155 89
all 8156
imp 8157 89
imp 1161 1132
imp 404 8159
all 8160
all 8161
imp 8162 89
all 8163
imp 3249 910
imp 227 8165
all 8166
imp 1193 1132
imp 512 8168
all 8169
all 8170
imp 8171 89
all 8172
imp 8173 89
imp 2517 8174
imp 8167 8175
imp 227 8176
imp 7398 1132
imp 1069 8178
all 8179
all 8180
imp 8181 89
all 8182
imp 8183 89
imp 2557 8184
imp 913 8185
imp 227 8186
all 8187
= 1669 1077
imp 8189 89
all 8190
imp 8191 89
imp 8192 89
imp 1075 8193
imp 8194 89
imp 8195 1132
imp 1069 8196
all 8197
all 8198
imp 8199 89
all 8200
imp 8201 89
imp 2883 8202
imp 913 8203
imp 227 8204
all 8205
all 8206
spec 1145 127 1831
spec 8207 112 8208
spec 8188 17 8209
spec 8177 1 8210
mp 227 8211 1831
mp 8114 8212 1831
= 1380 8115
imp 8214 89
all 8215
imp 8216 89
= 1704 8129
imp 8218 89
all 8219
imp 8220 89
imp 8134 2517
imp 8221 8222
= 2099 17
imp 8224 89
all 8225
imp 8226 89
imp 108 2557
imp 8227 8228
all 8229
spec 125 127 1831
spec 8230 4865 8231
spec 8223 1 8232
= 4865 4865
spec 8215 5 1831
refl 4865
law 8236
mp 8234 8235 8237
intro 8238
mp 8217 8233 8239
mp 8120 8240 1831
mp 2485 8213 8241
imp 7398 265
imp 1597 8243
all 8244
all 8245
imp 8246 89
imp 2907 8247
imp 8248 89
imp 8249 89
all 8250
imp 8251 89
imp 8252 89
all 8253
imp 8254 89
* 533 112
s 8256
= 565 8257
imp 8258 89
all 8259
imp 8260 89
* 1 8257
+ 8262 127
= 5 8263
imp 8264 89
all 8265
imp 8266 89
imp 8267 89
imp 8261 8268
imp 8269 89
= 127 7006
imp 8271 89
all 8272
imp 8273 89
imp 8274 89
imp 7004 8275
imp 8276 89
= 112 7006
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 7004 8282
imp 8283 89
imp 8277 8284
imp 512 8285
all 8286
all 8287
imp 8288 89
imp 8270 8289
imp 8290 89
imp 8291 89
all 8292
imp 3249 993
imp 227 8294
all 8295
= 8 400
imp 8297 89
all 8298
imp 8299 89
imp 8300 1055
imp 227 8301
all 8302
* 750 127
s 8304
= 169 8305
imp 8306 89
all 8307
imp 8308 89
* 1 8305
+ 8310 17
= 5 8311
imp 8312 89
all 8313
imp 8314 89
imp 8315 89
imp 8309 8316
imp 8317 89
= 266 1077
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 1075 8323
imp 8324 89
imp 8325 1091
imp 1597 8326
all 8327
all 8328
imp 8329 89
imp 8318 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
imp 456 8335
imp 8303 8336
imp 501 8337
imp 456 949
imp 227 8339
all 8340
= 5 7945
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
imp 7943 8346
imp 8347 89
= 400 1154
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 1152 8353
imp 8354 89
= 112 1154
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
imp 1152 8360
imp 8361 89
imp 8355 8362
imp 1069 8363
all 8364
all 8365
imp 8366 89
imp 8348 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 564 8372
imp 8341 8373
imp 945 8374
all 8375
spec 1107 1 1831
spec 1106 5 8377
spec 8376 112 8378
spec 8338 17 8379
mp 392 8380 1831
mp 8296 8381 1831
= 8130 17
imp 8383 89
all 8384
imp 8385 89
= 113 8129
imp 8387 89
all 8388
imp 8389 89
+ 314 127
= 128 8391
imp 8392 89
all 8393
imp 8394 89
+ 8391 1
= 8396 5
imp 8397 89
all 8398
imp 8399 89
imp 8400 1117
imp 8395 8401
spec 5588 8115 5589
spec 8402 5 8403
+ 17 266
= 8405 8115
spec 8388 266 1831
spec 4817 266 4818
mp 8406 8407 8408
intro 8409
mp 8390 8404 8410
mp 8386 8411 1831
mp 117 8382 8412
imp 7421 265
imp 3004 8414
all 8415
all 8416
imp 8417 89
imp 3490 8418
imp 8419 89
imp 8420 89
all 8421
imp 8422 89
imp 8423 89
all 8424
imp 8425 89
spec 8424 1 1831
imp 1193 8284
imp 512 8428
all 8429
all 8430
imp 8431 89
imp 8270 8432
imp 8433 89
spec 8250 17 1831
mp 8270 1831 1831
= 335 405
imp 8437 89
all 8438
imp 8439 89
= 266 7320
imp 8441 89
all 8442
imp 8443 89
imp 8444 89
imp 7318 8445
imp 8446 89
= 127 7320
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
imp 7318 8452
imp 8453 89
imp 8447 8454
imp 8440 8455
= 266 1154
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
imp 1152 8461
imp 8462 89
imp 8355 8463
imp 3004 8464
all 8465
spec 8466 5 1831
spec 8456 1 8467
mp 512 8468 1831
* 334 513
s 8470
= 7 8471
imp 8472 89
all 8473
imp 8474 89
* 1 8471
+ 8476 5
= 1345 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8475 8482
imp 8483 89
imp 8484 8447
imp 8440 8485
imp 7421 8355
imp 3004 8487
all 8488
spec 8489 5 1831
spec 8486 1 8490
mp 512 8491 1831
mp 1193 8492 1831
mp 8277 8469 8493
intro 8494
intro 8495
gen 8496
gen 8497
mp 8431 8436 8498
intro 8499
mp 8434 8435 8500
intro 8501
mp 8252 8427 8502
intro 8503
intro 8504
mp 8288 1831 1831
intro 8506
intro 8507
mp 8290 1831 8508
intro 8509
dne 8510
mp 8288 8505 8511
intro 8512
intro 8436
intro 8514
mp 8290 1831 8515
intro 8516
dne 8517
mp 8270 8513 8518
intro 8519
mp 8291 8520 1831
mp 8426 1831 8521
intro 8522
gen 8523
mp 8293 8413 8524
intro 8525
dne 8526
mp 8255 1831 8527
intro 8528
gen 8529
mp 8164 8242 8530
intro 8531
dne 8532
intro 8533
mp 8120 1831 1831
intro 8535
intro 8536
mp 8122 1831 8537
intro 8538
dne 8539
mp 8120 8534 8540
intro 8541
mp 8114 1831 1831
intro 8543
intro 8544
mp 8122 1831 8545
intro 8546
dne 8547
mp 8114 8542 8548
intro 8549
mp 8123 1831 1831
intro 8551
intro 8552
mp 8125 1831 8553
intro 8554
dne 8555
mp 8123 8550 8556
intro 8557
mp 227 1831 1831
intro 8559
intro 8560
mp 8125 1831 8561
intro 8562
dne 8563
mp 227 8558 8564
intro 8565
mp 8126 8566 1831
mp 8158 1831 8567
intro 8568
gen 8569
mp 8128 8145 8570
intro 8571
dne 8572
gen 8573
gen 8574
gen 8575
gen 8576
mp 1178 8111 8577
intro 8578
imp 1161 8284
imp 2670 8580
all 8581
all 8582
imp 8583 89
all 8584
imp 8585 89
imp 456 8586
all 8587
= 25 17
imp 8589 89
all 8590
imp 8591 89
spec 8587 5 1831
spec 92 5 1831
mp 8592 8593 8594
intro 8595
imp 1969 8580
all 8597
all 8598
imp 8599 89
all 8600
imp 8601 89
imp 1000 8602
imp 8587 8603
all 8604
= 2 17
imp 8606 89
all 8607
imp 8608 89
imp 250 1133
all 8610
all 8611
imp 8612 89
all 8613
imp 8614 89
imp 8609 8615
ind 8587
= 0 258
imp 8618 89
all 8619
imp 8620 89
imp 8621 89
imp 256 8622
imp 8623 89
imp 7013 8624
imp 250 8625
all 8626
all 8627
spec 8613 0 1831
= 335 0
imp 8630 89
all 8631
imp 8632 89
imp 97 1980
imp 8633 8634
spec 3665 0 3666
spec 8635 5 8636
mp 250 8637 1831
mp 8609 8638 3684
mp 3655 3656 8639
intro 8640
dne 8641
intro 8642
intro 8643
gen 8644
gen 8645
mp 8628 8629 8646
intro 8647
intro 8648
mp 8616 8617 8649
= 169 533
imp 8651 89
all 8652
imp 8653 89
imp 1193 1091
imp 8654 8655
all 8656
all 8657
imp 8658 89
all 8659
imp 8660 89
imp 7327 89
all 8662
imp 1161 89
all 8664
imp 8665 89
= 513 258
imp 8667 89
all 8668
imp 8669 89
imp 8670 89
imp 256 8671
imp 8672 89
imp 8673 89
all 8674
imp 8675 89
all 8676
spec 748 266 1831
spec 8677 127 8678
spec 8666 5 8679
imp 7398 8362
imp 754 8681
all 8682
all 8683
imp 8684 89
all 8685
imp 8686 89
* 425 266
s 8688
= 169 8689
imp 8690 89
all 8691
imp 8692 89
* 1 8689
+ 8694 17
= 5 8695
imp 8696 89
all 8697
imp 8698 89
imp 8699 89
imp 8693 8700
imp 8701 89
imp 8463 8362
imp 404 8703
all 8704
all 8705
imp 8706 89
imp 8702 8707
imp 8708 89
imp 8709 89
all 8710
= 59 400
imp 8712 89
all 8713
imp 8714 89
imp 3249 8715
imp 227 8716
all 8717
* 533 400
s 8719
= 169 8720
imp 8721 89
all 8722
imp 8723 89
* 1 8720
+ 8725 17
= 5 8726
imp 8727 89
all 8728
imp 8729 89
imp 8730 89
imp 8724 8731
imp 8732 89
= 400 1186
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 1184 8738
imp 8739 89
= 112 1186
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
imp 1184 8745
imp 8746 89
imp 8740 8747
imp 512 8748
all 8749
all 8750
imp 8751 89
imp 8733 8752
imp 8753 89
imp 8754 89
all 8755
imp 8756 89
imp 3249 8757
imp 8718 8758
imp 1639 8759
= 223 400
imp 8761 89
all 8762
imp 8763 89
= 59 314
imp 8765 89
all 8766
imp 8767 89
imp 456 8768
imp 227 8769
all 8770
= 5 7917
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 7916 8776
imp 8777 89
= 314 7391
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 7389 8783
imp 8784 89
= 112 7391
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 7389 8790
imp 8791 89
imp 8785 8792
imp 1069 8793
all 8794
all 8795
imp 8796 89
imp 8778 8797
imp 8798 89
imp 8799 89
all 8800
imp 8801 89
imp 8300 8802
imp 8771 8803
imp 8764 8804
all 8805
= 405 1077
imp 8807 89
all 8808
imp 8809 89
imp 8810 89
imp 1075 8811
imp 8812 89
imp 8813 1091
imp 1069 8814
all 8815
all 8816
imp 8817 89
imp 1065 8818
imp 8819 89
imp 8820 89
all 8821
imp 8822 89
imp 456 8823
imp 1058 8824
imp 501 8825
all 8826
all 8827
spec 1107 5 1831
spec 8828 112 8829
spec 8806 17 8830
spec 8760 1 8831
mp 945 8832 1831
= 8 314
imp 8834 89
all 8835
imp 8836 89
imp 8837 8715
imp 227 8838
spec 8839 1 1831
mp 227 8840 1831
= 128 400
imp 8842 89
all 8843
imp 8844 89
= 25 266
imp 8846 89
all 8847
imp 8848 89
imp 2485 108
imp 8849 8850
spec 124 112 6880
spec 8851 266 8852
mp 564 8853 1831
mp 8845 8854 1831
mp 8300 8841 8855
intro 8856
intro 8857
gen 8858
mp 952 8833 8859
= 2099 127
imp 8861 89
all 8862
imp 8863 89
imp 2883 108
imp 7538 8865
spec 124 400 6880
spec 8866 112 8867
* 425 314
s 8869
= 7 8870
imp 8871 89
all 8872
imp 8873 89
* 1 8870
+ 8875 5
= 405 8876
imp 8877 89
all 8878
imp 8879 89
imp 8880 89
imp 8874 8881
imp 8882 89
= 8 405
imp 8884 89
all 8885
imp 8886 89
imp 8883 8887
= 8 513
imp 8889 89
all 8890
imp 8891 89
imp 1193 8892
all 8893
= 8 1345
imp 8895 89
all 8896
imp 8897 89
imp 7905 8898
all 8899
all 8900
spec 1112 400 1831
spec 8901 266 8902
spec 8894 17 8903
spec 8888 1 8904
mp 7327 8905 1831
mp 8837 8868 8906
mp 8864 8907 1831
mp 564 8860 8908
imp 7421 8747
imp 2966 8910
all 8911
all 8912
imp 8913 89
all 8914
imp 8915 89
spec 8914 1 1831
= 5 266
imp 8918 89
= 335 314
imp 8920 89
all 8921
imp 8922 89
= 400 8043
imp 8924 89
all 8925
imp 8926 89
imp 8927 89
imp 8042 8928
imp 8929 89
= 127 8043
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8042 8935
imp 8936 89
imp 8930 8937
imp 8923 8938
= 266 7391
imp 8940 89
all 8941
imp 8942 89
imp 8943 89
imp 7389 8944
imp 8945 89
imp 8785 8946
imp 1597 8947
all 8948
spec 8949 5 1831
spec 8939 1 8950
mp 404 8951 1831
* 334 1345
s 8953
= 7 8954
imp 8955 89
all 8956
imp 8957 89
* 1 8954
+ 8959 5
= 1669 8960
imp 8961 89
all 8962
imp 8963 89
imp 8964 89
imp 8958 8965
imp 8966 89
imp 8967 8930
imp 8923 8968
imp 7445 8785
imp 1597 8970
all 8971
spec 8972 5 1831
spec 8969 1 8973
mp 404 8974 1831
mp 7398 8975 1831
mp 8463 8952 8976
intro 8977
= 25 400
imp 8979 89
all 8980
imp 8981 89
spec 7541 266 7542
spec 1974 266 1975
mp 754 8984 1831
mp 8982 8983 8985
mp 8919 8986 1831
mp 404 8978 8987
mp 8362 1831 8988
intro 8989
* 6 405
s 8991
= 169 8992
imp 8993 89
all 8994
imp 8995 89
* 1 8992
+ 8997 17
= 127 8998
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
imp 8996 9003
imp 9004 89
subst 1775 5 266 1831 4707
* 750 513
s 9007
= 7 9008
imp 9009 89
all 9010
imp 9011 89
* 1 9008
+ 9013 5
= 1345 9014
imp 9015 89
all 9016
imp 9017 89
imp 9018 89
imp 9012 9019
imp 9020 89
* 2962 405
s 9022
= 7 9023
imp 9024 89
all 9025
imp 9026 89
* 1 9023
+ 9028 5
= 127 9029
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
imp 9027 9034
imp 9035 89
= 565 9008
imp 9037 89
all 9038
imp 9039 89
+ 9013 127
= 1345 9041
imp 9042 89
all 9043
imp 9044 89
imp 9045 89
imp 9040 9046
imp 9047 89
* 2962 1345
s 9049
= 2895 9050
imp 9051 89
all 9052
imp 9053 89
* 1 9050
+ 9055 266
= 1669 9056
imp 9057 89
all 9058
imp 9059 89
imp 9060 89
imp 9054 9061
imp 9062 89
= 7 9050
imp 9064 89
all 9065
imp 9066 89
+ 9055 5
= 1669 9068
imp 9069 89
all 9070
imp 9071 89
imp 9072 89
imp 9067 9073
imp 9074 89
imp 9075 5357
imp 9063 9076
* 3047 1669
s 9078
= 169 9079
imp 9080 89
all 9081
imp 9082 89
* 1 9079
+ 9084 17
= 1888 9085
imp 9086 89
all 9087
imp 9088 89
imp 9089 89
imp 9083 9090
imp 9091 89
= 7 9079
imp 9093 89
all 9094
imp 9095 89
+ 9084 5
= 1888 9097
imp 9098 89
all 9099
imp 9100 89
imp 9101 89
imp 9096 9102
imp 9103 89
imp 9104 104
imp 9092 9105
all 9106
* 334 1888
s 9108
= 169 9109
imp 9110 89
all 9111
imp 9112 89
* 1 9109
+ 9114 17
= 2118 9115
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
imp 9113 9120
imp 9121 89
= 7 9109
imp 9123 89
all 9124
imp 9125 89
+ 9114 5
= 2118 9127
imp 9128 89
all 9129
imp 9130 89
imp 9131 89
imp 9126 9132
imp 9133 89
imp 9134 104
imp 9122 9135
all 9136
all 9137
= 2205 666
imp 9139 89
all 9140
imp 9141 89
imp 9142 89
imp 664 9143
imp 9144 89
= 2205 678
imp 9146 89
all 9147
imp 9148 89
imp 9149 89
imp 677 9150
imp 9151 89
imp 9152 104
imp 9145 9153
all 9154
all 9155
all 9156
spec 691 513 1831
spec 9157 405 9158
spec 9138 266 9159
spec 9107 112 9160
spec 9077 1 9161
mp 9048 9162 1831
mp 9021 9163 1831
subst 9036 112 1 9164 1831
intro 9165
* 6 1345
s 9167
= 169 9168
imp 9169 89
all 9170
imp 9171 89
* 1 9168
+ 9173 17
= 1669 9174
imp 9175 89
all 9176
imp 9177 89
imp 9178 89
imp 9172 9179
imp 9180 89
= 1 400
refl 266
law 9183
subst 9182 266 5 9006 9184
subst 9181 5 266 9185 1831
mp 9021 9166 9186
subst 9005 266 5 9006 9187
mp 8362 1831 9188
intro 9189
mp 8919 8990 9190
intro 9191
dne 9192
intro 9193
intro 9194
gen 9195
gen 9196
mp 8684 8917 9197
intro 9198
intro 9199
mp 8706 1831 1831
intro 9201
intro 9202
mp 8708 1831 9203
intro 9204
dne 9205
mp 8706 9200 9206
intro 9207
mp 8702 1831 1831
intro 9209
intro 9210
mp 8708 1831 9211
intro 9212
dne 9213
mp 8702 9208 9214
intro 9215
mp 8709 9216 1831
mp 8916 1831 9217
intro 9218
gen 9219
mp 8711 8909 9220
intro 9221
dne 9222
mp 8687 1831 9223
intro 9224
gen 9225
mp 8663 8680 9226
intro 9227
dne 9228
mp 8661 1831 9229
intro 9230
gen 9231
mp 8585 5966 9232
intro 9233
dne 9234
intro 9235
= 25 168
imp 9237 89
all 9238
imp 9239 89
imp 186 108
imp 9240 9241
spec 124 193 6880
spec 9242 17 9243
spec 102 1 1831
mp 102 9244 9245
mp 1000 9246 1831
mp 456 9236 9247
intro 9248
intro 9249
gen 9250
mp 8605 8650 9251
mp 8588 8596 9252
intro 9253
intro 9254
intro 9255
gen 9256
gen 9257
gen 9258
gen 9259
mp 1146 8579 9260
intro 9261
mp 262 1831 1831
intro 9263
intro 9264
mp 264 1831 9265
intro 9266
dne 9267
+ 5 257
= 9269 127
spec 8847 257 1831
* 5 660
+ 17 9272
= 9273 1
refl 127
law 9275
subst 2706 127 258 1831 9276
= 25 42
spec 15 5 1831
spec 9278 257 9279
subst 9274 258 127 9277 9280
mp 9270 9271 9281
intro 9282
mp 8849 1831 9283
intro 9284
gen 9285
mp 261 9268 9286
intro 9287
dne 9288
intro 9289
gen 9290
gen 9291
gen 9292
gen 9293
mp 1113 9262 9294
intro 9295
* 6 266
s 9297
* 9298 1
* 8689 17
s 9300
= 9299 9301
imp 9302 89
all 9303
imp 9304 89
imp 1465 9305
all 9306
imp 9307 89
all 9308
imp 204 949
imp 227 9310
all 9311
* 6 400
s 9313
* 9314 1
* 7314 17
s 9316
= 9315 9317
imp 9318 89
all 9319
imp 9320 89
imp 1000 9321
all 9322
imp 9323 89
all 9324
imp 9325 89
imp 9312 9326
imp 945 9327
spec 1017 17 1831
spec 9328 5 9329
mp 501 9330 1831
mp 1058 9331 1831
= 335 8689
imp 9333 89
all 9334
imp 9335 89
+ 8694 112
= 5 9337
imp 9338 89
all 9339
imp 9340 89
imp 9341 89
imp 9336 9342
imp 9343 89
imp 1161 8362
imp 404 9345
all 9346
all 9347
imp 9348 89
imp 9344 9349
imp 9350 89
imp 9351 89
all 9352
imp 9353 89
* 660 5
s 9355
* 659 266
+ 9357 17
* 9356 9358
+ 266 9359
= 9360 666
imp 9361 89
all 9362
imp 9363 89
imp 9364 89
imp 664 9365
imp 9366 89
* 8720 112
s 9368
* 8719 314
+ 9370 127
* 9369 9371
+ 314 9372
= 9373 1077
imp 9374 89
all 9375
imp 9376 89
imp 9377 89
imp 1075 9378
imp 9379 89
imp 1084 9380
imp 1069 9381
all 9382
all 9383
imp 9384 89
imp 9367 9385
imp 9386 89
s 645
* 251 127
+ 9389 5
* 9388 9390
+ 127 9391
spec 9352 9392 1831
= 25 659
imp 9394 89
all 9395
imp 9396 89
imp 121 1973
spec 175 5 1831
spec 9398 251 9399
= 128 659
imp 9401 89
all 9402
imp 9403 89
= 113 266
imp 9405 89
all 9406
imp 9407 89
imp 2485 121
imp 9408 9409
imp 108 1117
imp 1956 9411
all 9412
spec 125 5 1831
spec 9413 112 9414
spec 9410 251 9415
mp 1960 9416 1831
+ 7198 1
= 9418 659
imp 9419 89
all 9420
imp 9421 89
= 128 7198
imp 9423 89
all 9424
imp 9425 89
* 51 266
= 1380 9427
imp 9428 89
all 9429
imp 9430 89
+ 9427 1
= 9432 5
imp 9433 89
all 9434
imp 9435 89
imp 9436 2485
imp 9431 9437
spec 3409 7175 3410
spec 9438 251 9439
= 112 7175
imp 5357 2485
spec 110 112 1831
spec 9442 7175 9443
= 1 7198
spec 56 112 1831
refl 7175
law 9447
subst 9445 7175 112 9446 9448
mp 9441 9444 9449
mp 9426 9440 9450
= 223 425
imp 9452 89
all 9453
imp 9454 89
= 9432 426
imp 9456 89
all 9457
imp 9458 89
imp 2485 9459
imp 9455 9460
= 223 533
imp 9462 89
all 9463
imp 9464 89
+ 7213 1
= 9466 534
imp 9467 89
all 9468
imp 9469 89
imp 108 9470
imp 9465 9471
all 9472
= 9466 148
imp 9474 89
all 9475
imp 9476 89
imp 108 9477
imp 501 9478
all 9479
all 9480
spec 157 51 1831
spec 9481 168 9482
spec 9473 112 9483
spec 9461 112 9484
spec 488 17 1831
mp 6466 9485 9486
spec 92 112 1831
mp 2481 9487 9488
mp 9422 9451 9489
mp 9404 9417 9490
mp 9397 9400 9491
mp 664 1831 9492
* 1 9390
+ 9494 127
* 9495 252
+ 9496 5
= 9392 9497
spec 9362 9495 1831
s 1032
* 9500 9358
+ 266 9501
* 1 9358
+ 9503 266
* 9504 660
+ 9505 17
= 9502 9506
* 8689 1
s 9508
* 8688 400
+ 9510 5
* 9509 9511
+ 400 9512
* 1 9511
+ 9514 400
* 9515 8689
+ 9516 5
= 9513 9517
all 9518
* 8720 1
s 9520
* 8719 17
+ 9522 5
* 9521 9523
+ 17 9524
* 1 9523
+ 9526 17
* 9527 8720
+ 9528 5
= 9525 9529
all 9530
all 9531
spec 1030 251 1831
spec 9532 127 9533
spec 9519 5 9534
spec 9507 1 9535
mp 9498 9499 9536
intro 9537
mp 9364 9493 9538
intro 9539
mp 9367 1831 9540
* 1071 1
= 9542 9372
imp 9543 89
all 9544
imp 9545 89
* 7880 1
= 9547 5
imp 9548 89
all 9549
imp 9550 89
+ 405 5
= 9552 7917
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 7916 9557
imp 9558 89
imp 9551 9559
imp 7924 9560
+ 9510 112
* 9301 9562
= 169 7926
imp 9564 89
all 9565
imp 9566 89
+ 7931 17
= 513 9568
imp 9569 89
all 9570
imp 9571 89
imp 9572 89
imp 9567 9573
imp 9574 89
* 7926 1
= 9576 5
imp 9577 89
all 9578
imp 9579 89
+ 513 5
= 9581 9568
imp 9582 89
all 9583
imp 9584 89
imp 9585 89
imp 9567 9586
imp 9587 89
imp 9580 9588
imp 9575 9589
all 9590
= 169 8471
imp 9592 89
all 9593
imp 9594 89
+ 8476 17
= 1345 9596
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
imp 9595 9601
imp 9602 89
* 8471 1
= 9604 5
imp 9605 89
all 9606
imp 9607 89
+ 1345 5
= 9609 9596
imp 9610 89
all 9611
imp 9612 89
imp 9613 89
imp 9595 9614
imp 9615 89
imp 9608 9616
imp 9603 9617
all 9618
all 9619
= 1669 666
imp 9621 89
all 9622
imp 9623 89
imp 9624 89
imp 664 9625
imp 9626 89
+ 1669 5
= 9628 666
imp 9629 89
all 9630
imp 9631 89
imp 9632 89
imp 664 9633
imp 9634 89
imp 1036 9635
imp 9627 9636
all 9637
all 9638
all 9639
spec 1050 400 1831
spec 9640 266 9641
spec 9620 5 9642
spec 9591 1 9643
spec 9561 9563 9644
mp 1084 9645 1831
= 9542 9369
imp 9647 89
all 9648
imp 9649 89
* 750 314
s 9651
* 9652 127
s 9653
= 9547 9654
imp 9655 89
all 9656
imp 9657 89
* 9654 5
= 9547 9659
imp 9660 89
all 9661
imp 9662 89
imp 9658 9663
= 9576 17
imp 9665 89
all 9666
imp 9667 89
= 9576 69
imp 9669 89
all 9670
imp 9671 89
imp 9668 9672
all 9673
spec 895 9298 1831
spec 9674 9301 9675
spec 9664 9562 9676
* 6 314
s 9678
* 9679 1
= 9680 9654
imp 9681 89
all 9682
imp 9683 89
imp 1703 9684
spec 9685 5 1831
mp 1069 9686 1831
mp 9650 9677 9687
mp 9546 9646 9688
intro 9689
intro 9690
gen 9691
gen 9692
mp 9384 9541 9693
intro 9694
mp 9387 9393 9695
intro 9696
mp 9354 1831 9697
intro 9698
gen 9699
mp 9309 9332 9700
intro 9701
dne 9702
intro 9703
intro 9704
intro 9705
gen 9706
gen 9707
gen 9708
gen 9709
mp 1108 9296 9710
intro 9711
mp 664 1831 1831
intro 9713
intro 9714
mp 672 1831 9715
intro 9716
dne 9717
mp 664 1831 9718
mp 670 1831 1831
intro 9720
intro 9721
mp 672 1831 9722
intro 9723
dne 9724
+ 400 17
= 9726 9337
imp 9727 89
all 9728
imp 9729 89
= 9508 17
imp 9731 89
all 9732
+ 314 112
+ 8725 127
= 9734 9735
imp 9736 89
all 9737
imp 9738 89
* 8 8689
+ 9740 112
= 9726 9741
spec 9737 8 1831
* 18 8720
+ 9744 127
= 4816 9745
* 5 8689
+ 9747 112
= 1 314
refl 400
law 9750
subst 9749 400 9748 1831 9751
* 17 8720
+ 9753 127
+ 9754 1
= 9755 9745
* 8720 5
= 1 9757
refl 9508
law 9759
subst 9758 9508 17 1831 9760
subst 3670 17 9508 9761 3682
+ 9754 9757
= 9763 1
* 127 266
* 1 9765
* 5 9765
+ 267 112
+ 9767 9768
+ 5 9769
+ 4546 9770
+ 9766 9771
+ 1 9772
= 1 9745
= 9745 1
+ 9767 267
+ 5 9776
+ 4546 9777
+ 9766 9778
+ 1 9779
+ 9780 112
* 266 400
* 5 9782
* 17 9782
+ 9784 5358
+ 17 9785
+ 693 9786
+ 9783 9787
+ 5 9788
+ 9789 127
= 9790 1
+ 9779 112
+ 1 9792
+ 9788 127
+ 5 9794
= 9795 8
= 9794 1
+ 9778 112
+ 9766 9798
+ 9787 127
+ 9783 9800
+ 9783 1
= 9801 9802
= 9800 1
+ 9777 112
+ 4546 9805
+ 9786 127
+ 693 9807
+ 693 1
= 9808 9809
= 9807 1
+ 9776 112
+ 5 9812
+ 9785 127
+ 17 9814
= 9815 25
+ 9785 1
+ 5358 1
+ 9784 9818
= 9817 9819
* 400 314
* 112 9821
+ 9822 5
+ 9823 1
+ 9822 8
= 9824 9825
all 9826
spec 23 9767 1831
spec 9827 267 9828
spec 9820 112 9829
refl 9813
law 9831
subst 9816 9812 9769 9830 9832
+ 9786 1
+ 17 9817
= 9834 9835
+ 112 8
= 159 9837
all 9838
spec 23 5 1831
spec 9839 9776 9840
spec 9836 112 9841
subst 9811 9813 9770 9833 9842
refl 9806
law 9844
subst 9810 9805 9770 9843 9845
+ 9787 1
+ 693 9834
= 9847 9848
* 17 314
+ 9850 5
+ 9851 1
+ 9850 8
= 9852 9853
all 9854
spec 23 4546 1831
spec 9855 9777 9856
spec 9849 112 9857
subst 9804 9806 9771 9846 9858
refl 9799
law 9860
subst 9803 9798 9771 9859 9861
+ 9788 1
+ 9783 9847
= 9863 9864
* 17 9821
+ 9866 5
+ 9867 1
+ 9866 8
= 9868 9869
all 9870
spec 23 9766 1831
spec 9871 9778 9872
spec 9865 112 9873
subst 9797 9799 9772 9862 9874
refl 9793
law 9876
subst 9796 9792 9772 9875 9877
+ 9789 1
+ 5 9863
= 9879 9880
spec 23 1 1831
spec 22 9779 9882
spec 9881 112 9883
subst 9791 9793 9773 9878 9884
= 9745 1985
= 9744 1
+ 9765 266
+ 51 9888
* 13 9889
+ 5 17
+ 9782 400
+ 51 9892
* 9891 9893
= 9894 1
+ 9766 4546
+ 1 9896
+ 9897 9777
+ 9783 693
+ 5 9899
+ 9900 9786
= 9901 1
+ 9896 9777
+ 1 9903
+ 9899 9786
+ 5 9905
= 9906 8
+ 9899 1
+ 9783 9809
= 9908 9909
spec 9871 4546 9872
spec 9910 9777 9911
refl 9904
law 9913
subst 9907 9903 9779 9912 9914
+ 9900 1
+ 5 9908
= 9916 9917
spec 22 9896 9882
spec 9918 9777 9919
subst 9902 9904 9780 9915 9920
* 1 9889
* 5 9889
+ 9922 9923
* 5 9893
* 17 9893
+ 9925 9926
= 9927 1
+ 9897 9923
+ 9900 9926
= 9930 9916
= 9926 1
* 5 51
* 5 9888
+ 9933 9934
* 17 51
* 17 9892
+ 9936 9937
= 9938 1
+ 5 9934
+ 17 9937
= 9941 25
+ 9782 1
* 17 9943
+ 9784 70
= 9944 9945
* 112 8
+ 148 884
= 9947 9948
all 9949
spec 74 5 1831
spec 9950 9765 9951
spec 9946 266 9952
refl 9940
law 9954
subst 9942 9934 9776 9953 9955
+ 1 9937
= 9938 9957
refl 9935
law 9959
subst 9958 9933 5 4502 9960
subst 9939 9940 9777 9956 9961
* 17 223
+ 9936 70
= 9963 9964
spec 9950 51 9951
spec 9965 9888 9966
subst 9932 9935 9777 9962 9967
refl 9929
law 9969
subst 9931 9923 9777 9968 9970
+ 1 9926
= 9927 9972
= 9925 1
* 1 9888
+ 52 9975
* 5 9892
+ 9933 9977
= 9978 1
+ 1 9975
+ 5 9977
= 9981 8
* 5 9943
+ 9783 59
= 9983 9984
spec 74 1 1831
spec 73 9765 9986
spec 9985 266 9987
refl 9980
law 9989
subst 9982 9975 9896 9988 9990
+ 1 9977
= 9978 9992
spec 53 1 1831
refl 9976
law 9995
subst 9993 52 1 9994 9996
subst 9979 9980 9897 9991 9997
* 5 223
+ 9933 59
= 9999 10000
spec 73 51 9986
spec 10001 9888 10002
subst 9974 9976 9897 9998 10003
refl 9924
law 10005
subst 9973 9922 9897 10004 10006
subst 9928 9929 9898 9971 10007
* 9891 1
+ 59 70
= 10009 10010
spec 80 1 1831
spec 79 5 10012
spec 10011 9889 10013
subst 9895 9924 9898 10008 10014
subst 9895 9898 9780 9921 10015
* 13 8689
* 9891 8720
= 10018 10009
= 8720 1
+ 9888 51
+ 9892 51
= 10022 1
+ 51 266
+ 9765 10024
+ 9782 223
+ 51 9943
= 10026 10027
+ 9821 8
+ 9821 1
+ 5 10030
= 10029 10031
all 10032
spec 34 9765 1831
spec 10033 51 10034
spec 10028 266 10035
+ 9765 1792
+ 9782 1844
= 10038 9943
+ 1 400
= 1704 10040
spec 15 266 1831
spec 10041 51 10042
refl 10037
law 10044
subst 10039 1792 10024 10043 10045
+ 9892 1
+ 9782 1704
= 10047 10048
+ 9821 5
+ 10050 1
= 10051 10029
all 10052
spec 23 9765 1831
spec 10053 266 10054
spec 10049 51 10055
subst 10023 10037 10025 10046 10056
subst 10023 10025 9889 10036 10057
s 9888
= 1 10022
+ 9888 0
s 10061
+ 9892 0
s 10063
= 10064 193
add0 9888
law 10066
refl 10062
law 10068
subst 10065 10061 9888 10067 10069
addS 9888 0
law 10071
subst 10023 10062 10059 10070 10072
refl 10021
law 10074
subst 10060 10021 10059 10073 10075
= 8720 193
= 8719 1
* 4843 266
* 10024 400
= 10080 1
+ 266 9765
spec 10041 9765 10042
+ 9427 9765
* 51 400
+ 10085 9782
+ 1 9782
= 10086 10087
spec 56 266 1831
refl 10084
law 10090
subst 10088 9427 266 10089 10091
* 10024 1
+ 55 3935
= 10093 10094
+ 51 5
* 10096 1
+ 55 59
= 10097 10098
all 10099
spec 80 51 1831
spec 10100 127 10101
spec 10095 266 10102
subst 10081 10084 10082 10092 10103
subst 10081 10082 9888 10083 10104
= 8719 2887
= 533 1
= 1 1792
= 1792 1
= 4413 193
add0 127
law 10111
refl 1993
law 10113
subst 10110 1992 127 10112 10114
addS 127 0
law 10116
subst 10109 1993 425 10115 10117
refl 1833
law 10119
subst 10108 1833 425 10118 10120
subst 10107 1833 4843 4858 10121
refl 8688
law 10123
subst 10106 425 4843 10122 10124
subst 10078 10079 9888 10105 10125
refl 8689
law 10127
subst 10077 8688 9888 10126 10128
subst 10020 10059 10021 10076 10129
subst 10020 10021 9889 10058 10130
refl 10017
law 10132
subst 10019 8689 9889 10131 10133
= 9744 8725
spec 9278 1 9279
refl 9740
law 10137
subst 10135 8 13 10136 10138
subst 9887 10017 9890 10134 10139
subst 9887 9890 9780 10016 10140
refl 9741
law 10142
subst 9886 9740 9780 10141 10143
subst 9775 9781 9773 9885 10144
subst 9774 9741 9773 10145 10143
+ 9770 9897
+ 5358 127
+ 9784 10148
+ 17 10149
+ 10150 9900
= 10151 1
+ 4546 9769
+ 9766 10153
+ 1 10154
+ 5 10155
+ 693 10149
+ 9783 10157
+ 5 10158
+ 17 10159
= 10160 1
+ 5 10154
+ 1 10162
+ 17 10158
+ 5 10164
= 10165 8
= 10164 1
+ 5 10153
+ 9766 10168
+ 17 10157
+ 9783 10170
= 10171 9802
+ 17 9809
+ 693 25
= 10173 10174
+ 5 113
= 9837 10176
all 10177
spec 34 5 1831
spec 10178 4546 10179
spec 10175 9769 10180
refl 10169
law 10182
subst 10172 10168 9771 10181 10183
+ 17 9802
+ 9783 25
= 10185 10186
spec 10178 9766 10179
spec 10187 10153 10188
subst 10167 10169 9772 10184 10189
refl 10163
law 10191
subst 10166 10162 9772 10190 10192
spec 10178 1 10179
spec 32 10154 10194
subst 10161 10163 9773 10193 10195
+ 9769 9897
+ 5 10197
+ 10149 9900
+ 17 10199
= 10200 25
= 10199 1
+ 4546 9768
+ 9766 10203
+ 1 10204
+ 9767 10205
+ 693 10148
+ 9783 10207
+ 5 10208
+ 9784 10209
= 10210 1
+ 9767 10204
+ 1 10212
+ 9784 10208
+ 5 10214
= 10215 8
= 10214 1
+ 9767 10203
+ 9766 10218
+ 9784 10207
+ 9783 10220
= 10221 9802
+ 9784 9809
+ 9784 1
+ 693 10224
= 10223 10225
+ 9822 1
+ 5 10227
= 9825 10228
all 10229
spec 34 9767 1831
spec 10230 4546 10231
spec 10226 9768 10232
refl 10219
law 10234
subst 10222 10218 10153 10233 10235
+ 9784 9802
+ 9783 10224
= 10237 10238
spec 10230 9766 10231
spec 10239 10203 10240
subst 10217 10219 10154 10236 10241
refl 10213
law 10243
subst 10216 10212 10154 10242 10244
+ 9784 8
+ 5 10224
= 10246 10247
spec 10230 1 10231
spec 10248 10204 10249
subst 10211 10213 10155 10245 10250
+ 9768 9897
+ 9767 10252
+ 10148 9900
+ 9784 10254
= 10255 10224
= 10254 1
+ 4546 112
+ 9766 10258
+ 1 10259
+ 267 10260
+ 693 127
+ 9783 10262
+ 5 10263
+ 5358 10264
= 10265 1
+ 267 10259
+ 1 10267
+ 5358 10263
+ 5 10269
= 10270 8
= 10269 1
+ 267 10258
+ 9766 10273
+ 5358 10262
+ 9783 10275
= 10276 9802
+ 5358 9809
+ 693 9818
= 10278 10279
+ 5520 8
+ 5520 1
+ 5 10282
= 10281 10283
all 10284
spec 34 267 1831
spec 10285 4546 10286
spec 10280 112 10287
refl 10274
law 10289
subst 10277 10273 10203 10288 10290
+ 5358 9802
+ 9783 9818
= 10292 10293
spec 10285 9766 10286
spec 10294 10258 10295
subst 10272 10274 10204 10291 10296
refl 10268
law 10298
subst 10271 10267 10204 10297 10299
+ 5358 8
+ 5 9818
= 10301 10302
spec 10285 1 10286
spec 10303 10259 10304
subst 10266 10268 10205 10300 10305
+ 112 9897
+ 267 10307
+ 127 9900
+ 5358 10309
= 10310 9818
= 10309 1
+ 112 9896
+ 1 10313
+ 127 9899
+ 5 10315
= 10316 8
= 10315 1
+ 112 4546
+ 9766 10319
+ 127 693
+ 9783 10321
= 10322 9802
spec 1986 4546 1987
refl 10320
law 10325
subst 10323 10319 10258 10324 10326
+ 127 9802
+ 9783 128
= 10328 10329
+ 266 8
+ 5 1380
= 10331 10332
all 10333
spec 34 112 1831
spec 10334 9766 10335
spec 10330 4546 10336
subst 10318 10320 10259 10327 10337
refl 10314
law 10339
subst 10317 10313 10259 10338 10340
spec 10334 1 10335
spec 4850 9896 10342
subst 10312 10314 10260 10341 10343
refl 10308
law 10345
subst 10311 10307 10260 10344 10346
+ 10148 1
+ 5358 128
= 10348 10349
+ 5520 5
+ 10351 1
= 10352 10281
all 10353
spec 23 267 1831
spec 10354 112 10355
spec 10350 9897 10356
subst 10257 10308 10261 10347 10357
subst 10257 10261 10205 10306 10358
refl 10253
law 10360
subst 10256 10252 10205 10359 10361
+ 10149 1
+ 9784 10348
= 10363 10364
spec 9827 9768 9828
spec 10365 9897 10366
subst 10202 10253 10206 10362 10367
subst 10202 10206 10155 10251 10368
refl 10198
law 10370
subst 10201 10197 10155 10369 10371
+ 10150 1
+ 17 10363
= 10373 10374
spec 9839 9769 9840
spec 10375 9897 10376
subst 10152 10198 10156 10372 10377
subst 10152 10156 9773 10196 10378
+ 9770 9508
+ 10150 9757
= 10381 10373
= 9757 1
* 9889 1
* 9893 5
= 10385 1
* 9888 1
+ 55 10387
* 9892 5
+ 232 10389
= 10390 1
+ 1 10387
+ 5 10389
= 10393 8
= 10389 1
* 9765 1
+ 10396 3935
* 9782 5
* 400 5
+ 10398 10399
= 10400 1
+ 9766 3935
+ 9783 10399
= 10403 9802
* 400 1
= 10405 2887
spec 66 266 1831
spec 10406 1 10407
refl 10402
law 10409
subst 10404 3935 4546 10408 10410
+ 1 10399
= 10400 10412
= 10398 1
* 127 4546
* 266 693
= 10416 1
* 4723 266
* 267 1
* 5 3935
= 10419 10420
spec 85 127 4719
spec 10421 266 10422
* 3930 266
* 4734 400
= 10425 2887
= 3935 4546
spec 66 127 1831
spec 10427 1 10428
refl 10424
law 10430
subst 10426 3930 4723 10429 10431
= 1 10425
* 10399 1
* 400 59
= 10434 10435
all 10436
spec 86 127 1831
spec 10437 1 10438
spec 4737 266 10439
subst 10433 10424 10415 10440 10431
subst 10417 10424 10418 10432 10441
subst 10417 10418 9766 10423 10442
* 127 3935
* 266 10399
= 10445 3935
refl 10444
law 10447
subst 10446 3935 4546 10408 10448
* 9782 1
* 266 10405
= 10450 10451
spec 10437 266 10438
spec 10452 1 10453
subst 10414 10444 10415 10449 10454
subst 10414 10415 9766 10443 10455
refl 10397
law 10457
subst 10413 10396 9766 10456 10458
subst 10401 10402 9896 10411 10459
* 9892 1
+ 10450 10405
= 10461 10462
* 10050 1
* 9821 1
+ 10465 59
= 10464 10466
all 10467
spec 80 9765 1831
spec 10468 266 10469
spec 10463 1 10470
subst 10395 10397 9896 10460 10471
refl 10392
law 10473
subst 10394 10387 9896 10472 10474
+ 1 10389
= 10390 10476
spec 56 1 1831
refl 10388
law 10479
subst 10477 55 1 10478 10480
subst 10391 10392 9897 10475 10481
* 9893 1
+ 55 10461
= 10483 10484
spec 10100 9888 10101
spec 10485 1 10486
subst 10386 10388 9897 10482 10487
= 9757 64
subst 10489 8689 9889 10131 9760
subst 10383 10384 9897 10488 10490
refl 10380
law 10492
subst 10382 9508 9897 10491 10493
+ 1 9757
= 9763 10495
= 9754 1
= 9754 1985
= 9753 1
= 9753 70
refl 9747
law 10501
subst 10500 8689 9889 10131 10502
subst 10499 9923 9777 9968 10503
refl 9748
law 10505
subst 10498 9747 9777 10504 10506
subst 10497 9805 9770 9843 10507
+ 9748 9508
refl 10509
law 10510
subst 10496 9748 9770 10508 10511
subst 9764 10380 10147 10494 10512
subst 9764 10147 9773 10379 10513
subst 9764 9773 9741 10146 10514
subst 9756 9508 17 9762 10515
subst 9746 9748 400 9752 10516
mp 9742 9743 10517
intro 10518
mp 9739 1831 10519
intro 10520
gen 10521
mp 9733 1831 10522
intro 10523
dne 10524
mp 9730 1831 10525
intro 10526
gen 10527
mp 669 9725 10528
intro 10529
dne 10530
mp 1041 9719 10531
intro 10532
intro 10533
intro 10534
gen 10535
gen 10536
gen 10537
gen 10538
gen 10539
mp 1051 9712 10540
intro 10541
+ 4409 17
* 427 10543
+ 112 10544
= 10545 1
* 1 360
* 17 112
* 1 10548
* 112 112
* 17 10550
* 1 10551
+ 17 10548
+ 5 10553
+ 10552 10554
+ 10549 10555
+ 10547 10556
+ 64 10557
* 5 10543
+ 10559 112
* 10560 425
+ 10561 17
= 1 10562
= 10562 1
+ 10552 10553
+ 10549 10565
+ 10547 10566
+ 64 10567
+ 10568 5
* 5 7039
* 112 127
* 5 10571
* 127 127
* 112 10573
* 5 10574
+ 112 10571
+ 10575 10576
+ 10572 10577
+ 10570 10578
+ 1307 10579
+ 10580 17
= 10581 1
+ 10567 5
+ 64 10583
+ 10579 17
+ 1307 10585
+ 1307 1
= 10586 10587
= 10585 1
+ 10566 5
+ 10547 10590
+ 10578 17
+ 10570 10592
+ 10570 1
= 10593 10594
= 10592 1
+ 10565 5
+ 10549 10597
+ 10577 17
+ 10572 10599
+ 10572 1
= 10600 10601
= 10599 1
+ 10553 5
+ 10552 10604
+ 10576 17
+ 10575 10606
+ 10575 1
= 10607 10608
= 10606 1
+ 5 10548
+ 17 10611
+ 112 25
+ 17 113
= 10613 10614
spec 4851 5 4852
spec 10615 10548 10616
+ 10548 5
+ 17 10618
+ 10571 17
+ 112 10620
= 10621 113
+ 10571 1
+ 1 10571
= 10623 10624
spec 15 10548 1831
spec 10625 5 10626
refl 10619
law 10628
subst 10622 10618 10611 10627 10629
+ 10576 1
+ 112 10623
= 10631 10632
spec 4868 10548 4869
spec 10633 5 10634
subst 10610 10619 10612 10630 10635
subst 10610 10612 10554 10617 10636
refl 10605
law 10638
subst 10609 10604 10554 10637 10639
+ 10577 1
+ 10575 10631
= 10641 10642
* 266 266
* 127 10644
* 17 10645
+ 10646 5
+ 10647 1
+ 10646 8
= 10648 10649
all 10650
spec 23 10552 1831
spec 10651 10553 10652
spec 10643 5 10653
subst 10603 10605 10555 10640 10654
refl 10598
law 10656
subst 10602 10597 10555 10655 10657
+ 10578 1
+ 10572 10641
= 10659 10660
* 17 9765
+ 10662 5
+ 10663 1
+ 10662 8
= 10664 10665
all 10666
spec 23 10549 1831
spec 10667 10565 10668
spec 10661 5 10669
subst 10596 10598 10556 10658 10670
refl 10591
law 10672
subst 10595 10590 10556 10671 10673
+ 10579 1
+ 10570 10659
= 10675 10676
* 17 1219
+ 10678 5
+ 10679 1
+ 10678 8
= 10680 10681
all 10682
spec 23 10547 1831
spec 10683 10566 10684
spec 10677 5 10685
subst 10589 10591 10557 10674 10686
refl 10584
law 10688
subst 10588 10583 10557 10687 10689
+ 10580 1
+ 1307 10675
= 10691 10692
+ 10618 1
+ 10548 8
= 10694 10695
all 10696
spec 23 64 1831
spec 10697 10567 10698
spec 10693 5 10699
subst 10582 10584 10558 10690 10700
= 10562 42
= 10561 1
+ 10549 17
+ 64 10704
* 10705 1982
+ 10572 112
+ 1307 10707
* 10708 4843
= 10709 1
+ 64 10547
+ 10711 10566
+ 1307 10570
+ 10713 1
+ 1307 10594
= 10714 10715
spec 10697 10547 10698
spec 10716 10566 10717
* 64 1982
* 10704 1982
+ 10719 10720
* 1307 4843
* 10707 4843
+ 10722 10723
= 10724 1
+ 10711 10720
+ 10713 10723
= 10727 10714
= 10723 1
+ 10549 10552
+ 10730 10553
+ 10572 10575
+ 10732 1
+ 10572 10608
= 10733 10734
spec 10667 10552 10668
spec 10735 10553 10736
* 10549 1982
* 17 1982
+ 10738 10739
* 10572 4843
* 112 4843
+ 10741 10742
= 10743 1
+ 10730 10739
+ 10732 10742
= 10746 10733
= 10742 1
+ 9936 10548
* 112 51
+ 10750 10571
= 10751 10624
spec 53 17 1831
refl 10749
law 10754
subst 10752 9936 17 10753 10755
* 112 223
+ 10750 884
= 10757 10758
* 127 8
+ 4019 3930
= 10760 10761
all 10762
spec 74 17 1831
spec 10763 51 10764
spec 10759 112 10765
subst 10748 10749 10553 10756 10766
refl 10745
law 10768
subst 10747 10739 10553 10767 10769
+ 1 10742
= 10743 10771
= 10741 1
* 10549 51
* 10549 112
+ 10774 10775
* 10572 51
* 10572 127
+ 10777 10778
= 10779 1
+ 10549 10775
+ 10572 10778
= 10782 10601
= 10778 1
* 10548 112
* 1 10785
* 10571 127
* 5 10787
= 10788 59
* 10571 1
* 112 3930
= 10790 10791
all 4733
spec 86 17 1831
spec 10793 112 10794
spec 10792 112 10795
refl 10786
law 10797
subst 10789 10785 10551 10796 10798
* 10572 1
* 5 10790
= 10800 10801
spec 85 10548 4719
spec 10802 112 10803
subst 10784 10786 10552 10799 10804
refl 10781
law 10806
subst 10783 10775 10552 10805 10807
+ 1 10778
= 10779 10809
spec 53 10549 1831
refl 10776
law 10812
subst 10810 10774 10549 10811 10813
subst 10780 10781 10730 10808 10814
* 10572 223
+ 10777 10800
= 10816 10817
* 10662 8
* 10662 5
* 10662 1
+ 10820 10821
= 10819 10822
all 10823
spec 74 10549 1831
spec 10824 51 10825
spec 10818 112 10826
subst 10773 10776 10730 10815 10827
refl 10740
law 10829
subst 10772 10738 10730 10828 10830
subst 10744 10745 10731 10770 10831
* 10707 1
+ 10800 884
= 10833 10834
* 10663 1
+ 10821 59
= 10836 10837
all 10838
spec 80 10549 1831
spec 10839 17 10840
spec 10835 1982 10841
subst 10729 10740 10731 10832 10842
subst 10729 10731 10566 10737 10843
refl 10726
law 10845
subst 10728 10720 10566 10844 10846
+ 1 10723
= 10724 10848
= 10722 1
* 64 51
* 64 112
+ 10851 10852
* 1307 51
* 1307 127
+ 10854 10855
= 10856 1
+ 64 10852
+ 1307 10855
= 10859 10587
* 1307 1
* 5 70
= 10861 10862
spec 85 5 4719
spec 10863 112 10864
refl 10858
law 10866
subst 10860 10852 10547 10865 10867
+ 1 10855
= 10856 10869
spec 53 64 1831
refl 10853
law 10872
subst 10870 10851 64 10871 10873
subst 10857 10858 10711 10868 10874
* 1307 223
+ 10854 10861
= 10876 10877
* 10548 8
* 10548 5
* 10548 1
+ 10880 10881
= 10879 10882
all 10883
spec 74 64 1831
spec 10884 51 10885
spec 10878 112 10886
subst 10850 10853 10711 10875 10887
refl 10721
law 10889
subst 10849 10719 10711 10888 10890
subst 10725 10726 10712 10847 10891
* 10708 1
+ 10861 10833
= 10893 10894
* 10618 1
+ 10881 59
= 10896 10897
all 10898
spec 80 64 1831
spec 10899 10704 10900
spec 10895 1982 10901
subst 10710 10721 10712 10892 10902
subst 10710 10712 10568 10718 10903
* 10705 334
* 10708 425
= 10906 10893
refl 10905
law 10908
subst 10907 334 1982 2006 10909
* 1 425
= 10561 10911
= 10560 1
+ 64 10549
+ 10914 17
+ 1307 10572
+ 10916 1
+ 1307 10601
= 10917 10918
spec 10697 10549 10698
spec 10919 17 10920
= 10560 4816
= 10559 1
* 1 10611
* 5 25
+ 1307 59
= 10925 10926
spec 73 5 9986
spec 10927 10548 10928
= 10559 59
= 10543 1
= 10543 42
spec 4724 17 4725
refl 1020
law 10934
subst 10932 934 10548 10933 10935
subst 10931 10618 10611 10627 10936
refl 1023
law 10938
subst 10930 1020 10611 10937 10939
subst 10923 10924 10914 10929 10940
refl 1024
law 10942
subst 10922 1023 10914 10941 10943
subst 10913 10915 10705 10921 10944
refl 1025
law 10946
subst 10912 1024 10705 10945 10947
subst 10703 10905 10706 10910 10948
subst 10703 10706 10568 10904 10949
refl 1026
law 10951
subst 10702 1025 10568 10950 10952
subst 10564 10569 10558 10701 10953
subst 10563 1026 10558 10954 10952
+ 10552 10611
+ 10549 10956
+ 10547 10957
+ 64 10958
+ 17 10959
+ 17 10571
+ 10575 10961
+ 10572 10962
+ 10570 10963
+ 1307 10964
+ 112 10965
= 10966 1
+ 17 10958
+ 64 10968
+ 112 10964
+ 1307 10970
= 10971 10587
= 10970 1
+ 17 10957
+ 10547 10974
+ 112 10963
+ 10570 10976
= 10977 10594
= 10976 1
+ 17 10956
+ 10549 10980
+ 112 10962
+ 10572 10982
= 10983 10601
= 10982 1
+ 10552 10612
+ 112 10961
+ 10575 10987
= 10988 10608
refl 10986
law 10990
subst 10989 10612 10554 10617 10991
+ 112 10608
+ 10575 113
= 10993 10994
spec 4851 10552 4852
spec 10995 10611 10996
subst 10985 10986 10555 10992 10997
refl 10981
law 10999
subst 10984 10980 10555 10998 11000
+ 112 10601
+ 10572 113
= 11002 11003
spec 4851 10549 4852
spec 11004 10956 11005
subst 10979 10981 10556 11001 11006
refl 10975
law 11008
subst 10978 10974 10556 11007 11009
+ 112 10594
+ 10570 113
= 11011 11012
spec 4851 10547 4852
spec 11013 10957 11014
subst 10973 10975 10557 11010 11015
refl 10969
law 11017
subst 10972 10968 10557 11016 11018
+ 112 10587
+ 1307 113
= 11020 11021
spec 4851 64 4852
spec 11022 10958 11023
subst 10967 10969 10558 11019 11024
= 10545 113
= 10544 1
+ 1 800
+ 51 11028
* 11029 10611
+ 5 457
+ 51 11031
* 11032 10961
= 11033 1
+ 10547 10730
+ 64 11035
+ 10611 11036
+ 10570 10732
+ 1307 11038
+ 10961 11039
= 11040 1
+ 10552 10548
+ 10549 11042
+ 10547 11043
+ 64 11044
+ 5 11045
+ 10575 10571
+ 10572 11047
+ 10570 11048
+ 1307 11049
+ 17 11050
= 11051 1
+ 5 11044
+ 64 11053
+ 17 11049
+ 1307 11055
= 11056 10587
= 11055 1
+ 5 11043
+ 10547 11059
+ 17 11048
+ 10570 11061
= 11062 10594
= 11061 1
+ 5 11042
+ 10549 11065
+ 17 11047
+ 10572 11067
= 11068 10601
+ 17 10608
+ 10575 25
= 11070 11071
spec 10178 10552 10179
spec 11072 10548 11073
refl 11066
law 11075
subst 11069 11065 10956 11074 11076
+ 17 10601
+ 10572 25
= 11078 11079
spec 10178 10549 10179
spec 11080 11042 11081
subst 11064 11066 10957 11077 11082
refl 11060
law 11084
subst 11063 11059 10957 11083 11085
+ 17 10594
+ 10570 25
= 11087 11088
spec 10178 10547 10179
spec 11089 11043 11090
subst 11058 11060 10958 11086 11091
refl 11054
law 11093
subst 11057 11053 10958 11092 11094
+ 17 10587
+ 1307 25
= 11096 11097
spec 10178 64 10179
spec 11098 11044 11099
subst 11052 11054 10959 11095 11100
+ 10548 11036
+ 5 11102
+ 10571 11039
+ 17 11104
= 11105 25
= 11104 1
+ 10548 11035
+ 64 11108
+ 10571 11038
+ 1307 11110
= 11111 10587
= 11110 1
+ 10548 10730
+ 10547 11114
+ 10571 10732
+ 10570 11116
= 11117 10594
= 11116 1
+ 10548 10552
+ 10549 11120
+ 10571 10575
+ 10572 11122
= 11123 10601
spec 10625 10552 10626
refl 11121
law 11126
subst 11124 11120 11042 11125 11127
+ 10571 10601
+ 10572 10623
= 11129 11130
+ 9765 8
+ 9765 1
+ 5 11133
= 11132 11134
all 11135
spec 34 10548 1831
spec 11136 10549 11137
spec 11131 10552 11138
subst 11119 11121 11043 11128 11139
refl 11115
law 11141
subst 11118 11114 11043 11140 11142
+ 10571 10594
+ 10570 10623
= 11144 11145
spec 11136 10547 11137
spec 11146 10730 11147
subst 11113 11115 11044 11143 11148
refl 11109
law 11150
subst 11112 11108 11044 11149 11151
+ 10571 10587
+ 1307 10623
= 11153 11154
spec 11136 64 11137
spec 11155 11035 11156
subst 11107 11109 11045 11152 11157
refl 11103
law 11159
subst 11106 11102 11045 11158 11160
+ 10961 1
+ 17 10623
= 11162 11163
spec 9839 10548 9840
spec 11164 11036 11165
subst 11041 11103 11046 11161 11166
subst 11041 11046 10959 11101 11167
* 51 10611
* 11028 10611
+ 11169 11170
* 51 10961
* 11031 10961
+ 11172 11173
= 11174 1
+ 10611 11170
+ 10961 11173
= 11177 11162
= 11173 1
+ 10547 10552
+ 10914 11180
+ 10570 10575
+ 10916 11182
= 11183 1
+ 10549 11180
+ 64 11185
+ 10572 11182
+ 1307 11187
= 11188 10587
+ 10572 10594
+ 10570 10601
= 11190 11191
+ 10662 1
+ 5 11193
= 10665 11194
all 11195
spec 34 10549 1831
spec 11196 10547 11197
spec 11192 10552 11198
refl 11186
law 11200
subst 11189 11185 11035 11199 11201
spec 10919 11180 10920
subst 11184 11186 11036 11202 11203
* 800 10611
+ 10924 11205
* 5 10961
* 457 10961
+ 11207 11208
= 11209 1
+ 10914 11205
+ 10916 11208
= 11212 10917
= 11208 1
* 800 5
* 800 10548
+ 11215 11216
* 457 17
* 457 10571
+ 11218 11219
= 11220 1
+ 10547 11216
+ 10570 11219
= 11223 10594
= 11219 1
* 112 10548
* 1 11226
* 127 10571
* 5 11228
= 11229 59
= 11228 1
* 934 112
* 4409 127
= 11233 4723
refl 11232
law 11235
subst 11234 934 10548 10933 11236
= 1 11233
* 4409 1
* 127 884
= 11239 11240
spec 4738 17 4739
spec 11241 112 11242
subst 11238 11232 11226 11243 11236
subst 11231 11232 10785 11237 11244
subst 11231 10785 10551 10796 11245
refl 11227
law 11247
subst 11230 11226 10551 11246 11248
spec 4718 10548 4720
subst 11225 11227 10552 11249 11250
refl 11222
law 11252
subst 11224 11216 10552 11251 11253
+ 1 11219
= 11220 11255
= 11218 1
* 1 148
* 5 146
= 11259 59
spec 4724 5 4725
refl 11258
law 11262
subst 11260 148 360 11261 11263
spec 4718 5 4720
subst 11257 11258 10547 11264 11265
refl 11217
law 11267
subst 11256 11215 10547 11266 11268
subst 11221 11222 11180 11254 11269
* 457 25
+ 11218 4716
= 11271 11272
* 6614 8
* 6614 5
* 6614 1
+ 11275 11276
= 11274 11277
all 11278
spec 74 800 1831
spec 11279 5 11280
spec 11273 10548 11281
subst 11214 11217 11180 11270 11282
refl 11211
law 11284
subst 11213 11205 11180 11283 11285
+ 1 11208
= 11209 11287
refl 11206
law 11289
subst 11288 10924 10914 10929 11290
subst 11210 11211 11181 11286 11291
* 11031 1
+ 59 4716
= 11293 11294
spec 79 800 10012
spec 11295 10611 11296
subst 11179 11206 11181 11292 11297
subst 11179 11181 11036 11204 11298
refl 11176
law 11300
subst 11178 11170 11036 11299 11301
+ 1 11173
= 11174 11303
= 11172 1
* 51 10548
+ 232 11306
* 51 10571
+ 7213 11308
= 11309 1
+ 5 11306
+ 17 11308
= 11312 25
spec 56 10548 1831
refl 11311
law 11315
subst 11313 11306 10548 11314 11316
+ 1 11308
= 11309 11318
spec 56 5 1831
refl 11307
law 11321
subst 11319 232 5 11320 11322
subst 11310 11311 10611 11317 11323
* 51 25
+ 7213 55
= 11325 11326
* 51 8
+ 232 55
= 11328 11329
all 11330
spec 74 51 1831
spec 11331 5 11332
spec 11327 10548 11333
subst 11305 11307 10611 11324 11334
refl 11171
law 11336
subst 11304 11169 10611 11335 11337
subst 11175 11176 11037 11302 11338
* 11032 1
+ 55 11293
= 11340 11341
spec 10100 11028 10101
spec 11342 10611 11343
subst 11034 11171 11037 11339 11344
subst 11034 11037 10959 11168 11345
* 11029 1020
* 11032 10543
= 11348 11340
refl 11347
law 11350
subst 11349 1020 10611 10937 11351
* 1 10543
= 10544 11353
= 427 1
+ 11028 51
+ 11031 51
= 11357 1
+ 51 800
+ 1 11359
+ 5 223
+ 51 8
= 11361 11362
spec 34 1 1831
spec 33 51 11364
spec 11363 800 11365
+ 800 51
+ 1 11367
+ 457 51
+ 5 11369
= 11370 8
+ 1 457
= 6609 11372
spec 15 800 1831
spec 11373 51 11374
refl 11368
law 11376
subst 11371 11367 11359 11375 11377
+ 11031 1
+ 5 6609
= 11379 11380
spec 22 800 9882
spec 11381 51 11382
subst 11358 11368 11360 11378 11383
subst 11358 11360 11029 11366 11384
s 11028
= 1 11357
+ 11028 0
s 11388
+ 11031 0
s 11390
= 11391 193
add0 11028
law 11393
refl 11389
law 11395
subst 11392 11388 11028 11394 11396
addS 11028 0
law 11398
subst 11358 11389 11386 11397 11399
refl 11356
law 11401
subst 11387 11356 11386 11400 11402
= 427 193
= 426 1
* 1982 1
* 4843 5
= 11407 1
+ 55 884
+ 232 4019
= 11410 1
+ 1 884
+ 5 4019
= 11413 8
refl 11412
law 11415
subst 11414 884 800 4726 11416
+ 1 4019
= 11410 11418
refl 11409
law 11420
subst 11419 55 1 10478 11421
subst 11411 11412 11028 11417 11422
* 4843 1
+ 55 3930
= 11424 11425
spec 10100 112 10101
spec 11426 1 11427
subst 11408 11409 11028 11423 11428
= 426 64
refl 618
law 11431
subst 11430 334 1982 2006 11432
subst 11405 11406 11028 11429 11433
refl 1019
law 11435
subst 11404 618 11028 11434 11436
subst 11355 11386 11356 11403 11437
subst 11355 11356 11029 11385 11438
refl 1021
law 11440
subst 11354 1019 11029 11439 11441
subst 11027 11347 11030 11352 11442
subst 11027 11030 10959 11346 11443
refl 1022
law 11445
subst 11026 1021 10959 11444 11446
subst 10546 10960 10558 11025 11447
subst 10546 10558 1026 10955 11448
gen 11449
gen 11450
gen 11451
gen 11452
mp 1031 10542 11453
intro 11454
imp 1000 9305
all 11456
imp 11457 89
all 11458
imp 11459 89
imp 204 11460
all 11461
spec 11461 1 1831
spec 92 1 1831
mp 92 11463 11464
intro 11465
imp 630 9305
all 11467
imp 11468 89
all 11469
imp 11470 89
imp 219 11471
imp 11461 11472
all 11473
= 7 0
imp 11475 89
all 11476
imp 11477 89
imp 11478 1009
all 11479
imp 11480 89
all 11481
imp 11482 89
imp 97 11483
ind 11461
* 6 112
s 11486
* 11487 1
* 252 0
s 11489
= 11488 11490
imp 11491 89
all 11492
imp 11493 89
imp 11478 11494
all 11495
spec 11481 0 1831
imp 97 186
imp 250 11498
spec 2749 0 2750
spec 11499 1 11500
mp 11478 11501 1831
mp 97 11502 5603
mp 180 2744 11503
intro 11504
dne 11505
intro 11506
gen 11507
mp 11496 11497 11508
intro 11509
intro 11510
mp 11484 11485 11511
spec 9242 5 9243
mp 102 11513 9245
mp 219 11514 1831
mp 204 1831 11515
= 7 425
imp 11517 89
all 11518
imp 11519 89
* 8720 17
s 11521
= 9315 11522
imp 11523 89
all 11524
imp 11525 89
imp 11520 11526
all 11527
imp 11528 89
all 11529
imp 11530 89
* 961 5
= 11532 9509
imp 11533 89
all 11534
imp 11535 89
imp 11536 89
all 11537
* 1071 5
= 11539 9521
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 1465 11546
imp 2481 11547
imp 8718 11548
imp 1639 11549
imp 8300 8768
imp 227 11551
all 11552
* 1148 5
s 9547
= 11554 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
all 11560
imp 11561 89
imp 219 11562
imp 8849 11563
imp 11553 11564
imp 8764 11565
all 11566
= 59 405
imp 11568 89
all 11569
imp 11570 89
imp 564 11571
imp 227 11572
all 11573
* 1180 5
* 8025 1
s 11576
= 11575 11577
imp 11578 89
all 11579
imp 11580 89
imp 11581 89
all 11582
imp 11583 89
imp 219 11584
imp 956 11585
imp 11574 11586
imp 2953 11587
all 11588
all 11589
spec 977 112 1831
spec 11590 17 11591
spec 11567 17 11592
spec 11550 5 11593
mp 945 11594 1831
mp 952 11595 1831
mp 2477 11596 2578
mp 1201 11597 1831
= 7 533
imp 11599 89
all 11600
imp 11601 89
* 9652 17
s 11603
= 9680 11604
imp 11605 89
all 11606
imp 11607 89
imp 11602 11608
all 11609
imp 11610 89
all 11611
imp 11612 89
= 7 750
imp 11614 89
all 11615
imp 11616 89
* 8992 1
* 9023 17
s 11619
= 11618 11620
imp 11621 89
all 11622
imp 11623 89
imp 11617 11624
all 11625
imp 11626 89
all 11627
imp 11628 89
* 127 11604
+ 11630 17
* 9652 11631
s 11632
= 9680 11633
imp 11634 89
all 11635
imp 11636 89
imp 11602 11637
all 11638
* 17 9509
+ 11640 1
spec 11627 11641 1831
* 1180 1
= 11643 5
imp 11644 89
all 11645
imp 11646 89
s 9757
* 9369 11648
* 112 11648
+ 11650 5
* 8720 11651
s 11652
= 1 11633
* 9652 1
s 11655
* 127 11656
+ 11657 1
* 9652 11658
s 11659
* 9654 11656
= 11660 11661
* 9023 1
s 11663
* 5 11664
+ 11665 1
* 9023 11666
s 11667
* 9023 5
s 11669
* 11670 11664
= 11668 11671
all 11672
spec 988 8720 1831
spec 11673 112 11674
spec 11662 5 11675
refl 11653
law 11677
subst 11654 11653 11649 11676 11678
imp 2703 89
* 9654 11604
= 9680 11681
imp 11682 89
all 11683
imp 11684 89
* 9023 266
s 11686
= 11643 11687
imp 11688 89
all 11689
imp 11690 89
* 11687 5
= 11643 11692
imp 11693 89
all 11694
imp 11695 89
imp 11691 11696
= 9604 17
imp 11698 89
all 11699
imp 11700 89
= 9604 69
imp 11702 89
all 11703
imp 11704 89
imp 11701 11705
all 11706
* 193 400
s 11708
spec 895 11709 1831
spec 11707 9369 11710
spec 11697 11648 11711
= 11618 11687
imp 11713 89
all 11714
imp 11715 89
imp 1703 11716
spec 11717 1 1831
spec 210 1 1831
spec 209 127 11719
spec 898 1 1831
spec 897 127 11721
mp 11602 11722 1831
mp 3249 11720 11723
mp 11680 11724 1831
mp 1379 11718 11725
mp 9684 11712 11726
mp 11685 1831 11727
intro 11728
* 9023 112
s 11730
* 11687 11731
= 11618 11732
imp 11733 89
all 11734
imp 11735 89
subst 2702 1 127 1831 2715
* 750 405
s 11738
* 11739 1
= 11740 5
imp 11741 89
all 11742
imp 11743 89
* 11648 9369
= 1 11681
* 9654 1
* 1 9654
= 11747 11748
spec 66 9369 1831
spec 11749 11648 11750
refl 11649
law 11752
subst 11746 11649 11745 11751 11753
* 7995 1
= 11755 11604
imp 11756 89
all 11757
imp 11758 89
= 11740 11731
imp 11760 89
all 11761
imp 11762 89
* 11731 5
= 11740 11764
imp 11765 89
all 11766
imp 11767 89
imp 11763 11768
* 2962 513
s 11770
* 11771 1
= 11772 17
imp 11773 89
all 11774
imp 11775 89
= 11772 69
imp 11777 89
all 11778
imp 11779 89
imp 11776 11780
all 11781
spec 895 7966 1831
spec 11782 11648 11783
spec 11769 9369 11784
* 7966 17
= 11786 11648
spec 11757 17 1831
mp 11787 11788 1831
intro 11789
mp 11759 11785 11790
subst 11744 11745 11649 11754 11791
subst 11736 127 1 11737 11792
mp 11685 1831 11793
intro 11794
mp 11680 11729 11795
intro 11796
dne 11797
subst 11647 11649 11653 11679 11798
intro 11799
gen 11800
mp 11639 11642 11801
intro 11802
mp 11629 1831 11803
intro 11804
gen 11805
mp 11535 1831 11806
intro 11807
dne 11808
mp 11613 1831 11809
intro 11810
gen 11811
mp 11538 11598 11812
intro 11813
dne 11814
mp 11531 1831 11815
intro 11816
gen 11817
mp 11459 11516 11818
intro 11819
dne 11820
intro 11821
intro 11822
gen 11823
mp 11474 11512 11824
mp 11462 11466 11825
intro 11826
intro 11827
gen 11828
gen 11829
mp 1018 11455 11830
intro 11831
s 148
* 17 11833
+ 11834 5
* 112 11835
s 11836
= 11837 1
* 17 17
* 5 11839
* 1 11840
+ 5490 1307
+ 11841 11842
+ 51 11843
s 934
* 11845 11833
= 1 11846
= 11846 1
+ 51 1307
+ 51 5490
* 11849 11850
+ 51 10548
+ 51 360
* 11852 11853
= 11854 1
+ 11841 1307
+ 11850 11856
* 5 10551
+ 11858 10548
+ 11853 11859
= 11860 1
+ 5490 11856
+ 51 11862
+ 360 11859
+ 51 11864
= 11865 223
+ 11858 1
+ 360 11867
+ 360 1
+ 11858 11869
= 11868 11870
+ 7039 8
+ 7039 1
+ 5 11873
= 11872 11874
all 11875
spec 34 5490 1831
spec 11876 11841 11877
spec 11871 1307 11878
refl 11863
law 11880
subst 11866 11862 11843 11879 11881
+ 11853 1
+ 51 11869
= 11883 11884
+ 10096 1
= 11886 11362
all 11887
spec 23 51 1831
spec 11888 5490 11889
spec 11885 11856 11890
subst 11861 11863 11844 11882 11891
* 51 11850
* 1307 11850
+ 11893 11894
* 51 11853
* 10548 11853
+ 11896 11897
= 11898 1
+ 11850 11894
+ 11853 11897
= 11901 11883
= 11897 1
+ 1307 11841
+ 10548 1
+ 1 10548
= 11905 11906
spec 15 1307 1831
spec 11907 11841 11908
* 1307 5490
+ 10854 11910
* 10548 51
* 10548 360
+ 11912 11913
= 11914 1
+ 1307 11910
+ 10548 11913
= 11917 11905
= 11913 1
* 1 11839
* 5 11920
* 5 10550
* 17 11922
= 11923 1
* 64 11839
spec 10863 11839 10864
* 59 11839
* 69 10550
* 1 10550
= 11928 11929
= 70 5490
spec 66 5 1831
spec 11931 1 11932
refl 11927
law 11934
subst 11930 59 64 11933 11935
= 1 11928
* 148 1
* 112 59
= 11938 11939
all 11940
spec 86 5 1831
spec 11941 1 11942
spec 84 11839 11943
subst 11937 11927 11921 11944 11935
subst 11924 11927 11925 11936 11945
subst 11924 11925 11841 11926 11946
* 17 5490
* 5 11948
* 112 360
* 17 11950
= 11951 70
= 11950 1
* 5490 17
* 360 1
* 5 884
= 11955 11956
spec 85 17 4719
spec 11957 17 11958
* 70 17
* 148 112
= 11961 800
= 884 800
spec 66 17 1831
spec 11963 1 11964
refl 11960
law 11966
subst 11962 70 5490 11965 11967
= 1 11961
spec 10793 1 10794
spec 11940 17 11970
subst 11969 11960 11948 11971 11967
subst 11953 11960 11954 11968 11972
subst 11953 11954 11920 11959 11973
refl 11949
law 11975
subst 11952 11948 11920 11974 11976
* 17 884
= 10881 11978
spec 11941 17 11942
spec 11979 5490 11980
subst 11919 11949 11921 11977 11981
subst 11919 11921 11841 11947 11982
refl 11916
law 11984
subst 11918 11910 11841 11983 11985
+ 1 11913
= 11914 11987
spec 53 1307 1831
refl 11911
law 11990
subst 11988 10854 1307 11989 11991
subst 11915 11916 11904 11986 11992
* 10548 223
+ 11912 10881
= 11994 11995
* 10571 8
* 10571 5
+ 11998 10790
= 11997 11999
all 12000
spec 74 1307 1831
spec 12001 51 12002
spec 11996 5490 12003
subst 11903 11911 11904 11993 12004
subst 11903 11904 11856 11909 12005
refl 11900
law 12007
subst 11902 11894 11856 12006 12008
+ 1 11897
= 11898 12010
= 11896 1
* 51 51
* 51 5490
+ 12013 12014
* 51 360
+ 12013 12016
= 12017 1
+ 51 12014
+ 51 12016
= 12020 223
spec 56 5490 1831
refl 12019
law 12023
subst 12021 12014 5490 12022 12024
+ 1 12016
= 12017 12026
spec 56 51 1831
refl 12015
law 12029
subst 12027 12013 51 12028 12030
subst 12018 12019 11850 12025 12031
* 51 223
+ 12013 55
= 12033 12034
spec 11331 51 11332
spec 12035 5490 12036
subst 12012 12015 11850 12032 12037
refl 11895
law 12039
subst 12011 11893 11850 12038 12040
subst 11899 11900 11857 12009 12041
* 11852 1
+ 55 10881
= 12043 12044
spec 10100 1307 10101
spec 12045 11850 12046
subst 11855 11895 11857 12042 12047
subst 11855 11857 11844 11892 12048
* 11849 979
* 11852 11833
= 12051 12043
= 11833 1
+ 5490 51
+ 1 360
= 11869 12055
spec 15 5490 1831
spec 12056 51 12057
s 5490
+ 360 51
= 1 12060
= 12060 1
+ 5490 0
s 12063
+ 360 0
s 12065
= 12066 193
add0 5490
law 12068
refl 12064
law 12070
subst 12067 12063 5490 12069 12071
addS 5490 0
law 12073
subst 12062 12064 12059 12072 12074
refl 12054
law 12076
subst 12061 12054 12059 12075 12077
= 11833 193
refl 979
law 12080
subst 12079 70 5490 11965 12081
subst 12053 12059 12054 12078 12082
subst 12053 12054 11850 12058 12083
refl 12050
law 12085
subst 12052 979 11850 12084 12086
* 1 11833
= 11846 12088
= 11845 1
+ 1307 51
spec 11907 51 11908
s 1307
+ 10548 51
= 1 12094
= 12094 1
+ 1307 0
s 12097
+ 10548 0
s 12099
= 12100 193
add0 1307
law 12102
refl 12098
law 12104
subst 12101 12097 1307 12103 12105
addS 1307 0
law 12107
subst 12096 12098 12093 12106 12108
refl 12091
law 12110
subst 12095 12091 12093 12109 12111
= 11845 193
spec 11963 5 11964
refl 984
law 12115
subst 12113 69 1307 12114 12116
subst 12090 12093 12091 12112 12117
subst 12090 12091 11849 12092 12118
refl 985
law 12120
subst 12089 984 11849 12119 12121
subst 11848 12050 11851 12087 12122
subst 11848 11851 11844 12049 12123
subst 11847 985 11844 12124 12121
+ 11843 51
+ 360 10548
+ 11858 12127
+ 12128 51
= 12129 1
+ 51 11842
+ 11841 12131
+ 11858 223
+ 51 11867
= 12133 12134
* 17 10574
+ 12136 8
+ 12136 1
+ 5 12138
= 12137 12139
all 12140
spec 34 11841 1831
spec 12141 51 12142
spec 12135 11842 12143
+ 11842 51
+ 11841 12145
+ 12127 51
+ 11858 12147
= 12148 11867
= 12147 1
+ 5490 11849
+ 360 223
= 12152 11884
spec 11876 51 11877
spec 12153 1307 12154
+ 5490 12091
+ 360 12094
= 12157 11869
refl 12156
law 12159
subst 12158 12091 11849 12092 12160
+ 12127 1
+ 360 11905
= 12162 12163
+ 7039 5
+ 12165 1
= 12166 11872
all 12167
spec 23 5490 1831
spec 12168 1307 12169
spec 12164 51 12170
subst 12150 12156 12151 12161 12171
subst 12150 12151 12131 12155 12172
refl 12146
law 12174
subst 12149 12145 12131 12173 12175
+ 12128 1
+ 11858 12162
= 12177 12178
+ 12136 5
+ 12180 1
= 12181 12137
all 12182
spec 23 11841 1831
spec 12183 11842 12184
spec 12179 51 12185
subst 12130 12146 12132 12176 12186
subst 12130 12132 11844 12144 12187
s 11843
= 1 12129
+ 11843 0
s 12191
+ 12128 0
s 12193
= 12194 193
add0 11843
law 12196
refl 12192
law 12198
subst 12195 12191 11843 12197 12199
addS 11843 0
law 12201
subst 12130 12192 12189 12200 12202
refl 12126
law 12204
subst 12190 12126 12189 12203 12205
= 11837 193
= 11836 1
* 1 1307
+ 12209 5
+ 1 12210
* 17 12211
* 5 10548
+ 12213 17
+ 5 12214
* 112 12215
= 12216 1
* 17 12210
+ 70 12218
* 112 12214
+ 148 12220
= 12221 1
+ 5490 12218
+ 360 12220
= 12224 11869
= 12220 1
* 17 12209
+ 12227 69
* 112 12213
+ 12229 934
= 12230 1
+ 11841 69
+ 11858 934
= 12233 11867
refl 12232
law 12235
subst 12234 69 1307 12114 12236
+ 1 934
= 12230 12238
= 12229 1
* 17 1307
* 1 12241
* 5 11226
= 12243 59
= 11226 1
* 1307 17
spec 11979 17 11980
* 69 17
= 11232 800
refl 12248
law 12250
subst 12249 69 1307 12114 12251
= 1 11232
* 934 1
* 112 70
= 12254 12255
spec 10793 5 10794
spec 12256 17 12257
subst 12253 12248 12241 12258 12251
subst 12245 12248 12246 12252 12259
subst 12245 12246 11840 12247 12260
refl 12242
law 12262
subst 12244 12241 11840 12261 12263
* 5490 1307
spec 11957 1307 11958
* 70 1307
* 148 10548
= 12268 10549
refl 12267
law 12270
subst 12269 70 5490 11965 12271
= 1 12268
spec 11940 1307 11970
subst 12273 12267 12227 12274 12271
subst 12240 12267 12265 12272 12275
subst 12240 12265 12242 12266 12276
subst 12240 12242 11841 12264 12277
refl 12228
law 12279
subst 12239 12227 11841 12278 12280
subst 12231 12232 11856 12237 12281
+ 12213 1
* 112 12283
+ 12229 884
= 12284 12285
spec 10763 12209 10764
spec 12286 5 12287
subst 12226 12228 11856 12282 12288
refl 12223
law 12290
subst 12225 12218 11856 12289 12291
+ 1 12220
= 12221 12293
refl 12219
law 12295
subst 12294 70 5490 11965 12296
subst 12222 12223 11862 12292 12297
spec 10763 1 10764
spec 9949 12210 12299
subst 12217 12219 11862 12298 12300
subst 12217 11862 11843 11879 12301
= 11836 884
= 11835 1
+ 12210 1
+ 12214 5
= 12306 1
+ 12209 13
+ 12213 8
+ 5 12283
= 12309 12310
* 17 10571
+ 12312 8
+ 12312 1
+ 5 12314
= 12313 12315
all 12316
spec 34 12209 1831
spec 12317 1 12318
spec 12311 5 12319
+ 12209 8
+ 12213 18
= 12322 12283
refl 12321
law 12324
subst 12323 8 13 10136 12325
+ 12214 1
+ 12213 25
= 12327 12328
+ 12312 5
+ 12330 1
= 12331 12313
all 12332
spec 23 12209 1831
spec 12333 5 12334
spec 12329 1 12335
subst 12307 12321 12308 12326 12336
subst 12307 12308 12211 12320 12337
= 11835 13
= 11834 1
* 5 11850
* 17 11853
= 12342 1
+ 5 12209
spec 9278 12209 9279
* 5 5490
+ 9933 12346
* 17 360
+ 9936 12348
= 12349 1
+ 5 12346
+ 17 12348
= 12352 25
= 12348 1
* 64 17
spec 10863 17 10864
* 59 17
* 69 112
= 12358 800
refl 12357
law 12360
subst 12359 59 64 11933 12361
= 1 12358
spec 84 17 11943
subst 12363 12357 12346 12364 12361
subst 12354 12357 12355 12362 12365
subst 12354 12355 12209 12356 12366
refl 12351
law 12368
subst 12353 12346 12209 12367 12369
+ 1 12348
= 12349 12371
refl 12347
law 12373
subst 12372 9933 5 4502 12374
subst 12350 12351 12344 12370 12375
spec 9965 5490 9966
subst 12343 12347 12344 12376 12377
subst 12343 12344 12210 12345 12378
= 11834 70
refl 980
law 12381
subst 12380 979 11850 12084 12382
subst 12340 12341 12210 12379 12383
refl 981
law 12385
subst 12339 980 12210 12384 12386
subst 12304 12305 12211 12338 12387
refl 982
law 12389
subst 12303 981 12211 12388 12390
subst 12208 12212 11843 12302 12391
refl 983
law 12393
subst 12207 982 11843 12392 12394
subst 11838 12189 12126 12206 12395
subst 11838 12126 11844 12188 12396
subst 11838 11844 985 12125 12397
gen 12398
gen 12399
gen 12400
mp 989 11832 12401
intro 12402
* 7314 5
* 7966 1
s 12405
= 12404 12406
imp 12407 89
all 12408
imp 12409 89
imp 12410 89
all 12411
imp 12412 89
= 58 266
imp 12414 89
all 12415
spec 8717 193 1831
spec 488 1 1831
mp 488 12417 12418
= 113 127
imp 12420 89
all 12421
imp 12422 89
imp 1117 186
imp 2670 12424
spec 2749 17 2750
spec 12425 112 12426
+ 193 5
= 12428 17
spec 998 5 1831
+ 6 17
= 12431 1
+ 51 13
+ 168 5
= 1 12434
= 12434 1
+ 4789 5
= 12437 1
+ 51 18
= 12439 223
refl 11362
law 12441
subst 12440 8 13 10136 12442
+ 4789 1
+ 51 25
= 12444 12445
spec 11888 5 11889
spec 12446 1 12447
subst 12438 11362 12433 12443 12448
= 12434 13
= 168 1
+ 5 51
spec 9278 51 9279
= 1 1949
= 1949 1
+ 5 0
s 12456
= 4822 193
add0 5
law 12459
refl 12457
law 12461
subst 12458 12456 5 12460 12462
addS 5 0
law 12464
subst 12455 12457 6 12463 12465
refl 12452
law 12467
subst 12454 12452 6 12466 12468
subst 12451 12452 10096 12453 12469
refl 7
law 12471
subst 12450 6 10096 12470 12472
subst 12436 11886 12433 12449 12473
subst 12435 7 12433 12474 12472
+ 223 5
spec 11888 1 11889
spec 11887 5 12477
= 12431 42
+ 1 51
spec 15 1 1831
spec 14 51 12481
= 1 12452
= 12452 1
+ 1 0
s 12485
= 12457 193
add0 1
law 12488
refl 12486
law 12490
subst 12487 12485 1 12489 12491
addS 1 0
law 12493
subst 12484 12486 193 12492 12494
refl 12480
law 12496
subst 12483 12480 193 12495 12497
subst 2697 12480 223 12482 12498
refl 12428
law 12500
subst 12479 193 223 12499 12501
subst 12432 12476 12433 12478 12502
subst 12432 12433 7 12475 12503
subst 12432 7 17 1831 12504
mp 12429 12430 12505
intro 12506
mp 1000 12427 12507
mp 12423 12508 1831
mp 1465 12419 12509
* 8870 5
s 11755
= 12511 12512
imp 12513 89
all 12514
imp 12515 89
imp 12516 89
all 12517
imp 12518 89
* 7314 1
* 7313 7313
* 7313 12521
s 12522
= 12520 12523
imp 12524 89
all 12525
= 223 7313
imp 12527 89
all 12528
imp 12529 89
spec 932 957 1831
= 223 426
imp 12532 89
all 12533
imp 12534 89
imp 227 12535
imp 9455 12536
spec 818 168 1831
spec 12537 266 12538
mp 6466 12539 9486
mp 8764 12540 1831
mp 12530 12531 12541
* 533 405
s 12543
* 12544 5
s 11740
= 12545 12546
imp 12547 89
all 12548
imp 12549 89
imp 12550 89
all 12551
imp 12552 89
* 425 17
* 425 8869
* 12554 12555
+ 12556 5
* 8870 12557
= 12558 12512
imp 12559 89
all 12560
imp 12561 89
* 334 7313
* 4086 12563
+ 12564 1
spec 12551 12565 1831
* 7314 12565
* 7966 12564
s 12568
= 12567 12569
spec 12560 12564 1831
= 12558 1
* 7314 12564
+ 12573 12520
* 8870 12556
+ 12575 12511
= 12576 1
+ 12573 12523
* 8869 8869
* 8869 12579
s 12580
+ 12575 12581
= 12582 1
* 1070 12564
s 12584
+ 12573 12585
* 7879 12556
s 12587
+ 12575 12588
= 12589 1
+ 7314 1070
* 12591 12564
s 12592
+ 8870 7879
* 12594 12556
s 12595
* 1 12556
s 12597
= 12596 12598
= 1 7995
= 7995 1
+ 334 168
* 12602 400
s 12603
+ 425 334
* 12605 314
s 12606
= 12607 1
+ 7313 1070
s 12609
= 1 12594
+ 8870 1
+ 8869 1
s 12613
= 12612 12614
spec 11 7313 1831
spec 12615 1070 12616
refl 12591
law 12618
subst 12611 12591 12610 12617 12619
= 12607 193
* 12605 1
+ 602 618
= 12622 12623
+ 533 5
* 12625 1
* 533 1
+ 12627 59
= 12626 12628
all 12629
spec 80 334 1831
spec 12630 168 12631
spec 12624 400 12632
refl 12604
law 12634
subst 12621 12603 12609 12633 12635
subst 12608 12610 12591 12620 12636
s 4610
= 7995 12638
+ 334 17
s 12640
= 1 12605
addS 334 17
law 12643
refl 12602
law 12645
subst 12642 12602 12641 12644 12646
= 533 193
+ 425 112
= 1 12649
refl 12640
law 12651
subst 12650 12640 127 1831 12652
refl 425
law 12654
subst 12648 127 12640 12653 12655
subst 10107 12641 12602 12647 12656
refl 7966
law 12658
subst 12639 425 12602 12657 12659
subst 12601 12604 12591 12637 12660
subst 12600 7966 12591 12661 12659
refl 12593
law 12663
subst 12599 12591 7966 12662 12664
+ 12573 12584
s 12666
+ 12575 12587
s 12668
= 12669 193
= 1 12595
* 12594 1
* 8870 1
* 7879 1
+ 12673 12674
= 12672 12675
+ 12544 5
* 12677 1
* 12544 1
+ 12679 59
= 12678 12680
all 12681
spec 80 7314 1831
spec 12682 1070 12683
spec 12676 12564 12684
refl 12592
law 12686
subst 12671 12592 12666 12685 12687
refl 12667
law 12689
subst 12670 12666 12592 12688 12690
addS 12573 12584
law 12692
subst 12590 12667 12593 12691 12693
subst 12590 12593 12569 12665 12694
+ 12575 193
= 12582 12696
= 1 12587
= 12587 1
* 168 4086
* 400 12563
* 12700 12701
* 314 12555
* 1 12703
= 12704 12580
* 334 12554
= 1 12706
= 12706 1
* 168 5
* 334 12709
* 334 17
* 425 12711
= 12712 602
refl 12710
law 12714
subst 12713 12709 400 1831 12715
+ 12213 360
+ 1307 12717
+ 5 12718
= 1 12712
= 12712 1
+ 5 1307
* 1982 12722
* 4843 10553
= 12724 1
+ 12722 12717
+ 10553 1
+ 17 11905
= 12727 12728
spec 9839 1307 9840
spec 12729 12717 12730
* 51 12722
* 112 12722
+ 12732 12733
* 51 10553
* 127 10553
+ 12735 12736
= 12737 1
+ 12722 12733
+ 10553 12736
= 12740 12727
= 12736 1
+ 360 12213
+ 1 7039
= 11873 12744
spec 15 360 1831
spec 12745 12213 12746
* 112 1307
+ 148 12748
* 127 10548
+ 146 12750
= 12751 1
+ 360 12748
+ 7039 12750
= 12754 11873
= 12750 1
* 5 934
* 17 4409
= 12758 70
refl 12757
law 12760
subst 12759 934 10548 10933 12761
* 360 17
* 7039 1
* 17 3930
= 12764 12765
spec 11941 112 11942
spec 12766 17 12767
* 148 17
* 146 112
= 12770 800
refl 12769
law 12772
subst 12771 148 360 11261 12773
= 1 12770
* 146 1
* 127 70
= 12776 12777
spec 4738 5 4739
spec 12778 17 12779
subst 12775 12769 12748 12780 12773
subst 12756 12769 12763 12774 12781
subst 12756 12763 12757 12768 12782
subst 12756 12757 12213 12762 12783
refl 12753
law 12785
subst 12755 12748 12213 12784 12786
+ 1 12750
= 12751 12788
refl 12749
law 12790
subst 12789 148 360 11261 12791
subst 12752 12753 12743 12787 12792
* 127 25
+ 146 3930
= 12794 12795
* 266 8
+ 4734 3935
= 12797 12798
all 12799
spec 74 112 1831
spec 12800 5 12801
spec 12796 1307 12802
subst 12742 12749 12743 12793 12803
subst 12742 12743 12717 12747 12804
refl 12739
law 12806
subst 12741 12733 12717 12805 12807
+ 1 12736
= 12737 12809
= 12735 1
* 51 1307
+ 232 12812
+ 7213 11306
= 12814 1
+ 5 12812
+ 17 11306
= 12817 25
spec 56 1307 1831
refl 12816
law 12820
subst 12818 12812 1307 12819 12821
+ 1 11306
= 12814 12823
refl 12813
law 12825
subst 12824 232 5 11320 12826
subst 12815 12816 12722 12822 12827
spec 11327 1307 11333
subst 12811 12813 12722 12828 12829
refl 12734
law 12831
subst 12810 12732 12722 12830 12832
subst 12738 12739 12726 12808 12833
spec 11426 12722 11427
subst 12725 12734 12726 12834 12835
subst 12725 12726 12719 12731 12836
* 1982 12709
* 4843 12711
= 12839 11424
= 12711 1
* 4789 5
* 1982 17
= 12843 1
+ 232 69
+ 7213 934
= 12846 1
+ 5 69
+ 17 934
= 12849 25
refl 12848
law 12851
subst 12850 69 1307 12114 12852
= 12846 12238
refl 12845
law 12855
subst 12854 232 5 11320 12856
subst 12847 12848 12722 12853 12857
= 11406 11409
spec 10100 17 10101
spec 12859 5 12860
subst 12844 12845 12722 12858 12861
= 12711 5490
refl 12709
law 12864
subst 12863 168 4789 4833 12865
subst 12841 12842 12722 12862 12866
refl 12838
law 12868
subst 12840 12709 12722 12867 12869
* 1 12711
= 12712 12871
subst 12872 334 1982 2006 12715
subst 12721 12838 12723 12870 12873
subst 12721 12723 12719 12837 12874
subst 12720 12710 12719 12875 12715
+ 5 360
* 4789 12877
+ 17 7039
* 1982 12879
= 12880 1
+ 1307 12213
+ 12877 12882
+ 10548 12312
+ 12879 12884
= 12885 1
+ 360 12882
+ 5 12887
+ 7039 12884
+ 17 12889
= 12890 25
= 12889 1
+ 1307 12743
+ 7039 12312
+ 10548 12894
= 12895 11905
refl 12893
law 12897
subst 12896 12743 12717 12747 12898
+ 7039 11905
+ 10548 11873
= 12900 12901
+ 1219 8
+ 1219 1
+ 5 12904
= 12903 12905
all 12906
spec 34 360 1831
spec 12907 1307 12908
spec 12902 12213 12909
subst 12892 12893 12718 12899 12910
refl 12888
law 12912
subst 12891 12887 12718 12911 12913
+ 12879 1
+ 17 11873
= 12915 12916
spec 9839 360 9840
spec 12917 12882 12918
subst 12886 12888 12719 12914 12919
* 51 12877
* 17 12877
+ 12921 12922
* 51 12879
* 112 12879
+ 12924 12925
= 12926 1
+ 12877 12922
+ 12879 12925
= 12929 12915
= 12925 1
+ 69 12348
* 112 7039
+ 934 12933
= 12934 1
+ 1307 12348
+ 10548 12933
= 12937 11905
= 12933 1
* 1307 112
spec 11979 112 11980
* 934 127
= 12942 4723
refl 12358
law 12944
subst 12943 69 1307 12114 12945
= 1 12942
spec 12256 112 12257
subst 12947 12358 12348 12948 12945
subst 12939 12358 12940 12946 12949
subst 12939 12940 12213 12941 12950
refl 12936
law 12952
subst 12938 12348 12213 12951 12953
+ 1 12933
= 12934 12955
refl 12932
law 12957
subst 12956 69 1307 12114 12958
subst 12935 12936 12882 12954 12959
* 112 25
+ 934 884
= 12961 12962
spec 10763 5 10764
spec 12963 360 12964
subst 12931 12932 12882 12960 12965
refl 12928
law 12967
subst 12930 12922 12882 12966 12968
+ 1 12925
= 12926 12970
= 12924 1
+ 232 12016
* 51 7039
+ 7213 12974
= 12975 1
+ 5 12016
+ 17 12974
= 12978 25
spec 56 360 1831
refl 12977
law 12981
subst 12979 12016 360 12980 12982
+ 1 12974
= 12975 12984
refl 12973
law 12986
subst 12985 232 5 11320 12987
subst 12976 12977 12877 12983 12988
spec 11327 360 11333
subst 12972 12973 12877 12989 12990
refl 12923
law 12992
subst 12971 12921 12877 12991 12993
subst 12927 12928 12883 12969 12994
spec 12859 12877 12860
subst 12881 12923 12883 12995 12996
subst 12881 12883 12719 12920 12997
* 4789 4086
* 1982 12554
= 13000 11406
= 12554 1
* 1982 5
* 4843 17
= 13004 1
+ 232 148
+ 7213 146
= 13007 1
+ 5 148
+ 17 146
= 13010 25
refl 13009
law 13012
subst 13011 148 360 11261 13013
+ 1 146
= 13007 13015
refl 13006
law 13017
subst 13016 232 5 11320 13018
subst 13008 13009 12877 13014 13019
spec 11426 5 11427
subst 13005 13006 12877 13020 13021
= 12554 5490
refl 4086
law 13024
subst 13023 334 1982 2006 13025
subst 13002 13003 12877 13022 13026
refl 12999
law 13028
subst 13001 4086 12877 13027 13029
* 1 12554
= 12706 13031
refl 12700
law 13033
subst 13032 168 4789 4833 13034
subst 12708 12999 12878 13030 13035
subst 12708 12878 12719 12998 13036
subst 12708 12719 12710 12876 13037
subst 12708 12710 7313 12716 13038
subst 12707 12700 7313 13039 13034
* 8869 1
= 13041 12580
= 1 12703
= 12703 1
* 400 334
* 13045 7313
* 314 425
* 13047 8869
* 1 8869
= 13048 13049
* 314 1
= 13051 4610
spec 66 400 1831
spec 13052 334 13053
refl 13046
law 13055
subst 13050 13045 7313 13054 13056
= 1 13048
* 13047 1
* 314 602
= 13059 13060
* 405 5
* 13062 1
* 405 59
= 13063 13064
all 13065
spec 86 400 1831
spec 13066 334 13067
spec 13061 7313 13068
subst 13058 13046 12701 13069 13056
subst 13044 13046 12521 13057 13070
refl 12701
law 13072
subst 13043 12701 12521 13071 13073
refl 12522
law 13075
subst 13042 12521 12701 13074 13076
subst 12705 7313 12700 13040 13077
* 12554 1
* 7879 13079
* 12706 13051
= 13080 13081
* 7925 59
* 405 1
* 426 13084
= 13083 13085
all 13086
* 533 17
* 13088 59
* 534 70
= 13089 13090
all 13091
all 13092
spec 940 168 1831
spec 13093 400 13094
spec 13087 4086 13095
spec 13082 12563 13096
subst 12699 12702 12522 13078 13097
refl 12584
law 13099
subst 12698 12584 12522 13098 13100
refl 12578
law 13102
subst 12697 12522 12584 13101 13103
subst 12583 12586 12569 12695 13104
+ 12575 1
= 12576 13106
refl 12574
law 13108
subst 13107 12520 12523 1831 13109
subst 12577 12578 12569 13105 13110
+ 12556 1
* 8870 13112
+ 12575 12673
= 13113 13114
* 12544 8
+ 12545 12679
= 13116 13117
all 13118
spec 74 7314 1831
spec 13119 12564 13120
spec 13115 1 13121
subst 12572 12574 12569 13111 13122
mp 12570 12571 13123
intro 13124
mp 12562 12566 13125
intro 13126
mp 12553 1831 13127
intro 13128
gen 13129
mp 12526 12542 13130
intro 13131
dne 13132
mp 12519 1831 13133
intro 13134
gen 13135
mp 12416 12510 13136
intro 13137
dne 13138
mp 12413 1831 13139
intro 13140
gen 13141
mp 218 1831 13142
intro 13143
dne 13144
intro 13145
intro 13146
intro 13147
intro 13148
gen 13149
gen 13150
gen 13151
gen 13152
mp 978 12403 13153
intro 13154
* 4409 69
= 13156 1
* 112 83
* 112 69
* 127 13159
= 13160 1
* 112 10862
* 146 148
= 1 13163
spec 12778 70 12779
refl 936
law 13166
subst 13164 936 13162 13165 13167
= 13160 3930
= 13159 1
* 17 148
= 1 13171
= 13171 1
= 13171 70
refl 10862
law 13175
subst 13174 70 5490 11965 13176
subst 13173 12346 12209 12367 13177
subst 13172 10862 12209 13178 13176
* 17 64
= 12748 1
* 1 69
= 12757 59
refl 13182
law 13184
subst 13183 69 1307 12114 13185
* 5490 5
spec 11957 5 11958
* 70 5
= 12769 5490
refl 13189
law 13191
subst 13190 70 5490 11965 13192
= 1 12769
spec 11940 5 11970
subst 13194 13189 13180 13195 13192
subst 13181 13189 13187 13193 13196
subst 13181 13187 13182 13188 13197
subst 13181 13182 12209 13186 13198
= 13159 884
refl 83
law 13201
subst 13200 59 64 11933 13202
subst 13170 13180 12209 13199 13203
subst 13170 12209 10862 13179 13204
refl 13158
law 13206
subst 13169 83 10862 13205 13207
subst 13161 13162 936 13168 13208
spec 11241 59 11242
subst 13157 13158 936 13209 13210
gen 13211
gen 13212
gen 13213
gen 13214
mp 941 13155 13215
intro 13216
mp 227 5664 1831
* 168 1
* 17 11839
s 13220
= 13219 13221
imp 13222 89
all 13223
imp 13224 89
s 59
* 6 13226
= 13227 927
spec 13223 13226 1831
s 64
* 193 13230
* 1 1
* 1 13232
s 13233
= 13231 13234
* 6 5
s 13236
* 6328 13237
= 13238 1
+ 13232 13233
+ 13232 13240
+ 13232 13241
+ 1 13242
+ 1 13243
+ 1 13244
+ 51 13245
+ 51 13246
* 193 193
* 193 13248
s 13249
* 6 6
* 6 13251
s 13252
= 1 13253
= 13253 1
+ 13246 51
+ 925 926
+ 925 13257
+ 925 13258
+ 5 13259
+ 5 13260
+ 5 13261
+ 51 13262
+ 13263 51
= 13264 1
+ 13245 51
+ 51 13266
+ 13262 51
+ 51 13268
= 13269 223
= 13268 1
+ 51 13244
+ 1 13272
spec 11363 13244 11365
+ 13244 51
+ 1 13275
+ 13261 51
+ 5 13277
= 13278 8
= 13277 1
+ 51 13243
+ 1 13281
spec 11363 13243 11365
+ 13243 51
+ 1 13284
+ 13260 51
+ 5 13286
= 13287 8
= 13286 1
+ 51 13242
+ 1 13290
spec 11363 13242 11365
+ 13242 51
+ 1 13293
+ 13259 51
+ 5 13295
= 13296 8
= 13295 1
+ 51 13241
+ 13232 13299
+ 925 223
+ 925 1
+ 51 13302
= 13301 13303
+ 11839 8
+ 11839 1
+ 5 13306
= 13305 13307
all 13308
spec 34 13232 1831
spec 13309 51 13310
spec 13304 13241 13311
+ 13241 51
+ 13232 13313
+ 13258 51
+ 925 13315
= 13316 13302
= 13315 1
+ 51 13240
+ 13232 13319
spec 13304 13240 13311
+ 13240 51
+ 13232 13322
+ 13257 51
+ 925 13324
= 13325 13302
= 13324 1
+ 51 13233
+ 13232 13328
spec 13304 13233 13311
+ 13233 51
+ 13232 13331
+ 926 51
+ 925 13333
= 13334 13302
+ 926 1
+ 1 926
= 13336 13337
spec 15 13233 1831
spec 13338 51 13339
refl 13332
law 13341
subst 13335 13331 13328 13340 13342
+ 13257 1
+ 925 13336
= 13344 13345
+ 11839 5
+ 13347 1
= 13348 13305
all 13349
spec 23 13232 1831
spec 13350 13233 13351
spec 13346 51 13352
subst 13327 13332 13329 13343 13353
subst 13327 13329 13319 13330 13354
refl 13323
law 13356
subst 13326 13322 13319 13355 13357
+ 13258 1
+ 925 13344
= 13359 13360
spec 13350 13240 13351
spec 13361 51 13362
subst 13318 13323 13320 13358 13363
subst 13318 13320 13299 13321 13364
refl 13314
law 13366
subst 13317 13313 13299 13365 13367
+ 13259 1
+ 925 13359
= 13369 13370
spec 13350 13241 13351
spec 13371 51 13372
subst 13298 13314 13300 13368 13373
subst 13298 13300 13290 13312 13374
refl 13294
law 13376
subst 13297 13293 13290 13375 13377
+ 13260 1
+ 5 13369
= 13379 13380
spec 22 13242 9882
spec 13381 51 13382
subst 13289 13294 13291 13378 13383
subst 13289 13291 13281 13292 13384
refl 13285
law 13386
subst 13288 13284 13281 13385 13387
+ 13261 1
+ 5 13379
= 13389 13390
spec 22 13243 9882
spec 13391 51 13392
subst 13280 13285 13282 13388 13393
subst 13280 13282 13272 13283 13394
refl 13276
law 13396
subst 13279 13275 13272 13395 13397
+ 13262 1
+ 5 13389
= 13399 13400
spec 22 13244 9882
spec 13401 51 13402
subst 13271 13276 13273 13398 13403
subst 13271 13273 13246 13274 13404
refl 13267
law 13406
subst 13270 13266 13246 13405 13407
+ 13263 1
+ 51 13399
= 13409 13410
spec 11888 13245 11889
spec 13411 51 13412
subst 13265 13267 13247 13408 13413
s 13246
= 1 13264
+ 13246 0
s 13417
+ 13263 0
s 13419
= 13420 193
add0 13246
law 13422
refl 13418
law 13424
subst 13421 13417 13246 13423 13425
addS 13246 0
law 13427
subst 13265 13418 13415 13426 13428
refl 13256
law 13430
subst 13416 13256 13415 13429 13431
= 13253 193
= 13252 1
+ 1 13232
+ 1 13435
+ 51 13436
* 223 13437
+ 5 925
+ 5 13439
+ 51 13440
* 10096 13441
= 13442 1
+ 1 13241
+ 13437 13444
+ 5 13258
+ 13441 13446
= 13447 1
+ 13436 13444
+ 51 13449
+ 13440 13446
+ 51 13451
= 13452 223
= 13451 1
+ 13435 13444
+ 1 13455
+ 13439 13446
+ 5 13457
= 13458 8
= 13457 1
+ 13232 13444
+ 1 13461
+ 925 13446
+ 5 13463
= 13464 8
+ 925 8
+ 5 13302
= 13466 13467
spec 13309 1 13310
spec 13468 13241 13469
refl 13462
law 13471
subst 13465 13461 13243 13470 13472
+ 13439 1
= 13474 13467
spec 22 13232 9882
spec 13475 13444 13476
subst 13460 13462 13244 13473 13477
refl 13456
law 13479
subst 13459 13455 13244 13478 13480
+ 13440 1
+ 5 13474
= 13482 13483
spec 22 13435 9882
spec 13484 13444 13485
subst 13454 13456 13245 13481 13486
refl 13450
law 13488
subst 13453 13449 13245 13487 13489
+ 13441 1
+ 51 13482
= 13491 13492
spec 11888 13436 11889
spec 13493 13444 13494
subst 13448 13450 13246 13490 13495
* 51 13437
* 1 13437
+ 13497 13498
* 51 13441
* 5 13441
+ 13500 13501
= 13502 1
+ 13437 13498
+ 13441 13501
= 13505 13491
= 13501 1
* 1 13436
+ 52 13508
* 5 13440
+ 9933 13510
= 13511 1
+ 1 13508
+ 5 13510
= 13514 8
= 13510 1
* 1 13435
+ 13232 13517
* 5 13439
+ 925 13519
= 13520 13302
* 5 8
+ 925 59
= 13522 13523
spec 73 1 9986
spec 13524 13232 13525
refl 13518
law 13527
subst 13521 13517 13240 13526 13528
spec 13524 13435 13525
subst 13516 13518 13241 13529 13530
refl 13513
law 13532
subst 13515 13508 13241 13531 13533
+ 1 13510
= 13511 13535
refl 13509
law 13537
subst 13536 52 1 9994 13538
subst 13512 13513 13444 13534 13539
spec 10001 13436 10002
subst 13507 13509 13444 13540 13541
refl 13504
law 13543
subst 13506 13498 13444 13542 13544
+ 1 13501
= 13502 13546
= 13500 1
* 51 13436
+ 12013 13549
* 51 13440
+ 12013 13551
= 13552 1
+ 51 13549
+ 51 13551
= 13555 223
= 13551 1
* 51 13435
+ 55 13558
* 51 13439
+ 232 13560
= 13561 1
+ 1 13558
+ 5 13560
= 13564 8
= 13560 1
* 51 13232
+ 55 13567
* 51 925
+ 232 13569
= 13570 1
+ 1 13567
+ 5 13569
= 13573 8
spec 56 13232 1831
refl 13572
law 13576
subst 13574 13567 13232 13575 13577
+ 1 13569
= 13570 13579
refl 13568
law 13581
subst 13580 55 1 10478 13582
subst 13571 13572 13435 13578 13583
spec 11331 1 11332
spec 11330 13232 13585
subst 13566 13568 13435 13584 13586
refl 13563
law 13588
subst 13565 13558 13435 13587 13589
+ 1 13560
= 13561 13591
refl 13559
law 13593
subst 13592 55 1 10478 13594
subst 13562 13563 13436 13590 13595
spec 11330 13435 13585
subst 13557 13559 13436 13596 13597
refl 13554
law 13599
subst 13556 13549 13436 13598 13600
+ 1 13551
= 13552 13602
refl 13550
law 13604
subst 13603 12013 51 12028 13605
subst 13553 13554 13437 13601 13606
spec 12035 13436 12036
subst 13548 13550 13437 13607 13608
refl 13499
law 13610
subst 13547 13497 13437 13609 13611
subst 13503 13504 13445 13545 13612
spec 10100 1 10101
spec 10099 13437 13614
subst 13443 13499 13445 13613 13615
subst 13443 13445 13246 13496 13616
* 223 13248
* 10096 13251
= 13619 10097
= 13251 1
* 223 223
* 10096 10096
= 13623 1
+ 223 13435
spec 11887 13435 12477
* 1 223
+ 12033 13627
* 51 10096
* 5 10096
+ 13629 13630
= 13631 1
+ 223 13627
+ 10096 13630
= 13634 11886
= 13630 1
+ 52 13232
+ 9933 925
+ 1 925
= 13638 13639
refl 13637
law 13641
subst 13640 52 1 9994 13642
spec 10001 1 10002
subst 13636 13637 13435 13643 13644
refl 13633
law 13646
subst 13635 13627 13435 13645 13647
+ 1 13630
= 13631 13649
= 13629 1
+ 12013 232
= 13652 1
+ 51 55
+ 51 232
= 13655 223
refl 13654
law 13657
subst 13656 55 1 10478 13658
+ 1 232
= 13652 13660
refl 12034
law 13662
subst 13661 12013 51 12028 13663
subst 13653 13654 223 13659 13664
spec 12035 1 12036
subst 13651 12034 223 13665 13666
refl 13628
law 13668
subst 13650 12033 223 13667 13669
subst 13632 13633 13625 13648 13670
spec 10099 223 13614
subst 13624 13628 13625 13671 13672
subst 13624 13625 13437 13626 13673
* 223 193
* 10096 6
= 13676 10097
refl 13675
law 13678
subst 13677 193 223 12499 13679
* 1 6
= 13251 13681
refl 13248
law 13683
subst 13682 193 223 12499 13684
subst 13621 13675 13622 13680 13685
subst 13621 13622 13437 13674 13686
refl 13618
law 13688
subst 13620 13248 13437 13687 13689
* 1 13251
= 13252 13691
refl 13249
law 13693
subst 13692 193 223 12499 13694
subst 13434 13618 13438 13690 13695
subst 13434 13438 13246 13617 13696
refl 13250
law 13698
subst 13433 13249 13246 13697 13699
subst 13255 13415 13256 13432 13700
subst 13255 13256 13247 13414 13701
subst 13254 13250 13247 13702 13699
+ 51 223
+ 51 13435
* 13704 13705
+ 51 10096
+ 51 13439
* 13707 13708
= 13709 1
+ 1 13444
+ 51 13711
+ 13705 13712
+ 5 13446
+ 51 13714
+ 13708 13715
= 13716 1
+ 13435 13712
+ 51 13718
+ 13439 13715
+ 51 13720
= 13721 223
= 13720 1
+ 13232 13712
+ 1 13724
+ 925 13715
+ 5 13726
= 13727 8
= 13726 1
+ 13232 13711
+ 51 13730
+ 925 13714
+ 51 13732
= 13733 223
= 13732 1
spec 13468 13444 13469
subst 13735 13462 13244 13473 13736
refl 13731
law 13738
subst 13734 13730 13244 13737 13739
spec 13304 13711 13311
subst 13729 13731 13272 13740 13741
refl 13725
law 13743
subst 13728 13724 13272 13742 13744
spec 13475 13712 13476
subst 13723 13725 13273 13745 13746
subst 13723 13273 13246 13274 13747
refl 13719
law 13749
subst 13722 13718 13246 13748 13750
+ 13708 1
+ 51 13474
= 13752 13753
spec 11888 13435 11889
spec 13754 13712 13755
subst 13717 13719 13247 13751 13756
* 51 13705
* 223 13705
+ 13758 13759
* 51 13708
* 10096 13708
+ 13761 13762
= 13763 1
+ 13705 13759
+ 13708 13762
= 13766 13752
= 13762 1
+ 1 13240
+ 13705 13769
+ 5 13257
+ 13708 13771
= 13772 1
+ 13435 13769
+ 51 13774
+ 13439 13771
+ 51 13776
= 13777 223
= 13776 1
+ 13232 13769
+ 1 13780
+ 925 13771
+ 5 13782
= 13783 8
spec 13468 13240 13469
refl 13781
law 13786
subst 13784 13780 13444 13785 13787
spec 13475 13769 13476
subst 13779 13781 13711 13788 13789
refl 13775
law 13791
subst 13778 13774 13711 13790 13792
spec 13754 13769 13755
subst 13773 13775 13712 13793 13794
* 1 13705
+ 13758 13796
* 5 13708
+ 13761 13798
= 13799 1
+ 13705 13796
+ 13708 13798
= 13802 13752
= 13798 1
+ 52 13517
+ 9933 13519
= 13806 1
+ 1 13517
+ 5 13519
= 13809 8
refl 13808
law 13811
subst 13810 13517 13240 13526 13812
+ 1 13519
= 13806 13814
refl 13805
law 13816
subst 13815 52 1 9994 13817
subst 13807 13808 13769 13813 13818
spec 10001 13435 10002
subst 13804 13805 13769 13819 13820
refl 13801
law 13822
subst 13803 13796 13769 13821 13823
+ 1 13798
= 13799 13825
= 13761 1
+ 12013 13558
+ 12013 13560
= 13829 1
+ 51 13558
+ 51 13560
= 13832 223
refl 13831
law 13834
subst 13833 13558 13435 13587 13835
= 13829 13591
refl 13828
law 13838
subst 13837 12013 51 12028 13839
subst 13830 13831 13705 13836 13840
spec 12035 13435 12036
subst 13827 13828 13705 13841 13842
refl 13797
law 13844
subst 13826 13758 13705 13843 13845
subst 13800 13801 13770 13824 13846
spec 10099 13705 13614
subst 13768 13797 13770 13847 13848
subst 13768 13770 13712 13795 13849
refl 13765
law 13851
subst 13767 13759 13712 13850 13852
+ 1 13762
= 13763 13854
refl 13760
law 13856
subst 13855 13758 13705 13843 13857
subst 13764 13765 13713 13853 13858
* 13707 1
+ 55 10097
= 13860 13861
spec 10100 223 10101
spec 13862 13705 13863
subst 13710 13760 13713 13859 13864
subst 13710 13713 13247 13757 13865
* 193 1
s 13867
* 13704 13868
* 13707 13237
= 13870 13860
= 13237 1
+ 13435 51
+ 13439 51
= 13874 1
+ 51 13232
+ 1 13876
spec 11363 13232 11365
+ 13232 51
+ 1 13879
+ 925 51
+ 5 13881
= 13882 8
= 13302 13639
spec 15 13232 1831
spec 13884 51 13885
refl 13880
law 13887
subst 13883 13879 13876 13886 13888
spec 13475 51 13476
subst 13875 13880 13877 13889 13890
subst 13875 13877 13705 13878 13891
s 13435
= 1 13874
+ 13435 0
s 13895
+ 13439 0
s 13897
= 13898 193
add0 13435
law 13900
refl 13896
law 13902
subst 13899 13895 13435 13901 13903
addS 13435 0
law 13905
subst 13875 13896 13893 13904 13906
refl 13873
law 13908
subst 13894 13873 13893 13907 13909
= 13237 193
= 13236 1
* 223 1
* 10096 5
= 13914 1
+ 55 13232
+ 232 925
= 13917 13639
refl 13916
law 13919
subst 13918 55 1 10478 13920
spec 10099 1 13614
subst 13915 13916 13435 13921 13922
= 13236 64
refl 13867
law 13925
subst 13924 193 223 12499 13926
subst 13912 13913 13435 13923 13927
refl 13868
law 13929
subst 13911 13867 13435 13928 13930
subst 13872 13893 13873 13910 13931
subst 13872 13873 13705 13892 13932
refl 13869
law 13934
subst 13871 13868 13705 13933 13935
* 1 13237
= 13238 13937
s 193
= 6328 1
+ 223 51
+ 10096 51
= 13942 1
+ 51 12480
+ 51 12452
= 13945 223
refl 13944
law 13947
subst 13946 12480 223 12482 13948
spec 11887 51 12477
subst 13943 13944 13704 13949 13950
s 223
= 1 13942
+ 223 0
s 13954
+ 10096 0
s 13956
= 13957 193
add0 223
law 13959
refl 13955
law 13961
subst 13958 13954 223 13960 13962
addS 223 0
law 13964
subst 13943 13955 13952 13963 13965
refl 13941
law 13967
subst 13953 13941 13952 13966 13968
= 6328 193
refl 13939
law 13971
subst 13970 193 223 12499 13972
subst 13940 13952 13941 13969 13973
subst 13940 13941 13704 13951 13974
* 13939 13868
refl 13976
law 13977
subst 13938 13939 13704 13975 13978
subst 13239 13869 13706 13936 13979
subst 13239 13706 13247 13866 13980
subst 13239 13247 13250 13703 13981
subst 13235 193 5 6213 13982
mp 13228 13229 13983
intro 13984
mp 13225 1831 13985
intro 13986
gen 13987
mp 196 13218 13988
intro 13989
dne 13990
intro 13991
gen 13992
mp 933 13217 13993
intro 13994
imp 1263 910
imp 227 13996
all 13997
imp 13998 914
imp 13999 89
imp 14000 89
imp 227 14001
imp 14002 89
imp 14003 89
all 14004
imp 14005 89
imp 922 14006
all 14007
imp 1306 910
imp 227 14009
all 14010
imp 14011 200
imp 14012 89
imp 14013 89
imp 227 14014
imp 14015 89
imp 14016 89
all 14017
imp 14018 89
ind 922
= 59 168
imp 14021 89
all 14022
imp 14023 89
imp 1306 14024
imp 227 14025
all 14026
imp 102 89
imp 14027 14028
imp 14029 89
imp 14030 89
imp 488 14031
imp 14032 89
spec 14017 193 1831
mp 488 1831 12418
spec 3238 1 3239
spec 3237 0 14036
mp 227 14037 1831
mp 1306 14038 1831
mp 1302 6304 14039
intro 14040
dne 14041
intro 14042
intro 14043
gen 14044
mp 14027 1831 14045
mp 102 14046 9245
intro 14047
mp 14030 14035 14048
intro 14049
mp 14033 14034 14050
intro 14051
mp 14019 14020 14052
imp 6471 910
imp 227 14054
all 14055
imp 14056 2740
imp 14057 89
imp 14058 89
imp 227 14059
imp 14060 89
imp 14061 89
all 14062
imp 14063 89
* 5 168
= 223 14065
imp 14066 89
all 14067
imp 14068 89
* 17 334
= 59 14070
imp 14071 89
all 14072
imp 14073 89
imp 1263 14074
imp 227 14075
all 14076
= 113 14065
imp 14078 89
all 14079
imp 14080 89
imp 14081 89
imp 14077 14082
imp 14083 89
imp 14084 89
imp 14069 14085
imp 14086 89
spec 14062 13681 1831
spec 818 1 1831
spec 817 6 14089
mp 227 14090 1831
mp 1259 14091 6505
mp 14069 1831 14092
imp 3250 89
= 70 112
imp 14095 89
all 14096
imp 14097 89
= 70 148
imp 14099 89
all 14100
imp 14101 89
imp 14098 14102
spec 895 1 1831
spec 894 5 14104
spec 14103 168 14105
imp 564 993
imp 227 14107
spec 14108 1 1831
mp 227 14109 1831
spec 897 17 11721
spec 209 168 11719
mp 1263 14112 1831
mp 14094 14113 1831
mp 630 14111 14114
mp 456 14110 14115
mp 910 14106 14116
mp 14074 1831 14117
intro 14118
= 64 14065
spec 14072 5 1831
= 5490 14070
subst 2702 1 168 1831 2715
* 1 334
= 618 14124
spec 66 168 1831
spec 14125 5 14126
subst 14122 168 1 14123 14127
mp 14120 14121 14128
intro 14129
mp 14074 1831 14130
intro 14131
mp 14094 14119 14132
intro 14133
dne 14134
intro 14135
intro 14136
gen 14137
mp 14077 1831 14138
= 8 14065
imp 14140 89
all 14141
imp 14142 89
spec 5588 1 5589
spec 9412 13681 14144
mp 121 14145 1831
spec 905 1 1831
spec 904 6 14147
mp 1259 14148 6505
mp 14143 14146 14149
mp 14081 14139 14150
intro 14151
mp 14084 14093 14152
intro 14153
mp 14087 14088 14154
intro 14155
intro 14156
mp 121 1831 1831
intro 14158
intro 14159
mp 915 1831 14160
intro 14161
dne 14162
mp 121 14157 14163
intro 14164
mp 913 1831 1831
intro 14166
intro 14167
mp 915 1831 14168
intro 14169
dne 14170
mp 913 14165 14171
intro 14172
mp 916 1831 1831
intro 14174
intro 14175
mp 918 1831 14176
intro 14177
dne 14178
mp 916 14173 14179
intro 14180
mp 918 1831 8561
intro 14182
dne 14183
mp 227 14181 14184
intro 14185
mp 919 14186 1831
mp 14064 1831 14187
intro 14188
gen 14189
mp 921 1831 14190
intro 14191
dne 14192
intro 14193
gen 14194
mp 14008 14053 14195
gen 14196
mp 924 13995 14197
intro 14198
+ 9936 1
= 14200 69
imp 14201 89
all 14202
imp 14203 89
= 25 9936
imp 14205 89
all 14206
imp 14207 89
= 113 10750
imp 14209 89
all 14210
imp 14211 89
+ 10750 1
= 14213 5
imp 14214 89
all 14215
imp 14216 89
imp 14217 121
imp 14212 14218
spec 9413 9933 9414
spec 14219 59 14220
= 5 9933
imp 1961 121
spec 110 5 1831
spec 14223 9933 14224
= 1 9936
refl 9933
law 14227
subst 14226 9933 5 4502 14228
mp 14222 14225 14229
mp 14208 14221 14230
= 14213 148
imp 14232 89
all 14233
imp 14234 89
imp 227 14235
imp 2477 14236
= 147 4019
imp 14238 89
all 14239
imp 14240 89
imp 108 14241
imp 2481 14242
all 14243
* 266 17
+ 14245 1
= 14246 148
imp 14247 89
all 14248
imp 14249 89
imp 108 14250
imp 3477 14251
all 14252
all 14253
spec 157 5 1831
spec 14254 5 14255
spec 14244 51 14256
spec 14237 1 14257
mp 8592 14258 8594
mp 227 14259 1831
mp 14204 14231 14260
intro 14261
gen 14262
gen 14263
mp 906 14199 14264
intro 14265
+ 1949 1
= 14267 12452
imp 14268 89
all 14269
imp 14270 89
= 4866 18
imp 14272 89
all 14273
imp 14274 89
imp 14275 1956
all 14276
spec 166 5 1831
spec 14277 1 14278
spec 164 51 14279
= 169 12452
imp 14281 89
all 14282
imp 14283 89
= 14267 168
imp 14285 89
all 14286
imp 14287 89
= 1782 334
imp 14289 89
all 14290
imp 14291 89
= 1782 5
imp 14293 89
all 14294
imp 14295 89
imp 1980 14296
imp 14292 14297
= 1834 17
imp 14299 89
all 14300
imp 14301 89
= 1834 5
imp 14303 89
all 14304
imp 14305 89
imp 108 14306
imp 14302 14307
all 14308
spec 125 12452 1831
spec 14309 6 14310
spec 14298 12480 14311
= 12452 6
imp 12455 14296
spec 110 12452 1831
spec 14314 6 14315
subst 3250 6 10096 12470 3252
subst 12455 10096 6 14317 12453
mp 14313 14316 14318
mp 14288 14312 14319
= 7 12452
imp 14321 89
all 14322
imp 14323 89
= 335 168
imp 14325 89
all 14326
imp 14327 89
imp 186 1980
imp 14328 14329
spec 3665 193 3666
spec 14330 12480 14331
mp 173 14332 1831
= 193 12480
spec 2698 12480 2699
subst 12483 12480 223 12482 12497
subst 2697 223 12480 14336 12499
mp 14334 14335 14337
mp 14324 14333 14338
mp 14284 14320 14339
mp 14271 14280 14340
intro 14341
gen 14342
gen 14343
mp 899 14266 14344
intro 14345
= 3930 934
imp 14347 89
all 14348
imp 14349 89
* 112 64
= 14351 69
spec 14348 64 1831
* 127 1307
= 14354 1
* 884 5
* 4019 17
= 14357 5490
refl 14356
law 14359
subst 14358 884 17 1831 14360
= 1 14357
spec 4733 5 4740
subst 14362 14356 14351 14363 14360
subst 14355 14356 69 14361 14364
mp 14352 14353 14365
intro 14366
mp 14350 1831 14367
intro 14368
gen 14369
mp 887 1831 14370
intro 14371
dne 14372
intro 14373
gen 14374
gen 14375
gen 14376
mp 896 14346 14377
intro 14378
= 7 360
imp 14380 89
all 14381
imp 14382 89
imp 398 507
imp 5202 5695
imp 14385 89
imp 14386 89
all 14387
imp 14388 89
imp 392 14389
imp 497 14390
imp 14391 89
imp 14384 14392
imp 14393 89
imp 14394 89
imp 1663 14395
imp 14396 89
imp 861 14397
imp 204 14398
imp 799 14399
imp 392 14400
imp 497 14401
imp 2767 5764
imp 14403 89
imp 14404 89
all 14405
imp 14406 89
imp 501 14407
imp 1667 14408
imp 14409 89
imp 508 14410
imp 14411 89
imp 14412 89
imp 2609 14413
imp 14414 89
imp 5691 14415
imp 456 14416
imp 1461 14417
imp 501 14418
imp 1667 14419
all 14420
= 565 315
imp 14422 89
all 14423
imp 14424 89
imp 14425 89
imp 564 14426
imp 14427 89
imp 14428 89
imp 5280 14429
imp 14430 89
imp 14431 89
all 14432
imp 14433 89
imp 501 14434
imp 1887 14435
imp 14436 89
imp 508 14437
imp 14438 89
imp 14439 89
imp 2022 14440
imp 14441 89
imp 5714 14442
imp 456 14443
imp 1375 14444
imp 501 14445
imp 1887 14446
all 14447
all 14448
spec 594 17 1831
spec 14449 1 14450
spec 14421 5 14451
spec 14402 1 14452
mp 388 14453 1831
imp 799 227
imp 1461 227
all 14456
spec 837 17 1831
spec 3235 17 3240
mp 3233 14459 3242
mp 388 14460 1831
mp 501 14458 14461
spec 14457 5 14462
spec 14455 1 14463
mp 833 14464 1831
mp 227 14454 14465
mp 833 14466 1831
mp 92 14467 11464
+ 233 1
= 14469 360
imp 14470 89
all 14471
imp 14472 89
= 7 233
imp 14474 89
all 14475
imp 14476 89
= 169 7214
imp 14478 89
all 14479
imp 14480 89
+ 7214 1
= 14482 5
imp 14483 89
all 14484
imp 14485 89
imp 14486 186
imp 14481 14487
s 55
spec 2749 14489 2750
spec 14488 5490 14490
= 193 14489
spec 2698 14489 2699
= 1 233
= 233 1
= 233 193
refl 14489
law 14497
subst 14496 55 1 10478 14498
subst 14495 193 12480 12498 14499
subst 14495 12480 223 12482 14500
subst 14494 14489 223 14501 14498
subst 2697 223 14489 14502 12499
mp 14492 14493 14503
mp 14477 14491 14504
= 5567 360
imp 14506 89
all 14507
imp 14508 89
= 14469 148
imp 14510 89
all 14511
imp 14512 89
= 14482 146
imp 14514 89
all 14515
imp 14516 89
imp 5583 14486
imp 14517 14518
+ 7176 1
= 14520 17
imp 14521 89
all 14522
imp 14523 89
= 14520 5
imp 14525 89
all 14526
imp 14527 89
imp 108 14528
imp 14524 14529
all 14530
spec 125 14489 1831
spec 14531 70 14532
spec 14519 5490 14533
= 14482 4019
imp 14535 89
all 14536
imp 14537 89
imp 108 14538
imp 392 14539
imp 497 14540
= 14482 4734
imp 14542 89
all 14543
imp 14544 89
imp 108 14545
imp 392 14546
imp 1667 14547
all 14548
= 14482 148
imp 14550 89
all 14551
imp 14552 89
imp 108 14553
imp 392 14554
imp 388 14555
all 14556
all 14557
spec 854 51 1831
spec 14558 17 14559
spec 14549 1 14560
spec 14541 1 14561
mp 388 14562 1831
mp 227 14563 14465
mp 92 14564 11464
mp 14513 14534 14565
spec 5614 5490 5615
mp 11931 14567 11965
mp 14509 14566 14568
mp 14473 14505 14569
mp 14383 14468 14570
intro 14571
intro 14572
gen 14573
gen 14574
gen 14575
mp 883 14379 14576
intro 14577
+ 12554 1
= 14579 148
imp 14580 89
all 14581
imp 14582 89
= 844 12554
imp 14584 89
all 14585
imp 14586 89
= 1557 8256
imp 14588 89
all 14589
imp 14590 89
+ 8256 1
= 14592 5
imp 14593 89
all 14594
imp 14595 89
= 1557 5
imp 14597 89
all 14598
imp 14599 89
imp 14596 14600
imp 14591 14601
= 4634 17
imp 14603 89
all 14604
imp 14605 89
= 4634 5
imp 14607 89
all 14608
imp 14609 89
imp 108 14610
imp 14606 14611
all 14612
spec 125 11833 1831
spec 14613 4086 14614
spec 14602 70 14615
+ 146 51
+ 14617 1
= 14618 12554
imp 14619 89
all 14620
imp 14621 89
= 844 14617
imp 14623 89
all 14624
imp 14625 89
+ 1555 51
= 1557 14627
imp 14628 89
all 14629
imp 14630 89
+ 14627 1
= 14632 5
imp 14633 89
all 14634
imp 14635 89
imp 14636 14600
imp 14631 14637
+ 148 51
spec 14613 14639 14614
spec 14638 4086 14640
= 11833 14639
= 843 1
imp 14643 14600
spec 110 11833 1831
spec 14644 14639 14645
= 1 14617
= 14617 1
spec 12745 51 12746
= 14617 12480
refl 14639
law 14651
subst 14650 148 360 11261 14652
subst 14648 12060 11853 14649 14653
subst 14647 14639 11853 14654 14652
s 360
+ 7039 51
= 1 14657
= 14657 1
+ 7039 0
s 14660
= 14661 193
add0 360
law 14663
refl 12066
law 14665
subst 14662 12065 360 14664 14666
addS 360 0
law 14668
subst 14659 12066 14656 14667 14669
refl 12060
law 14671
subst 14658 12060 14656 14670 14672
= 843 193
refl 11833
law 14675
subst 14674 148 360 11261 14676
subst 14643 14656 12060 14673 14677
subst 14643 12060 11853 14649 14678
subst 14643 11853 14639 14655 14679
mp 14642 14646 14680
mp 14626 14641 14681
+ 146 17
+ 14683 1
= 14684 12554
imp 14685 89
all 14686
imp 14687 89
= 14618 14683
imp 14689 89
all 14690
imp 14691 89
+ 1555 112
= 14632 14693
imp 14694 89
all 14695
imp 14696 89
+ 14693 1
= 14698 5
imp 14699 89
all 14700
imp 14701 89
imp 14702 14636
imp 14697 14703
+ 4632 51
+ 14705 1
= 14706 17
imp 14707 89
all 14708
imp 14709 89
= 14706 5
imp 14711 89
all 14712
imp 14713 89
imp 108 14714
imp 14710 14715
all 14716
+ 148 5
spec 125 14639 1831
spec 14717 14718 14719
spec 14704 4086 14720
= 147 146
imp 14722 89
all 14723
imp 14724 89
+ 1555 1
= 14726 1555
imp 14727 89
all 14728
imp 14729 89
+ 1555 5
= 14632 14731
imp 14732 89
all 14733
imp 14734 89
imp 227 14735
imp 14730 14736
+ 4632 1
= 14738 4632
imp 14739 89
all 14740
imp 14741 89
+ 4632 17
+ 14743 1
+ 4632 5
= 14744 14745
imp 14746 89
all 14747
imp 14748 89
imp 108 14749
imp 14742 14750
all 14751
* 314 266
+ 14753 1
= 14754 112
imp 14755 89
all 14756
imp 14757 89
+ 14753 17
+ 14759 1
= 14760 135
imp 14761 89
all 14762
imp 14763 89
imp 108 14764
imp 14758 14765
all 14766
all 14767
spec 144 148 1831
spec 14768 148 14769
spec 14752 51 14770
spec 14737 5 14771
spec 92 148 1831
mp 14725 14772 14773
mp 392 14774 1831
mp 14692 14721 14775
= 14718 4086
= 14683 1
imp 14778 14702
spec 110 14718 1831
spec 14779 4086 14780
= 1 12554
subst 14782 4086 12877 13027 13025
+ 360 5
spec 12745 5 12746
= 14683 42
refl 14718
law 14787
subst 14786 148 360 11261 14788
subst 14778 14784 12877 14785 14789
subst 14778 12877 4086 14783 14790
mp 14777 14781 14791
mp 14688 14776 14792
mp 14622 14682 14793
mp 14587 14616 14794
= 2895 127
imp 14796 89
all 14797
imp 14798 89
= 14592 4019
imp 14800 89
all 14801
imp 14802 89
imp 121 14803
imp 14799 14804
= 3478 266
imp 14806 89
all 14807
imp 14808 89
* 750 17
+ 14810 1
= 14811 4734
imp 14812 89
all 14813
imp 14814 89
imp 108 14815
imp 14809 14816
all 14817
= 7601 112
imp 14819 89
all 14820
imp 14821 89
* 2962 17
+ 14823 1
= 14824 148
imp 14825 89
all 14826
imp 14827 89
imp 108 14828
imp 14822 14829
all 14830
all 14831
spec 157 334 1831
spec 14832 17 14833
spec 14818 5 14834
spec 14805 1 14835
mp 842 14836 1831
mp 108 14837 1831
mp 14583 14795 14838
intro 14839
intro 14840
intro 14841
gen 14842
gen 14843
gen 14844
gen 14845
mp 855 14578 14846
intro 14847
imp 785 227
all 14849
imp 835 14850
all 14851
imp 722 227
all 14853
ind 835
imp 359 723
spec 725 5 1831
spec 14856 1 14857
mp 722 14858 1831
subst 2702 1 51 14859 2715
spec 92 51 1831
subst 227 51 1 14860 14861
intro 14862
gen 14863
mp 14854 14855 14864
= 5 4723
imp 14866 89
imp 5202 14867
imp 14868 89
imp 14869 89
all 14870
imp 14871 89
imp 5143 14872
imp 4552 89
imp 4345 14874
all 14875
spec 810 17 1831
spec 14876 5 14877
spec 14873 1 14878
mp 785 14879 1831
mp 801 1831 1831
intro 14881
intro 14882
mp 803 1831 14883
intro 14884
dne 14885
subst 1775 5 800 14886 4707
spec 817 112 14089
imp 5202 227
spec 14889 1 1831
mp 799 1831 1831
intro 14891
intro 14892
mp 803 1831 14893
intro 14894
dne 14895
mp 799 14890 14896
mp 227 14888 14897
mp 945 14898 1831
subst 227 800 5 14887 14899
mp 392 1831 14900
intro 14901
gen 14902
mp 806 14880 14903
intro 14904
dne 14905
intro 14906
gen 14907
intro 14908
gen 14909
mp 14852 14865 14910
intro 14911
gen 14912
mp 838 14848 14913
intro 14914
+ 12013 1
= 14916 69
imp 14917 89
all 14918
imp 14919 89
= 223 12013
imp 14921 89
all 14922
imp 14923 89
= 14916 5
imp 14925 89
all 14926
imp 14927 89
imp 14928 227
imp 14924 14929
spec 3238 12013 3239
spec 14930 59 14931
= 51 12013
= 51 1
imp 14934 227
spec 110 51 1831
spec 14935 12013 14936
= 1 12013
refl 12013
law 14939
subst 14938 12013 51 12028 14940
mp 14933 14937 14941
mp 14924 14932 14942
= 14916 148
imp 14944 89
all 14945
imp 14946 89
imp 227 14947
imp 501 14948
= 9466 4019
imp 14950 89
all 14951
imp 14952 89
imp 108 14953
imp 945 14954
all 14955
spec 9481 5 9482
spec 14956 51 14957
spec 14949 1 14958
mp 392 14959 1831
mp 227 14960 1831
mp 14920 14943 14961
intro 14962
intro 14963
gen 14964
gen 14965
mp 819 14915 14966
intro 14967
imp 5208 89
= 112 4546
imp 14970 89
imp 5246 14971
imp 14972 89
imp 14973 89
all 14974
imp 14975 89
s 13088
= 7 14977
imp 14978 89
all 14979
imp 14980 89
* 1 14977
+ 14982 5
= 112 14983
imp 14984 89
all 14985
imp 14986 89
imp 14987 89
imp 14981 14988
imp 14989 89
imp 14990 89
all 14991
imp 7145 89
all 14993
imp 14994 89
all 14995
spec 748 5 1831
spec 14996 1 14997
spec 746 112 14998
= 127 2887
imp 15000 89
imp 5346 15001
imp 15002 89
imp 15003 89
all 15004
imp 15005 89
spec 15004 1 1831
= 127 239
imp 15008 89
all 15009
imp 15010 89
imp 15011 89
imp 237 15012
imp 15013 89
= 400 258
imp 15015 89
all 15016
imp 15017 89
imp 15018 89
imp 256 15019
imp 15020 89
= 400 521
imp 15022 89
all 15023
imp 15024 89
imp 15025 89
imp 520 15026
imp 15027 89
imp 15021 15028
imp 1597 15029
all 15030
all 15031
= 169 1602
imp 15033 89
all 15034
imp 15035 89
+ 1607 17
= 127 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 15044 89
imp 15032 15045
imp 15046 89
imp 15047 89
imp 15014 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
spec 5244 17 1831
= 231 7214
imp 15055 89
all 15056
imp 15057 89
+ 7219 51
= 112 15059
imp 15060 89
all 15061
imp 15062 89
imp 15063 89
imp 15058 15064
imp 15065 89
* 270 127
s 15067
= 408 15068
imp 15069 89
all 15070
imp 15071 89
* 1 15068
+ 15073 406
= 266 15074
imp 15075 89
all 15076
imp 15077 89
imp 15078 89
imp 15072 15079
imp 15080 89
imp 1208 15081
imp 512 15082
all 15083
all 15084
imp 15085 14991
imp 15086 89
imp 15087 89
imp 15066 15088
imp 15089 89
spec 15051 5 1831
mp 15066 1831 1831
= 335 3047
imp 15093 89
all 15094
imp 15095 89
* 1264 266
s 15097
= 516 15098
imp 15099 89
all 15100
imp 15101 89
* 1 15098
+ 15103 514
= 400 15104
imp 15105 89
all 15106
imp 15107 89
imp 15108 89
imp 15102 15109
imp 15110 89
imp 7964 15111
imp 15096 15112
* 270 400
s 15114
= 1348 15115
imp 15116 89
all 15117
imp 15118 89
* 1 15115
+ 15120 1346
= 314 15121
imp 15122 89
all 15123
imp 15124 89
imp 15125 89
imp 15119 15126
imp 15127 89
imp 1084 15128
imp 3134 15129
all 15130
spec 15131 5 1831
spec 15113 1 15132
= 2099 2962
imp 15134 89
all 15135
imp 15136 89
imp 2883 1980
imp 8440 15138
spec 3665 400 3666
spec 15139 750 15140
mp 512 15141 1831
spec 102 400 1831
mp 15137 15142 15143
mp 2966 15133 15144
mp 1208 15145 1831
intro 15146
intro 15147
gen 15148
gen 15149
mp 15085 1831 15150
mp 14990 15151 1831
intro 15152
mp 15087 15092 15153
intro 15154
mp 15090 15091 15155
intro 15156
mp 15053 15054 15157
intro 15158
mp 5246 1831 15159
* 2973 17
s 15161
= 695 15162
imp 15163 89
all 15164
imp 15165 89
* 1 15162
+ 15167 693
= 112 15168
imp 15169 89
all 15170
imp 15171 89
imp 15172 89
imp 15166 15173
imp 15174 89
= 565 15162
imp 15176 89
all 15177
imp 15178 89
+ 15167 127
= 112 15180
imp 15181 89
all 15182
imp 15183 89
imp 15184 89
imp 15179 15185
imp 15186 89
* 3055 112
s 15188
= 2895 15189
imp 15190 89
all 15191
imp 15192 89
* 1 15189
+ 15194 266
= 127 15195
imp 15196 89
all 15197
imp 15198 89
imp 15199 89
imp 15193 15200
imp 15201 89
= 7 15189
imp 15203 89
all 15204
imp 15205 89
+ 15194 5
= 127 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
imp 15206 15212
imp 15213 89
imp 15214 5357
imp 15202 15215
* 3138 127
s 15217
= 169 15218
imp 15219 89
all 15220
imp 15221 89
* 1 15218
+ 15223 17
= 266 15224
imp 15225 89
all 15226
imp 15227 89
imp 15228 89
imp 15222 15229
imp 15230 89
= 7 15218
imp 15232 89
all 15233
imp 15234 89
+ 15223 5
= 266 15236
imp 15237 89
all 15238
imp 15239 89
imp 15240 89
imp 15235 15241
imp 15242 89
imp 15243 104
imp 15231 15244
all 15245
imp 7964 104
imp 7952 15247
all 15248
all 15249
= 314 666
imp 15251 89
all 15252
imp 15253 89
imp 15254 89
imp 664 15255
imp 15256 89
= 314 678
imp 15258 89
all 15259
imp 15260 89
imp 15261 89
imp 677 15262
imp 15263 89
imp 15264 104
imp 15257 15265
all 15266
all 15267
all 15268
spec 691 17 1831
spec 15269 5 15270
spec 15250 425 15271
spec 15246 112 15272
spec 15216 4546 15273
mp 15187 15274 1831
= 2895 533
imp 15276 89
all 15277
imp 15278 89
= 3478 750
imp 15280 89
all 15281
imp 15282 89
* 750 112
s 15284
= 7 15285
imp 15286 89
all 15287
imp 15288 89
* 1 15285
+ 15290 5
= 127 15291
imp 15292 89
all 15293
imp 15294 89
imp 15295 89
imp 15289 15296
imp 15297 89
= 317 15189
imp 15299 89
all 15300
imp 15301 89
+ 15194 315
= 127 15303
imp 15304 89
all 15305
imp 15306 89
imp 15307 89
imp 15302 15308
imp 15309 89
imp 15298 15310
imp 15283 15311
imp 2966 15082
all 15313
spec 15314 127 1831
spec 15312 1 15315
spec 92 425 1831
mp 15279 15316 15317
mp 14990 15318 1831
mp 15175 15275 15319
mp 14970 15160 15320
intro 15321
mp 14973 15007 15322
intro 15323
mp 15006 1831 15324
intro 15325
gen 15326
mp 14992 14999 15327
intro 15328
dne 15329
intro 15330
mp 773 1831 1831
intro 15332
intro 15333
mp 775 1831 15334
intro 15335
dne 15336
mp 773 15331 15337
intro 15338
mp 757 1831 1831
intro 15340
intro 15341
mp 775 1831 15342
intro 15343
dne 15344
mp 757 15339 15345
intro 15346
mp 776 1831 1831
intro 15348
intro 15349
mp 778 1831 15350
intro 15351
dne 15352
mp 776 15347 15353
intro 15354
mp 778 1831 7854
intro 15356
dne 15357
mp 246 15355 15358
intro 15359
mp 779 15360 1831
mp 14976 1831 15361
intro 15362
gen 15363
mp 781 1831 15364
intro 15365
dne 15366
mp 14969 1831 15367
intro 15368
gen 15369
mp 784 1831 15370
intro 15371
dne 15372
intro 15373
gen 15374
gen 15375
gen 15376
mp 811 14968 15377
intro 15378
imp 653 89
all 15380
+ 1032 5
= 15382 17
imp 15383 89
all 15384
imp 15385 89
imp 15386 89
imp 677 15387
imp 15388 89
imp 15389 89
all 15390
imp 15391 89
* 193 5
spec 737 15393 1831
spec 15392 17 15394
imp 685 89
all 15396
imp 15397 89
spec 15396 1 1831
= 15382 266
imp 15400 89
all 15401
imp 15402 89
imp 15403 89
imp 677 15404
imp 15405 89
imp 15406 685
* 958 1
+ 15408 5
= 15409 400
imp 15410 89
all 15411
imp 15412 89
imp 15413 89
imp 7004 15414
imp 15415 89
imp 15416 7013
all 15417
= 646 314
imp 15419 89
all 15420
imp 15421 89
imp 15422 89
imp 256 15423
imp 15424 89
= 314 258
imp 15426 89
all 15427
imp 15428 89
imp 15429 89
imp 256 15430
imp 15431 89
imp 15425 15432
all 15433
all 15434
spec 742 112 1831
spec 15435 17 15436
spec 15418 5 15437
spec 15407 1 15438
mp 653 15439 1831
mp 265 15399 15440
intro 15441
mp 15398 1831 15442
intro 15443
gen 15444
mp 15381 15395 15445
intro 15446
dne 15447
gen 15448
gen 15449
gen 15450
mp 749 15379 15451
intro 15452
mp 256 1831 1831
intro 15454
intro 15455
mp 652 1831 15456
intro 15457
dne 15458
mp 256 1831 15459
mp 650 1831 1831
intro 15461
intro 15462
mp 652 1831 15463
intro 15464
dne 15465
spec 668 1 1831
= 266 1
+ 9355 17
= 15469 42
= 1032 665
spec 66 252 1831
spec 15471 1 15472
refl 646
law 15474
subst 15470 645 257 15473 15475
= 1 15469
subst 15477 646 127 1831 15475
subst 15468 646 258 15476 15478
mp 259 15467 15479
intro 15480
mp 670 1831 15481
intro 15482
gen 15483
mp 649 15466 15484
intro 15485
dne 15486
mp 262 15460 15487
intro 15488
intro 15489
gen 15490
gen 15491
gen 15492
gen 15493
mp 743 15453 15494
intro 15495
= 631 168
imp 15497 89
all 15498
imp 15499 89
imp 15500 89
imp 630 15501
imp 15502 89
imp 15503 89
all 15504
imp 15505 89
imp 736 15506
all 15507
= 7 168
imp 15509 89
all 15510
imp 15511 89
+ 13219 5
= 15513 0
imp 15514 89
all 15515
imp 15516 89
imp 15517 89
imp 15512 15518
imp 15519 89
imp 15520 89
all 15521
imp 15522 89
ind 736
+ 58 0
= 15525 0
imp 15526 89
all 15527
imp 15528 89
imp 15529 89
imp 488 15530
imp 15531 89
spec 15521 0 1831
* 193 0
+ 15534 0
= 15535 0
spec 15527 0 1831
* 6 0
+ 15538 0
= 15539 1
mul0 193
law 15541
add0 15534
law 15543
subst 15540 15534 0 15542 15544
mp 15536 15537 15545
intro 15546
mp 15529 14035 15547
intro 15548
mp 15532 15533 15549
intro 15550
mp 15523 15524 15551
+ 602 5
= 15553 334
imp 15554 89
all 15555
imp 15556 89
imp 15557 89
imp 11520 15558
imp 15559 89
imp 15560 89
all 15561
imp 15562 89
mp 730 1831 1831
intro 15564
intro 15565
mp 732 1831 15566
intro 15567
dne 15568
+ 12627 5
= 15570 425
imp 15571 89
all 15572
imp 15573 89
imp 15574 89
imp 11602 15575
imp 15576 89
imp 15577 89
all 15578
imp 15579 89
imp 1344 89
= 7253 425
imp 15582 89
all 15583
imp 15584 89
+ 602 168
= 15586 334
imp 15587 89
all 15588
imp 15589 89
imp 15590 89
imp 15585 15591
imp 15592 89
spec 15578 6 1831
imp 12451 89
= 1265 5
imp 15596 89
all 15597
imp 15598 89
imp 15595 15599
imp 1980 15600
spec 210 6 1831
spec 15601 334 15602
mp 1969 15603 1831
mp 15581 15604 1831
mp 15585 1831 15605
+ 618 6
= 15607 168
spec 15588 1 1831
+ 426 168
= 15610 1
s 631
+ 426 17
s 15613
= 15614 193
refl 15612
law 15616
subst 15615 631 17 1831 15617
addS 618 5
law 15619
subst 15611 15612 168 15618 15620
mp 15608 15609 15621
intro 15622
mp 15590 15606 15623
intro 15624
mp 15593 15594 15625
intro 15626
mp 15580 1831 15627
intro 15628
+ 602 0
= 15630 334
imp 15631 89
all 15632
imp 15633 89
imp 15634 89
imp 9455 15635
imp 15636 89
spec 15578 0 1831
spec 488 112 1831
mp 9455 1831 15639
* 334 193
+ 15641 0
= 15642 168
spec 15632 193 1831
* 425 6
+ 15645 0
= 15646 1
+ 618 334
+ 426 425
= 15649 1
+ 64 1
+ 64 168
= 15651 15652
subst 3250 6 334 1831 3252
subst 1983 334 6 15654 2008
+ 58 6
refl 15656
law 15657
subst 15653 6 334 15655 15658
subst 15650 15607 168 15621 15659
mulS 334 1
law 15661
add0 15641
law 15663
subst 15647 15641 15648 15662 15664
subst 15647 15648 168 15660 15665
mp 15643 15644 15666
intro 15667
mp 15634 15640 15668
intro 15669
mp 15637 15638 15670
intro 15671
mp 15580 1831 15672
intro 15673
mp 15581 15629 15674
intro 15675
dne 15676
mp 15580 1831 15677
intro 15678
gen 15679
mp 729 15569 15680
intro 15681
dne 15682
intro 15683
mp 630 1831 1831
intro 15685
intro 15686
mp 732 1831 15687
intro 15688
dne 15689
mp 630 15684 15690
mp 15563 1831 15691
intro 15692
gen 15693
mp 735 1831 15694
intro 15695
dne 15696
intro 15697
gen 15698
mp 15508 15552 15699
gen 15700
mp 738 15496 15701
intro 15702
= 5 51
= 17 51
= 565 7214
imp 15706 89
all 15707
imp 15708 89
+ 7219 127
= 112 15710
imp 15711 89
all 15712
imp 15713 89
imp 15714 89
imp 15709 15715
imp 15716 89
= 112 1
imp 7227 15718
imp 15717 15719
= 169 7176
imp 15721 89
all 15722
imp 15723 89
+ 7181 17
= 127 15725
imp 15726 89
all 15727
imp 15728 89
imp 15729 89
imp 15724 15730
imp 15731 89
= 7 7176
imp 15733 89
all 15734
imp 15735 89
+ 7181 5
= 127 15737
imp 15738 89
all 15739
imp 15740 89
imp 15741 89
imp 15736 15742
imp 15743 89
imp 15744 104
imp 15732 15745
all 15746
= 400 666
imp 15748 89
all 15749
imp 15750 89
imp 15751 89
imp 664 15752
imp 15753 89
= 400 678
imp 15755 89
all 15756
imp 15757 89
imp 15758 89
imp 677 15759
imp 15760 89
imp 15761 104
imp 15754 15762
all 15763
all 15764
all 15765
spec 691 5 1831
spec 15766 1 15767
spec 689 0 15768
spec 15747 17 15769
spec 15720 51 15770
mp 347 15771 1831
mp 246 15772 1831
intro 15773
mp 347 1831 1831
intro 15775
intro 15776
mp 712 1831 15777
intro 15778
dne 15779
mp 347 15774 15780
intro 15781
mp 711 1831 1831
intro 15783
intro 15784
mp 712 1831 15785
intro 15786
dne 15787
mp 711 15782 15788
intro 15789
mp 713 1831 1831
intro 15791
intro 15792
mp 715 1831 15793
intro 15794
dne 15795
mp 713 15790 15796
intro 15797
mp 715 1831 7854
intro 15799
dne 15800
mp 246 15798 15801
intro 15802
mp 716 15803 1831
mp 15705 1831 15804
intro 15805
gen 15806
mp 718 1831 15807
intro 15808
dne 15809
mp 15704 1831 15810
intro 15811
gen 15812
mp 721 1831 15813
intro 15814
dne 15815
intro 15816
gen 15817
gen 15818
mp 726 15703 15819
intro 15820
+ 1032 17
= 15822 266
imp 15823 89
all 15824
imp 15825 89
imp 15826 89
imp 664 15827
imp 15828 89
+ 9508 112
= 15830 400
imp 15831 89
all 15832
imp 15833 89
imp 15834 89
imp 9336 15835
imp 15836 89
= 7 8689
imp 15838 89
all 15839
imp 15840 89
+ 9508 5
= 15842 400
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15841 15847
imp 15848 89
imp 15849 1961
imp 15837 15850
+ 9520 17
= 15852 314
imp 15853 89
all 15854
imp 15855 89
imp 15856 89
imp 8724 15857
imp 15858 89
= 7 8720
imp 15860 89
all 15861
imp 15862 89
+ 9520 5
= 15864 314
imp 15865 89
all 15866
imp 15867 89
imp 15868 89
imp 15863 15869
imp 15870 89
imp 15871 104
imp 15859 15872
all 15873
= 619 405
imp 15875 89
all 15876
imp 15877 89
imp 15878 89
imp 617 15879
imp 15880 89
= 631 405
imp 15882 89
all 15883
imp 15884 89
imp 15885 89
imp 630 15886
imp 15887 89
imp 15888 104
imp 15881 15889
all 15890
all 15891
spec 643 127 1831
spec 15892 251 15893
spec 15874 5 15894
spec 15851 1 15895
+ 8694 5
= 400 15897
imp 15898 89
all 15899
imp 15900 89
imp 15901 89
imp 15841 15902
imp 15903 89
imp 15904 15849
+ 9542 5
= 15906 314
imp 15907 89
all 15908
imp 15909 89
imp 15910 89
imp 1075 15911
imp 15912 89
imp 1084 15913
all 15914
= 405 258
imp 15916 89
all 15917
imp 15918 89
imp 15919 89
imp 256 15920
imp 15921 89
= 646 405
imp 15923 89
all 15924
imp 15925 89
imp 15926 89
imp 256 15927
imp 15928 89
imp 15922 15929
all 15930
all 15931
spec 657 127 1831
spec 15932 112 15933
spec 15915 17 15934
spec 15905 5 15935
mp 673 15936 1831
mp 15829 15896 15937
spec 15905 1 15935
mp 685 15939 1831
mp 15406 15938 15940
intro 15941
intro 15942
gen 15943
gen 15944
gen 15945
gen 15946
gen 15947
mp 692 15821 15948
intro 15949
mp 264 1831 15456
intro 15951
dne 15952
mp 256 1831 15953
spec 15824 1 1831
= 15469 1
subst 15956 258 127 9277 15476
mp 647 15955 15957
intro 15958
mp 15826 1831 15959
intro 15960
gen 15961
mp 261 9268 15962
intro 15963
dne 15964
mp 650 15954 15965
intro 15966
intro 15967
gen 15968
gen 15969
gen 15970
gen 15971
mp 658 15950 15972
intro 15973
imp 604 89
all 15975
= 600 15613
= 1985 4816
= 127 112
imp 15978 15979
= 4796 13
= 266 5
imp 15981 15982
all 15983
spec 46 112 1831
spec 15984 17 15985
spec 15980 426 15986
+ 13088 127
= 15988 1
= 400 1
+ 12627 112
+ 13088 112
= 15991 15992
spec 1963 1 1964
= 335 533
imp 15995 89
all 15996
imp 15997 89
= 565 750
imp 15999 89
all 16000
imp 16001 89
+ 534 112
= 16003 400
+ 12627 127
= 16005 400
imp 16006 204
imp 16004 16007
imp 16002 16008
= 2895 2962
imp 16010 89
all 16011
imp 16012 89
+ 1601 127
= 16014 314
* 750 1
+ 16016 266
= 16017 314
imp 16018 204
imp 16015 16019
imp 16013 16020
all 16021
= 3478 3047
imp 16023 89
all 16024
imp 16025 89
+ 3008 266
= 16027 405
* 2962 1
+ 16029 17
= 16030 405
imp 16031 204
imp 16028 16032
imp 16026 16033
all 16034
all 16035
= 565 3130
imp 16037 89
all 16038
imp 16039 89
+ 3090 112
= 16041 513
* 3047 1
+ 16043 17
= 16044 513
imp 16045 204
imp 16042 16046
imp 16040 16047
all 16048
all 16049
all 16050
= 600 1345
= 603 1345
imp 16053 204
imp 16052 16054
imp 599 16055
all 16056
all 16057
all 16058
all 16059
spec 612 266 1831
spec 16060 127 16061
spec 16051 17 16062
spec 16036 112 16063
spec 16022 1 16064
spec 16009 5 16065
mp 15998 16066 1831
mp 604 16067 1831
mp 601 16068 1831
mp 108 15994 16069
= 2895 750
imp 16071 89
all 16072
imp 16073 89
= 15988 400
= 15991 400
imp 16076 456
imp 16075 16077
imp 16074 16078
= 3478 2962
imp 16080 89
all 16081
imp 16082 89
+ 1601 266
= 16084 314
+ 16016 127
= 16086 314
imp 16087 204
imp 16085 16088
imp 16083 16089
all 16090
= 7601 3047
imp 16092 89
all 16093
imp 16094 89
+ 3008 400
= 16096 405
imp 16097 16032
imp 16095 16098
all 16099
all 16100
spec 16051 112 16062
spec 16101 17 16102
spec 16091 5 16103
spec 16079 1 16104
mp 599 16105 1831
mp 601 16106 1831
mp 604 16107 1831
mp 204 16070 16108
subst 1775 5 1 16109 4707
subst 2702 1 5 16110 2715
refl 15613
law 16112
subst 15993 5 1 16111 16113
= 1 16003
refl 603
law 16116
subst 16115 603 266 1831 16117
subst 15990 603 15613 16114 16118
subst 15989 266 15613 16119 1831
mp 15977 15987 16120
mp 5356 1831 16121
intro 16122
gen 16123
mp 15976 1831 16124
intro 16125
dne 16126
mp 37 1831 16127
intro 16128
gen 16129
mp 622 1831 16130
intro 16131
dne 16132
intro 16133
mp 635 1831 1831
intro 16135
intro 16136
mp 637 1831 16137
intro 16138
dne 16139
mp 635 16134 16140
intro 16141
mp 637 1831 15687
intro 16143
dne 16144
mp 630 16142 16145
intro 16146
mp 638 16147 1831
intro 16148
mp 623 1831 1831
intro 16150
intro 16151
mp 625 1831 16152
intro 16153
dne 16154
mp 623 16149 16155
intro 16156
mp 617 1831 1831
intro 16158
intro 16159
mp 625 1831 16160
intro 16161
dne 16162
mp 617 16157 16163
intro 16164
mp 626 16165 1831
intro 16166
intro 16167
gen 16168
gen 16169
gen 16170
gen 16171
mp 644 15974 16172
intro 16173
s 15988
+ 16175 1
= 16176 15988
imp 16177 89
all 16178
imp 16179 89
spec 181 600 1831
+ 16003 1
= 16182 15988
imp 16183 89
all 16184
imp 16185 89
= 16176 16003
imp 16187 89
all 16188
imp 16189 89
+ 15284 266
s 16191
+ 16192 1
+ 14810 127
= 16193 16194
imp 16195 89
all 16196
imp 16197 89
+ 16194 1
= 16199 5
imp 16200 89
all 16201
imp 16202 89
= 16193 5
imp 16204 89
all 16205
imp 16206 89
imp 16203 16207
imp 16198 16208
* 2962 127
+ 16210 400
s 16211
+ 16212 1
= 16213 17
imp 16214 89
all 16215
imp 16216 89
= 16213 5
imp 16218 89
all 16219
imp 16220 89
imp 108 16221
imp 16217 16222
all 16223
s 600
spec 125 16225 1831
spec 16224 603 16226
spec 16209 600 16227
+ 13088 533
+ 16229 1
= 16230 16003
imp 16231 89
all 16232
imp 16233 89
= 16176 16229
imp 16235 89
all 16236
imp 16237 89
+ 15284 750
= 16193 16239
imp 16240 89
all 16241
imp 16242 89
+ 16239 1
= 16244 5
imp 16245 89
all 16246
imp 16247 89
imp 16248 16207
imp 16243 16249
spec 16224 15649 16226
spec 16250 603 16251
+ 13088 425
+ 16253 1
= 16254 16229
imp 16255 89
all 16256
imp 16257 89
= 16176 16253
imp 16259 89
all 16260
imp 16261 89
+ 15284 533
= 16193 16263
imp 16264 89
all 16265
imp 16266 89
+ 16263 1
= 16268 5
imp 16269 89
all 16270
imp 16271 89
imp 16272 16207
imp 16267 16273
+ 426 334
spec 16224 16275 16226
spec 16274 15649 16276
= 16225 16275
= 16175 1
imp 16279 16207
spec 110 16225 1831
spec 16280 16275 16281
= 1 16253
addS 426 112
law 16284
refl 16275
law 16286
subst 16283 16275 16225 16285 16287
mp 16278 16282 16288
mp 16262 16277 16289
+ 13088 1
= 16291 13088
imp 16292 89
all 16293
imp 16294 89
+ 15284 1
= 16296 15284
imp 16297 89
all 16298
imp 16299 89
+ 15284 5
= 16268 16301
imp 16302 89
all 16303
imp 16304 89
imp 3460 16305
imp 16300 16306
+ 16210 1
= 16308 16210
imp 16309 89
all 16310
imp 16311 89
+ 16210 17
+ 16313 1
+ 16210 5
= 16314 16315
imp 16316 89
all 16317
imp 16318 89
imp 108 16319
imp 16312 16320
all 16321
+ 7715 1
= 16323 112
imp 16324 89
all 16325
imp 16326 89
+ 7715 17
+ 16328 1
= 16329 135
imp 16330 89
all 16331
imp 16332 89
imp 108 16333
imp 16327 16334
all 16335
all 16336
spec 144 426 1831
spec 16337 426 16338
spec 16322 334 16339
spec 16307 425 16340
spec 92 426 1831
mp 16295 16341 16342
mp 599 16343 1831
mp 16258 16290 16344
mp 16238 16252 16345
+ 534 1
= 16347 16003
imp 16348 89
all 16349
imp 16350 89
= 16230 534
imp 16352 89
all 16353
imp 16354 89
= 16244 14810
imp 16356 89
all 16357
imp 16358 89
= 14811 5
imp 16360 89
all 16361
imp 16362 89
imp 16363 16248
imp 16359 16364
+ 16210 2962
+ 16366 1
= 16367 17
imp 16368 89
all 16369
imp 16370 89
= 16367 5
imp 16372 89
all 16373
imp 16374 89
imp 108 16375
imp 16371 16376
all 16377
spec 125 15649 1831
spec 16378 602 16379
spec 16365 603 16380
* 533 168
+ 16382 1
= 16383 534
imp 16384 89
all 16385
imp 16386 89
= 16230 16382
imp 16388 89
all 16389
imp 16390 89
* 750 334
= 16244 16392
imp 16393 89
all 16394
imp 16395 89
+ 16392 1
= 16397 5
imp 16398 89
all 16399
imp 16400 89
imp 16401 16248
imp 16396 16402
spec 16378 15645 16379
spec 16403 602 16404
= 15649 15645
= 16229 1
imp 16407 16248
spec 110 15649 1831
spec 16408 15645 16409
= 1 16382
mulS 425 5
law 16412
refl 15645
law 16414
subst 16411 15645 15649 16413 16415
mp 16406 16410 16416
mp 16391 16405 16417
= 16397 1601
imp 16419 89
all 16420
imp 16421 89
imp 1980 16422
imp 15283 16423
= 7601 2962
imp 16425 89
all 16426
imp 16427 89
= 14824 3008
imp 16429 89
all 16430
imp 16431 89
imp 108 16432
imp 16428 16433
all 16434
= 7614 112
imp 16436 89
all 16437
imp 16438 89
* 3047 17
+ 16440 1
= 16441 148
imp 16442 89
all 16443
imp 16444 89
imp 108 16445
imp 16439 16446
all 16447
all 16448
spec 157 425 1831
spec 16449 425 16450
spec 16435 6 16451
spec 16424 1 16452
mp 15279 16453 15317
mp 186 16454 1831
mp 16387 16418 16455
mp 16355 16381 16456
= 603 603
spec 16349 17 1831
mp 16458 16459 16117
intro 16460
mp 16351 16457 16461
mp 16234 16346 16462
mp 16190 16228 16463
= 603 600
= 16003 1
imp 16466 16203
spec 110 603 1831
spec 16467 600 16468
= 1 15988
refl 600
law 16471
subst 16470 600 266 1831 16472
subst 16466 266 600 16473 1831
mp 16465 16469 16474
mp 16186 16464 16475
mp 16180 16181 16476
intro 16477
imp 204 89
spec 220 5 6010
mp 16479 16480 1831
mp 186 16478 16481
intro 16482
dne 16483
intro 16484
intro 16485
intro 16486
gen 16487
gen 16488
gen 16489
gen 16490
gen 16491
gen 16492
mp 613 16174 16493
intro 16494
mp 506 1831 6138
= 113 0
imp 16497 89
all 16498
imp 16499 89
imp 1117 227
imp 945 16501
spec 3238 17 3239
spec 16502 0 16503
mp 501 16504 1831
imp 15718 1117
spec 110 17 1831
spec 16506 0 16507
mp 507 16508 1831
mp 16500 16505 16509
mp 1302 6304 16510
intro 16511
dne 16512
intro 16513
mp 508 1831 16514
spec 576 1 1831
mp 461 5966 1831
intro 16517
mp 464 6166 16518
intro 16519
mp 467 16516 16520
intro 16521
intro 16522
intro 16523
mp 580 16515 16524
intro 16525
mp 583 16496 16526
intro 16527
intro 16528
intro 16529
intro 16530
intro 16531
intro 16532
gen 16533
gen 16534
gen 16535
gen 16536
mp 595 16495 16537
intro 16538
mp 186 1831 16481
intro 16540
dne 16541
intro 16542
gen 16543
gen 16544
mp 493 16539 16545
intro 16546
imp 97 488
spec 175 0 1831
spec 16548 1 16549
mp 97 16550 5603
gen 16551
mp 489 16547 16552
intro 16553
mp 475 1831 1831
intro 16555
intro 16556
mp 477 1831 16557
intro 16558
dne 16559
mp 472 1831 1831
intro 16561
intro 16562
mp 474 16560 16563
intro 16564
dne 16565
mp 388 16566 1831
mp 392 16567 1831
intro 16568
intro 16569
intro 16570
gen 16571
gen 16572
gen 16573
mp 484 16554 16574
intro 16575
imp 711 290
imp 16577 89
imp 16578 89
imp 246 16579
imp 16580 89
imp 16581 89
all 16582
imp 16583 89
imp 16584 89
all 16585
imp 16586 89
= 7 7213
imp 16588 89
all 16589
imp 16590 89
imp 16591 89
imp 227 16592
imp 16593 89
imp 16594 89
imp 16587 16595
imp 16596 89
spec 371 51 1831
spec 301 5 1831
mp 16587 1831 16599
= 1 7213
refl 232
law 16602
subst 16601 232 5 11320 16603
subst 186 5 232 16604 1831
mp 16591 8559 16605
intro 16606
mp 16594 16600 16607
intro 16608
mp 16597 16598 16609
intro 16610
intro 16611
intro 16612
mp 375 6293 16613
intro 16614
mp 378 6080 16615
intro 16616
intro 16617
gen 16618
gen 16619
mp 384 16576 16620
intro 16621
= 51 239
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 237 16627
imp 16628 89
= 51 258
imp 16630 89
all 16631
imp 16632 89
imp 16633 89
imp 256 16634
imp 16635 89
s 457
+ 16637 1
= 16638 272
imp 16639 89
all 16640
imp 16641 89
+ 277 457
= 51 16643
imp 16644 89
all 16645
imp 16646 89
imp 16647 89
imp 16642 16648
imp 16649 89
imp 16636 16650
imp 250 16651
all 16652
all 16653
imp 16629 89
imp 16654 16655
imp 16656 89
imp 16657 89
imp 16629 16658
imp 16659 89
imp 16660 89
all 16661
imp 16662 89
spec 299 51 1831
s 12013
= 231 16665
imp 16666 89
all 16667
imp 16668 89
* 1 16665
+ 16670 51
= 51 16671
imp 16672 89
all 16673
imp 16674 89
imp 16675 89
imp 16669 16676
imp 16677 89
* 168 51
s 16679
= 7 16680
imp 16681 89
all 16682
imp 16683 89
* 1 16680
+ 16685 5
= 51 16686
imp 16687 89
all 16688
imp 16689 89
imp 16690 89
imp 16684 16691
imp 16692 89
+ 14656 1
* 270 51
s 16695
= 16694 16696
imp 16697 89
all 16698
imp 16699 89
* 1 16696
+ 16701 360
= 51 16702
imp 16703 89
all 16704
imp 16705 89
imp 16706 89
imp 16700 16707
imp 16708 89
imp 16693 16709
imp 250 16710
all 16711
all 16712
imp 16678 89
imp 16713 16714
imp 16715 89
imp 16716 89
imp 16678 16717
imp 16718 89
spec 16661 51 1831
+ 230 0
= 16721 16665
spec 16667 0 1831
= 16721 1
+ 51 51
= 1 16665
= 16665 1
= 1 16725
= 16725 1
+ 51 0
s 16730
= 16731 193
add0 51
law 16733
refl 16731
law 16735
subst 16732 16730 51 16734 16736
addS 51 0
law 16738
subst 16729 16731 230 16737 16739
refl 16725
law 16741
subst 16728 16725 230 16740 16742
= 16665 193
refl 16665
law 16745
subst 16744 12013 51 12028 16746
subst 16727 230 16725 16743 16747
subst 16726 16665 16725 16748 16746
+ 16725 0
add0 16725
law 16751
= 16721 12485
refl 16721
law 16754
subst 16753 230 16725 16743 16755
subst 16724 16750 16725 16752 16756
subst 16724 16725 16665 16749 16757
mp 16722 16723 16758
intro 16759
mp 16669 1831 16760
* 0 16665
+ 16762 51
= 51 16763
spec 16673 0 1831
= 1 16763
= 16763 1
+ 0 51
spec 3 51 1831
= 16763 12480
= 16762 1
* 0 16725
spec 49 16725 1831
= 16762 48
refl 16762
law 16775
subst 16774 16665 16725 16748 16776
subst 16771 16772 0 16773 16777
refl 16763
law 16779
subst 16770 16762 0 16778 16780
subst 16767 16768 51 16769 16781
subst 16766 16763 51 16782 16780
mp 16764 16765 16783
intro 16784
mp 16675 16761 16785
intro 16786
mp 16678 1831 16787
mp 16713 1831 8646
mp 16678 16789 16787
intro 16790
mp 16716 16788 16791
intro 16792
mp 16719 16720 16793
intro 16794
mp 16663 16664 16795
intro 16796
gen 16797
mp 302 16622 16798
intro 16799
mp 227 3901 1831
mp 3897 16801 3908
intro 16802
mp 192 6195 16803
intro 16804
gen 16805
mp 229 16800 16806
intro 16807
imp 2702 89
spec 209 5 11719
imp 914 456
spec 206 5 1831
spec 16811 1 16812
mp 200 16813 1831
mp 204 16810 16814
spec 14223 1 14224
subst 2702 1 5 1831 2715
mp 104 16816 16817
mp 108 1831 16818
intro 16819
mp 16809 16815 16820
intro 16821
gen 16822
gen 16823
mp 222 16808 16824
intro 16825
spec 3665 1 3666
spec 2748 5 16827
spec 7541 1 7542
mp 108 16829 1831
mp 187 16830 1831
mp 186 16828 16831
mp 204 16832 1831
mp 3655 3656 16833
intro 16834
dne 16835
intro 16836
intro 16837
gen 16838
gen 16839
mp 215 16826 16840
intro 16841
spec 840 1 1831
+ 425 5
= 16844 1
= 1 133
refl 135
law 16847
subst 16846 135 17 1831 16848
subst 3670 17 135 16849 3682
= 16844 128
+ 51 4816
+ 112 193
+ 127 6
= 1 16854
= 16854 1
+ 127 10096
= 16857 1
+ 51 4865
= 16859 223
spec 1986 1 1987
refl 4846
law 16862
subst 16860 113 4816 16861 16863
+ 127 223
+ 51 128
= 16865 16866
spec 10334 51 10335
spec 16867 1 16868
subst 16858 4846 16852 16864 16869
= 16854 128
refl 16853
law 16872
subst 16871 193 223 12499 16873
subst 16856 4845 16852 16870 16874
subst 16855 16853 16852 16875 16873
+ 1982 1
+ 4843 5
= 16878 1
+ 4843 1
= 16880 16866
spec 11888 112 11889
spec 16881 1 16882
subst 16879 4846 16852 16864 16883
= 16844 13
refl 335
law 16886
subst 16885 334 1982 2006 16887
subst 16845 16877 16852 16884 16888
subst 16845 16852 16853 16876 16889
subst 16851 193 5 6213 16890
subst 16845 135 17 16850 16891
mp 2601 16843 16892
intro 16893
mp 842 1831 16894
intro 16895
gen 16896
mp 196 6196 16897
intro 16898
dne 16899
mp 2604 1831 16900
intro 16901
= 112 113
subst 16903 0 1 3908 4540
subst 15718 25 5 1831 16904
mp 37 1831 16905
intro 16906
dne 16907
mp 2604 1831 16908
intro 16909
mp 192 16902 16910
intro 16911
dne 16912
mp 2604 1831 16913
intro 16914
gen 16915
mp 107 1831 16916
intro 16917
dne 16918
intro 16919
intro 16920
gen 16921
gen 16922
mp 211 16842 16923
intro 16924
= 8 168
imp 16926 89
all 16927
imp 16928 89
imp 490 16929
all 16930
imp 206 16931
all 16932
imp 97 89
imp 16934 1306
all 16935
ind 206
mp 97 1831 5603
intro 16938
dne 16939
intro 16940
gen 16941
mp 16936 16937 16942
= 25 334
imp 16944 89
all 16945
imp 16946 89
imp 2740 564
spec 16948 1 1831
mp 121 3473 1831
subst 2409 193 5 6213 16950
mp 2604 1831 16951
intro 16952
mp 914 16949 16953
mp 456 5945 16954
subst 6471 193 5 6213 16955
mp 16947 1831 16956
intro 16957
gen 16958
mp 196 6196 16959
intro 16960
dne 16961
mp 16929 1831 16962
intro 16963
spec 97 6 1831
subst 1263 0 1 3908 16965
mp 16929 1831 16966
intro 16967
mp 192 16964 16968
intro 16969
dne 16970
intro 16971
gen 16972
intro 16973
gen 16974
mp 16933 16943 16975
mp 207 16925 16976
intro 16977
= 193 0
imp 16979 89
= 6 193
imp 16981 89
all 16982
imp 16983 89
imp 16980 16984
imp 198 16985
all 16986
imp 307 89
= 0 193
imp 16989 89
all 16990
imp 16991 89
imp 16988 16992
ind 198
mp 307 1831 5606
intro 16995
dne 16996
intro 16997
mp 16993 16994 16998
= 193 193
spec 16982 1 1831
refl 193
law 17002
mp 17000 17001 17003
intro 17004
intro 17005
intro 17006
gen 17007
mp 16987 16999 17008
mp 199 16978 17009
intro 17010
mp 186 16828 1831
spec 110 1 1831
spec 109 5 17013
subst 1775 5 1 1831 4707
mp 2702 17014 17015
mp 204 17012 17016
mp 3655 3656 17017
intro 17018
intro 17019
gen 17020
gen 17021
mp 190 17011 17022
intro 17023
nz 1
law 17025
+ 5 193
= 17027 12456
+ 1 6
= 17029 12485
imp 17030 1254
+ 1 168
= 17032 13
= 168 5
imp 17033 17034
all 17035
spec 46 193 1831
spec 17036 0 17037
spec 17031 5 17038
+ 17 6
= 17040 1
= 1 4534
refl 12456
law 17043
subst 17042 12456 5 12460 17044
subst 12436 5 12456 17045 1831
+ 17 10096
= 17047 1
+ 17 223
= 17049 12445
spec 10178 51 10179
spec 17050 1 17051
subst 17048 11362 12433 12443 17052
= 17040 25
refl 17027
law 17055
subst 17054 193 223 12499 17056
subst 17041 11361 12433 17053 17057
subst 17041 12433 7 12475 17058
subst 17041 7 12456 17046 17059
mp 17028 17039 17060
mp 16979 17026 17061
mp 89 1831 17062
intro 17063
gen 17064
mp 179 1831 17065
intro 17066
dne 17067
intro 17068
gen 17069
mp 182 17024 17070
intro 17071
spec 14326 1 1831
+ 334 5
= 17074 193
= 1 135
refl 25
law 17077
subst 17076 25 5 1831 17078
subst 1775 5 25 17079 4707
= 17074 1
+ 51 42
s 25
s 135
= 1 17084
= 17084 1
+ 42 51
+ 5 112
+ 17088 51
= 17089 1
+ 1 4789
spec 11363 17 11365
+ 1 1949
+ 5 1781
= 17094 8
refl 17093
law 17096
subst 17095 1949 4789 4819 17097
+ 17088 1
= 17099 10176
spec 22 17 9882
spec 17100 51 17101
subst 17090 17093 17091 17098 17102
subst 17090 17091 17082 17092 17103
s 42
= 1 17089
+ 42 0
s 17107
+ 17088 0
s 17109
= 17110 193
add0 42
law 17112
refl 17108
law 17114
subst 17111 17107 42 17113 17115
addS 42 0
law 17117
subst 17090 17108 17105 17116 17118
refl 17087
law 17120
subst 17106 17087 17105 17119 17121
= 17084 193
spec 4817 1 4818
refl 17083
law 17125
subst 17123 25 42 17124 17126
subst 17086 17105 17087 17122 17127
subst 17086 17087 17082 17104 17128
subst 17085 17083 17082 17129 17126
+ 1982 5
= 17131 1
+ 51 135
= 17133 223
refl 12445
law 17135
subst 17134 25 42 17124 17136
= 16877 4846
spec 11888 17 11889
spec 17138 1 17139
subst 17132 12445 17082 17137 17140
= 17074 13
refl 169
law 17143
subst 17142 168 4789 4833 17144
subst 17081 12444 17082 17141 17145
subst 17081 17082 17083 17130 17146
subst 17075 25 5 17080 17147
mp 170 17073 17148
intro 17149
mp 14328 1831 17150
intro 17151
gen 17152
mp 107 1831 17153
intro 17154
dne 17155
intro 17156
gen 17157
gen 17158
mp 176 17072 17159
intro 17160
spec 130 1 1831
+ 113 5
= 17163 18
= 4866 113
= 4865 112
imp 17165 17166
= 8116 8
= 8115 5
imp 17168 17169
all 17170
spec 40 113 1831
spec 17171 17 17172
spec 17167 5 17173
+ 4865 17
= 17175 1
+ 1 17088
+ 133 5
= 1 17178
= 17178 1
+ 4784 5
= 17181 1
+ 5 4816
spec 32 112 10194
+ 17 4865
= 17185 25
refl 10176
law 17187
subst 17186 113 4816 16861 17188
+ 4784 1
+ 17 128
= 17190 17191
spec 9839 112 9840
spec 17192 1 17193
subst 17182 10176 17183 17189 17194
subst 17182 17183 17177 17184 17195
= 17178 13
spec 1986 5 1987
refl 159
law 17199
subst 17197 135 17088 17198 17200
subst 17180 17099 17177 17196 17201
subst 17179 159 17177 17202 17200
+ 4816 5
+ 5 127
+ 17205 17
= 17206 1
+ 1 135
+ 5 133
= 17209 8
refl 17208
law 17211
subst 17210 135 17088 17198 17212
+ 17205 1
= 17214 4849
spec 22 112 9882
spec 17215 5 17216
subst 17207 17208 17177 17213 17217
= 17175 42
refl 17163
law 17220
subst 17219 113 4816 16861 17221
subst 17176 17204 17177 17218 17222
subst 17176 17177 159 17203 17223
subst 17176 159 18 1831 17224
mp 17164 17174 17225
mp 114 17162 17226
intro 17227
mp 132 1831 17228
intro 17229
gen 17230
mp 162 1831 17231
intro 17232
dne 17233
intro 17234
gen 17235
gen 17236
gen 17237
mp 167 17161 17238
intro 17239
= 14726 146
imp 17241 89
all 17242
imp 17243 89
= 14738 1555
imp 17245 89
all 17246
imp 17247 89
+ 360 3930
+ 1555 17249
= 17250 146
spec 17246 17249 1831
+ 7039 64
+ 4632 17253
= 17254 800
= 1 9726
refl 1037
law 17257
subst 17256 1037 127 1831 17258
subst 2706 127 1037 17259 9276
* 9726 5
+ 7039 17261
+ 4632 17262
* 9726 1
= 17263 17264
= 1 4865
refl 113
law 17267
subst 17266 113 17 1831 17268
subst 3670 17 113 17269 3682
= 17263 1
+ 360 1219
+ 4546 17272
+ 64 17273
* 1037 113
* 9726 4865
= 1 17276
= 17276 1
+ 5 266
* 17279 4816
+ 17 400
* 17281 17205
= 17282 1
+ 64 360
+ 4546 1219
+ 17284 17285
+ 1307 7039
+ 693 6947
+ 17287 17288
= 17289 1
+ 360 17285
+ 64 17291
+ 7039 17288
+ 1307 17293
= 17294 10587
+ 7039 9809
+ 693 11873
= 17296 17297
spec 12907 4546 12908
spec 17298 1219 17299
refl 17292
law 17301
subst 17295 17291 17273 17300 17302
+ 17287 1
+ 1307 11873
= 17304 17305
spec 10697 360 10698
spec 17306 17285 17307
subst 17290 17292 17274 17303 17308
* 5 4816
* 266 4816
+ 17310 17311
* 17 17205
* 400 17205
+ 17313 17314
= 17315 1
+ 17284 17311
+ 17287 17314
= 17318 17304
= 17314 1
+ 3935 1555
+ 10399 4632
= 17322 1
+ 4546 1555
+ 693 4632
= 17325 9809
spec 10406 112 10407
refl 17324
law 17328
subst 17326 1555 1219 17327 17329
+ 1 4632
= 17322 17331
refl 17321
law 17333
subst 17332 3935 4546 10408 17334
subst 17323 17324 17285 17330 17335
* 400 8
+ 10399 10405
= 17337 17338
* 314 8
* 314 5
+ 17341 13051
= 17340 17342
all 17343
spec 74 266 1831
spec 17344 1 17345
spec 17339 112 17346
subst 17320 17321 17285 17336 17347
refl 17317
law 17349
subst 17319 17311 17285 17348 17350
+ 1 17314
= 17315 17352
= 17313 1
+ 59 360
+ 69 7039
= 17356 12744
refl 17355
law 17358
subst 17357 59 64 11933 17359
spec 9950 1 9951
spec 72 112 17361
subst 17354 17355 17284 17360 17362
refl 17312
law 17364
subst 17353 17310 17284 17363 17365
subst 17316 17317 17286 17351 17366
* 17281 1
+ 70 10405
= 17368 17369
* 135 1
+ 884 59
= 17371 17372
all 17373
spec 80 5 1831
spec 17374 266 17375
spec 17370 4816 17376
subst 17283 17312 17286 17367 17377
subst 17283 17286 17274 17309 17378
* 17279 113
* 17281 4865
= 17381 17368
refl 17380
law 17383
subst 17382 113 4816 16861 17384
* 1 4865
= 17276 17386
spec 10041 5 10042
refl 17275
law 17389
subst 17387 1037 17279 17388 17390
subst 17278 17380 17280 17385 17391
subst 17278 17280 17274 17379 17392
subst 17277 17275 17274 17393 17390
+ 4546 360
+ 64 17395
+ 1219 17396
+ 693 7039
+ 1307 17398
+ 6947 17399
= 17400 1
+ 1219 17395
+ 64 17402
+ 6947 17398
+ 1307 17404
= 17405 10587
= 17404 1
+ 1219 360
+ 4546 17408
+ 6947 7039
+ 693 17410
= 17411 9809
+ 6947 1
+ 1 6947
= 17413 17414
spec 15 1219 1831
spec 17415 360 17416
refl 17409
law 17418
subst 17412 17408 17272 17417 17419
+ 6947 9809
+ 693 17413
= 17421 17422
+ 6974 8
+ 6974 1
+ 5 17425
= 17424 17426
all 17427
spec 34 1219 1831
spec 17428 4546 17429
spec 17423 360 17430
subst 17407 17409 17273 17420 17431
refl 17403
law 17433
subst 17406 17402 17273 17432 17434
+ 6947 10587
+ 1307 17413
= 17436 17437
spec 17428 64 17429
spec 17438 17395 17439
subst 17401 17403 17274 17435 17440
* 1037 1
+ 360 17442
+ 1219 17443
+ 6947 17262
= 17445 17413
= 17262 1
+ 64 4546
+ 360 17448
+ 1307 693
+ 7039 17450
= 17451 1
+ 360 4546
+ 64 17453
+ 7039 693
+ 1307 17455
= 17456 10587
spec 12745 4546 12746
refl 17454
law 17459
subst 17457 17453 17395 17458 17460
+ 7039 10587
= 17462 17305
spec 12907 64 12908
spec 17463 4546 17464
subst 17452 17454 17396 17461 17465
= 17262 11873
= 17261 1
* 17279 1
* 17281 5
= 17470 1
+ 59 3935
+ 69 10399
= 17473 1
+ 64 3935
+ 1307 10399
= 17476 10587
refl 17475
law 17478
subst 17477 3935 4546 10408 17479
= 17473 10412
refl 17472
law 17482
subst 17481 59 64 11933 17483
subst 17474 17475 17448 17480 17484
spec 17370 1 17376
subst 17471 17472 17448 17485 17486
= 17261 64
refl 17442
law 17489
subst 17488 1037 17279 17388 17490
subst 17468 17469 17448 17487 17491
refl 17443
law 17493
subst 17467 17442 17448 17492 17494
subst 17447 17449 17396 17466 17495
refl 17444
law 17497
subst 17446 17443 17396 17496 17498
+ 1 17262
= 17263 17500
+ 1555 17443
refl 17502
law 17503
subst 17501 1555 1219 17327 17504
subst 17271 17444 17397 17499 17505
subst 17271 17397 17274 17441 17506
subst 17271 17274 17275 17394 17507
subst 17265 113 17 17270 17508
subst 17255 1037 127 17260 17509
mp 17251 17252 17510
intro 17511
mp 17248 1831 17512
intro 17513
gen 17514
mp 116 1831 17515
intro 17516
dne 17517
mp 17244 1831 17518
intro 17519
gen 17520
mp 131 1831 17521
intro 17522
dne 17523
intro 17524
intro 17525
gen 17526
gen 17527
gen 17528
gen 17529
mp 158 17240 17530
intro 17531
+ 4781 1
= 17533 133
imp 17534 89
all 17535
imp 17536 89
+ 1558 1
= 17538 4781
imp 17539 89
all 17540
imp 17541 89
+ 4781 8
= 17543 133
spec 17540 8 1831
+ 1558 18
= 17546 4816
+ 9726 1
= 17546 17548
= 17546 1
+ 5 4840
+ 1 17551
+ 1037 113
+ 9726 4865
= 1 17554
= 17554 1
+ 17279 4816
+ 17281 17205
= 17558 1
+ 1 4840
+ 5 17560
spec 32 4840 10194
+ 266 4816
+ 5 17563
+ 400 17205
+ 17 17565
= 17566 25
= 17565 1
+ 1 4781
+ 5 1558
= 17570 8
spec 10041 112 10042
refl 17569
law 17573
subst 17571 4781 4840 17572 17574
+ 314 8
+ 5 2099
= 17576 17577
all 17578
spec 34 266 1831
spec 17579 1 17580
spec 4808 112 17581
subst 17568 17569 17560 17575 17582
refl 17564
law 17584
subst 17567 17563 17560 17583 17585
+ 17281 1
+ 17 1704
= 17587 17588
spec 9839 266 9840
spec 17589 4816 17590
subst 17559 17564 17561 17586 17591
subst 17559 17561 17552 17562 17592
+ 17279 113
+ 17281 4865
= 17595 17587
refl 17594
law 17597
subst 17596 113 4816 16861 17598
+ 1 4865
= 17554 17600
refl 17553
law 17602
subst 17601 1037 17279 17388 17603
subst 17556 17594 17557 17599 17604
subst 17556 17557 17552 17593 17605
subst 17555 17553 17552 17606 17603
+ 4840 13
+ 127 400
+ 17609 9891
= 17610 1
+ 1 17279
+ 112 17612
+ 5 17281
+ 127 17614
= 17615 1
+ 112 17279
+ 1 17617
+ 127 17281
+ 5 17619
= 17620 8
+ 127 25
= 17622 17191
spec 10334 5 10335
spec 17623 266 17624
refl 17618
law 17626
subst 17621 17617 17551 17625 17627
spec 4850 17279 10342
subst 17616 17618 17552 17628 17629
+ 266 13
+ 112 17631
+ 400 9891
+ 127 17633
= 17634 128
= 17633 1
+ 1 1037
+ 5 9726
= 17638 8
refl 17637
law 17640
subst 17639 1037 17279 17388 17641
spec 4808 5 17581
subst 17636 17637 17612 17642 17643
refl 17632
law 17645
subst 17635 17631 17612 17644 17646
+ 17609 1
+ 127 1704
= 17648 17649
+ 1037 1
= 17651 10331
all 17652
spec 23 112 1831
spec 17653 266 17654
spec 17650 13 17655
subst 17611 17632 17613 17647 17656
subst 17611 17613 17552 17630 17657
+ 4840 8
+ 17609 18
= 17660 17648
refl 17659
law 17662
subst 17661 8 13 10136 17663
+ 1 18
= 17546 17665
refl 17543
law 17667
subst 17666 4781 4840 17572 17668
subst 17550 17659 17608 17664 17669
subst 17550 17608 17552 17658 17670
subst 17550 17552 17553 17607 17671
subst 17549 113 17 17270 17672
subst 17547 1037 127 17260 17673
mp 17544 17545 17674
intro 17675
mp 17542 1831 17676
intro 17677
gen 17678
mp 116 1831 17679
intro 17680
dne 17681
mp 17537 1831 17682
intro 17683
gen 17684
mp 131 1831 17685
intro 17686
dne 17687
intro 17688
intro 17689
gen 17690
gen 17691
gen 17692
gen 17693
mp 145 17532 17694
intro 17695
= 4848 17
spec 3475 8 1831
+ 266 18
= 17699 1
= 17699 13
= 1 8115
subst 17702 4865 112 1831 8237
subst 2703 112 4865 17703 5942
+ 1 17205
+ 8115 5
= 1 17706
= 17706 1
+ 8405 5
= 17709 1
+ 5 1985
spec 32 127 10194
+ 17 1037
= 17713 25
spec 4797 1 4798
refl 4849
law 17716
subst 17714 128 1985 17715 17717
+ 8405 1
+ 17 1380
= 17719 17720
spec 9839 127 9840
spec 17721 1 17722
subst 17710 4849 17711 17718 17723
subst 17710 17711 17705 17712 17724
= 17706 13
spec 4797 5 4798
refl 4866
law 17728
subst 17726 4865 17205 17727 17729
subst 17708 17214 17705 17725 17730
subst 17707 4866 17705 17731 17729
+ 127 13
+ 266 9891
= 17734 1
+ 5 8115
= 17736 8
refl 17600
law 17738
subst 17737 4865 17205 17727 17739
spec 4809 1 4810
spec 10333 5 17741
subst 17735 17600 17705 17740 17742
= 17699 1380
refl 4848
law 17745
subst 17744 8 13 10136 17746
subst 17700 17733 17705 17743 17747
subst 17700 17705 4866 17732 17748
subst 17701 4865 112 17704 17749
subst 17700 113 17 17270 17750
mp 17697 17698 17751
intro 17752
mp 3477 1831 17753
intro 17754
gen 17755
mp 116 1831 17756
intro 17757
dne 17758
mp 1956 1831 17759
intro 17760
gen 17761
mp 116 1831 17762
intro 17763
dne 17764
intro 17765
intro 17766
gen 17767
gen 17768
gen 17769
mp 126 17696 17770
intro 17771
= 12456 1
spec 106 0 1831
= 4534 1
subst 17775 5 1 1831 12460
mp 17773 17774 17776
intro 17777
intro 17778
gen 17779
gen 17780
mp 111 17772 17781
intro 17782
= 12480 193
spec 100 51 1831
= 1 6
subst 17786 193 223 12499 17003
subst 12484 223 193 17787 12482
mp 17784 17785 17788
intro 17789
gen 17790
mp 103 17783 17791
intro 17792
spec 95 1 1831
spec 3 1 1831
mp 3 17794 17795
intro 17796
gen 17797
mp 98 17793 17798
intro 17799
= 12485 1
spec 90 0 1831
mp 17801 17802 12489
intro 17803
gen 17804
mp 93 17800 17805
intro 17806
* 69 193
* 5 193
* 17 17809
= 17808 17810
imp 84 17811
all 17812
* 59 0
* 1 0
* 5 17815
= 17814 17816
ind 84
* 69 0
= 17819 1
* 5 0
= 5620 70
= 1 17821
mul0 1
law 17824
refl 17815
law 17826
subst 17823 17815 0 17825 17827
refl 17821
law 17829
subst 17822 0 17815 17828 17830
= 1 5620
mul0 5
law 17833
subst 17832 17821 0 17834 17830
subst 3897 17821 17816 17831 17835
mul0 59
law 17837
subst 17820 0 17816 17836 17838
mp 17817 17818 17839
* 934 6
= 17841 1
+ 82 69
* 934 5
+ 17844 934
= 17845 1
+ 83 69
+ 13159 934
= 17848 1
+ 59 5
* 17 17850
+ 69 17
* 112 17852
= 17853 884
* 17 6
= 1 17855
mulS 5 1
law 17857
refl 17809
law 17859
subst 17856 17809 17850 17858 17860
refl 17851
law 17862
subst 17854 17850 17809 17861 17863
= 1 17853
+ 69 1
* 112 17866
+ 13159 884
= 17867 17868
spec 10763 59 10764
spec 17869 5 17870
subst 17865 17851 17847 17871 17863
subst 17849 17851 17810 17864 17872
= 17845 12238
refl 17843
law 17875
subst 17874 82 83 1831 17876
subst 17846 17847 17810 17873 17877
mulS 69 1
law 17879
subst 17842 17843 17810 17878 17880
intro 17881
gen 17882
mp 17813 17840 17883
gen 17884
gen 17885
mp 87 17807 17886
intro 17887
+ 112 17
* 17889 5
= 17890 1
* 1 18
* 5 17889
= 17893 1
+ 5490 64
+ 360 1307
= 17896 1
+ 70 64
+ 148 1307
= 17899 5567
spec 66 1 1831
spec 65 5 17901
refl 17898
law 17903
subst 17900 64 59 17902 17904
+ 1 1307
= 17896 17906
spec 65 17 17901
refl 17895
law 17909
subst 17907 5490 70 17908 17910
subst 17897 17898 77 17905 17911
* 5 113
+ 360 59
= 17913 17914
spec 73 17 9986
spec 17915 5 17916
subst 17894 17895 77 17912 17917
* 17889 1
* 1 17889
= 17919 17920
spec 66 18 1831
spec 17921 1 17922
subst 17891 17892 77 17918 17923
gen 17924
gen 17925
gen 17926
mp 81 17888 17927
intro 17928
* 17 17027
* 17 193
+ 69 17931
= 17930 17932
imp 72 17933
all 17934
* 5 12485
+ 59 17821
= 17936 17937
ind 72
* 17 12456
= 17940 1
= 69 1
+ 59 0
+ 69 0
= 17944 17866
refl 17943
law 17946
subst 17945 0 17821 17835 17947
= 1 17944
add0 59
law 17950
subst 17949 17943 59 17951 17947
subst 17942 17943 17937 17948 17952
= 17940 70
refl 17936
law 17955
subst 17954 12485 1 12489 17956
subst 17941 59 17937 17953 17957
mp 17938 17939 17958
* 112 17040
= 17960 1
* 17 9
s 18
* 112 17963
= 17964 1
+ 68 17
* 112 18
+ 17967 112
= 17968 1
+ 71 17
+ 934 148
+ 17971 112
= 17972 1
+ 70 17
+ 69 17974
+ 148 112
+ 934 17976
+ 934 1
= 17977 17978
* 112 6
= 1 17980
mulS 17 1
law 17982
refl 17931
law 17984
subst 17981 17931 17974 17983 17985
refl 17975
law 17987
subst 17979 17974 17931 17986 17988
+ 17971 1
+ 934 5567
= 17990 17991
+ 4409 5
+ 17993 1
+ 4409 8
= 17994 17995
all 17996
spec 23 69 1831
spec 17997 70 17998
spec 17992 17 17999
subst 17973 17975 17932 17989 18000
= 17968 4816
refl 17966
law 18003
subst 18002 68 71 1831 18004
subst 17969 17970 17932 18001 18005
mulS 17 8
law 18007
subst 17965 17966 17932 18006 18008
= 17960 884
addS 5 1
law 18011
refl 17930
law 18013
subst 18010 17027 9 18012 18014
subst 17961 17962 17932 18009 18015
intro 18016
gen 18017
mp 17935 17959 18018
gen 18019
gen 18020
mp 75 17929 18021
intro 18022
= 17809 15393
imp 65 18024
all 18025
= 17815 48
ind 65
= 17821 1
* 0 5
= 1 18030
spec 49 1 1831
refl 48
law 18033
subst 18031 48 0 18032 18034
subst 18029 0 48 18035 17825
mp 18027 18028 18036
= 17855 1
= 17852 1
+ 64 5
* 6 17
= 1 18041
spec 62 1 1831
spec 61 5 18043
refl 15393
law 18045
subst 18042 15393 18040 18044 18046
= 17852 42
refl 17850
law 18049
subst 18048 59 64 1831 18050
subst 18039 18040 15393 18047 18051
subst 18038 17850 15393 18052 17858
intro 18053
gen 18054
mp 18026 18037 18055
gen 18056
mp 67 18023 18057
intro 18058
* 6 193
+ 17809 193
= 18060 18061
imp 61 18062
all 18063
+ 17815 0
= 15534 18065
ind 61
= 15538 1
+ 17821 0
= 1 18069
add0 17815
law 18071
refl 18065
law 18073
subst 18070 18065 17815 18072 18074
subst 3897 17815 18065 18075 17828
subst 18068 0 18065 18076 15542
mp 18066 18067 18077
* 168 6
= 18079 1
+ 12709 168
= 18081 1
+ 60 6
+ 69 5
+ 18084 168
= 18085 1
+ 60 5
s 18087
+ 18084 17
s 18089
= 18090 1
+ 17850 1
s 18092
+ 17852 5
s 18094
= 18095 1
+ 17850 193
+ 17852 6
= 18098 17029
refl 18097
law 18100
subst 18099 17850 17809 17861 18101
= 1 18098
addS 17850 1
law 18104
subst 18103 18097 18093 18105 18101
subst 18096 18097 18061 18102 18106
= 18090 193
+ 18084 1
+ 17866 5
= 18109 18110
+ 1020 1
+ 17978 5
= 18112 18113
all 18114
spec 29 59 1831
spec 18115 1 18116
spec 18111 5 18117
refl 18088
law 18119
subst 18108 18087 18092 18118 18120
subst 18091 18093 18061 18107 18121
addS 60 5
law 18123
subst 18086 18088 18061 18122 18124
= 18081 17032
subst 18126 58 60 1831 15658
subst 18082 18083 18061 18125 18127
mulS 6 1
law 18129
subst 18080 15656 18061 18128 18130
intro 18131
gen 18132
mp 18064 18078 18133
gen 18134
mp 63 18059 18135
intro 18136
* 51 193
= 18138 193
imp 56 18139
all 18140
* 51 0
= 18142 0
ind 56
mul0 51
law 18145
mp 18143 18144 18146
* 51 6
= 18148 1
+ 55 51
+ 232 51
= 18151 1
+ 55 0
s 18153
+ 232 0
s 18155
= 18156 1
subst 14496 55 1 1831 14498
= 18156 193
add0 55
law 18160
refl 18154
law 18162
subst 18159 18153 55 18161 18163
subst 18157 14489 193 18158 18164
addS 55 0
law 18166
subst 18152 18154 193 18165 18167
mulS 51 1
law 18169
subst 18149 18150 193 18168 18170
intro 18171
gen 18172
mp 18141 18147 18173
mp 57 18137 18174
intro 18175
= 9933 1
+ 17815 1
+ 17821 5
= 18179 1
= 18179 13
refl 18178
law 18182
subst 18181 17815 0 17825 18183
subst 18180 2 1 17795 18184
mulS 1 0
law 18186
subst 18177 18178 1 18185 18187
gen 18188
mp 54 18176 18189
intro 18190
* 0 193
= 18192 0
imp 49 18193
all 18194
* 0 0
= 18196 0
ind 49
mul0 0
law 18199
mp 18197 18198 18200
* 0 6
= 18202 1
+ 48 0
+ 18030 0
= 18205 1
add0 48
law 18207
subst 18206 48 0 1831 18208
mulS 0 1
law 18210
subst 18203 18204 0 18209 18211
intro 18212
gen 18213
mp 18195 18201 18214
mp 50 18191 18215
intro 18216
= 113 25
imp 18218 5356
= 128 8
= 127 5
imp 18220 18221
all 18222
spec 40 17 1831
spec 18223 5 18224
spec 18219 1 18225
= 135 1
= 17088 1
spec 14 5 12481
subst 18228 13 8 18229 1831
subst 18227 42 8 18230 17124
mp 36 18226 18231
intro 18232
gen 18233
gen 18234
gen 18235
mp 47 18217 18236
intro 18237
+ 17 193
= 18239 17027
imp 18240 37
imp 38 18241
all 18242
= 12456 12485
imp 18244 104
ind 38
subst 17775 12485 1 12489 1831
subst 1961 12456 1 18247 17045
intro 18248
mp 18245 18246 18249
= 17083 9
inj 25 8
law 18252
+ 112 6
= 18254 1
subst 18255 17027 9 18012 1831
= 1 18254
addS 17 1
law 18258
refl 18239
law 18260
subst 18257 18239 17083 18259 18261
subst 17086 18239 9 18256 18262
mp 18251 18253 18263
mp 36 1831 18264
intro 18265
intro 18266
gen 18267
mp 18243 18250 18268
gen 18269
gen 18270
mp 41 18238 18271
intro 18272
+ 112 18
= 18274 1
+ 17889 5
= 18276 1
+ 9891 1
+ 17 112
+ 18279 1
= 18280 10614
spec 9839 17 9840
spec 18281 1 18282
= 18276 13
spec 4817 5 4818
refl 19
law 18286
subst 18284 18 9891 18285 18287
subst 18277 18278 31 18283 18288
= 1 18276
+ 17889 1
= 18291 10613
spec 4868 5 4869
spec 18292 1 18293
subst 18290 19 20 18294 18287
subst 18275 19 31 18289 18295
gen 18296
gen 18297
gen 18298
mp 35 18273 18299
intro 18300
+ 17 13
+ 135 17
= 1 18303
spec 4868 1 4869
spec 9838 5 18305
refl 26
law 18307
subst 18304 26 18302 18306 18308
= 18274 113
refl 20
law 18311
subst 18310 8 13 10136 18312
subst 18275 18302 26 18309 18313
subst 18277 20 26 18314 18294
gen 18315
gen 18316
gen 18317
mp 30 18301 18318
intro 18319
+ 18 193
+ 17 17027
= 18321 18322
imp 21 18323
all 18324
+ 8 0
+ 5 12485
= 18326 18327
ind 21
+ 18 0
= 18330 1
= 18 25
= 1 12456
refl 12485
law 18334
subst 18333 12485 1 12489 18335
refl 8
law 18337
subst 18332 1 12485 18336 18338
add0 8
law 18340
subst 18331 8 18327 18339 18341
mp 18328 18329 18342
+ 17889 6
= 18344 1
s 19
s 18276
= 18347 1
s 20
s 18274
= 18350 1
+ 17 9
+ 112 17963
= 18353 113
= 1 17040
subst 18355 17027 9 18012 17056
refl 18352
law 18357
subst 18354 9 17027 18356 18358
= 1 18353
addS 17 8
law 18361
subst 18360 18352 18349 18362 18358
subst 18351 18352 18322 18359 18363
= 18347 193
refl 18346
law 18366
subst 18365 19 20 1831 18367
subst 18348 18349 18322 18364 18368
addS 18 1
law 18370
subst 18345 18346 18322 18369 18371
intro 18372
gen 18373
mp 18325 18343 18374
gen 18375
gen 18376
mp 24 18320 18377
intro 18378
= 17027 12428
imp 14 18380
all 18381
= 12485 2
ind 14
+ 0 5
= 1 18385
refl 2
law 18387
subst 18386 2 1 17795 18388
subst 17773 1 2 18389 12489
mp 18383 18384 18390
= 17963 1
s 13
= 1 12431
spec 11 1 1831
spec 10 5 18395
subst 18394 12428 18393 18396 12501
= 17963 193
refl 9
law 18399
subst 18398 8 13 1831 18400
subst 18392 18393 12428 18397 18401
subst 17041 9 12428 18402 18012
intro 18403
gen 18404
mp 18382 18391 18405
gen 18406
mp 16 18379 18407
intro 18408
+ 6 193
s 17027
= 18410 18411
imp 10 18412
all 18413
+ 193 0
= 18415 12486
ind 10
+ 6 0
= 18418 1
subst 16981 1 12485 18336 17003
add0 193
law 18421
subst 18419 193 12486 18420 18422
mp 18416 18417 18423
+ 168 6
= 18425 1
s 7
s 12434
= 18428 1
s 9
s 17963
= 18431 193
refl 18430
law 18433
subst 18432 9 17027 18356 18434
= 18428 193
refl 18427
law 18437
subst 18436 7 9 1831 18438
subst 18429 18430 18411 18435 18439
addS 6 1
law 18441
subst 18426 18427 18411 18440 18442
intro 18443
gen 18444
mp 18414 18424 18445
gen 18446
mp 12 18409 18447
intro 18448
+ 0 193
= 18450 193
imp 3 18451
all 18452
+ 0 0
= 18454 0
ind 3
add0 0
law 18457
mp 18455 18456 18458
+ 0 6
= 18460 1
s 2
s 18385
= 18463 193
refl 18462
law 18465
subst 18464 2 1 1831 18466
addS 0 1
law 18468
subst 18461 18462 193 18467 18469
intro 18470
gen 18471
mp 18453 18459 18472
mp 4 18449 18473"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → ((((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1)))))) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n2) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = n1))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n4 : Nat, (((n1 + n4) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n2) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, (((n1 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, ((((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0))) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (n1 + (Nat.succ 0))) → False)) → False) → (((∀ n6 : Nat, ((((n1 + (Nat.succ 0)) + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, ((((Nat.succ n2) + n4) = n3) → False)) → False)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3)))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n1)))))) ∧ ((∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n2)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))))))) → (n3 = n1))))) → (∀ n2 : Nat, (∀ n3 : Nat, ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n4 : Nat, ((n1 + n4) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n2) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n1)) ∧ (∃ n6 : Nat, ((n1 + n6) = (n5 * n0)))))))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, (((n1 + (Nat.succ 0)) + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = (n1 + (Nat.succ 0)))) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (n1 + (Nat.succ 0)))) ∧ (∃ n6 : Nat, (((n1 + (Nat.succ 0)) + n6) = (n5 * n0)))))))))))) → (∃ n4 : Nat, (((Nat.succ n2) + n4) = n3))))))))))) :=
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
