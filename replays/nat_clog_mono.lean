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
v n3
= 4 5
bot
imp 6 7
all 8
imp 9 7
+ 5 3
v n4
= 11 12
imp 13 7
all 14
imp 15 7
v n2
+ 17 3
v n1
= 18 19
imp 20 7
all 21
imp 22 7
v n6
+ 24 3
= 25 1
imp 26 7
all 27
imp 28 7
= 19 0
imp 29 30
+ 12 3
= 32 1
imp 33 7
all 34
imp 35 7
imp 36 30
= 4 24
imp 38 7
all 39
imp 40 7
= 4 12
imp 42 7
all 43
imp 44 7
s 19
= 46 5
* 1 19
s 48
= 4 49
imp 50 7
all 51
imp 52 7
* 3 49
+ 54 1
= 17 55
imp 56 7
all 57
imp 58 7
imp 59 7
imp 53 60
imp 61 7
s 17
+ 63 3
= 64 24
imp 65 7
all 66
imp 67 7
+ 46 3
* 63 5
s 70
= 69 71
imp 72 7
all 73
imp 74 7
* 3 71
+ 76 19
= 12 77
imp 78 7
all 79
imp 80 7
imp 81 7
imp 75 82
imp 83 7
v n12
* 19 85
s 86
+ 87 3
s 63
* 89 5
s 90
= 88 91
imp 92 7
all 93
imp 94 7
* 3 91
+ 96 86
= 12 97
imp 98 7
all 99
imp 100 7
imp 101 7
imp 95 102
imp 103 7
imp 84 104
imp 68 105
all 106
all 107
s 5
+ 109 3
s 12
* 111 19
s 112
= 110 113
imp 114 7
all 115
imp 116 7
* 3 113
+ 118 5
= 17 119
imp 120 7
all 121
imp 122 7
imp 123 7
imp 117 124
imp 125 7
imp 126 7
imp 108 127
imp 128 7
imp 129 7
imp 62 130
imp 131 7
imp 132 7
all 133
imp 134 7
imp 135 7
all 136
imp 137 7
= 69 24
imp 139 7
all 140
imp 141 7
v n8
* 19 143
= 25 144
imp 145 7
all 146
imp 147 7
imp 148 7
imp 142 149
imp 150 7
imp 151 7
imp 138 152
imp 153 7
imp 154 7
imp 47 155
imp 156 7
imp 157 7
all 158
imp 159 7
imp 160 7
all 161
imp 162 7
imp 45 163
imp 41 164
imp 165 7
imp 37 166
imp 167 7
imp 168 7
imp 31 169
imp 170 7
v n5
+ 172 3
= 173 1
imp 174 7
all 175
imp 176 7
= 3 0
imp 177 178
= 11 1
imp 180 7
all 181
imp 182 7
imp 183 178
= 4 172
imp 185 7
all 186
imp 187 7
= 46 17
v n11
* 19 190
s 191
+ 192 3
= 193 91
imp 194 7
all 195
imp 196 7
+ 96 191
= 12 198
imp 199 7
all 200
imp 201 7
imp 202 7
imp 197 203
imp 204 7
imp 84 205
imp 68 206
all 207
all 208
imp 209 127
imp 210 7
imp 211 7
imp 62 212
imp 213 7
imp 214 7
all 215
imp 216 7
imp 217 7
all 218
imp 219 7
= 69 172
imp 221 7
all 222
imp 223 7
v n7
* 19 225
= 173 226
imp 227 7
all 228
imp 229 7
imp 230 7
imp 224 231
imp 232 7
imp 233 7
imp 220 234
imp 235 7
imp 236 7
imp 189 237
imp 238 7
imp 239 7
all 240
imp 241 7
imp 242 7
all 243
imp 244 7
imp 10 245
imp 188 246
imp 247 7
imp 184 248
imp 249 7
imp 250 7
imp 179 251
imp 252 7
imp 253 23
imp 171 254
all 255
all 256
imp 23 257
imp 16 258
imp 10 259
all 260
all 261
all 262
all 263"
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
imp 1117 117
imp 1461 1740
imp 1731 1741
all 1742
all 1743
all 1744
all 1745
all 1746
imp 1461 1117
imp 117 1748
imp 1731 1749
imp 1667 1750
all 1751
all 1752
all 1753
all 1754
all 1755
imp 532 1529
imp 1757 89
imp 1758 89
imp 246 1759
imp 1760 89
imp 1761 89
all 1762
imp 1763 89
imp 1764 89
all 1765
imp 1766 89
imp 799 108
imp 1767 1768
all 1769
all 1770
all 1771
imp 108 1772
all 1773
all 1774
= 128 266
imp 1776 89
all 1777
imp 1778 89
imp 1661 398
= 6 112
= 1380 315
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
imp 1379 1786
imp 1787 89
imp 1788 89
imp 1699 1789
imp 1790 89
imp 1791 89
imp 1781 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 388 1800
imp 1667 1801
imp 1802 89
imp 856 1803
imp 1804 89
imp 1805 89
imp 1780 1806
imp 1807 89
imp 505 191
imp 1447 1391
imp 1810 89
imp 1811 89
all 1812
imp 1813 89
imp 1814 89
all 1815
imp 1816 89
imp 388 1817
imp 497 1818
imp 1819 89
imp 397 1820
imp 1821 89
imp 1822 89
imp 1809 1823
imp 1824 89
imp 1825 108
imp 1808 1826
imp 1779 1827
imp 497 1828
all 1829
all 1830
all 1831
all 1832
all 1833
imp 1781 1715
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 497 1842
imp 1667 1843
imp 1844 89
imp 506 1845
imp 1846 89
imp 1847 89
imp 1780 1848
imp 1849 89
imp 1661 191
imp 1447 1792
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
imp 388 1859
imp 1667 1860
imp 1861 89
imp 397 1862
imp 1863 89
imp 1864 89
imp 1851 1865
imp 1866 89
imp 1867 108
imp 1850 1868
imp 132 1869
all 1870
all 1871
all 1872
all 1873
all 1874
= 1704 51
imp 1876 89
all 1877
imp 1878 89
imp 1879 191
= 231 400
imp 1881 89
all 1882
imp 1883 89
v n12
* 5 1885
s 1886
+ 1887 1
= 1888 272
imp 1889 89
all 1890
imp 1891 89
+ 277 1886
= 127 1893
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
imp 1892 1898
imp 1899 89
imp 265 1900
imp 404 1901
all 1902
all 1903
imp 1904 441
imp 1905 89
imp 1906 89
imp 246 1907
imp 1908 89
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
all 1913
imp 1914 89
= 7 314
imp 1916 89
all 1917
imp 1918 89
+ 314 1
= 1920 406
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
imp 1919 1925
imp 1926 89
imp 1927 89
imp 1915 1928
imp 1929 89
imp 1930 89
imp 1447 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
all 1937
imp 1938 89
imp 1667 1939
imp 1884 1940
imp 1941 89
imp 1851 1942
imp 1943 89
imp 1944 89
imp 1880 1945
imp 1946 89
imp 1947 89
all 1948
= 1920 51
imp 1950 89
all 1951
imp 1952 89
imp 1953 191
= 231 314
imp 1955 89
all 1956
imp 1957 89
v n13
* 5 1959
s 1960
+ 1961 1
= 1962 272
imp 1963 89
all 1964
imp 1965 89
+ 277 1960
= 127 1967
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
imp 1966 1972
imp 1973 89
imp 265 1974
imp 404 1975
all 1976
all 1977
imp 1978 441
imp 1979 89
imp 1980 89
imp 246 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1986 89
all 1987
imp 1988 89
= 128 514
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
imp 1465 1994
imp 1995 89
imp 1996 89
imp 1989 1997
imp 1998 89
imp 1999 89
imp 1447 2000
imp 2001 89
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 313 2008
imp 1958 2009
imp 2010 89
imp 1446 2011
imp 2012 89
imp 2013 89
imp 1954 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
hyp
spec 1496 127 2020
spec 2019 112 2021
= 128 17
imp 2023 89
all 2024
imp 2025 89
imp 108 1117
imp 2026 2027
= 1380 17
imp 2029 89
all 2030
imp 2031 89
= 1380 5
imp 2033 89
all 2034
imp 2035 89
imp 108 2036
imp 2032 2037
all 2038
spec 125 17 2020
spec 2039 1 2040
spec 2028 5 2041
imp 1953 507
= 1920 514
imp 2044 89
all 2045
imp 2046 89
imp 2047 89
imp 1919 2048
imp 2049 89
imp 2050 89
imp 1989 2051
imp 2052 89
imp 2053 89
imp 1668 2054
imp 2055 89
imp 2056 89
all 2057
imp 2058 89
imp 2059 89
all 2060
imp 2061 89
imp 1667 2062
imp 1958 2063
imp 2064 89
imp 1662 2065
imp 2066 89
imp 2067 89
imp 2043 2068
imp 2069 89
= 1704 314
imp 2071 89
all 2072
imp 2073 89
= 1920 405
imp 2075 89
all 2076
imp 2077 89
+ 405 1
= 2079 51
imp 2080 89
all 2081
imp 2082 89
= 112 0
imp 2083 2084
imp 1879 2084
= 231 405
imp 2087 89
all 2088
imp 2089 89
= 6 266
v n14
* 5 2092
s 2093
+ 2094 1
= 2095 272
imp 2096 89
all 2097
imp 2098 89
+ 277 2093
= 127 2100
imp 2101 89
all 2102
imp 2103 89
imp 2104 89
imp 2099 2105
imp 2106 89
imp 265 2107
imp 404 2108
all 2109
all 2110
imp 2111 441
imp 2112 89
imp 2113 89
imp 246 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
= 7 405
imp 2123 89
all 2124
imp 2125 89
= 2079 1346
imp 2127 89
all 2128
imp 2129 89
imp 2130 89
imp 2126 2131
imp 2132 89
imp 2133 89
imp 2122 2134
imp 2135 89
imp 2136 89
imp 2091 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 1884 2145
imp 2090 2146
imp 2147 89
imp 2086 2148
imp 2149 89
imp 2150 89
imp 2085 2151
imp 2152 89
= 2079 514
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
imp 2126 2158
imp 2159 89
imp 2160 89
imp 1989 2161
imp 2162 89
imp 2163 89
imp 1447 2164
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 1884 2172
imp 1958 2173
imp 2174 89
imp 1880 2175
imp 2176 89
imp 2177 89
imp 1954 2178
imp 2179 89
imp 2180 1117
imp 2153 2181
imp 2078 2182
imp 1958 2183
= 2079 513
imp 2185 89
all 2186
imp 2187 89
+ 513 1
= 2189 51
imp 2190 89
all 2191
imp 2192 89
imp 2193 398
imp 1953 398
= 231 513
imp 2196 89
all 2197
imp 2198 89
v n15
* 5 2200
s 2201
+ 2202 1
= 2203 272
imp 2204 89
all 2205
imp 2206 89
+ 277 2201
= 127 2208
imp 2209 89
all 2210
imp 2211 89
imp 2212 89
imp 2207 2213
imp 2214 89
imp 265 2215
imp 404 2216
all 2217
all 2218
imp 2219 441
imp 2220 89
imp 2221 89
imp 246 2222
imp 2223 89
imp 2224 89
all 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
= 7 513
imp 2231 89
all 2232
imp 2233 89
= 2189 1670
imp 2235 89
all 2236
imp 2237 89
imp 2238 89
imp 2234 2239
imp 2240 89
imp 2241 89
imp 2230 2242
imp 2243 89
imp 2244 89
imp 1781 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 2250 89
all 2251
imp 2252 89
imp 1958 2253
imp 2199 2254
imp 2255 89
imp 2195 2256
imp 2257 89
imp 2258 89
imp 2194 2259
imp 2260 89
imp 2083 191
= 2189 1346
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2234 2267
imp 2268 89
imp 2269 89
imp 2122 2270
imp 2271 89
imp 2272 89
imp 1447 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 1958 2281
imp 2090 2282
imp 2283 89
imp 1954 2284
imp 2285 89
imp 2286 89
imp 2262 2287
imp 2288 89
imp 2289 108
imp 2261 2290
imp 2188 2291
imp 2090 2292
all 2293
= 2189 1345
imp 2295 89
all 2296
imp 2297 89
+ 1345 1
= 2299 51
imp 2300 89
all 2301
imp 2302 89
imp 2303 398
= 231 1345
imp 2305 89
all 2306
imp 2307 89
v n16
* 5 2309
s 2310
+ 2311 1
= 2312 272
imp 2313 89
all 2314
imp 2315 89
+ 277 2310
= 127 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2316 2322
imp 2323 89
imp 265 2324
imp 404 2325
all 2326
all 2327
imp 2328 441
imp 2329 89
imp 2330 89
imp 246 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 89
all 2337
imp 2338 89
= 1380 1886
imp 2340 89
all 2341
imp 2342 89
imp 2343 89
imp 1379 2344
imp 2345 89
imp 2346 89
imp 2339 2347
imp 2348 89
imp 2349 89
imp 1781 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 388 2358
imp 2308 2359
imp 2360 89
imp 856 2361
imp 2362 89
imp 2363 89
imp 2304 2364
imp 2365 89
imp 2193 191
= 1380 1670
imp 2368 89
all 2369
imp 2370 89
imp 2371 89
imp 1379 2372
imp 2373 89
imp 2374 89
imp 2230 2375
imp 2376 89
imp 2377 89
imp 1447 2378
imp 2379 89
imp 2380 89
all 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 388 2386
imp 2199 2387
imp 2388 89
imp 397 2389
imp 2390 89
imp 2391 89
imp 2367 2392
imp 2393 89
imp 2394 108
imp 2366 2395
imp 2298 2396
imp 2199 2397
all 2398
all 2399
= 128 1669
imp 2401 89
all 2402
imp 2403 89
+ 1669 1
= 2405 51
imp 2406 89
all 2407
imp 2408 89
imp 2409 398
= 231 1669
imp 2411 89
all 2412
imp 2413 89
v n17
* 5 2415
s 2416
+ 2417 1
= 2418 272
imp 2419 89
all 2420
imp 2421 89
+ 277 2416
= 127 2423
imp 2424 89
all 2425
imp 2426 89
imp 2427 89
imp 2422 2428
imp 2429 89
imp 265 2430
imp 404 2431
all 2432
all 2433
imp 2434 441
imp 2435 89
imp 2436 89
imp 246 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2442 89
all 2443
imp 2444 89
= 1380 1960
imp 2446 89
all 2447
imp 2448 89
imp 2449 89
imp 1379 2450
imp 2451 89
imp 2452 89
imp 2445 2453
imp 2454 89
imp 2455 89
imp 1781 2456
imp 2457 89
imp 2458 89
all 2459
imp 2460 89
imp 2461 89
all 2462
imp 2463 89
imp 388 2464
imp 2414 2465
imp 2466 89
imp 856 2467
imp 2468 89
imp 2469 89
imp 2410 2470
imp 2471 89
imp 2472 1826
imp 2404 2473
imp 497 2474
all 2475
all 2476
all 2477
spec 1833 400 2020
spec 2478 266 2479
spec 2400 127 2480
spec 2294 17 2481
spec 2184 1 2482
mp 1884 2483 2020
mp 2074 2484 2020
mp 2070 2485 2020
mp 1947 2486 2020
mp 121 2042 2487
imp 1879 398
= 1704 406
imp 2490 89
all 2491
imp 2492 89
imp 2493 89
imp 1703 2494
imp 2495 89
imp 2496 89
imp 1915 2497
imp 2498 89
imp 2499 89
imp 1781 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 497 2508
imp 1884 2509
imp 2510 89
imp 506 2511
imp 2512 89
imp 2513 89
imp 2489 2514
imp 2515 89
= 1380 127
imp 2517 89
all 2518
imp 2519 89
= 1704 266
imp 2521 89
all 2522
imp 2523 89
imp 1781 2164
imp 2525 89
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
all 2530
imp 2531 89
imp 1884 2532
imp 1958 2533
imp 2534 89
imp 2489 2535
imp 2536 89
imp 2537 89
imp 2195 2538
imp 2539 89
imp 1447 2054
imp 2541 89
imp 2542 89
all 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 1667 2548
imp 1958 2549
imp 2550 89
imp 1851 2551
imp 2552 89
imp 2553 89
imp 1954 2554
imp 2555 89
imp 2556 108
imp 2540 2557
imp 2524 2558
= 1920 400
imp 2560 89
all 2561
imp 2562 89
imp 2083 398
imp 1781 2273
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 1958 2572
imp 2090 2573
imp 2574 89
imp 2195 2575
imp 2576 89
imp 2577 89
imp 2564 2578
imp 2579 89
imp 1447 2137
imp 2581 89
imp 2582 89
all 2583
imp 2584 89
imp 2585 89
all 2586
imp 2587 89
imp 1884 2588
imp 2090 2589
imp 2590 89
imp 1880 2591
imp 2592 89
imp 2593 89
imp 2262 2594
imp 2595 89
imp 2596 108
imp 2580 2597
imp 2563 2598
all 2599
= 2079 112
imp 2601 89
all 2602
imp 2603 89
= 7 1345
imp 2605 89
all 2606
imp 2607 89
= 2299 1670
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2608 2613
imp 2614 89
imp 2615 89
imp 2230 2616
imp 2617 89
imp 2618 89
imp 1781 2619
imp 2620 89
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
all 2625
imp 2626 89
imp 2090 2627
imp 2199 2628
imp 2629 89
imp 2564 2630
imp 2631 89
imp 2632 89
imp 2194 2633
imp 2634 89
imp 2635 2395
imp 2604 2636
all 2637
all 2638
= 1704 1886
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
imp 1703 2644
imp 2645 89
imp 2646 89
imp 2339 2647
imp 2648 89
imp 2649 89
imp 1781 2650
imp 2651 89
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 497 2658
imp 2308 2659
imp 2660 89
imp 506 2661
imp 2662 89
imp 2663 89
imp 2304 2664
imp 2665 89
imp 2303 191
imp 1447 2350
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 388 2675
imp 2308 2676
imp 2677 89
imp 397 2678
imp 2679 89
imp 2680 89
imp 2667 2681
imp 2682 89
imp 2683 108
imp 2666 2684
imp 132 2685
all 2686
all 2687
all 2688
spec 1874 266 2020
spec 2689 127 2690
spec 2639 112 2691
spec 2600 1 2692
spec 2559 5 2693
mp 2520 2694 2020
mp 1947 2695 2020
mp 2516 2696 2020
mp 204 2488 2697
mp 117 2020 2698
intro 2699
gen 2700
mp 1949 2022 2701
intro 2702
dne 2703
intro 2704
intro 2705
gen 2706
gen 2707
intro 2708
intro 2709
intro 2710
gen 2711
gen 2712
gen 2713
gen 2714
intro 2715
imp 1661 89
imp 1375 89
all 2718
imp 1699 89
all 2720
imp 2721 89
spec 1501 127 2020
spec 2722 1 2723
imp 1879 507
imp 1668 1931
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
imp 1667 2733
imp 1884 2734
imp 2735 89
imp 1662 2736
imp 2737 89
imp 2738 89
imp 2725 2739
imp 2740 89
imp 1953 2084
imp 2091 2164
imp 2743 89
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 1884 2750
imp 1958 2751
imp 2752 89
imp 2086 2753
imp 2754 89
imp 2755 89
imp 2742 2756
imp 2757 89
imp 512 1685
all 2759
all 2760
imp 2761 549
imp 2762 89
imp 2763 89
imp 246 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2769 89
all 2770
imp 2771 89
= 1704 5
imp 2773 89
all 2774
imp 2775 89
imp 2776 132
imp 2772 2777
imp 2758 2778
= 127 0
imp 2083 2780
imp 1953 2780
= 6 400
imp 2783 2273
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 1958 2791
imp 2090 2792
imp 2793 89
imp 2782 2794
imp 2795 89
imp 2796 89
imp 2781 2797
imp 2798 89
= 1920 5
imp 2800 89
all 2801
imp 2802 89
imp 2803 2032
imp 1915 2804
imp 2799 2805
all 2806
imp 2193 507
imp 2083 507
imp 1668 2619
imp 2810 89
imp 2811 89
all 2812
imp 2813 89
imp 2814 89
all 2815
imp 2816 89
imp 2090 2817
imp 2199 2818
imp 2819 89
imp 2809 2820
imp 2821 89
imp 2822 89
imp 2808 2823
imp 2824 89
= 2079 5
imp 2826 89
all 2827
imp 2828 89
imp 2829 117
imp 1989 2830
imp 2825 2831
all 2832
all 2833
imp 2303 507
imp 1668 2650
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
imp 497 2843
imp 2308 2844
imp 2845 89
imp 1663 2846
imp 2847 89
imp 2848 89
imp 2835 2849
imp 2850 89
imp 2122 1740
imp 2851 2852
all 2853
all 2854
all 2855
spec 1746 266 2020
spec 2856 127 2857
spec 2834 17 2858
spec 2807 5 2859
spec 2779 1 2860
mp 2741 2861 2020
mp 1375 2862 2020
imp 2036 2776
imp 2524 2864
= 1920 17
imp 2866 89
all 2867
imp 2868 89
imp 108 2803
imp 2869 2870
all 2871
spec 125 127 2020
spec 2872 112 2873
spec 2865 1 2874
mp 2520 2875 2020
= 25 17
imp 2877 89
all 2878
imp 2879 89
= 113 112
imp 2881 89
all 2882
imp 2883 89
imp 2772 2036
imp 2884 2885
imp 2070 2886
imp 1958 2887
imp 1915 2776
imp 2026 2889
imp 2153 2890
imp 2090 2891
all 2892
imp 1668 2245
imp 2894 89
imp 2895 89
all 2896
imp 2897 89
imp 2898 89
all 2899
imp 2900 89
imp 1958 2901
imp 2199 2902
imp 2903 89
imp 2043 2904
imp 2905 89
imp 2906 89
imp 2808 2907
imp 2908 89
imp 1989 2803
imp 117 2910
imp 2909 2911
imp 2199 2912
all 2913
all 2914
imp 2122 1117
imp 117 2916
imp 2851 2917
imp 2308 2918
all 2919
all 2920
all 2921
spec 1755 266 2020
spec 2922 112 2923
spec 2915 5 2924
spec 2893 5 2925
spec 2888 1 2926
imp 1879 89
imp 2803 89
imp 2929 1919
spec 221 266 2020
spec 2930 51 2931
mp 2928 2932 2020
mp 1884 2927 2933
mp 2516 2934 2020
spec 92 5 2020
mp 2880 2935 2936
mp 1375 2937 2020
mp 1117 2876 2938
mp 2036 2863 2939
mp 117 2020 2940
intro 2941
gen 2942
mp 2719 2724 2943
intro 2944
dne 2945
mp 108 2020 2946
intro 2947
= 1 17
imp 1947 191
imp 1879 2950
imp 2016 191
imp 1953 2952
all 2953
spec 1656 127 2020
spec 2954 112 2955
spec 2951 5 2956
mp 1661 2957 2020
mp 1850 2958 2020
refl 5
law 2960
subst 2949 5 0 2959 2961
spec 97 1 2020
subst 204 0 5 2962 2963
mp 108 2020 2964
intro 2965
mp 2717 2948 2966
intro 2967
dne 2968
intro 2969
intro 2970
intro 2971
gen 2972
gen 2973
gen 2974
gen 2975
gen 2976
mp 1875 2716 2977
intro 2978
imp 512 1361
all 2980
all 2981
imp 2982 549
imp 2983 89
imp 2984 89
imp 246 2985
imp 2986 89
imp 2987 89
all 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
spec 2722 5 2723
imp 2761 1529
imp 2997 89
imp 2998 89
imp 246 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 1661 2084
imp 2091 2054
imp 3009 89
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
all 3014
imp 3015 89
imp 1667 3016
imp 1958 3017
imp 3018 89
imp 3008 3019
imp 3020 89
imp 3021 89
imp 2742 3022
imp 3023 89
imp 1879 2780
imp 2783 2137
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 1884 3033
imp 2090 3034
imp 3035 89
imp 3025 3036
imp 3037 89
imp 3038 89
imp 2781 3039
imp 3040 89
imp 1597 1901
all 3042
all 3043
= 335 1602
imp 3045 89
all 3046
imp 3047 89
+ 1607 112
= 17 3049
imp 3050 89
all 3051
imp 3052 89
imp 3053 89
imp 3048 3054
imp 3055 89
imp 3056 89
imp 3044 3057
imp 3058 89
imp 3059 89
imp 246 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
imp 2776 2520
imp 3068 3069
imp 3041 3070
= 266 0
imp 2193 3072
imp 1953 3072
= 6 314
imp 3075 2245
imp 3076 89
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
all 3081
imp 3082 89
imp 1958 3083
imp 2199 3084
imp 3085 89
imp 3074 3086
imp 3087 89
imp 3088 89
imp 3073 3089
imp 3090 89
= 1704 17
imp 3092 89
all 3093
imp 3094 89
imp 2803 3095
imp 1989 3096
imp 3091 3097
all 3098
= 2299 1886
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
imp 2608 3104
imp 3105 89
imp 3106 89
imp 2339 3107
imp 3108 89
imp 3109 89
imp 1668 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 2090 3118
imp 2308 3119
imp 3120 89
imp 2809 3121
imp 3122 89
imp 3123 89
imp 2835 3124
imp 3125 89
imp 2122 2830
imp 3126 3127
all 3128
all 3129
imp 2409 507
= 1704 1960
imp 3132 89
all 3133
imp 3134 89
imp 3135 89
imp 1703 3136
imp 3137 89
imp 3138 89
imp 2445 3139
imp 3140 89
imp 3141 89
imp 1668 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3147 89
all 3148
imp 3149 89
imp 497 3150
imp 2414 3151
imp 3152 89
imp 1663 3153
imp 3154 89
imp 3155 89
imp 3131 3156
imp 3157 89
imp 2230 1740
imp 3158 3159
all 3160
all 3161
all 3162
spec 1746 400 2020
spec 3163 127 3164
spec 3130 112 3165
spec 3099 17 3166
spec 3071 5 3167
mp 3024 3168 2020
mp 3007 3169 2020
imp 108 2776
imp 3095 3171
spec 2872 1 2873
spec 3172 5 3173
= 128 127
imp 3175 89
all 3176
imp 3177 89
imp 1597 1685
all 3179
all 3180
imp 3181 3057
imp 3182 89
imp 3183 89
imp 246 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 3192 2776
imp 3178 3193
imp 2758 3194
imp 1958 3195
imp 1915 2803
imp 2032 3197
imp 2799 3198
imp 2090 3199
all 3200
imp 1989 2829
imp 117 3202
imp 2825 3203
imp 2199 3204
all 3205
all 3206
spec 2922 127 2923
spec 3207 17 3208
spec 3201 17 3209
spec 3196 1 3210
mp 1884 3211 2020
mp 2741 3212 2020
spec 92 17 2020
mp 2884 3213 3214
mp 2993 3215 2020
mp 2036 3174 3216
imp 3181 1616
imp 3218 89
imp 3219 89
imp 246 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3068 108
imp 3228 3229
= 169 513
imp 3231 89
all 3232
imp 3233 89
imp 3234 1901
all 3235
all 3236
s 314
* 3238 5
s 3239
= 565 3240
imp 3241 89
all 3242
imp 3243 89
* 1 3240
+ 3245 127
= 17 3246
imp 3247 89
all 3248
imp 3249 89
imp 3250 89
imp 3244 3251
imp 3252 89
imp 3253 89
imp 3237 3254
imp 3255 89
imp 3256 89
imp 246 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 3262 89
all 3263
imp 3264 89
imp 3234 1975
all 3266
all 3267
= 335 3240
imp 3269 89
all 3270
imp 3271 89
+ 3245 112
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3272 3278
imp 3279 89
imp 3280 89
imp 3268 3281
imp 3282 89
imp 3283 89
imp 246 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 108
imp 3265 3293
all 3294
imp 512 1975
all 3296
all 3297
imp 3298 1529
imp 3299 89
imp 3300 89
imp 246 3301
imp 3302 89
imp 3303 89
all 3304
imp 3305 89
imp 3306 89
all 3307
imp 3308 89
imp 512 2108
all 3310
all 3311
imp 3312 549
imp 3313 89
imp 3314 89
imp 246 3315
imp 3316 89
imp 3317 89
all 3318
imp 3319 89
imp 3320 89
all 3321
imp 3322 89
imp 3323 108
imp 3309 3324
all 3325
all 3326
imp 3312 1529
imp 3328 89
imp 3329 89
imp 246 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 3338 1768
all 3339
all 3340
all 3341
imp 2803 3342
spec 1774 266 2020
spec 3343 400 3344
mp 2074 3345 2020
spec 3327 17 3346
spec 3295 1 3347
spec 3230 5 3348
mp 2993 3349 2020
mp 3007 3350 2020
mp 204 3217 3351
mp 2032 3170 3352
mp 132 2020 3353
intro 3354
gen 3355
mp 2995 2996 3356
intro 3357
dne 3358
mp 117 2020 3359
intro 3360
gen 3361
mp 2719 2724 3362
intro 3363
dne 3364
intro 3365
intro 3366
intro 3367
intro 3368
gen 3369
gen 3370
gen 3371
gen 3372
gen 3373
mp 1834 2979 3374
intro 3375
= 169 3238
imp 3377 89
all 3378
imp 3379 89
imp 3380 529
all 3381
all 3382
s 533
* 3384 5
s 3385
= 565 3386
imp 3387 89
all 3388
imp 3389 89
* 1 3386
+ 3391 127
= 17 3392
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
imp 3390 3397
imp 3398 89
imp 3399 89
imp 3383 3400
imp 3401 89
imp 3402 89
imp 246 3403
imp 3404 89
imp 3405 89
all 3406
imp 3407 89
imp 3408 89
all 3409
imp 3410 89
imp 3380 421
all 3412
all 3413
= 335 3386
imp 3415 89
all 3416
imp 3417 89
+ 3391 112
= 17 3419
imp 3420 89
all 3421
imp 3422 89
imp 3423 89
imp 3418 3424
imp 3425 89
imp 3426 89
imp 3414 3427
imp 3428 89
imp 3429 89
imp 246 3430
imp 3431 89
imp 3432 89
all 3433
imp 3434 89
imp 3435 89
all 3436
imp 3437 89
imp 3438 108
imp 3411 3439
all 3440
all 3441
imp 1771 3442
all 3443
imp 250 421
all 3445
all 3446
= 565 233
imp 3448 89
all 3449
imp 3450 89
+ 238 127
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
imp 246 3463
imp 3464 89
imp 3465 89
all 3466
imp 3467 89
imp 3468 89
all 3469
imp 3470 89
imp 359 108
imp 3471 3472
all 3473
all 3474
ind 1771
= 17 1
imp 3477 121
spec 110 5 2020
spec 3478 1 3479
= 1 5
imp 250 529
all 3482
all 3483
imp 3484 348
imp 3485 89
imp 3486 89
imp 246 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
imp 3492 89
all 3493
imp 3494 89
imp 3495 723
spec 725 112 2020
spec 3496 5 3497
mp 3471 3498 2020
subst 2949 5 51 3499 2961
= 51 1
imp 3447 348
imp 3502 89
imp 3503 89
imp 246 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 723
spec 725 17 2020
spec 3513 1 3514
mp 359 3515 2020
refl 1
law 3517
subst 3481 1 51 3516 3518
refl 51
law 3520
subst 3501 51 1 3519 3521
subst 3481 51 5 3500 3522
mp 104 3480 3523
intro 3524
intro 3525
gen 3526
gen 3527
mp 3475 3476 3528
imp 1597 1361
all 3530
all 3531
imp 3532 3057
imp 3533 89
imp 3534 89
imp 246 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
* 1 266
= 17 3544
imp 3545 89
imp 3543 3546
imp 3547 89
imp 3548 89
all 3549
s 405
= 169 3551
imp 3552 89
all 3553
imp 3554 89
imp 3555 1361
all 3556
all 3557
s 750
* 3559 5
s 3560
= 335 3561
imp 3562 89
all 3563
imp 3564 89
* 1 3561
+ 3566 112
= 17 3567
imp 3568 89
all 3569
imp 3570 89
imp 3571 89
imp 3565 3572
imp 3573 89
imp 3574 89
imp 3558 3575
imp 3576 89
imp 3577 89
imp 246 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
imp 3234 1685
all 3587
all 3588
imp 3589 3281
imp 3590 89
imp 3591 89
imp 246 3592
imp 3593 89
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
all 3598
imp 3599 89
* 1 400
= 5 3601
imp 3602 89
imp 3600 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3586 3608
imp 754 1685
all 3610
all 3611
imp 3612 774
imp 3613 89
imp 3614 89
imp 246 3615
imp 3616 89
imp 3617 89
all 3618
imp 3619 89
imp 3620 89
all 3621
imp 3622 89
imp 512 1901
all 3624
all 3625
imp 3626 549
imp 3627 89
imp 3628 89
imp 246 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
* 1 314
= 5 3638
imp 3639 89
imp 3637 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3623 3645
all 3646
spec 810 127 2020
spec 3647 17 3648
spec 3609 5 3649
mp 3411 3650 2020
imp 3234 1361
all 3652
all 3653
imp 3654 3281
imp 3655 89
imp 3656 89
imp 246 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
imp 3662 89
all 3663
imp 3664 89
imp 3665 3546
imp 3666 89
imp 3667 89
all 3668
imp 3555 529
all 3670
all 3671
= 565 3561
imp 3673 89
all 3674
imp 3675 89
+ 3566 127
= 17 3677
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
imp 3676 3682
imp 3683 89
imp 3684 89
imp 3672 3685
imp 3686 89
imp 3687 89
imp 246 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
s 513
= 169 3697
imp 3698 89
all 3699
imp 3700 89
imp 3701 1361
all 3702
all 3703
s 3238
* 3705 5
s 3706
= 335 3707
imp 3708 89
all 3709
imp 3710 89
* 1 3707
+ 3712 112
= 17 3713
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
imp 3711 3718
imp 3719 89
imp 3720 89
imp 3704 3721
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
= 169 1345
imp 3733 89
all 3734
imp 3735 89
imp 3736 1685
all 3737
all 3738
* 3551 5
s 3740
= 335 3741
imp 3742 89
all 3743
imp 3744 89
* 1 3741
+ 3746 112
= 17 3747
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
imp 3745 3752
imp 3753 89
imp 3754 89
imp 3739 3755
imp 3756 89
imp 3757 89
imp 246 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 3603
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
imp 3732 3771
spec 3647 112 3648
spec 3772 5 3773
mp 3696 3774 2020
* 17 314
+ 3776 1
= 3777 112
imp 3778 89
all 3779
imp 3780 89
= 128 3776
imp 3782 89
all 3783
imp 3784 89
* 112 405
= 1380 3786
imp 3787 89
all 3788
imp 3789 89
+ 3786 1
= 3791 5
imp 3792 89
all 3793
imp 3794 89
imp 3795 2036
imp 3790 3796
all 3172
spec 125 112 2020
spec 3798 693 3799
spec 3797 17 3800
= 112 693
= 127 1
imp 3803 2036
spec 110 112 2020
spec 3804 693 3805
mp 3802 3806 2020
mp 3785 3801 3807
+ 693 1
= 3809 112
imp 3810 89
all 3811
imp 3812 89
= 3777 693
imp 3814 89
all 3815
imp 3816 89
= 3791 3776
imp 3818 89
all 3819
imp 3820 89
= 3777 5
imp 3822 89
all 3823
imp 3824 89
imp 3825 3795
imp 3821 3826
* 127 513
+ 3828 1
= 3829 17
imp 3830 89
all 3831
imp 3832 89
= 3829 5
imp 3834 89
all 3835
imp 3836 89
imp 108 3837
imp 3833 3838
all 3839
spec 125 693 2020
spec 3840 3544 3841
spec 3827 17 3842
= 3791 69
imp 3844 89
all 3845
imp 3846 89
imp 2829 3847
imp 117 3848
= 1380 112
imp 3850 89
all 3851
imp 3852 89
* 266 17
+ 3854 1
= 3855 148
imp 3856 89
all 3857
imp 3858 89
imp 108 3859
imp 3853 3860
all 3861
all 3862
spec 157 5 2020
spec 3863 1 3864
spec 155 400 3865
spec 3849 266 3866
imp 3589 3254
imp 3868 89
imp 3869 89
imp 246 3870
imp 3871 89
imp 3872 89
all 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3736 1901
all 3879
all 3880
+ 533 1
= 3882 3741
imp 3883 89
all 3884
imp 3885 89
+ 3746 266
= 17 3887
imp 3888 89
all 3889
imp 3890 89
imp 3891 89
imp 3886 3892
imp 3893 89
imp 3894 89
imp 3881 3895
imp 3896 89
imp 3897 89
imp 246 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3766 121
imp 3906 3907
= 169 1669
imp 3909 89
all 3910
imp 3911 89
imp 3912 1975
all 3913
all 3914
* 3697 5
s 3916
= 565 3917
imp 3918 89
all 3919
imp 3920 89
* 1 3917
+ 3922 127
= 17 3923
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
imp 3921 3928
imp 3929 89
imp 3930 89
imp 3915 3931
imp 3932 89
imp 3933 89
imp 246 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 3912 1901
all 3943
all 3944
= 335 3917
imp 3946 89
all 3947
imp 3948 89
+ 3922 112
= 17 3950
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
imp 3949 3955
imp 3956 89
imp 3957 89
imp 3945 3958
imp 3959 89
imp 3960 89
imp 246 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 3966 89
all 3967
imp 3968 89
imp 3969 108
imp 3942 3970
all 3971
spec 3972 5 2020
spec 3908 1 3973
mp 3878 3974 2020
mp 3665 3975 2020
mp 108 3867 3976
mp 2563 3977 2020
mp 3817 3843 3978
= 3544 17
= 693 1
imp 3981 3825
spec 110 3544 2020
spec 3982 17 3983
= 1 112
refl 17
law 3986
subst 3985 17 3544 2020 3987
mp 3980 3984 3988
mp 3813 3979 3989
mp 3781 3808 3990
intro 3991
mp 3545 2020 2020
intro 3993
intro 3994
mp 3666 2020 3995
intro 3996
dne 3997
mp 3545 3992 3998
intro 3999
mp 3665 2020 2020
intro 4001
intro 4002
mp 3666 2020 4003
intro 4004
dne 4005
mp 3665 4000 4006
intro 4007
mp 3667 4008 2020
mp 132 2020 4009
intro 4010
gen 4011
mp 3669 3775 4012
intro 4013
dne 4014
intro 4015
mp 3547 2020 3995
intro 4017
dne 4018
mp 3545 4016 4019
intro 4020
mp 3543 2020 2020
intro 4022
intro 4023
mp 3547 2020 4024
intro 4025
dne 4026
mp 3543 4021 4027
intro 4028
mp 3548 4029 2020
mp 117 2020 4030
intro 4031
gen 4032
mp 3550 3651 4033
intro 4034
dne 4035
intro 4036
intro 4037
gen 4038
gen 4039
intro 4040
gen 4041
mp 3444 3529 4042
intro 4043
gen 4044
gen 4045
mp 1775 3376 4046
intro 4047
imp 505 89
imp 1947 1939
imp 1667 4050
imp 1884 4051
imp 2016 2008
imp 313 4053
imp 1958 4054
all 4055
spec 1507 127 2020
spec 4056 112 4057
spec 4052 17 4058
mp 1667 4059 2020
imp 2036 89
imp 4061 1379
spec 221 112 2020
spec 4062 51 4063
mp 4049 4064 2020
mp 497 4060 4065
mp 1731 4066 2020
= 1704 112
imp 4068 89
all 4069
imp 4070 89
+ 315 1
= 4072 112
imp 4073 89
all 4074
imp 4075 89
* 17 405
= 1920 4077
imp 4078 89
all 4079
imp 4080 89
+ 4077 1
= 4082 5
imp 4083 89
all 4084
imp 4085 89
imp 4086 2803
imp 4081 4087
= 2079 17
imp 4089 89
all 4090
imp 4091 89
imp 108 2829
imp 4092 4093
all 4094
spec 125 266 2020
spec 4095 3601 4096
spec 4088 17 4097
mp 1708 4098 2020
= 3882 1602
imp 4100 89
all 4101
imp 4102 89
+ 1607 266
= 17 4104
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
imp 4103 4109
imp 4110 89
imp 4111 89
imp 3181 4112
imp 4113 89
imp 4114 89
imp 246 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
* 112 513
s 4124
+ 4125 1
= 4126 760
imp 4127 89
all 4128
imp 4129 89
+ 765 4124
= 17 4131
imp 4132 89
all 4133
imp 4134 89
imp 4135 89
imp 4130 4136
imp 4137 89
imp 4138 89
imp 3612 4139
imp 4140 89
imp 4141 89
imp 246 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
= 169 127
imp 4151 89
all 4152
imp 4153 89
= 223 314
imp 4155 89
all 4156
imp 4157 89
= 223 405
imp 4159 89
all 4160
imp 4161 89
= 335 266
imp 4163 89
all 4164
imp 4165 89
imp 3380 1901
all 4167
all 4168
* 127 1345
s 4170
+ 4171 1
= 4172 3386
imp 4173 89
all 4174
imp 4175 89
+ 3391 4170
= 17 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
imp 4176 4182
imp 4183 89
imp 4184 89
imp 4169 4185
imp 4186 89
imp 4187 89
imp 246 4188
imp 4189 89
imp 4190 89
all 4191
imp 4192 89
imp 4193 89
all 4194
imp 4195 89
imp 3237 3281
imp 4197 89
imp 4198 89
imp 246 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
imp 4204 89
all 4205
imp 4206 89
imp 4207 4086
imp 4196 4208
imp 4166 4209
imp 4162 4210
= 223 513
imp 4212 89
all 4213
imp 4214 89
= 565 400
imp 4216 89
all 4217
imp 4218 89
imp 3555 1975
all 4220
all 4221
imp 4222 3685
imp 4223 89
imp 4224 89
imp 246 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 3736 1975
all 4234
all 4235
imp 4236 3755
imp 4237 89
imp 4238 89
imp 246 4239
imp 4240 89
imp 4241 89
all 4242
imp 4243 89
imp 4244 89
all 4245
imp 4246 89
imp 4247 108
imp 4233 4248
imp 4219 4249
imp 4215 4250
all 4251
= 223 1345
imp 4253 89
all 4254
imp 4255 89
= 3882 112
imp 4257 89
all 4258
imp 4259 89
imp 3701 2108
all 4261
all 4262
= 565 3707
imp 4264 89
all 4265
imp 4266 89
+ 3712 127
= 17 4268
imp 4269 89
all 4270
imp 4271 89
imp 4272 89
imp 4267 4273
imp 4274 89
imp 4275 89
imp 4263 4276
imp 4277 89
imp 4278 89
imp 246 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 4287 3324
imp 4260 4288
imp 4256 4289
all 4290
all 4291
= 223 1669
imp 4293 89
all 4294
imp 4295 89
imp 1597 2216
all 4297
all 4298
imp 4299 1616
imp 4300 89
imp 4301 89
imp 246 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 512 2216
all 4311
all 4312
imp 4313 549
imp 4314 89
imp 4315 89
imp 246 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 108
imp 4310 4325
imp 132 4326
imp 4296 4327
all 4328
all 4329
all 4330
spec 1647 400 2020
spec 4331 6 4332
spec 4292 112 4333
spec 4252 3601 4334
spec 4211 17 4335
= 223 230
imp 4337 89
all 4338
imp 4339 89
imp 1253 227
imp 4340 4341
imp 108 227
imp 392 4343
all 4344
spec 125 51 2020
spec 4345 230 4346
spec 4342 400 4347
spec 102 51 2020
mp 4340 4348 4349
mp 1958 4350 2020
mp 4158 4336 4351
= 8 266
imp 4353 89
all 4354
imp 4355 89
= 1 168
refl 6
law 4358
subst 4357 6 127 2020 4359
subst 4356 127 6 4360 2020
mp 4154 4352 4361
* 112 1345
s 4363
+ 4364 1
= 4365 3386
imp 4366 89
all 4367
imp 4368 89
+ 3391 4363
= 17 4370
imp 4371 89
all 4372
imp 4373 89
imp 4374 89
imp 4369 4375
imp 4376 89
imp 4377 89
imp 4169 4378
imp 4379 89
imp 4380 89
imp 246 4381
imp 4382 89
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
all 4387
imp 4388 89
imp 3637 4389
imp 754 1975
all 4391
all 4392
* 112 1669
s 4394
+ 4395 1
= 4396 760
imp 4397 89
all 4398
imp 4399 89
+ 765 4394
= 17 4401
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
imp 4400 4406
imp 4407 89
imp 4408 89
imp 4393 4409
imp 4410 89
imp 4411 89
imp 246 4412
imp 4413 89
imp 4414 89
all 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 1989 4420
all 4421
spec 1248 400 2020
spec 4422 5 4423
spec 4390 1 4424
mp 1699 4425 2020
mp 4150 4362 4426
mp 4123 4427 2020
mp 4076 4099 4428
intro 4429
mp 1708 2020 2020
intro 4431
intro 4432
mp 1710 2020 4433
intro 4434
dne 4435
mp 1708 4430 4436
intro 4437
mp 1703 2020 2020
intro 4439
intro 4440
mp 1710 2020 4441
intro 4442
dne 4443
mp 1703 4438 4444
intro 4445
mp 1711 2020 2020
intro 4447
intro 4448
mp 1713 2020 4449
intro 4450
dne 4451
mp 1711 4446 4452
intro 4453
mp 1699 2020 2020
intro 4455
intro 4456
mp 1713 2020 4457
intro 4458
dne 4459
mp 1699 4454 4460
intro 4461
mp 1714 2020 2020
intro 4463
intro 4464
mp 1716 2020 4465
intro 4466
dne 4467
mp 1714 4462 4468
intro 4469
mp 1668 2020 2020
intro 4471
intro 4472
mp 1716 2020 4473
intro 4474
dne 4475
mp 1668 4470 4476
intro 4477
mp 1717 4478 2020
mp 4071 2020 4479
intro 4480
gen 4481
mp 1719 2020 4482
intro 4483
dne 4484
mp 2032 2020 4485
intro 4486
gen 4487
mp 1722 4067 4488
intro 4489
dne 4490
mp 1117 2020 4491
intro 4492
imp 227 2036
imp 1661 4494
spec 3798 51 3799
spec 4495 1 4496
mp 505 4497 2020
imp 2993 227
imp 1699 227
all 4500
spec 837 127 2020
spec 4342 127 4347
mp 4340 4503 4349
mp 1667 4504 2020
mp 1639 4502 4505
spec 4501 5 4506
spec 4499 1 4507
mp 1461 4508 2020
mp 227 4498 4509
mp 1117 2020 4510
intro 4511
mp 4049 4493 4512
intro 4513
dne 4514
intro 4515
intro 4516
intro 4517
intro 4518
gen 4519
gen 4520
gen 4521
gen 4522
gen 4523
mp 1756 4048 4524
intro 4525
imp 1201 89
= 335 5
imp 4528 89
all 4529
imp 4530 89
imp 4531 89
imp 4532 456
spec 492 5 2020
spec 4533 17 4534
spec 181 1 2020
imp 2036 186
imp 1069 4537
= 335 17
imp 4539 89
all 4540
imp 4541 89
imp 108 4531
imp 4542 4543
all 4544
spec 125 193 2020
spec 4545 112 4546
spec 4538 1 4547
imp 2091 1931
imp 4549 89
imp 4550 89
all 4551
imp 4552 89
imp 4553 89
all 4554
imp 4555 89
imp 1667 4556
imp 1884 4557
imp 4558 89
imp 3008 4559
imp 4560 89
imp 4561 89
imp 2086 4562
imp 4563 89
= 335 127
imp 4565 89
all 4566
imp 4567 89
imp 2993 1379
imp 4568 4569
imp 4564 4570
imp 2783 2164
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 1884 4579
imp 1958 4580
imp 4581 89
imp 3025 4582
imp 4583 89
imp 4584 89
imp 2782 4585
imp 4586 89
imp 1699 1703
imp 1069 4588
imp 4587 4589
all 4590
imp 1668 2273
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
imp 4596 89
all 4597
imp 4598 89
imp 1958 4599
imp 2090 4600
imp 4601 89
imp 2043 4602
imp 4603 89
imp 4604 89
imp 2809 4605
imp 4606 89
imp 1915 1919
imp 1201 4608
imp 4607 4609
all 4610
all 4611
= 1704 1670
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
imp 1703 4617
imp 4618 89
imp 4619 89
imp 2230 4620
imp 4621 89
imp 4622 89
imp 1668 4623
imp 4624 89
imp 4625 89
all 4626
imp 4627 89
imp 4628 89
all 4629
imp 4630 89
imp 497 4631
imp 2199 4632
imp 4633 89
imp 1663 4634
imp 4635 89
imp 4636 89
imp 2808 4637
imp 4638 89
imp 1989 1465
imp 1201 4640
imp 4639 4641
all 4642
all 4643
all 4644
spec 1738 127 2020
spec 4645 112 4646
spec 4612 17 4647
spec 4591 5 4648
spec 4571 1 4649
mp 1731 4650 2020
mp 1201 4651 2020
mp 1461 4652 2020
mp 1465 4548 4653
mp 1117 4654 2020
mp 180 4536 4655
intro 4656
mp 4527 4535 4657
intro 4658
intro 4659
intro 4660
gen 4661
gen 4662
gen 4663
gen 4664
gen 4665
mp 1747 4526 4666
intro 4667
= 335 400
imp 4669 89
all 4670
imp 4671 89
= 335 6
imp 4673 89
all 4674
imp 4675 89
= 565 168
imp 4677 89
all 4678
imp 4679 89
= 565 5
imp 4681 89
all 4682
imp 4683 89
imp 186 4684
imp 4680 4685
= 3882 17
imp 4687 89
all 4688
imp 4689 89
= 3882 5
imp 4691 89
all 4692
imp 4693 89
imp 108 4694
imp 4690 4695
all 4696
spec 125 168 2020
spec 4697 193 4698
spec 4686 266 4699
= 565 6
imp 4701 89
all 4702
imp 4703 89
imp 1117 4704
spec 175 17 2020
spec 4705 1 4706
+ 750 1
= 4708 3240
imp 4709 89
all 4710
imp 4711 89
+ 3245 400
= 17 4713
imp 4714 89
all 4715
imp 4716 89
imp 4717 89
imp 4712 4718
imp 4719 89
imp 4720 89
imp 3237 4721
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
imp 3637 1117
imp 4732 4733
imp 3853 4734
imp 4162 4735
= 1704 127
imp 4737 89
all 4738
imp 4739 89
= 565 3741
imp 4741 89
all 4742
imp 4743 89
+ 3746 127
= 17 4745
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
imp 4744 4750
imp 4751 89
imp 4752 89
imp 4236 4753
imp 4754 89
imp 4755 89
imp 246 4756
imp 4757 89
imp 4758 89
all 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 1597 1975
all 4765
all 4766
imp 4767 3057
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
imp 4778 108
imp 4764 4779
imp 4740 4780
imp 4215 4781
all 4782
= 1920 112
imp 4784 89
all 4785
imp 4786 89
imp 3912 2108
all 4788
all 4789
imp 4790 3931
imp 4791 89
imp 4792 89
imp 246 4793
imp 4794 89
imp 4795 89
all 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 3324
imp 4787 4802
imp 4256 4803
all 4804
all 4805
spec 4331 112 4332
spec 4806 5 4807
spec 4783 17 4808
spec 4736 1 4809
mp 4158 4810 4351
= 3882 6
imp 4812 89
all 4813
imp 4814 89
imp 4815 2036
spec 898 112 2020
spec 4816 5 4817
subst 4694 127 6 4360 2020
mp 4680 4818 4819
mp 2026 4811 4820
mp 4123 4821 2020
mp 1699 4822 2020
mp 121 4707 4823
mp 4676 4700 4824
mp 1703 4825 2020
intro 4826
mp 1708 4827 4436
intro 4828
mp 1703 4829 4444
intro 4830
mp 1711 4831 4452
intro 4832
mp 1699 4833 4460
intro 4834
mp 1714 4835 4468
intro 4836
mp 1668 4837 4476
intro 4838
mp 1717 4839 2020
mp 4672 2020 4840
intro 4841
gen 4842
mp 1719 2020 4843
intro 4844
dne 4845
mp 1069 2020 4846
intro 4847
gen 4848
mp 1722 4067 4849
intro 4850
dne 4851
intro 4852
imp 2776 89
imp 4854 1703
spec 221 127 2020
spec 4855 51 4856
mp 2717 4857 2020
mp 1667 4853 4858
mp 1465 2020 4859
intro 4860
= 169 17
imp 4862 89
all 4863
imp 4864 89
spec 181 5 2020
imp 1117 4531
imp 4568 4867
= 565 17
imp 4869 89
all 4870
imp 4871 89
imp 108 4684
imp 4872 4873
all 4874
spec 125 6 2020
spec 4875 17 4876
spec 4868 5 4877
mp 1201 4878 2020
imp 1661 2950
imp 306 2952
all 4881
spec 1652 127 2020
spec 4882 112 4883
spec 4880 17 4884
mp 505 4885 2020
mp 1731 4886 2020
subst 3985 17 0 4887 3987
spec 97 5 2020
subst 456 0 17 4888 4889
mp 117 4879 4890
mp 4865 4866 4891
intro 4892
dne 4893
mp 1465 2020 4894
intro 4895
mp 4049 4861 4896
intro 4897
dne 4898
mp 1465 2020 4899
intro 4900
spec 2951 17 2956
mp 1661 4902 2020
mp 1731 4903 2020
subst 3985 17 0 4904 3987
subst 456 0 17 4905 4889
mp 117 4879 4906
mp 4865 4866 4907
intro 4908
dne 4909
mp 1465 2020 4910
intro 4911
mp 2717 4901 4912
intro 4913
dne 4914
intro 4915
intro 4916
intro 4917
gen 4918
gen 4919
gen 4920
gen 4921
gen 4922
mp 1739 4668 4923
intro 4924
mp 397 2020 2020
intro 4926
intro 4927
mp 1491 2020 4928
intro 4929
dne 4930
mp 396 4931 2020
intro 4932
intro 4933
gen 4934
gen 4935
gen 4936
mp 1657 4925 4937
intro 4938
mp 1489 2020 2020
intro 4940
intro 4941
mp 1491 2020 4942
intro 4943
dne 4944
mp 1446 2020 2020
intro 4946
intro 4947
mp 1488 4945 4948
intro 4949
dne 4950
mp 306 4951 2020
intro 4952
intro 4953
gen 4954
gen 4955
gen 4956
mp 1653 4939 4957
intro 4958
= 884 5
imp 4960 89
all 4961
imp 4962 89
imp 192 121
imp 4963 4964
spec 1515 5 2020
spec 4965 1 4966
= 3882 3240
imp 4968 89
all 4969
imp 4970 89
+ 3245 266
= 17 4972
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 4971 4977
imp 4978 89
imp 4979 89
imp 3654 4980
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
imp 3543 4963
imp 4991 4992
imp 2520 4993
imp 3739 4753
imp 4995 89
imp 4996 89
imp 246 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
imp 5002 89
all 5003
imp 5004 89
imp 3600 1512
imp 5005 5006
imp 2524 5007
all 5008
imp 3945 3931
imp 5010 89
imp 5011 89
imp 246 5012
imp 5013 89
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 3637 1512
imp 5020 5021
imp 4787 5022
all 5023
all 5024
imp 4767 1616
imp 5026 89
imp 5027 89
imp 246 5028
imp 5029 89
imp 5030 89
all 5031
imp 5032 89
imp 5033 89
all 5034
imp 5035 89
imp 3298 549
imp 5037 89
imp 5038 89
imp 246 5039
imp 5040 89
imp 5041 89
all 5042
imp 5043 89
imp 5044 89
all 5045
imp 5046 89
imp 5047 1512
imp 5036 5048
imp 132 5049
all 5050
all 5051
all 5052
spec 1634 127 2020
spec 5053 112 5054
spec 5025 17 5055
spec 5009 5 5056
spec 4994 1 5057
mp 132 5058 2020
mp 1627 5059 2020
mp 560 5060 2020
mp 1512 4967 5061
= 0 1
imp 5063 89
imp 227 5064
spec 189 0 2020
spec 5065 1 5066
imp 3543 227
mp 1639 4502 2020
spec 4501 17 5069
spec 5068 1 5070
mp 560 5071 2020
mp 227 5067 5072
subst 3481 1 0 2020 3518
mp 5063 5073 5074
intro 5075
mp 192 5062 5076
intro 5077
intro 5078
intro 5079
intro 5080
gen 5081
gen 5082
gen 5083
gen 5084
gen 5085
mp 1648 4959 5086
intro 5087
imp 1915 89
all 5089
imp 5090 89
spec 1501 266 2020
spec 5091 1 5092
* 127 1
= 5094 112
imp 5095 89
all 5096
imp 5097 89
* 266 1
= 5099 5
imp 5100 89
all 5101
imp 5102 89
imp 3589 4980
imp 5104 89
imp 5105 89
imp 246 5106
imp 5107 89
imp 5108 89
all 5109
imp 5110 89
imp 5111 89
all 5112
imp 5113 89
* 400 112
s 5115
+ 5116 1
= 5117 3240
imp 5118 89
all 5119
imp 5120 89
+ 3245 5115
= 17 5122
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
imp 5121 5127
imp 5128 89
imp 5129 89
imp 3589 5130
imp 5131 89
imp 5132 89
imp 246 5133
imp 5134 89
imp 5135 89
all 5136
imp 5137 89
imp 5138 89
all 5139
imp 5140 89
* 314 127
s 5142
+ 5143 1
= 5144 3741
imp 5145 89
all 5146
imp 5147 89
+ 3746 5142
= 17 5149
imp 5150 89
all 5151
imp 5152 89
imp 5153 89
imp 5148 5154
imp 5155 89
imp 5156 89
imp 3881 5157
imp 5158 89
imp 5159 89
imp 246 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
imp 5165 89
all 5166
imp 5167 89
imp 3881 3755
imp 5169 89
imp 5170 89
imp 246 5171
imp 5172 89
imp 5173 89
all 5174
imp 5175 89
imp 5176 89
all 5177
imp 5178 89
* 127 5
= 5180 1
imp 5179 5181
imp 5168 5182
imp 3915 3958
imp 5184 89
imp 5185 89
imp 246 5186
imp 5187 89
imp 5188 89
all 5189
imp 5190 89
imp 5191 89
all 5192
imp 5193 89
imp 5194 104
imp 3942 5195
all 5196
imp 3323 104
imp 3338 5198
all 5199
all 5200
spec 1545 400 2020
spec 5201 127 5202
spec 5197 884 5203
spec 5183 17 5204
imp 1069 1901
all 5206
all 5207
* 334 5
s 5209
= 5144 5210
imp 5211 89
all 5212
imp 5213 89
* 1 5210
+ 5215 5142
= 17 5216
imp 5217 89
all 5218
imp 5219 89
imp 5220 89
imp 5214 5221
imp 5222 89
imp 5223 89
imp 5208 5224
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
+ 1669 314
= 169 5236
imp 5237 89
all 5238
imp 5239 89
imp 5240 1901
all 5241
all 5242
* 314 112
s 5244
+ 5245 1
+ 513 266
s 5247
* 5248 5
s 5249
= 5246 5250
imp 5251 89
all 5252
imp 5253 89
* 1 5250
+ 5255 5244
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5254 5261
imp 5262 89
imp 5263 89
imp 5243 5264
imp 5265 89
imp 5266 89
imp 246 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
imp 3637 5275
+ 1885 400
= 169 5277
imp 5278 89
all 5279
imp 5280 89
imp 5281 1975
all 5282
all 5283
* 405 112
s 5285
+ 5286 1
+ 1345 127
s 5288
* 5289 5
s 5290
= 5287 5291
imp 5292 89
all 5293
imp 5294 89
* 1 5291
+ 5296 5285
= 17 5297
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 5295 5302
imp 5303 89
imp 5304 89
imp 5284 5305
imp 5306 89
imp 5307 89
imp 246 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
imp 5313 89
all 5314
imp 5315 89
imp 1989 5316
all 5317
= 4708 3741
imp 5319 89
all 5320
imp 5321 89
+ 3746 400
= 17 5323
imp 5324 89
all 5325
imp 5326 89
imp 5327 89
imp 5322 5328
imp 5329 89
imp 5330 89
imp 3739 5331
imp 5332 89
imp 5333 89
imp 246 5334
imp 5335 89
imp 5336 89
all 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
+ 1959 400
= 169 5343
imp 5344 89
all 5345
imp 5346 89
imp 5347 2108
all 5348
all 5349
+ 1669 127
s 5351
* 5352 5
s 5353
= 1557 5354
imp 5355 89
all 5356
imp 5357 89
* 1 5354
+ 5359 1555
= 17 5360
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
imp 5358 5365
imp 5366 89
imp 5367 89
imp 5350 5368
imp 5369 89
imp 5370 89
imp 246 5371
imp 5372 89
imp 5373 89
all 5374
imp 5375 89
imp 5376 89
all 5377
imp 5378 89
imp 2122 5379
all 5380
all 5381
imp 3969 5382
imp 1551 2216
all 5384
all 5385
imp 5386 1575
imp 5387 89
imp 5388 89
imp 246 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
imp 5394 89
all 5395
imp 5396 89
imp 2230 5397
all 5398
all 5399
imp 1989 5400
all 5401
spec 1592 400 2020
spec 5402 266 5403
spec 5383 112 5404
mp 5342 5405 2020
spec 5318 5 5406
spec 5276 1 5407
mp 1699 5408 2020
subst 5235 1037 127 2020 5409
mp 5141 5205 5410
mp 5114 5411 2020
= 884 884
= 5094 5180
imp 5414 89
spec 5415 1 2020
refl 884
law 5417
mp 5413 5416 5418
intro 5419
subst 5103 884 17 5412 5420
mp 5098 2020 5421
intro 5422
gen 5423
mp 2721 5093 5424
intro 5425
dne 5426
mp 888 2020 5427
intro 5428
gen 5429
mp 131 2020 5430
intro 5431
dne 5432
intro 5433
intro 5434
intro 5435
gen 5436
gen 5437
gen 5438
gen 5439
gen 5440
mp 1635 5088 5441
intro 5442
imp 754 529
all 5444
all 5445
imp 5446 774
imp 5447 89
imp 5448 89
imp 246 5449
imp 5450 89
imp 5451 89
all 5452
imp 5453 89
imp 5454 89
all 5455
imp 5456 89
+ 405 750
= 169 5458
imp 5459 89
all 5460
imp 5461 89
imp 5462 529
all 5463
all 5464
+ 400 425
s 5466
* 5467 5
s 5468
= 1557 5469
imp 5470 89
all 5471
imp 5472 89
* 1 5469
+ 5474 1555
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5473 5480
imp 5481 89
imp 5482 89
imp 5465 5483
imp 5484 89
imp 5485 89
imp 246 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 5457 5494
all 5495
imp 1588 5496
all 5497
+ 314 0
= 169 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 421
all 5504
all 5505
* 127 112
s 5507
+ 5508 1
+ 266 0
s 5510
* 5511 5
s 5512
= 5509 5513
imp 5514 89
all 5515
imp 5516 89
* 1 5513
+ 5518 5507
= 17 5519
imp 5520 89
all 5521
imp 5522 89
imp 5523 89
imp 5517 5524
imp 5525 89
imp 5526 89
imp 5506 5527
imp 5528 89
imp 5529 89
imp 246 5530
imp 5531 89
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
all 5536
imp 5537 89
imp 3512 5538
all 5539
ind 1588
+ 405 0
= 169 5542
imp 5543 89
all 5544
imp 5545 89
imp 5546 529
all 5547
all 5548
+ 400 0
s 5550
* 5551 5
s 5552
= 335 5553
imp 5554 89
all 5555
imp 5556 89
* 1 5553
+ 5558 112
= 17 5559
imp 5560 89
all 5561
imp 5562 89
imp 5563 89
imp 5557 5564
imp 5565 89
imp 5566 89
imp 5549 5567
imp 5568 89
imp 5569 89
imp 246 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
all 5576
imp 5577 89
= 1 69
= 70 17
spec 3496 1 3497
mp 3512 5581 2020
subst 3481 1 51 5582 3518
spec 53 5 2020
subst 5580 51 1 5583 5584
refl 59
law 5586
subst 5579 59 5 5585 5587
imp 1069 529
all 5589
all 5590
= 3882 5210
imp 5592 89
all 5593
imp 5594 89
+ 5215 266
= 17 5596
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
imp 5595 5601
imp 5602 89
imp 5603 89
imp 5591 5604
imp 5605 89
imp 5606 89
imp 246 5607
imp 5608 89
imp 5609 89
all 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
+ 17 0
+ 112 0
= 1 5617
add0 17
law 5619
refl 5616
law 5621
subst 5618 5616 17 5620 5622
subst 5615 17 5616 5623 2020
subst 5578 5 59 5588 5624
intro 5625
gen 5626
mp 5540 5541 5627
= 5 3544
imp 5629 89
imp 2993 5630
imp 5631 89
imp 5632 89
all 5633
imp 3380 1361
all 5635
all 5636
imp 5637 3427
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
imp 3192 3603
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5648 5653
spec 3647 5 3648
spec 5654 1 5655
mp 5457 5656 2020
+ 513 3238
= 169 5658
imp 5659 89
all 5660
imp 5661 89
imp 5662 1361
all 5663
all 5664
* 400 127
s 5666
+ 5667 1
+ 314 533
s 5669
* 5670 5
s 5671
= 5668 5672
imp 5673 89
all 5674
imp 5675 89
* 1 5672
+ 5677 5666
= 17 5678
imp 5679 89
all 5680
imp 5681 89
imp 5682 89
imp 5676 5683
imp 5684 89
imp 5685 89
imp 5665 5686
imp 5687 89
imp 5688 89
imp 246 5689
imp 5690 89
imp 5691 89
all 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
+ 1345 3551
= 169 5698
imp 5699 89
all 5700
imp 5701 89
imp 5702 1685
all 5703
all 5704
s 5458
* 5706 5
s 5707
= 335 5708
imp 5709 89
all 5710
imp 5711 89
* 1 5708
+ 5713 112
= 17 5714
imp 5715 89
all 5716
imp 5717 89
imp 5718 89
imp 5712 5719
imp 5720 89
imp 5721 89
imp 5705 5722
imp 5723 89
imp 5724 89
imp 246 5725
imp 5726 89
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
all 5731
imp 5732 89
* 884 266
* 5180 400
= 5735 1
* 112 3544
* 127 693
= 5738 5094
subst 2949 5 3544 2020 2961
refl 5737
law 5741
subst 5739 3544 5 5740 5742
* 1 1219
= 1 5738
= 5738 1
* 800 266
* 457 1
* 5 5094
= 5748 5749
spec 86 1 2020
spec 85 112 5751
spec 5750 266 5752
= 5735 3601
* 1 127
= 5094 5755
spec 66 112 2020
spec 5756 1 5757
refl 5734
law 5759
subst 5754 884 800 5758 5760
= 1 5735
* 5180 1
* 127 59
= 5763 5764
* 266 5
* 5766 1
* 266 59
= 5767 5768
all 5769
spec 86 112 2020
spec 5770 1 5771
spec 5765 266 5772
subst 5762 5734 5737 5773 5760
subst 5746 5734 5747 5761 5774
subst 5746 5747 5744 5753 5775
subst 5745 5737 5744 5776 5742
subst 5736 5747 5744 5753 5761
subst 5736 5744 5737 5777 5778
subst 5736 5737 148 5743 5779
imp 1069 1685
all 5781
all 5782
* 5142 513
s 5784
+ 5785 1
= 5786 5210
imp 5787 89
all 5788
imp 5789 89
+ 5215 5784
= 17 5791
imp 5792 89
all 5793
imp 5794 89
imp 5795 89
imp 5790 5796
imp 5797 89
imp 5798 89
imp 5783 5799
imp 5800 89
imp 5801 89
imp 246 5802
imp 5803 89
imp 5804 89
all 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
s 133
+ 127 168
+ 266 112
s 5813
= 5814 1
+ 17 127
+ 51 5816
+ 266 334
= 1 5818
= 5818 1
+ 51 17
+ 127 5821
+ 51 112
+ 266 5823
= 5824 1
+ 51 133
+ 51 5813
= 5827 223
+ 1 266
= 1380 5829
spec 15 127 2020
spec 5830 17 5831
refl 5826
law 5833
subst 5828 133 5816 5832 5834
+ 266 223
+ 51 1380
= 5836 5837
+ 400 8
+ 5 1704
= 5839 5840
all 5841
spec 34 127 2020
spec 5842 51 5843
spec 5838 17 5844
subst 5825 5826 5817 5835 5845
= 5818 1380
= 334 1
+ 17 51
+ 1 112
= 113 5850
spec 15 17 2020
spec 5851 51 5852
+ 112 51
= 1 5854
= 5854 1
s 5616
s 5617
= 5858 193
refl 5857
law 5860
subst 5859 5616 17 5620 5861
addS 17 0
law 5863
subst 5856 5857 168 5862 5864
refl 5849
law 5866
subst 5855 5849 168 5865 5867
subst 5848 5849 5821 5853 5868
refl 5812
law 5870
subst 5847 168 5821 5869 5871
subst 5820 5822 5817 5846 5872
subst 5819 5812 5817 5873 5871
+ 5816 51
+ 112 266
+ 5876 51
= 5877 1
+ 51 127
+ 17 5879
+ 112 223
+ 51 113
= 5881 5882
+ 127 8
+ 5 128
= 5884 5885
all 5886
spec 34 17 2020
spec 5887 51 5888
spec 5883 127 5889
+ 127 51
+ 17 5891
+ 266 51
+ 112 5893
= 5894 113
spec 5830 51 5831
refl 5892
law 5897
subst 5895 5891 5879 5896 5898
+ 5876 1
+ 112 1380
= 5900 5901
+ 127 5
+ 5903 1
= 5904 5884
all 5905
spec 23 17 2020
spec 5906 127 5907
spec 5902 51 5908
subst 5878 5892 5880 5899 5909
subst 5878 5880 5817 5890 5910
s 5816
= 1 5877
+ 5816 0
s 5914
+ 5876 0
s 5916
= 5917 193
add0 5816
law 5919
refl 5915
law 5921
subst 5918 5914 5816 5920 5922
addS 5816 0
law 5924
subst 5878 5915 5912 5923 5925
refl 5875
law 5927
subst 5913 5875 5912 5926 5928
= 5814 193
refl 5811
law 5931
subst 5930 133 5816 5832 5932
subst 5815 5912 5875 5929 5933
subst 5815 5875 5817 5911 5934
subst 5815 5817 5812 5874 5935
+ 513 314
= 169 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 1361
all 5942
all 5943
+ 314 266
s 5945
* 5946 5
s 5947
= 5117 5948
imp 5949 89
all 5950
imp 5951 89
* 1 5948
+ 5953 5115
= 17 5954
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
imp 5952 5959
imp 5960 89
imp 5961 89
imp 5944 5962
imp 5963 89
imp 5964 89
imp 246 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
all 5971
imp 5972 89
+ 1345 405
= 169 5974
imp 5975 89
all 5976
imp 5977 89
imp 5978 1685
all 5979
all 5980
s 1547
* 5982 5
s 5983
= 335 5984
imp 5985 89
all 5986
imp 5987 89
* 1 5984
+ 5989 112
= 17 5990
imp 5991 89
all 5992
imp 5993 89
imp 5994 89
imp 5988 5995
imp 5996 89
imp 5997 89
imp 5981 5998
imp 5999 89
imp 6000 89
imp 246 6001
imp 6002 89
imp 6003 89
all 6004
imp 6005 89
imp 6006 89
all 6007
imp 6008 89
s 5974
= 169 6010
imp 6011 89
all 6012
imp 6013 89
imp 6014 1685
all 6015
all 6016
s 5982
* 6018 5
s 6019
= 4126 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 4124
= 17 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
imp 6033 89
imp 6017 6034
imp 6035 89
imp 6036 89
imp 246 6037
imp 6038 89
imp 6039 89
all 6040
imp 6041 89
imp 6042 89
all 6043
imp 6044 89
imp 6009 6045
imp 754 1901
all 6047
all 6048
= 4365 760
imp 6050 89
all 6051
imp 6052 89
+ 765 4363
= 17 6054
imp 6055 89
all 6056
imp 6057 89
imp 6058 89
imp 6053 6059
imp 6060 89
imp 6061 89
imp 6049 6062
imp 6063 89
imp 6064 89
imp 246 6065
imp 6066 89
imp 6067 89
all 6068
imp 6069 89
imp 6070 89
all 6071
imp 6072 89
imp 1915 6073
all 6074
spec 1248 266 2020
spec 6075 133 6076
spec 6046 884 6077
= 5246 5984
imp 6079 89
all 6080
imp 6081 89
+ 5989 5244
= 17 6083
imp 6084 89
all 6085
imp 6086 89
imp 6087 89
imp 6082 6088
imp 6089 89
imp 6090 89
imp 5981 6091
imp 6092 89
imp 6093 89
imp 246 6094
imp 6095 89
imp 6096 89
all 6097
imp 6098 89
imp 6099 89
all 6100
imp 6101 89
imp 3192 6102
spec 6103 1 2020
mp 2993 6104 2020
mp 5973 6078 6105
subst 5810 5811 5812 5936 6106
subst 5733 5734 148 5780 6107
intro 6108
mp 5629 2020 2020
intro 6110
intro 6111
mp 5631 2020 6112
intro 6113
dne 6114
mp 5629 6109 6115
intro 6116
mp 2993 2020 2020
intro 6118
intro 6119
mp 5631 2020 6120
intro 6121
dne 6122
mp 2993 6117 6123
intro 6124
mp 5632 6125 2020
mp 5697 2020 6126
intro 6127
gen 6128
mp 5634 5657 6129
intro 6130
dne 6131
intro 6132
gen 6133
intro 6134
gen 6135
mp 5498 5628 6136
intro 6137
gen 6138
gen 6139
gen 6140
mp 1593 5443 6141
intro 6142
imp 3414 3400
imp 6144 89
imp 6145 89
imp 246 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 3438 104
imp 6154 6155
all 6156
all 6157
imp 1544 6158
all 6159
imp 333 3460
imp 6161 89
imp 6162 89
imp 246 6163
imp 6164 89
imp 6165 89
all 6166
imp 6167 89
imp 6168 89
all 6169
imp 6170 89
imp 359 104
imp 6171 6172
all 6173
all 6174
ind 1544
spec 3513 5 3514
mp 6171 6177 2020
subst 3477 51 1 3519 6178
intro 6179
intro 6180
gen 6181
gen 6182
mp 6175 6176 6183
imp 1600 3057
imp 6185 89
imp 6186 89
imp 246 6187
imp 6188 89
imp 6189 89
all 6190
imp 6191 89
imp 6192 89
all 6193
imp 6194 89
= 17 5755
imp 6196 89
imp 6195 6197
imp 6198 89
imp 6199 89
all 6200
imp 3672 3575
imp 6202 89
imp 6203 89
imp 246 6204
imp 6205 89
imp 6206 89
all 6207
imp 6208 89
imp 6209 89
all 6210
imp 6211 89
imp 3665 5630
imp 6213 89
imp 6214 89
all 6215
imp 6216 89
imp 6212 6217
imp 754 1361
all 6219
all 6220
imp 6221 774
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
imp 2772 3603
imp 6233 89
imp 6234 89
all 6235
imp 6236 89
imp 6232 6237
all 6238
spec 810 112 2020
spec 6239 17 6240
spec 6218 5 6241
mp 6154 6242 2020
= 112 17
* 17 400
= 6245 1
subst 3985 17 3544 3998 3987
= 6245 3601
imp 3654 3254
imp 6249 89
imp 6250 89
imp 246 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 3739 3895
imp 6260 89
imp 6261 89
imp 246 6262
imp 6263 89
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
all 6268
imp 6269 89
imp 3766 3477
imp 6270 6271
imp 3969 104
imp 5020 6273
all 6274
spec 6275 5 2020
spec 6272 1 6276
= 112 267
imp 6278 89
imp 6259 6279
mp 6259 2020 2020
intro 6281
intro 6282
mp 6280 2020 6283
intro 6284
dne 6285
mp 6259 6277 6286
mp 3665 6287 4006
refl 267
law 6289
subst 6248 5 1 6288 6290
subst 6246 3544 17 6247 6291
mp 6278 2020 2020
intro 6293
intro 6294
mp 6280 2020 6295
intro 6296
dne 6297
subst 3803 267 17 6292 6298
mp 6244 2020 6299
intro 6300
gen 6301
mp 3669 3775 6302
intro 6303
dne 6304
mp 37 2020 6305
intro 6306
gen 6307
mp 6201 6243 6308
intro 6309
dne 6310
intro 6311
intro 6312
gen 6313
gen 6314
intro 6315
gen 6316
mp 6160 6184 6317
gen 6318
mp 1546 6143 6319
intro 6320
+ 148 1
= 6322 17
imp 6323 89
all 6324
imp 6325 89
= 113 148
imp 6327 89
all 6328
imp 6329 89
= 128 146
imp 6331 89
all 6332
imp 6333 89
= 147 5
imp 6335 89
all 6336
imp 6337 89
imp 6338 1117
imp 6334 6339
spec 2039 70 2040
spec 6340 5 6341
= 128 5180
imp 6343 89
all 6344
imp 6345 89
imp 227 6346
spec 905 17 2020
spec 6347 1 6348
imp 5064 227
imp 97 6350
spec 210 0 2020
spec 6351 1 6352
mp 97 6353 2963
refl 0
law 6355
subst 191 0 1 2020 6356
mp 191 2020 6357
intro 6358
mp 5064 6354 6359
mp 227 6349 6360
mp 6330 6342 6361
= 148 1
imp 6363 6338
spec 110 70 2020
spec 6364 5 6365
mp 1509 6366 2020
mp 6326 6362 6367
intro 6368
* 17 0
mul0 17
law 6371
= 148 884
refl 70
law 6374
subst 6373 1 0 2020 6375
subst 6363 6370 0 6372 6376
= 1 148
subst 6378 70 5 2020 6375
subst 3477 70 0 6377 6379
mp 398 2020 6380
intro 6381
mp 192 6369 6382
mp 117 2020 6383
intro 6384
gen 6385
mp 1511 2020 6386
intro 6387
dne 6388
intro 6389
intro 6390
gen 6391
gen 6392
mp 1516 6321 6393
intro 6394
mp 1486 2020 2020
intro 6396
intro 6397
mp 1488 4945 6398
intro 6399
dne 6400
mp 388 6401 2020
mp 313 6402 2020
intro 6403
intro 6404
intro 6405
gen 6406
gen 6407
gen 6408
mp 1508 6395 6409
intro 6410
imp 785 89
all 6412
imp 6413 89
imp 1500 6414
all 6415
imp 722 89
all 6417
imp 6418 89
ind 1500
spec 6417 51 2020
spec 301 1 2020
mp 301 6421 6422
intro 6423
mp 6419 6420 6424
imp 3438 89
all 6426
imp 6427 89
* 1 17
spec 6426 6429 2020
* 112 400
s 6431
+ 6432 1
= 6433 3386
imp 6434 89
all 6435
imp 6436 89
+ 3391 6431
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 3414 6446
imp 6447 89
imp 6448 89
imp 246 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 799 6457
* 112 314
s 6459
+ 6460 1
= 6461 760
imp 6462 89
all 6463
imp 6464 89
+ 765 6459
= 17 6466
imp 6467 89
all 6468
imp 6469 89
imp 6470 89
imp 6465 6471
imp 6472 89
imp 6473 89
imp 5446 6474
imp 6475 89
imp 6476 89
imp 246 6477
imp 6478 89
imp 6479 89
all 6480
imp 6481 89
imp 6482 89
all 6483
imp 6484 89
imp 1461 6485
all 6486
spec 1248 17 2020
spec 6487 5 6488
spec 6458 1 6489
mp 833 6490 2020
mp 1245 6430 6491
intro 6492
mp 6428 2020 6493
intro 6494
gen 6495
mp 1499 2020 6496
intro 6497
dne 6498
intro 6499
gen 6500
mp 6416 6425 6501
gen 6502
mp 1502 6411 6503
intro 6504
imp 306 89
imp 1296 89
spec 228 1 2020
spec 4342 1 4347
mp 4340 6509 4349
mp 1253 6510 2020
mp 227 6508 6511
imp 1825 89
all 6513
imp 6514 89
= 335 267
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
imp 456 6520
imp 6521 89
imp 6522 89
imp 1461 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 392 6528
imp 497 6529
imp 6530 89
imp 399 6531
imp 6532 89
imp 6533 89
imp 1809 6534
imp 6535 89
imp 6536 89
all 6537
= 335 693
imp 6539 89
all 6540
imp 6541 89
imp 6542 89
imp 456 6543
imp 6544 89
imp 6545 89
imp 1375 6546
imp 6547 89
imp 6548 89
all 6549
imp 6550 89
imp 392 6551
imp 1667 6552
imp 6553 89
imp 399 6554
imp 6555 89
imp 6556 89
imp 1851 6557
imp 6558 89
imp 6559 89
all 6560
imp 6561 89
spec 1336 17 2020
spec 6562 1 6563
imp 1447 1715
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 497 6572
imp 1667 6573
imp 6574 89
imp 1809 6575
imp 6576 89
imp 6577 89
imp 1851 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 507 191
= 565 693
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
imp 564 6589
imp 6590 89
imp 6591 89
imp 1375 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 501 6597
imp 1667 6598
imp 6599 89
imp 6584 6600
imp 6601 89
imp 6602 89
imp 1851 6603
imp 6604 89
imp 6605 6597
imp 501 6606
imp 1667 6607
= 335 315
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
imp 456 6613
imp 6614 89
imp 6615 89
imp 1699 6616
imp 6617 89
imp 6618 89
all 6619
imp 6620 89
imp 392 6621
imp 1884 6622
imp 6623 89
imp 399 6624
imp 6625 89
imp 6626 89
imp 1880 6627
imp 6628 89
imp 6629 6621
imp 392 6630
imp 1884 6631
all 6632
spec 483 112 2020
spec 6633 5 6634
spec 6608 1 6635
mp 497 6636 2020
= 231 168
imp 6638 89
all 6639
imp 6640 89
= 231 6
imp 6642 89
all 6643
imp 6644 89
imp 6645 227
spec 898 51 2020
spec 6646 5 6647
subst 1253 17 6 2020 2020
mp 6641 6648 6649
mp 392 6637 6650
mp 6536 6651 2020
imp 1949 89
imp 1661 1254
imp 1344 1715
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 6659 89
all 6660
imp 6661 89
imp 497 6662
imp 1667 6663
imp 6664 89
imp 1342 6665
imp 6666 89
imp 6667 89
imp 6654 6668
imp 6669 89
spec 1948 6 2020
= 168 0
imp 1879 6672
imp 1661 6672
= 6 425
imp 6675 1931
imp 6676 89
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
all 6681
imp 6682 89
imp 1667 6683
imp 1884 6684
imp 6685 89
imp 6674 6686
imp 6687 89
imp 6688 89
imp 6673 6689
imp 6690 89
imp 1384 6691
imp 1379 6692
imp 2993 6693
imp 1667 6694
imp 1884 6695
imp 1953 1254
imp 1879 1254
imp 1344 2164
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 1884 6706
imp 1958 6707
imp 6708 89
imp 6698 6709
imp 6710 89
imp 6711 89
imp 6697 6712
imp 6713 89
imp 1708 6714
imp 1703 6715
imp 1699 6716
imp 1884 6717
imp 1958 6718
all 6719
= 113 406
imp 6721 89
all 6722
imp 6723 89
imp 2083 1254
= 1380 1346
imp 6726 89
all 6727
imp 6728 89
imp 6729 89
imp 1379 6730
imp 6731 89
imp 6732 89
imp 2122 6733
imp 6734 89
imp 6735 89
imp 1344 6736
imp 6737 89
imp 6738 89
all 6739
imp 6740 89
imp 6741 89
all 6742
imp 6743 89
imp 388 6744
imp 2090 6745
imp 6746 89
imp 1343 6747
imp 6748 89
imp 6749 89
imp 6725 6750
imp 6751 89
imp 6724 6752
imp 1000 6753
imp 1915 6754
imp 388 6755
imp 2090 6756
all 6757
all 6758
spec 1415 127 2020
spec 6759 112 6760
spec 6720 5 6761
spec 6696 1 6762
mp 1667 6763 2020
mp 497 6764 2020
mp 1461 6765 2020
= 1 127
refl 112
law 6768
subst 6767 112 168 2020 6769
spec 175 1 2020
spec 174 17 6771
mp 456 6772 2020
subst 186 168 112 6770 6773
mp 1465 6766 6774
= 8 6245
imp 6776 89
all 6777
imp 6778 89
subst 6779 168 112 6770 2020
mp 1469 6775 6780
mp 6670 6671 6781
intro 6782
intro 6783
mp 6519 2020 2020
intro 6785
intro 6786
mp 6521 2020 6787
intro 6788
dne 6789
mp 6519 6784 6790
intro 6791
mp 456 2020 2020
intro 6793
intro 6794
mp 6521 2020 6795
intro 6796
dne 6797
mp 456 6792 6798
intro 6799
mp 6522 2020 2020
intro 6801
intro 6802
mp 6524 2020 6803
intro 6804
dne 6805
mp 6522 6800 6806
intro 6807
mp 1461 2020 2020
intro 6809
intro 6810
mp 6524 2020 6811
intro 6812
dne 6813
mp 1461 6808 6814
intro 6815
mp 6525 6816 2020
mp 6653 2020 6817
intro 6818
gen 6819
mp 6527 6652 6820
intro 6821
dne 6822
mp 6583 2020 6823
intro 6824
gen 6825
mp 6538 6564 6826
intro 6827
dne 6828
mp 6515 2020 6829
intro 6830
gen 6831
mp 196 6512 6832
intro 6833
dne 6834
intro 6835
spec 221 1 2020
spec 220 51 6837
mp 6507 6838 2020
mp 1253 6836 6839
intro 6840
imp 914 1000
spec 221 5 2020
spec 6842 51 6843
mp 6506 6844 2020
mp 313 6841 6845
mp 1495 2020 6846
intro 6847
spec 1493 0 2020
imp 396 307
= 113 267
imp 6851 89
all 6852
imp 6853 89
imp 6854 89
imp 1000 6855
imp 6856 89
imp 6857 89
imp 1461 6858
imp 6859 89
imp 6860 89
imp 1254 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 1253 6869
imp 388 6870
imp 6871 89
imp 1297 6872
imp 6873 89
imp 6874 89
imp 6850 6875
imp 6876 89
imp 1296 6877
spec 1441 5 2020
spec 6878 1 6879
mp 1296 6880 2020
mp 1439 6849 6881
intro 6882
mp 1495 2020 6883
intro 6884
mp 6507 6848 6885
intro 6886
dne 6887
mp 1495 2020 6888
intro 6889
imp 396 6877
spec 1444 5 2020
spec 6891 1 6892
mp 306 6893 2020
mp 1439 6849 6894
intro 6895
mp 1495 2020 6896
intro 6897
mp 6506 6890 6898
intro 6899
dne 6900
gen 6901
gen 6902
mp 1497 6505 6903
intro 6904
intro 6356
mp 308 2020 6906
mp 1297 2020 6906
= 231 51
imp 6909 89
all 6910
imp 6911 89
spec 181 51 2020
imp 121 1253
imp 388 6914
imp 108 1253
imp 313 6916
all 6917
spec 125 230 2020
spec 6918 5 6919
spec 6915 51 6920
mp 313 6921 2020
mp 306 6922 2020
mp 6912 6913 6923
intro 6924
dne 6925
intro 6926
intro 6927
mp 1433 6908 6928
intro 6929
mp 1436 6907 6930
intro 6931
intro 6932
gen 6933
gen 6934
mp 1445 6905 6935
intro 6936
spec 6918 1 6919
spec 6917 51 6938
mp 1253 6939 2020
mp 1296 6940 2020
mp 6912 6913 6941
intro 6942
dne 6943
intro 6944
intro 6945
mp 1433 6908 6946
intro 6947
mp 1436 6907 6948
intro 6949
intro 6950
gen 6951
gen 6952
mp 1442 6937 6953
intro 6954
imp 2036 1253
imp 1667 6956
spec 6918 112 6919
spec 6957 51 6958
mp 497 6959 2020
mp 505 6960 2020
mp 6912 6913 6961
intro 6962
dne 6963
intro 6964
mp 1342 2020 6965
imp 1117 1253
imp 497 6967
spec 6918 17 6919
spec 6968 51 6969
mp 388 6970 2020
mp 396 6971 2020
mp 6912 6913 6972
intro 6973
dne 6974
intro 6975
mp 1343 2020 6976
= 168 168
imp 560 1473
imp 6979 89
imp 6980 89
imp 6978 6981
imp 6982 89
imp 6983 89
all 6984
imp 6985 89
spec 1397 5 2020
= 6 6
imp 6988 1423
imp 6989 89
spec 6984 1 2020
mp 6988 2020 4359
mp 452 2020 2020
mp 1000 2020 2020
mp 1341 6994 2020
intro 6995
mp 1419 6993 6996
intro 6997
mp 1422 6992 6998
intro 6999
mp 6990 6991 7000
intro 7001
mp 6986 6987 7002
intro 7003
intro 7004
intro 7005
mp 1401 6977 7006
intro 7007
mp 1404 6966 7008
intro 7009
intro 7010
intro 7011
intro 7012
intro 7013
intro 7014
gen 7015
gen 7016
gen 7017
gen 7018
mp 1416 6955 7019
intro 7020
spec 198 1 2020
mp 192 7022 2020
imp 1461 573
imp 7024 89
imp 7025 89
all 7026
imp 7027 89
imp 501 7028
imp 497 7029
imp 7030 89
imp 6584 7031
imp 7032 89
imp 7033 89
imp 1809 7034
imp 7035 89
imp 7036 89
all 7037
imp 7038 89
subst 2949 5 193 2020 2961
= 1265 693
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
imp 1263 7045
imp 7046 89
imp 7047 89
imp 1375 7048
imp 7049 89
imp 7050 89
all 7051
imp 7052 89
imp 1259 7053
imp 1667 7054
imp 7055 89
imp 1255 7056
imp 7057 89
imp 7058 89
imp 1851 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
spec 1291 17 2020
imp 396 89
imp 1117 89
imp 7067 1465
spec 221 17 2020
spec 7068 51 7069
mp 7066 7070 2020
mp 388 7065 7071
spec 7064 1 7072
subst 6562 193 5 7040 7073
mp 7039 2020 7074
intro 7075
gen 7076
mp 196 7023 7077
intro 7078
dne 7079
mp 1335 2020 7080
intro 7081
spec 1333 0 2020
imp 3512 865
imp 7084 89
imp 7085 89
all 7086
imp 7087 89
imp 227 7088
imp 388 7089
imp 7090 89
imp 309 7091
imp 7092 89
imp 7093 89
imp 6850 7094
imp 7095 89
spec 1328 5 2020
subst 7096 0 1 5074 7097
mp 381 7083 7098
intro 7099
mp 1335 2020 7100
intro 7101
mp 192 7082 7102
intro 7103
dne 7104
mp 1335 2020 7105
intro 7106
imp 396 7096
spec 1331 5 2020
spec 7108 1 7109
mp 306 7110 2020
mp 381 7083 7111
intro 7112
mp 1335 2020 7113
intro 7114
mp 6506 7107 7115
intro 7116
dne 7117
gen 7118
gen 7119
mp 1337 7021 7120
intro 7121
mp 309 2020 6906
mp 375 7123 6928
intro 7124
mp 378 6907 7125
intro 7126
intro 7127
gen 7128
gen 7129
mp 1332 7122 7130
intro 7131
mp 1298 2020 6906
spec 181 0 2020
= 2 0
imp 7135 89
all 7136
imp 7137 89
imp 97 227
imp 1302 7139
spec 4345 0 4346
spec 7140 0 7141
mp 1302 7142 2020
spec 92 0 2020
mp 7138 7143 7144
mp 1302 7134 7145
intro 7146
dne 7147
intro 7148
intro 7149
mp 1322 7133 7150
intro 7151
mp 1325 6908 7152
intro 7153
gen 7154
mp 1329 7132 7155
intro 7156
s 6
= 7158 0
imp 7159 191
= 223 270
imp 7161 89
all 7162
imp 7163 89
= 8 1264
imp 7165 89
all 7166
imp 7167 89
s 1264
+ 7169 1
= 7170 457
imp 7171 89
all 7172
imp 7173 89
imp 7174 89
imp 7168 7175
imp 7176 89
imp 7177 89
imp 452 7178
imp 7179 89
imp 7180 89
all 7181
imp 7182 89
imp 7164 7183
imp 388 7184
imp 7185 89
imp 7160 7186
imp 7187 89
imp 7188 89
imp 397 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 1289 7194
all 7195
= 51 0
imp 7197 191
= 223 51
imp 7199 89
all 7200
imp 7201 89
= 231 360
imp 7203 89
all 7204
imp 7205 89
imp 7206 89
imp 1296 7207
imp 7208 89
imp 7209 89
imp 833 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7202 7215
imp 313 7216
imp 7217 89
imp 7198 7218
imp 7219 89
imp 7220 89
imp 1446 7221
imp 7222 89
imp 7223 89
all 7224
imp 7225 89
ind 1289
imp 7197 307
= 231 1307
imp 7229 89
all 7230
imp 7231 89
imp 7232 89
imp 1296 7233
imp 7234 89
imp 7235 89
imp 722 7236
imp 7237 89
imp 7238 89
all 7239
imp 7240 89
imp 7202 7241
imp 1253 7242
imp 7243 89
imp 7228 7244
imp 7245 89
imp 7246 89
imp 1297 7247
imp 7248 89
spec 7224 0 2020
spec 383 1 2020
spec 382 51 7251
mp 1253 7252 2020
mp 7249 7250 7253
intro 7254
mp 7226 7227 7255
= 270 0
imp 7257 191
= 223 1264
imp 7259 89
all 7260
imp 7261 89
= 8 758
imp 7263 89
all 7264
imp 7265 89
s 758
+ 7267 1
= 7268 267
imp 7269 89
all 7270
imp 7271 89
imp 7272 89
imp 7266 7273
imp 7274 89
imp 7275 89
imp 1461 7276
imp 7277 89
imp 7278 89
all 7279
imp 7280 89
imp 7262 7281
imp 497 7282
imp 7283 89
imp 7258 7284
imp 7285 89
imp 7286 89
imp 1809 7287
imp 7288 89
imp 7289 89
all 7290
imp 7291 89
= 223 334
imp 7293 89
all 7294
imp 7295 89
imp 6672 191
= 8 425
imp 7298 89
all 7299
imp 7300 89
+ 758 1
= 7302 267
imp 7303 89
all 7304
imp 7305 89
imp 7306 89
imp 7301 7307
imp 7308 89
imp 7309 89
imp 1461 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7296 7315
imp 497 7316
imp 7317 89
imp 7297 7318
imp 7319 89
imp 7320 89
imp 1809 7321
imp 7322 89
imp 7323 7315
imp 7296 7324
imp 497 7325
imp 6559 6551
imp 392 7327
imp 1667 7328
all 7329
spec 483 17 2020
spec 7330 6 7331
spec 7326 1 7332
mp 388 7333 2020
spec 488 5 2020
mp 1259 7334 7335
mp 1286 7336 2020
= 1264 0
imp 7338 191
= 223 758
imp 7340 89
all 7341
imp 7342 89
= 8 3384
imp 7344 89
all 7345
imp 7346 89
s 3384
+ 7348 1
= 7349 693
imp 7350 89
all 7351
imp 7352 89
imp 7353 89
imp 7347 7354
imp 7355 89
imp 7356 89
imp 1375 7357
imp 7358 89
imp 7359 89
all 7360
imp 7361 89
imp 7343 7362
imp 1667 7363
imp 7364 89
imp 7339 7365
imp 7366 89
imp 7367 89
imp 1851 7368
imp 7369 89
imp 7370 89
all 7371
imp 7372 89
imp 7257 1254
imp 3383 3427
imp 7375 89
imp 7376 89
imp 246 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
imp 7382 89
all 7383
imp 7384 89
imp 7385 7276
imp 7386 89
imp 7387 89
all 7388
imp 7389 89
imp 7262 7390
imp 497 7391
imp 7392 89
imp 7374 7393
imp 7394 89
imp 7395 89
imp 1342 7396
imp 7397 89
spec 7371 6 2020
imp 191 6672
= 169 693
imp 7401 89
all 7402
imp 7403 89
imp 7404 89
imp 204 7405
imp 7406 89
imp 7407 89
imp 3586 7408
imp 7409 89
imp 7410 89
all 7411
imp 7412 89
imp 227 7413
imp 1667 7414
imp 7415 89
imp 7400 7416
imp 7417 89
imp 7418 89
imp 6674 7419
imp 7420 89
+ 457 1
= 7422 1264
imp 7423 89
all 7424
imp 7425 89
* 17 266
+ 7427 1
= 7428 5
imp 7429 89
all 7430
imp 7431 89
= 8 7427
imp 7433 89
all 7434
imp 7435 89
= 457 1
imp 7436 7437
imp 7432 7438
spec 214 800 2020
spec 7439 270 7440
= 7268 5
imp 7442 89
all 7443
imp 7444 89
imp 7445 89
imp 7446 7266
spec 492 270 2020
spec 7447 800 7448
mp 7175 7449 2020
mp 7426 7441 7450
mp 1269 7451 2020
imp 754 421
all 7453
all 7454
= 6433 760
imp 7456 89
all 7457
imp 7458 89
+ 765 6431
= 17 7460
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 89
imp 7455 7468
imp 7469 89
imp 7470 89
imp 246 7471
imp 7472 89
imp 7473 89
all 7474
imp 7475 89
imp 7476 89
all 7477
imp 7478 89
imp 7385 7421
imp 1667 7480
= 169 315
imp 7482 89
all 7483
imp 7484 89
imp 7485 89
imp 204 7486
imp 7487 89
imp 7488 89
imp 2772 7489
imp 7490 89
imp 7491 89
all 7492
imp 7493 89
imp 227 7494
imp 1884 7495
imp 7496 89
imp 857 7497
imp 7498 89
imp 7499 89
imp 2489 7500
imp 7501 89
imp 1375 7502
imp 1884 7503
all 7504
spec 882 112 2020
spec 7505 6 7506
spec 7481 800 7507
mp 497 7508 2020
= 6461 3386
imp 7510 89
all 7511
imp 7512 89
+ 3391 6459
= 17 7514
imp 7515 89
all 7516
imp 7517 89
imp 7518 89
imp 7513 7519
imp 7520 89
imp 7521 89
imp 3383 7522
imp 7523 89
imp 7524 89
imp 246 7525
imp 7526 89
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 560 7533
s 3786
+ 7535 1
= 7536 760
imp 7537 89
all 7538
imp 7539 89
+ 765 3786
= 17 7541
imp 7542 89
all 7543
imp 7544 89
imp 7545 89
imp 7540 7546
imp 7547 89
imp 7548 89
imp 6221 7549
imp 7550 89
imp 7551 89
imp 246 7552
imp 7553 89
imp 7554 89
all 7555
imp 7556 89
imp 7557 89
all 7558
imp 7559 89
imp 1375 7560
all 7561
spec 1248 112 2020
spec 7562 5 7563
spec 7534 1 7564
mp 452 7565 2020
mp 7479 7509 7566
subst 7421 800 270 7452 7567
mp 7398 7399 7568
intro 7569
mp 7373 2020 7570
intro 7571
imp 7257 398
imp 560 7276
imp 7574 89
imp 7575 89
all 7576
imp 7577 89
imp 7262 7578
imp 497 7579
imp 7580 89
imp 7573 7581
imp 7582 89
imp 7583 89
imp 506 7584
imp 7585 89
spec 7371 5 2020
imp 7338 507
imp 3543 7357
imp 7589 89
imp 7590 89
all 7591
imp 7592 89
imp 7343 7593
imp 1667 7594
imp 7595 89
imp 7588 7596
imp 7597 89
imp 7598 89
imp 1662 7599
imp 7600 89
imp 7272 7601
imp 7266 7602
imp 560 7603
imp 7343 7604
imp 1667 7605
= 223 3384
imp 7607 89
all 7608
imp 7609 89
= 758 0
imp 7611 398
= 8 3559
imp 7613 89
all 7614
imp 7615 89
s 3559
+ 7617 1
= 7618 315
imp 7619 89
all 7620
imp 7621 89
imp 7622 89
imp 7616 7623
imp 7624 89
imp 7625 89
imp 2772 7626
imp 7627 89
imp 7628 89
all 7629
imp 7630 89
imp 7610 7631
imp 1884 7632
imp 7633 89
imp 7612 7634
imp 7635 89
imp 7636 89
imp 2489 7637
imp 7638 89
imp 7353 7639
imp 7347 7640
imp 1375 7641
imp 7610 7642
imp 1884 7643
all 7644
= 565 406
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
imp 564 7650
imp 7651 89
imp 7652 89
imp 3637 7653
imp 7654 89
imp 7655 89
all 7656
imp 7657 89
imp 501 7658
imp 1958 7659
imp 7660 89
imp 508 7661
imp 7662 89
imp 7663 89
imp 2195 7664
imp 7665 89
imp 6612 7666
imp 456 7667
imp 1699 7668
imp 501 7669
imp 1958 7670
all 7671
all 7672
spec 594 112 2020
spec 7673 270 7674
spec 7645 5 7675
spec 7606 1 7676
mp 497 7677 2020
spec 488 168 2020
mp 7262 7678 7679
mp 452 7680 2020
= 335 1264
imp 7682 89
all 7683
imp 7684 89
= 25 425
imp 7686 89
all 7687
imp 7688 89
imp 4684 108
imp 7689 7690
spec 125 1 2020
spec 124 168 7692
spec 7691 270 7693
mp 1263 7694 2020
spec 102 168 2020
mp 7685 7695 7696
mp 7168 7681 7697
mp 7174 7698 2020
mp 7586 7587 7699
intro 7700
mp 7373 2020 7701
intro 7702
mp 7175 7572 7703
intro 7704
dne 7705
intro 7706
mp 1269 2020 2020
intro 7708
intro 7709
mp 1271 2020 7710
intro 7711
dne 7712
mp 1269 7707 7713
intro 7714
mp 1263 2020 2020
intro 7716
intro 7717
mp 1271 2020 7718
intro 7719
dne 7720
mp 1263 7715 7721
intro 7722
mp 1272 2020 2020
intro 7724
intro 7725
mp 1274 2020 7726
intro 7727
dne 7728
mp 1272 7723 7729
intro 7730
intro 6993
intro 7732
mp 1274 2020 7733
intro 7734
dne 7735
mp 452 7731 7736
intro 7737
mp 1275 7738 2020
mp 7373 2020 7739
intro 7740
gen 7741
mp 1277 7337 7742
intro 7743
dne 7744
mp 7292 2020 7745
intro 7746
gen 7747
mp 1288 2020 7748
intro 7749
dne 7750
intro 7751
gen 7752
mp 7196 7256 7753
intro 7754
gen 7755
mp 1292 7157 7756
intro 7757
* 127 400
s 7759
+ 7760 1
= 7761 3386
imp 7762 89
all 7763
imp 7764 89
+ 3391 7759
= 17 7766
imp 7767 89
all 7768
imp 7769 89
imp 7770 89
imp 7765 7771
imp 7772 89
imp 7773 89
imp 3414 7774
imp 7775 89
imp 7776 89
imp 246 7777
imp 7778 89
imp 7779 89
all 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
* 266 314
s 7786
+ 7787 1
= 7788 3561
imp 7789 89
all 7790
imp 7791 89
+ 3566 7786
= 17 7793
imp 7794 89
all 7795
imp 7796 89
imp 7797 89
imp 7792 7798
imp 7799 89
imp 7800 89
imp 3672 7801
imp 7802 89
imp 7803 89
imp 246 7804
imp 7805 89
imp 7806 89
all 7807
imp 7808 89
imp 7809 89
all 7810
imp 7811 89
= 7 958
imp 7813 89
all 7814
imp 7815 89
* 1 958
+ 7817 5
= 400 7818
imp 7819 89
all 7820
imp 7821 89
imp 7822 89
imp 7816 7823
imp 7824 89
imp 7825 265
imp 3555 7826
all 7827
all 7828
imp 7829 89
imp 7800 7830
imp 7831 89
imp 7832 89
all 7833
imp 7834 89
imp 7835 89
all 7836
imp 1084 265
imp 3701 7838
all 7839
all 7840
imp 7841 89
imp 3720 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 7847 89
all 7848
imp 7849 89
* 17 127
= 513 1154
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 1152 7856
imp 7857 89
imp 7858 265
imp 404 7859
all 7860
all 7861
imp 7862 89
imp 440 7863
imp 7864 89
imp 7865 89
all 7866
imp 7867 89
imp 7868 89
all 7869
imp 7870 89
all 7871
all 7872
spec 1177 5 2020
spec 7873 1 7874
spec 1175 334 7875
spec 7850 7851 7876
* 400 405
s 7878
+ 7879 1
= 7880 3707
imp 7881 89
all 7882
imp 7883 89
+ 3712 7878
= 17 7885
imp 7886 89
all 7887
imp 7888 89
imp 7889 89
imp 7884 7890
imp 7891 89
imp 7892 89
imp 3704 7893
imp 7894 89
imp 7895 89
imp 246 7896
imp 7897 89
imp 7898 89
all 7899
imp 7900 89
imp 7901 89
all 7902
imp 7903 89
s 1345
= 169 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 1685
all 7910
all 7911
* 314 513
s 7913
+ 7914 1
s 3551
* 7916 5
s 7917
= 7915 7918
imp 7919 89
all 7920
imp 7921 89
* 1 7918
+ 7923 7913
= 17 7924
imp 7925 89
all 7926
imp 7927 89
imp 7928 89
imp 7922 7929
imp 7930 89
imp 7931 89
imp 7912 7932
imp 7933 89
imp 7934 89
imp 246 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7940 89
all 7941
imp 7942 89
= 112 239
imp 7944 89
all 7945
imp 7946 89
imp 7947 89
imp 237 7948
imp 7949 89
= 266 258
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 256 7955
imp 7956 89
= 266 1353
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 1352 7962
imp 7963 89
imp 7957 7964
imp 3701 7965
all 7966
all 7967
= 112 7885
imp 7969 89
all 7970
imp 7971 89
imp 7972 89
imp 7884 7973
imp 7974 89
imp 7975 89
imp 7968 7976
imp 7977 89
imp 7978 89
imp 7950 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
spec 7941 5 2020
spec 7982 1 2020
* 51 112
s 7987
= 231 7988
imp 7989 89
all 7990
imp 7991 89
* 1 7988
+ 7993 51
= 127 7994
imp 7995 89
all 7996
imp 7997 89
imp 7998 89
imp 7992 7999
imp 8000 89
= 223 750
imp 8002 89
all 8003
imp 8004 89
= 223 3238
imp 8006 89
all 8007
imp 8008 89
* 51 127
s 8010
= 7 8011
imp 8012 89
all 8013
imp 8014 89
* 1 8011
+ 8016 5
= 266 8017
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
imp 8015 8022
imp 8023 89
* 51 17
s 8025
= 7 8026
imp 8027 89
all 8028
imp 8029 89
* 1 8026
+ 8031 5
= 112 8032
imp 8033 89
all 8034
imp 8035 89
imp 8036 89
imp 8030 8037
imp 8038 89
imp 8024 8039
imp 8009 8040
spec 7828 0 2020
spec 8041 51 8042
spec 488 266 2020
mp 8005 8043 8044
mp 8001 8045 2020
mp 246 2020 8046
= 5 314
imp 8048 89
* 270 266
s 8050
= 516 8051
imp 8052 89
all 8053
imp 8054 89
* 1 8051
+ 8056 514
= 400 8057
imp 8058 89
all 8059
imp 8060 89
imp 8061 89
imp 8055 8062
imp 8063 89
+ 270 1
= 8065 3551
imp 8066 89
all 8067
imp 8068 89
= 1265 3697
imp 8070 89
all 8071
imp 8072 89
* 1264 400
s 8074
= 7 8075
imp 8076 89
all 8077
imp 8078 89
* 1 8075
+ 8080 5
= 314 8081
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
imp 8079 8086
imp 8087 89
* 1264 127
s 8089
= 7 8090
imp 8091 89
all 8092
imp 8093 89
* 1 8090
+ 8095 5
= 266 8096
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
imp 8094 8101
imp 8102 89
imp 8088 8103
imp 8073 8104
* 1 405
imp 1161 7825
imp 7909 8107
all 8108
spec 8109 6 2020
spec 8105 8106 8110
= 1265 6
imp 8112 89
all 8113
imp 8114 89
imp 4531 8115
spec 175 6 2020
spec 8116 314 8117
mp 1597 8118 2020
mp 8069 8111 8119
= 335 513
imp 8121 89
all 8122
imp 8123 89
* 334 400
s 8125
= 7 8126
imp 8127 89
all 8128
imp 8129 89
* 1 8126
+ 8131 5
= 314 8132
imp 8133 89
all 8134
imp 8135 89
imp 8136 89
imp 8130 8137
imp 8138 89
= 1348 8075
imp 8140 89
all 8141
imp 8142 89
+ 8080 1346
= 314 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8143 8149
imp 8150 89
imp 8139 8151
imp 8124 8152
* 270 314
s 8154
= 1672 8155
imp 8156 89
all 8157
imp 8158 89
* 1 8155
+ 8160 1670
= 405 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
imp 8159 8166
imp 8167 89
imp 1161 8168
imp 3736 8169
all 8170
spec 8171 5 2020
spec 8153 1 8172
mp 1597 8173 2020
all 8109
s 1669
= 169 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 1194
all 8181
all 8182
= 335 3697
imp 8184 89
all 8185
imp 8186 89
imp 685 8139
imp 8187 8188
imp 8183 8189
s 1885
= 169 8191
imp 8192 89
all 8193
imp 8194 89
* 168 513
s 8196
= 7 8197
imp 8198 89
all 8199
imp 8200 89
* 1 8197
+ 8202 5
= 1345 8203
imp 8204 89
all 8205
imp 8206 89
imp 8207 89
imp 8201 8208
imp 8209 89
imp 8210 1161
imp 8195 8211
all 8212
all 8213
imp 7825 1161
imp 7909 8215
imp 8214 8216
all 8217
* 168 1345
s 8219
= 7 8220
imp 8221 89
all 8222
imp 8223 89
* 1 8220
+ 8225 5
= 1669 8226
imp 8227 89
all 8228
imp 8229 89
imp 8230 89
imp 8224 8231
imp 8232 89
imp 8233 1193
imp 1069 8234
all 8235
all 8236
imp 1084 1193
imp 1201 8238
imp 8237 8239
all 8240
all 8241
* 168 1669
s 8243
= 7 8244
imp 8245 89
all 8246
imp 8247 89
* 1 8244
+ 8249 5
= 1885 8250
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 8248 8255
imp 8256 89
= 1345 1077
imp 8258 89
all 8259
imp 8260 89
imp 8261 89
imp 1075 8262
imp 8263 89
imp 8257 8264
imp 1069 8265
all 8266
all 8267
= 405 1125
imp 8269 89
all 8270
imp 8271 89
imp 8272 89
imp 1123 8273
imp 8274 89
imp 8275 8210
imp 1201 8276
imp 8268 8277
all 8278
all 8279
all 8280
* 168 1885
s 8282
= 7 8283
imp 8284 89
all 8285
imp 8286 89
* 1 8283
+ 8288 5
= 1959 8289
imp 8290 89
all 8291
imp 8292 89
imp 8293 89
imp 8287 8294
imp 8295 89
imp 8296 1084
imp 1069 8297
all 8298
all 8299
imp 1208 8233
imp 1201 8301
imp 8300 8302
all 8303
all 8304
all 8305
all 8306
= 2092 1186
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 1184 8312
imp 8313 89
imp 8314 1084
imp 1069 8315
all 8316
all 8317
= 1885 1077
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
imp 1075 8323
imp 8324 89
imp 1208 8325
imp 1201 8326
imp 8318 8327
all 8328
all 8329
all 8330
all 8331
all 8332
spec 1217 266 2020
spec 8333 127 8334
spec 8307 112 8335
spec 8281 17 8336
spec 8242 3238 8337
spec 8218 5 8338
spec 8190 1 8339
mp 8175 8340 2020
mp 3555 8341 2020
mp 265 8342 2020
mp 7825 8174 8343
mp 8064 8120 8344
intro 8345
= 25 405
imp 8347 89
all 8348
imp 8349 89
imp 3477 89
imp 8351 4531
imp 121 8352
spec 210 5 2020
spec 8353 314 8354
imp 4676 121
spec 898 5 2020
spec 8356 314 8357
mp 3555 8358 2020
mp 8350 8355 8359
mp 8049 8360 2020
mp 1597 8346 8361
mp 528 2020 8362
intro 8363
* 17 1345
s 8365
+ 8366 1
* 7158 127
s 8368
= 8367 8369
imp 8370 89
all 8371
imp 8372 89
* 1 8369
+ 8374 8365
= 266 8375
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
imp 8373 8380
imp 8381 89
subst 2949 5 314 2020 2961
s 3697
* 8384 127
s 8385
= 1348 8386
imp 8387 89
all 8388
imp 8389 89
* 1 8386
+ 8391 1346
= 266 8392
imp 8393 89
all 8394
imp 8395 89
imp 8396 89
imp 8390 8397
imp 8398 89
* 3551 112
s 8400
= 7 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 5
= 127 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
+ 3238 1
= 8415 8401
imp 8416 89
all 8417
imp 8418 89
+ 8406 314
= 127 8420
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
imp 8419 8425
imp 8426 89
+ 3551 1
* 3697 127
s 8429
= 8428 8430
imp 8431 89
all 8432
imp 8433 89
* 1 8430
+ 8435 405
= 266 8436
imp 8437 89
all 8438
imp 8439 89
imp 8440 89
imp 8434 8441
imp 8442 89
= 7 8430
imp 8444 89
all 8445
imp 8446 89
+ 8435 5
= 266 8448
imp 8449 89
all 8450
imp 8451 89
imp 8452 89
imp 8447 8453
imp 8454 89
= 314 1
imp 8455 8456
imp 8443 8457
* 7905 266
s 8459
= 169 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 17
= 400 8466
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
= 400 8478
imp 8479 89
all 8480
imp 8481 89
imp 8482 89
imp 8477 8483
imp 8484 89
imp 8485 104
imp 8473 8486
all 8487
= 169 8126
imp 8489 89
all 8490
imp 8491 89
+ 8131 17
= 314 8493
imp 8494 89
all 8495
imp 8496 89
imp 8497 89
imp 8492 8498
imp 8499 89
imp 8139 104
imp 8500 8501
all 8502
all 8503
= 405 666
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 664 8509
imp 8510 89
= 405 678
imp 8512 89
all 8513
imp 8514 89
imp 8515 89
imp 677 8516
imp 8517 89
imp 8518 104
imp 8511 8519
all 8520
all 8521
all 8522
spec 691 112 2020
spec 8523 17 8524
spec 8504 314 8525
spec 8488 400 8526
spec 8458 1 8527
* 3551 266
s 8529
= 8415 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 314
= 400 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
= 8428 3551
imp 8544 89
all 8545
imp 8546 89
+ 3697 1
= 8548 3697
imp 8549 89
all 8550
imp 8551 89
* 3697 400
s 8553
= 7 8554
imp 8555 89
all 8556
imp 8557 89
* 1 8554
+ 8559 5
= 314 8560
imp 8561 89
all 8562
imp 8563 89
imp 8564 89
imp 8558 8565
imp 8566 89
imp 8567 8455
imp 8552 8568
spec 8109 314 2020
spec 8569 400 8570
spec 92 3238 2020
mp 8547 8571 8572
mp 8543 8573 2020
mp 8427 8528 8574
= 169 1002
imp 8576 89
all 8577
imp 8578 89
* 1 1002
+ 8580 17
= 266 8581
imp 8582 89
all 8583
imp 8584 89
imp 8585 89
imp 8579 8586
imp 8587 89
subst 8588 5 314 2020 2020
mp 8414 8575 8589
subst 8399 400 1 8590 2020
subst 8382 314 5 8383 8591
mp 528 2020 8592
intro 8593
mp 8049 8364 8594
intro 8595
dne 8596
intro 8597
intro 8598
gen 8599
gen 8600
mp 3672 2020 8601
mp 7800 8602 2020
intro 8603
mp 7803 8047 8604
intro 8605
mp 7806 7986 8606
intro 8607
mp 7984 7985 8608
intro 8609
intro 8610
mp 7829 2020 2020
intro 8612
intro 8613
mp 7831 2020 8614
intro 8615
dne 8616
mp 7829 8611 8617
intro 8618
mp 7800 2020 2020
intro 8620
intro 8621
mp 7831 2020 8622
intro 8623
dne 8624
mp 7800 8619 8625
intro 8626
mp 7832 8627 2020
mp 7943 2020 8628
intro 8629
gen 8630
mp 7834 2020 8631
intro 8632
dne 8633
mp 7904 2020 8634
intro 8635
gen 8636
mp 7837 7877 8637
intro 8638
dne 8639
intro 8640
mp 440 2020 2020
intro 8642
intro 8643
mp 823 2020 8644
intro 8645
dne 8646
mp 440 8641 8647
intro 8648
mp 822 2020 2020
intro 8650
intro 8651
mp 823 2020 8652
intro 8653
dne 8654
mp 822 8649 8655
intro 8656
mp 824 2020 2020
intro 8658
intro 8659
mp 826 2020 8660
intro 8661
dne 8662
mp 824 8657 8663
intro 8664
mp 246 2020 2020
intro 8666
intro 8667
mp 826 2020 8668
intro 8669
dne 8670
mp 246 8665 8671
intro 8672
mp 827 8673 2020
mp 7812 2020 8674
intro 8675
gen 8676
mp 829 2020 8677
intro 8678
dne 8679
mp 7785 2020 8680
intro 8681
gen 8682
mp 832 2020 8683
intro 8684
dne 8685
intro 8686
gen 8687
gen 8688
gen 8689
mp 1249 7758 8690
intro 8691
* 334 314
s 8693
= 7 8694
imp 8695 89
all 8696
imp 8697 89
* 1 8694
+ 8699 5
= 405 8700
imp 8701 89
all 8702
imp 8703 89
imp 8704 89
imp 8698 8705
imp 8706 89
imp 8707 89
all 8708
imp 1193 89
all 8710
imp 8711 89
= 1345 258
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 256 8717
imp 8718 89
imp 8719 89
all 8720
imp 8721 89
all 8722
spec 748 400 2020
spec 8723 266 8724
spec 8712 5 8725
= 169 8694
imp 8727 89
all 8728
imp 8729 89
+ 8699 17
= 405 8731
imp 8732 89
all 8733
imp 8734 89
imp 8735 89
imp 8730 8736
imp 8737 89
* 425 405
s 8739
= 7 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 5
= 513 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
= 169 961
imp 8754 89
all 8755
imp 8756 89
* 1 961
+ 8758 17
= 400 8759
imp 8760 89
all 8761
imp 8762 89
imp 8763 89
imp 8757 8764
imp 8765 89
= 7 961
imp 8767 89
all 8768
imp 8769 89
+ 8758 5
= 400 8771
imp 8772 89
all 8773
imp 8774 89
imp 8775 89
imp 8770 8776
imp 8777 89
* 425 400
s 8779
= 169 8780
imp 8781 89
all 8782
imp 8783 89
* 1 8780
+ 8785 17
= 314 8786
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
imp 8784 8791
imp 8792 89
= 7 8780
imp 8794 89
all 8795
imp 8796 89
+ 8785 5
= 314 8798
imp 8799 89
all 8800
imp 8801 89
imp 8802 89
imp 8797 8803
imp 8804 89
imp 8805 104
imp 8793 8806
* 533 314
s 8808
= 169 8809
imp 8810 89
all 8811
imp 8812 89
* 1 8809
+ 8814 17
= 405 8815
imp 8816 89
all 8817
imp 8818 89
imp 8819 89
imp 8813 8820
imp 8821 89
= 7 8809
imp 8823 89
all 8824
imp 8825 89
+ 8814 5
= 405 8827
imp 8828 89
all 8829
imp 8830 89
imp 8831 89
imp 8826 8832
imp 8833 89
imp 8834 104
imp 8822 8835
all 8836
* 334 405
s 8838
= 169 8839
imp 8840 89
all 8841
imp 8842 89
* 1 8839
+ 8844 17
= 513 8845
imp 8846 89
all 8847
imp 8848 89
imp 8849 89
imp 8843 8850
imp 8851 89
= 7 8839
imp 8853 89
all 8854
imp 8855 89
+ 8844 5
= 513 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 104
imp 8852 8865
all 8866
all 8867
= 1345 666
imp 8869 89
all 8870
imp 8871 89
imp 8872 89
imp 664 8873
imp 8874 89
= 1345 678
imp 8876 89
all 8877
imp 8878 89
imp 8879 89
imp 677 8880
imp 8881 89
imp 8882 104
imp 8875 8883
all 8884
all 8885
all 8886
spec 691 266 2020
spec 8887 127 8888
spec 8868 17 8889
spec 8837 1 8890
spec 8807 5 8891
= 565 266
imp 8893 89
all 8894
imp 8895 89
imp 8753 8805
imp 8896 8897
imp 404 8211
all 8899
spec 8900 17 2020
spec 8898 1 8901
mp 4568 8902 2020
mp 8707 8903 2020
mp 8778 8892 8904
mp 8766 8905 2020
subst 8753 1 5 8906 2020
mp 8738 2020 8907
intro 8908
gen 8909
mp 8709 8726 8910
intro 8911
dne 8912
intro 8913
intro 8914
intro 8915
gen 8916
gen 8917
gen 8918
gen 8919
gen 8920
gen 8921
gen 8922
mp 1218 8692 8923
intro 8924
imp 564 910
imp 227 8926
all 8927
+ 266 17
+ 8929 1
= 8930 5
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
imp 8928 8935
imp 8936 89
imp 8937 89
imp 227 8938
imp 8939 89
imp 8940 89
all 8941
+ 400 112
+ 8943 1
= 8944 5
imp 8945 89
all 8946
imp 8947 89
imp 8948 89
imp 913 8949
imp 8950 89
imp 8951 89
imp 227 8952
imp 8953 89
imp 8954 89
all 8955
imp 8956 89
spec 923 113 2020
spec 8957 5 8958
imp 1193 265
imp 512 8960
all 8961
all 8962
imp 8963 89
imp 1528 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 1161 1132
imp 404 8973
all 8974
all 8975
imp 8976 89
all 8977
imp 4356 910
imp 227 8979
all 8980
imp 1193 1132
imp 512 8982
all 8983
all 8984
imp 8985 89
all 8986
imp 8987 89
imp 2776 8988
imp 8981 8989
imp 227 8990
imp 8210 1132
imp 1069 8992
all 8993
all 8994
imp 8995 89
all 8996
imp 8997 89
imp 2803 8998
imp 913 8999
imp 227 9000
all 9001
= 1669 1077
imp 9003 89
all 9004
imp 9005 89
imp 9006 89
imp 1075 9007
imp 9008 89
imp 9009 1132
imp 1069 9010
all 9011
all 9012
imp 9013 89
all 9014
imp 9015 89
imp 2829 9016
imp 913 9017
imp 227 9018
all 9019
all 9020
spec 1145 127 2020
spec 9021 112 9022
spec 9002 17 9023
spec 8991 1 9024
mp 227 9025 2020
mp 8928 9026 2020
= 1380 8929
imp 9028 89
all 9029
imp 9030 89
= 1704 8943
imp 9032 89
all 9033
imp 9034 89
imp 8948 2776
imp 9035 9036
spec 2872 5903 2873
spec 9037 1 9038
= 5903 5903
spec 9029 5 2020
refl 5903
law 9042
mp 9040 9041 9043
intro 9044
mp 9031 9039 9045
mp 8934 9046 2020
mp 2036 9027 9047
imp 8210 265
imp 1597 9049
all 9050
all 9051
imp 9052 89
imp 4111 9053
imp 9054 89
imp 9055 89
all 9056
imp 9057 89
imp 9058 89
all 9059
imp 9060 89
* 533 112
s 9062
= 565 9063
imp 9064 89
all 9065
imp 9066 89
* 1 9063
+ 9068 127
= 5 9069
imp 9070 89
all 9071
imp 9072 89
imp 9073 89
imp 9067 9074
imp 9075 89
= 127 7818
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
imp 7816 9081
imp 9082 89
= 112 7818
imp 9084 89
all 9085
imp 9086 89
imp 9087 89
imp 7816 9088
imp 9089 89
imp 9083 9090
imp 512 9091
all 9092
all 9093
imp 9094 89
imp 9076 9095
imp 9096 89
imp 9097 89
all 9098
imp 4356 993
imp 227 9100
all 9101
= 8 400
imp 9103 89
all 9104
imp 9105 89
imp 9106 1055
imp 227 9107
all 9108
* 750 127
s 9110
= 169 9111
imp 9112 89
all 9113
imp 9114 89
* 1 9111
+ 9116 17
= 5 9117
imp 9118 89
all 9119
imp 9120 89
imp 9121 89
imp 9115 9122
imp 9123 89
= 266 1077
imp 9125 89
all 9126
imp 9127 89
imp 9128 89
imp 1075 9129
imp 9130 89
imp 9131 1091
imp 1597 9132
all 9133
all 9134
imp 9135 89
imp 9124 9136
imp 9137 89
imp 9138 89
all 9139
imp 9140 89
imp 456 9141
imp 9109 9142
imp 501 9143
imp 456 949
imp 227 9145
all 9146
= 5 8759
imp 9148 89
all 9149
imp 9150 89
imp 9151 89
imp 8757 9152
imp 9153 89
= 400 1154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 1152 9159
imp 9160 89
= 112 1154
imp 9162 89
all 9163
imp 9164 89
imp 9165 89
imp 1152 9166
imp 9167 89
imp 9161 9168
imp 1069 9169
all 9170
all 9171
imp 9172 89
imp 9154 9173
imp 9174 89
imp 9175 89
all 9176
imp 9177 89
imp 564 9178
imp 9147 9179
imp 945 9180
all 9181
spec 1107 1 2020
spec 1106 5 9183
spec 9182 112 9184
spec 9144 17 9185
mp 392 9186 2020
mp 9102 9187 2020
= 8944 17
imp 9189 89
all 9190
imp 9191 89
= 113 8943
imp 9193 89
all 9194
imp 9195 89
+ 314 127
= 128 9197
imp 9198 89
all 9199
imp 9200 89
+ 9197 1
= 9202 5
imp 9203 89
all 9204
imp 9205 89
imp 9206 1117
imp 9201 9207
spec 2039 8929 2040
spec 9208 5 9209
+ 17 266
= 9211 8929
spec 9194 266 2020
spec 5851 266 5852
mp 9212 9213 9214
intro 9215
mp 9196 9210 9216
mp 9192 9217 2020
mp 117 9188 9218
imp 8233 265
imp 3234 9220
all 9221
all 9222
imp 9223 89
imp 4720 9224
imp 9225 89
imp 9226 89
all 9227
imp 9228 89
imp 9229 89
all 9230
imp 9231 89
spec 9230 1 2020
imp 1193 9090
imp 512 9234
all 9235
all 9236
imp 9237 89
imp 9076 9238
imp 9239 89
spec 9056 17 2020
mp 9076 2020 2020
= 335 405
imp 9243 89
all 9244
imp 9245 89
= 266 8132
imp 9247 89
all 9248
imp 9249 89
imp 9250 89
imp 8130 9251
imp 9252 89
= 127 8132
imp 9254 89
all 9255
imp 9256 89
imp 9257 89
imp 8130 9258
imp 9259 89
imp 9253 9260
imp 9246 9261
= 266 1154
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 1152 9267
imp 9268 89
imp 9161 9269
imp 3234 9270
all 9271
spec 9272 5 2020
spec 9262 1 9273
mp 512 9274 2020
* 334 513
s 9276
= 7 9277
imp 9278 89
all 9279
imp 9280 89
* 1 9277
+ 9282 5
= 1345 9283
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 9281 9288
imp 9289 89
imp 9290 9253
imp 9246 9291
imp 8233 9161
imp 3234 9293
all 9294
spec 9295 5 2020
spec 9292 1 9296
mp 512 9297 2020
mp 1193 9298 2020
mp 9083 9275 9299
intro 9300
intro 9301
gen 9302
gen 9303
mp 9237 9242 9304
intro 9305
mp 9240 9241 9306
intro 9307
mp 9058 9233 9308
intro 9309
intro 9310
mp 9094 2020 2020
intro 9312
intro 9313
mp 9096 2020 9314
intro 9315
dne 9316
mp 9094 9311 9317
intro 9318
intro 9242
intro 9320
mp 9096 2020 9321
intro 9322
dne 9323
mp 9076 9319 9324
intro 9325
mp 9097 9326 2020
mp 9232 2020 9327
intro 9328
gen 9329
mp 9099 9219 9330
intro 9331
dne 9332
mp 9061 2020 9333
intro 9334
gen 9335
mp 8978 9048 9336
intro 9337
dne 9338
intro 9339
mp 8934 2020 2020
intro 9341
intro 9342
mp 8936 2020 9343
intro 9344
dne 9345
mp 8934 9340 9346
intro 9347
mp 8928 2020 2020
intro 9349
intro 9350
mp 8936 2020 9351
intro 9352
dne 9353
mp 8928 9348 9354
intro 9355
mp 8937 2020 2020
intro 9357
intro 9358
mp 8939 2020 9359
intro 9360
dne 9361
mp 8937 9356 9362
intro 9363
mp 227 2020 2020
intro 9365
intro 9366
mp 8939 2020 9367
intro 9368
dne 9369
mp 227 9364 9370
intro 9371
mp 8940 9372 2020
mp 8972 2020 9373
intro 9374
gen 9375
mp 8942 8959 9376
intro 9377
dne 9378
gen 9379
gen 9380
gen 9381
gen 9382
mp 1178 8925 9383
intro 9384
imp 1161 9090
imp 4154 9386
all 9387
all 9388
imp 9389 89
all 9390
imp 9391 89
imp 456 9392
all 9393
spec 9393 5 2020
mp 2880 9395 2936
intro 9396
= 169 425
imp 9398 89
all 9399
imp 9400 89
imp 9401 9386
all 9402
all 9403
imp 9404 89
all 9405
imp 9406 89
imp 1000 9407
imp 9393 9408
all 9409
= 2 17
imp 9411 89
all 9412
imp 9413 89
imp 250 1133
all 9415
all 9416
imp 9417 89
all 9418
imp 9419 89
imp 9414 9420
ind 9393
= 0 258
imp 9423 89
all 9424
imp 9425 89
imp 9426 89
imp 256 9427
imp 9428 89
imp 7825 9429
imp 250 9430
all 9431
all 9432
spec 9418 0 2020
= 335 0
imp 9435 89
all 9436
imp 9437 89
imp 97 4531
imp 9438 9439
spec 4875 0 4876
spec 9440 5 9441
mp 250 9442 2020
mp 9414 9443 4889
mp 4865 4866 9444
intro 9445
dne 9446
intro 9447
intro 9448
gen 9449
gen 9450
mp 9433 9434 9451
intro 9452
intro 9453
mp 9421 9422 9454
= 169 533
imp 9456 89
all 9457
imp 9458 89
imp 1193 1091
imp 9459 9460
all 9461
all 9462
imp 9463 89
all 9464
imp 9465 89
imp 8139 89
all 9467
imp 1161 89
all 9469
imp 9470 89
= 513 258
imp 9472 89
all 9473
imp 9474 89
imp 9475 89
imp 256 9476
imp 9477 89
imp 9478 89
all 9479
imp 9480 89
all 9481
spec 748 266 2020
spec 9482 127 9483
spec 9471 5 9484
imp 8210 9168
imp 754 9486
all 9487
all 9488
imp 9489 89
all 9490
imp 9491 89
* 425 266
s 9493
= 169 9494
imp 9495 89
all 9496
imp 9497 89
* 1 9494
+ 9499 17
= 5 9500
imp 9501 89
all 9502
imp 9503 89
imp 9504 89
imp 9498 9505
imp 9506 89
imp 9269 9168
imp 404 9508
all 9509
all 9510
imp 9511 89
imp 9507 9512
imp 9513 89
imp 9514 89
all 9515
= 59 400
imp 9517 89
all 9518
imp 9519 89
imp 4356 9520
imp 227 9521
all 9522
* 533 400
s 9524
= 169 9525
imp 9526 89
all 9527
imp 9528 89
* 1 9525
+ 9530 17
= 5 9531
imp 9532 89
all 9533
imp 9534 89
imp 9535 89
imp 9529 9536
imp 9537 89
= 400 1186
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 1184 9543
imp 9544 89
= 112 1186
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
imp 1184 9550
imp 9551 89
imp 9545 9552
imp 512 9553
all 9554
all 9555
imp 9556 89
imp 9538 9557
imp 9558 89
imp 9559 89
all 9560
imp 9561 89
imp 4356 9562
imp 9523 9563
imp 1639 9564
= 223 400
imp 9566 89
all 9567
imp 9568 89
= 59 314
imp 9570 89
all 9571
imp 9572 89
imp 456 9573
imp 227 9574
all 9575
= 5 8731
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 8730 9581
imp 9582 89
= 314 8203
imp 9584 89
all 9585
imp 9586 89
imp 9587 89
imp 8201 9588
imp 9589 89
= 112 8203
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
imp 8201 9595
imp 9596 89
imp 9590 9597
imp 1069 9598
all 9599
all 9600
imp 9601 89
imp 9583 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 9106 9607
imp 9576 9608
imp 9569 9609
all 9610
= 405 1077
imp 9612 89
all 9613
imp 9614 89
imp 9615 89
imp 1075 9616
imp 9617 89
imp 9618 1091
imp 1069 9619
all 9620
all 9621
imp 9622 89
imp 1065 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 456 9628
imp 1058 9629
imp 501 9630
all 9631
all 9632
spec 1107 5 2020
spec 9633 112 9634
spec 9611 17 9635
spec 9565 1 9636
mp 945 9637 2020
= 8 314
imp 9639 89
all 9640
imp 9641 89
imp 9642 9520
imp 227 9643
spec 9644 1 2020
mp 227 9645 2020
= 128 400
imp 9647 89
all 9648
imp 9649 89
= 25 266
imp 9651 89
all 9652
imp 9653 89
imp 2036 108
imp 9654 9655
spec 124 112 7692
spec 9656 266 9657
mp 564 9658 2020
mp 9650 9659 2020
mp 9106 9646 9660
intro 9661
intro 9662
gen 9663
mp 952 9638 9664
= 1920 127
imp 9666 89
all 9667
imp 9668 89
imp 2829 108
imp 8350 9670
spec 124 400 7692
spec 9671 112 9672
* 425 314
s 9674
= 7 9675
imp 9676 89
all 9677
imp 9678 89
* 1 9675
+ 9680 5
= 405 9681
imp 9682 89
all 9683
imp 9684 89
imp 9685 89
imp 9679 9686
imp 9687 89
= 8 405
imp 9689 89
all 9690
imp 9691 89
imp 9688 9692
= 8 513
imp 9694 89
all 9695
imp 9696 89
imp 1193 9697
all 9698
= 8 1345
imp 9700 89
all 9701
imp 9702 89
imp 8719 9703
all 9704
all 9705
spec 1112 400 2020
spec 9706 266 9707
spec 9699 17 9708
spec 9693 1 9709
mp 8139 9710 2020
mp 9642 9673 9711
mp 9669 9712 2020
mp 564 9665 9713
imp 8233 9552
imp 3380 9715
all 9716
all 9717
imp 9718 89
all 9719
imp 9720 89
spec 9719 1 2020
= 5 266
imp 9723 89
= 335 314
imp 9725 89
all 9726
imp 9727 89
= 400 8857
imp 9729 89
all 9730
imp 9731 89
imp 9732 89
imp 8856 9733
imp 9734 89
= 127 8857
imp 9736 89
all 9737
imp 9738 89
imp 9739 89
imp 8856 9740
imp 9741 89
imp 9735 9742
imp 9728 9743
= 266 8203
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 8201 9749
imp 9750 89
imp 9590 9751
imp 1597 9752
all 9753
spec 9754 5 2020
spec 9744 1 9755
mp 404 9756 2020
* 334 1345
s 9758
= 7 9759
imp 9760 89
all 9761
imp 9762 89
* 1 9759
+ 9764 5
= 1669 9765
imp 9766 89
all 9767
imp 9768 89
imp 9769 89
imp 9763 9770
imp 9771 89
imp 9772 9735
imp 9728 9773
imp 8257 9590
imp 1597 9775
all 9776
spec 9777 5 2020
spec 9774 1 9778
mp 404 9779 2020
mp 8210 9780 2020
mp 9269 9757 9781
intro 9782
= 25 400
imp 9784 89
all 9785
imp 9786 89
spec 8353 266 8354
spec 8356 266 8357
mp 754 9789 2020
mp 9787 9788 9790
mp 9724 9791 2020
mp 404 9783 9792
mp 9168 2020 9793
intro 9794
* 6 405
s 9796
= 169 9797
imp 9798 89
all 9799
imp 9800 89
* 1 9797
+ 9802 17
= 127 9803
imp 9804 89
all 9805
imp 9806 89
imp 9807 89
imp 9801 9808
imp 9809 89
subst 2949 5 266 2020 2961
* 750 513
s 9812
= 7 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 5
= 1345 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
* 3238 405
s 9827
= 7 9828
imp 9829 89
all 9830
imp 9831 89
* 1 9828
+ 9833 5
= 127 9834
imp 9835 89
all 9836
imp 9837 89
imp 9838 89
imp 9832 9839
imp 9840 89
= 565 9813
imp 9842 89
all 9843
imp 9844 89
+ 9818 127
= 1345 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
* 3238 1345
s 9854
= 3882 9855
imp 9856 89
all 9857
imp 9858 89
* 1 9855
+ 9860 266
= 1669 9861
imp 9862 89
all 9863
imp 9864 89
imp 9865 89
imp 9859 9866
imp 9867 89
= 7 9855
imp 9869 89
all 9870
imp 9871 89
+ 9860 5
= 1669 9873
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
imp 9872 9878
imp 9879 89
imp 9880 3803
imp 9868 9881
* 3551 1669
s 9883
= 169 9884
imp 9885 89
all 9886
imp 9887 89
* 1 9884
+ 9889 17
= 1885 9890
imp 9891 89
all 9892
imp 9893 89
imp 9894 89
imp 9888 9895
imp 9896 89
= 7 9884
imp 9898 89
all 9899
imp 9900 89
+ 9889 5
= 1885 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9901 9907
imp 9908 89
imp 9909 104
imp 9897 9910
all 9911
* 334 1885
s 9913
= 169 9914
imp 9915 89
all 9916
imp 9917 89
* 1 9914
+ 9919 17
= 1959 9920
imp 9921 89
all 9922
imp 9923 89
imp 9924 89
imp 9918 9925
imp 9926 89
= 7 9914
imp 9928 89
all 9929
imp 9930 89
+ 9919 5
= 1959 9932
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
imp 9931 9937
imp 9938 89
imp 9939 104
imp 9927 9940
all 9941
all 9942
= 2092 666
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
imp 664 9948
imp 9949 89
= 2092 678
imp 9951 89
all 9952
imp 9953 89
imp 9954 89
imp 677 9955
imp 9956 89
imp 9957 104
imp 9950 9958
all 9959
all 9960
all 9961
spec 691 513 2020
spec 9962 405 9963
spec 9943 266 9964
spec 9912 112 9965
spec 9882 1 9966
mp 9853 9967 2020
mp 9826 9968 2020
subst 9841 112 1 9969 2020
intro 9970
* 6 1345
s 9972
= 169 9973
imp 9974 89
all 9975
imp 9976 89
* 1 9973
+ 9978 17
= 1669 9979
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 9977 9984
imp 9985 89
= 1 400
refl 266
law 9988
subst 9987 266 5 9811 9989
subst 9986 5 266 9990 2020
mp 9826 9971 9991
subst 9810 266 5 9811 9992
mp 9168 2020 9993
intro 9994
mp 9724 9795 9995
intro 9996
dne 9997
intro 9998
intro 9999
gen 10000
gen 10001
mp 9489 9722 10002
intro 10003
intro 10004
mp 9511 2020 2020
intro 10006
intro 10007
mp 9513 2020 10008
intro 10009
dne 10010
mp 9511 10005 10011
intro 10012
mp 9507 2020 2020
intro 10014
intro 10015
mp 9513 2020 10016
intro 10017
dne 10018
mp 9507 10013 10019
intro 10020
mp 9514 10021 2020
mp 9721 2020 10022
intro 10023
gen 10024
mp 9516 9714 10025
intro 10026
dne 10027
mp 9492 2020 10028
intro 10029
gen 10030
mp 9468 9485 10031
intro 10032
dne 10033
mp 9466 2020 10034
intro 10035
gen 10036
mp 9391 6793 10037
intro 10038
dne 10039
intro 10040
= 25 168
imp 10042 89
all 10043
imp 10044 89
imp 186 108
imp 10045 10046
spec 124 193 7692
spec 10047 17 10048
spec 102 1 2020
mp 102 10049 10050
mp 1000 10051 2020
mp 456 10041 10052
intro 10053
intro 10054
gen 10055
mp 9410 9455 10056
mp 9394 9397 10057
intro 10058
intro 10059
intro 10060
gen 10061
gen 10062
gen 10063
gen 10064
mp 1146 9385 10065
intro 10066
mp 262 2020 2020
intro 10068
intro 10069
mp 264 2020 10070
intro 10071
dne 10072
+ 5 257
= 10074 127
spec 9652 257 2020
* 5 660
+ 17 10077
= 10078 1
= 1 266
refl 127
law 10081
subst 10080 127 258 2020 10082
= 25 42
spec 15 5 2020
spec 10084 257 10085
subst 10079 258 127 10083 10086
mp 10075 10076 10087
intro 10088
mp 9654 2020 10089
intro 10090
gen 10091
mp 261 10073 10092
intro 10093
dne 10094
intro 10095
gen 10096
gen 10097
gen 10098
gen 10099
mp 1113 10067 10100
intro 10101
* 6 266
s 10103
* 10104 1
* 9494 17
s 10106
= 10105 10107
imp 10108 89
all 10109
imp 10110 89
imp 1465 10111
all 10112
imp 10113 89
all 10114
imp 204 949
imp 227 10116
all 10117
* 6 400
s 10119
* 10120 1
* 8126 17
s 10122
= 10121 10123
imp 10124 89
all 10125
imp 10126 89
imp 1000 10127
all 10128
imp 10129 89
all 10130
imp 10131 89
imp 10118 10132
imp 945 10133
spec 1017 17 2020
spec 10134 5 10135
mp 501 10136 2020
mp 1058 10137 2020
= 335 9494
imp 10139 89
all 10140
imp 10141 89
+ 9499 112
= 5 10143
imp 10144 89
all 10145
imp 10146 89
imp 10147 89
imp 10142 10148
imp 10149 89
imp 1161 9168
imp 404 10151
all 10152
all 10153
imp 10154 89
imp 10150 10155
imp 10156 89
imp 10157 89
all 10158
imp 10159 89
* 660 5
s 10161
* 659 266
+ 10163 17
* 10162 10164
+ 266 10165
= 10166 666
imp 10167 89
all 10168
imp 10169 89
imp 10170 89
imp 664 10171
imp 10172 89
* 9525 112
s 10174
* 9524 314
+ 10176 127
* 10175 10177
+ 314 10178
= 10179 1077
imp 10180 89
all 10181
imp 10182 89
imp 10183 89
imp 1075 10184
imp 10185 89
imp 1084 10186
imp 1069 10187
all 10188
all 10189
imp 10190 89
imp 10173 10191
imp 10192 89
s 645
* 251 127
+ 10195 5
* 10194 10196
+ 127 10197
spec 10158 10198 2020
= 25 659
imp 10200 89
all 10201
imp 10202 89
imp 121 4676
spec 175 5 2020
spec 10204 251 10205
= 128 659
imp 10207 89
all 10208
imp 10209 89
= 25 127
imp 10211 89
all 10212
imp 10213 89
= 113 266
imp 10215 89
all 10216
imp 10217 89
imp 2036 121
imp 10218 10219
all 2028
spec 125 5 2020
spec 10221 112 10222
spec 10220 251 10223
mp 10214 10224 2020
+ 8010 1
= 10226 659
imp 10227 89
all 10228
imp 10229 89
= 128 8010
imp 10231 89
all 10232
imp 10233 89
* 51 266
= 1380 10235
imp 10236 89
all 10237
imp 10238 89
+ 10235 1
= 10240 5
imp 10241 89
all 10242
imp 10243 89
imp 10244 2036
imp 10239 10245
spec 3798 7987 3799
spec 10246 251 10247
= 112 7987
spec 3804 7987 3805
= 1 8010
spec 56 112 2020
refl 7987
law 10253
subst 10251 7987 112 10252 10254
mp 10249 10250 10255
mp 10234 10248 10256
= 223 425
imp 10258 89
all 10259
imp 10260 89
= 10240 426
imp 10262 89
all 10263
imp 10264 89
imp 2036 10265
imp 10261 10266
= 223 533
imp 10268 89
all 10269
imp 10270 89
+ 8025 1
= 10272 534
imp 10273 89
all 10274
imp 10275 89
imp 108 10276
imp 10271 10277
all 10278
= 10272 148
imp 10280 89
all 10281
imp 10282 89
imp 108 10283
imp 501 10284
all 10285
all 10286
spec 157 51 2020
spec 10287 168 10288
spec 10279 112 10289
spec 10267 112 10290
spec 488 17 2020
mp 7296 10291 10292
spec 92 112 2020
mp 3178 10293 10294
mp 10230 10257 10295
mp 10210 10225 10296
mp 10203 10206 10297
mp 664 2020 10298
* 1 10196
+ 10300 127
* 10301 252
+ 10302 5
= 10198 10303
spec 10168 10301 2020
s 1032
* 10306 10164
+ 266 10307
* 1 10164
+ 10309 266
* 10310 660
+ 10311 17
= 10308 10312
* 9494 1
s 10314
* 9493 400
+ 10316 5
* 10315 10317
+ 400 10318
* 1 10317
+ 10320 400
* 10321 9494
+ 10322 5
= 10319 10323
all 10324
* 9525 1
s 10326
* 9524 17
+ 10328 5
* 10327 10329
+ 17 10330
* 1 10329
+ 10332 17
* 10333 9525
+ 10334 5
= 10331 10335
all 10336
all 10337
spec 1030 251 2020
spec 10338 127 10339
spec 10325 5 10340
spec 10313 1 10341
mp 10304 10305 10342
intro 10343
mp 10170 10299 10344
intro 10345
mp 10173 2020 10346
* 1071 1
= 10348 10178
imp 10349 89
all 10350
imp 10351 89
* 8694 1
= 10353 5
imp 10354 89
all 10355
imp 10356 89
+ 405 5
= 10358 8731
imp 10359 89
all 10360
imp 10361 89
imp 10362 89
imp 8730 10363
imp 10364 89
imp 10357 10365
imp 8738 10366
+ 10316 112
* 10107 10368
= 169 8740
imp 10370 89
all 10371
imp 10372 89
+ 8745 17
= 513 10374
imp 10375 89
all 10376
imp 10377 89
imp 10378 89
imp 10373 10379
imp 10380 89
* 8740 1
= 10382 5
imp 10383 89
all 10384
imp 10385 89
+ 513 5
= 10387 10374
imp 10388 89
all 10389
imp 10390 89
imp 10391 89
imp 10373 10392
imp 10393 89
imp 10386 10394
imp 10381 10395
all 10396
= 169 9277
imp 10398 89
all 10399
imp 10400 89
+ 9282 17
= 1345 10402
imp 10403 89
all 10404
imp 10405 89
imp 10406 89
imp 10401 10407
imp 10408 89
* 9277 1
= 10410 5
imp 10411 89
all 10412
imp 10413 89
+ 1345 5
= 10415 10402
imp 10416 89
all 10417
imp 10418 89
imp 10419 89
imp 10401 10420
imp 10421 89
imp 10414 10422
imp 10409 10423
all 10424
all 10425
= 1669 666
imp 10427 89
all 10428
imp 10429 89
imp 10430 89
imp 664 10431
imp 10432 89
+ 1669 5
= 10434 666
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
imp 664 10439
imp 10440 89
imp 1036 10441
imp 10433 10442
all 10443
all 10444
all 10445
spec 1050 400 2020
spec 10446 266 10447
spec 10426 5 10448
spec 10397 1 10449
spec 10367 10369 10450
mp 1084 10451 2020
= 10348 10175
imp 10453 89
all 10454
imp 10455 89
* 750 314
s 10457
* 10458 127
s 10459
= 10353 10460
imp 10461 89
all 10462
imp 10463 89
* 10460 5
= 10353 10465
imp 10466 89
all 10467
imp 10468 89
imp 10464 10469
= 10382 17
imp 10471 89
all 10472
imp 10473 89
= 10382 69
imp 10475 89
all 10476
imp 10477 89
imp 10474 10478
all 10479
spec 895 10104 2020
spec 10480 10107 10481
spec 10470 10368 10482
* 6 314
s 10484
* 10485 1
= 10486 10460
imp 10487 89
all 10488
imp 10489 89
imp 1703 10490
spec 10491 5 2020
mp 1069 10492 2020
mp 10456 10483 10493
mp 10352 10452 10494
intro 10495
intro 10496
gen 10497
gen 10498
mp 10190 10347 10499
intro 10500
mp 10193 10199 10501
intro 10502
mp 10160 2020 10503
intro 10504
gen 10505
mp 10115 10138 10506
intro 10507
dne 10508
intro 10509
intro 10510
intro 10511
gen 10512
gen 10513
gen 10514
gen 10515
mp 1108 10102 10516
intro 10517
mp 664 2020 2020
intro 10519
intro 10520
mp 672 2020 10521
intro 10522
dne 10523
mp 664 2020 10524
mp 670 2020 2020
intro 10526
intro 10527
mp 672 2020 10528
intro 10529
dne 10530
+ 400 17
= 10532 10143
imp 10533 89
all 10534
imp 10535 89
= 10314 17
imp 10537 89
all 10538
+ 314 112
+ 9530 127
= 10540 10541
imp 10542 89
all 10543
imp 10544 89
* 8 9494
+ 10546 112
= 10532 10547
spec 10543 8 2020
* 18 9525
+ 10550 127
= 5850 10551
* 5 9494
+ 10553 112
= 1 314
refl 400
law 10556
subst 10555 400 10554 2020 10557
* 17 9525
+ 10559 127
+ 10560 1
= 10561 10551
* 9525 5
= 1 10563
refl 10314
law 10565
subst 10564 10314 17 2020 10566
subst 3985 17 10314 10567 3987
+ 10560 10563
= 10569 1
* 127 266
* 1 10571
* 5 10571
+ 267 112
+ 10573 10574
+ 5 10575
+ 3544 10576
+ 10572 10577
+ 1 10578
= 1 10551
= 10551 1
+ 10573 267
+ 5 10582
+ 3544 10583
+ 10572 10584
+ 1 10585
+ 10586 112
* 266 400
* 5 10588
* 17 10588
+ 10590 6245
+ 17 10591
+ 693 10592
+ 10589 10593
+ 5 10594
+ 10595 127
= 10596 1
+ 10585 112
+ 1 10598
+ 10594 127
+ 5 10600
= 10601 8
= 10600 1
+ 10584 112
+ 10572 10604
+ 10593 127
+ 10589 10606
+ 10589 1
= 10607 10608
= 10606 1
+ 10583 112
+ 3544 10611
+ 10592 127
+ 693 10613
= 10614 3809
= 10613 1
+ 10582 112
+ 5 10617
+ 10591 127
+ 17 10619
= 10620 25
+ 10591 1
+ 6245 1
+ 10590 10623
= 10622 10624
* 400 314
* 112 10626
+ 10627 5
+ 10628 1
+ 10627 8
= 10629 10630
all 10631
spec 23 10573 2020
spec 10632 267 10633
spec 10625 112 10634
refl 10618
law 10636
subst 10621 10617 10575 10635 10637
+ 10592 1
+ 17 10622
= 10639 10640
+ 112 8
= 159 10642
all 10643
spec 23 5 2020
spec 10644 10582 10645
spec 10641 112 10646
subst 10616 10618 10576 10638 10647
refl 10612
law 10649
subst 10615 10611 10576 10648 10650
+ 10593 1
+ 693 10639
= 10652 10653
+ 3776 5
+ 10655 1
+ 3776 8
= 10656 10657
all 10658
spec 23 3544 2020
spec 10659 10583 10660
spec 10654 112 10661
subst 10610 10612 10577 10651 10662
refl 10605
law 10664
subst 10609 10604 10577 10663 10665
+ 10594 1
+ 10589 10652
= 10667 10668
* 17 10626
+ 10670 5
+ 10671 1
+ 10670 8
= 10672 10673
all 10674
spec 23 10572 2020
spec 10675 10584 10676
spec 10669 112 10677
subst 10603 10605 10578 10666 10678
refl 10599
law 10680
subst 10602 10598 10578 10679 10681
+ 10595 1
+ 5 10667
= 10683 10684
spec 23 1 2020
spec 22 10585 10686
spec 10685 112 10687
subst 10597 10599 10579 10682 10688
+ 1 127
= 10551 10690
= 10550 1
+ 10571 266
+ 51 10693
* 13 10694
+ 5 17
+ 10588 400
+ 51 10697
* 10696 10698
= 10699 1
+ 10572 3544
+ 1 10701
+ 10702 10583
+ 10589 693
+ 5 10704
+ 10705 10592
= 10706 1
+ 10701 10583
+ 1 10708
+ 10704 10592
+ 5 10710
= 10711 8
+ 10704 1
+ 10589 3809
= 10713 10714
spec 10675 3544 10676
spec 10715 10583 10716
refl 10709
law 10718
subst 10712 10708 10585 10717 10719
+ 10705 1
+ 5 10713
= 10721 10722
spec 22 10701 10686
spec 10723 10583 10724
subst 10707 10709 10586 10720 10725
* 1 10694
* 5 10694
+ 10727 10728
* 5 10698
* 17 10698
+ 10730 10731
= 10732 1
+ 10702 10728
+ 10705 10731
= 10735 10721
= 10731 1
* 5 51
* 5 10693
+ 10738 10739
* 17 51
* 17 10697
+ 10741 10742
= 10743 1
+ 5 10739
+ 17 10742
= 10746 25
+ 10588 1
* 17 10748
+ 10590 70
= 10749 10750
* 112 8
+ 148 884
= 10752 10753
all 10754
spec 74 5 2020
spec 10755 10571 10756
spec 10751 266 10757
refl 10745
law 10759
subst 10747 10739 10582 10758 10760
+ 1 10742
= 10743 10762
refl 10740
law 10764
subst 10763 10738 5 5584 10765
subst 10744 10745 10583 10761 10766
* 17 223
+ 10741 70
= 10768 10769
spec 10755 51 10756
spec 10770 10693 10771
subst 10737 10740 10583 10767 10772
refl 10734
law 10774
subst 10736 10728 10583 10773 10775
+ 1 10731
= 10732 10777
= 10730 1
* 1 10693
+ 52 10780
* 5 10697
+ 10738 10782
= 10783 1
+ 1 10780
+ 5 10782
= 10786 8
* 5 10748
+ 10589 59
= 10788 10789
spec 74 1 2020
spec 73 10571 10791
spec 10790 266 10792
refl 10785
law 10794
subst 10787 10780 10701 10793 10795
+ 1 10782
= 10783 10797
spec 53 1 2020
refl 10781
law 10800
subst 10798 52 1 10799 10801
subst 10784 10785 10702 10796 10802
* 5 223
+ 10738 59
= 10804 10805
spec 73 51 10791
spec 10806 10693 10807
subst 10779 10781 10702 10803 10808
refl 10729
law 10810
subst 10778 10727 10702 10809 10811
subst 10733 10734 10703 10776 10812
* 10696 1
+ 59 70
= 10814 10815
spec 80 1 2020
spec 79 5 10817
spec 10816 10694 10818
subst 10700 10729 10703 10813 10819
subst 10700 10703 10586 10726 10820
* 13 9494
* 10696 9525
= 10823 10814
= 9525 1
+ 10693 51
+ 10697 51
= 10827 1
+ 51 266
+ 10571 10829
+ 10588 223
+ 51 10748
= 10831 10832
+ 10626 8
+ 10626 1
+ 5 10835
= 10834 10836
all 10837
spec 34 10571 2020
spec 10838 51 10839
spec 10833 266 10840
+ 10571 5893
+ 400 51
+ 10588 10843
= 10844 10748
+ 1 400
= 1704 10846
spec 15 266 2020
spec 10847 51 10848
refl 10842
law 10850
subst 10845 5893 10829 10849 10851
+ 10697 1
+ 10588 1704
= 10853 10854
+ 10626 5
+ 10856 1
= 10857 10834
all 10858
spec 23 10571 2020
spec 10859 266 10860
spec 10855 51 10861
subst 10828 10842 10830 10852 10862
subst 10828 10830 10694 10841 10863
s 10693
= 1 10827
+ 10693 0
s 10867
+ 10697 0
s 10869
= 10870 193
add0 10693
law 10872
refl 10868
law 10874
subst 10871 10867 10693 10873 10875
addS 10693 0
law 10877
subst 10828 10868 10865 10876 10878
refl 10826
law 10880
subst 10866 10826 10865 10879 10881
= 9525 193
= 9524 1
* 5879 266
* 10829 400
= 10886 1
+ 266 10571
spec 10847 10571 10848
+ 10235 10571
* 51 400
+ 10891 10588
+ 1 10588
= 10892 10893
spec 56 266 2020
refl 10890
law 10896
subst 10894 10235 266 10895 10897
* 10829 1
+ 55 5099
= 10899 10900
+ 51 5
* 10902 1
+ 55 59
= 10903 10904
all 10905
spec 80 51 2020
spec 10906 127 10907
spec 10901 266 10908
subst 10887 10890 10888 10898 10909
subst 10887 10888 10693 10889 10910
= 9524 3601
= 533 1
= 1 5893
= 5893 1
+ 127 0
s 10916
= 5511 193
add0 127
law 10919
refl 10917
law 10921
subst 10918 10916 127 10920 10922
addS 127 0
law 10924
subst 10915 10917 425 10923 10925
refl 5891
law 10927
subst 10914 5891 425 10926 10928
subst 10913 5891 5879 5896 10929
refl 9493
law 10931
subst 10912 425 5879 10930 10932
subst 10884 10885 10693 10911 10933
refl 9494
law 10935
subst 10883 9493 10693 10934 10936
subst 10825 10865 10826 10882 10937
subst 10825 10826 10694 10864 10938
refl 10822
law 10940
subst 10824 9494 10694 10939 10941
= 10550 9530
spec 10084 1 10085
refl 10546
law 10945
subst 10943 8 13 10944 10946
subst 10692 10822 10695 10942 10947
subst 10692 10695 10586 10821 10948
refl 10547
law 10950
subst 10691 10546 10586 10949 10951
subst 10581 10587 10579 10689 10952
subst 10580 10547 10579 10953 10951
+ 10576 10702
+ 6245 127
+ 10590 10956
+ 17 10957
+ 10958 10705
= 10959 1
+ 3544 10575
+ 10572 10961
+ 1 10962
+ 5 10963
+ 693 10957
+ 10589 10965
+ 5 10966
+ 17 10967
= 10968 1
+ 5 10962
+ 1 10970
+ 17 10966
+ 5 10972
= 10973 8
= 10972 1
+ 5 10961
+ 10572 10976
+ 17 10965
+ 10589 10978
= 10979 10608
+ 17 3809
+ 693 25
= 10981 10982
+ 5 113
= 10642 10984
all 10985
spec 34 5 2020
spec 10986 3544 10987
spec 10983 10575 10988
refl 10977
law 10990
subst 10980 10976 10577 10989 10991
+ 17 10608
+ 10589 25
= 10993 10994
spec 10986 10572 10987
spec 10995 10961 10996
subst 10975 10977 10578 10992 10997
refl 10971
law 10999
subst 10974 10970 10578 10998 11000
spec 10986 1 10987
spec 32 10962 11002
subst 10969 10971 10579 11001 11003
+ 10575 10702
+ 5 11005
+ 10957 10705
+ 17 11007
= 11008 25
= 11007 1
+ 3544 10574
+ 10572 11011
+ 1 11012
+ 10573 11013
+ 693 10956
+ 10589 11015
+ 5 11016
+ 10590 11017
= 11018 1
+ 10573 11012
+ 1 11020
+ 10590 11016
+ 5 11022
= 11023 8
= 11022 1
+ 10573 11011
+ 10572 11026
+ 10590 11015
+ 10589 11028
= 11029 10608
+ 10590 3809
+ 10590 1
+ 693 11032
= 11031 11033
+ 10627 1
+ 5 11035
= 10630 11036
all 11037
spec 34 10573 2020
spec 11038 3544 11039
spec 11034 10574 11040
refl 11027
law 11042
subst 11030 11026 10961 11041 11043
+ 10590 10608
+ 10589 11032
= 11045 11046
spec 11038 10572 11039
spec 11047 11011 11048
subst 11025 11027 10962 11044 11049
refl 11021
law 11051
subst 11024 11020 10962 11050 11052
+ 10590 8
+ 5 11032
= 11054 11055
spec 11038 1 11039
spec 11056 11012 11057
subst 11019 11021 10963 11053 11058
+ 10574 10702
+ 10573 11060
+ 10956 10705
+ 10590 11062
= 11063 11032
= 11062 1
+ 3544 112
+ 10572 11066
+ 1 11067
+ 267 11068
+ 693 127
+ 10589 11070
+ 5 11071
+ 6245 11072
= 11073 1
+ 267 11067
+ 1 11075
+ 6245 11071
+ 5 11077
= 11078 8
= 11077 1
+ 267 11066
+ 10572 11081
+ 6245 11070
+ 10589 11083
= 11084 10608
+ 6245 3809
+ 693 10623
= 11086 11087
+ 6459 8
+ 6459 1
+ 5 11090
= 11089 11091
all 11092
spec 34 267 2020
spec 11093 3544 11094
spec 11088 112 11095
refl 11082
law 11097
subst 11085 11081 11011 11096 11098
+ 6245 10608
+ 10589 10623
= 11100 11101
spec 11093 10572 11094
spec 11102 11066 11103
subst 11080 11082 11012 11099 11104
refl 11076
law 11106
subst 11079 11075 11012 11105 11107
+ 6245 8
+ 5 10623
= 11109 11110
spec 11093 1 11094
spec 11111 11067 11112
subst 11074 11076 11013 11108 11113
+ 112 10702
+ 267 11115
+ 127 10705
+ 6245 11117
= 11118 10623
= 11117 1
+ 112 10701
+ 1 11121
+ 127 10704
+ 5 11123
= 11124 8
= 11123 1
+ 112 3544
+ 10572 11127
+ 127 693
+ 10589 11129
= 11130 10608
= 128 10690
spec 15 112 2020
spec 11132 3544 11133
refl 11128
law 11135
subst 11131 11127 11066 11134 11136
+ 127 10608
+ 10589 128
= 11138 11139
+ 266 8
+ 5 1380
= 11141 11142
all 11143
spec 34 112 2020
spec 11144 10572 11145
spec 11140 3544 11146
subst 11126 11128 11067 11137 11147
refl 11122
law 11149
subst 11125 11121 11067 11148 11150
spec 11144 1 11145
spec 5886 10701 11152
subst 11120 11122 11068 11151 11153
refl 11116
law 11155
subst 11119 11115 11068 11154 11156
+ 10956 1
+ 6245 128
= 11158 11159
+ 6459 5
+ 11161 1
= 11162 11089
all 11163
spec 23 267 2020
spec 11164 112 11165
spec 11160 10702 11166
subst 11065 11116 11069 11157 11167
subst 11065 11069 11013 11114 11168
refl 11061
law 11170
subst 11064 11060 11013 11169 11171
+ 10957 1
+ 10590 11158
= 11173 11174
spec 10632 10574 10633
spec 11175 10702 11176
subst 11010 11061 11014 11172 11177
subst 11010 11014 10963 11059 11178
refl 11006
law 11180
subst 11009 11005 10963 11179 11181
+ 10958 1
+ 17 11173
= 11183 11184
spec 10644 10575 10645
spec 11185 10702 11186
subst 10960 11006 10964 11182 11187
subst 10960 10964 10579 11004 11188
+ 10576 10314
+ 10958 10563
= 11191 11183
= 10563 1
* 10694 1
* 10698 5
= 11195 1
* 10693 1
+ 55 11197
* 10697 5
+ 232 11199
= 11200 1
+ 1 11197
+ 5 11199
= 11203 8
= 11199 1
* 10571 1
+ 11206 5099
* 10588 5
* 400 5
+ 11208 11209
= 11210 1
+ 10572 5099
+ 10589 11209
= 11213 10608
* 400 1
= 11215 3601
spec 66 266 2020
spec 11216 1 11217
refl 11212
law 11219
subst 11214 5099 3544 11218 11220
+ 1 11209
= 11210 11222
= 11208 1
* 127 3544
* 266 693
= 11226 1
* 5755 266
* 267 1
* 5 5099
= 11229 11230
spec 85 127 5751
spec 11231 266 11232
* 5094 266
* 5766 400
= 11235 3601
= 5099 3544
spec 66 127 2020
spec 11237 1 11238
refl 11234
law 11240
subst 11236 5094 5755 11239 11241
= 1 11235
* 11209 1
* 400 59
= 11244 11245
all 11246
spec 86 127 2020
spec 11247 1 11248
spec 5769 266 11249
subst 11243 11234 11225 11250 11241
subst 11227 11234 11228 11242 11251
subst 11227 11228 10572 11233 11252
* 127 5099
* 266 11209
= 11255 5099
refl 11254
law 11257
subst 11256 5099 3544 11218 11258
* 10588 1
* 266 11215
= 11260 11261
spec 11247 266 11248
spec 11262 1 11263
subst 11224 11254 11225 11259 11264
subst 11224 11225 10572 11253 11265
refl 11207
law 11267
subst 11223 11206 10572 11266 11268
subst 11211 11212 10701 11221 11269
* 10697 1
+ 11260 11215
= 11271 11272
* 10856 1
* 10626 1
+ 11275 59
= 11274 11276
all 11277
spec 80 10571 2020
spec 11278 266 11279
spec 11273 1 11280
subst 11205 11207 10701 11270 11281
refl 11202
law 11283
subst 11204 11197 10701 11282 11284
+ 1 11199
= 11200 11286
spec 56 1 2020
refl 11198
law 11289
subst 11287 55 1 11288 11290
subst 11201 11202 10702 11285 11291
* 10698 1
+ 55 11271
= 11293 11294
spec 10906 10693 10907
spec 11295 1 11296
subst 11196 11198 10702 11292 11297
= 10563 64
subst 11299 9494 10694 10939 10566
subst 11193 11194 10702 11298 11300
refl 11190
law 11302
subst 11192 10314 10702 11301 11303
+ 1 10563
= 10569 11305
= 10560 1
= 10560 10690
= 10559 1
= 10559 70
refl 10553
law 11311
subst 11310 9494 10694 10939 11312
subst 11309 10728 10583 10773 11313
refl 10554
law 11315
subst 11308 10553 10583 11314 11316
subst 11307 10611 10576 10648 11317
+ 10554 10314
refl 11319
law 11320
subst 11306 10554 10576 11318 11321
subst 10570 11190 10955 11304 11322
subst 10570 10955 10579 11189 11323
subst 10570 10579 10547 10954 11324
subst 10562 10314 17 10568 11325
subst 10552 10554 400 10558 11326
mp 10548 10549 11327
intro 11328
mp 10545 2020 11329
intro 11330
gen 11331
mp 10539 2020 11332
intro 11333
dne 11334
mp 10536 2020 11335
intro 11336
gen 11337
mp 669 10531 11338
intro 11339
dne 11340
mp 1041 10525 11341
intro 11342
intro 11343
intro 11344
gen 11345
gen 11346
gen 11347
gen 11348
gen 11349
mp 1051 10518 11350
intro 11351
+ 5507 17
* 427 11353
+ 112 11354
= 11355 1
* 1 360
* 17 112
* 1 11358
* 112 112
* 17 11360
* 1 11361
+ 17 11358
+ 5 11363
+ 11362 11364
+ 11359 11365
+ 11357 11366
+ 64 11367
* 5 11353
+ 11369 112
* 11370 425
+ 11371 17
= 1 11372
= 11372 1
+ 11362 11363
+ 11359 11375
+ 11357 11376
+ 64 11377
+ 11378 5
* 5 7851
* 112 127
* 5 11381
* 127 127
* 112 11383
* 5 11384
+ 112 11381
+ 11385 11386
+ 11382 11387
+ 11380 11388
+ 1307 11389
+ 11390 17
= 11391 1
+ 11377 5
+ 64 11393
+ 11389 17
+ 1307 11395
+ 1307 1
= 11396 11397
= 11395 1
+ 11376 5
+ 11357 11400
+ 11388 17
+ 11380 11402
+ 11380 1
= 11403 11404
= 11402 1
+ 11375 5
+ 11359 11407
+ 11387 17
+ 11382 11409
+ 11382 1
= 11410 11411
= 11409 1
+ 11363 5
+ 11362 11414
+ 11386 17
+ 11385 11416
+ 11385 1
= 11417 11418
= 11416 1
+ 5 11358
+ 17 11421
+ 112 25
+ 17 113
= 11423 11424
spec 5887 5 5888
spec 11425 11358 11426
+ 11358 5
+ 17 11428
+ 11381 17
+ 112 11430
= 11431 113
+ 11381 1
+ 1 11381
= 11433 11434
spec 15 11358 2020
spec 11435 5 11436
refl 11429
law 11438
subst 11432 11428 11421 11437 11439
+ 11386 1
+ 112 11433
= 11441 11442
spec 5906 11358 5907
spec 11443 5 11444
subst 11420 11429 11422 11440 11445
subst 11420 11422 11364 11427 11446
refl 11415
law 11448
subst 11419 11414 11364 11447 11449
+ 11387 1
+ 11385 11441
= 11451 11452
* 266 266
* 127 11454
* 17 11455
+ 11456 5
+ 11457 1
+ 11456 8
= 11458 11459
all 11460
spec 23 11362 2020
spec 11461 11363 11462
spec 11453 5 11463
subst 11413 11415 11365 11450 11464
refl 11408
law 11466
subst 11412 11407 11365 11465 11467
+ 11388 1
+ 11382 11451
= 11469 11470
* 17 10571
+ 11472 5
+ 11473 1
+ 11472 8
= 11474 11475
all 11476
spec 23 11359 2020
spec 11477 11375 11478
spec 11471 5 11479
subst 11406 11408 11366 11468 11480
refl 11401
law 11482
subst 11405 11400 11366 11481 11483
+ 11389 1
+ 11380 11469
= 11485 11486
* 17 1219
+ 11488 5
+ 11489 1
+ 11488 8
= 11490 11491
all 11492
spec 23 11357 2020
spec 11493 11376 11494
spec 11487 5 11495
subst 11399 11401 11367 11484 11496
refl 11394
law 11498
subst 11398 11393 11367 11497 11499
+ 11390 1
+ 1307 11485
= 11501 11502
+ 11428 1
+ 11358 8
= 11504 11505
all 11506
spec 23 64 2020
spec 11507 11377 11508
spec 11503 5 11509
subst 11392 11394 11368 11500 11510
= 11372 42
= 11371 1
+ 11359 17
+ 64 11514
* 11515 5823
+ 11382 112
+ 1307 11517
* 11518 5879
= 11519 1
+ 64 11357
+ 11521 11376
+ 1307 11380
+ 11523 1
+ 1307 11404
= 11524 11525
spec 11507 11357 11508
spec 11526 11376 11527
* 64 5823
* 11514 5823
+ 11529 11530
* 1307 5879
* 11517 5879
+ 11532 11533
= 11534 1
+ 11521 11530
+ 11523 11533
= 11537 11524
= 11533 1
+ 11359 11362
+ 11540 11363
+ 11382 11385
+ 11542 1
+ 11382 11418
= 11543 11544
spec 11477 11362 11478
spec 11545 11363 11546
* 11359 5823
* 17 5823
+ 11548 11549
* 11382 5879
* 112 5879
+ 11551 11552
= 11553 1
+ 11540 11549
+ 11542 11552
= 11556 11543
= 11552 1
+ 10741 11358
* 112 51
+ 11560 11381
= 11561 11434
spec 53 17 2020
refl 11559
law 11564
subst 11562 10741 17 11563 11565
* 112 223
+ 11560 884
= 11567 11568
* 127 8
+ 5180 5094
= 11570 11571
all 11572
spec 74 17 2020
spec 11573 51 11574
spec 11569 112 11575
subst 11558 11559 11363 11566 11576
refl 11555
law 11578
subst 11557 11549 11363 11577 11579
+ 1 11552
= 11553 11581
= 11551 1
* 11359 51
* 11359 112
+ 11584 11585
* 11382 51
* 11382 127
+ 11587 11588
= 11589 1
+ 11359 11585
+ 11382 11588
= 11592 11411
= 11588 1
* 11358 112
* 1 11595
* 11381 127
* 5 11597
= 11598 59
* 11381 1
* 112 5094
= 11600 11601
all 5765
spec 86 17 2020
spec 11603 112 11604
spec 11602 112 11605
refl 11596
law 11607
subst 11599 11595 11361 11606 11608
* 11382 1
* 5 11600
= 11610 11611
spec 85 11358 5751
spec 11612 112 11613
subst 11594 11596 11362 11609 11614
refl 11591
law 11616
subst 11593 11585 11362 11615 11617
+ 1 11588
= 11589 11619
spec 53 11359 2020
refl 11586
law 11622
subst 11620 11584 11359 11621 11623
subst 11590 11591 11540 11618 11624
* 11382 223
+ 11587 11610
= 11626 11627
* 11472 8
* 11472 5
* 11472 1
+ 11630 11631
= 11629 11632
all 11633
spec 74 11359 2020
spec 11634 51 11635
spec 11628 112 11636
subst 11583 11586 11540 11625 11637
refl 11550
law 11639
subst 11582 11548 11540 11638 11640
subst 11554 11555 11541 11580 11641
* 11517 1
+ 11610 884
= 11643 11644
* 11473 1
+ 11631 59
= 11646 11647
all 11648
spec 80 11359 2020
spec 11649 17 11650
spec 11645 5823 11651
subst 11539 11550 11541 11642 11652
subst 11539 11541 11376 11547 11653
refl 11536
law 11655
subst 11538 11530 11376 11654 11656
+ 1 11533
= 11534 11658
= 11532 1
* 64 51
* 64 112
+ 11661 11662
* 1307 51
* 1307 127
+ 11664 11665
= 11666 1
+ 64 11662
+ 1307 11665
= 11669 11397
* 1307 1
* 5 70
= 11671 11672
spec 85 5 5751
spec 11673 112 11674
refl 11668
law 11676
subst 11670 11662 11357 11675 11677
+ 1 11665
= 11666 11679
spec 53 64 2020
refl 11663
law 11682
subst 11680 11661 64 11681 11683
subst 11667 11668 11521 11678 11684
* 1307 223
+ 11664 11671
= 11686 11687
* 11358 8
* 11358 5
* 11358 1
+ 11690 11691
= 11689 11692
all 11693
spec 74 64 2020
spec 11694 51 11695
spec 11688 112 11696
subst 11660 11663 11521 11685 11697
refl 11531
law 11699
subst 11659 11529 11521 11698 11700
subst 11535 11536 11522 11657 11701
* 11518 1
+ 11671 11643
= 11703 11704
* 11428 1
+ 11691 59
= 11706 11707
all 11708
spec 80 64 2020
spec 11709 11514 11710
spec 11705 5823 11711
subst 11520 11531 11522 11702 11712
subst 11520 11522 11378 11528 11713
* 11515 334
* 11518 425
= 11716 11703
= 425 1
spec 11132 51 11133
= 1 5891
= 5891 1
= 10917 193
add0 112
law 11723
refl 5858
law 11725
subst 11722 5617 112 11724 11726
addS 112 0
law 11728
subst 11721 5858 334 11727 11729
refl 5854
law 11731
subst 11720 5854 334 11730 11732
subst 11718 5854 5823 11719 11733
refl 11715
law 11735
subst 11717 334 5823 11734 11736
* 1 425
= 11371 11738
= 11370 1
+ 64 11359
+ 11741 17
+ 1307 11382
+ 11743 1
+ 1307 11411
= 11744 11745
spec 11507 11359 11508
spec 11746 17 11747
= 11370 5850
= 11369 1
* 1 11421
* 5 25
+ 1307 59
= 11752 11753
spec 73 5 10791
spec 11754 11358 11755
= 11369 59
= 11353 1
= 11353 42
spec 5756 17 5757
refl 1020
law 11761
subst 11759 934 11358 11760 11762
subst 11758 11428 11421 11437 11763
refl 1023
law 11765
subst 11757 1020 11421 11764 11766
subst 11750 11751 11741 11756 11767
refl 1024
law 11769
subst 11749 1023 11741 11768 11770
subst 11740 11742 11515 11748 11771
refl 1025
law 11773
subst 11739 1024 11515 11772 11774
subst 11513 11715 11516 11737 11775
subst 11513 11516 11378 11714 11776
refl 1026
law 11778
subst 11512 1025 11378 11777 11779
subst 11374 11379 11368 11511 11780
subst 11373 1026 11368 11781 11779
+ 11362 11421
+ 11359 11783
+ 11357 11784
+ 64 11785
+ 17 11786
+ 17 11381
+ 11385 11788
+ 11382 11789
+ 11380 11790
+ 1307 11791
+ 112 11792
= 11793 1
+ 17 11785
+ 64 11795
+ 112 11791
+ 1307 11797
= 11798 11397
= 11797 1
+ 17 11784
+ 11357 11801
+ 112 11790
+ 11380 11803
= 11804 11404
= 11803 1
+ 17 11783
+ 11359 11807
+ 112 11789
+ 11382 11809
= 11810 11411
= 11809 1
+ 11362 11422
+ 112 11788
+ 11385 11814
= 11815 11418
refl 11813
law 11817
subst 11816 11422 11364 11427 11818
+ 112 11418
+ 11385 113
= 11820 11821
spec 5887 11362 5888
spec 11822 11421 11823
subst 11812 11813 11365 11819 11824
refl 11808
law 11826
subst 11811 11807 11365 11825 11827
+ 112 11411
+ 11382 113
= 11829 11830
spec 5887 11359 5888
spec 11831 11783 11832
subst 11806 11808 11366 11828 11833
refl 11802
law 11835
subst 11805 11801 11366 11834 11836
+ 112 11404
+ 11380 113
= 11838 11839
spec 5887 11357 5888
spec 11840 11784 11841
subst 11800 11802 11367 11837 11842
refl 11796
law 11844
subst 11799 11795 11367 11843 11845
+ 112 11397
+ 1307 113
= 11847 11848
spec 5887 64 5888
spec 11849 11785 11850
subst 11794 11796 11368 11846 11851
= 11355 113
= 11354 1
+ 1 800
+ 51 11855
* 11856 11421
+ 5 457
+ 51 11858
* 11859 11788
= 11860 1
+ 11357 11540
+ 64 11862
+ 11421 11863
+ 11380 11542
+ 1307 11865
+ 11788 11866
= 11867 1
+ 11362 11358
+ 11359 11869
+ 11357 11870
+ 64 11871
+ 5 11872
+ 11385 11381
+ 11382 11874
+ 11380 11875
+ 1307 11876
+ 17 11877
= 11878 1
+ 5 11871
+ 64 11880
+ 17 11876
+ 1307 11882
= 11883 11397
= 11882 1
+ 5 11870
+ 11357 11886
+ 17 11875
+ 11380 11888
= 11889 11404
= 11888 1
+ 5 11869
+ 11359 11892
+ 17 11874
+ 11382 11894
= 11895 11411
+ 17 11418
+ 11385 25
= 11897 11898
spec 10986 11362 10987
spec 11899 11358 11900
refl 11893
law 11902
subst 11896 11892 11783 11901 11903
+ 17 11411
+ 11382 25
= 11905 11906
spec 10986 11359 10987
spec 11907 11869 11908
subst 11891 11893 11784 11904 11909
refl 11887
law 11911
subst 11890 11886 11784 11910 11912
+ 17 11404
+ 11380 25
= 11914 11915
spec 10986 11357 10987
spec 11916 11870 11917
subst 11885 11887 11785 11913 11918
refl 11881
law 11920
subst 11884 11880 11785 11919 11921
+ 17 11397
+ 1307 25
= 11923 11924
spec 10986 64 10987
spec 11925 11871 11926
subst 11879 11881 11786 11922 11927
+ 11358 11863
+ 5 11929
+ 11381 11866
+ 17 11931
= 11932 25
= 11931 1
+ 11358 11862
+ 64 11935
+ 11381 11865
+ 1307 11937
= 11938 11397
= 11937 1
+ 11358 11540
+ 11357 11941
+ 11381 11542
+ 11380 11943
= 11944 11404
= 11943 1
+ 11358 11362
+ 11359 11947
+ 11381 11385
+ 11382 11949
= 11950 11411
spec 11435 11362 11436
refl 11948
law 11953
subst 11951 11947 11869 11952 11954
+ 11381 11411
+ 11382 11433
= 11956 11957
+ 10571 8
+ 10571 1
+ 5 11960
= 11959 11961
all 11962
spec 34 11358 2020
spec 11963 11359 11964
spec 11958 11362 11965
subst 11946 11948 11870 11955 11966
refl 11942
law 11968
subst 11945 11941 11870 11967 11969
+ 11381 11404
+ 11380 11433
= 11971 11972
spec 11963 11357 11964
spec 11973 11540 11974
subst 11940 11942 11871 11970 11975
refl 11936
law 11977
subst 11939 11935 11871 11976 11978
+ 11381 11397
+ 1307 11433
= 11980 11981
spec 11963 64 11964
spec 11982 11862 11983
subst 11934 11936 11872 11979 11984
refl 11930
law 11986
subst 11933 11929 11872 11985 11987
+ 11788 1
+ 17 11433
= 11989 11990
spec 10644 11358 10645
spec 11991 11863 11992
subst 11868 11930 11873 11988 11993
subst 11868 11873 11786 11928 11994
* 51 11421
* 11855 11421
+ 11996 11997
* 51 11788
* 11858 11788
+ 11999 12000
= 12001 1
+ 11421 11997
+ 11788 12000
= 12004 11989
= 12000 1
+ 11357 11362
+ 11741 12007
+ 11380 11385
+ 11743 12009
= 12010 1
+ 11359 12007
+ 64 12012
+ 11382 12009
+ 1307 12014
= 12015 11397
+ 11382 11404
+ 11380 11411
= 12017 12018
+ 11472 1
+ 5 12020
= 11475 12021
all 12022
spec 34 11359 2020
spec 12023 11357 12024
spec 12019 11362 12025
refl 12013
law 12027
subst 12016 12012 11862 12026 12028
spec 11746 12007 11747
subst 12011 12013 11863 12029 12030
* 800 11421
+ 11751 12032
* 5 11788
* 457 11788
+ 12034 12035
= 12036 1
+ 11741 12032
+ 11743 12035
= 12039 11744
= 12035 1
* 800 5
* 800 11358
+ 12042 12043
* 457 17
* 457 11381
+ 12045 12046
= 12047 1
+ 11357 12043
+ 11380 12046
= 12050 11404
= 12046 1
* 112 11358
* 1 12053
* 127 11381
* 5 12055
= 12056 59
= 12055 1
* 934 112
* 5507 127
= 12060 5755
refl 12059
law 12062
subst 12061 934 11358 11760 12063
= 1 12060
* 5507 1
* 127 884
= 12066 12067
spec 5770 17 5771
spec 12068 112 12069
subst 12065 12059 12053 12070 12063
subst 12058 12059 11595 12064 12071
subst 12058 11595 11361 11606 12072
refl 12054
law 12074
subst 12057 12053 11361 12073 12075
spec 5750 11358 5752
subst 12052 12054 11362 12076 12077
refl 12049
law 12079
subst 12051 12043 11362 12078 12080
+ 1 12046
= 12047 12082
= 12045 1
* 1 148
* 5 146
= 12086 59
spec 5756 5 5757
refl 12085
law 12089
subst 12087 148 360 12088 12090
spec 5750 5 5752
subst 12084 12085 11357 12091 12092
refl 12044
law 12094
subst 12083 12042 11357 12093 12095
subst 12048 12049 12007 12081 12096
* 457 25
+ 12045 5748
= 12098 12099
* 7427 8
* 7427 5
* 7427 1
+ 12102 12103
= 12101 12104
all 12105
spec 74 800 2020
spec 12106 5 12107
spec 12100 11358 12108
subst 12041 12044 12007 12097 12109
refl 12038
law 12111
subst 12040 12032 12007 12110 12112
+ 1 12035
= 12036 12114
refl 12033
law 12116
subst 12115 11751 11741 11756 12117
subst 12037 12038 12008 12113 12118
* 11858 1
+ 59 5748
= 12120 12121
spec 79 800 10817
spec 12122 11421 12123
subst 12006 12033 12008 12119 12124
subst 12006 12008 11863 12031 12125
refl 12003
law 12127
subst 12005 11997 11863 12126 12128
+ 1 12000
= 12001 12130
= 11999 1
* 51 11358
+ 232 12133
* 51 11381
+ 8025 12135
= 12136 1
+ 5 12133
+ 17 12135
= 12139 25
spec 56 11358 2020
refl 12138
law 12142
subst 12140 12133 11358 12141 12143
+ 1 12135
= 12136 12145
spec 56 5 2020
refl 12134
law 12148
subst 12146 232 5 12147 12149
subst 12137 12138 11421 12144 12150
* 51 25
+ 8025 55
= 12152 12153
* 51 8
+ 232 55
= 12155 12156
all 12157
spec 74 51 2020
spec 12158 5 12159
spec 12154 11358 12160
subst 12132 12134 11421 12151 12161
refl 11998
law 12163
subst 12131 11996 11421 12162 12164
subst 12002 12003 11864 12129 12165
* 11859 1
+ 55 12120
= 12167 12168
spec 10906 11855 10907
spec 12169 11421 12170
subst 11861 11998 11864 12166 12171
subst 11861 11864 11786 11995 12172
* 11856 1020
* 11859 11353
= 12175 12167
refl 12174
law 12177
subst 12176 1020 11421 11764 12178
* 1 11353
= 11354 12180
= 427 1
+ 11855 51
+ 11858 51
= 12184 1
+ 51 800
+ 1 12186
+ 5 223
+ 51 8
= 12188 12189
spec 34 1 2020
spec 33 51 12191
spec 12190 800 12192
+ 800 51
+ 1 12194
+ 457 51
+ 5 12196
= 12197 8
+ 1 457
= 7422 12199
spec 15 800 2020
spec 12200 51 12201
refl 12195
law 12203
subst 12198 12194 12186 12202 12204
+ 11858 1
+ 5 7422
= 12206 12207
spec 22 800 10686
spec 12208 51 12209
subst 12185 12195 12187 12205 12210
subst 12185 12187 11856 12193 12211
s 11855
= 1 12184
+ 11855 0
s 12215
+ 11858 0
s 12217
= 12218 193
add0 11855
law 12220
refl 12216
law 12222
subst 12219 12215 11855 12221 12223
addS 11855 0
law 12225
subst 12185 12216 12213 12224 12226
refl 12183
law 12228
subst 12214 12183 12213 12227 12229
= 427 193
= 426 1
* 5823 1
* 5879 5
= 12234 1
+ 55 884
+ 232 5180
= 12237 1
+ 1 884
+ 5 5180
= 12240 8
refl 12239
law 12242
subst 12241 884 800 5758 12243
+ 1 5180
= 12237 12245
refl 12236
law 12247
subst 12246 55 1 11288 12248
subst 12238 12239 11855 12244 12249
* 5879 1
+ 55 5094
= 12251 12252
spec 10906 112 10907
spec 12253 1 12254
subst 12235 12236 11855 12250 12255
= 426 64
refl 618
law 12258
subst 12257 334 5823 11734 12259
subst 12232 12233 11855 12256 12260
refl 1019
law 12262
subst 12231 618 11855 12261 12263
subst 12182 12213 12183 12230 12264
subst 12182 12183 11856 12212 12265
refl 1021
law 12267
subst 12181 1019 11856 12266 12268
subst 11854 12174 11857 12179 12269
subst 11854 11857 11786 12173 12270
refl 1022
law 12272
subst 11853 1021 11786 12271 12273
subst 11356 11787 11368 11852 12274
subst 11356 11368 1026 11782 12275
gen 12276
gen 12277
gen 12278
gen 12279
mp 1031 11352 12280
intro 12281
imp 1000 10111
all 12283
imp 12284 89
all 12285
imp 12286 89
imp 204 12287
all 12288
spec 12288 1 2020
spec 92 1 2020
mp 92 12290 12291
intro 12292
imp 630 10111
all 12294
imp 12295 89
all 12296
imp 12297 89
imp 219 12298
imp 12288 12299
all 12300
= 7 0
imp 12302 89
all 12303
imp 12304 89
imp 12305 1009
all 12306
imp 12307 89
all 12308
imp 12309 89
imp 97 12310
ind 12288
* 6 112
s 12313
* 12314 1
* 252 0
s 12316
= 12315 12317
imp 12318 89
all 12319
imp 12320 89
imp 12305 12321
all 12322
spec 12308 0 2020
imp 97 186
imp 250 12325
spec 4545 0 4546
spec 12326 1 12327
mp 12305 12328 2020
mp 97 12329 2963
mp 180 4536 12330
intro 12331
dne 12332
intro 12333
gen 12334
mp 12323 12324 12335
intro 12336
intro 12337
mp 12311 12312 12338
spec 10047 5 10048
mp 102 12340 10050
mp 219 12341 2020
mp 204 2020 12342
= 7 425
imp 12344 89
all 12345
imp 12346 89
* 9525 17
s 12348
= 10121 12349
imp 12350 89
all 12351
imp 12352 89
imp 12347 12353
all 12354
imp 12355 89
all 12356
imp 12357 89
* 961 5
= 12359 10315
imp 12360 89
all 12361
imp 12362 89
imp 12363 89
all 12364
* 1071 5
= 12366 10327
imp 12367 89
all 12368
imp 12369 89
imp 12370 89
all 12371
imp 12372 89
imp 1465 12373
imp 3178 12374
imp 9523 12375
imp 1639 12376
imp 9106 9573
imp 227 12378
all 12379
* 1148 5
s 10353
= 12381 12382
imp 12383 89
all 12384
imp 12385 89
imp 12386 89
all 12387
imp 12388 89
imp 219 12389
imp 9654 12390
imp 12380 12391
imp 9569 12392
all 12393
= 59 405
imp 12395 89
all 12396
imp 12397 89
imp 564 12398
imp 227 12399
all 12400
* 1180 5
* 8839 1
s 12403
= 12402 12404
imp 12405 89
all 12406
imp 12407 89
imp 12408 89
all 12409
imp 12410 89
imp 219 12411
imp 956 12412
imp 12401 12413
imp 4158 12414
all 12415
all 12416
spec 977 112 2020
spec 12417 17 12418
spec 12394 17 12419
spec 12377 5 12420
mp 945 12421 2020
mp 952 12422 2020
mp 2884 12423 3214
mp 1201 12424 2020
= 7 533
imp 12426 89
all 12427
imp 12428 89
* 10458 17
s 12430
= 10486 12431
imp 12432 89
all 12433
imp 12434 89
imp 12429 12435
all 12436
imp 12437 89
all 12438
imp 12439 89
= 7 750
imp 12441 89
all 12442
imp 12443 89
* 9797 1
* 9828 17
s 12446
= 12445 12447
imp 12448 89
all 12449
imp 12450 89
imp 12444 12451
all 12452
imp 12453 89
all 12454
imp 12455 89
* 127 12431
+ 12457 17
* 10458 12458
s 12459
= 10486 12460
imp 12461 89
all 12462
imp 12463 89
imp 12429 12464
all 12465
* 17 10315
+ 12467 1
spec 12454 12468 2020
* 1180 1
= 12470 5
imp 12471 89
all 12472
imp 12473 89
s 10563
* 10175 12475
* 112 12475
+ 12477 5
* 9525 12478
s 12479
= 1 12460
* 10458 1
s 12482
* 127 12483
+ 12484 1
* 10458 12485
s 12486
* 10460 12483
= 12487 12488
* 9828 1
s 12490
* 5 12491
+ 12492 1
* 9828 12493
s 12494
* 9828 5
s 12496
* 12497 12491
= 12495 12498
all 12499
spec 988 9525 2020
spec 12500 112 12501
spec 12489 5 12502
refl 12480
law 12504
subst 12481 12480 12476 12503 12505
imp 6767 89
* 10460 12431
= 10486 12508
imp 12509 89
all 12510
imp 12511 89
* 9828 266
s 12513
= 12470 12514
imp 12515 89
all 12516
imp 12517 89
* 12514 5
= 12470 12519
imp 12520 89
all 12521
imp 12522 89
imp 12518 12523
= 10410 17
imp 12525 89
all 12526
imp 12527 89
= 10410 69
imp 12529 89
all 12530
imp 12531 89
imp 12528 12532
all 12533
* 193 400
s 12535
spec 895 12536 2020
spec 12534 10175 12537
spec 12524 12475 12538
= 12445 12514
imp 12540 89
all 12541
imp 12542 89
imp 1703 12543
spec 12544 1 2020
spec 210 1 2020
spec 209 127 12546
spec 898 1 2020
spec 897 127 12548
mp 12429 12549 2020
mp 4356 12547 12550
mp 12507 12551 2020
mp 1379 12545 12552
mp 10490 12539 12553
mp 12512 2020 12554
intro 12555
* 9828 112
s 12557
* 12514 12558
= 12445 12559
imp 12560 89
all 12561
imp 12562 89
subst 3481 1 127 2020 3518
* 750 405
s 12565
* 12566 1
= 12567 5
imp 12568 89
all 12569
imp 12570 89
* 12475 10175
= 1 12508
* 10460 1
* 1 10460
= 12574 12575
spec 66 10175 2020
spec 12576 12475 12577
refl 12476
law 12579
subst 12573 12476 12572 12578 12580
* 8809 1
= 12582 12431
imp 12583 89
all 12584
imp 12585 89
= 12567 12558
imp 12587 89
all 12588
imp 12589 89
* 12558 5
= 12567 12591
imp 12592 89
all 12593
imp 12594 89
imp 12590 12595
* 3238 513
s 12597
* 12598 1
= 12599 17
imp 12600 89
all 12601
imp 12602 89
= 12599 69
imp 12604 89
all 12605
imp 12606 89
imp 12603 12607
all 12608
spec 895 8780 2020
spec 12609 12475 12610
spec 12596 10175 12611
* 8780 17
= 12613 12475
spec 12584 17 2020
mp 12614 12615 2020
intro 12616
mp 12586 12612 12617
subst 12571 12572 12476 12581 12618
subst 12563 127 1 12564 12619
mp 12512 2020 12620
intro 12621
mp 12507 12556 12622
intro 12623
dne 12624
subst 12474 12476 12480 12506 12625
intro 12626
gen 12627
mp 12466 12469 12628
intro 12629
mp 12456 2020 12630
intro 12631
gen 12632
mp 12362 2020 12633
intro 12634
dne 12635
mp 12440 2020 12636
intro 12637
gen 12638
mp 12365 12425 12639
intro 12640
dne 12641
mp 12358 2020 12642
intro 12643
gen 12644
mp 12286 12343 12645
intro 12646
dne 12647
intro 12648
intro 12649
gen 12650
mp 12301 12339 12651
mp 12289 12293 12652
intro 12653
intro 12654
gen 12655
gen 12656
mp 1018 12282 12657
intro 12658
s 148
* 17 12660
+ 12661 5
* 112 12662
s 12663
= 12664 1
* 17 17
* 5 12666
* 1 12667
+ 6429 1307
+ 12668 12669
+ 51 12670
s 934
* 12672 12660
= 1 12673
= 12673 1
+ 51 1307
+ 51 6429
* 12676 12677
+ 51 11358
+ 51 360
* 12679 12680
= 12681 1
+ 12668 1307
+ 12677 12683
* 5 11361
+ 12685 11358
+ 12680 12686
= 12687 1
+ 6429 12683
+ 51 12689
+ 360 12686
+ 51 12691
= 12692 223
+ 12685 1
+ 360 12694
+ 360 1
+ 12685 12696
= 12695 12697
+ 7851 8
+ 7851 1
+ 5 12700
= 12699 12701
all 12702
spec 34 6429 2020
spec 12703 12668 12704
spec 12698 1307 12705
refl 12690
law 12707
subst 12693 12689 12670 12706 12708
+ 12680 1
+ 51 12696
= 12710 12711
+ 10902 1
= 12713 12189
all 12714
spec 23 51 2020
spec 12715 6429 12716
spec 12712 12683 12717
subst 12688 12690 12671 12709 12718
* 51 12677
* 1307 12677
+ 12720 12721
* 51 12680
* 11358 12680
+ 12723 12724
= 12725 1
+ 12677 12721
+ 12680 12724
= 12728 12710
= 12724 1
+ 1307 12668
+ 11358 1
+ 1 11358
= 12732 12733
spec 15 1307 2020
spec 12734 12668 12735
* 1307 6429
+ 11664 12737
* 11358 51
* 11358 360
+ 12739 12740
= 12741 1
+ 1307 12737
+ 11358 12740
= 12744 12732
= 12740 1
* 1 12666
* 5 12747
* 5 11360
* 17 12749
= 12750 1
* 64 12666
spec 11673 12666 11674
* 59 12666
* 69 11360
* 1 11360
= 12755 12756
= 70 6429
spec 66 5 2020
spec 12758 1 12759
refl 12754
law 12761
subst 12757 59 64 12760 12762
= 1 12755
* 148 1
* 112 59
= 12765 12766
all 12767
spec 86 5 2020
spec 12768 1 12769
spec 84 12666 12770
subst 12764 12754 12748 12771 12762
subst 12751 12754 12752 12763 12772
subst 12751 12752 12668 12753 12773
* 17 6429
* 5 12775
* 112 360
* 17 12777
= 12778 70
= 12777 1
* 6429 17
* 360 1
* 5 884
= 12782 12783
spec 85 17 5751
spec 12784 17 12785
* 70 17
* 148 112
= 12788 800
= 884 800
spec 66 17 2020
spec 12790 1 12791
refl 12787
law 12793
subst 12789 70 6429 12792 12794
= 1 12788
spec 11603 1 11604
spec 12767 17 12797
subst 12796 12787 12775 12798 12794
subst 12780 12787 12781 12795 12799
subst 12780 12781 12747 12786 12800
refl 12776
law 12802
subst 12779 12775 12747 12801 12803
* 17 884
= 11691 12805
spec 12768 17 12769
spec 12806 6429 12807
subst 12746 12776 12748 12804 12808
subst 12746 12748 12668 12774 12809
refl 12743
law 12811
subst 12745 12737 12668 12810 12812
+ 1 12740
= 12741 12814
spec 53 1307 2020
refl 12738
law 12817
subst 12815 11664 1307 12816 12818
subst 12742 12743 12731 12813 12819
* 11358 223
+ 12739 11691
= 12821 12822
* 11381 8
* 11381 5
+ 12825 11600
= 12824 12826
all 12827
spec 74 1307 2020
spec 12828 51 12829
spec 12823 6429 12830
subst 12730 12738 12731 12820 12831
subst 12730 12731 12683 12736 12832
refl 12727
law 12834
subst 12729 12721 12683 12833 12835
+ 1 12724
= 12725 12837
= 12723 1
* 51 51
* 51 6429
+ 12840 12841
* 51 360
+ 12840 12843
= 12844 1
+ 51 12841
+ 51 12843
= 12847 223
spec 56 6429 2020
refl 12846
law 12850
subst 12848 12841 6429 12849 12851
+ 1 12843
= 12844 12853
spec 56 51 2020
refl 12842
law 12856
subst 12854 12840 51 12855 12857
subst 12845 12846 12677 12852 12858
* 51 223
+ 12840 55
= 12860 12861
spec 12158 51 12159
spec 12862 6429 12863
subst 12839 12842 12677 12859 12864
refl 12722
law 12866
subst 12838 12720 12677 12865 12867
subst 12726 12727 12684 12836 12868
* 12679 1
+ 55 11691
= 12870 12871
spec 10906 1307 10907
spec 12872 12677 12873
subst 12682 12722 12684 12869 12874
subst 12682 12684 12671 12719 12875
* 12676 979
* 12679 12660
= 12878 12870
= 12660 1
+ 6429 51
+ 1 360
= 12696 12882
spec 15 6429 2020
spec 12883 51 12884
s 6429
+ 360 51
= 1 12887
= 12887 1
+ 6429 0
s 12890
+ 360 0
s 12892
= 12893 193
add0 6429
law 12895
refl 12891
law 12897
subst 12894 12890 6429 12896 12898
addS 6429 0
law 12900
subst 12889 12891 12886 12899 12901
refl 12881
law 12903
subst 12888 12881 12886 12902 12904
= 12660 193
refl 979
law 12907
subst 12906 70 6429 12792 12908
subst 12880 12886 12881 12905 12909
subst 12880 12881 12677 12885 12910
refl 12877
law 12912
subst 12879 979 12677 12911 12913
* 1 12660
= 12673 12915
= 12672 1
+ 1307 51
spec 12734 51 12735
s 1307
+ 11358 51
= 1 12921
= 12921 1
+ 1307 0
s 12924
+ 11358 0
s 12926
= 12927 193
add0 1307
law 12929
refl 12925
law 12931
subst 12928 12924 1307 12930 12932
addS 1307 0
law 12934
subst 12923 12925 12920 12933 12935
refl 12918
law 12937
subst 12922 12918 12920 12936 12938
= 12672 193
spec 12790 5 12791
refl 984
law 12942
subst 12940 69 1307 12941 12943
subst 12917 12920 12918 12939 12944
subst 12917 12918 12676 12919 12945
refl 985
law 12947
subst 12916 984 12676 12946 12948
subst 12675 12877 12678 12914 12949
subst 12675 12678 12671 12876 12950
subst 12674 985 12671 12951 12948
+ 12670 51
+ 360 11358
+ 12685 12954
+ 12955 51
= 12956 1
+ 51 12669
+ 12668 12958
+ 12685 223
+ 51 12694
= 12960 12961
* 17 11384
+ 12963 8
+ 12963 1
+ 5 12965
= 12964 12966
all 12967
spec 34 12668 2020
spec 12968 51 12969
spec 12962 12669 12970
+ 12669 51
+ 12668 12972
+ 12954 51
+ 12685 12974
= 12975 12694
= 12974 1
+ 6429 12676
+ 360 223
= 12979 12711
spec 12703 51 12704
spec 12980 1307 12981
+ 6429 12918
+ 360 12921
= 12984 12696
refl 12983
law 12986
subst 12985 12918 12676 12919 12987
+ 12954 1
+ 360 12732
= 12989 12990
+ 7851 5
+ 12992 1
= 12993 12699
all 12994
spec 23 6429 2020
spec 12995 1307 12996
spec 12991 51 12997
subst 12977 12983 12978 12988 12998
subst 12977 12978 12958 12982 12999
refl 12973
law 13001
subst 12976 12972 12958 13000 13002
+ 12955 1
+ 12685 12989
= 13004 13005
+ 12963 5
+ 13007 1
= 13008 12964
all 13009
spec 23 12668 2020
spec 13010 12669 13011
spec 13006 51 13012
subst 12957 12973 12959 13003 13013
subst 12957 12959 12671 12971 13014
s 12670
= 1 12956
+ 12670 0
s 13018
+ 12955 0
s 13020
= 13021 193
add0 12670
law 13023
refl 13019
law 13025
subst 13022 13018 12670 13024 13026
addS 12670 0
law 13028
subst 12957 13019 13016 13027 13029
refl 12953
law 13031
subst 13017 12953 13016 13030 13032
= 12664 193
= 12663 1
* 1 1307
+ 13036 5
+ 1 13037
* 17 13038
* 5 11358
+ 13040 17
+ 5 13041
* 112 13042
= 13043 1
* 17 13037
+ 70 13045
* 112 13041
+ 148 13047
= 13048 1
+ 6429 13045
+ 360 13047
= 13051 12696
= 13047 1
* 17 13036
+ 13054 69
* 112 13040
+ 13056 934
= 13057 1
+ 12668 69
+ 12685 934
= 13060 12694
refl 13059
law 13062
subst 13061 69 1307 12941 13063
+ 1 934
= 13057 13065
= 13056 1
* 17 1307
* 1 13068
* 5 12053
= 13070 59
= 12053 1
* 1307 17
spec 12806 17 12807
* 69 17
= 12059 800
refl 13075
law 13077
subst 13076 69 1307 12941 13078
= 1 12059
* 934 1
* 112 70
= 13081 13082
spec 11603 5 11604
spec 13083 17 13084
subst 13080 13075 13068 13085 13078
subst 13072 13075 13073 13079 13086
subst 13072 13073 12667 13074 13087
refl 13069
law 13089
subst 13071 13068 12667 13088 13090
* 6429 1307
spec 12784 1307 12785
* 70 1307
* 148 11358
= 13095 11359
refl 13094
law 13097
subst 13096 70 6429 12792 13098
= 1 13095
spec 12767 1307 12797
subst 13100 13094 13054 13101 13098
subst 13067 13094 13092 13099 13102
subst 13067 13092 13069 13093 13103
subst 13067 13069 12668 13091 13104
refl 13055
law 13106
subst 13066 13054 12668 13105 13107
subst 13058 13059 12683 13064 13108
+ 13040 1
* 112 13110
+ 13056 884
= 13111 13112
spec 11573 13036 11574
spec 13113 5 13114
subst 13053 13055 12683 13109 13115
refl 13050
law 13117
subst 13052 13045 12683 13116 13118
+ 1 13047
= 13048 13120
refl 13046
law 13122
subst 13121 70 6429 12792 13123
subst 13049 13050 12689 13119 13124
spec 11573 1 11574
spec 10754 13037 13126
subst 13044 13046 12689 13125 13127
subst 13044 12689 12670 12706 13128
= 12663 884
= 12662 1
+ 13037 1
+ 13041 5
= 13133 1
+ 13036 13
+ 13040 8
+ 5 13110
= 13136 13137
* 17 11381
+ 13139 8
+ 13139 1
+ 5 13141
= 13140 13142
all 13143
spec 34 13036 2020
spec 13144 1 13145
spec 13138 5 13146
+ 13036 8
+ 13040 18
= 13149 13110
refl 13148
law 13151
subst 13150 8 13 10944 13152
+ 13041 1
+ 13040 25
= 13154 13155
+ 13139 5
+ 13157 1
= 13158 13140
all 13159
spec 23 13036 2020
spec 13160 5 13161
spec 13156 1 13162
subst 13134 13148 13135 13153 13163
subst 13134 13135 13038 13147 13164
= 12662 13
= 12661 1
* 5 12677
* 17 12680
= 13169 1
+ 5 13036
spec 10084 13036 10085
* 5 6429
+ 10738 13173
* 17 360
+ 10741 13175
= 13176 1
+ 5 13173
+ 17 13175
= 13179 25
= 13175 1
* 64 17
spec 11673 17 11674
* 59 17
* 69 112
= 13185 800
refl 13184
law 13187
subst 13186 59 64 12760 13188
= 1 13185
spec 84 17 12770
subst 13190 13184 13173 13191 13188
subst 13181 13184 13182 13189 13192
subst 13181 13182 13036 13183 13193
refl 13178
law 13195
subst 13180 13173 13036 13194 13196
+ 1 13175
= 13176 13198
refl 13174
law 13200
subst 13199 10738 5 5584 13201
subst 13177 13178 13171 13197 13202
spec 10770 6429 10771
subst 13170 13174 13171 13203 13204
subst 13170 13171 13037 13172 13205
= 12661 70
refl 980
law 13208
subst 13207 979 12677 12911 13209
subst 13167 13168 13037 13206 13210
refl 981
law 13212
subst 13166 980 13037 13211 13213
subst 13131 13132 13038 13165 13214
refl 982
law 13216
subst 13130 981 13038 13215 13217
subst 13035 13039 12670 13129 13218
refl 983
law 13220
subst 13034 982 12670 13219 13221
subst 12665 13016 12953 13033 13222
subst 12665 12953 12671 13015 13223
subst 12665 12671 985 12952 13224
gen 13225
gen 13226
gen 13227
mp 989 12659 13228
intro 13229
* 8126 5
* 8780 1
s 13232
= 13231 13233
imp 13234 89
all 13235
imp 13236 89
imp 13237 89
all 13238
imp 13239 89
= 58 266
imp 13241 89
all 13242
spec 9522 193 2020
spec 488 1 2020
mp 488 13244 13245
= 113 127
imp 13247 89
all 13248
imp 13249 89
imp 1117 186
imp 4154 13251
spec 4545 17 4546
spec 13252 112 13253
+ 193 5
= 13255 17
spec 998 5 2020
+ 6 17
= 13258 1
+ 51 13
+ 168 5
= 1 13261
= 13261 1
+ 5821 5
= 13264 1
+ 51 18
= 13266 223
refl 12189
law 13268
subst 13267 8 13 10944 13269
+ 5821 1
+ 51 25
= 13271 13272
spec 12715 5 12716
spec 13273 1 13274
subst 13265 12189 13260 13270 13275
= 13261 13
= 168 1
+ 5 51
spec 10084 51 10085
= 1 5849
= 5849 1
+ 5 0
s 13283
= 5857 193
add0 5
law 13286
refl 13284
law 13288
subst 13285 13283 5 13287 13289
addS 5 0
law 13291
subst 13282 13284 6 13290 13292
refl 13279
law 13294
subst 13281 13279 6 13293 13295
subst 13278 13279 10902 13280 13296
refl 7
law 13298
subst 13277 6 10902 13297 13299
subst 13263 12713 13260 13276 13300
subst 13262 7 13260 13301 13299
+ 223 5
spec 12715 1 12716
spec 12714 5 13304
= 13258 42
= 6 1
+ 1 51
spec 15 1 2020
spec 14 51 13309
= 1 13279
= 13279 1
+ 1 0
s 13313
= 13284 193
add0 1
law 13316
refl 13314
law 13318
subst 13315 13313 1 13317 13319
addS 1 0
law 13321
subst 13312 13314 193 13320 13322
refl 13308
law 13324
subst 13311 13308 193 13323 13325
subst 13307 13308 223 13310 13326
refl 13255
law 13328
subst 13306 193 223 13327 13329
subst 13259 13303 13260 13305 13330
subst 13259 13260 7 13302 13331
subst 13259 7 17 2020 13332
mp 13256 13257 13333
intro 13334
mp 1000 13254 13335
mp 13250 13336 2020
mp 1465 13246 13337
* 9675 5
s 12582
= 13339 13340
imp 13341 89
all 13342
imp 13343 89
imp 13344 89
all 13345
imp 13346 89
* 8126 1
* 8125 8125
* 8125 13349
s 13350
= 13348 13351
imp 13352 89
all 13353
= 223 8125
imp 13355 89
all 13356
imp 13357 89
spec 932 957 2020
= 223 426
imp 13360 89
all 13361
imp 13362 89
imp 227 13363
imp 10261 13364
spec 818 168 2020
spec 13365 266 13366
mp 7296 13367 10292
mp 9569 13368 2020
mp 13358 13359 13369
* 533 405
s 13371
* 13372 5
s 12567
= 13373 13374
imp 13375 89
all 13376
imp 13377 89
imp 13378 89
all 13379
imp 13380 89
* 425 17
* 425 9674
* 13382 13383
+ 13384 5
* 9675 13385
= 13386 13340
imp 13387 89
all 13388
imp 13389 89
* 334 8125
* 5209 13391
+ 13392 1
spec 13379 13393 2020
* 8126 13393
* 8780 13392
s 13396
= 13395 13397
spec 13388 13392 2020
= 13386 1
* 8126 13392
+ 13401 13348
* 9675 13384
+ 13403 13339
= 13404 1
+ 13401 13351
* 9674 9674
* 9674 13407
s 13408
+ 13403 13409
= 13410 1
* 1070 13392
s 13412
+ 13401 13413
* 8693 13384
s 13415
+ 13403 13416
= 13417 1
+ 8126 1070
* 13419 13392
s 13420
+ 9675 8693
* 13422 13384
s 13423
* 1 13384
s 13425
= 13424 13426
= 1 8809
= 8809 1
+ 334 168
* 13430 400
s 13431
+ 425 334
* 13433 314
s 13434
= 13435 1
+ 8125 1070
s 13437
= 1 13422
+ 9675 1
+ 9674 1
s 13441
= 13440 13442
spec 11 8125 2020
spec 13443 1070 13444
refl 13419
law 13446
subst 13439 13419 13438 13445 13447
= 13435 193
* 13433 1
+ 602 618
= 13450 13451
+ 533 5
* 13453 1
* 533 1
+ 13455 59
= 13454 13456
all 13457
spec 80 334 2020
spec 13458 168 13459
spec 13452 400 13460
refl 13432
law 13462
subst 13449 13431 13437 13461 13463
subst 13436 13438 13419 13448 13464
s 3638
= 8809 13466
+ 334 17
s 13468
= 1 13433
addS 334 17
law 13471
refl 13430
law 13473
subst 13470 13430 13469 13472 13474
= 533 193
+ 425 112
= 1 13477
refl 13468
law 13479
subst 13478 13468 127 2020 13480
refl 425
law 13482
subst 13476 127 13468 13481 13483
subst 10913 13469 13430 13475 13484
refl 8780
law 13486
subst 13467 425 13430 13485 13487
subst 13429 13432 13419 13465 13488
subst 13428 8780 13419 13489 13487
refl 13421
law 13491
subst 13427 13419 8780 13490 13492
+ 13401 13412
s 13494
+ 13403 13415
s 13496
= 13497 193
= 1 13423
* 13422 1
* 9675 1
* 8693 1
+ 13501 13502
= 13500 13503
+ 13372 5
* 13505 1
* 13372 1
+ 13507 59
= 13506 13508
all 13509
spec 80 8126 2020
spec 13510 1070 13511
spec 13504 13392 13512
refl 13420
law 13514
subst 13499 13420 13494 13513 13515
refl 13495
law 13517
subst 13498 13494 13420 13516 13518
addS 13401 13412
law 13520
subst 13418 13495 13421 13519 13521
subst 13418 13421 13397 13493 13522
+ 13403 193
= 13410 13524
= 1 13415
= 13415 1
* 168 5209
* 400 13391
* 13528 13529
* 314 13383
* 1 13531
= 13532 13408
* 334 13382
= 1 13534
= 13534 1
* 168 5
* 334 13537
* 334 17
* 425 13539
= 13540 602
refl 13538
law 13542
subst 13541 13537 400 2020 13543
+ 13040 360
+ 1307 13545
+ 5 13546
= 1 13540
= 13540 1
+ 5 1307
* 5823 13550
* 5879 11363
= 13552 1
+ 13550 13545
+ 11363 1
+ 17 12732
= 13555 13556
spec 10644 1307 10645
spec 13557 13545 13558
* 51 13550
* 112 13550
+ 13560 13561
* 51 11363
* 127 11363
+ 13563 13564
= 13565 1
+ 13550 13561
+ 11363 13564
= 13568 13555
= 13564 1
+ 360 13040
+ 1 7851
= 12700 13572
spec 15 360 2020
spec 13573 13040 13574
* 112 1307
+ 148 13576
* 127 11358
+ 146 13578
= 13579 1
+ 360 13576
+ 7851 13578
= 13582 12700
= 13578 1
* 5 934
* 17 5507
= 13586 70
refl 13585
law 13588
subst 13587 934 11358 11760 13589
* 360 17
* 7851 1
* 17 5094
= 13592 13593
spec 12768 112 12769
spec 13594 17 13595
* 148 17
* 146 112
= 13598 800
refl 13597
law 13600
subst 13599 148 360 12088 13601
= 1 13598
* 146 1
* 127 70
= 13604 13605
spec 5770 5 5771
spec 13606 17 13607
subst 13603 13597 13576 13608 13601
subst 13584 13597 13591 13602 13609
subst 13584 13591 13585 13596 13610
subst 13584 13585 13040 13590 13611
refl 13581
law 13613
subst 13583 13576 13040 13612 13614
+ 1 13578
= 13579 13616
refl 13577
law 13618
subst 13617 148 360 12088 13619
subst 13580 13581 13571 13615 13620
* 127 25
+ 146 5094
= 13622 13623
* 266 8
+ 5766 5099
= 13625 13626
all 13627
spec 74 112 2020
spec 13628 5 13629
spec 13624 1307 13630
subst 13570 13577 13571 13621 13631
subst 13570 13571 13545 13575 13632
refl 13567
law 13634
subst 13569 13561 13545 13633 13635
+ 1 13564
= 13565 13637
= 13563 1
* 51 1307
+ 232 13640
+ 8025 12133
= 13642 1
+ 5 13640
+ 17 12133
= 13645 25
spec 56 1307 2020
refl 13644
law 13648
subst 13646 13640 1307 13647 13649
+ 1 12133
= 13642 13651
refl 13641
law 13653
subst 13652 232 5 12147 13654
subst 13643 13644 13550 13650 13655
spec 12154 1307 12160
subst 13639 13641 13550 13656 13657
refl 13562
law 13659
subst 13638 13560 13550 13658 13660
subst 13566 13567 13554 13636 13661
spec 12253 13550 12254
subst 13553 13562 13554 13662 13663
subst 13553 13554 13547 13559 13664
* 5823 13537
* 5879 13539
= 13667 12251
= 13539 1
* 5821 5
* 5823 17
= 13671 1
+ 232 69
+ 8025 934
= 13674 1
+ 5 69
+ 17 934
= 13677 25
refl 13676
law 13679
subst 13678 69 1307 12941 13680
= 13674 13065
refl 13673
law 13683
subst 13682 232 5 12147 13684
subst 13675 13676 13550 13681 13685
= 12233 12236
spec 10906 17 10907
spec 13687 5 13688
subst 13672 13673 13550 13686 13689
= 13539 6429
refl 13537
law 13692
subst 13691 168 5821 5869 13693
subst 13669 13670 13550 13690 13694
refl 13666
law 13696
subst 13668 13537 13550 13695 13697
* 1 13539
= 13540 13699
subst 13700 334 5823 11734 13543
subst 13549 13666 13551 13698 13701
subst 13549 13551 13547 13665 13702
subst 13548 13538 13547 13703 13543
+ 5 360
* 5821 13705
+ 17 7851
* 5823 13707
= 13708 1
+ 1307 13040
+ 13705 13710
+ 11358 13139
+ 13707 13712
= 13713 1
+ 360 13710
+ 5 13715
+ 7851 13712
+ 17 13717
= 13718 25
= 13717 1
+ 1307 13571
+ 7851 13139
+ 11358 13722
= 13723 12732
refl 13721
law 13725
subst 13724 13571 13545 13575 13726
+ 7851 12732
+ 11358 12700
= 13728 13729
+ 1219 8
+ 1219 1
+ 5 13732
= 13731 13733
all 13734
spec 34 360 2020
spec 13735 1307 13736
spec 13730 13040 13737
subst 13720 13721 13546 13727 13738
refl 13716
law 13740
subst 13719 13715 13546 13739 13741
+ 13707 1
+ 17 12700
= 13743 13744
spec 10644 360 10645
spec 13745 13710 13746
subst 13714 13716 13547 13742 13747
* 51 13705
* 17 13705
+ 13749 13750
* 51 13707
* 112 13707
+ 13752 13753
= 13754 1
+ 13705 13750
+ 13707 13753
= 13757 13743
= 13753 1
+ 69 13175
* 112 7851
+ 934 13761
= 13762 1
+ 1307 13175
+ 11358 13761
= 13765 12732
= 13761 1
* 1307 112
spec 12806 112 12807
* 934 127
= 13770 5755
refl 13185
law 13772
subst 13771 69 1307 12941 13773
= 1 13770
spec 13083 112 13084
subst 13775 13185 13175 13776 13773
subst 13767 13185 13768 13774 13777
subst 13767 13768 13040 13769 13778
refl 13764
law 13780
subst 13766 13175 13040 13779 13781
+ 1 13761
= 13762 13783
refl 13760
law 13785
subst 13784 69 1307 12941 13786
subst 13763 13764 13710 13782 13787
* 112 25
+ 934 884
= 13789 13790
spec 11573 5 11574
spec 13791 360 13792
subst 13759 13760 13710 13788 13793
refl 13756
law 13795
subst 13758 13750 13710 13794 13796
+ 1 13753
= 13754 13798
= 13752 1
+ 232 12843
* 51 7851
+ 8025 13802
= 13803 1
+ 5 12843
+ 17 13802
= 13806 25
spec 56 360 2020
refl 13805
law 13809
subst 13807 12843 360 13808 13810
+ 1 13802
= 13803 13812
refl 13801
law 13814
subst 13813 232 5 12147 13815
subst 13804 13805 13705 13811 13816
spec 12154 360 12160
subst 13800 13801 13705 13817 13818
refl 13751
law 13820
subst 13799 13749 13705 13819 13821
subst 13755 13756 13711 13797 13822
spec 13687 13705 13688
subst 13709 13751 13711 13823 13824
subst 13709 13711 13547 13748 13825
* 5821 5209
* 5823 13382
= 13828 12233
= 13382 1
* 5823 5
* 5879 17
= 13832 1
+ 232 148
+ 8025 146
= 13835 1
+ 5 148
+ 17 146
= 13838 25
refl 13837
law 13840
subst 13839 148 360 12088 13841
+ 1 146
= 13835 13843
refl 13834
law 13845
subst 13844 232 5 12147 13846
subst 13836 13837 13705 13842 13847
spec 12253 5 12254
subst 13833 13834 13705 13848 13849
= 13382 6429
refl 5209
law 13852
subst 13851 334 5823 11734 13853
subst 13830 13831 13705 13850 13854
refl 13827
law 13856
subst 13829 5209 13705 13855 13857
* 1 13382
= 13534 13859
refl 13528
law 13861
subst 13860 168 5821 5869 13862
subst 13536 13827 13706 13858 13863
subst 13536 13706 13547 13826 13864
subst 13536 13547 13538 13704 13865
subst 13536 13538 8125 13544 13866
subst 13535 13528 8125 13867 13862
* 9674 1
= 13869 13408
= 1 13531
= 13531 1
* 400 334
* 13873 8125
* 314 425
* 13875 9674
* 1 9674
= 13876 13877
* 314 1
= 13879 3638
spec 66 400 2020
spec 13880 334 13881
refl 13874
law 13883
subst 13878 13873 8125 13882 13884
= 1 13876
* 13875 1
* 314 602
= 13887 13888
* 405 5
* 13890 1
* 405 59
= 13891 13892
all 13893
spec 86 400 2020
spec 13894 334 13895
spec 13889 8125 13896
subst 13886 13874 13529 13897 13884
subst 13872 13874 13349 13885 13898
refl 13529
law 13900
subst 13871 13529 13349 13899 13901
refl 13350
law 13903
subst 13870 13349 13529 13902 13904
subst 13533 8125 13528 13868 13905
* 13382 1
* 8693 13907
* 13534 13879
= 13908 13909
* 8739 59
* 405 1
* 426 13912
= 13911 13913
all 13914
* 533 17
* 13916 59
* 534 70
= 13917 13918
all 13919
all 13920
spec 940 168 2020
spec 13921 400 13922
spec 13915 5209 13923
spec 13910 13391 13924
subst 13527 13530 13350 13906 13925
refl 13412
law 13927
subst 13526 13412 13350 13926 13928
refl 13406
law 13930
subst 13525 13350 13412 13929 13931
subst 13411 13414 13397 13523 13932
+ 13403 1
= 13404 13934
refl 13402
law 13936
subst 13935 13348 13351 2020 13937
subst 13405 13406 13397 13933 13938
+ 13384 1
* 9675 13940
+ 13403 13501
= 13941 13942
* 13372 8
+ 13373 13507
= 13944 13945
all 13946
spec 74 8126 2020
spec 13947 13392 13948
spec 13943 1 13949
subst 13400 13402 13397 13939 13950
mp 13398 13399 13951
intro 13952
mp 13390 13394 13953
intro 13954
mp 13381 2020 13955
intro 13956
gen 13957
mp 13354 13370 13958
intro 13959
dne 13960
mp 13347 2020 13961
intro 13962
gen 13963
mp 13243 13338 13964
intro 13965
dne 13966
mp 13240 2020 13967
intro 13968
gen 13969
mp 218 2020 13970
intro 13971
dne 13972
intro 13973
intro 13974
intro 13975
intro 13976
gen 13977
gen 13978
gen 13979
gen 13980
mp 978 13230 13981
intro 13982
* 5507 69
= 13984 1
* 112 83
* 112 69
* 127 13987
= 13988 1
* 112 11672
* 146 148
= 1 13991
spec 13606 70 13607
refl 936
law 13994
subst 13992 936 13990 13993 13995
= 13988 5094
= 13987 1
* 17 148
= 1 13999
= 13999 1
= 13999 70
refl 11672
law 14003
subst 14002 70 6429 12792 14004
subst 14001 13173 13036 13194 14005
subst 14000 11672 13036 14006 14004
* 17 64
= 13576 1
* 1 69
= 13585 59
refl 14010
law 14012
subst 14011 69 1307 12941 14013
* 6429 5
spec 12784 5 12785
* 70 5
= 13597 6429
refl 14017
law 14019
subst 14018 70 6429 12792 14020
= 1 13597
spec 12767 5 12797
subst 14022 14017 14008 14023 14020
subst 14009 14017 14015 14021 14024
subst 14009 14015 14010 14016 14025
subst 14009 14010 13036 14014 14026
= 13987 884
refl 83
law 14029
subst 14028 59 64 12760 14030
subst 13998 14008 13036 14027 14031
subst 13998 13036 11672 14007 14032
refl 13986
law 14034
subst 13997 83 11672 14033 14035
subst 13989 13990 936 13996 14036
spec 12068 59 12069
subst 13985 13986 936 14037 14038
gen 14039
gen 14040
gen 14041
gen 14042
mp 941 13983 14043
intro 14044
mp 227 6508 2020
* 168 1
* 17 12666
s 14048
= 14047 14049
imp 14050 89
all 14051
imp 14052 89
s 59
* 6 14054
= 14055 927
spec 14051 14054 2020
s 64
* 193 14058
* 1 1
* 1 14060
s 14061
= 14059 14062
* 6 5
s 14064
* 7158 14065
= 14066 1
+ 14060 14061
+ 14060 14068
+ 14060 14069
+ 1 14070
+ 1 14071
+ 1 14072
+ 51 14073
+ 51 14074
* 193 193
* 193 14076
s 14077
* 6 6
* 6 14079
s 14080
= 1 14081
= 14081 1
+ 14074 51
+ 925 926
+ 925 14085
+ 925 14086
+ 5 14087
+ 5 14088
+ 5 14089
+ 51 14090
+ 14091 51
= 14092 1
+ 14073 51
+ 51 14094
+ 14090 51
+ 51 14096
= 14097 223
= 14096 1
+ 51 14072
+ 1 14100
spec 12190 14072 12192
+ 14072 51
+ 1 14103
+ 14089 51
+ 5 14105
= 14106 8
= 14105 1
+ 51 14071
+ 1 14109
spec 12190 14071 12192
+ 14071 51
+ 1 14112
+ 14088 51
+ 5 14114
= 14115 8
= 14114 1
+ 51 14070
+ 1 14118
spec 12190 14070 12192
+ 14070 51
+ 1 14121
+ 14087 51
+ 5 14123
= 14124 8
= 14123 1
+ 51 14069
+ 14060 14127
+ 925 223
+ 925 1
+ 51 14130
= 14129 14131
+ 12666 8
+ 12666 1
+ 5 14134
= 14133 14135
all 14136
spec 34 14060 2020
spec 14137 51 14138
spec 14132 14069 14139
+ 14069 51
+ 14060 14141
+ 14086 51
+ 925 14143
= 14144 14130
= 14143 1
+ 51 14068
+ 14060 14147
spec 14132 14068 14139
+ 14068 51
+ 14060 14150
+ 14085 51
+ 925 14152
= 14153 14130
= 14152 1
+ 51 14061
+ 14060 14156
spec 14132 14061 14139
+ 14061 51
+ 14060 14159
+ 926 51
+ 925 14161
= 14162 14130
+ 926 1
+ 1 926
= 14164 14165
spec 15 14061 2020
spec 14166 51 14167
refl 14160
law 14169
subst 14163 14159 14156 14168 14170
+ 14085 1
+ 925 14164
= 14172 14173
+ 12666 5
+ 14175 1
= 14176 14133
all 14177
spec 23 14060 2020
spec 14178 14061 14179
spec 14174 51 14180
subst 14155 14160 14157 14171 14181
subst 14155 14157 14147 14158 14182
refl 14151
law 14184
subst 14154 14150 14147 14183 14185
+ 14086 1
+ 925 14172
= 14187 14188
spec 14178 14068 14179
spec 14189 51 14190
subst 14146 14151 14148 14186 14191
subst 14146 14148 14127 14149 14192
refl 14142
law 14194
subst 14145 14141 14127 14193 14195
+ 14087 1
+ 925 14187
= 14197 14198
spec 14178 14069 14179
spec 14199 51 14200
subst 14126 14142 14128 14196 14201
subst 14126 14128 14118 14140 14202
refl 14122
law 14204
subst 14125 14121 14118 14203 14205
+ 14088 1
+ 5 14197
= 14207 14208
spec 22 14070 10686
spec 14209 51 14210
subst 14117 14122 14119 14206 14211
subst 14117 14119 14109 14120 14212
refl 14113
law 14214
subst 14116 14112 14109 14213 14215
+ 14089 1
+ 5 14207
= 14217 14218
spec 22 14071 10686
spec 14219 51 14220
subst 14108 14113 14110 14216 14221
subst 14108 14110 14100 14111 14222
refl 14104
law 14224
subst 14107 14103 14100 14223 14225
+ 14090 1
+ 5 14217
= 14227 14228
spec 22 14072 10686
spec 14229 51 14230
subst 14099 14104 14101 14226 14231
subst 14099 14101 14074 14102 14232
refl 14095
law 14234
subst 14098 14094 14074 14233 14235
+ 14091 1
+ 51 14227
= 14237 14238
spec 12715 14073 12716
spec 14239 51 14240
subst 14093 14095 14075 14236 14241
s 14074
= 1 14092
+ 14074 0
s 14245
+ 14091 0
s 14247
= 14248 193
add0 14074
law 14250
refl 14246
law 14252
subst 14249 14245 14074 14251 14253
addS 14074 0
law 14255
subst 14093 14246 14243 14254 14256
refl 14084
law 14258
subst 14244 14084 14243 14257 14259
= 14081 193
= 14080 1
+ 1 14060
+ 1 14263
+ 51 14264
* 223 14265
+ 5 925
+ 5 14267
+ 51 14268
* 10902 14269
= 14270 1
+ 1 14069
+ 14265 14272
+ 5 14086
+ 14269 14274
= 14275 1
+ 14264 14272
+ 51 14277
+ 14268 14274
+ 51 14279
= 14280 223
= 14279 1
+ 14263 14272
+ 1 14283
+ 14267 14274
+ 5 14285
= 14286 8
= 14285 1
+ 14060 14272
+ 1 14289
+ 925 14274
+ 5 14291
= 14292 8
+ 925 8
+ 5 14130
= 14294 14295
spec 14137 1 14138
spec 14296 14069 14297
refl 14290
law 14299
subst 14293 14289 14071 14298 14300
+ 14267 1
= 14302 14295
spec 22 14060 10686
spec 14303 14272 14304
subst 14288 14290 14072 14301 14305
refl 14284
law 14307
subst 14287 14283 14072 14306 14308
+ 14268 1
+ 5 14302
= 14310 14311
spec 22 14263 10686
spec 14312 14272 14313
subst 14282 14284 14073 14309 14314
refl 14278
law 14316
subst 14281 14277 14073 14315 14317
+ 14269 1
+ 51 14310
= 14319 14320
spec 12715 14264 12716
spec 14321 14272 14322
subst 14276 14278 14074 14318 14323
* 51 14265
* 1 14265
+ 14325 14326
* 51 14269
* 5 14269
+ 14328 14329
= 14330 1
+ 14265 14326
+ 14269 14329
= 14333 14319
= 14329 1
* 1 14264
+ 52 14336
* 5 14268
+ 10738 14338
= 14339 1
+ 1 14336
+ 5 14338
= 14342 8
= 14338 1
* 1 14263
+ 14060 14345
* 5 14267
+ 925 14347
= 14348 14130
* 5 8
+ 925 59
= 14350 14351
spec 73 1 10791
spec 14352 14060 14353
refl 14346
law 14355
subst 14349 14345 14068 14354 14356
spec 14352 14263 14353
subst 14344 14346 14069 14357 14358
refl 14341
law 14360
subst 14343 14336 14069 14359 14361
+ 1 14338
= 14339 14363
refl 14337
law 14365
subst 14364 52 1 10799 14366
subst 14340 14341 14272 14362 14367
spec 10806 14264 10807
subst 14335 14337 14272 14368 14369
refl 14332
law 14371
subst 14334 14326 14272 14370 14372
+ 1 14329
= 14330 14374
= 14328 1
* 51 14264
+ 12840 14377
* 51 14268
+ 12840 14379
= 14380 1
+ 51 14377
+ 51 14379
= 14383 223
= 14379 1
* 51 14263
+ 55 14386
* 51 14267
+ 232 14388
= 14389 1
+ 1 14386
+ 5 14388
= 14392 8
= 14388 1
* 51 14060
+ 55 14395
* 51 925
+ 232 14397
= 14398 1
+ 1 14395
+ 5 14397
= 14401 8
spec 56 14060 2020
refl 14400
law 14404
subst 14402 14395 14060 14403 14405
+ 1 14397
= 14398 14407
refl 14396
law 14409
subst 14408 55 1 11288 14410
subst 14399 14400 14263 14406 14411
spec 12158 1 12159
spec 12157 14060 14413
subst 14394 14396 14263 14412 14414
refl 14391
law 14416
subst 14393 14386 14263 14415 14417
+ 1 14388
= 14389 14419
refl 14387
law 14421
subst 14420 55 1 11288 14422
subst 14390 14391 14264 14418 14423
spec 12157 14263 14413
subst 14385 14387 14264 14424 14425
refl 14382
law 14427
subst 14384 14377 14264 14426 14428
+ 1 14379
= 14380 14430
refl 14378
law 14432
subst 14431 12840 51 12855 14433
subst 14381 14382 14265 14429 14434
spec 12862 14264 12863
subst 14376 14378 14265 14435 14436
refl 14327
law 14438
subst 14375 14325 14265 14437 14439
subst 14331 14332 14273 14373 14440
spec 10906 1 10907
spec 10905 14265 14442
subst 14271 14327 14273 14441 14443
subst 14271 14273 14074 14324 14444
* 223 14076
* 10902 14079
= 14447 10903
= 14079 1
* 223 223
* 10902 10902
= 14451 1
+ 223 14263
spec 12714 14263 13304
* 1 223
+ 12860 14455
* 51 10902
* 5 10902
+ 14457 14458
= 14459 1
+ 223 14455
+ 10902 14458
= 14462 12713
= 14458 1
+ 52 14060
+ 10738 925
+ 1 925
= 14466 14467
refl 14465
law 14469
subst 14468 52 1 10799 14470
spec 10806 1 10807
subst 14464 14465 14263 14471 14472
refl 14461
law 14474
subst 14463 14455 14263 14473 14475
+ 1 14458
= 14459 14477
= 14457 1
+ 12840 232
= 14480 1
+ 51 55
+ 51 232
= 14483 223
refl 14482
law 14485
subst 14484 55 1 11288 14486
+ 1 232
= 14480 14488
refl 12861
law 14490
subst 14489 12840 51 12855 14491
subst 14481 14482 223 14487 14492
spec 12862 1 12863
subst 14479 12861 223 14493 14494
refl 14456
law 14496
subst 14478 12860 223 14495 14497
subst 14460 14461 14453 14476 14498
spec 10905 223 14442
subst 14452 14456 14453 14499 14500
subst 14452 14453 14265 14454 14501
* 223 193
* 10902 6
= 14504 10903
refl 14503
law 14506
subst 14505 193 223 13327 14507
* 1 6
= 14079 14509
refl 14076
law 14511
subst 14510 193 223 13327 14512
subst 14449 14503 14450 14508 14513
subst 14449 14450 14265 14502 14514
refl 14446
law 14516
subst 14448 14076 14265 14515 14517
* 1 14079
= 14080 14519
refl 14077
law 14521
subst 14520 193 223 13327 14522
subst 14262 14446 14266 14518 14523
subst 14262 14266 14074 14445 14524
refl 14078
law 14526
subst 14261 14077 14074 14525 14527
subst 14083 14243 14084 14260 14528
subst 14083 14084 14075 14242 14529
subst 14082 14078 14075 14530 14527
+ 51 223
+ 51 14263
* 14532 14533
+ 51 10902
+ 51 14267
* 14535 14536
= 14537 1
+ 1 14272
+ 51 14539
+ 14533 14540
+ 5 14274
+ 51 14542
+ 14536 14543
= 14544 1
+ 14263 14540
+ 51 14546
+ 14267 14543
+ 51 14548
= 14549 223
= 14548 1
+ 14060 14540
+ 1 14552
+ 925 14543
+ 5 14554
= 14555 8
= 14554 1
+ 14060 14539
+ 51 14558
+ 925 14542
+ 51 14560
= 14561 223
= 14560 1
spec 14296 14272 14297
subst 14563 14290 14072 14301 14564
refl 14559
law 14566
subst 14562 14558 14072 14565 14567
spec 14132 14539 14139
subst 14557 14559 14100 14568 14569
refl 14553
law 14571
subst 14556 14552 14100 14570 14572
spec 14303 14540 14304
subst 14551 14553 14101 14573 14574
subst 14551 14101 14074 14102 14575
refl 14547
law 14577
subst 14550 14546 14074 14576 14578
+ 14536 1
+ 51 14302
= 14580 14581
spec 12715 14263 12716
spec 14582 14540 14583
subst 14545 14547 14075 14579 14584
* 51 14533
* 223 14533
+ 14586 14587
* 51 14536
* 10902 14536
+ 14589 14590
= 14591 1
+ 14533 14587
+ 14536 14590
= 14594 14580
= 14590 1
+ 1 14068
+ 14533 14597
+ 5 14085
+ 14536 14599
= 14600 1
+ 14263 14597
+ 51 14602
+ 14267 14599
+ 51 14604
= 14605 223
= 14604 1
+ 14060 14597
+ 1 14608
+ 925 14599
+ 5 14610
= 14611 8
spec 14296 14068 14297
refl 14609
law 14614
subst 14612 14608 14272 14613 14615
spec 14303 14597 14304
subst 14607 14609 14539 14616 14617
refl 14603
law 14619
subst 14606 14602 14539 14618 14620
spec 14582 14597 14583
subst 14601 14603 14540 14621 14622
* 1 14533
+ 14586 14624
* 5 14536
+ 14589 14626
= 14627 1
+ 14533 14624
+ 14536 14626
= 14630 14580
= 14626 1
+ 52 14345
+ 10738 14347
= 14634 1
+ 1 14345
+ 5 14347
= 14637 8
refl 14636
law 14639
subst 14638 14345 14068 14354 14640
+ 1 14347
= 14634 14642
refl 14633
law 14644
subst 14643 52 1 10799 14645
subst 14635 14636 14597 14641 14646
spec 10806 14263 10807
subst 14632 14633 14597 14647 14648
refl 14629
law 14650
subst 14631 14624 14597 14649 14651
+ 1 14626
= 14627 14653
= 14589 1
+ 12840 14386
+ 12840 14388
= 14657 1
+ 51 14386
+ 51 14388
= 14660 223
refl 14659
law 14662
subst 14661 14386 14263 14415 14663
= 14657 14419
refl 14656
law 14666
subst 14665 12840 51 12855 14667
subst 14658 14659 14533 14664 14668
spec 12862 14263 12863
subst 14655 14656 14533 14669 14670
refl 14625
law 14672
subst 14654 14586 14533 14671 14673
subst 14628 14629 14598 14652 14674
spec 10905 14533 14442
subst 14596 14625 14598 14675 14676
subst 14596 14598 14540 14623 14677
refl 14593
law 14679
subst 14595 14587 14540 14678 14680
+ 1 14590
= 14591 14682
refl 14588
law 14684
subst 14683 14586 14533 14671 14685
subst 14592 14593 14541 14681 14686
* 14535 1
+ 55 10903
= 14688 14689
spec 10906 223 10907
spec 14690 14533 14691
subst 14538 14588 14541 14687 14692
subst 14538 14541 14075 14585 14693
* 193 1
s 14695
* 14532 14696
* 14535 14065
= 14698 14688
= 14065 1
+ 14263 51
+ 14267 51
= 14702 1
+ 51 14060
+ 1 14704
spec 12190 14060 12192
+ 14060 51
+ 1 14707
+ 925 51
+ 5 14709
= 14710 8
= 14130 14467
spec 15 14060 2020
spec 14712 51 14713
refl 14708
law 14715
subst 14711 14707 14704 14714 14716
spec 14303 51 14304
subst 14703 14708 14705 14717 14718
subst 14703 14705 14533 14706 14719
s 14263
= 1 14702
+ 14263 0
s 14723
+ 14267 0
s 14725
= 14726 193
add0 14263
law 14728
refl 14724
law 14730
subst 14727 14723 14263 14729 14731
addS 14263 0
law 14733
subst 14703 14724 14721 14732 14734
refl 14701
law 14736
subst 14722 14701 14721 14735 14737
= 14065 193
= 14064 1
* 223 1
* 10902 5
= 14742 1
+ 55 14060
+ 232 925
= 14745 14467
refl 14744
law 14747
subst 14746 55 1 11288 14748
spec 10905 1 14442
subst 14743 14744 14263 14749 14750
= 14064 64
refl 14695
law 14753
subst 14752 193 223 13327 14754
subst 14740 14741 14263 14751 14755
refl 14696
law 14757
subst 14739 14695 14263 14756 14758
subst 14700 14721 14701 14738 14759
subst 14700 14701 14533 14720 14760
refl 14697
law 14762
subst 14699 14696 14533 14761 14763
* 1 14065
= 14066 14765
s 193
= 7158 1
+ 223 51
+ 10902 51
= 14770 1
+ 51 13308
+ 51 13279
= 14773 223
refl 14772
law 14775
subst 14774 13308 223 13310 14776
spec 12714 51 13304
subst 14771 14772 14532 14777 14778
s 223
= 1 14770
+ 223 0
s 14782
+ 10902 0
s 14784
= 14785 193
add0 223
law 14787
refl 14783
law 14789
subst 14786 14782 223 14788 14790
addS 223 0
law 14792
subst 14771 14783 14780 14791 14793
refl 14769
law 14795
subst 14781 14769 14780 14794 14796
= 7158 193
refl 14767
law 14799
subst 14798 193 223 13327 14800
subst 14768 14780 14769 14797 14801
subst 14768 14769 14532 14779 14802
* 14767 14696
refl 14804
law 14805
subst 14766 14767 14532 14803 14806
subst 14067 14697 14534 14764 14807
subst 14067 14534 14075 14694 14808
subst 14067 14075 14078 14531 14809
subst 14063 193 5 7040 14810
mp 14056 14057 14811
intro 14812
mp 14053 2020 14813
intro 14814
gen 14815
mp 196 14046 14816
intro 14817
dne 14818
intro 14819
gen 14820
mp 933 14045 14821
intro 14822
imp 1263 910
imp 227 14824
all 14825
imp 14826 914
imp 14827 89
imp 14828 89
imp 227 14829
imp 14830 89
imp 14831 89
all 14832
imp 14833 89
imp 922 14834
all 14835
imp 1306 910
imp 227 14837
all 14838
imp 14839 200
imp 14840 89
imp 14841 89
imp 227 14842
imp 14843 89
imp 14844 89
all 14845
imp 14846 89
ind 922
= 59 168
imp 14849 89
all 14850
imp 14851 89
imp 1306 14852
imp 227 14853
all 14854
imp 102 89
imp 14855 14856
imp 14857 89
imp 14858 89
imp 488 14859
imp 14860 89
spec 14845 193 2020
mp 488 2020 13245
spec 4345 1 4346
spec 4344 0 14864
mp 227 14865 2020
mp 1306 14866 2020
mp 1302 7134 14867
intro 14868
dne 14869
intro 14870
intro 14871
gen 14872
mp 14855 2020 14873
mp 102 14874 10050
intro 14875
mp 14858 14863 14876
intro 14877
mp 14861 14862 14878
intro 14879
mp 14847 14848 14880
imp 7301 910
imp 227 14882
all 14883
imp 14884 7067
imp 14885 89
imp 14886 89
imp 227 14887
imp 14888 89
imp 14889 89
all 14890
imp 14891 89
* 5 168
= 223 14893
imp 14894 89
all 14895
imp 14896 89
* 17 334
= 59 14898
imp 14899 89
all 14900
imp 14901 89
imp 1263 14902
imp 227 14903
all 14904
= 113 14893
imp 14906 89
all 14907
imp 14908 89
imp 14909 89
imp 14905 14910
imp 14911 89
imp 14912 89
imp 14897 14913
imp 14914 89
spec 14890 14509 2020
spec 818 1 2020
spec 817 6 14917
mp 227 14918 2020
mp 1259 14919 7335
mp 14897 2020 14920
imp 4357 89
= 70 112
imp 14923 89
all 14924
imp 14925 89
= 70 148
imp 14927 89
all 14928
imp 14929 89
imp 14926 14930
spec 895 1 2020
spec 894 5 14932
spec 14931 168 14933
imp 564 993
imp 227 14935
spec 14936 1 2020
mp 227 14937 2020
spec 897 17 12548
spec 209 168 12546
mp 1263 14940 2020
mp 14922 14941 2020
mp 630 14939 14942
mp 456 14938 14943
mp 910 14934 14944
mp 14902 2020 14945
intro 14946
= 64 14893
spec 14900 5 2020
= 6429 14898
subst 3481 1 168 2020 3518
* 1 334
= 618 14952
spec 66 168 2020
spec 14953 5 14954
subst 14950 168 1 14951 14955
mp 14948 14949 14956
intro 14957
mp 14902 2020 14958
intro 14959
mp 14922 14947 14960
intro 14961
dne 14962
intro 14963
intro 14964
gen 14965
mp 14905 2020 14966
= 8 14893
imp 14968 89
all 14969
imp 14970 89
spec 2028 14509 2041
mp 121 14972 2020
spec 905 1 2020
spec 904 6 14974
mp 1259 14975 7335
mp 14971 14973 14976
mp 14909 14967 14977
intro 14978
mp 14912 14921 14979
intro 14980
mp 14915 14916 14981
intro 14982
intro 14983
mp 121 2020 2020
intro 14985
intro 14986
mp 915 2020 14987
intro 14988
dne 14989
mp 121 14984 14990
intro 14991
mp 913 2020 2020
intro 14993
intro 14994
mp 915 2020 14995
intro 14996
dne 14997
mp 913 14992 14998
intro 14999
mp 916 2020 2020
intro 15001
intro 15002
mp 918 2020 15003
intro 15004
dne 15005
mp 916 15000 15006
intro 15007
mp 918 2020 9367
intro 15009
dne 15010
mp 227 15008 15011
intro 15012
mp 919 15013 2020
mp 14892 2020 15014
intro 15015
gen 15016
mp 921 2020 15017
intro 15018
dne 15019
intro 15020
gen 15021
mp 14836 14881 15022
gen 15023
mp 924 14823 15024
intro 15025
+ 10741 1
= 15027 69
imp 15028 89
all 15029
imp 15030 89
= 25 10741
imp 15032 89
all 15033
imp 15034 89
= 113 11560
imp 15036 89
all 15037
imp 15038 89
+ 11560 1
= 15040 5
imp 15041 89
all 15042
imp 15043 89
imp 15044 121
imp 15039 15045
spec 10221 10738 10222
spec 15046 59 15047
= 5 10738
spec 3478 10738 3479
= 1 10741
refl 10738
law 15052
subst 15051 10738 5 5584 15053
mp 15049 15050 15054
mp 15035 15048 15055
= 15040 148
imp 15057 89
all 15058
imp 15059 89
imp 227 15060
imp 2884 15061
= 147 5180
imp 15063 89
all 15064
imp 15065 89
imp 108 15066
imp 3178 15067
all 15068
spec 3863 5 3864
spec 15069 51 15070
spec 15062 1 15071
mp 2880 15072 2936
mp 227 15073 2020
mp 15031 15056 15074
intro 15075
gen 15076
gen 15077
mp 906 15026 15078
intro 15079
+ 5849 1
= 15081 13279
imp 15082 89
all 15083
imp 15084 89
= 5904 18
imp 15086 89
all 15087
imp 15088 89
imp 15089 2026
all 15090
spec 166 5 2020
spec 15091 1 15092
spec 164 51 15093
= 169 13279
imp 15095 89
all 15096
imp 15097 89
= 15081 168
imp 15099 89
all 15100
imp 15101 89
+ 5854 1
= 15103 334
imp 15104 89
all 15105
imp 15106 89
= 15103 5
imp 15108 89
all 15109
imp 15110 89
imp 4531 15111
imp 15107 15112
+ 5891 1
= 15114 17
imp 15115 89
all 15116
imp 15117 89
= 15114 5
imp 15119 89
all 15120
imp 15121 89
imp 108 15122
imp 15118 15123
all 15124
spec 125 13279 2020
spec 15125 6 15126
spec 15113 13308 15127
= 13279 6
imp 13282 15111
spec 110 13279 2020
spec 15130 6 15131
subst 4357 6 10902 13297 4359
subst 13282 10902 6 15133 13280
mp 15129 15132 15134
mp 15102 15128 15135
= 7 13279
imp 15137 89
all 15138
imp 15139 89
= 335 168
imp 15141 89
all 15142
imp 15143 89
imp 186 4531
imp 15144 15145
spec 4875 193 4876
spec 15146 13308 15147
mp 173 15148 2020
= 193 13308
imp 13307 186
spec 110 193 2020
spec 15151 13308 15152
subst 13311 13308 223 13310 13325
subst 13307 223 13308 15154 13327
mp 15150 15153 15155
mp 15140 15149 15156
mp 15098 15136 15157
mp 15085 15094 15158
intro 15159
gen 15160
gen 15161
mp 899 15080 15162
intro 15163
= 5094 934
imp 15165 89
all 15166
imp 15167 89
* 112 64
= 15169 69
spec 15166 64 2020
* 127 1307
= 15172 1
* 884 5
* 5180 17
= 15175 6429
refl 15174
law 15177
subst 15176 884 17 2020 15178
= 1 15175
spec 5765 5 5772
subst 15180 15174 15169 15181 15178
subst 15173 15174 69 15179 15182
mp 15170 15171 15183
intro 15184
mp 15168 2020 15185
intro 15186
gen 15187
mp 887 2020 15188
intro 15189
dne 15190
intro 15191
gen 15192
gen 15193
gen 15194
mp 896 15164 15195
intro 15196
= 7 360
imp 15198 89
all 15199
imp 15200 89
imp 398 507
imp 6195 6523
imp 15203 89
imp 15204 89
all 15205
imp 15206 89
imp 392 15207
imp 497 15208
imp 15209 89
imp 15202 15210
imp 15211 89
imp 15212 89
imp 1663 15213
imp 15214 89
imp 861 15215
imp 204 15216
imp 799 15217
imp 392 15218
imp 497 15219
imp 2993 6592
imp 15221 89
imp 15222 89
all 15223
imp 15224 89
imp 501 15225
imp 1667 15226
imp 15227 89
imp 508 15228
imp 15229 89
imp 15230 89
imp 1780 15231
imp 15232 89
imp 6519 15233
imp 456 15234
imp 1461 15235
imp 501 15236
imp 1667 15237
all 15238
= 565 315
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
imp 564 15244
imp 15245 89
imp 15246 89
imp 2772 15247
imp 15248 89
imp 15249 89
all 15250
imp 15251 89
imp 501 15252
imp 1884 15253
imp 15254 89
imp 508 15255
imp 15256 89
imp 15257 89
imp 2489 15258
imp 15259 89
imp 6542 15260
imp 456 15261
imp 1375 15262
imp 501 15263
imp 1884 15264
all 15265
all 15266
spec 594 17 2020
spec 15267 1 15268
spec 15239 5 15269
spec 15220 1 15270
mp 388 15271 2020
imp 799 227
imp 1461 227
all 15274
spec 837 17 2020
spec 4342 17 4347
mp 4340 15277 4349
mp 388 15278 2020
mp 501 15276 15279
spec 15275 5 15280
spec 15273 1 15281
mp 833 15282 2020
mp 227 15272 15283
mp 833 15284 2020
mp 92 15285 12291
+ 233 1
= 15287 360
imp 15288 89
all 15289
imp 15290 89
= 7 233
imp 15292 89
all 15293
imp 15294 89
= 169 8026
imp 15296 89
all 15297
imp 15298 89
+ 8026 1
= 15300 5
imp 15301 89
all 15302
imp 15303 89
imp 15304 186
imp 15299 15305
s 55
spec 4545 15307 4546
spec 15306 6429 15308
= 193 15307
spec 15151 15307 15152
= 1 233
= 233 1
= 233 193
refl 15307
law 15315
subst 15314 55 1 11288 15316
subst 15313 193 13308 13326 15317
subst 15313 13308 223 13310 15318
subst 15312 15307 223 15319 15316
subst 13307 223 15307 15320 13327
mp 15310 15311 15321
mp 15295 15309 15322
= 6322 360
imp 15324 89
all 15325
imp 15326 89
= 15287 148
imp 15328 89
all 15329
imp 15330 89
= 15300 146
imp 15332 89
all 15333
imp 15334 89
imp 6338 15304
imp 15335 15336
+ 7988 1
= 15338 17
imp 15339 89
all 15340
imp 15341 89
= 15338 5
imp 15343 89
all 15344
imp 15345 89
imp 108 15346
imp 15342 15347
all 15348
spec 125 15307 2020
spec 15349 70 15350
spec 15337 6429 15351
= 15300 5180
imp 15353 89
all 15354
imp 15355 89
imp 108 15356
imp 392 15357
imp 497 15358
= 15300 5766
imp 15360 89
all 15361
imp 15362 89
imp 108 15363
imp 392 15364
imp 1667 15365
all 15366
= 15300 148
imp 15368 89
all 15369
imp 15370 89
imp 108 15371
imp 392 15372
imp 388 15373
all 15374
all 15375
spec 854 51 2020
spec 15376 17 15377
spec 15367 1 15378
spec 15359 1 15379
mp 388 15380 2020
mp 227 15381 15283
mp 92 15382 12291
mp 15331 15352 15383
spec 6364 6429 6365
mp 12758 15385 12792
mp 15327 15384 15386
mp 15291 15323 15387
mp 15201 15286 15388
intro 15389
intro 15390
gen 15391
gen 15392
gen 15393
mp 883 15197 15394
intro 15395
+ 13382 1
= 15397 148
imp 15398 89
all 15399
imp 15400 89
= 844 13382
imp 15402 89
all 15403
imp 15404 89
= 1557 9062
imp 15406 89
all 15407
imp 15408 89
+ 9062 1
= 15410 5
imp 15411 89
all 15412
imp 15413 89
= 1557 5
imp 15415 89
all 15416
imp 15417 89
imp 15414 15418
imp 15409 15419
= 5668 17
imp 15421 89
all 15422
imp 15423 89
= 5668 5
imp 15425 89
all 15426
imp 15427 89
imp 108 15428
imp 15424 15429
all 15430
spec 125 12660 2020
spec 15431 5209 15432
spec 15420 70 15433
+ 146 51
+ 15435 1
= 15436 13382
imp 15437 89
all 15438
imp 15439 89
= 844 15435
imp 15441 89
all 15442
imp 15443 89
+ 1555 51
= 1557 15445
imp 15446 89
all 15447
imp 15448 89
+ 15445 1
= 15450 5
imp 15451 89
all 15452
imp 15453 89
imp 15454 15418
imp 15449 15455
+ 148 51
spec 15431 15457 15432
spec 15456 5209 15458
= 12660 15457
= 843 1
imp 15461 15418
spec 110 12660 2020
spec 15462 15457 15463
= 1 15435
= 15435 1
spec 13573 51 13574
= 15435 13308
refl 15457
law 15469
subst 15468 148 360 12088 15470
subst 15466 12887 12680 15467 15471
subst 15465 15457 12680 15472 15470
s 360
+ 7851 51
= 1 15475
= 15475 1
+ 7851 0
s 15478
= 15479 193
add0 360
law 15481
refl 12893
law 15483
subst 15480 12892 360 15482 15484
addS 360 0
law 15486
subst 15477 12893 15474 15485 15487
refl 12887
law 15489
subst 15476 12887 15474 15488 15490
= 843 193
refl 12660
law 15493
subst 15492 148 360 12088 15494
subst 15461 15474 12887 15491 15495
subst 15461 12887 12680 15467 15496
subst 15461 12680 15457 15473 15497
mp 15460 15464 15498
mp 15444 15459 15499
+ 146 17
+ 15501 1
= 15502 13382
imp 15503 89
all 15504
imp 15505 89
= 15436 15501
imp 15507 89
all 15508
imp 15509 89
+ 1555 112
= 15450 15511
imp 15512 89
all 15513
imp 15514 89
+ 15511 1
= 15516 5
imp 15517 89
all 15518
imp 15519 89
imp 15520 15454
imp 15515 15521
+ 5666 51
+ 15523 1
= 15524 17
imp 15525 89
all 15526
imp 15527 89
= 15524 5
imp 15529 89
all 15530
imp 15531 89
imp 108 15532
imp 15528 15533
all 15534
+ 148 5
spec 125 15457 2020
spec 15535 15536 15537
spec 15522 5209 15538
= 147 146
imp 15540 89
all 15541
imp 15542 89
+ 1555 1
= 15544 1555
imp 15545 89
all 15546
imp 15547 89
+ 1555 5
= 15450 15549
imp 15550 89
all 15551
imp 15552 89
imp 227 15553
imp 15548 15554
+ 5666 1
= 15556 5666
imp 15557 89
all 15558
imp 15559 89
+ 5666 17
+ 15561 1
+ 5666 5
= 15562 15563
imp 15564 89
all 15565
imp 15566 89
imp 108 15567
imp 15560 15568
all 15569
* 314 266
+ 15571 1
= 15572 112
imp 15573 89
all 15574
imp 15575 89
+ 15571 17
+ 15577 1
= 15578 135
imp 15579 89
all 15580
imp 15581 89
imp 108 15582
imp 15576 15583
all 15584
all 15585
spec 144 148 2020
spec 15586 148 15587
spec 15570 51 15588
spec 15555 5 15589
spec 92 148 2020
mp 15543 15590 15591
mp 392 15592 2020
mp 15510 15539 15593
= 15536 5209
= 15501 1
imp 15596 15520
spec 110 15536 2020
spec 15597 5209 15598
= 1 13382
subst 15600 5209 13705 13855 13853
+ 360 5
spec 13573 5 13574
= 15501 42
refl 15536
law 15605
subst 15604 148 360 12088 15606
subst 15596 15602 13705 15603 15607
subst 15596 13705 5209 15601 15608
mp 15595 15599 15609
mp 15506 15594 15610
mp 15440 15500 15611
mp 15405 15434 15612
= 3882 127
imp 15614 89
all 15615
imp 15616 89
= 15410 5180
imp 15618 89
all 15619
imp 15620 89
imp 121 15621
imp 15617 15622
= 4708 266
imp 15624 89
all 15625
imp 15626 89
* 750 17
+ 15628 1
= 15629 5766
imp 15630 89
all 15631
imp 15632 89
imp 108 15633
imp 15627 15634
all 15635
= 8415 112
imp 15637 89
all 15638
imp 15639 89
* 3238 17
+ 15641 1
= 15642 148
imp 15643 89
all 15644
imp 15645 89
imp 108 15646
imp 15640 15647
all 15648
all 15649
spec 157 334 2020
spec 15650 17 15651
spec 15636 5 15652
spec 15623 1 15653
mp 842 15654 2020
mp 108 15655 2020
mp 15401 15613 15656
intro 15657
intro 15658
intro 15659
gen 15660
gen 15661
gen 15662
gen 15663
mp 855 15396 15664
intro 15665
imp 785 227
all 15667
imp 835 15668
all 15669
imp 722 227
all 15671
ind 835
imp 359 723
spec 725 5 2020
spec 15674 1 15675
mp 722 15676 2020
subst 3481 1 51 15677 3518
spec 92 51 2020
subst 227 51 1 15678 15679
intro 15680
gen 15681
mp 15672 15673 15682
= 5 5755
imp 15684 89
imp 6195 15685
imp 15686 89
imp 15687 89
all 15688
imp 15689 89
imp 3438 15690
imp 5634 89
imp 5457 15692
all 15693
spec 810 17 2020
spec 15694 5 15695
spec 15691 1 15696
mp 785 15697 2020
mp 801 2020 2020
intro 15699
intro 15700
mp 803 2020 15701
intro 15702
dne 15703
subst 2949 5 800 15704 2961
spec 817 112 14917
imp 6195 227
spec 15707 1 2020
mp 799 2020 2020
intro 15709
intro 15710
mp 803 2020 15711
intro 15712
dne 15713
mp 799 15708 15714
mp 227 15706 15715
mp 945 15716 2020
subst 227 800 5 15705 15717
mp 392 2020 15718
intro 15719
gen 15720
mp 806 15698 15721
intro 15722
dne 15723
intro 15724
gen 15725
intro 15726
gen 15727
mp 15670 15683 15728
intro 15729
gen 15730
mp 838 15666 15731
intro 15732
+ 12840 1
= 15734 69
imp 15735 89
all 15736
imp 15737 89
= 223 12840
imp 15739 89
all 15740
imp 15741 89
= 15734 5
imp 15743 89
all 15744
imp 15745 89
imp 15746 227
imp 15742 15747
spec 4345 12840 4346
spec 15748 59 15749
= 51 12840
imp 3501 227
spec 110 51 2020
spec 15752 12840 15753
= 1 12840
refl 12840
law 15756
subst 15755 12840 51 12855 15757
mp 15751 15754 15758
mp 15742 15750 15759
= 15734 148
imp 15761 89
all 15762
imp 15763 89
imp 227 15764
imp 501 15765
= 10272 5180
imp 15767 89
all 15768
imp 15769 89
imp 108 15770
imp 945 15771
all 15772
spec 10287 5 10288
spec 15773 51 15774
spec 15766 1 15775
mp 392 15776 2020
mp 227 15777 2020
mp 15738 15760 15778
intro 15779
intro 15780
gen 15781
gen 15782
mp 819 15733 15783
intro 15784
imp 6201 89
= 112 3544
imp 15787 89
imp 3665 15788
imp 15789 89
imp 15790 89
all 15791
imp 15792 89
s 13916
= 7 15794
imp 15795 89
all 15796
imp 15797 89
* 1 15794
+ 15799 5
= 112 15800
imp 15801 89
all 15802
imp 15803 89
imp 15804 89
imp 15798 15805
imp 15806 89
imp 15807 89
all 15808
imp 7957 89
all 15810
imp 15811 89
all 15812
spec 748 5 2020
spec 15813 1 15814
spec 746 112 15815
= 127 3601
imp 15817 89
imp 3766 15818
imp 15819 89
imp 15820 89
all 15821
imp 15822 89
spec 15821 1 2020
= 127 239
imp 15825 89
all 15826
imp 15827 89
imp 15828 89
imp 237 15829
imp 15830 89
= 400 258
imp 15832 89
all 15833
imp 15834 89
imp 15835 89
imp 256 15836
imp 15837 89
= 400 521
imp 15839 89
all 15840
imp 15841 89
imp 15842 89
imp 520 15843
imp 15844 89
imp 15838 15845
imp 1597 15846
all 15847
all 15848
= 169 1602
imp 15850 89
all 15851
imp 15852 89
+ 1607 17
= 127 15854
imp 15855 89
all 15856
imp 15857 89
imp 15858 89
imp 15853 15859
imp 15860 89
imp 15861 89
imp 15849 15862
imp 15863 89
imp 15864 89
imp 15831 15865
imp 15866 89
imp 15867 89
all 15868
imp 15869 89
spec 3663 17 2020
= 231 8026
imp 15872 89
all 15873
imp 15874 89
+ 8031 51
= 112 15876
imp 15877 89
all 15878
imp 15879 89
imp 15880 89
imp 15875 15881
imp 15882 89
* 270 127
s 15884
= 408 15885
imp 15886 89
all 15887
imp 15888 89
* 1 15885
+ 15890 406
= 266 15891
imp 15892 89
all 15893
imp 15894 89
imp 15895 89
imp 15889 15896
imp 15897 89
imp 1208 15898
imp 512 15899
all 15900
all 15901
imp 15902 15808
imp 15903 89
imp 15904 89
imp 15883 15905
imp 15906 89
spec 15868 5 2020
mp 15883 2020 2020
= 335 3551
imp 15910 89
all 15911
imp 15912 89
* 1264 266
s 15914
= 516 15915
imp 15916 89
all 15917
imp 15918 89
* 1 15915
+ 15920 514
= 400 15921
imp 15922 89
all 15923
imp 15924 89
imp 15925 89
imp 15919 15926
imp 15927 89
imp 8778 15928
imp 15913 15929
* 270 400
s 15931
= 1348 15932
imp 15933 89
all 15934
imp 15935 89
* 1 15932
+ 15937 1346
= 314 15938
imp 15939 89
all 15940
imp 15941 89
imp 15942 89
imp 15936 15943
imp 15944 89
imp 1084 15945
imp 3701 15946
all 15947
spec 15948 5 2020
spec 15930 1 15949
= 1920 3238
imp 15951 89
all 15952
imp 15953 89
imp 2829 4531
imp 9246 15955
spec 4875 400 4876
spec 15956 750 15957
mp 512 15958 2020
spec 102 400 2020
mp 15954 15959 15960
mp 3380 15950 15961
mp 1208 15962 2020
intro 15963
intro 15964
gen 15965
gen 15966
mp 15902 2020 15967
mp 15807 15968 2020
intro 15969
mp 15904 15909 15970
intro 15971
mp 15907 15908 15972
intro 15973
mp 15870 15871 15974
intro 15975
mp 3665 2020 15976
* 3384 17
s 15978
= 695 15979
imp 15980 89
all 15981
imp 15982 89
* 1 15979
+ 15984 693
= 112 15985
imp 15986 89
all 15987
imp 15988 89
imp 15989 89
imp 15983 15990
imp 15991 89
= 565 15979
imp 15993 89
all 15994
imp 15995 89
+ 15984 127
= 112 15997
imp 15998 89
all 15999
imp 16000 89
imp 16001 89
imp 15996 16002
imp 16003 89
* 3559 112
s 16005
= 3882 16006
imp 16007 89
all 16008
imp 16009 89
* 1 16006
+ 16011 266
= 127 16012
imp 16013 89
all 16014
imp 16015 89
imp 16016 89
imp 16010 16017
imp 16018 89
= 7 16006
imp 16020 89
all 16021
imp 16022 89
+ 16011 5
= 127 16024
imp 16025 89
all 16026
imp 16027 89
imp 16028 89
imp 16023 16029
imp 16030 89
imp 16031 3803
imp 16019 16032
* 3705 127
s 16034
= 169 16035
imp 16036 89
all 16037
imp 16038 89
* 1 16035
+ 16040 17
= 266 16041
imp 16042 89
all 16043
imp 16044 89
imp 16045 89
imp 16039 16046
imp 16047 89
= 7 16035
imp 16049 89
all 16050
imp 16051 89
+ 16040 5
= 266 16053
imp 16054 89
all 16055
imp 16056 89
imp 16057 89
imp 16052 16058
imp 16059 89
imp 16060 104
imp 16048 16061
all 16062
imp 8778 104
imp 8766 16064
all 16065
all 16066
= 314 666
imp 16068 89
all 16069
imp 16070 89
imp 16071 89
imp 664 16072
imp 16073 89
= 314 678
imp 16075 89
all 16076
imp 16077 89
imp 16078 89
imp 677 16079
imp 16080 89
imp 16081 104
imp 16074 16082
all 16083
all 16084
all 16085
spec 691 17 2020
spec 16086 5 16087
spec 16067 425 16088
spec 16063 112 16089
spec 16033 3544 16090
mp 16004 16091 2020
= 3882 533
imp 16093 89
all 16094
imp 16095 89
= 4708 750
imp 16097 89
all 16098
imp 16099 89
* 750 112
s 16101
= 7 16102
imp 16103 89
all 16104
imp 16105 89
* 1 16102
+ 16107 5
= 127 16108
imp 16109 89
all 16110
imp 16111 89
imp 16112 89
imp 16106 16113
imp 16114 89
= 317 16006
imp 16116 89
all 16117
imp 16118 89
+ 16011 315
= 127 16120
imp 16121 89
all 16122
imp 16123 89
imp 16124 89
imp 16119 16125
imp 16126 89
imp 16115 16127
imp 16100 16128
imp 3380 15899
all 16130
spec 16131 127 2020
spec 16129 1 16132
spec 92 425 2020
mp 16096 16133 16134
mp 15807 16135 2020
mp 15992 16092 16136
mp 15787 15977 16137
intro 16138
mp 15790 15824 16139
intro 16140
mp 15823 2020 16141
intro 16142
gen 16143
mp 15809 15816 16144
intro 16145
dne 16146
intro 16147
mp 773 2020 2020
intro 16149
intro 16150
mp 775 2020 16151
intro 16152
dne 16153
mp 773 16148 16154
intro 16155
mp 757 2020 2020
intro 16157
intro 16158
mp 775 2020 16159
intro 16160
dne 16161
mp 757 16156 16162
intro 16163
mp 776 2020 2020
intro 16165
intro 16166
mp 778 2020 16167
intro 16168
dne 16169
mp 776 16164 16170
intro 16171
mp 778 2020 8668
intro 16173
dne 16174
mp 246 16172 16175
intro 16176
mp 779 16177 2020
mp 15793 2020 16178
intro 16179
gen 16180
mp 781 2020 16181
intro 16182
dne 16183
mp 15786 2020 16184
intro 16185
gen 16186
mp 784 2020 16187
intro 16188
dne 16189
intro 16190
gen 16191
gen 16192
gen 16193
mp 811 15785 16194
intro 16195
imp 653 89
all 16197
+ 1032 5
= 16199 17
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
imp 677 16204
imp 16205 89
imp 16206 89
all 16207
imp 16208 89
* 193 5
spec 737 16210 2020
spec 16209 17 16211
imp 685 89
all 16213
imp 16214 89
spec 16213 1 2020
= 16199 266
imp 16217 89
all 16218
imp 16219 89
imp 16220 89
imp 677 16221
imp 16222 89
imp 16223 685
* 958 1
+ 16225 5
= 16226 400
imp 16227 89
all 16228
imp 16229 89
imp 16230 89
imp 7816 16231
imp 16232 89
imp 16233 7825
all 16234
= 646 314
imp 16236 89
all 16237
imp 16238 89
imp 16239 89
imp 256 16240
imp 16241 89
= 314 258
imp 16243 89
all 16244
imp 16245 89
imp 16246 89
imp 256 16247
imp 16248 89
imp 16242 16249
all 16250
all 16251
spec 742 112 2020
spec 16252 17 16253
spec 16235 5 16254
spec 16224 1 16255
mp 653 16256 2020
mp 265 16216 16257
intro 16258
mp 16215 2020 16259
intro 16260
gen 16261
mp 16198 16212 16262
intro 16263
dne 16264
gen 16265
gen 16266
gen 16267
mp 749 16196 16268
intro 16269
mp 256 2020 2020
intro 16271
intro 16272
mp 652 2020 16273
intro 16274
dne 16275
mp 256 2020 16276
mp 650 2020 2020
intro 16278
intro 16279
mp 652 2020 16280
intro 16281
dne 16282
spec 668 1 2020
= 266 1
+ 10161 17
= 16286 42
= 1032 665
spec 66 252 2020
spec 16288 1 16289
refl 646
law 16291
subst 16287 645 257 16290 16292
= 1 16286
subst 16294 646 127 2020 16292
subst 16285 646 258 16293 16295
mp 259 16284 16296
intro 16297
mp 670 2020 16298
intro 16299
gen 16300
mp 649 16283 16301
intro 16302
dne 16303
mp 262 16277 16304
intro 16305
intro 16306
gen 16307
gen 16308
gen 16309
gen 16310
mp 743 16270 16311
intro 16312
= 631 168
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 630 16318
imp 16319 89
imp 16320 89
all 16321
imp 16322 89
imp 736 16323
all 16324
= 7 168
imp 16326 89
all 16327
imp 16328 89
+ 14047 5
= 16330 0
imp 16331 89
all 16332
imp 16333 89
imp 16334 89
imp 16329 16335
imp 16336 89
imp 16337 89
all 16338
imp 16339 89
ind 736
+ 58 0
= 16342 0
imp 16343 89
all 16344
imp 16345 89
imp 16346 89
imp 488 16347
imp 16348 89
spec 16338 0 2020
* 193 0
+ 16351 0
= 16352 0
spec 16344 0 2020
* 6 0
+ 16355 0
= 16356 1
mul0 193
law 16358
add0 16351
law 16360
subst 16357 16351 0 16359 16361
mp 16353 16354 16362
intro 16363
mp 16346 14863 16364
intro 16365
mp 16349 16350 16366
intro 16367
mp 16340 16341 16368
+ 602 5
= 16370 334
imp 16371 89
all 16372
imp 16373 89
imp 16374 89
imp 12347 16375
imp 16376 89
imp 16377 89
all 16378
imp 16379 89
mp 730 2020 2020
intro 16381
intro 16382
mp 732 2020 16383
intro 16384
dne 16385
+ 13455 5
= 16387 425
imp 16388 89
all 16389
imp 16390 89
imp 16391 89
imp 12429 16392
imp 16393 89
imp 16394 89
all 16395
imp 16396 89
imp 1344 89
= 8065 425
imp 16399 89
all 16400
imp 16401 89
+ 602 168
= 16403 334
imp 16404 89
all 16405
imp 16406 89
imp 16407 89
imp 16402 16408
imp 16409 89
spec 16395 6 2020
imp 13278 89
= 1265 5
imp 16413 89
all 16414
imp 16415 89
imp 16412 16416
imp 4531 16417
spec 210 6 2020
spec 16418 334 16419
mp 9401 16420 2020
mp 16398 16421 2020
mp 16402 2020 16422
+ 618 6
= 16424 168
spec 16405 1 2020
+ 426 168
= 16427 1
s 631
+ 426 17
s 16430
= 16431 193
refl 16429
law 16433
subst 16432 631 17 2020 16434
addS 618 5
law 16436
subst 16428 16429 168 16435 16437
mp 16425 16426 16438
intro 16439
mp 16407 16423 16440
intro 16441
mp 16410 16411 16442
intro 16443
mp 16397 2020 16444
intro 16445
+ 602 0
= 16447 334
imp 16448 89
all 16449
imp 16450 89
imp 16451 89
imp 10261 16452
imp 16453 89
spec 16395 0 2020
spec 488 112 2020
mp 10261 2020 16456
* 334 193
+ 16458 0
= 16459 168
spec 16449 193 2020
* 425 6
+ 16462 0
= 16463 1
+ 618 334
+ 426 425
= 16466 1
+ 64 1
+ 64 168
= 16468 16469
= 1 425
subst 4357 6 334 2020 4359
refl 334
law 16473
subst 16471 334 6 16472 16474
+ 58 6
refl 16476
law 16477
subst 16470 6 334 16475 16478
subst 16467 16424 168 16438 16479
mulS 334 1
law 16481
add0 16458
law 16483
subst 16464 16458 16465 16482 16484
subst 16464 16465 168 16480 16485
mp 16460 16461 16486
intro 16487
mp 16451 16457 16488
intro 16489
mp 16454 16455 16490
intro 16491
mp 16397 2020 16492
intro 16493
mp 16398 16446 16494
intro 16495
dne 16496
mp 16397 2020 16497
intro 16498
gen 16499
mp 729 16386 16500
intro 16501
dne 16502
intro 16503
mp 630 2020 2020
intro 16505
intro 16506
mp 732 2020 16507
intro 16508
dne 16509
mp 630 16504 16510
mp 16380 2020 16511
intro 16512
gen 16513
mp 735 2020 16514
intro 16515
dne 16516
intro 16517
gen 16518
mp 16325 16369 16519
gen 16520
mp 738 16313 16521
intro 16522
= 5 51
= 17 51
= 565 8026
imp 16526 89
all 16527
imp 16528 89
+ 8031 127
= 112 16530
imp 16531 89
all 16532
imp 16533 89
imp 16534 89
imp 16529 16535
imp 16536 89
= 112 1
imp 8039 16538
imp 16537 16539
= 169 7988
imp 16541 89
all 16542
imp 16543 89
+ 7993 17
= 127 16545
imp 16546 89
all 16547
imp 16548 89
imp 16549 89
imp 16544 16550
imp 16551 89
= 7 7988
imp 16553 89
all 16554
imp 16555 89
+ 7993 5
= 127 16557
imp 16558 89
all 16559
imp 16560 89
imp 16561 89
imp 16556 16562
imp 16563 89
imp 16564 104
imp 16552 16565
all 16566
= 400 666
imp 16568 89
all 16569
imp 16570 89
imp 16571 89
imp 664 16572
imp 16573 89
= 400 678
imp 16575 89
all 16576
imp 16577 89
imp 16578 89
imp 677 16579
imp 16580 89
imp 16581 104
imp 16574 16582
all 16583
all 16584
all 16585
spec 691 5 2020
spec 16586 1 16587
spec 689 0 16588
spec 16567 17 16589
spec 16540 51 16590
mp 347 16591 2020
mp 246 16592 2020
intro 16593
mp 347 2020 2020
intro 16595
intro 16596
mp 712 2020 16597
intro 16598
dne 16599
mp 347 16594 16600
intro 16601
mp 711 2020 2020
intro 16603
intro 16604
mp 712 2020 16605
intro 16606
dne 16607
mp 711 16602 16608
intro 16609
mp 713 2020 2020
intro 16611
intro 16612
mp 715 2020 16613
intro 16614
dne 16615
mp 713 16610 16616
intro 16617
mp 715 2020 8668
intro 16619
dne 16620
mp 246 16618 16621
intro 16622
mp 716 16623 2020
mp 16525 2020 16624
intro 16625
gen 16626
mp 718 2020 16627
intro 16628
dne 16629
mp 16524 2020 16630
intro 16631
gen 16632
mp 721 2020 16633
intro 16634
dne 16635
intro 16636
gen 16637
gen 16638
mp 726 16523 16639
intro 16640
+ 1032 17
= 16642 266
imp 16643 89
all 16644
imp 16645 89
imp 16646 89
imp 664 16647
imp 16648 89
+ 10314 112
= 16650 400
imp 16651 89
all 16652
imp 16653 89
imp 16654 89
imp 10142 16655
imp 16656 89
= 7 9494
imp 16658 89
all 16659
imp 16660 89
+ 10314 5
= 16662 400
imp 16663 89
all 16664
imp 16665 89
imp 16666 89
imp 16661 16667
imp 16668 89
imp 16669 3477
imp 16657 16670
+ 10326 17
= 16672 314
imp 16673 89
all 16674
imp 16675 89
imp 16676 89
imp 9529 16677
imp 16678 89
= 7 9525
imp 16680 89
all 16681
imp 16682 89
+ 10326 5
= 16684 314
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 16683 16689
imp 16690 89
imp 16691 104
imp 16679 16692
all 16693
= 619 405
imp 16695 89
all 16696
imp 16697 89
imp 16698 89
imp 617 16699
imp 16700 89
= 631 405
imp 16702 89
all 16703
imp 16704 89
imp 16705 89
imp 630 16706
imp 16707 89
imp 16708 104
imp 16701 16709
all 16710
all 16711
spec 643 127 2020
spec 16712 251 16713
spec 16694 5 16714
spec 16671 1 16715
+ 9499 5
= 400 16717
imp 16718 89
all 16719
imp 16720 89
imp 16721 89
imp 16661 16722
imp 16723 89
imp 16724 16669
+ 10348 5
= 16726 314
imp 16727 89
all 16728
imp 16729 89
imp 16730 89
imp 1075 16731
imp 16732 89
imp 1084 16733
all 16734
= 405 258
imp 16736 89
all 16737
imp 16738 89
imp 16739 89
imp 256 16740
imp 16741 89
= 646 405
imp 16743 89
all 16744
imp 16745 89
imp 16746 89
imp 256 16747
imp 16748 89
imp 16742 16749
all 16750
all 16751
spec 657 127 2020
spec 16752 112 16753
spec 16735 17 16754
spec 16725 5 16755
mp 673 16756 2020
mp 16649 16716 16757
spec 16725 1 16755
mp 685 16759 2020
mp 16223 16758 16760
intro 16761
intro 16762
gen 16763
gen 16764
gen 16765
gen 16766
gen 16767
mp 692 16641 16768
intro 16769
mp 264 2020 16273
intro 16771
dne 16772
mp 256 2020 16773
spec 16644 1 2020
= 16286 1
subst 16776 258 127 10083 16293
mp 647 16775 16777
intro 16778
mp 16646 2020 16779
intro 16780
gen 16781
mp 261 10073 16782
intro 16783
dne 16784
mp 650 16774 16785
intro 16786
intro 16787
gen 16788
gen 16789
gen 16790
gen 16791
mp 658 16770 16792
intro 16793
imp 604 89
all 16795
= 600 16430
= 10690 5850
= 127 112
imp 16798 16799
= 5829 13
= 266 5
imp 16801 16802
all 16803
spec 46 112 2020
spec 16804 17 16805
spec 16800 426 16806
+ 13916 127
= 16808 1
= 400 1
+ 13455 112
+ 13916 112
= 16811 16812
imp 456 3477
imp 121 16814
spec 214 5 2020
spec 16815 1 16816
= 335 533
imp 16818 89
all 16819
imp 16820 89
= 565 750
imp 16822 89
all 16823
imp 16824 89
+ 534 112
= 16826 400
+ 13455 127
= 16828 400
imp 16829 204
imp 16827 16830
imp 16825 16831
= 3882 3238
imp 16833 89
all 16834
imp 16835 89
+ 1601 127
= 16837 314
* 750 1
+ 16839 266
= 16840 314
imp 16841 204
imp 16838 16842
imp 16836 16843
all 16844
= 4708 3551
imp 16846 89
all 16847
imp 16848 89
+ 3239 266
= 16850 405
* 3238 1
+ 16852 17
= 16853 405
imp 16854 204
imp 16851 16855
imp 16849 16856
all 16857
all 16858
= 565 3697
imp 16860 89
all 16861
imp 16862 89
+ 3740 112
= 16864 513
* 3551 1
+ 16866 17
= 16867 513
imp 16868 204
imp 16865 16869
imp 16863 16870
all 16871
all 16872
all 16873
= 600 1345
= 603 1345
imp 16876 204
imp 16875 16877
imp 599 16878
all 16879
all 16880
all 16881
all 16882
spec 612 266 2020
spec 16883 127 16884
spec 16874 17 16885
spec 16859 112 16886
spec 16845 1 16887
spec 16832 5 16888
mp 16821 16889 2020
mp 604 16890 2020
mp 601 16891 2020
mp 108 16817 16892
= 3882 750
imp 16894 89
all 16895
imp 16896 89
= 16808 400
= 16811 400
imp 16899 456
imp 16898 16900
imp 16897 16901
= 4708 3238
imp 16903 89
all 16904
imp 16905 89
+ 1601 266
= 16907 314
+ 16839 127
= 16909 314
imp 16910 204
imp 16908 16911
imp 16906 16912
all 16913
= 8415 3551
imp 16915 89
all 16916
imp 16917 89
+ 3239 400
= 16919 405
imp 16920 16855
imp 16918 16921
all 16922
all 16923
spec 16874 112 16885
spec 16924 17 16925
spec 16914 5 16926
spec 16902 1 16927
mp 599 16928 2020
mp 601 16929 2020
mp 604 16930 2020
mp 204 16893 16931
subst 2949 5 1 16932 2961
subst 3481 1 5 16933 3518
refl 16430
law 16935
subst 16813 5 1 16934 16936
= 1 16826
refl 603
law 16939
subst 16938 603 266 2020 16940
subst 16810 603 16430 16937 16941
subst 16809 266 16430 16942 2020
mp 16797 16807 16943
mp 6244 2020 16944
intro 16945
gen 16946
mp 16796 2020 16947
intro 16948
dne 16949
mp 37 2020 16950
intro 16951
gen 16952
mp 622 2020 16953
intro 16954
dne 16955
intro 16956
mp 635 2020 2020
intro 16958
intro 16959
mp 637 2020 16960
intro 16961
dne 16962
mp 635 16957 16963
intro 16964
mp 637 2020 16507
intro 16966
dne 16967
mp 630 16965 16968
intro 16969
mp 638 16970 2020
intro 16971
mp 623 2020 2020
intro 16973
intro 16974
mp 625 2020 16975
intro 16976
dne 16977
mp 623 16972 16978
intro 16979
mp 617 2020 2020
intro 16981
intro 16982
mp 625 2020 16983
intro 16984
dne 16985
mp 617 16980 16986
intro 16987
mp 626 16988 2020
intro 16989
intro 16990
gen 16991
gen 16992
gen 16993
gen 16994
mp 644 16794 16995
intro 16996
s 16808
+ 16998 1
= 16999 16808
imp 17000 89
all 17001
imp 17002 89
spec 181 600 2020
+ 16826 1
= 17005 16808
imp 17006 89
all 17007
imp 17008 89
= 16999 16826
imp 17010 89
all 17011
imp 17012 89
+ 16101 266
s 17014
+ 17015 1
+ 15628 127
= 17016 17017
imp 17018 89
all 17019
imp 17020 89
+ 17017 1
= 17022 5
imp 17023 89
all 17024
imp 17025 89
= 17016 5
imp 17027 89
all 17028
imp 17029 89
imp 17026 17030
imp 17021 17031
* 3238 127
+ 17033 400
s 17034
+ 17035 1
= 17036 17
imp 17037 89
all 17038
imp 17039 89
= 17036 5
imp 17041 89
all 17042
imp 17043 89
imp 108 17044
imp 17040 17045
all 17046
s 600
spec 125 17048 2020
spec 17047 603 17049
spec 17032 600 17050
+ 13916 533
+ 17052 1
= 17053 16826
imp 17054 89
all 17055
imp 17056 89
= 16999 17052
imp 17058 89
all 17059
imp 17060 89
+ 16101 750
= 17016 17062
imp 17063 89
all 17064
imp 17065 89
+ 17062 1
= 17067 5
imp 17068 89
all 17069
imp 17070 89
imp 17071 17030
imp 17066 17072
spec 17047 16466 17049
spec 17073 603 17074
+ 13916 425
+ 17076 1
= 17077 17052
imp 17078 89
all 17079
imp 17080 89
= 16999 17076
imp 17082 89
all 17083
imp 17084 89
+ 16101 533
= 17016 17086
imp 17087 89
all 17088
imp 17089 89
+ 17086 1
= 17091 5
imp 17092 89
all 17093
imp 17094 89
imp 17095 17030
imp 17090 17096
+ 426 334
spec 17047 17098 17049
spec 17097 16466 17099
= 17048 17098
= 16998 1
imp 17102 17030
spec 110 17048 2020
spec 17103 17098 17104
= 1 17076
addS 426 112
law 17107
refl 17098
law 17109
subst 17106 17098 17048 17108 17110
mp 17101 17105 17111
mp 17085 17100 17112
+ 13916 1
= 17114 13916
imp 17115 89
all 17116
imp 17117 89
+ 16101 1
= 17119 16101
imp 17120 89
all 17121
imp 17122 89
+ 16101 5
= 17091 17124
imp 17125 89
all 17126
imp 17127 89
imp 4694 17128
imp 17123 17129
+ 17033 1
= 17131 17033
imp 17132 89
all 17133
imp 17134 89
+ 17033 17
+ 17136 1
+ 17033 5
= 17137 17138
imp 17139 89
all 17140
imp 17141 89
imp 108 17142
imp 17135 17143
all 17144
+ 8529 1
= 17146 112
imp 17147 89
all 17148
imp 17149 89
+ 8529 17
+ 17151 1
= 17152 135
imp 17153 89
all 17154
imp 17155 89
imp 108 17156
imp 17150 17157
all 17158
all 17159
spec 144 426 2020
spec 17160 426 17161
spec 17145 334 17162
spec 17130 425 17163
spec 92 426 2020
mp 17118 17164 17165
mp 599 17166 2020
mp 17081 17113 17167
mp 17061 17075 17168
+ 534 1
= 17170 16826
imp 17171 89
all 17172
imp 17173 89
= 17053 534
imp 17175 89
all 17176
imp 17177 89
= 17067 15628
imp 17179 89
all 17180
imp 17181 89
= 15629 5
imp 17183 89
all 17184
imp 17185 89
imp 17186 17071
imp 17182 17187
+ 17033 3238
+ 17189 1
= 17190 17
imp 17191 89
all 17192
imp 17193 89
= 17190 5
imp 17195 89
all 17196
imp 17197 89
imp 108 17198
imp 17194 17199
all 17200
spec 125 16466 2020
spec 17201 602 17202
spec 17188 603 17203
* 533 168
+ 17205 1
= 17206 534
imp 17207 89
all 17208
imp 17209 89
= 17053 17205
imp 17211 89
all 17212
imp 17213 89
* 750 334
= 17067 17215
imp 17216 89
all 17217
imp 17218 89
+ 17215 1
= 17220 5
imp 17221 89
all 17222
imp 17223 89
imp 17224 17071
imp 17219 17225
spec 17201 16462 17202
spec 17226 602 17227
= 16466 16462
= 17052 1
imp 17230 17071
spec 110 16466 2020
spec 17231 16462 17232
= 1 17205
mulS 425 5
law 17235
refl 16462
law 17237
subst 17234 16462 16466 17236 17238
mp 17229 17233 17239
mp 17214 17228 17240
= 17220 1601
imp 17242 89
all 17243
imp 17244 89
imp 4531 17245
imp 16100 17246
= 8415 3238
imp 17248 89
all 17249
imp 17250 89
= 15642 3239
imp 17252 89
all 17253
imp 17254 89
imp 108 17255
imp 17251 17256
all 17257
= 8428 112
imp 17259 89
all 17260
imp 17261 89
* 3551 17
+ 17263 1
= 17264 148
imp 17265 89
all 17266
imp 17267 89
imp 108 17268
imp 17262 17269
all 17270
all 17271
spec 157 425 2020
spec 17272 425 17273
spec 17258 6 17274
spec 17247 1 17275
mp 16096 17276 16134
mp 186 17277 2020
mp 17210 17241 17278
mp 17178 17204 17279
= 603 603
spec 17172 17 2020
mp 17281 17282 16940
intro 17283
mp 17174 17280 17284
mp 17057 17169 17285
mp 17013 17051 17286
= 603 600
= 16826 1
imp 17289 17026
spec 110 603 2020
spec 17290 600 17291
= 1 16808
refl 600
law 17294
subst 17293 600 266 2020 17295
subst 17289 266 600 17296 2020
mp 17288 17292 17297
mp 17009 17287 17298
mp 17003 17004 17299
intro 17300
imp 204 89
spec 220 5 6837
mp 17302 17303 2020
mp 186 17301 17304
intro 17305
dne 17306
intro 17307
intro 17308
intro 17309
gen 17310
gen 17311
gen 17312
gen 17313
gen 17314
gen 17315
mp 613 16997 17316
intro 17317
mp 506 2020 6965
= 113 0
imp 17320 89
all 17321
imp 17322 89
imp 1117 227
imp 945 17324
spec 4345 17 4346
spec 17325 0 17326
mp 501 17327 2020
imp 16538 1117
spec 110 17 2020
spec 17329 0 17330
mp 507 17331 2020
mp 17323 17328 17332
mp 1302 7134 17333
intro 17334
dne 17335
intro 17336
mp 508 2020 17337
spec 576 1 2020
mp 461 6793 2020
intro 17340
mp 464 6993 17341
intro 17342
mp 467 17339 17343
intro 17344
intro 17345
intro 17346
mp 580 17338 17347
intro 17348
mp 583 17319 17349
intro 17350
intro 17351
intro 17352
intro 17353
intro 17354
intro 17355
gen 17356
gen 17357
gen 17358
gen 17359
mp 595 17318 17360
intro 17361
mp 186 2020 17304
intro 17363
dne 17364
intro 17365
gen 17366
gen 17367
mp 493 17362 17368
intro 17369
imp 97 488
spec 175 0 2020
spec 17371 1 17372
mp 97 17373 2963
gen 17374
mp 489 17370 17375
intro 17376
mp 475 2020 2020
intro 17378
intro 17379
mp 477 2020 17380
intro 17381
dne 17382
mp 472 2020 2020
intro 17384
intro 17385
mp 474 17383 17386
intro 17387
dne 17388
mp 388 17389 2020
mp 392 17390 2020
intro 17391
intro 17392
intro 17393
gen 17394
gen 17395
gen 17396
mp 484 17377 17397
intro 17398
imp 711 290
imp 17400 89
imp 17401 89
imp 246 17402
imp 17403 89
imp 17404 89
all 17405
imp 17406 89
imp 17407 89
all 17408
imp 17409 89
= 7 8025
imp 17411 89
all 17412
imp 17413 89
imp 17414 89
imp 227 17415
imp 17416 89
imp 17417 89
imp 17410 17418
imp 17419 89
spec 371 51 2020
spec 301 5 2020
mp 17410 2020 17422
= 1 8025
refl 232
law 17425
subst 17424 232 5 12147 17426
subst 186 5 232 17427 2020
mp 17414 9365 17428
intro 17429
mp 17417 17423 17430
intro 17431
mp 17420 17421 17432
intro 17433
intro 17434
intro 17435
mp 375 7123 17436
intro 17437
mp 378 6907 17438
intro 17439
intro 17440
gen 17441
gen 17442
mp 384 17399 17443
intro 17444
= 51 239
imp 17446 89
all 17447
imp 17448 89
imp 17449 89
imp 237 17450
imp 17451 89
= 51 258
imp 17453 89
all 17454
imp 17455 89
imp 17456 89
imp 256 17457
imp 17458 89
s 457
+ 17460 1
= 17461 272
imp 17462 89
all 17463
imp 17464 89
+ 277 457
= 51 17466
imp 17467 89
all 17468
imp 17469 89
imp 17470 89
imp 17465 17471
imp 17472 89
imp 17459 17473
imp 250 17474
all 17475
all 17476
imp 17452 89
imp 17477 17478
imp 17479 89
imp 17480 89
imp 17452 17481
imp 17482 89
imp 17483 89
all 17484
imp 17485 89
spec 299 51 2020
s 12840
= 231 17488
imp 17489 89
all 17490
imp 17491 89
* 1 17488
+ 17493 51
= 51 17494
imp 17495 89
all 17496
imp 17497 89
imp 17498 89
imp 17492 17499
imp 17500 89
* 168 51
s 17502
= 7 17503
imp 17504 89
all 17505
imp 17506 89
* 1 17503
+ 17508 5
= 51 17509
imp 17510 89
all 17511
imp 17512 89
imp 17513 89
imp 17507 17514
imp 17515 89
+ 15474 1
* 270 51
s 17518
= 17517 17519
imp 17520 89
all 17521
imp 17522 89
* 1 17519
+ 17524 360
= 51 17525
imp 17526 89
all 17527
imp 17528 89
imp 17529 89
imp 17523 17530
imp 17531 89
imp 17516 17532
imp 250 17533
all 17534
all 17535
imp 17501 89
imp 17536 17537
imp 17538 89
imp 17539 89
imp 17501 17540
imp 17541 89
spec 17484 51 2020
+ 230 0
= 17544 17488
spec 17490 0 2020
= 17544 1
+ 51 51
= 1 17488
= 17488 1
= 1 17548
= 17548 1
+ 51 0
s 17553
= 17554 193
add0 51
law 17556
refl 17554
law 17558
subst 17555 17553 51 17557 17559
addS 51 0
law 17561
subst 17552 17554 230 17560 17562
refl 17548
law 17564
subst 17551 17548 230 17563 17565
= 17488 193
refl 17488
law 17568
subst 17567 12840 51 12855 17569
subst 17550 230 17548 17566 17570
subst 17549 17488 17548 17571 17569
+ 17548 0
add0 17548
law 17574
= 17544 13313
refl 17544
law 17577
subst 17576 230 17548 17566 17578
subst 17547 17573 17548 17575 17579
subst 17547 17548 17488 17572 17580
mp 17545 17546 17581
intro 17582
mp 17492 2020 17583
* 0 17488
+ 17585 51
= 51 17586
spec 17496 0 2020
= 1 17586
= 17586 1
+ 0 51
spec 3 51 2020
= 17586 13308
= 17585 1
* 0 17548
spec 49 17548 2020
= 17585 48
refl 17585
law 17598
subst 17597 17488 17548 17571 17599
subst 17594 17595 0 17596 17600
refl 17586
law 17602
subst 17593 17585 0 17601 17603
subst 17590 17591 51 17592 17604
subst 17589 17586 51 17605 17603
mp 17587 17588 17606
intro 17607
mp 17498 17584 17608
intro 17609
mp 17501 2020 17610
mp 17536 2020 9451
mp 17501 17612 17610
intro 17613
mp 17539 17611 17614
intro 17615
mp 17542 17543 17616
intro 17617
mp 17486 17487 17618
intro 17619
gen 17620
mp 302 17445 17621
intro 17622
mp 227 5067 2020
mp 5063 17624 5074
intro 17625
mp 192 7022 17626
intro 17627
gen 17628
mp 229 17623 17629
intro 17630
imp 3481 89
spec 209 5 12546
imp 914 456
spec 206 5 2020
spec 17634 1 17635
mp 200 17636 2020
mp 204 17633 17637
subst 3481 1 5 2020 3518
mp 104 3480 17639
mp 108 2020 17640
intro 17641
mp 17632 17638 17642
intro 17643
gen 17644
gen 17645
mp 222 17631 17646
intro 17647
spec 4875 1 4876
spec 4544 5 17649
spec 8353 1 8354
mp 108 17651 2020
mp 187 17652 2020
mp 186 17650 17653
mp 204 17654 2020
mp 4865 4866 17655
intro 17656
dne 17657
intro 17658
intro 17659
gen 17660
gen 17661
mp 215 17648 17662
intro 17663
spec 840 1 2020
+ 425 5
= 17666 1
= 1 133
refl 135
law 17669
subst 17668 135 17 2020 17670
subst 3985 17 135 17671 3987
= 17666 128
+ 51 5850
+ 112 193
+ 127 6
= 1 17676
= 17676 1
+ 127 10902
= 17679 1
+ 51 5903
= 17681 223
spec 11132 1 11133
refl 5882
law 17684
subst 17682 113 5850 17683 17685
+ 127 223
+ 51 128
= 17687 17688
spec 11144 51 11145
spec 17689 1 17690
subst 17680 5882 17674 17686 17691
= 17676 128
refl 17675
law 17694
subst 17693 193 223 13327 17695
subst 17678 5881 17674 17692 17696
subst 17677 17675 17674 17697 17695
+ 5823 1
+ 5879 5
= 17700 1
+ 5879 1
= 17702 17688
spec 12715 112 12716
spec 17703 1 17704
subst 17701 5882 17674 17686 17705
= 17666 13
refl 335
law 17708
subst 17707 334 5823 11734 17709
subst 17667 17699 17674 17706 17710
subst 17667 17674 17675 17698 17711
subst 17673 193 5 7040 17712
subst 17667 135 17 17672 17713
mp 4539 17665 17714
intro 17715
mp 842 2020 17716
intro 17717
gen 17718
mp 196 7023 17719
intro 17720
dne 17721
mp 4542 2020 17722
intro 17723
= 112 113
subst 17725 0 1 5074 5623
subst 16538 25 5 2020 17726
mp 37 2020 17727
intro 17728
dne 17729
mp 4542 2020 17730
intro 17731
mp 192 17724 17732
intro 17733
dne 17734
mp 4542 2020 17735
intro 17736
gen 17737
mp 107 2020 17738
intro 17739
dne 17740
intro 17741
intro 17742
gen 17743
gen 17744
mp 211 17664 17745
intro 17746
= 8 168
imp 17748 89
all 17749
imp 17750 89
imp 490 17751
all 17752
imp 206 17753
all 17754
imp 97 89
imp 17756 1306
all 17757
ind 206
mp 97 2020 2963
intro 17760
dne 17761
intro 17762
gen 17763
mp 17758 17759 17764
= 25 334
imp 17766 89
all 17767
imp 17768 89
imp 7067 564
spec 17770 1 2020
mp 121 4707 2020
subst 4684 193 5 7040 17772
mp 4542 2020 17773
intro 17774
mp 914 17771 17775
mp 456 6772 17776
subst 7301 193 5 7040 17777
mp 17769 2020 17778
intro 17779
gen 17780
mp 196 7023 17781
intro 17782
dne 17783
mp 17751 2020 17784
intro 17785
spec 97 6 2020
subst 1263 0 1 5074 17787
mp 17751 2020 17788
intro 17789
mp 192 17786 17790
intro 17791
dne 17792
intro 17793
gen 17794
intro 17795
gen 17796
mp 17755 17765 17797
mp 207 17747 17798
intro 17799
= 193 0
imp 17801 89
= 6 193
imp 17803 89
all 17804
imp 17805 89
imp 17802 17806
imp 198 17807
all 17808
imp 307 89
= 0 193
imp 17811 89
all 17812
imp 17813 89
imp 17810 17814
ind 198
mp 307 2020 6356
intro 17817
dne 17818
intro 17819
mp 17815 17816 17820
= 193 193
spec 17804 1 2020
refl 193
law 17824
mp 17822 17823 17825
intro 17826
intro 17827
intro 17828
gen 17829
mp 17809 17821 17830
mp 199 17800 17831
intro 17832
mp 186 17650 2020
spec 110 1 2020
spec 109 5 17835
subst 2949 5 1 2020 2961
mp 3481 17836 17837
mp 204 17834 17838
mp 4865 4866 17839
intro 17840
intro 17841
gen 17842
gen 17843
mp 190 17833 17844
intro 17845
nz 1
law 17847
+ 5 193
= 17849 13283
+ 1 6
= 17851 13313
imp 17852 1254
+ 1 168
= 17854 13
= 168 5
imp 17855 17856
all 17857
spec 46 193 2020
spec 17858 0 17859
spec 17853 5 17860
+ 17 6
= 17862 1
= 1 5616
refl 13283
law 17865
subst 17864 13283 5 13287 17866
subst 13263 5 13283 17867 2020
+ 17 10902
= 17869 1
+ 17 223
= 17871 13272
spec 10986 51 10987
spec 17872 1 17873
subst 17870 12189 13260 13270 17874
= 17862 25
refl 17849
law 17877
subst 17876 193 223 13327 17878
subst 17863 12188 13260 17875 17879
subst 17863 13260 7 13302 17880
subst 17863 7 13283 17868 17881
mp 17850 17861 17882
mp 17801 17848 17883
mp 89 2020 17884
intro 17885
gen 17886
mp 179 2020 17887
intro 17888
dne 17889
intro 17890
gen 17891
mp 182 17846 17892
intro 17893
spec 15142 1 2020
+ 334 5
= 17896 193
= 1 135
refl 25
law 17899
subst 17898 25 5 2020 17900
subst 2949 5 25 17901 2961
= 17896 1
+ 51 42
s 25
s 135
= 1 17906
= 17906 1
+ 42 51
+ 5 112
+ 17910 51
= 17911 1
+ 1 5821
spec 12190 17 12192
+ 1 5849
+ 5 5854
= 17916 8
refl 17915
law 17918
subst 17917 5849 5821 5853 17919
+ 17910 1
= 17921 10984
spec 22 17 10686
spec 17922 51 17923
subst 17912 17915 17913 17920 17924
subst 17912 17913 17904 17914 17925
s 42
= 1 17911
+ 42 0
s 17929
+ 17910 0
s 17931
= 17932 193
add0 42
law 17934
refl 17930
law 17936
subst 17933 17929 42 17935 17937
addS 42 0
law 17939
subst 17912 17930 17927 17938 17940
refl 17909
law 17942
subst 17928 17909 17927 17941 17943
= 17906 193
spec 5851 1 5852
refl 17905
law 17947
subst 17945 25 42 17946 17948
subst 17908 17927 17909 17944 17949
subst 17908 17909 17904 17926 17950
subst 17907 17905 17904 17951 17948
+ 5823 5
= 17953 1
+ 51 135
= 17955 223
refl 13272
law 17957
subst 17956 25 42 17946 17958
= 17699 5882
spec 12715 17 12716
spec 17960 1 17961
subst 17954 13272 17904 17959 17962
= 17896 13
refl 169
law 17965
subst 17964 168 5821 5869 17966
subst 17903 13271 17904 17963 17967
subst 17903 17904 17905 17952 17968
subst 17897 25 5 17902 17969
mp 170 17895 17970
intro 17971
mp 15144 2020 17972
intro 17973
gen 17974
mp 107 2020 17975
intro 17976
dne 17977
intro 17978
gen 17979
gen 17980
mp 176 17894 17981
intro 17982
spec 130 1 2020
+ 113 5
= 17985 18
= 5904 113
= 5903 112
imp 17987 17988
= 8930 8
= 8929 5
imp 17990 17991
all 17992
spec 40 113 2020
spec 17993 17 17994
spec 17989 5 17995
+ 5903 17
= 17997 1
+ 1 17910
+ 133 5
= 1 18000
= 18000 1
+ 5816 5
= 18003 1
+ 5 5850
spec 32 112 11002
+ 17 5903
= 18007 25
refl 10984
law 18009
subst 18008 113 5850 17683 18010
+ 5816 1
+ 17 128
= 18012 18013
spec 10644 112 10645
spec 18014 1 18015
subst 18004 10984 18005 18011 18016
subst 18004 18005 17999 18006 18017
= 18000 13
spec 11132 5 11133
refl 159
law 18021
subst 18019 135 17910 18020 18022
subst 18002 17921 17999 18018 18023
subst 18001 159 17999 18024 18022
+ 5850 5
+ 5 127
+ 18027 17
= 18028 1
+ 1 135
+ 5 133
= 18031 8
refl 18030
law 18033
subst 18032 135 17910 18020 18034
+ 18027 1
= 18036 5885
spec 22 112 10686
spec 18037 5 18038
subst 18029 18030 17999 18035 18039
= 17997 42
refl 17985
law 18042
subst 18041 113 5850 17683 18043
subst 17998 18026 17999 18040 18044
subst 17998 17999 159 18025 18045
subst 17998 159 18 2020 18046
mp 17986 17996 18047
mp 114 17984 18048
intro 18049
mp 132 2020 18050
intro 18051
gen 18052
mp 162 2020 18053
intro 18054
dne 18055
intro 18056
gen 18057
gen 18058
gen 18059
mp 167 17983 18060
intro 18061
= 15544 146
imp 18063 89
all 18064
imp 18065 89
= 15556 1555
imp 18067 89
all 18068
imp 18069 89
+ 360 5094
+ 1555 18071
= 18072 146
spec 18068 18071 2020
+ 7851 64
+ 5666 18075
= 18076 800
= 1 10532
refl 1037
law 18079
subst 18078 1037 127 2020 18080
subst 10080 127 1037 18081 10082
* 10532 5
+ 7851 18083
+ 5666 18084
* 10532 1
= 18085 18086
= 1 5903
refl 113
law 18089
subst 18088 113 17 2020 18090
subst 3985 17 113 18091 3987
= 18085 1
+ 360 1219
+ 3544 18094
+ 64 18095
* 1037 113
* 10532 5903
= 1 18098
= 18098 1
+ 5 266
* 18101 5850
+ 17 400
* 18103 18027
= 18104 1
+ 64 360
+ 3544 1219
+ 18106 18107
+ 1307 7851
+ 693 7759
+ 18109 18110
= 18111 1
+ 360 18107
+ 64 18113
+ 7851 18110
+ 1307 18115
= 18116 11397
+ 7851 3809
+ 693 12700
= 18118 18119
spec 13735 3544 13736
spec 18120 1219 18121
refl 18114
law 18123
subst 18117 18113 18095 18122 18124
+ 18109 1
+ 1307 12700
= 18126 18127
spec 11507 360 11508
spec 18128 18107 18129
subst 18112 18114 18096 18125 18130
* 5 5850
* 266 5850
+ 18132 18133
* 17 18027
* 400 18027
+ 18135 18136
= 18137 1
+ 18106 18133
+ 18109 18136
= 18140 18126
= 18136 1
+ 5099 1555
+ 11209 5666
= 18144 1
+ 3544 1555
+ 693 5666
= 18147 3809
spec 11216 112 11217
refl 18146
law 18150
subst 18148 1555 1219 18149 18151
+ 1 5666
= 18144 18153
refl 18143
law 18155
subst 18154 5099 3544 11218 18156
subst 18145 18146 18107 18152 18157
* 400 8
+ 11209 11215
= 18159 18160
* 314 8
* 314 5
+ 18163 13879
= 18162 18164
all 18165
spec 74 266 2020
spec 18166 1 18167
spec 18161 112 18168
subst 18142 18143 18107 18158 18169
refl 18139
law 18171
subst 18141 18133 18107 18170 18172
+ 1 18136
= 18137 18174
= 18135 1
+ 59 360
+ 69 7851
= 18178 13572
refl 18177
law 18180
subst 18179 59 64 12760 18181
spec 10755 1 10756
spec 72 112 18183
subst 18176 18177 18106 18182 18184
refl 18134
law 18186
subst 18175 18132 18106 18185 18187
subst 18138 18139 18108 18173 18188
* 18103 1
+ 70 11215
= 18190 18191
* 135 1
+ 884 59
= 18193 18194
all 18195
spec 80 5 2020
spec 18196 266 18197
spec 18192 5850 18198
subst 18105 18134 18108 18189 18199
subst 18105 18108 18096 18131 18200
* 18101 113
* 18103 5903
= 18203 18190
refl 18202
law 18205
subst 18204 113 5850 17683 18206
* 1 5903
= 18098 18208
spec 10847 5 10848
refl 18097
law 18211
subst 18209 1037 18101 18210 18212
subst 18100 18202 18102 18207 18213
subst 18100 18102 18096 18201 18214
subst 18099 18097 18096 18215 18212
+ 3544 360
+ 64 18217
+ 1219 18218
+ 693 7851
+ 1307 18220
+ 7759 18221
= 18222 1
+ 1219 18217
+ 64 18224
+ 7759 18220
+ 1307 18226
= 18227 11397
= 18226 1
+ 1219 360
+ 3544 18230
+ 7759 7851
+ 693 18232
= 18233 3809
+ 7759 1
+ 1 7759
= 18235 18236
spec 15 1219 2020
spec 18237 360 18238
refl 18231
law 18240
subst 18234 18230 18094 18239 18241
+ 7759 3809
+ 693 18235
= 18243 18244
+ 7786 8
+ 7786 1
+ 5 18247
= 18246 18248
all 18249
spec 34 1219 2020
spec 18250 3544 18251
spec 18245 360 18252
subst 18229 18231 18095 18242 18253
refl 18225
law 18255
subst 18228 18224 18095 18254 18256
+ 7759 11397
+ 1307 18235
= 18258 18259
spec 18250 64 18251
spec 18260 18217 18261
subst 18223 18225 18096 18257 18262
* 1037 1
+ 360 18264
+ 1219 18265
+ 7759 18084
= 18267 18235
= 18084 1
+ 64 3544
+ 360 18270
+ 1307 693
+ 7851 18272
= 18273 1
+ 360 3544
+ 64 18275
+ 7851 693
+ 1307 18277
= 18278 11397
spec 13573 3544 13574
refl 18276
law 18281
subst 18279 18275 18217 18280 18282
+ 7851 11397
= 18284 18127
spec 13735 64 13736
spec 18285 3544 18286
subst 18274 18276 18218 18283 18287
= 18084 12700
= 18083 1
* 18101 1
* 18103 5
= 18292 1
+ 59 5099
+ 69 11209
= 18295 1
+ 64 5099
+ 1307 11209
= 18298 11397
refl 18297
law 18300
subst 18299 5099 3544 11218 18301
= 18295 11222
refl 18294
law 18304
subst 18303 59 64 12760 18305
subst 18296 18297 18270 18302 18306
spec 18192 1 18198
subst 18293 18294 18270 18307 18308
= 18083 64
refl 18264
law 18311
subst 18310 1037 18101 18210 18312
subst 18290 18291 18270 18309 18313
refl 18265
law 18315
subst 18289 18264 18270 18314 18316
subst 18269 18271 18218 18288 18317
refl 18266
law 18319
subst 18268 18265 18218 18318 18320
+ 1 18084
= 18085 18322
+ 1555 18265
refl 18324
law 18325
subst 18323 1555 1219 18149 18326
subst 18093 18266 18219 18321 18327
subst 18093 18219 18096 18263 18328
subst 18093 18096 18097 18216 18329
subst 18087 113 17 18092 18330
subst 18077 1037 127 18082 18331
mp 18073 18074 18332
intro 18333
mp 18070 2020 18334
intro 18335
gen 18336
mp 116 2020 18337
intro 18338
dne 18339
mp 18066 2020 18340
intro 18341
gen 18342
mp 131 2020 18343
intro 18344
dne 18345
intro 18346
intro 18347
gen 18348
gen 18349
gen 18350
gen 18351
mp 158 18062 18352
intro 18353
+ 5813 1
= 18355 133
imp 18356 89
all 18357
imp 18358 89
+ 1558 1
= 18360 5813
imp 18361 89
all 18362
imp 18363 89
+ 5813 8
= 18365 133
spec 18362 8 2020
+ 1558 18
= 18368 5850
+ 10532 1
= 18368 18370
= 18368 1
+ 5 5876
+ 1 18373
+ 1037 113
+ 10532 5903
= 1 18376
= 18376 1
+ 18101 5850
+ 18103 18027
= 18380 1
+ 1 5876
+ 5 18382
spec 32 5876 11002
+ 266 5850
+ 5 18385
+ 400 18027
+ 17 18387
= 18388 25
= 18387 1
+ 1 5813
+ 5 1558
= 18392 8
spec 10847 112 10848
refl 18391
law 18395
subst 18393 5813 5876 18394 18396
+ 314 8
+ 5 1920
= 18398 18399
all 18400
spec 34 266 2020
spec 18401 1 18402
spec 5841 112 18403
subst 18390 18391 18382 18397 18404
refl 18386
law 18406
subst 18389 18385 18382 18405 18407
+ 18103 1
+ 17 1704
= 18409 18410
spec 10644 266 10645
spec 18411 5850 18412
subst 18381 18386 18383 18408 18413
subst 18381 18383 18374 18384 18414
+ 18101 113
+ 18103 5903
= 18417 18409
refl 18416
law 18419
subst 18418 113 5850 17683 18420
+ 1 5903
= 18376 18422
refl 18375
law 18424
subst 18423 1037 18101 18210 18425
subst 18378 18416 18379 18421 18426
subst 18378 18379 18374 18415 18427
subst 18377 18375 18374 18428 18425
+ 5876 13
+ 127 400
+ 18431 10696
= 18432 1
+ 1 18101
+ 112 18434
+ 5 18103
+ 127 18436
= 18437 1
+ 112 18101
+ 1 18439
+ 127 18103
+ 5 18441
= 18442 8
+ 127 25
= 18444 18013
spec 11144 5 11145
spec 18445 266 18446
refl 18440
law 18448
subst 18443 18439 18373 18447 18449
spec 5886 18101 11152
subst 18438 18440 18374 18450 18451
+ 266 13
+ 112 18453
+ 400 10696
+ 127 18455
= 18456 128
= 18455 1
+ 1 1037
+ 5 10532
= 18460 8
refl 18459
law 18462
subst 18461 1037 18101 18210 18463
spec 5841 5 18403
subst 18458 18459 18434 18464 18465
refl 18454
law 18467
subst 18457 18453 18434 18466 18468
+ 18431 1
+ 127 1704
= 18470 18471
+ 1037 1
= 18473 11141
all 18474
spec 23 112 2020
spec 18475 266 18476
spec 18472 13 18477
subst 18433 18454 18435 18469 18478
subst 18433 18435 18374 18452 18479
+ 5876 8
+ 18431 18
= 18482 18470
refl 18481
law 18484
subst 18483 8 13 10944 18485
+ 1 18
= 18368 18487
refl 18365
law 18489
subst 18488 5813 5876 18394 18490
subst 18372 18481 18430 18486 18491
subst 18372 18430 18374 18480 18492
subst 18372 18374 18375 18429 18493
subst 18371 113 17 18092 18494
subst 18369 1037 127 18082 18495
mp 18366 18367 18496
intro 18497
mp 18364 2020 18498
intro 18499
gen 18500
mp 116 2020 18501
intro 18502
dne 18503
mp 18359 2020 18504
intro 18505
gen 18506
mp 131 2020 18507
intro 18508
dne 18509
intro 18510
intro 18511
gen 18512
gen 18513
gen 18514
gen 18515
mp 145 18354 18516
intro 18517
= 5884 17
spec 3851 8 2020
+ 266 18
= 18521 1
= 18521 13
= 1 8929
subst 18524 5903 112 2020 9043
subst 6767 112 5903 18525 6769
+ 1 18027
+ 8929 5
= 1 18528
= 18528 1
+ 9211 5
= 18531 1
+ 5 10690
spec 32 127 11002
+ 17 1037
= 18535 25
spec 5830 1 5831
refl 5885
law 18538
subst 18536 128 10690 18537 18539
+ 9211 1
+ 17 1380
= 18541 18542
spec 10644 127 10645
spec 18543 1 18544
subst 18532 5885 18533 18540 18545
subst 18532 18533 18527 18534 18546
= 18528 13
spec 5830 5 5831
refl 5904
law 18550
subst 18548 5903 18027 18549 18551
subst 18530 18036 18527 18547 18552
subst 18529 5904 18527 18553 18551
+ 127 13
+ 266 10696
= 18556 1
+ 5 8929
= 18558 8
refl 18422
law 18560
subst 18559 5903 18027 18549 18561
spec 5842 1 5843
spec 11143 5 18563
subst 18557 18422 18527 18562 18564
= 18521 1380
refl 5884
law 18567
subst 18566 8 13 10944 18568
subst 18522 18555 18527 18565 18569
subst 18522 18527 5904 18554 18570
subst 18523 5903 112 18526 18571
subst 18522 113 17 18092 18572
mp 18519 18520 18573
intro 18574
mp 3853 2020 18575
intro 18576
gen 18577
mp 116 2020 18578
intro 18579
dne 18580
mp 2026 2020 18581
intro 18582
gen 18583
mp 116 2020 18584
intro 18585
dne 18586
intro 18587
intro 18588
gen 18589
gen 18590
gen 18591
mp 126 18518 18592
intro 18593
= 13283 1
spec 106 0 2020
= 5616 1
subst 18597 5 1 2020 13287
mp 18595 18596 18598
intro 18599
intro 18600
gen 18601
gen 18602
mp 111 18594 18603
intro 18604
= 13308 193
spec 100 51 2020
= 1 6
subst 18608 193 223 13327 17825
subst 13312 223 193 18609 13310
mp 18606 18607 18610
intro 18611
gen 18612
mp 103 18605 18613
intro 18614
spec 95 1 2020
spec 3 1 2020
mp 3 18616 18617
intro 18618
gen 18619
mp 98 18615 18620
intro 18621
= 13313 1
spec 90 0 2020
mp 18623 18624 13317
intro 18625
gen 18626
mp 93 18622 18627
intro 18628
* 69 193
* 5 193
* 17 18631
= 18630 18632
imp 84 18633
all 18634
* 59 0
* 1 0
* 5 18637
= 18636 18638
ind 84
* 69 0
= 18641 1
* 5 0
= 6370 70
= 1 18643
mul0 1
law 18646
refl 18637
law 18648
subst 18645 18637 0 18647 18649
refl 18643
law 18651
subst 18644 0 18637 18650 18652
= 1 6370
mul0 5
law 18655
subst 18654 18643 0 18656 18652
subst 5063 18643 18638 18653 18657
mul0 59
law 18659
subst 18642 0 18638 18658 18660
mp 18639 18640 18661
* 934 6
= 18663 1
+ 82 69
* 934 5
+ 18666 934
= 18667 1
+ 83 69
+ 13987 934
= 18670 1
+ 59 5
* 17 18672
+ 69 17
* 112 18674
= 18675 884
* 17 6
= 1 18677
mulS 5 1
law 18679
refl 18631
law 18681
subst 18678 18631 18672 18680 18682
refl 18673
law 18684
subst 18676 18672 18631 18683 18685
= 1 18675
+ 69 1
* 112 18688
+ 13987 884
= 18689 18690
spec 11573 59 11574
spec 18691 5 18692
subst 18687 18673 18669 18693 18685
subst 18671 18673 18632 18686 18694
= 18667 13065
refl 18665
law 18697
subst 18696 82 83 2020 18698
subst 18668 18669 18632 18695 18699
mulS 69 1
law 18701
subst 18664 18665 18632 18700 18702
intro 18703
gen 18704
mp 18635 18662 18705
gen 18706
gen 18707
mp 87 18629 18708
intro 18709
+ 112 17
* 18711 5
= 18712 1
* 1 18
* 5 18711
= 18715 1
+ 6429 64
+ 360 1307
= 18718 1
+ 70 64
+ 148 1307
= 18721 6322
spec 66 1 2020
spec 65 5 18723
refl 18720
law 18725
subst 18722 64 59 18724 18726
+ 1 1307
= 18718 18728
spec 65 17 18723
refl 18717
law 18731
subst 18729 6429 70 18730 18732
subst 18719 18720 77 18727 18733
* 5 113
+ 360 59
= 18735 18736
spec 73 17 10791
spec 18737 5 18738
subst 18716 18717 77 18734 18739
* 18711 1
* 1 18711
= 18741 18742
spec 66 18 2020
spec 18743 1 18744
subst 18713 18714 77 18740 18745
gen 18746
gen 18747
gen 18748
mp 81 18710 18749
intro 18750
* 17 17849
* 17 193
+ 69 18753
= 18752 18754
imp 72 18755
all 18756
* 5 13313
+ 59 18643
= 18758 18759
ind 72
* 17 13283
= 18762 1
= 69 1
+ 59 0
+ 69 0
= 18766 18688
refl 18765
law 18768
subst 18767 0 18643 18657 18769
= 1 18766
add0 59
law 18772
subst 18771 18765 59 18773 18769
subst 18764 18765 18759 18770 18774
= 18762 70
refl 18758
law 18777
subst 18776 13313 1 13317 18778
subst 18763 59 18759 18775 18779
mp 18760 18761 18780
* 112 17862
= 18782 1
* 17 9
s 18
* 112 18785
= 18786 1
+ 68 17
* 112 18
+ 18789 112
= 18790 1
+ 71 17
+ 934 148
+ 18793 112
= 18794 1
+ 70 17
+ 69 18796
+ 148 112
+ 934 18798
+ 934 1
= 18799 18800
* 112 6
= 1 18802
mulS 17 1
law 18804
refl 18753
law 18806
subst 18803 18753 18796 18805 18807
refl 18797
law 18809
subst 18801 18796 18753 18808 18810
+ 18793 1
+ 934 6322
= 18812 18813
+ 5507 5
+ 18815 1
+ 5507 8
= 18816 18817
all 18818
spec 23 69 2020
spec 18819 70 18820
spec 18814 17 18821
subst 18795 18797 18754 18811 18822
= 18790 5850
refl 18788
law 18825
subst 18824 68 71 2020 18826
subst 18791 18792 18754 18823 18827
mulS 17 8
law 18829
subst 18787 18788 18754 18828 18830
= 18782 884
addS 5 1
law 18833
refl 18752
law 18835
subst 18832 17849 9 18834 18836
subst 18783 18784 18754 18831 18837
intro 18838
gen 18839
mp 18757 18781 18840
gen 18841
gen 18842
mp 75 18751 18843
intro 18844
= 18631 16210
imp 65 18846
all 18847
= 18637 48
ind 65
= 18643 1
* 0 5
= 1 18852
spec 49 1 2020
refl 48
law 18855
subst 18853 48 0 18854 18856
subst 18851 0 48 18857 18647
mp 18849 18850 18858
= 18677 1
= 18674 1
+ 64 5
* 6 17
= 1 18863
spec 62 1 2020
spec 61 5 18865
refl 16210
law 18867
subst 18864 16210 18862 18866 18868
= 18674 42
refl 18672
law 18871
subst 18870 59 64 2020 18872
subst 18861 18862 16210 18869 18873
subst 18860 18672 16210 18874 18680
intro 18875
gen 18876
mp 18848 18859 18877
gen 18878
mp 67 18845 18879
intro 18880
* 6 193
+ 18631 193
= 18882 18883
imp 61 18884
all 18885
+ 18637 0
= 16351 18887
ind 61
= 16355 1
+ 18643 0
= 1 18891
add0 18637
law 18893
refl 18887
law 18895
subst 18892 18887 18637 18894 18896
subst 5063 18637 18887 18897 18650
subst 18890 0 18887 18898 16359
mp 18888 18889 18899
* 168 6
= 18901 1
+ 13537 168
= 18903 1
+ 60 6
+ 69 5
+ 18906 168
= 18907 1
+ 60 5
s 18909
+ 18906 17
s 18911
= 18912 1
+ 18672 1
s 18914
+ 18674 5
s 18916
= 18917 1
+ 18672 193
+ 18674 6
= 18920 17851
refl 18919
law 18922
subst 18921 18672 18631 18683 18923
= 1 18920
addS 18672 1
law 18926
subst 18925 18919 18915 18927 18923
subst 18918 18919 18883 18924 18928
= 18912 193
+ 18906 1
+ 18688 5
= 18931 18932
+ 1020 1
+ 18800 5
= 18934 18935
all 18936
spec 29 59 2020
spec 18937 1 18938
spec 18933 5 18939
refl 18910
law 18941
subst 18930 18909 18914 18940 18942
subst 18913 18915 18883 18929 18943
addS 60 5
law 18945
subst 18908 18910 18883 18944 18946
= 18903 17854
subst 18948 58 60 2020 16478
subst 18904 18905 18883 18947 18949
mulS 6 1
law 18951
subst 18902 16476 18883 18950 18952
intro 18953
gen 18954
mp 18886 18900 18955
gen 18956
mp 63 18881 18957
intro 18958
* 51 193
= 18960 193
imp 56 18961
all 18962
* 51 0
= 18964 0
ind 56
mul0 51
law 18967
mp 18965 18966 18968
* 51 6
= 18970 1
+ 55 51
+ 232 51
= 18973 1
+ 55 0
s 18975
+ 232 0
s 18977
= 18978 1
subst 15314 55 1 2020 15316
= 18978 193
add0 55
law 18982
refl 18976
law 18984
subst 18981 18975 55 18983 18985
subst 18979 15307 193 18980 18986
addS 55 0
law 18988
subst 18974 18976 193 18987 18989
mulS 51 1
law 18991
subst 18971 18972 193 18990 18992
intro 18993
gen 18994
mp 18963 18969 18995
mp 57 18959 18996
intro 18997
= 10738 1
+ 18637 1
+ 18643 5
= 19001 1
= 19001 13
refl 19000
law 19004
subst 19003 18637 0 18647 19005
subst 19002 2 1 18617 19006
mulS 1 0
law 19008
subst 18999 19000 1 19007 19009
gen 19010
mp 54 18998 19011
intro 19012
* 0 193
= 19014 0
imp 49 19015
all 19016
* 0 0
= 19018 0
ind 49
mul0 0
law 19021
mp 19019 19020 19022
* 0 6
= 19024 1
+ 48 0
+ 18852 0
= 19027 1
add0 48
law 19029
subst 19028 48 0 2020 19030
mulS 0 1
law 19032
subst 19025 19026 0 19031 19033
intro 19034
gen 19035
mp 19017 19023 19036
mp 50 19013 19037
intro 19038
= 113 25
imp 19040 6244
= 128 8
= 127 5
imp 19042 19043
all 19044
spec 40 17 2020
spec 19045 5 19046
spec 19041 1 19047
= 135 1
= 17910 1
spec 14 5 13309
subst 19050 13 8 19051 2020
subst 19049 42 8 19052 17946
mp 36 19048 19053
intro 19054
gen 19055
gen 19056
gen 19057
mp 47 19039 19058
intro 19059
+ 17 193
= 19061 17849
imp 19062 37
imp 38 19063
all 19064
= 13283 13313
imp 19066 104
ind 38
subst 18597 13313 1 13317 2020
subst 3477 13283 1 19069 17867
intro 19070
mp 19067 19068 19071
= 17905 9
inj 25 8
law 19074
+ 112 6
= 19076 1
subst 19077 17849 9 18834 2020
= 1 19076
addS 17 1
law 19080
refl 19061
law 19082
subst 19079 19061 17905 19081 19083
subst 17908 19061 9 19078 19084
mp 19073 19075 19085
mp 36 2020 19086
intro 19087
intro 19088
gen 19089
mp 19065 19072 19090
gen 19091
gen 19092
mp 41 19060 19093
intro 19094
+ 112 18
= 19096 1
+ 18711 5
= 19098 1
+ 10696 1
+ 17 112
+ 19101 1
= 19102 11424
spec 10644 17 10645
spec 19103 1 19104
= 19098 13
spec 5851 5 5852
refl 19
law 19108
subst 19106 18 10696 19107 19109
subst 19099 19100 31 19105 19110
= 1 19098
+ 18711 1
= 19113 11423
spec 5906 5 5907
spec 19114 1 19115
subst 19112 19 20 19116 19109
subst 19097 19 31 19111 19117
gen 19118
gen 19119
gen 19120
mp 35 19095 19121
intro 19122
+ 17 13
+ 135 17
= 1 19125
spec 5906 1 5907
spec 10643 5 19127
refl 26
law 19129
subst 19126 26 19124 19128 19130
= 19096 113
refl 20
law 19133
subst 19132 8 13 10944 19134
subst 19097 19124 26 19131 19135
subst 19099 20 26 19136 19116
gen 19137
gen 19138
gen 19139
mp 30 19123 19140
intro 19141
+ 18 193
+ 17 17849
= 19143 19144
imp 21 19145
all 19146
+ 8 0
+ 5 13313
= 19148 19149
ind 21
+ 18 0
= 19152 1
= 18 25
= 1 13283
refl 13313
law 19156
subst 19155 13313 1 13317 19157
refl 8
law 19159
subst 19154 1 13313 19158 19160
add0 8
law 19162
subst 19153 8 19149 19161 19163
mp 19150 19151 19164
+ 18711 6
= 19166 1
s 19
s 19098
= 19169 1
s 20
s 19096
= 19172 1
+ 17 9
+ 112 18785
= 19175 113
= 1 17862
subst 19177 17849 9 18834 17878
refl 19174
law 19179
subst 19176 9 17849 19178 19180
= 1 19175
addS 17 8
law 19183
subst 19182 19174 19171 19184 19180
subst 19173 19174 19144 19181 19185
= 19169 193
refl 19168
law 19188
subst 19187 19 20 2020 19189
subst 19170 19171 19144 19186 19190
addS 18 1
law 19192
subst 19167 19168 19144 19191 19193
intro 19194
gen 19195
mp 19147 19165 19196
gen 19197
gen 19198
mp 24 19142 19199
intro 19200
= 17849 13255
imp 14 19202
all 19203
= 13313 2
ind 14
+ 0 5
= 1 19207
refl 2
law 19209
subst 19208 2 1 18617 19210
subst 18595 1 2 19211 13317
mp 19205 19206 19212
= 18785 1
s 13
= 1 13258
spec 11 1 2020
spec 10 5 19217
subst 19216 13255 19215 19218 13329
= 18785 193
refl 9
law 19221
subst 19220 8 13 2020 19222
subst 19214 19215 13255 19219 19223
subst 17863 9 13255 19224 18834
intro 19225
gen 19226
mp 19204 19213 19227
gen 19228
mp 16 19201 19229
intro 19230
+ 6 193
s 17849
= 19232 19233
imp 10 19234
all 19235
+ 193 0
= 19237 13314
ind 10
+ 6 0
= 19240 1
subst 17803 1 13313 19158 17825
add0 193
law 19243
subst 19241 193 13314 19242 19244
mp 19238 19239 19245
+ 168 6
= 19247 1
s 7
s 13261
= 19250 1
s 9
s 18785
= 19253 193
refl 19252
law 19255
subst 19254 9 17849 19178 19256
= 19250 193
refl 19249
law 19259
subst 19258 7 9 2020 19260
subst 19251 19252 19233 19257 19261
addS 6 1
law 19263
subst 19248 19249 19233 19262 19264
intro 19265
gen 19266
mp 19236 19246 19267
gen 19268
mp 12 19231 19269
intro 19270
+ 0 193
= 19272 193
imp 3 19273
all 19274
+ 0 0
= 19276 0
ind 3
add0 0
law 19279
mp 19277 19278 19280
+ 0 6
= 19282 1
s 2
s 19207
= 19285 193
refl 19284
law 19287
subst 19286 2 1 2020 19288
addS 0 1
law 19290
subst 19283 19284 193 19289 19291
intro 19292
gen 19293
mp 19275 19281 19294
mp 4 19271 19295"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n1) → False)) → False) → (((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n2 + n4) = n3) → False)) → False) → (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n6 : Nat, (((n2 + n6) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n2) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((Nat.succ n6) = n4) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → (((∀ n8 : Nat, (((n2 + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((∀ n6 : Nat, (((n3 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n3) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((Nat.succ n6) = n5) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((n3 + n8) = (n7 * n1)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((n4 + n6) = n5) → False)) → False)))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n1)) → ((∃ n4 : Nat, ((n1 + n4) = n0)) → ((∃ n4 : Nat, ((n2 + n4) = n3)) → (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n6 : Nat, ((n2 + n6) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n2)) → (∃ n6 : Nat, (∃ n7 : Nat, (((Nat.succ n6) = n4) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) ∧ (∃ n8 : Nat, ((n2 + n8) = (n7 * n0)))))))))))) → ((((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((∃ n6 : Nat, ((n3 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n3)) → (∃ n6 : Nat, (∃ n7 : Nat, (((Nat.succ n6) = n5) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n1)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n1))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) ∧ (∃ n8 : Nat, ((n3 + n8) = (n7 * n1)))))))))))) → (∃ n6 : Nat, ((n4 + n6) = n5))))))))))))) :=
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
