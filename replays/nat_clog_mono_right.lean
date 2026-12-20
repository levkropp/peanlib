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
v n0
+ 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n5
+ 9 1
z
s 11
= 10 12
imp 13 5
all 14
imp 15 5
= 3 11
imp 16 17
v n4
+ 19 1
= 20 12
imp 21 5
all 22
imp 23 5
imp 24 17
s 12
+ 26 1
= 27 9
imp 28 5
all 29
imp 30 5
= 27 19
imp 32 5
all 33
imp 34 5
s 3
v n3
= 36 37
* 12 3
s 39
= 27 40
imp 41 5
all 42
imp 43 5
* 1 40
+ 45 12
= 0 46
imp 47 5
all 48
imp 49 5
imp 50 5
imp 44 51
imp 52 5
s 0
+ 54 1
v n6
= 55 56
imp 57 5
all 58
imp 59 5
+ 36 1
* 54 37
s 62
= 61 63
imp 64 5
all 65
imp 66 5
* 1 63
+ 68 3
= 19 69
imp 70 5
all 71
imp 72 5
imp 73 5
imp 67 74
imp 75 5
v n11
* 3 77
s 78
+ 79 1
s 54
* 81 37
s 82
= 80 83
imp 84 5
all 85
imp 86 5
* 1 83
+ 88 78
= 19 89
imp 90 5
all 91
imp 92 5
imp 93 5
imp 87 94
imp 95 5
imp 76 96
imp 60 97
all 98
all 99
s 37
+ 101 1
s 19
* 103 3
s 104
= 102 105
imp 106 5
all 107
imp 108 5
* 1 105
+ 110 37
= 0 111
imp 112 5
all 113
imp 114 5
imp 115 5
imp 109 116
imp 117 5
imp 118 5
imp 100 119
imp 120 5
imp 121 5
imp 53 122
imp 123 5
imp 124 5
all 125
imp 126 5
imp 127 5
all 128
imp 129 5
= 61 56
imp 131 5
all 132
imp 133 5
+ 56 1
v n7
* 3 136
= 135 137
imp 138 5
all 139
imp 140 5
imp 141 5
imp 134 142
imp 143 5
imp 144 5
imp 130 145
imp 146 5
imp 147 5
imp 38 148
imp 149 5
imp 150 5
all 151
imp 152 5
imp 153 5
all 154
imp 155 5
imp 35 156
imp 31 157
imp 158 5
imp 25 159
imp 160 5
imp 161 5
imp 18 162
imp 163 5
= 1 11
imp 16 165
+ 37 1
= 167 12
imp 168 5
all 169
imp 170 5
imp 171 165
= 27 37
imp 173 5
all 174
imp 175 5
= 36 0
= 61 9
imp 178 5
all 179
imp 180 5
= 10 137
imp 182 5
all 183
imp 184 5
imp 185 5
imp 181 186
imp 187 5
imp 188 5
imp 130 189
imp 190 5
imp 191 5
imp 177 192
imp 193 5
imp 194 5
all 195
imp 196 5
imp 197 5
all 198
imp 199 5
imp 176 200
imp 31 201
imp 202 5
imp 172 203
imp 204 5
imp 205 5
imp 166 206
imp 207 5
imp 208 8
imp 164 209
all 210
all 211
imp 8 212
all 213
all 214
all 215"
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
= 5 0
imp 1289 1394
imp 1295 1394
= 6 112
imp 1397 1352
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1304 1405
imp 1300 1406
imp 1407 89
imp 1396 1408
imp 1409 89
imp 1410 89
imp 1395 1411
imp 1412 89
imp 1289 191
= 7 252
imp 1415 89
all 1416
imp 1417 89
= 1285 815
imp 1419 89
all 1420
imp 1421 89
imp 1422 89
imp 1418 1423
imp 1424 89
imp 1425 89
imp 1336 1426
imp 1427 89
imp 1428 89
imp 916 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 1434 89
all 1435
imp 1436 89
imp 901 1437
imp 1300 1438
imp 1439 89
imp 910 1440
imp 1441 89
imp 1442 89
imp 1414 1443
imp 1444 89
imp 1445 108
imp 1413 1446
imp 132 1447
all 1448
all 1449
all 1450
all 1451
all 1452
= 1285 127
imp 1454 89
all 1455
imp 1456 89
= 1341 51
imp 1458 89
all 1459
imp 1460 89
imp 1461 1290
= 217 569
imp 1463 89
all 1464
imp 1465 89
v n12
* 5 1467
s 1468
+ 1469 1
= 1470 258
imp 1471 89
all 1472
imp 1473 89
+ 263 1468
= 127 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1474 1480
imp 1481 89
imp 251 1482
imp 740 1483
all 1484
all 1485
imp 1486 834
imp 1487 89
imp 1488 89
imp 232 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
all 1495
imp 1496 89
= 7 576
imp 1498 89
all 1499
imp 1500 89
+ 576 1
= 1502 1067
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 1501 1507
imp 1508 89
imp 1509 89
imp 1497 1510
imp 1511 89
imp 1512 89
imp 1305 1513
imp 1514 89
imp 1515 89
all 1516
imp 1517 89
imp 1518 89
all 1519
imp 1520 89
imp 1300 1521
imp 1466 1522
imp 1523 89
imp 1291 1524
imp 1525 89
imp 1526 89
imp 1462 1527
imp 1528 89
imp 1461 191
imp 1295 191
= 1341 1067
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 1340 1536
imp 1537 89
imp 1538 89
imp 1497 1539
imp 1540 89
imp 1541 89
imp 916 1542
imp 1543 89
imp 1544 89
all 1545
imp 1546 89
imp 1547 89
all 1548
imp 1549 89
imp 1304 1550
imp 1466 1551
imp 1552 89
imp 1531 1553
imp 1554 89
imp 1555 89
imp 1530 1556
imp 1557 89
imp 1558 121
imp 1529 1559
imp 1457 1560
= 1341 252
imp 1562 89
all 1563
imp 1564 89
= 1502 51
imp 1566 89
all 1567
imp 1568 89
imp 1569 1394
imp 1461 1394
= 217 576
imp 1572 89
all 1573
imp 1574 89
v n13
* 5 1576
s 1577
+ 1578 1
= 1579 258
imp 1580 89
all 1581
imp 1582 89
+ 263 1577
= 127 1584
imp 1585 89
all 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 251 1591
imp 740 1592
all 1593
all 1594
imp 1595 834
imp 1596 89
imp 1597 89
imp 232 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
= 7 747
imp 1607 89
all 1608
imp 1609 89
+ 747 1
= 1611 917
imp 1612 89
all 1613
imp 1614 89
imp 1615 89
imp 1610 1616
imp 1617 89
imp 1618 89
imp 1606 1619
imp 1620 89
imp 1621 89
imp 1397 1622
imp 1623 89
imp 1624 89
all 1625
imp 1626 89
imp 1627 89
all 1628
imp 1629 89
imp 1466 1630
imp 1575 1631
imp 1632 89
imp 1571 1633
imp 1634 89
imp 1635 89
imp 1570 1636
imp 1637 89
imp 1569 191
= 1502 917
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1501 1644
imp 1645 89
imp 1646 89
imp 1606 1647
imp 1648 89
imp 1649 89
imp 916 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1300 1658
imp 1575 1659
imp 1660 89
imp 1414 1661
imp 1662 89
imp 1663 89
imp 1639 1664
imp 1665 89
imp 1666 108
imp 1638 1667
imp 1565 1668
all 1669
= 1502 112
imp 1671 89
all 1672
imp 1673 89
= 1611 51
imp 1675 89
all 1676
imp 1677 89
imp 1678 1394
= 217 747
imp 1680 89
all 1681
imp 1682 89
v n14
* 5 1684
s 1685
+ 1686 1
= 1687 258
imp 1688 89
all 1689
imp 1690 89
+ 263 1685
= 127 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 89
imp 1691 1697
imp 1698 89
imp 251 1699
imp 740 1700
all 1701
all 1702
imp 1703 834
imp 1704 89
imp 1705 89
imp 232 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
= 7 780
imp 1715 89
all 1716
imp 1717 89
+ 780 1
v n10
* 5 1720
= 1719 1721
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
imp 1718 1726
imp 1727 89
imp 1728 89
imp 1714 1729
imp 1730 89
imp 1731 89
imp 1397 1732
imp 1733 89
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1575 1740
imp 1683 1741
imp 1742 89
imp 1570 1743
imp 1744 89
imp 1745 89
imp 1679 1746
imp 1747 89
imp 1678 191
= 1285 1721
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
imp 1418 1754
imp 1755 89
imp 1756 89
imp 1714 1757
imp 1758 89
imp 1759 89
imp 916 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 901 1768
imp 1683 1769
imp 1770 89
imp 910 1771
imp 1772 89
imp 1773 89
imp 1749 1774
imp 1775 89
imp 1776 108
imp 1748 1777
imp 1674 1778
all 1779
all 1780
= 1719 51
imp 1782 89
all 1783
imp 1784 89
imp 1785 1394
= 217 780
imp 1787 89
all 1788
imp 1789 89
v n15
* 5 1791
s 1792
+ 1793 1
= 1794 258
imp 1795 89
all 1796
imp 1797 89
+ 263 1792
= 127 1799
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1798 1804
imp 1805 89
imp 251 1806
imp 740 1807
all 1808
all 1809
imp 1810 834
imp 1811 89
imp 1812 89
imp 232 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
= 1341 1307
imp 1822 89
all 1823
imp 1824 89
imp 1825 89
imp 1340 1826
imp 1827 89
imp 1828 89
imp 1821 1829
imp 1830 89
imp 1831 89
imp 1397 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
imp 1837 89
all 1838
imp 1839 89
imp 1304 1840
imp 1790 1841
imp 1842 89
imp 1396 1843
imp 1844 89
imp 1845 89
imp 1786 1846
imp 1847 89
imp 1785 191
= 1285 1307
imp 1850 89
all 1851
imp 1852 89
imp 1853 89
imp 1418 1854
imp 1855 89
imp 1856 89
imp 1821 1857
imp 1858 89
imp 1859 89
imp 916 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 901 1868
imp 1790 1869
imp 1870 89
imp 910 1871
imp 1872 89
imp 1873 89
imp 1849 1874
imp 1875 89
imp 1876 108
imp 1848 1877
imp 132 1878
all 1879
all 1880
all 1881
hyp
spec 1452 127 1883
spec 1882 112 1884
spec 1781 17 1885
spec 1670 5 1886
spec 1561 1 1887
mp 132 1888 1883
mp 1413 1889 1883
mp 1445 1890 1883
intro 1891
intro 1892
gen 1893
gen 1894
intro 1895
gen 1896
gen 1897
gen 1898
intro 1899
imp 1289 89
s 1721
+ 1902 1
= 1903 258
imp 1904 89
all 1905
imp 1906 89
+ 263 1721
= 127 1908
imp 1909 89
all 1910
imp 1911 89
imp 1912 89
imp 1907 1913
imp 1914 89
imp 251 1915
imp 740 1916
all 1917
all 1918
imp 1919 834
imp 1920 89
imp 1921 89
imp 232 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
all 1931
imp 1336 89
all 1933
imp 1934 89
spec 892 127 1883
spec 1935 1 1936
= 1285 5
imp 1938 89
all 1939
imp 1940 89
= 112 0
imp 1569 1942
imp 1461 1942
= 6 252
imp 1945 1622
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1466 1953
imp 1575 1954
imp 1955 89
imp 1944 1956
imp 1957 89
imp 1958 89
imp 1943 1959
imp 1960 89
imp 1066 1322
all 1962
all 1963
imp 1964 1101
imp 1965 89
imp 1966 89
imp 232 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
= 1341 5
imp 1976 89
all 1977
imp 1978 89
imp 1979 132
imp 1975 1980
imp 1961 1981
= 127 0
imp 1678 1983
imp 1569 1983
= 6 569
imp 1986 1732
imp 1987 89
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
all 1992
imp 1993 89
imp 1575 1994
imp 1683 1995
imp 1996 89
imp 1985 1997
imp 1998 89
imp 1999 89
imp 1984 2000
imp 2001 89
= 1502 5
imp 2003 89
all 2004
imp 2005 89
= 1285 17
imp 2007 89
all 2008
imp 2009 89
imp 2006 2010
imp 1497 2011
imp 2002 2012
all 2013
imp 1785 1290
imp 1678 1290
= 7 1720
imp 2017 89
all 2018
imp 2019 89
+ 1720 1
= 2021 1307
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
imp 1821 2029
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
imp 1683 2040
imp 1790 2041
imp 2042 89
imp 2016 2043
imp 2044 89
imp 2045 89
imp 2015 2046
imp 2047 89
= 1611 5
imp 2049 89
all 2050
imp 2051 89
imp 2052 117
imp 1606 2053
imp 2048 2054
all 2055
all 2056
= 2021 51
imp 2058 89
all 2059
imp 2060 89
imp 2061 1290
= 217 1720
imp 2063 89
all 2064
imp 2065 89
v n16
* 5 2067
s 2068
+ 2069 1
= 2070 258
imp 2071 89
all 2072
imp 2073 89
+ 263 2068
= 127 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
imp 2074 2080
imp 2081 89
imp 251 2082
imp 740 2083
all 2084
all 2085
imp 2086 834
imp 2087 89
imp 2088 89
imp 232 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 2094 89
all 2095
imp 2096 89
= 1341 1468
imp 2098 89
all 2099
imp 2100 89
imp 2101 89
imp 1340 2102
imp 2103 89
imp 2104 89
imp 2097 2105
imp 2106 89
imp 2107 89
imp 1305 2108
imp 2109 89
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 1304 2116
imp 2066 2117
imp 2118 89
imp 1296 2119
imp 2120 89
imp 2121 89
imp 2062 2122
imp 2123 89
imp 1714 1377
imp 2124 2125
all 2126
all 2127
all 2128
spec 1383 252 1883
spec 2129 127 2130
spec 2057 17 2131
spec 2014 5 2132
spec 1982 1 2133
mp 1529 2134 1883
mp 1930 2135 1883
imp 1941 1979
imp 1565 2137
= 1502 17
imp 2139 89
all 2140
imp 2141 89
imp 108 2006
imp 2142 2143
all 2144
spec 125 127 1883
spec 2145 112 2146
spec 2138 1 2147
mp 1457 2148 1883
= 25 17
imp 2150 89
all 2151
imp 2152 89
imp 1397 1542
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 1304 2161
imp 1466 2162
imp 2163 89
imp 1396 2164
imp 2165 89
imp 2166 89
imp 1571 2167
imp 2168 89
imp 1569 1290
imp 1305 1650
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 1300 2178
imp 1575 2179
imp 2180 89
imp 1291 2181
imp 2182 89
imp 2183 89
imp 2170 2184
imp 2185 89
= 113 112
imp 2187 89
all 2188
imp 2189 89
imp 1975 1941
imp 2190 2191
imp 2186 2192
imp 1575 2193
imp 1678 1942
= 1611 1721
imp 2196 89
all 2197
imp 2198 89
imp 2199 89
imp 1610 2200
imp 2201 89
imp 2202 89
imp 1714 2203
imp 2204 89
imp 2205 89
imp 1945 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 1466 2214
imp 1683 2215
imp 2216 89
imp 1944 2217
imp 2218 89
imp 2219 89
imp 2195 2220
imp 2221 89
= 128 17
imp 2223 89
all 2224
imp 2225 89
imp 1497 1979
imp 2226 2227
imp 2222 2228
imp 1683 2229
all 2230
= 1719 1307
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
imp 1718 2236
imp 2237 89
imp 2238 89
imp 1821 2239
imp 2240 89
imp 2241 89
imp 1305 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
all 2248
imp 2249 89
imp 1575 2250
imp 1790 2251
imp 2252 89
imp 2170 2253
imp 2254 89
imp 2255 89
imp 2015 2256
imp 2257 89
imp 1606 2006
imp 117 2259
imp 2258 2260
imp 1790 2261
all 2262
all 2263
imp 1714 692
imp 117 2265
imp 2124 2266
imp 2066 2267
all 2268
all 2269
all 2270
spec 1392 252 1883
spec 2271 112 2272
spec 2264 5 2273
spec 2231 5 2274
spec 2194 1 2275
imp 1461 89
imp 2006 89
imp 2278 1501
spec 616 252 1883
spec 2279 51 2280
mp 2277 2281 1883
mp 1466 2276 2282
mp 2169 2283 1883
spec 92 5 1883
mp 2153 2284 2285
mp 1930 2286 1883
mp 692 2149 2287
mp 1941 2136 2288
mp 117 1883 2289
intro 2290
gen 2291
mp 1932 1937 2292
intro 2293
dne 2294
mp 108 1883 2295
intro 2296
= 1 17
imp 916 1513
imp 2299 89
imp 2300 89
all 2301
imp 2302 89
imp 2303 89
all 2304
imp 2305 89
imp 1300 2306
imp 1466 2307
imp 2308 89
imp 1414 2309
imp 2310 89
imp 2311 89
imp 1530 2312
imp 2313 89
imp 2314 191
imp 1461 2315
= 128 917
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
imp 950 2321
imp 2322 89
imp 2323 89
imp 1606 2324
imp 2325 89
imp 2326 89
imp 916 2327
imp 2328 89
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
all 2333
imp 2334 89
imp 905 2335
imp 1575 2336
imp 2337 89
imp 915 2338
imp 2339 89
imp 2340 89
imp 1639 2341
imp 2342 89
imp 2343 191
imp 1569 2344
all 2345
spec 1283 127 1883
spec 2346 112 2347
spec 2316 5 2348
mp 1289 2349 1883
mp 1413 2350 1883
refl 5
law 2352
subst 2298 5 0 2351 2353
spec 97 1 1883
subst 204 0 5 2354 2355
mp 108 1883 2356
intro 2357
mp 1901 2297 2358
intro 2359
dne 2360
intro 2361
intro 2362
intro 2363
gen 2364
gen 2365
gen 2366
gen 2367
gen 2368
mp 1453 1900 2369
intro 2370
imp 1295 89
imp 2314 2306
imp 1300 2373
imp 1466 2374
imp 2343 2335
imp 905 2376
imp 1575 2377
all 2378
spec 982 127 1883
spec 2379 112 2380
spec 2375 17 2381
mp 1300 2382 1883
imp 1941 89
imp 2384 1418
spec 616 112 1883
spec 2385 51 2386
mp 2372 2387 1883
mp 1304 2383 2388
mp 1368 2389 1883
= 1341 112
imp 2391 89
all 2392
imp 2393 89
+ 815 1
= 2395 112
imp 2396 89
all 2397
imp 2398 89
* 17 747
= 1502 2400
imp 2401 89
all 2402
imp 2403 89
+ 2400 1
= 2405 5
imp 2406 89
all 2407
imp 2408 89
imp 2409 2006
imp 2404 2410
= 1611 17
imp 2412 89
all 2413
imp 2414 89
imp 108 2052
imp 2415 2416
all 2417
* 1 569
spec 125 252 1883
spec 2418 2419 2420
spec 2411 17 2421
mp 1345 2422 1883
imp 1205 1322
all 2424
all 2425
+ 620 1
= 2427 1210
imp 2428 89
all 2429
imp 2430 89
+ 1215 252
= 17 2432
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
imp 2431 2437
imp 2438 89
imp 2439 89
imp 2426 2440
imp 2441 89
imp 2442 89
imp 232 2443
imp 2444 89
imp 2445 89
all 2446
imp 2447 89
imp 2448 89
all 2449
imp 2450 89
imp 850 1322
all 2452
all 2453
* 112 780
s 2455
+ 2456 1
= 2457 859
imp 2458 89
all 2459
imp 2460 89
+ 864 2455
= 17 2462
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
imp 2461 2467
imp 2468 89
imp 2469 89
imp 2454 2470
imp 2471 89
imp 2472 89
imp 232 2473
imp 2474 89
imp 2475 89
all 2476
imp 2477 89
imp 2478 89
all 2479
imp 2480 89
= 169 127
imp 2482 89
all 2483
imp 2484 89
= 289 576
imp 2486 89
all 2487
imp 2488 89
= 289 747
imp 2490 89
all 2491
imp 2492 89
= 722 252
imp 2494 89
all 2495
imp 2496 89
s 576
= 169 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 1483
all 2503
all 2504
* 127 1720
s 2506
+ 2507 1
s 620
* 2509 5
s 2510
= 2508 2511
imp 2512 89
all 2513
imp 2514 89
* 1 2511
+ 2516 2506
= 17 2517
imp 2518 89
all 2519
imp 2520 89
imp 2521 89
imp 2515 2522
imp 2523 89
imp 2524 89
imp 2505 2525
imp 2526 89
imp 2527 89
imp 232 2528
imp 2529 89
imp 2530 89
all 2531
imp 2532 89
imp 2533 89
all 2534
imp 2535 89
= 169 780
imp 2537 89
all 2538
imp 2539 89
imp 2540 1483
all 2541
all 2542
* 2498 5
s 2544
= 722 2545
imp 2546 89
all 2547
imp 2548 89
* 1 2545
+ 2550 112
= 17 2551
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
imp 2549 2556
imp 2557 89
imp 2558 89
imp 2543 2559
imp 2560 89
imp 2561 89
imp 232 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 2409
imp 2536 2571
imp 2497 2572
imp 2493 2573
= 289 780
imp 2575 89
all 2576
imp 2577 89
= 619 569
imp 2579 89
all 2580
imp 2581 89
s 747
= 169 2583
imp 2584 89
all 2585
imp 2586 89
imp 2587 1592
all 2588
all 2589
s 846
* 2591 5
s 2592
= 619 2593
imp 2594 89
all 2595
imp 2596 89
* 1 2593
+ 2598 127
= 17 2599
imp 2600 89
all 2601
imp 2602 89
imp 2603 89
imp 2597 2604
imp 2605 89
imp 2606 89
imp 2590 2607
imp 2608 89
imp 2609 89
imp 232 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2615 89
all 2616
imp 2617 89
= 169 1720
imp 2619 89
all 2620
imp 2621 89
imp 2622 1592
all 2623
all 2624
* 2583 5
s 2626
= 722 2627
imp 2628 89
all 2629
imp 2630 89
* 1 2627
+ 2632 112
= 17 2633
imp 2634 89
all 2635
imp 2636 89
imp 2637 89
imp 2631 2638
imp 2639 89
imp 2640 89
imp 2625 2641
imp 2642 89
imp 2643 89
imp 232 2644
imp 2645 89
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
all 2650
imp 2651 89
imp 2652 108
imp 2618 2653
imp 2582 2654
imp 2578 2655
all 2656
= 289 1720
imp 2658 89
all 2659
imp 2660 89
= 2427 112
imp 2662 89
all 2663
imp 2664 89
s 780
= 169 2666
imp 2667 89
all 2668
imp 2669 89
imp 2670 1700
all 2671
all 2672
s 2498
* 2674 5
s 2675
= 619 2676
imp 2677 89
all 2678
imp 2679 89
* 1 2676
+ 2681 127
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2680 2687
imp 2688 89
imp 2689 89
imp 2673 2690
imp 2691 89
imp 2692 89
imp 232 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 1066 1700
all 2702
all 2703
imp 2704 1101
imp 2705 89
imp 2706 89
imp 232 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 108
imp 2701 2716
imp 2665 2717
imp 2661 2718
all 2719
all 2720
= 289 1306
imp 2722 89
all 2723
imp 2724 89
imp 1205 1807
all 2726
all 2727
imp 2728 1224
imp 2729 89
imp 2730 89
imp 232 2731
imp 2732 89
imp 2733 89
all 2734
imp 2735 89
imp 2736 89
all 2737
imp 2738 89
imp 1066 1807
all 2740
all 2741
imp 2742 1101
imp 2743 89
imp 2744 89
imp 232 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
imp 2753 108
imp 2739 2754
imp 132 2755
imp 2725 2756
all 2757
all 2758
all 2759
spec 1274 569 1883
spec 2760 6 2761
spec 2721 112 2762
spec 2657 2419 2763
spec 2574 17 2764
= 289 216
imp 2766 89
all 2767
imp 2768 89
= 217 5
imp 2770 89
all 2771
imp 2772 89
imp 2773 302
imp 2769 2774
imp 108 302
imp 298 2776
all 2777
spec 125 51 1883
spec 2778 216 2779
spec 2775 569 2780
spec 102 51 1883
mp 2769 2781 2782
mp 1575 2783 1883
mp 2489 2765 2784
= 8 252
imp 2786 89
all 2787
imp 2788 89
= 1 168
refl 6
law 2791
subst 2790 6 127 1883 2792
subst 2789 127 6 2793 1883
mp 2485 2785 2794
imp 1066 1483
all 2796
all 2797
imp 2798 1101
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
* 112 1720
s 2810
+ 2811 1
= 2812 2511
imp 2813 89
all 2814
imp 2815 89
+ 2516 2810
= 17 2817
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
imp 2816 2822
imp 2823 89
imp 2824 89
imp 2505 2825
imp 2826 89
imp 2827 89
imp 232 2828
imp 2829 89
imp 2830 89
all 2831
imp 2832 89
imp 2833 89
all 2834
imp 2835 89
imp 2809 2836
imp 850 1592
all 2838
all 2839
* 112 1306
s 2841
+ 2842 1
= 2843 859
imp 2844 89
all 2845
imp 2846 89
+ 864 2841
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2847 2853
imp 2854 89
imp 2855 89
imp 2840 2856
imp 2857 89
imp 2858 89
imp 232 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 1606 2867
all 2868
spec 887 569 1883
spec 2869 5 2870
spec 2837 1 2871
mp 1336 2872 1883
mp 2481 2795 2873
mp 2451 2874 1883
mp 2399 2423 2875
intro 2876
mp 1345 1883 1883
intro 2878
intro 2879
mp 1347 1883 2880
intro 2881
dne 2882
mp 1345 2877 2883
intro 2884
mp 1340 1883 1883
intro 2886
intro 2887
mp 1347 1883 2888
intro 2889
dne 2890
mp 1340 2885 2891
intro 2892
mp 1348 1883 1883
intro 2894
intro 2895
mp 1350 1883 2896
intro 2897
dne 2898
mp 1348 2893 2899
intro 2900
mp 1336 1883 1883
intro 2902
intro 2903
mp 1350 1883 2904
intro 2905
dne 2906
mp 1336 2901 2907
intro 2908
mp 1351 1883 1883
intro 2910
intro 2911
mp 1353 1883 2912
intro 2913
dne 2914
mp 1351 2909 2915
intro 2916
mp 1305 1883 1883
intro 2918
intro 2919
mp 1353 1883 2920
intro 2921
dne 2922
mp 1305 2917 2923
intro 2924
mp 1354 2925 1883
mp 2394 1883 2926
intro 2927
gen 2928
mp 1356 1883 2929
intro 2930
dne 2931
mp 2010 1883 2932
intro 2933
gen 2934
mp 1359 2390 2935
intro 2936
dne 2937
mp 692 1883 2938
intro 2939
imp 302 1941
imp 1289 2941
= 1341 17
imp 2943 89
all 2944
imp 2945 89
imp 108 1979
imp 2946 2947
all 2948
spec 125 112 1883
spec 2949 51 2950
spec 2942 1 2951
mp 1295 2952 1883
imp 1066 1916
all 2954
all 2955
imp 2956 1101
imp 2957 89
imp 2958 89
imp 232 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 302
imp 1336 302
all 2969
spec 1261 127 1883
spec 2775 127 2780
mp 2769 2972 2782
mp 1300 2973 1883
mp 1266 2971 2974
spec 2970 5 2975
spec 2968 1 2976
mp 946 2977 1883
mp 302 2953 2978
mp 692 1883 2979
intro 2980
mp 2372 2940 2981
intro 2982
dne 2983
intro 2984
intro 2985
intro 2986
intro 2987
gen 2988
gen 2989
gen 2990
gen 2991
gen 2992
mp 1393 2371 2993
intro 2994
imp 797 89
= 722 5
imp 2997 89
all 2998
imp 2999 89
imp 3000 89
imp 3001 337
spec 896 5 1883
spec 3002 17 3003
spec 181 1 1883
imp 1941 186
imp 568 3006
= 722 17
imp 3008 89
all 3009
imp 3010 89
imp 108 3000
imp 3011 3012
all 3013
spec 125 193 1883
spec 3014 112 3015
spec 3007 1 3016
imp 1289 1942
imp 1945 1513
imp 3019 89
imp 3020 89
all 3021
imp 3022 89
imp 3023 89
all 3024
imp 3025 89
imp 1300 3026
imp 1466 3027
imp 3028 89
imp 3018 3029
imp 3030 89
imp 3031 89
imp 1944 3032
imp 3033 89
= 722 127
imp 3035 89
all 3036
imp 3037 89
imp 2967 1418
imp 3038 3039
imp 3034 3040
imp 1461 1983
imp 1986 1622
imp 3043 89
imp 3044 89
all 3045
imp 3046 89
imp 3047 89
all 3048
imp 3049 89
imp 1466 3050
imp 1575 3051
imp 3052 89
imp 3042 3053
imp 3054 89
imp 3055 89
imp 1985 3056
imp 3057 89
imp 1336 1340
imp 568 3059
imp 3058 3060
all 3061
imp 1305 1732
imp 3063 89
imp 3064 89
all 3065
imp 3066 89
imp 3067 89
all 3068
imp 3069 89
imp 1575 3070
imp 1683 3071
imp 3072 89
imp 2170 3073
imp 3074 89
imp 3075 89
imp 2016 3076
imp 3077 89
imp 1497 1501
imp 797 3079
imp 3078 3080
all 3081
all 3082
imp 1305 1832
imp 3084 89
imp 3085 89
all 3086
imp 3087 89
imp 3088 89
all 3089
imp 3090 89
imp 1304 3091
imp 1790 3092
imp 3093 89
imp 1296 3094
imp 3095 89
imp 3096 89
imp 2015 3097
imp 3098 89
imp 1606 950
imp 797 3100
imp 3099 3101
all 3102
all 3103
all 3104
spec 1375 127 1883
spec 3105 112 3106
spec 3083 17 3107
spec 3062 5 3108
spec 3041 1 3109
mp 1368 3110 1883
mp 797 3111 1883
mp 946 3112 1883
mp 950 3017 3113
mp 692 3114 1883
mp 180 3005 3115
intro 3116
mp 2996 3004 3117
intro 3118
intro 3119
intro 3120
gen 3121
gen 3122
gen 3123
gen 3124
gen 3125
mp 1384 2995 3126
intro 3127
= 722 569
imp 3129 89
all 3130
imp 3131 89
= 722 6
imp 3133 89
all 3134
imp 3135 89
= 619 168
imp 3137 89
all 3138
imp 3139 89
= 619 5
imp 3141 89
all 3142
imp 3143 89
imp 186 3144
imp 3140 3145
= 2427 17
imp 3147 89
all 3148
imp 3149 89
= 2427 5
imp 3151 89
all 3152
imp 3153 89
imp 108 3154
imp 3150 3155
all 3156
spec 125 168 1883
spec 3157 193 3158
spec 3146 252 3159
= 619 6
imp 3161 89
all 3162
imp 3163 89
imp 692 3164
spec 175 17 1883
spec 3165 1 3166
= 1285 112
imp 3168 89
all 3169
imp 3170 89
+ 846 1
= 3172 2545
imp 3173 89
all 3174
imp 3175 89
+ 2550 569
= 17 3177
imp 3178 89
all 3179
imp 3180 89
imp 3181 89
imp 3176 3182
imp 3183 89
imp 3184 89
imp 2543 3185
imp 3186 89
imp 3187 89
imp 232 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
imp 2809 692
imp 3196 3197
imp 3171 3198
imp 2493 3199
= 1341 127
imp 3201 89
all 3202
imp 3203 89
= 619 2627
imp 3205 89
all 3206
imp 3207 89
+ 2632 127
= 17 3209
imp 3210 89
all 3211
imp 3212 89
imp 3213 89
imp 3208 3214
imp 3215 89
imp 3216 89
imp 2625 3217
imp 3218 89
imp 3219 89
imp 232 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 1205 1592
all 3229
all 3230
= 722 1210
imp 3232 89
all 3233
imp 3234 89
+ 1215 112
= 17 3236
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
imp 3235 3241
imp 3242 89
imp 3243 89
imp 3231 3244
imp 3245 89
imp 3246 89
imp 232 3247
imp 3248 89
imp 3249 89
all 3250
imp 3251 89
imp 3252 89
all 3253
imp 3254 89
imp 3255 108
imp 3228 3256
imp 3204 3257
imp 2578 3258
all 3259
= 169 1306
imp 3261 89
all 3262
imp 3263 89
imp 3264 1700
all 3265
all 3266
* 2666 5
s 3268
= 619 3269
imp 3270 89
all 3271
imp 3272 89
* 1 3269
+ 3274 127
= 17 3275
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
imp 3273 3280
imp 3281 89
imp 3282 89
imp 3267 3283
imp 3284 89
imp 3285 89
imp 232 3286
imp 3287 89
imp 3288 89
all 3289
imp 3290 89
imp 3291 89
all 3292
imp 3293 89
imp 3294 2716
imp 1674 3295
imp 2661 3296
all 3297
all 3298
spec 2760 112 2761
spec 3299 5 3300
spec 3260 17 3301
spec 3200 1 3302
mp 2489 3303 2784
= 2427 6
imp 3305 89
all 3306
imp 3307 89
imp 3308 1941
spec 325 112 1883
spec 3309 5 3310
subst 3154 127 6 2793 1883
mp 3140 3311 3312
mp 2226 3304 3313
mp 2451 3314 1883
mp 1336 3315 1883
mp 121 3167 3316
mp 3136 3160 3317
mp 1340 3318 1883
intro 3319
mp 1345 3320 2883
intro 3321
mp 1340 3322 2891
intro 3323
mp 1348 3324 2899
intro 3325
mp 1336 3326 2907
intro 3327
mp 1351 3328 2915
intro 3329
mp 1305 3330 2923
intro 3331
mp 1354 3332 1883
mp 3132 1883 3333
intro 3334
gen 3335
mp 1356 1883 3336
intro 3337
dne 3338
mp 568 1883 3339
intro 3340
gen 3341
mp 1359 2390 3342
intro 3343
dne 3344
intro 3345
imp 1979 89
imp 3347 1340
spec 616 127 1883
spec 3348 51 3349
mp 1901 3350 1883
mp 1300 3346 3351
mp 950 1883 3352
intro 3353
= 169 17
imp 3355 89
all 3356
imp 3357 89
spec 181 5 1883
imp 692 3000
imp 3038 3360
= 619 17
imp 3362 89
all 3363
imp 3364 89
imp 108 3144
imp 3365 3366
all 3367
spec 125 6 1883
spec 3368 17 3369
spec 3361 5 3370
mp 797 3371 1883
= 1 112
imp 1289 2315
imp 914 2344
all 3375
spec 1279 127 1883
spec 3376 112 3377
spec 3374 17 3378
mp 1295 3379 1883
mp 1368 3380 1883
refl 17
law 3382
subst 3373 17 0 3381 3383
spec 97 5 1883
subst 337 0 17 3384 3385
mp 117 3372 3386
mp 3358 3359 3387
intro 3388
dne 3389
mp 950 1883 3390
intro 3391
mp 2372 3354 3392
intro 3393
dne 3394
mp 950 1883 3395
intro 3396
spec 2316 17 2348
mp 1289 3398 1883
mp 1368 3399 1883
subst 3373 17 0 3400 3383
subst 337 0 17 3401 3385
mp 117 3372 3402
mp 3358 3359 3403
intro 3404
dne 3405
mp 950 1883 3406
intro 3407
mp 1901 3397 3408
intro 3409
dne 3410
intro 3411
intro 3412
intro 3413
gen 3414
gen 3415
gen 3416
gen 3417
gen 3418
mp 1376 3128 3419
intro 3420
mp 910 1883 1883
intro 3422
intro 3423
mp 976 1883 3424
intro 3425
dne 3426
mp 909 3427 1883
intro 3428
intro 3429
gen 3430
gen 3431
gen 3432
mp 1284 3421 3433
intro 3434
mp 974 1883 1883
intro 3436
intro 3437
mp 976 1883 3438
intro 3439
dne 3440
mp 915 1883 1883
intro 3442
intro 3443
mp 973 3441 3444
intro 3445
dne 3446
mp 914 3447 1883
intro 3448
intro 3449
gen 3450
gen 3451
gen 3452
mp 1280 3435 3453
intro 3454
= 311 5
imp 3456 89
all 3457
imp 3458 89
imp 192 121
imp 3459 3460
spec 990 5 1883
spec 3461 1 3462
imp 2540 1916
all 3464
all 3465
= 2427 2545
imp 3467 89
all 3468
imp 3469 89
+ 2550 252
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
imp 232 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 3487 89
all 3488
imp 3489 89
imp 1205 1916
all 3491
all 3492
imp 3493 3244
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
imp 3504 3459
imp 3490 3505
imp 1457 3506
imp 2622 1322
all 3508
all 3509
imp 3510 3217
imp 3511 89
imp 3512 89
imp 232 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3518 89
all 3519
imp 3520 89
imp 2540 1322
all 3522
all 3523
imp 3524 2559
imp 3525 89
imp 3526 89
imp 232 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 3535 987
imp 3521 3536
imp 1565 3537
all 3538
imp 3264 1483
all 3540
all 3541
imp 3542 3283
imp 3543 89
imp 3544 89
imp 232 3545
imp 3546 89
imp 3547 89
all 3548
imp 3549 89
imp 3550 89
all 3551
imp 3552 89
imp 2809 987
imp 3553 3554
imp 1674 3555
all 3556
all 3557
imp 3231 1224
imp 3559 89
imp 3560 89
imp 232 3561
imp 3562 89
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
imp 1066 1592
all 3570
all 3571
imp 3572 1101
imp 3573 89
imp 3574 89
imp 232 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 3580 89
all 3581
imp 3582 89
imp 3583 987
imp 3569 3584
imp 132 3585
all 3586
all 3587
all 3588
spec 1256 127 1883
spec 3589 112 3590
spec 3558 17 3591
spec 3539 5 3592
spec 3507 1 3593
mp 132 3594 1883
mp 1235 3595 1883
mp 1249 3596 1883
mp 987 3463 3597
= 0 1
imp 3599 89
imp 302 3600
spec 189 0 1883
spec 3601 1 3602
imp 3504 302
mp 1266 2971 1883
spec 2970 17 3605
spec 3604 1 3606
mp 1249 3607 1883
mp 302 3603 3608
= 1 5
refl 1
law 3611
subst 3610 1 0 1883 3612
mp 3599 3609 3613
intro 3614
mp 192 3598 3615
intro 3616
intro 3617
intro 3618
intro 3619
gen 3620
gen 3621
gen 3622
gen 3623
gen 3624
mp 1275 3455 3625
intro 3626
imp 1062 302
all 3628
imp 1259 3629
all 3630
imp 1034 302
all 3632
ind 1259
imp 236 830
all 3635
all 3636
imp 3637 1023
imp 3638 89
imp 3639 89
imp 232 3640
imp 3641 89
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 1035
spec 1037 5 1883
spec 3649 1 3650
mp 1034 3651 1883
subst 3610 1 51 3652 3612
spec 92 51 1883
subst 302 51 1 3653 3654
intro 3655
gen 3656
mp 3633 3634 3657
imp 2502 1082
all 3659
all 3660
= 722 2511
imp 3662 89
all 3663
imp 3664 89
+ 2516 112
= 17 3666
imp 3667 89
all 3668
imp 3669 89
imp 3670 89
imp 3665 3671
imp 3672 89
imp 3673 89
imp 3661 3674
imp 3675 89
imp 3676 89
imp 232 3677
imp 3678 89
imp 3679 89
all 3680
imp 3681 89
imp 3682 89
all 3683
imp 3684 89
imp 1208 3244
imp 3686 89
imp 3687 89
imp 232 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
* 1 127
= 5 3697
imp 3698 89
imp 3696 3699
imp 3700 89
imp 3701 89
all 3702
imp 3703 89
imp 3685 3704
imp 850 932
all 3706
all 3707
imp 3708 1051
imp 3709 89
imp 3710 89
imp 232 3711
imp 3712 89
imp 3713 89
all 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
* 1 252
= 5 3720
imp 3721 89
imp 2967 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 3719 3727
all 3728
spec 1123 17 1883
spec 3729 5 3730
spec 3705 1 3731
mp 1062 3732 1883
mp 1114 1883 1883
intro 3734
intro 3735
mp 1116 1883 3736
intro 3737
dne 3738
subst 2298 5 1113 3739 2353
spec 309 1 1883
spec 308 112 3741
imp 3696 302
spec 3743 1 1883
mp 1112 1883 1883
intro 3745
intro 3746
mp 1116 1883 3747
intro 3748
dne 3749
mp 1112 3744 3750
mp 302 3742 3751
mp 417 3752 1883
subst 302 1113 5 3740 3753
mp 298 1883 3754
intro 3755
gen 3756
mp 1119 3733 3757
intro 3758
dne 3759
intro 3760
gen 3761
intro 3762
gen 3763
mp 3631 3658 3764
intro 3765
gen 3766
mp 1262 3627 3767
intro 3768
imp 1497 89
all 3770
imp 3771 89
spec 892 252 1883
spec 3772 1 3773
* 127 1
= 3775 112
imp 3776 89
all 3777
imp 3778 89
* 252 1
= 3780 5
imp 3781 89
all 3782
imp 3783 89
imp 3524 3479
imp 3785 89
imp 3786 89
imp 232 3787
imp 3788 89
imp 3789 89
all 3790
imp 3791 89
imp 3792 89
all 3793
imp 3794 89
* 569 112
s 3796
+ 3797 1
= 3798 2545
imp 3799 89
all 3800
imp 3801 89
+ 2550 3796
= 17 3803
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
imp 3802 3808
imp 3809 89
imp 3810 89
imp 3524 3811
imp 3812 89
imp 3813 89
imp 232 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 2622 1483
all 3823
all 3824
* 576 127
s 3826
+ 3827 1
= 3828 2627
imp 3829 89
all 3830
imp 3831 89
+ 2632 3826
= 17 3833
imp 3834 89
all 3835
imp 3836 89
imp 3837 89
imp 3832 3838
imp 3839 89
imp 3840 89
imp 3825 3841
imp 3842 89
imp 3843 89
imp 232 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3825 2641
imp 3853 89
imp 3854 89
imp 232 3855
imp 3856 89
imp 3857 89
all 3858
imp 3859 89
imp 3860 89
all 3861
imp 3862 89
* 127 5
= 3864 1
imp 3863 3865
imp 3852 3866
imp 3264 1592
all 3868
all 3869
imp 3870 3283
imp 3871 89
imp 3872 89
imp 232 3873
imp 3874 89
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
all 3879
imp 3880 89
= 722 3269
imp 3882 89
all 3883
imp 3884 89
+ 3274 112
= 17 3886
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 3885 3891
imp 3892 89
imp 3893 89
imp 3870 3894
imp 3895 89
imp 3896 89
imp 232 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 3905 104
imp 3881 3906
all 3907
imp 2704 1137
imp 3909 89
imp 3910 89
imp 232 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 2715 104
imp 3919 3920
all 3921
all 3922
spec 1153 569 1883
spec 3923 127 3924
spec 3908 311 3925
spec 3867 17 3926
imp 568 1483
all 3928
all 3929
* 356 5
s 3931
= 3828 3932
imp 3933 89
all 3934
imp 3935 89
* 1 3932
+ 3937 3826
= 17 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
imp 3936 3943
imp 3944 89
imp 3945 89
imp 3930 3946
imp 3947 89
imp 3948 89
imp 232 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
+ 1306 576
= 169 3958
imp 3959 89
all 3960
imp 3961 89
imp 3962 1483
all 3963
all 3964
* 576 112
s 3966
+ 3967 1
+ 780 252
s 3969
* 3970 5
s 3971
= 3968 3972
imp 3973 89
all 3974
imp 3975 89
* 1 3972
+ 3977 3966
= 17 3978
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
imp 3976 3983
imp 3984 89
imp 3985 89
imp 3965 3986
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
imp 2809 3997
+ 1467 569
= 169 3999
imp 4000 89
all 4001
imp 4002 89
imp 4003 1592
all 4004
all 4005
* 747 112
s 4007
+ 4008 1
+ 1720 127
s 4010
* 4011 5
s 4012
= 4009 4013
imp 4014 89
all 4015
imp 4016 89
* 1 4013
+ 4018 4007
= 17 4019
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
imp 4017 4024
imp 4025 89
imp 4026 89
imp 4006 4027
imp 4028 89
imp 4029 89
imp 232 4030
imp 4031 89
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 1606 4038
all 4039
= 3172 2627
imp 4041 89
all 4042
imp 4043 89
+ 2632 569
= 17 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 89
imp 4044 4050
imp 4051 89
imp 4052 89
imp 3510 4053
imp 4054 89
imp 4055 89
imp 232 4056
imp 4057 89
imp 4058 89
all 4059
imp 4060 89
imp 4061 89
all 4062
imp 4063 89
imp 3542 3894
imp 4065 89
imp 4066 89
imp 232 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
+ 1576 569
= 169 4076
imp 4077 89
all 4078
imp 4079 89
imp 4080 1700
all 4081
all 4082
+ 1306 127
s 4084
* 4085 5
s 4086
= 1165 4087
imp 4088 89
all 4089
imp 4090 89
* 1 4087
+ 4092 1163
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4091 4098
imp 4099 89
imp 4100 89
imp 4083 4101
imp 4102 89
imp 4103 89
imp 232 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
imp 1714 4112
all 4113
all 4114
imp 4075 4115
imp 1159 1807
all 4117
all 4118
imp 4119 1183
imp 4120 89
imp 4121 89
imp 232 4122
imp 4123 89
imp 4124 89
all 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 1821 4130
all 4131
all 4132
imp 1606 4133
all 4134
spec 1200 569 1883
spec 4135 252 4136
spec 4116 112 4137
mp 4064 4138 1883
spec 4040 5 4139
spec 3998 1 4140
mp 1336 4141 1883
subst 3957 532 127 1883 4142
mp 3822 3927 4143
mp 3795 4144 1883
= 311 311
= 3775 3864
imp 4147 89
spec 4148 1 1883
refl 311
law 4150
mp 4146 4149 4151
intro 4152
subst 3784 311 17 4145 4153
mp 3779 1883 4154
intro 4155
gen 4156
mp 1934 3774 4157
intro 4158
dne 4159
mp 315 1883 4160
intro 4161
gen 4162
mp 131 1883 4163
intro 4164
dne 4165
intro 4166
intro 4167
intro 4168
gen 4169
gen 4170
gen 4171
gen 4172
gen 4173
mp 1257 3769 4174
intro 4175
+ 747 846
= 169 4177
imp 4178 89
all 4179
imp 4180 89
imp 4181 932
all 4182
all 4183
+ 569 618
s 4185
* 4186 5
s 4187
= 1165 4188
imp 4189 89
all 4190
imp 4191 89
* 1 4188
+ 4193 1163
= 17 4194
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 4192 4199
imp 4200 89
imp 4201 89
imp 4184 4202
imp 4203 89
imp 4204 89
imp 232 4205
imp 4206 89
imp 4207 89
all 4208
imp 4209 89
imp 4210 89
all 4211
imp 4212 89
imp 3719 4213
all 4214
imp 1196 4215
all 4216
imp 236 1082
all 4218
all 4219
imp 4220 1023
imp 4221 89
imp 4222 89
imp 232 4223
imp 4224 89
imp 4225 89
all 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
+ 576 0
= 169 4232
imp 4233 89
all 4234
imp 4235 89
imp 4236 1082
all 4237
all 4238
* 127 112
s 4240
+ 4241 1
+ 252 0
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
imp 232 4263
imp 4264 89
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
imp 4231 4271
all 4272
ind 1196
+ 747 0
= 169 4275
imp 4276 89
all 4277
imp 4278 89
imp 4279 932
all 4280
all 4281
+ 569 0
s 4283
* 4284 5
s 4285
= 722 4286
imp 4287 89
all 4288
imp 4289 89
* 1 4286
+ 4291 112
= 17 4292
imp 4293 89
all 4294
imp 4295 89
imp 4296 89
imp 4290 4297
imp 4298 89
imp 4299 89
imp 4282 4300
imp 4301 89
imp 4302 89
imp 232 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 4308 89
all 4309
imp 4310 89
= 1 69
= 70 17
imp 236 932
all 4314
all 4315
imp 4316 1023
imp 4317 89
imp 4318 89
imp 232 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 1035
spec 1037 112 1883
spec 4328 1 4329
mp 4231 4330 1883
subst 3610 1 51 4331 3612
spec 53 5 1883
subst 4313 51 1 4332 4333
refl 59
law 4335
subst 4312 59 5 4334 4336
imp 568 932
all 4338
all 4339
= 2427 3932
imp 4341 89
all 4342
imp 4343 89
+ 3937 252
= 17 4345
imp 4346 89
all 4347
imp 4348 89
imp 4349 89
imp 4344 4350
imp 4351 89
imp 4352 89
imp 4340 4353
imp 4354 89
imp 4355 89
imp 232 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
+ 17 0
+ 112 0
= 1 4366
add0 17
law 4368
refl 4365
law 4370
subst 4367 4365 17 4369 4371
subst 4364 17 4365 4372 1883
subst 4311 5 59 4337 4373
intro 4374
gen 4375
mp 4273 4274 4376
imp 2502 1916
all 4378
all 4379
imp 4380 3674
imp 4381 89
imp 4382 89
imp 232 4383
imp 4384 89
imp 4385 89
all 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 2426 3244
imp 4392 89
imp 4393 89
imp 232 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
= 5 2419
imp 4403 89
imp 4402 4404
imp 4405 89
imp 4406 89
all 4407
imp 4408 89
imp 4391 4409
imp 2454 1051
imp 4411 89
imp 4412 89
imp 232 4413
imp 4414 89
imp 4415 89
all 4416
imp 4417 89
imp 4418 89
all 4419
imp 4420 89
* 1 576
= 5 4422
imp 4423 89
imp 2809 4424
imp 4425 89
imp 4426 89
all 4427
imp 4428 89
imp 4421 4429
all 4430
spec 1123 127 1883
spec 4431 5 4432
spec 4410 1 4433
mp 3719 4434 1883
+ 780 2498
= 169 4436
imp 4437 89
all 4438
imp 4439 89
imp 4440 1916
all 4441
all 4442
* 569 127
s 4444
+ 4445 1
+ 576 620
s 4447
* 4448 5
s 4449
= 4446 4450
imp 4451 89
all 4452
imp 4453 89
* 1 4450
+ 4455 4444
= 17 4456
imp 4457 89
all 4458
imp 4459 89
imp 4460 89
imp 4454 4461
imp 4462 89
imp 4463 89
imp 4443 4464
imp 4465 89
imp 4466 89
imp 232 4467
imp 4468 89
imp 4469 89
all 4470
imp 4471 89
imp 4472 89
all 4473
imp 4474 89
+ 1720 2583
= 169 4476
imp 4477 89
all 4478
imp 4479 89
imp 4480 1322
all 4481
all 4482
s 4177
* 4484 5
s 4485
= 722 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 112
= 17 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
imp 4499 89
imp 4483 4500
imp 4501 89
imp 4502 89
imp 232 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
* 311 252
* 3864 569
= 4513 1
* 112 3720
* 127 992
= 4516 3775
subst 2298 5 3720 1883 2353
refl 4515
law 4519
subst 4517 3720 5 4518 4520
* 1 854
= 1 4516
= 4516 1
* 1113 252
* 5 127
* 4526 1
* 5 3775
= 4527 4528
spec 86 1 1883
spec 85 112 4530
spec 4529 252 4531
= 4513 2419
= 3775 3697
spec 66 112 1883
spec 4534 1 4535
refl 4512
law 4537
subst 4533 311 1113 4536 4538
= 1 4513
* 3864 1
* 127 59
= 4541 4542
* 252 5
* 4544 1
* 252 59
= 4545 4546
all 4547
spec 86 112 1883
spec 4548 1 4549
spec 4543 252 4550
subst 4540 4512 4515 4551 4538
subst 4524 4512 4525 4539 4552
subst 4524 4525 4522 4532 4553
subst 4523 4515 4522 4554 4520
subst 4514 4525 4522 4532 4539
subst 4514 4522 4515 4555 4556
subst 4514 4515 148 4521 4557
imp 568 1322
all 4559
all 4560
* 3826 780
s 4562
+ 4563 1
= 4564 3932
imp 4565 89
all 4566
imp 4567 89
+ 3937 4562
= 17 4569
imp 4570 89
all 4571
imp 4572 89
imp 4573 89
imp 4568 4574
imp 4575 89
imp 4576 89
imp 4561 4577
imp 4578 89
imp 4579 89
imp 232 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
s 133
+ 127 168
+ 252 112
s 4591
= 4592 1
+ 17 127
+ 51 4594
+ 252 356
= 1 4596
= 4596 1
+ 51 17
+ 127 4599
+ 51 112
+ 252 4601
= 4602 1
+ 51 133
+ 51 4591
= 4605 289
+ 1 252
= 1285 4607
spec 15 127 1883
spec 4608 17 4609
refl 4604
law 4611
subst 4606 133 4594 4610 4612
+ 252 289
+ 51 1285
= 4614 4615
+ 569 8
+ 5 1341
= 4617 4618
all 4619
spec 34 127 1883
spec 4620 51 4621
spec 4616 17 4622
subst 4603 4604 4595 4613 4623
= 4596 1285
= 356 1
+ 17 51
+ 1 112
= 113 4628
spec 15 17 1883
spec 4629 51 4630
+ 112 51
= 1 4632
= 4632 1
s 4365
s 4366
= 4636 193
refl 4635
law 4638
subst 4637 4365 17 4369 4639
addS 17 0
law 4641
subst 4634 4635 168 4640 4642
refl 4627
law 4644
subst 4633 4627 168 4643 4645
subst 4626 4627 4599 4631 4646
refl 4590
law 4648
subst 4625 168 4599 4647 4649
subst 4598 4600 4595 4624 4650
subst 4597 4590 4595 4651 4649
+ 4594 51
+ 112 252
+ 4654 51
= 4655 1
+ 51 127
+ 17 4657
+ 112 289
+ 51 113
= 4659 4660
+ 127 8
+ 5 128
= 4662 4663
all 4664
spec 34 17 1883
spec 4665 51 4666
spec 4661 127 4667
+ 127 51
+ 17 4669
+ 252 51
+ 112 4671
= 4672 113
spec 4608 51 4609
refl 4670
law 4675
subst 4673 4669 4657 4674 4676
+ 4654 1
+ 112 1285
= 4678 4679
+ 127 5
+ 4681 1
= 4682 4662
all 4683
spec 23 17 1883
spec 4684 127 4685
spec 4680 51 4686
subst 4656 4670 4658 4677 4687
subst 4656 4658 4595 4668 4688
s 4594
= 1 4655
+ 4594 0
s 4692
+ 4654 0
s 4694
= 4695 193
add0 4594
law 4697
refl 4693
law 4699
subst 4696 4692 4594 4698 4700
addS 4594 0
law 4702
subst 4656 4693 4690 4701 4703
refl 4653
law 4705
subst 4691 4653 4690 4704 4706
= 4592 193
refl 4589
law 4709
subst 4708 133 4594 4610 4710
subst 4593 4690 4653 4707 4711
subst 4593 4653 4595 4689 4712
subst 4593 4595 4590 4652 4713
+ 780 576
= 169 4715
imp 4716 89
all 4717
imp 4718 89
imp 4719 1916
all 4720
all 4721
+ 576 252
s 4723
* 4724 5
s 4725
= 3798 4726
imp 4727 89
all 4728
imp 4729 89
* 1 4726
+ 4731 3796
= 17 4732
imp 4733 89
all 4734
imp 4735 89
imp 4736 89
imp 4730 4737
imp 4738 89
imp 4739 89
imp 4722 4740
imp 4741 89
imp 4742 89
imp 232 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
+ 1720 747
= 169 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 1322
all 4757
all 4758
s 1155
* 4760 5
s 4761
= 722 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 112
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
imp 4775 89
imp 4759 4776
imp 4777 89
imp 4778 89
imp 232 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
s 4752
= 169 4788
imp 4789 89
all 4790
imp 4791 89
imp 4792 1322
all 4793
all 4794
s 4760
* 4796 5
s 4797
= 2457 4798
imp 4799 89
all 4800
imp 4801 89
* 1 4798
+ 4803 2455
= 17 4804
imp 4805 89
all 4806
imp 4807 89
imp 4808 89
imp 4802 4809
imp 4810 89
imp 4811 89
imp 4795 4812
imp 4813 89
imp 4814 89
imp 232 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 4820 89
all 4821
imp 4822 89
imp 4787 4823
imp 850 1483
all 4825
all 4826
= 2812 859
imp 4828 89
all 4829
imp 4830 89
+ 864 2810
= 17 4832
imp 4833 89
all 4834
imp 4835 89
imp 4836 89
imp 4831 4837
imp 4838 89
imp 4839 89
imp 4827 4840
imp 4841 89
imp 4842 89
imp 232 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4848 89
all 4849
imp 4850 89
imp 1497 4851
all 4852
spec 887 252 1883
spec 4853 133 4854
spec 4824 311 4855
= 3968 4762
imp 4857 89
all 4858
imp 4859 89
+ 4767 3966
= 17 4861
imp 4862 89
all 4863
imp 4864 89
imp 4865 89
imp 4860 4866
imp 4867 89
imp 4868 89
imp 4759 4869
imp 4870 89
imp 4871 89
imp 232 4872
imp 4873 89
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
all 4878
imp 4879 89
imp 4402 4880
spec 4881 1 1883
mp 2967 4882 1883
mp 4751 4856 4883
subst 4588 4589 4590 4714 4884
subst 4511 4512 148 4558 4885
intro 4886
mp 3721 1883 1883
intro 4888
intro 4889
mp 3723 1883 4890
intro 4891
dne 4892
mp 3721 4887 4893
intro 4894
mp 2967 1883 1883
intro 4896
intro 4897
mp 3723 1883 4898
intro 4899
dne 4900
mp 2967 4895 4901
intro 4902
mp 3724 4903 1883
mp 4475 1883 4904
intro 4905
gen 4906
mp 3726 4435 4907
intro 4908
dne 4909
intro 4910
gen 4911
intro 4912
gen 4913
mp 4217 4377 4914
intro 4915
gen 4916
gen 4917
gen 4918
mp 1201 4176 4919
intro 4920
= 619 2511
imp 4922 89
all 4923
imp 4924 89
+ 2516 127
= 17 4926
imp 4927 89
all 4928
imp 4929 89
imp 4930 89
imp 4925 4931
imp 4932 89
imp 4933 89
imp 3661 4934
imp 4935 89
imp 4936 89
imp 232 4937
imp 4938 89
imp 4939 89
all 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 3685 104
imp 4945 4946
all 4947
all 4948
imp 1152 4949
all 4950
= 619 219
imp 4952 89
all 4953
imp 4954 89
+ 224 127
= 17 4956
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
imp 4955 4961
imp 4962 89
imp 4963 89
imp 3637 4964
imp 4965 89
imp 4966 89
imp 232 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
all 4973
imp 4974 89
imp 3648 104
imp 4975 4976
all 4977
all 4978
ind 1152
= 17 1
imp 4231 1035
spec 1037 17 1883
spec 4982 1 4983
mp 3648 4984 1883
subst 3610 1 51 4985 3612
spec 4982 5 4983
mp 4975 4987 1883
subst 4981 51 1 4986 4988
intro 4989
intro 4990
gen 4991
gen 4992
mp 4979 4980 4993
= 17 3697
imp 4995 89
imp 3696 4996
imp 4997 89
imp 4998 89
all 4999
imp 2587 932
all 5001
all 5002
= 722 2593
imp 5004 89
all 5005
imp 5006 89
+ 2598 112
= 17 5008
imp 5009 89
all 5010
imp 5011 89
imp 5012 89
imp 5007 5013
imp 5014 89
imp 5015 89
imp 5003 5016
imp 5017 89
imp 5018 89
imp 232 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 3466 2559
imp 5028 89
imp 5029 89
imp 232 5030
imp 5031 89
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 3722
imp 5039 89
imp 5040 89
all 5041
imp 5042 89
imp 5027 5043
imp 850 1916
all 5045
all 5046
imp 5047 1051
imp 5048 89
imp 5049 89
imp 232 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 1975 4404
imp 5059 89
imp 5060 89
all 5061
imp 5062 89
imp 5058 5063
all 5064
spec 1123 112 1883
spec 5065 17 5066
spec 5044 5 5067
mp 4945 5068 1883
= 17 3720
imp 5070 89
imp 5038 5071
imp 5072 89
imp 5073 89
all 5074
imp 5003 2607
imp 5076 89
imp 5077 89
imp 232 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 2670 1916
all 5087
all 5088
= 722 2676
imp 5090 89
all 5091
imp 5092 89
+ 2681 112
= 17 5094
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
imp 5093 5099
imp 5100 89
imp 5101 89
imp 5089 5102
imp 5103 89
imp 5104 89
imp 232 5105
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 3510 2641
imp 5114 89
imp 5115 89
imp 232 5116
imp 5117 89
imp 5118 89
all 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 4404
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
imp 5113 5129
spec 4431 112 4432
spec 5130 5 5131
mp 5086 5132 1883
= 112 17
= 127 1
* 17 569
= 5136 1
mp 5070 1883 1883
intro 5138
intro 5139
mp 5072 1883 5140
intro 5141
dne 5142
subst 3373 17 3720 5143 3383
= 5136 2419
= 619 2545
imp 5146 89
all 5147
imp 5148 89
+ 2550 127
= 17 5150
imp 5151 89
all 5152
imp 5153 89
imp 5154 89
imp 5149 5155
imp 5156 89
imp 5157 89
imp 3466 5158
imp 5159 89
imp 5160 89
imp 232 5161
imp 5162 89
imp 5163 89
all 5164
imp 5165 89
imp 5166 89
all 5167
imp 5168 89
= 2427 2627
imp 5170 89
all 5171
imp 5172 89
+ 2632 252
= 17 5174
imp 5175 89
all 5176
imp 5177 89
imp 5178 89
imp 5173 5179
imp 5180 89
imp 5181 89
imp 3510 5182
imp 5183 89
imp 5184 89
imp 232 5185
imp 5186 89
imp 5187 89
all 5188
imp 5189 89
imp 5190 89
all 5191
imp 5192 89
imp 5124 4981
imp 5193 5194
imp 4075 104
imp 3553 5196
all 5197
spec 5198 5 1883
spec 5195 1 5199
= 112 253
imp 5201 89
imp 5169 5202
mp 5169 1883 1883
intro 5204
intro 5205
mp 5203 1883 5206
intro 5207
dne 5208
mp 5169 5200 5209
mp 5038 1883 1883
intro 5211
intro 5212
mp 5072 1883 5213
intro 5214
dne 5215
mp 5038 5210 5216
refl 253
law 5218
subst 5145 5 1 5217 5219
subst 5137 3720 17 5144 5220
mp 5201 1883 1883
intro 5222
intro 5223
mp 5203 1883 5224
intro 5225
dne 5226
subst 5135 253 17 5221 5227
mp 5134 1883 5228
intro 5229
gen 5230
mp 5075 5133 5231
intro 5232
dne 5233
mp 37 1883 5234
intro 5235
gen 5236
mp 5000 5069 5237
intro 5238
dne 5239
intro 5240
intro 5241
gen 5242
gen 5243
intro 5244
gen 5245
mp 4951 4994 5246
gen 5247
mp 1154 4921 5248
intro 5249
imp 5000 89
= 112 3720
imp 5252 89
imp 5038 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
* 620 17
s 5259
= 7 5260
imp 5261 89
all 5262
imp 5263 89
* 1 5260
+ 5265 5
= 112 5266
imp 5267 89
all 5268
imp 5269 89
imp 5270 89
imp 5264 5271
imp 5272 89
imp 5273 89
all 5274
= 252 244
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
imp 242 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
all 5285
spec 393 5 1883
spec 5286 1 5287
spec 391 112 5288
= 127 2419
imp 5290 89
imp 5124 5291
imp 5292 89
imp 5293 89
all 5294
imp 5295 89
spec 5294 1 1883
= 127 225
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 223 5302
imp 5303 89
= 569 244
imp 5305 89
all 5306
imp 5307 89
imp 5308 89
imp 242 5309
imp 5310 89
= 569 924
imp 5312 89
all 5313
imp 5314 89
imp 5315 89
imp 923 5316
imp 5317 89
imp 5311 5318
imp 1205 5319
all 5320
all 5321
= 169 1210
imp 5323 89
all 5324
imp 5325 89
+ 1215 17
= 127 5327
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
imp 5326 5332
imp 5333 89
imp 5334 89
imp 5322 5335
imp 5336 89
imp 5337 89
imp 5304 5338
imp 5339 89
imp 5340 89
all 5341
imp 5342 89
spec 5036 17 1883
* 51 17
s 5345
= 217 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 51
= 112 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
* 256 127
s 5360
= 1069 5361
imp 5362 89
all 5363
imp 5364 89
* 1 5361
+ 5366 1067
= 252 5367
imp 5368 89
all 5369
imp 5370 89
imp 5371 89
imp 5365 5372
imp 5373 89
imp 804 5374
imp 1066 5375
all 5376
all 5377
imp 5378 5274
imp 5379 89
imp 5380 89
imp 5359 5381
imp 5382 89
spec 5341 5 1883
mp 5359 1883 1883
= 722 2583
imp 5386 89
all 5387
imp 5388 89
= 7 441
imp 5390 89
all 5391
imp 5392 89
* 1 441
+ 5394 5
= 569 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5393 5400
imp 5401 89
s 356
* 5403 252
s 5404
= 919 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 917
= 569 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
imp 5402 5418
imp 5389 5419
* 256 569
s 5421
= 1903 5422
imp 5423 89
all 5424
imp 5425 89
* 1 5422
+ 5427 1721
= 576 5428
imp 5429 89
all 5430
imp 5431 89
imp 5432 89
imp 5426 5433
imp 5434 89
imp 585 5435
imp 2670 5436
all 5437
spec 5438 5 1883
spec 5420 1 5439
= 1502 2498
imp 5441 89
all 5442
imp 5443 89
= 722 747
imp 5445 89
all 5446
imp 5447 89
imp 2052 3000
imp 5448 5449
spec 3368 569 3369
spec 5450 846 5451
mp 1066 5452 1883
spec 102 569 1883
mp 5444 5453 5454
mp 2502 5440 5455
mp 804 5456 1883
intro 5457
intro 5458
gen 5459
gen 5460
mp 5378 1883 5461
mp 5273 5462 1883
intro 5463
mp 5380 5385 5464
intro 5465
mp 5383 5384 5466
intro 5467
mp 5343 5344 5468
intro 5469
mp 5038 1883 5470
* 2509 17
s 5472
= 994 5473
imp 5474 89
all 5475
imp 5476 89
* 1 5473
+ 5478 992
= 112 5479
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
imp 5477 5484
imp 5485 89
= 619 5473
imp 5487 89
all 5488
imp 5489 89
+ 5478 127
= 112 5491
imp 5492 89
all 5493
imp 5494 89
imp 5495 89
imp 5490 5496
imp 5497 89
* 2591 112
s 5499
= 2427 5500
imp 5501 89
all 5502
imp 5503 89
* 1 5500
+ 5505 252
= 127 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5504 5511
imp 5512 89
= 7 5500
imp 5514 89
all 5515
imp 5516 89
+ 5505 5
= 127 5518
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
imp 5517 5523
imp 5524 89
imp 5525 5135
imp 5513 5526
* 2674 127
s 5528
= 169 5529
imp 5530 89
all 5531
imp 5532 89
* 1 5529
+ 5534 17
= 252 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5533 5540
imp 5541 89
= 7 5529
imp 5543 89
all 5544
imp 5545 89
+ 5534 5
= 252 5547
imp 5548 89
all 5549
imp 5550 89
imp 5551 89
imp 5546 5552
imp 5553 89
imp 5554 104
imp 5542 5555
all 5556
= 169 441
imp 5558 89
all 5559
imp 5560 89
+ 5394 17
= 569 5562
imp 5563 89
all 5564
imp 5565 89
imp 5566 89
imp 5561 5567
imp 5568 89
imp 5402 104
imp 5569 5570
all 5571
all 5572
= 576 519
imp 5574 89
all 5575
imp 5576 89
imp 5577 89
imp 517 5578
imp 5579 89
= 576 674
imp 5581 89
all 5582
imp 5583 89
imp 5584 89
imp 673 5585
imp 5586 89
imp 5587 104
imp 5580 5588
all 5589
all 5590
all 5591
spec 687 17 1883
spec 5592 5 5593
spec 5573 618 5594
spec 5557 112 5595
spec 5527 3720 5596
mp 5498 5597 1883
= 2427 620
imp 5599 89
all 5600
imp 5601 89
= 3172 846
imp 5603 89
all 5604
imp 5605 89
* 846 112
s 5607
= 7 5608
imp 5609 89
all 5610
imp 5611 89
* 1 5608
+ 5613 5
= 127 5614
imp 5615 89
all 5616
imp 5617 89
imp 5618 89
imp 5612 5619
imp 5620 89
= 817 5500
imp 5622 89
all 5623
imp 5624 89
+ 5505 815
= 127 5626
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
imp 5625 5631
imp 5632 89
imp 5621 5633
imp 5606 5634
imp 2502 5375
all 5636
spec 5637 127 1883
spec 5635 1 5638
spec 92 618 1883
mp 5602 5639 5640
mp 5273 5641 1883
mp 5486 5598 5642
mp 5252 5471 5643
intro 5644
mp 5255 5297 5645
intro 5646
mp 5296 1883 5647
intro 5648
gen 5649
mp 5275 5289 5650
intro 5651
dne 5652
intro 5653
mp 1050 1883 1883
intro 5655
intro 5656
mp 1052 1883 5657
intro 5658
dne 5659
mp 1050 5654 5660
intro 5661
mp 853 1883 1883
intro 5663
intro 5664
mp 1052 1883 5665
intro 5666
dne 5667
mp 853 5662 5668
intro 5669
mp 1053 1883 1883
intro 5671
intro 5672
mp 1055 1883 5673
intro 5674
dne 5675
mp 1053 5670 5676
intro 5677
mp 232 1883 1883
intro 5679
intro 5680
mp 1055 1883 5681
intro 5682
dne 5683
mp 232 5678 5684
intro 5685
mp 1056 5686 1883
mp 5258 1883 5687
intro 5688
gen 5689
mp 1058 1883 5690
intro 5691
dne 5692
mp 5251 1883 5693
intro 5694
gen 5695
mp 1061 1883 5696
intro 5697
dne 5698
intro 5699
gen 5700
gen 5701
gen 5702
mp 1124 5250 5703
intro 5704
= 5 51
= 17 51
= 619 5346
imp 5708 89
all 5709
imp 5710 89
+ 5351 127
= 112 5712
imp 5713 89
all 5714
imp 5715 89
imp 5716 89
imp 5711 5717
imp 5718 89
= 7 5346
imp 5720 89
all 5721
imp 5722 89
+ 5351 5
= 112 5724
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 5723 5729
imp 5730 89
= 112 1
imp 5731 5732
imp 5719 5733
* 51 112
s 5735
= 169 5736
imp 5737 89
all 5738
imp 5739 89
* 1 5736
+ 5741 17
= 127 5742
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 5740 5747
imp 5748 89
= 7 5736
imp 5750 89
all 5751
imp 5752 89
+ 5741 5
= 127 5754
imp 5755 89
all 5756
imp 5757 89
imp 5758 89
imp 5753 5759
imp 5760 89
imp 5761 104
imp 5749 5762
all 5763
= 569 519
imp 5765 89
all 5766
imp 5767 89
imp 5768 89
imp 517 5769
imp 5770 89
= 569 674
imp 5772 89
all 5773
imp 5774 89
imp 5775 89
imp 673 5776
imp 5777 89
imp 5778 104
imp 5771 5779
all 5780
all 5781
all 5782
spec 687 5 1883
spec 5783 1 5784
spec 685 0 5785
spec 5764 17 5786
spec 5734 51 5787
mp 1022 5788 1883
mp 232 5789 1883
intro 5790
mp 1022 1883 1883
intro 5792
intro 5793
mp 1024 1883 5794
intro 5795
dne 5796
mp 1022 5791 5797
intro 5798
mp 1010 1883 1883
intro 5800
intro 5801
mp 1024 1883 5802
intro 5803
dne 5804
mp 1010 5799 5805
intro 5806
mp 1025 1883 1883
intro 5808
intro 5809
mp 1027 1883 5810
intro 5811
dne 5812
mp 1025 5807 5813
intro 5814
mp 1027 1883 5681
intro 5816
dne 5817
mp 232 5815 5818
intro 5819
mp 1028 5820 1883
mp 5707 1883 5821
intro 5822
gen 5823
mp 1030 1883 5824
intro 5825
dne 5826
mp 5706 1883 5827
intro 5828
gen 5829
mp 1033 1883 5830
intro 5831
dne 5832
intro 5833
gen 5834
gen 5835
mp 1038 5705 5836
intro 5837
+ 148 1
= 5839 17
imp 5840 89
all 5841
imp 5842 89
= 113 148
imp 5844 89
all 5845
imp 5846 89
= 128 146
imp 5848 89
all 5849
imp 5850 89
= 147 5
imp 5852 89
all 5853
imp 5854 89
imp 5855 692
imp 5851 5856
imp 108 1941
imp 2010 5858
all 5859
spec 125 17 1883
spec 5860 70 5861
spec 5857 5 5862
= 128 3864
imp 5864 89
all 5865
imp 5866 89
imp 302 5867
spec 332 17 1883
spec 5868 1 5869
imp 3600 302
imp 97 5871
spec 210 0 1883
spec 5872 1 5873
mp 97 5874 2355
refl 0
law 5876
subst 191 0 1 1883 5877
mp 191 1883 5878
intro 5879
mp 3600 5875 5880
mp 302 5870 5881
mp 5847 5863 5882
= 148 1
imp 5884 5855
spec 110 70 1883
spec 5885 5 5886
mp 984 5887 1883
mp 5843 5883 5888
intro 5889
* 17 0
mul0 17
law 5892
= 148 311
refl 70
law 5895
subst 5894 1 0 1883 5896
subst 5884 5891 0 5893 5897
= 1 148
subst 5899 70 5 1883 5896
subst 4981 70 0 5898 5900
mp 1394 1883 5901
intro 5902
mp 192 5890 5903
mp 117 1883 5904
intro 5905
gen 5906
mp 986 1883 5907
intro 5908
dne 5909
intro 5910
intro 5911
gen 5912
gen 5913
mp 991 5838 5914
intro 5915
mp 971 1883 1883
intro 5917
intro 5918
mp 973 3441 5919
intro 5920
dne 5921
mp 901 5922 1883
mp 905 5923 1883
intro 5924
intro 5925
intro 5926
gen 5927
gen 5928
gen 5929
mp 983 5916 5930
intro 5931
imp 204 89
spec 616 1 1883
spec 615 5 5934
mp 5933 5935 1883
mp 186 1883 5936
intro 5937
dne 5938
intro 5939
gen 5940
gen 5941
mp 897 5932 5942
intro 5943
imp 1062 89
all 5945
imp 5946 89
imp 891 5947
all 5948
imp 1034 89
all 5950
imp 5951 89
ind 891
spec 5950 51 1883
spec 287 1 1883
mp 287 5954 5955
intro 5956
mp 5952 5953 5957
imp 3685 89
all 5959
imp 5960 89
* 1 17
spec 5959 5962 1883
* 112 569
s 5964
+ 5965 1
= 5966 2511
imp 5967 89
all 5968
imp 5969 89
+ 2516 5964
= 17 5971
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
imp 5970 5976
imp 5977 89
imp 5978 89
imp 3661 5979
imp 5980 89
imp 5981 89
imp 232 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5987 89
all 5988
imp 5989 89
imp 1112 5990
* 112 576
s 5992
+ 5993 1
= 5994 859
imp 5995 89
all 5996
imp 5997 89
+ 864 5992
= 17 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5998 6004
imp 6005 89
imp 6006 89
imp 3708 6007
imp 6008 89
imp 6009 89
imp 232 6010
imp 6011 89
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 946 6018
all 6019
spec 887 17 1883
spec 6020 5 6021
spec 5991 1 6022
mp 845 6023 1883
mp 884 5963 6024
intro 6025
mp 5961 1883 6026
intro 6027
gen 6028
mp 890 1883 6029
intro 6030
dne 6031
intro 6032
gen 6033
mp 5949 5958 6034
gen 6035
mp 893 5944 6036
intro 6037
* 127 569
s 6039
+ 6040 1
= 6041 2511
imp 6042 89
all 6043
imp 6044 89
+ 2516 6039
= 17 6046
imp 6047 89
all 6048
imp 6049 89
imp 6050 89
imp 6045 6051
imp 6052 89
imp 6053 89
imp 3661 6054
imp 6055 89
imp 6056 89
imp 232 6057
imp 6058 89
imp 6059 89
all 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
* 252 576
s 6066
+ 6067 1
= 6068 2593
imp 6069 89
all 6070
imp 6071 89
+ 2598 6066
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 5003 6081
imp 6082 89
imp 6083 89
imp 232 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
= 7 438
imp 6093 89
all 6094
imp 6095 89
* 1 438
+ 6097 5
= 569 6098
imp 6099 89
all 6100
imp 6101 89
imp 6102 89
imp 6096 6103
imp 6104 89
imp 6105 251
imp 2587 6106
all 6107
all 6108
imp 6109 89
imp 6080 6110
imp 6111 89
imp 6112 89
all 6113
imp 6114 89
imp 6115 89
all 6116
imp 585 251
imp 2670 6118
all 6119
all 6120
imp 6121 89
imp 5101 6122
imp 6123 89
imp 6124 89
all 6125
imp 6126 89
imp 6127 89
all 6128
imp 6129 89
* 17 127
= 780 749
imp 6132 89
all 6133
imp 6134 89
imp 6135 89
imp 746 6136
imp 6137 89
imp 6138 251
imp 740 6139
all 6140
all 6141
imp 6142 89
imp 736 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
all 6151
all 6152
spec 772 5 1883
spec 6153 1 6154
spec 770 356 6155
spec 6130 6131 6156
* 569 747
s 6158
+ 6159 1
= 6160 2676
imp 6161 89
all 6162
imp 6163 89
+ 2681 6158
= 17 6165
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
imp 6164 6170
imp 6171 89
imp 6172 89
imp 5089 6173
imp 6174 89
imp 6175 89
imp 232 6176
imp 6177 89
imp 6178 89
all 6179
imp 6180 89
imp 6181 89
all 6182
imp 6183 89
s 1720
= 169 6185
imp 6186 89
all 6187
imp 6188 89
imp 6189 1322
all 6190
all 6191
* 576 780
s 6193
+ 6194 1
s 2583
* 6196 5
s 6197
= 6195 6198
imp 6199 89
all 6200
imp 6201 89
* 1 6198
+ 6203 6193
= 17 6204
imp 6205 89
all 6206
imp 6207 89
imp 6208 89
imp 6202 6209
imp 6210 89
imp 6211 89
imp 6192 6212
imp 6213 89
imp 6214 89
imp 232 6215
imp 6216 89
imp 6217 89
all 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
= 112 225
imp 6224 89
all 6225
imp 6226 89
imp 6227 89
imp 223 6228
imp 6229 89
= 252 1908
imp 6231 89
all 6232
imp 6233 89
imp 6234 89
imp 1907 6235
imp 6236 89
imp 5282 6237
imp 2670 6238
all 6239
all 6240
= 112 6165
imp 6242 89
all 6243
imp 6244 89
imp 6245 89
imp 6164 6246
imp 6247 89
imp 6248 89
imp 6241 6249
imp 6250 89
imp 6251 89
imp 6230 6252
imp 6253 89
imp 6254 89
all 6255
imp 6256 89
spec 6221 5 1883
spec 6255 1 1883
= 217 5736
imp 6260 89
all 6261
imp 6262 89
+ 5741 51
= 127 6264
imp 6265 89
all 6266
imp 6267 89
imp 6268 89
imp 6263 6269
imp 6270 89
= 289 846
imp 6272 89
all 6273
imp 6274 89
= 289 2498
imp 6276 89
all 6277
imp 6278 89
* 51 127
s 6280
= 7 6281
imp 6282 89
all 6283
imp 6284 89
* 1 6281
+ 6286 5
= 252 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6285 6292
imp 6293 89
imp 6294 5731
imp 6279 6295
spec 6108 0 1883
spec 6296 51 6297
spec 293 252 1883
mp 6275 6298 6299
mp 6271 6300 1883
mp 232 1883 6301
= 5 576
imp 6303 89
* 256 252
s 6305
= 919 6306
imp 6307 89
all 6308
imp 6309 89
* 1 6306
+ 6311 917
= 569 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6310 6317
imp 6318 89
+ 256 1
= 6320 2583
imp 6321 89
all 6322
imp 6323 89
+ 5403 1
= 6325 2666
imp 6326 89
all 6327
imp 6328 89
* 5403 569
s 6330
= 7 6331
imp 6332 89
all 6333
imp 6334 89
* 1 6331
+ 6336 5
= 576 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
imp 6335 6342
imp 6343 89
* 5403 127
s 6345
= 7 6346
imp 6347 89
all 6348
imp 6349 89
* 1 6346
+ 6351 5
= 252 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6350 6357
imp 6358 89
imp 6344 6359
imp 6329 6360
* 1 747
imp 756 6105
imp 6189 6363
all 6364
spec 6365 6 1883
spec 6361 6362 6366
= 6325 6
imp 6368 89
all 6369
imp 6370 89
imp 3000 6371
spec 175 6 1883
spec 6372 576 6373
mp 1205 6374 1883
mp 6324 6367 6375
= 722 780
imp 6377 89
all 6378
imp 6379 89
* 356 569
s 6381
= 7 6382
imp 6383 89
all 6384
imp 6385 89
* 1 6382
+ 6387 5
= 576 6388
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 6386 6393
imp 6394 89
= 1903 6331
imp 6396 89
all 6397
imp 6398 89
+ 6336 1721
= 576 6400
imp 6401 89
all 6402
imp 6403 89
imp 6404 89
imp 6399 6405
imp 6406 89
imp 6395 6407
imp 6380 6408
* 256 576
s 6410
= 1309 6411
imp 6412 89
all 6413
imp 6414 89
* 1 6411
+ 6416 1307
= 747 6417
imp 6418 89
all 6419
imp 6420 89
imp 6421 89
imp 6415 6422
imp 6423 89
imp 756 6424
imp 2622 6425
all 6426
spec 6427 5 1883
spec 6409 1 6428
mp 1205 6429 1883
all 6365
s 1306
= 169 6432
imp 6433 89
all 6434
imp 6435 89
imp 6436 790
all 6437
all 6438
= 722 2666
imp 6440 89
all 6441
imp 6442 89
imp 681 6395
imp 6443 6444
imp 6439 6445
s 1467
= 169 6447
imp 6448 89
all 6449
imp 6450 89
* 168 780
s 6452
= 7 6453
imp 6454 89
all 6455
imp 6456 89
* 1 6453
+ 6458 5
= 1720 6459
imp 6460 89
all 6461
imp 6462 89
imp 6463 89
imp 6457 6464
imp 6465 89
imp 6466 756
imp 6451 6467
all 6468
all 6469
imp 6105 756
imp 6189 6471
imp 6470 6472
all 6473
* 168 1720
s 6475
= 7 6476
imp 6477 89
all 6478
imp 6479 89
* 1 6476
+ 6481 5
= 1306 6482
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
imp 6480 6487
imp 6488 89
imp 6489 789
imp 568 6490
all 6491
all 6492
imp 585 789
imp 797 6494
imp 6493 6495
all 6496
all 6497
* 168 1306
s 6499
= 7 6500
imp 6501 89
all 6502
imp 6503 89
* 1 6500
+ 6505 5
= 1467 6506
imp 6507 89
all 6508
imp 6509 89
imp 6510 89
imp 6504 6511
imp 6512 89
= 1720 578
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
imp 575 6518
imp 6519 89
imp 6513 6520
imp 568 6521
all 6522
all 6523
= 747 700
imp 6525 89
all 6526
imp 6527 89
imp 6528 89
imp 698 6529
imp 6530 89
imp 6531 6466
imp 797 6532
imp 6524 6533
all 6534
all 6535
all 6536
* 168 1467
s 6538
= 7 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 5
= 1576 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
imp 6552 585
imp 568 6553
all 6554
all 6555
imp 804 6489
imp 797 6557
imp 6556 6558
all 6559
all 6560
all 6561
all 6562
= 1684 782
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 779 6568
imp 6569 89
imp 6570 585
imp 568 6571
all 6572
all 6573
= 1467 578
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
imp 575 6579
imp 6580 89
imp 804 6581
imp 797 6582
imp 6574 6583
all 6584
all 6585
all 6586
all 6587
all 6588
spec 813 252 1883
spec 6589 127 6590
spec 6563 112 6591
spec 6537 17 6592
spec 6498 2498 6593
spec 6474 5 6594
spec 6446 1 6595
mp 6431 6596 1883
mp 2587 6597 1883
mp 251 6598 1883
mp 6105 6430 6599
mp 6319 6376 6600
intro 6601
= 25 747
imp 6603 89
all 6604
imp 6605 89
imp 4981 89
imp 6607 3000
imp 121 6608
spec 210 5 1883
spec 6609 576 6610
imp 3136 121
spec 325 5 1883
spec 6612 576 6613
mp 2587 6614 1883
mp 6606 6611 6615
mp 6304 6616 1883
mp 1205 6602 6617
mp 931 1883 6618
intro 6619
* 17 1720
s 6621
+ 6622 1
s 6
* 6624 127
s 6625
= 6623 6626
imp 6627 89
all 6628
imp 6629 89
* 1 6626
+ 6631 6621
= 252 6632
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
imp 6630 6637
imp 6638 89
subst 2298 5 576 1883 2353
s 2666
* 6641 127
s 6642
= 1903 6643
imp 6644 89
all 6645
imp 6646 89
* 1 6643
+ 6648 1721
= 252 6649
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
imp 6647 6654
imp 6655 89
* 2583 112
s 6657
= 7 6658
imp 6659 89
all 6660
imp 6661 89
* 1 6658
+ 6663 5
= 127 6664
imp 6665 89
all 6666
imp 6667 89
imp 6668 89
imp 6662 6669
imp 6670 89
+ 2498 1
= 6672 6658
imp 6673 89
all 6674
imp 6675 89
+ 6663 576
= 127 6677
imp 6678 89
all 6679
imp 6680 89
imp 6681 89
imp 6676 6682
imp 6683 89
+ 2583 1
* 2666 127
s 6686
= 6685 6687
imp 6688 89
all 6689
imp 6690 89
* 1 6687
+ 6692 747
= 252 6693
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 6691 6698
imp 6699 89
= 7 6687
imp 6701 89
all 6702
imp 6703 89
+ 6692 5
= 252 6705
imp 6706 89
all 6707
imp 6708 89
imp 6709 89
imp 6704 6710
imp 6711 89
= 576 1
imp 6712 6713
imp 6700 6714
* 6185 252
s 6716
= 169 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 17
= 569 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
= 7 6717
imp 6731 89
all 6732
imp 6733 89
+ 6722 5
= 569 6735
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
imp 6734 6740
imp 6741 89
imp 6742 104
imp 6730 6743
all 6744
= 169 6382
imp 6746 89
all 6747
imp 6748 89
+ 6387 17
= 576 6750
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
imp 6749 6755
imp 6756 89
imp 6395 104
imp 6757 6758
all 6759
all 6760
= 747 519
imp 6762 89
all 6763
imp 6764 89
imp 6765 89
imp 517 6766
imp 6767 89
= 747 674
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
imp 673 6773
imp 6774 89
imp 6775 104
imp 6768 6776
all 6777
all 6778
all 6779
spec 687 112 1883
spec 6780 17 6781
spec 6761 576 6782
spec 6745 569 6783
spec 6715 1 6784
* 2583 252
s 6786
= 6672 6787
imp 6788 89
all 6789
imp 6790 89
* 1 6787
+ 6792 576
= 569 6793
imp 6794 89
all 6795
imp 6796 89
imp 6797 89
imp 6791 6798
imp 6799 89
= 6685 2583
imp 6801 89
all 6802
imp 6803 89
+ 2666 1
= 6805 2666
imp 6806 89
all 6807
imp 6808 89
* 2666 569
s 6810
= 7 6811
imp 6812 89
all 6813
imp 6814 89
* 1 6811
+ 6816 5
= 576 6817
imp 6818 89
all 6819
imp 6820 89
imp 6821 89
imp 6815 6822
imp 6823 89
imp 6824 6712
imp 6809 6825
spec 6365 576 1883
spec 6826 569 6827
spec 92 2498 1883
mp 6804 6828 6829
mp 6800 6830 1883
mp 6684 6785 6831
= 169 482
imp 6833 89
all 6834
imp 6835 89
* 1 482
+ 6837 17
= 252 6838
imp 6839 89
all 6840
imp 6841 89
imp 6842 89
imp 6836 6843
imp 6844 89
subst 6845 5 576 1883 1883
mp 6671 6832 6846
subst 6656 569 1 6847 1883
subst 6639 576 5 6640 6848
mp 931 1883 6849
intro 6850
mp 6304 6620 6851
intro 6852
dne 6853
intro 6854
intro 6855
gen 6856
gen 6857
mp 5003 1883 6858
mp 6080 6859 1883
intro 6860
mp 6083 6302 6861
intro 6862
mp 6086 6259 6863
intro 6864
mp 6257 6258 6865
intro 6866
intro 6867
mp 6109 1883 1883
intro 6869
intro 6870
mp 6111 1883 6871
intro 6872
dne 6873
mp 6109 6868 6874
intro 6875
mp 6080 1883 1883
intro 6877
intro 6878
mp 6111 1883 6879
intro 6880
dne 6881
mp 6080 6876 6882
intro 6883
mp 6112 6884 1883
mp 6223 1883 6885
intro 6886
gen 6887
mp 6114 1883 6888
intro 6889
dne 6890
mp 6184 1883 6891
intro 6892
gen 6893
mp 6117 6157 6894
intro 6895
dne 6896
intro 6897
mp 736 1883 1883
intro 6899
intro 6900
mp 835 1883 6901
intro 6902
dne 6903
mp 736 6898 6904
intro 6905
mp 833 1883 1883
intro 6907
intro 6908
mp 835 1883 6909
intro 6910
dne 6911
mp 833 6906 6912
intro 6913
mp 836 1883 1883
intro 6915
intro 6916
mp 838 1883 6917
intro 6918
dne 6919
mp 836 6914 6920
intro 6921
mp 838 1883 5681
intro 6923
dne 6924
mp 232 6922 6925
intro 6926
mp 839 6927 1883
mp 6092 1883 6928
intro 6929
gen 6930
mp 841 1883 6931
intro 6932
dne 6933
mp 6065 1883 6934
intro 6935
gen 6936
mp 844 1883 6937
intro 6938
dne 6939
intro 6940
gen 6941
gen 6942
gen 6943
mp 888 6038 6944
intro 6945
* 356 576
s 6947
= 7 6948
imp 6949 89
all 6950
imp 6951 89
* 1 6948
+ 6953 5
= 747 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6952 6959
imp 6960 89
imp 6961 89
all 6962
imp 789 89
all 6964
imp 6965 89
= 1720 244
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
imp 242 6971
imp 6972 89
imp 6973 89
all 6974
imp 6975 89
all 6976
spec 393 569 1883
spec 6977 252 6978
spec 6966 5 6979
= 169 6948
imp 6981 89
all 6982
imp 6983 89
+ 6953 17
= 747 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6984 6990
imp 6991 89
* 618 747
s 6993
= 7 6994
imp 6995 89
all 6996
imp 6997 89
* 1 6994
+ 6999 5
= 780 7000
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
imp 6998 7005
imp 7006 89
* 618 569
s 7008
= 169 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 17
= 576 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
= 7 7009
imp 7023 89
all 7024
imp 7025 89
+ 7014 5
= 576 7027
imp 7028 89
all 7029
imp 7030 89
imp 7031 89
imp 7026 7032
imp 7033 89
imp 7034 104
imp 7022 7035
* 620 576
s 7037
= 169 7038
imp 7039 89
all 7040
imp 7041 89
* 1 7038
+ 7043 17
= 747 7044
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 7042 7049
imp 7050 89
= 7 7038
imp 7052 89
all 7053
imp 7054 89
+ 7043 5
= 747 7056
imp 7057 89
all 7058
imp 7059 89
imp 7060 89
imp 7055 7061
imp 7062 89
imp 7063 104
imp 7051 7064
all 7065
* 356 747
s 7067
= 169 7068
imp 7069 89
all 7070
imp 7071 89
* 1 7068
+ 7073 17
= 780 7074
imp 7075 89
all 7076
imp 7077 89
imp 7078 89
imp 7072 7079
imp 7080 89
= 7 7068
imp 7082 89
all 7083
imp 7084 89
+ 7073 5
= 780 7086
imp 7087 89
all 7088
imp 7089 89
imp 7090 89
imp 7085 7091
imp 7092 89
imp 7093 104
imp 7081 7094
all 7095
all 7096
= 1720 519
imp 7098 89
all 7099
imp 7100 89
imp 7101 89
imp 517 7102
imp 7103 89
= 1720 674
imp 7105 89
all 7106
imp 7107 89
imp 7108 89
imp 673 7109
imp 7110 89
imp 7111 104
imp 7104 7112
all 7113
all 7114
all 7115
spec 687 252 1883
spec 7116 127 7117
spec 7097 17 7118
spec 7066 1 7119
spec 7036 5 7120
= 619 252
imp 7122 89
all 7123
imp 7124 89
imp 7007 7034
imp 7125 7126
imp 740 6467
all 7128
spec 7129 17 1883
spec 7127 1 7130
mp 3038 7131 1883
mp 6961 7132 1883
mp 5402 7121 7133
mp 5569 7134 1883
subst 7007 1 5 7135 1883
mp 6992 1883 7136
intro 7137
gen 7138
mp 6963 6980 7139
intro 7140
dne 7141
intro 7142
intro 7143
intro 7144
gen 7145
gen 7146
gen 7147
gen 7148
gen 7149
gen 7150
gen 7151
mp 814 6946 7152
intro 7153
imp 421 341
imp 302 7155
all 7156
+ 252 17
+ 7158 1
= 7159 5
imp 7160 89
all 7161
imp 7162 89
imp 7163 89
imp 7157 7164
imp 7165 89
imp 7166 89
imp 302 7167
imp 7168 89
imp 7169 89
all 7170
+ 569 112
+ 7172 1
= 7173 5
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 344 7178
imp 7179 89
imp 7180 89
imp 302 7181
imp 7182 89
imp 7183 89
all 7184
imp 7185 89
spec 354 113 1883
spec 7186 5 7187
imp 789 251
imp 1066 7189
all 7190
all 7191
imp 7192 89
imp 1136 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 756 707
imp 740 7202
all 7203
all 7204
imp 7205 89
all 7206
imp 2789 341
imp 302 7208
all 7209
imp 789 707
imp 1066 7211
all 7212
all 7213
imp 7214 89
all 7215
imp 7216 89
imp 1979 7217
imp 7210 7218
imp 302 7219
imp 6466 707
imp 568 7221
all 7222
all 7223
imp 7224 89
all 7225
imp 7226 89
imp 2006 7227
imp 344 7228
imp 302 7229
all 7230
= 1306 578
imp 7232 89
all 7233
imp 7234 89
imp 7235 89
imp 575 7236
imp 7237 89
imp 7238 707
imp 568 7239
all 7240
all 7241
imp 7242 89
all 7243
imp 7244 89
imp 2052 7245
imp 344 7246
imp 302 7247
all 7248
all 7249
spec 720 127 1883
spec 7250 112 7251
spec 7231 17 7252
spec 7220 1 7253
mp 302 7254 1883
mp 7157 7255 1883
= 1285 7158
imp 7257 89
all 7258
imp 7259 89
= 1341 7172
imp 7261 89
all 7262
imp 7263 89
imp 7177 1979
imp 7264 7265
spec 2145 4681 2146
spec 7266 1 7267
= 4681 4681
spec 7258 5 1883
refl 4681
law 7271
mp 7269 7270 7272
intro 7273
mp 7260 7268 7274
mp 7163 7275 1883
mp 1941 7256 7276
imp 6466 251
imp 1205 7278
all 7279
all 7280
imp 7281 89
imp 2439 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
* 620 112
s 7291
= 619 7292
imp 7293 89
all 7294
imp 7295 89
* 1 7292
+ 7297 127
= 5 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7296 7303
imp 7304 89
= 127 6098
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 6096 7310
imp 7311 89
= 112 6098
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 6096 7317
imp 7318 89
imp 7312 7319
imp 1066 7320
all 7321
all 7322
imp 7323 89
imp 7305 7324
imp 7325 89
imp 7326 89
all 7327
imp 2789 473
imp 302 7329
all 7330
= 8 569
imp 7332 89
all 7333
imp 7334 89
imp 7335 554
imp 302 7336
all 7337
* 846 127
s 7339
= 169 7340
imp 7341 89
all 7342
imp 7343 89
* 1 7340
+ 7345 17
= 5 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 89
imp 7344 7351
imp 7352 89
= 252 578
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 575 7358
imp 7359 89
imp 7360 592
imp 1205 7361
all 7362
all 7363
imp 7364 89
imp 7353 7365
imp 7366 89
imp 7367 89
all 7368
imp 7369 89
imp 337 7370
imp 7338 7371
imp 550 7372
imp 337 425
imp 302 7374
all 7375
= 5 5562
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
imp 5561 7381
imp 7382 89
= 569 749
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 746 7388
imp 7389 89
= 112 749
imp 7391 89
all 7392
imp 7393 89
imp 7394 89
imp 746 7395
imp 7396 89
imp 7390 7397
imp 568 7398
all 7399
all 7400
imp 7401 89
imp 7383 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 421 7407
imp 7376 7408
imp 417 7409
all 7410
spec 608 1 1883
spec 607 5 7412
spec 7411 112 7413
spec 7373 17 7414
mp 298 7415 1883
mp 7331 7416 1883
= 7173 17
imp 7418 89
all 7419
imp 7420 89
= 113 7172
imp 7422 89
all 7423
imp 7424 89
+ 576 127
= 128 7426
imp 7427 89
all 7428
imp 7429 89
+ 7426 1
= 7431 5
imp 7432 89
all 7433
imp 7434 89
imp 7435 692
imp 7430 7436
spec 5860 7158 5861
spec 7437 5 7438
+ 17 252
= 7440 7158
spec 7423 252 1883
spec 4629 252 4630
mp 7441 7442 7443
intro 7444
mp 7425 7439 7445
mp 7421 7446 1883
mp 117 7417 7447
imp 6489 251
imp 2540 7449
all 7450
all 7451
imp 7452 89
imp 3184 7453
imp 7454 89
imp 7455 89
all 7456
imp 7457 89
imp 7458 89
all 7459
imp 7460 89
spec 7459 1 1883
imp 789 7319
imp 1066 7463
all 7464
all 7465
imp 7466 89
imp 7305 7467
imp 7468 89
spec 7285 17 1883
mp 7305 1883 1883
= 252 6388
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 6386 7476
imp 7477 89
= 127 6388
imp 7479 89
all 7480
imp 7481 89
imp 7482 89
imp 6386 7483
imp 7484 89
imp 7478 7485
imp 5448 7486
= 252 749
imp 7488 89
all 7489
imp 7490 89
imp 7491 89
imp 746 7492
imp 7493 89
imp 7390 7494
imp 2540 7495
all 7496
spec 7497 5 1883
spec 7487 1 7498
mp 1066 7499 1883
* 356 780
s 7501
= 7 7502
imp 7503 89
all 7504
imp 7505 89
* 1 7502
+ 7507 5
= 1720 7508
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
imp 7506 7513
imp 7514 89
imp 7515 7478
imp 5448 7516
imp 6489 7390
imp 2540 7518
all 7519
spec 7520 5 1883
spec 7517 1 7521
mp 1066 7522 1883
mp 789 7523 1883
mp 7312 7500 7524
intro 7525
intro 7526
gen 7527
gen 7528
mp 7466 7471 7529
intro 7530
mp 7469 7470 7531
intro 7532
mp 7287 7462 7533
intro 7534
intro 7535
mp 7323 1883 1883
intro 7537
intro 7538
mp 7325 1883 7539
intro 7540
dne 7541
mp 7323 7536 7542
intro 7543
intro 7471
intro 7545
mp 7325 1883 7546
intro 7547
dne 7548
mp 7305 7544 7549
intro 7550
mp 7326 7551 1883
mp 7461 1883 7552
intro 7553
gen 7554
mp 7328 7448 7555
intro 7556
dne 7557
mp 7290 1883 7558
intro 7559
gen 7560
mp 7207 7277 7561
intro 7562
dne 7563
intro 7564
mp 7163 1883 1883
intro 7566
intro 7567
mp 7165 1883 7568
intro 7569
dne 7570
mp 7163 7565 7571
intro 7572
mp 7157 1883 1883
intro 7574
intro 7575
mp 7165 1883 7576
intro 7577
dne 7578
mp 7157 7573 7579
intro 7580
mp 7166 1883 1883
intro 7582
intro 7583
mp 7168 1883 7584
intro 7585
dne 7586
mp 7166 7581 7587
intro 7588
mp 302 1883 1883
intro 7590
intro 7591
mp 7168 1883 7592
intro 7593
dne 7594
mp 302 7589 7595
intro 7596
mp 7169 7597 1883
mp 7201 1883 7598
intro 7599
gen 7600
mp 7171 7188 7601
intro 7602
dne 7603
gen 7604
gen 7605
gen 7606
gen 7607
mp 773 7154 7608
intro 7609
imp 756 7319
imp 2485 7611
all 7612
all 7613
imp 7614 89
all 7615
imp 7616 89
imp 337 7617
all 7618
spec 7618 5 1883
mp 2153 7620 2285
intro 7621
= 169 618
imp 7623 89
all 7624
imp 7625 89
imp 7626 7611
all 7627
all 7628
imp 7629 89
all 7630
imp 7631 89
imp 480 7632
imp 7618 7633
all 7634
= 2 17
imp 7636 89
all 7637
imp 7638 89
imp 236 708
all 7640
all 7641
imp 7642 89
all 7643
imp 7644 89
imp 7639 7645
ind 7618
= 0 244
imp 7648 89
all 7649
imp 7650 89
imp 7651 89
imp 242 7652
imp 7653 89
imp 6105 7654
imp 236 7655
all 7656
all 7657
spec 7643 0 1883
= 722 0
imp 7660 89
all 7661
imp 7662 89
imp 97 3000
imp 7663 7664
spec 3368 0 3369
spec 7665 5 7666
mp 236 7667 1883
mp 7639 7668 3385
mp 3358 3359 7669
intro 7670
dne 7671
intro 7672
intro 7673
gen 7674
gen 7675
mp 7658 7659 7676
intro 7677
intro 7678
mp 7646 7647 7679
mp 337 1883 1883
= 169 620
imp 7682 89
all 7683
imp 7684 89
imp 789 592
imp 7685 7686
all 7687
all 7688
imp 7689 89
all 7690
imp 7691 89
imp 6395 89
all 7693
imp 756 89
all 7695
imp 7696 89
= 780 244
imp 7698 89
all 7699
imp 7700 89
imp 7701 89
imp 242 7702
imp 7703 89
imp 7704 89
all 7705
imp 7706 89
all 7707
spec 393 252 1883
spec 7708 127 7709
spec 7697 5 7710
imp 6466 7397
imp 850 7712
all 7713
all 7714
imp 7715 89
all 7716
imp 7717 89
* 618 252
s 7719
= 169 7720
imp 7721 89
all 7722
imp 7723 89
* 1 7720
+ 7725 17
= 5 7726
imp 7727 89
all 7728
imp 7729 89
imp 7730 89
imp 7724 7731
imp 7732 89
imp 7494 7397
imp 740 7734
all 7735
all 7736
imp 7737 89
imp 7733 7738
imp 7739 89
imp 7740 89
all 7741
= 59 569
imp 7743 89
all 7744
imp 7745 89
imp 2789 7746
imp 302 7747
all 7748
* 620 569
s 7750
= 169 7751
imp 7752 89
all 7753
imp 7754 89
* 1 7751
+ 7756 17
= 5 7757
imp 7758 89
all 7759
imp 7760 89
imp 7761 89
imp 7755 7762
imp 7763 89
= 569 782
imp 7765 89
all 7766
imp 7767 89
imp 7768 89
imp 779 7769
imp 7770 89
= 112 782
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
imp 779 7776
imp 7777 89
imp 7771 7778
imp 1066 7779
all 7780
all 7781
imp 7782 89
imp 7764 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 2789 7788
imp 7749 7789
imp 1266 7790
= 289 569
imp 7792 89
all 7793
imp 7794 89
= 59 576
imp 7796 89
all 7797
imp 7798 89
imp 337 7799
imp 302 7800
all 7801
= 5 6985
imp 7803 89
all 7804
imp 7805 89
imp 7806 89
imp 6984 7807
imp 7808 89
= 576 6459
imp 7810 89
all 7811
imp 7812 89
imp 7813 89
imp 6457 7814
imp 7815 89
= 112 6459
imp 7817 89
all 7818
imp 7819 89
imp 7820 89
imp 6457 7821
imp 7822 89
imp 7816 7823
imp 568 7824
all 7825
all 7826
imp 7827 89
imp 7809 7828
imp 7829 89
imp 7830 89
all 7831
imp 7832 89
imp 7335 7833
imp 7802 7834
imp 7795 7835
all 7836
= 747 578
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
imp 575 7842
imp 7843 89
imp 7844 592
imp 568 7845
all 7846
all 7847
imp 7848 89
imp 564 7849
imp 7850 89
imp 7851 89
all 7852
imp 7853 89
imp 337 7854
imp 557 7855
imp 550 7856
all 7857
all 7858
spec 608 5 1883
spec 7859 112 7860
spec 7837 17 7861
spec 7791 1 7862
mp 417 7863 1883
= 8 576
imp 7865 89
all 7866
imp 7867 89
imp 7868 7746
imp 302 7869
spec 7870 1 1883
mp 302 7871 1883
= 128 569
imp 7873 89
all 7874
imp 7875 89
= 25 252
imp 7877 89
all 7878
imp 7879 89
imp 1941 108
imp 7880 7881
spec 125 1 1883
spec 124 112 7883
spec 7882 252 7884
mp 421 7885 1883
mp 7876 7886 1883
mp 7335 7872 7887
intro 7888
intro 7889
gen 7890
mp 428 7864 7891
= 1502 127
imp 7893 89
all 7894
imp 7895 89
imp 2052 108
imp 6606 7897
spec 124 569 7883
spec 7898 112 7899
* 618 576
s 7901
= 7 7902
imp 7903 89
all 7904
imp 7905 89
* 1 7902
+ 7907 5
= 747 7908
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
imp 7906 7913
imp 7914 89
= 8 747
imp 7916 89
all 7917
imp 7918 89
imp 7915 7919
= 8 780
imp 7921 89
all 7922
imp 7923 89
imp 789 7924
all 7925
= 8 1720
imp 7927 89
all 7928
imp 7929 89
imp 6973 7930
all 7931
all 7932
spec 613 569 1883
spec 7933 252 7934
spec 7926 17 7935
spec 7920 1 7936
mp 6395 7937 1883
mp 7868 7900 7938
mp 7896 7939 1883
mp 421 7892 7940
imp 6489 7778
imp 2502 7942
all 7943
all 7944
imp 7945 89
all 7946
imp 7947 89
spec 7946 1 1883
= 5 252
imp 7950 89
= 722 576
imp 7952 89
all 7953
imp 7954 89
= 569 7086
imp 7956 89
all 7957
imp 7958 89
imp 7959 89
imp 7085 7960
imp 7961 89
= 127 7086
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
imp 7085 7967
imp 7968 89
imp 7962 7969
imp 7955 7970
= 252 6459
imp 7972 89
all 7973
imp 7974 89
imp 7975 89
imp 6457 7976
imp 7977 89
imp 7816 7978
imp 1205 7979
all 7980
spec 7981 5 1883
spec 7971 1 7982
mp 740 7983 1883
* 356 1720
s 7985
= 7 7986
imp 7987 89
all 7988
imp 7989 89
* 1 7986
+ 7991 5
= 1306 7992
imp 7993 89
all 7994
imp 7995 89
imp 7996 89
imp 7990 7997
imp 7998 89
imp 7999 7962
imp 7955 8000
imp 6513 7816
imp 1205 8002
all 8003
spec 8004 5 1883
spec 8001 1 8005
mp 740 8006 1883
mp 6466 8007 1883
mp 7494 7984 8008
intro 8009
= 25 569
imp 8011 89
all 8012
imp 8013 89
spec 6609 252 6610
spec 6612 252 6613
mp 850 8016 1883
mp 8014 8015 8017
mp 7951 8018 1883
mp 740 8010 8019
mp 7397 1883 8020
intro 8021
* 6 747
s 8023
= 169 8024
imp 8025 89
all 8026
imp 8027 89
* 1 8024
+ 8029 17
= 127 8030
imp 8031 89
all 8032
imp 8033 89
imp 8034 89
imp 8028 8035
imp 8036 89
subst 2298 5 252 1883 2353
* 846 780
s 8039
= 7 8040
imp 8041 89
all 8042
imp 8043 89
* 1 8040
+ 8045 5
= 1720 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8044 8051
imp 8052 89
* 2498 747
s 8054
= 7 8055
imp 8056 89
all 8057
imp 8058 89
* 1 8055
+ 8060 5
= 127 8061
imp 8062 89
all 8063
imp 8064 89
imp 8065 89
imp 8059 8066
imp 8067 89
= 619 8040
imp 8069 89
all 8070
imp 8071 89
+ 8045 127
= 1720 8073
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
imp 8072 8078
imp 8079 89
* 2498 1720
s 8081
= 2427 8082
imp 8083 89
all 8084
imp 8085 89
* 1 8082
+ 8087 252
= 1306 8088
imp 8089 89
all 8090
imp 8091 89
imp 8092 89
imp 8086 8093
imp 8094 89
= 7 8082
imp 8096 89
all 8097
imp 8098 89
+ 8087 5
= 1306 8100
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
imp 8099 8105
imp 8106 89
imp 8107 5135
imp 8095 8108
* 2583 1306
s 8110
= 169 8111
imp 8112 89
all 8113
imp 8114 89
* 1 8111
+ 8116 17
= 1467 8117
imp 8118 89
all 8119
imp 8120 89
imp 8121 89
imp 8115 8122
imp 8123 89
= 7 8111
imp 8125 89
all 8126
imp 8127 89
+ 8116 5
= 1467 8129
imp 8130 89
all 8131
imp 8132 89
imp 8133 89
imp 8128 8134
imp 8135 89
imp 8136 104
imp 8124 8137
all 8138
* 356 1467
s 8140
= 169 8141
imp 8142 89
all 8143
imp 8144 89
* 1 8141
+ 8146 17
= 1576 8147
imp 8148 89
all 8149
imp 8150 89
imp 8151 89
imp 8145 8152
imp 8153 89
= 7 8141
imp 8155 89
all 8156
imp 8157 89
+ 8146 5
= 1576 8159
imp 8160 89
all 8161
imp 8162 89
imp 8163 89
imp 8158 8164
imp 8165 89
imp 8166 104
imp 8154 8167
all 8168
all 8169
= 1684 519
imp 8171 89
all 8172
imp 8173 89
imp 8174 89
imp 517 8175
imp 8176 89
= 1684 674
imp 8178 89
all 8179
imp 8180 89
imp 8181 89
imp 673 8182
imp 8183 89
imp 8184 104
imp 8177 8185
all 8186
all 8187
all 8188
spec 687 780 1883
spec 8189 747 8190
spec 8170 252 8191
spec 8139 112 8192
spec 8109 1 8193
mp 8080 8194 1883
mp 8053 8195 1883
subst 8068 112 1 8196 1883
intro 8197
* 6 1720
s 8199
= 169 8200
imp 8201 89
all 8202
imp 8203 89
* 1 8200
+ 8205 17
= 1306 8206
imp 8207 89
all 8208
imp 8209 89
imp 8210 89
imp 8204 8211
imp 8212 89
= 1 569
refl 252
law 8215
subst 8214 252 5 8038 8216
subst 8213 5 252 8217 1883
mp 8053 8198 8218
subst 8037 252 5 8038 8219
mp 7397 1883 8220
intro 8221
mp 7951 8022 8222
intro 8223
dne 8224
intro 8225
intro 8226
gen 8227
gen 8228
mp 7715 7949 8229
intro 8230
intro 8231
mp 7737 1883 1883
intro 8233
intro 8234
mp 7739 1883 8235
intro 8236
dne 8237
mp 7737 8232 8238
intro 8239
mp 7733 1883 1883
intro 8241
intro 8242
mp 7739 1883 8243
intro 8244
dne 8245
mp 7733 8240 8246
intro 8247
mp 7740 8248 1883
mp 7948 1883 8249
intro 8250
gen 8251
mp 7742 7941 8252
intro 8253
dne 8254
mp 7718 1883 8255
intro 8256
gen 8257
mp 7694 7711 8258
intro 8259
dne 8260
mp 7692 1883 8261
intro 8262
gen 8263
mp 7616 7681 8264
intro 8265
dne 8266
intro 8267
= 25 168
imp 8269 89
all 8270
imp 8271 89
imp 186 108
imp 8272 8273
spec 124 193 7883
spec 8274 17 8275
spec 102 1 1883
mp 102 8276 8277
mp 480 8278 1883
mp 337 8268 8279
intro 8280
intro 8281
gen 8282
mp 7635 7680 8283
mp 7619 7622 8284
intro 8285
intro 8286
intro 8287
gen 8288
gen 8289
gen 8290
gen 8291
mp 721 7610 8292
intro 8293
+ 527 5
= 8295 252
imp 8296 89
all 8297
imp 8298 89
imp 8299 89
imp 673 8300
imp 8301 89
+ 527 17
= 8303 252
imp 8304 89
all 8305
imp 8306 89
imp 8307 89
imp 517 8308
imp 8309 89
= 722 7720
imp 8311 89
all 8312
imp 8313 89
* 7720 1
+ 8315 112
= 8316 569
imp 8317 89
all 8318
imp 8319 89
imp 8320 89
imp 8314 8321
imp 8322 89
= 7 7720
imp 8324 89
all 8325
imp 8326 89
+ 8315 5
= 8328 569
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
imp 8327 8333
imp 8334 89
imp 8335 4981
imp 8323 8336
* 7751 1
+ 8338 17
= 8339 576
imp 8340 89
all 8341
imp 8342 89
imp 8343 89
imp 7755 8344
imp 8345 89
= 7 7751
imp 8347 89
all 8348
imp 8349 89
+ 8338 5
= 8351 576
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
imp 8350 8356
imp 8357 89
imp 8358 104
imp 8346 8359
all 8360
= 644 747
imp 8362 89
all 8363
imp 8364 89
imp 8365 89
imp 643 8366
imp 8367 89
= 362 747
imp 8369 89
all 8370
imp 8371 89
imp 8372 89
imp 360 8373
imp 8374 89
imp 8375 104
imp 8368 8376
all 8377
all 8378
spec 663 127 1883
spec 8379 237 8380
spec 8361 5 8381
spec 8337 1 8382
+ 7725 5
= 569 8384
imp 8385 89
all 8386
imp 8387 89
imp 8388 89
imp 8327 8389
imp 8390 89
imp 8391 8335
* 571 1
+ 8393 5
= 8394 576
imp 8395 89
all 8396
imp 8397 89
imp 8398 89
imp 575 8399
imp 8400 89
imp 585 8401
all 8402
= 747 244
imp 8404 89
all 8405
imp 8406 89
imp 8407 89
imp 242 8408
imp 8409 89
= 376 747
imp 8411 89
all 8412
imp 8413 89
imp 8414 89
imp 242 8415
imp 8416 89
imp 8410 8417
all 8418
all 8419
spec 668 127 1883
spec 8420 112 8421
spec 8403 17 8422
spec 8392 5 8423
mp 526 8424 1883
mp 8310 8383 8425
spec 8392 1 8423
mp 681 8427 1883
mp 8302 8426 8428
intro 8429
intro 8430
gen 8431
gen 8432
gen 8433
gen 8434
gen 8435
mp 688 8294 8436
intro 8437
mp 242 1883 1883
intro 8439
intro 8440
mp 250 1883 8441
intro 8442
dne 8443
mp 242 1883 8444
mp 248 1883 1883
intro 8446
intro 8447
mp 250 1883 8448
intro 8449
dne 8450
spec 8305 1 1883
* 485 5
+ 8453 17
= 8454 1
= 1 252
refl 127
law 8457
subst 8456 127 244 1883 8458
= 8454 42
= 527 518
spec 66 238 1883
spec 8461 1 8462
refl 376
law 8464
subst 8460 375 243 8463 8465
subst 8455 244 127 8459 8466
mp 377 8452 8467
intro 8468
mp 8307 1883 8469
intro 8470
gen 8471
mp 247 8451 8472
intro 8473
dne 8474
mp 380 8445 8475
intro 8476
intro 8477
gen 8478
gen 8479
gen 8480
gen 8481
mp 669 8438 8482
intro 8483
imp 630 89
all 8485
+ 625 17
= 626 8487
+ 1 127
= 8489 4628
= 127 112
imp 8490 8491
= 4607 13
= 252 5
imp 8493 8494
all 8495
spec 46 112 1883
spec 8496 17 8497
spec 8492 625 8498
+ 5259 127
= 8500 1
= 569 1
* 620 1
+ 8503 112
+ 5259 112
= 8504 8505
imp 337 4981
imp 121 8507
spec 214 5 1883
spec 8508 1 8509
= 722 620
imp 8511 89
all 8512
imp 8513 89
= 619 846
imp 8515 89
all 8516
imp 8517 89
+ 1086 112
= 8519 569
+ 8503 127
= 8521 569
imp 8522 204
imp 8520 8523
imp 8518 8524
= 2427 2498
imp 8526 89
all 8527
imp 8528 89
+ 1209 127
= 8530 576
* 846 1
+ 8532 252
= 8533 576
imp 8534 204
imp 8531 8535
imp 8529 8536
all 8537
= 3172 2583
imp 8539 89
all 8540
imp 8541 89
+ 2544 252
= 8543 747
* 2498 1
+ 8545 17
= 8546 747
imp 8547 204
imp 8544 8548
imp 8542 8549
all 8550
all 8551
= 619 2666
imp 8553 89
all 8554
imp 8555 89
+ 2626 112
= 8557 780
* 2583 1
+ 8559 17
= 8560 780
imp 8561 204
imp 8558 8562
imp 8556 8563
all 8564
all 8565
all 8566
= 626 1720
= 629 1720
imp 8569 204
imp 8568 8570
imp 624 8571
all 8572
all 8573
all 8574
all 8575
spec 638 252 1883
spec 8576 127 8577
spec 8567 17 8578
spec 8552 112 8579
spec 8538 1 8580
spec 8525 5 8581
mp 8514 8582 1883
mp 630 8583 1883
mp 627 8584 1883
mp 108 8510 8585
= 2427 846
imp 8587 89
all 8588
imp 8589 89
= 8500 569
= 8504 569
imp 8592 337
imp 8591 8593
imp 8590 8594
= 3172 2498
imp 8596 89
all 8597
imp 8598 89
+ 1209 252
= 8600 576
+ 8532 127
= 8602 576
imp 8603 204
imp 8601 8604
imp 8599 8605
all 8606
= 6672 2583
imp 8608 89
all 8609
imp 8610 89
+ 2544 569
= 8612 747
imp 8613 8548
imp 8611 8614
all 8615
all 8616
spec 8567 112 8578
spec 8617 17 8618
spec 8607 5 8619
spec 8595 1 8620
mp 624 8621 1883
mp 627 8622 1883
mp 630 8623 1883
mp 204 8586 8624
subst 2298 5 1 8625 2353
subst 3610 1 5 8626 3612
refl 8487
law 8628
subst 8506 5 1 8627 8629
= 1 8519
refl 629
law 8632
subst 8631 629 252 1883 8633
subst 8502 629 8487 8630 8634
subst 8501 252 8487 8635 1883
mp 8488 8499 8636
mp 5134 1883 8637
intro 8638
gen 8639
mp 8486 1883 8640
intro 8641
dne 8642
mp 37 1883 8643
intro 8644
gen 8645
mp 647 1883 8646
intro 8647
dne 8648
intro 8649
mp 655 1883 1883
intro 8651
intro 8652
mp 657 1883 8653
intro 8654
dne 8655
mp 655 8650 8656
intro 8657
mp 360 1883 1883
intro 8659
intro 8660
mp 657 1883 8661
intro 8662
dne 8663
mp 360 8658 8664
intro 8665
mp 658 8666 1883
intro 8667
mp 648 1883 1883
intro 8669
intro 8670
mp 650 1883 8671
intro 8672
dne 8673
mp 648 8668 8674
intro 8675
mp 643 1883 1883
intro 8677
intro 8678
mp 650 1883 8679
intro 8680
dne 8681
mp 643 8676 8682
intro 8683
mp 651 8684 1883
intro 8685
intro 8686
gen 8687
gen 8688
gen 8689
gen 8690
mp 664 8484 8691
intro 8692
s 8500
+ 8694 1
= 8695 8500
imp 8696 89
all 8697
imp 8698 89
spec 181 626 1883
+ 8519 1
= 8701 8500
imp 8702 89
all 8703
imp 8704 89
= 8695 8519
imp 8706 89
all 8707
imp 8708 89
+ 5607 252
s 8710
+ 8711 1
* 846 17
+ 8713 127
= 8712 8714
imp 8715 89
all 8716
imp 8717 89
+ 8714 1
= 8719 5
imp 8720 89
all 8721
imp 8722 89
= 8712 5
imp 8724 89
all 8725
imp 8726 89
imp 8723 8727
imp 8718 8728
* 2498 127
+ 8730 569
s 8731
+ 8732 1
= 8733 17
imp 8734 89
all 8735
imp 8736 89
= 8733 5
imp 8738 89
all 8739
imp 8740 89
imp 108 8741
imp 8737 8742
all 8743
s 626
spec 125 8745 1883
spec 8744 629 8746
spec 8729 626 8747
+ 5259 620
+ 8749 1
= 8750 8519
imp 8751 89
all 8752
imp 8753 89
= 8695 8749
imp 8755 89
all 8756
imp 8757 89
+ 5607 846
= 8712 8759
imp 8760 89
all 8761
imp 8762 89
+ 8759 1
= 8764 5
imp 8765 89
all 8766
imp 8767 89
imp 8768 8727
imp 8763 8769
+ 625 618
spec 8744 8771 8746
spec 8770 629 8772
+ 5259 618
+ 8774 1
= 8775 8749
imp 8776 89
all 8777
imp 8778 89
= 8695 8774
imp 8780 89
all 8781
imp 8782 89
+ 5607 620
= 8712 8784
imp 8785 89
all 8786
imp 8787 89
+ 8784 1
= 8789 5
imp 8790 89
all 8791
imp 8792 89
imp 8793 8727
imp 8788 8794
+ 625 356
spec 8744 8796 8746
spec 8795 8771 8797
= 8745 8796
= 8694 1
imp 8800 8727
spec 110 8745 1883
spec 8801 8796 8802
= 1 8774
addS 625 112
law 8805
refl 8796
law 8807
subst 8804 8796 8745 8806 8808
mp 8799 8803 8809
mp 8783 8798 8810
+ 5259 1
= 8812 5259
imp 8813 89
all 8814
imp 8815 89
+ 5607 1
= 8817 5607
imp 8818 89
all 8819
imp 8820 89
+ 5607 5
= 8789 8822
imp 8823 89
all 8824
imp 8825 89
imp 3154 8826
imp 8821 8827
+ 8730 1
= 8829 8730
imp 8830 89
all 8831
imp 8832 89
+ 8730 17
+ 8834 1
+ 8730 5
= 8835 8836
imp 8837 89
all 8838
imp 8839 89
imp 108 8840
imp 8833 8841
all 8842
+ 6786 1
= 8844 112
imp 8845 89
all 8846
imp 8847 89
+ 6786 17
+ 8849 1
= 8850 135
imp 8851 89
all 8852
imp 8853 89
imp 108 8854
imp 8848 8855
all 8856
all 8857
spec 144 625 1883
spec 8858 625 8859
spec 8843 356 8860
spec 8828 618 8861
spec 92 625 1883
mp 8816 8862 8863
mp 624 8864 1883
mp 8779 8811 8865
mp 8758 8773 8866
+ 1086 1
= 8868 8519
imp 8869 89
all 8870
imp 8871 89
= 8750 1086
imp 8873 89
all 8874
imp 8875 89
= 8764 8713
imp 8877 89
all 8878
imp 8879 89
+ 8713 1
= 8881 5
imp 8882 89
all 8883
imp 8884 89
imp 8885 8768
imp 8880 8886
+ 8730 2498
+ 8888 1
= 8889 17
imp 8890 89
all 8891
imp 8892 89
= 8889 5
imp 8894 89
all 8895
imp 8896 89
imp 108 8897
imp 8893 8898
all 8899
spec 125 8771 1883
spec 8900 628 8901
spec 8887 629 8902
* 620 168
+ 8904 1
= 8905 1086
imp 8906 89
all 8907
imp 8908 89
= 8750 8904
imp 8910 89
all 8911
imp 8912 89
* 846 356
= 8764 8914
imp 8915 89
all 8916
imp 8917 89
+ 8914 1
= 8919 5
imp 8920 89
all 8921
imp 8922 89
imp 8923 8768
imp 8918 8924
* 618 6
spec 8900 8926 8901
spec 8925 628 8927
= 8771 8926
= 8749 1
imp 8930 8768
spec 110 8771 1883
spec 8931 8926 8932
= 1 8904
mulS 618 5
law 8935
refl 8926
law 8937
subst 8934 8926 8771 8936 8938
mp 8929 8933 8939
mp 8913 8928 8940
= 8919 1209
imp 8942 89
all 8943
imp 8944 89
imp 3000 8945
imp 5606 8946
= 6672 2498
imp 8948 89
all 8949
imp 8950 89
* 2498 17
+ 8952 1
= 8953 2544
imp 8954 89
all 8955
imp 8956 89
imp 108 8957
imp 8951 8958
all 8959
= 6685 112
imp 8961 89
all 8962
imp 8963 89
* 2583 17
+ 8965 1
= 8966 148
imp 8967 89
all 8968
imp 8969 89
imp 108 8970
imp 8964 8971
all 8972
all 8973
spec 157 618 1883
spec 8974 618 8975
spec 8960 6 8976
spec 8947 1 8977
mp 5602 8978 5640
mp 186 8979 1883
mp 8909 8941 8980
mp 8876 8903 8981
= 629 629
spec 8870 17 1883
mp 8983 8984 8633
intro 8985
mp 8872 8982 8986
mp 8754 8867 8987
mp 8709 8748 8988
= 629 626
= 8519 1
imp 8991 8723
spec 110 629 1883
spec 8992 626 8993
= 1 8500
refl 626
law 8996
subst 8995 626 252 1883 8997
subst 8991 252 626 8998 1883
mp 8990 8994 8999
mp 8705 8989 9000
mp 8699 8700 9001
intro 9002
mp 186 9003 5936
intro 9004
dne 9005
intro 9006
intro 9007
intro 9008
gen 9009
gen 9010
gen 9011
gen 9012
gen 9013
gen 9014
mp 639 8693 9015
intro 9016
imp 3610 89
spec 210 1 1883
spec 209 5 9019
imp 345 337
spec 206 5 1883
spec 9021 1 9022
mp 200 9023 1883
mp 204 9020 9024
imp 4981 121
spec 110 5 1883
spec 9026 1 9027
subst 3610 1 5 1883 3612
mp 104 9028 9029
mp 108 1883 9030
intro 9031
mp 9018 9025 9032
intro 9033
gen 9034
gen 9035
mp 617 9017 9036
intro 9037
+ 5 243
= 9039 127
spec 7878 243 1883
* 5 485
+ 17 9042
= 9043 1
= 25 42
spec 15 5 1883
spec 9045 243 9046
subst 9044 244 127 8459 9047
mp 9040 9041 9048
intro 9049
mp 7880 1883 9050
intro 9051
gen 9052
mp 247 8451 9053
intro 9054
dne 9055
intro 9056
gen 9057
gen 9058
gen 9059
gen 9060
mp 614 9038 9061
intro 9062
* 6 252
s 9064
* 9065 1
* 7720 17
s 9067
= 9066 9068
imp 9069 89
all 9070
imp 9071 89
imp 950 9072
all 9073
imp 9074 89
all 9075
imp 204 425
imp 302 9077
all 9078
* 6 569
s 9080
* 9081 1
* 6382 17
s 9083
= 9082 9084
imp 9085 89
all 9086
imp 9087 89
imp 480 9088
all 9089
imp 9090 89
all 9091
imp 9092 89
imp 9079 9093
imp 417 9094
spec 499 17 1883
spec 9095 5 9096
mp 550 9097 1883
mp 557 9098 1883
+ 7725 112
= 5 9100
imp 9101 89
all 9102
imp 9103 89
imp 9104 89
imp 8314 9105
imp 9106 89
imp 756 7397
imp 740 9108
all 9109
all 9110
imp 9111 89
imp 9107 9112
imp 9113 89
imp 9114 89
all 9115
imp 9116 89
s 8453
* 484 252
+ 9119 17
* 9118 9120
+ 252 9121
= 9122 519
imp 9123 89
all 9124
imp 9125 89
imp 9126 89
imp 517 9127
imp 9128 89
* 7751 112
s 9130
* 7750 576
+ 9132 127
* 9131 9133
+ 576 9134
= 9135 578
imp 9136 89
all 9137
imp 9138 89
imp 9139 89
imp 575 9140
imp 9141 89
imp 585 9142
imp 568 9143
all 9144
all 9145
imp 9146 89
imp 9129 9147
imp 9148 89
s 375
* 237 127
+ 9151 5
* 9150 9152
+ 127 9153
spec 9115 9154 1883
= 25 484
imp 9156 89
all 9157
imp 9158 89
imp 121 3136
spec 175 5 1883
spec 9160 237 9161
= 128 484
imp 9163 89
all 9164
imp 9165 89
= 25 127
imp 9167 89
all 9168
imp 9169 89
= 113 252
imp 9171 89
all 9172
imp 9173 89
imp 1941 121
imp 9174 9175
imp 108 692
imp 2226 9177
all 9178
spec 125 5 1883
spec 9179 112 9180
spec 9176 237 9181
mp 9170 9182 1883
+ 6280 1
= 9184 484
imp 9185 89
all 9186
imp 9187 89
= 128 6280
imp 9189 89
all 9190
imp 9191 89
* 51 252
= 1285 9193
imp 9194 89
all 9195
imp 9196 89
+ 9193 1
= 9198 5
imp 9199 89
all 9200
imp 9201 89
imp 9202 1941
imp 9197 9203
spec 2949 5735 2950
spec 9204 237 9205
= 112 5735
imp 5135 1941
spec 110 112 1883
spec 9208 5735 9209
= 1 6280
spec 56 112 1883
refl 5735
law 9213
subst 9211 5735 112 9212 9214
mp 9207 9210 9215
mp 9192 9206 9216
= 128 127
imp 9218 89
all 9219
imp 9220 89
= 289 356
imp 9222 89
all 9223
imp 9224 89
= 289 618
imp 9226 89
all 9227
imp 9228 89
= 9198 625
imp 9230 89
all 9231
imp 9232 89
imp 1941 9233
imp 9229 9234
= 289 620
imp 9236 89
all 9237
imp 9238 89
+ 5345 1
= 9240 1086
imp 9241 89
all 9242
imp 9243 89
imp 108 9244
imp 9239 9245
all 9246
= 9240 148
imp 9248 89
all 9249
imp 9250 89
imp 108 9251
imp 550 9252
all 9253
all 9254
spec 157 51 1883
spec 9255 168 9256
spec 9247 112 9257
spec 9235 112 9258
spec 293 17 1883
mp 9225 9259 9260
spec 92 112 1883
mp 9221 9261 9262
mp 9188 9217 9263
mp 9166 9183 9264
mp 9159 9162 9265
mp 517 1883 9266
* 1 9152
+ 9268 127
* 9269 238
+ 9270 5
= 9154 9271
spec 9124 9269 1883
s 527
* 9274 9120
+ 252 9275
* 1 9120
+ 9277 252
* 9278 485
+ 9279 17
= 9276 9280
s 8315
* 7719 569
+ 9283 5
* 9282 9284
+ 569 9285
* 1 9284
+ 9287 569
* 9288 7720
+ 9289 5
= 9286 9290
all 9291
s 8338
* 7750 17
+ 9294 5
* 9293 9295
+ 17 9296
* 1 9295
+ 9298 17
* 9299 7751
+ 9300 5
= 9297 9301
all 9302
all 9303
spec 512 237 1883
spec 9304 127 9305
spec 9292 5 9306
spec 9281 1 9307
mp 9272 9273 9308
intro 9309
mp 9126 9267 9310
intro 9311
mp 9129 1883 9312
= 8393 9134
imp 9314 89
all 9315
imp 9316 89
* 6948 1
= 9318 5
imp 9319 89
all 9320
imp 9321 89
+ 747 5
= 9323 6985
imp 9324 89
all 9325
imp 9326 89
imp 9327 89
imp 6984 9328
imp 9329 89
imp 9322 9330
imp 6992 9331
+ 9283 112
* 9068 9333
= 169 6994
imp 9335 89
all 9336
imp 9337 89
+ 6999 17
= 780 9339
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
imp 9338 9344
imp 9345 89
* 6994 1
= 9347 5
imp 9348 89
all 9349
imp 9350 89
+ 780 5
= 9352 9339
imp 9353 89
all 9354
imp 9355 89
imp 9356 89
imp 9338 9357
imp 9358 89
imp 9351 9359
imp 9346 9360
all 9361
= 169 7502
imp 9363 89
all 9364
imp 9365 89
+ 7507 17
= 1720 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9366 9372
imp 9373 89
* 7502 1
= 9375 5
imp 9376 89
all 9377
imp 9378 89
+ 1720 5
= 9380 9367
imp 9381 89
all 9382
imp 9383 89
imp 9384 89
imp 9366 9385
imp 9386 89
imp 9379 9387
imp 9374 9388
all 9389
all 9390
= 1306 519
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 517 9396
imp 9397 89
+ 1306 5
= 9399 519
imp 9400 89
all 9401
imp 9402 89
imp 9403 89
imp 517 9404
imp 9405 89
imp 531 9406
imp 9398 9407
all 9408
all 9409
all 9410
spec 545 569 1883
spec 9411 252 9412
spec 9391 5 9413
spec 9362 1 9414
spec 9332 9334 9415
mp 585 9416 1883
= 8393 9131
imp 9418 89
all 9419
imp 9420 89
* 846 576
s 9422
* 9423 127
s 9424
= 9318 9425
imp 9426 89
all 9427
imp 9428 89
* 9425 5
= 9318 9430
imp 9431 89
all 9432
imp 9433 89
imp 9429 9434
= 9347 17
imp 9436 89
all 9437
imp 9438 89
= 9347 69
imp 9440 89
all 9441
imp 9442 89
imp 9439 9443
all 9444
spec 322 9065 1883
spec 9445 9068 9446
spec 9435 9333 9447
* 6 576
s 9449
* 9450 1
= 9451 9425
imp 9452 89
all 9453
imp 9454 89
imp 1340 9455
spec 9456 5 1883
mp 568 9457 1883
mp 9421 9448 9458
mp 9317 9417 9459
intro 9460
intro 9461
gen 9462
gen 9463
mp 9146 9313 9464
intro 9465
mp 9149 9155 9466
intro 9467
mp 9117 1883 9468
intro 9469
gen 9470
mp 9076 9099 9471
intro 9472
dne 9473
intro 9474
intro 9475
intro 9476
gen 9477
gen 9478
gen 9479
gen 9480
mp 609 9063 9481
intro 9482
mp 517 1883 1883
intro 9484
intro 9485
mp 525 1883 9486
intro 9487
dne 9488
mp 517 1883 9489
mp 523 1883 1883
intro 9491
intro 9492
mp 525 1883 9493
intro 9494
dne 9495
+ 569 17
= 9497 9100
imp 9498 89
all 9499
imp 9500 89
= 8315 17
imp 9502 89
all 9503
+ 576 112
+ 7756 127
= 9505 9506
imp 9507 89
all 9508
imp 9509 89
* 8 7720
+ 9511 112
= 9497 9512
spec 9508 8 1883
* 18 7751
+ 9515 127
= 4628 9516
* 5 7720
+ 9518 112
= 1 576
refl 569
law 9521
subst 9520 569 9519 1883 9522
* 17 7751
+ 9524 127
+ 9525 1
= 9526 9516
* 7751 5
= 1 9528
refl 8315
law 9530
subst 9529 8315 17 1883 9531
subst 3373 17 8315 9532 3383
+ 9525 9528
= 9534 1
* 127 252
* 1 9536
* 5 9536
+ 253 112
+ 9538 9539
+ 5 9540
+ 3720 9541
+ 9537 9542
+ 1 9543
= 1 9516
= 9516 1
+ 9538 253
+ 5 9547
+ 3720 9548
+ 9537 9549
+ 1 9550
+ 9551 112
* 252 569
* 5 9553
* 17 9553
+ 9555 5136
+ 17 9556
+ 992 9557
+ 9554 9558
+ 5 9559
+ 9560 127
= 9561 1
+ 9550 112
+ 1 9563
+ 9559 127
+ 5 9565
= 9566 8
= 9565 1
+ 9549 112
+ 9537 9569
+ 9558 127
+ 9554 9571
+ 9554 1
= 9572 9573
= 9571 1
+ 9548 112
+ 3720 9576
+ 9557 127
+ 992 9578
+ 992 1
= 9579 9580
= 9578 1
+ 9547 112
+ 5 9583
+ 9556 127
+ 17 9585
= 9586 25
+ 9556 1
+ 5136 1
+ 9555 9589
= 9588 9590
* 569 576
* 112 9592
+ 9593 5
+ 9594 1
+ 9593 8
= 9595 9596
all 9597
spec 23 9538 1883
spec 9598 253 9599
spec 9591 112 9600
refl 9584
law 9602
subst 9587 9583 9540 9601 9603
+ 9557 1
+ 17 9588
= 9605 9606
+ 112 8
= 159 9608
all 9609
spec 23 5 1883
spec 9610 9547 9611
spec 9607 112 9612
subst 9582 9584 9541 9604 9613
refl 9577
law 9615
subst 9581 9576 9541 9614 9616
+ 9558 1
+ 992 9605
= 9618 9619
* 17 576
+ 9621 5
+ 9622 1
+ 9621 8
= 9623 9624
all 9625
spec 23 3720 1883
spec 9626 9548 9627
spec 9620 112 9628
subst 9575 9577 9542 9617 9629
refl 9570
law 9631
subst 9574 9569 9542 9630 9632
+ 9559 1
+ 9554 9618
= 9634 9635
* 17 9592
+ 9637 5
+ 9638 1
+ 9637 8
= 9639 9640
all 9641
spec 23 9537 1883
spec 9642 9549 9643
spec 9636 112 9644
subst 9568 9570 9543 9633 9645
refl 9564
law 9647
subst 9567 9563 9543 9646 9648
+ 9560 1
+ 5 9634
= 9650 9651
spec 23 1 1883
spec 22 9550 9653
spec 9652 112 9654
subst 9562 9564 9544 9649 9655
= 9516 8489
= 9515 1
+ 9536 252
+ 51 9659
* 13 9660
+ 5 17
+ 9553 569
+ 51 9663
* 9662 9664
= 9665 1
+ 9537 3720
+ 1 9667
+ 9668 9548
+ 9554 992
+ 5 9670
+ 9671 9557
= 9672 1
+ 9667 9548
+ 1 9674
+ 9670 9557
+ 5 9676
= 9677 8
+ 9670 1
+ 9554 9580
= 9679 9680
spec 9642 3720 9643
spec 9681 9548 9682
refl 9675
law 9684
subst 9678 9674 9550 9683 9685
+ 9671 1
+ 5 9679
= 9687 9688
spec 22 9667 9653
spec 9689 9548 9690
subst 9673 9675 9551 9686 9691
* 1 9660
* 5 9660
+ 9693 9694
* 5 9664
* 17 9664
+ 9696 9697
= 9698 1
+ 9668 9694
+ 9671 9697
= 9701 9687
= 9697 1
* 5 51
* 5 9659
+ 9704 9705
* 17 51
* 17 9663
+ 9707 9708
= 9709 1
+ 5 9705
+ 17 9708
= 9712 25
+ 9553 1
* 17 9714
+ 9555 70
= 9715 9716
* 112 8
+ 148 311
= 9718 9719
all 9720
spec 74 5 1883
spec 9721 9536 9722
spec 9717 252 9723
refl 9711
law 9725
subst 9713 9705 9547 9724 9726
+ 1 9708
= 9709 9728
refl 9706
law 9730
subst 9729 9704 5 4333 9731
subst 9710 9711 9548 9727 9732
* 17 289
+ 9707 70
= 9734 9735
spec 9721 51 9722
spec 9736 9659 9737
subst 9703 9706 9548 9733 9738
refl 9700
law 9740
subst 9702 9694 9548 9739 9741
+ 1 9697
= 9698 9743
= 9696 1
* 1 9659
+ 52 9746
* 5 9663
+ 9704 9748
= 9749 1
+ 1 9746
+ 5 9748
= 9752 8
* 5 9714
+ 9554 59
= 9754 9755
spec 74 1 1883
spec 73 9536 9757
spec 9756 252 9758
refl 9751
law 9760
subst 9753 9746 9667 9759 9761
+ 1 9748
= 9749 9763
spec 53 1 1883
refl 9747
law 9766
subst 9764 52 1 9765 9767
subst 9750 9751 9668 9762 9768
* 5 289
+ 9704 59
= 9770 9771
spec 73 51 9757
spec 9772 9659 9773
subst 9745 9747 9668 9769 9774
refl 9695
law 9776
subst 9744 9693 9668 9775 9777
subst 9699 9700 9669 9742 9778
* 9662 1
+ 59 70
= 9780 9781
spec 80 1 1883
spec 79 5 9783
spec 9782 9660 9784
subst 9666 9695 9669 9779 9785
subst 9666 9669 9551 9692 9786
* 13 7720
* 9662 7751
= 9789 9780
= 7751 1
+ 9659 51
+ 9663 51
= 9793 1
+ 51 252
+ 9536 9795
+ 9553 289
+ 51 9714
= 9797 9798
+ 9592 8
+ 9592 1
+ 5 9801
= 9800 9802
all 9803
spec 34 9536 1883
spec 9804 51 9805
spec 9799 252 9806
+ 9536 4671
+ 569 51
+ 9553 9809
= 9810 9714
+ 1 569
= 1341 9812
spec 15 252 1883
spec 9813 51 9814
refl 9808
law 9816
subst 9811 4671 9795 9815 9817
+ 9663 1
+ 9553 1341
= 9819 9820
+ 9592 5
+ 9822 1
= 9823 9800
all 9824
spec 23 9536 1883
spec 9825 252 9826
spec 9821 51 9827
subst 9794 9808 9796 9818 9828
subst 9794 9796 9660 9807 9829
s 9659
= 1 9793
+ 9659 0
s 9833
+ 9663 0
s 9835
= 9836 193
add0 9659
law 9838
refl 9834
law 9840
subst 9837 9833 9659 9839 9841
addS 9659 0
law 9843
subst 9794 9834 9831 9842 9844
refl 9792
law 9846
subst 9832 9792 9831 9845 9847
= 7751 193
= 7750 1
* 4657 252
* 9795 569
= 9852 1
+ 252 9536
spec 9813 9536 9814
+ 9193 9536
* 51 569
+ 9857 9553
+ 1 9553
= 9858 9859
spec 56 252 1883
refl 9856
law 9862
subst 9860 9193 252 9861 9863
* 9795 1
+ 55 3780
= 9865 9866
+ 51 5
* 9868 1
+ 55 59
= 9869 9870
all 9871
spec 80 51 1883
spec 9872 127 9873
spec 9867 252 9874
subst 9853 9856 9854 9864 9875
subst 9853 9854 9659 9855 9876
= 7750 2419
= 620 1
= 1 4671
= 4671 1
+ 127 0
s 9882
= 4244 193
add0 127
law 9885
refl 9883
law 9887
subst 9884 9882 127 9886 9888
addS 127 0
law 9890
subst 9881 9883 618 9889 9891
refl 4669
law 9893
subst 9880 4669 618 9892 9894
subst 9879 4669 4657 4674 9895
refl 7719
law 9897
subst 9878 618 4657 9896 9898
subst 9850 9851 9659 9877 9899
refl 7720
law 9901
subst 9849 7719 9659 9900 9902
subst 9791 9831 9792 9848 9903
subst 9791 9792 9660 9830 9904
refl 9788
law 9906
subst 9790 7720 9660 9905 9907
= 9515 7756
spec 9045 1 9046
refl 9511
law 9911
subst 9909 8 13 9910 9912
subst 9658 9788 9661 9908 9913
subst 9658 9661 9551 9787 9914
refl 9512
law 9916
subst 9657 9511 9551 9915 9917
subst 9546 9552 9544 9656 9918
subst 9545 9512 9544 9919 9917
+ 9541 9668
+ 5136 127
+ 9555 9922
+ 17 9923
+ 9924 9671
= 9925 1
+ 3720 9540
+ 9537 9927
+ 1 9928
+ 5 9929
+ 992 9923
+ 9554 9931
+ 5 9932
+ 17 9933
= 9934 1
+ 5 9928
+ 1 9936
+ 17 9932
+ 5 9938
= 9939 8
= 9938 1
+ 5 9927
+ 9537 9942
+ 17 9931
+ 9554 9944
= 9945 9573
+ 17 9580
+ 992 25
= 9947 9948
+ 5 113
= 9608 9950
all 9951
spec 34 5 1883
spec 9952 3720 9953
spec 9949 9540 9954
refl 9943
law 9956
subst 9946 9942 9542 9955 9957
+ 17 9573
+ 9554 25
= 9959 9960
spec 9952 9537 9953
spec 9961 9927 9962
subst 9941 9943 9543 9958 9963
refl 9937
law 9965
subst 9940 9936 9543 9964 9966
spec 9952 1 9953
spec 32 9928 9968
subst 9935 9937 9544 9967 9969
+ 9540 9668
+ 5 9971
+ 9923 9671
+ 17 9973
= 9974 25
= 9973 1
+ 3720 9539
+ 9537 9977
+ 1 9978
+ 9538 9979
+ 992 9922
+ 9554 9981
+ 5 9982
+ 9555 9983
= 9984 1
+ 9538 9978
+ 1 9986
+ 9555 9982
+ 5 9988
= 9989 8
= 9988 1
+ 9538 9977
+ 9537 9992
+ 9555 9981
+ 9554 9994
= 9995 9573
+ 9555 9580
+ 9555 1
+ 992 9998
= 9997 9999
+ 9593 1
+ 5 10001
= 9596 10002
all 10003
spec 34 9538 1883
spec 10004 3720 10005
spec 10000 9539 10006
refl 9993
law 10008
subst 9996 9992 9927 10007 10009
+ 9555 9573
+ 9554 9998
= 10011 10012
spec 10004 9537 10005
spec 10013 9977 10014
subst 9991 9993 9928 10010 10015
refl 9987
law 10017
subst 9990 9986 9928 10016 10018
+ 9555 8
+ 5 9998
= 10020 10021
spec 10004 1 10005
spec 10022 9978 10023
subst 9985 9987 9929 10019 10024
+ 9539 9668
+ 9538 10026
+ 9922 9671
+ 9555 10028
= 10029 9998
= 10028 1
+ 3720 112
+ 9537 10032
+ 1 10033
+ 253 10034
+ 992 127
+ 9554 10036
+ 5 10037
+ 5136 10038
= 10039 1
+ 253 10033
+ 1 10041
+ 5136 10037
+ 5 10043
= 10044 8
= 10043 1
+ 253 10032
+ 9537 10047
+ 5136 10036
+ 9554 10049
= 10050 9573
+ 5136 9580
+ 992 9589
= 10052 10053
+ 5992 8
+ 5992 1
+ 5 10056
= 10055 10057
all 10058
spec 34 253 1883
spec 10059 3720 10060
spec 10054 112 10061
refl 10048
law 10063
subst 10051 10047 9977 10062 10064
+ 5136 9573
+ 9554 9589
= 10066 10067
spec 10059 9537 10060
spec 10068 10032 10069
subst 10046 10048 9978 10065 10070
refl 10042
law 10072
subst 10045 10041 9978 10071 10073
+ 5136 8
+ 5 9589
= 10075 10076
spec 10059 1 10060
spec 10077 10033 10078
subst 10040 10042 9979 10074 10079
+ 112 9668
+ 253 10081
+ 127 9671
+ 5136 10083
= 10084 9589
= 10083 1
+ 112 9667
+ 1 10087
+ 127 9670
+ 5 10089
= 10090 8
= 10089 1
+ 112 3720
+ 9537 10093
+ 127 992
+ 9554 10095
= 10096 9573
= 128 8489
spec 15 112 1883
spec 10098 3720 10099
refl 10094
law 10101
subst 10097 10093 10032 10100 10102
+ 127 9573
+ 9554 128
= 10104 10105
+ 252 8
+ 5 1285
= 10107 10108
all 10109
spec 34 112 1883
spec 10110 9537 10111
spec 10106 3720 10112
subst 10092 10094 10033 10103 10113
refl 10088
law 10115
subst 10091 10087 10033 10114 10116
spec 10110 1 10111
spec 4664 9667 10118
subst 10086 10088 10034 10117 10119
refl 10082
law 10121
subst 10085 10081 10034 10120 10122
+ 9922 1
+ 5136 128
= 10124 10125
+ 5992 5
+ 10127 1
= 10128 10055
all 10129
spec 23 253 1883
spec 10130 112 10131
spec 10126 9668 10132
subst 10031 10082 10035 10123 10133
subst 10031 10035 9979 10080 10134
refl 10027
law 10136
subst 10030 10026 9979 10135 10137
+ 9923 1
+ 9555 10124
= 10139 10140
spec 9598 9539 9599
spec 10141 9668 10142
subst 9976 10027 9980 10138 10143
subst 9976 9980 9929 10025 10144
refl 9972
law 10146
subst 9975 9971 9929 10145 10147
+ 9924 1
+ 17 10139
= 10149 10150
spec 9610 9540 9611
spec 10151 9668 10152
subst 9926 9972 9930 10148 10153
subst 9926 9930 9544 9970 10154
+ 9541 8315
+ 9924 9528
= 10157 10149
= 9528 1
* 9660 1
* 9664 5
= 10161 1
* 9659 1
+ 55 10163
* 9663 5
+ 218 10165
= 10166 1
+ 1 10163
+ 5 10165
= 10169 8
= 10165 1
* 9536 1
+ 10172 3780
* 9553 5
* 569 5
+ 10174 10175
= 10176 1
+ 9537 3780
+ 9554 10175
= 10179 9573
* 569 1
= 10181 2419
spec 66 252 1883
spec 10182 1 10183
refl 10178
law 10185
subst 10180 3780 3720 10184 10186
+ 1 10175
= 10176 10188
= 10174 1
* 127 3720
* 252 992
= 10192 1
* 3697 252
* 253 1
* 5 3780
= 10195 10196
spec 85 127 4530
spec 10197 252 10198
* 3775 252
* 4544 569
= 10201 2419
= 3780 3720
spec 66 127 1883
spec 10203 1 10204
refl 10200
law 10206
subst 10202 3775 3697 10205 10207
= 1 10201
* 10175 1
* 569 59
= 10210 10211
all 10212
spec 86 127 1883
spec 10213 1 10214
spec 4547 252 10215
subst 10209 10200 10191 10216 10207
subst 10193 10200 10194 10208 10217
subst 10193 10194 9537 10199 10218
* 127 3780
* 252 10175
= 10221 3780
refl 10220
law 10223
subst 10222 3780 3720 10184 10224
* 9553 1
* 252 10181
= 10226 10227
spec 10213 252 10214
spec 10228 1 10229
subst 10190 10220 10191 10225 10230
subst 10190 10191 9537 10219 10231
refl 10173
law 10233
subst 10189 10172 9537 10232 10234
subst 10177 10178 9667 10187 10235
* 9663 1
+ 10226 10181
= 10237 10238
* 9822 1
* 9592 1
+ 10241 59
= 10240 10242
all 10243
spec 80 9536 1883
spec 10244 252 10245
spec 10239 1 10246
subst 10171 10173 9667 10236 10247
refl 10168
law 10249
subst 10170 10163 9667 10248 10250
+ 1 10165
= 10166 10252
spec 56 1 1883
refl 10164
law 10255
subst 10253 55 1 10254 10256
subst 10167 10168 9668 10251 10257
* 9664 1
+ 55 10237
= 10259 10260
spec 9872 9659 9873
spec 10261 1 10262
subst 10162 10164 9668 10258 10263
= 9528 64
subst 10265 7720 9660 9905 9531
subst 10159 10160 9668 10264 10266
refl 10156
law 10268
subst 10158 8315 9668 10267 10269
+ 1 9528
= 9534 10271
= 9525 1
= 9525 8489
= 9524 1
= 9524 70
refl 9518
law 10277
subst 10276 7720 9660 9905 10278
subst 10275 9694 9548 9739 10279
refl 9519
law 10281
subst 10274 9518 9548 10280 10282
subst 10273 9576 9541 9614 10283
+ 9519 8315
refl 10285
law 10286
subst 10272 9519 9541 10284 10287
subst 9535 10156 9921 10270 10288
subst 9535 9921 9544 10155 10289
subst 9535 9544 9512 9920 10290
subst 9527 8315 17 9533 10291
subst 9517 9519 569 9523 10292
mp 9513 9514 10293
intro 10294
mp 9510 1883 10295
intro 10296
gen 10297
mp 9504 1883 10298
intro 10299
dne 10300
mp 9501 1883 10301
intro 10302
gen 10303
mp 522 9496 10304
intro 10305
dne 10306
mp 536 9490 10307
intro 10308
intro 10309
intro 10310
gen 10311
gen 10312
gen 10313
gen 10314
gen 10315
mp 546 9483 10316
intro 10317
+ 4240 17
* 723 10319
+ 112 10320
= 10321 1
* 5 112
* 1 10323
* 17 112
* 1 10325
* 112 112
* 17 10327
* 1 10328
+ 17 10325
+ 5 10330
+ 10329 10331
+ 10326 10332
+ 10324 10333
+ 64 10334
* 5 10319
+ 10336 112
* 10337 618
+ 10338 17
= 1 10339
= 10339 1
+ 10329 10330
+ 10326 10342
+ 10324 10343
+ 64 10344
+ 10345 5
* 5 17
* 5 6131
* 112 127
* 5 10349
* 127 127
* 112 10351
* 5 10352
+ 112 10349
+ 10353 10354
+ 10350 10355
+ 10348 10356
+ 10347 10357
+ 10358 17
= 10359 1
+ 10344 5
+ 64 10361
+ 10357 17
+ 10347 10363
+ 10347 1
= 10364 10365
= 10363 1
+ 10343 5
+ 10324 10368
+ 10356 17
+ 10348 10370
+ 10348 1
= 10371 10372
= 10370 1
+ 10342 5
+ 10326 10375
+ 10355 17
+ 10350 10377
+ 10350 1
= 10378 10379
= 10377 1
+ 10330 5
+ 10329 10382
+ 10354 17
+ 10353 10384
+ 10353 1
= 10385 10386
= 10384 1
+ 5 10325
+ 17 10389
+ 112 25
+ 17 113
= 10391 10392
spec 4665 5 4666
spec 10393 10325 10394
+ 10325 5
+ 17 10396
+ 10349 17
+ 112 10398
= 10399 113
+ 10349 1
+ 1 10349
= 10401 10402
spec 15 10325 1883
spec 10403 5 10404
refl 10397
law 10406
subst 10400 10396 10389 10405 10407
+ 10354 1
+ 112 10401
= 10409 10410
spec 4684 10325 4685
spec 10411 5 10412
subst 10388 10397 10390 10408 10413
subst 10388 10390 10331 10395 10414
refl 10383
law 10416
subst 10387 10382 10331 10415 10417
+ 10355 1
+ 10353 10409
= 10419 10420
* 252 252
* 127 10422
* 17 10423
+ 10424 5
+ 10425 1
+ 10424 8
= 10426 10427
all 10428
spec 23 10329 1883
spec 10429 10330 10430
spec 10421 5 10431
subst 10381 10383 10332 10418 10432
refl 10376
law 10434
subst 10380 10375 10332 10433 10435
+ 10356 1
+ 10350 10419
= 10437 10438
* 17 9536
+ 10440 5
+ 10441 1
+ 10440 8
= 10442 10443
all 10444
spec 23 10326 1883
spec 10445 10342 10446
spec 10439 5 10447
subst 10374 10376 10333 10436 10448
refl 10369
law 10450
subst 10373 10368 10333 10449 10451
+ 10357 1
+ 10348 10437
= 10453 10454
* 17 854
+ 10456 5
+ 10457 1
+ 10456 8
= 10458 10459
all 10460
spec 23 10324 1883
spec 10461 10343 10462
spec 10455 5 10463
subst 10367 10369 10334 10452 10464
refl 10362
law 10466
subst 10366 10361 10334 10465 10467
+ 10358 1
+ 10347 10453
= 10469 10470
+ 10396 1
+ 10325 8
= 10472 10473
all 10474
spec 23 64 1883
spec 10475 10344 10476
spec 10471 5 10477
subst 10360 10362 10335 10468 10478
= 10339 42
= 10338 1
+ 10326 17
+ 64 10482
* 10483 4601
+ 10350 112
+ 10347 10485
* 10486 4657
= 10487 1
+ 64 10324
+ 10489 10343
+ 10347 10348
+ 10491 1
+ 10347 10372
= 10492 10493
spec 10475 10324 10476
spec 10494 10343 10495
* 64 4601
* 10482 4601
+ 10497 10498
* 10347 4657
* 10485 4657
+ 10500 10501
= 10502 1
+ 10489 10498
+ 10491 10501
= 10505 10492
= 10501 1
+ 10326 10329
+ 10508 10330
+ 10350 10353
+ 10510 1
+ 10350 10386
= 10511 10512
spec 10445 10329 10446
spec 10513 10330 10514
* 10326 4601
* 17 4601
+ 10516 10517
* 10350 4657
* 112 4657
+ 10519 10520
= 10521 1
+ 10508 10517
+ 10510 10520
= 10524 10511
= 10520 1
+ 9707 10325
* 112 51
+ 10528 10349
= 10529 10402
spec 53 17 1883
refl 10527
law 10532
subst 10530 9707 17 10531 10533
* 112 289
+ 10528 311
= 10535 10536
* 127 8
+ 3864 3775
= 10538 10539
all 10540
spec 74 17 1883
spec 10541 51 10542
spec 10537 112 10543
subst 10526 10527 10330 10534 10544
refl 10523
law 10546
subst 10525 10517 10330 10545 10547
+ 1 10520
= 10521 10549
= 10519 1
* 10326 51
* 10326 112
+ 10552 10553
* 10350 51
* 10350 127
+ 10555 10556
= 10557 1
+ 10326 10553
+ 10350 10556
= 10560 10379
= 10556 1
* 10325 112
* 1 10563
* 10349 127
* 5 10565
= 10566 59
* 10349 1
* 112 3775
= 10568 10569
all 4543
spec 86 17 1883
spec 10571 112 10572
spec 10570 112 10573
refl 10564
law 10575
subst 10567 10563 10328 10574 10576
* 10350 1
* 5 10568
= 10578 10579
spec 85 10325 4530
spec 10580 112 10581
subst 10562 10564 10329 10577 10582
refl 10559
law 10584
subst 10561 10553 10329 10583 10585
+ 1 10556
= 10557 10587
spec 53 10326 1883
refl 10554
law 10590
subst 10588 10552 10326 10589 10591
subst 10558 10559 10508 10586 10592
* 10350 289
+ 10555 10578
= 10594 10595
* 10440 8
* 10440 5
* 10440 1
+ 10598 10599
= 10597 10600
all 10601
spec 74 10326 1883
spec 10602 51 10603
spec 10596 112 10604
subst 10551 10554 10508 10593 10605
refl 10518
law 10607
subst 10550 10516 10508 10606 10608
subst 10522 10523 10509 10548 10609
* 10485 1
+ 10578 311
= 10611 10612
* 10441 1
+ 10599 59
= 10614 10615
all 10616
spec 80 10326 1883
spec 10617 17 10618
spec 10613 4601 10619
subst 10507 10518 10509 10610 10620
subst 10507 10509 10343 10515 10621
refl 10504
law 10623
subst 10506 10498 10343 10622 10624
+ 1 10501
= 10502 10626
= 10500 1
* 64 51
* 64 112
+ 10629 10630
* 10347 51
* 10347 127
+ 10632 10633
= 10634 1
+ 64 10630
+ 10347 10633
= 10637 10365
* 10347 1
* 5 70
= 10639 10640
spec 85 5 4530
spec 10641 112 10642
refl 10636
law 10644
subst 10638 10630 10324 10643 10645
+ 1 10633
= 10634 10647
spec 53 64 1883
refl 10631
law 10650
subst 10648 10629 64 10649 10651
subst 10635 10636 10489 10646 10652
* 10347 289
+ 10632 10639
= 10654 10655
* 10325 8
* 10325 5
* 10325 1
+ 10658 10659
= 10657 10660
all 10661
spec 74 64 1883
spec 10662 51 10663
spec 10656 112 10664
subst 10628 10631 10489 10653 10665
refl 10499
law 10667
subst 10627 10497 10489 10666 10668
subst 10503 10504 10490 10625 10669
* 10486 1
+ 10639 10611
= 10671 10672
* 10396 1
+ 10659 59
= 10674 10675
all 10676
spec 80 64 1883
spec 10677 10482 10678
spec 10673 4601 10679
subst 10488 10499 10490 10670 10680
subst 10488 10490 10345 10496 10681
* 10483 356
* 10486 618
= 10684 10671
= 618 1
spec 10098 51 10099
= 1 4669
= 4669 1
= 9883 193
add0 112
law 10691
refl 4636
law 10693
subst 10690 4366 112 10692 10694
addS 112 0
law 10696
subst 10689 4636 356 10695 10697
refl 4632
law 10699
subst 10688 4632 356 10698 10700
subst 10686 4632 4601 10687 10701
refl 10683
law 10703
subst 10685 356 4601 10702 10704
* 1 618
= 10338 10706
= 10337 1
+ 64 10326
+ 10709 17
+ 10347 10350
+ 10711 1
+ 10347 10379
= 10712 10713
spec 10475 10326 10476
spec 10714 17 10715
= 10337 4628
= 10336 1
* 1 10389
* 5 25
+ 10347 59
= 10720 10721
spec 73 5 9757
spec 10722 10325 10723
= 10336 59
= 10319 1
= 10319 42
spec 4534 17 4535
refl 502
law 10729
subst 10727 406 10325 10728 10730
subst 10726 10396 10389 10405 10731
refl 505
law 10733
subst 10725 502 10389 10732 10734
subst 10718 10719 10709 10724 10735
refl 506
law 10737
subst 10717 505 10709 10736 10738
subst 10708 10710 10483 10716 10739
refl 507
law 10741
subst 10707 506 10483 10740 10742
subst 10481 10683 10484 10705 10743
subst 10481 10484 10345 10682 10744
refl 508
law 10746
subst 10480 507 10345 10745 10747
subst 10341 10346 10335 10479 10748
subst 10340 508 10335 10749 10747
+ 10329 10389
+ 10326 10751
+ 10324 10752
+ 64 10753
+ 17 10754
+ 17 10349
+ 10353 10756
+ 10350 10757
+ 10348 10758
+ 10347 10759
+ 112 10760
= 10761 1
+ 17 10753
+ 64 10763
+ 112 10759
+ 10347 10765
= 10766 10365
= 10765 1
+ 17 10752
+ 10324 10769
+ 112 10758
+ 10348 10771
= 10772 10372
= 10771 1
+ 17 10751
+ 10326 10775
+ 112 10757
+ 10350 10777
= 10778 10379
= 10777 1
+ 10329 10390
+ 112 10756
+ 10353 10782
= 10783 10386
refl 10781
law 10785
subst 10784 10390 10331 10395 10786
+ 112 10386
+ 10353 113
= 10788 10789
spec 4665 10329 4666
spec 10790 10389 10791
subst 10780 10781 10332 10787 10792
refl 10776
law 10794
subst 10779 10775 10332 10793 10795
+ 112 10379
+ 10350 113
= 10797 10798
spec 4665 10326 4666
spec 10799 10751 10800
subst 10774 10776 10333 10796 10801
refl 10770
law 10803
subst 10773 10769 10333 10802 10804
+ 112 10372
+ 10348 113
= 10806 10807
spec 4665 10324 4666
spec 10808 10752 10809
subst 10768 10770 10334 10805 10810
refl 10764
law 10812
subst 10767 10763 10334 10811 10813
+ 112 10365
+ 10347 113
= 10815 10816
spec 4665 64 4666
spec 10817 10753 10818
subst 10762 10764 10335 10814 10819
= 10321 113
= 10320 1
+ 1 1113
+ 51 10823
* 10824 10389
+ 5 4526
+ 51 10826
* 10827 10756
= 10828 1
+ 10324 10508
+ 64 10830
+ 10389 10831
+ 10348 10510
+ 10347 10833
+ 10756 10834
= 10835 1
+ 10329 10325
+ 10326 10837
+ 10324 10838
+ 64 10839
+ 5 10840
+ 10353 10349
+ 10350 10842
+ 10348 10843
+ 10347 10844
+ 17 10845
= 10846 1
+ 5 10839
+ 64 10848
+ 17 10844
+ 10347 10850
= 10851 10365
= 10850 1
+ 5 10838
+ 10324 10854
+ 17 10843
+ 10348 10856
= 10857 10372
= 10856 1
+ 5 10837
+ 10326 10860
+ 17 10842
+ 10350 10862
= 10863 10379
+ 17 10386
+ 10353 25
= 10865 10866
spec 9952 10329 9953
spec 10867 10325 10868
refl 10861
law 10870
subst 10864 10860 10751 10869 10871
+ 17 10379
+ 10350 25
= 10873 10874
spec 9952 10326 9953
spec 10875 10837 10876
subst 10859 10861 10752 10872 10877
refl 10855
law 10879
subst 10858 10854 10752 10878 10880
+ 17 10372
+ 10348 25
= 10882 10883
spec 9952 10324 9953
spec 10884 10838 10885
subst 10853 10855 10753 10881 10886
refl 10849
law 10888
subst 10852 10848 10753 10887 10889
+ 17 10365
+ 10347 25
= 10891 10892
spec 9952 64 9953
spec 10893 10839 10894
subst 10847 10849 10754 10890 10895
+ 10325 10831
+ 5 10897
+ 10349 10834
+ 17 10899
= 10900 25
= 10899 1
+ 10325 10830
+ 64 10903
+ 10349 10833
+ 10347 10905
= 10906 10365
= 10905 1
+ 10325 10508
+ 10324 10909
+ 10349 10510
+ 10348 10911
= 10912 10372
= 10911 1
+ 10325 10329
+ 10326 10915
+ 10349 10353
+ 10350 10917
= 10918 10379
spec 10403 10329 10404
refl 10916
law 10921
subst 10919 10915 10837 10920 10922
+ 10349 10379
+ 10350 10401
= 10924 10925
+ 9536 8
+ 9536 1
+ 5 10928
= 10927 10929
all 10930
spec 34 10325 1883
spec 10931 10326 10932
spec 10926 10329 10933
subst 10914 10916 10838 10923 10934
refl 10910
law 10936
subst 10913 10909 10838 10935 10937
+ 10349 10372
+ 10348 10401
= 10939 10940
spec 10931 10324 10932
spec 10941 10508 10942
subst 10908 10910 10839 10938 10943
refl 10904
law 10945
subst 10907 10903 10839 10944 10946
+ 10349 10365
+ 10347 10401
= 10948 10949
spec 10931 64 10932
spec 10950 10830 10951
subst 10902 10904 10840 10947 10952
refl 10898
law 10954
subst 10901 10897 10840 10953 10955
+ 10756 1
+ 17 10401
= 10957 10958
spec 9610 10325 9611
spec 10959 10831 10960
subst 10836 10898 10841 10956 10961
subst 10836 10841 10754 10896 10962
* 51 10389
* 10823 10389
+ 10964 10965
* 51 10756
* 10826 10756
+ 10967 10968
= 10969 1
+ 10389 10965
+ 10756 10968
= 10972 10957
= 10968 1
+ 10324 10329
+ 10709 10975
+ 10348 10353
+ 10711 10977
= 10978 1
+ 10326 10975
+ 64 10980
+ 10350 10977
+ 10347 10982
= 10983 10365
+ 10350 10372
+ 10348 10379
= 10985 10986
+ 10440 1
+ 5 10988
= 10443 10989
all 10990
spec 34 10326 1883
spec 10991 10324 10992
spec 10987 10329 10993
refl 10981
law 10995
subst 10984 10980 10830 10994 10996
spec 10714 10975 10715
subst 10979 10981 10831 10997 10998
* 1113 10389
+ 10719 11000
* 5 10756
* 4526 10756
+ 11002 11003
= 11004 1
+ 10709 11000
+ 10711 11003
= 11007 10712
= 11003 1
* 1113 5
* 1113 10325
+ 11010 11011
* 4526 17
* 4526 10349
+ 11013 11014
= 11015 1
+ 10324 11011
+ 10348 11014
= 11018 10372
= 11014 1
* 112 10325
* 1 11021
* 127 10349
* 5 11023
= 11024 59
= 11023 1
* 406 112
* 4240 127
= 11028 3697
refl 11027
law 11030
subst 11029 406 10325 10728 11031
= 1 11028
* 4240 1
* 127 311
= 11034 11035
spec 4548 17 4549
spec 11036 112 11037
subst 11033 11027 11021 11038 11031
subst 11026 11027 10563 11032 11039
subst 11026 10563 10328 10574 11040
refl 11022
law 11042
subst 11025 11021 10328 11041 11043
spec 4529 10325 4531
subst 11020 11022 10329 11044 11045
refl 11017
law 11047
subst 11019 11011 10329 11046 11048
+ 1 11014
= 11015 11050
= 11013 1
* 1 148
* 5 146
= 11054 59
spec 4534 5 4535
refl 11053
law 11057
subst 11055 148 10323 11056 11058
spec 4529 5 4531
subst 11052 11053 10324 11059 11060
refl 11012
law 11062
subst 11051 11010 10324 11061 11063
subst 11016 11017 10975 11049 11064
* 4526 25
+ 11013 4527
= 11066 11067
* 17 252
* 11069 8
* 11069 5
* 11069 1
+ 11071 11072
= 11070 11073
all 11074
spec 74 1113 1883
spec 11075 5 11076
spec 11068 10325 11077
subst 11009 11012 10975 11065 11078
refl 11006
law 11080
subst 11008 11000 10975 11079 11081
+ 1 11003
= 11004 11083
refl 11001
law 11085
subst 11084 10719 10709 10724 11086
subst 11005 11006 10976 11082 11087
* 10826 1
+ 59 4527
= 11089 11090
spec 79 1113 9783
spec 11091 10389 11092
subst 10974 11001 10976 11088 11093
subst 10974 10976 10831 10999 11094
refl 10971
law 11096
subst 10973 10965 10831 11095 11097
+ 1 10968
= 10969 11099
= 10967 1
* 51 10325
+ 218 11102
* 51 10349
+ 5345 11104
= 11105 1
+ 5 11102
+ 17 11104
= 11108 25
spec 56 10325 1883
refl 11107
law 11111
subst 11109 11102 10325 11110 11112
+ 1 11104
= 11105 11114
spec 56 5 1883
refl 11103
law 11117
subst 11115 218 5 11116 11118
subst 11106 11107 10389 11113 11119
* 51 25
+ 5345 55
= 11121 11122
* 51 8
+ 218 55
= 11124 11125
all 11126
spec 74 51 1883
spec 11127 5 11128
spec 11123 10325 11129
subst 11101 11103 10389 11120 11130
refl 10966
law 11132
subst 11100 10964 10389 11131 11133
subst 10970 10971 10832 11098 11134
* 10827 1
+ 55 11089
= 11136 11137
spec 9872 10823 9873
spec 11138 10389 11139
subst 10829 10966 10832 11135 11140
subst 10829 10832 10754 10963 11141
* 10824 502
* 10827 10319
= 11144 11136
refl 11143
law 11146
subst 11145 502 10389 10732 11147
* 1 10319
= 10320 11149
= 723 1
+ 10823 51
+ 10826 51
= 11153 1
+ 51 1113
+ 1 11155
+ 5 289
+ 51 8
= 11157 11158
spec 34 1 1883
spec 33 51 11160
spec 11159 1113 11161
+ 1113 51
+ 1 11163
+ 4526 51
+ 5 11165
= 11166 8
+ 4526 1
+ 1 4526
= 11168 11169
spec 15 1113 1883
spec 11170 51 11171
refl 11164
law 11173
subst 11167 11163 11155 11172 11174
+ 10826 1
+ 5 11168
= 11176 11177
spec 22 1113 9653
spec 11178 51 11179
subst 11154 11164 11156 11175 11180
subst 11154 11156 10824 11162 11181
s 10823
= 1 11153
+ 10823 0
s 11185
+ 10826 0
s 11187
= 11188 193
add0 10823
law 11190
refl 11186
law 11192
subst 11189 11185 10823 11191 11193
addS 10823 0
law 11195
subst 11154 11186 11183 11194 11196
refl 11152
law 11198
subst 11184 11152 11183 11197 11199
= 723 193
= 625 1
* 4601 1
* 4657 5
= 11204 1
+ 55 311
+ 218 3864
= 11207 1
+ 1 311
+ 5 3864
= 11210 8
refl 11209
law 11212
subst 11211 311 1113 4536 11213
+ 1 3864
= 11207 11215
refl 11206
law 11217
subst 11216 55 1 10254 11218
subst 11208 11209 10823 11214 11219
* 4657 1
+ 55 3775
= 11221 11222
spec 9872 112 9873
spec 11223 1 11224
subst 11205 11206 10823 11220 11225
= 625 64
refl 361
law 11228
subst 11227 356 4601 10702 11229
subst 11202 11203 10823 11226 11230
refl 501
law 11232
subst 11201 361 10823 11231 11233
subst 11151 11183 11152 11200 11234
subst 11151 11152 10824 11182 11235
refl 503
law 11237
subst 11150 501 10824 11236 11238
subst 10822 11143 10825 11148 11239
subst 10822 10825 10754 11142 11240
refl 504
law 11242
subst 10821 503 10754 11241 11243
subst 10322 10755 10335 10820 11244
subst 10322 10335 508 10750 11245
gen 11246
gen 11247
gen 11248
gen 11249
mp 513 10318 11250
intro 11251
imp 480 9072
all 11253
imp 11254 89
all 11255
imp 11256 89
imp 204 11257
all 11258
spec 11258 1 1883
spec 92 1 1883
mp 92 11260 11261
intro 11262
imp 360 9072
all 11264
imp 11265 89
all 11266
imp 11267 89
imp 436 11268
imp 11258 11269
all 11270
= 7 0
imp 11272 89
all 11273
imp 11274 89
imp 11275 491
all 11276
imp 11277 89
all 11278
imp 11279 89
imp 97 11280
ind 11258
* 6 112
s 11283
* 11284 1
* 238 0
s 11286
= 11285 11287
imp 11288 89
all 11289
imp 11290 89
imp 11275 11291
all 11292
spec 11278 0 1883
imp 97 186
imp 236 11295
spec 3014 0 3015
spec 11296 1 11297
mp 11275 11298 1883
mp 97 11299 2355
mp 180 3005 11300
intro 11301
dne 11302
intro 11303
gen 11304
mp 11293 11294 11305
intro 11306
intro 11307
mp 11281 11282 11308
spec 8274 5 8275
mp 102 11310 8277
mp 436 11311 1883
mp 204 1883 11312
= 7 618
imp 11314 89
all 11315
imp 11316 89
* 7751 17
s 11318
= 9082 11319
imp 11320 89
all 11321
imp 11322 89
imp 11317 11323
all 11324
imp 11325 89
all 11326
imp 11327 89
* 441 5
= 11329 9282
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
all 11334
* 571 5
= 11336 9293
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 950 11343
imp 9221 11344
imp 7749 11345
imp 1266 11346
imp 7335 7799
imp 302 11348
all 11349
* 742 5
s 9318
= 11351 11352
imp 11353 89
all 11354
imp 11355 89
imp 11356 89
all 11357
imp 11358 89
imp 436 11359
imp 7880 11360
imp 11350 11361
imp 7795 11362
all 11363
= 59 747
imp 11365 89
all 11366
imp 11367 89
imp 421 11368
imp 302 11369
all 11370
* 775 5
* 7068 1
s 11373
= 11372 11374
imp 11375 89
all 11376
imp 11377 89
imp 11378 89
all 11379
imp 11380 89
imp 436 11381
imp 432 11382
imp 11371 11383
imp 2489 11384
all 11385
all 11386
spec 457 112 1883
spec 11387 17 11388
spec 11364 17 11389
spec 11347 5 11390
mp 417 11391 1883
mp 428 11392 1883
spec 92 17 1883
mp 2190 11393 11394
mp 797 11395 1883
= 7 620
imp 11397 89
all 11398
imp 11399 89
* 9423 17
s 11401
= 9451 11402
imp 11403 89
all 11404
imp 11405 89
imp 11400 11406
all 11407
imp 11408 89
all 11409
imp 11410 89
= 7 846
imp 11412 89
all 11413
imp 11414 89
* 8024 1
* 8055 17
s 11417
= 11416 11418
imp 11419 89
all 11420
imp 11421 89
imp 11415 11422
all 11423
imp 11424 89
all 11425
imp 11426 89
* 127 11402
+ 11428 17
* 9423 11429
s 11430
= 9451 11431
imp 11432 89
all 11433
imp 11434 89
imp 11400 11435
all 11436
* 17 9282
+ 11438 1
spec 11425 11439 1883
* 775 1
= 11441 5
imp 11442 89
all 11443
imp 11444 89
s 9528
* 9131 11446
* 112 11446
+ 11448 5
* 7751 11449
s 11450
= 1 11431
* 9423 1
s 11453
* 127 11454
+ 11455 1
* 9423 11456
s 11457
* 9425 11454
= 11458 11459
* 8055 1
s 11461
* 5 11462
+ 11463 1
* 8055 11464
s 11465
* 8055 5
s 11467
* 11468 11462
= 11466 11469
all 11470
spec 468 7751 1883
spec 11471 112 11472
spec 11460 5 11473
refl 11451
law 11475
subst 11452 11451 11447 11474 11476
= 1 127
imp 11478 89
* 9425 11402
= 9451 11480
imp 11481 89
all 11482
imp 11483 89
* 8055 252
s 11485
= 11441 11486
imp 11487 89
all 11488
imp 11489 89
* 11486 5
= 11441 11491
imp 11492 89
all 11493
imp 11494 89
imp 11490 11495
= 9375 17
imp 11497 89
all 11498
imp 11499 89
= 9375 69
imp 11501 89
all 11502
imp 11503 89
imp 11500 11504
all 11505
* 193 569
s 11507
spec 322 11508 1883
spec 11506 9131 11509
spec 11496 11446 11510
= 11416 11486
imp 11512 89
all 11513
imp 11514 89
imp 1340 11515
spec 11516 1 1883
spec 209 127 9019
spec 325 1 1883
spec 324 127 11519
mp 11400 11520 1883
mp 2789 11518 11521
mp 11479 11522 1883
mp 1418 11517 11523
mp 9455 11511 11524
mp 11484 1883 11525
intro 11526
* 8055 112
s 11528
* 11486 11529
= 11416 11530
imp 11531 89
all 11532
imp 11533 89
subst 3610 1 127 1883 3612
* 846 747
s 11536
* 11537 1
= 11538 5
imp 11539 89
all 11540
imp 11541 89
* 11446 9131
= 1 11480
* 9425 1
* 1 9425
= 11545 11546
spec 66 9131 1883
spec 11547 11446 11548
refl 11447
law 11550
subst 11544 11447 11543 11549 11551
* 7038 1
= 11553 11402
imp 11554 89
all 11555
imp 11556 89
= 11538 11529
imp 11558 89
all 11559
imp 11560 89
* 11529 5
= 11538 11562
imp 11563 89
all 11564
imp 11565 89
imp 11561 11566
* 2498 780
s 11568
* 11569 1
= 11570 17
imp 11571 89
all 11572
imp 11573 89
= 11570 69
imp 11575 89
all 11576
imp 11577 89
imp 11574 11578
all 11579
spec 322 7009 1883
spec 11580 11446 11581
spec 11567 9131 11582
* 7009 17
= 11584 11446
spec 11555 17 1883
mp 11585 11586 1883
intro 11587
mp 11557 11583 11588
subst 11542 11543 11447 11552 11589
subst 11534 127 1 11535 11590
mp 11484 1883 11591
intro 11592
mp 11479 11527 11593
intro 11594
dne 11595
subst 11445 11447 11451 11477 11596
intro 11597
gen 11598
mp 11437 11440 11599
intro 11600
mp 11427 1883 11601
intro 11602
gen 11603
mp 11332 1883 11604
intro 11605
dne 11606
mp 11411 1883 11607
intro 11608
gen 11609
mp 11335 11396 11610
intro 11611
dne 11612
mp 11328 1883 11613
intro 11614
gen 11615
mp 11256 11313 11616
intro 11617
dne 11618
intro 11619
intro 11620
gen 11621
mp 11271 11309 11622
mp 11259 11263 11623
intro 11624
intro 11625
gen 11626
gen 11627
mp 500 11252 11628
intro 11629
s 148
* 17 11631
+ 11632 5
* 112 11633
s 11634
= 11635 1
* 17 17
* 5 11637
* 1 11638
+ 5962 10347
+ 11639 11640
+ 51 11641
s 406
* 11643 11631
= 1 11644
= 11644 1
+ 51 10347
+ 51 5962
* 11647 11648
+ 51 10325
+ 51 10323
* 11650 11651
= 11652 1
+ 11639 10347
+ 11648 11654
* 5 10328
+ 11656 10325
+ 11651 11657
= 11658 1
+ 5962 11654
+ 51 11660
+ 10323 11657
+ 51 11662
= 11663 289
+ 11656 1
+ 10323 11665
+ 10323 1
+ 11656 11667
= 11666 11668
+ 6131 8
+ 6131 1
+ 5 11671
= 11670 11672
all 11673
spec 34 5962 1883
spec 11674 11639 11675
spec 11669 10347 11676
refl 11661
law 11678
subst 11664 11660 11641 11677 11679
+ 11651 1
+ 51 11667
= 11681 11682
+ 9868 1
= 11684 11158
all 11685
spec 23 51 1883
spec 11686 5962 11687
spec 11683 11654 11688
subst 11659 11661 11642 11680 11689
* 51 11648
* 10347 11648
+ 11691 11692
* 51 11651
* 10325 11651
+ 11694 11695
= 11696 1
+ 11648 11692
+ 11651 11695
= 11699 11681
= 11695 1
+ 10347 11639
+ 10325 1
+ 1 10325
= 11703 11704
spec 15 10347 1883
spec 11705 11639 11706
* 10347 5962
+ 10632 11708
* 10325 51
* 10325 10323
+ 11710 11711
= 11712 1
+ 10347 11708
+ 10325 11711
= 11715 11703
= 11711 1
* 1 11637
* 5 11718
* 5 10327
* 17 11720
= 11721 1
* 64 11637
spec 10641 11637 10642
* 59 11637
* 69 10327
* 1 10327
= 11726 11727
= 70 5962
spec 66 5 1883
spec 11729 1 11730
refl 11725
law 11732
subst 11728 59 64 11731 11733
= 1 11726
* 148 1
* 112 59
= 11736 11737
all 11738
spec 86 5 1883
spec 11739 1 11740
spec 84 11637 11741
subst 11735 11725 11719 11742 11733
subst 11722 11725 11723 11734 11743
subst 11722 11723 11639 11724 11744
* 17 5962
* 5 11746
* 112 10323
* 17 11748
= 11749 70
= 11748 1
* 5962 17
* 10323 1
* 5 311
= 11753 11754
spec 85 17 4530
spec 11755 17 11756
* 70 17
* 148 112
= 11759 1113
= 311 1113
spec 66 17 1883
spec 11761 1 11762
refl 11758
law 11764
subst 11760 70 5962 11763 11765
= 1 11759
spec 10571 1 10572
spec 11738 17 11768
subst 11767 11758 11746 11769 11765
subst 11751 11758 11752 11766 11770
subst 11751 11752 11718 11757 11771
refl 11747
law 11773
subst 11750 11746 11718 11772 11774
* 17 311
= 10659 11776
spec 11739 17 11740
spec 11777 5962 11778
subst 11717 11747 11719 11775 11779
subst 11717 11719 11639 11745 11780
refl 11714
law 11782
subst 11716 11708 11639 11781 11783
+ 1 11711
= 11712 11785
spec 53 10347 1883
refl 11709
law 11788
subst 11786 10632 10347 11787 11789
subst 11713 11714 11702 11784 11790
* 10325 289
+ 11710 10659
= 11792 11793
* 10349 8
* 10349 5
+ 11796 10568
= 11795 11797
all 11798
spec 74 10347 1883
spec 11799 51 11800
spec 11794 5962 11801
subst 11701 11709 11702 11791 11802
subst 11701 11702 11654 11707 11803
refl 11698
law 11805
subst 11700 11692 11654 11804 11806
+ 1 11695
= 11696 11808
= 11694 1
* 51 51
* 51 5962
+ 11811 11812
* 51 10323
+ 11811 11814
= 11815 1
+ 51 11812
+ 51 11814
= 11818 289
spec 56 5962 1883
refl 11817
law 11821
subst 11819 11812 5962 11820 11822
+ 1 11814
= 11815 11824
spec 56 51 1883
refl 11813
law 11827
subst 11825 11811 51 11826 11828
subst 11816 11817 11648 11823 11829
* 51 289
+ 11811 55
= 11831 11832
spec 11127 51 11128
spec 11833 5962 11834
subst 11810 11813 11648 11830 11835
refl 11693
law 11837
subst 11809 11691 11648 11836 11838
subst 11697 11698 11655 11807 11839
* 11650 1
+ 55 10659
= 11841 11842
spec 9872 10347 9873
spec 11843 11648 11844
subst 11653 11693 11655 11840 11845
subst 11653 11655 11642 11690 11846
* 11647 459
* 11650 11631
= 11849 11841
= 11631 1
+ 5962 51
+ 1 10323
= 11667 11853
spec 15 5962 1883
spec 11854 51 11855
s 5962
+ 10323 51
= 1 11858
= 11858 1
+ 5962 0
s 11861
+ 10323 0
s 11863
= 11864 193
add0 5962
law 11866
refl 11862
law 11868
subst 11865 11861 5962 11867 11869
addS 5962 0
law 11871
subst 11860 11862 11857 11870 11872
refl 11852
law 11874
subst 11859 11852 11857 11873 11875
= 11631 193
refl 459
law 11878
subst 11877 70 5962 11763 11879
subst 11851 11857 11852 11876 11880
subst 11851 11852 11648 11856 11881
refl 11848
law 11883
subst 11850 459 11648 11882 11884
* 1 11631
= 11644 11886
= 11643 1
+ 10347 51
spec 11705 51 11706
s 10347
+ 10325 51
= 1 11892
= 11892 1
+ 10347 0
s 11895
+ 10325 0
s 11897
= 11898 193
add0 10347
law 11900
refl 11896
law 11902
subst 11899 11895 10347 11901 11903
addS 10347 0
law 11905
subst 11894 11896 11891 11904 11906
refl 11889
law 11908
subst 11893 11889 11891 11907 11909
= 11643 193
spec 11761 5 11762
refl 464
law 11913
subst 11911 69 10347 11912 11914
subst 11888 11891 11889 11910 11915
subst 11888 11889 11647 11890 11916
refl 465
law 11918
subst 11887 464 11647 11917 11919
subst 11646 11848 11649 11885 11920
subst 11646 11649 11642 11847 11921
subst 11645 465 11642 11922 11919
+ 11641 51
+ 10323 10325
+ 11656 11925
+ 11926 51
= 11927 1
+ 51 11640
+ 11639 11929
+ 11656 289
+ 51 11665
= 11931 11932
* 17 10352
+ 11934 8
+ 11934 1
+ 5 11936
= 11935 11937
all 11938
spec 34 11639 1883
spec 11939 51 11940
spec 11933 11640 11941
+ 11640 51
+ 11639 11943
+ 11925 51
+ 11656 11945
= 11946 11665
= 11945 1
+ 5962 11647
+ 10323 289
= 11950 11682
spec 11674 51 11675
spec 11951 10347 11952
+ 5962 11889
+ 10323 11892
= 11955 11667
refl 11954
law 11957
subst 11956 11889 11647 11890 11958
+ 11925 1
+ 10323 11703
= 11960 11961
+ 6131 5
+ 11963 1
= 11964 11670
all 11965
spec 23 5962 1883
spec 11966 10347 11967
spec 11962 51 11968
subst 11948 11954 11949 11959 11969
subst 11948 11949 11929 11953 11970
refl 11944
law 11972
subst 11947 11943 11929 11971 11973
+ 11926 1
+ 11656 11960
= 11975 11976
+ 11934 5
+ 11978 1
= 11979 11935
all 11980
spec 23 11639 1883
spec 11981 11640 11982
spec 11977 51 11983
subst 11928 11944 11930 11974 11984
subst 11928 11930 11642 11942 11985
s 11641
= 1 11927
+ 11641 0
s 11989
+ 11926 0
s 11991
= 11992 193
add0 11641
law 11994
refl 11990
law 11996
subst 11993 11989 11641 11995 11997
addS 11641 0
law 11999
subst 11928 11990 11987 11998 12000
refl 11924
law 12002
subst 11988 11924 11987 12001 12003
= 11635 193
= 11634 1
* 1 10347
+ 12007 5
+ 1 12008
* 17 12009
* 5 10325
+ 12011 17
+ 5 12012
* 112 12013
= 12014 1
* 17 12008
+ 70 12016
* 112 12012
+ 148 12018
= 12019 1
+ 5962 12016
+ 10323 12018
= 12022 11667
= 12018 1
* 17 12007
+ 12025 69
* 112 12011
+ 12027 406
= 12028 1
+ 11639 69
+ 11656 406
= 12031 11665
refl 12030
law 12033
subst 12032 69 10347 11912 12034
+ 1 406
= 12028 12036
= 12027 1
* 17 10347
* 1 12039
* 5 11021
= 12041 59
= 11021 1
* 10347 17
spec 11777 17 11778
* 69 17
= 11027 1113
refl 12046
law 12048
subst 12047 69 10347 11912 12049
= 1 11027
* 406 1
* 112 70
= 12052 12053
spec 10571 5 10572
spec 12054 17 12055
subst 12051 12046 12039 12056 12049
subst 12043 12046 12044 12050 12057
subst 12043 12044 11638 12045 12058
refl 12040
law 12060
subst 12042 12039 11638 12059 12061
* 5962 10347
spec 11755 10347 11756
* 70 10347
* 148 10325
= 12066 10326
refl 12065
law 12068
subst 12067 70 5962 11763 12069
= 1 12066
spec 11738 10347 11768
subst 12071 12065 12025 12072 12069
subst 12038 12065 12063 12070 12073
subst 12038 12063 12040 12064 12074
subst 12038 12040 11639 12062 12075
refl 12026
law 12077
subst 12037 12025 11639 12076 12078
subst 12029 12030 11654 12035 12079
+ 12011 1
* 112 12081
+ 12027 311
= 12082 12083
spec 10541 12007 10542
spec 12084 5 12085
subst 12024 12026 11654 12080 12086
refl 12021
law 12088
subst 12023 12016 11654 12087 12089
+ 1 12018
= 12019 12091
refl 12017
law 12093
subst 12092 70 5962 11763 12094
subst 12020 12021 11660 12090 12095
spec 10541 1 10542
spec 9720 12008 12097
subst 12015 12017 11660 12096 12098
subst 12015 11660 11641 11677 12099
= 11634 311
= 11633 1
+ 12008 1
+ 12012 5
= 12104 1
+ 12007 13
+ 12011 8
+ 5 12081
= 12107 12108
* 17 10349
+ 12110 8
+ 12110 1
+ 5 12112
= 12111 12113
all 12114
spec 34 12007 1883
spec 12115 1 12116
spec 12109 5 12117
+ 12007 8
+ 12011 18
= 12120 12081
refl 12119
law 12122
subst 12121 8 13 9910 12123
+ 12012 1
+ 12011 25
= 12125 12126
+ 12110 5
+ 12128 1
= 12129 12111
all 12130
spec 23 12007 1883
spec 12131 5 12132
spec 12127 1 12133
subst 12105 12119 12106 12124 12134
subst 12105 12106 12009 12118 12135
= 11633 13
= 11632 1
* 5 11648
* 17 11651
= 12140 1
+ 5 12007
spec 9045 12007 9046
* 5 5962
+ 9704 12144
* 17 10323
+ 9707 12146
= 12147 1
+ 5 12144
+ 17 12146
= 12150 25
= 12146 1
* 64 17
spec 10641 17 10642
* 59 17
* 69 112
= 12156 1113
refl 12155
law 12158
subst 12157 59 64 11731 12159
= 1 12156
spec 84 17 11741
subst 12161 12155 12144 12162 12159
subst 12152 12155 12153 12160 12163
subst 12152 12153 12007 12154 12164
refl 12149
law 12166
subst 12151 12144 12007 12165 12167
+ 1 12146
= 12147 12169
refl 12145
law 12171
subst 12170 9704 5 4333 12172
subst 12148 12149 12142 12168 12173
spec 9736 5962 9737
subst 12141 12145 12142 12174 12175
subst 12141 12142 12008 12143 12176
= 11632 70
refl 460
law 12179
subst 12178 459 11648 11882 12180
subst 12138 12139 12008 12177 12181
refl 461
law 12183
subst 12137 460 12008 12182 12184
subst 12102 12103 12009 12136 12185
refl 462
law 12187
subst 12101 461 12009 12186 12188
subst 12006 12010 11641 12100 12189
refl 463
law 12191
subst 12005 462 11641 12190 12192
subst 11636 11987 11924 12004 12193
subst 11636 11924 11642 11986 12194
subst 11636 11642 465 11923 12195
gen 12196
gen 12197
gen 12198
mp 469 11630 12199
intro 12200
* 6382 5
* 7009 1
s 12203
= 12202 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
all 12209
imp 12210 89
= 58 252
imp 12212 89
all 12213
spec 7748 193 1883
spec 293 1 1883
mp 293 12215 12216
= 113 127
imp 12218 89
all 12219
imp 12220 89
imp 692 186
imp 2485 12222
spec 3014 17 3015
spec 12223 112 12224
+ 193 5
= 12226 17
spec 478 5 1883
+ 6 17
= 12229 1
+ 51 13
+ 168 5
= 1 12232
= 12232 1
+ 4599 5
= 12235 1
+ 51 18
= 12237 289
refl 11158
law 12239
subst 12238 8 13 9910 12240
+ 4599 1
+ 51 25
= 12242 12243
spec 11686 5 11687
spec 12244 1 12245
subst 12236 11158 12231 12241 12246
= 12232 13
= 168 1
+ 5 51
spec 9045 51 9046
= 1 4627
= 4627 1
+ 5 0
s 12254
= 4635 193
add0 5
law 12257
refl 12255
law 12259
subst 12256 12254 5 12258 12260
addS 5 0
law 12262
subst 12253 12255 6 12261 12263
refl 12250
law 12265
subst 12252 12250 6 12264 12266
subst 12249 12250 9868 12251 12267
refl 7
law 12269
subst 12248 6 9868 12268 12270
subst 12234 11684 12231 12247 12271
subst 12233 7 12231 12272 12270
+ 289 5
spec 11686 1 11687
spec 11685 5 12275
= 12229 42
= 6 1
+ 1 51
spec 15 1 1883
spec 14 51 12280
= 1 12250
= 12250 1
+ 1 0
s 12284
= 12255 193
add0 1
law 12287
refl 12285
law 12289
subst 12286 12284 1 12288 12290
addS 1 0
law 12292
subst 12283 12285 193 12291 12293
refl 12279
law 12295
subst 12282 12279 193 12294 12296
subst 12278 12279 289 12281 12297
refl 12226
law 12299
subst 12277 193 289 12298 12300
subst 12230 12274 12231 12276 12301
subst 12230 12231 7 12273 12302
subst 12230 7 17 1883 12303
mp 12227 12228 12304
intro 12305
mp 480 12225 12306
mp 12221 12307 1883
mp 950 12217 12308
* 7902 5
s 11553
= 12310 12311
imp 12312 89
all 12313
imp 12314 89
imp 12315 89
all 12316
imp 12317 89
* 6382 1
* 6381 6381
* 6381 12320
s 12321
= 12319 12322
imp 12323 89
all 12324
= 289 6381
imp 12326 89
all 12327
imp 12328 89
spec 404 437 1883
= 289 625
imp 12331 89
all 12332
imp 12333 89
imp 302 12334
imp 9229 12335
spec 309 168 1883
spec 12336 252 12337
mp 9225 12338 9260
mp 7795 12339 1883
mp 12329 12330 12340
* 620 747
s 12342
* 12343 5
s 11538
= 12344 12345
imp 12346 89
all 12347
imp 12348 89
imp 12349 89
all 12350
imp 12351 89
* 618 17
* 618 7901
* 12353 12354
+ 12355 5
* 7902 12356
= 12357 12311
imp 12358 89
all 12359
imp 12360 89
* 356 6381
* 3931 12362
+ 12363 1
spec 12350 12364 1883
* 6382 12364
* 7009 12363
s 12367
= 12366 12368
spec 12359 12363 1883
= 12357 1
* 6382 12363
+ 12372 12319
* 7902 12355
+ 12374 12310
= 12375 1
+ 12372 12322
* 7901 7901
* 7901 12378
s 12379
+ 12374 12380
= 12381 1
* 570 12363
s 12383
+ 12372 12384
* 6947 12355
s 12386
+ 12374 12387
= 12388 1
+ 6382 570
* 12390 12363
s 12391
+ 7902 6947
* 12393 12355
s 12394
* 1 12355
s 12396
= 12395 12397
= 1 7038
= 7038 1
+ 356 168
* 12401 569
s 12402
+ 618 356
* 12404 576
s 12405
= 12406 1
+ 6381 570
s 12408
= 1 12393
+ 7902 1
+ 7901 1
s 12412
= 12411 12413
spec 11 6381 1883
spec 12414 570 12415
refl 12390
law 12417
subst 12410 12390 12409 12416 12418
= 12406 193
* 12404 1
+ 628 361
= 12421 12422
+ 620 5
* 12424 1
+ 8503 59
= 12425 12426
all 12427
spec 80 356 1883
spec 12428 168 12429
spec 12423 569 12430
refl 12403
law 12432
subst 12420 12402 12408 12431 12433
subst 12407 12409 12390 12419 12434
s 4422
= 7038 12436
+ 356 17
s 12438
= 1 12404
addS 356 17
law 12441
refl 12401
law 12443
subst 12440 12401 12439 12442 12444
= 620 193
+ 618 112
= 1 12447
refl 12438
law 12449
subst 12448 12438 127 1883 12450
refl 618
law 12452
subst 12446 127 12438 12451 12453
subst 9879 12439 12401 12445 12454
refl 7009
law 12456
subst 12437 618 12401 12455 12457
subst 12400 12403 12390 12435 12458
subst 12399 7009 12390 12459 12457
refl 12392
law 12461
subst 12398 12390 7009 12460 12462
+ 12372 12383
s 12464
+ 12374 12386
s 12466
= 12467 193
= 1 12394
* 12393 1
* 7902 1
* 6947 1
+ 12471 12472
= 12470 12473
+ 12343 5
* 12475 1
* 12343 1
+ 12477 59
= 12476 12478
all 12479
spec 80 6382 1883
spec 12480 570 12481
spec 12474 12363 12482
refl 12391
law 12484
subst 12469 12391 12464 12483 12485
refl 12465
law 12487
subst 12468 12464 12391 12486 12488
addS 12372 12383
law 12490
subst 12389 12465 12392 12489 12491
subst 12389 12392 12368 12463 12492
+ 12374 193
= 12381 12494
= 1 12386
= 12386 1
* 168 3931
* 569 12362
* 12498 12499
* 576 12354
* 1 12501
= 12502 12379
* 356 12353
= 1 12504
= 12504 1
* 168 5
* 356 12507
* 356 17
* 618 12509
= 12510 628
refl 12508
law 12512
subst 12511 12507 569 1883 12513
+ 12011 10323
+ 10347 12515
+ 5 12516
= 1 12510
= 12510 1
+ 5 10347
* 4601 12520
* 4657 10330
= 12522 1
+ 12520 12515
+ 10330 1
+ 17 11703
= 12525 12526
spec 9610 10347 9611
spec 12527 12515 12528
* 51 12520
* 112 12520
+ 12530 12531
* 51 10330
* 127 10330
+ 12533 12534
= 12535 1
+ 12520 12531
+ 10330 12534
= 12538 12525
= 12534 1
+ 10323 12011
+ 1 6131
= 11671 12542
spec 15 10323 1883
spec 12543 12011 12544
* 112 10347
+ 148 12546
* 127 10325
+ 146 12548
= 12549 1
+ 10323 12546
+ 6131 12548
= 12552 11671
= 12548 1
* 5 406
* 17 4240
= 12556 70
refl 12555
law 12558
subst 12557 406 10325 10728 12559
* 10323 17
* 6131 1
* 17 3775
= 12562 12563
spec 11739 112 11740
spec 12564 17 12565
* 148 17
* 146 112
= 12568 1113
refl 12567
law 12570
subst 12569 148 10323 11056 12571
= 1 12568
* 146 1
* 127 70
= 12574 12575
spec 4548 5 4549
spec 12576 17 12577
subst 12573 12567 12546 12578 12571
subst 12554 12567 12561 12572 12579
subst 12554 12561 12555 12566 12580
subst 12554 12555 12011 12560 12581
refl 12551
law 12583
subst 12553 12546 12011 12582 12584
+ 1 12548
= 12549 12586
refl 12547
law 12588
subst 12587 148 10323 11056 12589
subst 12550 12551 12541 12585 12590
* 127 25
+ 146 3775
= 12592 12593
* 252 8
+ 4544 3780
= 12595 12596
all 12597
spec 74 112 1883
spec 12598 5 12599
spec 12594 10347 12600
subst 12540 12547 12541 12591 12601
subst 12540 12541 12515 12545 12602
refl 12537
law 12604
subst 12539 12531 12515 12603 12605
+ 1 12534
= 12535 12607
= 12533 1
* 51 10347
+ 218 12610
+ 5345 11102
= 12612 1
+ 5 12610
+ 17 11102
= 12615 25
spec 56 10347 1883
refl 12614
law 12618
subst 12616 12610 10347 12617 12619
+ 1 11102
= 12612 12621
refl 12611
law 12623
subst 12622 218 5 11116 12624
subst 12613 12614 12520 12620 12625
spec 11123 10347 11129
subst 12609 12611 12520 12626 12627
refl 12532
law 12629
subst 12608 12530 12520 12628 12630
subst 12536 12537 12524 12606 12631
spec 11223 12520 11224
subst 12523 12532 12524 12632 12633
subst 12523 12524 12517 12529 12634
* 4601 12507
* 4657 12509
= 12637 11221
= 12509 1
* 4599 5
* 4601 17
= 12641 1
+ 218 69
+ 5345 406
= 12644 1
+ 5 69
+ 17 406
= 12647 25
refl 12646
law 12649
subst 12648 69 10347 11912 12650
= 12644 12036
refl 12643
law 12653
subst 12652 218 5 11116 12654
subst 12645 12646 12520 12651 12655
= 11203 11206
spec 9872 17 9873
spec 12657 5 12658
subst 12642 12643 12520 12656 12659
= 12509 5962
refl 12507
law 12662
subst 12661 168 4599 4647 12663
subst 12639 12640 12520 12660 12664
refl 12636
law 12666
subst 12638 12507 12520 12665 12667
* 1 12509
= 12510 12669
subst 12670 356 4601 10702 12513
subst 12519 12636 12521 12668 12671
subst 12519 12521 12517 12635 12672
subst 12518 12508 12517 12673 12513
+ 5 10323
* 4599 12675
+ 17 6131
* 4601 12677
= 12678 1
+ 10347 12011
+ 12675 12680
+ 10325 12110
+ 12677 12682
= 12683 1
+ 10323 12680
+ 5 12685
+ 6131 12682
+ 17 12687
= 12688 25
= 12687 1
+ 10347 12541
+ 6131 12110
+ 10325 12692
= 12693 11703
refl 12691
law 12695
subst 12694 12541 12515 12545 12696
+ 6131 11703
+ 10325 11671
= 12698 12699
+ 854 8
+ 854 1
+ 5 12702
= 12701 12703
all 12704
spec 34 10323 1883
spec 12705 10347 12706
spec 12700 12011 12707
subst 12690 12691 12516 12697 12708
refl 12686
law 12710
subst 12689 12685 12516 12709 12711
+ 12677 1
+ 17 11671
= 12713 12714
spec 9610 10323 9611
spec 12715 12680 12716
subst 12684 12686 12517 12712 12717
* 51 12675
* 17 12675
+ 12719 12720
* 51 12677
* 112 12677
+ 12722 12723
= 12724 1
+ 12675 12720
+ 12677 12723
= 12727 12713
= 12723 1
+ 69 12146
* 112 6131
+ 406 12731
= 12732 1
+ 10347 12146
+ 10325 12731
= 12735 11703
= 12731 1
* 10347 112
spec 11777 112 11778
* 406 127
= 12740 3697
refl 12156
law 12742
subst 12741 69 10347 11912 12743
= 1 12740
spec 12054 112 12055
subst 12745 12156 12146 12746 12743
subst 12737 12156 12738 12744 12747
subst 12737 12738 12011 12739 12748
refl 12734
law 12750
subst 12736 12146 12011 12749 12751
+ 1 12731
= 12732 12753
refl 12730
law 12755
subst 12754 69 10347 11912 12756
subst 12733 12734 12680 12752 12757
* 112 25
+ 406 311
= 12759 12760
spec 10541 5 10542
spec 12761 10323 12762
subst 12729 12730 12680 12758 12763
refl 12726
law 12765
subst 12728 12720 12680 12764 12766
+ 1 12723
= 12724 12768
= 12722 1
+ 218 11814
* 51 6131
+ 5345 12772
= 12773 1
+ 5 11814
+ 17 12772
= 12776 25
spec 56 10323 1883
refl 12775
law 12779
subst 12777 11814 10323 12778 12780
+ 1 12772
= 12773 12782
refl 12771
law 12784
subst 12783 218 5 11116 12785
subst 12774 12775 12675 12781 12786
spec 11123 10323 11129
subst 12770 12771 12675 12787 12788
refl 12721
law 12790
subst 12769 12719 12675 12789 12791
subst 12725 12726 12681 12767 12792
spec 12657 12675 12658
subst 12679 12721 12681 12793 12794
subst 12679 12681 12517 12718 12795
* 4599 3931
* 4601 12353
= 12798 11203
= 12353 1
* 4601 5
* 4657 17
= 12802 1
+ 218 148
+ 5345 146
= 12805 1
+ 5 148
+ 17 146
= 12808 25
refl 12807
law 12810
subst 12809 148 10323 11056 12811
+ 1 146
= 12805 12813
refl 12804
law 12815
subst 12814 218 5 11116 12816
subst 12806 12807 12675 12812 12817
spec 11223 5 11224
subst 12803 12804 12675 12818 12819
= 12353 5962
refl 3931
law 12822
subst 12821 356 4601 10702 12823
subst 12800 12801 12675 12820 12824
refl 12797
law 12826
subst 12799 3931 12675 12825 12827
* 1 12353
= 12504 12829
refl 12498
law 12831
subst 12830 168 4599 4647 12832
subst 12506 12797 12676 12828 12833
subst 12506 12676 12517 12796 12834
subst 12506 12517 12508 12674 12835
subst 12506 12508 6381 12514 12836
subst 12505 12498 6381 12837 12832
* 7901 1
= 12839 12379
= 1 12501
= 12501 1
* 569 356
* 12843 6381
* 576 618
* 12845 7901
* 1 7901
= 12846 12847
* 576 1
= 12849 4422
spec 66 569 1883
spec 12850 356 12851
refl 12844
law 12853
subst 12848 12843 6381 12852 12854
= 1 12846
* 12845 1
* 576 628
= 12857 12858
* 747 5
* 12860 1
* 747 59
= 12861 12862
all 12863
spec 86 569 1883
spec 12864 356 12865
spec 12859 6381 12866
subst 12856 12844 12499 12867 12854
subst 12842 12844 12320 12855 12868
refl 12499
law 12870
subst 12841 12499 12320 12869 12871
refl 12321
law 12873
subst 12840 12320 12499 12872 12874
subst 12503 6381 12498 12838 12875
* 12353 1
* 6947 12877
* 12504 12849
= 12878 12879
* 6993 59
* 747 1
* 625 12882
= 12881 12883
all 12884
* 5259 59
* 1086 70
= 12886 12887
all 12888
all 12889
spec 412 168 1883
spec 12890 569 12891
spec 12885 3931 12892
spec 12880 12362 12893
subst 12497 12500 12321 12876 12894
refl 12383
law 12896
subst 12496 12383 12321 12895 12897
refl 12377
law 12899
subst 12495 12321 12383 12898 12900
subst 12382 12385 12368 12493 12901
+ 12374 1
= 12375 12903
refl 12373
law 12905
subst 12904 12319 12322 1883 12906
subst 12376 12377 12368 12902 12907
+ 12355 1
* 7902 12909
+ 12374 12471
= 12910 12911
* 12343 8
+ 12344 12477
= 12913 12914
all 12915
spec 74 6382 1883
spec 12916 12363 12917
spec 12912 1 12918
subst 12371 12373 12368 12908 12919
mp 12369 12370 12920
intro 12921
mp 12361 12365 12922
intro 12923
mp 12352 1883 12924
intro 12925
gen 12926
mp 12325 12341 12927
intro 12928
dne 12929
mp 12318 1883 12930
intro 12931
gen 12932
mp 12214 12309 12933
intro 12934
dne 12935
mp 12211 1883 12936
intro 12937
gen 12938
mp 435 1883 12939
intro 12940
dne 12941
intro 12942
intro 12943
intro 12944
intro 12945
gen 12946
gen 12947
gen 12948
gen 12949
mp 458 12201 12950
intro 12951
* 4240 69
= 12953 1
* 112 83
* 112 69
* 127 12956
= 12957 1
* 112 10640
* 146 148
= 1 12960
spec 12576 70 12577
refl 408
law 12963
subst 12961 408 12959 12962 12964
= 12957 3775
= 12956 1
* 17 148
= 1 12968
= 12968 1
= 12968 70
refl 10640
law 12972
subst 12971 70 5962 11763 12973
subst 12970 12144 12007 12165 12974
subst 12969 10640 12007 12975 12973
* 17 64
= 12546 1
* 1 69
= 12555 59
refl 12979
law 12981
subst 12980 69 10347 11912 12982
* 5962 5
spec 11755 5 11756
* 70 5
= 12567 5962
refl 12986
law 12988
subst 12987 70 5962 11763 12989
= 1 12567
spec 11738 5 11768
subst 12991 12986 12977 12992 12989
subst 12978 12986 12984 12990 12993
subst 12978 12984 12979 12985 12994
subst 12978 12979 12007 12983 12995
= 12956 311
refl 83
law 12998
subst 12997 59 64 11731 12999
subst 12967 12977 12007 12996 13000
subst 12967 12007 10640 12976 13001
refl 12955
law 13003
subst 12966 83 10640 13002 13004
subst 12958 12959 408 12965 13005
spec 11036 59 11037
subst 12954 12955 408 13006 13007
gen 13008
gen 13009
gen 13010
gen 13011
mp 413 12952 13012
intro 13013
spec 395 1 1883
mp 302 13015 1883
* 168 1
* 17 11637
s 13018
= 13017 13019
imp 13020 89
all 13021
imp 13022 89
s 59
* 6 13024
= 13025 399
spec 13021 13024 1883
s 64
* 193 13028
* 1 1
* 1 13030
s 13031
= 13029 13032
subst 2298 5 193 1883 2353
* 6 5
s 13035
* 6624 13036
= 13037 1
+ 13030 13031
+ 13030 13039
+ 13030 13040
+ 1 13041
+ 1 13042
+ 1 13043
+ 51 13044
+ 51 13045
* 193 193
* 193 13047
s 13048
* 6 6
* 6 13050
s 13051
= 1 13052
= 13052 1
+ 13045 51
+ 397 398
+ 397 13056
+ 397 13057
+ 5 13058
+ 5 13059
+ 5 13060
+ 51 13061
+ 13062 51
= 13063 1
+ 13044 51
+ 51 13065
+ 13061 51
+ 51 13067
= 13068 289
= 13067 1
+ 51 13043
+ 1 13071
spec 11159 13043 11161
+ 13043 51
+ 1 13074
+ 13060 51
+ 5 13076
= 13077 8
= 13076 1
+ 51 13042
+ 1 13080
spec 11159 13042 11161
+ 13042 51
+ 1 13083
+ 13059 51
+ 5 13085
= 13086 8
= 13085 1
+ 51 13041
+ 1 13089
spec 11159 13041 11161
+ 13041 51
+ 1 13092
+ 13058 51
+ 5 13094
= 13095 8
= 13094 1
+ 51 13040
+ 13030 13098
+ 397 289
+ 397 1
+ 51 13101
= 13100 13102
+ 11637 8
+ 11637 1
+ 5 13105
= 13104 13106
all 13107
spec 34 13030 1883
spec 13108 51 13109
spec 13103 13040 13110
+ 13040 51
+ 13030 13112
+ 13057 51
+ 397 13114
= 13115 13101
= 13114 1
+ 51 13039
+ 13030 13118
spec 13103 13039 13110
+ 13039 51
+ 13030 13121
+ 13056 51
+ 397 13123
= 13124 13101
= 13123 1
+ 51 13031
+ 13030 13127
spec 13103 13031 13110
+ 13031 51
+ 13030 13130
+ 398 51
+ 397 13132
= 13133 13101
+ 398 1
+ 1 398
= 13135 13136
spec 15 13031 1883
spec 13137 51 13138
refl 13131
law 13140
subst 13134 13130 13127 13139 13141
+ 13056 1
+ 397 13135
= 13143 13144
+ 11637 5
+ 13146 1
= 13147 13104
all 13148
spec 23 13030 1883
spec 13149 13031 13150
spec 13145 51 13151
subst 13126 13131 13128 13142 13152
subst 13126 13128 13118 13129 13153
refl 13122
law 13155
subst 13125 13121 13118 13154 13156
+ 13057 1
+ 397 13143
= 13158 13159
spec 13149 13039 13150
spec 13160 51 13161
subst 13117 13122 13119 13157 13162
subst 13117 13119 13098 13120 13163
refl 13113
law 13165
subst 13116 13112 13098 13164 13166
+ 13058 1
+ 397 13158
= 13168 13169
spec 13149 13040 13150
spec 13170 51 13171
subst 13097 13113 13099 13167 13172
subst 13097 13099 13089 13111 13173
refl 13093
law 13175
subst 13096 13092 13089 13174 13176
+ 13059 1
+ 5 13168
= 13178 13179
spec 22 13041 9653
spec 13180 51 13181
subst 13088 13093 13090 13177 13182
subst 13088 13090 13080 13091 13183
refl 13084
law 13185
subst 13087 13083 13080 13184 13186
+ 13060 1
+ 5 13178
= 13188 13189
spec 22 13042 9653
spec 13190 51 13191
subst 13079 13084 13081 13187 13192
subst 13079 13081 13071 13082 13193
refl 13075
law 13195
subst 13078 13074 13071 13194 13196
+ 13061 1
+ 5 13188
= 13198 13199
spec 22 13043 9653
spec 13200 51 13201
subst 13070 13075 13072 13197 13202
subst 13070 13072 13045 13073 13203
refl 13066
law 13205
subst 13069 13065 13045 13204 13206
+ 13062 1
+ 51 13198
= 13208 13209
spec 11686 13044 11687
spec 13210 51 13211
subst 13064 13066 13046 13207 13212
s 13045
= 1 13063
+ 13045 0
s 13216
+ 13062 0
s 13218
= 13219 193
add0 13045
law 13221
refl 13217
law 13223
subst 13220 13216 13045 13222 13224
addS 13045 0
law 13226
subst 13064 13217 13214 13225 13227
refl 13055
law 13229
subst 13215 13055 13214 13228 13230
= 13052 193
= 13051 1
+ 1 13030
+ 1 13234
+ 51 13235
* 289 13236
+ 5 397
+ 5 13238
+ 51 13239
* 9868 13240
= 13241 1
+ 1 13040
+ 13236 13243
+ 5 13057
+ 13240 13245
= 13246 1
+ 13235 13243
+ 51 13248
+ 13239 13245
+ 51 13250
= 13251 289
= 13250 1
+ 13234 13243
+ 1 13254
+ 13238 13245
+ 5 13256
= 13257 8
= 13256 1
+ 13030 13243
+ 1 13260
+ 397 13245
+ 5 13262
= 13263 8
+ 397 8
+ 5 13101
= 13265 13266
spec 13108 1 13109
spec 13267 13040 13268
refl 13261
law 13270
subst 13264 13260 13042 13269 13271
+ 13238 1
= 13273 13266
spec 22 13030 9653
spec 13274 13243 13275
subst 13259 13261 13043 13272 13276
refl 13255
law 13278
subst 13258 13254 13043 13277 13279
+ 13239 1
+ 5 13273
= 13281 13282
spec 22 13234 9653
spec 13283 13243 13284
subst 13253 13255 13044 13280 13285
refl 13249
law 13287
subst 13252 13248 13044 13286 13288
+ 13240 1
+ 51 13281
= 13290 13291
spec 11686 13235 11687
spec 13292 13243 13293
subst 13247 13249 13045 13289 13294
* 51 13236
* 1 13236
+ 13296 13297
* 51 13240
* 5 13240
+ 13299 13300
= 13301 1
+ 13236 13297
+ 13240 13300
= 13304 13290
= 13300 1
* 1 13235
+ 52 13307
* 5 13239
+ 9704 13309
= 13310 1
+ 1 13307
+ 5 13309
= 13313 8
= 13309 1
* 1 13234
+ 13030 13316
* 5 13238
+ 397 13318
= 13319 13101
* 5 8
+ 397 59
= 13321 13322
spec 73 1 9757
spec 13323 13030 13324
refl 13317
law 13326
subst 13320 13316 13039 13325 13327
spec 13323 13234 13324
subst 13315 13317 13040 13328 13329
refl 13312
law 13331
subst 13314 13307 13040 13330 13332
+ 1 13309
= 13310 13334
refl 13308
law 13336
subst 13335 52 1 9765 13337
subst 13311 13312 13243 13333 13338
spec 9772 13235 9773
subst 13306 13308 13243 13339 13340
refl 13303
law 13342
subst 13305 13297 13243 13341 13343
+ 1 13300
= 13301 13345
= 13299 1
* 51 13235
+ 11811 13348
* 51 13239
+ 11811 13350
= 13351 1
+ 51 13348
+ 51 13350
= 13354 289
= 13350 1
* 51 13234
+ 55 13357
* 51 13238
+ 218 13359
= 13360 1
+ 1 13357
+ 5 13359
= 13363 8
= 13359 1
* 51 13030
+ 55 13366
* 51 397
+ 218 13368
= 13369 1
+ 1 13366
+ 5 13368
= 13372 8
spec 56 13030 1883
refl 13371
law 13375
subst 13373 13366 13030 13374 13376
+ 1 13368
= 13369 13378
refl 13367
law 13380
subst 13379 55 1 10254 13381
subst 13370 13371 13234 13377 13382
spec 11127 1 11128
spec 11126 13030 13384
subst 13365 13367 13234 13383 13385
refl 13362
law 13387
subst 13364 13357 13234 13386 13388
+ 1 13359
= 13360 13390
refl 13358
law 13392
subst 13391 55 1 10254 13393
subst 13361 13362 13235 13389 13394
spec 11126 13234 13384
subst 13356 13358 13235 13395 13396
refl 13353
law 13398
subst 13355 13348 13235 13397 13399
+ 1 13350
= 13351 13401
refl 13349
law 13403
subst 13402 11811 51 11826 13404
subst 13352 13353 13236 13400 13405
spec 11833 13235 11834
subst 13347 13349 13236 13406 13407
refl 13298
law 13409
subst 13346 13296 13236 13408 13410
subst 13302 13303 13244 13344 13411
spec 9872 1 9873
spec 9871 13236 13413
subst 13242 13298 13244 13412 13414
subst 13242 13244 13045 13295 13415
* 289 13047
* 9868 13050
= 13418 9869
= 13050 1
* 289 289
* 9868 9868
= 13422 1
+ 289 13234
spec 11685 13234 12275
* 1 289
+ 11831 13426
* 51 9868
* 5 9868
+ 13428 13429
= 13430 1
+ 289 13426
+ 9868 13429
= 13433 11684
= 13429 1
+ 52 13030
+ 9704 397
+ 1 397
= 13437 13438
refl 13436
law 13440
subst 13439 52 1 9765 13441
spec 9772 1 9773
subst 13435 13436 13234 13442 13443
refl 13432
law 13445
subst 13434 13426 13234 13444 13446
+ 1 13429
= 13430 13448
= 13428 1
+ 11811 218
= 13451 1
+ 51 55
+ 51 218
= 13454 289
refl 13453
law 13456
subst 13455 55 1 10254 13457
+ 1 218
= 13451 13459
refl 11832
law 13461
subst 13460 11811 51 11826 13462
subst 13452 13453 289 13458 13463
spec 11833 1 11834
subst 13450 11832 289 13464 13465
refl 13427
law 13467
subst 13449 11831 289 13466 13468
subst 13431 13432 13424 13447 13469
spec 9871 289 13413
subst 13423 13427 13424 13470 13471
subst 13423 13424 13236 13425 13472
* 289 193
* 9868 6
= 13475 9869
refl 13474
law 13477
subst 13476 193 289 12298 13478
* 1 6
= 13050 13480
refl 13047
law 13482
subst 13481 193 289 12298 13483
subst 13420 13474 13421 13479 13484
subst 13420 13421 13236 13473 13485
refl 13417
law 13487
subst 13419 13047 13236 13486 13488
* 1 13050
= 13051 13490
refl 13048
law 13492
subst 13491 193 289 12298 13493
subst 13233 13417 13237 13489 13494
subst 13233 13237 13045 13416 13495
refl 13049
law 13497
subst 13232 13048 13045 13496 13498
subst 13054 13214 13055 13231 13499
subst 13054 13055 13046 13213 13500
subst 13053 13049 13046 13501 13498
+ 51 289
+ 51 13234
* 13503 13504
+ 51 9868
+ 51 13238
* 13506 13507
= 13508 1
+ 1 13243
+ 51 13510
+ 13504 13511
+ 5 13245
+ 51 13513
+ 13507 13514
= 13515 1
+ 13234 13511
+ 51 13517
+ 13238 13514
+ 51 13519
= 13520 289
= 13519 1
+ 13030 13511
+ 1 13523
+ 397 13514
+ 5 13525
= 13526 8
= 13525 1
+ 13030 13510
+ 51 13529
+ 397 13513
+ 51 13531
= 13532 289
= 13531 1
spec 13267 13243 13268
subst 13534 13261 13043 13272 13535
refl 13530
law 13537
subst 13533 13529 13043 13536 13538
spec 13103 13510 13110
subst 13528 13530 13071 13539 13540
refl 13524
law 13542
subst 13527 13523 13071 13541 13543
spec 13274 13511 13275
subst 13522 13524 13072 13544 13545
subst 13522 13072 13045 13073 13546
refl 13518
law 13548
subst 13521 13517 13045 13547 13549
+ 13507 1
+ 51 13273
= 13551 13552
spec 11686 13234 11687
spec 13553 13511 13554
subst 13516 13518 13046 13550 13555
* 51 13504
* 289 13504
+ 13557 13558
* 51 13507
* 9868 13507
+ 13560 13561
= 13562 1
+ 13504 13558
+ 13507 13561
= 13565 13551
= 13561 1
+ 1 13039
+ 13504 13568
+ 5 13056
+ 13507 13570
= 13571 1
+ 13234 13568
+ 51 13573
+ 13238 13570
+ 51 13575
= 13576 289
= 13575 1
+ 13030 13568
+ 1 13579
+ 397 13570
+ 5 13581
= 13582 8
spec 13267 13039 13268
refl 13580
law 13585
subst 13583 13579 13243 13584 13586
spec 13274 13568 13275
subst 13578 13580 13510 13587 13588
refl 13574
law 13590
subst 13577 13573 13510 13589 13591
spec 13553 13568 13554
subst 13572 13574 13511 13592 13593
* 1 13504
+ 13557 13595
* 5 13507
+ 13560 13597
= 13598 1
+ 13504 13595
+ 13507 13597
= 13601 13551
= 13597 1
+ 52 13316
+ 9704 13318
= 13605 1
+ 1 13316
+ 5 13318
= 13608 8
refl 13607
law 13610
subst 13609 13316 13039 13325 13611
+ 1 13318
= 13605 13613
refl 13604
law 13615
subst 13614 52 1 9765 13616
subst 13606 13607 13568 13612 13617
spec 9772 13234 9773
subst 13603 13604 13568 13618 13619
refl 13600
law 13621
subst 13602 13595 13568 13620 13622
+ 1 13597
= 13598 13624
= 13560 1
+ 11811 13357
+ 11811 13359
= 13628 1
+ 51 13357
+ 51 13359
= 13631 289
refl 13630
law 13633
subst 13632 13357 13234 13386 13634
= 13628 13390
refl 13627
law 13637
subst 13636 11811 51 11826 13638
subst 13629 13630 13504 13635 13639
spec 11833 13234 11834
subst 13626 13627 13504 13640 13641
refl 13596
law 13643
subst 13625 13557 13504 13642 13644
subst 13599 13600 13569 13623 13645
spec 9871 13504 13413
subst 13567 13596 13569 13646 13647
subst 13567 13569 13511 13594 13648
refl 13564
law 13650
subst 13566 13558 13511 13649 13651
+ 1 13561
= 13562 13653
refl 13559
law 13655
subst 13654 13557 13504 13642 13656
subst 13563 13564 13512 13652 13657
* 13506 1
+ 55 9869
= 13659 13660
spec 9872 289 9873
spec 13661 13504 13662
subst 13509 13559 13512 13658 13663
subst 13509 13512 13046 13556 13664
* 193 1
s 13666
* 13503 13667
* 13506 13036
= 13669 13659
= 13036 1
+ 13234 51
+ 13238 51
= 13673 1
+ 51 13030
+ 1 13675
spec 11159 13030 11161
+ 13030 51
+ 1 13678
+ 397 51
+ 5 13680
= 13681 8
= 13101 13438
spec 15 13030 1883
spec 13683 51 13684
refl 13679
law 13686
subst 13682 13678 13675 13685 13687
spec 13274 51 13275
subst 13674 13679 13676 13688 13689
subst 13674 13676 13504 13677 13690
s 13234
= 1 13673
+ 13234 0
s 13694
+ 13238 0
s 13696
= 13697 193
add0 13234
law 13699
refl 13695
law 13701
subst 13698 13694 13234 13700 13702
addS 13234 0
law 13704
subst 13674 13695 13692 13703 13705
refl 13672
law 13707
subst 13693 13672 13692 13706 13708
= 13036 193
= 13035 1
* 289 1
* 9868 5
= 13713 1
+ 55 13030
+ 218 397
= 13716 13438
refl 13715
law 13718
subst 13717 55 1 10254 13719
spec 9871 1 13413
subst 13714 13715 13234 13720 13721
= 13035 64
refl 13666
law 13724
subst 13723 193 289 12298 13725
subst 13711 13712 13234 13722 13726
refl 13667
law 13728
subst 13710 13666 13234 13727 13729
subst 13671 13692 13672 13709 13730
subst 13671 13672 13504 13691 13731
refl 13668
law 13733
subst 13670 13667 13504 13732 13734
* 1 13036
= 13037 13736
s 193
= 6624 1
+ 289 51
+ 9868 51
= 13741 1
+ 51 12279
+ 51 12250
= 13744 289
refl 13743
law 13746
subst 13745 12279 289 12281 13747
spec 11685 51 12275
subst 13742 13743 13503 13748 13749
s 289
= 1 13741
+ 289 0
s 13753
+ 9868 0
s 13755
= 13756 193
add0 289
law 13758
refl 13754
law 13760
subst 13757 13753 289 13759 13761
addS 289 0
law 13763
subst 13742 13754 13751 13762 13764
refl 13740
law 13766
subst 13752 13740 13751 13765 13767
= 6624 193
refl 13738
law 13770
subst 13769 193 289 12298 13771
subst 13739 13751 13740 13768 13772
subst 13739 13740 13503 13750 13773
* 13738 13667
refl 13775
law 13776
subst 13737 13738 13503 13774 13777
subst 13038 13668 13505 13735 13778
subst 13038 13505 13046 13665 13779
subst 13038 13046 13049 13502 13780
subst 13033 193 5 13034 13781
mp 13026 13027 13782
intro 13783
mp 13023 1883 13784
intro 13785
gen 13786
mp 196 13016 13787
intro 13788
dne 13789
intro 13790
gen 13791
mp 405 13014 13792
intro 13793
spec 198 1 1883
mp 302 3603 1883
mp 3599 13796 3613
intro 13797
mp 192 13795 13798
intro 13799
gen 13800
mp 396 13794 13801
intro 13802
imp 383 89
all 13804
= 8295 17
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
imp 673 13810
imp 13811 89
imp 13812 89
all 13813
imp 13814 89
* 193 5
spec 373 13816 1883
spec 13815 17 13817
imp 681 89
all 13819
imp 13820 89
spec 13819 1 1883
imp 8302 681
* 438 1
+ 13824 5
= 13825 569
imp 13826 89
all 13827
imp 13828 89
imp 13829 89
imp 6096 13830
imp 13831 89
imp 13832 6105
all 13833
= 376 576
imp 13835 89
all 13836
imp 13837 89
imp 13838 89
imp 242 13839
imp 13840 89
= 576 244
imp 13842 89
all 13843
imp 13844 89
imp 13845 89
imp 242 13846
imp 13847 89
imp 13841 13848
all 13849
all 13850
spec 387 112 1883
spec 13851 17 13852
spec 13834 5 13853
spec 13823 1 13854
mp 383 13855 1883
mp 251 13822 13856
intro 13857
mp 13821 1883 13858
intro 13859
gen 13860
mp 13805 13818 13861
intro 13862
dne 13863
gen 13864
gen 13865
gen 13866
mp 394 13803 13867
intro 13868
mp 382 1883 8441
intro 13870
dne 13871
mp 242 1883 13872
mp 380 1883 1883
intro 13874
intro 13875
mp 382 1883 13876
intro 13877
dne 13878
spec 521 1 1883
= 252 1
= 1 8454
subst 13882 376 127 1883 8465
subst 13881 376 244 8466 13883
mp 245 13880 13884
intro 13885
mp 523 1883 13886
intro 13887
gen 13888
mp 379 13879 13889
intro 13890
dne 13891
mp 248 13873 13892
intro 13893
intro 13894
gen 13895
gen 13896
gen 13897
gen 13898
mp 388 13869 13899
intro 13900
= 362 168
imp 13902 89
all 13903
imp 13904 89
imp 13905 89
imp 360 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 372 13911
all 13912
= 7 168
imp 13914 89
all 13915
imp 13916 89
+ 13017 5
= 13918 0
imp 13919 89
all 13920
imp 13921 89
imp 13922 89
imp 13917 13923
imp 13924 89
imp 13925 89
all 13926
imp 13927 89
ind 372
+ 58 0
= 13930 0
imp 13931 89
all 13932
imp 13933 89
imp 13934 89
imp 293 13935
imp 13936 89
spec 13926 0 1883
mp 293 1883 12216
* 193 0
+ 13940 0
= 13941 0
spec 13932 0 1883
* 6 0
+ 13944 0
= 13945 1
mul0 193
law 13947
add0 13940
law 13949
subst 13946 13940 0 13948 13950
mp 13942 13943 13951
intro 13952
mp 13934 13939 13953
intro 13954
mp 13937 13938 13955
intro 13956
mp 13928 13929 13957
+ 628 5
= 13959 356
imp 13960 89
all 13961
imp 13962 89
imp 13963 89
imp 11317 13964
imp 13965 89
imp 13966 89
all 13967
imp 13968 89
mp 366 1883 1883
intro 13970
intro 13971
mp 368 1883 13972
intro 13973
dne 13974
+ 8503 5
= 13976 618
imp 13977 89
all 13978
imp 13979 89
imp 13980 89
imp 11400 13981
imp 13982 89
imp 13983 89
all 13984
imp 13985 89
= 6 356
imp 13987 89
= 6320 618
imp 13989 89
all 13990
imp 13991 89
+ 628 168
= 13993 356
imp 13994 89
all 13995
imp 13996 89
imp 13997 89
imp 13992 13998
imp 13999 89
spec 13984 6 1883
imp 12249 89
= 6325 5
imp 14003 89
all 14004
imp 14005 89
imp 14002 14006
imp 3000 14007
spec 210 6 1883
spec 14008 356 14009
mp 7626 14010 1883
mp 13988 14011 1883
mp 13992 1883 14012
+ 361 6
= 14014 168
spec 13995 1 1883
+ 625 168
= 14017 1
s 362
s 8487
= 14020 193
refl 14019
law 14022
subst 14021 362 17 1883 14023
addS 361 5
law 14025
subst 14018 14019 168 14024 14026
mp 14015 14016 14027
intro 14028
mp 13997 14013 14029
intro 14030
mp 14000 14001 14031
intro 14032
mp 13986 1883 14033
intro 14034
+ 628 0
= 14036 356
imp 14037 89
all 14038
imp 14039 89
imp 14040 89
imp 9229 14041
imp 14042 89
spec 13984 0 1883
spec 293 112 1883
mp 9229 1883 14045
* 356 193
+ 14047 0
= 14048 168
spec 14038 193 1883
+ 8926 0
= 14051 1
+ 361 356
= 8771 1
+ 64 1
+ 64 168
= 14055 14056
= 1 618
subst 2790 6 356 1883 2792
refl 356
law 14060
subst 14058 356 6 14059 14061
+ 58 6
refl 14063
law 14064
subst 14057 6 356 14062 14065
subst 14054 14014 168 14027 14066
mulS 356 1
law 14068
add0 14047
law 14070
subst 14052 14047 14053 14069 14071
subst 14052 14053 168 14067 14072
mp 14049 14050 14073
intro 14074
mp 14040 14046 14075
intro 14076
mp 14043 14044 14077
intro 14078
mp 13986 1883 14079
intro 14080
mp 13988 14035 14081
intro 14082
dne 14083
mp 13986 1883 14084
intro 14085
gen 14086
mp 365 13975 14087
intro 14088
dne 14089
intro 14090
mp 368 1883 8661
intro 14092
dne 14093
mp 360 14091 14094
mp 13969 1883 14095
intro 14096
gen 14097
mp 371 1883 14098
intro 14099
dne 14100
intro 14101
gen 14102
mp 13913 13958 14103
gen 14104
mp 374 13901 14105
intro 14106
= 8 356
imp 14108 89
all 14109
imp 14110 89
imp 14111 341
imp 302 14112
all 14113
imp 14114 345
imp 14115 89
imp 14116 89
imp 302 14117
imp 14118 89
imp 14119 89
all 14120
imp 14121 89
imp 353 14122
all 14123
= 8 0
imp 14125 89
all 14126
imp 14127 89
imp 14128 341
imp 302 14129
all 14130
imp 14131 200
imp 14132 89
imp 14133 89
imp 302 14134
imp 14135 89
imp 14136 89
all 14137
imp 14138 89
ind 353
= 59 168
imp 14141 89
all 14142
imp 14143 89
imp 14128 14144
imp 302 14145
all 14146
imp 102 89
imp 14147 14148
imp 14149 89
imp 14150 89
imp 293 14151
imp 14152 89
spec 14137 193 1883
= 289 0
imp 14155 89
all 14156
imp 14157 89
spec 181 0 1883
spec 2778 1 2779
spec 2777 0 14160
mp 302 14161 1883
mp 14128 14162 1883
mp 14158 14159 14163
intro 14164
dne 14165
intro 14166
intro 14167
gen 14168
mp 14147 1883 14169
mp 102 14170 8277
intro 14171
mp 14150 13939 14172
intro 14173
mp 14153 14154 14174
intro 14175
mp 14139 14140 14176
= 8 618
imp 14178 89
all 14179
imp 14180 89
imp 14181 341
imp 302 14182
all 14183
imp 692 89
imp 14184 14185
imp 14186 89
imp 14187 89
imp 302 14188
imp 14189 89
imp 14190 89
all 14191
imp 14192 89
* 5 168
= 289 14194
imp 14195 89
all 14196
imp 14197 89
* 17 356
= 59 14199
imp 14200 89
all 14201
imp 14202 89
imp 14111 14203
imp 302 14204
all 14205
= 113 14194
imp 14207 89
all 14208
imp 14209 89
imp 14210 89
imp 14206 14211
imp 14212 89
imp 14213 89
imp 14198 14214
imp 14215 89
spec 14191 13480 1883
= 289 168
imp 14218 89
all 14219
imp 14220 89
spec 308 6 3741
mp 302 14222 1883
spec 293 5 1883
mp 14221 14223 14224
mp 14198 1883 14225
imp 2790 89
= 70 112
imp 14228 89
all 14229
imp 14230 89
= 70 148
imp 14232 89
all 14233
imp 14234 89
imp 14231 14235
spec 322 1 1883
spec 321 5 14237
spec 14236 168 14238
imp 421 473
imp 302 14240
spec 14241 1 1883
mp 302 14242 1883
spec 324 17 11519
spec 209 168 9019
mp 14111 14245 1883
mp 14227 14246 1883
mp 360 14244 14247
mp 337 14243 14248
mp 341 14239 14249
mp 14203 1883 14250
intro 14251
= 64 14194
spec 14201 5 1883
= 5962 14199
subst 3610 1 168 1883 3612
* 1 356
= 361 14257
spec 66 168 1883
spec 14258 5 14259
subst 14255 168 1 14256 14260
mp 14253 14254 14261
intro 14262
mp 14203 1883 14263
intro 14264
mp 14227 14252 14265
intro 14266
dne 14267
intro 14268
intro 14269
gen 14270
mp 14206 1883 14271
= 8 14194
imp 14273 89
all 14274
imp 14275 89
spec 5860 1 5861
spec 9178 13480 14277
mp 121 14278 1883
spec 332 1 1883
spec 331 6 14280
mp 14221 14281 14224
mp 14276 14279 14282
mp 14210 14272 14283
intro 14284
mp 14213 14226 14285
intro 14286
mp 14216 14217 14287
intro 14288
intro 14289
mp 121 1883 1883
intro 14291
intro 14292
mp 346 1883 14293
intro 14294
dne 14295
mp 121 14290 14296
intro 14297
mp 344 1883 1883
intro 14299
intro 14300
mp 346 1883 14301
intro 14302
dne 14303
mp 344 14298 14304
intro 14305
mp 347 1883 1883
intro 14307
intro 14308
mp 349 1883 14309
intro 14310
dne 14311
mp 347 14306 14312
intro 14313
mp 349 1883 7592
intro 14315
dne 14316
mp 302 14314 14317
intro 14318
mp 350 14319 1883
mp 14193 1883 14320
intro 14321
gen 14322
mp 352 1883 14323
intro 14324
dne 14325
intro 14326
gen 14327
mp 14124 14177 14328
gen 14329
mp 355 14107 14330
intro 14331
+ 9707 1
= 14333 69
imp 14334 89
all 14335
imp 14336 89
= 25 9707
imp 14338 89
all 14339
imp 14340 89
= 113 10528
imp 14342 89
all 14343
imp 14344 89
+ 10528 1
= 14346 5
imp 14347 89
all 14348
imp 14349 89
imp 14350 121
imp 14345 14351
spec 9179 9704 9180
spec 14352 59 14353
= 5 9704
spec 9026 9704 9027
= 1 9707
refl 9704
law 14358
subst 14357 9704 5 4333 14359
mp 14355 14356 14360
mp 14341 14354 14361
= 14346 148
imp 14363 89
all 14364
imp 14365 89
imp 302 14366
imp 2190 14367
= 147 3864
imp 14369 89
all 14370
imp 14371 89
imp 108 14372
imp 9221 14373
all 14374
* 252 17
+ 14376 1
= 14377 148
imp 14378 89
all 14379
imp 14380 89
imp 108 14381
imp 3171 14382
all 14383
all 14384
spec 157 5 1883
spec 14385 5 14386
spec 14375 51 14387
spec 14368 1 14388
mp 2153 14389 2285
mp 302 14390 1883
mp 14337 14362 14391
intro 14392
gen 14393
gen 14394
mp 333 14332 14395
intro 14396
+ 4627 1
= 14398 12250
imp 14399 89
all 14400
imp 14401 89
= 4682 18
imp 14403 89
all 14404
imp 14405 89
imp 14406 2226
all 14407
spec 166 5 1883
spec 14408 1 14409
spec 164 51 14410
= 169 12250
imp 14412 89
all 14413
imp 14414 89
= 14398 168
imp 14416 89
all 14417
imp 14418 89
+ 4632 1
= 14420 356
imp 14421 89
all 14422
imp 14423 89
= 14420 5
imp 14425 89
all 14426
imp 14427 89
imp 3000 14428
imp 14424 14429
+ 4669 1
= 14431 17
imp 14432 89
all 14433
imp 14434 89
= 14431 5
imp 14436 89
all 14437
imp 14438 89
imp 108 14439
imp 14435 14440
all 14441
spec 125 12250 1883
spec 14442 6 14443
spec 14430 12279 14444
= 12250 6
imp 12253 14428
spec 110 12250 1883
spec 14447 6 14448
subst 2790 6 9868 12268 2792
subst 12253 9868 6 14450 12251
mp 14446 14449 14451
mp 14419 14445 14452
= 7 12250
imp 14454 89
all 14455
imp 14456 89
= 722 168
imp 14458 89
all 14459
imp 14460 89
imp 186 3000
imp 14461 14462
spec 3368 193 3369
spec 14463 12279 14464
mp 173 14465 1883
= 193 12279
imp 12278 186
spec 110 193 1883
spec 14468 12279 14469
subst 12282 12279 289 12281 12296
subst 12278 289 12279 14471 12298
mp 14467 14470 14472
mp 14457 14466 14473
mp 14415 14453 14474
mp 14402 14411 14475
intro 14476
gen 14477
gen 14478
mp 326 14397 14479
intro 14480
= 3775 406
imp 14482 89
all 14483
imp 14484 89
* 112 64
= 14486 69
spec 14483 64 1883
* 127 10347
= 14489 1
* 311 5
* 3864 17
= 14492 5962
refl 14491
law 14494
subst 14493 311 17 1883 14495
= 1 14492
spec 4543 5 4550
subst 14497 14491 14486 14498 14495
subst 14490 14491 69 14496 14499
mp 14487 14488 14500
intro 14501
mp 14485 1883 14502
intro 14503
gen 14504
mp 314 1883 14505
intro 14506
dne 14507
intro 14508
gen 14509
gen 14510
gen 14511
mp 323 14481 14512
intro 14513
+ 11811 1
= 14515 69
imp 14516 89
all 14517
imp 14518 89
= 289 11811
imp 14520 89
all 14521
imp 14522 89
= 14515 5
imp 14524 89
all 14525
imp 14526 89
imp 14527 302
imp 14523 14528
spec 2778 11811 2779
spec 14529 59 14530
= 51 11811
= 51 1
imp 14533 302
spec 110 51 1883
spec 14534 11811 14535
= 1 11811
refl 11811
law 14538
subst 14537 11811 51 11826 14539
mp 14532 14536 14540
mp 14523 14531 14541
= 14515 148
imp 14543 89
all 14544
imp 14545 89
imp 302 14546
imp 550 14547
= 9240 3864
imp 14549 89
all 14550
imp 14551 89
imp 108 14552
imp 417 14553
all 14554
spec 9255 5 9256
spec 14555 51 14556
spec 14548 1 14557
mp 298 14558 1883
mp 302 14559 1883
mp 14519 14542 14560
intro 14561
intro 14562
gen 14563
gen 14564
mp 310 14514 14565
intro 14566
imp 97 293
spec 175 0 1883
spec 14568 1 14569
mp 97 14570 2355
gen 14571
mp 294 14567 14572
intro 14573
= 51 225
imp 14575 89
all 14576
imp 14577 89
imp 14578 89
imp 223 14579
imp 14580 89
= 51 244
imp 14582 89
all 14583
imp 14584 89
imp 14585 89
imp 242 14586
imp 14587 89
s 4526
+ 14589 1
= 14590 258
imp 14591 89
all 14592
imp 14593 89
+ 263 4526
= 51 14595
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
imp 14594 14600
imp 14601 89
imp 14588 14602
imp 236 14603
all 14604
all 14605
imp 14581 89
imp 14606 14607
imp 14608 89
imp 14609 89
imp 14581 14610
imp 14611 89
imp 14612 89
all 14613
imp 14614 89
spec 285 51 1883
s 11811
= 217 14617
imp 14618 89
all 14619
imp 14620 89
* 1 14617
+ 14622 51
= 51 14623
imp 14624 89
all 14625
imp 14626 89
imp 14627 89
imp 14621 14628
imp 14629 89
* 168 51
s 14631
= 7 14632
imp 14633 89
all 14634
imp 14635 89
* 1 14632
+ 14637 5
= 51 14638
imp 14639 89
all 14640
imp 14641 89
imp 14642 89
imp 14636 14643
imp 14644 89
s 10323
+ 14646 1
* 256 51
s 14648
= 14647 14649
imp 14650 89
all 14651
imp 14652 89
* 1 14649
+ 14654 10323
= 51 14655
imp 14656 89
all 14657
imp 14658 89
imp 14659 89
imp 14653 14660
imp 14661 89
imp 14645 14662
imp 236 14663
all 14664
all 14665
imp 14630 89
imp 14666 14667
imp 14668 89
imp 14669 89
imp 14630 14670
imp 14671 89
spec 14613 51 1883
+ 216 0
= 14674 14617
spec 14619 0 1883
= 14674 1
+ 51 51
= 1 14617
= 14617 1
= 1 14678
= 14678 1
+ 51 0
s 14683
= 14684 193
add0 51
law 14686
refl 14684
law 14688
subst 14685 14683 51 14687 14689
addS 51 0
law 14691
subst 14682 14684 216 14690 14692
refl 14678
law 14694
subst 14681 14678 216 14693 14695
= 14617 193
refl 14617
law 14698
subst 14697 11811 51 11826 14699
subst 14680 216 14678 14696 14700
subst 14679 14617 14678 14701 14699
+ 14678 0
add0 14678
law 14704
= 14674 12284
refl 14674
law 14707
subst 14706 216 14678 14696 14708
subst 14677 14703 14678 14705 14709
subst 14677 14678 14617 14702 14710
mp 14675 14676 14711
intro 14712
mp 14621 1883 14713
* 0 14617
+ 14715 51
= 51 14716
spec 14625 0 1883
= 1 14716
= 14716 1
+ 0 51
spec 3 51 1883
= 14716 12279
= 14715 1
* 0 14678
spec 49 14678 1883
= 14715 48
refl 14715
law 14728
subst 14727 14617 14678 14701 14729
subst 14724 14725 0 14726 14730
refl 14716
law 14732
subst 14723 14715 0 14731 14733
subst 14720 14721 51 14722 14734
subst 14719 14716 51 14735 14733
mp 14717 14718 14736
intro 14737
mp 14627 14714 14738
intro 14739
mp 14630 1883 14740
mp 14666 1883 7676
mp 14630 14742 14740
intro 14743
mp 14669 14741 14744
intro 14745
mp 14672 14673 14746
intro 14747
mp 14615 14616 14748
intro 14749
gen 14750
mp 288 14574 14751
intro 14752
spec 3368 1 3369
spec 3013 5 14754
spec 6609 1 6610
mp 108 14756 1883
mp 187 14757 1883
mp 186 14755 14758
mp 204 14759 1883
mp 3358 3359 14760
intro 14761
dne 14762
intro 14763
intro 14764
gen 14765
gen 14766
mp 215 14753 14767
intro 14768
mp 192 13795 1883
= 619 112
imp 14771 89
all 14772
imp 14773 89
spec 14772 1 1883
+ 618 5
= 14776 1
= 1 133
refl 135
law 14779
subst 14778 135 17 1883 14780
subst 3373 17 135 14781 3383
= 14776 128
+ 51 4628
+ 112 193
+ 127 6
= 1 14786
= 14786 1
+ 127 9868
= 14789 1
+ 51 4681
= 14791 289
spec 10098 1 10099
refl 4660
law 14794
subst 14792 113 4628 14793 14795
+ 127 289
+ 51 128
= 14797 14798
spec 10110 51 10111
spec 14799 1 14800
subst 14790 4660 14784 14796 14801
= 14786 128
refl 14785
law 14804
subst 14803 193 289 12298 14805
subst 14788 4659 14784 14802 14806
subst 14787 14785 14784 14807 14805
+ 4601 1
+ 4657 5
= 14810 1
+ 4657 1
= 14812 14798
spec 11686 112 11687
spec 14813 1 14814
subst 14811 4660 14784 14796 14815
= 14776 13
refl 722
law 14818
subst 14817 356 4601 10702 14819
subst 14777 14809 14784 14816 14820
subst 14777 14784 14785 14808 14821
subst 14783 193 5 13034 14822
subst 14777 135 17 14782 14823
mp 3008 14775 14824
intro 14825
mp 14774 1883 14826
intro 14827
gen 14828
mp 196 14770 14829
intro 14830
dne 14831
mp 3011 1883 14832
intro 14833
= 112 113
subst 14835 0 1 3613 4372
subst 5732 25 5 1883 14836
mp 37 1883 14837
intro 14838
dne 14839
mp 3011 1883 14840
intro 14841
mp 192 14834 14842
intro 14843
dne 14844
mp 3011 1883 14845
intro 14846
gen 14847
mp 107 1883 14848
intro 14849
dne 14850
intro 14851
intro 14852
gen 14853
gen 14854
mp 211 14769 14855
intro 14856
= 8 168
imp 14858 89
all 14859
imp 14860 89
imp 894 14861
all 14862
imp 206 14863
all 14864
imp 97 89
imp 14866 14128
all 14867
ind 206
mp 97 1883 2355
intro 14870
dne 14871
intro 14872
gen 14873
mp 14868 14869 14874
= 25 356
imp 14876 89
all 14877
imp 14878 89
spec 175 1 1883
spec 174 17 14880
imp 14185 421
spec 14882 1 1883
mp 121 3167 1883
subst 3144 193 5 13034 14884
mp 3011 1883 14885
intro 14886
mp 345 14883 14887
mp 337 14881 14888
subst 14181 193 5 13034 14889
mp 14879 1883 14890
intro 14891
gen 14892
mp 196 14770 14893
intro 14894
dne 14895
mp 14861 1883 14896
intro 14897
spec 97 6 1883
subst 14111 0 1 3613 14899
mp 14861 1883 14900
intro 14901
mp 192 14898 14902
intro 14903
dne 14904
intro 14905
gen 14906
intro 14907
gen 14908
mp 14865 14875 14909
mp 207 14857 14910
intro 14911
= 193 0
imp 14913 89
= 6 193
imp 14915 89
all 14916
imp 14917 89
imp 14914 14918
imp 198 14919
all 14920
= 0 0
imp 14922 89
= 0 193
imp 14924 89
all 14925
imp 14926 89
imp 14923 14927
ind 198
mp 14922 1883 5877
intro 14930
dne 14931
intro 14932
mp 14928 14929 14933
= 193 193
spec 14916 1 1883
refl 193
law 14937
mp 14935 14936 14938
intro 14939
intro 14940
intro 14941
gen 14942
mp 14921 14934 14943
mp 199 14912 14944
intro 14945
mp 186 14755 1883
spec 110 1 1883
spec 109 5 14948
subst 2298 5 1 1883 2353
mp 3610 14949 14950
mp 204 14947 14951
mp 3358 3359 14952
intro 14953
intro 14954
gen 14955
gen 14956
mp 190 14946 14957
intro 14958
nz 1
law 14960
+ 5 193
= 14962 12254
+ 1 6
= 14964 12284
= 6 0
imp 14965 14966
+ 1 168
= 14968 13
= 168 5
imp 14969 14970
all 14971
spec 46 193 1883
spec 14972 0 14973
spec 14967 5 14974
+ 17 6
= 14976 1
= 1 4365
refl 12254
law 14979
subst 14978 12254 5 12258 14980
subst 12234 5 12254 14981 1883
+ 17 9868
= 14983 1
+ 17 289
= 14985 12243
spec 9952 51 9953
spec 14986 1 14987
subst 14984 11158 12231 12241 14988
= 14976 25
refl 14962
law 14991
subst 14990 193 289 12298 14992
subst 14977 11157 12231 14989 14993
subst 14977 12231 7 12273 14994
subst 14977 7 12254 14982 14995
mp 14963 14975 14996
mp 14913 14961 14997
mp 89 1883 14998
intro 14999
gen 15000
mp 179 1883 15001
intro 15002
dne 15003
intro 15004
gen 15005
mp 182 14959 15006
intro 15007
spec 14459 1 1883
+ 356 5
= 15010 193
= 1 135
refl 25
law 15013
subst 15012 25 5 1883 15014
subst 2298 5 25 15015 2353
= 15010 1
+ 51 42
s 25
s 135
= 1 15020
= 15020 1
+ 42 51
+ 5 112
+ 15024 51
= 15025 1
+ 1 4599
spec 11159 17 11161
+ 1 4627
+ 5 4632
= 15030 8
refl 15029
law 15032
subst 15031 4627 4599 4631 15033
+ 15024 1
= 15035 9950
spec 22 17 9653
spec 15036 51 15037
subst 15026 15029 15027 15034 15038
subst 15026 15027 15018 15028 15039
s 42
= 1 15025
+ 42 0
s 15043
+ 15024 0
s 15045
= 15046 193
add0 42
law 15048
refl 15044
law 15050
subst 15047 15043 42 15049 15051
addS 42 0
law 15053
subst 15026 15044 15041 15052 15054
refl 15023
law 15056
subst 15042 15023 15041 15055 15057
= 15020 193
spec 4629 1 4630
refl 15019
law 15061
subst 15059 25 42 15060 15062
subst 15022 15041 15023 15058 15063
subst 15022 15023 15018 15040 15064
subst 15021 15019 15018 15065 15062
+ 4601 5
= 15067 1
+ 51 135
= 15069 289
refl 12243
law 15071
subst 15070 25 42 15060 15072
= 14809 4660
spec 11686 17 11687
spec 15074 1 15075
subst 15068 12243 15018 15073 15076
= 15010 13
refl 169
law 15079
subst 15078 168 4599 4647 15080
subst 15017 12242 15018 15077 15081
subst 15017 15018 15019 15066 15082
subst 15011 25 5 15016 15083
mp 170 15009 15084
intro 15085
mp 14461 1883 15086
intro 15087
gen 15088
mp 107 1883 15089
intro 15090
dne 15091
intro 15092
gen 15093
gen 15094
mp 176 15008 15095
intro 15096
spec 130 1 1883
+ 113 5
= 15099 18
= 4682 113
= 4681 112
imp 15101 15102
= 7159 8
= 7158 5
imp 15104 15105
all 15106
spec 40 113 1883
spec 15107 17 15108
spec 15103 5 15109
+ 4681 17
= 15111 1
+ 1 15024
+ 133 5
= 1 15114
= 15114 1
+ 4594 5
= 15117 1
+ 5 4628
spec 32 112 9968
+ 17 4681
= 15121 25
refl 9950
law 15123
subst 15122 113 4628 14793 15124
+ 4594 1
+ 17 128
= 15126 15127
spec 9610 112 9611
spec 15128 1 15129
subst 15118 9950 15119 15125 15130
subst 15118 15119 15113 15120 15131
= 15114 13
spec 10098 5 10099
refl 159
law 15135
subst 15133 135 15024 15134 15136
subst 15116 15035 15113 15132 15137
subst 15115 159 15113 15138 15136
+ 4628 5
+ 5 127
+ 15141 17
= 15142 1
+ 1 135
+ 5 133
= 15145 8
refl 15144
law 15147
subst 15146 135 15024 15134 15148
+ 15141 1
= 15150 4663
spec 22 112 9653
spec 15151 5 15152
subst 15143 15144 15113 15149 15153
= 15111 42
refl 15099
law 15156
subst 15155 113 4628 14793 15157
subst 15112 15140 15113 15154 15158
subst 15112 15113 159 15139 15159
subst 15112 159 18 1883 15160
mp 15100 15110 15161
mp 114 15098 15162
intro 15163
mp 132 1883 15164
intro 15165
gen 15166
mp 162 1883 15167
intro 15168
dne 15169
intro 15170
gen 15171
gen 15172
gen 15173
mp 167 15097 15174
intro 15175
+ 1163 1
= 15177 146
imp 15178 89
all 15179
imp 15180 89
+ 4444 1
= 15182 1163
imp 15183 89
all 15184
imp 15185 89
+ 10323 3775
+ 1163 15187
= 15188 146
spec 15184 15187 1883
+ 6131 64
+ 4444 15191
= 15192 1113
= 1 9497
refl 532
law 15195
subst 15194 532 127 1883 15196
subst 8456 127 532 15197 8458
* 9497 5
+ 6131 15199
+ 4444 15200
* 9497 1
= 15201 15202
= 1 4681
refl 113
law 15205
subst 15204 113 17 1883 15206
subst 3373 17 113 15207 3383
= 15201 1
+ 10323 854
+ 3720 15210
+ 64 15211
* 532 113
* 9497 4681
= 1 15214
= 15214 1
+ 5 252
* 15217 4628
+ 17 569
* 15219 15141
= 15220 1
+ 64 10323
+ 3720 854
+ 15222 15223
+ 10347 6131
+ 992 6039
+ 15225 15226
= 15227 1
+ 10323 15223
+ 64 15229
+ 6131 15226
+ 10347 15231
= 15232 10365
+ 6131 9580
+ 992 11671
= 15234 15235
spec 12705 3720 12706
spec 15236 854 15237
refl 15230
law 15239
subst 15233 15229 15211 15238 15240
+ 15225 1
+ 10347 11671
= 15242 15243
spec 10475 10323 10476
spec 15244 15223 15245
subst 15228 15230 15212 15241 15246
* 5 4628
* 252 4628
+ 15248 15249
* 17 15141
* 569 15141
+ 15251 15252
= 15253 1
+ 15222 15249
+ 15225 15252
= 15256 15242
= 15252 1
+ 3780 1163
+ 10175 4444
= 15260 1
+ 3720 1163
+ 992 4444
= 15263 9580
spec 10182 112 10183
refl 15262
law 15266
subst 15264 1163 854 15265 15267
+ 1 4444
= 15260 15269
refl 15259
law 15271
subst 15270 3780 3720 10184 15272
subst 15261 15262 15223 15268 15273
* 569 8
+ 10175 10181
= 15275 15276
* 576 8
* 576 5
+ 15279 12849
= 15278 15280
all 15281
spec 74 252 1883
spec 15282 1 15283
spec 15277 112 15284
subst 15258 15259 15223 15274 15285
refl 15255
law 15287
subst 15257 15249 15223 15286 15288
+ 1 15252
= 15253 15290
= 15251 1
+ 59 10323
+ 69 6131
= 15294 12542
refl 15293
law 15296
subst 15295 59 64 11731 15297
spec 9721 1 9722
spec 72 112 15299
subst 15292 15293 15222 15298 15300
refl 15250
law 15302
subst 15291 15248 15222 15301 15303
subst 15254 15255 15224 15289 15304
* 15219 1
+ 70 10181
= 15306 15307
* 135 1
+ 311 59
= 15309 15310
all 15311
spec 80 5 1883
spec 15312 252 15313
spec 15308 4628 15314
subst 15221 15250 15224 15305 15315
subst 15221 15224 15212 15247 15316
* 15217 113
* 15219 4681
= 15319 15306
refl 15318
law 15321
subst 15320 113 4628 14793 15322
* 1 4681
= 15214 15324
spec 9813 5 9814
refl 15213
law 15327
subst 15325 532 15217 15326 15328
subst 15216 15318 15218 15323 15329
subst 15216 15218 15212 15317 15330
subst 15215 15213 15212 15331 15328
+ 3720 10323
+ 64 15333
+ 854 15334
+ 992 6131
+ 10347 15336
+ 6039 15337
= 15338 1
+ 854 15333
+ 64 15340
+ 6039 15336
+ 10347 15342
= 15343 10365
= 15342 1
+ 854 10323
+ 3720 15346
+ 6039 6131
+ 992 15348
= 15349 9580
+ 6039 1
+ 1 6039
= 15351 15352
spec 15 854 1883
spec 15353 10323 15354
refl 15347
law 15356
subst 15350 15346 15210 15355 15357
+ 6039 9580
+ 992 15351
= 15359 15360
+ 6066 8
+ 6066 1
+ 5 15363
= 15362 15364
all 15365
spec 34 854 1883
spec 15366 3720 15367
spec 15361 10323 15368
subst 15345 15347 15211 15358 15369
refl 15341
law 15371
subst 15344 15340 15211 15370 15372
+ 6039 10365
+ 10347 15351
= 15374 15375
spec 15366 64 15367
spec 15376 15333 15377
subst 15339 15341 15212 15373 15378
* 532 1
+ 10323 15380
+ 854 15381
+ 6039 15200
= 15383 15351
= 15200 1
+ 64 3720
+ 10323 15386
+ 10347 992
+ 6131 15388
= 15389 1
+ 10323 3720
+ 64 15391
+ 6131 992
+ 10347 15393
= 15394 10365
spec 12543 3720 12544
refl 15392
law 15397
subst 15395 15391 15333 15396 15398
+ 6131 10365
= 15400 15243
spec 12705 64 12706
spec 15401 3720 15402
subst 15390 15392 15334 15399 15403
= 15200 11671
= 15199 1
* 15217 1
* 15219 5
= 15408 1
+ 59 3780
+ 69 10175
= 15411 1
+ 64 3780
+ 10347 10175
= 15414 10365
refl 15413
law 15416
subst 15415 3780 3720 10184 15417
= 15411 10188
refl 15410
law 15420
subst 15419 59 64 11731 15421
subst 15412 15413 15386 15418 15422
spec 15308 1 15314
subst 15409 15410 15386 15423 15424
= 15199 64
refl 15380
law 15427
subst 15426 532 15217 15326 15428
subst 15406 15407 15386 15425 15429
refl 15381
law 15431
subst 15405 15380 15386 15430 15432
subst 15385 15387 15334 15404 15433
refl 15382
law 15435
subst 15384 15381 15334 15434 15436
+ 1 15200
= 15201 15438
+ 1163 15381
refl 15440
law 15441
subst 15439 1163 854 15265 15442
subst 15209 15382 15335 15437 15443
subst 15209 15335 15212 15379 15444
subst 15209 15212 15213 15332 15445
subst 15203 113 17 15208 15446
subst 15193 532 127 15198 15447
mp 15189 15190 15448
intro 15449
mp 15186 1883 15450
intro 15451
gen 15452
mp 116 1883 15453
intro 15454
dne 15455
mp 15181 1883 15456
intro 15457
gen 15458
mp 131 1883 15459
intro 15460
dne 15461
intro 15462
intro 15463
gen 15464
gen 15465
gen 15466
gen 15467
mp 158 15176 15468
intro 15469
+ 4591 1
= 15471 133
imp 15472 89
all 15473
imp 15474 89
+ 1166 1
= 15476 4591
imp 15477 89
all 15478
imp 15479 89
+ 4591 8
= 15481 133
spec 15478 8 1883
+ 1166 18
= 15484 4628
+ 9497 1
= 15484 15486
= 15484 1
+ 5 4654
+ 1 15489
+ 532 113
+ 9497 4681
= 1 15492
= 15492 1
+ 15217 4628
+ 15219 15141
= 15496 1
+ 1 4654
+ 5 15498
spec 32 4654 9968
+ 252 4628
+ 5 15501
+ 569 15141
+ 17 15503
= 15504 25
= 15503 1
+ 1 4591
+ 5 1166
= 15508 8
spec 9813 112 9814
refl 15507
law 15511
subst 15509 4591 4654 15510 15512
+ 576 8
+ 5 1502
= 15514 15515
all 15516
spec 34 252 1883
spec 15517 1 15518
spec 4619 112 15519
subst 15506 15507 15498 15513 15520
refl 15502
law 15522
subst 15505 15501 15498 15521 15523
+ 15219 1
+ 17 1341
= 15525 15526
spec 9610 252 9611
spec 15527 4628 15528
subst 15497 15502 15499 15524 15529
subst 15497 15499 15490 15500 15530
+ 15217 113
+ 15219 4681
= 15533 15525
refl 15532
law 15535
subst 15534 113 4628 14793 15536
+ 1 4681
= 15492 15538
refl 15491
law 15540
subst 15539 532 15217 15326 15541
subst 15494 15532 15495 15537 15542
subst 15494 15495 15490 15531 15543
subst 15493 15491 15490 15544 15541
+ 4654 13
+ 127 569
+ 15547 9662
= 15548 1
+ 1 15217
+ 112 15550
+ 5 15219
+ 127 15552
= 15553 1
+ 112 15217
+ 1 15555
+ 127 15219
+ 5 15557
= 15558 8
+ 127 25
= 15560 15127
spec 10110 5 10111
spec 15561 252 15562
refl 15556
law 15564
subst 15559 15555 15489 15563 15565
spec 4664 15217 10118
subst 15554 15556 15490 15566 15567
+ 252 13
+ 112 15569
+ 569 9662
+ 127 15571
= 15572 128
= 15571 1
+ 1 532
+ 5 9497
= 15576 8
refl 15575
law 15578
subst 15577 532 15217 15326 15579
spec 4619 5 15519
subst 15574 15575 15550 15580 15581
refl 15570
law 15583
subst 15573 15569 15550 15582 15584
+ 15547 1
+ 127 1341
= 15586 15587
+ 532 1
= 15589 10107
all 15590
spec 23 112 1883
spec 15591 252 15592
spec 15588 13 15593
subst 15549 15570 15551 15585 15594
subst 15549 15551 15490 15568 15595
+ 4654 8
+ 15547 18
= 15598 15586
refl 15597
law 15600
subst 15599 8 13 9910 15601
+ 1 18
= 15484 15603
refl 15481
law 15605
subst 15604 4591 4654 15510 15606
subst 15488 15597 15546 15602 15607
subst 15488 15546 15490 15596 15608
subst 15488 15490 15491 15545 15609
subst 15487 113 17 15208 15610
subst 15485 532 127 15198 15611
mp 15482 15483 15612
intro 15613
mp 15480 1883 15614
intro 15615
gen 15616
mp 116 1883 15617
intro 15618
dne 15619
mp 15475 1883 15620
intro 15621
gen 15622
mp 131 1883 15623
intro 15624
dne 15625
intro 15626
intro 15627
gen 15628
gen 15629
gen 15630
gen 15631
mp 145 15470 15632
intro 15633
= 4662 17
spec 3169 8 1883
+ 252 18
= 15637 1
= 15637 13
= 1 7158
subst 15640 4681 112 1883 7272
refl 112
law 15642
subst 11478 112 4681 15641 15643
+ 1 15141
+ 7158 5
= 1 15646
= 15646 1
+ 7440 5
= 15649 1
+ 5 8489
spec 32 127 9968
+ 17 532
= 15653 25
spec 4608 1 4609
refl 4663
law 15656
subst 15654 128 8489 15655 15657
+ 7440 1
+ 17 1285
= 15659 15660
spec 9610 127 9611
spec 15661 1 15662
subst 15650 4663 15651 15658 15663
subst 15650 15651 15645 15652 15664
= 15646 13
spec 4608 5 4609
refl 4682
law 15668
subst 15666 4681 15141 15667 15669
subst 15648 15150 15645 15665 15670
subst 15647 4682 15645 15671 15669
+ 127 13
+ 252 9662
= 15674 1
+ 5 7158
= 15676 8
refl 15538
law 15678
subst 15677 4681 15141 15667 15679
spec 4620 1 4621
spec 10109 5 15681
subst 15675 15538 15645 15680 15682
= 15637 1285
refl 4662
law 15685
subst 15684 8 13 9910 15686
subst 15638 15673 15645 15683 15687
subst 15638 15645 4682 15672 15688
subst 15639 4681 112 15644 15689
subst 15638 113 17 15208 15690
mp 15635 15636 15691
intro 15692
mp 3171 1883 15693
intro 15694
gen 15695
mp 116 1883 15696
intro 15697
dne 15698
mp 2226 1883 15699
intro 15700
gen 15701
mp 116 1883 15702
intro 15703
dne 15704
intro 15705
intro 15706
gen 15707
gen 15708
gen 15709
mp 126 15634 15710
intro 15711
= 12254 1
spec 106 0 1883
= 4365 1
subst 15715 5 1 1883 12258
mp 15713 15714 15716
intro 15717
intro 15718
gen 15719
gen 15720
mp 111 15712 15721
intro 15722
= 12279 193
spec 100 51 1883
= 1 6
subst 15726 193 289 12298 14938
subst 12283 289 193 15727 12281
mp 15724 15725 15728
intro 15729
gen 15730
mp 103 15723 15731
intro 15732
spec 95 1 1883
spec 3 1 1883
mp 3 15734 15735
intro 15736
gen 15737
mp 98 15733 15738
intro 15739
= 12284 1
spec 90 0 1883
mp 15741 15742 12288
intro 15743
gen 15744
mp 93 15740 15745
intro 15746
* 69 193
* 5 193
* 17 15749
= 15748 15750
imp 84 15751
all 15752
* 59 0
* 1 0
* 5 15755
= 15754 15756
ind 84
* 69 0
= 15759 1
* 5 0
= 5891 70
= 1 15761
mul0 1
law 15764
refl 15755
law 15766
subst 15763 15755 0 15765 15767
refl 15761
law 15769
subst 15762 0 15755 15768 15770
= 1 5891
mul0 5
law 15773
subst 15772 15761 0 15774 15770
subst 3599 15761 15756 15771 15775
mul0 59
law 15777
subst 15760 0 15756 15776 15778
mp 15757 15758 15779
* 406 6
= 15781 1
+ 82 69
* 406 5
+ 15784 406
= 15785 1
+ 83 69
+ 12956 406
= 15788 1
+ 59 5
* 17 15790
+ 69 17
* 112 15792
= 15793 311
* 17 6
= 1 15795
mulS 5 1
law 15797
refl 15749
law 15799
subst 15796 15749 15790 15798 15800
refl 15791
law 15802
subst 15794 15790 15749 15801 15803
= 1 15793
+ 69 1
* 112 15806
+ 12956 311
= 15807 15808
spec 10541 59 10542
spec 15809 5 15810
subst 15805 15791 15787 15811 15803
subst 15789 15791 15750 15804 15812
= 15785 12036
refl 15783
law 15815
subst 15814 82 83 1883 15816
subst 15786 15787 15750 15813 15817
mulS 69 1
law 15819
subst 15782 15783 15750 15818 15820
intro 15821
gen 15822
mp 15753 15780 15823
gen 15824
gen 15825
mp 87 15747 15826
intro 15827
+ 112 17
* 15829 5
= 15830 1
* 1 18
* 5 15829
= 15833 1
+ 5962 64
+ 10323 10347
= 15836 1
+ 70 64
+ 148 10347
= 15839 5839
spec 66 1 1883
spec 65 5 15841
refl 15838
law 15843
subst 15840 64 59 15842 15844
+ 1 10347
= 15836 15846
spec 65 17 15841
refl 15835
law 15849
subst 15847 5962 70 15848 15850
subst 15837 15838 77 15845 15851
* 5 113
+ 10323 59
= 15853 15854
spec 73 17 9757
spec 15855 5 15856
subst 15834 15835 77 15852 15857
* 15829 1
* 1 15829
= 15859 15860
spec 66 18 1883
spec 15861 1 15862
subst 15831 15832 77 15858 15863
gen 15864
gen 15865
gen 15866
mp 81 15828 15867
intro 15868
* 17 14962
* 17 193
+ 69 15871
= 15870 15872
imp 72 15873
all 15874
* 5 12284
+ 59 15761
= 15876 15877
ind 72
* 17 12254
= 15880 1
= 69 1
+ 59 0
+ 69 0
= 15884 15806
refl 15883
law 15886
subst 15885 0 15761 15775 15887
= 1 15884
add0 59
law 15890
subst 15889 15883 59 15891 15887
subst 15882 15883 15877 15888 15892
= 15880 70
refl 15876
law 15895
subst 15894 12284 1 12288 15896
subst 15881 59 15877 15893 15897
mp 15878 15879 15898
* 112 14976
= 15900 1
* 17 9
s 18
* 112 15903
= 15904 1
+ 68 17
* 112 18
+ 15907 112
= 15908 1
+ 71 17
+ 406 148
+ 15911 112
= 15912 1
+ 70 17
+ 69 15914
+ 148 112
+ 406 15916
+ 406 1
= 15917 15918
* 112 6
= 1 15920
mulS 17 1
law 15922
refl 15871
law 15924
subst 15921 15871 15914 15923 15925
refl 15915
law 15927
subst 15919 15914 15871 15926 15928
+ 15911 1
+ 406 5839
= 15930 15931
+ 4240 5
+ 15933 1
+ 4240 8
= 15934 15935
all 15936
spec 23 69 1883
spec 15937 70 15938
spec 15932 17 15939
subst 15913 15915 15872 15929 15940
= 15908 4628
refl 15906
law 15943
subst 15942 68 71 1883 15944
subst 15909 15910 15872 15941 15945
mulS 17 8
law 15947
subst 15905 15906 15872 15946 15948
= 15900 311
addS 5 1
law 15951
refl 15870
law 15953
subst 15950 14962 9 15952 15954
subst 15901 15902 15872 15949 15955
intro 15956
gen 15957
mp 15875 15899 15958
gen 15959
gen 15960
mp 75 15869 15961
intro 15962
= 15749 13816
imp 65 15964
all 15965
= 15755 48
ind 65
= 15761 1
* 0 5
= 1 15970
spec 49 1 1883
refl 48
law 15973
subst 15971 48 0 15972 15974
subst 15969 0 48 15975 15765
mp 15967 15968 15976
= 15795 1
= 15792 1
+ 64 5
* 6 17
= 1 15981
spec 62 1 1883
spec 61 5 15983
refl 13816
law 15985
subst 15982 13816 15980 15984 15986
= 15792 42
refl 15790
law 15989
subst 15988 59 64 1883 15990
subst 15979 15980 13816 15987 15991
subst 15978 15790 13816 15992 15798
intro 15993
gen 15994
mp 15966 15977 15995
gen 15996
mp 67 15963 15997
intro 15998
* 6 193
+ 15749 193
= 16000 16001
imp 61 16002
all 16003
+ 15755 0
= 13940 16005
ind 61
= 13944 1
+ 15761 0
= 1 16009
add0 15755
law 16011
refl 16005
law 16013
subst 16010 16005 15755 16012 16014
subst 3599 15755 16005 16015 15768
subst 16008 0 16005 16016 13948
mp 16006 16007 16017
* 168 6
= 16019 1
+ 12507 168
= 16021 1
+ 60 6
+ 69 5
+ 16024 168
= 16025 1
+ 60 5
s 16027
+ 16024 17
s 16029
= 16030 1
+ 15790 1
s 16032
+ 15792 5
s 16034
= 16035 1
+ 15790 193
+ 15792 6
= 16038 14964
refl 16037
law 16040
subst 16039 15790 15749 15801 16041
= 1 16038
addS 15790 1
law 16044
subst 16043 16037 16033 16045 16041
subst 16036 16037 16001 16042 16046
= 16030 193
+ 16024 1
+ 15806 5
= 16049 16050
+ 502 1
+ 15918 5
= 16052 16053
all 16054
spec 29 59 1883
spec 16055 1 16056
spec 16051 5 16057
refl 16028
law 16059
subst 16048 16027 16032 16058 16060
subst 16031 16033 16001 16047 16061
addS 60 5
law 16063
subst 16026 16028 16001 16062 16064
= 16021 14968
subst 16066 58 60 1883 14065
subst 16022 16023 16001 16065 16067
mulS 6 1
law 16069
subst 16020 14063 16001 16068 16070
intro 16071
gen 16072
mp 16004 16018 16073
gen 16074
mp 63 15999 16075
intro 16076
* 51 193
= 16078 193
imp 56 16079
all 16080
* 51 0
= 16082 0
ind 56
mul0 51
law 16085
mp 16083 16084 16086
* 51 6
= 16088 1
+ 55 51
+ 218 51
= 16091 1
+ 55 0
s 16093
+ 218 0
s 16095
= 16096 1
s 55
= 219 193
refl 16098
law 16100
subst 16099 55 1 1883 16101
= 16096 193
add0 55
law 16104
refl 16094
law 16106
subst 16103 16093 55 16105 16107
subst 16097 16098 193 16102 16108
addS 55 0
law 16110
subst 16092 16094 193 16109 16111
mulS 51 1
law 16113
subst 16089 16090 193 16112 16114
intro 16115
gen 16116
mp 16081 16087 16117
mp 57 16077 16118
intro 16119
= 9704 1
+ 15755 1
+ 15761 5
= 16123 1
= 16123 13
refl 16122
law 16126
subst 16125 15755 0 15765 16127
subst 16124 2 1 15735 16128
mulS 1 0
law 16130
subst 16121 16122 1 16129 16131
gen 16132
mp 54 16120 16133
intro 16134
* 0 193
= 16136 0
imp 49 16137
all 16138
* 0 0
= 16140 0
ind 49
mul0 0
law 16143
mp 16141 16142 16144
* 0 6
= 16146 1
+ 48 0
+ 15970 0
= 16149 1
add0 48
law 16151
subst 16150 48 0 1883 16152
mulS 0 1
law 16154
subst 16147 16148 0 16153 16155
intro 16156
gen 16157
mp 16139 16145 16158
mp 50 16135 16159
intro 16160
= 113 25
imp 16162 5134
= 128 8
= 127 5
imp 16164 16165
all 16166
spec 40 17 1883
spec 16167 5 16168
spec 16163 1 16169
= 135 1
= 15024 1
spec 14 5 12280
subst 16172 13 8 16173 1883
subst 16171 42 8 16174 15060
mp 36 16170 16175
intro 16176
gen 16177
gen 16178
gen 16179
mp 47 16161 16180
intro 16181
+ 17 193
= 16183 14962
imp 16184 37
imp 38 16185
all 16186
= 12254 12284
imp 16188 104
ind 38
subst 15715 12284 1 12288 1883
subst 4981 12254 1 16191 14981
intro 16192
mp 16189 16190 16193
= 15019 9
inj 25 8
law 16196
+ 112 6
= 16198 1
subst 16199 14962 9 15952 1883
= 1 16198
addS 17 1
law 16202
refl 16183
law 16204
subst 16201 16183 15019 16203 16205
subst 15022 16183 9 16200 16206
mp 16195 16197 16207
mp 36 1883 16208
intro 16209
intro 16210
gen 16211
mp 16187 16194 16212
gen 16213
gen 16214
mp 41 16182 16215
intro 16216
+ 112 18
= 16218 1
+ 15829 5
= 16220 1
+ 9662 1
+ 17 112
+ 16223 1
= 16224 10392
spec 9610 17 9611
spec 16225 1 16226
= 16220 13
spec 4629 5 4630
refl 19
law 16230
subst 16228 18 9662 16229 16231
subst 16221 16222 31 16227 16232
= 1 16220
+ 15829 1
= 16235 10391
spec 4684 5 4685
spec 16236 1 16237
subst 16234 19 20 16238 16231
subst 16219 19 31 16233 16239
gen 16240
gen 16241
gen 16242
mp 35 16217 16243
intro 16244
+ 17 13
+ 135 17
= 1 16247
spec 4684 1 4685
spec 9609 5 16249
refl 26
law 16251
subst 16248 26 16246 16250 16252
= 16218 113
refl 20
law 16255
subst 16254 8 13 9910 16256
subst 16219 16246 26 16253 16257
subst 16221 20 26 16258 16238
gen 16259
gen 16260
gen 16261
mp 30 16245 16262
intro 16263
+ 18 193
+ 17 14962
= 16265 16266
imp 21 16267
all 16268
+ 8 0
+ 5 12284
= 16270 16271
ind 21
+ 18 0
= 16274 1
= 18 25
= 1 12254
refl 12284
law 16278
subst 16277 12284 1 12288 16279
refl 8
law 16281
subst 16276 1 12284 16280 16282
add0 8
law 16284
subst 16275 8 16271 16283 16285
mp 16272 16273 16286
+ 15829 6
= 16288 1
s 19
s 16220
= 16291 1
s 20
s 16218
= 16294 1
+ 17 9
+ 112 15903
= 16297 113
= 1 14976
subst 16299 14962 9 15952 14992
refl 16296
law 16301
subst 16298 9 14962 16300 16302
= 1 16297
addS 17 8
law 16305
subst 16304 16296 16293 16306 16302
subst 16295 16296 16266 16303 16307
= 16291 193
refl 16290
law 16310
subst 16309 19 20 1883 16311
subst 16292 16293 16266 16308 16312
addS 18 1
law 16314
subst 16289 16290 16266 16313 16315
intro 16316
gen 16317
mp 16269 16287 16318
gen 16319
gen 16320
mp 24 16264 16321
intro 16322
= 14962 12226
imp 14 16324
all 16325
= 12284 2
ind 14
+ 0 5
= 1 16329
refl 2
law 16331
subst 16330 2 1 15735 16332
subst 15713 1 2 16333 12288
mp 16327 16328 16334
= 15903 1
s 13
= 1 12229
spec 11 1 1883
spec 10 5 16339
subst 16338 12226 16337 16340 12300
= 15903 193
refl 9
law 16343
subst 16342 8 13 1883 16344
subst 16336 16337 12226 16341 16345
subst 14977 9 12226 16346 15952
intro 16347
gen 16348
mp 16326 16335 16349
gen 16350
mp 16 16323 16351
intro 16352
+ 6 193
s 14962
= 16354 16355
imp 10 16356
all 16357
+ 193 0
= 16359 12285
ind 10
+ 6 0
= 16362 1
subst 14915 1 12284 16280 14938
add0 193
law 16365
subst 16363 193 12285 16364 16366
mp 16360 16361 16367
+ 168 6
= 16369 1
s 7
s 12232
= 16372 1
s 9
s 15903
= 16375 193
refl 16374
law 16377
subst 16376 9 14962 16300 16378
= 16372 193
refl 16371
law 16381
subst 16380 7 9 1883 16382
subst 16373 16374 16355 16379 16383
addS 6 1
law 16385
subst 16370 16371 16355 16384 16386
intro 16387
gen 16388
mp 16358 16368 16389
gen 16390
mp 12 16353 16391
intro 16392
+ 0 193
= 16394 193
imp 3 16395
all 16396
+ 0 0
= 16398 0
ind 3
add0 0
law 16401
mp 16399 16400 16402
+ 0 6
= 16404 1
s 2
s 16329
= 16407 193
refl 16406
law 16409
subst 16408 2 1 1883 16410
addS 0 1
law 16412
subst 16405 16406 193 16411 16413
intro 16414
gen 16415
mp 16397 16403 16416
mp 4 16393 16417"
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
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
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
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n1 + n3) = n2) → False)) → False) → (∀ n3 : Nat, (∀ n4 : Nat, ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n5 : Nat, (((n1 + n5) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n3) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n1) → False)) → False) → (((∀ n7 : Nat, (((n1 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n5 : Nat, (((n0 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n5 : Nat, (((n2 + n5) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ (Nat.succ 0)) + n5) = n2) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((Nat.succ n5) = n4) → (((((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n9) + n11) = n5) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, ((((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n11 : Nat, ((n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → (((∀ n7 : Nat, (((n2 + n7) = (n6 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((n3 + n5) = n4) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n1 + n3) = n2)) → (∀ n3 : Nat, (∀ n4 : Nat, ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n5 : Nat, ((n1 + n5) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n1)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n3) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n1)) ∧ (∃ n7 : Nat, ((n1 + n7) = (n6 * n0)))))))))))) → ((((∃ n5 : Nat, ((n0 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n5 : Nat, ((n2 + n5) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n0)) → ((∃ n5 : Nat, (((Nat.succ (Nat.succ 0)) + n5) = n2)) → (∃ n5 : Nat, (∃ n6 : Nat, (((Nat.succ n5) = n4) ∧ ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ (Nat.succ 0)) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + (Nat.succ 0))))) ∧ ((∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n9) + n11) = n5)) → (((∃ n11 : Nat, (((Nat.succ n10) + n11) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) → ((∃ n11 : Nat, (((Nat.succ (n10 * n0)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n11 : Nat, (n7 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 * n0))))))))) ∧ ((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n5) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n5) * n8))) + n6)))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) ∧ (∃ n7 : Nat, ((n2 + n7) = (n6 * n0)))))))))))) → (∃ n5 : Nat, ((n3 + n5) = n4)))))))))) :=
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
