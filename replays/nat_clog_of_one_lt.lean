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
v n1
= 4 11
imp 12 7
all 13
imp 14 7
v n6
+ 16 3
= 17 1
imp 18 7
all 19
imp 20 7
v n3
= 22 0
imp 21 23
v n5
+ 25 3
= 26 1
imp 27 7
all 28
imp 29 7
imp 30 23
= 4 16
imp 32 7
all 33
imp 34 7
= 4 25
imp 36 7
all 37
imp 38 7
s 11
= 40 25
* 1 11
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
= 58 16
imp 59 7
all 60
imp 61 7
+ 40 3
* 57 22
s 64
= 63 65
imp 66 7
all 67
imp 68 7
v n4
* 3 65
+ 71 11
= 70 72
imp 73 7
all 74
imp 75 7
imp 76 7
imp 69 77
imp 78 7
v n12
* 11 80
s 81
+ 82 3
s 57
* 84 22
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
s 22
+ 104 3
s 70
* 106 11
s 107
= 105 108
imp 109 7
all 110
imp 111 7
* 3 108
+ 113 22
= 5 114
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
imp 56 125
imp 126 7
imp 127 7
all 128
imp 129 7
imp 130 7
all 131
imp 132 7
v n7
= 63 134
imp 135 7
all 136
imp 137 7
+ 134 3
v n8
* 11 140
= 139 141
imp 142 7
all 143
imp 144 7
imp 145 7
imp 138 146
imp 147 7
imp 148 7
imp 133 149
imp 150 7
imp 151 7
imp 41 152
imp 153 7
imp 154 7
all 155
imp 156 7
imp 157 7
all 158
imp 159 7
imp 39 160
imp 35 161
imp 162 7
imp 31 163
imp 164 7
imp 165 7
imp 24 166
imp 167 7
+ 1 3
+ 25 16
= 169 170
imp 171 7
all 172
imp 173 7
+ 1 5
+ 70 25
= 175 176
imp 174 177
+ 170 3
= 179 1
imp 180 7
all 181
imp 182 7
= 5 0
imp 183 184
imp 185 7
imp 178 186
imp 187 7
= 25 0
= 11 0
imp 189 190
= 169 16
imp 192 7
all 193
imp 194 7
* 16 5
+ 196 3
= 197 22
imp 198 7
imp 138 199
imp 200 7
imp 201 7
all 202
imp 203 7
imp 195 204
imp 205 7
imp 191 206
imp 207 7
= 3 0
imp 21 209
+ 5 3
= 211 1
imp 212 7
all 213
imp 214 7
imp 215 209
= 40 5
= 63 70
imp 218 7
all 219
imp 220 7
+ 70 3
= 222 141
imp 223 7
all 224
imp 225 7
imp 226 7
imp 221 227
imp 228 7
imp 229 7
imp 133 230
imp 231 7
imp 232 7
imp 217 233
imp 234 7
imp 235 7
all 236
imp 237 7
imp 238 7
all 239
imp 240 7
imp 10 241
imp 35 242
imp 243 7
imp 216 244
imp 245 7
imp 246 7
imp 210 247
imp 248 7
+ 3 1
= 22 250
imp 249 251
imp 208 252
imp 188 253
imp 168 254
all 255
all 256
all 257
all 258
imp 15 259
imp 10 260
all 261
all 262"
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
= 619 112
imp 1385 89
all 1386
imp 1387 89
s 133
+ 1389 1
= 1390 135
imp 1391 89
all 1392
imp 1393 89
imp 108 1394
imp 1388 1395
all 1396
all 1397
all 1398
all 1399
= 5 0
imp 1401 191
+ 69 1
= 1403 112
imp 1404 89
imp 480 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
imp 298 1410
imp 1411 89
imp 1402 1412
imp 1413 89
* 17 6
= 722 1415
imp 1416 89
all 1417
imp 1418 89
imp 1414 1419
imp 298 1420
all 1421
all 1422
all 1423
+ 112 17
= 6 1425
imp 1290 191
+ 148 1
= 1428 17
imp 1429 89
imp 950 1430
imp 1431 89
imp 1432 89
all 1433
imp 1434 89
imp 550 1435
imp 1436 89
imp 1427 1437
imp 1438 89
= 128 148
imp 1440 89
all 1441
imp 1442 89
imp 1439 1443
imp 1426 1444
imp 550 1445
all 1446
all 1447
all 1448
all 1449
imp 946 692
imp 117 1451
imp 1368 1452
imp 1300 1453
all 1454
all 1455
all 1456
all 1457
all 1458
imp 950 797
imp 946 1460
imp 1368 1461
imp 1300 1462
all 1463
all 1464
all 1465
all 1466
all 1467
imp 977 302
imp 905 1469
imp 901 1470
all 1471
all 1472
all 1473
imp 1410 89
all 1475
imp 1476 89
imp 302 1477
all 1478
all 1479
= 1 112
imp 1290 1481
+ 311 5
= 1483 127
imp 1484 89
all 1485
imp 1486 89
imp 1487 89
imp 480 1488
imp 1489 89
imp 550 1490
imp 1491 89
imp 1482 1492
imp 1493 89
imp 1407 1494
all 1495
all 1496
all 1497
all 1498
= 1 17
imp 1401 1500
+ 70 5
= 1502 112
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
imp 436 1507
imp 1508 89
imp 298 1509
imp 1510 89
imp 1501 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
all 1516
all 1517
= 722 252
imp 1519 89
all 1520
imp 1521 89
* 127 112
+ 1523 17
= 1524 252
imp 1525 89
imp 1522 1526
imp 1527 89
= 7 252
imp 1529 89
all 1530
imp 1531 89
* 127 5
+ 1533 1
= 1534 252
imp 1535 89
imp 1532 1536
imp 1537 89
= 112 5
= 17 1
imp 1540 89
imp 1539 1541
imp 1542 89
imp 1538 1543
imp 1528 1544
all 1545
all 1546
all 1547
all 1548
all 1549
all 1550
imp 1290 1401
+ 406 1
= 1553 127
imp 1554 89
imp 950 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 550 1560
imp 1561 89
imp 1552 1562
imp 1563 89
imp 1494 1407
imp 1564 1565
imp 550 1566
all 1567
all 1568
all 1569
all 1570
imp 1494 1404
imp 1564 1572
all 1573
all 1574
all 1575
all 1576
all 1405
imp 1578 89
imp 1414 1579
all 1580
all 1581
all 1582
+ 127 112
= 168 1584
= 112 0
imp 1586 1401
= 147 112
imp 1588 89
imp 1532 1589
imp 1590 89
imp 1591 89
all 1592
imp 1593 89
imp 417 1594
imp 1595 89
imp 1587 1596
imp 1597 89
= 1285 1533
imp 1599 89
all 1600
imp 1601 89
imp 1602 108
imp 1598 1603
imp 1585 1604
imp 417 1605
all 1606
all 1607
all 1608
all 1609
all 1610
= 127 1
+ 1 51
= 6 1
+ 5 51
= 1 1615
hyp
spec 15 1 1617
spec 14 51 1618
refl 1613
law 1620
subst 1616 1613 289 1619 1621
= 1615 1
+ 1 0
s 1624
+ 5 0
s 1626
= 1627 193
add0 1
law 1629
refl 1625
law 1631
subst 1628 1624 1 1630 1632
addS 1 0
law 1634
subst 1623 1625 193 1633 1635
subst 1616 1613 193 1636 1621
subst 1614 1613 289 1619 1637
subst 1614 289 1613 1622 1638
= 128 6
imp 1640 89
all 1641
imp 1642 89
= 1285 5
imp 1644 89
all 1645
imp 1646 89
= 8 252
imp 1648 89
all 1649
imp 1650 89
imp 1651 1612
imp 1647 1652
spec 214 112 1617
spec 1653 193 1654
imp 1336 89
all 1656
v n12
* 5 1658
s 1659
+ 1660 1
= 1661 258
imp 1662 89
all 1663
imp 1664 89
+ 263 1659
= 127 1666
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
imp 1665 1671
imp 1672 89
imp 251 1673
imp 740 1674
all 1675
all 1676
imp 1677 834
imp 1678 89
imp 1679 89
imp 232 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
imp 1688 89
all 1689
imp 1690 89
spec 892 252 1617
spec 1691 1 1692
= 1285 168
imp 1694 89
all 1695
imp 1696 89
imp 850 1322
all 1698
all 1699
* 112 780
s 1701
+ 1702 1
= 1703 859
imp 1704 89
all 1705
imp 1706 89
+ 864 1701
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1707 1713
imp 1714 89
imp 1715 89
imp 1700 1716
imp 1717 89
imp 1718 89
imp 232 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
+ 576 1
= 1728 51
imp 1729 89
all 1730
imp 1731 89
= 127 0
imp 1732 1733
= 1341 51
imp 1735 89
all 1736
imp 1737 89
imp 1738 1733
= 217 576
imp 1740 89
all 1741
imp 1742 89
= 217 569
imp 1744 89
all 1745
imp 1746 89
= 6 569
v n13
* 5 1749
s 1750
+ 1751 1
= 1752 258
imp 1753 89
all 1754
imp 1755 89
+ 263 1750
= 127 1757
imp 1758 89
all 1759
imp 1760 89
imp 1761 89
imp 1756 1762
imp 1763 89
imp 251 1764
imp 740 1765
all 1766
all 1767
imp 1768 834
imp 1769 89
imp 1770 89
imp 232 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
= 7 747
imp 1780 89
all 1781
imp 1782 89
+ 747 1
= 1784 917
imp 1785 89
all 1786
imp 1787 89
imp 1788 89
imp 1783 1789
imp 1790 89
imp 1791 89
imp 1779 1792
imp 1793 89
imp 1794 89
imp 1748 1795
imp 1796 89
imp 1797 89
all 1798
imp 1799 89
imp 1800 89
all 1801
imp 1802 89
imp 1747 1803
imp 1743 1804
imp 1805 89
imp 1739 1806
imp 1807 89
imp 1808 89
imp 1734 1809
imp 1810 89
= 1784 51
imp 1812 89
all 1813
imp 1814 89
= 252 0
imp 1815 1816
imp 1732 1816
= 217 747
imp 1819 89
all 1820
imp 1821 89
= 6 576
v n14
* 5 1824
s 1825
+ 1826 1
= 1827 258
imp 1828 89
all 1829
imp 1830 89
+ 263 1825
= 127 1832
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
imp 1831 1837
imp 1838 89
imp 251 1839
imp 740 1840
all 1841
all 1842
imp 1843 834
imp 1844 89
imp 1845 89
imp 232 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
= 7 780
imp 1855 89
all 1856
imp 1857 89
+ 780 1
v n10
* 5 1860
= 1859 1861
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
imp 1858 1866
imp 1867 89
imp 1868 89
imp 1854 1869
imp 1870 89
imp 1871 89
imp 1823 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1743 1880
imp 1822 1881
imp 1882 89
imp 1818 1883
imp 1884 89
imp 1885 89
imp 1817 1886
imp 1887 89
s 576
= 169 1889
imp 1890 89
all 1891
imp 1892 89
imp 1893 1674
all 1894
all 1895
s 620
* 1897 5
s 1898
= 722 1899
imp 1900 89
all 1901
imp 1902 89
* 1 1899
+ 1904 112
= 17 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1903 1910
imp 1911 89
imp 1912 89
imp 1896 1913
imp 1914 89
imp 1915 89
imp 232 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
= 1728 5
imp 1925 89
all 1926
imp 1927 89
= 1341 356
imp 1929 89
all 1930
imp 1931 89
imp 1928 1932
imp 1924 1933
imp 1888 1934
* 1 569
= 1859 51
imp 1937 89
all 1938
imp 1939 89
= 569 0
imp 1940 1941
imp 1815 1941
= 217 780
imp 1944 89
all 1945
imp 1946 89
= 6 747
v n15
* 5 1949
s 1950
+ 1951 1
= 1952 258
imp 1953 89
all 1954
imp 1955 89
+ 263 1950
= 127 1957
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
imp 1956 1962
imp 1963 89
imp 251 1964
imp 740 1965
all 1966
all 1967
imp 1968 834
imp 1969 89
imp 1970 89
imp 232 1971
imp 1972 89
imp 1973 89
all 1974
imp 1975 89
imp 1976 89
all 1977
imp 1978 89
= 7 1860
imp 1980 89
all 1981
imp 1982 89
+ 1860 1
= 1984 1307
imp 1985 89
all 1986
imp 1987 89
imp 1988 89
imp 1983 1989
imp 1990 89
imp 1991 89
imp 1979 1992
imp 1993 89
imp 1994 89
imp 1948 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 1822 2003
imp 1947 2004
imp 2005 89
imp 1943 2006
imp 2007 89
imp 2008 89
imp 1942 2009
imp 2010 89
= 1784 5
imp 2012 89
all 2013
imp 2014 89
= 1728 17
imp 2016 89
all 2017
imp 2018 89
imp 2015 2019
imp 1779 2020
imp 2011 2021
all 2022
= 1984 51
imp 2024 89
all 2025
imp 2026 89
imp 2027 1290
imp 1940 1290
= 217 1860
imp 2030 89
all 2031
imp 2032 89
v n16
* 5 2034
s 2035
+ 2036 1
= 2037 258
imp 2038 89
all 2039
imp 2040 89
+ 263 2035
= 127 2042
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
imp 2041 2047
imp 2048 89
imp 251 2049
imp 740 2050
all 2051
all 2052
imp 2053 834
imp 2054 89
imp 2055 89
imp 232 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 7 1306
imp 2065 89
all 2066
imp 2067 89
+ 1306 1
= 2069 1659
imp 2070 89
all 2071
imp 2072 89
imp 2073 89
imp 2068 2074
imp 2075 89
imp 2076 89
imp 2064 2077
imp 2078 89
imp 2079 89
imp 1305 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 1947 2088
imp 2033 2089
imp 2090 89
imp 2029 2091
imp 2092 89
imp 2093 89
imp 2028 2094
imp 2095 89
= 1859 5
imp 2097 89
all 2098
imp 2099 89
imp 2100 117
imp 1854 2101
imp 2096 2102
all 2103
all 2104
= 2069 51
imp 2106 89
all 2107
imp 2108 89
imp 2109 1290
= 217 1306
imp 2111 89
all 2112
imp 2113 89
v n17
* 5 2115
s 2116
+ 2117 1
= 2118 258
imp 2119 89
all 2120
imp 2121 89
+ 263 2116
= 127 2123
imp 2124 89
all 2125
imp 2126 89
imp 2127 89
imp 2122 2128
imp 2129 89
imp 251 2130
imp 740 2131
all 2132
all 2133
imp 2134 834
imp 2135 89
imp 2136 89
imp 232 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
= 1341 1750
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
imp 1340 2150
imp 2151 89
imp 2152 89
imp 2145 2153
imp 2154 89
imp 2155 89
imp 1305 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
all 2162
imp 2163 89
imp 1304 2164
imp 2114 2165
imp 2166 89
imp 1296 2167
imp 2168 89
imp 2169 89
imp 2110 2170
imp 2171 89
imp 1979 1377
imp 2172 2173
all 2174
all 2175
all 2176
spec 1383 569 1617
spec 2177 252 2178
spec 2105 127 2179
spec 2023 6 2180
spec 1935 1936 2181
mp 1811 2182 1617
imp 1066 1674
all 2184
all 2185
imp 2186 1101
imp 2187 89
imp 2188 89
imp 232 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
* 112 1860
s 2198
+ 2199 1
= 2200 1899
imp 2201 89
all 2202
imp 2203 89
+ 1904 2198
= 17 2205
imp 2206 89
all 2207
imp 2208 89
imp 2209 89
imp 2204 2210
imp 2211 89
imp 2212 89
imp 1896 2213
imp 2214 89
imp 2215 89
imp 232 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
imp 2221 89
all 2222
imp 2223 89
imp 2197 2224
imp 850 1765
all 2226
all 2227
* 112 1306
s 2229
+ 2230 1
= 2231 859
imp 2232 89
all 2233
imp 2234 89
+ 864 2229
= 17 2236
imp 2237 89
all 2238
imp 2239 89
imp 2240 89
imp 2235 2241
imp 2242 89
imp 2243 89
imp 2228 2244
imp 2245 89
imp 2246 89
imp 232 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 1779 2255
all 2256
spec 887 569 1617
spec 2257 5 2258
spec 2225 1 2259
mp 1336 2260 1617
mp 1727 2183 2261
* 576 112
+ 2263 1
= 2264 815
imp 2265 89
all 2266
imp 2267 89
= 1341 2263
imp 2269 89
all 2270
imp 2271 89
* 747 127
= 1728 2273
imp 2274 89
all 2275
imp 2276 89
+ 2273 1
= 2278 5
imp 2279 89
all 2280
imp 2281 89
imp 2282 1928
imp 2277 2283
= 1784 17
imp 2285 89
all 2286
imp 2287 89
imp 108 2015
imp 2288 2289
all 2290
* 569 17
spec 125 252 1617
spec 2291 2292 2293
spec 2284 1936 2294
imp 1941 1290
= 289 576
imp 2297 89
all 2298
imp 2299 89
= 2264 127
imp 2301 89
imp 1783 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2300 2307
imp 2308 89
imp 2296 2309
imp 2310 89
+ 252 569
= 356 2312
= 289 747
imp 2314 89
all 2315
imp 2316 89
+ 569 576
= 618 2318
= 576 0
imp 2320 191
* 747 5
+ 2322 1
= 2323 252
imp 2324 89
imp 1858 2325
imp 2326 89
imp 2327 89
all 2328
imp 2329 89
imp 2317 2330
imp 2331 89
imp 2321 2332
imp 2333 89
= 1728 2322
imp 2335 89
all 2336
imp 2337 89
imp 2334 2338
imp 2319 2339
imp 2317 2340
= 289 780
imp 2342 89
all 2343
imp 2344 89
+ 576 747
= 6 2346
= 747 0
imp 2348 191
* 780 5
+ 2350 1
= 2351 17
imp 2352 89
imp 1983 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2345 2358
imp 2359 89
imp 2349 2360
imp 2361 89
= 1784 2350
imp 2363 89
all 2364
imp 2365 89
imp 2362 2366
imp 2347 2367
imp 2345 2368
all 2369
+ 747 17
= 6 2371
= 1859 148
imp 2373 89
all 2374
imp 2375 89
imp 1439 2376
imp 2372 2377
imp 550 2378
all 2379
all 2380
spec 1449 252 1617
spec 2381 569 2382
spec 2370 112 2383
spec 2341 17 2384
= 289 216
imp 2386 89
all 2387
imp 2388 89
= 217 5
imp 2390 89
all 2391
imp 2392 89
imp 2393 302
imp 2389 2394
imp 108 302
imp 298 2396
all 2397
spec 125 51 1617
spec 2398 216 2399
spec 2395 569 2400
spec 102 51 1617
mp 2389 2401 2402
mp 1743 2403 1617
mp 2300 2385 2404
= 618 1
+ 51 112
= 289 2318
imp 2408 89
all 2409
imp 2410 89
= 2407 2312
imp 2411 2412
+ 2318 1
= 2414 51
imp 2415 89
all 2416
imp 2417 89
imp 2418 1586
imp 2419 89
imp 2413 2420
mp 2413 1617 1617
intro 2422
intro 2423
mp 2421 1617 2424
intro 2425
dne 2426
= 1341 2318
imp 2428 89
all 2429
imp 2430 89
= 289 569
imp 2432 89
all 2433
imp 2434 89
imp 1928 302
imp 2300 2436
spec 2398 252 2399
spec 2437 2312 2438
spec 2395 252 2400
mp 2389 2440 2402
mp 1747 2441 1617
mp 2435 2439 2442
= 2312 2312
spec 2429 569 1617
refl 2312
law 2446
mp 2444 2445 2447
intro 2448
mp 2431 2443 2449
mp 2411 2427 2450
+ 112 51
+ 1 127
= 128 2453
spec 15 112 1617
spec 2454 51 2455
+ 127 51
= 1 2457
= 2457 1
+ 112 0
s 2460
+ 127 0
s 2462
= 2463 193
add0 112
law 2465
refl 2461
law 2467
subst 2464 2460 112 2466 2468
addS 112 0
law 2470
subst 2459 2461 356 2469 2471
refl 2452
law 2473
subst 2458 2452 356 2472 2474
subst 2406 2452 2407 2456 2475
subst 2406 2407 2312 2451 2476
mp 2313 2405 2477
mp 2311 2478 1617
mp 2272 2295 2479
= 2264 2263
imp 2481 89
all 2482
imp 2483 89
= 2278 2273
imp 2485 89
all 2486
imp 2487 89
imp 2282 2282
imp 2488 2489
* 780 252
+ 2491 1
= 2492 17
imp 2493 89
all 2494
imp 2495 89
= 2492 5
imp 2497 89
all 2498
imp 2499 89
imp 108 2500
imp 2496 2501
all 2502
spec 125 2292 1617
spec 2503 2292 2504
spec 2490 1936 2505
= 2292 2292
= 2263 1
imp 2508 2282
spec 110 2292 1617
spec 2509 2292 2510
refl 2292
law 2512
mp 2507 2511 2513
mp 2484 2506 2514
* 576 5
+ 2516 1
= 2517 815
imp 2518 89
all 2519
imp 2520 89
= 2264 2516
imp 2522 89
all 2523
imp 2524 89
* 747 17
= 2278 2526
imp 2527 89
all 2528
imp 2529 89
+ 2526 1
= 2531 5
imp 2532 89
all 2533
imp 2534 89
imp 2535 2282
imp 2530 2536
* 569 1
spec 2503 2538 2504
spec 2537 1936 2539
= 1728 576
imp 2541 89
all 2542
imp 2543 89
= 1784 747
imp 2545 89
all 2546
imp 2547 89
= 2278 2322
imp 2549 89
all 2550
imp 2551 89
imp 692 2552
imp 2548 2553
= 1859 780
imp 2555 89
all 2556
imp 2557 89
* 780 17
+ 2559 1
= 2560 2350
imp 2561 89
all 2562
imp 2563 89
imp 108 2564
imp 2558 2565
all 2566
= 1984 112
imp 2568 89
all 2569
imp 2570 89
* 1860 17
+ 2572 1
= 2573 148
imp 2574 89
all 2575
imp 2576 89
imp 108 2577
imp 2571 2578
all 2579
all 2580
spec 157 569 1617
spec 2581 569 2582
spec 2567 17 2583
spec 2554 1 2584
spec 92 569 1617
mp 2544 2585 2586
= 25 17
imp 2588 89
all 2589
imp 2590 89
imp 1732 1401
imp 909 1401
= 6 112
= 1285 917
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
imp 1532 2599
imp 2600 89
imp 2601 89
imp 1779 2602
imp 2603 89
imp 2604 89
imp 2594 2605
imp 2606 89
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 901 2613
imp 1743 2614
imp 2615 89
imp 2593 2616
imp 2617 89
imp 2618 89
imp 2592 2619
imp 2620 89
imp 1815 1290
= 1341 1861
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 1340 2627
imp 2628 89
imp 2629 89
imp 1854 2630
imp 2631 89
imp 2632 89
imp 1305 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 1304 2641
imp 1822 2642
imp 2643 89
imp 1296 2644
imp 2645 89
imp 2646 89
imp 2622 2647
imp 2648 89
= 113 112
imp 2650 89
all 2651
imp 2652 89
imp 2197 692
imp 2653 2654
imp 2649 2655
imp 1822 2656
imp 1940 1586
imp 1289 1586
= 6 252
= 7 576
imp 2661 89
all 2662
imp 2663 89
= 1728 1307
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
imp 2664 2669
imp 2670 89
imp 2671 89
imp 1979 2672
imp 2673 89
imp 2674 89
imp 2660 2675
imp 2676 89
imp 2677 89
all 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 1300 2683
imp 1947 2684
imp 2685 89
imp 2659 2686
imp 2687 89
imp 2688 89
imp 2658 2689
imp 2690 89
= 128 17
imp 2692 89
all 2693
imp 2694 89
imp 1779 1647
imp 2695 2696
imp 2691 2697
imp 1947 2698
all 2699
imp 1738 1290
= 1784 1659
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
imp 1783 2706
imp 2707 89
imp 2708 89
imp 2064 2709
imp 2710 89
imp 2711 89
imp 1305 2712
imp 2713 89
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 1747 2720
imp 2033 2721
imp 2722 89
imp 2701 2723
imp 2724 89
imp 2725 89
imp 2028 2726
imp 2727 89
= 1341 5
imp 2729 89
all 2730
imp 2731 89
imp 1854 2732
imp 117 2733
imp 2728 2734
imp 2033 2735
all 2736
all 2737
imp 1979 692
imp 117 2739
imp 2172 2740
imp 2114 2741
all 2742
all 2743
all 2744
spec 1458 569 1617
spec 2745 17 2746
spec 2738 5 2747
spec 2700 5 2748
spec 2657 1 2749
mp 1743 2750 1617
mp 2621 2751 1617
spec 92 5 1617
mp 2591 2752 2753
mp 1336 2754 1617
mp 121 2587 2755
mp 2525 2540 2756
= 2538 1936
= 2516 1
imp 2759 2535
spec 110 2538 1617
spec 2760 1936 2761
* 576 1
* 1 576
= 2763 2764
spec 66 569 1617
spec 2765 1 2766
mp 2758 2762 2767
mp 2521 2757 2768
mp 2268 2515 2769
mp 2268 2480 2770
mp 1345 2262 2771
mp 1697 1617 2772
intro 2773
gen 2774
mp 1657 1693 2775
intro 2776
dne 2777
mp 1643 1655 2778
= 127 193
imp 2780 89
all 2781
spec 395 112 1617
imp 1738 1586
= 1728 1067
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
imp 2664 2789
imp 2790 89
imp 2791 89
imp 1688 2792
imp 2793 89
imp 2794 89
imp 2660 2795
imp 2796 89
imp 2797 89
all 2798
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 1300 2803
imp 1747 2804
imp 2805 89
imp 2659 2806
imp 2807 89
imp 2808 89
imp 2784 2809
imp 2810 89
imp 1732 191
imp 1738 191
imp 916 1795
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 1747 2821
imp 1743 2822
imp 2823 89
imp 2813 2824
imp 2825 89
imp 2826 89
imp 2812 2827
imp 2828 89
imp 2829 302
imp 1747 2830
imp 1743 2831
imp 1815 191
= 128 1861
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 950 2838
imp 2839 89
imp 2840 89
imp 1854 2841
imp 2842 89
imp 2843 89
imp 916 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 905 2852
imp 1822 2853
imp 2854 89
imp 915 2855
imp 2856 89
imp 2857 89
imp 2833 2858
imp 2859 89
imp 2860 302
imp 905 2861
imp 1822 2862
all 2863
spec 1473 252 1617
spec 2864 127 2865
spec 2832 112 2866
mp 1747 2867 1617
mp 1300 2868 1617
mp 2811 2869 1617
mp 417 2783 2870
imp 1779 89
all 2872
imp 2873 89
spec 892 569 1617
spec 2874 1 2875
= 722 569
imp 2877 89
all 2878
imp 2879 89
= 619 5
imp 2881 89
all 2882
imp 2883 89
= 1 569
refl 252
law 2886
subst 2885 252 6 1617 2887
= 619 6
imp 2889 89
all 2890
imp 2891 89
imp 692 2892
spec 175 17 1617
spec 2893 5 2894
imp 1066 1765
all 2896
all 2897
imp 2898 1101
imp 2899 89
imp 2900 89
imp 232 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
imp 2906 89
all 2907
imp 2908 89
imp 1647 132
imp 2909 2910
imp 2691 2911
imp 2027 1733
imp 1748 2712
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 1747 2921
imp 2033 2922
imp 2923 89
imp 1739 2924
imp 2925 89
imp 2926 89
imp 2913 2927
imp 2928 89
= 1285 17
imp 2930 89
all 2931
imp 2932 89
imp 2732 2933
imp 1854 2934
imp 2929 2935
all 2936
imp 1732 1290
= 1859 1750
imp 2939 89
all 2940
imp 2941 89
imp 2942 89
imp 1858 2943
imp 2944 89
imp 2945 89
imp 2145 2946
imp 2947 89
imp 2948 89
imp 1305 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 1743 2957
imp 2114 2958
imp 2959 89
imp 2938 2960
imp 2961 89
imp 2962 89
imp 2110 2963
imp 2964 89
imp 1928 117
imp 1979 2966
imp 2965 2967
all 2968
all 2969
+ 1658 1
= 2971 51
imp 2972 89
all 2973
imp 2974 89
imp 2975 1290
= 217 1658
imp 2977 89
all 2978
imp 2979 89
v n18
* 5 2981
s 2982
+ 2983 1
= 2984 258
imp 2985 89
all 2986
imp 2987 89
+ 263 2982
= 127 2989
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
imp 2988 2994
imp 2995 89
imp 251 2996
imp 740 2997
all 2998
all 2999
imp 3000 834
imp 3001 89
imp 3002 89
imp 232 3003
imp 3004 89
imp 3005 89
all 3006
imp 3007 89
imp 3008 89
all 3009
imp 3010 89
= 1341 1825
imp 3012 89
all 3013
imp 3014 89
imp 3015 89
imp 1340 3016
imp 3017 89
imp 3018 89
imp 3011 3019
imp 3020 89
imp 3021 89
imp 1305 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 1304 3030
imp 2980 3031
imp 3032 89
imp 1296 3033
imp 3034 89
imp 3035 89
imp 2976 3036
imp 3037 89
imp 2064 1377
imp 3038 3039
all 3040
all 3041
all 3042
spec 1383 576 1617
spec 3043 112 3044
spec 2970 17 3045
spec 2937 5 3046
spec 2912 1 3047
mp 2649 3048 1617
mp 1688 3049 1617
imp 2320 1586
= 2278 252
imp 3052 89
imp 1858 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 2317 3058
imp 3059 89
imp 3051 3060
imp 3061 89
= 620 2346
imp 2348 1733
= 2492 569
imp 3065 89
imp 1983 3066
imp 3067 89
imp 3068 89
all 3069
imp 3070 89
imp 2345 3071
imp 3072 89
imp 3064 3073
imp 3074 89
imp 2366 1647
imp 3075 3076
imp 3063 3077
imp 2345 3078
= 289 1860
imp 3080 89
all 3081
imp 3082 89
+ 747 780
= 846 3084
= 780 0
imp 3086 1401
= 2573 576
imp 3088 89
imp 2068 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3083 3094
imp 3095 89
imp 3087 3096
imp 3097 89
* 1860 5
= 1859 3099
imp 3100 89
all 3101
imp 3102 89
imp 3103 108
imp 3098 3104
imp 3085 3105
imp 3083 3106
all 3107
= 289 1306
imp 3109 89
all 3110
imp 3111 89
+ 780 1860
= 168 3113
= 1860 0
imp 3115 1401
= 7 1658
imp 3117 89
all 3118
imp 3119 89
* 1306 17
+ 3121 1
= 3122 112
imp 3123 89
imp 3120 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3112 3129
imp 3130 89
imp 3116 3131
imp 3132 89
* 1306 5
= 1984 3134
imp 3135 89
all 3136
imp 3137 89
imp 3138 108
imp 3133 3139
imp 3114 3140
imp 3112 3141
all 3142
all 3143
+ 1860 112
= 168 3145
= 2069 1533
imp 3147 89
all 3148
imp 3149 89
imp 3150 108
imp 1598 3151
imp 3146 3152
imp 417 3153
all 3154
all 3155
all 3156
spec 1610 569 1617
spec 3157 576 3158
spec 3144 127 3159
spec 3108 112 3160
spec 3079 1 3161
spec 2395 576 2400
mp 2389 3163 2402
mp 1822 3164 1617
mp 2317 3162 3165
= 620 1
+ 51 127
= 289 2346
imp 3169 89
all 3170
imp 3171 89
= 3168 2318
imp 3172 3173
+ 2346 1
= 3175 51
imp 3176 89
all 3177
imp 3178 89
imp 3179 1733
imp 3180 89
imp 3174 3181
mp 3174 1617 1617
intro 3183
intro 3184
mp 3182 1617 3185
intro 3186
dne 3187
= 1728 2346
imp 3189 89
all 3190
imp 3191 89
imp 2015 302
imp 2317 3193
spec 2398 569 2399
spec 3194 2318 3195
mp 2300 3196 2404
= 2318 2318
spec 3190 576 1617
refl 2318
law 3200
mp 3198 3199 3201
intro 3202
mp 3192 3197 3203
mp 3172 3188 3204
+ 1 252
= 1285 3206
spec 15 127 1617
spec 3207 51 3208
+ 252 51
= 1 3210
= 3210 1
+ 252 0
s 3213
= 3214 193
add0 127
law 3216
refl 2463
law 3218
subst 3215 2462 127 3217 3219
addS 127 0
law 3221
subst 3212 2463 618 3220 3222
refl 2457
law 3224
subst 3211 2457 618 3223 3225
subst 3167 2457 3168 3209 3226
subst 3167 3168 2318 3205 3227
mp 2319 3166 3228
mp 3062 3229 1617
= 1 2322
* 747 1
* 1 747
= 3232 3233
spec 66 576 1617
spec 3234 1 3235
refl 2763
law 3237
subst 3231 2763 2764 3236 3238
= 169 1860
imp 3240 89
all 3241
imp 3242 89
imp 3243 1674
all 3244
all 3245
s 747
* 3247 5
s 3248
= 2200 3249
imp 3250 89
all 3251
imp 3252 89
* 1 3249
+ 3254 2198
= 17 3255
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
imp 3253 3260
imp 3261 89
imp 3262 89
imp 3246 3263
imp 3264 89
imp 3265 89
imp 232 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
= 1341 569
imp 3275 89
all 3276
imp 3277 89
= 169 1306
imp 3279 89
all 3280
imp 3281 89
imp 3282 1765
all 3283
all 3284
s 780
* 3286 5
s 3287
= 722 3288
imp 3289 89
all 3290
imp 3291 89
* 1 3288
+ 3293 112
= 17 3294
imp 3295 89
all 3296
imp 3297 89
imp 3298 89
imp 3292 3299
imp 3300 89
imp 3301 89
imp 3285 3302
imp 3303 89
imp 3304 89
imp 232 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3313 2015
imp 2544 3314
imp 2011 3315
imp 1947 3316
imp 2027 2320
imp 1940 2320
= 6 780
imp 3320 2080
imp 3321 89
imp 3322 89
all 3323
imp 3324 89
imp 3325 89
all 3326
imp 3327 89
imp 1947 3328
imp 2033 3329
imp 3330 89
imp 3319 3331
imp 3332 89
imp 3333 89
imp 3318 3334
imp 3335 89
imp 1854 2100
imp 2288 3337
imp 3336 3338
imp 2033 3339
all 3340
= 2971 1750
imp 3342 89
all 3343
imp 3344 89
imp 3345 89
imp 3120 3346
imp 3347 89
imp 3348 89
imp 2145 3349
imp 3350 89
imp 3351 89
imp 1305 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
imp 2033 3360
imp 2114 3361
imp 3362 89
imp 2028 3363
imp 3364 89
imp 3365 89
imp 2110 3366
imp 3367 89
= 1984 5
imp 3369 89
all 3370
imp 3371 89
imp 1979 3372
imp 117 3373
imp 3368 3374
imp 2114 3375
all 3376
all 3377
imp 2064 692
imp 117 3379
imp 3038 3380
imp 2980 3381
all 3382
all 3383
all 3384
spec 1458 576 1617
spec 3385 569 3386
spec 3378 252 3387
spec 3341 252 3388
spec 3317 2764 3389
mp 1822 3390 1617
mp 1888 3391 1617
spec 92 252 1617
mp 3278 3392 3393
imp 568 1765
all 3395
all 3396
* 127 1306
s 3398
+ 3399 1
* 356 5
s 3401
= 3400 3402
imp 3403 89
all 3404
imp 3405 89
* 1 3402
+ 3407 3398
= 17 3408
imp 3409 89
all 3410
imp 3411 89
imp 3412 89
imp 3406 3413
imp 3414 89
imp 3415 89
imp 3397 3416
imp 3417 89
imp 3418 89
imp 232 3419
imp 3420 89
imp 3421 89
all 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 1893 1765
all 3428
all 3429
= 2231 1899
imp 3431 89
all 3432
imp 3433 89
+ 1904 2229
= 17 3435
imp 3436 89
all 3437
imp 3438 89
imp 3439 89
imp 3434 3440
imp 3441 89
imp 3442 89
imp 3430 3443
imp 3444 89
imp 3445 89
imp 232 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 2909 3454
imp 850 1840
all 3456
all 3457
* 112 1658
s 3459
+ 3460 1
= 3461 859
imp 3462 89
all 3463
imp 3464 89
+ 864 3459
= 17 3466
imp 3467 89
all 3468
imp 3469 89
imp 3470 89
imp 3465 3471
imp 3472 89
imp 3473 89
imp 3458 3474
imp 3475 89
imp 3476 89
imp 232 3477
imp 3478 89
imp 3479 89
all 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 1854 3485
all 3486
spec 887 576 1617
spec 3487 5 3488
spec 3455 1 3489
mp 1688 3490 1617
subst 3427 6 252 2888 3491
mp 3274 3394 3492
subst 2015 2764 2763 3239 3493
mp 2338 3230 3494
mp 692 3050 3495
mp 117 2895 3496
subst 2884 6 252 2888 3497
mp 2880 1617 3498
intro 3499
gen 3500
mp 1690 2876 3501
intro 3502
dne 3503
mp 568 1617 3504
intro 3505
gen 3506
mp 2782 2871 3507
intro 3508
dne 3509
mp 950 2779 3510
subst 1612 193 1613 1639 3511
intro 3512
intro 3513
intro 3514
intro 3515
gen 3516
gen 3517
gen 3518
gen 3519
intro 3520
intro 3521
gen 3522
gen 3523
intro 3524
imp 436 89
spec 896 1 1617
spec 895 5 3527
= 722 112
imp 3529 89
all 3530
imp 3531 89
spec 181 17 1617
* 127 6
+ 3534 1
= 3535 112
imp 3536 89
all 3537
imp 3538 89
= 722 3534
imp 3540 89
all 3541
imp 3542 89
* 252 168
= 619 3544
imp 3545 89
all 3546
imp 3547 89
+ 3544 1
= 3549 5
imp 3550 89
all 3551
imp 3552 89
imp 3553 2884
imp 3548 3554
+ 620 1
= 3556 17
imp 3557 89
all 3558
imp 3559 89
= 3556 5
imp 3561 89
all 3562
imp 3563 89
imp 108 3564
imp 3560 3565
all 3566
* 112 193
spec 125 168 1617
spec 3567 3568 3569
spec 3555 17 3570
+ 252 127
+ 3572 1
= 3573 3534
imp 3574 89
all 3575
imp 3576 89
= 722 3572
imp 3578 89
all 3579
imp 3580 89
+ 569 252
= 619 3582
imp 3583 89
all 3584
imp 3585 89
+ 3582 1
= 3587 5
imp 3588 89
all 3589
imp 3590 89
imp 3591 2884
imp 3586 3592
spec 3567 1584 3569
spec 3593 3568 3594
= 356 1
imp 3596 2884
spec 110 168 1617
spec 3597 1584 3598
mp 1585 3599 1617
mp 3581 3595 3600
+ 1533 127
+ 3602 1
= 3603 3534
imp 3604 89
all 3605
imp 3606 89
= 3573 3602
imp 3608 89
all 3609
imp 3610 89
* 252 17
+ 3612 252
= 3587 3613
imp 3614 89
all 3615
imp 3616 89
+ 3613 1
= 3618 5
imp 3619 89
all 3620
imp 3621 89
imp 3622 3591
imp 3617 3623
+ 576 569
+ 3625 1
= 3626 17
imp 3627 89
all 3628
imp 3629 89
= 3626 5
imp 3631 89
all 3632
imp 3633 89
imp 108 3634
imp 3630 3635
all 3636
+ 311 112
spec 125 1584 1617
spec 3637 3638 3639
spec 3624 3568 3640
= 128 127
imp 3642 89
all 3643
imp 3644 89
= 1341 3612
imp 3646 89
all 3647
imp 3648 89
+ 3612 5
= 3587 3650
imp 3651 89
all 3652
imp 3653 89
imp 1647 3654
imp 3649 3655
* 569 112
= 1728 3657
imp 3658 89
all 3659
imp 3660 89
+ 576 17
+ 3662 1
+ 3657 5
= 3663 3664
imp 3665 89
all 3666
imp 3667 89
imp 108 3668
imp 3661 3669
all 3670
= 1784 112
imp 3672 89
all 3673
imp 3674 89
+ 2371 1
= 3676 135
imp 3677 89
all 3678
imp 3679 89
imp 108 3680
imp 3675 3681
all 3682
all 3683
spec 144 127 1617
spec 3684 311 3685
spec 3671 112 3686
spec 3656 112 3687
mp 1602 3688 1617
spec 92 112 1617
mp 3645 3689 3690
mp 3611 3641 3691
= 3638 3568
= 3602 1
imp 3694 3622
spec 110 3638 1617
spec 3695 3568 3696
+ 1113 112
= 1 3534
= 3534 1
* 112 289
+ 51 5
* 127 3702
= 3703 1
+ 112 1113
spec 2454 1113 2455
* 112 51
+ 3707 311
* 127 51
+ 3709 1533
= 3710 1
+ 112 311
+ 127 1533
= 3713 128
* 127 1
* 1 127
= 3715 3716
spec 66 112 1617
spec 3717 1 3718
refl 3712
law 3720
subst 3714 311 1113 3719 3721
+ 1 1533
= 3710 3723
spec 53 112 1617
refl 3708
law 3726
subst 3724 3707 112 3725 3727
subst 3711 3712 3705 3722 3728
* 127 289
+ 3709 3715
= 3730 3731
* 252 8
* 252 5
* 252 1
+ 3734 3735
= 3733 3736
all 3737
spec 74 112 1617
spec 3738 51 3739
spec 3732 1 3740
subst 3704 3708 3705 3729 3741
subst 3704 3705 3698 3706 3742
= 3534 3715
refl 3568
law 3745
subst 3744 193 289 1638 3746
subst 3700 3701 3698 3743 3747
subst 3699 3568 3698 3748 3746
= 3602 2453
refl 3638
law 3751
subst 3750 311 1113 3719 3752
subst 3694 3698 3568 3749 3753
mp 3693 3697 3754
mp 3607 3692 3755
mp 3577 3601 3756
mp 3543 3571 3757
all 1589
imp 3759 89
= 3535 146
imp 3761 89
all 3762
imp 3763 89
= 3549 1163
imp 3765 89
all 3766
imp 3767 89
+ 1163 1
= 3769 5
imp 3770 89
all 3771
imp 3772 89
imp 3773 3553
imp 3768 3774
* 569 356
+ 3776 1
= 3777 17
imp 3778 89
all 3779
imp 3780 89
= 3777 5
imp 3782 89
all 3783
imp 3784 89
imp 108 3785
imp 3781 3786
all 3787
spec 125 3568 1617
spec 3788 148 3789
spec 3775 17 3790
= 1285 252
imp 3792 89
all 3793
imp 3794 89
= 3549 3734
imp 3796 89
all 3797
imp 3798 89
imp 186 3799
imp 3795 3800
+ 2292 1
* 569 5
= 3802 3803
imp 3804 89
all 3805
imp 3806 89
imp 108 3807
imp 3278 3808
all 3809
= 1728 112
imp 3811 89
all 3812
imp 3813 89
* 576 17
+ 3815 1
= 3816 148
imp 3817 89
all 3818
imp 3819 89
imp 108 3820
imp 3814 3821
all 3822
all 3823
spec 157 112 1617
spec 3824 112 3825
spec 3810 193 3826
spec 3801 5 3827
mp 3645 3828 3690
mp 436 3829 1617
mp 3764 3791 3830
imp 1733 191
+ 3734 1
= 3833 127
imp 3834 89
imp 1340 3835
imp 3836 89
imp 3837 89
all 3838
imp 3839 89
imp 1266 3840
imp 3841 89
imp 3832 3842
imp 3843 89
all 3835
imp 3845 89
imp 3844 3846
= 1403 252
imp 3848 89
imp 480 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
imp 298 3854
imp 3855 89
imp 1402 3856
imp 3857 89
all 3849
imp 3859 89
imp 3858 3860
all 3861
spec 1582 17 1617
spec 3862 112 3863
spec 3847 5 3864
mp 1598 3865 1617
mp 3760 3831 3866
mp 3539 3758 3867
mp 3532 3533 3868
intro 3869
mp 3526 3528 3870
intro 3871
intro 3872
intro 3873
intro 3874
gen 3875
gen 3876
gen 3877
gen 3878
gen 3879
mp 1611 3525 3880
intro 3881
imp 1494 89
all 3883
= 1 127
imp 1401 3885
= 1502 252
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 436 3891
imp 3892 89
imp 298 3893
imp 3894 89
imp 3886 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
spec 1517 17 1617
spec 3900 5 3901
all 1555
imp 3903 89
spec 1555 1 1617
imp 1586 1290
+ 1523 1
= 3907 252
imp 3908 89
imp 1532 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 417 3914
imp 3915 89
imp 3906 3916
imp 3917 89
imp 1586 3885
+ 3715 5
= 3920 252
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
imp 950 3925
imp 3926 89
imp 417 3927
imp 3928 89
imp 3919 3929
imp 3930 89
imp 3931 1554
imp 3918 3932
imp 1733 1401
+ 3612 1
= 3935 569
imp 3936 89
imp 1340 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
imp 1266 3942
imp 3943 89
imp 3934 3944
imp 3945 89
= 1 252
imp 1733 3947
+ 3735 5
= 3949 569
imp 3950 89
all 3951
imp 3952 89
imp 3953 89
imp 1532 3954
imp 3955 89
imp 1266 3956
imp 3957 89
imp 3948 3958
imp 3959 89
imp 3960 1535
imp 3946 3961
all 3962
= 1553 576
imp 3964 89
imp 950 3965
imp 3966 89
imp 3967 89
all 3968
imp 3969 89
imp 550 3970
imp 3971 89
imp 1552 3972
imp 3973 89
imp 1290 2885
= 1483 576
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
imp 480 3980
imp 3981 89
imp 550 3982
imp 3983 89
imp 3975 3984
imp 3985 89
= 1403 569
imp 3986 3987
imp 3974 3988
all 3989
all 3990
spec 1576 112 1617
spec 3991 17 3992
spec 3963 5 3993
spec 3933 1 3994
mp 1564 3995 1617
mp 1494 3996 1617
mp 1404 3905 3997
intro 3998
mp 3904 1617 3999
intro 4000
gen 4001
mp 3884 3902 4002
intro 4003
dne 4004
intro 4005
gen 4006
gen 4007
gen 4008
mp 1583 3882 4009
intro 4010
imp 1290 89
imp 3931 1557
imp 3918 4013
imp 417 4014
imp 3960 1538
imp 3946 4016
imp 1266 4017
all 4018
imp 3987 89
imp 480 4020
imp 4021 89
imp 3986 4022
imp 3974 4023
imp 550 4024
all 4025
all 4026
spec 1570 112 1617
spec 4027 17 4028
spec 4019 5 4029
spec 4015 1 4030
= 0 17
imp 4032 89
= 2 112
imp 4034 89
all 4035
imp 4036 89
= 0 1
imp 4038 89
imp 4039 302
imp 97 4040
spec 210 0 1617
spec 4041 17 4042
spec 97 17 1617
mp 4037 4043 4044
refl 0
law 4046
subst 191 0 17 1617 4047
mp 1290 1617 4048
intro 4049
mp 4033 4045 4050
mp 550 4031 4051
mp 1564 4052 1617
mp 1494 4053 1617
mp 1404 1617 1617
intro 4055
intro 4056
mp 1406 4054 4057
intro 4058
dne 4059
mp 1404 1617 4060
intro 4061
= 502 1
mp 1482 1617 1617
intro 4064
intro 4065
mp 1493 1617 4066
intro 4067
dne 4068
mp 1290 4069 1617
spec 3 1 1617
= 502 13
= 406 1
* 0 5
spec 49 5 1617
* 1 17
= 406 4076
refl 69
law 4078
subst 4077 17 0 1617 4079
subst 4073 4074 0 4075 4080
refl 1403
law 4082
subst 4072 69 0 4081 4083
subst 4063 2 1 4071 4084
subst 4063 1 112 4070 4085
mp 1404 1617 4086
intro 4087
mp 4012 4062 4088
intro 4089
dne 4090
intro 4091
intro 4092
gen 4093
gen 4094
gen 4095
gen 4096
mp 1577 4011 4097
intro 4098
mp 1561 1617 1617
intro 4100
intro 4101
mp 1563 1617 4102
intro 4103
dne 4104
mp 550 4105 1617
= 169 127
imp 4107 89
all 4108
imp 4109 89
= 502 127
imp 4111 89
imp 4110 4112
imp 4113 89
+ 3715 17
= 4115 252
imp 4116 89
all 4117
imp 4118 89
imp 4119 89
imp 4110 4120
imp 4121 89
imp 1522 4117
imp 4123 89
* 252 127
+ 4125 1
= 4126 569
imp 4127 89
imp 1340 4128
imp 4129 89
= 112 1
= 5 17
imp 4132 89
imp 4131 4133
+ 1523 5
= 4135 252
imp 4136 89
imp 568 4137
imp 4138 89
+ 4125 17
= 4140 569
imp 4141 89
imp 2880 4142
imp 4143 89
= 3833 569
imp 4145 89
imp 1340 4146
imp 4147 89
= 127 5
imp 4149 1541
imp 4150 89
imp 4148 4151
imp 4144 4152
= 619 576
imp 4154 89
all 4155
imp 4156 89
* 569 252
+ 4158 112
= 4159 576
imp 4160 89
imp 4157 4161
imp 4162 89
+ 3803 1
= 4164 576
imp 4165 89
imp 2664 4166
imp 4167 89
= 252 5
imp 4131 89
imp 4169 4170
imp 4171 89
imp 4168 4172
imp 4163 4173
all 4174
= 722 747
imp 4176 89
all 4177
imp 4178 89
* 576 569
+ 4180 17
= 4181 747
imp 4182 89
imp 4179 4183
imp 4184 89
= 2517 747
imp 4186 89
imp 1783 4187
imp 4188 89
= 569 5
imp 4190 1541
imp 4191 89
imp 4189 4192
imp 4185 4193
all 4194
all 4195
= 722 780
imp 4197 89
all 4198
imp 4199 89
* 747 112
+ 4201 17
= 4202 780
imp 4203 89
imp 4200 4204
imp 4205 89
= 2323 780
imp 4207 89
imp 1858 4208
imp 4209 89
imp 4210 1543
imp 4206 4211
all 4212
all 4213
all 4214
= 1524 1860
imp 4216 89
imp 1522 4217
imp 4218 89
= 1534 1860
imp 4220 89
imp 1532 4221
imp 4222 89
imp 4223 1543
imp 4219 4224
all 4225
all 4226
all 4227
all 4228
spec 1550 252 1617
spec 4229 127 4230
spec 4215 112 4231
spec 4196 5 4232
spec 4175 1 4233
spec 4153 17 4234
mp 4139 4235 1617
mp 4124 4236 1617
mp 4132 1617 1617
intro 4238
intro 4239
mp 4134 4237 4240
intro 4241
dne 4242
subst 4130 5 17 4243 1617
intro 4244
mp 1522 1617 1617
mp 4116 4246 1617
intro 4247
mp 4124 4245 4248
mp 1528 1617 4249
intro 4250
gen 4251
mp 4118 1617 4252
intro 4253
dne 4254
intro 4255
mp 4119 1617 1617
intro 4257
intro 4258
mp 4121 1617 4259
intro 4260
dne 4261
mp 4119 4256 4262
intro 4263
mp 4110 1617 1617
intro 4265
intro 4266
mp 4121 1617 4267
intro 4268
dne 4269
mp 4110 4264 4270
intro 4271
= 5 127
imp 1586 4273
imp 417 4122
imp 4275 89
imp 4274 4276
mp 4275 1617 1617
intro 4278
intro 4279
mp 4277 1617 4280
intro 4281
dne 4282
mp 417 4283 1617
mp 4122 4272 4284
intro 4285
mp 1554 1617 1617
intro 4287
intro 4288
mp 1556 1617 4289
intro 4290
dne 4291
mp 1554 4286 4292
intro 4293
mp 950 1617 1617
intro 4295
intro 4296
mp 1556 1617 4297
intro 4298
dne 4299
mp 950 4294 4300
intro 4301
mp 1557 4302 1617
mp 4114 1617 4303
intro 4304
gen 4305
mp 1559 4106 4306
intro 4307
dne 4308
intro 4309
intro 4310
intro 4311
gen 4312
gen 4313
gen 4314
gen 4315
mp 1571 4099 4316
intro 4317
= 252 193
imp 4319 89
all 4320
spec 395 127 1617
= 289 356
imp 4323 89
all 4324
imp 4325 89
= 289 618
imp 4327 89
all 4328
imp 4329 89
imp 2884 302
imp 4330 4331
spec 2398 168 2399
spec 4332 127 4333
imp 97 293
spec 175 0 1617
spec 4335 17 4336
mp 4037 4337 4044
mp 4326 4334 4338
intro 4246
intro 4340
mp 1527 1617 4341
intro 4342
dne 4343
mp 1522 4339 4344
mp 1266 4322 4345
= 127 17
imp 1539 89
imp 4347 4348
imp 4349 89
* 193 127
+ 4351 112
= 4352 569
imp 4353 89
imp 2892 4354
imp 4355 89
* 193 17
+ 4357 5
= 4358 569
imp 4359 89
imp 173 4360
imp 4361 89
= 113 252
imp 4363 89
all 4364
imp 4365 89
= 1285 112
imp 4367 89
all 4368
imp 4369 89
= 8 569
imp 4371 89
all 4372
imp 4373 89
= 252 1
imp 4374 4375
imp 2732 4376
spec 214 127 1617
spec 4377 17 4378
= 722 168
imp 4380 89
all 4381
imp 4382 89
* 6 112
+ 4384 17
= 4385 576
+ 58 127
= 4387 576
imp 4388 421
imp 4386 4389
imp 4383 4390
= 619 356
imp 4392 89
all 4393
imp 4394 89
* 168 5
+ 4396 112
= 4397 747
* 168 1
+ 4399 252
= 4400 747
imp 4401 204
imp 4398 4402
imp 4395 4403
all 4404
= 3556 618
imp 4406 89
all 4407
imp 4408 89
+ 3401 127
= 4410 780
= 644 780
imp 4412 204
imp 4411 4413
imp 4409 4414
all 4415
all 4416
= 626 1860
= 629 1860
imp 4419 204
imp 4418 4420
imp 624 4421
all 4422
all 4423
all 4424
= 626 1306
= 629 1306
imp 4427 204
imp 4426 4428
imp 624 4429
all 4430
all 4431
all 4432
all 4433
spec 638 569 1617
spec 4434 1 4435
spec 4425 5 4436
spec 4417 112 4437
spec 4405 17 4438
spec 4391 127 4439
mp 173 4440 1617
mp 4359 4441 1617
mp 4353 4442 1617
mp 4370 4379 4443
= 3556 168
imp 4445 89
all 4446
imp 4447 89
* 6 252
+ 4449 127
= 4450 576
+ 58 17
= 4452 576
imp 4453 4374
imp 4451 4454
imp 4448 4455
+ 846 1
= 4457 356
imp 4458 89
all 4459
imp 4460 89
+ 4396 252
= 4462 747
+ 4399 112
= 4464 747
imp 4465 204
imp 4463 4466
imp 4461 4467
all 4468
+ 1889 1
= 4470 618
imp 4471 89
all 4472
imp 4473 89
+ 3401 569
= 4475 780
imp 4476 4413
imp 4474 4477
all 4478
all 4479
spec 4425 112 4436
spec 4480 5 4481
spec 4469 127 4482
spec 4456 17 4483
mp 2892 4484 1617
mp 4353 4485 1617
mp 4359 4486 1617
mp 4366 4444 4487
mp 4347 1617 4488
+ 4351 5
= 4352 4490
= 2453 42
imp 4492 4347
= 3206 13
imp 4494 4169
all 4495
spec 46 112 1617
spec 4496 5 4497
spec 4493 4351 4498
= 4450 1
= 576 1
= 4385 4452
refl 127
law 4503
subst 3947 127 17 4488 4504
refl 4358
law 4506
subst 4502 17 127 4505 4507
= 1 4385
subst 4509 4358 569 1617 4507
subst 4501 4358 4490 4508 4510
subst 4500 569 4490 4511 1617
mp 4491 4499 4512
mp 1539 4489 4513
intro 4514
intro 4515
mp 4359 1617 1617
intro 4517
intro 4518
mp 4361 1617 4519
intro 4520
dne 4521
mp 4359 4516 4522
intro 4523
mp 173 1617 1617
intro 4525
intro 4526
mp 4361 1617 4527
intro 4528
dne 4529
mp 173 4524 4530
intro 4531
= 722 5
imp 4533 89
all 4534
imp 4535 89
+ 1113 17
= 4537 576
imp 4538 89
imp 4536 4539
imp 4540 89
subst 4541 252 193 1617 1617
mp 4362 4532 4542
intro 4543
mp 4353 1617 1617
intro 4545
intro 4546
mp 4355 1617 4547
intro 4548
dne 4549
mp 4353 4544 4550
intro 4551
mp 2892 1617 1617
intro 4553
intro 4554
mp 4355 1617 4555
intro 4556
dne 4557
mp 2892 4552 4558
intro 4559
* 1 252
+ 4561 127
= 4562 576
imp 4563 89
imp 3564 4564
imp 4565 89
subst 4566 252 193 1617 1617
mp 4356 4560 4567
mp 4350 1617 4568
intro 4569
gen 4570
mp 4321 4346 4571
intro 4572
dne 4573
intro 4574
intro 4575
gen 4576
gen 4577
gen 4578
gen 4579
gen 4580
gen 4581
mp 1551 4318 4582
intro 4583
= 1403 127
imp 4585 89
imp 480 4586
imp 4587 89
imp 4588 89
all 4589
imp 4590 89
imp 4591 89
all 4592
imp 4593 89
imp 302 4594
spec 1479 5 1617
spec 4595 1 4596
spec 4041 1 4042
spec 97 1 1617
mp 97 4598 4599
subst 191 0 1 1617 4047
mp 191 1617 4601
intro 4602
mp 4039 4600 4603
mp 302 4597 4604
imp 3884 89
imp 3931 89
all 4607
imp 4608 89
spec 4607 1 1617
imp 1557 3931
imp 1538 3960
all 4612
imp 4022 3986
all 4614
all 4615
spec 1498 112 1617
spec 4616 17 4617
spec 4613 5 4618
spec 4611 1 4619
mp 1407 4620 1617
mp 1494 4610 4621
intro 4622
mp 4609 1617 4623
intro 4624
gen 4625
mp 1409 1617 4626
intro 4627
dne 4628
mp 4606 1617 4629
intro 4630
gen 4631
mp 1476 4605 4632
intro 4633
dne 4634
mp 1516 1617 4635
intro 4636
= 5 5
imp 191 4638
+ 59 17
= 4640 17
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 186 4645
imp 4646 89
imp 302 4647
imp 4648 89
imp 4639 4649
imp 4650 89
spec 1514 5 1617
refl 5
law 4653
intro 4654
mp 4639 1617 4655
imp 302 4039
spec 189 0 1617
spec 4657 1 4658
mp 302 4659 1617
= 1 5
refl 1
law 4662
subst 4661 1 0 1617 4663
mp 4038 4660 4664
intro 4665
dne 4666
intro 4667
mp 4648 4656 4668
intro 4669
mp 4651 4652 4670
intro 4671
mp 1516 1617 4672
intro 4673
mp 192 4637 4674
intro 4675
dne 4676
gen 4677
gen 4678
mp 1518 4584 4679
intro 4680
spec 4657 17 4658
= 289 168
imp 4683 89
all 4684
imp 4685 89
imp 186 302
imp 4686 4687
spec 2398 193 2399
spec 4688 17 4689
spec 4335 1 4336
mp 97 4691 4599
mp 293 4690 4692
mp 480 1617 1617
intro 4694
intro 4695
mp 1406 1617 4696
intro 4697
dne 4698
mp 480 4693 4699
mp 550 4682 4700
refl 17
law 4702
subst 1481 17 0 1617 4703
mp 4032 4701 4704
intro 4705
dne 4706
intro 4707
mp 1482 1617 4708
mp 480 1617 4699
spec 1485 5 1617
mp 1406 1617 4057
intro 4712
dne 4713
mp 1404 4711 4714
intro 4715
mp 1487 4710 4716
intro 4717
intro 4718
mp 1491 4709 4719
intro 4720
intro 4721
gen 4722
gen 4723
gen 4724
gen 4725
mp 1499 4681 4726
intro 4727
spec 395 1 1617
mp 302 4729 1617
= 1428 127
imp 4731 89
imp 950 4732
imp 4733 89
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
all 4738
imp 4739 89
imp 3854 89
all 4741
imp 4742 89
subst 1500 5 193 1617 4654
= 7 168
imp 4745 89
all 4746
imp 4747 89
+ 4399 5
= 4749 127
imp 4750 89
all 4751
imp 4752 89
imp 4753 89
imp 4748 4754
imp 4755 89
imp 4756 89
all 4757
spec 373 1 1617
spec 372 17 4759
= 7 618
imp 4761 89
all 4762
imp 4763 89
+ 3401 1
= 4765 252
imp 4766 89
imp 4764 4767
imp 4768 89
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
all 4773
imp 4774 89
= 7 620
imp 4776 89
all 4777
imp 4778 89
+ 625 1
= 4780 569
imp 4781 89
imp 4779 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 4787 89
all 4788
imp 4789 89
spec 4788 1 1617
imp 643 4751
imp 4792 89
spec 4770 5 1617
mp 643 1617 1617
mp 4750 4795 1617
intro 4796
mp 4793 4794 4797
intro 4798
mp 4772 4791 4799
intro 4800
mp 4790 1617 4801
intro 4802
gen 4803
mp 4752 1617 4804
intro 4805
dne 4806
intro 4807
mp 4753 1617 1617
intro 4809
intro 4810
mp 4755 1617 4811
intro 4812
dne 4813
mp 4753 4808 4814
intro 4815
mp 4748 1617 1617
intro 4817
intro 4818
mp 4755 1617 4819
intro 4820
dne 4821
mp 4748 4816 4822
intro 4823
mp 4756 4824 1617
mp 4775 1617 4825
intro 4826
gen 4827
mp 4758 4760 4828
intro 4829
dne 4830
subst 4743 193 5 4744 4831
mp 4740 1617 4832
intro 4833
gen 4834
mp 196 4730 4835
intro 4836
dne 4837
intro 4838
gen 4839
gen 4840
mp 1480 4728 4841
intro 4842
imp 236 830
all 4844
all 4845
imp 4846 276
imp 4847 89
imp 4848 89
imp 232 4849
imp 4850 89
imp 4851 89
all 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 1295 1401
s 1861
+ 4859 1
= 4860 258
imp 4861 89
all 4862
imp 4863 89
+ 263 1861
= 127 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
imp 251 4872
imp 740 4873
all 4874
all 4875
imp 4876 834
imp 4877 89
imp 4878 89
imp 232 4879
imp 4880 89
imp 4881 89
all 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
= 1285 992
imp 4888 89
all 4889
imp 4890 89
imp 4891 89
imp 1532 4892
imp 4893 89
imp 4894 89
imp 4887 4895
imp 4896 89
imp 4897 89
imp 2594 4898
imp 4899 89
imp 4900 89
all 4901
imp 4902 89
imp 4903 89
all 4904
imp 4905 89
imp 901 4906
imp 1304 4907
imp 4908 89
imp 2593 4909
imp 4910 89
imp 4911 89
imp 4858 4912
imp 4913 89
imp 236 1082
all 4915
all 4916
imp 4917 1023
imp 4918 89
imp 4919 89
imp 232 4920
imp 4921 89
imp 4922 89
all 4923
imp 4924 89
imp 4925 89
all 4926
imp 4927 89
imp 480 298
imp 4928 4929
imp 4914 4930
imp 1304 4931
imp 1305 2795
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 1300 4940
imp 1747 4941
imp 4942 89
imp 1291 4943
imp 4944 89
imp 4945 89
imp 2701 4946
imp 4947 89
imp 1532 797
imp 4887 4949
imp 4948 4950
imp 1747 4951
all 4952
all 4953
= 1341 917
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 1340 4959
imp 4960 89
imp 4961 89
imp 1779 4962
imp 4963 89
imp 4964 89
imp 1305 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
imp 1304 4973
imp 1743 4974
imp 4975 89
imp 1296 4976
imp 4977 89
imp 4978 89
imp 2938 4979
imp 4980 89
imp 1336 1460
imp 4981 4982
imp 1743 4983
all 4984
all 4985
all 4986
spec 1467 17 1617
spec 4987 5 4988
spec 4954 1 4989
spec 1464 0 4990
spec 4932 51 4991
mp 901 4992 1617
mp 977 4993 1617
spec 287 17 1617
mp 4857 4994 4995
mp 905 4996 1617
intro 4997
intro 4998
intro 4999
gen 5000
gen 5001
gen 5002
mp 1474 4843 5003
intro 5004
imp 117 89
imp 692 89
imp 5007 950
spec 616 17 1617
spec 5008 5 5009
spec 181 1 1617
imp 1647 186
imp 568 5012
= 722 17
imp 5014 89
all 5015
imp 5016 89
imp 108 4536
imp 5017 5018
all 5019
spec 125 193 1617
spec 5020 112 5021
spec 5013 1 5022
mp 950 5023 1617
imp 1066 4873
all 5025
all 5026
imp 5027 1101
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
imp 5038 1647
imp 132 5039
imp 2811 5040
imp 1747 5041
imp 1336 2732
imp 2933 5043
imp 1811 5044
imp 1743 5045
all 5046
imp 1305 1872
imp 5048 89
imp 5049 89
all 5050
imp 5051 89
imp 5052 89
all 5053
imp 5054 89
imp 1743 5055
imp 1822 5056
imp 5057 89
imp 2938 5058
imp 5059 89
imp 5060 89
imp 2622 5061
imp 5062 89
imp 1688 1928
imp 117 5064
imp 5063 5065
imp 1822 5066
all 5067
all 5068
= 1341 1307
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
imp 1340 5074
imp 5075 89
imp 5076 89
imp 1979 5077
imp 5078 89
imp 5079 89
imp 1305 5080
imp 5081 89
imp 5082 89
all 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 1304 5088
imp 1947 5089
imp 5090 89
imp 1296 5091
imp 5092 89
imp 5093 89
imp 2029 5094
imp 5095 89
imp 1779 692
imp 117 5097
imp 5096 5098
imp 1947 5099
all 5100
all 5101
all 5102
spec 1458 127 1617
spec 5103 112 5104
spec 5069 17 5105
spec 5047 5 5106
spec 5042 1 5107
mp 1300 5108 1617
mp 1368 5109 1617
mp 117 5110 1617
mp 946 5111 1617
mp 692 5024 5112
mp 180 5011 5113
intro 5114
mp 5006 5010 5115
intro 5116
intro 5117
intro 5118
intro 5119
gen 5120
gen 5121
gen 5122
gen 5123
gen 5124
mp 1468 5005 5125
intro 5126
imp 1295 89
imp 1289 191
imp 916 2795
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 1300 5137
imp 1747 5138
imp 5139 89
imp 5129 5140
imp 5141 89
imp 5142 89
imp 2813 5143
imp 5144 89
imp 5145 5137
imp 1300 5146
imp 1747 5147
= 128 917
imp 5149 89
all 5150
imp 5151 89
imp 5152 89
imp 950 5153
imp 5154 89
imp 5155 89
imp 1779 5156
imp 5157 89
imp 5158 89
imp 916 5159
imp 5160 89
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
all 5165
imp 5166 89
imp 905 5167
imp 1743 5168
imp 5169 89
imp 915 5170
imp 5171 89
imp 5172 89
imp 2812 5173
imp 5174 89
imp 5175 5167
imp 905 5176
imp 1743 5177
all 5178
spec 982 127 1617
spec 5179 112 5180
spec 5148 17 5181
mp 1300 5182 1617
imp 1647 89
imp 5184 1532
spec 616 112 1617
spec 5185 51 5186
mp 5128 5187 1617
mp 1304 5183 5188
mp 1368 5189 1617
= 1341 112
imp 5191 89
all 5192
imp 5193 89
+ 815 1
= 5195 112
imp 5196 89
all 5197
imp 5198 89
* 17 747
= 1728 5200
imp 5201 89
all 5202
imp 5203 89
+ 5200 1
= 5205 5
imp 5206 89
all 5207
imp 5208 89
imp 5209 1928
imp 5204 5210
spec 2291 1936 2293
spec 5211 17 5212
mp 1345 5213 1617
imp 1205 1322
all 5215
all 5216
= 3556 1210
imp 5218 89
all 5219
imp 5220 89
+ 1215 252
= 17 5222
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
imp 5221 5227
imp 5228 89
imp 5229 89
imp 5217 5230
imp 5231 89
imp 5232 89
imp 232 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
* 127 1860
s 5242
+ 5243 1
= 5244 1899
imp 5245 89
all 5246
imp 5247 89
+ 1904 5242
= 17 5249
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
imp 5248 5254
imp 5255 89
imp 5256 89
imp 1896 5257
imp 5258 89
imp 5259 89
imp 232 5260
imp 5261 89
imp 5262 89
all 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
= 169 780
imp 5269 89
all 5270
imp 5271 89
imp 5272 1674
all 5273
all 5274
* 1889 5
s 5276
= 722 5277
imp 5278 89
all 5279
imp 5280 89
* 1 5277
+ 5282 112
= 17 5283
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
imp 5281 5288
imp 5289 89
imp 5290 89
imp 5275 5291
imp 5292 89
imp 5293 89
imp 232 5294
imp 5295 89
imp 5296 89
all 5297
imp 5298 89
imp 5299 89
all 5300
imp 5301 89
imp 5302 5209
imp 5268 5303
imp 1522 5304
imp 2317 5305
= 619 569
imp 5307 89
all 5308
imp 5309 89
= 169 3247
imp 5311 89
all 5312
imp 5313 89
imp 5314 1765
all 5315
all 5316
s 846
* 5318 5
s 5319
= 619 5320
imp 5321 89
all 5322
imp 5323 89
* 1 5320
+ 5325 127
= 17 5326
imp 5327 89
all 5328
imp 5329 89
imp 5330 89
imp 5324 5331
imp 5332 89
imp 5333 89
imp 5317 5334
imp 5335 89
imp 5336 89
imp 232 5337
imp 5338 89
imp 5339 89
all 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 3243 1765
all 5346
all 5347
= 722 3249
imp 5349 89
all 5350
imp 5351 89
+ 3254 112
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 5348 5361
imp 5362 89
imp 5363 89
imp 232 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 108
imp 5345 5373
imp 5310 5374
imp 2345 5375
all 5376
= 3556 112
imp 5378 89
all 5379
imp 5380 89
= 169 3286
imp 5382 89
all 5383
imp 5384 89
imp 5385 1840
all 5386
all 5387
s 1889
* 5389 5
s 5390
= 619 5391
imp 5392 89
all 5393
imp 5394 89
* 1 5391
+ 5396 127
= 17 5397
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 5395 5402
imp 5403 89
imp 5404 89
imp 5388 5405
imp 5406 89
imp 5407 89
imp 232 5408
imp 5409 89
imp 5410 89
all 5411
imp 5412 89
imp 5413 89
all 5414
imp 5415 89
imp 1066 1840
all 5417
all 5418
imp 5419 1101
imp 5420 89
imp 5421 89
imp 232 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
imp 5430 108
imp 5416 5431
imp 5381 5432
imp 3083 5433
all 5434
all 5435
imp 1205 1965
all 5437
all 5438
imp 5439 1224
imp 5440 89
imp 5441 89
imp 232 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 1066 1965
all 5451
all 5452
imp 5453 1101
imp 5454 89
imp 5455 89
imp 232 5456
imp 5457 89
imp 5458 89
all 5459
imp 5460 89
imp 5461 89
all 5462
imp 5463 89
imp 5464 108
imp 5450 5465
imp 132 5466
imp 3112 5467
all 5468
all 5469
all 5470
spec 1274 569 1617
spec 5471 6 5472
spec 5436 112 5473
spec 5377 1936 5474
spec 5306 17 5475
mp 2300 5476 2404
= 1 168
refl 6
law 5479
subst 5478 6 127 1617 5480
subst 1651 127 6 5481 1617
mp 4110 5477 5482
mp 1727 5483 2261
mp 5241 5484 1617
mp 5199 5214 5485
intro 5486
mp 1345 1617 1617
intro 5488
intro 5489
mp 1347 1617 5490
intro 5491
dne 5492
mp 1345 5487 5493
intro 5494
mp 1340 1617 1617
intro 5496
intro 5497
mp 1347 1617 5498
intro 5499
dne 5500
mp 1340 5495 5501
intro 5502
mp 1348 1617 1617
intro 5504
intro 5505
mp 1350 1617 5506
intro 5507
dne 5508
mp 1348 5503 5509
intro 5510
mp 1336 1617 1617
intro 5512
intro 5513
mp 1350 1617 5514
intro 5515
dne 5516
mp 1336 5511 5517
intro 5518
mp 1351 1617 1617
intro 5520
intro 5521
mp 1353 1617 5522
intro 5523
dne 5524
mp 1351 5519 5525
intro 5526
mp 1305 1617 1617
intro 5528
intro 5529
mp 1353 1617 5530
intro 5531
dne 5532
mp 1305 5527 5533
intro 5534
mp 1354 5535 1617
mp 5194 1617 5536
intro 5537
gen 5538
mp 1356 1617 5539
intro 5540
dne 5541
mp 2933 1617 5542
intro 5543
gen 5544
mp 1359 5190 5545
intro 5546
dne 5547
mp 692 1617 5548
intro 5549
imp 302 1647
imp 1289 5551
= 1341 17
imp 5553 89
all 5554
imp 5555 89
imp 108 2732
imp 5556 5557
all 5558
spec 125 112 1617
spec 5559 51 5560
spec 5552 1 5561
mp 1295 5562 1617
imp 5038 302
imp 1336 302
all 5565
spec 1261 127 1617
spec 2395 127 2400
mp 2389 5568 2402
mp 1300 5569 1617
mp 1266 5567 5570
spec 5566 5 5571
spec 5564 1 5572
mp 946 5573 1617
mp 302 5563 5574
mp 692 1617 5575
intro 5576
mp 5128 5550 5577
intro 5578
dne 5579
intro 5580
intro 5581
intro 5582
intro 5583
gen 5584
gen 5585
gen 5586
gen 5587
gen 5588
mp 1459 5127 5589
intro 5590
+ 1584 1
+ 148 112
= 5592 5593
imp 5594 89
all 5595
imp 5596 89
+ 532 1
+ 146 5
= 5598 5599
imp 5600 89
all 5601
imp 5602 89
= 1285 146
imp 5604 89
all 5605
imp 5606 89
imp 5603 5607
+ 569 5
+ 5609 1
= 5610 18
imp 5611 89
all 5612
imp 5613 89
imp 5614 5556
all 5615
spec 166 112 1617
spec 5616 70 5617
spec 5608 17 5618
= 169 5593
imp 5620 89
all 5621
imp 5622 89
= 5592 168
imp 5624 89
all 5625
imp 5626 89
= 3573 356
imp 5628 89
all 5629
imp 5630 89
= 3573 5
imp 5632 89
all 5633
imp 5634 89
imp 4536 5635
imp 5631 5636
+ 70 17
= 3587 17
imp 5639 89
all 5640
imp 5641 89
imp 108 3591
imp 5642 5643
all 5644
spec 125 1425 1617
spec 5645 6 5646
spec 5637 5638 5647
= 1425 6
= 1584 1
imp 5650 5635
spec 110 1425 1617
spec 5651 6 5652
subst 5478 6 1425 1617 5480
mp 5649 5653 5654
mp 5627 5648 5655
* 112 6
+ 5657 1
= 5658 5593
imp 5659 89
all 5660
imp 5661 89
= 169 5657
imp 5663 89
all 5664
imp 5665 89
* 127 168
= 722 5667
imp 5668 89
all 5669
imp 5670 89
+ 5667 1
= 5672 5
imp 5673 89
all 5674
imp 5675 89
imp 5676 4536
imp 5671 5677
= 619 17
imp 5679 89
all 5680
imp 5681 89
imp 108 2884
imp 5682 5683
all 5684
* 17 193
spec 125 6 1617
spec 5685 5686 5687
spec 5678 5638 5688
imp 1586 191
= 1534 112
imp 5691 89
imp 1532 5692
imp 5693 89
imp 5694 89
all 5695
imp 5696 89
imp 417 5697
imp 5698 89
imp 5690 5699
imp 5700 89
imp 5701 3543
imp 417 5702
imp 298 4591
imp 5704 89
imp 1402 5705
imp 5706 89
= 619 1415
imp 5708 89
all 5709
imp 5710 89
imp 5707 5711
imp 298 5712
all 5713
spec 1423 5 1617
spec 5714 17 5715
spec 5703 1 5716
mp 550 5717 1617
mp 1439 5718 1617
mp 5666 5689 5719
= 5686 5638
= 5657 1
imp 5722 5676
spec 110 5686 1617
spec 5723 5638 5724
+ 4076 17
= 1 5593
+ 1 112
= 5593 5728
= 311 1113
spec 66 17 1617
spec 5730 1 5731
refl 5638
law 5733
subst 5729 70 4076 5732 5734
subst 5727 5638 5726 5735 5734
* 17 289
* 112 3702
= 5738 1
+ 17 4076
= 113 5728
spec 15 17 1617
spec 5741 4076 5742
* 17 51
+ 5744 70
+ 3707 148
= 5746 1
+ 17 70
+ 112 148
= 5749 113
refl 5748
law 5751
subst 5750 70 4076 5732 5752
+ 1 148
= 5746 5754
spec 53 17 1617
refl 5745
law 5757
subst 5755 5744 17 5756 5758
subst 5747 5748 5740 5753 5759
= 3701 3708
* 127 8
+ 1533 3715
= 5762 5763
all 5764
spec 74 17 1617
spec 5765 51 5766
spec 5761 1 5767
subst 5739 5745 5740 5760 5768
subst 5739 5740 5726 5743 5769
= 5657 311
refl 5686
law 5772
subst 5771 193 289 1638 5773
subst 5722 5737 5726 5770 5774
subst 5722 5726 5638 5736 5775
mp 5721 5725 5776
mp 5662 5720 5777
mp 5623 5656 5778
mp 5597 5619 5779
intro 5780
intro 5781
intro 5782
gen 5783
gen 5784
gen 5785
gen 5786
mp 1450 5591 5787
intro 5788
mp 1411 1617 1617
intro 5790
intro 5791
mp 1413 1617 5792
intro 5793
dne 5794
mp 298 5795 1617
* 112 168
= 619 5797
imp 5798 89
all 5799
imp 5800 89
+ 5 406
s 5802
+ 5803 1
= 5804 5797
imp 5805 89
all 5806
imp 5807 89
= 619 5803
imp 5809 89
all 5810
imp 5811 89
+ 17 1523
s 5813
= 3556 5814
imp 5815 89
all 5816
imp 5817 89
+ 5814 1
= 5819 5
imp 5820 89
all 5821
imp 5822 89
imp 5823 3564
imp 5818 5824
= 4457 17
imp 5826 89
all 5827
imp 5828 89
= 4457 5
imp 5830 89
all 5831
imp 5832 89
imp 108 5833
imp 5829 5834
all 5835
+ 1 69
s 5837
spec 125 356 1617
spec 5836 5838 5839
spec 5825 1415 5840
= 356 5838
imp 2406 3564
spec 110 356 1617
spec 5843 5838 5844
= 618 193
* 5 17
+ 1 5847
= 1 5802
= 5802 8
spec 5730 5 5731
refl 5837
law 5852
subst 5850 69 5847 5851 5853
subst 5849 5837 5848 5854 5853
+ 5847 1
* 17 112
+ 5857 1
+ 1 5857
= 5858 5859
spec 15 5847 1617
spec 5860 1 5861
subst 4072 69 5847 5851 4083
subst 4063 5856 5848 5862 5863
subst 4063 5848 5837 5855 5864
= 1 502
subst 5866 1403 112 1617 4083
subst 1612 1403 5837 5865 5867
refl 356
law 5869
subst 5846 112 5837 5868 5870
mp 5842 5845 5871
mp 5812 5841 5872
+ 112 406
+ 5874 1
= 5875 5797
imp 5876 89
all 5877
imp 5878 89
= 5804 5874
imp 5880 89
all 5881
imp 5882 89
+ 127 1523
= 5819 5884
imp 5885 89
all 5886
imp 5887 89
+ 5884 1
= 5889 5
imp 5890 89
all 5891
imp 5892 89
imp 5893 5823
imp 5888 5894
+ 112 4125
s 5896
+ 5897 1
= 5898 17
imp 5899 89
all 5900
imp 5901 89
= 5898 5
imp 5903 89
all 5904
imp 5905 89
imp 108 5906
imp 5902 5907
all 5908
+ 17 69
spec 125 5838 1617
spec 5909 5910 5911
spec 5895 1415 5912
= 1553 406
imp 5914 89
all 5915
imp 5916 89
= 3907 5
imp 5918 89
all 5919
imp 5920 89
+ 127 5
= 5819 5922
imp 5923 89
all 5924
imp 5925 89
imp 5921 5926
imp 4110 5927
s 1425
+ 5929 1
= 5930 532
imp 5931 89
all 5932
imp 5933 89
imp 108 5934
imp 1522 5935
all 5936
spec 1399 1 1617
spec 1398 17 5938
spec 5937 69 5939
spec 5928 69 5940
mp 480 5941 1617
spec 92 69 1617
mp 5917 5942 5943
mp 5883 5913 5944
= 5910 1415
= 5874 1
imp 5947 5893
spec 110 5910 1617
spec 5948 1415 5949
+ 5847 17
= 1 5797
= 5797 1
* 17 3702
+ 51 17
* 112 5955
= 5956 1
+ 17 5847
spec 5741 5847 5742
+ 5744 69
+ 3707 406
= 5961 1
= 5874 113
refl 5910
law 5964
subst 5963 69 5847 5851 5965
+ 1 406
= 5961 5967
refl 5960
law 5969
subst 5968 5744 17 5756 5970
subst 5962 5910 5958 5966 5971
spec 5761 5 5767
subst 5957 5960 5958 5972 5973
subst 5957 5958 5951 5959 5974
= 5797 311
= 168 1
= 25 42
spec 15 5 1617
spec 5978 51 5979
+ 17 51
= 1 5981
= 5981 1
+ 17 0
s 5984
= 5985 193
add0 5
law 5987
refl 1627
law 5989
subst 5986 1626 5 5988 5990
addS 5 0
law 5992
subst 5983 1627 6 5991 5993
refl 1615
law 5995
subst 5982 1615 6 5994 5996
subst 5977 1615 3702 5980 5997
refl 1415
law 5999
subst 5976 6 3702 5998 6000
subst 5953 5954 5951 5975 6001
subst 5952 1415 5951 6002 6000
subst 5947 5958 5951 5959 5966
subst 5947 5951 1415 6003 6004
mp 5946 5950 6005
mp 5879 5945 6006
mp 5808 5873 6007
intro 6008
mp 1404 6009 4714
intro 6010
mp 480 6011 4699
intro 6012
mp 1407 6013 1617
mp 5801 1617 6014
intro 6015
gen 6016
mp 1409 5796 6017
intro 6018
dne 6019
intro 6020
intro 6021
gen 6022
gen 6023
gen 6024
mp 1424 5789 6025
intro 6026
+ 618 17
+ 6028 1
= 6029 135
imp 6030 89
all 6031
imp 6032 89
= 1390 6028
imp 6034 89
all 6035
imp 6036 89
+ 252 112
s 6038
+ 6039 1
+ 620 112
= 6040 6041
imp 6042 89
all 6043
imp 6044 89
+ 6041 1
= 6046 5
imp 6047 89
all 6048
imp 6049 89
= 6040 5
imp 6051 89
all 6052
imp 6053 89
imp 6050 6054
imp 6045 6055
+ 1167 1
= 6057 17
imp 6058 89
all 6059
imp 6060 89
= 6057 5
imp 6062 89
all 6063
imp 6064 89
imp 108 6065
imp 6061 6066
all 6067
+ 356 5
s 135
spec 125 6070 1617
spec 6068 6069 6071
spec 6056 25 6072
= 6070 6069
= 1389 1
imp 6075 6054
spec 110 6070 1617
spec 6076 6069 6077
= 1 6028
s 128
= 619 6080
spec 11 112 1617
spec 6081 5 6082
refl 6069
law 6084
subst 6079 6069 6070 6083 6085
mp 6074 6078 6086
mp 6037 6073 6087
= 3556 127
imp 6089 89
all 6090
imp 6091 89
= 6046 5922
imp 6093 89
all 6094
imp 6095 89
imp 121 6096
imp 6092 6097
= 4457 252
imp 6099 89
all 6100
imp 6101 89
+ 846 17
+ 6103 1
= 6104 532
imp 6105 89
all 6106
imp 6107 89
imp 108 6108
imp 6102 6109
all 6110
= 4470 112
imp 6112 89
all 6113
imp 6114 89
+ 1889 17
+ 6116 1
= 6117 135
imp 6118 89
all 6119
imp 6120 89
imp 108 6121
imp 6115 6122
all 6123
all 6124
spec 144 356 1617
spec 6125 17 6126
spec 6111 5 6127
spec 6098 1 6128
mp 1388 6129 1617
mp 108 6130 1617
mp 6033 6088 6131
intro 6132
intro 6133
gen 6134
gen 6135
gen 6136
gen 6137
mp 1400 6027 6138
intro 6139
imp 797 89
imp 4536 89
imp 6142 337
spec 896 5 1617
spec 6143 17 6144
= 722 127
imp 6146 89
all 6147
imp 6148 89
imp 5038 1532
imp 6149 6150
imp 2811 6151
imp 1336 1340
imp 568 6153
imp 1811 6154
all 6155
imp 1688 2664
imp 797 6157
imp 5063 6158
all 6159
all 6160
imp 1779 950
imp 797 6162
imp 5096 6163
all 6164
all 6165
all 6166
spec 1375 127 1617
spec 6167 112 6168
spec 6161 17 6169
spec 6156 5 6170
spec 6152 1 6171
mp 1368 6172 1617
mp 797 6173 1617
mp 946 6174 1617
mp 950 5023 6175
mp 692 6176 1617
mp 180 5011 6177
intro 6178
mp 6141 6145 6179
intro 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 1384 6140 6188
intro 6189
imp 1289 89
= 722 6
imp 6192 89
all 6193
imp 6194 89
= 619 168
imp 6196 89
all 6197
imp 6198 89
imp 186 2884
imp 6199 6200
spec 3567 193 3569
spec 6201 252 6202
spec 2893 1 2894
= 4457 5277
imp 6205 89
all 6206
imp 6207 89
+ 5282 569
= 17 6209
imp 6210 89
all 6211
imp 6212 89
imp 6213 89
imp 6208 6214
imp 6215 89
imp 6216 89
imp 5275 6217
imp 6218 89
imp 6219 89
imp 232 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 2654
imp 4370 6229
imp 2317 6230
= 1341 127
imp 6232 89
all 6233
imp 6234 89
= 619 3249
imp 6236 89
all 6237
imp 6238 89
+ 3254 127
= 17 6240
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 6239 6245
imp 6246 89
imp 6247 89
imp 5348 6248
imp 6249 89
imp 6250 89
imp 232 6251
imp 6252 89
imp 6253 89
all 6254
imp 6255 89
imp 6256 89
all 6257
imp 6258 89
imp 1205 1765
all 6260
all 6261
= 722 1210
imp 6263 89
all 6264
imp 6265 89
+ 1215 112
= 17 6267
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
imp 6266 6272
imp 6273 89
imp 6274 89
imp 6262 6275
imp 6276 89
imp 6277 89
imp 232 6278
imp 6279 89
imp 6280 89
all 6281
imp 6282 89
imp 6283 89
all 6284
imp 6285 89
imp 6286 108
imp 6259 6287
imp 6235 6288
imp 2345 6289
all 6290
imp 3282 1840
all 6292
all 6293
= 619 3288
imp 6295 89
all 6296
imp 6297 89
+ 3293 127
= 17 6299
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6298 6304
imp 6305 89
imp 6306 89
imp 6294 6307
imp 6308 89
imp 6309 89
imp 232 6310
imp 6311 89
imp 6312 89
all 6313
imp 6314 89
imp 6315 89
all 6316
imp 6317 89
imp 6318 5431
imp 3814 6319
imp 3083 6320
all 6321
all 6322
spec 5471 112 5472
spec 6323 5 6324
spec 6291 17 6325
spec 6231 1 6326
mp 2300 6327 2404
= 3556 6
imp 6329 89
all 6330
imp 6331 89
imp 6332 1647
spec 325 112 1617
spec 6333 5 6334
subst 3564 127 6 5481 1617
mp 6199 6335 6336
mp 2695 6328 6337
mp 5241 6338 1617
mp 1336 6339 1617
mp 121 6204 6340
mp 6195 6203 6341
mp 1340 6342 1617
intro 6343
mp 1345 6344 5493
intro 6345
mp 1340 6346 5501
intro 6347
mp 1348 6348 5509
intro 6349
mp 1336 6350 5517
intro 6351
mp 1351 6352 5525
intro 6353
mp 1305 6354 5533
intro 6355
mp 1354 6356 1617
mp 2880 1617 6357
intro 6358
gen 6359
mp 1356 1617 6360
intro 6361
dne 6362
mp 568 1617 6363
intro 6364
gen 6365
mp 1359 5190 6366
intro 6367
dne 6368
intro 6369
imp 2732 89
imp 6371 1340
spec 616 127 1617
spec 6372 51 6373
mp 6191 6374 1617
mp 1300 6370 6375
mp 950 1617 6376
intro 6377
= 169 17
imp 6379 89
all 6380
imp 6381 89
spec 181 5 1617
imp 692 4536
imp 6149 6384
spec 5685 17 5687
spec 6385 5 6386
mp 797 6387 1617
imp 5145 191
imp 1289 6389
imp 5175 191
imp 914 6391
all 6392
spec 1279 127 1617
spec 6393 112 6394
spec 6390 17 6395
mp 1295 6396 1617
mp 1368 6397 1617
subst 1481 17 0 6398 4703
spec 97 5 1617
subst 337 0 17 6399 6400
mp 117 6388 6401
mp 6382 6383 6402
intro 6403
dne 6404
mp 950 1617 6405
intro 6406
mp 5128 6378 6407
intro 6408
dne 6409
mp 950 1617 6410
intro 6411
imp 1738 6389
imp 1732 6391
all 6414
spec 1283 127 1617
spec 6415 112 6416
spec 6413 17 6417
mp 1289 6418 1617
mp 1368 6419 1617
subst 1481 17 0 6420 4703
subst 337 0 17 6421 6400
mp 117 6388 6422
mp 6382 6383 6423
intro 6424
dne 6425
mp 950 1617 6426
intro 6427
mp 6191 6412 6428
intro 6429
dne 6430
intro 6431
intro 6432
intro 6433
gen 6434
gen 6435
gen 6436
gen 6437
gen 6438
mp 1376 6190 6439
intro 6440
mp 910 1617 1617
intro 6442
intro 6443
mp 976 1617 6444
intro 6445
dne 6446
mp 909 6447 1617
intro 6448
intro 6449
gen 6450
gen 6451
gen 6452
mp 1284 6441 6453
intro 6454
mp 974 1617 1617
intro 6456
intro 6457
mp 976 1617 6458
intro 6459
dne 6460
mp 915 1617 1617
intro 6462
intro 6463
mp 973 6461 6464
intro 6465
dne 6466
mp 914 6467 1617
intro 6468
intro 6469
gen 6470
gen 6471
gen 6472
mp 1280 6455 6473
intro 6474
= 311 5
imp 6476 89
all 6477
imp 6478 89
imp 192 121
imp 6479 6480
spec 990 5 1617
spec 6481 1 6482
= 1285 127
imp 6484 89
all 6485
imp 6486 89
imp 5272 4873
all 6488
all 6489
= 3556 5277
imp 6491 89
all 6492
imp 6493 89
+ 5282 252
= 17 6495
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
imp 6494 6500
imp 6501 89
imp 6502 89
imp 6490 6503
imp 6504 89
imp 6505 89
imp 232 6506
imp 6507 89
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
all 6512
imp 6513 89
imp 1205 4873
all 6515
all 6516
imp 6517 6275
imp 6518 89
imp 6519 89
imp 232 6520
imp 6521 89
imp 6522 89
all 6523
imp 6524 89
imp 6525 89
all 6526
imp 6527 89
imp 6528 6479
imp 6514 6529
imp 6487 6530
= 1341 252
imp 6532 89
all 6533
imp 6534 89
imp 3243 1322
all 6536
all 6537
imp 6538 6248
imp 6539 89
imp 6540 89
imp 232 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6546 89
all 6547
imp 6548 89
imp 5272 1322
all 6550
all 6551
imp 6552 5291
imp 6553 89
imp 6554 89
imp 232 6555
imp 6556 89
imp 6557 89
all 6558
imp 6559 89
imp 6560 89
all 6561
imp 6562 89
imp 6563 987
imp 6549 6564
imp 6535 6565
all 6566
imp 3282 1674
all 6568
all 6569
imp 6570 6307
imp 6571 89
imp 6572 89
imp 232 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
imp 2197 987
imp 6581 6582
imp 3814 6583
all 6584
all 6585
imp 6262 1224
imp 6587 89
imp 6588 89
imp 232 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 2909 987
imp 6597 6598
imp 132 6599
all 6600
all 6601
all 6602
spec 1256 127 1617
spec 6603 112 6604
spec 6586 17 6605
spec 6567 5 6606
spec 6531 1 6607
mp 132 6608 1617
mp 1235 6609 1617
mp 1249 6610 1617
mp 987 6483 6611
imp 6528 302
mp 1266 5567 1617
spec 5566 17 6614
spec 6613 1 6615
mp 1249 6616 1617
mp 302 4659 6617
mp 4038 6618 4664
intro 6619
mp 192 6612 6620
intro 6621
intro 6622
intro 6623
intro 6624
gen 6625
gen 6626
gen 6627
gen 6628
gen 6629
mp 1275 6475 6630
intro 6631
imp 1062 302
all 6633
imp 1259 6634
all 6635
imp 1034 302
all 6637
ind 1259
imp 4846 1023
imp 6640 89
imp 6641 89
imp 232 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 1035
spec 1037 5 1617
spec 6651 1 6652
mp 1034 6653 1617
subst 4661 1 51 6654 4663
spec 92 51 1617
subst 302 51 1 6655 6656
intro 6657
gen 6658
mp 6638 6639 6659
imp 1893 1082
all 6661
all 6662
imp 6663 1913
imp 6664 89
imp 6665 89
imp 232 6666
imp 6667 89
imp 6668 89
all 6669
imp 6670 89
imp 6671 89
all 6672
imp 6673 89
imp 1208 6275
imp 6675 89
imp 6676 89
imp 232 6677
imp 6678 89
imp 6679 89
all 6680
imp 6681 89
imp 6682 89
all 6683
imp 6684 89
= 5 3716
imp 6686 89
imp 6685 6687
imp 6688 89
imp 6689 89
all 6690
imp 6691 89
imp 6674 6692
imp 850 932
all 6694
all 6695
imp 6696 1051
imp 6697 89
imp 6698 89
imp 232 6699
imp 6700 89
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
all 6705
imp 6706 89
= 5 4561
imp 6708 89
imp 5038 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6707 6714
all 6715
spec 1123 17 1617
spec 6716 5 6717
spec 6693 1 6718
mp 1062 6719 1617
mp 1114 1617 1617
intro 6721
intro 6722
mp 1116 1617 6723
intro 6724
dne 6725
subst 1500 5 1113 6726 4654
spec 309 1 1617
spec 308 112 6728
imp 6685 302
spec 6730 1 1617
mp 1112 1617 1617
intro 6732
intro 6733
mp 1116 1617 6734
intro 6735
dne 6736
mp 1112 6731 6737
mp 302 6729 6738
mp 417 6739 1617
subst 302 1113 5 6727 6740
mp 298 1617 6741
intro 6742
gen 6743
mp 1119 6720 6744
intro 6745
dne 6746
intro 6747
gen 6748
intro 6749
gen 6750
mp 6636 6660 6751
intro 6752
gen 6753
mp 1262 6632 6754
intro 6755
= 3715 112
imp 6757 89
all 6758
imp 6759 89
= 3735 5
imp 6761 89
all 6762
imp 6763 89
imp 6552 6503
imp 6765 89
imp 6766 89
imp 232 6767
imp 6768 89
imp 6769 89
all 6770
imp 6771 89
imp 6772 89
all 6773
imp 6774 89
s 3657
+ 6776 1
= 6777 5277
imp 6778 89
all 6779
imp 6780 89
+ 5282 3657
= 17 6782
imp 6783 89
all 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 6552 6790
imp 6791 89
imp 6792 89
imp 232 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
* 576 127
s 6802
+ 6803 1
= 6804 3249
imp 6805 89
all 6806
imp 6807 89
+ 3254 6802
= 17 6809
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
imp 6808 6814
imp 6815 89
imp 6816 89
imp 3246 6817
imp 6818 89
imp 6819 89
imp 232 6820
imp 6821 89
imp 6822 89
all 6823
imp 6824 89
imp 6825 89
all 6826
imp 6827 89
imp 3246 5361
imp 6829 89
imp 6830 89
imp 232 6831
imp 6832 89
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
all 6837
imp 6838 89
= 1533 1
imp 6839 6840
imp 6828 6841
imp 3285 6307
imp 6843 89
imp 6844 89
imp 232 6845
imp 6846 89
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
all 6851
imp 6852 89
imp 3313 104
imp 6853 6854
all 6855
imp 5419 1137
imp 6857 89
imp 6858 89
imp 232 6859
imp 6860 89
imp 6861 89
all 6862
imp 6863 89
imp 6864 89
all 6865
imp 6866 89
imp 5430 104
imp 6867 6868
all 6869
all 6870
spec 1153 569 1617
spec 6871 127 6872
spec 6856 311 6873
spec 6842 17 6874
imp 568 1674
all 6876
all 6877
= 6804 3402
imp 6879 89
all 6880
imp 6881 89
+ 3407 6802
= 17 6883
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
imp 6882 6888
imp 6889 89
imp 6890 89
imp 6878 6891
imp 6892 89
imp 6893 89
imp 232 6894
imp 6895 89
imp 6896 89
all 6897
imp 6898 89
imp 6899 89
all 6900
imp 6901 89
+ 1306 576
= 169 6903
imp 6904 89
all 6905
imp 6906 89
imp 6907 1674
all 6908
all 6909
s 2263
+ 6911 1
+ 780 252
s 6913
* 6914 5
s 6915
= 6912 6916
imp 6917 89
all 6918
imp 6919 89
* 1 6916
+ 6921 2263
= 17 6922
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
imp 6920 6927
imp 6928 89
imp 6929 89
imp 6910 6930
imp 6931 89
imp 6932 89
imp 232 6933
imp 6934 89
imp 6935 89
all 6936
imp 6937 89
imp 6938 89
all 6939
imp 6940 89
imp 2197 6941
+ 1658 569
= 169 6943
imp 6944 89
all 6945
imp 6946 89
imp 6947 1765
all 6948
all 6949
s 4201
+ 6951 1
+ 1860 127
s 6953
* 6954 5
s 6955
= 6952 6956
imp 6957 89
all 6958
imp 6959 89
* 1 6956
+ 6961 4201
= 17 6962
imp 6963 89
all 6964
imp 6965 89
imp 6966 89
imp 6960 6967
imp 6968 89
imp 6969 89
imp 6950 6970
imp 6971 89
imp 6972 89
imp 232 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 1779 6981
all 6982
= 4457 3249
imp 6984 89
all 6985
imp 6986 89
+ 3254 569
= 17 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6987 6993
imp 6994 89
imp 6995 89
imp 6538 6996
imp 6997 89
imp 6998 89
imp 232 6999
imp 7000 89
imp 7001 89
all 7002
imp 7003 89
imp 7004 89
all 7005
imp 7006 89
imp 6570 3302
imp 7008 89
imp 7009 89
imp 232 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
+ 1749 569
= 169 7019
imp 7020 89
all 7021
imp 7022 89
imp 7023 1840
all 7024
all 7025
+ 1306 127
s 7027
* 7028 5
s 7029
= 1165 7030
imp 7031 89
all 7032
imp 7033 89
* 1 7030
+ 7035 1163
= 17 7036
imp 7037 89
all 7038
imp 7039 89
imp 7040 89
imp 7034 7041
imp 7042 89
imp 7043 89
imp 7026 7044
imp 7045 89
imp 7046 89
imp 232 7047
imp 7048 89
imp 7049 89
all 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 1854 7055
all 7056
all 7057
imp 7018 7058
imp 1159 1965
all 7060
all 7061
imp 7062 1183
imp 7063 89
imp 7064 89
imp 232 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 7070 89
all 7071
imp 7072 89
imp 1979 7073
all 7074
all 7075
imp 1779 7076
all 7077
spec 1200 569 1617
spec 7078 252 7079
spec 7059 112 7080
mp 7007 7081 1617
spec 6983 5 7082
spec 6942 1 7083
mp 1336 7084 1617
subst 6902 532 127 1617 7085
mp 6801 6875 7086
mp 6775 7087 1617
= 311 311
= 3715 1533
imp 7090 89
spec 7091 1 1617
refl 311
law 7093
mp 7089 7092 7094
intro 7095
subst 6764 311 17 7088 7096
mp 6760 1617 7097
intro 7098
gen 7099
mp 1657 1693 7100
intro 7101
dne 7102
mp 315 1617 7103
intro 7104
gen 7105
mp 131 1617 7106
intro 7107
dne 7108
intro 7109
intro 7110
intro 7111
gen 7112
gen 7113
gen 7114
gen 7115
gen 7116
mp 1257 6756 7117
intro 7118
+ 747 846
= 169 7120
imp 7121 89
all 7122
imp 7123 89
imp 7124 932
all 7125
all 7126
+ 569 618
s 7128
* 7129 5
s 7130
= 1165 7131
imp 7132 89
all 7133
imp 7134 89
* 1 7131
+ 7136 1163
= 17 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 89
imp 7135 7142
imp 7143 89
imp 7144 89
imp 7127 7145
imp 7146 89
imp 7147 89
imp 232 7148
imp 7149 89
imp 7150 89
all 7151
imp 7152 89
imp 7153 89
all 7154
imp 7155 89
imp 6707 7156
all 7157
imp 1196 7158
all 7159
+ 576 0
= 169 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 1082
all 7166
all 7167
s 1523
+ 7169 1
* 3214 5
s 7171
= 7170 7172
imp 7173 89
all 7174
imp 7175 89
* 1 7172
+ 7177 1523
= 17 7178
imp 7179 89
all 7180
imp 7181 89
imp 7182 89
imp 7176 7183
imp 7184 89
imp 7185 89
imp 7168 7186
imp 7187 89
imp 7188 89
imp 232 7189
imp 7190 89
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 4928 7197
all 7198
ind 1196
+ 747 0
= 169 7201
imp 7202 89
all 7203
imp 7204 89
imp 7205 932
all 7206
all 7207
+ 569 0
s 7209
* 7210 5
s 7211
= 722 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 112
= 17 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 89
imp 7208 7226
imp 7227 89
imp 7228 89
imp 232 7229
imp 7230 89
imp 7231 89
all 7232
imp 7233 89
imp 7234 89
all 7235
imp 7236 89
= 1 69
= 70 17
imp 236 932
all 7240
all 7241
imp 7242 1023
imp 7243 89
imp 7244 89
imp 232 7245
imp 7246 89
imp 7247 89
all 7248
imp 7249 89
imp 7250 89
all 7251
imp 7252 89
imp 7253 1035
spec 1037 112 1617
spec 7254 1 7255
mp 4928 7256 1617
subst 4661 1 51 7257 4663
spec 53 5 1617
subst 7239 51 1 7258 7259
refl 59
law 7261
subst 7238 59 5 7260 7262
imp 568 932
all 7264
all 7265
= 3556 3402
imp 7267 89
all 7268
imp 7269 89
+ 3407 252
= 17 7271
imp 7272 89
all 7273
imp 7274 89
imp 7275 89
imp 7270 7276
imp 7277 89
imp 7278 89
imp 7266 7279
imp 7280 89
imp 7281 89
imp 232 7282
imp 7283 89
imp 7284 89
all 7285
imp 7286 89
imp 7287 89
all 7288
imp 7289 89
= 1 2460
add0 17
law 7292
refl 5984
law 7294
subst 7291 5984 17 7293 7295
subst 7290 17 5984 7296 1617
subst 7237 5 59 7263 7297
intro 7298
gen 7299
mp 7199 7200 7300
imp 1893 4873
all 7302
all 7303
imp 7304 1913
imp 7305 89
imp 7306 89
imp 232 7307
imp 7308 89
imp 7309 89
all 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 5217 6275
imp 7316 89
imp 7317 89
imp 232 7318
imp 7319 89
imp 7320 89
all 7321
imp 7322 89
imp 7323 89
all 7324
imp 7325 89
= 5 1936
imp 7327 89
imp 7326 7328
imp 7329 89
imp 7330 89
all 7331
imp 7332 89
imp 7315 7333
imp 1700 1051
imp 7335 89
imp 7336 89
imp 232 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 7342 89
all 7343
imp 7344 89
= 5 2764
imp 7346 89
imp 2197 7347
imp 7348 89
imp 7349 89
all 7350
imp 7351 89
imp 7345 7352
all 7353
spec 1123 127 1617
spec 7354 5 7355
spec 7334 1 7356
mp 6707 7357 1617
+ 780 1889
= 169 7359
imp 7360 89
all 7361
imp 7362 89
imp 7363 4873
all 7364
all 7365
* 569 127
s 7367
+ 7368 1
+ 576 620
s 7370
* 7371 5
s 7372
= 7369 7373
imp 7374 89
all 7375
imp 7376 89
* 1 7373
+ 7378 7367
= 17 7379
imp 7380 89
all 7381
imp 7382 89
imp 7383 89
imp 7377 7384
imp 7385 89
imp 7386 89
imp 7366 7387
imp 7388 89
imp 7389 89
imp 232 7390
imp 7391 89
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
all 7396
imp 7397 89
+ 1860 3247
= 169 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 1322
all 7404
all 7405
s 7120
* 7407 5
s 7408
= 722 7409
imp 7410 89
all 7411
imp 7412 89
* 1 7409
+ 7414 112
= 17 7415
imp 7416 89
all 7417
imp 7418 89
imp 7419 89
imp 7413 7420
imp 7421 89
imp 7422 89
imp 7406 7423
imp 7424 89
imp 7425 89
imp 232 7426
imp 7427 89
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
all 7432
imp 7433 89
* 311 252
* 1533 569
= 7436 1
* 112 4561
* 127 992
= 7439 3715
subst 1500 5 4561 1617 4654
refl 7438
law 7442
subst 7440 4561 5 7441 7443
* 1 854
= 1 7439
= 7439 1
* 1113 252
* 5 127
* 7449 1
* 5 3715
= 7450 7451
spec 86 1 1617
spec 85 112 7453
spec 7452 252 7454
= 7436 1936
refl 7435
law 7457
subst 7456 311 1113 3719 7458
= 1 7436
* 1533 1
* 127 59
= 7461 7462
* 3734 1
* 252 59
= 7464 7465
all 7466
spec 86 112 1617
spec 7467 1 7468
spec 7463 252 7469
subst 7460 7435 7438 7470 7458
subst 7447 7435 7448 7459 7471
subst 7447 7448 7445 7455 7472
subst 7446 7438 7445 7473 7443
subst 7437 7448 7445 7455 7459
subst 7437 7445 7438 7474 7475
subst 7437 7438 148 7444 7476
imp 568 1322
all 7478
all 7479
* 6802 780
s 7481
+ 7482 1
= 7483 3402
imp 7484 89
all 7485
imp 7486 89
+ 3407 7481
= 17 7488
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
imp 7487 7493
imp 7494 89
imp 7495 89
imp 7480 7496
imp 7497 89
imp 7498 89
imp 232 7499
imp 7500 89
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
all 7505
imp 7506 89
+ 127 168
= 6039 1
+ 17 127
+ 51 7510
+ 252 356
= 1 7512
= 7512 1
+ 127 5955
+ 252 2407
= 7516 1
+ 51 133
+ 51 6038
= 7519 289
spec 3207 17 3208
refl 7518
law 7522
subst 7520 133 7510 7521 7523
+ 252 289
+ 51 1285
= 7525 7526
+ 569 8
+ 5 1341
= 7528 7529
all 7530
spec 34 127 1617
spec 7531 51 7532
spec 7527 17 7533
subst 7517 7518 7511 7524 7534
= 7512 1285
spec 5741 51 5742
= 1 2452
= 2452 1
= 2461 193
refl 5985
law 7541
subst 7540 5984 17 7293 7542
addS 17 0
law 7544
subst 7539 5985 168 7543 7545
refl 5981
law 7547
subst 7538 5981 168 7546 7548
subst 3596 5981 5955 7537 7549
refl 7508
law 7551
subst 7536 168 5955 7550 7552
subst 7514 7515 7511 7535 7553
subst 7513 7508 7511 7554 7552
+ 7510 51
+ 112 252
+ 7557 51
= 7558 1
+ 17 3168
+ 112 289
+ 51 113
= 7561 7562
+ 127 8
+ 5 128
= 7564 7565
all 7566
spec 34 17 1617
spec 7567 51 7568
spec 7563 127 7569
+ 17 2457
+ 112 3210
= 7572 113
refl 7571
law 7574
subst 7573 2457 3168 3209 7575
+ 7557 1
+ 112 1285
= 7577 7578
+ 5922 1
= 7580 7564
all 7581
spec 23 17 1617
spec 7582 127 7583
spec 7579 51 7584
subst 7559 7571 7560 7576 7585
subst 7559 7560 7511 7570 7586
s 7510
= 1 7558
+ 7510 0
s 7590
+ 7557 0
s 7592
= 7593 193
add0 7510
law 7595
refl 7591
law 7597
subst 7594 7590 7510 7596 7598
addS 7510 0
law 7600
subst 7559 7591 7588 7599 7601
refl 7556
law 7603
subst 7589 7556 7588 7602 7604
= 6039 193
refl 1389
law 7607
subst 7606 133 7510 7521 7608
subst 7509 7588 7556 7605 7609
subst 7509 7556 7511 7587 7610
subst 7509 7511 7508 7555 7611
+ 780 576
= 169 7613
imp 7614 89
all 7615
imp 7616 89
imp 7617 4873
all 7618
all 7619
+ 576 252
s 7621
* 7622 5
s 7623
= 6777 7624
imp 7625 89
all 7626
imp 7627 89
* 1 7624
+ 7629 3657
= 17 7630
imp 7631 89
all 7632
imp 7633 89
imp 7634 89
imp 7628 7635
imp 7636 89
imp 7637 89
imp 7620 7638
imp 7639 89
imp 7640 89
imp 232 7641
imp 7642 89
imp 7643 89
all 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
+ 1860 747
= 169 7650
imp 7651 89
all 7652
imp 7653 89
imp 7654 1322
all 7655
all 7656
s 1155
* 7658 5
s 7659
= 722 7660
imp 7661 89
all 7662
imp 7663 89
* 1 7660
+ 7665 112
= 17 7666
imp 7667 89
all 7668
imp 7669 89
imp 7670 89
imp 7664 7671
imp 7672 89
imp 7673 89
imp 7657 7674
imp 7675 89
imp 7676 89
imp 232 7677
imp 7678 89
imp 7679 89
all 7680
imp 7681 89
imp 7682 89
all 7683
imp 7684 89
s 7650
= 169 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 1322
all 7691
all 7692
s 7658
* 7694 5
s 7695
= 1703 7696
imp 7697 89
all 7698
imp 7699 89
* 1 7696
+ 7701 1701
= 17 7702
imp 7703 89
all 7704
imp 7705 89
imp 7706 89
imp 7700 7707
imp 7708 89
imp 7709 89
imp 7693 7710
imp 7711 89
imp 7712 89
imp 232 7713
imp 7714 89
imp 7715 89
all 7716
imp 7717 89
imp 7718 89
all 7719
imp 7720 89
imp 7685 7721
imp 850 1674
all 7723
all 7724
= 2200 859
imp 7726 89
all 7727
imp 7728 89
+ 864 2198
= 17 7730
imp 7731 89
all 7732
imp 7733 89
imp 7734 89
imp 7729 7735
imp 7736 89
imp 7737 89
imp 7725 7738
imp 7739 89
imp 7740 89
imp 232 7741
imp 7742 89
imp 7743 89
all 7744
imp 7745 89
imp 7746 89
all 7747
imp 7748 89
imp 1688 7749
all 7750
spec 887 252 1617
spec 7751 133 7752
spec 7722 311 7753
= 6912 7660
imp 7755 89
all 7756
imp 7757 89
+ 7665 2263
= 17 7759
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
imp 7758 7764
imp 7765 89
imp 7766 89
imp 7657 7767
imp 7768 89
imp 7769 89
imp 232 7770
imp 7771 89
imp 7772 89
all 7773
imp 7774 89
imp 7775 89
all 7776
imp 7777 89
imp 7326 7778
spec 7779 1 1617
mp 5038 7780 1617
mp 7649 7754 7781
subst 7507 1389 7508 7612 7782
subst 7434 7435 148 7477 7783
intro 7784
mp 6708 1617 1617
intro 7786
intro 7787
mp 6710 1617 7788
intro 7789
dne 7790
mp 6708 7785 7791
intro 7792
mp 5038 1617 1617
intro 7794
intro 7795
mp 6710 1617 7796
intro 7797
dne 7798
mp 5038 7793 7799
intro 7800
mp 6711 7801 1617
mp 7398 1617 7802
intro 7803
gen 7804
mp 6713 7358 7805
intro 7806
dne 7807
intro 7808
gen 7809
intro 7810
gen 7811
mp 7160 7301 7812
intro 7813
gen 7814
gen 7815
gen 7816
mp 1201 7119 7817
intro 7818
= 619 1899
imp 7820 89
all 7821
imp 7822 89
+ 1904 127
= 17 7824
imp 7825 89
all 7826
imp 7827 89
imp 7828 89
imp 7823 7829
imp 7830 89
imp 7831 89
imp 6663 7832
imp 7833 89
imp 7834 89
imp 232 7835
imp 7836 89
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 6674 104
imp 7843 7844
all 7845
all 7846
imp 1152 7847
all 7848
= 619 219
imp 7850 89
all 7851
imp 7852 89
+ 224 127
= 17 7854
imp 7855 89
all 7856
imp 7857 89
imp 7858 89
imp 7853 7859
imp 7860 89
imp 7861 89
imp 4846 7862
imp 7863 89
imp 7864 89
imp 232 7865
imp 7866 89
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
all 7871
imp 7872 89
imp 6650 104
imp 7873 7874
all 7875
all 7876
ind 1152
imp 4928 1035
spec 1037 17 1617
spec 7879 1 7880
mp 6650 7881 1617
subst 4661 1 51 7882 4663
spec 7879 5 7880
mp 7873 7884 1617
subst 1540 51 1 7883 7885
intro 7886
intro 7887
gen 7888
gen 7889
mp 7877 7878 7890
= 17 3716
imp 7892 89
imp 6685 7893
imp 7894 89
imp 7895 89
all 7896
imp 5314 932
all 7898
all 7899
= 722 5320
imp 7901 89
all 7902
imp 7903 89
+ 5325 112
= 17 7905
imp 7906 89
all 7907
imp 7908 89
imp 7909 89
imp 7904 7910
imp 7911 89
imp 7912 89
imp 7900 7913
imp 7914 89
imp 7915 89
imp 232 7916
imp 7917 89
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
all 7922
imp 7923 89
imp 6490 5291
imp 7925 89
imp 7926 89
imp 232 7927
imp 7928 89
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
all 7933
imp 7934 89
imp 7935 6709
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
imp 7924 7940
imp 850 4873
all 7942
all 7943
imp 7944 1051
imp 7945 89
imp 7946 89
imp 232 7947
imp 7948 89
imp 7949 89
all 7950
imp 7951 89
imp 7952 89
all 7953
imp 7954 89
imp 1066 1322
all 7956
all 7957
imp 7958 1101
imp 7959 89
imp 7960 89
imp 232 7961
imp 7962 89
imp 7963 89
all 7964
imp 7965 89
imp 7966 89
all 7967
imp 7968 89
imp 7969 7328
imp 7970 89
imp 7971 89
all 7972
imp 7973 89
imp 7955 7974
all 7975
spec 1123 112 1617
spec 7976 17 7977
spec 7941 5 7978
mp 7843 7979 1617
= 17 4561
imp 7981 89
imp 7935 7982
imp 7983 89
imp 7984 89
all 7985
imp 7900 5334
imp 7987 89
imp 7988 89
imp 232 7989
imp 7990 89
imp 7991 89
all 7992
imp 7993 89
imp 7994 89
all 7995
imp 7996 89
imp 5385 4873
all 7998
all 7999
= 722 5391
imp 8001 89
all 8002
imp 8003 89
+ 5396 112
= 17 8005
imp 8006 89
all 8007
imp 8008 89
imp 8009 89
imp 8004 8010
imp 8011 89
imp 8012 89
imp 8000 8013
imp 8014 89
imp 8015 89
imp 232 8016
imp 8017 89
imp 8018 89
all 8019
imp 8020 89
imp 8021 89
all 8022
imp 8023 89
imp 6538 5361
imp 8025 89
imp 8026 89
imp 232 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
all 8033
imp 8034 89
imp 8035 7328
imp 8036 89
imp 8037 89
all 8038
imp 8039 89
imp 8024 8040
spec 7354 112 7355
spec 8041 5 8042
mp 7997 8043 1617
= 112 17
* 17 569
= 8046 1
mp 7981 1617 1617
intro 8048
intro 8049
mp 7983 1617 8050
intro 8051
dne 8052
subst 1481 17 4561 8053 4703
= 8046 1936
= 619 5277
imp 8056 89
all 8057
imp 8058 89
+ 5282 127
= 17 8060
imp 8061 89
all 8062
imp 8063 89
imp 8064 89
imp 8059 8065
imp 8066 89
imp 8067 89
imp 6490 8068
imp 8069 89
imp 8070 89
imp 232 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
= 3556 3249
imp 8080 89
all 8081
imp 8082 89
+ 3254 252
= 17 8084
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
imp 8083 8089
imp 8090 89
imp 8091 89
imp 6538 8092
imp 8093 89
imp 8094 89
imp 232 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 8100 89
all 8101
imp 8102 89
imp 8035 1540
imp 8103 8104
imp 7018 104
imp 6581 8106
all 8107
spec 8108 5 1617
spec 8105 1 8109
= 112 253
imp 8111 89
imp 8079 8112
mp 8079 1617 1617
intro 8114
intro 8115
mp 8113 1617 8116
intro 8117
dne 8118
mp 8079 8110 8119
mp 7935 1617 1617
intro 8121
intro 8122
mp 7983 1617 8123
intro 8124
dne 8125
mp 7935 8120 8126
refl 253
law 8128
subst 8055 5 1 8127 8129
subst 8047 4561 17 8054 8130
mp 8111 1617 1617
intro 8132
intro 8133
mp 8113 1617 8134
intro 8135
dne 8136
subst 1612 253 17 8131 8137
mp 8045 1617 8138
intro 8139
gen 8140
mp 7986 8044 8141
intro 8142
dne 8143
mp 37 1617 8144
intro 8145
gen 8146
mp 7897 7980 8147
intro 8148
dne 8149
intro 8150
intro 8151
gen 8152
gen 8153
intro 8154
gen 8155
mp 7849 7891 8156
gen 8157
mp 1154 7819 8158
intro 8159
imp 7897 89
= 112 4561
imp 8162 89
imp 7935 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
* 620 17
s 8169
= 7 8170
imp 8171 89
all 8172
imp 8173 89
* 1 8170
+ 8175 5
= 112 8176
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 8174 8181
imp 8182 89
imp 8183 89
all 8184
= 252 244
imp 8186 89
all 8187
imp 8188 89
imp 8189 89
imp 242 8190
imp 8191 89
imp 8192 89
all 8193
imp 8194 89
all 8195
spec 393 5 1617
spec 8196 1 8197
spec 391 112 8198
= 127 1936
imp 8200 89
imp 8035 8201
imp 8202 89
imp 8203 89
all 8204
imp 8205 89
spec 8204 1 1617
= 127 225
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 223 8212
imp 8213 89
= 569 244
imp 8215 89
all 8216
imp 8217 89
imp 8218 89
imp 242 8219
imp 8220 89
= 569 924
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
imp 923 8226
imp 8227 89
imp 8221 8228
imp 1205 8229
all 8230
all 8231
= 169 1210
imp 8233 89
all 8234
imp 8235 89
+ 1215 17
= 127 8237
imp 8238 89
all 8239
imp 8240 89
imp 8241 89
imp 8236 8242
imp 8243 89
imp 8244 89
imp 8232 8245
imp 8246 89
imp 8247 89
imp 8214 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
spec 7933 17 1617
* 51 17
s 8255
= 217 8256
imp 8257 89
all 8258
imp 8259 89
* 1 8256
+ 8261 51
= 112 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
imp 8260 8267
imp 8268 89
* 256 127
s 8270
= 1069 8271
imp 8272 89
all 8273
imp 8274 89
* 1 8271
+ 8276 1067
= 252 8277
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 8275 8282
imp 8283 89
imp 804 8284
imp 1066 8285
all 8286
all 8287
imp 8288 8184
imp 8289 89
imp 8290 89
imp 8269 8291
imp 8292 89
spec 8251 5 1617
mp 8269 1617 1617
= 722 3247
imp 8296 89
all 8297
imp 8298 89
= 7 441
imp 8300 89
all 8301
imp 8302 89
* 1 441
+ 8304 5
= 569 8305
imp 8306 89
all 8307
imp 8308 89
imp 8309 89
imp 8303 8310
imp 8311 89
s 356
* 8313 252
s 8314
= 919 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 917
= 569 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
imp 8312 8328
imp 8299 8329
* 256 569
s 8331
= 4860 8332
imp 8333 89
all 8334
imp 8335 89
* 1 8332
+ 8337 1861
= 576 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8336 8343
imp 8344 89
imp 585 8345
imp 5385 8346
all 8347
spec 8348 5 1617
spec 8330 1 8349
= 1728 1889
imp 8351 89
all 8352
imp 8353 89
imp 2015 4536
imp 4179 8355
spec 5685 569 5687
spec 8356 846 8357
mp 1066 8358 1617
spec 102 569 1617
mp 8354 8359 8360
mp 1893 8350 8361
mp 804 8362 1617
intro 8363
intro 8364
gen 8365
gen 8366
mp 8288 1617 8367
mp 8183 8368 1617
intro 8369
mp 8290 8295 8370
intro 8371
mp 8293 8294 8372
intro 8373
mp 8253 8254 8374
intro 8375
mp 7935 1617 8376
* 1897 17
s 8378
= 994 8379
imp 8380 89
all 8381
imp 8382 89
* 1 8379
+ 8384 992
= 112 8385
imp 8386 89
all 8387
imp 8388 89
imp 8389 89
imp 8383 8390
imp 8391 89
= 619 8379
imp 8393 89
all 8394
imp 8395 89
+ 8384 127
= 112 8397
imp 8398 89
all 8399
imp 8400 89
imp 8401 89
imp 8396 8402
imp 8403 89
* 5318 112
s 8405
= 3556 8406
imp 8407 89
all 8408
imp 8409 89
* 1 8406
+ 8411 252
= 127 8412
imp 8413 89
all 8414
imp 8415 89
imp 8416 89
imp 8410 8417
imp 8418 89
= 7 8406
imp 8420 89
all 8421
imp 8422 89
+ 8411 5
= 127 8424
imp 8425 89
all 8426
imp 8427 89
imp 8428 89
imp 8423 8429
imp 8430 89
imp 8431 1612
imp 8419 8432
* 5389 127
s 8434
= 169 8435
imp 8436 89
all 8437
imp 8438 89
* 1 8435
+ 8440 17
= 252 8441
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
imp 8439 8446
imp 8447 89
= 7 8435
imp 8449 89
all 8450
imp 8451 89
+ 8440 5
= 252 8453
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
imp 8452 8458
imp 8459 89
imp 8460 104
imp 8448 8461
all 8462
= 169 441
imp 8464 89
all 8465
imp 8466 89
+ 8304 17
= 569 8468
imp 8469 89
all 8470
imp 8471 89
imp 8472 89
imp 8467 8473
imp 8474 89
imp 8312 104
imp 8475 8476
all 8477
all 8478
= 576 519
imp 8480 89
all 8481
imp 8482 89
imp 8483 89
imp 517 8484
imp 8485 89
= 576 674
imp 8487 89
all 8488
imp 8489 89
imp 8490 89
imp 673 8491
imp 8492 89
imp 8493 104
imp 8486 8494
all 8495
all 8496
all 8497
spec 687 17 1617
spec 8498 5 8499
spec 8479 618 8500
spec 8463 112 8501
spec 8433 4561 8502
mp 8404 8503 1617
= 3556 620
imp 8505 89
all 8506
imp 8507 89
= 4457 846
imp 8509 89
all 8510
imp 8511 89
* 846 112
s 8513
= 7 8514
imp 8515 89
all 8516
imp 8517 89
* 1 8514
+ 8519 5
= 127 8520
imp 8521 89
all 8522
imp 8523 89
imp 8524 89
imp 8518 8525
imp 8526 89
= 817 8406
imp 8528 89
all 8529
imp 8530 89
+ 8411 815
= 127 8532
imp 8533 89
all 8534
imp 8535 89
imp 8536 89
imp 8531 8537
imp 8538 89
imp 8527 8539
imp 8512 8540
imp 1893 8285
all 8542
spec 8543 127 1617
spec 8541 1 8544
spec 92 618 1617
mp 8508 8545 8546
mp 8183 8547 1617
mp 8392 8504 8548
mp 8162 8377 8549
intro 8550
mp 8165 8207 8551
intro 8552
mp 8206 1617 8553
intro 8554
gen 8555
mp 8185 8199 8556
intro 8557
dne 8558
intro 8559
mp 1050 1617 1617
intro 8561
intro 8562
mp 1052 1617 8563
intro 8564
dne 8565
mp 1050 8560 8566
intro 8567
mp 853 1617 1617
intro 8569
intro 8570
mp 1052 1617 8571
intro 8572
dne 8573
mp 853 8568 8574
intro 8575
mp 1053 1617 1617
intro 8577
intro 8578
mp 1055 1617 8579
intro 8580
dne 8581
mp 1053 8576 8582
intro 8583
mp 232 1617 1617
intro 8585
intro 8586
mp 1055 1617 8587
intro 8588
dne 8589
mp 232 8584 8590
intro 8591
mp 1056 8592 1617
mp 8168 1617 8593
intro 8594
gen 8595
mp 1058 1617 8596
intro 8597
dne 8598
mp 8161 1617 8599
intro 8600
gen 8601
mp 1061 1617 8602
intro 8603
dne 8604
intro 8605
gen 8606
gen 8607
gen 8608
mp 1124 8160 8609
intro 8610
= 5 51
= 17 51
= 619 8256
imp 8614 89
all 8615
imp 8616 89
+ 8261 127
= 112 8618
imp 8619 89
all 8620
imp 8621 89
imp 8622 89
imp 8617 8623
imp 8624 89
= 7 8256
imp 8626 89
all 8627
imp 8628 89
+ 8261 5
= 112 8630
imp 8631 89
all 8632
imp 8633 89
imp 8634 89
imp 8629 8635
imp 8636 89
imp 8637 4131
imp 8625 8638
* 51 112
s 8640
= 169 8641
imp 8642 89
all 8643
imp 8644 89
* 1 8641
+ 8646 17
= 127 8647
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
imp 8645 8652
imp 8653 89
= 7 8641
imp 8655 89
all 8656
imp 8657 89
+ 8646 5
= 127 8659
imp 8660 89
all 8661
imp 8662 89
imp 8663 89
imp 8658 8664
imp 8665 89
imp 8666 104
imp 8654 8667
all 8668
= 569 519
imp 8670 89
all 8671
imp 8672 89
imp 8673 89
imp 517 8674
imp 8675 89
= 569 674
imp 8677 89
all 8678
imp 8679 89
imp 8680 89
imp 673 8681
imp 8682 89
imp 8683 104
imp 8676 8684
all 8685
all 8686
all 8687
spec 687 5 1617
spec 8688 1 8689
spec 685 0 8690
spec 8669 17 8691
spec 8639 51 8692
mp 1022 8693 1617
mp 232 8694 1617
intro 8695
mp 1022 1617 1617
intro 8697
intro 8698
mp 1024 1617 8699
intro 8700
dne 8701
mp 1022 8696 8702
intro 8703
mp 1010 1617 1617
intro 8705
intro 8706
mp 1024 1617 8707
intro 8708
dne 8709
mp 1010 8704 8710
intro 8711
mp 1025 1617 1617
intro 8713
intro 8714
mp 1027 1617 8715
intro 8716
dne 8717
mp 1025 8712 8718
intro 8719
mp 1027 1617 8587
intro 8721
dne 8722
mp 232 8720 8723
intro 8724
mp 1028 8725 1617
mp 8613 1617 8726
intro 8727
gen 8728
mp 1030 1617 8729
intro 8730
dne 8731
mp 8612 1617 8732
intro 8733
gen 8734
mp 1033 1617 8735
intro 8736
dne 8737
intro 8738
gen 8739
gen 8740
mp 1038 8611 8741
intro 8742
all 1430
imp 8744 89
= 113 148
imp 8746 89
all 8747
imp 8748 89
= 128 146
imp 8750 89
all 8751
imp 8752 89
= 147 5
imp 8754 89
all 8755
imp 8756 89
imp 8757 692
imp 8753 8758
imp 108 1647
imp 2933 8760
all 8761
spec 125 17 1617
spec 8762 70 8763
spec 8759 5 8764
= 128 1533
imp 8766 89
all 8767
imp 8768 89
imp 302 8769
spec 332 17 1617
spec 8770 1 8771
mp 302 8772 4604
mp 8749 8765 8773
= 148 1
imp 8775 8757
spec 110 70 1617
spec 8776 5 8777
mp 984 8778 1617
mp 8745 8774 8779
intro 8780
* 17 0
mul0 17
law 8783
= 148 311
refl 70
law 8786
subst 8785 1 0 1617 8787
subst 8775 8782 0 8784 8788
= 1 148
subst 8790 70 5 1617 8787
subst 1540 70 0 8789 8791
mp 1401 1617 8792
intro 8793
mp 192 8781 8794
mp 117 1617 8795
intro 8796
gen 8797
mp 986 1617 8798
intro 8799
dne 8800
intro 8801
intro 8802
gen 8803
gen 8804
mp 991 8743 8805
intro 8806
mp 971 1617 1617
intro 8808
intro 8809
mp 973 6461 8810
intro 8811
dne 8812
mp 901 8813 1617
mp 905 8814 1617
intro 8815
intro 8816
intro 8817
gen 8818
gen 8819
gen 8820
mp 983 8807 8821
intro 8822
imp 204 89
spec 616 1 1617
spec 615 5 8825
mp 8824 8826 1617
mp 186 1617 8827
intro 8828
dne 8829
intro 8830
gen 8831
gen 8832
mp 897 8823 8833
intro 8834
imp 1062 89
all 8836
imp 8837 89
imp 891 8838
all 8839
imp 1034 89
all 8841
imp 8842 89
ind 891
spec 8841 51 1617
spec 287 1 1617
mp 287 8845 8846
intro 8847
mp 8843 8844 8848
imp 6674 89
all 8850
imp 8851 89
spec 8850 4076 1617
* 112 569
s 8854
+ 8855 1
= 8856 1899
imp 8857 89
all 8858
imp 8859 89
+ 1904 8854
= 17 8861
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
imp 8860 8866
imp 8867 89
imp 8868 89
imp 6663 8869
imp 8870 89
imp 8871 89
imp 232 8872
imp 8873 89
imp 8874 89
all 8875
imp 8876 89
imp 8877 89
all 8878
imp 8879 89
imp 1112 8880
* 112 576
s 8882
+ 8883 1
= 8884 859
imp 8885 89
all 8886
imp 8887 89
+ 864 8882
= 17 8889
imp 8890 89
all 8891
imp 8892 89
imp 8893 89
imp 8888 8894
imp 8895 89
imp 8896 89
imp 6696 8897
imp 8898 89
imp 8899 89
imp 232 8900
imp 8901 89
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
all 8906
imp 8907 89
imp 946 8908
all 8909
spec 887 17 1617
spec 8910 5 8911
spec 8881 1 8912
mp 845 8913 1617
mp 884 8853 8914
intro 8915
mp 8852 1617 8916
intro 8917
gen 8918
mp 890 1617 8919
intro 8920
dne 8921
intro 8922
gen 8923
mp 8840 8849 8924
gen 8925
mp 893 8835 8926
intro 8927
* 127 569
s 8929
+ 8930 1
= 8931 1899
imp 8932 89
all 8933
imp 8934 89
+ 1904 8929
= 17 8936
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
imp 8935 8941
imp 8942 89
imp 8943 89
imp 6663 8944
imp 8945 89
imp 8946 89
imp 232 8947
imp 8948 89
imp 8949 89
all 8950
imp 8951 89
imp 8952 89
all 8953
imp 8954 89
* 252 576
s 8956
+ 8957 1
= 8958 5320
imp 8959 89
all 8960
imp 8961 89
+ 5325 8956
= 17 8963
imp 8964 89
all 8965
imp 8966 89
imp 8967 89
imp 8962 8968
imp 8969 89
imp 8970 89
imp 7900 8971
imp 8972 89
imp 8973 89
imp 232 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 89
all 8980
imp 8981 89
= 7 438
imp 8983 89
all 8984
imp 8985 89
* 1 438
+ 8987 5
= 569 8988
imp 8989 89
all 8990
imp 8991 89
imp 8992 89
imp 8986 8993
imp 8994 89
imp 8995 251
imp 5314 8996
all 8997
all 8998
imp 8999 89
imp 8970 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 585 251
imp 5385 9008
all 9009
all 9010
imp 9011 89
imp 8012 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
imp 9017 89
all 9018
imp 9019 89
* 17 127
= 780 749
imp 9022 89
all 9023
imp 9024 89
imp 9025 89
imp 746 9026
imp 9027 89
imp 9028 251
imp 740 9029
all 9030
all 9031
imp 9032 89
imp 736 9033
imp 9034 89
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
all 9039
imp 9040 89
all 9041
all 9042
spec 772 5 1617
spec 9043 1 9044
spec 770 356 9045
spec 9020 9021 9046
* 569 747
s 9048
+ 9049 1
= 9050 5391
imp 9051 89
all 9052
imp 9053 89
+ 5396 9048
= 17 9055
imp 9056 89
all 9057
imp 9058 89
imp 9059 89
imp 9054 9060
imp 9061 89
imp 9062 89
imp 8000 9063
imp 9064 89
imp 9065 89
imp 232 9066
imp 9067 89
imp 9068 89
all 9069
imp 9070 89
imp 9071 89
all 9072
imp 9073 89
s 1860
= 169 9075
imp 9076 89
all 9077
imp 9078 89
imp 9079 1322
all 9080
all 9081
* 576 780
s 9083
+ 9084 1
s 3247
* 9086 5
s 9087
= 9085 9088
imp 9089 89
all 9090
imp 9091 89
* 1 9088
+ 9093 9083
= 17 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9092 9099
imp 9100 89
imp 9101 89
imp 9082 9102
imp 9103 89
imp 9104 89
imp 232 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
= 112 225
imp 9114 89
all 9115
imp 9116 89
imp 9117 89
imp 223 9118
imp 9119 89
= 252 4865
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
imp 4864 9125
imp 9126 89
imp 8192 9127
imp 5385 9128
all 9129
all 9130
= 112 9055
imp 9132 89
all 9133
imp 9134 89
imp 9135 89
imp 9054 9136
imp 9137 89
imp 9138 89
imp 9131 9139
imp 9140 89
imp 9141 89
imp 9120 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
spec 9111 5 1617
spec 9145 1 1617
= 217 8641
imp 9150 89
all 9151
imp 9152 89
+ 8646 51
= 127 9154
imp 9155 89
all 9156
imp 9157 89
imp 9158 89
imp 9153 9159
imp 9160 89
= 289 846
imp 9162 89
all 9163
imp 9164 89
= 289 1889
imp 9166 89
all 9167
imp 9168 89
* 51 127
s 9170
= 7 9171
imp 9172 89
all 9173
imp 9174 89
* 1 9171
+ 9176 5
= 252 9177
imp 9178 89
all 9179
imp 9180 89
imp 9181 89
imp 9175 9182
imp 9183 89
imp 9184 8637
imp 9169 9185
spec 8998 0 1617
spec 9186 51 9187
spec 293 252 1617
mp 9165 9188 9189
mp 9161 9190 1617
mp 232 1617 9191
= 5 576
imp 9193 89
* 256 252
s 9195
= 919 9196
imp 9197 89
all 9198
imp 9199 89
* 1 9196
+ 9201 917
= 569 9202
imp 9203 89
all 9204
imp 9205 89
imp 9206 89
imp 9200 9207
imp 9208 89
+ 256 1
= 9210 3247
imp 9211 89
all 9212
imp 9213 89
+ 8313 1
= 9215 3286
imp 9216 89
all 9217
imp 9218 89
* 8313 569
s 9220
= 7 9221
imp 9222 89
all 9223
imp 9224 89
* 1 9221
+ 9226 5
= 576 9227
imp 9228 89
all 9229
imp 9230 89
imp 9231 89
imp 9225 9232
imp 9233 89
* 8313 127
s 9235
= 7 9236
imp 9237 89
all 9238
imp 9239 89
* 1 9236
+ 9241 5
= 252 9242
imp 9243 89
all 9244
imp 9245 89
imp 9246 89
imp 9240 9247
imp 9248 89
imp 9234 9249
imp 9219 9250
imp 756 8995
imp 9079 9252
all 9253
spec 9254 6 1617
spec 9251 3233 9255
= 9215 6
imp 9257 89
all 9258
imp 9259 89
imp 4536 9260
spec 175 6 1617
spec 9261 576 9262
mp 1205 9263 1617
mp 9214 9256 9264
* 356 569
s 9266
= 7 9267
imp 9268 89
all 9269
imp 9270 89
* 1 9267
+ 9272 5
= 576 9273
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
imp 9271 9278
imp 9279 89
= 4860 9221
imp 9281 89
all 9282
imp 9283 89
+ 9226 1861
= 576 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9284 9290
imp 9291 89
imp 9280 9292
imp 4200 9293
* 256 576
s 9295
= 1309 9296
imp 9297 89
all 9298
imp 9299 89
* 1 9296
+ 9301 1307
= 747 9302
imp 9303 89
all 9304
imp 9305 89
imp 9306 89
imp 9300 9307
imp 9308 89
imp 756 9309
imp 3243 9310
all 9311
spec 9312 5 1617
spec 9294 1 9313
mp 1205 9314 1617
all 9254
s 1306
= 169 9317
imp 9318 89
all 9319
imp 9320 89
imp 9321 790
all 9322
all 9323
= 722 3286
imp 9325 89
all 9326
imp 9327 89
imp 681 9280
imp 9328 9329
imp 9324 9330
s 1658
= 169 9332
imp 9333 89
all 9334
imp 9335 89
* 168 780
s 9337
= 7 9338
imp 9339 89
all 9340
imp 9341 89
* 1 9338
+ 9343 5
= 1860 9344
imp 9345 89
all 9346
imp 9347 89
imp 9348 89
imp 9342 9349
imp 9350 89
imp 9351 756
imp 9336 9352
all 9353
all 9354
imp 8995 756
imp 9079 9356
imp 9355 9357
all 9358
* 168 1860
s 9360
= 7 9361
imp 9362 89
all 9363
imp 9364 89
* 1 9361
+ 9366 5
= 1306 9367
imp 9368 89
all 9369
imp 9370 89
imp 9371 89
imp 9365 9372
imp 9373 89
imp 9374 789
imp 568 9375
all 9376
all 9377
imp 585 789
imp 797 9379
imp 9378 9380
all 9381
all 9382
* 168 1306
s 9384
= 7 9385
imp 9386 89
all 9387
imp 9388 89
* 1 9385
+ 9390 5
= 1658 9391
imp 9392 89
all 9393
imp 9394 89
imp 9395 89
imp 9389 9396
imp 9397 89
= 1860 578
imp 9399 89
all 9400
imp 9401 89
imp 9402 89
imp 575 9403
imp 9404 89
imp 9398 9405
imp 568 9406
all 9407
all 9408
= 747 700
imp 9410 89
all 9411
imp 9412 89
imp 9413 89
imp 698 9414
imp 9415 89
imp 9416 9351
imp 797 9417
imp 9409 9418
all 9419
all 9420
all 9421
* 168 1658
s 9423
= 7 9424
imp 9425 89
all 9426
imp 9427 89
* 1 9424
+ 9429 5
= 1749 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9428 9435
imp 9436 89
imp 9437 585
imp 568 9438
all 9439
all 9440
imp 804 9374
imp 797 9442
imp 9441 9443
all 9444
all 9445
all 9446
all 9447
= 1824 782
imp 9449 89
all 9450
imp 9451 89
imp 9452 89
imp 779 9453
imp 9454 89
imp 9455 585
imp 568 9456
all 9457
all 9458
= 1658 578
imp 9460 89
all 9461
imp 9462 89
imp 9463 89
imp 575 9464
imp 9465 89
imp 804 9466
imp 797 9467
imp 9459 9468
all 9469
all 9470
all 9471
all 9472
all 9473
spec 813 252 1617
spec 9474 127 9475
spec 9448 112 9476
spec 9422 17 9477
spec 9383 1889 9478
spec 9359 5 9479
spec 9331 1 9480
mp 9316 9481 1617
mp 5314 9482 1617
mp 251 9483 1617
mp 8995 9315 9484
mp 9209 9265 9485
intro 9486
= 25 747
imp 9488 89
all 9489
imp 9490 89
imp 1541 4536
imp 121 9492
spec 210 5 1617
spec 9493 576 9494
imp 6195 121
spec 325 5 1617
spec 9496 576 9497
mp 5314 9498 1617
mp 9491 9495 9499
mp 9194 9500 1617
mp 1205 9487 9501
mp 931 1617 9502
intro 9503
* 17 1860
s 9505
+ 9506 1
s 6
* 9508 127
s 9509
= 9507 9510
imp 9511 89
all 9512
imp 9513 89
* 1 9510
+ 9515 9505
= 252 9516
imp 9517 89
all 9518
imp 9519 89
imp 9520 89
imp 9514 9521
imp 9522 89
subst 1500 5 576 1617 4654
s 3286
* 9525 127
s 9526
= 4860 9527
imp 9528 89
all 9529
imp 9530 89
* 1 9527
+ 9532 1861
= 252 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9531 9538
imp 9539 89
* 3247 112
s 9541
= 7 9542
imp 9543 89
all 9544
imp 9545 89
* 1 9542
+ 9547 5
= 127 9548
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
imp 9546 9553
imp 9554 89
= 4470 9542
imp 9556 89
all 9557
imp 9558 89
+ 9547 576
= 127 9560
imp 9561 89
all 9562
imp 9563 89
imp 9564 89
imp 9559 9565
imp 9566 89
+ 3247 1
* 3286 127
s 9569
= 9568 9570
imp 9571 89
all 9572
imp 9573 89
* 1 9570
+ 9575 747
= 252 9576
imp 9577 89
all 9578
imp 9579 89
imp 9580 89
imp 9574 9581
imp 9582 89
= 7 9570
imp 9584 89
all 9585
imp 9586 89
+ 9575 5
= 252 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9587 9593
imp 9594 89
imp 9595 4501
imp 9583 9596
* 9075 252
s 9598
= 169 9599
imp 9600 89
all 9601
imp 9602 89
* 1 9599
+ 9604 17
= 569 9605
imp 9606 89
all 9607
imp 9608 89
imp 9609 89
imp 9603 9610
imp 9611 89
= 7 9599
imp 9613 89
all 9614
imp 9615 89
+ 9604 5
= 569 9617
imp 9618 89
all 9619
imp 9620 89
imp 9621 89
imp 9616 9622
imp 9623 89
imp 9624 104
imp 9612 9625
all 9626
= 169 9267
imp 9628 89
all 9629
imp 9630 89
+ 9272 17
= 576 9632
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
imp 9631 9637
imp 9638 89
imp 9280 104
imp 9639 9640
all 9641
all 9642
= 747 519
imp 9644 89
all 9645
imp 9646 89
imp 9647 89
imp 517 9648
imp 9649 89
= 747 674
imp 9651 89
all 9652
imp 9653 89
imp 9654 89
imp 673 9655
imp 9656 89
imp 9657 104
imp 9650 9658
all 9659
all 9660
all 9661
spec 687 112 1617
spec 9662 17 9663
spec 9643 576 9664
spec 9627 569 9665
spec 9597 1 9666
* 3247 252
s 9668
= 4470 9669
imp 9670 89
all 9671
imp 9672 89
* 1 9669
+ 9674 576
= 569 9675
imp 9676 89
all 9677
imp 9678 89
imp 9679 89
imp 9673 9680
imp 9681 89
= 9568 3247
imp 9683 89
all 9684
imp 9685 89
+ 3286 1
= 9687 3286
imp 9688 89
all 9689
imp 9690 89
* 3286 569
s 9692
= 7 9693
imp 9694 89
all 9695
imp 9696 89
* 1 9693
+ 9698 5
= 576 9699
imp 9700 89
all 9701
imp 9702 89
imp 9703 89
imp 9697 9704
imp 9705 89
imp 9706 9595
imp 9691 9707
spec 9254 576 1617
spec 9708 569 9709
spec 92 1889 1617
mp 9686 9710 9711
mp 9682 9712 1617
mp 9567 9667 9713
= 169 482
imp 9715 89
all 9716
imp 9717 89
* 1 482
+ 9719 17
= 252 9720
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
imp 9718 9725
imp 9726 89
subst 9727 5 576 1617 1617
mp 9555 9714 9728
subst 9540 569 1 9729 1617
subst 9523 576 5 9524 9730
mp 931 1617 9731
intro 9732
mp 9194 9504 9733
intro 9734
dne 9735
intro 9736
intro 9737
gen 9738
gen 9739
mp 7900 1617 9740
mp 8970 9741 1617
intro 9742
mp 8973 9192 9743
intro 9744
mp 8976 9149 9745
intro 9746
mp 9147 9148 9747
intro 9748
intro 9749
mp 8999 1617 1617
intro 9751
intro 9752
mp 9001 1617 9753
intro 9754
dne 9755
mp 8999 9750 9756
intro 9757
mp 8970 1617 1617
intro 9759
intro 9760
mp 9001 1617 9761
intro 9762
dne 9763
mp 8970 9758 9764
intro 9765
mp 9002 9766 1617
mp 9113 1617 9767
intro 9768
gen 9769
mp 9004 1617 9770
intro 9771
dne 9772
mp 9074 1617 9773
intro 9774
gen 9775
mp 9007 9047 9776
intro 9777
dne 9778
intro 9779
mp 736 1617 1617
intro 9781
intro 9782
mp 835 1617 9783
intro 9784
dne 9785
mp 736 9780 9786
intro 9787
mp 833 1617 1617
intro 9789
intro 9790
mp 835 1617 9791
intro 9792
dne 9793
mp 833 9788 9794
intro 9795
mp 836 1617 1617
intro 9797
intro 9798
mp 838 1617 9799
intro 9800
dne 9801
mp 836 9796 9802
intro 9803
mp 838 1617 8587
intro 9805
dne 9806
mp 232 9804 9807
intro 9808
mp 839 9809 1617
mp 8982 1617 9810
intro 9811
gen 9812
mp 841 1617 9813
intro 9814
dne 9815
mp 8955 1617 9816
intro 9817
gen 9818
mp 844 1617 9819
intro 9820
dne 9821
intro 9822
gen 9823
gen 9824
gen 9825
mp 888 8928 9826
intro 9827
* 356 576
s 9829
= 7 9830
imp 9831 89
all 9832
imp 9833 89
* 1 9830
+ 9835 5
= 747 9836
imp 9837 89
all 9838
imp 9839 89
imp 9840 89
imp 9834 9841
imp 9842 89
imp 9843 89
all 9844
imp 789 89
all 9846
imp 9847 89
= 1860 244
imp 9849 89
all 9850
imp 9851 89
imp 9852 89
imp 242 9853
imp 9854 89
imp 9855 89
all 9856
imp 9857 89
all 9858
spec 393 569 1617
spec 9859 252 9860
spec 9848 5 9861
= 169 9830
imp 9863 89
all 9864
imp 9865 89
+ 9835 17
= 747 9867
imp 9868 89
all 9869
imp 9870 89
imp 9871 89
imp 9866 9872
imp 9873 89
* 618 747
s 9875
= 7 9876
imp 9877 89
all 9878
imp 9879 89
* 1 9876
+ 9881 5
= 780 9882
imp 9883 89
all 9884
imp 9885 89
imp 9886 89
imp 9880 9887
imp 9888 89
* 618 569
s 9890
= 169 9891
imp 9892 89
all 9893
imp 9894 89
* 1 9891
+ 9896 17
= 576 9897
imp 9898 89
all 9899
imp 9900 89
imp 9901 89
imp 9895 9902
imp 9903 89
= 7 9891
imp 9905 89
all 9906
imp 9907 89
+ 9896 5
= 576 9909
imp 9910 89
all 9911
imp 9912 89
imp 9913 89
imp 9908 9914
imp 9915 89
imp 9916 104
imp 9904 9917
* 620 576
s 9919
= 169 9920
imp 9921 89
all 9922
imp 9923 89
* 1 9920
+ 9925 17
= 747 9926
imp 9927 89
all 9928
imp 9929 89
imp 9930 89
imp 9924 9931
imp 9932 89
= 7 9920
imp 9934 89
all 9935
imp 9936 89
+ 9925 5
= 747 9938
imp 9939 89
all 9940
imp 9941 89
imp 9942 89
imp 9937 9943
imp 9944 89
imp 9945 104
imp 9933 9946
all 9947
* 356 747
s 9949
= 169 9950
imp 9951 89
all 9952
imp 9953 89
* 1 9950
+ 9955 17
= 780 9956
imp 9957 89
all 9958
imp 9959 89
imp 9960 89
imp 9954 9961
imp 9962 89
= 7 9950
imp 9964 89
all 9965
imp 9966 89
+ 9955 5
= 780 9968
imp 9969 89
all 9970
imp 9971 89
imp 9972 89
imp 9967 9973
imp 9974 89
imp 9975 104
imp 9963 9976
all 9977
all 9978
= 1860 519
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
imp 517 9984
imp 9985 89
= 1860 674
imp 9987 89
all 9988
imp 9989 89
imp 9990 89
imp 673 9991
imp 9992 89
imp 9993 104
imp 9986 9994
all 9995
all 9996
all 9997
spec 687 252 1617
spec 9998 127 9999
spec 9979 17 10000
spec 9948 1 10001
spec 9918 5 10002
= 619 252
imp 10004 89
all 10005
imp 10006 89
imp 9889 9916
imp 10007 10008
imp 740 9352
all 10010
spec 10011 17 1617
spec 10009 1 10012
mp 6149 10013 1617
mp 9843 10014 1617
mp 8312 10003 10015
mp 8475 10016 1617
subst 9889 1 5 10017 1617
mp 9874 1617 10018
intro 10019
gen 10020
mp 9845 9862 10021
intro 10022
dne 10023
intro 10024
intro 10025
intro 10026
gen 10027
gen 10028
gen 10029
gen 10030
gen 10031
gen 10032
gen 10033
mp 814 9828 10034
intro 10035
imp 421 341
imp 302 10037
all 10038
+ 252 17
+ 10040 1
= 10041 5
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
imp 10039 10046
imp 10047 89
imp 10048 89
imp 302 10049
imp 10050 89
imp 10051 89
all 10052
+ 569 112
+ 10054 1
= 10055 5
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 344 10060
imp 10061 89
imp 10062 89
imp 302 10063
imp 10064 89
imp 10065 89
all 10066
imp 10067 89
spec 354 113 1617
spec 10068 5 10069
imp 789 251
imp 1066 10071
all 10072
all 10073
imp 10074 89
imp 1136 10075
imp 10076 89
imp 10077 89
all 10078
imp 10079 89
imp 10080 89
all 10081
imp 10082 89
imp 756 707
imp 740 10084
all 10085
all 10086
imp 10087 89
all 10088
imp 1651 341
imp 302 10090
all 10091
imp 789 707
imp 1066 10093
all 10094
all 10095
imp 10096 89
all 10097
imp 10098 89
imp 2732 10099
imp 10092 10100
imp 302 10101
imp 9351 707
imp 568 10103
all 10104
all 10105
imp 10106 89
all 10107
imp 10108 89
imp 1928 10109
imp 344 10110
imp 302 10111
all 10112
= 1306 578
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 575 10118
imp 10119 89
imp 10120 707
imp 568 10121
all 10122
all 10123
imp 10124 89
all 10125
imp 10126 89
imp 2015 10127
imp 344 10128
imp 302 10129
all 10130
all 10131
spec 720 127 1617
spec 10132 112 10133
spec 10113 17 10134
spec 10102 1 10135
mp 302 10136 1617
mp 10039 10137 1617
= 1285 10040
imp 10139 89
all 10140
imp 10141 89
= 1341 10054
imp 10143 89
all 10144
imp 10145 89
imp 10059 2732
imp 10146 10147
imp 108 1928
imp 2019 10149
all 10150
spec 125 127 1617
spec 10151 5922 10152
spec 10148 1 10153
= 5922 5922
spec 10140 5 1617
refl 5922
law 10157
mp 10155 10156 10158
intro 10159
mp 10142 10154 10160
mp 10045 10161 1617
mp 1647 10138 10162
imp 9351 251
imp 1205 10164
all 10165
all 10166
imp 10167 89
imp 5229 10168
imp 10169 89
imp 10170 89
all 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
* 620 112
s 10177
= 619 10178
imp 10179 89
all 10180
imp 10181 89
* 1 10178
+ 10183 127
= 5 10184
imp 10185 89
all 10186
imp 10187 89
imp 10188 89
imp 10182 10189
imp 10190 89
= 127 8988
imp 10192 89
all 10193
imp 10194 89
imp 10195 89
imp 8986 10196
imp 10197 89
= 112 8988
imp 10199 89
all 10200
imp 10201 89
imp 10202 89
imp 8986 10203
imp 10204 89
imp 10198 10205
imp 1066 10206
all 10207
all 10208
imp 10209 89
imp 10191 10210
imp 10211 89
imp 10212 89
all 10213
imp 1651 473
imp 302 10215
all 10216
imp 4374 554
imp 302 10218
all 10219
* 846 127
s 10221
= 169 10222
imp 10223 89
all 10224
imp 10225 89
* 1 10222
+ 10227 17
= 5 10228
imp 10229 89
all 10230
imp 10231 89
imp 10232 89
imp 10226 10233
imp 10234 89
= 252 578
imp 10236 89
all 10237
imp 10238 89
imp 10239 89
imp 575 10240
imp 10241 89
imp 10242 592
imp 1205 10243
all 10244
all 10245
imp 10246 89
imp 10235 10247
imp 10248 89
imp 10249 89
all 10250
imp 10251 89
imp 337 10252
imp 10220 10253
imp 550 10254
imp 337 425
imp 302 10256
all 10257
= 5 8468
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 8467 10263
imp 10264 89
= 569 749
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 746 10270
imp 10271 89
= 112 749
imp 10273 89
all 10274
imp 10275 89
imp 10276 89
imp 746 10277
imp 10278 89
imp 10272 10279
imp 568 10280
all 10281
all 10282
imp 10283 89
imp 10265 10284
imp 10285 89
imp 10286 89
all 10287
imp 10288 89
imp 421 10289
imp 10258 10290
imp 417 10291
all 10292
spec 608 1 1617
spec 607 5 10294
spec 10293 112 10295
spec 10255 17 10296
mp 298 10297 1617
mp 10217 10298 1617
= 10055 17
imp 10300 89
all 10301
imp 10302 89
= 113 10054
imp 10304 89
all 10305
imp 10306 89
+ 576 127
= 128 10308
imp 10309 89
all 10310
imp 10311 89
+ 10308 1
= 10313 5
imp 10314 89
all 10315
imp 10316 89
imp 10317 692
imp 10312 10318
spec 8762 10040 8763
spec 10319 5 10320
+ 17 252
= 10322 10040
spec 10305 252 1617
spec 5741 252 5742
mp 10323 10324 10325
intro 10326
mp 10307 10321 10327
mp 10303 10328 1617
mp 117 10299 10329
imp 9374 251
imp 5272 10331
all 10332
all 10333
imp 10334 89
imp 6216 10335
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
all 10341
imp 10342 89
spec 10341 1 1617
imp 789 10205
imp 1066 10345
all 10346
all 10347
imp 10348 89
imp 10191 10349
imp 10350 89
spec 10171 17 1617
mp 10191 1617 1617
= 252 9273
imp 10354 89
all 10355
imp 10356 89
imp 10357 89
imp 9271 10358
imp 10359 89
= 127 9273
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 9271 10365
imp 10366 89
imp 10360 10367
imp 4179 10368
= 252 749
imp 10370 89
all 10371
imp 10372 89
imp 10373 89
imp 746 10374
imp 10375 89
imp 10272 10376
imp 5272 10377
all 10378
spec 10379 5 1617
spec 10369 1 10380
mp 1066 10381 1617
* 356 780
s 10383
= 7 10384
imp 10385 89
all 10386
imp 10387 89
* 1 10384
+ 10389 5
= 1860 10390
imp 10391 89
all 10392
imp 10393 89
imp 10394 89
imp 10388 10395
imp 10396 89
imp 10397 10360
imp 4179 10398
imp 9374 10272
imp 5272 10400
all 10401
spec 10402 5 1617
spec 10399 1 10403
mp 1066 10404 1617
mp 789 10405 1617
mp 10198 10382 10406
intro 10407
intro 10408
gen 10409
gen 10410
mp 10348 10353 10411
intro 10412
mp 10351 10352 10413
intro 10414
mp 10173 10344 10415
intro 10416
intro 10417
mp 10209 1617 1617
intro 10419
intro 10420
mp 10211 1617 10421
intro 10422
dne 10423
mp 10209 10418 10424
intro 10425
intro 10353
intro 10427
mp 10211 1617 10428
intro 10429
dne 10430
mp 10191 10426 10431
intro 10432
mp 10212 10433 1617
mp 10343 1617 10434
intro 10435
gen 10436
mp 10214 10330 10437
intro 10438
dne 10439
mp 10176 1617 10440
intro 10441
gen 10442
mp 10089 10163 10443
intro 10444
dne 10445
intro 10446
mp 10045 1617 1617
intro 10448
intro 10449
mp 10047 1617 10450
intro 10451
dne 10452
mp 10045 10447 10453
intro 10454
mp 10039 1617 1617
intro 10456
intro 10457
mp 10047 1617 10458
intro 10459
dne 10460
mp 10039 10455 10461
intro 10462
mp 10048 1617 1617
intro 10464
intro 10465
mp 10050 1617 10466
intro 10467
dne 10468
mp 10048 10463 10469
intro 10470
mp 302 1617 1617
intro 10472
intro 10473
mp 10050 1617 10474
intro 10475
dne 10476
mp 302 10471 10477
intro 10478
mp 10051 10479 1617
mp 10083 1617 10480
intro 10481
gen 10482
mp 10053 10070 10483
intro 10484
dne 10485
gen 10486
gen 10487
gen 10488
gen 10489
mp 773 10036 10490
intro 10491
imp 756 10205
imp 4110 10493
all 10494
all 10495
imp 10496 89
all 10497
imp 10498 89
imp 337 10499
all 10500
spec 10500 5 1617
mp 2591 10502 2753
intro 10503
= 169 618
imp 10505 89
all 10506
imp 10507 89
imp 10508 10493
all 10509
all 10510
imp 10511 89
all 10512
imp 10513 89
imp 480 10514
imp 10500 10515
all 10516
= 2 17
imp 10518 89
all 10519
imp 10520 89
imp 236 708
all 10522
all 10523
imp 10524 89
all 10525
imp 10526 89
imp 10521 10527
ind 10500
= 0 244
imp 10530 89
all 10531
imp 10532 89
imp 10533 89
imp 242 10534
imp 10535 89
imp 8995 10536
imp 236 10537
all 10538
all 10539
spec 10525 0 1617
= 722 0
imp 10542 89
all 10543
imp 10544 89
imp 97 4536
imp 10545 10546
spec 5685 0 5687
spec 10547 5 10548
mp 236 10549 1617
mp 10521 10550 6400
mp 6382 6383 10551
intro 10552
dne 10553
intro 10554
intro 10555
gen 10556
gen 10557
mp 10540 10541 10558
intro 10559
intro 10560
mp 10528 10529 10561
mp 337 1617 1617
= 169 620
imp 10564 89
all 10565
imp 10566 89
imp 789 592
imp 10567 10568
all 10569
all 10570
imp 10571 89
all 10572
imp 10573 89
imp 9280 89
all 10575
imp 756 89
all 10577
imp 10578 89
= 780 244
imp 10580 89
all 10581
imp 10582 89
imp 10583 89
imp 242 10584
imp 10585 89
imp 10586 89
all 10587
imp 10588 89
all 10589
spec 393 252 1617
spec 10590 127 10591
spec 10579 5 10592
imp 9351 10279
imp 850 10594
all 10595
all 10596
imp 10597 89
all 10598
imp 10599 89
* 618 252
s 10601
= 169 10602
imp 10603 89
all 10604
imp 10605 89
* 1 10602
+ 10607 17
= 5 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10606 10613
imp 10614 89
imp 10376 10279
imp 740 10616
all 10617
all 10618
imp 10619 89
imp 10615 10620
imp 10621 89
imp 10622 89
all 10623
= 59 569
imp 10625 89
all 10626
imp 10627 89
imp 1651 10628
imp 302 10629
all 10630
* 620 569
s 10632
= 169 10633
imp 10634 89
all 10635
imp 10636 89
* 1 10633
+ 10638 17
= 5 10639
imp 10640 89
all 10641
imp 10642 89
imp 10643 89
imp 10637 10644
imp 10645 89
= 569 782
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 779 10651
imp 10652 89
= 112 782
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 779 10658
imp 10659 89
imp 10653 10660
imp 1066 10661
all 10662
all 10663
imp 10664 89
imp 10646 10665
imp 10666 89
imp 10667 89
all 10668
imp 10669 89
imp 1651 10670
imp 10631 10671
imp 1266 10672
= 59 576
imp 10674 89
all 10675
imp 10676 89
imp 337 10677
imp 302 10678
all 10679
= 5 9867
imp 10681 89
all 10682
imp 10683 89
imp 10684 89
imp 9866 10685
imp 10686 89
= 576 9344
imp 10688 89
all 10689
imp 10690 89
imp 10691 89
imp 9342 10692
imp 10693 89
= 112 9344
imp 10695 89
all 10696
imp 10697 89
imp 10698 89
imp 9342 10699
imp 10700 89
imp 10694 10701
imp 568 10702
all 10703
all 10704
imp 10705 89
imp 10687 10706
imp 10707 89
imp 10708 89
all 10709
imp 10710 89
imp 4374 10711
imp 10680 10712
imp 2435 10713
all 10714
= 747 578
imp 10716 89
all 10717
imp 10718 89
imp 10719 89
imp 575 10720
imp 10721 89
imp 10722 592
imp 568 10723
all 10724
all 10725
imp 10726 89
imp 564 10727
imp 10728 89
imp 10729 89
all 10730
imp 10731 89
imp 337 10732
imp 557 10733
imp 550 10734
all 10735
all 10736
spec 608 5 1617
spec 10737 112 10738
spec 10715 17 10739
spec 10673 1 10740
mp 417 10741 1617
= 8 576
imp 10743 89
all 10744
imp 10745 89
imp 10746 10628
imp 302 10747
spec 10748 1 1617
mp 302 10749 1617
= 128 569
imp 10751 89
all 10752
imp 10753 89
= 25 252
imp 10755 89
all 10756
imp 10757 89
imp 1647 108
imp 10758 10759
spec 125 1 1617
spec 124 112 10761
spec 10760 252 10762
mp 421 10763 1617
mp 10754 10764 1617
mp 4374 10750 10765
intro 10766
intro 10767
gen 10768
mp 428 10742 10769
= 1728 127
imp 10771 89
all 10772
imp 10773 89
imp 2015 108
imp 9491 10775
spec 124 569 10761
spec 10776 112 10777
* 618 576
s 10779
= 7 10780
imp 10781 89
all 10782
imp 10783 89
* 1 10780
+ 10785 5
= 747 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
imp 10784 10791
imp 10792 89
= 8 747
imp 10794 89
all 10795
imp 10796 89
imp 10793 10797
= 8 780
imp 10799 89
all 10800
imp 10801 89
imp 789 10802
all 10803
= 8 1860
imp 10805 89
all 10806
imp 10807 89
imp 9855 10808
all 10809
all 10810
spec 613 569 1617
spec 10811 252 10812
spec 10804 17 10813
spec 10798 1 10814
mp 9280 10815 1617
mp 10746 10778 10816
mp 10774 10817 1617
mp 421 10770 10818
imp 9374 10660
imp 1893 10820
all 10821
all 10822
imp 10823 89
all 10824
imp 10825 89
spec 10824 1 1617
= 5 252
imp 10828 89
= 722 576
imp 10830 89
all 10831
imp 10832 89
= 569 9968
imp 10834 89
all 10835
imp 10836 89
imp 10837 89
imp 9967 10838
imp 10839 89
= 127 9968
imp 10841 89
all 10842
imp 10843 89
imp 10844 89
imp 9967 10845
imp 10846 89
imp 10840 10847
imp 10833 10848
= 252 9344
imp 10850 89
all 10851
imp 10852 89
imp 10853 89
imp 9342 10854
imp 10855 89
imp 10694 10856
imp 1205 10857
all 10858
spec 10859 5 1617
spec 10849 1 10860
mp 740 10861 1617
* 356 1860
s 10863
= 7 10864
imp 10865 89
all 10866
imp 10867 89
* 1 10864
+ 10869 5
= 1306 10870
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
imp 10868 10875
imp 10876 89
imp 10877 10840
imp 10833 10878
imp 9398 10694
imp 1205 10880
all 10881
spec 10882 5 1617
spec 10879 1 10883
mp 740 10884 1617
mp 9351 10885 1617
mp 10376 10862 10886
intro 10887
= 25 569
imp 10889 89
all 10890
imp 10891 89
spec 9493 252 9494
spec 9496 252 9497
mp 850 10894 1617
mp 10892 10893 10895
mp 10829 10896 1617
mp 740 10888 10897
mp 10279 1617 10898
intro 10899
* 6 747
s 10901
= 169 10902
imp 10903 89
all 10904
imp 10905 89
* 1 10902
+ 10907 17
= 127 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
imp 10906 10913
imp 10914 89
subst 1500 5 252 1617 4654
* 846 780
s 10917
= 7 10918
imp 10919 89
all 10920
imp 10921 89
* 1 10918
+ 10923 5
= 1860 10924
imp 10925 89
all 10926
imp 10927 89
imp 10928 89
imp 10922 10929
imp 10930 89
* 1889 747
s 10932
= 7 10933
imp 10934 89
all 10935
imp 10936 89
* 1 10933
+ 10938 5
= 127 10939
imp 10940 89
all 10941
imp 10942 89
imp 10943 89
imp 10937 10944
imp 10945 89
= 619 10918
imp 10947 89
all 10948
imp 10949 89
+ 10923 127
= 1860 10951
imp 10952 89
all 10953
imp 10954 89
imp 10955 89
imp 10950 10956
imp 10957 89
* 1889 1860
s 10959
= 3556 10960
imp 10961 89
all 10962
imp 10963 89
* 1 10960
+ 10965 252
= 1306 10966
imp 10967 89
all 10968
imp 10969 89
imp 10970 89
imp 10964 10971
imp 10972 89
= 7 10960
imp 10974 89
all 10975
imp 10976 89
+ 10965 5
= 1306 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10977 10983
imp 10984 89
imp 10985 1612
imp 10973 10986
* 3247 1306
s 10988
= 169 10989
imp 10990 89
all 10991
imp 10992 89
* 1 10989
+ 10994 17
= 1658 10995
imp 10996 89
all 10997
imp 10998 89
imp 10999 89
imp 10993 11000
imp 11001 89
= 7 10989
imp 11003 89
all 11004
imp 11005 89
+ 10994 5
= 1658 11007
imp 11008 89
all 11009
imp 11010 89
imp 11011 89
imp 11006 11012
imp 11013 89
imp 11014 104
imp 11002 11015
all 11016
* 356 1658
s 11018
= 169 11019
imp 11020 89
all 11021
imp 11022 89
* 1 11019
+ 11024 17
= 1749 11025
imp 11026 89
all 11027
imp 11028 89
imp 11029 89
imp 11023 11030
imp 11031 89
= 7 11019
imp 11033 89
all 11034
imp 11035 89
+ 11024 5
= 1749 11037
imp 11038 89
all 11039
imp 11040 89
imp 11041 89
imp 11036 11042
imp 11043 89
imp 11044 104
imp 11032 11045
all 11046
all 11047
= 1824 519
imp 11049 89
all 11050
imp 11051 89
imp 11052 89
imp 517 11053
imp 11054 89
= 1824 674
imp 11056 89
all 11057
imp 11058 89
imp 11059 89
imp 673 11060
imp 11061 89
imp 11062 104
imp 11055 11063
all 11064
all 11065
all 11066
spec 687 780 1617
spec 11067 747 11068
spec 11048 252 11069
spec 11017 112 11070
spec 10987 1 11071
mp 10958 11072 1617
mp 10931 11073 1617
subst 10946 112 1 11074 1617
intro 11075
* 6 1860
s 11077
= 169 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 17
= 1306 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
subst 2885 252 5 10916 2887
subst 11091 5 252 11092 1617
mp 10931 11076 11093
subst 10915 252 5 10916 11094
mp 10279 1617 11095
intro 11096
mp 10829 10900 11097
intro 11098
dne 11099
intro 11100
intro 11101
gen 11102
gen 11103
mp 10597 10827 11104
intro 11105
intro 11106
mp 10619 1617 1617
intro 11108
intro 11109
mp 10621 1617 11110
intro 11111
dne 11112
mp 10619 11107 11113
intro 11114
mp 10615 1617 1617
intro 11116
intro 11117
mp 10621 1617 11118
intro 11119
dne 11120
mp 10615 11115 11121
intro 11122
mp 10622 11123 1617
mp 10826 1617 11124
intro 11125
gen 11126
mp 10624 10819 11127
intro 11128
dne 11129
mp 10600 1617 11130
intro 11131
gen 11132
mp 10576 10593 11133
intro 11134
dne 11135
mp 10574 1617 11136
intro 11137
gen 11138
mp 10498 10563 11139
intro 11140
dne 11141
intro 11142
= 25 168
imp 11144 89
all 11145
imp 11146 89
imp 186 108
imp 11147 11148
spec 124 193 10761
spec 11149 17 11150
spec 102 1 1617
mp 102 11151 11152
mp 480 11153 1617
mp 337 11143 11154
intro 11155
intro 11156
gen 11157
mp 10517 10562 11158
mp 10501 10504 11159
intro 11160
intro 11161
intro 11162
gen 11163
gen 11164
gen 11165
gen 11166
mp 721 10492 11167
intro 11168
+ 527 5
= 11170 252
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 673 11175
imp 11176 89
+ 527 17
= 11178 252
imp 11179 89
all 11180
imp 11181 89
imp 11182 89
imp 517 11183
imp 11184 89
= 722 10602
imp 11186 89
all 11187
imp 11188 89
* 10602 1
+ 11190 112
= 11191 569
imp 11192 89
all 11193
imp 11194 89
imp 11195 89
imp 11189 11196
imp 11197 89
= 7 10602
imp 11199 89
all 11200
imp 11201 89
+ 11190 5
= 11203 569
imp 11204 89
all 11205
imp 11206 89
imp 11207 89
imp 11202 11208
imp 11209 89
imp 11210 1540
imp 11198 11211
* 10633 1
+ 11213 17
= 11214 576
imp 11215 89
all 11216
imp 11217 89
imp 11218 89
imp 10637 11219
imp 11220 89
= 7 10633
imp 11222 89
all 11223
imp 11224 89
+ 11213 5
= 11226 576
imp 11227 89
all 11228
imp 11229 89
imp 11230 89
imp 11225 11231
imp 11232 89
imp 11233 104
imp 11221 11234
all 11235
= 644 747
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 643 11241
imp 11242 89
= 362 747
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 360 11248
imp 11249 89
imp 11250 104
imp 11243 11251
all 11252
all 11253
spec 663 127 1617
spec 11254 237 11255
spec 11236 5 11256
spec 11212 1 11257
+ 10607 5
= 569 11259
imp 11260 89
all 11261
imp 11262 89
imp 11263 89
imp 11202 11264
imp 11265 89
imp 11266 11210
* 571 1
+ 11268 5
= 11269 576
imp 11270 89
all 11271
imp 11272 89
imp 11273 89
imp 575 11274
imp 11275 89
imp 585 11276
all 11277
= 747 244
imp 11279 89
all 11280
imp 11281 89
imp 11282 89
imp 242 11283
imp 11284 89
= 376 747
imp 11286 89
all 11287
imp 11288 89
imp 11289 89
imp 242 11290
imp 11291 89
imp 11285 11292
all 11293
all 11294
spec 668 127 1617
spec 11295 112 11296
spec 11278 17 11297
spec 11267 5 11298
mp 526 11299 1617
mp 11185 11258 11300
spec 11267 1 11298
mp 681 11302 1617
mp 11177 11301 11303
intro 11304
intro 11305
gen 11306
gen 11307
gen 11308
gen 11309
gen 11310
mp 688 11169 11311
intro 11312
mp 242 1617 1617
intro 11314
intro 11315
mp 250 1617 11316
intro 11317
dne 11318
mp 242 1617 11319
mp 248 1617 1617
intro 11321
intro 11322
mp 250 1617 11323
intro 11324
dne 11325
spec 11180 1 1617
* 485 5
+ 11328 17
= 11329 1
subst 3947 127 244 1617 4504
= 11329 42
= 527 518
spec 66 238 1617
spec 11333 1 11334
refl 376
law 11336
subst 11332 375 243 11335 11337
subst 11330 244 127 11331 11338
mp 377 11327 11339
intro 11340
mp 11182 1617 11341
intro 11342
gen 11343
mp 247 11326 11344
intro 11345
dne 11346
mp 380 11320 11347
intro 11348
intro 11349
gen 11350
gen 11351
gen 11352
gen 11353
mp 669 11313 11354
intro 11355
imp 630 89
all 11357
+ 625 17
= 626 11359
= 2453 5728
= 127 112
imp 11361 11362
spec 4496 17 4497
spec 11363 625 11364
+ 8169 127
= 11366 1
= 569 1
* 620 1
+ 11369 112
+ 8169 112
= 11370 11371
imp 337 1540
imp 121 11373
spec 214 5 1617
spec 11374 1 11375
= 722 620
imp 11377 89
all 11378
imp 11379 89
= 619 846
imp 11381 89
all 11382
imp 11383 89
+ 1086 112
= 11385 569
+ 11369 127
= 11387 569
imp 11388 204
imp 11386 11389
imp 11384 11390
= 3556 1889
imp 11392 89
all 11393
imp 11394 89
+ 1209 127
= 11396 576
* 846 1
+ 11398 252
= 11399 576
imp 11400 204
imp 11397 11401
imp 11395 11402
all 11403
= 4457 3247
imp 11405 89
all 11406
imp 11407 89
+ 5276 252
= 11409 747
* 1889 1
+ 11411 17
= 11412 747
imp 11413 204
imp 11410 11414
imp 11408 11415
all 11416
all 11417
= 619 3286
imp 11419 89
all 11420
imp 11421 89
+ 3248 112
= 11423 780
* 3247 1
+ 11425 17
= 11426 780
imp 11427 204
imp 11424 11428
imp 11422 11429
all 11430
all 11431
all 11432
all 4425
spec 638 252 1617
spec 11434 127 11435
spec 11433 17 11436
spec 11418 112 11437
spec 11404 1 11438
spec 11391 5 11439
mp 11380 11440 1617
mp 630 11441 1617
mp 627 11442 1617
mp 108 11376 11443
= 3556 846
imp 11445 89
all 11446
imp 11447 89
= 11366 569
= 11370 569
imp 11450 337
imp 11449 11451
imp 11448 11452
= 4457 1889
imp 11454 89
all 11455
imp 11456 89
+ 1209 252
= 11458 576
+ 11398 127
= 11460 576
imp 11461 204
imp 11459 11462
imp 11457 11463
all 11464
= 4470 3247
imp 11466 89
all 11467
imp 11468 89
+ 5276 569
= 11470 747
imp 11471 11414
imp 11469 11472
all 11473
all 11474
spec 11433 112 11436
spec 11475 17 11476
spec 11465 5 11477
spec 11453 1 11478
mp 624 11479 1617
mp 627 11480 1617
mp 630 11481 1617
mp 204 11444 11482
subst 1500 5 1 11483 4654
subst 4661 1 5 11484 4663
refl 11359
law 11486
subst 11372 5 1 11485 11487
= 1 11385
refl 629
law 11490
subst 11489 629 252 1617 11491
subst 11368 629 11359 11488 11492
subst 11367 252 11359 11493 1617
mp 11360 11365 11494
mp 8045 1617 11495
intro 11496
gen 11497
mp 11358 1617 11498
intro 11499
dne 11500
mp 37 1617 11501
intro 11502
gen 11503
mp 647 1617 11504
intro 11505
dne 11506
intro 11507
mp 655 1617 1617
intro 11509
intro 11510
mp 657 1617 11511
intro 11512
dne 11513
mp 655 11508 11514
intro 11515
mp 360 1617 1617
intro 11517
intro 11518
mp 657 1617 11519
intro 11520
dne 11521
mp 360 11516 11522
intro 11523
mp 658 11524 1617
intro 11525
mp 648 1617 1617
intro 11527
intro 11528
mp 650 1617 11529
intro 11530
dne 11531
mp 648 11526 11532
intro 11533
intro 4795
intro 11535
mp 650 1617 11536
intro 11537
dne 11538
mp 643 11534 11539
intro 11540
mp 651 11541 1617
intro 11542
intro 11543
gen 11544
gen 11545
gen 11546
gen 11547
mp 664 11356 11548
intro 11549
s 11366
+ 11551 1
= 11552 11366
imp 11553 89
all 11554
imp 11555 89
spec 181 626 1617
+ 11385 1
= 11558 11366
imp 11559 89
all 11560
imp 11561 89
= 11552 11385
imp 11563 89
all 11564
imp 11565 89
+ 8513 252
s 11567
+ 11568 1
* 846 17
+ 11570 127
= 11569 11571
imp 11572 89
all 11573
imp 11574 89
+ 11571 1
= 11576 5
imp 11577 89
all 11578
imp 11579 89
= 11569 5
imp 11581 89
all 11582
imp 11583 89
imp 11580 11584
imp 11575 11585
* 1889 127
+ 11587 569
s 11588
+ 11589 1
= 11590 17
imp 11591 89
all 11592
imp 11593 89
= 11590 5
imp 11595 89
all 11596
imp 11597 89
imp 108 11598
imp 11594 11599
all 11600
s 626
spec 125 11602 1617
spec 11601 629 11603
spec 11586 626 11604
+ 8169 620
+ 11606 1
= 11607 11385
imp 11608 89
all 11609
imp 11610 89
= 11552 11606
imp 11612 89
all 11613
imp 11614 89
+ 8513 846
= 11569 11616
imp 11617 89
all 11618
imp 11619 89
+ 11616 1
= 11621 5
imp 11622 89
all 11623
imp 11624 89
imp 11625 11584
imp 11620 11626
+ 625 618
spec 11601 11628 11603
spec 11627 629 11629
+ 8169 618
+ 11631 1
= 11632 11606
imp 11633 89
all 11634
imp 11635 89
= 11552 11631
imp 11637 89
all 11638
imp 11639 89
+ 8513 620
= 11569 11641
imp 11642 89
all 11643
imp 11644 89
+ 11641 1
= 11646 5
imp 11647 89
all 11648
imp 11649 89
imp 11650 11584
imp 11645 11651
+ 625 356
spec 11601 11653 11603
spec 11652 11628 11654
= 11602 11653
= 11551 1
imp 11657 11584
spec 110 11602 1617
spec 11658 11653 11659
= 1 11631
addS 625 112
law 11662
refl 11653
law 11664
subst 11661 11653 11602 11663 11665
mp 11656 11660 11666
mp 11640 11655 11667
+ 8169 1
= 11669 8169
imp 11670 89
all 11671
imp 11672 89
+ 8513 1
= 11674 8513
imp 11675 89
all 11676
imp 11677 89
+ 8513 5
= 11646 11679
imp 11680 89
all 11681
imp 11682 89
imp 3564 11683
imp 11678 11684
+ 11587 1
= 11686 11587
imp 11687 89
all 11688
imp 11689 89
+ 11587 17
+ 11691 1
+ 11587 5
= 11692 11693
imp 11694 89
all 11695
imp 11696 89
imp 108 11697
imp 11690 11698
all 11699
+ 9668 1
= 11701 112
imp 11702 89
all 11703
imp 11704 89
+ 9668 17
+ 11706 1
= 11707 135
imp 11708 89
all 11709
imp 11710 89
imp 108 11711
imp 11705 11712
all 11713
all 11714
spec 144 625 1617
spec 11715 625 11716
spec 11700 356 11717
spec 11685 618 11718
spec 92 625 1617
mp 11673 11719 11720
mp 624 11721 1617
mp 11636 11668 11722
mp 11615 11630 11723
+ 1086 1
= 11725 11385
imp 11726 89
all 11727
imp 11728 89
= 11607 1086
imp 11730 89
all 11731
imp 11732 89
= 11621 11570
imp 11734 89
all 11735
imp 11736 89
+ 11570 1
= 11738 5
imp 11739 89
all 11740
imp 11741 89
imp 11742 11625
imp 11737 11743
+ 11587 1889
+ 11745 1
= 11746 17
imp 11747 89
all 11748
imp 11749 89
= 11746 5
imp 11751 89
all 11752
imp 11753 89
imp 108 11754
imp 11750 11755
all 11756
spec 125 11628 1617
spec 11757 628 11758
spec 11744 629 11759
* 620 168
+ 11761 1
= 11762 1086
imp 11763 89
all 11764
imp 11765 89
= 11607 11761
imp 11767 89
all 11768
imp 11769 89
* 846 356
= 11621 11771
imp 11772 89
all 11773
imp 11774 89
+ 11771 1
= 11776 5
imp 11777 89
all 11778
imp 11779 89
imp 11780 11625
imp 11775 11781
* 618 6
spec 11757 11783 11758
spec 11782 628 11784
= 11628 11783
= 11606 1
imp 11787 11625
spec 110 11628 1617
spec 11788 11783 11789
= 1 11761
mulS 618 5
law 11792
refl 11783
law 11794
subst 11791 11783 11628 11793 11795
mp 11786 11790 11796
mp 11770 11785 11797
= 11776 1209
imp 11799 89
all 11800
imp 11801 89
imp 4536 11802
imp 8512 11803
= 4470 1889
imp 11805 89
all 11806
imp 11807 89
* 1889 17
+ 11809 1
= 11810 5276
imp 11811 89
all 11812
imp 11813 89
imp 108 11814
imp 11808 11815
all 11816
= 9568 112
imp 11818 89
all 11819
imp 11820 89
* 3247 17
+ 11822 1
= 11823 148
imp 11824 89
all 11825
imp 11826 89
imp 108 11827
imp 11821 11828
all 11829
all 11830
spec 157 618 1617
spec 11831 618 11832
spec 11817 6 11833
spec 11804 1 11834
mp 8508 11835 8546
mp 186 11836 1617
mp 11766 11798 11837
mp 11733 11760 11838
= 629 629
spec 11727 17 1617
mp 11840 11841 11491
intro 11842
mp 11729 11839 11843
mp 11611 11724 11844
mp 11566 11605 11845
= 629 626
= 11385 1
imp 11848 11580
spec 110 629 1617
spec 11849 626 11850
= 1 11366
refl 626
law 11853
subst 11852 626 252 1617 11854
subst 11848 252 626 11855 1617
mp 11847 11851 11856
mp 11562 11846 11857
mp 11556 11557 11858
intro 11859
mp 186 11860 8827
intro 11861
dne 11862
intro 11863
intro 11864
intro 11865
gen 11866
gen 11867
gen 11868
gen 11869
gen 11870
gen 11871
mp 639 11550 11872
intro 11873
imp 4661 89
spec 210 1 1617
spec 209 5 11876
imp 345 337
spec 206 5 1617
spec 11878 1 11879
mp 200 11880 1617
mp 204 11877 11881
imp 1540 121
spec 110 5 1617
spec 11883 1 11884
subst 4661 1 5 1617 4663
mp 104 11885 11886
mp 108 1617 11887
intro 11888
mp 11875 11882 11889
intro 11890
gen 11891
gen 11892
mp 617 11874 11893
intro 11894
+ 5 243
= 11896 127
spec 10756 243 1617
* 5 485
+ 17 11899
= 11900 1
spec 5978 243 5979
subst 11901 244 127 11331 11902
mp 11897 11898 11903
intro 11904
mp 10758 1617 11905
intro 11906
gen 11907
mp 247 11326 11908
intro 11909
dne 11910
intro 11911
gen 11912
gen 11913
gen 11914
gen 11915
mp 614 11895 11916
intro 11917
s 4449
* 11919 1
* 10602 17
s 11921
= 11920 11922
imp 11923 89
all 11924
imp 11925 89
imp 950 11926
all 11927
imp 11928 89
all 11929
imp 204 425
imp 302 11931
all 11932
* 6 569
s 11934
* 11935 1
* 9267 17
s 11937
= 11936 11938
imp 11939 89
all 11940
imp 11941 89
imp 480 11942
all 11943
imp 11944 89
all 11945
imp 11946 89
imp 11933 11947
imp 417 11948
spec 499 17 1617
spec 11949 5 11950
mp 550 11951 1617
mp 557 11952 1617
+ 10607 112
= 5 11954
imp 11955 89
all 11956
imp 11957 89
imp 11958 89
imp 11189 11959
imp 11960 89
imp 756 10279
imp 740 11962
all 11963
all 11964
imp 11965 89
imp 11961 11966
imp 11967 89
imp 11968 89
all 11969
imp 11970 89
s 11328
* 484 252
+ 11973 17
* 11972 11974
+ 252 11975
= 11976 519
imp 11977 89
all 11978
imp 11979 89
imp 11980 89
imp 517 11981
imp 11982 89
* 10633 112
s 11984
* 10632 576
+ 11986 127
* 11985 11987
+ 576 11988
= 11989 578
imp 11990 89
all 11991
imp 11992 89
imp 11993 89
imp 575 11994
imp 11995 89
imp 585 11996
imp 568 11997
all 11998
all 11999
imp 12000 89
imp 11983 12001
imp 12002 89
s 375
* 237 127
+ 12005 5
* 12004 12006
+ 127 12007
spec 11969 12008 1617
= 25 484
imp 12010 89
all 12011
imp 12012 89
imp 121 6195
spec 175 5 1617
spec 12014 237 12015
= 128 484
imp 12017 89
all 12018
imp 12019 89
= 25 127
imp 12021 89
all 12022
imp 12023 89
imp 1647 121
imp 4366 12025
imp 108 692
imp 2695 12027
all 12028
spec 125 5 1617
spec 12029 112 12030
spec 12026 237 12031
mp 12024 12032 1617
+ 9170 1
= 12034 484
imp 12035 89
all 12036
imp 12037 89
= 128 9170
imp 12039 89
all 12040
imp 12041 89
* 51 252
= 1285 12043
imp 12044 89
all 12045
imp 12046 89
+ 12043 1
= 12048 5
imp 12049 89
all 12050
imp 12051 89
imp 12052 1647
imp 12047 12053
spec 5559 8640 5560
spec 12054 237 12055
= 112 8640
imp 1612 1647
spec 110 112 1617
spec 12058 8640 12059
= 1 9170
spec 56 112 1617
refl 8640
law 12063
subst 12061 8640 112 12062 12064
mp 12057 12060 12065
mp 12042 12056 12066
= 12048 625
imp 12068 89
all 12069
imp 12070 89
imp 1647 12071
imp 4330 12072
= 289 620
imp 12074 89
all 12075
imp 12076 89
+ 8255 1
= 12078 1086
imp 12079 89
all 12080
imp 12081 89
imp 108 12082
imp 12077 12083
all 12084
= 12078 148
imp 12086 89
all 12087
imp 12088 89
imp 108 12089
imp 550 12090
all 12091
all 12092
spec 157 51 1617
spec 12093 168 12094
spec 12085 112 12095
spec 12073 112 12096
spec 293 17 1617
mp 4326 12097 12098
mp 3645 12099 3690
mp 12038 12067 12100
mp 12020 12033 12101
mp 12013 12016 12102
mp 517 1617 12103
* 1 12006
+ 12105 127
* 12106 238
+ 12107 5
= 12008 12108
spec 11978 12106 1617
s 527
* 12111 11974
+ 252 12112
* 1 11974
+ 12114 252
* 12115 485
+ 12116 17
= 12113 12117
s 11190
* 10601 569
+ 12120 5
* 12119 12121
+ 569 12122
* 1 12121
+ 12124 569
* 12125 10602
+ 12126 5
= 12123 12127
all 12128
s 11213
* 10632 17
+ 12131 5
* 12130 12132
+ 17 12133
* 1 12132
+ 12135 17
* 12136 10633
+ 12137 5
= 12134 12138
all 12139
all 12140
spec 512 237 1617
spec 12141 127 12142
spec 12129 5 12143
spec 12118 1 12144
mp 12109 12110 12145
intro 12146
mp 11980 12104 12147
intro 12148
mp 11983 1617 12149
= 11268 11988
imp 12151 89
all 12152
imp 12153 89
* 9830 1
= 12155 5
imp 12156 89
all 12157
imp 12158 89
+ 747 5
= 12160 9867
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 9866 12165
imp 12166 89
imp 12159 12167
imp 9874 12168
+ 12120 112
* 11922 12170
= 169 9876
imp 12172 89
all 12173
imp 12174 89
+ 9881 17
= 780 12176
imp 12177 89
all 12178
imp 12179 89
imp 12180 89
imp 12175 12181
imp 12182 89
* 9876 1
= 12184 5
imp 12185 89
all 12186
imp 12187 89
+ 780 5
= 12189 12176
imp 12190 89
all 12191
imp 12192 89
imp 12193 89
imp 12175 12194
imp 12195 89
imp 12188 12196
imp 12183 12197
all 12198
= 169 10384
imp 12200 89
all 12201
imp 12202 89
+ 10389 17
= 1860 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 12203 12209
imp 12210 89
* 10384 1
= 12212 5
imp 12213 89
all 12214
imp 12215 89
+ 1860 5
= 12217 12204
imp 12218 89
all 12219
imp 12220 89
imp 12221 89
imp 12203 12222
imp 12223 89
imp 12216 12224
imp 12211 12225
all 12226
all 12227
= 1306 519
imp 12229 89
all 12230
imp 12231 89
imp 12232 89
imp 517 12233
imp 12234 89
+ 1306 5
= 12236 519
imp 12237 89
all 12238
imp 12239 89
imp 12240 89
imp 517 12241
imp 12242 89
imp 531 12243
imp 12235 12244
all 12245
all 12246
all 12247
spec 545 569 1617
spec 12248 252 12249
spec 12228 5 12250
spec 12199 1 12251
spec 12169 12171 12252
mp 585 12253 1617
= 11268 11985
imp 12255 89
all 12256
imp 12257 89
* 846 576
s 12259
* 12260 127
s 12261
= 12155 12262
imp 12263 89
all 12264
imp 12265 89
* 12262 5
= 12155 12267
imp 12268 89
all 12269
imp 12270 89
imp 12266 12271
= 12184 17
imp 12273 89
all 12274
imp 12275 89
= 12184 69
imp 12277 89
all 12278
imp 12279 89
imp 12276 12280
all 12281
spec 322 11919 1617
spec 12282 11922 12283
spec 12272 12170 12284
* 6 576
s 12286
* 12287 1
= 12288 12262
imp 12289 89
all 12290
imp 12291 89
imp 1340 12292
spec 12293 5 1617
mp 568 12294 1617
mp 12258 12285 12295
mp 12154 12254 12296
intro 12297
intro 12298
gen 12299
gen 12300
mp 12000 12150 12301
intro 12302
mp 12003 12009 12303
intro 12304
mp 11971 1617 12305
intro 12306
gen 12307
mp 11930 11953 12308
intro 12309
dne 12310
intro 12311
intro 12312
intro 12313
gen 12314
gen 12315
gen 12316
gen 12317
mp 609 11918 12318
intro 12319
mp 517 1617 1617
intro 12321
intro 12322
mp 525 1617 12323
intro 12324
dne 12325
mp 517 1617 12326
mp 523 1617 1617
intro 12328
intro 12329
mp 525 1617 12330
intro 12331
dne 12332
+ 569 17
= 12334 11954
imp 12335 89
all 12336
imp 12337 89
= 11190 17
imp 12339 89
all 12340
+ 576 112
+ 10638 127
= 12342 12343
imp 12344 89
all 12345
imp 12346 89
* 8 10602
+ 12348 112
= 12334 12349
spec 12345 8 1617
* 18 10633
+ 12352 127
= 5728 12353
* 5 10602
+ 12355 112
= 1 576
refl 569
law 12358
subst 12357 569 12356 1617 12359
* 17 10633
+ 12361 127
+ 12362 1
= 12363 12353
* 10633 5
= 1 12365
refl 11190
law 12367
subst 12366 11190 17 1617 12368
subst 1481 17 11190 12369 4703
+ 12362 12365
= 12371 1
* 127 252
* 1 12373
* 5 12373
+ 253 112
+ 12375 12376
+ 5 12377
+ 4561 12378
+ 12374 12379
+ 1 12380
= 1 12353
= 12353 1
+ 12375 253
+ 5 12384
+ 4561 12385
+ 12374 12386
+ 1 12387
+ 12388 112
* 252 569
* 5 12390
* 17 12390
+ 12392 8046
+ 17 12393
+ 992 12394
+ 12391 12395
+ 5 12396
+ 12397 127
= 12398 1
+ 12387 112
+ 1 12400
+ 12396 127
+ 5 12402
= 12403 8
= 12402 1
+ 12386 112
+ 12374 12406
+ 12395 127
+ 12391 12408
+ 12391 1
= 12409 12410
= 12408 1
+ 12385 112
+ 4561 12413
+ 12394 127
+ 992 12415
+ 992 1
= 12416 12417
= 12415 1
+ 12384 112
+ 5 12420
+ 12393 127
+ 17 12422
= 12423 25
+ 12393 1
+ 8046 1
+ 12392 12426
= 12425 12427
* 569 576
* 112 12429
+ 12430 5
+ 12431 1
+ 12430 8
= 12432 12433
all 12434
spec 23 12375 1617
spec 12435 253 12436
spec 12428 112 12437
refl 12421
law 12439
subst 12424 12420 12377 12438 12440
+ 12394 1
+ 17 12425
= 12442 12443
+ 112 8
= 159 12445
all 12446
spec 23 5 1617
spec 12447 12384 12448
spec 12444 112 12449
subst 12419 12421 12378 12441 12450
refl 12414
law 12452
subst 12418 12413 12378 12451 12453
+ 12395 1
+ 992 12442
= 12455 12456
* 17 576
+ 12458 5
+ 12459 1
+ 12458 8
= 12460 12461
all 12462
spec 23 4561 1617
spec 12463 12385 12464
spec 12457 112 12465
subst 12412 12414 12379 12454 12466
refl 12407
law 12468
subst 12411 12406 12379 12467 12469
+ 12396 1
+ 12391 12455
= 12471 12472
* 17 12429
+ 12474 5
+ 12475 1
+ 12474 8
= 12476 12477
all 12478
spec 23 12374 1617
spec 12479 12386 12480
spec 12473 112 12481
subst 12405 12407 12380 12470 12482
refl 12401
law 12484
subst 12404 12400 12380 12483 12485
+ 12397 1
+ 5 12471
= 12487 12488
spec 23 1 1617
spec 22 12387 12490
spec 12489 112 12491
subst 12399 12401 12381 12486 12492
= 12353 2453
= 12352 1
+ 12373 252
+ 51 12496
* 13 12497
+ 5 17
+ 12390 569
+ 51 12500
* 12499 12501
= 12502 1
+ 12374 4561
+ 1 12504
+ 12505 12385
+ 12391 992
+ 5 12507
+ 12508 12394
= 12509 1
+ 12504 12385
+ 1 12511
+ 12507 12394
+ 5 12513
= 12514 8
+ 12507 1
+ 12391 12417
= 12516 12517
spec 12479 4561 12480
spec 12518 12385 12519
refl 12512
law 12521
subst 12515 12511 12387 12520 12522
+ 12508 1
+ 5 12516
= 12524 12525
spec 22 12504 12490
spec 12526 12385 12527
subst 12510 12512 12388 12523 12528
* 1 12497
* 5 12497
+ 12530 12531
* 5 12501
* 17 12501
+ 12533 12534
= 12535 1
+ 12505 12531
+ 12508 12534
= 12538 12524
= 12534 1
* 5 51
* 5 12496
+ 12541 12542
* 17 12500
+ 5744 12544
= 12545 1
+ 5 12542
+ 17 12544
= 12548 25
+ 12390 1
* 17 12550
+ 12392 70
= 12551 12552
* 112 8
+ 148 311
= 12554 12555
all 12556
spec 74 5 1617
spec 12557 12373 12558
spec 12553 252 12559
refl 12547
law 12561
subst 12549 12542 12384 12560 12562
+ 1 12544
= 12545 12564
refl 12543
law 12566
subst 12565 12541 5 7259 12567
subst 12546 12547 12385 12563 12568
= 5737 5745
spec 12557 51 12558
spec 12570 12496 12571
subst 12540 12543 12385 12569 12572
refl 12537
law 12574
subst 12539 12531 12385 12573 12575
+ 1 12534
= 12535 12577
= 12533 1
* 1 12496
+ 52 12580
* 5 12500
+ 12541 12582
= 12583 1
+ 1 12580
+ 5 12582
= 12586 8
* 5 12550
+ 12391 59
= 12588 12589
spec 74 1 1617
spec 73 12373 12591
spec 12590 252 12592
refl 12585
law 12594
subst 12587 12580 12504 12593 12595
+ 1 12582
= 12583 12597
spec 53 1 1617
refl 12581
law 12600
subst 12598 52 1 12599 12601
subst 12584 12585 12505 12596 12602
* 5 289
+ 12541 59
= 12604 12605
spec 73 51 12591
spec 12606 12496 12607
subst 12579 12581 12505 12603 12608
refl 12532
law 12610
subst 12578 12530 12505 12609 12611
subst 12536 12537 12506 12576 12612
* 12499 1
+ 59 70
= 12614 12615
spec 80 1 1617
spec 79 5 12617
spec 12616 12497 12618
subst 12503 12532 12506 12613 12619
subst 12503 12506 12388 12529 12620
* 13 10602
* 12499 10633
= 12623 12614
= 10633 1
+ 12496 51
+ 12500 51
= 12627 1
+ 51 252
+ 12373 12629
+ 12390 289
+ 51 12550
= 12631 12632
+ 12429 8
+ 12429 1
+ 5 12635
= 12634 12636
all 12637
spec 34 12373 1617
spec 12638 51 12639
spec 12633 252 12640
+ 12373 3210
+ 569 51
+ 12390 12643
= 12644 12550
+ 1 569
= 1341 12646
spec 15 252 1617
spec 12647 51 12648
refl 12642
law 12650
subst 12645 3210 12629 12649 12651
+ 12500 1
+ 12390 1341
= 12653 12654
+ 12429 5
+ 12656 1
= 12657 12634
all 12658
spec 23 12373 1617
spec 12659 252 12660
spec 12655 51 12661
subst 12628 12642 12630 12652 12662
subst 12628 12630 12497 12641 12663
s 12496
= 1 12627
+ 12496 0
s 12667
+ 12500 0
s 12669
= 12670 193
add0 12496
law 12672
refl 12668
law 12674
subst 12671 12667 12496 12673 12675
addS 12496 0
law 12677
subst 12628 12668 12665 12676 12678
refl 12626
law 12680
subst 12666 12626 12665 12679 12681
= 10633 193
= 10632 1
* 3168 252
* 12629 569
= 12686 1
+ 252 12373
spec 12647 12373 12648
+ 12043 12373
* 51 569
+ 12691 12390
+ 1 12390
= 12692 12693
spec 56 252 1617
refl 12690
law 12696
subst 12694 12043 252 12695 12697
* 12629 1
+ 55 3735
= 12699 12700
* 3702 1
+ 55 59
= 12702 12703
all 12704
spec 80 51 1617
spec 12705 127 12706
spec 12701 252 12707
subst 12687 12690 12688 12698 12708
subst 12687 12688 12496 12689 12709
= 10632 1936
refl 10601
law 12712
subst 12711 618 3168 3227 12713
subst 12684 12685 12496 12710 12714
refl 10602
law 12716
subst 12683 10601 12496 12715 12717
subst 12625 12665 12626 12682 12718
subst 12625 12626 12497 12664 12719
refl 12622
law 12721
subst 12624 10602 12497 12720 12722
= 12352 10638
spec 5978 1 5979
refl 12348
law 12726
subst 12724 8 13 12725 12727
subst 12495 12622 12498 12723 12728
subst 12495 12498 12388 12621 12729
refl 12349
law 12731
subst 12494 12348 12388 12730 12732
subst 12383 12389 12381 12493 12733
subst 12382 12349 12381 12734 12732
+ 12378 12505
+ 8046 127
+ 12392 12737
+ 17 12738
+ 12739 12508
= 12740 1
+ 4561 12377
+ 12374 12742
+ 1 12743
+ 5 12744
+ 992 12738
+ 12391 12746
+ 5 12747
+ 17 12748
= 12749 1
+ 5 12743
+ 1 12751
+ 17 12747
+ 5 12753
= 12754 8
= 12753 1
+ 5 12742
+ 12374 12757
+ 17 12746
+ 12391 12759
= 12760 12410
+ 17 12417
+ 992 25
= 12762 12763
+ 5 113
= 12445 12765
all 12766
spec 34 5 1617
spec 12767 4561 12768
spec 12764 12377 12769
refl 12758
law 12771
subst 12761 12757 12379 12770 12772
+ 17 12410
+ 12391 25
= 12774 12775
spec 12767 12374 12768
spec 12776 12742 12777
subst 12756 12758 12380 12773 12778
refl 12752
law 12780
subst 12755 12751 12380 12779 12781
spec 12767 1 12768
spec 32 12743 12783
subst 12750 12752 12381 12782 12784
+ 12377 12505
+ 5 12786
+ 12738 12508
+ 17 12788
= 12789 25
= 12788 1
+ 4561 12376
+ 12374 12792
+ 1 12793
+ 12375 12794
+ 992 12737
+ 12391 12796
+ 5 12797
+ 12392 12798
= 12799 1
+ 12375 12793
+ 1 12801
+ 12392 12797
+ 5 12803
= 12804 8
= 12803 1
+ 12375 12792
+ 12374 12807
+ 12392 12796
+ 12391 12809
= 12810 12410
+ 12392 12417
+ 12392 1
+ 992 12813
= 12812 12814
+ 12430 1
+ 5 12816
= 12433 12817
all 12818
spec 34 12375 1617
spec 12819 4561 12820
spec 12815 12376 12821
refl 12808
law 12823
subst 12811 12807 12742 12822 12824
+ 12392 12410
+ 12391 12813
= 12826 12827
spec 12819 12374 12820
spec 12828 12792 12829
subst 12806 12808 12743 12825 12830
refl 12802
law 12832
subst 12805 12801 12743 12831 12833
+ 12392 8
+ 5 12813
= 12835 12836
spec 12819 1 12820
spec 12837 12793 12838
subst 12800 12802 12744 12834 12839
+ 12376 12505
+ 12375 12841
+ 12737 12508
+ 12392 12843
= 12844 12813
= 12843 1
+ 4561 112
+ 12374 12847
+ 1 12848
+ 253 12849
+ 992 127
+ 12391 12851
+ 5 12852
+ 8046 12853
= 12854 1
+ 253 12848
+ 1 12856
+ 8046 12852
+ 5 12858
= 12859 8
= 12858 1
+ 253 12847
+ 12374 12862
+ 8046 12851
+ 12391 12864
= 12865 12410
+ 8046 12417
+ 992 12426
= 12867 12868
+ 8882 8
+ 8882 1
+ 5 12871
= 12870 12872
all 12873
spec 34 253 1617
spec 12874 4561 12875
spec 12869 112 12876
refl 12863
law 12878
subst 12866 12862 12792 12877 12879
+ 8046 12410
+ 12391 12426
= 12881 12882
spec 12874 12374 12875
spec 12883 12847 12884
subst 12861 12863 12793 12880 12885
refl 12857
law 12887
subst 12860 12856 12793 12886 12888
+ 8046 8
+ 5 12426
= 12890 12891
spec 12874 1 12875
spec 12892 12848 12893
subst 12855 12857 12794 12889 12894
+ 112 12505
+ 253 12896
+ 127 12508
+ 8046 12898
= 12899 12426
= 12898 1
+ 112 12504
+ 1 12902
+ 127 12507
+ 5 12904
= 12905 8
= 12904 1
+ 112 4561
+ 12374 12908
+ 127 992
+ 12391 12910
= 12911 12410
spec 2454 4561 2455
refl 12909
law 12914
subst 12912 12908 12847 12913 12915
+ 127 12410
+ 12391 128
= 12917 12918
+ 252 8
+ 5 1285
= 12920 12921
all 12922
spec 34 112 1617
spec 12923 12374 12924
spec 12919 4561 12925
subst 12907 12909 12848 12916 12926
refl 12903
law 12928
subst 12906 12902 12848 12927 12929
spec 12923 1 12924
spec 7566 12504 12931
subst 12901 12903 12849 12930 12932
refl 12897
law 12934
subst 12900 12896 12849 12933 12935
+ 12737 1
+ 8046 128
= 12937 12938
+ 8882 5
+ 12940 1
= 12941 12870
all 12942
spec 23 253 1617
spec 12943 112 12944
spec 12939 12505 12945
subst 12846 12897 12850 12936 12946
subst 12846 12850 12794 12895 12947
refl 12842
law 12949
subst 12845 12841 12794 12948 12950
+ 12738 1
+ 12392 12937
= 12952 12953
spec 12435 12376 12436
spec 12954 12505 12955
subst 12791 12842 12795 12951 12956
subst 12791 12795 12744 12840 12957
refl 12787
law 12959
subst 12790 12786 12744 12958 12960
+ 12739 1
+ 17 12952
= 12962 12963
spec 12447 12377 12448
spec 12964 12505 12965
subst 12741 12787 12745 12961 12966
subst 12741 12745 12381 12785 12967
+ 12378 11190
+ 12739 12365
= 12970 12962
= 12365 1
* 12497 1
* 12501 5
= 12974 1
* 12496 1
+ 55 12976
* 12500 5
+ 218 12978
= 12979 1
+ 1 12976
+ 5 12978
= 12982 8
= 12978 1
* 12373 1
+ 12985 3735
* 12390 5
+ 12987 3803
= 12988 1
+ 12374 3735
+ 12391 3803
= 12991 12410
spec 66 252 1617
spec 2758 1 12993
refl 12990
law 12995
subst 12992 3735 4561 12994 12996
+ 1 3803
= 12988 12998
= 12987 1
* 127 4561
* 252 992
= 13002 1
* 3716 252
* 253 1
* 5 3735
= 13005 13006
spec 85 127 7453
spec 13007 252 13008
* 3715 252
* 3734 569
= 13011 1936
= 3735 4561
spec 66 127 1617
spec 13013 1 13014
refl 13010
law 13016
subst 13012 3715 3716 13015 13017
= 1 13011
* 3803 1
* 569 59
= 13020 13021
all 13022
spec 86 127 1617
spec 13023 1 13024
spec 7466 252 13025
subst 13019 13010 13001 13026 13017
subst 13003 13010 13004 13018 13027
subst 13003 13004 12374 13009 13028
* 127 3735
* 252 3803
= 13031 3735
refl 13030
law 13033
subst 13032 3735 4561 12994 13034
* 12390 1
* 252 2538
= 13036 13037
spec 13023 252 13024
spec 13038 1 13039
subst 13000 13030 13001 13035 13040
subst 13000 13001 12374 13029 13041
refl 12986
law 13043
subst 12999 12985 12374 13042 13044
subst 12989 12990 12504 12997 13045
* 12500 1
+ 13036 2538
= 13047 13048
* 12656 1
* 12429 1
+ 13051 59
= 13050 13052
all 13053
spec 80 12373 1617
spec 13054 252 13055
spec 13049 1 13056
subst 12984 12986 12504 13046 13057
refl 12981
law 13059
subst 12983 12976 12504 13058 13060
+ 1 12978
= 12979 13062
spec 56 1 1617
refl 12977
law 13065
subst 13063 55 1 13064 13066
subst 12980 12981 12505 13061 13067
* 12501 1
+ 55 13047
= 13069 13070
spec 12705 12496 12706
spec 13071 1 13072
subst 12975 12977 12505 13068 13073
= 12365 64
subst 13075 10602 12497 12720 12368
subst 12972 12973 12505 13074 13076
refl 12969
law 13078
subst 12971 11190 12505 13077 13079
+ 1 12365
= 12371 13081
= 12362 1
= 12362 2453
= 12361 1
= 12361 70
refl 12355
law 13087
subst 13086 10602 12497 12720 13088
subst 13085 12531 12385 12573 13089
refl 12356
law 13091
subst 13084 12355 12385 13090 13092
subst 13083 12413 12378 12451 13093
+ 12356 11190
refl 13095
law 13096
subst 13082 12356 12378 13094 13097
subst 12372 12969 12736 13080 13098
subst 12372 12736 12381 12968 13099
subst 12372 12381 12349 12735 13100
subst 12364 11190 17 12370 13101
subst 12354 12356 569 12360 13102
mp 12350 12351 13103
intro 13104
mp 12347 1617 13105
intro 13106
gen 13107
mp 12341 1617 13108
intro 13109
dne 13110
mp 12338 1617 13111
intro 13112
gen 13113
mp 522 12333 13114
intro 13115
dne 13116
mp 536 12327 13117
intro 13118
intro 13119
intro 13120
gen 13121
gen 13122
gen 13123
gen 13124
gen 13125
mp 546 12320 13126
intro 13127
* 723 1524
+ 112 13129
= 13130 1
* 5 112
* 1 13132
* 1 5857
* 112 112
* 17 13135
* 1 13136
+ 17 5857
+ 5 13138
+ 13137 13139
+ 13134 13140
+ 13133 13141
+ 64 13142
* 5 1524
+ 13144 112
* 13145 618
+ 13146 17
= 1 13147
= 13147 1
+ 13137 13138
+ 13134 13150
+ 13133 13151
+ 64 13152
+ 13153 5
* 5 9021
* 112 127
* 5 13156
* 127 127
* 112 13158
* 5 13159
+ 112 13156
+ 13160 13161
+ 13157 13162
+ 13155 13163
+ 5847 13164
+ 13165 17
= 13166 1
+ 13152 5
+ 64 13168
+ 13164 17
+ 5847 13170
= 13171 5856
= 13170 1
+ 13151 5
+ 13133 13174
+ 13163 17
+ 13155 13176
+ 13155 1
= 13177 13178
= 13176 1
+ 13150 5
+ 13134 13181
+ 13162 17
+ 13157 13183
+ 13157 1
= 13184 13185
= 13183 1
+ 13138 5
+ 13137 13188
+ 13161 17
+ 13160 13190
+ 13160 1
= 13191 13192
= 13190 1
+ 5 5857
+ 17 13195
+ 112 25
+ 17 113
= 13197 13198
spec 7567 5 7568
spec 13199 5857 13200
+ 5857 5
+ 17 13202
+ 13156 17
+ 112 13204
= 13205 113
+ 13156 1
+ 1 13156
= 13207 13208
spec 15 5857 1617
spec 13209 5 13210
refl 13203
law 13212
subst 13206 13202 13195 13211 13213
+ 13161 1
+ 112 13207
= 13215 13216
spec 7582 5857 7583
spec 13217 5 13218
subst 13194 13203 13196 13214 13219
subst 13194 13196 13139 13201 13220
refl 13189
law 13222
subst 13193 13188 13139 13221 13223
+ 13162 1
+ 13160 13215
= 13225 13226
* 252 252
* 127 13228
* 17 13229
+ 13230 5
+ 13231 1
+ 13230 8
= 13232 13233
all 13234
spec 23 13137 1617
spec 13235 13138 13236
spec 13227 5 13237
subst 13187 13189 13140 13224 13238
refl 13182
law 13240
subst 13186 13181 13140 13239 13241
+ 13163 1
+ 13157 13225
= 13243 13244
* 17 12373
+ 13246 5
+ 13247 1
+ 13246 8
= 13248 13249
all 13250
spec 23 13134 1617
spec 13251 13150 13252
spec 13245 5 13253
subst 13180 13182 13141 13242 13254
refl 13175
law 13256
subst 13179 13174 13141 13255 13257
+ 13164 1
+ 13155 13243
= 13259 13260
* 17 854
+ 13262 5
+ 13263 1
+ 13262 8
= 13264 13265
all 13266
spec 23 13133 1617
spec 13267 13151 13268
spec 13261 5 13269
subst 13173 13175 13142 13258 13270
refl 13169
law 13272
subst 13172 13168 13142 13271 13273
+ 13165 1
+ 5847 13259
= 13275 13276
+ 13202 1
+ 5857 8
= 13278 13279
all 13280
spec 23 64 1617
spec 13281 13152 13282
spec 13277 5 13283
subst 13167 13169 13143 13274 13284
= 13147 42
= 13146 1
+ 13134 17
+ 64 13288
* 13289 2407
+ 13157 112
+ 5847 13291
* 13292 3168
= 13293 1
+ 64 13133
+ 13295 13151
+ 5847 13155
+ 13297 1
+ 5847 13178
= 13298 13299
spec 13281 13133 13282
spec 13300 13151 13301
* 64 2407
* 13288 2407
+ 13303 13304
* 5847 3168
* 13291 3168
+ 13306 13307
= 13308 1
+ 13295 13304
+ 13297 13307
= 13311 13298
= 13307 1
+ 13134 13137
+ 13314 13138
+ 13157 13160
+ 13316 1
+ 13157 13192
= 13317 13318
spec 13251 13137 13252
spec 13319 13138 13320
* 13134 2407
* 17 2407
+ 13322 13323
* 13157 3168
* 112 3168
+ 13325 13326
= 13327 1
+ 13314 13323
+ 13316 13326
= 13330 13317
= 13326 1
+ 5744 5857
+ 3707 13156
= 13334 13208
refl 13333
law 13336
subst 13335 5744 17 5756 13337
spec 5761 112 5767
subst 13332 13333 13138 13338 13339
refl 13329
law 13341
subst 13331 13323 13138 13340 13342
+ 1 13326
= 13327 13344
= 13325 1
* 13134 51
* 13134 112
+ 13347 13348
* 13157 51
* 13157 127
+ 13350 13351
= 13352 1
+ 13134 13348
+ 13157 13351
= 13355 13185
= 13351 1
* 5857 112
* 1 13358
* 13156 127
* 5 13360
= 13361 59
* 13156 1
* 112 3715
= 13363 13364
all 7463
spec 86 17 1617
spec 13366 112 13367
spec 13365 112 13368
refl 13359
law 13370
subst 13362 13358 13136 13369 13371
* 13157 1
* 5 13363
= 13373 13374
spec 85 5857 7453
spec 13375 112 13376
subst 13357 13359 13137 13372 13377
refl 13354
law 13379
subst 13356 13348 13137 13378 13380
+ 1 13351
= 13352 13382
spec 53 13134 1617
refl 13349
law 13385
subst 13383 13347 13134 13384 13386
subst 13353 13354 13314 13381 13387
* 13157 289
+ 13350 13373
= 13389 13390
* 13246 8
* 13246 5
* 13246 1
+ 13393 13394
= 13392 13395
all 13396
spec 74 13134 1617
spec 13397 51 13398
spec 13391 112 13399
subst 13346 13349 13314 13388 13400
refl 13324
law 13402
subst 13345 13322 13314 13401 13403
subst 13328 13329 13315 13343 13404
* 13291 1
+ 13373 311
= 13406 13407
* 13247 1
+ 13394 59
= 13409 13410
all 13411
spec 80 13134 1617
spec 13412 17 13413
spec 13408 2407 13414
subst 13313 13324 13315 13405 13415
subst 13313 13315 13151 13321 13416
refl 13310
law 13418
subst 13312 13304 13151 13417 13419
+ 1 13307
= 13308 13421
= 13306 1
* 64 51
* 64 112
+ 13424 13425
* 5847 51
* 5847 127
+ 13427 13428
= 13429 1
+ 64 13425
+ 5847 13428
= 13432 5856
* 5847 1
* 5 70
= 13434 13435
spec 85 5 7453
spec 13436 112 13437
refl 13431
law 13439
subst 13433 13425 13133 13438 13440
+ 1 13428
= 13429 13442
spec 53 64 1617
refl 13426
law 13445
subst 13443 13424 64 13444 13446
subst 13430 13431 13295 13441 13447
* 5847 289
+ 13427 13434
= 13449 13450
* 5857 8
* 5857 5
* 5857 1
+ 13453 13454
= 13452 13455
all 13456
spec 74 64 1617
spec 13457 51 13458
spec 13451 112 13459
subst 13423 13426 13295 13448 13460
refl 13305
law 13462
subst 13422 13303 13295 13461 13463
subst 13309 13310 13296 13420 13464
* 13292 1
+ 13434 13406
= 13466 13467
* 13202 1
+ 13454 59
= 13469 13470
all 13471
spec 80 64 1617
spec 13472 13288 13473
spec 13468 2407 13474
subst 13294 13305 13296 13465 13475
subst 13294 13296 13153 13302 13476
* 13289 356
* 13292 618
= 13479 13466
refl 13478
law 13481
subst 13480 356 2407 2476 13482
* 1 618
= 13146 13484
= 13145 1
+ 64 13134
+ 13487 17
+ 5847 13157
+ 13489 1
+ 5847 13185
= 13490 13491
spec 13281 13134 13282
spec 13492 17 13493
= 13145 5728
= 13144 1
* 1 13195
* 5 25
+ 5847 59
= 13498 13499
spec 73 5 12591
spec 13500 5857 13501
= 13144 59
= 1524 1
= 1524 42
spec 3717 17 3718
refl 502
law 13507
subst 13505 406 5857 13506 13508
subst 13504 13202 13195 13211 13509
refl 505
law 13511
subst 13503 502 13195 13510 13512
subst 13496 13497 13487 13502 13513
refl 506
law 13515
subst 13495 505 13487 13514 13516
subst 13486 13488 13289 13494 13517
refl 507
law 13519
subst 13485 506 13289 13518 13520
subst 13287 13478 13290 13483 13521
subst 13287 13290 13153 13477 13522
refl 508
law 13524
subst 13286 507 13153 13523 13525
subst 13149 13154 13143 13285 13526
subst 13148 508 13143 13527 13525
+ 13137 13195
+ 13134 13529
+ 13133 13530
+ 64 13531
+ 17 13532
+ 17 13156
+ 13160 13534
+ 13157 13535
+ 13155 13536
+ 5847 13537
+ 112 13538
= 13539 1
+ 17 13531
+ 64 13541
+ 112 13537
+ 5847 13543
= 13544 5856
= 13543 1
+ 17 13530
+ 13133 13547
+ 112 13536
+ 13155 13549
= 13550 13178
= 13549 1
+ 17 13529
+ 13134 13553
+ 112 13535
+ 13157 13555
= 13556 13185
= 13555 1
+ 13137 13196
+ 112 13534
+ 13160 13560
= 13561 13192
refl 13559
law 13563
subst 13562 13196 13139 13201 13564
+ 112 13192
+ 13160 113
= 13566 13567
spec 7567 13137 7568
spec 13568 13195 13569
subst 13558 13559 13140 13565 13570
refl 13554
law 13572
subst 13557 13553 13140 13571 13573
+ 112 13185
+ 13157 113
= 13575 13576
spec 7567 13134 7568
spec 13577 13529 13578
subst 13552 13554 13141 13574 13579
refl 13548
law 13581
subst 13551 13547 13141 13580 13582
+ 112 13178
+ 13155 113
= 13584 13585
spec 7567 13133 7568
spec 13586 13530 13587
subst 13546 13548 13142 13583 13588
refl 13542
law 13590
subst 13545 13541 13142 13589 13591
+ 112 5856
+ 5847 113
= 13593 13594
spec 7567 64 7568
spec 13595 13531 13596
subst 13540 13542 13143 13592 13597
= 13130 113
= 13129 1
+ 1 1113
+ 51 13601
* 13602 13195
+ 5 7449
+ 51 13604
* 13605 13534
= 13606 1
+ 13133 13314
+ 64 13608
+ 13195 13609
+ 13155 13316
+ 5847 13611
+ 13534 13612
= 13613 1
+ 13137 5857
+ 13134 13615
+ 13133 13616
+ 64 13617
+ 5 13618
+ 13160 13156
+ 13157 13620
+ 13155 13621
+ 5847 13622
+ 17 13623
= 13624 1
+ 5 13617
+ 64 13626
+ 17 13622
+ 5847 13628
= 13629 5856
= 13628 1
+ 5 13616
+ 13133 13632
+ 17 13621
+ 13155 13634
= 13635 13178
= 13634 1
+ 5 13615
+ 13134 13638
+ 17 13620
+ 13157 13640
= 13641 13185
+ 17 13192
+ 13160 25
= 13643 13644
spec 12767 13137 12768
spec 13645 5857 13646
refl 13639
law 13648
subst 13642 13638 13529 13647 13649
+ 17 13185
+ 13157 25
= 13651 13652
spec 12767 13134 12768
spec 13653 13615 13654
subst 13637 13639 13530 13650 13655
refl 13633
law 13657
subst 13636 13632 13530 13656 13658
+ 17 13178
+ 13155 25
= 13660 13661
spec 12767 13133 12768
spec 13662 13616 13663
subst 13631 13633 13531 13659 13664
refl 13627
law 13666
subst 13630 13626 13531 13665 13667
+ 17 5856
+ 5847 25
= 13669 13670
spec 12767 64 12768
spec 13671 13617 13672
subst 13625 13627 13532 13668 13673
+ 5857 13609
+ 5 13675
+ 13156 13612
+ 17 13677
= 13678 25
= 13677 1
+ 5857 13608
+ 64 13681
+ 13156 13611
+ 5847 13683
= 13684 5856
= 13683 1
+ 5857 13314
+ 13133 13687
+ 13156 13316
+ 13155 13689
= 13690 13178
= 13689 1
+ 5857 13137
+ 13134 13693
+ 13156 13160
+ 13157 13695
= 13696 13185
spec 13209 13137 13210
refl 13694
law 13699
subst 13697 13693 13615 13698 13700
+ 13156 13185
+ 13157 13207
= 13702 13703
+ 12373 8
+ 12373 1
+ 5 13706
= 13705 13707
all 13708
spec 34 5857 1617
spec 13709 13134 13710
spec 13704 13137 13711
subst 13692 13694 13616 13701 13712
refl 13688
law 13714
subst 13691 13687 13616 13713 13715
+ 13156 13178
+ 13155 13207
= 13717 13718
spec 13709 13133 13710
spec 13719 13314 13720
subst 13686 13688 13617 13716 13721
refl 13682
law 13723
subst 13685 13681 13617 13722 13724
+ 13156 5856
+ 5847 13207
= 13726 13727
spec 13709 64 13710
spec 13728 13608 13729
subst 13680 13682 13618 13725 13730
refl 13676
law 13732
subst 13679 13675 13618 13731 13733
+ 13534 1
+ 17 13207
= 13735 13736
spec 12447 5857 12448
spec 13737 13609 13738
subst 13614 13676 13619 13734 13739
subst 13614 13619 13532 13674 13740
* 51 13195
* 13601 13195
+ 13742 13743
* 51 13534
* 13604 13534
+ 13745 13746
= 13747 1
+ 13195 13743
+ 13534 13746
= 13750 13735
= 13746 1
+ 13133 13137
+ 13487 13753
+ 13155 13160
+ 13489 13755
= 13756 1
+ 13134 13753
+ 64 13758
+ 13157 13755
+ 5847 13760
= 13761 5856
+ 13157 13178
+ 13155 13185
= 13763 13764
+ 13246 1
+ 5 13766
= 13249 13767
all 13768
spec 34 13134 1617
spec 13769 13133 13770
spec 13765 13137 13771
refl 13759
law 13773
subst 13762 13758 13608 13772 13774
spec 13492 13753 13493
subst 13757 13759 13609 13775 13776
* 1113 13195
+ 13497 13778
* 5 13534
* 7449 13534
+ 13780 13781
= 13782 1
+ 13487 13778
+ 13489 13781
= 13785 13490
= 13781 1
* 1113 5
* 1113 5857
+ 13788 13789
* 7449 17
* 7449 13156
+ 13791 13792
= 13793 1
+ 13133 13789
+ 13155 13792
= 13796 13178
= 13792 1
* 112 5857
* 1 13799
* 127 13156
* 5 13801
= 13802 59
= 13801 1
* 406 112
* 1523 127
= 13806 3716
refl 13805
law 13808
subst 13807 406 5857 13506 13809
= 1 13806
* 1523 1
* 127 311
= 13812 13813
spec 7467 17 7468
spec 13814 112 13815
subst 13811 13805 13799 13816 13809
subst 13804 13805 13358 13810 13817
subst 13804 13358 13136 13369 13818
refl 13800
law 13820
subst 13803 13799 13136 13819 13821
spec 7452 5857 7454
subst 13798 13800 13137 13822 13823
refl 13795
law 13825
subst 13797 13789 13137 13824 13826
+ 1 13792
= 13793 13828
= 13791 1
* 1 148
* 5 146
= 13832 59
spec 3717 5 3718
refl 13831
law 13835
subst 13833 148 13132 13834 13836
spec 7452 5 7454
subst 13830 13831 13133 13837 13838
refl 13790
law 13840
subst 13829 13788 13133 13839 13841
subst 13794 13795 13753 13827 13842
* 7449 25
+ 13791 7450
= 13844 13845
* 17 252
* 13847 8
* 13847 5
* 13847 1
+ 13849 13850
= 13848 13851
all 13852
spec 74 1113 1617
spec 13853 5 13854
spec 13846 5857 13855
subst 13787 13790 13753 13843 13856
refl 13784
law 13858
subst 13786 13778 13753 13857 13859
+ 1 13781
= 13782 13861
refl 13779
law 13863
subst 13862 13497 13487 13502 13864
subst 13783 13784 13754 13860 13865
* 13604 1
+ 59 7450
= 13867 13868
spec 79 1113 12617
spec 13869 13195 13870
subst 13752 13779 13754 13866 13871
subst 13752 13754 13609 13777 13872
refl 13749
law 13874
subst 13751 13743 13609 13873 13875
+ 1 13746
= 13747 13877
= 13745 1
* 51 5857
+ 218 13880
* 51 13156
+ 8255 13882
= 13883 1
+ 5 13880
+ 17 13882
= 13886 25
spec 56 5857 1617
refl 13885
law 13889
subst 13887 13880 5857 13888 13890
+ 1 13882
= 13883 13892
spec 56 5 1617
refl 13881
law 13895
subst 13893 218 5 13894 13896
subst 13884 13885 13195 13891 13897
* 51 25
+ 8255 55
= 13899 13900
* 51 8
+ 218 55
= 13902 13903
all 13904
spec 74 51 1617
spec 13905 5 13906
spec 13901 5857 13907
subst 13879 13881 13195 13898 13908
refl 13744
law 13910
subst 13878 13742 13195 13909 13911
subst 13748 13749 13610 13876 13912
* 13605 1
+ 55 13867
= 13914 13915
spec 12705 13601 12706
spec 13916 13195 13917
subst 13607 13744 13610 13913 13918
subst 13607 13610 13532 13741 13919
* 13602 502
* 13605 1524
= 13922 13914
refl 13921
law 13924
subst 13923 502 13195 13510 13925
* 1 1524
= 13129 13927
= 723 1
+ 13601 51
+ 13604 51
= 13931 1
+ 51 1113
+ 1 13933
+ 5 289
+ 51 8
= 13935 13936
spec 34 1 1617
spec 33 51 13938
spec 13937 1113 13939
+ 1113 51
+ 1 13941
+ 7449 51
+ 5 13943
= 13944 8
+ 7449 1
+ 1 7449
= 13946 13947
spec 15 1113 1617
spec 13948 51 13949
refl 13942
law 13951
subst 13945 13941 13933 13950 13952
+ 13604 1
+ 5 13946
= 13954 13955
spec 22 1113 12490
spec 13956 51 13957
subst 13932 13942 13934 13953 13958
subst 13932 13934 13602 13940 13959
s 13601
= 1 13931
+ 13601 0
s 13963
+ 13604 0
s 13965
= 13966 193
add0 13601
law 13968
refl 13964
law 13970
subst 13967 13963 13601 13969 13971
addS 13601 0
law 13973
subst 13932 13964 13961 13972 13974
refl 13930
law 13976
subst 13962 13930 13961 13975 13977
= 723 193
= 625 1
* 2407 1
* 3168 5
= 13982 1
+ 55 311
+ 218 1533
= 13985 1
+ 1 311
+ 5 1533
= 13988 8
refl 13987
law 13990
subst 13989 311 1113 3719 13991
= 13985 3723
refl 13984
law 13994
subst 13993 55 1 13064 13995
subst 13986 13987 13601 13992 13996
* 3168 1
+ 55 3715
= 13998 13999
spec 12705 112 12706
spec 14000 1 14001
subst 13983 13984 13601 13997 14002
= 625 64
refl 361
law 14005
subst 14004 356 2407 2476 14006
subst 13980 13981 13601 14003 14007
refl 501
law 14009
subst 13979 361 13601 14008 14010
subst 13929 13961 13930 13978 14011
subst 13929 13930 13602 13960 14012
refl 503
law 14014
subst 13928 501 13602 14013 14015
subst 13600 13921 13603 13926 14016
subst 13600 13603 13532 13920 14017
refl 504
law 14019
subst 13599 503 13532 14018 14020
subst 13131 13533 13143 13598 14021
subst 13131 13143 508 13528 14022
gen 14023
gen 14024
gen 14025
gen 14026
mp 513 13128 14027
intro 14028
imp 480 11926
all 14030
imp 14031 89
all 14032
imp 14033 89
imp 204 14034
all 14035
spec 14035 1 1617
spec 92 1 1617
mp 92 14037 14038
intro 14039
imp 360 11926
all 14041
imp 14042 89
all 14043
imp 14044 89
imp 436 14045
imp 14035 14046
all 14047
= 7 0
imp 14049 89
all 14050
imp 14051 89
imp 14052 491
all 14053
imp 14054 89
all 14055
imp 14056 89
imp 97 14057
ind 14035
s 4384
* 14060 1
* 238 0
s 14062
= 14061 14063
imp 14064 89
all 14065
imp 14066 89
imp 14052 14067
all 14068
spec 14055 0 1617
imp 97 186
imp 236 14071
spec 5020 0 5021
spec 14072 1 14073
mp 14052 14074 1617
mp 97 14075 4599
mp 180 5011 14076
intro 14077
dne 14078
intro 14079
gen 14080
mp 14069 14070 14081
intro 14082
intro 14083
mp 14058 14059 14084
spec 11149 5 11150
mp 102 14086 11152
mp 436 14087 1617
mp 204 1617 14088
* 10633 17
s 14090
= 11936 14091
imp 14092 89
all 14093
imp 14094 89
imp 4764 14095
all 14096
imp 14097 89
all 14098
imp 14099 89
* 441 5
= 14101 12119
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
all 14106
* 571 5
= 14108 12130
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
all 14113
imp 14114 89
imp 950 14115
imp 3645 14116
imp 10631 14117
imp 1266 14118
imp 4374 10677
imp 302 14120
all 14121
* 742 5
s 12155
= 14123 14124
imp 14125 89
all 14126
imp 14127 89
imp 14128 89
all 14129
imp 14130 89
imp 436 14131
imp 10758 14132
imp 14122 14133
imp 2435 14134
all 14135
= 59 747
imp 14137 89
all 14138
imp 14139 89
imp 421 14140
imp 302 14141
all 14142
* 775 5
* 9950 1
s 14145
= 14144 14146
imp 14147 89
all 14148
imp 14149 89
imp 14150 89
all 14151
imp 14152 89
imp 436 14153
imp 432 14154
imp 14143 14155
imp 2300 14156
all 14157
all 14158
spec 457 112 1617
spec 14159 17 14160
spec 14136 17 14161
spec 14119 5 14162
mp 417 14163 1617
mp 428 14164 1617
spec 92 17 1617
mp 2653 14165 14166
mp 797 14167 1617
* 12260 17
s 14169
= 12288 14170
imp 14171 89
all 14172
imp 14173 89
imp 4779 14174
all 14175
imp 14176 89
all 14177
imp 14178 89
= 7 846
imp 14180 89
all 14181
imp 14182 89
* 10902 1
* 10933 17
s 14185
= 14184 14186
imp 14187 89
all 14188
imp 14189 89
imp 14183 14190
all 14191
imp 14192 89
all 14193
imp 14194 89
* 127 14170
+ 14196 17
* 12260 14197
s 14198
= 12288 14199
imp 14200 89
all 14201
imp 14202 89
imp 4779 14203
all 14204
* 17 12119
+ 14206 1
spec 14193 14207 1617
* 775 1
= 14209 5
imp 14210 89
all 14211
imp 14212 89
s 12365
* 11985 14214
* 112 14214
+ 14216 5
* 10633 14217
s 14218
= 1 14199
* 12260 1
s 14221
* 127 14222
+ 14223 1
* 12260 14224
s 14225
* 12262 14222
= 14226 14227
* 10933 1
s 14229
* 5 14230
+ 14231 1
* 10933 14232
s 14233
* 10933 5
s 14235
* 14236 14230
= 14234 14237
all 14238
spec 468 10633 1617
spec 14239 112 14240
spec 14228 5 14241
refl 14219
law 14243
subst 14220 14219 14215 14242 14244
imp 3885 89
* 12262 14170
= 12288 14247
imp 14248 89
all 14249
imp 14250 89
* 10933 252
s 14252
= 14209 14253
imp 14254 89
all 14255
imp 14256 89
* 14253 5
= 14209 14258
imp 14259 89
all 14260
imp 14261 89
imp 14257 14262
= 12212 17
imp 14264 89
all 14265
imp 14266 89
= 12212 69
imp 14268 89
all 14269
imp 14270 89
imp 14267 14271
all 14272
* 193 569
s 14274
spec 322 14275 1617
spec 14273 11985 14276
spec 14263 14214 14277
= 14184 14253
imp 14279 89
all 14280
imp 14281 89
imp 1340 14282
spec 14283 1 1617
spec 209 127 11876
spec 325 1 1617
spec 324 127 14286
mp 4779 14287 1617
mp 1651 14285 14288
mp 14246 14289 1617
mp 1532 14284 14290
mp 12292 14278 14291
mp 14251 1617 14292
intro 14293
* 10933 112
s 14295
* 14253 14296
= 14184 14297
imp 14298 89
all 14299
imp 14300 89
subst 4661 1 127 1617 4663
* 846 747
s 14303
* 14304 1
= 14305 5
imp 14306 89
all 14307
imp 14308 89
* 14214 11985
= 1 14247
* 12262 1
* 1 12262
= 14312 14313
spec 66 11985 1617
spec 14314 14214 14315
refl 14215
law 14317
subst 14311 14215 14310 14316 14318
* 9920 1
= 14320 14170
imp 14321 89
all 14322
imp 14323 89
= 14305 14296
imp 14325 89
all 14326
imp 14327 89
* 14296 5
= 14305 14329
imp 14330 89
all 14331
imp 14332 89
imp 14328 14333
* 1889 780
s 14335
* 14336 1
= 14337 17
imp 14338 89
all 14339
imp 14340 89
= 14337 69
imp 14342 89
all 14343
imp 14344 89
imp 14341 14345
all 14346
spec 322 9891 1617
spec 14347 14214 14348
spec 14334 11985 14349
* 9891 17
= 14351 14214
spec 14322 17 1617
mp 14352 14353 1617
intro 14354
mp 14324 14350 14355
subst 14309 14310 14215 14319 14356
subst 14301 127 1 14302 14357
mp 14251 1617 14358
intro 14359
mp 14246 14294 14360
intro 14361
dne 14362
subst 14213 14215 14219 14245 14363
intro 14364
gen 14365
mp 14205 14208 14366
intro 14367
mp 14195 1617 14368
intro 14369
gen 14370
mp 14104 1617 14371
intro 14372
dne 14373
mp 14179 1617 14374
intro 14375
gen 14376
mp 14107 14168 14377
intro 14378
dne 14379
mp 14100 1617 14380
intro 14381
gen 14382
mp 14033 14089 14383
intro 14384
dne 14385
intro 14386
intro 14387
gen 14388
mp 14048 14085 14389
mp 14036 14040 14390
intro 14391
intro 14392
gen 14393
gen 14394
mp 500 14029 14395
intro 14396
s 148
* 17 14398
+ 14399 5
* 112 14400
s 14401
= 14402 1
* 17 17
* 5 14404
* 1 14405
+ 4076 5847
+ 14406 14407
+ 51 14408
s 406
* 14410 14398
= 1 14411
= 14411 1
+ 51 5847
+ 51 4076
* 14414 14415
+ 51 5857
+ 51 13132
* 14417 14418
= 14419 1
+ 14406 5847
+ 14415 14421
* 5 13136
+ 14423 5857
+ 14418 14424
= 14425 1
+ 4076 14421
+ 51 14427
+ 13132 14424
+ 51 14429
= 14430 289
+ 14423 1
+ 13132 14432
+ 13132 1
+ 14423 14434
= 14433 14435
+ 9021 8
+ 9021 1
+ 5 14438
= 14437 14439
all 14440
spec 34 4076 1617
spec 14441 14406 14442
spec 14436 5847 14443
refl 14428
law 14445
subst 14431 14427 14408 14444 14446
+ 14418 1
+ 51 14434
= 14448 14449
+ 3702 1
= 14451 13936
all 14452
spec 23 51 1617
spec 14453 4076 14454
spec 14450 14421 14455
subst 14426 14428 14409 14447 14456
* 51 14415
* 5847 14415
+ 14458 14459
* 51 14418
* 5857 14418
+ 14461 14462
= 14463 1
+ 14415 14459
+ 14418 14462
= 14466 14448
= 14462 1
+ 5847 14406
spec 5860 14406 5861
* 5847 4076
+ 13427 14471
* 5857 51
* 5857 13132
+ 14473 14474
= 14475 1
+ 5847 14471
+ 5857 14474
= 14478 5858
= 14474 1
* 1 14404
* 5 14481
* 5 13135
* 17 14483
= 14484 1
* 64 14404
spec 13436 14404 13437
* 59 14404
* 69 13135
* 1 13135
= 14489 14490
= 70 4076
spec 66 5 1617
spec 14492 1 14493
refl 14488
law 14495
subst 14491 59 64 14494 14496
= 1 14489
* 148 1
* 112 59
= 14499 14500
all 14501
spec 86 5 1617
spec 14502 1 14503
spec 84 14404 14504
subst 14498 14488 14482 14505 14496
subst 14485 14488 14486 14497 14506
subst 14485 14486 14406 14487 14507
* 17 4076
* 5 14509
* 112 13132
* 17 14511
= 14512 70
= 14511 1
* 4076 17
* 13132 1
* 5 311
= 14516 14517
spec 85 17 7453
spec 14518 17 14519
* 70 17
* 148 112
= 14522 1113
refl 14521
law 14524
subst 14523 70 4076 5732 14525
= 1 14522
spec 13366 1 13367
spec 14501 17 14528
subst 14527 14521 14509 14529 14525
subst 14514 14521 14515 14526 14530
subst 14514 14515 14481 14520 14531
refl 14510
law 14533
subst 14513 14509 14481 14532 14534
* 17 311
= 13454 14536
spec 14502 17 14503
spec 14537 4076 14538
subst 14480 14510 14482 14535 14539
subst 14480 14482 14406 14508 14540
refl 14477
law 14542
subst 14479 14471 14406 14541 14543
+ 1 14474
= 14475 14545
spec 53 5847 1617
refl 14472
law 14548
subst 14546 13427 5847 14547 14549
subst 14476 14477 14469 14544 14550
* 5857 289
+ 14473 13454
= 14552 14553
* 13156 8
* 13156 5
+ 14556 13363
= 14555 14557
all 14558
spec 74 5847 1617
spec 14559 51 14560
spec 14554 4076 14561
subst 14468 14472 14469 14551 14562
subst 14468 14469 14421 14470 14563
refl 14465
law 14565
subst 14467 14459 14421 14564 14566
+ 1 14462
= 14463 14568
= 14461 1
* 51 51
* 51 4076
+ 14571 14572
* 51 13132
+ 14571 14574
= 14575 1
+ 51 14572
+ 51 14574
= 14578 289
spec 56 4076 1617
refl 14577
law 14581
subst 14579 14572 4076 14580 14582
+ 1 14574
= 14575 14584
spec 56 51 1617
refl 14573
law 14587
subst 14585 14571 51 14586 14588
subst 14576 14577 14415 14583 14589
* 51 289
+ 14571 55
= 14591 14592
spec 13905 51 13906
spec 14593 4076 14594
subst 14570 14573 14415 14590 14595
refl 14460
law 14597
subst 14569 14458 14415 14596 14598
subst 14464 14465 14422 14567 14599
* 14417 1
+ 55 13454
= 14601 14602
spec 12705 5847 12706
spec 14603 14415 14604
subst 14420 14460 14422 14600 14605
subst 14420 14422 14409 14457 14606
* 14414 459
* 14417 14398
= 14609 14601
= 14398 1
+ 4076 51
+ 1 13132
= 14434 14613
spec 15 4076 1617
spec 14614 51 14615
s 4076
+ 13132 51
= 1 14618
= 14618 1
+ 4076 0
s 14621
+ 13132 0
s 14623
= 14624 193
add0 4076
law 14626
refl 14622
law 14628
subst 14625 14621 4076 14627 14629
addS 4076 0
law 14631
subst 14620 14622 14617 14630 14632
refl 14612
law 14634
subst 14619 14612 14617 14633 14635
= 14398 193
refl 459
law 14638
subst 14637 70 4076 5732 14639
subst 14611 14617 14612 14636 14640
subst 14611 14612 14415 14616 14641
refl 14608
law 14643
subst 14610 459 14415 14642 14644
* 1 14398
= 14411 14646
= 14410 1
+ 5847 51
spec 5860 51 5861
s 5847
+ 5857 51
= 1 14652
= 14652 1
+ 5847 0
s 14655
+ 5857 0
s 14657
= 14658 193
add0 5847
law 14660
refl 14656
law 14662
subst 14659 14655 5847 14661 14663
addS 5847 0
law 14665
subst 14654 14656 14651 14664 14666
refl 14649
law 14668
subst 14653 14649 14651 14667 14669
= 14410 193
refl 464
law 14672
subst 14671 69 5847 5851 14673
subst 14648 14651 14649 14670 14674
subst 14648 14649 14414 14650 14675
refl 465
law 14677
subst 14647 464 14414 14676 14678
subst 14413 14608 14416 14645 14679
subst 14413 14416 14409 14607 14680
subst 14412 465 14409 14681 14678
+ 14408 51
+ 13132 5857
+ 14423 14684
+ 14685 51
= 14686 1
+ 51 14407
+ 14406 14688
+ 14423 289
+ 51 14432
= 14690 14691
* 17 13159
+ 14693 8
+ 14693 1
+ 5 14695
= 14694 14696
all 14697
spec 34 14406 1617
spec 14698 51 14699
spec 14692 14407 14700
+ 14407 51
+ 14406 14702
+ 14684 51
+ 14423 14704
= 14705 14432
= 14704 1
+ 4076 14414
+ 13132 289
= 14709 14449
spec 14441 51 14442
spec 14710 5847 14711
+ 4076 14649
+ 13132 14652
= 14714 14434
refl 14713
law 14716
subst 14715 14649 14414 14650 14717
+ 14684 1
+ 13132 5858
= 14719 14720
+ 9021 5
+ 14722 1
= 14723 14437
all 14724
spec 23 4076 1617
spec 14725 5847 14726
spec 14721 51 14727
subst 14707 14713 14708 14718 14728
subst 14707 14708 14688 14712 14729
refl 14703
law 14731
subst 14706 14702 14688 14730 14732
+ 14685 1
+ 14423 14719
= 14734 14735
+ 14693 5
+ 14737 1
= 14738 14694
all 14739
spec 23 14406 1617
spec 14740 14407 14741
spec 14736 51 14742
subst 14687 14703 14689 14733 14743
subst 14687 14689 14409 14701 14744
s 14408
= 1 14686
+ 14408 0
s 14748
+ 14685 0
s 14750
= 14751 193
add0 14408
law 14753
refl 14749
law 14755
subst 14752 14748 14408 14754 14756
addS 14408 0
law 14758
subst 14687 14749 14746 14757 14759
refl 14683
law 14761
subst 14747 14683 14746 14760 14762
= 14402 193
= 14401 1
* 1 5847
+ 14766 5
+ 1 14767
* 17 14768
* 5 5857
+ 14770 17
+ 5 14771
* 112 14772
= 14773 1
* 17 14767
+ 70 14775
* 112 14771
+ 148 14777
= 14778 1
+ 4076 14775
+ 13132 14777
= 14781 14434
= 14777 1
* 17 14766
+ 14784 69
* 112 14770
+ 14786 406
= 14787 1
+ 14406 69
+ 14423 406
= 14790 14432
refl 14789
law 14792
subst 14791 69 5847 5851 14793
= 14787 5967
= 14786 1
* 17 5847
* 1 14797
* 5 13799
= 14799 59
= 13799 1
* 5847 17
spec 14537 17 14538
* 69 17
= 13805 1113
refl 14804
law 14806
subst 14805 69 5847 5851 14807
= 1 13805
* 406 1
* 112 70
= 14810 14811
spec 13366 5 13367
spec 14812 17 14813
subst 14809 14804 14797 14814 14807
subst 14801 14804 14802 14808 14815
subst 14801 14802 14405 14803 14816
refl 14798
law 14818
subst 14800 14797 14405 14817 14819
* 4076 5847
spec 14518 5847 14519
* 70 5847
* 148 5857
= 14824 13134
refl 14823
law 14826
subst 14825 70 4076 5732 14827
= 1 14824
spec 14501 5847 14528
subst 14829 14823 14784 14830 14827
subst 14796 14823 14821 14828 14831
subst 14796 14821 14798 14822 14832
subst 14796 14798 14406 14820 14833
refl 14785
law 14835
subst 14795 14784 14406 14834 14836
subst 14788 14789 14421 14794 14837
+ 14770 1
* 112 14839
+ 14786 311
= 14840 14841
spec 5765 14766 5766
spec 14842 5 14843
subst 14783 14785 14421 14838 14844
refl 14780
law 14846
subst 14782 14775 14421 14845 14847
+ 1 14777
= 14778 14849
refl 14776
law 14851
subst 14850 70 4076 5732 14852
subst 14779 14780 14427 14848 14853
spec 5765 1 5766
spec 12556 14767 14855
subst 14774 14776 14427 14854 14856
subst 14774 14427 14408 14444 14857
= 14401 311
= 14400 1
+ 14767 1
+ 14771 5
= 14862 1
+ 14766 13
+ 14770 8
+ 5 14839
= 14865 14866
* 17 13156
+ 14868 8
+ 14868 1
+ 5 14870
= 14869 14871
all 14872
spec 34 14766 1617
spec 14873 1 14874
spec 14867 5 14875
+ 14766 8
+ 14770 18
= 14878 14839
refl 14877
law 14880
subst 14879 8 13 12725 14881
+ 14771 1
+ 14770 25
= 14883 14884
+ 14868 5
+ 14886 1
= 14887 14869
all 14888
spec 23 14766 1617
spec 14889 5 14890
spec 14885 1 14891
subst 14863 14877 14864 14882 14892
subst 14863 14864 14768 14876 14893
= 14400 13
= 14399 1
* 5 14415
* 17 14418
= 14898 1
+ 5 14766
spec 5978 14766 5979
* 5 4076
+ 12541 14902
* 17 13132
+ 5744 14904
= 14905 1
+ 5 14902
+ 17 14904
= 14908 25
= 14904 1
* 64 17
spec 13436 17 13437
* 59 17
* 69 112
= 14914 1113
refl 14913
law 14916
subst 14915 59 64 14494 14917
= 1 14914
spec 84 17 14504
subst 14919 14913 14902 14920 14917
subst 14910 14913 14911 14918 14921
subst 14910 14911 14766 14912 14922
refl 14907
law 14924
subst 14909 14902 14766 14923 14925
+ 1 14904
= 14905 14927
refl 14903
law 14929
subst 14928 12541 5 7259 14930
subst 14906 14907 14900 14926 14931
spec 12570 4076 12571
subst 14899 14903 14900 14932 14933
subst 14899 14900 14767 14901 14934
= 14399 70
refl 460
law 14937
subst 14936 459 14415 14642 14938
subst 14896 14897 14767 14935 14939
refl 461
law 14941
subst 14895 460 14767 14940 14942
subst 14860 14861 14768 14894 14943
refl 462
law 14945
subst 14859 461 14768 14944 14946
subst 14765 14769 14408 14858 14947
refl 463
law 14949
subst 14764 462 14408 14948 14950
subst 14403 14746 14683 14763 14951
subst 14403 14683 14409 14745 14952
subst 14403 14409 465 14682 14953
gen 14954
gen 14955
gen 14956
mp 469 14397 14957
intro 14958
* 9267 5
* 9891 1
s 14961
= 14960 14962
imp 14963 89
all 14964
imp 14965 89
imp 14966 89
all 14967
imp 14968 89
= 58 252
imp 14970 89
all 14971
spec 10630 193 1617
spec 293 1 1617
mp 293 14973 14974
= 113 127
imp 14976 89
all 14977
imp 14978 89
imp 692 186
imp 4110 14980
spec 5020 17 5021
spec 14981 112 14982
+ 193 5
= 14984 17
spec 478 5 1617
+ 6 17
= 14987 1
+ 51 13
+ 168 5
= 1 14990
= 14990 1
+ 5955 5
= 14993 1
+ 51 18
= 14995 289
refl 13936
law 14997
subst 14996 8 13 12725 14998
+ 5955 1
+ 51 25
= 15000 15001
spec 14453 5 14454
spec 15002 1 15003
subst 14994 13936 14989 14999 15004
= 14990 13
refl 7
law 15007
subst 15006 6 3702 5998 15008
subst 14992 14451 14989 15005 15009
subst 14991 7 14989 15010 15008
+ 289 5
spec 14453 1 14454
spec 14452 5 15013
= 14987 42
refl 14984
law 15016
subst 15015 193 289 1638 15017
subst 14988 15012 14989 15014 15018
subst 14988 14989 7 15011 15019
subst 14988 7 17 1617 15020
mp 14985 14986 15021
intro 15022
mp 480 14983 15023
mp 14979 15024 1617
mp 950 14975 15025
* 10780 5
s 14320
= 15027 15028
imp 15029 89
all 15030
imp 15031 89
imp 15032 89
all 15033
imp 15034 89
* 9267 1
* 9266 9266
* 9266 15037
s 15038
= 15036 15039
imp 15040 89
all 15041
= 289 9266
imp 15043 89
all 15044
imp 15045 89
spec 404 437 1617
= 289 625
imp 15048 89
all 15049
imp 15050 89
imp 302 15051
imp 4330 15052
spec 309 168 1617
spec 15053 252 15054
mp 4326 15055 12098
mp 2435 15056 1617
mp 15046 15047 15057
* 620 747
s 15059
* 15060 5
s 14305
= 15061 15062
imp 15063 89
all 15064
imp 15065 89
imp 15066 89
all 15067
imp 15068 89
* 618 17
* 618 10779
* 15070 15071
+ 15072 5
* 10780 15073
= 15074 15028
imp 15075 89
all 15076
imp 15077 89
* 356 9266
* 3401 15079
+ 15080 1
spec 15067 15081 1617
* 9267 15081
* 9891 15080
s 15084
= 15083 15085
spec 15076 15080 1617
= 15074 1
* 9267 15080
+ 15089 15036
* 10780 15072
+ 15091 15027
= 15092 1
+ 15089 15039
* 10779 10779
* 10779 15095
s 15096
+ 15091 15097
= 15098 1
* 570 15080
s 15100
+ 15089 15101
* 9829 15072
s 15103
+ 15091 15104
= 15105 1
+ 9267 570
* 15107 15080
s 15108
+ 10780 9829
* 15110 15072
s 15111
* 1 15072
s 15113
= 15112 15114
= 1 9920
= 9920 1
+ 356 168
* 15118 569
s 15119
+ 618 356
* 15121 576
s 15122
= 15123 1
+ 9266 570
s 15125
= 1 15110
+ 10780 1
+ 10779 1
s 15129
= 15128 15130
spec 11 9266 1617
spec 15131 570 15132
refl 15107
law 15134
subst 15127 15107 15126 15133 15135
= 15123 193
* 15121 1
+ 628 361
= 15138 15139
+ 620 5
* 15141 1
+ 11369 59
= 15142 15143
all 15144
spec 80 356 1617
spec 15145 168 15146
spec 15140 569 15147
refl 15120
law 15149
subst 15137 15119 15125 15148 15150
subst 15124 15126 15107 15136 15151
s 2764
= 9920 15153
+ 356 17
s 15155
= 1 15121
addS 356 17
law 15158
refl 15118
law 15160
subst 15157 15118 15156 15159 15161
= 620 193
+ 618 112
= 1 15164
refl 15155
law 15166
subst 15165 15155 127 1617 15167
refl 618
law 15169
subst 15163 127 15155 15168 15170
subst 3167 15156 15118 15162 15171
refl 9891
law 15173
subst 15154 618 15118 15172 15174
subst 15117 15120 15107 15152 15175
subst 15116 9891 15107 15176 15174
refl 15109
law 15178
subst 15115 15107 9891 15177 15179
+ 15089 15100
s 15181
+ 15091 15103
s 15183
= 15184 193
= 1 15111
* 15110 1
* 10780 1
* 9829 1
+ 15188 15189
= 15187 15190
+ 15060 5
* 15192 1
* 15060 1
+ 15194 59
= 15193 15195
all 15196
spec 80 9267 1617
spec 15197 570 15198
spec 15191 15080 15199
refl 15108
law 15201
subst 15186 15108 15181 15200 15202
refl 15182
law 15204
subst 15185 15181 15108 15203 15205
addS 15089 15100
law 15207
subst 15106 15182 15109 15206 15208
subst 15106 15109 15085 15180 15209
+ 15091 193
= 15098 15211
= 1 15103
= 15103 1
* 168 3401
* 569 15079
* 15215 15216
* 576 15071
* 1 15218
= 15219 15096
* 356 15070
= 1 15221
= 15221 1
* 356 4396
* 356 17
* 618 15225
= 15226 628
refl 15224
law 15228
subst 15227 4396 569 1617 15229
+ 14770 13132
+ 5847 15231
+ 5 15232
= 1 15226
= 15226 1
+ 5 5847
* 2407 15236
* 3168 13138
= 15238 1
+ 15236 15231
+ 13138 1
+ 17 5858
= 15241 15242
spec 12447 5847 12448
spec 15243 15231 15244
* 51 15236
* 112 15236
+ 15246 15247
* 51 13138
* 127 13138
+ 15249 15250
= 15251 1
+ 15236 15247
+ 13138 15250
= 15254 15241
= 15250 1
+ 13132 14770
+ 1 9021
= 14438 15258
spec 15 13132 1617
spec 15259 14770 15260
* 112 5847
+ 148 15262
* 127 5857
+ 146 15264
= 15265 1
+ 13132 15262
+ 9021 15264
= 15268 14438
= 15264 1
* 5 406
* 17 1523
= 15272 70
refl 15271
law 15274
subst 15273 406 5857 13506 15275
* 13132 17
* 9021 1
* 17 3715
= 15278 15279
spec 14502 112 14503
spec 15280 17 15281
* 148 17
* 146 112
= 15284 1113
refl 15283
law 15286
subst 15285 148 13132 13834 15287
= 1 15284
* 146 1
* 127 70
= 15290 15291
spec 7467 5 7468
spec 15292 17 15293
subst 15289 15283 15262 15294 15287
subst 15270 15283 15277 15288 15295
subst 15270 15277 15271 15282 15296
subst 15270 15271 14770 15276 15297
refl 15267
law 15299
subst 15269 15262 14770 15298 15300
+ 1 15264
= 15265 15302
refl 15263
law 15304
subst 15303 148 13132 13834 15305
subst 15266 15267 15257 15301 15306
* 127 25
+ 146 3715
= 15308 15309
spec 3738 5 3739
spec 15310 5847 15311
subst 15256 15263 15257 15307 15312
subst 15256 15257 15231 15261 15313
refl 15253
law 15315
subst 15255 15247 15231 15314 15316
+ 1 15250
= 15251 15318
= 15249 1
* 51 5847
+ 218 15321
+ 8255 13880
= 15323 1
+ 5 15321
+ 17 13880
= 15326 25
spec 56 5847 1617
refl 15325
law 15329
subst 15327 15321 5847 15328 15330
+ 1 13880
= 15323 15332
refl 15322
law 15334
subst 15333 218 5 13894 15335
subst 15324 15325 15236 15331 15336
spec 13901 5847 13907
subst 15320 15322 15236 15337 15338
refl 15248
law 15340
subst 15319 15246 15236 15339 15341
subst 15252 15253 15240 15317 15342
spec 14000 15236 14001
subst 15239 15248 15240 15343 15344
subst 15239 15240 15233 15245 15345
* 2407 4396
* 3168 15225
= 15348 13998
= 15225 1
* 5955 5
* 2407 17
= 15352 1
+ 218 69
+ 8255 406
= 15355 1
+ 5 69
+ 17 406
= 15358 25
refl 15357
law 15360
subst 15359 69 5847 5851 15361
= 15355 5967
refl 15354
law 15364
subst 15363 218 5 13894 15365
subst 15356 15357 15236 15362 15366
= 13981 13984
spec 12705 17 12706
spec 15368 5 15369
subst 15353 15354 15236 15367 15370
= 15225 4076
refl 4396
law 15373
subst 15372 168 5955 7550 15374
subst 15350 15351 15236 15371 15375
refl 15347
law 15377
subst 15349 4396 15236 15376 15378
* 1 15225
= 15226 15380
subst 15381 356 2407 2476 15229
subst 15235 15347 15237 15379 15382
subst 15235 15237 15233 15346 15383
subst 15234 15224 15233 15384 15229
+ 5 13132
* 5955 15386
+ 17 9021
* 2407 15388
= 15389 1
+ 5847 14770
+ 15386 15391
+ 5857 14868
+ 15388 15393
= 15394 1
+ 13132 15391
+ 5 15396
+ 9021 15393
+ 17 15398
= 15399 25
= 15398 1
+ 5847 15257
+ 9021 14868
+ 5857 15403
= 15404 5858
refl 15402
law 15406
subst 15405 15257 15231 15261 15407
+ 9021 5858
+ 5857 14438
= 15409 15410
+ 854 8
+ 854 1
+ 5 15413
= 15412 15414
all 15415
spec 34 13132 1617
spec 15416 5847 15417
spec 15411 14770 15418
subst 15401 15402 15232 15408 15419
refl 15397
law 15421
subst 15400 15396 15232 15420 15422
+ 15388 1
+ 17 14438
= 15424 15425
spec 12447 13132 12448
spec 15426 15391 15427
subst 15395 15397 15233 15423 15428
* 51 15386
* 17 15386
+ 15430 15431
* 51 15388
* 112 15388
+ 15433 15434
= 15435 1
+ 15386 15431
+ 15388 15434
= 15438 15424
= 15434 1
+ 69 14904
* 112 9021
+ 406 15442
= 15443 1
+ 5847 14904
+ 5857 15442
= 15446 5858
= 15442 1
* 5847 112
spec 14537 112 14538
* 406 127
= 15451 3716
refl 14914
law 15453
subst 15452 69 5847 5851 15454
= 1 15451
spec 14812 112 14813
subst 15456 14914 14904 15457 15454
subst 15448 14914 15449 15455 15458
subst 15448 15449 14770 15450 15459
refl 15445
law 15461
subst 15447 14904 14770 15460 15462
+ 1 15442
= 15443 15464
refl 15441
law 15466
subst 15465 69 5847 5851 15467
subst 15444 15445 15391 15463 15468
* 112 25
+ 406 311
= 15470 15471
spec 5765 5 5766
spec 15472 13132 15473
subst 15440 15441 15391 15469 15474
refl 15437
law 15476
subst 15439 15431 15391 15475 15477
+ 1 15434
= 15435 15479
= 15433 1
+ 218 14574
* 51 9021
+ 8255 15483
= 15484 1
+ 5 14574
+ 17 15483
= 15487 25
spec 56 13132 1617
refl 15486
law 15490
subst 15488 14574 13132 15489 15491
+ 1 15483
= 15484 15493
refl 15482
law 15495
subst 15494 218 5 13894 15496
subst 15485 15486 15386 15492 15497
spec 13901 13132 13907
subst 15481 15482 15386 15498 15499
refl 15432
law 15501
subst 15480 15430 15386 15500 15502
subst 15436 15437 15392 15478 15503
spec 15368 15386 15369
subst 15390 15432 15392 15504 15505
subst 15390 15392 15233 15429 15506
* 5955 3401
* 2407 15070
= 15509 13981
= 15070 1
* 2407 5
* 3168 17
= 15513 1
+ 218 148
+ 8255 146
= 15516 1
+ 5 148
+ 17 146
= 15519 25
refl 15518
law 15521
subst 15520 148 13132 13834 15522
+ 1 146
= 15516 15524
refl 15515
law 15526
subst 15525 218 5 13894 15527
subst 15517 15518 15386 15523 15528
spec 14000 5 14001
subst 15514 15515 15386 15529 15530
= 15070 4076
refl 3401
law 15533
subst 15532 356 2407 2476 15534
subst 15511 15512 15386 15531 15535
refl 15508
law 15537
subst 15510 3401 15386 15536 15538
* 1 15070
= 15221 15540
refl 15215
law 15542
subst 15541 168 5955 7550 15543
subst 15223 15508 15387 15539 15544
subst 15223 15387 15233 15507 15545
subst 15223 15233 15224 15385 15546
subst 15223 15224 9266 15230 15547
subst 15222 15215 9266 15548 15543
* 10779 1
= 15550 15096
= 1 15218
= 15218 1
* 3776 9266
* 576 618
* 15555 10779
* 1 10779
= 15556 15557
spec 2765 356 2766
refl 15554
law 15560
subst 15558 3776 9266 15559 15561
= 1 15556
* 15555 1
* 576 628
= 15564 15565
* 2322 1
* 747 59
= 15567 15568
all 15569
spec 86 569 1617
spec 15570 356 15571
spec 15566 9266 15572
subst 15563 15554 15216 15573 15561
subst 15553 15554 15037 15562 15574
refl 15216
law 15576
subst 15552 15216 15037 15575 15577
refl 15038
law 15579
subst 15551 15037 15216 15578 15580
subst 15220 9266 15215 15549 15581
* 15070 1
* 9829 15583
* 15221 2763
= 15584 15585
* 9875 59
* 625 3232
= 15587 15588
all 15589
* 8169 59
* 1086 70
= 15591 15592
all 15593
all 15594
spec 412 168 1617
spec 15595 569 15596
spec 15590 3401 15597
spec 15586 15079 15598
subst 15214 15217 15038 15582 15599
refl 15100
law 15601
subst 15213 15100 15038 15600 15602
refl 15094
law 15604
subst 15212 15038 15100 15603 15605
subst 15099 15102 15085 15210 15606
+ 15091 1
= 15092 15608
refl 15090
law 15610
subst 15609 15036 15039 1617 15611
subst 15093 15094 15085 15607 15612
+ 15072 1
* 10780 15614
+ 15091 15188
= 15615 15616
* 15060 8
+ 15061 15194
= 15618 15619
all 15620
spec 74 9267 1617
spec 15621 15080 15622
spec 15617 1 15623
subst 15088 15090 15085 15613 15624
mp 15086 15087 15625
intro 15626
mp 15078 15082 15627
intro 15628
mp 15069 1617 15629
intro 15630
gen 15631
mp 15042 15058 15632
intro 15633
dne 15634
mp 15035 1617 15635
intro 15636
gen 15637
mp 14972 15026 15638
intro 15639
dne 15640
mp 14969 1617 15641
intro 15642
gen 15643
mp 435 1617 15644
intro 15645
dne 15646
intro 15647
intro 15648
intro 15649
intro 15650
gen 15651
gen 15652
gen 15653
gen 15654
mp 458 14959 15655
intro 15656
* 1523 69
= 15658 1
* 112 83
* 112 69
* 127 15661
= 15662 1
* 112 13435
* 146 148
= 1 15665
spec 15292 70 15293
refl 408
law 15668
subst 15666 408 15664 15667 15669
= 15662 3715
= 15661 1
* 17 148
= 1 15673
= 15673 1
= 15673 70
refl 13435
law 15677
subst 15676 70 4076 5732 15678
subst 15675 14902 14766 14923 15679
subst 15674 13435 14766 15680 15678
* 17 64
= 15262 1
* 1 69
= 15271 59
refl 15684
law 15686
subst 15685 69 5847 5851 15687
* 4076 5
spec 14518 5 14519
* 70 5
= 15283 4076
refl 15691
law 15693
subst 15692 70 4076 5732 15694
= 1 15283
spec 14501 5 14528
subst 15696 15691 15682 15697 15694
subst 15683 15691 15689 15695 15698
subst 15683 15689 15684 15690 15699
subst 15683 15684 14766 15688 15700
= 15661 311
refl 83
law 15703
subst 15702 59 64 14494 15704
subst 15672 15682 14766 15701 15705
subst 15672 14766 13435 15681 15706
refl 15660
law 15708
subst 15671 83 13435 15707 15709
subst 15663 15664 408 15670 15710
spec 13814 59 13815
subst 15659 15660 408 15711 15712
gen 15713
gen 15714
gen 15715
gen 15716
mp 413 15657 15717
intro 15718
* 17 14404
s 15720
= 4399 15721
imp 15722 89
all 15723
imp 15724 89
s 59
* 6 15726
= 15727 399
spec 15723 15726 1617
s 64
* 193 15730
* 1 1
* 1 15732
s 15733
= 15731 15734
* 6 5
s 15736
* 9508 15737
= 15738 1
+ 15732 15733
+ 15732 15740
+ 15732 15741
+ 1 15742
+ 1 15743
+ 1 15744
+ 51 15745
+ 51 15746
* 193 193
* 193 15748
s 15749
* 6 6
* 6 15751
s 15752
= 1 15753
= 15753 1
+ 15746 51
+ 397 398
+ 397 15757
+ 397 15758
+ 5 15759
+ 5 15760
+ 5 15761
+ 51 15762
+ 15763 51
= 15764 1
+ 15745 51
+ 51 15766
+ 15762 51
+ 51 15768
= 15769 289
= 15768 1
+ 51 15744
+ 1 15772
spec 13937 15744 13939
+ 15744 51
+ 1 15775
+ 15761 51
+ 5 15777
= 15778 8
= 15777 1
+ 51 15743
+ 1 15781
spec 13937 15743 13939
+ 15743 51
+ 1 15784
+ 15760 51
+ 5 15786
= 15787 8
= 15786 1
+ 51 15742
+ 1 15790
spec 13937 15742 13939
+ 15742 51
+ 1 15793
+ 15759 51
+ 5 15795
= 15796 8
= 15795 1
+ 51 15741
+ 15732 15799
+ 397 289
+ 397 1
+ 51 15802
= 15801 15803
+ 14404 8
+ 14404 1
+ 5 15806
= 15805 15807
all 15808
spec 34 15732 1617
spec 15809 51 15810
spec 15804 15741 15811
+ 15741 51
+ 15732 15813
+ 15758 51
+ 397 15815
= 15816 15802
= 15815 1
+ 51 15740
+ 15732 15819
spec 15804 15740 15811
+ 15740 51
+ 15732 15822
+ 15757 51
+ 397 15824
= 15825 15802
= 15824 1
+ 51 15733
+ 15732 15828
spec 15804 15733 15811
+ 15733 51
+ 15732 15831
+ 398 51
+ 397 15833
= 15834 15802
+ 398 1
+ 1 398
= 15836 15837
spec 15 15733 1617
spec 15838 51 15839
refl 15832
law 15841
subst 15835 15831 15828 15840 15842
+ 15757 1
+ 397 15836
= 15844 15845
+ 14404 5
+ 15847 1
= 15848 15805
all 15849
spec 23 15732 1617
spec 15850 15733 15851
spec 15846 51 15852
subst 15827 15832 15829 15843 15853
subst 15827 15829 15819 15830 15854
refl 15823
law 15856
subst 15826 15822 15819 15855 15857
+ 15758 1
+ 397 15844
= 15859 15860
spec 15850 15740 15851
spec 15861 51 15862
subst 15818 15823 15820 15858 15863
subst 15818 15820 15799 15821 15864
refl 15814
law 15866
subst 15817 15813 15799 15865 15867
+ 15759 1
+ 397 15859
= 15869 15870
spec 15850 15741 15851
spec 15871 51 15872
subst 15798 15814 15800 15868 15873
subst 15798 15800 15790 15812 15874
refl 15794
law 15876
subst 15797 15793 15790 15875 15877
+ 15760 1
+ 5 15869
= 15879 15880
spec 22 15742 12490
spec 15881 51 15882
subst 15789 15794 15791 15878 15883
subst 15789 15791 15781 15792 15884
refl 15785
law 15886
subst 15788 15784 15781 15885 15887
+ 15761 1
+ 5 15879
= 15889 15890
spec 22 15743 12490
spec 15891 51 15892
subst 15780 15785 15782 15888 15893
subst 15780 15782 15772 15783 15894
refl 15776
law 15896
subst 15779 15775 15772 15895 15897
+ 15762 1
+ 5 15889
= 15899 15900
spec 22 15744 12490
spec 15901 51 15902
subst 15771 15776 15773 15898 15903
subst 15771 15773 15746 15774 15904
refl 15767
law 15906
subst 15770 15766 15746 15905 15907
+ 15763 1
+ 51 15899
= 15909 15910
spec 14453 15745 14454
spec 15911 51 15912
subst 15765 15767 15747 15908 15913
s 15746
= 1 15764
+ 15746 0
s 15917
+ 15763 0
s 15919
= 15920 193
add0 15746
law 15922
refl 15918
law 15924
subst 15921 15917 15746 15923 15925
addS 15746 0
law 15927
subst 15765 15918 15915 15926 15928
refl 15756
law 15930
subst 15916 15756 15915 15929 15931
= 15753 193
= 15752 1
+ 1 15732
+ 1 15935
+ 51 15936
* 289 15937
+ 5 397
+ 5 15939
+ 51 15940
* 3702 15941
= 15942 1
+ 1 15741
+ 15937 15944
+ 5 15758
+ 15941 15946
= 15947 1
+ 15936 15944
+ 51 15949
+ 15940 15946
+ 51 15951
= 15952 289
= 15951 1
+ 15935 15944
+ 1 15955
+ 15939 15946
+ 5 15957
= 15958 8
= 15957 1
+ 15732 15944
+ 1 15961
+ 397 15946
+ 5 15963
= 15964 8
+ 397 8
+ 5 15802
= 15966 15967
spec 15809 1 15810
spec 15968 15741 15969
refl 15962
law 15971
subst 15965 15961 15743 15970 15972
+ 15939 1
= 15974 15967
spec 22 15732 12490
spec 15975 15944 15976
subst 15960 15962 15744 15973 15977
refl 15956
law 15979
subst 15959 15955 15744 15978 15980
+ 15940 1
+ 5 15974
= 15982 15983
spec 22 15935 12490
spec 15984 15944 15985
subst 15954 15956 15745 15981 15986
refl 15950
law 15988
subst 15953 15949 15745 15987 15989
+ 15941 1
+ 51 15982
= 15991 15992
spec 14453 15936 14454
spec 15993 15944 15994
subst 15948 15950 15746 15990 15995
* 51 15937
* 1 15937
+ 15997 15998
* 51 15941
* 5 15941
+ 16000 16001
= 16002 1
+ 15937 15998
+ 15941 16001
= 16005 15991
= 16001 1
* 1 15936
+ 52 16008
* 5 15940
+ 12541 16010
= 16011 1
+ 1 16008
+ 5 16010
= 16014 8
= 16010 1
* 1 15935
+ 15732 16017
* 5 15939
+ 397 16019
= 16020 15802
* 5 8
+ 397 59
= 16022 16023
spec 73 1 12591
spec 16024 15732 16025
refl 16018
law 16027
subst 16021 16017 15740 16026 16028
spec 16024 15935 16025
subst 16016 16018 15741 16029 16030
refl 16013
law 16032
subst 16015 16008 15741 16031 16033
+ 1 16010
= 16011 16035
refl 16009
law 16037
subst 16036 52 1 12599 16038
subst 16012 16013 15944 16034 16039
spec 12606 15936 12607
subst 16007 16009 15944 16040 16041
refl 16004
law 16043
subst 16006 15998 15944 16042 16044
+ 1 16001
= 16002 16046
= 16000 1
* 51 15936
+ 14571 16049
* 51 15940
+ 14571 16051
= 16052 1
+ 51 16049
+ 51 16051
= 16055 289
= 16051 1
* 51 15935
+ 55 16058
* 51 15939
+ 218 16060
= 16061 1
+ 1 16058
+ 5 16060
= 16064 8
= 16060 1
* 51 15732
+ 55 16067
* 51 397
+ 218 16069
= 16070 1
+ 1 16067
+ 5 16069
= 16073 8
spec 56 15732 1617
refl 16072
law 16076
subst 16074 16067 15732 16075 16077
+ 1 16069
= 16070 16079
refl 16068
law 16081
subst 16080 55 1 13064 16082
subst 16071 16072 15935 16078 16083
spec 13905 1 13906
spec 13904 15732 16085
subst 16066 16068 15935 16084 16086
refl 16063
law 16088
subst 16065 16058 15935 16087 16089
+ 1 16060
= 16061 16091
refl 16059
law 16093
subst 16092 55 1 13064 16094
subst 16062 16063 15936 16090 16095
spec 13904 15935 16085
subst 16057 16059 15936 16096 16097
refl 16054
law 16099
subst 16056 16049 15936 16098 16100
+ 1 16051
= 16052 16102
refl 16050
law 16104
subst 16103 14571 51 14586 16105
subst 16053 16054 15937 16101 16106
spec 14593 15936 14594
subst 16048 16050 15937 16107 16108
refl 15999
law 16110
subst 16047 15997 15937 16109 16111
subst 16003 16004 15945 16045 16112
spec 12705 1 12706
spec 12704 15937 16114
subst 15943 15999 15945 16113 16115
subst 15943 15945 15746 15996 16116
* 289 15748
* 3702 15751
= 16119 12702
= 15751 1
* 289 289
* 3702 3702
= 16123 1
+ 289 15935
spec 14452 15935 15013
* 1 289
+ 14591 16127
* 51 3702
* 5 3702
+ 16129 16130
= 16131 1
+ 289 16127
+ 3702 16130
= 16134 14451
= 16130 1
+ 52 15732
+ 12541 397
+ 1 397
= 16138 16139
refl 16137
law 16141
subst 16140 52 1 12599 16142
spec 12606 1 12607
subst 16136 16137 15935 16143 16144
refl 16133
law 16146
subst 16135 16127 15935 16145 16147
+ 1 16130
= 16131 16149
= 16129 1
+ 14571 218
= 16152 1
+ 51 55
+ 51 218
= 16155 289
refl 16154
law 16157
subst 16156 55 1 13064 16158
+ 1 218
= 16152 16160
refl 14592
law 16162
subst 16161 14571 51 14586 16163
subst 16153 16154 289 16159 16164
spec 14593 1 14594
subst 16151 14592 289 16165 16166
refl 16128
law 16168
subst 16150 14591 289 16167 16169
subst 16132 16133 16125 16148 16170
spec 12704 289 16114
subst 16124 16128 16125 16171 16172
subst 16124 16125 15937 16126 16173
* 289 193
* 3702 6
= 16176 12702
refl 16175
law 16178
subst 16177 193 289 1638 16179
* 1 6
= 15751 16181
refl 15748
law 16183
subst 16182 193 289 1638 16184
subst 16121 16175 16122 16180 16185
subst 16121 16122 15937 16174 16186
refl 16118
law 16188
subst 16120 15748 15937 16187 16189
* 1 15751
= 15752 16191
refl 15749
law 16193
subst 16192 193 289 1638 16194
subst 15934 16118 15938 16190 16195
subst 15934 15938 15746 16117 16196
refl 15750
law 16198
subst 15933 15749 15746 16197 16199
subst 15755 15915 15756 15932 16200
subst 15755 15756 15747 15914 16201
subst 15754 15750 15747 16202 16199
+ 51 289
+ 51 15935
* 16204 16205
+ 51 3702
+ 51 15939
* 16207 16208
= 16209 1
+ 1 15944
+ 51 16211
+ 16205 16212
+ 5 15946
+ 51 16214
+ 16208 16215
= 16216 1
+ 15935 16212
+ 51 16218
+ 15939 16215
+ 51 16220
= 16221 289
= 16220 1
+ 15732 16212
+ 1 16224
+ 397 16215
+ 5 16226
= 16227 8
= 16226 1
+ 15732 16211
+ 51 16230
+ 397 16214
+ 51 16232
= 16233 289
= 16232 1
spec 15968 15944 15969
subst 16235 15962 15744 15973 16236
refl 16231
law 16238
subst 16234 16230 15744 16237 16239
spec 15804 16211 15811
subst 16229 16231 15772 16240 16241
refl 16225
law 16243
subst 16228 16224 15772 16242 16244
spec 15975 16212 15976
subst 16223 16225 15773 16245 16246
subst 16223 15773 15746 15774 16247
refl 16219
law 16249
subst 16222 16218 15746 16248 16250
+ 16208 1
+ 51 15974
= 16252 16253
spec 14453 15935 14454
spec 16254 16212 16255
subst 16217 16219 15747 16251 16256
* 51 16205
* 289 16205
+ 16258 16259
* 51 16208
* 3702 16208
+ 16261 16262
= 16263 1
+ 16205 16259
+ 16208 16262
= 16266 16252
= 16262 1
+ 1 15740
+ 16205 16269
+ 5 15757
+ 16208 16271
= 16272 1
+ 15935 16269
+ 51 16274
+ 15939 16271
+ 51 16276
= 16277 289
= 16276 1
+ 15732 16269
+ 1 16280
+ 397 16271
+ 5 16282
= 16283 8
spec 15968 15740 15969
refl 16281
law 16286
subst 16284 16280 15944 16285 16287
spec 15975 16269 15976
subst 16279 16281 16211 16288 16289
refl 16275
law 16291
subst 16278 16274 16211 16290 16292
spec 16254 16269 16255
subst 16273 16275 16212 16293 16294
* 1 16205
+ 16258 16296
* 5 16208
+ 16261 16298
= 16299 1
+ 16205 16296
+ 16208 16298
= 16302 16252
= 16298 1
+ 52 16017
+ 12541 16019
= 16306 1
+ 1 16017
+ 5 16019
= 16309 8
refl 16308
law 16311
subst 16310 16017 15740 16026 16312
+ 1 16019
= 16306 16314
refl 16305
law 16316
subst 16315 52 1 12599 16317
subst 16307 16308 16269 16313 16318
spec 12606 15935 12607
subst 16304 16305 16269 16319 16320
refl 16301
law 16322
subst 16303 16296 16269 16321 16323
+ 1 16298
= 16299 16325
= 16261 1
+ 14571 16058
+ 14571 16060
= 16329 1
+ 51 16058
+ 51 16060
= 16332 289
refl 16331
law 16334
subst 16333 16058 15935 16087 16335
= 16329 16091
refl 16328
law 16338
subst 16337 14571 51 14586 16339
subst 16330 16331 16205 16336 16340
spec 14593 15935 14594
subst 16327 16328 16205 16341 16342
refl 16297
law 16344
subst 16326 16258 16205 16343 16345
subst 16300 16301 16270 16324 16346
spec 12704 16205 16114
subst 16268 16297 16270 16347 16348
subst 16268 16270 16212 16295 16349
refl 16265
law 16351
subst 16267 16259 16212 16350 16352
+ 1 16262
= 16263 16354
refl 16260
law 16356
subst 16355 16258 16205 16343 16357
subst 16264 16265 16213 16353 16358
* 16207 1
+ 55 12702
= 16360 16361
spec 12705 289 12706
spec 16362 16205 16363
subst 16210 16260 16213 16359 16364
subst 16210 16213 15747 16257 16365
* 193 1
s 16367
* 16204 16368
* 16207 15737
= 16370 16360
= 15737 1
+ 15935 51
+ 15939 51
= 16374 1
+ 51 15732
+ 1 16376
spec 13937 15732 13939
+ 15732 51
+ 1 16379
+ 397 51
+ 5 16381
= 16382 8
= 15802 16139
spec 15 15732 1617
spec 16384 51 16385
refl 16380
law 16387
subst 16383 16379 16376 16386 16388
spec 15975 51 15976
subst 16375 16380 16377 16389 16390
subst 16375 16377 16205 16378 16391
s 15935
= 1 16374
+ 15935 0
s 16395
+ 15939 0
s 16397
= 16398 193
add0 15935
law 16400
refl 16396
law 16402
subst 16399 16395 15935 16401 16403
addS 15935 0
law 16405
subst 16375 16396 16393 16404 16406
refl 16373
law 16408
subst 16394 16373 16393 16407 16409
= 15737 193
= 15736 1
* 289 1
* 3702 5
= 16414 1
+ 55 15732
+ 218 397
= 16417 16139
refl 16416
law 16419
subst 16418 55 1 13064 16420
spec 12704 1 16114
subst 16415 16416 15935 16421 16422
= 15736 64
refl 16367
law 16425
subst 16424 193 289 1638 16426
subst 16412 16413 15935 16423 16427
refl 16368
law 16429
subst 16411 16367 15935 16428 16430
subst 16372 16393 16373 16410 16431
subst 16372 16373 16205 16392 16432
refl 16369
law 16434
subst 16371 16368 16205 16433 16435
* 1 15737
= 15738 16437
s 193
= 9508 1
+ 289 51
+ 3702 51
= 16442 1
+ 51 1613
+ 51 1615
= 16445 289
refl 16444
law 16447
subst 16446 1613 289 1619 16448
spec 14452 51 15013
subst 16443 16444 16204 16449 16450
s 289
= 1 16442
+ 289 0
s 16454
+ 3702 0
s 16456
= 16457 193
add0 289
law 16459
refl 16455
law 16461
subst 16458 16454 289 16460 16462
addS 289 0
law 16464
subst 16443 16455 16452 16463 16465
refl 16441
law 16467
subst 16453 16441 16452 16466 16468
= 9508 193
refl 16439
law 16471
subst 16470 193 289 1638 16472
subst 16440 16452 16441 16469 16473
subst 16440 16441 16204 16451 16474
* 16439 16368
refl 16476
law 16477
subst 16438 16439 16204 16475 16478
subst 15739 16369 16206 16436 16479
subst 15739 16206 15747 16366 16480
subst 15739 15747 15750 16203 16481
subst 15735 193 5 4744 16482
mp 15728 15729 16483
intro 16484
mp 15725 1617 16485
intro 16486
gen 16487
mp 196 4730 16488
intro 16489
dne 16490
intro 16491
gen 16492
mp 405 15719 16493
intro 16494
spec 198 1 1617
mp 192 16496 4666
intro 16497
gen 16498
mp 396 16495 16499
intro 16500
imp 383 89
all 16502
= 11170 17
imp 16504 89
all 16505
imp 16506 89
imp 16507 89
imp 673 16508
imp 16509 89
imp 16510 89
all 16511
imp 16512 89
* 193 5
spec 373 16514 1617
spec 16513 17 16515
imp 681 89
all 16517
imp 16518 89
spec 16517 1 1617
imp 11177 681
* 438 1
+ 16522 5
= 16523 569
imp 16524 89
all 16525
imp 16526 89
imp 16527 89
imp 8986 16528
imp 16529 89
imp 16530 8995
all 16531
= 376 576
imp 16533 89
all 16534
imp 16535 89
imp 16536 89
imp 242 16537
imp 16538 89
= 576 244
imp 16540 89
all 16541
imp 16542 89
imp 16543 89
imp 242 16544
imp 16545 89
imp 16539 16546
all 16547
all 16548
spec 387 112 1617
spec 16549 17 16550
spec 16532 5 16551
spec 16521 1 16552
mp 383 16553 1617
mp 251 16520 16554
intro 16555
mp 16519 1617 16556
intro 16557
gen 16558
mp 16503 16516 16559
intro 16560
dne 16561
gen 16562
gen 16563
gen 16564
mp 394 16501 16565
intro 16566
mp 382 1617 11316
intro 16568
dne 16569
mp 242 1617 16570
mp 380 1617 1617
intro 16572
intro 16573
mp 382 1617 16574
intro 16575
dne 16576
spec 521 1 1617
= 1 11329
subst 16579 376 127 1617 11337
subst 4375 376 244 11338 16580
mp 245 16578 16581
intro 16582
mp 523 1617 16583
intro 16584
gen 16585
mp 379 16577 16586
intro 16587
dne 16588
mp 248 16571 16589
intro 16590
intro 16591
gen 16592
gen 16593
gen 16594
gen 16595
mp 388 16567 16596
intro 16597
= 362 168
imp 16599 89
all 16600
imp 16601 89
imp 16602 89
imp 360 16603
imp 16604 89
imp 16605 89
all 16606
imp 16607 89
imp 372 16608
all 16609
= 4749 0
imp 16611 89
all 16612
imp 16613 89
imp 16614 89
imp 4748 16615
imp 16616 89
imp 16617 89
all 16618
imp 16619 89
ind 372
+ 58 0
= 16622 0
imp 16623 89
all 16624
imp 16625 89
imp 16626 89
imp 293 16627
imp 16628 89
spec 16618 0 1617
mp 293 1617 14974
* 193 0
+ 16632 0
= 16633 0
spec 16624 0 1617
* 6 0
+ 16636 0
= 16637 1
mul0 193
law 16639
add0 16632
law 16641
subst 16638 16632 0 16640 16642
mp 16634 16635 16643
intro 16644
mp 16626 16631 16645
intro 16646
mp 16629 16630 16647
intro 16648
mp 16620 16621 16649
+ 628 5
= 16651 356
imp 16652 89
all 16653
imp 16654 89
imp 16655 89
imp 4764 16656
imp 16657 89
imp 16658 89
all 16659
imp 16660 89
mp 366 1617 1617
intro 16662
intro 16663
mp 368 1617 16664
intro 16665
dne 16666
+ 11369 5
= 16668 618
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 4779 16673
imp 16674 89
imp 16675 89
all 16676
imp 16677 89
= 6 356
imp 16679 89
= 9210 618
imp 16681 89
all 16682
imp 16683 89
+ 628 168
= 16685 356
imp 16686 89
all 16687
imp 16688 89
imp 16689 89
imp 16684 16690
imp 16691 89
spec 16676 6 1617
imp 5977 89
= 9215 5
imp 16695 89
all 16696
imp 16697 89
imp 16694 16698
imp 4536 16699
spec 210 6 1617
spec 16700 356 16701
mp 10508 16702 1617
mp 16680 16703 1617
mp 16684 1617 16704
+ 361 6
= 16706 168
spec 16687 1 1617
+ 625 168
= 16709 1
s 362
s 11359
= 16712 193
refl 16711
law 16714
subst 16713 362 17 1617 16715
addS 361 5
law 16717
subst 16710 16711 168 16716 16718
mp 16707 16708 16719
intro 16720
mp 16689 16705 16721
intro 16722
mp 16692 16693 16723
intro 16724
mp 16678 1617 16725
intro 16726
+ 628 0
= 16728 356
imp 16729 89
all 16730
imp 16731 89
imp 16732 89
imp 4330 16733
imp 16734 89
spec 16676 0 1617
spec 293 112 1617
mp 4330 1617 16737
* 356 193
+ 16739 0
= 16740 168
spec 16730 193 1617
+ 11783 0
= 16743 1
+ 361 356
= 11628 1
+ 64 1
+ 64 168
= 16747 16748
= 1 618
subst 5478 6 356 1617 5480
subst 16750 356 6 16751 5870
+ 58 6
refl 16753
law 16754
subst 16749 6 356 16752 16755
subst 16746 16706 168 16719 16756
mulS 356 1
law 16758
add0 16739
law 16760
subst 16744 16739 16745 16759 16761
subst 16744 16745 168 16757 16762
mp 16741 16742 16763
intro 16764
mp 16732 16738 16765
intro 16766
mp 16735 16736 16767
intro 16768
mp 16678 1617 16769
intro 16770
mp 16680 16727 16771
intro 16772
dne 16773
mp 16678 1617 16774
intro 16775
gen 16776
mp 365 16667 16777
intro 16778
dne 16779
intro 16780
mp 368 1617 11519
intro 16782
dne 16783
mp 360 16781 16784
mp 16661 1617 16785
intro 16786
gen 16787
mp 371 1617 16788
intro 16789
dne 16790
intro 16791
gen 16792
mp 16610 16650 16793
gen 16794
mp 374 16598 16795
intro 16796
= 8 356
imp 16798 89
all 16799
imp 16800 89
imp 16801 341
imp 302 16802
all 16803
imp 16804 345
imp 16805 89
imp 16806 89
imp 302 16807
imp 16808 89
imp 16809 89
all 16810
imp 16811 89
imp 353 16812
all 16813
= 8 0
imp 16815 89
all 16816
imp 16817 89
imp 16818 341
imp 302 16819
all 16820
imp 16821 200
imp 16822 89
imp 16823 89
imp 302 16824
imp 16825 89
imp 16826 89
all 16827
imp 16828 89
ind 353
= 59 168
imp 16831 89
all 16832
imp 16833 89
imp 16818 16834
imp 302 16835
all 16836
imp 102 89
imp 16837 16838
imp 16839 89
imp 16840 89
imp 293 16841
imp 16842 89
spec 16827 193 1617
= 289 0
imp 16845 89
all 16846
imp 16847 89
spec 181 0 1617
spec 2398 1 2399
spec 2397 0 16850
mp 302 16851 1617
mp 16818 16852 1617
mp 16848 16849 16853
intro 16854
dne 16855
intro 16856
intro 16857
gen 16858
mp 16837 1617 16859
mp 102 16860 11152
intro 16861
mp 16840 16631 16862
intro 16863
mp 16843 16844 16864
intro 16865
mp 16829 16830 16866
= 8 618
imp 16868 89
all 16869
imp 16870 89
imp 16871 341
imp 302 16872
all 16873
imp 16874 5007
imp 16875 89
imp 16876 89
imp 302 16877
imp 16878 89
imp 16879 89
all 16880
imp 16881 89
* 5 168
= 289 16883
imp 16884 89
all 16885
imp 16886 89
* 17 356
= 59 16888
imp 16889 89
all 16890
imp 16891 89
imp 16801 16892
imp 302 16893
all 16894
= 113 16883
imp 16896 89
all 16897
imp 16898 89
imp 16899 89
imp 16895 16900
imp 16901 89
imp 16902 89
imp 16887 16903
imp 16904 89
spec 16880 16181 1617
spec 308 6 6728
mp 302 16907 1617
spec 293 5 1617
mp 4686 16908 16909
mp 16887 1617 16910
imp 5478 89
= 70 112
imp 16913 89
all 16914
imp 16915 89
= 70 148
imp 16917 89
all 16918
imp 16919 89
imp 16916 16920
spec 322 1 1617
spec 321 5 16922
spec 16921 168 16923
imp 421 473
imp 302 16925
spec 16926 1 1617
mp 302 16927 1617
spec 324 17 14286
spec 209 168 11876
mp 16801 16930 1617
mp 16912 16931 1617
mp 360 16929 16932
mp 337 16928 16933
mp 341 16924 16934
mp 16892 1617 16935
intro 16936
= 64 16883
spec 16890 5 1617
= 4076 16888
subst 4661 1 168 1617 4663
* 1 356
= 361 16942
spec 66 168 1617
spec 16943 5 16944
subst 16940 168 1 16941 16945
mp 16938 16939 16946
intro 16947
mp 16892 1617 16948
intro 16949
mp 16912 16937 16950
intro 16951
dne 16952
intro 16953
intro 16954
gen 16955
mp 16895 1617 16956
= 8 16883
imp 16958 89
all 16959
imp 16960 89
spec 8762 1 8763
spec 12028 16181 16962
mp 121 16963 1617
spec 332 1 1617
spec 331 6 16965
mp 4686 16966 16909
mp 16961 16964 16967
mp 16899 16957 16968
intro 16969
mp 16902 16911 16970
intro 16971
mp 16905 16906 16972
intro 16973
intro 16974
mp 121 1617 1617
intro 16976
intro 16977
mp 346 1617 16978
intro 16979
dne 16980
mp 121 16975 16981
intro 16982
mp 344 1617 1617
intro 16984
intro 16985
mp 346 1617 16986
intro 16987
dne 16988
mp 344 16983 16989
intro 16990
mp 347 1617 1617
intro 16992
intro 16993
mp 349 1617 16994
intro 16995
dne 16996
mp 347 16991 16997
intro 16998
mp 349 1617 10474
intro 17000
dne 17001
mp 302 16999 17002
intro 17003
mp 350 17004 1617
mp 16882 1617 17005
intro 17006
gen 17007
mp 352 1617 17008
intro 17009
dne 17010
intro 17011
gen 17012
mp 16814 16867 17013
gen 17014
mp 355 16797 17015
intro 17016
+ 5744 1
= 17018 69
imp 17019 89
all 17020
imp 17021 89
= 25 5744
imp 17023 89
all 17024
imp 17025 89
= 113 3707
imp 17027 89
all 17028
imp 17029 89
+ 3707 1
= 17031 5
imp 17032 89
all 17033
imp 17034 89
imp 17035 121
imp 17030 17036
spec 12029 12541 12030
spec 17037 59 17038
= 5 12541
spec 11883 12541 11884
= 1 5744
refl 12541
law 17043
subst 17042 12541 5 7259 17044
mp 17040 17041 17045
mp 17026 17039 17046
= 17031 148
imp 17048 89
all 17049
imp 17050 89
imp 302 17051
imp 2653 17052
= 147 1533
imp 17054 89
all 17055
imp 17056 89
imp 108 17057
imp 3645 17058
all 17059
= 3935 148
imp 17061 89
all 17062
imp 17063 89
imp 108 17064
imp 4370 17065
all 17066
all 17067
spec 157 5 1617
spec 17068 5 17069
spec 17060 51 17070
spec 17053 1 17071
mp 2591 17072 2753
mp 302 17073 1617
mp 17022 17047 17074
intro 17075
gen 17076
gen 17077
mp 333 17017 17078
intro 17079
+ 5981 1
= 17081 1615
imp 17082 89
all 17083
imp 17084 89
= 7580 18
imp 17086 89
all 17087
imp 17088 89
imp 17089 2695
all 17090
spec 166 5 1617
spec 17091 1 17092
spec 164 51 17093
= 169 1615
imp 17095 89
all 17096
imp 17097 89
= 17081 168
imp 17099 89
all 17100
imp 17101 89
+ 2452 1
= 17103 356
imp 17104 89
all 17105
imp 17106 89
= 17103 5
imp 17108 89
all 17109
imp 17110 89
imp 4536 17111
imp 17107 17112
+ 2457 1
= 17114 17
imp 17115 89
all 17116
imp 17117 89
= 17114 5
imp 17119 89
all 17120
imp 17121 89
imp 108 17122
imp 17118 17123
all 17124
spec 125 1615 1617
spec 17125 6 17126
spec 17113 1613 17127
= 1615 6
imp 5983 17111
spec 110 1615 1617
spec 17130 6 17131
subst 5478 6 3702 5998 5480
subst 5983 3702 6 17133 5980
mp 17129 17132 17134
mp 17102 17128 17135
= 7 1615
imp 17137 89
all 17138
imp 17139 89
imp 186 4536
imp 4383 17141
spec 5685 193 5687
spec 17142 1613 17143
mp 173 17144 1617
= 193 1613
imp 1614 186
spec 110 193 1617
spec 17147 1613 17148
mp 17146 17149 1639
mp 17140 17145 17150
mp 17098 17136 17151
mp 17085 17094 17152
intro 17153
gen 17154
gen 17155
mp 326 17080 17156
intro 17157
= 3715 406
imp 17159 89
all 17160
imp 17161 89
* 112 64
= 17163 69
spec 17160 64 1617
* 127 5847
= 17166 1
* 311 5
* 1533 17
= 17169 4076
refl 17168
law 17171
subst 17170 311 17 1617 17172
= 1 17169
spec 7463 5 7469
subst 17174 17168 17163 17175 17172
subst 17167 17168 69 17173 17176
mp 17164 17165 17177
intro 17178
mp 17162 1617 17179
intro 17180
gen 17181
mp 314 1617 17182
intro 17183
dne 17184
intro 17185
gen 17186
gen 17187
gen 17188
mp 323 17158 17189
intro 17190
+ 14571 1
= 17192 69
imp 17193 89
all 17194
imp 17195 89
= 289 14571
imp 17197 89
all 17198
imp 17199 89
= 17192 5
imp 17201 89
all 17202
imp 17203 89
imp 17204 302
imp 17200 17205
spec 2398 14571 2399
spec 17206 59 17207
= 51 14571
= 51 1
imp 17210 302
spec 110 51 1617
spec 17211 14571 17212
= 1 14571
refl 14571
law 17215
subst 17214 14571 51 14586 17216
mp 17209 17213 17217
mp 17200 17208 17218
= 17192 148
imp 17220 89
all 17221
imp 17222 89
imp 302 17223
imp 550 17224
= 12078 1533
imp 17226 89
all 17227
imp 17228 89
imp 108 17229
imp 417 17230
all 17231
spec 12093 5 12094
spec 17232 51 17233
spec 17225 1 17234
mp 298 17235 1617
mp 302 17236 1617
mp 17196 17219 17237
intro 17238
intro 17239
gen 17240
gen 17241
mp 310 17191 17242
intro 17243
gen 4692
mp 294 17244 17245
intro 17246
= 51 225
imp 17248 89
all 17249
imp 17250 89
imp 17251 89
imp 223 17252
imp 17253 89
= 51 244
imp 17255 89
all 17256
imp 17257 89
imp 17258 89
imp 242 17259
imp 17260 89
s 7449
+ 17262 1
= 17263 258
imp 17264 89
all 17265
imp 17266 89
+ 263 7449
= 51 17268
imp 17269 89
all 17270
imp 17271 89
imp 17272 89
imp 17267 17273
imp 17274 89
imp 17261 17275
imp 236 17276
all 17277
all 17278
imp 17254 89
imp 17279 17280
imp 17281 89
imp 17282 89
imp 17254 17283
imp 17284 89
imp 17285 89
all 17286
imp 17287 89
spec 285 51 1617
s 14571
= 217 17290
imp 17291 89
all 17292
imp 17293 89
* 1 17290
+ 17295 51
= 51 17296
imp 17297 89
all 17298
imp 17299 89
imp 17300 89
imp 17294 17301
imp 17302 89
* 168 51
s 17304
= 7 17305
imp 17306 89
all 17307
imp 17308 89
* 1 17305
+ 17310 5
= 51 17311
imp 17312 89
all 17313
imp 17314 89
imp 17315 89
imp 17309 17316
imp 17317 89
s 13132
+ 17319 1
* 256 51
s 17321
= 17320 17322
imp 17323 89
all 17324
imp 17325 89
* 1 17322
+ 17327 13132
= 51 17328
imp 17329 89
all 17330
imp 17331 89
imp 17332 89
imp 17326 17333
imp 17334 89
imp 17318 17335
imp 236 17336
all 17337
all 17338
imp 17303 89
imp 17339 17340
imp 17341 89
imp 17342 89
imp 17303 17343
imp 17344 89
spec 17286 51 1617
+ 216 0
= 17347 17290
spec 17292 0 1617
= 17347 1
+ 51 51
= 1 17290
= 17290 1
= 1 17351
= 17351 1
+ 51 0
s 17356
= 17357 193
add0 51
law 17359
refl 17357
law 17361
subst 17358 17356 51 17360 17362
addS 51 0
law 17364
subst 17355 17357 216 17363 17365
refl 17351
law 17367
subst 17354 17351 216 17366 17368
= 17290 193
refl 17290
law 17371
subst 17370 14571 51 14586 17372
subst 17353 216 17351 17369 17373
subst 17352 17290 17351 17374 17372
+ 17351 0
add0 17351
law 17377
= 17347 1624
refl 17347
law 17380
subst 17379 216 17351 17369 17381
subst 17350 17376 17351 17378 17382
subst 17350 17351 17290 17375 17383
mp 17348 17349 17384
intro 17385
mp 17294 1617 17386
* 0 17290
+ 17388 51
= 51 17389
spec 17298 0 1617
= 1 17389
= 17389 1
+ 0 51
spec 3 51 1617
= 17389 1613
= 17388 1
* 0 17351
spec 49 17351 1617
= 17388 48
refl 17388
law 17401
subst 17400 17290 17351 17374 17402
subst 17397 17398 0 17399 17403
refl 17389
law 17405
subst 17396 17388 0 17404 17406
subst 17393 17394 51 17395 17407
subst 17392 17389 51 17408 17406
mp 17390 17391 17409
intro 17410
mp 17300 17387 17411
intro 17412
mp 17303 1617 17413
mp 17339 1617 10558
mp 17303 17415 17413
intro 17416
mp 17342 17414 17417
intro 17418
mp 17345 17346 17419
intro 17420
mp 17288 17289 17421
intro 17422
gen 17423
mp 288 17247 17424
intro 17425
spec 5685 1 5687
spec 5019 5 17427
spec 9493 1 9494
mp 108 17429 1617
mp 187 17430 1617
mp 186 17428 17431
mp 204 17432 1617
mp 6382 6383 17433
intro 17434
dne 17435
intro 17436
intro 17437
gen 17438
gen 17439
mp 215 17426 17440
intro 17441
mp 192 16496 1617
spec 1386 1 1617
+ 618 5
= 17445 1
= 1 133
refl 135
law 17448
subst 17447 135 17 1617 17449
subst 1481 17 135 17450 4703
= 17445 128
+ 51 5728
+ 112 193
+ 127 6
= 1 17455
= 17455 1
+ 127 3702
= 17458 1
+ 51 5922
= 17460 289
spec 2454 1 2455
refl 7562
law 17463
subst 17461 113 5728 17462 17464
+ 127 289
+ 51 128
= 17466 17467
spec 12923 51 12924
spec 17468 1 17469
subst 17459 7562 17453 17465 17470
= 17455 128
refl 17454
law 17473
subst 17472 193 289 1638 17474
subst 17457 7561 17453 17471 17475
subst 17456 17454 17453 17476 17474
+ 2407 1
+ 3168 5
= 17479 1
+ 3168 1
= 17481 17467
spec 14453 112 14454
spec 17482 1 17483
subst 17480 7562 17453 17465 17484
= 17445 13
refl 722
law 17487
subst 17486 356 2407 2476 17488
subst 17446 17478 17453 17485 17489
subst 17446 17453 17454 17477 17490
subst 17452 193 5 4744 17491
subst 17446 135 17 17451 17492
mp 5014 17444 17493
intro 17494
mp 1388 1617 17495
intro 17496
gen 17497
mp 196 17443 17498
intro 17499
dne 17500
mp 5017 1617 17501
intro 17502
= 112 113
subst 17504 0 1 4664 7296
subst 4131 25 5 1617 17505
mp 37 1617 17506
intro 17507
dne 17508
mp 5017 1617 17509
intro 17510
mp 192 17503 17511
intro 17512
dne 17513
mp 5017 1617 17514
intro 17515
gen 17516
mp 107 1617 17517
intro 17518
dne 17519
intro 17520
intro 17521
gen 17522
gen 17523
mp 211 17442 17524
intro 17525
= 8 168
imp 17527 89
all 17528
imp 17529 89
imp 894 17530
all 17531
imp 206 17532
all 17533
imp 97 89
imp 17535 16818
all 17536
ind 206
mp 97 1617 4599
intro 17539
dne 17540
intro 17541
gen 17542
mp 17537 17538 17543
= 25 356
imp 17545 89
all 17546
imp 17547 89
spec 175 1 1617
spec 174 17 17549
imp 5007 421
spec 17551 1 1617
mp 121 6204 1617
subst 2884 193 5 4744 17553
mp 5017 1617 17554
intro 17555
mp 345 17552 17556
mp 337 17550 17557
subst 16871 193 5 4744 17558
mp 17548 1617 17559
intro 17560
gen 17561
mp 196 17443 17562
intro 17563
dne 17564
mp 17530 1617 17565
intro 17566
spec 97 6 1617
subst 16801 0 1 4664 17568
mp 17530 1617 17569
intro 17570
mp 192 17567 17571
intro 17572
dne 17573
intro 17574
gen 17575
intro 17576
gen 17577
mp 17534 17544 17578
mp 207 17526 17579
intro 17580
= 193 0
imp 17582 89
= 6 193
imp 17584 89
all 17585
imp 17586 89
imp 17583 17587
imp 198 17588
all 17589
= 0 0
imp 17591 89
= 0 193
imp 17593 89
all 17594
imp 17595 89
imp 17592 17596
ind 198
mp 17591 1617 4047
intro 17599
dne 17600
intro 17601
mp 17597 17598 17602
= 193 193
spec 17585 1 1617
refl 193
law 17606
mp 17604 17605 17607
intro 17608
intro 17609
intro 17610
gen 17611
mp 17590 17603 17612
mp 199 17581 17613
intro 17614
mp 186 17428 1617
spec 110 1 1617
spec 109 5 17617
subst 1500 5 1 1617 4654
mp 4661 17618 17619
mp 204 17616 17620
mp 6382 6383 17621
intro 17622
intro 17623
gen 17624
gen 17625
mp 190 17615 17626
intro 17627
nz 1
law 17629
+ 5 193
= 17631 1626
+ 1 6
= 17633 1624
= 6 0
imp 17634 17635
+ 1 168
= 17637 13
= 168 5
imp 17638 17639
all 17640
spec 46 193 1617
spec 17641 0 17642
spec 17636 5 17643
+ 17 6
= 17645 1
= 1 5984
refl 1626
law 17648
subst 17647 1626 5 5988 17649
subst 14992 5 1626 17650 1617
+ 17 3702
= 17652 1
+ 17 289
= 17654 15001
spec 12767 51 12768
spec 17655 1 17656
subst 17653 13936 14989 14999 17657
= 17645 25
refl 17631
law 17660
subst 17659 193 289 1638 17661
subst 17646 13935 14989 17658 17662
subst 17646 14989 7 15011 17663
subst 17646 7 1626 17651 17664
mp 17632 17644 17665
mp 17582 17630 17666
mp 89 1617 17667
intro 17668
gen 17669
mp 179 1617 17670
intro 17671
dne 17672
intro 17673
gen 17674
mp 182 17628 17675
intro 17676
spec 4381 1 1617
= 6069 193
= 1 135
refl 25
law 17681
subst 17680 25 5 1617 17682
subst 1500 5 25 17683 4654
= 6069 1
+ 51 42
s 25
= 1 6070
= 6070 1
+ 42 51
+ 5 112
+ 17691 51
= 17692 1
+ 1 5955
spec 13937 17 13939
+ 1 5981
+ 5 2452
= 17697 8
refl 17696
law 17699
subst 17698 5981 5955 7537 17700
+ 17691 1
= 17702 12765
spec 22 17 12490
spec 17703 51 17704
subst 17693 17696 17694 17701 17705
subst 17693 17694 17686 17695 17706
s 42
= 1 17692
+ 42 0
s 17710
+ 17691 0
s 17712
= 17713 193
add0 42
law 17715
refl 17711
law 17717
subst 17714 17710 42 17716 17718
addS 42 0
law 17720
subst 17693 17711 17708 17719 17721
refl 17690
law 17723
subst 17709 17690 17708 17722 17724
= 6070 193
spec 5741 1 5742
refl 17687
law 17728
subst 17726 25 42 17727 17729
subst 17689 17708 17690 17725 17730
subst 17689 17690 17686 17707 17731
subst 17688 17687 17686 17732 17729
+ 2407 5
= 17734 1
+ 51 135
= 17736 289
refl 15001
law 17738
subst 17737 25 42 17727 17739
= 17478 7562
spec 14453 17 14454
spec 17741 1 17742
subst 17735 15001 17686 17740 17743
= 6069 13
refl 169
law 17746
subst 17745 168 5955 7550 17747
subst 17685 15000 17686 17744 17748
subst 17685 17686 17687 17733 17749
subst 17679 25 5 17684 17750
mp 170 17678 17751
intro 17752
mp 4383 1617 17753
intro 17754
gen 17755
mp 107 1617 17756
intro 17757
dne 17758
intro 17759
gen 17760
gen 17761
mp 176 17677 17762
intro 17763
spec 130 1 1617
+ 113 5
= 17766 18
= 7580 113
= 5922 112
imp 17768 17769
= 10041 8
= 10040 5
imp 17771 17772
all 17773
spec 40 113 1617
spec 17774 17 17775
spec 17770 5 17776
+ 5922 17
= 17778 1
+ 1 17691
+ 133 5
= 1 17781
= 17781 1
+ 7510 5
= 17784 1
+ 5 5728
spec 32 112 12783
+ 17 5922
= 17788 25
refl 12765
law 17790
subst 17789 113 5728 17462 17791
+ 7510 1
+ 17 128
= 17793 17794
spec 12447 112 12448
spec 17795 1 17796
subst 17785 12765 17786 17792 17797
subst 17785 17786 17780 17787 17798
= 17781 13
spec 2454 5 2455
refl 159
law 17802
subst 17800 135 17691 17801 17803
subst 17783 17702 17780 17799 17804
subst 17782 159 17780 17805 17803
+ 5728 5
+ 5 127
+ 17808 17
= 17809 1
+ 1 135
+ 5 133
= 17812 8
refl 17811
law 17814
subst 17813 135 17691 17801 17815
+ 17808 1
= 17817 7565
spec 22 112 12490
spec 17818 5 17819
subst 17810 17811 17780 17816 17820
= 17778 42
refl 17766
law 17823
subst 17822 113 5728 17462 17824
subst 17779 17807 17780 17821 17825
subst 17779 17780 159 17806 17826
subst 17779 159 18 1617 17827
mp 17767 17777 17828
mp 114 17765 17829
intro 17830
mp 132 1617 17831
intro 17832
gen 17833
mp 162 1617 17834
intro 17835
dne 17836
intro 17837
gen 17838
gen 17839
gen 17840
mp 167 17764 17841
intro 17842
= 3769 146
imp 17844 89
all 17845
imp 17846 89
+ 7367 1
= 17848 1163
imp 17849 89
all 17850
imp 17851 89
+ 13132 3715
+ 1163 17853
= 17854 146
spec 17850 17853 1617
+ 9021 64
+ 7367 17857
= 17858 1113
= 1 12334
refl 532
law 17861
subst 17860 532 127 1617 17862
subst 3947 127 532 17863 4504
* 12334 5
+ 9021 17865
+ 7367 17866
* 12334 1
= 17867 17868
= 1 5922
refl 113
law 17871
subst 17870 113 17 1617 17872
subst 1481 17 113 17873 4703
= 17867 1
+ 13132 854
+ 4561 17876
+ 64 17877
* 532 113
* 12334 5922
= 1 17880
= 17880 1
+ 5 252
* 17883 5728
+ 17 569
* 17885 17808
= 17886 1
+ 64 13132
+ 4561 854
+ 17888 17889
+ 5847 9021
+ 992 8929
+ 17891 17892
= 17893 1
+ 13132 17889
+ 64 17895
+ 9021 17892
+ 5847 17897
= 17898 5856
+ 9021 12417
+ 992 14438
= 17900 17901
spec 15416 4561 15417
spec 17902 854 17903
refl 17896
law 17905
subst 17899 17895 17877 17904 17906
+ 17891 1
+ 5847 14438
= 17908 17909
spec 13281 13132 13282
spec 17910 17889 17911
subst 17894 17896 17878 17907 17912
* 5 5728
* 252 5728
+ 17914 17915
* 17 17808
* 569 17808
+ 17917 17918
= 17919 1
+ 17888 17915
+ 17891 17918
= 17922 17908
= 17918 1
+ 3735 1163
+ 3803 7367
= 17926 1
+ 4561 1163
+ 992 7367
= 17929 12417
spec 2758 112 12993
refl 17928
law 17932
subst 17930 1163 854 17931 17933
+ 1 7367
= 17926 17935
refl 17925
law 17937
subst 17936 3735 4561 12994 17938
subst 17927 17928 17889 17934 17939
* 569 8
+ 3803 2538
= 17941 17942
* 576 8
+ 2516 2763
= 17944 17945
all 17946
spec 74 252 1617
spec 17947 1 17948
spec 17943 112 17949
subst 17924 17925 17889 17940 17950
refl 17921
law 17952
subst 17923 17915 17889 17951 17953
+ 1 17918
= 17919 17955
= 17917 1
+ 59 13132
+ 69 9021
= 17959 15258
refl 17958
law 17961
subst 17960 59 64 14494 17962
spec 12557 1 12558
spec 72 112 17964
subst 17957 17958 17888 17963 17965
refl 17916
law 17967
subst 17956 17914 17888 17966 17968
subst 17920 17921 17890 17954 17969
* 17885 1
+ 70 2538
= 17971 17972
* 135 1
+ 311 59
= 17974 17975
all 17976
spec 80 5 1617
spec 17977 252 17978
spec 17973 5728 17979
subst 17887 17916 17890 17970 17980
subst 17887 17890 17878 17913 17981
* 17883 113
* 17885 5922
= 17984 17971
refl 17983
law 17986
subst 17985 113 5728 17462 17987
* 1 5922
= 17880 17989
spec 12647 5 12648
refl 17879
law 17992
subst 17990 532 17883 17991 17993
subst 17882 17983 17884 17988 17994
subst 17882 17884 17878 17982 17995
subst 17881 17879 17878 17996 17993
+ 4561 13132
+ 64 17998
+ 854 17999
+ 992 9021
+ 5847 18001
+ 8929 18002
= 18003 1
+ 854 17998
+ 64 18005
+ 8929 18001
+ 5847 18007
= 18008 5856
= 18007 1
+ 854 13132
+ 4561 18011
+ 8929 9021
+ 992 18013
= 18014 12417
+ 8929 1
+ 1 8929
= 18016 18017
spec 15 854 1617
spec 18018 13132 18019
refl 18012
law 18021
subst 18015 18011 17876 18020 18022
+ 8929 12417
+ 992 18016
= 18024 18025
+ 8956 8
+ 8956 1
+ 5 18028
= 18027 18029
all 18030
spec 34 854 1617
spec 18031 4561 18032
spec 18026 13132 18033
subst 18010 18012 17877 18023 18034
refl 18006
law 18036
subst 18009 18005 17877 18035 18037
+ 8929 5856
+ 5847 18016
= 18039 18040
spec 18031 64 18032
spec 18041 17998 18042
subst 18004 18006 17878 18038 18043
* 532 1
+ 13132 18045
+ 854 18046
+ 8929 17866
= 18048 18016
= 17866 1
+ 64 4561
+ 13132 18051
+ 5847 992
+ 9021 18053
= 18054 1
+ 13132 4561
+ 64 18056
+ 9021 992
+ 5847 18058
= 18059 5856
spec 15259 4561 15260
refl 18057
law 18062
subst 18060 18056 17998 18061 18063
+ 9021 5856
= 18065 17909
spec 15416 64 15417
spec 18066 4561 18067
subst 18055 18057 17999 18064 18068
= 17866 14438
= 17865 1
* 17883 1
* 17885 5
= 18073 1
+ 59 3735
+ 69 3803
= 18076 1
+ 64 3735
+ 5847 3803
= 18079 5856
refl 18078
law 18081
subst 18080 3735 4561 12994 18082
= 18076 12998
refl 18075
law 18085
subst 18084 59 64 14494 18086
subst 18077 18078 18051 18083 18087
spec 17973 1 17979
subst 18074 18075 18051 18088 18089
= 17865 64
refl 18045
law 18092
subst 18091 532 17883 17991 18093
subst 18071 18072 18051 18090 18094
refl 18046
law 18096
subst 18070 18045 18051 18095 18097
subst 18050 18052 17999 18069 18098
refl 18047
law 18100
subst 18049 18046 17999 18099 18101
+ 1 17866
= 17867 18103
+ 1163 18046
refl 18105
law 18106
subst 18104 1163 854 17931 18107
subst 17875 18047 18000 18102 18108
subst 17875 18000 17878 18044 18109
subst 17875 17878 17879 17997 18110
subst 17869 113 17 17874 18111
subst 17859 532 127 17864 18112
mp 17855 17856 18113
intro 18114
mp 17852 1617 18115
intro 18116
gen 18117
mp 116 1617 18118
intro 18119
dne 18120
mp 17847 1617 18121
intro 18122
gen 18123
mp 131 1617 18124
intro 18125
dne 18126
intro 18127
intro 18128
gen 18129
gen 18130
gen 18131
gen 18132
mp 158 17843 18133
intro 18134
+ 6038 1
= 18136 133
imp 18137 89
all 18138
imp 18139 89
+ 1166 1
= 18141 6038
imp 18142 89
all 18143
imp 18144 89
+ 6038 8
= 18146 133
spec 18143 8 1617
+ 1166 18
= 18149 5728
+ 12334 1
= 18149 18151
= 18149 1
+ 5 7557
+ 1 18154
+ 532 113
+ 12334 5922
= 1 18157
= 18157 1
+ 17883 5728
+ 17885 17808
= 18161 1
+ 1 7557
+ 5 18163
spec 32 7557 12783
+ 252 5728
+ 5 18166
+ 569 17808
+ 17 18168
= 18169 25
= 18168 1
+ 1 6038
+ 5 1166
= 18173 8
spec 12647 112 12648
refl 18172
law 18176
subst 18174 6038 7557 18175 18177
+ 576 8
+ 5 1728
= 18179 18180
all 18181
spec 34 252 1617
spec 18182 1 18183
spec 7530 112 18184
subst 18171 18172 18163 18178 18185
refl 18167
law 18187
subst 18170 18166 18163 18186 18188
+ 17885 1
+ 17 1341
= 18190 18191
spec 12447 252 12448
spec 18192 5728 18193
subst 18162 18167 18164 18189 18194
subst 18162 18164 18155 18165 18195
+ 17883 113
+ 17885 5922
= 18198 18190
refl 18197
law 18200
subst 18199 113 5728 17462 18201
+ 1 5922
= 18157 18203
refl 18156
law 18205
subst 18204 532 17883 17991 18206
subst 18159 18197 18160 18202 18207
subst 18159 18160 18155 18196 18208
subst 18158 18156 18155 18209 18206
+ 7557 13
+ 127 569
+ 18212 12499
= 18213 1
+ 1 17883
+ 112 18215
+ 5 17885
+ 127 18217
= 18218 1
+ 112 17883
+ 1 18220
+ 127 17885
+ 5 18222
= 18223 8
+ 127 25
= 18225 17794
spec 12923 5 12924
spec 18226 252 18227
refl 18221
law 18229
subst 18224 18220 18154 18228 18230
spec 7566 17883 12931
subst 18219 18221 18155 18231 18232
+ 252 13
+ 112 18234
+ 569 12499
+ 127 18236
= 18237 128
= 18236 1
+ 1 532
+ 5 12334
= 18241 8
refl 18240
law 18243
subst 18242 532 17883 17991 18244
spec 7530 5 18184
subst 18239 18240 18215 18245 18246
refl 18235
law 18248
subst 18238 18234 18215 18247 18249
+ 18212 1
+ 127 1341
= 18251 18252
= 5598 12920
all 18254
spec 23 112 1617
spec 18255 252 18256
spec 18253 13 18257
subst 18214 18235 18216 18250 18258
subst 18214 18216 18155 18233 18259
+ 7557 8
+ 18212 18
= 18262 18251
refl 18261
law 18264
subst 18263 8 13 12725 18265
+ 1 18
= 18149 18267
refl 18146
law 18269
subst 18268 6038 7557 18175 18270
subst 18153 18261 18211 18266 18271
subst 18153 18211 18155 18260 18272
subst 18153 18155 18156 18210 18273
subst 18152 113 17 17874 18274
subst 18150 532 127 17864 18275
mp 18147 18148 18276
intro 18277
mp 18145 1617 18278
intro 18279
gen 18280
mp 116 1617 18281
intro 18282
dne 18283
mp 18140 1617 18284
intro 18285
gen 18286
mp 131 1617 18287
intro 18288
dne 18289
intro 18290
intro 18291
gen 18292
gen 18293
gen 18294
gen 18295
mp 145 18135 18296
intro 18297
= 7564 17
spec 4368 8 1617
+ 252 18
= 18301 1
= 18301 13
= 1 10040
subst 18304 5922 112 1617 10158
refl 112
law 18306
subst 3885 112 5922 18305 18307
+ 1 17808
+ 10040 5
= 1 18310
= 18310 1
+ 10322 5
= 18313 1
+ 5 2453
spec 32 127 12783
+ 17 532
= 18317 25
spec 3207 1 3208
refl 7565
law 18320
subst 18318 128 2453 18319 18321
+ 10322 1
+ 17 1285
= 18323 18324
spec 12447 127 12448
spec 18325 1 18326
subst 18314 7565 18315 18322 18327
subst 18314 18315 18309 18316 18328
= 18310 13
spec 3207 5 3208
refl 7580
law 18332
subst 18330 5922 17808 18331 18333
subst 18312 17817 18309 18329 18334
subst 18311 7580 18309 18335 18333
+ 127 13
+ 252 12499
= 18338 1
+ 5 10040
= 18340 8
refl 18203
law 18342
subst 18341 5922 17808 18331 18343
spec 7531 1 7532
spec 12922 5 18345
subst 18339 18203 18309 18344 18346
= 18301 1285
refl 7564
law 18349
subst 18348 8 13 12725 18350
subst 18302 18337 18309 18347 18351
subst 18302 18309 7580 18336 18352
subst 18303 5922 112 18308 18353
subst 18302 113 17 17874 18354
mp 18299 18300 18355
intro 18356
mp 4370 1617 18357
intro 18358
gen 18359
mp 116 1617 18360
intro 18361
dne 18362
mp 2695 1617 18363
intro 18364
gen 18365
mp 116 1617 18366
intro 18367
dne 18368
intro 18369
intro 18370
gen 18371
gen 18372
gen 18373
mp 126 18298 18374
intro 18375
= 1626 1
spec 106 0 1617
= 5984 1
subst 18379 5 1 1617 5988
mp 18377 18378 18380
intro 18381
intro 18382
gen 18383
gen 18384
mp 111 18376 18385
intro 18386
= 1613 193
spec 100 51 1617
= 1 6
subst 18390 193 289 1638 17607
subst 1623 289 193 18391 1619
mp 18388 18389 18392
intro 18393
gen 18394
mp 103 18387 18395
intro 18396
spec 95 1 1617
mp 3 18398 4071
intro 18399
gen 18400
mp 98 18397 18401
intro 18402
= 1624 1
spec 90 0 1617
mp 18404 18405 1630
intro 18406
gen 18407
mp 93 18403 18408
intro 18409
* 69 193
* 5 193
* 17 18412
= 18411 18413
imp 84 18414
all 18415
* 59 0
* 1 0
* 5 18418
= 18417 18419
ind 84
* 69 0
= 18422 1
* 5 0
= 8782 70
= 1 18424
mul0 1
law 18427
refl 18418
law 18429
subst 18426 18418 0 18428 18430
refl 18424
law 18432
subst 18425 0 18418 18431 18433
= 1 8782
mul0 5
law 18436
subst 18435 18424 0 18437 18433
subst 4038 18424 18419 18434 18438
mul0 59
law 18440
subst 18423 0 18419 18439 18441
mp 18420 18421 18442
* 406 6
= 18444 1
+ 82 69
* 406 5
+ 18447 406
= 18448 1
+ 83 69
+ 15661 406
= 18451 1
+ 59 5
* 17 18453
+ 69 17
* 112 18455
= 18456 311
= 1 1415
mulS 5 1
law 18459
refl 18412
law 18461
subst 18458 18412 18453 18460 18462
refl 18454
law 18464
subst 18457 18453 18412 18463 18465
= 1 18456
* 112 1403
+ 15661 311
= 18468 18469
spec 5765 59 5766
spec 18470 5 18471
subst 18467 18454 18450 18472 18465
subst 18452 18454 18413 18466 18473
= 18448 5967
refl 18446
law 18476
subst 18475 82 83 1617 18477
subst 18449 18450 18413 18474 18478
mulS 69 1
law 18480
subst 18445 18446 18413 18479 18481
intro 18482
gen 18483
mp 18416 18443 18484
gen 18485
gen 18486
mp 87 18410 18487
intro 18488
* 1425 5
= 18490 1
* 1 18
* 5 1425
= 18493 1
+ 4076 64
+ 13132 5847
= 18496 1
+ 70 64
+ 148 5847
= 18499 1428
spec 66 1 1617
spec 65 5 18501
refl 18498
law 18503
subst 18500 64 59 18502 18504
= 18496 5848
spec 65 17 18501
refl 18495
law 18508
subst 18506 4076 70 18507 18509
subst 18497 18498 77 18505 18510
* 5 113
+ 13132 59
= 18512 18513
spec 73 17 12591
spec 18514 5 18515
subst 18494 18495 77 18511 18516
* 1425 1
* 1 1425
= 18518 18519
spec 66 18 1617
spec 18520 1 18521
subst 18491 18492 77 18517 18522
gen 18523
gen 18524
gen 18525
mp 81 18489 18526
intro 18527
* 17 17631
+ 69 5686
= 18529 18530
imp 72 18531
all 18532
* 5 1624
+ 59 18424
= 18534 18535
ind 72
* 17 1626
= 18538 1
= 69 1
+ 59 0
+ 69 0
= 18542 1403
refl 18541
law 18544
subst 18543 0 18424 18438 18545
= 1 18542
add0 59
law 18548
subst 18547 18541 59 18549 18545
subst 18540 18541 18535 18546 18550
= 18538 70
refl 18534
law 18553
subst 18552 1624 1 1630 18554
subst 18539 59 18535 18551 18555
mp 18536 18537 18556
* 112 17645
= 18558 1
* 17 9
s 18
* 112 18561
= 18562 1
+ 68 17
* 112 18
+ 18565 112
= 18566 1
+ 71 17
+ 406 148
+ 18569 112
= 18570 1
+ 69 5638
+ 406 5593
= 18573 1553
= 1 5657
mulS 17 1
law 18576
subst 18575 5686 5638 18577 5773
refl 18572
law 18579
subst 18574 5638 5686 18578 18580
+ 18569 1
+ 406 1428
= 18582 18583
+ 4135 1
+ 1523 8
= 18585 18586
all 18587
spec 23 69 1617
spec 18588 70 18589
spec 18584 17 18590
subst 18571 18572 18530 18581 18591
= 18566 5728
refl 18564
law 18594
subst 18593 68 71 1617 18595
subst 18567 18568 18530 18592 18596
mulS 17 8
law 18598
subst 18563 18564 18530 18597 18599
= 18558 311
addS 5 1
law 18602
refl 18529
law 18604
subst 18601 17631 9 18603 18605
subst 18559 18560 18530 18600 18606
intro 18607
gen 18608
mp 18533 18557 18609
gen 18610
gen 18611
mp 75 18528 18612
intro 18613
= 18412 16514
imp 65 18615
all 18616
= 18418 48
ind 65
= 18424 1
= 1 4074
spec 49 1 1617
refl 48
law 18623
subst 18621 48 0 18622 18624
subst 18620 0 48 18625 18428
mp 18618 18619 18626
= 1415 1
= 18455 1
+ 64 5
* 6 17
= 1 18631
spec 62 1 1617
spec 61 5 18633
refl 16514
law 18635
subst 18632 16514 18630 18634 18636
= 18455 42
refl 18453
law 18639
subst 18638 59 64 1617 18640
subst 18629 18630 16514 18637 18641
subst 18628 18453 16514 18642 18460
intro 18643
gen 18644
mp 18617 18627 18645
gen 18646
mp 67 18614 18647
intro 18648
* 6 193
+ 18412 193
= 18650 18651
imp 61 18652
all 18653
+ 18418 0
= 16632 18655
ind 61
= 16636 1
+ 18424 0
= 1 18659
add0 18418
law 18661
refl 18655
law 18663
subst 18660 18655 18418 18662 18664
subst 4038 18418 18655 18665 18431
subst 18658 0 18655 18666 16640
mp 18656 18657 18667
* 168 6
= 18669 1
+ 4396 168
= 18671 1
+ 60 6
+ 69 5
+ 18674 168
= 18675 1
+ 60 5
s 18677
+ 18674 17
s 18679
= 18680 1
+ 18453 1
s 18682
+ 18455 5
s 18684
= 18685 1
+ 18453 193
+ 18455 6
= 18688 17633
refl 18687
law 18690
subst 18689 18453 18412 18463 18691
= 1 18688
addS 18453 1
law 18694
subst 18693 18687 18683 18695 18691
subst 18686 18687 18651 18692 18696
= 18680 193
+ 18674 1
+ 1403 5
= 18699 18700
+ 502 1
+ 1553 5
= 18702 18703
all 18704
spec 29 59 1617
spec 18705 1 18706
spec 18701 5 18707
refl 18678
law 18709
subst 18698 18677 18682 18708 18710
subst 18681 18683 18651 18697 18711
addS 60 5
law 18713
subst 18676 18678 18651 18712 18714
= 18671 17637
subst 18716 58 60 1617 16755
subst 18672 18673 18651 18715 18717
mulS 6 1
law 18719
subst 18670 16753 18651 18718 18720
intro 18721
gen 18722
mp 18654 18668 18723
gen 18724
mp 63 18649 18725
intro 18726
* 51 193
= 18728 193
imp 56 18729
all 18730
* 51 0
= 18732 0
ind 56
mul0 51
law 18735
mp 18733 18734 18736
* 51 6
= 18738 1
+ 55 51
+ 218 51
= 18741 1
+ 55 0
s 18743
+ 218 0
s 18745
= 18746 1
s 55
= 219 193
refl 18748
law 18750
subst 18749 55 1 1617 18751
= 18746 193
add0 55
law 18754
refl 18744
law 18756
subst 18753 18743 55 18755 18757
subst 18747 18748 193 18752 18758
addS 55 0
law 18760
subst 18742 18744 193 18759 18761
mulS 51 1
law 18763
subst 18739 18740 193 18762 18764
intro 18765
gen 18766
mp 18731 18737 18767
mp 57 18727 18768
intro 18769
= 12541 1
+ 18418 1
+ 18424 5
= 18773 1
= 18773 13
refl 18772
law 18776
subst 18775 18418 0 18428 18777
subst 18774 2 1 4071 18778
mulS 1 0
law 18780
subst 18771 18772 1 18779 18781
gen 18782
mp 54 18770 18783
intro 18784
* 0 193
= 18786 0
imp 49 18787
all 18788
* 0 0
= 18790 0
ind 49
mul0 0
law 18793
mp 18791 18792 18794
* 0 6
= 18796 1
+ 48 0
+ 4074 0
= 18799 1
add0 48
law 18801
subst 18800 48 0 1617 18802
mulS 0 1
law 18804
subst 18797 18798 0 18803 18805
intro 18806
gen 18807
mp 18789 18795 18808
mp 50 18785 18809
intro 18810
= 113 25
imp 18812 8045
= 128 8
imp 18814 4149
all 18815
spec 40 17 1617
spec 18816 5 18817
spec 18813 1 18818
= 135 1
= 17691 1
spec 14 5 1618
subst 18821 13 8 18822 1617
subst 18820 42 8 18823 17727
mp 36 18819 18824
intro 18825
gen 18826
gen 18827
gen 18828
mp 47 18811 18829
intro 18830
+ 17 193
= 18832 17631
imp 18833 37
imp 38 18834
all 18835
= 1626 1624
imp 18837 104
ind 38
subst 18379 1624 1 1630 1617
subst 1540 1626 1 18840 17650
intro 18841
mp 18838 18839 18842
= 17687 9
inj 25 8
law 18845
+ 112 6
= 18847 1
subst 18848 17631 9 18603 1617
= 1 18847
addS 17 1
law 18851
refl 18832
law 18853
subst 18850 18832 17687 18852 18854
subst 17689 18832 9 18849 18855
mp 18844 18846 18856
mp 36 1617 18857
intro 18858
intro 18859
gen 18860
mp 18836 18843 18861
gen 18862
gen 18863
mp 41 18831 18864
intro 18865
+ 112 18
= 18867 1
+ 1425 5
= 18869 1
+ 12499 1
+ 17 112
+ 18872 1
= 18873 13198
spec 12447 17 12448
spec 18874 1 18875
= 18869 13
spec 5741 5 5742
refl 19
law 18879
subst 18877 18 12499 18878 18880
subst 18870 18871 31 18876 18881
= 1 18869
+ 1425 1
= 18884 13197
spec 7582 5 7583
spec 18885 1 18886
subst 18883 19 20 18887 18880
subst 18868 19 31 18882 18888
gen 18889
gen 18890
gen 18891
mp 35 18866 18892
intro 18893
+ 17 13
+ 135 17
= 1 18896
spec 7582 1 7583
spec 12446 5 18898
refl 26
law 18900
subst 18897 26 18895 18899 18901
= 18867 113
refl 20
law 18904
subst 18903 8 13 12725 18905
subst 18868 18895 26 18902 18906
subst 18870 20 26 18907 18887
gen 18908
gen 18909
gen 18910
mp 30 18894 18911
intro 18912
+ 18 193
+ 17 17631
= 18914 18915
imp 21 18916
all 18917
+ 8 0
+ 5 1624
= 18919 18920
ind 21
+ 18 0
= 18923 1
= 18 25
= 1 1626
refl 1624
law 18927
subst 18926 1624 1 1630 18928
refl 8
law 18930
subst 18925 1 1624 18929 18931
add0 8
law 18933
subst 18924 8 18920 18932 18934
mp 18921 18922 18935
+ 1425 6
= 18937 1
s 19
s 18869
= 18940 1
s 20
s 18867
= 18943 1
+ 17 9
+ 112 18561
= 18946 113
= 1 17645
subst 18948 17631 9 18603 17661
refl 18945
law 18950
subst 18947 9 17631 18949 18951
= 1 18946
addS 17 8
law 18954
subst 18953 18945 18942 18955 18951
subst 18944 18945 18915 18952 18956
= 18940 193
refl 18939
law 18959
subst 18958 19 20 1617 18960
subst 18941 18942 18915 18957 18961
addS 18 1
law 18963
subst 18938 18939 18915 18962 18964
intro 18965
gen 18966
mp 18918 18936 18967
gen 18968
gen 18969
mp 24 18913 18970
intro 18971
= 17631 14984
imp 14 18973
all 18974
= 1624 2
ind 14
+ 0 5
= 1 18978
refl 2
law 18980
subst 18979 2 1 4071 18981
subst 18377 1 2 18982 1630
mp 18976 18977 18983
= 18561 1
s 13
= 1 14987
spec 11 1 1617
spec 10 5 18988
subst 18987 14984 18986 18989 15017
= 18561 193
refl 9
law 18992
subst 18991 8 13 1617 18993
subst 18985 18986 14984 18990 18994
subst 17646 9 14984 18995 18603
intro 18996
gen 18997
mp 18975 18984 18998
gen 18999
mp 16 18972 19000
intro 19001
+ 6 193
s 17631
= 19003 19004
imp 10 19005
all 19006
+ 193 0
= 19008 1625
ind 10
+ 6 0
= 19011 1
subst 17584 1 1624 18929 17607
add0 193
law 19014
subst 19012 193 1625 19013 19015
mp 19009 19010 19016
+ 168 6
= 19018 1
s 7
s 14990
= 19021 1
s 9
s 18561
= 19024 193
refl 19023
law 19026
subst 19025 9 17631 18949 19027
= 19021 193
refl 19020
law 19030
subst 19029 7 9 1617 19031
subst 19022 19023 19004 19028 19032
addS 6 1
law 19034
subst 19019 19020 19004 19033 19035
intro 19036
gen 19037
mp 19007 19017 19038
gen 19039
mp 12 19002 19040
intro 19041
+ 0 193
= 19043 193
imp 3 19044
all 19045
+ 0 0
= 19047 0
ind 3
add0 0
law 19050
mp 19048 19049 19051
+ 0 6
= 19053 1
s 2
s 18978
= 19056 193
refl 19055
law 19058
subst 19057 2 1 1617 19059
addS 0 1
law 19061
subst 19054 19055 193 19060 19062
intro 19063
gen 19064
mp 19046 19052 19065
mp 4 19042 19066"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 9
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 5
theorem result11 : part11.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part11.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 9 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 5 result11 bodyOk))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n6 : Nat, (((n1 + n6) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((Nat.succ n6) = n2) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → (((∀ n8 : Nat, (((n1 + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (n1 + n0)) → False)) → False) → (((Nat.succ 0) + n3) = (n1 + n0))) → ((((∀ n6 : Nat, ((((n1 + n0) + n6) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → False)) → False) → (((((n0 = 0) → (n4 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n0) → False)) → False) → ((((n0 * n4) + n6) = n3) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((n0 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((∀ n6 : Nat, (((n4 + n6) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n0) → False)) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = n4) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((Nat.succ n6) = n5) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n6) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n4) → False)) → False) → (((∀ n8 : Nat, (((n4 + n8) = (n7 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n2 = (n5 + (Nat.succ 0))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n6 : Nat, ((n1 + n6) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n1)) → (∃ n6 : Nat, (∃ n7 : Nat, (((Nat.succ n6) = n2) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) ∧ (∃ n8 : Nat, ((n1 + n8) = (n7 * n0)))))))))))) → ((((∃ n6 : Nat, (((Nat.succ 0) + n6) = (n1 + n0))) → (((Nat.succ 0) + n3) = (n1 + n0))) ∧ ((∃ n6 : Nat, (((n1 + n0) + n6) = (Nat.succ 0))) → (n3 = 0))) → ((((n0 = 0) → (n4 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ 0) + n6) = n0)) → (∃ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n0)) ∧ (((n0 * n4) + n6) = n3))))) → ((((∃ n6 : Nat, ((n0 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ (((∃ n6 : Nat, ((n4 + n6) = (Nat.succ 0))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n0)) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = n4)) → (∃ n6 : Nat, (∃ n7 : Nat, (((Nat.succ n6) = n5) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n6)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n6) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n6) * n9))) + n7)))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n4)) ∧ (∃ n8 : Nat, ((n4 + n8) = (n7 * n0)))))))))))) → (n2 = (n5 + (Nat.succ 0))))))))))))))) :=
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
