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
= 217 5
imp 1612 89
all 1613
imp 1614 89
= 1341 51
imp 1616 89
all 1617
imp 1618 89
imp 1619 1586
imp 1289 1586
= 217 569
imp 1622 89
all 1623
imp 1624 89
= 6 252
v n12
* 5 1627
s 1628
+ 1629 1
= 1630 258
imp 1631 89
all 1632
imp 1633 89
+ 263 1628
= 127 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 251 1642
imp 740 1643
all 1644
all 1645
imp 1646 834
imp 1647 89
imp 1648 89
imp 232 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
= 7 576
imp 1658 89
all 1659
imp 1660 89
+ 576 1
= 1662 1067
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1661 1667
imp 1668 89
imp 1669 89
imp 1657 1670
imp 1671 89
imp 1672 89
imp 1626 1673
imp 1674 89
imp 1675 89
all 1676
imp 1677 89
imp 1678 89
all 1679
imp 1680 89
imp 1300 1681
imp 1625 1682
imp 1683 89
imp 1621 1684
imp 1685 89
imp 1686 89
imp 1620 1687
imp 1688 89
+ 252 569
= 289 1690
imp 1691 89
all 1692
imp 1693 89
+ 51 17
+ 127 252
= 1695 1696
imp 1694 1697
+ 1690 1
= 1699 51
imp 1700 89
all 1701
imp 1702 89
imp 1703 1290
imp 1704 89
imp 1698 1705
imp 1706 89
= 252 0
imp 1708 1401
= 289 569
imp 1710 89
all 1711
imp 1712 89
* 569 17
+ 1714 1
= 1715 112
imp 1716 89
imp 1661 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1713 1722
imp 1723 89
imp 1709 1724
imp 1725 89
imp 1619 191
= 128 1067
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 950 1732
imp 1733 89
imp 1734 89
imp 1657 1735
imp 1736 89
imp 1737 89
imp 916 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
imp 905 1746
imp 1625 1747
imp 1748 89
imp 915 1749
imp 1750 89
imp 1751 89
imp 1727 1752
imp 1753 89
+ 1 51
= 112 1755
imp 1754 1756
imp 1726 1757
imp 1707 1758
imp 1689 1759
all 1760
all 1761
all 1762
all 1763
imp 1615 1764
imp 905 1765
all 1766
all 1767
= 1662 51
imp 1769 89
all 1770
imp 1771 89
imp 1772 1586
= 217 576
imp 1774 89
all 1775
imp 1776 89
v n13
* 5 1778
s 1779
+ 1780 1
= 1781 258
imp 1782 89
all 1783
imp 1784 89
+ 263 1779
= 127 1786
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
imp 251 1793
imp 740 1794
all 1795
all 1796
imp 1797 834
imp 1798 89
imp 1799 89
imp 232 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
= 1662 917
imp 1809 89
all 1810
imp 1811 89
imp 1812 89
imp 1661 1813
imp 1814 89
imp 1815 89
imp 1808 1816
imp 1817 89
imp 1818 89
imp 1626 1819
imp 1820 89
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
all 1825
imp 1826 89
imp 1300 1827
imp 1777 1828
imp 1829 89
imp 1621 1830
imp 1831 89
imp 1832 89
imp 1773 1833
imp 1834 89
+ 252 576
= 289 1836
imp 1837 89
all 1838
imp 1839 89
+ 127 569
= 1695 1841
imp 1840 1842
+ 1836 1
= 1844 51
imp 1845 89
all 1846
imp 1847 89
imp 1848 1290
imp 1849 89
imp 1843 1850
imp 1851 89
= 569 0
imp 1853 1401
= 289 576
imp 1855 89
all 1856
imp 1857 89
= 7 747
imp 1859 89
all 1860
imp 1861 89
* 576 17
+ 1863 1
= 1864 112
imp 1865 89
imp 1862 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1858 1871
imp 1872 89
imp 1854 1873
imp 1874 89
imp 1772 191
= 128 917
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
imp 950 1881
imp 1882 89
imp 1883 89
imp 1808 1884
imp 1885 89
imp 1886 89
imp 916 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 905 1895
imp 1777 1896
imp 1897 89
imp 915 1898
imp 1899 89
imp 1900 89
imp 1876 1901
imp 1902 89
imp 1903 1756
imp 1875 1904
imp 1852 1905
imp 1835 1906
all 1907
all 1908
all 1909
all 1910
imp 1615 1911
imp 901 1912
hyp
spec 1767 5 1914
spec 1913 1 1915
mp 905 1916 1914
mp 1615 1917 1914
intro 1918
intro 1919
gen 1920
gen 1921
intro 1922
= 127 1
= 6 1
+ 5 51
= 1 1926
spec 15 1 1914
spec 14 51 1928
refl 1755
law 1930
subst 1927 1755 289 1929 1931
= 1926 1
+ 1 0
s 1934
+ 5 0
s 1936
= 1937 193
add0 1
law 1939
refl 1935
law 1941
subst 1938 1934 1 1940 1942
addS 1 0
law 1944
subst 1933 1935 193 1943 1945
subst 1927 1755 193 1946 1931
subst 1925 1755 289 1929 1947
subst 1925 289 1755 1932 1948
= 128 6
imp 1950 89
all 1951
imp 1952 89
= 1285 5
imp 1954 89
all 1955
imp 1956 89
= 8 252
imp 1958 89
all 1959
imp 1960 89
imp 1961 1924
imp 1957 1962
spec 214 112 1914
spec 1963 193 1964
imp 1336 89
all 1966
imp 1657 89
all 1968
imp 1969 89
spec 892 252 1914
spec 1970 1 1971
= 1285 168
imp 1973 89
all 1974
imp 1975 89
imp 850 1322
all 1977
all 1978
* 112 780
s 1980
+ 1981 1
= 1982 859
imp 1983 89
all 1984
imp 1985 89
+ 864 1980
= 17 1987
imp 1988 89
all 1989
imp 1990 89
imp 1991 89
imp 1986 1992
imp 1993 89
imp 1994 89
imp 1979 1995
imp 1996 89
imp 1997 89
imp 232 1998
imp 1999 89
imp 2000 89
all 2001
imp 2002 89
imp 2003 89
all 2004
imp 2005 89
= 127 0
imp 1772 2007
imp 1619 2007
= 6 569
+ 747 1
= 2011 917
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
imp 1862 2016
imp 2017 89
imp 2018 89
imp 1808 2019
imp 2020 89
imp 2021 89
imp 2010 2022
imp 2023 89
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
all 2028
imp 2029 89
imp 1625 2030
imp 1777 2031
imp 2032 89
imp 2009 2033
imp 2034 89
imp 2035 89
imp 2008 2036
imp 2037 89
= 2011 51
imp 2039 89
all 2040
imp 2041 89
imp 2042 1708
imp 1772 1708
= 217 747
imp 2045 89
all 2046
imp 2047 89
= 6 576
v n14
* 5 2050
s 2051
+ 2052 1
= 2053 258
imp 2054 89
all 2055
imp 2056 89
+ 263 2051
= 127 2058
imp 2059 89
all 2060
imp 2061 89
imp 2062 89
imp 2057 2063
imp 2064 89
imp 251 2065
imp 740 2066
all 2067
all 2068
imp 2069 834
imp 2070 89
imp 2071 89
imp 232 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
= 7 780
imp 2081 89
all 2082
imp 2083 89
+ 780 1
v n10
* 5 2086
= 2085 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
imp 2084 2092
imp 2093 89
imp 2094 89
imp 2080 2095
imp 2096 89
imp 2097 89
imp 2049 2098
imp 2099 89
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
all 2104
imp 2105 89
imp 1777 2106
imp 2048 2107
imp 2108 89
imp 2044 2109
imp 2110 89
imp 2111 89
imp 2043 2112
imp 2113 89
s 576
= 169 2115
imp 2116 89
all 2117
imp 2118 89
imp 2119 1643
all 2120
all 2121
s 620
* 2123 5
s 2124
= 722 2125
imp 2126 89
all 2127
imp 2128 89
* 1 2125
+ 2130 112
= 17 2131
imp 2132 89
all 2133
imp 2134 89
imp 2135 89
imp 2129 2136
imp 2137 89
imp 2138 89
imp 2122 2139
imp 2140 89
imp 2141 89
imp 232 2142
imp 2143 89
imp 2144 89
all 2145
imp 2146 89
imp 2147 89
all 2148
imp 2149 89
= 1662 5
imp 2151 89
all 2152
imp 2153 89
= 1341 356
imp 2155 89
all 2156
imp 2157 89
imp 2154 2158
imp 2150 2159
imp 2114 2160
* 1 569
= 2085 51
imp 2163 89
all 2164
imp 2165 89
imp 2166 1853
imp 2042 1853
= 217 780
imp 2169 89
all 2170
imp 2171 89
= 6 747
v n15
* 5 2174
s 2175
+ 2176 1
= 2177 258
imp 2178 89
all 2179
imp 2180 89
+ 263 2175
= 127 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 2181 2187
imp 2188 89
imp 251 2189
imp 740 2190
all 2191
all 2192
imp 2193 834
imp 2194 89
imp 2195 89
imp 232 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 2201 89
all 2202
imp 2203 89
= 7 2086
imp 2205 89
all 2206
imp 2207 89
+ 2086 1
= 2209 1307
imp 2210 89
all 2211
imp 2212 89
imp 2213 89
imp 2208 2214
imp 2215 89
imp 2216 89
imp 2204 2217
imp 2218 89
imp 2219 89
imp 2173 2220
imp 2221 89
imp 2222 89
all 2223
imp 2224 89
imp 2225 89
all 2226
imp 2227 89
imp 2048 2228
imp 2172 2229
imp 2230 89
imp 2168 2231
imp 2232 89
imp 2233 89
imp 2167 2234
imp 2235 89
= 2011 5
imp 2237 89
all 2238
imp 2239 89
= 1662 17
imp 2241 89
all 2242
imp 2243 89
imp 2240 2244
imp 1808 2245
imp 2236 2246
all 2247
= 2209 51
imp 2249 89
all 2250
imp 2251 89
imp 2252 1290
imp 2166 1290
= 217 2086
imp 2255 89
all 2256
imp 2257 89
v n16
* 5 2259
s 2260
+ 2261 1
= 2262 258
imp 2263 89
all 2264
imp 2265 89
+ 263 2260
= 127 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
imp 2266 2272
imp 2273 89
imp 251 2274
imp 740 2275
all 2276
all 2277
imp 2278 834
imp 2279 89
imp 2280 89
imp 232 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
= 7 1306
imp 2290 89
all 2291
imp 2292 89
+ 1306 1
= 2294 1628
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
imp 2293 2299
imp 2300 89
imp 2301 89
imp 2289 2302
imp 2303 89
imp 2304 89
imp 1305 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2172 2313
imp 2258 2314
imp 2315 89
imp 2254 2316
imp 2317 89
imp 2318 89
imp 2253 2319
imp 2320 89
= 2085 5
imp 2322 89
all 2323
imp 2324 89
imp 2325 117
imp 2080 2326
imp 2321 2327
all 2328
all 2329
= 2294 51
imp 2331 89
all 2332
imp 2333 89
imp 2334 1290
= 217 1306
imp 2336 89
all 2337
imp 2338 89
v n17
* 5 2340
s 2341
+ 2342 1
= 2343 258
imp 2344 89
all 2345
imp 2346 89
+ 263 2341
= 127 2348
imp 2349 89
all 2350
imp 2351 89
imp 2352 89
imp 2347 2353
imp 2354 89
imp 251 2355
imp 740 2356
all 2357
all 2358
imp 2359 834
imp 2360 89
imp 2361 89
imp 232 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
= 1341 1779
imp 2371 89
all 2372
imp 2373 89
imp 2374 89
imp 1340 2375
imp 2376 89
imp 2377 89
imp 2370 2378
imp 2379 89
imp 2380 89
imp 1305 2381
imp 2382 89
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
all 2387
imp 2388 89
imp 1304 2389
imp 2339 2390
imp 2391 89
imp 1296 2392
imp 2393 89
imp 2394 89
imp 2335 2395
imp 2396 89
imp 2204 1377
imp 2397 2398
all 2399
all 2400
all 2401
spec 1383 569 1914
spec 2402 252 2403
spec 2330 127 2404
spec 2248 6 2405
spec 2161 2162 2406
mp 2038 2407 1914
imp 1066 1643
all 2409
all 2410
imp 2411 1101
imp 2412 89
imp 2413 89
imp 232 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
* 112 2086
s 2423
+ 2424 1
= 2425 2125
imp 2426 89
all 2427
imp 2428 89
+ 2130 2423
= 17 2430
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
imp 2429 2435
imp 2436 89
imp 2437 89
imp 2122 2438
imp 2439 89
imp 2440 89
imp 232 2441
imp 2442 89
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
all 2447
imp 2448 89
imp 2422 2449
imp 850 1794
all 2451
all 2452
* 112 1306
s 2454
+ 2455 1
= 2456 859
imp 2457 89
all 2458
imp 2459 89
+ 864 2454
= 17 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2460 2466
imp 2467 89
imp 2468 89
imp 2453 2469
imp 2470 89
imp 2471 89
imp 232 2472
imp 2473 89
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1808 2480
all 2481
spec 887 569 1914
spec 2482 5 2483
spec 2450 1 2484
mp 1336 2485 1914
mp 2006 2408 2486
* 576 112
+ 2488 1
= 2489 815
imp 2490 89
all 2491
imp 2492 89
= 1341 2488
imp 2494 89
all 2495
imp 2496 89
* 747 127
= 1662 2498
imp 2499 89
all 2500
imp 2501 89
+ 2498 1
= 2503 5
imp 2504 89
all 2505
imp 2506 89
imp 2507 2154
imp 2502 2508
= 2011 17
imp 2510 89
all 2511
imp 2512 89
imp 108 2240
imp 2513 2514
all 2515
spec 125 252 1914
spec 2516 1714 2517
spec 2509 2162 2518
imp 1853 1290
= 2489 127
imp 2521 89
imp 1862 2522
imp 2523 89
imp 2524 89
all 2525
imp 2526 89
imp 1858 2527
imp 2528 89
imp 2520 2529
imp 2530 89
= 356 1690
= 289 747
imp 2533 89
all 2534
imp 2535 89
+ 569 576
= 618 2537
= 576 0
imp 2539 191
* 747 5
+ 2541 1
= 2542 252
imp 2543 89
imp 2084 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 2536 2549
imp 2550 89
imp 2540 2551
imp 2552 89
= 1662 2541
imp 2554 89
all 2555
imp 2556 89
imp 2553 2557
imp 2538 2558
imp 2536 2559
= 289 780
imp 2561 89
all 2562
imp 2563 89
+ 576 747
= 6 2565
= 747 0
imp 2567 191
* 780 5
+ 2569 1
= 2570 17
imp 2571 89
imp 2208 2572
imp 2573 89
imp 2574 89
all 2575
imp 2576 89
imp 2564 2577
imp 2578 89
imp 2568 2579
imp 2580 89
= 2011 2569
imp 2582 89
all 2583
imp 2584 89
imp 2581 2585
imp 2566 2586
imp 2564 2587
all 2588
+ 747 17
= 6 2590
= 2085 148
imp 2592 89
all 2593
imp 2594 89
imp 1439 2595
imp 2591 2596
imp 550 2597
all 2598
all 2599
spec 1449 252 1914
spec 2600 569 2601
spec 2589 112 2602
spec 2560 17 2603
= 289 216
imp 2605 89
all 2606
imp 2607 89
imp 1615 302
imp 2608 2609
imp 108 302
imp 298 2611
all 2612
spec 125 51 1914
spec 2613 216 2614
spec 2610 569 2615
spec 102 51 1914
mp 2608 2616 2617
mp 1777 2618 1914
mp 1858 2604 2619
= 618 1
+ 51 112
= 289 2537
imp 2623 89
all 2624
imp 2625 89
= 2622 1690
imp 2626 2627
+ 2537 1
= 2629 51
imp 2630 89
all 2631
imp 2632 89
imp 2633 1586
imp 2634 89
imp 2628 2635
mp 2628 1914 1914
intro 2637
intro 2638
mp 2636 1914 2639
intro 2640
dne 2641
= 1341 2537
imp 2643 89
all 2644
imp 2645 89
imp 2154 302
imp 1858 2647
spec 2613 252 2614
spec 2648 1690 2649
spec 2610 252 2615
mp 2608 2651 2617
mp 1625 2652 1914
mp 1713 2650 2653
= 1690 1690
spec 2644 569 1914
refl 1690
law 2657
mp 2655 2656 2658
intro 2659
mp 2646 2654 2660
mp 2626 2642 2661
+ 112 51
+ 1 127
= 128 2664
spec 15 112 1914
spec 2665 51 2666
+ 127 51
= 1 2668
= 2668 1
+ 112 0
s 2671
+ 127 0
s 2673
= 2674 193
add0 112
law 2676
refl 2672
law 2678
subst 2675 2671 112 2677 2679
addS 112 0
law 2681
subst 2670 2672 356 2680 2682
refl 2663
law 2684
subst 2669 2663 356 2683 2685
subst 2621 2663 2622 2667 2686
subst 2621 2622 1690 2662 2687
mp 2532 2620 2688
mp 2531 2689 1914
mp 2497 2519 2690
= 2489 2488
imp 2692 89
all 2693
imp 2694 89
= 2503 2498
imp 2696 89
all 2697
imp 2698 89
imp 2507 2507
imp 2699 2700
* 780 252
+ 2702 1
= 2703 17
imp 2704 89
all 2705
imp 2706 89
= 2703 5
imp 2708 89
all 2709
imp 2710 89
imp 108 2711
imp 2707 2712
all 2713
spec 125 1714 1914
spec 2714 1714 2715
spec 2701 2162 2716
= 1714 1714
= 2488 1
imp 2719 2507
spec 110 1714 1914
spec 2720 1714 2721
refl 1714
law 2723
mp 2718 2722 2724
mp 2695 2717 2725
* 576 5
+ 2727 1
= 2728 815
imp 2729 89
all 2730
imp 2731 89
= 2489 2727
imp 2733 89
all 2734
imp 2735 89
* 747 17
= 2503 2737
imp 2738 89
all 2739
imp 2740 89
+ 2737 1
= 2742 5
imp 2743 89
all 2744
imp 2745 89
imp 2746 2507
imp 2741 2747
* 569 1
spec 2714 2749 2715
spec 2748 2162 2750
= 1662 576
imp 2752 89
all 2753
imp 2754 89
= 2011 747
imp 2756 89
all 2757
imp 2758 89
= 2503 2541
imp 2760 89
all 2761
imp 2762 89
imp 692 2763
imp 2759 2764
= 2085 780
imp 2766 89
all 2767
imp 2768 89
* 780 17
+ 2770 1
= 2771 2569
imp 2772 89
all 2773
imp 2774 89
imp 108 2775
imp 2769 2776
all 2777
= 2209 112
imp 2779 89
all 2780
imp 2781 89
* 2086 17
+ 2783 1
= 2784 148
imp 2785 89
all 2786
imp 2787 89
imp 108 2788
imp 2782 2789
all 2790
all 2791
spec 157 569 1914
spec 2792 569 2793
spec 2778 17 2794
spec 2765 1 2795
spec 92 569 1914
mp 2755 2796 2797
= 25 17
imp 2799 89
all 2800
imp 2801 89
imp 1772 1401
imp 909 1401
= 6 112
= 1285 917
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
imp 1532 2810
imp 2811 89
imp 2812 89
imp 1808 2813
imp 2814 89
imp 2815 89
imp 2805 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 901 2824
imp 1777 2825
imp 2826 89
imp 2804 2827
imp 2828 89
imp 2829 89
imp 2803 2830
imp 2831 89
imp 2042 1290
= 1341 2087
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
imp 1340 2838
imp 2839 89
imp 2840 89
imp 2080 2841
imp 2842 89
imp 2843 89
imp 1305 2844
imp 2845 89
imp 2846 89
all 2847
imp 2848 89
imp 2849 89
all 2850
imp 2851 89
imp 1304 2852
imp 2048 2853
imp 2854 89
imp 1296 2855
imp 2856 89
imp 2857 89
imp 2833 2858
imp 2859 89
= 113 112
imp 2861 89
all 2862
imp 2863 89
imp 2422 692
imp 2864 2865
imp 2860 2866
imp 2048 2867
imp 2166 1586
= 1662 1307
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
imp 1661 2874
imp 2875 89
imp 2876 89
imp 2204 2877
imp 2878 89
imp 2879 89
imp 1626 2880
imp 2881 89
imp 2882 89
all 2883
imp 2884 89
imp 2885 89
all 2886
imp 2887 89
imp 1300 2888
imp 2172 2889
imp 2890 89
imp 1621 2891
imp 2892 89
imp 2893 89
imp 2869 2894
imp 2895 89
= 128 17
imp 2897 89
all 2898
imp 2899 89
imp 1808 1957
imp 2900 2901
imp 2896 2902
imp 2172 2903
all 2904
imp 1619 1290
= 2011 1628
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
imp 1862 2911
imp 2912 89
imp 2913 89
imp 2289 2914
imp 2915 89
imp 2916 89
imp 1305 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 1625 2925
imp 2258 2926
imp 2927 89
imp 2906 2928
imp 2929 89
imp 2930 89
imp 2253 2931
imp 2932 89
= 1341 5
imp 2934 89
all 2935
imp 2936 89
imp 2080 2937
imp 117 2938
imp 2933 2939
imp 2258 2940
all 2941
all 2942
imp 2204 692
imp 117 2944
imp 2397 2945
imp 2339 2946
all 2947
all 2948
all 2949
spec 1458 569 1914
spec 2950 17 2951
spec 2943 5 2952
spec 2905 5 2953
spec 2868 1 2954
mp 1777 2955 1914
mp 2832 2956 1914
spec 92 5 1914
mp 2802 2957 2958
mp 1336 2959 1914
mp 121 2798 2960
mp 2736 2751 2961
= 2749 2162
= 2727 1
imp 2964 2746
spec 110 2749 1914
spec 2965 2162 2966
* 576 1
* 1 576
= 2968 2969
spec 66 569 1914
spec 2970 1 2971
mp 2963 2967 2972
mp 2732 2962 2973
mp 2493 2726 2974
mp 2493 2691 2975
mp 1345 2487 2976
mp 1976 1914 2977
intro 2978
gen 2979
mp 1967 1972 2980
intro 2981
dne 2982
mp 1953 1965 2983
= 127 193
imp 2985 89
all 2986
spec 395 112 1914
imp 916 2022
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 1625 2996
imp 1777 2997
imp 2998 89
imp 1727 2999
imp 3000 89
imp 3001 89
imp 1876 3002
imp 3003 89
imp 3004 302
imp 1625 3005
imp 1777 3006
imp 2042 191
= 128 2087
imp 3009 89
all 3010
imp 3011 89
imp 3012 89
imp 950 3013
imp 3014 89
imp 3015 89
imp 2080 3016
imp 3017 89
imp 3018 89
imp 916 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 905 3027
imp 2048 3028
imp 3029 89
imp 915 3030
imp 3031 89
imp 3032 89
imp 3008 3033
imp 3034 89
imp 3035 302
imp 905 3036
imp 2048 3037
all 3038
spec 1473 252 1914
spec 3039 127 3040
spec 3007 112 3041
mp 1625 3042 1914
mp 1300 3043 1914
mp 1689 3044 1914
mp 417 2988 3045
imp 1808 89
all 3047
imp 3048 89
spec 892 569 1914
spec 3049 1 3050
= 722 569
imp 3052 89
all 3053
imp 3054 89
= 619 5
imp 3056 89
all 3057
imp 3058 89
= 1 569
refl 252
law 3061
subst 3060 252 6 1914 3062
= 619 6
imp 3064 89
all 3065
imp 3066 89
imp 692 3067
spec 175 17 1914
spec 3068 5 3069
imp 1066 1794
all 3071
all 3072
imp 3073 1101
imp 3074 89
imp 3075 89
imp 232 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 89
all 3082
imp 3083 89
imp 1957 132
imp 3084 3085
imp 2896 3086
imp 2252 2007
imp 2010 2917
imp 3089 89
imp 3090 89
all 3091
imp 3092 89
imp 3093 89
all 3094
imp 3095 89
imp 1625 3096
imp 2258 3097
imp 3098 89
imp 2009 3099
imp 3100 89
imp 3101 89
imp 3088 3102
imp 3103 89
= 1285 17
imp 3105 89
all 3106
imp 3107 89
imp 2937 3108
imp 2080 3109
imp 3104 3110
all 3111
imp 1772 1290
= 2085 1779
imp 3114 89
all 3115
imp 3116 89
imp 3117 89
imp 2084 3118
imp 3119 89
imp 3120 89
imp 2370 3121
imp 3122 89
imp 3123 89
imp 1305 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 1777 3132
imp 2339 3133
imp 3134 89
imp 3113 3135
imp 3136 89
imp 3137 89
imp 2335 3138
imp 3139 89
imp 2154 117
imp 2204 3141
imp 3140 3142
all 3143
all 3144
+ 1627 1
= 3146 51
imp 3147 89
all 3148
imp 3149 89
imp 3150 1290
= 217 1627
imp 3152 89
all 3153
imp 3154 89
v n18
* 5 3156
s 3157
+ 3158 1
= 3159 258
imp 3160 89
all 3161
imp 3162 89
+ 263 3157
= 127 3164
imp 3165 89
all 3166
imp 3167 89
imp 3168 89
imp 3163 3169
imp 3170 89
imp 251 3171
imp 740 3172
all 3173
all 3174
imp 3175 834
imp 3176 89
imp 3177 89
imp 232 3178
imp 3179 89
imp 3180 89
all 3181
imp 3182 89
imp 3183 89
all 3184
imp 3185 89
= 1341 2051
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
imp 1340 3191
imp 3192 89
imp 3193 89
imp 3186 3194
imp 3195 89
imp 3196 89
imp 1305 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 1304 3205
imp 3155 3206
imp 3207 89
imp 1296 3208
imp 3209 89
imp 3210 89
imp 3151 3211
imp 3212 89
imp 2289 1377
imp 3213 3214
all 3215
all 3216
all 3217
spec 1383 576 1914
spec 3218 112 3219
spec 3145 17 3220
spec 3112 5 3221
spec 3087 1 3222
mp 2860 3223 1914
mp 1657 3224 1914
imp 2539 1586
= 2503 252
imp 3227 89
imp 2084 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 2536 3233
imp 3234 89
imp 3226 3235
imp 3236 89
= 620 2565
imp 2567 2007
= 2703 569
imp 3240 89
imp 2208 3241
imp 3242 89
imp 3243 89
all 3244
imp 3245 89
imp 2564 3246
imp 3247 89
imp 3239 3248
imp 3249 89
imp 2585 1957
imp 3250 3251
imp 3238 3252
imp 2564 3253
= 289 2086
imp 3255 89
all 3256
imp 3257 89
+ 747 780
= 846 3259
= 780 0
imp 3261 1401
= 2784 576
imp 3263 89
imp 2293 3264
imp 3265 89
imp 3266 89
all 3267
imp 3268 89
imp 3258 3269
imp 3270 89
imp 3262 3271
imp 3272 89
* 2086 5
= 2085 3274
imp 3275 89
all 3276
imp 3277 89
imp 3278 108
imp 3273 3279
imp 3260 3280
imp 3258 3281
all 3282
= 289 1306
imp 3284 89
all 3285
imp 3286 89
+ 780 2086
= 168 3288
= 2086 0
imp 3290 1401
= 7 1627
imp 3292 89
all 3293
imp 3294 89
* 1306 17
+ 3296 1
= 3297 112
imp 3298 89
imp 3295 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3287 3304
imp 3305 89
imp 3291 3306
imp 3307 89
* 1306 5
= 2209 3309
imp 3310 89
all 3311
imp 3312 89
imp 3313 108
imp 3308 3314
imp 3289 3315
imp 3287 3316
all 3317
all 3318
+ 2086 112
= 168 3320
= 2294 1533
imp 3322 89
all 3323
imp 3324 89
imp 3325 108
imp 1598 3326
imp 3321 3327
imp 417 3328
all 3329
all 3330
all 3331
spec 1610 569 1914
spec 3332 576 3333
spec 3319 127 3334
spec 3283 112 3335
spec 3254 1 3336
spec 2610 576 2615
mp 2608 3338 2617
mp 2048 3339 1914
mp 2536 3337 3340
= 620 1
+ 51 127
= 289 2565
imp 3344 89
all 3345
imp 3346 89
= 3343 2537
imp 3347 3348
+ 2565 1
= 3350 51
imp 3351 89
all 3352
imp 3353 89
imp 3354 2007
imp 3355 89
imp 3349 3356
mp 3349 1914 1914
intro 3358
intro 3359
mp 3357 1914 3360
intro 3361
dne 3362
= 1662 2565
imp 3364 89
all 3365
imp 3366 89
imp 2240 302
imp 2536 3368
spec 2613 569 2614
spec 3369 2537 3370
mp 1858 3371 2619
= 2537 2537
spec 3365 576 1914
refl 2537
law 3375
mp 3373 3374 3376
intro 3377
mp 3367 3372 3378
mp 3347 3363 3379
+ 1 252
= 1285 3381
spec 15 127 1914
spec 3382 51 3383
+ 252 51
= 1 3385
= 3385 1
+ 252 0
s 3388
= 3389 193
add0 127
law 3391
refl 2674
law 3393
subst 3390 2673 127 3392 3394
addS 127 0
law 3396
subst 3387 2674 618 3395 3397
refl 2668
law 3399
subst 3386 2668 618 3398 3400
subst 3342 2668 3343 3384 3401
subst 3342 3343 2537 3380 3402
mp 2538 3341 3403
mp 3237 3404 1914
= 1 2541
* 747 1
* 1 747
= 3407 3408
spec 66 576 1914
spec 3409 1 3410
refl 2968
law 3412
subst 3406 2968 2969 3411 3413
= 169 2086
imp 3415 89
all 3416
imp 3417 89
imp 3418 1643
all 3419
all 3420
s 747
* 3422 5
s 3423
= 2425 3424
imp 3425 89
all 3426
imp 3427 89
* 1 3424
+ 3429 2423
= 17 3430
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
imp 3428 3435
imp 3436 89
imp 3437 89
imp 3421 3438
imp 3439 89
imp 3440 89
imp 232 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
= 1341 569
imp 3450 89
all 3451
imp 3452 89
= 169 1306
imp 3454 89
all 3455
imp 3456 89
imp 3457 1794
all 3458
all 3459
s 780
* 3461 5
s 3462
= 722 3463
imp 3464 89
all 3465
imp 3466 89
* 1 3463
+ 3468 112
= 17 3469
imp 3470 89
all 3471
imp 3472 89
imp 3473 89
imp 3467 3474
imp 3475 89
imp 3476 89
imp 3460 3477
imp 3478 89
imp 3479 89
imp 232 3480
imp 3481 89
imp 3482 89
all 3483
imp 3484 89
imp 3485 89
all 3486
imp 3487 89
imp 3488 2240
imp 2755 3489
imp 2236 3490
imp 2172 3491
imp 2252 2539
imp 2166 2539
= 6 780
imp 3495 2305
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 2172 3503
imp 2258 3504
imp 3505 89
imp 3494 3506
imp 3507 89
imp 3508 89
imp 3493 3509
imp 3510 89
imp 2080 2325
imp 2513 3512
imp 3511 3513
imp 2258 3514
all 3515
= 3146 1779
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
imp 3295 3521
imp 3522 89
imp 3523 89
imp 2370 3524
imp 3525 89
imp 3526 89
imp 1305 3527
imp 3528 89
imp 3529 89
all 3530
imp 3531 89
imp 3532 89
all 3533
imp 3534 89
imp 2258 3535
imp 2339 3536
imp 3537 89
imp 2253 3538
imp 3539 89
imp 3540 89
imp 2335 3541
imp 3542 89
= 2209 5
imp 3544 89
all 3545
imp 3546 89
imp 2204 3547
imp 117 3548
imp 3543 3549
imp 2339 3550
all 3551
all 3552
imp 2289 692
imp 117 3554
imp 3213 3555
imp 3155 3556
all 3557
all 3558
all 3559
spec 1458 576 1914
spec 3560 569 3561
spec 3553 252 3562
spec 3516 252 3563
spec 3492 2969 3564
mp 2048 3565 1914
mp 2114 3566 1914
spec 92 252 1914
mp 3453 3567 3568
imp 568 1794
all 3570
all 3571
* 127 1306
s 3573
+ 3574 1
* 356 5
s 3576
= 3575 3577
imp 3578 89
all 3579
imp 3580 89
* 1 3577
+ 3582 3573
= 17 3583
imp 3584 89
all 3585
imp 3586 89
imp 3587 89
imp 3581 3588
imp 3589 89
imp 3590 89
imp 3572 3591
imp 3592 89
imp 3593 89
imp 232 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 2119 1794
all 3603
all 3604
= 2456 2125
imp 3606 89
all 3607
imp 3608 89
+ 2130 2454
= 17 3610
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3609 3615
imp 3616 89
imp 3617 89
imp 3605 3618
imp 3619 89
imp 3620 89
imp 232 3621
imp 3622 89
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3084 3629
imp 850 2066
all 3631
all 3632
* 112 1627
s 3634
+ 3635 1
= 3636 859
imp 3637 89
all 3638
imp 3639 89
+ 864 3634
= 17 3641
imp 3642 89
all 3643
imp 3644 89
imp 3645 89
imp 3640 3646
imp 3647 89
imp 3648 89
imp 3633 3649
imp 3650 89
imp 3651 89
imp 232 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
imp 3657 89
all 3658
imp 3659 89
imp 2080 3660
all 3661
spec 887 576 1914
spec 3662 5 3663
spec 3630 1 3664
mp 1657 3665 1914
subst 3602 6 252 3063 3666
mp 3449 3569 3667
subst 2240 2969 2968 3414 3668
mp 2557 3405 3669
mp 692 3225 3670
mp 117 3070 3671
subst 3059 6 252 3063 3672
mp 3055 1914 3673
intro 3674
gen 3675
mp 1969 3051 3676
intro 3677
dne 3678
mp 568 1914 3679
intro 3680
gen 3681
mp 2987 3046 3682
intro 3683
dne 3684
mp 950 2984 3685
subst 1924 193 1755 1949 3686
intro 3687
intro 3688
intro 3689
intro 3690
gen 3691
gen 3692
gen 3693
gen 3694
intro 3695
intro 3696
gen 3697
gen 3698
mp 1768 1923 3699
intro 3700
imp 436 89
spec 896 1 1914
spec 895 5 3703
= 722 112
imp 3705 89
all 3706
imp 3707 89
spec 181 17 1914
* 127 6
+ 3710 1
= 3711 112
imp 3712 89
all 3713
imp 3714 89
= 722 3710
imp 3716 89
all 3717
imp 3718 89
* 252 168
= 619 3720
imp 3721 89
all 3722
imp 3723 89
+ 3720 1
= 3725 5
imp 3726 89
all 3727
imp 3728 89
imp 3729 3059
imp 3724 3730
+ 620 1
= 3732 17
imp 3733 89
all 3734
imp 3735 89
= 3732 5
imp 3737 89
all 3738
imp 3739 89
imp 108 3740
imp 3736 3741
all 3742
* 112 193
spec 125 168 1914
spec 3743 3744 3745
spec 3731 17 3746
+ 252 127
+ 3748 1
= 3749 3710
imp 3750 89
all 3751
imp 3752 89
= 722 3748
imp 3754 89
all 3755
imp 3756 89
+ 569 252
= 619 3758
imp 3759 89
all 3760
imp 3761 89
+ 3758 1
= 3763 5
imp 3764 89
all 3765
imp 3766 89
imp 3767 3059
imp 3762 3768
spec 3743 1584 3745
spec 3769 3744 3770
= 356 1
imp 3772 3059
spec 110 168 1914
spec 3773 1584 3774
mp 1585 3775 1914
mp 3757 3771 3776
+ 1533 127
+ 3778 1
= 3779 3710
imp 3780 89
all 3781
imp 3782 89
= 3749 3778
imp 3784 89
all 3785
imp 3786 89
* 252 17
+ 3788 252
= 3763 3789
imp 3790 89
all 3791
imp 3792 89
+ 3789 1
= 3794 5
imp 3795 89
all 3796
imp 3797 89
imp 3798 3767
imp 3793 3799
+ 576 569
+ 3801 1
= 3802 17
imp 3803 89
all 3804
imp 3805 89
= 3802 5
imp 3807 89
all 3808
imp 3809 89
imp 108 3810
imp 3806 3811
all 3812
+ 311 112
spec 125 1584 1914
spec 3813 3814 3815
spec 3800 3744 3816
= 128 127
imp 3818 89
all 3819
imp 3820 89
= 1341 3788
imp 3822 89
all 3823
imp 3824 89
+ 3788 5
= 3763 3826
imp 3827 89
all 3828
imp 3829 89
imp 1957 3830
imp 3825 3831
* 569 112
= 1662 3833
imp 3834 89
all 3835
imp 3836 89
+ 576 17
+ 3838 1
+ 3833 5
= 3839 3840
imp 3841 89
all 3842
imp 3843 89
imp 108 3844
imp 3837 3845
all 3846
= 2011 112
imp 3848 89
all 3849
imp 3850 89
+ 2590 1
= 3852 135
imp 3853 89
all 3854
imp 3855 89
imp 108 3856
imp 3851 3857
all 3858
all 3859
spec 144 127 1914
spec 3860 311 3861
spec 3847 112 3862
spec 3832 112 3863
mp 1602 3864 1914
spec 92 112 1914
mp 3821 3865 3866
mp 3787 3817 3867
= 3814 3744
= 3778 1
imp 3870 3798
spec 110 3814 1914
spec 3871 3744 3872
+ 1113 112
= 1 3710
= 3710 1
* 112 289
+ 51 5
* 127 3878
= 3879 1
+ 112 1113
spec 2665 1113 2666
* 112 51
+ 3883 311
* 127 51
+ 3885 1533
= 3886 1
+ 112 311
+ 127 1533
= 3889 128
* 127 1
* 1 127
= 3891 3892
spec 66 112 1914
spec 3893 1 3894
refl 3888
law 3896
subst 3890 311 1113 3895 3897
+ 1 1533
= 3886 3899
spec 53 112 1914
refl 3884
law 3902
subst 3900 3883 112 3901 3903
subst 3887 3888 3881 3898 3904
* 127 289
+ 3885 3891
= 3906 3907
* 252 8
* 252 5
* 252 1
+ 3910 3911
= 3909 3912
all 3913
spec 74 112 1914
spec 3914 51 3915
spec 3908 1 3916
subst 3880 3884 3881 3905 3917
subst 3880 3881 3874 3882 3918
= 3710 3891
refl 3744
law 3921
subst 3920 193 289 1948 3922
subst 3876 3877 3874 3919 3923
subst 3875 3744 3874 3924 3922
= 3778 2664
refl 3814
law 3927
subst 3926 311 1113 3895 3928
subst 3870 3874 3744 3925 3929
mp 3869 3873 3930
mp 3783 3868 3931
mp 3753 3777 3932
mp 3719 3747 3933
all 1589
imp 3935 89
= 3711 146
imp 3937 89
all 3938
imp 3939 89
= 3725 1163
imp 3941 89
all 3942
imp 3943 89
+ 1163 1
= 3945 5
imp 3946 89
all 3947
imp 3948 89
imp 3949 3729
imp 3944 3950
* 569 356
+ 3952 1
= 3953 17
imp 3954 89
all 3955
imp 3956 89
= 3953 5
imp 3958 89
all 3959
imp 3960 89
imp 108 3961
imp 3957 3962
all 3963
spec 125 3744 1914
spec 3964 148 3965
spec 3951 17 3966
= 1285 252
imp 3968 89
all 3969
imp 3970 89
= 3725 3910
imp 3972 89
all 3973
imp 3974 89
imp 186 3975
imp 3971 3976
* 569 5
= 1715 3978
imp 3979 89
all 3980
imp 3981 89
imp 108 3982
imp 3453 3983
all 3984
= 1662 112
imp 3986 89
all 3987
imp 3988 89
= 1864 148
imp 3990 89
all 3991
imp 3992 89
imp 108 3993
imp 3989 3994
all 3995
all 3996
spec 157 112 1914
spec 3997 112 3998
spec 3985 193 3999
spec 3977 5 4000
mp 3821 4001 3866
mp 436 4002 1914
mp 3940 3967 4003
imp 2007 191
+ 3910 1
= 4006 127
imp 4007 89
imp 1340 4008
imp 4009 89
imp 4010 89
all 4011
imp 4012 89
imp 1266 4013
imp 4014 89
imp 4005 4015
imp 4016 89
all 4008
imp 4018 89
imp 4017 4019
= 1403 252
imp 4021 89
imp 480 4022
imp 4023 89
imp 4024 89
all 4025
imp 4026 89
imp 298 4027
imp 4028 89
imp 1402 4029
imp 4030 89
all 4022
imp 4032 89
imp 4031 4033
all 4034
spec 1582 17 1914
spec 4035 112 4036
spec 4020 5 4037
mp 1598 4038 1914
mp 3936 4004 4039
mp 3715 3934 4040
mp 3708 3709 4041
intro 4042
mp 3702 3704 4043
intro 4044
intro 4045
intro 4046
intro 4047
gen 4048
gen 4049
gen 4050
gen 4051
gen 4052
mp 1611 3701 4053
intro 4054
imp 1494 89
all 4056
= 1 127
imp 1401 4058
= 1502 252
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
imp 436 4064
imp 4065 89
imp 298 4066
imp 4067 89
imp 4059 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
spec 1517 17 1914
spec 4073 5 4074
all 1555
imp 4076 89
spec 1555 1 1914
imp 1586 1290
+ 1523 1
= 4080 252
imp 4081 89
imp 1532 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
imp 417 4087
imp 4088 89
imp 4079 4089
imp 4090 89
imp 1586 4058
+ 3891 5
= 4093 252
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 950 4098
imp 4099 89
imp 417 4100
imp 4101 89
imp 4092 4102
imp 4103 89
imp 4104 1554
imp 4091 4105
imp 2007 1401
+ 3788 1
= 4108 569
imp 4109 89
imp 1340 4110
imp 4111 89
imp 4112 89
all 4113
imp 4114 89
imp 1266 4115
imp 4116 89
imp 4107 4117
imp 4118 89
= 1 252
imp 2007 4120
+ 3911 5
= 4122 569
imp 4123 89
all 4124
imp 4125 89
imp 4126 89
imp 1532 4127
imp 4128 89
imp 1266 4129
imp 4130 89
imp 4121 4131
imp 4132 89
imp 4133 1535
imp 4119 4134
all 4135
= 1553 576
imp 4137 89
imp 950 4138
imp 4139 89
imp 4140 89
all 4141
imp 4142 89
imp 550 4143
imp 4144 89
imp 1552 4145
imp 4146 89
imp 1290 3060
= 1483 576
imp 4149 89
all 4150
imp 4151 89
imp 4152 89
imp 480 4153
imp 4154 89
imp 550 4155
imp 4156 89
imp 4148 4157
imp 4158 89
= 1403 569
imp 4159 4160
imp 4147 4161
all 4162
all 4163
spec 1576 112 1914
spec 4164 17 4165
spec 4136 5 4166
spec 4106 1 4167
mp 1564 4168 1914
mp 1494 4169 1914
mp 1404 4078 4170
intro 4171
mp 4077 1914 4172
intro 4173
gen 4174
mp 4057 4075 4175
intro 4176
dne 4177
intro 4178
gen 4179
gen 4180
gen 4181
mp 1583 4055 4182
intro 4183
imp 1290 89
imp 4104 1557
imp 4091 4186
imp 417 4187
imp 4133 1538
imp 4119 4189
imp 1266 4190
all 4191
imp 4160 89
imp 480 4193
imp 4194 89
imp 4159 4195
imp 4147 4196
imp 550 4197
all 4198
all 4199
spec 1570 112 1914
spec 4200 17 4201
spec 4192 5 4202
spec 4188 1 4203
= 0 17
imp 4205 89
= 2 112
imp 4207 89
all 4208
imp 4209 89
= 0 1
imp 4211 89
imp 4212 302
imp 97 4213
spec 210 0 1914
spec 4214 17 4215
spec 97 17 1914
mp 4210 4216 4217
refl 0
law 4219
subst 191 0 17 1914 4220
mp 1290 1914 4221
intro 4222
mp 4206 4218 4223
mp 550 4204 4224
mp 1564 4225 1914
mp 1494 4226 1914
mp 1404 1914 1914
intro 4228
intro 4229
mp 1406 4227 4230
intro 4231
dne 4232
mp 1404 1914 4233
intro 4234
= 502 1
mp 1482 1914 1914
intro 4237
intro 4238
mp 1493 1914 4239
intro 4240
dne 4241
mp 1290 4242 1914
spec 3 1 1914
= 502 13
= 406 1
* 0 5
spec 49 5 1914
* 1 17
= 406 4249
refl 69
law 4251
subst 4250 17 0 1914 4252
subst 4246 4247 0 4248 4253
refl 1403
law 4255
subst 4245 69 0 4254 4256
subst 4236 2 1 4244 4257
subst 4236 1 112 4243 4258
mp 1404 1914 4259
intro 4260
mp 4185 4235 4261
intro 4262
dne 4263
intro 4264
intro 4265
gen 4266
gen 4267
gen 4268
gen 4269
mp 1577 4184 4270
intro 4271
mp 1561 1914 1914
intro 4273
intro 4274
mp 1563 1914 4275
intro 4276
dne 4277
mp 550 4278 1914
= 169 127
imp 4280 89
all 4281
imp 4282 89
= 502 127
imp 4284 89
imp 4283 4285
imp 4286 89
+ 3891 17
= 4288 252
imp 4289 89
all 4290
imp 4291 89
imp 4292 89
imp 4283 4293
imp 4294 89
imp 1522 4290
imp 4296 89
* 252 127
+ 4298 1
= 4299 569
imp 4300 89
imp 1340 4301
imp 4302 89
= 112 1
= 5 17
imp 4305 89
imp 4304 4306
+ 1523 5
= 4308 252
imp 4309 89
imp 568 4310
imp 4311 89
+ 4298 17
= 4313 569
imp 4314 89
imp 3055 4315
imp 4316 89
= 4006 569
imp 4318 89
imp 1340 4319
imp 4320 89
= 127 5
imp 4322 1541
imp 4323 89
imp 4321 4324
imp 4317 4325
= 619 576
imp 4327 89
all 4328
imp 4329 89
* 569 252
+ 4331 112
= 4332 576
imp 4333 89
imp 4330 4334
imp 4335 89
+ 3978 1
= 4337 576
imp 4338 89
imp 1661 4339
imp 4340 89
= 252 5
imp 4304 89
imp 4342 4343
imp 4344 89
imp 4341 4345
imp 4336 4346
all 4347
= 722 747
imp 4349 89
all 4350
imp 4351 89
* 576 569
+ 4353 17
= 4354 747
imp 4355 89
imp 4352 4356
imp 4357 89
= 2728 747
imp 4359 89
imp 1862 4360
imp 4361 89
= 569 5
imp 4363 1541
imp 4364 89
imp 4362 4365
imp 4358 4366
all 4367
all 4368
= 722 780
imp 4370 89
all 4371
imp 4372 89
* 747 112
+ 4374 17
= 4375 780
imp 4376 89
imp 4373 4377
imp 4378 89
= 2542 780
imp 4380 89
imp 2084 4381
imp 4382 89
imp 4383 1543
imp 4379 4384
all 4385
all 4386
all 4387
= 1524 2086
imp 4389 89
imp 1522 4390
imp 4391 89
= 1534 2086
imp 4393 89
imp 1532 4394
imp 4395 89
imp 4396 1543
imp 4392 4397
all 4398
all 4399
all 4400
all 4401
spec 1550 252 1914
spec 4402 127 4403
spec 4388 112 4404
spec 4369 5 4405
spec 4348 1 4406
spec 4326 17 4407
mp 4312 4408 1914
mp 4297 4409 1914
mp 4305 1914 1914
intro 4411
intro 4412
mp 4307 4410 4413
intro 4414
dne 4415
subst 4303 5 17 4416 1914
intro 4417
mp 1522 1914 1914
mp 4289 4419 1914
intro 4420
mp 4297 4418 4421
mp 1528 1914 4422
intro 4423
gen 4424
mp 4291 1914 4425
intro 4426
dne 4427
intro 4428
mp 4292 1914 1914
intro 4430
intro 4431
mp 4294 1914 4432
intro 4433
dne 4434
mp 4292 4429 4435
intro 4436
mp 4283 1914 1914
intro 4438
intro 4439
mp 4294 1914 4440
intro 4441
dne 4442
mp 4283 4437 4443
intro 4444
= 5 127
imp 1586 4446
imp 417 4295
imp 4448 89
imp 4447 4449
mp 4448 1914 1914
intro 4451
intro 4452
mp 4450 1914 4453
intro 4454
dne 4455
mp 417 4456 1914
mp 4295 4445 4457
intro 4458
mp 1554 1914 1914
intro 4460
intro 4461
mp 1556 1914 4462
intro 4463
dne 4464
mp 1554 4459 4465
intro 4466
mp 950 1914 1914
intro 4468
intro 4469
mp 1556 1914 4470
intro 4471
dne 4472
mp 950 4467 4473
intro 4474
mp 1557 4475 1914
mp 4287 1914 4476
intro 4477
gen 4478
mp 1559 4279 4479
intro 4480
dne 4481
intro 4482
intro 4483
intro 4484
gen 4485
gen 4486
gen 4487
gen 4488
mp 1571 4272 4489
intro 4490
= 252 193
imp 4492 89
all 4493
spec 395 127 1914
= 289 356
imp 4496 89
all 4497
imp 4498 89
= 289 618
imp 4500 89
all 4501
imp 4502 89
imp 3059 302
imp 4503 4504
spec 2613 168 2614
spec 4505 127 4506
imp 97 293
spec 175 0 1914
spec 4508 17 4509
mp 4210 4510 4217
mp 4499 4507 4511
intro 4419
intro 4513
mp 1527 1914 4514
intro 4515
dne 4516
mp 1522 4512 4517
mp 1266 4495 4518
= 127 17
imp 1539 89
imp 4520 4521
imp 4522 89
* 193 127
+ 4524 112
= 4525 569
imp 4526 89
imp 3067 4527
imp 4528 89
* 193 17
+ 4530 5
= 4531 569
imp 4532 89
imp 173 4533
imp 4534 89
= 113 252
imp 4536 89
all 4537
imp 4538 89
= 1285 112
imp 4540 89
all 4541
imp 4542 89
= 8 569
imp 4544 89
all 4545
imp 4546 89
= 252 1
imp 4547 4548
imp 2937 4549
spec 214 127 1914
spec 4550 17 4551
= 722 168
imp 4553 89
all 4554
imp 4555 89
* 6 112
+ 4557 17
= 4558 576
+ 58 127
= 4560 576
imp 4561 421
imp 4559 4562
imp 4556 4563
= 619 356
imp 4565 89
all 4566
imp 4567 89
* 168 5
+ 4569 112
= 4570 747
* 168 1
+ 4572 252
= 4573 747
imp 4574 204
imp 4571 4575
imp 4568 4576
all 4577
= 3732 618
imp 4579 89
all 4580
imp 4581 89
+ 3576 127
= 4583 780
= 644 780
imp 4585 204
imp 4584 4586
imp 4582 4587
all 4588
all 4589
= 626 2086
= 629 2086
imp 4592 204
imp 4591 4593
imp 624 4594
all 4595
all 4596
all 4597
= 626 1306
= 629 1306
imp 4600 204
imp 4599 4601
imp 624 4602
all 4603
all 4604
all 4605
all 4606
spec 638 569 1914
spec 4607 1 4608
spec 4598 5 4609
spec 4590 112 4610
spec 4578 17 4611
spec 4564 127 4612
mp 173 4613 1914
mp 4532 4614 1914
mp 4526 4615 1914
mp 4543 4552 4616
= 3732 168
imp 4618 89
all 4619
imp 4620 89
* 6 252
+ 4622 127
= 4623 576
+ 58 17
= 4625 576
imp 4626 4547
imp 4624 4627
imp 4621 4628
+ 846 1
= 4630 356
imp 4631 89
all 4632
imp 4633 89
+ 4569 252
= 4635 747
+ 4572 112
= 4637 747
imp 4638 204
imp 4636 4639
imp 4634 4640
all 4641
+ 2115 1
= 4643 618
imp 4644 89
all 4645
imp 4646 89
+ 3576 569
= 4648 780
imp 4649 4586
imp 4647 4650
all 4651
all 4652
spec 4598 112 4609
spec 4653 5 4654
spec 4642 127 4655
spec 4629 17 4656
mp 3067 4657 1914
mp 4526 4658 1914
mp 4532 4659 1914
mp 4539 4617 4660
mp 4520 1914 4661
+ 4524 5
= 4525 4663
= 2664 42
imp 4665 4520
= 3381 13
imp 4667 4342
all 4668
spec 46 112 1914
spec 4669 5 4670
spec 4666 4524 4671
= 4623 1
= 576 1
= 4558 4625
refl 127
law 4676
subst 4120 127 17 4661 4677
refl 4531
law 4679
subst 4675 17 127 4678 4680
= 1 4558
subst 4682 4531 569 1914 4680
subst 4674 4531 4663 4681 4683
subst 4673 569 4663 4684 1914
mp 4664 4672 4685
mp 1539 4662 4686
intro 4687
intro 4688
mp 4532 1914 1914
intro 4690
intro 4691
mp 4534 1914 4692
intro 4693
dne 4694
mp 4532 4689 4695
intro 4696
mp 173 1914 1914
intro 4698
intro 4699
mp 4534 1914 4700
intro 4701
dne 4702
mp 173 4697 4703
intro 4704
= 722 5
imp 4706 89
all 4707
imp 4708 89
+ 1113 17
= 4710 576
imp 4711 89
imp 4709 4712
imp 4713 89
subst 4714 252 193 1914 1914
mp 4535 4705 4715
intro 4716
mp 4526 1914 1914
intro 4718
intro 4719
mp 4528 1914 4720
intro 4721
dne 4722
mp 4526 4717 4723
intro 4724
mp 3067 1914 1914
intro 4726
intro 4727
mp 4528 1914 4728
intro 4729
dne 4730
mp 3067 4725 4731
intro 4732
* 1 252
+ 4734 127
= 4735 576
imp 4736 89
imp 3740 4737
imp 4738 89
subst 4739 252 193 1914 1914
mp 4529 4733 4740
mp 4523 1914 4741
intro 4742
gen 4743
mp 4494 4519 4744
intro 4745
dne 4746
intro 4747
intro 4748
gen 4749
gen 4750
gen 4751
gen 4752
gen 4753
gen 4754
mp 1551 4491 4755
intro 4756
= 1403 127
imp 4758 89
imp 480 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
imp 4764 89
all 4765
imp 4766 89
imp 302 4767
spec 1479 5 1914
spec 4768 1 4769
spec 4214 1 4215
spec 97 1 1914
mp 97 4771 4772
subst 191 0 1 1914 4220
mp 191 1914 4774
intro 4775
mp 4212 4773 4776
mp 302 4770 4777
imp 4057 89
imp 4104 89
all 4780
imp 4781 89
spec 4780 1 1914
imp 1557 4104
imp 1538 4133
all 4785
imp 4195 4159
all 4787
all 4788
spec 1498 112 1914
spec 4789 17 4790
spec 4786 5 4791
spec 4784 1 4792
mp 1407 4793 1914
mp 1494 4783 4794
intro 4795
mp 4782 1914 4796
intro 4797
gen 4798
mp 1409 1914 4799
intro 4800
dne 4801
mp 4779 1914 4802
intro 4803
gen 4804
mp 1476 4778 4805
intro 4806
dne 4807
mp 1516 1914 4808
intro 4809
= 5 5
imp 191 4811
+ 59 17
= 4813 17
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
imp 186 4818
imp 4819 89
imp 302 4820
imp 4821 89
imp 4812 4822
imp 4823 89
spec 1514 5 1914
refl 5
law 4826
intro 4827
mp 4812 1914 4828
imp 302 4212
spec 189 0 1914
spec 4830 1 4831
mp 302 4832 1914
= 1 5
refl 1
law 4835
subst 4834 1 0 1914 4836
mp 4211 4833 4837
intro 4838
dne 4839
intro 4840
mp 4821 4829 4841
intro 4842
mp 4824 4825 4843
intro 4844
mp 1516 1914 4845
intro 4846
mp 192 4810 4847
intro 4848
dne 4849
gen 4850
gen 4851
mp 1518 4757 4852
intro 4853
spec 4830 17 4831
= 289 168
imp 4856 89
all 4857
imp 4858 89
imp 186 302
imp 4859 4860
spec 2613 193 2614
spec 4861 17 4862
spec 4508 1 4509
mp 97 4864 4772
mp 293 4863 4865
mp 480 1914 1914
intro 4867
intro 4868
mp 1406 1914 4869
intro 4870
dne 4871
mp 480 4866 4872
mp 550 4855 4873
refl 17
law 4875
subst 1481 17 0 1914 4876
mp 4205 4874 4877
intro 4878
dne 4879
intro 4880
mp 1482 1914 4881
mp 480 1914 4872
spec 1485 5 1914
mp 1406 1914 4230
intro 4885
dne 4886
mp 1404 4884 4887
intro 4888
mp 1487 4883 4889
intro 4890
intro 4891
mp 1491 4882 4892
intro 4893
intro 4894
gen 4895
gen 4896
gen 4897
gen 4898
mp 1499 4854 4899
intro 4900
spec 395 1 1914
mp 302 4902 1914
= 1428 127
imp 4904 89
imp 950 4905
imp 4906 89
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
imp 4027 89
all 4914
imp 4915 89
subst 1500 5 193 1914 4827
= 7 168
imp 4918 89
all 4919
imp 4920 89
+ 4572 5
= 4922 127
imp 4923 89
all 4924
imp 4925 89
imp 4926 89
imp 4921 4927
imp 4928 89
imp 4929 89
all 4930
spec 373 1 1914
spec 372 17 4932
= 7 618
imp 4934 89
all 4935
imp 4936 89
+ 3576 1
= 4938 252
imp 4939 89
imp 4937 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
= 7 620
imp 4949 89
all 4950
imp 4951 89
+ 625 1
= 4953 569
imp 4954 89
imp 4952 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4960 89
all 4961
imp 4962 89
spec 4961 1 1914
imp 643 4924
imp 4965 89
spec 4943 5 1914
mp 643 1914 1914
mp 4923 4968 1914
intro 4969
mp 4966 4967 4970
intro 4971
mp 4945 4964 4972
intro 4973
mp 4963 1914 4974
intro 4975
gen 4976
mp 4925 1914 4977
intro 4978
dne 4979
intro 4980
mp 4926 1914 1914
intro 4982
intro 4983
mp 4928 1914 4984
intro 4985
dne 4986
mp 4926 4981 4987
intro 4988
mp 4921 1914 1914
intro 4990
intro 4991
mp 4928 1914 4992
intro 4993
dne 4994
mp 4921 4989 4995
intro 4996
mp 4929 4997 1914
mp 4948 1914 4998
intro 4999
gen 5000
mp 4931 4933 5001
intro 5002
dne 5003
subst 4916 193 5 4917 5004
mp 4913 1914 5005
intro 5006
gen 5007
mp 196 4903 5008
intro 5009
dne 5010
intro 5011
gen 5012
gen 5013
mp 1480 4901 5014
intro 5015
imp 236 830
all 5017
all 5018
imp 5019 276
imp 5020 89
imp 5021 89
imp 232 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 1295 1401
s 2087
+ 5032 1
= 5033 258
imp 5034 89
all 5035
imp 5036 89
+ 263 2087
= 127 5038
imp 5039 89
all 5040
imp 5041 89
imp 5042 89
imp 5037 5043
imp 5044 89
imp 251 5045
imp 740 5046
all 5047
all 5048
imp 5049 834
imp 5050 89
imp 5051 89
imp 232 5052
imp 5053 89
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
all 5058
imp 5059 89
= 1285 992
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 1532 5065
imp 5066 89
imp 5067 89
imp 5060 5068
imp 5069 89
imp 5070 89
imp 2805 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
imp 5076 89
all 5077
imp 5078 89
imp 901 5079
imp 1304 5080
imp 5081 89
imp 2804 5082
imp 5083 89
imp 5084 89
imp 5031 5085
imp 5086 89
imp 236 1082
all 5088
all 5089
imp 5090 1023
imp 5091 89
imp 5092 89
imp 232 5093
imp 5094 89
imp 5095 89
all 5096
imp 5097 89
imp 5098 89
all 5099
imp 5100 89
imp 480 298
imp 5101 5102
imp 5087 5103
imp 1304 5104
imp 1305 1673
imp 5106 89
imp 5107 89
all 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 1300 5113
imp 1625 5114
imp 5115 89
imp 1291 5116
imp 5117 89
imp 5118 89
imp 2906 5119
imp 5120 89
imp 1532 797
imp 5060 5122
imp 5121 5123
imp 1625 5124
all 5125
all 5126
= 1341 917
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
imp 1340 5132
imp 5133 89
imp 5134 89
imp 1808 5135
imp 5136 89
imp 5137 89
imp 1305 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
imp 5143 89
all 5144
imp 5145 89
imp 1304 5146
imp 1777 5147
imp 5148 89
imp 1296 5149
imp 5150 89
imp 5151 89
imp 3113 5152
imp 5153 89
imp 1336 1460
imp 5154 5155
imp 1777 5156
all 5157
all 5158
all 5159
spec 1467 17 1914
spec 5160 5 5161
spec 5127 1 5162
spec 1464 0 5163
spec 5105 51 5164
mp 901 5165 1914
mp 977 5166 1914
spec 287 17 1914
mp 5030 5167 5168
mp 905 5169 1914
intro 5170
intro 5171
intro 5172
gen 5173
gen 5174
gen 5175
mp 1474 5016 5176
intro 5177
imp 117 89
imp 692 89
imp 5180 950
spec 616 17 1914
spec 5181 5 5182
spec 181 1 1914
imp 1957 186
imp 568 5185
= 722 17
imp 5187 89
all 5188
imp 5189 89
imp 108 4709
imp 5190 5191
all 5192
spec 125 193 1914
spec 5193 112 5194
spec 5186 1 5195
mp 950 5196 1914
imp 1066 5046
all 5198
all 5199
imp 5200 1101
imp 5201 89
imp 5202 89
imp 232 5203
imp 5204 89
imp 5205 89
all 5206
imp 5207 89
imp 5208 89
all 5209
imp 5210 89
imp 5211 1957
imp 132 5212
imp 1689 5213
imp 1625 5214
imp 1336 2937
imp 3108 5216
imp 2038 5217
imp 1777 5218
all 5219
imp 1305 2098
imp 5221 89
imp 5222 89
all 5223
imp 5224 89
imp 5225 89
all 5226
imp 5227 89
imp 1777 5228
imp 2048 5229
imp 5230 89
imp 3113 5231
imp 5232 89
imp 5233 89
imp 2833 5234
imp 5235 89
imp 1657 2154
imp 117 5237
imp 5236 5238
imp 2048 5239
all 5240
all 5241
= 1341 1307
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
imp 1340 5247
imp 5248 89
imp 5249 89
imp 2204 5250
imp 5251 89
imp 5252 89
imp 1305 5253
imp 5254 89
imp 5255 89
all 5256
imp 5257 89
imp 5258 89
all 5259
imp 5260 89
imp 1304 5261
imp 2172 5262
imp 5263 89
imp 1296 5264
imp 5265 89
imp 5266 89
imp 2254 5267
imp 5268 89
imp 1808 692
imp 117 5270
imp 5269 5271
imp 2172 5272
all 5273
all 5274
all 5275
spec 1458 127 1914
spec 5276 112 5277
spec 5242 17 5278
spec 5220 5 5279
spec 5215 1 5280
mp 1300 5281 1914
mp 1368 5282 1914
mp 117 5283 1914
mp 946 5284 1914
mp 692 5197 5285
mp 180 5184 5286
intro 5287
mp 5179 5183 5288
intro 5289
intro 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
gen 5296
gen 5297
mp 1468 5178 5298
intro 5299
imp 1295 89
imp 1289 191
imp 916 1673
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 1300 5310
imp 1625 5311
imp 5312 89
imp 5302 5313
imp 5314 89
imp 5315 89
imp 1727 5316
imp 5317 89
imp 5318 5310
imp 1300 5319
imp 1625 5320
imp 1903 1895
imp 905 5322
imp 1777 5323
all 5324
spec 982 127 1914
spec 5325 112 5326
spec 5321 17 5327
mp 1300 5328 1914
imp 1957 89
imp 5330 1532
spec 616 112 1914
spec 5331 51 5332
mp 5301 5333 1914
mp 1304 5329 5334
mp 1368 5335 1914
= 1341 112
imp 5337 89
all 5338
imp 5339 89
+ 815 1
= 5341 112
imp 5342 89
all 5343
imp 5344 89
* 17 747
= 1662 5346
imp 5347 89
all 5348
imp 5349 89
+ 5346 1
= 5351 5
imp 5352 89
all 5353
imp 5354 89
imp 5355 2154
imp 5350 5356
spec 2516 2162 2517
spec 5357 17 5358
mp 1345 5359 1914
imp 1205 1322
all 5361
all 5362
= 3732 1210
imp 5364 89
all 5365
imp 5366 89
+ 1215 252
= 17 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 89
imp 5367 5373
imp 5374 89
imp 5375 89
imp 5363 5376
imp 5377 89
imp 5378 89
imp 232 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 89
all 5385
imp 5386 89
* 127 2086
s 5388
+ 5389 1
= 5390 2125
imp 5391 89
all 5392
imp 5393 89
+ 2130 5388
= 17 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 89
imp 5394 5400
imp 5401 89
imp 5402 89
imp 2122 5403
imp 5404 89
imp 5405 89
imp 232 5406
imp 5407 89
imp 5408 89
all 5409
imp 5410 89
imp 5411 89
all 5412
imp 5413 89
= 169 780
imp 5415 89
all 5416
imp 5417 89
imp 5418 1643
all 5419
all 5420
* 2115 5
s 5422
= 722 5423
imp 5424 89
all 5425
imp 5426 89
* 1 5423
+ 5428 112
= 17 5429
imp 5430 89
all 5431
imp 5432 89
imp 5433 89
imp 5427 5434
imp 5435 89
imp 5436 89
imp 5421 5437
imp 5438 89
imp 5439 89
imp 232 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 5445 89
all 5446
imp 5447 89
imp 5448 5355
imp 5414 5449
imp 1522 5450
imp 2536 5451
= 619 569
imp 5453 89
all 5454
imp 5455 89
= 169 3422
imp 5457 89
all 5458
imp 5459 89
imp 5460 1794
all 5461
all 5462
s 846
* 5464 5
s 5465
= 619 5466
imp 5467 89
all 5468
imp 5469 89
* 1 5466
+ 5471 127
= 17 5472
imp 5473 89
all 5474
imp 5475 89
imp 5476 89
imp 5470 5477
imp 5478 89
imp 5479 89
imp 5463 5480
imp 5481 89
imp 5482 89
imp 232 5483
imp 5484 89
imp 5485 89
all 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 3418 1794
all 5492
all 5493
= 722 3424
imp 5495 89
all 5496
imp 5497 89
+ 3429 112
= 17 5499
imp 5500 89
all 5501
imp 5502 89
imp 5503 89
imp 5498 5504
imp 5505 89
imp 5506 89
imp 5494 5507
imp 5508 89
imp 5509 89
imp 232 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 108
imp 5491 5519
imp 5456 5520
imp 2564 5521
all 5522
= 3732 112
imp 5524 89
all 5525
imp 5526 89
= 169 3461
imp 5528 89
all 5529
imp 5530 89
imp 5531 2066
all 5532
all 5533
s 2115
* 5535 5
s 5536
= 619 5537
imp 5538 89
all 5539
imp 5540 89
* 1 5537
+ 5542 127
= 17 5543
imp 5544 89
all 5545
imp 5546 89
imp 5547 89
imp 5541 5548
imp 5549 89
imp 5550 89
imp 5534 5551
imp 5552 89
imp 5553 89
imp 232 5554
imp 5555 89
imp 5556 89
all 5557
imp 5558 89
imp 5559 89
all 5560
imp 5561 89
imp 1066 2066
all 5563
all 5564
imp 5565 1101
imp 5566 89
imp 5567 89
imp 232 5568
imp 5569 89
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
all 5574
imp 5575 89
imp 5576 108
imp 5562 5577
imp 5527 5578
imp 3258 5579
all 5580
all 5581
imp 1205 2190
all 5583
all 5584
imp 5585 1224
imp 5586 89
imp 5587 89
imp 232 5588
imp 5589 89
imp 5590 89
all 5591
imp 5592 89
imp 5593 89
all 5594
imp 5595 89
imp 1066 2190
all 5597
all 5598
imp 5599 1101
imp 5600 89
imp 5601 89
imp 232 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
imp 5607 89
all 5608
imp 5609 89
imp 5610 108
imp 5596 5611
imp 132 5612
imp 3287 5613
all 5614
all 5615
all 5616
spec 1274 569 1914
spec 5617 6 5618
spec 5582 112 5619
spec 5523 2162 5620
spec 5452 17 5621
mp 1858 5622 2619
= 1 168
refl 6
law 5625
subst 5624 6 127 1914 5626
subst 1961 127 6 5627 1914
mp 4283 5623 5628
mp 2006 5629 2486
mp 5387 5630 1914
mp 5345 5360 5631
intro 5632
mp 1345 1914 1914
intro 5634
intro 5635
mp 1347 1914 5636
intro 5637
dne 5638
mp 1345 5633 5639
intro 5640
mp 1340 1914 1914
intro 5642
intro 5643
mp 1347 1914 5644
intro 5645
dne 5646
mp 1340 5641 5647
intro 5648
mp 1348 1914 1914
intro 5650
intro 5651
mp 1350 1914 5652
intro 5653
dne 5654
mp 1348 5649 5655
intro 5656
mp 1336 1914 1914
intro 5658
intro 5659
mp 1350 1914 5660
intro 5661
dne 5662
mp 1336 5657 5663
intro 5664
mp 1351 1914 1914
intro 5666
intro 5667
mp 1353 1914 5668
intro 5669
dne 5670
mp 1351 5665 5671
intro 5672
mp 1305 1914 1914
intro 5674
intro 5675
mp 1353 1914 5676
intro 5677
dne 5678
mp 1305 5673 5679
intro 5680
mp 1354 5681 1914
mp 5340 1914 5682
intro 5683
gen 5684
mp 1356 1914 5685
intro 5686
dne 5687
mp 3108 1914 5688
intro 5689
gen 5690
mp 1359 5336 5691
intro 5692
dne 5693
mp 692 1914 5694
intro 5695
imp 302 1957
imp 1289 5697
= 1341 17
imp 5699 89
all 5700
imp 5701 89
imp 108 2937
imp 5702 5703
all 5704
spec 125 112 1914
spec 5705 51 5706
spec 5698 1 5707
mp 1295 5708 1914
imp 5211 302
imp 1336 302
all 5711
spec 1261 127 1914
spec 2610 127 2615
mp 2608 5714 2617
mp 1300 5715 1914
mp 1266 5713 5716
spec 5712 5 5717
spec 5710 1 5718
mp 946 5719 1914
mp 302 5709 5720
mp 692 1914 5721
intro 5722
mp 5301 5696 5723
intro 5724
dne 5725
intro 5726
intro 5727
intro 5728
intro 5729
gen 5730
gen 5731
gen 5732
gen 5733
gen 5734
mp 1459 5300 5735
intro 5736
+ 1584 1
+ 148 112
= 5738 5739
imp 5740 89
all 5741
imp 5742 89
+ 532 1
+ 146 5
= 5744 5745
imp 5746 89
all 5747
imp 5748 89
= 1285 146
imp 5750 89
all 5751
imp 5752 89
imp 5749 5753
+ 569 5
+ 5755 1
= 5756 18
imp 5757 89
all 5758
imp 5759 89
imp 5760 5702
all 5761
spec 166 112 1914
spec 5762 70 5763
spec 5754 17 5764
= 169 5739
imp 5766 89
all 5767
imp 5768 89
= 5738 168
imp 5770 89
all 5771
imp 5772 89
= 3749 356
imp 5774 89
all 5775
imp 5776 89
= 3749 5
imp 5778 89
all 5779
imp 5780 89
imp 4709 5781
imp 5777 5782
+ 70 17
= 3763 17
imp 5785 89
all 5786
imp 5787 89
imp 108 3767
imp 5788 5789
all 5790
spec 125 1425 1914
spec 5791 6 5792
spec 5783 5784 5793
= 1425 6
= 1584 1
imp 5796 5781
spec 110 1425 1914
spec 5797 6 5798
subst 5624 6 1425 1914 5626
mp 5795 5799 5800
mp 5773 5794 5801
* 112 6
+ 5803 1
= 5804 5739
imp 5805 89
all 5806
imp 5807 89
= 169 5803
imp 5809 89
all 5810
imp 5811 89
* 127 168
= 722 5813
imp 5814 89
all 5815
imp 5816 89
+ 5813 1
= 5818 5
imp 5819 89
all 5820
imp 5821 89
imp 5822 4709
imp 5817 5823
= 619 17
imp 5825 89
all 5826
imp 5827 89
imp 108 3059
imp 5828 5829
all 5830
* 17 193
spec 125 6 1914
spec 5831 5832 5833
spec 5824 5784 5834
imp 1586 191
= 1534 112
imp 5837 89
imp 1532 5838
imp 5839 89
imp 5840 89
all 5841
imp 5842 89
imp 417 5843
imp 5844 89
imp 5836 5845
imp 5846 89
imp 5847 3719
imp 417 5848
imp 298 4764
imp 5850 89
imp 1402 5851
imp 5852 89
= 619 1415
imp 5854 89
all 5855
imp 5856 89
imp 5853 5857
imp 298 5858
all 5859
spec 1423 5 1914
spec 5860 17 5861
spec 5849 1 5862
mp 550 5863 1914
mp 1439 5864 1914
mp 5812 5835 5865
= 5832 5784
= 5803 1
imp 5868 5822
spec 110 5832 1914
spec 5869 5784 5870
+ 4249 17
= 1 5739
+ 1 112
= 5739 5874
= 311 1113
spec 66 17 1914
spec 5876 1 5877
refl 5784
law 5879
subst 5875 70 4249 5878 5880
subst 5873 5784 5872 5881 5880
* 17 289
* 112 3878
= 5884 1
+ 17 4249
= 113 5874
spec 15 17 1914
spec 5887 4249 5888
* 17 51
+ 5890 70
+ 3883 148
= 5892 1
+ 17 70
+ 112 148
= 5895 113
refl 5894
law 5897
subst 5896 70 4249 5878 5898
+ 1 148
= 5892 5900
spec 53 17 1914
refl 5891
law 5903
subst 5901 5890 17 5902 5904
subst 5893 5894 5886 5899 5905
= 3877 3884
* 127 8
+ 1533 3891
= 5908 5909
all 5910
spec 74 17 1914
spec 5911 51 5912
spec 5907 1 5913
subst 5885 5891 5886 5906 5914
subst 5885 5886 5872 5889 5915
= 5803 311
refl 5832
law 5918
subst 5917 193 289 1948 5919
subst 5868 5883 5872 5916 5920
subst 5868 5872 5784 5882 5921
mp 5867 5871 5922
mp 5808 5866 5923
mp 5769 5802 5924
mp 5743 5765 5925
intro 5926
intro 5927
intro 5928
gen 5929
gen 5930
gen 5931
gen 5932
mp 1450 5737 5933
intro 5934
mp 1411 1914 1914
intro 5936
intro 5937
mp 1413 1914 5938
intro 5939
dne 5940
mp 298 5941 1914
* 112 168
= 619 5943
imp 5944 89
all 5945
imp 5946 89
+ 5 406
s 5948
+ 5949 1
= 5950 5943
imp 5951 89
all 5952
imp 5953 89
= 619 5949
imp 5955 89
all 5956
imp 5957 89
+ 17 1523
s 5959
= 3732 5960
imp 5961 89
all 5962
imp 5963 89
+ 5960 1
= 5965 5
imp 5966 89
all 5967
imp 5968 89
imp 5969 3740
imp 5964 5970
= 4630 17
imp 5972 89
all 5973
imp 5974 89
= 4630 5
imp 5976 89
all 5977
imp 5978 89
imp 108 5979
imp 5975 5980
all 5981
+ 1 69
s 5983
spec 125 356 1914
spec 5982 5984 5985
spec 5971 1415 5986
= 356 5984
imp 2621 3740
spec 110 356 1914
spec 5989 5984 5990
= 618 193
* 5 17
+ 1 5993
= 1 5948
= 5948 8
spec 5876 5 5877
refl 5983
law 5998
subst 5996 69 5993 5997 5999
subst 5995 5983 5994 6000 5999
+ 5993 1
* 17 112
+ 6003 1
+ 1 6003
= 6004 6005
spec 15 5993 1914
spec 6006 1 6007
subst 4245 69 5993 5997 4256
subst 4236 6002 5994 6008 6009
subst 4236 5994 5983 6001 6010
= 1 502
subst 6012 1403 112 1914 4256
subst 1924 1403 5983 6011 6013
refl 356
law 6015
subst 5992 112 5983 6014 6016
mp 5988 5991 6017
mp 5958 5987 6018
+ 112 406
+ 6020 1
= 6021 5943
imp 6022 89
all 6023
imp 6024 89
= 5950 6020
imp 6026 89
all 6027
imp 6028 89
+ 127 1523
= 5965 6030
imp 6031 89
all 6032
imp 6033 89
+ 6030 1
= 6035 5
imp 6036 89
all 6037
imp 6038 89
imp 6039 5969
imp 6034 6040
+ 112 4298
s 6042
+ 6043 1
= 6044 17
imp 6045 89
all 6046
imp 6047 89
= 6044 5
imp 6049 89
all 6050
imp 6051 89
imp 108 6052
imp 6048 6053
all 6054
+ 17 69
spec 125 5984 1914
spec 6055 6056 6057
spec 6041 1415 6058
= 1553 406
imp 6060 89
all 6061
imp 6062 89
= 4080 5
imp 6064 89
all 6065
imp 6066 89
+ 127 5
= 5965 6068
imp 6069 89
all 6070
imp 6071 89
imp 6067 6072
imp 4283 6073
s 1425
+ 6075 1
= 6076 532
imp 6077 89
all 6078
imp 6079 89
imp 108 6080
imp 1522 6081
all 6082
spec 1399 1 1914
spec 1398 17 6084
spec 6083 69 6085
spec 6074 69 6086
mp 480 6087 1914
spec 92 69 1914
mp 6063 6088 6089
mp 6029 6059 6090
= 6056 1415
= 6020 1
imp 6093 6039
spec 110 6056 1914
spec 6094 1415 6095
+ 5993 17
= 1 5943
= 5943 1
* 17 3878
* 112 1695
= 6101 1
+ 17 5993
spec 5887 5993 5888
+ 5890 69
+ 3883 406
= 6106 1
= 6020 113
refl 6056
law 6109
subst 6108 69 5993 5997 6110
+ 1 406
= 6106 6112
refl 6105
law 6114
subst 6113 5890 17 5902 6115
subst 6107 6056 6103 6111 6116
spec 5907 5 5913
subst 6102 6105 6103 6117 6118
subst 6102 6103 6097 6104 6119
= 5943 311
= 168 1
= 25 42
spec 15 5 1914
spec 6123 51 6124
+ 17 51
= 1 6126
= 6126 1
+ 17 0
s 6129
= 6130 193
add0 5
law 6132
refl 1937
law 6134
subst 6131 1936 5 6133 6135
addS 5 0
law 6137
subst 6128 1937 6 6136 6138
refl 1926
law 6140
subst 6127 1926 6 6139 6141
subst 6122 1926 3878 6125 6142
refl 1415
law 6144
subst 6121 6 3878 6143 6145
subst 6099 6100 6097 6120 6146
subst 6098 1415 6097 6147 6145
subst 6093 6103 6097 6104 6111
subst 6093 6097 1415 6148 6149
mp 6092 6096 6150
mp 6025 6091 6151
mp 5954 6019 6152
intro 6153
mp 1404 6154 4887
intro 6155
mp 480 6156 4872
intro 6157
mp 1407 6158 1914
mp 5947 1914 6159
intro 6160
gen 6161
mp 1409 5942 6162
intro 6163
dne 6164
intro 6165
intro 6166
gen 6167
gen 6168
gen 6169
mp 1424 5935 6170
intro 6171
+ 618 17
+ 6173 1
= 6174 135
imp 6175 89
all 6176
imp 6177 89
= 1390 6173
imp 6179 89
all 6180
imp 6181 89
+ 252 112
s 6183
+ 6184 1
+ 620 112
= 6185 6186
imp 6187 89
all 6188
imp 6189 89
+ 6186 1
= 6191 5
imp 6192 89
all 6193
imp 6194 89
= 6185 5
imp 6196 89
all 6197
imp 6198 89
imp 6195 6199
imp 6190 6200
+ 1167 1
= 6202 17
imp 6203 89
all 6204
imp 6205 89
= 6202 5
imp 6207 89
all 6208
imp 6209 89
imp 108 6210
imp 6206 6211
all 6212
+ 356 5
s 135
spec 125 6215 1914
spec 6213 6214 6216
spec 6201 25 6217
= 6215 6214
= 1389 1
imp 6220 6199
spec 110 6215 1914
spec 6221 6214 6222
= 1 6173
s 128
= 619 6225
spec 11 112 1914
spec 6226 5 6227
refl 6214
law 6229
subst 6224 6214 6215 6228 6230
mp 6219 6223 6231
mp 6182 6218 6232
= 3732 127
imp 6234 89
all 6235
imp 6236 89
= 6191 6068
imp 6238 89
all 6239
imp 6240 89
imp 121 6241
imp 6237 6242
= 4630 252
imp 6244 89
all 6245
imp 6246 89
+ 846 17
+ 6248 1
= 6249 532
imp 6250 89
all 6251
imp 6252 89
imp 108 6253
imp 6247 6254
all 6255
= 4643 112
imp 6257 89
all 6258
imp 6259 89
+ 2115 17
+ 6261 1
= 6262 135
imp 6263 89
all 6264
imp 6265 89
imp 108 6266
imp 6260 6267
all 6268
all 6269
spec 144 356 1914
spec 6270 17 6271
spec 6256 5 6272
spec 6243 1 6273
mp 1388 6274 1914
mp 108 6275 1914
mp 6178 6233 6276
intro 6277
intro 6278
gen 6279
gen 6280
gen 6281
gen 6282
mp 1400 6172 6283
intro 6284
imp 797 89
imp 4709 89
imp 6287 337
spec 896 5 1914
spec 6288 17 6289
= 722 127
imp 6291 89
all 6292
imp 6293 89
imp 5211 1532
imp 6294 6295
imp 1689 6296
imp 1336 1340
imp 568 6298
imp 2038 6299
all 6300
imp 1657 1661
imp 797 6302
imp 5236 6303
all 6304
all 6305
imp 1808 950
imp 797 6307
imp 5269 6308
all 6309
all 6310
all 6311
spec 1375 127 1914
spec 6312 112 6313
spec 6306 17 6314
spec 6301 5 6315
spec 6297 1 6316
mp 1368 6317 1914
mp 797 6318 1914
mp 946 6319 1914
mp 950 5196 6320
mp 692 6321 1914
mp 180 5184 6322
intro 6323
mp 6286 6290 6324
intro 6325
intro 6326
intro 6327
gen 6328
gen 6329
gen 6330
gen 6331
gen 6332
mp 1384 6285 6333
intro 6334
imp 1289 89
= 722 6
imp 6337 89
all 6338
imp 6339 89
= 619 168
imp 6341 89
all 6342
imp 6343 89
imp 186 3059
imp 6344 6345
spec 3743 193 3745
spec 6346 252 6347
spec 3068 1 3069
= 4630 5423
imp 6350 89
all 6351
imp 6352 89
+ 5428 569
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 5421 6362
imp 6363 89
imp 6364 89
imp 232 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 2865
imp 4543 6374
imp 2536 6375
= 1341 127
imp 6377 89
all 6378
imp 6379 89
= 619 3424
imp 6381 89
all 6382
imp 6383 89
+ 3429 127
= 17 6385
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
imp 6384 6390
imp 6391 89
imp 6392 89
imp 5494 6393
imp 6394 89
imp 6395 89
imp 232 6396
imp 6397 89
imp 6398 89
all 6399
imp 6400 89
imp 6401 89
all 6402
imp 6403 89
imp 1205 1794
all 6405
all 6406
= 722 1210
imp 6408 89
all 6409
imp 6410 89
+ 1215 112
= 17 6412
imp 6413 89
all 6414
imp 6415 89
imp 6416 89
imp 6411 6417
imp 6418 89
imp 6419 89
imp 6407 6420
imp 6421 89
imp 6422 89
imp 232 6423
imp 6424 89
imp 6425 89
all 6426
imp 6427 89
imp 6428 89
all 6429
imp 6430 89
imp 6431 108
imp 6404 6432
imp 6380 6433
imp 2564 6434
all 6435
imp 3457 2066
all 6437
all 6438
= 619 3463
imp 6440 89
all 6441
imp 6442 89
+ 3468 127
= 17 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6443 6449
imp 6450 89
imp 6451 89
imp 6439 6452
imp 6453 89
imp 6454 89
imp 232 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 6460 89
all 6461
imp 6462 89
imp 6463 5577
imp 3989 6464
imp 3258 6465
all 6466
all 6467
spec 5617 112 5618
spec 6468 5 6469
spec 6436 17 6470
spec 6376 1 6471
mp 1858 6472 2619
= 3732 6
imp 6474 89
all 6475
imp 6476 89
imp 6477 1957
spec 325 112 1914
spec 6478 5 6479
subst 3740 127 6 5627 1914
mp 6344 6480 6481
mp 2900 6473 6482
mp 5387 6483 1914
mp 1336 6484 1914
mp 121 6349 6485
mp 6340 6348 6486
mp 1340 6487 1914
intro 6488
mp 1345 6489 5639
intro 6490
mp 1340 6491 5647
intro 6492
mp 1348 6493 5655
intro 6494
mp 1336 6495 5663
intro 6496
mp 1351 6497 5671
intro 6498
mp 1305 6499 5679
intro 6500
mp 1354 6501 1914
mp 3055 1914 6502
intro 6503
gen 6504
mp 1356 1914 6505
intro 6506
dne 6507
mp 568 1914 6508
intro 6509
gen 6510
mp 1359 5336 6511
intro 6512
dne 6513
intro 6514
imp 2937 89
imp 6516 1340
spec 616 127 1914
spec 6517 51 6518
mp 6336 6519 1914
mp 1300 6515 6520
mp 950 1914 6521
intro 6522
= 169 17
imp 6524 89
all 6525
imp 6526 89
spec 181 5 1914
imp 692 4709
imp 6294 6529
spec 5831 17 5833
spec 6530 5 6531
mp 797 6532 1914
imp 5318 191
imp 1289 6534
imp 1903 191
imp 914 6536
all 6537
spec 1279 127 1914
spec 6538 112 6539
spec 6535 17 6540
mp 1295 6541 1914
mp 1368 6542 1914
subst 1481 17 0 6543 4876
spec 97 5 1914
subst 337 0 17 6544 6545
mp 117 6533 6546
mp 6527 6528 6547
intro 6548
dne 6549
mp 950 1914 6550
intro 6551
mp 5301 6523 6552
intro 6553
dne 6554
mp 950 1914 6555
intro 6556
imp 1619 6534
imp 1772 6536
all 6559
spec 1283 127 1914
spec 6560 112 6561
spec 6558 17 6562
mp 1289 6563 1914
mp 1368 6564 1914
subst 1481 17 0 6565 4876
subst 337 0 17 6566 6545
mp 117 6533 6567
mp 6527 6528 6568
intro 6569
dne 6570
mp 950 1914 6571
intro 6572
mp 6336 6557 6573
intro 6574
dne 6575
intro 6576
intro 6577
intro 6578
gen 6579
gen 6580
gen 6581
gen 6582
gen 6583
mp 1376 6335 6584
intro 6585
mp 910 1914 1914
intro 6587
intro 6588
mp 976 1914 6589
intro 6590
dne 6591
mp 909 6592 1914
intro 6593
intro 6594
gen 6595
gen 6596
gen 6597
mp 1284 6586 6598
intro 6599
mp 974 1914 1914
intro 6601
intro 6602
mp 976 1914 6603
intro 6604
dne 6605
mp 915 1914 1914
intro 6607
intro 6608
mp 973 6606 6609
intro 6610
dne 6611
mp 914 6612 1914
intro 6613
intro 6614
gen 6615
gen 6616
gen 6617
mp 1280 6600 6618
intro 6619
= 311 5
imp 6621 89
all 6622
imp 6623 89
imp 192 121
imp 6624 6625
spec 990 5 1914
spec 6626 1 6627
= 1285 127
imp 6629 89
all 6630
imp 6631 89
imp 5418 5046
all 6633
all 6634
= 3732 5423
imp 6636 89
all 6637
imp 6638 89
+ 5428 252
= 17 6640
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
imp 6639 6645
imp 6646 89
imp 6647 89
imp 6635 6648
imp 6649 89
imp 6650 89
imp 232 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 1205 5046
all 6660
all 6661
imp 6662 6420
imp 6663 89
imp 6664 89
imp 232 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 6624
imp 6659 6674
imp 6632 6675
= 1341 252
imp 6677 89
all 6678
imp 6679 89
imp 3418 1322
all 6681
all 6682
imp 6683 6393
imp 6684 89
imp 6685 89
imp 232 6686
imp 6687 89
imp 6688 89
all 6689
imp 6690 89
imp 6691 89
all 6692
imp 6693 89
imp 5418 1322
all 6695
all 6696
imp 6697 5437
imp 6698 89
imp 6699 89
imp 232 6700
imp 6701 89
imp 6702 89
all 6703
imp 6704 89
imp 6705 89
all 6706
imp 6707 89
imp 6708 987
imp 6694 6709
imp 6680 6710
all 6711
imp 3457 1643
all 6713
all 6714
imp 6715 6452
imp 6716 89
imp 6717 89
imp 232 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 2422 987
imp 6726 6727
imp 3989 6728
all 6729
all 6730
imp 6407 1224
imp 6732 89
imp 6733 89
imp 232 6734
imp 6735 89
imp 6736 89
all 6737
imp 6738 89
imp 6739 89
all 6740
imp 6741 89
imp 3084 987
imp 6742 6743
imp 132 6744
all 6745
all 6746
all 6747
spec 1256 127 1914
spec 6748 112 6749
spec 6731 17 6750
spec 6712 5 6751
spec 6676 1 6752
mp 132 6753 1914
mp 1235 6754 1914
mp 1249 6755 1914
mp 987 6628 6756
imp 6673 302
mp 1266 5713 1914
spec 5712 17 6759
spec 6758 1 6760
mp 1249 6761 1914
mp 302 4832 6762
mp 4211 6763 4837
intro 6764
mp 192 6757 6765
intro 6766
intro 6767
intro 6768
intro 6769
gen 6770
gen 6771
gen 6772
gen 6773
gen 6774
mp 1275 6620 6775
intro 6776
imp 1062 302
all 6778
imp 1259 6779
all 6780
imp 1034 302
all 6782
ind 1259
imp 5019 1023
imp 6785 89
imp 6786 89
imp 232 6787
imp 6788 89
imp 6789 89
all 6790
imp 6791 89
imp 6792 89
all 6793
imp 6794 89
imp 6795 1035
spec 1037 5 1914
spec 6796 1 6797
mp 1034 6798 1914
subst 4834 1 51 6799 4836
spec 92 51 1914
subst 302 51 1 6800 6801
intro 6802
gen 6803
mp 6783 6784 6804
imp 2119 1082
all 6806
all 6807
imp 6808 2139
imp 6809 89
imp 6810 89
imp 232 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 1208 6420
imp 6820 89
imp 6821 89
imp 232 6822
imp 6823 89
imp 6824 89
all 6825
imp 6826 89
imp 6827 89
all 6828
imp 6829 89
= 5 3892
imp 6831 89
imp 6830 6832
imp 6833 89
imp 6834 89
all 6835
imp 6836 89
imp 6819 6837
imp 850 932
all 6839
all 6840
imp 6841 1051
imp 6842 89
imp 6843 89
imp 232 6844
imp 6845 89
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
all 6850
imp 6851 89
= 5 4734
imp 6853 89
imp 5211 6854
imp 6855 89
imp 6856 89
all 6857
imp 6858 89
imp 6852 6859
all 6860
spec 1123 17 1914
spec 6861 5 6862
spec 6838 1 6863
mp 1062 6864 1914
mp 1114 1914 1914
intro 6866
intro 6867
mp 1116 1914 6868
intro 6869
dne 6870
subst 1500 5 1113 6871 4827
spec 309 1 1914
spec 308 112 6873
imp 6830 302
spec 6875 1 1914
mp 1112 1914 1914
intro 6877
intro 6878
mp 1116 1914 6879
intro 6880
dne 6881
mp 1112 6876 6882
mp 302 6874 6883
mp 417 6884 1914
subst 302 1113 5 6872 6885
mp 298 1914 6886
intro 6887
gen 6888
mp 1119 6865 6889
intro 6890
dne 6891
intro 6892
gen 6893
intro 6894
gen 6895
mp 6781 6805 6896
intro 6897
gen 6898
mp 1262 6777 6899
intro 6900
= 3891 112
imp 6902 89
all 6903
imp 6904 89
= 3911 5
imp 6906 89
all 6907
imp 6908 89
imp 6697 6648
imp 6910 89
imp 6911 89
imp 232 6912
imp 6913 89
imp 6914 89
all 6915
imp 6916 89
imp 6917 89
all 6918
imp 6919 89
s 3833
+ 6921 1
= 6922 5423
imp 6923 89
all 6924
imp 6925 89
+ 5428 3833
= 17 6927
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
imp 6926 6932
imp 6933 89
imp 6934 89
imp 6697 6935
imp 6936 89
imp 6937 89
imp 232 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
* 576 127
s 6947
+ 6948 1
= 6949 3424
imp 6950 89
all 6951
imp 6952 89
+ 3429 6947
= 17 6954
imp 6955 89
all 6956
imp 6957 89
imp 6958 89
imp 6953 6959
imp 6960 89
imp 6961 89
imp 3421 6962
imp 6963 89
imp 6964 89
imp 232 6965
imp 6966 89
imp 6967 89
all 6968
imp 6969 89
imp 6970 89
all 6971
imp 6972 89
imp 3421 5507
imp 6974 89
imp 6975 89
imp 232 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
= 1533 1
imp 6984 6985
imp 6973 6986
imp 3460 6452
imp 6988 89
imp 6989 89
imp 232 6990
imp 6991 89
imp 6992 89
all 6993
imp 6994 89
imp 6995 89
all 6996
imp 6997 89
imp 3488 104
imp 6998 6999
all 7000
imp 5565 1137
imp 7002 89
imp 7003 89
imp 232 7004
imp 7005 89
imp 7006 89
all 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 5576 104
imp 7012 7013
all 7014
all 7015
spec 1153 569 1914
spec 7016 127 7017
spec 7001 311 7018
spec 6987 17 7019
imp 568 1643
all 7021
all 7022
= 6949 3577
imp 7024 89
all 7025
imp 7026 89
+ 3582 6947
= 17 7028
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 7027 7033
imp 7034 89
imp 7035 89
imp 7023 7036
imp 7037 89
imp 7038 89
imp 232 7039
imp 7040 89
imp 7041 89
all 7042
imp 7043 89
imp 7044 89
all 7045
imp 7046 89
+ 1306 576
= 169 7048
imp 7049 89
all 7050
imp 7051 89
imp 7052 1643
all 7053
all 7054
s 2488
+ 7056 1
+ 780 252
s 7058
* 7059 5
s 7060
= 7057 7061
imp 7062 89
all 7063
imp 7064 89
* 1 7061
+ 7066 2488
= 17 7067
imp 7068 89
all 7069
imp 7070 89
imp 7071 89
imp 7065 7072
imp 7073 89
imp 7074 89
imp 7055 7075
imp 7076 89
imp 7077 89
imp 232 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
imp 7083 89
all 7084
imp 7085 89
imp 2422 7086
+ 1627 569
= 169 7088
imp 7089 89
all 7090
imp 7091 89
imp 7092 1794
all 7093
all 7094
s 4374
+ 7096 1
+ 2086 127
s 7098
* 7099 5
s 7100
= 7097 7101
imp 7102 89
all 7103
imp 7104 89
* 1 7101
+ 7106 4374
= 17 7107
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 7105 7112
imp 7113 89
imp 7114 89
imp 7095 7115
imp 7116 89
imp 7117 89
imp 232 7118
imp 7119 89
imp 7120 89
all 7121
imp 7122 89
imp 7123 89
all 7124
imp 7125 89
imp 1808 7126
all 7127
= 4630 3424
imp 7129 89
all 7130
imp 7131 89
+ 3429 569
= 17 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7132 7138
imp 7139 89
imp 7140 89
imp 6683 7141
imp 7142 89
imp 7143 89
imp 232 7144
imp 7145 89
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
all 7150
imp 7151 89
imp 6715 3477
imp 7153 89
imp 7154 89
imp 232 7155
imp 7156 89
imp 7157 89
all 7158
imp 7159 89
imp 7160 89
all 7161
imp 7162 89
+ 1778 569
= 169 7164
imp 7165 89
all 7166
imp 7167 89
imp 7168 2066
all 7169
all 7170
+ 1306 127
s 7172
* 7173 5
s 7174
= 1165 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 1163
= 17 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
imp 7188 89
imp 7171 7189
imp 7190 89
imp 7191 89
imp 232 7192
imp 7193 89
imp 7194 89
all 7195
imp 7196 89
imp 7197 89
all 7198
imp 7199 89
imp 2080 7200
all 7201
all 7202
imp 7163 7203
imp 1159 2190
all 7205
all 7206
imp 7207 1183
imp 7208 89
imp 7209 89
imp 232 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 7215 89
all 7216
imp 7217 89
imp 2204 7218
all 7219
all 7220
imp 1808 7221
all 7222
spec 1200 569 1914
spec 7223 252 7224
spec 7204 112 7225
mp 7152 7226 1914
spec 7128 5 7227
spec 7087 1 7228
mp 1336 7229 1914
subst 7047 532 127 1914 7230
mp 6946 7020 7231
mp 6920 7232 1914
= 311 311
= 3891 1533
imp 7235 89
spec 7236 1 1914
refl 311
law 7238
mp 7234 7237 7239
intro 7240
subst 6909 311 17 7233 7241
mp 6905 1914 7242
intro 7243
gen 7244
mp 1967 1972 7245
intro 7246
dne 7247
mp 315 1914 7248
intro 7249
gen 7250
mp 131 1914 7251
intro 7252
dne 7253
intro 7254
intro 7255
intro 7256
gen 7257
gen 7258
gen 7259
gen 7260
gen 7261
mp 1257 6901 7262
intro 7263
+ 747 846
= 169 7265
imp 7266 89
all 7267
imp 7268 89
imp 7269 932
all 7270
all 7271
+ 569 618
s 7273
* 7274 5
s 7275
= 1165 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 1163
= 17 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
imp 7289 89
imp 7272 7290
imp 7291 89
imp 7292 89
imp 232 7293
imp 7294 89
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
all 7299
imp 7300 89
imp 6852 7301
all 7302
imp 1196 7303
all 7304
+ 576 0
= 169 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 1082
all 7311
all 7312
s 1523
+ 7314 1
* 3389 5
s 7316
= 7315 7317
imp 7318 89
all 7319
imp 7320 89
* 1 7317
+ 7322 1523
= 17 7323
imp 7324 89
all 7325
imp 7326 89
imp 7327 89
imp 7321 7328
imp 7329 89
imp 7330 89
imp 7313 7331
imp 7332 89
imp 7333 89
imp 232 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7339 89
all 7340
imp 7341 89
imp 5101 7342
all 7343
ind 1196
+ 747 0
= 169 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 932
all 7351
all 7352
+ 569 0
s 7354
* 7355 5
s 7356
= 722 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 112
= 17 7363
imp 7364 89
all 7365
imp 7366 89
imp 7367 89
imp 7361 7368
imp 7369 89
imp 7370 89
imp 7353 7371
imp 7372 89
imp 7373 89
imp 232 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
= 1 69
= 70 17
imp 236 932
all 7385
all 7386
imp 7387 1023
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
imp 7398 1035
spec 1037 112 1914
spec 7399 1 7400
mp 5101 7401 1914
subst 4834 1 51 7402 4836
spec 53 5 1914
subst 7384 51 1 7403 7404
refl 59
law 7406
subst 7383 59 5 7405 7407
imp 568 932
all 7409
all 7410
= 3732 3577
imp 7412 89
all 7413
imp 7414 89
+ 3582 252
= 17 7416
imp 7417 89
all 7418
imp 7419 89
imp 7420 89
imp 7415 7421
imp 7422 89
imp 7423 89
imp 7411 7424
imp 7425 89
imp 7426 89
imp 232 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
= 1 2671
add0 17
law 7437
refl 6129
law 7439
subst 7436 6129 17 7438 7440
subst 7435 17 6129 7441 1914
subst 7382 5 59 7408 7442
intro 7443
gen 7444
mp 7344 7345 7445
imp 2119 5046
all 7447
all 7448
imp 7449 2139
imp 7450 89
imp 7451 89
imp 232 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
imp 5363 6420
imp 7461 89
imp 7462 89
imp 232 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
= 5 2162
imp 7472 89
imp 7471 7473
imp 7474 89
imp 7475 89
all 7476
imp 7477 89
imp 7460 7478
imp 1979 1051
imp 7480 89
imp 7481 89
imp 232 7482
imp 7483 89
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
all 7488
imp 7489 89
= 5 2969
imp 7491 89
imp 2422 7492
imp 7493 89
imp 7494 89
all 7495
imp 7496 89
imp 7490 7497
all 7498
spec 1123 127 1914
spec 7499 5 7500
spec 7479 1 7501
mp 6852 7502 1914
+ 780 2115
= 169 7504
imp 7505 89
all 7506
imp 7507 89
imp 7508 5046
all 7509
all 7510
* 569 127
s 7512
+ 7513 1
+ 576 620
s 7515
* 7516 5
s 7517
= 7514 7518
imp 7519 89
all 7520
imp 7521 89
* 1 7518
+ 7523 7512
= 17 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7522 7529
imp 7530 89
imp 7531 89
imp 7511 7532
imp 7533 89
imp 7534 89
imp 232 7535
imp 7536 89
imp 7537 89
all 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
+ 2086 3422
= 169 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 1322
all 7549
all 7550
s 7265
* 7552 5
s 7553
= 722 7554
imp 7555 89
all 7556
imp 7557 89
* 1 7554
+ 7559 112
= 17 7560
imp 7561 89
all 7562
imp 7563 89
imp 7564 89
imp 7558 7565
imp 7566 89
imp 7567 89
imp 7551 7568
imp 7569 89
imp 7570 89
imp 232 7571
imp 7572 89
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
* 311 252
* 1533 569
= 7581 1
* 112 4734
* 127 992
= 7584 3891
subst 1500 5 4734 1914 4827
refl 7583
law 7587
subst 7585 4734 5 7586 7588
* 1 854
= 1 7584
= 7584 1
* 1113 252
* 5 127
* 7594 1
* 5 3891
= 7595 7596
spec 86 1 1914
spec 85 112 7598
spec 7597 252 7599
= 7581 2162
refl 7580
law 7602
subst 7601 311 1113 3895 7603
= 1 7581
* 1533 1
* 127 59
= 7606 7607
* 3910 1
* 252 59
= 7609 7610
all 7611
spec 86 112 1914
spec 7612 1 7613
spec 7608 252 7614
subst 7605 7580 7583 7615 7603
subst 7592 7580 7593 7604 7616
subst 7592 7593 7590 7600 7617
subst 7591 7583 7590 7618 7588
subst 7582 7593 7590 7600 7604
subst 7582 7590 7583 7619 7620
subst 7582 7583 148 7589 7621
imp 568 1322
all 7623
all 7624
* 6947 780
s 7626
+ 7627 1
= 7628 3577
imp 7629 89
all 7630
imp 7631 89
+ 3582 7626
= 17 7633
imp 7634 89
all 7635
imp 7636 89
imp 7637 89
imp 7632 7638
imp 7639 89
imp 7640 89
imp 7625 7641
imp 7642 89
imp 7643 89
imp 232 7644
imp 7645 89
imp 7646 89
all 7647
imp 7648 89
imp 7649 89
all 7650
imp 7651 89
+ 127 168
= 6184 1
+ 17 127
+ 51 7655
+ 252 356
= 1 7657
= 7657 1
+ 127 1695
+ 252 2622
= 7661 1
+ 51 133
+ 51 6183
= 7664 289
spec 3382 17 3383
refl 7663
law 7667
subst 7665 133 7655 7666 7668
+ 252 289
+ 51 1285
= 7670 7671
+ 569 8
+ 5 1341
= 7673 7674
all 7675
spec 34 127 1914
spec 7676 51 7677
spec 7672 17 7678
subst 7662 7663 7656 7669 7679
= 7657 1285
spec 5887 51 5888
= 1 2663
= 2663 1
= 2672 193
refl 6130
law 7686
subst 7685 6129 17 7438 7687
addS 17 0
law 7689
subst 7684 6130 168 7688 7690
refl 6126
law 7692
subst 7683 6126 168 7691 7693
subst 3772 6126 1695 7682 7694
refl 7653
law 7696
subst 7681 168 1695 7695 7697
subst 7659 7660 7656 7680 7698
subst 7658 7653 7656 7699 7697
+ 7655 51
+ 112 252
+ 7702 51
= 7703 1
+ 17 3343
+ 112 289
+ 51 113
= 7706 7707
+ 127 8
+ 5 128
= 7709 7710
all 7711
spec 34 17 1914
spec 7712 51 7713
spec 7708 127 7714
+ 17 2668
+ 112 3385
= 7717 113
refl 7716
law 7719
subst 7718 2668 3343 3384 7720
+ 7702 1
+ 112 1285
= 7722 7723
+ 6068 1
= 7725 7709
all 7726
spec 23 17 1914
spec 7727 127 7728
spec 7724 51 7729
subst 7704 7716 7705 7721 7730
subst 7704 7705 7656 7715 7731
s 7655
= 1 7703
+ 7655 0
s 7735
+ 7702 0
s 7737
= 7738 193
add0 7655
law 7740
refl 7736
law 7742
subst 7739 7735 7655 7741 7743
addS 7655 0
law 7745
subst 7704 7736 7733 7744 7746
refl 7701
law 7748
subst 7734 7701 7733 7747 7749
= 6184 193
refl 1389
law 7752
subst 7751 133 7655 7666 7753
subst 7654 7733 7701 7750 7754
subst 7654 7701 7656 7732 7755
subst 7654 7656 7653 7700 7756
+ 780 576
= 169 7758
imp 7759 89
all 7760
imp 7761 89
imp 7762 5046
all 7763
all 7764
+ 576 252
s 7766
* 7767 5
s 7768
= 6922 7769
imp 7770 89
all 7771
imp 7772 89
* 1 7769
+ 7774 3833
= 17 7775
imp 7776 89
all 7777
imp 7778 89
imp 7779 89
imp 7773 7780
imp 7781 89
imp 7782 89
imp 7765 7783
imp 7784 89
imp 7785 89
imp 232 7786
imp 7787 89
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
all 7792
imp 7793 89
+ 2086 747
= 169 7795
imp 7796 89
all 7797
imp 7798 89
imp 7799 1322
all 7800
all 7801
s 1155
* 7803 5
s 7804
= 722 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 112
= 17 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
imp 7818 89
imp 7802 7819
imp 7820 89
imp 7821 89
imp 232 7822
imp 7823 89
imp 7824 89
all 7825
imp 7826 89
imp 7827 89
all 7828
imp 7829 89
s 7795
= 169 7831
imp 7832 89
all 7833
imp 7834 89
imp 7835 1322
all 7836
all 7837
s 7803
* 7839 5
s 7840
= 1982 7841
imp 7842 89
all 7843
imp 7844 89
* 1 7841
+ 7846 1980
= 17 7847
imp 7848 89
all 7849
imp 7850 89
imp 7851 89
imp 7845 7852
imp 7853 89
imp 7854 89
imp 7838 7855
imp 7856 89
imp 7857 89
imp 232 7858
imp 7859 89
imp 7860 89
all 7861
imp 7862 89
imp 7863 89
all 7864
imp 7865 89
imp 7830 7866
imp 850 1643
all 7868
all 7869
= 2425 859
imp 7871 89
all 7872
imp 7873 89
+ 864 2423
= 17 7875
imp 7876 89
all 7877
imp 7878 89
imp 7879 89
imp 7874 7880
imp 7881 89
imp 7882 89
imp 7870 7883
imp 7884 89
imp 7885 89
imp 232 7886
imp 7887 89
imp 7888 89
all 7889
imp 7890 89
imp 7891 89
all 7892
imp 7893 89
imp 1657 7894
all 7895
spec 887 252 1914
spec 7896 133 7897
spec 7867 311 7898
= 7057 7805
imp 7900 89
all 7901
imp 7902 89
+ 7810 2488
= 17 7904
imp 7905 89
all 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7911 89
imp 7802 7912
imp 7913 89
imp 7914 89
imp 232 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7471 7923
spec 7924 1 1914
mp 5211 7925 1914
mp 7794 7899 7926
subst 7652 1389 7653 7757 7927
subst 7579 7580 148 7622 7928
intro 7929
mp 6853 1914 1914
intro 7931
intro 7932
mp 6855 1914 7933
intro 7934
dne 7935
mp 6853 7930 7936
intro 7937
mp 5211 1914 1914
intro 7939
intro 7940
mp 6855 1914 7941
intro 7942
dne 7943
mp 5211 7938 7944
intro 7945
mp 6856 7946 1914
mp 7543 1914 7947
intro 7948
gen 7949
mp 6858 7503 7950
intro 7951
dne 7952
intro 7953
gen 7954
intro 7955
gen 7956
mp 7305 7446 7957
intro 7958
gen 7959
gen 7960
gen 7961
mp 1201 7264 7962
intro 7963
= 619 2125
imp 7965 89
all 7966
imp 7967 89
+ 2130 127
= 17 7969
imp 7970 89
all 7971
imp 7972 89
imp 7973 89
imp 7968 7974
imp 7975 89
imp 7976 89
imp 6808 7977
imp 7978 89
imp 7979 89
imp 232 7980
imp 7981 89
imp 7982 89
all 7983
imp 7984 89
imp 7985 89
all 7986
imp 7987 89
imp 6819 104
imp 7988 7989
all 7990
all 7991
imp 1152 7992
all 7993
= 619 219
imp 7995 89
all 7996
imp 7997 89
+ 224 127
= 17 7999
imp 8000 89
all 8001
imp 8002 89
imp 8003 89
imp 7998 8004
imp 8005 89
imp 8006 89
imp 5019 8007
imp 8008 89
imp 8009 89
imp 232 8010
imp 8011 89
imp 8012 89
all 8013
imp 8014 89
imp 8015 89
all 8016
imp 8017 89
imp 6795 104
imp 8018 8019
all 8020
all 8021
ind 1152
imp 5101 1035
spec 1037 17 1914
spec 8024 1 8025
mp 6795 8026 1914
subst 4834 1 51 8027 4836
spec 8024 5 8025
mp 8018 8029 1914
subst 1540 51 1 8028 8030
intro 8031
intro 8032
gen 8033
gen 8034
mp 8022 8023 8035
= 17 3892
imp 8037 89
imp 6830 8038
imp 8039 89
imp 8040 89
all 8041
imp 5460 932
all 8043
all 8044
= 722 5466
imp 8046 89
all 8047
imp 8048 89
+ 5471 112
= 17 8050
imp 8051 89
all 8052
imp 8053 89
imp 8054 89
imp 8049 8055
imp 8056 89
imp 8057 89
imp 8045 8058
imp 8059 89
imp 8060 89
imp 232 8061
imp 8062 89
imp 8063 89
all 8064
imp 8065 89
imp 8066 89
all 8067
imp 8068 89
imp 6635 5437
imp 8070 89
imp 8071 89
imp 232 8072
imp 8073 89
imp 8074 89
all 8075
imp 8076 89
imp 8077 89
all 8078
imp 8079 89
imp 8080 6854
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8069 8085
imp 850 5046
all 8087
all 8088
imp 8089 1051
imp 8090 89
imp 8091 89
imp 232 8092
imp 8093 89
imp 8094 89
all 8095
imp 8096 89
imp 8097 89
all 8098
imp 8099 89
imp 1066 1322
all 8101
all 8102
imp 8103 1101
imp 8104 89
imp 8105 89
imp 232 8106
imp 8107 89
imp 8108 89
all 8109
imp 8110 89
imp 8111 89
all 8112
imp 8113 89
imp 8114 7473
imp 8115 89
imp 8116 89
all 8117
imp 8118 89
imp 8100 8119
all 8120
spec 1123 112 1914
spec 8121 17 8122
spec 8086 5 8123
mp 7988 8124 1914
= 17 4734
imp 8126 89
imp 8080 8127
imp 8128 89
imp 8129 89
all 8130
imp 8045 5480
imp 8132 89
imp 8133 89
imp 232 8134
imp 8135 89
imp 8136 89
all 8137
imp 8138 89
imp 8139 89
all 8140
imp 8141 89
imp 5531 5046
all 8143
all 8144
= 722 5537
imp 8146 89
all 8147
imp 8148 89
+ 5542 112
= 17 8150
imp 8151 89
all 8152
imp 8153 89
imp 8154 89
imp 8149 8155
imp 8156 89
imp 8157 89
imp 8145 8158
imp 8159 89
imp 8160 89
imp 232 8161
imp 8162 89
imp 8163 89
all 8164
imp 8165 89
imp 8166 89
all 8167
imp 8168 89
imp 6683 5507
imp 8170 89
imp 8171 89
imp 232 8172
imp 8173 89
imp 8174 89
all 8175
imp 8176 89
imp 8177 89
all 8178
imp 8179 89
imp 8180 7473
imp 8181 89
imp 8182 89
all 8183
imp 8184 89
imp 8169 8185
spec 7499 112 7500
spec 8186 5 8187
mp 8142 8188 1914
= 112 17
* 17 569
= 8191 1
mp 8126 1914 1914
intro 8193
intro 8194
mp 8128 1914 8195
intro 8196
dne 8197
subst 1481 17 4734 8198 4876
= 8191 2162
= 619 5423
imp 8201 89
all 8202
imp 8203 89
+ 5428 127
= 17 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8204 8210
imp 8211 89
imp 8212 89
imp 6635 8213
imp 8214 89
imp 8215 89
imp 232 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
= 3732 3424
imp 8225 89
all 8226
imp 8227 89
+ 3429 252
= 17 8229
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 8228 8234
imp 8235 89
imp 8236 89
imp 6683 8237
imp 8238 89
imp 8239 89
imp 232 8240
imp 8241 89
imp 8242 89
all 8243
imp 8244 89
imp 8245 89
all 8246
imp 8247 89
imp 8180 1540
imp 8248 8249
imp 7163 104
imp 6726 8251
all 8252
spec 8253 5 1914
spec 8250 1 8254
= 112 253
imp 8256 89
imp 8224 8257
mp 8224 1914 1914
intro 8259
intro 8260
mp 8258 1914 8261
intro 8262
dne 8263
mp 8224 8255 8264
mp 8080 1914 1914
intro 8266
intro 8267
mp 8128 1914 8268
intro 8269
dne 8270
mp 8080 8265 8271
refl 253
law 8273
subst 8200 5 1 8272 8274
subst 8192 4734 17 8199 8275
mp 8256 1914 1914
intro 8277
intro 8278
mp 8258 1914 8279
intro 8280
dne 8281
subst 1924 253 17 8276 8282
mp 8190 1914 8283
intro 8284
gen 8285
mp 8131 8189 8286
intro 8287
dne 8288
mp 37 1914 8289
intro 8290
gen 8291
mp 8042 8125 8292
intro 8293
dne 8294
intro 8295
intro 8296
gen 8297
gen 8298
intro 8299
gen 8300
mp 7994 8036 8301
gen 8302
mp 1154 7964 8303
intro 8304
imp 8042 89
= 112 4734
imp 8307 89
imp 8080 8308
imp 8309 89
imp 8310 89
all 8311
imp 8312 89
* 620 17
s 8314
= 7 8315
imp 8316 89
all 8317
imp 8318 89
* 1 8315
+ 8320 5
= 112 8321
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
imp 8319 8326
imp 8327 89
imp 8328 89
all 8329
= 252 244
imp 8331 89
all 8332
imp 8333 89
imp 8334 89
imp 242 8335
imp 8336 89
imp 8337 89
all 8338
imp 8339 89
all 8340
spec 393 5 1914
spec 8341 1 8342
spec 391 112 8343
= 127 2162
imp 8345 89
imp 8180 8346
imp 8347 89
imp 8348 89
all 8349
imp 8350 89
spec 8349 1 1914
= 127 225
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
imp 223 8357
imp 8358 89
= 569 244
imp 8360 89
all 8361
imp 8362 89
imp 8363 89
imp 242 8364
imp 8365 89
= 569 924
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 923 8371
imp 8372 89
imp 8366 8373
imp 1205 8374
all 8375
all 8376
= 169 1210
imp 8378 89
all 8379
imp 8380 89
+ 1215 17
= 127 8382
imp 8383 89
all 8384
imp 8385 89
imp 8386 89
imp 8381 8387
imp 8388 89
imp 8389 89
imp 8377 8390
imp 8391 89
imp 8392 89
imp 8359 8393
imp 8394 89
imp 8395 89
all 8396
imp 8397 89
spec 8078 17 1914
* 51 17
s 8400
= 217 8401
imp 8402 89
all 8403
imp 8404 89
* 1 8401
+ 8406 51
= 112 8407
imp 8408 89
all 8409
imp 8410 89
imp 8411 89
imp 8405 8412
imp 8413 89
* 256 127
s 8415
= 1069 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 1067
= 252 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
imp 804 8429
imp 1066 8430
all 8431
all 8432
imp 8433 8329
imp 8434 89
imp 8435 89
imp 8414 8436
imp 8437 89
spec 8396 5 1914
mp 8414 1914 1914
= 722 3422
imp 8441 89
all 8442
imp 8443 89
= 7 441
imp 8445 89
all 8446
imp 8447 89
* 1 441
+ 8449 5
= 569 8450
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
imp 8448 8455
imp 8456 89
s 356
* 8458 252
s 8459
= 919 8460
imp 8461 89
all 8462
imp 8463 89
* 1 8460
+ 8465 917
= 569 8466
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
imp 8464 8471
imp 8472 89
imp 8457 8473
imp 8444 8474
* 256 569
s 8476
= 5033 8477
imp 8478 89
all 8479
imp 8480 89
* 1 8477
+ 8482 2087
= 576 8483
imp 8484 89
all 8485
imp 8486 89
imp 8487 89
imp 8481 8488
imp 8489 89
imp 585 8490
imp 5531 8491
all 8492
spec 8493 5 1914
spec 8475 1 8494
= 1662 2115
imp 8496 89
all 8497
imp 8498 89
imp 2240 4709
imp 4352 8500
spec 5831 569 5833
spec 8501 846 8502
mp 1066 8503 1914
spec 102 569 1914
mp 8499 8504 8505
mp 2119 8495 8506
mp 804 8507 1914
intro 8508
intro 8509
gen 8510
gen 8511
mp 8433 1914 8512
mp 8328 8513 1914
intro 8514
mp 8435 8440 8515
intro 8516
mp 8438 8439 8517
intro 8518
mp 8398 8399 8519
intro 8520
mp 8080 1914 8521
* 2123 17
s 8523
= 994 8524
imp 8525 89
all 8526
imp 8527 89
* 1 8524
+ 8529 992
= 112 8530
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
imp 8528 8535
imp 8536 89
= 619 8524
imp 8538 89
all 8539
imp 8540 89
+ 8529 127
= 112 8542
imp 8543 89
all 8544
imp 8545 89
imp 8546 89
imp 8541 8547
imp 8548 89
* 5464 112
s 8550
= 3732 8551
imp 8552 89
all 8553
imp 8554 89
* 1 8551
+ 8556 252
= 127 8557
imp 8558 89
all 8559
imp 8560 89
imp 8561 89
imp 8555 8562
imp 8563 89
= 7 8551
imp 8565 89
all 8566
imp 8567 89
+ 8556 5
= 127 8569
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8568 8574
imp 8575 89
imp 8576 1924
imp 8564 8577
* 5535 127
s 8579
= 169 8580
imp 8581 89
all 8582
imp 8583 89
* 1 8580
+ 8585 17
= 252 8586
imp 8587 89
all 8588
imp 8589 89
imp 8590 89
imp 8584 8591
imp 8592 89
= 7 8580
imp 8594 89
all 8595
imp 8596 89
+ 8585 5
= 252 8598
imp 8599 89
all 8600
imp 8601 89
imp 8602 89
imp 8597 8603
imp 8604 89
imp 8605 104
imp 8593 8606
all 8607
= 169 441
imp 8609 89
all 8610
imp 8611 89
+ 8449 17
= 569 8613
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 8612 8618
imp 8619 89
imp 8457 104
imp 8620 8621
all 8622
all 8623
= 576 519
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
imp 517 8629
imp 8630 89
= 576 674
imp 8632 89
all 8633
imp 8634 89
imp 8635 89
imp 673 8636
imp 8637 89
imp 8638 104
imp 8631 8639
all 8640
all 8641
all 8642
spec 687 17 1914
spec 8643 5 8644
spec 8624 618 8645
spec 8608 112 8646
spec 8578 4734 8647
mp 8549 8648 1914
= 3732 620
imp 8650 89
all 8651
imp 8652 89
= 4630 846
imp 8654 89
all 8655
imp 8656 89
* 846 112
s 8658
= 7 8659
imp 8660 89
all 8661
imp 8662 89
* 1 8659
+ 8664 5
= 127 8665
imp 8666 89
all 8667
imp 8668 89
imp 8669 89
imp 8663 8670
imp 8671 89
= 817 8551
imp 8673 89
all 8674
imp 8675 89
+ 8556 815
= 127 8677
imp 8678 89
all 8679
imp 8680 89
imp 8681 89
imp 8676 8682
imp 8683 89
imp 8672 8684
imp 8657 8685
imp 2119 8430
all 8687
spec 8688 127 1914
spec 8686 1 8689
spec 92 618 1914
mp 8653 8690 8691
mp 8328 8692 1914
mp 8537 8649 8693
mp 8307 8522 8694
intro 8695
mp 8310 8352 8696
intro 8697
mp 8351 1914 8698
intro 8699
gen 8700
mp 8330 8344 8701
intro 8702
dne 8703
intro 8704
mp 1050 1914 1914
intro 8706
intro 8707
mp 1052 1914 8708
intro 8709
dne 8710
mp 1050 8705 8711
intro 8712
mp 853 1914 1914
intro 8714
intro 8715
mp 1052 1914 8716
intro 8717
dne 8718
mp 853 8713 8719
intro 8720
mp 1053 1914 1914
intro 8722
intro 8723
mp 1055 1914 8724
intro 8725
dne 8726
mp 1053 8721 8727
intro 8728
mp 232 1914 1914
intro 8730
intro 8731
mp 1055 1914 8732
intro 8733
dne 8734
mp 232 8729 8735
intro 8736
mp 1056 8737 1914
mp 8313 1914 8738
intro 8739
gen 8740
mp 1058 1914 8741
intro 8742
dne 8743
mp 8306 1914 8744
intro 8745
gen 8746
mp 1061 1914 8747
intro 8748
dne 8749
intro 8750
gen 8751
gen 8752
gen 8753
mp 1124 8305 8754
intro 8755
= 5 51
= 17 51
= 619 8401
imp 8759 89
all 8760
imp 8761 89
+ 8406 127
= 112 8763
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
imp 8762 8768
imp 8769 89
= 7 8401
imp 8771 89
all 8772
imp 8773 89
+ 8406 5
= 112 8775
imp 8776 89
all 8777
imp 8778 89
imp 8779 89
imp 8774 8780
imp 8781 89
imp 8782 4304
imp 8770 8783
* 51 112
s 8785
= 169 8786
imp 8787 89
all 8788
imp 8789 89
* 1 8786
+ 8791 17
= 127 8792
imp 8793 89
all 8794
imp 8795 89
imp 8796 89
imp 8790 8797
imp 8798 89
= 7 8786
imp 8800 89
all 8801
imp 8802 89
+ 8791 5
= 127 8804
imp 8805 89
all 8806
imp 8807 89
imp 8808 89
imp 8803 8809
imp 8810 89
imp 8811 104
imp 8799 8812
all 8813
= 569 519
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 517 8819
imp 8820 89
= 569 674
imp 8822 89
all 8823
imp 8824 89
imp 8825 89
imp 673 8826
imp 8827 89
imp 8828 104
imp 8821 8829
all 8830
all 8831
all 8832
spec 687 5 1914
spec 8833 1 8834
spec 685 0 8835
spec 8814 17 8836
spec 8784 51 8837
mp 1022 8838 1914
mp 232 8839 1914
intro 8840
mp 1022 1914 1914
intro 8842
intro 8843
mp 1024 1914 8844
intro 8845
dne 8846
mp 1022 8841 8847
intro 8848
mp 1010 1914 1914
intro 8850
intro 8851
mp 1024 1914 8852
intro 8853
dne 8854
mp 1010 8849 8855
intro 8856
mp 1025 1914 1914
intro 8858
intro 8859
mp 1027 1914 8860
intro 8861
dne 8862
mp 1025 8857 8863
intro 8864
mp 1027 1914 8732
intro 8866
dne 8867
mp 232 8865 8868
intro 8869
mp 1028 8870 1914
mp 8758 1914 8871
intro 8872
gen 8873
mp 1030 1914 8874
intro 8875
dne 8876
mp 8757 1914 8877
intro 8878
gen 8879
mp 1033 1914 8880
intro 8881
dne 8882
intro 8883
gen 8884
gen 8885
mp 1038 8756 8886
intro 8887
all 1430
imp 8889 89
= 113 148
imp 8891 89
all 8892
imp 8893 89
= 128 146
imp 8895 89
all 8896
imp 8897 89
= 147 5
imp 8899 89
all 8900
imp 8901 89
imp 8902 692
imp 8898 8903
imp 108 1957
imp 3108 8905
all 8906
spec 125 17 1914
spec 8907 70 8908
spec 8904 5 8909
= 128 1533
imp 8911 89
all 8912
imp 8913 89
imp 302 8914
spec 332 17 1914
spec 8915 1 8916
mp 302 8917 4777
mp 8894 8910 8918
= 148 1
imp 8920 8902
spec 110 70 1914
spec 8921 5 8922
mp 984 8923 1914
mp 8890 8919 8924
intro 8925
* 17 0
mul0 17
law 8928
= 148 311
refl 70
law 8931
subst 8930 1 0 1914 8932
subst 8920 8927 0 8929 8933
= 1 148
subst 8935 70 5 1914 8932
subst 1540 70 0 8934 8936
mp 1401 1914 8937
intro 8938
mp 192 8926 8939
mp 117 1914 8940
intro 8941
gen 8942
mp 986 1914 8943
intro 8944
dne 8945
intro 8946
intro 8947
gen 8948
gen 8949
mp 991 8888 8950
intro 8951
mp 971 1914 1914
intro 8953
intro 8954
mp 973 6606 8955
intro 8956
dne 8957
mp 901 8958 1914
mp 905 8959 1914
intro 8960
intro 8961
intro 8962
gen 8963
gen 8964
gen 8965
mp 983 8952 8966
intro 8967
imp 204 89
spec 616 1 1914
spec 615 5 8970
mp 8969 8971 1914
mp 186 1914 8972
intro 8973
dne 8974
intro 8975
gen 8976
gen 8977
mp 897 8968 8978
intro 8979
imp 1062 89
all 8981
imp 8982 89
imp 891 8983
all 8984
imp 1034 89
all 8986
imp 8987 89
ind 891
spec 8986 51 1914
spec 287 1 1914
mp 287 8990 8991
intro 8992
mp 8988 8989 8993
imp 6819 89
all 8995
imp 8996 89
spec 8995 4249 1914
* 112 569
s 8999
+ 9000 1
= 9001 2125
imp 9002 89
all 9003
imp 9004 89
+ 2130 8999
= 17 9006
imp 9007 89
all 9008
imp 9009 89
imp 9010 89
imp 9005 9011
imp 9012 89
imp 9013 89
imp 6808 9014
imp 9015 89
imp 9016 89
imp 232 9017
imp 9018 89
imp 9019 89
all 9020
imp 9021 89
imp 9022 89
all 9023
imp 9024 89
imp 1112 9025
* 112 576
s 9027
+ 9028 1
= 9029 859
imp 9030 89
all 9031
imp 9032 89
+ 864 9027
= 17 9034
imp 9035 89
all 9036
imp 9037 89
imp 9038 89
imp 9033 9039
imp 9040 89
imp 9041 89
imp 6841 9042
imp 9043 89
imp 9044 89
imp 232 9045
imp 9046 89
imp 9047 89
all 9048
imp 9049 89
imp 9050 89
all 9051
imp 9052 89
imp 946 9053
all 9054
spec 887 17 1914
spec 9055 5 9056
spec 9026 1 9057
mp 845 9058 1914
mp 884 8998 9059
intro 9060
mp 8997 1914 9061
intro 9062
gen 9063
mp 890 1914 9064
intro 9065
dne 9066
intro 9067
gen 9068
mp 8985 8994 9069
gen 9070
mp 893 8980 9071
intro 9072
* 127 569
s 9074
+ 9075 1
= 9076 2125
imp 9077 89
all 9078
imp 9079 89
+ 2130 9074
= 17 9081
imp 9082 89
all 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 89
imp 6808 9089
imp 9090 89
imp 9091 89
imp 232 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
* 252 576
s 9101
+ 9102 1
= 9103 5466
imp 9104 89
all 9105
imp 9106 89
+ 5471 9101
= 17 9108
imp 9109 89
all 9110
imp 9111 89
imp 9112 89
imp 9107 9113
imp 9114 89
imp 9115 89
imp 8045 9116
imp 9117 89
imp 9118 89
imp 232 9119
imp 9120 89
imp 9121 89
all 9122
imp 9123 89
imp 9124 89
all 9125
imp 9126 89
= 7 438
imp 9128 89
all 9129
imp 9130 89
* 1 438
+ 9132 5
= 569 9133
imp 9134 89
all 9135
imp 9136 89
imp 9137 89
imp 9131 9138
imp 9139 89
imp 9140 251
imp 5460 9141
all 9142
all 9143
imp 9144 89
imp 9115 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 585 251
imp 5531 9153
all 9154
all 9155
imp 9156 89
imp 8157 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
* 17 127
= 780 749
imp 9167 89
all 9168
imp 9169 89
imp 9170 89
imp 746 9171
imp 9172 89
imp 9173 251
imp 740 9174
all 9175
all 9176
imp 9177 89
imp 736 9178
imp 9179 89
imp 9180 89
all 9181
imp 9182 89
imp 9183 89
all 9184
imp 9185 89
all 9186
all 9187
spec 772 5 1914
spec 9188 1 9189
spec 770 356 9190
spec 9165 9166 9191
* 569 747
s 9193
+ 9194 1
= 9195 5537
imp 9196 89
all 9197
imp 9198 89
+ 5542 9193
= 17 9200
imp 9201 89
all 9202
imp 9203 89
imp 9204 89
imp 9199 9205
imp 9206 89
imp 9207 89
imp 8145 9208
imp 9209 89
imp 9210 89
imp 232 9211
imp 9212 89
imp 9213 89
all 9214
imp 9215 89
imp 9216 89
all 9217
imp 9218 89
s 2086
= 169 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 1322
all 9225
all 9226
* 576 780
s 9228
+ 9229 1
s 3422
* 9231 5
s 9232
= 9230 9233
imp 9234 89
all 9235
imp 9236 89
* 1 9233
+ 9238 9228
= 17 9239
imp 9240 89
all 9241
imp 9242 89
imp 9243 89
imp 9237 9244
imp 9245 89
imp 9246 89
imp 9227 9247
imp 9248 89
imp 9249 89
imp 232 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
= 112 225
imp 9259 89
all 9260
imp 9261 89
imp 9262 89
imp 223 9263
imp 9264 89
= 252 5038
imp 9266 89
all 9267
imp 9268 89
imp 9269 89
imp 5037 9270
imp 9271 89
imp 8337 9272
imp 5531 9273
all 9274
all 9275
= 112 9200
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
imp 9199 9281
imp 9282 89
imp 9283 89
imp 9276 9284
imp 9285 89
imp 9286 89
imp 9265 9287
imp 9288 89
imp 9289 89
all 9290
imp 9291 89
spec 9256 5 1914
spec 9290 1 1914
= 217 8786
imp 9295 89
all 9296
imp 9297 89
+ 8791 51
= 127 9299
imp 9300 89
all 9301
imp 9302 89
imp 9303 89
imp 9298 9304
imp 9305 89
= 289 846
imp 9307 89
all 9308
imp 9309 89
= 289 2115
imp 9311 89
all 9312
imp 9313 89
* 51 127
s 9315
= 7 9316
imp 9317 89
all 9318
imp 9319 89
* 1 9316
+ 9321 5
= 252 9322
imp 9323 89
all 9324
imp 9325 89
imp 9326 89
imp 9320 9327
imp 9328 89
imp 9329 8782
imp 9314 9330
spec 9143 0 1914
spec 9331 51 9332
spec 293 252 1914
mp 9310 9333 9334
mp 9306 9335 1914
mp 232 1914 9336
= 5 576
imp 9338 89
* 256 252
s 9340
= 919 9341
imp 9342 89
all 9343
imp 9344 89
* 1 9341
+ 9346 917
= 569 9347
imp 9348 89
all 9349
imp 9350 89
imp 9351 89
imp 9345 9352
imp 9353 89
+ 256 1
= 9355 3422
imp 9356 89
all 9357
imp 9358 89
+ 8458 1
= 9360 3461
imp 9361 89
all 9362
imp 9363 89
* 8458 569
s 9365
= 7 9366
imp 9367 89
all 9368
imp 9369 89
* 1 9366
+ 9371 5
= 576 9372
imp 9373 89
all 9374
imp 9375 89
imp 9376 89
imp 9370 9377
imp 9378 89
* 8458 127
s 9380
= 7 9381
imp 9382 89
all 9383
imp 9384 89
* 1 9381
+ 9386 5
= 252 9387
imp 9388 89
all 9389
imp 9390 89
imp 9391 89
imp 9385 9392
imp 9393 89
imp 9379 9394
imp 9364 9395
imp 756 9140
imp 9224 9397
all 9398
spec 9399 6 1914
spec 9396 3408 9400
= 9360 6
imp 9402 89
all 9403
imp 9404 89
imp 4709 9405
spec 175 6 1914
spec 9406 576 9407
mp 1205 9408 1914
mp 9359 9401 9409
* 356 569
s 9411
= 7 9412
imp 9413 89
all 9414
imp 9415 89
* 1 9412
+ 9417 5
= 576 9418
imp 9419 89
all 9420
imp 9421 89
imp 9422 89
imp 9416 9423
imp 9424 89
= 5033 9366
imp 9426 89
all 9427
imp 9428 89
+ 9371 2087
= 576 9430
imp 9431 89
all 9432
imp 9433 89
imp 9434 89
imp 9429 9435
imp 9436 89
imp 9425 9437
imp 4373 9438
* 256 576
s 9440
= 1309 9441
imp 9442 89
all 9443
imp 9444 89
* 1 9441
+ 9446 1307
= 747 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 89
imp 9445 9452
imp 9453 89
imp 756 9454
imp 3418 9455
all 9456
spec 9457 5 1914
spec 9439 1 9458
mp 1205 9459 1914
all 9399
s 1306
= 169 9462
imp 9463 89
all 9464
imp 9465 89
imp 9466 790
all 9467
all 9468
= 722 3461
imp 9470 89
all 9471
imp 9472 89
imp 681 9425
imp 9473 9474
imp 9469 9475
s 1627
= 169 9477
imp 9478 89
all 9479
imp 9480 89
* 168 780
s 9482
= 7 9483
imp 9484 89
all 9485
imp 9486 89
* 1 9483
+ 9488 5
= 2086 9489
imp 9490 89
all 9491
imp 9492 89
imp 9493 89
imp 9487 9494
imp 9495 89
imp 9496 756
imp 9481 9497
all 9498
all 9499
imp 9140 756
imp 9224 9501
imp 9500 9502
all 9503
* 168 2086
s 9505
= 7 9506
imp 9507 89
all 9508
imp 9509 89
* 1 9506
+ 9511 5
= 1306 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9510 9517
imp 9518 89
imp 9519 789
imp 568 9520
all 9521
all 9522
imp 585 789
imp 797 9524
imp 9523 9525
all 9526
all 9527
* 168 1306
s 9529
= 7 9530
imp 9531 89
all 9532
imp 9533 89
* 1 9530
+ 9535 5
= 1627 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9534 9541
imp 9542 89
= 2086 578
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
imp 575 9548
imp 9549 89
imp 9543 9550
imp 568 9551
all 9552
all 9553
= 747 700
imp 9555 89
all 9556
imp 9557 89
imp 9558 89
imp 698 9559
imp 9560 89
imp 9561 9496
imp 797 9562
imp 9554 9563
all 9564
all 9565
all 9566
* 168 1627
s 9568
= 7 9569
imp 9570 89
all 9571
imp 9572 89
* 1 9569
+ 9574 5
= 1778 9575
imp 9576 89
all 9577
imp 9578 89
imp 9579 89
imp 9573 9580
imp 9581 89
imp 9582 585
imp 568 9583
all 9584
all 9585
imp 804 9519
imp 797 9587
imp 9586 9588
all 9589
all 9590
all 9591
all 9592
= 2050 782
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
imp 779 9598
imp 9599 89
imp 9600 585
imp 568 9601
all 9602
all 9603
= 1627 578
imp 9605 89
all 9606
imp 9607 89
imp 9608 89
imp 575 9609
imp 9610 89
imp 804 9611
imp 797 9612
imp 9604 9613
all 9614
all 9615
all 9616
all 9617
all 9618
spec 813 252 1914
spec 9619 127 9620
spec 9593 112 9621
spec 9567 17 9622
spec 9528 2115 9623
spec 9504 5 9624
spec 9476 1 9625
mp 9461 9626 1914
mp 5460 9627 1914
mp 251 9628 1914
mp 9140 9460 9629
mp 9354 9410 9630
intro 9631
= 25 747
imp 9633 89
all 9634
imp 9635 89
imp 1541 4709
imp 121 9637
spec 210 5 1914
spec 9638 576 9639
imp 6340 121
spec 325 5 1914
spec 9641 576 9642
mp 5460 9643 1914
mp 9636 9640 9644
mp 9339 9645 1914
mp 1205 9632 9646
mp 931 1914 9647
intro 9648
* 17 2086
s 9650
+ 9651 1
s 6
* 9653 127
s 9654
= 9652 9655
imp 9656 89
all 9657
imp 9658 89
* 1 9655
+ 9660 9650
= 252 9661
imp 9662 89
all 9663
imp 9664 89
imp 9665 89
imp 9659 9666
imp 9667 89
subst 1500 5 576 1914 4827
s 3461
* 9670 127
s 9671
= 5033 9672
imp 9673 89
all 9674
imp 9675 89
* 1 9672
+ 9677 2087
= 252 9678
imp 9679 89
all 9680
imp 9681 89
imp 9682 89
imp 9676 9683
imp 9684 89
* 3422 112
s 9686
= 7 9687
imp 9688 89
all 9689
imp 9690 89
* 1 9687
+ 9692 5
= 127 9693
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
imp 9691 9698
imp 9699 89
= 4643 9687
imp 9701 89
all 9702
imp 9703 89
+ 9692 576
= 127 9705
imp 9706 89
all 9707
imp 9708 89
imp 9709 89
imp 9704 9710
imp 9711 89
+ 3422 1
* 3461 127
s 9714
= 9713 9715
imp 9716 89
all 9717
imp 9718 89
* 1 9715
+ 9720 747
= 252 9721
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9719 9726
imp 9727 89
= 7 9715
imp 9729 89
all 9730
imp 9731 89
+ 9720 5
= 252 9733
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9732 9738
imp 9739 89
imp 9740 4674
imp 9728 9741
* 9220 252
s 9743
= 169 9744
imp 9745 89
all 9746
imp 9747 89
* 1 9744
+ 9749 17
= 569 9750
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 9748 9755
imp 9756 89
= 7 9744
imp 9758 89
all 9759
imp 9760 89
+ 9749 5
= 569 9762
imp 9763 89
all 9764
imp 9765 89
imp 9766 89
imp 9761 9767
imp 9768 89
imp 9769 104
imp 9757 9770
all 9771
= 169 9412
imp 9773 89
all 9774
imp 9775 89
+ 9417 17
= 576 9777
imp 9778 89
all 9779
imp 9780 89
imp 9781 89
imp 9776 9782
imp 9783 89
imp 9425 104
imp 9784 9785
all 9786
all 9787
= 747 519
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
imp 517 9793
imp 9794 89
= 747 674
imp 9796 89
all 9797
imp 9798 89
imp 9799 89
imp 673 9800
imp 9801 89
imp 9802 104
imp 9795 9803
all 9804
all 9805
all 9806
spec 687 112 1914
spec 9807 17 9808
spec 9788 576 9809
spec 9772 569 9810
spec 9742 1 9811
* 3422 252
s 9813
= 4643 9814
imp 9815 89
all 9816
imp 9817 89
* 1 9814
+ 9819 576
= 569 9820
imp 9821 89
all 9822
imp 9823 89
imp 9824 89
imp 9818 9825
imp 9826 89
= 9713 3422
imp 9828 89
all 9829
imp 9830 89
+ 3461 1
= 9832 3461
imp 9833 89
all 9834
imp 9835 89
* 3461 569
s 9837
= 7 9838
imp 9839 89
all 9840
imp 9841 89
* 1 9838
+ 9843 5
= 576 9844
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
imp 9842 9849
imp 9850 89
imp 9851 9740
imp 9836 9852
spec 9399 576 1914
spec 9853 569 9854
spec 92 2115 1914
mp 9831 9855 9856
mp 9827 9857 1914
mp 9712 9812 9858
= 169 482
imp 9860 89
all 9861
imp 9862 89
* 1 482
+ 9864 17
= 252 9865
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
imp 9863 9870
imp 9871 89
subst 9872 5 576 1914 1914
mp 9700 9859 9873
subst 9685 569 1 9874 1914
subst 9668 576 5 9669 9875
mp 931 1914 9876
intro 9877
mp 9339 9649 9878
intro 9879
dne 9880
intro 9881
intro 9882
gen 9883
gen 9884
mp 8045 1914 9885
mp 9115 9886 1914
intro 9887
mp 9118 9337 9888
intro 9889
mp 9121 9294 9890
intro 9891
mp 9292 9293 9892
intro 9893
intro 9894
mp 9144 1914 1914
intro 9896
intro 9897
mp 9146 1914 9898
intro 9899
dne 9900
mp 9144 9895 9901
intro 9902
mp 9115 1914 1914
intro 9904
intro 9905
mp 9146 1914 9906
intro 9907
dne 9908
mp 9115 9903 9909
intro 9910
mp 9147 9911 1914
mp 9258 1914 9912
intro 9913
gen 9914
mp 9149 1914 9915
intro 9916
dne 9917
mp 9219 1914 9918
intro 9919
gen 9920
mp 9152 9192 9921
intro 9922
dne 9923
intro 9924
mp 736 1914 1914
intro 9926
intro 9927
mp 835 1914 9928
intro 9929
dne 9930
mp 736 9925 9931
intro 9932
mp 833 1914 1914
intro 9934
intro 9935
mp 835 1914 9936
intro 9937
dne 9938
mp 833 9933 9939
intro 9940
mp 836 1914 1914
intro 9942
intro 9943
mp 838 1914 9944
intro 9945
dne 9946
mp 836 9941 9947
intro 9948
mp 838 1914 8732
intro 9950
dne 9951
mp 232 9949 9952
intro 9953
mp 839 9954 1914
mp 9127 1914 9955
intro 9956
gen 9957
mp 841 1914 9958
intro 9959
dne 9960
mp 9100 1914 9961
intro 9962
gen 9963
mp 844 1914 9964
intro 9965
dne 9966
intro 9967
gen 9968
gen 9969
gen 9970
mp 888 9073 9971
intro 9972
* 356 576
s 9974
= 7 9975
imp 9976 89
all 9977
imp 9978 89
* 1 9975
+ 9980 5
= 747 9981
imp 9982 89
all 9983
imp 9984 89
imp 9985 89
imp 9979 9986
imp 9987 89
imp 9988 89
all 9989
imp 789 89
all 9991
imp 9992 89
= 2086 244
imp 9994 89
all 9995
imp 9996 89
imp 9997 89
imp 242 9998
imp 9999 89
imp 10000 89
all 10001
imp 10002 89
all 10003
spec 393 569 1914
spec 10004 252 10005
spec 9993 5 10006
= 169 9975
imp 10008 89
all 10009
imp 10010 89
+ 9980 17
= 747 10012
imp 10013 89
all 10014
imp 10015 89
imp 10016 89
imp 10011 10017
imp 10018 89
* 618 747
s 10020
= 7 10021
imp 10022 89
all 10023
imp 10024 89
* 1 10021
+ 10026 5
= 780 10027
imp 10028 89
all 10029
imp 10030 89
imp 10031 89
imp 10025 10032
imp 10033 89
* 618 569
s 10035
= 169 10036
imp 10037 89
all 10038
imp 10039 89
* 1 10036
+ 10041 17
= 576 10042
imp 10043 89
all 10044
imp 10045 89
imp 10046 89
imp 10040 10047
imp 10048 89
= 7 10036
imp 10050 89
all 10051
imp 10052 89
+ 10041 5
= 576 10054
imp 10055 89
all 10056
imp 10057 89
imp 10058 89
imp 10053 10059
imp 10060 89
imp 10061 104
imp 10049 10062
* 620 576
s 10064
= 169 10065
imp 10066 89
all 10067
imp 10068 89
* 1 10065
+ 10070 17
= 747 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 89
imp 10069 10076
imp 10077 89
= 7 10065
imp 10079 89
all 10080
imp 10081 89
+ 10070 5
= 747 10083
imp 10084 89
all 10085
imp 10086 89
imp 10087 89
imp 10082 10088
imp 10089 89
imp 10090 104
imp 10078 10091
all 10092
* 356 747
s 10094
= 169 10095
imp 10096 89
all 10097
imp 10098 89
* 1 10095
+ 10100 17
= 780 10101
imp 10102 89
all 10103
imp 10104 89
imp 10105 89
imp 10099 10106
imp 10107 89
= 7 10095
imp 10109 89
all 10110
imp 10111 89
+ 10100 5
= 780 10113
imp 10114 89
all 10115
imp 10116 89
imp 10117 89
imp 10112 10118
imp 10119 89
imp 10120 104
imp 10108 10121
all 10122
all 10123
= 2086 519
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 517 10129
imp 10130 89
= 2086 674
imp 10132 89
all 10133
imp 10134 89
imp 10135 89
imp 673 10136
imp 10137 89
imp 10138 104
imp 10131 10139
all 10140
all 10141
all 10142
spec 687 252 1914
spec 10143 127 10144
spec 10124 17 10145
spec 10093 1 10146
spec 10063 5 10147
= 619 252
imp 10149 89
all 10150
imp 10151 89
imp 10034 10061
imp 10152 10153
imp 740 9497
all 10155
spec 10156 17 1914
spec 10154 1 10157
mp 6294 10158 1914
mp 9988 10159 1914
mp 8457 10148 10160
mp 8620 10161 1914
subst 10034 1 5 10162 1914
mp 10019 1914 10163
intro 10164
gen 10165
mp 9990 10007 10166
intro 10167
dne 10168
intro 10169
intro 10170
intro 10171
gen 10172
gen 10173
gen 10174
gen 10175
gen 10176
gen 10177
gen 10178
mp 814 9973 10179
intro 10180
imp 421 341
imp 302 10182
all 10183
+ 252 17
+ 10185 1
= 10186 5
imp 10187 89
all 10188
imp 10189 89
imp 10190 89
imp 10184 10191
imp 10192 89
imp 10193 89
imp 302 10194
imp 10195 89
imp 10196 89
all 10197
+ 569 112
+ 10199 1
= 10200 5
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
imp 344 10205
imp 10206 89
imp 10207 89
imp 302 10208
imp 10209 89
imp 10210 89
all 10211
imp 10212 89
spec 354 113 1914
spec 10213 5 10214
imp 789 251
imp 1066 10216
all 10217
all 10218
imp 10219 89
imp 1136 10220
imp 10221 89
imp 10222 89
all 10223
imp 10224 89
imp 10225 89
all 10226
imp 10227 89
imp 756 707
imp 740 10229
all 10230
all 10231
imp 10232 89
all 10233
imp 1961 341
imp 302 10235
all 10236
imp 789 707
imp 1066 10238
all 10239
all 10240
imp 10241 89
all 10242
imp 10243 89
imp 2937 10244
imp 10237 10245
imp 302 10246
imp 9496 707
imp 568 10248
all 10249
all 10250
imp 10251 89
all 10252
imp 10253 89
imp 2154 10254
imp 344 10255
imp 302 10256
all 10257
= 1306 578
imp 10259 89
all 10260
imp 10261 89
imp 10262 89
imp 575 10263
imp 10264 89
imp 10265 707
imp 568 10266
all 10267
all 10268
imp 10269 89
all 10270
imp 10271 89
imp 2240 10272
imp 344 10273
imp 302 10274
all 10275
all 10276
spec 720 127 1914
spec 10277 112 10278
spec 10258 17 10279
spec 10247 1 10280
mp 302 10281 1914
mp 10184 10282 1914
= 1285 10185
imp 10284 89
all 10285
imp 10286 89
= 1341 10199
imp 10288 89
all 10289
imp 10290 89
imp 10204 2937
imp 10291 10292
imp 108 2154
imp 2244 10294
all 10295
spec 125 127 1914
spec 10296 6068 10297
spec 10293 1 10298
= 6068 6068
spec 10285 5 1914
refl 6068
law 10302
mp 10300 10301 10303
intro 10304
mp 10287 10299 10305
mp 10190 10306 1914
mp 1957 10283 10307
imp 9496 251
imp 1205 10309
all 10310
all 10311
imp 10312 89
imp 5375 10313
imp 10314 89
imp 10315 89
all 10316
imp 10317 89
imp 10318 89
all 10319
imp 10320 89
* 620 112
s 10322
= 619 10323
imp 10324 89
all 10325
imp 10326 89
* 1 10323
+ 10328 127
= 5 10329
imp 10330 89
all 10331
imp 10332 89
imp 10333 89
imp 10327 10334
imp 10335 89
= 127 9133
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 9131 10341
imp 10342 89
= 112 9133
imp 10344 89
all 10345
imp 10346 89
imp 10347 89
imp 9131 10348
imp 10349 89
imp 10343 10350
imp 1066 10351
all 10352
all 10353
imp 10354 89
imp 10336 10355
imp 10356 89
imp 10357 89
all 10358
imp 1961 473
imp 302 10360
all 10361
imp 4547 554
imp 302 10363
all 10364
* 846 127
s 10366
= 169 10367
imp 10368 89
all 10369
imp 10370 89
* 1 10367
+ 10372 17
= 5 10373
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 10371 10378
imp 10379 89
= 252 578
imp 10381 89
all 10382
imp 10383 89
imp 10384 89
imp 575 10385
imp 10386 89
imp 10387 592
imp 1205 10388
all 10389
all 10390
imp 10391 89
imp 10380 10392
imp 10393 89
imp 10394 89
all 10395
imp 10396 89
imp 337 10397
imp 10365 10398
imp 550 10399
imp 337 425
imp 302 10401
all 10402
= 5 8613
imp 10404 89
all 10405
imp 10406 89
imp 10407 89
imp 8612 10408
imp 10409 89
= 569 749
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
imp 746 10415
imp 10416 89
= 112 749
imp 10418 89
all 10419
imp 10420 89
imp 10421 89
imp 746 10422
imp 10423 89
imp 10417 10424
imp 568 10425
all 10426
all 10427
imp 10428 89
imp 10410 10429
imp 10430 89
imp 10431 89
all 10432
imp 10433 89
imp 421 10434
imp 10403 10435
imp 417 10436
all 10437
spec 608 1 1914
spec 607 5 10439
spec 10438 112 10440
spec 10400 17 10441
mp 298 10442 1914
mp 10362 10443 1914
= 10200 17
imp 10445 89
all 10446
imp 10447 89
= 113 10199
imp 10449 89
all 10450
imp 10451 89
+ 576 127
= 128 10453
imp 10454 89
all 10455
imp 10456 89
+ 10453 1
= 10458 5
imp 10459 89
all 10460
imp 10461 89
imp 10462 692
imp 10457 10463
spec 8907 10185 8908
spec 10464 5 10465
+ 17 252
= 10467 10185
spec 10450 252 1914
spec 5887 252 5888
mp 10468 10469 10470
intro 10471
mp 10452 10466 10472
mp 10448 10473 1914
mp 117 10444 10474
imp 9519 251
imp 5418 10476
all 10477
all 10478
imp 10479 89
imp 6361 10480
imp 10481 89
imp 10482 89
all 10483
imp 10484 89
imp 10485 89
all 10486
imp 10487 89
spec 10486 1 1914
imp 789 10350
imp 1066 10490
all 10491
all 10492
imp 10493 89
imp 10336 10494
imp 10495 89
spec 10316 17 1914
mp 10336 1914 1914
= 252 9418
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 9416 10503
imp 10504 89
= 127 9418
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 9416 10510
imp 10511 89
imp 10505 10512
imp 4352 10513
= 252 749
imp 10515 89
all 10516
imp 10517 89
imp 10518 89
imp 746 10519
imp 10520 89
imp 10417 10521
imp 5418 10522
all 10523
spec 10524 5 1914
spec 10514 1 10525
mp 1066 10526 1914
* 356 780
s 10528
= 7 10529
imp 10530 89
all 10531
imp 10532 89
* 1 10529
+ 10534 5
= 2086 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
imp 10533 10540
imp 10541 89
imp 10542 10505
imp 4352 10543
imp 9519 10417
imp 5418 10545
all 10546
spec 10547 5 1914
spec 10544 1 10548
mp 1066 10549 1914
mp 789 10550 1914
mp 10343 10527 10551
intro 10552
intro 10553
gen 10554
gen 10555
mp 10493 10498 10556
intro 10557
mp 10496 10497 10558
intro 10559
mp 10318 10489 10560
intro 10561
intro 10562
mp 10354 1914 1914
intro 10564
intro 10565
mp 10356 1914 10566
intro 10567
dne 10568
mp 10354 10563 10569
intro 10570
intro 10498
intro 10572
mp 10356 1914 10573
intro 10574
dne 10575
mp 10336 10571 10576
intro 10577
mp 10357 10578 1914
mp 10488 1914 10579
intro 10580
gen 10581
mp 10359 10475 10582
intro 10583
dne 10584
mp 10321 1914 10585
intro 10586
gen 10587
mp 10234 10308 10588
intro 10589
dne 10590
intro 10591
mp 10190 1914 1914
intro 10593
intro 10594
mp 10192 1914 10595
intro 10596
dne 10597
mp 10190 10592 10598
intro 10599
mp 10184 1914 1914
intro 10601
intro 10602
mp 10192 1914 10603
intro 10604
dne 10605
mp 10184 10600 10606
intro 10607
mp 10193 1914 1914
intro 10609
intro 10610
mp 10195 1914 10611
intro 10612
dne 10613
mp 10193 10608 10614
intro 10615
mp 302 1914 1914
intro 10617
intro 10618
mp 10195 1914 10619
intro 10620
dne 10621
mp 302 10616 10622
intro 10623
mp 10196 10624 1914
mp 10228 1914 10625
intro 10626
gen 10627
mp 10198 10215 10628
intro 10629
dne 10630
gen 10631
gen 10632
gen 10633
gen 10634
mp 773 10181 10635
intro 10636
imp 756 10350
imp 4283 10638
all 10639
all 10640
imp 10641 89
all 10642
imp 10643 89
imp 337 10644
all 10645
spec 10645 5 1914
mp 2802 10647 2958
intro 10648
= 169 618
imp 10650 89
all 10651
imp 10652 89
imp 10653 10638
all 10654
all 10655
imp 10656 89
all 10657
imp 10658 89
imp 480 10659
imp 10645 10660
all 10661
= 2 17
imp 10663 89
all 10664
imp 10665 89
imp 236 708
all 10667
all 10668
imp 10669 89
all 10670
imp 10671 89
imp 10666 10672
ind 10645
= 0 244
imp 10675 89
all 10676
imp 10677 89
imp 10678 89
imp 242 10679
imp 10680 89
imp 9140 10681
imp 236 10682
all 10683
all 10684
spec 10670 0 1914
= 722 0
imp 10687 89
all 10688
imp 10689 89
imp 97 4709
imp 10690 10691
spec 5831 0 5833
spec 10692 5 10693
mp 236 10694 1914
mp 10666 10695 6545
mp 6527 6528 10696
intro 10697
dne 10698
intro 10699
intro 10700
gen 10701
gen 10702
mp 10685 10686 10703
intro 10704
intro 10705
mp 10673 10674 10706
mp 337 1914 1914
= 169 620
imp 10709 89
all 10710
imp 10711 89
imp 789 592
imp 10712 10713
all 10714
all 10715
imp 10716 89
all 10717
imp 10718 89
imp 9425 89
all 10720
imp 756 89
all 10722
imp 10723 89
= 780 244
imp 10725 89
all 10726
imp 10727 89
imp 10728 89
imp 242 10729
imp 10730 89
imp 10731 89
all 10732
imp 10733 89
all 10734
spec 393 252 1914
spec 10735 127 10736
spec 10724 5 10737
imp 9496 10424
imp 850 10739
all 10740
all 10741
imp 10742 89
all 10743
imp 10744 89
* 618 252
s 10746
= 169 10747
imp 10748 89
all 10749
imp 10750 89
* 1 10747
+ 10752 17
= 5 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
imp 10751 10758
imp 10759 89
imp 10521 10424
imp 740 10761
all 10762
all 10763
imp 10764 89
imp 10760 10765
imp 10766 89
imp 10767 89
all 10768
= 59 569
imp 10770 89
all 10771
imp 10772 89
imp 1961 10773
imp 302 10774
all 10775
* 620 569
s 10777
= 169 10778
imp 10779 89
all 10780
imp 10781 89
* 1 10778
+ 10783 17
= 5 10784
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
imp 10782 10789
imp 10790 89
= 569 782
imp 10792 89
all 10793
imp 10794 89
imp 10795 89
imp 779 10796
imp 10797 89
= 112 782
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 779 10803
imp 10804 89
imp 10798 10805
imp 1066 10806
all 10807
all 10808
imp 10809 89
imp 10791 10810
imp 10811 89
imp 10812 89
all 10813
imp 10814 89
imp 1961 10815
imp 10776 10816
imp 1266 10817
= 59 576
imp 10819 89
all 10820
imp 10821 89
imp 337 10822
imp 302 10823
all 10824
= 5 10012
imp 10826 89
all 10827
imp 10828 89
imp 10829 89
imp 10011 10830
imp 10831 89
= 576 9489
imp 10833 89
all 10834
imp 10835 89
imp 10836 89
imp 9487 10837
imp 10838 89
= 112 9489
imp 10840 89
all 10841
imp 10842 89
imp 10843 89
imp 9487 10844
imp 10845 89
imp 10839 10846
imp 568 10847
all 10848
all 10849
imp 10850 89
imp 10832 10851
imp 10852 89
imp 10853 89
all 10854
imp 10855 89
imp 4547 10856
imp 10825 10857
imp 1713 10858
all 10859
= 747 578
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
imp 575 10865
imp 10866 89
imp 10867 592
imp 568 10868
all 10869
all 10870
imp 10871 89
imp 564 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
imp 337 10877
imp 557 10878
imp 550 10879
all 10880
all 10881
spec 608 5 1914
spec 10882 112 10883
spec 10860 17 10884
spec 10818 1 10885
mp 417 10886 1914
= 8 576
imp 10888 89
all 10889
imp 10890 89
imp 10891 10773
imp 302 10892
spec 10893 1 1914
mp 302 10894 1914
= 128 569
imp 10896 89
all 10897
imp 10898 89
= 25 252
imp 10900 89
all 10901
imp 10902 89
imp 1957 108
imp 10903 10904
spec 125 1 1914
spec 124 112 10906
spec 10905 252 10907
mp 421 10908 1914
mp 10899 10909 1914
mp 4547 10895 10910
intro 10911
intro 10912
gen 10913
mp 428 10887 10914
= 1662 127
imp 10916 89
all 10917
imp 10918 89
imp 2240 108
imp 9636 10920
spec 124 569 10906
spec 10921 112 10922
* 618 576
s 10924
= 7 10925
imp 10926 89
all 10927
imp 10928 89
* 1 10925
+ 10930 5
= 747 10931
imp 10932 89
all 10933
imp 10934 89
imp 10935 89
imp 10929 10936
imp 10937 89
= 8 747
imp 10939 89
all 10940
imp 10941 89
imp 10938 10942
= 8 780
imp 10944 89
all 10945
imp 10946 89
imp 789 10947
all 10948
= 8 2086
imp 10950 89
all 10951
imp 10952 89
imp 10000 10953
all 10954
all 10955
spec 613 569 1914
spec 10956 252 10957
spec 10949 17 10958
spec 10943 1 10959
mp 9425 10960 1914
mp 10891 10923 10961
mp 10919 10962 1914
mp 421 10915 10963
imp 9519 10805
imp 2119 10965
all 10966
all 10967
imp 10968 89
all 10969
imp 10970 89
spec 10969 1 1914
= 5 252
imp 10973 89
= 722 576
imp 10975 89
all 10976
imp 10977 89
= 569 10113
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10112 10983
imp 10984 89
= 127 10113
imp 10986 89
all 10987
imp 10988 89
imp 10989 89
imp 10112 10990
imp 10991 89
imp 10985 10992
imp 10978 10993
= 252 9489
imp 10995 89
all 10996
imp 10997 89
imp 10998 89
imp 9487 10999
imp 11000 89
imp 10839 11001
imp 1205 11002
all 11003
spec 11004 5 1914
spec 10994 1 11005
mp 740 11006 1914
* 356 2086
s 11008
= 7 11009
imp 11010 89
all 11011
imp 11012 89
* 1 11009
+ 11014 5
= 1306 11015
imp 11016 89
all 11017
imp 11018 89
imp 11019 89
imp 11013 11020
imp 11021 89
imp 11022 10985
imp 10978 11023
imp 9543 10839
imp 1205 11025
all 11026
spec 11027 5 1914
spec 11024 1 11028
mp 740 11029 1914
mp 9496 11030 1914
mp 10521 11007 11031
intro 11032
= 25 569
imp 11034 89
all 11035
imp 11036 89
spec 9638 252 9639
spec 9641 252 9642
mp 850 11039 1914
mp 11037 11038 11040
mp 10974 11041 1914
mp 740 11033 11042
mp 10424 1914 11043
intro 11044
* 6 747
s 11046
= 169 11047
imp 11048 89
all 11049
imp 11050 89
* 1 11047
+ 11052 17
= 127 11053
imp 11054 89
all 11055
imp 11056 89
imp 11057 89
imp 11051 11058
imp 11059 89
subst 1500 5 252 1914 4827
* 846 780
s 11062
= 7 11063
imp 11064 89
all 11065
imp 11066 89
* 1 11063
+ 11068 5
= 2086 11069
imp 11070 89
all 11071
imp 11072 89
imp 11073 89
imp 11067 11074
imp 11075 89
* 2115 747
s 11077
= 7 11078
imp 11079 89
all 11080
imp 11081 89
* 1 11078
+ 11083 5
= 127 11084
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 11082 11089
imp 11090 89
= 619 11063
imp 11092 89
all 11093
imp 11094 89
+ 11068 127
= 2086 11096
imp 11097 89
all 11098
imp 11099 89
imp 11100 89
imp 11095 11101
imp 11102 89
* 2115 2086
s 11104
= 3732 11105
imp 11106 89
all 11107
imp 11108 89
* 1 11105
+ 11110 252
= 1306 11111
imp 11112 89
all 11113
imp 11114 89
imp 11115 89
imp 11109 11116
imp 11117 89
= 7 11105
imp 11119 89
all 11120
imp 11121 89
+ 11110 5
= 1306 11123
imp 11124 89
all 11125
imp 11126 89
imp 11127 89
imp 11122 11128
imp 11129 89
imp 11130 1924
imp 11118 11131
* 3422 1306
s 11133
= 169 11134
imp 11135 89
all 11136
imp 11137 89
* 1 11134
+ 11139 17
= 1627 11140
imp 11141 89
all 11142
imp 11143 89
imp 11144 89
imp 11138 11145
imp 11146 89
= 7 11134
imp 11148 89
all 11149
imp 11150 89
+ 11139 5
= 1627 11152
imp 11153 89
all 11154
imp 11155 89
imp 11156 89
imp 11151 11157
imp 11158 89
imp 11159 104
imp 11147 11160
all 11161
* 356 1627
s 11163
= 169 11164
imp 11165 89
all 11166
imp 11167 89
* 1 11164
+ 11169 17
= 1778 11170
imp 11171 89
all 11172
imp 11173 89
imp 11174 89
imp 11168 11175
imp 11176 89
= 7 11164
imp 11178 89
all 11179
imp 11180 89
+ 11169 5
= 1778 11182
imp 11183 89
all 11184
imp 11185 89
imp 11186 89
imp 11181 11187
imp 11188 89
imp 11189 104
imp 11177 11190
all 11191
all 11192
= 2050 519
imp 11194 89
all 11195
imp 11196 89
imp 11197 89
imp 517 11198
imp 11199 89
= 2050 674
imp 11201 89
all 11202
imp 11203 89
imp 11204 89
imp 673 11205
imp 11206 89
imp 11207 104
imp 11200 11208
all 11209
all 11210
all 11211
spec 687 780 1914
spec 11212 747 11213
spec 11193 252 11214
spec 11162 112 11215
spec 11132 1 11216
mp 11103 11217 1914
mp 11076 11218 1914
subst 11091 112 1 11219 1914
intro 11220
* 6 2086
s 11222
= 169 11223
imp 11224 89
all 11225
imp 11226 89
* 1 11223
+ 11228 17
= 1306 11229
imp 11230 89
all 11231
imp 11232 89
imp 11233 89
imp 11227 11234
imp 11235 89
subst 3060 252 5 11061 3062
subst 11236 5 252 11237 1914
mp 11076 11221 11238
subst 11060 252 5 11061 11239
mp 10424 1914 11240
intro 11241
mp 10974 11045 11242
intro 11243
dne 11244
intro 11245
intro 11246
gen 11247
gen 11248
mp 10742 10972 11249
intro 11250
intro 11251
mp 10764 1914 1914
intro 11253
intro 11254
mp 10766 1914 11255
intro 11256
dne 11257
mp 10764 11252 11258
intro 11259
mp 10760 1914 1914
intro 11261
intro 11262
mp 10766 1914 11263
intro 11264
dne 11265
mp 10760 11260 11266
intro 11267
mp 10767 11268 1914
mp 10971 1914 11269
intro 11270
gen 11271
mp 10769 10964 11272
intro 11273
dne 11274
mp 10745 1914 11275
intro 11276
gen 11277
mp 10721 10738 11278
intro 11279
dne 11280
mp 10719 1914 11281
intro 11282
gen 11283
mp 10643 10708 11284
intro 11285
dne 11286
intro 11287
= 25 168
imp 11289 89
all 11290
imp 11291 89
imp 186 108
imp 11292 11293
spec 124 193 10906
spec 11294 17 11295
spec 102 1 1914
mp 102 11296 11297
mp 480 11298 1914
mp 337 11288 11299
intro 11300
intro 11301
gen 11302
mp 10662 10707 11303
mp 10646 10649 11304
intro 11305
intro 11306
intro 11307
gen 11308
gen 11309
gen 11310
gen 11311
mp 721 10637 11312
intro 11313
+ 527 5
= 11315 252
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 673 11320
imp 11321 89
+ 527 17
= 11323 252
imp 11324 89
all 11325
imp 11326 89
imp 11327 89
imp 517 11328
imp 11329 89
= 722 10747
imp 11331 89
all 11332
imp 11333 89
* 10747 1
+ 11335 112
= 11336 569
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
imp 11334 11341
imp 11342 89
= 7 10747
imp 11344 89
all 11345
imp 11346 89
+ 11335 5
= 11348 569
imp 11349 89
all 11350
imp 11351 89
imp 11352 89
imp 11347 11353
imp 11354 89
imp 11355 1540
imp 11343 11356
* 10778 1
+ 11358 17
= 11359 576
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
imp 10782 11364
imp 11365 89
= 7 10778
imp 11367 89
all 11368
imp 11369 89
+ 11358 5
= 11371 576
imp 11372 89
all 11373
imp 11374 89
imp 11375 89
imp 11370 11376
imp 11377 89
imp 11378 104
imp 11366 11379
all 11380
= 644 747
imp 11382 89
all 11383
imp 11384 89
imp 11385 89
imp 643 11386
imp 11387 89
= 362 747
imp 11389 89
all 11390
imp 11391 89
imp 11392 89
imp 360 11393
imp 11394 89
imp 11395 104
imp 11388 11396
all 11397
all 11398
spec 663 127 1914
spec 11399 237 11400
spec 11381 5 11401
spec 11357 1 11402
+ 10752 5
= 569 11404
imp 11405 89
all 11406
imp 11407 89
imp 11408 89
imp 11347 11409
imp 11410 89
imp 11411 11355
* 571 1
+ 11413 5
= 11414 576
imp 11415 89
all 11416
imp 11417 89
imp 11418 89
imp 575 11419
imp 11420 89
imp 585 11421
all 11422
= 747 244
imp 11424 89
all 11425
imp 11426 89
imp 11427 89
imp 242 11428
imp 11429 89
= 376 747
imp 11431 89
all 11432
imp 11433 89
imp 11434 89
imp 242 11435
imp 11436 89
imp 11430 11437
all 11438
all 11439
spec 668 127 1914
spec 11440 112 11441
spec 11423 17 11442
spec 11412 5 11443
mp 526 11444 1914
mp 11330 11403 11445
spec 11412 1 11443
mp 681 11447 1914
mp 11322 11446 11448
intro 11449
intro 11450
gen 11451
gen 11452
gen 11453
gen 11454
gen 11455
mp 688 11314 11456
intro 11457
mp 242 1914 1914
intro 11459
intro 11460
mp 250 1914 11461
intro 11462
dne 11463
mp 242 1914 11464
mp 248 1914 1914
intro 11466
intro 11467
mp 250 1914 11468
intro 11469
dne 11470
spec 11325 1 1914
* 485 5
+ 11473 17
= 11474 1
subst 4120 127 244 1914 4677
= 11474 42
= 527 518
spec 66 238 1914
spec 11478 1 11479
refl 376
law 11481
subst 11477 375 243 11480 11482
subst 11475 244 127 11476 11483
mp 377 11472 11484
intro 11485
mp 11327 1914 11486
intro 11487
gen 11488
mp 247 11471 11489
intro 11490
dne 11491
mp 380 11465 11492
intro 11493
intro 11494
gen 11495
gen 11496
gen 11497
gen 11498
mp 669 11458 11499
intro 11500
imp 630 89
all 11502
+ 625 17
= 626 11504
= 2664 5874
= 127 112
imp 11506 11507
spec 4669 17 4670
spec 11508 625 11509
+ 8314 127
= 11511 1
= 569 1
* 620 1
+ 11514 112
+ 8314 112
= 11515 11516
imp 337 1540
imp 121 11518
spec 214 5 1914
spec 11519 1 11520
= 722 620
imp 11522 89
all 11523
imp 11524 89
= 619 846
imp 11526 89
all 11527
imp 11528 89
+ 1086 112
= 11530 569
+ 11514 127
= 11532 569
imp 11533 204
imp 11531 11534
imp 11529 11535
= 3732 2115
imp 11537 89
all 11538
imp 11539 89
+ 1209 127
= 11541 576
* 846 1
+ 11543 252
= 11544 576
imp 11545 204
imp 11542 11546
imp 11540 11547
all 11548
= 4630 3422
imp 11550 89
all 11551
imp 11552 89
+ 5422 252
= 11554 747
* 2115 1
+ 11556 17
= 11557 747
imp 11558 204
imp 11555 11559
imp 11553 11560
all 11561
all 11562
= 619 3461
imp 11564 89
all 11565
imp 11566 89
+ 3423 112
= 11568 780
* 3422 1
+ 11570 17
= 11571 780
imp 11572 204
imp 11569 11573
imp 11567 11574
all 11575
all 11576
all 11577
all 4598
spec 638 252 1914
spec 11579 127 11580
spec 11578 17 11581
spec 11563 112 11582
spec 11549 1 11583
spec 11536 5 11584
mp 11525 11585 1914
mp 630 11586 1914
mp 627 11587 1914
mp 108 11521 11588
= 3732 846
imp 11590 89
all 11591
imp 11592 89
= 11511 569
= 11515 569
imp 11595 337
imp 11594 11596
imp 11593 11597
= 4630 2115
imp 11599 89
all 11600
imp 11601 89
+ 1209 252
= 11603 576
+ 11543 127
= 11605 576
imp 11606 204
imp 11604 11607
imp 11602 11608
all 11609
= 4643 3422
imp 11611 89
all 11612
imp 11613 89
+ 5422 569
= 11615 747
imp 11616 11559
imp 11614 11617
all 11618
all 11619
spec 11578 112 11581
spec 11620 17 11621
spec 11610 5 11622
spec 11598 1 11623
mp 624 11624 1914
mp 627 11625 1914
mp 630 11626 1914
mp 204 11589 11627
subst 1500 5 1 11628 4827
subst 4834 1 5 11629 4836
refl 11504
law 11631
subst 11517 5 1 11630 11632
= 1 11530
refl 629
law 11635
subst 11634 629 252 1914 11636
subst 11513 629 11504 11633 11637
subst 11512 252 11504 11638 1914
mp 11505 11510 11639
mp 8190 1914 11640
intro 11641
gen 11642
mp 11503 1914 11643
intro 11644
dne 11645
mp 37 1914 11646
intro 11647
gen 11648
mp 647 1914 11649
intro 11650
dne 11651
intro 11652
mp 655 1914 1914
intro 11654
intro 11655
mp 657 1914 11656
intro 11657
dne 11658
mp 655 11653 11659
intro 11660
mp 360 1914 1914
intro 11662
intro 11663
mp 657 1914 11664
intro 11665
dne 11666
mp 360 11661 11667
intro 11668
mp 658 11669 1914
intro 11670
mp 648 1914 1914
intro 11672
intro 11673
mp 650 1914 11674
intro 11675
dne 11676
mp 648 11671 11677
intro 11678
intro 4968
intro 11680
mp 650 1914 11681
intro 11682
dne 11683
mp 643 11679 11684
intro 11685
mp 651 11686 1914
intro 11687
intro 11688
gen 11689
gen 11690
gen 11691
gen 11692
mp 664 11501 11693
intro 11694
s 11511
+ 11696 1
= 11697 11511
imp 11698 89
all 11699
imp 11700 89
spec 181 626 1914
+ 11530 1
= 11703 11511
imp 11704 89
all 11705
imp 11706 89
= 11697 11530
imp 11708 89
all 11709
imp 11710 89
+ 8658 252
s 11712
+ 11713 1
* 846 17
+ 11715 127
= 11714 11716
imp 11717 89
all 11718
imp 11719 89
+ 11716 1
= 11721 5
imp 11722 89
all 11723
imp 11724 89
= 11714 5
imp 11726 89
all 11727
imp 11728 89
imp 11725 11729
imp 11720 11730
* 2115 127
+ 11732 569
s 11733
+ 11734 1
= 11735 17
imp 11736 89
all 11737
imp 11738 89
= 11735 5
imp 11740 89
all 11741
imp 11742 89
imp 108 11743
imp 11739 11744
all 11745
s 626
spec 125 11747 1914
spec 11746 629 11748
spec 11731 626 11749
+ 8314 620
+ 11751 1
= 11752 11530
imp 11753 89
all 11754
imp 11755 89
= 11697 11751
imp 11757 89
all 11758
imp 11759 89
+ 8658 846
= 11714 11761
imp 11762 89
all 11763
imp 11764 89
+ 11761 1
= 11766 5
imp 11767 89
all 11768
imp 11769 89
imp 11770 11729
imp 11765 11771
+ 625 618
spec 11746 11773 11748
spec 11772 629 11774
+ 8314 618
+ 11776 1
= 11777 11751
imp 11778 89
all 11779
imp 11780 89
= 11697 11776
imp 11782 89
all 11783
imp 11784 89
+ 8658 620
= 11714 11786
imp 11787 89
all 11788
imp 11789 89
+ 11786 1
= 11791 5
imp 11792 89
all 11793
imp 11794 89
imp 11795 11729
imp 11790 11796
+ 625 356
spec 11746 11798 11748
spec 11797 11773 11799
= 11747 11798
= 11696 1
imp 11802 11729
spec 110 11747 1914
spec 11803 11798 11804
= 1 11776
addS 625 112
law 11807
refl 11798
law 11809
subst 11806 11798 11747 11808 11810
mp 11801 11805 11811
mp 11785 11800 11812
+ 8314 1
= 11814 8314
imp 11815 89
all 11816
imp 11817 89
+ 8658 1
= 11819 8658
imp 11820 89
all 11821
imp 11822 89
+ 8658 5
= 11791 11824
imp 11825 89
all 11826
imp 11827 89
imp 3740 11828
imp 11823 11829
+ 11732 1
= 11831 11732
imp 11832 89
all 11833
imp 11834 89
+ 11732 17
+ 11836 1
+ 11732 5
= 11837 11838
imp 11839 89
all 11840
imp 11841 89
imp 108 11842
imp 11835 11843
all 11844
+ 9813 1
= 11846 112
imp 11847 89
all 11848
imp 11849 89
+ 9813 17
+ 11851 1
= 11852 135
imp 11853 89
all 11854
imp 11855 89
imp 108 11856
imp 11850 11857
all 11858
all 11859
spec 144 625 1914
spec 11860 625 11861
spec 11845 356 11862
spec 11830 618 11863
spec 92 625 1914
mp 11818 11864 11865
mp 624 11866 1914
mp 11781 11813 11867
mp 11760 11775 11868
+ 1086 1
= 11870 11530
imp 11871 89
all 11872
imp 11873 89
= 11752 1086
imp 11875 89
all 11876
imp 11877 89
= 11766 11715
imp 11879 89
all 11880
imp 11881 89
+ 11715 1
= 11883 5
imp 11884 89
all 11885
imp 11886 89
imp 11887 11770
imp 11882 11888
+ 11732 2115
+ 11890 1
= 11891 17
imp 11892 89
all 11893
imp 11894 89
= 11891 5
imp 11896 89
all 11897
imp 11898 89
imp 108 11899
imp 11895 11900
all 11901
spec 125 11773 1914
spec 11902 628 11903
spec 11889 629 11904
* 620 168
+ 11906 1
= 11907 1086
imp 11908 89
all 11909
imp 11910 89
= 11752 11906
imp 11912 89
all 11913
imp 11914 89
* 846 356
= 11766 11916
imp 11917 89
all 11918
imp 11919 89
+ 11916 1
= 11921 5
imp 11922 89
all 11923
imp 11924 89
imp 11925 11770
imp 11920 11926
* 618 6
spec 11902 11928 11903
spec 11927 628 11929
= 11773 11928
= 11751 1
imp 11932 11770
spec 110 11773 1914
spec 11933 11928 11934
= 1 11906
mulS 618 5
law 11937
refl 11928
law 11939
subst 11936 11928 11773 11938 11940
mp 11931 11935 11941
mp 11915 11930 11942
= 11921 1209
imp 11944 89
all 11945
imp 11946 89
imp 4709 11947
imp 8657 11948
= 4643 2115
imp 11950 89
all 11951
imp 11952 89
* 2115 17
+ 11954 1
= 11955 5422
imp 11956 89
all 11957
imp 11958 89
imp 108 11959
imp 11953 11960
all 11961
= 9713 112
imp 11963 89
all 11964
imp 11965 89
* 3422 17
+ 11967 1
= 11968 148
imp 11969 89
all 11970
imp 11971 89
imp 108 11972
imp 11966 11973
all 11974
all 11975
spec 157 618 1914
spec 11976 618 11977
spec 11962 6 11978
spec 11949 1 11979
mp 8653 11980 8691
mp 186 11981 1914
mp 11911 11943 11982
mp 11878 11905 11983
= 629 629
spec 11872 17 1914
mp 11985 11986 11636
intro 11987
mp 11874 11984 11988
mp 11756 11869 11989
mp 11711 11750 11990
= 629 626
= 11530 1
imp 11993 11725
spec 110 629 1914
spec 11994 626 11995
= 1 11511
refl 626
law 11998
subst 11997 626 252 1914 11999
subst 11993 252 626 12000 1914
mp 11992 11996 12001
mp 11707 11991 12002
mp 11701 11702 12003
intro 12004
mp 186 12005 8972
intro 12006
dne 12007
intro 12008
intro 12009
intro 12010
gen 12011
gen 12012
gen 12013
gen 12014
gen 12015
gen 12016
mp 639 11695 12017
intro 12018
imp 4834 89
spec 210 1 1914
spec 209 5 12021
imp 345 337
spec 206 5 1914
spec 12023 1 12024
mp 200 12025 1914
mp 204 12022 12026
imp 1540 121
spec 110 5 1914
spec 12028 1 12029
subst 4834 1 5 1914 4836
mp 104 12030 12031
mp 108 1914 12032
intro 12033
mp 12020 12027 12034
intro 12035
gen 12036
gen 12037
mp 617 12019 12038
intro 12039
+ 5 243
= 12041 127
spec 10901 243 1914
* 5 485
+ 17 12044
= 12045 1
spec 6123 243 6124
subst 12046 244 127 11476 12047
mp 12042 12043 12048
intro 12049
mp 10903 1914 12050
intro 12051
gen 12052
mp 247 11471 12053
intro 12054
dne 12055
intro 12056
gen 12057
gen 12058
gen 12059
gen 12060
mp 614 12040 12061
intro 12062
s 4622
* 12064 1
* 10747 17
s 12066
= 12065 12067
imp 12068 89
all 12069
imp 12070 89
imp 950 12071
all 12072
imp 12073 89
all 12074
imp 204 425
imp 302 12076
all 12077
* 6 569
s 12079
* 12080 1
* 9412 17
s 12082
= 12081 12083
imp 12084 89
all 12085
imp 12086 89
imp 480 12087
all 12088
imp 12089 89
all 12090
imp 12091 89
imp 12078 12092
imp 417 12093
spec 499 17 1914
spec 12094 5 12095
mp 550 12096 1914
mp 557 12097 1914
+ 10752 112
= 5 12099
imp 12100 89
all 12101
imp 12102 89
imp 12103 89
imp 11334 12104
imp 12105 89
imp 756 10424
imp 740 12107
all 12108
all 12109
imp 12110 89
imp 12106 12111
imp 12112 89
imp 12113 89
all 12114
imp 12115 89
s 11473
* 484 252
+ 12118 17
* 12117 12119
+ 252 12120
= 12121 519
imp 12122 89
all 12123
imp 12124 89
imp 12125 89
imp 517 12126
imp 12127 89
* 10778 112
s 12129
* 10777 576
+ 12131 127
* 12130 12132
+ 576 12133
= 12134 578
imp 12135 89
all 12136
imp 12137 89
imp 12138 89
imp 575 12139
imp 12140 89
imp 585 12141
imp 568 12142
all 12143
all 12144
imp 12145 89
imp 12128 12146
imp 12147 89
s 375
* 237 127
+ 12150 5
* 12149 12151
+ 127 12152
spec 12114 12153 1914
= 25 484
imp 12155 89
all 12156
imp 12157 89
imp 121 6340
spec 175 5 1914
spec 12159 237 12160
= 128 484
imp 12162 89
all 12163
imp 12164 89
= 25 127
imp 12166 89
all 12167
imp 12168 89
imp 1957 121
imp 4539 12170
imp 108 692
imp 2900 12172
all 12173
spec 125 5 1914
spec 12174 112 12175
spec 12171 237 12176
mp 12169 12177 1914
+ 9315 1
= 12179 484
imp 12180 89
all 12181
imp 12182 89
= 128 9315
imp 12184 89
all 12185
imp 12186 89
* 51 252
= 1285 12188
imp 12189 89
all 12190
imp 12191 89
+ 12188 1
= 12193 5
imp 12194 89
all 12195
imp 12196 89
imp 12197 1957
imp 12192 12198
spec 5705 8785 5706
spec 12199 237 12200
= 112 8785
imp 1924 1957
spec 110 112 1914
spec 12203 8785 12204
= 1 9315
spec 56 112 1914
refl 8785
law 12208
subst 12206 8785 112 12207 12209
mp 12202 12205 12210
mp 12187 12201 12211
= 12193 625
imp 12213 89
all 12214
imp 12215 89
imp 1957 12216
imp 4503 12217
= 289 620
imp 12219 89
all 12220
imp 12221 89
+ 8400 1
= 12223 1086
imp 12224 89
all 12225
imp 12226 89
imp 108 12227
imp 12222 12228
all 12229
= 12223 148
imp 12231 89
all 12232
imp 12233 89
imp 108 12234
imp 550 12235
all 12236
all 12237
spec 157 51 1914
spec 12238 168 12239
spec 12230 112 12240
spec 12218 112 12241
spec 293 17 1914
mp 4499 12242 12243
mp 3821 12244 3866
mp 12183 12212 12245
mp 12165 12178 12246
mp 12158 12161 12247
mp 517 1914 12248
* 1 12151
+ 12250 127
* 12251 238
+ 12252 5
= 12153 12253
spec 12123 12251 1914
s 527
* 12256 12119
+ 252 12257
* 1 12119
+ 12259 252
* 12260 485
+ 12261 17
= 12258 12262
s 11335
* 10746 569
+ 12265 5
* 12264 12266
+ 569 12267
* 1 12266
+ 12269 569
* 12270 10747
+ 12271 5
= 12268 12272
all 12273
s 11358
* 10777 17
+ 12276 5
* 12275 12277
+ 17 12278
* 1 12277
+ 12280 17
* 12281 10778
+ 12282 5
= 12279 12283
all 12284
all 12285
spec 512 237 1914
spec 12286 127 12287
spec 12274 5 12288
spec 12263 1 12289
mp 12254 12255 12290
intro 12291
mp 12125 12249 12292
intro 12293
mp 12128 1914 12294
= 11413 12133
imp 12296 89
all 12297
imp 12298 89
* 9975 1
= 12300 5
imp 12301 89
all 12302
imp 12303 89
+ 747 5
= 12305 10012
imp 12306 89
all 12307
imp 12308 89
imp 12309 89
imp 10011 12310
imp 12311 89
imp 12304 12312
imp 10019 12313
+ 12265 112
* 12067 12315
= 169 10021
imp 12317 89
all 12318
imp 12319 89
+ 10026 17
= 780 12321
imp 12322 89
all 12323
imp 12324 89
imp 12325 89
imp 12320 12326
imp 12327 89
* 10021 1
= 12329 5
imp 12330 89
all 12331
imp 12332 89
+ 780 5
= 12334 12321
imp 12335 89
all 12336
imp 12337 89
imp 12338 89
imp 12320 12339
imp 12340 89
imp 12333 12341
imp 12328 12342
all 12343
= 169 10529
imp 12345 89
all 12346
imp 12347 89
+ 10534 17
= 2086 12349
imp 12350 89
all 12351
imp 12352 89
imp 12353 89
imp 12348 12354
imp 12355 89
* 10529 1
= 12357 5
imp 12358 89
all 12359
imp 12360 89
+ 2086 5
= 12362 12349
imp 12363 89
all 12364
imp 12365 89
imp 12366 89
imp 12348 12367
imp 12368 89
imp 12361 12369
imp 12356 12370
all 12371
all 12372
= 1306 519
imp 12374 89
all 12375
imp 12376 89
imp 12377 89
imp 517 12378
imp 12379 89
+ 1306 5
= 12381 519
imp 12382 89
all 12383
imp 12384 89
imp 12385 89
imp 517 12386
imp 12387 89
imp 531 12388
imp 12380 12389
all 12390
all 12391
all 12392
spec 545 569 1914
spec 12393 252 12394
spec 12373 5 12395
spec 12344 1 12396
spec 12314 12316 12397
mp 585 12398 1914
= 11413 12130
imp 12400 89
all 12401
imp 12402 89
* 846 576
s 12404
* 12405 127
s 12406
= 12300 12407
imp 12408 89
all 12409
imp 12410 89
* 12407 5
= 12300 12412
imp 12413 89
all 12414
imp 12415 89
imp 12411 12416
= 12329 17
imp 12418 89
all 12419
imp 12420 89
= 12329 69
imp 12422 89
all 12423
imp 12424 89
imp 12421 12425
all 12426
spec 322 12064 1914
spec 12427 12067 12428
spec 12417 12315 12429
* 6 576
s 12431
* 12432 1
= 12433 12407
imp 12434 89
all 12435
imp 12436 89
imp 1340 12437
spec 12438 5 1914
mp 568 12439 1914
mp 12403 12430 12440
mp 12299 12399 12441
intro 12442
intro 12443
gen 12444
gen 12445
mp 12145 12295 12446
intro 12447
mp 12148 12154 12448
intro 12449
mp 12116 1914 12450
intro 12451
gen 12452
mp 12075 12098 12453
intro 12454
dne 12455
intro 12456
intro 12457
intro 12458
gen 12459
gen 12460
gen 12461
gen 12462
mp 609 12063 12463
intro 12464
mp 517 1914 1914
intro 12466
intro 12467
mp 525 1914 12468
intro 12469
dne 12470
mp 517 1914 12471
mp 523 1914 1914
intro 12473
intro 12474
mp 525 1914 12475
intro 12476
dne 12477
+ 569 17
= 12479 12099
imp 12480 89
all 12481
imp 12482 89
= 11335 17
imp 12484 89
all 12485
+ 576 112
+ 10783 127
= 12487 12488
imp 12489 89
all 12490
imp 12491 89
* 8 10747
+ 12493 112
= 12479 12494
spec 12490 8 1914
* 18 10778
+ 12497 127
= 5874 12498
* 5 10747
+ 12500 112
= 1 576
refl 569
law 12503
subst 12502 569 12501 1914 12504
* 17 10778
+ 12506 127
+ 12507 1
= 12508 12498
* 10778 5
= 1 12510
refl 11335
law 12512
subst 12511 11335 17 1914 12513
subst 1481 17 11335 12514 4876
+ 12507 12510
= 12516 1
* 127 252
* 1 12518
* 5 12518
+ 253 112
+ 12520 12521
+ 5 12522
+ 4734 12523
+ 12519 12524
+ 1 12525
= 1 12498
= 12498 1
+ 12520 253
+ 5 12529
+ 4734 12530
+ 12519 12531
+ 1 12532
+ 12533 112
* 252 569
* 5 12535
* 17 12535
+ 12537 8191
+ 17 12538
+ 992 12539
+ 12536 12540
+ 5 12541
+ 12542 127
= 12543 1
+ 12532 112
+ 1 12545
+ 12541 127
+ 5 12547
= 12548 8
= 12547 1
+ 12531 112
+ 12519 12551
+ 12540 127
+ 12536 12553
+ 12536 1
= 12554 12555
= 12553 1
+ 12530 112
+ 4734 12558
+ 12539 127
+ 992 12560
+ 992 1
= 12561 12562
= 12560 1
+ 12529 112
+ 5 12565
+ 12538 127
+ 17 12567
= 12568 25
+ 12538 1
+ 8191 1
+ 12537 12571
= 12570 12572
* 569 576
* 112 12574
+ 12575 5
+ 12576 1
+ 12575 8
= 12577 12578
all 12579
spec 23 12520 1914
spec 12580 253 12581
spec 12573 112 12582
refl 12566
law 12584
subst 12569 12565 12522 12583 12585
+ 12539 1
+ 17 12570
= 12587 12588
+ 112 8
= 159 12590
all 12591
spec 23 5 1914
spec 12592 12529 12593
spec 12589 112 12594
subst 12564 12566 12523 12586 12595
refl 12559
law 12597
subst 12563 12558 12523 12596 12598
+ 12540 1
+ 992 12587
= 12600 12601
* 17 576
+ 12603 5
+ 12604 1
+ 12603 8
= 12605 12606
all 12607
spec 23 4734 1914
spec 12608 12530 12609
spec 12602 112 12610
subst 12557 12559 12524 12599 12611
refl 12552
law 12613
subst 12556 12551 12524 12612 12614
+ 12541 1
+ 12536 12600
= 12616 12617
* 17 12574
+ 12619 5
+ 12620 1
+ 12619 8
= 12621 12622
all 12623
spec 23 12519 1914
spec 12624 12531 12625
spec 12618 112 12626
subst 12550 12552 12525 12615 12627
refl 12546
law 12629
subst 12549 12545 12525 12628 12630
+ 12542 1
+ 5 12616
= 12632 12633
spec 23 1 1914
spec 22 12532 12635
spec 12634 112 12636
subst 12544 12546 12526 12631 12637
= 12498 2664
= 12497 1
+ 12518 252
+ 51 12641
* 13 12642
+ 5 17
+ 12535 569
+ 51 12645
* 12644 12646
= 12647 1
+ 12519 4734
+ 1 12649
+ 12650 12530
+ 12536 992
+ 5 12652
+ 12653 12539
= 12654 1
+ 12649 12530
+ 1 12656
+ 12652 12539
+ 5 12658
= 12659 8
+ 12652 1
+ 12536 12562
= 12661 12662
spec 12624 4734 12625
spec 12663 12530 12664
refl 12657
law 12666
subst 12660 12656 12532 12665 12667
+ 12653 1
+ 5 12661
= 12669 12670
spec 22 12649 12635
spec 12671 12530 12672
subst 12655 12657 12533 12668 12673
* 1 12642
* 5 12642
+ 12675 12676
* 5 12646
* 17 12646
+ 12678 12679
= 12680 1
+ 12650 12676
+ 12653 12679
= 12683 12669
= 12679 1
* 5 51
* 5 12641
+ 12686 12687
* 17 12645
+ 5890 12689
= 12690 1
+ 5 12687
+ 17 12689
= 12693 25
+ 12535 1
* 17 12695
+ 12537 70
= 12696 12697
* 112 8
+ 148 311
= 12699 12700
all 12701
spec 74 5 1914
spec 12702 12518 12703
spec 12698 252 12704
refl 12692
law 12706
subst 12694 12687 12529 12705 12707
+ 1 12689
= 12690 12709
refl 12688
law 12711
subst 12710 12686 5 7404 12712
subst 12691 12692 12530 12708 12713
= 5883 5891
spec 12702 51 12703
spec 12715 12641 12716
subst 12685 12688 12530 12714 12717
refl 12682
law 12719
subst 12684 12676 12530 12718 12720
+ 1 12679
= 12680 12722
= 12678 1
* 1 12641
+ 52 12725
* 5 12645
+ 12686 12727
= 12728 1
+ 1 12725
+ 5 12727
= 12731 8
* 5 12695
+ 12536 59
= 12733 12734
spec 74 1 1914
spec 73 12518 12736
spec 12735 252 12737
refl 12730
law 12739
subst 12732 12725 12649 12738 12740
+ 1 12727
= 12728 12742
spec 53 1 1914
refl 12726
law 12745
subst 12743 52 1 12744 12746
subst 12729 12730 12650 12741 12747
* 5 289
+ 12686 59
= 12749 12750
spec 73 51 12736
spec 12751 12641 12752
subst 12724 12726 12650 12748 12753
refl 12677
law 12755
subst 12723 12675 12650 12754 12756
subst 12681 12682 12651 12721 12757
* 12644 1
+ 59 70
= 12759 12760
spec 80 1 1914
spec 79 5 12762
spec 12761 12642 12763
subst 12648 12677 12651 12758 12764
subst 12648 12651 12533 12674 12765
* 13 10747
* 12644 10778
= 12768 12759
= 10778 1
+ 12641 51
+ 12645 51
= 12772 1
+ 51 252
+ 12518 12774
+ 12535 289
+ 51 12695
= 12776 12777
+ 12574 8
+ 12574 1
+ 5 12780
= 12779 12781
all 12782
spec 34 12518 1914
spec 12783 51 12784
spec 12778 252 12785
+ 12518 3385
+ 569 51
+ 12535 12788
= 12789 12695
+ 1 569
= 1341 12791
spec 15 252 1914
spec 12792 51 12793
refl 12787
law 12795
subst 12790 3385 12774 12794 12796
+ 12645 1
+ 12535 1341
= 12798 12799
+ 12574 5
+ 12801 1
= 12802 12779
all 12803
spec 23 12518 1914
spec 12804 252 12805
spec 12800 51 12806
subst 12773 12787 12775 12797 12807
subst 12773 12775 12642 12786 12808
s 12641
= 1 12772
+ 12641 0
s 12812
+ 12645 0
s 12814
= 12815 193
add0 12641
law 12817
refl 12813
law 12819
subst 12816 12812 12641 12818 12820
addS 12641 0
law 12822
subst 12773 12813 12810 12821 12823
refl 12771
law 12825
subst 12811 12771 12810 12824 12826
= 10778 193
= 10777 1
* 3343 252
* 12774 569
= 12831 1
+ 252 12518
spec 12792 12518 12793
+ 12188 12518
* 51 569
+ 12836 12535
+ 1 12535
= 12837 12838
spec 56 252 1914
refl 12835
law 12841
subst 12839 12188 252 12840 12842
* 12774 1
+ 55 3911
= 12844 12845
* 3878 1
+ 55 59
= 12847 12848
all 12849
spec 80 51 1914
spec 12850 127 12851
spec 12846 252 12852
subst 12832 12835 12833 12843 12853
subst 12832 12833 12641 12834 12854
= 10777 2162
refl 10746
law 12857
subst 12856 618 3343 3402 12858
subst 12829 12830 12641 12855 12859
refl 10747
law 12861
subst 12828 10746 12641 12860 12862
subst 12770 12810 12771 12827 12863
subst 12770 12771 12642 12809 12864
refl 12767
law 12866
subst 12769 10747 12642 12865 12867
= 12497 10783
spec 6123 1 6124
refl 12493
law 12871
subst 12869 8 13 12870 12872
subst 12640 12767 12643 12868 12873
subst 12640 12643 12533 12766 12874
refl 12494
law 12876
subst 12639 12493 12533 12875 12877
subst 12528 12534 12526 12638 12878
subst 12527 12494 12526 12879 12877
+ 12523 12650
+ 8191 127
+ 12537 12882
+ 17 12883
+ 12884 12653
= 12885 1
+ 4734 12522
+ 12519 12887
+ 1 12888
+ 5 12889
+ 992 12883
+ 12536 12891
+ 5 12892
+ 17 12893
= 12894 1
+ 5 12888
+ 1 12896
+ 17 12892
+ 5 12898
= 12899 8
= 12898 1
+ 5 12887
+ 12519 12902
+ 17 12891
+ 12536 12904
= 12905 12555
+ 17 12562
+ 992 25
= 12907 12908
+ 5 113
= 12590 12910
all 12911
spec 34 5 1914
spec 12912 4734 12913
spec 12909 12522 12914
refl 12903
law 12916
subst 12906 12902 12524 12915 12917
+ 17 12555
+ 12536 25
= 12919 12920
spec 12912 12519 12913
spec 12921 12887 12922
subst 12901 12903 12525 12918 12923
refl 12897
law 12925
subst 12900 12896 12525 12924 12926
spec 12912 1 12913
spec 32 12888 12928
subst 12895 12897 12526 12927 12929
+ 12522 12650
+ 5 12931
+ 12883 12653
+ 17 12933
= 12934 25
= 12933 1
+ 4734 12521
+ 12519 12937
+ 1 12938
+ 12520 12939
+ 992 12882
+ 12536 12941
+ 5 12942
+ 12537 12943
= 12944 1
+ 12520 12938
+ 1 12946
+ 12537 12942
+ 5 12948
= 12949 8
= 12948 1
+ 12520 12937
+ 12519 12952
+ 12537 12941
+ 12536 12954
= 12955 12555
+ 12537 12562
+ 12537 1
+ 992 12958
= 12957 12959
+ 12575 1
+ 5 12961
= 12578 12962
all 12963
spec 34 12520 1914
spec 12964 4734 12965
spec 12960 12521 12966
refl 12953
law 12968
subst 12956 12952 12887 12967 12969
+ 12537 12555
+ 12536 12958
= 12971 12972
spec 12964 12519 12965
spec 12973 12937 12974
subst 12951 12953 12888 12970 12975
refl 12947
law 12977
subst 12950 12946 12888 12976 12978
+ 12537 8
+ 5 12958
= 12980 12981
spec 12964 1 12965
spec 12982 12938 12983
subst 12945 12947 12889 12979 12984
+ 12521 12650
+ 12520 12986
+ 12882 12653
+ 12537 12988
= 12989 12958
= 12988 1
+ 4734 112
+ 12519 12992
+ 1 12993
+ 253 12994
+ 992 127
+ 12536 12996
+ 5 12997
+ 8191 12998
= 12999 1
+ 253 12993
+ 1 13001
+ 8191 12997
+ 5 13003
= 13004 8
= 13003 1
+ 253 12992
+ 12519 13007
+ 8191 12996
+ 12536 13009
= 13010 12555
+ 8191 12562
+ 992 12571
= 13012 13013
+ 9027 8
+ 9027 1
+ 5 13016
= 13015 13017
all 13018
spec 34 253 1914
spec 13019 4734 13020
spec 13014 112 13021
refl 13008
law 13023
subst 13011 13007 12937 13022 13024
+ 8191 12555
+ 12536 12571
= 13026 13027
spec 13019 12519 13020
spec 13028 12992 13029
subst 13006 13008 12938 13025 13030
refl 13002
law 13032
subst 13005 13001 12938 13031 13033
+ 8191 8
+ 5 12571
= 13035 13036
spec 13019 1 13020
spec 13037 12993 13038
subst 13000 13002 12939 13034 13039
+ 112 12650
+ 253 13041
+ 127 12653
+ 8191 13043
= 13044 12571
= 13043 1
+ 112 12649
+ 1 13047
+ 127 12652
+ 5 13049
= 13050 8
= 13049 1
+ 112 4734
+ 12519 13053
+ 127 992
+ 12536 13055
= 13056 12555
spec 2665 4734 2666
refl 13054
law 13059
subst 13057 13053 12992 13058 13060
+ 127 12555
+ 12536 128
= 13062 13063
+ 252 8
+ 5 1285
= 13065 13066
all 13067
spec 34 112 1914
spec 13068 12519 13069
spec 13064 4734 13070
subst 13052 13054 12993 13061 13071
refl 13048
law 13073
subst 13051 13047 12993 13072 13074
spec 13068 1 13069
spec 7711 12649 13076
subst 13046 13048 12994 13075 13077
refl 13042
law 13079
subst 13045 13041 12994 13078 13080
+ 12882 1
+ 8191 128
= 13082 13083
+ 9027 5
+ 13085 1
= 13086 13015
all 13087
spec 23 253 1914
spec 13088 112 13089
spec 13084 12650 13090
subst 12991 13042 12995 13081 13091
subst 12991 12995 12939 13040 13092
refl 12987
law 13094
subst 12990 12986 12939 13093 13095
+ 12883 1
+ 12537 13082
= 13097 13098
spec 12580 12521 12581
spec 13099 12650 13100
subst 12936 12987 12940 13096 13101
subst 12936 12940 12889 12985 13102
refl 12932
law 13104
subst 12935 12931 12889 13103 13105
+ 12884 1
+ 17 13097
= 13107 13108
spec 12592 12522 12593
spec 13109 12650 13110
subst 12886 12932 12890 13106 13111
subst 12886 12890 12526 12930 13112
+ 12523 11335
+ 12884 12510
= 13115 13107
= 12510 1
* 12642 1
* 12646 5
= 13119 1
* 12641 1
+ 55 13121
* 12645 5
+ 218 13123
= 13124 1
+ 1 13121
+ 5 13123
= 13127 8
= 13123 1
* 12518 1
+ 13130 3911
* 12535 5
+ 13132 3978
= 13133 1
+ 12519 3911
+ 12536 3978
= 13136 12555
spec 66 252 1914
spec 2963 1 13138
refl 13135
law 13140
subst 13137 3911 4734 13139 13141
+ 1 3978
= 13133 13143
= 13132 1
* 127 4734
* 252 992
= 13147 1
* 3892 252
* 253 1
* 5 3911
= 13150 13151
spec 85 127 7598
spec 13152 252 13153
* 3891 252
* 3910 569
= 13156 2162
= 3911 4734
spec 66 127 1914
spec 13158 1 13159
refl 13155
law 13161
subst 13157 3891 3892 13160 13162
= 1 13156
* 3978 1
* 569 59
= 13165 13166
all 13167
spec 86 127 1914
spec 13168 1 13169
spec 7611 252 13170
subst 13164 13155 13146 13171 13162
subst 13148 13155 13149 13163 13172
subst 13148 13149 12519 13154 13173
* 127 3911
* 252 3978
= 13176 3911
refl 13175
law 13178
subst 13177 3911 4734 13139 13179
* 12535 1
* 252 2749
= 13181 13182
spec 13168 252 13169
spec 13183 1 13184
subst 13145 13175 13146 13180 13185
subst 13145 13146 12519 13174 13186
refl 13131
law 13188
subst 13144 13130 12519 13187 13189
subst 13134 13135 12649 13142 13190
* 12645 1
+ 13181 2749
= 13192 13193
* 12801 1
* 12574 1
+ 13196 59
= 13195 13197
all 13198
spec 80 12518 1914
spec 13199 252 13200
spec 13194 1 13201
subst 13129 13131 12649 13191 13202
refl 13126
law 13204
subst 13128 13121 12649 13203 13205
+ 1 13123
= 13124 13207
spec 56 1 1914
refl 13122
law 13210
subst 13208 55 1 13209 13211
subst 13125 13126 12650 13206 13212
* 12646 1
+ 55 13192
= 13214 13215
spec 12850 12641 12851
spec 13216 1 13217
subst 13120 13122 12650 13213 13218
= 12510 64
subst 13220 10747 12642 12865 12513
subst 13117 13118 12650 13219 13221
refl 13114
law 13223
subst 13116 11335 12650 13222 13224
+ 1 12510
= 12516 13226
= 12507 1
= 12507 2664
= 12506 1
= 12506 70
refl 12500
law 13232
subst 13231 10747 12642 12865 13233
subst 13230 12676 12530 12718 13234
refl 12501
law 13236
subst 13229 12500 12530 13235 13237
subst 13228 12558 12523 12596 13238
+ 12501 11335
refl 13240
law 13241
subst 13227 12501 12523 13239 13242
subst 12517 13114 12881 13225 13243
subst 12517 12881 12526 13113 13244
subst 12517 12526 12494 12880 13245
subst 12509 11335 17 12515 13246
subst 12499 12501 569 12505 13247
mp 12495 12496 13248
intro 13249
mp 12492 1914 13250
intro 13251
gen 13252
mp 12486 1914 13253
intro 13254
dne 13255
mp 12483 1914 13256
intro 13257
gen 13258
mp 522 12478 13259
intro 13260
dne 13261
mp 536 12472 13262
intro 13263
intro 13264
intro 13265
gen 13266
gen 13267
gen 13268
gen 13269
gen 13270
mp 546 12465 13271
intro 13272
* 723 1524
+ 112 13274
= 13275 1
* 5 112
* 1 13277
* 1 6003
* 112 112
* 17 13280
* 1 13281
+ 17 6003
+ 5 13283
+ 13282 13284
+ 13279 13285
+ 13278 13286
+ 64 13287
* 5 1524
+ 13289 112
* 13290 618
+ 13291 17
= 1 13292
= 13292 1
+ 13282 13283
+ 13279 13295
+ 13278 13296
+ 64 13297
+ 13298 5
* 5 9166
* 112 127
* 5 13301
* 127 127
* 112 13303
* 5 13304
+ 112 13301
+ 13305 13306
+ 13302 13307
+ 13300 13308
+ 5993 13309
+ 13310 17
= 13311 1
+ 13297 5
+ 64 13313
+ 13309 17
+ 5993 13315
= 13316 6002
= 13315 1
+ 13296 5
+ 13278 13319
+ 13308 17
+ 13300 13321
+ 13300 1
= 13322 13323
= 13321 1
+ 13295 5
+ 13279 13326
+ 13307 17
+ 13302 13328
+ 13302 1
= 13329 13330
= 13328 1
+ 13283 5
+ 13282 13333
+ 13306 17
+ 13305 13335
+ 13305 1
= 13336 13337
= 13335 1
+ 5 6003
+ 17 13340
+ 112 25
+ 17 113
= 13342 13343
spec 7712 5 7713
spec 13344 6003 13345
+ 6003 5
+ 17 13347
+ 13301 17
+ 112 13349
= 13350 113
+ 13301 1
+ 1 13301
= 13352 13353
spec 15 6003 1914
spec 13354 5 13355
refl 13348
law 13357
subst 13351 13347 13340 13356 13358
+ 13306 1
+ 112 13352
= 13360 13361
spec 7727 6003 7728
spec 13362 5 13363
subst 13339 13348 13341 13359 13364
subst 13339 13341 13284 13346 13365
refl 13334
law 13367
subst 13338 13333 13284 13366 13368
+ 13307 1
+ 13305 13360
= 13370 13371
* 252 252
* 127 13373
* 17 13374
+ 13375 5
+ 13376 1
+ 13375 8
= 13377 13378
all 13379
spec 23 13282 1914
spec 13380 13283 13381
spec 13372 5 13382
subst 13332 13334 13285 13369 13383
refl 13327
law 13385
subst 13331 13326 13285 13384 13386
+ 13308 1
+ 13302 13370
= 13388 13389
* 17 12518
+ 13391 5
+ 13392 1
+ 13391 8
= 13393 13394
all 13395
spec 23 13279 1914
spec 13396 13295 13397
spec 13390 5 13398
subst 13325 13327 13286 13387 13399
refl 13320
law 13401
subst 13324 13319 13286 13400 13402
+ 13309 1
+ 13300 13388
= 13404 13405
* 17 854
+ 13407 5
+ 13408 1
+ 13407 8
= 13409 13410
all 13411
spec 23 13278 1914
spec 13412 13296 13413
spec 13406 5 13414
subst 13318 13320 13287 13403 13415
refl 13314
law 13417
subst 13317 13313 13287 13416 13418
+ 13310 1
+ 5993 13404
= 13420 13421
+ 13347 1
+ 6003 8
= 13423 13424
all 13425
spec 23 64 1914
spec 13426 13297 13427
spec 13422 5 13428
subst 13312 13314 13288 13419 13429
= 13292 42
= 13291 1
+ 13279 17
+ 64 13433
* 13434 2622
+ 13302 112
+ 5993 13436
* 13437 3343
= 13438 1
+ 64 13278
+ 13440 13296
+ 5993 13300
+ 13442 1
+ 5993 13323
= 13443 13444
spec 13426 13278 13427
spec 13445 13296 13446
* 64 2622
* 13433 2622
+ 13448 13449
* 5993 3343
* 13436 3343
+ 13451 13452
= 13453 1
+ 13440 13449
+ 13442 13452
= 13456 13443
= 13452 1
+ 13279 13282
+ 13459 13283
+ 13302 13305
+ 13461 1
+ 13302 13337
= 13462 13463
spec 13396 13282 13397
spec 13464 13283 13465
* 13279 2622
* 17 2622
+ 13467 13468
* 13302 3343
* 112 3343
+ 13470 13471
= 13472 1
+ 13459 13468
+ 13461 13471
= 13475 13462
= 13471 1
+ 5890 6003
+ 3883 13301
= 13479 13353
refl 13478
law 13481
subst 13480 5890 17 5902 13482
spec 5907 112 5913
subst 13477 13478 13283 13483 13484
refl 13474
law 13486
subst 13476 13468 13283 13485 13487
+ 1 13471
= 13472 13489
= 13470 1
* 13279 51
* 13279 112
+ 13492 13493
* 13302 51
* 13302 127
+ 13495 13496
= 13497 1
+ 13279 13493
+ 13302 13496
= 13500 13330
= 13496 1
* 6003 112
* 1 13503
* 13301 127
* 5 13505
= 13506 59
* 13301 1
* 112 3891
= 13508 13509
all 7608
spec 86 17 1914
spec 13511 112 13512
spec 13510 112 13513
refl 13504
law 13515
subst 13507 13503 13281 13514 13516
* 13302 1
* 5 13508
= 13518 13519
spec 85 6003 7598
spec 13520 112 13521
subst 13502 13504 13282 13517 13522
refl 13499
law 13524
subst 13501 13493 13282 13523 13525
+ 1 13496
= 13497 13527
spec 53 13279 1914
refl 13494
law 13530
subst 13528 13492 13279 13529 13531
subst 13498 13499 13459 13526 13532
* 13302 289
+ 13495 13518
= 13534 13535
* 13391 8
* 13391 5
* 13391 1
+ 13538 13539
= 13537 13540
all 13541
spec 74 13279 1914
spec 13542 51 13543
spec 13536 112 13544
subst 13491 13494 13459 13533 13545
refl 13469
law 13547
subst 13490 13467 13459 13546 13548
subst 13473 13474 13460 13488 13549
* 13436 1
+ 13518 311
= 13551 13552
* 13392 1
+ 13539 59
= 13554 13555
all 13556
spec 80 13279 1914
spec 13557 17 13558
spec 13553 2622 13559
subst 13458 13469 13460 13550 13560
subst 13458 13460 13296 13466 13561
refl 13455
law 13563
subst 13457 13449 13296 13562 13564
+ 1 13452
= 13453 13566
= 13451 1
* 64 51
* 64 112
+ 13569 13570
* 5993 51
* 5993 127
+ 13572 13573
= 13574 1
+ 64 13570
+ 5993 13573
= 13577 6002
* 5993 1
* 5 70
= 13579 13580
spec 85 5 7598
spec 13581 112 13582
refl 13576
law 13584
subst 13578 13570 13278 13583 13585
+ 1 13573
= 13574 13587
spec 53 64 1914
refl 13571
law 13590
subst 13588 13569 64 13589 13591
subst 13575 13576 13440 13586 13592
* 5993 289
+ 13572 13579
= 13594 13595
* 6003 8
* 6003 5
* 6003 1
+ 13598 13599
= 13597 13600
all 13601
spec 74 64 1914
spec 13602 51 13603
spec 13596 112 13604
subst 13568 13571 13440 13593 13605
refl 13450
law 13607
subst 13567 13448 13440 13606 13608
subst 13454 13455 13441 13565 13609
* 13437 1
+ 13579 13551
= 13611 13612
* 13347 1
+ 13599 59
= 13614 13615
all 13616
spec 80 64 1914
spec 13617 13433 13618
spec 13613 2622 13619
subst 13439 13450 13441 13610 13620
subst 13439 13441 13298 13447 13621
* 13434 356
* 13437 618
= 13624 13611
refl 13623
law 13626
subst 13625 356 2622 2687 13627
* 1 618
= 13291 13629
= 13290 1
+ 64 13279
+ 13632 17
+ 5993 13302
+ 13634 1
+ 5993 13330
= 13635 13636
spec 13426 13279 13427
spec 13637 17 13638
= 13290 5874
= 13289 1
* 1 13340
* 5 25
+ 5993 59
= 13643 13644
spec 73 5 12736
spec 13645 6003 13646
= 13289 59
= 1524 1
= 1524 42
spec 3893 17 3894
refl 502
law 13652
subst 13650 406 6003 13651 13653
subst 13649 13347 13340 13356 13654
refl 505
law 13656
subst 13648 502 13340 13655 13657
subst 13641 13642 13632 13647 13658
refl 506
law 13660
subst 13640 505 13632 13659 13661
subst 13631 13633 13434 13639 13662
refl 507
law 13664
subst 13630 506 13434 13663 13665
subst 13432 13623 13435 13628 13666
subst 13432 13435 13298 13622 13667
refl 508
law 13669
subst 13431 507 13298 13668 13670
subst 13294 13299 13288 13430 13671
subst 13293 508 13288 13672 13670
+ 13282 13340
+ 13279 13674
+ 13278 13675
+ 64 13676
+ 17 13677
+ 17 13301
+ 13305 13679
+ 13302 13680
+ 13300 13681
+ 5993 13682
+ 112 13683
= 13684 1
+ 17 13676
+ 64 13686
+ 112 13682
+ 5993 13688
= 13689 6002
= 13688 1
+ 17 13675
+ 13278 13692
+ 112 13681
+ 13300 13694
= 13695 13323
= 13694 1
+ 17 13674
+ 13279 13698
+ 112 13680
+ 13302 13700
= 13701 13330
= 13700 1
+ 13282 13341
+ 112 13679
+ 13305 13705
= 13706 13337
refl 13704
law 13708
subst 13707 13341 13284 13346 13709
+ 112 13337
+ 13305 113
= 13711 13712
spec 7712 13282 7713
spec 13713 13340 13714
subst 13703 13704 13285 13710 13715
refl 13699
law 13717
subst 13702 13698 13285 13716 13718
+ 112 13330
+ 13302 113
= 13720 13721
spec 7712 13279 7713
spec 13722 13674 13723
subst 13697 13699 13286 13719 13724
refl 13693
law 13726
subst 13696 13692 13286 13725 13727
+ 112 13323
+ 13300 113
= 13729 13730
spec 7712 13278 7713
spec 13731 13675 13732
subst 13691 13693 13287 13728 13733
refl 13687
law 13735
subst 13690 13686 13287 13734 13736
+ 112 6002
+ 5993 113
= 13738 13739
spec 7712 64 7713
spec 13740 13676 13741
subst 13685 13687 13288 13737 13742
= 13275 113
= 13274 1
+ 1 1113
+ 51 13746
* 13747 13340
+ 5 7594
+ 51 13749
* 13750 13679
= 13751 1
+ 13278 13459
+ 64 13753
+ 13340 13754
+ 13300 13461
+ 5993 13756
+ 13679 13757
= 13758 1
+ 13282 6003
+ 13279 13760
+ 13278 13761
+ 64 13762
+ 5 13763
+ 13305 13301
+ 13302 13765
+ 13300 13766
+ 5993 13767
+ 17 13768
= 13769 1
+ 5 13762
+ 64 13771
+ 17 13767
+ 5993 13773
= 13774 6002
= 13773 1
+ 5 13761
+ 13278 13777
+ 17 13766
+ 13300 13779
= 13780 13323
= 13779 1
+ 5 13760
+ 13279 13783
+ 17 13765
+ 13302 13785
= 13786 13330
+ 17 13337
+ 13305 25
= 13788 13789
spec 12912 13282 12913
spec 13790 6003 13791
refl 13784
law 13793
subst 13787 13783 13674 13792 13794
+ 17 13330
+ 13302 25
= 13796 13797
spec 12912 13279 12913
spec 13798 13760 13799
subst 13782 13784 13675 13795 13800
refl 13778
law 13802
subst 13781 13777 13675 13801 13803
+ 17 13323
+ 13300 25
= 13805 13806
spec 12912 13278 12913
spec 13807 13761 13808
subst 13776 13778 13676 13804 13809
refl 13772
law 13811
subst 13775 13771 13676 13810 13812
+ 17 6002
+ 5993 25
= 13814 13815
spec 12912 64 12913
spec 13816 13762 13817
subst 13770 13772 13677 13813 13818
+ 6003 13754
+ 5 13820
+ 13301 13757
+ 17 13822
= 13823 25
= 13822 1
+ 6003 13753
+ 64 13826
+ 13301 13756
+ 5993 13828
= 13829 6002
= 13828 1
+ 6003 13459
+ 13278 13832
+ 13301 13461
+ 13300 13834
= 13835 13323
= 13834 1
+ 6003 13282
+ 13279 13838
+ 13301 13305
+ 13302 13840
= 13841 13330
spec 13354 13282 13355
refl 13839
law 13844
subst 13842 13838 13760 13843 13845
+ 13301 13330
+ 13302 13352
= 13847 13848
+ 12518 8
+ 12518 1
+ 5 13851
= 13850 13852
all 13853
spec 34 6003 1914
spec 13854 13279 13855
spec 13849 13282 13856
subst 13837 13839 13761 13846 13857
refl 13833
law 13859
subst 13836 13832 13761 13858 13860
+ 13301 13323
+ 13300 13352
= 13862 13863
spec 13854 13278 13855
spec 13864 13459 13865
subst 13831 13833 13762 13861 13866
refl 13827
law 13868
subst 13830 13826 13762 13867 13869
+ 13301 6002
+ 5993 13352
= 13871 13872
spec 13854 64 13855
spec 13873 13753 13874
subst 13825 13827 13763 13870 13875
refl 13821
law 13877
subst 13824 13820 13763 13876 13878
+ 13679 1
+ 17 13352
= 13880 13881
spec 12592 6003 12593
spec 13882 13754 13883
subst 13759 13821 13764 13879 13884
subst 13759 13764 13677 13819 13885
* 51 13340
* 13746 13340
+ 13887 13888
* 51 13679
* 13749 13679
+ 13890 13891
= 13892 1
+ 13340 13888
+ 13679 13891
= 13895 13880
= 13891 1
+ 13278 13282
+ 13632 13898
+ 13300 13305
+ 13634 13900
= 13901 1
+ 13279 13898
+ 64 13903
+ 13302 13900
+ 5993 13905
= 13906 6002
+ 13302 13323
+ 13300 13330
= 13908 13909
+ 13391 1
+ 5 13911
= 13394 13912
all 13913
spec 34 13279 1914
spec 13914 13278 13915
spec 13910 13282 13916
refl 13904
law 13918
subst 13907 13903 13753 13917 13919
spec 13637 13898 13638
subst 13902 13904 13754 13920 13921
* 1113 13340
+ 13642 13923
* 5 13679
* 7594 13679
+ 13925 13926
= 13927 1
+ 13632 13923
+ 13634 13926
= 13930 13635
= 13926 1
* 1113 5
* 1113 6003
+ 13933 13934
* 7594 17
* 7594 13301
+ 13936 13937
= 13938 1
+ 13278 13934
+ 13300 13937
= 13941 13323
= 13937 1
* 112 6003
* 1 13944
* 127 13301
* 5 13946
= 13947 59
= 13946 1
* 406 112
* 1523 127
= 13951 3892
refl 13950
law 13953
subst 13952 406 6003 13651 13954
= 1 13951
* 1523 1
* 127 311
= 13957 13958
spec 7612 17 7613
spec 13959 112 13960
subst 13956 13950 13944 13961 13954
subst 13949 13950 13503 13955 13962
subst 13949 13503 13281 13514 13963
refl 13945
law 13965
subst 13948 13944 13281 13964 13966
spec 7597 6003 7599
subst 13943 13945 13282 13967 13968
refl 13940
law 13970
subst 13942 13934 13282 13969 13971
+ 1 13937
= 13938 13973
= 13936 1
* 1 148
* 5 146
= 13977 59
spec 3893 5 3894
refl 13976
law 13980
subst 13978 148 13277 13979 13981
spec 7597 5 7599
subst 13975 13976 13278 13982 13983
refl 13935
law 13985
subst 13974 13933 13278 13984 13986
subst 13939 13940 13898 13972 13987
* 7594 25
+ 13936 7595
= 13989 13990
* 17 252
* 13992 8
* 13992 5
* 13992 1
+ 13994 13995
= 13993 13996
all 13997
spec 74 1113 1914
spec 13998 5 13999
spec 13991 6003 14000
subst 13932 13935 13898 13988 14001
refl 13929
law 14003
subst 13931 13923 13898 14002 14004
+ 1 13926
= 13927 14006
refl 13924
law 14008
subst 14007 13642 13632 13647 14009
subst 13928 13929 13899 14005 14010
* 13749 1
+ 59 7595
= 14012 14013
spec 79 1113 12762
spec 14014 13340 14015
subst 13897 13924 13899 14011 14016
subst 13897 13899 13754 13922 14017
refl 13894
law 14019
subst 13896 13888 13754 14018 14020
+ 1 13891
= 13892 14022
= 13890 1
* 51 6003
+ 218 14025
* 51 13301
+ 8400 14027
= 14028 1
+ 5 14025
+ 17 14027
= 14031 25
spec 56 6003 1914
refl 14030
law 14034
subst 14032 14025 6003 14033 14035
+ 1 14027
= 14028 14037
spec 56 5 1914
refl 14026
law 14040
subst 14038 218 5 14039 14041
subst 14029 14030 13340 14036 14042
* 51 25
+ 8400 55
= 14044 14045
* 51 8
+ 218 55
= 14047 14048
all 14049
spec 74 51 1914
spec 14050 5 14051
spec 14046 6003 14052
subst 14024 14026 13340 14043 14053
refl 13889
law 14055
subst 14023 13887 13340 14054 14056
subst 13893 13894 13755 14021 14057
* 13750 1
+ 55 14012
= 14059 14060
spec 12850 13746 12851
spec 14061 13340 14062
subst 13752 13889 13755 14058 14063
subst 13752 13755 13677 13886 14064
* 13747 502
* 13750 1524
= 14067 14059
refl 14066
law 14069
subst 14068 502 13340 13655 14070
* 1 1524
= 13274 14072
= 723 1
+ 13746 51
+ 13749 51
= 14076 1
+ 51 1113
+ 1 14078
+ 5 289
+ 51 8
= 14080 14081
spec 34 1 1914
spec 33 51 14083
spec 14082 1113 14084
+ 1113 51
+ 1 14086
+ 7594 51
+ 5 14088
= 14089 8
+ 7594 1
+ 1 7594
= 14091 14092
spec 15 1113 1914
spec 14093 51 14094
refl 14087
law 14096
subst 14090 14086 14078 14095 14097
+ 13749 1
+ 5 14091
= 14099 14100
spec 22 1113 12635
spec 14101 51 14102
subst 14077 14087 14079 14098 14103
subst 14077 14079 13747 14085 14104
s 13746
= 1 14076
+ 13746 0
s 14108
+ 13749 0
s 14110
= 14111 193
add0 13746
law 14113
refl 14109
law 14115
subst 14112 14108 13746 14114 14116
addS 13746 0
law 14118
subst 14077 14109 14106 14117 14119
refl 14075
law 14121
subst 14107 14075 14106 14120 14122
= 723 193
= 625 1
* 2622 1
* 3343 5
= 14127 1
+ 55 311
+ 218 1533
= 14130 1
+ 1 311
+ 5 1533
= 14133 8
refl 14132
law 14135
subst 14134 311 1113 3895 14136
= 14130 3899
refl 14129
law 14139
subst 14138 55 1 13209 14140
subst 14131 14132 13746 14137 14141
* 3343 1
+ 55 3891
= 14143 14144
spec 12850 112 12851
spec 14145 1 14146
subst 14128 14129 13746 14142 14147
= 625 64
refl 361
law 14150
subst 14149 356 2622 2687 14151
subst 14125 14126 13746 14148 14152
refl 501
law 14154
subst 14124 361 13746 14153 14155
subst 14074 14106 14075 14123 14156
subst 14074 14075 13747 14105 14157
refl 503
law 14159
subst 14073 501 13747 14158 14160
subst 13745 14066 13748 14071 14161
subst 13745 13748 13677 14065 14162
refl 504
law 14164
subst 13744 503 13677 14163 14165
subst 13276 13678 13288 13743 14166
subst 13276 13288 508 13673 14167
gen 14168
gen 14169
gen 14170
gen 14171
mp 513 13273 14172
intro 14173
imp 480 12071
all 14175
imp 14176 89
all 14177
imp 14178 89
imp 204 14179
all 14180
spec 14180 1 1914
spec 92 1 1914
mp 92 14182 14183
intro 14184
imp 360 12071
all 14186
imp 14187 89
all 14188
imp 14189 89
imp 436 14190
imp 14180 14191
all 14192
= 7 0
imp 14194 89
all 14195
imp 14196 89
imp 14197 491
all 14198
imp 14199 89
all 14200
imp 14201 89
imp 97 14202
ind 14180
s 4557
* 14205 1
* 238 0
s 14207
= 14206 14208
imp 14209 89
all 14210
imp 14211 89
imp 14197 14212
all 14213
spec 14200 0 1914
imp 97 186
imp 236 14216
spec 5193 0 5194
spec 14217 1 14218
mp 14197 14219 1914
mp 97 14220 4772
mp 180 5184 14221
intro 14222
dne 14223
intro 14224
gen 14225
mp 14214 14215 14226
intro 14227
intro 14228
mp 14203 14204 14229
spec 11294 5 11295
mp 102 14231 11297
mp 436 14232 1914
mp 204 1914 14233
* 10778 17
s 14235
= 12081 14236
imp 14237 89
all 14238
imp 14239 89
imp 4937 14240
all 14241
imp 14242 89
all 14243
imp 14244 89
* 441 5
= 14246 12264
imp 14247 89
all 14248
imp 14249 89
imp 14250 89
all 14251
* 571 5
= 14253 12275
imp 14254 89
all 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 950 14260
imp 3821 14261
imp 10776 14262
imp 1266 14263
imp 4547 10822
imp 302 14265
all 14266
* 742 5
s 12300
= 14268 14269
imp 14270 89
all 14271
imp 14272 89
imp 14273 89
all 14274
imp 14275 89
imp 436 14276
imp 10903 14277
imp 14267 14278
imp 1713 14279
all 14280
= 59 747
imp 14282 89
all 14283
imp 14284 89
imp 421 14285
imp 302 14286
all 14287
* 775 5
* 10095 1
s 14290
= 14289 14291
imp 14292 89
all 14293
imp 14294 89
imp 14295 89
all 14296
imp 14297 89
imp 436 14298
imp 432 14299
imp 14288 14300
imp 1858 14301
all 14302
all 14303
spec 457 112 1914
spec 14304 17 14305
spec 14281 17 14306
spec 14264 5 14307
mp 417 14308 1914
mp 428 14309 1914
spec 92 17 1914
mp 2864 14310 14311
mp 797 14312 1914
* 12405 17
s 14314
= 12433 14315
imp 14316 89
all 14317
imp 14318 89
imp 4952 14319
all 14320
imp 14321 89
all 14322
imp 14323 89
= 7 846
imp 14325 89
all 14326
imp 14327 89
* 11047 1
* 11078 17
s 14330
= 14329 14331
imp 14332 89
all 14333
imp 14334 89
imp 14328 14335
all 14336
imp 14337 89
all 14338
imp 14339 89
* 127 14315
+ 14341 17
* 12405 14342
s 14343
= 12433 14344
imp 14345 89
all 14346
imp 14347 89
imp 4952 14348
all 14349
* 17 12264
+ 14351 1
spec 14338 14352 1914
* 775 1
= 14354 5
imp 14355 89
all 14356
imp 14357 89
s 12510
* 12130 14359
* 112 14359
+ 14361 5
* 10778 14362
s 14363
= 1 14344
* 12405 1
s 14366
* 127 14367
+ 14368 1
* 12405 14369
s 14370
* 12407 14367
= 14371 14372
* 11078 1
s 14374
* 5 14375
+ 14376 1
* 11078 14377
s 14378
* 11078 5
s 14380
* 14381 14375
= 14379 14382
all 14383
spec 468 10778 1914
spec 14384 112 14385
spec 14373 5 14386
refl 14364
law 14388
subst 14365 14364 14360 14387 14389
imp 4058 89
* 12407 14315
= 12433 14392
imp 14393 89
all 14394
imp 14395 89
* 11078 252
s 14397
= 14354 14398
imp 14399 89
all 14400
imp 14401 89
* 14398 5
= 14354 14403
imp 14404 89
all 14405
imp 14406 89
imp 14402 14407
= 12357 17
imp 14409 89
all 14410
imp 14411 89
= 12357 69
imp 14413 89
all 14414
imp 14415 89
imp 14412 14416
all 14417
* 193 569
s 14419
spec 322 14420 1914
spec 14418 12130 14421
spec 14408 14359 14422
= 14329 14398
imp 14424 89
all 14425
imp 14426 89
imp 1340 14427
spec 14428 1 1914
spec 209 127 12021
spec 325 1 1914
spec 324 127 14431
mp 4952 14432 1914
mp 1961 14430 14433
mp 14391 14434 1914
mp 1532 14429 14435
mp 12437 14423 14436
mp 14396 1914 14437
intro 14438
* 11078 112
s 14440
* 14398 14441
= 14329 14442
imp 14443 89
all 14444
imp 14445 89
subst 4834 1 127 1914 4836
* 846 747
s 14448
* 14449 1
= 14450 5
imp 14451 89
all 14452
imp 14453 89
* 14359 12130
= 1 14392
* 12407 1
* 1 12407
= 14457 14458
spec 66 12130 1914
spec 14459 14359 14460
refl 14360
law 14462
subst 14456 14360 14455 14461 14463
* 10065 1
= 14465 14315
imp 14466 89
all 14467
imp 14468 89
= 14450 14441
imp 14470 89
all 14471
imp 14472 89
* 14441 5
= 14450 14474
imp 14475 89
all 14476
imp 14477 89
imp 14473 14478
* 2115 780
s 14480
* 14481 1
= 14482 17
imp 14483 89
all 14484
imp 14485 89
= 14482 69
imp 14487 89
all 14488
imp 14489 89
imp 14486 14490
all 14491
spec 322 10036 1914
spec 14492 14359 14493
spec 14479 12130 14494
* 10036 17
= 14496 14359
spec 14467 17 1914
mp 14497 14498 1914
intro 14499
mp 14469 14495 14500
subst 14454 14455 14360 14464 14501
subst 14446 127 1 14447 14502
mp 14396 1914 14503
intro 14504
mp 14391 14439 14505
intro 14506
dne 14507
subst 14358 14360 14364 14390 14508
intro 14509
gen 14510
mp 14350 14353 14511
intro 14512
mp 14340 1914 14513
intro 14514
gen 14515
mp 14249 1914 14516
intro 14517
dne 14518
mp 14324 1914 14519
intro 14520
gen 14521
mp 14252 14313 14522
intro 14523
dne 14524
mp 14245 1914 14525
intro 14526
gen 14527
mp 14178 14234 14528
intro 14529
dne 14530
intro 14531
intro 14532
gen 14533
mp 14193 14230 14534
mp 14181 14185 14535
intro 14536
intro 14537
gen 14538
gen 14539
mp 500 14174 14540
intro 14541
s 148
* 17 14543
+ 14544 5
* 112 14545
s 14546
= 14547 1
* 17 17
* 5 14549
* 1 14550
+ 4249 5993
+ 14551 14552
+ 51 14553
s 406
* 14555 14543
= 1 14556
= 14556 1
+ 51 5993
+ 51 4249
* 14559 14560
+ 51 6003
+ 51 13277
* 14562 14563
= 14564 1
+ 14551 5993
+ 14560 14566
* 5 13281
+ 14568 6003
+ 14563 14569
= 14570 1
+ 4249 14566
+ 51 14572
+ 13277 14569
+ 51 14574
= 14575 289
+ 14568 1
+ 13277 14577
+ 13277 1
+ 14568 14579
= 14578 14580
+ 9166 8
+ 9166 1
+ 5 14583
= 14582 14584
all 14585
spec 34 4249 1914
spec 14586 14551 14587
spec 14581 5993 14588
refl 14573
law 14590
subst 14576 14572 14553 14589 14591
+ 14563 1
+ 51 14579
= 14593 14594
+ 3878 1
= 14596 14081
all 14597
spec 23 51 1914
spec 14598 4249 14599
spec 14595 14566 14600
subst 14571 14573 14554 14592 14601
* 51 14560
* 5993 14560
+ 14603 14604
* 51 14563
* 6003 14563
+ 14606 14607
= 14608 1
+ 14560 14604
+ 14563 14607
= 14611 14593
= 14607 1
+ 5993 14551
spec 6006 14551 6007
* 5993 4249
+ 13572 14616
* 6003 51
* 6003 13277
+ 14618 14619
= 14620 1
+ 5993 14616
+ 6003 14619
= 14623 6004
= 14619 1
* 1 14549
* 5 14626
* 5 13280
* 17 14628
= 14629 1
* 64 14549
spec 13581 14549 13582
* 59 14549
* 69 13280
* 1 13280
= 14634 14635
= 70 4249
spec 66 5 1914
spec 14637 1 14638
refl 14633
law 14640
subst 14636 59 64 14639 14641
= 1 14634
* 148 1
* 112 59
= 14644 14645
all 14646
spec 86 5 1914
spec 14647 1 14648
spec 84 14549 14649
subst 14643 14633 14627 14650 14641
subst 14630 14633 14631 14642 14651
subst 14630 14631 14551 14632 14652
* 17 4249
* 5 14654
* 112 13277
* 17 14656
= 14657 70
= 14656 1
* 4249 17
* 13277 1
* 5 311
= 14661 14662
spec 85 17 7598
spec 14663 17 14664
* 70 17
* 148 112
= 14667 1113
refl 14666
law 14669
subst 14668 70 4249 5878 14670
= 1 14667
spec 13511 1 13512
spec 14646 17 14673
subst 14672 14666 14654 14674 14670
subst 14659 14666 14660 14671 14675
subst 14659 14660 14626 14665 14676
refl 14655
law 14678
subst 14658 14654 14626 14677 14679
* 17 311
= 13599 14681
spec 14647 17 14648
spec 14682 4249 14683
subst 14625 14655 14627 14680 14684
subst 14625 14627 14551 14653 14685
refl 14622
law 14687
subst 14624 14616 14551 14686 14688
+ 1 14619
= 14620 14690
spec 53 5993 1914
refl 14617
law 14693
subst 14691 13572 5993 14692 14694
subst 14621 14622 14614 14689 14695
* 6003 289
+ 14618 13599
= 14697 14698
* 13301 8
* 13301 5
+ 14701 13508
= 14700 14702
all 14703
spec 74 5993 1914
spec 14704 51 14705
spec 14699 4249 14706
subst 14613 14617 14614 14696 14707
subst 14613 14614 14566 14615 14708
refl 14610
law 14710
subst 14612 14604 14566 14709 14711
+ 1 14607
= 14608 14713
= 14606 1
* 51 51
* 51 4249
+ 14716 14717
* 51 13277
+ 14716 14719
= 14720 1
+ 51 14717
+ 51 14719
= 14723 289
spec 56 4249 1914
refl 14722
law 14726
subst 14724 14717 4249 14725 14727
+ 1 14719
= 14720 14729
spec 56 51 1914
refl 14718
law 14732
subst 14730 14716 51 14731 14733
subst 14721 14722 14560 14728 14734
* 51 289
+ 14716 55
= 14736 14737
spec 14050 51 14051
spec 14738 4249 14739
subst 14715 14718 14560 14735 14740
refl 14605
law 14742
subst 14714 14603 14560 14741 14743
subst 14609 14610 14567 14712 14744
* 14562 1
+ 55 13599
= 14746 14747
spec 12850 5993 12851
spec 14748 14560 14749
subst 14565 14605 14567 14745 14750
subst 14565 14567 14554 14602 14751
* 14559 459
* 14562 14543
= 14754 14746
= 14543 1
+ 4249 51
+ 1 13277
= 14579 14758
spec 15 4249 1914
spec 14759 51 14760
s 4249
+ 13277 51
= 1 14763
= 14763 1
+ 4249 0
s 14766
+ 13277 0
s 14768
= 14769 193
add0 4249
law 14771
refl 14767
law 14773
subst 14770 14766 4249 14772 14774
addS 4249 0
law 14776
subst 14765 14767 14762 14775 14777
refl 14757
law 14779
subst 14764 14757 14762 14778 14780
= 14543 193
refl 459
law 14783
subst 14782 70 4249 5878 14784
subst 14756 14762 14757 14781 14785
subst 14756 14757 14560 14761 14786
refl 14753
law 14788
subst 14755 459 14560 14787 14789
* 1 14543
= 14556 14791
= 14555 1
+ 5993 51
spec 6006 51 6007
s 5993
+ 6003 51
= 1 14797
= 14797 1
+ 5993 0
s 14800
+ 6003 0
s 14802
= 14803 193
add0 5993
law 14805
refl 14801
law 14807
subst 14804 14800 5993 14806 14808
addS 5993 0
law 14810
subst 14799 14801 14796 14809 14811
refl 14794
law 14813
subst 14798 14794 14796 14812 14814
= 14555 193
refl 464
law 14817
subst 14816 69 5993 5997 14818
subst 14793 14796 14794 14815 14819
subst 14793 14794 14559 14795 14820
refl 465
law 14822
subst 14792 464 14559 14821 14823
subst 14558 14753 14561 14790 14824
subst 14558 14561 14554 14752 14825
subst 14557 465 14554 14826 14823
+ 14553 51
+ 13277 6003
+ 14568 14829
+ 14830 51
= 14831 1
+ 51 14552
+ 14551 14833
+ 14568 289
+ 51 14577
= 14835 14836
* 17 13304
+ 14838 8
+ 14838 1
+ 5 14840
= 14839 14841
all 14842
spec 34 14551 1914
spec 14843 51 14844
spec 14837 14552 14845
+ 14552 51
+ 14551 14847
+ 14829 51
+ 14568 14849
= 14850 14577
= 14849 1
+ 4249 14559
+ 13277 289
= 14854 14594
spec 14586 51 14587
spec 14855 5993 14856
+ 4249 14794
+ 13277 14797
= 14859 14579
refl 14858
law 14861
subst 14860 14794 14559 14795 14862
+ 14829 1
+ 13277 6004
= 14864 14865
+ 9166 5
+ 14867 1
= 14868 14582
all 14869
spec 23 4249 1914
spec 14870 5993 14871
spec 14866 51 14872
subst 14852 14858 14853 14863 14873
subst 14852 14853 14833 14857 14874
refl 14848
law 14876
subst 14851 14847 14833 14875 14877
+ 14830 1
+ 14568 14864
= 14879 14880
+ 14838 5
+ 14882 1
= 14883 14839
all 14884
spec 23 14551 1914
spec 14885 14552 14886
spec 14881 51 14887
subst 14832 14848 14834 14878 14888
subst 14832 14834 14554 14846 14889
s 14553
= 1 14831
+ 14553 0
s 14893
+ 14830 0
s 14895
= 14896 193
add0 14553
law 14898
refl 14894
law 14900
subst 14897 14893 14553 14899 14901
addS 14553 0
law 14903
subst 14832 14894 14891 14902 14904
refl 14828
law 14906
subst 14892 14828 14891 14905 14907
= 14547 193
= 14546 1
* 1 5993
+ 14911 5
+ 1 14912
* 17 14913
* 5 6003
+ 14915 17
+ 5 14916
* 112 14917
= 14918 1
* 17 14912
+ 70 14920
* 112 14916
+ 148 14922
= 14923 1
+ 4249 14920
+ 13277 14922
= 14926 14579
= 14922 1
* 17 14911
+ 14929 69
* 112 14915
+ 14931 406
= 14932 1
+ 14551 69
+ 14568 406
= 14935 14577
refl 14934
law 14937
subst 14936 69 5993 5997 14938
= 14932 6112
= 14931 1
* 17 5993
* 1 14942
* 5 13944
= 14944 59
= 13944 1
* 5993 17
spec 14682 17 14683
* 69 17
= 13950 1113
refl 14949
law 14951
subst 14950 69 5993 5997 14952
= 1 13950
* 406 1
* 112 70
= 14955 14956
spec 13511 5 13512
spec 14957 17 14958
subst 14954 14949 14942 14959 14952
subst 14946 14949 14947 14953 14960
subst 14946 14947 14550 14948 14961
refl 14943
law 14963
subst 14945 14942 14550 14962 14964
* 4249 5993
spec 14663 5993 14664
* 70 5993
* 148 6003
= 14969 13279
refl 14968
law 14971
subst 14970 70 4249 5878 14972
= 1 14969
spec 14646 5993 14673
subst 14974 14968 14929 14975 14972
subst 14941 14968 14966 14973 14976
subst 14941 14966 14943 14967 14977
subst 14941 14943 14551 14965 14978
refl 14930
law 14980
subst 14940 14929 14551 14979 14981
subst 14933 14934 14566 14939 14982
+ 14915 1
* 112 14984
+ 14931 311
= 14985 14986
spec 5911 14911 5912
spec 14987 5 14988
subst 14928 14930 14566 14983 14989
refl 14925
law 14991
subst 14927 14920 14566 14990 14992
+ 1 14922
= 14923 14994
refl 14921
law 14996
subst 14995 70 4249 5878 14997
subst 14924 14925 14572 14993 14998
spec 5911 1 5912
spec 12701 14912 15000
subst 14919 14921 14572 14999 15001
subst 14919 14572 14553 14589 15002
= 14546 311
= 14545 1
+ 14912 1
+ 14916 5
= 15007 1
+ 14911 13
+ 14915 8
+ 5 14984
= 15010 15011
* 17 13301
+ 15013 8
+ 15013 1
+ 5 15015
= 15014 15016
all 15017
spec 34 14911 1914
spec 15018 1 15019
spec 15012 5 15020
+ 14911 8
+ 14915 18
= 15023 14984
refl 15022
law 15025
subst 15024 8 13 12870 15026
+ 14916 1
+ 14915 25
= 15028 15029
+ 15013 5
+ 15031 1
= 15032 15014
all 15033
spec 23 14911 1914
spec 15034 5 15035
spec 15030 1 15036
subst 15008 15022 15009 15027 15037
subst 15008 15009 14913 15021 15038
= 14545 13
= 14544 1
* 5 14560
* 17 14563
= 15043 1
+ 5 14911
spec 6123 14911 6124
* 5 4249
+ 12686 15047
* 17 13277
+ 5890 15049
= 15050 1
+ 5 15047
+ 17 15049
= 15053 25
= 15049 1
* 64 17
spec 13581 17 13582
* 59 17
* 69 112
= 15059 1113
refl 15058
law 15061
subst 15060 59 64 14639 15062
= 1 15059
spec 84 17 14649
subst 15064 15058 15047 15065 15062
subst 15055 15058 15056 15063 15066
subst 15055 15056 14911 15057 15067
refl 15052
law 15069
subst 15054 15047 14911 15068 15070
+ 1 15049
= 15050 15072
refl 15048
law 15074
subst 15073 12686 5 7404 15075
subst 15051 15052 15045 15071 15076
spec 12715 4249 12716
subst 15044 15048 15045 15077 15078
subst 15044 15045 14912 15046 15079
= 14544 70
refl 460
law 15082
subst 15081 459 14560 14787 15083
subst 15041 15042 14912 15080 15084
refl 461
law 15086
subst 15040 460 14912 15085 15087
subst 15005 15006 14913 15039 15088
refl 462
law 15090
subst 15004 461 14913 15089 15091
subst 14910 14914 14553 15003 15092
refl 463
law 15094
subst 14909 462 14553 15093 15095
subst 14548 14891 14828 14908 15096
subst 14548 14828 14554 14890 15097
subst 14548 14554 465 14827 15098
gen 15099
gen 15100
gen 15101
mp 469 14542 15102
intro 15103
* 9412 5
* 10036 1
s 15106
= 15105 15107
imp 15108 89
all 15109
imp 15110 89
imp 15111 89
all 15112
imp 15113 89
= 58 252
imp 15115 89
all 15116
spec 10775 193 1914
spec 293 1 1914
mp 293 15118 15119
= 113 127
imp 15121 89
all 15122
imp 15123 89
imp 692 186
imp 4283 15125
spec 5193 17 5194
spec 15126 112 15127
+ 193 5
= 15129 17
spec 478 5 1914
+ 6 17
= 15132 1
+ 51 13
+ 168 5
= 1 15135
= 15135 1
+ 1695 5
= 15138 1
+ 51 18
= 15140 289
refl 14081
law 15142
subst 15141 8 13 12870 15143
+ 1695 1
+ 51 25
= 15145 15146
spec 14598 5 14599
spec 15147 1 15148
subst 15139 14081 15134 15144 15149
= 15135 13
refl 7
law 15152
subst 15151 6 3878 6143 15153
subst 15137 14596 15134 15150 15154
subst 15136 7 15134 15155 15153
+ 289 5
spec 14598 1 14599
spec 14597 5 15158
= 15132 42
refl 15129
law 15161
subst 15160 193 289 1948 15162
subst 15133 15157 15134 15159 15163
subst 15133 15134 7 15156 15164
subst 15133 7 17 1914 15165
mp 15130 15131 15166
intro 15167
mp 480 15128 15168
mp 15124 15169 1914
mp 950 15120 15170
* 10925 5
s 14465
= 15172 15173
imp 15174 89
all 15175
imp 15176 89
imp 15177 89
all 15178
imp 15179 89
* 9412 1
* 9411 9411
* 9411 15182
s 15183
= 15181 15184
imp 15185 89
all 15186
= 289 9411
imp 15188 89
all 15189
imp 15190 89
spec 404 437 1914
= 289 625
imp 15193 89
all 15194
imp 15195 89
imp 302 15196
imp 4503 15197
spec 309 168 1914
spec 15198 252 15199
mp 4499 15200 12243
mp 1713 15201 1914
mp 15191 15192 15202
* 620 747
s 15204
* 15205 5
s 14450
= 15206 15207
imp 15208 89
all 15209
imp 15210 89
imp 15211 89
all 15212
imp 15213 89
* 618 17
* 618 10924
* 15215 15216
+ 15217 5
* 10925 15218
= 15219 15173
imp 15220 89
all 15221
imp 15222 89
* 356 9411
* 3576 15224
+ 15225 1
spec 15212 15226 1914
* 9412 15226
* 10036 15225
s 15229
= 15228 15230
spec 15221 15225 1914
= 15219 1
* 9412 15225
+ 15234 15181
* 10925 15217
+ 15236 15172
= 15237 1
+ 15234 15184
* 10924 10924
* 10924 15240
s 15241
+ 15236 15242
= 15243 1
* 570 15225
s 15245
+ 15234 15246
* 9974 15217
s 15248
+ 15236 15249
= 15250 1
+ 9412 570
* 15252 15225
s 15253
+ 10925 9974
* 15255 15217
s 15256
* 1 15217
s 15258
= 15257 15259
= 1 10065
= 10065 1
+ 356 168
* 15263 569
s 15264
+ 618 356
* 15266 576
s 15267
= 15268 1
+ 9411 570
s 15270
= 1 15255
+ 10925 1
+ 10924 1
s 15274
= 15273 15275
spec 11 9411 1914
spec 15276 570 15277
refl 15252
law 15279
subst 15272 15252 15271 15278 15280
= 15268 193
* 15266 1
+ 628 361
= 15283 15284
+ 620 5
* 15286 1
+ 11514 59
= 15287 15288
all 15289
spec 80 356 1914
spec 15290 168 15291
spec 15285 569 15292
refl 15265
law 15294
subst 15282 15264 15270 15293 15295
subst 15269 15271 15252 15281 15296
s 2969
= 10065 15298
+ 356 17
s 15300
= 1 15266
addS 356 17
law 15303
refl 15263
law 15305
subst 15302 15263 15301 15304 15306
= 620 193
+ 618 112
= 1 15309
refl 15300
law 15311
subst 15310 15300 127 1914 15312
refl 618
law 15314
subst 15308 127 15300 15313 15315
subst 3342 15301 15263 15307 15316
refl 10036
law 15318
subst 15299 618 15263 15317 15319
subst 15262 15265 15252 15297 15320
subst 15261 10036 15252 15321 15319
refl 15254
law 15323
subst 15260 15252 10036 15322 15324
+ 15234 15245
s 15326
+ 15236 15248
s 15328
= 15329 193
= 1 15256
* 15255 1
* 10925 1
* 9974 1
+ 15333 15334
= 15332 15335
+ 15205 5
* 15337 1
* 15205 1
+ 15339 59
= 15338 15340
all 15341
spec 80 9412 1914
spec 15342 570 15343
spec 15336 15225 15344
refl 15253
law 15346
subst 15331 15253 15326 15345 15347
refl 15327
law 15349
subst 15330 15326 15253 15348 15350
addS 15234 15245
law 15352
subst 15251 15327 15254 15351 15353
subst 15251 15254 15230 15325 15354
+ 15236 193
= 15243 15356
= 1 15248
= 15248 1
* 168 3576
* 569 15224
* 15360 15361
* 576 15216
* 1 15363
= 15364 15241
* 356 15215
= 1 15366
= 15366 1
* 356 4569
* 356 17
* 618 15370
= 15371 628
refl 15369
law 15373
subst 15372 4569 569 1914 15374
+ 14915 13277
+ 5993 15376
+ 5 15377
= 1 15371
= 15371 1
+ 5 5993
* 2622 15381
* 3343 13283
= 15383 1
+ 15381 15376
+ 13283 1
+ 17 6004
= 15386 15387
spec 12592 5993 12593
spec 15388 15376 15389
* 51 15381
* 112 15381
+ 15391 15392
* 51 13283
* 127 13283
+ 15394 15395
= 15396 1
+ 15381 15392
+ 13283 15395
= 15399 15386
= 15395 1
+ 13277 14915
+ 1 9166
= 14583 15403
spec 15 13277 1914
spec 15404 14915 15405
* 112 5993
+ 148 15407
* 127 6003
+ 146 15409
= 15410 1
+ 13277 15407
+ 9166 15409
= 15413 14583
= 15409 1
* 5 406
* 17 1523
= 15417 70
refl 15416
law 15419
subst 15418 406 6003 13651 15420
* 13277 17
* 9166 1
* 17 3891
= 15423 15424
spec 14647 112 14648
spec 15425 17 15426
* 148 17
* 146 112
= 15429 1113
refl 15428
law 15431
subst 15430 148 13277 13979 15432
= 1 15429
* 146 1
* 127 70
= 15435 15436
spec 7612 5 7613
spec 15437 17 15438
subst 15434 15428 15407 15439 15432
subst 15415 15428 15422 15433 15440
subst 15415 15422 15416 15427 15441
subst 15415 15416 14915 15421 15442
refl 15412
law 15444
subst 15414 15407 14915 15443 15445
+ 1 15409
= 15410 15447
refl 15408
law 15449
subst 15448 148 13277 13979 15450
subst 15411 15412 15402 15446 15451
* 127 25
+ 146 3891
= 15453 15454
spec 3914 5 3915
spec 15455 5993 15456
subst 15401 15408 15402 15452 15457
subst 15401 15402 15376 15406 15458
refl 15398
law 15460
subst 15400 15392 15376 15459 15461
+ 1 15395
= 15396 15463
= 15394 1
* 51 5993
+ 218 15466
+ 8400 14025
= 15468 1
+ 5 15466
+ 17 14025
= 15471 25
spec 56 5993 1914
refl 15470
law 15474
subst 15472 15466 5993 15473 15475
+ 1 14025
= 15468 15477
refl 15467
law 15479
subst 15478 218 5 14039 15480
subst 15469 15470 15381 15476 15481
spec 14046 5993 14052
subst 15465 15467 15381 15482 15483
refl 15393
law 15485
subst 15464 15391 15381 15484 15486
subst 15397 15398 15385 15462 15487
spec 14145 15381 14146
subst 15384 15393 15385 15488 15489
subst 15384 15385 15378 15390 15490
* 2622 4569
* 3343 15370
= 15493 14143
= 15370 1
* 1695 5
* 2622 17
= 15497 1
+ 218 69
+ 8400 406
= 15500 1
+ 5 69
+ 17 406
= 15503 25
refl 15502
law 15505
subst 15504 69 5993 5997 15506
= 15500 6112
refl 15499
law 15509
subst 15508 218 5 14039 15510
subst 15501 15502 15381 15507 15511
= 14126 14129
spec 12850 17 12851
spec 15513 5 15514
subst 15498 15499 15381 15512 15515
= 15370 4249
refl 4569
law 15518
subst 15517 168 1695 7695 15519
subst 15495 15496 15381 15516 15520
refl 15492
law 15522
subst 15494 4569 15381 15521 15523
* 1 15370
= 15371 15525
subst 15526 356 2622 2687 15374
subst 15380 15492 15382 15524 15527
subst 15380 15382 15378 15491 15528
subst 15379 15369 15378 15529 15374
+ 5 13277
* 1695 15531
+ 17 9166
* 2622 15533
= 15534 1
+ 5993 14915
+ 15531 15536
+ 6003 15013
+ 15533 15538
= 15539 1
+ 13277 15536
+ 5 15541
+ 9166 15538
+ 17 15543
= 15544 25
= 15543 1
+ 5993 15402
+ 9166 15013
+ 6003 15548
= 15549 6004
refl 15547
law 15551
subst 15550 15402 15376 15406 15552
+ 9166 6004
+ 6003 14583
= 15554 15555
+ 854 8
+ 854 1
+ 5 15558
= 15557 15559
all 15560
spec 34 13277 1914
spec 15561 5993 15562
spec 15556 14915 15563
subst 15546 15547 15377 15553 15564
refl 15542
law 15566
subst 15545 15541 15377 15565 15567
+ 15533 1
+ 17 14583
= 15569 15570
spec 12592 13277 12593
spec 15571 15536 15572
subst 15540 15542 15378 15568 15573
* 51 15531
* 17 15531
+ 15575 15576
* 51 15533
* 112 15533
+ 15578 15579
= 15580 1
+ 15531 15576
+ 15533 15579
= 15583 15569
= 15579 1
+ 69 15049
* 112 9166
+ 406 15587
= 15588 1
+ 5993 15049
+ 6003 15587
= 15591 6004
= 15587 1
* 5993 112
spec 14682 112 14683
* 406 127
= 15596 3892
refl 15059
law 15598
subst 15597 69 5993 5997 15599
= 1 15596
spec 14957 112 14958
subst 15601 15059 15049 15602 15599
subst 15593 15059 15594 15600 15603
subst 15593 15594 14915 15595 15604
refl 15590
law 15606
subst 15592 15049 14915 15605 15607
+ 1 15587
= 15588 15609
refl 15586
law 15611
subst 15610 69 5993 5997 15612
subst 15589 15590 15536 15608 15613
* 112 25
+ 406 311
= 15615 15616
spec 5911 5 5912
spec 15617 13277 15618
subst 15585 15586 15536 15614 15619
refl 15582
law 15621
subst 15584 15576 15536 15620 15622
+ 1 15579
= 15580 15624
= 15578 1
+ 218 14719
* 51 9166
+ 8400 15628
= 15629 1
+ 5 14719
+ 17 15628
= 15632 25
spec 56 13277 1914
refl 15631
law 15635
subst 15633 14719 13277 15634 15636
+ 1 15628
= 15629 15638
refl 15627
law 15640
subst 15639 218 5 14039 15641
subst 15630 15631 15531 15637 15642
spec 14046 13277 14052
subst 15626 15627 15531 15643 15644
refl 15577
law 15646
subst 15625 15575 15531 15645 15647
subst 15581 15582 15537 15623 15648
spec 15513 15531 15514
subst 15535 15577 15537 15649 15650
subst 15535 15537 15378 15574 15651
* 1695 3576
* 2622 15215
= 15654 14126
= 15215 1
* 2622 5
* 3343 17
= 15658 1
+ 218 148
+ 8400 146
= 15661 1
+ 5 148
+ 17 146
= 15664 25
refl 15663
law 15666
subst 15665 148 13277 13979 15667
+ 1 146
= 15661 15669
refl 15660
law 15671
subst 15670 218 5 14039 15672
subst 15662 15663 15531 15668 15673
spec 14145 5 14146
subst 15659 15660 15531 15674 15675
= 15215 4249
refl 3576
law 15678
subst 15677 356 2622 2687 15679
subst 15656 15657 15531 15676 15680
refl 15653
law 15682
subst 15655 3576 15531 15681 15683
* 1 15215
= 15366 15685
refl 15360
law 15687
subst 15686 168 1695 7695 15688
subst 15368 15653 15532 15684 15689
subst 15368 15532 15378 15652 15690
subst 15368 15378 15369 15530 15691
subst 15368 15369 9411 15375 15692
subst 15367 15360 9411 15693 15688
* 10924 1
= 15695 15241
= 1 15363
= 15363 1
* 3952 9411
* 576 618
* 15700 10924
* 1 10924
= 15701 15702
spec 2970 356 2971
refl 15699
law 15705
subst 15703 3952 9411 15704 15706
= 1 15701
* 15700 1
* 576 628
= 15709 15710
* 2541 1
* 747 59
= 15712 15713
all 15714
spec 86 569 1914
spec 15715 356 15716
spec 15711 9411 15717
subst 15708 15699 15361 15718 15706
subst 15698 15699 15182 15707 15719
refl 15361
law 15721
subst 15697 15361 15182 15720 15722
refl 15183
law 15724
subst 15696 15182 15361 15723 15725
subst 15365 9411 15360 15694 15726
* 15215 1
* 9974 15728
* 15366 2968
= 15729 15730
* 10020 59
* 625 3407
= 15732 15733
all 15734
* 8314 59
* 1086 70
= 15736 15737
all 15738
all 15739
spec 412 168 1914
spec 15740 569 15741
spec 15735 3576 15742
spec 15731 15224 15743
subst 15359 15362 15183 15727 15744
refl 15245
law 15746
subst 15358 15245 15183 15745 15747
refl 15239
law 15749
subst 15357 15183 15245 15748 15750
subst 15244 15247 15230 15355 15751
+ 15236 1
= 15237 15753
refl 15235
law 15755
subst 15754 15181 15184 1914 15756
subst 15238 15239 15230 15752 15757
+ 15217 1
* 10925 15759
+ 15236 15333
= 15760 15761
* 15205 8
+ 15206 15339
= 15763 15764
all 15765
spec 74 9412 1914
spec 15766 15225 15767
spec 15762 1 15768
subst 15233 15235 15230 15758 15769
mp 15231 15232 15770
intro 15771
mp 15223 15227 15772
intro 15773
mp 15214 1914 15774
intro 15775
gen 15776
mp 15187 15203 15777
intro 15778
dne 15779
mp 15180 1914 15780
intro 15781
gen 15782
mp 15117 15171 15783
intro 15784
dne 15785
mp 15114 1914 15786
intro 15787
gen 15788
mp 435 1914 15789
intro 15790
dne 15791
intro 15792
intro 15793
intro 15794
intro 15795
gen 15796
gen 15797
gen 15798
gen 15799
mp 458 15104 15800
intro 15801
* 1523 69
= 15803 1
* 112 83
* 112 69
* 127 15806
= 15807 1
* 112 13580
* 146 148
= 1 15810
spec 15437 70 15438
refl 408
law 15813
subst 15811 408 15809 15812 15814
= 15807 3891
= 15806 1
* 17 148
= 1 15818
= 15818 1
= 15818 70
refl 13580
law 15822
subst 15821 70 4249 5878 15823
subst 15820 15047 14911 15068 15824
subst 15819 13580 14911 15825 15823
* 17 64
= 15407 1
* 1 69
= 15416 59
refl 15829
law 15831
subst 15830 69 5993 5997 15832
* 4249 5
spec 14663 5 14664
* 70 5
= 15428 4249
refl 15836
law 15838
subst 15837 70 4249 5878 15839
= 1 15428
spec 14646 5 14673
subst 15841 15836 15827 15842 15839
subst 15828 15836 15834 15840 15843
subst 15828 15834 15829 15835 15844
subst 15828 15829 14911 15833 15845
= 15806 311
refl 83
law 15848
subst 15847 59 64 14639 15849
subst 15817 15827 14911 15846 15850
subst 15817 14911 13580 15826 15851
refl 15805
law 15853
subst 15816 83 13580 15852 15854
subst 15808 15809 408 15815 15855
spec 13959 59 13960
subst 15804 15805 408 15856 15857
gen 15858
gen 15859
gen 15860
gen 15861
mp 413 15802 15862
intro 15863
* 17 14549
s 15865
= 4572 15866
imp 15867 89
all 15868
imp 15869 89
s 59
* 6 15871
= 15872 399
spec 15868 15871 1914
s 64
* 193 15875
* 1 1
* 1 15877
s 15878
= 15876 15879
* 6 5
s 15881
* 9653 15882
= 15883 1
+ 15877 15878
+ 15877 15885
+ 15877 15886
+ 1 15887
+ 1 15888
+ 1 15889
+ 51 15890
+ 51 15891
* 193 193
* 193 15893
s 15894
* 6 6
* 6 15896
s 15897
= 1 15898
= 15898 1
+ 15891 51
+ 397 398
+ 397 15902
+ 397 15903
+ 5 15904
+ 5 15905
+ 5 15906
+ 51 15907
+ 15908 51
= 15909 1
+ 15890 51
+ 51 15911
+ 15907 51
+ 51 15913
= 15914 289
= 15913 1
+ 51 15889
+ 1 15917
spec 14082 15889 14084
+ 15889 51
+ 1 15920
+ 15906 51
+ 5 15922
= 15923 8
= 15922 1
+ 51 15888
+ 1 15926
spec 14082 15888 14084
+ 15888 51
+ 1 15929
+ 15905 51
+ 5 15931
= 15932 8
= 15931 1
+ 51 15887
+ 1 15935
spec 14082 15887 14084
+ 15887 51
+ 1 15938
+ 15904 51
+ 5 15940
= 15941 8
= 15940 1
+ 51 15886
+ 15877 15944
+ 397 289
+ 397 1
+ 51 15947
= 15946 15948
+ 14549 8
+ 14549 1
+ 5 15951
= 15950 15952
all 15953
spec 34 15877 1914
spec 15954 51 15955
spec 15949 15886 15956
+ 15886 51
+ 15877 15958
+ 15903 51
+ 397 15960
= 15961 15947
= 15960 1
+ 51 15885
+ 15877 15964
spec 15949 15885 15956
+ 15885 51
+ 15877 15967
+ 15902 51
+ 397 15969
= 15970 15947
= 15969 1
+ 51 15878
+ 15877 15973
spec 15949 15878 15956
+ 15878 51
+ 15877 15976
+ 398 51
+ 397 15978
= 15979 15947
+ 398 1
+ 1 398
= 15981 15982
spec 15 15878 1914
spec 15983 51 15984
refl 15977
law 15986
subst 15980 15976 15973 15985 15987
+ 15902 1
+ 397 15981
= 15989 15990
+ 14549 5
+ 15992 1
= 15993 15950
all 15994
spec 23 15877 1914
spec 15995 15878 15996
spec 15991 51 15997
subst 15972 15977 15974 15988 15998
subst 15972 15974 15964 15975 15999
refl 15968
law 16001
subst 15971 15967 15964 16000 16002
+ 15903 1
+ 397 15989
= 16004 16005
spec 15995 15885 15996
spec 16006 51 16007
subst 15963 15968 15965 16003 16008
subst 15963 15965 15944 15966 16009
refl 15959
law 16011
subst 15962 15958 15944 16010 16012
+ 15904 1
+ 397 16004
= 16014 16015
spec 15995 15886 15996
spec 16016 51 16017
subst 15943 15959 15945 16013 16018
subst 15943 15945 15935 15957 16019
refl 15939
law 16021
subst 15942 15938 15935 16020 16022
+ 15905 1
+ 5 16014
= 16024 16025
spec 22 15887 12635
spec 16026 51 16027
subst 15934 15939 15936 16023 16028
subst 15934 15936 15926 15937 16029
refl 15930
law 16031
subst 15933 15929 15926 16030 16032
+ 15906 1
+ 5 16024
= 16034 16035
spec 22 15888 12635
spec 16036 51 16037
subst 15925 15930 15927 16033 16038
subst 15925 15927 15917 15928 16039
refl 15921
law 16041
subst 15924 15920 15917 16040 16042
+ 15907 1
+ 5 16034
= 16044 16045
spec 22 15889 12635
spec 16046 51 16047
subst 15916 15921 15918 16043 16048
subst 15916 15918 15891 15919 16049
refl 15912
law 16051
subst 15915 15911 15891 16050 16052
+ 15908 1
+ 51 16044
= 16054 16055
spec 14598 15890 14599
spec 16056 51 16057
subst 15910 15912 15892 16053 16058
s 15891
= 1 15909
+ 15891 0
s 16062
+ 15908 0
s 16064
= 16065 193
add0 15891
law 16067
refl 16063
law 16069
subst 16066 16062 15891 16068 16070
addS 15891 0
law 16072
subst 15910 16063 16060 16071 16073
refl 15901
law 16075
subst 16061 15901 16060 16074 16076
= 15898 193
= 15897 1
+ 1 15877
+ 1 16080
+ 51 16081
* 289 16082
+ 5 397
+ 5 16084
+ 51 16085
* 3878 16086
= 16087 1
+ 1 15886
+ 16082 16089
+ 5 15903
+ 16086 16091
= 16092 1
+ 16081 16089
+ 51 16094
+ 16085 16091
+ 51 16096
= 16097 289
= 16096 1
+ 16080 16089
+ 1 16100
+ 16084 16091
+ 5 16102
= 16103 8
= 16102 1
+ 15877 16089
+ 1 16106
+ 397 16091
+ 5 16108
= 16109 8
+ 397 8
+ 5 15947
= 16111 16112
spec 15954 1 15955
spec 16113 15886 16114
refl 16107
law 16116
subst 16110 16106 15888 16115 16117
+ 16084 1
= 16119 16112
spec 22 15877 12635
spec 16120 16089 16121
subst 16105 16107 15889 16118 16122
refl 16101
law 16124
subst 16104 16100 15889 16123 16125
+ 16085 1
+ 5 16119
= 16127 16128
spec 22 16080 12635
spec 16129 16089 16130
subst 16099 16101 15890 16126 16131
refl 16095
law 16133
subst 16098 16094 15890 16132 16134
+ 16086 1
+ 51 16127
= 16136 16137
spec 14598 16081 14599
spec 16138 16089 16139
subst 16093 16095 15891 16135 16140
* 51 16082
* 1 16082
+ 16142 16143
* 51 16086
* 5 16086
+ 16145 16146
= 16147 1
+ 16082 16143
+ 16086 16146
= 16150 16136
= 16146 1
* 1 16081
+ 52 16153
* 5 16085
+ 12686 16155
= 16156 1
+ 1 16153
+ 5 16155
= 16159 8
= 16155 1
* 1 16080
+ 15877 16162
* 5 16084
+ 397 16164
= 16165 15947
* 5 8
+ 397 59
= 16167 16168
spec 73 1 12736
spec 16169 15877 16170
refl 16163
law 16172
subst 16166 16162 15885 16171 16173
spec 16169 16080 16170
subst 16161 16163 15886 16174 16175
refl 16158
law 16177
subst 16160 16153 15886 16176 16178
+ 1 16155
= 16156 16180
refl 16154
law 16182
subst 16181 52 1 12744 16183
subst 16157 16158 16089 16179 16184
spec 12751 16081 12752
subst 16152 16154 16089 16185 16186
refl 16149
law 16188
subst 16151 16143 16089 16187 16189
+ 1 16146
= 16147 16191
= 16145 1
* 51 16081
+ 14716 16194
* 51 16085
+ 14716 16196
= 16197 1
+ 51 16194
+ 51 16196
= 16200 289
= 16196 1
* 51 16080
+ 55 16203
* 51 16084
+ 218 16205
= 16206 1
+ 1 16203
+ 5 16205
= 16209 8
= 16205 1
* 51 15877
+ 55 16212
* 51 397
+ 218 16214
= 16215 1
+ 1 16212
+ 5 16214
= 16218 8
spec 56 15877 1914
refl 16217
law 16221
subst 16219 16212 15877 16220 16222
+ 1 16214
= 16215 16224
refl 16213
law 16226
subst 16225 55 1 13209 16227
subst 16216 16217 16080 16223 16228
spec 14050 1 14051
spec 14049 15877 16230
subst 16211 16213 16080 16229 16231
refl 16208
law 16233
subst 16210 16203 16080 16232 16234
+ 1 16205
= 16206 16236
refl 16204
law 16238
subst 16237 55 1 13209 16239
subst 16207 16208 16081 16235 16240
spec 14049 16080 16230
subst 16202 16204 16081 16241 16242
refl 16199
law 16244
subst 16201 16194 16081 16243 16245
+ 1 16196
= 16197 16247
refl 16195
law 16249
subst 16248 14716 51 14731 16250
subst 16198 16199 16082 16246 16251
spec 14738 16081 14739
subst 16193 16195 16082 16252 16253
refl 16144
law 16255
subst 16192 16142 16082 16254 16256
subst 16148 16149 16090 16190 16257
spec 12850 1 12851
spec 12849 16082 16259
subst 16088 16144 16090 16258 16260
subst 16088 16090 15891 16141 16261
* 289 15893
* 3878 15896
= 16264 12847
= 15896 1
* 289 289
* 3878 3878
= 16268 1
+ 289 16080
spec 14597 16080 15158
* 1 289
+ 14736 16272
* 51 3878
* 5 3878
+ 16274 16275
= 16276 1
+ 289 16272
+ 3878 16275
= 16279 14596
= 16275 1
+ 52 15877
+ 12686 397
+ 1 397
= 16283 16284
refl 16282
law 16286
subst 16285 52 1 12744 16287
spec 12751 1 12752
subst 16281 16282 16080 16288 16289
refl 16278
law 16291
subst 16280 16272 16080 16290 16292
+ 1 16275
= 16276 16294
= 16274 1
+ 14716 218
= 16297 1
+ 51 55
+ 51 218
= 16300 289
refl 16299
law 16302
subst 16301 55 1 13209 16303
+ 1 218
= 16297 16305
refl 14737
law 16307
subst 16306 14716 51 14731 16308
subst 16298 16299 289 16304 16309
spec 14738 1 14739
subst 16296 14737 289 16310 16311
refl 16273
law 16313
subst 16295 14736 289 16312 16314
subst 16277 16278 16270 16293 16315
spec 12849 289 16259
subst 16269 16273 16270 16316 16317
subst 16269 16270 16082 16271 16318
* 289 193
* 3878 6
= 16321 12847
refl 16320
law 16323
subst 16322 193 289 1948 16324
* 1 6
= 15896 16326
refl 15893
law 16328
subst 16327 193 289 1948 16329
subst 16266 16320 16267 16325 16330
subst 16266 16267 16082 16319 16331
refl 16263
law 16333
subst 16265 15893 16082 16332 16334
* 1 15896
= 15897 16336
refl 15894
law 16338
subst 16337 193 289 1948 16339
subst 16079 16263 16083 16335 16340
subst 16079 16083 15891 16262 16341
refl 15895
law 16343
subst 16078 15894 15891 16342 16344
subst 15900 16060 15901 16077 16345
subst 15900 15901 15892 16059 16346
subst 15899 15895 15892 16347 16344
+ 51 289
+ 51 16080
* 16349 16350
+ 51 3878
+ 51 16084
* 16352 16353
= 16354 1
+ 1 16089
+ 51 16356
+ 16350 16357
+ 5 16091
+ 51 16359
+ 16353 16360
= 16361 1
+ 16080 16357
+ 51 16363
+ 16084 16360
+ 51 16365
= 16366 289
= 16365 1
+ 15877 16357
+ 1 16369
+ 397 16360
+ 5 16371
= 16372 8
= 16371 1
+ 15877 16356
+ 51 16375
+ 397 16359
+ 51 16377
= 16378 289
= 16377 1
spec 16113 16089 16114
subst 16380 16107 15889 16118 16381
refl 16376
law 16383
subst 16379 16375 15889 16382 16384
spec 15949 16356 15956
subst 16374 16376 15917 16385 16386
refl 16370
law 16388
subst 16373 16369 15917 16387 16389
spec 16120 16357 16121
subst 16368 16370 15918 16390 16391
subst 16368 15918 15891 15919 16392
refl 16364
law 16394
subst 16367 16363 15891 16393 16395
+ 16353 1
+ 51 16119
= 16397 16398
spec 14598 16080 14599
spec 16399 16357 16400
subst 16362 16364 15892 16396 16401
* 51 16350
* 289 16350
+ 16403 16404
* 51 16353
* 3878 16353
+ 16406 16407
= 16408 1
+ 16350 16404
+ 16353 16407
= 16411 16397
= 16407 1
+ 1 15885
+ 16350 16414
+ 5 15902
+ 16353 16416
= 16417 1
+ 16080 16414
+ 51 16419
+ 16084 16416
+ 51 16421
= 16422 289
= 16421 1
+ 15877 16414
+ 1 16425
+ 397 16416
+ 5 16427
= 16428 8
spec 16113 15885 16114
refl 16426
law 16431
subst 16429 16425 16089 16430 16432
spec 16120 16414 16121
subst 16424 16426 16356 16433 16434
refl 16420
law 16436
subst 16423 16419 16356 16435 16437
spec 16399 16414 16400
subst 16418 16420 16357 16438 16439
* 1 16350
+ 16403 16441
* 5 16353
+ 16406 16443
= 16444 1
+ 16350 16441
+ 16353 16443
= 16447 16397
= 16443 1
+ 52 16162
+ 12686 16164
= 16451 1
+ 1 16162
+ 5 16164
= 16454 8
refl 16453
law 16456
subst 16455 16162 15885 16171 16457
+ 1 16164
= 16451 16459
refl 16450
law 16461
subst 16460 52 1 12744 16462
subst 16452 16453 16414 16458 16463
spec 12751 16080 12752
subst 16449 16450 16414 16464 16465
refl 16446
law 16467
subst 16448 16441 16414 16466 16468
+ 1 16443
= 16444 16470
= 16406 1
+ 14716 16203
+ 14716 16205
= 16474 1
+ 51 16203
+ 51 16205
= 16477 289
refl 16476
law 16479
subst 16478 16203 16080 16232 16480
= 16474 16236
refl 16473
law 16483
subst 16482 14716 51 14731 16484
subst 16475 16476 16350 16481 16485
spec 14738 16080 14739
subst 16472 16473 16350 16486 16487
refl 16442
law 16489
subst 16471 16403 16350 16488 16490
subst 16445 16446 16415 16469 16491
spec 12849 16350 16259
subst 16413 16442 16415 16492 16493
subst 16413 16415 16357 16440 16494
refl 16410
law 16496
subst 16412 16404 16357 16495 16497
+ 1 16407
= 16408 16499
refl 16405
law 16501
subst 16500 16403 16350 16488 16502
subst 16409 16410 16358 16498 16503
* 16352 1
+ 55 12847
= 16505 16506
spec 12850 289 12851
spec 16507 16350 16508
subst 16355 16405 16358 16504 16509
subst 16355 16358 15892 16402 16510
* 193 1
s 16512
* 16349 16513
* 16352 15882
= 16515 16505
= 15882 1
+ 16080 51
+ 16084 51
= 16519 1
+ 51 15877
+ 1 16521
spec 14082 15877 14084
+ 15877 51
+ 1 16524
+ 397 51
+ 5 16526
= 16527 8
= 15947 16284
spec 15 15877 1914
spec 16529 51 16530
refl 16525
law 16532
subst 16528 16524 16521 16531 16533
spec 16120 51 16121
subst 16520 16525 16522 16534 16535
subst 16520 16522 16350 16523 16536
s 16080
= 1 16519
+ 16080 0
s 16540
+ 16084 0
s 16542
= 16543 193
add0 16080
law 16545
refl 16541
law 16547
subst 16544 16540 16080 16546 16548
addS 16080 0
law 16550
subst 16520 16541 16538 16549 16551
refl 16518
law 16553
subst 16539 16518 16538 16552 16554
= 15882 193
= 15881 1
* 289 1
* 3878 5
= 16559 1
+ 55 15877
+ 218 397
= 16562 16284
refl 16561
law 16564
subst 16563 55 1 13209 16565
spec 12849 1 16259
subst 16560 16561 16080 16566 16567
= 15881 64
refl 16512
law 16570
subst 16569 193 289 1948 16571
subst 16557 16558 16080 16568 16572
refl 16513
law 16574
subst 16556 16512 16080 16573 16575
subst 16517 16538 16518 16555 16576
subst 16517 16518 16350 16537 16577
refl 16514
law 16579
subst 16516 16513 16350 16578 16580
* 1 15882
= 15883 16582
s 193
= 9653 1
+ 289 51
+ 3878 51
= 16587 1
+ 51 1755
+ 51 1926
= 16590 289
refl 16589
law 16592
subst 16591 1755 289 1929 16593
spec 14597 51 15158
subst 16588 16589 16349 16594 16595
s 289
= 1 16587
+ 289 0
s 16599
+ 3878 0
s 16601
= 16602 193
add0 289
law 16604
refl 16600
law 16606
subst 16603 16599 289 16605 16607
addS 289 0
law 16609
subst 16588 16600 16597 16608 16610
refl 16586
law 16612
subst 16598 16586 16597 16611 16613
= 9653 193
refl 16584
law 16616
subst 16615 193 289 1948 16617
subst 16585 16597 16586 16614 16618
subst 16585 16586 16349 16596 16619
* 16584 16513
refl 16621
law 16622
subst 16583 16584 16349 16620 16623
subst 15884 16514 16351 16581 16624
subst 15884 16351 15892 16511 16625
subst 15884 15892 15895 16348 16626
subst 15880 193 5 4917 16627
mp 15873 15874 16628
intro 16629
mp 15870 1914 16630
intro 16631
gen 16632
mp 196 4903 16633
intro 16634
dne 16635
intro 16636
gen 16637
mp 405 15864 16638
intro 16639
spec 198 1 1914
mp 192 16641 4839
intro 16642
gen 16643
mp 396 16640 16644
intro 16645
imp 383 89
all 16647
= 11315 17
imp 16649 89
all 16650
imp 16651 89
imp 16652 89
imp 673 16653
imp 16654 89
imp 16655 89
all 16656
imp 16657 89
* 193 5
spec 373 16659 1914
spec 16658 17 16660
imp 681 89
all 16662
imp 16663 89
spec 16662 1 1914
imp 11322 681
* 438 1
+ 16667 5
= 16668 569
imp 16669 89
all 16670
imp 16671 89
imp 16672 89
imp 9131 16673
imp 16674 89
imp 16675 9140
all 16676
= 376 576
imp 16678 89
all 16679
imp 16680 89
imp 16681 89
imp 242 16682
imp 16683 89
= 576 244
imp 16685 89
all 16686
imp 16687 89
imp 16688 89
imp 242 16689
imp 16690 89
imp 16684 16691
all 16692
all 16693
spec 387 112 1914
spec 16694 17 16695
spec 16677 5 16696
spec 16666 1 16697
mp 383 16698 1914
mp 251 16665 16699
intro 16700
mp 16664 1914 16701
intro 16702
gen 16703
mp 16648 16661 16704
intro 16705
dne 16706
gen 16707
gen 16708
gen 16709
mp 394 16646 16710
intro 16711
mp 382 1914 11461
intro 16713
dne 16714
mp 242 1914 16715
mp 380 1914 1914
intro 16717
intro 16718
mp 382 1914 16719
intro 16720
dne 16721
spec 521 1 1914
= 1 11474
subst 16724 376 127 1914 11482
subst 4548 376 244 11483 16725
mp 245 16723 16726
intro 16727
mp 523 1914 16728
intro 16729
gen 16730
mp 379 16722 16731
intro 16732
dne 16733
mp 248 16716 16734
intro 16735
intro 16736
gen 16737
gen 16738
gen 16739
gen 16740
mp 388 16712 16741
intro 16742
= 362 168
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 360 16748
imp 16749 89
imp 16750 89
all 16751
imp 16752 89
imp 372 16753
all 16754
= 4922 0
imp 16756 89
all 16757
imp 16758 89
imp 16759 89
imp 4921 16760
imp 16761 89
imp 16762 89
all 16763
imp 16764 89
ind 372
+ 58 0
= 16767 0
imp 16768 89
all 16769
imp 16770 89
imp 16771 89
imp 293 16772
imp 16773 89
spec 16763 0 1914
mp 293 1914 15119
* 193 0
+ 16777 0
= 16778 0
spec 16769 0 1914
* 6 0
+ 16781 0
= 16782 1
mul0 193
law 16784
add0 16777
law 16786
subst 16783 16777 0 16785 16787
mp 16779 16780 16788
intro 16789
mp 16771 16776 16790
intro 16791
mp 16774 16775 16792
intro 16793
mp 16765 16766 16794
+ 628 5
= 16796 356
imp 16797 89
all 16798
imp 16799 89
imp 16800 89
imp 4937 16801
imp 16802 89
imp 16803 89
all 16804
imp 16805 89
mp 366 1914 1914
intro 16807
intro 16808
mp 368 1914 16809
intro 16810
dne 16811
+ 11514 5
= 16813 618
imp 16814 89
all 16815
imp 16816 89
imp 16817 89
imp 4952 16818
imp 16819 89
imp 16820 89
all 16821
imp 16822 89
= 6 356
imp 16824 89
= 9355 618
imp 16826 89
all 16827
imp 16828 89
+ 628 168
= 16830 356
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 16829 16835
imp 16836 89
spec 16821 6 1914
imp 6122 89
= 9360 5
imp 16840 89
all 16841
imp 16842 89
imp 16839 16843
imp 4709 16844
spec 210 6 1914
spec 16845 356 16846
mp 10653 16847 1914
mp 16825 16848 1914
mp 16829 1914 16849
+ 361 6
= 16851 168
spec 16832 1 1914
+ 625 168
= 16854 1
s 362
s 11504
= 16857 193
refl 16856
law 16859
subst 16858 362 17 1914 16860
addS 361 5
law 16862
subst 16855 16856 168 16861 16863
mp 16852 16853 16864
intro 16865
mp 16834 16850 16866
intro 16867
mp 16837 16838 16868
intro 16869
mp 16823 1914 16870
intro 16871
+ 628 0
= 16873 356
imp 16874 89
all 16875
imp 16876 89
imp 16877 89
imp 4503 16878
imp 16879 89
spec 16821 0 1914
spec 293 112 1914
mp 4503 1914 16882
* 356 193
+ 16884 0
= 16885 168
spec 16875 193 1914
+ 11928 0
= 16888 1
+ 361 356
= 11773 1
+ 64 1
+ 64 168
= 16892 16893
= 1 618
subst 5624 6 356 1914 5626
subst 16895 356 6 16896 6016
+ 58 6
refl 16898
law 16899
subst 16894 6 356 16897 16900
subst 16891 16851 168 16864 16901
mulS 356 1
law 16903
add0 16884
law 16905
subst 16889 16884 16890 16904 16906
subst 16889 16890 168 16902 16907
mp 16886 16887 16908
intro 16909
mp 16877 16883 16910
intro 16911
mp 16880 16881 16912
intro 16913
mp 16823 1914 16914
intro 16915
mp 16825 16872 16916
intro 16917
dne 16918
mp 16823 1914 16919
intro 16920
gen 16921
mp 365 16812 16922
intro 16923
dne 16924
intro 16925
mp 368 1914 11664
intro 16927
dne 16928
mp 360 16926 16929
mp 16806 1914 16930
intro 16931
gen 16932
mp 371 1914 16933
intro 16934
dne 16935
intro 16936
gen 16937
mp 16755 16795 16938
gen 16939
mp 374 16743 16940
intro 16941
= 8 356
imp 16943 89
all 16944
imp 16945 89
imp 16946 341
imp 302 16947
all 16948
imp 16949 345
imp 16950 89
imp 16951 89
imp 302 16952
imp 16953 89
imp 16954 89
all 16955
imp 16956 89
imp 353 16957
all 16958
= 8 0
imp 16960 89
all 16961
imp 16962 89
imp 16963 341
imp 302 16964
all 16965
imp 16966 200
imp 16967 89
imp 16968 89
imp 302 16969
imp 16970 89
imp 16971 89
all 16972
imp 16973 89
ind 353
= 59 168
imp 16976 89
all 16977
imp 16978 89
imp 16963 16979
imp 302 16980
all 16981
imp 102 89
imp 16982 16983
imp 16984 89
imp 16985 89
imp 293 16986
imp 16987 89
spec 16972 193 1914
= 289 0
imp 16990 89
all 16991
imp 16992 89
spec 181 0 1914
spec 2613 1 2614
spec 2612 0 16995
mp 302 16996 1914
mp 16963 16997 1914
mp 16993 16994 16998
intro 16999
dne 17000
intro 17001
intro 17002
gen 17003
mp 16982 1914 17004
mp 102 17005 11297
intro 17006
mp 16985 16776 17007
intro 17008
mp 16988 16989 17009
intro 17010
mp 16974 16975 17011
= 8 618
imp 17013 89
all 17014
imp 17015 89
imp 17016 341
imp 302 17017
all 17018
imp 17019 5180
imp 17020 89
imp 17021 89
imp 302 17022
imp 17023 89
imp 17024 89
all 17025
imp 17026 89
* 5 168
= 289 17028
imp 17029 89
all 17030
imp 17031 89
* 17 356
= 59 17033
imp 17034 89
all 17035
imp 17036 89
imp 16946 17037
imp 302 17038
all 17039
= 113 17028
imp 17041 89
all 17042
imp 17043 89
imp 17044 89
imp 17040 17045
imp 17046 89
imp 17047 89
imp 17032 17048
imp 17049 89
spec 17025 16326 1914
spec 308 6 6873
mp 302 17052 1914
spec 293 5 1914
mp 4859 17053 17054
mp 17032 1914 17055
imp 5624 89
= 70 112
imp 17058 89
all 17059
imp 17060 89
= 70 148
imp 17062 89
all 17063
imp 17064 89
imp 17061 17065
spec 322 1 1914
spec 321 5 17067
spec 17066 168 17068
imp 421 473
imp 302 17070
spec 17071 1 1914
mp 302 17072 1914
spec 324 17 14431
spec 209 168 12021
mp 16946 17075 1914
mp 17057 17076 1914
mp 360 17074 17077
mp 337 17073 17078
mp 341 17069 17079
mp 17037 1914 17080
intro 17081
= 64 17028
spec 17035 5 1914
= 4249 17033
subst 4834 1 168 1914 4836
* 1 356
= 361 17087
spec 66 168 1914
spec 17088 5 17089
subst 17085 168 1 17086 17090
mp 17083 17084 17091
intro 17092
mp 17037 1914 17093
intro 17094
mp 17057 17082 17095
intro 17096
dne 17097
intro 17098
intro 17099
gen 17100
mp 17040 1914 17101
= 8 17028
imp 17103 89
all 17104
imp 17105 89
spec 8907 1 8908
spec 12173 16326 17107
mp 121 17108 1914
spec 332 1 1914
spec 331 6 17110
mp 4859 17111 17054
mp 17106 17109 17112
mp 17044 17102 17113
intro 17114
mp 17047 17056 17115
intro 17116
mp 17050 17051 17117
intro 17118
intro 17119
mp 121 1914 1914
intro 17121
intro 17122
mp 346 1914 17123
intro 17124
dne 17125
mp 121 17120 17126
intro 17127
mp 344 1914 1914
intro 17129
intro 17130
mp 346 1914 17131
intro 17132
dne 17133
mp 344 17128 17134
intro 17135
mp 347 1914 1914
intro 17137
intro 17138
mp 349 1914 17139
intro 17140
dne 17141
mp 347 17136 17142
intro 17143
mp 349 1914 10619
intro 17145
dne 17146
mp 302 17144 17147
intro 17148
mp 350 17149 1914
mp 17027 1914 17150
intro 17151
gen 17152
mp 352 1914 17153
intro 17154
dne 17155
intro 17156
gen 17157
mp 16959 17012 17158
gen 17159
mp 355 16942 17160
intro 17161
+ 5890 1
= 17163 69
imp 17164 89
all 17165
imp 17166 89
= 25 5890
imp 17168 89
all 17169
imp 17170 89
= 113 3883
imp 17172 89
all 17173
imp 17174 89
+ 3883 1
= 17176 5
imp 17177 89
all 17178
imp 17179 89
imp 17180 121
imp 17175 17181
spec 12174 12686 12175
spec 17182 59 17183
= 5 12686
spec 12028 12686 12029
= 1 5890
refl 12686
law 17188
subst 17187 12686 5 7404 17189
mp 17185 17186 17190
mp 17171 17184 17191
= 17176 148
imp 17193 89
all 17194
imp 17195 89
imp 302 17196
imp 2864 17197
= 147 1533
imp 17199 89
all 17200
imp 17201 89
imp 108 17202
imp 3821 17203
all 17204
= 4108 148
imp 17206 89
all 17207
imp 17208 89
imp 108 17209
imp 4543 17210
all 17211
all 17212
spec 157 5 1914
spec 17213 5 17214
spec 17205 51 17215
spec 17198 1 17216
mp 2802 17217 2958
mp 302 17218 1914
mp 17167 17192 17219
intro 17220
gen 17221
gen 17222
mp 333 17162 17223
intro 17224
+ 6126 1
= 17226 1926
imp 17227 89
all 17228
imp 17229 89
= 7725 18
imp 17231 89
all 17232
imp 17233 89
imp 17234 2900
all 17235
spec 166 5 1914
spec 17236 1 17237
spec 164 51 17238
= 169 1926
imp 17240 89
all 17241
imp 17242 89
= 17226 168
imp 17244 89
all 17245
imp 17246 89
+ 2663 1
= 17248 356
imp 17249 89
all 17250
imp 17251 89
= 17248 5
imp 17253 89
all 17254
imp 17255 89
imp 4709 17256
imp 17252 17257
+ 2668 1
= 17259 17
imp 17260 89
all 17261
imp 17262 89
= 17259 5
imp 17264 89
all 17265
imp 17266 89
imp 108 17267
imp 17263 17268
all 17269
spec 125 1926 1914
spec 17270 6 17271
spec 17258 1755 17272
= 1926 6
imp 6128 17256
spec 110 1926 1914
spec 17275 6 17276
subst 5624 6 3878 6143 5626
subst 6128 3878 6 17278 6125
mp 17274 17277 17279
mp 17247 17273 17280
= 7 1926
imp 17282 89
all 17283
imp 17284 89
imp 186 4709
imp 4556 17286
spec 5831 193 5833
spec 17287 1755 17288
mp 173 17289 1914
= 193 1755
imp 1925 186
spec 110 193 1914
spec 17292 1755 17293
mp 17291 17294 1949
mp 17285 17290 17295
mp 17243 17281 17296
mp 17230 17239 17297
intro 17298
gen 17299
gen 17300
mp 326 17225 17301
intro 17302
= 3891 406
imp 17304 89
all 17305
imp 17306 89
* 112 64
= 17308 69
spec 17305 64 1914
* 127 5993
= 17311 1
* 311 5
* 1533 17
= 17314 4249
refl 17313
law 17316
subst 17315 311 17 1914 17317
= 1 17314
spec 7608 5 7614
subst 17319 17313 17308 17320 17317
subst 17312 17313 69 17318 17321
mp 17309 17310 17322
intro 17323
mp 17307 1914 17324
intro 17325
gen 17326
mp 314 1914 17327
intro 17328
dne 17329
intro 17330
gen 17331
gen 17332
gen 17333
mp 323 17303 17334
intro 17335
+ 14716 1
= 17337 69
imp 17338 89
all 17339
imp 17340 89
= 289 14716
imp 17342 89
all 17343
imp 17344 89
= 17337 5
imp 17346 89
all 17347
imp 17348 89
imp 17349 302
imp 17345 17350
spec 2613 14716 2614
spec 17351 59 17352
= 51 14716
= 51 1
imp 17355 302
spec 110 51 1914
spec 17356 14716 17357
= 1 14716
refl 14716
law 17360
subst 17359 14716 51 14731 17361
mp 17354 17358 17362
mp 17345 17353 17363
= 17337 148
imp 17365 89
all 17366
imp 17367 89
imp 302 17368
imp 550 17369
= 12223 1533
imp 17371 89
all 17372
imp 17373 89
imp 108 17374
imp 417 17375
all 17376
spec 12238 5 12239
spec 17377 51 17378
spec 17370 1 17379
mp 298 17380 1914
mp 302 17381 1914
mp 17341 17364 17382
intro 17383
intro 17384
gen 17385
gen 17386
mp 310 17336 17387
intro 17388
gen 4865
mp 294 17389 17390
intro 17391
= 51 225
imp 17393 89
all 17394
imp 17395 89
imp 17396 89
imp 223 17397
imp 17398 89
= 51 244
imp 17400 89
all 17401
imp 17402 89
imp 17403 89
imp 242 17404
imp 17405 89
s 7594
+ 17407 1
= 17408 258
imp 17409 89
all 17410
imp 17411 89
+ 263 7594
= 51 17413
imp 17414 89
all 17415
imp 17416 89
imp 17417 89
imp 17412 17418
imp 17419 89
imp 17406 17420
imp 236 17421
all 17422
all 17423
imp 17399 89
imp 17424 17425
imp 17426 89
imp 17427 89
imp 17399 17428
imp 17429 89
imp 17430 89
all 17431
imp 17432 89
spec 285 51 1914
s 14716
= 217 17435
imp 17436 89
all 17437
imp 17438 89
* 1 17435
+ 17440 51
= 51 17441
imp 17442 89
all 17443
imp 17444 89
imp 17445 89
imp 17439 17446
imp 17447 89
* 168 51
s 17449
= 7 17450
imp 17451 89
all 17452
imp 17453 89
* 1 17450
+ 17455 5
= 51 17456
imp 17457 89
all 17458
imp 17459 89
imp 17460 89
imp 17454 17461
imp 17462 89
s 13277
+ 17464 1
* 256 51
s 17466
= 17465 17467
imp 17468 89
all 17469
imp 17470 89
* 1 17467
+ 17472 13277
= 51 17473
imp 17474 89
all 17475
imp 17476 89
imp 17477 89
imp 17471 17478
imp 17479 89
imp 17463 17480
imp 236 17481
all 17482
all 17483
imp 17448 89
imp 17484 17485
imp 17486 89
imp 17487 89
imp 17448 17488
imp 17489 89
spec 17431 51 1914
+ 216 0
= 17492 17435
spec 17437 0 1914
= 17492 1
+ 51 51
= 1 17435
= 17435 1
= 1 17496
= 17496 1
+ 51 0
s 17501
= 17502 193
add0 51
law 17504
refl 17502
law 17506
subst 17503 17501 51 17505 17507
addS 51 0
law 17509
subst 17500 17502 216 17508 17510
refl 17496
law 17512
subst 17499 17496 216 17511 17513
= 17435 193
refl 17435
law 17516
subst 17515 14716 51 14731 17517
subst 17498 216 17496 17514 17518
subst 17497 17435 17496 17519 17517
+ 17496 0
add0 17496
law 17522
= 17492 1934
refl 17492
law 17525
subst 17524 216 17496 17514 17526
subst 17495 17521 17496 17523 17527
subst 17495 17496 17435 17520 17528
mp 17493 17494 17529
intro 17530
mp 17439 1914 17531
* 0 17435
+ 17533 51
= 51 17534
spec 17443 0 1914
= 1 17534
= 17534 1
+ 0 51
spec 3 51 1914
= 17534 1755
= 17533 1
* 0 17496
spec 49 17496 1914
= 17533 48
refl 17533
law 17546
subst 17545 17435 17496 17519 17547
subst 17542 17543 0 17544 17548
refl 17534
law 17550
subst 17541 17533 0 17549 17551
subst 17538 17539 51 17540 17552
subst 17537 17534 51 17553 17551
mp 17535 17536 17554
intro 17555
mp 17445 17532 17556
intro 17557
mp 17448 1914 17558
mp 17484 1914 10703
mp 17448 17560 17558
intro 17561
mp 17487 17559 17562
intro 17563
mp 17490 17491 17564
intro 17565
mp 17433 17434 17566
intro 17567
gen 17568
mp 288 17392 17569
intro 17570
spec 5831 1 5833
spec 5192 5 17572
spec 9638 1 9639
mp 108 17574 1914
mp 187 17575 1914
mp 186 17573 17576
mp 204 17577 1914
mp 6527 6528 17578
intro 17579
dne 17580
intro 17581
intro 17582
gen 17583
gen 17584
mp 215 17571 17585
intro 17586
mp 192 16641 1914
spec 1386 1 1914
+ 618 5
= 17590 1
= 1 133
refl 135
law 17593
subst 17592 135 17 1914 17594
subst 1481 17 135 17595 4876
= 17590 128
+ 51 5874
+ 112 193
+ 127 6
= 1 17600
= 17600 1
+ 127 3878
= 17603 1
+ 51 6068
= 17605 289
spec 2665 1 2666
refl 7707
law 17608
subst 17606 113 5874 17607 17609
+ 127 289
+ 51 128
= 17611 17612
spec 13068 51 13069
spec 17613 1 17614
subst 17604 7707 17598 17610 17615
= 17600 128
refl 17599
law 17618
subst 17617 193 289 1948 17619
subst 17602 7706 17598 17616 17620
subst 17601 17599 17598 17621 17619
+ 2622 1
+ 3343 5
= 17624 1
+ 3343 1
= 17626 17612
spec 14598 112 14599
spec 17627 1 17628
subst 17625 7707 17598 17610 17629
= 17590 13
refl 722
law 17632
subst 17631 356 2622 2687 17633
subst 17591 17623 17598 17630 17634
subst 17591 17598 17599 17622 17635
subst 17597 193 5 4917 17636
subst 17591 135 17 17596 17637
mp 5187 17589 17638
intro 17639
mp 1388 1914 17640
intro 17641
gen 17642
mp 196 17588 17643
intro 17644
dne 17645
mp 5190 1914 17646
intro 17647
= 112 113
subst 17649 0 1 4837 7441
subst 4304 25 5 1914 17650
mp 37 1914 17651
intro 17652
dne 17653
mp 5190 1914 17654
intro 17655
mp 192 17648 17656
intro 17657
dne 17658
mp 5190 1914 17659
intro 17660
gen 17661
mp 107 1914 17662
intro 17663
dne 17664
intro 17665
intro 17666
gen 17667
gen 17668
mp 211 17587 17669
intro 17670
= 8 168
imp 17672 89
all 17673
imp 17674 89
imp 894 17675
all 17676
imp 206 17677
all 17678
imp 97 89
imp 17680 16963
all 17681
ind 206
mp 97 1914 4772
intro 17684
dne 17685
intro 17686
gen 17687
mp 17682 17683 17688
= 25 356
imp 17690 89
all 17691
imp 17692 89
spec 175 1 1914
spec 174 17 17694
imp 5180 421
spec 17696 1 1914
mp 121 6349 1914
subst 3059 193 5 4917 17698
mp 5190 1914 17699
intro 17700
mp 345 17697 17701
mp 337 17695 17702
subst 17016 193 5 4917 17703
mp 17693 1914 17704
intro 17705
gen 17706
mp 196 17588 17707
intro 17708
dne 17709
mp 17675 1914 17710
intro 17711
spec 97 6 1914
subst 16946 0 1 4837 17713
mp 17675 1914 17714
intro 17715
mp 192 17712 17716
intro 17717
dne 17718
intro 17719
gen 17720
intro 17721
gen 17722
mp 17679 17689 17723
mp 207 17671 17724
intro 17725
= 193 0
imp 17727 89
= 6 193
imp 17729 89
all 17730
imp 17731 89
imp 17728 17732
imp 198 17733
all 17734
= 0 0
imp 17736 89
= 0 193
imp 17738 89
all 17739
imp 17740 89
imp 17737 17741
ind 198
mp 17736 1914 4220
intro 17744
dne 17745
intro 17746
mp 17742 17743 17747
= 193 193
spec 17730 1 1914
refl 193
law 17751
mp 17749 17750 17752
intro 17753
intro 17754
intro 17755
gen 17756
mp 17735 17748 17757
mp 199 17726 17758
intro 17759
mp 186 17573 1914
spec 110 1 1914
spec 109 5 17762
subst 1500 5 1 1914 4827
mp 4834 17763 17764
mp 204 17761 17765
mp 6527 6528 17766
intro 17767
intro 17768
gen 17769
gen 17770
mp 190 17760 17771
intro 17772
nz 1
law 17774
+ 5 193
= 17776 1936
+ 1 6
= 17778 1934
= 6 0
imp 17779 17780
+ 1 168
= 17782 13
= 168 5
imp 17783 17784
all 17785
spec 46 193 1914
spec 17786 0 17787
spec 17781 5 17788
+ 17 6
= 17790 1
= 1 6129
refl 1936
law 17793
subst 17792 1936 5 6133 17794
subst 15137 5 1936 17795 1914
+ 17 3878
= 17797 1
+ 17 289
= 17799 15146
spec 12912 51 12913
spec 17800 1 17801
subst 17798 14081 15134 15144 17802
= 17790 25
refl 17776
law 17805
subst 17804 193 289 1948 17806
subst 17791 14080 15134 17803 17807
subst 17791 15134 7 15156 17808
subst 17791 7 1936 17796 17809
mp 17777 17789 17810
mp 17727 17775 17811
mp 89 1914 17812
intro 17813
gen 17814
mp 179 1914 17815
intro 17816
dne 17817
intro 17818
gen 17819
mp 182 17773 17820
intro 17821
spec 4554 1 1914
= 6214 193
= 1 135
refl 25
law 17826
subst 17825 25 5 1914 17827
subst 1500 5 25 17828 4827
= 6214 1
+ 51 42
s 25
= 1 6215
= 6215 1
+ 42 51
+ 5 112
+ 17836 51
= 17837 1
+ 1 1695
spec 14082 17 14084
+ 1 6126
+ 5 2663
= 17842 8
refl 17841
law 17844
subst 17843 6126 1695 7682 17845
+ 17836 1
= 17847 12910
spec 22 17 12635
spec 17848 51 17849
subst 17838 17841 17839 17846 17850
subst 17838 17839 17831 17840 17851
s 42
= 1 17837
+ 42 0
s 17855
+ 17836 0
s 17857
= 17858 193
add0 42
law 17860
refl 17856
law 17862
subst 17859 17855 42 17861 17863
addS 42 0
law 17865
subst 17838 17856 17853 17864 17866
refl 17835
law 17868
subst 17854 17835 17853 17867 17869
= 6215 193
spec 5887 1 5888
refl 17832
law 17873
subst 17871 25 42 17872 17874
subst 17834 17853 17835 17870 17875
subst 17834 17835 17831 17852 17876
subst 17833 17832 17831 17877 17874
+ 2622 5
= 17879 1
+ 51 135
= 17881 289
refl 15146
law 17883
subst 17882 25 42 17872 17884
= 17623 7707
spec 14598 17 14599
spec 17886 1 17887
subst 17880 15146 17831 17885 17888
= 6214 13
refl 169
law 17891
subst 17890 168 1695 7695 17892
subst 17830 15145 17831 17889 17893
subst 17830 17831 17832 17878 17894
subst 17824 25 5 17829 17895
mp 170 17823 17896
intro 17897
mp 4556 1914 17898
intro 17899
gen 17900
mp 107 1914 17901
intro 17902
dne 17903
intro 17904
gen 17905
gen 17906
mp 176 17822 17907
intro 17908
spec 130 1 1914
+ 113 5
= 17911 18
= 7725 113
= 6068 112
imp 17913 17914
= 10186 8
= 10185 5
imp 17916 17917
all 17918
spec 40 113 1914
spec 17919 17 17920
spec 17915 5 17921
+ 6068 17
= 17923 1
+ 1 17836
+ 133 5
= 1 17926
= 17926 1
+ 7655 5
= 17929 1
+ 5 5874
spec 32 112 12928
+ 17 6068
= 17933 25
refl 12910
law 17935
subst 17934 113 5874 17607 17936
+ 7655 1
+ 17 128
= 17938 17939
spec 12592 112 12593
spec 17940 1 17941
subst 17930 12910 17931 17937 17942
subst 17930 17931 17925 17932 17943
= 17926 13
spec 2665 5 2666
refl 159
law 17947
subst 17945 135 17836 17946 17948
subst 17928 17847 17925 17944 17949
subst 17927 159 17925 17950 17948
+ 5874 5
+ 5 127
+ 17953 17
= 17954 1
+ 1 135
+ 5 133
= 17957 8
refl 17956
law 17959
subst 17958 135 17836 17946 17960
+ 17953 1
= 17962 7710
spec 22 112 12635
spec 17963 5 17964
subst 17955 17956 17925 17961 17965
= 17923 42
refl 17911
law 17968
subst 17967 113 5874 17607 17969
subst 17924 17952 17925 17966 17970
subst 17924 17925 159 17951 17971
subst 17924 159 18 1914 17972
mp 17912 17922 17973
mp 114 17910 17974
intro 17975
mp 132 1914 17976
intro 17977
gen 17978
mp 162 1914 17979
intro 17980
dne 17981
intro 17982
gen 17983
gen 17984
gen 17985
mp 167 17909 17986
intro 17987
= 3945 146
imp 17989 89
all 17990
imp 17991 89
+ 7512 1
= 17993 1163
imp 17994 89
all 17995
imp 17996 89
+ 13277 3891
+ 1163 17998
= 17999 146
spec 17995 17998 1914
+ 9166 64
+ 7512 18002
= 18003 1113
= 1 12479
refl 532
law 18006
subst 18005 532 127 1914 18007
subst 4120 127 532 18008 4677
* 12479 5
+ 9166 18010
+ 7512 18011
* 12479 1
= 18012 18013
= 1 6068
refl 113
law 18016
subst 18015 113 17 1914 18017
subst 1481 17 113 18018 4876
= 18012 1
+ 13277 854
+ 4734 18021
+ 64 18022
* 532 113
* 12479 6068
= 1 18025
= 18025 1
+ 5 252
* 18028 5874
+ 17 569
* 18030 17953
= 18031 1
+ 64 13277
+ 4734 854
+ 18033 18034
+ 5993 9166
+ 992 9074
+ 18036 18037
= 18038 1
+ 13277 18034
+ 64 18040
+ 9166 18037
+ 5993 18042
= 18043 6002
+ 9166 12562
+ 992 14583
= 18045 18046
spec 15561 4734 15562
spec 18047 854 18048
refl 18041
law 18050
subst 18044 18040 18022 18049 18051
+ 18036 1
+ 5993 14583
= 18053 18054
spec 13426 13277 13427
spec 18055 18034 18056
subst 18039 18041 18023 18052 18057
* 5 5874
* 252 5874
+ 18059 18060
* 17 17953
* 569 17953
+ 18062 18063
= 18064 1
+ 18033 18060
+ 18036 18063
= 18067 18053
= 18063 1
+ 3911 1163
+ 3978 7512
= 18071 1
+ 4734 1163
+ 992 7512
= 18074 12562
spec 2963 112 13138
refl 18073
law 18077
subst 18075 1163 854 18076 18078
+ 1 7512
= 18071 18080
refl 18070
law 18082
subst 18081 3911 4734 13139 18083
subst 18072 18073 18034 18079 18084
* 569 8
+ 3978 2749
= 18086 18087
* 576 8
+ 2727 2968
= 18089 18090
all 18091
spec 74 252 1914
spec 18092 1 18093
spec 18088 112 18094
subst 18069 18070 18034 18085 18095
refl 18066
law 18097
subst 18068 18060 18034 18096 18098
+ 1 18063
= 18064 18100
= 18062 1
+ 59 13277
+ 69 9166
= 18104 15403
refl 18103
law 18106
subst 18105 59 64 14639 18107
spec 12702 1 12703
spec 72 112 18109
subst 18102 18103 18033 18108 18110
refl 18061
law 18112
subst 18101 18059 18033 18111 18113
subst 18065 18066 18035 18099 18114
* 18030 1
+ 70 2749
= 18116 18117
* 135 1
+ 311 59
= 18119 18120
all 18121
spec 80 5 1914
spec 18122 252 18123
spec 18118 5874 18124
subst 18032 18061 18035 18115 18125
subst 18032 18035 18023 18058 18126
* 18028 113
* 18030 6068
= 18129 18116
refl 18128
law 18131
subst 18130 113 5874 17607 18132
* 1 6068
= 18025 18134
spec 12792 5 12793
refl 18024
law 18137
subst 18135 532 18028 18136 18138
subst 18027 18128 18029 18133 18139
subst 18027 18029 18023 18127 18140
subst 18026 18024 18023 18141 18138
+ 4734 13277
+ 64 18143
+ 854 18144
+ 992 9166
+ 5993 18146
+ 9074 18147
= 18148 1
+ 854 18143
+ 64 18150
+ 9074 18146
+ 5993 18152
= 18153 6002
= 18152 1
+ 854 13277
+ 4734 18156
+ 9074 9166
+ 992 18158
= 18159 12562
+ 9074 1
+ 1 9074
= 18161 18162
spec 15 854 1914
spec 18163 13277 18164
refl 18157
law 18166
subst 18160 18156 18021 18165 18167
+ 9074 12562
+ 992 18161
= 18169 18170
+ 9101 8
+ 9101 1
+ 5 18173
= 18172 18174
all 18175
spec 34 854 1914
spec 18176 4734 18177
spec 18171 13277 18178
subst 18155 18157 18022 18168 18179
refl 18151
law 18181
subst 18154 18150 18022 18180 18182
+ 9074 6002
+ 5993 18161
= 18184 18185
spec 18176 64 18177
spec 18186 18143 18187
subst 18149 18151 18023 18183 18188
* 532 1
+ 13277 18190
+ 854 18191
+ 9074 18011
= 18193 18161
= 18011 1
+ 64 4734
+ 13277 18196
+ 5993 992
+ 9166 18198
= 18199 1
+ 13277 4734
+ 64 18201
+ 9166 992
+ 5993 18203
= 18204 6002
spec 15404 4734 15405
refl 18202
law 18207
subst 18205 18201 18143 18206 18208
+ 9166 6002
= 18210 18054
spec 15561 64 15562
spec 18211 4734 18212
subst 18200 18202 18144 18209 18213
= 18011 14583
= 18010 1
* 18028 1
* 18030 5
= 18218 1
+ 59 3911
+ 69 3978
= 18221 1
+ 64 3911
+ 5993 3978
= 18224 6002
refl 18223
law 18226
subst 18225 3911 4734 13139 18227
= 18221 13143
refl 18220
law 18230
subst 18229 59 64 14639 18231
subst 18222 18223 18196 18228 18232
spec 18118 1 18124
subst 18219 18220 18196 18233 18234
= 18010 64
refl 18190
law 18237
subst 18236 532 18028 18136 18238
subst 18216 18217 18196 18235 18239
refl 18191
law 18241
subst 18215 18190 18196 18240 18242
subst 18195 18197 18144 18214 18243
refl 18192
law 18245
subst 18194 18191 18144 18244 18246
+ 1 18011
= 18012 18248
+ 1163 18191
refl 18250
law 18251
subst 18249 1163 854 18076 18252
subst 18020 18192 18145 18247 18253
subst 18020 18145 18023 18189 18254
subst 18020 18023 18024 18142 18255
subst 18014 113 17 18019 18256
subst 18004 532 127 18009 18257
mp 18000 18001 18258
intro 18259
mp 17997 1914 18260
intro 18261
gen 18262
mp 116 1914 18263
intro 18264
dne 18265
mp 17992 1914 18266
intro 18267
gen 18268
mp 131 1914 18269
intro 18270
dne 18271
intro 18272
intro 18273
gen 18274
gen 18275
gen 18276
gen 18277
mp 158 17988 18278
intro 18279
+ 6183 1
= 18281 133
imp 18282 89
all 18283
imp 18284 89
+ 1166 1
= 18286 6183
imp 18287 89
all 18288
imp 18289 89
+ 6183 8
= 18291 133
spec 18288 8 1914
+ 1166 18
= 18294 5874
+ 12479 1
= 18294 18296
= 18294 1
+ 5 7702
+ 1 18299
+ 532 113
+ 12479 6068
= 1 18302
= 18302 1
+ 18028 5874
+ 18030 17953
= 18306 1
+ 1 7702
+ 5 18308
spec 32 7702 12928
+ 252 5874
+ 5 18311
+ 569 17953
+ 17 18313
= 18314 25
= 18313 1
+ 1 6183
+ 5 1166
= 18318 8
spec 12792 112 12793
refl 18317
law 18321
subst 18319 6183 7702 18320 18322
+ 576 8
+ 5 1662
= 18324 18325
all 18326
spec 34 252 1914
spec 18327 1 18328
spec 7675 112 18329
subst 18316 18317 18308 18323 18330
refl 18312
law 18332
subst 18315 18311 18308 18331 18333
+ 18030 1
+ 17 1341
= 18335 18336
spec 12592 252 12593
spec 18337 5874 18338
subst 18307 18312 18309 18334 18339
subst 18307 18309 18300 18310 18340
+ 18028 113
+ 18030 6068
= 18343 18335
refl 18342
law 18345
subst 18344 113 5874 17607 18346
+ 1 6068
= 18302 18348
refl 18301
law 18350
subst 18349 532 18028 18136 18351
subst 18304 18342 18305 18347 18352
subst 18304 18305 18300 18341 18353
subst 18303 18301 18300 18354 18351
+ 7702 13
+ 1841 12644
= 18357 1
+ 1 18028
+ 112 18359
+ 5 18030
+ 127 18361
= 18362 1
+ 112 18028
+ 1 18364
+ 127 18030
+ 5 18366
= 18367 8
+ 127 25
= 18369 17939
spec 13068 5 13069
spec 18370 252 18371
refl 18365
law 18373
subst 18368 18364 18299 18372 18374
spec 7711 18028 13076
subst 18363 18365 18300 18375 18376
+ 252 13
+ 112 18378
+ 569 12644
+ 127 18380
= 18381 128
= 18380 1
+ 1 532
+ 5 12479
= 18385 8
refl 18384
law 18387
subst 18386 532 18028 18136 18388
spec 7675 5 18329
subst 18383 18384 18359 18389 18390
refl 18379
law 18392
subst 18382 18378 18359 18391 18393
+ 1841 1
+ 127 1341
= 18395 18396
= 5744 13065
all 18398
spec 23 112 1914
spec 18399 252 18400
spec 18397 13 18401
subst 18358 18379 18360 18394 18402
subst 18358 18360 18300 18377 18403
+ 7702 8
+ 1841 18
= 18406 18395
refl 18405
law 18408
subst 18407 8 13 12870 18409
+ 1 18
= 18294 18411
refl 18291
law 18413
subst 18412 6183 7702 18320 18414
subst 18298 18405 18356 18410 18415
subst 18298 18356 18300 18404 18416
subst 18298 18300 18301 18355 18417
subst 18297 113 17 18019 18418
subst 18295 532 127 18009 18419
mp 18292 18293 18420
intro 18421
mp 18290 1914 18422
intro 18423
gen 18424
mp 116 1914 18425
intro 18426
dne 18427
mp 18285 1914 18428
intro 18429
gen 18430
mp 131 1914 18431
intro 18432
dne 18433
intro 18434
intro 18435
gen 18436
gen 18437
gen 18438
gen 18439
mp 145 18280 18440
intro 18441
= 7709 17
spec 4541 8 1914
+ 252 18
= 18445 1
= 18445 13
= 1 10185
subst 18448 6068 112 1914 10303
refl 112
law 18450
subst 4058 112 6068 18449 18451
+ 1 17953
+ 10185 5
= 1 18454
= 18454 1
+ 10467 5
= 18457 1
+ 5 2664
spec 32 127 12928
+ 17 532
= 18461 25
spec 3382 1 3383
refl 7710
law 18464
subst 18462 128 2664 18463 18465
+ 10467 1
+ 17 1285
= 18467 18468
spec 12592 127 12593
spec 18469 1 18470
subst 18458 7710 18459 18466 18471
subst 18458 18459 18453 18460 18472
= 18454 13
spec 3382 5 3383
refl 7725
law 18476
subst 18474 6068 17953 18475 18477
subst 18456 17962 18453 18473 18478
subst 18455 7725 18453 18479 18477
+ 127 13
+ 252 12644
= 18482 1
+ 5 10185
= 18484 8
refl 18348
law 18486
subst 18485 6068 17953 18475 18487
spec 7676 1 7677
spec 13067 5 18489
subst 18483 18348 18453 18488 18490
= 18445 1285
refl 7709
law 18493
subst 18492 8 13 12870 18494
subst 18446 18481 18453 18491 18495
subst 18446 18453 7725 18480 18496
subst 18447 6068 112 18452 18497
subst 18446 113 17 18019 18498
mp 18443 18444 18499
intro 18500
mp 4543 1914 18501
intro 18502
gen 18503
mp 116 1914 18504
intro 18505
dne 18506
mp 2900 1914 18507
intro 18508
gen 18509
mp 116 1914 18510
intro 18511
dne 18512
intro 18513
intro 18514
gen 18515
gen 18516
gen 18517
mp 126 18442 18518
intro 18519
= 1936 1
spec 106 0 1914
= 6129 1
subst 18523 5 1 1914 6133
mp 18521 18522 18524
intro 18525
intro 18526
gen 18527
gen 18528
mp 111 18520 18529
intro 18530
= 1755 193
spec 100 51 1914
= 1 6
subst 18534 193 289 1948 17752
subst 1933 289 193 18535 1929
mp 18532 18533 18536
intro 18537
gen 18538
mp 103 18531 18539
intro 18540
spec 95 1 1914
mp 3 18542 4244
intro 18543
gen 18544
mp 98 18541 18545
intro 18546
= 1934 1
spec 90 0 1914
mp 18548 18549 1940
intro 18550
gen 18551
mp 93 18547 18552
intro 18553
* 69 193
* 5 193
* 17 18556
= 18555 18557
imp 84 18558
all 18559
* 59 0
* 1 0
* 5 18562
= 18561 18563
ind 84
* 69 0
= 18566 1
* 5 0
= 8927 70
= 1 18568
mul0 1
law 18571
refl 18562
law 18573
subst 18570 18562 0 18572 18574
refl 18568
law 18576
subst 18569 0 18562 18575 18577
= 1 8927
mul0 5
law 18580
subst 18579 18568 0 18581 18577
subst 4211 18568 18563 18578 18582
mul0 59
law 18584
subst 18567 0 18563 18583 18585
mp 18564 18565 18586
* 406 6
= 18588 1
+ 82 69
* 406 5
+ 18591 406
= 18592 1
+ 83 69
+ 15806 406
= 18595 1
+ 59 5
* 17 18597
+ 69 17
* 112 18599
= 18600 311
= 1 1415
mulS 5 1
law 18603
refl 18556
law 18605
subst 18602 18556 18597 18604 18606
refl 18598
law 18608
subst 18601 18597 18556 18607 18609
= 1 18600
* 112 1403
+ 15806 311
= 18612 18613
spec 5911 59 5912
spec 18614 5 18615
subst 18611 18598 18594 18616 18609
subst 18596 18598 18557 18610 18617
= 18592 6112
refl 18590
law 18620
subst 18619 82 83 1914 18621
subst 18593 18594 18557 18618 18622
mulS 69 1
law 18624
subst 18589 18590 18557 18623 18625
intro 18626
gen 18627
mp 18560 18587 18628
gen 18629
gen 18630
mp 87 18554 18631
intro 18632
* 1425 5
= 18634 1
* 1 18
* 5 1425
= 18637 1
+ 4249 64
+ 13277 5993
= 18640 1
+ 70 64
+ 148 5993
= 18643 1428
spec 66 1 1914
spec 65 5 18645
refl 18642
law 18647
subst 18644 64 59 18646 18648
= 18640 5994
spec 65 17 18645
refl 18639
law 18652
subst 18650 4249 70 18651 18653
subst 18641 18642 77 18649 18654
* 5 113
+ 13277 59
= 18656 18657
spec 73 17 12736
spec 18658 5 18659
subst 18638 18639 77 18655 18660
* 1425 1
* 1 1425
= 18662 18663
spec 66 18 1914
spec 18664 1 18665
subst 18635 18636 77 18661 18666
gen 18667
gen 18668
gen 18669
mp 81 18633 18670
intro 18671
* 17 17776
+ 69 5832
= 18673 18674
imp 72 18675
all 18676
* 5 1934
+ 59 18568
= 18678 18679
ind 72
* 17 1936
= 18682 1
= 69 1
+ 59 0
+ 69 0
= 18686 1403
refl 18685
law 18688
subst 18687 0 18568 18582 18689
= 1 18686
add0 59
law 18692
subst 18691 18685 59 18693 18689
subst 18684 18685 18679 18690 18694
= 18682 70
refl 18678
law 18697
subst 18696 1934 1 1940 18698
subst 18683 59 18679 18695 18699
mp 18680 18681 18700
* 112 17790
= 18702 1
* 17 9
s 18
* 112 18705
= 18706 1
+ 68 17
* 112 18
+ 18709 112
= 18710 1
+ 71 17
+ 406 148
+ 18713 112
= 18714 1
+ 69 5784
+ 406 5739
= 18717 1553
= 1 5803
mulS 17 1
law 18720
subst 18719 5832 5784 18721 5919
refl 18716
law 18723
subst 18718 5784 5832 18722 18724
+ 18713 1
+ 406 1428
= 18726 18727
+ 4308 1
+ 1523 8
= 18729 18730
all 18731
spec 23 69 1914
spec 18732 70 18733
spec 18728 17 18734
subst 18715 18716 18674 18725 18735
= 18710 5874
refl 18708
law 18738
subst 18737 68 71 1914 18739
subst 18711 18712 18674 18736 18740
mulS 17 8
law 18742
subst 18707 18708 18674 18741 18743
= 18702 311
addS 5 1
law 18746
refl 18673
law 18748
subst 18745 17776 9 18747 18749
subst 18703 18704 18674 18744 18750
intro 18751
gen 18752
mp 18677 18701 18753
gen 18754
gen 18755
mp 75 18672 18756
intro 18757
= 18556 16659
imp 65 18759
all 18760
= 18562 48
ind 65
= 18568 1
= 1 4247
spec 49 1 1914
refl 48
law 18767
subst 18765 48 0 18766 18768
subst 18764 0 48 18769 18572
mp 18762 18763 18770
= 1415 1
= 18599 1
+ 64 5
* 6 17
= 1 18775
spec 62 1 1914
spec 61 5 18777
refl 16659
law 18779
subst 18776 16659 18774 18778 18780
= 18599 42
refl 18597
law 18783
subst 18782 59 64 1914 18784
subst 18773 18774 16659 18781 18785
subst 18772 18597 16659 18786 18604
intro 18787
gen 18788
mp 18761 18771 18789
gen 18790
mp 67 18758 18791
intro 18792
* 6 193
+ 18556 193
= 18794 18795
imp 61 18796
all 18797
+ 18562 0
= 16777 18799
ind 61
= 16781 1
+ 18568 0
= 1 18803
add0 18562
law 18805
refl 18799
law 18807
subst 18804 18799 18562 18806 18808
subst 4211 18562 18799 18809 18575
subst 18802 0 18799 18810 16785
mp 18800 18801 18811
* 168 6
= 18813 1
+ 4569 168
= 18815 1
+ 60 6
+ 69 5
+ 18818 168
= 18819 1
+ 60 5
s 18821
+ 18818 17
s 18823
= 18824 1
+ 18597 1
s 18826
+ 18599 5
s 18828
= 18829 1
+ 18597 193
+ 18599 6
= 18832 17778
refl 18831
law 18834
subst 18833 18597 18556 18607 18835
= 1 18832
addS 18597 1
law 18838
subst 18837 18831 18827 18839 18835
subst 18830 18831 18795 18836 18840
= 18824 193
+ 18818 1
+ 1403 5
= 18843 18844
+ 502 1
+ 1553 5
= 18846 18847
all 18848
spec 29 59 1914
spec 18849 1 18850
spec 18845 5 18851
refl 18822
law 18853
subst 18842 18821 18826 18852 18854
subst 18825 18827 18795 18841 18855
addS 60 5
law 18857
subst 18820 18822 18795 18856 18858
= 18815 17782
subst 18860 58 60 1914 16900
subst 18816 18817 18795 18859 18861
mulS 6 1
law 18863
subst 18814 16898 18795 18862 18864
intro 18865
gen 18866
mp 18798 18812 18867
gen 18868
mp 63 18793 18869
intro 18870
* 51 193
= 18872 193
imp 56 18873
all 18874
* 51 0
= 18876 0
ind 56
mul0 51
law 18879
mp 18877 18878 18880
* 51 6
= 18882 1
+ 55 51
+ 218 51
= 18885 1
+ 55 0
s 18887
+ 218 0
s 18889
= 18890 1
s 55
= 219 193
refl 18892
law 18894
subst 18893 55 1 1914 18895
= 18890 193
add0 55
law 18898
refl 18888
law 18900
subst 18897 18887 55 18899 18901
subst 18891 18892 193 18896 18902
addS 55 0
law 18904
subst 18886 18888 193 18903 18905
mulS 51 1
law 18907
subst 18883 18884 193 18906 18908
intro 18909
gen 18910
mp 18875 18881 18911
mp 57 18871 18912
intro 18913
= 12686 1
+ 18562 1
+ 18568 5
= 18917 1
= 18917 13
refl 18916
law 18920
subst 18919 18562 0 18572 18921
subst 18918 2 1 4244 18922
mulS 1 0
law 18924
subst 18915 18916 1 18923 18925
gen 18926
mp 54 18914 18927
intro 18928
* 0 193
= 18930 0
imp 49 18931
all 18932
* 0 0
= 18934 0
ind 49
mul0 0
law 18937
mp 18935 18936 18938
* 0 6
= 18940 1
+ 48 0
+ 4247 0
= 18943 1
add0 48
law 18945
subst 18944 48 0 1914 18946
mulS 0 1
law 18948
subst 18941 18942 0 18947 18949
intro 18950
gen 18951
mp 18933 18939 18952
mp 50 18929 18953
intro 18954
= 113 25
imp 18956 8190
= 128 8
imp 18958 4322
all 18959
spec 40 17 1914
spec 18960 5 18961
spec 18957 1 18962
= 135 1
= 17836 1
spec 14 5 1928
subst 18965 13 8 18966 1914
subst 18964 42 8 18967 17872
mp 36 18963 18968
intro 18969
gen 18970
gen 18971
gen 18972
mp 47 18955 18973
intro 18974
+ 17 193
= 18976 17776
imp 18977 37
imp 38 18978
all 18979
= 1936 1934
imp 18981 104
ind 38
subst 18523 1934 1 1940 1914
subst 1540 1936 1 18984 17795
intro 18985
mp 18982 18983 18986
= 17832 9
inj 25 8
law 18989
+ 112 6
= 18991 1
subst 18992 17776 9 18747 1914
= 1 18991
addS 17 1
law 18995
refl 18976
law 18997
subst 18994 18976 17832 18996 18998
subst 17834 18976 9 18993 18999
mp 18988 18990 19000
mp 36 1914 19001
intro 19002
intro 19003
gen 19004
mp 18980 18987 19005
gen 19006
gen 19007
mp 41 18975 19008
intro 19009
+ 112 18
= 19011 1
+ 1425 5
= 19013 1
+ 12644 1
+ 17 112
+ 19016 1
= 19017 13343
spec 12592 17 12593
spec 19018 1 19019
= 19013 13
spec 5887 5 5888
refl 19
law 19023
subst 19021 18 12644 19022 19024
subst 19014 19015 31 19020 19025
= 1 19013
+ 1425 1
= 19028 13342
spec 7727 5 7728
spec 19029 1 19030
subst 19027 19 20 19031 19024
subst 19012 19 31 19026 19032
gen 19033
gen 19034
gen 19035
mp 35 19010 19036
intro 19037
+ 17 13
+ 135 17
= 1 19040
spec 7727 1 7728
spec 12591 5 19042
refl 26
law 19044
subst 19041 26 19039 19043 19045
= 19011 113
refl 20
law 19048
subst 19047 8 13 12870 19049
subst 19012 19039 26 19046 19050
subst 19014 20 26 19051 19031
gen 19052
gen 19053
gen 19054
mp 30 19038 19055
intro 19056
+ 18 193
+ 17 17776
= 19058 19059
imp 21 19060
all 19061
+ 8 0
+ 5 1934
= 19063 19064
ind 21
+ 18 0
= 19067 1
= 18 25
= 1 1936
refl 1934
law 19071
subst 19070 1934 1 1940 19072
refl 8
law 19074
subst 19069 1 1934 19073 19075
add0 8
law 19077
subst 19068 8 19064 19076 19078
mp 19065 19066 19079
+ 1425 6
= 19081 1
s 19
s 19013
= 19084 1
s 20
s 19011
= 19087 1
+ 17 9
+ 112 18705
= 19090 113
= 1 17790
subst 19092 17776 9 18747 17806
refl 19089
law 19094
subst 19091 9 17776 19093 19095
= 1 19090
addS 17 8
law 19098
subst 19097 19089 19086 19099 19095
subst 19088 19089 19059 19096 19100
= 19084 193
refl 19083
law 19103
subst 19102 19 20 1914 19104
subst 19085 19086 19059 19101 19105
addS 18 1
law 19107
subst 19082 19083 19059 19106 19108
intro 19109
gen 19110
mp 19062 19080 19111
gen 19112
gen 19113
mp 24 19057 19114
intro 19115
= 17776 15129
imp 14 19117
all 19118
= 1934 2
ind 14
+ 0 5
= 1 19122
refl 2
law 19124
subst 19123 2 1 4244 19125
subst 18521 1 2 19126 1940
mp 19120 19121 19127
= 18705 1
s 13
= 1 15132
spec 11 1 1914
spec 10 5 19132
subst 19131 15129 19130 19133 15162
= 18705 193
refl 9
law 19136
subst 19135 8 13 1914 19137
subst 19129 19130 15129 19134 19138
subst 17791 9 15129 19139 18747
intro 19140
gen 19141
mp 19119 19128 19142
gen 19143
mp 16 19116 19144
intro 19145
+ 6 193
s 17776
= 19147 19148
imp 10 19149
all 19150
+ 193 0
= 19152 1935
ind 10
+ 6 0
= 19155 1
subst 17729 1 1934 19073 17752
add0 193
law 19158
subst 19156 193 1935 19157 19159
mp 19153 19154 19160
+ 168 6
= 19162 1
s 7
s 15135
= 19165 1
s 9
s 18705
= 19168 193
refl 19167
law 19170
subst 19169 9 17776 19093 19171
= 19165 193
refl 19164
law 19174
subst 19173 7 9 1914 19175
subst 19166 19167 19148 19172 19176
addS 6 1
law 19178
subst 19163 19164 19148 19177 19179
intro 19180
gen 19181
mp 19151 19161 19182
gen 19183
mp 12 19146 19184
intro 19185
+ 0 193
= 19187 193
imp 3 19188
all 19189
+ 0 0
= 19191 0
ind 3
add0 0
law 19194
mp 19192 19193 19195
+ 0 6
= 19197 1
s 2
s 19122
= 19200 193
refl 19199
law 19202
subst 19201 2 1 1914 19203
addS 0 1
law 19205
subst 19198 19199 193 19204 19206
intro 19207
gen 19208
mp 19190 19196 19209
mp 4 19186 19210"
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
noncomputable def part12 := take Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part10.rest 5 result11
    (link Peanis.Theory.pa target part11.rest 1 result12 bodyOk)))))))))))))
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
