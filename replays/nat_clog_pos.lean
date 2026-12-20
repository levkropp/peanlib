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
v n3
+ 16 3
= 17 1
imp 18 7
all 19
imp 20 7
= 3 0
imp 21 22
+ 5 3
= 24 1
imp 25 7
all 26
imp 27 7
imp 28 22
= 4 16
imp 30 7
all 31
imp 32 7
s 11
= 34 5
* 1 11
s 36
= 4 37
imp 38 7
all 39
imp 40 7
* 3 37
+ 42 1
= 5 43
imp 44 7
all 45
imp 46 7
imp 47 7
imp 41 48
imp 49 7
s 5
+ 51 3
v n6
= 52 53
imp 54 7
all 55
imp 56 7
+ 34 3
* 51 16
s 59
= 58 60
imp 61 7
all 62
imp 63 7
v n4
* 3 60
+ 66 11
= 65 67
imp 68 7
all 69
imp 70 7
imp 71 7
imp 64 72
imp 73 7
v n9
* 11 75
s 76
+ 77 3
s 51
* 79 16
s 80
= 78 81
imp 82 7
all 83
imp 84 7
* 3 81
+ 86 76
= 65 87
imp 88 7
all 89
imp 90 7
imp 91 7
imp 85 92
imp 93 7
imp 74 94
imp 57 95
all 96
all 97
s 16
+ 99 3
s 65
* 101 11
s 102
= 100 103
imp 104 7
all 105
imp 106 7
* 3 103
+ 108 16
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
imp 50 120
imp 121 7
imp 122 7
all 123
imp 124 7
imp 125 7
all 126
imp 127 7
= 58 65
imp 129 7
all 130
imp 131 7
+ 65 3
v n5
* 11 134
= 133 135
imp 136 7
all 137
imp 138 7
imp 139 7
imp 132 140
imp 141 7
imp 142 7
imp 128 143
imp 144 7
imp 145 7
imp 35 146
imp 147 7
imp 148 7
all 149
imp 150 7
imp 151 7
all 152
imp 153 7
imp 10 154
imp 33 155
imp 156 7
imp 29 157
imp 158 7
imp 159 7
imp 23 160
imp 161 7
+ 1 3
= 163 11
imp 164 7
all 165
imp 166 7
imp 162 167
all 168
imp 15 169
imp 10 170
all 171
all 172"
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
s 51
+ 223 1
= 224 112
imp 225 89
all 226
imp 227 89
= 224 17
imp 229 89
all 230
imp 231 89
= 113 51
imp 233 89
all 234
imp 235 89
imp 236 191
= 25 51
imp 238 89
all 239
imp 240 89
imp 241 191
= 6 17
* 51 5
s 244
= 224 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n6
= 169 259
imp 260 89
all 261
imp 262 89
* 168 112
s 264
= 7 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 5
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
v n9
* 5 279
s 280
+ 281 1
s 168
* 283 112
s 284
= 282 285
imp 286 89
all 287
imp 288 89
* 1 285
+ 290 280
= 127 291
imp 292 89
all 293
imp 294 89
imp 295 89
imp 289 296
imp 297 89
imp 278 298
imp 263 299
all 300
all 301
s 112
+ 303 1
s 127
* 305 5
s 306
= 304 307
imp 308 89
all 309
imp 310 89
* 1 307
+ 312 112
= 17 313
imp 314 89
all 315
imp 316 89
imp 317 89
imp 311 318
imp 319 89
imp 320 89
imp 302 321
imp 322 89
imp 323 89
imp 258 324
imp 325 89
imp 326 89
all 327
imp 328 89
imp 329 89
all 330
imp 331 89
= 7 127
imp 333 89
all 334
imp 335 89
v n5
* 5 337
= 128 338
imp 339 89
all 340
imp 341 89
imp 342 89
imp 336 343
imp 344 89
imp 345 89
imp 332 346
imp 347 89
imp 348 89
imp 243 349
imp 350 89
imp 351 89
all 352
imp 353 89
imp 354 89
all 355
imp 356 89
imp 232 357
imp 228 358
imp 359 89
imp 242 360
imp 361 89
imp 362 89
imp 237 363
imp 364 89
imp 365 357
imp 232 366
imp 228 367
all 368
all 369
all 370
+ 51 1
= 372 5
imp 373 89
all 374
imp 375 89
= 25 69
imp 377 89
all 378
imp 379 89
imp 376 380
all 381
all 382
= 70 5
imp 384 89
all 385
imp 386 89
imp 192 108
imp 387 388
all 389
all 390
= 169 0
imp 392 89
all 393
imp 394 89
s 338
+ 396 1
= 397 285
imp 398 89
all 399
imp 400 89
+ 290 338
= 127 402
imp 403 89
all 404
imp 405 89
imp 406 89
imp 401 407
imp 408 89
imp 278 409
imp 395 410
all 411
all 412
imp 258 89
imp 413 414
imp 415 89
imp 416 89
imp 258 417
imp 418 89
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
all 425
= 372 6
imp 427 89
all 428
imp 429 89
all 430
= 372 17
imp 432 89
all 433
imp 434 89
= 372 69
imp 436 89
all 437
imp 438 89
imp 376 439
imp 435 440
all 441
all 442
* 112 1
= 444 17
imp 445 89
all 446
imp 447 89
= 444 69
imp 449 89
all 450
imp 451 89
imp 448 452
all 453
all 454
all 455
imp 173 108
all 457
all 458
= 8 112
imp 460 89
all 461
imp 462 89
= 59 17
imp 464 89
all 465
imp 466 89
imp 463 467
imp 376 468
all 469
imp 121 89
imp 470 471
imp 472 89
imp 473 89
imp 376 474
imp 475 89
imp 476 89
all 477
imp 478 89
all 479
all 480
= 7 303
imp 482 89
all 483
imp 484 89
* 303 1
+ 486 5
= 487 17
imp 488 89
all 489
imp 490 89
imp 491 89
imp 485 492
imp 493 89
imp 494 89
all 495
imp 496 89
all 497
all 498
* 265 1
+ 500 5
= 501 127
imp 502 89
all 503
imp 504 89
imp 505 89
imp 269 506
imp 507 89
imp 508 278
all 509
all 510
all 511
all 512
imp 278 89
all 514
imp 515 89
all 516
all 517
all 518
imp 376 197
all 520
* 5 5
* 5 522
s 523
= 58 524
imp 525 89
all 526
imp 527 89
imp 376 528
all 529
* 112 17
* 531 59
* 148 70
= 532 533
all 534
all 535
all 536
all 537
= 372 127
imp 539 89
all 540
imp 541 89
= 8 127
imp 543 89
all 544
imp 545 89
= 59 337
imp 547 89
all 548
imp 549 89
imp 546 550
imp 376 551
all 552
= 25 112
imp 554 89
all 555
imp 556 89
* 168 337
s 558
* 559 5
* 303 337
s 561
* 562 1
s 563
= 560 564
imp 565 89
all 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 219 571
imp 557 572
imp 553 573
imp 542 574
all 575
all 576
all 577
all 578
s 70
* 5 580
+ 581 1
* 17 582
s 583
s 69
* 585 580
= 584 586
all 587
all 588
all 589
= 59 112
imp 591 89
all 592
imp 593 89
imp 204 594
imp 376 595
all 596
= 7 112
imp 598 89
all 599
imp 600 89
* 6 127
s 602
* 603 1
* 303 127
s 605
* 606 17
s 607
= 604 608
imp 609 89
all 610
imp 611 89
imp 601 612
all 613
imp 614 89
all 615
imp 616 89
imp 597 617
imp 435 618
all 619
all 620
s 486
+ 531 5
* 622 623
+ 17 624
* 1 623
+ 626 17
* 627 303
+ 628 5
= 625 629
all 630
all 631
all 632
all 633
= 169 606
imp 635 89
all 636
imp 637 89
* 1 606
+ 639 17
= 337 640
imp 641 89
all 642
imp 643 89
imp 644 89
imp 638 645
imp 646 89
* 606 1
= 648 5
imp 649 89
all 650
imp 651 89
+ 337 5
= 653 640
imp 654 89
all 655
imp 656 89
imp 657 89
imp 638 658
imp 659 89
imp 652 660
imp 647 661
all 662
all 663
all 664
all 665
all 666
= 372 112
imp 668 89
all 669
imp 670 89
= 59 127
imp 672 89
all 673
imp 674 89
imp 463 675
imp 376 676
all 677
= 5 640
imp 679 89
all 680
imp 681 89
imp 682 89
imp 638 683
imp 684 89
= 169 337
imp 686 89
all 687
imp 688 89
* 168 259
s 690
= 7 691
imp 692 89
all 693
imp 694 89
v n7
* 1 691
+ 697 5
= 696 698
imp 699 89
all 700
imp 701 89
imp 702 89
imp 695 703
imp 704 89
= 112 698
imp 706 89
all 707
imp 708 89
imp 709 89
imp 695 710
imp 711 89
imp 705 712
imp 689 713
all 714
all 715
imp 716 89
imp 685 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 463 722
imp 678 723
imp 671 724
all 725
all 726
all 727
all 728
imp 278 546
all 730
all 731
all 732
all 733
+ 305 1
s 337
= 735 736
imp 737 89
all 738
imp 739 89
+ 306 112
= 741 337
* 305 1
+ 743 17
= 744 337
imp 745 204
imp 742 746
imp 740 747
all 748
all 749
all 750
all 751
all 752
all 753
= 169 303
imp 755 89
all 756
imp 757 89
+ 486 17
= 759 127
imp 760 89
all 761
imp 762 89
imp 763 89
imp 758 764
imp 765 89
= 487 127
imp 767 89
all 768
imp 769 89
imp 770 89
imp 485 771
imp 772 89
imp 773 104
imp 766 774
all 775
all 776
all 777
all 778
imp 278 508
all 780
all 781
all 782
all 783
= 7 606
imp 785 89
all 786
imp 787 89
+ 639 5
= 337 789
imp 790 89
all 791
imp 792 89
imp 793 89
imp 788 794
imp 795 89
imp 796 104
imp 647 797
all 798
all 799
all 800
all 801
all 802
= 128 5
imp 804 89
all 805
imp 806 89
* 168 127
s 808
= 7 809
imp 810 89
all 811
imp 812 89
* 1 809
+ 814 5
= 112 815
imp 816 89
all 817
imp 818 89
imp 819 89
imp 813 820
imp 821 89
imp 705 822
imp 689 823
all 824
all 825
imp 826 89
all 827
imp 828 89
imp 807 829
imp 470 830
imp 376 831
all 832
all 833
all 834
all 835
* 168 696
s 837
= 7 838
imp 839 89
all 840
imp 841 89
v n8
* 1 838
+ 844 5
= 843 845
imp 846 89
all 847
imp 848 89
imp 849 89
imp 842 850
imp 851 89
imp 852 278
imp 263 853
all 854
all 855
imp 856 89
imp 320 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
all 865
all 866
all 867
all 868
* 168 843
s 870
= 7 871
imp 872 89
all 873
imp 874 89
* 1 871
+ 876 5
= 279 877
imp 878 89
all 879
imp 880 89
imp 881 89
imp 875 882
imp 883 89
imp 884 705
imp 689 885
all 886
all 887
= 169 112
imp 889 89
all 890
imp 891 89
= 337 815
imp 893 89
all 894
imp 895 89
imp 896 89
imp 813 897
imp 898 89
imp 899 705
imp 892 900
imp 888 901
all 902
all 903
all 904
all 905
all 906
all 907
all 908
* 5 696
s 910
+ 911 1
= 912 285
imp 913 89
all 914
imp 915 89
+ 290 910
= 127 917
imp 918 89
all 919
imp 920 89
imp 921 89
imp 916 922
imp 923 89
imp 278 924
imp 263 925
all 926
all 927
imp 928 321
imp 929 89
imp 930 89
imp 258 931
imp 932 89
imp 933 89
all 934
imp 935 89
imp 936 89
all 937
imp 938 89
s 259
= 169 940
imp 941 89
all 942
imp 943 89
imp 944 925
all 945
all 946
* 112 337
s 948
+ 949 1
s 305
* 951 5
s 952
= 950 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 948
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 947 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
imp 939 978
all 979
all 980
all 981
imp 939 89
all 983
imp 984 89
all 985
all 986
* 5 259
s 988
+ 989 1
= 990 285
imp 991 89
all 992
imp 993 89
+ 290 988
= 127 995
imp 996 89
all 997
imp 998 89
imp 999 89
imp 994 1000
imp 1001 89
imp 278 1002
imp 395 1003
all 1004
all 1005
= 304 245
imp 1007 89
all 1008
imp 1009 89
+ 250 112
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1010 1016
imp 1017 89
imp 1018 89
imp 1006 1019
imp 1020 89
imp 1021 89
imp 258 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
= 1 51
imp 1030 1031
all 1032
all 1033
= 304 953
imp 1035 89
all 1036
imp 1037 89
+ 958 112
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1038 1044
imp 1045 89
imp 1046 89
imp 947 1047
imp 1048 89
imp 1049 89
imp 258 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 169 696
imp 1059 89
all 1060
imp 1061 89
* 5 843
s 1063
+ 1064 1
= 1065 285
imp 1066 89
all 1067
imp 1068 89
+ 290 1063
= 127 1070
imp 1071 89
all 1072
imp 1073 89
imp 1074 89
imp 1069 1075
imp 1076 89
imp 278 1077
imp 1062 1078
all 1079
all 1080
* 736 5
s 1082
= 304 1083
imp 1084 89
all 1085
imp 1086 89
* 1 1083
+ 1088 112
= 17 1089
imp 1090 89
all 1091
imp 1092 89
imp 1093 89
imp 1087 1094
imp 1095 89
imp 1096 89
imp 1081 1097
imp 1098 89
imp 1099 89
imp 258 1100
imp 1101 89
imp 1102 89
all 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
* 1 112
= 5 1109
imp 1110 89
imp 1108 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 1058 1116
all 1117
all 1118
all 1119
= 735 1083
imp 1121 89
all 1122
imp 1123 89
+ 1088 127
= 17 1125
imp 1126 89
all 1127
imp 1128 89
imp 1129 89
imp 1124 1130
imp 1131 89
imp 1132 89
imp 1081 1133
imp 1134 89
imp 1135 89
imp 258 1136
imp 1137 89
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
all 1142
imp 1143 89
imp 1108 104
imp 1144 1145
all 1146
all 1147
all 1148
all 1149
+ 843 259
= 169 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 299
all 1156
all 1157
* 337 112
s 1159
+ 1160 1
+ 259 127
s 1162
* 1163 5
s 1164
= 1161 1165
imp 1166 89
all 1167
imp 1168 89
* 1 1165
+ 1170 1159
= 17 1171
imp 1172 89
all 1173
imp 1174 89
imp 1175 89
imp 1169 1176
imp 1177 89
imp 1178 89
imp 1158 1179
imp 1180 89
imp 1181 89
imp 258 1182
imp 1183 89
imp 1184 89
all 1185
imp 1186 89
imp 1187 89
all 1188
imp 1189 89
imp 332 1190
all 1191
all 1192
imp 939 1193
all 1194
all 1195
all 1196
= 169 843
imp 1198 89
all 1199
imp 1200 89
imp 1201 299
all 1202
all 1203
* 940 5
s 1205
= 735 1206
imp 1207 89
all 1208
imp 1209 89
* 1 1206
+ 1211 127
= 17 1212
imp 1213 89
all 1214
imp 1215 89
imp 1216 89
imp 1210 1217
imp 1218 89
imp 1219 89
imp 1204 1220
imp 1221 89
imp 1222 89
imp 258 1223
imp 1224 89
imp 1225 89
all 1226
imp 1227 89
imp 1228 89
all 1229
imp 1230 89
imp 1062 299
all 1232
all 1233
imp 1234 1097
imp 1235 89
imp 1236 89
imp 258 1237
imp 1238 89
imp 1239 89
all 1240
imp 1241 89
imp 1242 89
all 1243
imp 1244 89
imp 1245 387
imp 1231 1246
imp 132 1247
all 1248
all 1249
all 1250
all 1251
all 1252
imp 939 376
all 1254
all 1255
imp 376 1256
all 1257
= 372 337
imp 1259 89
all 1260
imp 1261 89
imp 1245 108
imp 1231 1263
imp 132 1264
imp 1262 1265
all 1266
all 1267
all 1268
all 1269
all 1270
= 224 337
imp 1272 89
all 1273
imp 1274 89
+ 337 1
= 1276 51
imp 1277 89
all 1278
imp 1279 89
= 17 0
imp 1280 1281
= 128 51
imp 1283 89
all 1284
imp 1285 89
imp 1286 1281
= 224 127
imp 1288 89
all 1289
imp 1290 89
= 6 127
v n11
* 5 1293
s 1294
+ 1295 1
= 1296 285
imp 1297 89
all 1298
imp 1299 89
+ 290 1294
= 127 1301
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
imp 1300 1306
imp 1307 89
imp 278 1308
imp 263 1309
all 1310
all 1311
imp 1312 321
imp 1313 89
imp 1314 89
imp 258 1315
imp 1316 89
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
all 1321
imp 1322 89
= 7 259
imp 1324 89
all 1325
imp 1326 89
+ 259 1
= 1328 910
imp 1329 89
all 1330
imp 1331 89
imp 1332 89
imp 1327 1333
imp 1334 89
imp 1335 89
imp 1323 1336
imp 1337 89
imp 1338 89
imp 1292 1339
imp 1340 89
imp 1341 89
all 1342
imp 1343 89
imp 1344 89
all 1345
imp 1346 89
imp 1291 1347
imp 1275 1348
imp 1349 89
imp 1287 1350
imp 1351 89
imp 1352 89
imp 1282 1353
imp 1354 89
imp 332 807
imp 117 1356
imp 1355 1357
imp 1275 1358
all 1359
all 1360
all 1361
all 1362
all 1363
imp 336 892
imp 332 1365
imp 1355 1366
imp 1275 1367
all 1368
all 1369
all 1370
all 1371
all 1372
imp 365 376
imp 232 1374
imp 228 1375
all 1376
all 1377
all 1378
imp 1286 191
v n10
* 5 1381
s 1382
+ 1383 1
= 1384 285
imp 1385 89
all 1386
imp 1387 89
+ 290 1382
= 127 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1388 1394
imp 1395 89
imp 278 1396
imp 263 1397
all 1398
all 1399
imp 1400 321
imp 1401 89
imp 1402 89
imp 258 1403
imp 1404 89
imp 1405 89
all 1406
imp 1407 89
imp 1408 89
all 1409
imp 1410 89
= 7 337
imp 1412 89
all 1413
imp 1414 89
= 1276 988
imp 1416 89
all 1417
imp 1418 89
imp 1419 89
imp 1415 1420
imp 1421 89
imp 1422 89
imp 1411 1423
imp 1424 89
imp 1425 89
imp 243 1426
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
imp 1431 89
all 1432
imp 1433 89
imp 228 1434
imp 1291 1435
imp 1436 89
imp 237 1437
imp 1438 89
imp 1439 89
imp 1380 1440
imp 1441 89
imp 1442 376
imp 228 1443
imp 1291 1444
imp 1280 191
= 128 910
imp 1447 89
all 1448
imp 1449 89
imp 1450 89
imp 336 1451
imp 1452 89
imp 1453 89
imp 1323 1454
imp 1455 89
imp 1456 89
imp 243 1457
imp 1458 89
imp 1459 89
all 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 232 1465
imp 1275 1466
imp 1467 89
imp 242 1468
imp 1469 89
imp 1470 89
imp 1446 1471
imp 1472 89
imp 1473 376
imp 232 1474
imp 1275 1475
all 1476
hyp
spec 1378 17 1478
spec 1477 5 1479
spec 1445 1 1480
mp 228 1481 1478
mp 232 1482 1478
mp 365 1483 1478
intro 1484
gen 1485
intro 1486
intro 1487
gen 1488
gen 1489
intro 1490
imp 395 925
all 1492
all 1493
imp 1494 414
imp 1495 89
imp 1496 89
imp 258 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
= 5 0
imp 1286 1506
imp 236 1506
= 6 112
imp 1509 1426
imp 1510 89
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 228 1517
imp 1291 1518
imp 1519 89
imp 1508 1520
imp 1521 89
imp 1522 89
imp 1507 1523
imp 1524 89
imp 395 1078
all 1526
all 1527
imp 1528 1019
imp 1529 89
imp 1530 89
imp 258 1531
imp 1532 89
imp 1533 89
all 1534
imp 1535 89
imp 1536 89
all 1537
imp 1538 89
imp 601 435
imp 1539 1540
imp 1525 1541
imp 1291 1542
= 224 259
imp 1544 89
all 1545
imp 1546 89
= 1328 51
imp 1548 89
all 1549
imp 1550 89
imp 1551 1281
v n12
* 5 1553
s 1554
+ 1555 1
= 1556 285
imp 1557 89
all 1558
imp 1559 89
+ 290 1554
= 127 1561
imp 1562 89
all 1563
imp 1564 89
imp 1565 89
imp 1560 1566
imp 1567 89
imp 278 1568
imp 263 1569
all 1570
all 1571
imp 1572 321
imp 1573 89
imp 1574 89
imp 258 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
= 7 696
imp 1584 89
all 1585
imp 1586 89
+ 696 1
= 1588 1063
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
imp 1587 1593
imp 1594 89
imp 1595 89
imp 1583 1596
imp 1597 89
imp 1598 89
imp 1292 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
all 1605
imp 1606 89
imp 1275 1607
imp 1547 1608
imp 1609 89
imp 1282 1610
imp 1611 89
imp 1612 89
imp 1552 1613
imp 1614 89
imp 1415 892
imp 1411 1616
imp 1615 1617
imp 1547 1618
all 1619
all 1620
= 224 696
imp 1622 89
all 1623
imp 1624 89
= 1588 51
imp 1626 89
all 1627
imp 1628 89
imp 1629 1281
v n13
* 5 1631
s 1632
+ 1633 1
= 1634 285
imp 1635 89
all 1636
imp 1637 89
+ 290 1632
= 127 1639
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
imp 1638 1644
imp 1645 89
imp 278 1646
imp 263 1647
all 1648
all 1649
imp 1650 321
imp 1651 89
imp 1652 89
imp 258 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
= 1328 280
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1327 1666
imp 1667 89
imp 1668 89
imp 1661 1669
imp 1670 89
imp 1671 89
imp 1292 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1291 1680
imp 1625 1681
imp 1682 89
imp 1287 1683
imp 1684 89
imp 1685 89
imp 1630 1686
imp 1687 89
imp 1323 1365
imp 1688 1689
imp 1625 1690
all 1691
all 1692
all 1693
spec 1372 17 1478
spec 1694 5 1695
spec 1621 1 1696
spec 1369 0 1697
spec 1543 51 1698
mp 228 1699 1478
mp 365 1700 1478
spec 425 17 1478
mp 1505 1701 1702
mp 232 1703 1478
intro 1704
intro 1705
intro 1706
gen 1707
gen 1708
gen 1709
mp 1379 1491 1710
intro 1711
imp 117 89
imp 807 89
imp 1714 336
spec 221 17 1478
spec 1715 5 1716
spec 181 1 1478
= 1276 5
imp 1719 89
all 1720
imp 1721 89
imp 1722 186
imp 689 1723
= 304 17
imp 1725 89
all 1726
imp 1727 89
= 304 5
imp 1729 89
all 1730
imp 1731 89
imp 108 1732
imp 1728 1733
all 1734
spec 125 193 1478
spec 1735 112 1736
spec 1724 1 1737
mp 336 1738 1478
= 112 0
imp 1551 1740
imp 1280 1740
= 6 337
imp 1743 1599
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1275 1751
imp 1547 1752
imp 1753 89
imp 1742 1754
imp 1755 89
imp 1756 89
imp 1741 1757
imp 1758 89
imp 1062 1397
all 1760
all 1761
imp 1762 1097
imp 1763 89
imp 1764 89
imp 258 1765
imp 1766 89
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 1722
imp 132 1774
imp 1759 1775
imp 1547 1776
= 127 0
imp 1629 1778
imp 1551 1778
= 6 259
= 7 843
imp 1782 89
all 1783
imp 1784 89
+ 843 1
= 1786 280
imp 1787 89
all 1788
imp 1789 89
imp 1790 89
imp 1785 1791
imp 1792 89
imp 1793 89
imp 1661 1794
imp 1795 89
imp 1796 89
imp 1781 1797
imp 1798 89
imp 1799 89
all 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1547 1805
imp 1625 1806
imp 1807 89
imp 1780 1808
imp 1809 89
imp 1810 89
imp 1779 1811
imp 1812 89
= 1276 17
imp 1814 89
all 1815
imp 1816 89
= 1328 5
imp 1818 89
all 1819
imp 1820 89
imp 1323 1821
imp 1817 1822
imp 1813 1823
imp 1625 1824
all 1825
= 224 843
imp 1827 89
all 1828
imp 1829 89
= 1786 51
imp 1831 89
all 1832
imp 1833 89
imp 1834 1281
v n14
* 5 1836
s 1837
+ 1838 1
= 1839 285
imp 1840 89
all 1841
imp 1842 89
+ 290 1837
= 127 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1843 1849
imp 1850 89
imp 278 1851
imp 263 1852
all 1853
all 1854
imp 1855 321
imp 1856 89
imp 1857 89
imp 258 1858
imp 1859 89
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
= 7 279
imp 1867 89
all 1868
imp 1869 89
+ 279 1
= 1871 1382
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
imp 1870 1876
imp 1877 89
imp 1878 89
imp 1866 1879
imp 1880 89
imp 1881 89
imp 1292 1882
imp 1883 89
imp 1884 89
all 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1625 1890
imp 1830 1891
imp 1892 89
imp 1630 1893
imp 1894 89
imp 1895 89
imp 1835 1896
imp 1897 89
= 1588 5
imp 1899 89
all 1900
imp 1901 89
imp 1583 1902
imp 117 1903
imp 1898 1904
imp 1830 1905
all 1906
all 1907
= 224 279
imp 1909 89
all 1910
imp 1911 89
= 1871 51
imp 1913 89
all 1914
imp 1915 89
imp 1916 1281
v n15
* 5 1918
s 1919
+ 1920 1
= 1921 285
imp 1922 89
all 1923
imp 1924 89
+ 290 1919
= 127 1926
imp 1927 89
all 1928
imp 1929 89
imp 1930 89
imp 1925 1931
imp 1932 89
imp 278 1933
imp 263 1934
all 1935
all 1936
imp 1937 321
imp 1938 89
imp 1939 89
imp 258 1940
imp 1941 89
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
all 1946
imp 1947 89
= 1328 1294
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1327 1953
imp 1954 89
imp 1955 89
imp 1948 1956
imp 1957 89
imp 1958 89
imp 1292 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1291 1967
imp 1912 1968
imp 1969 89
imp 1287 1970
imp 1971 89
imp 1972 89
imp 1917 1973
imp 1974 89
imp 1661 807
imp 117 1976
imp 1975 1977
imp 1912 1978
all 1979
all 1980
all 1981
spec 1363 127 1478
spec 1982 112 1983
spec 1908 17 1984
spec 1826 5 1985
spec 1777 1 1986
mp 1275 1987 1478
mp 1355 1988 1478
mp 117 1989 1478
mp 332 1990 1478
mp 807 1739 1991
mp 180 1718 1992
intro 1993
mp 1713 1717 1994
intro 1995
intro 1996
intro 1997
intro 1998
gen 1999
gen 2000
gen 2001
gen 2002
gen 2003
mp 1373 1712 2004
intro 2005
imp 1286 89
imp 1551 191
imp 243 1599
imp 2009 89
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 1275 2016
imp 1547 2017
imp 2018 89
imp 1446 2019
imp 2020 89
imp 2021 89
imp 2008 2022
imp 2023 89
imp 2024 2016
imp 1275 2025
imp 1547 2026
imp 1629 191
= 128 280
imp 2029 89
all 2030
imp 2031 89
imp 2032 89
imp 336 2033
imp 2034 89
imp 2035 89
imp 1661 2036
imp 2037 89
imp 2038 89
imp 243 2039
imp 2040 89
imp 2041 89
all 2042
imp 2043 89
imp 2044 89
all 2045
imp 2046 89
imp 232 2047
imp 1625 2048
imp 2049 89
imp 242 2050
imp 2051 89
imp 2052 89
imp 2028 2053
imp 2054 89
imp 2055 2047
imp 232 2056
imp 1625 2057
all 2058
spec 370 127 1478
spec 2059 112 2060
spec 2027 17 2061
mp 1275 2062 1478
imp 1722 89
imp 2064 1415
spec 221 112 1478
spec 2065 51 2066
mp 2007 2067 1478
mp 1291 2063 2068
mp 1355 2069 1478
= 1328 112
imp 2071 89
all 2072
imp 2073 89
+ 910 1
= 2075 112
imp 2076 89
all 2077
imp 2078 89
* 17 843
= 1588 2080
imp 2081 89
all 2082
imp 2083 89
+ 2080 1
= 2085 5
imp 2086 89
all 2087
imp 2088 89
imp 2089 1902
imp 2084 2090
= 1786 17
imp 2092 89
all 2093
imp 2094 89
= 1786 5
imp 2096 89
all 2097
imp 2098 89
imp 108 2099
imp 2095 2100
all 2101
* 1 259
spec 125 337 1478
spec 2102 2103 2104
spec 2091 17 2105
mp 1332 2106 1478
imp 1201 1309
all 2108
all 2109
+ 736 1
= 2111 1206
imp 2112 89
all 2113
imp 2114 89
+ 1211 337
= 17 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
imp 2115 2121
imp 2122 89
imp 2123 89
imp 2110 2124
imp 2125 89
imp 2126 89
imp 258 2127
imp 2128 89
imp 2129 89
all 2130
imp 2131 89
imp 2132 89
all 2133
imp 2134 89
imp 944 1309
all 2136
all 2137
* 112 279
s 2139
+ 2140 1
= 2141 953
imp 2142 89
all 2143
imp 2144 89
+ 958 2139
= 17 2146
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
imp 2145 2151
imp 2152 89
imp 2153 89
imp 2138 2154
imp 2155 89
imp 2156 89
imp 258 2157
imp 2158 89
imp 2159 89
all 2160
imp 2161 89
imp 2162 89
all 2163
imp 2164 89
= 169 127
imp 2166 89
all 2167
imp 2168 89
= 372 696
imp 2170 89
all 2171
imp 2172 89
= 372 843
imp 2174 89
all 2175
imp 2176 89
= 304 337
imp 2178 89
all 2179
imp 2180 89
s 696
= 169 2182
imp 2183 89
all 2184
imp 2185 89
imp 2186 1569
all 2187
all 2188
* 127 1381
s 2190
+ 2191 1
s 736
* 2193 5
s 2194
= 2192 2195
imp 2196 89
all 2197
imp 2198 89
* 1 2195
+ 2200 2190
= 17 2201
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
imp 2199 2206
imp 2207 89
imp 2208 89
imp 2189 2209
imp 2210 89
imp 2211 89
imp 258 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
= 169 279
imp 2221 89
all 2222
imp 2223 89
imp 2224 1569
all 2225
all 2226
* 2182 5
s 2228
= 304 2229
imp 2230 89
all 2231
imp 2232 89
* 1 2229
+ 2234 112
= 17 2235
imp 2236 89
all 2237
imp 2238 89
imp 2239 89
imp 2233 2240
imp 2241 89
imp 2242 89
imp 2227 2243
imp 2244 89
imp 2245 89
imp 258 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
imp 2251 89
all 2252
imp 2253 89
imp 2254 2089
imp 2220 2255
imp 2181 2256
imp 2177 2257
= 372 279
imp 2259 89
all 2260
imp 2261 89
= 735 259
imp 2263 89
all 2264
imp 2265 89
s 843
= 169 2267
imp 2268 89
all 2269
imp 2270 89
imp 2271 1647
all 2272
all 2273
s 940
* 2275 5
s 2276
= 735 2277
imp 2278 89
all 2279
imp 2280 89
* 1 2277
+ 2282 127
= 17 2283
imp 2284 89
all 2285
imp 2286 89
imp 2287 89
imp 2281 2288
imp 2289 89
imp 2290 89
imp 2274 2291
imp 2292 89
imp 2293 89
imp 258 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
= 169 1381
imp 2303 89
all 2304
imp 2305 89
imp 2306 1647
all 2307
all 2308
* 2267 5
s 2310
= 304 2311
imp 2312 89
all 2313
imp 2314 89
* 1 2311
+ 2316 112
= 17 2317
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 2315 2322
imp 2323 89
imp 2324 89
imp 2309 2325
imp 2326 89
imp 2327 89
imp 258 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 2336 108
imp 2302 2337
imp 2266 2338
imp 2262 2339
all 2340
= 372 1381
imp 2342 89
all 2343
imp 2344 89
= 2111 112
imp 2346 89
all 2347
imp 2348 89
s 279
= 169 2350
imp 2351 89
all 2352
imp 2353 89
imp 2354 1852
all 2355
all 2356
s 2182
* 2358 5
s 2359
= 735 2360
imp 2361 89
all 2362
imp 2363 89
* 1 2360
+ 2365 127
= 17 2366
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
imp 2364 2371
imp 2372 89
imp 2373 89
imp 2357 2374
imp 2375 89
imp 2376 89
imp 258 2377
imp 2378 89
imp 2379 89
all 2380
imp 2381 89
imp 2382 89
all 2383
imp 2384 89
imp 1062 1852
all 2386
all 2387
imp 2388 1097
imp 2389 89
imp 2390 89
imp 258 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2399 108
imp 2385 2400
imp 2349 2401
imp 2345 2402
all 2403
all 2404
= 372 1293
imp 2406 89
all 2407
imp 2408 89
imp 1201 1934
all 2410
all 2411
imp 2412 1220
imp 2413 89
imp 2414 89
imp 258 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
imp 2420 89
all 2421
imp 2422 89
imp 1062 1934
all 2424
all 2425
imp 2426 1097
imp 2427 89
imp 2428 89
imp 258 2429
imp 2430 89
imp 2431 89
all 2432
imp 2433 89
imp 2434 89
all 2435
imp 2436 89
imp 2437 108
imp 2423 2438
imp 132 2439
imp 2409 2440
all 2441
all 2442
all 2443
spec 1270 259 1478
spec 2444 6 2445
spec 2405 112 2446
spec 2341 2103 2447
spec 2258 17 2448
= 372 223
imp 2450 89
all 2451
imp 2452 89
= 224 5
imp 2454 89
all 2455
imp 2456 89
imp 2457 376
imp 2453 2458
imp 108 376
imp 435 2460
all 2461
spec 125 51 1478
spec 2462 223 2463
spec 2459 259 2464
spec 102 51 1478
mp 2453 2465 2466
mp 1625 2467 1478
mp 2173 2449 2468
= 8 337
imp 2470 89
all 2471
imp 2472 89
= 1 168
refl 6
law 2475
subst 2474 6 127 1478 2476
subst 2473 127 6 2477 1478
mp 2169 2469 2478
imp 1062 1569
all 2480
all 2481
imp 2482 1097
imp 2483 89
imp 2484 89
imp 258 2485
imp 2486 89
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
* 112 1381
s 2494
+ 2495 1
= 2496 2195
imp 2497 89
all 2498
imp 2499 89
+ 2200 2494
= 17 2501
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
imp 2500 2506
imp 2507 89
imp 2508 89
imp 2189 2509
imp 2510 89
imp 2511 89
imp 258 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 89
all 2518
imp 2519 89
imp 2493 2520
imp 944 1647
all 2522
all 2523
* 112 1293
s 2525
+ 2526 1
= 2527 953
imp 2528 89
all 2529
imp 2530 89
+ 958 2525
= 17 2532
imp 2533 89
all 2534
imp 2535 89
imp 2536 89
imp 2531 2537
imp 2538 89
imp 2539 89
imp 2524 2540
imp 2541 89
imp 2542 89
imp 258 2543
imp 2544 89
imp 2545 89
all 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 1661 2551
all 2552
spec 981 259 1478
spec 2553 5 2554
spec 2521 1 2555
mp 1323 2556 1478
mp 2165 2479 2557
mp 2135 2558 1478
mp 2079 2107 2559
intro 2560
mp 1332 1478 1478
intro 2562
intro 2563
mp 1334 1478 2564
intro 2565
dne 2566
mp 1332 2561 2567
intro 2568
mp 1327 1478 1478
intro 2570
intro 2571
mp 1334 1478 2572
intro 2573
dne 2574
mp 1327 2569 2575
intro 2576
mp 1335 1478 1478
intro 2578
intro 2579
mp 1337 1478 2580
intro 2581
dne 2582
mp 1335 2577 2583
intro 2584
mp 1323 1478 1478
intro 2586
intro 2587
mp 1337 1478 2588
intro 2589
dne 2590
mp 1323 2585 2591
intro 2592
mp 1338 1478 1478
intro 2594
intro 2595
mp 1340 1478 2596
intro 2597
dne 2598
mp 1338 2593 2599
intro 2600
mp 1292 1478 1478
intro 2602
intro 2603
mp 1340 1478 2604
intro 2605
dne 2606
mp 1292 2601 2607
intro 2608
mp 1341 2609 1478
mp 2074 1478 2610
intro 2611
gen 2612
mp 1343 1478 2613
intro 2614
dne 2615
mp 1817 1478 2616
intro 2617
gen 2618
mp 1346 2070 2619
intro 2620
dne 2621
mp 807 1478 2622
intro 2623
imp 376 1722
imp 1280 2625
= 1328 17
imp 2627 89
all 2628
imp 2629 89
imp 108 1821
imp 2630 2631
all 2632
spec 125 112 1478
spec 2633 51 2634
spec 2626 1 2635
mp 1286 2636 1478
imp 1773 376
imp 1323 376
all 2639
spec 1257 127 1478
spec 2459 127 2464
mp 2453 2642 2466
mp 1275 2643 1478
mp 1262 2641 2644
spec 2640 5 2645
spec 2638 1 2646
mp 332 2647 1478
mp 376 2637 2648
mp 807 1478 2649
intro 2650
mp 2007 2624 2651
intro 2652
dne 2653
intro 2654
intro 2655
intro 2656
intro 2657
gen 2658
gen 2659
gen 2660
gen 2661
gen 2662
mp 1364 2006 2663
intro 2664
= 444 5
imp 2666 89
all 2667
imp 2668 89
imp 192 121
imp 2669 2670
spec 390 5 1478
spec 2671 1 2672
= 1276 127
imp 2674 89
all 2675
imp 2676 89
imp 2224 1397
all 2678
all 2679
= 2111 2229
imp 2681 89
all 2682
imp 2683 89
+ 2234 337
= 17 2685
imp 2686 89
all 2687
imp 2688 89
imp 2689 89
imp 2684 2690
imp 2691 89
imp 2692 89
imp 2680 2693
imp 2694 89
imp 2695 89
imp 258 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
imp 2701 89
all 2702
imp 2703 89
imp 1201 1397
all 2705
all 2706
= 304 1206
imp 2708 89
all 2709
imp 2710 89
+ 1211 112
= 17 2712
imp 2713 89
all 2714
imp 2715 89
imp 2716 89
imp 2711 2717
imp 2718 89
imp 2719 89
imp 2707 2720
imp 2721 89
imp 2722 89
imp 258 2723
imp 2724 89
imp 2725 89
all 2726
imp 2727 89
imp 2728 89
all 2729
imp 2730 89
imp 2731 2669
imp 2704 2732
imp 2677 2733
= 1328 337
imp 2735 89
all 2736
imp 2737 89
imp 2306 1309
all 2739
all 2740
= 735 2311
imp 2742 89
all 2743
imp 2744 89
+ 2316 127
= 17 2746
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
imp 2745 2751
imp 2752 89
imp 2753 89
imp 2741 2754
imp 2755 89
imp 2756 89
imp 258 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2224 1309
all 2766
all 2767
imp 2768 2243
imp 2769 89
imp 2770 89
imp 258 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 387
imp 2765 2780
imp 2738 2781
all 2782
= 1588 112
imp 2784 89
all 2785
imp 2786 89
= 169 1293
imp 2788 89
all 2789
imp 2790 89
imp 2791 1569
all 2792
all 2793
* 2350 5
s 2795
= 735 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 127
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2794 2810
imp 2811 89
imp 2812 89
imp 258 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2493 387
imp 2821 2822
imp 2787 2823
all 2824
all 2825
imp 1201 1647
all 2827
all 2828
imp 2829 1220
imp 2830 89
imp 2831 89
imp 258 2832
imp 2833 89
imp 2834 89
all 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 1062 1647
all 2841
all 2842
imp 2843 1097
imp 2844 89
imp 2845 89
imp 258 2846
imp 2847 89
imp 2848 89
all 2849
imp 2850 89
imp 2851 89
all 2852
imp 2853 89
imp 2854 387
imp 2840 2855
imp 132 2856
all 2857
all 2858
all 2859
spec 1252 127 1478
spec 2860 112 2861
spec 2826 17 2862
spec 2783 5 2863
spec 2734 1 2864
mp 132 2865 1478
mp 1231 2866 1478
mp 1245 2867 1478
mp 387 2673 2868
= 0 1
imp 2870 89
imp 376 2871
spec 189 0 1478
spec 2872 1 2873
imp 2731 376
mp 1262 2641 1478
spec 2640 17 2876
spec 2875 1 2877
mp 1245 2878 1478
mp 376 2874 2879
= 1 5
refl 1
law 2882
subst 2881 1 0 1478 2883
mp 2870 2880 2884
intro 2885
mp 192 2869 2886
intro 2887
intro 2888
intro 2889
intro 2890
gen 2891
gen 2892
gen 2893
gen 2894
gen 2895
mp 1271 2665 2896
intro 2897
imp 1058 376
all 2899
imp 1255 2900
all 2901
imp 1030 376
all 2903
ind 1255
imp 1494 1019
imp 2906 89
imp 2907 89
imp 258 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 1031
spec 1033 5 1478
spec 2917 1 2918
mp 1030 2919 1478
subst 2881 1 51 2920 2883
spec 92 51 1478
subst 376 51 1 2921 2922
intro 2923
gen 2924
mp 2904 2905 2925
imp 2186 1078
all 2927
all 2928
= 304 2195
imp 2930 89
all 2931
imp 2932 89
+ 2200 112
= 17 2934
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
imp 2933 2939
imp 2940 89
imp 2941 89
imp 2929 2942
imp 2943 89
imp 2944 89
imp 258 2945
imp 2946 89
imp 2947 89
all 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 1204 2720
imp 2954 89
imp 2955 89
imp 258 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
* 1 127
= 5 2965
imp 2966 89
imp 2964 2967
imp 2968 89
imp 2969 89
all 2970
imp 2971 89
imp 2953 2972
imp 944 299
all 2974
all 2975
imp 2976 1047
imp 2977 89
imp 2978 89
imp 258 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
* 1 337
= 5 2988
imp 2989 89
imp 1773 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2987 2995
all 2996
spec 1119 17 1478
spec 2997 5 2998
spec 2973 1 2999
mp 1058 3000 1478
= 1 17
mp 1110 1478 1478
intro 3003
intro 3004
mp 1112 1478 3005
intro 3006
dne 3007
refl 5
law 3009
subst 3002 5 1109 3008 3010
spec 442 1 1478
spec 441 112 3012
imp 2964 376
spec 3014 1 1478
mp 1108 1478 1478
intro 3016
intro 3017
mp 1112 1478 3018
intro 3019
dne 3020
mp 1108 3015 3021
mp 376 3013 3022
mp 542 3023 1478
subst 376 1109 5 3011 3024
mp 435 1478 3025
intro 3026
gen 3027
mp 1115 3001 3028
intro 3029
dne 3030
intro 3031
gen 3032
intro 3033
gen 3034
mp 2902 2926 3035
intro 3036
gen 3037
mp 1258 2898 3038
intro 3039
imp 1323 89
all 3041
imp 1583 89
all 3043
imp 3044 89
spec 986 337 1478
spec 3045 1 3046
* 127 1
= 3048 112
imp 3049 89
all 3050
imp 3051 89
* 337 1
= 3053 5
imp 3054 89
all 3055
imp 3056 89
imp 2768 2693
imp 3058 89
imp 3059 89
imp 258 3060
imp 3061 89
imp 3062 89
all 3063
imp 3064 89
imp 3065 89
all 3066
imp 3067 89
* 259 112
s 3069
+ 3070 1
= 3071 2229
imp 3072 89
all 3073
imp 3074 89
+ 2234 3069
= 17 3076
imp 3077 89
all 3078
imp 3079 89
imp 3080 89
imp 3075 3081
imp 3082 89
imp 3083 89
imp 2768 3084
imp 3085 89
imp 3086 89
imp 258 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 2306 1569
all 3096
all 3097
* 696 127
s 3099
+ 3100 1
= 3101 2311
imp 3102 89
all 3103
imp 3104 89
+ 2316 3099
= 17 3106
imp 3107 89
all 3108
imp 3109 89
imp 3110 89
imp 3105 3111
imp 3112 89
imp 3113 89
imp 3098 3114
imp 3115 89
imp 3116 89
imp 258 3117
imp 3118 89
imp 3119 89
all 3120
imp 3121 89
imp 3122 89
all 3123
imp 3124 89
imp 3098 2325
imp 3126 89
imp 3127 89
imp 258 3128
imp 3129 89
imp 3130 89
all 3131
imp 3132 89
imp 3133 89
all 3134
imp 3135 89
* 127 5
= 3137 1
imp 3136 3138
imp 3125 3139
imp 2791 1647
all 3141
all 3142
imp 3143 2810
imp 3144 89
imp 3145 89
imp 258 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
= 304 2796
imp 3155 89
all 3156
imp 3157 89
+ 2801 112
= 17 3159
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
imp 3158 3164
imp 3165 89
imp 3166 89
imp 3143 3167
imp 3168 89
imp 3169 89
imp 258 3170
imp 3171 89
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
all 3176
imp 3177 89
imp 3178 104
imp 3154 3179
all 3180
imp 2388 1133
imp 3182 89
imp 3183 89
imp 258 3184
imp 3185 89
imp 3186 89
all 3187
imp 3188 89
imp 3189 89
all 3190
imp 3191 89
imp 2399 104
imp 3192 3193
all 3194
all 3195
spec 1149 259 1478
spec 3196 127 3197
spec 3181 444 3198
spec 3140 17 3199
imp 689 1569
all 3201
all 3202
* 303 5
s 3204
= 3101 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 3099
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3203 3219
imp 3220 89
imp 3221 89
imp 258 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
+ 1293 696
= 169 3231
imp 3232 89
all 3233
imp 3234 89
imp 3235 1569
all 3236
all 3237
* 696 112
s 3239
+ 3240 1
+ 279 337
s 3242
* 3243 5
s 3244
= 3241 3245
imp 3246 89
all 3247
imp 3248 89
* 1 3245
+ 3250 3239
= 17 3251
imp 3252 89
all 3253
imp 3254 89
imp 3255 89
imp 3249 3256
imp 3257 89
imp 3258 89
imp 3238 3259
imp 3260 89
imp 3261 89
imp 258 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3267 89
all 3268
imp 3269 89
imp 2493 3270
+ 1553 259
= 169 3272
imp 3273 89
all 3274
imp 3275 89
imp 3276 1647
all 3277
all 3278
* 843 112
s 3280
+ 3281 1
+ 1381 127
s 3283
* 3284 5
s 3285
= 3282 3286
imp 3287 89
all 3288
imp 3289 89
* 1 3286
+ 3291 3280
= 17 3292
imp 3293 89
all 3294
imp 3295 89
imp 3296 89
imp 3290 3297
imp 3298 89
imp 3299 89
imp 3279 3300
imp 3301 89
imp 3302 89
imp 258 3303
imp 3304 89
imp 3305 89
all 3306
imp 3307 89
imp 3308 89
all 3309
imp 3310 89
imp 1661 3311
all 3312
+ 940 1
= 3314 2311
imp 3315 89
all 3316
imp 3317 89
+ 2316 259
= 17 3319
imp 3320 89
all 3321
imp 3322 89
imp 3323 89
imp 3318 3324
imp 3325 89
imp 3326 89
imp 2741 3327
imp 3328 89
imp 3329 89
imp 258 3330
imp 3331 89
imp 3332 89
all 3333
imp 3334 89
imp 3335 89
all 3336
imp 3337 89
imp 2794 3167
imp 3339 89
imp 3340 89
imp 258 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 3346 89
all 3347
imp 3348 89
+ 1631 259
= 169 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 1852
all 3355
all 3356
+ 1293 127
s 3358
* 3359 5
s 3360
= 1161 3361
imp 3362 89
all 3363
imp 3364 89
* 1 3361
+ 3366 1159
= 17 3367
imp 3368 89
all 3369
imp 3370 89
imp 3371 89
imp 3365 3372
imp 3373 89
imp 3374 89
imp 3357 3375
imp 3376 89
imp 3377 89
imp 258 3378
imp 3379 89
imp 3380 89
all 3381
imp 3382 89
imp 3383 89
all 3384
imp 3385 89
imp 1866 3386
all 3387
all 3388
imp 3349 3389
imp 1155 1934
all 3391
all 3392
imp 3393 1179
imp 3394 89
imp 3395 89
imp 258 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 1948 3404
all 3405
all 3406
imp 1661 3407
all 3408
spec 1196 259 1478
spec 3409 337 3410
spec 3390 112 3411
mp 3338 3412 1478
spec 3313 5 3413
spec 3271 1 3414
mp 1323 3415 1478
subst 3230 653 127 1478 3416
mp 3095 3200 3417
mp 3068 3418 1478
= 444 444
= 3048 3137
imp 3421 89
spec 3422 1 1478
refl 444
law 3424
mp 3420 3423 3425
intro 3426
subst 3057 444 17 3419 3427
mp 3052 1478 3428
intro 3429
gen 3430
mp 3042 3047 3431
intro 3432
dne 3433
mp 448 1478 3434
intro 3435
gen 3436
mp 131 1478 3437
intro 3438
dne 3439
intro 3440
intro 3441
intro 3442
gen 3443
gen 3444
gen 3445
gen 3446
gen 3447
mp 1253 3040 3448
intro 3449
+ 843 940
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 299
all 3456
all 3457
+ 259 305
s 3459
* 3460 5
s 3461
= 1161 3462
imp 3463 89
all 3464
imp 3465 89
* 1 3462
+ 3467 1159
= 17 3468
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
imp 3466 3473
imp 3474 89
imp 3475 89
imp 3458 3476
imp 3477 89
imp 3478 89
imp 258 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3484 89
all 3485
imp 3486 89
imp 2987 3487
all 3488
imp 1192 3489
all 3490
+ 696 0
= 169 3492
imp 3493 89
all 3494
imp 3495 89
imp 3496 1078
all 3497
all 3498
* 127 112
s 3500
+ 3501 1
+ 337 0
s 3503
* 3504 5
s 3505
= 3502 3506
imp 3507 89
all 3508
imp 3509 89
* 1 3506
+ 3511 3500
= 17 3512
imp 3513 89
all 3514
imp 3515 89
imp 3516 89
imp 3510 3517
imp 3518 89
imp 3519 89
imp 3499 3520
imp 3521 89
imp 3522 89
imp 258 3523
imp 3524 89
imp 3525 89
all 3526
imp 3527 89
imp 3528 89
all 3529
imp 3530 89
imp 1539 3531
all 3532
ind 1192
+ 843 0
= 169 3535
imp 3536 89
all 3537
imp 3538 89
imp 3539 299
all 3540
all 3541
+ 259 0
s 3543
* 3544 5
s 3545
= 304 3546
imp 3547 89
all 3548
imp 3549 89
* 1 3546
+ 3551 112
= 17 3552
imp 3553 89
all 3554
imp 3555 89
imp 3556 89
imp 3550 3557
imp 3558 89
imp 3559 89
imp 3542 3560
imp 3561 89
imp 3562 89
imp 258 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
= 1 69
= 70 17
imp 395 299
all 3574
all 3575
imp 3576 1019
imp 3577 89
imp 3578 89
imp 258 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 3587 1031
spec 1033 112 1478
spec 3588 1 3589
mp 1539 3590 1478
subst 2881 1 51 3591 2883
spec 53 5 1478
subst 3573 51 1 3592 3593
refl 59
law 3595
subst 3572 59 5 3594 3596
imp 689 299
all 3598
all 3599
= 2111 3205
imp 3601 89
all 3602
imp 3603 89
+ 3210 337
= 17 3605
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
imp 3604 3610
imp 3611 89
imp 3612 89
imp 3600 3613
imp 3614 89
imp 3615 89
imp 258 3616
imp 3617 89
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
all 3622
imp 3623 89
+ 17 0
+ 112 0
= 1 3626
add0 17
law 3628
refl 3625
law 3630
subst 3627 3625 17 3629 3631
subst 3624 17 3625 3632 1478
subst 3571 5 59 3597 3633
intro 3634
gen 3635
mp 3533 3534 3636
imp 2186 1397
all 3638
all 3639
imp 3640 2942
imp 3641 89
imp 3642 89
imp 258 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 89
all 3649
imp 3650 89
imp 2110 2720
imp 3652 89
imp 3653 89
imp 258 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3659 89
all 3660
imp 3661 89
= 5 2103
imp 3663 89
imp 3662 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3651 3669
imp 2138 1047
imp 3671 89
imp 3672 89
imp 258 3673
imp 3674 89
imp 3675 89
all 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
* 1 696
= 5 3682
imp 3683 89
imp 2493 3684
imp 3685 89
imp 3686 89
all 3687
imp 3688 89
imp 3681 3689
all 3690
spec 1119 127 1478
spec 3691 5 3692
spec 3670 1 3693
mp 2987 3694 1478
+ 279 2182
= 169 3696
imp 3697 89
all 3698
imp 3699 89
imp 3700 1397
all 3701
all 3702
* 259 127
s 3704
+ 3705 1
+ 696 736
s 3707
* 3708 5
s 3709
= 3706 3710
imp 3711 89
all 3712
imp 3713 89
* 1 3710
+ 3715 3704
= 17 3716
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
imp 3714 3721
imp 3722 89
imp 3723 89
imp 3703 3724
imp 3725 89
imp 3726 89
imp 258 3727
imp 3728 89
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
+ 1381 2267
= 169 3736
imp 3737 89
all 3738
imp 3739 89
imp 3740 1309
all 3741
all 3742
s 3451
* 3744 5
s 3745
= 304 3746
imp 3747 89
all 3748
imp 3749 89
* 1 3746
+ 3751 112
= 17 3752
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
imp 3750 3757
imp 3758 89
imp 3759 89
imp 3743 3760
imp 3761 89
imp 3762 89
imp 258 3763
imp 3764 89
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
all 3769
imp 3770 89
* 444 337
* 3137 259
= 3773 1
* 112 2988
* 127 988
= 3776 3048
subst 3002 5 2988 1478 3010
refl 3775
law 3779
subst 3777 2988 5 3778 3780
* 1 948
= 1 3776
= 3776 1
* 1109 337
* 5 127
* 3786 1
* 5 3048
= 3787 3788
spec 86 1 1478
spec 85 112 3790
spec 3789 337 3791
= 3773 2103
= 3048 2965
spec 66 112 1478
spec 3794 1 3795
refl 3772
law 3797
subst 3793 444 1109 3796 3798
= 1 3773
* 3137 1
* 127 59
= 3801 3802
* 337 5
* 3804 1
* 337 59
= 3805 3806
all 3807
spec 86 112 1478
spec 3808 1 3809
spec 3803 337 3810
subst 3800 3772 3775 3811 3798
subst 3784 3772 3785 3799 3812
subst 3784 3785 3782 3792 3813
subst 3783 3775 3782 3814 3780
subst 3774 3785 3782 3792 3799
subst 3774 3782 3775 3815 3816
subst 3774 3775 148 3781 3817
imp 689 1309
all 3819
all 3820
* 3099 279
s 3822
+ 3823 1
= 3824 3205
imp 3825 89
all 3826
imp 3827 89
+ 3210 3822
= 17 3829
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
imp 3828 3834
imp 3835 89
imp 3836 89
imp 3821 3837
imp 3838 89
imp 3839 89
imp 258 3840
imp 3841 89
imp 3842 89
all 3843
imp 3844 89
imp 3845 89
all 3846
imp 3847 89
s 133
+ 127 168
+ 337 112
s 3851
= 3852 1
+ 17 127
+ 51 3854
+ 337 303
= 1 3856
= 3856 1
+ 51 17
+ 127 3859
+ 51 112
+ 337 3861
= 3862 1
+ 51 133
+ 51 3851
= 3865 372
+ 1 337
= 1276 3867
spec 15 127 1478
spec 3868 17 3869
refl 3864
law 3871
subst 3866 133 3854 3870 3872
+ 337 372
+ 51 1276
= 3874 3875
+ 259 8
+ 5 1328
= 3877 3878
all 3879
spec 34 127 1478
spec 3880 51 3881
spec 3876 17 3882
subst 3863 3864 3855 3873 3883
= 3856 1276
= 303 1
+ 17 51
+ 1 112
= 113 3888
spec 15 17 1478
spec 3889 51 3890
+ 112 51
= 1 3892
= 3892 1
s 3625
s 3626
= 3896 193
refl 3895
law 3898
subst 3897 3625 17 3629 3899
addS 17 0
law 3901
subst 3894 3895 168 3900 3902
refl 3887
law 3904
subst 3893 3887 168 3903 3905
subst 3886 3887 3859 3891 3906
refl 3850
law 3908
subst 3885 168 3859 3907 3909
subst 3858 3860 3855 3884 3910
subst 3857 3850 3855 3911 3909
+ 3854 51
+ 112 337
+ 3914 51
= 3915 1
+ 51 127
+ 17 3917
+ 112 372
+ 51 113
= 3919 3920
+ 127 8
+ 5 128
= 3922 3923
all 3924
spec 34 17 1478
spec 3925 51 3926
spec 3921 127 3927
+ 127 51
+ 17 3929
+ 337 51
+ 112 3931
= 3932 113
spec 3868 51 3869
refl 3930
law 3935
subst 3933 3929 3917 3934 3936
+ 3914 1
+ 112 1276
= 3938 3939
+ 127 5
+ 3941 1
= 3942 3922
all 3943
spec 23 17 1478
spec 3944 127 3945
spec 3940 51 3946
subst 3916 3930 3918 3937 3947
subst 3916 3918 3855 3928 3948
s 3854
= 1 3915
+ 3854 0
s 3952
+ 3914 0
s 3954
= 3955 193
add0 3854
law 3957
refl 3953
law 3959
subst 3956 3952 3854 3958 3960
addS 3854 0
law 3962
subst 3916 3953 3950 3961 3963
refl 3913
law 3965
subst 3951 3913 3950 3964 3966
= 3852 193
refl 3849
law 3969
subst 3968 133 3854 3870 3970
subst 3853 3950 3913 3967 3971
subst 3853 3913 3855 3949 3972
subst 3853 3855 3850 3912 3973
+ 279 696
= 169 3975
imp 3976 89
all 3977
imp 3978 89
imp 3979 1397
all 3980
all 3981
+ 696 337
s 3983
* 3984 5
s 3985
= 3071 3986
imp 3987 89
all 3988
imp 3989 89
* 1 3986
+ 3991 3069
= 17 3992
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
imp 3990 3997
imp 3998 89
imp 3999 89
imp 3982 4000
imp 4001 89
imp 4002 89
imp 258 4003
imp 4004 89
imp 4005 89
all 4006
imp 4007 89
imp 4008 89
all 4009
imp 4010 89
+ 1381 843
= 169 4012
imp 4013 89
all 4014
imp 4015 89
imp 4016 1309
all 4017
all 4018
s 1151
* 4020 5
s 4021
= 304 4022
imp 4023 89
all 4024
imp 4025 89
* 1 4022
+ 4027 112
= 17 4028
imp 4029 89
all 4030
imp 4031 89
imp 4032 89
imp 4026 4033
imp 4034 89
imp 4035 89
imp 4019 4036
imp 4037 89
imp 4038 89
imp 258 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
s 4012
= 169 4048
imp 4049 89
all 4050
imp 4051 89
imp 4052 1309
all 4053
all 4054
s 4020
* 4056 5
s 4057
= 2141 4058
imp 4059 89
all 4060
imp 4061 89
* 1 4058
+ 4063 2139
= 17 4064
imp 4065 89
all 4066
imp 4067 89
imp 4068 89
imp 4062 4069
imp 4070 89
imp 4071 89
imp 4055 4072
imp 4073 89
imp 4074 89
imp 258 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 89
all 4081
imp 4082 89
imp 4047 4083
imp 944 1569
all 4085
all 4086
= 2496 953
imp 4088 89
all 4089
imp 4090 89
+ 958 2494
= 17 4092
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
imp 4091 4097
imp 4098 89
imp 4099 89
imp 4087 4100
imp 4101 89
imp 4102 89
imp 258 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 1583 4111
all 4112
spec 981 337 1478
spec 4113 133 4114
spec 4084 444 4115
= 3241 4022
imp 4117 89
all 4118
imp 4119 89
+ 4027 3239
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 4019 4129
imp 4130 89
imp 4131 89
imp 258 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
imp 3662 4140
spec 4141 1 1478
mp 1773 4142 1478
mp 4011 4116 4143
subst 3848 3849 3850 3974 4144
subst 3771 3772 148 3818 4145
intro 4146
mp 2989 1478 1478
intro 4148
intro 4149
mp 2991 1478 4150
intro 4151
dne 4152
mp 2989 4147 4153
intro 4154
mp 1773 1478 1478
intro 4156
intro 4157
mp 2991 1478 4158
intro 4159
dne 4160
mp 1773 4155 4161
intro 4162
mp 2992 4163 1478
mp 3735 1478 4164
intro 4165
gen 4166
mp 2994 3695 4167
intro 4168
dne 4169
intro 4170
gen 4171
intro 4172
gen 4173
mp 3491 3637 4174
intro 4175
gen 4176
gen 4177
gen 4178
mp 1197 3450 4179
intro 4180
= 735 2195
imp 4182 89
all 4183
imp 4184 89
+ 2200 127
= 17 4186
imp 4187 89
all 4188
imp 4189 89
imp 4190 89
imp 4185 4191
imp 4192 89
imp 4193 89
imp 2929 4194
imp 4195 89
imp 4196 89
imp 258 4197
imp 4198 89
imp 4199 89
all 4200
imp 4201 89
imp 4202 89
all 4203
imp 4204 89
imp 2953 104
imp 4205 4206
all 4207
all 4208
imp 1148 4209
all 4210
= 735 245
imp 4212 89
all 4213
imp 4214 89
+ 250 127
= 17 4216
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
imp 4215 4221
imp 4222 89
imp 4223 89
imp 1494 4224
imp 4225 89
imp 4226 89
imp 258 4227
imp 4228 89
imp 4229 89
all 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
imp 2916 104
imp 4235 4236
all 4237
all 4238
ind 1148
= 17 1
imp 1539 1031
spec 1033 17 1478
spec 4242 1 4243
mp 2916 4244 1478
subst 2881 1 51 4245 2883
spec 4242 5 4243
mp 4235 4247 1478
subst 4241 51 1 4246 4248
intro 4249
intro 4250
gen 4251
gen 4252
mp 4239 4240 4253
= 17 2965
imp 4255 89
imp 2964 4256
imp 4257 89
imp 4258 89
all 4259
imp 2271 299
all 4261
all 4262
= 304 2277
imp 4264 89
all 4265
imp 4266 89
+ 2282 112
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
imp 258 4279
imp 4280 89
imp 4281 89
all 4282
imp 4283 89
imp 4284 89
all 4285
imp 4286 89
imp 2680 2243
imp 4288 89
imp 4289 89
imp 258 4290
imp 4291 89
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
all 4296
imp 4297 89
imp 4298 2990
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4287 4303
imp 944 1397
all 4305
all 4306
imp 4307 1047
imp 4308 89
imp 4309 89
imp 258 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 1062 1309
all 4319
all 4320
imp 4321 1097
imp 4322 89
imp 4323 89
imp 258 4324
imp 4325 89
imp 4326 89
all 4327
imp 4328 89
imp 4329 89
all 4330
imp 4331 89
imp 4332 3664
imp 4333 89
imp 4334 89
all 4335
imp 4336 89
imp 4318 4337
all 4338
spec 1119 112 1478
spec 4339 17 4340
spec 4304 5 4341
mp 4205 4342 1478
= 17 2988
imp 4344 89
imp 4298 4345
imp 4346 89
imp 4347 89
all 4348
imp 4263 2291
imp 4350 89
imp 4351 89
imp 258 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4357 89
all 4358
imp 4359 89
imp 2354 1397
all 4361
all 4362
= 304 2360
imp 4364 89
all 4365
imp 4366 89
+ 2365 112
= 17 4368
imp 4369 89
all 4370
imp 4371 89
imp 4372 89
imp 4367 4373
imp 4374 89
imp 4375 89
imp 4363 4376
imp 4377 89
imp 4378 89
imp 258 4379
imp 4380 89
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 2741 2325
imp 4388 89
imp 4389 89
imp 258 4390
imp 4391 89
imp 4392 89
all 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 3664
imp 4399 89
imp 4400 89
all 4401
imp 4402 89
imp 4387 4403
spec 3691 112 3692
spec 4404 5 4405
mp 4360 4406 1478
= 112 17
= 127 1
* 17 259
= 4410 1
= 1 112
mp 4344 1478 1478
intro 4413
intro 4414
mp 4346 1478 4415
intro 4416
dne 4417
refl 17
law 4419
subst 4412 17 2988 4418 4420
= 4410 2103
= 735 2229
imp 4423 89
all 4424
imp 4425 89
+ 2234 127
= 17 4427
imp 4428 89
all 4429
imp 4430 89
imp 4431 89
imp 4426 4432
imp 4433 89
imp 4434 89
imp 2680 4435
imp 4436 89
imp 4437 89
imp 258 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 4443 89
all 4444
imp 4445 89
= 2111 2311
imp 4447 89
all 4448
imp 4449 89
+ 2316 337
= 17 4451
imp 4452 89
all 4453
imp 4454 89
imp 4455 89
imp 4450 4456
imp 4457 89
imp 4458 89
imp 2741 4459
imp 4460 89
imp 4461 89
imp 258 4462
imp 4463 89
imp 4464 89
all 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4398 4241
imp 4470 4471
imp 3349 104
imp 2821 4473
all 4474
spec 4475 5 1478
spec 4472 1 4476
= 112 338
imp 4478 89
imp 4446 4479
mp 4446 1478 1478
intro 4481
intro 4482
mp 4480 1478 4483
intro 4484
dne 4485
mp 4446 4477 4486
mp 4298 1478 1478
intro 4488
intro 4489
mp 4346 1478 4490
intro 4491
dne 4492
mp 4298 4487 4493
refl 338
law 4495
subst 4422 5 1 4494 4496
subst 4411 2988 17 4421 4497
mp 4478 1478 1478
intro 4499
intro 4500
mp 4480 1478 4501
intro 4502
dne 4503
subst 4409 338 17 4498 4504
mp 4408 1478 4505
intro 4506
gen 4507
mp 4349 4407 4508
intro 4509
dne 4510
mp 37 1478 4511
intro 4512
gen 4513
mp 4260 4343 4514
intro 4515
dne 4516
intro 4517
intro 4518
gen 4519
gen 4520
intro 4521
gen 4522
mp 4211 4254 4523
gen 4524
mp 1150 4181 4525
intro 4526
imp 4260 89
= 112 2988
imp 4529 89
imp 4298 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
* 736 17
s 4536
= 7 4537
imp 4538 89
all 4539
imp 4540 89
* 1 4537
+ 4542 5
= 112 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4541 4548
imp 4549 89
imp 4550 89
all 4551
= 337 271
imp 4553 89
all 4554
imp 4555 89
imp 4556 89
imp 269 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
all 4562
spec 518 5 1478
spec 4563 1 4564
spec 516 112 4565
= 127 2103
imp 4567 89
imp 4398 4568
imp 4569 89
imp 4570 89
all 4571
imp 4572 89
spec 4571 1 1478
= 127 251
imp 4575 89
all 4576
imp 4577 89
imp 4578 89
imp 249 4579
imp 4580 89
= 259 271
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 269 4586
imp 4587 89
= 259 291
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 289 4593
imp 4594 89
imp 4588 4595
imp 1201 4596
all 4597
all 4598
= 169 1206
imp 4600 89
all 4601
imp 4602 89
+ 1211 17
= 127 4604
imp 4605 89
all 4606
imp 4607 89
imp 4608 89
imp 4603 4609
imp 4610 89
imp 4611 89
imp 4599 4612
imp 4613 89
imp 4614 89
imp 4581 4615
imp 4616 89
imp 4617 89
all 4618
imp 4619 89
spec 4296 17 1478
* 51 17
s 4622
= 224 4623
imp 4624 89
all 4625
imp 4626 89
* 1 4623
+ 4628 51
= 112 4629
imp 4630 89
all 4631
imp 4632 89
imp 4633 89
imp 4627 4634
imp 4635 89
* 283 127
s 4637
= 1065 4638
imp 4639 89
all 4640
imp 4641 89
* 1 4638
+ 4643 1063
= 337 4644
imp 4645 89
all 4646
imp 4647 89
imp 4648 89
imp 4642 4649
imp 4650 89
imp 899 4651
imp 1062 4652
all 4653
all 4654
imp 4655 4551
imp 4656 89
imp 4657 89
imp 4636 4658
imp 4659 89
spec 4618 5 1478
mp 4636 1478 1478
= 304 2267
imp 4663 89
all 4664
imp 4665 89
= 7 562
imp 4667 89
all 4668
imp 4669 89
* 1 562
+ 4671 5
= 259 4672
imp 4673 89
all 4674
imp 4675 89
imp 4676 89
imp 4670 4677
imp 4678 89
s 303
* 4680 337
s 4681
= 282 4682
imp 4683 89
all 4684
imp 4685 89
* 1 4682
+ 4687 280
= 259 4688
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
imp 4686 4693
imp 4694 89
imp 4679 4695
imp 4666 4696
* 283 259
s 4698
= 1384 4699
imp 4700 89
all 4701
imp 4702 89
* 1 4699
+ 4704 1382
= 696 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4703 4710
imp 4711 89
imp 705 4712
imp 2354 4713
all 4714
spec 4715 5 1478
spec 4697 1 4716
= 1588 2182
imp 4718 89
all 4719
imp 4720 89
= 304 843
imp 4722 89
all 4723
imp 4724 89
imp 2099 1732
imp 4725 4726
= 735 17
imp 4728 89
all 4729
imp 4730 89
= 735 5
imp 4732 89
all 4733
imp 4734 89
imp 108 4735
imp 4731 4736
all 4737
spec 125 6 1478
spec 4738 259 4739
spec 4727 940 4740
mp 1062 4741 1478
spec 102 259 1478
mp 4721 4742 4743
mp 2186 4717 4744
mp 899 4745 1478
intro 4746
intro 4747
gen 4748
gen 4749
mp 4655 1478 4750
mp 4550 4751 1478
intro 4752
mp 4657 4662 4753
intro 4754
mp 4660 4661 4755
intro 4756
mp 4620 4621 4757
intro 4758
mp 4298 1478 4759
* 2193 17
s 4761
= 990 4762
imp 4763 89
all 4764
imp 4765 89
* 1 4762
+ 4767 988
= 112 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4766 4773
imp 4774 89
= 735 4762
imp 4776 89
all 4777
imp 4778 89
+ 4767 127
= 112 4780
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
imp 4779 4785
imp 4786 89
* 2275 112
s 4788
= 2111 4789
imp 4790 89
all 4791
imp 4792 89
* 1 4789
+ 4794 337
= 127 4795
imp 4796 89
all 4797
imp 4798 89
imp 4799 89
imp 4793 4800
imp 4801 89
= 7 4789
imp 4803 89
all 4804
imp 4805 89
+ 4794 5
= 127 4807
imp 4808 89
all 4809
imp 4810 89
imp 4811 89
imp 4806 4812
imp 4813 89
imp 4814 4409
imp 4802 4815
* 2358 127
s 4817
= 169 4818
imp 4819 89
all 4820
imp 4821 89
* 1 4818
+ 4823 17
= 337 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4822 4829
imp 4830 89
= 7 4818
imp 4832 89
all 4833
imp 4834 89
+ 4823 5
= 337 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
imp 4835 4841
imp 4842 89
imp 4843 104
imp 4831 4844
all 4845
= 169 562
imp 4847 89
all 4848
imp 4849 89
+ 4671 17
= 259 4851
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
imp 4850 4856
imp 4857 89
imp 4679 104
imp 4858 4859
all 4860
all 4861
= 696 640
imp 4863 89
all 4864
imp 4865 89
imp 4866 89
imp 638 4867
imp 4868 89
= 696 789
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
imp 788 4874
imp 4875 89
imp 4876 104
imp 4869 4877
all 4878
all 4879
all 4880
spec 802 17 1478
spec 4881 5 4882
spec 4862 305 4883
spec 4846 112 4884
spec 4816 2988 4885
mp 4787 4886 1478
= 2111 736
imp 4888 89
all 4889
imp 4890 89
= 3314 940
imp 4892 89
all 4893
imp 4894 89
* 940 112
s 4896
= 7 4897
imp 4898 89
all 4899
imp 4900 89
* 1 4897
+ 4902 5
= 127 4903
imp 4904 89
all 4905
imp 4906 89
imp 4907 89
imp 4901 4908
imp 4909 89
= 912 4789
imp 4911 89
all 4912
imp 4913 89
+ 4794 910
= 127 4915
imp 4916 89
all 4917
imp 4918 89
imp 4919 89
imp 4914 4920
imp 4921 89
imp 4910 4922
imp 4895 4923
imp 2186 4652
all 4925
spec 4926 127 1478
spec 4924 1 4927
spec 92 305 1478
mp 4891 4928 4929
mp 4550 4930 1478
mp 4775 4887 4931
mp 4529 4760 4932
intro 4933
mp 4532 4574 4934
intro 4935
mp 4573 1478 4936
intro 4937
gen 4938
mp 4552 4566 4939
intro 4940
dne 4941
intro 4942
mp 1046 1478 1478
intro 4944
intro 4945
mp 1048 1478 4946
intro 4947
dne 4948
mp 1046 4943 4949
intro 4950
mp 947 1478 1478
intro 4952
intro 4953
mp 1048 1478 4954
intro 4955
dne 4956
mp 947 4951 4957
intro 4958
mp 1049 1478 1478
intro 4960
intro 4961
mp 1051 1478 4962
intro 4963
dne 4964
mp 1049 4959 4965
intro 4966
mp 258 1478 1478
intro 4968
intro 4969
mp 1051 1478 4970
intro 4971
dne 4972
mp 258 4967 4973
intro 4974
mp 1052 4975 1478
mp 4535 1478 4976
intro 4977
gen 4978
mp 1054 1478 4979
intro 4980
dne 4981
mp 4528 1478 4982
intro 4983
gen 4984
mp 1057 1478 4985
intro 4986
dne 4987
intro 4988
gen 4989
gen 4990
gen 4991
mp 1120 4527 4992
intro 4993
= 5 51
= 17 51
= 735 4623
imp 4997 89
all 4998
imp 4999 89
+ 4628 127
= 112 5001
imp 5002 89
all 5003
imp 5004 89
imp 5005 89
imp 5000 5006
imp 5007 89
= 7 4623
imp 5009 89
all 5010
imp 5011 89
+ 4628 5
= 112 5013
imp 5014 89
all 5015
imp 5016 89
imp 5017 89
imp 5012 5018
imp 5019 89
= 112 1
imp 5020 5021
imp 5008 5022
* 51 112
s 5024
= 169 5025
imp 5026 89
all 5027
imp 5028 89
* 1 5025
+ 5030 17
= 127 5031
imp 5032 89
all 5033
imp 5034 89
imp 5035 89
imp 5029 5036
imp 5037 89
= 7 5025
imp 5039 89
all 5040
imp 5041 89
+ 5030 5
= 127 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5042 5048
imp 5049 89
imp 5050 104
imp 5038 5051
all 5052
= 259 640
imp 5054 89
all 5055
imp 5056 89
imp 5057 89
imp 638 5058
imp 5059 89
= 259 789
imp 5061 89
all 5062
imp 5063 89
imp 5064 89
imp 788 5065
imp 5066 89
imp 5067 104
imp 5060 5068
all 5069
all 5070
all 5071
spec 802 5 1478
spec 5072 1 5073
spec 800 0 5074
spec 5053 17 5075
spec 5023 51 5076
mp 1018 5077 1478
mp 258 5078 1478
intro 5079
mp 1018 1478 1478
intro 5081
intro 5082
mp 1020 1478 5083
intro 5084
dne 5085
mp 1018 5080 5086
intro 5087
mp 1006 1478 1478
intro 5089
intro 5090
mp 1020 1478 5091
intro 5092
dne 5093
mp 1006 5088 5094
intro 5095
mp 1021 1478 1478
intro 5097
intro 5098
mp 1023 1478 5099
intro 5100
dne 5101
mp 1021 5096 5102
intro 5103
mp 1023 1478 4970
intro 5105
dne 5106
mp 258 5104 5107
intro 5108
mp 1024 5109 1478
mp 4996 1478 5110
intro 5111
gen 5112
mp 1026 1478 5113
intro 5114
dne 5115
mp 4995 1478 5116
intro 5117
gen 5118
mp 1029 1478 5119
intro 5120
dne 5121
intro 5122
gen 5123
gen 5124
mp 1034 4994 5125
intro 5126
imp 1058 89
all 5128
imp 5129 89
imp 985 5130
all 5131
imp 1030 89
all 5133
imp 5134 89
ind 985
spec 5133 51 1478
spec 425 1 1478
mp 425 5137 5138
intro 5139
mp 5135 5136 5140
imp 2953 89
all 5142
imp 5143 89
* 1 17
spec 5142 5145 1478
* 112 259
s 5147
+ 5148 1
= 5149 2195
imp 5150 89
all 5151
imp 5152 89
+ 2200 5147
= 17 5154
imp 5155 89
all 5156
imp 5157 89
imp 5158 89
imp 5153 5159
imp 5160 89
imp 5161 89
imp 2929 5162
imp 5163 89
imp 5164 89
imp 258 5165
imp 5166 89
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
all 5171
imp 5172 89
imp 1108 5173
* 112 696
s 5175
+ 5176 1
= 5177 953
imp 5178 89
all 5179
imp 5180 89
+ 958 5175
= 17 5182
imp 5183 89
all 5184
imp 5185 89
imp 5186 89
imp 5181 5187
imp 5188 89
imp 5189 89
imp 2976 5190
imp 5191 89
imp 5192 89
imp 258 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 332 5201
all 5202
spec 981 17 1478
spec 5203 5 5204
spec 5174 1 5205
mp 939 5206 1478
mp 978 5146 5207
intro 5208
mp 5144 1478 5209
intro 5210
gen 5211
mp 984 1478 5212
intro 5213
dne 5214
intro 5215
gen 5216
mp 5132 5141 5217
gen 5218
mp 987 5127 5219
intro 5220
* 127 259
s 5222
+ 5223 1
= 5224 2195
imp 5225 89
all 5226
imp 5227 89
+ 2200 5222
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 2929 5237
imp 5238 89
imp 5239 89
imp 258 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
* 337 696
s 5249
+ 5250 1
= 5251 2277
imp 5252 89
all 5253
imp 5254 89
+ 2282 5249
= 17 5256
imp 5257 89
all 5258
imp 5259 89
imp 5260 89
imp 5255 5261
imp 5262 89
imp 5263 89
imp 4263 5264
imp 5265 89
imp 5266 89
imp 258 5267
imp 5268 89
imp 5269 89
all 5270
imp 5271 89
imp 5272 89
all 5273
imp 5274 89
= 7 559
imp 5276 89
all 5277
imp 5278 89
* 1 559
+ 5280 5
= 259 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 278
imp 2271 5289
all 5290
all 5291
imp 5292 89
imp 5263 5293
imp 5294 89
imp 5295 89
all 5296
imp 5297 89
imp 5298 89
all 5299
imp 705 278
imp 2354 5301
all 5302
all 5303
imp 5304 89
imp 4375 5305
imp 5306 89
imp 5307 89
all 5308
imp 5309 89
imp 5310 89
all 5311
imp 5312 89
* 17 127
= 279 845
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 842 5319
imp 5320 89
imp 5321 278
imp 263 5322
all 5323
all 5324
imp 5325 89
imp 320 5326
imp 5327 89
imp 5328 89
all 5329
imp 5330 89
imp 5331 89
all 5332
imp 5333 89
all 5334
all 5335
spec 868 5 1478
spec 5336 1 5337
spec 866 303 5338
spec 5313 5314 5339
* 259 843
s 5341
+ 5342 1
= 5343 2360
imp 5344 89
all 5345
imp 5346 89
+ 2365 5341
= 17 5348
imp 5349 89
all 5350
imp 5351 89
imp 5352 89
imp 5347 5353
imp 5354 89
imp 5355 89
imp 4363 5356
imp 5357 89
imp 5358 89
imp 258 5359
imp 5360 89
imp 5361 89
all 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
s 1381
= 169 5368
imp 5369 89
all 5370
imp 5371 89
imp 5372 1309
all 5373
all 5374
* 696 279
s 5376
+ 5377 1
s 2267
* 5379 5
s 5380
= 5378 5381
imp 5382 89
all 5383
imp 5384 89
* 1 5381
+ 5386 5376
= 17 5387
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
imp 5385 5392
imp 5393 89
imp 5394 89
imp 5375 5395
imp 5396 89
imp 5397 89
imp 258 5398
imp 5399 89
imp 5400 89
all 5401
imp 5402 89
imp 5403 89
all 5404
imp 5405 89
= 112 251
imp 5407 89
all 5408
imp 5409 89
imp 5410 89
imp 249 5411
imp 5412 89
= 337 1389
imp 5414 89
all 5415
imp 5416 89
imp 5417 89
imp 1388 5418
imp 5419 89
imp 4559 5420
imp 2354 5421
all 5422
all 5423
= 112 5348
imp 5425 89
all 5426
imp 5427 89
imp 5428 89
imp 5347 5429
imp 5430 89
imp 5431 89
imp 5424 5432
imp 5433 89
imp 5434 89
imp 5413 5435
imp 5436 89
imp 5437 89
all 5438
imp 5439 89
spec 5404 5 1478
spec 5438 1 1478
= 224 5025
imp 5443 89
all 5444
imp 5445 89
+ 5030 51
= 127 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
= 372 940
imp 5455 89
all 5456
imp 5457 89
= 372 2182
imp 5459 89
all 5460
imp 5461 89
* 51 127
s 5463
= 7 5464
imp 5465 89
all 5466
imp 5467 89
* 1 5464
+ 5469 5
= 337 5470
imp 5471 89
all 5472
imp 5473 89
imp 5474 89
imp 5468 5475
imp 5476 89
imp 5477 5020
imp 5462 5478
spec 5291 0 1478
spec 5479 51 5480
spec 430 337 1478
mp 5458 5481 5482
mp 5454 5483 1478
mp 258 1478 5484
= 5 696
imp 5486 89
* 283 337
s 5488
= 282 5489
imp 5490 89
all 5491
imp 5492 89
* 1 5489
+ 5494 280
= 259 5495
imp 5496 89
all 5497
imp 5498 89
imp 5499 89
imp 5493 5500
imp 5501 89
+ 283 1
= 5503 2267
imp 5504 89
all 5505
imp 5506 89
+ 4680 1
= 5508 2350
imp 5509 89
all 5510
imp 5511 89
* 4680 259
s 5513
= 7 5514
imp 5515 89
all 5516
imp 5517 89
* 1 5514
+ 5519 5
= 696 5520
imp 5521 89
all 5522
imp 5523 89
imp 5524 89
imp 5518 5525
imp 5526 89
* 4680 127
s 5528
= 7 5529
imp 5530 89
all 5531
imp 5532 89
* 1 5529
+ 5534 5
= 337 5535
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
imp 5533 5540
imp 5541 89
imp 5527 5542
imp 5512 5543
* 1 843
imp 852 5288
imp 5372 5546
all 5547
spec 5548 6 1478
spec 5544 5545 5549
= 5508 6
imp 5551 89
all 5552
imp 5553 89
imp 1732 5554
spec 175 6 1478
spec 5555 696 5556
mp 1201 5557 1478
mp 5507 5550 5558
= 304 279
imp 5560 89
all 5561
imp 5562 89
* 303 259
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 696 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
= 1384 5514
imp 5579 89
all 5580
imp 5581 89
+ 5519 1382
= 696 5583
imp 5584 89
all 5585
imp 5586 89
imp 5587 89
imp 5582 5588
imp 5589 89
imp 5578 5590
imp 5563 5591
* 283 696
s 5593
= 1296 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 1294
= 843 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 852 5607
imp 2306 5608
all 5609
spec 5610 5 1478
spec 5592 1 5611
mp 1201 5612 1478
all 5548
s 1293
= 169 5615
imp 5616 89
all 5617
imp 5618 89
imp 5619 885
all 5620
all 5621
= 304 2350
imp 5623 89
all 5624
imp 5625 89
imp 796 5578
imp 5626 5627
imp 5622 5628
s 1553
= 169 5630
imp 5631 89
all 5632
imp 5633 89
* 168 279
s 5635
= 7 5636
imp 5637 89
all 5638
imp 5639 89
* 1 5636
+ 5641 5
= 1381 5642
imp 5643 89
all 5644
imp 5645 89
imp 5646 89
imp 5640 5647
imp 5648 89
imp 5649 852
imp 5634 5650
all 5651
all 5652
imp 5288 852
imp 5372 5654
imp 5653 5655
all 5656
* 168 1381
s 5658
= 7 5659
imp 5660 89
all 5661
imp 5662 89
* 1 5659
+ 5664 5
= 1293 5665
imp 5666 89
all 5667
imp 5668 89
imp 5669 89
imp 5663 5670
imp 5671 89
imp 5672 884
imp 689 5673
all 5674
all 5675
imp 705 884
imp 892 5677
imp 5676 5678
all 5679
all 5680
* 168 1293
s 5682
= 7 5683
imp 5684 89
all 5685
imp 5686 89
* 1 5683
+ 5688 5
= 1553 5689
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
imp 5687 5694
imp 5695 89
= 1381 698
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 695 5701
imp 5702 89
imp 5696 5703
imp 689 5704
all 5705
all 5706
= 843 815
imp 5708 89
all 5709
imp 5710 89
imp 5711 89
imp 813 5712
imp 5713 89
imp 5714 5649
imp 892 5715
imp 5707 5716
all 5717
all 5718
all 5719
* 168 1553
s 5721
= 7 5722
imp 5723 89
all 5724
imp 5725 89
* 1 5722
+ 5727 5
= 1631 5728
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
imp 5726 5733
imp 5734 89
imp 5735 705
imp 689 5736
all 5737
all 5738
imp 899 5672
imp 892 5740
imp 5739 5741
all 5742
all 5743
all 5744
all 5745
= 1836 877
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 875 5751
imp 5752 89
imp 5753 705
imp 689 5754
all 5755
all 5756
= 1553 698
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
imp 695 5762
imp 5763 89
imp 899 5764
imp 892 5765
imp 5757 5766
all 5767
all 5768
all 5769
all 5770
all 5771
spec 908 337 1478
spec 5772 127 5773
spec 5746 112 5774
spec 5720 17 5775
spec 5681 2182 5776
spec 5657 5 5777
spec 5629 1 5778
mp 5614 5779 1478
mp 2271 5780 1478
mp 278 5781 1478
mp 5288 5613 5782
mp 5502 5559 5783
intro 5784
= 25 843
imp 5786 89
all 5787
imp 5788 89
imp 4241 89
imp 5790 1732
imp 121 5791
spec 210 5 1478
spec 5792 696 5793
= 304 6
imp 5795 89
all 5796
imp 5797 89
imp 5798 121
spec 458 5 1478
spec 5799 696 5800
mp 2271 5801 1478
mp 5789 5794 5802
mp 5487 5803 1478
mp 1201 5785 5804
mp 298 1478 5805
intro 5806
* 17 1381
s 5808
+ 5809 1
s 6
* 5811 127
s 5812
= 5810 5813
imp 5814 89
all 5815
imp 5816 89
* 1 5813
+ 5818 5808
= 337 5819
imp 5820 89
all 5821
imp 5822 89
imp 5823 89
imp 5817 5824
imp 5825 89
subst 3002 5 696 1478 3010
s 2350
* 5828 127
s 5829
= 1384 5830
imp 5831 89
all 5832
imp 5833 89
* 1 5830
+ 5835 1382
= 337 5836
imp 5837 89
all 5838
imp 5839 89
imp 5840 89
imp 5834 5841
imp 5842 89
* 2267 112
s 5844
= 7 5845
imp 5846 89
all 5847
imp 5848 89
* 1 5845
+ 5850 5
= 127 5851
imp 5852 89
all 5853
imp 5854 89
imp 5855 89
imp 5849 5856
imp 5857 89
+ 2182 1
= 5859 5845
imp 5860 89
all 5861
imp 5862 89
+ 5850 696
= 127 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5863 5869
imp 5870 89
+ 2267 1
* 2350 127
s 5873
= 5872 5874
imp 5875 89
all 5876
imp 5877 89
* 1 5874
+ 5879 843
= 337 5880
imp 5881 89
all 5882
imp 5883 89
imp 5884 89
imp 5878 5885
imp 5886 89
= 7 5874
imp 5888 89
all 5889
imp 5890 89
+ 5879 5
= 337 5892
imp 5893 89
all 5894
imp 5895 89
imp 5896 89
imp 5891 5897
imp 5898 89
= 696 1
imp 5899 5900
imp 5887 5901
* 5368 337
s 5903
= 169 5904
imp 5905 89
all 5906
imp 5907 89
* 1 5904
+ 5909 17
= 259 5910
imp 5911 89
all 5912
imp 5913 89
imp 5914 89
imp 5908 5915
imp 5916 89
= 7 5904
imp 5918 89
all 5919
imp 5920 89
+ 5909 5
= 259 5922
imp 5923 89
all 5924
imp 5925 89
imp 5926 89
imp 5921 5927
imp 5928 89
imp 5929 104
imp 5917 5930
all 5931
= 169 5565
imp 5933 89
all 5934
imp 5935 89
+ 5570 17
= 696 5937
imp 5938 89
all 5939
imp 5940 89
imp 5941 89
imp 5936 5942
imp 5943 89
imp 5578 104
imp 5944 5945
all 5946
all 5947
= 843 640
imp 5949 89
all 5950
imp 5951 89
imp 5952 89
imp 638 5953
imp 5954 89
= 843 789
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 788 5960
imp 5961 89
imp 5962 104
imp 5955 5963
all 5964
all 5965
all 5966
spec 802 112 1478
spec 5967 17 5968
spec 5948 696 5969
spec 5932 259 5970
spec 5902 1 5971
* 2267 337
s 5973
= 5859 5974
imp 5975 89
all 5976
imp 5977 89
* 1 5974
+ 5979 696
= 259 5980
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
imp 5978 5985
imp 5986 89
= 5872 2267
imp 5988 89
all 5989
imp 5990 89
+ 2350 1
= 5992 2350
imp 5993 89
all 5994
imp 5995 89
* 2350 259
s 5997
= 7 5998
imp 5999 89
all 6000
imp 6001 89
* 1 5998
+ 6003 5
= 696 6004
imp 6005 89
all 6006
imp 6007 89
imp 6008 89
imp 6002 6009
imp 6010 89
imp 6011 5899
imp 5996 6012
spec 5548 696 1478
spec 6013 259 6014
spec 92 2182 1478
mp 5991 6015 6016
mp 5987 6017 1478
mp 5871 5972 6018
= 169 603
imp 6020 89
all 6021
imp 6022 89
* 1 603
+ 6024 17
= 337 6025
imp 6026 89
all 6027
imp 6028 89
imp 6029 89
imp 6023 6030
imp 6031 89
subst 6032 5 696 1478 1478
mp 5858 6019 6033
subst 5843 259 1 6034 1478
subst 5826 696 5 5827 6035
mp 298 1478 6036
intro 6037
mp 5487 5807 6038
intro 6039
dne 6040
intro 6041
intro 6042
gen 6043
gen 6044
mp 4263 1478 6045
mp 5263 6046 1478
intro 6047
mp 5266 5485 6048
intro 6049
mp 5269 5442 6050
intro 6051
mp 5440 5441 6052
intro 6053
intro 6054
mp 5292 1478 1478
intro 6056
intro 6057
mp 5294 1478 6058
intro 6059
dne 6060
mp 5292 6055 6061
intro 6062
mp 5263 1478 1478
intro 6064
intro 6065
mp 5294 1478 6066
intro 6067
dne 6068
mp 5263 6063 6069
intro 6070
mp 5295 6071 1478
mp 5406 1478 6072
intro 6073
gen 6074
mp 5297 1478 6075
intro 6076
dne 6077
mp 5367 1478 6078
intro 6079
gen 6080
mp 5300 5340 6081
intro 6082
dne 6083
intro 6084
mp 320 1478 1478
intro 6086
intro 6087
mp 929 1478 6088
intro 6089
dne 6090
mp 320 6085 6091
intro 6092
mp 928 1478 1478
intro 6094
intro 6095
mp 929 1478 6096
intro 6097
dne 6098
mp 928 6093 6099
intro 6100
mp 930 1478 1478
intro 6102
intro 6103
mp 932 1478 6104
intro 6105
dne 6106
mp 930 6101 6107
intro 6108
mp 932 1478 4970
intro 6110
dne 6111
mp 258 6109 6112
intro 6113
mp 933 6114 1478
mp 5275 1478 6115
intro 6116
gen 6117
mp 935 1478 6118
intro 6119
dne 6120
mp 5248 1478 6121
intro 6122
gen 6123
mp 938 1478 6124
intro 6125
dne 6126
intro 6127
gen 6128
gen 6129
gen 6130
mp 982 5221 6131
intro 6132
* 303 696
s 6134
= 7 6135
imp 6136 89
all 6137
imp 6138 89
* 1 6135
+ 6140 5
= 843 6141
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
imp 6139 6146
imp 6147 89
imp 6148 89
all 6149
imp 884 89
all 6151
imp 6152 89
= 1381 271
imp 6154 89
all 6155
imp 6156 89
imp 6157 89
imp 269 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
all 6163
spec 518 259 1478
spec 6164 337 6165
spec 6153 5 6166
= 169 6135
imp 6168 89
all 6169
imp 6170 89
+ 6140 17
= 843 6172
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
imp 6171 6177
imp 6178 89
* 305 843
s 6180
= 7 6181
imp 6182 89
all 6183
imp 6184 89
* 1 6181
+ 6186 5
= 279 6187
imp 6188 89
all 6189
imp 6190 89
imp 6191 89
imp 6185 6192
imp 6193 89
* 305 259
s 6195
= 169 6196
imp 6197 89
all 6198
imp 6199 89
* 1 6196
+ 6201 17
= 696 6202
imp 6203 89
all 6204
imp 6205 89
imp 6206 89
imp 6200 6207
imp 6208 89
= 7 6196
imp 6210 89
all 6211
imp 6212 89
+ 6201 5
= 696 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6213 6219
imp 6220 89
imp 6221 104
imp 6209 6222
* 736 696
s 6224
= 169 6225
imp 6226 89
all 6227
imp 6228 89
* 1 6225
+ 6230 17
= 843 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6229 6236
imp 6237 89
= 7 6225
imp 6239 89
all 6240
imp 6241 89
+ 6230 5
= 843 6243
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
imp 6242 6248
imp 6249 89
imp 6250 104
imp 6238 6251
all 6252
* 303 843
s 6254
= 169 6255
imp 6256 89
all 6257
imp 6258 89
* 1 6255
+ 6260 17
= 279 6261
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
imp 6259 6266
imp 6267 89
= 7 6255
imp 6269 89
all 6270
imp 6271 89
+ 6260 5
= 279 6273
imp 6274 89
all 6275
imp 6276 89
imp 6277 89
imp 6272 6278
imp 6279 89
imp 6280 104
imp 6268 6281
all 6282
all 6283
= 1381 640
imp 6285 89
all 6286
imp 6287 89
imp 6288 89
imp 638 6289
imp 6290 89
= 1381 789
imp 6292 89
all 6293
imp 6294 89
imp 6295 89
imp 788 6296
imp 6297 89
imp 6298 104
imp 6291 6299
all 6300
all 6301
all 6302
spec 802 337 1478
spec 6303 127 6304
spec 6284 17 6305
spec 6253 1 6306
spec 6223 5 6307
= 304 127
imp 6309 89
all 6310
imp 6311 89
= 735 337
imp 6313 89
all 6314
imp 6315 89
imp 6194 6221
imp 6316 6317
imp 263 5650
all 6319
spec 6320 17 1478
spec 6318 1 6321
mp 6312 6322 1478
mp 6148 6323 1478
mp 4679 6308 6324
mp 4858 6325 1478
subst 6194 1 5 6326 1478
mp 6179 1478 6327
intro 6328
gen 6329
mp 6150 6167 6330
intro 6331
dne 6332
intro 6333
intro 6334
intro 6335
gen 6336
gen 6337
gen 6338
gen 6339
gen 6340
gen 6341
gen 6342
mp 909 6133 6343
intro 6344
imp 546 467
imp 376 6346
all 6347
+ 337 17
+ 6349 1
= 6350 5
imp 6351 89
all 6352
imp 6353 89
imp 6354 89
imp 6348 6355
imp 6356 89
imp 6357 89
imp 376 6358
imp 6359 89
imp 6360 89
all 6361
+ 259 112
+ 6363 1
= 6364 5
imp 6365 89
all 6366
imp 6367 89
imp 6368 89
imp 470 6369
imp 6370 89
imp 6371 89
imp 376 6372
imp 6373 89
imp 6374 89
all 6375
imp 6376 89
spec 480 113 1478
spec 6377 5 6378
imp 884 278
imp 1062 6380
all 6381
all 6382
imp 6383 89
imp 1132 6384
imp 6385 89
imp 6386 89
all 6387
imp 6388 89
imp 6389 89
all 6390
imp 6391 89
imp 852 822
imp 263 6393
all 6394
all 6395
imp 6396 89
all 6397
imp 2473 467
imp 376 6399
all 6400
imp 884 822
imp 1062 6402
all 6403
all 6404
imp 6405 89
all 6406
imp 6407 89
imp 1821 6408
imp 6401 6409
imp 376 6410
imp 5649 822
imp 689 6412
all 6413
all 6414
imp 6415 89
all 6416
imp 6417 89
imp 1902 6418
imp 470 6419
imp 376 6420
all 6421
= 1293 698
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
imp 695 6427
imp 6428 89
imp 6429 822
imp 689 6430
all 6431
all 6432
imp 6433 89
all 6434
imp 6435 89
imp 2099 6436
imp 470 6437
imp 376 6438
all 6439
all 6440
spec 835 127 1478
spec 6441 112 6442
spec 6422 17 6443
spec 6411 1 6444
mp 376 6445 1478
mp 6348 6446 1478
= 1276 6349
imp 6448 89
all 6449
imp 6450 89
= 1328 6363
imp 6452 89
all 6453
imp 6454 89
imp 6368 1821
imp 6455 6456
= 1588 17
imp 6458 89
all 6459
imp 6460 89
imp 108 1902
imp 6461 6462
all 6463
spec 125 127 1478
spec 6464 3941 6465
spec 6457 1 6466
= 3941 3941
spec 6449 5 1478
refl 3941
law 6470
mp 6468 6469 6471
intro 6472
mp 6451 6467 6473
mp 6354 6474 1478
mp 1722 6447 6475
imp 5649 278
imp 1201 6477
all 6478
all 6479
imp 6480 89
imp 2123 6481
imp 6482 89
imp 6483 89
all 6484
imp 6485 89
imp 6486 89
all 6487
imp 6488 89
* 736 112
s 6490
= 735 6491
imp 6492 89
all 6493
imp 6494 89
* 1 6491
+ 6496 127
= 5 6497
imp 6498 89
all 6499
imp 6500 89
imp 6501 89
imp 6495 6502
imp 6503 89
= 127 5281
imp 6505 89
all 6506
imp 6507 89
imp 6508 89
imp 5279 6509
imp 6510 89
= 112 5281
imp 6512 89
all 6513
imp 6514 89
imp 6515 89
imp 5279 6516
imp 6517 89
imp 6511 6518
imp 1062 6519
all 6520
all 6521
imp 6522 89
imp 6504 6523
imp 6524 89
imp 6525 89
all 6526
imp 2473 594
imp 376 6528
all 6529
= 8 259
imp 6531 89
all 6532
imp 6533 89
imp 6534 675
imp 376 6535
all 6536
* 940 127
s 6538
= 169 6539
imp 6540 89
all 6541
imp 6542 89
* 1 6539
+ 6544 17
= 5 6545
imp 6546 89
all 6547
imp 6548 89
imp 6549 89
imp 6543 6550
imp 6551 89
= 337 698
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 695 6557
imp 6558 89
imp 6559 712
imp 1201 6560
all 6561
all 6562
imp 6563 89
imp 6552 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 463 6569
imp 6537 6570
imp 671 6571
imp 463 550
imp 376 6573
all 6574
= 5 4851
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
imp 4850 6580
imp 6581 89
= 259 845
imp 6583 89
all 6584
imp 6585 89
imp 6586 89
imp 842 6587
imp 6588 89
= 112 845
imp 6590 89
all 6591
imp 6592 89
imp 6593 89
imp 842 6594
imp 6595 89
imp 6589 6596
imp 689 6597
all 6598
all 6599
imp 6600 89
imp 6582 6601
imp 6602 89
imp 6603 89
all 6604
imp 6605 89
imp 546 6606
imp 6575 6607
imp 542 6608
all 6609
spec 728 1 1478
spec 727 5 6611
spec 6610 112 6612
spec 6572 17 6613
mp 435 6614 1478
mp 6530 6615 1478
= 6364 17
imp 6617 89
all 6618
imp 6619 89
= 113 6363
imp 6621 89
all 6622
imp 6623 89
+ 696 127
= 128 6625
imp 6626 89
all 6627
imp 6628 89
+ 6625 1
= 6630 5
imp 6631 89
all 6632
imp 6633 89
imp 6634 807
imp 6629 6635
imp 108 1722
imp 1817 6637
all 6638
spec 125 17 1478
spec 6639 6349 6640
spec 6636 5 6641
+ 17 337
= 6643 6349
spec 6622 337 1478
spec 3889 337 3890
mp 6644 6645 6646
intro 6647
mp 6624 6642 6648
mp 6620 6649 1478
mp 117 6616 6650
= 3314 2229
imp 6652 89
all 6653
imp 6654 89
+ 2234 259
= 17 6656
imp 6657 89
all 6658
imp 6659 89
imp 6660 89
imp 6655 6661
imp 6662 89
imp 5672 278
imp 2224 6664
all 6665
all 6666
imp 6667 89
imp 6663 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
spec 6674 1 1478
imp 884 6518
imp 1062 6678
all 6679
all 6680
imp 6681 89
imp 6504 6682
imp 6683 89
spec 6484 17 1478
mp 6504 1478 1478
= 337 5571
imp 6687 89
all 6688
imp 6689 89
imp 6690 89
imp 5569 6691
imp 6692 89
= 127 5571
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
imp 5569 6698
imp 6699 89
imp 6693 6700
imp 4725 6701
= 337 845
imp 6703 89
all 6704
imp 6705 89
imp 6706 89
imp 842 6707
imp 6708 89
imp 6589 6709
imp 2224 6710
all 6711
spec 6712 5 1478
spec 6702 1 6713
mp 1062 6714 1478
* 303 279
s 6716
= 7 6717
imp 6718 89
all 6719
imp 6720 89
* 1 6717
+ 6722 5
= 1381 6723
imp 6724 89
all 6725
imp 6726 89
imp 6727 89
imp 6721 6728
imp 6729 89
imp 6730 6693
imp 4725 6731
imp 5672 6589
imp 2224 6733
all 6734
spec 6735 5 1478
spec 6732 1 6736
mp 1062 6737 1478
mp 884 6738 1478
mp 6511 6715 6739
intro 6740
intro 6741
gen 6742
gen 6743
mp 6681 6686 6744
intro 6745
mp 6684 6685 6746
intro 6747
mp 6486 6677 6748
intro 6749
intro 6750
mp 6522 1478 1478
intro 6752
intro 6753
mp 6524 1478 6754
intro 6755
dne 6756
mp 6522 6751 6757
intro 6758
intro 6686
intro 6760
mp 6524 1478 6761
intro 6762
dne 6763
mp 6504 6759 6764
intro 6765
mp 6525 6766 1478
mp 6676 1478 6767
intro 6768
gen 6769
mp 6527 6651 6770
intro 6771
dne 6772
mp 6489 1478 6773
intro 6774
gen 6775
mp 6398 6476 6776
intro 6777
dne 6778
intro 6779
mp 6354 1478 1478
intro 6781
intro 6782
mp 6356 1478 6783
intro 6784
dne 6785
mp 6354 6780 6786
intro 6787
mp 6348 1478 1478
intro 6789
intro 6790
mp 6356 1478 6791
intro 6792
dne 6793
mp 6348 6788 6794
intro 6795
mp 6357 1478 1478
intro 6797
intro 6798
mp 6359 1478 6799
intro 6800
dne 6801
mp 6357 6796 6802
intro 6803
mp 376 1478 1478
intro 6805
intro 6806
mp 6359 1478 6807
intro 6808
dne 6809
mp 376 6804 6810
intro 6811
mp 6360 6812 1478
mp 6392 1478 6813
intro 6814
gen 6815
mp 6362 6379 6816
intro 6817
dne 6818
gen 6819
gen 6820
gen 6821
gen 6822
mp 869 6345 6823
intro 6824
imp 852 6518
imp 2169 6826
all 6827
all 6828
imp 6829 89
all 6830
imp 6831 89
imp 463 6832
all 6833
= 25 17
imp 6835 89
all 6836
imp 6837 89
spec 6833 5 1478
spec 92 5 1478
mp 6838 6839 6840
intro 6841
= 169 305
imp 6843 89
all 6844
imp 6845 89
imp 6846 6826
all 6847
all 6848
imp 6849 89
all 6850
imp 6851 89
imp 601 6852
imp 6833 6853
all 6854
= 2 17
imp 6856 89
all 6857
imp 6858 89
imp 395 823
all 6860
all 6861
imp 6862 89
all 6863
imp 6864 89
imp 6859 6865
ind 6833
= 0 271
imp 6868 89
all 6869
imp 6870 89
imp 6871 89
imp 269 6872
imp 6873 89
imp 5288 6874
imp 395 6875
all 6876
all 6877
spec 6863 0 1478
= 169 17
imp 6880 89
all 6881
imp 6882 89
spec 181 5 1478
= 304 0
imp 6885 89
all 6886
imp 6887 89
imp 97 1732
imp 6888 6889
spec 4738 0 4739
spec 6890 5 6891
mp 395 6892 1478
spec 97 5 1478
mp 6859 6893 6894
mp 6883 6884 6895
intro 6896
dne 6897
intro 6898
intro 6899
gen 6900
gen 6901
mp 6878 6879 6902
intro 6903
intro 6904
mp 6866 6867 6905
mp 463 1478 1478
= 169 736
imp 6908 89
all 6909
imp 6910 89
imp 884 712
imp 6911 6912
all 6913
all 6914
imp 6915 89
all 6916
imp 6917 89
imp 5578 89
all 6919
imp 852 89
all 6921
imp 6922 89
= 279 271
imp 6924 89
all 6925
imp 6926 89
imp 6927 89
imp 269 6928
imp 6929 89
imp 6930 89
all 6931
imp 6932 89
all 6933
spec 518 337 1478
spec 6934 127 6935
spec 6923 5 6936
imp 5649 6596
imp 944 6938
all 6939
all 6940
imp 6941 89
all 6942
imp 6943 89
* 305 337
s 6945
= 169 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 17
= 5 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6709 6596
imp 263 6960
all 6961
all 6962
imp 6963 89
imp 6959 6964
imp 6965 89
imp 6966 89
all 6967
= 59 259
imp 6969 89
all 6970
imp 6971 89
imp 2473 6972
imp 376 6973
all 6974
* 736 259
s 6976
= 169 6977
imp 6978 89
all 6979
imp 6980 89
* 1 6977
+ 6982 17
= 5 6983
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 6981 6988
imp 6989 89
= 259 877
imp 6991 89
all 6992
imp 6993 89
imp 6994 89
imp 875 6995
imp 6996 89
= 112 877
imp 6998 89
all 6999
imp 7000 89
imp 7001 89
imp 875 7002
imp 7003 89
imp 6997 7004
imp 1062 7005
all 7006
all 7007
imp 7008 89
imp 6990 7009
imp 7010 89
imp 7011 89
all 7012
imp 7013 89
imp 2473 7014
imp 6975 7015
imp 1262 7016
= 372 259
imp 7018 89
all 7019
imp 7020 89
= 59 696
imp 7022 89
all 7023
imp 7024 89
imp 463 7025
imp 376 7026
all 7027
= 5 6172
imp 7029 89
all 7030
imp 7031 89
imp 7032 89
imp 6171 7033
imp 7034 89
= 696 5642
imp 7036 89
all 7037
imp 7038 89
imp 7039 89
imp 5640 7040
imp 7041 89
= 112 5642
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 5640 7047
imp 7048 89
imp 7042 7049
imp 689 7050
all 7051
all 7052
imp 7053 89
imp 7035 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 6534 7059
imp 7028 7060
imp 7021 7061
all 7062
= 843 698
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
imp 695 7068
imp 7069 89
imp 7070 712
imp 689 7071
all 7072
all 7073
imp 7074 89
imp 685 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 463 7080
imp 678 7081
imp 671 7082
all 7083
all 7084
spec 728 5 1478
spec 7085 112 7086
spec 7063 17 7087
spec 7017 1 7088
mp 542 7089 1478
= 8 696
imp 7091 89
all 7092
imp 7093 89
imp 7094 6972
imp 376 7095
spec 7096 1 1478
mp 376 7097 1478
= 128 259
imp 7099 89
all 7100
imp 7101 89
= 25 337
imp 7103 89
all 7104
imp 7105 89
imp 1722 108
imp 7106 7107
spec 125 1 1478
spec 124 112 7109
spec 7108 337 7110
mp 546 7111 1478
mp 7102 7112 1478
mp 6534 7098 7113
intro 7114
intro 7115
gen 7116
mp 553 7090 7117
= 1588 127
imp 7119 89
all 7120
imp 7121 89
imp 2099 108
imp 5789 7123
spec 124 259 7109
spec 7124 112 7125
* 305 696
s 7127
= 7 7128
imp 7129 89
all 7130
imp 7131 89
* 1 7128
+ 7133 5
= 843 7134
imp 7135 89
all 7136
imp 7137 89
imp 7138 89
imp 7132 7139
imp 7140 89
= 8 843
imp 7142 89
all 7143
imp 7144 89
imp 7141 7145
= 8 279
imp 7147 89
all 7148
imp 7149 89
imp 884 7150
all 7151
= 8 1381
imp 7153 89
all 7154
imp 7155 89
imp 6160 7156
all 7157
all 7158
spec 733 259 1478
spec 7159 337 7160
spec 7152 17 7161
spec 7146 1 7162
mp 5578 7163 1478
mp 7094 7126 7164
mp 7122 7165 1478
mp 546 7118 7166
imp 5672 7004
imp 2186 7168
all 7169
all 7170
imp 7171 89
all 7172
imp 7173 89
spec 7172 1 1478
= 5 337
imp 7176 89
= 304 696
imp 7178 89
all 7179
imp 7180 89
= 259 6273
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 6272 7186
imp 7187 89
= 127 6273
imp 7189 89
all 7190
imp 7191 89
imp 7192 89
imp 6272 7193
imp 7194 89
imp 7188 7195
imp 7181 7196
= 337 5642
imp 7198 89
all 7199
imp 7200 89
imp 7201 89
imp 5640 7202
imp 7203 89
imp 7042 7204
imp 1201 7205
all 7206
spec 7207 5 1478
spec 7197 1 7208
mp 263 7209 1478
* 303 1381
s 7211
= 7 7212
imp 7213 89
all 7214
imp 7215 89
* 1 7212
+ 7217 5
= 1293 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7216 7223
imp 7224 89
imp 7225 7188
imp 7181 7226
imp 5696 7042
imp 1201 7228
all 7229
spec 7230 5 1478
spec 7227 1 7231
mp 263 7232 1478
mp 5649 7233 1478
mp 6709 7210 7234
intro 7235
= 25 259
imp 7237 89
all 7238
imp 7239 89
spec 5792 337 5793
spec 5799 337 5800
mp 944 7242 1478
mp 7240 7241 7243
mp 7177 7244 1478
mp 263 7236 7245
mp 6596 1478 7246
intro 7247
* 6 843
s 7249
= 169 7250
imp 7251 89
all 7252
imp 7253 89
* 1 7250
+ 7255 17
= 127 7256
imp 7257 89
all 7258
imp 7259 89
imp 7260 89
imp 7254 7261
imp 7262 89
subst 3002 5 337 1478 3010
* 940 279
s 7265
= 7 7266
imp 7267 89
all 7268
imp 7269 89
* 1 7266
+ 7271 5
= 1381 7272
imp 7273 89
all 7274
imp 7275 89
imp 7276 89
imp 7270 7277
imp 7278 89
* 2182 843
s 7280
= 7 7281
imp 7282 89
all 7283
imp 7284 89
* 1 7281
+ 7286 5
= 127 7287
imp 7288 89
all 7289
imp 7290 89
imp 7291 89
imp 7285 7292
imp 7293 89
= 735 7266
imp 7295 89
all 7296
imp 7297 89
+ 7271 127
= 1381 7299
imp 7300 89
all 7301
imp 7302 89
imp 7303 89
imp 7298 7304
imp 7305 89
* 2182 1381
s 7307
= 2111 7308
imp 7309 89
all 7310
imp 7311 89
* 1 7308
+ 7313 337
= 1293 7314
imp 7315 89
all 7316
imp 7317 89
imp 7318 89
imp 7312 7319
imp 7320 89
= 7 7308
imp 7322 89
all 7323
imp 7324 89
+ 7313 5
= 1293 7326
imp 7327 89
all 7328
imp 7329 89
imp 7330 89
imp 7325 7331
imp 7332 89
imp 7333 4409
imp 7321 7334
* 2267 1293
s 7336
= 169 7337
imp 7338 89
all 7339
imp 7340 89
* 1 7337
+ 7342 17
= 1553 7343
imp 7344 89
all 7345
imp 7346 89
imp 7347 89
imp 7341 7348
imp 7349 89
= 7 7337
imp 7351 89
all 7352
imp 7353 89
+ 7342 5
= 1553 7355
imp 7356 89
all 7357
imp 7358 89
imp 7359 89
imp 7354 7360
imp 7361 89
imp 7362 104
imp 7350 7363
all 7364
* 303 1553
s 7366
= 169 7367
imp 7368 89
all 7369
imp 7370 89
* 1 7367
+ 7372 17
= 1631 7373
imp 7374 89
all 7375
imp 7376 89
imp 7377 89
imp 7371 7378
imp 7379 89
= 7 7367
imp 7381 89
all 7382
imp 7383 89
+ 7372 5
= 1631 7385
imp 7386 89
all 7387
imp 7388 89
imp 7389 89
imp 7384 7390
imp 7391 89
imp 7392 104
imp 7380 7393
all 7394
all 7395
= 1836 640
imp 7397 89
all 7398
imp 7399 89
imp 7400 89
imp 638 7401
imp 7402 89
= 1836 789
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
imp 788 7408
imp 7409 89
imp 7410 104
imp 7403 7411
all 7412
all 7413
all 7414
spec 802 279 1478
spec 7415 843 7416
spec 7396 337 7417
spec 7365 112 7418
spec 7335 1 7419
mp 7306 7420 1478
mp 7279 7421 1478
subst 7294 112 1 7422 1478
intro 7423
* 6 1381
s 7425
= 169 7426
imp 7427 89
all 7428
imp 7429 89
* 1 7426
+ 7431 17
= 1293 7432
imp 7433 89
all 7434
imp 7435 89
imp 7436 89
imp 7430 7437
imp 7438 89
= 1 259
refl 337
law 7441
subst 7440 337 5 7264 7442
subst 7439 5 337 7443 1478
mp 7279 7424 7444
subst 7263 337 5 7264 7445
mp 6596 1478 7446
intro 7447
mp 7177 7248 7448
intro 7449
dne 7450
intro 7451
intro 7452
gen 7453
gen 7454
mp 6941 7175 7455
intro 7456
intro 7457
mp 6963 1478 1478
intro 7459
intro 7460
mp 6965 1478 7461
intro 7462
dne 7463
mp 6963 7458 7464
intro 7465
mp 6959 1478 1478
intro 7467
intro 7468
mp 6965 1478 7469
intro 7470
dne 7471
mp 6959 7466 7472
intro 7473
mp 6966 7474 1478
mp 7174 1478 7475
intro 7476
gen 7477
mp 6968 7167 7478
intro 7479
dne 7480
mp 6944 1478 7481
intro 7482
gen 7483
mp 6920 6937 7484
intro 7485
dne 7486
mp 6918 1478 7487
intro 7488
gen 7489
mp 6831 6907 7490
intro 7491
dne 7492
intro 7493
= 25 168
imp 7495 89
all 7496
imp 7497 89
imp 186 108
imp 7498 7499
spec 124 193 7109
spec 7500 17 7501
spec 102 1 1478
mp 102 7502 7503
mp 601 7504 1478
mp 463 7494 7505
intro 7506
intro 7507
gen 7508
mp 6855 6906 7509
mp 6834 6842 7510
intro 7511
intro 7512
intro 7513
gen 7514
gen 7515
gen 7516
gen 7517
mp 836 6825 7518
intro 7519
+ 648 5
= 7521 337
imp 7522 89
all 7523
imp 7524 89
imp 7525 89
imp 788 7526
imp 7527 89
+ 648 17
= 7529 337
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
imp 638 7534
imp 7535 89
= 304 6946
imp 7537 89
all 7538
imp 7539 89
* 6946 1
+ 7541 112
= 7542 259
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
= 7 6946
imp 7550 89
all 7551
imp 7552 89
+ 7541 5
= 7554 259
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 4241
imp 7549 7562
* 6977 1
+ 7564 17
= 7565 696
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 6981 7570
imp 7571 89
= 7 6977
imp 7573 89
all 7574
imp 7575 89
+ 7564 5
= 7577 696
imp 7578 89
all 7579
imp 7580 89
imp 7581 89
imp 7576 7582
imp 7583 89
imp 7584 104
imp 7572 7585
all 7586
= 759 843
imp 7588 89
all 7589
imp 7590 89
imp 7591 89
imp 758 7592
imp 7593 89
= 487 843
imp 7595 89
all 7596
imp 7597 89
imp 7598 89
imp 485 7599
imp 7600 89
imp 7601 104
imp 7594 7602
all 7603
all 7604
spec 778 127 1478
spec 7605 264 7606
spec 7587 5 7607
spec 7563 1 7608
+ 6951 5
= 259 7610
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
imp 7553 7615
imp 7616 89
imp 7617 7561
* 691 1
+ 7619 5
= 7620 696
imp 7621 89
all 7622
imp 7623 89
imp 7624 89
imp 695 7625
imp 7626 89
imp 705 7627
all 7628
= 843 271
imp 7630 89
all 7631
imp 7632 89
imp 7633 89
imp 269 7634
imp 7635 89
= 501 843
imp 7637 89
all 7638
imp 7639 89
imp 7640 89
imp 269 7641
imp 7642 89
imp 7636 7643
all 7644
all 7645
spec 783 127 1478
spec 7646 112 7647
spec 7629 17 7648
spec 7618 5 7649
mp 647 7650 1478
mp 7536 7609 7651
spec 7618 1 7649
mp 796 7653 1478
mp 7528 7652 7654
intro 7655
intro 7656
gen 7657
gen 7658
gen 7659
gen 7660
gen 7661
mp 803 7520 7662
intro 7663
mp 269 1478 1478
intro 7665
intro 7666
mp 277 1478 7667
intro 7668
dne 7669
mp 269 1478 7670
mp 275 1478 1478
intro 7672
intro 7673
mp 277 1478 7674
intro 7675
dne 7676
spec 7531 1 1478
* 606 5
+ 7679 17
= 7680 1
= 1 337
refl 127
law 7683
subst 7682 127 271 1478 7684
= 7680 42
= 648 639
spec 66 265 1478
spec 7687 1 7688
refl 501
law 7690
subst 7686 500 270 7689 7691
subst 7681 271 127 7685 7692
mp 502 7678 7693
intro 7694
mp 7533 1478 7695
intro 7696
gen 7697
mp 274 7677 7698
intro 7699
dne 7700
mp 505 7671 7701
intro 7702
intro 7703
gen 7704
gen 7705
gen 7706
gen 7707
mp 784 7664 7708
intro 7709
imp 745 89
all 7711
+ 306 17
= 741 7713
+ 1 127
= 7715 3888
= 127 112
imp 7716 7717
= 3867 13
= 337 5
imp 7719 7720
all 7721
spec 46 112 1478
spec 7722 17 7723
spec 7718 306 7724
+ 4536 127
= 7726 1
= 259 1
* 736 1
+ 7729 112
+ 4536 112
= 7730 7731
imp 463 4241
imp 121 7733
spec 214 5 1478
spec 7734 1 7735
= 304 736
imp 7737 89
all 7738
imp 7739 89
= 735 940
imp 7741 89
all 7742
imp 7743 89
+ 1082 112
= 7745 259
+ 7729 127
= 7747 259
imp 7748 204
imp 7746 7749
imp 7744 7750
= 2111 2182
imp 7752 89
all 7753
imp 7754 89
+ 1205 127
= 7756 696
* 940 1
+ 7758 337
= 7759 696
imp 7760 204
imp 7757 7761
imp 7755 7762
all 7763
= 3314 2267
imp 7765 89
all 7766
imp 7767 89
+ 2228 337
= 7769 843
* 2182 1
+ 7771 17
= 7772 843
imp 7773 204
imp 7770 7774
imp 7768 7775
all 7776
all 7777
= 735 2350
imp 7779 89
all 7780
imp 7781 89
+ 2310 112
= 7783 279
* 2267 1
+ 7785 17
= 7786 279
imp 7787 204
imp 7784 7788
imp 7782 7789
all 7790
all 7791
all 7792
= 741 1381
= 744 1381
imp 7795 204
imp 7794 7796
imp 740 7797
all 7798
all 7799
all 7800
all 7801
spec 753 337 1478
spec 7802 127 7803
spec 7793 17 7804
spec 7778 112 7805
spec 7764 1 7806
spec 7751 5 7807
mp 7740 7808 1478
mp 745 7809 1478
mp 742 7810 1478
mp 108 7736 7811
= 2111 940
imp 7813 89
all 7814
imp 7815 89
= 7726 259
= 7730 259
imp 7818 463
imp 7817 7819
imp 7816 7820
= 3314 2182
imp 7822 89
all 7823
imp 7824 89
+ 1205 337
= 7826 696
+ 7758 127
= 7828 696
imp 7829 204
imp 7827 7830
imp 7825 7831
all 7832
= 5859 2267
imp 7834 89
all 7835
imp 7836 89
+ 2228 259
= 7838 843
imp 7839 7774
imp 7837 7840
all 7841
all 7842
spec 7793 112 7804
spec 7843 17 7844
spec 7833 5 7845
spec 7821 1 7846
mp 740 7847 1478
mp 742 7848 1478
mp 745 7849 1478
mp 204 7812 7850
subst 3002 5 1 7851 3010
subst 2881 1 5 7852 2883
refl 7713
law 7854
subst 7732 5 1 7853 7855
= 1 7745
refl 744
law 7858
subst 7857 744 337 1478 7859
subst 7728 744 7713 7856 7860
subst 7727 337 7713 7861 1478
mp 7714 7725 7862
mp 4408 1478 7863
intro 7864
gen 7865
mp 7712 1478 7866
intro 7867
dne 7868
mp 37 1478 7869
intro 7870
gen 7871
mp 762 1478 7872
intro 7873
dne 7874
intro 7875
mp 770 1478 1478
intro 7877
intro 7878
mp 772 1478 7879
intro 7880
dne 7881
mp 770 7876 7882
intro 7883
mp 485 1478 1478
intro 7885
intro 7886
mp 772 1478 7887
intro 7888
dne 7889
mp 485 7884 7890
intro 7891
mp 773 7892 1478
intro 7893
mp 763 1478 1478
intro 7895
intro 7896
mp 765 1478 7897
intro 7898
dne 7899
mp 763 7894 7900
intro 7901
mp 758 1478 1478
intro 7903
intro 7904
mp 765 1478 7905
intro 7906
dne 7907
mp 758 7902 7908
intro 7909
mp 766 7910 1478
intro 7911
intro 7912
gen 7913
gen 7914
gen 7915
gen 7916
mp 779 7710 7917
intro 7918
s 7726
+ 7920 1
= 7921 7726
imp 7922 89
all 7923
imp 7924 89
spec 181 741 1478
+ 7745 1
= 7927 7726
imp 7928 89
all 7929
imp 7930 89
= 7921 7745
imp 7932 89
all 7933
imp 7934 89
+ 4896 337
s 7936
+ 7937 1
* 940 17
+ 7939 127
= 7938 7940
imp 7941 89
all 7942
imp 7943 89
+ 7940 1
= 7945 5
imp 7946 89
all 7947
imp 7948 89
= 7938 5
imp 7950 89
all 7951
imp 7952 89
imp 7949 7953
imp 7944 7954
* 2182 127
+ 7956 259
s 7957
+ 7958 1
= 7959 17
imp 7960 89
all 7961
imp 7962 89
= 7959 5
imp 7964 89
all 7965
imp 7966 89
imp 108 7967
imp 7963 7968
all 7969
s 741
spec 125 7971 1478
spec 7970 744 7972
spec 7955 741 7973
+ 4536 736
+ 7975 1
= 7976 7745
imp 7977 89
all 7978
imp 7979 89
= 7921 7975
imp 7981 89
all 7982
imp 7983 89
+ 4896 940
= 7938 7985
imp 7986 89
all 7987
imp 7988 89
+ 7985 1
= 7990 5
imp 7991 89
all 7992
imp 7993 89
imp 7994 7953
imp 7989 7995
+ 306 305
spec 7970 7997 7972
spec 7996 744 7998
+ 4536 305
+ 8000 1
= 8001 7975
imp 8002 89
all 8003
imp 8004 89
= 7921 8000
imp 8006 89
all 8007
imp 8008 89
+ 4896 736
= 7938 8010
imp 8011 89
all 8012
imp 8013 89
+ 8010 1
= 8015 5
imp 8016 89
all 8017
imp 8018 89
imp 8019 7953
imp 8014 8020
+ 306 303
spec 7970 8022 7972
spec 8021 7997 8023
= 7971 8022
= 7920 1
imp 8026 7953
spec 110 7971 1478
spec 8027 8022 8028
= 1 8000
addS 306 112
law 8031
refl 8022
law 8033
subst 8030 8022 7971 8032 8034
mp 8025 8029 8035
mp 8009 8024 8036
+ 4536 1
= 8038 4536
imp 8039 89
all 8040
imp 8041 89
+ 4896 1
= 8043 4896
imp 8044 89
all 8045
imp 8046 89
= 2111 5
imp 8048 89
all 8049
imp 8050 89
+ 4896 5
= 8015 8052
imp 8053 89
all 8054
imp 8055 89
imp 8051 8056
imp 8047 8057
+ 7956 1
= 8059 7956
imp 8060 89
all 8061
imp 8062 89
+ 7956 17
+ 8064 1
+ 7956 5
= 8065 8066
imp 8067 89
all 8068
imp 8069 89
imp 108 8070
imp 8063 8071
all 8072
+ 5973 1
= 8074 112
imp 8075 89
all 8076
imp 8077 89
+ 5973 17
+ 8079 1
= 8080 135
imp 8081 89
all 8082
imp 8083 89
imp 108 8084
imp 8078 8085
all 8086
all 8087
spec 144 306 1478
spec 8088 306 8089
spec 8073 303 8090
spec 8058 305 8091
spec 92 306 1478
mp 8042 8092 8093
mp 740 8094 1478
mp 8005 8037 8095
mp 7984 7999 8096
+ 1082 1
= 8098 7745
imp 8099 89
all 8100
imp 8101 89
= 7976 1082
imp 8103 89
all 8104
imp 8105 89
= 7990 7939
imp 8107 89
all 8108
imp 8109 89
+ 7939 1
= 8111 5
imp 8112 89
all 8113
imp 8114 89
imp 8115 7994
imp 8110 8116
+ 7956 2182
+ 8118 1
= 8119 17
imp 8120 89
all 8121
imp 8122 89
= 8119 5
imp 8124 89
all 8125
imp 8126 89
imp 108 8127
imp 8123 8128
all 8129
spec 125 7997 1478
spec 8130 743 8131
spec 8117 744 8132
* 736 168
+ 8134 1
= 8135 1082
imp 8136 89
all 8137
imp 8138 89
= 7976 8134
imp 8140 89
all 8141
imp 8142 89
* 940 303
= 7990 8144
imp 8145 89
all 8146
imp 8147 89
+ 8144 1
= 8149 5
imp 8150 89
all 8151
imp 8152 89
imp 8153 7994
imp 8148 8154
* 305 6
spec 8130 8156 8131
spec 8155 743 8157
= 7997 8156
= 7975 1
imp 8160 7994
spec 110 7997 1478
spec 8161 8156 8162
= 1 8134
mulS 305 5
law 8165
refl 8156
law 8167
subst 8164 8156 7997 8166 8168
mp 8159 8163 8169
mp 8143 8158 8170
= 8149 1205
imp 8172 89
all 8173
imp 8174 89
imp 1732 8175
imp 4895 8176
= 5859 2182
imp 8178 89
all 8179
imp 8180 89
* 2182 17
+ 8182 1
= 8183 2228
imp 8184 89
all 8185
imp 8186 89
imp 108 8187
imp 8181 8188
all 8189
= 5872 112
imp 8191 89
all 8192
imp 8193 89
* 2267 17
+ 8195 1
= 8196 148
imp 8197 89
all 8198
imp 8199 89
imp 108 8200
imp 8194 8201
all 8202
all 8203
spec 157 305 1478
spec 8204 305 8205
spec 8190 6 8206
spec 8177 1 8207
mp 4891 8208 4929
mp 186 8209 1478
mp 8139 8171 8210
mp 8106 8133 8211
= 744 744
spec 8100 17 1478
mp 8213 8214 7859
intro 8215
mp 8102 8212 8216
mp 7980 8097 8217
mp 7935 7974 8218
= 744 741
= 7745 1
imp 8221 7949
spec 110 744 1478
spec 8222 741 8223
= 1 7726
refl 741
law 8226
subst 8225 741 337 1478 8227
subst 8221 337 741 8228 1478
mp 8220 8224 8229
mp 7931 8219 8230
mp 7925 7926 8231
intro 8232
imp 204 89
spec 221 1 1478
spec 220 5 8235
mp 8234 8236 1478
mp 186 8233 8237
intro 8238
dne 8239
intro 8240
intro 8241
intro 8242
gen 8243
gen 8244
gen 8245
gen 8246
gen 8247
gen 8248
mp 754 7919 8249
intro 8250
+ 5 270
= 8252 127
spec 7104 270 1478
* 5 606
+ 17 8255
= 8256 1
= 25 42
spec 15 5 1478
spec 8258 270 8259
subst 8257 271 127 7685 8260
mp 8253 8254 8261
intro 8262
mp 7106 1478 8263
intro 8264
gen 8265
mp 274 7677 8266
intro 8267
dne 8268
intro 8269
gen 8270
gen 8271
gen 8272
gen 8273
mp 734 8251 8274
intro 8275
* 6 337
s 8277
* 8278 1
* 6946 17
s 8280
= 8279 8281
imp 8282 89
all 8283
imp 8284 89
imp 336 8285
all 8286
imp 8287 89
all 8288
imp 204 550
imp 376 8290
all 8291
* 6 259
s 8293
* 8294 1
* 5565 17
s 8296
= 8295 8297
imp 8298 89
all 8299
imp 8300 89
imp 601 8301
all 8302
imp 8303 89
all 8304
imp 8305 89
imp 8292 8306
imp 542 8307
spec 620 17 1478
spec 8308 5 8309
mp 671 8310 1478
mp 678 8311 1478
+ 6951 112
= 5 8313
imp 8314 89
all 8315
imp 8316 89
imp 8317 89
imp 7540 8318
imp 8319 89
imp 852 6596
imp 263 8321
all 8322
all 8323
imp 8324 89
imp 8320 8325
imp 8326 89
imp 8327 89
all 8328
imp 8329 89
s 7679
* 605 337
+ 8332 17
* 8331 8333
+ 337 8334
= 8335 640
imp 8336 89
all 8337
imp 8338 89
imp 8339 89
imp 638 8340
imp 8341 89
* 6977 112
s 8343
* 6976 696
+ 8345 127
* 8344 8346
+ 696 8347
= 8348 698
imp 8349 89
all 8350
imp 8351 89
imp 8352 89
imp 695 8353
imp 8354 89
imp 705 8355
imp 689 8356
all 8357
all 8358
imp 8359 89
imp 8342 8360
imp 8361 89
s 500
* 264 127
+ 8364 5
* 8363 8365
+ 127 8366
spec 8328 8367 1478
= 25 605
imp 8369 89
all 8370
imp 8371 89
imp 121 5798
spec 175 5 1478
spec 8373 264 8374
= 128 605
imp 8376 89
all 8377
imp 8378 89
= 25 127
imp 8380 89
all 8381
imp 8382 89
= 113 337
imp 8384 89
all 8385
imp 8386 89
imp 1722 121
imp 8387 8388
= 128 17
imp 8390 89
all 8391
imp 8392 89
imp 108 807
imp 8393 8394
all 8395
spec 125 5 1478
spec 8396 112 8397
spec 8389 264 8398
mp 8383 8399 1478
+ 5463 1
= 8401 605
imp 8402 89
all 8403
imp 8404 89
= 128 5463
imp 8406 89
all 8407
imp 8408 89
* 51 337
= 1276 8410
imp 8411 89
all 8412
imp 8413 89
+ 8410 1
= 8415 5
imp 8416 89
all 8417
imp 8418 89
imp 8419 1722
imp 8414 8420
spec 2633 5024 2634
spec 8421 264 8422
= 112 5024
imp 4409 1722
spec 110 112 1478
spec 8425 5024 8426
= 1 5463
spec 56 112 1478
refl 5024
law 8430
subst 8428 5024 112 8429 8431
mp 8424 8427 8432
mp 8409 8423 8433
= 128 127
imp 8435 89
all 8436
imp 8437 89
= 372 303
imp 8439 89
all 8440
imp 8441 89
= 372 305
imp 8443 89
all 8444
imp 8445 89
= 8415 306
imp 8447 89
all 8448
imp 8449 89
imp 1722 8450
imp 8446 8451
= 372 736
imp 8453 89
all 8454
imp 8455 89
+ 4622 1
= 8457 1082
imp 8458 89
all 8459
imp 8460 89
imp 108 8461
imp 8456 8462
all 8463
= 8457 148
imp 8465 89
all 8466
imp 8467 89
imp 108 8468
imp 671 8469
all 8470
all 8471
spec 157 51 1478
spec 8472 168 8473
spec 8464 112 8474
spec 8452 112 8475
spec 430 17 1478
mp 8442 8476 8477
spec 92 112 1478
mp 8438 8478 8479
mp 8405 8434 8480
mp 8379 8400 8481
mp 8372 8375 8482
mp 638 1478 8483
* 1 8365
+ 8485 127
* 8486 265
+ 8487 5
= 8367 8488
spec 8337 8486 1478
s 648
* 8491 8333
+ 337 8492
* 1 8333
+ 8494 337
* 8495 606
+ 8496 17
= 8493 8497
s 7541
* 6945 259
+ 8500 5
* 8499 8501
+ 259 8502
* 1 8501
+ 8504 259
* 8505 6946
+ 8506 5
= 8503 8507
all 8508
s 7564
* 6976 17
+ 8511 5
* 8510 8512
+ 17 8513
* 1 8512
+ 8515 17
* 8516 6977
+ 8517 5
= 8514 8518
all 8519
all 8520
spec 633 264 1478
spec 8521 127 8522
spec 8509 5 8523
spec 8498 1 8524
mp 8489 8490 8525
intro 8526
mp 8339 8484 8527
intro 8528
mp 8342 1478 8529
= 7619 8347
imp 8531 89
all 8532
imp 8533 89
* 6135 1
= 8535 5
imp 8536 89
all 8537
imp 8538 89
+ 843 5
= 8540 6172
imp 8541 89
all 8542
imp 8543 89
imp 8544 89
imp 6171 8545
imp 8546 89
imp 8539 8547
imp 6179 8548
+ 8500 112
* 8281 8550
= 169 6181
imp 8552 89
all 8553
imp 8554 89
+ 6186 17
= 279 8556
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
imp 8555 8561
imp 8562 89
* 6181 1
= 8564 5
imp 8565 89
all 8566
imp 8567 89
+ 279 5
= 8569 8556
imp 8570 89
all 8571
imp 8572 89
imp 8573 89
imp 8555 8574
imp 8575 89
imp 8568 8576
imp 8563 8577
all 8578
= 169 6717
imp 8580 89
all 8581
imp 8582 89
+ 6722 17
= 1381 8584
imp 8585 89
all 8586
imp 8587 89
imp 8588 89
imp 8583 8589
imp 8590 89
* 6717 1
= 8592 5
imp 8593 89
all 8594
imp 8595 89
+ 1381 5
= 8597 8584
imp 8598 89
all 8599
imp 8600 89
imp 8601 89
imp 8583 8602
imp 8603 89
imp 8596 8604
imp 8591 8605
all 8606
all 8607
= 1293 640
imp 8609 89
all 8610
imp 8611 89
imp 8612 89
imp 638 8613
imp 8614 89
+ 1293 5
= 8616 640
imp 8617 89
all 8618
imp 8619 89
imp 8620 89
imp 638 8621
imp 8622 89
imp 652 8623
imp 8615 8624
all 8625
all 8626
all 8627
spec 666 259 1478
spec 8628 337 8629
spec 8608 5 8630
spec 8579 1 8631
spec 8549 8551 8632
mp 705 8633 1478
= 7619 8344
imp 8635 89
all 8636
imp 8637 89
* 940 696
s 8639
* 8640 127
s 8641
= 8535 8642
imp 8643 89
all 8644
imp 8645 89
* 8642 5
= 8535 8647
imp 8648 89
all 8649
imp 8650 89
imp 8646 8651
= 8564 17
imp 8653 89
all 8654
imp 8655 89
= 8564 69
imp 8657 89
all 8658
imp 8659 89
imp 8656 8660
all 8661
spec 455 8278 1478
spec 8662 8281 8663
spec 8652 8550 8664
* 6 696
s 8666
* 8667 1
= 8668 8642
imp 8669 89
all 8670
imp 8671 89
imp 1327 8672
spec 8673 5 1478
mp 689 8674 1478
mp 8638 8665 8675
mp 8534 8634 8676
intro 8677
intro 8678
gen 8679
gen 8680
mp 8359 8530 8681
intro 8682
mp 8362 8368 8683
intro 8684
mp 8330 1478 8685
intro 8686
gen 8687
mp 8289 8312 8688
intro 8689
dne 8690
intro 8691
intro 8692
intro 8693
gen 8694
gen 8695
gen 8696
gen 8697
mp 729 8276 8698
intro 8699
mp 638 1478 1478
intro 8701
intro 8702
mp 646 1478 8703
intro 8704
dne 8705
mp 638 1478 8706
mp 644 1478 1478
intro 8708
intro 8709
mp 646 1478 8710
intro 8711
dne 8712
+ 259 17
= 8714 8313
imp 8715 89
all 8716
imp 8717 89
= 7541 17
imp 8719 89
all 8720
+ 696 112
+ 6982 127
= 8722 8723
imp 8724 89
all 8725
imp 8726 89
* 8 6946
+ 8728 112
= 8714 8729
spec 8725 8 1478
* 18 6977
+ 8732 127
= 3888 8733
* 5 6946
+ 8735 112
= 1 696
refl 259
law 8738
subst 8737 259 8736 1478 8739
* 17 6977
+ 8741 127
+ 8742 1
= 8743 8733
* 6977 5
= 1 8745
refl 7541
law 8747
subst 8746 7541 17 1478 8748
subst 4412 17 7541 8749 4420
+ 8742 8745
= 8751 1
* 127 337
* 1 8753
* 5 8753
+ 338 112
+ 8755 8756
+ 5 8757
+ 2988 8758
+ 8754 8759
+ 1 8760
= 1 8733
= 8733 1
+ 8755 338
+ 5 8764
+ 2988 8765
+ 8754 8766
+ 1 8767
+ 8768 112
* 337 259
* 5 8770
* 17 8770
+ 8772 4410
+ 17 8773
+ 988 8774
+ 8771 8775
+ 5 8776
+ 8777 127
= 8778 1
+ 8767 112
+ 1 8780
+ 8776 127
+ 5 8782
= 8783 8
= 8782 1
+ 8766 112
+ 8754 8786
+ 8775 127
+ 8771 8788
+ 8771 1
= 8789 8790
= 8788 1
+ 8765 112
+ 2988 8793
+ 8774 127
+ 988 8795
+ 988 1
= 8796 8797
= 8795 1
+ 8764 112
+ 5 8800
+ 8773 127
+ 17 8802
= 8803 25
+ 8773 1
+ 4410 1
+ 8772 8806
= 8805 8807
* 259 696
* 112 8809
+ 8810 5
+ 8811 1
+ 8810 8
= 8812 8813
all 8814
spec 23 8755 1478
spec 8815 338 8816
spec 8808 112 8817
refl 8801
law 8819
subst 8804 8800 8757 8818 8820
+ 8774 1
+ 17 8805
= 8822 8823
+ 112 8
= 159 8825
all 8826
spec 23 5 1478
spec 8827 8764 8828
spec 8824 112 8829
subst 8799 8801 8758 8821 8830
refl 8794
law 8832
subst 8798 8793 8758 8831 8833
+ 8775 1
+ 988 8822
= 8835 8836
* 17 696
+ 8838 5
+ 8839 1
+ 8838 8
= 8840 8841
all 8842
spec 23 2988 1478
spec 8843 8765 8844
spec 8837 112 8845
subst 8792 8794 8759 8834 8846
refl 8787
law 8848
subst 8791 8786 8759 8847 8849
+ 8776 1
+ 8771 8835
= 8851 8852
* 17 8809
+ 8854 5
+ 8855 1
+ 8854 8
= 8856 8857
all 8858
spec 23 8754 1478
spec 8859 8766 8860
spec 8853 112 8861
subst 8785 8787 8760 8850 8862
refl 8781
law 8864
subst 8784 8780 8760 8863 8865
+ 8777 1
+ 5 8851
= 8867 8868
spec 23 1 1478
spec 22 8767 8870
spec 8869 112 8871
subst 8779 8781 8761 8866 8872
= 8733 7715
= 8732 1
+ 8753 337
+ 51 8876
* 13 8877
+ 5 17
+ 8770 259
+ 51 8880
* 8879 8881
= 8882 1
+ 8754 2988
+ 1 8884
+ 8885 8765
+ 8771 988
+ 5 8887
+ 8888 8774
= 8889 1
+ 8884 8765
+ 1 8891
+ 8887 8774
+ 5 8893
= 8894 8
+ 8887 1
+ 8771 8797
= 8896 8897
spec 8859 2988 8860
spec 8898 8765 8899
refl 8892
law 8901
subst 8895 8891 8767 8900 8902
+ 8888 1
+ 5 8896
= 8904 8905
spec 22 8884 8870
spec 8906 8765 8907
subst 8890 8892 8768 8903 8908
* 1 8877
* 5 8877
+ 8910 8911
* 5 8881
* 17 8881
+ 8913 8914
= 8915 1
+ 8885 8911
+ 8888 8914
= 8918 8904
= 8914 1
* 5 51
* 5 8876
+ 8921 8922
* 17 51
* 17 8880
+ 8924 8925
= 8926 1
+ 5 8922
+ 17 8925
= 8929 25
+ 8770 1
* 17 8931
+ 8772 70
= 8932 8933
* 112 8
+ 148 444
= 8935 8936
all 8937
spec 74 5 1478
spec 8938 8753 8939
spec 8934 337 8940
refl 8928
law 8942
subst 8930 8922 8764 8941 8943
+ 1 8925
= 8926 8945
refl 8923
law 8947
subst 8946 8921 5 3593 8948
subst 8927 8928 8765 8944 8949
* 17 372
+ 8924 70
= 8951 8952
spec 8938 51 8939
spec 8953 8876 8954
subst 8920 8923 8765 8950 8955
refl 8917
law 8957
subst 8919 8911 8765 8956 8958
+ 1 8914
= 8915 8960
= 8913 1
* 1 8876
+ 52 8963
* 5 8880
+ 8921 8965
= 8966 1
+ 1 8963
+ 5 8965
= 8969 8
* 5 8931
+ 8771 59
= 8971 8972
spec 74 1 1478
spec 73 8753 8974
spec 8973 337 8975
refl 8968
law 8977
subst 8970 8963 8884 8976 8978
+ 1 8965
= 8966 8980
spec 53 1 1478
refl 8964
law 8983
subst 8981 52 1 8982 8984
subst 8967 8968 8885 8979 8985
* 5 372
+ 8921 59
= 8987 8988
spec 73 51 8974
spec 8989 8876 8990
subst 8962 8964 8885 8986 8991
refl 8912
law 8993
subst 8961 8910 8885 8992 8994
subst 8916 8917 8886 8959 8995
* 8879 1
+ 59 70
= 8997 8998
spec 80 1 1478
spec 79 5 9000
spec 8999 8877 9001
subst 8883 8912 8886 8996 9002
subst 8883 8886 8768 8909 9003
* 13 6946
* 8879 6977
= 9006 8997
= 6977 1
+ 8876 51
+ 8880 51
= 9010 1
+ 51 337
+ 8753 9012
+ 8770 372
+ 51 8931
= 9014 9015
+ 8809 8
+ 8809 1
+ 5 9018
= 9017 9019
all 9020
spec 34 8753 1478
spec 9021 51 9022
spec 9016 337 9023
+ 8753 3931
+ 259 51
+ 8770 9026
= 9027 8931
+ 1 259
= 1328 9029
spec 15 337 1478
spec 9030 51 9031
refl 9025
law 9033
subst 9028 3931 9012 9032 9034
+ 8880 1
+ 8770 1328
= 9036 9037
+ 8809 5
+ 9039 1
= 9040 9017
all 9041
spec 23 8753 1478
spec 9042 337 9043
spec 9038 51 9044
subst 9011 9025 9013 9035 9045
subst 9011 9013 8877 9024 9046
s 8876
= 1 9010
+ 8876 0
s 9050
+ 8880 0
s 9052
= 9053 193
add0 8876
law 9055
refl 9051
law 9057
subst 9054 9050 8876 9056 9058
addS 8876 0
law 9060
subst 9011 9051 9048 9059 9061
refl 9009
law 9063
subst 9049 9009 9048 9062 9064
= 6977 193
= 6976 1
* 3917 337
* 9012 259
= 9069 1
+ 337 8753
spec 9030 8753 9031
+ 8410 8753
* 51 259
+ 9074 8770
+ 1 8770
= 9075 9076
spec 56 337 1478
refl 9073
law 9079
subst 9077 8410 337 9078 9080
* 9012 1
+ 55 3053
= 9082 9083
+ 51 5
* 9085 1
+ 55 59
= 9086 9087
all 9088
spec 80 51 1478
spec 9089 127 9090
spec 9084 337 9091
subst 9070 9073 9071 9081 9092
subst 9070 9071 8876 9072 9093
= 6976 2103
= 736 1
= 1 3931
= 3931 1
+ 127 0
s 9099
= 3504 193
add0 127
law 9102
refl 9100
law 9104
subst 9101 9099 127 9103 9105
addS 127 0
law 9107
subst 9098 9100 305 9106 9108
refl 3929
law 9110
subst 9097 3929 305 9109 9111
subst 9096 3929 3917 3934 9112
refl 6945
law 9114
subst 9095 305 3917 9113 9115
subst 9067 9068 8876 9094 9116
refl 6946
law 9118
subst 9066 6945 8876 9117 9119
subst 9008 9048 9009 9065 9120
subst 9008 9009 8877 9047 9121
refl 9005
law 9123
subst 9007 6946 8877 9122 9124
= 8732 6982
spec 8258 1 8259
refl 8728
law 9128
subst 9126 8 13 9127 9129
subst 8875 9005 8878 9125 9130
subst 8875 8878 8768 9004 9131
refl 8729
law 9133
subst 8874 8728 8768 9132 9134
subst 8763 8769 8761 8873 9135
subst 8762 8729 8761 9136 9134
+ 8758 8885
+ 4410 127
+ 8772 9139
+ 17 9140
+ 9141 8888
= 9142 1
+ 2988 8757
+ 8754 9144
+ 1 9145
+ 5 9146
+ 988 9140
+ 8771 9148
+ 5 9149
+ 17 9150
= 9151 1
+ 5 9145
+ 1 9153
+ 17 9149
+ 5 9155
= 9156 8
= 9155 1
+ 5 9144
+ 8754 9159
+ 17 9148
+ 8771 9161
= 9162 8790
+ 17 8797
+ 988 25
= 9164 9165
+ 5 113
= 8825 9167
all 9168
spec 34 5 1478
spec 9169 2988 9170
spec 9166 8757 9171
refl 9160
law 9173
subst 9163 9159 8759 9172 9174
+ 17 8790
+ 8771 25
= 9176 9177
spec 9169 8754 9170
spec 9178 9144 9179
subst 9158 9160 8760 9175 9180
refl 9154
law 9182
subst 9157 9153 8760 9181 9183
spec 9169 1 9170
spec 32 9145 9185
subst 9152 9154 8761 9184 9186
+ 8757 8885
+ 5 9188
+ 9140 8888
+ 17 9190
= 9191 25
= 9190 1
+ 2988 8756
+ 8754 9194
+ 1 9195
+ 8755 9196
+ 988 9139
+ 8771 9198
+ 5 9199
+ 8772 9200
= 9201 1
+ 8755 9195
+ 1 9203
+ 8772 9199
+ 5 9205
= 9206 8
= 9205 1
+ 8755 9194
+ 8754 9209
+ 8772 9198
+ 8771 9211
= 9212 8790
+ 8772 8797
+ 8772 1
+ 988 9215
= 9214 9216
+ 8810 1
+ 5 9218
= 8813 9219
all 9220
spec 34 8755 1478
spec 9221 2988 9222
spec 9217 8756 9223
refl 9210
law 9225
subst 9213 9209 9144 9224 9226
+ 8772 8790
+ 8771 9215
= 9228 9229
spec 9221 8754 9222
spec 9230 9194 9231
subst 9208 9210 9145 9227 9232
refl 9204
law 9234
subst 9207 9203 9145 9233 9235
+ 8772 8
+ 5 9215
= 9237 9238
spec 9221 1 9222
spec 9239 9195 9240
subst 9202 9204 9146 9236 9241
+ 8756 8885
+ 8755 9243
+ 9139 8888
+ 8772 9245
= 9246 9215
= 9245 1
+ 2988 112
+ 8754 9249
+ 1 9250
+ 338 9251
+ 988 127
+ 8771 9253
+ 5 9254
+ 4410 9255
= 9256 1
+ 338 9250
+ 1 9258
+ 4410 9254
+ 5 9260
= 9261 8
= 9260 1
+ 338 9249
+ 8754 9264
+ 4410 9253
+ 8771 9266
= 9267 8790
+ 4410 8797
+ 988 8806
= 9269 9270
+ 5175 8
+ 5175 1
+ 5 9273
= 9272 9274
all 9275
spec 34 338 1478
spec 9276 2988 9277
spec 9271 112 9278
refl 9265
law 9280
subst 9268 9264 9194 9279 9281
+ 4410 8790
+ 8771 8806
= 9283 9284
spec 9276 8754 9277
spec 9285 9249 9286
subst 9263 9265 9195 9282 9287
refl 9259
law 9289
subst 9262 9258 9195 9288 9290
+ 4410 8
+ 5 8806
= 9292 9293
spec 9276 1 9277
spec 9294 9250 9295
subst 9257 9259 9196 9291 9296
+ 112 8885
+ 338 9298
+ 127 8888
+ 4410 9300
= 9301 8806
= 9300 1
+ 112 8884
+ 1 9304
+ 127 8887
+ 5 9306
= 9307 8
= 9306 1
+ 112 2988
+ 8754 9310
+ 127 988
+ 8771 9312
= 9313 8790
= 128 7715
spec 15 112 1478
spec 9315 2988 9316
refl 9311
law 9318
subst 9314 9310 9249 9317 9319
+ 127 8790
+ 8771 128
= 9321 9322
+ 337 8
+ 5 1276
= 9324 9325
all 9326
spec 34 112 1478
spec 9327 8754 9328
spec 9323 2988 9329
subst 9309 9311 9250 9320 9330
refl 9305
law 9332
subst 9308 9304 9250 9331 9333
spec 9327 1 9328
spec 3924 8884 9335
subst 9303 9305 9251 9334 9336
refl 9299
law 9338
subst 9302 9298 9251 9337 9339
+ 9139 1
+ 4410 128
= 9341 9342
+ 5175 5
+ 9344 1
= 9345 9272
all 9346
spec 23 338 1478
spec 9347 112 9348
spec 9343 8885 9349
subst 9248 9299 9252 9340 9350
subst 9248 9252 9196 9297 9351
refl 9244
law 9353
subst 9247 9243 9196 9352 9354
+ 9140 1
+ 8772 9341
= 9356 9357
spec 8815 8756 8816
spec 9358 8885 9359
subst 9193 9244 9197 9355 9360
subst 9193 9197 9146 9242 9361
refl 9189
law 9363
subst 9192 9188 9146 9362 9364
+ 9141 1
+ 17 9356
= 9366 9367
spec 8827 8757 8828
spec 9368 8885 9369
subst 9143 9189 9147 9365 9370
subst 9143 9147 8761 9187 9371
+ 8758 7541
+ 9141 8745
= 9374 9366
= 8745 1
* 8877 1
* 8881 5
= 9378 1
* 8876 1
+ 55 9380
* 8880 5
+ 244 9382
= 9383 1
+ 1 9380
+ 5 9382
= 9386 8
= 9382 1
* 8753 1
+ 9389 3053
* 8770 5
* 259 5
+ 9391 9392
= 9393 1
+ 8754 3053
+ 8771 9392
= 9396 8790
* 259 1
= 9398 2103
spec 66 337 1478
spec 9399 1 9400
refl 9395
law 9402
subst 9397 3053 2988 9401 9403
+ 1 9392
= 9393 9405
= 9391 1
* 127 2988
* 337 988
= 9409 1
* 2965 337
* 338 1
* 5 3053
= 9412 9413
spec 85 127 3790
spec 9414 337 9415
* 3048 337
* 3804 259
= 9418 2103
= 3053 2988
spec 66 127 1478
spec 9420 1 9421
refl 9417
law 9423
subst 9419 3048 2965 9422 9424
= 1 9418
* 9392 1
* 259 59
= 9427 9428
all 9429
spec 86 127 1478
spec 9430 1 9431
spec 3807 337 9432
subst 9426 9417 9408 9433 9424
subst 9410 9417 9411 9425 9434
subst 9410 9411 8754 9416 9435
* 127 3053
* 337 9392
= 9438 3053
refl 9437
law 9440
subst 9439 3053 2988 9401 9441
* 8770 1
* 337 9398
= 9443 9444
spec 9430 337 9431
spec 9445 1 9446
subst 9407 9437 9408 9442 9447
subst 9407 9408 8754 9436 9448
refl 9390
law 9450
subst 9406 9389 8754 9449 9451
subst 9394 9395 8884 9404 9452
* 8880 1
+ 9443 9398
= 9454 9455
* 9039 1
* 8809 1
+ 9458 59
= 9457 9459
all 9460
spec 80 8753 1478
spec 9461 337 9462
spec 9456 1 9463
subst 9388 9390 8884 9453 9464
refl 9385
law 9466
subst 9387 9380 8884 9465 9467
+ 1 9382
= 9383 9469
spec 56 1 1478
refl 9381
law 9472
subst 9470 55 1 9471 9473
subst 9384 9385 8885 9468 9474
* 8881 1
+ 55 9454
= 9476 9477
spec 9089 8876 9090
spec 9478 1 9479
subst 9379 9381 8885 9475 9480
= 8745 64
subst 9482 6946 8877 9122 8748
subst 9376 9377 8885 9481 9483
refl 9373
law 9485
subst 9375 7541 8885 9484 9486
+ 1 8745
= 8751 9488
= 8742 1
= 8742 7715
= 8741 1
= 8741 70
refl 8735
law 9494
subst 9493 6946 8877 9122 9495
subst 9492 8911 8765 8956 9496
refl 8736
law 9498
subst 9491 8735 8765 9497 9499
subst 9490 8793 8758 8831 9500
+ 8736 7541
refl 9502
law 9503
subst 9489 8736 8758 9501 9504
subst 8752 9373 9138 9487 9505
subst 8752 9138 8761 9372 9506
subst 8752 8761 8729 9137 9507
subst 8744 7541 17 8750 9508
subst 8734 8736 259 8740 9509
mp 8730 8731 9510
intro 9511
mp 8727 1478 9512
intro 9513
gen 9514
mp 8721 1478 9515
intro 9516
dne 9517
mp 8718 1478 9518
intro 9519
gen 9520
mp 643 8713 9521
intro 9522
dne 9523
mp 657 8707 9524
intro 9525
intro 9526
intro 9527
gen 9528
gen 9529
gen 9530
gen 9531
gen 9532
mp 667 8700 9533
intro 9534
+ 3500 17
* 307 9536
+ 112 9537
= 9538 1
* 5 112
* 1 9540
* 17 112
* 1 9542
* 112 112
* 17 9544
* 1 9545
+ 17 9542
+ 5 9547
+ 9546 9548
+ 9543 9549
+ 9541 9550
+ 64 9551
* 5 9536
+ 9553 112
* 9554 305
+ 9555 17
= 1 9556
= 9556 1
+ 9546 9547
+ 9543 9559
+ 9541 9560
+ 64 9561
+ 9562 5
* 5 17
* 5 5314
* 112 127
* 5 9566
* 127 127
* 112 9568
* 5 9569
+ 112 9566
+ 9570 9571
+ 9567 9572
+ 9565 9573
+ 9564 9574
+ 9575 17
= 9576 1
+ 9561 5
+ 64 9578
+ 9574 17
+ 9564 9580
+ 9564 1
= 9581 9582
= 9580 1
+ 9560 5
+ 9541 9585
+ 9573 17
+ 9565 9587
+ 9565 1
= 9588 9589
= 9587 1
+ 9559 5
+ 9543 9592
+ 9572 17
+ 9567 9594
+ 9567 1
= 9595 9596
= 9594 1
+ 9547 5
+ 9546 9599
+ 9571 17
+ 9570 9601
+ 9570 1
= 9602 9603
= 9601 1
+ 5 9542
+ 17 9606
+ 112 25
+ 17 113
= 9608 9609
spec 3925 5 3926
spec 9610 9542 9611
+ 9542 5
+ 17 9613
+ 9566 17
+ 112 9615
= 9616 113
+ 9566 1
+ 1 9566
= 9618 9619
spec 15 9542 1478
spec 9620 5 9621
refl 9614
law 9623
subst 9617 9613 9606 9622 9624
+ 9571 1
+ 112 9618
= 9626 9627
spec 3944 9542 3945
spec 9628 5 9629
subst 9605 9614 9607 9625 9630
subst 9605 9607 9548 9612 9631
refl 9600
law 9633
subst 9604 9599 9548 9632 9634
+ 9572 1
+ 9570 9626
= 9636 9637
* 337 337
* 127 9639
* 17 9640
+ 9641 5
+ 9642 1
+ 9641 8
= 9643 9644
all 9645
spec 23 9546 1478
spec 9646 9547 9647
spec 9638 5 9648
subst 9598 9600 9549 9635 9649
refl 9593
law 9651
subst 9597 9592 9549 9650 9652
+ 9573 1
+ 9567 9636
= 9654 9655
* 17 8753
+ 9657 5
+ 9658 1
+ 9657 8
= 9659 9660
all 9661
spec 23 9543 1478
spec 9662 9559 9663
spec 9656 5 9664
subst 9591 9593 9550 9653 9665
refl 9586
law 9667
subst 9590 9585 9550 9666 9668
+ 9574 1
+ 9565 9654
= 9670 9671
* 17 948
+ 9673 5
+ 9674 1
+ 9673 8
= 9675 9676
all 9677
spec 23 9541 1478
spec 9678 9560 9679
spec 9672 5 9680
subst 9584 9586 9551 9669 9681
refl 9579
law 9683
subst 9583 9578 9551 9682 9684
+ 9575 1
+ 9564 9670
= 9686 9687
+ 9613 1
+ 9542 8
= 9689 9690
all 9691
spec 23 64 1478
spec 9692 9561 9693
spec 9688 5 9694
subst 9577 9579 9552 9685 9695
= 9556 42
= 9555 1
+ 9543 17
+ 64 9699
* 9700 3861
+ 9567 112
+ 9564 9702
* 9703 3917
= 9704 1
+ 64 9541
+ 9706 9560
+ 9564 9565
+ 9708 1
+ 9564 9589
= 9709 9710
spec 9692 9541 9693
spec 9711 9560 9712
* 64 3861
* 9699 3861
+ 9714 9715
* 9564 3917
* 9702 3917
+ 9717 9718
= 9719 1
+ 9706 9715
+ 9708 9718
= 9722 9709
= 9718 1
+ 9543 9546
+ 9725 9547
+ 9567 9570
+ 9727 1
+ 9567 9603
= 9728 9729
spec 9662 9546 9663
spec 9730 9547 9731
* 9543 3861
* 17 3861
+ 9733 9734
* 9567 3917
* 112 3917
+ 9736 9737
= 9738 1
+ 9725 9734
+ 9727 9737
= 9741 9728
= 9737 1
+ 8924 9542
* 112 51
+ 9745 9566
= 9746 9619
spec 53 17 1478
refl 9744
law 9749
subst 9747 8924 17 9748 9750
* 112 372
+ 9745 444
= 9752 9753
* 127 8
+ 3137 3048
= 9755 9756
all 9757
spec 74 17 1478
spec 9758 51 9759
spec 9754 112 9760
subst 9743 9744 9547 9751 9761
refl 9740
law 9763
subst 9742 9734 9547 9762 9764
+ 1 9737
= 9738 9766
= 9736 1
* 9543 51
* 9543 112
+ 9769 9770
* 9567 51
* 9567 127
+ 9772 9773
= 9774 1
+ 9543 9770
+ 9567 9773
= 9777 9596
= 9773 1
* 9542 112
* 1 9780
* 9566 127
* 5 9782
= 9783 59
* 9566 1
* 112 3048
= 9785 9786
all 3803
spec 86 17 1478
spec 9788 112 9789
spec 9787 112 9790
refl 9781
law 9792
subst 9784 9780 9545 9791 9793
* 9567 1
* 5 9785
= 9795 9796
spec 85 9542 3790
spec 9797 112 9798
subst 9779 9781 9546 9794 9799
refl 9776
law 9801
subst 9778 9770 9546 9800 9802
+ 1 9773
= 9774 9804
spec 53 9543 1478
refl 9771
law 9807
subst 9805 9769 9543 9806 9808
subst 9775 9776 9725 9803 9809
* 9567 372
+ 9772 9795
= 9811 9812
* 9657 8
* 9657 5
* 9657 1
+ 9815 9816
= 9814 9817
all 9818
spec 74 9543 1478
spec 9819 51 9820
spec 9813 112 9821
subst 9768 9771 9725 9810 9822
refl 9735
law 9824
subst 9767 9733 9725 9823 9825
subst 9739 9740 9726 9765 9826
* 9702 1
+ 9795 444
= 9828 9829
* 9658 1
+ 9816 59
= 9831 9832
all 9833
spec 80 9543 1478
spec 9834 17 9835
spec 9830 3861 9836
subst 9724 9735 9726 9827 9837
subst 9724 9726 9560 9732 9838
refl 9721
law 9840
subst 9723 9715 9560 9839 9841
+ 1 9718
= 9719 9843
= 9717 1
* 64 51
* 64 112
+ 9846 9847
* 9564 51
* 9564 127
+ 9849 9850
= 9851 1
+ 64 9847
+ 9564 9850
= 9854 9582
* 9564 1
* 5 70
= 9856 9857
spec 85 5 3790
spec 9858 112 9859
refl 9853
law 9861
subst 9855 9847 9541 9860 9862
+ 1 9850
= 9851 9864
spec 53 64 1478
refl 9848
law 9867
subst 9865 9846 64 9866 9868
subst 9852 9853 9706 9863 9869
* 9564 372
+ 9849 9856
= 9871 9872
* 9542 8
* 9542 5
* 9542 1
+ 9875 9876
= 9874 9877
all 9878
spec 74 64 1478
spec 9879 51 9880
spec 9873 112 9881
subst 9845 9848 9706 9870 9882
refl 9716
law 9884
subst 9844 9714 9706 9883 9885
subst 9720 9721 9707 9842 9886
* 9703 1
+ 9856 9828
= 9888 9889
* 9613 1
+ 9876 59
= 9891 9892
all 9893
spec 80 64 1478
spec 9894 9699 9895
spec 9890 3861 9896
subst 9705 9716 9707 9887 9897
subst 9705 9707 9562 9713 9898
* 9700 303
* 9703 305
= 9901 9888
= 305 1
spec 9315 51 9316
= 1 3929
= 3929 1
= 9100 193
add0 112
law 9908
refl 3896
law 9910
subst 9907 3626 112 9909 9911
addS 112 0
law 9913
subst 9906 3896 303 9912 9914
refl 3892
law 9916
subst 9905 3892 303 9915 9917
subst 9903 3892 3861 9904 9918
refl 9900
law 9920
subst 9902 303 3861 9919 9921
* 1 305
= 9555 9923
= 9554 1
+ 64 9543
+ 9926 17
+ 9564 9567
+ 9928 1
+ 9564 9596
= 9929 9930
spec 9692 9543 9693
spec 9931 17 9932
= 9554 3888
= 9553 1
* 1 9606
* 5 25
+ 9564 59
= 9937 9938
spec 73 5 8974
spec 9939 9542 9940
= 9553 59
= 9536 1
= 9536 42
spec 3794 17 3795
refl 623
law 9946
subst 9944 531 9542 9945 9947
subst 9943 9613 9606 9622 9948
refl 626
law 9950
subst 9942 623 9606 9949 9951
subst 9935 9936 9926 9941 9952
refl 627
law 9954
subst 9934 626 9926 9953 9955
subst 9925 9927 9700 9933 9956
refl 628
law 9958
subst 9924 627 9700 9957 9959
subst 9698 9900 9701 9922 9960
subst 9698 9701 9562 9899 9961
refl 629
law 9963
subst 9697 628 9562 9962 9964
subst 9558 9563 9552 9696 9965
subst 9557 629 9552 9966 9964
+ 9546 9606
+ 9543 9968
+ 9541 9969
+ 64 9970
+ 17 9971
+ 17 9566
+ 9570 9973
+ 9567 9974
+ 9565 9975
+ 9564 9976
+ 112 9977
= 9978 1
+ 17 9970
+ 64 9980
+ 112 9976
+ 9564 9982
= 9983 9582
= 9982 1
+ 17 9969
+ 9541 9986
+ 112 9975
+ 9565 9988
= 9989 9589
= 9988 1
+ 17 9968
+ 9543 9992
+ 112 9974
+ 9567 9994
= 9995 9596
= 9994 1
+ 9546 9607
+ 112 9973
+ 9570 9999
= 10000 9603
refl 9998
law 10002
subst 10001 9607 9548 9612 10003
+ 112 9603
+ 9570 113
= 10005 10006
spec 3925 9546 3926
spec 10007 9606 10008
subst 9997 9998 9549 10004 10009
refl 9993
law 10011
subst 9996 9992 9549 10010 10012
+ 112 9596
+ 9567 113
= 10014 10015
spec 3925 9543 3926
spec 10016 9968 10017
subst 9991 9993 9550 10013 10018
refl 9987
law 10020
subst 9990 9986 9550 10019 10021
+ 112 9589
+ 9565 113
= 10023 10024
spec 3925 9541 3926
spec 10025 9969 10026
subst 9985 9987 9551 10022 10027
refl 9981
law 10029
subst 9984 9980 9551 10028 10030
+ 112 9582
+ 9564 113
= 10032 10033
spec 3925 64 3926
spec 10034 9970 10035
subst 9979 9981 9552 10031 10036
= 9538 113
= 9537 1
+ 1 1109
+ 51 10040
* 10041 9606
+ 5 3786
+ 51 10043
* 10044 9973
= 10045 1
+ 9541 9725
+ 64 10047
+ 9606 10048
+ 9565 9727
+ 9564 10050
+ 9973 10051
= 10052 1
+ 9546 9542
+ 9543 10054
+ 9541 10055
+ 64 10056
+ 5 10057
+ 9570 9566
+ 9567 10059
+ 9565 10060
+ 9564 10061
+ 17 10062
= 10063 1
+ 5 10056
+ 64 10065
+ 17 10061
+ 9564 10067
= 10068 9582
= 10067 1
+ 5 10055
+ 9541 10071
+ 17 10060
+ 9565 10073
= 10074 9589
= 10073 1
+ 5 10054
+ 9543 10077
+ 17 10059
+ 9567 10079
= 10080 9596
+ 17 9603
+ 9570 25
= 10082 10083
spec 9169 9546 9170
spec 10084 9542 10085
refl 10078
law 10087
subst 10081 10077 9968 10086 10088
+ 17 9596
+ 9567 25
= 10090 10091
spec 9169 9543 9170
spec 10092 10054 10093
subst 10076 10078 9969 10089 10094
refl 10072
law 10096
subst 10075 10071 9969 10095 10097
+ 17 9589
+ 9565 25
= 10099 10100
spec 9169 9541 9170
spec 10101 10055 10102
subst 10070 10072 9970 10098 10103
refl 10066
law 10105
subst 10069 10065 9970 10104 10106
+ 17 9582
+ 9564 25
= 10108 10109
spec 9169 64 9170
spec 10110 10056 10111
subst 10064 10066 9971 10107 10112
+ 9542 10048
+ 5 10114
+ 9566 10051
+ 17 10116
= 10117 25
= 10116 1
+ 9542 10047
+ 64 10120
+ 9566 10050
+ 9564 10122
= 10123 9582
= 10122 1
+ 9542 9725
+ 9541 10126
+ 9566 9727
+ 9565 10128
= 10129 9589
= 10128 1
+ 9542 9546
+ 9543 10132
+ 9566 9570
+ 9567 10134
= 10135 9596
spec 9620 9546 9621
refl 10133
law 10138
subst 10136 10132 10054 10137 10139
+ 9566 9596
+ 9567 9618
= 10141 10142
+ 8753 8
+ 8753 1
+ 5 10145
= 10144 10146
all 10147
spec 34 9542 1478
spec 10148 9543 10149
spec 10143 9546 10150
subst 10131 10133 10055 10140 10151
refl 10127
law 10153
subst 10130 10126 10055 10152 10154
+ 9566 9589
+ 9565 9618
= 10156 10157
spec 10148 9541 10149
spec 10158 9725 10159
subst 10125 10127 10056 10155 10160
refl 10121
law 10162
subst 10124 10120 10056 10161 10163
+ 9566 9582
+ 9564 9618
= 10165 10166
spec 10148 64 10149
spec 10167 10047 10168
subst 10119 10121 10057 10164 10169
refl 10115
law 10171
subst 10118 10114 10057 10170 10172
+ 9973 1
+ 17 9618
= 10174 10175
spec 8827 9542 8828
spec 10176 10048 10177
subst 10053 10115 10058 10173 10178
subst 10053 10058 9971 10113 10179
* 51 9606
* 10040 9606
+ 10181 10182
* 51 9973
* 10043 9973
+ 10184 10185
= 10186 1
+ 9606 10182
+ 9973 10185
= 10189 10174
= 10185 1
+ 9541 9546
+ 9926 10192
+ 9565 9570
+ 9928 10194
= 10195 1
+ 9543 10192
+ 64 10197
+ 9567 10194
+ 9564 10199
= 10200 9582
+ 9567 9589
+ 9565 9596
= 10202 10203
+ 9657 1
+ 5 10205
= 9660 10206
all 10207
spec 34 9543 1478
spec 10208 9541 10209
spec 10204 9546 10210
refl 10198
law 10212
subst 10201 10197 10047 10211 10213
spec 9931 10192 9932
subst 10196 10198 10048 10214 10215
* 1109 9606
+ 9936 10217
* 5 9973
* 3786 9973
+ 10219 10220
= 10221 1
+ 9926 10217
+ 9928 10220
= 10224 9929
= 10220 1
* 1109 5
* 1109 9542
+ 10227 10228
* 3786 17
* 3786 9566
+ 10230 10231
= 10232 1
+ 9541 10228
+ 9565 10231
= 10235 9589
= 10231 1
* 112 9542
* 1 10238
* 127 9566
* 5 10240
= 10241 59
= 10240 1
* 531 112
* 3500 127
= 10245 2965
refl 10244
law 10247
subst 10246 531 9542 9945 10248
= 1 10245
* 3500 1
* 127 444
= 10251 10252
spec 3808 17 3809
spec 10253 112 10254
subst 10250 10244 10238 10255 10248
subst 10243 10244 9780 10249 10256
subst 10243 9780 9545 9791 10257
refl 10239
law 10259
subst 10242 10238 9545 10258 10260
spec 3789 9542 3791
subst 10237 10239 9546 10261 10262
refl 10234
law 10264
subst 10236 10228 9546 10263 10265
+ 1 10231
= 10232 10267
= 10230 1
* 1 148
* 5 146
= 10271 59
spec 3794 5 3795
refl 10270
law 10274
subst 10272 148 9540 10273 10275
spec 3789 5 3791
subst 10269 10270 9541 10276 10277
refl 10229
law 10279
subst 10268 10227 9541 10278 10280
subst 10233 10234 10192 10266 10281
* 3786 25
+ 10230 3787
= 10283 10284
* 17 337
* 10286 8
* 10286 5
* 10286 1
+ 10288 10289
= 10287 10290
all 10291
spec 74 1109 1478
spec 10292 5 10293
spec 10285 9542 10294
subst 10226 10229 10192 10282 10295
refl 10223
law 10297
subst 10225 10217 10192 10296 10298
+ 1 10220
= 10221 10300
refl 10218
law 10302
subst 10301 9936 9926 9941 10303
subst 10222 10223 10193 10299 10304
* 10043 1
+ 59 3787
= 10306 10307
spec 79 1109 9000
spec 10308 9606 10309
subst 10191 10218 10193 10305 10310
subst 10191 10193 10048 10216 10311
refl 10188
law 10313
subst 10190 10182 10048 10312 10314
+ 1 10185
= 10186 10316
= 10184 1
* 51 9542
+ 244 10319
* 51 9566
+ 4622 10321
= 10322 1
+ 5 10319
+ 17 10321
= 10325 25
spec 56 9542 1478
refl 10324
law 10328
subst 10326 10319 9542 10327 10329
+ 1 10321
= 10322 10331
spec 56 5 1478
refl 10320
law 10334
subst 10332 244 5 10333 10335
subst 10323 10324 9606 10330 10336
* 51 25
+ 4622 55
= 10338 10339
* 51 8
+ 244 55
= 10341 10342
all 10343
spec 74 51 1478
spec 10344 5 10345
spec 10340 9542 10346
subst 10318 10320 9606 10337 10347
refl 10183
law 10349
subst 10317 10181 9606 10348 10350
subst 10187 10188 10049 10315 10351
* 10044 1
+ 55 10306
= 10353 10354
spec 9089 10040 9090
spec 10355 9606 10356
subst 10046 10183 10049 10352 10357
subst 10046 10049 9971 10180 10358
* 10041 623
* 10044 9536
= 10361 10353
refl 10360
law 10363
subst 10362 623 9606 9949 10364
* 1 9536
= 9537 10366
= 307 1
+ 10040 51
+ 10043 51
= 10370 1
+ 51 1109
+ 1 10372
+ 5 372
+ 51 8
= 10374 10375
spec 34 1 1478
spec 33 51 10377
spec 10376 1109 10378
+ 1109 51
+ 1 10380
+ 3786 51
+ 5 10382
= 10383 8
+ 3786 1
+ 1 3786
= 10385 10386
spec 15 1109 1478
spec 10387 51 10388
refl 10381
law 10390
subst 10384 10380 10372 10389 10391
+ 10043 1
+ 5 10385
= 10393 10394
spec 22 1109 8870
spec 10395 51 10396
subst 10371 10381 10373 10392 10397
subst 10371 10373 10041 10379 10398
s 10040
= 1 10370
+ 10040 0
s 10402
+ 10043 0
s 10404
= 10405 193
add0 10040
law 10407
refl 10403
law 10409
subst 10406 10402 10040 10408 10410
addS 10040 0
law 10412
subst 10371 10403 10400 10411 10413
refl 10369
law 10415
subst 10401 10369 10400 10414 10416
= 307 193
= 306 1
* 3861 1
* 3917 5
= 10421 1
+ 55 444
+ 244 3137
= 10424 1
+ 1 444
+ 5 3137
= 10427 8
refl 10426
law 10429
subst 10428 444 1109 3796 10430
+ 1 3137
= 10424 10432
refl 10423
law 10434
subst 10433 55 1 9471 10435
subst 10425 10426 10040 10431 10436
* 3917 1
+ 55 3048
= 10438 10439
spec 9089 112 9090
spec 10440 1 10441
subst 10422 10423 10040 10437 10442
= 306 64
refl 486
law 10445
subst 10444 303 3861 9919 10446
subst 10419 10420 10040 10443 10447
refl 622
law 10449
subst 10418 486 10040 10448 10450
subst 10368 10400 10369 10417 10451
subst 10368 10369 10041 10399 10452
refl 624
law 10454
subst 10367 622 10041 10453 10455
subst 10039 10360 10042 10365 10456
subst 10039 10042 9971 10359 10457
refl 625
law 10459
subst 10038 624 9971 10458 10460
subst 9539 9972 9552 10037 10461
subst 9539 9552 629 9967 10462
gen 10463
gen 10464
gen 10465
gen 10466
mp 634 9535 10467
intro 10468
imp 601 8285
all 10470
imp 10471 89
all 10472
imp 10473 89
imp 204 10474
all 10475
spec 10475 1 1478
spec 92 1 1478
mp 92 10477 10478
intro 10479
imp 485 8285
all 10481
imp 10482 89
all 10483
imp 10484 89
imp 219 10485
imp 10475 10486
all 10487
= 7 0
imp 10489 89
all 10490
imp 10491 89
imp 10492 612
all 10493
imp 10494 89
all 10495
imp 10496 89
imp 97 10497
ind 10475
* 6 112
s 10500
* 10501 1
* 265 0
s 10503
= 10502 10504
imp 10505 89
all 10506
imp 10507 89
imp 10492 10508
all 10509
spec 10495 0 1478
imp 97 186
imp 395 10512
spec 1735 0 1736
spec 10513 1 10514
mp 10492 10515 1478
spec 97 1 1478
mp 97 10516 10517
mp 180 1718 10518
intro 10519
dne 10520
intro 10521
gen 10522
mp 10510 10511 10523
intro 10524
intro 10525
mp 10498 10499 10526
spec 7500 5 7501
mp 102 10528 7503
mp 219 10529 1478
mp 204 1478 10530
= 7 305
imp 10532 89
all 10533
imp 10534 89
* 6977 17
s 10536
= 8295 10537
imp 10538 89
all 10539
imp 10540 89
imp 10535 10541
all 10542
imp 10543 89
all 10544
imp 10545 89
* 562 5
= 10547 8499
imp 10548 89
all 10549
imp 10550 89
imp 10551 89
all 10552
= 113 112
imp 10554 89
all 10555
imp 10556 89
* 691 5
= 10558 8510
imp 10559 89
all 10560
imp 10561 89
imp 10562 89
all 10563
imp 10564 89
imp 336 10565
imp 8438 10566
imp 6975 10567
imp 1262 10568
imp 6534 7025
imp 376 10570
all 10571
* 838 5
s 8535
= 10573 10574
imp 10575 89
all 10576
imp 10577 89
imp 10578 89
all 10579
imp 10580 89
imp 219 10581
imp 7106 10582
imp 10572 10583
imp 7021 10584
all 10585
= 59 843
imp 10587 89
all 10588
imp 10589 89
imp 546 10590
imp 376 10591
all 10592
* 871 5
* 6255 1
s 10595
= 10594 10596
imp 10597 89
all 10598
imp 10599 89
imp 10600 89
all 10601
imp 10602 89
imp 219 10603
imp 557 10604
imp 10593 10605
imp 2173 10606
all 10607
all 10608
spec 578 112 1478
spec 10609 17 10610
spec 10586 17 10611
spec 10569 5 10612
mp 542 10613 1478
mp 553 10614 1478
spec 92 17 1478
mp 10557 10615 10616
mp 892 10617 1478
= 7 736
imp 10619 89
all 10620
imp 10621 89
* 8640 17
s 10623
= 8668 10624
imp 10625 89
all 10626
imp 10627 89
imp 10622 10628
all 10629
imp 10630 89
all 10631
imp 10632 89
= 7 940
imp 10634 89
all 10635
imp 10636 89
* 7250 1
* 7281 17
s 10639
= 10638 10640
imp 10641 89
all 10642
imp 10643 89
imp 10637 10644
all 10645
imp 10646 89
all 10647
imp 10648 89
* 127 10624
+ 10650 17
* 8640 10651
s 10652
= 8668 10653
imp 10654 89
all 10655
imp 10656 89
imp 10622 10657
all 10658
* 17 8499
+ 10660 1
spec 10647 10661 1478
* 871 1
= 10663 5
imp 10664 89
all 10665
imp 10666 89
s 8745
* 8344 10668
* 112 10668
+ 10670 5
* 6977 10671
s 10672
= 1 10653
* 8640 1
s 10675
* 127 10676
+ 10677 1
* 8640 10678
s 10679
* 8642 10676
= 10680 10681
* 7281 1
s 10683
* 5 10684
+ 10685 1
* 7281 10686
s 10687
* 7281 5
s 10689
* 10690 10684
= 10688 10691
all 10692
spec 589 6977 1478
spec 10693 112 10694
spec 10682 5 10695
refl 10673
law 10697
subst 10674 10673 10669 10696 10698
= 1 127
imp 10700 89
* 8642 10624
= 8668 10702
imp 10703 89
all 10704
imp 10705 89
* 7281 337
s 10707
= 10663 10708
imp 10709 89
all 10710
imp 10711 89
* 10708 5
= 10663 10713
imp 10714 89
all 10715
imp 10716 89
imp 10712 10717
= 8592 17
imp 10719 89
all 10720
imp 10721 89
= 8592 69
imp 10723 89
all 10724
imp 10725 89
imp 10722 10726
all 10727
* 193 259
s 10729
spec 455 10730 1478
spec 10728 8344 10731
spec 10718 10668 10732
= 10638 10708
imp 10734 89
all 10735
imp 10736 89
imp 1327 10737
spec 10738 1 1478
spec 210 1 1478
spec 209 127 10740
spec 458 1 1478
spec 457 127 10742
mp 10622 10743 1478
mp 2473 10741 10744
mp 10701 10745 1478
mp 1415 10739 10746
mp 8672 10733 10747
mp 10706 1478 10748
intro 10749
* 7281 112
s 10751
* 10708 10752
= 10638 10753
imp 10754 89
all 10755
imp 10756 89
subst 2881 1 127 1478 2883
* 940 843
s 10759
* 10760 1
= 10761 5
imp 10762 89
all 10763
imp 10764 89
* 10668 8344
= 1 10702
* 8642 1
* 1 8642
= 10768 10769
spec 66 8344 1478
spec 10770 10668 10771
refl 10669
law 10773
subst 10767 10669 10766 10772 10774
* 6225 1
= 10776 10624
imp 10777 89
all 10778
imp 10779 89
= 10761 10752
imp 10781 89
all 10782
imp 10783 89
* 10752 5
= 10761 10785
imp 10786 89
all 10787
imp 10788 89
imp 10784 10789
* 2182 279
s 10791
* 10792 1
= 10793 17
imp 10794 89
all 10795
imp 10796 89
= 10793 69
imp 10798 89
all 10799
imp 10800 89
imp 10797 10801
all 10802
spec 455 6196 1478
spec 10803 10668 10804
spec 10790 8344 10805
* 6196 17
= 10807 10668
spec 10778 17 1478
mp 10808 10809 1478
intro 10810
mp 10780 10806 10811
subst 10765 10766 10669 10775 10812
subst 10757 127 1 10758 10813
mp 10706 1478 10814
intro 10815
mp 10701 10750 10816
intro 10817
dne 10818
subst 10667 10669 10673 10699 10819
intro 10820
gen 10821
mp 10659 10662 10822
intro 10823
mp 10649 1478 10824
intro 10825
gen 10826
mp 10550 1478 10827
intro 10828
dne 10829
mp 10633 1478 10830
intro 10831
gen 10832
mp 10553 10618 10833
intro 10834
dne 10835
mp 10546 1478 10836
intro 10837
gen 10838
mp 10473 10531 10839
intro 10840
dne 10841
intro 10842
intro 10843
gen 10844
mp 10488 10527 10845
mp 10476 10480 10846
intro 10847
intro 10848
gen 10849
gen 10850
mp 621 10469 10851
intro 10852
s 148
* 17 10854
+ 10855 5
* 112 10856
s 10857
= 10858 1
* 17 17
* 5 10860
* 1 10861
+ 5145 9564
+ 10862 10863
+ 51 10864
s 531
* 10866 10854
= 1 10867
= 10867 1
+ 51 9564
+ 51 5145
* 10870 10871
+ 51 9542
+ 51 9540
* 10873 10874
= 10875 1
+ 10862 9564
+ 10871 10877
* 5 9545
+ 10879 9542
+ 10874 10880
= 10881 1
+ 5145 10877
+ 51 10883
+ 9540 10880
+ 51 10885
= 10886 372
+ 10879 1
+ 9540 10888
+ 9540 1
+ 10879 10890
= 10889 10891
+ 5314 8
+ 5314 1
+ 5 10894
= 10893 10895
all 10896
spec 34 5145 1478
spec 10897 10862 10898
spec 10892 9564 10899
refl 10884
law 10901
subst 10887 10883 10864 10900 10902
+ 10874 1
+ 51 10890
= 10904 10905
+ 9085 1
= 10907 10375
all 10908
spec 23 51 1478
spec 10909 5145 10910
spec 10906 10877 10911
subst 10882 10884 10865 10903 10912
* 51 10871
* 9564 10871
+ 10914 10915
* 51 10874
* 9542 10874
+ 10917 10918
= 10919 1
+ 10871 10915
+ 10874 10918
= 10922 10904
= 10918 1
+ 9564 10862
+ 9542 1
+ 1 9542
= 10926 10927
spec 15 9564 1478
spec 10928 10862 10929
* 9564 5145
+ 9849 10931
* 9542 51
* 9542 9540
+ 10933 10934
= 10935 1
+ 9564 10931
+ 9542 10934
= 10938 10926
= 10934 1
* 1 10860
* 5 10941
* 5 9544
* 17 10943
= 10944 1
* 64 10860
spec 9858 10860 9859
* 59 10860
* 69 9544
* 1 9544
= 10949 10950
= 70 5145
spec 66 5 1478
spec 10952 1 10953
refl 10948
law 10955
subst 10951 59 64 10954 10956
= 1 10949
* 148 1
* 112 59
= 10959 10960
all 10961
spec 86 5 1478
spec 10962 1 10963
spec 84 10860 10964
subst 10958 10948 10942 10965 10956
subst 10945 10948 10946 10957 10966
subst 10945 10946 10862 10947 10967
* 17 5145
* 5 10969
* 112 9540
* 17 10971
= 10972 70
= 10971 1
* 5145 17
* 9540 1
* 5 444
= 10976 10977
spec 85 17 3790
spec 10978 17 10979
* 70 17
* 148 112
= 10982 1109
= 444 1109
spec 66 17 1478
spec 10984 1 10985
refl 10981
law 10987
subst 10983 70 5145 10986 10988
= 1 10982
spec 9788 1 9789
spec 10961 17 10991
subst 10990 10981 10969 10992 10988
subst 10974 10981 10975 10989 10993
subst 10974 10975 10941 10980 10994
refl 10970
law 10996
subst 10973 10969 10941 10995 10997
* 17 444
= 9876 10999
spec 10962 17 10963
spec 11000 5145 11001
subst 10940 10970 10942 10998 11002
subst 10940 10942 10862 10968 11003
refl 10937
law 11005
subst 10939 10931 10862 11004 11006
+ 1 10934
= 10935 11008
spec 53 9564 1478
refl 10932
law 11011
subst 11009 9849 9564 11010 11012
subst 10936 10937 10925 11007 11013
* 9542 372
+ 10933 9876
= 11015 11016
* 9566 8
* 9566 5
+ 11019 9785
= 11018 11020
all 11021
spec 74 9564 1478
spec 11022 51 11023
spec 11017 5145 11024
subst 10924 10932 10925 11014 11025
subst 10924 10925 10877 10930 11026
refl 10921
law 11028
subst 10923 10915 10877 11027 11029
+ 1 10918
= 10919 11031
= 10917 1
* 51 51
* 51 5145
+ 11034 11035
* 51 9540
+ 11034 11037
= 11038 1
+ 51 11035
+ 51 11037
= 11041 372
spec 56 5145 1478
refl 11040
law 11044
subst 11042 11035 5145 11043 11045
+ 1 11037
= 11038 11047
spec 56 51 1478
refl 11036
law 11050
subst 11048 11034 51 11049 11051
subst 11039 11040 10871 11046 11052
* 51 372
+ 11034 55
= 11054 11055
spec 10344 51 10345
spec 11056 5145 11057
subst 11033 11036 10871 11053 11058
refl 10916
law 11060
subst 11032 10914 10871 11059 11061
subst 10920 10921 10878 11030 11062
* 10873 1
+ 55 9876
= 11064 11065
spec 9089 9564 9090
spec 11066 10871 11067
subst 10876 10916 10878 11063 11068
subst 10876 10878 10865 10913 11069
* 10870 580
* 10873 10854
= 11072 11064
= 10854 1
+ 5145 51
+ 1 9540
= 10890 11076
spec 15 5145 1478
spec 11077 51 11078
s 5145
+ 9540 51
= 1 11081
= 11081 1
+ 5145 0
s 11084
+ 9540 0
s 11086
= 11087 193
add0 5145
law 11089
refl 11085
law 11091
subst 11088 11084 5145 11090 11092
addS 5145 0
law 11094
subst 11083 11085 11080 11093 11095
refl 11075
law 11097
subst 11082 11075 11080 11096 11098
= 10854 193
refl 580
law 11101
subst 11100 70 5145 10986 11102
subst 11074 11080 11075 11099 11103
subst 11074 11075 10871 11079 11104
refl 11071
law 11106
subst 11073 580 10871 11105 11107
* 1 10854
= 10867 11109
= 10866 1
+ 9564 51
spec 10928 51 10929
s 9564
+ 9542 51
= 1 11115
= 11115 1
+ 9564 0
s 11118
+ 9542 0
s 11120
= 11121 193
add0 9564
law 11123
refl 11119
law 11125
subst 11122 11118 9564 11124 11126
addS 9564 0
law 11128
subst 11117 11119 11114 11127 11129
refl 11112
law 11131
subst 11116 11112 11114 11130 11132
= 10866 193
spec 10984 5 10985
refl 585
law 11136
subst 11134 69 9564 11135 11137
subst 11111 11114 11112 11133 11138
subst 11111 11112 10870 11113 11139
refl 586
law 11141
subst 11110 585 10870 11140 11142
subst 10869 11071 10872 11108 11143
subst 10869 10872 10865 11070 11144
subst 10868 586 10865 11145 11142
+ 10864 51
+ 9540 9542
+ 10879 11148
+ 11149 51
= 11150 1
+ 51 10863
+ 10862 11152
+ 10879 372
+ 51 10888
= 11154 11155
* 17 9569
+ 11157 8
+ 11157 1
+ 5 11159
= 11158 11160
all 11161
spec 34 10862 1478
spec 11162 51 11163
spec 11156 10863 11164
+ 10863 51
+ 10862 11166
+ 11148 51
+ 10879 11168
= 11169 10888
= 11168 1
+ 5145 10870
+ 9540 372
= 11173 10905
spec 10897 51 10898
spec 11174 9564 11175
+ 5145 11112
+ 9540 11115
= 11178 10890
refl 11177
law 11180
subst 11179 11112 10870 11113 11181
+ 11148 1
+ 9540 10926
= 11183 11184
+ 5314 5
+ 11186 1
= 11187 10893
all 11188
spec 23 5145 1478
spec 11189 9564 11190
spec 11185 51 11191
subst 11171 11177 11172 11182 11192
subst 11171 11172 11152 11176 11193
refl 11167
law 11195
subst 11170 11166 11152 11194 11196
+ 11149 1
+ 10879 11183
= 11198 11199
+ 11157 5
+ 11201 1
= 11202 11158
all 11203
spec 23 10862 1478
spec 11204 10863 11205
spec 11200 51 11206
subst 11151 11167 11153 11197 11207
subst 11151 11153 10865 11165 11208
s 10864
= 1 11150
+ 10864 0
s 11212
+ 11149 0
s 11214
= 11215 193
add0 10864
law 11217
refl 11213
law 11219
subst 11216 11212 10864 11218 11220
addS 10864 0
law 11222
subst 11151 11213 11210 11221 11223
refl 11147
law 11225
subst 11211 11147 11210 11224 11226
= 10858 193
= 10857 1
* 1 9564
+ 11230 5
+ 1 11231
* 17 11232
* 5 9542
+ 11234 17
+ 5 11235
* 112 11236
= 11237 1
* 17 11231
+ 70 11239
* 112 11235
+ 148 11241
= 11242 1
+ 5145 11239
+ 9540 11241
= 11245 10890
= 11241 1
* 17 11230
+ 11248 69
* 112 11234
+ 11250 531
= 11251 1
+ 10862 69
+ 10879 531
= 11254 10888
refl 11253
law 11256
subst 11255 69 9564 11135 11257
+ 1 531
= 11251 11259
= 11250 1
* 17 9564
* 1 11262
* 5 10238
= 11264 59
= 10238 1
* 9564 17
spec 11000 17 11001
* 69 17
= 10244 1109
refl 11269
law 11271
subst 11270 69 9564 11135 11272
= 1 10244
* 531 1
* 112 70
= 11275 11276
spec 9788 5 9789
spec 11277 17 11278
subst 11274 11269 11262 11279 11272
subst 11266 11269 11267 11273 11280
subst 11266 11267 10861 11268 11281
refl 11263
law 11283
subst 11265 11262 10861 11282 11284
* 5145 9564
spec 10978 9564 10979
* 70 9564
* 148 9542
= 11289 9543
refl 11288
law 11291
subst 11290 70 5145 10986 11292
= 1 11289
spec 10961 9564 10991
subst 11294 11288 11248 11295 11292
subst 11261 11288 11286 11293 11296
subst 11261 11286 11263 11287 11297
subst 11261 11263 10862 11285 11298
refl 11249
law 11300
subst 11260 11248 10862 11299 11301
subst 11252 11253 10877 11258 11302
+ 11234 1
* 112 11304
+ 11250 444
= 11305 11306
spec 9758 11230 9759
spec 11307 5 11308
subst 11247 11249 10877 11303 11309
refl 11244
law 11311
subst 11246 11239 10877 11310 11312
+ 1 11241
= 11242 11314
refl 11240
law 11316
subst 11315 70 5145 10986 11317
subst 11243 11244 10883 11313 11318
spec 9758 1 9759
spec 8937 11231 11320
subst 11238 11240 10883 11319 11321
subst 11238 10883 10864 10900 11322
= 10857 444
= 10856 1
+ 11231 1
+ 11235 5
= 11327 1
+ 11230 13
+ 11234 8
+ 5 11304
= 11330 11331
* 17 9566
+ 11333 8
+ 11333 1
+ 5 11335
= 11334 11336
all 11337
spec 34 11230 1478
spec 11338 1 11339
spec 11332 5 11340
+ 11230 8
+ 11234 18
= 11343 11304
refl 11342
law 11345
subst 11344 8 13 9127 11346
+ 11235 1
+ 11234 25
= 11348 11349
+ 11333 5
+ 11351 1
= 11352 11334
all 11353
spec 23 11230 1478
spec 11354 5 11355
spec 11350 1 11356
subst 11328 11342 11329 11347 11357
subst 11328 11329 11232 11341 11358
= 10856 13
= 10855 1
* 5 10871
* 17 10874
= 11363 1
+ 5 11230
spec 8258 11230 8259
* 5 5145
+ 8921 11367
* 17 9540
+ 8924 11369
= 11370 1
+ 5 11367
+ 17 11369
= 11373 25
= 11369 1
* 64 17
spec 9858 17 9859
* 59 17
* 69 112
= 11379 1109
refl 11378
law 11381
subst 11380 59 64 10954 11382
= 1 11379
spec 84 17 10964
subst 11384 11378 11367 11385 11382
subst 11375 11378 11376 11383 11386
subst 11375 11376 11230 11377 11387
refl 11372
law 11389
subst 11374 11367 11230 11388 11390
+ 1 11369
= 11370 11392
refl 11368
law 11394
subst 11393 8921 5 3593 11395
subst 11371 11372 11365 11391 11396
spec 8953 5145 8954
subst 11364 11368 11365 11397 11398
subst 11364 11365 11231 11366 11399
= 10855 70
refl 581
law 11402
subst 11401 580 10871 11105 11403
subst 11361 11362 11231 11400 11404
refl 582
law 11406
subst 11360 581 11231 11405 11407
subst 11325 11326 11232 11359 11408
refl 583
law 11410
subst 11324 582 11232 11409 11411
subst 11229 11233 10864 11323 11412
refl 584
law 11414
subst 11228 583 10864 11413 11415
subst 10859 11210 11147 11227 11416
subst 10859 11147 10865 11209 11417
subst 10859 10865 586 11146 11418
gen 11419
gen 11420
gen 11421
mp 590 10853 11422
intro 11423
* 5565 5
* 6196 1
s 11426
= 11425 11427
imp 11428 89
all 11429
imp 11430 89
imp 11431 89
all 11432
imp 11433 89
= 58 337
imp 11435 89
all 11436
spec 6974 193 1478
spec 430 1 1478
mp 430 11438 11439
= 113 127
imp 11441 89
all 11442
imp 11443 89
imp 807 186
imp 2169 11445
spec 1735 17 1736
spec 11446 112 11447
+ 193 5
= 11449 17
spec 599 5 1478
+ 6 17
= 11452 1
+ 51 13
+ 168 5
= 1 11455
= 11455 1
+ 3859 5
= 11458 1
+ 51 18
= 11460 372
refl 10375
law 11462
subst 11461 8 13 9127 11463
+ 3859 1
+ 51 25
= 11465 11466
spec 10909 5 10910
spec 11467 1 11468
subst 11459 10375 11454 11464 11469
= 11455 13
= 168 1
+ 5 51
spec 8258 51 8259
= 1 3887
= 3887 1
+ 5 0
s 11477
= 3895 193
add0 5
law 11480
refl 11478
law 11482
subst 11479 11477 5 11481 11483
addS 5 0
law 11485
subst 11476 11478 6 11484 11486
refl 11473
law 11488
subst 11475 11473 6 11487 11489
subst 11472 11473 9085 11474 11490
refl 7
law 11492
subst 11471 6 9085 11491 11493
subst 11457 10907 11454 11470 11494
subst 11456 7 11454 11495 11493
+ 372 5
spec 10909 1 10910
spec 10908 5 11498
= 11452 42
= 6 1
+ 1 51
spec 15 1 1478
spec 14 51 11503
= 1 11473
= 11473 1
+ 1 0
s 11507
= 11478 193
add0 1
law 11510
refl 11508
law 11512
subst 11509 11507 1 11511 11513
addS 1 0
law 11515
subst 11506 11508 193 11514 11516
refl 11502
law 11518
subst 11505 11502 193 11517 11519
subst 11501 11502 372 11504 11520
refl 11449
law 11522
subst 11500 193 372 11521 11523
subst 11453 11497 11454 11499 11524
subst 11453 11454 7 11496 11525
subst 11453 7 17 1478 11526
mp 11450 11451 11527
intro 11528
mp 601 11448 11529
mp 11444 11530 1478
mp 336 11440 11531
* 7128 5
s 10776
= 11533 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
all 11539
imp 11540 89
* 5565 1
* 5564 5564
* 5564 11543
s 11544
= 11542 11545
imp 11546 89
all 11547
= 372 5564
imp 11549 89
all 11550
imp 11551 89
spec 529 558 1478
= 372 306
imp 11554 89
all 11555
imp 11556 89
imp 376 11557
imp 8446 11558
spec 442 168 1478
spec 11559 337 11560
mp 8442 11561 8477
mp 7021 11562 1478
mp 11552 11553 11563
* 736 843
s 11565
* 11566 5
s 10761
= 11567 11568
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
all 11573
imp 11574 89
* 305 17
* 305 7127
* 11576 11577
+ 11578 5
* 7128 11579
= 11580 11534
imp 11581 89
all 11582
imp 11583 89
* 303 5564
* 3204 11585
+ 11586 1
spec 11573 11587 1478
* 5565 11587
* 6196 11586
s 11590
= 11589 11591
spec 11582 11586 1478
= 11580 1
* 5565 11586
+ 11595 11542
* 7128 11578
+ 11597 11533
= 11598 1
+ 11595 11545
* 7127 7127
* 7127 11601
s 11602
+ 11597 11603
= 11604 1
* 690 11586
s 11606
+ 11595 11607
* 6134 11578
s 11609
+ 11597 11610
= 11611 1
+ 5565 690
* 11613 11586
s 11614
+ 7128 6134
* 11616 11578
s 11617
* 1 11578
s 11619
= 11618 11620
= 1 6225
= 6225 1
+ 303 168
* 11624 259
s 11625
+ 305 303
* 11627 696
s 11628
= 11629 1
+ 5564 690
s 11631
= 1 11616
+ 7128 1
+ 7127 1
s 11635
= 11634 11636
spec 11 5564 1478
spec 11637 690 11638
refl 11613
law 11640
subst 11633 11613 11632 11639 11641
= 11629 193
* 11627 1
+ 743 486
= 11644 11645
+ 736 5
* 11647 1
+ 7729 59
= 11648 11649
all 11650
spec 80 303 1478
spec 11651 168 11652
spec 11646 259 11653
refl 11626
law 11655
subst 11643 11625 11631 11654 11656
subst 11630 11632 11613 11642 11657
s 3682
= 6225 11659
+ 303 17
s 11661
= 1 11627
addS 303 17
law 11664
refl 11624
law 11666
subst 11663 11624 11662 11665 11667
= 736 193
+ 305 112
= 1 11670
refl 11661
law 11672
subst 11671 11661 127 1478 11673
refl 305
law 11675
subst 11669 127 11661 11674 11676
subst 9096 11662 11624 11668 11677
refl 6196
law 11679
subst 11660 305 11624 11678 11680
subst 11623 11626 11613 11658 11681
subst 11622 6196 11613 11682 11680
refl 11615
law 11684
subst 11621 11613 6196 11683 11685
+ 11595 11606
s 11687
+ 11597 11609
s 11689
= 11690 193
= 1 11617
* 11616 1
* 7128 1
* 6134 1
+ 11694 11695
= 11693 11696
+ 11566 5
* 11698 1
* 11566 1
+ 11700 59
= 11699 11701
all 11702
spec 80 5565 1478
spec 11703 690 11704
spec 11697 11586 11705
refl 11614
law 11707
subst 11692 11614 11687 11706 11708
refl 11688
law 11710
subst 11691 11687 11614 11709 11711
addS 11595 11606
law 11713
subst 11612 11688 11615 11712 11714
subst 11612 11615 11591 11686 11715
+ 11597 193
= 11604 11717
= 1 11609
= 11609 1
* 168 3204
* 259 11585
* 11721 11722
* 696 11577
* 1 11724
= 11725 11602
* 303 11576
= 1 11727
= 11727 1
* 168 5
* 303 11730
* 303 17
* 305 11732
= 11733 743
refl 11731
law 11735
subst 11734 11730 259 1478 11736
+ 11234 9540
+ 9564 11738
+ 5 11739
= 1 11733
= 11733 1
+ 5 9564
* 3861 11743
* 3917 9547
= 11745 1
+ 11743 11738
+ 9547 1
+ 17 10926
= 11748 11749
spec 8827 9564 8828
spec 11750 11738 11751
* 51 11743
* 112 11743
+ 11753 11754
* 51 9547
* 127 9547
+ 11756 11757
= 11758 1
+ 11743 11754
+ 9547 11757
= 11761 11748
= 11757 1
+ 9540 11234
+ 1 5314
= 10894 11765
spec 15 9540 1478
spec 11766 11234 11767
* 112 9564
+ 148 11769
* 127 9542
+ 146 11771
= 11772 1
+ 9540 11769
+ 5314 11771
= 11775 10894
= 11771 1
* 5 531
* 17 3500
= 11779 70
refl 11778
law 11781
subst 11780 531 9542 9945 11782
* 9540 17
* 5314 1
* 17 3048
= 11785 11786
spec 10962 112 10963
spec 11787 17 11788
* 148 17
* 146 112
= 11791 1109
refl 11790
law 11793
subst 11792 148 9540 10273 11794
= 1 11791
* 146 1
* 127 70
= 11797 11798
spec 3808 5 3809
spec 11799 17 11800
subst 11796 11790 11769 11801 11794
subst 11777 11790 11784 11795 11802
subst 11777 11784 11778 11789 11803
subst 11777 11778 11234 11783 11804
refl 11774
law 11806
subst 11776 11769 11234 11805 11807
+ 1 11771
= 11772 11809
refl 11770
law 11811
subst 11810 148 9540 10273 11812
subst 11773 11774 11764 11808 11813
* 127 25
+ 146 3048
= 11815 11816
* 337 8
+ 3804 3053
= 11818 11819
all 11820
spec 74 112 1478
spec 11821 5 11822
spec 11817 9564 11823
subst 11763 11770 11764 11814 11824
subst 11763 11764 11738 11768 11825
refl 11760
law 11827
subst 11762 11754 11738 11826 11828
+ 1 11757
= 11758 11830
= 11756 1
* 51 9564
+ 244 11833
+ 4622 10319
= 11835 1
+ 5 11833
+ 17 10319
= 11838 25
spec 56 9564 1478
refl 11837
law 11841
subst 11839 11833 9564 11840 11842
+ 1 10319
= 11835 11844
refl 11834
law 11846
subst 11845 244 5 10333 11847
subst 11836 11837 11743 11843 11848
spec 10340 9564 10346
subst 11832 11834 11743 11849 11850
refl 11755
law 11852
subst 11831 11753 11743 11851 11853
subst 11759 11760 11747 11829 11854
spec 10440 11743 10441
subst 11746 11755 11747 11855 11856
subst 11746 11747 11740 11752 11857
* 3861 11730
* 3917 11732
= 11860 10438
= 11732 1
* 3859 5
* 3861 17
= 11864 1
+ 244 69
+ 4622 531
= 11867 1
+ 5 69
+ 17 531
= 11870 25
refl 11869
law 11872
subst 11871 69 9564 11135 11873
= 11867 11259
refl 11866
law 11876
subst 11875 244 5 10333 11877
subst 11868 11869 11743 11874 11878
= 10420 10423
spec 9089 17 9090
spec 11880 5 11881
subst 11865 11866 11743 11879 11882
= 11732 5145
refl 11730
law 11885
subst 11884 168 3859 3907 11886
subst 11862 11863 11743 11883 11887
refl 11859
law 11889
subst 11861 11730 11743 11888 11890
* 1 11732
= 11733 11892
subst 11893 303 3861 9919 11736
subst 11742 11859 11744 11891 11894
subst 11742 11744 11740 11858 11895
subst 11741 11731 11740 11896 11736
+ 5 9540
* 3859 11898
+ 17 5314
* 3861 11900
= 11901 1
+ 9564 11234
+ 11898 11903
+ 9542 11333
+ 11900 11905
= 11906 1
+ 9540 11903
+ 5 11908
+ 5314 11905
+ 17 11910
= 11911 25
= 11910 1
+ 9564 11764
+ 5314 11333
+ 9542 11915
= 11916 10926
refl 11914
law 11918
subst 11917 11764 11738 11768 11919
+ 5314 10926
+ 9542 10894
= 11921 11922
+ 948 8
+ 948 1
+ 5 11925
= 11924 11926
all 11927
spec 34 9540 1478
spec 11928 9564 11929
spec 11923 11234 11930
subst 11913 11914 11739 11920 11931
refl 11909
law 11933
subst 11912 11908 11739 11932 11934
+ 11900 1
+ 17 10894
= 11936 11937
spec 8827 9540 8828
spec 11938 11903 11939
subst 11907 11909 11740 11935 11940
* 51 11898
* 17 11898
+ 11942 11943
* 51 11900
* 112 11900
+ 11945 11946
= 11947 1
+ 11898 11943
+ 11900 11946
= 11950 11936
= 11946 1
+ 69 11369
* 112 5314
+ 531 11954
= 11955 1
+ 9564 11369
+ 9542 11954
= 11958 10926
= 11954 1
* 9564 112
spec 11000 112 11001
* 531 127
= 11963 2965
refl 11379
law 11965
subst 11964 69 9564 11135 11966
= 1 11963
spec 11277 112 11278
subst 11968 11379 11369 11969 11966
subst 11960 11379 11961 11967 11970
subst 11960 11961 11234 11962 11971
refl 11957
law 11973
subst 11959 11369 11234 11972 11974
+ 1 11954
= 11955 11976
refl 11953
law 11978
subst 11977 69 9564 11135 11979
subst 11956 11957 11903 11975 11980
* 112 25
+ 531 444
= 11982 11983
spec 9758 5 9759
spec 11984 9540 11985
subst 11952 11953 11903 11981 11986
refl 11949
law 11988
subst 11951 11943 11903 11987 11989
+ 1 11946
= 11947 11991
= 11945 1
+ 244 11037
* 51 5314
+ 4622 11995
= 11996 1
+ 5 11037
+ 17 11995
= 11999 25
spec 56 9540 1478
refl 11998
law 12002
subst 12000 11037 9540 12001 12003
+ 1 11995
= 11996 12005
refl 11994
law 12007
subst 12006 244 5 10333 12008
subst 11997 11998 11898 12004 12009
spec 10340 9540 10346
subst 11993 11994 11898 12010 12011
refl 11944
law 12013
subst 11992 11942 11898 12012 12014
subst 11948 11949 11904 11990 12015
spec 11880 11898 11881
subst 11902 11944 11904 12016 12017
subst 11902 11904 11740 11941 12018
* 3859 3204
* 3861 11576
= 12021 10420
= 11576 1
* 3861 5
* 3917 17
= 12025 1
+ 244 148
+ 4622 146
= 12028 1
+ 5 148
+ 17 146
= 12031 25
refl 12030
law 12033
subst 12032 148 9540 10273 12034
+ 1 146
= 12028 12036
refl 12027
law 12038
subst 12037 244 5 10333 12039
subst 12029 12030 11898 12035 12040
spec 10440 5 10441
subst 12026 12027 11898 12041 12042
= 11576 5145
refl 3204
law 12045
subst 12044 303 3861 9919 12046
subst 12023 12024 11898 12043 12047
refl 12020
law 12049
subst 12022 3204 11898 12048 12050
* 1 11576
= 11727 12052
refl 11721
law 12054
subst 12053 168 3859 3907 12055
subst 11729 12020 11899 12051 12056
subst 11729 11899 11740 12019 12057
subst 11729 11740 11731 11897 12058
subst 11729 11731 5564 11737 12059
subst 11728 11721 5564 12060 12055
* 7127 1
= 12062 11602
= 1 11724
= 11724 1
* 259 303
* 12066 5564
* 696 305
* 12068 7127
* 1 7127
= 12069 12070
* 696 1
= 12072 3682
spec 66 259 1478
spec 12073 303 12074
refl 12067
law 12076
subst 12071 12066 5564 12075 12077
= 1 12069
* 12068 1
* 696 743
= 12080 12081
* 843 5
* 12083 1
* 843 59
= 12084 12085
all 12086
spec 86 259 1478
spec 12087 303 12088
spec 12082 5564 12089
subst 12079 12067 11722 12090 12077
subst 12065 12067 11543 12078 12091
refl 11722
law 12093
subst 12064 11722 11543 12092 12094
refl 11544
law 12096
subst 12063 11543 11722 12095 12097
subst 11726 5564 11721 12061 12098
* 11576 1
* 6134 12100
* 11727 12072
= 12101 12102
* 6180 59
* 843 1
* 306 12105
= 12104 12106
all 12107
* 4536 59
* 1082 70
= 12109 12110
all 12111
all 12112
spec 537 168 1478
spec 12113 259 12114
spec 12108 3204 12115
spec 12103 11585 12116
subst 11720 11723 11544 12099 12117
refl 11606
law 12119
subst 11719 11606 11544 12118 12120
refl 11600
law 12122
subst 11718 11544 11606 12121 12123
subst 11605 11608 11591 11716 12124
+ 11597 1
= 11598 12126
refl 11596
law 12128
subst 12127 11542 11545 1478 12129
subst 11599 11600 11591 12125 12130
+ 11578 1
* 7128 12132
+ 11597 11694
= 12133 12134
* 11566 8
+ 11567 11700
= 12136 12137
all 12138
spec 74 5565 1478
spec 12139 11586 12140
spec 12135 1 12141
subst 11594 11596 11591 12131 12142
mp 11592 11593 12143
intro 12144
mp 11584 11588 12145
intro 12146
mp 11575 1478 12147
intro 12148
gen 12149
mp 11548 11564 12150
intro 12151
dne 12152
mp 11541 1478 12153
intro 12154
gen 12155
mp 11437 11532 12156
intro 12157
dne 12158
mp 11434 1478 12159
intro 12160
gen 12161
mp 218 1478 12162
intro 12163
dne 12164
intro 12165
intro 12166
intro 12167
intro 12168
gen 12169
gen 12170
gen 12171
gen 12172
mp 579 11424 12173
intro 12174
* 3500 69
= 12176 1
* 112 83
* 112 69
* 127 12179
= 12180 1
* 112 9857
* 146 148
= 1 12183
spec 11799 70 11800
refl 533
law 12186
subst 12184 533 12182 12185 12187
= 12180 3048
= 12179 1
* 17 148
= 1 12191
= 12191 1
= 12191 70
refl 9857
law 12195
subst 12194 70 5145 10986 12196
subst 12193 11367 11230 11388 12197
subst 12192 9857 11230 12198 12196
* 17 64
= 11769 1
* 1 69
= 11778 59
refl 12202
law 12204
subst 12203 69 9564 11135 12205
* 5145 5
spec 10978 5 10979
* 70 5
= 11790 5145
refl 12209
law 12211
subst 12210 70 5145 10986 12212
= 1 11790
spec 10961 5 10991
subst 12214 12209 12200 12215 12212
subst 12201 12209 12207 12213 12216
subst 12201 12207 12202 12208 12217
subst 12201 12202 11230 12206 12218
= 12179 444
refl 83
law 12221
subst 12220 59 64 10954 12222
subst 12190 12200 11230 12219 12223
subst 12190 11230 9857 12199 12224
refl 12178
law 12226
subst 12189 83 9857 12225 12227
subst 12181 12182 533 12188 12228
spec 10253 59 10254
subst 12177 12178 533 12229 12230
gen 12231
gen 12232
gen 12233
gen 12234
mp 538 12175 12235
intro 12236
spec 520 1 1478
mp 376 12238 1478
* 168 1
* 17 10860
s 12241
= 12240 12242
imp 12243 89
all 12244
imp 12245 89
s 59
* 6 12247
= 12248 524
spec 12244 12247 1478
s 64
* 193 12251
* 1 1
* 1 12253
s 12254
= 12252 12255
subst 3002 5 193 1478 3010
* 6 5
s 12258
* 5811 12259
= 12260 1
+ 12253 12254
+ 12253 12262
+ 12253 12263
+ 1 12264
+ 1 12265
+ 1 12266
+ 51 12267
+ 51 12268
* 193 193
* 193 12270
s 12271
* 6 6
* 6 12273
s 12274
= 1 12275
= 12275 1
+ 12268 51
+ 522 523
+ 522 12279
+ 522 12280
+ 5 12281
+ 5 12282
+ 5 12283
+ 51 12284
+ 12285 51
= 12286 1
+ 12267 51
+ 51 12288
+ 12284 51
+ 51 12290
= 12291 372
= 12290 1
+ 51 12266
+ 1 12294
spec 10376 12266 10378
+ 12266 51
+ 1 12297
+ 12283 51
+ 5 12299
= 12300 8
= 12299 1
+ 51 12265
+ 1 12303
spec 10376 12265 10378
+ 12265 51
+ 1 12306
+ 12282 51
+ 5 12308
= 12309 8
= 12308 1
+ 51 12264
+ 1 12312
spec 10376 12264 10378
+ 12264 51
+ 1 12315
+ 12281 51
+ 5 12317
= 12318 8
= 12317 1
+ 51 12263
+ 12253 12321
+ 522 372
+ 522 1
+ 51 12324
= 12323 12325
+ 10860 8
+ 10860 1
+ 5 12328
= 12327 12329
all 12330
spec 34 12253 1478
spec 12331 51 12332
spec 12326 12263 12333
+ 12263 51
+ 12253 12335
+ 12280 51
+ 522 12337
= 12338 12324
= 12337 1
+ 51 12262
+ 12253 12341
spec 12326 12262 12333
+ 12262 51
+ 12253 12344
+ 12279 51
+ 522 12346
= 12347 12324
= 12346 1
+ 51 12254
+ 12253 12350
spec 12326 12254 12333
+ 12254 51
+ 12253 12353
+ 523 51
+ 522 12355
= 12356 12324
+ 523 1
+ 1 523
= 12358 12359
spec 15 12254 1478
spec 12360 51 12361
refl 12354
law 12363
subst 12357 12353 12350 12362 12364
+ 12279 1
+ 522 12358
= 12366 12367
+ 10860 5
+ 12369 1
= 12370 12327
all 12371
spec 23 12253 1478
spec 12372 12254 12373
spec 12368 51 12374
subst 12349 12354 12351 12365 12375
subst 12349 12351 12341 12352 12376
refl 12345
law 12378
subst 12348 12344 12341 12377 12379
+ 12280 1
+ 522 12366
= 12381 12382
spec 12372 12262 12373
spec 12383 51 12384
subst 12340 12345 12342 12380 12385
subst 12340 12342 12321 12343 12386
refl 12336
law 12388
subst 12339 12335 12321 12387 12389
+ 12281 1
+ 522 12381
= 12391 12392
spec 12372 12263 12373
spec 12393 51 12394
subst 12320 12336 12322 12390 12395
subst 12320 12322 12312 12334 12396
refl 12316
law 12398
subst 12319 12315 12312 12397 12399
+ 12282 1
+ 5 12391
= 12401 12402
spec 22 12264 8870
spec 12403 51 12404
subst 12311 12316 12313 12400 12405
subst 12311 12313 12303 12314 12406
refl 12307
law 12408
subst 12310 12306 12303 12407 12409
+ 12283 1
+ 5 12401
= 12411 12412
spec 22 12265 8870
spec 12413 51 12414
subst 12302 12307 12304 12410 12415
subst 12302 12304 12294 12305 12416
refl 12298
law 12418
subst 12301 12297 12294 12417 12419
+ 12284 1
+ 5 12411
= 12421 12422
spec 22 12266 8870
spec 12423 51 12424
subst 12293 12298 12295 12420 12425
subst 12293 12295 12268 12296 12426
refl 12289
law 12428
subst 12292 12288 12268 12427 12429
+ 12285 1
+ 51 12421
= 12431 12432
spec 10909 12267 10910
spec 12433 51 12434
subst 12287 12289 12269 12430 12435
s 12268
= 1 12286
+ 12268 0
s 12439
+ 12285 0
s 12441
= 12442 193
add0 12268
law 12444
refl 12440
law 12446
subst 12443 12439 12268 12445 12447
addS 12268 0
law 12449
subst 12287 12440 12437 12448 12450
refl 12278
law 12452
subst 12438 12278 12437 12451 12453
= 12275 193
= 12274 1
+ 1 12253
+ 1 12457
+ 51 12458
* 372 12459
+ 5 522
+ 5 12461
+ 51 12462
* 9085 12463
= 12464 1
+ 1 12263
+ 12459 12466
+ 5 12280
+ 12463 12468
= 12469 1
+ 12458 12466
+ 51 12471
+ 12462 12468
+ 51 12473
= 12474 372
= 12473 1
+ 12457 12466
+ 1 12477
+ 12461 12468
+ 5 12479
= 12480 8
= 12479 1
+ 12253 12466
+ 1 12483
+ 522 12468
+ 5 12485
= 12486 8
+ 522 8
+ 5 12324
= 12488 12489
spec 12331 1 12332
spec 12490 12263 12491
refl 12484
law 12493
subst 12487 12483 12265 12492 12494
+ 12461 1
= 12496 12489
spec 22 12253 8870
spec 12497 12466 12498
subst 12482 12484 12266 12495 12499
refl 12478
law 12501
subst 12481 12477 12266 12500 12502
+ 12462 1
+ 5 12496
= 12504 12505
spec 22 12457 8870
spec 12506 12466 12507
subst 12476 12478 12267 12503 12508
refl 12472
law 12510
subst 12475 12471 12267 12509 12511
+ 12463 1
+ 51 12504
= 12513 12514
spec 10909 12458 10910
spec 12515 12466 12516
subst 12470 12472 12268 12512 12517
* 51 12459
* 1 12459
+ 12519 12520
* 51 12463
* 5 12463
+ 12522 12523
= 12524 1
+ 12459 12520
+ 12463 12523
= 12527 12513
= 12523 1
* 1 12458
+ 52 12530
* 5 12462
+ 8921 12532
= 12533 1
+ 1 12530
+ 5 12532
= 12536 8
= 12532 1
* 1 12457
+ 12253 12539
* 5 12461
+ 522 12541
= 12542 12324
* 5 8
+ 522 59
= 12544 12545
spec 73 1 8974
spec 12546 12253 12547
refl 12540
law 12549
subst 12543 12539 12262 12548 12550
spec 12546 12457 12547
subst 12538 12540 12263 12551 12552
refl 12535
law 12554
subst 12537 12530 12263 12553 12555
+ 1 12532
= 12533 12557
refl 12531
law 12559
subst 12558 52 1 8982 12560
subst 12534 12535 12466 12556 12561
spec 8989 12458 8990
subst 12529 12531 12466 12562 12563
refl 12526
law 12565
subst 12528 12520 12466 12564 12566
+ 1 12523
= 12524 12568
= 12522 1
* 51 12458
+ 11034 12571
* 51 12462
+ 11034 12573
= 12574 1
+ 51 12571
+ 51 12573
= 12577 372
= 12573 1
* 51 12457
+ 55 12580
* 51 12461
+ 244 12582
= 12583 1
+ 1 12580
+ 5 12582
= 12586 8
= 12582 1
* 51 12253
+ 55 12589
* 51 522
+ 244 12591
= 12592 1
+ 1 12589
+ 5 12591
= 12595 8
spec 56 12253 1478
refl 12594
law 12598
subst 12596 12589 12253 12597 12599
+ 1 12591
= 12592 12601
refl 12590
law 12603
subst 12602 55 1 9471 12604
subst 12593 12594 12457 12600 12605
spec 10344 1 10345
spec 10343 12253 12607
subst 12588 12590 12457 12606 12608
refl 12585
law 12610
subst 12587 12580 12457 12609 12611
+ 1 12582
= 12583 12613
refl 12581
law 12615
subst 12614 55 1 9471 12616
subst 12584 12585 12458 12612 12617
spec 10343 12457 12607
subst 12579 12581 12458 12618 12619
refl 12576
law 12621
subst 12578 12571 12458 12620 12622
+ 1 12573
= 12574 12624
refl 12572
law 12626
subst 12625 11034 51 11049 12627
subst 12575 12576 12459 12623 12628
spec 11056 12458 11057
subst 12570 12572 12459 12629 12630
refl 12521
law 12632
subst 12569 12519 12459 12631 12633
subst 12525 12526 12467 12567 12634
spec 9089 1 9090
spec 9088 12459 12636
subst 12465 12521 12467 12635 12637
subst 12465 12467 12268 12518 12638
* 372 12270
* 9085 12273
= 12641 9086
= 12273 1
* 372 372
* 9085 9085
= 12645 1
+ 372 12457
spec 10908 12457 11498
* 1 372
+ 11054 12649
* 51 9085
* 5 9085
+ 12651 12652
= 12653 1
+ 372 12649
+ 9085 12652
= 12656 10907
= 12652 1
+ 52 12253
+ 8921 522
+ 1 522
= 12660 12661
refl 12659
law 12663
subst 12662 52 1 8982 12664
spec 8989 1 8990
subst 12658 12659 12457 12665 12666
refl 12655
law 12668
subst 12657 12649 12457 12667 12669
+ 1 12652
= 12653 12671
= 12651 1
+ 11034 244
= 12674 1
+ 51 55
+ 51 244
= 12677 372
refl 12676
law 12679
subst 12678 55 1 9471 12680
+ 1 244
= 12674 12682
refl 11055
law 12684
subst 12683 11034 51 11049 12685
subst 12675 12676 372 12681 12686
spec 11056 1 11057
subst 12673 11055 372 12687 12688
refl 12650
law 12690
subst 12672 11054 372 12689 12691
subst 12654 12655 12647 12670 12692
spec 9088 372 12636
subst 12646 12650 12647 12693 12694
subst 12646 12647 12459 12648 12695
* 372 193
* 9085 6
= 12698 9086
refl 12697
law 12700
subst 12699 193 372 11521 12701
* 1 6
= 12273 12703
refl 12270
law 12705
subst 12704 193 372 11521 12706
subst 12643 12697 12644 12702 12707
subst 12643 12644 12459 12696 12708
refl 12640
law 12710
subst 12642 12270 12459 12709 12711
* 1 12273
= 12274 12713
refl 12271
law 12715
subst 12714 193 372 11521 12716
subst 12456 12640 12460 12712 12717
subst 12456 12460 12268 12639 12718
refl 12272
law 12720
subst 12455 12271 12268 12719 12721
subst 12277 12437 12278 12454 12722
subst 12277 12278 12269 12436 12723
subst 12276 12272 12269 12724 12721
+ 51 372
+ 51 12457
* 12726 12727
+ 51 9085
+ 51 12461
* 12729 12730
= 12731 1
+ 1 12466
+ 51 12733
+ 12727 12734
+ 5 12468
+ 51 12736
+ 12730 12737
= 12738 1
+ 12457 12734
+ 51 12740
+ 12461 12737
+ 51 12742
= 12743 372
= 12742 1
+ 12253 12734
+ 1 12746
+ 522 12737
+ 5 12748
= 12749 8
= 12748 1
+ 12253 12733
+ 51 12752
+ 522 12736
+ 51 12754
= 12755 372
= 12754 1
spec 12490 12466 12491
subst 12757 12484 12266 12495 12758
refl 12753
law 12760
subst 12756 12752 12266 12759 12761
spec 12326 12733 12333
subst 12751 12753 12294 12762 12763
refl 12747
law 12765
subst 12750 12746 12294 12764 12766
spec 12497 12734 12498
subst 12745 12747 12295 12767 12768
subst 12745 12295 12268 12296 12769
refl 12741
law 12771
subst 12744 12740 12268 12770 12772
+ 12730 1
+ 51 12496
= 12774 12775
spec 10909 12457 10910
spec 12776 12734 12777
subst 12739 12741 12269 12773 12778
* 51 12727
* 372 12727
+ 12780 12781
* 51 12730
* 9085 12730
+ 12783 12784
= 12785 1
+ 12727 12781
+ 12730 12784
= 12788 12774
= 12784 1
+ 1 12262
+ 12727 12791
+ 5 12279
+ 12730 12793
= 12794 1
+ 12457 12791
+ 51 12796
+ 12461 12793
+ 51 12798
= 12799 372
= 12798 1
+ 12253 12791
+ 1 12802
+ 522 12793
+ 5 12804
= 12805 8
spec 12490 12262 12491
refl 12803
law 12808
subst 12806 12802 12466 12807 12809
spec 12497 12791 12498
subst 12801 12803 12733 12810 12811
refl 12797
law 12813
subst 12800 12796 12733 12812 12814
spec 12776 12791 12777
subst 12795 12797 12734 12815 12816
* 1 12727
+ 12780 12818
* 5 12730
+ 12783 12820
= 12821 1
+ 12727 12818
+ 12730 12820
= 12824 12774
= 12820 1
+ 52 12539
+ 8921 12541
= 12828 1
+ 1 12539
+ 5 12541
= 12831 8
refl 12830
law 12833
subst 12832 12539 12262 12548 12834
+ 1 12541
= 12828 12836
refl 12827
law 12838
subst 12837 52 1 8982 12839
subst 12829 12830 12791 12835 12840
spec 8989 12457 8990
subst 12826 12827 12791 12841 12842
refl 12823
law 12844
subst 12825 12818 12791 12843 12845
+ 1 12820
= 12821 12847
= 12783 1
+ 11034 12580
+ 11034 12582
= 12851 1
+ 51 12580
+ 51 12582
= 12854 372
refl 12853
law 12856
subst 12855 12580 12457 12609 12857
= 12851 12613
refl 12850
law 12860
subst 12859 11034 51 11049 12861
subst 12852 12853 12727 12858 12862
spec 11056 12457 11057
subst 12849 12850 12727 12863 12864
refl 12819
law 12866
subst 12848 12780 12727 12865 12867
subst 12822 12823 12792 12846 12868
spec 9088 12727 12636
subst 12790 12819 12792 12869 12870
subst 12790 12792 12734 12817 12871
refl 12787
law 12873
subst 12789 12781 12734 12872 12874
+ 1 12784
= 12785 12876
refl 12782
law 12878
subst 12877 12780 12727 12865 12879
subst 12786 12787 12735 12875 12880
* 12729 1
+ 55 9086
= 12882 12883
spec 9089 372 9090
spec 12884 12727 12885
subst 12732 12782 12735 12881 12886
subst 12732 12735 12269 12779 12887
* 193 1
s 12889
* 12726 12890
* 12729 12259
= 12892 12882
= 12259 1
+ 12457 51
+ 12461 51
= 12896 1
+ 51 12253
+ 1 12898
spec 10376 12253 10378
+ 12253 51
+ 1 12901
+ 522 51
+ 5 12903
= 12904 8
= 12324 12661
spec 15 12253 1478
spec 12906 51 12907
refl 12902
law 12909
subst 12905 12901 12898 12908 12910
spec 12497 51 12498
subst 12897 12902 12899 12911 12912
subst 12897 12899 12727 12900 12913
s 12457
= 1 12896
+ 12457 0
s 12917
+ 12461 0
s 12919
= 12920 193
add0 12457
law 12922
refl 12918
law 12924
subst 12921 12917 12457 12923 12925
addS 12457 0
law 12927
subst 12897 12918 12915 12926 12928
refl 12895
law 12930
subst 12916 12895 12915 12929 12931
= 12259 193
= 12258 1
* 372 1
* 9085 5
= 12936 1
+ 55 12253
+ 244 522
= 12939 12661
refl 12938
law 12941
subst 12940 55 1 9471 12942
spec 9088 1 12636
subst 12937 12938 12457 12943 12944
= 12258 64
refl 12889
law 12947
subst 12946 193 372 11521 12948
subst 12934 12935 12457 12945 12949
refl 12890
law 12951
subst 12933 12889 12457 12950 12952
subst 12894 12915 12895 12932 12953
subst 12894 12895 12727 12914 12954
refl 12891
law 12956
subst 12893 12890 12727 12955 12957
* 1 12259
= 12260 12959
s 193
= 5811 1
+ 372 51
+ 9085 51
= 12964 1
+ 51 11502
+ 51 11473
= 12967 372
refl 12966
law 12969
subst 12968 11502 372 11504 12970
spec 10908 51 11498
subst 12965 12966 12726 12971 12972
s 372
= 1 12964
+ 372 0
s 12976
+ 9085 0
s 12978
= 12979 193
add0 372
law 12981
refl 12977
law 12983
subst 12980 12976 372 12982 12984
addS 372 0
law 12986
subst 12965 12977 12974 12985 12987
refl 12963
law 12989
subst 12975 12963 12974 12988 12990
= 5811 193
refl 12961
law 12993
subst 12992 193 372 11521 12994
subst 12962 12974 12963 12991 12995
subst 12962 12963 12726 12973 12996
* 12961 12890
refl 12998
law 12999
subst 12960 12961 12726 12997 13000
subst 12261 12891 12728 12958 13001
subst 12261 12728 12269 12888 13002
subst 12261 12269 12272 12725 13003
subst 12256 193 5 12257 13004
mp 12249 12250 13005
intro 13006
mp 12246 1478 13007
intro 13008
gen 13009
mp 196 12239 13010
intro 13011
dne 13012
intro 13013
gen 13014
mp 530 12237 13015
intro 13016
spec 198 1 1478
mp 376 2874 1478
mp 2870 13019 2884
intro 13020
mp 192 13018 13021
intro 13022
gen 13023
mp 521 13017 13024
intro 13025
imp 508 89
all 13027
= 7521 17
imp 13029 89
all 13030
imp 13031 89
imp 13032 89
imp 788 13033
imp 13034 89
imp 13035 89
all 13036
imp 13037 89
* 193 5
spec 498 13039 1478
spec 13038 17 13040
imp 796 89
all 13042
imp 13043 89
spec 13042 1 1478
imp 7528 796
* 559 1
+ 13047 5
= 13048 259
imp 13049 89
all 13050
imp 13051 89
imp 13052 89
imp 5279 13053
imp 13054 89
imp 13055 5288
all 13056
= 501 696
imp 13058 89
all 13059
imp 13060 89
imp 13061 89
imp 269 13062
imp 13063 89
= 696 271
imp 13065 89
all 13066
imp 13067 89
imp 13068 89
imp 269 13069
imp 13070 89
imp 13064 13071
all 13072
all 13073
spec 512 112 1478
spec 13074 17 13075
spec 13057 5 13076
spec 13046 1 13077
mp 508 13078 1478
mp 278 13045 13079
intro 13080
mp 13044 1478 13081
intro 13082
gen 13083
mp 13028 13041 13084
intro 13085
dne 13086
gen 13087
gen 13088
gen 13089
mp 519 13026 13090
intro 13091
mp 507 1478 7667
intro 13093
dne 13094
mp 269 1478 13095
mp 505 1478 1478
intro 13097
intro 13098
mp 507 1478 13099
intro 13100
dne 13101
spec 642 1 1478
= 337 1
= 1 7680
subst 13105 501 127 1478 7691
subst 13104 501 271 7692 13106
mp 272 13103 13107
intro 13108
mp 644 1478 13109
intro 13110
gen 13111
mp 504 13102 13112
intro 13113
dne 13114
mp 275 13096 13115
intro 13116
intro 13117
gen 13118
gen 13119
gen 13120
gen 13121
mp 513 13092 13122
intro 13123
= 487 168
imp 13125 89
all 13126
imp 13127 89
imp 13128 89
imp 485 13129
imp 13130 89
imp 13131 89
all 13132
imp 13133 89
imp 497 13134
all 13135
= 7 168
imp 13137 89
all 13138
imp 13139 89
+ 12240 5
= 13141 0
imp 13142 89
all 13143
imp 13144 89
imp 13145 89
imp 13140 13146
imp 13147 89
imp 13148 89
all 13149
imp 13150 89
ind 497
+ 58 0
= 13153 0
imp 13154 89
all 13155
imp 13156 89
imp 13157 89
imp 430 13158
imp 13159 89
spec 13149 0 1478
mp 430 1478 11439
* 193 0
+ 13163 0
= 13164 0
spec 13155 0 1478
* 6 0
+ 13167 0
= 13168 1
mul0 193
law 13170
add0 13163
law 13172
subst 13169 13163 0 13171 13173
mp 13165 13166 13174
intro 13175
mp 13157 13162 13176
intro 13177
mp 13160 13161 13178
intro 13179
mp 13151 13152 13180
+ 743 5
= 13182 303
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 10535 13187
imp 13188 89
imp 13189 89
all 13190
imp 13191 89
mp 491 1478 1478
intro 13193
intro 13194
mp 493 1478 13195
intro 13196
dne 13197
+ 7729 5
= 13199 305
imp 13200 89
all 13201
imp 13202 89
imp 13203 89
imp 10622 13204
imp 13205 89
imp 13206 89
all 13207
imp 13208 89
= 6 303
imp 13210 89
= 5503 305
imp 13212 89
all 13213
imp 13214 89
+ 743 168
= 13216 303
imp 13217 89
all 13218
imp 13219 89
imp 13220 89
imp 13215 13221
imp 13222 89
spec 13207 6 1478
imp 11472 89
= 5508 5
imp 13226 89
all 13227
imp 13228 89
imp 13225 13229
imp 1732 13230
spec 210 6 1478
spec 13231 303 13232
mp 6846 13233 1478
mp 13211 13234 1478
mp 13215 1478 13235
+ 486 6
= 13237 168
spec 13218 1 1478
+ 306 168
= 13240 1
s 487
s 7713
= 13243 193
refl 13242
law 13245
subst 13244 487 17 1478 13246
addS 486 5
law 13248
subst 13241 13242 168 13247 13249
mp 13238 13239 13250
intro 13251
mp 13220 13236 13252
intro 13253
mp 13223 13224 13254
intro 13255
mp 13209 1478 13256
intro 13257
+ 743 0
= 13259 303
imp 13260 89
all 13261
imp 13262 89
imp 13263 89
imp 8446 13264
imp 13265 89
spec 13207 0 1478
spec 430 112 1478
mp 8446 1478 13268
* 303 193
+ 13270 0
= 13271 168
spec 13261 193 1478
+ 8156 0
= 13274 1
+ 486 303
= 7997 1
+ 64 1
+ 64 168
= 13278 13279
= 1 305
subst 2474 6 303 1478 2476
refl 303
law 13283
subst 13281 303 6 13282 13284
+ 58 6
refl 13286
law 13287
subst 13280 6 303 13285 13288
subst 13277 13237 168 13250 13289
mulS 303 1
law 13291
add0 13270
law 13293
subst 13275 13270 13276 13292 13294
subst 13275 13276 168 13290 13295
mp 13272 13273 13296
intro 13297
mp 13263 13269 13298
intro 13299
mp 13266 13267 13300
intro 13301
mp 13209 1478 13302
intro 13303
mp 13211 13258 13304
intro 13305
dne 13306
mp 13209 1478 13307
intro 13308
gen 13309
mp 490 13198 13310
intro 13311
dne 13312
intro 13313
mp 493 1478 7887
intro 13315
dne 13316
mp 485 13314 13317
mp 13192 1478 13318
intro 13319
gen 13320
mp 496 1478 13321
intro 13322
dne 13323
intro 13324
gen 13325
mp 13136 13181 13326
gen 13327
mp 499 13124 13328
intro 13329
= 8 303
imp 13331 89
all 13332
imp 13333 89
imp 13334 467
imp 376 13335
all 13336
imp 13337 471
imp 13338 89
imp 13339 89
imp 376 13340
imp 13341 89
imp 13342 89
all 13343
imp 13344 89
imp 479 13345
all 13346
= 8 0
imp 13348 89
all 13349
imp 13350 89
imp 13351 467
imp 376 13352
all 13353
imp 13354 200
imp 13355 89
imp 13356 89
imp 376 13357
imp 13358 89
imp 13359 89
all 13360
imp 13361 89
ind 479
= 59 168
imp 13364 89
all 13365
imp 13366 89
imp 13351 13367
imp 376 13368
all 13369
imp 102 89
imp 13370 13371
imp 13372 89
imp 13373 89
imp 430 13374
imp 13375 89
spec 13360 193 1478
= 372 0
imp 13378 89
all 13379
imp 13380 89
spec 181 0 1478
spec 2462 1 2463
spec 2461 0 13383
mp 376 13384 1478
mp 13351 13385 1478
mp 13381 13382 13386
intro 13387
dne 13388
intro 13389
intro 13390
gen 13391
mp 13370 1478 13392
mp 102 13393 7503
intro 13394
mp 13373 13162 13395
intro 13396
mp 13376 13377 13397
intro 13398
mp 13362 13363 13399
= 8 305
imp 13401 89
all 13402
imp 13403 89
imp 13404 467
imp 376 13405
all 13406
imp 13407 1714
imp 13408 89
imp 13409 89
imp 376 13410
imp 13411 89
imp 13412 89
all 13413
imp 13414 89
* 5 168
= 372 13416
imp 13417 89
all 13418
imp 13419 89
* 17 303
= 59 13421
imp 13422 89
all 13423
imp 13424 89
imp 13334 13425
imp 376 13426
all 13427
= 113 13416
imp 13429 89
all 13430
imp 13431 89
imp 13432 89
imp 13428 13433
imp 13434 89
imp 13435 89
imp 13420 13436
imp 13437 89
spec 13413 12703 1478
= 372 168
imp 13440 89
all 13441
imp 13442 89
spec 441 6 3012
mp 376 13444 1478
spec 430 5 1478
mp 13443 13445 13446
mp 13420 1478 13447
imp 2474 89
= 70 112
imp 13450 89
all 13451
imp 13452 89
= 70 148
imp 13454 89
all 13455
imp 13456 89
imp 13453 13457
spec 455 1 1478
spec 454 5 13459
spec 13458 168 13460
imp 546 594
imp 376 13462
spec 13463 1 1478
mp 376 13464 1478
spec 457 17 10742
spec 209 168 10740
mp 13334 13467 1478
mp 13449 13468 1478
mp 485 13466 13469
mp 463 13465 13470
mp 467 13461 13471
mp 13425 1478 13472
intro 13473
= 64 13416
spec 13423 5 1478
= 5145 13421
subst 2881 1 168 1478 2883
* 1 303
= 486 13479
spec 66 168 1478
spec 13480 5 13481
subst 13477 168 1 13478 13482
mp 13475 13476 13483
intro 13484
mp 13425 1478 13485
intro 13486
mp 13449 13474 13487
intro 13488
dne 13489
intro 13490
intro 13491
gen 13492
mp 13428 1478 13493
= 8 13416
imp 13495 89
all 13496
imp 13497 89
spec 6639 1 6640
spec 8395 12703 13499
mp 121 13500 1478
spec 382 1 1478
spec 381 6 13502
mp 13443 13503 13446
mp 13498 13501 13504
mp 13432 13494 13505
intro 13506
mp 13435 13448 13507
intro 13508
mp 13438 13439 13509
intro 13510
intro 13511
mp 121 1478 1478
intro 13513
intro 13514
mp 472 1478 13515
intro 13516
dne 13517
mp 121 13512 13518
intro 13519
mp 470 1478 1478
intro 13521
intro 13522
mp 472 1478 13523
intro 13524
dne 13525
mp 470 13520 13526
intro 13527
mp 473 1478 1478
intro 13529
intro 13530
mp 475 1478 13531
intro 13532
dne 13533
mp 473 13528 13534
intro 13535
mp 475 1478 6807
intro 13537
dne 13538
mp 376 13536 13539
intro 13540
mp 476 13541 1478
mp 13415 1478 13542
intro 13543
gen 13544
mp 478 1478 13545
intro 13546
dne 13547
intro 13548
gen 13549
mp 13347 13400 13550
gen 13551
mp 481 13330 13552
intro 13553
+ 3887 1
= 13555 11473
imp 13556 89
all 13557
imp 13558 89
= 3942 18
imp 13560 89
all 13561
imp 13562 89
imp 13563 8393
all 13564
spec 166 5 1478
spec 13565 1 13566
spec 164 51 13567
= 169 11473
imp 13569 89
all 13570
imp 13571 89
= 13555 168
imp 13573 89
all 13574
imp 13575 89
+ 3892 1
= 13577 303
imp 13578 89
all 13579
imp 13580 89
= 13577 5
imp 13582 89
all 13583
imp 13584 89
imp 1732 13585
imp 13581 13586
+ 3929 1
= 13588 17
imp 13589 89
all 13590
imp 13591 89
= 13588 5
imp 13593 89
all 13594
imp 13595 89
imp 108 13596
imp 13592 13597
all 13598
spec 125 11473 1478
spec 13599 6 13600
spec 13587 11502 13601
= 11473 6
imp 11476 13585
spec 110 11473 1478
spec 13604 6 13605
subst 2474 6 9085 11491 2476
subst 11476 9085 6 13607 11474
mp 13603 13606 13608
mp 13576 13602 13609
= 7 11473
imp 13611 89
all 13612
imp 13613 89
= 304 168
imp 13615 89
all 13616
imp 13617 89
imp 186 1732
imp 13618 13619
spec 4738 193 4739
spec 13620 11502 13621
mp 173 13622 1478
= 193 11502
imp 11501 186
spec 110 193 1478
spec 13625 11502 13626
subst 11505 11502 372 11504 11519
subst 11501 372 11502 13628 11521
mp 13624 13627 13629
mp 13614 13623 13630
mp 13572 13610 13631
mp 13559 13568 13632
intro 13633
gen 13634
gen 13635
mp 459 13554 13636
intro 13637
= 3048 531
imp 13639 89
all 13640
imp 13641 89
* 112 64
= 13643 69
spec 13640 64 1478
* 127 9564
= 13646 1
* 444 5
* 3137 17
= 13649 5145
refl 13648
law 13651
subst 13650 444 17 1478 13652
= 1 13649
spec 3803 5 3810
subst 13654 13648 13643 13655 13652
subst 13647 13648 69 13653 13656
mp 13644 13645 13657
intro 13658
mp 13642 1478 13659
intro 13660
gen 13661
mp 447 1478 13662
intro 13663
dne 13664
intro 13665
gen 13666
gen 13667
gen 13668
mp 456 13638 13669
intro 13670
+ 11034 1
= 13672 69
imp 13673 89
all 13674
imp 13675 89
= 372 11034
imp 13677 89
all 13678
imp 13679 89
= 13672 5
imp 13681 89
all 13682
imp 13683 89
imp 13684 376
imp 13680 13685
spec 2462 11034 2463
spec 13686 59 13687
= 51 11034
= 51 1
imp 13690 376
spec 110 51 1478
spec 13691 11034 13692
= 1 11034
refl 11034
law 13695
subst 13694 11034 51 11049 13696
mp 13689 13693 13697
mp 13680 13688 13698
= 13672 148
imp 13700 89
all 13701
imp 13702 89
imp 376 13703
imp 671 13704
= 8457 3137
imp 13706 89
all 13707
imp 13708 89
imp 108 13709
imp 542 13710
all 13711
spec 8472 5 8473
spec 13712 51 13713
spec 13705 1 13714
mp 435 13715 1478
mp 376 13716 1478
mp 13676 13699 13717
intro 13718
intro 13719
gen 13720
gen 13721
mp 443 13671 13722
intro 13723
imp 97 430
spec 175 0 1478
spec 13725 1 13726
mp 97 13727 10517
gen 13728
mp 431 13724 13729
intro 13730
= 51 251
imp 13732 89
all 13733
imp 13734 89
imp 13735 89
imp 249 13736
imp 13737 89
= 51 271
imp 13739 89
all 13740
imp 13741 89
imp 13742 89
imp 269 13743
imp 13744 89
s 3786
+ 13746 1
= 13747 285
imp 13748 89
all 13749
imp 13750 89
+ 290 3786
= 51 13752
imp 13753 89
all 13754
imp 13755 89
imp 13756 89
imp 13751 13757
imp 13758 89
imp 13745 13759
imp 395 13760
all 13761
all 13762
imp 13738 89
imp 13763 13764
imp 13765 89
imp 13766 89
imp 13738 13767
imp 13768 89
imp 13769 89
all 13770
imp 13771 89
spec 423 51 1478
s 11034
= 224 13774
imp 13775 89
all 13776
imp 13777 89
* 1 13774
+ 13779 51
= 51 13780
imp 13781 89
all 13782
imp 13783 89
imp 13784 89
imp 13778 13785
imp 13786 89
* 168 51
s 13788
= 7 13789
imp 13790 89
all 13791
imp 13792 89
* 1 13789
+ 13794 5
= 51 13795
imp 13796 89
all 13797
imp 13798 89
imp 13799 89
imp 13793 13800
imp 13801 89
s 9540
+ 13803 1
* 283 51
s 13805
= 13804 13806
imp 13807 89
all 13808
imp 13809 89
* 1 13806
+ 13811 9540
= 51 13812
imp 13813 89
all 13814
imp 13815 89
imp 13816 89
imp 13810 13817
imp 13818 89
imp 13802 13819
imp 395 13820
all 13821
all 13822
imp 13787 89
imp 13823 13824
imp 13825 89
imp 13826 89
imp 13787 13827
imp 13828 89
spec 13770 51 1478
+ 223 0
= 13831 13774
spec 13776 0 1478
= 13831 1
+ 51 51
= 1 13774
= 13774 1
= 1 13835
= 13835 1
+ 51 0
s 13840
= 13841 193
add0 51
law 13843
refl 13841
law 13845
subst 13842 13840 51 13844 13846
addS 51 0
law 13848
subst 13839 13841 223 13847 13849
refl 13835
law 13851
subst 13838 13835 223 13850 13852
= 13774 193
refl 13774
law 13855
subst 13854 11034 51 11049 13856
subst 13837 223 13835 13853 13857
subst 13836 13774 13835 13858 13856
+ 13835 0
add0 13835
law 13861
= 13831 11507
refl 13831
law 13864
subst 13863 223 13835 13853 13865
subst 13834 13860 13835 13862 13866
subst 13834 13835 13774 13859 13867
mp 13832 13833 13868
intro 13869
mp 13778 1478 13870
* 0 13774
+ 13872 51
= 51 13873
spec 13782 0 1478
= 1 13873
= 13873 1
+ 0 51
spec 3 51 1478
= 13873 11502
= 13872 1
* 0 13835
spec 49 13835 1478
= 13872 48
refl 13872
law 13885
subst 13884 13774 13835 13858 13886
subst 13881 13882 0 13883 13887
refl 13873
law 13889
subst 13880 13872 0 13888 13890
subst 13877 13878 51 13879 13891
subst 13876 13873 51 13892 13890
mp 13874 13875 13893
intro 13894
mp 13784 13871 13895
intro 13896
mp 13787 1478 13897
mp 13823 1478 6902
mp 13787 13899 13897
intro 13900
mp 13826 13898 13901
intro 13902
mp 13829 13830 13903
intro 13904
mp 13772 13773 13905
intro 13906
gen 13907
mp 426 13731 13908
intro 13909
+ 148 1
= 13911 17
imp 13912 89
all 13913
imp 13914 89
= 113 148
imp 13916 89
all 13917
imp 13918 89
= 128 146
imp 13920 89
all 13921
imp 13922 89
= 147 5
imp 13924 89
all 13925
imp 13926 89
imp 13927 807
imp 13923 13928
spec 6639 70 6640
spec 13929 5 13930
= 128 3137
imp 13932 89
all 13933
imp 13934 89
imp 376 13935
spec 382 17 1478
spec 13936 1 13937
imp 2871 376
imp 97 13939
spec 210 0 1478
spec 13940 1 13941
mp 97 13942 10517
refl 0
law 13944
subst 191 0 1 1478 13945
mp 191 1478 13946
intro 13947
mp 2871 13943 13948
mp 376 13938 13949
mp 13919 13931 13950
= 148 1
imp 13952 13927
spec 110 70 1478
spec 13953 5 13954
mp 384 13955 1478
mp 13915 13951 13956
intro 13957
* 17 0
mul0 17
law 13960
= 148 444
refl 70
law 13963
subst 13962 1 0 1478 13964
subst 13952 13959 0 13961 13965
= 1 148
subst 13967 70 5 1478 13964
subst 4241 70 0 13966 13968
mp 1506 1478 13969
intro 13970
mp 192 13958 13971
mp 117 1478 13972
intro 13973
gen 13974
mp 386 1478 13975
intro 13976
dne 13977
intro 13978
intro 13979
gen 13980
gen 13981
mp 391 13910 13982
intro 13983
+ 8924 1
= 13985 69
imp 13986 89
all 13987
imp 13988 89
= 25 8924
imp 13990 89
all 13991
imp 13992 89
= 113 9745
imp 13994 89
all 13995
imp 13996 89
+ 9745 1
= 13998 5
imp 13999 89
all 14000
imp 14001 89
imp 14002 121
imp 13997 14003
spec 8396 8921 8397
spec 14004 59 14005
= 5 8921
imp 4241 121
spec 110 5 1478
spec 14008 8921 14009
= 1 8924
refl 8921
law 14012
subst 14011 8921 5 3593 14013
mp 14007 14010 14014
mp 13993 14006 14015
= 13998 148
imp 14017 89
all 14018
imp 14019 89
imp 376 14020
imp 10557 14021
= 147 3137
imp 14023 89
all 14024
imp 14025 89
imp 108 14026
imp 8438 14027
all 14028
= 1276 112
imp 14030 89
all 14031
imp 14032 89
* 337 17
+ 14034 1
= 14035 148
imp 14036 89
all 14037
imp 14038 89
imp 108 14039
imp 14033 14040
all 14041
all 14042
spec 157 5 1478
spec 14043 5 14044
spec 14029 51 14045
spec 14022 1 14046
mp 6838 14047 6840
mp 376 14048 1478
mp 13989 14016 14049
intro 14050
gen 14051
gen 14052
mp 383 13984 14053
intro 14054
mp 362 1478 1478
intro 14056
intro 14057
mp 364 1478 14058
intro 14059
dne 14060
mp 359 1478 1478
intro 14062
intro 14063
mp 361 14061 14064
intro 14065
dne 14066
mp 228 14067 1478
mp 232 14068 1478
intro 14069
intro 14070
intro 14071
gen 14072
gen 14073
gen 14074
mp 371 14055 14075
intro 14076
imp 2881 89
spec 209 5 10740
imp 471 463
spec 206 5 1478
spec 14080 1 14081
mp 200 14082 1478
mp 204 14079 14083
spec 14008 1 14009
subst 2881 1 5 1478 2883
mp 104 14085 14086
mp 108 1478 14087
intro 14088
mp 14078 14084 14089
intro 14090
gen 14091
gen 14092
mp 222 14077 14093
intro 14094
spec 4738 1 4739
spec 1734 5 14096
spec 5792 1 5793
mp 108 14098 1478
mp 187 14099 1478
mp 186 14097 14100
mp 204 14101 1478
mp 6883 6884 14102
intro 14103
dne 14104
intro 14105
intro 14106
gen 14107
gen 14108
mp 215 14095 14109
intro 14110
mp 192 13018 1478
= 735 112
imp 14113 89
all 14114
imp 14115 89
spec 14114 1 1478
+ 305 5
= 14118 1
= 1 133
refl 135
law 14121
subst 14120 135 17 1478 14122
subst 4412 17 135 14123 4420
= 14118 128
+ 51 3888
+ 112 193
+ 127 6
= 1 14128
= 14128 1
+ 127 9085
= 14131 1
+ 51 3941
= 14133 372
spec 9315 1 9316
refl 3920
law 14136
subst 14134 113 3888 14135 14137
+ 127 372
+ 51 128
= 14139 14140
spec 9327 51 9328
spec 14141 1 14142
subst 14132 3920 14126 14138 14143
= 14128 128
refl 14127
law 14146
subst 14145 193 372 11521 14147
subst 14130 3919 14126 14144 14148
subst 14129 14127 14126 14149 14147
+ 3861 1
+ 3917 5
= 14152 1
+ 3917 1
= 14154 14140
spec 10909 112 10910
spec 14155 1 14156
subst 14153 3920 14126 14138 14157
= 14118 13
refl 304
law 14160
subst 14159 303 3861 9919 14161
subst 14119 14151 14126 14158 14162
subst 14119 14126 14127 14150 14163
subst 14125 193 5 12257 14164
subst 14119 135 17 14124 14165
mp 1725 14117 14166
intro 14167
mp 14116 1478 14168
intro 14169
gen 14170
mp 196 14112 14171
intro 14172
dne 14173
mp 1728 1478 14174
intro 14175
= 112 113
subst 14177 0 1 2884 3632
subst 5021 25 5 1478 14178
mp 37 1478 14179
intro 14180
dne 14181
mp 1728 1478 14182
intro 14183
mp 192 14176 14184
intro 14185
dne 14186
mp 1728 1478 14187
intro 14188
gen 14189
mp 107 1478 14190
intro 14191
dne 14192
intro 14193
intro 14194
gen 14195
gen 14196
mp 211 14111 14197
intro 14198
imp 186 89
= 8 168
imp 14201 89
all 14202
imp 14203 89
imp 14200 14204
all 14205
imp 206 14206
all 14207
imp 97 89
imp 14209 13351
all 14210
ind 206
mp 97 1478 10517
intro 14213
dne 14214
intro 14215
gen 14216
mp 14211 14212 14217
= 25 303
imp 14219 89
all 14220
imp 14221 89
spec 175 1 1478
spec 174 17 14223
imp 1714 546
spec 14225 1 1478
= 735 6
imp 14227 89
all 14228
imp 14229 89
imp 807 14230
spec 175 17 1478
spec 14231 1 14232
mp 121 14233 1478
subst 4735 193 5 12257 14234
mp 1728 1478 14235
intro 14236
mp 471 14226 14237
mp 463 14224 14238
subst 13404 193 5 12257 14239
mp 14222 1478 14240
intro 14241
gen 14242
mp 196 14112 14243
intro 14244
dne 14245
mp 14204 1478 14246
intro 14247
spec 97 6 1478
subst 13334 0 1 2884 14249
mp 14204 1478 14250
intro 14251
mp 192 14248 14252
intro 14253
dne 14254
intro 14255
gen 14256
intro 14257
gen 14258
mp 14208 14218 14259
mp 207 14199 14260
intro 14261
= 193 0
imp 14263 89
= 6 193
imp 14265 89
all 14266
imp 14267 89
imp 14264 14268
imp 198 14269
all 14270
= 0 0
imp 14272 89
= 0 193
imp 14274 89
all 14275
imp 14276 89
imp 14273 14277
ind 198
mp 14272 1478 13945
intro 14280
dne 14281
intro 14282
mp 14278 14279 14283
= 193 193
spec 14266 1 1478
refl 193
law 14287
mp 14285 14286 14288
intro 14289
intro 14290
intro 14291
gen 14292
mp 14271 14284 14293
mp 199 14262 14294
intro 14295
mp 186 14097 1478
spec 110 1 1478
spec 109 5 14298
subst 3002 5 1 1478 3010
mp 2881 14299 14300
mp 204 14297 14301
mp 6883 6884 14302
intro 14303
intro 14304
gen 14305
gen 14306
mp 190 14296 14307
intro 14308
nz 1
law 14310
+ 5 193
= 14312 11477
+ 1 6
= 14314 11507
= 6 0
imp 14315 14316
+ 1 168
= 14318 13
= 168 5
imp 14319 14320
all 14321
spec 46 193 1478
spec 14322 0 14323
spec 14317 5 14324
+ 17 6
= 14326 1
= 1 3625
refl 11477
law 14329
subst 14328 11477 5 11481 14330
subst 11457 5 11477 14331 1478
+ 17 9085
= 14333 1
+ 17 372
= 14335 11466
spec 9169 51 9170
spec 14336 1 14337
subst 14334 10375 11454 11464 14338
= 14326 25
refl 14312
law 14341
subst 14340 193 372 11521 14342
subst 14327 10374 11454 14339 14343
subst 14327 11454 7 11496 14344
subst 14327 7 11477 14332 14345
mp 14313 14325 14346
mp 14263 14311 14347
mp 89 1478 14348
intro 14349
gen 14350
mp 179 1478 14351
intro 14352
dne 14353
intro 14354
gen 14355
mp 182 14309 14356
intro 14357
spec 13616 1 1478
+ 303 5
= 14360 193
= 1 135
refl 25
law 14363
subst 14362 25 5 1478 14364
subst 3002 5 25 14365 3010
= 14360 1
+ 51 42
s 25
s 135
= 1 14370
= 14370 1
+ 42 51
+ 5 112
+ 14374 51
= 14375 1
+ 1 3859
spec 10376 17 10378
+ 1 3887
+ 5 3892
= 14380 8
refl 14379
law 14382
subst 14381 3887 3859 3891 14383
+ 14374 1
= 14385 9167
spec 22 17 8870
spec 14386 51 14387
subst 14376 14379 14377 14384 14388
subst 14376 14377 14368 14378 14389
s 42
= 1 14375
+ 42 0
s 14393
+ 14374 0
s 14395
= 14396 193
add0 42
law 14398
refl 14394
law 14400
subst 14397 14393 42 14399 14401
addS 42 0
law 14403
subst 14376 14394 14391 14402 14404
refl 14373
law 14406
subst 14392 14373 14391 14405 14407
= 14370 193
spec 3889 1 3890
refl 14369
law 14411
subst 14409 25 42 14410 14412
subst 14372 14391 14373 14408 14413
subst 14372 14373 14368 14390 14414
subst 14371 14369 14368 14415 14412
+ 3861 5
= 14417 1
+ 51 135
= 14419 372
refl 11466
law 14421
subst 14420 25 42 14410 14422
= 14151 3920
spec 10909 17 10910
spec 14424 1 14425
subst 14418 11466 14368 14423 14426
= 14360 13
refl 169
law 14429
subst 14428 168 3859 3907 14430
subst 14367 11465 14368 14427 14431
subst 14367 14368 14369 14416 14432
subst 14361 25 5 14366 14433
mp 170 14359 14434
intro 14435
mp 13618 1478 14436
intro 14437
gen 14438
mp 107 1478 14439
intro 14440
dne 14441
intro 14442
gen 14443
gen 14444
mp 176 14358 14445
intro 14446
spec 130 1 1478
+ 113 5
= 14449 18
= 3942 113
= 3941 112
imp 14451 14452
= 6350 8
= 6349 5
imp 14454 14455
all 14456
spec 40 113 1478
spec 14457 17 14458
spec 14453 5 14459
+ 3941 17
= 14461 1
+ 1 14374
+ 133 5
= 1 14464
= 14464 1
+ 3854 5
= 14467 1
+ 5 3888
spec 32 112 9185
+ 17 3941
= 14471 25
refl 9167
law 14473
subst 14472 113 3888 14135 14474
+ 3854 1
+ 17 128
= 14476 14477
spec 8827 112 8828
spec 14478 1 14479
subst 14468 9167 14469 14475 14480
subst 14468 14469 14463 14470 14481
= 14464 13
spec 9315 5 9316
refl 159
law 14485
subst 14483 135 14374 14484 14486
subst 14466 14385 14463 14482 14487
subst 14465 159 14463 14488 14486
+ 3888 5
+ 5 127
+ 14491 17
= 14492 1
+ 1 135
+ 5 133
= 14495 8
refl 14494
law 14497
subst 14496 135 14374 14484 14498
+ 14491 1
= 14500 3923
spec 22 112 8870
spec 14501 5 14502
subst 14493 14494 14463 14499 14503
= 14461 42
refl 14449
law 14506
subst 14505 113 3888 14135 14507
subst 14462 14490 14463 14504 14508
subst 14462 14463 159 14489 14509
subst 14462 159 18 1478 14510
mp 14450 14460 14511
mp 114 14448 14512
intro 14513
mp 132 1478 14514
intro 14515
gen 14516
mp 162 1478 14517
intro 14518
dne 14519
intro 14520
gen 14521
gen 14522
gen 14523
mp 167 14447 14524
intro 14525
+ 1159 1
= 14527 146
imp 14528 89
all 14529
imp 14530 89
+ 3704 1
= 14532 1159
imp 14533 89
all 14534
imp 14535 89
+ 9540 3048
+ 1159 14537
= 14538 146
spec 14534 14537 1478
+ 5314 64
+ 3704 14541
= 14542 1109
= 1 8714
refl 653
law 14545
subst 14544 653 127 1478 14546
subst 7682 127 653 14547 7684
* 8714 5
+ 5314 14549
+ 3704 14550
* 8714 1
= 14551 14552
= 1 3941
refl 113
law 14555
subst 14554 113 17 1478 14556
subst 4412 17 113 14557 4420
= 14551 1
+ 9540 948
+ 2988 14560
+ 64 14561
* 653 113
* 8714 3941
= 1 14564
= 14564 1
+ 5 337
* 14567 3888
+ 17 259
* 14569 14491
= 14570 1
+ 64 9540
+ 2988 948
+ 14572 14573
+ 9564 5314
+ 988 5222
+ 14575 14576
= 14577 1
+ 9540 14573
+ 64 14579
+ 5314 14576
+ 9564 14581
= 14582 9582
+ 5314 8797
+ 988 10894
= 14584 14585
spec 11928 2988 11929
spec 14586 948 14587
refl 14580
law 14589
subst 14583 14579 14561 14588 14590
+ 14575 1
+ 9564 10894
= 14592 14593
spec 9692 9540 9693
spec 14594 14573 14595
subst 14578 14580 14562 14591 14596
* 5 3888
* 337 3888
+ 14598 14599
* 17 14491
* 259 14491
+ 14601 14602
= 14603 1
+ 14572 14599
+ 14575 14602
= 14606 14592
= 14602 1
+ 3053 1159
+ 9392 3704
= 14610 1
+ 2988 1159
+ 988 3704
= 14613 8797
spec 9399 112 9400
refl 14612
law 14616
subst 14614 1159 948 14615 14617
+ 1 3704
= 14610 14619
refl 14609
law 14621
subst 14620 3053 2988 9401 14622
subst 14611 14612 14573 14618 14623
* 259 8
+ 9392 9398
= 14625 14626
* 696 8
* 696 5
+ 14629 12072
= 14628 14630
all 14631
spec 74 337 1478
spec 14632 1 14633
spec 14627 112 14634
subst 14608 14609 14573 14624 14635
refl 14605
law 14637
subst 14607 14599 14573 14636 14638
+ 1 14602
= 14603 14640
= 14601 1
+ 59 9540
+ 69 5314
= 14644 11765
refl 14643
law 14646
subst 14645 59 64 10954 14647
spec 8938 1 8939
spec 72 112 14649
subst 14642 14643 14572 14648 14650
refl 14600
law 14652
subst 14641 14598 14572 14651 14653
subst 14604 14605 14574 14639 14654
* 14569 1
+ 70 9398
= 14656 14657
* 135 1
+ 444 59
= 14659 14660
all 14661
spec 80 5 1478
spec 14662 337 14663
spec 14658 3888 14664
subst 14571 14600 14574 14655 14665
subst 14571 14574 14562 14597 14666
* 14567 113
* 14569 3941
= 14669 14656
refl 14668
law 14671
subst 14670 113 3888 14135 14672
* 1 3941
= 14564 14674
spec 9030 5 9031
refl 14563
law 14677
subst 14675 653 14567 14676 14678
subst 14566 14668 14568 14673 14679
subst 14566 14568 14562 14667 14680
subst 14565 14563 14562 14681 14678
+ 2988 9540
+ 64 14683
+ 948 14684
+ 988 5314
+ 9564 14686
+ 5222 14687
= 14688 1
+ 948 14683
+ 64 14690
+ 5222 14686
+ 9564 14692
= 14693 9582
= 14692 1
+ 948 9540
+ 2988 14696
+ 5222 5314
+ 988 14698
= 14699 8797
+ 5222 1
+ 1 5222
= 14701 14702
spec 15 948 1478
spec 14703 9540 14704
refl 14697
law 14706
subst 14700 14696 14560 14705 14707
+ 5222 8797
+ 988 14701
= 14709 14710
+ 5249 8
+ 5249 1
+ 5 14713
= 14712 14714
all 14715
spec 34 948 1478
spec 14716 2988 14717
spec 14711 9540 14718
subst 14695 14697 14561 14708 14719
refl 14691
law 14721
subst 14694 14690 14561 14720 14722
+ 5222 9582
+ 9564 14701
= 14724 14725
spec 14716 64 14717
spec 14726 14683 14727
subst 14689 14691 14562 14723 14728
* 653 1
+ 9540 14730
+ 948 14731
+ 5222 14550
= 14733 14701
= 14550 1
+ 64 2988
+ 9540 14736
+ 9564 988
+ 5314 14738
= 14739 1
+ 9540 2988
+ 64 14741
+ 5314 988
+ 9564 14743
= 14744 9582
spec 11766 2988 11767
refl 14742
law 14747
subst 14745 14741 14683 14746 14748
+ 5314 9582
= 14750 14593
spec 11928 64 11929
spec 14751 2988 14752
subst 14740 14742 14684 14749 14753
= 14550 10894
= 14549 1
* 14567 1
* 14569 5
= 14758 1
+ 59 3053
+ 69 9392
= 14761 1
+ 64 3053
+ 9564 9392
= 14764 9582
refl 14763
law 14766
subst 14765 3053 2988 9401 14767
= 14761 9405
refl 14760
law 14770
subst 14769 59 64 10954 14771
subst 14762 14763 14736 14768 14772
spec 14658 1 14664
subst 14759 14760 14736 14773 14774
= 14549 64
refl 14730
law 14777
subst 14776 653 14567 14676 14778
subst 14756 14757 14736 14775 14779
refl 14731
law 14781
subst 14755 14730 14736 14780 14782
subst 14735 14737 14684 14754 14783
refl 14732
law 14785
subst 14734 14731 14684 14784 14786
+ 1 14550
= 14551 14788
+ 1159 14731
refl 14790
law 14791
subst 14789 1159 948 14615 14792
subst 14559 14732 14685 14787 14793
subst 14559 14685 14562 14729 14794
subst 14559 14562 14563 14682 14795
subst 14553 113 17 14558 14796
subst 14543 653 127 14548 14797
mp 14539 14540 14798
intro 14799
mp 14536 1478 14800
intro 14801
gen 14802
mp 116 1478 14803
intro 14804
dne 14805
mp 14531 1478 14806
intro 14807
gen 14808
mp 131 1478 14809
intro 14810
dne 14811
intro 14812
intro 14813
gen 14814
gen 14815
gen 14816
gen 14817
mp 158 14526 14818
intro 14819
+ 3851 1
= 14821 133
imp 14822 89
all 14823
imp 14824 89
+ 1162 1
= 14826 3851
imp 14827 89
all 14828
imp 14829 89
+ 3851 8
= 14831 133
spec 14828 8 1478
+ 1162 18
= 14834 3888
+ 8714 1
= 14834 14836
= 14834 1
+ 5 3914
+ 1 14839
+ 653 113
+ 8714 3941
= 1 14842
= 14842 1
+ 14567 3888
+ 14569 14491
= 14846 1
+ 1 3914
+ 5 14848
spec 32 3914 9185
+ 337 3888
+ 5 14851
+ 259 14491
+ 17 14853
= 14854 25
= 14853 1
+ 1 3851
+ 5 1162
= 14858 8
spec 9030 112 9031
refl 14857
law 14861
subst 14859 3851 3914 14860 14862
+ 696 8
+ 5 1588
= 14864 14865
all 14866
spec 34 337 1478
spec 14867 1 14868
spec 3879 112 14869
subst 14856 14857 14848 14863 14870
refl 14852
law 14872
subst 14855 14851 14848 14871 14873
+ 14569 1
+ 17 1328
= 14875 14876
spec 8827 337 8828
spec 14877 3888 14878
subst 14847 14852 14849 14874 14879
subst 14847 14849 14840 14850 14880
+ 14567 113
+ 14569 3941
= 14883 14875
refl 14882
law 14885
subst 14884 113 3888 14135 14886
+ 1 3941
= 14842 14888
refl 14841
law 14890
subst 14889 653 14567 14676 14891
subst 14844 14882 14845 14887 14892
subst 14844 14845 14840 14881 14893
subst 14843 14841 14840 14894 14891
+ 3914 13
+ 127 259
+ 14897 8879
= 14898 1
+ 1 14567
+ 112 14900
+ 5 14569
+ 127 14902
= 14903 1
+ 112 14567
+ 1 14905
+ 127 14569
+ 5 14907
= 14908 8
+ 127 25
= 14910 14477
spec 9327 5 9328
spec 14911 337 14912
refl 14906
law 14914
subst 14909 14905 14839 14913 14915
spec 3924 14567 9335
subst 14904 14906 14840 14916 14917
+ 337 13
+ 112 14919
+ 259 8879
+ 127 14921
= 14922 128
= 14921 1
+ 1 653
+ 5 8714
= 14926 8
refl 14925
law 14928
subst 14927 653 14567 14676 14929
spec 3879 5 14869
subst 14924 14925 14900 14930 14931
refl 14920
law 14933
subst 14923 14919 14900 14932 14934
+ 14897 1
+ 127 1328
= 14936 14937
+ 653 1
= 14939 9324
all 14940
spec 23 112 1478
spec 14941 337 14942
spec 14938 13 14943
subst 14899 14920 14901 14935 14944
subst 14899 14901 14840 14918 14945
+ 3914 8
+ 14897 18
= 14948 14936
refl 14947
law 14950
subst 14949 8 13 9127 14951
+ 1 18
= 14834 14953
refl 14831
law 14955
subst 14954 3851 3914 14860 14956
subst 14838 14947 14896 14952 14957
subst 14838 14896 14840 14946 14958
subst 14838 14840 14841 14895 14959
subst 14837 113 17 14558 14960
subst 14835 653 127 14548 14961
mp 14832 14833 14962
intro 14963
mp 14830 1478 14964
intro 14965
gen 14966
mp 116 1478 14967
intro 14968
dne 14969
mp 14825 1478 14970
intro 14971
gen 14972
mp 131 1478 14973
intro 14974
dne 14975
intro 14976
intro 14977
gen 14978
gen 14979
gen 14980
gen 14981
mp 145 14820 14982
intro 14983
= 3922 17
spec 14031 8 1478
+ 337 18
= 14987 1
= 14987 13
= 1 6349
subst 14990 3941 112 1478 6471
refl 112
law 14992
subst 10700 112 3941 14991 14993
+ 1 14491
+ 6349 5
= 1 14996
= 14996 1
+ 6643 5
= 14999 1
+ 5 7715
spec 32 127 9185
+ 17 653
= 15003 25
spec 3868 1 3869
refl 3923
law 15006
subst 15004 128 7715 15005 15007
+ 6643 1
+ 17 1276
= 15009 15010
spec 8827 127 8828
spec 15011 1 15012
subst 15000 3923 15001 15008 15013
subst 15000 15001 14995 15002 15014
= 14996 13
spec 3868 5 3869
refl 3942
law 15018
subst 15016 3941 14491 15017 15019
subst 14998 14500 14995 15015 15020
subst 14997 3942 14995 15021 15019
+ 127 13
+ 337 8879
= 15024 1
+ 5 6349
= 15026 8
refl 14888
law 15028
subst 15027 3941 14491 15017 15029
spec 3880 1 3881
spec 9326 5 15031
subst 15025 14888 14995 15030 15032
= 14987 1276
refl 3922
law 15035
subst 15034 8 13 9127 15036
subst 14988 15023 14995 15033 15037
subst 14988 14995 3942 15022 15038
subst 14989 3941 112 14994 15039
subst 14988 113 17 14558 15040
mp 14985 14986 15041
intro 15042
mp 14033 1478 15043
intro 15044
gen 15045
mp 116 1478 15046
intro 15047
dne 15048
mp 8393 1478 15049
intro 15050
gen 15051
mp 116 1478 15052
intro 15053
dne 15054
intro 15055
intro 15056
gen 15057
gen 15058
gen 15059
mp 126 14984 15060
intro 15061
= 11477 1
spec 106 0 1478
= 3625 1
subst 15065 5 1 1478 11481
mp 15063 15064 15066
intro 15067
intro 15068
gen 15069
gen 15070
mp 111 15062 15071
intro 15072
= 11502 193
spec 100 51 1478
= 1 6
subst 15076 193 372 11521 14288
subst 11506 372 193 15077 11504
mp 15074 15075 15078
intro 15079
gen 15080
mp 103 15073 15081
intro 15082
spec 95 1 1478
spec 3 1 1478
mp 3 15084 15085
intro 15086
gen 15087
mp 98 15083 15088
intro 15089
= 11507 1
spec 90 0 1478
mp 15091 15092 11511
intro 15093
gen 15094
mp 93 15090 15095
intro 15096
* 69 193
* 5 193
* 17 15099
= 15098 15100
imp 84 15101
all 15102
* 59 0
* 1 0
* 5 15105
= 15104 15106
ind 84
* 69 0
= 15109 1
* 5 0
= 13959 70
= 1 15111
mul0 1
law 15114
refl 15105
law 15116
subst 15113 15105 0 15115 15117
refl 15111
law 15119
subst 15112 0 15105 15118 15120
= 1 13959
mul0 5
law 15123
subst 15122 15111 0 15124 15120
subst 2870 15111 15106 15121 15125
mul0 59
law 15127
subst 15110 0 15106 15126 15128
mp 15107 15108 15129
* 531 6
= 15131 1
+ 82 69
* 531 5
+ 15134 531
= 15135 1
+ 83 69
+ 12179 531
= 15138 1
+ 59 5
* 17 15140
+ 69 17
* 112 15142
= 15143 444
* 17 6
= 1 15145
mulS 5 1
law 15147
refl 15099
law 15149
subst 15146 15099 15140 15148 15150
refl 15141
law 15152
subst 15144 15140 15099 15151 15153
= 1 15143
+ 69 1
* 112 15156
+ 12179 444
= 15157 15158
spec 9758 59 9759
spec 15159 5 15160
subst 15155 15141 15137 15161 15153
subst 15139 15141 15100 15154 15162
= 15135 11259
refl 15133
law 15165
subst 15164 82 83 1478 15166
subst 15136 15137 15100 15163 15167
mulS 69 1
law 15169
subst 15132 15133 15100 15168 15170
intro 15171
gen 15172
mp 15103 15130 15173
gen 15174
gen 15175
mp 87 15097 15176
intro 15177
+ 112 17
* 15179 5
= 15180 1
* 1 18
* 5 15179
= 15183 1
+ 5145 64
+ 9540 9564
= 15186 1
+ 70 64
+ 148 9564
= 15189 13911
spec 66 1 1478
spec 65 5 15191
refl 15188
law 15193
subst 15190 64 59 15192 15194
+ 1 9564
= 15186 15196
spec 65 17 15191
refl 15185
law 15199
subst 15197 5145 70 15198 15200
subst 15187 15188 77 15195 15201
* 5 113
+ 9540 59
= 15203 15204
spec 73 17 8974
spec 15205 5 15206
subst 15184 15185 77 15202 15207
* 15179 1
* 1 15179
= 15209 15210
spec 66 18 1478
spec 15211 1 15212
subst 15181 15182 77 15208 15213
gen 15214
gen 15215
gen 15216
mp 81 15178 15217
intro 15218
* 17 14312
* 17 193
+ 69 15221
= 15220 15222
imp 72 15223
all 15224
* 5 11507
+ 59 15111
= 15226 15227
ind 72
* 17 11477
= 15230 1
= 69 1
+ 59 0
+ 69 0
= 15234 15156
refl 15233
law 15236
subst 15235 0 15111 15125 15237
= 1 15234
add0 59
law 15240
subst 15239 15233 59 15241 15237
subst 15232 15233 15227 15238 15242
= 15230 70
refl 15226
law 15245
subst 15244 11507 1 11511 15246
subst 15231 59 15227 15243 15247
mp 15228 15229 15248
* 112 14326
= 15250 1
* 17 9
s 18
* 112 15253
= 15254 1
+ 68 17
* 112 18
+ 15257 112
= 15258 1
+ 71 17
+ 531 148
+ 15261 112
= 15262 1
+ 70 17
+ 69 15264
+ 148 112
+ 531 15266
+ 531 1
= 15267 15268
* 112 6
= 1 15270
mulS 17 1
law 15272
refl 15221
law 15274
subst 15271 15221 15264 15273 15275
refl 15265
law 15277
subst 15269 15264 15221 15276 15278
+ 15261 1
+ 531 13911
= 15280 15281
+ 3500 5
+ 15283 1
+ 3500 8
= 15284 15285
all 15286
spec 23 69 1478
spec 15287 70 15288
spec 15282 17 15289
subst 15263 15265 15222 15279 15290
= 15258 3888
refl 15256
law 15293
subst 15292 68 71 1478 15294
subst 15259 15260 15222 15291 15295
mulS 17 8
law 15297
subst 15255 15256 15222 15296 15298
= 15250 444
addS 5 1
law 15301
refl 15220
law 15303
subst 15300 14312 9 15302 15304
subst 15251 15252 15222 15299 15305
intro 15306
gen 15307
mp 15225 15249 15308
gen 15309
gen 15310
mp 75 15219 15311
intro 15312
= 15099 13039
imp 65 15314
all 15315
= 15105 48
ind 65
= 15111 1
* 0 5
= 1 15320
spec 49 1 1478
refl 48
law 15323
subst 15321 48 0 15322 15324
subst 15319 0 48 15325 15115
mp 15317 15318 15326
= 15145 1
= 15142 1
+ 64 5
* 6 17
= 1 15331
spec 62 1 1478
spec 61 5 15333
refl 13039
law 15335
subst 15332 13039 15330 15334 15336
= 15142 42
refl 15140
law 15339
subst 15338 59 64 1478 15340
subst 15329 15330 13039 15337 15341
subst 15328 15140 13039 15342 15148
intro 15343
gen 15344
mp 15316 15327 15345
gen 15346
mp 67 15313 15347
intro 15348
* 6 193
+ 15099 193
= 15350 15351
imp 61 15352
all 15353
+ 15105 0
= 13163 15355
ind 61
= 13167 1
+ 15111 0
= 1 15359
add0 15105
law 15361
refl 15355
law 15363
subst 15360 15355 15105 15362 15364
subst 2870 15105 15355 15365 15118
subst 15358 0 15355 15366 13171
mp 15356 15357 15367
* 168 6
= 15369 1
+ 11730 168
= 15371 1
+ 60 6
+ 69 5
+ 15374 168
= 15375 1
+ 60 5
s 15377
+ 15374 17
s 15379
= 15380 1
+ 15140 1
s 15382
+ 15142 5
s 15384
= 15385 1
+ 15140 193
+ 15142 6
= 15388 14314
refl 15387
law 15390
subst 15389 15140 15099 15151 15391
= 1 15388
addS 15140 1
law 15394
subst 15393 15387 15383 15395 15391
subst 15386 15387 15351 15392 15396
= 15380 193
+ 15374 1
+ 15156 5
= 15399 15400
+ 623 1
+ 15268 5
= 15402 15403
all 15404
spec 29 59 1478
spec 15405 1 15406
spec 15401 5 15407
refl 15378
law 15409
subst 15398 15377 15382 15408 15410
subst 15381 15383 15351 15397 15411
addS 60 5
law 15413
subst 15376 15378 15351 15412 15414
= 15371 14318
subst 15416 58 60 1478 13288
subst 15372 15373 15351 15415 15417
mulS 6 1
law 15419
subst 15370 13286 15351 15418 15420
intro 15421
gen 15422
mp 15354 15368 15423
gen 15424
mp 63 15349 15425
intro 15426
* 51 193
= 15428 193
imp 56 15429
all 15430
* 51 0
= 15432 0
ind 56
mul0 51
law 15435
mp 15433 15434 15436
* 51 6
= 15438 1
+ 55 51
+ 244 51
= 15441 1
+ 55 0
s 15443
+ 244 0
s 15445
= 15446 1
s 55
= 245 193
refl 15448
law 15450
subst 15449 55 1 1478 15451
= 15446 193
add0 55
law 15454
refl 15444
law 15456
subst 15453 15443 55 15455 15457
subst 15447 15448 193 15452 15458
addS 55 0
law 15460
subst 15442 15444 193 15459 15461
mulS 51 1
law 15463
subst 15439 15440 193 15462 15464
intro 15465
gen 15466
mp 15431 15437 15467
mp 57 15427 15468
intro 15469
= 8921 1
+ 15105 1
+ 15111 5
= 15473 1
= 15473 13
refl 15472
law 15476
subst 15475 15105 0 15115 15477
subst 15474 2 1 15085 15478
mulS 1 0
law 15480
subst 15471 15472 1 15479 15481
gen 15482
mp 54 15470 15483
intro 15484
* 0 193
= 15486 0
imp 49 15487
all 15488
* 0 0
= 15490 0
ind 49
mul0 0
law 15493
mp 15491 15492 15494
* 0 6
= 15496 1
+ 48 0
+ 15320 0
= 15499 1
add0 48
law 15501
subst 15500 48 0 1478 15502
mulS 0 1
law 15504
subst 15497 15498 0 15503 15505
intro 15506
gen 15507
mp 15489 15495 15508
mp 50 15485 15509
intro 15510
= 113 25
imp 15512 4408
= 128 8
= 127 5
imp 15514 15515
all 15516
spec 40 17 1478
spec 15517 5 15518
spec 15513 1 15519
= 135 1
= 14374 1
spec 14 5 11503
subst 15522 13 8 15523 1478
subst 15521 42 8 15524 14410
mp 36 15520 15525
intro 15526
gen 15527
gen 15528
gen 15529
mp 47 15511 15530
intro 15531
+ 17 193
= 15533 14312
imp 15534 37
imp 38 15535
all 15536
= 11477 11507
imp 15538 104
ind 38
subst 15065 11507 1 11511 1478
subst 4241 11477 1 15541 14331
intro 15542
mp 15539 15540 15543
= 14369 9
inj 25 8
law 15546
+ 112 6
= 15548 1
subst 15549 14312 9 15302 1478
= 1 15548
addS 17 1
law 15552
refl 15533
law 15554
subst 15551 15533 14369 15553 15555
subst 14372 15533 9 15550 15556
mp 15545 15547 15557
mp 36 1478 15558
intro 15559
intro 15560
gen 15561
mp 15537 15544 15562
gen 15563
gen 15564
mp 41 15532 15565
intro 15566
+ 112 18
= 15568 1
+ 15179 5
= 15570 1
+ 8879 1
+ 17 112
+ 15573 1
= 15574 9609
spec 8827 17 8828
spec 15575 1 15576
= 15570 13
spec 3889 5 3890
refl 19
law 15580
subst 15578 18 8879 15579 15581
subst 15571 15572 31 15577 15582
= 1 15570
+ 15179 1
= 15585 9608
spec 3944 5 3945
spec 15586 1 15587
subst 15584 19 20 15588 15581
subst 15569 19 31 15583 15589
gen 15590
gen 15591
gen 15592
mp 35 15567 15593
intro 15594
+ 17 13
+ 135 17
= 1 15597
spec 3944 1 3945
spec 8826 5 15599
refl 26
law 15601
subst 15598 26 15596 15600 15602
= 15568 113
refl 20
law 15605
subst 15604 8 13 9127 15606
subst 15569 15596 26 15603 15607
subst 15571 20 26 15608 15588
gen 15609
gen 15610
gen 15611
mp 30 15595 15612
intro 15613
+ 18 193
+ 17 14312
= 15615 15616
imp 21 15617
all 15618
+ 8 0
+ 5 11507
= 15620 15621
ind 21
+ 18 0
= 15624 1
= 18 25
= 1 11477
refl 11507
law 15628
subst 15627 11507 1 11511 15629
refl 8
law 15631
subst 15626 1 11507 15630 15632
add0 8
law 15634
subst 15625 8 15621 15633 15635
mp 15622 15623 15636
+ 15179 6
= 15638 1
s 19
s 15570
= 15641 1
s 20
s 15568
= 15644 1
+ 17 9
+ 112 15253
= 15647 113
= 1 14326
subst 15649 14312 9 15302 14342
refl 15646
law 15651
subst 15648 9 14312 15650 15652
= 1 15647
addS 17 8
law 15655
subst 15654 15646 15643 15656 15652
subst 15645 15646 15616 15653 15657
= 15641 193
refl 15640
law 15660
subst 15659 19 20 1478 15661
subst 15642 15643 15616 15658 15662
addS 18 1
law 15664
subst 15639 15640 15616 15663 15665
intro 15666
gen 15667
mp 15619 15637 15668
gen 15669
gen 15670
mp 24 15614 15671
intro 15672
= 14312 11449
imp 14 15674
all 15675
= 11507 2
ind 14
+ 0 5
= 1 15679
refl 2
law 15681
subst 15680 2 1 15085 15682
subst 15063 1 2 15683 11511
mp 15677 15678 15684
= 15253 1
s 13
= 1 11452
spec 11 1 1478
spec 10 5 15689
subst 15688 11449 15687 15690 11523
= 15253 193
refl 9
law 15693
subst 15692 8 13 1478 15694
subst 15686 15687 11449 15691 15695
subst 14327 9 11449 15696 15302
intro 15697
gen 15698
mp 15676 15685 15699
gen 15700
mp 16 15673 15701
intro 15702
+ 6 193
s 14312
= 15704 15705
imp 10 15706
all 15707
+ 193 0
= 15709 11508
ind 10
+ 6 0
= 15712 1
subst 14265 1 11507 15630 14288
add0 193
law 15715
subst 15713 193 11508 15714 15716
mp 15710 15711 15717
+ 168 6
= 15719 1
s 7
s 11455
= 15722 1
s 9
s 15253
= 15725 193
refl 15724
law 15727
subst 15726 9 14312 15650 15728
= 15722 193
refl 15721
law 15731
subst 15730 7 9 1478 15732
subst 15723 15724 15705 15729 15733
addS 6 1
law 15735
subst 15720 15721 15705 15734 15736
intro 15737
gen 15738
mp 15708 15718 15739
gen 15740
mp 12 15703 15741
intro 15742
+ 0 193
= 15744 193
imp 3 15745
all 15746
+ 0 0
= 15748 0
ind 3
add0 0
law 15751
mp 15749 15750 15752
+ 0 6
= 15754 1
s 2
s 15679
= 15757 193
refl 15756
law 15759
subst 15758 2 1 1478 15760
addS 0 1
law 15762
subst 15755 15756 193 15761 15763
intro 15764
gen 15765
mp 15747 15753 15766
mp 4 15743 15767"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 16
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 6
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 5
theorem result9 : part9.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part9.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 16 result1
    (link Peanis.Theory.pa target part1.rest 6 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 7 result8
    (link Peanis.Theory.pa target part8.rest 5 result9 bodyOk))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n1) → False)) → False) → (∀ n2 : Nat, ((((((∀ n3 : Nat, (((n0 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((((∀ n3 : Nat, (((n1 + n3) = (Nat.succ 0)) → False)) → False) → (n2 = 0)) → ((((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n0) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ (Nat.succ 0)) + n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((Nat.succ n3) = n2) → (((((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n3) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n5 : Nat, ((((Nat.succ n4) + n5) = n1) → False)) → False) → (((∀ n5 : Nat, (((n1 + n5) = (n4 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n1)) → (∀ n2 : Nat, ((((∃ n3 : Nat, ((n0 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ (((∃ n3 : Nat, ((n1 + n3) = (Nat.succ 0))) → (n2 = 0)) ∧ ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n0)) → ((∃ n3 : Nat, (((Nat.succ (Nat.succ 0)) + n3) = n1)) → (∃ n3 : Nat, (∃ n4 : Nat, (((Nat.succ n3) = n2) ∧ ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n3)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ (n8 * n0)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 * n0))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))))))) ∧ ((∃ n5 : Nat, (((Nat.succ n4) + n5) = n1)) ∧ (∃ n5 : Nat, ((n1 + n5) = (n4 * n0)))))))))))) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) :=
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
