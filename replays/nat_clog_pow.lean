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
* 1 11
s 12
= 4 13
imp 14 7
all 15
imp 16 7
* 3 13
+ 18 1
= 5 19
imp 20 7
all 21
imp 22 7
imp 23 7
imp 17 24
imp 25 7
s 5
+ 27 3
v n7
= 28 29
imp 30 7
all 31
imp 32 7
s 11
+ 34 3
v n3
* 27 36
s 37
= 35 38
imp 39 7
all 40
imp 41 7
v n4
* 3 38
+ 44 11
= 43 45
imp 46 7
all 47
imp 48 7
imp 49 7
imp 42 50
imp 51 7
v n8
* 11 53
s 54
+ 55 3
s 27
* 57 36
s 58
= 56 59
imp 60 7
all 61
imp 62 7
* 3 59
+ 64 54
= 43 65
imp 66 7
all 67
imp 68 7
imp 69 7
imp 63 70
imp 71 7
imp 52 72
imp 33 73
all 74
all 75
s 43
+ 77 3
v n5
s 79
* 80 11
s 81
= 78 82
imp 83 7
all 84
imp 85 7
* 3 82
+ 87 43
= 5 88
imp 89 7
all 90
imp 91 7
imp 92 7
imp 86 93
imp 94 7
imp 95 7
imp 76 96
imp 97 7
imp 98 7
imp 26 99
imp 100 7
imp 101 7
all 102
imp 103 7
imp 104 7
all 105
imp 106 7
+ 43 3
= 108 1
imp 109 7
all 110
imp 111 7
= 3 0
imp 112 113
+ 5 3
= 115 1
imp 116 7
all 117
imp 118 7
imp 119 113
= 4 43
imp 121 7
all 122
imp 123 7
= 34 5
v n6
= 28 126
imp 127 7
all 128
imp 129 7
v n10
* 11 131
s 132
+ 133 3
= 134 59
imp 135 7
all 136
imp 137 7
+ 64 132
= 43 139
imp 140 7
all 141
imp 142 7
imp 143 7
imp 138 144
imp 145 7
imp 52 146
imp 130 147
all 148
all 149
s 36
+ 151 3
* 77 11
s 153
= 152 154
imp 155 7
all 156
imp 157 7
* 3 154
+ 159 36
= 5 160
imp 161 7
all 162
imp 163 7
imp 164 7
imp 158 165
imp 166 7
imp 167 7
imp 150 168
imp 169 7
imp 170 7
imp 26 171
imp 172 7
imp 173 7
all 174
imp 175 7
imp 176 7
all 177
imp 178 7
= 35 43
imp 180 7
all 181
imp 182 7
* 11 126
= 108 184
imp 185 7
all 186
imp 187 7
imp 188 7
imp 183 189
imp 190 7
imp 191 7
imp 179 192
imp 193 7
imp 194 7
imp 125 195
imp 196 7
imp 197 7
all 198
imp 199 7
imp 200 7
all 201
imp 202 7
imp 10 203
imp 124 204
imp 205 7
imp 120 206
imp 207 7
imp 208 7
imp 114 209
imp 210 7
= 3 5
imp 211 212
imp 107 213
all 214
all 215
imp 10 216
all 217
all 218"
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
= 739 112
imp 1385 89
all 1386
imp 1387 89
s 146
+ 1389 1
= 1390 148
imp 1391 89
all 1392
imp 1393 89
imp 108 1394
imp 439 1395
imp 1388 1396
all 1397
all 1398
all 1399
all 1400
imp 1249 186
imp 1235 1402
imp 1388 1403
imp 1300 1404
all 1405
all 1406
all 1407
all 1408
all 1409
imp 336 811
imp 117 1411
imp 1368 1412
imp 1300 1413
all 1414
all 1415
all 1416
all 1417
all 1418
imp 1295 191
v n10
* 5 1421
s 1422
+ 1423 1
= 1424 289
imp 1425 89
all 1426
imp 1427 89
+ 294 1422
= 127 1429
imp 1430 89
all 1431
imp 1432 89
imp 1433 89
imp 1428 1434
imp 1435 89
imp 282 1436
imp 267 1437
all 1438
all 1439
imp 1440 325
imp 1441 89
imp 1442 89
imp 262 1443
imp 1444 89
imp 1445 89
all 1446
imp 1447 89
imp 1448 89
all 1449
imp 1450 89
= 128 992
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
imp 340 1456
imp 1457 89
imp 1458 89
imp 1451 1459
imp 1460 89
imp 1461 89
imp 247 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
all 1468
imp 1469 89
imp 236 1470
imp 1304 1471
imp 1472 89
imp 246 1473
imp 1474 89
imp 1475 89
imp 1420 1476
imp 1477 89
= 1 17
imp 1478 1479
imp 1148 1480
imp 1304 1481
all 1482
all 1483
all 1484
all 1485
+ 740 1
= 1487 1210
imp 1488 89
all 1489
imp 1490 89
+ 1215 341
= 17 1492
imp 1493 89
all 1494
imp 1495 89
imp 1496 89
imp 1491 1497
imp 1498 89
imp 1499 89
imp 1208 1500
imp 1501 89
imp 1502 89
imp 262 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
imp 1508 89
all 1509
imp 1510 89
imp 1289 191
= 7 341
imp 1513 89
all 1514
imp 1515 89
= 1285 914
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
imp 1516 1521
imp 1522 89
imp 1523 89
imp 1336 1524
imp 1525 89
imp 1526 89
imp 247 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 232 1535
imp 1300 1536
imp 1537 89
imp 241 1538
imp 1539 89
imp 1540 89
imp 1512 1541
imp 1542 89
= 1 112
imp 1543 1544
imp 1511 1545
imp 1300 1546
= 228 263
imp 1548 89
all 1549
imp 1550 89
= 169 283
imp 1552 89
all 1553
imp 1554 89
imp 1555 1437
all 1556
all 1557
s 700
* 1559 5
s 1560
= 739 1561
imp 1562 89
all 1563
imp 1564 89
* 1 1561
+ 1566 127
= 17 1567
imp 1568 89
all 1569
imp 1570 89
imp 1571 89
imp 1565 1572
imp 1573 89
imp 1574 89
imp 1558 1575
imp 1576 89
imp 1577 89
imp 262 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
imp 1583 89
all 1584
imp 1585 89
= 1341 51
imp 1587 89
all 1588
imp 1589 89
imp 1590 191
v n12
* 5 1592
s 1593
+ 1594 1
= 1595 289
imp 1596 89
all 1597
imp 1598 89
+ 294 1593
= 127 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1599 1605
imp 1606 89
imp 282 1607
imp 267 1608
all 1609
all 1610
imp 1611 325
imp 1612 89
imp 1613 89
imp 262 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1619 89
all 1620
imp 1621 89
= 128 1067
imp 1623 89
all 1624
imp 1625 89
imp 1626 89
imp 340 1627
imp 1628 89
imp 1629 89
imp 1622 1630
imp 1631 89
imp 1632 89
imp 247 1633
imp 1634 89
imp 1635 89
all 1636
imp 1637 89
imp 1638 89
all 1639
imp 1640 89
imp 236 1641
imp 1551 1642
imp 1643 89
imp 246 1644
imp 1645 89
imp 1646 89
imp 1591 1647
imp 1648 89
= 1 127
imp 1649 1650
imp 1586 1651
imp 1551 1652
all 1653
= 228 700
imp 1655 89
all 1656
imp 1657 89
imp 1066 1322
all 1659
all 1660
imp 1661 1137
imp 1662 89
imp 1663 89
imp 262 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
imp 1669 89
all 1670
imp 1671 89
+ 700 1
= 1673 51
imp 1674 89
all 1675
imp 1676 89
imp 1677 191
v n13
* 5 1679
s 1680
+ 1681 1
= 1682 289
imp 1683 89
all 1684
imp 1685 89
+ 294 1680
= 127 1687
imp 1688 89
all 1689
imp 1690 89
imp 1691 89
imp 1686 1692
imp 1693 89
imp 282 1694
imp 267 1695
all 1696
all 1697
imp 1698 325
imp 1699 89
imp 1700 89
imp 262 1701
imp 1702 89
imp 1703 89
all 1704
imp 1705 89
imp 1706 89
all 1707
imp 1708 89
= 128 284
imp 1710 89
all 1711
imp 1712 89
imp 1713 89
imp 340 1714
imp 1715 89
imp 1716 89
imp 1709 1717
imp 1718 89
imp 1719 89
imp 247 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 236 1728
imp 1658 1729
imp 1730 89
imp 246 1731
imp 1732 89
imp 1733 89
imp 1678 1734
imp 1735 89
imp 1736 1479
imp 1672 1737
imp 1658 1738
all 1739
all 1740
hyp
spec 1485 112 1742
spec 1741 17 1743
spec 1654 5 1744
spec 1547 1 1745
mp 1304 1746 1742
mp 1148 1747 1742
mp 1478 1748 1742
intro 1749
intro 1750
gen 1751
gen 1752
intro 1753
gen 1754
gen 1755
intro 1756
spec 214 1 1742
spec 213 17 1758
= 25 17
imp 1760 89
all 1761
imp 1762 89
= 5 0
imp 1289 1764
imp 240 1764
= 6 112
imp 1767 1527
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 232 1775
imp 1300 1776
imp 1777 89
imp 1766 1778
imp 1779 89
imp 1780 89
imp 1765 1781
imp 1782 89
= 308 1210
imp 1784 89
all 1785
imp 1786 89
+ 1215 112
= 17 1788
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
imp 1787 1793
imp 1794 89
imp 1795 89
imp 1208 1796
imp 1797 89
imp 1798 89
imp 262 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 89
all 1805
imp 1806 89
= 25 127
imp 1808 89
all 1809
imp 1810 89
imp 121 1811
imp 1807 1812
imp 1783 1813
imp 1590 1290
= 1341 1067
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
imp 1340 1820
imp 1821 89
imp 1822 89
imp 1622 1823
imp 1824 89
imp 1825 89
imp 1305 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1304 1834
imp 1551 1835
imp 1836 89
imp 1296 1837
imp 1838 89
imp 1839 89
imp 1815 1840
imp 1841 89
imp 1451 1377
imp 1842 1843
all 1844
imp 1677 1290
= 7 700
imp 1847 89
all 1848
imp 1849 89
= 1673 284
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1850 1855
imp 1856 89
imp 1857 89
imp 1709 1858
imp 1859 89
imp 1860 89
imp 1305 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1300 1869
imp 1658 1870
imp 1871 89
imp 1291 1872
imp 1873 89
imp 1874 89
imp 1846 1875
imp 1876 89
= 1285 5
imp 1878 89
all 1879
imp 1880 89
imp 1881 117
imp 1336 1882
imp 1877 1883
all 1884
all 1885
+ 847 1
= 1887 51
imp 1888 89
all 1889
imp 1890 89
imp 1891 1290
= 228 847
imp 1893 89
all 1894
imp 1895 89
v n14
* 5 1897
s 1898
+ 1899 1
= 1900 289
imp 1901 89
all 1902
imp 1903 89
+ 294 1898
= 127 1905
imp 1906 89
all 1907
imp 1908 89
imp 1909 89
imp 1904 1910
imp 1911 89
imp 282 1912
imp 267 1913
all 1914
all 1915
imp 1916 325
imp 1917 89
imp 1918 89
imp 262 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
imp 1924 89
all 1925
imp 1926 89
= 1341 1422
imp 1928 89
all 1929
imp 1930 89
imp 1931 89
imp 1340 1932
imp 1933 89
imp 1934 89
imp 1927 1935
imp 1936 89
imp 1937 89
imp 1305 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1304 1946
imp 1896 1947
imp 1948 89
imp 1296 1949
imp 1950 89
imp 1951 89
imp 1892 1952
imp 1953 89
imp 1622 1377
imp 1954 1955
all 1956
all 1957
all 1958
spec 1383 112 1742
spec 1959 5 1960
spec 1886 1 1961
spec 1845 17 1962
spec 1814 5 1963
mp 1478 1964 1742
mp 1148 1965 1742
spec 92 5 1742
mp 1763 1966 1967
mp 467 1759 1968
imp 605 89
spec 225 1 1742
spec 224 17 1971
imp 336 89
all 1973
imp 1451 89
all 1975
imp 1976 89
spec 990 112 1742
spec 1977 1 1978
spec 181 1 1742
= 169 127
imp 1981 89
all 1982
imp 1983 89
imp 811 186
imp 1984 1985
= 308 17
imp 1987 89
all 1988
imp 1989 89
= 308 5
imp 1991 89
all 1992
imp 1993 89
imp 108 1994
imp 1990 1995
all 1996
spec 125 193 1742
spec 1997 17 1998
spec 1986 1 1999
= 308 341
imp 2001 89
all 2002
imp 2003 89
imp 1066 1437
all 2005
all 2006
imp 2007 1137
imp 2008 89
imp 2009 89
imp 262 2010
imp 2011 89
imp 2012 89
all 2013
imp 2014 89
imp 2015 89
all 2016
imp 2017 89
= 308 1561
imp 2019 89
all 2020
imp 2021 89
+ 1566 112
= 17 2023
imp 2024 89
all 2025
imp 2026 89
imp 2027 89
imp 2022 2028
imp 2029 89
imp 2030 89
imp 1558 2031
imp 2032 89
imp 2033 89
imp 262 2034
imp 2035 89
imp 2036 89
all 2037
imp 2038 89
imp 2039 89
all 2040
imp 2041 89
imp 2042 186
imp 2018 2043
imp 2004 2044
imp 1551 2045
= 739 263
imp 2047 89
all 2048
imp 2049 89
imp 1205 1322
all 2051
all 2052
imp 2053 1224
imp 2054 89
imp 2055 89
imp 262 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
= 169 1421
imp 2065 89
all 2066
imp 2067 89
imp 2068 1322
all 2069
all 2070
s 847
* 2072 5
s 2073
= 308 2074
imp 2075 89
all 2076
imp 2077 89
* 1 2074
+ 2079 112
= 17 2080
imp 2081 89
all 2082
imp 2083 89
imp 2084 89
imp 2078 2085
imp 2086 89
imp 2087 89
imp 2071 2088
imp 2089 89
imp 2090 89
imp 262 2091
imp 2092 89
imp 2093 89
all 2094
imp 2095 89
imp 2096 89
all 2097
imp 2098 89
imp 2099 186
imp 2064 2100
imp 2050 2101
imp 1658 2102
all 2103
= 1487 112
imp 2105 89
all 2106
imp 2107 89
imp 1555 1608
all 2109
all 2110
imp 2111 1575
imp 2112 89
imp 2113 89
imp 262 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 1066 1608
all 2123
all 2124
imp 2125 1101
imp 2126 89
imp 2127 89
imp 262 2128
imp 2129 89
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
all 2134
imp 2135 89
imp 2136 186
imp 2122 2137
imp 2108 2138
imp 1896 2139
all 2140
all 2141
= 228 283
imp 2143 89
all 2144
imp 2145 89
imp 1205 1695
all 2147
all 2148
imp 2149 1224
imp 2150 89
imp 2151 89
imp 262 2152
imp 2153 89
imp 2154 89
all 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 1066 1695
all 2161
all 2162
imp 2163 1101
imp 2164 89
imp 2165 89
imp 262 2166
imp 2167 89
imp 2168 89
all 2169
imp 2170 89
imp 2171 89
all 2172
imp 2173 89
imp 2174 186
imp 2160 2175
imp 1388 2176
imp 2146 2177
all 2178
all 2179
all 2180
spec 1409 127 1742
spec 2181 5 2182
spec 2142 112 2183
spec 2104 1 2184
spec 2046 17 2185
mp 1300 2186 1742
mp 1984 2187 1742
mp 336 2188 1742
mp 1511 2189 1742
mp 605 2000 2190
= 113 112
imp 2192 89
all 2193
imp 2194 89
imp 2007 1101
imp 2196 89
imp 2197 89
imp 262 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 2203 89
all 2204
imp 2205 89
imp 2206 811
imp 2195 2207
imp 1842 2208
imp 1551 2209
= 112 0
imp 1677 2211
imp 1289 2211
= 6 341
imp 2214 1861
imp 2215 89
imp 2216 89
all 2217
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 1300 2222
imp 1658 2223
imp 2224 89
imp 2213 2225
imp 2226 89
imp 2227 89
imp 2212 2228
imp 2229 89
= 128 17
imp 2231 89
all 2232
imp 2233 89
imp 1336 1881
imp 2234 2235
imp 2230 2236
imp 1658 2237
all 2238
= 7 847
imp 2240 89
all 2241
imp 2242 89
= 1887 1422
imp 2244 89
all 2245
imp 2246 89
imp 2247 89
imp 2243 2248
imp 2249 89
imp 2250 89
imp 1927 2251
imp 2252 89
imp 2253 89
imp 1305 2254
imp 2255 89
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
all 2260
imp 2261 89
imp 1551 2262
imp 1896 2263
imp 2264 89
imp 1815 2265
imp 2266 89
imp 2267 89
imp 1892 2268
imp 2269 89
= 1341 5
imp 2271 89
all 2272
imp 2273 89
imp 1622 2274
imp 117 2275
imp 2270 2276
imp 1896 2277
all 2278
all 2279
+ 283 1
= 2281 51
imp 2282 89
all 2283
imp 2284 89
imp 2285 1290
v n15
* 5 2287
s 2288
+ 2289 1
= 2290 289
imp 2291 89
all 2292
imp 2293 89
+ 294 2288
= 127 2295
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 2294 2300
imp 2301 89
imp 282 2302
imp 267 2303
all 2304
all 2305
imp 2306 325
imp 2307 89
imp 2308 89
imp 262 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 2314 89
all 2315
imp 2316 89
= 1341 1307
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
imp 1340 2322
imp 2323 89
imp 2324 89
imp 2317 2325
imp 2326 89
imp 2327 89
imp 1305 2328
imp 2329 89
imp 2330 89
all 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
imp 1304 2336
imp 2146 2337
imp 2338 89
imp 1296 2339
imp 2340 89
imp 2341 89
imp 2286 2342
imp 2343 89
imp 1709 811
imp 117 2345
imp 2344 2346
imp 2146 2347
all 2348
all 2349
all 2350
spec 1418 127 1742
spec 2351 17 2352
spec 2280 5 2353
spec 2239 5 2354
spec 2210 1 2355
mp 1300 2356 1742
mp 1783 2357 1742
mp 1763 2358 1967
mp 336 2359 1742
mp 121 2191 2360
mp 180 1980 2361
mp 89 1742 2362
intro 2363
gen 2364
mp 1974 1979 2365
intro 2366
dne 2367
intro 2368
mp 1970 1972 2369
mp 121 1969 2370
intro 2371
intro 2372
intro 2373
gen 2374
gen 2375
gen 2376
gen 2377
mp 1486 1757 2378
intro 2379
imp 1295 89
= 1673 1067
imp 2382 89
all 2383
imp 2384 89
imp 2385 89
imp 1850 2386
imp 2387 89
imp 2388 89
imp 1622 2389
imp 2390 89
imp 2391 89
imp 247 2392
imp 2393 89
imp 2394 89
all 2395
imp 2396 89
imp 2397 89
all 2398
imp 2399 89
imp 1300 2400
imp 1551 2401
imp 2402 89
imp 1512 2403
imp 2404 89
imp 2405 89
imp 1591 2406
imp 2407 89
imp 2408 2400
imp 1300 2409
imp 1551 2410
imp 1736 1728
imp 236 2412
imp 1658 2413
all 2414
spec 374 127 1742
spec 2415 112 2416
spec 2411 17 2417
mp 1300 2418 1742
imp 1881 89
imp 2420 1516
spec 221 112 1742
spec 2421 51 2422
mp 2381 2423 1742
mp 1304 2419 2424
mp 1368 2425 1742
= 1285 17
imp 2427 89
all 2428
imp 2429 89
= 1341 112
imp 2431 89
all 2432
imp 2433 89
+ 914 1
= 2435 112
imp 2436 89
all 2437
imp 2438 89
* 17 847
= 1673 2440
imp 2441 89
all 2442
imp 2443 89
+ 2440 1
= 2445 5
imp 2446 89
all 2447
imp 2448 89
= 1673 5
imp 2450 89
all 2451
imp 2452 89
imp 2449 2453
imp 2444 2454
= 1887 17
imp 2456 89
all 2457
imp 2458 89
= 1887 5
imp 2460 89
all 2461
imp 2462 89
imp 108 2463
imp 2459 2464
all 2465
* 1 263
spec 125 341 1742
spec 2466 2467 2468
spec 2455 17 2469
mp 1345 2470 1742
imp 2053 1500
imp 2472 89
imp 2473 89
imp 262 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 948 1322
all 2483
all 2484
* 112 283
s 2486
+ 2487 1
= 2488 957
imp 2489 89
all 2490
imp 2491 89
+ 962 2486
= 17 2493
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
imp 2492 2498
imp 2499 89
imp 2500 89
imp 2485 2501
imp 2502 89
imp 2503 89
imp 262 2504
imp 2505 89
imp 2506 89
all 2507
imp 2508 89
imp 2509 89
all 2510
imp 2511 89
= 376 700
imp 2513 89
all 2514
imp 2515 89
= 376 847
imp 2517 89
all 2518
imp 2519 89
= 169 1559
imp 2521 89
all 2522
imp 2523 89
imp 2524 1608
all 2525
all 2526
* 127 1421
s 2528
+ 2529 1
s 740
* 2531 5
s 2532
= 2530 2533
imp 2534 89
all 2535
imp 2536 89
* 1 2533
+ 2538 2528
= 17 2539
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
imp 2537 2544
imp 2545 89
imp 2546 89
imp 2527 2547
imp 2548 89
imp 2549 89
imp 262 2550
imp 2551 89
imp 2552 89
all 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2111 2031
imp 2559 89
imp 2560 89
imp 262 2561
imp 2562 89
imp 2563 89
all 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 2449
imp 2558 2570
imp 2004 2571
imp 2520 2572
= 376 283
imp 2574 89
all 2575
imp 2576 89
= 169 2072
imp 2578 89
all 2579
imp 2580 89
imp 2581 1695
all 2582
all 2583
s 944
* 2585 5
s 2586
= 739 2587
imp 2588 89
all 2589
imp 2590 89
* 1 2587
+ 2592 127
= 17 2593
imp 2594 89
all 2595
imp 2596 89
imp 2597 89
imp 2591 2598
imp 2599 89
imp 2600 89
imp 2584 2601
imp 2602 89
imp 2603 89
imp 262 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 2068 1695
all 2613
all 2614
imp 2615 2088
imp 2616 89
imp 2617 89
imp 262 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2626 108
imp 2612 2627
imp 2050 2628
imp 2577 2629
all 2630
= 376 1421
imp 2632 89
all 2633
imp 2634 89
s 283
= 169 2636
imp 2637 89
all 2638
imp 2639 89
imp 2640 1913
all 2641
all 2642
s 1559
* 2644 5
s 2645
= 739 2646
imp 2647 89
all 2648
imp 2649 89
* 1 2646
+ 2651 127
= 17 2652
imp 2653 89
all 2654
imp 2655 89
imp 2656 89
imp 2650 2657
imp 2658 89
imp 2659 89
imp 2643 2660
imp 2661 89
imp 2662 89
imp 262 2663
imp 2664 89
imp 2665 89
all 2666
imp 2667 89
imp 2668 89
all 2669
imp 2670 89
imp 1066 1913
all 2672
all 2673
imp 2674 1101
imp 2675 89
imp 2676 89
imp 262 2677
imp 2678 89
imp 2679 89
all 2680
imp 2681 89
imp 2682 89
all 2683
imp 2684 89
imp 2685 108
imp 2671 2686
imp 2108 2687
imp 2635 2688
all 2689
all 2690
= 376 1306
imp 2692 89
all 2693
imp 2694 89
imp 1205 2303
all 2696
all 2697
imp 2698 1224
imp 2699 89
imp 2700 89
imp 262 2701
imp 2702 89
imp 2703 89
all 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 1066 2303
all 2710
all 2711
imp 2712 1101
imp 2713 89
imp 2714 89
imp 262 2715
imp 2716 89
imp 2717 89
all 2718
imp 2719 89
imp 2720 89
all 2721
imp 2722 89
imp 2723 108
imp 2709 2724
imp 132 2725
imp 2695 2726
all 2727
all 2728
all 2729
spec 1274 263 1742
spec 2730 6 2731
spec 2691 112 2732
spec 2631 2467 2733
spec 2573 17 2734
= 376 227
imp 2736 89
all 2737
imp 2738 89
= 228 5
imp 2740 89
all 2741
imp 2742 89
imp 2743 380
imp 2739 2744
imp 108 380
imp 439 2746
all 2747
spec 125 51 1742
spec 2748 227 2749
spec 2745 263 2750
spec 102 51 1742
mp 2739 2751 2752
mp 1658 2753 1742
mp 2516 2735 2754
= 8 341
imp 2756 89
all 2757
imp 2758 89
= 1 168
refl 6
law 2761
subst 2760 6 127 1742 2762
subst 2759 127 6 2763 1742
mp 1984 2755 2764
* 112 1421
s 2766
+ 2767 1
= 2768 2533
imp 2769 89
all 2770
imp 2771 89
+ 2538 2766
= 17 2773
imp 2774 89
all 2775
imp 2776 89
imp 2777 89
imp 2772 2778
imp 2779 89
imp 2780 89
imp 2527 2781
imp 2782 89
imp 2783 89
imp 262 2784
imp 2785 89
imp 2786 89
all 2787
imp 2788 89
imp 2789 89
all 2790
imp 2791 89
imp 2136 2792
imp 948 1695
all 2794
all 2795
* 112 1306
s 2797
+ 2798 1
= 2799 957
imp 2800 89
all 2801
imp 2802 89
+ 962 2797
= 17 2804
imp 2805 89
all 2806
imp 2807 89
imp 2808 89
imp 2803 2809
imp 2810 89
imp 2811 89
imp 2796 2812
imp 2813 89
imp 2814 89
imp 262 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
imp 2820 89
all 2821
imp 2822 89
imp 1709 2823
all 2824
spec 985 263 1742
spec 2825 5 2826
spec 2793 1 2827
mp 1336 2828 1742
mp 2512 2765 2829
mp 2482 2830 1742
mp 2439 2471 2831
intro 2832
mp 1345 1742 1742
intro 2834
intro 2835
mp 1347 1742 2836
intro 2837
dne 2838
mp 1345 2833 2839
intro 2840
mp 1340 1742 1742
intro 2842
intro 2843
mp 1347 1742 2844
intro 2845
dne 2846
mp 1340 2841 2847
intro 2848
mp 1348 1742 1742
intro 2850
intro 2851
mp 1350 1742 2852
intro 2853
dne 2854
mp 1348 2849 2855
intro 2856
mp 1336 1742 1742
intro 2858
intro 2859
mp 1350 1742 2860
intro 2861
dne 2862
mp 1336 2857 2863
intro 2864
mp 1351 1742 1742
intro 2866
intro 2867
mp 1353 1742 2868
intro 2869
dne 2870
mp 1351 2865 2871
intro 2872
mp 1305 1742 1742
intro 2874
intro 2875
mp 1353 1742 2876
intro 2877
dne 2878
mp 1305 2873 2879
intro 2880
mp 1354 2881 1742
mp 2434 1742 2882
intro 2883
gen 2884
mp 1356 1742 2885
intro 2886
dne 2887
mp 2430 1742 2888
intro 2889
gen 2890
mp 1359 2426 2891
intro 2892
dne 2893
mp 811 1742 2894
intro 2895
imp 380 1881
imp 1289 2897
= 1341 17
imp 2899 89
all 2900
imp 2901 89
imp 108 2274
imp 2902 2903
all 2904
spec 125 112 1742
spec 2905 51 2906
spec 2898 1 2907
mp 1295 2908 1742
imp 2206 380
imp 1336 380
all 2911
spec 1261 127 1742
spec 2745 127 2750
mp 2739 2914 2752
mp 1300 2915 1742
mp 1266 2913 2916
spec 2912 5 2917
spec 2910 1 2918
mp 336 2919 1742
mp 380 2909 2920
mp 811 1742 2921
intro 2922
mp 2381 2896 2923
intro 2924
dne 2925
intro 2926
intro 2927
intro 2928
intro 2929
gen 2930
gen 2931
gen 2932
gen 2933
gen 2934
mp 1419 2380 2935
intro 2936
* 17 341
+ 2938 1
= 2939 5
imp 2940 89
all 2941
imp 2942 89
= 169 2938
imp 2944 89
all 2945
imp 2946 89
* 112 263
= 308 2948
imp 2949 89
all 2950
imp 2951 89
+ 2948 1
= 2953 5
imp 2954 89
all 2955
imp 2956 89
imp 2957 1994
imp 2952 2958
= 739 17
imp 2960 89
all 2961
imp 2962 89
= 739 5
imp 2964 89
all 2965
imp 2966 89
imp 108 2967
imp 2963 2968
all 2969
* 5 127
spec 125 6 1742
spec 2970 2971 2972
spec 2959 1 2973
* 51 17
s 2975
+ 2976 1
= 2977 2938
imp 2978 89
all 2979
imp 2980 89
= 169 2976
imp 2982 89
all 2983
imp 2984 89
* 51 112
s 2986
= 308 2987
imp 2988 89
all 2989
imp 2990 89
+ 2987 1
= 2992 5
imp 2993 89
all 2994
imp 2995 89
imp 2996 1994
imp 2991 2997
spec 2970 249 2972
spec 2998 2971 2999
= 6 249
= 168 1
imp 3002 1994
spec 110 6 1742
spec 3003 249 3004
+ 51 5
= 1 2976
= 2976 1
+ 5 51
= 25 42
spec 15 5 1742
spec 3010 51 3011
+ 17 51
= 1 3013
= 3013 1
+ 5 0
s 3016
+ 17 0
s 3018
= 3019 193
add0 5
law 3021
refl 3017
law 3023
subst 3020 3016 5 3022 3024
addS 5 0
law 3026
subst 3015 3017 6 3025 3027
refl 3009
law 3029
subst 3014 3009 6 3028 3030
= 2976 193
spec 56 5 1742
refl 249
law 3034
subst 3032 248 5 3033 3035
subst 3008 6 3009 3031 3036
subst 3008 3009 3006 3012 3037
subst 3007 249 3006 3038 3035
subst 3002 3009 3006 3012 3031
subst 3002 3006 249 3039 3040
mp 3001 3005 3041
mp 2985 3000 3042
* 341 17
+ 3044 1
= 3045 2938
imp 3046 89
all 3047
imp 3048 89
= 2977 3044
imp 3050 89
all 3051
imp 3052 89
* 263 112
= 2992 3054
imp 3055 89
all 3056
imp 3057 89
+ 3054 1
= 3059 5
imp 3060 89
all 3061
imp 3062 89
imp 3063 2996
imp 3058 3064
* 51 127
s 3066
+ 3067 1
= 3068 17
imp 3069 89
all 3070
imp 3071 89
= 3068 5
imp 3073 89
all 3074
imp 3075 89
imp 108 3076
imp 3072 3077
all 3078
* 127 5
spec 125 249 1742
spec 3079 3080 3081
spec 3065 2971 3082
* 263 5
= 2992 3084
imp 3085 89
all 3086
imp 3087 89
imp 121 3088
imp 675 3089
imp 1551 3090
* 700 5
= 2977 3092
imp 3093 89
all 3094
imp 3095 89
imp 108 3096
imp 439 3097
imp 1658 3098
all 3099
= 2977 148
imp 3101 89
all 3102
imp 3103 89
imp 108 3104
imp 439 3105
imp 232 3106
all 3107
all 3108
spec 1400 51 1742
spec 3109 127 3110
spec 3100 5 3111
spec 3091 5 3112
mp 1300 3113 1742
imp 2042 380
spec 2912 112 2917
spec 3115 5 3116
mp 1235 3117 1742
mp 439 3114 3118
mp 1763 3119 1967
mp 3053 3083 3120
= 3080 2971
= 3044 1
imp 3123 3063
spec 110 3080 1742
spec 3124 2971 3125
* 341 1
* 1 341
= 3127 3128
spec 66 127 1742
spec 3129 5 3130
mp 3122 3126 3131
mp 3049 3121 3132
mp 2981 3043 3133
mp 2947 2974 3134
imp 2581 303
all 3136
all 3137
* 127 700
s 3139
+ 3140 1
= 3141 2587
imp 3142 89
all 3143
imp 3144 89
+ 2592 3139
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3145 3151
imp 3152 89
imp 3153 89
imp 3138 3154
imp 3155 89
imp 3156 89
imp 262 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 376 263
imp 3166 89
all 3167
imp 3168 89
= 1487 127
imp 3170 89
all 3171
imp 3172 89
imp 2640 1437
all 3174
all 3175
* 341 847
s 3177
+ 3178 1
= 3179 2646
imp 3180 89
all 3181
imp 3182 89
+ 2651 3177
= 17 3184
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
imp 3183 3189
imp 3190 89
imp 3191 89
imp 3176 3192
imp 3193 89
imp 3194 89
imp 262 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 1205 1437
all 3204
all 3205
imp 3206 1796
imp 3207 89
imp 3208 89
imp 262 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 89
all 3215
imp 3216 89
imp 3217 2957
imp 3203 3218
imp 3173 3219
imp 3169 3220
+ 944 1
= 3222 341
imp 3223 89
all 3224
imp 3225 89
s 1421
= 169 3227
imp 3228 89
all 3229
imp 3230 89
imp 3231 1322
all 3232
all 3233
s 2072
* 3235 5
s 3236
= 739 3237
imp 3238 89
all 3239
imp 3240 89
* 1 3237
+ 3242 127
= 17 3243
imp 3244 89
all 3245
imp 3246 89
imp 3247 89
imp 3241 3248
imp 3249 89
imp 3250 89
imp 3234 3251
imp 3252 89
imp 3253 89
imp 262 3254
imp 3255 89
imp 3256 89
all 3257
imp 3258 89
imp 3259 89
all 3260
imp 3261 89
imp 1555 1322
all 3263
all 3264
imp 3265 2031
imp 3266 89
imp 3267 89
imp 262 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 108
imp 3262 3277
imp 3226 3278
imp 2516 3279
all 3280
+ 1559 1
= 3282 112
imp 3283 89
all 3284
imp 3285 89
s 1306
= 169 3287
imp 3288 89
all 3289
imp 3290 89
imp 3291 1608
all 3292
all 3293
s 2636
* 3295 5
s 3296
= 739 3297
imp 3298 89
all 3299
imp 3300 89
* 1 3297
+ 3302 127
= 17 3303
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
imp 3301 3308
imp 3309 89
imp 3310 89
imp 3294 3311
imp 3312 89
imp 3313 89
imp 262 3314
imp 3315 89
imp 3316 89
all 3317
imp 3318 89
imp 3319 89
all 3320
imp 3321 89
imp 2136 108
imp 3322 3323
imp 3286 3324
imp 2520 3325
all 3326
all 3327
imp 2174 108
imp 2160 3329
imp 132 3330
imp 2577 3331
all 3332
all 3333
all 3334
spec 1274 127 1742
spec 3335 307 3336
spec 3328 17 3337
spec 3281 2971 3338
spec 3221 1 3339
mp 1266 3340 2916
mp 1388 3341 1742
* 112 847
s 3343
+ 3344 1
= 3345 2646
imp 3346 89
all 3347
imp 3348 89
+ 2651 3343
= 17 3350
imp 3351 89
all 3352
imp 3353 89
imp 3354 89
imp 3349 3355
imp 3356 89
imp 3357 89
imp 3176 3358
imp 3359 89
imp 3360 89
imp 262 3361
imp 3362 89
imp 3363 89
all 3364
imp 3365 89
imp 3366 89
all 3367
imp 3368 89
imp 2042 3369
imp 1336 2512
all 3371
spec 985 127 1742
spec 3372 112 3373
spec 3370 5 3374
mp 1235 3375 1742
mp 3165 3342 3376
mp 1249 3377 1742
mp 2943 3135 3378
intro 3379
intro 3380
intro 3381
intro 3382
gen 3383
gen 3384
gen 3385
gen 3386
gen 3387
mp 1410 2937 3388
intro 3389
* 309 17
+ 3391 1
= 3392 148
imp 3393 89
all 3394
imp 3395 89
= 1390 3391
imp 3397 89
all 3398
imp 3399 89
* 740 112
= 1165 3401
imp 3402 89
all 3403
imp 3404 89
+ 3401 1
= 3406 5
imp 3407 89
all 3408
imp 3409 89
= 1165 5
imp 3411 89
all 3412
imp 3413 89
imp 3410 3414
imp 3405 3415
* 263 127
s 3417
+ 3418 1
= 3419 17
imp 3420 89
all 3421
imp 3422 89
= 3419 5
imp 3424 89
all 3425
imp 3426 89
imp 108 3427
imp 3423 3428
all 3429
* 307 5
s 148
spec 125 3432 1742
spec 3430 3431 3433
spec 3416 70 3434
+ 146 51
+ 3436 1
= 3437 3391
imp 3438 89
all 3439
imp 3440 89
= 1390 3436
imp 3442 89
all 3443
imp 3444 89
+ 1163 51
= 1165 3446
imp 3447 89
all 3448
imp 3449 89
+ 3446 1
= 3451 5
imp 3452 89
all 3453
imp 3454 89
imp 3455 3414
imp 3450 3456
+ 148 51
spec 3430 3458 3433
spec 3457 3431 3459
= 3432 3458
= 1389 1
imp 3462 3414
spec 110 3432 1742
spec 3463 3458 3464
* 5 112
+ 51 3466
= 1 3436
= 3436 1
+ 3466 51
* 17 127
+ 3471 1
+ 1 3471
= 3472 3473
spec 15 3466 1742
spec 3474 51 3475
+ 1 51
= 3436 3477
* 127 1
* 1 127
= 3479 3480
spec 66 112 1742
spec 3481 5 3482
refl 3458
law 3484
subst 3478 148 3466 3483 3485
subst 3469 3470 3467 3476 3486
subst 3468 3458 3467 3487 3485
s 3466
+ 3471 51
= 1 3490
= 3490 1
+ 3466 0
s 3493
+ 3471 0
s 3495
= 3496 193
add0 3466
law 3498
refl 3494
law 3500
subst 3497 3493 3466 3499 3501
addS 3466 0
law 3503
subst 3492 3494 3489 3502 3504
refl 3470
law 3506
subst 3491 3470 3489 3505 3507
= 1389 193
refl 3432
law 3510
subst 3509 148 3466 3483 3511
subst 3462 3489 3470 3508 3512
subst 3462 3470 3467 3476 3513
subst 3462 3467 3458 3488 3514
mp 3461 3465 3515
mp 3445 3460 3516
+ 146 17
+ 3518 1
= 3519 3391
imp 3520 89
all 3521
imp 3522 89
= 3437 3518
imp 3524 89
all 3525
imp 3526 89
+ 1163 112
= 3451 3528
imp 3529 89
all 3530
imp 3531 89
+ 3528 1
= 3533 5
imp 3534 89
all 3535
imp 3536 89
imp 3537 3455
imp 3532 3538
+ 3417 51
+ 3540 1
= 3541 17
imp 3542 89
all 3543
imp 3544 89
= 3541 5
imp 3546 89
all 3547
imp 3548 89
imp 108 3549
imp 3545 3550
all 3551
+ 148 5
spec 125 3458 1742
spec 3552 3553 3554
spec 3539 3431 3555
= 147 146
imp 3557 89
all 3558
imp 3559 89
+ 1163 1
= 3561 1163
imp 3562 89
all 3563
imp 3564 89
+ 1163 5
= 3451 3566
imp 3567 89
all 3568
imp 3569 89
imp 380 3570
imp 3565 3571
+ 3417 1
= 3573 3417
imp 3574 89
all 3575
imp 3576 89
+ 3417 17
+ 3578 1
+ 3417 5
= 3579 3580
imp 3581 89
all 3582
imp 3583 89
imp 108 3584
imp 3577 3585
all 3586
* 700 341
+ 3588 1
= 3589 112
imp 3590 89
all 3591
imp 3592 89
+ 3588 17
+ 3594 1
= 3595 135
imp 3596 89
all 3597
imp 3598 89
imp 108 3599
imp 3593 3600
all 3601
all 3602
spec 144 148 1742
spec 3603 148 3604
spec 3587 51 3605
spec 3572 5 3606
spec 92 148 1742
mp 3560 3607 3608
mp 439 3609 1742
mp 3527 3556 3610
= 3553 3431
= 3518 1
imp 3613 3537
spec 110 3553 1742
spec 3614 3431 3615
+ 5 3466
= 1 3391
= 3391 1
+ 51 112
* 3620 5
+ 51 127
* 3622 17
= 3623 1
+ 248 148
+ 2975 146
= 3626 1
+ 5 148
+ 17 146
= 3629 25
refl 3628
law 3631
subst 3630 148 3466 3483 3632
+ 1 146
= 3626 3634
refl 3625
law 3636
subst 3635 248 5 3033 3637
subst 3627 3628 3617 3633 3638
* 3622 1
+ 55 3479
= 3640 3641
* 3006 1
+ 55 59
= 3643 3644
all 3645
spec 80 51 1742
spec 3646 112 3647
spec 3642 5 3648
subst 3624 3625 3617 3639 3649
* 1 17
= 3391 3651
= 309 1
+ 112 51
+ 1 127
= 128 3655
spec 15 112 1742
spec 3656 51 3657
+ 127 51
= 1 3659
= 3659 1
+ 112 0
s 3662
+ 127 0
s 3664
= 3665 193
add0 112
law 3667
refl 3663
law 3669
subst 3666 3662 112 3668 3670
addS 112 0
law 3672
subst 3661 3663 307 3671 3673
refl 3654
law 3675
subst 3660 3654 307 3674 3676
subst 3653 3654 3620 3658 3677
refl 3431
law 3679
subst 3652 307 3620 3678 3680
subst 3619 3621 3617 3650 3681
subst 3618 3431 3617 3682 3680
+ 3466 5
spec 3474 5 3475
= 3518 42
refl 3553
law 3687
subst 3686 148 3466 3483 3688
subst 3613 3684 3617 3685 3689
subst 3613 3617 3431 3683 3690
mp 3612 3616 3691
mp 3523 3611 3692
mp 3441 3517 3693
mp 3400 3435 3694
= 3406 3080
imp 3696 89
all 3697
imp 3698 89
imp 121 3699
imp 3173 3700
* 944 17
+ 3702 1
* 341 5
= 3703 3704
imp 3705 89
all 3706
imp 3707 89
imp 108 3708
imp 3226 3709
all 3710
* 1559 17
+ 3712 1
= 3713 148
imp 3714 89
all 3715
imp 3716 89
imp 108 3717
imp 3286 3718
all 3719
all 3720
spec 157 307 1742
spec 3721 17 3722
spec 3711 5 3723
spec 3701 1 3724
mp 1388 3725 1742
mp 108 3726 1742
mp 3396 3695 3727
intro 3728
intro 3729
intro 3730
gen 3731
gen 3732
gen 3733
gen 3734
mp 1401 3390 3735
intro 3736
imp 896 89
imp 1994 89
imp 3739 467
spec 225 5 1742
spec 3740 17 3741
imp 1881 186
imp 693 3743
spec 1997 112 1998
spec 3744 1 3745
imp 1590 2211
imp 2214 2392
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
all 3753
imp 3754 89
imp 1300 3755
imp 1551 3756
imp 3757 89
imp 2213 3758
imp 3759 89
imp 3760 89
imp 3747 3761
imp 3762 89
= 308 127
imp 3764 89
all 3765
imp 3766 89
imp 2206 1516
imp 3767 3768
imp 3763 3769
= 127 0
imp 1677 3771
imp 1590 3771
= 6 263
= 1887 284
imp 3775 89
all 3776
imp 3777 89
imp 3778 89
imp 2243 3779
imp 3780 89
imp 3781 89
imp 1709 3782
imp 3783 89
imp 3784 89
imp 3774 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 1551 3793
imp 1658 3794
imp 3795 89
imp 3773 3796
imp 3797 89
imp 3798 89
imp 3772 3799
imp 3800 89
imp 1336 1340
imp 693 3802
imp 3801 3803
all 3804
= 7 283
imp 3806 89
all 3807
imp 3808 89
= 2281 1422
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
imp 3809 3814
imp 3815 89
imp 3816 89
imp 1927 3817
imp 3818 89
imp 3819 89
imp 1305 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 1658 3828
imp 1896 3829
imp 3830 89
imp 1846 3831
imp 3832 89
imp 3833 89
imp 1892 3834
imp 3835 89
imp 1622 1850
imp 896 3837
imp 3836 3838
all 3839
all 3840
imp 1709 340
imp 896 3842
imp 2344 3843
all 3844
all 3845
all 3846
spec 1375 127 1742
spec 3847 112 3848
spec 3841 17 3849
spec 3805 5 3850
spec 3770 1 3851
mp 1368 3852 1742
mp 896 3853 1742
mp 336 3854 1742
mp 340 3746 3855
mp 811 3856 1742
mp 180 1980 3857
intro 3858
mp 3738 3742 3859
intro 3860
intro 3861
intro 3862
gen 3863
gen 3864
gen 3865
gen 3866
gen 3867
mp 1384 3737 3868
intro 3869
imp 1289 89
= 308 263
imp 3872 89
all 3873
imp 3874 89
= 308 6
imp 3876 89
all 3877
imp 3878 89
= 739 168
imp 3880 89
all 3881
imp 3882 89
imp 186 2967
imp 3883 3884
= 1487 17
imp 3886 89
all 3887
imp 3888 89
= 1487 5
imp 3890 89
all 3891
imp 3892 89
imp 108 3893
imp 3889 3894
all 3895
spec 125 168 1742
spec 3896 193 3897
spec 3885 341 3898
= 739 6
imp 3900 89
all 3901
imp 3902 89
imp 811 3903
spec 175 17 1742
spec 3904 1 3905
= 1285 112
imp 3907 89
all 3908
imp 3909 89
= 3222 1561
imp 3911 89
all 3912
imp 3913 89
+ 1566 263
= 17 3915
imp 3916 89
all 3917
imp 3918 89
imp 3919 89
imp 3914 3920
imp 3921 89
imp 3922 89
imp 2111 3923
imp 3924 89
imp 3925 89
imp 262 3926
imp 3927 89
imp 3928 89
all 3929
imp 3930 89
imp 3931 89
all 3932
imp 3933 89
imp 2136 811
imp 3934 3935
imp 3910 3936
imp 2520 3937
= 1341 127
imp 3939 89
all 3940
imp 3941 89
= 739 2074
imp 3943 89
all 3944
imp 3945 89
+ 2079 127
= 17 3947
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
imp 3946 3952
imp 3953 89
imp 3954 89
imp 2615 3955
imp 3956 89
imp 3957 89
imp 262 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3963 89
all 3964
imp 3965 89
imp 2149 1796
imp 3967 89
imp 3968 89
imp 262 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3977 108
imp 3966 3978
imp 3942 3979
imp 2577 3980
all 3981
= 1673 112
imp 3983 89
all 3984
imp 3985 89
= 169 1306
imp 3987 89
all 3988
imp 3989 89
imp 3990 1913
all 3991
all 3992
* 2636 5
s 3994
= 739 3995
imp 3996 89
all 3997
imp 3998 89
* 1 3995
+ 4000 127
= 17 4001
imp 4002 89
all 4003
imp 4004 89
imp 4005 89
imp 3999 4006
imp 4007 89
imp 4008 89
imp 3993 4009
imp 4010 89
imp 4011 89
imp 262 4012
imp 4013 89
imp 4014 89
all 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 2686
imp 3986 4021
imp 2635 4022
all 4023
all 4024
spec 2730 112 2731
spec 4025 5 4026
spec 3982 17 4027
spec 3938 1 4028
mp 2516 4029 2754
= 1487 6
imp 4031 89
all 4032
imp 4033 89
imp 4034 1881
spec 462 112 1742
spec 4035 5 4036
subst 3893 127 6 2763 1742
mp 3883 4037 4038
mp 2234 4030 4039
mp 2482 4040 1742
mp 1336 4041 1742
mp 121 3906 4042
mp 3879 3899 4043
mp 1340 4044 1742
intro 4045
mp 1345 4046 2839
intro 4047
mp 1340 4048 2847
intro 4049
mp 1348 4050 2855
intro 4051
mp 1336 4052 2863
intro 4053
mp 1351 4054 2871
intro 4055
mp 1305 4056 2879
intro 4057
mp 1354 4058 1742
mp 3875 1742 4059
intro 4060
gen 4061
mp 1356 1742 4062
intro 4063
dne 4064
mp 693 1742 4065
intro 4066
gen 4067
mp 1359 2426 4068
intro 4069
dne 4070
intro 4071
imp 2274 89
imp 4073 1340
spec 221 127 1742
spec 4074 51 4075
mp 3871 4076 1742
mp 1300 4072 4077
mp 340 1742 4078
intro 4079
= 169 17
imp 4081 89
all 4082
imp 4083 89
spec 181 5 1742
imp 811 1994
imp 3767 4086
spec 2970 17 2972
spec 4087 5 4088
mp 896 4089 1742
imp 2408 191
imp 1289 4091
imp 1736 191
imp 245 4093
all 4094
spec 1279 127 1742
spec 4095 112 4096
spec 4092 17 4097
mp 1295 4098 1742
mp 1368 4099 1742
refl 17
law 4101
subst 1544 17 0 4100 4102
spec 97 5 1742
subst 467 0 17 4103 4104
mp 117 4090 4105
mp 4084 4085 4106
intro 4107
dne 4108
mp 340 1742 4109
intro 4110
mp 2381 4080 4111
intro 4112
dne 4113
mp 340 1742 4114
intro 4115
imp 1590 4091
imp 1677 4093
all 4118
spec 1283 127 1742
spec 4119 112 4120
spec 4117 17 4121
mp 1289 4122 1742
mp 1368 4123 1742
subst 1544 17 0 4124 4102
subst 467 0 17 4125 4104
mp 117 4090 4126
mp 4084 4085 4127
intro 4128
dne 4129
mp 340 1742 4130
intro 4131
mp 3871 4116 4132
intro 4133
dne 4134
intro 4135
intro 4136
intro 4137
gen 4138
gen 4139
gen 4140
gen 4141
gen 4142
mp 1376 3870 4143
intro 4144
mp 241 1742 1742
intro 4146
intro 4147
mp 368 1742 4148
intro 4149
dne 4150
mp 240 4151 1742
intro 4152
intro 4153
gen 4154
gen 4155
gen 4156
mp 1284 4145 4157
intro 4158
mp 366 1742 1742
intro 4160
intro 4161
mp 368 1742 4162
intro 4163
dne 4164
mp 246 1742 1742
intro 4166
intro 4167
mp 365 4165 4168
intro 4169
dne 4170
mp 245 4171 1742
intro 4172
intro 4173
gen 4174
gen 4175
gen 4176
mp 1280 4159 4177
intro 4178
= 448 5
imp 4180 89
all 4181
imp 4182 89
imp 192 121
imp 4183 4184
spec 394 5 1742
spec 4185 1 4186
= 1285 127
imp 4188 89
all 4189
imp 4190 89
= 1487 1561
imp 4192 89
all 4193
imp 4194 89
+ 1566 341
= 17 4196
imp 4197 89
all 4198
imp 4199 89
imp 4200 89
imp 4195 4201
imp 4202 89
imp 4203 89
imp 1558 4204
imp 4205 89
imp 4206 89
imp 262 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 3217 4183
imp 4215 4216
imp 4191 4217
= 1341 341
imp 4219 89
all 4220
imp 4221 89
imp 2071 3955
imp 4223 89
imp 4224 89
imp 262 4225
imp 4226 89
imp 4227 89
all 4228
imp 4229 89
imp 4230 89
all 4231
imp 4232 89
imp 3276 391
imp 4233 4234
imp 4222 4235
all 4236
imp 3990 1608
all 4238
all 4239
imp 4240 4009
imp 4241 89
imp 4242 89
imp 262 4243
imp 4244 89
imp 4245 89
all 4246
imp 4247 89
imp 4248 89
all 4249
imp 4250 89
imp 2136 391
imp 4251 4252
imp 3986 4253
all 4254
all 4255
imp 2174 391
imp 2160 4257
imp 132 4258
all 4259
all 4260
all 4261
spec 1256 127 1742
spec 4262 112 4263
spec 4256 17 4264
spec 4237 5 4265
spec 4218 1 4266
mp 132 4267 1742
mp 1235 4268 1742
mp 1249 4269 1742
mp 391 4187 4270
= 0 1
imp 4272 89
imp 380 4273
spec 189 0 1742
spec 4274 1 4275
imp 3217 380
mp 1266 2913 1742
spec 2912 17 4278
spec 4277 1 4279
mp 1249 4280 1742
mp 380 4276 4281
= 1 5
refl 1
law 4284
subst 4283 1 0 1742 4285
mp 4272 4282 4286
intro 4287
mp 192 4271 4288
intro 4289
intro 4290
intro 4291
intro 4292
gen 4293
gen 4294
gen 4295
gen 4296
gen 4297
mp 1275 4179 4298
intro 4299
imp 1062 380
all 4301
imp 1259 4302
all 4303
imp 1034 380
all 4305
ind 1259
imp 399 929
all 4308
all 4309
imp 4310 1023
imp 4311 89
imp 4312 89
imp 262 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 1035
spec 1037 5 1742
spec 4322 1 4323
mp 1034 4324 1742
subst 4283 1 51 4325 4285
spec 92 51 1742
subst 380 51 1 4326 4327
intro 4328
gen 4329
mp 4306 4307 4330
imp 2524 1082
all 4332
all 4333
= 308 2533
imp 4335 89
all 4336
imp 4337 89
+ 2538 112
= 17 4339
imp 4340 89
all 4341
imp 4342 89
imp 4343 89
imp 4338 4344
imp 4345 89
imp 4346 89
imp 4334 4347
imp 4348 89
imp 4349 89
imp 262 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
= 5 3480
imp 4359 89
imp 1807 4360
imp 4361 89
imp 4362 89
all 4363
imp 4364 89
imp 4358 4365
imp 948 303
all 4367
all 4368
imp 4369 1051
imp 4370 89
imp 4371 89
imp 262 4372
imp 4373 89
imp 4374 89
all 4375
imp 4376 89
imp 4377 89
all 4378
imp 4379 89
= 5 3128
imp 4381 89
imp 2206 4382
imp 4383 89
imp 4384 89
all 4385
imp 4386 89
imp 4380 4387
all 4388
spec 1123 17 1742
spec 4389 5 4390
spec 4366 1 4391
mp 1062 4392 1742
mp 1114 1742 1742
intro 4394
intro 4395
mp 1116 1742 4396
intro 4397
dne 4398
refl 5
law 4400
subst 1479 5 1113 4399 4401
spec 446 1 1742
spec 445 112 4403
imp 1807 380
spec 4405 1 1742
mp 1112 1742 1742
intro 4407
intro 4408
mp 1116 1742 4409
intro 4410
dne 4411
mp 1112 4406 4412
mp 380 4404 4413
mp 546 4414 1742
subst 380 1113 5 4402 4415
mp 439 1742 4416
intro 4417
gen 4418
mp 1119 4393 4419
intro 4420
dne 4421
intro 4422
gen 4423
intro 4424
gen 4425
mp 4304 4331 4426
intro 4427
gen 4428
mp 1262 4300 4429
intro 4430
imp 1336 89
all 4432
imp 1622 89
all 4434
imp 4435 89
spec 990 341 1742
spec 4436 1 4437
= 3479 112
imp 4439 89
all 4440
imp 4441 89
= 3127 5
imp 4443 89
all 4444
imp 4445 89
imp 3265 4204
imp 4447 89
imp 4448 89
imp 262 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
s 3054
+ 4458 1
= 4459 1561
imp 4460 89
all 4461
imp 4462 89
+ 1566 3054
= 17 4464
imp 4465 89
all 4466
imp 4467 89
imp 4468 89
imp 4463 4469
imp 4470 89
imp 4471 89
imp 3265 4472
imp 4473 89
imp 4474 89
imp 262 4475
imp 4476 89
imp 4477 89
all 4478
imp 4479 89
imp 4480 89
all 4481
imp 4482 89
imp 2068 1608
all 4484
all 4485
* 700 127
s 4487
+ 4488 1
= 4489 2074
imp 4490 89
all 4491
imp 4492 89
+ 2079 4487
= 17 4494
imp 4495 89
all 4496
imp 4497 89
imp 4498 89
imp 4493 4499
imp 4500 89
imp 4501 89
imp 4486 4502
imp 4503 89
imp 4504 89
imp 262 4505
imp 4506 89
imp 4507 89
all 4508
imp 4509 89
imp 4510 89
all 4511
imp 4512 89
imp 4486 2088
imp 4514 89
imp 4515 89
imp 262 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
= 3080 1
imp 4524 4525
imp 4513 4526
imp 3990 1695
all 4528
all 4529
imp 4530 4009
imp 4531 89
imp 4532 89
imp 262 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 4538 89
all 4539
imp 4540 89
= 308 3995
imp 4542 89
all 4543
imp 4544 89
+ 4000 112
= 17 4546
imp 4547 89
all 4548
imp 4549 89
imp 4550 89
imp 4545 4551
imp 4552 89
imp 4553 89
imp 4530 4554
imp 4555 89
imp 4556 89
imp 262 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 89
all 4563
imp 4564 89
imp 4565 104
imp 4541 4566
all 4567
imp 2674 1137
imp 4569 89
imp 4570 89
imp 262 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 2685 104
imp 4579 4580
all 4581
all 4582
spec 1153 263 1742
spec 4583 127 4584
spec 4568 448 4585
spec 4527 17 4586
imp 693 1608
all 4588
all 4589
s 3431
= 4489 4591
imp 4592 89
all 4593
imp 4594 89
* 1 4591
+ 4596 4487
= 17 4597
imp 4598 89
all 4599
imp 4600 89
imp 4601 89
imp 4595 4602
imp 4603 89
imp 4604 89
imp 4590 4605
imp 4606 89
imp 4607 89
imp 262 4608
imp 4609 89
imp 4610 89
all 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
+ 1306 700
= 169 4617
imp 4618 89
all 4619
imp 4620 89
imp 4621 1608
all 4622
all 4623
* 700 112
s 4625
+ 4626 1
+ 283 341
s 4628
* 4629 5
s 4630
= 4627 4631
imp 4632 89
all 4633
imp 4634 89
* 1 4631
+ 4636 4625
= 17 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
imp 4635 4642
imp 4643 89
imp 4644 89
imp 4624 4645
imp 4646 89
imp 4647 89
imp 262 4648
imp 4649 89
imp 4650 89
all 4651
imp 4652 89
imp 4653 89
all 4654
imp 4655 89
imp 2136 4656
+ 1592 263
= 169 4658
imp 4659 89
all 4660
imp 4661 89
imp 4662 1695
all 4663
all 4664
* 847 112
s 4666
+ 4667 1
+ 1421 127
s 4669
* 4670 5
s 4671
= 4668 4672
imp 4673 89
all 4674
imp 4675 89
* 1 4672
+ 4677 4666
= 17 4678
imp 4679 89
all 4680
imp 4681 89
imp 4682 89
imp 4676 4683
imp 4684 89
imp 4685 89
imp 4665 4686
imp 4687 89
imp 4688 89
imp 262 4689
imp 4690 89
imp 4691 89
all 4692
imp 4693 89
imp 4694 89
all 4695
imp 4696 89
imp 1709 4697
all 4698
= 3222 2074
imp 4700 89
all 4701
imp 4702 89
+ 2079 263
= 17 4704
imp 4705 89
all 4706
imp 4707 89
imp 4708 89
imp 4703 4709
imp 4710 89
imp 4711 89
imp 2071 4712
imp 4713 89
imp 4714 89
imp 262 4715
imp 4716 89
imp 4717 89
all 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4240 4554
imp 4724 89
imp 4725 89
imp 262 4726
imp 4727 89
imp 4728 89
all 4729
imp 4730 89
imp 4731 89
all 4732
imp 4733 89
+ 1679 263
= 169 4735
imp 4736 89
all 4737
imp 4738 89
imp 4739 1913
all 4740
all 4741
+ 1306 127
s 4743
* 4744 5
s 4745
= 1165 4746
imp 4747 89
all 4748
imp 4749 89
* 1 4746
+ 4751 1163
= 17 4752
imp 4753 89
all 4754
imp 4755 89
imp 4756 89
imp 4750 4757
imp 4758 89
imp 4759 89
imp 4742 4760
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
imp 1927 4771
all 4772
all 4773
imp 4734 4774
imp 1159 2303
all 4776
all 4777
imp 4778 1183
imp 4779 89
imp 4780 89
imp 262 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
imp 2317 4789
all 4790
all 4791
imp 1709 4792
all 4793
spec 1200 263 1742
spec 4794 341 4795
spec 4775 112 4796
mp 4723 4797 1742
spec 4699 5 4798
spec 4657 1 4799
mp 1336 4800 1742
subst 4616 657 127 1742 4801
mp 4483 4587 4802
mp 4457 4803 1742
= 448 448
= 3479 3080
imp 4806 89
spec 4807 1 1742
refl 448
law 4809
mp 4805 4808 4810
intro 4811
subst 4446 448 17 4804 4812
mp 4442 1742 4813
intro 4814
gen 4815
mp 4433 4438 4816
intro 4817
dne 4818
mp 452 1742 4819
intro 4820
gen 4821
mp 131 1742 4822
intro 4823
dne 4824
intro 4825
intro 4826
intro 4827
gen 4828
gen 4829
gen 4830
gen 4831
gen 4832
mp 1257 4431 4833
intro 4834
+ 847 944
= 169 4836
imp 4837 89
all 4838
imp 4839 89
imp 4840 303
all 4841
all 4842
+ 263 309
s 4844
* 4845 5
s 4846
= 1165 4847
imp 4848 89
all 4849
imp 4850 89
* 1 4847
+ 4852 1163
= 17 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
imp 4851 4858
imp 4859 89
imp 4860 89
imp 4843 4861
imp 4862 89
imp 4863 89
imp 262 4864
imp 4865 89
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
all 4870
imp 4871 89
imp 4380 4872
all 4873
imp 1196 4874
all 4875
imp 399 1082
all 4877
all 4878
imp 4879 1023
imp 4880 89
imp 4881 89
imp 262 4882
imp 4883 89
imp 4884 89
all 4885
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
+ 700 0
= 169 4891
imp 4892 89
all 4893
imp 4894 89
imp 4895 1082
all 4896
all 4897
* 127 112
s 4899
+ 4900 1
+ 341 0
s 4902
* 4903 5
s 4904
= 4901 4905
imp 4906 89
all 4907
imp 4908 89
* 1 4905
+ 4910 4899
= 17 4911
imp 4912 89
all 4913
imp 4914 89
imp 4915 89
imp 4909 4916
imp 4917 89
imp 4918 89
imp 4898 4919
imp 4920 89
imp 4921 89
imp 262 4922
imp 4923 89
imp 4924 89
all 4925
imp 4926 89
imp 4927 89
all 4928
imp 4929 89
imp 4890 4930
all 4931
ind 1196
+ 847 0
= 169 4934
imp 4935 89
all 4936
imp 4937 89
imp 4938 303
all 4939
all 4940
+ 263 0
s 4942
* 4943 5
s 4944
= 308 4945
imp 4946 89
all 4947
imp 4948 89
* 1 4945
+ 4950 112
= 17 4951
imp 4952 89
all 4953
imp 4954 89
imp 4955 89
imp 4949 4956
imp 4957 89
imp 4958 89
imp 4941 4959
imp 4960 89
imp 4961 89
imp 262 4962
imp 4963 89
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
= 1 69
= 70 17
imp 399 303
all 4973
all 4974
imp 4975 1023
imp 4976 89
imp 4977 89
imp 262 4978
imp 4979 89
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
all 4984
imp 4985 89
imp 4986 1035
spec 1037 112 1742
spec 4987 1 4988
mp 4890 4989 1742
subst 4283 1 51 4990 4285
spec 53 5 1742
subst 4972 51 1 4991 4992
refl 59
law 4994
subst 4971 59 5 4993 4995
imp 693 303
all 4997
all 4998
= 1487 4591
imp 5000 89
all 5001
imp 5002 89
+ 4596 341
= 17 5004
imp 5005 89
all 5006
imp 5007 89
imp 5008 89
imp 5003 5009
imp 5010 89
imp 5011 89
imp 4999 5012
imp 5013 89
imp 5014 89
imp 262 5015
imp 5016 89
imp 5017 89
all 5018
imp 5019 89
imp 5020 89
all 5021
imp 5022 89
= 1 3662
add0 17
law 5025
refl 3018
law 5027
subst 5024 3018 17 5026 5028
subst 5023 17 3018 5029 1742
subst 4970 5 59 4996 5030
intro 5031
gen 5032
mp 4932 4933 5033
imp 2524 1437
all 5035
all 5036
imp 5037 4347
imp 5038 89
imp 5039 89
imp 262 5040
imp 5041 89
imp 5042 89
all 5043
imp 5044 89
imp 5045 89
all 5046
imp 5047 89
imp 2053 1796
imp 5049 89
imp 5050 89
imp 262 5051
imp 5052 89
imp 5053 89
all 5054
imp 5055 89
imp 5056 89
all 5057
imp 5058 89
= 5 2467
imp 5060 89
imp 5059 5061
imp 5062 89
imp 5063 89
all 5064
imp 5065 89
imp 5048 5066
imp 2485 1051
imp 5068 89
imp 5069 89
imp 262 5070
imp 5071 89
imp 5072 89
all 5073
imp 5074 89
imp 5075 89
all 5076
imp 5077 89
* 1 700
= 5 5079
imp 5080 89
imp 2136 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5078 5086
all 5087
spec 1123 127 1742
spec 5088 5 5089
spec 5067 1 5090
mp 4380 5091 1742
+ 283 1559
= 169 5093
imp 5094 89
all 5095
imp 5096 89
imp 5097 1437
all 5098
all 5099
+ 700 740
s 5101
* 5102 5
s 5103
= 3419 5104
imp 5105 89
all 5106
imp 5107 89
* 1 5104
+ 5109 3417
= 17 5110
imp 5111 89
all 5112
imp 5113 89
imp 5114 89
imp 5108 5115
imp 5116 89
imp 5117 89
imp 5100 5118
imp 5119 89
imp 5120 89
imp 262 5121
imp 5122 89
imp 5123 89
all 5124
imp 5125 89
imp 5126 89
all 5127
imp 5128 89
+ 1421 2072
= 169 5130
imp 5131 89
all 5132
imp 5133 89
imp 5134 1322
all 5135
all 5136
s 4836
* 5138 5
s 5139
= 308 5140
imp 5141 89
all 5142
imp 5143 89
* 1 5140
+ 5145 112
= 17 5146
imp 5147 89
all 5148
imp 5149 89
imp 5150 89
imp 5144 5151
imp 5152 89
imp 5153 89
imp 5137 5154
imp 5155 89
imp 5156 89
imp 262 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
all 5163
imp 5164 89
* 448 341
* 3080 263
= 5167 1
* 112 3128
* 127 992
= 5170 3479
subst 1479 5 3128 1742 4401
refl 5169
law 5173
subst 5171 3128 5 5172 5174
* 1 952
= 1 5170
= 5170 1
* 1113 341
* 2971 1
* 5 3479
= 5180 5181
spec 86 1 1742
spec 85 112 5183
spec 5182 341 5184
= 5167 2467
spec 3481 1 3482
refl 5166
law 5188
subst 5186 448 1113 5187 5189
= 1 5167
* 3080 1
* 127 59
= 5192 5193
* 3704 1
* 341 59
= 5195 5196
all 5197
spec 86 112 1742
spec 5198 1 5199
spec 5194 341 5200
subst 5191 5166 5169 5201 5189
subst 5178 5166 5179 5190 5202
subst 5178 5179 5176 5185 5203
subst 5177 5169 5176 5204 5174
subst 5168 5179 5176 5185 5190
subst 5168 5176 5169 5205 5206
subst 5168 5169 148 5175 5207
imp 693 1322
all 5209
all 5210
* 4487 283
s 5212
+ 5213 1
= 5214 4591
imp 5215 89
all 5216
imp 5217 89
+ 4596 5212
= 17 5219
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 5218 5224
imp 5225 89
imp 5226 89
imp 5211 5227
imp 5228 89
imp 5229 89
imp 262 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
s 133
+ 127 168
+ 341 112
s 5241
= 5242 1
+ 17 127
+ 51 5244
+ 341 307
= 1 5246
= 5246 1
+ 51 17
+ 127 5249
+ 341 3620
= 5251 1
+ 51 133
+ 51 5241
= 5254 376
+ 1 341
= 1285 5256
spec 15 127 1742
spec 5257 17 5258
refl 5253
law 5260
subst 5255 133 5244 5259 5261
+ 341 376
+ 51 1285
= 5263 5264
+ 263 8
+ 5 1341
= 5266 5267
all 5268
spec 34 127 1742
spec 5269 51 5270
spec 5265 17 5271
subst 5252 5253 5245 5262 5272
= 5246 1285
= 307 1
+ 1 112
= 113 5276
spec 15 17 1742
spec 5277 51 5278
= 1 3654
= 3654 1
= 3663 193
refl 3019
law 5283
subst 5282 3018 17 5026 5284
addS 17 0
law 5286
subst 5281 3019 168 5285 5287
refl 3013
law 5289
subst 5280 3013 168 5288 5290
subst 5275 3013 5249 5279 5291
refl 5240
law 5293
subst 5274 168 5249 5292 5294
subst 5248 5250 5245 5273 5295
subst 5247 5240 5245 5296 5294
+ 5244 51
+ 112 341
+ 5299 51
= 5300 1
+ 17 3622
+ 112 376
+ 51 113
= 5303 5304
+ 127 8
+ 5 128
= 5306 5307
all 5308
spec 34 17 1742
spec 5309 51 5310
spec 5305 127 5311
+ 17 3659
+ 341 51
+ 112 5314
= 5315 113
spec 5257 51 5258
refl 5313
law 5318
subst 5316 3659 3622 5317 5319
+ 5299 1
+ 112 1285
= 5321 5322
+ 127 5
+ 5324 1
= 5325 5306
all 5326
spec 23 17 1742
spec 5327 127 5328
spec 5323 51 5329
subst 5301 5313 5302 5320 5330
subst 5301 5302 5245 5312 5331
s 5244
= 1 5300
+ 5244 0
s 5335
+ 5299 0
s 5337
= 5338 193
add0 5244
law 5340
refl 5336
law 5342
subst 5339 5335 5244 5341 5343
addS 5244 0
law 5345
subst 5301 5336 5333 5344 5346
refl 5298
law 5348
subst 5334 5298 5333 5347 5349
= 5242 193
refl 5239
law 5352
subst 5351 133 5244 5259 5353
subst 5243 5333 5298 5350 5354
subst 5243 5298 5245 5332 5355
subst 5243 5245 5240 5297 5356
+ 283 700
= 169 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 1437
all 5363
all 5364
+ 700 341
s 5366
* 5367 5
s 5368
= 4459 5369
imp 5370 89
all 5371
imp 5372 89
* 1 5369
+ 5374 3054
= 17 5375
imp 5376 89
all 5377
imp 5378 89
imp 5379 89
imp 5373 5380
imp 5381 89
imp 5382 89
imp 5365 5383
imp 5384 89
imp 5385 89
imp 262 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 5391 89
all 5392
imp 5393 89
+ 1421 847
= 169 5395
imp 5396 89
all 5397
imp 5398 89
imp 5399 1322
all 5400
all 5401
s 1155
* 5403 5
s 5404
= 308 5405
imp 5406 89
all 5407
imp 5408 89
* 1 5405
+ 5410 112
= 17 5411
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
imp 5409 5416
imp 5417 89
imp 5418 89
imp 5402 5419
imp 5420 89
imp 5421 89
imp 262 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
all 5428
imp 5429 89
s 5395
= 169 5431
imp 5432 89
all 5433
imp 5434 89
imp 5435 1322
all 5436
all 5437
s 5403
* 5439 5
s 5440
= 2488 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 2486
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
imp 5454 89
imp 5438 5455
imp 5456 89
imp 5457 89
imp 262 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
imp 5430 5466
imp 948 1608
all 5468
all 5469
= 2768 957
imp 5471 89
all 5472
imp 5473 89
+ 962 2766
= 17 5475
imp 5476 89
all 5477
imp 5478 89
imp 5479 89
imp 5474 5480
imp 5481 89
imp 5482 89
imp 5470 5483
imp 5484 89
imp 5485 89
imp 262 5486
imp 5487 89
imp 5488 89
all 5489
imp 5490 89
imp 5491 89
all 5492
imp 5493 89
imp 1622 5494
all 5495
spec 985 341 1742
spec 5496 133 5497
spec 5467 448 5498
= 4627 5405
imp 5500 89
all 5501
imp 5502 89
+ 5410 4625
= 17 5504
imp 5505 89
all 5506
imp 5507 89
imp 5508 89
imp 5503 5509
imp 5510 89
imp 5511 89
imp 5402 5512
imp 5513 89
imp 5514 89
imp 262 5515
imp 5516 89
imp 5517 89
all 5518
imp 5519 89
imp 5520 89
all 5521
imp 5522 89
imp 5059 5523
spec 5524 1 1742
mp 2206 5525 1742
mp 5394 5499 5526
subst 5238 5239 5240 5357 5527
subst 5165 5166 148 5208 5528
intro 5529
mp 4381 1742 1742
intro 5531
intro 5532
mp 4383 1742 5533
intro 5534
dne 5535
mp 4381 5530 5536
intro 5537
mp 2206 1742 1742
intro 5539
intro 5540
mp 4383 1742 5541
intro 5542
dne 5543
mp 2206 5538 5544
intro 5545
mp 4384 5546 1742
mp 5129 1742 5547
intro 5548
gen 5549
mp 4386 5092 5550
intro 5551
dne 5552
intro 5553
gen 5554
intro 5555
gen 5556
mp 4876 5034 5557
intro 5558
gen 5559
gen 5560
gen 5561
mp 1201 4835 5562
intro 5563
= 739 2533
imp 5565 89
all 5566
imp 5567 89
+ 2538 127
= 17 5569
imp 5570 89
all 5571
imp 5572 89
imp 5573 89
imp 5568 5574
imp 5575 89
imp 5576 89
imp 4334 5577
imp 5578 89
imp 5579 89
imp 262 5580
imp 5581 89
imp 5582 89
all 5583
imp 5584 89
imp 5585 89
all 5586
imp 5587 89
imp 4358 104
imp 5588 5589
all 5590
all 5591
imp 1152 5592
all 5593
= 739 249
imp 5595 89
all 5596
imp 5597 89
+ 254 127
= 17 5599
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
imp 5598 5604
imp 5605 89
imp 5606 89
imp 4310 5607
imp 5608 89
imp 5609 89
imp 262 5610
imp 5611 89
imp 5612 89
all 5613
imp 5614 89
imp 5615 89
all 5616
imp 5617 89
imp 4321 104
imp 5618 5619
all 5620
all 5621
ind 1152
= 17 1
imp 4890 1035
spec 1037 17 1742
spec 5625 1 5626
mp 4321 5627 1742
subst 4283 1 51 5628 4285
spec 5625 5 5626
mp 5618 5630 1742
subst 5624 51 1 5629 5631
intro 5632
intro 5633
gen 5634
gen 5635
mp 5622 5623 5636
= 17 3480
imp 5638 89
imp 1807 5639
imp 5640 89
imp 5641 89
all 5642
= 308 2587
imp 5644 89
all 5645
imp 5646 89
+ 2592 112
= 17 5648
imp 5649 89
all 5650
imp 5651 89
imp 5652 89
imp 5647 5653
imp 5654 89
imp 5655 89
imp 3138 5656
imp 5657 89
imp 5658 89
imp 262 5659
imp 5660 89
imp 5661 89
all 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 2042 4382
imp 5668 89
imp 5669 89
all 5670
imp 5671 89
imp 5667 5672
imp 948 1437
all 5674
all 5675
imp 5676 1051
imp 5677 89
imp 5678 89
imp 262 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 1661 1101
imp 5688 89
imp 5689 89
imp 262 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5698 5061
imp 5699 89
imp 5700 89
all 5701
imp 5702 89
imp 5687 5703
all 5704
spec 1123 112 1742
spec 5705 17 5706
spec 5673 5 5707
mp 5588 5708 1742
= 17 3128
imp 5710 89
imp 2042 5711
imp 5712 89
imp 5713 89
all 5714
imp 3138 2601
imp 5716 89
imp 5717 89
imp 262 5718
imp 5719 89
imp 5720 89
all 5721
imp 5722 89
imp 5723 89
all 5724
imp 5725 89
= 308 2646
imp 5727 89
all 5728
imp 5729 89
+ 2651 112
= 17 5731
imp 5732 89
all 5733
imp 5734 89
imp 5735 89
imp 5730 5736
imp 5737 89
imp 5738 89
imp 3176 5739
imp 5740 89
imp 5741 89
imp 262 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 2099 5061
imp 5751 89
imp 5752 89
all 5753
imp 5754 89
imp 5750 5755
spec 5088 112 5089
spec 5756 5 5757
mp 5726 5758 1742
= 112 17
= 127 1
* 17 263
= 5762 1
mp 5710 1742 1742
intro 5764
intro 5765
mp 5712 1742 5766
intro 5767
dne 5768
subst 1544 17 3128 5769 4102
= 5762 2467
= 1487 2074
imp 5772 89
all 5773
imp 5774 89
+ 2079 341
= 17 5776
imp 5777 89
all 5778
imp 5779 89
imp 5780 89
imp 5775 5781
imp 5782 89
imp 5783 89
imp 2071 5784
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
imp 2099 5624
imp 5795 5796
imp 4734 104
imp 4251 5798
all 5799
spec 5800 5 1742
spec 5797 1 5801
= 112 342
imp 5803 89
imp 1586 5804
mp 1586 1742 1742
intro 5806
intro 5807
mp 5805 1742 5808
intro 5809
dne 5810
mp 1586 5802 5811
mp 2042 1742 1742
intro 5813
intro 5814
mp 5712 1742 5815
intro 5816
dne 5817
mp 2042 5812 5818
refl 342
law 5820
subst 5771 5 1 5819 5821
subst 5763 3128 17 5770 5822
mp 5803 1742 1742
intro 5824
intro 5825
mp 5805 1742 5826
intro 5827
dne 5828
subst 5761 342 17 5823 5829
mp 5760 1742 5830
intro 5831
gen 5832
mp 5715 5759 5833
intro 5834
dne 5835
mp 37 1742 5836
intro 5837
gen 5838
mp 5643 5709 5839
intro 5840
dne 5841
intro 5842
intro 5843
gen 5844
gen 5845
intro 5846
gen 5847
mp 5594 5637 5848
gen 5849
mp 1154 5564 5850
intro 5851
imp 5643 89
= 112 3128
imp 5854 89
imp 2042 5855
imp 5856 89
imp 5857 89
all 5858
imp 5859 89
* 740 17
s 5861
= 7 5862
imp 5863 89
all 5864
imp 5865 89
* 1 5862
+ 5867 5
= 112 5868
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
imp 5866 5873
imp 5874 89
imp 5875 89
all 5876
= 341 275
imp 5878 89
all 5879
imp 5880 89
imp 5881 89
imp 273 5882
imp 5883 89
imp 5884 89
all 5885
imp 5886 89
all 5887
spec 522 5 1742
spec 5888 1 5889
spec 520 112 5890
= 127 2467
imp 5892 89
imp 2099 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
spec 5896 1 1742
= 127 255
imp 5900 89
all 5901
imp 5902 89
imp 5903 89
imp 253 5904
imp 5905 89
= 263 275
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
imp 273 5911
imp 5912 89
= 263 295
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 293 5918
imp 5919 89
imp 5913 5920
imp 1205 5921
all 5922
all 5923
= 169 1210
imp 5925 89
all 5926
imp 5927 89
+ 1215 17
= 127 5929
imp 5930 89
all 5931
imp 5932 89
imp 5933 89
imp 5928 5934
imp 5935 89
imp 5936 89
imp 5924 5937
imp 5938 89
imp 5939 89
imp 5906 5940
imp 5941 89
imp 5942 89
all 5943
imp 5944 89
spec 2040 17 1742
= 228 2976
imp 5947 89
all 5948
imp 5949 89
* 1 2976
+ 5951 51
= 112 5952
imp 5953 89
all 5954
imp 5955 89
imp 5956 89
imp 5950 5957
imp 5958 89
* 287 127
s 5960
= 1069 5961
imp 5962 89
all 5963
imp 5964 89
* 1 5961
+ 5966 1067
= 341 5967
imp 5968 89
all 5969
imp 5970 89
imp 5971 89
imp 5965 5972
imp 5973 89
imp 903 5974
imp 1066 5975
all 5976
all 5977
imp 5978 5876
imp 5979 89
imp 5980 89
imp 5959 5981
imp 5982 89
spec 5943 5 1742
mp 5959 1742 1742
= 308 2072
imp 5986 89
all 5987
imp 5988 89
= 7 566
imp 5990 89
all 5991
imp 5992 89
* 1 566
+ 5994 5
= 263 5995
imp 5996 89
all 5997
imp 5998 89
imp 5999 89
imp 5993 6000
imp 6001 89
s 307
* 6003 341
s 6004
= 286 6005
imp 6006 89
all 6007
imp 6008 89
* 1 6005
+ 6010 284
= 263 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6009 6016
imp 6017 89
imp 6002 6018
imp 5989 6019
* 287 263
s 6021
= 1424 6022
imp 6023 89
all 6024
imp 6025 89
* 1 6022
+ 6027 1422
= 700 6028
imp 6029 89
all 6030
imp 6031 89
imp 6032 89
imp 6026 6033
imp 6034 89
imp 709 6035
imp 2640 6036
all 6037
spec 6038 5 1742
spec 6020 1 6039
= 1673 1559
imp 6041 89
all 6042
imp 6043 89
= 308 847
imp 6045 89
all 6046
imp 6047 89
imp 2463 1994
imp 6048 6049
spec 2970 263 2972
spec 6050 944 6051
mp 1066 6052 1742
spec 102 263 1742
mp 6044 6053 6054
mp 2524 6040 6055
mp 903 6056 1742
intro 6057
intro 6058
gen 6059
gen 6060
mp 5978 1742 6061
mp 5875 6062 1742
intro 6063
mp 5980 5985 6064
intro 6065
mp 5983 5984 6066
intro 6067
mp 5945 5946 6068
intro 6069
mp 2042 1742 6070
* 2531 17
s 6072
= 994 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 992
= 112 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
= 739 6073
imp 6087 89
all 6088
imp 6089 89
+ 6078 127
= 112 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
* 2585 112
s 6099
= 1487 6100
imp 6101 89
all 6102
imp 6103 89
* 1 6100
+ 6105 341
= 127 6106
imp 6107 89
all 6108
imp 6109 89
imp 6110 89
imp 6104 6111
imp 6112 89
= 7 6100
imp 6114 89
all 6115
imp 6116 89
+ 6105 5
= 127 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6117 6123
imp 6124 89
imp 6125 5761
imp 6113 6126
* 2644 127
s 6128
= 169 6129
imp 6130 89
all 6131
imp 6132 89
* 1 6129
+ 6134 17
= 341 6135
imp 6136 89
all 6137
imp 6138 89
imp 6139 89
imp 6133 6140
imp 6141 89
= 7 6129
imp 6143 89
all 6144
imp 6145 89
+ 6134 5
= 341 6147
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
imp 6146 6152
imp 6153 89
imp 6154 104
imp 6142 6155
all 6156
= 169 566
imp 6158 89
all 6159
imp 6160 89
+ 5994 17
= 263 6162
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
imp 6161 6167
imp 6168 89
imp 6002 104
imp 6169 6170
all 6171
all 6172
= 700 644
imp 6174 89
all 6175
imp 6176 89
imp 6177 89
imp 642 6178
imp 6179 89
= 700 793
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 792 6185
imp 6186 89
imp 6187 104
imp 6180 6188
all 6189
all 6190
all 6191
spec 806 17 1742
spec 6192 5 6193
spec 6173 309 6194
spec 6157 112 6195
spec 6127 3128 6196
mp 6098 6197 1742
= 1487 740
imp 6199 89
all 6200
imp 6201 89
= 3222 944
imp 6203 89
all 6204
imp 6205 89
* 944 112
s 6207
= 7 6208
imp 6209 89
all 6210
imp 6211 89
* 1 6208
+ 6213 5
= 127 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6212 6219
imp 6220 89
= 916 6100
imp 6222 89
all 6223
imp 6224 89
+ 6105 914
= 127 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6225 6231
imp 6232 89
imp 6221 6233
imp 6206 6234
imp 2524 5975
all 6236
spec 6237 127 1742
spec 6235 1 6238
spec 92 309 1742
mp 6202 6239 6240
mp 5875 6241 1742
mp 6086 6198 6242
mp 5854 6071 6243
intro 6244
mp 5857 5899 6245
intro 6246
mp 5898 1742 6247
intro 6248
gen 6249
mp 5877 5891 6250
intro 6251
dne 6252
intro 6253
mp 1050 1742 1742
intro 6255
intro 6256
mp 1052 1742 6257
intro 6258
dne 6259
mp 1050 6254 6260
intro 6261
mp 951 1742 1742
intro 6263
intro 6264
mp 1052 1742 6265
intro 6266
dne 6267
mp 951 6262 6268
intro 6269
mp 1053 1742 1742
intro 6271
intro 6272
mp 1055 1742 6273
intro 6274
dne 6275
mp 1053 6270 6276
intro 6277
mp 262 1742 1742
intro 6279
intro 6280
mp 1055 1742 6281
intro 6282
dne 6283
mp 262 6278 6284
intro 6285
mp 1056 6286 1742
mp 5860 1742 6287
intro 6288
gen 6289
mp 1058 1742 6290
intro 6291
dne 6292
mp 5853 1742 6293
intro 6294
gen 6295
mp 1061 1742 6296
intro 6297
dne 6298
intro 6299
gen 6300
gen 6301
gen 6302
mp 1124 5852 6303
intro 6304
= 5 51
= 17 51
= 739 2976
imp 6308 89
all 6309
imp 6310 89
+ 5951 127
= 112 6312
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 6311 6317
imp 6318 89
= 7 2976
imp 6320 89
all 6321
imp 6322 89
+ 5951 5
= 112 6324
imp 6325 89
all 6326
imp 6327 89
imp 6328 89
imp 6323 6329
imp 6330 89
= 112 1
imp 6331 6332
imp 6319 6333
= 169 2987
imp 6335 89
all 6336
imp 6337 89
* 1 2987
+ 6339 17
= 127 6340
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
imp 6338 6345
imp 6346 89
= 7 2987
imp 6348 89
all 6349
imp 6350 89
+ 6339 5
= 127 6352
imp 6353 89
all 6354
imp 6355 89
imp 6356 89
imp 6351 6357
imp 6358 89
imp 6359 104
imp 6347 6360
all 6361
= 263 644
imp 6363 89
all 6364
imp 6365 89
imp 6366 89
imp 642 6367
imp 6368 89
= 263 793
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
imp 792 6374
imp 6375 89
imp 6376 104
imp 6369 6377
all 6378
all 6379
all 6380
spec 806 5 1742
spec 6381 1 6382
spec 804 0 6383
spec 6362 17 6384
spec 6334 51 6385
mp 1022 6386 1742
mp 262 6387 1742
intro 6388
mp 1022 1742 1742
intro 6390
intro 6391
mp 1024 1742 6392
intro 6393
dne 6394
mp 1022 6389 6395
intro 6396
mp 1010 1742 1742
intro 6398
intro 6399
mp 1024 1742 6400
intro 6401
dne 6402
mp 1010 6397 6403
intro 6404
mp 1025 1742 1742
intro 6406
intro 6407
mp 1027 1742 6408
intro 6409
dne 6410
mp 1025 6405 6411
intro 6412
mp 1027 1742 6281
intro 6414
dne 6415
mp 262 6413 6416
intro 6417
mp 1028 6418 1742
mp 6307 1742 6419
intro 6420
gen 6421
mp 1030 1742 6422
intro 6423
dne 6424
mp 6306 1742 6425
intro 6426
gen 6427
mp 1033 1742 6428
intro 6429
dne 6430
intro 6431
gen 6432
gen 6433
mp 1038 6305 6434
intro 6435
imp 1062 89
all 6437
imp 6438 89
imp 989 6439
all 6440
imp 1034 89
all 6442
imp 6443 89
ind 989
spec 6442 51 1742
spec 429 1 1742
mp 429 6446 6447
intro 6448
mp 6444 6445 6449
imp 4358 89
all 6451
imp 6452 89
spec 6451 3651 1742
s 2948
+ 6455 1
= 6456 2533
imp 6457 89
all 6458
imp 6459 89
+ 2538 2948
= 17 6461
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
imp 6460 6466
imp 6467 89
imp 6468 89
imp 4334 6469
imp 6470 89
imp 6471 89
imp 262 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6477 89
all 6478
imp 6479 89
imp 1112 6480
* 112 700
s 6482
+ 6483 1
= 6484 957
imp 6485 89
all 6486
imp 6487 89
+ 962 6482
= 17 6489
imp 6490 89
all 6491
imp 6492 89
imp 6493 89
imp 6488 6494
imp 6495 89
imp 6496 89
imp 4369 6497
imp 6498 89
imp 6499 89
imp 262 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 6505 89
all 6506
imp 6507 89
imp 336 6508
all 6509
spec 985 17 1742
spec 6510 5 6511
spec 6481 1 6512
mp 943 6513 1742
mp 982 6454 6514
intro 6515
mp 6453 1742 6516
intro 6517
gen 6518
mp 988 1742 6519
intro 6520
dne 6521
intro 6522
gen 6523
mp 6441 6450 6524
gen 6525
mp 991 6436 6526
intro 6527
* 127 263
s 6529
+ 6530 1
= 6531 2533
imp 6532 89
all 6533
imp 6534 89
+ 2538 6529
= 17 6536
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
imp 6535 6541
imp 6542 89
imp 6543 89
imp 4334 6544
imp 6545 89
imp 6546 89
imp 262 6547
imp 6548 89
imp 6549 89
all 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
* 341 700
s 6556
+ 6557 1
= 6558 2587
imp 6559 89
all 6560
imp 6561 89
+ 2592 6556
= 17 6563
imp 6564 89
all 6565
imp 6566 89
imp 6567 89
imp 6562 6568
imp 6569 89
imp 6570 89
imp 3138 6571
imp 6572 89
imp 6573 89
imp 262 6574
imp 6575 89
imp 6576 89
all 6577
imp 6578 89
imp 6579 89
all 6580
imp 6581 89
= 7 563
imp 6583 89
all 6584
imp 6585 89
* 1 563
+ 6587 5
= 263 6588
imp 6589 89
all 6590
imp 6591 89
imp 6592 89
imp 6586 6593
imp 6594 89
imp 6595 282
imp 2581 6596
all 6597
all 6598
imp 6599 89
imp 6570 6600
imp 6601 89
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
all 6606
imp 709 282
imp 2640 6608
all 6609
all 6610
imp 6611 89
imp 5738 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 89
all 6618
imp 6619 89
= 283 849
imp 6621 89
all 6622
imp 6623 89
imp 6624 89
imp 846 6625
imp 6626 89
imp 6627 282
imp 267 6628
all 6629
all 6630
imp 6631 89
imp 324 6632
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
all 6640
all 6641
spec 872 5 1742
spec 6642 1 6643
spec 870 307 6644
spec 6620 3471 6645
* 263 847
s 6647
+ 6648 1
= 6649 2646
imp 6650 89
all 6651
imp 6652 89
+ 2651 6647
= 17 6654
imp 6655 89
all 6656
imp 6657 89
imp 6658 89
imp 6653 6659
imp 6660 89
imp 6661 89
imp 3176 6662
imp 6663 89
imp 6664 89
imp 262 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
* 700 283
s 6674
+ 6675 1
= 6676 3237
imp 6677 89
all 6678
imp 6679 89
+ 3242 6674
= 17 6681
imp 6682 89
all 6683
imp 6684 89
imp 6685 89
imp 6680 6686
imp 6687 89
imp 6688 89
imp 3234 6689
imp 6690 89
imp 6691 89
imp 262 6692
imp 6693 89
imp 6694 89
all 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
= 112 255
imp 6701 89
all 6702
imp 6703 89
imp 6704 89
imp 253 6705
imp 6706 89
= 341 1429
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 1428 6712
imp 6713 89
imp 5884 6714
imp 2640 6715
all 6716
all 6717
= 112 6654
imp 6719 89
all 6720
imp 6721 89
imp 6722 89
imp 6653 6723
imp 6724 89
imp 6725 89
imp 6718 6726
imp 6727 89
imp 6728 89
imp 6707 6729
imp 6730 89
imp 6731 89
all 6732
imp 6733 89
spec 6698 5 1742
spec 6732 1 1742
= 228 2987
imp 6737 89
all 6738
imp 6739 89
+ 6339 51
= 127 6741
imp 6742 89
all 6743
imp 6744 89
imp 6745 89
imp 6740 6746
imp 6747 89
= 376 944
imp 6749 89
all 6750
imp 6751 89
= 376 1559
imp 6753 89
all 6754
imp 6755 89
= 7 3067
imp 6757 89
all 6758
imp 6759 89
* 1 3067
+ 6761 5
= 341 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6760 6767
imp 6768 89
imp 6769 6331
imp 6756 6770
spec 6598 0 1742
spec 6771 51 6772
spec 434 341 1742
mp 6752 6773 6774
mp 6748 6775 1742
mp 262 1742 6776
= 5 700
imp 6778 89
* 287 341
s 6780
= 286 6781
imp 6782 89
all 6783
imp 6784 89
* 1 6781
+ 6786 284
= 263 6787
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
imp 6785 6792
imp 6793 89
+ 287 1
= 6795 2072
imp 6796 89
all 6797
imp 6798 89
+ 6003 1
= 6800 2636
imp 6801 89
all 6802
imp 6803 89
* 6003 263
s 6805
= 7 6806
imp 6807 89
all 6808
imp 6809 89
* 1 6806
+ 6811 5
= 700 6812
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
imp 6810 6817
imp 6818 89
* 6003 127
s 6820
= 7 6821
imp 6822 89
all 6823
imp 6824 89
* 1 6821
+ 6826 5
= 341 6827
imp 6828 89
all 6829
imp 6830 89
imp 6831 89
imp 6825 6832
imp 6833 89
imp 6819 6834
imp 6804 6835
* 1 847
imp 856 6595
imp 3231 6838
all 6839
spec 6840 6 1742
spec 6836 6837 6841
= 6800 6
imp 6843 89
all 6844
imp 6845 89
imp 1994 6846
spec 175 6 1742
spec 6847 700 6848
mp 1205 6849 1742
mp 6799 6842 6850
= 308 283
imp 6852 89
all 6853
imp 6854 89
* 307 263
s 6856
= 7 6857
imp 6858 89
all 6859
imp 6860 89
* 1 6857
+ 6862 5
= 700 6863
imp 6864 89
all 6865
imp 6866 89
imp 6867 89
imp 6861 6868
imp 6869 89
= 1424 6806
imp 6871 89
all 6872
imp 6873 89
+ 6811 1422
= 700 6875
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
imp 6874 6880
imp 6881 89
imp 6870 6882
imp 6855 6883
* 287 700
s 6885
= 1309 6886
imp 6887 89
all 6888
imp 6889 89
* 1 6886
+ 6891 1307
= 847 6892
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
imp 6890 6897
imp 6898 89
imp 856 6899
imp 2068 6900
all 6901
spec 6902 5 1742
spec 6884 1 6903
mp 1205 6904 1742
all 6840
imp 3291 889
all 6907
all 6908
= 308 2636
imp 6910 89
all 6911
imp 6912 89
imp 800 6870
imp 6913 6914
imp 6909 6915
s 1592
= 169 6917
imp 6918 89
all 6919
imp 6920 89
* 168 283
s 6922
= 7 6923
imp 6924 89
all 6925
imp 6926 89
* 1 6923
+ 6928 5
= 1421 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
imp 6927 6934
imp 6935 89
imp 6936 856
imp 6921 6937
all 6938
all 6939
imp 6595 856
imp 3231 6941
imp 6940 6942
all 6943
* 168 1421
s 6945
= 7 6946
imp 6947 89
all 6948
imp 6949 89
* 1 6946
+ 6951 5
= 1306 6952
imp 6953 89
all 6954
imp 6955 89
imp 6956 89
imp 6950 6957
imp 6958 89
imp 6959 888
imp 693 6960
all 6961
all 6962
imp 709 888
imp 896 6964
imp 6963 6965
all 6966
all 6967
* 168 1306
s 6969
= 7 6970
imp 6971 89
all 6972
imp 6973 89
* 1 6970
+ 6975 5
= 1592 6976
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 6974 6981
imp 6982 89
= 1421 702
imp 6984 89
all 6985
imp 6986 89
imp 6987 89
imp 699 6988
imp 6989 89
imp 6983 6990
imp 693 6991
all 6992
all 6993
= 847 819
imp 6995 89
all 6996
imp 6997 89
imp 6998 89
imp 817 6999
imp 7000 89
imp 7001 6936
imp 896 7002
imp 6994 7003
all 7004
all 7005
all 7006
* 168 1592
s 7008
= 7 7009
imp 7010 89
all 7011
imp 7012 89
* 1 7009
+ 7014 5
= 1679 7015
imp 7016 89
all 7017
imp 7018 89
imp 7019 89
imp 7013 7020
imp 7021 89
imp 7022 709
imp 693 7023
all 7024
all 7025
imp 903 6959
imp 896 7027
imp 7026 7028
all 7029
all 7030
all 7031
all 7032
= 1897 881
imp 7034 89
all 7035
imp 7036 89
imp 7037 89
imp 879 7038
imp 7039 89
imp 7040 709
imp 693 7041
all 7042
all 7043
= 1592 702
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 699 7049
imp 7050 89
imp 903 7051
imp 896 7052
imp 7044 7053
all 7054
all 7055
all 7056
all 7057
all 7058
spec 912 341 1742
spec 7059 127 7060
spec 7033 112 7061
spec 7007 17 7062
spec 6968 1559 7063
spec 6944 5 7064
spec 6916 1 7065
mp 6906 7066 1742
mp 2581 7067 1742
mp 282 7068 1742
mp 6595 6905 7069
mp 6794 6851 7070
intro 7071
= 25 847
imp 7073 89
all 7074
imp 7075 89
imp 5624 89
imp 7077 1994
imp 121 7078
spec 210 5 1742
spec 7079 700 7080
imp 3879 121
spec 462 5 1742
spec 7082 700 7083
mp 2581 7084 1742
mp 7076 7081 7085
mp 6779 7086 1742
mp 1205 7072 7087
mp 302 1742 7088
intro 7089
* 17 1421
s 7091
+ 7092 1
s 6
* 7094 127
s 7095
= 7093 7096
imp 7097 89
all 7098
imp 7099 89
* 1 7096
+ 7101 7091
= 341 7102
imp 7103 89
all 7104
imp 7105 89
imp 7106 89
imp 7100 7107
imp 7108 89
subst 1479 5 700 1742 4401
* 3295 127
s 7111
= 1424 7112
imp 7113 89
all 7114
imp 7115 89
* 1 7112
+ 7117 1422
= 341 7118
imp 7119 89
all 7120
imp 7121 89
imp 7122 89
imp 7116 7123
imp 7124 89
* 2072 112
s 7126
= 7 7127
imp 7128 89
all 7129
imp 7130 89
* 1 7127
+ 7132 5
= 127 7133
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
imp 7131 7138
imp 7139 89
= 3282 7127
imp 7141 89
all 7142
imp 7143 89
+ 7132 700
= 127 7145
imp 7146 89
all 7147
imp 7148 89
imp 7149 89
imp 7144 7150
imp 7151 89
+ 2072 1
* 2636 127
s 7154
= 7153 7155
imp 7156 89
all 7157
imp 7158 89
* 1 7155
+ 7160 847
= 341 7161
imp 7162 89
all 7163
imp 7164 89
imp 7165 89
imp 7159 7166
imp 7167 89
= 7 7155
imp 7169 89
all 7170
imp 7171 89
+ 7160 5
= 341 7173
imp 7174 89
all 7175
imp 7176 89
imp 7177 89
imp 7172 7178
imp 7179 89
= 700 1
imp 7180 7181
imp 7168 7182
* 3227 341
s 7184
= 169 7185
imp 7186 89
all 7187
imp 7188 89
* 1 7185
+ 7190 17
= 263 7191
imp 7192 89
all 7193
imp 7194 89
imp 7195 89
imp 7189 7196
imp 7197 89
= 7 7185
imp 7199 89
all 7200
imp 7201 89
+ 7190 5
= 263 7203
imp 7204 89
all 7205
imp 7206 89
imp 7207 89
imp 7202 7208
imp 7209 89
imp 7210 104
imp 7198 7211
all 7212
= 169 6857
imp 7214 89
all 7215
imp 7216 89
+ 6862 17
= 700 7218
imp 7219 89
all 7220
imp 7221 89
imp 7222 89
imp 7217 7223
imp 7224 89
imp 6870 104
imp 7225 7226
all 7227
all 7228
= 847 644
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
imp 642 7234
imp 7235 89
= 847 793
imp 7237 89
all 7238
imp 7239 89
imp 7240 89
imp 792 7241
imp 7242 89
imp 7243 104
imp 7236 7244
all 7245
all 7246
all 7247
spec 806 112 1742
spec 7248 17 7249
spec 7229 700 7250
spec 7213 263 7251
spec 7183 1 7252
* 2072 341
s 7254
= 3282 7255
imp 7256 89
all 7257
imp 7258 89
* 1 7255
+ 7260 700
= 263 7261
imp 7262 89
all 7263
imp 7264 89
imp 7265 89
imp 7259 7266
imp 7267 89
= 7153 2072
imp 7269 89
all 7270
imp 7271 89
+ 2636 1
= 7273 2636
imp 7274 89
all 7275
imp 7276 89
* 2636 263
s 7278
= 7 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 5
= 700 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
imp 7292 7180
imp 7277 7293
spec 6840 700 1742
spec 7294 263 7295
spec 92 1559 1742
mp 7272 7296 7297
mp 7268 7298 1742
mp 7152 7253 7299
= 169 607
imp 7301 89
all 7302
imp 7303 89
* 1 607
+ 7305 17
= 341 7306
imp 7307 89
all 7308
imp 7309 89
imp 7310 89
imp 7304 7311
imp 7312 89
subst 7313 5 700 1742 1742
mp 7140 7300 7314
subst 7125 263 1 7315 1742
subst 7109 700 5 7110 7316
mp 302 1742 7317
intro 7318
mp 6779 7090 7319
intro 7320
dne 7321
intro 7322
intro 7323
gen 7324
gen 7325
mp 3138 1742 7326
mp 6570 7327 1742
intro 7328
mp 6573 6777 7329
intro 7330
mp 6576 6736 7331
intro 7332
mp 6734 6735 7333
intro 7334
intro 7335
mp 6599 1742 1742
intro 7337
intro 7338
mp 6601 1742 7339
intro 7340
dne 7341
mp 6599 7336 7342
intro 7343
mp 6570 1742 1742
intro 7345
intro 7346
mp 6601 1742 7347
intro 7348
dne 7349
mp 6570 7344 7350
intro 7351
mp 6602 7352 1742
mp 6700 1742 7353
intro 7354
gen 7355
mp 6604 1742 7356
intro 7357
dne 7358
mp 6673 1742 7359
intro 7360
gen 7361
mp 6607 6646 7362
intro 7363
dne 7364
intro 7365
mp 324 1742 1742
intro 7367
intro 7368
mp 933 1742 7369
intro 7370
dne 7371
mp 324 7366 7372
intro 7373
mp 932 1742 1742
intro 7375
intro 7376
mp 933 1742 7377
intro 7378
dne 7379
mp 932 7374 7380
intro 7381
mp 934 1742 1742
intro 7383
intro 7384
mp 936 1742 7385
intro 7386
dne 7387
mp 934 7382 7388
intro 7389
mp 936 1742 6281
intro 7391
dne 7392
mp 262 7390 7393
intro 7394
mp 937 7395 1742
mp 6582 1742 7396
intro 7397
gen 7398
mp 939 1742 7399
intro 7400
dne 7401
mp 6555 1742 7402
intro 7403
gen 7404
mp 942 1742 7405
intro 7406
dne 7407
intro 7408
gen 7409
gen 7410
gen 7411
mp 986 6528 7412
intro 7413
* 307 700
s 7415
= 7 7416
imp 7417 89
all 7418
imp 7419 89
* 1 7416
+ 7421 5
= 847 7422
imp 7423 89
all 7424
imp 7425 89
imp 7426 89
imp 7420 7427
imp 7428 89
imp 7429 89
all 7430
imp 888 89
all 7432
imp 7433 89
= 1421 275
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
imp 273 7439
imp 7440 89
imp 7441 89
all 7442
imp 7443 89
all 7444
spec 522 263 1742
spec 7445 341 7446
spec 7434 5 7447
= 169 7416
imp 7449 89
all 7450
imp 7451 89
+ 7421 17
= 847 7453
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
imp 7452 7458
imp 7459 89
* 309 847
s 7461
= 7 7462
imp 7463 89
all 7464
imp 7465 89
* 1 7462
+ 7467 5
= 283 7468
imp 7469 89
all 7470
imp 7471 89
imp 7472 89
imp 7466 7473
imp 7474 89
* 309 263
s 7476
= 169 7477
imp 7478 89
all 7479
imp 7480 89
* 1 7477
+ 7482 17
= 700 7483
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7481 7488
imp 7489 89
= 7 7477
imp 7491 89
all 7492
imp 7493 89
+ 7482 5
= 700 7495
imp 7496 89
all 7497
imp 7498 89
imp 7499 89
imp 7494 7500
imp 7501 89
imp 7502 104
imp 7490 7503
* 740 700
s 7505
= 169 7506
imp 7507 89
all 7508
imp 7509 89
* 1 7506
+ 7511 17
= 847 7512
imp 7513 89
all 7514
imp 7515 89
imp 7516 89
imp 7510 7517
imp 7518 89
= 7 7506
imp 7520 89
all 7521
imp 7522 89
+ 7511 5
= 847 7524
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
imp 7523 7529
imp 7530 89
imp 7531 104
imp 7519 7532
all 7533
* 307 847
s 7535
= 169 7536
imp 7537 89
all 7538
imp 7539 89
* 1 7536
+ 7541 17
= 283 7542
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 7540 7547
imp 7548 89
= 7 7536
imp 7550 89
all 7551
imp 7552 89
+ 7541 5
= 283 7554
imp 7555 89
all 7556
imp 7557 89
imp 7558 89
imp 7553 7559
imp 7560 89
imp 7561 104
imp 7549 7562
all 7563
all 7564
= 1421 644
imp 7566 89
all 7567
imp 7568 89
imp 7569 89
imp 642 7570
imp 7571 89
= 1421 793
imp 7573 89
all 7574
imp 7575 89
imp 7576 89
imp 792 7577
imp 7578 89
imp 7579 104
imp 7572 7580
all 7581
all 7582
all 7583
spec 806 341 1742
spec 7584 127 7585
spec 7565 17 7586
spec 7534 1 7587
spec 7504 5 7588
= 739 341
imp 7590 89
all 7591
imp 7592 89
imp 7475 7502
imp 7593 7594
imp 267 6937
all 7596
spec 7597 17 1742
spec 7595 1 7598
mp 3767 7599 1742
mp 7429 7600 1742
mp 6002 7589 7601
mp 6169 7602 1742
subst 7475 1 5 7603 1742
mp 7460 1742 7604
intro 7605
gen 7606
mp 7431 7448 7607
intro 7608
dne 7609
intro 7610
intro 7611
intro 7612
gen 7613
gen 7614
gen 7615
gen 7616
gen 7617
gen 7618
gen 7619
mp 913 7414 7620
intro 7621
imp 550 471
imp 380 7623
all 7624
+ 341 17
+ 7626 1
= 7627 5
imp 7628 89
all 7629
imp 7630 89
imp 7631 89
imp 7625 7632
imp 7633 89
imp 7634 89
imp 380 7635
imp 7636 89
imp 7637 89
all 7638
+ 263 112
+ 7640 1
= 7641 5
imp 7642 89
all 7643
imp 7644 89
imp 7645 89
imp 474 7646
imp 7647 89
imp 7648 89
imp 380 7649
imp 7650 89
imp 7651 89
all 7652
imp 7653 89
spec 484 113 1742
spec 7654 5 7655
imp 888 282
imp 1066 7657
all 7658
all 7659
imp 7660 89
imp 1136 7661
imp 7662 89
imp 7663 89
all 7664
imp 7665 89
imp 7666 89
all 7667
imp 7668 89
imp 856 826
imp 267 7670
all 7671
all 7672
imp 7673 89
all 7674
imp 2759 471
imp 380 7676
all 7677
imp 888 826
imp 1066 7679
all 7680
all 7681
imp 7682 89
all 7683
imp 7684 89
imp 2274 7685
imp 7678 7686
imp 380 7687
imp 6936 826
imp 693 7689
all 7690
all 7691
imp 7692 89
all 7693
imp 7694 89
imp 2453 7695
imp 474 7696
imp 380 7697
all 7698
= 1306 702
imp 7700 89
all 7701
imp 7702 89
imp 7703 89
imp 699 7704
imp 7705 89
imp 7706 826
imp 693 7707
all 7708
all 7709
imp 7710 89
all 7711
imp 7712 89
imp 2463 7713
imp 474 7714
imp 380 7715
all 7716
all 7717
spec 839 127 1742
spec 7718 112 7719
spec 7699 17 7720
spec 7688 1 7721
mp 380 7722 1742
mp 7625 7723 1742
= 1285 7626
imp 7725 89
all 7726
imp 7727 89
= 1341 7640
imp 7729 89
all 7730
imp 7731 89
imp 7645 2274
imp 7732 7733
= 1673 17
imp 7735 89
all 7736
imp 7737 89
imp 108 2453
imp 7738 7739
all 7740
spec 125 127 1742
spec 7741 5324 7742
spec 7734 1 7743
= 5324 5324
spec 7726 5 1742
refl 5324
law 7747
mp 7745 7746 7748
intro 7749
mp 7728 7744 7750
mp 7631 7751 1742
mp 1881 7724 7752
imp 6936 282
imp 1205 7754
all 7755
all 7756
imp 7757 89
imp 1499 7758
imp 7759 89
imp 7760 89
all 7761
imp 7762 89
imp 7763 89
all 7764
imp 7765 89
s 3401
= 739 7767
imp 7768 89
all 7769
imp 7770 89
* 1 7767
+ 7772 127
= 5 7773
imp 7774 89
all 7775
imp 7776 89
imp 7777 89
imp 7771 7778
imp 7779 89
= 127 6588
imp 7781 89
all 7782
imp 7783 89
imp 7784 89
imp 6586 7785
imp 7786 89
= 112 6588
imp 7788 89
all 7789
imp 7790 89
imp 7791 89
imp 6586 7792
imp 7793 89
imp 7787 7794
imp 1066 7795
all 7796
all 7797
imp 7798 89
imp 7780 7799
imp 7800 89
imp 7801 89
all 7802
imp 2759 598
imp 380 7804
all 7805
= 8 263
imp 7807 89
all 7808
imp 7809 89
imp 7810 679
imp 380 7811
all 7812
* 944 127
s 7814
= 169 7815
imp 7816 89
all 7817
imp 7818 89
* 1 7815
+ 7820 17
= 5 7821
imp 7822 89
all 7823
imp 7824 89
imp 7825 89
imp 7819 7826
imp 7827 89
= 341 702
imp 7829 89
all 7830
imp 7831 89
imp 7832 89
imp 699 7833
imp 7834 89
imp 7835 716
imp 1205 7836
all 7837
all 7838
imp 7839 89
imp 7828 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 467 7845
imp 7813 7846
imp 675 7847
imp 467 554
imp 380 7849
all 7850
= 5 6162
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 6161 7856
imp 7857 89
= 263 849
imp 7859 89
all 7860
imp 7861 89
imp 7862 89
imp 846 7863
imp 7864 89
= 112 849
imp 7866 89
all 7867
imp 7868 89
imp 7869 89
imp 846 7870
imp 7871 89
imp 7865 7872
imp 693 7873
all 7874
all 7875
imp 7876 89
imp 7858 7877
imp 7878 89
imp 7879 89
all 7880
imp 7881 89
imp 550 7882
imp 7851 7883
imp 546 7884
all 7885
spec 732 1 1742
spec 731 5 7887
spec 7886 112 7888
spec 7848 17 7889
mp 439 7890 1742
mp 7806 7891 1742
= 7641 17
imp 7893 89
all 7894
imp 7895 89
= 113 7640
imp 7897 89
all 7898
imp 7899 89
+ 700 127
= 128 7901
imp 7902 89
all 7903
imp 7904 89
+ 7901 1
= 7906 5
imp 7907 89
all 7908
imp 7909 89
imp 7910 811
imp 7905 7911
imp 108 1881
imp 2430 7913
all 7914
spec 125 17 1742
spec 7915 7626 7916
spec 7912 5 7917
+ 17 341
= 7919 7626
spec 7898 341 1742
spec 5277 341 5278
mp 7920 7921 7922
intro 7923
mp 7900 7918 7924
mp 7896 7925 1742
mp 117 7892 7926
imp 6959 282
imp 1555 7928
all 7929
all 7930
imp 7931 89
imp 3922 7932
imp 7933 89
imp 7934 89
all 7935
imp 7936 89
imp 7937 89
all 7938
imp 7939 89
spec 7938 1 1742
imp 888 7794
imp 1066 7942
all 7943
all 7944
imp 7945 89
imp 7780 7946
imp 7947 89
spec 7761 17 1742
mp 7780 1742 1742
= 341 6863
imp 7951 89
all 7952
imp 7953 89
imp 7954 89
imp 6861 7955
imp 7956 89
= 127 6863
imp 7958 89
all 7959
imp 7960 89
imp 7961 89
imp 6861 7962
imp 7963 89
imp 7957 7964
imp 6048 7965
= 341 849
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
imp 846 7971
imp 7972 89
imp 7865 7973
imp 1555 7974
all 7975
spec 7976 5 1742
spec 7966 1 7977
mp 1066 7978 1742
* 307 283
s 7980
= 7 7981
imp 7982 89
all 7983
imp 7984 89
* 1 7981
+ 7986 5
= 1421 7987
imp 7988 89
all 7989
imp 7990 89
imp 7991 89
imp 7985 7992
imp 7993 89
imp 7994 7957
imp 6048 7995
imp 6959 7865
imp 1555 7997
all 7998
spec 7999 5 1742
spec 7996 1 8000
mp 1066 8001 1742
mp 888 8002 1742
mp 7787 7979 8003
intro 8004
intro 8005
gen 8006
gen 8007
mp 7945 7950 8008
intro 8009
mp 7948 7949 8010
intro 8011
mp 7763 7941 8012
intro 8013
intro 8014
mp 7798 1742 1742
intro 8016
intro 8017
mp 7800 1742 8018
intro 8019
dne 8020
mp 7798 8015 8021
intro 8022
intro 7950
intro 8024
mp 7800 1742 8025
intro 8026
dne 8027
mp 7780 8023 8028
intro 8029
mp 7801 8030 1742
mp 7940 1742 8031
intro 8032
gen 8033
mp 7803 7927 8034
intro 8035
dne 8036
mp 7766 1742 8037
intro 8038
gen 8039
mp 7675 7753 8040
intro 8041
dne 8042
intro 8043
mp 7631 1742 1742
intro 8045
intro 8046
mp 7633 1742 8047
intro 8048
dne 8049
mp 7631 8044 8050
intro 8051
mp 7625 1742 1742
intro 8053
intro 8054
mp 7633 1742 8055
intro 8056
dne 8057
mp 7625 8052 8058
intro 8059
mp 7634 1742 1742
intro 8061
intro 8062
mp 7636 1742 8063
intro 8064
dne 8065
mp 7634 8060 8066
intro 8067
mp 380 1742 1742
intro 8069
intro 8070
mp 7636 1742 8071
intro 8072
dne 8073
mp 380 8068 8074
intro 8075
mp 7637 8076 1742
mp 7669 1742 8077
intro 8078
gen 8079
mp 7639 7656 8080
intro 8081
dne 8082
gen 8083
gen 8084
gen 8085
gen 8086
mp 873 7622 8087
intro 8088
imp 856 7794
imp 1984 8090
all 8091
all 8092
imp 8093 89
all 8094
imp 8095 89
imp 467 8096
all 8097
spec 8097 5 1742
mp 1763 8099 1967
intro 8100
= 169 309
imp 8102 89
all 8103
imp 8104 89
imp 8105 8090
all 8106
all 8107
imp 8108 89
all 8109
imp 8110 89
imp 605 8111
imp 8097 8112
all 8113
= 2 17
imp 8115 89
all 8116
imp 8117 89
imp 399 827
all 8119
all 8120
imp 8121 89
all 8122
imp 8123 89
imp 8118 8124
ind 8097
= 0 275
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
imp 273 8131
imp 8132 89
imp 6595 8133
imp 399 8134
all 8135
all 8136
spec 8122 0 1742
= 308 0
imp 8139 89
all 8140
imp 8141 89
imp 97 1994
imp 8142 8143
spec 2970 0 2972
spec 8144 5 8145
mp 399 8146 1742
mp 8118 8147 4104
mp 4084 4085 8148
intro 8149
dne 8150
intro 8151
intro 8152
gen 8153
gen 8154
mp 8137 8138 8155
intro 8156
intro 8157
mp 8125 8126 8158
mp 467 1742 1742
= 169 740
imp 8161 89
all 8162
imp 8163 89
imp 888 716
imp 8164 8165
all 8166
all 8167
imp 8168 89
all 8169
imp 8170 89
imp 6870 89
all 8172
imp 856 89
all 8174
imp 8175 89
= 283 275
imp 8177 89
all 8178
imp 8179 89
imp 8180 89
imp 273 8181
imp 8182 89
imp 8183 89
all 8184
imp 8185 89
all 8186
spec 522 341 1742
spec 8187 127 8188
spec 8176 5 8189
imp 6936 7872
imp 948 8191
all 8192
all 8193
imp 8194 89
all 8195
imp 8196 89
* 309 341
s 8198
= 169 8199
imp 8200 89
all 8201
imp 8202 89
* 1 8199
+ 8204 17
= 5 8205
imp 8206 89
all 8207
imp 8208 89
imp 8209 89
imp 8203 8210
imp 8211 89
imp 7973 7872
imp 267 8213
all 8214
all 8215
imp 8216 89
imp 8212 8217
imp 8218 89
imp 8219 89
all 8220
= 59 263
imp 8222 89
all 8223
imp 8224 89
imp 2759 8225
imp 380 8226
all 8227
* 740 263
s 8229
= 169 8230
imp 8231 89
all 8232
imp 8233 89
* 1 8230
+ 8235 17
= 5 8236
imp 8237 89
all 8238
imp 8239 89
imp 8240 89
imp 8234 8241
imp 8242 89
= 263 881
imp 8244 89
all 8245
imp 8246 89
imp 8247 89
imp 879 8248
imp 8249 89
= 112 881
imp 8251 89
all 8252
imp 8253 89
imp 8254 89
imp 879 8255
imp 8256 89
imp 8250 8257
imp 1066 8258
all 8259
all 8260
imp 8261 89
imp 8243 8262
imp 8263 89
imp 8264 89
all 8265
imp 8266 89
imp 2759 8267
imp 8228 8268
imp 1266 8269
= 59 700
imp 8271 89
all 8272
imp 8273 89
imp 467 8274
imp 380 8275
all 8276
= 5 7453
imp 8278 89
all 8279
imp 8280 89
imp 8281 89
imp 7452 8282
imp 8283 89
= 700 6929
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
imp 6927 8289
imp 8290 89
= 112 6929
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
imp 6927 8296
imp 8297 89
imp 8291 8298
imp 693 8299
all 8300
all 8301
imp 8302 89
imp 8284 8303
imp 8304 89
imp 8305 89
all 8306
imp 8307 89
imp 7810 8308
imp 8277 8309
imp 3169 8310
all 8311
= 847 702
imp 8313 89
all 8314
imp 8315 89
imp 8316 89
imp 699 8317
imp 8318 89
imp 8319 716
imp 693 8320
all 8321
all 8322
imp 8323 89
imp 689 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
imp 467 8329
imp 682 8330
imp 675 8331
all 8332
all 8333
spec 732 5 1742
spec 8334 112 8335
spec 8312 17 8336
spec 8270 1 8337
mp 546 8338 1742
= 8 700
imp 8340 89
all 8341
imp 8342 89
imp 8343 8225
imp 380 8344
spec 8345 1 1742
mp 380 8346 1742
= 128 263
imp 8348 89
all 8349
imp 8350 89
= 25 341
imp 8352 89
all 8353
imp 8354 89
imp 1881 108
imp 8355 8356
spec 125 1 1742
spec 124 112 8358
spec 8357 341 8359
mp 550 8360 1742
mp 8351 8361 1742
mp 7810 8347 8362
intro 8363
intro 8364
gen 8365
mp 557 8339 8366
= 1673 127
imp 8368 89
all 8369
imp 8370 89
imp 2463 108
imp 7076 8372
spec 124 263 8358
spec 8373 112 8374
* 309 700
s 8376
= 7 8377
imp 8378 89
all 8379
imp 8380 89
* 1 8377
+ 8382 5
= 847 8383
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
imp 8381 8388
imp 8389 89
= 8 847
imp 8391 89
all 8392
imp 8393 89
imp 8390 8394
= 8 283
imp 8396 89
all 8397
imp 8398 89
imp 888 8399
all 8400
= 8 1421
imp 8402 89
all 8403
imp 8404 89
imp 7441 8405
all 8406
all 8407
spec 737 263 1742
spec 8408 341 8409
spec 8401 17 8410
spec 8395 1 8411
mp 6870 8412 1742
mp 8343 8375 8413
mp 8371 8414 1742
mp 550 8367 8415
imp 6959 8257
imp 2524 8417
all 8418
all 8419
imp 8420 89
all 8421
imp 8422 89
spec 8421 1 1742
= 5 341
imp 8425 89
= 308 700
imp 8427 89
all 8428
imp 8429 89
= 263 7554
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
imp 7553 8435
imp 8436 89
= 127 7554
imp 8438 89
all 8439
imp 8440 89
imp 8441 89
imp 7553 8442
imp 8443 89
imp 8437 8444
imp 8430 8445
= 341 6929
imp 8447 89
all 8448
imp 8449 89
imp 8450 89
imp 6927 8451
imp 8452 89
imp 8291 8453
imp 1205 8454
all 8455
spec 8456 5 1742
spec 8446 1 8457
mp 267 8458 1742
* 307 1421
s 8460
= 7 8461
imp 8462 89
all 8463
imp 8464 89
* 1 8461
+ 8466 5
= 1306 8467
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
imp 8465 8472
imp 8473 89
imp 8474 8437
imp 8430 8475
imp 6983 8291
imp 1205 8477
all 8478
spec 8479 5 1742
spec 8476 1 8480
mp 267 8481 1742
mp 6936 8482 1742
mp 7973 8459 8483
intro 8484
= 25 263
imp 8486 89
all 8487
imp 8488 89
spec 7079 341 7080
spec 7082 341 7083
mp 948 8491 1742
mp 8489 8490 8492
mp 8426 8493 1742
mp 267 8485 8494
mp 7872 1742 8495
intro 8496
* 6 847
s 8498
= 169 8499
imp 8500 89
all 8501
imp 8502 89
* 1 8499
+ 8504 17
= 127 8505
imp 8506 89
all 8507
imp 8508 89
imp 8509 89
imp 8503 8510
imp 8511 89
subst 1479 5 341 1742 4401
* 944 283
s 8514
= 7 8515
imp 8516 89
all 8517
imp 8518 89
* 1 8515
+ 8520 5
= 1421 8521
imp 8522 89
all 8523
imp 8524 89
imp 8525 89
imp 8519 8526
imp 8527 89
* 1559 847
s 8529
= 7 8530
imp 8531 89
all 8532
imp 8533 89
* 1 8530
+ 8535 5
= 127 8536
imp 8537 89
all 8538
imp 8539 89
imp 8540 89
imp 8534 8541
imp 8542 89
= 739 8515
imp 8544 89
all 8545
imp 8546 89
+ 8520 127
= 1421 8548
imp 8549 89
all 8550
imp 8551 89
imp 8552 89
imp 8547 8553
imp 8554 89
* 1559 1421
s 8556
= 1487 8557
imp 8558 89
all 8559
imp 8560 89
* 1 8557
+ 8562 341
= 1306 8563
imp 8564 89
all 8565
imp 8566 89
imp 8567 89
imp 8561 8568
imp 8569 89
= 7 8557
imp 8571 89
all 8572
imp 8573 89
+ 8562 5
= 1306 8575
imp 8576 89
all 8577
imp 8578 89
imp 8579 89
imp 8574 8580
imp 8581 89
imp 8582 5761
imp 8570 8583
* 2072 1306
s 8585
= 169 8586
imp 8587 89
all 8588
imp 8589 89
* 1 8586
+ 8591 17
= 1592 8592
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
imp 8590 8597
imp 8598 89
= 7 8586
imp 8600 89
all 8601
imp 8602 89
+ 8591 5
= 1592 8604
imp 8605 89
all 8606
imp 8607 89
imp 8608 89
imp 8603 8609
imp 8610 89
imp 8611 104
imp 8599 8612
all 8613
* 307 1592
s 8615
= 169 8616
imp 8617 89
all 8618
imp 8619 89
* 1 8616
+ 8621 17
= 1679 8622
imp 8623 89
all 8624
imp 8625 89
imp 8626 89
imp 8620 8627
imp 8628 89
= 7 8616
imp 8630 89
all 8631
imp 8632 89
+ 8621 5
= 1679 8634
imp 8635 89
all 8636
imp 8637 89
imp 8638 89
imp 8633 8639
imp 8640 89
imp 8641 104
imp 8629 8642
all 8643
all 8644
= 1897 644
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
imp 642 8650
imp 8651 89
= 1897 793
imp 8653 89
all 8654
imp 8655 89
imp 8656 89
imp 792 8657
imp 8658 89
imp 8659 104
imp 8652 8660
all 8661
all 8662
all 8663
spec 806 283 1742
spec 8664 847 8665
spec 8645 341 8666
spec 8614 112 8667
spec 8584 1 8668
mp 8555 8669 1742
mp 8528 8670 1742
subst 8543 112 1 8671 1742
intro 8672
* 6 1421
s 8674
= 169 8675
imp 8676 89
all 8677
imp 8678 89
* 1 8675
+ 8680 17
= 1306 8681
imp 8682 89
all 8683
imp 8684 89
imp 8685 89
imp 8679 8686
imp 8687 89
= 1 263
refl 341
law 8690
subst 8689 341 5 8513 8691
subst 8688 5 341 8692 1742
mp 8528 8673 8693
subst 8512 341 5 8513 8694
mp 7872 1742 8695
intro 8696
mp 8426 8497 8697
intro 8698
dne 8699
intro 8700
intro 8701
gen 8702
gen 8703
mp 8194 8424 8704
intro 8705
intro 8706
mp 8216 1742 1742
intro 8708
intro 8709
mp 8218 1742 8710
intro 8711
dne 8712
mp 8216 8707 8713
intro 8714
mp 8212 1742 1742
intro 8716
intro 8717
mp 8218 1742 8718
intro 8719
dne 8720
mp 8212 8715 8721
intro 8722
mp 8219 8723 1742
mp 8423 1742 8724
intro 8725
gen 8726
mp 8221 8416 8727
intro 8728
dne 8729
mp 8197 1742 8730
intro 8731
gen 8732
mp 8173 8190 8733
intro 8734
dne 8735
mp 8171 1742 8736
intro 8737
gen 8738
mp 8095 8160 8739
intro 8740
dne 8741
intro 8742
= 25 168
imp 8744 89
all 8745
imp 8746 89
imp 186 108
imp 8747 8748
spec 124 193 8358
spec 8749 17 8750
spec 102 1 1742
mp 102 8751 8752
mp 605 8753 1742
mp 467 8743 8754
intro 8755
intro 8756
gen 8757
mp 8114 8159 8758
mp 8098 8101 8759
intro 8760
intro 8761
intro 8762
gen 8763
gen 8764
gen 8765
gen 8766
mp 840 8089 8767
intro 8768
+ 652 5
= 8770 341
imp 8771 89
all 8772
imp 8773 89
imp 8774 89
imp 792 8775
imp 8776 89
+ 652 17
= 8778 341
imp 8779 89
all 8780
imp 8781 89
imp 8782 89
imp 642 8783
imp 8784 89
= 308 8199
imp 8786 89
all 8787
imp 8788 89
* 8199 1
+ 8790 112
= 8791 263
imp 8792 89
all 8793
imp 8794 89
imp 8795 89
imp 8789 8796
imp 8797 89
= 7 8199
imp 8799 89
all 8800
imp 8801 89
+ 8790 5
= 8803 263
imp 8804 89
all 8805
imp 8806 89
imp 8807 89
imp 8802 8808
imp 8809 89
imp 8810 5624
imp 8798 8811
* 8230 1
+ 8813 17
= 8814 700
imp 8815 89
all 8816
imp 8817 89
imp 8818 89
imp 8234 8819
imp 8820 89
= 7 8230
imp 8822 89
all 8823
imp 8824 89
+ 8813 5
= 8826 700
imp 8827 89
all 8828
imp 8829 89
imp 8830 89
imp 8825 8831
imp 8832 89
imp 8833 104
imp 8821 8834
all 8835
= 763 847
imp 8837 89
all 8838
imp 8839 89
imp 8840 89
imp 762 8841
imp 8842 89
= 491 847
imp 8844 89
all 8845
imp 8846 89
imp 8847 89
imp 489 8848
imp 8849 89
imp 8850 104
imp 8843 8851
all 8852
all 8853
spec 782 127 1742
spec 8854 268 8855
spec 8836 5 8856
spec 8812 1 8857
+ 8204 5
= 263 8859
imp 8860 89
all 8861
imp 8862 89
imp 8863 89
imp 8802 8864
imp 8865 89
imp 8866 8810
* 695 1
+ 8868 5
= 8869 700
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
imp 699 8874
imp 8875 89
imp 709 8876
all 8877
= 847 275
imp 8879 89
all 8880
imp 8881 89
imp 8882 89
imp 273 8883
imp 8884 89
= 505 847
imp 8886 89
all 8887
imp 8888 89
imp 8889 89
imp 273 8890
imp 8891 89
imp 8885 8892
all 8893
all 8894
spec 787 127 1742
spec 8895 112 8896
spec 8878 17 8897
spec 8867 5 8898
mp 651 8899 1742
mp 8785 8858 8900
spec 8867 1 8898
mp 800 8902 1742
mp 8777 8901 8903
intro 8904
intro 8905
gen 8906
gen 8907
gen 8908
gen 8909
gen 8910
mp 807 8769 8911
intro 8912
mp 273 1742 1742
intro 8914
intro 8915
mp 281 1742 8916
intro 8917
dne 8918
mp 273 1742 8919
mp 279 1742 1742
intro 8921
intro 8922
mp 281 1742 8923
intro 8924
dne 8925
spec 8780 1 1742
* 610 5
+ 8928 17
= 8929 1
= 1 341
refl 127
law 8932
subst 8931 127 275 1742 8933
= 8929 42
= 652 643
spec 66 269 1742
spec 8936 1 8937
refl 505
law 8939
subst 8935 504 274 8938 8940
subst 8930 275 127 8934 8941
mp 506 8927 8942
intro 8943
mp 8782 1742 8944
intro 8945
gen 8946
mp 278 8926 8947
intro 8948
dne 8949
mp 509 8920 8950
intro 8951
intro 8952
gen 8953
gen 8954
gen 8955
gen 8956
mp 788 8913 8957
intro 8958
imp 749 89
all 8960
+ 310 17
= 745 8962
= 3655 5276
= 127 112
imp 8964 8965
= 5256 13
= 341 5
imp 8967 8968
all 8969
spec 46 112 1742
spec 8970 17 8971
spec 8966 310 8972
+ 5861 127
= 8974 1
= 263 1
* 740 1
+ 8977 112
+ 5861 112
= 8978 8979
imp 467 5624
imp 121 8981
spec 214 5 1742
spec 8982 1 8983
= 308 740
imp 8985 89
all 8986
imp 8987 89
= 739 944
imp 8989 89
all 8990
imp 8991 89
+ 1086 112
= 8993 263
+ 8977 127
= 8995 263
imp 8996 204
imp 8994 8997
imp 8992 8998
= 1487 1559
imp 9000 89
all 9001
imp 9002 89
+ 1209 127
= 9004 700
* 944 1
+ 9006 341
= 9007 700
imp 9008 204
imp 9005 9009
imp 9003 9010
all 9011
= 3222 2072
imp 9013 89
all 9014
imp 9015 89
+ 1560 341
= 9017 847
* 1559 1
+ 9019 17
= 9020 847
imp 9021 204
imp 9018 9022
imp 9016 9023
all 9024
all 9025
= 739 2636
imp 9027 89
all 9028
imp 9029 89
+ 2073 112
= 9031 283
* 2072 1
+ 9033 17
= 9034 283
imp 9035 204
imp 9032 9036
imp 9030 9037
all 9038
all 9039
all 9040
= 745 1421
= 748 1421
imp 9043 204
imp 9042 9044
imp 744 9045
all 9046
all 9047
all 9048
all 9049
spec 757 341 1742
spec 9050 127 9051
spec 9041 17 9052
spec 9026 112 9053
spec 9012 1 9054
spec 8999 5 9055
mp 8988 9056 1742
mp 749 9057 1742
mp 746 9058 1742
mp 108 8984 9059
= 1487 944
imp 9061 89
all 9062
imp 9063 89
= 8974 263
= 8978 263
imp 9066 467
imp 9065 9067
imp 9064 9068
= 3222 1559
imp 9070 89
all 9071
imp 9072 89
+ 1209 341
= 9074 700
+ 9006 127
= 9076 700
imp 9077 204
imp 9075 9078
imp 9073 9079
all 9080
= 3282 2072
imp 9082 89
all 9083
imp 9084 89
+ 1560 263
= 9086 847
imp 9087 9022
imp 9085 9088
all 9089
all 9090
spec 9041 112 9052
spec 9091 17 9092
spec 9081 5 9093
spec 9069 1 9094
mp 744 9095 1742
mp 746 9096 1742
mp 749 9097 1742
mp 204 9060 9098
subst 1479 5 1 9099 4401
subst 4283 1 5 9100 4285
refl 8962
law 9102
subst 8980 5 1 9101 9103
= 1 8993
refl 748
law 9106
subst 9105 748 341 1742 9107
subst 8976 748 8962 9104 9108
subst 8975 341 8962 9109 1742
mp 8963 8973 9110
mp 5760 1742 9111
intro 9112
gen 9113
mp 8961 1742 9114
intro 9115
dne 9116
mp 37 1742 9117
intro 9118
gen 9119
mp 766 1742 9120
intro 9121
dne 9122
intro 9123
mp 774 1742 1742
intro 9125
intro 9126
mp 776 1742 9127
intro 9128
dne 9129
mp 774 9124 9130
intro 9131
mp 489 1742 1742
intro 9133
intro 9134
mp 776 1742 9135
intro 9136
dne 9137
mp 489 9132 9138
intro 9139
mp 777 9140 1742
intro 9141
mp 767 1742 1742
intro 9143
intro 9144
mp 769 1742 9145
intro 9146
dne 9147
mp 767 9142 9148
intro 9149
mp 762 1742 1742
intro 9151
intro 9152
mp 769 1742 9153
intro 9154
dne 9155
mp 762 9150 9156
intro 9157
mp 770 9158 1742
intro 9159
intro 9160
gen 9161
gen 9162
gen 9163
gen 9164
mp 783 8959 9165
intro 9166
s 8974
+ 9168 1
= 9169 8974
imp 9170 89
all 9171
imp 9172 89
spec 181 745 1742
+ 8993 1
= 9175 8974
imp 9176 89
all 9177
imp 9178 89
= 9169 8993
imp 9180 89
all 9181
imp 9182 89
+ 6207 341
s 9184
+ 9185 1
+ 3702 127
= 9186 9187
imp 9188 89
all 9189
imp 9190 89
+ 9187 1
= 9192 5
imp 9193 89
all 9194
imp 9195 89
= 9186 5
imp 9197 89
all 9198
imp 9199 89
imp 9196 9200
imp 9191 9201
* 1559 127
+ 9203 263
s 9204
+ 9205 1
= 9206 17
imp 9207 89
all 9208
imp 9209 89
= 9206 5
imp 9211 89
all 9212
imp 9213 89
imp 108 9214
imp 9210 9215
all 9216
s 745
spec 125 9218 1742
spec 9217 748 9219
spec 9202 745 9220
+ 5861 740
+ 9222 1
= 9223 8993
imp 9224 89
all 9225
imp 9226 89
= 9169 9222
imp 9228 89
all 9229
imp 9230 89
+ 6207 944
= 9186 9232
imp 9233 89
all 9234
imp 9235 89
+ 9232 1
= 9237 5
imp 9238 89
all 9239
imp 9240 89
imp 9241 9200
imp 9236 9242
+ 310 309
spec 9217 9244 9219
spec 9243 748 9245
+ 5861 309
+ 9247 1
= 9248 9222
imp 9249 89
all 9250
imp 9251 89
= 9169 9247
imp 9253 89
all 9254
imp 9255 89
+ 6207 740
= 9186 9257
imp 9258 89
all 9259
imp 9260 89
+ 9257 1
= 9262 5
imp 9263 89
all 9264
imp 9265 89
imp 9266 9200
imp 9261 9267
+ 310 307
spec 9217 9269 9219
spec 9268 9244 9270
= 9218 9269
= 9168 1
imp 9273 9200
spec 110 9218 1742
spec 9274 9269 9275
= 1 9247
addS 310 112
law 9278
refl 9269
law 9280
subst 9277 9269 9218 9279 9281
mp 9272 9276 9282
mp 9256 9271 9283
+ 5861 1
= 9285 5861
imp 9286 89
all 9287
imp 9288 89
+ 6207 1
= 9290 6207
imp 9291 89
all 9292
imp 9293 89
+ 6207 5
= 9262 9295
imp 9296 89
all 9297
imp 9298 89
imp 3893 9299
imp 9294 9300
+ 9203 1
= 9302 9203
imp 9303 89
all 9304
imp 9305 89
+ 9203 17
+ 9307 1
+ 9203 5
= 9308 9309
imp 9310 89
all 9311
imp 9312 89
imp 108 9313
imp 9306 9314
all 9315
+ 7254 1
= 9317 112
imp 9318 89
all 9319
imp 9320 89
+ 7254 17
+ 9322 1
= 9323 135
imp 9324 89
all 9325
imp 9326 89
imp 108 9327
imp 9321 9328
all 9329
all 9330
spec 144 310 1742
spec 9331 310 9332
spec 9316 307 9333
spec 9301 309 9334
spec 92 310 1742
mp 9289 9335 9336
mp 744 9337 1742
mp 9252 9284 9338
mp 9231 9246 9339
+ 1086 1
= 9341 8993
imp 9342 89
all 9343
imp 9344 89
= 9223 1086
imp 9346 89
all 9347
imp 9348 89
= 9237 3702
imp 9350 89
all 9351
imp 9352 89
= 3703 5
imp 9354 89
all 9355
imp 9356 89
imp 9357 9241
imp 9353 9358
+ 9203 1559
+ 9360 1
= 9361 17
imp 9362 89
all 9363
imp 9364 89
= 9361 5
imp 9366 89
all 9367
imp 9368 89
imp 108 9369
imp 9365 9370
all 9371
spec 125 9244 1742
spec 9372 747 9373
spec 9359 748 9374
* 740 168
+ 9376 1
= 9377 1086
imp 9378 89
all 9379
imp 9380 89
= 9223 9376
imp 9382 89
all 9383
imp 9384 89
* 944 307
= 9237 9386
imp 9387 89
all 9388
imp 9389 89
+ 9386 1
= 9391 5
imp 9392 89
all 9393
imp 9394 89
imp 9395 9241
imp 9390 9396
* 309 6
spec 9372 9398 9373
spec 9397 747 9399
= 9244 9398
= 9222 1
imp 9402 9241
spec 110 9244 1742
spec 9403 9398 9404
= 1 9376
mulS 309 5
law 9407
refl 9398
law 9409
subst 9406 9398 9244 9408 9410
mp 9401 9405 9411
mp 9385 9400 9412
= 9391 1209
imp 9414 89
all 9415
imp 9416 89
imp 1994 9417
imp 6206 9418
= 3282 1559
imp 9420 89
all 9421
imp 9422 89
= 3713 1560
imp 9424 89
all 9425
imp 9426 89
imp 108 9427
imp 9423 9428
all 9429
= 7153 112
imp 9431 89
all 9432
imp 9433 89
* 2072 17
+ 9435 1
= 9436 148
imp 9437 89
all 9438
imp 9439 89
imp 108 9440
imp 9434 9441
all 9442
all 9443
spec 157 309 1742
spec 9444 309 9445
spec 9430 6 9446
spec 9419 1 9447
mp 6202 9448 6240
mp 186 9449 1742
mp 9381 9413 9450
mp 9349 9375 9451
= 748 748
spec 9343 17 1742
mp 9453 9454 9107
intro 9455
mp 9345 9452 9456
mp 9227 9340 9457
mp 9183 9221 9458
= 748 745
= 8993 1
imp 9461 9196
spec 110 748 1742
spec 9462 745 9463
= 1 8974
refl 745
law 9466
subst 9465 745 341 1742 9467
subst 9461 341 745 9468 1742
mp 9460 9464 9469
mp 9179 9459 9470
mp 9173 9174 9471
intro 9472
imp 204 89
spec 221 1 1742
spec 220 5 9475
mp 9474 9476 1742
mp 186 9473 9477
intro 9478
dne 9479
intro 9480
intro 9481
intro 9482
gen 9483
gen 9484
gen 9485
gen 9486
gen 9487
gen 9488
mp 758 9167 9489
intro 9490
+ 5 274
= 9492 127
spec 8353 274 1742
* 5 610
+ 17 9495
= 9496 1
spec 3010 274 3011
subst 9497 275 127 8934 9498
mp 9493 9494 9499
intro 9500
mp 8355 1742 9501
intro 9502
gen 9503
mp 278 8926 9504
intro 9505
dne 9506
intro 9507
gen 9508
gen 9509
gen 9510
gen 9511
mp 738 9491 9512
intro 9513
* 6 341
s 9515
* 9516 1
* 8199 17
s 9518
= 9517 9519
imp 9520 89
all 9521
imp 9522 89
imp 340 9523
all 9524
imp 9525 89
all 9526
imp 204 554
imp 380 9528
all 9529
* 6 263
s 9531
* 9532 1
* 6857 17
s 9534
= 9533 9535
imp 9536 89
all 9537
imp 9538 89
imp 605 9539
all 9540
imp 9541 89
all 9542
imp 9543 89
imp 9530 9544
imp 546 9545
spec 624 17 1742
spec 9546 5 9547
mp 675 9548 1742
mp 682 9549 1742
+ 8204 112
= 5 9551
imp 9552 89
all 9553
imp 9554 89
imp 9555 89
imp 8789 9556
imp 9557 89
imp 856 7872
imp 267 9559
all 9560
all 9561
imp 9562 89
imp 9558 9563
imp 9564 89
imp 9565 89
all 9566
imp 9567 89
s 8928
* 609 341
+ 9570 17
* 9569 9571
+ 341 9572
= 9573 644
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 642 9578
imp 9579 89
* 8230 112
s 9581
* 8229 700
+ 9583 127
* 9582 9584
+ 700 9585
= 9586 702
imp 9587 89
all 9588
imp 9589 89
imp 9590 89
imp 699 9591
imp 9592 89
imp 709 9593
imp 693 9594
all 9595
all 9596
imp 9597 89
imp 9580 9598
imp 9599 89
s 504
* 268 127
+ 9602 5
* 9601 9603
+ 127 9604
spec 9566 9605 1742
= 25 609
imp 9607 89
all 9608
imp 9609 89
imp 121 3879
spec 175 5 1742
spec 9611 268 9612
= 128 609
imp 9614 89
all 9615
imp 9616 89
= 113 341
imp 9618 89
all 9619
imp 9620 89
imp 1881 121
imp 9621 9622
imp 108 811
imp 2234 9624
all 9625
spec 125 5 1742
spec 9626 112 9627
spec 9623 268 9628
mp 1811 9629 1742
+ 3066 1
= 9631 609
imp 9632 89
all 9633
imp 9634 89
= 128 3066
imp 9636 89
all 9637
imp 9638 89
* 51 341
= 1285 9640
imp 9641 89
all 9642
imp 9643 89
+ 9640 1
= 9645 5
imp 9646 89
all 9647
imp 9648 89
imp 9649 1881
imp 9644 9650
spec 2905 2986 2906
spec 9651 268 9652
= 112 2986
imp 5761 1881
spec 110 112 1742
spec 9655 2986 9656
= 1 3066
spec 56 112 1742
refl 2986
law 9660
subst 9658 2986 112 9659 9661
mp 9654 9657 9662
mp 9639 9653 9663
= 128 127
imp 9665 89
all 9666
imp 9667 89
= 376 307
imp 9669 89
all 9670
imp 9671 89
= 376 309
imp 9673 89
all 9674
imp 9675 89
= 9645 310
imp 9677 89
all 9678
imp 9679 89
imp 1881 9680
imp 9676 9681
= 376 740
imp 9683 89
all 9684
imp 9685 89
+ 2975 1
= 9687 1086
imp 9688 89
all 9689
imp 9690 89
imp 108 9691
imp 9686 9692
all 9693
= 9687 148
imp 9695 89
all 9696
imp 9697 89
imp 108 9698
imp 675 9699
all 9700
all 9701
spec 157 51 1742
spec 9702 168 9703
spec 9694 112 9704
spec 9682 112 9705
spec 434 17 1742
mp 9672 9706 9707
spec 92 112 1742
mp 9668 9708 9709
mp 9635 9664 9710
mp 9617 9630 9711
mp 9610 9613 9712
mp 642 1742 9713
* 1 9603
+ 9715 127
* 9716 269
+ 9717 5
= 9605 9718
spec 9575 9716 1742
s 652
* 9721 9571
+ 341 9722
* 1 9571
+ 9724 341
* 9725 610
+ 9726 17
= 9723 9727
s 8790
* 8198 263
+ 9730 5
* 9729 9731
+ 263 9732
* 1 9731
+ 9734 263
* 9735 8199
+ 9736 5
= 9733 9737
all 9738
s 8813
* 8229 17
+ 9741 5
* 9740 9742
+ 17 9743
* 1 9742
+ 9745 17
* 9746 8230
+ 9747 5
= 9744 9748
all 9749
all 9750
spec 637 268 1742
spec 9751 127 9752
spec 9739 5 9753
spec 9728 1 9754
mp 9719 9720 9755
intro 9756
mp 9577 9714 9757
intro 9758
mp 9580 1742 9759
= 8868 9585
imp 9761 89
all 9762
imp 9763 89
* 7416 1
= 9765 5
imp 9766 89
all 9767
imp 9768 89
+ 847 5
= 9770 7453
imp 9771 89
all 9772
imp 9773 89
imp 9774 89
imp 7452 9775
imp 9776 89
imp 9769 9777
imp 7460 9778
+ 9730 112
* 9519 9780
= 169 7462
imp 9782 89
all 9783
imp 9784 89
+ 7467 17
= 283 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
* 7462 1
= 9794 5
imp 9795 89
all 9796
imp 9797 89
+ 283 5
= 9799 9786
imp 9800 89
all 9801
imp 9802 89
imp 9803 89
imp 9785 9804
imp 9805 89
imp 9798 9806
imp 9793 9807
all 9808
= 169 7981
imp 9810 89
all 9811
imp 9812 89
+ 7986 17
= 1421 9814
imp 9815 89
all 9816
imp 9817 89
imp 9818 89
imp 9813 9819
imp 9820 89
* 7981 1
= 9822 5
imp 9823 89
all 9824
imp 9825 89
+ 1421 5
= 9827 9814
imp 9828 89
all 9829
imp 9830 89
imp 9831 89
imp 9813 9832
imp 9833 89
imp 9826 9834
imp 9821 9835
all 9836
all 9837
= 1306 644
imp 9839 89
all 9840
imp 9841 89
imp 9842 89
imp 642 9843
imp 9844 89
+ 1306 5
= 9846 644
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 642 9851
imp 9852 89
imp 656 9853
imp 9845 9854
all 9855
all 9856
all 9857
spec 670 263 1742
spec 9858 341 9859
spec 9838 5 9860
spec 9809 1 9861
spec 9779 9781 9862
mp 709 9863 1742
= 8868 9582
imp 9865 89
all 9866
imp 9867 89
* 944 700
s 9869
* 9870 127
s 9871
= 9765 9872
imp 9873 89
all 9874
imp 9875 89
* 9872 5
= 9765 9877
imp 9878 89
all 9879
imp 9880 89
imp 9876 9881
= 9794 17
imp 9883 89
all 9884
imp 9885 89
= 9794 69
imp 9887 89
all 9888
imp 9889 89
imp 9886 9890
all 9891
spec 459 9516 1742
spec 9892 9519 9893
spec 9882 9780 9894
* 6 700
s 9896
* 9897 1
= 9898 9872
imp 9899 89
all 9900
imp 9901 89
imp 1340 9902
spec 9903 5 1742
mp 693 9904 1742
mp 9868 9895 9905
mp 9764 9864 9906
intro 9907
intro 9908
gen 9909
gen 9910
mp 9597 9760 9911
intro 9912
mp 9600 9606 9913
intro 9914
mp 9568 1742 9915
intro 9916
gen 9917
mp 9527 9550 9918
intro 9919
dne 9920
intro 9921
intro 9922
intro 9923
gen 9924
gen 9925
gen 9926
gen 9927
mp 733 9514 9928
intro 9929
mp 642 1742 1742
intro 9931
intro 9932
mp 650 1742 9933
intro 9934
dne 9935
mp 642 1742 9936
mp 648 1742 1742
intro 9938
intro 9939
mp 650 1742 9940
intro 9941
dne 9942
+ 263 17
= 9944 9551
imp 9945 89
all 9946
imp 9947 89
= 8790 17
imp 9949 89
all 9950
+ 700 112
+ 8235 127
= 9952 9953
imp 9954 89
all 9955
imp 9956 89
* 8 8199
+ 9958 112
= 9944 9959
spec 9955 8 1742
* 18 8230
+ 9962 127
= 5276 9963
* 5 8199
+ 9965 112
= 1 700
refl 263
law 9968
subst 9967 263 9966 1742 9969
* 17 8230
+ 9971 127
+ 9972 1
= 9973 9963
* 8230 5
= 1 9975
refl 8790
law 9977
subst 9976 8790 17 1742 9978
subst 1544 17 8790 9979 4102
+ 9972 9975
= 9981 1
* 127 341
* 1 9983
* 5 9983
+ 342 112
+ 9985 9986
+ 5 9987
+ 3128 9988
+ 9984 9989
+ 1 9990
= 1 9963
= 9963 1
+ 9985 342
+ 5 9994
+ 3128 9995
+ 9984 9996
+ 1 9997
+ 9998 112
* 341 263
* 5 10000
* 17 10000
+ 10002 5762
+ 17 10003
+ 992 10004
+ 10001 10005
+ 5 10006
+ 10007 127
= 10008 1
+ 9997 112
+ 1 10010
+ 10006 127
+ 5 10012
= 10013 8
= 10012 1
+ 9996 112
+ 9984 10016
+ 10005 127
+ 10001 10018
+ 10001 1
= 10019 10020
= 10018 1
+ 9995 112
+ 3128 10023
+ 10004 127
+ 992 10025
+ 992 1
= 10026 10027
= 10025 1
+ 9994 112
+ 5 10030
+ 10003 127
+ 17 10032
= 10033 25
+ 10003 1
+ 5762 1
+ 10002 10036
= 10035 10037
* 263 700
* 112 10039
+ 10040 5
+ 10041 1
+ 10040 8
= 10042 10043
all 10044
spec 23 9985 1742
spec 10045 342 10046
spec 10038 112 10047
refl 10031
law 10049
subst 10034 10030 9987 10048 10050
+ 10004 1
+ 17 10035
= 10052 10053
+ 112 8
= 159 10055
all 10056
spec 23 5 1742
spec 10057 9994 10058
spec 10054 112 10059
subst 10029 10031 9988 10051 10060
refl 10024
law 10062
subst 10028 10023 9988 10061 10063
+ 10005 1
+ 992 10052
= 10065 10066
* 17 700
+ 10068 5
+ 10069 1
+ 10068 8
= 10070 10071
all 10072
spec 23 3128 1742
spec 10073 9995 10074
spec 10067 112 10075
subst 10022 10024 9989 10064 10076
refl 10017
law 10078
subst 10021 10016 9989 10077 10079
+ 10006 1
+ 10001 10065
= 10081 10082
* 17 10039
+ 10084 5
+ 10085 1
+ 10084 8
= 10086 10087
all 10088
spec 23 9984 1742
spec 10089 9996 10090
spec 10083 112 10091
subst 10015 10017 9990 10080 10092
refl 10011
law 10094
subst 10014 10010 9990 10093 10095
+ 10007 1
+ 5 10081
= 10097 10098
spec 23 1 1742
spec 22 9997 10100
spec 10099 112 10101
subst 10009 10011 9991 10096 10102
= 9963 3655
= 9962 1
+ 9983 341
+ 51 10106
* 13 10107
+ 5 17
+ 10000 263
+ 51 10110
* 10109 10111
= 10112 1
+ 9984 3128
+ 1 10114
+ 10115 9995
+ 10001 992
+ 5 10117
+ 10118 10004
= 10119 1
+ 10114 9995
+ 1 10121
+ 10117 10004
+ 5 10123
= 10124 8
+ 10117 1
+ 10001 10027
= 10126 10127
spec 10089 3128 10090
spec 10128 9995 10129
refl 10122
law 10131
subst 10125 10121 9997 10130 10132
+ 10118 1
+ 5 10126
= 10134 10135
spec 22 10114 10100
spec 10136 9995 10137
subst 10120 10122 9998 10133 10138
* 1 10107
* 5 10107
+ 10140 10141
* 5 10111
* 17 10111
+ 10143 10144
= 10145 1
+ 10115 10141
+ 10118 10144
= 10148 10134
= 10144 1
* 5 51
* 5 10106
+ 10151 10152
* 17 51
* 17 10110
+ 10154 10155
= 10156 1
+ 5 10152
+ 17 10155
= 10159 25
+ 10000 1
* 17 10161
+ 10002 70
= 10162 10163
* 112 8
+ 148 448
= 10165 10166
all 10167
spec 74 5 1742
spec 10168 9983 10169
spec 10164 341 10170
refl 10158
law 10172
subst 10160 10152 9994 10171 10173
+ 1 10155
= 10156 10175
refl 10153
law 10177
subst 10176 10151 5 4992 10178
subst 10157 10158 9995 10174 10179
* 17 376
+ 10154 70
= 10181 10182
spec 10168 51 10169
spec 10183 10106 10184
subst 10150 10153 9995 10180 10185
refl 10147
law 10187
subst 10149 10141 9995 10186 10188
+ 1 10144
= 10145 10190
= 10143 1
* 1 10106
+ 52 10193
* 5 10110
+ 10151 10195
= 10196 1
+ 1 10193
+ 5 10195
= 10199 8
* 5 10161
+ 10001 59
= 10201 10202
spec 74 1 1742
spec 73 9983 10204
spec 10203 341 10205
refl 10198
law 10207
subst 10200 10193 10114 10206 10208
+ 1 10195
= 10196 10210
spec 53 1 1742
refl 10194
law 10213
subst 10211 52 1 10212 10214
subst 10197 10198 10115 10209 10215
* 5 376
+ 10151 59
= 10217 10218
spec 73 51 10204
spec 10219 10106 10220
subst 10192 10194 10115 10216 10221
refl 10142
law 10223
subst 10191 10140 10115 10222 10224
subst 10146 10147 10116 10189 10225
* 10109 1
+ 59 70
= 10227 10228
spec 80 1 1742
spec 79 5 10230
spec 10229 10107 10231
subst 10113 10142 10116 10226 10232
subst 10113 10116 9998 10139 10233
* 13 8199
* 10109 8230
= 10236 10227
= 8230 1
+ 10106 51
+ 10110 51
= 10240 1
+ 51 341
+ 9983 10242
+ 10000 376
+ 51 10161
= 10244 10245
+ 10039 8
+ 10039 1
+ 5 10248
= 10247 10249
all 10250
spec 34 9983 1742
spec 10251 51 10252
spec 10246 341 10253
+ 9983 5314
+ 263 51
+ 10000 10256
= 10257 10161
+ 1 263
= 1341 10259
spec 15 341 1742
spec 10260 51 10261
refl 10255
law 10263
subst 10258 5314 10242 10262 10264
+ 10110 1
+ 10000 1341
= 10266 10267
+ 10039 5
+ 10269 1
= 10270 10247
all 10271
spec 23 9983 1742
spec 10272 341 10273
spec 10268 51 10274
subst 10241 10255 10243 10265 10275
subst 10241 10243 10107 10254 10276
s 10106
= 1 10240
+ 10106 0
s 10280
+ 10110 0
s 10282
= 10283 193
add0 10106
law 10285
refl 10281
law 10287
subst 10284 10280 10106 10286 10288
addS 10106 0
law 10290
subst 10241 10281 10278 10289 10291
refl 10239
law 10293
subst 10279 10239 10278 10292 10294
= 8230 193
= 8229 1
* 3622 341
* 10242 263
= 10299 1
+ 341 9983
spec 10260 9983 10261
+ 9640 9983
* 51 263
+ 10304 10000
+ 1 10000
= 10305 10306
spec 56 341 1742
refl 10303
law 10309
subst 10307 9640 341 10308 10310
* 10242 1
+ 55 3127
= 10312 10313
spec 3646 127 3647
spec 10314 341 10315
subst 10300 10303 10301 10311 10316
subst 10300 10301 10106 10302 10317
= 8229 2467
= 740 1
= 1 5314
= 5314 1
= 4903 193
add0 127
law 10324
refl 3665
law 10326
subst 10323 3664 127 10325 10327
addS 127 0
law 10329
subst 10322 3665 309 10328 10330
refl 3659
law 10332
subst 10321 3659 309 10331 10333
subst 10320 3659 3622 5317 10334
refl 8198
law 10336
subst 10319 309 3622 10335 10337
subst 10297 10298 10106 10318 10338
refl 8199
law 10340
subst 10296 8198 10106 10339 10341
subst 10238 10278 10239 10295 10342
subst 10238 10239 10107 10277 10343
refl 10235
law 10345
subst 10237 8199 10107 10344 10346
= 9962 8235
spec 3010 1 3011
refl 9958
law 10350
subst 10348 8 13 10349 10351
subst 10105 10235 10108 10347 10352
subst 10105 10108 9998 10234 10353
refl 9959
law 10355
subst 10104 9958 9998 10354 10356
subst 9993 9999 9991 10103 10357
subst 9992 9959 9991 10358 10356
+ 9988 10115
+ 5762 127
+ 10002 10361
+ 17 10362
+ 10363 10118
= 10364 1
+ 3128 9987
+ 9984 10366
+ 1 10367
+ 5 10368
+ 992 10362
+ 10001 10370
+ 5 10371
+ 17 10372
= 10373 1
+ 5 10367
+ 1 10375
+ 17 10371
+ 5 10377
= 10378 8
= 10377 1
+ 5 10366
+ 9984 10381
+ 17 10370
+ 10001 10383
= 10384 10020
+ 17 10027
+ 992 25
= 10386 10387
+ 5 113
= 10055 10389
all 10390
spec 34 5 1742
spec 10391 3128 10392
spec 10388 9987 10393
refl 10382
law 10395
subst 10385 10381 9989 10394 10396
+ 17 10020
+ 10001 25
= 10398 10399
spec 10391 9984 10392
spec 10400 10366 10401
subst 10380 10382 9990 10397 10402
refl 10376
law 10404
subst 10379 10375 9990 10403 10405
spec 10391 1 10392
spec 32 10367 10407
subst 10374 10376 9991 10406 10408
+ 9987 10115
+ 5 10410
+ 10362 10118
+ 17 10412
= 10413 25
= 10412 1
+ 3128 9986
+ 9984 10416
+ 1 10417
+ 9985 10418
+ 992 10361
+ 10001 10420
+ 5 10421
+ 10002 10422
= 10423 1
+ 9985 10417
+ 1 10425
+ 10002 10421
+ 5 10427
= 10428 8
= 10427 1
+ 9985 10416
+ 9984 10431
+ 10002 10420
+ 10001 10433
= 10434 10020
+ 10002 10027
+ 10002 1
+ 992 10437
= 10436 10438
+ 10040 1
+ 5 10440
= 10043 10441
all 10442
spec 34 9985 1742
spec 10443 3128 10444
spec 10439 9986 10445
refl 10432
law 10447
subst 10435 10431 10366 10446 10448
+ 10002 10020
+ 10001 10437
= 10450 10451
spec 10443 9984 10444
spec 10452 10416 10453
subst 10430 10432 10367 10449 10454
refl 10426
law 10456
subst 10429 10425 10367 10455 10457
+ 10002 8
+ 5 10437
= 10459 10460
spec 10443 1 10444
spec 10461 10417 10462
subst 10424 10426 10368 10458 10463
+ 9986 10115
+ 9985 10465
+ 10361 10118
+ 10002 10467
= 10468 10437
= 10467 1
+ 3128 112
+ 9984 10471
+ 1 10472
+ 342 10473
+ 992 127
+ 10001 10475
+ 5 10476
+ 5762 10477
= 10478 1
+ 342 10472
+ 1 10480
+ 5762 10476
+ 5 10482
= 10483 8
= 10482 1
+ 342 10471
+ 9984 10486
+ 5762 10475
+ 10001 10488
= 10489 10020
+ 5762 10027
+ 992 10036
= 10491 10492
+ 6482 8
+ 6482 1
+ 5 10495
= 10494 10496
all 10497
spec 34 342 1742
spec 10498 3128 10499
spec 10493 112 10500
refl 10487
law 10502
subst 10490 10486 10416 10501 10503
+ 5762 10020
+ 10001 10036
= 10505 10506
spec 10498 9984 10499
spec 10507 10471 10508
subst 10485 10487 10417 10504 10509
refl 10481
law 10511
subst 10484 10480 10417 10510 10512
+ 5762 8
+ 5 10036
= 10514 10515
spec 10498 1 10499
spec 10516 10472 10517
subst 10479 10481 10418 10513 10518
+ 112 10115
+ 342 10520
+ 127 10118
+ 5762 10522
= 10523 10036
= 10522 1
+ 112 10114
+ 1 10526
+ 127 10117
+ 5 10528
= 10529 8
= 10528 1
+ 112 3128
+ 9984 10532
+ 127 992
+ 10001 10534
= 10535 10020
spec 3656 3128 3657
refl 10533
law 10538
subst 10536 10532 10471 10537 10539
+ 127 10020
+ 10001 128
= 10541 10542
+ 341 8
+ 5 1285
= 10544 10545
all 10546
spec 34 112 1742
spec 10547 9984 10548
spec 10543 3128 10549
subst 10531 10533 10472 10540 10550
refl 10527
law 10552
subst 10530 10526 10472 10551 10553
spec 10547 1 10548
spec 5308 10114 10555
subst 10525 10527 10473 10554 10556
refl 10521
law 10558
subst 10524 10520 10473 10557 10559
+ 10361 1
+ 5762 128
= 10561 10562
+ 6482 5
+ 10564 1
= 10565 10494
all 10566
spec 23 342 1742
spec 10567 112 10568
spec 10563 10115 10569
subst 10470 10521 10474 10560 10570
subst 10470 10474 10418 10519 10571
refl 10466
law 10573
subst 10469 10465 10418 10572 10574
+ 10362 1
+ 10002 10561
= 10576 10577
spec 10045 9986 10046
spec 10578 10115 10579
subst 10415 10466 10419 10575 10580
subst 10415 10419 10368 10464 10581
refl 10411
law 10583
subst 10414 10410 10368 10582 10584
+ 10363 1
+ 17 10576
= 10586 10587
spec 10057 9987 10058
spec 10588 10115 10589
subst 10365 10411 10369 10585 10590
subst 10365 10369 9991 10409 10591
+ 9988 8790
+ 10363 9975
= 10594 10586
= 9975 1
* 10107 1
* 10111 5
= 10598 1
* 10106 1
+ 55 10600
* 10110 5
+ 248 10602
= 10603 1
+ 1 10600
+ 5 10602
= 10606 8
= 10602 1
* 9983 1
+ 10609 3127
* 10000 5
+ 10611 3084
= 10612 1
+ 9984 3127
+ 10001 3084
= 10615 10020
* 263 1
= 10617 2467
spec 66 341 1742
spec 10618 1 10619
refl 10614
law 10621
subst 10616 3127 3128 10620 10622
+ 1 3084
= 10612 10624
= 10611 1
* 127 3128
* 341 992
= 10628 1
* 3480 341
* 342 1
* 5 3127
= 10631 10632
spec 85 127 5183
spec 10633 341 10634
* 3479 341
* 3704 263
= 10637 2467
spec 3129 1 3130
refl 10636
law 10640
subst 10638 3479 3480 10639 10641
= 1 10637
* 3084 1
* 263 59
= 10644 10645
all 10646
spec 86 127 1742
spec 10647 1 10648
spec 5197 341 10649
subst 10643 10636 10627 10650 10641
subst 10629 10636 10630 10642 10651
subst 10629 10630 9984 10635 10652
* 127 3127
* 341 3084
= 10655 3127
refl 10654
law 10657
subst 10656 3127 3128 10620 10658
* 10000 1
* 341 10617
= 10660 10661
spec 10647 341 10648
spec 10662 1 10663
subst 10626 10654 10627 10659 10664
subst 10626 10627 9984 10653 10665
refl 10610
law 10667
subst 10625 10609 9984 10666 10668
subst 10613 10614 10114 10623 10669
* 10110 1
+ 10660 10617
= 10671 10672
* 10269 1
* 10039 1
+ 10675 59
= 10674 10676
all 10677
spec 80 9983 1742
spec 10678 341 10679
spec 10673 1 10680
subst 10608 10610 10114 10670 10681
refl 10605
law 10683
subst 10607 10600 10114 10682 10684
+ 1 10602
= 10603 10686
spec 56 1 1742
refl 10601
law 10689
subst 10687 55 1 10688 10690
subst 10604 10605 10115 10685 10691
* 10111 1
+ 55 10671
= 10693 10694
spec 3646 10106 3647
spec 10695 1 10696
subst 10599 10601 10115 10692 10697
= 9975 64
subst 10699 8199 10107 10344 9978
subst 10596 10597 10115 10698 10700
refl 10593
law 10702
subst 10595 8790 10115 10701 10703
+ 1 9975
= 9981 10705
= 9972 1
= 9972 3655
= 9971 1
= 9971 70
refl 9965
law 10711
subst 10710 8199 10107 10344 10712
subst 10709 10141 9995 10186 10713
refl 9966
law 10715
subst 10708 9965 9995 10714 10716
subst 10707 10023 9988 10061 10717
+ 9966 8790
refl 10719
law 10720
subst 10706 9966 9988 10718 10721
subst 9982 10593 10360 10704 10722
subst 9982 10360 9991 10592 10723
subst 9982 9991 9959 10359 10724
subst 9974 8790 17 9980 10725
subst 9964 9966 263 9970 10726
mp 9960 9961 10727
intro 10728
mp 9957 1742 10729
intro 10730
gen 10731
mp 9951 1742 10732
intro 10733
dne 10734
mp 9948 1742 10735
intro 10736
gen 10737
mp 647 9943 10738
intro 10739
dne 10740
mp 661 9937 10741
intro 10742
intro 10743
intro 10744
gen 10745
gen 10746
gen 10747
gen 10748
gen 10749
mp 671 9930 10750
intro 10751
+ 4899 17
* 311 10753
+ 112 10754
= 10755 1
* 1 3466
* 17 112
* 1 10758
* 112 112
* 17 10760
* 1 10761
+ 17 10758
+ 5 10763
+ 10762 10764
+ 10759 10765
+ 10757 10766
+ 64 10767
* 5 10753
+ 10769 112
* 10770 309
+ 10771 17
= 1 10772
= 10772 1
+ 10762 10763
+ 10759 10775
+ 10757 10776
+ 64 10777
+ 10778 5
* 5 17
* 5 3471
* 112 127
* 5 10782
* 127 127
* 112 10784
* 5 10785
+ 112 10782
+ 10786 10787
+ 10783 10788
+ 10781 10789
+ 10780 10790
+ 10791 17
= 10792 1
+ 10777 5
+ 64 10794
+ 10790 17
+ 10780 10796
+ 10780 1
= 10797 10798
= 10796 1
+ 10776 5
+ 10757 10801
+ 10789 17
+ 10781 10803
+ 10781 1
= 10804 10805
= 10803 1
+ 10775 5
+ 10759 10808
+ 10788 17
+ 10783 10810
+ 10783 1
= 10811 10812
= 10810 1
+ 10763 5
+ 10762 10815
+ 10787 17
+ 10786 10817
+ 10786 1
= 10818 10819
= 10817 1
+ 5 10758
+ 17 10822
+ 112 25
+ 17 113
= 10824 10825
spec 5309 5 5310
spec 10826 10758 10827
+ 10758 5
+ 17 10829
+ 10782 17
+ 112 10831
= 10832 113
+ 10782 1
+ 1 10782
= 10834 10835
spec 15 10758 1742
spec 10836 5 10837
refl 10830
law 10839
subst 10833 10829 10822 10838 10840
+ 10787 1
+ 112 10834
= 10842 10843
spec 5327 10758 5328
spec 10844 5 10845
subst 10821 10830 10823 10841 10846
subst 10821 10823 10764 10828 10847
refl 10816
law 10849
subst 10820 10815 10764 10848 10850
+ 10788 1
+ 10786 10842
= 10852 10853
* 341 341
* 127 10855
* 17 10856
+ 10857 5
+ 10858 1
+ 10857 8
= 10859 10860
all 10861
spec 23 10762 1742
spec 10862 10763 10863
spec 10854 5 10864
subst 10814 10816 10765 10851 10865
refl 10809
law 10867
subst 10813 10808 10765 10866 10868
+ 10789 1
+ 10783 10852
= 10870 10871
* 17 9983
+ 10873 5
+ 10874 1
+ 10873 8
= 10875 10876
all 10877
spec 23 10759 1742
spec 10878 10775 10879
spec 10872 5 10880
subst 10807 10809 10766 10869 10881
refl 10802
law 10883
subst 10806 10801 10766 10882 10884
+ 10790 1
+ 10781 10870
= 10886 10887
* 17 952
+ 10889 5
+ 10890 1
+ 10889 8
= 10891 10892
all 10893
spec 23 10757 1742
spec 10894 10776 10895
spec 10888 5 10896
subst 10800 10802 10767 10885 10897
refl 10795
law 10899
subst 10799 10794 10767 10898 10900
+ 10791 1
+ 10780 10886
= 10902 10903
+ 10829 1
+ 10758 8
= 10905 10906
all 10907
spec 23 64 1742
spec 10908 10777 10909
spec 10904 5 10910
subst 10793 10795 10768 10901 10911
= 10772 42
= 10771 1
+ 10759 17
+ 64 10915
* 10916 3620
+ 10783 112
+ 10780 10918
* 10919 3622
= 10920 1
+ 64 10757
+ 10922 10776
+ 10780 10781
+ 10924 1
+ 10780 10805
= 10925 10926
spec 10908 10757 10909
spec 10927 10776 10928
* 64 3620
* 10915 3620
+ 10930 10931
* 10780 3622
* 10918 3622
+ 10933 10934
= 10935 1
+ 10922 10931
+ 10924 10934
= 10938 10925
= 10934 1
+ 10759 10762
+ 10941 10763
+ 10783 10786
+ 10943 1
+ 10783 10819
= 10944 10945
spec 10878 10762 10879
spec 10946 10763 10947
* 10759 3620
* 17 3620
+ 10949 10950
* 10783 3622
* 112 3622
+ 10952 10953
= 10954 1
+ 10941 10950
+ 10943 10953
= 10957 10944
= 10953 1
+ 10154 10758
* 112 51
+ 10961 10782
= 10962 10835
spec 53 17 1742
refl 10960
law 10965
subst 10963 10154 17 10964 10966
* 112 376
+ 10961 448
= 10968 10969
* 127 8
+ 3080 3479
= 10971 10972
all 10973
spec 74 17 1742
spec 10974 51 10975
spec 10970 112 10976
subst 10959 10960 10763 10967 10977
refl 10956
law 10979
subst 10958 10950 10763 10978 10980
+ 1 10953
= 10954 10982
= 10952 1
* 10759 51
* 10759 112
+ 10985 10986
* 10783 51
* 10783 127
+ 10988 10989
= 10990 1
+ 10759 10986
+ 10783 10989
= 10993 10812
= 10989 1
* 10758 112
* 1 10996
* 10782 127
* 5 10998
= 10999 59
* 10782 1
* 112 3479
= 11001 11002
all 5194
spec 86 17 1742
spec 11004 112 11005
spec 11003 112 11006
refl 10997
law 11008
subst 11000 10996 10761 11007 11009
* 10783 1
* 5 11001
= 11011 11012
spec 85 10758 5183
spec 11013 112 11014
subst 10995 10997 10762 11010 11015
refl 10992
law 11017
subst 10994 10986 10762 11016 11018
+ 1 10989
= 10990 11020
spec 53 10759 1742
refl 10987
law 11023
subst 11021 10985 10759 11022 11024
subst 10991 10992 10941 11019 11025
* 10783 376
+ 10988 11011
= 11027 11028
* 10873 8
* 10873 5
* 10873 1
+ 11031 11032
= 11030 11033
all 11034
spec 74 10759 1742
spec 11035 51 11036
spec 11029 112 11037
subst 10984 10987 10941 11026 11038
refl 10951
law 11040
subst 10983 10949 10941 11039 11041
subst 10955 10956 10942 10981 11042
* 10918 1
+ 11011 448
= 11044 11045
* 10874 1
+ 11032 59
= 11047 11048
all 11049
spec 80 10759 1742
spec 11050 17 11051
spec 11046 3620 11052
subst 10940 10951 10942 11043 11053
subst 10940 10942 10776 10948 11054
refl 10937
law 11056
subst 10939 10931 10776 11055 11057
+ 1 10934
= 10935 11059
= 10933 1
* 64 51
* 64 112
+ 11062 11063
* 10780 51
* 10780 127
+ 11065 11066
= 11067 1
+ 64 11063
+ 10780 11066
= 11070 10798
* 10780 1
* 5 70
= 11072 11073
spec 85 5 5183
spec 11074 112 11075
refl 11069
law 11077
subst 11071 11063 10757 11076 11078
+ 1 11066
= 11067 11080
spec 53 64 1742
refl 11064
law 11083
subst 11081 11062 64 11082 11084
subst 11068 11069 10922 11079 11085
* 10780 376
+ 11065 11072
= 11087 11088
* 10758 8
* 10758 5
* 10758 1
+ 11091 11092
= 11090 11093
all 11094
spec 74 64 1742
spec 11095 51 11096
spec 11089 112 11097
subst 11061 11064 10922 11086 11098
refl 10932
law 11100
subst 11060 10930 10922 11099 11101
subst 10936 10937 10923 11058 11102
* 10919 1
+ 11072 11044
= 11104 11105
* 10829 1
+ 11092 59
= 11107 11108
all 11109
spec 80 64 1742
spec 11110 10915 11111
spec 11106 3620 11112
subst 10921 10932 10923 11103 11113
subst 10921 10923 10778 10929 11114
* 10916 307
* 10919 309
= 11117 11104
refl 11116
law 11119
subst 11118 307 3620 3678 11120
* 1 309
= 10771 11122
= 10770 1
+ 64 10759
+ 11125 17
+ 10780 10783
+ 11127 1
+ 10780 10812
= 11128 11129
spec 10908 10759 10909
spec 11130 17 11131
= 10770 5276
= 10769 1
* 1 10822
* 5 25
+ 10780 59
= 11136 11137
spec 73 5 10204
spec 11138 10758 11139
= 10769 59
= 10753 1
= 10753 42
spec 3481 17 3482
refl 627
law 11145
subst 11143 535 10758 11144 11146
subst 11142 10829 10822 10838 11147
refl 630
law 11149
subst 11141 627 10822 11148 11150
subst 11134 11135 11125 11140 11151
refl 631
law 11153
subst 11133 630 11125 11152 11154
subst 11124 11126 10916 11132 11155
refl 632
law 11157
subst 11123 631 10916 11156 11158
subst 10914 11116 10917 11121 11159
subst 10914 10917 10778 11115 11160
refl 633
law 11162
subst 10913 632 10778 11161 11163
subst 10774 10779 10768 10912 11164
subst 10773 633 10768 11165 11163
+ 10762 10822
+ 10759 11167
+ 10757 11168
+ 64 11169
+ 17 11170
+ 17 10782
+ 10786 11172
+ 10783 11173
+ 10781 11174
+ 10780 11175
+ 112 11176
= 11177 1
+ 17 11169
+ 64 11179
+ 112 11175
+ 10780 11181
= 11182 10798
= 11181 1
+ 17 11168
+ 10757 11185
+ 112 11174
+ 10781 11187
= 11188 10805
= 11187 1
+ 17 11167
+ 10759 11191
+ 112 11173
+ 10783 11193
= 11194 10812
= 11193 1
+ 10762 10823
+ 112 11172
+ 10786 11198
= 11199 10819
refl 11197
law 11201
subst 11200 10823 10764 10828 11202
+ 112 10819
+ 10786 113
= 11204 11205
spec 5309 10762 5310
spec 11206 10822 11207
subst 11196 11197 10765 11203 11208
refl 11192
law 11210
subst 11195 11191 10765 11209 11211
+ 112 10812
+ 10783 113
= 11213 11214
spec 5309 10759 5310
spec 11215 11167 11216
subst 11190 11192 10766 11212 11217
refl 11186
law 11219
subst 11189 11185 10766 11218 11220
+ 112 10805
+ 10781 113
= 11222 11223
spec 5309 10757 5310
spec 11224 11168 11225
subst 11184 11186 10767 11221 11226
refl 11180
law 11228
subst 11183 11179 10767 11227 11229
+ 112 10798
+ 10780 113
= 11231 11232
spec 5309 64 5310
spec 11233 11169 11234
subst 11178 11180 10768 11230 11235
= 10755 113
= 10754 1
+ 1 1113
+ 51 11239
* 11240 10822
+ 5 2971
+ 51 11242
* 11243 11172
= 11244 1
+ 10757 10941
+ 64 11246
+ 10822 11247
+ 10781 10943
+ 10780 11249
+ 11172 11250
= 11251 1
+ 10762 10758
+ 10759 11253
+ 10757 11254
+ 64 11255
+ 5 11256
+ 10786 10782
+ 10783 11258
+ 10781 11259
+ 10780 11260
+ 17 11261
= 11262 1
+ 5 11255
+ 64 11264
+ 17 11260
+ 10780 11266
= 11267 10798
= 11266 1
+ 5 11254
+ 10757 11270
+ 17 11259
+ 10781 11272
= 11273 10805
= 11272 1
+ 5 11253
+ 10759 11276
+ 17 11258
+ 10783 11278
= 11279 10812
+ 17 10819
+ 10786 25
= 11281 11282
spec 10391 10762 10392
spec 11283 10758 11284
refl 11277
law 11286
subst 11280 11276 11167 11285 11287
+ 17 10812
+ 10783 25
= 11289 11290
spec 10391 10759 10392
spec 11291 11253 11292
subst 11275 11277 11168 11288 11293
refl 11271
law 11295
subst 11274 11270 11168 11294 11296
+ 17 10805
+ 10781 25
= 11298 11299
spec 10391 10757 10392
spec 11300 11254 11301
subst 11269 11271 11169 11297 11302
refl 11265
law 11304
subst 11268 11264 11169 11303 11305
+ 17 10798
+ 10780 25
= 11307 11308
spec 10391 64 10392
spec 11309 11255 11310
subst 11263 11265 11170 11306 11311
+ 10758 11247
+ 5 11313
+ 10782 11250
+ 17 11315
= 11316 25
= 11315 1
+ 10758 11246
+ 64 11319
+ 10782 11249
+ 10780 11321
= 11322 10798
= 11321 1
+ 10758 10941
+ 10757 11325
+ 10782 10943
+ 10781 11327
= 11328 10805
= 11327 1
+ 10758 10762
+ 10759 11331
+ 10782 10786
+ 10783 11333
= 11334 10812
spec 10836 10762 10837
refl 11332
law 11337
subst 11335 11331 11253 11336 11338
+ 10782 10812
+ 10783 10834
= 11340 11341
+ 9983 8
+ 9983 1
+ 5 11344
= 11343 11345
all 11346
spec 34 10758 1742
spec 11347 10759 11348
spec 11342 10762 11349
subst 11330 11332 11254 11339 11350
refl 11326
law 11352
subst 11329 11325 11254 11351 11353
+ 10782 10805
+ 10781 10834
= 11355 11356
spec 11347 10757 11348
spec 11357 10941 11358
subst 11324 11326 11255 11354 11359
refl 11320
law 11361
subst 11323 11319 11255 11360 11362
+ 10782 10798
+ 10780 10834
= 11364 11365
spec 11347 64 11348
spec 11366 11246 11367
subst 11318 11320 11256 11363 11368
refl 11314
law 11370
subst 11317 11313 11256 11369 11371
+ 11172 1
+ 17 10834
= 11373 11374
spec 10057 10758 10058
spec 11375 11247 11376
subst 11252 11314 11257 11372 11377
subst 11252 11257 11170 11312 11378
* 51 10822
* 11239 10822
+ 11380 11381
* 51 11172
* 11242 11172
+ 11383 11384
= 11385 1
+ 10822 11381
+ 11172 11384
= 11388 11373
= 11384 1
+ 10757 10762
+ 11125 11391
+ 10781 10786
+ 11127 11393
= 11394 1
+ 10759 11391
+ 64 11396
+ 10783 11393
+ 10780 11398
= 11399 10798
+ 10783 10805
+ 10781 10812
= 11401 11402
+ 10873 1
+ 5 11404
= 10876 11405
all 11406
spec 34 10759 1742
spec 11407 10757 11408
spec 11403 10762 11409
refl 11397
law 11411
subst 11400 11396 11246 11410 11412
spec 11130 11391 11131
subst 11395 11397 11247 11413 11414
* 1113 10822
+ 11135 11416
* 5 11172
* 2971 11172
+ 11418 11419
= 11420 1
+ 11125 11416
+ 11127 11419
= 11423 11128
= 11419 1
* 1113 5
* 1113 10758
+ 11426 11427
* 2971 17
* 2971 10782
+ 11429 11430
= 11431 1
+ 10757 11427
+ 10781 11430
= 11434 10805
= 11430 1
* 112 10758
* 1 11437
* 127 10782
* 5 11439
= 11440 59
= 11439 1
* 535 112
* 4899 127
= 11444 3480
refl 11443
law 11446
subst 11445 535 10758 11144 11447
= 1 11444
* 4899 1
* 127 448
= 11450 11451
spec 5198 17 5199
spec 11452 112 11453
subst 11449 11443 11437 11454 11447
subst 11442 11443 10996 11448 11455
subst 11442 10996 10761 11007 11456
refl 11438
law 11458
subst 11441 11437 10761 11457 11459
spec 5182 10758 5184
subst 11436 11438 10762 11460 11461
refl 11433
law 11463
subst 11435 11427 10762 11462 11464
+ 1 11430
= 11431 11466
= 11429 1
* 1 148
* 5 146
= 11470 59
refl 11469
law 11472
subst 11471 148 3466 3483 11473
spec 5182 5 5184
subst 11468 11469 10757 11474 11475
refl 11428
law 11477
subst 11467 11426 10757 11476 11478
subst 11432 11433 11391 11465 11479
* 2971 25
+ 11429 5180
= 11481 11482
* 2938 8
* 2938 5
* 2938 1
+ 11485 11486
= 11484 11487
all 11488
spec 74 1113 1742
spec 11489 5 11490
spec 11483 10758 11491
subst 11425 11428 11391 11480 11492
refl 11422
law 11494
subst 11424 11416 11391 11493 11495
+ 1 11419
= 11420 11497
refl 11417
law 11499
subst 11498 11135 11125 11140 11500
subst 11421 11422 11392 11496 11501
* 11242 1
+ 59 5180
= 11503 11504
spec 79 1113 10230
spec 11505 10822 11506
subst 11390 11417 11392 11502 11507
subst 11390 11392 11247 11415 11508
refl 11387
law 11510
subst 11389 11381 11247 11509 11511
+ 1 11384
= 11385 11513
= 11383 1
* 51 10758
+ 248 11516
* 51 10782
+ 2975 11518
= 11519 1
+ 5 11516
+ 17 11518
= 11522 25
spec 56 10758 1742
refl 11521
law 11525
subst 11523 11516 10758 11524 11526
+ 1 11518
= 11519 11528
refl 11517
law 11530
subst 11529 248 5 3033 11531
subst 11520 11521 10822 11527 11532
* 51 25
+ 2975 55
= 11534 11535
* 51 8
+ 248 55
= 11537 11538
all 11539
spec 74 51 1742
spec 11540 5 11541
spec 11536 10758 11542
subst 11515 11517 10822 11533 11543
refl 11382
law 11545
subst 11514 11380 10822 11544 11546
subst 11386 11387 11248 11512 11547
* 11243 1
+ 55 11503
= 11549 11550
spec 3646 11239 3647
spec 11551 10822 11552
subst 11245 11382 11248 11548 11553
subst 11245 11248 11170 11379 11554
* 11240 627
* 11243 10753
= 11557 11549
refl 11556
law 11559
subst 11558 627 10822 11148 11560
* 1 10753
= 10754 11562
= 311 1
+ 11239 51
+ 11242 51
= 11566 1
+ 51 1113
+ 1 11568
+ 5 376
+ 51 8
= 11570 11571
spec 34 1 1742
spec 33 51 11573
spec 11572 1113 11574
+ 1113 51
+ 1 11576
+ 2971 51
+ 5 11578
= 11579 8
+ 2971 1
+ 1 2971
= 11581 11582
spec 15 1113 1742
spec 11583 51 11584
refl 11577
law 11586
subst 11580 11576 11568 11585 11587
+ 11242 1
+ 5 11581
= 11589 11590
spec 22 1113 10100
spec 11591 51 11592
subst 11567 11577 11569 11588 11593
subst 11567 11569 11240 11575 11594
s 11239
= 1 11566
+ 11239 0
s 11598
+ 11242 0
s 11600
= 11601 193
add0 11239
law 11603
refl 11599
law 11605
subst 11602 11598 11239 11604 11606
addS 11239 0
law 11608
subst 11567 11599 11596 11607 11609
refl 11565
law 11611
subst 11597 11565 11596 11610 11612
= 311 193
= 310 1
* 3620 1
* 3622 5
= 11617 1
+ 55 448
+ 248 3080
= 11620 1
+ 1 448
+ 5 3080
= 11623 8
refl 11622
law 11625
subst 11624 448 1113 5187 11626
+ 1 3080
= 11620 11628
refl 11619
law 11630
subst 11629 55 1 10688 11631
subst 11621 11622 11239 11627 11632
spec 3642 1 3648
subst 11618 11619 11239 11633 11634
= 310 64
refl 490
law 11637
subst 11636 307 3620 3678 11638
subst 11615 11616 11239 11635 11639
refl 626
law 11641
subst 11614 490 11239 11640 11642
subst 11564 11596 11565 11613 11643
subst 11564 11565 11240 11595 11644
refl 628
law 11646
subst 11563 626 11240 11645 11647
subst 11238 11556 11241 11561 11648
subst 11238 11241 11170 11555 11649
refl 629
law 11651
subst 11237 628 11170 11650 11652
subst 10756 11171 10768 11236 11653
subst 10756 10768 633 11166 11654
gen 11655
gen 11656
gen 11657
gen 11658
mp 638 10752 11659
intro 11660
imp 605 9523
all 11662
imp 11663 89
all 11664
imp 11665 89
imp 204 11666
all 11667
spec 11667 1 1742
spec 92 1 1742
mp 92 11669 11670
intro 11671
imp 489 9523
all 11673
imp 11674 89
all 11675
imp 11676 89
imp 219 11677
imp 11667 11678
all 11679
= 7 0
imp 11681 89
all 11682
imp 11683 89
imp 11684 616
all 11685
imp 11686 89
all 11687
imp 11688 89
imp 97 11689
ind 11667
* 6 112
s 11692
* 11693 1
* 269 0
s 11695
= 11694 11696
imp 11697 89
all 11698
imp 11699 89
imp 11684 11700
all 11701
spec 11687 0 1742
imp 97 186
imp 399 11704
spec 1997 0 1998
spec 11705 1 11706
mp 11684 11707 1742
spec 97 1 1742
mp 97 11708 11709
mp 180 1980 11710
intro 11711
dne 11712
intro 11713
gen 11714
mp 11702 11703 11715
intro 11716
intro 11717
mp 11690 11691 11718
spec 8749 5 8750
mp 102 11720 8752
mp 219 11721 1742
mp 204 1742 11722
= 7 309
imp 11724 89
all 11725
imp 11726 89
* 8230 17
s 11728
= 9533 11729
imp 11730 89
all 11731
imp 11732 89
imp 11727 11733
all 11734
imp 11735 89
all 11736
imp 11737 89
* 566 5
= 11739 9729
imp 11740 89
all 11741
imp 11742 89
imp 11743 89
all 11744
* 695 5
= 11746 9740
imp 11747 89
all 11748
imp 11749 89
imp 11750 89
all 11751
imp 11752 89
imp 340 11753
imp 9668 11754
imp 8228 11755
imp 1266 11756
imp 7810 8274
imp 380 11758
all 11759
* 842 5
s 9765
= 11761 11762
imp 11763 89
all 11764
imp 11765 89
imp 11766 89
all 11767
imp 11768 89
imp 219 11769
imp 8355 11770
imp 11760 11771
imp 3169 11772
all 11773
= 59 847
imp 11775 89
all 11776
imp 11777 89
imp 550 11778
imp 380 11779
all 11780
* 875 5
* 7536 1
s 11783
= 11782 11784
imp 11785 89
all 11786
imp 11787 89
imp 11788 89
all 11789
imp 11790 89
imp 219 11791
imp 561 11792
imp 11781 11793
imp 2516 11794
all 11795
all 11796
spec 582 112 1742
spec 11797 17 11798
spec 11774 17 11799
spec 11757 5 11800
mp 546 11801 1742
mp 557 11802 1742
spec 92 17 1742
mp 2195 11803 11804
mp 896 11805 1742
= 7 740
imp 11807 89
all 11808
imp 11809 89
* 9870 17
s 11811
= 9898 11812
imp 11813 89
all 11814
imp 11815 89
imp 11810 11816
all 11817
imp 11818 89
all 11819
imp 11820 89
= 7 944
imp 11822 89
all 11823
imp 11824 89
* 8499 1
* 8530 17
s 11827
= 11826 11828
imp 11829 89
all 11830
imp 11831 89
imp 11825 11832
all 11833
imp 11834 89
all 11835
imp 11836 89
* 127 11812
+ 11838 17
* 9870 11839
s 11840
= 9898 11841
imp 11842 89
all 11843
imp 11844 89
imp 11810 11845
all 11846
* 17 9729
+ 11848 1
spec 11835 11849 1742
* 875 1
= 11851 5
imp 11852 89
all 11853
imp 11854 89
s 9975
* 9582 11856
* 112 11856
+ 11858 5
* 8230 11859
s 11860
= 1 11841
* 9870 1
s 11863
* 127 11864
+ 11865 1
* 9870 11866
s 11867
* 9872 11864
= 11868 11869
* 8530 1
s 11871
* 5 11872
+ 11873 1
* 8530 11874
s 11875
* 8530 5
s 11877
* 11878 11872
= 11876 11879
all 11880
spec 593 8230 1742
spec 11881 112 11882
spec 11870 5 11883
refl 11861
law 11885
subst 11862 11861 11857 11884 11886
imp 1650 89
* 9872 11812
= 9898 11889
imp 11890 89
all 11891
imp 11892 89
* 8530 341
s 11894
= 11851 11895
imp 11896 89
all 11897
imp 11898 89
* 11895 5
= 11851 11900
imp 11901 89
all 11902
imp 11903 89
imp 11899 11904
= 9822 17
imp 11906 89
all 11907
imp 11908 89
= 9822 69
imp 11910 89
all 11911
imp 11912 89
imp 11909 11913
all 11914
* 193 263
s 11916
spec 459 11917 1742
spec 11915 9582 11918
spec 11905 11856 11919
= 11826 11895
imp 11921 89
all 11922
imp 11923 89
imp 1340 11924
spec 11925 1 1742
spec 210 1 1742
spec 209 127 11927
spec 462 1 1742
spec 461 127 11929
mp 11810 11930 1742
mp 2759 11928 11931
mp 11888 11932 1742
mp 1516 11926 11933
mp 9902 11920 11934
mp 11893 1742 11935
intro 11936
* 8530 112
s 11938
* 11895 11939
= 11826 11940
imp 11941 89
all 11942
imp 11943 89
subst 4283 1 127 1742 4285
* 944 847
s 11946
* 11947 1
= 11948 5
imp 11949 89
all 11950
imp 11951 89
* 11856 9582
= 1 11889
* 9872 1
* 1 9872
= 11955 11956
spec 66 9582 1742
spec 11957 11856 11958
refl 11857
law 11960
subst 11954 11857 11953 11959 11961
* 7506 1
= 11963 11812
imp 11964 89
all 11965
imp 11966 89
= 11948 11939
imp 11968 89
all 11969
imp 11970 89
* 11939 5
= 11948 11972
imp 11973 89
all 11974
imp 11975 89
imp 11971 11976
* 1559 283
s 11978
* 11979 1
= 11980 17
imp 11981 89
all 11982
imp 11983 89
= 11980 69
imp 11985 89
all 11986
imp 11987 89
imp 11984 11988
all 11989
spec 459 7477 1742
spec 11990 11856 11991
spec 11977 9582 11992
* 7477 17
= 11994 11856
spec 11965 17 1742
mp 11995 11996 1742
intro 11997
mp 11967 11993 11998
subst 11952 11953 11857 11962 11999
subst 11944 127 1 11945 12000
mp 11893 1742 12001
intro 12002
mp 11888 11937 12003
intro 12004
dne 12005
subst 11855 11857 11861 11887 12006
intro 12007
gen 12008
mp 11847 11850 12009
intro 12010
mp 11837 1742 12011
intro 12012
gen 12013
mp 11742 1742 12014
intro 12015
dne 12016
mp 11821 1742 12017
intro 12018
gen 12019
mp 11745 11806 12020
intro 12021
dne 12022
mp 11738 1742 12023
intro 12024
gen 12025
mp 11665 11723 12026
intro 12027
dne 12028
intro 12029
intro 12030
gen 12031
mp 11680 11719 12032
mp 11668 11672 12033
intro 12034
intro 12035
gen 12036
gen 12037
mp 625 11661 12038
intro 12039
* 17 3432
+ 12041 5
* 112 12042
s 12043
= 12044 1
* 17 17
* 5 12046
* 1 12047
+ 3651 10780
+ 12048 12049
+ 51 12050
s 535
* 12052 3432
= 1 12053
= 12053 1
+ 51 10780
+ 51 3651
* 12056 12057
+ 51 10758
* 12059 3467
= 12060 1
+ 12048 10780
+ 12057 12062
* 5 10761
+ 12064 10758
+ 3467 12065
= 12066 1
+ 3651 12062
+ 51 12068
+ 3466 12065
+ 51 12070
= 12071 376
+ 12064 1
+ 3466 12073
+ 3466 1
+ 12064 12075
= 12074 12076
+ 3471 8
+ 5 3472
= 12078 12079
all 12080
spec 34 3651 1742
spec 12081 12048 12082
spec 12077 10780 12083
refl 12069
law 12085
subst 12072 12068 12050 12084 12086
+ 3467 1
+ 51 12075
= 12088 12089
+ 3006 1
= 12091 11571
all 12092
spec 23 51 1742
spec 12093 3651 12094
spec 12090 12062 12095
subst 12067 12069 12051 12087 12096
* 51 12057
* 10780 12057
+ 12098 12099
* 51 3467
* 10758 3467
+ 12101 12102
= 12103 1
+ 12057 12099
+ 3467 12102
= 12106 12088
= 12102 1
+ 10780 12048
+ 10758 1
+ 1 10758
= 12110 12111
spec 15 10780 1742
spec 12112 12048 12113
* 10780 3651
+ 11065 12115
* 10758 51
* 10758 3466
+ 12117 12118
= 12119 1
+ 10780 12115
+ 10758 12118
= 12122 12110
= 12118 1
* 1 12046
* 5 12125
* 5 10760
* 17 12127
= 12128 1
* 64 12046
spec 11074 12046 11075
* 59 12046
* 69 10760
* 1 10760
= 12133 12134
= 70 3651
spec 66 5 1742
spec 12136 1 12137
refl 12132
law 12139
subst 12135 59 64 12138 12140
= 1 12133
* 148 1
* 112 59
= 12143 12144
all 12145
spec 86 5 1742
spec 12146 1 12147
spec 84 12046 12148
subst 12142 12132 12126 12149 12140
subst 12129 12132 12130 12141 12150
subst 12129 12130 12048 12131 12151
* 17 3651
* 5 12153
* 112 3466
* 17 12155
= 12156 70
= 12155 1
* 3651 17
* 3466 1
* 5 448
= 12160 12161
spec 85 17 5183
spec 12162 17 12163
* 70 17
* 148 112
= 12166 1113
= 448 1113
spec 66 17 1742
spec 12168 1 12169
refl 12165
law 12171
subst 12167 70 3651 12170 12172
= 1 12166
spec 11004 1 11005
spec 12145 17 12175
subst 12174 12165 12153 12176 12172
subst 12158 12165 12159 12173 12177
subst 12158 12159 12125 12164 12178
refl 12154
law 12180
subst 12157 12153 12125 12179 12181
* 17 448
= 11092 12183
spec 12146 17 12147
spec 12184 3651 12185
subst 12124 12154 12126 12182 12186
subst 12124 12126 12048 12152 12187
refl 12121
law 12189
subst 12123 12115 12048 12188 12190
+ 1 12118
= 12119 12192
spec 53 10780 1742
refl 12116
law 12195
subst 12193 11065 10780 12194 12196
subst 12120 12121 12109 12191 12197
* 10758 376
+ 12117 11092
= 12199 12200
* 10782 8
* 10782 5
+ 12203 11001
= 12202 12204
all 12205
spec 74 10780 1742
spec 12206 51 12207
spec 12201 3651 12208
subst 12108 12116 12109 12198 12209
subst 12108 12109 12062 12114 12210
refl 12105
law 12212
subst 12107 12099 12062 12211 12213
+ 1 12102
= 12103 12215
= 12101 1
* 51 51
* 51 3651
+ 12218 12219
* 51 3466
+ 12218 12221
= 12222 1
+ 51 12219
+ 51 12221
= 12225 376
spec 56 3651 1742
refl 12224
law 12228
subst 12226 12219 3651 12227 12229
+ 1 12221
= 12222 12231
spec 56 51 1742
refl 12220
law 12234
subst 12232 12218 51 12233 12235
subst 12223 12224 12057 12230 12236
* 51 376
+ 12218 55
= 12238 12239
spec 11540 51 11541
spec 12240 3651 12241
subst 12217 12220 12057 12237 12242
refl 12100
law 12244
subst 12216 12098 12057 12243 12245
subst 12104 12105 12063 12214 12246
* 12059 1
+ 55 11092
= 12248 12249
spec 3646 10780 3647
spec 12250 12057 12251
subst 12061 12100 12063 12247 12252
subst 12061 12063 12051 12097 12253
* 12056 584
* 12059 3432
= 12256 12248
= 3432 1
+ 3651 51
+ 1 3466
= 12075 12260
spec 15 3651 1742
spec 12261 51 12262
s 3651
= 1 3470
= 3470 1
+ 3651 0
s 12267
= 3494 193
add0 3651
law 12270
refl 12268
law 12272
subst 12269 12267 3651 12271 12273
addS 3651 0
law 12275
subst 12266 12268 12264 12274 12276
refl 12259
law 12278
subst 12265 12259 12264 12277 12279
= 3432 193
refl 584
law 12282
subst 12281 70 3651 12170 12283
subst 12258 12264 12259 12280 12284
subst 12258 12259 12057 12263 12285
refl 12255
law 12287
subst 12257 584 12057 12286 12288
* 1 3432
= 12053 12290
= 12052 1
+ 10780 51
spec 12112 51 12113
s 10780
+ 10758 51
= 1 12296
= 12296 1
+ 10780 0
s 12299
+ 10758 0
s 12301
= 12302 193
add0 10780
law 12304
refl 12300
law 12306
subst 12303 12299 10780 12305 12307
addS 10780 0
law 12309
subst 12298 12300 12295 12308 12310
refl 12293
law 12312
subst 12297 12293 12295 12311 12313
= 12052 193
spec 12168 5 12169
refl 589
law 12317
subst 12315 69 10780 12316 12318
subst 12292 12295 12293 12314 12319
subst 12292 12293 12056 12294 12320
refl 590
law 12322
subst 12291 589 12056 12321 12323
subst 12055 12255 12058 12289 12324
subst 12055 12058 12051 12254 12325
subst 12054 590 12051 12326 12323
+ 12050 51
+ 3466 10758
+ 12064 12329
+ 12330 51
= 12331 1
+ 51 12049
+ 12048 12333
+ 12064 376
+ 51 12073
= 12335 12336
* 17 10785
+ 12338 8
+ 12338 1
+ 5 12340
= 12339 12341
all 12342
spec 34 12048 1742
spec 12343 51 12344
spec 12337 12049 12345
+ 12049 51
+ 12048 12347
+ 12329 51
+ 12064 12349
= 12350 12073
= 12349 1
+ 3651 12056
+ 3466 376
= 12354 12089
spec 12081 51 12082
spec 12355 10780 12356
+ 3651 12293
+ 3466 12296
= 12359 12075
refl 12358
law 12361
subst 12360 12293 12056 12294 12362
+ 12329 1
+ 3466 12110
= 12364 12365
+ 3471 5
+ 12367 1
= 12368 12078
all 12369
spec 23 3651 1742
spec 12370 10780 12371
spec 12366 51 12372
subst 12352 12358 12353 12363 12373
subst 12352 12353 12333 12357 12374
refl 12348
law 12376
subst 12351 12347 12333 12375 12377
+ 12330 1
+ 12064 12364
= 12379 12380
+ 12338 5
+ 12382 1
= 12383 12339
all 12384
spec 23 12048 1742
spec 12385 12049 12386
spec 12381 51 12387
subst 12332 12348 12334 12378 12388
subst 12332 12334 12051 12346 12389
s 12050
= 1 12331
+ 12050 0
s 12393
+ 12330 0
s 12395
= 12396 193
add0 12050
law 12398
refl 12394
law 12400
subst 12397 12393 12050 12399 12401
addS 12050 0
law 12403
subst 12332 12394 12391 12402 12404
refl 12328
law 12406
subst 12392 12328 12391 12405 12407
= 12044 193
= 12043 1
* 1 10780
+ 12411 5
+ 1 12412
* 17 12413
* 5 10758
+ 12415 17
+ 5 12416
* 112 12417
= 12418 1
* 17 12412
+ 70 12420
* 112 12416
+ 148 12422
= 12423 1
+ 3651 12420
+ 3466 12422
= 12426 12075
= 12422 1
* 17 12411
+ 12429 69
* 112 12415
+ 12431 535
= 12432 1
+ 12048 69
+ 12064 535
= 12435 12073
refl 12434
law 12437
subst 12436 69 10780 12316 12438
+ 1 535
= 12432 12440
= 12431 1
* 17 10780
* 1 12443
* 5 11437
= 12445 59
= 11437 1
* 10780 17
spec 12184 17 12185
* 69 17
= 11443 1113
refl 12450
law 12452
subst 12451 69 10780 12316 12453
= 1 11443
* 535 1
* 112 70
= 12456 12457
spec 11004 5 11005
spec 12458 17 12459
subst 12455 12450 12443 12460 12453
subst 12447 12450 12448 12454 12461
subst 12447 12448 12047 12449 12462
refl 12444
law 12464
subst 12446 12443 12047 12463 12465
* 3651 10780
spec 12162 10780 12163
* 70 10780
* 148 10758
= 12470 10759
refl 12469
law 12472
subst 12471 70 3651 12170 12473
= 1 12470
spec 12145 10780 12175
subst 12475 12469 12429 12476 12473
subst 12442 12469 12467 12474 12477
subst 12442 12467 12444 12468 12478
subst 12442 12444 12048 12466 12479
refl 12430
law 12481
subst 12441 12429 12048 12480 12482
subst 12433 12434 12062 12439 12483
+ 12415 1
* 112 12485
+ 12431 448
= 12486 12487
spec 10974 12411 10975
spec 12488 5 12489
subst 12428 12430 12062 12484 12490
refl 12425
law 12492
subst 12427 12420 12062 12491 12493
+ 1 12422
= 12423 12495
refl 12421
law 12497
subst 12496 70 3651 12170 12498
subst 12424 12425 12068 12494 12499
spec 10974 1 10975
spec 10167 12412 12501
subst 12419 12421 12068 12500 12502
subst 12419 12068 12050 12084 12503
= 12043 448
= 12042 1
+ 12412 1
+ 12416 5
= 12508 1
+ 12411 13
+ 12415 8
+ 5 12485
= 12511 12512
* 17 10782
+ 12514 8
+ 12514 1
+ 5 12516
= 12515 12517
all 12518
spec 34 12411 1742
spec 12519 1 12520
spec 12513 5 12521
+ 12411 8
+ 12415 18
= 12524 12485
refl 12523
law 12526
subst 12525 8 13 10349 12527
+ 12416 1
+ 12415 25
= 12529 12530
+ 12514 5
+ 12532 1
= 12533 12515
all 12534
spec 23 12411 1742
spec 12535 5 12536
spec 12531 1 12537
subst 12509 12523 12510 12528 12538
subst 12509 12510 12413 12522 12539
= 12042 13
= 12041 1
* 5 12057
* 17 3467
= 12544 1
+ 5 12411
spec 3010 12411 3011
* 5 3651
+ 10151 12548
* 17 3466
+ 10154 12550
= 12551 1
+ 5 12548
+ 17 12550
= 12554 25
= 12550 1
* 64 17
spec 11074 17 11075
* 59 17
* 69 112
= 12560 1113
refl 12559
law 12562
subst 12561 59 64 12138 12563
= 1 12560
spec 84 17 12148
subst 12565 12559 12548 12566 12563
subst 12556 12559 12557 12564 12567
subst 12556 12557 12411 12558 12568
refl 12553
law 12570
subst 12555 12548 12411 12569 12571
+ 1 12550
= 12551 12573
refl 12549
law 12575
subst 12574 10151 5 4992 12576
subst 12552 12553 12546 12572 12577
spec 10183 3651 10184
subst 12545 12549 12546 12578 12579
subst 12545 12546 12412 12547 12580
= 12041 70
refl 585
law 12583
subst 12582 584 12057 12286 12584
subst 12542 12543 12412 12581 12585
refl 586
law 12587
subst 12541 585 12412 12586 12588
subst 12506 12507 12413 12540 12589
refl 587
law 12591
subst 12505 586 12413 12590 12592
subst 12410 12414 12050 12504 12593
refl 588
law 12595
subst 12409 587 12050 12594 12596
subst 12045 12391 12328 12408 12597
subst 12045 12328 12051 12390 12598
subst 12045 12051 590 12327 12599
gen 12600
gen 12601
gen 12602
mp 594 12040 12603
intro 12604
* 6857 5
* 7477 1
s 12607
= 12606 12608
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
all 12613
imp 12614 89
= 58 341
imp 12616 89
all 12617
spec 8227 193 1742
spec 434 1 1742
mp 434 12619 12620
= 113 127
imp 12622 89
all 12623
imp 12624 89
spec 1986 112 1999
+ 193 5
= 12627 17
spec 603 5 1742
+ 6 17
= 12630 1
+ 51 13
+ 168 5
= 1 12633
= 12633 1
+ 5249 5
= 12636 1
+ 51 18
= 12638 376
refl 11571
law 12640
subst 12639 8 13 10349 12641
+ 5249 1
+ 51 25
= 12643 12644
spec 12093 5 12094
spec 12645 1 12646
subst 12637 11571 12632 12642 12647
= 12633 13
refl 7
law 12650
subst 12649 6 3006 3040 12651
subst 12635 12091 12632 12648 12652
subst 12634 7 12632 12653 12651
+ 376 5
spec 12093 1 12094
spec 12092 5 12656
= 12630 42
= 6 1
spec 15 1 1742
spec 14 51 12660
= 1 3009
= 3009 1
+ 1 0
s 12664
= 3017 193
add0 1
law 12667
refl 12665
law 12669
subst 12666 12664 1 12668 12670
addS 1 0
law 12672
subst 12663 12665 193 12671 12673
refl 3477
law 12675
subst 12662 3477 193 12674 12676
subst 12659 3477 376 12661 12677
refl 12627
law 12679
subst 12658 193 376 12678 12680
subst 12631 12655 12632 12657 12681
subst 12631 12632 7 12654 12682
subst 12631 7 17 1742 12683
mp 12628 12629 12684
intro 12685
mp 605 12626 12686
mp 12625 12687 1742
mp 340 12621 12688
* 8377 5
s 11963
= 12690 12691
imp 12692 89
all 12693
imp 12694 89
imp 12695 89
all 12696
imp 12697 89
* 6857 1
* 6856 6856
* 6856 12700
s 12701
= 12699 12702
imp 12703 89
all 12704
= 376 6856
imp 12706 89
all 12707
imp 12708 89
spec 533 562 1742
= 376 310
imp 12711 89
all 12712
imp 12713 89
imp 380 12714
imp 9676 12715
spec 446 168 1742
spec 12716 341 12717
mp 9672 12718 9707
mp 3169 12719 1742
mp 12709 12710 12720
* 740 847
s 12722
* 12723 5
s 11948
= 12724 12725
imp 12726 89
all 12727
imp 12728 89
imp 12729 89
all 12730
imp 12731 89
* 309 8376
* 3391 12733
+ 12734 5
* 8377 12735
= 12736 12691
imp 12737 89
all 12738
imp 12739 89
* 307 6856
* 3431 12741
+ 12742 1
spec 12730 12743 1742
* 6857 12743
* 7477 12742
s 12746
= 12745 12747
spec 12738 12742 1742
= 12736 1
* 6857 12742
+ 12751 12699
* 8377 12734
+ 12753 12690
= 12754 1
+ 12751 12702
* 8376 8376
* 8376 12757
s 12758
+ 12753 12759
= 12760 1
* 694 12742
s 12762
+ 12751 12763
* 7415 12734
s 12765
+ 12753 12766
= 12767 1
+ 6857 694
* 12769 12742
s 12770
+ 8377 7415
* 12772 12734
s 12773
* 1 12734
s 12775
= 12774 12776
= 1 7506
= 7506 1
+ 307 168
* 12780 263
s 12781
+ 309 307
* 12783 700
s 12784
= 12785 1
+ 6856 694
s 12787
= 1 12772
+ 8377 1
+ 8376 1
s 12791
= 12790 12792
spec 11 6856 1742
spec 12793 694 12794
refl 12769
law 12796
subst 12789 12769 12788 12795 12797
= 12785 193
* 12783 1
+ 747 490
= 12800 12801
+ 740 5
* 12803 1
+ 8977 59
= 12804 12805
all 12806
spec 80 307 1742
spec 12807 168 12808
spec 12802 263 12809
refl 12782
law 12811
subst 12799 12781 12787 12810 12812
subst 12786 12788 12769 12798 12813
s 5079
= 7506 12815
+ 307 17
s 12817
= 1 12783
addS 307 17
law 12820
refl 12780
law 12822
subst 12819 12780 12818 12821 12823
= 740 193
+ 309 112
= 1 12826
refl 12817
law 12828
subst 12827 12817 127 1742 12829
refl 309
law 12831
subst 12825 127 12817 12830 12832
subst 10320 12818 12780 12824 12833
refl 7477
law 12835
subst 12816 309 12780 12834 12836
subst 12779 12782 12769 12814 12837
subst 12778 7477 12769 12838 12836
refl 12771
law 12840
subst 12777 12769 7477 12839 12841
+ 12751 12762
s 12843
+ 12753 12765
s 12845
= 12846 193
= 1 12773
* 12772 1
* 8377 1
* 7415 1
+ 12850 12851
= 12849 12852
+ 12723 5
* 12854 1
* 12723 1
+ 12856 59
= 12855 12857
all 12858
spec 80 6857 1742
spec 12859 694 12860
spec 12853 12742 12861
refl 12770
law 12863
subst 12848 12770 12843 12862 12864
refl 12844
law 12866
subst 12847 12843 12770 12865 12867
addS 12751 12762
law 12869
subst 12768 12844 12771 12868 12870
subst 12768 12771 12747 12842 12871
+ 12753 193
= 12760 12873
= 1 12765
= 12765 1
* 168 3431
* 263 12741
* 12877 12878
* 700 12733
* 1 12880
= 12881 12758
* 307 3391
= 1 12883
= 12883 1
* 168 5
* 307 12886
* 307 17
* 309 12888
= 12889 747
refl 12887
law 12891
subst 12890 12886 263 1742 12892
+ 12415 3466
+ 10780 12894
+ 5 12895
= 1 12889
= 12889 1
+ 5 10780
* 3620 12899
* 3622 10763
= 12901 1
+ 12899 12894
+ 10763 1
+ 17 12110
= 12904 12905
spec 10057 10780 10058
spec 12906 12894 12907
* 51 12899
* 112 12899
+ 12909 12910
* 51 10763
* 127 10763
+ 12912 12913
= 12914 1
+ 12899 12910
+ 10763 12913
= 12917 12904
= 12913 1
+ 3466 12415
spec 3474 12415 3475
* 112 10780
+ 148 12922
* 127 10758
+ 146 12924
= 12925 1
+ 3466 12922
+ 3471 12924
= 12928 3472
= 12924 1
* 5 535
* 17 4899
= 12932 70
refl 12931
law 12934
subst 12933 535 10758 11144 12935
* 3466 17
* 3471 1
* 17 3479
= 12938 12939
spec 12146 112 12147
spec 12940 17 12941
* 148 17
* 146 112
= 12944 1113
refl 12943
law 12946
subst 12945 148 3466 3483 12947
= 1 12944
* 146 1
* 127 70
= 12950 12951
spec 5198 5 5199
spec 12952 17 12953
subst 12949 12943 12922 12954 12947
subst 12930 12943 12937 12948 12955
subst 12930 12937 12931 12942 12956
subst 12930 12931 12415 12936 12957
refl 12927
law 12959
subst 12929 12922 12415 12958 12960
+ 1 12924
= 12925 12962
refl 12923
law 12964
subst 12963 148 3466 3483 12965
subst 12926 12927 12920 12961 12966
* 127 25
+ 146 3479
= 12968 12969
* 341 8
+ 3704 3127
= 12971 12972
all 12973
spec 74 112 1742
spec 12974 5 12975
spec 12970 10780 12976
subst 12919 12923 12920 12967 12977
subst 12919 12920 12894 12921 12978
refl 12916
law 12980
subst 12918 12910 12894 12979 12981
+ 1 12913
= 12914 12983
= 12912 1
* 51 10780
+ 248 12986
+ 2975 11516
= 12988 1
+ 5 12986
+ 17 11516
= 12991 25
spec 56 10780 1742
refl 12990
law 12994
subst 12992 12986 10780 12993 12995
+ 1 11516
= 12988 12997
refl 12987
law 12999
subst 12998 248 5 3033 13000
subst 12989 12990 12899 12996 13001
spec 11536 10780 11542
subst 12985 12987 12899 13002 13003
refl 12911
law 13005
subst 12984 12909 12899 13004 13006
subst 12915 12916 12903 12982 13007
spec 3642 12899 3648
subst 12902 12911 12903 13008 13009
subst 12902 12903 12896 12908 13010
* 3620 12886
* 3622 12888
= 13013 3640
= 12888 1
* 5249 5
* 3620 17
= 13017 1
+ 248 69
+ 2975 535
= 13020 1
+ 5 69
+ 17 535
= 13023 25
refl 13022
law 13025
subst 13024 69 10780 12316 13026
= 13020 12440
refl 13019
law 13029
subst 13028 248 5 3033 13030
subst 13021 13022 12899 13027 13031
= 11616 11619
spec 3646 17 3647
spec 13033 5 13034
subst 13018 13019 12899 13032 13035
= 12888 3651
refl 12886
law 13038
subst 13037 168 5249 5292 13039
subst 13015 13016 12899 13036 13040
refl 13012
law 13042
subst 13014 12886 12899 13041 13043
* 1 12888
= 12889 13045
subst 13046 307 3620 3678 12892
subst 12898 13012 12900 13044 13047
subst 12898 12900 12896 13011 13048
subst 12897 12887 12896 13049 12892
* 5249 3617
+ 17 3471
* 3620 13052
= 13053 1
+ 10780 12415
+ 3617 13055
+ 10758 12514
+ 13052 13057
= 13058 1
+ 3466 13055
+ 5 13060
+ 3471 13057
+ 17 13062
= 13063 25
= 13062 1
+ 10780 12920
+ 3471 12514
+ 10758 13067
= 13068 12110
refl 13066
law 13070
subst 13069 12920 12894 12921 13071
+ 3471 12110
+ 10758 3472
= 13073 13074
+ 952 8
+ 952 1
+ 5 13077
= 13076 13078
all 13079
spec 34 3466 1742
spec 13080 10780 13081
spec 13075 12415 13082
subst 13065 13066 12895 13072 13083
refl 13061
law 13085
subst 13064 13060 12895 13084 13086
+ 13052 1
+ 17 3472
= 13088 13089
spec 10057 3466 10058
spec 13090 13055 13091
subst 13059 13061 12896 13087 13092
* 51 3617
* 17 3617
+ 13094 13095
* 51 13052
* 112 13052
+ 13097 13098
= 13099 1
+ 3617 13095
+ 13052 13098
= 13102 13088
= 13098 1
+ 69 12550
* 112 3471
+ 535 13106
= 13107 1
+ 10780 12550
+ 10758 13106
= 13110 12110
= 13106 1
* 10780 112
spec 12184 112 12185
* 535 127
= 13115 3480
refl 12560
law 13117
subst 13116 69 10780 12316 13118
= 1 13115
spec 12458 112 12459
subst 13120 12560 12550 13121 13118
subst 13112 12560 13113 13119 13122
subst 13112 13113 12415 13114 13123
refl 13109
law 13125
subst 13111 12550 12415 13124 13126
+ 1 13106
= 13107 13128
refl 13105
law 13130
subst 13129 69 10780 12316 13131
subst 13108 13109 13055 13127 13132
* 112 25
+ 535 448
= 13134 13135
spec 10974 5 10975
spec 13136 3466 13137
subst 13104 13105 13055 13133 13138
refl 13101
law 13140
subst 13103 13095 13055 13139 13141
+ 1 13098
= 13099 13143
= 13097 1
+ 248 12221
* 51 3471
+ 2975 13147
= 13148 1
+ 5 12221
+ 17 13147
= 13151 25
spec 56 3466 1742
refl 13150
law 13154
subst 13152 12221 3466 13153 13155
+ 1 13147
= 13148 13157
refl 13146
law 13159
subst 13158 248 5 3033 13160
subst 13149 13150 3617 13156 13161
spec 11536 3466 11542
subst 13145 13146 3617 13162 13163
refl 13096
law 13165
subst 13144 13094 3617 13164 13166
subst 13100 13101 13056 13142 13167
spec 13033 3617 13034
subst 13054 13096 13056 13168 13169
subst 13054 13056 12896 13093 13170
* 5249 3431
* 3620 3391
= 13173 11616
refl 13172
law 13175
subst 13174 3431 3617 3682 13176
* 1 3391
= 12883 13178
refl 12877
law 13180
subst 13179 168 5249 5292 13181
subst 12885 13172 13051 13177 13182
subst 12885 13051 12896 13171 13183
subst 12885 12896 12887 13050 13184
subst 12885 12887 6856 12893 13185
subst 12884 12877 6856 13186 13181
* 8376 1
= 13188 12758
= 1 12880
= 12880 1
* 263 307
* 13192 6856
* 700 309
* 13194 8376
* 1 8376
= 13195 13196
* 700 1
= 13198 5079
spec 66 263 1742
spec 13199 307 13200
refl 13193
law 13202
subst 13197 13192 6856 13201 13203
= 1 13195
* 13194 1
* 700 747
= 13206 13207
* 847 5
* 13209 1
* 847 59
= 13210 13211
all 13212
spec 86 263 1742
spec 13213 307 13214
spec 13208 6856 13215
subst 13205 13193 12878 13216 13203
subst 13191 13193 12700 13204 13217
refl 12878
law 13219
subst 13190 12878 12700 13218 13220
refl 12701
law 13222
subst 13189 12700 12878 13221 13223
subst 12882 6856 12877 13187 13224
* 3391 1
* 7415 13226
* 12883 13198
= 13227 13228
* 7461 59
* 847 1
* 310 13231
= 13230 13232
all 13233
* 5861 59
* 1086 70
= 13235 13236
all 13237
all 13238
spec 541 168 1742
spec 13239 263 13240
spec 13234 3431 13241
spec 13229 12741 13242
subst 12876 12879 12701 13225 13243
refl 12762
law 13245
subst 12875 12762 12701 13244 13246
refl 12756
law 13248
subst 12874 12701 12762 13247 13249
subst 12761 12764 12747 12872 13250
+ 12753 1
= 12754 13252
refl 12752
law 13254
subst 13253 12699 12702 1742 13255
subst 12755 12756 12747 13251 13256
+ 12734 1
* 8377 13258
+ 12753 12850
= 13259 13260
* 12723 8
+ 12724 12856
= 13262 13263
all 13264
spec 74 6857 1742
spec 13265 12742 13266
spec 13261 1 13267
subst 12750 12752 12747 13257 13268
mp 12748 12749 13269
intro 13270
mp 12740 12744 13271
intro 13272
mp 12732 1742 13273
intro 13274
gen 13275
mp 12705 12721 13276
intro 13277
dne 13278
mp 12698 1742 13279
intro 13280
gen 13281
mp 12618 12689 13282
intro 13283
dne 13284
mp 12615 1742 13285
intro 13286
gen 13287
mp 218 1742 13288
intro 13289
dne 13290
intro 13291
intro 13292
intro 13293
intro 13294
gen 13295
gen 13296
gen 13297
gen 13298
mp 583 12605 13299
intro 13300
* 4899 69
= 13302 1
* 112 83
* 112 69
* 127 13305
= 13306 1
* 112 11073
* 146 148
= 1 13309
spec 12952 70 12953
refl 537
law 13312
subst 13310 537 13308 13311 13313
= 13306 3479
= 13305 1
* 17 148
= 1 13317
= 13317 1
= 13317 70
refl 11073
law 13321
subst 13320 70 3651 12170 13322
subst 13319 12548 12411 12569 13323
subst 13318 11073 12411 13324 13322
* 17 64
= 12922 1
* 1 69
= 12931 59
refl 13328
law 13330
subst 13329 69 10780 12316 13331
* 3651 5
spec 12162 5 12163
* 70 5
= 12943 3651
refl 13335
law 13337
subst 13336 70 3651 12170 13338
= 1 12943
spec 12145 5 12175
subst 13340 13335 13326 13341 13338
subst 13327 13335 13333 13339 13342
subst 13327 13333 13328 13334 13343
subst 13327 13328 12411 13332 13344
= 13305 448
refl 83
law 13347
subst 13346 59 64 12138 13348
subst 13316 13326 12411 13345 13349
subst 13316 12411 11073 13325 13350
refl 13304
law 13352
subst 13315 83 11073 13351 13353
subst 13307 13308 537 13314 13354
spec 11452 59 11453
subst 13303 13304 537 13355 13356
gen 13357
gen 13358
gen 13359
gen 13360
mp 542 13301 13361
intro 13362
spec 524 1 1742
mp 380 13364 1742
* 168 1
* 17 12046
s 13367
= 13366 13368
imp 13369 89
all 13370
imp 13371 89
s 59
* 6 13373
= 13374 528
spec 13370 13373 1742
s 64
* 193 13377
* 1 1
* 1 13379
s 13380
= 13378 13381
subst 1479 5 193 1742 4401
* 6 5
s 13384
* 7094 13385
= 13386 1
+ 13379 13380
+ 13379 13388
+ 13379 13389
+ 1 13390
+ 1 13391
+ 1 13392
+ 51 13393
+ 51 13394
* 193 193
* 193 13396
s 13397
* 6 6
* 6 13399
s 13400
= 1 13401
= 13401 1
+ 13394 51
+ 526 527
+ 526 13405
+ 526 13406
+ 5 13407
+ 5 13408
+ 5 13409
+ 51 13410
+ 13411 51
= 13412 1
+ 13393 51
+ 51 13414
+ 13410 51
+ 51 13416
= 13417 376
= 13416 1
+ 51 13392
+ 1 13420
spec 11572 13392 11574
+ 13392 51
+ 1 13423
+ 13409 51
+ 5 13425
= 13426 8
= 13425 1
+ 51 13391
+ 1 13429
spec 11572 13391 11574
+ 13391 51
+ 1 13432
+ 13408 51
+ 5 13434
= 13435 8
= 13434 1
+ 51 13390
+ 1 13438
spec 11572 13390 11574
+ 13390 51
+ 1 13441
+ 13407 51
+ 5 13443
= 13444 8
= 13443 1
+ 51 13389
+ 13379 13447
+ 526 376
+ 526 1
+ 51 13450
= 13449 13451
+ 12046 8
+ 12046 1
+ 5 13454
= 13453 13455
all 13456
spec 34 13379 1742
spec 13457 51 13458
spec 13452 13389 13459
+ 13389 51
+ 13379 13461
+ 13406 51
+ 526 13463
= 13464 13450
= 13463 1
+ 51 13388
+ 13379 13467
spec 13452 13388 13459
+ 13388 51
+ 13379 13470
+ 13405 51
+ 526 13472
= 13473 13450
= 13472 1
+ 51 13380
+ 13379 13476
spec 13452 13380 13459
+ 13380 51
+ 13379 13479
+ 527 51
+ 526 13481
= 13482 13450
+ 527 1
+ 1 527
= 13484 13485
spec 15 13380 1742
spec 13486 51 13487
refl 13480
law 13489
subst 13483 13479 13476 13488 13490
+ 13405 1
+ 526 13484
= 13492 13493
+ 12046 5
+ 13495 1
= 13496 13453
all 13497
spec 23 13379 1742
spec 13498 13380 13499
spec 13494 51 13500
subst 13475 13480 13477 13491 13501
subst 13475 13477 13467 13478 13502
refl 13471
law 13504
subst 13474 13470 13467 13503 13505
+ 13406 1
+ 526 13492
= 13507 13508
spec 13498 13388 13499
spec 13509 51 13510
subst 13466 13471 13468 13506 13511
subst 13466 13468 13447 13469 13512
refl 13462
law 13514
subst 13465 13461 13447 13513 13515
+ 13407 1
+ 526 13507
= 13517 13518
spec 13498 13389 13499
spec 13519 51 13520
subst 13446 13462 13448 13516 13521
subst 13446 13448 13438 13460 13522
refl 13442
law 13524
subst 13445 13441 13438 13523 13525
+ 13408 1
+ 5 13517
= 13527 13528
spec 22 13390 10100
spec 13529 51 13530
subst 13437 13442 13439 13526 13531
subst 13437 13439 13429 13440 13532
refl 13433
law 13534
subst 13436 13432 13429 13533 13535
+ 13409 1
+ 5 13527
= 13537 13538
spec 22 13391 10100
spec 13539 51 13540
subst 13428 13433 13430 13536 13541
subst 13428 13430 13420 13431 13542
refl 13424
law 13544
subst 13427 13423 13420 13543 13545
+ 13410 1
+ 5 13537
= 13547 13548
spec 22 13392 10100
spec 13549 51 13550
subst 13419 13424 13421 13546 13551
subst 13419 13421 13394 13422 13552
refl 13415
law 13554
subst 13418 13414 13394 13553 13555
+ 13411 1
+ 51 13547
= 13557 13558
spec 12093 13393 12094
spec 13559 51 13560
subst 13413 13415 13395 13556 13561
s 13394
= 1 13412
+ 13394 0
s 13565
+ 13411 0
s 13567
= 13568 193
add0 13394
law 13570
refl 13566
law 13572
subst 13569 13565 13394 13571 13573
addS 13394 0
law 13575
subst 13413 13566 13563 13574 13576
refl 13404
law 13578
subst 13564 13404 13563 13577 13579
= 13401 193
= 13400 1
+ 1 13379
+ 1 13583
+ 51 13584
* 376 13585
+ 5 526
+ 5 13587
+ 51 13588
* 3006 13589
= 13590 1
+ 1 13389
+ 13585 13592
+ 5 13406
+ 13589 13594
= 13595 1
+ 13584 13592
+ 51 13597
+ 13588 13594
+ 51 13599
= 13600 376
= 13599 1
+ 13583 13592
+ 1 13603
+ 13587 13594
+ 5 13605
= 13606 8
= 13605 1
+ 13379 13592
+ 1 13609
+ 526 13594
+ 5 13611
= 13612 8
+ 526 8
+ 5 13450
= 13614 13615
spec 13457 1 13458
spec 13616 13389 13617
refl 13610
law 13619
subst 13613 13609 13391 13618 13620
+ 13587 1
= 13622 13615
spec 22 13379 10100
spec 13623 13592 13624
subst 13608 13610 13392 13621 13625
refl 13604
law 13627
subst 13607 13603 13392 13626 13628
+ 13588 1
+ 5 13622
= 13630 13631
spec 22 13583 10100
spec 13632 13592 13633
subst 13602 13604 13393 13629 13634
refl 13598
law 13636
subst 13601 13597 13393 13635 13637
+ 13589 1
+ 51 13630
= 13639 13640
spec 12093 13584 12094
spec 13641 13592 13642
subst 13596 13598 13394 13638 13643
* 51 13585
* 1 13585
+ 13645 13646
* 51 13589
* 5 13589
+ 13648 13649
= 13650 1
+ 13585 13646
+ 13589 13649
= 13653 13639
= 13649 1
* 1 13584
+ 52 13656
* 5 13588
+ 10151 13658
= 13659 1
+ 1 13656
+ 5 13658
= 13662 8
= 13658 1
* 1 13583
+ 13379 13665
* 5 13587
+ 526 13667
= 13668 13450
* 5 8
+ 526 59
= 13670 13671
spec 73 1 10204
spec 13672 13379 13673
refl 13666
law 13675
subst 13669 13665 13388 13674 13676
spec 13672 13583 13673
subst 13664 13666 13389 13677 13678
refl 13661
law 13680
subst 13663 13656 13389 13679 13681
+ 1 13658
= 13659 13683
refl 13657
law 13685
subst 13684 52 1 10212 13686
subst 13660 13661 13592 13682 13687
spec 10219 13584 10220
subst 13655 13657 13592 13688 13689
refl 13652
law 13691
subst 13654 13646 13592 13690 13692
+ 1 13649
= 13650 13694
= 13648 1
* 51 13584
+ 12218 13697
* 51 13588
+ 12218 13699
= 13700 1
+ 51 13697
+ 51 13699
= 13703 376
= 13699 1
* 51 13583
+ 55 13706
* 51 13587
+ 248 13708
= 13709 1
+ 1 13706
+ 5 13708
= 13712 8
= 13708 1
* 51 13379
+ 55 13715
* 51 526
+ 248 13717
= 13718 1
+ 1 13715
+ 5 13717
= 13721 8
spec 56 13379 1742
refl 13720
law 13724
subst 13722 13715 13379 13723 13725
+ 1 13717
= 13718 13727
refl 13716
law 13729
subst 13728 55 1 10688 13730
subst 13719 13720 13583 13726 13731
spec 11540 1 11541
spec 11539 13379 13733
subst 13714 13716 13583 13732 13734
refl 13711
law 13736
subst 13713 13706 13583 13735 13737
+ 1 13708
= 13709 13739
refl 13707
law 13741
subst 13740 55 1 10688 13742
subst 13710 13711 13584 13738 13743
spec 11539 13583 13733
subst 13705 13707 13584 13744 13745
refl 13702
law 13747
subst 13704 13697 13584 13746 13748
+ 1 13699
= 13700 13750
refl 13698
law 13752
subst 13751 12218 51 12233 13753
subst 13701 13702 13585 13749 13754
spec 12240 13584 12241
subst 13696 13698 13585 13755 13756
refl 13647
law 13758
subst 13695 13645 13585 13757 13759
subst 13651 13652 13593 13693 13760
spec 3646 1 3647
spec 3645 13585 13762
subst 13591 13647 13593 13761 13763
subst 13591 13593 13394 13644 13764
* 376 13396
* 3006 13399
= 13767 3643
= 13399 1
* 376 376
* 3006 3006
= 13771 1
+ 376 13583
spec 12092 13583 12656
* 1 376
+ 12238 13775
* 51 3006
* 5 3006
+ 13777 13778
= 13779 1
+ 376 13775
+ 3006 13778
= 13782 12091
= 13778 1
+ 52 13379
+ 10151 526
+ 1 526
= 13786 13787
refl 13785
law 13789
subst 13788 52 1 10212 13790
spec 10219 1 10220
subst 13784 13785 13583 13791 13792
refl 13781
law 13794
subst 13783 13775 13583 13793 13795
+ 1 13778
= 13779 13797
= 13777 1
+ 12218 248
= 13800 1
+ 51 55
+ 51 248
= 13803 376
refl 13802
law 13805
subst 13804 55 1 10688 13806
+ 1 248
= 13800 13808
refl 12239
law 13810
subst 13809 12218 51 12233 13811
subst 13801 13802 376 13807 13812
spec 12240 1 12241
subst 13799 12239 376 13813 13814
refl 13776
law 13816
subst 13798 12238 376 13815 13817
subst 13780 13781 13773 13796 13818
spec 3645 376 13762
subst 13772 13776 13773 13819 13820
subst 13772 13773 13585 13774 13821
* 376 193
* 3006 6
= 13824 3643
refl 13823
law 13826
subst 13825 193 376 12678 13827
* 1 6
= 13399 13829
refl 13396
law 13831
subst 13830 193 376 12678 13832
subst 13769 13823 13770 13828 13833
subst 13769 13770 13585 13822 13834
refl 13766
law 13836
subst 13768 13396 13585 13835 13837
* 1 13399
= 13400 13839
refl 13397
law 13841
subst 13840 193 376 12678 13842
subst 13582 13766 13586 13838 13843
subst 13582 13586 13394 13765 13844
refl 13398
law 13846
subst 13581 13397 13394 13845 13847
subst 13403 13563 13404 13580 13848
subst 13403 13404 13395 13562 13849
subst 13402 13398 13395 13850 13847
+ 51 376
+ 51 13583
* 13852 13853
+ 51 3006
+ 51 13587
* 13855 13856
= 13857 1
+ 1 13592
+ 51 13859
+ 13853 13860
+ 5 13594
+ 51 13862
+ 13856 13863
= 13864 1
+ 13583 13860
+ 51 13866
+ 13587 13863
+ 51 13868
= 13869 376
= 13868 1
+ 13379 13860
+ 1 13872
+ 526 13863
+ 5 13874
= 13875 8
= 13874 1
+ 13379 13859
+ 51 13878
+ 526 13862
+ 51 13880
= 13881 376
= 13880 1
spec 13616 13592 13617
subst 13883 13610 13392 13621 13884
refl 13879
law 13886
subst 13882 13878 13392 13885 13887
spec 13452 13859 13459
subst 13877 13879 13420 13888 13889
refl 13873
law 13891
subst 13876 13872 13420 13890 13892
spec 13623 13860 13624
subst 13871 13873 13421 13893 13894
subst 13871 13421 13394 13422 13895
refl 13867
law 13897
subst 13870 13866 13394 13896 13898
+ 13856 1
+ 51 13622
= 13900 13901
spec 12093 13583 12094
spec 13902 13860 13903
subst 13865 13867 13395 13899 13904
* 51 13853
* 376 13853
+ 13906 13907
* 51 13856
* 3006 13856
+ 13909 13910
= 13911 1
+ 13853 13907
+ 13856 13910
= 13914 13900
= 13910 1
+ 1 13388
+ 13853 13917
+ 5 13405
+ 13856 13919
= 13920 1
+ 13583 13917
+ 51 13922
+ 13587 13919
+ 51 13924
= 13925 376
= 13924 1
+ 13379 13917
+ 1 13928
+ 526 13919
+ 5 13930
= 13931 8
spec 13616 13388 13617
refl 13929
law 13934
subst 13932 13928 13592 13933 13935
spec 13623 13917 13624
subst 13927 13929 13859 13936 13937
refl 13923
law 13939
subst 13926 13922 13859 13938 13940
spec 13902 13917 13903
subst 13921 13923 13860 13941 13942
* 1 13853
+ 13906 13944
* 5 13856
+ 13909 13946
= 13947 1
+ 13853 13944
+ 13856 13946
= 13950 13900
= 13946 1
+ 52 13665
+ 10151 13667
= 13954 1
+ 1 13665
+ 5 13667
= 13957 8
refl 13956
law 13959
subst 13958 13665 13388 13674 13960
+ 1 13667
= 13954 13962
refl 13953
law 13964
subst 13963 52 1 10212 13965
subst 13955 13956 13917 13961 13966
spec 10219 13583 10220
subst 13952 13953 13917 13967 13968
refl 13949
law 13970
subst 13951 13944 13917 13969 13971
+ 1 13946
= 13947 13973
= 13909 1
+ 12218 13706
+ 12218 13708
= 13977 1
+ 51 13706
+ 51 13708
= 13980 376
refl 13979
law 13982
subst 13981 13706 13583 13735 13983
= 13977 13739
refl 13976
law 13986
subst 13985 12218 51 12233 13987
subst 13978 13979 13853 13984 13988
spec 12240 13583 12241
subst 13975 13976 13853 13989 13990
refl 13945
law 13992
subst 13974 13906 13853 13991 13993
subst 13948 13949 13918 13972 13994
spec 3645 13853 13762
subst 13916 13945 13918 13995 13996
subst 13916 13918 13860 13943 13997
refl 13913
law 13999
subst 13915 13907 13860 13998 14000
+ 1 13910
= 13911 14002
refl 13908
law 14004
subst 14003 13906 13853 13991 14005
subst 13912 13913 13861 14001 14006
* 13855 1
+ 55 3643
= 14008 14009
spec 3646 376 3647
spec 14010 13853 14011
subst 13858 13908 13861 14007 14012
subst 13858 13861 13395 13905 14013
* 193 1
s 14015
* 13852 14016
* 13855 13385
= 14018 14008
= 13385 1
+ 13583 51
+ 13587 51
= 14022 1
+ 51 13379
+ 1 14024
spec 11572 13379 11574
+ 13379 51
+ 1 14027
+ 526 51
+ 5 14029
= 14030 8
= 13450 13787
spec 15 13379 1742
spec 14032 51 14033
refl 14028
law 14035
subst 14031 14027 14024 14034 14036
spec 13623 51 13624
subst 14023 14028 14025 14037 14038
subst 14023 14025 13853 14026 14039
s 13583
= 1 14022
+ 13583 0
s 14043
+ 13587 0
s 14045
= 14046 193
add0 13583
law 14048
refl 14044
law 14050
subst 14047 14043 13583 14049 14051
addS 13583 0
law 14053
subst 14023 14044 14041 14052 14054
refl 14021
law 14056
subst 14042 14021 14041 14055 14057
= 13385 193
= 13384 1
* 376 1
* 3006 5
= 14062 1
+ 55 13379
+ 248 526
= 14065 13787
refl 14064
law 14067
subst 14066 55 1 10688 14068
spec 3645 1 13762
subst 14063 14064 13583 14069 14070
= 13384 64
refl 14015
law 14073
subst 14072 193 376 12678 14074
subst 14060 14061 13583 14071 14075
refl 14016
law 14077
subst 14059 14015 13583 14076 14078
subst 14020 14041 14021 14058 14079
subst 14020 14021 13853 14040 14080
refl 14017
law 14082
subst 14019 14016 13853 14081 14083
* 1 13385
= 13386 14085
s 193
= 7094 1
+ 376 51
+ 3006 51
= 14090 1
+ 51 3477
+ 51 3009
= 14093 376
refl 14092
law 14095
subst 14094 3477 376 12661 14096
spec 12092 51 12656
subst 14091 14092 13852 14097 14098
s 376
= 1 14090
+ 376 0
s 14102
+ 3006 0
s 14104
= 14105 193
add0 376
law 14107
refl 14103
law 14109
subst 14106 14102 376 14108 14110
addS 376 0
law 14112
subst 14091 14103 14100 14111 14113
refl 14089
law 14115
subst 14101 14089 14100 14114 14116
= 7094 193
refl 14087
law 14119
subst 14118 193 376 12678 14120
subst 14088 14100 14089 14117 14121
subst 14088 14089 13852 14099 14122
* 14087 14016
refl 14124
law 14125
subst 14086 14087 13852 14123 14126
subst 13387 14017 13854 14084 14127
subst 13387 13854 13395 14014 14128
subst 13387 13395 13398 13851 14129
subst 13382 193 5 13383 14130
mp 13375 13376 14131
intro 14132
mp 13372 1742 14133
intro 14134
gen 14135
mp 196 13365 14136
intro 14137
dne 14138
intro 14139
gen 14140
mp 534 13363 14141
intro 14142
spec 198 1 1742
mp 380 4276 1742
mp 4272 14145 4286
intro 14146
mp 192 14144 14147
intro 14148
gen 14149
mp 525 14143 14150
intro 14151
imp 512 89
all 14153
= 8770 17
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 792 14159
imp 14160 89
imp 14161 89
all 14162
imp 14163 89
* 193 5
spec 502 14165 1742
spec 14164 17 14166
imp 800 89
all 14168
imp 14169 89
spec 14168 1 1742
imp 8777 800
* 563 1
+ 14173 5
= 14174 263
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 6586 14179
imp 14180 89
imp 14181 6595
all 14182
= 505 700
imp 14184 89
all 14185
imp 14186 89
imp 14187 89
imp 273 14188
imp 14189 89
= 700 275
imp 14191 89
all 14192
imp 14193 89
imp 14194 89
imp 273 14195
imp 14196 89
imp 14190 14197
all 14198
all 14199
spec 516 112 1742
spec 14200 17 14201
spec 14183 5 14202
spec 14172 1 14203
mp 512 14204 1742
mp 282 14171 14205
intro 14206
mp 14170 1742 14207
intro 14208
gen 14209
mp 14154 14167 14210
intro 14211
dne 14212
gen 14213
gen 14214
gen 14215
mp 523 14152 14216
intro 14217
mp 511 1742 8916
intro 14219
dne 14220
mp 273 1742 14221
mp 509 1742 1742
intro 14223
intro 14224
mp 511 1742 14225
intro 14226
dne 14227
spec 646 1 1742
= 341 1
= 1 8929
subst 14231 505 127 1742 8940
subst 14230 505 275 8941 14232
mp 276 14229 14233
intro 14234
mp 648 1742 14235
intro 14236
gen 14237
mp 508 14228 14238
intro 14239
dne 14240
mp 279 14222 14241
intro 14242
intro 14243
gen 14244
gen 14245
gen 14246
gen 14247
mp 517 14218 14248
intro 14249
= 491 168
imp 14251 89
all 14252
imp 14253 89
imp 14254 89
imp 489 14255
imp 14256 89
imp 14257 89
all 14258
imp 14259 89
imp 501 14260
all 14261
= 7 168
imp 14263 89
all 14264
imp 14265 89
+ 13366 5
= 14267 0
imp 14268 89
all 14269
imp 14270 89
imp 14271 89
imp 14266 14272
imp 14273 89
imp 14274 89
all 14275
imp 14276 89
ind 501
+ 58 0
= 14279 0
imp 14280 89
all 14281
imp 14282 89
imp 14283 89
imp 434 14284
imp 14285 89
spec 14275 0 1742
mp 434 1742 12620
* 193 0
+ 14289 0
= 14290 0
spec 14281 0 1742
* 6 0
+ 14293 0
= 14294 1
mul0 193
law 14296
add0 14289
law 14298
subst 14295 14289 0 14297 14299
mp 14291 14292 14300
intro 14301
mp 14283 14288 14302
intro 14303
mp 14286 14287 14304
intro 14305
mp 14277 14278 14306
+ 747 5
= 14308 307
imp 14309 89
all 14310
imp 14311 89
imp 14312 89
imp 11727 14313
imp 14314 89
imp 14315 89
all 14316
imp 14317 89
mp 495 1742 1742
intro 14319
intro 14320
mp 497 1742 14321
intro 14322
dne 14323
+ 8977 5
= 14325 309
imp 14326 89
all 14327
imp 14328 89
imp 14329 89
imp 11810 14330
imp 14331 89
imp 14332 89
all 14333
imp 14334 89
= 6 307
imp 14336 89
= 6795 309
imp 14338 89
all 14339
imp 14340 89
+ 747 168
= 14342 307
imp 14343 89
all 14344
imp 14345 89
imp 14346 89
imp 14341 14347
imp 14348 89
spec 14333 6 1742
imp 3002 89
= 6800 5
imp 14352 89
all 14353
imp 14354 89
imp 14351 14355
imp 1994 14356
spec 210 6 1742
spec 14357 307 14358
mp 8105 14359 1742
mp 14337 14360 1742
mp 14341 1742 14361
+ 490 6
= 14363 168
spec 14344 1 1742
+ 310 168
= 14366 1
s 491
s 8962
= 14369 193
refl 14368
law 14371
subst 14370 491 17 1742 14372
addS 490 5
law 14374
subst 14367 14368 168 14373 14375
mp 14364 14365 14376
intro 14377
mp 14346 14362 14378
intro 14379
mp 14349 14350 14380
intro 14381
mp 14335 1742 14382
intro 14383
+ 747 0
= 14385 307
imp 14386 89
all 14387
imp 14388 89
imp 14389 89
imp 9676 14390
imp 14391 89
spec 14333 0 1742
spec 434 112 1742
mp 9676 1742 14394
* 307 193
+ 14396 0
= 14397 168
spec 14387 193 1742
+ 9398 0
= 14400 1
+ 490 307
= 9244 1
+ 64 1
+ 64 168
= 14404 14405
= 1 309
subst 2760 6 307 1742 2762
refl 307
law 14409
subst 14407 307 6 14408 14410
+ 58 6
refl 14412
law 14413
subst 14406 6 307 14411 14414
subst 14403 14363 168 14376 14415
mulS 307 1
law 14417
add0 14396
law 14419
subst 14401 14396 14402 14418 14420
subst 14401 14402 168 14416 14421
mp 14398 14399 14422
intro 14423
mp 14389 14395 14424
intro 14425
mp 14392 14393 14426
intro 14427
mp 14335 1742 14428
intro 14429
mp 14337 14384 14430
intro 14431
dne 14432
mp 14335 1742 14433
intro 14434
gen 14435
mp 494 14324 14436
intro 14437
dne 14438
intro 14439
mp 497 1742 9135
intro 14441
dne 14442
mp 489 14440 14443
mp 14318 1742 14444
intro 14445
gen 14446
mp 500 1742 14447
intro 14448
dne 14449
intro 14450
gen 14451
mp 14262 14307 14452
gen 14453
mp 503 14250 14454
intro 14455
= 8 307
imp 14457 89
all 14458
imp 14459 89
imp 14460 471
imp 380 14461
all 14462
imp 14463 475
imp 14464 89
imp 14465 89
imp 380 14466
imp 14467 89
imp 14468 89
all 14469
imp 14470 89
imp 483 14471
all 14472
= 8 0
imp 14474 89
all 14475
imp 14476 89
imp 14477 471
imp 380 14478
all 14479
imp 14480 200
imp 14481 89
imp 14482 89
imp 380 14483
imp 14484 89
imp 14485 89
all 14486
imp 14487 89
ind 483
= 59 168
imp 14490 89
all 14491
imp 14492 89
imp 14477 14493
imp 380 14494
all 14495
imp 102 89
imp 14496 14497
imp 14498 89
imp 14499 89
imp 434 14500
imp 14501 89
spec 14486 193 1742
= 376 0
imp 14504 89
all 14505
imp 14506 89
spec 181 0 1742
spec 2748 1 2749
spec 2747 0 14509
mp 380 14510 1742
mp 14477 14511 1742
mp 14507 14508 14512
intro 14513
dne 14514
intro 14515
intro 14516
gen 14517
mp 14496 1742 14518
mp 102 14519 8752
intro 14520
mp 14499 14288 14521
intro 14522
mp 14502 14503 14523
intro 14524
mp 14488 14489 14525
= 8 309
imp 14527 89
all 14528
imp 14529 89
imp 14530 471
imp 380 14531
all 14532
imp 811 89
imp 14533 14534
imp 14535 89
imp 14536 89
imp 380 14537
imp 14538 89
imp 14539 89
all 14540
imp 14541 89
* 5 168
= 376 14543
imp 14544 89
all 14545
imp 14546 89
* 17 307
= 59 14548
imp 14549 89
all 14550
imp 14551 89
imp 14460 14552
imp 380 14553
all 14554
= 113 14543
imp 14556 89
all 14557
imp 14558 89
imp 14559 89
imp 14555 14560
imp 14561 89
imp 14562 89
imp 14547 14563
imp 14564 89
spec 14540 13829 1742
= 376 168
imp 14567 89
all 14568
imp 14569 89
spec 445 6 4403
mp 380 14571 1742
spec 434 5 1742
mp 14570 14572 14573
mp 14547 1742 14574
imp 2760 89
= 70 112
imp 14577 89
all 14578
imp 14579 89
= 70 148
imp 14581 89
all 14582
imp 14583 89
imp 14580 14584
spec 459 1 1742
spec 458 5 14586
spec 14585 168 14587
imp 550 598
imp 380 14589
spec 14590 1 1742
mp 380 14591 1742
spec 461 17 11929
spec 209 168 11927
mp 14460 14594 1742
mp 14576 14595 1742
mp 489 14593 14596
mp 467 14592 14597
mp 471 14588 14598
mp 14552 1742 14599
intro 14600
= 64 14543
spec 14550 5 1742
= 3651 14548
subst 4283 1 168 1742 4285
* 1 307
= 490 14606
spec 66 168 1742
spec 14607 5 14608
subst 14604 168 1 14605 14609
mp 14602 14603 14610
intro 14611
mp 14552 1742 14612
intro 14613
mp 14576 14601 14614
intro 14615
dne 14616
intro 14617
intro 14618
gen 14619
mp 14555 1742 14620
= 8 14543
imp 14622 89
all 14623
imp 14624 89
spec 7915 1 7916
spec 9625 13829 14626
mp 121 14627 1742
spec 386 1 1742
spec 385 6 14629
mp 14570 14630 14573
mp 14625 14628 14631
mp 14559 14621 14632
intro 14633
mp 14562 14575 14634
intro 14635
mp 14565 14566 14636
intro 14637
intro 14638
mp 121 1742 1742
intro 14640
intro 14641
mp 476 1742 14642
intro 14643
dne 14644
mp 121 14639 14645
intro 14646
mp 474 1742 1742
intro 14648
intro 14649
mp 476 1742 14650
intro 14651
dne 14652
mp 474 14647 14653
intro 14654
mp 477 1742 1742
intro 14656
intro 14657
mp 479 1742 14658
intro 14659
dne 14660
mp 477 14655 14661
intro 14662
mp 479 1742 8071
intro 14664
dne 14665
mp 380 14663 14666
intro 14667
mp 480 14668 1742
mp 14542 1742 14669
intro 14670
gen 14671
mp 482 1742 14672
intro 14673
dne 14674
intro 14675
gen 14676
mp 14473 14526 14677
gen 14678
mp 485 14456 14679
intro 14680
+ 3013 1
= 14682 3009
imp 14683 89
all 14684
imp 14685 89
= 5325 18
imp 14687 89
all 14688
imp 14689 89
imp 14690 2234
all 14691
spec 166 5 1742
spec 14692 1 14693
spec 164 51 14694
= 169 3009
imp 14696 89
all 14697
imp 14698 89
= 14682 168
imp 14700 89
all 14701
imp 14702 89
+ 3654 1
= 14704 307
imp 14705 89
all 14706
imp 14707 89
= 14704 5
imp 14709 89
all 14710
imp 14711 89
imp 1994 14712
imp 14708 14713
+ 3659 1
= 14715 17
imp 14716 89
all 14717
imp 14718 89
= 14715 5
imp 14720 89
all 14721
imp 14722 89
imp 108 14723
imp 14719 14724
all 14725
spec 125 3009 1742
spec 14726 6 14727
spec 14714 3477 14728
= 3009 6
imp 3015 14712
spec 110 3009 1742
spec 14731 6 14732
subst 2760 6 3006 3040 2762
subst 3015 3006 6 14734 3012
mp 14730 14733 14735
mp 14703 14729 14736
= 7 3009
imp 14738 89
all 14739
imp 14740 89
= 308 168
imp 14742 89
all 14743
imp 14744 89
imp 186 1994
imp 14745 14746
spec 2970 193 2972
spec 14747 3477 14748
mp 173 14749 1742
= 193 3477
imp 12659 186
spec 110 193 1742
spec 14752 3477 14753
subst 12662 3477 376 12661 12676
subst 12659 376 3477 14755 12678
mp 14751 14754 14756
mp 14741 14750 14757
mp 14699 14737 14758
mp 14686 14695 14759
intro 14760
gen 14761
gen 14762
mp 463 14681 14763
intro 14764
= 3479 535
imp 14766 89
all 14767
imp 14768 89
* 112 64
= 14770 69
spec 14767 64 1742
* 127 10780
= 14773 1
* 448 5
* 3080 17
= 14776 3651
refl 14775
law 14778
subst 14777 448 17 1742 14779
= 1 14776
spec 5194 5 5200
subst 14781 14775 14770 14782 14779
subst 14774 14775 69 14780 14783
mp 14771 14772 14784
intro 14785
mp 14769 1742 14786
intro 14787
gen 14788
mp 451 1742 14789
intro 14790
dne 14791
intro 14792
gen 14793
gen 14794
gen 14795
mp 460 14765 14796
intro 14797
+ 12218 1
= 14799 69
imp 14800 89
all 14801
imp 14802 89
= 376 12218
imp 14804 89
all 14805
imp 14806 89
= 14799 5
imp 14808 89
all 14809
imp 14810 89
imp 14811 380
imp 14807 14812
spec 2748 12218 2749
spec 14813 59 14814
= 51 12218
= 51 1
imp 14817 380
spec 110 51 1742
spec 14818 12218 14819
= 1 12218
refl 12218
law 14822
subst 14821 12218 51 12233 14823
mp 14816 14820 14824
mp 14807 14815 14825
= 14799 148
imp 14827 89
all 14828
imp 14829 89
imp 380 14830
imp 675 14831
= 9687 3080
imp 14833 89
all 14834
imp 14835 89
imp 108 14836
imp 546 14837
all 14838
spec 9702 5 9703
spec 14839 51 14840
spec 14832 1 14841
mp 439 14842 1742
mp 380 14843 1742
mp 14803 14826 14844
intro 14845
intro 14846
gen 14847
gen 14848
mp 447 14798 14849
intro 14850
imp 97 434
spec 175 0 1742
spec 14852 1 14853
mp 97 14854 11709
gen 14855
mp 435 14851 14856
intro 14857
= 51 255
imp 14859 89
all 14860
imp 14861 89
imp 14862 89
imp 253 14863
imp 14864 89
= 51 275
imp 14866 89
all 14867
imp 14868 89
imp 14869 89
imp 273 14870
imp 14871 89
s 2971
+ 14873 1
= 14874 289
imp 14875 89
all 14876
imp 14877 89
+ 294 2971
= 51 14879
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
imp 14878 14884
imp 14885 89
imp 14872 14886
imp 399 14887
all 14888
all 14889
imp 14865 89
imp 14890 14891
imp 14892 89
imp 14893 89
imp 14865 14894
imp 14895 89
imp 14896 89
all 14897
imp 14898 89
spec 427 51 1742
s 12218
= 228 14901
imp 14902 89
all 14903
imp 14904 89
* 1 14901
+ 14906 51
= 51 14907
imp 14908 89
all 14909
imp 14910 89
imp 14911 89
imp 14905 14912
imp 14913 89
* 168 51
s 14915
= 7 14916
imp 14917 89
all 14918
imp 14919 89
* 1 14916
+ 14921 5
= 51 14922
imp 14923 89
all 14924
imp 14925 89
imp 14926 89
imp 14920 14927
imp 14928 89
+ 3489 1
* 287 51
s 14931
= 14930 14932
imp 14933 89
all 14934
imp 14935 89
* 1 14932
+ 14937 3466
= 51 14938
imp 14939 89
all 14940
imp 14941 89
imp 14942 89
imp 14936 14943
imp 14944 89
imp 14929 14945
imp 399 14946
all 14947
all 14948
imp 14914 89
imp 14949 14950
imp 14951 89
imp 14952 89
imp 14914 14953
imp 14954 89
spec 14897 51 1742
+ 227 0
= 14957 14901
spec 14903 0 1742
= 14957 1
+ 51 51
= 1 14901
= 14901 1
= 1 14961
= 14961 1
+ 51 0
s 14966
= 14967 193
add0 51
law 14969
refl 14967
law 14971
subst 14968 14966 51 14970 14972
addS 51 0
law 14974
subst 14965 14967 227 14973 14975
refl 14961
law 14977
subst 14964 14961 227 14976 14978
= 14901 193
refl 14901
law 14981
subst 14980 12218 51 12233 14982
subst 14963 227 14961 14979 14983
subst 14962 14901 14961 14984 14982
+ 14961 0
add0 14961
law 14987
= 14957 12664
refl 14957
law 14990
subst 14989 227 14961 14979 14991
subst 14960 14986 14961 14988 14992
subst 14960 14961 14901 14985 14993
mp 14958 14959 14994
intro 14995
mp 14905 1742 14996
* 0 14901
+ 14998 51
= 51 14999
spec 14909 0 1742
= 1 14999
= 14999 1
+ 0 51
spec 3 51 1742
= 14999 3477
= 14998 1
* 0 14961
spec 49 14961 1742
= 14998 48
refl 14998
law 15011
subst 15010 14901 14961 14984 15012
subst 15007 15008 0 15009 15013
refl 14999
law 15015
subst 15006 14998 0 15014 15016
subst 15003 15004 51 15005 15017
subst 15002 14999 51 15018 15016
mp 15000 15001 15019
intro 15020
mp 14911 14997 15021
intro 15022
mp 14914 1742 15023
mp 14949 1742 8155
mp 14914 15025 15023
intro 15026
mp 14952 15024 15027
intro 15028
mp 14955 14956 15029
intro 15030
mp 14899 14900 15031
intro 15032
gen 15033
mp 430 14858 15034
intro 15035
+ 148 1
= 15037 17
imp 15038 89
all 15039
imp 15040 89
= 113 148
imp 15042 89
all 15043
imp 15044 89
= 128 146
imp 15046 89
all 15047
imp 15048 89
= 147 5
imp 15050 89
all 15051
imp 15052 89
imp 15053 811
imp 15049 15054
spec 7915 70 7916
spec 15055 5 15056
= 128 3080
imp 15058 89
all 15059
imp 15060 89
imp 380 15061
spec 386 17 1742
spec 15062 1 15063
imp 4273 380
imp 97 15065
spec 210 0 1742
spec 15066 1 15067
mp 97 15068 11709
refl 0
law 15070
subst 191 0 1 1742 15071
mp 191 1742 15072
intro 15073
mp 4273 15069 15074
mp 380 15064 15075
mp 15045 15057 15076
= 148 1
imp 15078 15053
spec 110 70 1742
spec 15079 5 15080
mp 388 15081 1742
mp 15041 15077 15082
intro 15083
* 17 0
mul0 17
law 15086
= 148 448
refl 70
law 15089
subst 15088 1 0 1742 15090
subst 15078 15085 0 15087 15091
= 1 148
subst 15093 70 5 1742 15090
subst 5624 70 0 15092 15094
mp 1764 1742 15095
intro 15096
mp 192 15084 15097
mp 117 1742 15098
intro 15099
gen 15100
mp 390 1742 15101
intro 15102
dne 15103
intro 15104
intro 15105
gen 15106
gen 15107
mp 395 15036 15108
intro 15109
+ 10154 1
= 15111 69
imp 15112 89
all 15113
imp 15114 89
= 25 10154
imp 15116 89
all 15117
imp 15118 89
= 113 10961
imp 15120 89
all 15121
imp 15122 89
+ 10961 1
= 15124 5
imp 15125 89
all 15126
imp 15127 89
imp 15128 121
imp 15123 15129
spec 9626 10151 9627
spec 15130 59 15131
= 5 10151
imp 5624 121
spec 110 5 1742
spec 15134 10151 15135
= 1 10154
refl 10151
law 15138
subst 15137 10151 5 4992 15139
mp 15133 15136 15140
mp 15119 15132 15141
= 15124 148
imp 15143 89
all 15144
imp 15145 89
imp 380 15146
imp 2195 15147
= 147 3080
imp 15149 89
all 15150
imp 15151 89
imp 108 15152
imp 9668 15153
all 15154
= 3045 148
imp 15156 89
all 15157
imp 15158 89
imp 108 15159
imp 3910 15160
all 15161
all 15162
spec 157 5 1742
spec 15163 5 15164
spec 15155 51 15165
spec 15148 1 15166
mp 1763 15167 1967
mp 380 15168 1742
mp 15115 15142 15169
intro 15170
gen 15171
gen 15172
mp 387 15110 15173
intro 15174
mp 363 1742 1742
intro 15176
intro 15177
mp 365 4165 15178
intro 15179
dne 15180
mp 232 15181 1742
mp 236 15182 1742
intro 15183
intro 15184
intro 15185
gen 15186
gen 15187
gen 15188
mp 375 15175 15189
intro 15190
mp 186 1742 9477
intro 15192
dne 15193
intro 15194
gen 15195
gen 15196
mp 226 15191 15197
intro 15198
imp 4283 89
spec 209 5 11927
imp 475 467
spec 206 5 1742
spec 15202 1 15203
mp 200 15204 1742
mp 204 15201 15205
spec 15134 1 15135
subst 4283 1 5 1742 4285
mp 104 15207 15208
mp 108 1742 15209
intro 15210
mp 15200 15206 15211
intro 15212
gen 15213
gen 15214
mp 222 15199 15215
intro 15216
spec 2970 1 2972
spec 1996 5 15218
spec 7079 1 7080
mp 108 15220 1742
mp 187 15221 1742
mp 186 15219 15222
mp 204 15223 1742
mp 4084 4085 15224
intro 15225
dne 15226
intro 15227
intro 15228
gen 15229
gen 15230
mp 215 15217 15231
intro 15232
mp 192 14144 1742
spec 1386 1 1742
+ 309 5
= 15236 1
= 1 133
refl 135
law 15239
subst 15238 135 17 1742 15240
subst 1544 17 135 15241 4102
= 15236 128
+ 51 5276
+ 112 193
+ 127 6
= 1 15246
= 15246 1
+ 127 3006
= 15249 1
+ 51 5324
= 15251 376
spec 3656 1 3657
refl 5304
law 15254
subst 15252 113 5276 15253 15255
+ 127 376
+ 51 128
= 15257 15258
spec 10547 51 10548
spec 15259 1 15260
subst 15250 5304 15244 15256 15261
= 15246 128
refl 15245
law 15264
subst 15263 193 376 12678 15265
subst 15248 5303 15244 15262 15266
subst 15247 15245 15244 15267 15265
+ 3620 1
+ 3622 5
= 15270 1
+ 3622 1
= 15272 15258
spec 12093 112 12094
spec 15273 1 15274
subst 15271 5304 15244 15256 15275
= 15236 13
refl 308
law 15278
subst 15277 307 3620 3678 15279
subst 15237 15269 15244 15276 15280
subst 15237 15244 15245 15268 15281
subst 15243 193 5 13383 15282
subst 15237 135 17 15242 15283
mp 1987 15235 15284
intro 15285
mp 1388 1742 15286
intro 15287
gen 15288
mp 196 15234 15289
intro 15290
dne 15291
mp 1990 1742 15292
intro 15293
= 112 113
subst 15295 0 1 4286 5029
subst 6332 25 5 1742 15296
mp 37 1742 15297
intro 15298
dne 15299
mp 1990 1742 15300
intro 15301
mp 192 15294 15302
intro 15303
dne 15304
mp 1990 1742 15305
intro 15306
gen 15307
mp 107 1742 15308
intro 15309
dne 15310
intro 15311
intro 15312
gen 15313
gen 15314
mp 211 15233 15315
intro 15316
= 8 168
imp 15318 89
all 15319
imp 15320 89
imp 223 15321
all 15322
imp 206 15323
all 15324
imp 97 89
imp 15326 14477
all 15327
ind 206
mp 97 1742 11709
intro 15330
dne 15331
intro 15332
gen 15333
mp 15328 15329 15334
= 25 307
imp 15336 89
all 15337
imp 15338 89
spec 175 1 1742
spec 174 17 15340
imp 14534 550
spec 15342 1 1742
mp 121 3906 1742
subst 2967 193 5 13383 15344
mp 1990 1742 15345
intro 15346
mp 475 15343 15347
mp 467 15341 15348
subst 14530 193 5 13383 15349
mp 15339 1742 15350
intro 15351
gen 15352
mp 196 15234 15353
intro 15354
dne 15355
mp 15321 1742 15356
intro 15357
spec 97 6 1742
subst 14460 0 1 4286 15359
mp 15321 1742 15360
intro 15361
mp 192 15358 15362
intro 15363
dne 15364
intro 15365
gen 15366
intro 15367
gen 15368
mp 15325 15335 15369
mp 207 15317 15370
intro 15371
= 193 0
imp 15373 89
= 6 193
imp 15375 89
all 15376
imp 15377 89
imp 15374 15378
imp 198 15379
all 15380
= 0 0
imp 15382 89
= 0 193
imp 15384 89
all 15385
imp 15386 89
imp 15383 15387
ind 198
mp 15382 1742 15071
intro 15390
dne 15391
intro 15392
mp 15388 15389 15393
= 193 193
spec 15376 1 1742
refl 193
law 15397
mp 15395 15396 15398
intro 15399
intro 15400
intro 15401
gen 15402
mp 15381 15394 15403
mp 199 15372 15404
intro 15405
mp 186 15219 1742
spec 110 1 1742
spec 109 5 15408
subst 1479 5 1 1742 4401
mp 4283 15409 15410
mp 204 15407 15411
mp 4084 4085 15412
intro 15413
intro 15414
gen 15415
gen 15416
mp 190 15406 15417
intro 15418
nz 1
law 15420
+ 5 193
= 15422 3016
+ 1 6
= 15424 12664
= 6 0
imp 15425 15426
+ 1 168
= 15428 13
= 168 5
imp 15429 15430
all 15431
spec 46 193 1742
spec 15432 0 15433
spec 15427 5 15434
+ 17 6
= 15436 1
= 1 3018
refl 3016
law 15439
subst 15438 3016 5 3022 15440
subst 12635 5 3016 15441 1742
+ 17 3006
= 15443 1
+ 17 376
= 15445 12644
spec 10391 51 10392
spec 15446 1 15447
subst 15444 11571 12632 12642 15448
= 15436 25
refl 15422
law 15451
subst 15450 193 376 12678 15452
subst 15437 11570 12632 15449 15453
subst 15437 12632 7 12654 15454
subst 15437 7 3016 15442 15455
mp 15423 15435 15456
mp 15373 15421 15457
mp 89 1742 15458
intro 15459
gen 15460
mp 179 1742 15461
intro 15462
dne 15463
intro 15464
gen 15465
mp 182 15419 15466
intro 15467
spec 14743 1 1742
+ 307 5
= 15470 193
= 1 135
refl 25
law 15473
subst 15472 25 5 1742 15474
subst 1479 5 25 15475 4401
= 15470 1
+ 51 42
s 25
s 135
= 1 15480
= 15480 1
+ 42 51
+ 5 112
+ 15484 51
= 15485 1
+ 1 5249
spec 11572 17 11574
+ 1 3013
+ 5 3654
= 15490 8
refl 15489
law 15492
subst 15491 3013 5249 5279 15493
+ 15484 1
= 15495 10389
spec 22 17 10100
spec 15496 51 15497
subst 15486 15489 15487 15494 15498
subst 15486 15487 15478 15488 15499
s 42
= 1 15485
+ 42 0
s 15503
+ 15484 0
s 15505
= 15506 193
add0 42
law 15508
refl 15504
law 15510
subst 15507 15503 42 15509 15511
addS 42 0
law 15513
subst 15486 15504 15501 15512 15514
refl 15483
law 15516
subst 15502 15483 15501 15515 15517
= 15480 193
spec 5277 1 5278
refl 15479
law 15521
subst 15519 25 42 15520 15522
subst 15482 15501 15483 15518 15523
subst 15482 15483 15478 15500 15524
subst 15481 15479 15478 15525 15522
+ 3620 5
= 15527 1
+ 51 135
= 15529 376
refl 12644
law 15531
subst 15530 25 42 15520 15532
= 15269 5304
spec 12093 17 12094
spec 15534 1 15535
subst 15528 12644 15478 15533 15536
= 15470 13
refl 169
law 15539
subst 15538 168 5249 5292 15540
subst 15477 12643 15478 15537 15541
subst 15477 15478 15479 15526 15542
subst 15471 25 5 15476 15543
mp 170 15469 15544
intro 15545
mp 14745 1742 15546
intro 15547
gen 15548
mp 107 1742 15549
intro 15550
dne 15551
intro 15552
gen 15553
gen 15554
mp 176 15468 15555
intro 15556
spec 130 1 1742
+ 113 5
= 15559 18
= 5325 113
= 5324 112
imp 15561 15562
= 7627 8
= 7626 5
imp 15564 15565
all 15566
spec 40 113 1742
spec 15567 17 15568
spec 15563 5 15569
+ 5324 17
= 15571 1
+ 1 15484
+ 133 5
= 1 15574
= 15574 1
+ 5244 5
= 15577 1
+ 5 5276
spec 32 112 10407
+ 17 5324
= 15581 25
refl 10389
law 15583
subst 15582 113 5276 15253 15584
+ 5244 1
+ 17 128
= 15586 15587
spec 10057 112 10058
spec 15588 1 15589
subst 15578 10389 15579 15585 15590
subst 15578 15579 15573 15580 15591
= 15574 13
spec 3656 5 3657
refl 159
law 15595
subst 15593 135 15484 15594 15596
subst 15576 15495 15573 15592 15597
subst 15575 159 15573 15598 15596
+ 5276 5
+ 5 127
+ 15601 17
= 15602 1
+ 1 135
+ 5 133
= 15605 8
refl 15604
law 15607
subst 15606 135 15484 15594 15608
+ 15601 1
= 15610 5307
spec 22 112 10100
spec 15611 5 15612
subst 15603 15604 15573 15609 15613
= 15571 42
refl 15559
law 15616
subst 15615 113 5276 15253 15617
subst 15572 15600 15573 15614 15618
subst 15572 15573 159 15599 15619
subst 15572 159 18 1742 15620
mp 15560 15570 15621
mp 114 15558 15622
intro 15623
mp 132 1742 15624
intro 15625
gen 15626
mp 162 1742 15627
intro 15628
dne 15629
intro 15630
gen 15631
gen 15632
gen 15633
mp 167 15557 15634
intro 15635
= 3561 146
imp 15637 89
all 15638
imp 15639 89
= 3573 1163
imp 15641 89
all 15642
imp 15643 89
+ 3466 3479
+ 1163 15645
= 15646 146
spec 15642 15645 1742
+ 3471 64
+ 3417 15649
= 15650 1113
= 1 9944
refl 657
law 15653
subst 15652 657 127 1742 15654
subst 8931 127 657 15655 8933
* 9944 5
+ 3471 15657
+ 3417 15658
* 9944 1
= 15659 15660
= 1 5324
refl 113
law 15663
subst 15662 113 17 1742 15664
subst 1544 17 113 15665 4102
= 15659 1
+ 3466 952
+ 3128 15668
+ 64 15669
* 657 113
* 9944 5324
= 1 15672
= 15672 1
+ 5 341
* 15675 5276
+ 17 263
* 15677 15601
= 15678 1
+ 64 3466
+ 3128 952
+ 15680 15681
+ 10780 3471
+ 992 6529
+ 15683 15684
= 15685 1
+ 3466 15681
+ 64 15687
+ 3471 15684
+ 10780 15689
= 15690 10798
+ 3471 10027
+ 992 3472
= 15692 15693
spec 13080 3128 13081
spec 15694 952 15695
refl 15688
law 15697
subst 15691 15687 15669 15696 15698
+ 15683 1
+ 10780 3472
= 15700 15701
spec 10908 3466 10909
spec 15702 15681 15703
subst 15686 15688 15670 15699 15704
* 5 5276
* 341 5276
+ 15706 15707
* 17 15601
* 263 15601
+ 15709 15710
= 15711 1
+ 15680 15707
+ 15683 15710
= 15714 15700
= 15710 1
+ 3127 1163
+ 3084 3417
= 15718 1
+ 3128 1163
+ 992 3417
= 15721 10027
spec 10618 112 10619
refl 15720
law 15724
subst 15722 1163 952 15723 15725
+ 1 3417
= 15718 15727
refl 15717
law 15729
subst 15728 3127 3128 10620 15730
subst 15719 15720 15681 15726 15731
* 263 8
+ 3084 10617
= 15733 15734
* 700 8
+ 3092 13198
= 15736 15737
all 15738
spec 74 341 1742
spec 15739 1 15740
spec 15735 112 15741
subst 15716 15717 15681 15732 15742
refl 15713
law 15744
subst 15715 15707 15681 15743 15745
+ 1 15710
= 15711 15747
= 15709 1
+ 59 3466
+ 69 3471
= 15751 3473
refl 15750
law 15753
subst 15752 59 64 12138 15754
spec 10168 1 10169
spec 72 112 15756
subst 15749 15750 15680 15755 15757
refl 15708
law 15759
subst 15748 15706 15680 15758 15760
subst 15712 15713 15682 15746 15761
* 15677 1
+ 70 10617
= 15763 15764
* 135 1
+ 448 59
= 15766 15767
all 15768
spec 80 5 1742
spec 15769 341 15770
spec 15765 5276 15771
subst 15679 15708 15682 15762 15772
subst 15679 15682 15670 15705 15773
* 15675 113
* 15677 5324
= 15776 15763
refl 15775
law 15778
subst 15777 113 5276 15253 15779
* 1 5324
= 15672 15781
spec 10260 5 10261
refl 15671
law 15784
subst 15782 657 15675 15783 15785
subst 15674 15775 15676 15780 15786
subst 15674 15676 15670 15774 15787
subst 15673 15671 15670 15788 15785
+ 3128 3466
+ 64 15790
+ 952 15791
+ 992 3471
+ 10780 15793
+ 6529 15794
= 15795 1
+ 952 15790
+ 64 15797
+ 6529 15793
+ 10780 15799
= 15800 10798
= 15799 1
+ 952 3466
+ 3128 15803
+ 6529 3471
+ 992 15805
= 15806 10027
+ 6529 1
+ 1 6529
= 15808 15809
spec 15 952 1742
spec 15810 3466 15811
refl 15804
law 15813
subst 15807 15803 15668 15812 15814
+ 6529 10027
+ 992 15808
= 15816 15817
+ 6556 8
+ 6556 1
+ 5 15820
= 15819 15821
all 15822
spec 34 952 1742
spec 15823 3128 15824
spec 15818 3466 15825
subst 15802 15804 15669 15815 15826
refl 15798
law 15828
subst 15801 15797 15669 15827 15829
+ 6529 10798
+ 10780 15808
= 15831 15832
spec 15823 64 15824
spec 15833 15790 15834
subst 15796 15798 15670 15830 15835
* 657 1
+ 3466 15837
+ 952 15838
+ 6529 15658
= 15840 15808
= 15658 1
+ 64 3128
+ 3466 15843
+ 10780 992
+ 3471 15845
= 15846 1
+ 3466 3128
+ 64 15848
+ 3471 992
+ 10780 15850
= 15851 10798
spec 3474 3128 3475
refl 15849
law 15854
subst 15852 15848 15790 15853 15855
+ 3471 10798
= 15857 15701
spec 13080 64 13081
spec 15858 3128 15859
subst 15847 15849 15791 15856 15860
= 15658 3472
= 15657 1
* 15675 1
* 15677 5
= 15865 1
+ 59 3127
+ 69 3084
= 15868 1
+ 64 3127
+ 10780 3084
= 15871 10798
refl 15870
law 15873
subst 15872 3127 3128 10620 15874
= 15868 10624
refl 15867
law 15877
subst 15876 59 64 12138 15878
subst 15869 15870 15843 15875 15879
spec 15765 1 15771
subst 15866 15867 15843 15880 15881
= 15657 64
refl 15837
law 15884
subst 15883 657 15675 15783 15885
subst 15863 15864 15843 15882 15886
refl 15838
law 15888
subst 15862 15837 15843 15887 15889
subst 15842 15844 15791 15861 15890
refl 15839
law 15892
subst 15841 15838 15791 15891 15893
+ 1 15658
= 15659 15895
+ 1163 15838
refl 15897
law 15898
subst 15896 1163 952 15723 15899
subst 15667 15839 15792 15894 15900
subst 15667 15792 15670 15836 15901
subst 15667 15670 15671 15789 15902
subst 15661 113 17 15666 15903
subst 15651 657 127 15656 15904
mp 15647 15648 15905
intro 15906
mp 15644 1742 15907
intro 15908
gen 15909
mp 116 1742 15910
intro 15911
dne 15912
mp 15640 1742 15913
intro 15914
gen 15915
mp 131 1742 15916
intro 15917
dne 15918
intro 15919
intro 15920
gen 15921
gen 15922
gen 15923
gen 15924
mp 158 15636 15925
intro 15926
+ 5241 1
= 15928 133
imp 15929 89
all 15930
imp 15931 89
+ 1166 1
= 15933 5241
imp 15934 89
all 15935
imp 15936 89
+ 5241 8
= 15938 133
spec 15935 8 1742
+ 1166 18
= 15941 5276
+ 9944 1
= 15941 15943
= 15941 1
+ 5 5299
+ 1 15946
+ 657 113
+ 9944 5324
= 1 15949
= 15949 1
+ 15675 5276
+ 15677 15601
= 15953 1
+ 1 5299
+ 5 15955
spec 32 5299 10407
+ 341 5276
+ 5 15958
+ 263 15601
+ 17 15960
= 15961 25
= 15960 1
+ 1 5241
+ 5 1166
= 15965 8
spec 10260 112 10261
refl 15964
law 15968
subst 15966 5241 5299 15967 15969
+ 700 8
+ 5 1673
= 15971 15972
all 15973
spec 34 341 1742
spec 15974 1 15975
spec 5268 112 15976
subst 15963 15964 15955 15970 15977
refl 15959
law 15979
subst 15962 15958 15955 15978 15980
+ 15677 1
+ 17 1341
= 15982 15983
spec 10057 341 10058
spec 15984 5276 15985
subst 15954 15959 15956 15981 15986
subst 15954 15956 15947 15957 15987
+ 15675 113
+ 15677 5324
= 15990 15982
refl 15989
law 15992
subst 15991 113 5276 15253 15993
+ 1 5324
= 15949 15995
refl 15948
law 15997
subst 15996 657 15675 15783 15998
subst 15951 15989 15952 15994 15999
subst 15951 15952 15947 15988 16000
subst 15950 15948 15947 16001 15998
+ 5299 13
+ 127 263
+ 16004 10109
= 16005 1
+ 1 15675
+ 112 16007
+ 5 15677
+ 127 16009
= 16010 1
+ 112 15675
+ 1 16012
+ 127 15677
+ 5 16014
= 16015 8
+ 127 25
= 16017 15587
spec 10547 5 10548
spec 16018 341 16019
refl 16013
law 16021
subst 16016 16012 15946 16020 16022
spec 5308 15675 10555
subst 16011 16013 15947 16023 16024
+ 341 13
+ 112 16026
+ 263 10109
+ 127 16028
= 16029 128
= 16028 1
+ 1 657
+ 5 9944
= 16033 8
refl 16032
law 16035
subst 16034 657 15675 15783 16036
spec 5268 5 15976
subst 16031 16032 16007 16037 16038
refl 16027
law 16040
subst 16030 16026 16007 16039 16041
+ 16004 1
+ 127 1341
= 16043 16044
+ 657 1
= 16046 10544
all 16047
spec 23 112 1742
spec 16048 341 16049
spec 16045 13 16050
subst 16006 16027 16008 16042 16051
subst 16006 16008 15947 16025 16052
+ 5299 8
+ 16004 18
= 16055 16043
refl 16054
law 16057
subst 16056 8 13 10349 16058
+ 1 18
= 15941 16060
refl 15938
law 16062
subst 16061 5241 5299 15967 16063
subst 15945 16054 16003 16059 16064
subst 15945 16003 15947 16053 16065
subst 15945 15947 15948 16002 16066
subst 15944 113 17 15666 16067
subst 15942 657 127 15656 16068
mp 15939 15940 16069
intro 16070
mp 15937 1742 16071
intro 16072
gen 16073
mp 116 1742 16074
intro 16075
dne 16076
mp 15932 1742 16077
intro 16078
gen 16079
mp 131 1742 16080
intro 16081
dne 16082
intro 16083
intro 16084
gen 16085
gen 16086
gen 16087
gen 16088
mp 145 15927 16089
intro 16090
= 5306 17
spec 3908 8 1742
+ 341 18
= 16094 1
= 16094 13
= 1 7626
subst 16097 5324 112 1742 7748
refl 112
law 16099
subst 1650 112 5324 16098 16100
+ 1 15601
+ 7626 5
= 1 16103
= 16103 1
+ 7919 5
= 16106 1
+ 5 3655
spec 32 127 10407
+ 17 657
= 16110 25
spec 5257 1 5258
refl 5307
law 16113
subst 16111 128 3655 16112 16114
+ 7919 1
+ 17 1285
= 16116 16117
spec 10057 127 10058
spec 16118 1 16119
subst 16107 5307 16108 16115 16120
subst 16107 16108 16102 16109 16121
= 16103 13
spec 5257 5 5258
refl 5325
law 16125
subst 16123 5324 15601 16124 16126
subst 16105 15610 16102 16122 16127
subst 16104 5325 16102 16128 16126
+ 127 13
+ 341 10109
= 16131 1
+ 5 7626
= 16133 8
refl 15995
law 16135
subst 16134 5324 15601 16124 16136
spec 5269 1 5270
spec 10546 5 16138
subst 16132 15995 16102 16137 16139
= 16094 1285
refl 5306
law 16142
subst 16141 8 13 10349 16143
subst 16095 16130 16102 16140 16144
subst 16095 16102 5325 16129 16145
subst 16096 5324 112 16101 16146
subst 16095 113 17 15666 16147
mp 16092 16093 16148
intro 16149
mp 3910 1742 16150
intro 16151
gen 16152
mp 116 1742 16153
intro 16154
dne 16155
mp 2234 1742 16156
intro 16157
gen 16158
mp 116 1742 16159
intro 16160
dne 16161
intro 16162
intro 16163
gen 16164
gen 16165
gen 16166
mp 126 16091 16167
intro 16168
= 3016 1
spec 106 0 1742
= 3018 1
subst 16172 5 1 1742 3022
mp 16170 16171 16173
intro 16174
intro 16175
gen 16176
gen 16177
mp 111 16169 16178
intro 16179
= 3477 193
spec 100 51 1742
= 1 6
subst 16183 193 376 12678 15398
subst 12663 376 193 16184 12661
mp 16181 16182 16185
intro 16186
gen 16187
mp 103 16180 16188
intro 16189
spec 95 1 1742
spec 3 1 1742
mp 3 16191 16192
intro 16193
gen 16194
mp 98 16190 16195
intro 16196
= 12664 1
spec 90 0 1742
mp 16198 16199 12668
intro 16200
gen 16201
mp 93 16197 16202
intro 16203
* 69 193
* 5 193
* 17 16206
= 16205 16207
imp 84 16208
all 16209
* 59 0
* 1 0
* 5 16212
= 16211 16213
ind 84
* 69 0
= 16216 1
* 5 0
= 15085 70
= 1 16218
mul0 1
law 16221
refl 16212
law 16223
subst 16220 16212 0 16222 16224
refl 16218
law 16226
subst 16219 0 16212 16225 16227
= 1 15085
mul0 5
law 16230
subst 16229 16218 0 16231 16227
subst 4272 16218 16213 16228 16232
mul0 59
law 16234
subst 16217 0 16213 16233 16235
mp 16214 16215 16236
* 535 6
= 16238 1
+ 82 69
* 535 5
+ 16241 535
= 16242 1
+ 83 69
+ 13305 535
= 16245 1
+ 59 5
* 17 16247
+ 69 17
* 112 16249
= 16250 448
* 17 6
= 1 16252
mulS 5 1
law 16254
refl 16206
law 16256
subst 16253 16206 16247 16255 16257
refl 16248
law 16259
subst 16251 16247 16206 16258 16260
= 1 16250
+ 69 1
* 112 16263
+ 13305 448
= 16264 16265
spec 10974 59 10975
spec 16266 5 16267
subst 16262 16248 16244 16268 16260
subst 16246 16248 16207 16261 16269
= 16242 12440
refl 16240
law 16272
subst 16271 82 83 1742 16273
subst 16243 16244 16207 16270 16274
mulS 69 1
law 16276
subst 16239 16240 16207 16275 16277
intro 16278
gen 16279
mp 16210 16237 16280
gen 16281
gen 16282
mp 87 16204 16283
intro 16284
+ 112 17
* 16286 5
= 16287 1
* 1 18
* 5 16286
= 16290 1
+ 3651 64
+ 3466 10780
= 16293 1
+ 70 64
+ 148 10780
= 16296 15037
spec 66 1 1742
spec 65 5 16298
refl 16295
law 16300
subst 16297 64 59 16299 16301
+ 1 10780
= 16293 16303
spec 65 17 16298
refl 16292
law 16306
subst 16304 3651 70 16305 16307
subst 16294 16295 77 16302 16308
* 5 113
+ 3466 59
= 16310 16311
spec 73 17 10204
spec 16312 5 16313
subst 16291 16292 77 16309 16314
* 16286 1
* 1 16286
= 16316 16317
spec 66 18 1742
spec 16318 1 16319
subst 16288 16289 77 16315 16320
gen 16321
gen 16322
gen 16323
mp 81 16285 16324
intro 16325
* 17 15422
* 17 193
+ 69 16328
= 16327 16329
imp 72 16330
all 16331
* 5 12664
+ 59 16218
= 16333 16334
ind 72
* 17 3016
= 16337 1
= 69 1
+ 59 0
+ 69 0
= 16341 16263
refl 16340
law 16343
subst 16342 0 16218 16232 16344
= 1 16341
add0 59
law 16347
subst 16346 16340 59 16348 16344
subst 16339 16340 16334 16345 16349
= 16337 70
refl 16333
law 16352
subst 16351 12664 1 12668 16353
subst 16338 59 16334 16350 16354
mp 16335 16336 16355
* 112 15436
= 16357 1
* 17 9
s 18
* 112 16360
= 16361 1
+ 68 17
* 112 18
+ 16364 112
= 16365 1
+ 71 17
+ 535 148
+ 16368 112
= 16369 1
+ 70 17
+ 69 16371
+ 148 112
+ 535 16373
+ 535 1
= 16374 16375
* 112 6
= 1 16377
mulS 17 1
law 16379
refl 16328
law 16381
subst 16378 16328 16371 16380 16382
refl 16372
law 16384
subst 16376 16371 16328 16383 16385
+ 16368 1
+ 535 15037
= 16387 16388
+ 4899 5
+ 16390 1
+ 4899 8
= 16391 16392
all 16393
spec 23 69 1742
spec 16394 70 16395
spec 16389 17 16396
subst 16370 16372 16329 16386 16397
= 16365 5276
refl 16363
law 16400
subst 16399 68 71 1742 16401
subst 16366 16367 16329 16398 16402
mulS 17 8
law 16404
subst 16362 16363 16329 16403 16405
= 16357 448
addS 5 1
law 16408
refl 16327
law 16410
subst 16407 15422 9 16409 16411
subst 16358 16359 16329 16406 16412
intro 16413
gen 16414
mp 16332 16356 16415
gen 16416
gen 16417
mp 75 16326 16418
intro 16419
= 16206 14165
imp 65 16421
all 16422
= 16212 48
ind 65
= 16218 1
* 0 5
= 1 16427
spec 49 1 1742
refl 48
law 16430
subst 16428 48 0 16429 16431
subst 16426 0 48 16432 16222
mp 16424 16425 16433
= 16252 1
= 16249 1
+ 64 5
* 6 17
= 1 16438
spec 62 1 1742
spec 61 5 16440
refl 14165
law 16442
subst 16439 14165 16437 16441 16443
= 16249 42
refl 16247
law 16446
subst 16445 59 64 1742 16447
subst 16436 16437 14165 16444 16448
subst 16435 16247 14165 16449 16255
intro 16450
gen 16451
mp 16423 16434 16452
gen 16453
mp 67 16420 16454
intro 16455
* 6 193
+ 16206 193
= 16457 16458
imp 61 16459
all 16460
+ 16212 0
= 14289 16462
ind 61
= 14293 1
+ 16218 0
= 1 16466
add0 16212
law 16468
refl 16462
law 16470
subst 16467 16462 16212 16469 16471
subst 4272 16212 16462 16472 16225
subst 16465 0 16462 16473 14297
mp 16463 16464 16474
* 168 6
= 16476 1
+ 12886 168
= 16478 1
+ 60 6
+ 69 5
+ 16481 168
= 16482 1
+ 60 5
s 16484
+ 16481 17
s 16486
= 16487 1
+ 16247 1
s 16489
+ 16249 5
s 16491
= 16492 1
+ 16247 193
+ 16249 6
= 16495 15424
refl 16494
law 16497
subst 16496 16247 16206 16258 16498
= 1 16495
addS 16247 1
law 16501
subst 16500 16494 16490 16502 16498
subst 16493 16494 16458 16499 16503
= 16487 193
+ 16481 1
+ 16263 5
= 16506 16507
+ 627 1
+ 16375 5
= 16509 16510
all 16511
spec 29 59 1742
spec 16512 1 16513
spec 16508 5 16514
refl 16485
law 16516
subst 16505 16484 16489 16515 16517
subst 16488 16490 16458 16504 16518
addS 60 5
law 16520
subst 16483 16485 16458 16519 16521
= 16478 15428
subst 16523 58 60 1742 14414
subst 16479 16480 16458 16522 16524
mulS 6 1
law 16526
subst 16477 14412 16458 16525 16527
intro 16528
gen 16529
mp 16461 16475 16530
gen 16531
mp 63 16456 16532
intro 16533
* 51 193
= 16535 193
imp 56 16536
all 16537
* 51 0
= 16539 0
ind 56
mul0 51
law 16542
mp 16540 16541 16543
* 51 6
= 16545 1
+ 55 51
+ 248 51
= 16548 1
+ 55 0
s 16550
+ 248 0
s 16552
= 16553 1
s 55
= 249 193
refl 16555
law 16557
subst 16556 55 1 1742 16558
= 16553 193
add0 55
law 16561
refl 16551
law 16563
subst 16560 16550 55 16562 16564
subst 16554 16555 193 16559 16565
addS 55 0
law 16567
subst 16549 16551 193 16566 16568
mulS 51 1
law 16570
subst 16546 16547 193 16569 16571
intro 16572
gen 16573
mp 16538 16544 16574
mp 57 16534 16575
intro 16576
= 10151 1
+ 16212 1
+ 16218 5
= 16580 1
= 16580 13
refl 16579
law 16583
subst 16582 16212 0 16222 16584
subst 16581 2 1 16192 16585
mulS 1 0
law 16587
subst 16578 16579 1 16586 16588
gen 16589
mp 54 16577 16590
intro 16591
* 0 193
= 16593 0
imp 49 16594
all 16595
* 0 0
= 16597 0
ind 49
mul0 0
law 16600
mp 16598 16599 16601
* 0 6
= 16603 1
+ 48 0
+ 16427 0
= 16606 1
add0 48
law 16608
subst 16607 48 0 1742 16609
mulS 0 1
law 16611
subst 16604 16605 0 16610 16612
intro 16613
gen 16614
mp 16596 16602 16615
mp 50 16592 16616
intro 16617
= 113 25
imp 16619 5760
= 128 8
= 127 5
imp 16621 16622
all 16623
spec 40 17 1742
spec 16624 5 16625
spec 16620 1 16626
= 135 1
= 15484 1
spec 14 5 12660
subst 16629 13 8 16630 1742
subst 16628 42 8 16631 15520
mp 36 16627 16632
intro 16633
gen 16634
gen 16635
gen 16636
mp 47 16618 16637
intro 16638
+ 17 193
= 16640 15422
imp 16641 37
imp 38 16642
all 16643
= 3016 12664
imp 16645 104
ind 38
subst 16172 12664 1 12668 1742
subst 5624 3016 1 16648 15441
intro 16649
mp 16646 16647 16650
= 15479 9
inj 25 8
law 16653
+ 112 6
= 16655 1
subst 16656 15422 9 16409 1742
= 1 16655
addS 17 1
law 16659
refl 16640
law 16661
subst 16658 16640 15479 16660 16662
subst 15482 16640 9 16657 16663
mp 16652 16654 16664
mp 36 1742 16665
intro 16666
intro 16667
gen 16668
mp 16644 16651 16669
gen 16670
gen 16671
mp 41 16639 16672
intro 16673
+ 112 18
= 16675 1
+ 16286 5
= 16677 1
+ 10109 1
+ 17 112
+ 16680 1
= 16681 10825
spec 10057 17 10058
spec 16682 1 16683
= 16677 13
spec 5277 5 5278
refl 19
law 16687
subst 16685 18 10109 16686 16688
subst 16678 16679 31 16684 16689
= 1 16677
+ 16286 1
= 16692 10824
spec 5327 5 5328
spec 16693 1 16694
subst 16691 19 20 16695 16688
subst 16676 19 31 16690 16696
gen 16697
gen 16698
gen 16699
mp 35 16674 16700
intro 16701
+ 17 13
+ 135 17
= 1 16704
spec 5327 1 5328
spec 10056 5 16706
refl 26
law 16708
subst 16705 26 16703 16707 16709
= 16675 113
refl 20
law 16712
subst 16711 8 13 10349 16713
subst 16676 16703 26 16710 16714
subst 16678 20 26 16715 16695
gen 16716
gen 16717
gen 16718
mp 30 16702 16719
intro 16720
+ 18 193
+ 17 15422
= 16722 16723
imp 21 16724
all 16725
+ 8 0
+ 5 12664
= 16727 16728
ind 21
+ 18 0
= 16731 1
= 18 25
= 1 3016
refl 12664
law 16735
subst 16734 12664 1 12668 16736
refl 8
law 16738
subst 16733 1 12664 16737 16739
add0 8
law 16741
subst 16732 8 16728 16740 16742
mp 16729 16730 16743
+ 16286 6
= 16745 1
s 19
s 16677
= 16748 1
s 20
s 16675
= 16751 1
+ 17 9
+ 112 16360
= 16754 113
= 1 15436
subst 16756 15422 9 16409 15452
refl 16753
law 16758
subst 16755 9 15422 16757 16759
= 1 16754
addS 17 8
law 16762
subst 16761 16753 16750 16763 16759
subst 16752 16753 16723 16760 16764
= 16748 193
refl 16747
law 16767
subst 16766 19 20 1742 16768
subst 16749 16750 16723 16765 16769
addS 18 1
law 16771
subst 16746 16747 16723 16770 16772
intro 16773
gen 16774
mp 16726 16744 16775
gen 16776
gen 16777
mp 24 16721 16778
intro 16779
= 15422 12627
imp 14 16781
all 16782
= 12664 2
ind 14
+ 0 5
= 1 16786
refl 2
law 16788
subst 16787 2 1 16192 16789
subst 16170 1 2 16790 12668
mp 16784 16785 16791
= 16360 1
s 13
= 1 12630
spec 11 1 1742
spec 10 5 16796
subst 16795 12627 16794 16797 12680
= 16360 193
refl 9
law 16800
subst 16799 8 13 1742 16801
subst 16793 16794 12627 16798 16802
subst 15437 9 12627 16803 16409
intro 16804
gen 16805
mp 16783 16792 16806
gen 16807
mp 16 16780 16808
intro 16809
+ 6 193
s 15422
= 16811 16812
imp 10 16813
all 16814
+ 193 0
= 16816 12665
ind 10
+ 6 0
= 16819 1
subst 15375 1 12664 16737 15398
add0 193
law 16822
subst 16820 193 12665 16821 16823
mp 16817 16818 16824
+ 168 6
= 16826 1
s 7
s 12633
= 16829 1
s 9
s 16360
= 16832 193
refl 16831
law 16834
subst 16833 9 15422 16757 16835
= 16829 193
refl 16828
law 16838
subst 16837 7 9 1742 16839
subst 16830 16831 16812 16836 16840
addS 6 1
law 16842
subst 16827 16828 16812 16841 16843
intro 16844
gen 16845
mp 16815 16825 16846
gen 16847
mp 12 16810 16848
intro 16849
+ 0 193
= 16851 193
imp 3 16852
all 16853
+ 0 0
= 16855 0
ind 3
add0 0
law 16858
mp 16856 16857 16859
+ 0 6
= 16861 1
s 2
s 16786
= 16864 193
refl 16863
law 16866
subst 16865 2 1 1742 16867
addS 0 1
law 16869
subst 16862 16863 193 16868 16870
intro 16871
gen 16872
mp 16854 16860 16873
mp 4 16850 16874"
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
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 2
theorem result10 : part10.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part10.rest := by decide +kernel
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
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 2 result10 bodyOk)))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((((Nat.succ (Nat.succ 0)) + n2) = n0) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n6) + n8) = n1) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, ((((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n8 : Nat, ((n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n6 : Nat, ((((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n4 : Nat, (((n0 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((((∀ n4 : Nat, (((n2 + n4) = (Nat.succ 0)) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n0) → False)) → False) → (((∀ n4 : Nat, ((((Nat.succ (Nat.succ 0)) + n4) = n2) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((Nat.succ n4) = n3) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n4) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n2) → False)) → False) → (((∀ n6 : Nat, (((n2 + n6) = (n5 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → (n3 = n1)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((∃ n2 : Nat, (((Nat.succ (Nat.succ 0)) + n2) = n0)) → (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ (Nat.succ 0)) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + (Nat.succ 0))))) ∧ ((∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n6) + n8) = n1)) → (((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) → ((∃ n8 : Nat, (((Nat.succ (n7 * n0)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n8 : Nat, (n4 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 * n0))))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n2) + n6) = (Nat.succ ((Nat.succ n1) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n1) * n5))) + n2)))))))) → ((((∃ n4 : Nat, ((n0 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ (((∃ n4 : Nat, ((n2 + n4) = (Nat.succ 0))) → (n3 = 0)) ∧ ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n0)) → ((∃ n4 : Nat, (((Nat.succ (Nat.succ 0)) + n4) = n2)) → (∃ n4 : Nat, (∃ n5 : Nat, (((Nat.succ n4) = n3) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n4)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ (n9 * n0)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 * n0))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))))))) ∧ ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n2)) ∧ (∃ n6 : Nat, ((n2 + n6) = (n5 * n0)))))))))))) → (n3 = n1)))))))) :=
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
