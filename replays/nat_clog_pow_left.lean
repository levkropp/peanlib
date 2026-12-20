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
v n11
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
v n12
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
v n7
s 73
+ 74 3
v n9
s 76
* 77 5
s 78
= 75 79
imp 80 9
all 81
imp 82 9
* 3 79
+ 84 73
= 13 85
imp 86 9
all 87
imp 88 9
imp 89 9
imp 83 90
imp 91 9
imp 92 9
imp 72 93
imp 94 9
imp 95 9
imp 22 96
imp 97 9
imp 98 9
all 99
imp 100 9
imp 101 9
all 102
imp 103 9
v n5
+ 105 3
= 106 1
imp 107 9
all 108
imp 109 9
= 32 0
imp 110 111
v n6
+ 113 3
= 114 1
imp 115 9
all 116
imp 117 9
imp 118 111
= 4 105
imp 120 9
all 121
imp 122 9
= 4 113
imp 124 9
all 125
imp 126 9
= 30 105
= 24 113
imp 129 9
all 130
imp 131 9
* 5 25
s 133
+ 134 3
= 135 55
imp 136 9
all 137
imp 138 9
+ 60 133
= 39 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 139 145
imp 146 9
imp 48 147
imp 132 148
all 149
all 150
s 32
+ 152 3
s 39
* 154 5
s 155
= 153 156
imp 157 9
all 158
imp 159 9
* 3 156
+ 161 32
= 13 162
imp 163 9
all 164
imp 165 9
imp 166 9
imp 160 167
imp 168 9
imp 169 9
imp 151 170
imp 171 9
imp 172 9
imp 22 173
imp 174 9
imp 175 9
all 176
imp 177 9
imp 178 9
all 179
imp 180 9
v n8
= 31 182
imp 183 9
all 184
imp 185 9
+ 182 3
* 5 73
= 187 188
imp 189 9
all 190
imp 191 9
imp 192 9
imp 186 193
imp 194 9
imp 195 9
imp 181 196
imp 197 9
imp 198 9
imp 128 199
imp 200 9
imp 201 9
all 202
imp 203 9
imp 204 9
all 205
imp 206 9
imp 127 207
imp 123 208
imp 209 9
imp 119 210
imp 211 9
imp 212 9
imp 112 213
imp 214 9
= 187 1
imp 216 9
all 217
imp 218 9
= 13 0
imp 219 220
imp 118 220
= 4 182
imp 223 9
all 224
imp 225 9
= 30 39
v n14
* 5 228
s 229
+ 230 3
= 231 55
imp 232 9
all 233
imp 234 9
+ 60 229
= 39 236
imp 237 9
all 238
imp 239 9
imp 240 9
imp 235 241
imp 242 9
imp 48 243
imp 132 244
all 245
all 246
imp 247 170
imp 248 9
imp 249 9
imp 22 250
imp 251 9
imp 252 9
all 253
imp 254 9
imp 255 9
all 256
imp 257 9
v n10
* 5 259
= 187 260
imp 261 9
all 262
imp 263 9
imp 264 9
imp 186 265
imp 266 9
imp 267 9
imp 258 268
imp 269 9
imp 270 9
imp 227 271
imp 272 9
imp 273 9
all 274
imp 275 9
imp 276 9
all 277
imp 278 9
imp 127 279
imp 226 280
imp 281 9
imp 222 282
imp 283 9
imp 284 9
imp 221 285
imp 286 9
+ 1 3
= 288 73
imp 289 9
all 290
imp 291 9
+ 1 5
= 293 113
imp 292 294
+ 73 3
= 296 1
imp 297 9
all 298
imp 299 9
= 5 0
imp 300 301
imp 302 9
imp 295 303
imp 304 9
= 113 0
= 3 0
imp 306 307
* 73 5
+ 309 3
+ 32 13
= 310 311
imp 312 9
imp 186 313
imp 314 9
imp 315 9
all 316
imp 317 9
imp 292 318
imp 319 9
imp 308 320
imp 321 9
= 32 3
imp 322 323
imp 305 324
imp 287 325
imp 215 326
imp 104 327
all 328
all 329
all 330
all 331
all 332
all 333
all 334
all 335"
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
* 51 5
s 225
= 224 226
imp 227 89
all 228
imp 229 89
* 1 226
+ 231 51
= 17 232
imp 233 89
all 234
imp 235 89
imp 236 89
imp 230 237
imp 238 89
= 169 0
imp 240 89
all 241
imp 242 89
* 168 112
s 244
= 7 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 5
= 127 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
v n5
* 5 259
s 260
+ 261 1
s 168
* 263 112
s 264
= 262 265
imp 266 89
all 267
imp 268 89
* 1 265
+ 270 260
= 127 271
imp 272 89
all 273
imp 274 89
imp 275 89
imp 269 276
imp 277 89
imp 258 278
imp 243 279
all 280
all 281
imp 239 89
imp 282 283
imp 284 89
imp 285 89
imp 239 286
imp 287 89
imp 288 89
all 289
imp 290 89
imp 291 89
all 292
imp 293 89
all 294
+ 51 1
= 296 6
imp 297 89
all 298
imp 299 89
all 300
= 296 17
imp 302 89
all 303
imp 304 89
= 296 5
imp 306 89
all 307
imp 308 89
= 296 69
imp 310 89
all 311
imp 312 89
imp 309 313
imp 305 314
all 315
all 316
* 112 1
= 318 17
imp 319 89
all 320
imp 321 89
= 318 69
imp 323 89
all 324
imp 325 89
imp 322 326
all 327
all 328
all 329
imp 173 108
all 331
all 332
= 25 69
imp 334 89
all 335
imp 336 89
imp 309 337
all 338
all 339
= 8 112
imp 341 89
all 342
imp 343 89
= 59 17
imp 345 89
all 346
imp 347 89
imp 344 348
imp 309 349
all 350
imp 121 89
imp 351 352
imp 353 89
imp 354 89
imp 309 355
imp 356 89
imp 357 89
all 358
imp 359 89
all 360
all 361
s 112
= 7 363
imp 364 89
all 365
imp 366 89
* 363 1
+ 368 5
= 369 17
imp 370 89
all 371
imp 372 89
imp 373 89
imp 367 374
imp 375 89
imp 376 89
all 377
imp 378 89
all 379
all 380
* 245 1
+ 382 5
= 383 127
imp 384 89
all 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 390 258
all 391
all 392
all 393
all 394
imp 258 89
all 396
imp 397 89
all 398
all 399
all 400
imp 309 197
all 402
* 5 5
* 5 404
s 405
= 58 406
imp 407 89
all 408
imp 409 89
imp 309 410
all 411
* 112 17
* 413 59
* 148 70
= 414 415
all 416
all 417
all 418
all 419
= 296 127
imp 421 89
all 422
imp 423 89
= 8 127
imp 425 89
all 426
imp 427 89
= 59 259
imp 429 89
all 430
imp 431 89
imp 428 432
imp 309 433
all 434
= 25 112
imp 436 89
all 437
imp 438 89
* 168 259
s 440
* 441 5
* 363 259
s 443
* 444 1
s 445
= 442 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
imp 219 453
imp 439 454
imp 435 455
imp 424 456
all 457
all 458
all 459
all 460
s 70
* 5 462
+ 463 1
* 17 464
s 465
s 69
* 467 462
= 466 468
all 469
all 470
all 471
= 59 112
imp 473 89
all 474
imp 475 89
imp 204 476
imp 309 477
all 478
= 7 112
imp 480 89
all 481
imp 482 89
* 6 127
s 484
* 485 1
* 363 127
s 487
* 488 17
s 489
= 486 490
imp 491 89
all 492
imp 493 89
imp 483 494
all 495
imp 496 89
all 497
imp 498 89
imp 479 499
imp 305 500
all 501
all 502
s 368
+ 413 5
* 504 505
+ 17 506
* 1 505
+ 508 17
* 509 363
+ 510 5
= 507 511
all 512
all 513
all 514
all 515
= 169 488
imp 517 89
all 518
imp 519 89
* 1 488
+ 521 17
= 259 522
imp 523 89
all 524
imp 525 89
imp 526 89
imp 520 527
imp 528 89
* 488 1
= 530 5
imp 531 89
all 532
imp 533 89
+ 259 5
= 535 522
imp 536 89
all 537
imp 538 89
imp 539 89
imp 520 540
imp 541 89
imp 534 542
imp 529 543
all 544
all 545
all 546
all 547
all 548
= 296 112
imp 550 89
all 551
imp 552 89
= 59 127
imp 554 89
all 555
imp 556 89
imp 344 557
imp 309 558
all 559
= 5 522
imp 561 89
all 562
imp 563 89
imp 564 89
imp 520 565
imp 566 89
= 169 259
imp 568 89
all 569
imp 570 89
v n6
* 168 572
s 573
= 7 574
imp 575 89
all 576
imp 577 89
v n7
* 1 574
+ 580 5
= 579 581
imp 582 89
all 583
imp 584 89
imp 585 89
imp 578 586
imp 587 89
= 112 581
imp 589 89
all 590
imp 591 89
imp 592 89
imp 578 593
imp 594 89
imp 588 595
imp 571 596
all 597
all 598
imp 599 89
imp 567 600
imp 601 89
imp 602 89
all 603
imp 604 89
imp 344 605
imp 560 606
imp 553 607
all 608
all 609
all 610
all 611
imp 258 428
all 613
all 614
all 615
all 616
s 127
+ 618 1
s 259
= 619 620
imp 621 89
all 622
imp 623 89
* 618 5
+ 625 112
= 626 259
* 618 1
+ 628 17
= 629 259
imp 630 204
imp 627 631
imp 624 632
all 633
all 634
all 635
all 636
all 637
all 638
= 169 363
imp 640 89
all 641
imp 642 89
+ 368 17
= 644 127
imp 645 89
all 646
imp 647 89
imp 648 89
imp 643 649
imp 650 89
= 369 127
imp 652 89
all 653
imp 654 89
imp 655 89
imp 367 656
imp 657 89
imp 658 104
imp 651 659
all 660
all 661
all 662
all 663
imp 258 390
all 665
all 666
all 667
all 668
= 7 488
imp 670 89
all 671
imp 672 89
+ 521 5
= 259 674
imp 675 89
all 676
imp 677 89
imp 678 89
imp 673 679
imp 680 89
imp 681 104
imp 529 682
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
imp 588 707
imp 571 708
all 709
all 710
imp 711 89
all 712
imp 713 89
imp 692 714
imp 351 715
imp 309 716
all 717
all 718
all 719
all 720
+ 363 1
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
= 169 572
imp 737 89
all 738
imp 739 89
* 168 579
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
imp 756 258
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
imp 789 588
imp 571 790
all 791
all 792
= 169 112
imp 794 89
all 795
imp 796 89
= 259 700
imp 798 89
all 799
imp 800 89
imp 801 89
imp 698 802
imp 803 89
imp 804 588
imp 797 805
imp 793 806
all 807
all 808
all 809
all 810
all 811
all 812
all 813
* 5 579
s 815
+ 816 1
= 817 265
imp 818 89
all 819
imp 820 89
+ 270 815
= 127 822
imp 823 89
all 824
imp 825 89
imp 826 89
imp 821 827
imp 828 89
imp 258 829
imp 740 830
all 831
all 832
imp 736 89
imp 833 834
imp 835 89
imp 836 89
imp 239 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
s 572
= 169 846
imp 847 89
all 848
imp 849 89
imp 850 830
all 851
all 852
* 112 259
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
imp 239 876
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
= 224 112
imp 898 89
all 899
imp 900 89
= 224 17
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
= 919 265
imp 920 89
all 921
imp 922 89
+ 270 917
= 127 924
imp 925 89
all 926
imp 927 89
imp 928 89
imp 923 929
imp 930 89
imp 258 931
imp 740 932
all 933
all 934
imp 935 834
imp 936 89
imp 937 89
imp 239 938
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
= 128 260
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
* 5 572
s 992
+ 993 1
= 994 265
imp 995 89
all 996
imp 997 89
+ 270 992
= 127 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 998 1004
imp 1005 89
imp 258 1006
imp 243 1007
all 1008
all 1009
= 722 226
imp 1011 89
all 1012
imp 1013 89
+ 231 112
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
imp 239 1026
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
imp 239 1054
imp 1055 89
imp 1056 89
all 1057
imp 1058 89
imp 1059 89
all 1060
imp 1061 89
= 169 579
imp 1063 89
all 1064
imp 1065 89
* 5 747
s 1067
+ 1068 1
= 1069 265
imp 1070 89
all 1071
imp 1072 89
+ 270 1067
= 127 1074
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
imp 1073 1079
imp 1080 89
imp 258 1081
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
imp 239 1104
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
imp 239 1140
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
+ 747 572
= 169 1155
imp 1156 89
all 1157
imp 1158 89
imp 1159 932
all 1160
all 1161
* 259 112
s 1163
+ 1164 1
+ 572 127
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
imp 239 1186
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
imp 239 1227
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
imp 239 1241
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
imp 845 309
all 1258
all 1259
imp 309 1260
all 1261
= 296 259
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
+ 259 1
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
= 224 259
imp 1297 89
all 1298
imp 1299 89
= 224 127
imp 1301 89
all 1302
imp 1303 89
= 6 127
v n11
* 5 1306
s 1307
+ 1308 1
= 1309 265
imp 1310 89
all 1311
imp 1312 89
+ 270 1307
= 127 1314
imp 1315 89
all 1316
imp 1317 89
imp 1318 89
imp 1313 1319
imp 1320 89
imp 258 1321
imp 740 1322
all 1323
all 1324
imp 1325 834
imp 1326 89
imp 1327 89
imp 239 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
all 1334
imp 1335 89
= 7 572
imp 1337 89
all 1338
imp 1339 89
+ 572 1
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
= 619 112
imp 1394 89
all 1395
imp 1396 89
s 133
+ 1398 1
= 1399 135
imp 1400 89
all 1401
imp 1402 89
imp 108 1403
imp 1397 1404
all 1405
all 1406
all 1407
all 1408
= 5 0
imp 1410 191
+ 69 1
= 1412 112
imp 1413 89
imp 483 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
imp 305 1419
imp 1420 89
imp 1411 1421
imp 1422 89
* 17 6
= 722 1424
imp 1425 89
all 1426
imp 1427 89
imp 1423 1428
imp 305 1429
all 1430
all 1431
all 1432
+ 112 17
= 6 1434
imp 1290 191
+ 148 1
= 1437 17
imp 1438 89
imp 950 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
imp 553 1444
imp 1445 89
imp 1436 1446
imp 1447 89
= 128 148
imp 1449 89
all 1450
imp 1451 89
imp 1448 1452
imp 1435 1453
imp 553 1454
all 1455
all 1456
all 1457
all 1458
* 747 572
= 169 1460
imp 1461 89
all 1462
imp 1463 89
imp 1464 932
all 1465
all 1466
* 572 127
s 1468
* 1469 5
s 1470
= 722 1471
imp 1472 89
all 1473
imp 1474 89
* 1 1471
+ 1476 112
= 17 1477
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
imp 1475 1482
imp 1483 89
imp 1484 89
imp 1467 1485
imp 1486 89
imp 1487 89
imp 239 1488
imp 1489 89
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
all 1494
imp 1495 89
imp 845 1496
all 1497
all 1498
imp 845 1499
all 1500
all 1501
all 1502
imp 1419 89
all 1504
imp 1505 89
imp 309 1506
all 1507
all 1508
= 1 112
imp 1290 1510
+ 318 5
= 1512 127
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
imp 483 1517
imp 1518 89
imp 553 1519
imp 1520 89
imp 1511 1521
imp 1522 89
imp 1416 1523
all 1524
all 1525
all 1526
all 1527
= 1 17
imp 1410 1529
+ 70 5
= 1531 112
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
imp 219 1536
imp 1537 89
imp 305 1538
imp 1539 89
imp 1530 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
all 1545
all 1546
= 722 259
imp 1548 89
all 1549
imp 1550 89
* 127 112
+ 1552 17
= 1553 259
imp 1554 89
imp 1551 1555
imp 1556 89
= 7 259
imp 1558 89
all 1559
imp 1560 89
* 127 5
+ 1562 1
= 1563 259
imp 1564 89
imp 1561 1565
imp 1566 89
= 112 5
= 17 1
imp 1569 89
imp 1568 1570
imp 1571 89
imp 1567 1572
imp 1557 1573
all 1574
all 1575
all 1576
all 1577
all 1578
all 1579
imp 1290 1410
+ 413 1
= 1582 127
imp 1583 89
imp 950 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 553 1589
imp 1590 89
imp 1581 1591
imp 1592 89
imp 1523 1416
imp 1593 1594
imp 553 1595
all 1596
all 1597
all 1598
all 1599
imp 1523 1413
imp 1593 1601
all 1602
all 1603
all 1604
all 1605
all 1414
imp 1607 89
imp 1423 1608
all 1609
all 1610
all 1611
+ 127 112
= 168 1613
= 112 0
imp 1615 1410
= 147 112
imp 1617 89
imp 1561 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 424 1623
imp 1624 89
imp 1616 1625
imp 1626 89
= 1285 1562
imp 1628 89
all 1629
imp 1630 89
imp 1631 108
imp 1627 1632
imp 1614 1633
imp 424 1634
all 1635
all 1636
all 1637
all 1638
all 1639
s 146
+ 1641 1
= 1642 148
imp 1643 89
all 1644
imp 1645 89
imp 108 1646
imp 305 1647
imp 1397 1648
all 1649
all 1650
all 1651
all 1652
imp 1249 186
imp 1235 1654
imp 1397 1655
imp 1300 1656
all 1657
all 1658
all 1659
all 1660
all 1661
imp 1238 1137
imp 1663 89
imp 1664 89
imp 239 1665
imp 1666 89
imp 1667 89
all 1668
imp 1669 89
imp 1670 89
all 1671
imp 1672 89
imp 1112 108
imp 1673 1674
all 1675
all 1676
all 1677
imp 108 1678
all 1679
all 1680
* 5 51
s 1682
+ 1683 1
= 1684 265
imp 1685 89
all 1686
imp 1687 89
+ 270 1682
= 127 1689
imp 1690 89
all 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 258 1696
imp 571 1697
all 1698
all 1699
* 363 5
s 1701
= 224 1702
imp 1703 89
all 1704
imp 1705 89
* 1 1702
+ 1707 51
= 17 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
imp 1706 1713
imp 1714 89
imp 1715 89
imp 1700 1716
imp 1717 89
imp 1718 89
imp 239 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
all 1727
= 8 0
imp 1729 89
all 1730
imp 1731 89
imp 1732 191
all 1733
= 572 0
imp 1735 89
= 112 1
hyp
+ 747 1
= 1739 51
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
= 224 747
imp 1745 89
all 1746
imp 1747 89
= 1285 5
imp 1749 89
all 1750
imp 1751 89
= 8 259
imp 1753 89
all 1754
imp 1755 89
= 127 1
imp 1756 1757
imp 1752 1758
spec 214 112 1738
spec 1759 1 1760
v n10
* 5 1762
s 1763
+ 1764 1
= 1765 265
imp 1766 89
all 1767
imp 1768 89
+ 270 1763
= 127 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
imp 1769 1775
imp 1776 89
imp 258 1777
imp 740 1778
all 1779
all 1780
imp 1781 834
imp 1782 89
imp 1783 89
imp 239 1784
imp 1785 89
imp 1786 89
all 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1336 89
all 1795
imp 1796 89
spec 892 127 1738
spec 1797 1 1798
= 1285 17
imp 1800 89
all 1801
imp 1802 89
+ 579 1
= 1804 5
imp 1805 89
all 1806
imp 1807 89
= 1341 51
imp 1809 89
all 1810
imp 1811 89
= 127 0
imp 1812 1813
= 1804 51
imp 1815 89
all 1816
imp 1817 89
imp 1818 1813
= 224 572
imp 1820 89
all 1821
imp 1822 89
= 224 579
imp 1824 89
all 1825
imp 1826 89
= 6 572
v n12
* 5 1829
s 1830
+ 1831 1
= 1832 265
imp 1833 89
all 1834
imp 1835 89
+ 270 1830
= 127 1837
imp 1838 89
all 1839
imp 1840 89
imp 1841 89
imp 1836 1842
imp 1843 89
imp 258 1844
imp 740 1845
all 1846
all 1847
imp 1848 834
imp 1849 89
imp 1850 89
imp 239 1851
imp 1852 89
imp 1853 89
all 1854
imp 1855 89
imp 1856 89
all 1857
imp 1858 89
= 7 780
imp 1860 89
all 1861
imp 1862 89
+ 780 1
= 1864 1067
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
imp 1863 1869
imp 1870 89
imp 1871 89
imp 1859 1872
imp 1873 89
imp 1874 89
imp 1828 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1880 89
all 1881
imp 1882 89
imp 1827 1883
imp 1823 1884
imp 1885 89
imp 1819 1886
imp 1887 89
imp 1888 89
imp 1814 1889
imp 1890 89
= 259 0
imp 1818 1892
imp 1743 1892
= 6 579
v n13
* 5 1896
s 1897
+ 1898 1
= 1899 265
imp 1900 89
all 1901
imp 1902 89
+ 270 1897
= 127 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 258 1911
imp 740 1912
all 1913
all 1914
imp 1915 834
imp 1916 89
imp 1917 89
imp 239 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
= 7 1762
imp 1927 89
all 1928
imp 1929 89
+ 1762 1
= 1931 917
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
imp 1930 1936
imp 1937 89
imp 1938 89
imp 1926 1939
imp 1940 89
imp 1941 89
imp 1895 1942
imp 1943 89
imp 1944 89
all 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1748 1950
imp 1827 1951
imp 1952 89
imp 1894 1953
imp 1954 89
imp 1955 89
imp 1893 1956
imp 1957 89
imp 1066 1322
all 1959
all 1960
imp 1961 1101
imp 1962 89
imp 1963 89
imp 239 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
= 1739 5
imp 1973 89
all 1974
imp 1975 89
= 1341 112
imp 1977 89
all 1978
imp 1979 89
imp 1976 1980
imp 1972 1981
imp 1958 1982
imp 1743 1735
= 1864 51
imp 1985 89
all 1986
imp 1987 89
imp 1988 1735
= 224 780
imp 1990 89
all 1991
imp 1992 89
= 6 747
v n14
* 5 1995
s 1996
+ 1997 1
= 1998 265
imp 1999 89
all 2000
imp 2001 89
+ 270 1996
= 127 2003
imp 2004 89
all 2005
imp 2006 89
imp 2007 89
imp 2002 2008
imp 2009 89
imp 258 2010
imp 740 2011
all 2012
all 2013
imp 2014 834
imp 2015 89
imp 2016 89
imp 239 2017
imp 2018 89
imp 2019 89
all 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
= 7 1306
imp 2026 89
all 2027
imp 2028 89
+ 1306 1
= 2030 1763
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
imp 2029 2035
imp 2036 89
imp 2037 89
imp 2025 2038
imp 2039 89
imp 2040 89
imp 1994 2041
imp 2042 89
imp 2043 89
all 2044
imp 2045 89
imp 2046 89
all 2047
imp 2048 89
imp 1993 2049
imp 1748 2050
imp 2051 89
imp 1989 2052
imp 2053 89
imp 2054 89
imp 1984 2055
imp 2056 89
= 1864 5
imp 2058 89
all 2059
imp 2060 89
= 1804 17
imp 2062 89
all 2063
imp 2064 89
imp 2061 2065
imp 1859 2066
imp 2057 2067
all 2068
imp 1988 1290
= 1931 51
imp 2071 89
all 2072
imp 2073 89
imp 2074 1290
= 224 1762
imp 2076 89
all 2077
imp 2078 89
v n15
* 5 2080
s 2081
+ 2082 1
= 2083 265
imp 2084 89
all 2085
imp 2086 89
+ 270 2081
= 127 2088
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
imp 2087 2093
imp 2094 89
imp 258 2095
imp 740 2096
all 2097
all 2098
imp 2099 834
imp 2100 89
imp 2101 89
imp 239 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
imp 2107 89
all 2108
imp 2109 89
= 7 1829
imp 2111 89
all 2112
imp 2113 89
+ 1829 1
= 2115 1307
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
imp 2114 2120
imp 2121 89
imp 2122 89
imp 2110 2123
imp 2124 89
imp 2125 89
imp 1305 2126
imp 2127 89
imp 2128 89
all 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2079 2134
imp 1993 2135
imp 2136 89
imp 2075 2137
imp 2138 89
imp 2139 89
imp 2070 2140
imp 2141 89
= 1931 5
imp 2143 89
all 2144
imp 2145 89
imp 2146 117
imp 1926 2147
imp 2142 2148
all 2149
all 2150
v n16
* 5 2152
s 2153
+ 2154 1
= 2155 265
imp 2156 89
all 2157
imp 2158 89
+ 270 2153
= 127 2160
imp 2161 89
all 2162
imp 2163 89
imp 2164 89
imp 2159 2165
imp 2166 89
imp 258 2167
imp 740 2168
all 2169
all 2170
imp 2171 834
imp 2172 89
imp 2173 89
imp 239 2174
imp 2175 89
imp 2176 89
all 2177
imp 2178 89
imp 2179 89
all 2180
imp 2181 89
= 1341 1830
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
imp 1340 2187
imp 2188 89
imp 2189 89
imp 2182 2190
imp 2191 89
imp 2192 89
imp 1305 2193
imp 2194 89
imp 2195 89
all 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 1304 2201
imp 2079 2202
imp 2203 89
imp 1296 2204
imp 2205 89
imp 2206 89
imp 2075 2207
imp 2208 89
imp 2025 1377
imp 2209 2210
all 2211
all 2212
all 2213
spec 1383 259 1738
spec 2214 572 2215
spec 2151 127 2216
spec 2069 5 2217
spec 1983 1 2218
mp 1891 2219 1738
mp 1792 2220 1738
* 1829 572
= 169 2222
imp 2223 89
all 2224
imp 2225 89
imp 2226 1912
all 2227
all 2228
* 1762 127
s 2230
* 2231 5
s 2232
= 722 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 112
= 17 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
imp 2246 89
imp 2229 2247
imp 2248 89
imp 2249 89
imp 239 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
* 747 17
= 128 2259
imp 2260 89
all 2261
imp 2262 89
imp 1988 1615
imp 1818 1615
= 6 259
= 1864 1307
imp 2267 89
all 2268
imp 2269 89
imp 2270 89
imp 1863 2271
imp 2272 89
imp 2273 89
imp 2110 2274
imp 2275 89
imp 2276 89
imp 2266 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 1827 2285
imp 1993 2286
imp 2287 89
imp 2265 2288
imp 2289 89
imp 2290 89
imp 2264 2291
imp 2292 89
imp 2074 1813
imp 1743 1813
= 1931 1830
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
imp 1930 2300
imp 2301 89
imp 2302 89
imp 2182 2303
imp 2304 89
imp 2305 89
imp 1828 2306
imp 2307 89
imp 2308 89
all 2309
imp 2310 89
imp 2311 89
all 2312
imp 2313 89
imp 1748 2314
imp 2079 2315
imp 2316 89
imp 2295 2317
imp 2318 89
imp 2319 89
imp 2294 2320
imp 2321 89
* 780 112
= 1285 2323
imp 2324 89
all 2325
imp 2326 89
* 1896 579
= 169 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 2011
all 2333
all 2334
* 1306 259
s 2336
* 2337 5
s 2338
= 722 2339
imp 2340 89
all 2341
imp 2342 89
* 1 2339
+ 2344 112
= 17 2345
imp 2346 89
all 2347
imp 2348 89
imp 2349 89
imp 2343 2350
imp 2351 89
imp 2352 89
imp 2335 2353
imp 2354 89
imp 2355 89
imp 239 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 1976
imp 2327 2365
imp 2322 2366
imp 2079 2367
= 224 1306
imp 2369 89
all 2370
imp 2371 89
= 2030 51
imp 2373 89
all 2374
imp 2375 89
imp 2376 1892
imp 1988 1892
v n17
* 5 2379
s 2380
+ 2381 1
= 2382 265
imp 2383 89
all 2384
imp 2385 89
+ 270 2380
= 127 2387
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
imp 2386 2392
imp 2393 89
imp 258 2394
imp 740 2395
all 2396
all 2397
imp 2398 834
imp 2399 89
imp 2400 89
imp 239 2401
imp 2402 89
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
all 2407
imp 2408 89
= 2030 1897
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
imp 2029 2414
imp 2415 89
imp 2416 89
imp 2409 2417
imp 2418 89
imp 2419 89
imp 1895 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 1993 2428
imp 2372 2429
imp 2430 89
imp 2378 2431
imp 2432 89
imp 2433 89
imp 2377 2434
imp 2435 89
= 1341 17
imp 2437 89
all 2438
imp 2439 89
imp 2110 2061
imp 2440 2441
imp 2436 2442
imp 2372 2443
all 2444
* 579 5
= 224 1829
imp 2447 89
all 2448
imp 2449 89
= 2115 51
imp 2451 89
all 2452
imp 2453 89
imp 2454 1290
v n18
* 5 2456
s 2457
+ 2458 1
= 2459 265
imp 2460 89
all 2461
imp 2462 89
+ 270 2457
= 127 2464
imp 2465 89
all 2466
imp 2467 89
imp 2468 89
imp 2463 2469
imp 2470 89
imp 258 2471
imp 740 2472
all 2473
all 2474
imp 2475 834
imp 2476 89
imp 2477 89
imp 239 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
= 2115 1996
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
imp 2114 2491
imp 2492 89
imp 2493 89
imp 2486 2494
imp 2495 89
imp 2496 89
imp 1305 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2079 2505
imp 2450 2506
imp 2507 89
imp 2075 2508
imp 2509 89
imp 2510 89
imp 2455 2511
imp 2512 89
imp 2182 2146
imp 117 2514
imp 2513 2515
imp 2450 2516
all 2517
all 2518
= 224 1896
imp 2520 89
all 2521
imp 2522 89
+ 1896 1
= 2524 51
imp 2525 89
all 2526
imp 2527 89
imp 2528 1290
v n19
* 5 2530
s 2531
+ 2532 1
= 2533 265
imp 2534 89
all 2535
imp 2536 89
+ 270 2531
= 127 2538
imp 2539 89
all 2540
imp 2541 89
imp 2542 89
imp 2537 2543
imp 2544 89
imp 258 2545
imp 740 2546
all 2547
all 2548
imp 2549 834
imp 2550 89
imp 2551 89
imp 239 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
= 1341 2081
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
imp 1340 2565
imp 2566 89
imp 2567 89
imp 2560 2568
imp 2569 89
imp 2570 89
imp 1305 2571
imp 2572 89
imp 2573 89
all 2574
imp 2575 89
imp 2576 89
all 2577
imp 2578 89
imp 1304 2579
imp 2523 2580
imp 2581 89
imp 1296 2582
imp 2583 89
imp 2584 89
imp 2529 2585
imp 2586 89
imp 2409 692
imp 117 2588
imp 2587 2589
imp 2523 2590
all 2591
all 2592
all 2593
spec 1392 747 1738
spec 2594 572 2595
spec 2519 112 2596
spec 2445 2446 2597
spec 2368 1 2598
mp 1993 2599 1738
mp 2293 2600 1738
= 579 0
imp 2602 1410
= 296 747
imp 2604 89
all 2605
imp 2606 89
+ 2259 1
= 2608 1613
imp 2609 89
imp 1863 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 2607 2615
imp 2616 89
imp 2603 2617
imp 2618 89
s 1434
+ 112 579
= 2620 2621
= 296 780
imp 2623 89
all 2624
imp 2625 89
s 1613
+ 127 747
= 2627 2628
= 747 0
imp 2630 191
* 780 5
+ 2632 1
+ 259 127
= 2633 2634
imp 2635 89
imp 1930 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2626 2641
imp 2642 89
imp 2631 2643
imp 2644 89
= 1285 2632
imp 2646 89
all 2647
imp 2648 89
imp 2645 2649
imp 2629 2650
imp 2626 2651
= 296 1762
imp 2653 89
all 2654
imp 2655 89
+ 259 780
= 6 2657
= 780 0
imp 2659 191
* 1762 5
+ 2661 1
= 2662 17
imp 2663 89
imp 2029 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2656 2669
imp 2670 89
imp 2660 2671
imp 2672 89
= 1341 2661
imp 2674 89
all 2675
imp 2676 89
imp 2673 2677
imp 2658 2678
imp 2656 2679
all 2680
+ 572 17
= 6 2682
= 1804 148
imp 2684 89
all 2685
imp 2686 89
imp 1448 2687
imp 2683 2688
imp 553 2689
all 2690
all 2691
spec 1458 112 1738
spec 2692 579 2693
spec 2681 1434 2694
spec 2652 5 2695
= 0 579
imp 2697 89
= 2 747
imp 2699 89
all 2700
imp 2701 89
= 0 1
imp 2703 89
imp 2704 309
imp 97 2705
spec 210 0 1738
spec 2706 579 2707
spec 97 579 1738
mp 2702 2708 2709
refl 0
law 2711
subst 191 0 579 1738 2712
mp 2602 1738 2713
intro 2714
mp 2698 2710 2715
mp 2607 2696 2716
= 2627 1
+ 51 17
+ 112 2719
+ 51 112
+ 127 2721
= 2722 128
= 2719 579
imp 2607 2724
imp 1743 1290
imp 2726 89
imp 2725 2727
mp 2725 1738 1738
intro 2729
intro 2730
mp 2728 1738 2731
intro 2732
dne 2733
mp 2607 2734 2716
refl 2720
law 2736
subst 2723 2719 579 2735 2737
+ 17 112
+ 51 2739
= 1 2722
= 2722 1
+ 51 1434
+ 51 1613
= 2744 296
+ 1 127
= 128 2746
spec 15 112 1738
spec 2747 17 2748
refl 2743
law 2750
subst 2745 1434 2739 2749 2751
+ 127 296
+ 51 128
= 2753 2754
+ 259 8
+ 5 1285
= 2756 2757
all 2758
spec 34 112 1738
spec 2759 51 2760
spec 2755 17 2761
subst 2742 2743 2740 2752 2762
subst 2741 2720 2740 2763 2737
+ 2739 51
+ 112 127
+ 2766 51
= 2767 1
+ 17 2721
+ 112 296
+ 51 113
= 2770 2771
+ 127 8
+ 5 128
= 2773 2774
all 2775
spec 34 17 1738
spec 2776 51 2777
spec 2772 112 2778
+ 112 51
+ 17 2780
+ 127 51
+ 112 2782
= 2783 113
spec 2747 51 2748
refl 2781
law 2786
subst 2784 2780 2721 2785 2787
+ 2766 1
+ 112 128
= 2789 2790
+ 127 5
+ 2792 1
= 2793 2773
all 2794
spec 23 17 1738
spec 2795 112 2796
spec 2791 51 2797
subst 2768 2781 2769 2788 2798
subst 2768 2769 2740 2779 2799
s 2739
= 1 2767
+ 2739 0
s 2803
+ 2766 0
s 2805
= 2806 193
add0 2739
law 2808
refl 2804
law 2810
subst 2807 2803 2739 2809 2811
addS 2739 0
law 2813
subst 2768 2804 2801 2812 2814
refl 2765
law 2816
subst 2802 2765 2801 2815 2817
= 2627 193
refl 2620
law 2820
subst 2819 1434 2739 2749 2821
subst 2718 2801 2765 2818 2822
subst 2718 2765 2740 2800 2823
subst 2718 2740 2720 2764 2824
subst 2718 2720 2621 2738 2825
mp 2622 2717 2826
mp 2619 2827 1738
mp 2263 2601 2828
imp 1972 2364
* 1995 572
= 169 2831
imp 2832 89
all 2833
imp 2834 89
imp 2835 2096
all 2836
all 2837
* 1829 127
s 2839
* 2840 5
s 2841
= 722 2842
imp 2843 89
all 2844
imp 2845 89
* 1 2842
+ 2847 112
= 17 2848
imp 2849 89
all 2850
imp 2851 89
imp 2852 89
imp 2846 2853
imp 2854 89
imp 2855 89
imp 2838 2856
imp 2857 89
imp 2858 89
imp 239 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 1859 2867
all 2868
= 169 1829
imp 2870 89
all 2871
imp 2872 89
imp 2873 1912
all 2874
all 2875
s 747
+ 2877 1
s 1762
* 2879 5
s 2880
= 2878 2881
imp 2882 89
all 2883
imp 2884 89
* 1 2881
+ 2886 747
= 17 2887
imp 2888 89
all 2889
imp 2890 89
imp 2891 89
imp 2885 2892
imp 2893 89
imp 2894 89
imp 2876 2895
imp 2896 89
imp 2897 89
imp 239 2898
imp 2899 89
imp 2900 89
all 2901
imp 2902 89
imp 2903 89
all 2904
imp 2905 89
= 169 1896
imp 2907 89
all 2908
imp 2909 89
imp 2910 2011
all 2911
all 2912
s 1306
* 2914 5
s 2915
= 722 2916
imp 2917 89
all 2918
imp 2919 89
* 1 2916
+ 2921 112
= 17 2922
imp 2923 89
all 2924
imp 2925 89
imp 2926 89
imp 2920 2927
imp 2928 89
imp 2929 89
imp 2913 2930
imp 2931 89
imp 2932 89
imp 239 2933
imp 2934 89
imp 2935 89
all 2936
imp 2937 89
imp 2938 89
all 2939
imp 2940 89
* 2080 572
= 169 2942
imp 2943 89
all 2944
imp 2945 89
imp 2946 2168
all 2947
all 2948
* 1896 127
s 2950
* 2951 5
s 2952
= 722 2953
imp 2954 89
all 2955
imp 2956 89
* 1 2953
+ 2958 112
= 17 2959
imp 2960 89
all 2961
imp 2962 89
imp 2963 89
imp 2957 2964
imp 2965 89
imp 2966 89
imp 2949 2967
imp 2968 89
imp 2969 89
imp 239 2970
imp 2971 89
imp 2972 89
all 2973
imp 2974 89
imp 2975 89
all 2976
imp 2977 89
imp 845 2978
all 2979
all 2980
imp 2941 2981
imp 1464 2395
all 2983
all 2984
imp 2985 1485
imp 2986 89
imp 2987 89
imp 239 2988
imp 2989 89
imp 2990 89
all 2991
imp 2992 89
imp 2993 89
all 2994
imp 2995 89
imp 845 2996
all 2997
all 2998
imp 2110 2999
all 3000
spec 1502 747 1738
spec 3001 579 3002
spec 2982 259 3003
mp 2906 3004 1738
spec 2869 5 3005
spec 2830 1 3006
mp 1792 3007 1738
mp 2258 2829 3008
mp 1808 2221 3009
mp 1803 1738 3010
intro 3011
gen 3012
mp 1794 1799 3013
intro 3014
dne 3015
mp 692 1761 3016
= 169 780
imp 3018 89
all 3019
imp 3020 89
imp 3021 1778
all 3022
all 3023
s 579
* 3025 5
s 3026
= 722 3027
imp 3028 89
all 3029
imp 3030 89
* 1 3027
+ 3032 112
= 17 3033
imp 3034 89
all 3035
imp 3036 89
imp 3037 89
imp 3031 3038
imp 3039 89
imp 3040 89
imp 3024 3041
imp 3042 89
imp 3043 89
imp 239 3044
imp 3045 89
imp 3046 89
all 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
spec 1797 112 1798
= 25 259
imp 3056 89
all 3057
imp 3058 89
* 747 259
= 128 3060
imp 3061 89
all 3062
imp 3063 89
imp 2630 1290
+ 2323 1
= 3066 2634
imp 3067 89
imp 1930 3068
imp 3069 89
imp 3070 89
all 3071
imp 3072 89
imp 2626 3073
imp 3074 89
imp 3065 3075
imp 3076 89
imp 2649 121
imp 3077 3078
imp 2629 3079
imp 2626 3080
s 2634
= 3082 2657
imp 2659 1410
* 1762 17
+ 3085 1
+ 572 259
= 3086 3087
imp 3088 89
imp 2029 3089
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 2656 3094
imp 3095 89
imp 3084 3096
imp 3097 89
imp 2677 108
imp 3098 3099
imp 3083 3100
imp 2656 3101
all 3102
= 296 1306
imp 3104 89
all 3105
imp 3106 89
+ 572 1762
= 168 3108
= 1762 0
imp 3110 1410
* 1306 17
+ 3112 1
= 3113 112
imp 3114 89
imp 2114 3115
imp 3116 89
imp 3117 89
all 3118
imp 3119 89
imp 3107 3120
imp 3121 89
imp 3111 3122
imp 3123 89
* 1306 5
= 1804 3125
imp 3126 89
all 3127
imp 3128 89
imp 3129 108
imp 3124 3130
imp 3109 3131
imp 3107 3132
all 3133
all 3134
+ 579 112
= 168 3136
= 1739 1562
imp 3138 89
all 3139
imp 3140 89
imp 3141 108
imp 1627 3142
imp 3137 3143
imp 424 3144
all 3145
all 3146
all 3147
spec 1639 112 1738
spec 3148 579 3149
spec 3135 1434 3150
spec 3103 5 3151
spec 3081 127 3152
mp 2607 3153 2716
mp 2622 3154 2826
mp 2619 3155 1738
* 1829 780
= 169 3157
imp 3158 89
all 3159
imp 3160 89
imp 3161 1912
all 3162
all 3163
* 1762 579
s 3165
* 3166 5
s 3167
= 722 3168
imp 3169 89
all 3170
imp 3171 89
* 1 3168
+ 3173 112
= 17 3174
imp 3175 89
all 3176
imp 3177 89
imp 3178 89
imp 3172 3179
imp 3180 89
imp 3181 89
imp 3164 3182
imp 3183 89
imp 3184 89
imp 239 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
* 1896 1762
= 169 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 2011
all 3199
all 3200
* 1306 747
s 3202
* 3203 5
s 3204
= 722 3205
imp 3206 89
all 3207
imp 3208 89
* 1 3205
+ 3210 112
= 17 3211
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
imp 3209 3216
imp 3217 89
imp 3218 89
imp 3201 3219
imp 3220 89
imp 3221 89
imp 239 3222
imp 3223 89
imp 3224 89
all 3225
imp 3226 89
imp 3227 89
all 3228
imp 3229 89
* 780 572
= 1285 3231
imp 3232 89
all 3233
imp 3234 89
imp 1976 3235
imp 3230 3236
imp 2322 3237
imp 2061 2440
imp 2110 3239
imp 2436 3240
all 3241
* 579 127
imp 2182 2147
imp 2513 3244
all 3245
all 3246
imp 2409 1377
imp 2587 3248
all 3249
all 3250
all 3251
spec 1383 747 1738
spec 3252 572 3253
spec 3247 112 3254
spec 3242 3243 3255
spec 3238 1 3256
mp 2293 3257 1738
= 169 1762
imp 3259 89
all 3260
imp 3261 89
imp 3262 1322
all 3263
all 3264
* 2877 5
s 3266
= 722 3267
imp 3268 89
all 3269
imp 3270 89
* 1 3267
+ 3272 112
= 17 3273
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
imp 3271 3278
imp 3279 89
imp 3280 89
imp 3265 3281
imp 3282 89
imp 3283 89
imp 239 3284
imp 3285 89
imp 3286 89
all 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 3230
spec 2869 127 3005
spec 3293 1 3294
mp 3052 3295 1738
mp 3193 3258 3296
= 1285 259
imp 3298 89
all 3299
imp 3300 89
= 1341 572
imp 3302 89
all 3303
imp 3304 89
imp 3292 1976
imp 3305 3306
imp 1958 3307
imp 1827 3308
imp 1859 2061
imp 2065 3310
imp 2057 3311
imp 1748 3312
all 3313
imp 1926 2146
imp 117 3315
imp 2142 3316
imp 1993 3317
all 3318
all 3319
imp 2025 692
imp 117 3321
imp 2209 3322
imp 2079 3323
all 3324
all 3325
all 3326
spec 1392 259 1738
spec 3327 572 3328
spec 3320 127 3329
spec 3314 127 3330
spec 3309 1 3331
imp 243 1912
all 3333
all 3334
imp 3335 283
imp 3336 89
imp 3337 89
imp 239 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
imp 3343 89
all 3344
imp 3345 89
imp 243 2011
all 3347
all 3348
imp 3349 283
imp 3350 89
imp 3351 89
imp 239 3352
imp 3353 89
imp 3354 89
all 3355
imp 3356 89
imp 3357 89
all 3358
imp 3359 89
= 224 5
imp 3361 89
all 3362
imp 3363 89
imp 2941 3364
imp 3360 3365
imp 2626 3366
imp 2079 3367
imp 243 2096
all 3369
all 3370
= 619 226
imp 3372 89
all 3373
imp 3374 89
+ 231 127
= 17 3376
imp 3377 89
all 3378
imp 3379 89
imp 3380 89
imp 3375 3381
imp 3382 89
imp 3383 89
imp 3371 3384
imp 3385 89
imp 3386 89
imp 239 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
= 169 1995
imp 3396 89
all 3397
imp 3398 89
imp 3399 2096
all 3400
all 3401
s 1829
* 3403 5
s 3404
= 722 3405
imp 3406 89
all 3407
imp 3408 89
* 1 3405
+ 3410 112
= 17 3411
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
imp 3409 3416
imp 3417 89
imp 3418 89
imp 3402 3419
imp 3420 89
imp 3421 89
imp 239 3422
imp 3423 89
imp 3424 89
all 3425
imp 3426 89
imp 3427 89
all 3428
imp 3429 89
imp 3430 186
imp 3395 3431
imp 2656 3432
imp 2372 3433
all 3434
imp 243 2168
all 3436
all 3437
imp 3438 3384
imp 3439 89
imp 3440 89
imp 239 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 1066 2168
all 3450
all 3451
imp 3452 1101
imp 3453 89
imp 3454 89
imp 239 3455
imp 3456 89
imp 3457 89
all 3458
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 186
imp 3449 3464
imp 553 3465
imp 2450 3466
all 3467
all 3468
imp 1205 2395
all 3470
all 3471
imp 3472 1224
imp 3473 89
imp 3474 89
imp 239 3475
imp 3476 89
imp 3477 89
all 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 1066 2395
all 3484
all 3485
imp 3486 1101
imp 3487 89
imp 3488 89
imp 239 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 186
imp 3483 3498
imp 1397 3499
imp 2523 3500
all 3501
all 3502
all 3503
spec 1661 747 1738
spec 3504 0 3505
spec 3469 579 3506
spec 3435 51 3507
spec 3368 259 3508
mp 1993 3509 1738
mp 2607 3510 2716
spec 294 747 1738
mp 3346 3511 3512
mp 2906 3513 1738
mp 1823 3332 3514
mp 1891 3515 1738
spec 92 127 1738
mp 3301 3516 3517
mp 3052 3518 1738
mp 1808 3297 3519
mp 3064 3156 3520
mp 3059 1738 3521
intro 3522
gen 3523
mp 3054 3055 3524
intro 3525
dne 3526
mp 428 3017 3527
intro 3528
imp 2061 89
imp 3530 1863
spec 221 579 1738
spec 3531 51 3532
mp 1744 3533 1738
mp 1748 3529 3534
mp 1737 1738 3535
intro 3536
= 1 5
spec 1733 1 1738
* 579 0
= 113 3540
imp 3541 89
all 3542
imp 3543 89
imp 1735 191
= 296 579
imp 3546 89
all 3547
imp 3548 89
= 7 747
imp 3550 89
all 3551
imp 3552 89
+ 2446 1
= 3554 1434
imp 3555 89
imp 3553 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
imp 3549 3561
imp 3562 89
imp 3545 3563
imp 3564 89
s 18
+ 17 572
= 3566 3567
* 747 5
= 128 3569
imp 3570 89
all 3571
imp 3572 89
imp 3573 108
imp 2619 3574
imp 2622 3575
imp 2607 3576
imp 2630 1410
* 780 17
+ 3579 1
= 3580 2634
imp 3581 89
imp 1930 3582
imp 3583 89
imp 3584 89
all 3585
imp 3586 89
imp 2626 3587
imp 3588 89
imp 3578 3589
imp 3590 89
imp 2649 108
imp 3591 3592
imp 2629 3593
imp 2626 3594
all 3595
= 168 2657
= 3086 112
imp 3598 89
imp 2029 3599
imp 3600 89
imp 3601 89
all 3602
imp 3603 89
imp 2656 3604
imp 3605 89
imp 3084 3606
imp 3607 89
imp 3608 3099
imp 3597 3609
imp 2656 3610
all 3611
all 3612
+ 572 112
= 168 3614
= 1804 1562
imp 3616 89
all 3617
imp 3618 89
imp 3619 108
imp 1627 3620
imp 3615 3621
imp 424 3622
all 3623
all 3624
all 3625
spec 1639 17 1738
spec 3626 572 3627
spec 3613 18 3628
spec 3596 1 3629
spec 3577 0 3630
= 0 572
imp 3632 89
= 2 579
imp 3634 89
all 3635
imp 3636 89
spec 2706 572 2707
spec 97 572 1738
mp 3637 3638 3639
subst 191 0 572 1738 2712
mp 1735 1738 3641
intro 3642
mp 3633 3640 3643
mp 3549 3631 3644
= 2620 1
+ 51 5
+ 17 3647
= 2720 113
= 3647 572
imp 3549 3650
imp 1818 1410
imp 3652 89
imp 3651 3653
mp 3651 1738 1738
intro 3655
intro 3656
mp 3654 1738 3657
intro 3658
dne 3659
mp 3549 3660 3644
refl 3648
law 3662
subst 3649 3647 572 3661 3663
+ 5 17
+ 51 3665
= 1 2720
= 2720 1
+ 51 18
= 2743 296
+ 1 112
= 113 3671
spec 15 17 1738
spec 3672 5 3673
refl 3669
law 3675
subst 3670 18 3665 3674 3676
spec 2772 5 2778
subst 3668 3669 3666 3677 3678
subst 3667 3648 3666 3679 3663
+ 3665 51
= 2765 1
+ 5 2719
+ 17 296
+ 51 25
= 3684 3685
+ 112 8
+ 5 113
= 3687 3688
all 3689
spec 34 5 1738
spec 3690 51 3691
spec 3686 17 3692
+ 17 51
+ 5 3694
= 2781 25
spec 3672 51 3673
refl 3695
law 3698
subst 3696 3694 2719 3697 3699
+ 2739 1
+ 17 113
= 3701 3702
= 159 3687
all 3704
spec 23 5 1738
spec 3705 17 3706
spec 3703 51 3707
subst 3682 3695 3683 3700 3708
subst 3682 3683 3666 3693 3709
s 3665
= 1 2765
+ 3665 0
s 3713
= 2804 193
add0 3665
law 3716
refl 3714
law 3718
subst 3715 3713 3665 3717 3719
addS 3665 0
law 3721
subst 3682 3714 3711 3720 3722
refl 3681
law 3724
subst 3712 3681 3711 3723 3725
= 2620 193
refl 3566
law 3728
subst 3727 18 3665 3674 3729
subst 3646 3711 3681 3726 3730
subst 3646 3681 3666 3710 3731
subst 3646 3666 3648 3680 3732
subst 3646 3648 3567 3664 3733
mp 3568 3645 3734
mp 3565 3735 1738
* 572 0
= 17 3737
imp 1737 692
spec 110 17 1738
spec 3739 3737 3740
= 1 3540
mul0 572
law 3743
refl 3737
law 3745
subst 3742 3737 0 3744 3746
imp 1812 1290
= 1739 1763
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 3553 3753
imp 3754 89
imp 3755 89
imp 2025 3756
imp 3757 89
imp 3758 89
imp 1305 3759
imp 3760 89
imp 3761 89
all 3762
imp 3763 89
imp 3764 89
all 3765
imp 3766 89
imp 1823 3767
imp 1748 3768
imp 3769 89
imp 3748 3770
imp 3771 89
imp 3772 89
imp 2726 3773
imp 3774 89
imp 1988 191
imp 1818 191
imp 916 2277
imp 3778 89
imp 3779 89
all 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 1827 3785
imp 1993 3786
imp 3787 89
imp 3777 3788
imp 3789 89
imp 3790 89
imp 3776 3791
imp 3792 89
imp 3793 191
imp 1988 3794
imp 2074 191
= 128 1830
imp 3797 89
all 3798
imp 3799 89
imp 3800 89
imp 950 3801
imp 3802 89
imp 3803 89
imp 2182 3804
imp 3805 89
imp 3806 89
imp 916 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
all 3813
imp 3814 89
imp 905 3815
imp 2079 3816
imp 3817 89
imp 915 3818
imp 3819 89
imp 3820 89
imp 3796 3821
imp 3822 89
imp 3823 191
imp 2074 3824
all 3825
spec 1283 579 1738
spec 3826 259 3827
spec 3795 17 3828
mp 1743 3829 1738
mp 3775 3830 1738
subst 1737 0 3737 3747 3831
mp 3738 3741 3832
mp 3544 3736 3833
mp 1732 3539 3834
refl 1
law 3836
subst 3538 1 0 3835 3837
imp 1289 1615
imp 1812 1615
= 1739 815
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
imp 3553 3845
imp 3846 89
imp 3847 89
imp 1336 3848
imp 3849 89
imp 3850 89
imp 2266 3851
imp 3852 89
imp 3853 89
all 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 1823 3859
imp 1300 3860
imp 3861 89
imp 3840 3862
imp 3863 89
imp 3864 89
imp 3839 3865
imp 3866 89
imp 1812 191
imp 916 1875
imp 3869 89
imp 3870 89
all 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 1827 3876
imp 1823 3877
imp 3878 89
imp 3777 3879
imp 3880 89
imp 3881 89
imp 3868 3882
imp 3883 89
imp 3884 191
imp 1812 3885
= 128 917
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
imp 950 3891
imp 3892 89
imp 3893 89
imp 1926 3894
imp 3895 89
imp 3896 89
imp 916 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 905 3905
imp 1827 3906
imp 3907 89
imp 915 3908
imp 3909 89
imp 3910 89
imp 3777 3911
imp 3912 89
imp 3913 191
imp 1818 3914
all 3915
spec 1283 127 1738
spec 3916 259 3917
spec 3886 112 3918
= 169 1306
imp 3920 89
all 3921
imp 3922 89
imp 3923 1697
all 3924
all 3925
s 780
* 3927 5
s 3928
= 224 3929
imp 3930 89
all 3931
imp 3932 89
* 1 3929
+ 3934 51
= 17 3935
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
imp 3933 3940
imp 3941 89
imp 3942 89
imp 3926 3943
imp 3944 89
imp 3945 89
imp 239 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3923 1845
all 3955
all 3956
+ 3025 1
= 3958 3929
imp 3959 89
all 3960
imp 3961 89
+ 3934 579
= 17 3963
imp 3964 89
all 3965
imp 3966 89
imp 3967 89
imp 3962 3968
imp 3969 89
imp 3970 89
imp 3957 3971
imp 3972 89
imp 3973 89
imp 239 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 2873 1697
all 3983
all 3984
= 722 2881
imp 3986 89
all 3987
imp 3988 89
+ 2886 112
= 17 3990
imp 3991 89
all 3992
imp 3993 89
imp 3994 89
imp 3989 3995
imp 3996 89
imp 3997 89
imp 3985 3998
imp 3999 89
imp 4000 89
imp 239 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
= 1341 5
imp 4010 89
all 4011
imp 4012 89
imp 4009 4013
imp 2906 4014
= 619 2916
imp 4016 89
all 4017
imp 4018 89
+ 2921 127
= 17 4020
imp 4021 89
all 4022
imp 4023 89
imp 4024 89
imp 4019 4025
imp 4026 89
imp 4027 89
imp 2913 4028
imp 4029 89
imp 4030 89
imp 239 4031
imp 4032 89
imp 4033 89
all 4034
imp 4035 89
imp 4036 89
all 4037
imp 4038 89
imp 2910 1697
all 4040
all 4041
imp 4042 2930
imp 4043 89
imp 4044 89
imp 239 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 108
imp 4039 4054
all 4055
imp 1066 2096
all 4057
all 4058
imp 4059 1137
imp 4060 89
imp 4061 89
imp 239 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
imp 1066 1697
all 4071
all 4072
imp 4073 1101
imp 4074 89
imp 4075 89
imp 239 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 108
imp 4070 4085
all 4086
all 4087
imp 3452 1137
imp 4089 89
imp 4090 89
imp 239 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 89
all 4097
imp 4098 89
imp 4099 1674
all 4100
all 4101
all 4102
imp 2061 4103
spec 1680 579 1738
spec 4104 51 4105
mp 1743 4106 1738
spec 4088 572 4107
spec 4056 127 4108
spec 4015 51 4109
mp 3982 4110 1738
spec 1727 572 1738
mp 3954 4111 4112
mp 1289 3919 4113
mp 3867 4114 1738
subst 1757 0 1 3838 4115
mp 1737 1738 4116
intro 4117
mp 1744 3537 4118
intro 4119
dne 4120
mp 1737 1738 4121
intro 4122
mp 3545 1738 1738
intro 4124
intro 4125
mp 3564 1738 4126
intro 4127
dne 4128
mp 1735 4129 1738
subst 3538 1 0 4130 3837
= 127 51
= 259 1
imp 4133 4013
spec 110 127 1738
spec 4134 51 4135
imp 243 1845
all 4137
all 4138
= 3958 226
imp 4140 89
all 4141
imp 4142 89
+ 231 579
= 17 4144
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
imp 4143 4149
imp 4150 89
imp 4151 89
imp 4139 4152
imp 4153 89
imp 4154 89
imp 239 4155
imp 4156 89
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
all 4161
imp 4162 89
imp 3335 1023
imp 4164 89
imp 4165 89
imp 239 4166
imp 4167 89
imp 4168 89
all 4169
imp 4170 89
imp 4171 89
all 4172
imp 4173 89
imp 4174 1035
spec 1037 579 1738
spec 4175 127 4176
imp 571 1912
all 4178
all 4179
= 2878 1702
imp 4181 89
all 4182
imp 4183 89
+ 1707 747
= 17 4185
imp 4186 89
all 4187
imp 4188 89
imp 4189 89
imp 4184 4190
imp 4191 89
imp 4192 89
imp 4180 4193
imp 4194 89
imp 4195 89
imp 239 4196
imp 4197 89
imp 4198 89
all 4199
imp 4200 89
imp 4201 89
all 4202
imp 4203 89
subst 4204 572 0 1738 1738
mp 4163 4177 4205
mp 4132 4136 4206
mp 1289 3919 4207
mp 3867 4208 1738
subst 1757 0 1 4131 4209
mp 1737 1738 4210
intro 4211
mp 1736 4123 4212
intro 4213
dne 4214
intro 4215
intro 4216
intro 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
gen 4225
gen 4226
gen 4227
intro 4228
spec 214 1 1738
spec 213 0 4230
mp 1732 4231 1738
spec 97 1 1738
mp 97 4232 4233
intro 4234
gen 4235
mp 1734 4229 4236
intro 4237
= 169 620
imp 4239 89
all 4240
imp 4241 89
imp 4242 1697
all 4243
all 4244
s 363
* 4246 5
s 4247
= 224 4248
imp 4249 89
all 4250
imp 4251 89
* 1 4248
+ 4253 51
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
imp 239 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 1727 4273
all 4274
imp 243 1697
all 4276
all 4277
imp 4278 283
imp 4279 89
imp 4280 89
imp 239 4281
imp 4282 89
imp 4283 89
all 4284
imp 4285 89
imp 4286 89
all 4287
imp 4288 89
ind 1727
spec 294 51 1738
mp 4289 4290 4291
imp 850 1697
all 4293
all 4294
imp 4295 1051
imp 4296 89
imp 4297 89
imp 239 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 4303 89
all 4304
imp 4305 89
* 51 51
spec 56 51 1738
imp 740 1697
all 4309
all 4310
imp 4311 834
imp 4312 89
imp 4313 89
imp 239 4314
imp 4315 89
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
all 4320
imp 4321 89
* 112 51
s 4323
+ 4324 1
= 4325 859
imp 4326 89
all 4327
imp 4328 89
+ 864 4323
= 17 4330
imp 4331 89
all 4332
imp 4333 89
imp 4334 89
imp 4329 4335
imp 4336 89
imp 4337 89
imp 4295 4338
imp 4339 89
imp 4340 89
imp 239 4341
imp 4342 89
imp 4343 89
all 4344
imp 4345 89
imp 4346 89
all 4347
imp 4348 89
imp 4322 4349
all 4350
spec 887 51 1738
spec 4351 1 4352
spec 4350 51 4353
mp 1727 4354 1738
subst 4306 4307 51 4308 4355
intro 4356
gen 4357
mp 4275 4292 4358
mp 1728 4238 4359
intro 4360
= 169 3025
imp 4362 89
all 4363
imp 4364 89
imp 4365 932
all 4366
all 4367
s 620
* 4369 5
s 4370
= 619 4371
imp 4372 89
all 4373
imp 4374 89
* 1 4371
+ 4376 127
= 17 4377
imp 4378 89
all 4379
imp 4380 89
imp 4381 89
imp 4375 4382
imp 4383 89
imp 4384 89
imp 4368 4385
imp 4386 89
imp 4387 89
imp 239 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4365 1082
all 4397
all 4398
= 722 4371
imp 4400 89
all 4401
imp 4402 89
+ 4376 112
= 17 4404
imp 4405 89
all 4406
imp 4407 89
imp 4408 89
imp 4403 4409
imp 4410 89
imp 4411 89
imp 4399 4412
imp 4413 89
imp 4414 89
imp 239 4415
imp 4416 89
imp 4417 89
all 4418
imp 4419 89
imp 4420 89
all 4421
imp 4422 89
imp 4423 108
imp 4396 4424
all 4425
all 4426
imp 1677 4427
all 4428
imp 243 1082
all 4430
all 4431
imp 4432 3384
imp 4433 89
imp 4434 89
imp 239 4435
imp 4436 89
imp 4437 89
all 4438
imp 4439 89
imp 4440 89
all 4441
imp 4442 89
imp 243 830
all 4444
all 4445
imp 4446 1023
imp 4447 89
imp 4448 89
imp 239 4449
imp 4450 89
imp 4451 89
all 4452
imp 4453 89
imp 4454 89
all 4455
imp 4456 89
imp 4457 108
imp 4443 4458
all 4459
all 4460
ind 1677
imp 1569 121
spec 110 5 1738
spec 4463 1 4464
imp 243 932
all 4466
all 4467
imp 4468 1023
imp 4469 89
imp 4470 89
imp 239 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 1035
spec 1037 112 1738
spec 4480 5 4481
mp 4443 4482 1738
refl 5
law 4484
subst 1529 5 51 4483 4485
= 51 1
imp 4432 1023
imp 4488 89
imp 4489 89
imp 239 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 4498 1035
spec 1037 17 1738
spec 4499 1 4500
mp 4457 4501 1738
subst 3538 1 51 4502 3837
refl 51
law 4504
subst 4487 51 1 4503 4505
subst 3538 51 5 4486 4506
mp 104 4465 4507
intro 4508
intro 4509
gen 4510
gen 4511
mp 4461 4462 4512
imp 1205 1778
all 4514
all 4515
= 722 1210
imp 4517 89
all 4518
imp 4519 89
+ 1215 112
= 17 4521
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
imp 4520 4526
imp 4527 89
imp 4528 89
imp 4516 4529
imp 4530 89
imp 4531 89
imp 239 4532
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
all 4538
imp 4539 89
* 1 259
= 17 4541
imp 4542 89
imp 4540 4543
imp 4544 89
imp 4545 89
all 4546
= 169 2877
imp 4548 89
all 4549
imp 4550 89
imp 4551 1778
all 4552
all 4553
s 846
* 4555 5
s 4556
= 722 4557
imp 4558 89
all 4559
imp 4560 89
* 1 4557
+ 4562 112
= 17 4563
imp 4564 89
all 4565
imp 4566 89
imp 4567 89
imp 4561 4568
imp 4569 89
imp 4570 89
imp 4554 4571
imp 4572 89
imp 4573 89
imp 239 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 3021 1322
all 4583
all 4584
imp 4585 3041
imp 4586 89
imp 4587 89
imp 239 4588
imp 4589 89
imp 4590 89
all 4591
imp 4592 89
imp 4593 89
all 4594
imp 4595 89
* 1 572
= 5 4597
imp 4598 89
imp 4596 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4582 4604
imp 850 1322
all 4606
all 4607
imp 4608 1051
imp 4609 89
imp 4610 89
imp 239 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 1066 1845
all 4620
all 4621
imp 4622 1101
imp 4623 89
imp 4624 89
imp 239 4625
imp 4626 89
imp 4627 89
all 4628
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
* 1 579
= 5 4634
imp 4635 89
imp 4633 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4619 4641
all 4642
spec 1123 127 1738
spec 4643 17 4644
spec 4605 5 4645
mp 4396 4646 1738
imp 3052 4543
imp 4648 89
imp 4649 89
all 4650
imp 4551 932
all 4652
all 4653
= 619 4557
imp 4655 89
all 4656
imp 4657 89
+ 4562 127
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 4654 4667
imp 4668 89
imp 4669 89
imp 239 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
= 169 3927
imp 4679 89
all 4680
imp 4681 89
imp 4682 1778
all 4683
all 4684
s 3025
* 4686 5
s 4687
= 722 4688
imp 4689 89
all 4690
imp 4691 89
* 1 4688
+ 4693 112
= 17 4694
imp 4695 89
all 4696
imp 4697 89
imp 4698 89
imp 4692 4699
imp 4700 89
imp 4701 89
imp 4685 4702
imp 4703 89
imp 4704 89
imp 239 4705
imp 4706 89
imp 4707 89
all 4708
imp 4709 89
imp 4710 89
all 4711
imp 4712 89
imp 3292 4599
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4713 4718
spec 4643 112 4644
spec 4719 5 4720
mp 4678 4721 1738
* 17 579
+ 4723 1
= 4724 112
imp 4725 89
all 4726
imp 4727 89
= 128 4723
imp 4729 89
all 4730
imp 4731 89
* 112 747
= 1285 4733
imp 4734 89
all 4735
imp 4736 89
+ 4733 1
= 4738 5
imp 4739 89
all 4740
imp 4741 89
imp 4742 1752
imp 4737 4743
imp 108 4013
imp 2440 4745
all 4746
spec 125 112 1738
spec 4747 992 4748
spec 4744 17 4749
= 112 992
imp 1757 1752
spec 110 112 1738
spec 4752 992 4753
mp 4751 4754 1738
mp 4732 4750 4755
+ 992 1
= 4757 112
imp 4758 89
all 4759
imp 4760 89
= 4724 992
imp 4762 89
all 4763
imp 4764 89
= 4738 4723
imp 4766 89
all 4767
imp 4768 89
= 4724 5
imp 4770 89
all 4771
imp 4772 89
imp 4773 4742
imp 4769 4774
* 127 780
+ 4776 1
= 4777 17
imp 4778 89
all 4779
imp 4780 89
= 4777 5
imp 4782 89
all 4783
imp 4784 89
imp 108 4785
imp 4781 4786
all 4787
spec 125 992 1738
spec 4788 4541 4789
spec 4775 17 4790
= 1804 572
imp 4792 89
all 4793
imp 4794 89
= 4738 69
imp 4796 89
all 4797
imp 4798 89
imp 1976 4799
imp 117 4800
= 1285 112
imp 4802 89
all 4803
imp 4804 89
* 259 17
+ 4806 1
= 4807 148
imp 4808 89
all 4809
imp 4810 89
imp 108 4811
imp 4805 4812
all 4813
all 4814
spec 157 5 1738
spec 4815 1 4816
spec 155 572 4817
spec 4801 259 4818
= 619 3027
imp 4820 89
all 4821
imp 4822 89
+ 3032 127
= 17 4824
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
imp 4823 4829
imp 4830 89
imp 4831 89
imp 4585 4832
imp 4833 89
imp 4834 89
imp 239 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 3262 1845
all 4844
all 4845
+ 620 1
= 4847 3267
imp 4848 89
all 4849
imp 4850 89
+ 3272 259
= 17 4852
imp 4853 89
all 4854
imp 4855 89
imp 4856 89
imp 4851 4857
imp 4858 89
imp 4859 89
imp 4846 4860
imp 4861 89
imp 4862 89
imp 239 4863
imp 4864 89
imp 4865 89
all 4866
imp 4867 89
imp 4868 89
all 4869
imp 4870 89
imp 3292 121
imp 4871 4872
imp 3923 1912
all 4874
all 4875
= 619 3929
imp 4877 89
all 4878
imp 4879 89
+ 3934 127
= 17 4881
imp 4882 89
all 4883
imp 4884 89
imp 4885 89
imp 4880 4886
imp 4887 89
imp 4888 89
imp 4876 4889
imp 4890 89
imp 4891 89
imp 239 4892
imp 4893 89
imp 4894 89
all 4895
imp 4896 89
imp 4897 89
all 4898
imp 4899 89
= 722 3929
imp 4901 89
all 4902
imp 4903 89
+ 3934 112
= 17 4905
imp 4906 89
all 4907
imp 4908 89
imp 4909 89
imp 4904 4910
imp 4911 89
imp 4912 89
imp 3957 4913
imp 4914 89
imp 4915 89
imp 239 4916
imp 4917 89
imp 4918 89
all 4919
imp 4920 89
imp 4921 89
all 4922
imp 4923 89
imp 4924 108
imp 4900 4925
all 4926
spec 4927 5 1738
spec 4873 1 4928
mp 4843 4929 1738
mp 3052 4930 1738
mp 108 4819 4931
mp 4795 4932 1738
mp 4765 4791 4933
= 4541 17
= 992 1
imp 4936 4773
spec 110 4541 1738
spec 4937 17 4938
refl 17
law 4940
subst 1510 17 4541 1738 4941
mp 4935 4939 4942
mp 4761 4934 4943
mp 4728 4756 4944
intro 4945
mp 4542 1738 1738
intro 4947
intro 4948
mp 4648 1738 4949
intro 4950
dne 4951
mp 4542 4946 4952
intro 4953
mp 3052 1738 1738
intro 4955
intro 4956
mp 4648 1738 4957
intro 4958
dne 4959
mp 3052 4954 4960
intro 4961
mp 4649 4962 1738
mp 132 1738 4963
intro 4964
gen 4965
mp 4651 4722 4966
intro 4967
dne 4968
intro 4969
mp 4544 1738 4949
intro 4971
dne 4972
mp 4542 4970 4973
intro 4974
mp 4540 1738 1738
intro 4976
intro 4977
mp 4544 1738 4978
intro 4979
dne 4980
mp 4540 4975 4981
intro 4982
mp 4545 4983 1738
mp 117 1738 4984
intro 4985
gen 4986
mp 4547 4647 4987
intro 4988
dne 4989
intro 4990
intro 4991
gen 4992
gen 4993
intro 4994
gen 4995
mp 4429 4513 4996
intro 4997
gen 4998
gen 4999
mp 1681 4361 5000
intro 5001
* 17 259
+ 5003 1
= 5004 5
imp 5005 89
all 5006
imp 5007 89
= 169 5003
imp 5009 89
all 5010
imp 5011 89
* 112 572
= 722 5013
imp 5014 89
all 5015
imp 5016 89
+ 5013 1
= 5018 5
imp 5019 89
all 5020
imp 5021 89
= 722 5
imp 5023 89
all 5024
imp 5025 89
imp 5022 5026
imp 5017 5027
= 619 17
imp 5029 89
all 5030
imp 5031 89
= 619 5
imp 5033 89
all 5034
imp 5035 89
imp 108 5036
imp 5032 5037
all 5038
* 5 127
spec 125 6 1738
spec 5039 5040 5041
spec 5028 1 5042
* 51 17
s 5044
+ 5045 1
= 5046 5003
imp 5047 89
all 5048
imp 5049 89
= 169 5045
imp 5051 89
all 5052
imp 5053 89
* 51 112
s 5055
= 722 5056
imp 5057 89
all 5058
imp 5059 89
+ 5056 1
= 5061 5
imp 5062 89
all 5063
imp 5064 89
imp 5065 5026
imp 5060 5066
spec 5039 226 5041
spec 5067 5040 5068
= 6 226
= 168 1
imp 5071 5026
spec 110 6 1738
spec 5072 226 5073
= 1 5045
= 5045 1
+ 5 51
= 25 42
spec 15 5 1738
spec 5078 51 5079
= 1 3694
= 3694 1
+ 5 0
s 5083
+ 17 0
s 5085
= 5086 193
add0 5
law 5088
refl 5084
law 5090
subst 5087 5083 5 5089 5091
addS 5 0
law 5093
subst 5082 5084 6 5092 5094
refl 5077
law 5096
subst 5081 5077 6 5095 5097
= 5045 193
spec 56 5 1738
refl 226
law 5101
subst 5099 225 5 5100 5102
subst 5076 6 5077 5098 5103
subst 5076 5077 3647 5080 5104
subst 5075 226 3647 5105 5102
subst 5071 5077 3647 5080 5098
subst 5071 3647 226 5106 5107
mp 5070 5074 5108
mp 5054 5069 5109
= 4807 5003
imp 5111 89
all 5112
imp 5113 89
= 5046 4806
imp 5115 89
all 5116
imp 5117 89
* 572 112
= 5061 5119
imp 5120 89
all 5121
imp 5122 89
+ 5119 1
= 5124 5
imp 5125 89
all 5126
imp 5127 89
imp 5128 5065
imp 5123 5129
* 51 127
s 5131
+ 5132 1
= 5133 17
imp 5134 89
all 5135
imp 5136 89
= 5133 5
imp 5138 89
all 5139
imp 5140 89
imp 108 5141
imp 5137 5142
all 5143
spec 125 226 1738
spec 5144 1562 5145
spec 5130 5040 5146
= 25 17
imp 5148 89
all 5149
imp 5150 89
* 572 5
= 5061 5152
imp 5153 89
all 5154
imp 5155 89
imp 121 5156
imp 553 5157
imp 1823 5158
= 5046 2446
imp 5160 89
all 5161
imp 5162 89
imp 108 5163
imp 305 5164
imp 1827 5165
all 5166
= 5046 148
imp 5168 89
all 5169
imp 5170 89
imp 108 5171
imp 305 5172
imp 901 5173
all 5174
all 5175
spec 1652 51 1738
spec 5176 127 5177
spec 5167 5 5178
spec 5159 5 5179
mp 1300 5180 1738
imp 3052 309
imp 1336 309
all 5183
spec 1261 127 1738
= 296 223
imp 5186 89
all 5187
imp 5188 89
imp 3364 309
imp 5189 5190
imp 108 309
imp 305 5192
all 5193
spec 125 51 1738
spec 5194 223 5195
spec 5191 127 5196
spec 102 51 1738
mp 5189 5197 5198
mp 1300 5199 1738
mp 1266 5185 5200
spec 5184 112 5201
spec 5182 5 5202
mp 1235 5203 1738
mp 305 5181 5204
spec 92 5 1738
mp 5151 5205 5206
mp 5118 5147 5207
= 1562 5040
= 4806 1
imp 5210 5128
spec 110 1562 1738
spec 5211 5040 5212
* 259 1
= 5214 4541
spec 66 127 1738
spec 5215 5 5216
mp 5209 5213 5217
mp 5114 5208 5218
mp 5050 5110 5219
mp 5012 5043 5220
* 127 579
s 5222
+ 5223 1
= 5224 4557
imp 5225 89
all 5226
imp 5227 89
+ 4562 5222
= 17 5229
imp 5230 89
all 5231
imp 5232 89
imp 5233 89
imp 5228 5234
imp 5235 89
imp 5236 89
imp 4654 5237
imp 5238 89
imp 5239 89
imp 239 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5245 89
all 5246
imp 5247 89
= 296 572
imp 5249 89
all 5250
imp 5251 89
= 4847 127
imp 5253 89
all 5254
imp 5255 89
* 259 747
s 5257
+ 5258 1
= 5259 4688
imp 5260 89
all 5261
imp 5262 89
+ 4693 5257
= 17 5264
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
imp 5263 5269
imp 5270 89
imp 5271 89
imp 4685 5272
imp 5273 89
imp 5274 89
imp 239 5275
imp 5276 89
imp 5277 89
all 5278
imp 5279 89
imp 5280 89
all 5281
imp 5282 89
imp 4540 5022
imp 5283 5284
imp 5256 5285
imp 5252 5286
+ 846 1
= 5288 259
imp 5289 89
all 5290
imp 5291 89
= 169 2879
imp 5293 89
all 5294
imp 5295 89
imp 5296 1322
all 5297
all 5298
s 2877
* 5300 5
s 5301
= 619 5302
imp 5303 89
all 5304
imp 5305 89
* 1 5302
+ 5307 127
= 17 5308
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5306 5313
imp 5314 89
imp 5315 89
imp 5299 5316
imp 5317 89
imp 5318 89
imp 239 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
imp 5324 89
all 5325
imp 5326 89
imp 4596 108
imp 5327 5328
imp 5292 5329
imp 3549 5330
all 5331
= 3958 112
imp 5333 89
all 5334
imp 5335 89
= 169 2914
imp 5337 89
all 5338
imp 5339 89
imp 5340 1845
all 5341
all 5342
s 3927
* 5344 5
s 5345
= 619 5346
imp 5347 89
all 5348
imp 5349 89
* 1 5346
+ 5351 127
= 17 5352
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
imp 5350 5357
imp 5358 89
imp 5359 89
imp 5343 5360
imp 5361 89
imp 5362 89
imp 239 5363
imp 5364 89
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
all 5369
imp 5370 89
imp 4633 108
imp 5371 5372
imp 5336 5373
imp 2607 5374
all 5375
all 5376
imp 1205 1912
all 5378
all 5379
imp 5380 1224
imp 5381 89
imp 5382 89
imp 239 5383
imp 5384 89
imp 5385 89
all 5386
imp 5387 89
imp 5388 89
all 5389
imp 5390 89
imp 1066 1912
all 5392
all 5393
imp 5394 1101
imp 5395 89
imp 5396 89
imp 239 5397
imp 5398 89
imp 5399 89
all 5400
imp 5401 89
imp 5402 89
all 5403
imp 5404 89
imp 5405 108
imp 5391 5406
imp 132 5407
imp 2626 5408
all 5409
all 5410
all 5411
spec 1274 127 1738
spec 5412 363 5413
spec 5377 17 5414
spec 5332 5040 5415
spec 5287 1 5416
mp 1266 5417 5200
mp 1397 5418 1738
s 4733
+ 5420 1
= 5421 4688
imp 5422 89
all 5423
imp 5424 89
+ 4693 4733
= 17 5426
imp 5427 89
all 5428
imp 5429 89
imp 5430 89
imp 5425 5431
imp 5432 89
imp 5433 89
imp 4685 5434
imp 5435 89
imp 5436 89
imp 239 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 89
all 5443
imp 5444 89
imp 3052 5445
* 112 780
s 5447
+ 5448 1
= 5449 859
imp 5450 89
all 5451
imp 5452 89
+ 864 5447
= 17 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5453 5459
imp 5460 89
imp 5461 89
imp 4608 5462
imp 5463 89
imp 5464 89
imp 239 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
all 5471
imp 5472 89
imp 1336 5473
all 5474
spec 887 127 1738
spec 5475 112 5476
spec 5446 5 5477
mp 1235 5478 1738
mp 5248 5419 5479
mp 1249 5480 1738
mp 5008 5221 5481
intro 5482
intro 5483
intro 5484
intro 5485
gen 5486
gen 5487
gen 5488
gen 5489
gen 5490
mp 1662 5002 5491
intro 5492
* 618 17
+ 5494 1
= 5495 148
imp 5496 89
all 5497
imp 5498 89
= 1642 5494
imp 5500 89
all 5501
imp 5502 89
* 620 112
= 1165 5504
imp 5505 89
all 5506
imp 5507 89
+ 5504 1
= 5509 5
imp 5510 89
all 5511
imp 5512 89
= 1165 5
imp 5514 89
all 5515
imp 5516 89
imp 5513 5517
imp 5508 5518
+ 1469 1
= 5520 17
imp 5521 89
all 5522
imp 5523 89
= 5520 5
imp 5525 89
all 5526
imp 5527 89
imp 108 5528
imp 5524 5529
all 5530
s 148
spec 125 5532 1738
spec 5531 1701 5533
spec 5519 70 5534
+ 146 51
+ 5536 1
= 5537 5494
imp 5538 89
all 5539
imp 5540 89
= 1642 5536
imp 5542 89
all 5543
imp 5544 89
+ 1163 51
= 1165 5546
imp 5547 89
all 5548
imp 5549 89
+ 5546 1
= 5551 5
imp 5552 89
all 5553
imp 5554 89
imp 5555 5517
imp 5550 5556
+ 148 51
spec 5531 5558 5533
spec 5557 1701 5559
= 5532 5558
= 1641 1
imp 5562 5517
spec 110 5532 1738
spec 5563 5558 5564
* 5 112
+ 51 5566
= 1 5536
= 5536 1
+ 5566 51
* 17 127
+ 5571 1
+ 1 5571
= 5572 5573
spec 15 5566 1738
spec 5574 51 5575
+ 1 51
= 5536 5577
* 127 1
* 1 127
= 5579 5580
spec 66 112 1738
spec 5581 5 5582
refl 5558
law 5584
subst 5578 148 5566 5583 5585
subst 5569 5570 5567 5576 5586
subst 5568 5558 5567 5587 5585
s 5566
+ 5571 51
= 1 5590
= 5590 1
+ 5566 0
s 5593
+ 5571 0
s 5595
= 5596 193
add0 5566
law 5598
refl 5594
law 5600
subst 5597 5593 5566 5599 5601
addS 5566 0
law 5603
subst 5592 5594 5589 5602 5604
refl 5570
law 5606
subst 5591 5570 5589 5605 5607
= 1641 193
refl 5532
law 5610
subst 5609 148 5566 5583 5611
subst 5562 5589 5570 5608 5612
subst 5562 5570 5567 5576 5613
subst 5562 5567 5558 5588 5614
mp 5561 5565 5615
mp 5545 5560 5616
+ 146 17
+ 5618 1
= 5619 5494
imp 5620 89
all 5621
imp 5622 89
= 5537 5618
imp 5624 89
all 5625
imp 5626 89
+ 1163 112
= 5551 5628
imp 5629 89
all 5630
imp 5631 89
+ 5628 1
= 5633 5
imp 5634 89
all 5635
imp 5636 89
imp 5637 5555
imp 5632 5638
+ 1468 51
+ 5640 1
= 5641 17
imp 5642 89
all 5643
imp 5644 89
= 5641 5
imp 5646 89
all 5647
imp 5648 89
imp 108 5649
imp 5645 5650
all 5651
+ 148 5
spec 125 5558 1738
spec 5652 5653 5654
spec 5639 1701 5655
= 147 146
imp 5657 89
all 5658
imp 5659 89
+ 1163 1
= 5661 1163
imp 5662 89
all 5663
imp 5664 89
+ 1163 5
= 5551 5666
imp 5667 89
all 5668
imp 5669 89
imp 309 5670
imp 5665 5671
+ 1468 1
= 5673 1468
imp 5674 89
all 5675
imp 5676 89
+ 1468 17
+ 5678 1
+ 1468 5
= 5679 5680
imp 5681 89
all 5682
imp 5683 89
imp 108 5684
imp 5677 5685
all 5686
* 579 259
+ 5688 1
= 5689 112
imp 5690 89
all 5691
imp 5692 89
+ 5688 17
+ 5694 1
= 5695 135
imp 5696 89
all 5697
imp 5698 89
imp 108 5699
imp 5693 5700
all 5701
all 5702
spec 144 148 1738
spec 5703 148 5704
spec 5687 51 5705
spec 5672 5 5706
spec 92 148 1738
mp 5660 5707 5708
mp 305 5709 1738
mp 5627 5656 5710
= 5653 1701
= 5618 1
imp 5713 5637
spec 110 5653 1738
spec 5714 1701 5715
+ 5 5566
= 1 5494
= 5494 1
* 2721 5
+ 51 127
* 5721 17
= 5722 1
+ 225 148
+ 5044 146
= 5725 1
+ 5 148
+ 17 146
= 5728 25
refl 5727
law 5730
subst 5729 148 5566 5583 5731
+ 1 146
= 5725 5733
refl 5724
law 5735
subst 5734 225 5 5100 5736
subst 5726 5727 5717 5732 5737
* 5721 1
+ 55 5579
= 5739 5740
* 3647 1
+ 55 59
= 5742 5743
all 5744
spec 80 51 1738
spec 5745 112 5746
spec 5741 5 5747
subst 5723 5724 5717 5738 5748
* 1 17
= 5494 5750
= 618 1
= 1 2782
= 2782 1
+ 112 0
s 5755
+ 127 0
s 5757
= 5758 193
add0 112
law 5760
refl 5756
law 5762
subst 5759 5755 112 5761 5763
addS 112 0
law 5765
subst 5754 5756 363 5764 5766
refl 2780
law 5768
subst 5753 2780 363 5767 5769
subst 5752 2780 2721 2785 5770
refl 1701
law 5772
subst 5751 363 2721 5771 5773
subst 5719 5720 5717 5749 5774
subst 5718 1701 5717 5775 5773
+ 5566 5
spec 5574 5 5575
= 5618 42
refl 5653
law 5780
subst 5779 148 5566 5583 5781
subst 5713 5777 5717 5778 5782
subst 5713 5717 1701 5776 5783
mp 5712 5716 5784
mp 5623 5711 5785
mp 5541 5617 5786
mp 5503 5535 5787
= 5509 1562
imp 5789 89
all 5790
imp 5791 89
imp 121 5792
imp 5256 5793
* 846 17
+ 5795 1
* 259 5
= 5796 5797
imp 5798 89
all 5799
imp 5800 89
imp 108 5801
imp 5292 5802
all 5803
* 3025 17
+ 5805 1
= 5806 148
imp 5807 89
all 5808
imp 5809 89
imp 108 5810
imp 5336 5811
all 5812
all 5813
spec 157 363 1738
spec 5814 17 5815
spec 5804 5 5816
spec 5794 1 5817
mp 1397 5818 1738
mp 108 5819 1738
mp 5499 5788 5820
intro 5821
intro 5822
intro 5823
gen 5824
gen 5825
gen 5826
gen 5827
mp 1653 5493 5828
intro 5829
imp 219 89
spec 896 1 1738
spec 895 5 5832
= 722 112
imp 5834 89
all 5835
imp 5836 89
spec 181 17 1738
* 127 6
+ 5839 1
= 5840 112
imp 5841 89
all 5842
imp 5843 89
= 722 5839
imp 5845 89
all 5846
imp 5847 89
* 259 168
= 619 5849
imp 5850 89
all 5851
imp 5852 89
+ 5849 1
= 5854 5
imp 5855 89
all 5856
imp 5857 89
imp 5858 5036
imp 5853 5859
= 4847 17
imp 5861 89
all 5862
imp 5863 89
= 4847 5
imp 5865 89
all 5866
imp 5867 89
imp 108 5868
imp 5864 5869
all 5870
* 112 193
spec 125 168 1738
spec 5871 5872 5873
spec 5860 17 5874
+ 2634 1
= 5876 5839
imp 5877 89
all 5878
imp 5879 89
= 722 2634
imp 5881 89
all 5882
imp 5883 89
= 619 3087
imp 5885 89
all 5886
imp 5887 89
+ 3087 1
= 5889 5
imp 5890 89
all 5891
imp 5892 89
imp 5893 5036
imp 5888 5894
spec 5871 1613 5873
spec 5895 5872 5896
= 363 1
imp 5898 5036
spec 110 168 1738
spec 5899 1613 5900
mp 1614 5901 1738
mp 5884 5897 5902
+ 1562 127
+ 5904 1
= 5905 5839
imp 5906 89
all 5907
imp 5908 89
= 5876 5904
imp 5910 89
all 5911
imp 5912 89
+ 4806 259
= 5889 5914
imp 5915 89
all 5916
imp 5917 89
+ 5914 1
= 5919 5
imp 5920 89
all 5921
imp 5922 89
imp 5923 5893
imp 5918 5924
+ 579 572
+ 5926 1
= 5927 17
imp 5928 89
all 5929
imp 5930 89
= 5927 5
imp 5932 89
all 5933
imp 5934 89
imp 108 5935
imp 5931 5936
all 5937
+ 318 112
spec 125 1613 1738
spec 5938 5939 5940
spec 5925 5872 5941
= 128 127
imp 5943 89
all 5944
imp 5945 89
= 1341 4806
imp 5947 89
all 5948
imp 5949 89
+ 4806 5
= 5889 5951
imp 5952 89
all 5953
imp 5954 89
imp 1752 5955
imp 5950 5956
= 1804 5119
imp 5958 89
all 5959
imp 5960 89
+ 579 17
+ 5962 1
+ 5119 5
= 5963 5964
imp 5965 89
all 5966
imp 5967 89
imp 108 5968
imp 5961 5969
all 5970
= 1739 112
imp 5972 89
all 5973
imp 5974 89
+ 747 17
+ 5976 1
= 5977 135
imp 5978 89
all 5979
imp 5980 89
imp 108 5981
imp 5975 5982
all 5983
all 5984
spec 144 127 1738
spec 5985 318 5986
spec 5971 112 5987
spec 5957 112 5988
mp 1631 5989 1738
spec 92 112 1738
mp 5946 5990 5991
mp 5913 5942 5992
= 5939 5872
= 5904 1
imp 5995 5923
spec 110 5939 1738
spec 5996 5872 5997
+ 1113 112
= 1 5839
= 5839 1
* 112 296
* 127 3647
= 6003 1
+ 112 1113
spec 2747 1113 2748
+ 4323 318
* 127 51
+ 6008 1562
= 6009 1
+ 112 318
+ 127 1562
= 6012 128
spec 5581 1 5582
refl 6011
law 6015
subst 6013 318 1113 6014 6016
+ 1 1562
= 6009 6018
spec 53 112 1738
refl 6007
law 6021
subst 6019 4323 112 6020 6022
subst 6010 6011 6005 6017 6023
* 127 296
+ 6008 5579
= 6025 6026
* 259 8
+ 5797 5214
= 6028 6029
all 6030
spec 74 112 1738
spec 6031 51 6032
spec 6027 1 6033
subst 6004 6007 6005 6024 6034
subst 6004 6005 5999 6006 6035
= 5839 5579
= 6 1
spec 15 1 1738
spec 14 51 6039
= 1 5077
= 5077 1
+ 1 0
s 6043
= 5084 193
add0 1
law 6046
refl 6044
law 6048
subst 6045 6043 1 6047 6049
addS 1 0
law 6051
subst 6042 6044 193 6050 6052
refl 5577
law 6054
subst 6041 5577 193 6053 6055
subst 6038 5577 296 6040 6056
refl 5872
law 6058
subst 6037 193 296 6057 6059
subst 6001 6002 5999 6036 6060
subst 6000 5872 5999 6061 6059
= 5904 2746
refl 5939
law 6064
subst 6063 318 1113 6014 6065
subst 5995 5999 5872 6062 6066
mp 5994 5998 6067
mp 5909 5993 6068
mp 5880 5903 6069
mp 5848 5875 6070
all 1618
imp 6072 89
= 5840 146
imp 6074 89
all 6075
imp 6076 89
= 5854 1163
imp 6078 89
all 6079
imp 6080 89
= 5661 5
imp 6082 89
all 6083
imp 6084 89
imp 6085 5858
imp 6081 6086
* 572 363
+ 6088 1
= 6089 17
imp 6090 89
all 6091
imp 6092 89
= 6089 5
imp 6094 89
all 6095
imp 6096 89
imp 108 6097
imp 6093 6098
all 6099
spec 125 5872 1738
spec 6100 148 6101
spec 6087 17 6102
= 5854 5797
imp 6104 89
all 6105
imp 6106 89
imp 186 6107
imp 3301 6108
* 572 17
+ 6110 1
= 6111 5152
imp 6112 89
all 6113
imp 6114 89
imp 108 6115
imp 3305 6116
all 6117
= 1804 112
imp 6119 89
all 6120
imp 6121 89
* 579 17
+ 6123 1
= 6124 148
imp 6125 89
all 6126
imp 6127 89
imp 108 6128
imp 6122 6129
all 6130
all 6131
spec 157 112 1738
spec 6132 112 6133
spec 6118 193 6134
spec 6109 5 6135
mp 5946 6136 5991
mp 219 6137 1738
mp 6077 6103 6138
imp 1813 191
+ 5797 1
= 6141 127
imp 6142 89
imp 1340 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 1266 6148
imp 6149 89
imp 6140 6150
imp 6151 89
all 6143
imp 6153 89
imp 6152 6154
= 1412 259
imp 6156 89
imp 483 6157
imp 6158 89
imp 6159 89
all 6160
imp 6161 89
imp 305 6162
imp 6163 89
imp 1411 6164
imp 6165 89
all 6157
imp 6167 89
imp 6166 6168
all 6169
spec 1611 17 1738
spec 6170 112 6171
spec 6155 5 6172
mp 1627 6173 1738
mp 6073 6139 6174
mp 5844 6071 6175
mp 5837 5838 6176
intro 6177
mp 5831 5833 6178
intro 6179
intro 6180
intro 6181
intro 6182
gen 6183
gen 6184
gen 6185
gen 6186
gen 6187
mp 1640 5830 6188
intro 6189
imp 1523 89
all 6191
= 1 127
imp 1410 6193
= 1531 259
imp 6195 89
all 6196
imp 6197 89
imp 6198 89
imp 219 6199
imp 6200 89
imp 305 6201
imp 6202 89
imp 6194 6203
imp 6204 89
imp 6205 89
all 6206
imp 6207 89
spec 1546 17 1738
spec 6208 5 6209
all 1584
imp 6211 89
spec 1584 1 1738
imp 1615 1290
+ 1552 1
= 6215 259
imp 6216 89
imp 1561 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
imp 424 6222
imp 6223 89
imp 6214 6224
imp 6225 89
imp 1615 6193
+ 5579 5
= 6228 259
imp 6229 89
all 6230
imp 6231 89
imp 6232 89
imp 950 6233
imp 6234 89
imp 424 6235
imp 6236 89
imp 6227 6237
imp 6238 89
imp 6239 1583
imp 6226 6240
imp 1813 1410
= 4807 572
imp 6243 89
imp 1340 6244
imp 6245 89
imp 6246 89
all 6247
imp 6248 89
imp 1266 6249
imp 6250 89
imp 6242 6251
imp 6252 89
= 1 259
imp 1813 6254
+ 5214 5
= 6256 572
imp 6257 89
all 6258
imp 6259 89
imp 6260 89
imp 1561 6261
imp 6262 89
imp 1266 6263
imp 6264 89
imp 6255 6265
imp 6266 89
imp 6267 1564
imp 6253 6268
all 6269
= 1582 579
imp 6271 89
imp 950 6272
imp 6273 89
imp 6274 89
all 6275
imp 6276 89
imp 553 6277
imp 6278 89
imp 1581 6279
imp 6280 89
= 1 572
imp 1290 6282
= 1512 579
imp 6284 89
all 6285
imp 6286 89
imp 6287 89
imp 483 6288
imp 6289 89
imp 553 6290
imp 6291 89
imp 6283 6292
imp 6293 89
= 1412 572
imp 6294 6295
imp 6281 6296
all 6297
all 6298
spec 1605 112 1738
spec 6299 17 6300
spec 6270 5 6301
spec 6241 1 6302
mp 1593 6303 1738
mp 1523 6304 1738
mp 1413 6213 6305
intro 6306
mp 6212 1738 6307
intro 6308
gen 6309
mp 6192 6210 6310
intro 6311
dne 6312
intro 6313
gen 6314
gen 6315
gen 6316
mp 1612 6190 6317
intro 6318
imp 1290 89
imp 6239 1586
imp 6226 6321
imp 424 6322
imp 6267 1567
imp 6253 6324
imp 1266 6325
all 6326
imp 6295 89
imp 483 6328
imp 6329 89
imp 6294 6330
imp 6281 6331
imp 553 6332
all 6333
all 6334
spec 1599 112 1738
spec 6335 17 6336
spec 6327 5 6337
spec 6323 1 6338
= 0 17
imp 6340 89
= 2 112
imp 6342 89
all 6343
imp 6344 89
spec 2706 17 2707
spec 97 17 1738
mp 6345 6346 6347
subst 191 0 17 1738 2712
mp 1290 1738 6349
intro 6350
mp 6341 6348 6351
mp 553 6339 6352
mp 1593 6353 1738
mp 1523 6354 1738
mp 1413 1738 1738
intro 6356
intro 6357
mp 1415 6355 6358
intro 6359
dne 6360
mp 1413 1738 6361
intro 6362
= 505 1
mp 1511 1738 1738
intro 6365
intro 6366
mp 1522 1738 6367
intro 6368
dne 6369
mp 1290 6370 1738
spec 3 1 1738
= 505 13
= 413 1
* 0 5
spec 49 5 1738
= 413 5750
refl 69
law 6378
subst 6377 17 0 1738 6379
subst 6374 6375 0 6376 6380
refl 1412
law 6382
subst 6373 69 0 6381 6383
subst 6364 2 1 6372 6384
subst 6364 1 112 6371 6385
mp 1413 1738 6386
intro 6387
mp 6320 6363 6388
intro 6389
dne 6390
intro 6391
intro 6392
gen 6393
gen 6394
gen 6395
gen 6396
mp 1606 6319 6397
intro 6398
mp 1590 1738 1738
intro 6400
intro 6401
mp 1592 1738 6402
intro 6403
dne 6404
mp 553 6405 1738
= 169 127
imp 6407 89
all 6408
imp 6409 89
= 505 127
imp 6411 89
imp 6410 6412
imp 6413 89
+ 5579 17
= 6415 259
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
imp 6410 6420
imp 6421 89
imp 1551 6417
imp 6423 89
* 259 127
+ 6425 1
= 6426 572
imp 6427 89
imp 1340 6428
imp 6429 89
= 5 17
imp 6431 89
imp 1737 6432
+ 1552 5
= 6434 259
imp 6435 89
imp 571 6436
imp 6437 89
= 722 572
imp 6439 89
all 6440
imp 6441 89
+ 6425 17
= 6443 572
imp 6444 89
imp 6442 6445
imp 6446 89
= 6141 572
imp 6448 89
imp 1340 6449
imp 6450 89
= 127 5
imp 6452 1570
imp 6453 89
imp 6451 6454
imp 6447 6455
= 619 579
imp 6457 89
all 6458
imp 6459 89
* 572 259
+ 6461 112
= 6462 579
imp 6463 89
imp 6460 6464
imp 6465 89
= 7 579
imp 6467 89
all 6468
imp 6469 89
+ 5152 1
= 6471 579
imp 6472 89
imp 6470 6473
imp 6474 89
= 259 5
imp 1737 89
imp 6476 6477
imp 6478 89
imp 6475 6479
imp 6466 6480
all 6481
= 722 747
imp 6483 89
all 6484
imp 6485 89
* 579 572
+ 6487 17
= 6488 747
imp 6489 89
imp 6486 6490
imp 6491 89
= 3554 747
imp 6493 89
imp 3553 6494
imp 6495 89
= 572 5
imp 6497 1570
imp 6498 89
imp 6496 6499
imp 6492 6500
all 6501
all 6502
= 722 780
imp 6504 89
all 6505
imp 6506 89
* 747 112
+ 6508 17
= 6509 780
imp 6510 89
imp 6507 6511
imp 6512 89
+ 3569 1
= 6514 780
imp 6515 89
imp 1863 6516
imp 6517 89
imp 6518 1572
imp 6513 6519
all 6520
all 6521
all 6522
= 1553 1762
imp 6524 89
imp 1551 6525
imp 6526 89
= 1563 1762
imp 6528 89
imp 1561 6529
imp 6530 89
imp 6531 1572
imp 6527 6532
all 6533
all 6534
all 6535
all 6536
spec 1579 259 1738
spec 6537 127 6538
spec 6523 112 6539
spec 6503 5 6540
spec 6482 1 6541
spec 6456 17 6542
mp 6438 6543 1738
mp 6424 6544 1738
mp 6431 1738 1738
intro 6546
intro 6547
mp 6433 6545 6548
intro 6549
dne 6550
subst 6430 5 17 6551 1738
intro 6552
mp 1551 1738 1738
mp 6416 6554 1738
intro 6555
mp 6424 6553 6556
mp 1557 1738 6557
intro 6558
gen 6559
mp 6418 1738 6560
intro 6561
dne 6562
intro 6563
mp 6419 1738 1738
intro 6565
intro 6566
mp 6421 1738 6567
intro 6568
dne 6569
mp 6419 6564 6570
intro 6571
mp 6410 1738 1738
intro 6573
intro 6574
mp 6421 1738 6575
intro 6576
dne 6577
mp 6410 6572 6578
intro 6579
= 5 127
imp 1615 6581
imp 424 6422
imp 6583 89
imp 6582 6584
mp 6583 1738 1738
intro 6586
intro 6587
mp 6585 1738 6588
intro 6589
dne 6590
mp 424 6591 1738
mp 6422 6580 6592
intro 6593
mp 1583 1738 1738
intro 6595
intro 6596
mp 1585 1738 6597
intro 6598
dne 6599
mp 1583 6594 6600
intro 6601
mp 950 1738 1738
intro 6603
intro 6604
mp 1585 1738 6605
intro 6606
dne 6607
mp 950 6602 6608
intro 6609
mp 1586 6610 1738
mp 6414 1738 6611
intro 6612
gen 6613
mp 1588 6406 6614
intro 6615
dne 6616
intro 6617
intro 6618
intro 6619
gen 6620
gen 6621
gen 6622
gen 6623
mp 1600 6399 6624
intro 6625
= 259 193
imp 6627 89
all 6628
spec 402 127 1738
= 296 363
imp 6631 89
all 6632
imp 6633 89
= 296 618
imp 6635 89
all 6636
imp 6637 89
imp 5036 309
imp 6638 6639
spec 5194 168 5195
spec 6640 127 6641
imp 97 300
spec 175 0 1738
spec 6643 17 6644
mp 6345 6645 6347
mp 6634 6642 6646
intro 6554
intro 6648
mp 1556 1738 6649
intro 6650
dne 6651
mp 1551 6647 6652
mp 1266 6630 6653
= 127 17
imp 1568 89
imp 6655 6656
imp 6657 89
= 619 6
imp 6659 89
all 6660
imp 6661 89
* 193 127
+ 6663 112
= 6664 572
imp 6665 89
imp 6662 6666
imp 6667 89
* 193 17
+ 6669 5
= 6670 572
imp 6671 89
imp 173 6672
imp 6673 89
= 113 259
imp 6675 89
all 6676
imp 6677 89
= 8 572
imp 6679 89
all 6680
imp 6681 89
imp 6682 4133
imp 4013 6683
spec 214 127 1738
spec 6684 17 6685
= 722 168
imp 6687 89
all 6688
imp 6689 89
* 6 112
+ 6691 17
= 6692 579
+ 58 127
= 6694 579
imp 6695 428
imp 6693 6696
imp 6690 6697
= 619 363
imp 6699 89
all 6700
imp 6701 89
* 168 5
+ 6703 112
= 6704 747
* 168 1
+ 6706 259
= 6707 747
imp 6708 204
imp 6705 6709
imp 6702 6710
all 6711
= 4847 618
imp 6713 89
all 6714
imp 6715 89
+ 1701 127
= 6717 780
= 644 780
imp 6719 204
imp 6718 6720
imp 6716 6721
all 6722
all 6723
= 626 1762
= 629 1762
imp 6726 204
imp 6725 6727
imp 624 6728
all 6729
all 6730
all 6731
= 626 1306
= 629 1306
imp 6734 204
imp 6733 6735
imp 624 6736
all 6737
all 6738
all 6739
all 6740
spec 638 572 1738
spec 6741 1 6742
spec 6732 5 6743
spec 6724 112 6744
spec 6712 17 6745
spec 6698 127 6746
mp 173 6747 1738
mp 6671 6748 1738
mp 6665 6749 1738
mp 4805 6686 6750
= 4847 168
imp 6752 89
all 6753
imp 6754 89
* 6 259
+ 6756 127
= 6757 579
+ 58 17
= 6759 579
imp 6760 6682
imp 6758 6761
imp 6755 6762
= 5288 363
imp 6764 89
all 6765
imp 6766 89
+ 6703 259
= 6768 747
+ 6706 112
= 6770 747
imp 6771 204
imp 6769 6772
imp 6767 6773
all 6774
= 3958 618
imp 6776 89
all 6777
imp 6778 89
+ 1701 572
= 6780 780
imp 6781 6720
imp 6779 6782
all 6783
all 6784
spec 6732 112 6743
spec 6785 5 6786
spec 6775 127 6787
spec 6763 17 6788
mp 6662 6789 1738
mp 6665 6790 1738
mp 6671 6791 1738
mp 6678 6751 6792
mp 6655 1738 6793
+ 6663 5
= 6664 6795
= 2746 42
imp 6797 6655
+ 1 259
= 6799 13
imp 6800 6476
all 6801
spec 46 112 1738
spec 6802 5 6803
spec 6798 6663 6804
= 6757 1
= 579 1
= 6692 6759
refl 127
law 6809
subst 6254 127 17 6793 6810
refl 6670
law 6812
subst 6808 17 127 6811 6813
= 1 6692
subst 6815 6670 572 1738 6813
subst 6807 6670 6795 6814 6816
subst 6806 572 6795 6817 1738
mp 6796 6805 6818
mp 1568 6794 6819
intro 6820
intro 6821
mp 6671 1738 1738
intro 6823
intro 6824
mp 6673 1738 6825
intro 6826
dne 6827
mp 6671 6822 6828
intro 6829
mp 173 1738 1738
intro 6831
intro 6832
mp 6673 1738 6833
intro 6834
dne 6835
mp 173 6830 6836
intro 6837
+ 1113 17
= 6839 579
imp 6840 89
imp 5026 6841
imp 6842 89
subst 6843 259 193 1738 1738
mp 6674 6838 6844
intro 6845
mp 6665 1738 1738
intro 6847
intro 6848
mp 6667 1738 6849
intro 6850
dne 6851
mp 6665 6846 6852
intro 6853
mp 6662 1738 1738
intro 6855
intro 6856
mp 6667 1738 6857
intro 6858
dne 6859
mp 6662 6854 6860
intro 6861
+ 4541 127
= 6863 579
imp 6864 89
imp 5868 6865
imp 6866 89
subst 6867 259 193 1738 1738
mp 6668 6862 6868
mp 6658 1738 6869
intro 6870
gen 6871
mp 6629 6654 6872
intro 6873
dne 6874
intro 6875
intro 6876
gen 6877
gen 6878
gen 6879
gen 6880
gen 6881
gen 6882
mp 1580 6626 6883
intro 6884
= 1412 127
imp 6886 89
imp 483 6887
imp 6888 89
imp 6889 89
all 6890
imp 6891 89
imp 6892 89
all 6893
imp 6894 89
imp 309 6895
spec 1508 5 1738
spec 6896 1 6897
spec 2706 1 2707
mp 97 6899 4233
subst 191 0 1 1738 2712
mp 191 1738 6901
intro 6902
mp 2704 6900 6903
mp 309 6898 6904
imp 6192 89
imp 6239 89
all 6907
imp 6908 89
spec 6907 1 1738
imp 1586 6239
imp 1567 6267
all 6912
imp 6330 6294
all 6914
all 6915
spec 1527 112 1738
spec 6916 17 6917
spec 6913 5 6918
spec 6911 1 6919
mp 1416 6920 1738
mp 1523 6910 6921
intro 6922
mp 6909 1738 6923
intro 6924
gen 6925
mp 1418 1738 6926
intro 6927
dne 6928
mp 6906 1738 6929
intro 6930
gen 6931
mp 1505 6905 6932
intro 6933
dne 6934
mp 1545 1738 6935
intro 6936
= 5 5
imp 191 6938
+ 59 17
= 6940 17
imp 6941 89
all 6942
imp 6943 89
imp 6944 89
imp 186 6945
imp 6946 89
imp 309 6947
imp 6948 89
imp 6939 6949
imp 6950 89
spec 1543 5 1738
intro 4485
mp 6939 1738 6953
imp 309 2704
spec 189 0 1738
spec 6955 1 6956
mp 309 6957 1738
subst 3538 1 0 1738 3837
mp 2703 6958 6959
intro 6960
dne 6961
intro 6962
mp 6948 6954 6963
intro 6964
mp 6951 6952 6965
intro 6966
mp 1545 1738 6967
intro 6968
mp 192 6937 6969
intro 6970
dne 6971
gen 6972
gen 6973
mp 1547 6885 6974
intro 6975
spec 6955 17 6956
= 296 168
imp 6978 89
all 6979
imp 6980 89
imp 186 309
imp 6981 6982
spec 5194 193 5195
spec 6983 17 6984
spec 6643 1 6644
mp 97 6986 4233
mp 300 6985 6987
mp 483 1738 1738
intro 6989
intro 6990
mp 1415 1738 6991
intro 6992
dne 6993
mp 483 6988 6994
mp 553 6977 6995
subst 1510 17 0 1738 4941
mp 6340 6996 6997
intro 6998
dne 6999
intro 7000
mp 1511 1738 7001
mp 483 1738 6994
spec 1514 5 1738
mp 1415 1738 6358
intro 7005
dne 7006
mp 1413 7004 7007
intro 7008
mp 1516 7003 7009
intro 7010
intro 7011
mp 1520 7002 7012
intro 7013
intro 7014
gen 7015
gen 7016
gen 7017
gen 7018
mp 1528 6976 7019
intro 7020
spec 402 1 1738
mp 309 7022 1738
= 1437 127
imp 7024 89
imp 950 7025
imp 7026 89
imp 7027 89
all 7028
imp 7029 89
imp 7030 89
all 7031
imp 7032 89
imp 6162 89
all 7034
imp 7035 89
subst 1529 5 193 1738 4485
= 7 168
imp 7038 89
all 7039
imp 7040 89
+ 6706 5
= 7042 127
imp 7043 89
all 7044
imp 7045 89
imp 7046 89
imp 7041 7047
imp 7048 89
imp 7049 89
all 7050
spec 380 1 1738
spec 379 17 7052
= 7 618
imp 7054 89
all 7055
imp 7056 89
+ 1701 1
= 7058 259
imp 7059 89
imp 7057 7060
imp 7061 89
imp 7062 89
all 7063
imp 7064 89
imp 7065 89
all 7066
imp 7067 89
= 7 620
imp 7069 89
all 7070
imp 7071 89
+ 625 1
= 7073 572
imp 7074 89
imp 7072 7075
imp 7076 89
imp 7077 89
all 7078
imp 7079 89
imp 7080 89
all 7081
imp 7082 89
spec 7081 1 1738
imp 643 7044
imp 7085 89
spec 7063 5 1738
mp 643 1738 1738
mp 7043 7088 1738
intro 7089
mp 7086 7087 7090
intro 7091
mp 7065 7084 7092
intro 7093
mp 7083 1738 7094
intro 7095
gen 7096
mp 7045 1738 7097
intro 7098
dne 7099
intro 7100
mp 7046 1738 1738
intro 7102
intro 7103
mp 7048 1738 7104
intro 7105
dne 7106
mp 7046 7101 7107
intro 7108
mp 7041 1738 1738
intro 7110
intro 7111
mp 7048 1738 7112
intro 7113
dne 7114
mp 7041 7109 7115
intro 7116
mp 7049 7117 1738
mp 7068 1738 7118
intro 7119
gen 7120
mp 7051 7053 7121
intro 7122
dne 7123
subst 7036 193 5 7037 7124
mp 7033 1738 7125
intro 7126
gen 7127
mp 196 7023 7128
intro 7129
dne 7130
intro 7131
gen 7132
gen 7133
mp 1509 7021 7134
intro 7135
* 747 846
= 169 7137
imp 7138 89
all 7139
imp 7140 89
imp 7141 932
all 7142
all 7143
* 572 618
s 7145
* 7146 5
s 7147
= 722 7148
imp 7149 89
all 7150
imp 7151 89
* 1 7148
+ 7153 112
= 17 7154
imp 7155 89
all 7156
imp 7157 89
imp 7158 89
imp 7152 7159
imp 7160 89
imp 7161 89
imp 7144 7162
imp 7163 89
imp 7164 89
imp 239 7165
imp 7166 89
imp 7167 89
all 7168
imp 7169 89
imp 7170 89
all 7171
imp 7172 89
imp 1062 7173
all 7174
imp 1498 7175
all 7176
= 169 3540
imp 7178 89
all 7179
imp 7180 89
imp 7181 1082
all 7182
all 7183
* 259 0
s 7185
* 7186 5
s 7187
= 722 7188
imp 7189 89
all 7190
imp 7191 89
* 1 7188
+ 7193 112
= 17 7194
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
imp 7192 7199
imp 7200 89
imp 7201 89
imp 7184 7202
imp 7203 89
imp 7204 89
imp 239 7205
imp 7206 89
imp 7207 89
all 7208
imp 7209 89
imp 7210 89
all 7211
imp 7212 89
imp 1034 7213
all 7214
ind 1498
* 747 0
= 169 7217
imp 7218 89
all 7219
imp 7220 89
imp 7221 932
all 7222
all 7223
s 3737
* 7225 5
s 7226
= 722 7227
imp 7228 89
all 7229
imp 7230 89
* 1 7227
+ 7232 112
= 17 7233
imp 7234 89
all 7235
imp 7236 89
imp 7237 89
imp 7231 7238
imp 7239 89
imp 7240 89
imp 7224 7241
imp 7242 89
imp 7243 89
imp 239 7244
imp 7245 89
imp 7246 89
all 7247
imp 7248 89
imp 7249 89
all 7250
imp 7251 89
imp 4457 1035
spec 1037 5 1738
spec 7253 1 7254
mp 1034 7255 1738
subst 3538 1 51 7256 3837
imp 571 932
all 7258
all 7259
imp 7260 1716
imp 7261 89
imp 7262 89
imp 239 7263
imp 7264 89
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
all 7269
imp 7270 89
* 17 0
* 112 0
= 1 7273
mul0 17
law 7275
refl 7272
law 7277
subst 7274 7272 0 7276 7278
spec 294 112 1738
subst 7271 0 7272 7279 7280
subst 7252 51 1 7257 7281
intro 7282
gen 7283
mp 7215 7216 7284
imp 1208 4529
imp 7286 89
imp 7287 89
imp 239 7288
imp 7289 89
imp 7290 89
all 7291
imp 7292 89
imp 7293 89
all 7294
imp 7295 89
= 5 5580
imp 7297 89
imp 7296 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
imp 4423 7303
imp 850 932
all 7305
all 7306
imp 7307 1051
imp 7308 89
imp 7309 89
imp 239 7310
imp 7311 89
imp 7312 89
all 7313
imp 7314 89
imp 7315 89
all 7316
imp 7317 89
imp 1066 1778
all 7319
all 7320
imp 7321 1101
imp 7322 89
imp 7323 89
imp 239 7324
imp 7325 89
imp 7326 89
all 7327
imp 7328 89
imp 7329 89
all 7330
imp 7331 89
= 5 4541
imp 7333 89
imp 7332 7334
imp 7335 89
imp 7336 89
all 7337
imp 7338 89
imp 7318 7339
all 7340
spec 1123 17 1738
spec 7341 5 7342
spec 7304 1 7343
mp 1062 7344 1738
* 780 3025
= 169 7346
imp 7347 89
all 7348
imp 7349 89
imp 7350 1778
all 7351
all 7352
* 579 620
s 7354
* 7355 5
s 7356
= 619 7357
imp 7358 89
all 7359
imp 7360 89
* 1 7357
+ 7362 127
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
imp 239 7374
imp 7375 89
imp 7376 89
all 7377
imp 7378 89
imp 7379 89
all 7380
imp 7381 89
* 1762 2877
= 169 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 1322
all 7388
all 7389
s 7137
* 7391 5
s 7392
= 722 7393
imp 7394 89
all 7395
imp 7396 89
* 1 7393
+ 7398 112
= 17 7399
imp 7400 89
all 7401
imp 7402 89
imp 7403 89
imp 7397 7404
imp 7405 89
imp 7406 89
imp 7390 7407
imp 7408 89
imp 7409 89
imp 239 7410
imp 7411 89
imp 7412 89
all 7413
imp 7414 89
imp 7415 89
all 7416
imp 7417 89
subst 1529 5 1113 1738 4485
imp 571 1322
all 7420
all 7421
= 5224 1702
imp 7423 89
all 7424
imp 7425 89
+ 1707 5222
= 17 7427
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 7426 7432
imp 7433 89
imp 7434 89
imp 7422 7435
imp 7436 89
imp 7437 89
imp 239 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
+ 146 127
* 127 168
+ 1163 259
= 7449 1
+ 5571 127
* 259 363
= 1 7452
= 7452 1
* 127 2719
* 259 2721
= 7456 1
+ 127 5571
= 1285 6799
spec 15 127 1738
spec 7459 5571 7460
+ 6008 146
* 259 51
+ 7463 1163
= 7464 1
+ 127 146
+ 259 1163
= 7467 1285
spec 5215 17 5216
refl 7466
law 7470
subst 7468 146 5571 7469 7471
+ 1 1163
= 7464 7473
spec 53 127 1738
refl 7462
law 7476
subst 7474 6008 127 7475 7477
subst 7465 7466 7458 7472 7478
* 259 296
+ 7463 5214
= 7480 7481
* 572 8
* 572 1
+ 5152 7484
= 7483 7485
all 7486
spec 74 127 1738
spec 7487 51 7488
spec 7482 17 7489
subst 7457 7462 7458 7479 7490
subst 7457 7458 7451 7461 7491
= 7452 5214
= 1 2780
= 2780 1
= 5756 193
add0 17
law 7497
refl 5086
law 7499
subst 7496 5085 17 7498 7500
addS 17 0
law 7502
subst 7495 5086 168 7501 7503
refl 3694
law 7505
subst 7494 3694 168 7504 7506
subst 5898 3694 2719 3697 7507
refl 7448
law 7509
subst 7493 168 2719 7508 7510
subst 7454 7455 7451 7492 7511
subst 7453 7448 7451 7512 7510
= 7449 6799
refl 7447
law 7515
subst 7514 146 5571 7469 7516
subst 7450 7451 7448 7513 7517
= 5288 3027
imp 7519 89
all 7520
imp 7521 89
+ 3032 572
= 17 7523
imp 7524 89
all 7525
imp 7526 89
imp 7527 89
imp 7522 7528
imp 7529 89
imp 7530 89
imp 3024 7531
imp 7532 89
imp 7533 89
imp 239 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
* 1762 747
+ 7543 1762
= 169 7544
imp 7545 89
all 7546
imp 7547 89
imp 7548 1322
all 7549
all 7550
s 1552
+ 7552 1
+ 1460 747
s 7554
* 7555 5
s 7556
= 7553 7557
imp 7558 89
all 7559
imp 7560 89
* 1 7557
+ 7562 1552
= 17 7563
imp 7564 89
all 7565
imp 7566 89
imp 7567 89
imp 7561 7568
imp 7569 89
imp 7570 89
imp 7551 7571
imp 7572 89
imp 7573 89
imp 239 7574
imp 7575 89
imp 7576 89
all 7577
imp 7578 89
imp 7579 89
all 7580
imp 7581 89
imp 3292 7582
* 1306 780
+ 7584 572
= 169 7585
imp 7586 89
all 7587
imp 7588 89
imp 7589 1845
all 7590
all 7591
* 780 579
+ 7593 127
s 7594
* 7595 5
s 7596
= 1165 7597
imp 7598 89
all 7599
imp 7600 89
* 1 7597
+ 7602 1163
= 17 7603
imp 7604 89
all 7605
imp 7606 89
imp 7607 89
imp 7601 7608
imp 7609 89
imp 7610 89
imp 7592 7611
imp 7612 89
imp 7613 89
imp 239 7614
imp 7615 89
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
all 7620
imp 7621 89
imp 1859 7622
all 7623
= 169 7593
imp 7625 89
all 7626
imp 7627 89
imp 7628 1778
all 7629
all 7630
s 5688
* 7632 5
s 7633
= 722 7634
imp 7635 89
all 7636
imp 7637 89
* 1 7634
+ 7639 112
= 17 7640
imp 7641 89
all 7642
imp 7643 89
imp 7644 89
imp 7638 7645
imp 7646 89
imp 7647 89
imp 7631 7648
imp 7649 89
imp 7650 89
imp 239 7651
imp 7652 89
imp 7653 89
all 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
= 169 7543
imp 7660 89
all 7661
imp 7662 89
imp 7663 1322
all 7664
all 7665
s 1460
* 7667 5
s 7668
= 722 7669
imp 7670 89
all 7671
imp 7672 89
* 1 7669
+ 7674 112
= 17 7675
imp 7676 89
all 7677
imp 7678 89
imp 7679 89
imp 7673 7680
imp 7681 89
imp 7682 89
imp 7666 7683
imp 7684 89
imp 7685 89
imp 239 7686
imp 7687 89
imp 7688 89
all 7689
imp 7690 89
imp 7691 89
all 7692
imp 7693 89
* 1829 1762
+ 7695 572
= 169 7696
imp 7697 89
all 7698
imp 7699 89
imp 7700 1912
all 7701
all 7702
+ 7543 127
s 7704
* 7705 5
s 7706
= 1165 7707
imp 7708 89
all 7709
imp 7710 89
* 1 7707
+ 7712 1163
= 17 7713
imp 7714 89
all 7715
imp 7716 89
imp 7717 89
imp 7711 7718
imp 7719 89
imp 7720 89
imp 7703 7721
imp 7722 89
imp 7723 89
imp 239 7724
imp 7725 89
imp 7726 89
all 7727
imp 7728 89
imp 7729 89
all 7730
imp 7731 89
imp 1926 7732
all 7733
all 7734
imp 7694 7735
imp 1159 2011
all 7737
all 7738
imp 7739 1183
imp 7740 89
imp 7741 89
imp 239 7742
imp 7743 89
imp 7744 89
all 7745
imp 7746 89
imp 7747 89
all 7748
imp 7749 89
imp 2025 7750
all 7751
all 7752
imp 1859 7753
all 7754
spec 1200 259 1738
spec 7755 146 7756
spec 7736 1 7757
imp 7296 7694
spec 7759 1 1738
mp 1112 7760 1738
mp 7659 7758 7761
spec 7624 127 7762
spec 7583 112 7763
mp 7542 7764 1738
subst 7446 7447 7448 7518 7765
subst 7418 1113 5 7419 7766
intro 7767
mp 1114 1738 1738
intro 7769
intro 7770
mp 1116 1738 7771
intro 7772
dne 7773
mp 1114 7768 7774
intro 7775
mp 1112 1738 1738
intro 7777
intro 7778
mp 1116 1738 7779
intro 7780
dne 7781
mp 1112 7776 7782
intro 7783
mp 1117 7784 1738
mp 7382 1738 7785
intro 7786
gen 7787
mp 1119 7345 7788
intro 7789
dne 7790
intro 7791
gen 7792
intro 7793
gen 7794
mp 7177 7285 7795
intro 7796
gen 7797
gen 7798
gen 7799
mp 1503 7136 7800
intro 7801
+ 1613 1
+ 148 112
= 7803 7804
imp 7805 89
all 7806
imp 7807 89
+ 535 1
+ 146 5
= 7809 7810
imp 7811 89
all 7812
imp 7813 89
= 1285 146
imp 7815 89
all 7816
imp 7817 89
imp 7814 7818
+ 572 5
+ 7820 1
= 7821 18
imp 7822 89
all 7823
imp 7824 89
imp 7825 2440
all 7826
spec 166 112 1738
spec 7827 70 7828
spec 7819 17 7829
= 169 7804
imp 7831 89
all 7832
imp 7833 89
= 7803 168
imp 7835 89
all 7836
imp 7837 89
= 5876 363
imp 7839 89
all 7840
imp 7841 89
= 5876 5
imp 7843 89
all 7844
imp 7845 89
imp 5026 7846
imp 7842 7847
+ 70 17
= 5889 17
imp 7850 89
all 7851
imp 7852 89
imp 108 5893
imp 7853 7854
all 7855
spec 125 1434 1738
spec 7856 6 7857
spec 7848 7849 7858
= 1434 6
= 1613 1
imp 7861 7846
spec 110 1434 1738
spec 7862 6 7863
= 1 168
refl 6
law 7866
subst 7865 6 1434 1738 7867
mp 7860 7864 7868
mp 7838 7859 7869
* 112 6
+ 7871 1
= 7872 7804
imp 7873 89
all 7874
imp 7875 89
= 169 7871
imp 7877 89
all 7878
imp 7879 89
= 722 7448
imp 7881 89
all 7882
imp 7883 89
+ 7448 1
= 7885 5
imp 7886 89
all 7887
imp 7888 89
imp 7889 5026
imp 7884 7890
* 17 193
spec 5039 7892 5041
spec 7891 7849 7893
imp 1615 191
= 1563 112
imp 7896 89
imp 1561 7897
imp 7898 89
imp 7899 89
all 7900
imp 7901 89
imp 424 7902
imp 7903 89
imp 7895 7904
imp 7905 89
imp 7906 5848
imp 424 7907
imp 305 6892
imp 7909 89
imp 1411 7910
imp 7911 89
= 619 1424
imp 7913 89
all 7914
imp 7915 89
imp 7912 7916
imp 305 7917
all 7918
spec 1432 5 1738
spec 7919 17 7920
spec 7908 1 7921
mp 553 7922 1738
mp 1448 7923 1738
mp 7880 7894 7924
= 7892 7849
= 7871 1
imp 7927 7889
spec 110 7892 1738
spec 7928 7849 7929
+ 5750 17
= 1 7804
= 7804 3671
= 318 1113
spec 66 17 1738
spec 7934 1 7935
refl 7849
law 7937
subst 7933 70 5750 7936 7938
subst 7932 7849 7931 7939 7938
* 17 296
* 112 3647
= 7942 1
+ 17 5750
spec 3672 5750 3673
* 17 51
+ 7946 70
+ 4323 148
= 7948 1
+ 17 70
+ 112 148
= 7951 113
refl 7950
law 7953
subst 7952 70 5750 7936 7954
+ 1 148
= 7948 7956
spec 53 17 1738
refl 7947
law 7959
subst 7957 7946 17 7958 7960
subst 7949 7950 7944 7955 7961
= 6002 6007
* 127 8
+ 1562 5579
= 7964 7965
all 7966
spec 74 17 1738
spec 7967 51 7968
spec 7963 1 7969
subst 7943 7947 7944 7962 7970
subst 7943 7944 7931 7945 7971
= 7871 318
refl 7892
law 7974
subst 7973 193 296 6057 7975
subst 7927 7941 7931 7972 7976
subst 7927 7931 7849 7940 7977
mp 7926 7930 7978
mp 7876 7925 7979
mp 7834 7870 7980
mp 7808 7830 7981
intro 7982
intro 7983
intro 7984
gen 7985
gen 7986
gen 7987
gen 7988
mp 1459 7802 7989
intro 7990
mp 1420 1738 1738
intro 7992
intro 7993
mp 1422 1738 7994
intro 7995
dne 7996
mp 305 7997 1738
* 112 168
= 619 7999
imp 8000 89
all 8001
imp 8002 89
+ 5 413
s 8004
+ 8005 1
= 8006 7999
imp 8007 89
all 8008
imp 8009 89
= 619 8005
imp 8011 89
all 8012
imp 8013 89
+ 17 1552
s 8015
= 4847 8016
imp 8017 89
all 8018
imp 8019 89
+ 8016 1
= 8021 5
imp 8022 89
all 8023
imp 8024 89
imp 8025 5868
imp 8020 8026
= 5288 17
imp 8028 89
all 8029
imp 8030 89
= 5288 5
imp 8032 89
all 8033
imp 8034 89
imp 108 8035
imp 8031 8036
all 8037
+ 1 69
s 8039
spec 125 363 1738
spec 8038 8040 8041
spec 8027 1424 8042
= 363 8040
imp 5752 5868
spec 110 363 1738
spec 8045 8040 8046
= 618 193
* 5 17
+ 1 8049
= 1 8004
= 8004 8
spec 7934 5 7935
refl 8039
law 8054
subst 8052 69 8049 8053 8055
subst 8051 8039 8050 8056 8055
+ 8049 1
* 17 112
+ 8059 1
+ 1 8059
= 8060 8061
spec 15 8049 1738
spec 8062 1 8063
subst 6373 69 8049 8053 6383
subst 6364 8058 8050 8064 8065
subst 6364 8050 8039 8057 8066
= 1 505
subst 8068 1412 112 1738 6383
subst 1757 1412 8039 8067 8069
refl 363
law 8071
subst 8048 112 8039 8070 8072
mp 8044 8047 8073
mp 8014 8043 8074
+ 112 413
+ 8076 1
= 8077 7999
imp 8078 89
all 8079
imp 8080 89
= 8006 8076
imp 8082 89
all 8083
imp 8084 89
+ 127 1552
= 8021 8086
imp 8087 89
all 8088
imp 8089 89
+ 8086 1
= 8091 5
imp 8092 89
all 8093
imp 8094 89
imp 8095 8025
imp 8090 8096
+ 112 6425
s 8098
+ 8099 1
= 8100 17
imp 8101 89
all 8102
imp 8103 89
= 8100 5
imp 8105 89
all 8106
imp 8107 89
imp 108 8108
imp 8104 8109
all 8110
+ 17 69
spec 125 8040 1738
spec 8111 8112 8113
spec 8097 1424 8114
= 1582 413
imp 8116 89
all 8117
imp 8118 89
= 6215 5
imp 8120 89
all 8121
imp 8122 89
= 8021 2792
imp 8124 89
all 8125
imp 8126 89
imp 8123 8127
imp 6410 8128
+ 2620 1
= 8130 535
imp 8131 89
all 8132
imp 8133 89
imp 108 8134
imp 1551 8135
all 8136
spec 1408 1 1738
spec 1407 17 8138
spec 8137 69 8139
spec 8129 69 8140
mp 483 8141 1738
spec 92 69 1738
mp 8119 8142 8143
mp 8085 8115 8144
= 8112 1424
= 8076 1
imp 8147 8095
spec 110 8112 1738
spec 8148 1424 8149
+ 8049 17
= 1 7999
= 7999 1
* 17 3647
* 112 2719
= 8155 1
+ 17 8049
spec 3672 8049 3673
+ 7946 69
+ 4323 413
= 8160 1
= 8076 113
refl 8112
law 8163
subst 8162 69 8049 8053 8164
+ 1 413
= 8160 8166
refl 8159
law 8168
subst 8167 7946 17 7958 8169
subst 8161 8112 8157 8165 8170
spec 7963 5 7969
subst 8156 8159 8157 8171 8172
subst 8156 8157 8151 8158 8173
= 7999 318
refl 1424
law 8176
subst 8175 6 3647 5107 8177
subst 8153 8154 8151 8174 8178
subst 8152 1424 8151 8179 8177
subst 8147 8157 8151 8158 8165
subst 8147 8151 1424 8180 8181
mp 8146 8150 8182
mp 8081 8145 8183
mp 8010 8075 8184
intro 8185
mp 1413 8186 7007
intro 8187
mp 483 8188 6994
intro 8189
mp 1416 8190 1738
mp 8003 1738 8191
intro 8192
gen 8193
mp 1418 7998 8194
intro 8195
dne 8196
intro 8197
intro 8198
gen 8199
gen 8200
gen 8201
mp 1433 7991 8202
intro 8203
+ 618 17
+ 8205 1
= 8206 135
imp 8207 89
all 8208
imp 8209 89
= 1399 8205
imp 8211 89
all 8212
imp 8213 89
+ 259 112
s 8215
+ 8216 1
+ 620 112
= 8217 8218
imp 8219 89
all 8220
imp 8221 89
+ 8218 1
= 8223 5
imp 8224 89
all 8225
imp 8226 89
= 8217 5
imp 8228 89
all 8229
imp 8230 89
imp 8227 8231
imp 8222 8232
+ 1167 1
= 8234 17
imp 8235 89
all 8236
imp 8237 89
= 8234 5
imp 8239 89
all 8240
imp 8241 89
imp 108 8242
imp 8238 8243
all 8244
+ 363 5
s 135
spec 125 8247 1738
spec 8245 8246 8248
spec 8233 25 8249
= 8247 8246
= 1398 1
imp 8252 8231
spec 110 8247 1738
spec 8253 8246 8254
= 1 8205
s 128
= 619 8257
spec 11 112 1738
spec 8258 5 8259
refl 8246
law 8261
subst 8256 8246 8247 8260 8262
mp 8251 8255 8263
mp 8214 8250 8264
= 8223 2792
imp 8266 89
all 8267
imp 8268 89
imp 121 8269
imp 5256 8270
+ 846 17
+ 8272 1
= 8273 535
imp 8274 89
all 8275
imp 8276 89
imp 108 8277
imp 5292 8278
all 8279
+ 3025 17
+ 8281 1
= 8282 135
imp 8283 89
all 8284
imp 8285 89
imp 108 8286
imp 5336 8287
all 8288
all 8289
spec 144 363 1738
spec 8290 17 8291
spec 8280 5 8292
spec 8271 1 8293
mp 1397 8294 1738
mp 108 8295 1738
mp 8210 8265 8296
intro 8297
intro 8298
gen 8299
gen 8300
gen 8301
gen 8302
mp 1409 8204 8303
intro 8304
imp 1295 89
imp 1289 191
= 1804 1067
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 6470 8312
imp 8313 89
imp 8314 89
imp 1859 8315
imp 8316 89
imp 8317 89
imp 916 8318
imp 8319 89
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
all 8324
imp 8325 89
imp 1300 8326
imp 1823 8327
imp 8328 89
imp 8307 8329
imp 8330 89
imp 8331 89
imp 3868 8332
imp 8333 89
imp 8334 8326
imp 1300 8335
imp 1823 8336
imp 3913 3905
imp 905 8338
imp 1827 8339
all 8340
spec 982 127 1738
spec 8341 112 8342
spec 8337 17 8343
mp 1300 8344 1738
imp 1752 89
imp 8346 1561
spec 221 112 1738
spec 8347 51 8348
mp 8306 8349 1738
mp 1304 8345 8350
mp 1368 8351 1738
+ 815 1
= 8353 112
imp 8354 89
all 8355
imp 8356 89
* 17 747
= 1804 8358
imp 8359 89
all 8360
imp 8361 89
+ 8358 1
= 8363 5
imp 8364 89
all 8365
imp 8366 89
imp 8367 1808
imp 8362 8368
= 1739 17
imp 8370 89
all 8371
imp 8372 89
imp 108 1976
imp 8373 8374
all 8375
spec 125 259 1738
spec 8376 4597 8377
spec 8369 17 8378
mp 1345 8379 1738
imp 1205 1322
all 8381
all 8382
= 4847 1210
imp 8384 89
all 8385
imp 8386 89
+ 1215 259
= 17 8388
imp 8389 89
all 8390
imp 8391 89
imp 8392 89
imp 8387 8393
imp 8394 89
imp 8395 89
imp 8383 8396
imp 8397 89
imp 8398 89
imp 239 8399
imp 8400 89
imp 8401 89
all 8402
imp 8403 89
imp 8404 89
all 8405
imp 8406 89
imp 4365 1845
all 8408
all 8409
* 127 1762
s 8411
+ 8412 1
= 8413 4371
imp 8414 89
all 8415
imp 8416 89
+ 4376 8411
= 17 8418
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
imp 8417 8423
imp 8424 89
imp 8425 89
imp 8410 8426
imp 8427 89
imp 8428 89
imp 239 8429
imp 8430 89
imp 8431 89
all 8432
imp 8433 89
imp 8434 89
all 8435
imp 8436 89
imp 3021 1845
all 8438
all 8439
imp 8440 3041
imp 8441 89
imp 8442 89
imp 239 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 8367
imp 8437 8452
imp 1551 8453
imp 2607 8454
= 619 572
imp 8456 89
all 8457
imp 8458 89
imp 4551 1912
all 8460
all 8461
imp 8462 4667
imp 8463 89
imp 8464 89
imp 239 8465
imp 8466 89
imp 8467 89
all 8468
imp 8469 89
imp 8470 89
all 8471
imp 8472 89
imp 3262 1912
all 8474
all 8475
imp 8476 3281
imp 8477 89
imp 8478 89
imp 239 8479
imp 8480 89
imp 8481 89
all 8482
imp 8483 89
imp 8484 89
all 8485
imp 8486 89
imp 8487 108
imp 8473 8488
imp 8459 8489
imp 2626 8490
all 8491
= 4847 112
imp 8493 89
all 8494
imp 8495 89
imp 4682 2011
all 8497
all 8498
= 619 4688
imp 8500 89
all 8501
imp 8502 89
+ 4693 127
= 17 8504
imp 8505 89
all 8506
imp 8507 89
imp 8508 89
imp 8503 8509
imp 8510 89
imp 8511 89
imp 8499 8512
imp 8513 89
imp 8514 89
imp 239 8515
imp 8516 89
imp 8517 89
all 8518
imp 8519 89
imp 8520 89
all 8521
imp 8522 89
imp 1066 2011
all 8524
all 8525
imp 8526 1101
imp 8527 89
imp 8528 89
imp 239 8529
imp 8530 89
imp 8531 89
all 8532
imp 8533 89
imp 8534 89
all 8535
imp 8536 89
imp 8537 108
imp 8523 8538
imp 8496 8539
imp 2656 8540
all 8541
all 8542
imp 1205 2096
all 8544
all 8545
imp 8546 1224
imp 8547 89
imp 8548 89
imp 239 8549
imp 8550 89
imp 8551 89
all 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 4059 1101
imp 8558 89
imp 8559 89
imp 239 8560
imp 8561 89
imp 8562 89
all 8563
imp 8564 89
imp 8565 89
all 8566
imp 8567 89
imp 8568 108
imp 8557 8569
imp 132 8570
imp 3107 8571
all 8572
all 8573
all 8574
spec 1274 572 1738
spec 8575 6 8576
spec 8543 112 8577
spec 8492 4597 8578
spec 8455 17 8579
spec 5191 572 5196
mp 5189 8581 5198
mp 1827 8582 1738
mp 3549 8580 8583
subst 7865 6 127 1738 7867
subst 1756 127 6 8585 1738
mp 6410 8584 8586
* 112 1762
s 8588
+ 8589 1
= 8590 4371
imp 8591 89
all 8592
imp 8593 89
+ 4376 8588
= 17 8595
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
imp 8594 8600
imp 8601 89
imp 8602 89
imp 8410 8603
imp 8604 89
imp 8605 89
imp 239 8606
imp 8607 89
imp 8608 89
all 8609
imp 8610 89
imp 8611 89
all 8612
imp 8613 89
imp 4633 8614
imp 850 1912
all 8616
all 8617
* 112 1306
s 8619
+ 8620 1
= 8621 859
imp 8622 89
all 8623
imp 8624 89
+ 864 8619
= 17 8626
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
imp 8625 8631
imp 8632 89
imp 8633 89
imp 8618 8634
imp 8635 89
imp 8636 89
imp 239 8637
imp 8638 89
imp 8639 89
all 8640
imp 8641 89
imp 8642 89
all 8643
imp 8644 89
imp 1926 8645
all 8646
spec 887 572 1738
spec 8647 5 8648
spec 8615 1 8649
mp 1336 8650 1738
mp 5473 8587 8651
mp 8407 8652 1738
mp 8357 8380 8653
intro 8654
mp 1345 1738 1738
intro 8656
intro 8657
mp 1347 1738 8658
intro 8659
dne 8660
mp 1345 8655 8661
intro 8662
mp 1340 1738 1738
intro 8664
intro 8665
mp 1347 1738 8666
intro 8667
dne 8668
mp 1340 8663 8669
intro 8670
mp 1348 1738 1738
intro 8672
intro 8673
mp 1350 1738 8674
intro 8675
dne 8676
mp 1348 8671 8677
intro 8678
mp 1336 1738 1738
intro 8680
intro 8681
mp 1350 1738 8682
intro 8683
dne 8684
mp 1336 8679 8685
intro 8686
mp 1351 1738 1738
intro 8688
intro 8689
mp 1353 1738 8690
intro 8691
dne 8692
mp 1351 8687 8693
intro 8694
mp 1305 1738 1738
intro 8696
intro 8697
mp 1353 1738 8698
intro 8699
dne 8700
mp 1305 8695 8701
intro 8702
mp 1354 8703 1738
mp 1980 1738 8704
intro 8705
gen 8706
mp 1356 1738 8707
intro 8708
dne 8709
mp 1803 1738 8710
intro 8711
gen 8712
mp 1359 8352 8713
intro 8714
dne 8715
mp 692 1738 8716
intro 8717
imp 309 1752
imp 1289 8719
spec 4747 51 4748
spec 8720 1 8721
mp 1295 8722 1738
imp 7332 309
spec 5184 5 5201
spec 8724 1 8725
mp 946 8726 1738
mp 309 8723 8727
mp 692 1738 8728
intro 8729
mp 8306 8718 8730
intro 8731
dne 8732
intro 8733
intro 8734
intro 8735
intro 8736
gen 8737
gen 8738
gen 8739
gen 8740
gen 8741
mp 1393 8305 8742
intro 8743
imp 797 89
imp 5026 89
imp 8746 344
spec 896 5 1738
spec 8747 17 8748
spec 181 1 1738
imp 1752 186
imp 571 8751
= 722 17
imp 8753 89
all 8754
imp 8755 89
imp 108 5026
imp 8756 8757
all 8758
spec 125 193 1738
spec 8759 112 8760
spec 8752 1 8761
imp 2266 8318
imp 8763 89
imp 8764 89
all 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 1300 8770
imp 1823 8771
imp 8772 89
imp 3839 8773
imp 8774 89
imp 8775 89
imp 3840 8776
imp 8777 89
= 722 127
imp 8779 89
all 8780
imp 8781 89
imp 7332 1561
imp 8782 8783
imp 8778 8784
= 1739 917
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
imp 3553 8790
imp 8791 89
imp 8792 89
imp 1926 8793
imp 8794 89
imp 8795 89
imp 1828 8796
imp 8797 89
imp 8798 89
all 8799
imp 8800 89
imp 8801 89
all 8802
imp 8803 89
imp 1823 8804
imp 1827 8805
imp 8806 89
imp 1814 8807
imp 8808 89
imp 8809 89
imp 1819 8810
imp 8811 89
imp 1336 1340
imp 571 8813
imp 8812 8814
all 8815
imp 1818 1290
= 1864 1763
imp 8818 89
all 8819
imp 8820 89
imp 8821 89
imp 1863 8822
imp 8823 89
imp 8824 89
imp 2025 8825
imp 8826 89
imp 8827 89
imp 1305 8828
imp 8829 89
imp 8830 89
all 8831
imp 8832 89
imp 8833 89
all 8834
imp 8835 89
imp 1827 8836
imp 1748 8837
imp 8838 89
imp 8817 8839
imp 8840 89
imp 8841 89
imp 2726 8842
imp 8843 89
imp 1859 6470
imp 797 8845
imp 8844 8846
all 8847
all 8848
= 1341 1307
imp 8850 89
all 8851
imp 8852 89
imp 8853 89
imp 1340 8854
imp 8855 89
imp 8856 89
imp 2110 8857
imp 8858 89
imp 8859 89
imp 1305 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 1304 8868
imp 1993 8869
imp 8870 89
imp 1296 8871
imp 8872 89
imp 8873 89
imp 2070 8874
imp 8875 89
imp 1926 950
imp 797 8877
imp 8876 8878
all 8879
all 8880
all 8881
spec 1375 127 1738
spec 8882 112 8883
spec 8849 17 8884
spec 8816 5 8885
spec 8785 1 8886
mp 1368 8887 1738
mp 797 8888 1738
mp 946 8889 1738
mp 950 8762 8890
mp 692 8891 1738
mp 180 8750 8892
intro 8893
mp 8745 8749 8894
intro 8895
intro 8896
intro 8897
gen 8898
gen 8899
gen 8900
gen 8901
gen 8902
mp 1384 8744 8903
intro 8904
imp 1289 89
= 722 6
imp 8907 89
all 8908
imp 8909 89
= 619 168
imp 8911 89
all 8912
imp 8913 89
imp 186 5036
imp 8914 8915
spec 5871 193 5873
spec 8916 259 8917
imp 692 6662
spec 175 17 1738
spec 8919 1 8920
= 128 17
imp 8922 89
all 8923
imp 8924 89
imp 8440 7531
imp 8926 89
imp 8927 89
imp 239 8928
imp 8929 89
imp 8930 89
all 8931
imp 8932 89
imp 8933 89
all 8934
imp 8935 89
imp 4633 692
imp 8936 8937
imp 4805 8938
imp 2607 8939
= 1341 127
imp 8941 89
all 8942
imp 8943 89
= 619 3267
imp 8945 89
all 8946
imp 8947 89
+ 3272 127
= 17 8949
imp 8950 89
all 8951
imp 8952 89
imp 8953 89
imp 8948 8954
imp 8955 89
imp 8956 89
imp 8476 8957
imp 8958 89
imp 8959 89
imp 239 8960
imp 8961 89
imp 8962 89
all 8963
imp 8964 89
imp 8965 89
all 8966
imp 8967 89
imp 5380 4529
imp 8969 89
imp 8970 89
imp 239 8971
imp 8972 89
imp 8973 89
all 8974
imp 8975 89
imp 8976 89
all 8977
imp 8978 89
imp 8979 108
imp 8968 8980
imp 8944 8981
imp 2626 8982
all 8983
imp 3923 2011
all 8985
all 8986
imp 8987 4889
imp 8988 89
imp 8989 89
imp 239 8990
imp 8991 89
imp 8992 89
all 8993
imp 8994 89
imp 8995 89
all 8996
imp 8997 89
imp 8998 8538
imp 6122 8999
imp 2656 9000
all 9001
all 9002
spec 8575 112 8576
spec 9003 5 9004
spec 8984 17 9005
spec 8940 1 9006
mp 3549 9007 8583
= 4847 6
imp 9009 89
all 9010
imp 9011 89
imp 9012 1752
spec 332 112 1738
spec 9013 5 9014
subst 5868 127 6 8585 1738
mp 8914 9015 9016
mp 8925 9008 9017
mp 8407 9018 1738
mp 1336 9019 1738
mp 121 8921 9020
mp 8910 8918 9021
mp 1340 9022 1738
intro 9023
mp 1345 9024 8661
intro 9025
mp 1340 9026 8669
intro 9027
mp 1348 9028 8677
intro 9029
mp 1336 9030 8685
intro 9031
mp 1351 9032 8693
intro 9033
mp 1305 9034 8701
intro 9035
mp 1354 9036 1738
mp 6442 1738 9037
intro 9038
gen 9039
mp 1356 1738 9040
intro 9041
dne 9042
mp 571 1738 9043
intro 9044
gen 9045
mp 1359 8352 9046
intro 9047
dne 9048
intro 9049
imp 4013 89
imp 9051 1340
spec 221 127 1738
spec 9052 51 9053
mp 8906 9054 1738
mp 1300 9050 9055
mp 950 1738 9056
intro 9057
= 169 17
imp 9059 89
all 9060
imp 9061 89
spec 181 5 1738
imp 692 5026
imp 8782 9064
spec 5039 17 5041
spec 9065 5 9066
mp 797 9067 1738
imp 8334 191
imp 1289 9069
imp 914 3914
all 9071
spec 1279 127 1738
spec 9072 112 9073
spec 9070 17 9074
mp 1295 9075 1738
mp 1368 9076 1738
subst 1510 17 0 9077 4941
spec 97 5 1738
subst 344 0 17 9078 9079
mp 117 9068 9080
mp 9062 9063 9081
intro 9082
dne 9083
mp 950 1738 9084
intro 9085
mp 8306 9058 9086
intro 9087
dne 9088
mp 950 1738 9089
intro 9090
imp 1812 9069
spec 3916 112 3917
spec 9092 17 9093
mp 1289 9094 1738
mp 1368 9095 1738
subst 1510 17 0 9096 4941
subst 344 0 17 9097 9079
mp 117 9068 9098
mp 9062 9063 9099
intro 9100
dne 9101
mp 950 1738 9102
intro 9103
mp 8906 9091 9104
intro 9105
dne 9106
intro 9107
intro 9108
intro 9109
gen 9110
gen 9111
gen 9112
gen 9113
gen 9114
mp 1376 8905 9115
intro 9116
mp 910 1738 1738
intro 9118
intro 9119
mp 976 1738 9120
intro 9121
dne 9122
mp 909 9123 1738
intro 9124
intro 9125
gen 9126
gen 9127
gen 9128
mp 1284 9117 9129
intro 9130
mp 974 1738 1738
intro 9132
intro 9133
mp 976 1738 9134
intro 9135
dne 9136
mp 915 1738 1738
intro 9138
intro 9139
mp 973 9137 9140
intro 9141
dne 9142
mp 914 9143 1738
intro 9144
intro 9145
gen 9146
gen 9147
gen 9148
mp 1280 9131 9149
intro 9150
= 318 5
imp 9152 89
all 9153
imp 9154 89
imp 192 121
imp 9155 9156
spec 990 5 1738
spec 9157 1 9158
= 1285 127
imp 9160 89
all 9161
imp 9162 89
= 4847 3027
imp 9164 89
all 9165
imp 9166 89
+ 3032 259
= 17 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9167 9173
imp 9174 89
imp 9175 89
imp 3024 9176
imp 9177 89
imp 9178 89
imp 239 9179
imp 9180 89
imp 9181 89
all 9182
imp 9183 89
imp 9184 89
all 9185
imp 9186 89
imp 4540 9155
imp 9187 9188
imp 9163 9189
= 1341 259
imp 9191 89
all 9192
imp 9193 89
imp 3265 8957
imp 9195 89
imp 9196 89
imp 239 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 4596 987
imp 9205 9206
imp 9194 9207
all 9208
imp 3957 4889
imp 9210 89
imp 9211 89
imp 239 9212
imp 9213 89
imp 9214 89
all 9215
imp 9216 89
imp 9217 89
all 9218
imp 9219 89
imp 4633 987
imp 9220 9221
imp 6122 9222
all 9223
all 9224
imp 5405 987
imp 5391 9226
imp 132 9227
all 9228
all 9229
all 9230
spec 1256 127 1738
spec 9231 112 9232
spec 9225 17 9233
spec 9209 5 9234
spec 9190 1 9235
mp 132 9236 1738
mp 1235 9237 1738
mp 1249 9238 1738
mp 987 9159 9239
imp 4540 309
mp 1266 5185 1738
spec 5184 17 9242
spec 9241 1 9243
mp 1249 9244 1738
mp 309 6957 9245
mp 2703 9246 6959
intro 9247
mp 192 9240 9248
intro 9249
intro 9250
intro 9251
intro 9252
gen 9253
gen 9254
gen 9255
gen 9256
gen 9257
mp 1275 9151 9258
intro 9259
imp 1062 309
all 9261
imp 1259 9262
all 9263
imp 1034 309
all 9265
ind 1259
spec 92 51 1738
subst 309 51 1 7257 9268
intro 9269
gen 9270
mp 9266 9267 9271
subst 1529 5 1113 7774 4485
spec 316 1 1738
spec 315 112 9274
imp 7296 309
spec 9276 1 1738
mp 1112 9277 7782
mp 309 9275 9278
mp 424 9279 1738
subst 309 1113 5 9273 9280
mp 305 1738 9281
intro 9282
gen 9283
mp 1119 7345 9284
intro 9285
dne 9286
intro 9287
gen 9288
intro 9289
gen 9290
mp 9264 9272 9291
intro 9292
gen 9293
mp 1262 9260 9294
intro 9295
imp 1859 89
all 9297
imp 9298 89
spec 892 259 1738
spec 9299 1 9300
= 5579 112
imp 9302 89
all 9303
imp 9304 89
= 5214 5
imp 9306 89
all 9307
imp 9308 89
imp 4585 9176
imp 9310 89
imp 9311 89
imp 239 9312
imp 9313 89
imp 9314 89
all 9315
imp 9316 89
imp 9317 89
all 9318
imp 9319 89
s 5119
+ 9321 1
= 9322 3027
imp 9323 89
all 9324
imp 9325 89
+ 3032 5119
= 17 9327
imp 9328 89
all 9329
imp 9330 89
imp 9331 89
imp 9326 9332
imp 9333 89
imp 9334 89
imp 4585 9335
imp 9336 89
imp 9337 89
imp 239 9338
imp 9339 89
imp 9340 89
all 9341
imp 9342 89
imp 9343 89
all 9344
imp 9345 89
s 3243
+ 9347 1
= 9348 3267
imp 9349 89
all 9350
imp 9351 89
+ 3272 3243
= 17 9353
imp 9354 89
all 9355
imp 9356 89
imp 9357 89
imp 9352 9358
imp 9359 89
imp 9360 89
imp 4846 9361
imp 9362 89
imp 9363 89
imp 239 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 9369 89
all 9370
imp 9371 89
imp 4846 3281
imp 9373 89
imp 9374 89
imp 239 9375
imp 9376 89
imp 9377 89
all 9378
imp 9379 89
imp 9380 89
all 9381
imp 9382 89
= 1562 1
imp 9383 9384
imp 9372 9385
imp 4876 4913
imp 9387 89
imp 9388 89
imp 239 9389
imp 9390 89
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
all 9395
imp 9396 89
imp 9397 104
imp 4900 9398
all 9399
imp 8526 1137
imp 9401 89
imp 9402 89
imp 239 9403
imp 9404 89
imp 9405 89
all 9406
imp 9407 89
imp 9408 89
all 9409
imp 9410 89
imp 8537 104
imp 9411 9412
all 9413
all 9414
spec 1153 572 1738
spec 9415 127 9416
spec 9400 318 9417
spec 9386 17 9418
imp 571 1845
all 9420
all 9421
= 9348 1702
imp 9423 89
all 9424
imp 9425 89
+ 1707 3243
= 17 9427
imp 9428 89
all 9429
imp 9430 89
imp 9431 89
imp 9426 9432
imp 9433 89
imp 9434 89
imp 9422 9435
imp 9436 89
imp 9437 89
imp 239 9438
imp 9439 89
imp 9440 89
all 9441
imp 9442 89
imp 9443 89
all 9444
imp 9445 89
+ 1306 579
= 169 9447
imp 9448 89
all 9449
imp 9450 89
imp 9451 1845
all 9452
all 9453
* 579 112
s 9455
+ 9456 1
+ 780 259
s 9458
* 9459 5
s 9460
= 9457 9461
imp 9462 89
all 9463
imp 9464 89
* 1 9461
+ 9466 9455
= 17 9467
imp 9468 89
all 9469
imp 9470 89
imp 9471 89
imp 9465 9472
imp 9473 89
imp 9474 89
imp 9454 9475
imp 9476 89
imp 9477 89
imp 239 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 4633 9486
+ 1829 572
= 169 9488
imp 9489 89
all 9490
imp 9491 89
imp 9492 1912
all 9493
all 9494
s 6508
+ 9496 1
+ 1762 127
s 9498
* 9499 5
s 9500
= 9497 9501
imp 9502 89
all 9503
imp 9504 89
* 1 9501
+ 9506 6508
= 17 9507
imp 9508 89
all 9509
imp 9510 89
imp 9511 89
imp 9505 9512
imp 9513 89
imp 9514 89
imp 9495 9515
imp 9516 89
imp 9517 89
imp 239 9518
imp 9519 89
imp 9520 89
all 9521
imp 9522 89
imp 9523 89
all 9524
imp 9525 89
imp 1926 9526
all 9527
= 5288 3267
imp 9529 89
all 9530
imp 9531 89
+ 3272 572
= 17 9533
imp 9534 89
all 9535
imp 9536 89
imp 9537 89
imp 9532 9538
imp 9539 89
imp 9540 89
imp 3265 9541
imp 9542 89
imp 9543 89
imp 239 9544
imp 9545 89
imp 9546 89
all 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
+ 1896 572
= 169 9553
imp 9554 89
all 9555
imp 9556 89
imp 9557 2011
all 9558
all 9559
+ 1306 127
s 9561
* 9562 5
s 9563
= 1165 9564
imp 9565 89
all 9566
imp 9567 89
* 1 9564
+ 9569 1163
= 17 9570
imp 9571 89
all 9572
imp 9573 89
imp 9574 89
imp 9568 9575
imp 9576 89
imp 9577 89
imp 9560 9578
imp 9579 89
imp 9580 89
imp 239 9581
imp 9582 89
imp 9583 89
all 9584
imp 9585 89
imp 9586 89
all 9587
imp 9588 89
imp 2025 9589
all 9590
all 9591
imp 4924 9592
imp 1159 2096
all 9594
all 9595
imp 9596 1183
imp 9597 89
imp 9598 89
imp 239 9599
imp 9600 89
imp 9601 89
all 9602
imp 9603 89
imp 9604 89
all 9605
imp 9606 89
imp 2110 9607
all 9608
all 9609
imp 1926 9610
all 9611
spec 1200 572 1738
spec 9612 259 9613
spec 9593 112 9614
mp 9552 9615 1738
spec 9528 5 9616
spec 9487 1 9617
mp 1336 9618 1738
subst 9446 535 127 1738 9619
mp 9346 9419 9620
mp 9320 9621 1738
= 318 318
= 5579 1562
imp 9624 89
spec 9625 1 1738
refl 318
law 9627
mp 9623 9626 9628
intro 9629
subst 9309 318 17 9622 9630
mp 9305 1738 9631
intro 9632
gen 9633
mp 1796 9301 9634
intro 9635
dne 9636
mp 322 1738 9637
intro 9638
gen 9639
mp 131 1738 9640
intro 9641
dne 9642
intro 9643
intro 9644
intro 9645
gen 9646
gen 9647
gen 9648
gen 9649
gen 9650
mp 1257 9296 9651
intro 9652
+ 747 846
= 169 9654
imp 9655 89
all 9656
imp 9657 89
imp 9658 932
all 9659
all 9660
+ 572 618
s 9662
* 9663 5
s 9664
= 1165 9665
imp 9666 89
all 9667
imp 9668 89
* 1 9665
+ 9670 1163
= 17 9671
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
imp 9669 9676
imp 9677 89
imp 9678 89
imp 9661 9679
imp 9680 89
imp 9681 89
imp 239 9682
imp 9683 89
imp 9684 89
all 9685
imp 9686 89
imp 9687 89
all 9688
imp 9689 89
imp 7318 9690
all 9691
imp 1196 9692
all 9693
+ 579 0
= 169 9695
imp 9696 89
all 9697
imp 9698 89
imp 9699 1082
all 9700
all 9701
+ 259 0
s 9703
* 9704 5
s 9705
= 7553 9706
imp 9707 89
all 9708
imp 9709 89
* 1 9706
+ 9711 1552
= 17 9712
imp 9713 89
all 9714
imp 9715 89
imp 9716 89
imp 9710 9717
imp 9718 89
imp 9719 89
imp 9702 9720
imp 9721 89
imp 9722 89
imp 239 9723
imp 9724 89
imp 9725 89
all 9726
imp 9727 89
imp 9728 89
all 9729
imp 9730 89
imp 4498 9731
all 9732
ind 1196
+ 747 0
= 169 9735
imp 9736 89
all 9737
imp 9738 89
imp 9739 932
all 9740
all 9741
+ 572 0
s 9743
* 9744 5
s 9745
= 722 9746
imp 9747 89
all 9748
imp 9749 89
* 1 9746
+ 9751 112
= 17 9752
imp 9753 89
all 9754
imp 9755 89
imp 9756 89
imp 9750 9757
imp 9758 89
imp 9759 89
imp 9742 9760
imp 9761 89
imp 9762 89
imp 239 9763
imp 9764 89
imp 9765 89
all 9766
imp 9767 89
imp 9768 89
all 9769
imp 9770 89
= 1 69
= 70 17
spec 4480 1 4481
mp 4498 9774 1738
subst 3538 1 51 9775 3837
spec 53 5 1738
subst 9773 51 1 9776 9777
refl 59
law 9779
subst 9772 59 5 9778 9780
= 4847 1702
imp 9782 89
all 9783
imp 9784 89
+ 1707 259
= 17 9786
imp 9787 89
all 9788
imp 9789 89
imp 9790 89
imp 9785 9791
imp 9792 89
imp 9793 89
imp 7260 9794
imp 9795 89
imp 9796 89
imp 239 9797
imp 9798 89
imp 9799 89
all 9800
imp 9801 89
imp 9802 89
all 9803
imp 9804 89
= 1 5755
refl 5085
law 9807
subst 9806 5085 17 7498 9808
subst 9805 17 5085 9809 1738
subst 9771 5 59 9781 9810
intro 9811
gen 9812
mp 9733 9734 9813
imp 4365 1778
all 9815
all 9816
imp 9817 4412
imp 9818 89
imp 9819 89
imp 239 9820
imp 9821 89
imp 9822 89
all 9823
imp 9824 89
imp 9825 89
all 9826
imp 9827 89
imp 8383 4529
imp 9829 89
imp 9830 89
imp 239 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 9839 4599
imp 9840 89
imp 9841 89
all 9842
imp 9843 89
imp 9828 9844
spec 4643 5 4644
spec 9845 1 9846
mp 7318 9847 1738
+ 780 3025
= 169 9849
imp 9850 89
all 9851
imp 9852 89
imp 9853 1778
all 9854
all 9855
+ 579 620
s 9857
* 9858 5
s 9859
= 5520 9860
imp 9861 89
all 9862
imp 9863 89
* 1 9860
+ 9865 1468
= 17 9866
imp 9867 89
all 9868
imp 9869 89
imp 9870 89
imp 9864 9871
imp 9872 89
imp 9873 89
imp 9856 9874
imp 9875 89
imp 9876 89
imp 239 9877
imp 9878 89
imp 9879 89
all 9880
imp 9881 89
imp 9882 89
all 9883
imp 9884 89
+ 1762 2877
= 169 9886
imp 9887 89
all 9888
imp 9889 89
imp 9890 1322
all 9891
all 9892
s 9654
* 9894 5
s 9895
= 722 9896
imp 9897 89
all 9898
imp 9899 89
* 1 9896
+ 9901 112
= 17 9902
imp 9903 89
all 9904
imp 9905 89
imp 9906 89
imp 9900 9907
imp 9908 89
imp 9909 89
imp 9893 9910
imp 9911 89
imp 9912 89
imp 239 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
* 318 259
* 1562 572
= 9923 1
* 112 4541
* 127 992
= 9926 5579
subst 1529 5 4541 1738 4485
refl 9925
law 9929
subst 9927 4541 5 9928 9930
* 1 854
= 1 9926
= 9926 1
* 1113 259
* 5040 1
* 5 5579
= 9936 9937
spec 86 1 1738
spec 85 112 9939
spec 9938 259 9940
= 9923 4597
refl 9922
law 9943
subst 9942 318 1113 6014 9944
= 1 9923
* 1562 1
* 127 59
= 9947 9948
* 5797 1
* 259 59
= 9950 9951
all 9952
spec 86 112 1738
spec 9953 1 9954
spec 9949 259 9955
subst 9946 9922 9925 9956 9944
subst 9934 9922 9935 9945 9957
subst 9934 9935 9932 9941 9958
subst 9933 9925 9932 9959 9930
subst 9924 9935 9932 9941 9945
subst 9924 9932 9925 9960 9961
subst 9924 9925 148 9931 9962
* 3243 780
s 9964
+ 9965 1
= 9966 1702
imp 9967 89
all 9968
imp 9969 89
+ 1707 9964
= 17 9971
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
imp 9970 9976
imp 9977 89
imp 9978 89
imp 7422 9979
imp 9980 89
imp 9981 89
imp 239 9982
imp 9983 89
imp 9984 89
all 9985
imp 9986 89
imp 9987 89
all 9988
imp 9989 89
+ 127 168
= 8216 1
+ 17 127
+ 51 9993
+ 259 363
= 1 9995
= 9995 1
+ 127 2719
+ 259 2721
= 9999 1
+ 51 133
+ 51 8215
= 10002 296
spec 7459 17 7460
refl 10001
law 10005
subst 10003 133 9993 10004 10006
+ 259 296
+ 51 1285
= 10008 10009
+ 572 8
+ 5 1341
= 10011 10012
all 10013
spec 34 127 1738
spec 10014 51 10015
spec 10010 17 10016
subst 10000 10001 9994 10007 10017
= 9995 1285
refl 9991
law 10020
subst 10019 168 2719 7508 10021
subst 9997 9998 9994 10018 10022
subst 9996 9991 9994 10023 10021
+ 9993 51
+ 112 259
+ 10026 51
= 10027 1
+ 17 5721
spec 2772 127 2778
+ 17 2782
+ 259 51
+ 112 10032
= 10033 113
spec 7459 51 7460
refl 10031
law 10036
subst 10034 2782 5721 10035 10037
+ 10026 1
+ 112 1285
= 10039 10040
spec 2795 127 2796
spec 10041 51 10042
subst 10028 10031 10029 10038 10043
subst 10028 10029 9994 10030 10044
s 9993
= 1 10027
+ 9993 0
s 10048
+ 10026 0
s 10050
= 10051 193
add0 9993
law 10053
refl 10049
law 10055
subst 10052 10048 9993 10054 10056
addS 9993 0
law 10058
subst 10028 10049 10046 10057 10059
refl 10025
law 10061
subst 10047 10025 10046 10060 10062
= 8216 193
refl 1398
law 10065
subst 10064 133 9993 10004 10066
subst 9992 10046 10025 10063 10067
subst 9992 10025 9994 10045 10068
subst 9992 9994 9991 10024 10069
+ 780 579
= 169 10071
imp 10072 89
all 10073
imp 10074 89
imp 10075 1778
all 10076
all 10077
+ 579 259
s 10079
* 10080 5
s 10081
= 9322 10082
imp 10083 89
all 10084
imp 10085 89
* 1 10082
+ 10087 5119
= 17 10088
imp 10089 89
all 10090
imp 10091 89
imp 10092 89
imp 10086 10093
imp 10094 89
imp 10095 89
imp 10078 10096
imp 10097 89
imp 10098 89
imp 239 10099
imp 10100 89
imp 10101 89
all 10102
imp 10103 89
imp 10104 89
all 10105
imp 10106 89
+ 1762 747
= 169 10108
imp 10109 89
all 10110
imp 10111 89
imp 10112 1322
all 10113
all 10114
s 1155
* 10116 5
s 10117
= 722 10118
imp 10119 89
all 10120
imp 10121 89
* 1 10118
+ 10123 112
= 17 10124
imp 10125 89
all 10126
imp 10127 89
imp 10128 89
imp 10122 10129
imp 10130 89
imp 10131 89
imp 10115 10132
imp 10133 89
imp 10134 89
imp 239 10135
imp 10136 89
imp 10137 89
all 10138
imp 10139 89
imp 10140 89
all 10141
imp 10142 89
s 10108
= 169 10144
imp 10145 89
all 10146
imp 10147 89
imp 10148 1322
all 10149
all 10150
s 10116
* 10152 5
s 10153
= 5449 10154
imp 10155 89
all 10156
imp 10157 89
* 1 10154
+ 10159 5447
= 17 10160
imp 10161 89
all 10162
imp 10163 89
imp 10164 89
imp 10158 10165
imp 10166 89
imp 10167 89
imp 10151 10168
imp 10169 89
imp 10170 89
imp 239 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10143 10179
imp 850 1845
all 10181
all 10182
= 8590 859
imp 10184 89
all 10185
imp 10186 89
+ 864 8588
= 17 10188
imp 10189 89
all 10190
imp 10191 89
imp 10192 89
imp 10187 10193
imp 10194 89
imp 10195 89
imp 10183 10196
imp 10197 89
imp 10198 89
imp 239 10199
imp 10200 89
imp 10201 89
all 10202
imp 10203 89
imp 10204 89
all 10205
imp 10206 89
imp 1859 10207
all 10208
spec 887 259 1738
spec 10209 133 10210
spec 10180 318 10211
= 9457 10118
imp 10213 89
all 10214
imp 10215 89
+ 10123 9455
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 89
imp 10115 10225
imp 10226 89
imp 10227 89
imp 239 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 9839 10236
spec 10237 1 1738
mp 7332 10238 1738
mp 10107 10212 10239
subst 9990 1398 9991 10070 10240
subst 9921 9922 148 9963 10241
intro 10242
mp 7333 1738 1738
intro 10244
intro 10245
mp 7335 1738 10246
intro 10247
dne 10248
mp 7333 10243 10249
intro 10250
mp 7332 1738 1738
intro 10252
intro 10253
mp 7335 1738 10254
intro 10255
dne 10256
mp 7332 10251 10257
intro 10258
mp 7336 10259 1738
mp 9885 1738 10260
intro 10261
gen 10262
mp 7338 9848 10263
intro 10264
dne 10265
intro 10266
gen 10267
intro 10268
gen 10269
mp 9694 9814 10270
intro 10271
gen 10272
gen 10273
gen 10274
mp 1201 9653 10275
intro 10276
imp 4399 4385
imp 10278 89
imp 10279 89
imp 239 10280
imp 10281 89
imp 10282 89
all 10283
imp 10284 89
imp 10285 89
all 10286
imp 10287 89
imp 4423 104
imp 10288 10289
all 10290
all 10291
imp 1152 10292
all 10293
imp 4446 3384
imp 10295 89
imp 10296 89
imp 239 10297
imp 10298 89
imp 10299 89
all 10300
imp 10301 89
imp 10302 89
all 10303
imp 10304 89
imp 4457 104
imp 10305 10306
all 10307
all 10308
ind 1152
spec 4499 5 4500
mp 10305 10311 1738
subst 1569 51 1 4503 10312
intro 10313
intro 10314
gen 10315
gen 10316
mp 10309 10310 10317
= 17 5580
imp 10319 89
imp 7296 10320
imp 10321 89
imp 10322 89
all 10323
imp 4654 4571
imp 10325 89
imp 10326 89
imp 239 10327
imp 10328 89
imp 10329 89
all 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 3052 7334
imp 10336 89
imp 10337 89
all 10338
imp 10339 89
imp 10335 10340
imp 850 1778
all 10342
all 10343
imp 10344 1051
imp 10345 89
imp 10346 89
imp 239 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
imp 1972 4599
imp 10356 89
imp 10357 89
all 10358
imp 10359 89
imp 10355 10360
all 10361
spec 1123 112 1738
spec 10362 17 10363
spec 10341 5 10364
mp 10288 10365 1738
= 112 17
* 17 572
= 10368 1
subst 1510 17 4541 4952 4941
= 10368 4597
imp 3024 4832
imp 10372 89
imp 10373 89
imp 239 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 10379 89
all 10380
imp 10381 89
imp 3265 4860
imp 10383 89
imp 10384 89
imp 239 10385
imp 10386 89
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
all 10391
imp 10392 89
imp 3292 1569
imp 10393 10394
imp 4924 104
imp 9220 10396
all 10397
spec 10398 5 1738
spec 10395 1 10399
= 112 260
imp 10401 89
imp 10382 10402
mp 10382 1738 1738
intro 10404
intro 10405
mp 10403 1738 10406
intro 10407
dne 10408
mp 10382 10400 10409
mp 3052 10410 4960
refl 260
law 10412
subst 10371 5 1 10411 10413
subst 10369 4541 17 10370 10414
mp 10401 1738 1738
intro 10416
intro 10417
mp 10403 1738 10418
intro 10419
dne 10420
subst 1757 260 17 10415 10421
mp 10367 1738 10422
intro 10423
gen 10424
mp 4651 4722 10425
intro 10426
dne 10427
mp 37 1738 10428
intro 10429
gen 10430
mp 10324 10366 10431
intro 10432
dne 10433
intro 10434
intro 10435
gen 10436
gen 10437
intro 10438
gen 10439
mp 10294 10318 10440
gen 10441
mp 1154 10277 10442
intro 10443
imp 10324 89
= 112 4541
imp 10446 89
imp 3052 10447
imp 10448 89
imp 10449 89
all 10450
imp 10451 89
* 620 17
s 10453
= 7 10454
imp 10455 89
all 10456
imp 10457 89
* 1 10454
+ 10459 5
= 112 10460
imp 10461 89
all 10462
imp 10463 89
imp 10464 89
imp 10458 10465
imp 10466 89
imp 10467 89
all 10468
= 259 251
imp 10470 89
all 10471
imp 10472 89
imp 10473 89
imp 249 10474
imp 10475 89
imp 10476 89
all 10477
imp 10478 89
all 10479
spec 400 5 1738
spec 10480 1 10481
spec 398 112 10482
= 127 4597
imp 10484 89
imp 3292 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
spec 10488 1 1738
= 127 232
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
imp 230 10496
imp 10497 89
= 572 251
imp 10499 89
all 10500
imp 10501 89
imp 10502 89
imp 249 10503
imp 10504 89
= 572 924
imp 10506 89
all 10507
imp 10508 89
imp 10509 89
imp 923 10510
imp 10511 89
imp 10505 10512
imp 1205 10513
all 10514
all 10515
= 169 1210
imp 10517 89
all 10518
imp 10519 89
+ 1215 17
= 127 10521
imp 10522 89
all 10523
imp 10524 89
imp 10525 89
imp 10520 10526
imp 10527 89
imp 10528 89
imp 10516 10529
imp 10530 89
imp 10531 89
imp 10498 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
spec 3050 17 1738
= 224 5045
imp 10539 89
all 10540
imp 10541 89
* 1 5045
+ 10543 51
= 112 10544
imp 10545 89
all 10546
imp 10547 89
imp 10548 89
imp 10542 10549
imp 10550 89
* 263 127
s 10552
= 1069 10553
imp 10554 89
all 10555
imp 10556 89
* 1 10553
+ 10558 1067
= 259 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10557 10564
imp 10565 89
imp 804 10566
imp 1066 10567
all 10568
all 10569
imp 10570 10468
imp 10571 89
imp 10572 89
imp 10551 10573
imp 10574 89
spec 10535 5 1738
mp 10551 1738 1738
= 722 2877
imp 10578 89
all 10579
imp 10580 89
= 7 444
imp 10582 89
all 10583
imp 10584 89
* 1 444
+ 10586 5
= 572 10587
imp 10588 89
all 10589
imp 10590 89
imp 10591 89
imp 10585 10592
imp 10593 89
* 4246 259
s 10595
= 919 10596
imp 10597 89
all 10598
imp 10599 89
* 1 10596
+ 10601 917
= 572 10602
imp 10603 89
all 10604
imp 10605 89
imp 10606 89
imp 10600 10607
imp 10608 89
imp 10594 10609
imp 10581 10610
* 263 572
s 10612
= 1765 10613
imp 10614 89
all 10615
imp 10616 89
* 1 10613
+ 10618 1763
= 579 10619
imp 10620 89
all 10621
imp 10622 89
imp 10623 89
imp 10617 10624
imp 10625 89
imp 588 10626
imp 4682 10627
all 10628
spec 10629 5 1738
spec 10611 1 10630
= 1804 3025
imp 10632 89
all 10633
imp 10634 89
imp 1976 5026
imp 6486 10636
spec 5039 572 5041
spec 10637 846 10638
mp 1066 10639 1738
spec 102 572 1738
mp 10635 10640 10641
mp 4365 10631 10642
mp 804 10643 1738
intro 10644
intro 10645
gen 10646
gen 10647
mp 10570 1738 10648
mp 10467 10649 1738
intro 10650
mp 10572 10577 10651
intro 10652
mp 10575 10576 10653
intro 10654
mp 10537 10538 10655
intro 10656
mp 3052 1738 10657
* 4369 17
s 10659
= 994 10660
imp 10661 89
all 10662
imp 10663 89
* 1 10660
+ 10665 992
= 112 10666
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 10664 10671
imp 10672 89
= 619 10660
imp 10674 89
all 10675
imp 10676 89
+ 10665 127
= 112 10678
imp 10679 89
all 10680
imp 10681 89
imp 10682 89
imp 10677 10683
imp 10684 89
* 4555 112
s 10686
= 4847 10687
imp 10688 89
all 10689
imp 10690 89
* 1 10687
+ 10692 259
= 127 10693
imp 10694 89
all 10695
imp 10696 89
imp 10697 89
imp 10691 10698
imp 10699 89
= 7 10687
imp 10701 89
all 10702
imp 10703 89
+ 10692 5
= 127 10705
imp 10706 89
all 10707
imp 10708 89
imp 10709 89
imp 10704 10710
imp 10711 89
imp 10712 1757
imp 10700 10713
* 4686 127
s 10715
= 169 10716
imp 10717 89
all 10718
imp 10719 89
* 1 10716
+ 10721 17
= 259 10722
imp 10723 89
all 10724
imp 10725 89
imp 10726 89
imp 10720 10727
imp 10728 89
= 7 10716
imp 10730 89
all 10731
imp 10732 89
+ 10721 5
= 259 10734
imp 10735 89
all 10736
imp 10737 89
imp 10738 89
imp 10733 10739
imp 10740 89
imp 10741 104
imp 10729 10742
all 10743
= 169 444
imp 10745 89
all 10746
imp 10747 89
+ 10586 17
= 572 10749
imp 10750 89
all 10751
imp 10752 89
imp 10753 89
imp 10748 10754
imp 10755 89
imp 10594 104
imp 10756 10757
all 10758
all 10759
= 579 522
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
imp 520 10765
imp 10766 89
= 579 674
imp 10768 89
all 10769
imp 10770 89
imp 10771 89
imp 673 10772
imp 10773 89
imp 10774 104
imp 10767 10775
all 10776
all 10777
all 10778
spec 687 17 1738
spec 10779 5 10780
spec 10760 618 10781
spec 10744 112 10782
spec 10714 4541 10783
mp 10685 10784 1738
= 4847 620
imp 10786 89
all 10787
imp 10788 89
= 5288 846
imp 10790 89
all 10791
imp 10792 89
* 846 112
s 10794
= 7 10795
imp 10796 89
all 10797
imp 10798 89
* 1 10795
+ 10800 5
= 127 10801
imp 10802 89
all 10803
imp 10804 89
imp 10805 89
imp 10799 10806
imp 10807 89
= 817 10687
imp 10809 89
all 10810
imp 10811 89
+ 10692 815
= 127 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
imp 10812 10818
imp 10819 89
imp 10808 10820
imp 10793 10821
imp 4365 10567
all 10823
spec 10824 127 1738
spec 10822 1 10825
spec 92 618 1738
mp 10789 10826 10827
mp 10467 10828 1738
mp 10673 10785 10829
mp 10446 10658 10830
intro 10831
mp 10449 10491 10832
intro 10833
mp 10490 1738 10834
intro 10835
gen 10836
mp 10469 10483 10837
intro 10838
dne 10839
intro 10840
mp 1050 1738 1738
intro 10842
intro 10843
mp 1052 1738 10844
intro 10845
dne 10846
mp 1050 10841 10847
intro 10848
mp 853 1738 1738
intro 10850
intro 10851
mp 1052 1738 10852
intro 10853
dne 10854
mp 853 10849 10855
intro 10856
mp 1053 1738 1738
intro 10858
intro 10859
mp 1055 1738 10860
intro 10861
dne 10862
mp 1053 10857 10863
intro 10864
mp 239 1738 1738
intro 10866
intro 10867
mp 1055 1738 10868
intro 10869
dne 10870
mp 239 10865 10871
intro 10872
mp 1056 10873 1738
mp 10452 1738 10874
intro 10875
gen 10876
mp 1058 1738 10877
intro 10878
dne 10879
mp 10445 1738 10880
intro 10881
gen 10882
mp 1061 1738 10883
intro 10884
dne 10885
intro 10886
gen 10887
gen 10888
gen 10889
mp 1124 10444 10890
intro 10891
= 5 51
= 17 51
= 619 5045
imp 10895 89
all 10896
imp 10897 89
+ 10543 127
= 112 10899
imp 10900 89
all 10901
imp 10902 89
imp 10903 89
imp 10898 10904
imp 10905 89
= 7 5045
imp 10907 89
all 10908
imp 10909 89
+ 10543 5
= 112 10911
imp 10912 89
all 10913
imp 10914 89
imp 10915 89
imp 10910 10916
imp 10917 89
imp 10918 1737
imp 10906 10919
= 169 5056
imp 10921 89
all 10922
imp 10923 89
* 1 5056
+ 10925 17
= 127 10926
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
imp 10924 10931
imp 10932 89
= 7 5056
imp 10934 89
all 10935
imp 10936 89
+ 10925 5
= 127 10938
imp 10939 89
all 10940
imp 10941 89
imp 10942 89
imp 10937 10943
imp 10944 89
imp 10945 104
imp 10933 10946
all 10947
= 572 522
imp 10949 89
all 10950
imp 10951 89
imp 10952 89
imp 520 10953
imp 10954 89
= 572 674
imp 10956 89
all 10957
imp 10958 89
imp 10959 89
imp 673 10960
imp 10961 89
imp 10962 104
imp 10955 10963
all 10964
all 10965
all 10966
spec 687 5 1738
spec 10967 1 10968
spec 685 0 10969
spec 10948 17 10970
spec 10920 51 10971
mp 1022 10972 1738
mp 239 10973 1738
intro 10974
mp 1022 1738 1738
intro 10976
intro 10977
mp 1024 1738 10978
intro 10979
dne 10980
mp 1022 10975 10981
intro 10982
mp 1010 1738 1738
intro 10984
intro 10985
mp 1024 1738 10986
intro 10987
dne 10988
mp 1010 10983 10989
intro 10990
mp 1025 1738 1738
intro 10992
intro 10993
mp 1027 1738 10994
intro 10995
dne 10996
mp 1025 10991 10997
intro 10998
mp 1027 1738 10868
intro 11000
dne 11001
mp 239 10999 11002
intro 11003
mp 1028 11004 1738
mp 10894 1738 11005
intro 11006
gen 11007
mp 1030 1738 11008
intro 11009
dne 11010
mp 10893 1738 11011
intro 11012
gen 11013
mp 1033 1738 11014
intro 11015
dne 11016
intro 11017
gen 11018
gen 11019
mp 1038 10892 11020
intro 11021
all 1439
imp 11023 89
= 113 148
imp 11025 89
all 11026
imp 11027 89
= 128 146
imp 11029 89
all 11030
imp 11031 89
= 147 5
imp 11033 89
all 11034
imp 11035 89
imp 11036 692
imp 11032 11037
imp 108 1752
imp 1803 11039
all 11040
spec 125 17 1738
spec 11041 70 11042
spec 11038 5 11043
= 128 1562
imp 11045 89
all 11046
imp 11047 89
imp 309 11048
spec 339 17 1738
spec 11049 1 11050
mp 309 11051 6904
mp 11028 11044 11052
= 148 1
imp 11054 11036
spec 110 70 1738
spec 11055 5 11056
mp 984 11057 1738
mp 11024 11053 11058
intro 11059
= 148 318
refl 70
law 11062
subst 11061 1 0 1738 11063
subst 11054 7272 0 7276 11064
= 1 148
subst 11066 70 5 1738 11063
subst 1569 70 0 11065 11067
mp 1410 1738 11068
intro 11069
mp 192 11060 11070
mp 117 1738 11071
intro 11072
gen 11073
mp 986 1738 11074
intro 11075
dne 11076
intro 11077
intro 11078
gen 11079
gen 11080
mp 991 11022 11081
intro 11082
mp 971 1738 1738
intro 11084
intro 11085
mp 973 9137 11086
intro 11087
dne 11088
mp 901 11089 1738
mp 905 11090 1738
intro 11091
intro 11092
intro 11093
gen 11094
gen 11095
gen 11096
mp 983 11083 11097
intro 11098
imp 204 89
spec 221 1 1738
spec 220 5 11101
mp 11100 11102 1738
mp 186 1738 11103
intro 11104
dne 11105
intro 11106
gen 11107
gen 11108
mp 897 11099 11109
intro 11110
imp 1062 89
all 11112
imp 11113 89
imp 891 11114
all 11115
imp 1034 89
all 11117
imp 11118 89
ind 891
spec 11117 51 1738
spec 294 1 1738
mp 294 11121 11122
intro 11123
mp 11119 11120 11124
imp 4423 89
all 11126
imp 11127 89
spec 11126 5750 1738
s 5013
+ 11130 1
= 11131 4371
imp 11132 89
all 11133
imp 11134 89
+ 4376 5013
= 17 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11135 11141
imp 11142 89
imp 11143 89
imp 4399 11144
imp 11145 89
imp 11146 89
imp 239 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 1112 11155
* 112 579
s 11157
+ 11158 1
= 11159 859
imp 11160 89
all 11161
imp 11162 89
+ 864 11157
= 17 11164
imp 11165 89
all 11166
imp 11167 89
imp 11168 89
imp 11163 11169
imp 11170 89
imp 11171 89
imp 7307 11172
imp 11173 89
imp 11174 89
imp 239 11175
imp 11176 89
imp 11177 89
all 11178
imp 11179 89
imp 11180 89
all 11181
imp 11182 89
imp 946 11183
all 11184
spec 887 17 1738
spec 11185 5 11186
spec 11156 1 11187
mp 845 11188 1738
mp 884 11129 11189
intro 11190
mp 11128 1738 11191
intro 11192
gen 11193
mp 890 1738 11194
intro 11195
dne 11196
intro 11197
gen 11198
mp 11116 11125 11199
gen 11200
mp 893 11111 11201
intro 11202
* 127 572
s 11204
+ 11205 1
= 11206 4371
imp 11207 89
all 11208
imp 11209 89
+ 4376 11204
= 17 11211
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
imp 11210 11216
imp 11217 89
imp 11218 89
imp 4399 11219
imp 11220 89
imp 11221 89
imp 239 11222
imp 11223 89
imp 11224 89
all 11225
imp 11226 89
imp 11227 89
all 11228
imp 11229 89
* 259 579
s 11231
+ 11232 1
= 11233 4557
imp 11234 89
all 11235
imp 11236 89
+ 4562 11231
= 17 11238
imp 11239 89
all 11240
imp 11241 89
imp 11242 89
imp 11237 11243
imp 11244 89
imp 11245 89
imp 4654 11246
imp 11247 89
imp 11248 89
imp 239 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
= 7 441
imp 11258 89
all 11259
imp 11260 89
* 1 441
+ 11262 5
= 572 11263
imp 11264 89
all 11265
imp 11266 89
imp 11267 89
imp 11261 11268
imp 11269 89
imp 11270 258
imp 4551 11271
all 11272
all 11273
imp 11274 89
imp 11245 11275
imp 11276 89
imp 11277 89
all 11278
imp 11279 89
imp 11280 89
all 11281
imp 588 258
imp 4682 11283
all 11284
all 11285
imp 11286 89
imp 4701 11287
imp 11288 89
imp 11289 89
all 11290
imp 11291 89
imp 11292 89
all 11293
imp 11294 89
= 780 749
imp 11296 89
all 11297
imp 11298 89
imp 11299 89
imp 746 11300
imp 11301 89
imp 11302 258
imp 740 11303
all 11304
all 11305
imp 11306 89
imp 736 11307
imp 11308 89
imp 11309 89
all 11310
imp 11311 89
imp 11312 89
all 11313
imp 11314 89
all 11315
all 11316
spec 772 5 1738
spec 11317 1 11318
spec 770 363 11319
spec 11295 5571 11320
* 572 747
s 11322
+ 11323 1
= 11324 4688
imp 11325 89
all 11326
imp 11327 89
+ 4693 11322
= 17 11329
imp 11330 89
all 11331
imp 11332 89
imp 11333 89
imp 11328 11334
imp 11335 89
imp 11336 89
imp 4685 11337
imp 11338 89
imp 11339 89
imp 239 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
* 579 780
s 11349
+ 11350 1
= 11351 5302
imp 11352 89
all 11353
imp 11354 89
+ 5307 11349
= 17 11356
imp 11357 89
all 11358
imp 11359 89
imp 11360 89
imp 11355 11361
imp 11362 89
imp 11363 89
imp 5299 11364
imp 11365 89
imp 11366 89
imp 239 11367
imp 11368 89
imp 11369 89
all 11370
imp 11371 89
imp 11372 89
all 11373
imp 11374 89
= 112 232
imp 11376 89
all 11377
imp 11378 89
imp 11379 89
imp 230 11380
imp 11381 89
= 259 1770
imp 11383 89
all 11384
imp 11385 89
imp 11386 89
imp 1769 11387
imp 11388 89
imp 10476 11389
imp 4682 11390
all 11391
all 11392
= 112 11329
imp 11394 89
all 11395
imp 11396 89
imp 11397 89
imp 11328 11398
imp 11399 89
imp 11400 89
imp 11393 11401
imp 11402 89
imp 11403 89
imp 11382 11404
imp 11405 89
imp 11406 89
all 11407
imp 11408 89
spec 11373 5 1738
spec 11407 1 1738
= 224 5056
imp 11412 89
all 11413
imp 11414 89
+ 10925 51
= 127 11416
imp 11417 89
all 11418
imp 11419 89
imp 11420 89
imp 11415 11421
imp 11422 89
= 296 846
imp 11424 89
all 11425
imp 11426 89
= 296 3025
imp 11428 89
all 11429
imp 11430 89
= 7 5132
imp 11432 89
all 11433
imp 11434 89
* 1 5132
+ 11436 5
= 259 11437
imp 11438 89
all 11439
imp 11440 89
imp 11441 89
imp 11435 11442
imp 11443 89
imp 11444 10918
imp 11431 11445
spec 11273 0 1738
spec 11446 51 11447
spec 300 259 1738
mp 11427 11448 11449
mp 11423 11450 1738
mp 239 1738 11451
= 5 579
imp 11453 89
* 263 259
s 11455
= 919 11456
imp 11457 89
all 11458
imp 11459 89
* 1 11456
+ 11461 917
= 572 11462
imp 11463 89
all 11464
imp 11465 89
imp 11466 89
imp 11460 11467
imp 11468 89
+ 263 1
= 11470 2877
imp 11471 89
all 11472
imp 11473 89
+ 4246 1
= 11475 3927
imp 11476 89
all 11477
imp 11478 89
* 4246 572
s 11480
= 7 11481
imp 11482 89
all 11483
imp 11484 89
* 1 11481
+ 11486 5
= 579 11487
imp 11488 89
all 11489
imp 11490 89
imp 11491 89
imp 11485 11492
imp 11493 89
* 4246 127
s 11495
= 7 11496
imp 11497 89
all 11498
imp 11499 89
* 1 11496
+ 11501 5
= 259 11502
imp 11503 89
all 11504
imp 11505 89
imp 11506 89
imp 11500 11507
imp 11508 89
imp 11494 11509
imp 11479 11510
* 1 747
imp 756 11270
imp 5296 11513
all 11514
spec 11515 6 1738
spec 11511 11512 11516
= 11475 6
imp 11518 89
all 11519
imp 11520 89
imp 5026 11521
spec 175 6 1738
spec 11522 579 11523
mp 1205 11524 1738
mp 11474 11517 11525
* 363 572
s 11527
= 7 11528
imp 11529 89
all 11530
imp 11531 89
* 1 11528
+ 11533 5
= 579 11534
imp 11535 89
all 11536
imp 11537 89
imp 11538 89
imp 11532 11539
imp 11540 89
= 1765 11481
imp 11542 89
all 11543
imp 11544 89
+ 11486 1763
= 579 11546
imp 11547 89
all 11548
imp 11549 89
imp 11550 89
imp 11545 11551
imp 11552 89
imp 11541 11553
imp 6507 11554
* 263 579
s 11556
= 1309 11557
imp 11558 89
all 11559
imp 11560 89
* 1 11557
+ 11562 1307
= 747 11563
imp 11564 89
all 11565
imp 11566 89
imp 11567 89
imp 11561 11568
imp 11569 89
imp 756 11570
imp 3262 11571
all 11572
spec 11573 5 1738
spec 11555 1 11574
mp 1205 11575 1738
all 11515
imp 5340 790
all 11578
all 11579
= 722 3927
imp 11581 89
all 11582
imp 11583 89
imp 681 11541
imp 11584 11585
imp 11580 11586
= 169 3403
imp 11588 89
all 11589
imp 11590 89
* 168 780
s 11592
= 7 11593
imp 11594 89
all 11595
imp 11596 89
* 1 11593
+ 11598 5
= 1762 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11597 11604
imp 11605 89
imp 11606 756
imp 11591 11607
all 11608
all 11609
imp 11270 756
imp 5296 11611
imp 11610 11612
all 11613
* 168 1762
s 11615
= 7 11616
imp 11617 89
all 11618
imp 11619 89
* 1 11616
+ 11621 5
= 1306 11622
imp 11623 89
all 11624
imp 11625 89
imp 11626 89
imp 11620 11627
imp 11628 89
imp 11629 789
imp 571 11630
all 11631
all 11632
imp 588 789
imp 797 11634
imp 11633 11635
all 11636
all 11637
* 168 1306
s 11639
= 7 11640
imp 11641 89
all 11642
imp 11643 89
* 1 11640
+ 11645 5
= 1829 11646
imp 11647 89
all 11648
imp 11649 89
imp 11650 89
imp 11644 11651
imp 11652 89
= 1762 581
imp 11654 89
all 11655
imp 11656 89
imp 11657 89
imp 578 11658
imp 11659 89
imp 11653 11660
imp 571 11661
all 11662
all 11663
= 747 700
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
imp 698 11669
imp 11670 89
imp 11671 11606
imp 797 11672
imp 11664 11673
all 11674
all 11675
all 11676
* 168 1829
s 11678
= 7 11679
imp 11680 89
all 11681
imp 11682 89
* 1 11679
+ 11684 5
= 1896 11685
imp 11686 89
all 11687
imp 11688 89
imp 11689 89
imp 11683 11690
imp 11691 89
imp 11692 588
imp 571 11693
all 11694
all 11695
imp 804 11629
imp 797 11697
imp 11696 11698
all 11699
all 11700
all 11701
all 11702
= 1995 782
imp 11704 89
all 11705
imp 11706 89
imp 11707 89
imp 779 11708
imp 11709 89
imp 11710 588
imp 571 11711
all 11712
all 11713
= 1829 581
imp 11715 89
all 11716
imp 11717 89
imp 11718 89
imp 578 11719
imp 11720 89
imp 804 11721
imp 797 11722
imp 11714 11723
all 11724
all 11725
all 11726
all 11727
all 11728
spec 813 259 1738
spec 11729 127 11730
spec 11703 112 11731
spec 11677 17 11732
spec 11638 3025 11733
spec 11614 5 11734
spec 11587 1 11735
mp 11577 11736 1738
mp 4551 11737 1738
mp 258 11738 1738
mp 11270 11576 11739
mp 11469 11526 11740
intro 11741
= 25 747
imp 11743 89
all 11744
imp 11745 89
imp 1570 5026
imp 121 11747
spec 210 5 1738
spec 11748 579 11749
imp 8910 121
spec 332 5 1738
spec 11751 579 11752
mp 4551 11753 1738
mp 11746 11750 11754
mp 11454 11755 1738
mp 1205 11742 11756
mp 931 1738 11757
intro 11758
* 17 1762
s 11760
+ 11761 1
s 6
* 11763 127
s 11764
= 11762 11765
imp 11766 89
all 11767
imp 11768 89
* 1 11765
+ 11770 11760
= 259 11771
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 11769 11776
imp 11777 89
subst 1529 5 579 1738 4485
* 5344 127
s 11780
= 1765 11781
imp 11782 89
all 11783
imp 11784 89
* 1 11781
+ 11786 1763
= 259 11787
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
imp 11785 11792
imp 11793 89
* 2877 112
s 11795
= 7 11796
imp 11797 89
all 11798
imp 11799 89
* 1 11796
+ 11801 5
= 127 11802
imp 11803 89
all 11804
imp 11805 89
imp 11806 89
imp 11800 11807
imp 11808 89
= 3958 11796
imp 11810 89
all 11811
imp 11812 89
+ 11801 579
= 127 11814
imp 11815 89
all 11816
imp 11817 89
imp 11818 89
imp 11813 11819
imp 11820 89
* 3927 127
s 11822
= 2878 11823
imp 11824 89
all 11825
imp 11826 89
* 1 11823
+ 11828 747
= 259 11829
imp 11830 89
all 11831
imp 11832 89
imp 11833 89
imp 11827 11834
imp 11835 89
= 7 11823
imp 11837 89
all 11838
imp 11839 89
+ 11828 5
= 259 11841
imp 11842 89
all 11843
imp 11844 89
imp 11845 89
imp 11840 11846
imp 11847 89
imp 11848 6807
imp 11836 11849
* 2879 259
s 11851
= 169 11852
imp 11853 89
all 11854
imp 11855 89
* 1 11852
+ 11857 17
= 572 11858
imp 11859 89
all 11860
imp 11861 89
imp 11862 89
imp 11856 11863
imp 11864 89
= 7 11852
imp 11866 89
all 11867
imp 11868 89
+ 11857 5
= 572 11870
imp 11871 89
all 11872
imp 11873 89
imp 11874 89
imp 11869 11875
imp 11876 89
imp 11877 104
imp 11865 11878
all 11879
= 169 11528
imp 11881 89
all 11882
imp 11883 89
+ 11533 17
= 579 11885
imp 11886 89
all 11887
imp 11888 89
imp 11889 89
imp 11884 11890
imp 11891 89
imp 11541 104
imp 11892 11893
all 11894
all 11895
= 747 522
imp 11897 89
all 11898
imp 11899 89
imp 11900 89
imp 520 11901
imp 11902 89
= 747 674
imp 11904 89
all 11905
imp 11906 89
imp 11907 89
imp 673 11908
imp 11909 89
imp 11910 104
imp 11903 11911
all 11912
all 11913
all 11914
spec 687 112 1738
spec 11915 17 11916
spec 11896 579 11917
spec 11880 572 11918
spec 11850 1 11919
* 2877 259
s 11921
= 3958 11922
imp 11923 89
all 11924
imp 11925 89
* 1 11922
+ 11927 579
= 572 11928
imp 11929 89
all 11930
imp 11931 89
imp 11932 89
imp 11926 11933
imp 11934 89
= 2878 2877
imp 11936 89
all 11937
imp 11938 89
+ 3927 1
= 11940 3927
imp 11941 89
all 11942
imp 11943 89
* 3927 572
s 11945
= 7 11946
imp 11947 89
all 11948
imp 11949 89
* 1 11946
+ 11951 5
= 579 11952
imp 11953 89
all 11954
imp 11955 89
imp 11956 89
imp 11950 11957
imp 11958 89
imp 11959 11848
imp 11944 11960
spec 11515 579 1738
spec 11961 572 11962
spec 92 3025 1738
mp 11939 11963 11964
mp 11935 11965 1738
mp 11821 11920 11966
= 169 485
imp 11968 89
all 11969
imp 11970 89
* 1 485
+ 11972 17
= 259 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11971 11978
imp 11979 89
subst 11980 5 579 1738 1738
mp 11809 11967 11981
subst 11794 572 1 11982 1738
subst 11778 579 5 11779 11983
mp 931 1738 11984
intro 11985
mp 11454 11759 11986
intro 11987
dne 11988
intro 11989
intro 11990
gen 11991
gen 11992
mp 4654 1738 11993
mp 11245 11994 1738
intro 11995
mp 11248 11452 11996
intro 11997
mp 11251 11411 11998
intro 11999
mp 11409 11410 12000
intro 12001
intro 12002
mp 11274 1738 1738
intro 12004
intro 12005
mp 11276 1738 12006
intro 12007
dne 12008
mp 11274 12003 12009
intro 12010
mp 11245 1738 1738
intro 12012
intro 12013
mp 11276 1738 12014
intro 12015
dne 12016
mp 11245 12011 12017
intro 12018
mp 11277 12019 1738
mp 11375 1738 12020
intro 12021
gen 12022
mp 11279 1738 12023
intro 12024
dne 12025
mp 11348 1738 12026
intro 12027
gen 12028
mp 11282 11321 12029
intro 12030
dne 12031
intro 12032
mp 736 1738 1738
intro 12034
intro 12035
mp 835 1738 12036
intro 12037
dne 12038
mp 736 12033 12039
intro 12040
mp 833 1738 1738
intro 12042
intro 12043
mp 835 1738 12044
intro 12045
dne 12046
mp 833 12041 12047
intro 12048
mp 836 1738 1738
intro 12050
intro 12051
mp 838 1738 12052
intro 12053
dne 12054
mp 836 12049 12055
intro 12056
mp 838 1738 10868
intro 12058
dne 12059
mp 239 12057 12060
intro 12061
mp 839 12062 1738
mp 11257 1738 12063
intro 12064
gen 12065
mp 841 1738 12066
intro 12067
dne 12068
mp 11230 1738 12069
intro 12070
gen 12071
mp 844 1738 12072
intro 12073
dne 12074
intro 12075
gen 12076
gen 12077
gen 12078
mp 888 11203 12079
intro 12080
* 363 579
s 12082
= 7 12083
imp 12084 89
all 12085
imp 12086 89
* 1 12083
+ 12088 5
= 747 12089
imp 12090 89
all 12091
imp 12092 89
imp 12093 89
imp 12087 12094
imp 12095 89
imp 12096 89
all 12097
imp 789 89
all 12099
imp 12100 89
= 1762 251
imp 12102 89
all 12103
imp 12104 89
imp 12105 89
imp 249 12106
imp 12107 89
imp 12108 89
all 12109
imp 12110 89
all 12111
spec 400 572 1738
spec 12112 259 12113
spec 12101 5 12114
= 169 12083
imp 12116 89
all 12117
imp 12118 89
+ 12088 17
= 747 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12119 12125
imp 12126 89
* 618 747
s 12128
= 7 12129
imp 12130 89
all 12131
imp 12132 89
* 1 12129
+ 12134 5
= 780 12135
imp 12136 89
all 12137
imp 12138 89
imp 12139 89
imp 12133 12140
imp 12141 89
* 618 572
s 12143
= 169 12144
imp 12145 89
all 12146
imp 12147 89
* 1 12144
+ 12149 17
= 579 12150
imp 12151 89
all 12152
imp 12153 89
imp 12154 89
imp 12148 12155
imp 12156 89
= 7 12144
imp 12158 89
all 12159
imp 12160 89
+ 12149 5
= 579 12162
imp 12163 89
all 12164
imp 12165 89
imp 12166 89
imp 12161 12167
imp 12168 89
imp 12169 104
imp 12157 12170
* 620 579
s 12172
= 169 12173
imp 12174 89
all 12175
imp 12176 89
* 1 12173
+ 12178 17
= 747 12179
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 12177 12184
imp 12185 89
= 7 12173
imp 12187 89
all 12188
imp 12189 89
+ 12178 5
= 747 12191
imp 12192 89
all 12193
imp 12194 89
imp 12195 89
imp 12190 12196
imp 12197 89
imp 12198 104
imp 12186 12199
all 12200
* 363 747
s 12202
= 169 12203
imp 12204 89
all 12205
imp 12206 89
* 1 12203
+ 12208 17
= 780 12209
imp 12210 89
all 12211
imp 12212 89
imp 12213 89
imp 12207 12214
imp 12215 89
= 7 12203
imp 12217 89
all 12218
imp 12219 89
+ 12208 5
= 780 12221
imp 12222 89
all 12223
imp 12224 89
imp 12225 89
imp 12220 12226
imp 12227 89
imp 12228 104
imp 12216 12229
all 12230
all 12231
= 1762 522
imp 12233 89
all 12234
imp 12235 89
imp 12236 89
imp 520 12237
imp 12238 89
= 1762 674
imp 12240 89
all 12241
imp 12242 89
imp 12243 89
imp 673 12244
imp 12245 89
imp 12246 104
imp 12239 12247
all 12248
all 12249
all 12250
spec 687 259 1738
spec 12251 127 12252
spec 12232 17 12253
spec 12201 1 12254
spec 12171 5 12255
= 619 259
imp 12257 89
all 12258
imp 12259 89
imp 12142 12169
imp 12260 12261
imp 740 11607
all 12263
spec 12264 17 1738
spec 12262 1 12265
mp 8782 12266 1738
mp 12096 12267 1738
mp 10594 12256 12268
mp 10756 12269 1738
subst 12142 1 5 12270 1738
mp 12127 1738 12271
intro 12272
gen 12273
mp 12098 12115 12274
intro 12275
dne 12276
intro 12277
intro 12278
intro 12279
gen 12280
gen 12281
gen 12282
gen 12283
gen 12284
gen 12285
gen 12286
mp 814 12081 12287
intro 12288
imp 428 348
imp 309 12290
all 12291
+ 259 17
+ 12293 1
= 12294 5
imp 12295 89
all 12296
imp 12297 89
imp 12298 89
imp 12292 12299
imp 12300 89
imp 12301 89
imp 309 12302
imp 12303 89
imp 12304 89
all 12305
+ 3614 1
= 12307 5
imp 12308 89
all 12309
imp 12310 89
imp 12311 89
imp 351 12312
imp 12313 89
imp 12314 89
imp 309 12315
imp 12316 89
imp 12317 89
all 12318
imp 12319 89
spec 361 113 1738
spec 12320 5 12321
imp 789 258
imp 1066 12323
all 12324
all 12325
imp 12326 89
imp 1136 12327
imp 12328 89
imp 12329 89
all 12330
imp 12331 89
imp 12332 89
all 12333
imp 12334 89
imp 756 707
imp 740 12336
all 12337
all 12338
imp 12339 89
all 12340
imp 1756 348
imp 309 12342
all 12343
imp 789 707
imp 1066 12345
all 12346
all 12347
imp 12348 89
all 12349
imp 12350 89
imp 4013 12351
imp 12344 12352
imp 309 12353
imp 11606 707
imp 571 12355
all 12356
all 12357
imp 12358 89
all 12359
imp 12360 89
imp 1808 12361
imp 351 12362
imp 309 12363
all 12364
= 1306 581
imp 12366 89
all 12367
imp 12368 89
imp 12369 89
imp 578 12370
imp 12371 89
imp 12372 707
imp 571 12373
all 12374
all 12375
imp 12376 89
all 12377
imp 12378 89
imp 1976 12379
imp 351 12380
imp 309 12381
all 12382
all 12383
spec 720 127 1738
spec 12384 112 12385
spec 12365 17 12386
spec 12354 1 12387
mp 309 12388 1738
mp 12292 12389 1738
= 1285 12293
imp 12391 89
all 12392
imp 12393 89
= 1341 3614
imp 12395 89
all 12396
imp 12397 89
imp 12311 4013
imp 12398 12399
imp 108 1808
imp 2065 12401
all 12402
spec 125 127 1738
spec 12403 2792 12404
spec 12400 1 12405
= 2792 2792
spec 12392 5 1738
refl 2792
law 12409
mp 12407 12408 12410
intro 12411
mp 12394 12406 12412
mp 12298 12413 1738
mp 1752 12390 12414
imp 11606 258
imp 1205 12416
all 12417
all 12418
imp 12419 89
imp 8395 12420
imp 12421 89
imp 12422 89
all 12423
imp 12424 89
imp 12425 89
all 12426
imp 12427 89
s 5504
= 619 12429
imp 12430 89
all 12431
imp 12432 89
* 1 12429
+ 12434 127
= 5 12435
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
imp 12433 12440
imp 12441 89
= 127 11263
imp 12443 89
all 12444
imp 12445 89
imp 12446 89
imp 11261 12447
imp 12448 89
= 112 11263
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 11261 12454
imp 12455 89
imp 12449 12456
imp 1066 12457
all 12458
all 12459
imp 12460 89
imp 12442 12461
imp 12462 89
imp 12463 89
all 12464
imp 1756 476
imp 309 12466
all 12467
imp 6682 557
imp 309 12469
all 12470
* 846 127
s 12472
= 169 12473
imp 12474 89
all 12475
imp 12476 89
* 1 12473
+ 12478 17
= 5 12479
imp 12480 89
all 12481
imp 12482 89
imp 12483 89
imp 12477 12484
imp 12485 89
= 259 581
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 578 12491
imp 12492 89
imp 12493 595
imp 1205 12494
all 12495
all 12496
imp 12497 89
imp 12486 12498
imp 12499 89
imp 12500 89
all 12501
imp 12502 89
imp 344 12503
imp 12471 12504
imp 553 12505
imp 344 432
imp 309 12507
all 12508
= 5 10749
imp 12510 89
all 12511
imp 12512 89
imp 12513 89
imp 10748 12514
imp 12515 89
= 572 749
imp 12517 89
all 12518
imp 12519 89
imp 12520 89
imp 746 12521
imp 12522 89
= 112 749
imp 12524 89
all 12525
imp 12526 89
imp 12527 89
imp 746 12528
imp 12529 89
imp 12523 12530
imp 571 12531
all 12532
all 12533
imp 12534 89
imp 12516 12535
imp 12536 89
imp 12537 89
all 12538
imp 12539 89
imp 428 12540
imp 12509 12541
imp 424 12542
all 12543
spec 611 1 1738
spec 610 5 12545
spec 12544 112 12546
spec 12506 17 12547
mp 305 12548 1738
mp 12468 12549 1738
= 12307 17
imp 12551 89
all 12552
imp 12553 89
= 113 3614
imp 12555 89
all 12556
imp 12557 89
+ 579 127
= 128 12559
imp 12560 89
all 12561
imp 12562 89
+ 12559 1
= 12564 5
imp 12565 89
all 12566
imp 12567 89
imp 12568 692
imp 12563 12569
spec 11041 12293 11042
spec 12570 5 12571
+ 17 259
= 12573 12293
spec 12556 259 1738
spec 3672 259 3673
mp 12574 12575 12576
intro 12577
mp 12558 12572 12578
mp 12554 12579 1738
mp 117 12550 12580
imp 11629 258
imp 3021 12582
all 12583
all 12584
imp 12585 89
imp 7530 12586
imp 12587 89
imp 12588 89
all 12589
imp 12590 89
imp 12591 89
all 12592
imp 12593 89
spec 12592 1 1738
imp 789 12456
imp 1066 12596
all 12597
all 12598
imp 12599 89
imp 12442 12600
imp 12601 89
spec 12423 17 1738
mp 12442 1738 1738
= 259 11534
imp 12605 89
all 12606
imp 12607 89
imp 12608 89
imp 11532 12609
imp 12610 89
= 127 11534
imp 12612 89
all 12613
imp 12614 89
imp 12615 89
imp 11532 12616
imp 12617 89
imp 12611 12618
imp 6486 12619
= 259 749
imp 12621 89
all 12622
imp 12623 89
imp 12624 89
imp 746 12625
imp 12626 89
imp 12523 12627
imp 3021 12628
all 12629
spec 12630 5 1738
spec 12620 1 12631
mp 1066 12632 1738
* 363 780
s 12634
= 7 12635
imp 12636 89
all 12637
imp 12638 89
* 1 12635
+ 12640 5
= 1762 12641
imp 12642 89
all 12643
imp 12644 89
imp 12645 89
imp 12639 12646
imp 12647 89
imp 12648 12611
imp 6486 12649
imp 11629 12523
imp 3021 12651
all 12652
spec 12653 5 1738
spec 12650 1 12654
mp 1066 12655 1738
mp 789 12656 1738
mp 12449 12633 12657
intro 12658
intro 12659
gen 12660
gen 12661
mp 12599 12604 12662
intro 12663
mp 12602 12603 12664
intro 12665
mp 12425 12595 12666
intro 12667
intro 12668
mp 12460 1738 1738
intro 12670
intro 12671
mp 12462 1738 12672
intro 12673
dne 12674
mp 12460 12669 12675
intro 12676
intro 12604
intro 12678
mp 12462 1738 12679
intro 12680
dne 12681
mp 12442 12677 12682
intro 12683
mp 12463 12684 1738
mp 12594 1738 12685
intro 12686
gen 12687
mp 12465 12581 12688
intro 12689
dne 12690
mp 12428 1738 12691
intro 12692
gen 12693
mp 12341 12415 12694
intro 12695
dne 12696
intro 12697
mp 12298 1738 1738
intro 12699
intro 12700
mp 12300 1738 12701
intro 12702
dne 12703
mp 12298 12698 12704
intro 12705
mp 12292 1738 1738
intro 12707
intro 12708
mp 12300 1738 12709
intro 12710
dne 12711
mp 12292 12706 12712
intro 12713
mp 12301 1738 1738
intro 12715
intro 12716
mp 12303 1738 12717
intro 12718
dne 12719
mp 12301 12714 12720
intro 12721
mp 309 1738 1738
intro 12723
intro 12724
mp 12303 1738 12725
intro 12726
dne 12727
mp 309 12722 12728
intro 12729
mp 12304 12730 1738
mp 12335 1738 12731
intro 12732
gen 12733
mp 12306 12322 12734
intro 12735
dne 12736
gen 12737
gen 12738
gen 12739
gen 12740
mp 773 12289 12741
intro 12742
imp 756 12456
imp 6410 12744
all 12745
all 12746
imp 12747 89
all 12748
imp 12749 89
imp 344 12750
all 12751
spec 12751 5 1738
mp 5151 12753 5206
intro 12754
= 169 618
imp 12756 89
all 12757
imp 12758 89
imp 12759 12744
all 12760
all 12761
imp 12762 89
all 12763
imp 12764 89
imp 483 12765
imp 12751 12766
all 12767
= 2 17
imp 12769 89
all 12770
imp 12771 89
imp 243 708
all 12773
all 12774
imp 12775 89
all 12776
imp 12777 89
imp 12772 12778
ind 12751
= 0 251
imp 12781 89
all 12782
imp 12783 89
imp 12784 89
imp 249 12785
imp 12786 89
imp 11270 12787
imp 243 12788
all 12789
all 12790
spec 12776 0 1738
= 722 0
imp 12793 89
all 12794
imp 12795 89
imp 97 5026
imp 12796 12797
spec 5039 0 5041
spec 12798 5 12799
mp 243 12800 1738
mp 12772 12801 9079
mp 9062 9063 12802
intro 12803
dne 12804
intro 12805
intro 12806
gen 12807
gen 12808
mp 12791 12792 12809
intro 12810
intro 12811
mp 12779 12780 12812
mp 344 1738 1738
imp 789 595
imp 4242 12815
all 12816
all 12817
imp 12818 89
all 12819
imp 12820 89
imp 11541 89
all 12822
imp 756 89
all 12824
imp 12825 89
= 780 251
imp 12827 89
all 12828
imp 12829 89
imp 12830 89
imp 249 12831
imp 12832 89
imp 12833 89
all 12834
imp 12835 89
all 12836
spec 400 259 1738
spec 12837 127 12838
spec 12826 5 12839
imp 11606 12530
imp 850 12841
all 12842
all 12843
imp 12844 89
all 12845
imp 12846 89
* 618 259
s 12848
= 169 12849
imp 12850 89
all 12851
imp 12852 89
* 1 12849
+ 12854 17
= 5 12855
imp 12856 89
all 12857
imp 12858 89
imp 12859 89
imp 12853 12860
imp 12861 89
imp 12627 12530
imp 740 12863
all 12864
all 12865
imp 12866 89
imp 12862 12867
imp 12868 89
imp 12869 89
all 12870
= 59 572
imp 12872 89
all 12873
imp 12874 89
imp 1756 12875
imp 309 12876
all 12877
* 620 572
s 12879
= 169 12880
imp 12881 89
all 12882
imp 12883 89
* 1 12880
+ 12885 17
= 5 12886
imp 12887 89
all 12888
imp 12889 89
imp 12890 89
imp 12884 12891
imp 12892 89
= 572 782
imp 12894 89
all 12895
imp 12896 89
imp 12897 89
imp 779 12898
imp 12899 89
= 112 782
imp 12901 89
all 12902
imp 12903 89
imp 12904 89
imp 779 12905
imp 12906 89
imp 12900 12907
imp 1066 12908
all 12909
all 12910
imp 12911 89
imp 12893 12912
imp 12913 89
imp 12914 89
all 12915
imp 12916 89
imp 1756 12917
imp 12878 12918
imp 1266 12919
= 59 579
imp 12921 89
all 12922
imp 12923 89
imp 344 12924
imp 309 12925
all 12926
= 5 12120
imp 12928 89
all 12929
imp 12930 89
imp 12931 89
imp 12119 12932
imp 12933 89
= 579 11599
imp 12935 89
all 12936
imp 12937 89
imp 12938 89
imp 11597 12939
imp 12940 89
= 112 11599
imp 12942 89
all 12943
imp 12944 89
imp 12945 89
imp 11597 12946
imp 12947 89
imp 12941 12948
imp 571 12949
all 12950
all 12951
imp 12952 89
imp 12934 12953
imp 12954 89
imp 12955 89
all 12956
imp 12957 89
imp 6682 12958
imp 12927 12959
imp 5252 12960
all 12961
= 747 581
imp 12963 89
all 12964
imp 12965 89
imp 12966 89
imp 578 12967
imp 12968 89
imp 12969 595
imp 571 12970
all 12971
all 12972
imp 12973 89
imp 567 12974
imp 12975 89
imp 12976 89
all 12977
imp 12978 89
imp 344 12979
imp 560 12980
imp 553 12981
all 12982
all 12983
spec 611 5 1738
spec 12984 112 12985
spec 12962 17 12986
spec 12920 1 12987
mp 424 12988 1738
= 8 579
imp 12990 89
all 12991
imp 12992 89
imp 12993 12875
imp 309 12994
spec 12995 1 1738
mp 309 12996 1738
= 128 572
imp 12998 89
all 12999
imp 13000 89
imp 1752 108
imp 3059 13002
spec 125 1 1738
spec 124 112 13004
spec 13003 259 13005
mp 428 13006 1738
mp 13001 13007 1738
mp 6682 12997 13008
intro 13009
intro 13010
gen 13011
mp 435 12989 13012
= 1804 127
imp 13014 89
all 13015
imp 13016 89
imp 1976 108
imp 11746 13018
spec 124 572 13004
spec 13019 112 13020
* 618 579
s 13022
= 7 13023
imp 13024 89
all 13025
imp 13026 89
* 1 13023
+ 13028 5
= 747 13029
imp 13030 89
all 13031
imp 13032 89
imp 13033 89
imp 13027 13034
imp 13035 89
= 8 747
imp 13037 89
all 13038
imp 13039 89
imp 13036 13040
= 8 780
imp 13042 89
all 13043
imp 13044 89
imp 789 13045
all 13046
= 8 1762
imp 13048 89
all 13049
imp 13050 89
imp 12108 13051
all 13052
all 13053
spec 616 572 1738
spec 13054 259 13055
spec 13047 17 13056
spec 13041 1 13057
mp 11541 13058 1738
mp 12993 13021 13059
mp 13017 13060 1738
mp 428 13013 13061
imp 11629 12907
imp 4365 13063
all 13064
all 13065
imp 13066 89
all 13067
imp 13068 89
spec 13067 1 1738
= 5 259
imp 13071 89
= 722 579
imp 13073 89
all 13074
imp 13075 89
= 572 12221
imp 13077 89
all 13078
imp 13079 89
imp 13080 89
imp 12220 13081
imp 13082 89
= 127 12221
imp 13084 89
all 13085
imp 13086 89
imp 13087 89
imp 12220 13088
imp 13089 89
imp 13083 13090
imp 13076 13091
= 259 11599
imp 13093 89
all 13094
imp 13095 89
imp 13096 89
imp 11597 13097
imp 13098 89
imp 12941 13099
imp 1205 13100
all 13101
spec 13102 5 1738
spec 13092 1 13103
mp 740 13104 1738
* 363 1762
s 13106
= 7 13107
imp 13108 89
all 13109
imp 13110 89
* 1 13107
+ 13112 5
= 1306 13113
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 13111 13118
imp 13119 89
imp 13120 13083
imp 13076 13121
imp 11653 12941
imp 1205 13123
all 13124
spec 13125 5 1738
spec 13122 1 13126
mp 740 13127 1738
mp 11606 13128 1738
mp 12627 13105 13129
intro 13130
= 25 572
imp 13132 89
all 13133
imp 13134 89
spec 11748 259 11749
spec 11751 259 11752
mp 850 13137 1738
mp 13135 13136 13138
mp 13072 13139 1738
mp 740 13131 13140
mp 12530 1738 13141
intro 13142
* 6 747
s 13144
= 169 13145
imp 13146 89
all 13147
imp 13148 89
* 1 13145
+ 13150 17
= 127 13151
imp 13152 89
all 13153
imp 13154 89
imp 13155 89
imp 13149 13156
imp 13157 89
subst 1529 5 259 1738 4485
* 846 780
s 13160
= 7 13161
imp 13162 89
all 13163
imp 13164 89
* 1 13161
+ 13166 5
= 1762 13167
imp 13168 89
all 13169
imp 13170 89
imp 13171 89
imp 13165 13172
imp 13173 89
* 3025 747
s 13175
= 7 13176
imp 13177 89
all 13178
imp 13179 89
* 1 13176
+ 13181 5
= 127 13182
imp 13183 89
all 13184
imp 13185 89
imp 13186 89
imp 13180 13187
imp 13188 89
= 619 13161
imp 13190 89
all 13191
imp 13192 89
+ 13166 127
= 1762 13194
imp 13195 89
all 13196
imp 13197 89
imp 13198 89
imp 13193 13199
imp 13200 89
* 3025 1762
s 13202
= 4847 13203
imp 13204 89
all 13205
imp 13206 89
* 1 13203
+ 13208 259
= 1306 13209
imp 13210 89
all 13211
imp 13212 89
imp 13213 89
imp 13207 13214
imp 13215 89
= 7 13203
imp 13217 89
all 13218
imp 13219 89
+ 13208 5
= 1306 13221
imp 13222 89
all 13223
imp 13224 89
imp 13225 89
imp 13220 13226
imp 13227 89
imp 13228 1757
imp 13216 13229
* 2877 1306
s 13231
= 169 13232
imp 13233 89
all 13234
imp 13235 89
* 1 13232
+ 13237 17
= 1829 13238
imp 13239 89
all 13240
imp 13241 89
imp 13242 89
imp 13236 13243
imp 13244 89
= 7 13232
imp 13246 89
all 13247
imp 13248 89
+ 13237 5
= 1829 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13249 13255
imp 13256 89
imp 13257 104
imp 13245 13258
all 13259
* 363 1829
s 13261
= 169 13262
imp 13263 89
all 13264
imp 13265 89
* 1 13262
+ 13267 17
= 1896 13268
imp 13269 89
all 13270
imp 13271 89
imp 13272 89
imp 13266 13273
imp 13274 89
= 7 13262
imp 13276 89
all 13277
imp 13278 89
+ 13267 5
= 1896 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13279 13285
imp 13286 89
imp 13287 104
imp 13275 13288
all 13289
all 13290
= 1995 522
imp 13292 89
all 13293
imp 13294 89
imp 13295 89
imp 520 13296
imp 13297 89
= 1995 674
imp 13299 89
all 13300
imp 13301 89
imp 13302 89
imp 673 13303
imp 13304 89
imp 13305 104
imp 13298 13306
all 13307
all 13308
all 13309
spec 687 780 1738
spec 13310 747 13311
spec 13291 259 13312
spec 13260 112 13313
spec 13230 1 13314
mp 13201 13315 1738
mp 13174 13316 1738
subst 13189 112 1 13317 1738
intro 13318
* 6 1762
s 13320
= 169 13321
imp 13322 89
all 13323
imp 13324 89
* 1 13321
+ 13326 17
= 1306 13327
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 13325 13332
imp 13333 89
refl 259
law 13335
subst 6282 259 5 13159 13336
subst 13334 5 259 13337 1738
mp 13174 13319 13338
subst 13158 259 5 13159 13339
mp 12530 1738 13340
intro 13341
mp 13072 13143 13342
intro 13343
dne 13344
intro 13345
intro 13346
gen 13347
gen 13348
mp 12844 13070 13349
intro 13350
intro 13351
mp 12866 1738 1738
intro 13353
intro 13354
mp 12868 1738 13355
intro 13356
dne 13357
mp 12866 13352 13358
intro 13359
mp 12862 1738 1738
intro 13361
intro 13362
mp 12868 1738 13363
intro 13364
dne 13365
mp 12862 13360 13366
intro 13367
mp 12869 13368 1738
mp 13069 1738 13369
intro 13370
gen 13371
mp 12871 13062 13372
intro 13373
dne 13374
mp 12847 1738 13375
intro 13376
gen 13377
mp 12823 12840 13378
intro 13379
dne 13380
mp 12821 1738 13381
intro 13382
gen 13383
mp 12749 12814 13384
intro 13385
dne 13386
intro 13387
= 25 168
imp 13389 89
all 13390
imp 13391 89
imp 186 108
imp 13392 13393
spec 124 193 13004
spec 13394 17 13395
spec 102 1 1738
mp 102 13396 13397
mp 483 13398 1738
mp 344 13388 13399
intro 13400
intro 13401
gen 13402
mp 12768 12813 13403
mp 12752 12755 13404
intro 13405
intro 13406
intro 13407
gen 13408
gen 13409
gen 13410
gen 13411
mp 721 12743 13412
intro 13413
+ 530 5
= 13415 259
imp 13416 89
all 13417
imp 13418 89
imp 13419 89
imp 673 13420
imp 13421 89
+ 530 17
= 13423 259
imp 13424 89
all 13425
imp 13426 89
imp 13427 89
imp 520 13428
imp 13429 89
= 722 12849
imp 13431 89
all 13432
imp 13433 89
* 12849 1
+ 13435 112
= 13436 572
imp 13437 89
all 13438
imp 13439 89
imp 13440 89
imp 13434 13441
imp 13442 89
= 7 12849
imp 13444 89
all 13445
imp 13446 89
+ 13435 5
= 13448 572
imp 13449 89
all 13450
imp 13451 89
imp 13452 89
imp 13447 13453
imp 13454 89
imp 13455 1569
imp 13443 13456
* 12880 1
+ 13458 17
= 13459 579
imp 13460 89
all 13461
imp 13462 89
imp 13463 89
imp 12884 13464
imp 13465 89
= 7 12880
imp 13467 89
all 13468
imp 13469 89
+ 13458 5
= 13471 579
imp 13472 89
all 13473
imp 13474 89
imp 13475 89
imp 13470 13476
imp 13477 89
imp 13478 104
imp 13466 13479
all 13480
= 644 747
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 643 13486
imp 13487 89
= 369 747
imp 13489 89
all 13490
imp 13491 89
imp 13492 89
imp 367 13493
imp 13494 89
imp 13495 104
imp 13488 13496
all 13497
all 13498
spec 663 127 1738
spec 13499 244 13500
spec 13481 5 13501
spec 13457 1 13502
+ 12854 5
= 572 13504
imp 13505 89
all 13506
imp 13507 89
imp 13508 89
imp 13447 13509
imp 13510 89
imp 13511 13455
* 574 1
+ 13513 5
= 13514 579
imp 13515 89
all 13516
imp 13517 89
imp 13518 89
imp 578 13519
imp 13520 89
imp 588 13521
all 13522
= 747 251
imp 13524 89
all 13525
imp 13526 89
imp 13527 89
imp 249 13528
imp 13529 89
= 383 747
imp 13531 89
all 13532
imp 13533 89
imp 13534 89
imp 249 13535
imp 13536 89
imp 13530 13537
all 13538
all 13539
spec 668 127 1738
spec 13540 112 13541
spec 13523 17 13542
spec 13512 5 13543
mp 529 13544 1738
mp 13430 13503 13545
spec 13512 1 13543
mp 681 13547 1738
mp 13422 13546 13548
intro 13549
intro 13550
gen 13551
gen 13552
gen 13553
gen 13554
gen 13555
mp 688 13414 13556
intro 13557
mp 249 1738 1738
intro 13559
intro 13560
mp 257 1738 13561
intro 13562
dne 13563
mp 249 1738 13564
mp 255 1738 1738
intro 13566
intro 13567
mp 257 1738 13568
intro 13569
dne 13570
spec 13425 1 1738
* 488 5
+ 13573 17
= 13574 1
subst 6254 127 251 1738 6810
= 13574 42
= 530 521
spec 66 245 1738
spec 13578 1 13579
refl 383
law 13581
subst 13577 382 250 13580 13582
subst 13575 251 127 13576 13583
mp 384 13572 13584
intro 13585
mp 13427 1738 13586
intro 13587
gen 13588
mp 254 13571 13589
intro 13590
dne 13591
mp 387 13565 13592
intro 13593
intro 13594
gen 13595
gen 13596
gen 13597
gen 13598
mp 669 13558 13599
intro 13600
imp 630 89
all 13602
+ 625 17
= 626 13604
= 2746 3671
= 127 112
imp 13606 13607
spec 6802 17 6803
spec 13608 625 13609
+ 10453 127
= 13611 1
= 572 1
* 620 1
+ 13614 112
+ 10453 112
= 13615 13616
imp 344 1569
imp 121 13618
spec 214 5 1738
spec 13619 1 13620
= 722 620
imp 13622 89
all 13623
imp 13624 89
= 619 846
imp 13626 89
all 13627
imp 13628 89
+ 1086 112
= 13630 572
+ 13614 127
= 13632 572
imp 13633 204
imp 13631 13634
imp 13629 13635
= 4847 3025
imp 13637 89
all 13638
imp 13639 89
+ 1209 127
= 13641 579
* 846 1
+ 13643 259
= 13644 579
imp 13645 204
imp 13642 13646
imp 13640 13647
all 13648
= 5288 2877
imp 13650 89
all 13651
imp 13652 89
+ 3026 259
= 13654 747
* 3025 1
+ 13656 17
= 13657 747
imp 13658 204
imp 13655 13659
imp 13653 13660
all 13661
all 13662
= 619 3927
imp 13664 89
all 13665
imp 13666 89
+ 3266 112
= 13668 780
* 2877 1
+ 13670 17
= 13671 780
imp 13672 204
imp 13669 13673
imp 13667 13674
all 13675
all 13676
all 13677
all 6732
spec 638 259 1738
spec 13679 127 13680
spec 13678 17 13681
spec 13663 112 13682
spec 13649 1 13683
spec 13636 5 13684
mp 13625 13685 1738
mp 630 13686 1738
mp 627 13687 1738
mp 108 13621 13688
= 4847 846
imp 13690 89
all 13691
imp 13692 89
= 13611 572
= 13615 572
imp 13695 344
imp 13694 13696
imp 13693 13697
= 5288 3025
imp 13699 89
all 13700
imp 13701 89
+ 1209 259
= 13703 579
+ 13643 127
= 13705 579
imp 13706 204
imp 13704 13707
imp 13702 13708
all 13709
= 3958 2877
imp 13711 89
all 13712
imp 13713 89
+ 3026 572
= 13715 747
imp 13716 13659
imp 13714 13717
all 13718
all 13719
spec 13678 112 13681
spec 13720 17 13721
spec 13710 5 13722
spec 13698 1 13723
mp 624 13724 1738
mp 627 13725 1738
mp 630 13726 1738
mp 204 13689 13727
subst 1529 5 1 13728 4485
subst 3538 1 5 13729 3837
refl 13604
law 13731
subst 13617 5 1 13730 13732
= 1 13630
refl 629
law 13735
subst 13734 629 259 1738 13736
subst 13613 629 13604 13733 13737
subst 13612 259 13604 13738 1738
mp 13605 13610 13739
mp 10367 1738 13740
intro 13741
gen 13742
mp 13603 1738 13743
intro 13744
dne 13745
mp 37 1738 13746
intro 13747
gen 13748
mp 647 1738 13749
intro 13750
dne 13751
intro 13752
mp 655 1738 1738
intro 13754
intro 13755
mp 657 1738 13756
intro 13757
dne 13758
mp 655 13753 13759
intro 13760
mp 367 1738 1738
intro 13762
intro 13763
mp 657 1738 13764
intro 13765
dne 13766
mp 367 13761 13767
intro 13768
mp 658 13769 1738
intro 13770
mp 648 1738 1738
intro 13772
intro 13773
mp 650 1738 13774
intro 13775
dne 13776
mp 648 13771 13777
intro 13778
intro 7088
intro 13780
mp 650 1738 13781
intro 13782
dne 13783
mp 643 13779 13784
intro 13785
mp 651 13786 1738
intro 13787
intro 13788
gen 13789
gen 13790
gen 13791
gen 13792
mp 664 13601 13793
intro 13794
s 13611
+ 13796 1
= 13797 13611
imp 13798 89
all 13799
imp 13800 89
spec 181 626 1738
+ 13630 1
= 13803 13611
imp 13804 89
all 13805
imp 13806 89
= 13797 13630
imp 13808 89
all 13809
imp 13810 89
+ 10794 259
s 13812
+ 13813 1
+ 5795 127
= 13814 13815
imp 13816 89
all 13817
imp 13818 89
+ 13815 1
= 13820 5
imp 13821 89
all 13822
imp 13823 89
= 13814 5
imp 13825 89
all 13826
imp 13827 89
imp 13824 13828
imp 13819 13829
* 3025 127
+ 13831 572
s 13832
+ 13833 1
= 13834 17
imp 13835 89
all 13836
imp 13837 89
= 13834 5
imp 13839 89
all 13840
imp 13841 89
imp 108 13842
imp 13838 13843
all 13844
s 626
spec 125 13846 1738
spec 13845 629 13847
spec 13830 626 13848
+ 10453 620
+ 13850 1
= 13851 13630
imp 13852 89
all 13853
imp 13854 89
= 13797 13850
imp 13856 89
all 13857
imp 13858 89
+ 10794 846
= 13814 13860
imp 13861 89
all 13862
imp 13863 89
+ 13860 1
= 13865 5
imp 13866 89
all 13867
imp 13868 89
imp 13869 13828
imp 13864 13870
+ 625 618
spec 13845 13872 13847
spec 13871 629 13873
+ 10453 618
+ 13875 1
= 13876 13850
imp 13877 89
all 13878
imp 13879 89
= 13797 13875
imp 13881 89
all 13882
imp 13883 89
+ 10794 620
= 13814 13885
imp 13886 89
all 13887
imp 13888 89
+ 13885 1
= 13890 5
imp 13891 89
all 13892
imp 13893 89
imp 13894 13828
imp 13889 13895
+ 625 363
spec 13845 13897 13847
spec 13896 13872 13898
= 13846 13897
= 13796 1
imp 13901 13828
spec 110 13846 1738
spec 13902 13897 13903
= 1 13875
addS 625 112
law 13906
refl 13897
law 13908
subst 13905 13897 13846 13907 13909
mp 13900 13904 13910
mp 13884 13899 13911
+ 10453 1
= 13913 10453
imp 13914 89
all 13915
imp 13916 89
+ 10794 1
= 13918 10794
imp 13919 89
all 13920
imp 13921 89
+ 10794 5
= 13890 13923
imp 13924 89
all 13925
imp 13926 89
imp 5868 13927
imp 13922 13928
+ 13831 1
= 13930 13831
imp 13931 89
all 13932
imp 13933 89
+ 13831 17
+ 13935 1
+ 13831 5
= 13936 13937
imp 13938 89
all 13939
imp 13940 89
imp 108 13941
imp 13934 13942
all 13943
+ 11921 1
= 13945 112
imp 13946 89
all 13947
imp 13948 89
+ 11921 17
+ 13950 1
= 13951 135
imp 13952 89
all 13953
imp 13954 89
imp 108 13955
imp 13949 13956
all 13957
all 13958
spec 144 625 1738
spec 13959 625 13960
spec 13944 363 13961
spec 13929 618 13962
spec 92 625 1738
mp 13917 13963 13964
mp 624 13965 1738
mp 13880 13912 13966
mp 13859 13874 13967
+ 1086 1
= 13969 13630
imp 13970 89
all 13971
imp 13972 89
= 13851 1086
imp 13974 89
all 13975
imp 13976 89
= 13865 5795
imp 13978 89
all 13979
imp 13980 89
= 5796 5
imp 13982 89
all 13983
imp 13984 89
imp 13985 13869
imp 13981 13986
+ 13831 3025
+ 13988 1
= 13989 17
imp 13990 89
all 13991
imp 13992 89
= 13989 5
imp 13994 89
all 13995
imp 13996 89
imp 108 13997
imp 13993 13998
all 13999
spec 125 13872 1738
spec 14000 628 14001
spec 13987 629 14002
* 620 168
+ 14004 1
= 14005 1086
imp 14006 89
all 14007
imp 14008 89
= 13851 14004
imp 14010 89
all 14011
imp 14012 89
* 846 363
= 13865 14014
imp 14015 89
all 14016
imp 14017 89
+ 14014 1
= 14019 5
imp 14020 89
all 14021
imp 14022 89
imp 14023 13869
imp 14018 14024
* 618 6
spec 14000 14026 14001
spec 14025 628 14027
= 13872 14026
= 13850 1
imp 14030 13869
spec 110 13872 1738
spec 14031 14026 14032
= 1 14004
mulS 618 5
law 14035
refl 14026
law 14037
subst 14034 14026 13872 14036 14038
mp 14029 14033 14039
mp 14013 14028 14040
= 14019 1209
imp 14042 89
all 14043
imp 14044 89
imp 5026 14045
imp 10793 14046
= 3958 3025
imp 14048 89
all 14049
imp 14050 89
= 5806 3026
imp 14052 89
all 14053
imp 14054 89
imp 108 14055
imp 14051 14056
all 14057
= 2878 112
imp 14059 89
all 14060
imp 14061 89
* 2877 17
+ 14063 1
= 14064 148
imp 14065 89
all 14066
imp 14067 89
imp 108 14068
imp 14062 14069
all 14070
all 14071
spec 157 618 1738
spec 14072 618 14073
spec 14058 6 14074
spec 14047 1 14075
mp 10789 14076 10827
mp 186 14077 1738
mp 14009 14041 14078
mp 13977 14003 14079
= 629 629
spec 13971 17 1738
mp 14081 14082 13736
intro 14083
mp 13973 14080 14084
mp 13855 13968 14085
mp 13811 13849 14086
= 629 626
= 13630 1
imp 14089 13824
spec 110 629 1738
spec 14090 626 14091
= 1 13611
refl 626
law 14094
subst 14093 626 259 1738 14095
subst 14089 259 626 14096 1738
mp 14088 14092 14097
mp 13807 14087 14098
mp 13801 13802 14099
intro 14100
mp 186 14101 11103
intro 14102
dne 14103
intro 14104
intro 14105
intro 14106
gen 14107
gen 14108
gen 14109
gen 14110
gen 14111
gen 14112
mp 639 13795 14113
intro 14114
+ 5 250
= 14116 127
spec 3057 250 1738
* 5 488
+ 17 14119
= 14120 1
spec 5078 250 5079
subst 14121 251 127 13576 14122
mp 14117 14118 14123
intro 14124
mp 3059 1738 14125
intro 14126
gen 14127
mp 254 13571 14128
intro 14129
dne 14130
intro 14131
gen 14132
gen 14133
gen 14134
gen 14135
mp 617 14115 14136
intro 14137
s 6756
* 14139 1
* 12849 17
s 14141
= 14140 14142
imp 14143 89
all 14144
imp 14145 89
imp 950 14146
all 14147
imp 14148 89
all 14149
imp 204 432
imp 309 14151
all 14152
* 6 572
s 14154
* 14155 1
* 11528 17
s 14157
= 14156 14158
imp 14159 89
all 14160
imp 14161 89
imp 483 14162
all 14163
imp 14164 89
all 14165
imp 14166 89
imp 14153 14167
imp 424 14168
spec 502 17 1738
spec 14169 5 14170
mp 553 14171 1738
mp 560 14172 1738
+ 12854 112
= 5 14174
imp 14175 89
all 14176
imp 14177 89
imp 14178 89
imp 13434 14179
imp 14180 89
imp 756 12530
imp 740 14182
all 14183
all 14184
imp 14185 89
imp 14181 14186
imp 14187 89
imp 14188 89
all 14189
imp 14190 89
s 13573
* 487 259
+ 14193 17
* 14192 14194
+ 259 14195
= 14196 522
imp 14197 89
all 14198
imp 14199 89
imp 14200 89
imp 520 14201
imp 14202 89
* 12880 112
s 14204
* 12879 579
+ 14206 127
* 14205 14207
+ 579 14208
= 14209 581
imp 14210 89
all 14211
imp 14212 89
imp 14213 89
imp 578 14214
imp 14215 89
imp 588 14216
imp 571 14217
all 14218
all 14219
imp 14220 89
imp 14203 14221
imp 14222 89
s 382
* 244 127
+ 14225 5
* 14224 14226
+ 127 14227
spec 14189 14228 1738
= 25 487
imp 14230 89
all 14231
imp 14232 89
imp 121 8910
spec 175 5 1738
spec 14234 244 14235
= 128 487
imp 14237 89
all 14238
imp 14239 89
= 25 127
imp 14241 89
all 14242
imp 14243 89
imp 1752 121
imp 6678 14245
imp 108 692
imp 8925 14247
all 14248
spec 125 5 1738
spec 14249 112 14250
spec 14246 244 14251
mp 14244 14252 1738
+ 5131 1
= 14254 487
imp 14255 89
all 14256
imp 14257 89
= 128 5131
imp 14259 89
all 14260
imp 14261 89
* 51 259
= 1285 14263
imp 14264 89
all 14265
imp 14266 89
+ 14263 1
= 14268 5
imp 14269 89
all 14270
imp 14271 89
imp 14272 1752
imp 14267 14273
spec 4747 5055 4748
spec 14274 244 14275
= 112 5055
spec 4752 5055 4753
= 1 5131
spec 56 112 1738
refl 5055
law 14281
subst 14279 5055 112 14280 14282
mp 14277 14278 14283
mp 14262 14276 14284
= 14268 625
imp 14286 89
all 14287
imp 14288 89
imp 1752 14289
imp 6638 14290
= 296 620
imp 14292 89
all 14293
imp 14294 89
+ 5044 1
= 14296 1086
imp 14297 89
all 14298
imp 14299 89
imp 108 14300
imp 14295 14301
all 14302
= 14296 148
imp 14304 89
all 14305
imp 14306 89
imp 108 14307
imp 553 14308
all 14309
all 14310
spec 157 51 1738
spec 14311 168 14312
spec 14303 112 14313
spec 14291 112 14314
spec 300 17 1738
mp 6634 14315 14316
mp 5946 14317 5991
mp 14258 14285 14318
mp 14240 14253 14319
mp 14233 14236 14320
mp 520 1738 14321
* 1 14226
+ 14323 127
* 14324 245
+ 14325 5
= 14228 14326
spec 14198 14324 1738
s 530
* 14329 14194
+ 259 14330
* 1 14194
+ 14332 259
* 14333 488
+ 14334 17
= 14331 14335
s 13435
* 12848 572
+ 14338 5
* 14337 14339
+ 572 14340
* 1 14339
+ 14342 572
* 14343 12849
+ 14344 5
= 14341 14345
all 14346
s 13458
* 12879 17
+ 14349 5
* 14348 14350
+ 17 14351
* 1 14350
+ 14353 17
* 14354 12880
+ 14355 5
= 14352 14356
all 14357
all 14358
spec 515 244 1738
spec 14359 127 14360
spec 14347 5 14361
spec 14336 1 14362
mp 14327 14328 14363
intro 14364
mp 14200 14322 14365
intro 14366
mp 14203 1738 14367
= 13513 14208
imp 14369 89
all 14370
imp 14371 89
* 12083 1
= 14373 5
imp 14374 89
all 14375
imp 14376 89
+ 747 5
= 14378 12120
imp 14379 89
all 14380
imp 14381 89
imp 14382 89
imp 12119 14383
imp 14384 89
imp 14377 14385
imp 12127 14386
+ 14338 112
* 14142 14388
= 169 12129
imp 14390 89
all 14391
imp 14392 89
+ 12134 17
= 780 14394
imp 14395 89
all 14396
imp 14397 89
imp 14398 89
imp 14393 14399
imp 14400 89
* 12129 1
= 14402 5
imp 14403 89
all 14404
imp 14405 89
+ 780 5
= 14407 14394
imp 14408 89
all 14409
imp 14410 89
imp 14411 89
imp 14393 14412
imp 14413 89
imp 14406 14414
imp 14401 14415
all 14416
= 169 12635
imp 14418 89
all 14419
imp 14420 89
+ 12640 17
= 1762 14422
imp 14423 89
all 14424
imp 14425 89
imp 14426 89
imp 14421 14427
imp 14428 89
* 12635 1
= 14430 5
imp 14431 89
all 14432
imp 14433 89
+ 1762 5
= 14435 14422
imp 14436 89
all 14437
imp 14438 89
imp 14439 89
imp 14421 14440
imp 14441 89
imp 14434 14442
imp 14429 14443
all 14444
all 14445
= 1306 522
imp 14447 89
all 14448
imp 14449 89
imp 14450 89
imp 520 14451
imp 14452 89
+ 1306 5
= 14454 522
imp 14455 89
all 14456
imp 14457 89
imp 14458 89
imp 520 14459
imp 14460 89
imp 534 14461
imp 14453 14462
all 14463
all 14464
all 14465
spec 548 572 1738
spec 14466 259 14467
spec 14446 5 14468
spec 14417 1 14469
spec 14387 14389 14470
mp 588 14471 1738
= 13513 14205
imp 14473 89
all 14474
imp 14475 89
* 846 579
s 14477
* 14478 127
s 14479
= 14373 14480
imp 14481 89
all 14482
imp 14483 89
* 14480 5
= 14373 14485
imp 14486 89
all 14487
imp 14488 89
imp 14484 14489
= 14402 17
imp 14491 89
all 14492
imp 14493 89
= 14402 69
imp 14495 89
all 14496
imp 14497 89
imp 14494 14498
all 14499
spec 329 14139 1738
spec 14500 14142 14501
spec 14490 14388 14502
* 6 579
s 14504
* 14505 1
= 14506 14480
imp 14507 89
all 14508
imp 14509 89
imp 1340 14510
spec 14511 5 1738
mp 571 14512 1738
mp 14476 14503 14513
mp 14372 14472 14514
intro 14515
intro 14516
gen 14517
gen 14518
mp 14220 14368 14519
intro 14520
mp 14223 14229 14521
intro 14522
mp 14191 1738 14523
intro 14524
gen 14525
mp 14150 14173 14526
intro 14527
dne 14528
intro 14529
intro 14530
intro 14531
gen 14532
gen 14533
gen 14534
gen 14535
mp 612 14138 14536
intro 14537
mp 520 1738 1738
intro 14539
intro 14540
mp 528 1738 14541
intro 14542
dne 14543
mp 520 1738 14544
mp 526 1738 1738
intro 14546
intro 14547
mp 528 1738 14548
intro 14549
dne 14550
= 2682 14174
imp 14552 89
all 14553
imp 14554 89
= 13435 17
imp 14556 89
all 14557
+ 12885 127
= 3136 14559
imp 14560 89
all 14561
imp 14562 89
* 8 12849
+ 14564 112
= 2682 14565
spec 14561 8 1738
* 18 12880
+ 14568 127
= 3671 14569
* 5 12849
+ 14571 112
= 1 579
refl 572
law 14574
subst 14573 572 14572 1738 14575
* 17 12880
+ 14577 127
+ 14578 1
= 14579 14569
* 12880 5
= 1 14581
refl 13435
law 14583
subst 14582 13435 17 1738 14584
subst 1510 17 13435 14585 4941
+ 14578 14581
= 14587 1
* 127 259
* 1 14589
* 5 14589
+ 260 112
+ 14591 14592
+ 5 14593
+ 4541 14594
+ 14590 14595
+ 1 14596
= 1 14569
= 14569 1
+ 14591 260
+ 5 14600
+ 4541 14601
+ 14590 14602
+ 1 14603
+ 14604 112
* 259 572
* 5 14606
* 17 14606
+ 14608 10368
+ 17 14609
+ 992 14610
+ 14607 14611
+ 5 14612
+ 14613 127
= 14614 1
+ 14603 112
+ 1 14616
+ 14612 127
+ 5 14618
= 14619 8
= 14618 1
+ 14602 112
+ 14590 14622
+ 14611 127
+ 14607 14624
+ 14607 1
= 14625 14626
= 14624 1
+ 14601 112
+ 4541 14629
+ 14610 127
+ 992 14631
= 14632 4757
= 14631 1
+ 14600 112
+ 5 14635
+ 14609 127
+ 17 14637
= 14638 25
+ 14609 1
+ 10368 1
+ 14608 14641
= 14640 14642
* 572 579
* 112 14644
+ 14645 5
+ 14646 1
+ 14645 8
= 14647 14648
all 14649
spec 23 14591 1738
spec 14650 260 14651
spec 14643 112 14652
refl 14636
law 14654
subst 14639 14635 14593 14653 14655
+ 14610 1
+ 17 14640
= 14657 14658
spec 3705 14600 3706
spec 14659 112 14660
subst 14634 14636 14594 14656 14661
refl 14630
law 14663
subst 14633 14629 14594 14662 14664
+ 14611 1
+ 992 14657
= 14666 14667
+ 4723 5
+ 14669 1
+ 4723 8
= 14670 14671
all 14672
spec 23 4541 1738
spec 14673 14601 14674
spec 14668 112 14675
subst 14628 14630 14595 14665 14676
refl 14623
law 14678
subst 14627 14622 14595 14677 14679
+ 14612 1
+ 14607 14666
= 14681 14682
* 17 14644
+ 14684 5
+ 14685 1
+ 14684 8
= 14686 14687
all 14688
spec 23 14590 1738
spec 14689 14602 14690
spec 14683 112 14691
subst 14621 14623 14596 14680 14692
refl 14617
law 14694
subst 14620 14616 14596 14693 14695
+ 14613 1
+ 5 14681
= 14697 14698
spec 23 1 1738
spec 22 14603 14700
spec 14699 112 14701
subst 14615 14617 14597 14696 14702
= 14569 2746
= 14568 1
+ 14589 259
+ 51 14706
* 13 14707
+ 14606 572
+ 51 14709
* 3665 14710
= 14711 1
+ 14590 4541
+ 1 14713
+ 14714 14601
+ 14607 992
+ 5 14716
+ 14717 14610
= 14718 1
+ 14713 14601
+ 1 14720
+ 14716 14610
+ 5 14722
= 14723 8
+ 14716 1
+ 14607 4757
= 14725 14726
spec 14689 4541 14690
spec 14727 14601 14728
refl 14721
law 14730
subst 14724 14720 14603 14729 14731
+ 14717 1
+ 5 14725
= 14733 14734
spec 22 14713 14700
spec 14735 14601 14736
subst 14719 14721 14604 14732 14737
* 1 14707
* 5 14707
+ 14739 14740
* 5 14710
* 17 14710
+ 14742 14743
= 14744 1
+ 14714 14740
+ 14717 14743
= 14747 14733
= 14743 1
* 5 14706
+ 1682 14750
* 17 14709
+ 7946 14752
= 14753 1
+ 5 14750
+ 17 14752
= 14756 25
+ 14606 1
* 17 14758
+ 14608 70
= 14759 14760
* 112 8
+ 148 318
= 14762 14763
all 14764
spec 74 5 1738
spec 14765 14589 14766
spec 14761 259 14767
refl 14755
law 14769
subst 14757 14750 14600 14768 14770
+ 1 14752
= 14753 14772
refl 14751
law 14774
subst 14773 1682 5 9777 14775
subst 14754 14755 14601 14771 14776
= 7941 7947
spec 14765 51 14766
spec 14778 14706 14779
subst 14749 14751 14601 14777 14780
refl 14746
law 14782
subst 14748 14740 14601 14781 14783
+ 1 14743
= 14744 14785
= 14742 1
* 1 14706
+ 52 14788
* 5 14709
+ 1682 14790
= 14791 1
+ 1 14788
+ 5 14790
= 14794 8
* 5 14758
+ 14607 59
= 14796 14797
spec 74 1 1738
spec 73 14589 14799
spec 14798 259 14800
refl 14793
law 14802
subst 14795 14788 14713 14801 14803
+ 1 14790
= 14791 14805
spec 53 1 1738
refl 14789
law 14808
subst 14806 52 1 14807 14809
subst 14792 14793 14714 14804 14810
* 5 296
+ 1682 59
= 14812 14813
spec 73 51 14799
spec 14814 14706 14815
subst 14787 14789 14714 14811 14816
refl 14741
law 14818
subst 14786 14739 14714 14817 14819
subst 14745 14746 14715 14784 14820
* 3665 1
+ 59 70
= 14822 14823
spec 80 1 1738
spec 79 5 14825
spec 14824 14707 14826
subst 14712 14741 14715 14821 14827
subst 14712 14715 14604 14738 14828
* 13 12849
* 3665 12880
= 14831 14822
= 12880 1
+ 14706 51
+ 14709 51
= 14835 1
+ 51 259
+ 14589 14837
+ 14606 296
+ 51 14758
= 14839 14840
+ 14644 8
+ 14644 1
+ 5 14843
= 14842 14844
all 14845
spec 34 14589 1738
spec 14846 51 14847
spec 14841 259 14848
+ 14589 10032
+ 572 51
+ 14606 14851
= 14852 14758
+ 1 572
= 1341 14854
spec 15 259 1738
spec 14855 51 14856
refl 14850
law 14858
subst 14853 10032 14837 14857 14859
+ 14709 1
+ 14606 1341
= 14861 14862
+ 14644 5
+ 14864 1
= 14865 14842
all 14866
spec 23 14589 1738
spec 14867 259 14868
spec 14863 51 14869
subst 14836 14850 14838 14860 14870
subst 14836 14838 14707 14849 14871
s 14706
= 1 14835
+ 14706 0
s 14875
+ 14709 0
s 14877
= 14878 193
add0 14706
law 14880
refl 14876
law 14882
subst 14879 14875 14706 14881 14883
addS 14706 0
law 14885
subst 14836 14876 14873 14884 14886
refl 14834
law 14888
subst 14874 14834 14873 14887 14889
= 12880 193
= 12879 1
* 5721 259
* 14837 572
= 14894 1
+ 259 14589
spec 14855 14589 14856
+ 14263 14589
* 51 572
+ 14899 14606
+ 1 14606
= 14900 14901
spec 56 259 1738
refl 14898
law 14904
subst 14902 14263 259 14903 14905
* 14837 1
+ 55 5214
= 14907 14908
spec 5745 127 5746
spec 14909 259 14910
subst 14895 14898 14896 14906 14911
subst 14895 14896 14706 14897 14912
= 12879 4597
= 620 1
= 1 10032
= 10032 1
= 9704 193
add0 127
law 14919
refl 5758
law 14921
subst 14918 5757 127 14920 14922
addS 127 0
law 14924
subst 14917 5758 618 14923 14925
refl 2782
law 14927
subst 14916 2782 618 14926 14928
subst 14915 2782 5721 10035 14929
refl 12848
law 14931
subst 14914 618 5721 14930 14932
subst 14892 14893 14706 14913 14933
refl 12849
law 14935
subst 14891 12848 14706 14934 14936
subst 14833 14873 14834 14890 14937
subst 14833 14834 14707 14872 14938
refl 14830
law 14940
subst 14832 12849 14707 14939 14941
= 14568 12885
spec 5078 1 5079
refl 14564
law 14945
subst 14943 8 13 14944 14946
subst 14705 14830 14708 14942 14947
subst 14705 14708 14604 14829 14948
refl 14565
law 14950
subst 14704 14564 14604 14949 14951
subst 14599 14605 14597 14703 14952
subst 14598 14565 14597 14953 14951
+ 14594 14714
+ 10368 127
+ 14608 14956
+ 17 14957
+ 14958 14717
= 14959 1
+ 4541 14593
+ 14590 14961
+ 1 14962
+ 5 14963
+ 992 14957
+ 14607 14965
+ 5 14966
+ 17 14967
= 14968 1
+ 5 14962
+ 1 14970
+ 17 14966
+ 5 14972
= 14973 8
= 14972 1
+ 5 14961
+ 14590 14976
+ 17 14965
+ 14607 14978
= 14979 14626
+ 17 4757
+ 992 25
= 14981 14982
spec 3690 4541 3691
spec 14983 14593 14984
refl 14977
law 14986
subst 14980 14976 14595 14985 14987
+ 17 14626
+ 14607 25
= 14989 14990
spec 3690 14590 3691
spec 14991 14961 14992
subst 14975 14977 14596 14988 14993
refl 14971
law 14995
subst 14974 14970 14596 14994 14996
spec 3690 1 3691
spec 32 14962 14998
subst 14969 14971 14597 14997 14999
+ 14593 14714
+ 5 15001
+ 14957 14717
+ 17 15003
= 15004 25
= 15003 1
+ 4541 14592
+ 14590 15007
+ 1 15008
+ 14591 15009
+ 992 14956
+ 14607 15011
+ 5 15012
+ 14608 15013
= 15014 1
+ 14591 15008
+ 1 15016
+ 14608 15012
+ 5 15018
= 15019 8
= 15018 1
+ 14591 15007
+ 14590 15022
+ 14608 15011
+ 14607 15024
= 15025 14626
+ 14608 4757
+ 14608 1
+ 992 15028
= 15027 15029
+ 14645 1
+ 5 15031
= 14648 15032
all 15033
spec 34 14591 1738
spec 15034 4541 15035
spec 15030 14592 15036
refl 15023
law 15038
subst 15026 15022 14961 15037 15039
+ 14608 14626
+ 14607 15028
= 15041 15042
spec 15034 14590 15035
spec 15043 15007 15044
subst 15021 15023 14962 15040 15045
refl 15017
law 15047
subst 15020 15016 14962 15046 15048
+ 14608 8
+ 5 15028
= 15050 15051
spec 15034 1 15035
spec 15052 15008 15053
subst 15015 15017 14963 15049 15054
+ 14592 14714
+ 14591 15056
+ 14956 14717
+ 14608 15058
= 15059 15028
= 15058 1
+ 4541 112
+ 14590 15062
+ 1 15063
+ 260 15064
+ 992 127
+ 14607 15066
+ 5 15067
+ 10368 15068
= 15069 1
+ 260 15063
+ 1 15071
+ 10368 15067
+ 5 15073
= 15074 8
= 15073 1
+ 260 15062
+ 14590 15077
+ 10368 15066
+ 14607 15079
= 15080 14626
+ 10368 4757
+ 992 14641
= 15082 15083
+ 11157 8
+ 11157 1
+ 5 15086
= 15085 15087
all 15088
spec 34 260 1738
spec 15089 4541 15090
spec 15084 112 15091
refl 15078
law 15093
subst 15081 15077 15007 15092 15094
+ 10368 14626
+ 14607 14641
= 15096 15097
spec 15089 14590 15090
spec 15098 15062 15099
subst 15076 15078 15008 15095 15100
refl 15072
law 15102
subst 15075 15071 15008 15101 15103
+ 10368 8
+ 5 14641
= 15105 15106
spec 15089 1 15090
spec 15107 15063 15108
subst 15070 15072 15009 15104 15109
+ 112 14714
+ 260 15111
+ 127 14717
+ 10368 15113
= 15114 14641
= 15113 1
+ 112 14713
+ 1 15117
+ 127 14716
+ 5 15119
= 15120 8
= 15119 1
+ 112 4541
+ 14590 15123
+ 127 992
+ 14607 15125
= 15126 14626
spec 2747 4541 2748
refl 15124
law 15129
subst 15127 15123 15062 15128 15130
+ 127 14626
+ 14607 128
= 15132 15133
spec 2759 14590 2760
spec 15134 4541 15135
subst 15122 15124 15063 15131 15136
refl 15118
law 15138
subst 15121 15117 15063 15137 15139
spec 2759 1 2760
spec 2775 14713 15141
subst 15116 15118 15064 15140 15142
refl 15112
law 15144
subst 15115 15111 15064 15143 15145
+ 14956 1
+ 10368 128
= 15147 15148
+ 11157 5
+ 15150 1
= 15151 15085
all 15152
spec 23 260 1738
spec 15153 112 15154
spec 15149 14714 15155
subst 15061 15112 15065 15146 15156
subst 15061 15065 15009 15110 15157
refl 15057
law 15159
subst 15060 15056 15009 15158 15160
+ 14957 1
+ 14608 15147
= 15162 15163
spec 14650 14592 14651
spec 15164 14714 15165
subst 15006 15057 15010 15161 15166
subst 15006 15010 14963 15055 15167
refl 15002
law 15169
subst 15005 15001 14963 15168 15170
+ 14958 1
+ 17 15162
= 15172 15173
spec 3705 14593 3706
spec 15174 14714 15175
subst 14960 15002 14964 15171 15176
subst 14960 14964 14597 15000 15177
+ 14594 13435
+ 14958 14581
= 15180 15172
= 14581 1
* 14707 1
* 14710 5
= 15184 1
* 14706 1
+ 55 15186
* 14709 5
+ 225 15188
= 15189 1
+ 1 15186
+ 5 15188
= 15192 8
= 15188 1
* 14589 1
+ 15195 5214
* 14606 5
+ 15197 5152
= 15198 1
+ 14590 5214
+ 14607 5152
= 15201 14626
= 7484 4597
spec 66 259 1738
spec 15203 1 15204
refl 15200
law 15206
subst 15202 5214 4541 15205 15207
+ 1 5152
= 15198 15209
= 15197 1
* 127 4541
* 259 992
= 15213 1
* 5580 259
* 260 1
* 5 5214
= 15216 15217
spec 85 127 9939
spec 15218 259 15219
* 5579 259
* 5797 572
= 15222 4597
spec 5215 1 5216
refl 15221
law 15225
subst 15223 5579 5580 15224 15226
= 1 15222
* 5152 1
* 572 59
= 15229 15230
all 15231
spec 86 127 1738
spec 15232 1 15233
spec 9952 259 15234
subst 15228 15221 15212 15235 15226
subst 15214 15221 15215 15227 15236
subst 15214 15215 14590 15220 15237
* 127 5214
* 259 5152
= 15240 5214
refl 15239
law 15242
subst 15241 5214 4541 15205 15243
* 14606 1
* 259 7484
= 15245 15246
spec 15232 259 15233
spec 15247 1 15248
subst 15211 15239 15212 15244 15249
subst 15211 15212 14590 15238 15250
refl 15196
law 15252
subst 15210 15195 14590 15251 15253
subst 15199 15200 14713 15208 15254
* 14709 1
+ 15245 7484
= 15256 15257
* 14864 1
* 14644 1
+ 15260 59
= 15259 15261
all 15262
spec 80 14589 1738
spec 15263 259 15264
spec 15258 1 15265
subst 15194 15196 14713 15255 15266
refl 15191
law 15268
subst 15193 15186 14713 15267 15269
+ 1 15188
= 15189 15271
spec 56 1 1738
refl 15187
law 15274
subst 15272 55 1 15273 15275
subst 15190 15191 14714 15270 15276
* 14710 1
+ 55 15256
= 15278 15279
spec 5745 14706 5746
spec 15280 1 15281
subst 15185 15187 14714 15277 15282
= 14581 64
subst 15284 12849 14707 14939 14584
subst 15182 15183 14714 15283 15285
refl 15179
law 15287
subst 15181 13435 14714 15286 15288
+ 1 14581
= 14587 15290
= 14578 1
= 14578 2746
= 14577 1
= 14577 70
refl 14571
law 15296
subst 15295 12849 14707 14939 15297
subst 15294 14740 14601 14781 15298
refl 14572
law 15300
subst 15293 14571 14601 15299 15301
subst 15292 14629 14594 14662 15302
+ 14572 13435
refl 15304
law 15305
subst 15291 14572 14594 15303 15306
subst 14588 15179 14955 15289 15307
subst 14588 14955 14597 15178 15308
subst 14588 14597 14565 14954 15309
subst 14580 13435 17 14586 15310
subst 14570 14572 572 14576 15311
mp 14566 14567 15312
intro 15313
mp 14563 1738 15314
intro 15315
gen 15316
mp 14558 1738 15317
intro 15318
dne 15319
mp 14555 1738 15320
intro 15321
gen 15322
mp 525 14551 15323
intro 15324
dne 15325
mp 539 14545 15326
intro 15327
intro 15328
intro 15329
gen 15330
gen 15331
gen 15332
gen 15333
gen 15334
mp 549 14538 15335
intro 15336
* 723 1553
+ 112 15338
= 15339 1
* 1 5566
* 1 8059
* 112 112
* 17 15343
* 1 15344
+ 17 8059
+ 5 15346
+ 15345 15347
+ 15342 15348
+ 15341 15349
+ 64 15350
* 5 1553
+ 15352 112
* 15353 618
+ 15354 17
= 1 15355
= 15355 1
+ 15345 15346
+ 15342 15358
+ 15341 15359
+ 64 15360
+ 15361 5
* 5 5571
* 112 127
* 5 15364
* 127 127
* 112 15366
* 5 15367
+ 112 15364
+ 15368 15369
+ 15365 15370
+ 15363 15371
+ 8049 15372
+ 15373 17
= 15374 1
+ 15360 5
+ 64 15376
+ 15372 17
+ 8049 15378
= 15379 8058
= 15378 1
+ 15359 5
+ 15341 15382
+ 15371 17
+ 15363 15384
+ 15363 1
= 15385 15386
= 15384 1
+ 15358 5
+ 15342 15389
+ 15370 17
+ 15365 15391
+ 15365 1
= 15392 15393
= 15391 1
+ 15346 5
+ 15345 15396
+ 15369 17
+ 15368 15398
+ 15368 1
= 15399 15400
= 15398 1
+ 5 8059
+ 17 15403
+ 112 25
= 15405 3702
spec 2776 5 2777
spec 15406 8059 15407
+ 8059 5
+ 17 15409
+ 15364 17
+ 112 15411
= 15412 113
+ 15364 1
+ 1 15364
= 15414 15415
spec 15 8059 1738
spec 15416 5 15417
refl 15410
law 15419
subst 15413 15409 15403 15418 15420
+ 15369 1
+ 112 15414
= 15422 15423
spec 2795 8059 2796
spec 15424 5 15425
subst 15402 15410 15404 15421 15426
subst 15402 15404 15347 15408 15427
refl 15397
law 15429
subst 15401 15396 15347 15428 15430
+ 15370 1
+ 15368 15422
= 15432 15433
* 259 259
* 127 15435
* 17 15436
+ 15437 5
+ 15438 1
+ 15437 8
= 15439 15440
all 15441
spec 23 15345 1738
spec 15442 15346 15443
spec 15434 5 15444
subst 15395 15397 15348 15431 15445
refl 15390
law 15447
subst 15394 15389 15348 15446 15448
+ 15371 1
+ 15365 15432
= 15450 15451
* 17 14589
+ 15453 5
+ 15454 1
+ 15453 8
= 15455 15456
all 15457
spec 23 15342 1738
spec 15458 15358 15459
spec 15452 5 15460
subst 15388 15390 15349 15449 15461
refl 15383
law 15463
subst 15387 15382 15349 15462 15464
+ 15372 1
+ 15363 15450
= 15466 15467
* 17 854
+ 15469 5
+ 15470 1
+ 15469 8
= 15471 15472
all 15473
spec 23 15341 1738
spec 15474 15359 15475
spec 15468 5 15476
subst 15381 15383 15350 15465 15477
refl 15377
law 15479
subst 15380 15376 15350 15478 15480
+ 15373 1
+ 8049 15466
= 15482 15483
+ 15409 1
+ 8059 8
= 15485 15486
all 15487
spec 23 64 1738
spec 15488 15360 15489
spec 15484 5 15490
subst 15375 15377 15351 15481 15491
= 15355 42
= 15354 1
+ 15342 17
+ 64 15495
* 15496 2721
+ 15365 112
+ 8049 15498
* 15499 5721
= 15500 1
+ 64 15341
+ 15502 15359
+ 8049 15363
+ 15504 1
+ 8049 15386
= 15505 15506
spec 15488 15341 15489
spec 15507 15359 15508
* 64 2721
* 15495 2721
+ 15510 15511
* 8049 5721
* 15498 5721
+ 15513 15514
= 15515 1
+ 15502 15511
+ 15504 15514
= 15518 15505
= 15514 1
+ 15342 15345
+ 15521 15346
+ 15365 15368
+ 15523 1
+ 15365 15400
= 15524 15525
spec 15458 15345 15459
spec 15526 15346 15527
* 15342 2721
* 17 2721
+ 15529 15530
* 15365 5721
* 112 5721
+ 15532 15533
= 15534 1
+ 15521 15530
+ 15523 15533
= 15537 15524
= 15533 1
+ 7946 8059
+ 4323 15364
= 15541 15415
refl 15540
law 15543
subst 15542 7946 17 7958 15544
spec 7963 112 7969
subst 15539 15540 15346 15545 15546
refl 15536
law 15548
subst 15538 15530 15346 15547 15549
+ 1 15533
= 15534 15551
= 15532 1
* 15342 51
* 15342 112
+ 15554 15555
* 15365 51
* 15365 127
+ 15557 15558
= 15559 1
+ 15342 15555
+ 15365 15558
= 15562 15393
= 15558 1
* 8059 112
* 1 15565
* 15364 127
* 5 15567
= 15568 59
* 15364 1
* 112 5579
= 15570 15571
all 9949
spec 86 17 1738
spec 15573 112 15574
spec 15572 112 15575
refl 15566
law 15577
subst 15569 15565 15344 15576 15578
* 15365 1
* 5 15570
= 15580 15581
spec 85 8059 9939
spec 15582 112 15583
subst 15564 15566 15345 15579 15584
refl 15561
law 15586
subst 15563 15555 15345 15585 15587
+ 1 15558
= 15559 15589
spec 53 15342 1738
refl 15556
law 15592
subst 15590 15554 15342 15591 15593
subst 15560 15561 15521 15588 15594
* 15365 296
+ 15557 15580
= 15596 15597
* 15453 8
* 15453 5
* 15453 1
+ 15600 15601
= 15599 15602
all 15603
spec 74 15342 1738
spec 15604 51 15605
spec 15598 112 15606
subst 15553 15556 15521 15595 15607
refl 15531
law 15609
subst 15552 15529 15521 15608 15610
subst 15535 15536 15522 15550 15611
* 15498 1
+ 15580 318
= 15613 15614
* 15454 1
+ 15601 59
= 15616 15617
all 15618
spec 80 15342 1738
spec 15619 17 15620
spec 15615 2721 15621
subst 15520 15531 15522 15612 15622
subst 15520 15522 15359 15528 15623
refl 15517
law 15625
subst 15519 15511 15359 15624 15626
+ 1 15514
= 15515 15628
= 15513 1
* 64 51
* 64 112
+ 15631 15632
* 8049 51
* 8049 127
+ 15634 15635
= 15636 1
+ 64 15632
+ 8049 15635
= 15639 8058
* 8049 1
* 5 70
= 15641 15642
spec 85 5 9939
spec 15643 112 15644
refl 15638
law 15646
subst 15640 15632 15341 15645 15647
+ 1 15635
= 15636 15649
spec 53 64 1738
refl 15633
law 15652
subst 15650 15631 64 15651 15653
subst 15637 15638 15502 15648 15654
* 8049 296
+ 15634 15641
= 15656 15657
* 8059 8
* 8059 5
* 8059 1
+ 15660 15661
= 15659 15662
all 15663
spec 74 64 1738
spec 15664 51 15665
spec 15658 112 15666
subst 15630 15633 15502 15655 15667
refl 15512
law 15669
subst 15629 15510 15502 15668 15670
subst 15516 15517 15503 15627 15671
* 15499 1
+ 15641 15613
= 15673 15674
* 15409 1
+ 15661 59
= 15676 15677
all 15678
spec 80 64 1738
spec 15679 15495 15680
spec 15675 2721 15681
subst 15501 15512 15503 15672 15682
subst 15501 15503 15361 15509 15683
* 15496 363
* 15499 618
= 15686 15673
refl 15685
law 15688
subst 15687 363 2721 5771 15689
* 1 618
= 15354 15691
= 15353 1
+ 64 15342
+ 15694 17
+ 8049 15365
+ 15696 1
+ 8049 15393
= 15697 15698
spec 15488 15342 15489
spec 15699 17 15700
= 15353 3671
= 15352 1
* 1 15403
* 5 25
+ 8049 59
= 15705 15706
spec 73 5 14799
spec 15707 8059 15708
= 15352 59
= 1553 1
= 1553 42
spec 5581 17 5582
refl 505
law 15714
subst 15712 413 8059 15713 15715
subst 15711 15409 15403 15418 15716
refl 508
law 15718
subst 15710 505 15403 15717 15719
subst 15703 15704 15694 15709 15720
refl 509
law 15722
subst 15702 508 15694 15721 15723
subst 15693 15695 15496 15701 15724
refl 510
law 15726
subst 15692 509 15496 15725 15727
subst 15494 15685 15497 15690 15728
subst 15494 15497 15361 15684 15729
refl 511
law 15731
subst 15493 510 15361 15730 15732
subst 15357 15362 15351 15492 15733
subst 15356 511 15351 15734 15732
+ 15345 15403
+ 15342 15736
+ 15341 15737
+ 64 15738
+ 17 15739
+ 17 15364
+ 15368 15741
+ 15365 15742
+ 15363 15743
+ 8049 15744
+ 112 15745
= 15746 1
+ 17 15738
+ 64 15748
+ 112 15744
+ 8049 15750
= 15751 8058
= 15750 1
+ 17 15737
+ 15341 15754
+ 112 15743
+ 15363 15756
= 15757 15386
= 15756 1
+ 17 15736
+ 15342 15760
+ 112 15742
+ 15365 15762
= 15763 15393
= 15762 1
+ 15345 15404
+ 112 15741
+ 15368 15767
= 15768 15400
refl 15766
law 15770
subst 15769 15404 15347 15408 15771
+ 112 15400
+ 15368 113
= 15773 15774
spec 2776 15345 2777
spec 15775 15403 15776
subst 15765 15766 15348 15772 15777
refl 15761
law 15779
subst 15764 15760 15348 15778 15780
+ 112 15393
+ 15365 113
= 15782 15783
spec 2776 15342 2777
spec 15784 15736 15785
subst 15759 15761 15349 15781 15786
refl 15755
law 15788
subst 15758 15754 15349 15787 15789
+ 112 15386
+ 15363 113
= 15791 15792
spec 2776 15341 2777
spec 15793 15737 15794
subst 15753 15755 15350 15790 15795
refl 15749
law 15797
subst 15752 15748 15350 15796 15798
+ 112 8058
+ 8049 113
= 15800 15801
spec 2776 64 2777
spec 15802 15738 15803
subst 15747 15749 15351 15799 15804
= 15339 113
= 15338 1
+ 1 1113
+ 51 15808
* 15809 15403
+ 5 5040
+ 51 15811
* 15812 15741
= 15813 1
+ 15341 15521
+ 64 15815
+ 15403 15816
+ 15363 15523
+ 8049 15818
+ 15741 15819
= 15820 1
+ 15345 8059
+ 15342 15822
+ 15341 15823
+ 64 15824
+ 5 15825
+ 15368 15364
+ 15365 15827
+ 15363 15828
+ 8049 15829
+ 17 15830
= 15831 1
+ 5 15824
+ 64 15833
+ 17 15829
+ 8049 15835
= 15836 8058
= 15835 1
+ 5 15823
+ 15341 15839
+ 17 15828
+ 15363 15841
= 15842 15386
= 15841 1
+ 5 15822
+ 15342 15845
+ 17 15827
+ 15365 15847
= 15848 15393
+ 17 15400
+ 15368 25
= 15850 15851
spec 3690 15345 3691
spec 15852 8059 15853
refl 15846
law 15855
subst 15849 15845 15736 15854 15856
+ 17 15393
+ 15365 25
= 15858 15859
spec 3690 15342 3691
spec 15860 15822 15861
subst 15844 15846 15737 15857 15862
refl 15840
law 15864
subst 15843 15839 15737 15863 15865
+ 17 15386
+ 15363 25
= 15867 15868
spec 3690 15341 3691
spec 15869 15823 15870
subst 15838 15840 15738 15866 15871
refl 15834
law 15873
subst 15837 15833 15738 15872 15874
+ 17 8058
+ 8049 25
= 15876 15877
spec 3690 64 3691
spec 15878 15824 15879
subst 15832 15834 15739 15875 15880
+ 8059 15816
+ 5 15882
+ 15364 15819
+ 17 15884
= 15885 25
= 15884 1
+ 8059 15815
+ 64 15888
+ 15364 15818
+ 8049 15890
= 15891 8058
= 15890 1
+ 8059 15521
+ 15341 15894
+ 15364 15523
+ 15363 15896
= 15897 15386
= 15896 1
+ 8059 15345
+ 15342 15900
+ 15364 15368
+ 15365 15902
= 15903 15393
spec 15416 15345 15417
refl 15901
law 15906
subst 15904 15900 15822 15905 15907
+ 15364 15393
+ 15365 15414
= 15909 15910
+ 14589 8
+ 14589 1
+ 5 15913
= 15912 15914
all 15915
spec 34 8059 1738
spec 15916 15342 15917
spec 15911 15345 15918
subst 15899 15901 15823 15908 15919
refl 15895
law 15921
subst 15898 15894 15823 15920 15922
+ 15364 15386
+ 15363 15414
= 15924 15925
spec 15916 15341 15917
spec 15926 15521 15927
subst 15893 15895 15824 15923 15928
refl 15889
law 15930
subst 15892 15888 15824 15929 15931
+ 15364 8058
+ 8049 15414
= 15933 15934
spec 15916 64 15917
spec 15935 15815 15936
subst 15887 15889 15825 15932 15937
refl 15883
law 15939
subst 15886 15882 15825 15938 15940
+ 15741 1
+ 17 15414
= 15942 15943
spec 3705 8059 3706
spec 15944 15816 15945
subst 15821 15883 15826 15941 15946
subst 15821 15826 15739 15881 15947
* 51 15403
* 15808 15403
+ 15949 15950
* 51 15741
* 15811 15741
+ 15952 15953
= 15954 1
+ 15403 15950
+ 15741 15953
= 15957 15942
= 15953 1
+ 15341 15345
+ 15694 15960
+ 15363 15368
+ 15696 15962
= 15963 1
+ 15342 15960
+ 64 15965
+ 15365 15962
+ 8049 15967
= 15968 8058
+ 15365 15386
+ 15363 15393
= 15970 15971
+ 15453 1
+ 5 15973
= 15456 15974
all 15975
spec 34 15342 1738
spec 15976 15341 15977
spec 15972 15345 15978
refl 15966
law 15980
subst 15969 15965 15815 15979 15981
spec 15699 15960 15700
subst 15964 15966 15816 15982 15983
* 1113 15403
+ 15704 15985
* 5 15741
* 5040 15741
+ 15987 15988
= 15989 1
+ 15694 15985
+ 15696 15988
= 15992 15697
= 15988 1
* 1113 5
* 1113 8059
+ 15995 15996
* 5040 17
* 5040 15364
+ 15998 15999
= 16000 1
+ 15341 15996
+ 15363 15999
= 16003 15386
= 15999 1
* 112 8059
* 1 16006
* 127 15364
* 5 16008
= 16009 59
= 16008 1
* 413 112
* 1552 127
= 16013 5580
refl 16012
law 16015
subst 16014 413 8059 15713 16016
= 1 16013
* 1552 1
* 127 318
= 16019 16020
spec 9953 17 9954
spec 16021 112 16022
subst 16018 16012 16006 16023 16016
subst 16011 16012 15565 16017 16024
subst 16011 15565 15344 15576 16025
refl 16007
law 16027
subst 16010 16006 15344 16026 16028
spec 9938 8059 9940
subst 16005 16007 15345 16029 16030
refl 16002
law 16032
subst 16004 15996 15345 16031 16033
+ 1 15999
= 16000 16035
= 15998 1
* 1 148
* 5 146
= 16039 59
refl 16038
law 16041
subst 16040 148 5566 5583 16042
spec 9938 5 9940
subst 16037 16038 15341 16043 16044
refl 15997
law 16046
subst 16036 15995 15341 16045 16047
subst 16001 16002 15960 16034 16048
* 5040 25
+ 15998 9936
= 16050 16051
* 5003 8
* 5003 5
* 5003 1
+ 16054 16055
= 16053 16056
all 16057
spec 74 1113 1738
spec 16058 5 16059
spec 16052 8059 16060
subst 15994 15997 15960 16049 16061
refl 15991
law 16063
subst 15993 15985 15960 16062 16064
+ 1 15988
= 15989 16066
refl 15986
law 16068
subst 16067 15704 15694 15709 16069
subst 15990 15991 15961 16065 16070
* 15811 1
+ 59 9936
= 16072 16073
spec 79 1113 14825
spec 16074 15403 16075
subst 15959 15986 15961 16071 16076
subst 15959 15961 15816 15984 16077
refl 15956
law 16079
subst 15958 15950 15816 16078 16080
+ 1 15953
= 15954 16082
= 15952 1
* 51 8059
+ 225 16085
* 51 15364
+ 5044 16087
= 16088 1
+ 5 16085
+ 17 16087
= 16091 25
spec 56 8059 1738
refl 16090
law 16094
subst 16092 16085 8059 16093 16095
+ 1 16087
= 16088 16097
refl 16086
law 16099
subst 16098 225 5 5100 16100
subst 16089 16090 15403 16096 16101
* 51 25
+ 5044 55
= 16103 16104
* 51 8
+ 225 55
= 16106 16107
all 16108
spec 74 51 1738
spec 16109 5 16110
spec 16105 8059 16111
subst 16084 16086 15403 16102 16112
refl 15951
law 16114
subst 16083 15949 15403 16113 16115
subst 15955 15956 15817 16081 16116
* 15812 1
+ 55 16072
= 16118 16119
spec 5745 15808 5746
spec 16120 15403 16121
subst 15814 15951 15817 16117 16122
subst 15814 15817 15739 15948 16123
* 15809 505
* 15812 1553
= 16126 16118
refl 16125
law 16128
subst 16127 505 15403 15717 16129
* 1 1553
= 15338 16131
= 723 1
+ 15808 51
+ 15811 51
= 16135 1
+ 51 1113
+ 1 16137
+ 5 296
+ 51 8
= 16139 16140
spec 34 1 1738
spec 33 51 16142
spec 16141 1113 16143
+ 1113 51
+ 1 16145
+ 5040 51
+ 5 16147
= 16148 8
+ 5040 1
+ 1 5040
= 16150 16151
spec 15 1113 1738
spec 16152 51 16153
refl 16146
law 16155
subst 16149 16145 16137 16154 16156
+ 15811 1
+ 5 16150
= 16158 16159
spec 22 1113 14700
spec 16160 51 16161
subst 16136 16146 16138 16157 16162
subst 16136 16138 15809 16144 16163
s 15808
= 1 16135
+ 15808 0
s 16167
+ 15811 0
s 16169
= 16170 193
add0 15808
law 16172
refl 16168
law 16174
subst 16171 16167 15808 16173 16175
addS 15808 0
law 16177
subst 16136 16168 16165 16176 16178
refl 16134
law 16180
subst 16166 16134 16165 16179 16181
= 723 193
= 625 1
* 2721 1
* 5721 5
= 16186 1
+ 55 318
+ 225 1562
= 16189 1
+ 1 318
+ 5 1562
= 16192 8
refl 16191
law 16194
subst 16193 318 1113 6014 16195
= 16189 6018
refl 16188
law 16198
subst 16197 55 1 15273 16199
subst 16190 16191 15808 16196 16200
spec 5741 1 5747
subst 16187 16188 15808 16201 16202
= 625 64
refl 368
law 16205
subst 16204 363 2721 5771 16206
subst 16184 16185 15808 16203 16207
refl 504
law 16209
subst 16183 368 15808 16208 16210
subst 16133 16165 16134 16182 16211
subst 16133 16134 15809 16164 16212
refl 506
law 16214
subst 16132 504 15809 16213 16215
subst 15807 16125 15810 16130 16216
subst 15807 15810 15739 16124 16217
refl 507
law 16219
subst 15806 506 15739 16218 16220
subst 15340 15740 15351 15805 16221
subst 15340 15351 511 15735 16222
gen 16223
gen 16224
gen 16225
gen 16226
mp 516 15337 16227
intro 16228
imp 483 14146
all 16230
imp 16231 89
all 16232
imp 16233 89
imp 204 16234
all 16235
spec 16235 1 1738
spec 92 1 1738
mp 92 16237 16238
intro 16239
imp 367 14146
all 16241
imp 16242 89
all 16243
imp 16244 89
imp 219 16245
imp 16235 16246
all 16247
= 7 0
imp 16249 89
all 16250
imp 16251 89
imp 16252 494
all 16253
imp 16254 89
all 16255
imp 16256 89
imp 97 16257
ind 16235
s 6691
* 16260 1
* 245 0
s 16262
= 16261 16263
imp 16264 89
all 16265
imp 16266 89
imp 16252 16267
all 16268
spec 16255 0 1738
imp 97 186
imp 243 16271
spec 8759 0 8760
spec 16272 1 16273
mp 16252 16274 1738
mp 97 16275 4233
mp 180 8750 16276
intro 16277
dne 16278
intro 16279
gen 16280
mp 16269 16270 16281
intro 16282
intro 16283
mp 16258 16259 16284
spec 13394 5 13395
mp 102 16286 13397
mp 219 16287 1738
mp 204 1738 16288
* 12880 17
s 16290
= 14156 16291
imp 16292 89
all 16293
imp 16294 89
imp 7057 16295
all 16296
imp 16297 89
all 16298
imp 16299 89
* 444 5
= 16301 14337
imp 16302 89
all 16303
imp 16304 89
imp 16305 89
all 16306
= 113 112
imp 16308 89
all 16309
imp 16310 89
* 574 5
= 16312 14348
imp 16313 89
all 16314
imp 16315 89
imp 16316 89
all 16317
imp 16318 89
imp 950 16319
imp 5946 16320
imp 12878 16321
imp 1266 16322
imp 6682 12924
imp 309 16324
all 16325
* 742 5
s 14373
= 16327 16328
imp 16329 89
all 16330
imp 16331 89
imp 16332 89
all 16333
imp 16334 89
imp 219 16335
imp 3059 16336
imp 16326 16337
imp 5252 16338
all 16339
= 59 747
imp 16341 89
all 16342
imp 16343 89
imp 428 16344
imp 309 16345
all 16346
* 775 5
* 12203 1
s 16349
= 16348 16350
imp 16351 89
all 16352
imp 16353 89
imp 16354 89
all 16355
imp 16356 89
imp 219 16357
imp 439 16358
imp 16347 16359
imp 3549 16360
all 16361
all 16362
spec 460 112 1738
spec 16363 17 16364
spec 16340 17 16365
spec 16323 5 16366
mp 424 16367 1738
mp 435 16368 1738
spec 92 17 1738
mp 16311 16369 16370
mp 797 16371 1738
* 14478 17
s 16373
= 14506 16374
imp 16375 89
all 16376
imp 16377 89
imp 7072 16378
all 16379
imp 16380 89
all 16381
imp 16382 89
= 7 846
imp 16384 89
all 16385
imp 16386 89
* 13145 1
* 13176 17
s 16389
= 16388 16390
imp 16391 89
all 16392
imp 16393 89
imp 16387 16394
all 16395
imp 16396 89
all 16397
imp 16398 89
* 127 16374
+ 16400 17
* 14478 16401
s 16402
= 14506 16403
imp 16404 89
all 16405
imp 16406 89
imp 7072 16407
all 16408
* 17 14337
+ 16410 1
spec 16397 16411 1738
* 775 1
= 16413 5
imp 16414 89
all 16415
imp 16416 89
s 14581
* 14205 16418
* 112 16418
+ 16420 5
* 12880 16421
s 16422
= 1 16403
* 14478 1
s 16425
* 127 16426
+ 16427 1
* 14478 16428
s 16429
* 14480 16426
= 16430 16431
* 13176 1
s 16433
* 5 16434
+ 16435 1
* 13176 16436
s 16437
* 13176 5
s 16439
* 16440 16434
= 16438 16441
all 16442
spec 471 12880 1738
spec 16443 112 16444
spec 16432 5 16445
refl 16423
law 16447
subst 16424 16423 16419 16446 16448
imp 6193 89
* 14480 16374
= 14506 16451
imp 16452 89
all 16453
imp 16454 89
* 13176 259
s 16456
= 16413 16457
imp 16458 89
all 16459
imp 16460 89
* 16457 5
= 16413 16462
imp 16463 89
all 16464
imp 16465 89
imp 16461 16466
= 14430 17
imp 16468 89
all 16469
imp 16470 89
= 14430 69
imp 16472 89
all 16473
imp 16474 89
imp 16471 16475
all 16476
* 193 572
s 16478
spec 329 16479 1738
spec 16477 14205 16480
spec 16467 16418 16481
= 16388 16457
imp 16483 89
all 16484
imp 16485 89
imp 1340 16486
spec 16487 1 1738
spec 210 1 1738
spec 209 127 16489
spec 332 1 1738
spec 331 127 16491
mp 7072 16492 1738
mp 1756 16490 16493
mp 16450 16494 1738
mp 1561 16488 16495
mp 14510 16482 16496
mp 16455 1738 16497
intro 16498
* 13176 112
s 16500
* 16457 16501
= 16388 16502
imp 16503 89
all 16504
imp 16505 89
subst 3538 1 127 1738 3837
* 846 747
s 16508
* 16509 1
= 16510 5
imp 16511 89
all 16512
imp 16513 89
* 16418 14205
= 1 16451
* 14480 1
* 1 14480
= 16517 16518
spec 66 14205 1738
spec 16519 16418 16520
refl 16419
law 16522
subst 16516 16419 16515 16521 16523
* 12173 1
= 16525 16374
imp 16526 89
all 16527
imp 16528 89
= 16510 16501
imp 16530 89
all 16531
imp 16532 89
* 16501 5
= 16510 16534
imp 16535 89
all 16536
imp 16537 89
imp 16533 16538
* 3025 780
s 16540
* 16541 1
= 16542 17
imp 16543 89
all 16544
imp 16545 89
= 16542 69
imp 16547 89
all 16548
imp 16549 89
imp 16546 16550
all 16551
spec 329 12144 1738
spec 16552 16418 16553
spec 16539 14205 16554
* 12144 17
= 16556 16418
spec 16527 17 1738
mp 16557 16558 1738
intro 16559
mp 16529 16555 16560
subst 16514 16515 16419 16524 16561
subst 16506 127 1 16507 16562
mp 16455 1738 16563
intro 16564
mp 16450 16499 16565
intro 16566
dne 16567
subst 16417 16419 16423 16449 16568
intro 16569
gen 16570
mp 16409 16412 16571
intro 16572
mp 16399 1738 16573
intro 16574
gen 16575
mp 16304 1738 16576
intro 16577
dne 16578
mp 16383 1738 16579
intro 16580
gen 16581
mp 16307 16372 16582
intro 16583
dne 16584
mp 16300 1738 16585
intro 16586
gen 16587
mp 16233 16289 16588
intro 16589
dne 16590
intro 16591
intro 16592
gen 16593
mp 16248 16285 16594
mp 16236 16240 16595
intro 16596
intro 16597
gen 16598
gen 16599
mp 503 16229 16600
intro 16601
* 17 5532
+ 16603 5
* 112 16604
s 16605
= 16606 1
* 17 17
* 5 16608
* 1 16609
+ 5750 8049
+ 16610 16611
+ 51 16612
s 413
* 16614 5532
= 1 16615
= 16615 1
+ 51 8049
+ 51 5750
* 16618 16619
+ 51 8059
* 16621 5567
= 16622 1
+ 16610 8049
+ 16619 16624
* 5 15344
+ 16626 8059
+ 5567 16627
= 16628 1
+ 5750 16624
+ 51 16630
+ 5566 16627
+ 51 16632
= 16633 296
+ 16626 1
+ 5566 16635
+ 5566 1
+ 16626 16637
= 16636 16638
+ 5571 8
+ 5 5572
= 16640 16641
all 16642
spec 34 5750 1738
spec 16643 16610 16644
spec 16639 8049 16645
refl 16631
law 16647
subst 16634 16630 16612 16646 16648
+ 5567 1
+ 51 16637
= 16650 16651
+ 3647 1
= 16653 16140
all 16654
spec 23 51 1738
spec 16655 5750 16656
spec 16652 16624 16657
subst 16629 16631 16613 16649 16658
* 51 16619
* 8049 16619
+ 16660 16661
* 51 5567
* 8059 5567
+ 16663 16664
= 16665 1
+ 16619 16661
+ 5567 16664
= 16668 16650
= 16664 1
+ 8049 16610
spec 8062 16610 8063
* 8049 5750
+ 15634 16673
* 8059 51
* 8059 5566
+ 16675 16676
= 16677 1
+ 8049 16673
+ 8059 16676
= 16680 8060
= 16676 1
* 1 16608
* 5 16683
* 5 15343
* 17 16685
= 16686 1
* 64 16608
spec 15643 16608 15644
* 59 16608
* 69 15343
* 1 15343
= 16691 16692
= 70 5750
spec 66 5 1738
spec 16694 1 16695
refl 16690
law 16697
subst 16693 59 64 16696 16698
= 1 16691
* 148 1
* 112 59
= 16701 16702
all 16703
spec 86 5 1738
spec 16704 1 16705
spec 84 16608 16706
subst 16700 16690 16684 16707 16698
subst 16687 16690 16688 16699 16708
subst 16687 16688 16610 16689 16709
* 17 5750
* 5 16711
* 112 5566
* 17 16713
= 16714 70
= 16713 1
* 5750 17
* 5566 1
* 5 318
= 16718 16719
spec 85 17 9939
spec 16720 17 16721
* 70 17
* 148 112
= 16724 1113
refl 16723
law 16726
subst 16725 70 5750 7936 16727
= 1 16724
spec 15573 1 15574
spec 16703 17 16730
subst 16729 16723 16711 16731 16727
subst 16716 16723 16717 16728 16732
subst 16716 16717 16683 16722 16733
refl 16712
law 16735
subst 16715 16711 16683 16734 16736
* 17 318
= 15661 16738
spec 16704 17 16705
spec 16739 5750 16740
subst 16682 16712 16684 16737 16741
subst 16682 16684 16610 16710 16742
refl 16679
law 16744
subst 16681 16673 16610 16743 16745
+ 1 16676
= 16677 16747
spec 53 8049 1738
refl 16674
law 16750
subst 16748 15634 8049 16749 16751
subst 16678 16679 16671 16746 16752
* 8059 296
+ 16675 15661
= 16754 16755
* 15364 8
* 15364 5
+ 16758 15570
= 16757 16759
all 16760
spec 74 8049 1738
spec 16761 51 16762
spec 16756 5750 16763
subst 16670 16674 16671 16753 16764
subst 16670 16671 16624 16672 16765
refl 16667
law 16767
subst 16669 16661 16624 16766 16768
+ 1 16664
= 16665 16770
= 16663 1
* 51 5750
+ 4307 16773
* 51 5566
+ 4307 16775
= 16776 1
+ 51 16773
+ 51 16775
= 16779 296
spec 56 5750 1738
refl 16778
law 16782
subst 16780 16773 5750 16781 16783
+ 1 16775
= 16776 16785
refl 16774
law 16787
subst 16786 4307 51 4308 16788
subst 16777 16778 16619 16784 16789
* 51 296
+ 4307 55
= 16791 16792
spec 16109 51 16110
spec 16793 5750 16794
subst 16772 16774 16619 16790 16795
refl 16662
law 16797
subst 16771 16660 16619 16796 16798
subst 16666 16667 16625 16769 16799
* 16621 1
+ 55 15661
= 16801 16802
spec 5745 8049 5746
spec 16803 16619 16804
subst 16623 16662 16625 16800 16805
subst 16623 16625 16613 16659 16806
* 16618 462
* 16621 5532
= 16809 16801
= 5532 1
+ 5750 51
+ 1 5566
= 16637 16813
spec 15 5750 1738
spec 16814 51 16815
s 5750
= 1 5570
= 5570 1
+ 5750 0
s 16820
= 5594 193
add0 5750
law 16823
refl 16821
law 16825
subst 16822 16820 5750 16824 16826
addS 5750 0
law 16828
subst 16819 16821 16817 16827 16829
refl 16812
law 16831
subst 16818 16812 16817 16830 16832
= 5532 193
refl 462
law 16835
subst 16834 70 5750 7936 16836
subst 16811 16817 16812 16833 16837
subst 16811 16812 16619 16816 16838
refl 16808
law 16840
subst 16810 462 16619 16839 16841
* 1 5532
= 16615 16843
= 16614 1
+ 8049 51
spec 8062 51 8063
s 8049
+ 8059 51
= 1 16849
= 16849 1
+ 8049 0
s 16852
+ 8059 0
s 16854
= 16855 193
add0 8049
law 16857
refl 16853
law 16859
subst 16856 16852 8049 16858 16860
addS 8049 0
law 16862
subst 16851 16853 16848 16861 16863
refl 16846
law 16865
subst 16850 16846 16848 16864 16866
= 16614 193
refl 467
law 16869
subst 16868 69 8049 8053 16870
subst 16845 16848 16846 16867 16871
subst 16845 16846 16618 16847 16872
refl 468
law 16874
subst 16844 467 16618 16873 16875
subst 16617 16808 16620 16842 16876
subst 16617 16620 16613 16807 16877
subst 16616 468 16613 16878 16875
+ 16612 51
+ 5566 8059
+ 16626 16881
+ 16882 51
= 16883 1
+ 51 16611
+ 16610 16885
+ 16626 296
+ 51 16635
= 16887 16888
* 17 15367
+ 16890 8
+ 16890 1
+ 5 16892
= 16891 16893
all 16894
spec 34 16610 1738
spec 16895 51 16896
spec 16889 16611 16897
+ 16611 51
+ 16610 16899
+ 16881 51
+ 16626 16901
= 16902 16635
= 16901 1
+ 5750 16618
+ 5566 296
= 16906 16651
spec 16643 51 16644
spec 16907 8049 16908
+ 5750 16846
+ 5566 16849
= 16911 16637
refl 16910
law 16913
subst 16912 16846 16618 16847 16914
+ 16881 1
+ 5566 8060
= 16916 16917
+ 5571 5
+ 16919 1
= 16920 16640
all 16921
spec 23 5750 1738
spec 16922 8049 16923
spec 16918 51 16924
subst 16904 16910 16905 16915 16925
subst 16904 16905 16885 16909 16926
refl 16900
law 16928
subst 16903 16899 16885 16927 16929
+ 16882 1
+ 16626 16916
= 16931 16932
+ 16890 5
+ 16934 1
= 16935 16891
all 16936
spec 23 16610 1738
spec 16937 16611 16938
spec 16933 51 16939
subst 16884 16900 16886 16930 16940
subst 16884 16886 16613 16898 16941
s 16612
= 1 16883
+ 16612 0
s 16945
+ 16882 0
s 16947
= 16948 193
add0 16612
law 16950
refl 16946
law 16952
subst 16949 16945 16612 16951 16953
addS 16612 0
law 16955
subst 16884 16946 16943 16954 16956
refl 16880
law 16958
subst 16944 16880 16943 16957 16959
= 16606 193
= 16605 1
* 1 8049
+ 16963 5
+ 1 16964
* 17 16965
* 5 8059
+ 16967 17
+ 5 16968
* 112 16969
= 16970 1
* 17 16964
+ 70 16972
* 112 16968
+ 148 16974
= 16975 1
+ 5750 16972
+ 5566 16974
= 16978 16637
= 16974 1
* 17 16963
+ 16981 69
* 112 16967
+ 16983 413
= 16984 1
+ 16610 69
+ 16626 413
= 16987 16635
refl 16986
law 16989
subst 16988 69 8049 8053 16990
= 16984 8166
= 16983 1
* 17 8049
* 1 16994
* 5 16006
= 16996 59
= 16006 1
* 8049 17
spec 16739 17 16740
* 69 17
= 16012 1113
refl 17001
law 17003
subst 17002 69 8049 8053 17004
= 1 16012
* 413 1
* 112 70
= 17007 17008
spec 15573 5 15574
spec 17009 17 17010
subst 17006 17001 16994 17011 17004
subst 16998 17001 16999 17005 17012
subst 16998 16999 16609 17000 17013
refl 16995
law 17015
subst 16997 16994 16609 17014 17016
* 5750 8049
spec 16720 8049 16721
* 70 8049
* 148 8059
= 17021 15342
refl 17020
law 17023
subst 17022 70 5750 7936 17024
= 1 17021
spec 16703 8049 16730
subst 17026 17020 16981 17027 17024
subst 16993 17020 17018 17025 17028
subst 16993 17018 16995 17019 17029
subst 16993 16995 16610 17017 17030
refl 16982
law 17032
subst 16992 16981 16610 17031 17033
subst 16985 16986 16624 16991 17034
+ 16967 1
* 112 17036
+ 16983 318
= 17037 17038
spec 7967 16963 7968
spec 17039 5 17040
subst 16980 16982 16624 17035 17041
refl 16977
law 17043
subst 16979 16972 16624 17042 17044
+ 1 16974
= 16975 17046
refl 16973
law 17048
subst 17047 70 5750 7936 17049
subst 16976 16977 16630 17045 17050
spec 7967 1 7968
spec 14764 16964 17052
subst 16971 16973 16630 17051 17053
subst 16971 16630 16612 16646 17054
= 16605 318
= 16604 1
+ 16964 1
+ 16968 5
= 17059 1
+ 16963 13
+ 16967 8
+ 5 17036
= 17062 17063
* 17 15364
+ 17065 8
+ 17065 1
+ 5 17067
= 17066 17068
all 17069
spec 34 16963 1738
spec 17070 1 17071
spec 17064 5 17072
+ 16963 8
+ 16967 18
= 17075 17036
refl 17074
law 17077
subst 17076 8 13 14944 17078
+ 16968 1
+ 16967 25
= 17080 17081
+ 17065 5
+ 17083 1
= 17084 17066
all 17085
spec 23 16963 1738
spec 17086 5 17087
spec 17082 1 17088
subst 17060 17074 17061 17079 17089
subst 17060 17061 16965 17073 17090
= 16604 13
= 16603 1
* 5 16619
* 17 5567
= 17095 1
+ 5 16963
spec 5078 16963 5079
* 5 5750
+ 1682 17099
* 17 5566
+ 7946 17101
= 17102 1
+ 5 17099
+ 17 17101
= 17105 25
= 17101 1
* 64 17
spec 15643 17 15644
* 59 17
* 69 112
= 17111 1113
refl 17110
law 17113
subst 17112 59 64 16696 17114
= 1 17111
spec 84 17 16706
subst 17116 17110 17099 17117 17114
subst 17107 17110 17108 17115 17118
subst 17107 17108 16963 17109 17119
refl 17104
law 17121
subst 17106 17099 16963 17120 17122
+ 1 17101
= 17102 17124
refl 17100
law 17126
subst 17125 1682 5 9777 17127
subst 17103 17104 17097 17123 17128
spec 14778 5750 14779
subst 17096 17100 17097 17129 17130
subst 17096 17097 16964 17098 17131
= 16603 70
refl 463
law 17134
subst 17133 462 16619 16839 17135
subst 17093 17094 16964 17132 17136
refl 464
law 17138
subst 17092 463 16964 17137 17139
subst 17057 17058 16965 17091 17140
refl 465
law 17142
subst 17056 464 16965 17141 17143
subst 16962 16966 16612 17055 17144
refl 466
law 17146
subst 16961 465 16612 17145 17147
subst 16607 16943 16880 16960 17148
subst 16607 16880 16613 16942 17149
subst 16607 16613 468 16879 17150
gen 17151
gen 17152
gen 17153
mp 472 16602 17154
intro 17155
* 11528 5
* 12144 1
s 17158
= 17157 17159
imp 17160 89
all 17161
imp 17162 89
imp 17163 89
all 17164
imp 17165 89
= 58 259
imp 17167 89
all 17168
spec 12877 193 1738
spec 300 1 1738
mp 300 17170 17171
= 113 127
imp 17173 89
all 17174
imp 17175 89
imp 692 186
imp 6410 17177
spec 8759 17 8760
spec 17178 112 17179
+ 193 5
= 17181 17
spec 481 5 1738
+ 6 17
= 17184 1
+ 51 13
+ 168 5
= 1 17187
= 17187 1
+ 2719 5
= 17190 1
= 3669 296
refl 16140
law 17193
subst 17192 8 13 14944 17194
+ 2719 1
= 17196 3685
spec 16655 5 16656
spec 17197 1 17198
subst 17191 16140 17186 17195 17199
= 17187 13
refl 7
law 17202
subst 17201 6 3647 5107 17203
subst 17189 16653 17186 17200 17204
subst 17188 7 17186 17205 17203
+ 296 5
spec 16655 1 16656
spec 16654 5 17208
= 17184 42
refl 17181
law 17211
subst 17210 193 296 6057 17212
subst 17185 17207 17186 17209 17213
subst 17185 17186 7 17206 17214
subst 17185 7 17 1738 17215
mp 17182 17183 17216
intro 17217
mp 483 17180 17218
mp 17176 17219 1738
mp 950 17172 17220
* 13023 5
s 16525
= 17222 17223
imp 17224 89
all 17225
imp 17226 89
imp 17227 89
all 17228
imp 17229 89
* 11528 1
* 11527 11527
* 11527 17232
s 17233
= 17231 17234
imp 17235 89
all 17236
= 296 11527
imp 17238 89
all 17239
imp 17240 89
spec 411 440 1738
= 296 625
imp 17243 89
all 17244
imp 17245 89
imp 309 17246
imp 6638 17247
spec 316 168 1738
spec 17248 259 17249
mp 6634 17250 14316
mp 5252 17251 1738
mp 17241 17242 17252
* 620 747
s 17254
* 17255 5
s 16510
= 17256 17257
imp 17258 89
all 17259
imp 17260 89
imp 17261 89
all 17262
imp 17263 89
* 618 13022
* 5494 17265
+ 17266 5
* 13023 17267
= 17268 17223
imp 17269 89
all 17270
imp 17271 89
* 363 11527
* 1701 17273
+ 17274 1
spec 17262 17275 1738
* 11528 17275
* 12144 17274
s 17278
= 17277 17279
spec 17270 17274 1738
= 17268 1
* 11528 17274
+ 17283 17231
* 13023 17266
+ 17285 17222
= 17286 1
+ 17283 17234
* 13022 13022
* 13022 17289
s 17290
+ 17285 17291
= 17292 1
* 573 17274
s 17294
+ 17283 17295
* 12082 17266
s 17297
+ 17285 17298
= 17299 1
+ 11528 573
* 17301 17274
s 17302
+ 13023 12082
* 17304 17266
s 17305
* 1 17266
s 17307
= 17306 17308
= 1 12173
= 12173 1
+ 363 168
* 17312 572
s 17313
+ 618 363
* 17315 579
s 17316
= 17317 1
+ 11527 573
s 17319
= 1 17304
+ 13023 1
+ 13022 1
s 17323
= 17322 17324
spec 11 11527 1738
spec 17325 573 17326
refl 17301
law 17328
subst 17321 17301 17320 17327 17329
= 17317 193
* 17315 1
+ 628 368
= 17332 17333
+ 620 5
* 17335 1
+ 13614 59
= 17336 17337
all 17338
spec 80 363 1738
spec 17339 168 17340
spec 17334 572 17341
refl 17314
law 17343
subst 17331 17313 17319 17342 17344
subst 17318 17320 17301 17330 17345
s 4634
= 12173 17347
+ 363 17
s 17349
= 1 17315
addS 363 17
law 17352
refl 17312
law 17354
subst 17351 17312 17350 17353 17355
= 620 193
+ 618 112
= 1 17358
refl 17349
law 17360
subst 17359 17349 127 1738 17361
refl 618
law 17363
subst 17357 127 17349 17362 17364
subst 14915 17350 17312 17356 17365
refl 12144
law 17367
subst 17348 618 17312 17366 17368
subst 17311 17314 17301 17346 17369
subst 17310 12144 17301 17370 17368
refl 17303
law 17372
subst 17309 17301 12144 17371 17373
+ 17283 17294
s 17375
+ 17285 17297
s 17377
= 17378 193
= 1 17305
* 17304 1
* 13023 1
* 12082 1
+ 17382 17383
= 17381 17384
+ 17255 5
* 17386 1
* 17255 1
+ 17388 59
= 17387 17389
all 17390
spec 80 11528 1738
spec 17391 573 17392
spec 17385 17274 17393
refl 17302
law 17395
subst 17380 17302 17375 17394 17396
refl 17376
law 17398
subst 17379 17375 17302 17397 17399
addS 17283 17294
law 17401
subst 17300 17376 17303 17400 17402
subst 17300 17303 17279 17374 17403
+ 17285 193
= 17292 17405
= 1 17297
= 17297 1
* 168 1701
* 572 17273
* 17409 17410
* 579 17265
* 1 17412
= 17413 17290
* 363 5494
= 1 17415
= 17415 1
* 363 6703
* 363 17
* 618 17419
= 17420 628
refl 17418
law 17422
subst 17421 6703 572 1738 17423
+ 16967 5566
+ 8049 17425
+ 5 17426
= 1 17420
= 17420 1
+ 5 8049
* 2721 17430
* 5721 15346
= 17432 1
+ 17430 17425
+ 15346 1
+ 17 8060
= 17435 17436
spec 3705 8049 3706
spec 17437 17425 17438
* 51 17430
* 112 17430
+ 17440 17441
* 51 15346
* 127 15346
+ 17443 17444
= 17445 1
+ 17430 17441
+ 15346 17444
= 17448 17435
= 17444 1
+ 5566 16967
spec 5574 16967 5575
* 112 8049
+ 148 17453
* 127 8059
+ 146 17455
= 17456 1
+ 5566 17453
+ 5571 17455
= 17459 5572
= 17455 1
* 5 413
* 17 1552
= 17463 70
refl 17462
law 17465
subst 17464 413 8059 15713 17466
* 5566 17
* 5571 1
* 17 5579
= 17469 17470
spec 16704 112 16705
spec 17471 17 17472
* 148 17
* 146 112
= 17475 1113
refl 17474
law 17477
subst 17476 148 5566 5583 17478
= 1 17475
* 146 1
* 127 70
= 17481 17482
spec 9953 5 9954
spec 17483 17 17484
subst 17480 17474 17453 17485 17478
subst 17461 17474 17468 17479 17486
subst 17461 17468 17462 17473 17487
subst 17461 17462 16967 17467 17488
refl 17458
law 17490
subst 17460 17453 16967 17489 17491
+ 1 17455
= 17456 17493
refl 17454
law 17495
subst 17494 148 5566 5583 17496
subst 17457 17458 17451 17492 17497
* 127 25
+ 146 5579
= 17499 17500
spec 6031 5 6032
spec 17501 8049 17502
subst 17450 17454 17451 17498 17503
subst 17450 17451 17425 17452 17504
refl 17447
law 17506
subst 17449 17441 17425 17505 17507
+ 1 17444
= 17445 17509
= 17443 1
* 51 8049
+ 225 17512
+ 5044 16085
= 17514 1
+ 5 17512
+ 17 16085
= 17517 25
spec 56 8049 1738
refl 17516
law 17520
subst 17518 17512 8049 17519 17521
+ 1 16085
= 17514 17523
refl 17513
law 17525
subst 17524 225 5 5100 17526
subst 17515 17516 17430 17522 17527
spec 16105 8049 16111
subst 17511 17513 17430 17528 17529
refl 17442
law 17531
subst 17510 17440 17430 17530 17532
subst 17446 17447 17434 17508 17533
spec 5741 17430 5747
subst 17433 17442 17434 17534 17535
subst 17433 17434 17427 17439 17536
* 2721 6703
* 5721 17419
= 17539 5739
= 17419 1
* 2719 5
* 2721 17
= 17543 1
+ 225 69
+ 5044 413
= 17546 1
+ 5 69
+ 17 413
= 17549 25
refl 17548
law 17551
subst 17550 69 8049 8053 17552
= 17546 8166
refl 17545
law 17555
subst 17554 225 5 5100 17556
subst 17547 17548 17430 17553 17557
= 16185 16188
spec 5745 17 5746
spec 17559 5 17560
subst 17544 17545 17430 17558 17561
= 17419 5750
refl 6703
law 17564
subst 17563 168 2719 7508 17565
subst 17541 17542 17430 17562 17566
refl 17538
law 17568
subst 17540 6703 17430 17567 17569
* 1 17419
= 17420 17571
subst 17572 363 2721 5771 17423
subst 17429 17538 17431 17570 17573
subst 17429 17431 17427 17537 17574
subst 17428 17418 17427 17575 17423
* 2719 5717
+ 17 5571
* 2721 17578
= 17579 1
+ 8049 16967
+ 5717 17581
+ 8059 17065
+ 17578 17583
= 17584 1
+ 5566 17581
+ 5 17586
+ 5571 17583
+ 17 17588
= 17589 25
= 17588 1
+ 8049 17451
+ 5571 17065
+ 8059 17593
= 17594 8060
refl 17592
law 17596
subst 17595 17451 17425 17452 17597
+ 5571 8060
+ 8059 5572
= 17599 17600
+ 854 8
+ 854 1
+ 5 17603
= 17602 17604
all 17605
spec 34 5566 1738
spec 17606 8049 17607
spec 17601 16967 17608
subst 17591 17592 17426 17598 17609
refl 17587
law 17611
subst 17590 17586 17426 17610 17612
+ 17578 1
+ 17 5572
= 17614 17615
spec 3705 5566 3706
spec 17616 17581 17617
subst 17585 17587 17427 17613 17618
* 51 5717
* 17 5717
+ 17620 17621
* 51 17578
* 112 17578
+ 17623 17624
= 17625 1
+ 5717 17621
+ 17578 17624
= 17628 17614
= 17624 1
+ 69 17101
* 112 5571
+ 413 17632
= 17633 1
+ 8049 17101
+ 8059 17632
= 17636 8060
= 17632 1
* 8049 112
spec 16739 112 16740
* 413 127
= 17641 5580
refl 17111
law 17643
subst 17642 69 8049 8053 17644
= 1 17641
spec 17009 112 17010
subst 17646 17111 17101 17647 17644
subst 17638 17111 17639 17645 17648
subst 17638 17639 16967 17640 17649
refl 17635
law 17651
subst 17637 17101 16967 17650 17652
+ 1 17632
= 17633 17654
refl 17631
law 17656
subst 17655 69 8049 8053 17657
subst 17634 17635 17581 17653 17658
* 112 25
+ 413 318
= 17660 17661
spec 7967 5 7968
spec 17662 5566 17663
subst 17630 17631 17581 17659 17664
refl 17627
law 17666
subst 17629 17621 17581 17665 17667
+ 1 17624
= 17625 17669
= 17623 1
+ 225 16775
* 51 5571
+ 5044 17673
= 17674 1
+ 5 16775
+ 17 17673
= 17677 25
spec 56 5566 1738
refl 17676
law 17680
subst 17678 16775 5566 17679 17681
+ 1 17673
= 17674 17683
refl 17672
law 17685
subst 17684 225 5 5100 17686
subst 17675 17676 5717 17682 17687
spec 16105 5566 16111
subst 17671 17672 5717 17688 17689
refl 17622
law 17691
subst 17670 17620 5717 17690 17692
subst 17626 17627 17582 17668 17693
spec 17559 5717 17560
subst 17580 17622 17582 17694 17695
subst 17580 17582 17427 17619 17696
* 2719 1701
* 2721 5494
= 17699 16185
refl 17698
law 17701
subst 17700 1701 5717 5775 17702
* 1 5494
= 17415 17704
refl 17409
law 17706
subst 17705 168 2719 7508 17707
subst 17417 17698 17577 17703 17708
subst 17417 17577 17427 17697 17709
subst 17417 17427 17418 17576 17710
subst 17417 17418 11527 17424 17711
subst 17416 17409 11527 17712 17707
* 13022 1
= 17714 17290
= 1 17412
= 17412 1
* 6088 11527
* 579 618
* 17719 13022
* 1 13022
= 17720 17721
* 579 1
= 17723 4634
spec 66 572 1738
spec 17724 363 17725
refl 17718
law 17727
subst 17722 6088 11527 17726 17728
= 1 17720
* 17719 1
* 579 628
= 17731 17732
* 3569 1
* 747 59
= 17734 17735
all 17736
spec 86 572 1738
spec 17737 363 17738
spec 17733 11527 17739
subst 17730 17718 17410 17740 17728
subst 17717 17718 17232 17729 17741
refl 17410
law 17743
subst 17716 17410 17232 17742 17744
refl 17233
law 17746
subst 17715 17232 17410 17745 17747
subst 17414 11527 17409 17713 17748
* 5494 1
* 12082 17750
* 17415 17723
= 17751 17752
* 12128 59
* 747 1
* 625 17755
= 17754 17756
all 17757
* 10453 59
* 1086 70
= 17759 17760
all 17761
all 17762
spec 419 168 1738
spec 17763 572 17764
spec 17758 1701 17765
spec 17753 17273 17766
subst 17408 17411 17233 17749 17767
refl 17294
law 17769
subst 17407 17294 17233 17768 17770
refl 17288
law 17772
subst 17406 17233 17294 17771 17773
subst 17293 17296 17279 17404 17774
+ 17285 1
= 17286 17776
refl 17284
law 17778
subst 17777 17231 17234 1738 17779
subst 17287 17288 17279 17775 17780
+ 17266 1
* 13023 17782
+ 17285 17382
= 17783 17784
* 17255 8
+ 17256 17388
= 17786 17787
all 17788
spec 74 11528 1738
spec 17789 17274 17790
spec 17785 1 17791
subst 17282 17284 17279 17781 17792
mp 17280 17281 17793
intro 17794
mp 17272 17276 17795
intro 17796
mp 17264 1738 17797
intro 17798
gen 17799
mp 17237 17253 17800
intro 17801
dne 17802
mp 17230 1738 17803
intro 17804
gen 17805
mp 17169 17221 17806
intro 17807
dne 17808
mp 17166 1738 17809
intro 17810
gen 17811
mp 218 1738 17812
intro 17813
dne 17814
intro 17815
intro 17816
intro 17817
intro 17818
gen 17819
gen 17820
gen 17821
gen 17822
mp 461 17156 17823
intro 17824
* 1552 69
= 17826 1
* 112 83
* 112 69
* 127 17829
= 17830 1
* 112 15642
* 146 148
= 1 17833
spec 17483 70 17484
refl 415
law 17836
subst 17834 415 17832 17835 17837
= 17830 5579
= 17829 1
* 17 148
= 1 17841
= 17841 1
= 17841 70
refl 15642
law 17845
subst 17844 70 5750 7936 17846
subst 17843 17099 16963 17120 17847
subst 17842 15642 16963 17848 17846
* 17 64
= 17453 1
* 1 69
= 17462 59
refl 17852
law 17854
subst 17853 69 8049 8053 17855
* 5750 5
spec 16720 5 16721
* 70 5
= 17474 5750
refl 17859
law 17861
subst 17860 70 5750 7936 17862
= 1 17474
spec 16703 5 16730
subst 17864 17859 17850 17865 17862
subst 17851 17859 17857 17863 17866
subst 17851 17857 17852 17858 17867
subst 17851 17852 16963 17856 17868
= 17829 318
refl 83
law 17871
subst 17870 59 64 16696 17872
subst 17840 17850 16963 17869 17873
subst 17840 16963 15642 17849 17874
refl 17828
law 17876
subst 17839 83 15642 17875 17877
subst 17831 17832 415 17838 17878
spec 16021 59 16022
subst 17827 17828 415 17879 17880
gen 17881
gen 17882
gen 17883
gen 17884
mp 420 17825 17885
intro 17886
* 17 16608
s 17888
= 6706 17889
imp 17890 89
all 17891
imp 17892 89
s 59
* 6 17894
= 17895 406
spec 17891 17894 1738
s 64
* 193 17898
* 1 1
* 1 17900
s 17901
= 17899 17902
* 6 5
s 17904
* 11763 17905
= 17906 1
+ 17900 17901
+ 17900 17908
+ 17900 17909
+ 1 17910
+ 1 17911
+ 1 17912
+ 51 17913
+ 51 17914
* 193 193
* 193 17916
s 17917
* 6 6
* 6 17919
s 17920
= 1 17921
= 17921 1
+ 17914 51
+ 404 405
+ 404 17925
+ 404 17926
+ 5 17927
+ 5 17928
+ 5 17929
+ 51 17930
+ 17931 51
= 17932 1
+ 17913 51
+ 51 17934
+ 17930 51
+ 51 17936
= 17937 296
= 17936 1
+ 51 17912
+ 1 17940
spec 16141 17912 16143
+ 17912 51
+ 1 17943
+ 17929 51
+ 5 17945
= 17946 8
= 17945 1
+ 51 17911
+ 1 17949
spec 16141 17911 16143
+ 17911 51
+ 1 17952
+ 17928 51
+ 5 17954
= 17955 8
= 17954 1
+ 51 17910
+ 1 17958
spec 16141 17910 16143
+ 17910 51
+ 1 17961
+ 17927 51
+ 5 17963
= 17964 8
= 17963 1
+ 51 17909
+ 17900 17967
+ 404 296
+ 404 1
+ 51 17970
= 17969 17971
+ 16608 8
+ 16608 1
+ 5 17974
= 17973 17975
all 17976
spec 34 17900 1738
spec 17977 51 17978
spec 17972 17909 17979
+ 17909 51
+ 17900 17981
+ 17926 51
+ 404 17983
= 17984 17970
= 17983 1
+ 51 17908
+ 17900 17987
spec 17972 17908 17979
+ 17908 51
+ 17900 17990
+ 17925 51
+ 404 17992
= 17993 17970
= 17992 1
+ 51 17901
+ 17900 17996
spec 17972 17901 17979
+ 17901 51
+ 17900 17999
+ 405 51
+ 404 18001
= 18002 17970
+ 405 1
+ 1 405
= 18004 18005
spec 15 17901 1738
spec 18006 51 18007
refl 18000
law 18009
subst 18003 17999 17996 18008 18010
+ 17925 1
+ 404 18004
= 18012 18013
+ 16608 5
+ 18015 1
= 18016 17973
all 18017
spec 23 17900 1738
spec 18018 17901 18019
spec 18014 51 18020
subst 17995 18000 17997 18011 18021
subst 17995 17997 17987 17998 18022
refl 17991
law 18024
subst 17994 17990 17987 18023 18025
+ 17926 1
+ 404 18012
= 18027 18028
spec 18018 17908 18019
spec 18029 51 18030
subst 17986 17991 17988 18026 18031
subst 17986 17988 17967 17989 18032
refl 17982
law 18034
subst 17985 17981 17967 18033 18035
+ 17927 1
+ 404 18027
= 18037 18038
spec 18018 17909 18019
spec 18039 51 18040
subst 17966 17982 17968 18036 18041
subst 17966 17968 17958 17980 18042
refl 17962
law 18044
subst 17965 17961 17958 18043 18045
+ 17928 1
+ 5 18037
= 18047 18048
spec 22 17910 14700
spec 18049 51 18050
subst 17957 17962 17959 18046 18051
subst 17957 17959 17949 17960 18052
refl 17953
law 18054
subst 17956 17952 17949 18053 18055
+ 17929 1
+ 5 18047
= 18057 18058
spec 22 17911 14700
spec 18059 51 18060
subst 17948 17953 17950 18056 18061
subst 17948 17950 17940 17951 18062
refl 17944
law 18064
subst 17947 17943 17940 18063 18065
+ 17930 1
+ 5 18057
= 18067 18068
spec 22 17912 14700
spec 18069 51 18070
subst 17939 17944 17941 18066 18071
subst 17939 17941 17914 17942 18072
refl 17935
law 18074
subst 17938 17934 17914 18073 18075
+ 17931 1
+ 51 18067
= 18077 18078
spec 16655 17913 16656
spec 18079 51 18080
subst 17933 17935 17915 18076 18081
s 17914
= 1 17932
+ 17914 0
s 18085
+ 17931 0
s 18087
= 18088 193
add0 17914
law 18090
refl 18086
law 18092
subst 18089 18085 17914 18091 18093
addS 17914 0
law 18095
subst 17933 18086 18083 18094 18096
refl 17924
law 18098
subst 18084 17924 18083 18097 18099
= 17921 193
= 17920 1
+ 1 17900
+ 1 18103
+ 51 18104
* 296 18105
+ 5 404
+ 5 18107
+ 51 18108
* 3647 18109
= 18110 1
+ 1 17909
+ 18105 18112
+ 5 17926
+ 18109 18114
= 18115 1
+ 18104 18112
+ 51 18117
+ 18108 18114
+ 51 18119
= 18120 296
= 18119 1
+ 18103 18112
+ 1 18123
+ 18107 18114
+ 5 18125
= 18126 8
= 18125 1
+ 17900 18112
+ 1 18129
+ 404 18114
+ 5 18131
= 18132 8
+ 404 8
+ 5 17970
= 18134 18135
spec 17977 1 17978
spec 18136 17909 18137
refl 18130
law 18139
subst 18133 18129 17911 18138 18140
+ 18107 1
= 18142 18135
spec 22 17900 14700
spec 18143 18112 18144
subst 18128 18130 17912 18141 18145
refl 18124
law 18147
subst 18127 18123 17912 18146 18148
+ 18108 1
+ 5 18142
= 18150 18151
spec 22 18103 14700
spec 18152 18112 18153
subst 18122 18124 17913 18149 18154
refl 18118
law 18156
subst 18121 18117 17913 18155 18157
+ 18109 1
+ 51 18150
= 18159 18160
spec 16655 18104 16656
spec 18161 18112 18162
subst 18116 18118 17914 18158 18163
* 51 18105
* 1 18105
+ 18165 18166
* 51 18109
* 5 18109
+ 18168 18169
= 18170 1
+ 18105 18166
+ 18109 18169
= 18173 18159
= 18169 1
* 1 18104
+ 52 18176
* 5 18108
+ 1682 18178
= 18179 1
+ 1 18176
+ 5 18178
= 18182 8
= 18178 1
* 1 18103
+ 17900 18185
* 5 18107
+ 404 18187
= 18188 17970
* 5 8
+ 404 59
= 18190 18191
spec 73 1 14799
spec 18192 17900 18193
refl 18186
law 18195
subst 18189 18185 17908 18194 18196
spec 18192 18103 18193
subst 18184 18186 17909 18197 18198
refl 18181
law 18200
subst 18183 18176 17909 18199 18201
+ 1 18178
= 18179 18203
refl 18177
law 18205
subst 18204 52 1 14807 18206
subst 18180 18181 18112 18202 18207
spec 14814 18104 14815
subst 18175 18177 18112 18208 18209
refl 18172
law 18211
subst 18174 18166 18112 18210 18212
+ 1 18169
= 18170 18214
= 18168 1
* 51 18104
+ 4307 18217
* 51 18108
+ 4307 18219
= 18220 1
+ 51 18217
+ 51 18219
= 18223 296
= 18219 1
* 51 18103
+ 55 18226
* 51 18107
+ 225 18228
= 18229 1
+ 1 18226
+ 5 18228
= 18232 8
= 18228 1
* 51 17900
+ 55 18235
* 51 404
+ 225 18237
= 18238 1
+ 1 18235
+ 5 18237
= 18241 8
spec 56 17900 1738
refl 18240
law 18244
subst 18242 18235 17900 18243 18245
+ 1 18237
= 18238 18247
refl 18236
law 18249
subst 18248 55 1 15273 18250
subst 18239 18240 18103 18246 18251
spec 16109 1 16110
spec 16108 17900 18253
subst 18234 18236 18103 18252 18254
refl 18231
law 18256
subst 18233 18226 18103 18255 18257
+ 1 18228
= 18229 18259
refl 18227
law 18261
subst 18260 55 1 15273 18262
subst 18230 18231 18104 18258 18263
spec 16108 18103 18253
subst 18225 18227 18104 18264 18265
refl 18222
law 18267
subst 18224 18217 18104 18266 18268
+ 1 18219
= 18220 18270
refl 18218
law 18272
subst 18271 4307 51 4308 18273
subst 18221 18222 18105 18269 18274
spec 16793 18104 16794
subst 18216 18218 18105 18275 18276
refl 18167
law 18278
subst 18215 18165 18105 18277 18279
subst 18171 18172 18113 18213 18280
spec 5745 1 5746
spec 5744 18105 18282
subst 18111 18167 18113 18281 18283
subst 18111 18113 17914 18164 18284
* 296 17916
* 3647 17919
= 18287 5742
= 17919 1
* 296 296
* 3647 3647
= 18291 1
+ 296 18103
spec 16654 18103 17208
* 1 296
+ 16791 18295
* 51 3647
* 5 3647
+ 18297 18298
= 18299 1
+ 296 18295
+ 3647 18298
= 18302 16653
= 18298 1
+ 52 17900
+ 1682 404
+ 1 404
= 18306 18307
refl 18305
law 18309
subst 18308 52 1 14807 18310
spec 14814 1 14815
subst 18304 18305 18103 18311 18312
refl 18301
law 18314
subst 18303 18295 18103 18313 18315
+ 1 18298
= 18299 18317
= 18297 1
+ 4307 225
= 18320 1
+ 51 55
+ 51 225
= 18323 296
refl 18322
law 18325
subst 18324 55 1 15273 18326
+ 1 225
= 18320 18328
refl 16792
law 18330
subst 18329 4307 51 4308 18331
subst 18321 18322 296 18327 18332
spec 16793 1 16794
subst 18319 16792 296 18333 18334
refl 18296
law 18336
subst 18318 16791 296 18335 18337
subst 18300 18301 18293 18316 18338
spec 5744 296 18282
subst 18292 18296 18293 18339 18340
subst 18292 18293 18105 18294 18341
* 296 193
* 3647 6
= 18344 5742
refl 18343
law 18346
subst 18345 193 296 6057 18347
* 1 6
= 17919 18349
refl 17916
law 18351
subst 18350 193 296 6057 18352
subst 18289 18343 18290 18348 18353
subst 18289 18290 18105 18342 18354
refl 18286
law 18356
subst 18288 17916 18105 18355 18357
* 1 17919
= 17920 18359
refl 17917
law 18361
subst 18360 193 296 6057 18362
subst 18102 18286 18106 18358 18363
subst 18102 18106 17914 18285 18364
refl 17918
law 18366
subst 18101 17917 17914 18365 18367
subst 17923 18083 17924 18100 18368
subst 17923 17924 17915 18082 18369
subst 17922 17918 17915 18370 18367
+ 51 296
+ 51 18103
* 18372 18373
+ 51 3647
+ 51 18107
* 18375 18376
= 18377 1
+ 1 18112
+ 51 18379
+ 18373 18380
+ 5 18114
+ 51 18382
+ 18376 18383
= 18384 1
+ 18103 18380
+ 51 18386
+ 18107 18383
+ 51 18388
= 18389 296
= 18388 1
+ 17900 18380
+ 1 18392
+ 404 18383
+ 5 18394
= 18395 8
= 18394 1
+ 17900 18379
+ 51 18398
+ 404 18382
+ 51 18400
= 18401 296
= 18400 1
spec 18136 18112 18137
subst 18403 18130 17912 18141 18404
refl 18399
law 18406
subst 18402 18398 17912 18405 18407
spec 17972 18379 17979
subst 18397 18399 17940 18408 18409
refl 18393
law 18411
subst 18396 18392 17940 18410 18412
spec 18143 18380 18144
subst 18391 18393 17941 18413 18414
subst 18391 17941 17914 17942 18415
refl 18387
law 18417
subst 18390 18386 17914 18416 18418
+ 18376 1
+ 51 18142
= 18420 18421
spec 16655 18103 16656
spec 18422 18380 18423
subst 18385 18387 17915 18419 18424
* 51 18373
* 296 18373
+ 18426 18427
* 51 18376
* 3647 18376
+ 18429 18430
= 18431 1
+ 18373 18427
+ 18376 18430
= 18434 18420
= 18430 1
+ 1 17908
+ 18373 18437
+ 5 17925
+ 18376 18439
= 18440 1
+ 18103 18437
+ 51 18442
+ 18107 18439
+ 51 18444
= 18445 296
= 18444 1
+ 17900 18437
+ 1 18448
+ 404 18439
+ 5 18450
= 18451 8
spec 18136 17908 18137
refl 18449
law 18454
subst 18452 18448 18112 18453 18455
spec 18143 18437 18144
subst 18447 18449 18379 18456 18457
refl 18443
law 18459
subst 18446 18442 18379 18458 18460
spec 18422 18437 18423
subst 18441 18443 18380 18461 18462
* 1 18373
+ 18426 18464
* 5 18376
+ 18429 18466
= 18467 1
+ 18373 18464
+ 18376 18466
= 18470 18420
= 18466 1
+ 52 18185
+ 1682 18187
= 18474 1
+ 1 18185
+ 5 18187
= 18477 8
refl 18476
law 18479
subst 18478 18185 17908 18194 18480
+ 1 18187
= 18474 18482
refl 18473
law 18484
subst 18483 52 1 14807 18485
subst 18475 18476 18437 18481 18486
spec 14814 18103 14815
subst 18472 18473 18437 18487 18488
refl 18469
law 18490
subst 18471 18464 18437 18489 18491
+ 1 18466
= 18467 18493
= 18429 1
+ 4307 18226
+ 4307 18228
= 18497 1
+ 51 18226
+ 51 18228
= 18500 296
refl 18499
law 18502
subst 18501 18226 18103 18255 18503
= 18497 18259
refl 18496
law 18506
subst 18505 4307 51 4308 18507
subst 18498 18499 18373 18504 18508
spec 16793 18103 16794
subst 18495 18496 18373 18509 18510
refl 18465
law 18512
subst 18494 18426 18373 18511 18513
subst 18468 18469 18438 18492 18514
spec 5744 18373 18282
subst 18436 18465 18438 18515 18516
subst 18436 18438 18380 18463 18517
refl 18433
law 18519
subst 18435 18427 18380 18518 18520
+ 1 18430
= 18431 18522
refl 18428
law 18524
subst 18523 18426 18373 18511 18525
subst 18432 18433 18381 18521 18526
* 18375 1
+ 55 5742
= 18528 18529
spec 5745 296 5746
spec 18530 18373 18531
subst 18378 18428 18381 18527 18532
subst 18378 18381 17915 18425 18533
* 193 1
s 18535
* 18372 18536
* 18375 17905
= 18538 18528
= 17905 1
+ 18103 51
+ 18107 51
= 18542 1
+ 51 17900
+ 1 18544
spec 16141 17900 16143
+ 17900 51
+ 1 18547
+ 404 51
+ 5 18549
= 18550 8
= 17970 18307
spec 15 17900 1738
spec 18552 51 18553
refl 18548
law 18555
subst 18551 18547 18544 18554 18556
spec 18143 51 18144
subst 18543 18548 18545 18557 18558
subst 18543 18545 18373 18546 18559
s 18103
= 1 18542
+ 18103 0
s 18563
+ 18107 0
s 18565
= 18566 193
add0 18103
law 18568
refl 18564
law 18570
subst 18567 18563 18103 18569 18571
addS 18103 0
law 18573
subst 18543 18564 18561 18572 18574
refl 18541
law 18576
subst 18562 18541 18561 18575 18577
= 17905 193
= 17904 1
* 296 1
* 3647 5
= 18582 1
+ 55 17900
+ 225 404
= 18585 18307
refl 18584
law 18587
subst 18586 55 1 15273 18588
spec 5744 1 18282
subst 18583 18584 18103 18589 18590
= 17904 64
refl 18535
law 18593
subst 18592 193 296 6057 18594
subst 18580 18581 18103 18591 18595
refl 18536
law 18597
subst 18579 18535 18103 18596 18598
subst 18540 18561 18541 18578 18599
subst 18540 18541 18373 18560 18600
refl 18537
law 18602
subst 18539 18536 18373 18601 18603
* 1 17905
= 17906 18605
s 193
= 11763 1
+ 296 51
+ 3647 51
= 18610 1
+ 51 5577
+ 51 5077
= 18613 296
refl 18612
law 18615
subst 18614 5577 296 6040 18616
spec 16654 51 17208
subst 18611 18612 18372 18617 18618
s 296
= 1 18610
+ 296 0
s 18622
+ 3647 0
s 18624
= 18625 193
add0 296
law 18627
refl 18623
law 18629
subst 18626 18622 296 18628 18630
addS 296 0
law 18632
subst 18611 18623 18620 18631 18633
refl 18609
law 18635
subst 18621 18609 18620 18634 18636
= 11763 193
refl 18607
law 18639
subst 18638 193 296 6057 18640
subst 18608 18620 18609 18637 18641
subst 18608 18609 18372 18619 18642
* 18607 18536
refl 18644
law 18645
subst 18606 18607 18372 18643 18646
subst 17907 18537 18374 18604 18647
subst 17907 18374 17915 18534 18648
subst 17907 17915 17918 18371 18649
subst 17903 193 5 7037 18650
mp 17896 17897 18651
intro 18652
mp 17893 1738 18653
intro 18654
gen 18655
mp 196 7023 18656
intro 18657
dne 18658
intro 18659
gen 18660
mp 412 17887 18661
intro 18662
spec 198 1 1738
mp 192 18664 6961
intro 18665
gen 18666
mp 403 18663 18667
intro 18668
imp 390 89
all 18670
= 13415 17
imp 18672 89
all 18673
imp 18674 89
imp 18675 89
imp 673 18676
imp 18677 89
imp 18678 89
all 18679
imp 18680 89
* 193 5
spec 380 18682 1738
spec 18681 17 18683
imp 681 89
all 18685
imp 18686 89
spec 18685 1 1738
imp 13422 681
* 441 1
+ 18690 5
= 18691 572
imp 18692 89
all 18693
imp 18694 89
imp 18695 89
imp 11261 18696
imp 18697 89
imp 18698 11270
all 18699
= 383 579
imp 18701 89
all 18702
imp 18703 89
imp 18704 89
imp 249 18705
imp 18706 89
= 579 251
imp 18708 89
all 18709
imp 18710 89
imp 18711 89
imp 249 18712
imp 18713 89
imp 18707 18714
all 18715
all 18716
spec 394 112 1738
spec 18717 17 18718
spec 18700 5 18719
spec 18689 1 18720
mp 390 18721 1738
mp 258 18688 18722
intro 18723
mp 18687 1738 18724
intro 18725
gen 18726
mp 18671 18684 18727
intro 18728
dne 18729
gen 18730
gen 18731
gen 18732
mp 401 18669 18733
intro 18734
mp 389 1738 13561
intro 18736
dne 18737
mp 249 1738 18738
mp 387 1738 1738
intro 18740
intro 18741
mp 389 1738 18742
intro 18743
dne 18744
spec 524 1 1738
= 1 13574
subst 18747 383 127 1738 13582
subst 4133 383 251 13583 18748
mp 252 18746 18749
intro 18750
mp 526 1738 18751
intro 18752
gen 18753
mp 386 18745 18754
intro 18755
dne 18756
mp 255 18739 18757
intro 18758
intro 18759
gen 18760
gen 18761
gen 18762
gen 18763
mp 395 18735 18764
intro 18765
= 369 168
imp 18767 89
all 18768
imp 18769 89
imp 18770 89
imp 367 18771
imp 18772 89
imp 18773 89
all 18774
imp 18775 89
imp 379 18776
all 18777
= 7042 0
imp 18779 89
all 18780
imp 18781 89
imp 18782 89
imp 7041 18783
imp 18784 89
imp 18785 89
all 18786
imp 18787 89
ind 379
+ 58 0
= 18790 0
imp 18791 89
all 18792
imp 18793 89
imp 18794 89
imp 300 18795
imp 18796 89
spec 18786 0 1738
mp 300 1738 17171
* 193 0
+ 18800 0
= 18801 0
spec 18792 0 1738
* 6 0
+ 18804 0
= 18805 1
mul0 193
law 18807
add0 18800
law 18809
subst 18806 18800 0 18808 18810
mp 18802 18803 18811
intro 18812
mp 18794 18799 18813
intro 18814
mp 18797 18798 18815
intro 18816
mp 18788 18789 18817
+ 628 5
= 18819 363
imp 18820 89
all 18821
imp 18822 89
imp 18823 89
imp 7057 18824
imp 18825 89
imp 18826 89
all 18827
imp 18828 89
mp 373 1738 1738
intro 18830
intro 18831
mp 375 1738 18832
intro 18833
dne 18834
+ 13614 5
= 18836 618
imp 18837 89
all 18838
imp 18839 89
imp 18840 89
imp 7072 18841
imp 18842 89
imp 18843 89
all 18844
imp 18845 89
= 6 363
imp 18847 89
= 11470 618
imp 18849 89
all 18850
imp 18851 89
+ 628 168
= 18853 363
imp 18854 89
all 18855
imp 18856 89
imp 18857 89
imp 18852 18858
imp 18859 89
spec 18844 6 1738
imp 5071 89
= 11475 5
imp 18863 89
all 18864
imp 18865 89
imp 18862 18866
imp 5026 18867
spec 210 6 1738
spec 18868 363 18869
mp 12759 18870 1738
mp 18848 18871 1738
mp 18852 1738 18872
+ 368 6
= 18874 168
spec 18855 1 1738
+ 625 168
= 18877 1
s 369
s 13604
= 18880 193
refl 18879
law 18882
subst 18881 369 17 1738 18883
addS 368 5
law 18885
subst 18878 18879 168 18884 18886
mp 18875 18876 18887
intro 18888
mp 18857 18873 18889
intro 18890
mp 18860 18861 18891
intro 18892
mp 18846 1738 18893
intro 18894
+ 628 0
= 18896 363
imp 18897 89
all 18898
imp 18899 89
imp 18900 89
imp 6638 18901
imp 18902 89
spec 18844 0 1738
spec 300 112 1738
mp 6638 1738 18905
* 363 193
+ 18907 0
= 18908 168
spec 18898 193 1738
+ 14026 0
= 18911 1
+ 368 363
= 13872 1
+ 64 1
+ 64 168
= 18915 18916
= 1 618
subst 7865 6 363 1738 7867
subst 18918 363 6 18919 8072
+ 58 6
refl 18921
law 18922
subst 18917 6 363 18920 18923
subst 18914 18874 168 18887 18924
mulS 363 1
law 18926
add0 18907
law 18928
subst 18912 18907 18913 18927 18929
subst 18912 18913 168 18925 18930
mp 18909 18910 18931
intro 18932
mp 18900 18906 18933
intro 18934
mp 18903 18904 18935
intro 18936
mp 18846 1738 18937
intro 18938
mp 18848 18895 18939
intro 18940
dne 18941
mp 18846 1738 18942
intro 18943
gen 18944
mp 372 18835 18945
intro 18946
dne 18947
intro 18948
mp 375 1738 13764
intro 18950
dne 18951
mp 367 18949 18952
mp 18829 1738 18953
intro 18954
gen 18955
mp 378 1738 18956
intro 18957
dne 18958
intro 18959
gen 18960
mp 18778 18818 18961
gen 18962
mp 381 18766 18963
intro 18964
= 8 363
imp 18966 89
all 18967
imp 18968 89
imp 18969 348
imp 309 18970
all 18971
imp 18972 352
imp 18973 89
imp 18974 89
imp 309 18975
imp 18976 89
imp 18977 89
all 18978
imp 18979 89
imp 360 18980
all 18981
imp 1732 348
imp 309 18983
all 18984
imp 18985 200
imp 18986 89
imp 18987 89
imp 309 18988
imp 18989 89
imp 18990 89
all 18991
imp 18992 89
ind 360
= 59 168
imp 18995 89
all 18996
imp 18997 89
imp 1732 18998
imp 309 18999
all 19000
imp 102 89
imp 19001 19002
imp 19003 89
imp 19004 89
imp 300 19005
imp 19006 89
spec 18991 193 1738
= 296 0
imp 19009 89
all 19010
imp 19011 89
spec 181 0 1738
spec 5194 1 5195
spec 5193 0 19014
mp 309 19015 1738
mp 1732 19016 1738
mp 19012 19013 19017
intro 19018
dne 19019
intro 19020
intro 19021
gen 19022
mp 19001 1738 19023
mp 102 19024 13397
intro 19025
mp 19004 18799 19026
intro 19027
mp 19007 19008 19028
intro 19029
mp 18993 18994 19030
= 8 618
imp 19032 89
all 19033
imp 19034 89
imp 19035 348
imp 309 19036
all 19037
imp 692 89
imp 19038 19039
imp 19040 89
imp 19041 89
imp 309 19042
imp 19043 89
imp 19044 89
all 19045
imp 19046 89
* 5 168
= 296 19048
imp 19049 89
all 19050
imp 19051 89
* 17 363
= 59 19053
imp 19054 89
all 19055
imp 19056 89
imp 18969 19057
imp 309 19058
all 19059
= 113 19048
imp 19061 89
all 19062
imp 19063 89
imp 19064 89
imp 19060 19065
imp 19066 89
imp 19067 89
imp 19052 19068
imp 19069 89
spec 19045 18349 1738
spec 315 6 9274
mp 309 19072 1738
spec 300 5 1738
mp 6981 19073 19074
mp 19052 1738 19075
imp 7865 89
= 70 112
imp 19078 89
all 19079
imp 19080 89
= 70 148
imp 19082 89
all 19083
imp 19084 89
imp 19081 19085
spec 329 1 1738
spec 328 5 19087
spec 19086 168 19088
imp 428 476
imp 309 19090
spec 19091 1 1738
mp 309 19092 1738
spec 331 17 16491
spec 209 168 16489
mp 18969 19095 1738
mp 19077 19096 1738
mp 367 19094 19097
mp 344 19093 19098
mp 348 19089 19099
mp 19057 1738 19100
intro 19101
= 64 19048
spec 19055 5 1738
= 5750 19053
subst 3538 1 168 1738 3837
* 1 363
= 368 19107
spec 66 168 1738
spec 19108 5 19109
subst 19105 168 1 19106 19110
mp 19103 19104 19111
intro 19112
mp 19057 1738 19113
intro 19114
mp 19077 19102 19115
intro 19116
dne 19117
intro 19118
intro 19119
gen 19120
mp 19060 1738 19121
= 8 19048
imp 19123 89
all 19124
imp 19125 89
spec 11041 1 11042
spec 14248 18349 19127
mp 121 19128 1738
spec 339 1 1738
spec 338 6 19130
mp 6981 19131 19074
mp 19126 19129 19132
mp 19064 19122 19133
intro 19134
mp 19067 19076 19135
intro 19136
mp 19070 19071 19137
intro 19138
intro 19139
mp 121 1738 1738
intro 19141
intro 19142
mp 353 1738 19143
intro 19144
dne 19145
mp 121 19140 19146
intro 19147
mp 351 1738 1738
intro 19149
intro 19150
mp 353 1738 19151
intro 19152
dne 19153
mp 351 19148 19154
intro 19155
mp 354 1738 1738
intro 19157
intro 19158
mp 356 1738 19159
intro 19160
dne 19161
mp 354 19156 19162
intro 19163
mp 356 1738 12725
intro 19165
dne 19166
mp 309 19164 19167
intro 19168
mp 357 19169 1738
mp 19047 1738 19170
intro 19171
gen 19172
mp 359 1738 19173
intro 19174
dne 19175
intro 19176
gen 19177
mp 18982 19031 19178
gen 19179
mp 362 18965 19180
intro 19181
+ 7946 1
= 19183 69
imp 19184 89
all 19185
imp 19186 89
= 25 7946
imp 19188 89
all 19189
imp 19190 89
= 113 4323
imp 19192 89
all 19193
imp 19194 89
+ 4323 1
= 19196 5
imp 19197 89
all 19198
imp 19199 89
imp 19200 121
imp 19195 19201
spec 14249 1682 14250
spec 19202 59 19203
= 5 1682
spec 4463 1682 4464
= 1 7946
refl 1682
law 19208
subst 19207 1682 5 9777 19209
mp 19205 19206 19210
mp 19191 19204 19211
= 19196 148
imp 19213 89
all 19214
imp 19215 89
imp 309 19216
imp 16311 19217
= 147 1562
imp 19219 89
all 19220
imp 19221 89
imp 108 19222
imp 5946 19223
all 19224
spec 4815 5 4816
spec 19225 51 19226
spec 19218 1 19227
mp 5151 19228 5206
mp 309 19229 1738
mp 19187 19212 19230
intro 19231
gen 19232
gen 19233
mp 340 19182 19234
intro 19235
+ 3694 1
= 19237 5077
imp 19238 89
all 19239
imp 19240 89
= 2793 18
imp 19242 89
all 19243
imp 19244 89
imp 19245 8925
all 19246
spec 166 5 1738
spec 19247 1 19248
spec 164 51 19249
= 169 5077
imp 19251 89
all 19252
imp 19253 89
= 19237 168
imp 19255 89
all 19256
imp 19257 89
+ 2780 1
= 19259 363
imp 19260 89
all 19261
imp 19262 89
= 19259 5
imp 19264 89
all 19265
imp 19266 89
imp 5026 19267
imp 19263 19268
+ 2782 1
= 19270 17
imp 19271 89
all 19272
imp 19273 89
= 19270 5
imp 19275 89
all 19276
imp 19277 89
imp 108 19278
imp 19274 19279
all 19280
spec 125 5077 1738
spec 19281 6 19282
spec 19269 5577 19283
= 5077 6
imp 5082 19267
spec 110 5077 1738
spec 19286 6 19287
subst 7865 6 3647 5107 7867
subst 5082 3647 6 19289 5080
mp 19285 19288 19290
mp 19258 19284 19291
= 7 5077
imp 19293 89
all 19294
imp 19295 89
imp 186 5026
imp 6690 19297
spec 5039 193 5041
spec 19298 5577 19299
mp 173 19300 1738
= 193 5577
imp 6038 186
spec 110 193 1738
spec 19303 5577 19304
subst 6041 5577 296 6040 6055
subst 6038 296 5577 19306 6057
mp 19302 19305 19307
mp 19296 19301 19308
mp 19254 19292 19309
mp 19241 19250 19310
intro 19311
gen 19312
gen 19313
mp 333 19236 19314
intro 19315
= 5579 413
imp 19317 89
all 19318
imp 19319 89
* 112 64
= 19321 69
spec 19318 64 1738
* 127 8049
= 19324 1
* 318 5
* 1562 17
= 19327 5750
refl 19326
law 19329
subst 19328 318 17 1738 19330
= 1 19327
spec 9949 5 9955
subst 19332 19326 19321 19333 19330
subst 19325 19326 69 19331 19334
mp 19322 19323 19335
intro 19336
mp 19320 1738 19337
intro 19338
gen 19339
mp 321 1738 19340
intro 19341
dne 19342
intro 19343
gen 19344
gen 19345
gen 19346
mp 330 19316 19347
intro 19348
+ 4307 1
= 19350 69
imp 19351 89
all 19352
imp 19353 89
= 296 4307
imp 19355 89
all 19356
imp 19357 89
= 19350 5
imp 19359 89
all 19360
imp 19361 89
imp 19362 309
imp 19358 19363
spec 5194 4307 5195
spec 19364 59 19365
= 51 4307
imp 4487 309
spec 110 51 1738
spec 19368 4307 19369
= 1 4307
refl 4307
law 19372
subst 19371 4307 51 4308 19373
mp 19367 19370 19374
mp 19358 19366 19375
= 19350 148
imp 19377 89
all 19378
imp 19379 89
imp 309 19380
imp 553 19381
= 14296 1562
imp 19383 89
all 19384
imp 19385 89
imp 108 19386
imp 424 19387
all 19388
spec 14311 5 14312
spec 19389 51 19390
spec 19382 1 19391
mp 305 19392 1738
mp 309 19393 1738
mp 19354 19376 19394
intro 19395
intro 19396
gen 19397
gen 19398
mp 317 19349 19399
intro 19400
gen 6987
mp 301 19401 19402
intro 19403
= 51 232
imp 19405 89
all 19406
imp 19407 89
imp 19408 89
imp 230 19409
imp 19410 89
= 51 251
imp 19412 89
all 19413
imp 19414 89
imp 19415 89
imp 249 19416
imp 19417 89
s 5040
+ 19419 1
= 19420 265
imp 19421 89
all 19422
imp 19423 89
+ 270 5040
= 51 19425
imp 19426 89
all 19427
imp 19428 89
imp 19429 89
imp 19424 19430
imp 19431 89
imp 19418 19432
imp 243 19433
all 19434
all 19435
imp 19411 89
imp 19436 19437
imp 19438 89
imp 19439 89
imp 19411 19440
imp 19441 89
imp 19442 89
all 19443
imp 19444 89
spec 292 51 1738
s 4307
= 224 19447
imp 19448 89
all 19449
imp 19450 89
* 1 19447
+ 19452 51
= 51 19453
imp 19454 89
all 19455
imp 19456 89
imp 19457 89
imp 19451 19458
imp 19459 89
* 168 51
s 19461
= 7 19462
imp 19463 89
all 19464
imp 19465 89
* 1 19462
+ 19467 5
= 51 19468
imp 19469 89
all 19470
imp 19471 89
imp 19472 89
imp 19466 19473
imp 19474 89
+ 5589 1
* 263 51
s 19477
= 19476 19478
imp 19479 89
all 19480
imp 19481 89
* 1 19478
+ 19483 5566
= 51 19484
imp 19485 89
all 19486
imp 19487 89
imp 19488 89
imp 19482 19489
imp 19490 89
imp 19475 19491
imp 243 19492
all 19493
all 19494
imp 19460 89
imp 19495 19496
imp 19497 89
imp 19498 89
imp 19460 19499
imp 19500 89
spec 19443 51 1738
+ 223 0
= 19503 19447
spec 19449 0 1738
= 19503 1
+ 51 51
= 1 19447
= 19447 1
= 1 19507
= 19507 1
+ 51 0
s 19512
= 19513 193
add0 51
law 19515
refl 19513
law 19517
subst 19514 19512 51 19516 19518
addS 51 0
law 19520
subst 19511 19513 223 19519 19521
refl 19507
law 19523
subst 19510 19507 223 19522 19524
= 19447 193
refl 19447
law 19527
subst 19526 4307 51 4308 19528
subst 19509 223 19507 19525 19529
subst 19508 19447 19507 19530 19528
+ 19507 0
add0 19507
law 19533
= 19503 6043
refl 19503
law 19536
subst 19535 223 19507 19525 19537
subst 19506 19532 19507 19534 19538
subst 19506 19507 19447 19531 19539
mp 19504 19505 19540
intro 19541
mp 19451 1738 19542
* 0 19447
+ 19544 51
= 51 19545
spec 19455 0 1738
= 1 19545
= 19545 1
+ 0 51
spec 3 51 1738
= 19545 5577
= 19544 1
* 0 19507
spec 49 19507 1738
= 19544 48
refl 19544
law 19557
subst 19556 19447 19507 19530 19558
subst 19553 19554 0 19555 19559
refl 19545
law 19561
subst 19552 19544 0 19560 19562
subst 19549 19550 51 19551 19563
subst 19548 19545 51 19564 19562
mp 19546 19547 19565
intro 19566
mp 19457 19543 19567
intro 19568
mp 19460 1738 19569
mp 19495 1738 12809
mp 19460 19571 19569
intro 19572
mp 19498 19570 19573
intro 19574
mp 19501 19502 19575
intro 19576
mp 19445 19446 19577
intro 19578
gen 19579
mp 295 19404 19580
intro 19581
imp 3538 89
spec 209 5 16489
imp 352 344
spec 206 5 1738
spec 19585 1 19586
mp 200 19587 1738
mp 204 19584 19588
subst 3538 1 5 1738 3837
mp 104 4465 19590
mp 108 1738 19591
intro 19592
mp 19583 19589 19593
intro 19594
gen 19595
gen 19596
mp 222 19582 19597
intro 19598
spec 5039 1 5041
spec 8758 5 19600
spec 11748 1 11749
mp 108 19602 1738
mp 187 19603 1738
mp 186 19601 19604
mp 204 19605 1738
mp 9062 9063 19606
intro 19607
dne 19608
intro 19609
intro 19610
gen 19611
gen 19612
mp 215 19599 19613
intro 19614
mp 192 18664 1738
spec 1395 1 1738
+ 618 5
= 19618 1
= 1 133
refl 135
law 19621
subst 19620 135 17 1738 19622
subst 1510 17 135 19623 4941
= 19618 128
+ 51 3671
+ 112 193
+ 127 6
= 1 19628
= 19628 1
+ 127 3647
= 19631 1
+ 51 2792
= 19633 296
spec 2747 1 2748
refl 2771
law 19636
subst 19634 113 3671 19635 19637
spec 2755 1 2761
subst 19632 2771 19626 19638 19639
= 19628 128
refl 19627
law 19642
subst 19641 193 296 6057 19643
subst 19630 2770 19626 19640 19644
subst 19629 19627 19626 19645 19643
+ 2721 1
+ 5721 5
= 19648 1
+ 5721 1
= 19650 2754
spec 16655 112 16656
spec 19651 1 19652
subst 19649 2771 19626 19638 19653
= 19618 13
refl 722
law 19656
subst 19655 363 2721 5771 19657
subst 19619 19647 19626 19654 19658
subst 19619 19626 19627 19646 19659
subst 19625 193 5 7037 19660
subst 19619 135 17 19624 19661
mp 8753 19617 19662
intro 19663
mp 1397 1738 19664
intro 19665
gen 19666
mp 196 19616 19667
intro 19668
dne 19669
mp 8756 1738 19670
intro 19671
= 112 113
subst 19673 0 1 6959 9809
subst 1737 25 5 1738 19674
mp 37 1738 19675
intro 19676
dne 19677
mp 8756 1738 19678
intro 19679
mp 192 19672 19680
intro 19681
dne 19682
mp 8756 1738 19683
intro 19684
gen 19685
mp 107 1738 19686
intro 19687
dne 19688
intro 19689
intro 19690
gen 19691
gen 19692
mp 211 19615 19693
intro 19694
= 8 168
imp 19696 89
all 19697
imp 19698 89
imp 894 19699
all 19700
imp 206 19701
all 19702
imp 97 89
imp 19704 1732
all 19705
ind 206
mp 97 1738 4233
intro 19708
dne 19709
intro 19710
gen 19711
mp 19706 19707 19712
= 25 363
imp 19714 89
all 19715
imp 19716 89
spec 175 1 1738
spec 174 17 19718
imp 19039 428
spec 19720 1 1738
mp 121 8921 1738
subst 5036 193 5 7037 19722
mp 8756 1738 19723
intro 19724
mp 352 19721 19725
mp 344 19719 19726
subst 19035 193 5 7037 19727
mp 19717 1738 19728
intro 19729
gen 19730
mp 196 19616 19731
intro 19732
dne 19733
mp 19699 1738 19734
intro 19735
spec 97 6 1738
subst 18969 0 1 6959 19737
mp 19699 1738 19738
intro 19739
mp 192 19736 19740
intro 19741
dne 19742
intro 19743
gen 19744
intro 19745
gen 19746
mp 19703 19713 19747
mp 207 19695 19748
intro 19749
= 193 0
imp 19751 89
= 6 193
imp 19753 89
all 19754
imp 19755 89
imp 19752 19756
imp 198 19757
all 19758
= 0 0
imp 19760 89
= 0 193
imp 19762 89
all 19763
imp 19764 89
imp 19761 19765
ind 198
mp 19760 1738 2712
intro 19768
dne 19769
intro 19770
mp 19766 19767 19771
= 193 193
spec 19754 1 1738
refl 193
law 19775
mp 19773 19774 19776
intro 19777
intro 19778
intro 19779
gen 19780
mp 19759 19772 19781
mp 199 19750 19782
intro 19783
mp 186 19601 1738
spec 110 1 1738
spec 109 5 19786
subst 1529 5 1 1738 4485
mp 3538 19787 19788
mp 204 19785 19789
mp 9062 9063 19790
intro 19791
intro 19792
gen 19793
gen 19794
mp 190 19784 19795
intro 19796
nz 1
law 19798
+ 5 193
= 19800 5083
+ 1 6
= 19802 6043
= 6 0
imp 19803 19804
+ 1 168
= 19806 13
= 168 5
imp 19807 19808
all 19809
spec 46 193 1738
spec 19810 0 19811
spec 19805 5 19812
+ 17 6
= 19814 1
= 1 5085
refl 5083
law 19817
subst 19816 5083 5 5089 19818
subst 17189 5 5083 19819 1738
= 3648 1
spec 3686 1 3692
subst 19821 16140 17186 17195 19822
= 19814 25
refl 19800
law 19825
subst 19824 193 296 6057 19826
subst 19815 16139 17186 19823 19827
subst 19815 17186 7 17206 19828
subst 19815 7 5083 19820 19829
mp 19801 19813 19830
mp 19751 19799 19831
mp 89 1738 19832
intro 19833
gen 19834
mp 179 1738 19835
intro 19836
dne 19837
intro 19838
gen 19839
mp 182 19797 19840
intro 19841
spec 6688 1 1738
= 8246 193
= 1 135
refl 25
law 19846
subst 19845 25 5 1738 19847
subst 1529 5 25 19848 4485
= 8246 1
+ 51 42
s 25
= 1 8247
= 8247 1
+ 42 51
+ 5 112
+ 19856 51
= 19857 1
+ 1 2719
spec 16141 17 16143
+ 1 3694
+ 5 2780
= 19862 8
refl 19861
law 19864
subst 19863 3694 2719 3697 19865
+ 19856 1
= 19867 3688
spec 22 17 14700
spec 19868 51 19869
subst 19858 19861 19859 19866 19870
subst 19858 19859 19851 19860 19871
s 42
= 1 19857
+ 42 0
s 19875
+ 19856 0
s 19877
= 19878 193
add0 42
law 19880
refl 19876
law 19882
subst 19879 19875 42 19881 19883
addS 42 0
law 19885
subst 19858 19876 19873 19884 19886
refl 19855
law 19888
subst 19874 19855 19873 19887 19889
= 8247 193
spec 3672 1 3673
refl 19852
law 19893
subst 19891 25 42 19892 19894
subst 19854 19873 19855 19890 19895
subst 19854 19855 19851 19872 19896
subst 19853 19852 19851 19897 19894
+ 2721 5
= 19899 1
+ 51 135
= 19901 296
refl 3685
law 19903
subst 19902 25 42 19892 19904
= 19647 2771
spec 16655 17 16656
spec 19906 1 19907
subst 19900 3685 19851 19905 19908
= 8246 13
refl 169
law 19911
subst 19910 168 2719 7508 19912
subst 19850 17196 19851 19909 19913
subst 19850 19851 19852 19898 19914
subst 19844 25 5 19849 19915
mp 170 19843 19916
intro 19917
mp 6690 1738 19918
intro 19919
gen 19920
mp 107 1738 19921
intro 19922
dne 19923
intro 19924
gen 19925
gen 19926
mp 176 19842 19927
intro 19928
spec 130 1 1738
+ 113 5
= 19931 18
= 2793 113
= 2792 112
imp 19933 19934
= 12294 8
= 12293 5
imp 19936 19937
all 19938
spec 40 113 1738
spec 19939 17 19940
spec 19935 5 19941
+ 2792 17
= 19943 1
+ 1 19856
+ 133 5
= 1 19946
= 19946 1
+ 9993 5
= 19949 1
+ 5 3671
spec 32 112 14998
+ 17 2792
= 19953 25
refl 3688
law 19955
subst 19954 113 3671 19635 19956
+ 9993 1
+ 17 128
= 19958 19959
spec 3705 112 3706
spec 19960 1 19961
subst 19950 3688 19951 19957 19962
subst 19950 19951 19945 19952 19963
= 19946 13
spec 2747 5 2748
refl 159
law 19967
subst 19965 135 19856 19966 19968
subst 19948 19867 19945 19964 19969
subst 19947 159 19945 19970 19968
+ 3671 5
+ 5 127
+ 19973 17
= 19974 1
+ 1 135
+ 5 133
= 19977 8
refl 19976
law 19979
subst 19978 135 19856 19966 19980
+ 19973 1
= 19982 2774
spec 22 112 14700
spec 19983 5 19984
subst 19975 19976 19945 19981 19985
= 19943 42
refl 19931
law 19988
subst 19987 113 3671 19635 19989
subst 19944 19972 19945 19986 19990
subst 19944 19945 159 19971 19991
subst 19944 159 18 1738 19992
mp 19932 19942 19993
mp 114 19930 19994
intro 19995
mp 132 1738 19996
intro 19997
gen 19998
mp 162 1738 19999
intro 20000
dne 20001
intro 20002
gen 20003
gen 20004
gen 20005
mp 167 19929 20006
intro 20007
= 5661 146
imp 20009 89
all 20010
imp 20011 89
= 5673 1163
imp 20013 89
all 20014
imp 20015 89
+ 5566 5579
+ 1163 20017
= 20018 146
spec 20014 20017 1738
+ 5571 64
+ 1468 20021
= 20022 1113
= 1 2682
refl 535
law 20025
subst 20024 535 127 1738 20026
subst 6254 127 535 20027 6810
* 2682 5
+ 5571 20029
+ 1468 20030
* 2682 1
= 20031 20032
= 1 2792
refl 113
law 20035
subst 20034 113 17 1738 20036
subst 1510 17 113 20037 4941
= 20031 1
+ 5566 854
+ 4541 20040
+ 64 20041
* 535 113
* 2682 2792
= 1 20044
= 20044 1
+ 5 259
* 20047 3671
* 3567 19973
= 20049 1
+ 64 5566
+ 4541 854
+ 20051 20052
+ 8049 5571
+ 992 11204
+ 20054 20055
= 20056 1
+ 5566 20052
+ 64 20058
+ 5571 20055
+ 8049 20060
= 20061 8058
+ 5571 4757
+ 992 5572
= 20063 20064
spec 17606 4541 17607
spec 20065 854 20066
refl 20059
law 20068
subst 20062 20058 20041 20067 20069
+ 20054 1
+ 8049 5572
= 20071 20072
spec 15488 5566 15489
spec 20073 20052 20074
subst 20057 20059 20042 20070 20075
* 5 3671
* 259 3671
+ 20077 20078
* 17 19973
* 572 19973
+ 20080 20081
= 20082 1
+ 20051 20078
+ 20054 20081
= 20085 20071
= 20081 1
+ 5214 1163
+ 5152 1468
= 20089 1
+ 4541 1163
+ 992 1468
= 20092 4757
spec 15203 112 15204
refl 20091
law 20095
subst 20093 1163 854 20094 20096
+ 1 1468
= 20089 20098
refl 20088
law 20100
subst 20099 5214 4541 15205 20101
subst 20090 20091 20052 20097 20102
* 579 8
+ 2446 17723
= 20104 20105
all 20106
spec 74 259 1738
spec 20107 1 20108
spec 7486 112 20109
subst 20087 20088 20052 20103 20110
refl 20084
law 20112
subst 20086 20078 20052 20111 20113
+ 1 20081
= 20082 20115
= 20080 1
+ 59 5566
+ 69 5571
= 20119 5573
refl 20118
law 20121
subst 20120 59 64 16696 20122
spec 14765 1 14766
spec 72 112 20124
subst 20117 20118 20051 20123 20125
refl 20079
law 20127
subst 20116 20077 20051 20126 20128
subst 20083 20084 20053 20114 20129
* 3567 1
+ 70 7484
= 20131 20132
* 135 1
+ 318 59
= 20134 20135
all 20136
spec 80 5 1738
spec 20137 259 20138
spec 20133 3671 20139
subst 20050 20079 20053 20130 20140
subst 20050 20053 20042 20076 20141
* 20047 113
* 3567 2792
= 20144 20131
refl 20143
law 20146
subst 20145 113 3671 19635 20147
* 1 2792
= 20044 20149
spec 14855 5 14856
refl 20043
law 20152
subst 20150 535 20047 20151 20153
subst 20046 20143 20048 20148 20154
subst 20046 20048 20042 20142 20155
subst 20045 20043 20042 20156 20153
+ 4541 5566
+ 64 20158
+ 854 20159
+ 992 5571
+ 8049 20161
+ 11204 20162
= 20163 1
+ 854 20158
+ 64 20165
+ 11204 20161
+ 8049 20167
= 20168 8058
= 20167 1
+ 854 5566
+ 4541 20171
+ 11204 5571
+ 992 20173
= 20174 4757
+ 11204 1
+ 1 11204
= 20176 20177
spec 15 854 1738
spec 20178 5566 20179
refl 20172
law 20181
subst 20175 20171 20040 20180 20182
+ 11204 4757
+ 992 20176
= 20184 20185
+ 11231 8
+ 11231 1
+ 5 20188
= 20187 20189
all 20190
spec 34 854 1738
spec 20191 4541 20192
spec 20186 5566 20193
subst 20170 20172 20041 20183 20194
refl 20166
law 20196
subst 20169 20165 20041 20195 20197
+ 11204 8058
+ 8049 20176
= 20199 20200
spec 20191 64 20192
spec 20201 20158 20202
subst 20164 20166 20042 20198 20203
* 535 1
+ 5566 20205
+ 854 20206
+ 11204 20030
= 20208 20176
= 20030 1
+ 64 4541
+ 5566 20211
+ 8049 992
+ 5571 20213
= 20214 1
+ 5566 4541
+ 64 20216
+ 5571 992
+ 8049 20218
= 20219 8058
spec 5574 4541 5575
refl 20217
law 20222
subst 20220 20216 20158 20221 20223
+ 5571 8058
= 20225 20072
spec 17606 64 17607
spec 20226 4541 20227
subst 20215 20217 20159 20224 20228
= 20030 5572
= 20029 1
* 20047 1
* 3567 5
= 20233 1
+ 59 5214
+ 69 5152
= 20236 1
+ 64 5214
+ 8049 5152
= 20239 8058
refl 20238
law 20241
subst 20240 5214 4541 15205 20242
= 20236 15209
refl 20235
law 20245
subst 20244 59 64 16696 20246
subst 20237 20238 20211 20243 20247
spec 20133 1 20139
subst 20234 20235 20211 20248 20249
= 20029 64
refl 20205
law 20252
subst 20251 535 20047 20151 20253
subst 20231 20232 20211 20250 20254
refl 20206
law 20256
subst 20230 20205 20211 20255 20257
subst 20210 20212 20159 20229 20258
refl 20207
law 20260
subst 20209 20206 20159 20259 20261
+ 1 20030
= 20031 20263
+ 1163 20206
refl 20265
law 20266
subst 20264 1163 854 20094 20267
subst 20039 20207 20160 20262 20268
subst 20039 20160 20042 20204 20269
subst 20039 20042 20043 20157 20270
subst 20033 113 17 20038 20271
subst 20023 535 127 20028 20272
mp 20019 20020 20273
intro 20274
mp 20016 1738 20275
intro 20276
gen 20277
mp 116 1738 20278
intro 20279
dne 20280
mp 20012 1738 20281
intro 20282
gen 20283
mp 131 1738 20284
intro 20285
dne 20286
intro 20287
intro 20288
gen 20289
gen 20290
gen 20291
gen 20292
mp 158 20008 20293
intro 20294
+ 8215 1
= 20296 133
imp 20297 89
all 20298
imp 20299 89
+ 1166 1
= 20301 8215
imp 20302 89
all 20303
imp 20304 89
+ 8215 8
= 20306 133
spec 20303 8 1738
+ 1166 18
= 20309 3671
+ 2682 1
= 20309 20311
= 20309 1
+ 5 10026
+ 1 20314
+ 535 113
+ 2682 2792
= 1 20317
= 20317 1
+ 20047 3671
+ 3567 19973
= 20321 1
+ 1 10026
+ 5 20323
spec 32 10026 14998
+ 259 3671
+ 5 20326
+ 572 19973
+ 17 20328
= 20329 25
= 20328 1
+ 1 8215
+ 5 1166
= 20333 8
spec 14855 112 14856
refl 20332
law 20336
subst 20334 8215 10026 20335 20337
+ 579 8
+ 5 1804
= 20339 20340
all 20341
spec 34 259 1738
spec 20342 1 20343
spec 10013 112 20344
subst 20331 20332 20323 20338 20345
refl 20327
law 20347
subst 20330 20326 20323 20346 20348
+ 3567 1
+ 17 1341
= 20350 20351
spec 3705 259 3706
spec 20352 3671 20353
subst 20322 20327 20324 20349 20354
subst 20322 20324 20315 20325 20355
+ 20047 113
+ 3567 2792
= 20358 20350
refl 20357
law 20360
subst 20359 113 3671 19635 20361
+ 1 2792
= 20317 20363
refl 20316
law 20365
subst 20364 535 20047 20151 20366
subst 20319 20357 20320 20362 20367
subst 20319 20320 20315 20356 20368
subst 20318 20316 20315 20369 20366
+ 10026 13
+ 127 572
+ 20372 3665
= 20373 1
+ 1 20047
+ 112 20375
+ 5 3567
+ 127 20377
= 20378 1
+ 112 20047
+ 1 20380
+ 127 3567
+ 5 20382
= 20383 8
+ 127 25
= 20385 19959
spec 2759 5 2760
spec 20386 259 20387
refl 20381
law 20389
subst 20384 20380 20314 20388 20390
spec 2775 20047 15141
subst 20379 20381 20315 20391 20392
+ 259 13
+ 112 20394
+ 572 3665
+ 127 20396
= 20397 128
= 20396 1
+ 1 535
+ 5 2682
= 20401 8
refl 20400
law 20403
subst 20402 535 20047 20151 20404
spec 10013 5 20344
subst 20399 20400 20375 20405 20406
refl 20395
law 20408
subst 20398 20394 20375 20407 20409
+ 20372 1
+ 127 1341
= 20411 20412
= 7809 2756
all 20414
spec 23 112 1738
spec 20415 259 20416
spec 20413 13 20417
subst 20374 20395 20376 20410 20418
subst 20374 20376 20315 20393 20419
+ 10026 8
+ 20372 18
= 20422 20411
refl 20421
law 20424
subst 20423 8 13 14944 20425
+ 1 18
= 20309 20427
refl 20306
law 20429
subst 20428 8215 10026 20335 20430
subst 20313 20421 20371 20426 20431
subst 20313 20371 20315 20420 20432
subst 20313 20315 20316 20370 20433
subst 20312 113 17 20038 20434
subst 20310 535 127 20028 20435
mp 20307 20308 20436
intro 20437
mp 20305 1738 20438
intro 20439
gen 20440
mp 116 1738 20441
intro 20442
dne 20443
mp 20300 1738 20444
intro 20445
gen 20446
mp 131 1738 20447
intro 20448
dne 20449
intro 20450
intro 20451
gen 20452
gen 20453
gen 20454
gen 20455
mp 145 20295 20456
intro 20457
= 2773 17
spec 4803 8 1738
+ 259 18
= 20461 1
= 20461 13
= 1 12293
subst 20464 2792 112 1738 12410
refl 112
law 20466
subst 6193 112 2792 20465 20467
+ 1 19973
+ 12293 5
= 1 20470
= 20470 1
+ 12573 5
= 20473 1
+ 5 2746
spec 32 127 14998
+ 17 535
= 20477 25
spec 7459 1 7460
refl 2774
law 20480
subst 20478 128 2746 20479 20481
+ 12573 1
+ 17 1285
= 20483 20484
spec 3705 127 3706
spec 20485 1 20486
subst 20474 2774 20475 20482 20487
subst 20474 20475 20469 20476 20488
= 20470 13
spec 7459 5 7460
refl 2793
law 20492
subst 20490 2792 19973 20491 20493
subst 20472 19982 20469 20489 20494
subst 20471 2793 20469 20495 20493
+ 127 13
+ 259 3665
= 20498 1
+ 5 12293
= 20500 8
refl 20363
law 20502
subst 20501 2792 19973 20491 20503
spec 10014 1 10015
spec 2758 5 20505
subst 20499 20363 20469 20504 20506
= 20461 1285
refl 2773
law 20509
subst 20508 8 13 14944 20510
subst 20462 20497 20469 20507 20511
subst 20462 20469 2793 20496 20512
subst 20463 2792 112 20468 20513
subst 20462 113 17 20038 20514
mp 20459 20460 20515
intro 20516
mp 4805 1738 20517
intro 20518
gen 20519
mp 116 1738 20520
intro 20521
dne 20522
mp 8925 1738 20523
intro 20524
gen 20525
mp 116 1738 20526
intro 20527
dne 20528
intro 20529
intro 20530
gen 20531
gen 20532
gen 20533
mp 126 20458 20534
intro 20535
= 5083 1
spec 106 0 1738
= 5085 1
subst 20539 5 1 1738 5089
mp 20537 20538 20540
intro 20541
intro 20542
gen 20543
gen 20544
mp 111 20536 20545
intro 20546
= 5577 193
spec 100 51 1738
= 1 6
subst 20550 193 296 6057 19776
subst 6042 296 193 20551 6040
mp 20548 20549 20552
intro 20553
gen 20554
mp 103 20547 20555
intro 20556
spec 95 1 1738
mp 3 20558 6372
intro 20559
gen 20560
mp 98 20557 20561
intro 20562
= 6043 1
spec 90 0 1738
mp 20564 20565 6047
intro 20566
gen 20567
mp 93 20563 20568
intro 20569
* 69 193
* 5 193
* 17 20572
= 20571 20573
imp 84 20574
all 20575
* 59 0
* 1 0
* 5 20578
= 20577 20579
ind 84
* 69 0
= 20582 1
* 5 0
= 7272 70
= 1 20584
mul0 1
law 20587
refl 20578
law 20589
subst 20586 20578 0 20588 20590
refl 20584
law 20592
subst 20585 0 20578 20591 20593
= 1 7272
mul0 5
law 20596
subst 20595 20584 0 20597 20593
subst 2703 20584 20579 20594 20598
mul0 59
law 20600
subst 20583 0 20579 20599 20601
mp 20580 20581 20602
* 413 6
= 20604 1
+ 82 69
* 413 5
+ 20607 413
= 20608 1
+ 83 69
+ 17829 413
= 20611 1
+ 59 5
* 17 20613
+ 69 17
* 112 20615
= 20616 318
= 1 1424
mulS 5 1
law 20619
refl 20572
law 20621
subst 20618 20572 20613 20620 20622
refl 20614
law 20624
subst 20617 20613 20572 20623 20625
= 1 20616
* 112 1412
+ 17829 318
= 20628 20629
spec 7967 59 7968
spec 20630 5 20631
subst 20627 20614 20610 20632 20625
subst 20612 20614 20573 20626 20633
= 20608 8166
refl 20606
law 20636
subst 20635 82 83 1738 20637
subst 20609 20610 20573 20634 20638
mulS 69 1
law 20640
subst 20605 20606 20573 20639 20641
intro 20642
gen 20643
mp 20576 20603 20644
gen 20645
gen 20646
mp 87 20570 20647
intro 20648
* 1434 5
= 20650 1
* 1 18
* 5 1434
= 20653 1
+ 5750 64
+ 5566 8049
= 20656 1
+ 70 64
+ 148 8049
= 20659 1437
spec 66 1 1738
spec 65 5 20661
refl 20658
law 20663
subst 20660 64 59 20662 20664
= 20656 8050
spec 65 17 20661
refl 20655
law 20668
subst 20666 5750 70 20667 20669
subst 20657 20658 77 20665 20670
* 5 113
+ 5566 59
= 20672 20673
spec 73 17 14799
spec 20674 5 20675
subst 20654 20655 77 20671 20676
* 1434 1
* 1 1434
= 20678 20679
spec 66 18 1738
spec 20680 1 20681
subst 20651 20652 77 20677 20682
gen 20683
gen 20684
gen 20685
mp 81 20649 20686
intro 20687
* 17 19800
+ 69 7892
= 20689 20690
imp 72 20691
all 20692
* 5 6043
+ 59 20584
= 20694 20695
ind 72
* 17 5083
= 20698 1
= 69 1
+ 59 0
+ 69 0
= 20702 1412
refl 20701
law 20704
subst 20703 0 20584 20598 20705
= 1 20702
add0 59
law 20708
subst 20707 20701 59 20709 20705
subst 20700 20701 20695 20706 20710
= 20698 70
refl 20694
law 20713
subst 20712 6043 1 6047 20714
subst 20699 59 20695 20711 20715
mp 20696 20697 20716
* 112 19814
= 20718 1
* 17 9
* 112 3566
= 20721 1
+ 68 17
* 112 18
+ 20724 112
= 20725 1
+ 71 17
+ 413 148
+ 20728 112
= 20729 1
+ 69 7849
+ 413 7804
= 20732 1582
= 1 7871
mulS 17 1
law 20735
subst 20734 7892 7849 20736 7975
refl 20731
law 20738
subst 20733 7849 7892 20737 20739
+ 20728 1
+ 413 1437
= 20741 20742
+ 6434 1
+ 1552 8
= 20744 20745
all 20746
spec 23 69 1738
spec 20747 70 20748
spec 20743 17 20749
subst 20730 20731 20690 20740 20750
= 20725 3671
refl 20723
law 20753
subst 20752 68 71 1738 20754
subst 20726 20727 20690 20751 20755
mulS 17 8
law 20757
subst 20722 20723 20690 20756 20758
= 20718 318
addS 5 1
law 20761
refl 20689
law 20763
subst 20760 19800 9 20762 20764
subst 20719 20720 20690 20759 20765
intro 20766
gen 20767
mp 20693 20717 20768
gen 20769
gen 20770
mp 75 20688 20771
intro 20772
= 20572 18682
imp 65 20774
all 20775
= 20578 48
ind 65
= 20584 1
= 1 6375
spec 49 1 1738
refl 48
law 20782
subst 20780 48 0 20781 20783
subst 20779 0 48 20784 20588
mp 20777 20778 20785
= 1424 1
= 20615 1
+ 64 5
* 6 17
= 1 20790
spec 62 1 1738
spec 61 5 20792
refl 18682
law 20794
subst 20791 18682 20789 20793 20795
= 20615 42
refl 20613
law 20798
subst 20797 59 64 1738 20799
subst 20788 20789 18682 20796 20800
subst 20787 20613 18682 20801 20620
intro 20802
gen 20803
mp 20776 20786 20804
gen 20805
mp 67 20773 20806
intro 20807
* 6 193
+ 20572 193
= 20809 20810
imp 61 20811
all 20812
+ 20578 0
= 18800 20814
ind 61
= 18804 1
+ 20584 0
= 1 20818
add0 20578
law 20820
refl 20814
law 20822
subst 20819 20814 20578 20821 20823
subst 2703 20578 20814 20824 20591
subst 20817 0 20814 20825 18808
mp 20815 20816 20826
* 168 6
= 20828 1
+ 6703 168
= 20830 1
+ 60 6
+ 69 5
+ 20833 168
= 20834 1
+ 60 5
s 20836
+ 20833 17
s 20838
= 20839 1
+ 20613 1
s 20841
+ 20615 5
s 20843
= 20844 1
+ 20613 193
+ 20615 6
= 20847 19802
refl 20846
law 20849
subst 20848 20613 20572 20623 20850
= 1 20847
addS 20613 1
law 20853
subst 20852 20846 20842 20854 20850
subst 20845 20846 20810 20851 20855
= 20839 193
+ 20833 1
+ 1412 5
= 20858 20859
+ 505 1
+ 1582 5
= 20861 20862
all 20863
spec 29 59 1738
spec 20864 1 20865
spec 20860 5 20866
refl 20837
law 20868
subst 20857 20836 20841 20867 20869
subst 20840 20842 20810 20856 20870
addS 60 5
law 20872
subst 20835 20837 20810 20871 20873
= 20830 19806
subst 20875 58 60 1738 18923
subst 20831 20832 20810 20874 20876
mulS 6 1
law 20878
subst 20829 18921 20810 20877 20879
intro 20880
gen 20881
mp 20813 20827 20882
gen 20883
mp 63 20808 20884
intro 20885
* 51 193
= 20887 193
imp 56 20888
all 20889
* 51 0
= 20891 0
ind 56
mul0 51
law 20894
mp 20892 20893 20895
* 51 6
= 20897 1
+ 55 51
+ 225 51
= 20900 1
+ 55 0
s 20902
+ 225 0
s 20904
= 20905 1
s 55
= 226 193
refl 20907
law 20909
subst 20908 55 1 1738 20910
= 20905 193
add0 55
law 20913
refl 20903
law 20915
subst 20912 20902 55 20914 20916
subst 20906 20907 193 20911 20917
addS 55 0
law 20919
subst 20901 20903 193 20918 20920
mulS 51 1
law 20922
subst 20898 20899 193 20921 20923
intro 20924
gen 20925
mp 20890 20896 20926
mp 57 20886 20927
intro 20928
= 1682 1
+ 20578 1
+ 20584 5
= 20932 1
= 20932 13
refl 20931
law 20935
subst 20934 20578 0 20588 20936
subst 20933 2 1 6372 20937
mulS 1 0
law 20939
subst 20930 20931 1 20938 20940
gen 20941
mp 54 20929 20942
intro 20943
* 0 193
= 20945 0
imp 49 20946
all 20947
* 0 0
= 20949 0
ind 49
mul0 0
law 20952
mp 20950 20951 20953
* 0 6
= 20955 1
+ 48 0
+ 6375 0
= 20958 1
add0 48
law 20960
subst 20959 48 0 1738 20961
mulS 0 1
law 20963
subst 20956 20957 0 20962 20964
intro 20965
gen 20966
mp 20948 20954 20967
mp 50 20944 20968
intro 20969
= 113 25
imp 20971 10367
= 128 8
imp 20973 6452
all 20974
spec 40 17 1738
spec 20975 5 20976
spec 20972 1 20977
= 135 1
= 19856 1
spec 14 5 6039
subst 20980 13 8 20981 1738
subst 20979 42 8 20982 19892
mp 36 20978 20983
intro 20984
gen 20985
gen 20986
gen 20987
mp 47 20970 20988
intro 20989
+ 17 193
= 20991 19800
imp 20992 37
imp 38 20993
all 20994
= 5083 6043
imp 20996 104
ind 38
subst 20539 6043 1 6047 1738
subst 1569 5083 1 20999 19819
intro 21000
mp 20997 20998 21001
= 19852 9
inj 25 8
law 21004
+ 112 6
= 21006 1
subst 21007 19800 9 20762 1738
= 1 21006
addS 17 1
law 21010
refl 20991
law 21012
subst 21009 20991 19852 21011 21013
subst 19854 20991 9 21008 21014
mp 21003 21005 21015
mp 36 1738 21016
intro 21017
intro 21018
gen 21019
mp 20995 21002 21020
gen 21021
gen 21022
mp 41 20990 21023
intro 21024
+ 112 18
= 21026 1
+ 1434 5
= 21028 1
+ 3665 1
spec 3703 1 3707
= 21028 13
refl 19
law 21033
subst 21032 18 3665 3674 21034
subst 21029 21030 31 21031 21035
= 1 21028
+ 1434 1
= 21038 15405
spec 2795 5 2796
spec 21039 1 21040
subst 21037 19 20 21041 21034
subst 21027 19 31 21036 21042
gen 21043
gen 21044
gen 21045
mp 35 21025 21046
intro 21047
+ 17 13
+ 135 17
= 1 21050
spec 2795 1 2796
spec 3704 5 21052
refl 26
law 21054
subst 21051 26 21049 21053 21055
= 21026 113
refl 20
law 21058
subst 21057 8 13 14944 21059
subst 21027 21049 26 21056 21060
subst 21029 20 26 21061 21041
gen 21062
gen 21063
gen 21064
mp 30 21048 21065
intro 21066
+ 18 193
+ 17 19800
= 21068 21069
imp 21 21070
all 21071
+ 8 0
+ 5 6043
= 21073 21074
ind 21
+ 18 0
= 21077 1
= 18 25
= 1 5083
refl 6043
law 21081
subst 21080 6043 1 6047 21082
refl 8
law 21084
subst 21079 1 6043 21083 21085
add0 8
law 21087
subst 21078 8 21074 21086 21088
mp 21075 21076 21089
+ 1434 6
= 21091 1
s 19
s 21028
= 21094 1
s 20
s 21026
= 21097 1
+ 17 9
+ 112 3566
= 21100 113
= 1 19814
subst 21102 19800 9 20762 19826
refl 21099
law 21104
subst 21101 9 19800 21103 21105
= 1 21100
addS 17 8
law 21108
subst 21107 21099 21096 21109 21105
subst 21098 21099 21069 21106 21110
= 21094 193
refl 21093
law 21113
subst 21112 19 20 1738 21114
subst 21095 21096 21069 21111 21115
addS 18 1
law 21117
subst 21092 21093 21069 21116 21118
intro 21119
gen 21120
mp 21072 21090 21121
gen 21122
gen 21123
mp 24 21067 21124
intro 21125
= 19800 17181
imp 14 21127
all 21128
= 6043 2
ind 14
+ 0 5
= 1 21132
refl 2
law 21134
subst 21133 2 1 6372 21135
subst 20537 1 2 21136 6047
mp 21130 21131 21137
= 3566 1
s 13
= 1 17184
spec 11 1 1738
spec 10 5 21142
subst 21141 17181 21140 21143 17212
= 3566 193
refl 9
law 21146
subst 21145 8 13 1738 21147
subst 21139 21140 17181 21144 21148
subst 19815 9 17181 21149 20762
intro 21150
gen 21151
mp 21129 21138 21152
gen 21153
mp 16 21126 21154
intro 21155
+ 6 193
s 19800
= 21157 21158
imp 10 21159
all 21160
+ 193 0
= 21162 6044
ind 10
+ 6 0
= 21165 1
subst 19753 1 6043 21083 19776
add0 193
law 21168
subst 21166 193 6044 21167 21169
mp 21163 21164 21170
+ 168 6
= 21172 1
s 7
s 17187
= 21175 1
s 9
s 3566
= 21178 193
refl 21177
law 21180
subst 21179 9 19800 21103 21181
= 21175 193
refl 21174
law 21184
subst 21183 7 9 1738 21185
subst 21176 21177 21158 21182 21186
addS 6 1
law 21188
subst 21173 21174 21158 21187 21189
intro 21190
gen 21191
mp 21161 21171 21192
gen 21193
mp 12 21156 21194
intro 21195
+ 0 193
= 21197 193
imp 3 21198
all 21199
+ 0 0
= 21201 0
ind 3
add0 0
law 21204
mp 21202 21203 21205
+ 0 6
= 21207 1
s 2
s 21132
= 21210 193
refl 21209
law 21212
subst 21211 2 1 1738 21213
addS 0 1
law 21215
subst 21208 21209 193 21214 21216
intro 21217
gen 21218
mp 21200 21206 21219
mp 4 21196 21220"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 15
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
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
noncomputable def part8 := take Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take Peanis.Theory.pa part8.rest 8
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take Peanis.Theory.pa part9.rest 8
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take Peanis.Theory.pa part10.rest 7
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take Peanis.Theory.pa part11.rest 3
theorem result12 : part12.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part12.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 15 result1
    (link Peanis.Theory.pa target part1.rest 5 result2
    (link Peanis.Theory.pa target part2.rest 2 result3
    (link Peanis.Theory.pa target part3.rest 2 result4
    (link Peanis.Theory.pa target part4.rest 2 result5
    (link Peanis.Theory.pa target part5.rest 4 result6
    (link Peanis.Theory.pa target part6.rest 6 result7
    (link Peanis.Theory.pa target part7.rest 8 result8
    (link Peanis.Theory.pa target part8.rest 8 result9
    (link Peanis.Theory.pa target part9.rest 8 result10
    (link Peanis.Theory.pa target part10.rest 7 result11
    (link Peanis.Theory.pa target part11.rest 3 result12 bodyOk)))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n3 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((((∀ n8 : Nat, (((n2 + n8) = (Nat.succ 0)) → False)) → False) → (n4 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((Nat.succ n8) = n4) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((n2 + n10) = (n9 * n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, (((n0 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((((∀ n8 : Nat, (((n2 + n8) = (Nat.succ 0)) → False)) → False) → (n5 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n0) → False)) → False) → (((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((Nat.succ n8) = n5) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n8) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((n2 + n10) = (n9 * n0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → ((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → (((Nat.succ 0) + n6) = n1)) → ((((∀ n8 : Nat, (((n1 + n8) = (Nat.succ 0)) → False)) → False) → (n6 = 0)) → False)) → False) → (((((n1 = 0) → (n7 = 0)) → ((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n1) → False)) → False) → ((((n1 * n7) + n8) = (n5 + n6)) → False)) → False) → False)) → False)) → False)) → False) → (n4 = n7)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ (n11 * n0)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 * n0))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n3) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n3)))))))) → ((((∃ n8 : Nat, ((n3 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ (((∃ n8 : Nat, ((n2 + n8) = (Nat.succ 0))) → (n4 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n3)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((Nat.succ n8) = n4) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n3)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n3))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n2)) ∧ (∃ n10 : Nat, ((n2 + n10) = (n9 * n3)))))))))))) → ((((∃ n8 : Nat, ((n0 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ (((∃ n8 : Nat, ((n2 + n8) = (Nat.succ 0))) → (n5 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n0)) → ((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((Nat.succ n8) = n5) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n8)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ (n13 * n0)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + (n13 * n0))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n8) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n8) * n11))) + n9)))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n2)) ∧ (∃ n10 : Nat, ((n2 + n10) = (n9 * n0)))))))))))) → ((((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (((Nat.succ 0) + n6) = n1)) ∧ ((∃ n8 : Nat, ((n1 + n8) = (Nat.succ 0))) → (n6 = 0))) → ((((n1 = 0) → (n7 = 0)) ∧ ((∃ n8 : Nat, (((Nat.succ 0) + n8) = n1)) → (∃ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n1)) ∧ (((n1 * n7) + n8) = (n5 + n6)))))) → (n4 = n7)))))))))))))) :=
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
