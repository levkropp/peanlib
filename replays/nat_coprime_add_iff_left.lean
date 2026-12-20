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
  peanis_table% "v n3
v n0
* 0 1
v n1
= 2 3
bot
imp 4 5
all 6
imp 7 5
* 3 1
v n4
= 9 10
imp 11 5
all 12
imp 13 5
v n2
+ 0 15
= 9 16
imp 17 5
all 18
imp 19 5
z
s 21
= 1 22
imp 20 23
imp 14 24
all 25
= 9 0
imp 27 5
all 28
imp 29 5
imp 30 23
imp 14 31
all 32
imp 26 33
imp 33 26
imp 35 5
imp 34 36
imp 37 5
imp 8 38
all 39
all 40
all 41"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
* 62 1
* 17 52
= 75 76
all 77
all 78
all 79
= 52 0
bot
imp 81 82
all 83
imp 84 82
all 85
= 8 5
imp 87 82
all 88
imp 89 82
all 90
= 2 5
imp 92 82
all 93
imp 94 82
all 95
= 5 1
= 25 5
imp 98 82
all 99
imp 100 82
imp 97 101
all 102
all 103
v n3
+ 105 1
= 106 17
imp 107 82
all 108
imp 109 82
= 106 5
imp 111 82
all 112
imp 113 82
imp 101 114
imp 110 115
all 116
all 117
all 118
v n4
+ 120 1
= 121 105
imp 122 82
all 123
imp 124 82
* 120 17
+ 126 1
* 105 5
= 127 128
imp 129 82
all 130
imp 131 82
imp 101 132
imp 125 133
all 134
all 135
all 136
all 137
+ 105 5
+ 139 1
= 140 18
imp 141 82
all 142
imp 143 82
imp 144 110
all 145
all 146
all 147
s 17
+ 149 1
= 150 6
imp 151 82
all 152
imp 153 82
imp 101 154
all 155
all 156
= 7 5
imp 158 82
all 159
imp 160 82
imp 161 82
all 162
= 1 0
imp 164 82
s 1
= 5 166
imp 167 82
all 168
imp 169 82
imp 165 170
all 171
imp 101 82
= 8 17
imp 174 82
all 175
imp 176 82
imp 173 177
all 178
all 179
imp 97 82
= 150 5
imp 182 82
all 183
imp 184 82
imp 181 185
imp 101 186
all 187
all 188
imp 177 97
imp 101 190
all 191
all 192
= 52 105
imp 194 82
all 195
imp 196 82
= 52 17
imp 198 82
all 199
imp 200 82
s 0
= 1 202
imp 201 203
imp 197 204
all 205
imp 197 203
imp 201 207
all 208
imp 206 209
all 210
all 211
= 8 0
imp 213 82
all 214
imp 215 82
imp 216 164
all 217
* 105 1
= 219 17
imp 220 82
all 221
imp 222 82
= 219 18
imp 224 82
all 225
imp 226 82
= 219 5
imp 228 82
all 229
imp 230 82
imp 227 231
imp 223 232
all 233
all 234
all 235
imp 227 223
imp 231 237
all 238
all 239
all 240
+ 17 128
+ 0 219
= 242 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
= 63 5
imp 251 82
all 252
imp 253 82
imp 250 254
all 255
all 256
v n5
* 258 5
+ 120 259
* 258 1
+ 105 261
= 260 262
imp 263 82
all 264
imp 265 82
imp 266 82
all 267
imp 268 82
+ 105 259
+ 17 261
= 270 271
imp 272 82
all 273
imp 274 82
imp 275 82
all 276
imp 277 82
= 260 271
imp 279 82
all 280
imp 281 82
imp 282 82
all 283
imp 284 82
imp 278 285
imp 269 286
all 287
all 288
all 289
all 290
* 120 5
+ 105 292
* 120 1
+ 17 294
= 293 295
imp 296 82
all 297
imp 298 82
imp 299 82
all 300
imp 301 82
+ 17 292
+ 105 294
= 303 304
imp 305 82
all 306
imp 307 82
imp 308 82
all 309
imp 310 82
imp 302 311
all 312
all 313
all 314
= 294 105
imp 316 82
all 317
imp 318 82
imp 302 278
imp 319 320
all 321
all 322
all 323
all 324
imp 254 250
all 326
all 327
= 52 120
imp 329 82
all 330
imp 331 82
imp 332 203
imp 197 333
all 334
imp 201 333
all 336
imp 335 337
imp 302 338
all 339
all 340
all 341
imp 332 207
all 343
imp 332 204
all 345
imp 344 346
imp 346 344
imp 348 82
imp 347 349
imp 350 82
imp 302 351
all 352
all 353
all 354
hyp
= 52 258
imp 357 82
all 358
imp 359 82
+ 120 105
= 52 361
imp 362 82
all 363
imp 364 82
imp 365 203
imp 360 366
all 367
imp 360 333
all 369
imp 368 370
imp 370 368
imp 372 82
imp 371 373
imp 374 82
+ 361 259
+ 120 261
= 376 377
imp 378 82
all 379
imp 380 82
imp 381 82
all 382
imp 383 82
+ 258 120
v n6
* 386 5
+ 385 387
* 386 1
+ 17 389
= 388 390
imp 391 82
all 392
imp 393 82
imp 394 82
all 395
imp 396 82
= 52 386
imp 398 82
all 399
imp 400 82
= 52 385
imp 402 82
all 403
imp 404 82
imp 405 203
imp 401 406
all 407
imp 401 204
all 409
imp 408 410
imp 410 408
imp 412 82
imp 411 413
imp 414 82
imp 397 415
v n7
* 417 5
+ 105 418
* 417 1
+ 17 420
= 419 421
imp 422 82
all 423
imp 424 82
imp 425 82
all 426
imp 427 82
= 52 417
imp 429 82
all 430
imp 431 82
imp 432 207
all 433
imp 432 204
all 435
imp 434 436
imp 436 434
imp 438 82
imp 437 439
imp 440 82
imp 428 441
all 442
spec 354 105 356
spec 443 18 444
spec 416 17 445
+ 258 17
+ 447 387
+ 258 389
= 448 449
imp 450 82
all 451
imp 452 82
imp 453 82
all 454
imp 455 82
* 120 0
+ 293 457
= 458 304
imp 459 82
all 460
imp 461 82
* 258 17
+ 120 463
+ 464 259
= 465 377
imp 466 82
all 467
imp 468 82
imp 469 82
spec 470 0 356
+ 17 219
* 105 0
+ 472 473
= 474 472
spec 460 1 356
= 458 1
* 1 105
+ 478 17
= 1 293
= 293 1
+ 17 478
+ 1 105
= 106 483
spec 15 17 356
spec 484 478 485
= 293 106
* 1 120
= 294 488
spec 59 105 356
spec 489 1 490
refl 472
law 492
subst 487 219 478 491 493
subst 481 482 479 486 494
subst 480 472 479 495 493
+ 479 0
add0 479
law 498
+ 479 473
* 5 120
+ 501 105
+ 502 457
+ 502 1
= 503 504
mul0 105
law 506
refl 500
law 508
subst 505 473 0 507 509
+ 1 457
= 458 511
refl 474
law 513
subst 512 472 479 495 514
subst 477 500 497 510 515
subst 477 497 479 499 516
subst 477 479 472 496 517
mp 475 476 518
intro 519
mp 462 471 520
intro 521
subst 456 219 5 356 522
mp 384 446 523
mp 375 356 524
intro 525
gen 526
mp 230 356 527
intro 528
dne 529
intro 530
gen 531
gen 532
gen 533
intro 534
spec 211 1 356
spec 210 17 536
imp 360 203
imp 332 538
all 539
imp 201 538
all 541
imp 540 542
imp 285 543
+ 105 387
= 545 390
imp 546 82
all 547
imp 548 82
imp 549 82
all 550
imp 551 82
imp 401 203
imp 197 553
all 554
imp 201 553
all 556
imp 555 557
imp 552 558
all 559
spec 341 17 356
spec 560 5 561
spec 544 1 562
mp 302 563 356
imp 360 204
all 565
imp 566 542
spec 211 17 356
spec 567 5 568
mp 344 569 356
mp 335 564 570
mp 337 537 571
intro 572
mp 347 356 573
imp 346 337
spec 211 5 356
spec 575 17 576
imp 197 538
all 578
imp 579 542
imp 278 580
spec 560 1 561
spec 581 5 582
+ 17 259
= 584 377
imp 585 82
all 586
imp 587 82
imp 588 82
all 589
imp 590 82
imp 285 591
+ 17 387
+ 105 389
= 593 594
imp 595 82
all 596
imp 597 82
imp 598 82
all 599
imp 600 82
imp 552 601
all 602
spec 314 17 356
spec 603 5 604
spec 592 1 605
mp 302 606 356
mp 311 583 607
spec 567 1 568
mp 346 609 356
mp 337 608 610
mp 335 577 611
intro 612
mp 348 574 613
intro 614
intro 615
gen 616
gen 617
gen 618
mp 355 535 619
intro 620
spec 539 1 356
+ 120 62
+ 0 63
= 623 624
imp 625 82
all 626
imp 627 82
imp 628 82
all 629
imp 630 82
spec 256 1 356
spec 255 17 632
+ 105 62
= 634 624
imp 635 82
all 636
imp 637 82
imp 638 82
all 639
imp 640 82
+ 105 63
= 623 642
imp 643 82
all 644
imp 645 82
imp 646 82
all 647
imp 648 82
+ 258 128
+ 120 219
= 650 651
imp 652 82
all 653
imp 654 82
imp 655 82
all 656
imp 657 82
+ 120 128
= 659 472
imp 660 82
all 661
imp 662 82
imp 663 82
all 664
imp 665 82
= 650 472
imp 667 82
all 668
imp 669 82
imp 670 82
all 671
imp 672 82
imp 666 673
imp 658 674
+ 386 292
= 676 304
imp 677 82
all 678
imp 679 82
imp 680 82
all 681
imp 682 82
= 676 295
imp 684 82
all 685
imp 686 82
imp 687 82
all 688
imp 689 82
imp 302 690
imp 683 691
all 692
spec 290 1 356
spec 289 17 694
spec 693 5 695
spec 675 0 696
+ 120 63
= 634 698
imp 699 82
all 700
imp 701 82
imp 702 82
all 703
imp 704 82
= 242 651
imp 706 82
all 707
imp 708 82
imp 709 82
all 710
imp 711 82
imp 666 712
spec 314 1 356
spec 313 5 714
spec 713 17 715
= 270 377
imp 717 82
all 718
imp 719 82
imp 720 82
all 721
imp 722 82
= 63 258
imp 724 82
all 725
imp 726 82
+ 120 387
= 728 390
imp 729 82
all 730
imp 731 82
imp 732 82
all 733
imp 734 82
imp 735 666
imp 727 736
= 219 386
imp 738 82
all 739
imp 740 82
imp 428 302
imp 741 742
all 743
spec 324 1 356
spec 323 105 745
spec 744 5 746
spec 737 17 747
mp 332 748 356
+ 258 387
= 750 390
imp 751 82
all 752
imp 753 82
imp 754 82
all 755
imp 756 82
= 593 449
imp 758 82
all 759
imp 760 82
imp 761 82
all 762
imp 763 82
imp 757 764
+ 17 418
+ 105 420
= 766 767
imp 768 82
all 769
imp 770 82
imp 771 82
all 772
imp 773 82
imp 428 774
all 775
spec 314 105 356
spec 776 17 777
spec 765 5 778
mp 269 779 356
mp 723 749 780
mp 705 716 781
mp 649 697 782
spec 327 1 356
spec 326 5 784
mp 201 785 356
mp 641 783 786
mp 631 633 787
mp 197 622 788
mp 332 789 356
intro 790
intro 791
gen 792
intro 793
intro 794
gen 795
gen 796
gen 797
mp 342 621 798
intro 799
+ 0 294
= 293 801
imp 802 82
all 803
imp 804 82
imp 805 82
all 806
imp 807 82
+ 17 473
= 809 243
imp 810 82
all 811
imp 812 82
spec 806 0 356
* 17 0
+ 5 815
= 816 624
spec 811 1 356
= 809 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 823
= 823 1
+ 0 822
spec 3 822 356
= 823 2
= 219 478
spec 59 17 356
spec 829 1 830
refl 624
law 832
subst 828 63 822 831 833
subst 825 826 822 827 834
subst 824 624 822 835 833
subst 821 822 624 836 831
= 1 128
refl 63
law 839
subst 838 63 5 356 840
subst 820 63 624 837 841
+ 5 0
add0 5
law 844
= 809 25
mul0 17
law 847
refl 816
law 849
subst 846 815 0 848 850
subst 819 843 5 845 851
subst 819 5 624 842 852
mp 817 818 853
intro 854
mp 813 814 855
intro 856
mp 808 356 857
intro 858
gen 859
mp 253 356 860
intro 861
dne 862
intro 863
gen 864
gen 865
mp 328 800 866
intro 867
= 728 594
imp 869 82
all 870
imp 871 82
imp 872 82
all 873
imp 874 82
+ 258 418
+ 120 420
= 876 877
imp 878 82
all 879
imp 880 82
imp 881 82
all 882
imp 883 82
v n8
* 885 5
+ 386 886
* 885 1
+ 258 888
= 887 889
imp 890 82
all 891
imp 892 82
imp 893 82
all 894
imp 895 82
* 105 17
* 417 897
+ 258 898
= 899 877
imp 900 82
all 901
imp 902 82
spec 894 62 356
* 386 62
+ 120 905
* 386 63
+ 105 907
= 906 908
spec 901 63 356
= 899 1
* 386 17
* 912 5
+ 120 913
* 417 105
* 915 17
+ 258 916
= 917 1
+ 258 912
= 919 1
= 728 1
* 912 1
+ 105 922
* 915 5
+ 120 924
= 925 1
* 17 386
* 1 927
+ 928 105
* 417 128
+ 120 930
= 1 931
= 931 1
+ 105 928
+ 1 120
= 121 935
spec 15 105 356
spec 936 928 937
= 931 121
= 930 1
* 386 822
* 5 105
* 417 942
= 943 1
* 1 912
* 5 915
= 946 52
* 1 417
= 420 948
spec 59 386 356
spec 949 17 950
refl 945
law 952
subst 947 912 927 951 953
* 1 386
* 955 17
* 5 417
* 957 1
* 5 420
= 958 959
spec 79 1 356
spec 78 386 961
spec 960 17 962
* 389 17
* 418 105
= 965 478
spec 949 1 950
refl 964
law 968
subst 966 389 955 967 969
= 1 965
* 418 1
* 417 52
= 972 973
* 886 1
* 885 52
= 975 976
all 977
spec 79 386 356
spec 978 1 979
spec 974 17 980
subst 971 964 941 981 969
subst 944 964 956 970 982
subst 944 956 945 963 983
subst 944 945 928 954 984
= 930 420
refl 907
law 987
subst 986 63 822 831 988
subst 940 941 928 985 989
refl 908
law 991
subst 939 907 928 990 992
subst 933 934 929 938 993
subst 932 908 929 994 992
= 925 121
= 924 1
* 927 1
* 105 417
* 999 5
= 1000 1
* 17 955
* 105 957
= 1003 1
* 822 386
* 942 1
* 5 219
= 1006 1007
spec 78 17 961
spec 1008 386 1009
* 63 386
* 128 417
= 1012 948
refl 1011
law 1014
subst 1013 63 822 831 1015
= 1 1012
* 128 1
* 105 52
= 1018 1019
* 292 1
* 120 52
= 1021 1022
all 1023
spec 79 17 356
spec 1024 1 1025
spec 1020 386 1026
subst 1017 1011 1002 1027 1015
subst 1004 1011 1005 1016 1028
subst 1004 1005 928 1010 1029
* 17 389
* 105 418
= 1032 219
refl 1031
law 1034
subst 1033 389 955 967 1035
* 999 1
* 105 420
= 1037 1038
spec 1024 386 1025
spec 1039 1 1040
subst 1001 1031 1002 1036 1041
subst 1001 1002 928 1030 1042
= 924 57
refl 922
law 1045
subst 1044 912 927 951 1046
subst 997 998 928 1043 1047
refl 923
law 1049
subst 996 922 928 1048 1050
subst 926 934 929 938 1051
subst 926 929 908 995 1052
+ 120 57
= 728 1054
= 1 915
refl 912
law 1057
subst 1056 912 258 356 1058
refl 262
law 1060
subst 1055 258 912 1059 1061
subst 921 923 908 1053 1062
subst 920 262 908 1063 356
+ 258 822
= 917 1065
refl 914
law 1067
subst 1066 912 258 356 1068
subst 918 260 908 1064 1069
* 5 927
+ 1071 120
= 1 917
+ 120 1071
+ 258 1
+ 1 258
= 1075 1076
spec 15 120 356
spec 1077 1071 1078
= 917 1075
= 916 1
* 927 5
* 999 17
= 1083 1
* 5 386
* 17 1085
* 17 417
* 105 1087
= 1088 1
* 5 17
* 1090 386
* 17 105
* 1092 1
* 17 219
= 1093 1094
all 1020
spec 79 5 356
spec 1096 17 1097
spec 1095 386 1098
* 62 386
* 897 417
= 1101 948
spec 829 5 830
refl 1100
law 1104
subst 1102 62 1090 1103 1105
= 1 1101
* 897 1
* 105 63
= 1108 1109
spec 1024 5 1025
spec 1110 386 1111
subst 1107 1100 1086 1112 1105
subst 1089 1100 1091 1106 1113
subst 1089 1091 1071 1099 1114
* 17 387
* 417 17
* 105 1117
= 1118 219
spec 949 5 950
refl 1116
law 1121
subst 1119 387 1085 1120 1122
spec 1039 5 1040
subst 1084 1116 1086 1123 1124
subst 1084 1086 1071 1115 1125
= 916 822
refl 913
law 1128
subst 1127 912 927 951 1129
subst 1081 1082 1071 1126 1130
subst 1080 913 1071 1131 1068
subst 918 1074 1072 1079 1132
subst 1073 914 1072 1133 1068
= 899 1075
= 898 1
* 386 1090
* 417 1092
= 1138 1
* 5 912
* 17 915
= 1141 63
refl 1140
law 1143
subst 1142 912 927 951 1144
* 1085 17
* 1087 1
* 17 420
= 1147 1148
spec 1096 386 1097
spec 1149 17 1150
* 387 17
* 1117 105
= 1153 478
refl 1152
law 1155
subst 1154 387 1085 1120 1156
= 1 1153
* 1117 1
* 417 63
= 1159 1160
spec 978 5 979
spec 1161 17 1162
subst 1158 1152 1137 1163 1156
subst 1139 1152 1146 1157 1164
subst 1139 1146 1140 1151 1165
subst 1139 1140 1071 1145 1166
= 898 420
refl 905
law 1169
subst 1168 62 1090 1103 1170
subst 1136 1137 1071 1167 1171
refl 906
law 1173
subst 1135 905 1071 1172 1174
subst 911 1074 1072 1079 1175
subst 911 1072 914 1134 1176
subst 911 914 908 1070 1177
mp 909 910 1178
intro 1179
mp 903 904 1180
intro 1181
mp 896 356 1182
intro 1183
gen 1184
mp 265 356 1185
intro 1186
dne 1187
mp 884 356 1188
intro 1189
gen 1190
mp 268 356 1191
intro 1192
dne 1193
mp 875 356 1194
intro 1195
gen 1196
mp 318 356 1197
intro 1198
dne 1199
intro 1200
intro 1201
gen 1202
gen 1203
gen 1204
gen 1205
mp 325 868 1206
intro 1207
= 728 449
imp 1209 82
all 1210
imp 1211 82
imp 1212 82
all 1213
imp 1214 82
spec 1213 1 356
= 295 293
spec 718 5 356
= 1 464
refl 293
law 1220
subst 1219 293 295 356 1221
mp 1217 1218 1222
intro 1223
mp 720 1216 1224
intro 1225
mp 1215 356 1226
intro 1227
gen 1228
mp 298 356 1229
intro 1230
dne 1231
mp 723 356 1232
intro 1233
gen 1234
mp 301 356 1235
intro 1236
dne 1237
intro 1238
gen 1239
gen 1240
gen 1241
mp 315 1208 1242
intro 1243
= 750 594
imp 1245 82
all 1246
imp 1247 82
imp 1248 82
all 1249
imp 1250 82
+ 386 418
= 1252 877
imp 1253 82
all 1254
imp 1255 82
imp 1256 82
all 1257
imp 1258 82
+ 417 886
= 1260 889
imp 1261 82
all 1262
imp 1263 82
imp 1264 82
all 1265
imp 1266 82
v n9
* 1268 5
+ 885 1269
* 1268 1
+ 386 1271
= 1270 1272
imp 1273 82
all 1274
imp 1275 82
imp 1276 82
all 1277
imp 1278 82
+ 120 17
* 885 1280
+ 417 1281
= 1282 889
imp 1283 82
all 1284
imp 1285 82
spec 1277 139 356
* 417 139
+ 386 1288
* 417 25
+ 120 1290
= 1289 1291
spec 1284 25 356
= 1282 1
+ 386 915
+ 1295 418
* 885 120
+ 417 1297
* 885 17
+ 1298 1299
= 1300 1
+ 258 1117
+ 1302 418
* 885 105
+ 386 1304
+ 1305 1299
= 1306 1
+ 876 1117
+ 386 1299
+ 1309 1304
= 1310 1
+ 877 1117
+ 258 886
+ 1313 1304
= 1314 1
+ 1087 120
+ 948 1316
* 885 139
+ 258 1318
= 1 1319
= 1319 1
+ 948 1087
+ 120 1322
* 5 885
* 105 885
+ 1324 1325
+ 258 1326
= 1327 1
+ 120 1087
+ 948 1329
+ 258 1325
+ 1324 1331
+ 1324 1
= 1332 1333
spec 1077 1087 1078
refl 1330
law 1336
subst 1334 1329 1316 1335 1337
+ 258 1333
+ 1324 1075
= 1339 1340
+ 386 8
+ 386 1
+ 5 1343
= 1342 1344
all 1345
spec 34 120 356
spec 1346 948 1347
spec 1341 1087 1348
subst 1328 1330 1317 1338 1349
= 1319 1075
= 1318 1
* 417 42
+ 5 105
* 885 1354
= 1355 1
+ 420 1117
+ 886 1304
= 1358 1
+ 948 1117
+ 1324 1304
= 1361 1333
* 1 885
= 888 1363
spec 59 417 356
spec 1364 17 1365
refl 1360
law 1367
subst 1362 1117 1087 1366 1368
+ 1 1304
= 1358 1370
spec 1364 1 1365
refl 1357
law 1373
subst 1371 420 948 1372 1374
subst 1359 1360 1322 1369 1375
* 885 8
+ 886 888
= 1377 1378
* 1268 8
+ 1269 1271
= 1380 1381
all 1382
spec 67 417 356
spec 1383 1 1384
spec 1379 17 1385
subst 1356 1357 1322 1376 1386
= 1318 888
spec 484 1 485
refl 1290
law 1390
subst 1388 25 42 1389 1391
subst 1352 1353 1322 1387 1392
refl 1291
law 1394
subst 1351 1290 1322 1393 1395
subst 1321 1323 1317 1350 1396
subst 1320 1291 1317 1397 1395
+ 948 120
+ 1399 1087
+ 1324 258
+ 1401 1325
= 1402 1
+ 1401 1
= 1404 1340
* 17 1268
+ 1406 5
+ 1407 1
+ 1406 8
= 1408 1409
all 1410
spec 23 948 356
spec 1411 120 1412
spec 1405 1087 1413
subst 1403 1330 1317 1338 1414
+ 1399 1117
+ 1401 1304
= 1417 1404
refl 1416
law 1419
subst 1418 1117 1087 1366 1420
= 1314 1370
= 1313 1
+ 120 948
spec 1077 948 1078
= 1313 1075
refl 877
law 1427
subst 1426 420 948 1372 1428
subst 1423 1424 1399 1425 1429
refl 1312
law 1431
subst 1422 877 1399 1430 1432
subst 1315 1416 1400 1421 1433
subst 1315 1400 1317 1415 1434
subst 1315 1317 1291 1398 1435
= 1310 1370
refl 1308
law 1438
subst 1437 876 877 356 1439
subst 1311 1312 1291 1436 1440
+ 1087 258
+ 957 1442
= 1 1310
+ 957 258
+ 1445 1087
* 17 885
+ 1447 386
+ 1448 1325
= 1449 1
+ 258 1087
+ 957 1451
+ 386 1325
+ 1447 1453
+ 1447 1
= 1454 1455
+ 1 386
= 1343 1457
spec 15 258 356
spec 1458 1087 1459
refl 1452
law 1461
subst 1456 1451 1442 1460 1462
+ 1448 1
+ 1447 1343
= 1464 1465
* 105 1268
+ 1467 5
+ 1468 1
+ 1467 8
= 1469 1470
all 1471
spec 23 957 356
spec 1472 258 1473
spec 1466 1087 1474
subst 1450 1452 1443 1463 1475
+ 1445 1117
+ 1448 1304
= 1478 1464
refl 1477
law 1480
subst 1479 1117 1087 1366 1481
= 1309 1
+ 258 957
spec 1458 957 1459
= 1309 1343
spec 1364 5 1365
refl 876
law 1488
subst 1486 418 957 1487 1489
subst 1483 1484 1445 1485 1490
subst 1437 876 1445 1491 1439
subst 1311 1477 1446 1482 1492
subst 1311 1446 1443 1476 1493
subst 1444 1308 1443 1494 1439
+ 1442 957
+ 1325 386
+ 1497 1447
= 1498 1
+ 1087 1445
+ 1325 1455
+ 1325 1
+ 1447 1502
= 1501 1503
* 120 1268
+ 1505 8
+ 1505 1
+ 5 1507
= 1506 1508
all 1509
spec 34 1087 356
spec 1510 957 1511
spec 1504 258 1512
+ 1087 1484
+ 386 1447
+ 1325 1515
= 1516 1502
refl 1514
law 1518
subst 1517 1484 1445 1485 1519
+ 1497 1
+ 1325 1343
= 1521 1522
+ 1505 5
+ 1524 1
= 1525 1506
all 1526
spec 23 1087 356
spec 1527 258 1528
spec 1523 957 1529
subst 1499 1514 1500 1520 1530
subst 1499 1500 1443 1513 1531
+ 1442 418
+ 1497 1299
= 1534 1521
refl 1533
law 1536
subst 1535 418 957 1487 1537
+ 1 1299
= 1306 1539
= 1305 1
= 1305 1343
refl 1302
law 1543
subst 1542 1117 1087 1366 1544
subst 1541 1451 1442 1460 1545
refl 1303
law 1547
subst 1540 1302 1442 1546 1548
subst 1307 1533 1496 1538 1549
subst 1307 1496 1443 1532 1550
subst 1307 1443 1308 1495 1551
subst 1307 1308 1291 1441 1552
= 1300 1539
refl 1296
law 1555
subst 1554 1295 1302 356 1556
subst 1301 1303 1291 1553 1557
+ 999 386
+ 957 1559
= 1 1300
+ 1559 957
* 120 885
+ 1563 417
+ 1564 1447
= 1565 1
+ 957 386
+ 999 1567
+ 1563 1455
+ 1563 1
+ 1447 1570
= 1569 1571
* 258 1268
+ 1573 8
+ 1573 1
+ 5 1575
= 1574 1576
all 1577
spec 34 999 356
spec 1578 957 1579
spec 1572 386 1580
+ 386 957
+ 999 1582
+ 417 1447
+ 1563 1584
= 1585 1570
+ 417 1
+ 1 417
= 1587 1588
spec 15 386 356
spec 1589 957 1590
refl 1583
law 1592
subst 1586 1582 1567 1591 1593
+ 1564 1
+ 1563 1587
= 1595 1596
+ 1573 5
+ 1598 1
= 1599 1574
all 1600
spec 23 999 356
spec 1601 386 1602
spec 1597 957 1603
subst 1566 1583 1568 1594 1604
subst 1566 1568 1560 1581 1605
+ 1559 418
+ 1564 1299
= 1608 1595
refl 1607
law 1610
subst 1609 418 957 1487 1611
= 1298 1
+ 386 999
spec 1589 999 1590
= 1298 1587
spec 1364 105 1365
refl 1295
law 1618
subst 1616 915 999 1617 1619
subst 1613 1614 1559 1615 1620
subst 1554 1295 1559 1621 1556
subst 1301 1607 1562 1612 1622
subst 1301 1562 1560 1606 1623
subst 1561 1296 1560 1624 1556
+ 957 999
+ 386 1626
+ 1447 1563
+ 417 1628
= 1629 1
+ 957 1614
+ 417 1563
+ 1447 1632
= 1633 1455
refl 1631
law 1635
subst 1634 1614 1559 1615 1636
+ 417 1455
+ 1447 1587
= 1638 1639
+ 885 8
+ 885 1
+ 5 1642
= 1641 1643
all 1644
spec 34 386 356
spec 1645 957 1646
spec 1640 999 1647
subst 1630 1631 1560 1637 1648
= 1282 1587
= 1281 1
* 417 1354
+ 17 120
* 885 1653
= 1654 1
+ 418 915
+ 1299 1297
= 1657 1
+ 957 915
+ 1447 1297
= 1660 1455
refl 1659
law 1662
subst 1661 915 999 1617 1663
+ 1 1297
= 1657 1665
refl 1656
law 1667
subst 1666 418 957 1487 1668
subst 1658 1659 1626 1664 1669
* 885 25
+ 1299 888
= 1671 1672
spec 1383 5 1384
spec 1673 105 1674
subst 1655 1656 1626 1670 1675
= 1281 888
spec 936 5 937
refl 1288
law 1679
subst 1677 139 1354 1678 1680
subst 1651 1652 1626 1676 1681
refl 1289
law 1683
subst 1650 1288 1626 1682 1684
subst 1294 1627 1560 1649 1685
subst 1294 1560 1296 1625 1686
subst 1294 1296 1291 1558 1687
mp 1292 1293 1688
intro 1689
mp 1286 1287 1690
intro 1691
mp 1279 356 1692
intro 1693
gen 1694
mp 880 356 1695
intro 1696
dne 1697
mp 1267 356 1698
intro 1699
gen 1700
mp 883 356 1701
intro 1702
dne 1703
mp 1259 356 1704
intro 1705
gen 1706
mp 265 356 1707
intro 1708
dne 1709
mp 1251 356 1710
intro 1711
gen 1712
mp 268 356 1713
intro 1714
dne 1715
intro 1716
intro 1717
gen 1718
gen 1719
gen 1720
gen 1721
mp 291 1244 1722
intro 1723
+ 105 126
= 294 1725
imp 1726 82
all 1727
imp 1728 82
= 294 126
imp 1730 82
all 1731
imp 1732 82
= 261 5
imp 1734 82
all 1735
imp 1736 82
+ 120 5
= 261 1738
imp 1739 82
all 1740
imp 1741 82
= 261 120
imp 1743 82
all 1744
imp 1745 82
imp 1742 1746
imp 1737 1747
= 389 5
imp 1749 82
all 1750
imp 1751 82
= 389 18
imp 1753 82
all 1754
imp 1755 82
= 389 17
imp 1757 82
all 1758
imp 1759 82
imp 1756 1760
imp 1752 1761
all 1762
spec 240 105 356
spec 1763 17 1764
spec 1748 128 1765
= 128 128
spec 1731 5 356
refl 128
law 1769
mp 1767 1768 1770
intro 1771
mp 1733 1766 1772
= 219 242
spec 1727 1 356
= 292 1
= 1 1725
refl 242
law 1778
subst 1777 242 243 356 1779
+ 0 292
= 1 1781
= 1781 1
+ 0 478
spec 3 478 356
= 1781 2
refl 243
law 1787
subst 1786 219 478 491 1788
subst 1783 1784 478 1785 1789
subst 1782 243 478 1790 1788
subst 1776 478 243 1791 491
subst 1776 243 242 1780 1792
mp 1774 1775 1793
intro 1794
mp 1729 1773 1795
mp 319 356 1796
intro 1797
gen 1798
mp 246 356 1799
intro 1800
dne 1801
mp 223 356 1802
intro 1803
gen 1804
mp 249 356 1805
intro 1806
dne 1807
intro 1808
gen 1809
gen 1810
mp 257 1724 1811
intro 1812
+ 5 17
= 219 1814
imp 1815 82
all 1816
imp 1817 82
= 294 17
imp 1819 82
all 1820
imp 1821 82
= 294 18
imp 1823 82
all 1824
imp 1825 82
= 294 5
imp 1827 82
all 1828
imp 1829 82
imp 1826 1830
imp 1822 1831
= 261 17
imp 1833 82
all 1834
imp 1835 82
= 261 18
imp 1837 82
all 1838
imp 1839 82
imp 1840 1737
imp 1836 1841
all 1842
spec 235 17 356
spec 1843 1 1844
spec 1832 5 1845
mp 231 1846 356
= 25 42
spec 15 5 356
spec 1848 1 1849
subst 1830 8 13 1850 356
mp 1818 1847 1851
intro 1852
intro 1853
gen 1854
gen 1855
gen 1856
mp 241 1813 1857
intro 1858
+ 105 17
= 294 1860
imp 1861 82
all 1862
= 261 105
imp 1864 82
all 1865
imp 1866 82
+ 361 1
= 1868 120
imp 1869 82
all 1870
imp 1871 82
= 17 0
= 1 105
refl 17
law 1875
subst 1874 17 0 356 1876
spec 85 120 356
subst 1752 0 17 1877 1878
intro 1879
= 106 0
imp 1881 82
all 1882
imp 1883 82
spec 217 17 356
+ 105 120
+ 1886 1
+ 0 120
= 1887 1888
imp 1889 82
all 1890
imp 1891 82
+ 1738 1
+ 0 5
= 1893 1894
imp 1895 82
all 1896
imp 1897 82
= 121 0
imp 1899 82
all 1900
imp 1901 82
imp 1898 1902
+ 258 5
+ 1904 1
= 1905 18
imp 1906 82
all 1907
imp 1908 82
= 1075 17
imp 1910 82
all 1911
imp 1912 82
imp 1909 1913
all 1914
spec 147 17 356
spec 1915 0 1916
spec 1903 105 1917
= 1868 1888
imp 1919 82
all 1920
imp 1921 82
= 1887 361
imp 1923 82
all 1924
imp 1925 82
+ 120 258
+ 1927 1
= 1928 385
imp 1929 82
all 1930
imp 1931 82
+ 385 1
= 1933 5
imp 1934 82
all 1935
imp 1936 82
= 1928 5
imp 1938 82
all 1939
imp 1940 82
imp 1937 1941
imp 1932 1942
+ 0 105
+ 258 386
+ 1945 1
= 1946 17
imp 1947 82
all 1948
imp 1949 82
= 1946 5
imp 1951 82
all 1952
imp 1953 82
imp 101 1954
imp 1950 1955
all 1956
+ 17 105
spec 118 1958 356
spec 1957 1860 1959
spec 1943 1944 1960
= 1958 1860
= 1886 1
imp 1963 1941
spec 103 1958 356
spec 1964 1860 1965
= 1 361
spec 936 17 937
refl 1860
law 1969
subst 1967 1860 1958 1968 1970
mp 1962 1966 1971
mp 1926 1961 1972
= 121 1888
imp 1974 82
all 1975
imp 1976 82
= 1933 258
imp 1978 82
all 1979
imp 1980 82
= 1075 5
imp 1982 82
all 1983
imp 1984 82
imp 1985 1937
imp 1981 1986
+ 386 258
+ 1988 1
= 1989 17
imp 1990 82
all 1991
imp 1992 82
= 1989 5
imp 1994 82
all 1995
imp 1996 82
imp 101 1997
imp 1993 1998
all 1999
spec 118 1860 356
spec 2000 105 2001
spec 1987 1944 2002
mp 1872 2003 356
= 105 1944
= 120 1
imp 2006 1985
spec 103 105 356
spec 2007 1944 2008
= 1 1888
spec 3 105 356
refl 1944
law 2012
subst 2010 1944 105 2011 2013
mp 2005 2009 2014
mp 1977 2004 2015
mp 1922 1973 2016
mp 1892 1918 2017
mp 1884 1885 2018
mp 1873 1880 2019
intro 2020
+ 259 1
= 2022 120
imp 2023 82
all 2024
imp 2025 82
= 1868 259
imp 2027 82
all 2028
imp 2029 82
= 1933 912
imp 2031 82
all 2032
imp 2033 82
+ 912 1
= 2035 5
imp 2036 82
all 2037
imp 2038 82
imp 2039 1937
imp 2034 2040
spec 2000 294 2001
spec 2041 105 2042
= 1860 294
= 361 1
imp 2045 1937
spec 103 1860 356
spec 2046 294 2047
= 1 259
refl 294
law 2050
subst 2049 294 1860 356 2051
mp 2044 2048 2052
mp 2030 2043 2053
+ 463 1
= 2055 120
imp 2056 82
all 2057
imp 2058 82
= 2022 463
imp 2060 82
all 2061
imp 2062 82
* 386 105
= 2035 2064
imp 2065 82
all 2066
imp 2067 82
+ 2064 1
= 2069 5
imp 2070 82
all 2071
imp 2072 82
imp 2073 2039
imp 2068 2074
+ 915 1
= 2076 17
imp 2077 82
all 2078
imp 2079 82
= 2076 5
imp 2081 82
all 2082
imp 2083 82
imp 101 2084
imp 2080 2085
all 2086
spec 118 294 356
spec 2087 292 2088
spec 2075 105 2089
= 1075 258
imp 2091 82
all 2092
imp 2093 82
= 1343 386
imp 2095 82
all 2096
imp 2097 82
= 2035 387
imp 2099 82
all 2100
imp 2101 82
imp 101 2102
imp 2098 2103
= 1587 417
imp 2105 82
all 2106
imp 2107 82
+ 1117 1
= 2109 418
imp 2110 82
all 2111
imp 2112 82
imp 101 2113
imp 2108 2114
all 2115
= 1642 105
imp 2117 82
all 2118
imp 2119 82
+ 1299 1
= 2121 128
imp 2122 82
all 2123
imp 2124 82
imp 101 2125
imp 2120 2126
all 2127
all 2128
spec 137 120 356
spec 2129 120 2130
spec 2116 1 2131
spec 2104 5 2132
spec 90 120 356
mp 2094 2133 2134
imp 114 82
= 8 105
imp 2137 82
all 2138
imp 2139 82
imp 2136 2140
spec 179 5 356
spec 2141 1 2142
mp 173 2143 356
mp 177 2135 2144
mp 2063 2090 2145
= 292 105
= 463 1
imp 2148 2073
spec 103 292 356
spec 2149 105 2150
mp 2147 2151 356
mp 2059 2146 2152
mp 2026 2054 2153
mp 1872 2021 2154
mp 1867 356 2155
intro 2156
= 389 120
imp 2158 82
all 2159
imp 2160 82
spec 2159 1 356
= 377 361
+ 1 387
= 2164 935
= 387 120
imp 2165 2166
+ 1 1117
= 2168 13
= 1117 5
imp 2169 2170
all 2171
spec 46 261 356
spec 2172 105 2173
spec 2167 120 2174
= 750 1
+ 463 261
+ 2064 387
= 2178 1
* 258 25
* 386 139
= 2181 1
= 2181 389
refl 2180
law 2184
subst 2183 25 5 356 2185
subst 2182 259 361 356 2186
= 1 2181
* 386 106
+ 2064 389
= 2189 2190
* 417 8
+ 418 420
= 2192 2193
all 2194
spec 67 258 356
spec 2195 17 2196
spec 2191 1 2197
subst 2188 2180 2177 2198 2185
subst 2179 2180 361 2187 2199
= 750 2164
= 1 2064
refl 463
law 2203
subst 2202 463 120 356 2204
refl 377
law 2206
subst 2201 120 463 2205 2207
subst 2176 2177 361 2200 2208
mp 2163 2175 2209
mp 1864 2162 2210
intro 2211
mp 2161 356 2212
intro 2213
gen 2214
mp 100 356 2215
intro 2216
dne 2217
mp 1867 356 2218
intro 2219
mp 173 2157 2220
intro 2221
dne 2222
mp 1867 356 2223
intro 2224
gen 2225
mp 1863 356 2226
intro 2227
dne 2228
mp 1822 356 2229
intro 2230
gen 2231
mp 222 356 2232
intro 2233
dne 2234
intro 2235
intro 2236
gen 2237
gen 2238
gen 2239
mp 236 1859 2240
intro 2241
spec 192 1 356
spec 191 0 2243
mp 216 2244 356
spec 95 1 356
mp 95 2245 2246
intro 2247
gen 2248
mp 218 2242 2249
intro 2250
spec 343 1 356
mp 197 2252 356
mp 201 2253 356
intro 2254
intro 2255
gen 2256
intro 2257
gen 2258
gen 2259
mp 212 2251 2260
intro 2261
= 150 17
imp 2263 82
all 2264
imp 2265 82
spec 162 5 356
s 105
+ 2268 1
= 2269 17
imp 2270 82
all 2271
imp 2272 82
= 2269 5
imp 2274 82
all 2275
imp 2276 82
imp 101 2277
imp 2273 2278
s 120
+ 2280 1
= 2281 17
imp 2282 82
all 2283
imp 2284 82
= 2281 5
imp 2286 82
all 2287
imp 2288 82
imp 101 2289
imp 2285 2290
all 2291
spec 118 6 356
spec 2292 1 2293
spec 2279 5 2294
imp 820 82
imp 2296 2277
imp 114 2297
spec 188 5 356
spec 2298 1 2299
mp 101 2300 356
mp 181 2301 356
mp 185 2295 2302
mp 177 2303 356
mp 2266 2267 2304
intro 2305
dne 2306
intro 2307
intro 2308
gen 2309
gen 2310
mp 193 2262 2311
intro 2312
spec 171 1 356
mp 165 2314 356
= 2281 105
imp 2316 82
all 2317
imp 2318 82
spec 2317 1 356
+ 2280 5
= 2321 1
= 1 1280
refl 139
law 2324
subst 2323 139 17 356 2325
subst 1874 17 139 2326 1876
= 2321 121
= 1 17
refl 5
law 2330
subst 2329 5 166 356 2331
+ 202 483
+ 105 166
+ 120 6
= 1 2335
= 2335 1
+ 202 1
+ 105 2338
+ 202 5
+ 120 2340
= 2341 1
+ 202 106
+ 202 1738
= 2344 2338
spec 936 1 937
refl 2343
law 2347
subst 2345 106 483 2346 2348
+ 120 2338
+ 202 121
= 2350 2351
+ 258 8
+ 5 1075
= 2353 2354
all 2355
spec 34 105 356
spec 2356 202 2357
spec 2352 1 2358
subst 2342 2343 2333 2349 2359
= 2335 121
= 6 1
+ 1 202
spec 15 1 356
spec 14 202 2364
+ 5 202
= 1 2366
= 2366 1
+ 1 0
s 2369
s 843
= 2371 166
add0 1
law 2373
refl 2370
law 2375
subst 2372 2369 1 2374 2376
addS 1 0
law 2378
subst 2368 2370 166 2377 2379
refl 2363
law 2381
subst 2367 2363 166 2380 2382
subst 2362 2363 2338 2365 2383
refl 2334
law 2385
subst 2361 166 2338 2384 2386
subst 2337 2339 2333 2360 2387
subst 2336 2334 2333 2388 2386
+ 202 105
+ 2390 1
+ 202 120
+ 2392 5
= 2393 1
+ 2392 1
= 2395 2351
+ 2340 1
+ 202 8
= 2397 2398
all 2399
spec 23 202 356
spec 2400 105 2401
spec 2396 1 2402
subst 2394 2343 2333 2349 2403
= 2321 13
= 2280 1
+ 105 202
spec 936 202 937
+ 120 202
= 1 2409
= 2409 1
+ 105 0
s 2412
+ 120 0
s 2414
= 2415 166
add0 105
law 2417
refl 2413
law 2419
subst 2416 2412 105 2418 2420
addS 105 0
law 2422
subst 2411 2413 2268 2421 2423
refl 2407
law 2425
subst 2410 2407 2268 2424 2426
subst 2406 2407 2390 2408 2427
refl 2269
law 2429
subst 2405 2268 2390 2428 2430
subst 2322 2391 2333 2404 2431
subst 2322 2333 2334 2389 2432
subst 2328 166 5 2332 2433
subst 2322 139 17 2327 2434
mp 2270 2320 2435
intro 2436
mp 2319 356 2437
intro 2438
gen 2439
mp 169 2315 2440
intro 2441
dne 2442
mp 2273 356 2443
intro 2444
= 105 1
= 105 106
= 1 5
refl 1
law 2449
subst 2448 1 0 356 2450
= 1 2412
+ 17 0
add0 17
law 2454
refl 2453
law 2456
subst 2452 2453 17 2455 2457
subst 2447 0 1 2451 2458
subst 2446 25 5 356 2459
mp 37 356 2460
intro 2461
dne 2462
mp 2273 356 2463
intro 2464
mp 165 2445 2465
intro 2466
dne 2467
mp 2273 356 2468
intro 2469
gen 2470
mp 100 356 2471
intro 2472
dne 2473
intro 2474
intro 2475
gen 2476
gen 2477
mp 189 2313 2478
intro 2479
imp 185 82
= 8 149
imp 2482 82
all 2483
imp 2484 82
imp 2481 2485
all 2486
imp 179 2487
all 2488
imp 95 82
imp 2490 216
all 2491
ind 179
mp 95 356 2246
intro 2494
dne 2495
intro 2496
gen 2497
mp 2492 2493 2498
= 25 2268
imp 2500 82
all 2501
imp 2502 82
= 8 2280
imp 2504 82
all 2505
imp 2506 82
spec 156 1 356
spec 155 17 2508
= 121 5
imp 2510 82
all 2511
imp 2512 82
imp 2513 82
= 8 120
imp 2515 82
all 2516
imp 2517 82
imp 2514 2518
spec 2519 1 356
= 2281 6
imp 2521 82
all 2522
imp 2523 82
imp 2513 2524
spec 156 17 356
spec 2525 1 2526
mp 114 2527 356
subst 2289 166 5 2332 2528
mp 2273 356 2529
intro 2530
mp 2136 2520 2531
mp 2140 2509 2532
subst 2507 166 5 2332 2533
mp 2503 356 2534
intro 2535
gen 2536
mp 169 2315 2537
intro 2538
dne 2539
mp 2485 356 2540
intro 2541
= 8 2268
imp 2543 82
all 2544
imp 2545 82
spec 95 6 356
subst 2546 0 1 2451 2547
mp 2485 356 2548
intro 2549
mp 165 2542 2550
intro 2551
dne 2552
intro 2553
gen 2554
intro 2555
gen 2556
mp 2489 2499 2557
mp 180 2480 2558
intro 2559
= 166 0
imp 2561 82
= 6 166
imp 2563 82
all 2564
imp 2565 82
imp 2562 2566
imp 171 2567
all 2568
= 0 0
imp 2570 82
= 0 166
imp 2572 82
all 2573
imp 2574 82
imp 2571 2575
ind 171
refl 0
law 2578
mp 2570 356 2579
intro 2580
dne 2581
intro 2582
mp 2576 2577 2583
= 166 166
spec 2564 1 356
refl 166
law 2587
mp 2585 2586 2588
intro 2589
intro 2590
intro 2591
gen 2592
mp 2569 2584 2593
mp 172 2560 2594
intro 2595
nz 1
law 2597
+ 5 166
= 2599 843
+ 1 6
= 2601 2369
= 6 0
imp 2602 2603
+ 1 149
= 2605 13
= 149 5
imp 2606 2607
all 2608
spec 46 166 356
spec 2609 0 2610
spec 2604 5 2611
+ 17 6
= 2613 1
+ 149 5
= 2615 1
= 1 2453
refl 843
law 2618
subst 2617 843 5 845 2619
subst 2616 5 843 2620 356
+ 202 13
= 1 2615
+ 202 17
+ 2624 5
= 2625 1
+ 202 18
= 2627 2338
refl 2398
law 2629
subst 2628 8 13 1850 2630
+ 2624 1
+ 202 25
= 2632 2633
spec 2400 5 2401
spec 2634 1 2635
subst 2626 2398 2622 2631 2636
= 2615 13
= 149 1
spec 1848 202 1849
+ 17 202
= 1 2641
= 2641 1
s 2453
= 2644 166
refl 2371
law 2646
subst 2645 843 5 845 2647
addS 5 0
law 2649
subst 2643 2371 6 2648 2650
refl 2366
law 2652
subst 2642 2366 6 2651 2653
subst 2639 2366 2340 2640 2654
refl 7
law 2656
subst 2638 6 2340 2655 2657
subst 2616 2397 2622 2637 2658
subst 2623 7 2622 2659 2657
+ 5 2338
+ 17 2340
= 2662 1
+ 17 2338
= 2664 2633
+ 105 8
+ 5 106
= 2666 2667
all 2668
spec 34 5 356
spec 2669 202 2670
spec 2665 1 2671
subst 2663 2398 2622 2631 2672
= 2613 25
refl 2599
law 2675
subst 2674 166 2338 2384 2676
subst 2614 2661 2622 2673 2677
subst 2614 2622 7 2660 2678
subst 2614 7 843 2621 2679
mp 2600 2612 2680
mp 2561 2598 2681
mp 82 356 2682
intro 2683
gen 2684
mp 160 356 2685
intro 2686
dne 2687
intro 2688
gen 2689
mp 163 2596 2690
intro 2691
= 2269 149
imp 2693 82
all 2694
imp 2695 82
spec 2694 1 356
+ 2268 5
= 2698 166
= 1 139
refl 25
law 2701
subst 2700 25 5 356 2702
subst 2329 5 25 2703 2331
= 2698 1
+ 202 42
s 25
s 139
= 1 2708
= 2708 1
+ 42 202
+ 1354 202
= 2712 1
+ 1 2624
= 2661 2398
spec 34 1 356
spec 33 202 2716
spec 2715 17 2717
+ 1 2641
+ 5 2407
= 2720 8
spec 484 202 485
refl 2719
law 2723
subst 2721 2641 2624 2722 2724
+ 1354 1
= 2726 2667
spec 23 1 356
spec 22 17 2728
spec 2727 202 2729
subst 2713 2719 2714 2725 2730
subst 2713 2714 2706 2718 2731
s 42
= 1 2712
+ 42 0
s 2735
+ 1354 0
s 2737
= 2738 166
add0 42
law 2740
refl 2736
law 2742
subst 2739 2735 42 2741 2743
addS 42 0
law 2745
subst 2713 2736 2733 2744 2746
refl 2711
law 2748
subst 2734 2711 2733 2747 2749
= 2708 166
refl 2707
law 2752
subst 2751 25 42 1389 2753
subst 2710 2733 2711 2750 2754
subst 2710 2711 2706 2732 2755
subst 2709 2707 2706 2756 2753
+ 2390 5
= 2758 1
+ 202 139
= 2760 2338
refl 2633
law 2762
subst 2761 25 42 1389 2763
= 2391 2343
spec 2400 17 2401
spec 2765 1 2766
subst 2759 2633 2706 2764 2767
= 2698 13
= 2268 1
= 1 2407
= 2407 1
= 2413 166
refl 2644
law 2774
subst 2773 2453 17 2455 2775
addS 17 0
law 2777
subst 2772 2644 149 2776 2778
refl 2641
law 2780
subst 2771 2641 149 2779 2781
subst 2770 2641 2624 2722 2782
refl 150
law 2784
subst 2769 149 2624 2783 2785
subst 2705 2632 2706 2768 2786
subst 2705 2706 2707 2757 2787
subst 2699 25 5 2704 2788
mp 151 2697 2789
intro 2790
mp 2696 356 2791
intro 2792
gen 2793
mp 100 356 2794
intro 2795
dne 2796
intro 2797
gen 2798
gen 2799
mp 157 2692 2800
intro 2801
spec 123 1 356
+ 106 5
= 2804 18
= 1893 106
= 1738 105
imp 2806 2807
+ 447 1
= 2809 8
= 447 5
imp 2810 2811
all 2812
spec 40 106 356
spec 2813 17 2814
spec 2808 5 2815
+ 1738 17
= 2817 1
+ 1 1354
+ 1280 5
= 1 2820
= 2820 1
+ 1653 5
= 2823 1
+ 5 483
spec 2669 1 2670
spec 32 105 2826
+ 17 1738
= 2828 25
refl 2667
law 2830
subst 2829 106 483 2346 2831
+ 1653 1
+ 17 121
= 2833 2834
= 140 2666
all 2836
spec 23 5 356
spec 2837 105 2838
spec 2835 1 2839
subst 2824 2667 2825 2832 2840
subst 2824 2825 2819 2827 2841
= 2820 13
refl 140
law 2844
subst 2843 139 1354 1678 2845
subst 2822 2726 2819 2842 2846
subst 2821 140 2819 2847 2845
+ 483 5
+ 5 120
+ 2850 17
= 2851 1
+ 1 139
+ 5 1280
= 2854 8
refl 2853
law 2856
subst 2855 139 1354 1678 2857
+ 2850 1
+ 5 121
= 2859 2860
spec 22 105 2728
spec 2861 5 2862
subst 2852 2853 2819 2858 2863
= 2817 42
refl 2804
law 2866
subst 2865 106 483 2346 2867
subst 2818 2849 2819 2864 2868
subst 2818 2819 140 2848 2869
subst 2818 140 18 356 2870
mp 2805 2816 2871
mp 107 2803 2872
intro 2873
mp 125 356 2874
intro 2875
gen 2876
mp 143 356 2877
intro 2878
dne 2879
intro 2880
gen 2881
gen 2882
gen 2883
mp 148 2802 2884
intro 2885
* 258 105
+ 2887 1
= 2888 126
imp 2889 82
all 2890
imp 2891 82
* 386 120
+ 2893 1
= 2894 2887
imp 2895 82
all 2896
imp 2897 82
+ 942 294
+ 2887 2899
= 2900 126
spec 2896 2899 356
* 17 120
+ 2903 57
+ 2893 2904
= 2905 478
= 1 258
+ 386 17
= 1 2908
refl 1904
law 2910
subst 2909 1904 120 356 2911
refl 120
law 2913
subst 2907 120 1904 2912 2914
* 2908 5
+ 2903 2916
+ 2893 2917
* 2908 1
= 2918 2919
= 1 1738
refl 106
law 2922
subst 2921 106 17 356 2923
subst 1874 17 106 2924 1876
= 2918 1
* 1 258
* 105 258
+ 942 2928
+ 2927 2929
+ 57 2930
* 1904 106
* 2908 1738
= 1 2933
= 2933 1
+ 5 258
* 2936 483
+ 17 386
* 2938 2850
= 2939 1
+ 57 942
+ 2927 2928
+ 2941 2942
+ 1090 2903
* 120 386
+ 1085 2945
+ 2944 2946
= 2947 1
+ 942 2942
+ 57 2949
+ 2903 2946
+ 1090 2951
+ 1090 1
= 2952 2953
+ 1085 1
+ 2903 2955
+ 2903 1
+ 1085 2957
= 2956 2958
+ 2928 8
+ 2928 1
+ 5 2961
= 2960 2962
all 2963
spec 34 942 356
spec 2964 2927 2965
spec 2959 2928 2966
refl 2950
law 2968
subst 2954 2949 2930 2967 2969
+ 2944 1
+ 1090 2957
= 2971 2972
+ 1092 5
+ 2974 1
+ 1092 8
= 2975 2976
all 2977
spec 23 57 356
spec 2978 942 2979
spec 2973 2942 2980
subst 2948 2950 2931 2970 2981
* 5 483
* 258 483
+ 2983 2984
* 17 2850
* 386 2850
+ 2986 2987
= 2988 1
+ 2941 2984
+ 2944 2987
= 2991 2971
= 2987 1
+ 261 2887
+ 387 2893
= 2995 1
+ 2927 2887
+ 1085 2893
= 2998 2955
= 389 955
spec 59 258 356
spec 3000 105 3001
refl 2997
law 3003
subst 2999 2887 2928 3002 3004
+ 1 2893
= 2995 3006
spec 3000 1 3001
refl 2994
law 3009
subst 3007 261 2927 3008 3010
subst 2996 2997 2942 3005 3011
* 386 8
+ 387 389
= 3013 3014
spec 2195 1 2196
spec 3015 105 3016
subst 2993 2994 2942 3012 3017
refl 2990
law 3019
subst 2992 2984 2942 3018 3020
+ 1 2987
= 2988 3022
= 2986 1
+ 52 942
+ 62 2903
+ 1 2903
= 3026 3027
= 63 822
spec 59 5 356
spec 3029 1 3030
refl 3025
law 3032
subst 3028 52 57 3031 3033
* 105 8
+ 128 219
= 3035 3036
all 3037
spec 67 5 356
spec 3038 1 3039
spec 65 105 3040
subst 3024 3025 2941 3034 3041
refl 2985
law 3043
subst 3023 2983 2941 3042 3044
subst 2989 2990 2943 3021 3045
* 2938 1
+ 63 389
= 3047 3048
* 139 1
+ 219 52
= 3050 3051
all 3052
spec 73 5 356
spec 3053 258 3054
spec 3049 483 3055
subst 2940 2985 2943 3046 3056
subst 2940 2943 2931 2982 3057
* 2936 106
* 2938 1738
= 3060 3047
refl 3059
law 3062
subst 3061 106 483 2346 3063
* 1 1738
= 2933 3065
spec 1458 5 1459
refl 2932
law 3068
subst 3066 1904 2936 3067 3069
subst 2935 3059 2937 3064 3070
subst 2935 2937 2931 3058 3071
subst 2934 2932 2931 3072 3069
+ 2927 942
+ 57 3074
+ 2928 3075
+ 1085 2903
+ 1090 3077
+ 2945 3078
= 3079 1
+ 2928 3074
+ 57 3081
+ 2945 3077
+ 1090 3083
= 3084 2953
= 3083 1
+ 2928 942
+ 2927 3087
+ 2945 2903
+ 1085 3089
= 3090 2955
+ 2945 1
+ 1 2945
= 3092 3093
spec 15 2928 356
spec 3094 942 3095
refl 3088
law 3097
subst 3091 3087 2929 3096 3098
+ 2945 2955
+ 1085 3092
= 3100 3101
* 258 417
+ 3103 8
+ 3103 1
+ 5 3105
= 3104 3106
all 3107
spec 34 2928 356
spec 3108 2927 3109
spec 3102 942 3110
subst 3086 3088 2930 3099 3111
refl 3082
law 3113
subst 3085 3081 2930 3112 3114
+ 2945 2953
+ 1090 3092
= 3116 3117
spec 3108 57 3109
spec 3118 3074 3119
subst 3080 3082 2931 3115 3120
* 1904 1
+ 942 3122
+ 2928 3123
+ 2945 2917
= 3125 3092
= 2917 1
+ 57 2927
+ 942 3128
+ 1090 1085
+ 2903 3130
= 3131 1
+ 942 2927
+ 57 3133
+ 2903 1085
+ 1090 3135
= 3136 2953
= 2957 3027
spec 15 942 356
spec 3138 2927 3139
refl 3134
law 3141
subst 3137 3133 3074 3140 3142
+ 2903 2953
= 3144 2972
spec 2964 57 2965
spec 3145 2927 3146
subst 3132 3134 3075 3143 3147
= 2917 2957
= 2916 1
* 2936 1
* 2938 5
= 3152 1
+ 52 261
+ 62 387
= 3155 1
+ 57 261
+ 1090 387
= 3158 2953
refl 3157
law 3160
subst 3159 261 2927 3008 3161
= 3155 2164
refl 3154
law 3164
subst 3163 52 57 3031 3165
subst 3156 3157 3128 3162 3166
spec 3049 1 3055
subst 3153 3154 3128 3167 3168
= 2916 57
refl 3122
law 3171
subst 3170 1904 2936 3067 3172
subst 3150 3151 3128 3169 3173
refl 3123
law 3175
subst 3149 3122 3128 3174 3176
subst 3127 3129 3075 3148 3177
refl 3124
law 3179
subst 3126 3123 3075 3178 3180
+ 1 2917
= 2918 3182
+ 2887 3123
refl 3184
law 3185
subst 3183 2887 2928 3002 3186
subst 2926 3124 3076 3181 3187
subst 2926 3076 2931 3121 3188
subst 2926 2931 2932 3073 3189
subst 2920 106 17 2925 3190
subst 2906 1904 120 2915 3191
mp 2901 2902 3192
intro 3193
mp 2898 356 3194
intro 3195
gen 3196
mp 109 356 3197
intro 3198
dne 3199
mp 2892 356 3200
intro 3201
gen 3202
mp 124 356 3203
intro 3204
dne 3205
intro 3206
intro 3207
gen 3208
gen 3209
gen 3210
gen 3211
mp 138 2886 3212
intro 3213
= 121 17
imp 3215 82
all 3216
imp 3217 82
= 1075 105
imp 3219 82
all 3220
imp 3221 82
+ 120 8
= 3223 17
spec 3220 8 356
+ 258 18
= 3226 1
= 3226 13
= 1 120
= 1 447
refl 1738
law 3231
subst 3230 1738 105 356 3232
refl 105
law 3234
subst 3229 105 1738 3233 3235
+ 1 2850
+ 447 5
= 1 3238
= 3238 1
+ 17 258
+ 3241 5
= 3242 1
+ 5 935
spec 32 120 2826
+ 17 1904
= 3246 25
spec 1077 1 1078
refl 2860
law 3249
subst 3247 121 935 3248 3250
+ 3241 1
+ 17 1075
= 3252 3253
spec 2837 120 2838
spec 3254 1 3255
subst 3243 2860 3244 3251 3256
subst 3243 3244 3237 3245 3257
= 3238 13
spec 1077 5 1078
refl 1893
law 3261
subst 3259 1738 2850 3260 3262
subst 3240 2859 3237 3258 3263
subst 3239 1893 3237 3264 3262
+ 120 13
+ 258 1814
= 3267 1
+ 1 1738
+ 5 447
= 3270 8
refl 3269
law 3272
subst 3271 1738 2850 3260 3273
spec 1346 1 1347
spec 2355 5 3275
subst 3268 3269 3237 3274 3276
= 3226 1075
refl 3223
law 3279
subst 3278 8 13 1850 3280
subst 3227 3266 3237 3277 3281
subst 3227 3237 1893 3265 3282
subst 3228 1738 105 3236 3283
subst 3227 106 17 2925 3284
mp 3224 3225 3285
intro 3286
mp 3222 356 3287
intro 3288
gen 3289
mp 109 356 3290
intro 3291
dne 3292
mp 3218 356 3293
intro 3294
gen 3295
mp 109 356 3296
intro 3297
dne 3298
intro 3299
intro 3300
gen 3301
gen 3302
gen 3303
mp 119 3214 3304
intro 3305
= 843 1
spec 99 0 356
= 2453 1
subst 3309 5 1 356 845
mp 3307 3308 3310
intro 3311
intro 3312
gen 3313
gen 3314
mp 104 3306 3315
intro 3316
spec 93 1 356
spec 3 1 356
mp 3 3318 3319
intro 3320
gen 3321
mp 96 3317 3322
intro 3323
= 2369 1
spec 88 0 356
mp 3325 3326 2374
intro 3327
gen 3328
mp 91 3324 3329
intro 3330
* 1 0
= 3332 0
spec 83 0 356
mul0 1
law 3335
mp 3333 3334 3336
intro 3337
gen 3338
mp 86 3331 3339
intro 3340
* 62 166
* 5 166
* 17 3343
= 3342 3344
imp 77 3345
all 3346
* 52 0
* 5 3332
= 3348 3349
ind 77
* 62 0
= 3352 1
= 0 1
* 5 0
= 815 63
= 1 3355
refl 3332
law 3358
subst 3357 3332 0 3336 3359
refl 3355
law 3361
subst 3356 0 3332 3360 3362
= 1 815
mul0 5
law 3365
subst 3364 3355 0 3366 3362
subst 3354 3355 3349 3363 3367
mul0 52
law 3369
subst 3353 0 3349 3368 3370
mp 3350 3351 3371
* 897 6
= 3373 1
+ 75 62
* 897 5
+ 3376 897
= 3377 1
+ 76 62
* 105 62
+ 3380 897
= 3381 1
+ 52 5
* 17 3383
+ 62 17
* 105 3385
= 3386 219
* 17 6
= 1 3388
mulS 5 1
law 3390
refl 3343
law 3392
subst 3389 3343 3383 3391 3393
refl 3384
law 3395
subst 3387 3383 3343 3394 3396
= 1 3386
+ 62 1
* 105 3399
+ 3380 219
= 3400 3401
* 120 8
+ 292 294
= 3403 3404
all 3405
spec 67 17 356
spec 3406 52 3407
spec 3402 5 3408
subst 3398 3384 3379 3409 3396
subst 3382 3384 3344 3397 3410
+ 1 897
= 3377 3412
refl 3375
law 3414
subst 3413 75 76 356 3415
subst 3378 3379 3344 3411 3416
mulS 62 1
law 3418
subst 3374 3375 3344 3417 3419
intro 3420
gen 3421
mp 3347 3372 3422
gen 3423
gen 3424
mp 80 3341 3425
intro 3426
* 1860 5
= 3428 1
* 1 18
* 5 1860
= 3431 1
+ 822 57
+ 942 1090
= 3434 1
+ 63 57
+ 128 1090
+ 128 1
= 3437 3438
spec 59 1 356
spec 58 5 3440
refl 3436
law 3442
subst 3439 57 52 3441 3443
+ 1 1090
= 3434 3445
spec 58 17 3440
refl 3433
law 3448
subst 3446 822 63 3447 3449
subst 3435 3436 70 3444 3450
* 5 106
+ 942 52
= 3452 3453
spec 67 1 356
spec 66 17 3455
spec 3454 5 3456
subst 3432 3433 70 3451 3457
* 1860 1
* 1 1860
= 3459 3460
spec 59 18 356
spec 3461 1 3462
subst 3429 3430 70 3458 3463
gen 3464
gen 3465
gen 3466
mp 74 3427 3467
intro 3468
* 17 2599
* 17 166
+ 62 3471
= 3470 3472
imp 65 3473
all 3474
* 5 2369
+ 52 3355
= 3476 3477
ind 65
* 17 843
= 3480 1
= 62 1
+ 52 0
+ 62 0
= 3484 3399
refl 3483
law 3486
subst 3485 0 3355 3367 3487
= 1 3484
add0 52
law 3490
subst 3489 3483 52 3491 3487
subst 3482 3483 3477 3488 3492
= 3480 63
refl 3476
law 3495
subst 3494 2369 1 2374 3496
subst 3481 52 3477 3493 3497
mp 3478 3479 3498
* 105 2613
= 3500 1
* 17 9
s 18
* 105 3503
= 3504 1
+ 61 17
* 105 18
+ 3507 105
= 3508 1
+ 64 17
+ 897 128
+ 3511 105
= 3512 1
+ 63 17
+ 62 3514
+ 128 105
+ 897 3516
+ 897 1
= 3517 3518
* 105 6
= 1 3520
mulS 17 1
law 3522
refl 3471
law 3524
subst 3521 3471 3514 3523 3525
refl 3515
law 3527
subst 3519 3514 3471 3526 3528
+ 3511 1
+ 897 3438
= 3530 3531
* 120 105
+ 3533 5
+ 3534 1
+ 3533 8
= 3535 3536
all 3537
spec 23 62 356
spec 3538 63 3539
spec 3532 17 3540
subst 3513 3515 3472 3529 3541
= 3508 483
refl 3506
law 3544
subst 3543 61 64 356 3545
subst 3509 3510 3472 3542 3546
mulS 17 8
law 3548
subst 3505 3506 3472 3547 3549
= 3500 219
addS 5 1
law 3552
refl 3470
law 3554
subst 3551 2599 9 3553 3555
subst 3501 3502 3472 3550 3556
intro 3557
gen 3558
mp 3475 3499 3559
gen 3560
gen 3561
mp 68 3469 3562
intro 3563
* 166 5
= 3343 3565
imp 58 3566
all 3567
= 3332 48
ind 58
= 3355 1
* 0 5
= 1 3572
spec 49 1 356
refl 48
law 3575
subst 3573 48 0 3574 3576
subst 3571 0 48 3577 3336
mp 3569 3570 3578
= 3388 1
= 3385 1
+ 57 5
* 6 17
= 1 3583
spec 55 1 356
spec 54 5 3585
refl 3565
law 3587
subst 3584 3565 3582 3586 3588
= 3385 42
refl 3383
law 3591
subst 3590 52 57 356 3592
subst 3581 3582 3565 3589 3593
subst 3580 3383 3565 3594 3391
intro 3595
gen 3596
mp 3568 3579 3597
gen 3598
mp 60 3564 3599
intro 3600
* 6 166
+ 3343 166
= 3602 3603
imp 54 3604
all 3605
* 166 0
+ 3332 0
= 3607 3608
ind 54
* 6 0
= 3611 1
+ 3355 0
= 1 3613
add0 3332
law 3615
refl 3608
law 3617
subst 3614 3608 3332 3616 3618
subst 3354 3332 3608 3619 3360
mul0 166
law 3621
subst 3612 0 3608 3620 3622
mp 3609 3610 3623
* 149 6
= 3625 1
+ 51 6
* 149 5
+ 3628 149
= 3629 1
+ 53 6
+ 62 5
+ 3632 149
= 3633 1
+ 53 5
s 3635
+ 3632 17
s 3637
= 3638 1
+ 3383 1
s 3640
+ 3385 5
s 3642
= 3643 1
+ 3383 166
+ 3385 6
= 3646 2601
refl 3645
law 3648
subst 3647 3383 3343 3394 3649
= 1 3646
addS 3383 1
law 3652
subst 3651 3645 3641 3653 3649
subst 3644 3645 3603 3650 3654
= 3638 166
+ 3632 1
+ 3399 5
= 3657 3658
+ 897 5
+ 3660 1
+ 3518 5
= 3661 3662
all 3663
spec 29 52 356
spec 3664 1 3665
spec 3659 5 3666
refl 3636
law 3668
subst 3656 3635 3640 3667 3669
subst 3639 3641 3603 3655 3670
addS 53 5
law 3672
subst 3634 3636 3603 3671 3673
= 3629 2605
refl 3627
law 3676
subst 3675 51 53 356 3677
subst 3630 3631 3603 3674 3678
mulS 6 1
law 3680
subst 3626 3627 3603 3679 3681
intro 3682
gen 3683
mp 3606 3624 3684
gen 3685
mp 56 3601 3686
intro 3687
* 0 166
= 3689 0
imp 49 3690
all 3691
* 0 0
= 3693 0
ind 49
mul0 0
law 3696
mp 3694 3695 3697
* 0 6
= 3699 1
+ 48 0
+ 3572 0
= 3702 1
add0 48
law 3704
subst 3703 48 0 356 3705
mulS 0 1
law 3707
subst 3700 3701 0 3706 3708
intro 3709
gen 3710
mp 3692 3698 3711
mp 50 3688 3712
intro 3713
= 106 25
= 105 17
imp 3715 3716
= 121 8
= 120 5
imp 3718 3719
all 3720
spec 40 17 356
spec 3721 5 3722
spec 3717 1 3723
= 139 1
= 1354 1
spec 14 5 2364
subst 3726 13 8 3727 356
subst 3725 42 8 3728 1389
mp 36 3724 3729
intro 3730
gen 3731
gen 3732
gen 3733
mp 47 3714 3734
intro 3735
+ 17 166
= 3737 2599
imp 3738 37
imp 38 3739
all 3740
= 843 2369
imp 3742 97
ind 38
subst 3309 2369 1 2374 356
subst 820 843 1 3745 2620
intro 3746
mp 3743 3744 3747
= 2707 9
inj 25 8
law 3750
+ 105 6
= 3752 1
subst 3753 2599 9 3553 356
= 1 3752
addS 17 1
law 3756
refl 3737
law 3758
subst 3755 3737 2707 3757 3759
subst 2710 3737 9 3754 3760
mp 3749 3751 3761
mp 36 356 3762
intro 3763
intro 3764
gen 3765
mp 3741 3748 3766
gen 3767
gen 3768
mp 41 3736 3769
intro 3770
+ 105 18
= 3772 1
+ 1860 5
= 3774 1
+ 1814 1
+ 1958 1
+ 17 106
= 3777 3778
spec 2837 17 2838
spec 3779 1 3780
= 3774 13
spec 484 5 485
refl 19
law 3784
subst 3782 18 1814 3783 3785
subst 3775 3776 31 3781 3786
= 1 3774
+ 1860 1
+ 105 25
= 3789 3790
= 1893 3223
all 3792
spec 23 17 356
spec 3793 5 3794
spec 3791 1 3795
subst 3788 19 20 3796 3785
subst 3773 19 31 3787 3797
gen 3798
gen 3799
gen 3800
mp 35 3771 3801
intro 3802
+ 17 13
+ 139 17
= 1 3805
spec 3793 1 3794
spec 2836 5 3807
refl 26
law 3809
subst 3806 26 3804 3808 3810
= 3772 106
refl 20
law 3813
subst 3812 8 13 1850 3814
subst 3773 3804 26 3811 3815
subst 3775 20 26 3816 3796
gen 3817
gen 3818
gen 3819
mp 30 3803 3820
intro 3821
+ 18 166
+ 17 2599
= 3823 3824
imp 21 3825
all 3826
+ 8 0
+ 5 2369
= 3828 3829
ind 21
+ 18 0
= 3832 1
= 18 25
= 1 843
refl 2369
law 3836
subst 3835 2369 1 2374 3837
refl 8
law 3839
subst 3834 1 2369 3838 3840
add0 8
law 3842
subst 3833 8 3829 3841 3843
mp 3830 3831 3844
+ 1860 6
= 3846 1
s 19
s 3774
= 3849 1
s 20
s 3772
= 3852 1
+ 17 9
+ 105 3503
= 3855 106
= 1 2613
subst 3857 2599 9 3553 2676
refl 3854
law 3859
subst 3856 9 2599 3858 3860
= 1 3855
addS 17 8
law 3863
subst 3862 3854 3851 3864 3860
subst 3853 3854 3824 3861 3865
= 3849 166
refl 3848
law 3868
subst 3867 19 20 356 3869
subst 3850 3851 3824 3866 3870
addS 18 1
law 3872
subst 3847 3848 3824 3871 3873
intro 3874
gen 3875
mp 3827 3845 3876
gen 3877
gen 3878
mp 24 3822 3879
intro 3880
+ 166 5
= 2599 3882
imp 14 3883
all 3884
= 2369 2
ind 14
= 1 1894
refl 2
law 3889
subst 3888 2 1 3319 3890
subst 3307 1 2 3891 2374
mp 3886 3887 3892
= 3503 1
s 13
+ 6 17
= 1 3896
spec 11 1 356
spec 10 5 3898
refl 3882
law 3900
subst 3897 3882 3895 3899 3901
= 3503 166
refl 9
law 3904
subst 3903 8 13 356 3905
subst 3894 3895 3882 3902 3906
subst 2614 9 3882 3907 3553
intro 3908
gen 3909
mp 3885 3893 3910
gen 3911
mp 16 3881 3912
intro 3913
+ 6 166
s 2599
= 3915 3916
imp 10 3917
all 3918
+ 166 0
= 3920 2370
ind 10
+ 6 0
= 3923 1
subst 2563 1 2369 3838 2588
add0 166
law 3926
subst 3924 166 2370 3925 3927
mp 3921 3922 3928
+ 149 6
= 3930 1
s 7
s 2615
= 3933 1
s 9
s 3503
= 3936 166
refl 3935
law 3938
subst 3937 9 2599 3858 3939
= 3933 166
refl 3932
law 3942
subst 3941 7 9 356 3943
subst 3934 3935 3916 3940 3944
addS 6 1
law 3946
subst 3931 3932 3916 3945 3947
intro 3948
gen 3949
mp 3919 3929 3950
gen 3951
mp 12 3914 3952
intro 3953
+ 0 166
= 3955 166
imp 3 3956
all 3957
+ 0 0
= 3959 0
ind 3
add0 0
law 3962
mp 3960 3961 3963
+ 0 6
= 3965 1
s 2
s 1894
= 3968 166
refl 3967
law 3970
subst 3969 2 1 356 3971
addS 0 1
law 3973
subst 3966 3967 166 3972 3974
intro 3975
gen 3976
mp 3958 3964 3977
mp 4 3954 3978"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n2) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + n2)) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + n2)) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n2)) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + n2))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + n2))) → (n3 = (Nat.succ 0))))))))))) :=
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
