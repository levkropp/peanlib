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
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n1
* 9 1
v n4
= 10 11
imp 12 5
all 13
imp 14 5
+ 0 3
= 10 16
imp 17 5
all 18
imp 19 5
z
s 21
= 1 22
imp 20 23
imp 15 24
all 25
= 10 3
imp 27 5
all 28
imp 29 5
imp 30 23
imp 15 31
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
imp 360 207
all 369
imp 368 370
imp 370 368
imp 372 82
imp 371 373
imp 374 82
+ 361 259
= 376 262
imp 377 82
all 378
imp 379 82
imp 380 82
all 381
imp 382 82
+ 258 120
v n6
* 385 5
+ 384 386
* 385 1
+ 17 388
= 387 389
imp 390 82
all 391
imp 392 82
imp 393 82
all 394
imp 395 82
= 52 385
imp 397 82
all 398
imp 399 82
= 52 384
imp 401 82
all 402
imp 403 82
imp 404 203
imp 400 405
all 406
imp 400 204
all 408
imp 407 409
imp 409 407
imp 411 82
imp 410 412
imp 413 82
imp 396 414
v n7
* 416 5
+ 105 417
* 416 1
+ 17 419
= 418 420
imp 421 82
all 422
imp 423 82
imp 424 82
all 425
imp 426 82
= 52 416
imp 428 82
all 429
imp 430 82
imp 431 207
all 432
imp 431 204
all 434
imp 433 435
imp 435 433
imp 437 82
imp 436 438
imp 439 82
imp 427 440
all 441
spec 354 105 356
spec 442 18 443
spec 415 5 444
+ 17 120
+ 446 386
+ 120 388
= 447 448
imp 449 82
all 450
imp 451 82
imp 452 82
all 453
imp 454 82
+ 292 17
* 120 0
+ 456 457
= 458 295
imp 459 82
all 460
imp 461 82
* 258 17
+ 463 105
+ 464 259
= 465 262
imp 466 82
all 467
imp 468 82
imp 469 82
spec 470 0 356
+ 219 5
* 105 0
+ 472 473
+ 5 219
= 474 475
spec 460 1 356
= 458 1
* 1 105
+ 479 5
= 1 303
= 303 1
+ 5 479
= 25 42
spec 15 5 356
spec 484 479 485
= 303 25
* 1 120
= 294 488
spec 59 105 356
spec 489 1 490
refl 475
law 492
subst 487 219 479 491 493
subst 482 483 480 486 494
subst 481 475 480 495 493
+ 480 0
add0 480
law 498
+ 480 473
* 5 120
+ 501 17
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
= 456 42
refl 472
law 514
subst 513 219 479 491 515
refl 474
law 517
subst 512 472 480 516 518
subst 478 500 497 510 519
subst 478 497 480 499 520
subst 478 480 475 496 521
mp 476 477 522
intro 523
mp 462 471 524
intro 525
subst 455 219 17 356 526
mp 383 445 527
mp 375 356 528
intro 529
gen 530
mp 222 356 531
intro 532
dne 533
intro 534
gen 535
gen 536
gen 537
intro 538
spec 211 1 356
spec 210 17 540
imp 360 203
imp 332 542
all 543
imp 201 542
all 545
imp 544 546
imp 285 547
+ 105 386
= 549 389
imp 550 82
all 551
imp 552 82
imp 553 82
all 554
imp 555 82
imp 400 203
imp 197 557
all 558
imp 201 557
all 560
imp 559 561
imp 556 562
all 563
spec 341 17 356
spec 564 5 565
spec 548 1 566
mp 302 567 356
imp 360 204
all 569
imp 570 546
spec 211 17 356
spec 571 5 572
mp 344 573 356
mp 335 568 574
mp 337 541 575
intro 576
mp 347 356 577
imp 346 337
spec 211 5 356
spec 579 17 580
imp 197 542
all 582
imp 583 546
imp 278 584
spec 564 1 565
spec 585 5 586
+ 17 259
+ 120 261
= 588 589
imp 590 82
all 591
imp 592 82
imp 593 82
all 594
imp 595 82
imp 285 596
+ 17 386
+ 105 388
= 598 599
imp 600 82
all 601
imp 602 82
imp 603 82
all 604
imp 605 82
imp 556 606
all 607
spec 314 17 356
spec 608 5 609
spec 597 1 610
mp 302 611 356
mp 311 587 612
spec 571 1 572
mp 346 614 356
mp 337 613 615
mp 335 581 616
intro 617
mp 348 578 618
intro 619
intro 620
gen 621
gen 622
gen 623
mp 355 539 624
intro 625
spec 543 1 356
+ 120 62
+ 0 63
= 628 629
imp 630 82
all 631
imp 632 82
imp 633 82
all 634
imp 635 82
spec 256 1 356
spec 255 17 637
+ 105 62
= 639 629
imp 640 82
all 641
imp 642 82
imp 643 82
all 644
imp 645 82
+ 105 63
= 628 647
imp 648 82
all 649
imp 650 82
imp 651 82
all 652
imp 653 82
+ 258 128
+ 120 219
= 655 656
imp 657 82
all 658
imp 659 82
imp 660 82
all 661
imp 662 82
+ 120 128
+ 17 219
= 664 665
imp 666 82
all 667
imp 668 82
imp 669 82
all 670
imp 671 82
= 655 665
imp 673 82
all 674
imp 675 82
imp 676 82
all 677
imp 678 82
imp 672 679
imp 663 680
+ 385 292
= 682 304
imp 683 82
all 684
imp 685 82
imp 686 82
all 687
imp 688 82
= 682 295
imp 690 82
all 691
imp 692 82
imp 693 82
all 694
imp 695 82
imp 302 696
imp 689 697
all 698
spec 290 1 356
spec 289 17 700
spec 699 5 701
spec 681 0 702
+ 120 63
= 639 704
imp 705 82
all 706
imp 707 82
imp 708 82
all 709
imp 710 82
= 242 656
imp 712 82
all 713
imp 714 82
imp 715 82
all 716
imp 717 82
imp 672 718
spec 314 1 356
spec 313 5 720
spec 719 17 721
= 270 589
imp 723 82
all 724
imp 725 82
imp 726 82
all 727
imp 728 82
= 63 258
imp 730 82
all 731
imp 732 82
+ 120 386
= 734 389
imp 735 82
all 736
imp 737 82
imp 738 82
all 739
imp 740 82
imp 741 672
imp 733 742
= 219 385
imp 744 82
all 745
imp 746 82
imp 427 302
imp 747 748
all 749
spec 324 1 356
spec 323 105 751
spec 750 5 752
spec 743 17 753
mp 332 754 356
+ 258 386
= 756 389
imp 757 82
all 758
imp 759 82
imp 760 82
all 761
imp 762 82
+ 258 388
= 598 764
imp 765 82
all 766
imp 767 82
imp 768 82
all 769
imp 770 82
imp 763 771
+ 17 417
+ 105 419
= 773 774
imp 775 82
all 776
imp 777 82
imp 778 82
all 779
imp 780 82
imp 427 781
all 782
spec 314 105 356
spec 783 17 784
spec 772 5 785
mp 269 786 356
mp 729 755 787
mp 711 722 788
mp 654 703 789
spec 327 1 356
spec 326 5 791
mp 201 792 356
mp 646 790 793
mp 636 638 794
mp 197 627 795
mp 332 796 356
intro 797
intro 798
gen 799
intro 800
intro 801
gen 802
gen 803
gen 804
mp 342 626 805
intro 806
+ 0 294
= 293 808
imp 809 82
all 810
imp 811 82
imp 812 82
all 813
imp 814 82
+ 17 473
= 816 243
imp 817 82
all 818
imp 819 82
spec 813 0 356
* 17 0
+ 5 822
= 823 629
spec 818 1 356
= 816 1
= 17 1
= 128 1
* 1 17
+ 0 128
= 1 830
= 830 1
+ 0 829
spec 3 829 356
= 830 2
= 219 479
spec 59 17 356
spec 836 1 837
refl 629
law 839
subst 835 63 829 838 840
subst 832 833 829 834 841
subst 831 629 829 842 840
subst 828 829 629 843 838
= 1 128
refl 63
law 846
subst 845 63 5 356 847
subst 827 63 629 844 848
+ 5 0
add0 5
law 851
= 816 25
mul0 17
law 854
refl 823
law 856
subst 853 822 0 855 857
subst 826 850 5 852 858
subst 826 5 629 849 859
mp 824 825 860
intro 861
mp 820 821 862
intro 863
mp 815 356 864
intro 865
gen 866
mp 253 356 867
intro 868
dne 869
intro 870
gen 871
gen 872
mp 328 807 873
intro 874
= 734 599
imp 876 82
all 877
imp 878 82
imp 879 82
all 880
imp 881 82
+ 258 417
+ 120 419
= 883 884
imp 885 82
all 886
imp 887 82
imp 888 82
all 889
imp 890 82
v n8
* 892 5
+ 385 893
* 892 1
+ 258 895
= 894 896
imp 897 82
all 898
imp 899 82
imp 900 82
all 901
imp 902 82
* 105 17
* 416 904
+ 258 905
= 906 884
imp 907 82
all 908
imp 909 82
spec 901 62 356
* 385 62
+ 120 912
* 385 63
+ 105 914
= 913 915
spec 908 63 356
= 906 1
* 385 17
* 919 5
+ 120 920
* 416 105
* 922 17
+ 258 923
= 924 1
+ 258 919
= 926 1
= 734 1
* 919 1
+ 105 929
* 922 5
+ 120 931
= 932 1
* 17 385
* 1 934
+ 935 105
* 416 128
+ 120 937
= 1 938
= 938 1
+ 105 935
+ 1 120
= 121 942
spec 15 105 356
spec 943 935 944
= 938 121
= 937 1
* 385 829
* 5 105
* 416 949
= 950 1
* 1 919
* 5 922
= 953 52
* 1 416
= 419 955
spec 59 385 356
spec 956 17 957
refl 952
law 959
subst 954 919 934 958 960
* 1 385
* 962 17
* 5 416
* 964 1
* 5 419
= 965 966
spec 79 1 356
spec 78 385 968
spec 967 17 969
* 388 17
* 417 105
= 972 479
spec 956 1 957
refl 971
law 975
subst 973 388 962 974 976
= 1 972
* 417 1
* 416 52
= 979 980
* 893 1
* 892 52
= 982 983
all 984
spec 79 385 356
spec 985 1 986
spec 981 17 987
subst 978 971 948 988 976
subst 951 971 963 977 989
subst 951 963 952 970 990
subst 951 952 935 961 991
= 937 419
refl 914
law 994
subst 993 63 829 838 995
subst 947 948 935 992 996
refl 915
law 998
subst 946 914 935 997 999
subst 940 941 936 945 1000
subst 939 915 936 1001 999
= 932 121
= 931 1
* 934 1
* 105 416
* 1006 5
= 1007 1
* 17 962
* 105 964
= 1010 1
* 829 385
* 949 1
* 5 219
= 1013 1014
spec 78 17 968
spec 1015 385 1016
* 63 385
* 128 416
= 1019 955
refl 1018
law 1021
subst 1020 63 829 838 1022
= 1 1019
* 128 1
* 105 52
= 1025 1026
* 292 1
* 120 52
= 1028 1029
all 1030
spec 79 17 356
spec 1031 1 1032
spec 1027 385 1033
subst 1024 1018 1009 1034 1022
subst 1011 1018 1012 1023 1035
subst 1011 1012 935 1017 1036
* 17 388
* 105 417
= 1039 219
refl 1038
law 1041
subst 1040 388 962 974 1042
* 1006 1
* 105 419
= 1044 1045
spec 1031 385 1032
spec 1046 1 1047
subst 1008 1038 1009 1043 1048
subst 1008 1009 935 1037 1049
= 931 57
refl 929
law 1052
subst 1051 919 934 958 1053
subst 1004 1005 935 1050 1054
refl 930
law 1056
subst 1003 929 935 1055 1057
subst 933 941 936 945 1058
subst 933 936 915 1002 1059
+ 120 57
= 734 1061
= 1 922
refl 919
law 1064
subst 1063 919 258 356 1065
refl 262
law 1067
subst 1062 258 919 1066 1068
subst 928 930 915 1060 1069
subst 927 262 915 1070 356
+ 258 829
= 924 1072
refl 921
law 1074
subst 1073 919 258 356 1075
subst 925 260 915 1071 1076
* 5 934
+ 1078 120
= 1 924
+ 120 1078
+ 258 1
+ 1 258
= 1082 1083
spec 15 120 356
spec 1084 1078 1085
= 924 1082
= 923 1
* 934 5
* 1006 17
= 1090 1
* 5 385
* 17 1092
* 17 416
* 105 1094
= 1095 1
* 5 17
* 1097 385
* 17 105
* 1099 1
* 17 219
= 1100 1101
all 1027
spec 79 5 356
spec 1103 17 1104
spec 1102 385 1105
* 62 385
* 904 416
= 1108 955
spec 836 5 837
refl 1107
law 1111
subst 1109 62 1097 1110 1112
= 1 1108
* 904 1
* 105 63
= 1115 1116
spec 1031 5 1032
spec 1117 385 1118
subst 1114 1107 1093 1119 1112
subst 1096 1107 1098 1113 1120
subst 1096 1098 1078 1106 1121
* 17 386
* 416 17
* 105 1124
= 1125 219
spec 956 5 957
refl 1123
law 1128
subst 1126 386 1092 1127 1129
spec 1046 5 1047
subst 1091 1123 1093 1130 1131
subst 1091 1093 1078 1122 1132
= 923 829
refl 920
law 1135
subst 1134 919 934 958 1136
subst 1088 1089 1078 1133 1137
subst 1087 920 1078 1138 1075
subst 925 1081 1079 1086 1139
subst 1080 921 1079 1140 1075
= 906 1082
= 905 1
* 385 1097
* 416 1099
= 1145 1
* 5 919
* 17 922
= 1148 63
refl 1147
law 1150
subst 1149 919 934 958 1151
* 1092 17
* 1094 1
* 17 419
= 1154 1155
spec 1103 385 1104
spec 1156 17 1157
* 386 17
* 1124 105
= 1160 479
refl 1159
law 1162
subst 1161 386 1092 1127 1163
= 1 1160
* 1124 1
* 416 63
= 1166 1167
spec 985 5 986
spec 1168 17 1169
subst 1165 1159 1144 1170 1163
subst 1146 1159 1153 1164 1171
subst 1146 1153 1147 1158 1172
subst 1146 1147 1078 1152 1173
= 905 419
refl 912
law 1176
subst 1175 62 1097 1110 1177
subst 1143 1144 1078 1174 1178
refl 913
law 1180
subst 1142 912 1078 1179 1181
subst 918 1081 1079 1086 1182
subst 918 1079 921 1141 1183
subst 918 921 915 1077 1184
mp 916 917 1185
intro 1186
mp 910 911 1187
intro 1188
mp 903 356 1189
intro 1190
gen 1191
mp 265 356 1192
intro 1193
dne 1194
mp 891 356 1195
intro 1196
gen 1197
mp 268 356 1198
intro 1199
dne 1200
mp 882 356 1201
intro 1202
gen 1203
mp 318 356 1204
intro 1205
dne 1206
intro 1207
intro 1208
gen 1209
gen 1210
gen 1211
gen 1212
mp 325 875 1213
intro 1214
= 734 764
imp 1216 82
all 1217
imp 1218 82
imp 1219 82
all 1220
imp 1221 82
spec 1220 1 356
= 295 293
spec 724 5 356
+ 120 463
= 1 1226
refl 293
law 1228
subst 1227 293 295 356 1229
mp 1224 1225 1230
intro 1231
mp 726 1223 1232
intro 1233
mp 1222 356 1234
intro 1235
gen 1236
mp 298 356 1237
intro 1238
dne 1239
mp 729 356 1240
intro 1241
gen 1242
mp 301 356 1243
intro 1244
dne 1245
intro 1246
gen 1247
gen 1248
gen 1249
mp 315 1215 1250
intro 1251
= 756 599
imp 1253 82
all 1254
imp 1255 82
imp 1256 82
all 1257
imp 1258 82
+ 385 417
= 1260 884
imp 1261 82
all 1262
imp 1263 82
imp 1264 82
all 1265
imp 1266 82
+ 416 893
= 1268 896
imp 1269 82
all 1270
imp 1271 82
imp 1272 82
all 1273
imp 1274 82
v n9
* 1276 5
+ 892 1277
* 1276 1
+ 385 1279
= 1278 1280
imp 1281 82
all 1282
imp 1283 82
imp 1284 82
all 1285
imp 1286 82
+ 120 17
* 892 1288
+ 416 1289
= 1290 896
imp 1291 82
all 1292
imp 1293 82
spec 1285 139 356
* 416 139
+ 385 1296
* 416 25
+ 120 1298
= 1297 1299
spec 1292 25 356
= 1290 1
+ 385 922
+ 1303 417
* 892 120
+ 416 1305
* 892 17
+ 1306 1307
= 1308 1
+ 258 1124
+ 1310 417
* 892 105
+ 385 1312
+ 1313 1307
= 1314 1
+ 883 1124
+ 385 1307
+ 1317 1312
= 1318 1
+ 884 1124
+ 258 893
+ 1321 1312
= 1322 1
+ 1094 120
+ 955 1324
* 892 139
+ 258 1326
= 1 1327
= 1327 1
+ 955 1094
+ 120 1330
* 5 892
* 105 892
+ 1332 1333
+ 258 1334
= 1335 1
+ 120 1094
+ 955 1337
+ 258 1333
+ 1332 1339
+ 1332 1
= 1340 1341
spec 1084 1094 1085
refl 1338
law 1344
subst 1342 1337 1324 1343 1345
+ 258 1341
+ 1332 1082
= 1347 1348
+ 385 8
+ 385 1
+ 5 1351
= 1350 1352
all 1353
spec 34 120 356
spec 1354 955 1355
spec 1349 1094 1356
subst 1336 1338 1325 1346 1357
= 1327 1082
= 1326 1
* 416 42
+ 5 105
* 892 1362
= 1363 1
+ 419 1124
+ 893 1312
= 1366 1
+ 955 1124
+ 1332 1312
= 1369 1341
* 1 892
= 895 1371
spec 59 416 356
spec 1372 17 1373
refl 1368
law 1375
subst 1370 1124 1094 1374 1376
+ 1 1312
= 1366 1378
spec 1372 1 1373
refl 1365
law 1381
subst 1379 419 955 1380 1382
subst 1367 1368 1330 1377 1383
* 892 8
+ 893 895
= 1385 1386
* 1276 8
+ 1277 1279
= 1388 1389
all 1390
spec 67 416 356
spec 1391 1 1392
spec 1387 17 1393
subst 1364 1365 1330 1384 1394
= 1326 895
+ 1 105
= 106 1397
spec 15 17 356
spec 1398 1 1399
refl 1298
law 1401
subst 1396 25 42 1400 1402
subst 1360 1361 1330 1395 1403
refl 1299
law 1405
subst 1359 1298 1330 1404 1406
subst 1329 1331 1325 1358 1407
subst 1328 1299 1325 1408 1406
+ 955 120
+ 1410 1094
+ 1332 258
+ 1412 1333
= 1413 1
+ 1412 1
= 1415 1348
* 17 1276
+ 1417 5
+ 1418 1
+ 1417 8
= 1419 1420
all 1421
spec 23 955 356
spec 1422 120 1423
spec 1416 1094 1424
subst 1414 1338 1325 1346 1425
+ 1410 1124
+ 1412 1312
= 1428 1415
refl 1427
law 1430
subst 1429 1124 1094 1374 1431
= 1322 1378
= 1321 1
+ 120 955
spec 1084 955 1085
= 1321 1082
refl 884
law 1438
subst 1437 419 955 1380 1439
subst 1434 1435 1410 1436 1440
refl 1320
law 1442
subst 1433 884 1410 1441 1443
subst 1323 1427 1411 1432 1444
subst 1323 1411 1325 1426 1445
subst 1323 1325 1299 1409 1446
= 1318 1378
refl 1316
law 1449
subst 1448 883 884 356 1450
subst 1319 1320 1299 1447 1451
+ 1094 258
+ 964 1453
= 1 1318
+ 964 258
+ 1456 1094
* 17 892
+ 1458 385
+ 1459 1333
= 1460 1
+ 258 1094
+ 964 1462
+ 385 1333
+ 1458 1464
+ 1458 1
= 1465 1466
+ 1 385
= 1351 1468
spec 15 258 356
spec 1469 1094 1470
refl 1463
law 1472
subst 1467 1462 1453 1471 1473
+ 1459 1
+ 1458 1351
= 1475 1476
* 105 1276
+ 1478 5
+ 1479 1
+ 1478 8
= 1480 1481
all 1482
spec 23 964 356
spec 1483 258 1484
spec 1477 1094 1485
subst 1461 1463 1454 1474 1486
+ 1456 1124
+ 1459 1312
= 1489 1475
refl 1488
law 1491
subst 1490 1124 1094 1374 1492
= 1317 1
+ 258 964
spec 1469 964 1470
= 1317 1351
spec 1372 5 1373
refl 883
law 1499
subst 1497 417 964 1498 1500
subst 1494 1495 1456 1496 1501
subst 1448 883 1456 1502 1450
subst 1319 1488 1457 1493 1503
subst 1319 1457 1454 1487 1504
subst 1455 1316 1454 1505 1450
+ 1453 964
+ 1333 385
+ 1508 1458
= 1509 1
+ 1094 1456
+ 1333 1466
+ 1333 1
+ 1458 1513
= 1512 1514
* 120 1276
+ 1516 8
+ 1516 1
+ 5 1518
= 1517 1519
all 1520
spec 34 1094 356
spec 1521 964 1522
spec 1515 258 1523
+ 1094 1495
+ 385 1458
+ 1333 1526
= 1527 1513
refl 1525
law 1529
subst 1528 1495 1456 1496 1530
+ 1508 1
+ 1333 1351
= 1532 1533
+ 1516 5
+ 1535 1
= 1536 1517
all 1537
spec 23 1094 356
spec 1538 258 1539
spec 1534 964 1540
subst 1510 1525 1511 1531 1541
subst 1510 1511 1454 1524 1542
+ 1453 417
+ 1508 1307
= 1545 1532
refl 1544
law 1547
subst 1546 417 964 1498 1548
+ 1 1307
= 1314 1550
= 1313 1
= 1313 1351
refl 1310
law 1554
subst 1553 1124 1094 1374 1555
subst 1552 1462 1453 1471 1556
refl 1311
law 1558
subst 1551 1310 1453 1557 1559
subst 1315 1544 1507 1549 1560
subst 1315 1507 1454 1543 1561
subst 1315 1454 1316 1506 1562
subst 1315 1316 1299 1452 1563
= 1308 1550
refl 1304
law 1566
subst 1565 1303 1310 356 1567
subst 1309 1311 1299 1564 1568
+ 1006 385
+ 964 1570
= 1 1308
+ 1570 964
* 120 892
+ 1574 416
+ 1575 1458
= 1576 1
+ 964 385
+ 1006 1578
+ 1574 1466
+ 1574 1
+ 1458 1581
= 1580 1582
* 258 1276
+ 1584 8
+ 1584 1
+ 5 1586
= 1585 1587
all 1588
spec 34 1006 356
spec 1589 964 1590
spec 1583 385 1591
+ 385 964
+ 1006 1593
+ 416 1458
+ 1574 1595
= 1596 1581
+ 416 1
+ 1 416
= 1598 1599
spec 15 385 356
spec 1600 964 1601
refl 1594
law 1603
subst 1597 1593 1578 1602 1604
+ 1575 1
+ 1574 1598
= 1606 1607
+ 1584 5
+ 1609 1
= 1610 1585
all 1611
spec 23 1006 356
spec 1612 385 1613
spec 1608 964 1614
subst 1577 1594 1579 1605 1615
subst 1577 1579 1571 1592 1616
+ 1570 417
+ 1575 1307
= 1619 1606
refl 1618
law 1621
subst 1620 417 964 1498 1622
= 1306 1
+ 385 1006
spec 1600 1006 1601
= 1306 1598
spec 1372 105 1373
refl 1303
law 1629
subst 1627 922 1006 1628 1630
subst 1624 1625 1570 1626 1631
subst 1565 1303 1570 1632 1567
subst 1309 1618 1573 1623 1633
subst 1309 1573 1571 1617 1634
subst 1572 1304 1571 1635 1567
+ 964 1006
+ 385 1637
+ 1458 1574
+ 416 1639
= 1640 1
+ 964 1625
+ 416 1574
+ 1458 1643
= 1644 1466
refl 1642
law 1646
subst 1645 1625 1570 1626 1647
+ 416 1466
+ 1458 1598
= 1649 1650
+ 892 8
+ 892 1
+ 5 1653
= 1652 1654
all 1655
spec 34 385 356
spec 1656 964 1657
spec 1651 1006 1658
subst 1641 1642 1571 1648 1659
= 1290 1598
= 1289 1
* 416 1362
* 892 446
= 1664 1
+ 417 922
+ 1307 1305
= 1667 1
+ 964 922
+ 1458 1305
= 1670 1466
refl 1669
law 1672
subst 1671 922 1006 1628 1673
+ 1 1305
= 1667 1675
refl 1666
law 1677
subst 1676 417 964 1498 1678
subst 1668 1669 1637 1674 1679
* 892 25
+ 1307 895
= 1681 1682
spec 1391 5 1392
spec 1683 105 1684
subst 1665 1666 1637 1680 1685
= 1289 895
spec 943 5 944
refl 1296
law 1689
subst 1687 139 1362 1688 1690
subst 1662 1663 1637 1686 1691
refl 1297
law 1693
subst 1661 1296 1637 1692 1694
subst 1302 1638 1571 1660 1695
subst 1302 1571 1304 1636 1696
subst 1302 1304 1299 1569 1697
mp 1300 1301 1698
intro 1699
mp 1294 1295 1700
intro 1701
mp 1287 356 1702
intro 1703
gen 1704
mp 887 356 1705
intro 1706
dne 1707
mp 1275 356 1708
intro 1709
gen 1710
mp 890 356 1711
intro 1712
dne 1713
mp 1267 356 1714
intro 1715
gen 1716
mp 265 356 1717
intro 1718
dne 1719
mp 1259 356 1720
intro 1721
gen 1722
mp 268 356 1723
intro 1724
dne 1725
intro 1726
intro 1727
gen 1728
gen 1729
gen 1730
gen 1731
mp 291 1252 1732
intro 1733
+ 105 126
= 294 1735
imp 1736 82
all 1737
imp 1738 82
= 294 126
imp 1740 82
all 1741
imp 1742 82
= 261 5
imp 1744 82
all 1745
imp 1746 82
+ 120 5
= 261 1748
imp 1749 82
all 1750
imp 1751 82
= 261 120
imp 1753 82
all 1754
imp 1755 82
imp 1752 1756
imp 1747 1757
= 388 5
imp 1759 82
all 1760
imp 1761 82
= 388 18
imp 1763 82
all 1764
imp 1765 82
= 388 17
imp 1767 82
all 1768
imp 1769 82
imp 1766 1770
imp 1762 1771
all 1772
spec 240 105 356
spec 1773 17 1774
spec 1758 128 1775
= 128 128
spec 1741 5 356
refl 128
law 1779
mp 1777 1778 1780
intro 1781
mp 1743 1776 1782
= 219 242
spec 1737 1 356
= 292 1
= 1 1735
refl 242
law 1788
subst 1787 242 243 356 1789
+ 0 292
= 1 1791
= 1791 1
+ 0 479
spec 3 479 356
= 1791 2
refl 243
law 1797
subst 1796 219 479 491 1798
subst 1793 1794 479 1795 1799
subst 1792 243 479 1800 1798
subst 1786 479 243 1801 491
subst 1786 243 242 1790 1802
mp 1784 1785 1803
intro 1804
mp 1739 1783 1805
mp 319 356 1806
intro 1807
gen 1808
mp 246 356 1809
intro 1810
dne 1811
mp 223 356 1812
intro 1813
gen 1814
mp 249 356 1815
intro 1816
dne 1817
intro 1818
gen 1819
gen 1820
mp 257 1734 1821
intro 1822
+ 5 17
= 219 1824
imp 1825 82
all 1826
imp 1827 82
= 294 17
imp 1829 82
all 1830
imp 1831 82
= 294 18
imp 1833 82
all 1834
imp 1835 82
= 294 5
imp 1837 82
all 1838
imp 1839 82
imp 1836 1840
imp 1832 1841
= 261 17
imp 1843 82
all 1844
imp 1845 82
= 261 18
imp 1847 82
all 1848
imp 1849 82
imp 1850 1747
imp 1846 1851
all 1852
spec 235 17 356
spec 1853 1 1854
spec 1842 5 1855
mp 231 1856 356
spec 484 1 485
subst 1840 8 13 1858 356
mp 1828 1857 1859
intro 1860
intro 1861
gen 1862
gen 1863
gen 1864
mp 241 1823 1865
intro 1866
+ 105 17
= 294 1868
imp 1869 82
all 1870
= 261 105
imp 1872 82
all 1873
imp 1874 82
+ 361 1
= 1876 120
imp 1877 82
all 1878
imp 1879 82
= 17 0
= 1 105
refl 17
law 1883
subst 1882 17 0 356 1884
spec 85 120 356
subst 1762 0 17 1885 1886
intro 1887
= 106 0
imp 1889 82
all 1890
imp 1891 82
spec 217 17 356
+ 105 120
+ 1894 1
+ 0 120
= 1895 1896
imp 1897 82
all 1898
imp 1899 82
+ 1748 1
+ 0 5
= 1901 1902
imp 1903 82
all 1904
imp 1905 82
= 121 0
imp 1907 82
all 1908
imp 1909 82
imp 1906 1910
+ 258 5
+ 1912 1
= 1913 18
imp 1914 82
all 1915
imp 1916 82
= 1082 17
imp 1918 82
all 1919
imp 1920 82
imp 1917 1921
all 1922
spec 147 17 356
spec 1923 0 1924
spec 1911 105 1925
= 1876 1896
imp 1927 82
all 1928
imp 1929 82
= 1895 361
imp 1931 82
all 1932
imp 1933 82
+ 120 258
+ 1935 1
= 1936 384
imp 1937 82
all 1938
imp 1939 82
+ 384 1
= 1941 5
imp 1942 82
all 1943
imp 1944 82
= 1936 5
imp 1946 82
all 1947
imp 1948 82
imp 1945 1949
imp 1940 1950
+ 0 105
+ 258 385
+ 1953 1
= 1954 17
imp 1955 82
all 1956
imp 1957 82
= 1954 5
imp 1959 82
all 1960
imp 1961 82
imp 101 1962
imp 1958 1963
all 1964
+ 17 105
spec 118 1966 356
spec 1965 1868 1967
spec 1951 1952 1968
= 1966 1868
= 1894 1
imp 1971 1949
spec 103 1966 356
spec 1972 1868 1973
= 1 361
spec 943 17 944
refl 1868
law 1977
subst 1975 1868 1966 1976 1978
mp 1970 1974 1979
mp 1934 1969 1980
= 121 1896
imp 1982 82
all 1983
imp 1984 82
= 1941 258
imp 1986 82
all 1987
imp 1988 82
= 1082 5
imp 1990 82
all 1991
imp 1992 82
imp 1993 1945
imp 1989 1994
+ 385 258
+ 1996 1
= 1997 17
imp 1998 82
all 1999
imp 2000 82
= 1997 5
imp 2002 82
all 2003
imp 2004 82
imp 101 2005
imp 2001 2006
all 2007
spec 118 1868 356
spec 2008 105 2009
spec 1995 1952 2010
mp 1880 2011 356
= 105 1952
= 120 1
imp 2014 1993
spec 103 105 356
spec 2015 1952 2016
= 1 1896
spec 3 105 356
refl 1952
law 2020
subst 2018 1952 105 2019 2021
mp 2013 2017 2022
mp 1985 2012 2023
mp 1930 1981 2024
mp 1900 1926 2025
mp 1892 1893 2026
mp 1881 1888 2027
intro 2028
+ 259 1
= 2030 120
imp 2031 82
all 2032
imp 2033 82
= 1876 259
imp 2035 82
all 2036
imp 2037 82
= 1941 919
imp 2039 82
all 2040
imp 2041 82
+ 919 1
= 2043 5
imp 2044 82
all 2045
imp 2046 82
imp 2047 1945
imp 2042 2048
spec 2008 294 2009
spec 2049 105 2050
= 1868 294
= 361 1
imp 2053 1945
spec 103 1868 356
spec 2054 294 2055
= 1 259
refl 294
law 2058
subst 2057 294 1868 356 2059
mp 2052 2056 2060
mp 2038 2051 2061
+ 463 1
= 2063 120
imp 2064 82
all 2065
imp 2066 82
= 2030 463
imp 2068 82
all 2069
imp 2070 82
* 385 105
= 2043 2072
imp 2073 82
all 2074
imp 2075 82
+ 2072 1
= 2077 5
imp 2078 82
all 2079
imp 2080 82
imp 2081 2047
imp 2076 2082
+ 922 1
= 2084 17
imp 2085 82
all 2086
imp 2087 82
= 2084 5
imp 2089 82
all 2090
imp 2091 82
imp 101 2092
imp 2088 2093
all 2094
spec 118 294 356
spec 2095 292 2096
spec 2083 105 2097
= 1082 258
imp 2099 82
all 2100
imp 2101 82
= 1351 385
imp 2103 82
all 2104
imp 2105 82
= 2043 386
imp 2107 82
all 2108
imp 2109 82
imp 101 2110
imp 2106 2111
= 1598 416
imp 2113 82
all 2114
imp 2115 82
+ 1124 1
= 2117 417
imp 2118 82
all 2119
imp 2120 82
imp 101 2121
imp 2116 2122
all 2123
= 1653 105
imp 2125 82
all 2126
imp 2127 82
+ 1307 1
= 2129 128
imp 2130 82
all 2131
imp 2132 82
imp 101 2133
imp 2128 2134
all 2135
all 2136
spec 137 120 356
spec 2137 120 2138
spec 2124 1 2139
spec 2112 5 2140
spec 90 120 356
mp 2102 2141 2142
imp 114 82
= 8 105
imp 2145 82
all 2146
imp 2147 82
imp 2144 2148
spec 179 5 356
spec 2149 1 2150
mp 173 2151 356
mp 177 2143 2152
mp 2071 2098 2153
= 292 105
= 463 1
imp 2156 2081
spec 103 292 356
spec 2157 105 2158
mp 2155 2159 356
mp 2067 2154 2160
mp 2034 2062 2161
mp 1880 2029 2162
mp 1875 356 2163
intro 2164
= 388 120
imp 2166 82
all 2167
imp 2168 82
spec 2167 1 356
= 589 361
+ 1 386
= 2172 942
= 386 120
imp 2173 2174
+ 1 1124
= 2176 13
= 1124 5
imp 2177 2178
all 2179
spec 46 261 356
spec 2180 105 2181
spec 2175 120 2182
= 756 1
+ 463 261
+ 2072 386
= 2186 1
* 258 25
* 385 139
= 2189 1
= 2189 388
refl 2188
law 2192
subst 2191 25 5 356 2193
subst 2190 259 361 356 2194
= 1 2189
* 385 106
+ 2072 388
= 2197 2198
* 416 8
+ 417 419
= 2200 2201
all 2202
spec 67 258 356
spec 2203 17 2204
spec 2199 1 2205
subst 2196 2188 2185 2206 2193
subst 2187 2188 361 2195 2207
= 756 2172
= 1 2072
refl 463
law 2211
subst 2210 463 120 356 2212
refl 589
law 2214
subst 2209 120 463 2213 2215
subst 2184 2185 361 2208 2216
mp 2171 2183 2217
mp 1872 2170 2218
intro 2219
mp 2169 356 2220
intro 2221
gen 2222
mp 100 356 2223
intro 2224
dne 2225
mp 1875 356 2226
intro 2227
mp 173 2165 2228
intro 2229
dne 2230
mp 1875 356 2231
intro 2232
gen 2233
mp 1871 356 2234
intro 2235
dne 2236
mp 1832 356 2237
intro 2238
gen 2239
mp 222 356 2240
intro 2241
dne 2242
intro 2243
intro 2244
gen 2245
gen 2246
gen 2247
mp 236 1867 2248
intro 2249
spec 192 1 356
spec 191 0 2251
mp 216 2252 356
spec 95 1 356
mp 95 2253 2254
intro 2255
gen 2256
mp 218 2250 2257
intro 2258
spec 343 1 356
mp 197 2260 356
mp 201 2261 356
intro 2262
intro 2263
gen 2264
intro 2265
gen 2266
gen 2267
mp 212 2259 2268
intro 2269
= 150 17
imp 2271 82
all 2272
imp 2273 82
spec 162 5 356
s 105
+ 2276 1
= 2277 17
imp 2278 82
all 2279
imp 2280 82
= 2277 5
imp 2282 82
all 2283
imp 2284 82
imp 101 2285
imp 2281 2286
s 120
+ 2288 1
= 2289 17
imp 2290 82
all 2291
imp 2292 82
= 2289 5
imp 2294 82
all 2295
imp 2296 82
imp 101 2297
imp 2293 2298
all 2299
spec 118 6 356
spec 2300 1 2301
spec 2287 5 2302
imp 827 82
imp 2304 2285
imp 114 2305
spec 188 5 356
spec 2306 1 2307
mp 101 2308 356
mp 181 2309 356
mp 185 2303 2310
mp 177 2311 356
mp 2274 2275 2312
intro 2313
dne 2314
intro 2315
intro 2316
gen 2317
gen 2318
mp 193 2270 2319
intro 2320
spec 171 1 356
mp 165 2322 356
= 2289 105
imp 2324 82
all 2325
imp 2326 82
spec 2325 1 356
+ 2288 5
= 2329 1
= 1 1288
refl 139
law 2332
subst 2331 139 17 356 2333
subst 1882 17 139 2334 1884
= 2329 121
= 1 17
refl 5
law 2338
subst 2337 5 166 356 2339
+ 202 1397
+ 105 166
+ 120 6
= 1 2343
= 2343 1
+ 202 1
+ 105 2346
+ 202 5
+ 120 2348
= 2349 1
+ 202 106
+ 202 1748
= 2352 2346
spec 943 1 944
refl 2351
law 2355
subst 2353 106 1397 2354 2356
+ 120 2346
+ 202 121
= 2358 2359
+ 258 8
+ 5 1082
= 2361 2362
all 2363
spec 34 105 356
spec 2364 202 2365
spec 2360 1 2366
subst 2350 2351 2341 2357 2367
= 2343 121
= 6 1
+ 1 202
spec 15 1 356
spec 14 202 2372
+ 5 202
= 1 2374
= 2374 1
+ 1 0
s 2377
s 850
= 2379 166
add0 1
law 2381
refl 2378
law 2383
subst 2380 2377 1 2382 2384
addS 1 0
law 2386
subst 2376 2378 166 2385 2387
refl 2371
law 2389
subst 2375 2371 166 2388 2390
subst 2370 2371 2346 2373 2391
refl 2342
law 2393
subst 2369 166 2346 2392 2394
subst 2345 2347 2341 2368 2395
subst 2344 2342 2341 2396 2394
+ 202 105
+ 2398 1
+ 202 120
+ 2400 5
= 2401 1
+ 2400 1
= 2403 2359
+ 2348 1
+ 202 8
= 2405 2406
all 2407
spec 23 202 356
spec 2408 105 2409
spec 2404 1 2410
subst 2402 2351 2341 2357 2411
= 2329 13
= 2288 1
+ 105 202
spec 943 202 944
+ 120 202
= 1 2417
= 2417 1
+ 105 0
s 2420
+ 120 0
s 2422
= 2423 166
add0 105
law 2425
refl 2421
law 2427
subst 2424 2420 105 2426 2428
addS 105 0
law 2430
subst 2419 2421 2276 2429 2431
refl 2415
law 2433
subst 2418 2415 2276 2432 2434
subst 2414 2415 2398 2416 2435
refl 2277
law 2437
subst 2413 2276 2398 2436 2438
subst 2330 2399 2341 2412 2439
subst 2330 2341 2342 2397 2440
subst 2336 166 5 2340 2441
subst 2330 139 17 2335 2442
mp 2278 2328 2443
intro 2444
mp 2327 356 2445
intro 2446
gen 2447
mp 169 2323 2448
intro 2449
dne 2450
mp 2281 356 2451
intro 2452
= 105 1
= 105 106
= 1 5
refl 1
law 2457
subst 2456 1 0 356 2458
= 1 2420
+ 17 0
add0 17
law 2462
refl 2461
law 2464
subst 2460 2461 17 2463 2465
subst 2455 0 1 2459 2466
subst 2454 25 5 356 2467
mp 37 356 2468
intro 2469
dne 2470
mp 2281 356 2471
intro 2472
mp 165 2453 2473
intro 2474
dne 2475
mp 2281 356 2476
intro 2477
gen 2478
mp 100 356 2479
intro 2480
dne 2481
intro 2482
intro 2483
gen 2484
gen 2485
mp 189 2321 2486
intro 2487
imp 185 82
= 8 149
imp 2490 82
all 2491
imp 2492 82
imp 2489 2493
all 2494
imp 179 2495
all 2496
imp 95 82
imp 2498 216
all 2499
ind 179
mp 95 356 2254
intro 2502
dne 2503
intro 2504
gen 2505
mp 2500 2501 2506
= 25 2276
imp 2508 82
all 2509
imp 2510 82
= 8 2288
imp 2512 82
all 2513
imp 2514 82
spec 156 1 356
spec 155 17 2516
= 121 5
imp 2518 82
all 2519
imp 2520 82
imp 2521 82
= 8 120
imp 2523 82
all 2524
imp 2525 82
imp 2522 2526
spec 2527 1 356
= 2289 6
imp 2529 82
all 2530
imp 2531 82
imp 2521 2532
spec 156 17 356
spec 2533 1 2534
mp 114 2535 356
subst 2297 166 5 2340 2536
mp 2281 356 2537
intro 2538
mp 2144 2528 2539
mp 2148 2517 2540
subst 2515 166 5 2340 2541
mp 2511 356 2542
intro 2543
gen 2544
mp 169 2323 2545
intro 2546
dne 2547
mp 2493 356 2548
intro 2549
= 8 2276
imp 2551 82
all 2552
imp 2553 82
spec 95 6 356
subst 2554 0 1 2459 2555
mp 2493 356 2556
intro 2557
mp 165 2550 2558
intro 2559
dne 2560
intro 2561
gen 2562
intro 2563
gen 2564
mp 2497 2507 2565
mp 180 2488 2566
intro 2567
= 166 0
imp 2569 82
= 6 166
imp 2571 82
all 2572
imp 2573 82
imp 2570 2574
imp 171 2575
all 2576
= 0 0
imp 2578 82
= 0 166
imp 2580 82
all 2581
imp 2582 82
imp 2579 2583
ind 171
refl 0
law 2586
mp 2578 356 2587
intro 2588
dne 2589
intro 2590
mp 2584 2585 2591
= 166 166
spec 2572 1 356
refl 166
law 2595
mp 2593 2594 2596
intro 2597
intro 2598
intro 2599
gen 2600
mp 2577 2592 2601
mp 172 2568 2602
intro 2603
nz 1
law 2605
+ 5 166
= 2607 850
+ 1 6
= 2609 2377
= 6 0
imp 2610 2611
+ 1 149
= 2613 13
= 149 5
imp 2614 2615
all 2616
spec 46 166 356
spec 2617 0 2618
spec 2612 5 2619
+ 17 6
= 2621 1
+ 149 5
= 2623 1
= 1 2461
refl 850
law 2626
subst 2625 850 5 852 2627
subst 2624 5 850 2628 356
+ 202 13
= 1 2623
+ 202 17
+ 2632 5
= 2633 1
+ 202 18
= 2635 2346
refl 2406
law 2637
subst 2636 8 13 1858 2638
+ 2632 1
+ 202 25
= 2640 2641
spec 2408 5 2409
spec 2642 1 2643
subst 2634 2406 2630 2639 2644
= 2623 13
= 149 1
spec 484 202 485
+ 17 202
= 1 2649
= 2649 1
s 2461
= 2652 166
refl 2379
law 2654
subst 2653 850 5 852 2655
addS 5 0
law 2657
subst 2651 2379 6 2656 2658
refl 2374
law 2660
subst 2650 2374 6 2659 2661
subst 2647 2374 2348 2648 2662
refl 7
law 2664
subst 2646 6 2348 2663 2665
subst 2624 2405 2630 2645 2666
subst 2631 7 2630 2667 2665
+ 5 2346
+ 17 2348
= 2670 1
+ 17 2346
= 2672 2641
+ 105 8
+ 5 106
= 2674 2675
all 2676
spec 34 5 356
spec 2677 202 2678
spec 2673 1 2679
subst 2671 2406 2630 2639 2680
= 2621 25
refl 2607
law 2683
subst 2682 166 2346 2392 2684
subst 2622 2669 2630 2681 2685
subst 2622 2630 7 2668 2686
subst 2622 7 850 2629 2687
mp 2608 2620 2688
mp 2569 2606 2689
mp 82 356 2690
intro 2691
gen 2692
mp 160 356 2693
intro 2694
dne 2695
intro 2696
gen 2697
mp 163 2604 2698
intro 2699
= 2277 149
imp 2701 82
all 2702
imp 2703 82
spec 2702 1 356
+ 2276 5
= 2706 166
= 1 139
refl 25
law 2709
subst 2708 25 5 356 2710
subst 2337 5 25 2711 2339
= 2706 1
+ 202 42
s 25
s 139
= 1 2716
= 2716 1
+ 42 202
+ 1362 202
= 2720 1
+ 1 2632
= 2669 2406
spec 34 1 356
spec 33 202 2724
spec 2723 17 2725
+ 1 2649
+ 5 2415
= 2728 8
spec 1398 202 1399
refl 2727
law 2731
subst 2729 2649 2632 2730 2732
+ 1362 1
= 2734 2675
spec 23 1 356
spec 22 17 2736
spec 2735 202 2737
subst 2721 2727 2722 2733 2738
subst 2721 2722 2714 2726 2739
s 42
= 1 2720
+ 42 0
s 2743
+ 1362 0
s 2745
= 2746 166
add0 42
law 2748
refl 2744
law 2750
subst 2747 2743 42 2749 2751
addS 42 0
law 2753
subst 2721 2744 2741 2752 2754
refl 2719
law 2756
subst 2742 2719 2741 2755 2757
= 2716 166
refl 2715
law 2760
subst 2759 25 42 1400 2761
subst 2718 2741 2719 2758 2762
subst 2718 2719 2714 2740 2763
subst 2717 2715 2714 2764 2761
+ 2398 5
= 2766 1
+ 202 139
= 2768 2346
refl 2641
law 2770
subst 2769 25 42 1400 2771
= 2399 2351
spec 2408 17 2409
spec 2773 1 2774
subst 2767 2641 2714 2772 2775
= 2706 13
= 2276 1
= 1 2415
= 2415 1
= 2421 166
refl 2652
law 2782
subst 2781 2461 17 2463 2783
addS 17 0
law 2785
subst 2780 2652 149 2784 2786
refl 2649
law 2788
subst 2779 2649 149 2787 2789
subst 2778 2649 2632 2730 2790
refl 150
law 2792
subst 2777 149 2632 2791 2793
subst 2713 2640 2714 2776 2794
subst 2713 2714 2715 2765 2795
subst 2707 25 5 2712 2796
mp 151 2705 2797
intro 2798
mp 2704 356 2799
intro 2800
gen 2801
mp 100 356 2802
intro 2803
dne 2804
intro 2805
gen 2806
gen 2807
mp 157 2700 2808
intro 2809
spec 123 1 356
+ 106 5
= 2812 18
= 1901 106
= 1748 105
imp 2814 2815
+ 258 17
+ 2817 1
= 2818 8
= 2817 5
imp 2819 2820
all 2821
spec 40 106 356
spec 2822 17 2823
spec 2816 5 2824
+ 1748 17
= 2826 1
+ 1 1362
+ 1288 5
= 1 2829
= 2829 1
+ 446 5
= 2832 1
+ 5 1397
spec 2677 1 2678
spec 32 105 2835
+ 17 1748
= 2837 25
refl 2675
law 2839
subst 2838 106 1397 2354 2840
+ 446 1
+ 17 121
= 2842 2843
= 140 2674
all 2845
spec 23 5 356
spec 2846 105 2847
spec 2844 1 2848
subst 2833 2675 2834 2841 2849
subst 2833 2834 2828 2836 2850
= 2829 13
refl 140
law 2853
subst 2852 139 1362 1688 2854
subst 2831 2734 2828 2851 2855
subst 2830 140 2828 2856 2854
+ 1397 5
+ 5 120
+ 2859 17
= 2860 1
+ 1 139
+ 5 1288
= 2863 8
refl 2862
law 2865
subst 2864 139 1362 1688 2866
+ 2859 1
+ 5 121
= 2868 2869
spec 22 105 2736
spec 2870 5 2871
subst 2861 2862 2828 2867 2872
= 2826 42
refl 2812
law 2875
subst 2874 106 1397 2354 2876
subst 2827 2858 2828 2873 2877
subst 2827 2828 140 2857 2878
subst 2827 140 18 356 2879
mp 2813 2825 2880
mp 107 2811 2881
intro 2882
mp 125 356 2883
intro 2884
gen 2885
mp 143 356 2886
intro 2887
dne 2888
intro 2889
gen 2890
gen 2891
gen 2892
mp 148 2810 2893
intro 2894
* 258 105
+ 2896 1
= 2897 126
imp 2898 82
all 2899
imp 2900 82
* 385 120
+ 2902 1
= 2903 2896
imp 2904 82
all 2905
imp 2906 82
+ 949 294
+ 2896 2908
= 2909 126
spec 2905 2908 356
* 17 120
+ 2912 57
+ 2902 2913
= 2914 479
= 1 258
+ 385 17
= 1 2917
refl 1912
law 2919
subst 2918 1912 120 356 2920
refl 120
law 2922
subst 2916 120 1912 2921 2923
* 2917 5
+ 2912 2925
+ 2902 2926
* 2917 1
= 2927 2928
= 1 1748
refl 106
law 2931
subst 2930 106 17 356 2932
subst 1882 17 106 2933 1884
= 2927 1
* 1 258
* 105 258
+ 949 2937
+ 2936 2938
+ 57 2939
* 1912 106
* 2917 1748
= 1 2942
= 2942 1
+ 5 258
* 2945 1397
+ 17 385
* 2947 2859
= 2948 1
+ 57 949
+ 2936 2937
+ 2950 2951
+ 1097 2912
* 120 385
+ 1092 2954
+ 2953 2955
= 2956 1
+ 949 2951
+ 57 2958
+ 2912 2955
+ 1097 2960
+ 1097 1
= 2961 2962
+ 1092 1
+ 2912 2964
+ 2912 1
+ 1092 2966
= 2965 2967
+ 2937 8
+ 2937 1
+ 5 2970
= 2969 2971
all 2972
spec 34 949 356
spec 2973 2936 2974
spec 2968 2937 2975
refl 2959
law 2977
subst 2963 2958 2939 2976 2978
+ 2953 1
+ 1097 2966
= 2980 2981
+ 1099 5
+ 2983 1
+ 1099 8
= 2984 2985
all 2986
spec 23 57 356
spec 2987 949 2988
spec 2982 2951 2989
subst 2957 2959 2940 2979 2990
* 5 1397
* 258 1397
+ 2992 2993
* 17 2859
* 385 2859
+ 2995 2996
= 2997 1
+ 2950 2993
+ 2953 2996
= 3000 2980
= 2996 1
+ 261 2896
+ 386 2902
= 3004 1
+ 2936 2896
+ 1092 2902
= 3007 2964
= 388 962
spec 59 258 356
spec 3009 105 3010
refl 3006
law 3012
subst 3008 2896 2937 3011 3013
+ 1 2902
= 3004 3015
spec 3009 1 3010
refl 3003
law 3018
subst 3016 261 2936 3017 3019
subst 3005 3006 2951 3014 3020
* 385 8
+ 386 388
= 3022 3023
spec 2203 1 2204
spec 3024 105 3025
subst 3002 3003 2951 3021 3026
refl 2999
law 3028
subst 3001 2993 2951 3027 3029
+ 1 2996
= 2997 3031
= 2995 1
+ 52 949
+ 62 2912
+ 1 2912
= 3035 3036
= 63 829
spec 59 5 356
spec 3038 1 3039
refl 3034
law 3041
subst 3037 52 57 3040 3042
* 105 8
+ 128 219
= 3044 3045
all 3046
spec 67 5 356
spec 3047 1 3048
spec 65 105 3049
subst 3033 3034 2950 3043 3050
refl 2994
law 3052
subst 3032 2992 2950 3051 3053
subst 2998 2999 2952 3030 3054
* 2947 1
+ 63 388
= 3056 3057
* 139 1
+ 219 52
= 3059 3060
all 3061
spec 73 5 356
spec 3062 258 3063
spec 3058 1397 3064
subst 2949 2994 2952 3055 3065
subst 2949 2952 2940 2991 3066
* 2945 106
* 2947 1748
= 3069 3056
refl 3068
law 3071
subst 3070 106 1397 2354 3072
* 1 1748
= 2942 3074
spec 1469 5 1470
refl 2941
law 3077
subst 3075 1912 2945 3076 3078
subst 2944 3068 2946 3073 3079
subst 2944 2946 2940 3067 3080
subst 2943 2941 2940 3081 3078
+ 2936 949
+ 57 3083
+ 2937 3084
+ 1092 2912
+ 1097 3086
+ 2954 3087
= 3088 1
+ 2937 3083
+ 57 3090
+ 2954 3086
+ 1097 3092
= 3093 2962
= 3092 1
+ 2937 949
+ 2936 3096
+ 2954 2912
+ 1092 3098
= 3099 2964
+ 2954 1
+ 1 2954
= 3101 3102
spec 15 2937 356
spec 3103 949 3104
refl 3097
law 3106
subst 3100 3096 2938 3105 3107
+ 2954 2964
+ 1092 3101
= 3109 3110
* 258 416
+ 3112 8
+ 3112 1
+ 5 3114
= 3113 3115
all 3116
spec 34 2937 356
spec 3117 2936 3118
spec 3111 949 3119
subst 3095 3097 2939 3108 3120
refl 3091
law 3122
subst 3094 3090 2939 3121 3123
+ 2954 2962
+ 1097 3101
= 3125 3126
spec 3117 57 3118
spec 3127 3083 3128
subst 3089 3091 2940 3124 3129
* 1912 1
+ 949 3131
+ 2937 3132
+ 2954 2926
= 3134 3101
= 2926 1
+ 57 2936
+ 949 3137
+ 1097 1092
+ 2912 3139
= 3140 1
+ 949 2936
+ 57 3142
+ 2912 1092
+ 1097 3144
= 3145 2962
= 2966 3036
spec 15 949 356
spec 3147 2936 3148
refl 3143
law 3150
subst 3146 3142 3083 3149 3151
+ 2912 2962
= 3153 2981
spec 2973 57 2974
spec 3154 2936 3155
subst 3141 3143 3084 3152 3156
= 2926 2966
= 2925 1
* 2945 1
* 2947 5
= 3161 1
+ 52 261
+ 62 386
= 3164 1
+ 57 261
+ 1097 386
= 3167 2962
refl 3166
law 3169
subst 3168 261 2936 3017 3170
= 3164 2172
refl 3163
law 3173
subst 3172 52 57 3040 3174
subst 3165 3166 3137 3171 3175
spec 3058 1 3064
subst 3162 3163 3137 3176 3177
= 2925 57
refl 3131
law 3180
subst 3179 1912 2945 3076 3181
subst 3159 3160 3137 3178 3182
refl 3132
law 3184
subst 3158 3131 3137 3183 3185
subst 3136 3138 3084 3157 3186
refl 3133
law 3188
subst 3135 3132 3084 3187 3189
+ 1 2926
= 2927 3191
+ 2896 3132
refl 3193
law 3194
subst 3192 2896 2937 3011 3195
subst 2935 3133 3085 3190 3196
subst 2935 3085 2940 3130 3197
subst 2935 2940 2941 3082 3198
subst 2929 106 17 2934 3199
subst 2915 1912 120 2924 3200
mp 2910 2911 3201
intro 3202
mp 2907 356 3203
intro 3204
gen 3205
mp 109 356 3206
intro 3207
dne 3208
mp 2901 356 3209
intro 3210
gen 3211
mp 124 356 3212
intro 3213
dne 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
gen 3220
mp 138 2895 3221
intro 3222
= 121 17
imp 3224 82
all 3225
imp 3226 82
= 1082 105
imp 3228 82
all 3229
imp 3230 82
+ 120 8
= 3232 17
spec 3229 8 356
+ 258 18
= 3235 1
= 3235 13
= 1 120
= 1 2817
refl 1748
law 3240
subst 3239 1748 105 356 3241
refl 105
law 3243
subst 3238 105 1748 3242 3244
+ 1 2859
+ 2817 5
= 1 3247
= 3247 1
+ 17 258
+ 3250 5
= 3251 1
+ 5 942
spec 32 120 2835
+ 17 1912
= 3255 25
spec 1084 1 1085
refl 2869
law 3258
subst 3256 121 942 3257 3259
+ 3250 1
+ 17 1082
= 3261 3262
spec 2846 120 2847
spec 3263 1 3264
subst 3252 2869 3253 3260 3265
subst 3252 3253 3246 3254 3266
= 3247 13
spec 1084 5 1085
refl 1901
law 3270
subst 3268 1748 2859 3269 3271
subst 3249 2868 3246 3267 3272
subst 3248 1901 3246 3273 3271
+ 120 13
+ 258 1824
= 3276 1
+ 1 1748
+ 5 2817
= 3279 8
refl 3278
law 3281
subst 3280 1748 2859 3269 3282
spec 1354 1 1355
spec 2363 5 3284
subst 3277 3278 3246 3283 3285
= 3235 1082
refl 3232
law 3288
subst 3287 8 13 1858 3289
subst 3236 3275 3246 3286 3290
subst 3236 3246 1901 3274 3291
subst 3237 1748 105 3245 3292
subst 3236 106 17 2934 3293
mp 3233 3234 3294
intro 3295
mp 3231 356 3296
intro 3297
gen 3298
mp 109 356 3299
intro 3300
dne 3301
mp 3227 356 3302
intro 3303
gen 3304
mp 109 356 3305
intro 3306
dne 3307
intro 3308
intro 3309
gen 3310
gen 3311
gen 3312
mp 119 3223 3313
intro 3314
= 850 1
spec 99 0 356
= 2461 1
subst 3318 5 1 356 852
mp 3316 3317 3319
intro 3320
intro 3321
gen 3322
gen 3323
mp 104 3315 3324
intro 3325
spec 93 1 356
spec 3 1 356
mp 3 3327 3328
intro 3329
gen 3330
mp 96 3326 3331
intro 3332
= 2377 1
spec 88 0 356
mp 3334 3335 2382
intro 3336
gen 3337
mp 91 3333 3338
intro 3339
* 1 0
= 3341 0
spec 83 0 356
mul0 1
law 3344
mp 3342 3343 3345
intro 3346
gen 3347
mp 86 3340 3348
intro 3349
* 62 166
* 5 166
* 17 3352
= 3351 3353
imp 77 3354
all 3355
* 52 0
* 5 3341
= 3357 3358
ind 77
* 62 0
= 3361 1
= 0 1
* 5 0
= 822 63
= 1 3364
refl 3341
law 3367
subst 3366 3341 0 3345 3368
refl 3364
law 3370
subst 3365 0 3341 3369 3371
= 1 822
mul0 5
law 3374
subst 3373 3364 0 3375 3371
subst 3363 3364 3358 3372 3376
mul0 52
law 3378
subst 3362 0 3358 3377 3379
mp 3359 3360 3380
* 904 6
= 3382 1
+ 75 62
* 904 5
+ 3385 904
= 3386 1
+ 76 62
* 105 62
+ 3389 904
= 3390 1
+ 52 5
* 17 3392
+ 62 17
* 105 3394
= 3395 219
* 17 6
= 1 3397
mulS 5 1
law 3399
refl 3352
law 3401
subst 3398 3352 3392 3400 3402
refl 3393
law 3404
subst 3396 3392 3352 3403 3405
= 1 3395
+ 62 1
* 105 3408
+ 3389 219
= 3409 3410
* 120 8
+ 292 294
= 3412 3413
all 3414
spec 67 17 356
spec 3415 52 3416
spec 3411 5 3417
subst 3407 3393 3388 3418 3405
subst 3391 3393 3353 3406 3419
+ 1 904
= 3386 3421
refl 3384
law 3423
subst 3422 75 76 356 3424
subst 3387 3388 3353 3420 3425
mulS 62 1
law 3427
subst 3383 3384 3353 3426 3428
intro 3429
gen 3430
mp 3356 3381 3431
gen 3432
gen 3433
mp 80 3350 3434
intro 3435
* 1868 5
= 3437 1
* 1 18
* 5 1868
= 3440 1
+ 829 57
+ 949 1097
= 3443 1
+ 63 57
+ 128 1097
+ 128 1
= 3446 3447
spec 59 1 356
spec 58 5 3449
refl 3445
law 3451
subst 3448 57 52 3450 3452
+ 1 1097
= 3443 3454
spec 58 17 3449
refl 3442
law 3457
subst 3455 829 63 3456 3458
subst 3444 3445 70 3453 3459
* 5 106
+ 949 52
= 3461 3462
spec 67 1 356
spec 66 17 3464
spec 3463 5 3465
subst 3441 3442 70 3460 3466
* 1868 1
* 1 1868
= 3468 3469
spec 59 18 356
spec 3470 1 3471
subst 3438 3439 70 3467 3472
gen 3473
gen 3474
gen 3475
mp 74 3436 3476
intro 3477
* 17 2607
* 17 166
+ 62 3480
= 3479 3481
imp 65 3482
all 3483
* 5 2377
+ 52 3364
= 3485 3486
ind 65
* 17 850
= 3489 1
= 62 1
+ 52 0
+ 62 0
= 3493 3408
refl 3492
law 3495
subst 3494 0 3364 3376 3496
= 1 3493
add0 52
law 3499
subst 3498 3492 52 3500 3496
subst 3491 3492 3486 3497 3501
= 3489 63
refl 3485
law 3504
subst 3503 2377 1 2382 3505
subst 3490 52 3486 3502 3506
mp 3487 3488 3507
* 105 2621
= 3509 1
* 17 9
s 18
* 105 3512
= 3513 1
+ 61 17
* 105 18
+ 3516 105
= 3517 1
+ 64 17
+ 904 128
+ 3520 105
= 3521 1
+ 63 17
+ 62 3523
+ 128 105
+ 904 3525
+ 904 1
= 3526 3527
* 105 6
= 1 3529
mulS 17 1
law 3531
refl 3480
law 3533
subst 3530 3480 3523 3532 3534
refl 3524
law 3536
subst 3528 3523 3480 3535 3537
+ 3520 1
+ 904 3447
= 3539 3540
* 120 105
+ 3542 5
+ 3543 1
+ 3542 8
= 3544 3545
all 3546
spec 23 62 356
spec 3547 63 3548
spec 3541 17 3549
subst 3522 3524 3481 3538 3550
= 3517 1397
refl 3515
law 3553
subst 3552 61 64 356 3554
subst 3518 3519 3481 3551 3555
mulS 17 8
law 3557
subst 3514 3515 3481 3556 3558
= 3509 219
addS 5 1
law 3561
refl 3479
law 3563
subst 3560 2607 9 3562 3564
subst 3510 3511 3481 3559 3565
intro 3566
gen 3567
mp 3484 3508 3568
gen 3569
gen 3570
mp 68 3478 3571
intro 3572
* 166 5
= 3352 3574
imp 58 3575
all 3576
= 3341 48
ind 58
= 3364 1
* 0 5
= 1 3581
spec 49 1 356
refl 48
law 3584
subst 3582 48 0 3583 3585
subst 3580 0 48 3586 3345
mp 3578 3579 3587
= 3397 1
= 3394 1
+ 57 5
* 6 17
= 1 3592
spec 55 1 356
spec 54 5 3594
refl 3574
law 3596
subst 3593 3574 3591 3595 3597
= 3394 42
refl 3392
law 3600
subst 3599 52 57 356 3601
subst 3590 3591 3574 3598 3602
subst 3589 3392 3574 3603 3400
intro 3604
gen 3605
mp 3577 3588 3606
gen 3607
mp 60 3573 3608
intro 3609
* 6 166
+ 3352 166
= 3611 3612
imp 54 3613
all 3614
* 166 0
+ 3341 0
= 3616 3617
ind 54
* 6 0
= 3620 1
+ 3364 0
= 1 3622
add0 3341
law 3624
refl 3617
law 3626
subst 3623 3617 3341 3625 3627
subst 3363 3341 3617 3628 3369
mul0 166
law 3630
subst 3621 0 3617 3629 3631
mp 3618 3619 3632
* 149 6
= 3634 1
+ 51 6
* 149 5
+ 3637 149
= 3638 1
+ 53 6
+ 62 5
+ 3641 149
= 3642 1
+ 53 5
s 3644
+ 3641 17
s 3646
= 3647 1
+ 3392 1
s 3649
+ 3394 5
s 3651
= 3652 1
+ 3392 166
+ 3394 6
= 3655 2609
refl 3654
law 3657
subst 3656 3392 3352 3403 3658
= 1 3655
addS 3392 1
law 3661
subst 3660 3654 3650 3662 3658
subst 3653 3654 3612 3659 3663
= 3647 166
+ 3641 1
+ 3408 5
= 3666 3667
+ 904 5
+ 3669 1
+ 3527 5
= 3670 3671
all 3672
spec 29 52 356
spec 3673 1 3674
spec 3668 5 3675
refl 3645
law 3677
subst 3665 3644 3649 3676 3678
subst 3648 3650 3612 3664 3679
addS 53 5
law 3681
subst 3643 3645 3612 3680 3682
= 3638 2613
refl 3636
law 3685
subst 3684 51 53 356 3686
subst 3639 3640 3612 3683 3687
mulS 6 1
law 3689
subst 3635 3636 3612 3688 3690
intro 3691
gen 3692
mp 3615 3633 3693
gen 3694
mp 56 3610 3695
intro 3696
* 0 166
= 3698 0
imp 49 3699
all 3700
* 0 0
= 3702 0
ind 49
mul0 0
law 3705
mp 3703 3704 3706
* 0 6
= 3708 1
+ 48 0
+ 3581 0
= 3711 1
add0 48
law 3713
subst 3712 48 0 356 3714
mulS 0 1
law 3716
subst 3709 3710 0 3715 3717
intro 3718
gen 3719
mp 3701 3707 3720
mp 50 3697 3721
intro 3722
= 106 25
= 105 17
imp 3724 3725
= 121 8
= 120 5
imp 3727 3728
all 3729
spec 40 17 356
spec 3730 5 3731
spec 3726 1 3732
= 139 1
= 1362 1
spec 14 5 2372
subst 3735 13 8 3736 356
subst 3734 42 8 3737 1400
mp 36 3733 3738
intro 3739
gen 3740
gen 3741
gen 3742
mp 47 3723 3743
intro 3744
+ 17 166
= 3746 2607
imp 3747 37
imp 38 3748
all 3749
= 850 2377
imp 3751 97
ind 38
subst 3318 2377 1 2382 356
subst 827 850 1 3754 2628
intro 3755
mp 3752 3753 3756
= 2715 9
inj 25 8
law 3759
+ 105 6
= 3761 1
subst 3762 2607 9 3562 356
= 1 3761
addS 17 1
law 3765
refl 3746
law 3767
subst 3764 3746 2715 3766 3768
subst 2718 3746 9 3763 3769
mp 3758 3760 3770
mp 36 356 3771
intro 3772
intro 3773
gen 3774
mp 3750 3757 3775
gen 3776
gen 3777
mp 41 3745 3778
intro 3779
+ 105 18
= 3781 1
+ 1868 5
= 3783 1
+ 1824 1
+ 1966 1
+ 17 106
= 3786 3787
spec 2846 17 2847
spec 3788 1 3789
= 3783 13
spec 1398 5 1399
refl 19
law 3793
subst 3791 18 1824 3792 3794
subst 3784 3785 31 3790 3795
= 1 3783
+ 1868 1
+ 105 25
= 3798 3799
= 1901 3232
all 3801
spec 23 17 356
spec 3802 5 3803
spec 3800 1 3804
subst 3797 19 20 3805 3794
subst 3782 19 31 3796 3806
gen 3807
gen 3808
gen 3809
mp 35 3780 3810
intro 3811
+ 17 13
+ 139 17
= 1 3814
spec 3802 1 3803
spec 2845 5 3816
refl 26
law 3818
subst 3815 26 3813 3817 3819
= 3781 106
refl 20
law 3822
subst 3821 8 13 1858 3823
subst 3782 3813 26 3820 3824
subst 3784 20 26 3825 3805
gen 3826
gen 3827
gen 3828
mp 30 3812 3829
intro 3830
+ 18 166
+ 17 2607
= 3832 3833
imp 21 3834
all 3835
+ 8 0
+ 5 2377
= 3837 3838
ind 21
+ 18 0
= 3841 1
= 18 25
= 1 850
refl 2377
law 3845
subst 3844 2377 1 2382 3846
refl 8
law 3848
subst 3843 1 2377 3847 3849
add0 8
law 3851
subst 3842 8 3838 3850 3852
mp 3839 3840 3853
+ 1868 6
= 3855 1
s 19
s 3783
= 3858 1
s 20
s 3781
= 3861 1
+ 17 9
+ 105 3512
= 3864 106
= 1 2621
subst 3866 2607 9 3562 2684
refl 3863
law 3868
subst 3865 9 2607 3867 3869
= 1 3864
addS 17 8
law 3872
subst 3871 3863 3860 3873 3869
subst 3862 3863 3833 3870 3874
= 3858 166
refl 3857
law 3877
subst 3876 19 20 356 3878
subst 3859 3860 3833 3875 3879
addS 18 1
law 3881
subst 3856 3857 3833 3880 3882
intro 3883
gen 3884
mp 3836 3854 3885
gen 3886
gen 3887
mp 24 3831 3888
intro 3889
+ 166 5
= 2607 3891
imp 14 3892
all 3893
= 2377 2
ind 14
= 1 1902
refl 2
law 3898
subst 3897 2 1 3328 3899
subst 3316 1 2 3900 2382
mp 3895 3896 3901
= 3512 1
s 13
+ 6 17
= 1 3905
spec 11 1 356
spec 10 5 3907
refl 3891
law 3909
subst 3906 3891 3904 3908 3910
= 3512 166
refl 9
law 3913
subst 3912 8 13 356 3914
subst 3903 3904 3891 3911 3915
subst 2622 9 3891 3916 3562
intro 3917
gen 3918
mp 3894 3902 3919
gen 3920
mp 16 3890 3921
intro 3922
+ 6 166
s 2607
= 3924 3925
imp 10 3926
all 3927
+ 166 0
= 3929 2378
ind 10
+ 6 0
= 3932 1
subst 2571 1 2377 3847 2596
add0 166
law 3935
subst 3933 166 2378 3934 3936
mp 3930 3931 3937
+ 149 6
= 3939 1
s 7
s 2623
= 3942 1
s 9
s 3512
= 3945 166
refl 3944
law 3947
subst 3946 9 2607 3867 3948
= 3942 166
refl 3941
law 3951
subst 3950 7 9 356 3952
subst 3943 3944 3925 3949 3953
addS 6 1
law 3955
subst 3940 3941 3925 3954 3956
intro 3957
gen 3958
mp 3928 3938 3959
gen 3960
mp 12 3923 3961
intro 3962
+ 0 166
= 3964 166
imp 3 3965
all 3966
+ 0 0
= 3968 0
ind 3
add0 0
law 3971
mp 3969 3970 3972
+ 0 6
= 3974 1
s 2
s 1902
= 3977 166
refl 3976
law 3979
subst 3978 2 1 356 3980
addS 0 1
law 3982
subst 3975 3976 166 3981 3983
intro 3984
gen 3985
mp 3967 3973 3986
mp 4 3963 3987"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n0 * n3) = n1) → False)) → False) → ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + n2)) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + n2)) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n0 * n3) = n1)) → (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + n2))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n2)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + n2))) → (n3 = (Nat.succ 0))))))))))) :=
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
