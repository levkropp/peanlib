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
  peanis_table% "v n1
v n0
* 0 1
v n4
v n3
v n2
* 4 5
+ 3 6
= 2 7
bot
imp 8 9
all 10
imp 11 9
= 2 4
imp 13 9
all 14
imp 15 9
z
s 17
= 1 18
imp 16 19
imp 12 20
all 21
= 2 3
imp 23 9
all 24
imp 25 9
imp 26 20
all 27
imp 22 28
imp 28 22
imp 30 9
imp 29 31
imp 32 9
all 33
all 34
all 35"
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
= 8 0
imp 194 82
all 195
imp 196 82
imp 197 164
all 198
* 105 1
= 200 17
imp 201 82
all 202
imp 203 82
= 200 18
imp 205 82
all 206
imp 207 82
= 200 5
imp 209 82
all 210
imp 211 82
imp 208 212
imp 204 213
all 214
all 215
all 216
imp 208 204
imp 212 218
all 219
all 220
all 221
+ 17 128
+ 0 200
= 223 224
imp 225 82
all 226
imp 227 82
imp 228 82
all 229
imp 230 82
= 63 5
imp 232 82
all 233
imp 234 82
imp 231 235
all 236
all 237
v n5
* 239 5
+ 120 240
* 239 1
+ 105 242
= 241 243
imp 244 82
all 245
imp 246 82
imp 247 82
all 248
imp 249 82
+ 105 240
+ 17 242
= 251 252
imp 253 82
all 254
imp 255 82
imp 256 82
all 257
imp 258 82
= 241 252
imp 260 82
all 261
imp 262 82
imp 263 82
all 264
imp 265 82
imp 259 266
imp 250 267
all 268
all 269
all 270
all 271
* 120 5
+ 105 273
* 120 1
+ 17 275
= 274 276
imp 277 82
all 278
imp 279 82
imp 280 82
all 281
imp 282 82
+ 17 273
+ 105 275
= 284 285
imp 286 82
all 287
imp 288 82
imp 289 82
all 290
imp 291 82
imp 283 292
all 293
all 294
all 295
= 275 105
imp 297 82
all 298
imp 299 82
imp 283 259
imp 300 301
all 302
all 303
all 304
all 305
imp 235 231
all 307
all 308
= 52 105
imp 310 82
all 311
imp 312 82
= 52 120
imp 314 82
all 315
imp 316 82
s 0
= 1 318
imp 317 319
imp 313 320
all 321
= 52 17
imp 323 82
all 324
imp 325 82
imp 326 320
all 327
imp 322 328
imp 283 329
all 330
all 331
all 332
imp 328 322
imp 334 82
imp 329 335
imp 336 82
imp 283 337
all 338
all 339
all 340
* 105 17
+ 120 342
+ 343 128
+ 120 200
= 344 345
imp 346 82
all 347
imp 348 82
imp 349 82
all 350
imp 351 82
* 120 105
+ 239 353
+ 354 273
= 355 276
imp 356 82
all 357
imp 358 82
imp 359 82
all 360
imp 361 82
= 52 354
imp 363 82
all 364
imp 365 82
imp 366 320
all 367
imp 368 328
imp 328 368
imp 370 82
imp 369 371
imp 372 82
imp 362 373
= 52 239
imp 375 82
all 376
imp 377 82
imp 378 319
imp 313 379
all 380
imp 326 379
all 382
imp 381 383
imp 383 381
imp 385 82
imp 384 386
imp 387 82
imp 259 388
all 389
+ 17 52
hyp
spec 340 5 392
spec 390 391 393
spec 374 17 394
+ 105 62
* 17 0
+ 396 397
+ 105 63
= 398 399
imp 400 82
all 401
imp 402 82
spec 350 0 392
* 5 0
+ 391 405
= 406 391
spec 401 1 392
= 398 1
+ 57 17
= 1 396
= 396 1
+ 17 57
+ 1 105
= 106 414
spec 15 17 392
spec 415 57 416
= 396 106
* 1 17
= 63 419
spec 59 5 392
spec 420 1 421
refl 391
law 423
subst 418 52 57 422 424
subst 412 413 410 417 425
subst 411 391 410 426 424
+ 410 0
add0 410
law 429
+ 410 405
* 5 17
+ 432 105
+ 433 397
+ 433 1
= 434 435
mul0 5
law 437
refl 431
law 439
subst 436 405 0 438 440
+ 1 397
= 398 442
refl 406
law 444
subst 443 391 410 426 445
subst 409 431 428 441 446
subst 409 428 410 430 447
subst 409 410 391 427 448
mp 407 408 449
intro 450
mp 403 404 451
intro 452
mp 352 395 453
gen 454
gen 455
gen 456
intro 457
imp 317 379
all 459
imp 460 383
imp 266 461
v n6
* 463 5
+ 105 464
* 463 1
+ 17 466
= 465 467
imp 468 82
all 469
imp 470 82
imp 471 82
all 472
imp 473 82
= 52 463
imp 475 82
all 476
imp 477 82
imp 478 319
imp 313 479
all 480
imp 326 479
all 482
imp 481 483
imp 474 484
all 485
spec 332 17 392
spec 486 5 487
spec 462 1 488
mp 283 489 392
mp 322 490 392
intro 491
mp 329 392 492
imp 259 384
spec 486 1 487
spec 494 5 495
+ 17 240
+ 120 242
= 497 498
imp 499 82
all 500
imp 501 82
imp 502 82
all 503
imp 504 82
imp 266 505
+ 17 464
+ 105 466
= 507 508
imp 509 82
all 510
imp 511 82
imp 512 82
all 513
imp 514 82
imp 474 515
all 516
spec 295 17 392
spec 517 5 518
spec 506 1 519
mp 283 520 392
mp 292 496 521
mp 328 522 392
intro 523
mp 334 493 524
intro 525
intro 526
gen 527
gen 528
gen 529
mp 341 458 530
intro 531
spec 459 1 392
+ 120 62
+ 0 63
= 534 535
imp 536 82
all 537
imp 538 82
imp 539 82
all 540
imp 541 82
spec 237 1 392
spec 236 17 543
= 396 535
imp 545 82
all 546
imp 547 82
imp 548 82
all 549
imp 550 82
= 534 399
imp 552 82
all 553
imp 554 82
imp 555 82
all 556
imp 557 82
+ 239 128
= 559 345
imp 560 82
all 561
imp 562 82
imp 563 82
all 564
imp 565 82
+ 120 128
+ 17 200
= 567 568
imp 569 82
all 570
imp 571 82
imp 572 82
all 573
imp 574 82
= 559 568
imp 576 82
all 577
imp 578 82
imp 579 82
all 580
imp 581 82
imp 575 582
imp 566 583
+ 463 273
= 585 285
imp 586 82
all 587
imp 588 82
imp 589 82
all 590
imp 591 82
= 585 276
imp 593 82
all 594
imp 595 82
imp 596 82
all 597
imp 598 82
imp 283 599
imp 592 600
all 601
spec 271 1 392
spec 270 17 603
spec 602 5 604
spec 584 0 605
+ 120 63
= 396 607
imp 608 82
all 609
imp 610 82
imp 611 82
all 612
imp 613 82
= 223 345
imp 615 82
all 616
imp 617 82
imp 618 82
all 619
imp 620 82
imp 575 621
spec 295 1 392
spec 294 5 623
spec 622 17 624
= 251 498
imp 626 82
all 627
imp 628 82
imp 629 82
all 630
imp 631 82
= 63 239
imp 633 82
all 634
imp 635 82
+ 120 464
= 637 467
imp 638 82
all 639
imp 640 82
imp 641 82
all 642
imp 643 82
imp 644 575
imp 636 645
= 200 463
imp 647 82
all 648
imp 649 82
v n7
* 651 5
+ 105 652
* 651 1
+ 17 654
= 653 655
imp 656 82
all 657
imp 658 82
imp 659 82
all 660
imp 661 82
imp 662 283
imp 650 663
all 664
spec 305 1 392
spec 304 105 666
spec 665 5 667
spec 646 17 668
mp 317 669 392
+ 239 464
= 671 467
imp 672 82
all 673
imp 674 82
imp 675 82
all 676
imp 677 82
+ 239 466
= 507 679
imp 680 82
all 681
imp 682 82
imp 683 82
all 684
imp 685 82
imp 678 686
+ 17 652
+ 105 654
= 688 689
imp 690 82
all 691
imp 692 82
imp 693 82
all 694
imp 695 82
imp 662 696
all 697
spec 295 105 392
spec 698 17 699
spec 687 5 700
mp 250 701 392
mp 632 670 702
mp 614 625 703
mp 558 606 704
spec 308 1 392
spec 307 5 706
mp 326 707 392
mp 551 705 708
mp 542 544 709
mp 313 533 710
mp 317 711 392
intro 712
intro 713
gen 714
intro 715
intro 716
gen 717
gen 718
gen 719
mp 333 532 720
intro 721
+ 0 275
= 274 723
imp 724 82
all 725
imp 726 82
imp 727 82
all 728
imp 729 82
* 105 0
+ 17 731
= 732 224
imp 733 82
all 734
imp 735 82
spec 728 0 392
+ 5 397
= 738 535
spec 734 1 392
= 732 1
= 17 1
= 128 1
+ 0 128
= 1 744
= 744 1
+ 0 419
spec 3 419 392
= 744 2
* 1 105
= 200 750
spec 59 17 392
spec 751 1 752
refl 535
law 754
subst 749 63 419 753 755
subst 746 747 419 748 756
subst 745 535 419 757 755
subst 743 419 535 758 753
= 1 128
refl 63
law 761
subst 760 63 5 392 762
subst 742 63 535 759 763
+ 5 0
add0 5
law 766
= 732 25
mul0 17
law 769
refl 738
law 771
subst 768 397 0 770 772
subst 741 765 5 767 773
subst 741 5 535 764 774
mp 739 740 775
intro 776
mp 736 737 777
intro 778
mp 730 392 779
intro 780
gen 781
mp 234 392 782
intro 783
dne 784
intro 785
gen 786
gen 787
mp 309 722 788
intro 789
= 637 508
imp 791 82
all 792
imp 793 82
imp 794 82
all 795
imp 796 82
+ 239 652
+ 120 654
= 798 799
imp 800 82
all 801
imp 802 82
imp 803 82
all 804
imp 805 82
v n8
* 807 5
+ 463 808
* 807 1
+ 239 810
= 809 811
imp 812 82
all 813
imp 814 82
imp 815 82
all 816
imp 817 82
* 651 342
+ 239 819
= 820 799
imp 821 82
all 822
imp 823 82
spec 816 62 392
* 463 62
+ 120 826
* 463 63
+ 105 828
= 827 829
spec 822 63 392
= 820 1
* 463 17
* 833 5
+ 120 834
* 651 105
* 836 17
+ 239 837
= 838 1
+ 239 833
= 840 1
= 637 1
* 833 1
+ 105 843
* 836 5
+ 120 845
= 846 1
* 17 463
* 1 848
+ 849 105
* 651 128
+ 120 851
= 1 852
= 852 1
+ 105 849
+ 1 120
= 121 856
spec 15 105 392
spec 857 849 858
= 852 121
= 851 1
* 463 419
* 5 105
* 651 863
= 864 1
* 1 833
* 5 836
= 867 52
* 1 651
= 654 869
spec 59 463 392
spec 870 17 871
refl 866
law 873
subst 868 833 848 872 874
* 1 463
* 876 17
* 5 651
* 878 1
* 5 654
= 879 880
spec 79 1 392
spec 78 463 882
spec 881 17 883
* 466 17
* 652 105
= 886 750
spec 870 1 871
refl 885
law 889
subst 887 466 876 888 890
= 1 886
* 652 1
* 651 52
= 893 894
* 808 1
* 807 52
= 896 897
all 898
spec 79 463 392
spec 899 1 900
spec 895 17 901
subst 892 885 862 902 890
subst 865 885 877 891 903
subst 865 877 866 884 904
subst 865 866 849 875 905
= 851 654
refl 828
law 908
subst 907 63 419 753 909
subst 861 862 849 906 910
refl 829
law 912
subst 860 828 849 911 913
subst 854 855 850 859 914
subst 853 829 850 915 913
= 846 121
= 845 1
* 848 1
* 105 651
* 920 5
= 921 1
* 17 876
* 105 878
= 924 1
* 419 463
* 863 1
* 5 200
= 927 928
spec 78 17 882
spec 929 463 930
* 63 463
* 128 651
= 933 869
refl 932
law 935
subst 934 63 419 753 936
= 1 933
* 128 1
* 105 52
= 939 940
* 273 1
* 120 52
= 942 943
all 944
spec 79 17 392
spec 945 1 946
spec 941 463 947
subst 938 932 923 948 936
subst 925 932 926 937 949
subst 925 926 849 931 950
* 17 466
* 105 652
= 953 200
refl 952
law 955
subst 954 466 876 888 956
* 920 1
* 105 654
= 958 959
spec 945 463 946
spec 960 1 961
subst 922 952 923 957 962
subst 922 923 849 951 963
= 845 57
refl 843
law 966
subst 965 833 848 872 967
subst 918 919 849 964 968
refl 844
law 970
subst 917 843 849 969 971
subst 847 855 850 859 972
subst 847 850 829 916 973
+ 120 57
= 637 975
= 1 836
refl 833
law 978
subst 977 833 239 392 979
refl 243
law 981
subst 976 239 833 980 982
subst 842 844 829 974 983
subst 841 243 829 984 392
+ 239 419
= 838 986
refl 835
law 988
subst 987 833 239 392 989
subst 839 241 829 985 990
* 5 848
+ 992 120
= 1 838
+ 120 992
+ 239 1
+ 1 239
= 996 997
spec 15 120 392
spec 998 992 999
= 838 996
= 837 1
* 848 5
* 920 17
= 1004 1
* 5 463
* 17 1006
* 17 651
* 105 1008
= 1009 1
* 432 463
* 17 105
* 1012 1
* 17 200
= 1013 1014
all 941
spec 79 5 392
spec 1016 17 1017
spec 1015 463 1018
* 62 463
* 342 651
= 1021 869
spec 751 5 752
refl 1020
law 1024
subst 1022 62 432 1023 1025
= 1 1021
* 342 1
* 105 63
= 1028 1029
spec 945 5 946
spec 1030 463 1031
subst 1027 1020 1007 1032 1025
subst 1010 1020 1011 1026 1033
subst 1010 1011 992 1019 1034
* 17 464
* 651 17
* 105 1037
= 1038 200
spec 870 5 871
refl 1036
law 1041
subst 1039 464 1006 1040 1042
spec 960 5 961
subst 1005 1036 1007 1043 1044
subst 1005 1007 992 1035 1045
= 837 419
refl 834
law 1048
subst 1047 833 848 872 1049
subst 1002 1003 992 1046 1050
subst 1001 834 992 1051 989
subst 839 995 993 1000 1052
subst 994 835 993 1053 989
= 820 996
= 819 1
* 463 432
* 651 1012
= 1058 1
* 5 833
* 17 836
= 1061 63
refl 1060
law 1063
subst 1062 833 848 872 1064
* 1006 17
* 1008 1
* 17 654
= 1067 1068
spec 1016 463 1017
spec 1069 17 1070
* 464 17
* 1037 105
= 1073 750
refl 1072
law 1075
subst 1074 464 1006 1040 1076
= 1 1073
* 1037 1
* 651 63
= 1079 1080
spec 899 5 900
spec 1081 17 1082
subst 1078 1072 1057 1083 1076
subst 1059 1072 1066 1077 1084
subst 1059 1066 1060 1071 1085
subst 1059 1060 992 1065 1086
= 819 654
refl 826
law 1089
subst 1088 62 432 1023 1090
subst 1056 1057 992 1087 1091
refl 827
law 1093
subst 1055 826 992 1092 1094
subst 832 995 993 1000 1095
subst 832 993 835 1054 1096
subst 832 835 829 991 1097
mp 830 831 1098
intro 1099
mp 824 825 1100
intro 1101
mp 818 392 1102
intro 1103
gen 1104
mp 246 392 1105
intro 1106
dne 1107
mp 806 392 1108
intro 1109
gen 1110
mp 249 392 1111
intro 1112
dne 1113
mp 797 392 1114
intro 1115
gen 1116
mp 299 392 1117
intro 1118
dne 1119
intro 1120
intro 1121
gen 1122
gen 1123
gen 1124
gen 1125
mp 306 790 1126
intro 1127
= 637 679
imp 1129 82
all 1130
imp 1131 82
imp 1132 82
all 1133
imp 1134 82
spec 1133 1 392
= 276 274
spec 627 5 392
* 239 17
+ 120 1139
= 1 1140
refl 274
law 1142
subst 1141 274 276 392 1143
mp 1137 1138 1144
intro 1145
mp 629 1136 1146
intro 1147
mp 1135 392 1148
intro 1149
gen 1150
mp 279 392 1151
intro 1152
dne 1153
mp 632 392 1154
intro 1155
gen 1156
mp 282 392 1157
intro 1158
dne 1159
intro 1160
gen 1161
gen 1162
gen 1163
mp 296 1128 1164
intro 1165
= 671 508
imp 1167 82
all 1168
imp 1169 82
imp 1170 82
all 1171
imp 1172 82
+ 463 652
= 1174 799
imp 1175 82
all 1176
imp 1177 82
imp 1178 82
all 1179
imp 1180 82
+ 651 808
= 1182 811
imp 1183 82
all 1184
imp 1185 82
imp 1186 82
all 1187
imp 1188 82
v n9
* 1190 5
+ 807 1191
* 1190 1
+ 463 1193
= 1192 1194
imp 1195 82
all 1196
imp 1197 82
imp 1198 82
all 1199
imp 1200 82
+ 120 17
* 807 1202
+ 651 1203
= 1204 811
imp 1205 82
all 1206
imp 1207 82
spec 1199 139 392
* 651 139
+ 463 1210
* 651 25
+ 120 1212
= 1211 1213
spec 1206 25 392
= 1204 1
+ 463 836
+ 1217 652
* 807 120
+ 651 1219
* 807 17
+ 1220 1221
= 1222 1
+ 239 1037
+ 1224 652
* 807 105
+ 463 1226
+ 1227 1221
= 1228 1
+ 798 1037
+ 463 1221
+ 1231 1226
= 1232 1
+ 799 1037
+ 239 808
+ 1235 1226
= 1236 1
+ 1008 120
+ 869 1238
* 807 139
+ 239 1240
= 1 1241
= 1241 1
+ 869 1008
+ 120 1244
* 5 807
* 105 807
+ 1246 1247
+ 239 1248
= 1249 1
+ 120 1008
+ 869 1251
+ 239 1247
+ 1246 1253
+ 1246 1
= 1254 1255
spec 998 1008 999
refl 1252
law 1258
subst 1256 1251 1238 1257 1259
+ 239 1255
+ 1246 996
= 1261 1262
+ 463 8
+ 463 1
+ 5 1265
= 1264 1266
all 1267
spec 34 120 392
spec 1268 869 1269
spec 1263 1008 1270
subst 1250 1252 1239 1260 1271
= 1241 996
= 1240 1
* 651 42
+ 5 105
* 807 1276
= 1277 1
+ 654 1037
+ 808 1226
= 1280 1
+ 869 1037
+ 1246 1226
= 1283 1255
* 1 807
= 810 1285
spec 59 651 392
spec 1286 17 1287
refl 1282
law 1289
subst 1284 1037 1008 1288 1290
+ 1 1226
= 1280 1292
spec 1286 1 1287
refl 1279
law 1295
subst 1293 654 869 1294 1296
subst 1281 1282 1244 1291 1297
* 807 8
+ 808 810
= 1299 1300
* 1190 8
+ 1191 1193
= 1302 1303
all 1304
spec 67 651 392
spec 1305 1 1306
spec 1301 17 1307
subst 1278 1279 1244 1298 1308
= 1240 810
spec 415 1 416
refl 1212
law 1312
subst 1310 25 42 1311 1313
subst 1274 1275 1244 1309 1314
refl 1213
law 1316
subst 1273 1212 1244 1315 1317
subst 1243 1245 1239 1272 1318
subst 1242 1213 1239 1319 1317
+ 869 120
+ 1321 1008
+ 1246 239
+ 1323 1247
= 1324 1
+ 1323 1
= 1326 1262
* 17 1190
+ 1328 5
+ 1329 1
+ 1328 8
= 1330 1331
all 1332
spec 23 869 392
spec 1333 120 1334
spec 1327 1008 1335
subst 1325 1252 1239 1260 1336
+ 1321 1037
+ 1323 1226
= 1339 1326
refl 1338
law 1341
subst 1340 1037 1008 1288 1342
= 1236 1292
= 1235 1
+ 120 869
spec 998 869 999
= 1235 996
refl 799
law 1349
subst 1348 654 869 1294 1350
subst 1345 1346 1321 1347 1351
refl 1234
law 1353
subst 1344 799 1321 1352 1354
subst 1237 1338 1322 1343 1355
subst 1237 1322 1239 1337 1356
subst 1237 1239 1213 1320 1357
= 1232 1292
refl 1230
law 1360
subst 1359 798 799 392 1361
subst 1233 1234 1213 1358 1362
+ 1008 239
+ 878 1364
= 1 1232
+ 878 239
+ 1367 1008
* 17 807
+ 1369 463
+ 1370 1247
= 1371 1
+ 239 1008
+ 878 1373
+ 463 1247
+ 1369 1375
+ 1369 1
= 1376 1377
+ 1 463
= 1265 1379
spec 15 239 392
spec 1380 1008 1381
refl 1374
law 1383
subst 1378 1373 1364 1382 1384
+ 1370 1
+ 1369 1265
= 1386 1387
* 105 1190
+ 1389 5
+ 1390 1
+ 1389 8
= 1391 1392
all 1393
spec 23 878 392
spec 1394 239 1395
spec 1388 1008 1396
subst 1372 1374 1365 1385 1397
+ 1367 1037
+ 1370 1226
= 1400 1386
refl 1399
law 1402
subst 1401 1037 1008 1288 1403
= 1231 1
+ 239 878
spec 1380 878 1381
= 1231 1265
spec 1286 5 1287
refl 798
law 1410
subst 1408 652 878 1409 1411
subst 1405 1406 1367 1407 1412
subst 1359 798 1367 1413 1361
subst 1233 1399 1368 1404 1414
subst 1233 1368 1365 1398 1415
subst 1366 1230 1365 1416 1361
+ 1364 878
+ 1247 463
+ 1419 1369
= 1420 1
+ 1008 1367
+ 1247 1377
+ 1247 1
+ 1369 1424
= 1423 1425
* 120 1190
+ 1427 8
+ 1427 1
+ 5 1429
= 1428 1430
all 1431
spec 34 1008 392
spec 1432 878 1433
spec 1426 239 1434
+ 1008 1406
+ 463 1369
+ 1247 1437
= 1438 1424
refl 1436
law 1440
subst 1439 1406 1367 1407 1441
+ 1419 1
+ 1247 1265
= 1443 1444
+ 1427 5
+ 1446 1
= 1447 1428
all 1448
spec 23 1008 392
spec 1449 239 1450
spec 1445 878 1451
subst 1421 1436 1422 1442 1452
subst 1421 1422 1365 1435 1453
+ 1364 652
+ 1419 1221
= 1456 1443
refl 1455
law 1458
subst 1457 652 878 1409 1459
+ 1 1221
= 1228 1461
= 1227 1
= 1227 1265
refl 1224
law 1465
subst 1464 1037 1008 1288 1466
subst 1463 1373 1364 1382 1467
refl 1225
law 1469
subst 1462 1224 1364 1468 1470
subst 1229 1455 1418 1460 1471
subst 1229 1418 1365 1454 1472
subst 1229 1365 1230 1417 1473
subst 1229 1230 1213 1363 1474
= 1222 1461
refl 1218
law 1477
subst 1476 1217 1224 392 1478
subst 1223 1225 1213 1475 1479
+ 920 463
+ 878 1481
= 1 1222
+ 1481 878
* 120 807
+ 1485 651
+ 1486 1369
= 1487 1
+ 878 463
+ 920 1489
+ 1485 1377
+ 1485 1
+ 1369 1492
= 1491 1493
* 239 1190
+ 1495 8
+ 1495 1
+ 5 1497
= 1496 1498
all 1499
spec 34 920 392
spec 1500 878 1501
spec 1494 463 1502
+ 463 878
+ 920 1504
+ 651 1369
+ 1485 1506
= 1507 1492
+ 651 1
+ 1 651
= 1509 1510
spec 15 463 392
spec 1511 878 1512
refl 1505
law 1514
subst 1508 1504 1489 1513 1515
+ 1486 1
+ 1485 1509
= 1517 1518
+ 1495 5
+ 1520 1
= 1521 1496
all 1522
spec 23 920 392
spec 1523 463 1524
spec 1519 878 1525
subst 1488 1505 1490 1516 1526
subst 1488 1490 1482 1503 1527
+ 1481 652
+ 1486 1221
= 1530 1517
refl 1529
law 1532
subst 1531 652 878 1409 1533
= 1220 1
+ 463 920
spec 1511 920 1512
= 1220 1509
spec 1286 105 1287
refl 1217
law 1540
subst 1538 836 920 1539 1541
subst 1535 1536 1481 1537 1542
subst 1476 1217 1481 1543 1478
subst 1223 1529 1484 1534 1544
subst 1223 1484 1482 1528 1545
subst 1483 1218 1482 1546 1478
+ 878 920
+ 463 1548
+ 1369 1485
+ 651 1550
= 1551 1
+ 878 1536
+ 651 1485
+ 1369 1554
= 1555 1377
refl 1553
law 1557
subst 1556 1536 1481 1537 1558
+ 651 1377
+ 1369 1509
= 1560 1561
+ 807 8
+ 807 1
+ 5 1564
= 1563 1565
all 1566
spec 34 463 392
spec 1567 878 1568
spec 1562 920 1569
subst 1552 1553 1482 1559 1570
= 1204 1509
= 1203 1
* 651 1276
+ 17 120
* 807 1575
= 1576 1
+ 652 836
+ 1221 1219
= 1579 1
+ 878 836
+ 1369 1219
= 1582 1377
refl 1581
law 1584
subst 1583 836 920 1539 1585
+ 1 1219
= 1579 1587
refl 1578
law 1589
subst 1588 652 878 1409 1590
subst 1580 1581 1548 1586 1591
* 807 25
+ 1221 810
= 1593 1594
spec 1305 5 1306
spec 1595 105 1596
subst 1577 1578 1548 1592 1597
= 1203 810
spec 857 5 858
refl 1210
law 1601
subst 1599 139 1276 1600 1602
subst 1573 1574 1548 1598 1603
refl 1211
law 1605
subst 1572 1210 1548 1604 1606
subst 1216 1549 1482 1571 1607
subst 1216 1482 1218 1547 1608
subst 1216 1218 1213 1480 1609
mp 1214 1215 1610
intro 1611
mp 1208 1209 1612
intro 1613
mp 1201 392 1614
intro 1615
gen 1616
mp 802 392 1617
intro 1618
dne 1619
mp 1189 392 1620
intro 1621
gen 1622
mp 805 392 1623
intro 1624
dne 1625
mp 1181 392 1626
intro 1627
gen 1628
mp 246 392 1629
intro 1630
dne 1631
mp 1173 392 1632
intro 1633
gen 1634
mp 249 392 1635
intro 1636
dne 1637
intro 1638
intro 1639
gen 1640
gen 1641
gen 1642
gen 1643
mp 272 1166 1644
intro 1645
+ 105 126
= 275 1647
imp 1648 82
all 1649
imp 1650 82
= 275 126
imp 1652 82
all 1653
imp 1654 82
= 242 5
imp 1656 82
all 1657
imp 1658 82
+ 120 5
= 242 1660
imp 1661 82
all 1662
imp 1663 82
= 242 120
imp 1665 82
all 1666
imp 1667 82
imp 1664 1668
imp 1659 1669
= 466 5
imp 1671 82
all 1672
imp 1673 82
= 466 18
imp 1675 82
all 1676
imp 1677 82
= 466 17
imp 1679 82
all 1680
imp 1681 82
imp 1678 1682
imp 1674 1683
all 1684
spec 221 105 392
spec 1685 17 1686
spec 1670 128 1687
= 128 128
spec 1653 5 392
refl 128
law 1691
mp 1689 1690 1692
intro 1693
mp 1655 1688 1694
= 200 223
spec 1649 1 392
= 273 1
= 1 1647
refl 223
law 1700
subst 1699 223 224 392 1701
+ 0 273
= 1 1703
= 1703 1
+ 0 750
spec 3 750 392
= 1703 2
* 1 120
= 275 1709
spec 59 105 392
spec 1710 1 1711
refl 224
law 1713
subst 1708 200 750 1712 1714
subst 1705 1706 750 1707 1715
subst 1704 224 750 1716 1714
subst 1698 750 224 1717 1712
subst 1698 224 223 1702 1718
mp 1696 1697 1719
intro 1720
mp 1651 1695 1721
mp 300 392 1722
intro 1723
gen 1724
mp 227 392 1725
intro 1726
dne 1727
mp 204 392 1728
intro 1729
gen 1730
mp 230 392 1731
intro 1732
dne 1733
intro 1734
gen 1735
gen 1736
mp 238 1646 1737
intro 1738
+ 5 17
= 200 1740
imp 1741 82
all 1742
imp 1743 82
= 275 17
imp 1745 82
all 1746
imp 1747 82
= 275 18
imp 1749 82
all 1750
imp 1751 82
= 275 5
imp 1753 82
all 1754
imp 1755 82
imp 1752 1756
imp 1748 1757
= 242 17
imp 1759 82
all 1760
imp 1761 82
= 242 18
imp 1763 82
all 1764
imp 1765 82
imp 1766 1659
imp 1762 1767
all 1768
spec 216 17 392
spec 1769 1 1770
spec 1758 5 1771
mp 212 1772 392
= 25 42
spec 15 5 392
spec 1774 1 1775
subst 1756 8 13 1776 392
mp 1744 1773 1777
intro 1778
intro 1779
gen 1780
gen 1781
gen 1782
mp 222 1739 1783
intro 1784
+ 105 17
= 275 1786
imp 1787 82
all 1788
= 242 105
imp 1790 82
all 1791
imp 1792 82
+ 120 105
+ 1794 1
= 1795 120
imp 1796 82
all 1797
imp 1798 82
= 17 0
= 1 105
refl 17
law 1802
subst 1801 17 0 392 1803
spec 85 120 392
subst 1674 0 17 1804 1805
intro 1806
= 106 0
imp 1808 82
all 1809
imp 1810 82
spec 198 17 392
+ 105 120
+ 1813 1
+ 0 120
= 1814 1815
imp 1816 82
all 1817
imp 1818 82
+ 1660 1
+ 0 5
= 1820 1821
imp 1822 82
all 1823
imp 1824 82
= 121 0
imp 1826 82
all 1827
imp 1828 82
imp 1825 1829
+ 239 5
+ 1831 1
= 1832 18
imp 1833 82
all 1834
imp 1835 82
= 996 17
imp 1837 82
all 1838
imp 1839 82
imp 1836 1840
all 1841
spec 147 17 392
spec 1842 0 1843
spec 1830 105 1844
= 1795 1815
imp 1846 82
all 1847
imp 1848 82
= 1814 1794
imp 1850 82
all 1851
imp 1852 82
+ 120 239
+ 1854 1
+ 239 120
= 1855 1856
imp 1857 82
all 1858
imp 1859 82
+ 1856 1
= 1861 5
imp 1862 82
all 1863
imp 1864 82
= 1855 5
imp 1866 82
all 1867
imp 1868 82
imp 1865 1869
imp 1860 1870
+ 0 105
+ 239 463
+ 1873 1
= 1874 17
imp 1875 82
all 1876
imp 1877 82
= 1874 5
imp 1879 82
all 1880
imp 1881 82
imp 101 1882
imp 1878 1883
all 1884
+ 17 105
spec 118 1886 392
spec 1885 1786 1887
spec 1871 1872 1888
= 1886 1786
= 1813 1
imp 1891 1869
spec 103 1886 392
spec 1892 1786 1893
= 1 1794
spec 857 17 858
refl 1786
law 1897
subst 1895 1786 1886 1896 1898
mp 1890 1894 1899
mp 1853 1889 1900
= 121 1815
imp 1902 82
all 1903
imp 1904 82
= 1861 239
imp 1906 82
all 1907
imp 1908 82
= 996 5
imp 1910 82
all 1911
imp 1912 82
imp 1913 1865
imp 1909 1914
+ 463 239
+ 1916 1
= 1917 17
imp 1918 82
all 1919
imp 1920 82
= 1917 5
imp 1922 82
all 1923
imp 1924 82
imp 101 1925
imp 1921 1926
all 1927
spec 118 1786 392
spec 1928 105 1929
spec 1915 1872 1930
mp 1799 1931 392
= 105 1872
= 120 1
imp 1934 1913
spec 103 105 392
spec 1935 1872 1936
= 1 1815
spec 3 105 392
refl 1872
law 1940
subst 1938 1872 105 1939 1941
mp 1933 1937 1942
mp 1905 1932 1943
mp 1849 1901 1944
mp 1819 1845 1945
mp 1811 1812 1946
mp 1800 1807 1947
intro 1948
+ 240 1
= 1950 120
imp 1951 82
all 1952
imp 1953 82
= 1795 240
imp 1955 82
all 1956
imp 1957 82
= 1861 833
imp 1959 82
all 1960
imp 1961 82
+ 833 1
= 1963 5
imp 1964 82
all 1965
imp 1966 82
imp 1967 1865
imp 1962 1968
spec 1928 275 1929
spec 1969 105 1970
= 1786 275
= 1794 1
imp 1973 1865
spec 103 1786 392
spec 1974 275 1975
= 1 240
refl 275
law 1978
subst 1977 275 1786 392 1979
mp 1972 1976 1980
mp 1958 1971 1981
+ 1139 1
= 1983 120
imp 1984 82
all 1985
imp 1986 82
= 1950 1139
imp 1988 82
all 1989
imp 1990 82
* 463 105
= 1963 1992
imp 1993 82
all 1994
imp 1995 82
+ 1992 1
= 1997 5
imp 1998 82
all 1999
imp 2000 82
imp 2001 1967
imp 1996 2002
+ 836 1
= 2004 17
imp 2005 82
all 2006
imp 2007 82
= 2004 5
imp 2009 82
all 2010
imp 2011 82
imp 101 2012
imp 2008 2013
all 2014
spec 118 275 392
spec 2015 273 2016
spec 2003 105 2017
= 996 239
imp 2019 82
all 2020
imp 2021 82
= 1265 463
imp 2023 82
all 2024
imp 2025 82
= 1963 464
imp 2027 82
all 2028
imp 2029 82
imp 101 2030
imp 2026 2031
= 1509 651
imp 2033 82
all 2034
imp 2035 82
+ 1037 1
= 2037 652
imp 2038 82
all 2039
imp 2040 82
imp 101 2041
imp 2036 2042
all 2043
= 1564 105
imp 2045 82
all 2046
imp 2047 82
+ 1221 1
= 2049 128
imp 2050 82
all 2051
imp 2052 82
imp 101 2053
imp 2048 2054
all 2055
all 2056
spec 137 120 392
spec 2057 120 2058
spec 2044 1 2059
spec 2032 5 2060
spec 90 120 392
mp 2022 2061 2062
imp 114 82
= 8 105
imp 2065 82
all 2066
imp 2067 82
imp 2064 2068
spec 179 5 392
spec 2069 1 2070
mp 173 2071 392
mp 177 2063 2072
mp 1991 2018 2073
= 273 105
= 1139 1
imp 2076 2001
spec 103 273 392
spec 2077 105 2078
mp 2075 2079 392
mp 1987 2074 2080
mp 1954 1982 2081
mp 1799 1949 2082
mp 1793 392 2083
intro 2084
= 466 120
imp 2086 82
all 2087
imp 2088 82
spec 2087 1 392
= 498 1794
+ 1 464
= 2092 856
= 464 120
imp 2093 2094
+ 1 1037
= 2096 13
= 1037 5
imp 2097 2098
all 2099
spec 46 242 392
spec 2100 105 2101
spec 2095 120 2102
= 671 1
+ 1139 242
+ 1992 464
= 2106 1
* 239 25
* 463 139
= 2109 1
= 2109 466
refl 2108
law 2112
subst 2111 25 5 392 2113
subst 2110 240 1794 392 2114
= 1 2109
* 463 106
+ 1992 466
= 2117 2118
* 651 8
+ 652 654
= 2120 2121
all 2122
spec 67 239 392
spec 2123 17 2124
spec 2119 1 2125
subst 2116 2108 2105 2126 2113
subst 2107 2108 1794 2115 2127
= 671 2092
= 1 1992
refl 1139
law 2131
subst 2130 1139 120 392 2132
refl 498
law 2134
subst 2129 120 1139 2133 2135
subst 2104 2105 1794 2128 2136
mp 2091 2103 2137
mp 1790 2090 2138
intro 2139
mp 2089 392 2140
intro 2141
gen 2142
mp 100 392 2143
intro 2144
dne 2145
mp 1793 392 2146
intro 2147
mp 173 2085 2148
intro 2149
dne 2150
mp 1793 392 2151
intro 2152
gen 2153
mp 1789 392 2154
intro 2155
dne 2156
mp 1748 392 2157
intro 2158
gen 2159
mp 203 392 2160
intro 2161
dne 2162
intro 2163
intro 2164
gen 2165
gen 2166
gen 2167
mp 217 1785 2168
intro 2169
spec 192 1 392
spec 191 0 2171
mp 197 2172 392
spec 95 1 392
mp 95 2173 2174
intro 2175
gen 2176
mp 199 2170 2177
intro 2178
= 150 17
imp 2180 82
all 2181
imp 2182 82
spec 162 5 392
s 105
+ 2185 1
= 2186 17
imp 2187 82
all 2188
imp 2189 82
= 2186 5
imp 2191 82
all 2192
imp 2193 82
imp 101 2194
imp 2190 2195
s 120
+ 2197 1
= 2198 17
imp 2199 82
all 2200
imp 2201 82
= 2198 5
imp 2203 82
all 2204
imp 2205 82
imp 101 2206
imp 2202 2207
all 2208
spec 118 6 392
spec 2209 1 2210
spec 2196 5 2211
imp 742 82
imp 2213 2194
imp 114 2214
spec 188 5 392
spec 2215 1 2216
mp 101 2217 392
mp 181 2218 392
mp 185 2212 2219
mp 177 2220 392
mp 2183 2184 2221
intro 2222
dne 2223
intro 2224
intro 2225
gen 2226
gen 2227
mp 193 2179 2228
intro 2229
spec 171 1 392
mp 165 2231 392
= 2198 105
imp 2233 82
all 2234
imp 2235 82
spec 2234 1 392
+ 2197 5
= 2238 1
= 1 1202
refl 139
law 2241
subst 2240 139 17 392 2242
subst 1801 17 139 2243 1803
= 2238 121
= 1 17
refl 5
law 2247
subst 2246 5 166 392 2248
+ 318 414
+ 105 166
+ 120 6
= 1 2252
= 2252 1
+ 318 1
+ 105 2255
+ 318 5
+ 120 2257
= 2258 1
+ 318 106
+ 318 1660
= 2261 2255
spec 857 1 858
refl 2260
law 2264
subst 2262 106 414 2263 2265
+ 120 2255
+ 318 121
= 2267 2268
+ 239 8
+ 5 996
= 2270 2271
all 2272
spec 34 105 392
spec 2273 318 2274
spec 2269 1 2275
subst 2259 2260 2250 2266 2276
= 2252 121
= 6 1
+ 1 318
spec 15 1 392
spec 14 318 2281
+ 5 318
= 1 2283
= 2283 1
+ 1 0
s 2286
s 765
= 2288 166
add0 1
law 2290
refl 2287
law 2292
subst 2289 2286 1 2291 2293
addS 1 0
law 2295
subst 2285 2287 166 2294 2296
refl 2280
law 2298
subst 2284 2280 166 2297 2299
subst 2279 2280 2255 2282 2300
refl 2251
law 2302
subst 2278 166 2255 2301 2303
subst 2254 2256 2250 2277 2304
subst 2253 2251 2250 2305 2303
+ 318 105
+ 2307 1
+ 318 120
+ 2309 5
= 2310 1
+ 2309 1
= 2312 2268
+ 2257 1
+ 318 8
= 2314 2315
all 2316
spec 23 318 392
spec 2317 105 2318
spec 2313 1 2319
subst 2311 2260 2250 2266 2320
= 2238 13
= 2197 1
+ 105 318
spec 857 318 858
+ 120 318
= 1 2326
= 2326 1
+ 105 0
s 2329
+ 120 0
s 2331
= 2332 166
add0 105
law 2334
refl 2330
law 2336
subst 2333 2329 105 2335 2337
addS 105 0
law 2339
subst 2328 2330 2185 2338 2340
refl 2324
law 2342
subst 2327 2324 2185 2341 2343
subst 2323 2324 2307 2325 2344
refl 2186
law 2346
subst 2322 2185 2307 2345 2347
subst 2239 2308 2250 2321 2348
subst 2239 2250 2251 2306 2349
subst 2245 166 5 2249 2350
subst 2239 139 17 2244 2351
mp 2187 2237 2352
intro 2353
mp 2236 392 2354
intro 2355
gen 2356
mp 169 2232 2357
intro 2358
dne 2359
mp 2190 392 2360
intro 2361
= 105 1
= 105 106
= 1 5
refl 1
law 2366
subst 2365 1 0 392 2367
= 1 2329
+ 17 0
add0 17
law 2371
refl 2370
law 2373
subst 2369 2370 17 2372 2374
subst 2364 0 1 2368 2375
subst 2363 25 5 392 2376
mp 37 392 2377
intro 2378
dne 2379
mp 2190 392 2380
intro 2381
mp 165 2362 2382
intro 2383
dne 2384
mp 2190 392 2385
intro 2386
gen 2387
mp 100 392 2388
intro 2389
dne 2390
intro 2391
intro 2392
gen 2393
gen 2394
mp 189 2230 2395
intro 2396
imp 185 82
= 8 149
imp 2399 82
all 2400
imp 2401 82
imp 2398 2402
all 2403
imp 179 2404
all 2405
imp 95 82
imp 2407 197
all 2408
ind 179
mp 95 392 2174
intro 2411
dne 2412
intro 2413
gen 2414
mp 2409 2410 2415
= 25 2185
imp 2417 82
all 2418
imp 2419 82
= 8 2197
imp 2421 82
all 2422
imp 2423 82
spec 156 1 392
spec 155 17 2425
= 121 5
imp 2427 82
all 2428
imp 2429 82
imp 2430 82
= 8 120
imp 2432 82
all 2433
imp 2434 82
imp 2431 2435
spec 2436 1 392
= 2198 6
imp 2438 82
all 2439
imp 2440 82
imp 2430 2441
spec 156 17 392
spec 2442 1 2443
mp 114 2444 392
subst 2206 166 5 2249 2445
mp 2190 392 2446
intro 2447
mp 2064 2437 2448
mp 2068 2426 2449
subst 2424 166 5 2249 2450
mp 2420 392 2451
intro 2452
gen 2453
mp 169 2232 2454
intro 2455
dne 2456
mp 2402 392 2457
intro 2458
= 8 2185
imp 2460 82
all 2461
imp 2462 82
spec 95 6 392
subst 2463 0 1 2368 2464
mp 2402 392 2465
intro 2466
mp 165 2459 2467
intro 2468
dne 2469
intro 2470
gen 2471
intro 2472
gen 2473
mp 2406 2416 2474
mp 180 2397 2475
intro 2476
= 166 0
imp 2478 82
= 6 166
imp 2480 82
all 2481
imp 2482 82
imp 2479 2483
imp 171 2484
all 2485
= 0 0
imp 2487 82
= 0 166
imp 2489 82
all 2490
imp 2491 82
imp 2488 2492
ind 171
refl 0
law 2495
mp 2487 392 2496
intro 2497
dne 2498
intro 2499
mp 2493 2494 2500
= 166 166
spec 2481 1 392
refl 166
law 2504
mp 2502 2503 2505
intro 2506
intro 2507
intro 2508
gen 2509
mp 2486 2501 2510
mp 172 2477 2511
intro 2512
nz 1
law 2514
+ 5 166
= 2516 765
+ 1 6
= 2518 2286
= 6 0
imp 2519 2520
+ 1 149
= 2522 13
= 149 5
imp 2523 2524
all 2525
spec 46 166 392
spec 2526 0 2527
spec 2521 5 2528
+ 17 6
= 2530 1
+ 149 5
= 2532 1
= 1 2370
refl 765
law 2535
subst 2534 765 5 767 2536
subst 2533 5 765 2537 392
+ 318 13
= 1 2532
+ 318 17
+ 2541 5
= 2542 1
+ 318 18
= 2544 2255
refl 2315
law 2546
subst 2545 8 13 1776 2547
+ 2541 1
+ 318 25
= 2549 2550
spec 2317 5 2318
spec 2551 1 2552
subst 2543 2315 2539 2548 2553
= 2532 13
= 149 1
spec 1774 318 1775
+ 17 318
= 1 2558
= 2558 1
s 2370
= 2561 166
refl 2288
law 2563
subst 2562 765 5 767 2564
addS 5 0
law 2566
subst 2560 2288 6 2565 2567
refl 2283
law 2569
subst 2559 2283 6 2568 2570
subst 2556 2283 2257 2557 2571
refl 7
law 2573
subst 2555 6 2257 2572 2574
subst 2533 2314 2539 2554 2575
subst 2540 7 2539 2576 2574
+ 5 2255
+ 17 2257
= 2579 1
+ 17 2255
= 2581 2550
+ 105 8
+ 5 106
= 2583 2584
all 2585
spec 34 5 392
spec 2586 318 2587
spec 2582 1 2588
subst 2580 2315 2539 2548 2589
= 2530 25
refl 2516
law 2592
subst 2591 166 2255 2301 2593
subst 2531 2578 2539 2590 2594
subst 2531 2539 7 2577 2595
subst 2531 7 765 2538 2596
mp 2517 2529 2597
mp 2478 2515 2598
mp 82 392 2599
intro 2600
gen 2601
mp 160 392 2602
intro 2603
dne 2604
intro 2605
gen 2606
mp 163 2513 2607
intro 2608
= 2186 149
imp 2610 82
all 2611
imp 2612 82
spec 2611 1 392
+ 2185 5
= 2615 166
= 1 139
refl 25
law 2618
subst 2617 25 5 392 2619
subst 2246 5 25 2620 2248
= 2615 1
+ 318 42
s 25
s 139
= 1 2625
= 2625 1
+ 42 318
+ 1276 318
= 2629 1
+ 1 2541
= 2578 2315
spec 34 1 392
spec 33 318 2633
spec 2632 17 2634
+ 1 2558
+ 5 2324
= 2637 8
spec 415 318 416
refl 2636
law 2640
subst 2638 2558 2541 2639 2641
+ 1276 1
= 2643 2584
spec 23 1 392
spec 22 17 2645
spec 2644 318 2646
subst 2630 2636 2631 2642 2647
subst 2630 2631 2623 2635 2648
s 42
= 1 2629
+ 42 0
s 2652
+ 1276 0
s 2654
= 2655 166
add0 42
law 2657
refl 2653
law 2659
subst 2656 2652 42 2658 2660
addS 42 0
law 2662
subst 2630 2653 2650 2661 2663
refl 2628
law 2665
subst 2651 2628 2650 2664 2666
= 2625 166
refl 2624
law 2669
subst 2668 25 42 1311 2670
subst 2627 2650 2628 2667 2671
subst 2627 2628 2623 2649 2672
subst 2626 2624 2623 2673 2670
+ 2307 5
= 2675 1
+ 318 139
= 2677 2255
refl 2550
law 2679
subst 2678 25 42 1311 2680
= 2308 2260
spec 2317 17 2318
spec 2682 1 2683
subst 2676 2550 2623 2681 2684
= 2615 13
= 2185 1
= 1 2324
= 2324 1
= 2330 166
refl 2561
law 2691
subst 2690 2370 17 2372 2692
addS 17 0
law 2694
subst 2689 2561 149 2693 2695
refl 2558
law 2697
subst 2688 2558 149 2696 2698
subst 2687 2558 2541 2639 2699
refl 150
law 2701
subst 2686 149 2541 2700 2702
subst 2622 2549 2623 2685 2703
subst 2622 2623 2624 2674 2704
subst 2616 25 5 2621 2705
mp 151 2614 2706
intro 2707
mp 2613 392 2708
intro 2709
gen 2710
mp 100 392 2711
intro 2712
dne 2713
intro 2714
gen 2715
gen 2716
mp 157 2609 2717
intro 2718
spec 123 1 392
+ 106 5
= 2721 18
= 1820 106
= 1660 105
imp 2723 2724
+ 239 17
+ 2726 1
= 2727 8
= 2726 5
imp 2728 2729
all 2730
spec 40 106 392
spec 2731 17 2732
spec 2725 5 2733
+ 1660 17
= 2735 1
+ 1 1276
+ 1202 5
= 1 2738
= 2738 1
+ 1575 5
= 2741 1
+ 5 414
spec 2586 1 2587
spec 32 105 2744
+ 17 1660
= 2746 25
refl 2584
law 2748
subst 2747 106 414 2263 2749
+ 1575 1
+ 17 121
= 2751 2752
= 140 2583
all 2754
spec 23 5 392
spec 2755 105 2756
spec 2753 1 2757
subst 2742 2584 2743 2750 2758
subst 2742 2743 2737 2745 2759
= 2738 13
refl 140
law 2762
subst 2761 139 1276 1600 2763
subst 2740 2643 2737 2760 2764
subst 2739 140 2737 2765 2763
+ 414 5
+ 5 120
+ 2768 17
= 2769 1
+ 1 139
+ 5 1202
= 2772 8
refl 2771
law 2774
subst 2773 139 1276 1600 2775
+ 2768 1
+ 5 121
= 2777 2778
spec 22 105 2645
spec 2779 5 2780
subst 2770 2771 2737 2776 2781
= 2735 42
refl 2721
law 2784
subst 2783 106 414 2263 2785
subst 2736 2767 2737 2782 2786
subst 2736 2737 140 2766 2787
subst 2736 140 18 392 2788
mp 2722 2734 2789
mp 107 2720 2790
intro 2791
mp 125 392 2792
intro 2793
gen 2794
mp 143 392 2795
intro 2796
dne 2797
intro 2798
gen 2799
gen 2800
gen 2801
mp 148 2719 2802
intro 2803
* 239 105
+ 2805 1
= 2806 126
imp 2807 82
all 2808
imp 2809 82
* 463 120
+ 2811 1
= 2812 2805
imp 2813 82
all 2814
imp 2815 82
+ 863 275
+ 2805 2817
= 2818 126
spec 2814 2817 392
* 17 120
+ 2821 57
+ 2811 2822
= 2823 750
= 1 239
+ 463 17
= 1 2826
refl 1831
law 2828
subst 2827 1831 120 392 2829
refl 120
law 2831
subst 2825 120 1831 2830 2832
* 2826 5
+ 2821 2834
+ 2811 2835
* 2826 1
= 2836 2837
= 1 1660
refl 106
law 2840
subst 2839 106 17 392 2841
subst 1801 17 106 2842 1803
= 2836 1
* 1 239
* 105 239
+ 863 2846
+ 2845 2847
+ 57 2848
* 1831 106
* 2826 1660
= 1 2851
= 2851 1
+ 5 239
* 2854 414
+ 17 463
* 2856 2768
= 2857 1
+ 57 863
+ 2845 2846
+ 2859 2860
+ 432 2821
* 120 463
+ 1006 2863
+ 2862 2864
= 2865 1
+ 863 2860
+ 57 2867
+ 2821 2864
+ 432 2869
+ 432 1
= 2870 2871
+ 1006 1
+ 2821 2873
+ 2821 1
+ 1006 2875
= 2874 2876
+ 2846 8
+ 2846 1
+ 5 2879
= 2878 2880
all 2881
spec 34 863 392
spec 2882 2845 2883
spec 2877 2846 2884
refl 2868
law 2886
subst 2872 2867 2848 2885 2887
+ 2862 1
+ 432 2875
= 2889 2890
+ 1012 5
+ 2892 1
+ 1012 8
= 2893 2894
all 2895
spec 23 57 392
spec 2896 863 2897
spec 2891 2860 2898
subst 2866 2868 2849 2888 2899
* 5 414
* 239 414
+ 2901 2902
* 17 2768
* 463 2768
+ 2904 2905
= 2906 1
+ 2859 2902
+ 2862 2905
= 2909 2889
= 2905 1
+ 242 2805
+ 464 2811
= 2913 1
+ 2845 2805
+ 1006 2811
= 2916 2873
= 466 876
spec 59 239 392
spec 2918 105 2919
refl 2915
law 2921
subst 2917 2805 2846 2920 2922
+ 1 2811
= 2913 2924
spec 2918 1 2919
refl 2912
law 2927
subst 2925 242 2845 2926 2928
subst 2914 2915 2860 2923 2929
* 463 8
+ 464 466
= 2931 2932
spec 2123 1 2124
spec 2933 105 2934
subst 2911 2912 2860 2930 2935
refl 2908
law 2937
subst 2910 2902 2860 2936 2938
+ 1 2905
= 2906 2940
= 2904 1
+ 52 863
+ 62 2821
+ 1 2821
= 2944 2945
refl 2943
law 2947
subst 2946 52 57 422 2948
* 105 8
+ 128 200
= 2950 2951
all 2952
spec 67 5 392
spec 2953 1 2954
spec 65 105 2955
subst 2942 2943 2859 2949 2956
refl 2903
law 2958
subst 2941 2901 2859 2957 2959
subst 2907 2908 2861 2939 2960
* 2856 1
+ 63 466
= 2962 2963
* 139 1
+ 200 52
= 2965 2966
all 2967
spec 73 5 392
spec 2968 239 2969
spec 2964 414 2970
subst 2858 2903 2861 2961 2971
subst 2858 2861 2849 2900 2972
* 2854 106
* 2856 1660
= 2975 2962
refl 2974
law 2977
subst 2976 106 414 2263 2978
* 1 1660
= 2851 2980
spec 1380 5 1381
refl 2850
law 2983
subst 2981 1831 2854 2982 2984
subst 2853 2974 2855 2979 2985
subst 2853 2855 2849 2973 2986
subst 2852 2850 2849 2987 2984
+ 2845 863
+ 57 2989
+ 2846 2990
+ 1006 2821
+ 432 2992
+ 2863 2993
= 2994 1
+ 2846 2989
+ 57 2996
+ 2863 2992
+ 432 2998
= 2999 2871
= 2998 1
+ 2846 863
+ 2845 3002
+ 2863 2821
+ 1006 3004
= 3005 2873
+ 2863 1
+ 1 2863
= 3007 3008
spec 15 2846 392
spec 3009 863 3010
refl 3003
law 3012
subst 3006 3002 2847 3011 3013
+ 2863 2873
+ 1006 3007
= 3015 3016
* 239 651
+ 3018 8
+ 3018 1
+ 5 3020
= 3019 3021
all 3022
spec 34 2846 392
spec 3023 2845 3024
spec 3017 863 3025
subst 3001 3003 2848 3014 3026
refl 2997
law 3028
subst 3000 2996 2848 3027 3029
+ 2863 2871
+ 432 3007
= 3031 3032
spec 3023 57 3024
spec 3033 2989 3034
subst 2995 2997 2849 3030 3035
* 1831 1
+ 863 3037
+ 2846 3038
+ 2863 2835
= 3040 3007
= 2835 1
+ 57 2845
+ 863 3043
+ 432 1006
+ 2821 3045
= 3046 1
+ 863 2845
+ 57 3048
+ 2821 1006
+ 432 3050
= 3051 2871
= 2875 2945
spec 15 863 392
spec 3053 2845 3054
refl 3049
law 3056
subst 3052 3048 2989 3055 3057
+ 2821 2871
= 3059 2890
spec 2882 57 2883
spec 3060 2845 3061
subst 3047 3049 2990 3058 3062
= 2835 2875
= 2834 1
* 2854 1
* 2856 5
= 3067 1
+ 52 242
+ 62 464
= 3070 1
+ 57 242
+ 432 464
= 3073 2871
refl 3072
law 3075
subst 3074 242 2845 2926 3076
= 3070 2092
refl 3069
law 3079
subst 3078 52 57 422 3080
subst 3071 3072 3043 3077 3081
spec 2964 1 2970
subst 3068 3069 3043 3082 3083
= 2834 57
refl 3037
law 3086
subst 3085 1831 2854 2982 3087
subst 3065 3066 3043 3084 3088
refl 3038
law 3090
subst 3064 3037 3043 3089 3091
subst 3042 3044 2990 3063 3092
refl 3039
law 3094
subst 3041 3038 2990 3093 3095
+ 1 2835
= 2836 3097
+ 2805 3038
refl 3099
law 3100
subst 3098 2805 2846 2920 3101
subst 2844 3039 2991 3096 3102
subst 2844 2991 2849 3036 3103
subst 2844 2849 2850 2988 3104
subst 2838 106 17 2843 3105
subst 2824 1831 120 2833 3106
mp 2819 2820 3107
intro 3108
mp 2816 392 3109
intro 3110
gen 3111
mp 109 392 3112
intro 3113
dne 3114
mp 2810 392 3115
intro 3116
gen 3117
mp 124 392 3118
intro 3119
dne 3120
intro 3121
intro 3122
gen 3123
gen 3124
gen 3125
gen 3126
mp 138 2804 3127
intro 3128
= 121 17
imp 3130 82
all 3131
imp 3132 82
= 996 105
imp 3134 82
all 3135
imp 3136 82
+ 120 8
= 3138 17
spec 3135 8 392
+ 239 18
= 3141 1
= 3141 13
= 1 120
= 1 2726
refl 1660
law 3146
subst 3145 1660 105 392 3147
refl 105
law 3149
subst 3144 105 1660 3148 3150
+ 1 2768
+ 2726 5
= 1 3153
= 3153 1
+ 17 239
+ 3156 5
= 3157 1
+ 5 856
spec 32 120 2744
+ 17 1831
= 3161 25
spec 998 1 999
refl 2778
law 3164
subst 3162 121 856 3163 3165
+ 3156 1
+ 17 996
= 3167 3168
spec 2755 120 2756
spec 3169 1 3170
subst 3158 2778 3159 3166 3171
subst 3158 3159 3152 3160 3172
= 3153 13
spec 998 5 999
refl 1820
law 3176
subst 3174 1660 2768 3175 3177
subst 3155 2777 3152 3173 3178
subst 3154 1820 3152 3179 3177
+ 120 13
+ 239 1740
= 3182 1
+ 1 1660
+ 5 2726
= 3185 8
refl 3184
law 3187
subst 3186 1660 2768 3175 3188
spec 1268 1 1269
spec 2272 5 3190
subst 3183 3184 3152 3189 3191
= 3141 996
refl 3138
law 3194
subst 3193 8 13 1776 3195
subst 3142 3181 3152 3192 3196
subst 3142 3152 1820 3180 3197
subst 3143 1660 105 3151 3198
subst 3142 106 17 2843 3199
mp 3139 3140 3200
intro 3201
mp 3137 392 3202
intro 3203
gen 3204
mp 109 392 3205
intro 3206
dne 3207
mp 3133 392 3208
intro 3209
gen 3210
mp 109 392 3211
intro 3212
dne 3213
intro 3214
intro 3215
gen 3216
gen 3217
gen 3218
mp 119 3129 3219
intro 3220
= 765 1
spec 99 0 392
= 2370 1
subst 3224 5 1 392 767
mp 3222 3223 3225
intro 3226
intro 3227
gen 3228
gen 3229
mp 104 3221 3230
intro 3231
spec 93 1 392
spec 3 1 392
mp 3 3233 3234
intro 3235
gen 3236
mp 96 3232 3237
intro 3238
= 2286 1
spec 88 0 392
mp 3240 3241 2291
intro 3242
gen 3243
mp 91 3239 3244
intro 3245
* 1 0
= 3247 0
spec 83 0 392
mul0 1
law 3250
mp 3248 3249 3251
intro 3252
gen 3253
mp 86 3246 3254
intro 3255
* 62 166
* 5 166
* 17 3258
= 3257 3259
imp 77 3260
all 3261
* 52 0
* 5 3247
= 3263 3264
ind 77
* 62 0
= 3267 1
= 0 1
= 397 63
= 1 405
refl 3247
law 3272
subst 3271 3247 0 3251 3273
refl 405
law 3275
subst 3270 0 3247 3274 3276
= 1 397
subst 3278 405 0 438 3276
subst 3269 405 3264 3277 3279
mul0 52
law 3281
subst 3268 0 3264 3280 3282
mp 3265 3266 3283
* 342 6
= 3285 1
+ 75 62
* 342 5
+ 3288 342
= 3289 1
+ 76 62
* 105 62
+ 3292 342
= 3293 1
+ 52 5
* 17 3295
+ 62 17
* 105 3297
= 3298 200
* 17 6
= 1 3300
mulS 5 1
law 3302
refl 3258
law 3304
subst 3301 3258 3295 3303 3305
refl 3296
law 3307
subst 3299 3295 3258 3306 3308
= 1 3298
+ 62 1
* 105 3311
+ 3292 200
= 3312 3313
* 120 8
+ 273 275
= 3315 3316
all 3317
spec 67 17 392
spec 3318 52 3319
spec 3314 5 3320
subst 3310 3296 3291 3321 3308
subst 3294 3296 3259 3309 3322
+ 1 342
= 3289 3324
refl 3287
law 3326
subst 3325 75 76 392 3327
subst 3290 3291 3259 3323 3328
mulS 62 1
law 3330
subst 3286 3287 3259 3329 3331
intro 3332
gen 3333
mp 3262 3284 3334
gen 3335
gen 3336
mp 80 3256 3337
intro 3338
* 1786 5
= 3340 1
* 1 18
* 5 1786
= 3343 1
+ 419 57
+ 863 432
= 3346 1
+ 63 57
+ 128 432
+ 128 1
= 3349 3350
spec 59 1 392
spec 58 5 3352
refl 3348
law 3354
subst 3351 57 52 3353 3355
+ 1 432
= 3346 3357
spec 58 17 3352
refl 3345
law 3360
subst 3358 419 63 3359 3361
subst 3347 3348 70 3356 3362
* 5 106
+ 863 52
= 3364 3365
spec 67 1 392
spec 66 17 3367
spec 3366 5 3368
subst 3344 3345 70 3363 3369
* 1786 1
* 1 1786
= 3371 3372
spec 59 18 392
spec 3373 1 3374
subst 3341 3342 70 3370 3375
gen 3376
gen 3377
gen 3378
mp 74 3339 3379
intro 3380
* 17 2516
* 17 166
+ 62 3383
= 3382 3384
imp 65 3385
all 3386
* 5 2286
+ 52 405
= 3388 3389
ind 65
* 17 765
= 3392 1
= 62 1
+ 52 0
+ 62 0
= 3396 3311
refl 3395
law 3398
subst 3397 0 405 3279 3399
= 1 3396
add0 52
law 3402
subst 3401 3395 52 3403 3399
subst 3394 3395 3389 3400 3404
= 3392 63
refl 3388
law 3407
subst 3406 2286 1 2291 3408
subst 3393 52 3389 3405 3409
mp 3390 3391 3410
* 105 2530
= 3412 1
* 17 9
s 18
* 105 3415
= 3416 1
+ 61 17
* 105 18
+ 3419 105
= 3420 1
+ 64 17
+ 342 128
+ 3423 105
= 3424 1
+ 63 17
+ 62 3426
+ 128 105
+ 342 3428
+ 342 1
= 3429 3430
* 105 6
= 1 3432
mulS 17 1
law 3434
refl 3383
law 3436
subst 3433 3383 3426 3435 3437
refl 3427
law 3439
subst 3431 3426 3383 3438 3440
+ 3423 1
+ 342 3350
= 3442 3443
+ 353 5
+ 3445 1
+ 353 8
= 3446 3447
all 3448
spec 23 62 392
spec 3449 63 3450
spec 3444 17 3451
subst 3425 3427 3384 3441 3452
= 3420 414
refl 3418
law 3455
subst 3454 61 64 392 3456
subst 3421 3422 3384 3453 3457
mulS 17 8
law 3459
subst 3417 3418 3384 3458 3460
= 3412 200
addS 5 1
law 3463
refl 3382
law 3465
subst 3462 2516 9 3464 3466
subst 3413 3414 3384 3461 3467
intro 3468
gen 3469
mp 3387 3411 3470
gen 3471
gen 3472
mp 68 3381 3473
intro 3474
* 166 5
= 3258 3476
imp 58 3477
all 3478
= 3247 48
ind 58
= 405 1
* 0 5
= 1 3483
spec 49 1 392
refl 48
law 3486
subst 3484 48 0 3485 3487
subst 3482 0 48 3488 3251
mp 3480 3481 3489
= 3300 1
= 3297 1
+ 57 5
* 6 17
= 1 3494
spec 55 1 392
spec 54 5 3496
refl 3476
law 3498
subst 3495 3476 3493 3497 3499
= 3297 42
refl 3295
law 3502
subst 3501 52 57 392 3503
subst 3492 3493 3476 3500 3504
subst 3491 3295 3476 3505 3303
intro 3506
gen 3507
mp 3479 3490 3508
gen 3509
mp 60 3475 3510
intro 3511
* 6 166
+ 3258 166
= 3513 3514
imp 54 3515
all 3516
* 166 0
+ 3247 0
= 3518 3519
ind 54
* 6 0
= 3522 1
+ 405 0
= 1 3524
add0 3247
law 3526
refl 3519
law 3528
subst 3525 3519 3247 3527 3529
subst 3269 3247 3519 3530 3274
mul0 166
law 3532
subst 3523 0 3519 3531 3533
mp 3520 3521 3534
* 149 6
= 3536 1
+ 51 6
* 149 5
+ 3539 149
= 3540 1
+ 53 6
+ 62 5
+ 3543 149
= 3544 1
+ 53 5
s 3546
+ 3543 17
s 3548
= 3549 1
+ 3295 1
s 3551
+ 3297 5
s 3553
= 3554 1
+ 3295 166
+ 3297 6
= 3557 2518
refl 3556
law 3559
subst 3558 3295 3258 3306 3560
= 1 3557
addS 3295 1
law 3563
subst 3562 3556 3552 3564 3560
subst 3555 3556 3514 3561 3565
= 3549 166
+ 3543 1
+ 3311 5
= 3568 3569
+ 342 5
+ 3571 1
+ 3430 5
= 3572 3573
all 3574
spec 29 52 392
spec 3575 1 3576
spec 3570 5 3577
refl 3547
law 3579
subst 3567 3546 3551 3578 3580
subst 3550 3552 3514 3566 3581
addS 53 5
law 3583
subst 3545 3547 3514 3582 3584
= 3540 2522
refl 3538
law 3587
subst 3586 51 53 392 3588
subst 3541 3542 3514 3585 3589
mulS 6 1
law 3591
subst 3537 3538 3514 3590 3592
intro 3593
gen 3594
mp 3517 3535 3595
gen 3596
mp 56 3512 3597
intro 3598
* 0 166
= 3600 0
imp 49 3601
all 3602
* 0 0
= 3604 0
ind 49
mul0 0
law 3607
mp 3605 3606 3608
* 0 6
= 3610 1
+ 48 0
+ 3483 0
= 3613 1
add0 48
law 3615
subst 3614 48 0 392 3616
mulS 0 1
law 3618
subst 3611 3612 0 3617 3619
intro 3620
gen 3621
mp 3603 3609 3622
mp 50 3599 3623
intro 3624
= 106 25
= 105 17
imp 3626 3627
= 121 8
= 120 5
imp 3629 3630
all 3631
spec 40 17 392
spec 3632 5 3633
spec 3628 1 3634
= 139 1
= 1276 1
spec 14 5 2281
subst 3637 13 8 3638 392
subst 3636 42 8 3639 1311
mp 36 3635 3640
intro 3641
gen 3642
gen 3643
gen 3644
mp 47 3625 3645
intro 3646
+ 17 166
= 3648 2516
imp 3649 37
imp 38 3650
all 3651
= 765 2286
imp 3653 97
ind 38
subst 3224 2286 1 2291 392
subst 742 765 1 3656 2537
intro 3657
mp 3654 3655 3658
= 2624 9
inj 25 8
law 3661
+ 105 6
= 3663 1
subst 3664 2516 9 3464 392
= 1 3663
addS 17 1
law 3667
refl 3648
law 3669
subst 3666 3648 2624 3668 3670
subst 2627 3648 9 3665 3671
mp 3660 3662 3672
mp 36 392 3673
intro 3674
intro 3675
gen 3676
mp 3652 3659 3677
gen 3678
gen 3679
mp 41 3647 3680
intro 3681
+ 105 18
= 3683 1
+ 1786 5
= 3685 1
+ 1740 1
+ 1886 1
+ 17 106
= 3688 3689
spec 2755 17 2756
spec 3690 1 3691
= 3685 13
spec 415 5 416
refl 19
law 3695
subst 3693 18 1740 3694 3696
subst 3686 3687 31 3692 3697
= 1 3685
+ 1786 1
+ 105 25
= 3700 3701
= 1820 3138
all 3703
spec 23 17 392
spec 3704 5 3705
spec 3702 1 3706
subst 3699 19 20 3707 3696
subst 3684 19 31 3698 3708
gen 3709
gen 3710
gen 3711
mp 35 3682 3712
intro 3713
+ 17 13
+ 139 17
= 1 3716
spec 3704 1 3705
spec 2754 5 3718
refl 26
law 3720
subst 3717 26 3715 3719 3721
= 3683 106
refl 20
law 3724
subst 3723 8 13 1776 3725
subst 3684 3715 26 3722 3726
subst 3686 20 26 3727 3707
gen 3728
gen 3729
gen 3730
mp 30 3714 3731
intro 3732
+ 18 166
+ 17 2516
= 3734 3735
imp 21 3736
all 3737
+ 8 0
+ 5 2286
= 3739 3740
ind 21
+ 18 0
= 3743 1
= 18 25
= 1 765
refl 2286
law 3747
subst 3746 2286 1 2291 3748
refl 8
law 3750
subst 3745 1 2286 3749 3751
add0 8
law 3753
subst 3744 8 3740 3752 3754
mp 3741 3742 3755
+ 1786 6
= 3757 1
s 19
s 3685
= 3760 1
s 20
s 3683
= 3763 1
+ 17 9
+ 105 3415
= 3766 106
= 1 2530
subst 3768 2516 9 3464 2593
refl 3765
law 3770
subst 3767 9 2516 3769 3771
= 1 3766
addS 17 8
law 3774
subst 3773 3765 3762 3775 3771
subst 3764 3765 3735 3772 3776
= 3760 166
refl 3759
law 3779
subst 3778 19 20 392 3780
subst 3761 3762 3735 3777 3781
addS 18 1
law 3783
subst 3758 3759 3735 3782 3784
intro 3785
gen 3786
mp 3738 3756 3787
gen 3788
gen 3789
mp 24 3733 3790
intro 3791
+ 166 5
= 2516 3793
imp 14 3794
all 3795
= 2286 2
ind 14
= 1 1821
refl 2
law 3800
subst 3799 2 1 3234 3801
subst 3222 1 2 3802 2291
mp 3797 3798 3803
= 3415 1
s 13
+ 6 17
= 1 3807
spec 11 1 392
spec 10 5 3809
refl 3793
law 3811
subst 3808 3793 3806 3810 3812
= 3415 166
refl 9
law 3815
subst 3814 8 13 392 3816
subst 3805 3806 3793 3813 3817
subst 2531 9 3793 3818 3464
intro 3819
gen 3820
mp 3796 3804 3821
gen 3822
mp 16 3792 3823
intro 3824
+ 6 166
s 2516
= 3826 3827
imp 10 3828
all 3829
+ 166 0
= 3831 2287
ind 10
+ 6 0
= 3834 1
subst 2480 1 2286 3749 2505
add0 166
law 3837
subst 3835 166 2287 3836 3838
mp 3832 3833 3839
+ 149 6
= 3841 1
s 7
s 2532
= 3844 1
s 9
s 3415
= 3847 166
refl 3846
law 3849
subst 3848 9 2516 3769 3850
= 3844 166
refl 3843
law 3853
subst 3852 7 9 392 3854
subst 3845 3846 3827 3851 3855
addS 6 1
law 3857
subst 3842 3843 3827 3856 3858
intro 3859
gen 3860
mp 3830 3840 3861
gen 3862
mp 12 3825 3863
intro 3864
+ 0 166
= 3866 166
imp 3 3867
all 3868
+ 0 0
= 3870 0
ind 3
add0 0
law 3873
mp 3871 3872 3874
+ 0 6
= 3876 1
s 2
s 1821
= 3879 166
refl 3878
law 3881
subst 3880 2 1 392 3882
addS 0 1
law 3884
subst 3877 3878 166 3883 3885
intro 3886
gen 3887
mp 3869 3875 3888
mp 4 3865 3889"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 22
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 22 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + (n1 * n2))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + (n1 * n2))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + (n1 * n2)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + (n1 * n2)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
