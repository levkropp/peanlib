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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n3
v n2
* 3 10
+ 9 11
= 2 12
imp 13 5
all 14
imp 15 5
z
s 17
= 1 18
imp 16 19
imp 8 20
all 21
= 2 9
imp 23 5
all 24
imp 25 5
imp 26 19
imp 8 27
all 28
imp 22 29
imp 29 22
imp 31 5
imp 30 32
imp 33 5
all 34
all 35
all 36"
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
+ 105 126
+ 356 292
= 357 304
imp 358 82
all 359
imp 360 82
imp 361 82
all 362
imp 363 82
* 258 105
+ 120 365
+ 366 259
= 367 271
imp 368 82
all 369
imp 370 82
imp 371 82
all 372
imp 373 82
= 52 258
imp 375 82
all 376
imp 377 82
= 52 366
imp 379 82
all 380
imp 381 82
imp 382 203
imp 378 383
all 384
imp 378 204
all 386
imp 385 387
imp 387 385
imp 389 82
imp 388 390
imp 391 82
imp 374 392
v n6
* 394 5
+ 105 395
* 394 1
+ 17 397
= 396 398
imp 399 82
all 400
imp 401 82
imp 402 82
all 403
imp 404 82
= 52 394
imp 406 82
all 407
imp 408 82
imp 409 207
all 410
imp 409 204
all 412
imp 411 413
imp 413 411
imp 415 82
imp 414 416
imp 417 82
imp 405 418
all 419
+ 5 63
hyp
spec 354 17 422
spec 420 421 423
spec 393 5 424
* 105 0
+ 242 426
+ 17 219
= 427 428
imp 429 82
all 430
imp 431 82
spec 362 0 422
* 17 0
+ 421 434
= 435 421
spec 430 1 422
= 427 1
* 1 17
+ 439 5
= 1 242
= 242 1
+ 5 439
= 25 42
spec 15 5 422
spec 444 439 445
= 242 25
* 1 105
= 219 448
spec 59 17 422
spec 449 1 450
refl 421
law 452
subst 447 63 439 451 453
subst 442 443 440 446 454
subst 441 421 440 455 453
+ 440 0
add0 440
law 458
+ 440 434
* 5 105
+ 461 17
+ 462 426
+ 462 1
= 463 464
mul0 17
law 466
refl 460
law 468
subst 465 434 0 467 469
+ 1 426
= 427 471
refl 435
law 473
subst 472 421 440 455 474
subst 438 460 457 470 475
subst 438 457 440 459 476
subst 438 440 421 456 477
mp 436 437 478
intro 479
mp 432 433 480
intro 481
mp 364 425 482
gen 483
gen 484
gen 485
intro 486
spec 211 1 422
spec 210 17 488
imp 378 203
imp 332 490
all 491
imp 201 490
all 493
imp 492 494
imp 285 495
imp 409 203
imp 197 497
all 498
imp 201 497
all 500
imp 499 501
imp 405 502
all 503
spec 341 17 422
spec 504 5 505
spec 496 1 506
mp 302 507 422
imp 387 494
spec 211 17 422
spec 509 5 510
mp 344 511 422
mp 335 508 512
mp 337 489 513
intro 514
mp 347 422 515
imp 346 337
spec 211 5 422
spec 517 17 518
imp 197 490
all 520
imp 521 494
imp 278 522
spec 504 1 505
spec 523 5 524
+ 17 259
+ 120 261
= 526 527
imp 528 82
all 529
imp 530 82
imp 531 82
all 532
imp 533 82
imp 285 534
+ 17 395
+ 105 397
= 536 537
imp 538 82
all 539
imp 540 82
imp 541 82
all 542
imp 543 82
imp 405 544
all 545
spec 314 17 422
spec 546 5 547
spec 535 1 548
mp 302 549 422
mp 311 525 550
spec 509 1 510
mp 346 552 422
mp 337 551 553
mp 335 519 554
intro 555
mp 348 516 556
intro 557
intro 558
gen 559
gen 560
gen 561
mp 355 487 562
intro 563
spec 491 1 422
+ 120 62
+ 0 63
= 566 567
imp 568 82
all 569
imp 570 82
imp 571 82
all 572
imp 573 82
spec 256 1 422
spec 255 17 575
+ 105 62
= 577 567
imp 578 82
all 579
imp 580 82
imp 581 82
all 582
imp 583 82
+ 105 63
= 566 585
imp 586 82
all 587
imp 588 82
imp 589 82
all 590
imp 591 82
+ 258 128
+ 120 219
= 593 594
imp 595 82
all 596
imp 597 82
imp 598 82
all 599
imp 600 82
+ 120 128
= 602 428
imp 603 82
all 604
imp 605 82
imp 606 82
all 607
imp 608 82
= 593 428
imp 610 82
all 611
imp 612 82
imp 613 82
all 614
imp 615 82
imp 609 616
imp 601 617
+ 394 292
= 619 304
imp 620 82
all 621
imp 622 82
imp 623 82
all 624
imp 625 82
= 619 295
imp 627 82
all 628
imp 629 82
imp 630 82
all 631
imp 632 82
imp 302 633
imp 626 634
all 635
spec 290 1 422
spec 289 17 637
spec 636 5 638
spec 618 0 639
+ 120 63
= 577 641
imp 642 82
all 643
imp 644 82
imp 645 82
all 646
imp 647 82
= 242 594
imp 649 82
all 650
imp 651 82
imp 652 82
all 653
imp 654 82
imp 609 655
spec 314 1 422
spec 313 5 657
spec 656 17 658
= 270 527
imp 660 82
all 661
imp 662 82
imp 663 82
all 664
imp 665 82
= 63 258
imp 667 82
all 668
imp 669 82
+ 120 395
= 671 398
imp 672 82
all 673
imp 674 82
imp 675 82
all 676
imp 677 82
imp 678 609
imp 670 679
= 219 394
imp 681 82
all 682
imp 683 82
v n7
* 685 5
+ 105 686
* 685 1
+ 17 688
= 687 689
imp 690 82
all 691
imp 692 82
imp 693 82
all 694
imp 695 82
imp 696 302
imp 684 697
all 698
spec 324 1 422
spec 323 105 700
spec 699 5 701
spec 680 17 702
mp 332 703 422
+ 258 395
= 705 398
imp 706 82
all 707
imp 708 82
imp 709 82
all 710
imp 711 82
+ 258 397
= 536 713
imp 714 82
all 715
imp 716 82
imp 717 82
all 718
imp 719 82
imp 712 720
+ 17 686
+ 105 688
= 722 723
imp 724 82
all 725
imp 726 82
imp 727 82
all 728
imp 729 82
imp 696 730
all 731
spec 314 105 422
spec 732 17 733
spec 721 5 734
mp 269 735 422
mp 666 704 736
mp 648 659 737
mp 592 640 738
spec 327 1 422
spec 326 5 740
mp 201 741 422
mp 584 739 742
mp 574 576 743
mp 197 565 744
mp 332 745 422
intro 746
intro 747
gen 748
intro 749
intro 750
gen 751
gen 752
gen 753
mp 342 564 754
intro 755
+ 0 294
= 293 757
imp 758 82
all 759
imp 760 82
imp 761 82
all 762
imp 763 82
+ 17 426
= 765 243
imp 766 82
all 767
imp 768 82
spec 762 0 422
+ 5 434
= 771 567
spec 767 1 422
= 765 1
= 17 1
= 128 1
+ 0 128
= 1 777
= 777 1
+ 0 439
spec 3 439 422
= 777 2
refl 567
law 783
subst 782 63 439 451 784
subst 779 780 439 781 785
subst 778 567 439 786 784
subst 776 439 567 787 451
= 1 128
refl 63
law 790
subst 789 63 5 422 791
subst 775 63 567 788 792
+ 5 0
add0 5
law 795
= 765 25
refl 771
law 798
subst 797 434 0 467 799
subst 774 794 5 796 800
subst 774 5 567 793 801
mp 772 773 802
intro 803
mp 769 770 804
intro 805
mp 764 422 806
intro 807
gen 808
mp 253 422 809
intro 810
dne 811
intro 812
gen 813
gen 814
mp 328 756 815
intro 816
= 671 537
imp 818 82
all 819
imp 820 82
imp 821 82
all 822
imp 823 82
+ 258 686
+ 120 688
= 825 826
imp 827 82
all 828
imp 829 82
imp 830 82
all 831
imp 832 82
v n8
* 834 5
+ 394 835
* 834 1
+ 258 837
= 836 838
imp 839 82
all 840
imp 841 82
imp 842 82
all 843
imp 844 82
* 105 17
* 685 846
+ 258 847
= 848 826
imp 849 82
all 850
imp 851 82
spec 843 62 422
* 394 62
+ 120 854
* 394 63
+ 105 856
= 855 857
spec 850 63 422
= 848 1
* 394 17
* 861 5
+ 120 862
* 685 105
* 864 17
+ 258 865
= 866 1
+ 258 861
= 868 1
= 671 1
* 861 1
+ 105 871
* 864 5
+ 120 873
= 874 1
* 17 394
* 1 876
+ 877 105
* 685 128
+ 120 879
= 1 880
= 880 1
+ 105 877
+ 1 120
= 121 884
spec 15 105 422
spec 885 877 886
= 880 121
= 879 1
* 394 439
* 685 461
= 891 1
* 1 861
* 5 864
= 894 52
* 1 685
= 688 896
spec 59 394 422
spec 897 17 898
refl 893
law 900
subst 895 861 876 899 901
* 1 394
* 903 17
* 5 685
* 905 1
* 5 688
= 906 907
spec 79 1 422
spec 78 394 909
spec 908 17 910
* 397 17
* 686 105
= 913 448
spec 897 1 898
refl 912
law 916
subst 914 397 903 915 917
= 1 913
* 686 1
* 685 52
= 920 921
* 835 1
* 834 52
= 923 924
all 925
spec 79 394 422
spec 926 1 927
spec 922 17 928
subst 919 912 890 929 917
subst 892 912 904 918 930
subst 892 904 893 911 931
subst 892 893 877 902 932
= 879 688
refl 856
law 935
subst 934 63 439 451 936
subst 889 890 877 933 937
refl 857
law 939
subst 888 856 877 938 940
subst 882 883 878 887 941
subst 881 857 878 942 940
= 874 121
= 873 1
* 876 1
* 105 685
* 947 5
= 948 1
* 17 903
* 105 905
= 951 1
* 439 394
* 461 1
* 5 219
= 954 955
spec 78 17 909
spec 956 394 957
* 63 394
* 128 685
= 960 896
refl 959
law 962
subst 961 63 439 451 963
= 1 960
* 128 1
* 105 52
= 966 967
* 292 1
* 120 52
= 969 970
all 971
spec 79 17 422
spec 972 1 973
spec 968 394 974
subst 965 959 950 975 963
subst 952 959 953 964 976
subst 952 953 877 958 977
* 17 397
* 105 686
= 980 219
refl 979
law 982
subst 981 397 903 915 983
* 947 1
* 105 688
= 985 986
spec 972 394 973
spec 987 1 988
subst 949 979 950 984 989
subst 949 950 877 978 990
= 873 57
refl 871
law 993
subst 992 861 876 899 994
subst 945 946 877 991 995
refl 872
law 997
subst 944 871 877 996 998
subst 875 883 878 887 999
subst 875 878 857 943 1000
+ 120 57
= 671 1002
= 1 864
refl 861
law 1005
subst 1004 861 258 422 1006
refl 262
law 1008
subst 1003 258 861 1007 1009
subst 870 872 857 1001 1010
subst 869 262 857 1011 422
+ 258 439
= 866 1013
refl 863
law 1015
subst 1014 861 258 422 1016
subst 867 260 857 1012 1017
* 5 876
+ 1019 120
= 1 866
+ 120 1019
+ 258 1
+ 1 258
= 1023 1024
spec 15 120 422
spec 1025 1019 1026
= 866 1023
= 865 1
* 876 5
* 947 17
= 1031 1
* 5 394
* 17 1033
* 17 685
* 105 1035
= 1036 1
* 5 17
* 1038 394
* 17 105
* 1040 1
* 17 219
= 1041 1042
all 968
spec 79 5 422
spec 1044 17 1045
spec 1043 394 1046
* 62 394
* 846 685
= 1049 896
spec 449 5 450
refl 1048
law 1052
subst 1050 62 1038 1051 1053
= 1 1049
* 846 1
* 105 63
= 1056 1057
spec 972 5 973
spec 1058 394 1059
subst 1055 1048 1034 1060 1053
subst 1037 1048 1039 1054 1061
subst 1037 1039 1019 1047 1062
* 17 395
* 685 17
* 105 1065
= 1066 219
spec 897 5 898
refl 1064
law 1069
subst 1067 395 1033 1068 1070
spec 987 5 988
subst 1032 1064 1034 1071 1072
subst 1032 1034 1019 1063 1073
= 865 439
refl 862
law 1076
subst 1075 861 876 899 1077
subst 1029 1030 1019 1074 1078
subst 1028 862 1019 1079 1016
subst 867 1022 1020 1027 1080
subst 1021 863 1020 1081 1016
= 848 1023
= 847 1
* 394 1038
* 685 1040
= 1086 1
* 5 861
* 17 864
= 1089 63
refl 1088
law 1091
subst 1090 861 876 899 1092
* 1033 17
* 1035 1
* 17 688
= 1095 1096
spec 1044 394 1045
spec 1097 17 1098
* 395 17
* 1065 105
= 1101 448
refl 1100
law 1103
subst 1102 395 1033 1068 1104
= 1 1101
* 1065 1
* 685 63
= 1107 1108
spec 926 5 927
spec 1109 17 1110
subst 1106 1100 1085 1111 1104
subst 1087 1100 1094 1105 1112
subst 1087 1094 1088 1099 1113
subst 1087 1088 1019 1093 1114
= 847 688
refl 854
law 1117
subst 1116 62 1038 1051 1118
subst 1084 1085 1019 1115 1119
refl 855
law 1121
subst 1083 854 1019 1120 1122
subst 860 1022 1020 1027 1123
subst 860 1020 863 1082 1124
subst 860 863 857 1018 1125
mp 858 859 1126
intro 1127
mp 852 853 1128
intro 1129
mp 845 422 1130
intro 1131
gen 1132
mp 265 422 1133
intro 1134
dne 1135
mp 833 422 1136
intro 1137
gen 1138
mp 268 422 1139
intro 1140
dne 1141
mp 824 422 1142
intro 1143
gen 1144
mp 318 422 1145
intro 1146
dne 1147
intro 1148
intro 1149
gen 1150
gen 1151
gen 1152
gen 1153
mp 325 817 1154
intro 1155
= 671 713
imp 1157 82
all 1158
imp 1159 82
imp 1160 82
all 1161
imp 1162 82
spec 1161 1 422
= 295 293
spec 661 5 422
* 258 17
+ 120 1167
= 1 1168
refl 293
law 1170
subst 1169 293 295 422 1171
mp 1165 1166 1172
intro 1173
mp 663 1164 1174
intro 1175
mp 1163 422 1176
intro 1177
gen 1178
mp 298 422 1179
intro 1180
dne 1181
mp 666 422 1182
intro 1183
gen 1184
mp 301 422 1185
intro 1186
dne 1187
intro 1188
gen 1189
gen 1190
gen 1191
mp 315 1156 1192
intro 1193
= 705 537
imp 1195 82
all 1196
imp 1197 82
imp 1198 82
all 1199
imp 1200 82
+ 394 686
= 1202 826
imp 1203 82
all 1204
imp 1205 82
imp 1206 82
all 1207
imp 1208 82
+ 685 835
= 1210 838
imp 1211 82
all 1212
imp 1213 82
imp 1214 82
all 1215
imp 1216 82
v n9
* 1218 5
+ 834 1219
* 1218 1
+ 394 1221
= 1220 1222
imp 1223 82
all 1224
imp 1225 82
imp 1226 82
all 1227
imp 1228 82
+ 120 17
* 834 1230
+ 685 1231
= 1232 838
imp 1233 82
all 1234
imp 1235 82
spec 1227 139 422
* 685 139
+ 394 1238
* 685 25
+ 120 1240
= 1239 1241
spec 1234 25 422
= 1232 1
+ 394 864
+ 1245 686
* 834 120
+ 685 1247
* 834 17
+ 1248 1249
= 1250 1
+ 258 1065
+ 1252 686
* 834 105
+ 394 1254
+ 1255 1249
= 1256 1
+ 825 1065
+ 394 1249
+ 1259 1254
= 1260 1
+ 826 1065
+ 258 835
+ 1263 1254
= 1264 1
+ 1035 120
+ 896 1266
* 834 139
+ 258 1268
= 1 1269
= 1269 1
+ 896 1035
+ 120 1272
* 5 834
* 105 834
+ 1274 1275
+ 258 1276
= 1277 1
+ 120 1035
+ 896 1279
+ 258 1275
+ 1274 1281
+ 1274 1
= 1282 1283
spec 1025 1035 1026
refl 1280
law 1286
subst 1284 1279 1266 1285 1287
+ 258 1283
+ 1274 1023
= 1289 1290
+ 394 8
+ 394 1
+ 5 1293
= 1292 1294
all 1295
spec 34 120 422
spec 1296 896 1297
spec 1291 1035 1298
subst 1278 1280 1267 1288 1299
= 1269 1023
= 1268 1
* 685 42
+ 5 105
* 834 1304
= 1305 1
+ 688 1065
+ 835 1254
= 1308 1
+ 896 1065
+ 1274 1254
= 1311 1283
* 1 834
= 837 1313
spec 59 685 422
spec 1314 17 1315
refl 1310
law 1317
subst 1312 1065 1035 1316 1318
+ 1 1254
= 1308 1320
spec 1314 1 1315
refl 1307
law 1323
subst 1321 688 896 1322 1324
subst 1309 1310 1272 1319 1325
* 834 8
+ 835 837
= 1327 1328
* 1218 8
+ 1219 1221
= 1330 1331
all 1332
spec 67 685 422
spec 1333 1 1334
spec 1329 17 1335
subst 1306 1307 1272 1326 1336
= 1268 837
+ 1 105
= 106 1339
spec 15 17 422
spec 1340 1 1341
refl 1240
law 1343
subst 1338 25 42 1342 1344
subst 1302 1303 1272 1337 1345
refl 1241
law 1347
subst 1301 1240 1272 1346 1348
subst 1271 1273 1267 1300 1349
subst 1270 1241 1267 1350 1348
+ 896 120
+ 1352 1035
+ 1274 258
+ 1354 1275
= 1355 1
+ 1354 1
= 1357 1290
* 17 1218
+ 1359 5
+ 1360 1
+ 1359 8
= 1361 1362
all 1363
spec 23 896 422
spec 1364 120 1365
spec 1358 1035 1366
subst 1356 1280 1267 1288 1367
+ 1352 1065
+ 1354 1254
= 1370 1357
refl 1369
law 1372
subst 1371 1065 1035 1316 1373
= 1264 1320
= 1263 1
+ 120 896
spec 1025 896 1026
= 1263 1023
refl 826
law 1380
subst 1379 688 896 1322 1381
subst 1376 1377 1352 1378 1382
refl 1262
law 1384
subst 1375 826 1352 1383 1385
subst 1265 1369 1353 1374 1386
subst 1265 1353 1267 1368 1387
subst 1265 1267 1241 1351 1388
= 1260 1320
refl 1258
law 1391
subst 1390 825 826 422 1392
subst 1261 1262 1241 1389 1393
+ 1035 258
+ 905 1395
= 1 1260
+ 905 258
+ 1398 1035
* 17 834
+ 1400 394
+ 1401 1275
= 1402 1
+ 258 1035
+ 905 1404
+ 394 1275
+ 1400 1406
+ 1400 1
= 1407 1408
+ 1 394
= 1293 1410
spec 15 258 422
spec 1411 1035 1412
refl 1405
law 1414
subst 1409 1404 1395 1413 1415
+ 1401 1
+ 1400 1293
= 1417 1418
* 105 1218
+ 1420 5
+ 1421 1
+ 1420 8
= 1422 1423
all 1424
spec 23 905 422
spec 1425 258 1426
spec 1419 1035 1427
subst 1403 1405 1396 1416 1428
+ 1398 1065
+ 1401 1254
= 1431 1417
refl 1430
law 1433
subst 1432 1065 1035 1316 1434
= 1259 1
+ 258 905
spec 1411 905 1412
= 1259 1293
spec 1314 5 1315
refl 825
law 1441
subst 1439 686 905 1440 1442
subst 1436 1437 1398 1438 1443
subst 1390 825 1398 1444 1392
subst 1261 1430 1399 1435 1445
subst 1261 1399 1396 1429 1446
subst 1397 1258 1396 1447 1392
+ 1395 905
+ 1275 394
+ 1450 1400
= 1451 1
+ 1035 1398
+ 1275 1408
+ 1275 1
+ 1400 1455
= 1454 1456
* 120 1218
+ 1458 8
+ 1458 1
+ 5 1460
= 1459 1461
all 1462
spec 34 1035 422
spec 1463 905 1464
spec 1457 258 1465
+ 1035 1437
+ 394 1400
+ 1275 1468
= 1469 1455
refl 1467
law 1471
subst 1470 1437 1398 1438 1472
+ 1450 1
+ 1275 1293
= 1474 1475
+ 1458 5
+ 1477 1
= 1478 1459
all 1479
spec 23 1035 422
spec 1480 258 1481
spec 1476 905 1482
subst 1452 1467 1453 1473 1483
subst 1452 1453 1396 1466 1484
+ 1395 686
+ 1450 1249
= 1487 1474
refl 1486
law 1489
subst 1488 686 905 1440 1490
+ 1 1249
= 1256 1492
= 1255 1
= 1255 1293
refl 1252
law 1496
subst 1495 1065 1035 1316 1497
subst 1494 1404 1395 1413 1498
refl 1253
law 1500
subst 1493 1252 1395 1499 1501
subst 1257 1486 1449 1491 1502
subst 1257 1449 1396 1485 1503
subst 1257 1396 1258 1448 1504
subst 1257 1258 1241 1394 1505
= 1250 1492
refl 1246
law 1508
subst 1507 1245 1252 422 1509
subst 1251 1253 1241 1506 1510
+ 947 394
+ 905 1512
= 1 1250
+ 1512 905
* 120 834
+ 1516 685
+ 1517 1400
= 1518 1
+ 905 394
+ 947 1520
+ 1516 1408
+ 1516 1
+ 1400 1523
= 1522 1524
* 258 1218
+ 1526 8
+ 1526 1
+ 5 1528
= 1527 1529
all 1530
spec 34 947 422
spec 1531 905 1532
spec 1525 394 1533
+ 394 905
+ 947 1535
+ 685 1400
+ 1516 1537
= 1538 1523
+ 685 1
+ 1 685
= 1540 1541
spec 15 394 422
spec 1542 905 1543
refl 1536
law 1545
subst 1539 1535 1520 1544 1546
+ 1517 1
+ 1516 1540
= 1548 1549
+ 1526 5
+ 1551 1
= 1552 1527
all 1553
spec 23 947 422
spec 1554 394 1555
spec 1550 905 1556
subst 1519 1536 1521 1547 1557
subst 1519 1521 1513 1534 1558
+ 1512 686
+ 1517 1249
= 1561 1548
refl 1560
law 1563
subst 1562 686 905 1440 1564
= 1248 1
+ 394 947
spec 1542 947 1543
= 1248 1540
spec 1314 105 1315
refl 1245
law 1571
subst 1569 864 947 1570 1572
subst 1566 1567 1512 1568 1573
subst 1507 1245 1512 1574 1509
subst 1251 1560 1515 1565 1575
subst 1251 1515 1513 1559 1576
subst 1514 1246 1513 1577 1509
+ 905 947
+ 394 1579
+ 1400 1516
+ 685 1581
= 1582 1
+ 905 1567
+ 685 1516
+ 1400 1585
= 1586 1408
refl 1584
law 1588
subst 1587 1567 1512 1568 1589
+ 685 1408
+ 1400 1540
= 1591 1592
+ 834 8
+ 834 1
+ 5 1595
= 1594 1596
all 1597
spec 34 394 422
spec 1598 905 1599
spec 1593 947 1600
subst 1583 1584 1513 1590 1601
= 1232 1540
= 1231 1
* 685 1304
+ 17 120
* 834 1606
= 1607 1
+ 686 864
+ 1249 1247
= 1610 1
+ 905 864
+ 1400 1247
= 1613 1408
refl 1612
law 1615
subst 1614 864 947 1570 1616
+ 1 1247
= 1610 1618
refl 1609
law 1620
subst 1619 686 905 1440 1621
subst 1611 1612 1579 1617 1622
* 834 25
+ 1249 837
= 1624 1625
spec 1333 5 1334
spec 1626 105 1627
subst 1608 1609 1579 1623 1628
= 1231 837
spec 885 5 886
refl 1238
law 1632
subst 1630 139 1304 1631 1633
subst 1604 1605 1579 1629 1634
refl 1239
law 1636
subst 1603 1238 1579 1635 1637
subst 1244 1580 1513 1602 1638
subst 1244 1513 1246 1578 1639
subst 1244 1246 1241 1511 1640
mp 1242 1243 1641
intro 1642
mp 1236 1237 1643
intro 1644
mp 1229 422 1645
intro 1646
gen 1647
mp 829 422 1648
intro 1649
dne 1650
mp 1217 422 1651
intro 1652
gen 1653
mp 832 422 1654
intro 1655
dne 1656
mp 1209 422 1657
intro 1658
gen 1659
mp 265 422 1660
intro 1661
dne 1662
mp 1201 422 1663
intro 1664
gen 1665
mp 268 422 1666
intro 1667
dne 1668
intro 1669
intro 1670
gen 1671
gen 1672
gen 1673
gen 1674
mp 291 1194 1675
intro 1676
= 294 356
imp 1678 82
all 1679
imp 1680 82
= 294 126
imp 1682 82
all 1683
imp 1684 82
= 261 5
imp 1686 82
all 1687
imp 1688 82
+ 120 5
= 261 1690
imp 1691 82
all 1692
imp 1693 82
= 261 120
imp 1695 82
all 1696
imp 1697 82
imp 1694 1698
imp 1689 1699
= 397 5
imp 1701 82
all 1702
imp 1703 82
= 397 18
imp 1705 82
all 1706
imp 1707 82
= 397 17
imp 1709 82
all 1710
imp 1711 82
imp 1708 1712
imp 1704 1713
all 1714
spec 240 105 422
spec 1715 17 1716
spec 1700 128 1717
= 128 128
spec 1683 5 422
refl 128
law 1721
mp 1719 1720 1722
intro 1723
mp 1685 1718 1724
= 219 242
spec 1679 1 422
= 292 1
= 1 356
refl 242
law 1730
subst 1729 242 243 422 1731
+ 0 292
= 1 1733
= 1733 1
+ 0 448
spec 3 448 422
= 1733 2
* 1 120
= 294 1739
spec 59 105 422
spec 1740 1 1741
refl 243
law 1743
subst 1738 219 448 1742 1744
subst 1735 1736 448 1737 1745
subst 1734 243 448 1746 1744
subst 1728 448 243 1747 1742
subst 1728 243 242 1732 1748
mp 1726 1727 1749
intro 1750
mp 1681 1725 1751
mp 319 422 1752
intro 1753
gen 1754
mp 246 422 1755
intro 1756
dne 1757
mp 223 422 1758
intro 1759
gen 1760
mp 249 422 1761
intro 1762
dne 1763
intro 1764
gen 1765
gen 1766
mp 257 1677 1767
intro 1768
+ 5 17
= 219 1770
imp 1771 82
all 1772
imp 1773 82
= 294 17
imp 1775 82
all 1776
imp 1777 82
= 294 18
imp 1779 82
all 1780
imp 1781 82
= 294 5
imp 1783 82
all 1784
imp 1785 82
imp 1782 1786
imp 1778 1787
= 261 17
imp 1789 82
all 1790
imp 1791 82
= 261 18
imp 1793 82
all 1794
imp 1795 82
imp 1796 1689
imp 1792 1797
all 1798
spec 235 17 422
spec 1799 1 1800
spec 1788 5 1801
mp 231 1802 422
spec 444 1 445
subst 1786 8 13 1804 422
mp 1774 1803 1805
intro 1806
intro 1807
gen 1808
gen 1809
gen 1810
mp 241 1769 1811
intro 1812
+ 105 17
= 294 1814
imp 1815 82
all 1816
= 261 105
imp 1818 82
all 1819
imp 1820 82
+ 120 105
+ 1822 1
= 1823 120
imp 1824 82
all 1825
imp 1826 82
= 17 0
= 1 105
refl 17
law 1830
subst 1829 17 0 422 1831
spec 85 120 422
subst 1704 0 17 1832 1833
intro 1834
= 106 0
imp 1836 82
all 1837
imp 1838 82
spec 217 17 422
+ 105 120
+ 1841 1
+ 0 120
= 1842 1843
imp 1844 82
all 1845
imp 1846 82
+ 1690 1
+ 0 5
= 1848 1849
imp 1850 82
all 1851
imp 1852 82
= 121 0
imp 1854 82
all 1855
imp 1856 82
imp 1853 1857
+ 258 5
+ 1859 1
= 1860 18
imp 1861 82
all 1862
imp 1863 82
= 1023 17
imp 1865 82
all 1866
imp 1867 82
imp 1864 1868
all 1869
spec 147 17 422
spec 1870 0 1871
spec 1858 105 1872
= 1823 1843
imp 1874 82
all 1875
imp 1876 82
= 1842 1822
imp 1878 82
all 1879
imp 1880 82
+ 120 258
+ 1882 1
+ 258 120
= 1883 1884
imp 1885 82
all 1886
imp 1887 82
+ 1884 1
= 1889 5
imp 1890 82
all 1891
imp 1892 82
= 1883 5
imp 1894 82
all 1895
imp 1896 82
imp 1893 1897
imp 1888 1898
+ 0 105
+ 258 394
+ 1901 1
= 1902 17
imp 1903 82
all 1904
imp 1905 82
= 1902 5
imp 1907 82
all 1908
imp 1909 82
imp 101 1910
imp 1906 1911
all 1912
+ 17 105
spec 118 1914 422
spec 1913 1814 1915
spec 1899 1900 1916
= 1914 1814
= 1841 1
imp 1919 1897
spec 103 1914 422
spec 1920 1814 1921
= 1 1822
spec 885 17 886
refl 1814
law 1925
subst 1923 1814 1914 1924 1926
mp 1918 1922 1927
mp 1881 1917 1928
= 121 1843
imp 1930 82
all 1931
imp 1932 82
= 1889 258
imp 1934 82
all 1935
imp 1936 82
= 1023 5
imp 1938 82
all 1939
imp 1940 82
imp 1941 1893
imp 1937 1942
+ 394 258
+ 1944 1
= 1945 17
imp 1946 82
all 1947
imp 1948 82
= 1945 5
imp 1950 82
all 1951
imp 1952 82
imp 101 1953
imp 1949 1954
all 1955
spec 118 1814 422
spec 1956 105 1957
spec 1943 1900 1958
mp 1827 1959 422
= 105 1900
= 120 1
imp 1962 1941
spec 103 105 422
spec 1963 1900 1964
= 1 1843
spec 3 105 422
refl 1900
law 1968
subst 1966 1900 105 1967 1969
mp 1961 1965 1970
mp 1933 1960 1971
mp 1877 1929 1972
mp 1847 1873 1973
mp 1839 1840 1974
mp 1828 1835 1975
intro 1976
+ 259 1
= 1978 120
imp 1979 82
all 1980
imp 1981 82
= 1823 259
imp 1983 82
all 1984
imp 1985 82
= 1889 861
imp 1987 82
all 1988
imp 1989 82
+ 861 1
= 1991 5
imp 1992 82
all 1993
imp 1994 82
imp 1995 1893
imp 1990 1996
spec 1956 294 1957
spec 1997 105 1998
= 1814 294
= 1822 1
imp 2001 1893
spec 103 1814 422
spec 2002 294 2003
= 1 259
refl 294
law 2006
subst 2005 294 1814 422 2007
mp 2000 2004 2008
mp 1986 1999 2009
+ 1167 1
= 2011 120
imp 2012 82
all 2013
imp 2014 82
= 1978 1167
imp 2016 82
all 2017
imp 2018 82
* 394 105
= 1991 2020
imp 2021 82
all 2022
imp 2023 82
+ 2020 1
= 2025 5
imp 2026 82
all 2027
imp 2028 82
imp 2029 1995
imp 2024 2030
+ 864 1
= 2032 17
imp 2033 82
all 2034
imp 2035 82
= 2032 5
imp 2037 82
all 2038
imp 2039 82
imp 101 2040
imp 2036 2041
all 2042
spec 118 294 422
spec 2043 292 2044
spec 2031 105 2045
= 1023 258
imp 2047 82
all 2048
imp 2049 82
= 1293 394
imp 2051 82
all 2052
imp 2053 82
= 1991 395
imp 2055 82
all 2056
imp 2057 82
imp 101 2058
imp 2054 2059
= 1540 685
imp 2061 82
all 2062
imp 2063 82
+ 1065 1
= 2065 686
imp 2066 82
all 2067
imp 2068 82
imp 101 2069
imp 2064 2070
all 2071
= 1595 105
imp 2073 82
all 2074
imp 2075 82
+ 1249 1
= 2077 128
imp 2078 82
all 2079
imp 2080 82
imp 101 2081
imp 2076 2082
all 2083
all 2084
spec 137 120 422
spec 2085 120 2086
spec 2072 1 2087
spec 2060 5 2088
spec 90 120 422
mp 2050 2089 2090
imp 114 82
= 8 105
imp 2093 82
all 2094
imp 2095 82
imp 2092 2096
spec 179 5 422
spec 2097 1 2098
mp 173 2099 422
mp 177 2091 2100
mp 2019 2046 2101
= 292 105
= 1167 1
imp 2104 2029
spec 103 292 422
spec 2105 105 2106
mp 2103 2107 422
mp 2015 2102 2108
mp 1982 2010 2109
mp 1827 1977 2110
mp 1821 422 2111
intro 2112
= 397 120
imp 2114 82
all 2115
imp 2116 82
spec 2115 1 422
= 527 1822
+ 1 395
= 2120 884
= 395 120
imp 2121 2122
+ 1 1065
= 2124 13
= 1065 5
imp 2125 2126
all 2127
spec 46 261 422
spec 2128 105 2129
spec 2123 120 2130
= 705 1
+ 1167 261
+ 2020 395
= 2134 1
* 258 25
* 394 139
= 2137 1
= 2137 397
refl 2136
law 2140
subst 2139 25 5 422 2141
subst 2138 259 1822 422 2142
= 1 2137
* 394 106
+ 2020 397
= 2145 2146
* 685 8
+ 686 688
= 2148 2149
all 2150
spec 67 258 422
spec 2151 17 2152
spec 2147 1 2153
subst 2144 2136 2133 2154 2141
subst 2135 2136 1822 2143 2155
= 705 2120
= 1 2020
refl 1167
law 2159
subst 2158 1167 120 422 2160
refl 527
law 2162
subst 2157 120 1167 2161 2163
subst 2132 2133 1822 2156 2164
mp 2119 2131 2165
mp 1818 2118 2166
intro 2167
mp 2117 422 2168
intro 2169
gen 2170
mp 100 422 2171
intro 2172
dne 2173
mp 1821 422 2174
intro 2175
mp 173 2113 2176
intro 2177
dne 2178
mp 1821 422 2179
intro 2180
gen 2181
mp 1817 422 2182
intro 2183
dne 2184
mp 1778 422 2185
intro 2186
gen 2187
mp 222 422 2188
intro 2189
dne 2190
intro 2191
intro 2192
gen 2193
gen 2194
gen 2195
mp 236 1813 2196
intro 2197
spec 192 1 422
spec 191 0 2199
mp 216 2200 422
spec 95 1 422
mp 95 2201 2202
intro 2203
gen 2204
mp 218 2198 2205
intro 2206
spec 343 1 422
mp 197 2208 422
mp 201 2209 422
intro 2210
intro 2211
gen 2212
intro 2213
gen 2214
gen 2215
mp 212 2207 2216
intro 2217
= 150 17
imp 2219 82
all 2220
imp 2221 82
spec 162 5 422
s 105
+ 2224 1
= 2225 17
imp 2226 82
all 2227
imp 2228 82
= 2225 5
imp 2230 82
all 2231
imp 2232 82
imp 101 2233
imp 2229 2234
s 120
+ 2236 1
= 2237 17
imp 2238 82
all 2239
imp 2240 82
= 2237 5
imp 2242 82
all 2243
imp 2244 82
imp 101 2245
imp 2241 2246
all 2247
spec 118 6 422
spec 2248 1 2249
spec 2235 5 2250
imp 775 82
imp 2252 2233
imp 114 2253
spec 188 5 422
spec 2254 1 2255
mp 101 2256 422
mp 181 2257 422
mp 185 2251 2258
mp 177 2259 422
mp 2222 2223 2260
intro 2261
dne 2262
intro 2263
intro 2264
gen 2265
gen 2266
mp 193 2218 2267
intro 2268
spec 171 1 422
mp 165 2270 422
= 2237 105
imp 2272 82
all 2273
imp 2274 82
spec 2273 1 422
+ 2236 5
= 2277 1
= 1 1230
refl 139
law 2280
subst 2279 139 17 422 2281
subst 1829 17 139 2282 1831
= 2277 121
= 1 17
refl 5
law 2286
subst 2285 5 166 422 2287
+ 202 1339
+ 105 166
+ 120 6
= 1 2291
= 2291 1
+ 202 1
+ 105 2294
+ 202 5
+ 120 2296
= 2297 1
+ 202 106
+ 202 1690
= 2300 2294
spec 885 1 886
refl 2299
law 2303
subst 2301 106 1339 2302 2304
+ 120 2294
+ 202 121
= 2306 2307
+ 258 8
+ 5 1023
= 2309 2310
all 2311
spec 34 105 422
spec 2312 202 2313
spec 2308 1 2314
subst 2298 2299 2289 2305 2315
= 2291 121
= 6 1
+ 1 202
spec 15 1 422
spec 14 202 2320
+ 5 202
= 1 2322
= 2322 1
+ 1 0
s 2325
s 794
= 2327 166
add0 1
law 2329
refl 2326
law 2331
subst 2328 2325 1 2330 2332
addS 1 0
law 2334
subst 2324 2326 166 2333 2335
refl 2319
law 2337
subst 2323 2319 166 2336 2338
subst 2318 2319 2294 2321 2339
refl 2290
law 2341
subst 2317 166 2294 2340 2342
subst 2293 2295 2289 2316 2343
subst 2292 2290 2289 2344 2342
+ 202 105
+ 2346 1
+ 202 120
+ 2348 5
= 2349 1
+ 2348 1
= 2351 2307
+ 2296 1
+ 202 8
= 2353 2354
all 2355
spec 23 202 422
spec 2356 105 2357
spec 2352 1 2358
subst 2350 2299 2289 2305 2359
= 2277 13
= 2236 1
+ 105 202
spec 885 202 886
+ 120 202
= 1 2365
= 2365 1
+ 105 0
s 2368
+ 120 0
s 2370
= 2371 166
add0 105
law 2373
refl 2369
law 2375
subst 2372 2368 105 2374 2376
addS 105 0
law 2378
subst 2367 2369 2224 2377 2379
refl 2363
law 2381
subst 2366 2363 2224 2380 2382
subst 2362 2363 2346 2364 2383
refl 2225
law 2385
subst 2361 2224 2346 2384 2386
subst 2278 2347 2289 2360 2387
subst 2278 2289 2290 2345 2388
subst 2284 166 5 2288 2389
subst 2278 139 17 2283 2390
mp 2226 2276 2391
intro 2392
mp 2275 422 2393
intro 2394
gen 2395
mp 169 2271 2396
intro 2397
dne 2398
mp 2229 422 2399
intro 2400
= 105 1
= 105 106
= 1 5
refl 1
law 2405
subst 2404 1 0 422 2406
= 1 2368
+ 17 0
add0 17
law 2410
refl 2409
law 2412
subst 2408 2409 17 2411 2413
subst 2403 0 1 2407 2414
subst 2402 25 5 422 2415
mp 37 422 2416
intro 2417
dne 2418
mp 2229 422 2419
intro 2420
mp 165 2401 2421
intro 2422
dne 2423
mp 2229 422 2424
intro 2425
gen 2426
mp 100 422 2427
intro 2428
dne 2429
intro 2430
intro 2431
gen 2432
gen 2433
mp 189 2269 2434
intro 2435
imp 185 82
= 8 149
imp 2438 82
all 2439
imp 2440 82
imp 2437 2441
all 2442
imp 179 2443
all 2444
imp 95 82
imp 2446 216
all 2447
ind 179
mp 95 422 2202
intro 2450
dne 2451
intro 2452
gen 2453
mp 2448 2449 2454
= 25 2224
imp 2456 82
all 2457
imp 2458 82
= 8 2236
imp 2460 82
all 2461
imp 2462 82
spec 156 1 422
spec 155 17 2464
= 121 5
imp 2466 82
all 2467
imp 2468 82
imp 2469 82
= 8 120
imp 2471 82
all 2472
imp 2473 82
imp 2470 2474
spec 2475 1 422
= 2237 6
imp 2477 82
all 2478
imp 2479 82
imp 2469 2480
spec 156 17 422
spec 2481 1 2482
mp 114 2483 422
subst 2245 166 5 2288 2484
mp 2229 422 2485
intro 2486
mp 2092 2476 2487
mp 2096 2465 2488
subst 2463 166 5 2288 2489
mp 2459 422 2490
intro 2491
gen 2492
mp 169 2271 2493
intro 2494
dne 2495
mp 2441 422 2496
intro 2497
= 8 2224
imp 2499 82
all 2500
imp 2501 82
spec 95 6 422
subst 2502 0 1 2407 2503
mp 2441 422 2504
intro 2505
mp 165 2498 2506
intro 2507
dne 2508
intro 2509
gen 2510
intro 2511
gen 2512
mp 2445 2455 2513
mp 180 2436 2514
intro 2515
= 166 0
imp 2517 82
= 6 166
imp 2519 82
all 2520
imp 2521 82
imp 2518 2522
imp 171 2523
all 2524
= 0 0
imp 2526 82
= 0 166
imp 2528 82
all 2529
imp 2530 82
imp 2527 2531
ind 171
refl 0
law 2534
mp 2526 422 2535
intro 2536
dne 2537
intro 2538
mp 2532 2533 2539
= 166 166
spec 2520 1 422
refl 166
law 2543
mp 2541 2542 2544
intro 2545
intro 2546
intro 2547
gen 2548
mp 2525 2540 2549
mp 172 2516 2550
intro 2551
nz 1
law 2553
+ 5 166
= 2555 794
+ 1 6
= 2557 2325
= 6 0
imp 2558 2559
+ 1 149
= 2561 13
= 149 5
imp 2562 2563
all 2564
spec 46 166 422
spec 2565 0 2566
spec 2560 5 2567
+ 17 6
= 2569 1
+ 149 5
= 2571 1
= 1 2409
refl 794
law 2574
subst 2573 794 5 796 2575
subst 2572 5 794 2576 422
+ 202 13
= 1 2571
+ 202 17
+ 2580 5
= 2581 1
+ 202 18
= 2583 2294
refl 2354
law 2585
subst 2584 8 13 1804 2586
+ 2580 1
+ 202 25
= 2588 2589
spec 2356 5 2357
spec 2590 1 2591
subst 2582 2354 2578 2587 2592
= 2571 13
= 149 1
spec 444 202 445
+ 17 202
= 1 2597
= 2597 1
s 2409
= 2600 166
refl 2327
law 2602
subst 2601 794 5 796 2603
addS 5 0
law 2605
subst 2599 2327 6 2604 2606
refl 2322
law 2608
subst 2598 2322 6 2607 2609
subst 2595 2322 2296 2596 2610
refl 7
law 2612
subst 2594 6 2296 2611 2613
subst 2572 2353 2578 2593 2614
subst 2579 7 2578 2615 2613
+ 5 2294
+ 17 2296
= 2618 1
+ 17 2294
= 2620 2589
+ 105 8
+ 5 106
= 2622 2623
all 2624
spec 34 5 422
spec 2625 202 2626
spec 2621 1 2627
subst 2619 2354 2578 2587 2628
= 2569 25
refl 2555
law 2631
subst 2630 166 2294 2340 2632
subst 2570 2617 2578 2629 2633
subst 2570 2578 7 2616 2634
subst 2570 7 794 2577 2635
mp 2556 2568 2636
mp 2517 2554 2637
mp 82 422 2638
intro 2639
gen 2640
mp 160 422 2641
intro 2642
dne 2643
intro 2644
gen 2645
mp 163 2552 2646
intro 2647
= 2225 149
imp 2649 82
all 2650
imp 2651 82
spec 2650 1 422
+ 2224 5
= 2654 166
= 1 139
refl 25
law 2657
subst 2656 25 5 422 2658
subst 2285 5 25 2659 2287
= 2654 1
+ 202 42
s 25
s 139
= 1 2664
= 2664 1
+ 42 202
+ 1304 202
= 2668 1
+ 1 2580
= 2617 2354
spec 34 1 422
spec 33 202 2672
spec 2671 17 2673
+ 1 2597
+ 5 2363
= 2676 8
spec 1340 202 1341
refl 2675
law 2679
subst 2677 2597 2580 2678 2680
+ 1304 1
= 2682 2623
spec 23 1 422
spec 22 17 2684
spec 2683 202 2685
subst 2669 2675 2670 2681 2686
subst 2669 2670 2662 2674 2687
s 42
= 1 2668
+ 42 0
s 2691
+ 1304 0
s 2693
= 2694 166
add0 42
law 2696
refl 2692
law 2698
subst 2695 2691 42 2697 2699
addS 42 0
law 2701
subst 2669 2692 2689 2700 2702
refl 2667
law 2704
subst 2690 2667 2689 2703 2705
= 2664 166
refl 2663
law 2708
subst 2707 25 42 1342 2709
subst 2666 2689 2667 2706 2710
subst 2666 2667 2662 2688 2711
subst 2665 2663 2662 2712 2709
+ 2346 5
= 2714 1
+ 202 139
= 2716 2294
refl 2589
law 2718
subst 2717 25 42 1342 2719
= 2347 2299
spec 2356 17 2357
spec 2721 1 2722
subst 2715 2589 2662 2720 2723
= 2654 13
= 2224 1
= 1 2363
= 2363 1
= 2369 166
refl 2600
law 2730
subst 2729 2409 17 2411 2731
addS 17 0
law 2733
subst 2728 2600 149 2732 2734
refl 2597
law 2736
subst 2727 2597 149 2735 2737
subst 2726 2597 2580 2678 2738
refl 150
law 2740
subst 2725 149 2580 2739 2741
subst 2661 2588 2662 2724 2742
subst 2661 2662 2663 2713 2743
subst 2655 25 5 2660 2744
mp 151 2653 2745
intro 2746
mp 2652 422 2747
intro 2748
gen 2749
mp 100 422 2750
intro 2751
dne 2752
intro 2753
gen 2754
gen 2755
mp 157 2648 2756
intro 2757
spec 123 1 422
+ 106 5
= 2760 18
= 1848 106
= 1690 105
imp 2762 2763
+ 258 17
+ 2765 1
= 2766 8
= 2765 5
imp 2767 2768
all 2769
spec 40 106 422
spec 2770 17 2771
spec 2764 5 2772
+ 1690 17
= 2774 1
+ 1 1304
+ 1230 5
= 1 2777
= 2777 1
+ 1606 5
= 2780 1
+ 5 1339
spec 2625 1 2626
spec 32 105 2783
+ 17 1690
= 2785 25
refl 2623
law 2787
subst 2786 106 1339 2302 2788
+ 1606 1
+ 17 121
= 2790 2791
= 140 2622
all 2793
spec 23 5 422
spec 2794 105 2795
spec 2792 1 2796
subst 2781 2623 2782 2789 2797
subst 2781 2782 2776 2784 2798
= 2777 13
refl 140
law 2801
subst 2800 139 1304 1631 2802
subst 2779 2682 2776 2799 2803
subst 2778 140 2776 2804 2802
+ 1339 5
+ 5 120
+ 2807 17
= 2808 1
+ 1 139
+ 5 1230
= 2811 8
refl 2810
law 2813
subst 2812 139 1304 1631 2814
+ 2807 1
+ 5 121
= 2816 2817
spec 22 105 2684
spec 2818 5 2819
subst 2809 2810 2776 2815 2820
= 2774 42
refl 2760
law 2823
subst 2822 106 1339 2302 2824
subst 2775 2806 2776 2821 2825
subst 2775 2776 140 2805 2826
subst 2775 140 18 422 2827
mp 2761 2773 2828
mp 107 2759 2829
intro 2830
mp 125 422 2831
intro 2832
gen 2833
mp 143 422 2834
intro 2835
dne 2836
intro 2837
gen 2838
gen 2839
gen 2840
mp 148 2758 2841
intro 2842
+ 365 1
= 2844 126
imp 2845 82
all 2846
imp 2847 82
* 394 120
+ 2849 1
= 2850 365
imp 2851 82
all 2852
imp 2853 82
+ 461 294
+ 365 2855
= 2856 126
spec 2852 2855 422
* 17 120
+ 2859 57
+ 2849 2860
= 2861 448
= 1 258
+ 394 17
= 1 2864
refl 1859
law 2866
subst 2865 1859 120 422 2867
refl 120
law 2869
subst 2863 120 1859 2868 2870
* 2864 5
+ 2859 2872
+ 2849 2873
* 2864 1
= 2874 2875
= 1 1690
refl 106
law 2878
subst 2877 106 17 422 2879
subst 1829 17 106 2880 1831
= 2874 1
* 1 258
* 105 258
+ 461 2884
+ 2883 2885
+ 57 2886
* 1859 106
* 2864 1690
= 1 2889
= 2889 1
+ 5 258
* 2892 1339
+ 17 394
* 2894 2807
= 2895 1
+ 57 461
+ 2883 2884
+ 2897 2898
+ 1038 2859
* 120 394
+ 1033 2901
+ 2900 2902
= 2903 1
+ 461 2898
+ 57 2905
+ 2859 2902
+ 1038 2907
+ 1038 1
= 2908 2909
+ 1033 1
+ 2859 2911
+ 2859 1
+ 1033 2913
= 2912 2914
+ 2884 8
+ 2884 1
+ 5 2917
= 2916 2918
all 2919
spec 34 461 422
spec 2920 2883 2921
spec 2915 2884 2922
refl 2906
law 2924
subst 2910 2905 2886 2923 2925
+ 2900 1
+ 1038 2913
= 2927 2928
+ 1040 5
+ 2930 1
+ 1040 8
= 2931 2932
all 2933
spec 23 57 422
spec 2934 461 2935
spec 2929 2898 2936
subst 2904 2906 2887 2926 2937
* 5 1339
* 258 1339
+ 2939 2940
* 17 2807
* 394 2807
+ 2942 2943
= 2944 1
+ 2897 2940
+ 2900 2943
= 2947 2927
= 2943 1
+ 261 365
+ 395 2849
= 2951 1
+ 2883 365
+ 1033 2849
= 2954 2911
= 397 903
spec 59 258 422
spec 2956 105 2957
refl 2953
law 2959
subst 2955 365 2884 2958 2960
+ 1 2849
= 2951 2962
spec 2956 1 2957
refl 2950
law 2965
subst 2963 261 2883 2964 2966
subst 2952 2953 2898 2961 2967
* 394 8
+ 395 397
= 2969 2970
spec 2151 1 2152
spec 2971 105 2972
subst 2949 2950 2898 2968 2973
refl 2946
law 2975
subst 2948 2940 2898 2974 2976
+ 1 2943
= 2944 2978
= 2942 1
+ 52 461
+ 62 2859
+ 1 2859
= 2982 2983
= 63 439
spec 59 5 422
spec 2985 1 2986
refl 2981
law 2988
subst 2984 52 57 2987 2989
* 105 8
+ 128 219
= 2991 2992
all 2993
spec 67 5 422
spec 2994 1 2995
spec 65 105 2996
subst 2980 2981 2897 2990 2997
refl 2941
law 2999
subst 2979 2939 2897 2998 3000
subst 2945 2946 2899 2977 3001
* 2894 1
+ 63 397
= 3003 3004
* 139 1
+ 219 52
= 3006 3007
all 3008
spec 73 5 422
spec 3009 258 3010
spec 3005 1339 3011
subst 2896 2941 2899 3002 3012
subst 2896 2899 2887 2938 3013
* 2892 106
* 2894 1690
= 3016 3003
refl 3015
law 3018
subst 3017 106 1339 2302 3019
* 1 1690
= 2889 3021
spec 1411 5 1412
refl 2888
law 3024
subst 3022 1859 2892 3023 3025
subst 2891 3015 2893 3020 3026
subst 2891 2893 2887 3014 3027
subst 2890 2888 2887 3028 3025
+ 2883 461
+ 57 3030
+ 2884 3031
+ 1033 2859
+ 1038 3033
+ 2901 3034
= 3035 1
+ 2884 3030
+ 57 3037
+ 2901 3033
+ 1038 3039
= 3040 2909
= 3039 1
+ 2884 461
+ 2883 3043
+ 2901 2859
+ 1033 3045
= 3046 2911
+ 2901 1
+ 1 2901
= 3048 3049
spec 15 2884 422
spec 3050 461 3051
refl 3044
law 3053
subst 3047 3043 2885 3052 3054
+ 2901 2911
+ 1033 3048
= 3056 3057
* 258 685
+ 3059 8
+ 3059 1
+ 5 3061
= 3060 3062
all 3063
spec 34 2884 422
spec 3064 2883 3065
spec 3058 461 3066
subst 3042 3044 2886 3055 3067
refl 3038
law 3069
subst 3041 3037 2886 3068 3070
+ 2901 2909
+ 1038 3048
= 3072 3073
spec 3064 57 3065
spec 3074 3030 3075
subst 3036 3038 2887 3071 3076
* 1859 1
+ 461 3078
+ 2884 3079
+ 2901 2873
= 3081 3048
= 2873 1
+ 57 2883
+ 461 3084
+ 1038 1033
+ 2859 3086
= 3087 1
+ 461 2883
+ 57 3089
+ 2859 1033
+ 1038 3091
= 3092 2909
= 2913 2983
spec 15 461 422
spec 3094 2883 3095
refl 3090
law 3097
subst 3093 3089 3030 3096 3098
+ 2859 2909
= 3100 2928
spec 2920 57 2921
spec 3101 2883 3102
subst 3088 3090 3031 3099 3103
= 2873 2913
= 2872 1
* 2892 1
* 2894 5
= 3108 1
+ 52 261
+ 62 395
= 3111 1
+ 57 261
+ 1038 395
= 3114 2909
refl 3113
law 3116
subst 3115 261 2883 2964 3117
= 3111 2120
refl 3110
law 3120
subst 3119 52 57 2987 3121
subst 3112 3113 3084 3118 3122
spec 3005 1 3011
subst 3109 3110 3084 3123 3124
= 2872 57
refl 3078
law 3127
subst 3126 1859 2892 3023 3128
subst 3106 3107 3084 3125 3129
refl 3079
law 3131
subst 3105 3078 3084 3130 3132
subst 3083 3085 3031 3104 3133
refl 3080
law 3135
subst 3082 3079 3031 3134 3136
+ 1 2873
= 2874 3138
+ 365 3079
refl 3140
law 3141
subst 3139 365 2884 2958 3142
subst 2882 3080 3032 3137 3143
subst 2882 3032 2887 3077 3144
subst 2882 2887 2888 3029 3145
subst 2876 106 17 2881 3146
subst 2862 1859 120 2871 3147
mp 2857 2858 3148
intro 3149
mp 2854 422 3150
intro 3151
gen 3152
mp 109 422 3153
intro 3154
dne 3155
mp 2848 422 3156
intro 3157
gen 3158
mp 124 422 3159
intro 3160
dne 3161
intro 3162
intro 3163
gen 3164
gen 3165
gen 3166
gen 3167
mp 138 2843 3168
intro 3169
= 121 17
imp 3171 82
all 3172
imp 3173 82
= 1023 105
imp 3175 82
all 3176
imp 3177 82
+ 120 8
= 3179 17
spec 3176 8 422
+ 258 18
= 3182 1
= 3182 13
= 1 120
= 1 2765
refl 1690
law 3187
subst 3186 1690 105 422 3188
refl 105
law 3190
subst 3185 105 1690 3189 3191
+ 1 2807
+ 2765 5
= 1 3194
= 3194 1
+ 17 258
+ 3197 5
= 3198 1
+ 5 884
spec 32 120 2783
+ 17 1859
= 3202 25
spec 1025 1 1026
refl 2817
law 3205
subst 3203 121 884 3204 3206
+ 3197 1
+ 17 1023
= 3208 3209
spec 2794 120 2795
spec 3210 1 3211
subst 3199 2817 3200 3207 3212
subst 3199 3200 3193 3201 3213
= 3194 13
spec 1025 5 1026
refl 1848
law 3217
subst 3215 1690 2807 3216 3218
subst 3196 2816 3193 3214 3219
subst 3195 1848 3193 3220 3218
+ 120 13
+ 258 1770
= 3223 1
+ 1 1690
+ 5 2765
= 3226 8
refl 3225
law 3228
subst 3227 1690 2807 3216 3229
spec 1296 1 1297
spec 2311 5 3231
subst 3224 3225 3193 3230 3232
= 3182 1023
refl 3179
law 3235
subst 3234 8 13 1804 3236
subst 3183 3222 3193 3233 3237
subst 3183 3193 1848 3221 3238
subst 3184 1690 105 3192 3239
subst 3183 106 17 2881 3240
mp 3180 3181 3241
intro 3242
mp 3178 422 3243
intro 3244
gen 3245
mp 109 422 3246
intro 3247
dne 3248
mp 3174 422 3249
intro 3250
gen 3251
mp 109 422 3252
intro 3253
dne 3254
intro 3255
intro 3256
gen 3257
gen 3258
gen 3259
mp 119 3170 3260
intro 3261
= 794 1
spec 99 0 422
= 2409 1
subst 3265 5 1 422 796
mp 3263 3264 3266
intro 3267
intro 3268
gen 3269
gen 3270
mp 104 3262 3271
intro 3272
spec 93 1 422
spec 3 1 422
mp 3 3274 3275
intro 3276
gen 3277
mp 96 3273 3278
intro 3279
= 2325 1
spec 88 0 422
mp 3281 3282 2330
intro 3283
gen 3284
mp 91 3280 3285
intro 3286
* 1 0
= 3288 0
spec 83 0 422
mul0 1
law 3291
mp 3289 3290 3292
intro 3293
gen 3294
mp 86 3287 3295
intro 3296
* 62 166
* 5 166
* 17 3299
= 3298 3300
imp 77 3301
all 3302
* 52 0
* 5 3288
= 3304 3305
ind 77
* 62 0
= 3308 1
= 0 1
* 5 0
= 434 63
= 1 3311
refl 3288
law 3314
subst 3313 3288 0 3292 3315
refl 3311
law 3317
subst 3312 0 3288 3316 3318
= 1 434
mul0 5
law 3321
subst 3320 3311 0 3322 3318
subst 3310 3311 3305 3319 3323
mul0 52
law 3325
subst 3309 0 3305 3324 3326
mp 3306 3307 3327
* 846 6
= 3329 1
+ 75 62
* 846 5
+ 3332 846
= 3333 1
+ 76 62
* 105 62
+ 3336 846
= 3337 1
+ 52 5
* 17 3339
+ 62 17
* 105 3341
= 3342 219
* 17 6
= 1 3344
mulS 5 1
law 3346
refl 3299
law 3348
subst 3345 3299 3339 3347 3349
refl 3340
law 3351
subst 3343 3339 3299 3350 3352
= 1 3342
+ 62 1
* 105 3355
+ 3336 219
= 3356 3357
* 120 8
+ 292 294
= 3359 3360
all 3361
spec 67 17 422
spec 3362 52 3363
spec 3358 5 3364
subst 3354 3340 3335 3365 3352
subst 3338 3340 3300 3353 3366
+ 1 846
= 3333 3368
refl 3331
law 3370
subst 3369 75 76 422 3371
subst 3334 3335 3300 3367 3372
mulS 62 1
law 3374
subst 3330 3331 3300 3373 3375
intro 3376
gen 3377
mp 3303 3328 3378
gen 3379
gen 3380
mp 80 3297 3381
intro 3382
* 1814 5
= 3384 1
* 1 18
* 5 1814
= 3387 1
+ 439 57
+ 461 1038
= 3390 1
+ 63 57
+ 128 1038
+ 128 1
= 3393 3394
spec 59 1 422
spec 58 5 3396
refl 3392
law 3398
subst 3395 57 52 3397 3399
+ 1 1038
= 3390 3401
spec 58 17 3396
refl 3389
law 3404
subst 3402 439 63 3403 3405
subst 3391 3392 70 3400 3406
* 5 106
+ 461 52
= 3408 3409
spec 67 1 422
spec 66 17 3411
spec 3410 5 3412
subst 3388 3389 70 3407 3413
* 1814 1
* 1 1814
= 3415 3416
spec 59 18 422
spec 3417 1 3418
subst 3385 3386 70 3414 3419
gen 3420
gen 3421
gen 3422
mp 74 3383 3423
intro 3424
* 17 2555
* 17 166
+ 62 3427
= 3426 3428
imp 65 3429
all 3430
* 5 2325
+ 52 3311
= 3432 3433
ind 65
* 17 794
= 3436 1
= 62 1
+ 52 0
+ 62 0
= 3440 3355
refl 3439
law 3442
subst 3441 0 3311 3323 3443
= 1 3440
add0 52
law 3446
subst 3445 3439 52 3447 3443
subst 3438 3439 3433 3444 3448
= 3436 63
refl 3432
law 3451
subst 3450 2325 1 2330 3452
subst 3437 52 3433 3449 3453
mp 3434 3435 3454
* 105 2569
= 3456 1
* 17 9
s 18
* 105 3459
= 3460 1
+ 61 17
* 105 18
+ 3463 105
= 3464 1
+ 64 17
+ 846 128
+ 3467 105
= 3468 1
+ 63 17
+ 62 3470
+ 128 105
+ 846 3472
+ 846 1
= 3473 3474
* 105 6
= 1 3476
mulS 17 1
law 3478
refl 3427
law 3480
subst 3477 3427 3470 3479 3481
refl 3471
law 3483
subst 3475 3470 3427 3482 3484
+ 3467 1
+ 846 3394
= 3486 3487
* 120 105
+ 3489 5
+ 3490 1
+ 3489 8
= 3491 3492
all 3493
spec 23 62 422
spec 3494 63 3495
spec 3488 17 3496
subst 3469 3471 3428 3485 3497
= 3464 1339
refl 3462
law 3500
subst 3499 61 64 422 3501
subst 3465 3466 3428 3498 3502
mulS 17 8
law 3504
subst 3461 3462 3428 3503 3505
= 3456 219
addS 5 1
law 3508
refl 3426
law 3510
subst 3507 2555 9 3509 3511
subst 3457 3458 3428 3506 3512
intro 3513
gen 3514
mp 3431 3455 3515
gen 3516
gen 3517
mp 68 3425 3518
intro 3519
* 166 5
= 3299 3521
imp 58 3522
all 3523
= 3288 48
ind 58
= 3311 1
* 0 5
= 1 3528
spec 49 1 422
refl 48
law 3531
subst 3529 48 0 3530 3532
subst 3527 0 48 3533 3292
mp 3525 3526 3534
= 3344 1
= 3341 1
+ 57 5
* 6 17
= 1 3539
spec 55 1 422
spec 54 5 3541
refl 3521
law 3543
subst 3540 3521 3538 3542 3544
= 3341 42
refl 3339
law 3547
subst 3546 52 57 422 3548
subst 3537 3538 3521 3545 3549
subst 3536 3339 3521 3550 3347
intro 3551
gen 3552
mp 3524 3535 3553
gen 3554
mp 60 3520 3555
intro 3556
* 6 166
+ 3299 166
= 3558 3559
imp 54 3560
all 3561
* 166 0
+ 3288 0
= 3563 3564
ind 54
* 6 0
= 3567 1
+ 3311 0
= 1 3569
add0 3288
law 3571
refl 3564
law 3573
subst 3570 3564 3288 3572 3574
subst 3310 3288 3564 3575 3316
mul0 166
law 3577
subst 3568 0 3564 3576 3578
mp 3565 3566 3579
* 149 6
= 3581 1
+ 51 6
* 149 5
+ 3584 149
= 3585 1
+ 53 6
+ 62 5
+ 3588 149
= 3589 1
+ 53 5
s 3591
+ 3588 17
s 3593
= 3594 1
+ 3339 1
s 3596
+ 3341 5
s 3598
= 3599 1
+ 3339 166
+ 3341 6
= 3602 2557
refl 3601
law 3604
subst 3603 3339 3299 3350 3605
= 1 3602
addS 3339 1
law 3608
subst 3607 3601 3597 3609 3605
subst 3600 3601 3559 3606 3610
= 3594 166
+ 3588 1
+ 3355 5
= 3613 3614
+ 846 5
+ 3616 1
+ 3474 5
= 3617 3618
all 3619
spec 29 52 422
spec 3620 1 3621
spec 3615 5 3622
refl 3592
law 3624
subst 3612 3591 3596 3623 3625
subst 3595 3597 3559 3611 3626
addS 53 5
law 3628
subst 3590 3592 3559 3627 3629
= 3585 2561
refl 3583
law 3632
subst 3631 51 53 422 3633
subst 3586 3587 3559 3630 3634
mulS 6 1
law 3636
subst 3582 3583 3559 3635 3637
intro 3638
gen 3639
mp 3562 3580 3640
gen 3641
mp 56 3557 3642
intro 3643
* 0 166
= 3645 0
imp 49 3646
all 3647
* 0 0
= 3649 0
ind 49
mul0 0
law 3652
mp 3650 3651 3653
* 0 6
= 3655 1
+ 48 0
+ 3528 0
= 3658 1
add0 48
law 3660
subst 3659 48 0 422 3661
mulS 0 1
law 3663
subst 3656 3657 0 3662 3664
intro 3665
gen 3666
mp 3648 3654 3667
mp 50 3644 3668
intro 3669
= 106 25
= 105 17
imp 3671 3672
= 121 8
= 120 5
imp 3674 3675
all 3676
spec 40 17 422
spec 3677 5 3678
spec 3673 1 3679
= 139 1
= 1304 1
spec 14 5 2320
subst 3682 13 8 3683 422
subst 3681 42 8 3684 1342
mp 36 3680 3685
intro 3686
gen 3687
gen 3688
gen 3689
mp 47 3670 3690
intro 3691
+ 17 166
= 3693 2555
imp 3694 37
imp 38 3695
all 3696
= 794 2325
imp 3698 97
ind 38
subst 3265 2325 1 2330 422
subst 775 794 1 3701 2576
intro 3702
mp 3699 3700 3703
= 2663 9
inj 25 8
law 3706
+ 105 6
= 3708 1
subst 3709 2555 9 3509 422
= 1 3708
addS 17 1
law 3712
refl 3693
law 3714
subst 3711 3693 2663 3713 3715
subst 2666 3693 9 3710 3716
mp 3705 3707 3717
mp 36 422 3718
intro 3719
intro 3720
gen 3721
mp 3697 3704 3722
gen 3723
gen 3724
mp 41 3692 3725
intro 3726
+ 105 18
= 3728 1
+ 1814 5
= 3730 1
+ 1770 1
+ 1914 1
+ 17 106
= 3733 3734
spec 2794 17 2795
spec 3735 1 3736
= 3730 13
spec 1340 5 1341
refl 19
law 3740
subst 3738 18 1770 3739 3741
subst 3731 3732 31 3737 3742
= 1 3730
+ 1814 1
+ 105 25
= 3745 3746
= 1848 3179
all 3748
spec 23 17 422
spec 3749 5 3750
spec 3747 1 3751
subst 3744 19 20 3752 3741
subst 3729 19 31 3743 3753
gen 3754
gen 3755
gen 3756
mp 35 3727 3757
intro 3758
+ 17 13
+ 139 17
= 1 3761
spec 3749 1 3750
spec 2793 5 3763
refl 26
law 3765
subst 3762 26 3760 3764 3766
= 3728 106
refl 20
law 3769
subst 3768 8 13 1804 3770
subst 3729 3760 26 3767 3771
subst 3731 20 26 3772 3752
gen 3773
gen 3774
gen 3775
mp 30 3759 3776
intro 3777
+ 18 166
+ 17 2555
= 3779 3780
imp 21 3781
all 3782
+ 8 0
+ 5 2325
= 3784 3785
ind 21
+ 18 0
= 3788 1
= 18 25
= 1 794
refl 2325
law 3792
subst 3791 2325 1 2330 3793
refl 8
law 3795
subst 3790 1 2325 3794 3796
add0 8
law 3798
subst 3789 8 3785 3797 3799
mp 3786 3787 3800
+ 1814 6
= 3802 1
s 19
s 3730
= 3805 1
s 20
s 3728
= 3808 1
+ 17 9
+ 105 3459
= 3811 106
= 1 2569
subst 3813 2555 9 3509 2632
refl 3810
law 3815
subst 3812 9 2555 3814 3816
= 1 3811
addS 17 8
law 3819
subst 3818 3810 3807 3820 3816
subst 3809 3810 3780 3817 3821
= 3805 166
refl 3804
law 3824
subst 3823 19 20 422 3825
subst 3806 3807 3780 3822 3826
addS 18 1
law 3828
subst 3803 3804 3780 3827 3829
intro 3830
gen 3831
mp 3783 3801 3832
gen 3833
gen 3834
mp 24 3778 3835
intro 3836
+ 166 5
= 2555 3838
imp 14 3839
all 3840
= 2325 2
ind 14
= 1 1849
refl 2
law 3845
subst 3844 2 1 3275 3846
subst 3263 1 2 3847 2330
mp 3842 3843 3848
= 3459 1
s 13
+ 6 17
= 1 3852
spec 11 1 422
spec 10 5 3854
refl 3838
law 3856
subst 3853 3838 3851 3855 3857
= 3459 166
refl 9
law 3860
subst 3859 8 13 422 3861
subst 3850 3851 3838 3858 3862
subst 2570 9 3838 3863 3509
intro 3864
gen 3865
mp 3841 3849 3866
gen 3867
mp 16 3837 3868
intro 3869
+ 6 166
s 2555
= 3871 3872
imp 10 3873
all 3874
+ 166 0
= 3876 2326
ind 10
+ 6 0
= 3879 1
subst 2519 1 2325 3794 2544
add0 166
law 3882
subst 3880 166 2326 3881 3883
mp 3877 3878 3884
+ 149 6
= 3886 1
s 7
s 2571
= 3889 1
s 9
s 3459
= 3892 166
refl 3891
law 3894
subst 3893 9 2555 3814 3895
= 3889 166
refl 3888
law 3898
subst 3897 7 9 422 3899
subst 3890 3891 3872 3896 3900
addS 6 1
law 3902
subst 3887 3888 3872 3901 3903
intro 3904
gen 3905
mp 3875 3885 3906
gen 3907
mp 12 3870 3908
intro 3909
+ 0 166
= 3911 166
imp 3 3912
all 3913
+ 0 0
= 3915 0
ind 3
add0 0
law 3918
mp 3916 3917 3919
+ 0 6
= 3921 1
s 2
s 1849
= 3924 166
refl 3923
law 3926
subst 3925 2 1 422 3927
addS 0 1
law 3929
subst 3922 3923 166 3928 3930
intro 3931
gen 3932
mp 3914 3920 3933
mp 4 3910 3934"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + (n0 * n2))) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + (n0 * n2))) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + (n0 * n2)))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + (n0 * n2)))) → (n3 = (Nat.succ 0)))))))))) :=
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
