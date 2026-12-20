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
v n2
v n3
* 4 5
+ 3 6
= 2 7
bot
imp 8 9
all 10
imp 11 9
= 2 5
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
* 17 105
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
* 105 120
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
+ 17 57
hyp
spec 340 5 392
spec 390 391 393
spec 374 17 394
* 5 17
+ 105 396
* 17 0
+ 397 398
+ 105 63
= 399 400
imp 401 82
all 402
imp 403 82
spec 350 0 392
* 5 0
+ 391 406
+ 17 52
= 407 408
spec 402 1 392
= 399 1
+ 57 17
+ 105 62
= 1 413
= 413 1
+ 1 105
= 106 416
spec 15 17 392
spec 417 57 418
= 413 106
* 1 17
= 63 421
spec 59 5 392
spec 422 1 423
refl 408
law 425
subst 420 52 57 424 426
subst 415 391 412 419 427
subst 414 408 412 428 426
+ 412 0
add0 412
law 431
+ 412 406
+ 396 105
+ 434 398
+ 434 1
= 435 436
mul0 5
law 438
refl 433
law 440
subst 437 406 0 439 441
+ 1 398
= 399 443
refl 407
law 445
subst 444 391 412 419 446
subst 411 433 430 442 447
subst 411 430 412 432 448
subst 411 412 408 429 449
mp 409 410 450
intro 451
mp 404 405 452
intro 453
mp 352 395 454
gen 455
gen 456
gen 457
intro 458
imp 317 379
all 460
imp 461 383
imp 266 462
v n6
* 464 5
+ 105 465
* 464 1
+ 17 467
= 466 468
imp 469 82
all 470
imp 471 82
imp 472 82
all 473
imp 474 82
= 52 464
imp 476 82
all 477
imp 478 82
imp 479 319
imp 313 480
all 481
imp 326 480
all 483
imp 482 484
imp 475 485
all 486
spec 332 17 392
spec 487 5 488
spec 463 1 489
mp 283 490 392
mp 322 491 392
intro 492
mp 329 392 493
imp 259 384
spec 487 1 488
spec 495 5 496
+ 17 240
+ 120 242
= 498 499
imp 500 82
all 501
imp 502 82
imp 503 82
all 504
imp 505 82
imp 266 506
+ 17 465
+ 105 467
= 508 509
imp 510 82
all 511
imp 512 82
imp 513 82
all 514
imp 515 82
imp 475 516
all 517
spec 295 17 392
spec 518 5 519
spec 507 1 520
mp 283 521 392
mp 292 497 522
mp 328 523 392
intro 524
mp 334 494 525
intro 526
intro 527
gen 528
gen 529
gen 530
mp 341 459 531
intro 532
spec 460 1 392
+ 120 62
+ 0 63
= 535 536
imp 537 82
all 538
imp 539 82
imp 540 82
all 541
imp 542 82
spec 237 1 392
spec 236 17 544
= 413 536
imp 546 82
all 547
imp 548 82
imp 549 82
all 550
imp 551 82
= 535 400
imp 553 82
all 554
imp 555 82
imp 556 82
all 557
imp 558 82
+ 239 128
= 560 345
imp 561 82
all 562
imp 563 82
imp 564 82
all 565
imp 566 82
+ 120 128
+ 17 200
= 568 569
imp 570 82
all 571
imp 572 82
imp 573 82
all 574
imp 575 82
= 560 569
imp 577 82
all 578
imp 579 82
imp 580 82
all 581
imp 582 82
imp 576 583
imp 567 584
+ 464 273
= 586 285
imp 587 82
all 588
imp 589 82
imp 590 82
all 591
imp 592 82
= 586 276
imp 594 82
all 595
imp 596 82
imp 597 82
all 598
imp 599 82
imp 283 600
imp 593 601
all 602
spec 271 1 392
spec 270 17 604
spec 603 5 605
spec 585 0 606
+ 120 63
= 413 608
imp 609 82
all 610
imp 611 82
imp 612 82
all 613
imp 614 82
= 223 345
imp 616 82
all 617
imp 618 82
imp 619 82
all 620
imp 621 82
imp 576 622
spec 295 1 392
spec 294 5 624
spec 623 17 625
= 251 499
imp 627 82
all 628
imp 629 82
imp 630 82
all 631
imp 632 82
= 63 239
imp 634 82
all 635
imp 636 82
+ 120 465
= 638 468
imp 639 82
all 640
imp 641 82
imp 642 82
all 643
imp 644 82
imp 645 576
imp 637 646
= 200 464
imp 648 82
all 649
imp 650 82
v n7
* 652 5
+ 105 653
* 652 1
+ 17 655
= 654 656
imp 657 82
all 658
imp 659 82
imp 660 82
all 661
imp 662 82
imp 663 283
imp 651 664
all 665
spec 305 1 392
spec 304 105 667
spec 666 5 668
spec 647 17 669
mp 317 670 392
+ 239 465
= 672 468
imp 673 82
all 674
imp 675 82
imp 676 82
all 677
imp 678 82
+ 239 467
= 508 680
imp 681 82
all 682
imp 683 82
imp 684 82
all 685
imp 686 82
imp 679 687
+ 17 653
+ 105 655
= 689 690
imp 691 82
all 692
imp 693 82
imp 694 82
all 695
imp 696 82
imp 663 697
all 698
spec 295 105 392
spec 699 17 700
spec 688 5 701
mp 250 702 392
mp 633 671 703
mp 615 626 704
mp 559 607 705
spec 308 1 392
spec 307 5 707
mp 326 708 392
mp 552 706 709
mp 543 545 710
mp 313 534 711
mp 317 712 392
intro 713
intro 714
gen 715
intro 716
intro 717
gen 718
gen 719
gen 720
mp 333 533 721
intro 722
+ 0 275
= 274 724
imp 725 82
all 726
imp 727 82
imp 728 82
all 729
imp 730 82
* 105 0
+ 17 732
= 733 224
imp 734 82
all 735
imp 736 82
spec 729 0 392
+ 5 398
= 739 536
spec 735 1 392
= 733 1
= 17 1
= 128 1
+ 0 128
= 1 745
= 745 1
+ 0 421
spec 3 421 392
= 745 2
* 1 105
= 200 751
spec 59 17 392
spec 752 1 753
refl 536
law 755
subst 750 63 421 754 756
subst 747 748 421 749 757
subst 746 536 421 758 756
subst 744 421 536 759 754
= 1 128
refl 63
law 762
subst 761 63 5 392 763
subst 743 63 536 760 764
+ 5 0
add0 5
law 767
= 733 25
mul0 17
law 770
refl 739
law 772
subst 769 398 0 771 773
subst 742 766 5 768 774
subst 742 5 536 765 775
mp 740 741 776
intro 777
mp 737 738 778
intro 779
mp 731 392 780
intro 781
gen 782
mp 234 392 783
intro 784
dne 785
intro 786
gen 787
gen 788
mp 309 723 789
intro 790
= 638 509
imp 792 82
all 793
imp 794 82
imp 795 82
all 796
imp 797 82
+ 239 653
+ 120 655
= 799 800
imp 801 82
all 802
imp 803 82
imp 804 82
all 805
imp 806 82
v n8
* 808 5
+ 464 809
* 808 1
+ 239 811
= 810 812
imp 813 82
all 814
imp 815 82
imp 816 82
all 817
imp 818 82
* 105 17
* 652 820
+ 239 821
= 822 800
imp 823 82
all 824
imp 825 82
spec 817 62 392
* 464 62
+ 120 828
* 464 63
+ 105 830
= 829 831
spec 824 63 392
= 822 1
* 464 17
* 835 5
+ 120 836
* 652 105
* 838 17
+ 239 839
= 840 1
+ 239 835
= 842 1
= 638 1
* 835 1
+ 105 845
* 838 5
+ 120 847
= 848 1
* 17 464
* 1 850
+ 851 105
* 652 128
+ 120 853
= 1 854
= 854 1
+ 105 851
+ 1 120
= 121 858
spec 15 105 392
spec 859 851 860
= 854 121
= 853 1
* 464 421
* 5 105
* 652 865
= 866 1
* 1 835
* 5 838
= 869 52
* 1 652
= 655 871
spec 59 464 392
spec 872 17 873
refl 868
law 875
subst 870 835 850 874 876
* 1 464
* 878 17
* 5 652
* 880 1
* 5 655
= 881 882
spec 79 1 392
spec 78 464 884
spec 883 17 885
* 467 17
* 653 105
= 888 751
spec 872 1 873
refl 887
law 891
subst 889 467 878 890 892
= 1 888
* 653 1
* 652 52
= 895 896
* 809 1
* 808 52
= 898 899
all 900
spec 79 464 392
spec 901 1 902
spec 897 17 903
subst 894 887 864 904 892
subst 867 887 879 893 905
subst 867 879 868 886 906
subst 867 868 851 877 907
= 853 655
refl 830
law 910
subst 909 63 421 754 911
subst 863 864 851 908 912
refl 831
law 914
subst 862 830 851 913 915
subst 856 857 852 861 916
subst 855 831 852 917 915
= 848 121
= 847 1
* 850 1
* 105 652
* 922 5
= 923 1
* 17 878
* 105 880
= 926 1
* 421 464
* 865 1
* 5 200
= 929 930
spec 78 17 884
spec 931 464 932
* 63 464
* 128 652
= 935 871
refl 934
law 937
subst 936 63 421 754 938
= 1 935
* 128 1
* 105 52
= 941 942
* 273 1
* 120 52
= 944 945
all 946
spec 79 17 392
spec 947 1 948
spec 943 464 949
subst 940 934 925 950 938
subst 927 934 928 939 951
subst 927 928 851 933 952
* 17 467
* 105 653
= 955 200
refl 954
law 957
subst 956 467 878 890 958
* 922 1
* 105 655
= 960 961
spec 947 464 948
spec 962 1 963
subst 924 954 925 959 964
subst 924 925 851 953 965
= 847 57
refl 845
law 968
subst 967 835 850 874 969
subst 920 921 851 966 970
refl 846
law 972
subst 919 845 851 971 973
subst 849 857 852 861 974
subst 849 852 831 918 975
+ 120 57
= 638 977
= 1 838
refl 835
law 980
subst 979 835 239 392 981
refl 243
law 983
subst 978 239 835 982 984
subst 844 846 831 976 985
subst 843 243 831 986 392
+ 239 421
= 840 988
refl 837
law 990
subst 989 835 239 392 991
subst 841 241 831 987 992
* 5 850
+ 994 120
= 1 840
+ 120 994
+ 239 1
+ 1 239
= 998 999
spec 15 120 392
spec 1000 994 1001
= 840 998
= 839 1
* 850 5
* 922 17
= 1006 1
* 5 464
* 17 1008
* 17 652
* 105 1010
= 1011 1
* 396 464
* 342 1
* 17 200
= 1014 1015
all 943
spec 79 5 392
spec 1017 17 1018
spec 1016 464 1019
* 62 464
* 820 652
= 1022 871
spec 752 5 753
refl 1021
law 1025
subst 1023 62 396 1024 1026
= 1 1022
* 820 1
* 105 63
= 1029 1030
spec 947 5 948
spec 1031 464 1032
subst 1028 1021 1009 1033 1026
subst 1012 1021 1013 1027 1034
subst 1012 1013 994 1020 1035
* 17 465
* 652 17
* 105 1038
= 1039 200
spec 872 5 873
refl 1037
law 1042
subst 1040 465 1008 1041 1043
spec 962 5 963
subst 1007 1037 1009 1044 1045
subst 1007 1009 994 1036 1046
= 839 421
refl 836
law 1049
subst 1048 835 850 874 1050
subst 1004 1005 994 1047 1051
subst 1003 836 994 1052 991
subst 841 997 995 1002 1053
subst 996 837 995 1054 991
= 822 998
= 821 1
* 464 396
* 652 342
= 1059 1
* 5 835
* 17 838
= 1062 63
refl 1061
law 1064
subst 1063 835 850 874 1065
* 1008 17
* 1010 1
* 17 655
= 1068 1069
spec 1017 464 1018
spec 1070 17 1071
* 465 17
* 1038 105
= 1074 751
refl 1073
law 1076
subst 1075 465 1008 1041 1077
= 1 1074
* 1038 1
* 652 63
= 1080 1081
spec 901 5 902
spec 1082 17 1083
subst 1079 1073 1058 1084 1077
subst 1060 1073 1067 1078 1085
subst 1060 1067 1061 1072 1086
subst 1060 1061 994 1066 1087
= 821 655
refl 828
law 1090
subst 1089 62 396 1024 1091
subst 1057 1058 994 1088 1092
refl 829
law 1094
subst 1056 828 994 1093 1095
subst 834 997 995 1002 1096
subst 834 995 837 1055 1097
subst 834 837 831 993 1098
mp 832 833 1099
intro 1100
mp 826 827 1101
intro 1102
mp 819 392 1103
intro 1104
gen 1105
mp 246 392 1106
intro 1107
dne 1108
mp 807 392 1109
intro 1110
gen 1111
mp 249 392 1112
intro 1113
dne 1114
mp 798 392 1115
intro 1116
gen 1117
mp 299 392 1118
intro 1119
dne 1120
intro 1121
intro 1122
gen 1123
gen 1124
gen 1125
gen 1126
mp 306 791 1127
intro 1128
= 638 680
imp 1130 82
all 1131
imp 1132 82
imp 1133 82
all 1134
imp 1135 82
spec 1134 1 392
= 276 274
spec 628 5 392
* 239 17
+ 120 1140
= 1 1141
refl 274
law 1143
subst 1142 274 276 392 1144
mp 1138 1139 1145
intro 1146
mp 630 1137 1147
intro 1148
mp 1136 392 1149
intro 1150
gen 1151
mp 279 392 1152
intro 1153
dne 1154
mp 633 392 1155
intro 1156
gen 1157
mp 282 392 1158
intro 1159
dne 1160
intro 1161
gen 1162
gen 1163
gen 1164
mp 296 1129 1165
intro 1166
= 672 509
imp 1168 82
all 1169
imp 1170 82
imp 1171 82
all 1172
imp 1173 82
+ 464 653
= 1175 800
imp 1176 82
all 1177
imp 1178 82
imp 1179 82
all 1180
imp 1181 82
+ 652 809
= 1183 812
imp 1184 82
all 1185
imp 1186 82
imp 1187 82
all 1188
imp 1189 82
v n9
* 1191 5
+ 808 1192
* 1191 1
+ 464 1194
= 1193 1195
imp 1196 82
all 1197
imp 1198 82
imp 1199 82
all 1200
imp 1201 82
+ 120 17
* 808 1203
+ 652 1204
= 1205 812
imp 1206 82
all 1207
imp 1208 82
spec 1200 139 392
* 652 139
+ 464 1211
* 652 25
+ 120 1213
= 1212 1214
spec 1207 25 392
= 1205 1
+ 464 838
+ 1218 653
* 808 120
+ 652 1220
* 808 17
+ 1221 1222
= 1223 1
+ 239 1038
+ 1225 653
* 808 105
+ 464 1227
+ 1228 1222
= 1229 1
+ 799 1038
+ 464 1222
+ 1232 1227
= 1233 1
+ 800 1038
+ 239 809
+ 1236 1227
= 1237 1
+ 1010 120
+ 871 1239
* 808 139
+ 239 1241
= 1 1242
= 1242 1
+ 871 1010
+ 120 1245
* 5 808
* 105 808
+ 1247 1248
+ 239 1249
= 1250 1
+ 120 1010
+ 871 1252
+ 239 1248
+ 1247 1254
+ 1247 1
= 1255 1256
spec 1000 1010 1001
refl 1253
law 1259
subst 1257 1252 1239 1258 1260
+ 239 1256
+ 1247 998
= 1262 1263
+ 464 8
+ 464 1
+ 5 1266
= 1265 1267
all 1268
spec 34 120 392
spec 1269 871 1270
spec 1264 1010 1271
subst 1251 1253 1240 1261 1272
= 1242 998
= 1241 1
* 652 42
+ 5 105
* 808 1277
= 1278 1
+ 655 1038
+ 809 1227
= 1281 1
+ 871 1038
+ 1247 1227
= 1284 1256
* 1 808
= 811 1286
spec 59 652 392
spec 1287 17 1288
refl 1283
law 1290
subst 1285 1038 1010 1289 1291
+ 1 1227
= 1281 1293
spec 1287 1 1288
refl 1280
law 1296
subst 1294 655 871 1295 1297
subst 1282 1283 1245 1292 1298
* 808 8
+ 809 811
= 1300 1301
* 1191 8
+ 1192 1194
= 1303 1304
all 1305
spec 67 652 392
spec 1306 1 1307
spec 1302 17 1308
subst 1279 1280 1245 1299 1309
= 1241 811
spec 417 1 418
refl 1213
law 1313
subst 1311 25 42 1312 1314
subst 1275 1276 1245 1310 1315
refl 1214
law 1317
subst 1274 1213 1245 1316 1318
subst 1244 1246 1240 1273 1319
subst 1243 1214 1240 1320 1318
+ 871 120
+ 1322 1010
+ 1247 239
+ 1324 1248
= 1325 1
+ 1324 1
= 1327 1263
* 17 1191
+ 1329 5
+ 1330 1
+ 1329 8
= 1331 1332
all 1333
spec 23 871 392
spec 1334 120 1335
spec 1328 1010 1336
subst 1326 1253 1240 1261 1337
+ 1322 1038
+ 1324 1227
= 1340 1327
refl 1339
law 1342
subst 1341 1038 1010 1289 1343
= 1237 1293
= 1236 1
+ 120 871
spec 1000 871 1001
= 1236 998
refl 800
law 1350
subst 1349 655 871 1295 1351
subst 1346 1347 1322 1348 1352
refl 1235
law 1354
subst 1345 800 1322 1353 1355
subst 1238 1339 1323 1344 1356
subst 1238 1323 1240 1338 1357
subst 1238 1240 1214 1321 1358
= 1233 1293
refl 1231
law 1361
subst 1360 799 800 392 1362
subst 1234 1235 1214 1359 1363
+ 1010 239
+ 880 1365
= 1 1233
+ 880 239
+ 1368 1010
* 17 808
+ 1370 464
+ 1371 1248
= 1372 1
+ 239 1010
+ 880 1374
+ 464 1248
+ 1370 1376
+ 1370 1
= 1377 1378
+ 1 464
= 1266 1380
spec 15 239 392
spec 1381 1010 1382
refl 1375
law 1384
subst 1379 1374 1365 1383 1385
+ 1371 1
+ 1370 1266
= 1387 1388
* 105 1191
+ 1390 5
+ 1391 1
+ 1390 8
= 1392 1393
all 1394
spec 23 880 392
spec 1395 239 1396
spec 1389 1010 1397
subst 1373 1375 1366 1386 1398
+ 1368 1038
+ 1371 1227
= 1401 1387
refl 1400
law 1403
subst 1402 1038 1010 1289 1404
= 1232 1
+ 239 880
spec 1381 880 1382
= 1232 1266
spec 1287 5 1288
refl 799
law 1411
subst 1409 653 880 1410 1412
subst 1406 1407 1368 1408 1413
subst 1360 799 1368 1414 1362
subst 1234 1400 1369 1405 1415
subst 1234 1369 1366 1399 1416
subst 1367 1231 1366 1417 1362
+ 1365 880
+ 1248 464
+ 1420 1370
= 1421 1
+ 1010 1368
+ 1248 1378
+ 1248 1
+ 1370 1425
= 1424 1426
* 120 1191
+ 1428 8
+ 1428 1
+ 5 1430
= 1429 1431
all 1432
spec 34 1010 392
spec 1433 880 1434
spec 1427 239 1435
+ 1010 1407
+ 464 1370
+ 1248 1438
= 1439 1425
refl 1437
law 1441
subst 1440 1407 1368 1408 1442
+ 1420 1
+ 1248 1266
= 1444 1445
+ 1428 5
+ 1447 1
= 1448 1429
all 1449
spec 23 1010 392
spec 1450 239 1451
spec 1446 880 1452
subst 1422 1437 1423 1443 1453
subst 1422 1423 1366 1436 1454
+ 1365 653
+ 1420 1222
= 1457 1444
refl 1456
law 1459
subst 1458 653 880 1410 1460
+ 1 1222
= 1229 1462
= 1228 1
= 1228 1266
refl 1225
law 1466
subst 1465 1038 1010 1289 1467
subst 1464 1374 1365 1383 1468
refl 1226
law 1470
subst 1463 1225 1365 1469 1471
subst 1230 1456 1419 1461 1472
subst 1230 1419 1366 1455 1473
subst 1230 1366 1231 1418 1474
subst 1230 1231 1214 1364 1475
= 1223 1462
refl 1219
law 1478
subst 1477 1218 1225 392 1479
subst 1224 1226 1214 1476 1480
+ 922 464
+ 880 1482
= 1 1223
+ 1482 880
* 120 808
+ 1486 652
+ 1487 1370
= 1488 1
+ 880 464
+ 922 1490
+ 1486 1378
+ 1486 1
+ 1370 1493
= 1492 1494
* 239 1191
+ 1496 8
+ 1496 1
+ 5 1498
= 1497 1499
all 1500
spec 34 922 392
spec 1501 880 1502
spec 1495 464 1503
+ 464 880
+ 922 1505
+ 652 1370
+ 1486 1507
= 1508 1493
+ 652 1
+ 1 652
= 1510 1511
spec 15 464 392
spec 1512 880 1513
refl 1506
law 1515
subst 1509 1505 1490 1514 1516
+ 1487 1
+ 1486 1510
= 1518 1519
+ 1496 5
+ 1521 1
= 1522 1497
all 1523
spec 23 922 392
spec 1524 464 1525
spec 1520 880 1526
subst 1489 1506 1491 1517 1527
subst 1489 1491 1483 1504 1528
+ 1482 653
+ 1487 1222
= 1531 1518
refl 1530
law 1533
subst 1532 653 880 1410 1534
= 1221 1
+ 464 922
spec 1512 922 1513
= 1221 1510
spec 1287 105 1288
refl 1218
law 1541
subst 1539 838 922 1540 1542
subst 1536 1537 1482 1538 1543
subst 1477 1218 1482 1544 1479
subst 1224 1530 1485 1535 1545
subst 1224 1485 1483 1529 1546
subst 1484 1219 1483 1547 1479
+ 880 922
+ 464 1549
+ 1370 1486
+ 652 1551
= 1552 1
+ 880 1537
+ 652 1486
+ 1370 1555
= 1556 1378
refl 1554
law 1558
subst 1557 1537 1482 1538 1559
+ 652 1378
+ 1370 1510
= 1561 1562
+ 808 8
+ 808 1
+ 5 1565
= 1564 1566
all 1567
spec 34 464 392
spec 1568 880 1569
spec 1563 922 1570
subst 1553 1554 1483 1560 1571
= 1205 1510
= 1204 1
* 652 1277
+ 17 120
* 808 1576
= 1577 1
+ 653 838
+ 1222 1220
= 1580 1
+ 880 838
+ 1370 1220
= 1583 1378
refl 1582
law 1585
subst 1584 838 922 1540 1586
+ 1 1220
= 1580 1588
refl 1579
law 1590
subst 1589 653 880 1410 1591
subst 1581 1582 1549 1587 1592
* 808 25
+ 1222 811
= 1594 1595
spec 1306 5 1307
spec 1596 105 1597
subst 1578 1579 1549 1593 1598
= 1204 811
spec 859 5 860
refl 1211
law 1602
subst 1600 139 1277 1601 1603
subst 1574 1575 1549 1599 1604
refl 1212
law 1606
subst 1573 1211 1549 1605 1607
subst 1217 1550 1483 1572 1608
subst 1217 1483 1219 1548 1609
subst 1217 1219 1214 1481 1610
mp 1215 1216 1611
intro 1612
mp 1209 1210 1613
intro 1614
mp 1202 392 1615
intro 1616
gen 1617
mp 803 392 1618
intro 1619
dne 1620
mp 1190 392 1621
intro 1622
gen 1623
mp 806 392 1624
intro 1625
dne 1626
mp 1182 392 1627
intro 1628
gen 1629
mp 246 392 1630
intro 1631
dne 1632
mp 1174 392 1633
intro 1634
gen 1635
mp 249 392 1636
intro 1637
dne 1638
intro 1639
intro 1640
gen 1641
gen 1642
gen 1643
gen 1644
mp 272 1167 1645
intro 1646
+ 105 126
= 275 1648
imp 1649 82
all 1650
imp 1651 82
= 275 126
imp 1653 82
all 1654
imp 1655 82
= 242 5
imp 1657 82
all 1658
imp 1659 82
+ 120 5
= 242 1661
imp 1662 82
all 1663
imp 1664 82
= 242 120
imp 1666 82
all 1667
imp 1668 82
imp 1665 1669
imp 1660 1670
= 467 5
imp 1672 82
all 1673
imp 1674 82
= 467 18
imp 1676 82
all 1677
imp 1678 82
= 467 17
imp 1680 82
all 1681
imp 1682 82
imp 1679 1683
imp 1675 1684
all 1685
spec 221 105 392
spec 1686 17 1687
spec 1671 128 1688
= 128 128
spec 1654 5 392
refl 128
law 1692
mp 1690 1691 1693
intro 1694
mp 1656 1689 1695
= 200 223
spec 1650 1 392
= 273 1
= 1 1648
refl 223
law 1701
subst 1700 223 224 392 1702
+ 0 273
= 1 1704
= 1704 1
+ 0 751
spec 3 751 392
= 1704 2
* 1 120
= 275 1710
spec 59 105 392
spec 1711 1 1712
refl 224
law 1714
subst 1709 200 751 1713 1715
subst 1706 1707 751 1708 1716
subst 1705 224 751 1717 1715
subst 1699 751 224 1718 1713
subst 1699 224 223 1703 1719
mp 1697 1698 1720
intro 1721
mp 1652 1696 1722
mp 300 392 1723
intro 1724
gen 1725
mp 227 392 1726
intro 1727
dne 1728
mp 204 392 1729
intro 1730
gen 1731
mp 230 392 1732
intro 1733
dne 1734
intro 1735
gen 1736
gen 1737
mp 238 1647 1738
intro 1739
+ 5 17
= 200 1741
imp 1742 82
all 1743
imp 1744 82
= 275 17
imp 1746 82
all 1747
imp 1748 82
= 275 18
imp 1750 82
all 1751
imp 1752 82
= 275 5
imp 1754 82
all 1755
imp 1756 82
imp 1753 1757
imp 1749 1758
= 242 17
imp 1760 82
all 1761
imp 1762 82
= 242 18
imp 1764 82
all 1765
imp 1766 82
imp 1767 1660
imp 1763 1768
all 1769
spec 216 17 392
spec 1770 1 1771
spec 1759 5 1772
mp 212 1773 392
= 25 42
spec 15 5 392
spec 1775 1 1776
subst 1757 8 13 1777 392
mp 1745 1774 1778
intro 1779
intro 1780
gen 1781
gen 1782
gen 1783
mp 222 1740 1784
intro 1785
+ 105 17
= 275 1787
imp 1788 82
all 1789
= 242 105
imp 1791 82
all 1792
imp 1793 82
+ 120 105
+ 1795 1
= 1796 120
imp 1797 82
all 1798
imp 1799 82
= 17 0
= 1 105
refl 17
law 1803
subst 1802 17 0 392 1804
spec 85 120 392
subst 1675 0 17 1805 1806
intro 1807
= 106 0
imp 1809 82
all 1810
imp 1811 82
spec 198 17 392
+ 105 120
+ 1814 1
+ 0 120
= 1815 1816
imp 1817 82
all 1818
imp 1819 82
+ 1661 1
+ 0 5
= 1821 1822
imp 1823 82
all 1824
imp 1825 82
= 121 0
imp 1827 82
all 1828
imp 1829 82
imp 1826 1830
+ 239 5
+ 1832 1
= 1833 18
imp 1834 82
all 1835
imp 1836 82
= 998 17
imp 1838 82
all 1839
imp 1840 82
imp 1837 1841
all 1842
spec 147 17 392
spec 1843 0 1844
spec 1831 105 1845
= 1796 1816
imp 1847 82
all 1848
imp 1849 82
= 1815 1795
imp 1851 82
all 1852
imp 1853 82
+ 120 239
+ 1855 1
+ 239 120
= 1856 1857
imp 1858 82
all 1859
imp 1860 82
+ 1857 1
= 1862 5
imp 1863 82
all 1864
imp 1865 82
= 1856 5
imp 1867 82
all 1868
imp 1869 82
imp 1866 1870
imp 1861 1871
+ 0 105
+ 239 464
+ 1874 1
= 1875 17
imp 1876 82
all 1877
imp 1878 82
= 1875 5
imp 1880 82
all 1881
imp 1882 82
imp 101 1883
imp 1879 1884
all 1885
+ 17 105
spec 118 1887 392
spec 1886 1787 1888
spec 1872 1873 1889
= 1887 1787
= 1814 1
imp 1892 1870
spec 103 1887 392
spec 1893 1787 1894
= 1 1795
spec 859 17 860
refl 1787
law 1898
subst 1896 1787 1887 1897 1899
mp 1891 1895 1900
mp 1854 1890 1901
= 121 1816
imp 1903 82
all 1904
imp 1905 82
= 1862 239
imp 1907 82
all 1908
imp 1909 82
= 998 5
imp 1911 82
all 1912
imp 1913 82
imp 1914 1866
imp 1910 1915
+ 464 239
+ 1917 1
= 1918 17
imp 1919 82
all 1920
imp 1921 82
= 1918 5
imp 1923 82
all 1924
imp 1925 82
imp 101 1926
imp 1922 1927
all 1928
spec 118 1787 392
spec 1929 105 1930
spec 1916 1873 1931
mp 1800 1932 392
= 105 1873
= 120 1
imp 1935 1914
spec 103 105 392
spec 1936 1873 1937
= 1 1816
spec 3 105 392
refl 1873
law 1941
subst 1939 1873 105 1940 1942
mp 1934 1938 1943
mp 1906 1933 1944
mp 1850 1902 1945
mp 1820 1846 1946
mp 1812 1813 1947
mp 1801 1808 1948
intro 1949
+ 240 1
= 1951 120
imp 1952 82
all 1953
imp 1954 82
= 1796 240
imp 1956 82
all 1957
imp 1958 82
= 1862 835
imp 1960 82
all 1961
imp 1962 82
+ 835 1
= 1964 5
imp 1965 82
all 1966
imp 1967 82
imp 1968 1866
imp 1963 1969
spec 1929 275 1930
spec 1970 105 1971
= 1787 275
= 1795 1
imp 1974 1866
spec 103 1787 392
spec 1975 275 1976
= 1 240
refl 275
law 1979
subst 1978 275 1787 392 1980
mp 1973 1977 1981
mp 1959 1972 1982
+ 1140 1
= 1984 120
imp 1985 82
all 1986
imp 1987 82
= 1951 1140
imp 1989 82
all 1990
imp 1991 82
* 464 105
= 1964 1993
imp 1994 82
all 1995
imp 1996 82
+ 1993 1
= 1998 5
imp 1999 82
all 2000
imp 2001 82
imp 2002 1968
imp 1997 2003
+ 838 1
= 2005 17
imp 2006 82
all 2007
imp 2008 82
= 2005 5
imp 2010 82
all 2011
imp 2012 82
imp 101 2013
imp 2009 2014
all 2015
spec 118 275 392
spec 2016 273 2017
spec 2004 105 2018
= 998 239
imp 2020 82
all 2021
imp 2022 82
= 1266 464
imp 2024 82
all 2025
imp 2026 82
= 1964 465
imp 2028 82
all 2029
imp 2030 82
imp 101 2031
imp 2027 2032
= 1510 652
imp 2034 82
all 2035
imp 2036 82
+ 1038 1
= 2038 653
imp 2039 82
all 2040
imp 2041 82
imp 101 2042
imp 2037 2043
all 2044
= 1565 105
imp 2046 82
all 2047
imp 2048 82
+ 1222 1
= 2050 128
imp 2051 82
all 2052
imp 2053 82
imp 101 2054
imp 2049 2055
all 2056
all 2057
spec 137 120 392
spec 2058 120 2059
spec 2045 1 2060
spec 2033 5 2061
spec 90 120 392
mp 2023 2062 2063
imp 114 82
= 8 105
imp 2066 82
all 2067
imp 2068 82
imp 2065 2069
spec 179 5 392
spec 2070 1 2071
mp 173 2072 392
mp 177 2064 2073
mp 1992 2019 2074
= 273 105
= 1140 1
imp 2077 2002
spec 103 273 392
spec 2078 105 2079
mp 2076 2080 392
mp 1988 2075 2081
mp 1955 1983 2082
mp 1800 1950 2083
mp 1794 392 2084
intro 2085
= 467 120
imp 2087 82
all 2088
imp 2089 82
spec 2088 1 392
= 499 1795
+ 1 465
= 2093 858
= 465 120
imp 2094 2095
+ 1 1038
= 2097 13
= 1038 5
imp 2098 2099
all 2100
spec 46 242 392
spec 2101 105 2102
spec 2096 120 2103
= 672 1
+ 1140 242
+ 1993 465
= 2107 1
* 239 25
* 464 139
= 2110 1
= 2110 467
refl 2109
law 2113
subst 2112 25 5 392 2114
subst 2111 240 1795 392 2115
= 1 2110
* 464 106
+ 1993 467
= 2118 2119
* 652 8
+ 653 655
= 2121 2122
all 2123
spec 67 239 392
spec 2124 17 2125
spec 2120 1 2126
subst 2117 2109 2106 2127 2114
subst 2108 2109 1795 2116 2128
= 672 2093
= 1 1993
refl 1140
law 2132
subst 2131 1140 120 392 2133
refl 499
law 2135
subst 2130 120 1140 2134 2136
subst 2105 2106 1795 2129 2137
mp 2092 2104 2138
mp 1791 2091 2139
intro 2140
mp 2090 392 2141
intro 2142
gen 2143
mp 100 392 2144
intro 2145
dne 2146
mp 1794 392 2147
intro 2148
mp 173 2086 2149
intro 2150
dne 2151
mp 1794 392 2152
intro 2153
gen 2154
mp 1790 392 2155
intro 2156
dne 2157
mp 1749 392 2158
intro 2159
gen 2160
mp 203 392 2161
intro 2162
dne 2163
intro 2164
intro 2165
gen 2166
gen 2167
gen 2168
mp 217 1786 2169
intro 2170
spec 192 1 392
spec 191 0 2172
mp 197 2173 392
spec 95 1 392
mp 95 2174 2175
intro 2176
gen 2177
mp 199 2171 2178
intro 2179
= 150 17
imp 2181 82
all 2182
imp 2183 82
spec 162 5 392
s 105
+ 2186 1
= 2187 17
imp 2188 82
all 2189
imp 2190 82
= 2187 5
imp 2192 82
all 2193
imp 2194 82
imp 101 2195
imp 2191 2196
s 120
+ 2198 1
= 2199 17
imp 2200 82
all 2201
imp 2202 82
= 2199 5
imp 2204 82
all 2205
imp 2206 82
imp 101 2207
imp 2203 2208
all 2209
spec 118 6 392
spec 2210 1 2211
spec 2197 5 2212
imp 743 82
imp 2214 2195
imp 114 2215
spec 188 5 392
spec 2216 1 2217
mp 101 2218 392
mp 181 2219 392
mp 185 2213 2220
mp 177 2221 392
mp 2184 2185 2222
intro 2223
dne 2224
intro 2225
intro 2226
gen 2227
gen 2228
mp 193 2180 2229
intro 2230
spec 171 1 392
mp 165 2232 392
= 2199 105
imp 2234 82
all 2235
imp 2236 82
spec 2235 1 392
+ 2198 5
= 2239 1
= 1 1203
refl 139
law 2242
subst 2241 139 17 392 2243
subst 1802 17 139 2244 1804
= 2239 121
= 1 17
refl 5
law 2248
subst 2247 5 166 392 2249
+ 318 416
+ 105 166
+ 120 6
= 1 2253
= 2253 1
+ 318 1
+ 105 2256
+ 318 5
+ 120 2258
= 2259 1
+ 318 106
+ 318 1661
= 2262 2256
spec 859 1 860
refl 2261
law 2265
subst 2263 106 416 2264 2266
+ 120 2256
+ 318 121
= 2268 2269
+ 239 8
+ 5 998
= 2271 2272
all 2273
spec 34 105 392
spec 2274 318 2275
spec 2270 1 2276
subst 2260 2261 2251 2267 2277
= 2253 121
= 6 1
+ 1 318
spec 15 1 392
spec 14 318 2282
+ 5 318
= 1 2284
= 2284 1
+ 1 0
s 2287
s 766
= 2289 166
add0 1
law 2291
refl 2288
law 2293
subst 2290 2287 1 2292 2294
addS 1 0
law 2296
subst 2286 2288 166 2295 2297
refl 2281
law 2299
subst 2285 2281 166 2298 2300
subst 2280 2281 2256 2283 2301
refl 2252
law 2303
subst 2279 166 2256 2302 2304
subst 2255 2257 2251 2278 2305
subst 2254 2252 2251 2306 2304
+ 318 105
+ 2308 1
+ 318 120
+ 2310 5
= 2311 1
+ 2310 1
= 2313 2269
+ 2258 1
+ 318 8
= 2315 2316
all 2317
spec 23 318 392
spec 2318 105 2319
spec 2314 1 2320
subst 2312 2261 2251 2267 2321
= 2239 13
= 2198 1
+ 105 318
spec 859 318 860
+ 120 318
= 1 2327
= 2327 1
+ 105 0
s 2330
+ 120 0
s 2332
= 2333 166
add0 105
law 2335
refl 2331
law 2337
subst 2334 2330 105 2336 2338
addS 105 0
law 2340
subst 2329 2331 2186 2339 2341
refl 2325
law 2343
subst 2328 2325 2186 2342 2344
subst 2324 2325 2308 2326 2345
refl 2187
law 2347
subst 2323 2186 2308 2346 2348
subst 2240 2309 2251 2322 2349
subst 2240 2251 2252 2307 2350
subst 2246 166 5 2250 2351
subst 2240 139 17 2245 2352
mp 2188 2238 2353
intro 2354
mp 2237 392 2355
intro 2356
gen 2357
mp 169 2233 2358
intro 2359
dne 2360
mp 2191 392 2361
intro 2362
= 105 1
= 105 106
= 1 5
refl 1
law 2367
subst 2366 1 0 392 2368
= 1 2330
+ 17 0
add0 17
law 2372
refl 2371
law 2374
subst 2370 2371 17 2373 2375
subst 2365 0 1 2369 2376
subst 2364 25 5 392 2377
mp 37 392 2378
intro 2379
dne 2380
mp 2191 392 2381
intro 2382
mp 165 2363 2383
intro 2384
dne 2385
mp 2191 392 2386
intro 2387
gen 2388
mp 100 392 2389
intro 2390
dne 2391
intro 2392
intro 2393
gen 2394
gen 2395
mp 189 2231 2396
intro 2397
imp 185 82
= 8 149
imp 2400 82
all 2401
imp 2402 82
imp 2399 2403
all 2404
imp 179 2405
all 2406
imp 95 82
imp 2408 197
all 2409
ind 179
mp 95 392 2175
intro 2412
dne 2413
intro 2414
gen 2415
mp 2410 2411 2416
= 25 2186
imp 2418 82
all 2419
imp 2420 82
= 8 2198
imp 2422 82
all 2423
imp 2424 82
spec 156 1 392
spec 155 17 2426
= 121 5
imp 2428 82
all 2429
imp 2430 82
imp 2431 82
= 8 120
imp 2433 82
all 2434
imp 2435 82
imp 2432 2436
spec 2437 1 392
= 2199 6
imp 2439 82
all 2440
imp 2441 82
imp 2431 2442
spec 156 17 392
spec 2443 1 2444
mp 114 2445 392
subst 2207 166 5 2250 2446
mp 2191 392 2447
intro 2448
mp 2065 2438 2449
mp 2069 2427 2450
subst 2425 166 5 2250 2451
mp 2421 392 2452
intro 2453
gen 2454
mp 169 2233 2455
intro 2456
dne 2457
mp 2403 392 2458
intro 2459
= 8 2186
imp 2461 82
all 2462
imp 2463 82
spec 95 6 392
subst 2464 0 1 2369 2465
mp 2403 392 2466
intro 2467
mp 165 2460 2468
intro 2469
dne 2470
intro 2471
gen 2472
intro 2473
gen 2474
mp 2407 2417 2475
mp 180 2398 2476
intro 2477
= 166 0
imp 2479 82
= 6 166
imp 2481 82
all 2482
imp 2483 82
imp 2480 2484
imp 171 2485
all 2486
= 0 0
imp 2488 82
= 0 166
imp 2490 82
all 2491
imp 2492 82
imp 2489 2493
ind 171
refl 0
law 2496
mp 2488 392 2497
intro 2498
dne 2499
intro 2500
mp 2494 2495 2501
= 166 166
spec 2482 1 392
refl 166
law 2505
mp 2503 2504 2506
intro 2507
intro 2508
intro 2509
gen 2510
mp 2487 2502 2511
mp 172 2478 2512
intro 2513
nz 1
law 2515
+ 5 166
= 2517 766
+ 1 6
= 2519 2287
= 6 0
imp 2520 2521
+ 1 149
= 2523 13
= 149 5
imp 2524 2525
all 2526
spec 46 166 392
spec 2527 0 2528
spec 2522 5 2529
+ 17 6
= 2531 1
+ 149 5
= 2533 1
= 1 2371
refl 766
law 2536
subst 2535 766 5 768 2537
subst 2534 5 766 2538 392
+ 318 13
= 1 2533
+ 318 17
+ 2542 5
= 2543 1
+ 318 18
= 2545 2256
refl 2316
law 2547
subst 2546 8 13 1777 2548
+ 2542 1
+ 318 25
= 2550 2551
spec 2318 5 2319
spec 2552 1 2553
subst 2544 2316 2540 2549 2554
= 2533 13
= 149 1
spec 1775 318 1776
+ 17 318
= 1 2559
= 2559 1
s 2371
= 2562 166
refl 2289
law 2564
subst 2563 766 5 768 2565
addS 5 0
law 2567
subst 2561 2289 6 2566 2568
refl 2284
law 2570
subst 2560 2284 6 2569 2571
subst 2557 2284 2258 2558 2572
refl 7
law 2574
subst 2556 6 2258 2573 2575
subst 2534 2315 2540 2555 2576
subst 2541 7 2540 2577 2575
+ 5 2256
+ 17 2258
= 2580 1
+ 17 2256
= 2582 2551
+ 105 8
+ 5 106
= 2584 2585
all 2586
spec 34 5 392
spec 2587 318 2588
spec 2583 1 2589
subst 2581 2316 2540 2549 2590
= 2531 25
refl 2517
law 2593
subst 2592 166 2256 2302 2594
subst 2532 2579 2540 2591 2595
subst 2532 2540 7 2578 2596
subst 2532 7 766 2539 2597
mp 2518 2530 2598
mp 2479 2516 2599
mp 82 392 2600
intro 2601
gen 2602
mp 160 392 2603
intro 2604
dne 2605
intro 2606
gen 2607
mp 163 2514 2608
intro 2609
= 2187 149
imp 2611 82
all 2612
imp 2613 82
spec 2612 1 392
+ 2186 5
= 2616 166
= 1 139
refl 25
law 2619
subst 2618 25 5 392 2620
subst 2247 5 25 2621 2249
= 2616 1
+ 318 42
s 25
s 139
= 1 2626
= 2626 1
+ 42 318
+ 1277 318
= 2630 1
+ 1 2542
= 2579 2316
spec 34 1 392
spec 33 318 2634
spec 2633 17 2635
+ 1 2559
+ 5 2325
= 2638 8
spec 417 318 418
refl 2637
law 2641
subst 2639 2559 2542 2640 2642
+ 1277 1
= 2644 2585
spec 23 1 392
spec 22 17 2646
spec 2645 318 2647
subst 2631 2637 2632 2643 2648
subst 2631 2632 2624 2636 2649
s 42
= 1 2630
+ 42 0
s 2653
+ 1277 0
s 2655
= 2656 166
add0 42
law 2658
refl 2654
law 2660
subst 2657 2653 42 2659 2661
addS 42 0
law 2663
subst 2631 2654 2651 2662 2664
refl 2629
law 2666
subst 2652 2629 2651 2665 2667
= 2626 166
refl 2625
law 2670
subst 2669 25 42 1312 2671
subst 2628 2651 2629 2668 2672
subst 2628 2629 2624 2650 2673
subst 2627 2625 2624 2674 2671
+ 2308 5
= 2676 1
+ 318 139
= 2678 2256
refl 2551
law 2680
subst 2679 25 42 1312 2681
= 2309 2261
spec 2318 17 2319
spec 2683 1 2684
subst 2677 2551 2624 2682 2685
= 2616 13
= 2186 1
= 1 2325
= 2325 1
= 2331 166
refl 2562
law 2692
subst 2691 2371 17 2373 2693
addS 17 0
law 2695
subst 2690 2562 149 2694 2696
refl 2559
law 2698
subst 2689 2559 149 2697 2699
subst 2688 2559 2542 2640 2700
refl 150
law 2702
subst 2687 149 2542 2701 2703
subst 2623 2550 2624 2686 2704
subst 2623 2624 2625 2675 2705
subst 2617 25 5 2622 2706
mp 151 2615 2707
intro 2708
mp 2614 392 2709
intro 2710
gen 2711
mp 100 392 2712
intro 2713
dne 2714
intro 2715
gen 2716
gen 2717
mp 157 2610 2718
intro 2719
spec 123 1 392
+ 106 5
= 2722 18
= 1821 106
= 1661 105
imp 2724 2725
+ 239 17
+ 2727 1
= 2728 8
= 2727 5
imp 2729 2730
all 2731
spec 40 106 392
spec 2732 17 2733
spec 2726 5 2734
+ 1661 17
= 2736 1
+ 1 1277
+ 1203 5
= 1 2739
= 2739 1
+ 1576 5
= 2742 1
+ 5 416
spec 2587 1 2588
spec 32 105 2745
+ 17 1661
= 2747 25
refl 2585
law 2749
subst 2748 106 416 2264 2750
+ 1576 1
+ 17 121
= 2752 2753
= 140 2584
all 2755
spec 23 5 392
spec 2756 105 2757
spec 2754 1 2758
subst 2743 2585 2744 2751 2759
subst 2743 2744 2738 2746 2760
= 2739 13
refl 140
law 2763
subst 2762 139 1277 1601 2764
subst 2741 2644 2738 2761 2765
subst 2740 140 2738 2766 2764
+ 416 5
+ 5 120
+ 2769 17
= 2770 1
+ 1 139
+ 5 1203
= 2773 8
refl 2772
law 2775
subst 2774 139 1277 1601 2776
+ 2769 1
+ 5 121
= 2778 2779
spec 22 105 2646
spec 2780 5 2781
subst 2771 2772 2738 2777 2782
= 2736 42
refl 2722
law 2785
subst 2784 106 416 2264 2786
subst 2737 2768 2738 2783 2787
subst 2737 2738 140 2767 2788
subst 2737 140 18 392 2789
mp 2723 2735 2790
mp 107 2721 2791
intro 2792
mp 125 392 2793
intro 2794
gen 2795
mp 143 392 2796
intro 2797
dne 2798
intro 2799
gen 2800
gen 2801
gen 2802
mp 148 2720 2803
intro 2804
* 239 105
+ 2806 1
= 2807 126
imp 2808 82
all 2809
imp 2810 82
* 464 120
+ 2812 1
= 2813 2806
imp 2814 82
all 2815
imp 2816 82
+ 865 275
+ 2806 2818
= 2819 126
spec 2815 2818 392
* 17 120
+ 2822 57
+ 2812 2823
= 2824 751
= 1 239
+ 464 17
= 1 2827
refl 1832
law 2829
subst 2828 1832 120 392 2830
refl 120
law 2832
subst 2826 120 1832 2831 2833
* 2827 5
+ 2822 2835
+ 2812 2836
* 2827 1
= 2837 2838
= 1 1661
refl 106
law 2841
subst 2840 106 17 392 2842
subst 1802 17 106 2843 1804
= 2837 1
* 1 239
* 105 239
+ 865 2847
+ 2846 2848
+ 57 2849
* 1832 106
* 2827 1661
= 1 2852
= 2852 1
+ 5 239
* 2855 416
+ 17 464
* 2857 2769
= 2858 1
+ 57 865
+ 2846 2847
+ 2860 2861
+ 396 2822
* 120 464
+ 1008 2864
+ 2863 2865
= 2866 1
+ 865 2861
+ 57 2868
+ 2822 2865
+ 396 2870
+ 396 1
= 2871 2872
+ 1008 1
+ 2822 2874
+ 2822 1
+ 1008 2876
= 2875 2877
+ 2847 8
+ 2847 1
+ 5 2880
= 2879 2881
all 2882
spec 34 865 392
spec 2883 2846 2884
spec 2878 2847 2885
refl 2869
law 2887
subst 2873 2868 2849 2886 2888
+ 2863 1
+ 396 2876
= 2890 2891
+ 342 5
+ 2893 1
+ 342 8
= 2894 2895
all 2896
spec 23 57 392
spec 2897 865 2898
spec 2892 2861 2899
subst 2867 2869 2850 2889 2900
* 5 416
* 239 416
+ 2902 2903
* 17 2769
* 464 2769
+ 2905 2906
= 2907 1
+ 2860 2903
+ 2863 2906
= 2910 2890
= 2906 1
+ 242 2806
+ 465 2812
= 2914 1
+ 2846 2806
+ 1008 2812
= 2917 2874
= 467 878
spec 59 239 392
spec 2919 105 2920
refl 2916
law 2922
subst 2918 2806 2847 2921 2923
+ 1 2812
= 2914 2925
spec 2919 1 2920
refl 2913
law 2928
subst 2926 242 2846 2927 2929
subst 2915 2916 2861 2924 2930
* 464 8
+ 465 467
= 2932 2933
spec 2124 1 2125
spec 2934 105 2935
subst 2912 2913 2861 2931 2936
refl 2909
law 2938
subst 2911 2903 2861 2937 2939
+ 1 2906
= 2907 2941
= 2905 1
+ 52 865
+ 62 2822
+ 1 2822
= 2945 2946
refl 2944
law 2948
subst 2947 52 57 424 2949
* 105 8
+ 128 200
= 2951 2952
all 2953
spec 67 5 392
spec 2954 1 2955
spec 65 105 2956
subst 2943 2944 2860 2950 2957
refl 2904
law 2959
subst 2942 2902 2860 2958 2960
subst 2908 2909 2862 2940 2961
* 2857 1
+ 63 467
= 2963 2964
* 139 1
+ 200 52
= 2966 2967
all 2968
spec 73 5 392
spec 2969 239 2970
spec 2965 416 2971
subst 2859 2904 2862 2962 2972
subst 2859 2862 2850 2901 2973
* 2855 106
* 2857 1661
= 2976 2963
refl 2975
law 2978
subst 2977 106 416 2264 2979
* 1 1661
= 2852 2981
spec 1381 5 1382
refl 2851
law 2984
subst 2982 1832 2855 2983 2985
subst 2854 2975 2856 2980 2986
subst 2854 2856 2850 2974 2987
subst 2853 2851 2850 2988 2985
+ 2846 865
+ 57 2990
+ 2847 2991
+ 1008 2822
+ 396 2993
+ 2864 2994
= 2995 1
+ 2847 2990
+ 57 2997
+ 2864 2993
+ 396 2999
= 3000 2872
= 2999 1
+ 2847 865
+ 2846 3003
+ 2864 2822
+ 1008 3005
= 3006 2874
+ 2864 1
+ 1 2864
= 3008 3009
spec 15 2847 392
spec 3010 865 3011
refl 3004
law 3013
subst 3007 3003 2848 3012 3014
+ 2864 2874
+ 1008 3008
= 3016 3017
* 239 652
+ 3019 8
+ 3019 1
+ 5 3021
= 3020 3022
all 3023
spec 34 2847 392
spec 3024 2846 3025
spec 3018 865 3026
subst 3002 3004 2849 3015 3027
refl 2998
law 3029
subst 3001 2997 2849 3028 3030
+ 2864 2872
+ 396 3008
= 3032 3033
spec 3024 57 3025
spec 3034 2990 3035
subst 2996 2998 2850 3031 3036
* 1832 1
+ 865 3038
+ 2847 3039
+ 2864 2836
= 3041 3008
= 2836 1
+ 57 2846
+ 865 3044
+ 396 1008
+ 2822 3046
= 3047 1
+ 865 2846
+ 57 3049
+ 2822 1008
+ 396 3051
= 3052 2872
= 2876 2946
spec 15 865 392
spec 3054 2846 3055
refl 3050
law 3057
subst 3053 3049 2990 3056 3058
+ 2822 2872
= 3060 2891
spec 2883 57 2884
spec 3061 2846 3062
subst 3048 3050 2991 3059 3063
= 2836 2876
= 2835 1
* 2855 1
* 2857 5
= 3068 1
+ 52 242
+ 62 465
= 3071 1
+ 57 242
+ 396 465
= 3074 2872
refl 3073
law 3076
subst 3075 242 2846 2927 3077
= 3071 2093
refl 3070
law 3080
subst 3079 52 57 424 3081
subst 3072 3073 3044 3078 3082
spec 2965 1 2971
subst 3069 3070 3044 3083 3084
= 2835 57
refl 3038
law 3087
subst 3086 1832 2855 2983 3088
subst 3066 3067 3044 3085 3089
refl 3039
law 3091
subst 3065 3038 3044 3090 3092
subst 3043 3045 2991 3064 3093
refl 3040
law 3095
subst 3042 3039 2991 3094 3096
+ 1 2836
= 2837 3098
+ 2806 3039
refl 3100
law 3101
subst 3099 2806 2847 2921 3102
subst 2845 3040 2992 3097 3103
subst 2845 2992 2850 3037 3104
subst 2845 2850 2851 2989 3105
subst 2839 106 17 2844 3106
subst 2825 1832 120 2834 3107
mp 2820 2821 3108
intro 3109
mp 2817 392 3110
intro 3111
gen 3112
mp 109 392 3113
intro 3114
dne 3115
mp 2811 392 3116
intro 3117
gen 3118
mp 124 392 3119
intro 3120
dne 3121
intro 3122
intro 3123
gen 3124
gen 3125
gen 3126
gen 3127
mp 138 2805 3128
intro 3129
= 121 17
imp 3131 82
all 3132
imp 3133 82
= 998 105
imp 3135 82
all 3136
imp 3137 82
+ 120 8
= 3139 17
spec 3136 8 392
+ 239 18
= 3142 1
= 3142 13
= 1 120
= 1 2727
refl 1661
law 3147
subst 3146 1661 105 392 3148
refl 105
law 3150
subst 3145 105 1661 3149 3151
+ 1 2769
+ 2727 5
= 1 3154
= 3154 1
+ 17 239
+ 3157 5
= 3158 1
+ 5 858
spec 32 120 2745
+ 17 1832
= 3162 25
spec 1000 1 1001
refl 2779
law 3165
subst 3163 121 858 3164 3166
+ 3157 1
+ 17 998
= 3168 3169
spec 2756 120 2757
spec 3170 1 3171
subst 3159 2779 3160 3167 3172
subst 3159 3160 3153 3161 3173
= 3154 13
spec 1000 5 1001
refl 1821
law 3177
subst 3175 1661 2769 3176 3178
subst 3156 2778 3153 3174 3179
subst 3155 1821 3153 3180 3178
+ 120 13
+ 239 1741
= 3183 1
+ 1 1661
+ 5 2727
= 3186 8
refl 3185
law 3188
subst 3187 1661 2769 3176 3189
spec 1269 1 1270
spec 2273 5 3191
subst 3184 3185 3153 3190 3192
= 3142 998
refl 3139
law 3195
subst 3194 8 13 1777 3196
subst 3143 3182 3153 3193 3197
subst 3143 3153 1821 3181 3198
subst 3144 1661 105 3152 3199
subst 3143 106 17 2844 3200
mp 3140 3141 3201
intro 3202
mp 3138 392 3203
intro 3204
gen 3205
mp 109 392 3206
intro 3207
dne 3208
mp 3134 392 3209
intro 3210
gen 3211
mp 109 392 3212
intro 3213
dne 3214
intro 3215
intro 3216
gen 3217
gen 3218
gen 3219
mp 119 3130 3220
intro 3221
= 766 1
spec 99 0 392
= 2371 1
subst 3225 5 1 392 768
mp 3223 3224 3226
intro 3227
intro 3228
gen 3229
gen 3230
mp 104 3222 3231
intro 3232
spec 93 1 392
spec 3 1 392
mp 3 3234 3235
intro 3236
gen 3237
mp 96 3233 3238
intro 3239
= 2287 1
spec 88 0 392
mp 3241 3242 2292
intro 3243
gen 3244
mp 91 3240 3245
intro 3246
* 1 0
= 3248 0
spec 83 0 392
mul0 1
law 3251
mp 3249 3250 3252
intro 3253
gen 3254
mp 86 3247 3255
intro 3256
* 62 166
* 5 166
* 17 3259
= 3258 3260
imp 77 3261
all 3262
* 52 0
* 5 3248
= 3264 3265
ind 77
* 62 0
= 3268 1
= 0 1
= 398 63
= 1 406
refl 3248
law 3273
subst 3272 3248 0 3252 3274
refl 406
law 3276
subst 3271 0 3248 3275 3277
= 1 398
subst 3279 406 0 439 3277
subst 3270 406 3265 3278 3280
mul0 52
law 3282
subst 3269 0 3265 3281 3283
mp 3266 3267 3284
* 820 6
= 3286 1
+ 75 62
* 820 5
+ 3289 820
= 3290 1
+ 76 62
* 105 62
+ 3293 820
= 3294 1
+ 52 5
* 17 3296
+ 62 17
* 105 3298
= 3299 200
* 17 6
= 1 3301
mulS 5 1
law 3303
refl 3259
law 3305
subst 3302 3259 3296 3304 3306
refl 3297
law 3308
subst 3300 3296 3259 3307 3309
= 1 3299
+ 62 1
* 105 3312
+ 3293 200
= 3313 3314
* 120 8
+ 273 275
= 3316 3317
all 3318
spec 67 17 392
spec 3319 52 3320
spec 3315 5 3321
subst 3311 3297 3292 3322 3309
subst 3295 3297 3260 3310 3323
+ 1 820
= 3290 3325
refl 3288
law 3327
subst 3326 75 76 392 3328
subst 3291 3292 3260 3324 3329
mulS 62 1
law 3331
subst 3287 3288 3260 3330 3332
intro 3333
gen 3334
mp 3263 3285 3335
gen 3336
gen 3337
mp 80 3257 3338
intro 3339
* 1787 5
= 3341 1
* 1 18
* 5 1787
= 3344 1
+ 421 57
+ 865 396
= 3347 1
+ 63 57
+ 128 396
+ 128 1
= 3350 3351
spec 59 1 392
spec 58 5 3353
refl 3349
law 3355
subst 3352 57 52 3354 3356
+ 1 396
= 3347 3358
spec 58 17 3353
refl 3346
law 3361
subst 3359 421 63 3360 3362
subst 3348 3349 70 3357 3363
* 5 106
+ 865 52
= 3365 3366
spec 67 1 392
spec 66 17 3368
spec 3367 5 3369
subst 3345 3346 70 3364 3370
* 1787 1
* 1 1787
= 3372 3373
spec 59 18 392
spec 3374 1 3375
subst 3342 3343 70 3371 3376
gen 3377
gen 3378
gen 3379
mp 74 3340 3380
intro 3381
* 17 2517
* 17 166
+ 62 3384
= 3383 3385
imp 65 3386
all 3387
* 5 2287
+ 52 406
= 3389 3390
ind 65
* 17 766
= 3393 1
= 62 1
+ 52 0
+ 62 0
= 3397 3312
refl 3396
law 3399
subst 3398 0 406 3280 3400
= 1 3397
add0 52
law 3403
subst 3402 3396 52 3404 3400
subst 3395 3396 3390 3401 3405
= 3393 63
refl 3389
law 3408
subst 3407 2287 1 2292 3409
subst 3394 52 3390 3406 3410
mp 3391 3392 3411
* 105 2531
= 3413 1
* 17 9
s 18
* 105 3416
= 3417 1
+ 61 17
* 105 18
+ 3420 105
= 3421 1
+ 64 17
+ 820 128
+ 3424 105
= 3425 1
+ 63 17
+ 62 3427
+ 128 105
+ 820 3429
+ 820 1
= 3430 3431
* 105 6
= 1 3433
mulS 17 1
law 3435
refl 3384
law 3437
subst 3434 3384 3427 3436 3438
refl 3428
law 3440
subst 3432 3427 3384 3439 3441
+ 3424 1
+ 820 3351
= 3443 3444
* 120 105
+ 3446 5
+ 3447 1
+ 3446 8
= 3448 3449
all 3450
spec 23 62 392
spec 3451 63 3452
spec 3445 17 3453
subst 3426 3428 3385 3442 3454
= 3421 416
refl 3419
law 3457
subst 3456 61 64 392 3458
subst 3422 3423 3385 3455 3459
mulS 17 8
law 3461
subst 3418 3419 3385 3460 3462
= 3413 200
addS 5 1
law 3465
refl 3383
law 3467
subst 3464 2517 9 3466 3468
subst 3414 3415 3385 3463 3469
intro 3470
gen 3471
mp 3388 3412 3472
gen 3473
gen 3474
mp 68 3382 3475
intro 3476
* 166 5
= 3259 3478
imp 58 3479
all 3480
= 3248 48
ind 58
= 406 1
* 0 5
= 1 3485
spec 49 1 392
refl 48
law 3488
subst 3486 48 0 3487 3489
subst 3484 0 48 3490 3252
mp 3482 3483 3491
= 3301 1
= 3298 1
+ 57 5
* 6 17
= 1 3496
spec 55 1 392
spec 54 5 3498
refl 3478
law 3500
subst 3497 3478 3495 3499 3501
= 3298 42
refl 3296
law 3504
subst 3503 52 57 392 3505
subst 3494 3495 3478 3502 3506
subst 3493 3296 3478 3507 3304
intro 3508
gen 3509
mp 3481 3492 3510
gen 3511
mp 60 3477 3512
intro 3513
* 6 166
+ 3259 166
= 3515 3516
imp 54 3517
all 3518
* 166 0
+ 3248 0
= 3520 3521
ind 54
* 6 0
= 3524 1
+ 406 0
= 1 3526
add0 3248
law 3528
refl 3521
law 3530
subst 3527 3521 3248 3529 3531
subst 3270 3248 3521 3532 3275
mul0 166
law 3534
subst 3525 0 3521 3533 3535
mp 3522 3523 3536
* 149 6
= 3538 1
+ 51 6
* 149 5
+ 3541 149
= 3542 1
+ 53 6
+ 62 5
+ 3545 149
= 3546 1
+ 53 5
s 3548
+ 3545 17
s 3550
= 3551 1
+ 3296 1
s 3553
+ 3298 5
s 3555
= 3556 1
+ 3296 166
+ 3298 6
= 3559 2519
refl 3558
law 3561
subst 3560 3296 3259 3307 3562
= 1 3559
addS 3296 1
law 3565
subst 3564 3558 3554 3566 3562
subst 3557 3558 3516 3563 3567
= 3551 166
+ 3545 1
+ 3312 5
= 3570 3571
+ 820 5
+ 3573 1
+ 3431 5
= 3574 3575
all 3576
spec 29 52 392
spec 3577 1 3578
spec 3572 5 3579
refl 3549
law 3581
subst 3569 3548 3553 3580 3582
subst 3552 3554 3516 3568 3583
addS 53 5
law 3585
subst 3547 3549 3516 3584 3586
= 3542 2523
refl 3540
law 3589
subst 3588 51 53 392 3590
subst 3543 3544 3516 3587 3591
mulS 6 1
law 3593
subst 3539 3540 3516 3592 3594
intro 3595
gen 3596
mp 3519 3537 3597
gen 3598
mp 56 3514 3599
intro 3600
* 0 166
= 3602 0
imp 49 3603
all 3604
* 0 0
= 3606 0
ind 49
mul0 0
law 3609
mp 3607 3608 3610
* 0 6
= 3612 1
+ 48 0
+ 3485 0
= 3615 1
add0 48
law 3617
subst 3616 48 0 392 3618
mulS 0 1
law 3620
subst 3613 3614 0 3619 3621
intro 3622
gen 3623
mp 3605 3611 3624
mp 50 3601 3625
intro 3626
= 106 25
= 105 17
imp 3628 3629
= 121 8
= 120 5
imp 3631 3632
all 3633
spec 40 17 392
spec 3634 5 3635
spec 3630 1 3636
= 139 1
= 1277 1
spec 14 5 2282
subst 3639 13 8 3640 392
subst 3638 42 8 3641 1312
mp 36 3637 3642
intro 3643
gen 3644
gen 3645
gen 3646
mp 47 3627 3647
intro 3648
+ 17 166
= 3650 2517
imp 3651 37
imp 38 3652
all 3653
= 766 2287
imp 3655 97
ind 38
subst 3225 2287 1 2292 392
subst 743 766 1 3658 2538
intro 3659
mp 3656 3657 3660
= 2625 9
inj 25 8
law 3663
+ 105 6
= 3665 1
subst 3666 2517 9 3466 392
= 1 3665
addS 17 1
law 3669
refl 3650
law 3671
subst 3668 3650 2625 3670 3672
subst 2628 3650 9 3667 3673
mp 3662 3664 3674
mp 36 392 3675
intro 3676
intro 3677
gen 3678
mp 3654 3661 3679
gen 3680
gen 3681
mp 41 3649 3682
intro 3683
+ 105 18
= 3685 1
+ 1787 5
= 3687 1
+ 1741 1
+ 1887 1
+ 17 106
= 3690 3691
spec 2756 17 2757
spec 3692 1 3693
= 3687 13
spec 417 5 418
refl 19
law 3697
subst 3695 18 1741 3696 3698
subst 3688 3689 31 3694 3699
= 1 3687
+ 1787 1
+ 105 25
= 3702 3703
= 1821 3139
all 3705
spec 23 17 392
spec 3706 5 3707
spec 3704 1 3708
subst 3701 19 20 3709 3698
subst 3686 19 31 3700 3710
gen 3711
gen 3712
gen 3713
mp 35 3684 3714
intro 3715
+ 17 13
+ 139 17
= 1 3718
spec 3706 1 3707
spec 2755 5 3720
refl 26
law 3722
subst 3719 26 3717 3721 3723
= 3685 106
refl 20
law 3726
subst 3725 8 13 1777 3727
subst 3686 3717 26 3724 3728
subst 3688 20 26 3729 3709
gen 3730
gen 3731
gen 3732
mp 30 3716 3733
intro 3734
+ 18 166
+ 17 2517
= 3736 3737
imp 21 3738
all 3739
+ 8 0
+ 5 2287
= 3741 3742
ind 21
+ 18 0
= 3745 1
= 18 25
= 1 766
refl 2287
law 3749
subst 3748 2287 1 2292 3750
refl 8
law 3752
subst 3747 1 2287 3751 3753
add0 8
law 3755
subst 3746 8 3742 3754 3756
mp 3743 3744 3757
+ 1787 6
= 3759 1
s 19
s 3687
= 3762 1
s 20
s 3685
= 3765 1
+ 17 9
+ 105 3416
= 3768 106
= 1 2531
subst 3770 2517 9 3466 2594
refl 3767
law 3772
subst 3769 9 2517 3771 3773
= 1 3768
addS 17 8
law 3776
subst 3775 3767 3764 3777 3773
subst 3766 3767 3737 3774 3778
= 3762 166
refl 3761
law 3781
subst 3780 19 20 392 3782
subst 3763 3764 3737 3779 3783
addS 18 1
law 3785
subst 3760 3761 3737 3784 3786
intro 3787
gen 3788
mp 3740 3758 3789
gen 3790
gen 3791
mp 24 3735 3792
intro 3793
+ 166 5
= 2517 3795
imp 14 3796
all 3797
= 2287 2
ind 14
= 1 1822
refl 2
law 3802
subst 3801 2 1 3235 3803
subst 3223 1 2 3804 2292
mp 3799 3800 3805
= 3416 1
s 13
+ 6 17
= 1 3809
spec 11 1 392
spec 10 5 3811
refl 3795
law 3813
subst 3810 3795 3808 3812 3814
= 3416 166
refl 9
law 3817
subst 3816 8 13 392 3818
subst 3807 3808 3795 3815 3819
subst 2532 9 3795 3820 3466
intro 3821
gen 3822
mp 3798 3806 3823
gen 3824
mp 16 3794 3825
intro 3826
+ 6 166
s 2517
= 3828 3829
imp 10 3830
all 3831
+ 166 0
= 3833 2288
ind 10
+ 6 0
= 3836 1
subst 2481 1 2287 3751 2506
add0 166
law 3839
subst 3837 166 2288 3838 3840
mp 3834 3835 3841
+ 149 6
= 3843 1
s 7
s 2533
= 3846 1
s 9
s 3416
= 3849 166
refl 3848
law 3851
subst 3850 9 2517 3771 3852
= 3846 166
refl 3845
law 3855
subst 3854 7 9 392 3856
subst 3847 3848 3829 3853 3857
addS 6 1
law 3859
subst 3844 3845 3829 3858 3860
intro 3861
gen 3862
mp 3832 3842 3863
gen 3864
mp 12 3827 3865
intro 3866
+ 0 166
= 3868 166
imp 3 3869
all 3870
+ 0 0
= 3872 0
ind 3
add0 0
law 3875
mp 3873 3874 3876
+ 0 6
= 3878 1
s 2
s 1822
= 3881 166
refl 3880
law 3883
subst 3882 2 1 392 3884
addS 0 1
law 3886
subst 3879 3880 166 3885 3887
intro 3888
gen 3889
mp 3871 3877 3890
mp 4 3867 3891"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + (n2 * n1))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = (n0 + (n2 * n1))) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + (n2 * n1)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = (n0 + (n2 * n1)))) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))))))) :=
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
