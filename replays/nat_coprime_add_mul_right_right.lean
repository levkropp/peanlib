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
* 10 3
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
* 17 120
+ 105 356
+ 357 292
= 358 304
imp 359 82
all 360
imp 361 82
imp 362 82
all 363
imp 364 82
* 105 258
+ 120 366
+ 367 259
= 368 271
imp 369 82
all 370
imp 371 82
imp 372 82
all 373
imp 374 82
= 52 258
imp 376 82
all 377
imp 378 82
= 52 367
imp 380 82
all 381
imp 382 82
imp 383 203
imp 379 384
all 385
imp 379 204
all 387
imp 386 388
imp 388 386
imp 390 82
imp 389 391
imp 392 82
imp 375 393
v n6
* 395 5
+ 105 396
* 395 1
+ 17 398
= 397 399
imp 400 82
all 401
imp 402 82
imp 403 82
all 404
imp 405 82
= 52 395
imp 407 82
all 408
imp 409 82
imp 410 207
all 411
imp 410 204
all 413
imp 412 414
imp 414 412
imp 416 82
imp 415 417
imp 418 82
imp 406 419
all 420
* 1 17
+ 5 422
hyp
spec 354 17 424
spec 421 423 425
spec 394 5 426
* 5 105
+ 17 428
* 105 0
+ 429 430
+ 17 219
= 431 432
imp 433 82
all 434
imp 435 82
spec 363 0 424
* 17 0
+ 423 438
+ 5 63
= 439 440
spec 434 1 424
= 431 1
+ 422 5
= 1 242
= 242 1
= 25 42
spec 15 5 424
spec 447 422 448
= 242 25
* 1 105
= 219 451
spec 59 17 424
spec 452 1 453
refl 440
law 455
subst 450 63 422 454 456
subst 446 423 444 449 457
subst 445 440 444 458 456
+ 444 0
add0 444
law 461
+ 444 438
+ 428 17
+ 464 430
+ 464 1
= 465 466
mul0 17
law 468
refl 463
law 470
subst 467 438 0 469 471
+ 1 430
= 431 473
refl 439
law 475
subst 474 423 444 449 476
subst 443 463 460 472 477
subst 443 460 444 462 478
subst 443 444 440 459 479
mp 441 442 480
intro 481
mp 436 437 482
intro 483
mp 365 427 484
gen 485
gen 486
gen 487
intro 488
spec 211 1 424
spec 210 17 490
imp 379 203
imp 332 492
all 493
imp 201 492
all 495
imp 494 496
imp 285 497
imp 410 203
imp 197 499
all 500
imp 201 499
all 502
imp 501 503
imp 406 504
all 505
spec 341 17 424
spec 506 5 507
spec 498 1 508
mp 302 509 424
imp 388 496
spec 211 17 424
spec 511 5 512
mp 344 513 424
mp 335 510 514
mp 337 491 515
intro 516
mp 347 424 517
imp 346 337
spec 211 5 424
spec 519 17 520
imp 197 492
all 522
imp 523 496
imp 278 524
spec 506 1 507
spec 525 5 526
+ 17 259
+ 120 261
= 528 529
imp 530 82
all 531
imp 532 82
imp 533 82
all 534
imp 535 82
imp 285 536
+ 17 396
+ 105 398
= 538 539
imp 540 82
all 541
imp 542 82
imp 543 82
all 544
imp 545 82
imp 406 546
all 547
spec 314 17 424
spec 548 5 549
spec 537 1 550
mp 302 551 424
mp 311 527 552
spec 511 1 512
mp 346 554 424
mp 337 553 555
mp 335 521 556
intro 557
mp 348 518 558
intro 559
intro 560
gen 561
gen 562
gen 563
mp 355 489 564
intro 565
spec 493 1 424
+ 120 62
+ 0 63
= 568 569
imp 570 82
all 571
imp 572 82
imp 573 82
all 574
imp 575 82
spec 256 1 424
spec 255 17 577
+ 105 62
= 579 569
imp 580 82
all 581
imp 582 82
imp 583 82
all 584
imp 585 82
+ 105 63
= 568 587
imp 588 82
all 589
imp 590 82
imp 591 82
all 592
imp 593 82
+ 258 128
+ 120 219
= 595 596
imp 597 82
all 598
imp 599 82
imp 600 82
all 601
imp 602 82
+ 120 128
= 604 432
imp 605 82
all 606
imp 607 82
imp 608 82
all 609
imp 610 82
= 595 432
imp 612 82
all 613
imp 614 82
imp 615 82
all 616
imp 617 82
imp 611 618
imp 603 619
+ 395 292
= 621 304
imp 622 82
all 623
imp 624 82
imp 625 82
all 626
imp 627 82
= 621 295
imp 629 82
all 630
imp 631 82
imp 632 82
all 633
imp 634 82
imp 302 635
imp 628 636
all 637
spec 290 1 424
spec 289 17 639
spec 638 5 640
spec 620 0 641
+ 120 63
= 579 643
imp 644 82
all 645
imp 646 82
imp 647 82
all 648
imp 649 82
= 242 596
imp 651 82
all 652
imp 653 82
imp 654 82
all 655
imp 656 82
imp 611 657
spec 314 1 424
spec 313 5 659
spec 658 17 660
= 270 529
imp 662 82
all 663
imp 664 82
imp 665 82
all 666
imp 667 82
= 63 258
imp 669 82
all 670
imp 671 82
+ 120 396
= 673 399
imp 674 82
all 675
imp 676 82
imp 677 82
all 678
imp 679 82
imp 680 611
imp 672 681
= 219 395
imp 683 82
all 684
imp 685 82
v n7
* 687 5
+ 105 688
* 687 1
+ 17 690
= 689 691
imp 692 82
all 693
imp 694 82
imp 695 82
all 696
imp 697 82
imp 698 302
imp 686 699
all 700
spec 324 1 424
spec 323 105 702
spec 701 5 703
spec 682 17 704
mp 332 705 424
+ 258 396
= 707 399
imp 708 82
all 709
imp 710 82
imp 711 82
all 712
imp 713 82
+ 258 398
= 538 715
imp 716 82
all 717
imp 718 82
imp 719 82
all 720
imp 721 82
imp 714 722
+ 17 688
+ 105 690
= 724 725
imp 726 82
all 727
imp 728 82
imp 729 82
all 730
imp 731 82
imp 698 732
all 733
spec 314 105 424
spec 734 17 735
spec 723 5 736
mp 269 737 424
mp 668 706 738
mp 650 661 739
mp 594 642 740
spec 327 1 424
spec 326 5 742
mp 201 743 424
mp 586 741 744
mp 576 578 745
mp 197 567 746
mp 332 747 424
intro 748
intro 749
gen 750
intro 751
intro 752
gen 753
gen 754
gen 755
mp 342 566 756
intro 757
+ 0 294
= 293 759
imp 760 82
all 761
imp 762 82
imp 763 82
all 764
imp 765 82
+ 17 430
= 767 243
imp 768 82
all 769
imp 770 82
spec 764 0 424
+ 5 438
= 773 569
spec 769 1 424
= 767 1
= 17 1
= 128 1
+ 0 128
= 1 779
= 779 1
+ 0 422
spec 3 422 424
= 779 2
refl 569
law 785
subst 784 63 422 454 786
subst 781 782 422 783 787
subst 780 569 422 788 786
subst 778 422 569 789 454
= 1 128
refl 63
law 792
subst 791 63 5 424 793
subst 777 63 569 790 794
+ 5 0
add0 5
law 797
= 767 25
refl 773
law 800
subst 799 438 0 469 801
subst 776 796 5 798 802
subst 776 5 569 795 803
mp 774 775 804
intro 805
mp 771 772 806
intro 807
mp 766 424 808
intro 809
gen 810
mp 253 424 811
intro 812
dne 813
intro 814
gen 815
gen 816
mp 328 758 817
intro 818
= 673 539
imp 820 82
all 821
imp 822 82
imp 823 82
all 824
imp 825 82
+ 258 688
+ 120 690
= 827 828
imp 829 82
all 830
imp 831 82
imp 832 82
all 833
imp 834 82
v n8
* 836 5
+ 395 837
* 836 1
+ 258 839
= 838 840
imp 841 82
all 842
imp 843 82
imp 844 82
all 845
imp 846 82
* 105 17
* 687 848
+ 258 849
= 850 828
imp 851 82
all 852
imp 853 82
spec 845 62 424
* 395 62
+ 120 856
* 395 63
+ 105 858
= 857 859
spec 852 63 424
= 850 1
* 395 17
* 863 5
+ 120 864
* 687 105
* 866 17
+ 258 867
= 868 1
+ 258 863
= 870 1
= 673 1
* 863 1
+ 105 873
* 866 5
+ 120 875
= 876 1
* 17 395
* 1 878
+ 879 105
* 687 128
+ 120 881
= 1 882
= 882 1
+ 105 879
+ 1 120
= 121 886
spec 15 105 424
spec 887 879 888
= 882 121
= 881 1
* 395 422
* 687 428
= 893 1
* 1 863
* 5 866
= 896 52
* 1 687
= 690 898
spec 59 395 424
spec 899 17 900
refl 895
law 902
subst 897 863 878 901 903
* 1 395
* 905 17
* 5 687
* 907 1
* 5 690
= 908 909
spec 79 1 424
spec 78 395 911
spec 910 17 912
* 398 17
* 688 105
= 915 451
spec 899 1 900
refl 914
law 918
subst 916 398 905 917 919
= 1 915
* 688 1
* 687 52
= 922 923
* 837 1
* 836 52
= 925 926
all 927
spec 79 395 424
spec 928 1 929
spec 924 17 930
subst 921 914 892 931 919
subst 894 914 906 920 932
subst 894 906 895 913 933
subst 894 895 879 904 934
= 881 690
refl 858
law 937
subst 936 63 422 454 938
subst 891 892 879 935 939
refl 859
law 941
subst 890 858 879 940 942
subst 884 885 880 889 943
subst 883 859 880 944 942
= 876 121
= 875 1
* 878 1
* 105 687
* 949 5
= 950 1
* 17 905
* 105 907
= 953 1
* 422 395
* 428 1
* 5 219
= 956 957
spec 78 17 911
spec 958 395 959
* 63 395
* 128 687
= 962 898
refl 961
law 964
subst 963 63 422 454 965
= 1 962
* 128 1
* 105 52
= 968 969
* 292 1
* 120 52
= 971 972
all 973
spec 79 17 424
spec 974 1 975
spec 970 395 976
subst 967 961 952 977 965
subst 954 961 955 966 978
subst 954 955 879 960 979
* 17 398
* 105 688
= 982 219
refl 981
law 984
subst 983 398 905 917 985
* 949 1
* 105 690
= 987 988
spec 974 395 975
spec 989 1 990
subst 951 981 952 986 991
subst 951 952 879 980 992
= 875 57
refl 873
law 995
subst 994 863 878 901 996
subst 947 948 879 993 997
refl 874
law 999
subst 946 873 879 998 1000
subst 877 885 880 889 1001
subst 877 880 859 945 1002
+ 120 57
= 673 1004
= 1 866
refl 863
law 1007
subst 1006 863 258 424 1008
refl 262
law 1010
subst 1005 258 863 1009 1011
subst 872 874 859 1003 1012
subst 871 262 859 1013 424
+ 258 422
= 868 1015
refl 865
law 1017
subst 1016 863 258 424 1018
subst 869 260 859 1014 1019
* 5 878
+ 1021 120
= 1 868
+ 120 1021
+ 258 1
+ 1 258
= 1025 1026
spec 15 120 424
spec 1027 1021 1028
= 868 1025
= 867 1
* 878 5
* 949 17
= 1033 1
* 5 395
* 17 1035
* 17 687
* 105 1037
= 1038 1
* 5 17
* 1040 395
* 17 105
* 1042 1
* 17 219
= 1043 1044
all 970
spec 79 5 424
spec 1046 17 1047
spec 1045 395 1048
* 62 395
* 848 687
= 1051 898
spec 452 5 453
refl 1050
law 1054
subst 1052 62 1040 1053 1055
= 1 1051
* 848 1
* 105 63
= 1058 1059
spec 974 5 975
spec 1060 395 1061
subst 1057 1050 1036 1062 1055
subst 1039 1050 1041 1056 1063
subst 1039 1041 1021 1049 1064
* 17 396
* 687 17
* 105 1067
= 1068 219
spec 899 5 900
refl 1066
law 1071
subst 1069 396 1035 1070 1072
spec 989 5 990
subst 1034 1066 1036 1073 1074
subst 1034 1036 1021 1065 1075
= 867 422
refl 864
law 1078
subst 1077 863 878 901 1079
subst 1031 1032 1021 1076 1080
subst 1030 864 1021 1081 1018
subst 869 1024 1022 1029 1082
subst 1023 865 1022 1083 1018
= 850 1025
= 849 1
* 395 1040
* 687 1042
= 1088 1
* 5 863
* 17 866
= 1091 63
refl 1090
law 1093
subst 1092 863 878 901 1094
* 1035 17
* 1037 1
* 17 690
= 1097 1098
spec 1046 395 1047
spec 1099 17 1100
* 396 17
* 1067 105
= 1103 451
refl 1102
law 1105
subst 1104 396 1035 1070 1106
= 1 1103
* 1067 1
* 687 63
= 1109 1110
spec 928 5 929
spec 1111 17 1112
subst 1108 1102 1087 1113 1106
subst 1089 1102 1096 1107 1114
subst 1089 1096 1090 1101 1115
subst 1089 1090 1021 1095 1116
= 849 690
refl 856
law 1119
subst 1118 62 1040 1053 1120
subst 1086 1087 1021 1117 1121
refl 857
law 1123
subst 1085 856 1021 1122 1124
subst 862 1024 1022 1029 1125
subst 862 1022 865 1084 1126
subst 862 865 859 1020 1127
mp 860 861 1128
intro 1129
mp 854 855 1130
intro 1131
mp 847 424 1132
intro 1133
gen 1134
mp 265 424 1135
intro 1136
dne 1137
mp 835 424 1138
intro 1139
gen 1140
mp 268 424 1141
intro 1142
dne 1143
mp 826 424 1144
intro 1145
gen 1146
mp 318 424 1147
intro 1148
dne 1149
intro 1150
intro 1151
gen 1152
gen 1153
gen 1154
gen 1155
mp 325 819 1156
intro 1157
= 673 715
imp 1159 82
all 1160
imp 1161 82
imp 1162 82
all 1163
imp 1164 82
spec 1163 1 424
= 295 293
spec 663 5 424
* 258 17
+ 120 1169
= 1 1170
refl 293
law 1172
subst 1171 293 295 424 1173
mp 1167 1168 1174
intro 1175
mp 665 1166 1176
intro 1177
mp 1165 424 1178
intro 1179
gen 1180
mp 298 424 1181
intro 1182
dne 1183
mp 668 424 1184
intro 1185
gen 1186
mp 301 424 1187
intro 1188
dne 1189
intro 1190
gen 1191
gen 1192
gen 1193
mp 315 1158 1194
intro 1195
= 707 539
imp 1197 82
all 1198
imp 1199 82
imp 1200 82
all 1201
imp 1202 82
+ 395 688
= 1204 828
imp 1205 82
all 1206
imp 1207 82
imp 1208 82
all 1209
imp 1210 82
+ 687 837
= 1212 840
imp 1213 82
all 1214
imp 1215 82
imp 1216 82
all 1217
imp 1218 82
v n9
* 1220 5
+ 836 1221
* 1220 1
+ 395 1223
= 1222 1224
imp 1225 82
all 1226
imp 1227 82
imp 1228 82
all 1229
imp 1230 82
+ 120 17
* 836 1232
+ 687 1233
= 1234 840
imp 1235 82
all 1236
imp 1237 82
spec 1229 139 424
* 687 139
+ 395 1240
* 687 25
+ 120 1242
= 1241 1243
spec 1236 25 424
= 1234 1
+ 395 866
+ 1247 688
* 836 120
+ 687 1249
* 836 17
+ 1250 1251
= 1252 1
+ 258 1067
+ 1254 688
* 836 105
+ 395 1256
+ 1257 1251
= 1258 1
+ 827 1067
+ 395 1251
+ 1261 1256
= 1262 1
+ 828 1067
+ 258 837
+ 1265 1256
= 1266 1
+ 1037 120
+ 898 1268
* 836 139
+ 258 1270
= 1 1271
= 1271 1
+ 898 1037
+ 120 1274
* 5 836
* 105 836
+ 1276 1277
+ 258 1278
= 1279 1
+ 120 1037
+ 898 1281
+ 258 1277
+ 1276 1283
+ 1276 1
= 1284 1285
spec 1027 1037 1028
refl 1282
law 1288
subst 1286 1281 1268 1287 1289
+ 258 1285
+ 1276 1025
= 1291 1292
+ 395 8
+ 395 1
+ 5 1295
= 1294 1296
all 1297
spec 34 120 424
spec 1298 898 1299
spec 1293 1037 1300
subst 1280 1282 1269 1290 1301
= 1271 1025
= 1270 1
* 687 42
+ 5 105
* 836 1306
= 1307 1
+ 690 1067
+ 837 1256
= 1310 1
+ 898 1067
+ 1276 1256
= 1313 1285
* 1 836
= 839 1315
spec 59 687 424
spec 1316 17 1317
refl 1312
law 1319
subst 1314 1067 1037 1318 1320
+ 1 1256
= 1310 1322
spec 1316 1 1317
refl 1309
law 1325
subst 1323 690 898 1324 1326
subst 1311 1312 1274 1321 1327
* 836 8
+ 837 839
= 1329 1330
* 1220 8
+ 1221 1223
= 1332 1333
all 1334
spec 67 687 424
spec 1335 1 1336
spec 1331 17 1337
subst 1308 1309 1274 1328 1338
= 1270 839
+ 1 105
= 106 1341
spec 15 17 424
spec 1342 1 1343
refl 1242
law 1345
subst 1340 25 42 1344 1346
subst 1304 1305 1274 1339 1347
refl 1243
law 1349
subst 1303 1242 1274 1348 1350
subst 1273 1275 1269 1302 1351
subst 1272 1243 1269 1352 1350
+ 898 120
+ 1354 1037
+ 1276 258
+ 1356 1277
= 1357 1
+ 1356 1
= 1359 1292
* 17 1220
+ 1361 5
+ 1362 1
+ 1361 8
= 1363 1364
all 1365
spec 23 898 424
spec 1366 120 1367
spec 1360 1037 1368
subst 1358 1282 1269 1290 1369
+ 1354 1067
+ 1356 1256
= 1372 1359
refl 1371
law 1374
subst 1373 1067 1037 1318 1375
= 1266 1322
= 1265 1
+ 120 898
spec 1027 898 1028
= 1265 1025
refl 828
law 1382
subst 1381 690 898 1324 1383
subst 1378 1379 1354 1380 1384
refl 1264
law 1386
subst 1377 828 1354 1385 1387
subst 1267 1371 1355 1376 1388
subst 1267 1355 1269 1370 1389
subst 1267 1269 1243 1353 1390
= 1262 1322
refl 1260
law 1393
subst 1392 827 828 424 1394
subst 1263 1264 1243 1391 1395
+ 1037 258
+ 907 1397
= 1 1262
+ 907 258
+ 1400 1037
* 17 836
+ 1402 395
+ 1403 1277
= 1404 1
+ 258 1037
+ 907 1406
+ 395 1277
+ 1402 1408
+ 1402 1
= 1409 1410
+ 1 395
= 1295 1412
spec 15 258 424
spec 1413 1037 1414
refl 1407
law 1416
subst 1411 1406 1397 1415 1417
+ 1403 1
+ 1402 1295
= 1419 1420
* 105 1220
+ 1422 5
+ 1423 1
+ 1422 8
= 1424 1425
all 1426
spec 23 907 424
spec 1427 258 1428
spec 1421 1037 1429
subst 1405 1407 1398 1418 1430
+ 1400 1067
+ 1403 1256
= 1433 1419
refl 1432
law 1435
subst 1434 1067 1037 1318 1436
= 1261 1
+ 258 907
spec 1413 907 1414
= 1261 1295
spec 1316 5 1317
refl 827
law 1443
subst 1441 688 907 1442 1444
subst 1438 1439 1400 1440 1445
subst 1392 827 1400 1446 1394
subst 1263 1432 1401 1437 1447
subst 1263 1401 1398 1431 1448
subst 1399 1260 1398 1449 1394
+ 1397 907
+ 1277 395
+ 1452 1402
= 1453 1
+ 1037 1400
+ 1277 1410
+ 1277 1
+ 1402 1457
= 1456 1458
* 120 1220
+ 1460 8
+ 1460 1
+ 5 1462
= 1461 1463
all 1464
spec 34 1037 424
spec 1465 907 1466
spec 1459 258 1467
+ 1037 1439
+ 395 1402
+ 1277 1470
= 1471 1457
refl 1469
law 1473
subst 1472 1439 1400 1440 1474
+ 1452 1
+ 1277 1295
= 1476 1477
+ 1460 5
+ 1479 1
= 1480 1461
all 1481
spec 23 1037 424
spec 1482 258 1483
spec 1478 907 1484
subst 1454 1469 1455 1475 1485
subst 1454 1455 1398 1468 1486
+ 1397 688
+ 1452 1251
= 1489 1476
refl 1488
law 1491
subst 1490 688 907 1442 1492
+ 1 1251
= 1258 1494
= 1257 1
= 1257 1295
refl 1254
law 1498
subst 1497 1067 1037 1318 1499
subst 1496 1406 1397 1415 1500
refl 1255
law 1502
subst 1495 1254 1397 1501 1503
subst 1259 1488 1451 1493 1504
subst 1259 1451 1398 1487 1505
subst 1259 1398 1260 1450 1506
subst 1259 1260 1243 1396 1507
= 1252 1494
refl 1248
law 1510
subst 1509 1247 1254 424 1511
subst 1253 1255 1243 1508 1512
+ 949 395
+ 907 1514
= 1 1252
+ 1514 907
* 120 836
+ 1518 687
+ 1519 1402
= 1520 1
+ 907 395
+ 949 1522
+ 1518 1410
+ 1518 1
+ 1402 1525
= 1524 1526
* 258 1220
+ 1528 8
+ 1528 1
+ 5 1530
= 1529 1531
all 1532
spec 34 949 424
spec 1533 907 1534
spec 1527 395 1535
+ 395 907
+ 949 1537
+ 687 1402
+ 1518 1539
= 1540 1525
+ 687 1
+ 1 687
= 1542 1543
spec 15 395 424
spec 1544 907 1545
refl 1538
law 1547
subst 1541 1537 1522 1546 1548
+ 1519 1
+ 1518 1542
= 1550 1551
+ 1528 5
+ 1553 1
= 1554 1529
all 1555
spec 23 949 424
spec 1556 395 1557
spec 1552 907 1558
subst 1521 1538 1523 1549 1559
subst 1521 1523 1515 1536 1560
+ 1514 688
+ 1519 1251
= 1563 1550
refl 1562
law 1565
subst 1564 688 907 1442 1566
= 1250 1
+ 395 949
spec 1544 949 1545
= 1250 1542
spec 1316 105 1317
refl 1247
law 1573
subst 1571 866 949 1572 1574
subst 1568 1569 1514 1570 1575
subst 1509 1247 1514 1576 1511
subst 1253 1562 1517 1567 1577
subst 1253 1517 1515 1561 1578
subst 1516 1248 1515 1579 1511
+ 907 949
+ 395 1581
+ 1402 1518
+ 687 1583
= 1584 1
+ 907 1569
+ 687 1518
+ 1402 1587
= 1588 1410
refl 1586
law 1590
subst 1589 1569 1514 1570 1591
+ 687 1410
+ 1402 1542
= 1593 1594
+ 836 8
+ 836 1
+ 5 1597
= 1596 1598
all 1599
spec 34 395 424
spec 1600 907 1601
spec 1595 949 1602
subst 1585 1586 1515 1592 1603
= 1234 1542
= 1233 1
* 687 1306
+ 17 120
* 836 1608
= 1609 1
+ 688 866
+ 1251 1249
= 1612 1
+ 907 866
+ 1402 1249
= 1615 1410
refl 1614
law 1617
subst 1616 866 949 1572 1618
+ 1 1249
= 1612 1620
refl 1611
law 1622
subst 1621 688 907 1442 1623
subst 1613 1614 1581 1619 1624
* 836 25
+ 1251 839
= 1626 1627
spec 1335 5 1336
spec 1628 105 1629
subst 1610 1611 1581 1625 1630
= 1233 839
spec 887 5 888
refl 1240
law 1634
subst 1632 139 1306 1633 1635
subst 1606 1607 1581 1631 1636
refl 1241
law 1638
subst 1605 1240 1581 1637 1639
subst 1246 1582 1515 1604 1640
subst 1246 1515 1248 1580 1641
subst 1246 1248 1243 1513 1642
mp 1244 1245 1643
intro 1644
mp 1238 1239 1645
intro 1646
mp 1231 424 1647
intro 1648
gen 1649
mp 831 424 1650
intro 1651
dne 1652
mp 1219 424 1653
intro 1654
gen 1655
mp 834 424 1656
intro 1657
dne 1658
mp 1211 424 1659
intro 1660
gen 1661
mp 265 424 1662
intro 1663
dne 1664
mp 1203 424 1665
intro 1666
gen 1667
mp 268 424 1668
intro 1669
dne 1670
intro 1671
intro 1672
gen 1673
gen 1674
gen 1675
gen 1676
mp 291 1196 1677
intro 1678
+ 105 126
= 294 1680
imp 1681 82
all 1682
imp 1683 82
= 294 126
imp 1685 82
all 1686
imp 1687 82
= 261 5
imp 1689 82
all 1690
imp 1691 82
+ 120 5
= 261 1693
imp 1694 82
all 1695
imp 1696 82
= 261 120
imp 1698 82
all 1699
imp 1700 82
imp 1697 1701
imp 1692 1702
= 398 5
imp 1704 82
all 1705
imp 1706 82
= 398 18
imp 1708 82
all 1709
imp 1710 82
= 398 17
imp 1712 82
all 1713
imp 1714 82
imp 1711 1715
imp 1707 1716
all 1717
spec 240 105 424
spec 1718 17 1719
spec 1703 128 1720
= 128 128
spec 1686 5 424
refl 128
law 1724
mp 1722 1723 1725
intro 1726
mp 1688 1721 1727
= 219 242
spec 1682 1 424
= 292 1
= 1 1680
refl 242
law 1733
subst 1732 242 243 424 1734
+ 0 292
= 1 1736
= 1736 1
+ 0 451
spec 3 451 424
= 1736 2
* 1 120
= 294 1742
spec 59 105 424
spec 1743 1 1744
refl 243
law 1746
subst 1741 219 451 1745 1747
subst 1738 1739 451 1740 1748
subst 1737 243 451 1749 1747
subst 1731 451 243 1750 1745
subst 1731 243 242 1735 1751
mp 1729 1730 1752
intro 1753
mp 1684 1728 1754
mp 319 424 1755
intro 1756
gen 1757
mp 246 424 1758
intro 1759
dne 1760
mp 223 424 1761
intro 1762
gen 1763
mp 249 424 1764
intro 1765
dne 1766
intro 1767
gen 1768
gen 1769
mp 257 1679 1770
intro 1771
+ 5 17
= 219 1773
imp 1774 82
all 1775
imp 1776 82
= 294 17
imp 1778 82
all 1779
imp 1780 82
= 294 18
imp 1782 82
all 1783
imp 1784 82
= 294 5
imp 1786 82
all 1787
imp 1788 82
imp 1785 1789
imp 1781 1790
= 261 17
imp 1792 82
all 1793
imp 1794 82
= 261 18
imp 1796 82
all 1797
imp 1798 82
imp 1799 1692
imp 1795 1800
all 1801
spec 235 17 424
spec 1802 1 1803
spec 1791 5 1804
mp 231 1805 424
spec 447 1 448
subst 1789 8 13 1807 424
mp 1777 1806 1808
intro 1809
intro 1810
gen 1811
gen 1812
gen 1813
mp 241 1772 1814
intro 1815
+ 105 17
= 294 1817
imp 1818 82
all 1819
= 261 105
imp 1821 82
all 1822
imp 1823 82
+ 120 105
+ 1825 1
= 1826 120
imp 1827 82
all 1828
imp 1829 82
= 17 0
= 1 105
refl 17
law 1833
subst 1832 17 0 424 1834
spec 85 120 424
subst 1707 0 17 1835 1836
intro 1837
= 106 0
imp 1839 82
all 1840
imp 1841 82
spec 217 17 424
+ 105 120
+ 1844 1
+ 0 120
= 1845 1846
imp 1847 82
all 1848
imp 1849 82
+ 1693 1
+ 0 5
= 1851 1852
imp 1853 82
all 1854
imp 1855 82
= 121 0
imp 1857 82
all 1858
imp 1859 82
imp 1856 1860
+ 258 5
+ 1862 1
= 1863 18
imp 1864 82
all 1865
imp 1866 82
= 1025 17
imp 1868 82
all 1869
imp 1870 82
imp 1867 1871
all 1872
spec 147 17 424
spec 1873 0 1874
spec 1861 105 1875
= 1826 1846
imp 1877 82
all 1878
imp 1879 82
= 1845 1825
imp 1881 82
all 1882
imp 1883 82
+ 120 258
+ 1885 1
+ 258 120
= 1886 1887
imp 1888 82
all 1889
imp 1890 82
+ 1887 1
= 1892 5
imp 1893 82
all 1894
imp 1895 82
= 1886 5
imp 1897 82
all 1898
imp 1899 82
imp 1896 1900
imp 1891 1901
+ 0 105
+ 258 395
+ 1904 1
= 1905 17
imp 1906 82
all 1907
imp 1908 82
= 1905 5
imp 1910 82
all 1911
imp 1912 82
imp 101 1913
imp 1909 1914
all 1915
+ 17 105
spec 118 1917 424
spec 1916 1817 1918
spec 1902 1903 1919
= 1917 1817
= 1844 1
imp 1922 1900
spec 103 1917 424
spec 1923 1817 1924
= 1 1825
spec 887 17 888
refl 1817
law 1928
subst 1926 1817 1917 1927 1929
mp 1921 1925 1930
mp 1884 1920 1931
= 121 1846
imp 1933 82
all 1934
imp 1935 82
= 1892 258
imp 1937 82
all 1938
imp 1939 82
= 1025 5
imp 1941 82
all 1942
imp 1943 82
imp 1944 1896
imp 1940 1945
+ 395 258
+ 1947 1
= 1948 17
imp 1949 82
all 1950
imp 1951 82
= 1948 5
imp 1953 82
all 1954
imp 1955 82
imp 101 1956
imp 1952 1957
all 1958
spec 118 1817 424
spec 1959 105 1960
spec 1946 1903 1961
mp 1830 1962 424
= 105 1903
= 120 1
imp 1965 1944
spec 103 105 424
spec 1966 1903 1967
= 1 1846
spec 3 105 424
refl 1903
law 1971
subst 1969 1903 105 1970 1972
mp 1964 1968 1973
mp 1936 1963 1974
mp 1880 1932 1975
mp 1850 1876 1976
mp 1842 1843 1977
mp 1831 1838 1978
intro 1979
+ 259 1
= 1981 120
imp 1982 82
all 1983
imp 1984 82
= 1826 259
imp 1986 82
all 1987
imp 1988 82
= 1892 863
imp 1990 82
all 1991
imp 1992 82
+ 863 1
= 1994 5
imp 1995 82
all 1996
imp 1997 82
imp 1998 1896
imp 1993 1999
spec 1959 294 1960
spec 2000 105 2001
= 1817 294
= 1825 1
imp 2004 1896
spec 103 1817 424
spec 2005 294 2006
= 1 259
refl 294
law 2009
subst 2008 294 1817 424 2010
mp 2003 2007 2011
mp 1989 2002 2012
+ 1169 1
= 2014 120
imp 2015 82
all 2016
imp 2017 82
= 1981 1169
imp 2019 82
all 2020
imp 2021 82
* 395 105
= 1994 2023
imp 2024 82
all 2025
imp 2026 82
+ 2023 1
= 2028 5
imp 2029 82
all 2030
imp 2031 82
imp 2032 1998
imp 2027 2033
+ 866 1
= 2035 17
imp 2036 82
all 2037
imp 2038 82
= 2035 5
imp 2040 82
all 2041
imp 2042 82
imp 101 2043
imp 2039 2044
all 2045
spec 118 294 424
spec 2046 292 2047
spec 2034 105 2048
= 1025 258
imp 2050 82
all 2051
imp 2052 82
= 1295 395
imp 2054 82
all 2055
imp 2056 82
= 1994 396
imp 2058 82
all 2059
imp 2060 82
imp 101 2061
imp 2057 2062
= 1542 687
imp 2064 82
all 2065
imp 2066 82
+ 1067 1
= 2068 688
imp 2069 82
all 2070
imp 2071 82
imp 101 2072
imp 2067 2073
all 2074
= 1597 105
imp 2076 82
all 2077
imp 2078 82
+ 1251 1
= 2080 128
imp 2081 82
all 2082
imp 2083 82
imp 101 2084
imp 2079 2085
all 2086
all 2087
spec 137 120 424
spec 2088 120 2089
spec 2075 1 2090
spec 2063 5 2091
spec 90 120 424
mp 2053 2092 2093
imp 114 82
= 8 105
imp 2096 82
all 2097
imp 2098 82
imp 2095 2099
spec 179 5 424
spec 2100 1 2101
mp 173 2102 424
mp 177 2094 2103
mp 2022 2049 2104
= 292 105
= 1169 1
imp 2107 2032
spec 103 292 424
spec 2108 105 2109
mp 2106 2110 424
mp 2018 2105 2111
mp 1985 2013 2112
mp 1830 1980 2113
mp 1824 424 2114
intro 2115
= 398 120
imp 2117 82
all 2118
imp 2119 82
spec 2118 1 424
= 529 1825
+ 1 396
= 2123 886
= 396 120
imp 2124 2125
+ 1 1067
= 2127 13
= 1067 5
imp 2128 2129
all 2130
spec 46 261 424
spec 2131 105 2132
spec 2126 120 2133
= 707 1
+ 1169 261
+ 2023 396
= 2137 1
* 258 25
* 395 139
= 2140 1
= 2140 398
refl 2139
law 2143
subst 2142 25 5 424 2144
subst 2141 259 1825 424 2145
= 1 2140
* 395 106
+ 2023 398
= 2148 2149
* 687 8
+ 688 690
= 2151 2152
all 2153
spec 67 258 424
spec 2154 17 2155
spec 2150 1 2156
subst 2147 2139 2136 2157 2144
subst 2138 2139 1825 2146 2158
= 707 2123
= 1 2023
refl 1169
law 2162
subst 2161 1169 120 424 2163
refl 529
law 2165
subst 2160 120 1169 2164 2166
subst 2135 2136 1825 2159 2167
mp 2122 2134 2168
mp 1821 2121 2169
intro 2170
mp 2120 424 2171
intro 2172
gen 2173
mp 100 424 2174
intro 2175
dne 2176
mp 1824 424 2177
intro 2178
mp 173 2116 2179
intro 2180
dne 2181
mp 1824 424 2182
intro 2183
gen 2184
mp 1820 424 2185
intro 2186
dne 2187
mp 1781 424 2188
intro 2189
gen 2190
mp 222 424 2191
intro 2192
dne 2193
intro 2194
intro 2195
gen 2196
gen 2197
gen 2198
mp 236 1816 2199
intro 2200
spec 192 1 424
spec 191 0 2202
mp 216 2203 424
spec 95 1 424
mp 95 2204 2205
intro 2206
gen 2207
mp 218 2201 2208
intro 2209
spec 343 1 424
mp 197 2211 424
mp 201 2212 424
intro 2213
intro 2214
gen 2215
intro 2216
gen 2217
gen 2218
mp 212 2210 2219
intro 2220
= 150 17
imp 2222 82
all 2223
imp 2224 82
spec 162 5 424
s 105
+ 2227 1
= 2228 17
imp 2229 82
all 2230
imp 2231 82
= 2228 5
imp 2233 82
all 2234
imp 2235 82
imp 101 2236
imp 2232 2237
s 120
+ 2239 1
= 2240 17
imp 2241 82
all 2242
imp 2243 82
= 2240 5
imp 2245 82
all 2246
imp 2247 82
imp 101 2248
imp 2244 2249
all 2250
spec 118 6 424
spec 2251 1 2252
spec 2238 5 2253
imp 777 82
imp 2255 2236
imp 114 2256
spec 188 5 424
spec 2257 1 2258
mp 101 2259 424
mp 181 2260 424
mp 185 2254 2261
mp 177 2262 424
mp 2225 2226 2263
intro 2264
dne 2265
intro 2266
intro 2267
gen 2268
gen 2269
mp 193 2221 2270
intro 2271
spec 171 1 424
mp 165 2273 424
= 2240 105
imp 2275 82
all 2276
imp 2277 82
spec 2276 1 424
+ 2239 5
= 2280 1
= 1 1232
refl 139
law 2283
subst 2282 139 17 424 2284
subst 1832 17 139 2285 1834
= 2280 121
= 1 17
refl 5
law 2289
subst 2288 5 166 424 2290
+ 202 1341
+ 105 166
+ 120 6
= 1 2294
= 2294 1
+ 202 1
+ 105 2297
+ 202 5
+ 120 2299
= 2300 1
+ 202 106
+ 202 1693
= 2303 2297
spec 887 1 888
refl 2302
law 2306
subst 2304 106 1341 2305 2307
+ 120 2297
+ 202 121
= 2309 2310
+ 258 8
+ 5 1025
= 2312 2313
all 2314
spec 34 105 424
spec 2315 202 2316
spec 2311 1 2317
subst 2301 2302 2292 2308 2318
= 2294 121
= 6 1
+ 1 202
spec 15 1 424
spec 14 202 2323
+ 5 202
= 1 2325
= 2325 1
+ 1 0
s 2328
s 796
= 2330 166
add0 1
law 2332
refl 2329
law 2334
subst 2331 2328 1 2333 2335
addS 1 0
law 2337
subst 2327 2329 166 2336 2338
refl 2322
law 2340
subst 2326 2322 166 2339 2341
subst 2321 2322 2297 2324 2342
refl 2293
law 2344
subst 2320 166 2297 2343 2345
subst 2296 2298 2292 2319 2346
subst 2295 2293 2292 2347 2345
+ 202 105
+ 2349 1
+ 202 120
+ 2351 5
= 2352 1
+ 2351 1
= 2354 2310
+ 2299 1
+ 202 8
= 2356 2357
all 2358
spec 23 202 424
spec 2359 105 2360
spec 2355 1 2361
subst 2353 2302 2292 2308 2362
= 2280 13
= 2239 1
+ 105 202
spec 887 202 888
+ 120 202
= 1 2368
= 2368 1
+ 105 0
s 2371
+ 120 0
s 2373
= 2374 166
add0 105
law 2376
refl 2372
law 2378
subst 2375 2371 105 2377 2379
addS 105 0
law 2381
subst 2370 2372 2227 2380 2382
refl 2366
law 2384
subst 2369 2366 2227 2383 2385
subst 2365 2366 2349 2367 2386
refl 2228
law 2388
subst 2364 2227 2349 2387 2389
subst 2281 2350 2292 2363 2390
subst 2281 2292 2293 2348 2391
subst 2287 166 5 2291 2392
subst 2281 139 17 2286 2393
mp 2229 2279 2394
intro 2395
mp 2278 424 2396
intro 2397
gen 2398
mp 169 2274 2399
intro 2400
dne 2401
mp 2232 424 2402
intro 2403
= 105 1
= 105 106
= 1 5
refl 1
law 2408
subst 2407 1 0 424 2409
= 1 2371
+ 17 0
add0 17
law 2413
refl 2412
law 2415
subst 2411 2412 17 2414 2416
subst 2406 0 1 2410 2417
subst 2405 25 5 424 2418
mp 37 424 2419
intro 2420
dne 2421
mp 2232 424 2422
intro 2423
mp 165 2404 2424
intro 2425
dne 2426
mp 2232 424 2427
intro 2428
gen 2429
mp 100 424 2430
intro 2431
dne 2432
intro 2433
intro 2434
gen 2435
gen 2436
mp 189 2272 2437
intro 2438
imp 185 82
= 8 149
imp 2441 82
all 2442
imp 2443 82
imp 2440 2444
all 2445
imp 179 2446
all 2447
imp 95 82
imp 2449 216
all 2450
ind 179
mp 95 424 2205
intro 2453
dne 2454
intro 2455
gen 2456
mp 2451 2452 2457
= 25 2227
imp 2459 82
all 2460
imp 2461 82
= 8 2239
imp 2463 82
all 2464
imp 2465 82
spec 156 1 424
spec 155 17 2467
= 121 5
imp 2469 82
all 2470
imp 2471 82
imp 2472 82
= 8 120
imp 2474 82
all 2475
imp 2476 82
imp 2473 2477
spec 2478 1 424
= 2240 6
imp 2480 82
all 2481
imp 2482 82
imp 2472 2483
spec 156 17 424
spec 2484 1 2485
mp 114 2486 424
subst 2248 166 5 2291 2487
mp 2232 424 2488
intro 2489
mp 2095 2479 2490
mp 2099 2468 2491
subst 2466 166 5 2291 2492
mp 2462 424 2493
intro 2494
gen 2495
mp 169 2274 2496
intro 2497
dne 2498
mp 2444 424 2499
intro 2500
= 8 2227
imp 2502 82
all 2503
imp 2504 82
spec 95 6 424
subst 2505 0 1 2410 2506
mp 2444 424 2507
intro 2508
mp 165 2501 2509
intro 2510
dne 2511
intro 2512
gen 2513
intro 2514
gen 2515
mp 2448 2458 2516
mp 180 2439 2517
intro 2518
= 166 0
imp 2520 82
= 6 166
imp 2522 82
all 2523
imp 2524 82
imp 2521 2525
imp 171 2526
all 2527
= 0 0
imp 2529 82
= 0 166
imp 2531 82
all 2532
imp 2533 82
imp 2530 2534
ind 171
refl 0
law 2537
mp 2529 424 2538
intro 2539
dne 2540
intro 2541
mp 2535 2536 2542
= 166 166
spec 2523 1 424
refl 166
law 2546
mp 2544 2545 2547
intro 2548
intro 2549
intro 2550
gen 2551
mp 2528 2543 2552
mp 172 2519 2553
intro 2554
nz 1
law 2556
+ 5 166
= 2558 796
+ 1 6
= 2560 2328
= 6 0
imp 2561 2562
+ 1 149
= 2564 13
= 149 5
imp 2565 2566
all 2567
spec 46 166 424
spec 2568 0 2569
spec 2563 5 2570
+ 17 6
= 2572 1
+ 149 5
= 2574 1
= 1 2412
refl 796
law 2577
subst 2576 796 5 798 2578
subst 2575 5 796 2579 424
+ 202 13
= 1 2574
+ 202 17
+ 2583 5
= 2584 1
+ 202 18
= 2586 2297
refl 2357
law 2588
subst 2587 8 13 1807 2589
+ 2583 1
+ 202 25
= 2591 2592
spec 2359 5 2360
spec 2593 1 2594
subst 2585 2357 2581 2590 2595
= 2574 13
= 149 1
spec 447 202 448
+ 17 202
= 1 2600
= 2600 1
s 2412
= 2603 166
refl 2330
law 2605
subst 2604 796 5 798 2606
addS 5 0
law 2608
subst 2602 2330 6 2607 2609
refl 2325
law 2611
subst 2601 2325 6 2610 2612
subst 2598 2325 2299 2599 2613
refl 7
law 2615
subst 2597 6 2299 2614 2616
subst 2575 2356 2581 2596 2617
subst 2582 7 2581 2618 2616
+ 5 2297
+ 17 2299
= 2621 1
+ 17 2297
= 2623 2592
+ 105 8
+ 5 106
= 2625 2626
all 2627
spec 34 5 424
spec 2628 202 2629
spec 2624 1 2630
subst 2622 2357 2581 2590 2631
= 2572 25
refl 2558
law 2634
subst 2633 166 2297 2343 2635
subst 2573 2620 2581 2632 2636
subst 2573 2581 7 2619 2637
subst 2573 7 796 2580 2638
mp 2559 2571 2639
mp 2520 2557 2640
mp 82 424 2641
intro 2642
gen 2643
mp 160 424 2644
intro 2645
dne 2646
intro 2647
gen 2648
mp 163 2555 2649
intro 2650
= 2228 149
imp 2652 82
all 2653
imp 2654 82
spec 2653 1 424
+ 2227 5
= 2657 166
= 1 139
refl 25
law 2660
subst 2659 25 5 424 2661
subst 2288 5 25 2662 2290
= 2657 1
+ 202 42
s 25
s 139
= 1 2667
= 2667 1
+ 42 202
+ 1306 202
= 2671 1
+ 1 2583
= 2620 2357
spec 34 1 424
spec 33 202 2675
spec 2674 17 2676
+ 1 2600
+ 5 2366
= 2679 8
spec 1342 202 1343
refl 2678
law 2682
subst 2680 2600 2583 2681 2683
+ 1306 1
= 2685 2626
spec 23 1 424
spec 22 17 2687
spec 2686 202 2688
subst 2672 2678 2673 2684 2689
subst 2672 2673 2665 2677 2690
s 42
= 1 2671
+ 42 0
s 2694
+ 1306 0
s 2696
= 2697 166
add0 42
law 2699
refl 2695
law 2701
subst 2698 2694 42 2700 2702
addS 42 0
law 2704
subst 2672 2695 2692 2703 2705
refl 2670
law 2707
subst 2693 2670 2692 2706 2708
= 2667 166
refl 2666
law 2711
subst 2710 25 42 1344 2712
subst 2669 2692 2670 2709 2713
subst 2669 2670 2665 2691 2714
subst 2668 2666 2665 2715 2712
+ 2349 5
= 2717 1
+ 202 139
= 2719 2297
refl 2592
law 2721
subst 2720 25 42 1344 2722
= 2350 2302
spec 2359 17 2360
spec 2724 1 2725
subst 2718 2592 2665 2723 2726
= 2657 13
= 2227 1
= 1 2366
= 2366 1
= 2372 166
refl 2603
law 2733
subst 2732 2412 17 2414 2734
addS 17 0
law 2736
subst 2731 2603 149 2735 2737
refl 2600
law 2739
subst 2730 2600 149 2738 2740
subst 2729 2600 2583 2681 2741
refl 150
law 2743
subst 2728 149 2583 2742 2744
subst 2664 2591 2665 2727 2745
subst 2664 2665 2666 2716 2746
subst 2658 25 5 2663 2747
mp 151 2656 2748
intro 2749
mp 2655 424 2750
intro 2751
gen 2752
mp 100 424 2753
intro 2754
dne 2755
intro 2756
gen 2757
gen 2758
mp 157 2651 2759
intro 2760
spec 123 1 424
+ 106 5
= 2763 18
= 1851 106
= 1693 105
imp 2765 2766
+ 258 17
+ 2768 1
= 2769 8
= 2768 5
imp 2770 2771
all 2772
spec 40 106 424
spec 2773 17 2774
spec 2767 5 2775
+ 1693 17
= 2777 1
+ 1 1306
+ 1232 5
= 1 2780
= 2780 1
+ 1608 5
= 2783 1
+ 5 1341
spec 2628 1 2629
spec 32 105 2786
+ 17 1693
= 2788 25
refl 2626
law 2790
subst 2789 106 1341 2305 2791
+ 1608 1
+ 17 121
= 2793 2794
= 140 2625
all 2796
spec 23 5 424
spec 2797 105 2798
spec 2795 1 2799
subst 2784 2626 2785 2792 2800
subst 2784 2785 2779 2787 2801
= 2780 13
refl 140
law 2804
subst 2803 139 1306 1633 2805
subst 2782 2685 2779 2802 2806
subst 2781 140 2779 2807 2805
+ 1341 5
+ 5 120
+ 2810 17
= 2811 1
+ 1 139
+ 5 1232
= 2814 8
refl 2813
law 2816
subst 2815 139 1306 1633 2817
+ 2810 1
+ 5 121
= 2819 2820
spec 22 105 2687
spec 2821 5 2822
subst 2812 2813 2779 2818 2823
= 2777 42
refl 2763
law 2826
subst 2825 106 1341 2305 2827
subst 2778 2809 2779 2824 2828
subst 2778 2779 140 2808 2829
subst 2778 140 18 424 2830
mp 2764 2776 2831
mp 107 2762 2832
intro 2833
mp 125 424 2834
intro 2835
gen 2836
mp 143 424 2837
intro 2838
dne 2839
intro 2840
gen 2841
gen 2842
gen 2843
mp 148 2761 2844
intro 2845
* 258 105
+ 2847 1
= 2848 126
imp 2849 82
all 2850
imp 2851 82
* 395 120
+ 2853 1
= 2854 2847
imp 2855 82
all 2856
imp 2857 82
+ 428 294
+ 2847 2859
= 2860 126
spec 2856 2859 424
+ 356 57
+ 2853 2863
= 2864 451
= 1 258
+ 395 17
= 1 2867
refl 1862
law 2869
subst 2868 1862 120 424 2870
refl 120
law 2872
subst 2866 120 1862 2871 2873
* 2867 5
+ 356 2875
+ 2853 2876
* 2867 1
= 2877 2878
= 1 1693
refl 106
law 2881
subst 2880 106 17 424 2882
subst 1832 17 106 2883 1834
= 2877 1
* 1 258
+ 428 366
+ 2886 2887
+ 57 2888
* 1862 106
* 2867 1693
= 1 2891
= 2891 1
+ 5 258
* 2894 1341
+ 17 395
* 2896 2810
= 2897 1
+ 57 428
+ 2886 366
+ 2899 2900
+ 1040 356
* 120 395
+ 1035 2903
+ 2902 2904
= 2905 1
+ 428 2900
+ 57 2907
+ 356 2904
+ 1040 2909
+ 1040 1
= 2910 2911
+ 1035 1
+ 356 2913
+ 356 1
+ 1035 2915
= 2914 2916
+ 366 8
+ 366 1
+ 5 2919
= 2918 2920
all 2921
spec 34 428 424
spec 2922 2886 2923
spec 2917 366 2924
refl 2908
law 2926
subst 2912 2907 2888 2925 2927
+ 2902 1
+ 1040 2915
= 2929 2930
+ 1042 5
+ 2932 1
+ 1042 8
= 2933 2934
all 2935
spec 23 57 424
spec 2936 428 2937
spec 2931 2900 2938
subst 2906 2908 2889 2928 2939
* 5 1341
* 258 1341
+ 2941 2942
* 17 2810
* 395 2810
+ 2944 2945
= 2946 1
+ 2899 2942
+ 2902 2945
= 2949 2929
= 2945 1
+ 261 2847
+ 396 2853
= 2953 1
+ 2886 2847
+ 1035 2853
= 2956 2913
= 398 905
spec 59 258 424
spec 2958 105 2959
refl 2955
law 2961
subst 2957 2847 366 2960 2962
+ 1 2853
= 2953 2964
spec 2958 1 2959
refl 2952
law 2967
subst 2965 261 2886 2966 2968
subst 2954 2955 2900 2963 2969
* 395 8
+ 396 398
= 2971 2972
spec 2154 1 2155
spec 2973 105 2974
subst 2951 2952 2900 2970 2975
refl 2948
law 2977
subst 2950 2942 2900 2976 2978
+ 1 2945
= 2946 2980
= 2944 1
+ 52 428
+ 62 356
+ 1 356
= 2984 2985
= 63 422
spec 59 5 424
spec 2987 1 2988
refl 2983
law 2990
subst 2986 52 57 2989 2991
* 105 8
+ 128 219
= 2993 2994
all 2995
spec 67 5 424
spec 2996 1 2997
spec 65 105 2998
subst 2982 2983 2899 2992 2999
refl 2943
law 3001
subst 2981 2941 2899 3000 3002
subst 2947 2948 2901 2979 3003
* 2896 1
+ 63 398
= 3005 3006
* 139 1
+ 219 52
= 3008 3009
all 3010
spec 73 5 424
spec 3011 258 3012
spec 3007 1341 3013
subst 2898 2943 2901 3004 3014
subst 2898 2901 2889 2940 3015
* 2894 106
* 2896 1693
= 3018 3005
refl 3017
law 3020
subst 3019 106 1341 2305 3021
* 1 1693
= 2891 3023
spec 1413 5 1414
refl 2890
law 3026
subst 3024 1862 2894 3025 3027
subst 2893 3017 2895 3022 3028
subst 2893 2895 2889 3016 3029
subst 2892 2890 2889 3030 3027
+ 2886 428
+ 57 3032
+ 366 3033
+ 1035 356
+ 1040 3035
+ 2903 3036
= 3037 1
+ 366 3032
+ 57 3039
+ 2903 3035
+ 1040 3041
= 3042 2911
= 3041 1
+ 366 428
+ 2886 3045
+ 2903 356
+ 1035 3047
= 3048 2913
+ 2903 1
+ 1 2903
= 3050 3051
spec 15 366 424
spec 3052 428 3053
refl 3046
law 3055
subst 3049 3045 2887 3054 3056
+ 2903 2913
+ 1035 3050
= 3058 3059
* 258 687
+ 3061 8
+ 3061 1
+ 5 3063
= 3062 3064
all 3065
spec 34 366 424
spec 3066 2886 3067
spec 3060 428 3068
subst 3044 3046 2888 3057 3069
refl 3040
law 3071
subst 3043 3039 2888 3070 3072
+ 2903 2911
+ 1040 3050
= 3074 3075
spec 3066 57 3067
spec 3076 3032 3077
subst 3038 3040 2889 3073 3078
* 1862 1
+ 428 3080
+ 366 3081
+ 2903 2876
= 3083 3050
= 2876 1
+ 57 2886
+ 428 3086
+ 1040 1035
+ 356 3088
= 3089 1
+ 428 2886
+ 57 3091
+ 356 1035
+ 1040 3093
= 3094 2911
= 2915 2985
spec 15 428 424
spec 3096 2886 3097
refl 3092
law 3099
subst 3095 3091 3032 3098 3100
+ 356 2911
= 3102 2930
spec 2922 57 2923
spec 3103 2886 3104
subst 3090 3092 3033 3101 3105
= 2876 2915
= 2875 1
* 2894 1
* 2896 5
= 3110 1
+ 52 261
+ 62 396
= 3113 1
+ 57 261
+ 1040 396
= 3116 2911
refl 3115
law 3118
subst 3117 261 2886 2966 3119
= 3113 2123
refl 3112
law 3122
subst 3121 52 57 2989 3123
subst 3114 3115 3086 3120 3124
spec 3007 1 3013
subst 3111 3112 3086 3125 3126
= 2875 57
refl 3080
law 3129
subst 3128 1862 2894 3025 3130
subst 3108 3109 3086 3127 3131
refl 3081
law 3133
subst 3107 3080 3086 3132 3134
subst 3085 3087 3033 3106 3135
refl 3082
law 3137
subst 3084 3081 3033 3136 3138
+ 1 2876
= 2877 3140
+ 2847 3081
refl 3142
law 3143
subst 3141 2847 366 2960 3144
subst 2885 3082 3034 3139 3145
subst 2885 3034 2889 3079 3146
subst 2885 2889 2890 3031 3147
subst 2879 106 17 2884 3148
subst 2865 1862 120 2874 3149
mp 2861 2862 3150
intro 3151
mp 2858 424 3152
intro 3153
gen 3154
mp 109 424 3155
intro 3156
dne 3157
mp 2852 424 3158
intro 3159
gen 3160
mp 124 424 3161
intro 3162
dne 3163
intro 3164
intro 3165
gen 3166
gen 3167
gen 3168
gen 3169
mp 138 2846 3170
intro 3171
= 121 17
imp 3173 82
all 3174
imp 3175 82
= 1025 105
imp 3177 82
all 3178
imp 3179 82
+ 120 8
= 3181 17
spec 3178 8 424
+ 258 18
= 3184 1
= 3184 13
= 1 120
= 1 2768
refl 1693
law 3189
subst 3188 1693 105 424 3190
refl 105
law 3192
subst 3187 105 1693 3191 3193
+ 1 2810
+ 2768 5
= 1 3196
= 3196 1
+ 17 258
+ 3199 5
= 3200 1
+ 5 886
spec 32 120 2786
+ 17 1862
= 3204 25
spec 1027 1 1028
refl 2820
law 3207
subst 3205 121 886 3206 3208
+ 3199 1
+ 17 1025
= 3210 3211
spec 2797 120 2798
spec 3212 1 3213
subst 3201 2820 3202 3209 3214
subst 3201 3202 3195 3203 3215
= 3196 13
spec 1027 5 1028
refl 1851
law 3219
subst 3217 1693 2810 3218 3220
subst 3198 2819 3195 3216 3221
subst 3197 1851 3195 3222 3220
+ 120 13
+ 258 1773
= 3225 1
+ 1 1693
+ 5 2768
= 3228 8
refl 3227
law 3230
subst 3229 1693 2810 3218 3231
spec 1298 1 1299
spec 2314 5 3233
subst 3226 3227 3195 3232 3234
= 3184 1025
refl 3181
law 3237
subst 3236 8 13 1807 3238
subst 3185 3224 3195 3235 3239
subst 3185 3195 1851 3223 3240
subst 3186 1693 105 3194 3241
subst 3185 106 17 2884 3242
mp 3182 3183 3243
intro 3244
mp 3180 424 3245
intro 3246
gen 3247
mp 109 424 3248
intro 3249
dne 3250
mp 3176 424 3251
intro 3252
gen 3253
mp 109 424 3254
intro 3255
dne 3256
intro 3257
intro 3258
gen 3259
gen 3260
gen 3261
mp 119 3172 3262
intro 3263
= 796 1
spec 99 0 424
= 2412 1
subst 3267 5 1 424 798
mp 3265 3266 3268
intro 3269
intro 3270
gen 3271
gen 3272
mp 104 3264 3273
intro 3274
spec 93 1 424
spec 3 1 424
mp 3 3276 3277
intro 3278
gen 3279
mp 96 3275 3280
intro 3281
= 2328 1
spec 88 0 424
mp 3283 3284 2333
intro 3285
gen 3286
mp 91 3282 3287
intro 3288
* 1 0
= 3290 0
spec 83 0 424
mul0 1
law 3293
mp 3291 3292 3294
intro 3295
gen 3296
mp 86 3289 3297
intro 3298
* 62 166
* 5 166
* 17 3301
= 3300 3302
imp 77 3303
all 3304
* 52 0
* 5 3290
= 3306 3307
ind 77
* 62 0
= 3310 1
= 0 1
* 5 0
= 438 63
= 1 3313
refl 3290
law 3316
subst 3315 3290 0 3294 3317
refl 3313
law 3319
subst 3314 0 3290 3318 3320
= 1 438
mul0 5
law 3323
subst 3322 3313 0 3324 3320
subst 3312 3313 3307 3321 3325
mul0 52
law 3327
subst 3311 0 3307 3326 3328
mp 3308 3309 3329
* 848 6
= 3331 1
+ 75 62
* 848 5
+ 3334 848
= 3335 1
+ 76 62
* 105 62
+ 3338 848
= 3339 1
+ 52 5
* 17 3341
+ 62 17
* 105 3343
= 3344 219
* 17 6
= 1 3346
mulS 5 1
law 3348
refl 3301
law 3350
subst 3347 3301 3341 3349 3351
refl 3342
law 3353
subst 3345 3341 3301 3352 3354
= 1 3344
+ 62 1
* 105 3357
+ 3338 219
= 3358 3359
* 120 8
+ 292 294
= 3361 3362
all 3363
spec 67 17 424
spec 3364 52 3365
spec 3360 5 3366
subst 3356 3342 3337 3367 3354
subst 3340 3342 3302 3355 3368
+ 1 848
= 3335 3370
refl 3333
law 3372
subst 3371 75 76 424 3373
subst 3336 3337 3302 3369 3374
mulS 62 1
law 3376
subst 3332 3333 3302 3375 3377
intro 3378
gen 3379
mp 3305 3330 3380
gen 3381
gen 3382
mp 80 3299 3383
intro 3384
* 1817 5
= 3386 1
* 1 18
* 5 1817
= 3389 1
+ 422 57
+ 428 1040
= 3392 1
+ 63 57
+ 128 1040
+ 128 1
= 3395 3396
spec 59 1 424
spec 58 5 3398
refl 3394
law 3400
subst 3397 57 52 3399 3401
+ 1 1040
= 3392 3403
spec 58 17 3398
refl 3391
law 3406
subst 3404 422 63 3405 3407
subst 3393 3394 70 3402 3408
* 5 106
+ 428 52
= 3410 3411
spec 67 1 424
spec 66 17 3413
spec 3412 5 3414
subst 3390 3391 70 3409 3415
* 1817 1
* 1 1817
= 3417 3418
spec 59 18 424
spec 3419 1 3420
subst 3387 3388 70 3416 3421
gen 3422
gen 3423
gen 3424
mp 74 3385 3425
intro 3426
* 17 2558
* 17 166
+ 62 3429
= 3428 3430
imp 65 3431
all 3432
* 5 2328
+ 52 3313
= 3434 3435
ind 65
* 17 796
= 3438 1
= 62 1
+ 52 0
+ 62 0
= 3442 3357
refl 3441
law 3444
subst 3443 0 3313 3325 3445
= 1 3442
add0 52
law 3448
subst 3447 3441 52 3449 3445
subst 3440 3441 3435 3446 3450
= 3438 63
refl 3434
law 3453
subst 3452 2328 1 2333 3454
subst 3439 52 3435 3451 3455
mp 3436 3437 3456
* 105 2572
= 3458 1
* 17 9
s 18
* 105 3461
= 3462 1
+ 61 17
* 105 18
+ 3465 105
= 3466 1
+ 64 17
+ 848 128
+ 3469 105
= 3470 1
+ 63 17
+ 62 3472
+ 128 105
+ 848 3474
+ 848 1
= 3475 3476
* 105 6
= 1 3478
mulS 17 1
law 3480
refl 3429
law 3482
subst 3479 3429 3472 3481 3483
refl 3473
law 3485
subst 3477 3472 3429 3484 3486
+ 3469 1
+ 848 3396
= 3488 3489
* 120 105
+ 3491 5
+ 3492 1
+ 3491 8
= 3493 3494
all 3495
spec 23 62 424
spec 3496 63 3497
spec 3490 17 3498
subst 3471 3473 3430 3487 3499
= 3466 1341
refl 3464
law 3502
subst 3501 61 64 424 3503
subst 3467 3468 3430 3500 3504
mulS 17 8
law 3506
subst 3463 3464 3430 3505 3507
= 3458 219
addS 5 1
law 3510
refl 3428
law 3512
subst 3509 2558 9 3511 3513
subst 3459 3460 3430 3508 3514
intro 3515
gen 3516
mp 3433 3457 3517
gen 3518
gen 3519
mp 68 3427 3520
intro 3521
* 166 5
= 3301 3523
imp 58 3524
all 3525
= 3290 48
ind 58
= 3313 1
* 0 5
= 1 3530
spec 49 1 424
refl 48
law 3533
subst 3531 48 0 3532 3534
subst 3529 0 48 3535 3294
mp 3527 3528 3536
= 3346 1
= 3343 1
+ 57 5
* 6 17
= 1 3541
spec 55 1 424
spec 54 5 3543
refl 3523
law 3545
subst 3542 3523 3540 3544 3546
= 3343 42
refl 3341
law 3549
subst 3548 52 57 424 3550
subst 3539 3540 3523 3547 3551
subst 3538 3341 3523 3552 3349
intro 3553
gen 3554
mp 3526 3537 3555
gen 3556
mp 60 3522 3557
intro 3558
* 6 166
+ 3301 166
= 3560 3561
imp 54 3562
all 3563
* 166 0
+ 3290 0
= 3565 3566
ind 54
* 6 0
= 3569 1
+ 3313 0
= 1 3571
add0 3290
law 3573
refl 3566
law 3575
subst 3572 3566 3290 3574 3576
subst 3312 3290 3566 3577 3318
mul0 166
law 3579
subst 3570 0 3566 3578 3580
mp 3567 3568 3581
* 149 6
= 3583 1
+ 51 6
* 149 5
+ 3586 149
= 3587 1
+ 53 6
+ 62 5
+ 3590 149
= 3591 1
+ 53 5
s 3593
+ 3590 17
s 3595
= 3596 1
+ 3341 1
s 3598
+ 3343 5
s 3600
= 3601 1
+ 3341 166
+ 3343 6
= 3604 2560
refl 3603
law 3606
subst 3605 3341 3301 3352 3607
= 1 3604
addS 3341 1
law 3610
subst 3609 3603 3599 3611 3607
subst 3602 3603 3561 3608 3612
= 3596 166
+ 3590 1
+ 3357 5
= 3615 3616
+ 848 5
+ 3618 1
+ 3476 5
= 3619 3620
all 3621
spec 29 52 424
spec 3622 1 3623
spec 3617 5 3624
refl 3594
law 3626
subst 3614 3593 3598 3625 3627
subst 3597 3599 3561 3613 3628
addS 53 5
law 3630
subst 3592 3594 3561 3629 3631
= 3587 2564
refl 3585
law 3634
subst 3633 51 53 424 3635
subst 3588 3589 3561 3632 3636
mulS 6 1
law 3638
subst 3584 3585 3561 3637 3639
intro 3640
gen 3641
mp 3564 3582 3642
gen 3643
mp 56 3559 3644
intro 3645
* 0 166
= 3647 0
imp 49 3648
all 3649
* 0 0
= 3651 0
ind 49
mul0 0
law 3654
mp 3652 3653 3655
* 0 6
= 3657 1
+ 48 0
+ 3530 0
= 3660 1
add0 48
law 3662
subst 3661 48 0 424 3663
mulS 0 1
law 3665
subst 3658 3659 0 3664 3666
intro 3667
gen 3668
mp 3650 3656 3669
mp 50 3646 3670
intro 3671
= 106 25
= 105 17
imp 3673 3674
= 121 8
= 120 5
imp 3676 3677
all 3678
spec 40 17 424
spec 3679 5 3680
spec 3675 1 3681
= 139 1
= 1306 1
spec 14 5 2323
subst 3684 13 8 3685 424
subst 3683 42 8 3686 1344
mp 36 3682 3687
intro 3688
gen 3689
gen 3690
gen 3691
mp 47 3672 3692
intro 3693
+ 17 166
= 3695 2558
imp 3696 37
imp 38 3697
all 3698
= 796 2328
imp 3700 97
ind 38
subst 3267 2328 1 2333 424
subst 777 796 1 3703 2579
intro 3704
mp 3701 3702 3705
= 2666 9
inj 25 8
law 3708
+ 105 6
= 3710 1
subst 3711 2558 9 3511 424
= 1 3710
addS 17 1
law 3714
refl 3695
law 3716
subst 3713 3695 2666 3715 3717
subst 2669 3695 9 3712 3718
mp 3707 3709 3719
mp 36 424 3720
intro 3721
intro 3722
gen 3723
mp 3699 3706 3724
gen 3725
gen 3726
mp 41 3694 3727
intro 3728
+ 105 18
= 3730 1
+ 1817 5
= 3732 1
+ 1773 1
+ 1917 1
+ 17 106
= 3735 3736
spec 2797 17 2798
spec 3737 1 3738
= 3732 13
spec 1342 5 1343
refl 19
law 3742
subst 3740 18 1773 3741 3743
subst 3733 3734 31 3739 3744
= 1 3732
+ 1817 1
+ 105 25
= 3747 3748
= 1851 3181
all 3750
spec 23 17 424
spec 3751 5 3752
spec 3749 1 3753
subst 3746 19 20 3754 3743
subst 3731 19 31 3745 3755
gen 3756
gen 3757
gen 3758
mp 35 3729 3759
intro 3760
+ 17 13
+ 139 17
= 1 3763
spec 3751 1 3752
spec 2796 5 3765
refl 26
law 3767
subst 3764 26 3762 3766 3768
= 3730 106
refl 20
law 3771
subst 3770 8 13 1807 3772
subst 3731 3762 26 3769 3773
subst 3733 20 26 3774 3754
gen 3775
gen 3776
gen 3777
mp 30 3761 3778
intro 3779
+ 18 166
+ 17 2558
= 3781 3782
imp 21 3783
all 3784
+ 8 0
+ 5 2328
= 3786 3787
ind 21
+ 18 0
= 3790 1
= 18 25
= 1 796
refl 2328
law 3794
subst 3793 2328 1 2333 3795
refl 8
law 3797
subst 3792 1 2328 3796 3798
add0 8
law 3800
subst 3791 8 3787 3799 3801
mp 3788 3789 3802
+ 1817 6
= 3804 1
s 19
s 3732
= 3807 1
s 20
s 3730
= 3810 1
+ 17 9
+ 105 3461
= 3813 106
= 1 2572
subst 3815 2558 9 3511 2635
refl 3812
law 3817
subst 3814 9 2558 3816 3818
= 1 3813
addS 17 8
law 3821
subst 3820 3812 3809 3822 3818
subst 3811 3812 3782 3819 3823
= 3807 166
refl 3806
law 3826
subst 3825 19 20 424 3827
subst 3808 3809 3782 3824 3828
addS 18 1
law 3830
subst 3805 3806 3782 3829 3831
intro 3832
gen 3833
mp 3785 3803 3834
gen 3835
gen 3836
mp 24 3780 3837
intro 3838
+ 166 5
= 2558 3840
imp 14 3841
all 3842
= 2328 2
ind 14
= 1 1852
refl 2
law 3847
subst 3846 2 1 3277 3848
subst 3265 1 2 3849 2333
mp 3844 3845 3850
= 3461 1
s 13
+ 6 17
= 1 3854
spec 11 1 424
spec 10 5 3856
refl 3840
law 3858
subst 3855 3840 3853 3857 3859
= 3461 166
refl 9
law 3862
subst 3861 8 13 424 3863
subst 3852 3853 3840 3860 3864
subst 2573 9 3840 3865 3511
intro 3866
gen 3867
mp 3843 3851 3868
gen 3869
mp 16 3839 3870
intro 3871
+ 6 166
s 2558
= 3873 3874
imp 10 3875
all 3876
+ 166 0
= 3878 2329
ind 10
+ 6 0
= 3881 1
subst 2522 1 2328 3796 2547
add0 166
law 3884
subst 3882 166 2329 3883 3885
mp 3879 3880 3886
+ 149 6
= 3888 1
s 7
s 2574
= 3891 1
s 9
s 3461
= 3894 166
refl 3893
law 3896
subst 3895 9 2558 3816 3897
= 3891 166
refl 3890
law 3900
subst 3899 7 9 424 3901
subst 3892 3893 3874 3898 3902
addS 6 1
law 3904
subst 3889 3890 3874 3903 3905
intro 3906
gen 3907
mp 3877 3887 3908
gen 3909
mp 12 3872 3910
intro 3911
+ 0 166
= 3913 166
imp 3 3914
all 3915
+ 0 0
= 3917 0
ind 3
add0 0
law 3920
mp 3918 3919 3921
+ 0 6
= 3923 1
s 2
s 1852
= 3926 166
refl 3925
law 3928
subst 3927 2 1 424 3929
addS 0 1
law 3931
subst 3924 3925 166 3930 3932
intro 3933
gen 3934
mp 3916 3922 3935
mp 4 3912 3936"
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
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + (n2 * n0))) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0)))))) → (((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = (n1 + (n2 * n0))) → False)) → False) → (n3 = (Nat.succ 0)))))) → False)) → False)))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + (n2 * n0)))) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0)))))) ∧ ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (n3 = (Nat.succ 0))))) → (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = (n1 + (n2 * n0)))) → (n3 = (Nat.succ 0)))))))))) :=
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
