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
v n3
v n2
+ 3 4
= 2 5
bot
imp 6 7
all 8
imp 9 7
= 2 4
imp 11 7
all 12
imp 13 7
z
s 15
= 1 16
imp 14 17
imp 10 18
all 19
= 2 3
imp 21 7
all 22
imp 23 7
imp 24 18
all 25
imp 20 26
imp 26 20
imp 28 7
imp 27 29
imp 30 7
all 31
all 32"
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
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 56 0
bot
imp 85 86
all 87
imp 88 86
all 89
= 8 5
imp 91 86
all 92
imp 93 86
all 94
= 2 5
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
* 124 17
+ 130 1
* 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
+ 109 5
+ 143 1
= 144 18
imp 145 86
all 146
imp 147 86
imp 148 114
all 149
all 150
all 151
s 17
+ 153 1
= 154 6
imp 155 86
all 156
imp 157 86
imp 105 158
all 159
all 160
= 7 5
imp 162 86
all 163
imp 164 86
imp 165 86
all 166
= 1 0
imp 168 86
s 1
= 5 170
imp 171 86
all 172
imp 173 86
imp 169 174
all 175
imp 105 86
= 8 17
imp 178 86
all 179
imp 180 86
imp 177 181
all 182
all 183
imp 101 86
= 154 5
imp 186 86
all 187
imp 188 86
imp 185 189
imp 105 190
all 191
all 192
imp 181 101
imp 105 194
all 195
all 196
= 8 0
imp 198 86
all 199
imp 200 86
imp 201 168
all 202
* 109 1
= 204 17
imp 205 86
all 206
imp 207 86
= 204 18
imp 209 86
all 210
imp 211 86
= 204 5
imp 213 86
all 214
imp 215 86
imp 212 216
imp 208 217
all 218
all 219
all 220
imp 212 208
imp 216 222
all 223
all 224
all 225
+ 17 132
+ 0 204
= 227 228
imp 229 86
all 230
imp 231 86
imp 232 86
all 233
imp 234 86
= 67 5
imp 236 86
all 237
imp 238 86
imp 235 239
all 240
all 241
v n5
* 243 5
+ 124 244
* 243 1
+ 109 246
= 245 247
imp 248 86
all 249
imp 250 86
imp 251 86
all 252
imp 253 86
+ 109 244
+ 17 246
= 255 256
imp 257 86
all 258
imp 259 86
imp 260 86
all 261
imp 262 86
= 245 256
imp 264 86
all 265
imp 266 86
imp 267 86
all 268
imp 269 86
imp 263 270
imp 254 271
all 272
all 273
all 274
all 275
* 124 5
+ 109 277
* 124 1
+ 17 279
= 278 280
imp 281 86
all 282
imp 283 86
imp 284 86
all 285
imp 286 86
+ 17 277
+ 109 279
= 288 289
imp 290 86
all 291
imp 292 86
imp 293 86
all 294
imp 295 86
imp 287 296
all 297
all 298
all 299
= 279 109
imp 301 86
all 302
imp 303 86
imp 287 263
imp 304 305
all 306
all 307
all 308
all 309
imp 239 235
all 311
all 312
= 56 109
imp 314 86
all 315
imp 316 86
= 56 124
imp 318 86
all 319
imp 320 86
= 1 51
imp 321 322
imp 317 323
all 324
= 56 17
imp 326 86
all 327
imp 328 86
imp 329 323
all 330
imp 325 331
imp 287 332
all 333
all 334
all 335
imp 331 325
imp 337 86
imp 332 338
imp 339 86
imp 287 340
all 341
all 342
all 343
+ 109 17
+ 345 66
+ 109 67
= 346 347
imp 348 86
all 349
imp 350 86
imp 351 86
all 352
imp 353 86
+ 124 109
+ 355 132
+ 17 204
= 356 357
imp 358 86
all 359
imp 360 86
imp 361 86
all 362
imp 363 86
= 56 355
imp 365 86
all 366
imp 367 86
imp 317 322
imp 368 369
all 370
imp 329 369
all 372
imp 371 373
imp 373 371
imp 375 86
imp 374 376
imp 377 86
imp 364 378
hyp
spec 343 1 380
spec 342 8 381
spec 379 5 382
* 5 0
+ 18 384
+ 17 56
= 385 386
imp 387 86
all 388
imp 389 86
spec 352 0 380
* 1 0
+ 8 392
+ 5 52
= 393 394
spec 388 51 380
= 385 1
* 5 51
+ 17 398
= 1 399
= 399 1
= 25 42
spec 15 5 380
spec 402 1 403
= 399 25
spec 53 1 380
refl 394
law 407
subst 405 52 1 406 408
subst 401 8 13 404 409
subst 400 394 13 410 408
+ 13 0
add0 13
law 413
+ 13 392
+ 5 17
+ 416 384
+ 416 1
= 417 418
mul0 1
law 420
refl 415
law 422
subst 419 392 0 421 423
+ 1 384
= 385 425
refl 393
law 427
subst 426 8 13 404 428
subst 397 415 412 424 429
subst 397 412 13 414 430
subst 397 13 394 411 431
mp 395 396 432
intro 433
mp 390 391 434
intro 435
mp 354 383 436
gen 437
gen 438
intro 439
= 56 243
imp 441 86
all 442
imp 443 86
imp 444 322
imp 321 445
all 446
imp 329 445
all 448
imp 447 449
imp 270 450
v n6
* 452 5
+ 109 453
* 452 1
+ 17 455
= 454 456
imp 457 86
all 458
imp 459 86
imp 460 86
all 461
imp 462 86
= 56 452
imp 464 86
all 465
imp 466 86
imp 467 322
imp 317 468
all 469
imp 329 468
all 471
imp 470 472
imp 463 473
all 474
spec 335 17 380
spec 475 5 476
spec 451 1 477
mp 287 478 380
mp 325 479 380
intro 480
mp 332 380 481
imp 317 445
all 483
imp 484 449
imp 263 485
spec 475 1 476
spec 486 5 487
+ 17 244
+ 124 246
= 489 490
imp 491 86
all 492
imp 493 86
imp 494 86
all 495
imp 496 86
imp 270 497
+ 17 453
+ 109 455
= 499 500
imp 501 86
all 502
imp 503 86
imp 504 86
all 505
imp 506 86
imp 463 507
all 508
spec 299 17 380
spec 509 5 510
spec 498 1 511
mp 287 512 380
mp 296 488 513
mp 331 514 380
intro 515
mp 337 482 516
intro 517
intro 518
gen 519
gen 520
gen 521
mp 344 440 522
intro 523
spec 446 1 380
+ 124 66
+ 0 67
= 526 527
imp 528 86
all 529
imp 530 86
imp 531 86
all 532
imp 533 86
spec 241 1 380
spec 240 17 535
+ 109 66
= 537 527
imp 538 86
all 539
imp 540 86
imp 541 86
all 542
imp 543 86
= 526 347
imp 545 86
all 546
imp 547 86
imp 548 86
all 549
imp 550 86
+ 243 132
+ 124 204
= 552 553
imp 554 86
all 555
imp 556 86
imp 557 86
all 558
imp 559 86
+ 124 132
= 561 357
imp 562 86
all 563
imp 564 86
imp 565 86
all 566
imp 567 86
= 552 357
imp 569 86
all 570
imp 571 86
imp 572 86
all 573
imp 574 86
imp 568 575
imp 560 576
+ 452 277
= 578 289
imp 579 86
all 580
imp 581 86
imp 582 86
all 583
imp 584 86
= 578 280
imp 586 86
all 587
imp 588 86
imp 589 86
all 590
imp 591 86
imp 287 592
imp 585 593
all 594
spec 275 1 380
spec 274 17 596
spec 595 5 597
spec 577 0 598
+ 124 67
= 537 600
imp 601 86
all 602
imp 603 86
imp 604 86
all 605
imp 606 86
= 227 553
imp 608 86
all 609
imp 610 86
imp 611 86
all 612
imp 613 86
imp 568 614
spec 299 1 380
spec 298 5 616
spec 615 17 617
= 255 490
imp 619 86
all 620
imp 621 86
imp 622 86
all 623
imp 624 86
= 67 243
imp 626 86
all 627
imp 628 86
+ 124 453
= 630 456
imp 631 86
all 632
imp 633 86
imp 634 86
all 635
imp 636 86
imp 637 568
imp 629 638
= 204 452
imp 640 86
all 641
imp 642 86
v n7
* 644 5
+ 109 645
* 644 1
+ 17 647
= 646 648
imp 649 86
all 650
imp 651 86
imp 652 86
all 653
imp 654 86
imp 655 287
imp 643 656
all 657
spec 309 1 380
spec 308 109 659
spec 658 5 660
spec 639 17 661
mp 321 662 380
+ 243 453
= 664 456
imp 665 86
all 666
imp 667 86
imp 668 86
all 669
imp 670 86
+ 243 455
= 499 672
imp 673 86
all 674
imp 675 86
imp 676 86
all 677
imp 678 86
imp 671 679
+ 17 645
+ 109 647
= 681 682
imp 683 86
all 684
imp 685 86
imp 686 86
all 687
imp 688 86
imp 655 689
all 690
spec 299 109 380
spec 691 17 692
spec 680 5 693
mp 254 694 380
mp 625 663 695
mp 607 618 696
mp 551 599 697
spec 312 1 380
spec 311 5 699
mp 329 700 380
mp 544 698 701
mp 534 536 702
mp 317 525 703
mp 321 704 380
intro 705
intro 706
gen 707
intro 708
intro 709
gen 710
gen 711
gen 712
mp 336 524 713
intro 714
+ 0 279
= 278 716
imp 717 86
all 718
imp 719 86
imp 720 86
all 721
imp 722 86
* 109 0
+ 17 724
= 725 228
imp 726 86
all 727
imp 728 86
spec 721 0 380
* 17 0
+ 5 731
= 732 527
spec 727 1 380
= 725 1
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 739
= 739 1
+ 0 738
spec 3 738 380
= 739 2
* 1 109
= 204 745
spec 63 17 380
spec 746 1 747
refl 527
law 749
subst 744 67 738 748 750
subst 741 742 738 743 751
subst 740 527 738 752 750
subst 737 738 527 753 748
= 1 132
refl 67
law 756
subst 755 67 5 380 757
subst 736 67 527 754 758
+ 5 0
add0 5
law 761
= 725 25
mul0 17
law 764
refl 732
law 766
subst 763 731 0 765 767
subst 735 760 5 762 768
subst 735 5 527 759 769
mp 733 734 770
intro 771
mp 729 730 772
intro 773
mp 723 380 774
intro 775
gen 776
mp 238 380 777
intro 778
dne 779
intro 780
gen 781
gen 782
mp 313 715 783
intro 784
= 630 500
imp 786 86
all 787
imp 788 86
imp 789 86
all 790
imp 791 86
+ 243 645
+ 124 647
= 793 794
imp 795 86
all 796
imp 797 86
imp 798 86
all 799
imp 800 86
v n8
* 802 5
+ 452 803
* 802 1
+ 243 805
= 804 806
imp 807 86
all 808
imp 809 86
imp 810 86
all 811
imp 812 86
* 109 17
* 644 814
+ 243 815
= 816 794
imp 817 86
all 818
imp 819 86
spec 811 66 380
* 452 66
+ 124 822
* 452 67
+ 109 824
= 823 825
spec 818 67 380
= 816 1
* 452 17
* 829 5
+ 124 830
* 644 109
* 832 17
+ 243 833
= 834 1
+ 243 829
= 836 1
= 630 1
* 829 1
+ 109 839
* 832 5
+ 124 841
= 842 1
* 17 452
* 1 844
+ 845 109
* 644 132
+ 124 847
= 1 848
= 848 1
+ 109 845
+ 1 124
= 125 852
spec 15 109 380
spec 853 845 854
= 848 125
= 847 1
* 452 738
* 5 109
* 644 859
= 860 1
* 1 829
* 5 832
= 863 56
* 1 644
= 647 865
spec 63 452 380
spec 866 17 867
refl 862
law 869
subst 864 829 844 868 870
* 1 452
* 872 17
* 5 644
* 874 1
* 5 647
= 875 876
spec 83 1 380
spec 82 452 878
spec 877 17 879
* 455 17
* 645 109
= 882 745
spec 866 1 867
refl 881
law 885
subst 883 455 872 884 886
= 1 882
* 645 1
* 644 56
= 889 890
* 803 1
* 802 56
= 892 893
all 894
spec 83 452 380
spec 895 1 896
spec 891 17 897
subst 888 881 858 898 886
subst 861 881 873 887 899
subst 861 873 862 880 900
subst 861 862 845 871 901
= 847 647
refl 824
law 904
subst 903 67 738 748 905
subst 857 858 845 902 906
refl 825
law 908
subst 856 824 845 907 909
subst 850 851 846 855 910
subst 849 825 846 911 909
= 842 125
= 841 1
* 844 1
* 109 644
* 916 5
= 917 1
* 17 872
* 109 874
= 920 1
* 738 452
* 859 1
* 5 204
= 923 924
spec 82 17 878
spec 925 452 926
* 67 452
* 132 644
= 929 865
refl 928
law 931
subst 930 67 738 748 932
= 1 929
* 132 1
* 109 56
= 935 936
* 277 1
* 124 56
= 938 939
all 940
spec 83 17 380
spec 941 1 942
spec 937 452 943
subst 934 928 919 944 932
subst 921 928 922 933 945
subst 921 922 845 927 946
* 17 455
* 109 645
= 949 204
refl 948
law 951
subst 950 455 872 884 952
* 916 1
* 109 647
= 954 955
spec 941 452 942
spec 956 1 957
subst 918 948 919 953 958
subst 918 919 845 947 959
= 841 61
refl 839
law 962
subst 961 829 844 868 963
subst 914 915 845 960 964
refl 840
law 966
subst 913 839 845 965 967
subst 843 851 846 855 968
subst 843 846 825 912 969
+ 124 61
= 630 971
= 1 832
refl 829
law 974
subst 973 829 243 380 975
refl 247
law 977
subst 972 243 829 976 978
subst 838 840 825 970 979
subst 837 247 825 980 380
+ 243 738
= 834 982
refl 831
law 984
subst 983 829 243 380 985
subst 835 245 825 981 986
* 5 844
+ 988 124
= 1 834
+ 124 988
+ 243 1
+ 1 243
= 992 993
spec 15 124 380
spec 994 988 995
= 834 992
= 833 1
* 844 5
* 916 17
= 1000 1
* 5 452
* 17 1002
* 17 644
* 109 1004
= 1005 1
* 5 17
* 1007 452
* 17 109
* 1009 1
* 17 204
= 1010 1011
all 937
spec 83 5 380
spec 1013 17 1014
spec 1012 452 1015
* 66 452
* 814 644
= 1018 865
spec 746 5 747
refl 1017
law 1021
subst 1019 66 1007 1020 1022
= 1 1018
* 814 1
* 109 67
= 1025 1026
spec 941 5 942
spec 1027 452 1028
subst 1024 1017 1003 1029 1022
subst 1006 1017 1008 1023 1030
subst 1006 1008 988 1016 1031
* 17 453
* 644 17
* 109 1034
= 1035 204
spec 866 5 867
refl 1033
law 1038
subst 1036 453 1002 1037 1039
spec 956 5 957
subst 1001 1033 1003 1040 1041
subst 1001 1003 988 1032 1042
= 833 738
refl 830
law 1045
subst 1044 829 844 868 1046
subst 998 999 988 1043 1047
subst 997 830 988 1048 985
subst 835 991 989 996 1049
subst 990 831 989 1050 985
= 816 992
= 815 1
* 452 1007
* 644 1009
= 1055 1
* 5 829
* 17 832
= 1058 67
refl 1057
law 1060
subst 1059 829 844 868 1061
* 1002 17
* 1004 1
* 17 647
= 1064 1065
spec 1013 452 1014
spec 1066 17 1067
* 453 17
* 1034 109
= 1070 745
refl 1069
law 1072
subst 1071 453 1002 1037 1073
= 1 1070
* 1034 1
* 644 67
= 1076 1077
spec 895 5 896
spec 1078 17 1079
subst 1075 1069 1054 1080 1073
subst 1056 1069 1063 1074 1081
subst 1056 1063 1057 1068 1082
subst 1056 1057 988 1062 1083
= 815 647
refl 822
law 1086
subst 1085 66 1007 1020 1087
subst 1053 1054 988 1084 1088
refl 823
law 1090
subst 1052 822 988 1089 1091
subst 828 991 989 996 1092
subst 828 989 831 1051 1093
subst 828 831 825 987 1094
mp 826 827 1095
intro 1096
mp 820 821 1097
intro 1098
mp 813 380 1099
intro 1100
gen 1101
mp 250 380 1102
intro 1103
dne 1104
mp 801 380 1105
intro 1106
gen 1107
mp 253 380 1108
intro 1109
dne 1110
mp 792 380 1111
intro 1112
gen 1113
mp 303 380 1114
intro 1115
dne 1116
intro 1117
intro 1118
gen 1119
gen 1120
gen 1121
gen 1122
mp 310 785 1123
intro 1124
= 630 672
imp 1126 86
all 1127
imp 1128 86
imp 1129 86
all 1130
imp 1131 86
spec 1130 1 380
= 280 278
spec 620 5 380
* 243 17
+ 124 1136
= 1 1137
refl 278
law 1139
subst 1138 278 280 380 1140
mp 1134 1135 1141
intro 1142
mp 622 1133 1143
intro 1144
mp 1132 380 1145
intro 1146
gen 1147
mp 283 380 1148
intro 1149
dne 1150
mp 625 380 1151
intro 1152
gen 1153
mp 286 380 1154
intro 1155
dne 1156
intro 1157
gen 1158
gen 1159
gen 1160
mp 300 1125 1161
intro 1162
= 664 500
imp 1164 86
all 1165
imp 1166 86
imp 1167 86
all 1168
imp 1169 86
+ 452 645
= 1171 794
imp 1172 86
all 1173
imp 1174 86
imp 1175 86
all 1176
imp 1177 86
+ 644 803
= 1179 806
imp 1180 86
all 1181
imp 1182 86
imp 1183 86
all 1184
imp 1185 86
v n9
* 1187 5
+ 802 1188
* 1187 1
+ 452 1190
= 1189 1191
imp 1192 86
all 1193
imp 1194 86
imp 1195 86
all 1196
imp 1197 86
+ 124 17
* 802 1199
+ 644 1200
= 1201 806
imp 1202 86
all 1203
imp 1204 86
spec 1196 143 380
* 644 143
+ 452 1207
* 644 25
+ 124 1209
= 1208 1210
spec 1203 25 380
= 1201 1
+ 452 832
+ 1214 645
* 802 124
+ 644 1216
* 802 17
+ 1217 1218
= 1219 1
+ 243 1034
+ 1221 645
* 802 109
+ 452 1223
+ 1224 1218
= 1225 1
+ 793 1034
+ 452 1218
+ 1228 1223
= 1229 1
+ 794 1034
+ 243 803
+ 1232 1223
= 1233 1
+ 1004 124
+ 865 1235
* 802 143
+ 243 1237
= 1 1238
= 1238 1
+ 865 1004
+ 124 1241
* 5 802
* 109 802
+ 1243 1244
+ 243 1245
= 1246 1
+ 124 1004
+ 865 1248
+ 243 1244
+ 1243 1250
+ 1243 1
= 1251 1252
spec 994 1004 995
refl 1249
law 1255
subst 1253 1248 1235 1254 1256
+ 243 1252
+ 1243 992
= 1258 1259
+ 452 8
+ 452 1
+ 5 1262
= 1261 1263
all 1264
spec 34 124 380
spec 1265 865 1266
spec 1260 1004 1267
subst 1247 1249 1236 1257 1268
= 1238 992
= 1237 1
* 644 42
+ 5 109
* 802 1273
= 1274 1
+ 647 1034
+ 803 1223
= 1277 1
+ 865 1034
+ 1243 1223
= 1280 1252
* 1 802
= 805 1282
spec 63 644 380
spec 1283 17 1284
refl 1279
law 1286
subst 1281 1034 1004 1285 1287
+ 1 1223
= 1277 1289
spec 1283 1 1284
refl 1276
law 1292
subst 1290 647 865 1291 1293
subst 1278 1279 1241 1288 1294
* 802 8
+ 803 805
= 1296 1297
* 1187 8
+ 1188 1190
= 1299 1300
all 1301
spec 71 644 380
spec 1302 1 1303
spec 1298 17 1304
subst 1275 1276 1241 1295 1305
= 1237 805
+ 1 109
= 110 1308
spec 15 17 380
spec 1309 1 1310
refl 1209
law 1312
subst 1307 25 42 1311 1313
subst 1271 1272 1241 1306 1314
refl 1210
law 1316
subst 1270 1209 1241 1315 1317
subst 1240 1242 1236 1269 1318
subst 1239 1210 1236 1319 1317
+ 865 124
+ 1321 1004
+ 1243 243
+ 1323 1244
= 1324 1
+ 1323 1
= 1326 1259
* 17 1187
+ 1328 5
+ 1329 1
+ 1328 8
= 1330 1331
all 1332
spec 23 865 380
spec 1333 124 1334
spec 1327 1004 1335
subst 1325 1249 1236 1257 1336
+ 1321 1034
+ 1323 1223
= 1339 1326
refl 1338
law 1341
subst 1340 1034 1004 1285 1342
= 1233 1289
= 1232 1
+ 124 865
spec 994 865 995
= 1232 992
refl 794
law 1349
subst 1348 647 865 1291 1350
subst 1345 1346 1321 1347 1351
refl 1231
law 1353
subst 1344 794 1321 1352 1354
subst 1234 1338 1322 1343 1355
subst 1234 1322 1236 1337 1356
subst 1234 1236 1210 1320 1357
= 1229 1289
refl 1227
law 1360
subst 1359 793 794 380 1361
subst 1230 1231 1210 1358 1362
+ 1004 243
+ 874 1364
= 1 1229
+ 874 243
+ 1367 1004
* 17 802
+ 1369 452
+ 1370 1244
= 1371 1
+ 243 1004
+ 874 1373
+ 452 1244
+ 1369 1375
+ 1369 1
= 1376 1377
+ 1 452
= 1262 1379
spec 15 243 380
spec 1380 1004 1381
refl 1374
law 1383
subst 1378 1373 1364 1382 1384
+ 1370 1
+ 1369 1262
= 1386 1387
* 109 1187
+ 1389 5
+ 1390 1
+ 1389 8
= 1391 1392
all 1393
spec 23 874 380
spec 1394 243 1395
spec 1388 1004 1396
subst 1372 1374 1365 1385 1397
+ 1367 1034
+ 1370 1223
= 1400 1386
refl 1399
law 1402
subst 1401 1034 1004 1285 1403
= 1228 1
+ 243 874
spec 1380 874 1381
= 1228 1262
spec 1283 5 1284
refl 793
law 1410
subst 1408 645 874 1409 1411
subst 1405 1406 1367 1407 1412
subst 1359 793 1367 1413 1361
subst 1230 1399 1368 1404 1414
subst 1230 1368 1365 1398 1415
subst 1366 1227 1365 1416 1361
+ 1364 874
+ 1244 452
+ 1419 1369
= 1420 1
+ 1004 1367
+ 1244 1377
+ 1244 1
+ 1369 1424
= 1423 1425
* 124 1187
+ 1427 8
+ 1427 1
+ 5 1429
= 1428 1430
all 1431
spec 34 1004 380
spec 1432 874 1433
spec 1426 243 1434
+ 1004 1406
+ 452 1369
+ 1244 1437
= 1438 1424
refl 1436
law 1440
subst 1439 1406 1367 1407 1441
+ 1419 1
+ 1244 1262
= 1443 1444
+ 1427 5
+ 1446 1
= 1447 1428
all 1448
spec 23 1004 380
spec 1449 243 1450
spec 1445 874 1451
subst 1421 1436 1422 1442 1452
subst 1421 1422 1365 1435 1453
+ 1364 645
+ 1419 1218
= 1456 1443
refl 1455
law 1458
subst 1457 645 874 1409 1459
+ 1 1218
= 1225 1461
= 1224 1
= 1224 1262
refl 1221
law 1465
subst 1464 1034 1004 1285 1466
subst 1463 1373 1364 1382 1467
refl 1222
law 1469
subst 1462 1221 1364 1468 1470
subst 1226 1455 1418 1460 1471
subst 1226 1418 1365 1454 1472
subst 1226 1365 1227 1417 1473
subst 1226 1227 1210 1363 1474
= 1219 1461
refl 1215
law 1477
subst 1476 1214 1221 380 1478
subst 1220 1222 1210 1475 1479
+ 916 452
+ 874 1481
= 1 1219
+ 1481 874
* 124 802
+ 1485 644
+ 1486 1369
= 1487 1
+ 874 452
+ 916 1489
+ 1485 1377
+ 1485 1
+ 1369 1492
= 1491 1493
* 243 1187
+ 1495 8
+ 1495 1
+ 5 1497
= 1496 1498
all 1499
spec 34 916 380
spec 1500 874 1501
spec 1494 452 1502
+ 452 874
+ 916 1504
+ 644 1369
+ 1485 1506
= 1507 1492
+ 644 1
+ 1 644
= 1509 1510
spec 15 452 380
spec 1511 874 1512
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
spec 23 916 380
spec 1523 452 1524
spec 1519 874 1525
subst 1488 1505 1490 1516 1526
subst 1488 1490 1482 1503 1527
+ 1481 645
+ 1486 1218
= 1530 1517
refl 1529
law 1532
subst 1531 645 874 1409 1533
= 1217 1
+ 452 916
spec 1511 916 1512
= 1217 1509
spec 1283 109 1284
refl 1214
law 1540
subst 1538 832 916 1539 1541
subst 1535 1536 1481 1537 1542
subst 1476 1214 1481 1543 1478
subst 1220 1529 1484 1534 1544
subst 1220 1484 1482 1528 1545
subst 1483 1215 1482 1546 1478
+ 874 916
+ 452 1548
+ 1369 1485
+ 644 1550
= 1551 1
+ 874 1536
+ 644 1485
+ 1369 1554
= 1555 1377
refl 1553
law 1557
subst 1556 1536 1481 1537 1558
+ 644 1377
+ 1369 1509
= 1560 1561
+ 802 8
+ 802 1
+ 5 1564
= 1563 1565
all 1566
spec 34 452 380
spec 1567 874 1568
spec 1562 916 1569
subst 1552 1553 1482 1559 1570
= 1201 1509
= 1200 1
* 644 1273
+ 17 124
* 802 1575
= 1576 1
+ 645 832
+ 1218 1216
= 1579 1
+ 874 832
+ 1369 1216
= 1582 1377
refl 1581
law 1584
subst 1583 832 916 1539 1585
+ 1 1216
= 1579 1587
refl 1578
law 1589
subst 1588 645 874 1409 1590
subst 1580 1581 1548 1586 1591
* 802 25
+ 1218 805
= 1593 1594
spec 1302 5 1303
spec 1595 109 1596
subst 1577 1578 1548 1592 1597
= 1200 805
spec 853 5 854
refl 1207
law 1601
subst 1599 143 1273 1600 1602
subst 1573 1574 1548 1598 1603
refl 1208
law 1605
subst 1572 1207 1548 1604 1606
subst 1213 1549 1482 1571 1607
subst 1213 1482 1215 1547 1608
subst 1213 1215 1210 1480 1609
mp 1211 1212 1610
intro 1611
mp 1205 1206 1612
intro 1613
mp 1198 380 1614
intro 1615
gen 1616
mp 797 380 1617
intro 1618
dne 1619
mp 1186 380 1620
intro 1621
gen 1622
mp 800 380 1623
intro 1624
dne 1625
mp 1178 380 1626
intro 1627
gen 1628
mp 250 380 1629
intro 1630
dne 1631
mp 1170 380 1632
intro 1633
gen 1634
mp 253 380 1635
intro 1636
dne 1637
intro 1638
intro 1639
gen 1640
gen 1641
gen 1642
gen 1643
mp 276 1163 1644
intro 1645
+ 109 130
= 279 1647
imp 1648 86
all 1649
imp 1650 86
= 279 130
imp 1652 86
all 1653
imp 1654 86
= 246 5
imp 1656 86
all 1657
imp 1658 86
+ 124 5
= 246 1660
imp 1661 86
all 1662
imp 1663 86
= 246 124
imp 1665 86
all 1666
imp 1667 86
imp 1664 1668
imp 1659 1669
= 455 5
imp 1671 86
all 1672
imp 1673 86
= 455 18
imp 1675 86
all 1676
imp 1677 86
= 455 17
imp 1679 86
all 1680
imp 1681 86
imp 1678 1682
imp 1674 1683
all 1684
spec 225 109 380
spec 1685 17 1686
spec 1670 132 1687
= 132 132
spec 1653 5 380
refl 132
law 1691
mp 1689 1690 1692
intro 1693
mp 1655 1688 1694
= 204 227
spec 1649 1 380
= 277 1
= 1 1647
refl 227
law 1700
subst 1699 227 228 380 1701
+ 0 277
= 1 1703
= 1703 1
+ 0 745
spec 3 745 380
= 1703 2
* 1 124
= 279 1709
spec 63 109 380
spec 1710 1 1711
refl 228
law 1713
subst 1708 204 745 1712 1714
subst 1705 1706 745 1707 1715
subst 1704 228 745 1716 1714
subst 1698 745 228 1717 1712
subst 1698 228 227 1702 1718
mp 1696 1697 1719
intro 1720
mp 1651 1695 1721
mp 304 380 1722
intro 1723
gen 1724
mp 231 380 1725
intro 1726
dne 1727
mp 208 380 1728
intro 1729
gen 1730
mp 234 380 1731
intro 1732
dne 1733
intro 1734
gen 1735
gen 1736
mp 242 1646 1737
intro 1738
= 204 416
imp 1740 86
all 1741
imp 1742 86
= 279 17
imp 1744 86
all 1745
imp 1746 86
= 279 18
imp 1748 86
all 1749
imp 1750 86
= 279 5
imp 1752 86
all 1753
imp 1754 86
imp 1751 1755
imp 1747 1756
= 246 17
imp 1758 86
all 1759
imp 1760 86
= 246 18
imp 1762 86
all 1763
imp 1764 86
imp 1765 1659
imp 1761 1766
all 1767
spec 220 17 380
spec 1768 1 1769
spec 1757 5 1770
mp 216 1771 380
subst 1755 8 13 404 380
mp 1743 1772 1773
intro 1774
intro 1775
gen 1776
gen 1777
gen 1778
mp 226 1739 1779
intro 1780
= 279 345
imp 1782 86
all 1783
= 246 109
imp 1785 86
all 1786
imp 1787 86
+ 355 1
= 1789 124
imp 1790 86
all 1791
imp 1792 86
= 17 0
= 1 109
refl 17
law 1796
subst 1795 17 0 380 1797
spec 89 124 380
subst 1674 0 17 1798 1799
intro 1800
= 110 0
imp 1802 86
all 1803
imp 1804 86
spec 202 17 380
+ 109 124
+ 1807 1
+ 0 124
= 1808 1809
imp 1810 86
all 1811
imp 1812 86
+ 1660 1
+ 0 5
= 1814 1815
imp 1816 86
all 1817
imp 1818 86
= 125 0
imp 1820 86
all 1821
imp 1822 86
imp 1819 1823
+ 243 5
+ 1825 1
= 1826 18
imp 1827 86
all 1828
imp 1829 86
= 992 17
imp 1831 86
all 1832
imp 1833 86
imp 1830 1834
all 1835
spec 151 17 380
spec 1836 0 1837
spec 1824 109 1838
= 1789 1809
imp 1840 86
all 1841
imp 1842 86
= 1808 355
imp 1844 86
all 1845
imp 1846 86
+ 124 243
+ 1848 1
+ 243 124
= 1849 1850
imp 1851 86
all 1852
imp 1853 86
+ 1850 1
= 1855 5
imp 1856 86
all 1857
imp 1858 86
= 1849 5
imp 1860 86
all 1861
imp 1862 86
imp 1859 1863
imp 1854 1864
+ 0 109
+ 243 452
+ 1867 1
= 1868 17
imp 1869 86
all 1870
imp 1871 86
= 1868 5
imp 1873 86
all 1874
imp 1875 86
imp 105 1876
imp 1872 1877
all 1878
+ 17 109
spec 122 1880 380
spec 1879 345 1881
spec 1865 1866 1882
= 1880 345
= 1807 1
imp 1885 1863
spec 107 1880 380
spec 1886 345 1887
= 1 355
spec 853 17 854
refl 345
law 1891
subst 1889 345 1880 1890 1892
mp 1884 1888 1893
mp 1847 1883 1894
= 125 1809
imp 1896 86
all 1897
imp 1898 86
= 1855 243
imp 1900 86
all 1901
imp 1902 86
= 992 5
imp 1904 86
all 1905
imp 1906 86
imp 1907 1859
imp 1903 1908
+ 452 243
+ 1910 1
= 1911 17
imp 1912 86
all 1913
imp 1914 86
= 1911 5
imp 1916 86
all 1917
imp 1918 86
imp 105 1919
imp 1915 1920
all 1921
spec 122 345 380
spec 1922 109 1923
spec 1909 1866 1924
mp 1793 1925 380
= 109 1866
= 124 1
imp 1928 1907
spec 107 109 380
spec 1929 1866 1930
= 1 1809
spec 3 109 380
refl 1866
law 1934
subst 1932 1866 109 1933 1935
mp 1927 1931 1936
mp 1899 1926 1937
mp 1843 1895 1938
mp 1813 1839 1939
mp 1805 1806 1940
mp 1794 1801 1941
intro 1942
+ 244 1
= 1944 124
imp 1945 86
all 1946
imp 1947 86
= 1789 244
imp 1949 86
all 1950
imp 1951 86
= 1855 829
imp 1953 86
all 1954
imp 1955 86
+ 829 1
= 1957 5
imp 1958 86
all 1959
imp 1960 86
imp 1961 1859
imp 1956 1962
spec 1922 279 1923
spec 1963 109 1964
= 345 279
= 355 1
imp 1967 1859
spec 107 345 380
spec 1968 279 1969
= 1 244
refl 279
law 1972
subst 1971 279 345 380 1973
mp 1966 1970 1974
mp 1952 1965 1975
+ 1136 1
= 1977 124
imp 1978 86
all 1979
imp 1980 86
= 1944 1136
imp 1982 86
all 1983
imp 1984 86
* 452 109
= 1957 1986
imp 1987 86
all 1988
imp 1989 86
+ 1986 1
= 1991 5
imp 1992 86
all 1993
imp 1994 86
imp 1995 1961
imp 1990 1996
+ 832 1
= 1998 17
imp 1999 86
all 2000
imp 2001 86
= 1998 5
imp 2003 86
all 2004
imp 2005 86
imp 105 2006
imp 2002 2007
all 2008
spec 122 279 380
spec 2009 277 2010
spec 1997 109 2011
= 992 243
imp 2013 86
all 2014
imp 2015 86
= 1262 452
imp 2017 86
all 2018
imp 2019 86
= 1957 453
imp 2021 86
all 2022
imp 2023 86
imp 105 2024
imp 2020 2025
= 1509 644
imp 2027 86
all 2028
imp 2029 86
+ 1034 1
= 2031 645
imp 2032 86
all 2033
imp 2034 86
imp 105 2035
imp 2030 2036
all 2037
= 1564 109
imp 2039 86
all 2040
imp 2041 86
+ 1218 1
= 2043 132
imp 2044 86
all 2045
imp 2046 86
imp 105 2047
imp 2042 2048
all 2049
all 2050
spec 141 124 380
spec 2051 124 2052
spec 2038 1 2053
spec 2026 5 2054
spec 94 124 380
mp 2016 2055 2056
imp 118 86
= 8 109
imp 2059 86
all 2060
imp 2061 86
imp 2058 2062
spec 183 5 380
spec 2063 1 2064
mp 177 2065 380
mp 181 2057 2066
mp 1985 2012 2067
= 277 109
= 1136 1
imp 2070 1995
spec 107 277 380
spec 2071 109 2072
mp 2069 2073 380
mp 1981 2068 2074
mp 1948 1976 2075
mp 1793 1943 2076
mp 1788 380 2077
intro 2078
= 455 124
imp 2080 86
all 2081
imp 2082 86
spec 2081 1 380
= 490 355
+ 1 453
= 2086 852
= 453 124
imp 2087 2088
+ 1 1034
= 2090 13
= 1034 5
imp 2091 2092
all 2093
spec 46 246 380
spec 2094 109 2095
spec 2089 124 2096
= 664 1
+ 1136 246
+ 1986 453
= 2100 1
* 243 25
* 452 143
= 2103 1
= 2103 455
refl 2102
law 2106
subst 2105 25 5 380 2107
subst 2104 244 355 380 2108
= 1 2103
* 452 110
+ 1986 455
= 2111 2112
* 644 8
+ 645 647
= 2114 2115
all 2116
spec 71 243 380
spec 2117 17 2118
spec 2113 1 2119
subst 2110 2102 2099 2120 2107
subst 2101 2102 355 2109 2121
= 664 2086
= 1 1986
refl 1136
law 2125
subst 2124 1136 124 380 2126
refl 490
law 2128
subst 2123 124 1136 2127 2129
subst 2098 2099 355 2122 2130
mp 2085 2097 2131
mp 1785 2084 2132
intro 2133
mp 2083 380 2134
intro 2135
gen 2136
mp 104 380 2137
intro 2138
dne 2139
mp 1788 380 2140
intro 2141
mp 177 2079 2142
intro 2143
dne 2144
mp 1788 380 2145
intro 2146
gen 2147
mp 1784 380 2148
intro 2149
dne 2150
mp 1747 380 2151
intro 2152
gen 2153
mp 207 380 2154
intro 2155
dne 2156
intro 2157
intro 2158
gen 2159
gen 2160
gen 2161
mp 221 1781 2162
intro 2163
spec 196 1 380
spec 195 0 2165
mp 201 2166 380
spec 99 1 380
mp 99 2167 2168
intro 2169
gen 2170
mp 203 2164 2171
intro 2172
= 154 17
imp 2174 86
all 2175
imp 2176 86
spec 166 5 380
s 109
+ 2179 1
= 2180 17
imp 2181 86
all 2182
imp 2183 86
= 2180 5
imp 2185 86
all 2186
imp 2187 86
imp 105 2188
imp 2184 2189
s 124
+ 2191 1
= 2192 17
imp 2193 86
all 2194
imp 2195 86
= 2192 5
imp 2197 86
all 2198
imp 2199 86
imp 105 2200
imp 2196 2201
all 2202
spec 122 6 380
spec 2203 1 2204
spec 2190 5 2205
imp 736 86
imp 2207 2188
imp 118 2208
spec 192 5 380
spec 2209 1 2210
mp 105 2211 380
mp 185 2212 380
mp 189 2206 2213
mp 181 2214 380
mp 2177 2178 2215
intro 2216
dne 2217
intro 2218
intro 2219
gen 2220
gen 2221
mp 197 2173 2222
intro 2223
spec 175 1 380
mp 169 2225 380
= 2192 109
imp 2227 86
all 2228
imp 2229 86
spec 2228 1 380
+ 2191 5
= 2232 1
= 1 1199
refl 143
law 2235
subst 2234 143 17 380 2236
subst 1795 17 143 2237 1797
= 2232 125
= 1 17
refl 5
law 2241
subst 2240 5 170 380 2242
+ 51 1308
+ 109 170
+ 124 6
= 1 2246
= 2246 1
+ 51 1
+ 109 2249
+ 51 5
+ 124 2251
= 2252 1
+ 51 110
+ 51 1660
= 2255 2249
spec 853 1 854
refl 2254
law 2258
subst 2256 110 1308 2257 2259
+ 124 2249
+ 51 125
= 2261 2262
+ 243 8
+ 5 992
= 2264 2265
all 2266
spec 34 109 380
spec 2267 51 2268
spec 2263 1 2269
subst 2253 2254 2244 2260 2270
= 2246 125
= 6 1
+ 1 51
spec 15 1 380
spec 14 51 2275
+ 5 51
= 1 2277
= 2277 1
+ 1 0
s 2280
s 760
= 2282 170
add0 1
law 2284
refl 2281
law 2286
subst 2283 2280 1 2285 2287
addS 1 0
law 2289
subst 2279 2281 170 2288 2290
refl 2274
law 2292
subst 2278 2274 170 2291 2293
subst 2273 2274 2249 2276 2294
refl 2245
law 2296
subst 2272 170 2249 2295 2297
subst 2248 2250 2244 2271 2298
subst 2247 2245 2244 2299 2297
+ 51 109
+ 2301 1
+ 51 124
+ 2303 5
= 2304 1
+ 2303 1
= 2306 2262
+ 2251 1
+ 51 8
= 2308 2309
all 2310
spec 23 51 380
spec 2311 109 2312
spec 2307 1 2313
subst 2305 2254 2244 2260 2314
= 2232 13
= 2191 1
+ 109 51
spec 853 51 854
+ 124 51
= 1 2320
= 2320 1
+ 109 0
s 2323
+ 124 0
s 2325
= 2326 170
add0 109
law 2328
refl 2324
law 2330
subst 2327 2323 109 2329 2331
addS 109 0
law 2333
subst 2322 2324 2179 2332 2334
refl 2318
law 2336
subst 2321 2318 2179 2335 2337
subst 2317 2318 2301 2319 2338
refl 2180
law 2340
subst 2316 2179 2301 2339 2341
subst 2233 2302 2244 2315 2342
subst 2233 2244 2245 2300 2343
subst 2239 170 5 2243 2344
subst 2233 143 17 2238 2345
mp 2181 2231 2346
intro 2347
mp 2230 380 2348
intro 2349
gen 2350
mp 173 2226 2351
intro 2352
dne 2353
mp 2184 380 2354
intro 2355
= 109 1
= 109 110
= 1 5
refl 1
law 2360
subst 2359 1 0 380 2361
= 1 2323
+ 17 0
add0 17
law 2365
refl 2364
law 2367
subst 2363 2364 17 2366 2368
subst 2358 0 1 2362 2369
subst 2357 25 5 380 2370
mp 37 380 2371
intro 2372
dne 2373
mp 2184 380 2374
intro 2375
mp 169 2356 2376
intro 2377
dne 2378
mp 2184 380 2379
intro 2380
gen 2381
mp 104 380 2382
intro 2383
dne 2384
intro 2385
intro 2386
gen 2387
gen 2388
mp 193 2224 2389
intro 2390
imp 189 86
= 8 153
imp 2393 86
all 2394
imp 2395 86
imp 2392 2396
all 2397
imp 183 2398
all 2399
imp 99 86
imp 2401 201
all 2402
ind 183
mp 99 380 2168
intro 2405
dne 2406
intro 2407
gen 2408
mp 2403 2404 2409
= 25 2179
imp 2411 86
all 2412
imp 2413 86
= 8 2191
imp 2415 86
all 2416
imp 2417 86
spec 160 1 380
spec 159 17 2419
= 125 5
imp 2421 86
all 2422
imp 2423 86
imp 2424 86
= 8 124
imp 2426 86
all 2427
imp 2428 86
imp 2425 2429
spec 2430 1 380
= 2192 6
imp 2432 86
all 2433
imp 2434 86
imp 2424 2435
spec 160 17 380
spec 2436 1 2437
mp 118 2438 380
subst 2200 170 5 2243 2439
mp 2184 380 2440
intro 2441
mp 2058 2431 2442
mp 2062 2420 2443
subst 2418 170 5 2243 2444
mp 2414 380 2445
intro 2446
gen 2447
mp 173 2226 2448
intro 2449
dne 2450
mp 2396 380 2451
intro 2452
= 8 2179
imp 2454 86
all 2455
imp 2456 86
spec 99 6 380
subst 2457 0 1 2362 2458
mp 2396 380 2459
intro 2460
mp 169 2453 2461
intro 2462
dne 2463
intro 2464
gen 2465
intro 2466
gen 2467
mp 2400 2410 2468
mp 184 2391 2469
intro 2470
= 170 0
imp 2472 86
= 6 170
imp 2474 86
all 2475
imp 2476 86
imp 2473 2477
imp 175 2478
all 2479
= 0 0
imp 2481 86
= 0 170
imp 2483 86
all 2484
imp 2485 86
imp 2482 2486
ind 175
refl 0
law 2489
mp 2481 380 2490
intro 2491
dne 2492
intro 2493
mp 2487 2488 2494
= 170 170
spec 2475 1 380
refl 170
law 2498
mp 2496 2497 2499
intro 2500
intro 2501
intro 2502
gen 2503
mp 2480 2495 2504
mp 176 2471 2505
intro 2506
nz 1
law 2508
+ 5 170
= 2510 760
+ 1 6
= 2512 2280
= 6 0
imp 2513 2514
+ 1 153
= 2516 13
= 153 5
imp 2517 2518
all 2519
spec 46 170 380
spec 2520 0 2521
spec 2515 5 2522
+ 17 6
= 2524 1
+ 153 5
= 2526 1
= 1 2364
refl 760
law 2529
subst 2528 760 5 762 2530
subst 2527 5 760 2531 380
+ 51 13
= 1 2526
+ 51 17
+ 2535 5
= 2536 1
+ 51 18
= 2538 2249
refl 2309
law 2540
subst 2539 8 13 404 2541
+ 2535 1
+ 51 25
= 2543 2544
spec 2311 5 2312
spec 2545 1 2546
subst 2537 2309 2533 2542 2547
= 2526 13
= 153 1
spec 402 51 403
+ 17 51
= 1 2552
= 2552 1
s 2364
= 2555 170
refl 2282
law 2557
subst 2556 760 5 762 2558
addS 5 0
law 2560
subst 2554 2282 6 2559 2561
refl 2277
law 2563
subst 2553 2277 6 2562 2564
subst 2550 2277 2251 2551 2565
refl 7
law 2567
subst 2549 6 2251 2566 2568
subst 2527 2308 2533 2548 2569
subst 2534 7 2533 2570 2568
+ 5 2249
+ 17 2251
= 2573 1
+ 17 2249
= 2575 2544
+ 109 8
+ 5 110
= 2577 2578
all 2579
spec 34 5 380
spec 2580 51 2581
spec 2576 1 2582
subst 2574 2309 2533 2542 2583
= 2524 25
refl 2510
law 2586
subst 2585 170 2249 2295 2587
subst 2525 2572 2533 2584 2588
subst 2525 2533 7 2571 2589
subst 2525 7 760 2532 2590
mp 2511 2523 2591
mp 2472 2509 2592
mp 86 380 2593
intro 2594
gen 2595
mp 164 380 2596
intro 2597
dne 2598
intro 2599
gen 2600
mp 167 2507 2601
intro 2602
= 2180 153
imp 2604 86
all 2605
imp 2606 86
spec 2605 1 380
+ 2179 5
= 2609 170
= 1 143
refl 25
law 2612
subst 2611 25 5 380 2613
subst 2240 5 25 2614 2242
= 2609 1
+ 51 42
s 25
s 143
= 1 2619
= 2619 1
+ 42 51
+ 1273 51
= 2623 1
+ 1 2535
= 2572 2309
spec 34 1 380
spec 33 51 2627
spec 2626 17 2628
+ 1 2552
+ 5 2318
= 2631 8
spec 1309 51 1310
refl 2630
law 2634
subst 2632 2552 2535 2633 2635
+ 1273 1
= 2637 2578
spec 23 1 380
spec 22 17 2639
spec 2638 51 2640
subst 2624 2630 2625 2636 2641
subst 2624 2625 2617 2629 2642
s 42
= 1 2623
+ 42 0
s 2646
+ 1273 0
s 2648
= 2649 170
add0 42
law 2651
refl 2647
law 2653
subst 2650 2646 42 2652 2654
addS 42 0
law 2656
subst 2624 2647 2644 2655 2657
refl 2622
law 2659
subst 2645 2622 2644 2658 2660
= 2619 170
refl 2618
law 2663
subst 2662 25 42 1311 2664
subst 2621 2644 2622 2661 2665
subst 2621 2622 2617 2643 2666
subst 2620 2618 2617 2667 2664
+ 2301 5
= 2669 1
+ 51 143
= 2671 2249
refl 2544
law 2673
subst 2672 25 42 1311 2674
= 2302 2254
spec 2311 17 2312
spec 2676 1 2677
subst 2670 2544 2617 2675 2678
= 2609 13
= 2179 1
= 1 2318
= 2318 1
= 2324 170
refl 2555
law 2685
subst 2684 2364 17 2366 2686
addS 17 0
law 2688
subst 2683 2555 153 2687 2689
refl 2552
law 2691
subst 2682 2552 153 2690 2692
subst 2681 2552 2535 2633 2693
refl 154
law 2695
subst 2680 153 2535 2694 2696
subst 2616 2543 2617 2679 2697
subst 2616 2617 2618 2668 2698
subst 2610 25 5 2615 2699
mp 155 2608 2700
intro 2701
mp 2607 380 2702
intro 2703
gen 2704
mp 104 380 2705
intro 2706
dne 2707
intro 2708
gen 2709
gen 2710
mp 161 2603 2711
intro 2712
spec 127 1 380
+ 110 5
= 2715 18
= 1814 110
= 1660 109
imp 2717 2718
+ 243 17
+ 2720 1
= 2721 8
= 2720 5
imp 2722 2723
all 2724
spec 40 110 380
spec 2725 17 2726
spec 2719 5 2727
+ 1660 17
= 2729 1
+ 1 1273
+ 1199 5
= 1 2732
= 2732 1
+ 1575 5
= 2735 1
+ 5 1308
spec 2580 1 2581
spec 32 109 2738
+ 17 1660
= 2740 25
refl 2578
law 2742
subst 2741 110 1308 2257 2743
+ 1575 1
+ 17 125
= 2745 2746
= 144 2577
all 2748
spec 23 5 380
spec 2749 109 2750
spec 2747 1 2751
subst 2736 2578 2737 2744 2752
subst 2736 2737 2731 2739 2753
= 2732 13
refl 144
law 2756
subst 2755 143 1273 1600 2757
subst 2734 2637 2731 2754 2758
subst 2733 144 2731 2759 2757
+ 1308 5
+ 5 124
+ 2762 17
= 2763 1
+ 1 143
+ 5 1199
= 2766 8
refl 2765
law 2768
subst 2767 143 1273 1600 2769
+ 2762 1
+ 5 125
= 2771 2772
spec 22 109 2639
spec 2773 5 2774
subst 2764 2765 2731 2770 2775
= 2729 42
refl 2715
law 2778
subst 2777 110 1308 2257 2779
subst 2730 2761 2731 2776 2780
subst 2730 2731 144 2760 2781
subst 2730 144 18 380 2782
mp 2716 2728 2783
mp 111 2714 2784
intro 2785
mp 129 380 2786
intro 2787
gen 2788
mp 147 380 2789
intro 2790
dne 2791
intro 2792
gen 2793
gen 2794
gen 2795
mp 152 2713 2796
intro 2797
* 243 109
+ 2799 1
= 2800 130
imp 2801 86
all 2802
imp 2803 86
* 452 124
+ 2805 1
= 2806 2799
imp 2807 86
all 2808
imp 2809 86
+ 859 279
+ 2799 2811
= 2812 130
spec 2808 2811 380
* 17 124
+ 2815 61
+ 2805 2816
= 2817 745
= 1 243
+ 452 17
= 1 2820
refl 1825
law 2822
subst 2821 1825 124 380 2823
refl 124
law 2825
subst 2819 124 1825 2824 2826
* 2820 5
+ 2815 2828
+ 2805 2829
* 2820 1
= 2830 2831
= 1 1660
refl 110
law 2834
subst 2833 110 17 380 2835
subst 1795 17 110 2836 1797
= 2830 1
* 1 243
* 109 243
+ 859 2840
+ 2839 2841
+ 61 2842
* 1825 110
* 2820 1660
= 1 2845
= 2845 1
+ 5 243
* 2848 1308
+ 17 452
* 2850 2762
= 2851 1
+ 61 859
+ 2839 2840
+ 2853 2854
+ 1007 2815
* 124 452
+ 1002 2857
+ 2856 2858
= 2859 1
+ 859 2854
+ 61 2861
+ 2815 2858
+ 1007 2863
+ 1007 1
= 2864 2865
+ 1002 1
+ 2815 2867
+ 2815 1
+ 1002 2869
= 2868 2870
+ 2840 8
+ 2840 1
+ 5 2873
= 2872 2874
all 2875
spec 34 859 380
spec 2876 2839 2877
spec 2871 2840 2878
refl 2862
law 2880
subst 2866 2861 2842 2879 2881
+ 2856 1
+ 1007 2869
= 2883 2884
+ 1009 5
+ 2886 1
+ 1009 8
= 2887 2888
all 2889
spec 23 61 380
spec 2890 859 2891
spec 2885 2854 2892
subst 2860 2862 2843 2882 2893
* 5 1308
* 243 1308
+ 2895 2896
* 17 2762
* 452 2762
+ 2898 2899
= 2900 1
+ 2853 2896
+ 2856 2899
= 2903 2883
= 2899 1
+ 246 2799
+ 453 2805
= 2907 1
+ 2839 2799
+ 1002 2805
= 2910 2867
= 455 872
spec 63 243 380
spec 2912 109 2913
refl 2909
law 2915
subst 2911 2799 2840 2914 2916
+ 1 2805
= 2907 2918
spec 2912 1 2913
refl 2906
law 2921
subst 2919 246 2839 2920 2922
subst 2908 2909 2854 2917 2923
* 452 8
+ 453 455
= 2925 2926
spec 2117 1 2118
spec 2927 109 2928
subst 2905 2906 2854 2924 2929
refl 2902
law 2931
subst 2904 2896 2854 2930 2932
+ 1 2899
= 2900 2934
= 2898 1
+ 56 859
+ 66 2815
+ 1 2815
= 2938 2939
= 67 738
spec 63 5 380
spec 2941 1 2942
refl 2937
law 2944
subst 2940 56 61 2943 2945
* 109 8
+ 132 204
= 2947 2948
all 2949
spec 71 5 380
spec 2950 1 2951
spec 69 109 2952
subst 2936 2937 2853 2946 2953
refl 2897
law 2955
subst 2935 2895 2853 2954 2956
subst 2901 2902 2855 2933 2957
* 2850 1
+ 67 455
= 2959 2960
* 143 1
+ 204 56
= 2962 2963
all 2964
spec 77 5 380
spec 2965 243 2966
spec 2961 1308 2967
subst 2852 2897 2855 2958 2968
subst 2852 2855 2843 2894 2969
* 2848 110
* 2850 1660
= 2972 2959
refl 2971
law 2974
subst 2973 110 1308 2257 2975
* 1 1660
= 2845 2977
spec 1380 5 1381
refl 2844
law 2980
subst 2978 1825 2848 2979 2981
subst 2847 2971 2849 2976 2982
subst 2847 2849 2843 2970 2983
subst 2846 2844 2843 2984 2981
+ 2839 859
+ 61 2986
+ 2840 2987
+ 1002 2815
+ 1007 2989
+ 2857 2990
= 2991 1
+ 2840 2986
+ 61 2993
+ 2857 2989
+ 1007 2995
= 2996 2865
= 2995 1
+ 2840 859
+ 2839 2999
+ 2857 2815
+ 1002 3001
= 3002 2867
+ 2857 1
+ 1 2857
= 3004 3005
spec 15 2840 380
spec 3006 859 3007
refl 3000
law 3009
subst 3003 2999 2841 3008 3010
+ 2857 2867
+ 1002 3004
= 3012 3013
* 243 644
+ 3015 8
+ 3015 1
+ 5 3017
= 3016 3018
all 3019
spec 34 2840 380
spec 3020 2839 3021
spec 3014 859 3022
subst 2998 3000 2842 3011 3023
refl 2994
law 3025
subst 2997 2993 2842 3024 3026
+ 2857 2865
+ 1007 3004
= 3028 3029
spec 3020 61 3021
spec 3030 2986 3031
subst 2992 2994 2843 3027 3032
* 1825 1
+ 859 3034
+ 2840 3035
+ 2857 2829
= 3037 3004
= 2829 1
+ 61 2839
+ 859 3040
+ 1007 1002
+ 2815 3042
= 3043 1
+ 859 2839
+ 61 3045
+ 2815 1002
+ 1007 3047
= 3048 2865
= 2869 2939
spec 15 859 380
spec 3050 2839 3051
refl 3046
law 3053
subst 3049 3045 2986 3052 3054
+ 2815 2865
= 3056 2884
spec 2876 61 2877
spec 3057 2839 3058
subst 3044 3046 2987 3055 3059
= 2829 2869
= 2828 1
* 2848 1
* 2850 5
= 3064 1
+ 56 246
+ 66 453
= 3067 1
+ 61 246
+ 1007 453
= 3070 2865
refl 3069
law 3072
subst 3071 246 2839 2920 3073
= 3067 2086
refl 3066
law 3076
subst 3075 56 61 2943 3077
subst 3068 3069 3040 3074 3078
spec 2961 1 2967
subst 3065 3066 3040 3079 3080
= 2828 61
refl 3034
law 3083
subst 3082 1825 2848 2979 3084
subst 3062 3063 3040 3081 3085
refl 3035
law 3087
subst 3061 3034 3040 3086 3088
subst 3039 3041 2987 3060 3089
refl 3036
law 3091
subst 3038 3035 2987 3090 3092
+ 1 2829
= 2830 3094
+ 2799 3035
refl 3096
law 3097
subst 3095 2799 2840 2914 3098
subst 2838 3036 2988 3093 3099
subst 2838 2988 2843 3033 3100
subst 2838 2843 2844 2985 3101
subst 2832 110 17 2837 3102
subst 2818 1825 124 2827 3103
mp 2813 2814 3104
intro 3105
mp 2810 380 3106
intro 3107
gen 3108
mp 113 380 3109
intro 3110
dne 3111
mp 2804 380 3112
intro 3113
gen 3114
mp 128 380 3115
intro 3116
dne 3117
intro 3118
intro 3119
gen 3120
gen 3121
gen 3122
gen 3123
mp 142 2798 3124
intro 3125
= 125 17
imp 3127 86
all 3128
imp 3129 86
= 992 109
imp 3131 86
all 3132
imp 3133 86
+ 124 8
= 3135 17
spec 3132 8 380
+ 243 18
= 3138 1
= 3138 13
= 1 124
= 1 2720
refl 1660
law 3143
subst 3142 1660 109 380 3144
refl 109
law 3146
subst 3141 109 1660 3145 3147
+ 1 2762
+ 2720 5
= 1 3150
= 3150 1
+ 17 243
+ 3153 5
= 3154 1
+ 5 852
spec 32 124 2738
+ 17 1825
= 3158 25
spec 994 1 995
refl 2772
law 3161
subst 3159 125 852 3160 3162
+ 3153 1
+ 17 992
= 3164 3165
spec 2749 124 2750
spec 3166 1 3167
subst 3155 2772 3156 3163 3168
subst 3155 3156 3149 3157 3169
= 3150 13
spec 994 5 995
refl 1814
law 3173
subst 3171 1660 2762 3172 3174
subst 3152 2771 3149 3170 3175
subst 3151 1814 3149 3176 3174
+ 124 13
+ 243 416
= 3179 1
+ 1 1660
+ 5 2720
= 3182 8
refl 3181
law 3184
subst 3183 1660 2762 3172 3185
spec 1265 1 1266
spec 2266 5 3187
subst 3180 3181 3149 3186 3188
= 3138 992
refl 3135
law 3191
subst 3190 8 13 404 3192
subst 3139 3178 3149 3189 3193
subst 3139 3149 1814 3177 3194
subst 3140 1660 109 3148 3195
subst 3139 110 17 2837 3196
mp 3136 3137 3197
intro 3198
mp 3134 380 3199
intro 3200
gen 3201
mp 113 380 3202
intro 3203
dne 3204
mp 3130 380 3205
intro 3206
gen 3207
mp 113 380 3208
intro 3209
dne 3210
intro 3211
intro 3212
gen 3213
gen 3214
gen 3215
mp 123 3126 3216
intro 3217
= 760 1
spec 103 0 380
= 2364 1
subst 3221 5 1 380 762
mp 3219 3220 3222
intro 3223
intro 3224
gen 3225
gen 3226
mp 108 3218 3227
intro 3228
spec 97 1 380
spec 3 1 380
mp 3 3230 3231
intro 3232
gen 3233
mp 100 3229 3234
intro 3235
= 2280 1
spec 92 0 380
mp 3237 3238 2285
intro 3239
gen 3240
mp 95 3236 3241
intro 3242
= 392 0
spec 87 0 380
mp 3244 3245 421
intro 3246
gen 3247
mp 90 3243 3248
intro 3249
* 66 170
* 5 170
* 17 3252
= 3251 3253
imp 81 3254
all 3255
* 56 0
* 5 392
= 3257 3258
ind 81
* 66 0
= 3261 1
= 0 1
= 731 67
= 1 384
refl 392
law 3266
subst 3265 392 0 421 3267
refl 384
law 3269
subst 3264 0 392 3268 3270
= 1 731
mul0 5
law 3273
subst 3272 384 0 3274 3270
subst 3263 384 3258 3271 3275
mul0 56
law 3277
subst 3262 0 3258 3276 3278
mp 3259 3260 3279
* 814 6
= 3281 1
+ 79 66
* 814 5
+ 3284 814
= 3285 1
+ 80 66
* 109 66
+ 3288 814
= 3289 1
+ 56 5
* 17 3291
+ 66 17
* 109 3293
= 3294 204
* 17 6
= 1 3296
mulS 5 1
law 3298
refl 3252
law 3300
subst 3297 3252 3291 3299 3301
refl 3292
law 3303
subst 3295 3291 3252 3302 3304
= 1 3294
+ 66 1
* 109 3307
+ 3288 204
= 3308 3309
* 124 8
+ 277 279
= 3311 3312
all 3313
spec 71 17 380
spec 3314 56 3315
spec 3310 5 3316
subst 3306 3292 3287 3317 3304
subst 3290 3292 3253 3305 3318
+ 1 814
= 3285 3320
refl 3283
law 3322
subst 3321 79 80 380 3323
subst 3286 3287 3253 3319 3324
mulS 66 1
law 3326
subst 3282 3283 3253 3325 3327
intro 3328
gen 3329
mp 3256 3280 3330
gen 3331
gen 3332
mp 84 3250 3333
intro 3334
* 345 5
= 3336 1
* 1 18
* 5 345
= 3339 1
+ 738 61
+ 859 1007
= 3342 1
+ 67 61
+ 132 1007
+ 132 1
= 3345 3346
spec 63 1 380
spec 62 5 3348
refl 3344
law 3350
subst 3347 61 56 3349 3351
+ 1 1007
= 3342 3353
spec 62 17 3348
refl 3341
law 3356
subst 3354 738 67 3355 3357
subst 3343 3344 74 3352 3358
* 5 110
+ 859 56
= 3360 3361
spec 71 1 380
spec 70 17 3363
spec 3362 5 3364
subst 3340 3341 74 3359 3365
* 345 1
* 1 345
= 3367 3368
spec 63 18 380
spec 3369 1 3370
subst 3337 3338 74 3366 3371
gen 3372
gen 3373
gen 3374
mp 78 3335 3375
intro 3376
* 17 2510
* 17 170
+ 66 3379
= 3378 3380
imp 69 3381
all 3382
* 5 2280
+ 56 384
= 3384 3385
ind 69
* 17 760
= 3388 1
= 66 1
+ 56 0
+ 66 0
= 3392 3307
refl 3391
law 3394
subst 3393 0 384 3275 3395
= 1 3392
add0 56
law 3398
subst 3397 3391 56 3399 3395
subst 3390 3391 3385 3396 3400
= 3388 67
refl 3384
law 3403
subst 3402 2280 1 2285 3404
subst 3389 56 3385 3401 3405
mp 3386 3387 3406
* 109 2524
= 3408 1
* 17 9
s 18
* 109 3411
= 3412 1
+ 65 17
* 109 18
+ 3415 109
= 3416 1
+ 68 17
+ 814 132
+ 3419 109
= 3420 1
+ 67 17
+ 66 3422
+ 132 109
+ 814 3424
+ 814 1
= 3425 3426
* 109 6
= 1 3428
mulS 17 1
law 3430
refl 3379
law 3432
subst 3429 3379 3422 3431 3433
refl 3423
law 3435
subst 3427 3422 3379 3434 3436
+ 3419 1
+ 814 3346
= 3438 3439
* 124 109
+ 3441 5
+ 3442 1
+ 3441 8
= 3443 3444
all 3445
spec 23 66 380
spec 3446 67 3447
spec 3440 17 3448
subst 3421 3423 3380 3437 3449
= 3416 1308
refl 3414
law 3452
subst 3451 65 68 380 3453
subst 3417 3418 3380 3450 3454
mulS 17 8
law 3456
subst 3413 3414 3380 3455 3457
= 3408 204
addS 5 1
law 3460
refl 3378
law 3462
subst 3459 2510 9 3461 3463
subst 3409 3410 3380 3458 3464
intro 3465
gen 3466
mp 3383 3407 3467
gen 3468
gen 3469
mp 72 3377 3470
intro 3471
* 170 5
= 3252 3473
imp 62 3474
all 3475
= 392 48
ind 62
= 384 1
* 0 5
= 1 3480
spec 49 1 380
refl 48
law 3483
subst 3481 48 0 3482 3484
subst 3479 0 48 3485 421
mp 3477 3478 3486
= 3296 1
= 3293 1
+ 61 5
* 6 17
= 1 3491
spec 59 1 380
spec 58 5 3493
refl 3473
law 3495
subst 3492 3473 3490 3494 3496
= 3293 42
refl 3291
law 3499
subst 3498 56 61 380 3500
subst 3489 3490 3473 3497 3501
subst 3488 3291 3473 3502 3299
intro 3503
gen 3504
mp 3476 3487 3505
gen 3506
mp 64 3472 3507
intro 3508
* 6 170
+ 3252 170
= 3510 3511
imp 58 3512
all 3513
* 170 0
+ 392 0
= 3515 3516
ind 58
* 6 0
= 3519 1
+ 384 0
= 1 3521
add0 392
law 3523
refl 3516
law 3525
subst 3522 3516 392 3524 3526
subst 3263 392 3516 3527 3268
mul0 170
law 3529
subst 3520 0 3516 3528 3530
mp 3517 3518 3531
* 153 6
= 3533 1
+ 55 6
* 153 5
+ 3536 153
= 3537 1
+ 57 6
+ 66 5
+ 3540 153
= 3541 1
+ 57 5
s 3543
+ 3540 17
s 3545
= 3546 1
+ 3291 1
s 3548
+ 3293 5
s 3550
= 3551 1
+ 3291 170
+ 3293 6
= 3554 2512
refl 3553
law 3556
subst 3555 3291 3252 3302 3557
= 1 3554
addS 3291 1
law 3560
subst 3559 3553 3549 3561 3557
subst 3552 3553 3511 3558 3562
= 3546 170
+ 3540 1
+ 3307 5
= 3565 3566
+ 814 5
+ 3568 1
+ 3426 5
= 3569 3570
all 3571
spec 29 56 380
spec 3572 1 3573
spec 3567 5 3574
refl 3544
law 3576
subst 3564 3543 3548 3575 3577
subst 3547 3549 3511 3563 3578
addS 57 5
law 3580
subst 3542 3544 3511 3579 3581
= 3537 2516
refl 3535
law 3584
subst 3583 55 57 380 3585
subst 3538 3539 3511 3582 3586
mulS 6 1
law 3588
subst 3534 3535 3511 3587 3589
intro 3590
gen 3591
mp 3514 3532 3592
gen 3593
mp 60 3509 3594
intro 3595
= 398 1
+ 392 1
+ 384 5
= 3599 1
= 3599 13
refl 3598
law 3602
subst 3601 392 0 421 3603
subst 3600 2 1 3231 3604
mulS 1 0
law 3606
subst 3597 3598 1 3605 3607
gen 3608
mp 54 3596 3609
intro 3610
* 0 170
= 3612 0
imp 49 3613
all 3614
* 0 0
= 3616 0
ind 49
mul0 0
law 3619
mp 3617 3618 3620
* 0 6
= 3622 1
+ 48 0
+ 3480 0
= 3625 1
add0 48
law 3627
subst 3626 48 0 380 3628
mulS 0 1
law 3630
subst 3623 3624 0 3629 3631
intro 3632
gen 3633
mp 3615 3621 3634
mp 50 3611 3635
intro 3636
= 110 25
= 109 17
imp 3638 3639
= 125 8
= 124 5
imp 3641 3642
all 3643
spec 40 17 380
spec 3644 5 3645
spec 3640 1 3646
= 143 1
= 1273 1
spec 14 5 2275
subst 3649 13 8 3650 380
subst 3648 42 8 3651 1311
mp 36 3647 3652
intro 3653
gen 3654
gen 3655
gen 3656
mp 47 3637 3657
intro 3658
+ 17 170
= 3660 2510
imp 3661 37
imp 38 3662
all 3663
= 760 2280
imp 3665 101
ind 38
subst 3221 2280 1 2285 380
subst 736 760 1 3668 2531
intro 3669
mp 3666 3667 3670
= 2618 9
inj 25 8
law 3673
+ 109 6
= 3675 1
subst 3676 2510 9 3461 380
= 1 3675
addS 17 1
law 3679
refl 3660
law 3681
subst 3678 3660 2618 3680 3682
subst 2621 3660 9 3677 3683
mp 3672 3674 3684
mp 36 380 3685
intro 3686
intro 3687
gen 3688
mp 3664 3671 3689
gen 3690
gen 3691
mp 41 3659 3692
intro 3693
+ 109 18
= 3695 1
+ 345 5
= 3697 1
+ 1880 1
+ 17 110
= 3699 3700
spec 2749 17 2750
spec 3701 1 3702
= 3697 13
spec 1309 5 1310
refl 19
law 3706
subst 3704 18 416 3705 3707
subst 3698 418 31 3703 3708
= 1 3697
+ 345 1
+ 109 25
= 3711 3712
= 1814 3135
all 3714
spec 23 17 380
spec 3715 5 3716
spec 3713 1 3717
subst 3710 19 20 3718 3707
subst 3696 19 31 3709 3719
gen 3720
gen 3721
gen 3722
mp 35 3694 3723
intro 3724
+ 17 13
+ 143 17
= 1 3727
spec 3715 1 3716
spec 2748 5 3729
refl 26
law 3731
subst 3728 26 3726 3730 3732
= 3695 110
refl 20
law 3735
subst 3734 8 13 404 3736
subst 3696 3726 26 3733 3737
subst 3698 20 26 3738 3718
gen 3739
gen 3740
gen 3741
mp 30 3725 3742
intro 3743
+ 18 170
+ 17 2510
= 3745 3746
imp 21 3747
all 3748
+ 8 0
+ 5 2280
= 3750 3751
ind 21
+ 18 0
= 3754 1
= 18 25
= 1 760
refl 2280
law 3758
subst 3757 2280 1 2285 3759
refl 8
law 3761
subst 3756 1 2280 3760 3762
add0 8
law 3764
subst 3755 8 3751 3763 3765
mp 3752 3753 3766
+ 345 6
= 3768 1
s 19
s 3697
= 3771 1
s 20
s 3695
= 3774 1
+ 17 9
+ 109 3411
= 3777 110
= 1 2524
subst 3779 2510 9 3461 2587
refl 3776
law 3781
subst 3778 9 2510 3780 3782
= 1 3777
addS 17 8
law 3785
subst 3784 3776 3773 3786 3782
subst 3775 3776 3746 3783 3787
= 3771 170
refl 3770
law 3790
subst 3789 19 20 380 3791
subst 3772 3773 3746 3788 3792
addS 18 1
law 3794
subst 3769 3770 3746 3793 3795
intro 3796
gen 3797
mp 3749 3767 3798
gen 3799
gen 3800
mp 24 3744 3801
intro 3802
+ 170 5
= 2510 3804
imp 14 3805
all 3806
= 2280 2
ind 14
= 1 1815
refl 2
law 3811
subst 3810 2 1 3231 3812
subst 3219 1 2 3813 2285
mp 3808 3809 3814
= 3411 1
s 13
+ 6 17
= 1 3818
spec 11 1 380
spec 10 5 3820
refl 3804
law 3822
subst 3819 3804 3817 3821 3823
= 3411 170
refl 9
law 3826
subst 3825 8 13 380 3827
subst 3816 3817 3804 3824 3828
subst 2525 9 3804 3829 3461
intro 3830
gen 3831
mp 3807 3815 3832
gen 3833
mp 16 3803 3834
intro 3835
+ 6 170
s 2510
= 3837 3838
imp 10 3839
all 3840
+ 170 0
= 3842 2281
ind 10
+ 6 0
= 3845 1
subst 2474 1 2280 3760 2499
add0 170
law 3848
subst 3846 170 2281 3847 3849
mp 3843 3844 3850
+ 153 6
= 3852 1
s 7
s 2526
= 3855 1
s 9
s 3411
= 3858 170
refl 3857
law 3860
subst 3859 9 2510 3780 3861
= 3855 170
refl 3854
law 3864
subst 3863 7 9 380 3865
subst 3856 3857 3838 3862 3866
addS 6 1
law 3868
subst 3853 3854 3838 3867 3869
intro 3870
gen 3871
mp 3841 3851 3872
gen 3873
mp 12 3836 3874
intro 3875
+ 0 170
= 3877 170
imp 3 3878
all 3879
+ 0 0
= 3881 0
ind 3
add0 0
law 3884
mp 3882 3883 3885
+ 0 6
= 3887 1
s 2
s 1815
= 3890 170
refl 3889
law 3892
subst 3891 2 1 380 3893
addS 0 1
law 3895
subst 3888 3889 170 3894 3896
intro 3897
gen 3898
mp 3880 3886 3899
mp 4 3876 3900"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = (n0 + n1)) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = (n0 + n1))) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))))))) :=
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
