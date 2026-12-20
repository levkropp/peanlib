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
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n2
+ 9 3
= 2 10
imp 11 5
all 12
imp 13 5
z
s 15
= 1 16
imp 14 17
imp 8 18
all 19
= 2 9
imp 21 5
all 22
imp 23 5
imp 24 17
imp 8 25
all 26
imp 20 27
imp 27 20
imp 29 5
imp 28 30
imp 31 5
all 32
all 33"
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
= 56 109
imp 198 86
all 199
imp 200 86
= 56 17
imp 202 86
all 203
imp 204 86
= 1 51
imp 205 206
imp 201 207
all 208
imp 201 206
imp 205 210
all 211
imp 209 212
all 213
all 214
= 8 0
imp 216 86
all 217
imp 218 86
imp 219 168
all 220
* 109 1
= 222 17
imp 223 86
all 224
imp 225 86
= 222 18
imp 227 86
all 228
imp 229 86
= 222 5
imp 231 86
all 232
imp 233 86
imp 230 234
imp 226 235
all 236
all 237
all 238
imp 230 226
imp 234 240
all 241
all 242
all 243
+ 17 132
+ 0 222
= 245 246
imp 247 86
all 248
imp 249 86
imp 250 86
all 251
imp 252 86
= 67 5
imp 254 86
all 255
imp 256 86
imp 253 257
all 258
all 259
v n5
* 261 5
+ 124 262
* 261 1
+ 109 264
= 263 265
imp 266 86
all 267
imp 268 86
imp 269 86
all 270
imp 271 86
+ 109 262
+ 17 264
= 273 274
imp 275 86
all 276
imp 277 86
imp 278 86
all 279
imp 280 86
= 263 274
imp 282 86
all 283
imp 284 86
imp 285 86
all 286
imp 287 86
imp 281 288
imp 272 289
all 290
all 291
all 292
all 293
* 124 5
+ 109 295
* 124 1
+ 17 297
= 296 298
imp 299 86
all 300
imp 301 86
imp 302 86
all 303
imp 304 86
+ 17 295
+ 109 297
= 306 307
imp 308 86
all 309
imp 310 86
imp 311 86
all 312
imp 313 86
imp 305 314
all 315
all 316
all 317
= 297 109
imp 319 86
all 320
imp 321 86
imp 305 281
imp 322 323
all 324
all 325
all 326
all 327
imp 257 253
all 329
all 330
= 56 124
imp 332 86
all 333
imp 334 86
imp 335 206
imp 201 336
all 337
imp 205 336
all 339
imp 338 340
imp 305 341
all 342
all 343
all 344
imp 335 210
all 346
imp 335 207
all 348
imp 347 349
imp 349 347
imp 351 86
imp 350 352
imp 353 86
imp 305 354
all 355
all 356
all 357
+ 17 109
+ 359 132
+ 17 222
= 360 361
imp 362 86
all 363
imp 364 86
imp 365 86
all 366
imp 367 86
+ 109 124
+ 369 295
= 370 298
imp 371 86
all 372
imp 373 86
imp 374 86
all 375
imp 376 86
= 56 369
imp 378 86
all 379
imp 380 86
imp 381 206
imp 335 382
all 383
imp 384 349
imp 349 384
imp 386 86
imp 385 387
imp 388 86
imp 377 389
= 56 261
imp 391 86
all 392
imp 393 86
imp 394 210
all 395
imp 394 207
all 397
imp 396 398
imp 398 396
imp 400 86
imp 399 401
imp 402 86
imp 281 403
all 404
hyp
spec 357 5 406
spec 405 13 407
spec 390 1 408
+ 5 17
* 17 0
+ 410 411
+ 5 67
= 412 413
imp 414 86
all 415
imp 416 86
spec 366 0 406
* 5 0
+ 13 419
* 5 51
+ 1 421
= 420 422
spec 415 51 406
= 412 1
* 17 51
+ 5 426
= 1 427
= 427 8
spec 53 5 406
refl 422
law 431
subst 429 421 5 430 432
subst 428 422 13 433 432
+ 13 0
add0 13
law 436
+ 410 1
= 412 438
mul0 5
law 440
refl 420
law 442
subst 439 419 0 441 443
subst 425 435 13 437 444
subst 425 13 422 434 445
mp 423 424 446
intro 447
mp 417 418 448
intro 449
mp 368 409 450
gen 451
gen 452
intro 453
spec 214 1 406
spec 213 17 455
imp 394 206
imp 335 457
all 458
imp 205 457
all 460
imp 459 461
imp 288 462
v n6
* 464 5
+ 109 465
* 464 1
+ 17 467
= 466 468
imp 469 86
all 470
imp 471 86
imp 472 86
all 473
imp 474 86
= 56 464
imp 476 86
all 477
imp 478 86
imp 479 206
imp 201 480
all 481
imp 205 480
all 483
imp 482 484
imp 475 485
all 486
spec 344 17 406
spec 487 5 488
spec 463 1 489
mp 305 490 406
imp 398 461
spec 214 17 406
spec 492 5 493
mp 347 494 406
mp 338 491 495
mp 340 456 496
intro 497
mp 350 406 498
imp 349 340
spec 214 5 406
spec 500 17 501
imp 201 457
all 503
imp 504 461
imp 281 505
spec 487 1 488
spec 506 5 507
+ 17 262
+ 124 264
= 509 510
imp 511 86
all 512
imp 513 86
imp 514 86
all 515
imp 516 86
imp 288 517
+ 17 465
+ 109 467
= 519 520
imp 521 86
all 522
imp 523 86
imp 524 86
all 525
imp 526 86
imp 475 527
all 528
spec 317 17 406
spec 529 5 530
spec 518 1 531
mp 305 532 406
mp 314 508 533
spec 492 1 493
mp 349 535 406
mp 340 534 536
mp 338 502 537
intro 538
mp 351 499 539
intro 540
intro 541
gen 542
gen 543
gen 544
mp 358 454 545
intro 546
spec 458 1 406
+ 124 66
+ 0 67
= 549 550
imp 551 86
all 552
imp 553 86
imp 554 86
all 555
imp 556 86
spec 259 1 406
spec 258 17 558
+ 109 66
= 560 550
imp 561 86
all 562
imp 563 86
imp 564 86
all 565
imp 566 86
+ 109 67
= 549 568
imp 569 86
all 570
imp 571 86
imp 572 86
all 573
imp 574 86
+ 261 132
+ 124 222
= 576 577
imp 578 86
all 579
imp 580 86
imp 581 86
all 582
imp 583 86
+ 124 132
= 585 361
imp 586 86
all 587
imp 588 86
imp 589 86
all 590
imp 591 86
= 576 361
imp 593 86
all 594
imp 595 86
imp 596 86
all 597
imp 598 86
imp 592 599
imp 584 600
+ 464 295
= 602 307
imp 603 86
all 604
imp 605 86
imp 606 86
all 607
imp 608 86
= 602 298
imp 610 86
all 611
imp 612 86
imp 613 86
all 614
imp 615 86
imp 305 616
imp 609 617
all 618
spec 293 1 406
spec 292 17 620
spec 619 5 621
spec 601 0 622
+ 124 67
= 560 624
imp 625 86
all 626
imp 627 86
imp 628 86
all 629
imp 630 86
= 245 577
imp 632 86
all 633
imp 634 86
imp 635 86
all 636
imp 637 86
imp 592 638
spec 317 1 406
spec 316 5 640
spec 639 17 641
= 273 510
imp 643 86
all 644
imp 645 86
imp 646 86
all 647
imp 648 86
= 67 261
imp 650 86
all 651
imp 652 86
+ 124 465
= 654 468
imp 655 86
all 656
imp 657 86
imp 658 86
all 659
imp 660 86
imp 661 592
imp 653 662
= 222 464
imp 664 86
all 665
imp 666 86
v n7
* 668 5
+ 109 669
* 668 1
+ 17 671
= 670 672
imp 673 86
all 674
imp 675 86
imp 676 86
all 677
imp 678 86
imp 679 305
imp 667 680
all 681
spec 327 1 406
spec 326 109 683
spec 682 5 684
spec 663 17 685
mp 335 686 406
+ 261 465
= 688 468
imp 689 86
all 690
imp 691 86
imp 692 86
all 693
imp 694 86
+ 261 467
= 519 696
imp 697 86
all 698
imp 699 86
imp 700 86
all 701
imp 702 86
imp 695 703
+ 17 669
+ 109 671
= 705 706
imp 707 86
all 708
imp 709 86
imp 710 86
all 711
imp 712 86
imp 679 713
all 714
spec 317 109 406
spec 715 17 716
spec 704 5 717
mp 272 718 406
mp 649 687 719
mp 631 642 720
mp 575 623 721
spec 330 1 406
spec 329 5 723
mp 205 724 406
mp 567 722 725
mp 557 559 726
mp 201 548 727
mp 335 728 406
intro 729
intro 730
gen 731
intro 732
intro 733
gen 734
gen 735
gen 736
mp 345 547 737
intro 738
+ 0 297
= 296 740
imp 741 86
all 742
imp 743 86
imp 744 86
all 745
imp 746 86
* 109 0
+ 17 748
= 749 246
imp 750 86
all 751
imp 752 86
spec 745 0 406
+ 5 411
= 755 550
spec 751 1 406
= 749 1
= 17 1
= 132 1
* 1 17
+ 0 132
= 1 762
= 762 1
+ 0 761
spec 3 761 406
= 762 2
* 1 109
= 222 768
spec 63 17 406
spec 769 1 770
refl 550
law 772
subst 767 67 761 771 773
subst 764 765 761 766 774
subst 763 550 761 775 773
subst 760 761 550 776 771
= 1 132
refl 67
law 779
subst 778 67 5 406 780
subst 759 67 550 777 781
+ 5 0
add0 5
law 784
= 749 25
mul0 17
law 787
refl 755
law 789
subst 786 411 0 788 790
subst 758 783 5 785 791
subst 758 5 550 782 792
mp 756 757 793
intro 794
mp 753 754 795
intro 796
mp 747 406 797
intro 798
gen 799
mp 256 406 800
intro 801
dne 802
intro 803
gen 804
gen 805
mp 331 739 806
intro 807
= 654 520
imp 809 86
all 810
imp 811 86
imp 812 86
all 813
imp 814 86
+ 261 669
+ 124 671
= 816 817
imp 818 86
all 819
imp 820 86
imp 821 86
all 822
imp 823 86
v n8
* 825 5
+ 464 826
* 825 1
+ 261 828
= 827 829
imp 830 86
all 831
imp 832 86
imp 833 86
all 834
imp 835 86
* 109 17
* 668 837
+ 261 838
= 839 817
imp 840 86
all 841
imp 842 86
spec 834 66 406
* 464 66
+ 124 845
* 464 67
+ 109 847
= 846 848
spec 841 67 406
= 839 1
* 464 17
* 852 5
+ 124 853
* 668 109
* 855 17
+ 261 856
= 857 1
+ 261 852
= 859 1
= 654 1
* 852 1
+ 109 862
* 855 5
+ 124 864
= 865 1
* 17 464
* 1 867
+ 868 109
* 668 132
+ 124 870
= 1 871
= 871 1
+ 109 868
+ 1 124
= 125 875
spec 15 109 406
spec 876 868 877
= 871 125
= 870 1
* 464 761
* 5 109
* 668 882
= 883 1
* 1 852
* 5 855
= 886 56
* 1 668
= 671 888
spec 63 464 406
spec 889 17 890
refl 885
law 892
subst 887 852 867 891 893
* 1 464
* 895 17
* 5 668
* 897 1
* 5 671
= 898 899
spec 83 1 406
spec 82 464 901
spec 900 17 902
* 467 17
* 669 109
= 905 768
spec 889 1 890
refl 904
law 908
subst 906 467 895 907 909
= 1 905
* 669 1
* 668 56
= 912 913
* 826 1
* 825 56
= 915 916
all 917
spec 83 464 406
spec 918 1 919
spec 914 17 920
subst 911 904 881 921 909
subst 884 904 896 910 922
subst 884 896 885 903 923
subst 884 885 868 894 924
= 870 671
refl 847
law 927
subst 926 67 761 771 928
subst 880 881 868 925 929
refl 848
law 931
subst 879 847 868 930 932
subst 873 874 869 878 933
subst 872 848 869 934 932
= 865 125
= 864 1
* 867 1
* 109 668
* 939 5
= 940 1
* 17 895
* 109 897
= 943 1
* 761 464
* 882 1
* 5 222
= 946 947
spec 82 17 901
spec 948 464 949
* 67 464
* 132 668
= 952 888
refl 951
law 954
subst 953 67 761 771 955
= 1 952
* 132 1
* 109 56
= 958 959
* 295 1
* 124 56
= 961 962
all 963
spec 83 17 406
spec 964 1 965
spec 960 464 966
subst 957 951 942 967 955
subst 944 951 945 956 968
subst 944 945 868 950 969
* 17 467
* 109 669
= 972 222
refl 971
law 974
subst 973 467 895 907 975
* 939 1
* 109 671
= 977 978
spec 964 464 965
spec 979 1 980
subst 941 971 942 976 981
subst 941 942 868 970 982
= 864 61
refl 862
law 985
subst 984 852 867 891 986
subst 937 938 868 983 987
refl 863
law 989
subst 936 862 868 988 990
subst 866 874 869 878 991
subst 866 869 848 935 992
+ 124 61
= 654 994
= 1 855
refl 852
law 997
subst 996 852 261 406 998
refl 265
law 1000
subst 995 261 852 999 1001
subst 861 863 848 993 1002
subst 860 265 848 1003 406
+ 261 761
= 857 1005
refl 854
law 1007
subst 1006 852 261 406 1008
subst 858 263 848 1004 1009
* 5 867
+ 1011 124
= 1 857
+ 124 1011
+ 261 1
+ 1 261
= 1015 1016
spec 15 124 406
spec 1017 1011 1018
= 857 1015
= 856 1
* 867 5
* 939 17
= 1023 1
* 5 464
* 17 1025
* 17 668
* 109 1027
= 1028 1
* 5 17
* 1030 464
* 17 109
* 1032 1
* 17 222
= 1033 1034
all 960
spec 83 5 406
spec 1036 17 1037
spec 1035 464 1038
* 66 464
* 837 668
= 1041 888
spec 769 5 770
refl 1040
law 1044
subst 1042 66 1030 1043 1045
= 1 1041
* 837 1
* 109 67
= 1048 1049
spec 964 5 965
spec 1050 464 1051
subst 1047 1040 1026 1052 1045
subst 1029 1040 1031 1046 1053
subst 1029 1031 1011 1039 1054
* 17 465
* 668 17
* 109 1057
= 1058 222
spec 889 5 890
refl 1056
law 1061
subst 1059 465 1025 1060 1062
spec 979 5 980
subst 1024 1056 1026 1063 1064
subst 1024 1026 1011 1055 1065
= 856 761
refl 853
law 1068
subst 1067 852 867 891 1069
subst 1021 1022 1011 1066 1070
subst 1020 853 1011 1071 1008
subst 858 1014 1012 1019 1072
subst 1013 854 1012 1073 1008
= 839 1015
= 838 1
* 464 1030
* 668 1032
= 1078 1
* 5 852
* 17 855
= 1081 67
refl 1080
law 1083
subst 1082 852 867 891 1084
* 1025 17
* 1027 1
* 17 671
= 1087 1088
spec 1036 464 1037
spec 1089 17 1090
* 465 17
* 1057 109
= 1093 768
refl 1092
law 1095
subst 1094 465 1025 1060 1096
= 1 1093
* 1057 1
* 668 67
= 1099 1100
spec 918 5 919
spec 1101 17 1102
subst 1098 1092 1077 1103 1096
subst 1079 1092 1086 1097 1104
subst 1079 1086 1080 1091 1105
subst 1079 1080 1011 1085 1106
= 838 671
refl 845
law 1109
subst 1108 66 1030 1043 1110
subst 1076 1077 1011 1107 1111
refl 846
law 1113
subst 1075 845 1011 1112 1114
subst 851 1014 1012 1019 1115
subst 851 1012 854 1074 1116
subst 851 854 848 1010 1117
mp 849 850 1118
intro 1119
mp 843 844 1120
intro 1121
mp 836 406 1122
intro 1123
gen 1124
mp 268 406 1125
intro 1126
dne 1127
mp 824 406 1128
intro 1129
gen 1130
mp 271 406 1131
intro 1132
dne 1133
mp 815 406 1134
intro 1135
gen 1136
mp 321 406 1137
intro 1138
dne 1139
intro 1140
intro 1141
gen 1142
gen 1143
gen 1144
gen 1145
mp 328 808 1146
intro 1147
= 654 696
imp 1149 86
all 1150
imp 1151 86
imp 1152 86
all 1153
imp 1154 86
spec 1153 1 406
= 298 296
spec 644 5 406
* 261 17
+ 124 1159
= 1 1160
refl 296
law 1162
subst 1161 296 298 406 1163
mp 1157 1158 1164
intro 1165
mp 646 1156 1166
intro 1167
mp 1155 406 1168
intro 1169
gen 1170
mp 301 406 1171
intro 1172
dne 1173
mp 649 406 1174
intro 1175
gen 1176
mp 304 406 1177
intro 1178
dne 1179
intro 1180
gen 1181
gen 1182
gen 1183
mp 318 1148 1184
intro 1185
= 688 520
imp 1187 86
all 1188
imp 1189 86
imp 1190 86
all 1191
imp 1192 86
+ 464 669
= 1194 817
imp 1195 86
all 1196
imp 1197 86
imp 1198 86
all 1199
imp 1200 86
+ 668 826
= 1202 829
imp 1203 86
all 1204
imp 1205 86
imp 1206 86
all 1207
imp 1208 86
v n9
* 1210 5
+ 825 1211
* 1210 1
+ 464 1213
= 1212 1214
imp 1215 86
all 1216
imp 1217 86
imp 1218 86
all 1219
imp 1220 86
+ 124 17
* 825 1222
+ 668 1223
= 1224 829
imp 1225 86
all 1226
imp 1227 86
spec 1219 143 406
* 668 143
+ 464 1230
* 668 25
+ 124 1232
= 1231 1233
spec 1226 25 406
= 1224 1
+ 464 855
+ 1237 669
* 825 124
+ 668 1239
* 825 17
+ 1240 1241
= 1242 1
+ 261 1057
+ 1244 669
* 825 109
+ 464 1246
+ 1247 1241
= 1248 1
+ 816 1057
+ 464 1241
+ 1251 1246
= 1252 1
+ 817 1057
+ 261 826
+ 1255 1246
= 1256 1
+ 1027 124
+ 888 1258
* 825 143
+ 261 1260
= 1 1261
= 1261 1
+ 888 1027
+ 124 1264
* 5 825
* 109 825
+ 1266 1267
+ 261 1268
= 1269 1
+ 124 1027
+ 888 1271
+ 261 1267
+ 1266 1273
+ 1266 1
= 1274 1275
spec 1017 1027 1018
refl 1272
law 1278
subst 1276 1271 1258 1277 1279
+ 261 1275
+ 1266 1015
= 1281 1282
+ 464 8
+ 464 1
+ 5 1285
= 1284 1286
all 1287
spec 34 124 406
spec 1288 888 1289
spec 1283 1027 1290
subst 1270 1272 1259 1280 1291
= 1261 1015
= 1260 1
* 668 42
+ 5 109
* 825 1296
= 1297 1
+ 671 1057
+ 826 1246
= 1300 1
+ 888 1057
+ 1266 1246
= 1303 1275
* 1 825
= 828 1305
spec 63 668 406
spec 1306 17 1307
refl 1302
law 1309
subst 1304 1057 1027 1308 1310
+ 1 1246
= 1300 1312
spec 1306 1 1307
refl 1299
law 1315
subst 1313 671 888 1314 1316
subst 1301 1302 1264 1311 1317
* 825 8
+ 826 828
= 1319 1320
* 1210 8
+ 1211 1213
= 1322 1323
all 1324
spec 71 668 406
spec 1325 1 1326
spec 1321 17 1327
subst 1298 1299 1264 1318 1328
= 1260 828
+ 1 109
= 110 1331
spec 15 17 406
spec 1332 1 1333
refl 1232
law 1335
subst 1330 25 42 1334 1336
subst 1294 1295 1264 1329 1337
refl 1233
law 1339
subst 1293 1232 1264 1338 1340
subst 1263 1265 1259 1292 1341
subst 1262 1233 1259 1342 1340
+ 888 124
+ 1344 1027
+ 1266 261
+ 1346 1267
= 1347 1
+ 1346 1
= 1349 1282
* 17 1210
+ 1351 5
+ 1352 1
+ 1351 8
= 1353 1354
all 1355
spec 23 888 406
spec 1356 124 1357
spec 1350 1027 1358
subst 1348 1272 1259 1280 1359
+ 1344 1057
+ 1346 1246
= 1362 1349
refl 1361
law 1364
subst 1363 1057 1027 1308 1365
= 1256 1312
= 1255 1
+ 124 888
spec 1017 888 1018
= 1255 1015
refl 817
law 1372
subst 1371 671 888 1314 1373
subst 1368 1369 1344 1370 1374
refl 1254
law 1376
subst 1367 817 1344 1375 1377
subst 1257 1361 1345 1366 1378
subst 1257 1345 1259 1360 1379
subst 1257 1259 1233 1343 1380
= 1252 1312
refl 1250
law 1383
subst 1382 816 817 406 1384
subst 1253 1254 1233 1381 1385
+ 1027 261
+ 897 1387
= 1 1252
+ 897 261
+ 1390 1027
* 17 825
+ 1392 464
+ 1393 1267
= 1394 1
+ 261 1027
+ 897 1396
+ 464 1267
+ 1392 1398
+ 1392 1
= 1399 1400
+ 1 464
= 1285 1402
spec 15 261 406
spec 1403 1027 1404
refl 1397
law 1406
subst 1401 1396 1387 1405 1407
+ 1393 1
+ 1392 1285
= 1409 1410
* 109 1210
+ 1412 5
+ 1413 1
+ 1412 8
= 1414 1415
all 1416
spec 23 897 406
spec 1417 261 1418
spec 1411 1027 1419
subst 1395 1397 1388 1408 1420
+ 1390 1057
+ 1393 1246
= 1423 1409
refl 1422
law 1425
subst 1424 1057 1027 1308 1426
= 1251 1
+ 261 897
spec 1403 897 1404
= 1251 1285
spec 1306 5 1307
refl 816
law 1433
subst 1431 669 897 1432 1434
subst 1428 1429 1390 1430 1435
subst 1382 816 1390 1436 1384
subst 1253 1422 1391 1427 1437
subst 1253 1391 1388 1421 1438
subst 1389 1250 1388 1439 1384
+ 1387 897
+ 1267 464
+ 1442 1392
= 1443 1
+ 1027 1390
+ 1267 1400
+ 1267 1
+ 1392 1447
= 1446 1448
* 124 1210
+ 1450 8
+ 1450 1
+ 5 1452
= 1451 1453
all 1454
spec 34 1027 406
spec 1455 897 1456
spec 1449 261 1457
+ 1027 1429
+ 464 1392
+ 1267 1460
= 1461 1447
refl 1459
law 1463
subst 1462 1429 1390 1430 1464
+ 1442 1
+ 1267 1285
= 1466 1467
+ 1450 5
+ 1469 1
= 1470 1451
all 1471
spec 23 1027 406
spec 1472 261 1473
spec 1468 897 1474
subst 1444 1459 1445 1465 1475
subst 1444 1445 1388 1458 1476
+ 1387 669
+ 1442 1241
= 1479 1466
refl 1478
law 1481
subst 1480 669 897 1432 1482
+ 1 1241
= 1248 1484
= 1247 1
= 1247 1285
refl 1244
law 1488
subst 1487 1057 1027 1308 1489
subst 1486 1396 1387 1405 1490
refl 1245
law 1492
subst 1485 1244 1387 1491 1493
subst 1249 1478 1441 1483 1494
subst 1249 1441 1388 1477 1495
subst 1249 1388 1250 1440 1496
subst 1249 1250 1233 1386 1497
= 1242 1484
refl 1238
law 1500
subst 1499 1237 1244 406 1501
subst 1243 1245 1233 1498 1502
+ 939 464
+ 897 1504
= 1 1242
+ 1504 897
* 124 825
+ 1508 668
+ 1509 1392
= 1510 1
+ 897 464
+ 939 1512
+ 1508 1400
+ 1508 1
+ 1392 1515
= 1514 1516
* 261 1210
+ 1518 8
+ 1518 1
+ 5 1520
= 1519 1521
all 1522
spec 34 939 406
spec 1523 897 1524
spec 1517 464 1525
+ 464 897
+ 939 1527
+ 668 1392
+ 1508 1529
= 1530 1515
+ 668 1
+ 1 668
= 1532 1533
spec 15 464 406
spec 1534 897 1535
refl 1528
law 1537
subst 1531 1527 1512 1536 1538
+ 1509 1
+ 1508 1532
= 1540 1541
+ 1518 5
+ 1543 1
= 1544 1519
all 1545
spec 23 939 406
spec 1546 464 1547
spec 1542 897 1548
subst 1511 1528 1513 1539 1549
subst 1511 1513 1505 1526 1550
+ 1504 669
+ 1509 1241
= 1553 1540
refl 1552
law 1555
subst 1554 669 897 1432 1556
= 1240 1
+ 464 939
spec 1534 939 1535
= 1240 1532
spec 1306 109 1307
refl 1237
law 1563
subst 1561 855 939 1562 1564
subst 1558 1559 1504 1560 1565
subst 1499 1237 1504 1566 1501
subst 1243 1552 1507 1557 1567
subst 1243 1507 1505 1551 1568
subst 1506 1238 1505 1569 1501
+ 897 939
+ 464 1571
+ 1392 1508
+ 668 1573
= 1574 1
+ 897 1559
+ 668 1508
+ 1392 1577
= 1578 1400
refl 1576
law 1580
subst 1579 1559 1504 1560 1581
+ 668 1400
+ 1392 1532
= 1583 1584
+ 825 8
+ 825 1
+ 5 1587
= 1586 1588
all 1589
spec 34 464 406
spec 1590 897 1591
spec 1585 939 1592
subst 1575 1576 1505 1582 1593
= 1224 1532
= 1223 1
* 668 1296
+ 17 124
* 825 1598
= 1599 1
+ 669 855
+ 1241 1239
= 1602 1
+ 897 855
+ 1392 1239
= 1605 1400
refl 1604
law 1607
subst 1606 855 939 1562 1608
+ 1 1239
= 1602 1610
refl 1601
law 1612
subst 1611 669 897 1432 1613
subst 1603 1604 1571 1609 1614
* 825 25
+ 1241 828
= 1616 1617
spec 1325 5 1326
spec 1618 109 1619
subst 1600 1601 1571 1615 1620
= 1223 828
spec 876 5 877
refl 1230
law 1624
subst 1622 143 1296 1623 1625
subst 1596 1597 1571 1621 1626
refl 1231
law 1628
subst 1595 1230 1571 1627 1629
subst 1236 1572 1505 1594 1630
subst 1236 1505 1238 1570 1631
subst 1236 1238 1233 1503 1632
mp 1234 1235 1633
intro 1634
mp 1228 1229 1635
intro 1636
mp 1221 406 1637
intro 1638
gen 1639
mp 820 406 1640
intro 1641
dne 1642
mp 1209 406 1643
intro 1644
gen 1645
mp 823 406 1646
intro 1647
dne 1648
mp 1201 406 1649
intro 1650
gen 1651
mp 268 406 1652
intro 1653
dne 1654
mp 1193 406 1655
intro 1656
gen 1657
mp 271 406 1658
intro 1659
dne 1660
intro 1661
intro 1662
gen 1663
gen 1664
gen 1665
gen 1666
mp 294 1186 1667
intro 1668
+ 109 130
= 297 1670
imp 1671 86
all 1672
imp 1673 86
= 297 130
imp 1675 86
all 1676
imp 1677 86
= 264 5
imp 1679 86
all 1680
imp 1681 86
+ 124 5
= 264 1683
imp 1684 86
all 1685
imp 1686 86
= 264 124
imp 1688 86
all 1689
imp 1690 86
imp 1687 1691
imp 1682 1692
= 467 5
imp 1694 86
all 1695
imp 1696 86
= 467 18
imp 1698 86
all 1699
imp 1700 86
= 467 17
imp 1702 86
all 1703
imp 1704 86
imp 1701 1705
imp 1697 1706
all 1707
spec 243 109 406
spec 1708 17 1709
spec 1693 132 1710
= 132 132
spec 1676 5 406
refl 132
law 1714
mp 1712 1713 1715
intro 1716
mp 1678 1711 1717
= 222 245
spec 1672 1 406
= 295 1
= 1 1670
refl 245
law 1723
subst 1722 245 246 406 1724
+ 0 295
= 1 1726
= 1726 1
+ 0 768
spec 3 768 406
= 1726 2
* 1 124
= 297 1732
spec 63 109 406
spec 1733 1 1734
refl 246
law 1736
subst 1731 222 768 1735 1737
subst 1728 1729 768 1730 1738
subst 1727 246 768 1739 1737
subst 1721 768 246 1740 1735
subst 1721 246 245 1725 1741
mp 1719 1720 1742
intro 1743
mp 1674 1718 1744
mp 322 406 1745
intro 1746
gen 1747
mp 249 406 1748
intro 1749
dne 1750
mp 226 406 1751
intro 1752
gen 1753
mp 252 406 1754
intro 1755
dne 1756
intro 1757
gen 1758
gen 1759
mp 260 1669 1760
intro 1761
= 222 410
imp 1763 86
all 1764
imp 1765 86
= 297 17
imp 1767 86
all 1768
imp 1769 86
= 297 18
imp 1771 86
all 1772
imp 1773 86
= 297 5
imp 1775 86
all 1776
imp 1777 86
imp 1774 1778
imp 1770 1779
= 264 17
imp 1781 86
all 1782
imp 1783 86
= 264 18
imp 1785 86
all 1786
imp 1787 86
imp 1788 1682
imp 1784 1789
all 1790
spec 238 17 406
spec 1791 1 1792
spec 1780 5 1793
mp 234 1794 406
= 25 42
spec 15 5 406
spec 1796 1 1797
subst 1778 8 13 1798 406
mp 1766 1795 1799
intro 1800
intro 1801
gen 1802
gen 1803
gen 1804
mp 244 1762 1805
intro 1806
+ 109 17
= 297 1808
imp 1809 86
all 1810
= 264 109
imp 1812 86
all 1813
imp 1814 86
+ 124 109
+ 1816 1
= 1817 124
imp 1818 86
all 1819
imp 1820 86
= 17 0
= 1 109
refl 17
law 1824
subst 1823 17 0 406 1825
spec 89 124 406
subst 1697 0 17 1826 1827
intro 1828
= 110 0
imp 1830 86
all 1831
imp 1832 86
spec 220 17 406
+ 369 1
+ 0 124
= 1835 1836
imp 1837 86
all 1838
imp 1839 86
+ 1683 1
+ 0 5
= 1841 1842
imp 1843 86
all 1844
imp 1845 86
= 125 0
imp 1847 86
all 1848
imp 1849 86
imp 1846 1850
+ 261 5
+ 1852 1
= 1853 18
imp 1854 86
all 1855
imp 1856 86
= 1015 17
imp 1858 86
all 1859
imp 1860 86
imp 1857 1861
all 1862
spec 151 17 406
spec 1863 0 1864
spec 1851 109 1865
= 1817 1836
imp 1867 86
all 1868
imp 1869 86
= 1835 1816
imp 1871 86
all 1872
imp 1873 86
+ 124 261
+ 1875 1
+ 261 124
= 1876 1877
imp 1878 86
all 1879
imp 1880 86
+ 1877 1
= 1882 5
imp 1883 86
all 1884
imp 1885 86
= 1876 5
imp 1887 86
all 1888
imp 1889 86
imp 1886 1890
imp 1881 1891
+ 0 109
+ 261 464
+ 1894 1
= 1895 17
imp 1896 86
all 1897
imp 1898 86
= 1895 5
imp 1900 86
all 1901
imp 1902 86
imp 105 1903
imp 1899 1904
all 1905
spec 122 359 406
spec 1906 1808 1907
spec 1892 1893 1908
= 359 1808
= 369 1
imp 1911 1890
spec 107 359 406
spec 1912 1808 1913
= 1 1816
spec 876 17 877
refl 1808
law 1917
subst 1915 1808 359 1916 1918
mp 1910 1914 1919
mp 1874 1909 1920
= 125 1836
imp 1922 86
all 1923
imp 1924 86
= 1882 261
imp 1926 86
all 1927
imp 1928 86
= 1015 5
imp 1930 86
all 1931
imp 1932 86
imp 1933 1886
imp 1929 1934
+ 464 261
+ 1936 1
= 1937 17
imp 1938 86
all 1939
imp 1940 86
= 1937 5
imp 1942 86
all 1943
imp 1944 86
imp 105 1945
imp 1941 1946
all 1947
spec 122 1808 406
spec 1948 109 1949
spec 1935 1893 1950
mp 1821 1951 406
= 109 1893
= 124 1
imp 1954 1933
spec 107 109 406
spec 1955 1893 1956
= 1 1836
spec 3 109 406
refl 1893
law 1960
subst 1958 1893 109 1959 1961
mp 1953 1957 1962
mp 1925 1952 1963
mp 1870 1921 1964
mp 1840 1866 1965
mp 1833 1834 1966
mp 1822 1829 1967
intro 1968
+ 262 1
= 1970 124
imp 1971 86
all 1972
imp 1973 86
= 1817 262
imp 1975 86
all 1976
imp 1977 86
= 1882 852
imp 1979 86
all 1980
imp 1981 86
+ 852 1
= 1983 5
imp 1984 86
all 1985
imp 1986 86
imp 1987 1886
imp 1982 1988
spec 1948 297 1949
spec 1989 109 1990
= 1808 297
= 1816 1
imp 1993 1886
spec 107 1808 406
spec 1994 297 1995
= 1 262
refl 297
law 1998
subst 1997 297 1808 406 1999
mp 1992 1996 2000
mp 1978 1991 2001
+ 1159 1
= 2003 124
imp 2004 86
all 2005
imp 2006 86
= 1970 1159
imp 2008 86
all 2009
imp 2010 86
* 464 109
= 1983 2012
imp 2013 86
all 2014
imp 2015 86
+ 2012 1
= 2017 5
imp 2018 86
all 2019
imp 2020 86
imp 2021 1987
imp 2016 2022
+ 855 1
= 2024 17
imp 2025 86
all 2026
imp 2027 86
= 2024 5
imp 2029 86
all 2030
imp 2031 86
imp 105 2032
imp 2028 2033
all 2034
spec 122 297 406
spec 2035 295 2036
spec 2023 109 2037
= 1015 261
imp 2039 86
all 2040
imp 2041 86
= 1285 464
imp 2043 86
all 2044
imp 2045 86
= 1983 465
imp 2047 86
all 2048
imp 2049 86
imp 105 2050
imp 2046 2051
= 1532 668
imp 2053 86
all 2054
imp 2055 86
+ 1057 1
= 2057 669
imp 2058 86
all 2059
imp 2060 86
imp 105 2061
imp 2056 2062
all 2063
= 1587 109
imp 2065 86
all 2066
imp 2067 86
+ 1241 1
= 2069 132
imp 2070 86
all 2071
imp 2072 86
imp 105 2073
imp 2068 2074
all 2075
all 2076
spec 141 124 406
spec 2077 124 2078
spec 2064 1 2079
spec 2052 5 2080
spec 94 124 406
mp 2042 2081 2082
imp 118 86
= 8 109
imp 2085 86
all 2086
imp 2087 86
imp 2084 2088
spec 183 5 406
spec 2089 1 2090
mp 177 2091 406
mp 181 2083 2092
mp 2011 2038 2093
= 295 109
= 1159 1
imp 2096 2021
spec 107 295 406
spec 2097 109 2098
mp 2095 2099 406
mp 2007 2094 2100
mp 1974 2002 2101
mp 1821 1969 2102
mp 1815 406 2103
intro 2104
= 467 124
imp 2106 86
all 2107
imp 2108 86
spec 2107 1 406
= 510 1816
+ 1 465
= 2112 875
= 465 124
imp 2113 2114
+ 1 1057
= 2116 13
= 1057 5
imp 2117 2118
all 2119
spec 46 264 406
spec 2120 109 2121
spec 2115 124 2122
= 688 1
+ 1159 264
+ 2012 465
= 2126 1
* 261 25
* 464 143
= 2129 1
= 2129 467
refl 2128
law 2132
subst 2131 25 5 406 2133
subst 2130 262 1816 406 2134
= 1 2129
* 464 110
+ 2012 467
= 2137 2138
* 668 8
+ 669 671
= 2140 2141
all 2142
spec 71 261 406
spec 2143 17 2144
spec 2139 1 2145
subst 2136 2128 2125 2146 2133
subst 2127 2128 1816 2135 2147
= 688 2112
= 1 2012
refl 1159
law 2151
subst 2150 1159 124 406 2152
refl 510
law 2154
subst 2149 124 1159 2153 2155
subst 2124 2125 1816 2148 2156
mp 2111 2123 2157
mp 1812 2110 2158
intro 2159
mp 2109 406 2160
intro 2161
gen 2162
mp 104 406 2163
intro 2164
dne 2165
mp 1815 406 2166
intro 2167
mp 177 2105 2168
intro 2169
dne 2170
mp 1815 406 2171
intro 2172
gen 2173
mp 1811 406 2174
intro 2175
dne 2176
mp 1770 406 2177
intro 2178
gen 2179
mp 225 406 2180
intro 2181
dne 2182
intro 2183
intro 2184
gen 2185
gen 2186
gen 2187
mp 239 1807 2188
intro 2189
spec 196 1 406
spec 195 0 2191
mp 219 2192 406
spec 99 1 406
mp 99 2193 2194
intro 2195
gen 2196
mp 221 2190 2197
intro 2198
spec 346 1 406
mp 201 2200 406
mp 205 2201 406
intro 2202
intro 2203
gen 2204
intro 2205
gen 2206
gen 2207
mp 215 2199 2208
intro 2209
= 154 17
imp 2211 86
all 2212
imp 2213 86
spec 166 5 406
s 109
+ 2216 1
= 2217 17
imp 2218 86
all 2219
imp 2220 86
= 2217 5
imp 2222 86
all 2223
imp 2224 86
imp 105 2225
imp 2221 2226
s 124
+ 2228 1
= 2229 17
imp 2230 86
all 2231
imp 2232 86
= 2229 5
imp 2234 86
all 2235
imp 2236 86
imp 105 2237
imp 2233 2238
all 2239
spec 122 6 406
spec 2240 1 2241
spec 2227 5 2242
imp 759 86
imp 2244 2225
imp 118 2245
spec 192 5 406
spec 2246 1 2247
mp 105 2248 406
mp 185 2249 406
mp 189 2243 2250
mp 181 2251 406
mp 2214 2215 2252
intro 2253
dne 2254
intro 2255
intro 2256
gen 2257
gen 2258
mp 197 2210 2259
intro 2260
spec 175 1 406
mp 169 2262 406
= 2229 109
imp 2264 86
all 2265
imp 2266 86
spec 2265 1 406
+ 2228 5
= 2269 1
= 1 1222
refl 143
law 2272
subst 2271 143 17 406 2273
subst 1823 17 143 2274 1825
= 2269 125
= 1 17
refl 5
law 2278
subst 2277 5 170 406 2279
+ 51 1331
+ 109 170
+ 124 6
= 1 2283
= 2283 1
+ 51 1
+ 109 2286
+ 51 5
+ 124 2288
= 2289 1
+ 51 110
+ 51 1683
= 2292 2286
spec 876 1 877
refl 2291
law 2295
subst 2293 110 1331 2294 2296
+ 124 2286
+ 51 125
= 2298 2299
+ 261 8
+ 5 1015
= 2301 2302
all 2303
spec 34 109 406
spec 2304 51 2305
spec 2300 1 2306
subst 2290 2291 2281 2297 2307
= 2283 125
= 6 1
+ 1 51
spec 15 1 406
spec 14 51 2312
+ 5 51
= 1 2314
= 2314 1
+ 1 0
s 2317
s 783
= 2319 170
add0 1
law 2321
refl 2318
law 2323
subst 2320 2317 1 2322 2324
addS 1 0
law 2326
subst 2316 2318 170 2325 2327
refl 2311
law 2329
subst 2315 2311 170 2328 2330
subst 2310 2311 2286 2313 2331
refl 2282
law 2333
subst 2309 170 2286 2332 2334
subst 2285 2287 2281 2308 2335
subst 2284 2282 2281 2336 2334
+ 51 109
+ 2338 1
+ 51 124
+ 2340 5
= 2341 1
+ 2340 1
= 2343 2299
+ 2288 1
+ 51 8
= 2345 2346
all 2347
spec 23 51 406
spec 2348 109 2349
spec 2344 1 2350
subst 2342 2291 2281 2297 2351
= 2269 13
= 2228 1
+ 109 51
spec 876 51 877
+ 124 51
= 1 2357
= 2357 1
+ 109 0
s 2360
+ 124 0
s 2362
= 2363 170
add0 109
law 2365
refl 2361
law 2367
subst 2364 2360 109 2366 2368
addS 109 0
law 2370
subst 2359 2361 2216 2369 2371
refl 2355
law 2373
subst 2358 2355 2216 2372 2374
subst 2354 2355 2338 2356 2375
refl 2217
law 2377
subst 2353 2216 2338 2376 2378
subst 2270 2339 2281 2352 2379
subst 2270 2281 2282 2337 2380
subst 2276 170 5 2280 2381
subst 2270 143 17 2275 2382
mp 2218 2268 2383
intro 2384
mp 2267 406 2385
intro 2386
gen 2387
mp 173 2263 2388
intro 2389
dne 2390
mp 2221 406 2391
intro 2392
= 109 1
= 109 110
= 1 5
refl 1
law 2397
subst 2396 1 0 406 2398
= 1 2360
+ 17 0
add0 17
law 2402
refl 2401
law 2404
subst 2400 2401 17 2403 2405
subst 2395 0 1 2399 2406
subst 2394 25 5 406 2407
mp 37 406 2408
intro 2409
dne 2410
mp 2221 406 2411
intro 2412
mp 169 2393 2413
intro 2414
dne 2415
mp 2221 406 2416
intro 2417
gen 2418
mp 104 406 2419
intro 2420
dne 2421
intro 2422
intro 2423
gen 2424
gen 2425
mp 193 2261 2426
intro 2427
imp 189 86
= 8 153
imp 2430 86
all 2431
imp 2432 86
imp 2429 2433
all 2434
imp 183 2435
all 2436
imp 99 86
imp 2438 219
all 2439
ind 183
mp 99 406 2194
intro 2442
dne 2443
intro 2444
gen 2445
mp 2440 2441 2446
= 25 2216
imp 2448 86
all 2449
imp 2450 86
= 8 2228
imp 2452 86
all 2453
imp 2454 86
spec 160 1 406
spec 159 17 2456
= 125 5
imp 2458 86
all 2459
imp 2460 86
imp 2461 86
= 8 124
imp 2463 86
all 2464
imp 2465 86
imp 2462 2466
spec 2467 1 406
= 2229 6
imp 2469 86
all 2470
imp 2471 86
imp 2461 2472
spec 160 17 406
spec 2473 1 2474
mp 118 2475 406
subst 2237 170 5 2280 2476
mp 2221 406 2477
intro 2478
mp 2084 2468 2479
mp 2088 2457 2480
subst 2455 170 5 2280 2481
mp 2451 406 2482
intro 2483
gen 2484
mp 173 2263 2485
intro 2486
dne 2487
mp 2433 406 2488
intro 2489
= 8 2216
imp 2491 86
all 2492
imp 2493 86
spec 99 6 406
subst 2494 0 1 2399 2495
mp 2433 406 2496
intro 2497
mp 169 2490 2498
intro 2499
dne 2500
intro 2501
gen 2502
intro 2503
gen 2504
mp 2437 2447 2505
mp 184 2428 2506
intro 2507
= 170 0
imp 2509 86
= 6 170
imp 2511 86
all 2512
imp 2513 86
imp 2510 2514
imp 175 2515
all 2516
= 0 0
imp 2518 86
= 0 170
imp 2520 86
all 2521
imp 2522 86
imp 2519 2523
ind 175
refl 0
law 2526
mp 2518 406 2527
intro 2528
dne 2529
intro 2530
mp 2524 2525 2531
= 170 170
spec 2512 1 406
refl 170
law 2535
mp 2533 2534 2536
intro 2537
intro 2538
intro 2539
gen 2540
mp 2517 2532 2541
mp 176 2508 2542
intro 2543
nz 1
law 2545
+ 5 170
= 2547 783
+ 1 6
= 2549 2317
= 6 0
imp 2550 2551
+ 1 153
= 2553 13
= 153 5
imp 2554 2555
all 2556
spec 46 170 406
spec 2557 0 2558
spec 2552 5 2559
+ 17 6
= 2561 1
+ 153 5
= 2563 1
= 1 2401
refl 783
law 2566
subst 2565 783 5 785 2567
subst 2564 5 783 2568 406
+ 51 13
= 1 2563
+ 51 17
+ 2572 5
= 2573 1
+ 51 18
= 2575 2286
refl 2346
law 2577
subst 2576 8 13 1798 2578
+ 2572 1
+ 51 25
= 2580 2581
spec 2348 5 2349
spec 2582 1 2583
subst 2574 2346 2570 2579 2584
= 2563 13
= 153 1
spec 1796 51 1797
+ 17 51
= 1 2589
= 2589 1
s 2401
= 2592 170
refl 2319
law 2594
subst 2593 783 5 785 2595
addS 5 0
law 2597
subst 2591 2319 6 2596 2598
refl 2314
law 2600
subst 2590 2314 6 2599 2601
subst 2587 2314 2288 2588 2602
refl 7
law 2604
subst 2586 6 2288 2603 2605
subst 2564 2345 2570 2585 2606
subst 2571 7 2570 2607 2605
+ 5 2286
+ 17 2288
= 2610 1
+ 17 2286
= 2612 2581
+ 109 8
+ 5 110
= 2614 2615
all 2616
spec 34 5 406
spec 2617 51 2618
spec 2613 1 2619
subst 2611 2346 2570 2579 2620
= 2561 25
refl 2547
law 2623
subst 2622 170 2286 2332 2624
subst 2562 2609 2570 2621 2625
subst 2562 2570 7 2608 2626
subst 2562 7 783 2569 2627
mp 2548 2560 2628
mp 2509 2546 2629
mp 86 406 2630
intro 2631
gen 2632
mp 164 406 2633
intro 2634
dne 2635
intro 2636
gen 2637
mp 167 2544 2638
intro 2639
= 2217 153
imp 2641 86
all 2642
imp 2643 86
spec 2642 1 406
+ 2216 5
= 2646 170
= 1 143
refl 25
law 2649
subst 2648 25 5 406 2650
subst 2277 5 25 2651 2279
= 2646 1
+ 51 42
s 25
s 143
= 1 2656
= 2656 1
+ 42 51
+ 1296 51
= 2660 1
+ 1 2572
= 2609 2346
spec 34 1 406
spec 33 51 2664
spec 2663 17 2665
+ 1 2589
+ 5 2355
= 2668 8
spec 1332 51 1333
refl 2667
law 2671
subst 2669 2589 2572 2670 2672
+ 1296 1
= 2674 2615
spec 23 1 406
spec 22 17 2676
spec 2675 51 2677
subst 2661 2667 2662 2673 2678
subst 2661 2662 2654 2666 2679
s 42
= 1 2660
+ 42 0
s 2683
+ 1296 0
s 2685
= 2686 170
add0 42
law 2688
refl 2684
law 2690
subst 2687 2683 42 2689 2691
addS 42 0
law 2693
subst 2661 2684 2681 2692 2694
refl 2659
law 2696
subst 2682 2659 2681 2695 2697
= 2656 170
refl 2655
law 2700
subst 2699 25 42 1334 2701
subst 2658 2681 2659 2698 2702
subst 2658 2659 2654 2680 2703
subst 2657 2655 2654 2704 2701
+ 2338 5
= 2706 1
+ 51 143
= 2708 2286
refl 2581
law 2710
subst 2709 25 42 1334 2711
= 2339 2291
spec 2348 17 2349
spec 2713 1 2714
subst 2707 2581 2654 2712 2715
= 2646 13
= 2216 1
= 1 2355
= 2355 1
= 2361 170
refl 2592
law 2722
subst 2721 2401 17 2403 2723
addS 17 0
law 2725
subst 2720 2592 153 2724 2726
refl 2589
law 2728
subst 2719 2589 153 2727 2729
subst 2718 2589 2572 2670 2730
refl 154
law 2732
subst 2717 153 2572 2731 2733
subst 2653 2580 2654 2716 2734
subst 2653 2654 2655 2705 2735
subst 2647 25 5 2652 2736
mp 155 2645 2737
intro 2738
mp 2644 406 2739
intro 2740
gen 2741
mp 104 406 2742
intro 2743
dne 2744
intro 2745
gen 2746
gen 2747
mp 161 2640 2748
intro 2749
spec 127 1 406
+ 110 5
= 2752 18
= 1841 110
= 1683 109
imp 2754 2755
+ 261 17
+ 2757 1
= 2758 8
= 2757 5
imp 2759 2760
all 2761
spec 40 110 406
spec 2762 17 2763
spec 2756 5 2764
+ 1683 17
= 2766 1
+ 1 1296
+ 1222 5
= 1 2769
= 2769 1
+ 1598 5
= 2772 1
+ 5 1331
spec 2617 1 2618
spec 32 109 2775
+ 17 1683
= 2777 25
refl 2615
law 2779
subst 2778 110 1331 2294 2780
+ 1598 1
+ 17 125
= 2782 2783
= 144 2614
all 2785
spec 23 5 406
spec 2786 109 2787
spec 2784 1 2788
subst 2773 2615 2774 2781 2789
subst 2773 2774 2768 2776 2790
= 2769 13
refl 144
law 2793
subst 2792 143 1296 1623 2794
subst 2771 2674 2768 2791 2795
subst 2770 144 2768 2796 2794
+ 1331 5
+ 5 124
+ 2799 17
= 2800 1
+ 1 143
+ 5 1222
= 2803 8
refl 2802
law 2805
subst 2804 143 1296 1623 2806
+ 2799 1
+ 5 125
= 2808 2809
spec 22 109 2676
spec 2810 5 2811
subst 2801 2802 2768 2807 2812
= 2766 42
refl 2752
law 2815
subst 2814 110 1331 2294 2816
subst 2767 2798 2768 2813 2817
subst 2767 2768 144 2797 2818
subst 2767 144 18 406 2819
mp 2753 2765 2820
mp 111 2751 2821
intro 2822
mp 129 406 2823
intro 2824
gen 2825
mp 147 406 2826
intro 2827
dne 2828
intro 2829
gen 2830
gen 2831
gen 2832
mp 152 2750 2833
intro 2834
* 261 109
+ 2836 1
= 2837 130
imp 2838 86
all 2839
imp 2840 86
* 464 124
+ 2842 1
= 2843 2836
imp 2844 86
all 2845
imp 2846 86
+ 882 297
+ 2836 2848
= 2849 130
spec 2845 2848 406
* 17 124
+ 2852 61
+ 2842 2853
= 2854 768
= 1 261
+ 464 17
= 1 2857
refl 1852
law 2859
subst 2858 1852 124 406 2860
refl 124
law 2862
subst 2856 124 1852 2861 2863
* 2857 5
+ 2852 2865
+ 2842 2866
* 2857 1
= 2867 2868
= 1 1683
refl 110
law 2871
subst 2870 110 17 406 2872
subst 1823 17 110 2873 1825
= 2867 1
* 1 261
* 109 261
+ 882 2877
+ 2876 2878
+ 61 2879
* 1852 110
* 2857 1683
= 1 2882
= 2882 1
+ 5 261
* 2885 1331
+ 17 464
* 2887 2799
= 2888 1
+ 61 882
+ 2876 2877
+ 2890 2891
+ 1030 2852
* 124 464
+ 1025 2894
+ 2893 2895
= 2896 1
+ 882 2891
+ 61 2898
+ 2852 2895
+ 1030 2900
+ 1030 1
= 2901 2902
+ 1025 1
+ 2852 2904
+ 2852 1
+ 1025 2906
= 2905 2907
+ 2877 8
+ 2877 1
+ 5 2910
= 2909 2911
all 2912
spec 34 882 406
spec 2913 2876 2914
spec 2908 2877 2915
refl 2899
law 2917
subst 2903 2898 2879 2916 2918
+ 2893 1
+ 1030 2906
= 2920 2921
+ 1032 5
+ 2923 1
+ 1032 8
= 2924 2925
all 2926
spec 23 61 406
spec 2927 882 2928
spec 2922 2891 2929
subst 2897 2899 2880 2919 2930
* 5 1331
* 261 1331
+ 2932 2933
* 17 2799
* 464 2799
+ 2935 2936
= 2937 1
+ 2890 2933
+ 2893 2936
= 2940 2920
= 2936 1
+ 264 2836
+ 465 2842
= 2944 1
+ 2876 2836
+ 1025 2842
= 2947 2904
= 467 895
spec 63 261 406
spec 2949 109 2950
refl 2946
law 2952
subst 2948 2836 2877 2951 2953
+ 1 2842
= 2944 2955
spec 2949 1 2950
refl 2943
law 2958
subst 2956 264 2876 2957 2959
subst 2945 2946 2891 2954 2960
* 464 8
+ 465 467
= 2962 2963
spec 2143 1 2144
spec 2964 109 2965
subst 2942 2943 2891 2961 2966
refl 2939
law 2968
subst 2941 2933 2891 2967 2969
+ 1 2936
= 2937 2971
= 2935 1
+ 56 882
+ 66 2852
+ 1 2852
= 2975 2976
= 67 761
spec 63 5 406
spec 2978 1 2979
refl 2974
law 2981
subst 2977 56 61 2980 2982
* 109 8
+ 132 222
= 2984 2985
all 2986
spec 71 5 406
spec 2987 1 2988
spec 69 109 2989
subst 2973 2974 2890 2983 2990
refl 2934
law 2992
subst 2972 2932 2890 2991 2993
subst 2938 2939 2892 2970 2994
* 2887 1
+ 67 467
= 2996 2997
* 143 1
+ 222 56
= 2999 3000
all 3001
spec 77 5 406
spec 3002 261 3003
spec 2998 1331 3004
subst 2889 2934 2892 2995 3005
subst 2889 2892 2880 2931 3006
* 2885 110
* 2887 1683
= 3009 2996
refl 3008
law 3011
subst 3010 110 1331 2294 3012
* 1 1683
= 2882 3014
spec 1403 5 1404
refl 2881
law 3017
subst 3015 1852 2885 3016 3018
subst 2884 3008 2886 3013 3019
subst 2884 2886 2880 3007 3020
subst 2883 2881 2880 3021 3018
+ 2876 882
+ 61 3023
+ 2877 3024
+ 1025 2852
+ 1030 3026
+ 2894 3027
= 3028 1
+ 2877 3023
+ 61 3030
+ 2894 3026
+ 1030 3032
= 3033 2902
= 3032 1
+ 2877 882
+ 2876 3036
+ 2894 2852
+ 1025 3038
= 3039 2904
+ 2894 1
+ 1 2894
= 3041 3042
spec 15 2877 406
spec 3043 882 3044
refl 3037
law 3046
subst 3040 3036 2878 3045 3047
+ 2894 2904
+ 1025 3041
= 3049 3050
* 261 668
+ 3052 8
+ 3052 1
+ 5 3054
= 3053 3055
all 3056
spec 34 2877 406
spec 3057 2876 3058
spec 3051 882 3059
subst 3035 3037 2879 3048 3060
refl 3031
law 3062
subst 3034 3030 2879 3061 3063
+ 2894 2902
+ 1030 3041
= 3065 3066
spec 3057 61 3058
spec 3067 3023 3068
subst 3029 3031 2880 3064 3069
* 1852 1
+ 882 3071
+ 2877 3072
+ 2894 2866
= 3074 3041
= 2866 1
+ 61 2876
+ 882 3077
+ 1030 1025
+ 2852 3079
= 3080 1
+ 882 2876
+ 61 3082
+ 2852 1025
+ 1030 3084
= 3085 2902
= 2906 2976
spec 15 882 406
spec 3087 2876 3088
refl 3083
law 3090
subst 3086 3082 3023 3089 3091
+ 2852 2902
= 3093 2921
spec 2913 61 2914
spec 3094 2876 3095
subst 3081 3083 3024 3092 3096
= 2866 2906
= 2865 1
* 2885 1
* 2887 5
= 3101 1
+ 56 264
+ 66 465
= 3104 1
+ 61 264
+ 1030 465
= 3107 2902
refl 3106
law 3109
subst 3108 264 2876 2957 3110
= 3104 2112
refl 3103
law 3113
subst 3112 56 61 2980 3114
subst 3105 3106 3077 3111 3115
spec 2998 1 3004
subst 3102 3103 3077 3116 3117
= 2865 61
refl 3071
law 3120
subst 3119 1852 2885 3016 3121
subst 3099 3100 3077 3118 3122
refl 3072
law 3124
subst 3098 3071 3077 3123 3125
subst 3076 3078 3024 3097 3126
refl 3073
law 3128
subst 3075 3072 3024 3127 3129
+ 1 2866
= 2867 3131
+ 2836 3072
refl 3133
law 3134
subst 3132 2836 2877 2951 3135
subst 2875 3073 3025 3130 3136
subst 2875 3025 2880 3070 3137
subst 2875 2880 2881 3022 3138
subst 2869 110 17 2874 3139
subst 2855 1852 124 2864 3140
mp 2850 2851 3141
intro 3142
mp 2847 406 3143
intro 3144
gen 3145
mp 113 406 3146
intro 3147
dne 3148
mp 2841 406 3149
intro 3150
gen 3151
mp 128 406 3152
intro 3153
dne 3154
intro 3155
intro 3156
gen 3157
gen 3158
gen 3159
gen 3160
mp 142 2835 3161
intro 3162
= 125 17
imp 3164 86
all 3165
imp 3166 86
= 1015 109
imp 3168 86
all 3169
imp 3170 86
+ 124 8
= 3172 17
spec 3169 8 406
+ 261 18
= 3175 1
= 3175 13
= 1 124
= 1 2757
refl 1683
law 3180
subst 3179 1683 109 406 3181
refl 109
law 3183
subst 3178 109 1683 3182 3184
+ 1 2799
+ 2757 5
= 1 3187
= 3187 1
+ 17 261
+ 3190 5
= 3191 1
+ 5 875
spec 32 124 2775
+ 17 1852
= 3195 25
spec 1017 1 1018
refl 2809
law 3198
subst 3196 125 875 3197 3199
+ 3190 1
+ 17 1015
= 3201 3202
spec 2786 124 2787
spec 3203 1 3204
subst 3192 2809 3193 3200 3205
subst 3192 3193 3186 3194 3206
= 3187 13
spec 1017 5 1018
refl 1841
law 3210
subst 3208 1683 2799 3209 3211
subst 3189 2808 3186 3207 3212
subst 3188 1841 3186 3213 3211
+ 124 13
+ 261 410
= 3216 1
+ 1 1683
+ 5 2757
= 3219 8
refl 3218
law 3221
subst 3220 1683 2799 3209 3222
spec 1288 1 1289
spec 2303 5 3224
subst 3217 3218 3186 3223 3225
= 3175 1015
refl 3172
law 3228
subst 3227 8 13 1798 3229
subst 3176 3215 3186 3226 3230
subst 3176 3186 1841 3214 3231
subst 3177 1683 109 3185 3232
subst 3176 110 17 2874 3233
mp 3173 3174 3234
intro 3235
mp 3171 406 3236
intro 3237
gen 3238
mp 113 406 3239
intro 3240
dne 3241
mp 3167 406 3242
intro 3243
gen 3244
mp 113 406 3245
intro 3246
dne 3247
intro 3248
intro 3249
gen 3250
gen 3251
gen 3252
mp 123 3163 3253
intro 3254
= 783 1
spec 103 0 406
= 2401 1
subst 3258 5 1 406 785
mp 3256 3257 3259
intro 3260
intro 3261
gen 3262
gen 3263
mp 108 3255 3264
intro 3265
spec 97 1 406
spec 3 1 406
mp 3 3267 3268
intro 3269
gen 3270
mp 100 3266 3271
intro 3272
= 2317 1
spec 92 0 406
mp 3274 3275 2322
intro 3276
gen 3277
mp 95 3273 3278
intro 3279
* 1 0
= 3281 0
spec 87 0 406
mul0 1
law 3284
mp 3282 3283 3285
intro 3286
gen 3287
mp 90 3280 3288
intro 3289
* 66 170
* 5 170
* 17 3292
= 3291 3293
imp 81 3294
all 3295
* 56 0
* 5 3281
= 3297 3298
ind 81
* 66 0
= 3301 1
= 0 1
= 411 67
= 1 419
refl 3281
law 3306
subst 3305 3281 0 3285 3307
refl 419
law 3309
subst 3304 0 3281 3308 3310
= 1 411
subst 3312 419 0 441 3310
subst 3303 419 3298 3311 3313
mul0 56
law 3315
subst 3302 0 3298 3314 3316
mp 3299 3300 3317
* 837 6
= 3319 1
+ 79 66
* 837 5
+ 3322 837
= 3323 1
+ 80 66
* 109 66
+ 3326 837
= 3327 1
+ 56 5
* 17 3329
+ 66 17
* 109 3331
= 3332 222
* 17 6
= 1 3334
mulS 5 1
law 3336
refl 3292
law 3338
subst 3335 3292 3329 3337 3339
refl 3330
law 3341
subst 3333 3329 3292 3340 3342
= 1 3332
+ 66 1
* 109 3345
+ 3326 222
= 3346 3347
* 124 8
+ 295 297
= 3349 3350
all 3351
spec 71 17 406
spec 3352 56 3353
spec 3348 5 3354
subst 3344 3330 3325 3355 3342
subst 3328 3330 3293 3343 3356
+ 1 837
= 3323 3358
refl 3321
law 3360
subst 3359 79 80 406 3361
subst 3324 3325 3293 3357 3362
mulS 66 1
law 3364
subst 3320 3321 3293 3363 3365
intro 3366
gen 3367
mp 3296 3318 3368
gen 3369
gen 3370
mp 84 3290 3371
intro 3372
* 1808 5
= 3374 1
* 1 18
* 5 1808
= 3377 1
+ 761 61
+ 882 1030
= 3380 1
+ 67 61
+ 132 1030
+ 132 1
= 3383 3384
spec 63 1 406
spec 62 5 3386
refl 3382
law 3388
subst 3385 61 56 3387 3389
+ 1 1030
= 3380 3391
spec 62 17 3386
refl 3379
law 3394
subst 3392 761 67 3393 3395
subst 3381 3382 74 3390 3396
* 5 110
+ 882 56
= 3398 3399
spec 71 1 406
spec 70 17 3401
spec 3400 5 3402
subst 3378 3379 74 3397 3403
* 1808 1
* 1 1808
= 3405 3406
spec 63 18 406
spec 3407 1 3408
subst 3375 3376 74 3404 3409
gen 3410
gen 3411
gen 3412
mp 78 3373 3413
intro 3414
* 17 2547
* 17 170
+ 66 3417
= 3416 3418
imp 69 3419
all 3420
* 5 2317
+ 56 419
= 3422 3423
ind 69
* 17 783
= 3426 1
= 66 1
+ 56 0
+ 66 0
= 3430 3345
refl 3429
law 3432
subst 3431 0 419 3313 3433
= 1 3430
add0 56
law 3436
subst 3435 3429 56 3437 3433
subst 3428 3429 3423 3434 3438
= 3426 67
refl 3422
law 3441
subst 3440 2317 1 2322 3442
subst 3427 56 3423 3439 3443
mp 3424 3425 3444
* 109 2561
= 3446 1
* 17 9
s 18
* 109 3449
= 3450 1
+ 65 17
* 109 18
+ 3453 109
= 3454 1
+ 68 17
+ 837 132
+ 3457 109
= 3458 1
+ 67 17
+ 66 3460
+ 132 109
+ 837 3462
+ 837 1
= 3463 3464
* 109 6
= 1 3466
mulS 17 1
law 3468
refl 3417
law 3470
subst 3467 3417 3460 3469 3471
refl 3461
law 3473
subst 3465 3460 3417 3472 3474
+ 3457 1
+ 837 3384
= 3476 3477
* 124 109
+ 3479 5
+ 3480 1
+ 3479 8
= 3481 3482
all 3483
spec 23 66 406
spec 3484 67 3485
spec 3478 17 3486
subst 3459 3461 3418 3475 3487
= 3454 1331
refl 3452
law 3490
subst 3489 65 68 406 3491
subst 3455 3456 3418 3488 3492
mulS 17 8
law 3494
subst 3451 3452 3418 3493 3495
= 3446 222
addS 5 1
law 3498
refl 3416
law 3500
subst 3497 2547 9 3499 3501
subst 3447 3448 3418 3496 3502
intro 3503
gen 3504
mp 3421 3445 3505
gen 3506
gen 3507
mp 72 3415 3508
intro 3509
* 170 5
= 3292 3511
imp 62 3512
all 3513
= 3281 48
ind 62
= 419 1
* 0 5
= 1 3518
spec 49 1 406
refl 48
law 3521
subst 3519 48 0 3520 3522
subst 3517 0 48 3523 3285
mp 3515 3516 3524
= 3334 1
= 3331 1
+ 61 5
* 6 17
= 1 3529
spec 59 1 406
spec 58 5 3531
refl 3511
law 3533
subst 3530 3511 3528 3532 3534
= 3331 42
refl 3329
law 3537
subst 3536 56 61 406 3538
subst 3527 3528 3511 3535 3539
subst 3526 3329 3511 3540 3337
intro 3541
gen 3542
mp 3514 3525 3543
gen 3544
mp 64 3510 3545
intro 3546
* 6 170
+ 3292 170
= 3548 3549
imp 58 3550
all 3551
* 170 0
+ 3281 0
= 3553 3554
ind 58
* 6 0
= 3557 1
+ 419 0
= 1 3559
add0 3281
law 3561
refl 3554
law 3563
subst 3560 3554 3281 3562 3564
subst 3303 3281 3554 3565 3308
mul0 170
law 3567
subst 3558 0 3554 3566 3568
mp 3555 3556 3569
* 153 6
= 3571 1
+ 55 6
* 153 5
+ 3574 153
= 3575 1
+ 57 6
+ 66 5
+ 3578 153
= 3579 1
+ 57 5
s 3581
+ 3578 17
s 3583
= 3584 1
+ 3329 1
s 3586
+ 3331 5
s 3588
= 3589 1
+ 3329 170
+ 3331 6
= 3592 2549
refl 3591
law 3594
subst 3593 3329 3292 3340 3595
= 1 3592
addS 3329 1
law 3598
subst 3597 3591 3587 3599 3595
subst 3590 3591 3549 3596 3600
= 3584 170
+ 3578 1
+ 3345 5
= 3603 3604
+ 837 5
+ 3606 1
+ 3464 5
= 3607 3608
all 3609
spec 29 56 406
spec 3610 1 3611
spec 3605 5 3612
refl 3582
law 3614
subst 3602 3581 3586 3613 3615
subst 3585 3587 3549 3601 3616
addS 57 5
law 3618
subst 3580 3582 3549 3617 3619
= 3575 2553
refl 3573
law 3622
subst 3621 55 57 406 3623
subst 3576 3577 3549 3620 3624
mulS 6 1
law 3626
subst 3572 3573 3549 3625 3627
intro 3628
gen 3629
mp 3552 3570 3630
gen 3631
mp 60 3547 3632
intro 3633
= 421 1
+ 3281 1
+ 419 5
= 3637 1
= 3637 13
refl 3636
law 3640
subst 3639 3281 0 3285 3641
subst 3638 2 1 3268 3642
mulS 1 0
law 3644
subst 3635 3636 1 3643 3645
gen 3646
mp 54 3634 3647
intro 3648
* 0 170
= 3650 0
imp 49 3651
all 3652
* 0 0
= 3654 0
ind 49
mul0 0
law 3657
mp 3655 3656 3658
* 0 6
= 3660 1
+ 48 0
+ 3518 0
= 3663 1
add0 48
law 3665
subst 3664 48 0 406 3666
mulS 0 1
law 3668
subst 3661 3662 0 3667 3669
intro 3670
gen 3671
mp 3653 3659 3672
mp 50 3649 3673
intro 3674
= 110 25
= 109 17
imp 3676 3677
= 125 8
= 124 5
imp 3679 3680
all 3681
spec 40 17 406
spec 3682 5 3683
spec 3678 1 3684
= 143 1
= 1296 1
spec 14 5 2312
subst 3687 13 8 3688 406
subst 3686 42 8 3689 1334
mp 36 3685 3690
intro 3691
gen 3692
gen 3693
gen 3694
mp 47 3675 3695
intro 3696
+ 17 170
= 3698 2547
imp 3699 37
imp 38 3700
all 3701
= 783 2317
imp 3703 101
ind 38
subst 3258 2317 1 2322 406
subst 759 783 1 3706 2568
intro 3707
mp 3704 3705 3708
= 2655 9
inj 25 8
law 3711
+ 109 6
= 3713 1
subst 3714 2547 9 3499 406
= 1 3713
addS 17 1
law 3717
refl 3698
law 3719
subst 3716 3698 2655 3718 3720
subst 2658 3698 9 3715 3721
mp 3710 3712 3722
mp 36 406 3723
intro 3724
intro 3725
gen 3726
mp 3702 3709 3727
gen 3728
gen 3729
mp 41 3697 3730
intro 3731
+ 109 18
= 3733 1
+ 1808 5
= 3735 1
+ 359 1
+ 17 110
= 3737 3738
spec 2786 17 2787
spec 3739 1 3740
= 3735 13
spec 1332 5 1333
refl 19
law 3744
subst 3742 18 410 3743 3745
subst 3736 438 31 3741 3746
= 1 3735
+ 1808 1
+ 109 25
= 3749 3750
= 1841 3172
all 3752
spec 23 17 406
spec 3753 5 3754
spec 3751 1 3755
subst 3748 19 20 3756 3745
subst 3734 19 31 3747 3757
gen 3758
gen 3759
gen 3760
mp 35 3732 3761
intro 3762
+ 17 13
+ 143 17
= 1 3765
spec 3753 1 3754
spec 2785 5 3767
refl 26
law 3769
subst 3766 26 3764 3768 3770
= 3733 110
refl 20
law 3773
subst 3772 8 13 1798 3774
subst 3734 3764 26 3771 3775
subst 3736 20 26 3776 3756
gen 3777
gen 3778
gen 3779
mp 30 3763 3780
intro 3781
+ 18 170
+ 17 2547
= 3783 3784
imp 21 3785
all 3786
+ 8 0
+ 5 2317
= 3788 3789
ind 21
+ 18 0
= 3792 1
= 18 25
= 1 783
refl 2317
law 3796
subst 3795 2317 1 2322 3797
refl 8
law 3799
subst 3794 1 2317 3798 3800
add0 8
law 3802
subst 3793 8 3789 3801 3803
mp 3790 3791 3804
+ 1808 6
= 3806 1
s 19
s 3735
= 3809 1
s 20
s 3733
= 3812 1
+ 17 9
+ 109 3449
= 3815 110
= 1 2561
subst 3817 2547 9 3499 2624
refl 3814
law 3819
subst 3816 9 2547 3818 3820
= 1 3815
addS 17 8
law 3823
subst 3822 3814 3811 3824 3820
subst 3813 3814 3784 3821 3825
= 3809 170
refl 3808
law 3828
subst 3827 19 20 406 3829
subst 3810 3811 3784 3826 3830
addS 18 1
law 3832
subst 3807 3808 3784 3831 3833
intro 3834
gen 3835
mp 3787 3805 3836
gen 3837
gen 3838
mp 24 3782 3839
intro 3840
+ 170 5
= 2547 3842
imp 14 3843
all 3844
= 2317 2
ind 14
= 1 1842
refl 2
law 3849
subst 3848 2 1 3268 3850
subst 3256 1 2 3851 2322
mp 3846 3847 3852
= 3449 1
s 13
+ 6 17
= 1 3856
spec 11 1 406
spec 10 5 3858
refl 3842
law 3860
subst 3857 3842 3855 3859 3861
= 3449 170
refl 9
law 3864
subst 3863 8 13 406 3865
subst 3854 3855 3842 3862 3866
subst 2562 9 3842 3867 3499
intro 3868
gen 3869
mp 3845 3853 3870
gen 3871
mp 16 3841 3872
intro 3873
+ 6 170
s 2547
= 3875 3876
imp 10 3877
all 3878
+ 170 0
= 3880 2318
ind 10
+ 6 0
= 3883 1
subst 2511 1 2317 3798 2536
add0 170
law 3886
subst 3884 170 2318 3885 3887
mp 3881 3882 3888
+ 153 6
= 3890 1
s 7
s 2563
= 3893 1
s 9
s 3449
= 3896 170
refl 3895
law 3898
subst 3897 9 2547 3818 3899
= 3893 170
refl 3892
law 3902
subst 3901 7 9 406 3903
subst 3894 3895 3876 3900 3904
addS 6 1
law 3906
subst 3891 3892 3876 3905 3907
intro 3908
gen 3909
mp 3879 3889 3910
gen 3911
mp 12 3874 3912
intro 3913
+ 0 170
= 3915 170
imp 3 3916
all 3917
+ 0 0
= 3919 0
ind 3
add0 0
law 3922
mp 3920 3921 3923
+ 0 6
= 3925 1
s 2
s 1842
= 3928 170
refl 3927
law 3930
subst 3929 2 1 406 3931
addS 0 1
law 3933
subst 3926 3927 170 3932 3934
intro 3935
gen 3936
mp 3918 3924 3937
mp 4 3914 3938"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 23
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 11
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 5
theorem result2 : part2.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part2.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 23 result0
    (link Peanis.Theory.pa target part0.rest 11 result1
    (link Peanis.Theory.pa target part1.rest 5 result2 bodyOk)))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n1 + n0)) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0)))))) → (((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = (n1 + n0)) → False)) → False) → (n2 = (Nat.succ 0)))))) → False)) → False))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n1 + n0))) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0)))))) ∧ ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = (n1 + n0))) → (n2 = (Nat.succ 0))))))))) :=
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
