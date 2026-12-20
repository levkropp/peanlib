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
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
v n4
= 2 9
imp 10 5
all 11
imp 12 5
z
s 14
= 1 15
imp 13 16
imp 8 17
all 18
v n3
* 20 3
= 2 21
imp 22 5
all 23
imp 24 5
imp 25 8
imp 8 25
imp 27 5
imp 26 28
imp 29 5
imp 19 30
all 31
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
+ 137 17
+ 143 1
+ 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
* 137 17
+ 156 1
* 122 5
= 157 158
imp 159 89
all 160
imp 161 89
imp 118 162
imp 142 163
all 164
all 165
all 166
all 167
+ 145 1
= 169 18
imp 170 89
all 171
imp 172 89
imp 173 127
all 174
all 175
all 176
s 17
+ 178 1
= 179 6
imp 180 89
all 181
imp 182 89
imp 118 183
all 184
all 185
= 7 5
imp 187 89
all 188
imp 189 89
imp 190 89
all 191
= 179 5
imp 193 89
all 194
imp 195 89
imp 114 89
imp 196 197
all 198
all 199
= 1 0
imp 201 89
s 1
= 5 203
imp 204 89
all 205
imp 206 89
imp 202 207
all 208
imp 118 89
= 8 17
imp 211 89
all 212
imp 213 89
imp 210 214
all 215
all 216
imp 197 196
imp 118 218
all 219
all 220
imp 214 114
imp 118 222
all 223
all 224
= 8 0
imp 226 201
all 227
all 228
* 17 203
* 5 203
= 230 231
imp 232 37
imp 127 233
all 234
all 235
all 236
all 233
all 238
all 239
imp 226 89
all 241
imp 242 89
imp 243 201
all 244
= 59 17
imp 246 89
all 247
imp 248 89
imp 249 249
imp 102 250
all 251
imp 252 89
imp 92 253
imp 254 89
imp 255 89
imp 102 256
imp 257 89
all 258
+ 51 1
= 260 5
imp 261 89
all 262
imp 263 89
imp 264 207
all 265
= 260 6
imp 267 89
all 268
imp 269 89
all 270
s 122
= 7 272
imp 273 89
all 274
imp 275 89
* 272 1
+ 277 5
= 278 17
imp 279 89
all 280
imp 281 89
imp 282 89
imp 276 283
imp 284 89
imp 285 89
all 286
imp 287 89
all 288
all 289
= 7 122
imp 291 89
all 292
imp 293 89
+ 69 1
= 295 122
imp 296 89
imp 294 297
imp 298 89
imp 299 89
all 300
imp 301 89
imp 302 89
all 303
imp 304 89
imp 264 305
all 306
all 307
= 17 0
= 1 122
imp 309 310
= 260 122
imp 312 89
all 313
imp 314 89
* 122 1
+ 316 5
= 317 137
imp 318 89
all 319
imp 320 89
imp 321 89
imp 294 322
imp 323 89
imp 315 324
imp 325 89
imp 311 326
imp 327 89
imp 299 328
all 329
all 330
all 331
all 332
= 5 0
= 1 17
imp 334 335
= 260 17
imp 337 89
all 338
imp 339 89
= 7 17
imp 341 89
all 342
imp 343 89
+ 70 5
= 345 122
imp 346 89
all 347
imp 348 89
imp 349 89
imp 344 350
imp 351 89
imp 340 352
imp 353 89
imp 336 354
imp 355 89
imp 356 89
all 357
imp 358 89
all 359
all 360
imp 183 118
all 362
all 363
= 59 122
imp 365 89
all 366
imp 367 89
= 59 137
imp 369 89
all 370
imp 371 89
imp 368 249
imp 372 373
all 374
imp 375 89
imp 249 376
imp 377 89
imp 378 89
imp 368 379
imp 380 89
imp 372 249
imp 368 382
all 383
imp 384 89
imp 368 385
imp 386 89
imp 387 89
imp 249 388
imp 389 89
imp 381 390
all 391
all 392
all 393
= 316 17
imp 395 89
all 396
imp 397 89
= 316 18
imp 399 89
all 400
imp 401 89
= 316 5
imp 403 89
all 404
imp 405 89
imp 402 406
imp 398 407
all 408
all 409
all 410
imp 402 398
imp 406 412
all 413
all 414
all 415
+ 17 158
+ 0 316
= 417 418
imp 419 89
all 420
imp 421 89
imp 422 89
all 423
imp 424 89
= 70 5
imp 426 89
all 427
imp 428 89
imp 425 429
all 430
all 431
v n5
* 433 5
+ 137 434
* 433 1
+ 122 436
= 435 437
imp 438 89
all 439
imp 440 89
imp 441 89
all 442
imp 443 89
+ 122 434
+ 17 436
= 445 446
imp 447 89
all 448
imp 449 89
imp 450 89
all 451
imp 452 89
= 435 446
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
imp 453 460
imp 444 461
all 462
all 463
all 464
all 465
* 137 5
+ 122 467
* 137 1
+ 17 469
= 468 470
imp 471 89
all 472
imp 473 89
imp 474 89
all 475
imp 476 89
+ 17 467
+ 122 469
= 478 479
imp 480 89
all 481
imp 482 89
imp 483 89
all 484
imp 485 89
imp 477 486
all 487
all 488
all 489
= 469 122
imp 491 89
all 492
imp 493 89
imp 477 453
imp 494 495
all 496
all 497
all 498
all 499
imp 429 425
all 501
all 502
= 59 433
imp 504 89
all 505
imp 506 89
imp 507 249
imp 372 508
all 509
imp 510 89
imp 372 511
imp 512 89
imp 513 89
imp 368 514
imp 515 89
imp 368 508
all 517
imp 518 89
imp 372 519
imp 520 89
imp 521 89
imp 249 522
imp 523 89
imp 516 524
imp 444 525
all 526
all 527
all 528
all 529
imp 309 334
= 7 137
imp 532 89
all 533
imp 534 89
* 122 17
+ 536 1
= 537 137
imp 538 89
imp 535 539
imp 540 89
imp 541 89
all 542
imp 543 89
imp 315 544
imp 545 89
imp 531 546
imp 547 89
imp 299 548
all 549
all 550
all 551
all 552
imp 334 201
imp 340 302
imp 555 89
imp 554 556
imp 557 89
imp 558 89
all 559
imp 560 89
all 561
all 562
imp 210 344
all 564
all 565
s 137
+ 567 1
s 433
= 568 569
imp 570 89
all 571
imp 572 89
* 567 5
+ 574 122
= 575 433
* 567 1
+ 577 17
= 578 433
imp 579 214
imp 576 580
imp 573 581
all 582
all 583
all 584
all 585
all 586
all 587
+ 272 1
= 589 433
imp 590 89
all 591
imp 592 89
* 137 122
+ 594 17
= 595 433
imp 596 89
imp 593 597
imp 598 89
= 7 433
imp 600 89
all 601
imp 602 89
+ 467 1
= 604 433
imp 605 89
imp 603 606
imp 607 89
= 122 5
= 17 1
imp 610 89
imp 609 611
imp 612 89
imp 608 613
imp 599 614
all 615
all 616
all 617
all 618
all 619
all 620
imp 328 299
imp 548 622
imp 315 623
all 624
all 625
all 626
all 627
imp 328 296
imp 548 629
all 630
all 631
all 632
all 633
+ 137 316
= 417 635
imp 636 89
all 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 356 642
all 643
all 644
all 645
= 122 0
= 5 17
imp 647 648
= 260 137
imp 650 89
all 651
imp 652 89
= 179 137
imp 654 89
all 655
imp 656 89
+ 469 17
= 658 122
imp 659 89
all 660
imp 661 89
imp 662 89
imp 657 663
imp 664 89
imp 653 665
imp 666 89
imp 649 667
imp 668 89
imp 507 382
all 670
imp 671 89
imp 368 672
imp 673 89
imp 674 89
imp 372 675
imp 676 89
imp 524 677
imp 669 678
all 679
all 680
all 681
all 682
= 25 122
imp 684 89
all 685
imp 686 89
imp 381 89
all 688
imp 689 89
imp 687 690
all 691
all 692
all 693
all 690
all 695
imp 429 406
imp 398 697
all 698
all 699
all 700
* 536 1
= 702 158
imp 703 89
all 704
imp 705 89
imp 429 706
all 707
all 708
all 709
imp 309 89
imp 706 429
imp 711 712
all 713
all 714
all 715
= 316 433
imp 717 89
all 718
imp 719 89
= 316 137
imp 721 89
all 722
imp 723 89
v n6
= 59 725
imp 726 89
all 727
imp 728 89
imp 507 372
imp 729 730
all 731
imp 732 89
imp 724 733
imp 734 89
imp 735 89
imp 720 736
imp 737 89
* 17 433
= 59 739
imp 740 89
all 741
imp 742 89
* 17 137
= 59 744
imp 745 89
all 746
imp 747 89
* 17 122
= 59 749
imp 750 89
all 751
imp 752 89
imp 748 753
imp 743 754
imp 738 755
all 756
all 757
all 758
all 759
all 760
imp 114 429
all 762
all 763
= 1 51
imp 249 765
imp 368 766
all 767
= 55 17
imp 769 89
all 770
imp 771 89
= 59 51
imp 773 89
all 774
imp 775 89
imp 249 776
imp 368 777
all 778
imp 779 89
imp 97 780
imp 781 89
imp 782 89
imp 772 783
imp 784 89
imp 768 785
all 786
all 787
= 316 69
imp 789 89
all 790
imp 791 89
imp 398 792
all 793
all 794
all 795
imp 368 765
imp 249 797
all 798
= 59 536
imp 800 89
all 801
imp 802 89
imp 803 368
imp 368 803
imp 805 89
imp 804 806
imp 807 89
imp 799 808
all 809
all 810
all 811
imp 249 803
imp 803 249
hyp
imp 753 249
imp 249 753
imp 817 89
imp 816 818
imp 372 765
imp 249 820
all 821
imp 507 765
imp 249 823
all 824
* 122 137
= 59 826
imp 827 89
all 828
imp 829 89
imp 830 368
imp 368 830
imp 832 89
imp 831 833
imp 834 89
imp 825 835
= 59 156
imp 837 89
all 838
imp 839 89
imp 840 372
imp 372 840
imp 842 89
imp 841 843
imp 844 89
imp 799 845
all 846
spec 811 5 815
spec 847 17 848
spec 836 1 849
mp 822 850 815
mp 816 815 815
intro 852
intro 853
mp 819 851 854
intro 855
dne 856
* 5 17
* 1 122
= 316 859
spec 66 17 815
spec 860 5 861
subst 429 69 858 862 815
mp 753 857 863
intro 864
mp 814 815 865
= 1 536
refl 69
law 868
subst 867 69 858 862 869
= 70 122
imp 871 89
all 872
imp 873 89
= 70 158
imp 875 89
all 876
imp 877 89
imp 874 878
spec 795 1 815
spec 794 5 880
spec 879 17 881
mp 249 882 815
subst 429 858 69 870 883
intro 884
mp 813 866 885
intro 886
intro 887
gen 888
gen 889
gen 890
intro 891
* 17 51
spec 53 17 815
= 59 158
imp 895 89
all 896
imp 897 89
imp 368 776
imp 249 899
all 900
imp 901 89
imp 772 902
imp 903 89
imp 904 89
imp 97 905
imp 906 89
= 55 122
imp 908 89
all 909
imp 910 89
imp 372 776
imp 368 912
all 913
imp 914 89
imp 911 915
imp 916 89
imp 917 89
imp 772 918
imp 919 89
= 59 594
imp 921 89
all 922
imp 923 89
* 137 51
= 59 925
imp 926 89
all 927
imp 928 89
imp 924 929
imp 840 930
imp 920 931
= 55 137
imp 933 89
all 934
imp 935 89
imp 507 776
imp 372 937
all 938
imp 939 89
imp 936 940
imp 941 89
imp 942 89
imp 911 943
imp 944 89
= 59 893
imp 946 89
all 947
imp 948 89
imp 748 949
imp 753 950
imp 945 951
all 952
imp 729 372
imp 507 954
all 955
imp 956 89
imp 720 957
imp 958 89
imp 959 89
imp 724 960
imp 961 89
imp 743 753
imp 748 963
imp 962 964
all 965
all 966
spec 760 1 815
spec 759 5 968
spec 967 51 969
spec 953 17 970
spec 932 1 971
spec 787 1 815
spec 786 5 973
mp 799 974 815
mp 907 972 975
* 1 17
= 977 70
spec 896 17 815
= 1 158
spec 860 1 861
refl 70
law 982
subst 980 70 977 981 983
mp 978 979 984
intro 985
mp 898 976 986
mp 803 987 815
subst 429 893 17 894 988
intro 989
mp 804 815 990
= 70 137
imp 992 89
all 993
imp 994 89
= 70 467
imp 996 89
all 997
imp 998 89
imp 995 999
spec 794 17 880
spec 1000 5 1001
mp 368 1002 815
intro 1003
mp 805 991 1004
intro 1005
intro 1006
gen 1007
gen 1008
gen 1009
mp 812 892 1010
intro 1011
= 469 536
imp 1013 89
all 1014
imp 1015 89
* 122 64
= 1017 69
spec 1014 64 815
* 137 858
= 1020 1
* 316 5
* 467 17
= 1023 977
refl 1022
law 1025
subst 1024 316 17 815 1026
= 1 1023
* 467 1
* 137 59
= 1029 1030
* 434 1
* 433 59
= 1032 1033
all 1034
spec 86 122 815
spec 1035 1 1036
spec 1031 5 1037
subst 1028 1022 1017 1038 1026
subst 1021 1022 69 1027 1039
mp 1018 1019 1040
intro 1041
mp 1016 815 1042
intro 1043
gen 1044
mp 397 815 1045
intro 1046
dne 1047
intro 1048
gen 1049
gen 1050
gen 1051
mp 796 1012 1052
intro 1053
spec 97 5 815
mp 772 815 1055
spec 97 1 815
mp 97 815 1057
spec 763 1 815
spec 762 51 1059
imp 372 797
spec 1061 1 815
mp 368 1062 815
mp 249 1063 815
mp 765 1060 1064
intro 1065
intro 1066
gen 1067
mp 779 1058 1068
intro 1069
mp 782 1056 1070
intro 1071
intro 1072
gen 1073
gen 1074
mp 788 1054 1075
intro 1076
spec 92 5 815
subst 406 5 1 815 1078
intro 1079
gen 1080
gen 1081
mp 764 1077 1082
intro 1083
imp 334 89
* 122 725
= 59 1086
imp 1087 89
all 1088
imp 1089 89
* 122 433
= 59 1091
imp 1092 89
all 1093
imp 1094 89
v n7
* 137 1096
= 59 1097
imp 1098 89
all 1099
imp 1100 89
* 137 725
= 59 1102
imp 1103 89
all 1104
imp 1105 89
imp 1106 249
imp 1101 1107
all 1108
imp 1109 89
imp 1095 1110
imp 1111 89
imp 1112 89
imp 1090 1113
imp 1114 89
imp 1115 89
all 1116
v n8
* 433 1118
= 59 1119
imp 1120 89
all 1121
imp 1122 89
imp 1123 373
all 1124
imp 1125 89
imp 249 1126
imp 1127 89
imp 1128 89
imp 1101 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
* 5 122
* 5 137
spec 695 1136 815
spec 1134 1135 1137
= 70 826
imp 1139 89
all 1140
imp 1141 89
= 316 1091
imp 1143 89
all 1144
imp 1145 89
= 316 1086
imp 1147 89
all 1148
imp 1149 89
mp 1112 815 815
intro 1151
intro 1152
mp 1114 815 1153
intro 1154
dne 1155
mp 1109 815 815
intro 1157
intro 1158
mp 1111 1156 1159
intro 1160
dne 1161
spec 1108 17 1162
= 739 739
spec 1148 433 815
refl 739
law 1166
mp 1164 1165 1167
intro 1168
mp 1150 1163 1169
= 744 744
spec 1144 137 815
refl 744
law 1173
mp 1171 1172 1174
intro 1175
mp 1146 1170 1176
* 137 433
= 316 1178
imp 1179 89
all 1180
imp 1181 89
= 70 1178
imp 1183 89
all 1184
imp 1185 89
= 469 5
imp 1187 89
all 1188
imp 1189 89
imp 406 1190
imp 494 1191
= 436 17
imp 1193 89
all 1194
imp 1195 89
= 436 5
imp 1197 89
all 1198
imp 1199 89
imp 429 1200
imp 1196 1201
all 1202
spec 700 17 815
spec 1203 5 1204
spec 1192 826 1205
= 316 1102
imp 1207 89
all 1208
imp 1209 89
= 316 1097
imp 1211 89
all 1212
imp 1213 89
* 433 1096
= 59 1215
imp 1216 89
all 1217
imp 1218 89
imp 1219 368
imp 1123 1220
= 70 1102
imp 1222 89
all 1223
imp 1224 89
all 1221
imp 1226 89
imp 1225 1227
= 70 1097
imp 1229 89
all 1230
imp 1231 89
imp 1228 89
imp 1233 89
imp 1232 1234
mp 1233 815 815
intro 1236
intro 1237
mp 1235 815 1238
intro 1239
dne 1240
mp 1226 815 815
intro 1242
intro 1243
mp 1228 1241 1244
intro 1245
dne 1246
spec 1221 17 1247
mp 1214 1248 815
mp 1210 1249 815
mp 398 1206 1250
* 433 725
= 59 1252
imp 1253 89
all 1254
imp 1255 89
* 433 17
* 1257 1
= 1258 434
imp 1259 89
all 1260
imp 1261 89
imp 429 1262
* 725 17
* 1264 1
* 725 5
= 1265 1266
imp 1267 89
all 1268
imp 1269 89
imp 429 1270
all 1271
spec 709 122 815
spec 1272 1 1273
spec 1263 137 1274
= 59 1096
imp 1276 89
all 1277
imp 1278 89
= 59 1118
imp 1280 89
all 1281
imp 1282 89
imp 1279 729
imp 1283 1284
= 436 725
imp 1286 89
all 1287
imp 1288 89
all 1285
imp 1290 89
imp 1289 1291
= 436 1096
imp 1293 89
all 1294
imp 1295 89
imp 1292 89
imp 1297 89
imp 1296 1298
mp 1297 815 815
intro 1300
intro 1301
mp 1299 815 1302
intro 1303
dne 1304
mp 1290 815 815
intro 1306
intro 1307
mp 1292 1305 1308
intro 1309
dne 1310
spec 1285 1 1311
= 1029 1097
imp 1313 89
all 1314
imp 1315 89
imp 647 89
= 137 0
imp 1318 89
imp 1262 429
imp 1319 1320
= 433 0
imp 1322 89
imp 1270 429
imp 1323 1324
all 1325
spec 715 122 815
spec 1326 1 1327
spec 1321 725 1328
mp 1317 1329 815
= 1 467
refl 316
law 1332
subst 1331 316 5 815 1333
mp 1232 815 815
intro 1335
intro 1336
mp 1235 815 1337
intro 1338
dne 1339
subst 1123 5 316 1334 1340
mp 1316 1330 1341
mp 1279 1312 1342
= 1029 1102
imp 1344 89
all 1345
imp 1346 89
spec 1321 433 1328
mp 1317 1348 815
mp 1225 815 815
intro 1350
intro 1351
mp 1228 1241 1352
intro 1353
dne 1354
subst 1219 5 316 1334 1355
mp 1347 1349 1356
mp 729 1343 1357
mp 507 1275 1358
subst 1256 316 5 815 1359
mp 1186 1251 1360
mp 1182 815 1361
intro 1362
gen 1363
mp 405 1177 1364
intro 1365
dne 1366
mp 1142 815 1367
intro 1368
gen 1369
mp 1117 1138 1370
intro 1371
dne 1372
mp 753 815 1373
intro 1374
= 1 749
= 859 0
refl 5
law 1378
subst 335 5 0 815 1379
spec 49 17 815
subst 1377 0 5 1380 1381
refl 858
law 1383
subst 1376 858 0 1382 1384
spec 102 1 815
subst 429 0 858 1385 1386
mp 753 815 1387
intro 1388
mp 1085 1375 1389
intro 1390
dne 1391
intro 1392
intro 1393
intro 1394
gen 1395
gen 1396
gen 1397
gen 1398
gen 1399
mp 761 1084 1400
intro 1401
spec 396 1 815
= 137 203
imp 1404 89
all 1405
spec 208 122 815
mp 1317 1407 815
= 158 17
* 158 203
= 1410 230
* 156 203
* 122 203
= 1412 1413
= 156 122
imp 1414 1415
* 433 122
* 1417 203
= 1418 231
= 1417 5
imp 1419 1420
all 1421
spec 239 158 815
spec 1422 17 1423
spec 1416 1 1424
* 156 1
= 1426 316
* 156 433
= 1428 1
* 594 5
* 433 137
* 1431 17
= 1432 1
* 1 433
= 436 1434
spec 66 137 815
spec 1435 17 1436
subst 1433 156 744 1437 815
* 5 826
= 1 1432
* 826 5
* 1178 17
= 1442 1
* 122 1136
* 137 739
= 1445 1
* 1135 137
* 744 1
* 17 469
= 1448 1449
* 158 1
* 122 59
= 1451 1452
all 1453
spec 86 5 815
spec 1454 122 1455
spec 1450 137 1456
* 158 137
= 1428 1434
* 1 137
= 469 1460
spec 66 122 815
spec 1461 5 1462
refl 1458
law 1464
subst 1459 158 1135 1463 1465
= 1 1428
* 137 70
= 1426 1468
spec 1035 5 1036
spec 1469 137 1470
subst 1467 1458 1444 1471 1465
subst 1446 1458 1447 1466 1472
subst 1446 1447 1439 1457 1473
* 122 467
* 137 1257
= 1476 469
spec 1435 5 1436
refl 1475
law 1479
subst 1477 467 1136 1478 1480
* 1178 1
* 137 436
= 1482 1483
spec 1035 137 1036
spec 1484 5 1485
subst 1443 1475 1444 1481 1486
subst 1443 1444 1439 1474 1487
= 1432 977
spec 1435 122 1436
refl 1430
law 1491
subst 1489 594 826 1490 1492
subst 1433 1441 1439 1488 1493
subst 1440 1430 1439 1494 1492
subst 1429 1447 1439 1457 1466
subst 1429 1439 1430 1495 1496
subst 1429 1430 744 1438 1497
subst 1427 137 203 815 1498
mp 1411 1425 1499
mp 1409 815 1500
intro 1501
gen 1502
mp 1406 1408 1503
intro 1504
dne 1505
mp 426 1403 1506
intro 1507
mp 398 815 1508
intro 1509
gen 1510
mp 705 815 1511
intro 1512
dne 1513
intro 1514
intro 1515
gen 1516
gen 1517
gen 1518
mp 716 1402 1519
intro 1520
* 594 1
= 1522 156
imp 1523 89
all 1524
imp 1525 89
spec 1524 1 815
= 1430 1
* 122 70
* 137 158
= 1530 469
refl 1529
law 1532
subst 1531 70 5 815 1533
* 1 749
= 1 1530
= 1530 1
* 122 977
* 137 1135
= 1539 1
* 1 536
* 5 594
= 1542 59
spec 1461 17 1462
refl 1541
law 1545
subst 1543 536 749 1544 1546
* 859 17
* 1136 1
* 5 469
= 1549 1550
spec 86 1 815
spec 85 122 1552
spec 1551 17 1553
* 316 17
* 467 122
= 1556 859
spec 1461 1 1462
refl 1555
law 1559
subst 1557 316 859 1558 1560
= 1 1556
spec 1031 17 1037
subst 1562 1555 1538 1563 1560
subst 1540 1555 1548 1561 1564
subst 1540 1548 1541 1554 1565
subst 1540 1541 1535 1547 1566
subst 1531 70 977 981 1533
subst 1537 1538 1535 1567 1568
subst 1536 1529 1535 1569 1533
* 749 1
= 1441 1
* 17 859
= 1444 1
* 977 122
* 1135 1
* 5 316
= 1576 1577
spec 85 17 1552
spec 1578 122 1579
* 70 122
= 1458 1460
refl 1581
law 1583
subst 1582 70 977 981 1584
= 1 1458
all 1031
spec 86 17 815
spec 1587 1 1588
spec 1453 122 1589
subst 1586 1581 1573 1590 1584
subst 1574 1581 1575 1585 1591
subst 1574 1575 1535 1580 1592
* 17 316
= 1475 316
refl 1594
law 1596
subst 1595 316 859 1558 1597
* 826 1
* 122 469
= 1599 1600
spec 1587 122 1588
spec 1601 1 1602
subst 1572 1594 1573 1598 1603
subst 1572 1573 1535 1593 1604
= 1430 64
refl 702
law 1607
subst 1606 536 749 1544 1608
subst 1528 1571 1535 1605 1609
subst 1528 1535 1529 1570 1610
subst 1528 1529 158 1534 1611
mp 703 1527 1612
intro 1613
mp 1526 815 1614
intro 1615
gen 1616
mp 428 815 1617
intro 1618
dne 1619
intro 1620
gen 1621
gen 1622
gen 1623
mp 710 1521 1624
intro 1625
= 469 17
imp 1627 89
all 1628
imp 1629 89
= 436 122
imp 1631 89
all 1632
imp 1633 89
= 1030 17
spec 1632 59 815
* 433 69
= 1637 1
* 1257 5
= 1639 1
= 1639 64
refl 1029
law 1642
subst 1641 467 122 815 1643
subst 1640 316 17 815 1644
= 1 1639
* 433 70
= 1258 1647
* 1266 1
* 725 59
= 1649 1650
all 1651
spec 86 137 815
spec 1652 5 1653
spec 1648 1 1654
subst 1646 1029 1030 1655 1643
subst 1638 1029 17 1645 1656
mp 1635 1636 1657
intro 1658
mp 1634 815 1659
intro 1660
gen 1661
mp 397 815 1662
intro 1663
dne 1664
mp 1630 815 1665
intro 1666
gen 1667
mp 397 815 1668
intro 1669
dne 1670
intro 1671
intro 1672
gen 1673
gen 1674
gen 1675
mp 701 1626 1676
intro 1677
= 25 17
imp 1679 89
all 1680
imp 1681 89
= 123 122
imp 1683 89
all 1684
imp 1685 89
imp 507 373
all 1687
imp 1688 89
imp 249 1689
imp 1690 89
imp 1691 89
imp 372 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1686 1697
= 25 137
imp 1699 89
all 1700
imp 1701 89
imp 1702 690
all 1703
spec 693 5 815
spec 1704 5 1705
spec 1698 1 1706
spec 107 5 815
mp 1682 1707 1708
gen 1709
gen 1710
mp 696 1678 1711
intro 1712
= 25 272
imp 1714 89
all 1715
imp 1716 89
imp 1717 690
all 1718
all 1719
imp 693 1720
all 1721
= 25 0
imp 1723 89
all 1724
imp 1725 89
imp 1726 690
all 1727
all 1728
ind 693
imp 368 250
all 1731
imp 1732 89
imp 92 1733
imp 1734 89
imp 1735 89
imp 249 1736
imp 1737 89
spec 688 1 815
= 70 17
imp 1740 89
all 1741
imp 1742 89
imp 368 368
imp 249 1744
all 1745
imp 1746 89
imp 1743 1747
imp 1748 89
imp 1749 89
imp 429 1750
imp 1751 89
spec 244 5 815
mp 1726 1753 815
subst 335 5 0 1754 1379
spec 258 1 815
subst 1752 0 5 1755 1756
mp 1738 1739 1757
intro 1758
intro 1759
gen 1760
gen 1761
mp 1729 1730 1762
= 1 5
imp 309 1764
= 317 17
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
imp 294 1770
imp 1771 89
imp 315 1772
imp 1773 89
imp 1765 1774
imp 1775 89
imp 1776 89
all 1777
spec 360 1 815
spec 359 5 1779
imp 677 89
all 1781
imp 1782 89
imp 524 89
all 1784
= 8 137
imp 1786 89
all 1787
imp 1788 89
= 25 433
imp 1790 89
all 1791
imp 1792 89
imp 1793 690
= 25 725
imp 1795 89
all 1796
imp 1797 89
imp 1798 690
all 1799
spec 1800 1 815
spec 1794 17 1801
= 7 567
imp 1803 89
all 1804
imp 1805 89
spec 363 1 815
spec 362 122 1807
= 123 567
imp 1809 89
all 1810
imp 1811 89
= 138 5
imp 1813 89
all 1814
imp 1815 89
imp 1816 196
imp 657 1817
= 589 17
imp 1819 89
all 1820
imp 1821 89
= 589 5
imp 1823 89
all 1824
imp 1825 89
imp 118 1826
imp 1822 1827
all 1828
spec 135 203 815
spec 1829 17 1830
spec 1818 272 1831
mp 1773 815 815
intro 1833
intro 1834
mp 1775 815 1835
intro 1836
dne 1837
= 0 17
imp 1839 89
= 2 122
imp 1841 89
all 1842
imp 1843 89
= 0 1
imp 1845 89
imp 1846 264
imp 112 1847
spec 220 0 815
spec 1848 17 1849
spec 112 17 815
mp 1844 1850 1851
refl 0
law 1853
subst 201 0 17 815 1854
mp 309 815 1855
intro 1856
mp 1840 1852 1857
mp 315 1838 1858
mp 294 815 815
intro 1860
intro 1861
mp 1771 1859 1862
intro 1863
dne 1864
mp 294 1832 1865
mp 1812 1866 815
mp 1806 1808 1867
mp 1789 1802 1868
imp 729 508
all 1870
imp 1871 89
imp 372 1872
imp 1873 89
imp 1874 89
imp 507 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
spec 1878 1 815
= 17 122
imp 1318 1882
= 260 433
imp 1884 89
all 1885
imp 1886 89
+ 436 122
= 1888 137
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
imp 593 1893
imp 1894 89
imp 1887 1895
imp 1896 89
imp 1883 1897
imp 1898 89
imp 729 249
imp 372 1900
all 1901
imp 1902 89
imp 507 1903
imp 1904 89
imp 1905 89
imp 368 1906
imp 1907 89
imp 1908 1877
imp 1899 1909
= 5 137
imp 1322 1911
= 260 725
imp 1913 89
all 1914
imp 1915 89
= 179 725
imp 1917 89
all 1918
imp 1919 89
* 725 1
+ 1921 17
= 1922 433
imp 1923 89
all 1924
imp 1925 89
imp 1926 89
imp 1920 1927
imp 1928 89
imp 1916 1929
imp 1930 89
imp 1912 1931
imp 1932 89
imp 1279 249
imp 368 1934
all 1935
imp 1936 89
imp 729 1937
imp 1938 89
imp 1939 89
imp 249 1940
imp 1941 89
imp 1279 1900
all 1943
imp 1944 89
imp 507 1945
imp 1946 89
imp 1947 89
imp 729 1948
imp 1949 89
imp 1942 1950
imp 1933 1951
all 1952
= 725 0
imp 1954 648
= 260 1096
imp 1956 89
all 1957
imp 1958 89
= 179 1096
imp 1960 89
all 1961
imp 1962 89
* 1096 1
+ 1964 17
= 1965 122
imp 1966 89
all 1967
imp 1968 89
imp 1969 89
imp 1963 1970
imp 1971 89
imp 1959 1972
imp 1973 89
imp 1955 1974
imp 1975 89
imp 1283 249
imp 368 1977
all 1978
imp 1979 89
imp 1279 1980
imp 1981 89
imp 1982 89
imp 249 1983
imp 1984 89
imp 1283 382
all 1986
imp 1987 89
imp 368 1988
imp 1989 89
imp 1990 89
imp 1279 1991
imp 1992 89
imp 1985 1993
imp 1976 1994
all 1995
all 1996
spec 682 122 815
spec 1997 17 1998
spec 1953 5 1999
spec 1910 1 2000
mp 669 2001 815
mp 524 2002 815
mp 677 1881 2003
intro 2004
mp 1880 815 2005
intro 2006
gen 2007
mp 1785 1869 2008
intro 2009
dne 2010
mp 1783 815 2011
intro 2012
gen 2013
mp 1778 1780 2014
intro 2015
dne 2016
mp 690 815 2017
intro 2018
subst 1752 0 5 1380 1756
mp 1738 1739 2020
intro 2021
mp 690 815 2022
intro 2023
mp 1085 2019 2024
intro 2025
dne 2026
intro 2027
gen 2028
gen 2029
intro 2030
gen 2031
mp 1722 1763 2032
mp 694 1713 2033
intro 2034
imp 507 1900
all 2036
imp 2037 89
imp 507 2038
imp 2039 89
imp 2040 89
imp 372 2041
imp 2042 89
imp 2043 1877
imp 729 373
all 2045
imp 2046 89
imp 249 2047
imp 2048 89
imp 2049 89
imp 507 2050
imp 2051 89
imp 368 1900
all 2053
imp 2054 89
imp 507 2055
imp 2056 89
imp 2057 89
imp 249 2058
imp 2059 89
imp 2052 2060
all 2061
spec 393 17 815
spec 2062 122 2063
spec 2044 1 2064
+ 137 436
= 445 2066
imp 2067 89
all 2068
imp 2069 89
imp 2070 89
all 2071
imp 2072 89
+ 137 1266
+ 433 1921
= 2074 2075
imp 2076 89
all 2077
imp 2078 89
imp 2079 89
all 2080
imp 2081 89
imp 1908 2043
imp 2082 2083
* 1096 5
+ 433 2085
+ 122 1964
= 2086 2087
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 507 1934
all 2095
imp 2096 89
imp 729 2097
imp 2098 89
imp 2099 89
imp 372 2100
imp 2101 89
imp 2102 1942
imp 2094 2103
all 2104
* 1118 5
+ 137 2106
* 1118 1
+ 122 2108
= 2107 2109
imp 2110 89
all 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 372 1977
all 2117
imp 2118 89
imp 1279 2119
imp 2120 89
imp 2121 89
imp 368 2122
imp 2123 89
imp 2124 1985
imp 2116 2125
all 2126
all 2127
spec 529 122 815
spec 2128 5 2129
spec 2105 17 2130
spec 2084 1 2131
imp 1318 310
+ 436 5
= 2134 137
imp 2135 89
all 2136
imp 2137 89
imp 2138 89
imp 603 2139
imp 2140 89
imp 1887 2141
imp 2142 89
imp 2133 2143
imp 2144 89
+ 17 1266
= 2146 2075
imp 2147 89
all 2148
imp 2149 89
imp 2150 89
all 2151
imp 2152 89
imp 2145 2153
= 1 137
imp 334 2155
= 345 433
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 344 2161
imp 2162 89
imp 340 2163
imp 2164 89
imp 2156 2165
imp 2166 89
+ 725 316
= 417 2168
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2167 2175
all 2176
spec 645 17 815
spec 2177 122 2178
spec 2154 5 2179
mp 669 2180 815
mp 2073 2132 2181
mp 524 2182 815
mp 516 2065 2183
intro 2184
intro 2185
gen 2186
gen 2187
gen 2188
gen 2189
mp 683 2035 2190
intro 2191
imp 309 201
+ 158 1
= 2194 137
imp 2195 89
imp 535 2196
imp 2197 89
imp 2198 89
all 2199
imp 2200 89
imp 315 2201
imp 2202 89
imp 2193 2203
imp 2204 89
imp 2205 89
all 2206
= 295 433
imp 2208 89
imp 294 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 340 2214
imp 2215 89
imp 554 2216
imp 2217 89
imp 2218 89
all 2219
imp 2220 89
spec 562 17 815
spec 2221 5 2222
+ 433 469
= 468 2224
imp 2225 89
all 2226
imp 2227 89
imp 2228 89
all 2229
imp 2230 89
spec 2229 1 815
+ 5 70
* 17 0
+ 122 2234
= 2233 2235
spec 637 0 815
= 417 1
+ 158 17
= 2239 1
* 122 0
+ 137 2241
= 1 2242
= 2242 1
+ 122 0
add0 122
law 2246
= 2242 138
mul0 17
law 2249
refl 2235
law 2251
subst 2248 2234 0 2250 2252
subst 2244 2245 122 2247 2253
subst 2243 2235 122 2254 2252
= 5 122
imp 309 2256
= 179 122
imp 2258 89
all 2259
imp 2260 89
+ 316 17
= 2262 137
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2261 2267
imp 2268 89
imp 315 2269
imp 2270 89
imp 2257 2271
imp 2272 89
imp 647 334
= 157 433
imp 2275 89
imp 603 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 653 2281
imp 2282 89
imp 2274 2283
imp 2284 89
imp 647 2155
+ 469 5
= 2287 433
imp 2288 89
all 2289
imp 2290 89
imp 2291 89
imp 535 2292
imp 2293 89
imp 653 2294
imp 2295 89
imp 2286 2296
imp 2297 89
imp 2298 2195
imp 2285 2299
imp 1318 334
= 7 725
imp 2302 89
all 2303
imp 2304 89
+ 1257 1
= 2306 725
imp 2307 89
imp 2305 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 1887 2313
imp 2314 89
imp 2301 2315
imp 2316 89
= 1 433
imp 1318 2318
= 2134 725
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
imp 603 2324
imp 2325 89
imp 1887 2326
imp 2327 89
imp 2319 2328
imp 2329 89
imp 2330 605
imp 2317 2331
all 2332
= 537 1096
imp 2334 89
imp 535 2335
imp 2336 89
imp 2337 89
all 2338
imp 2339 89
imp 315 2340
imp 2341 89
imp 531 2342
imp 2343 89
= 1 725
imp 309 2345
= 317 1096
imp 2347 89
all 2348
imp 2349 89
imp 2350 89
imp 294 2351
imp 2352 89
imp 315 2353
imp 2354 89
imp 2346 2355
imp 2356 89
= 295 725
imp 2357 2358
imp 2344 2359
all 2360
all 2361
spec 633 122 815
spec 2362 17 2363
spec 2333 1 2364
spec 2300 5 2365
mp 2205 2366 815
mp 2273 2367 815
subst 2240 122 2235 2255 2368
+ 977 5
= 1 2239
= 2239 42
refl 345
law 2373
subst 2372 70 977 981 2374
subst 2371 345 2370 2375 2374
+ 5 977
= 25 42
spec 15 5 815
spec 2378 977 2379
= 417 25
refl 2233
law 2382
subst 2381 70 977 981 2383
subst 2238 2377 2370 2380 2384
subst 2238 2370 345 2376 2385
subst 2238 345 2235 2369 2386
mp 2236 2237 2387
intro 2388
mp 639 2232 2389
intro 2390
mp 2231 815 2391
intro 2392
gen 2393
mp 2207 2223 2394
intro 2395
dne 2396
intro 2397
gen 2398
gen 2399
gen 2400
mp 646 2192 2401
intro 2402
imp 647 309
+ 594 1
= 2405 433
imp 2406 89
imp 603 2407
imp 2408 89
imp 2409 89
all 2410
imp 2411 89
imp 653 2412
imp 2413 89
imp 2404 2414
imp 2415 89
imp 2298 541
imp 2416 2417
imp 653 2418
imp 2330 608
imp 2317 2420
imp 1887 2421
all 2422
imp 2358 89
imp 294 2424
imp 2425 89
imp 2357 2426
imp 2344 2427
imp 315 2428
all 2429
all 2430
spec 627 122 815
spec 2431 17 2432
spec 2423 5 2433
spec 2419 1 2434
mp 315 2435 1858
mp 548 2436 815
mp 328 2437 815
mp 296 815 815
intro 2439
intro 2440
mp 298 2438 2441
intro 2442
dne 2443
mp 296 815 2444
intro 2445
+ 536 5
= 2447 1
mp 311 815 815
intro 2449
intro 2450
mp 327 815 2451
intro 2452
dne 2453
mp 309 2454 815
spec 3 1 815
= 2447 13
= 536 1
* 0 5
spec 49 5 815
= 536 977
subst 2461 17 0 815 869
subst 2458 2459 0 2460 2462
refl 295
law 2464
subst 2457 69 0 2463 2465
subst 2448 2 1 2456 2466
subst 2448 1 122 2455 2467
mp 296 815 2468
intro 2469
mp 711 2446 2470
intro 2471
dne 2472
intro 2473
intro 2474
gen 2475
gen 2476
gen 2477
gen 2478
mp 634 2403 2479
intro 2480
mp 545 815 815
intro 2482
intro 2483
mp 547 815 2484
intro 2485
dne 2486
mp 315 2487 815
= 2447 137
imp 2489 89
imp 657 2490
imp 2491 89
= 658 433
imp 2493 89
all 2494
imp 2495 89
imp 2496 89
imp 657 2497
imp 2498 89
imp 593 2494
imp 2500 89
+ 1431 1
= 2502 725
imp 2503 89
imp 2305 2504
imp 2505 89
= 122 1
imp 648 89
imp 2507 2508
= 179 433
imp 2510 89
all 2511
imp 2512 89
+ 594 5
= 2514 433
imp 2515 89
imp 2513 2516
imp 2517 89
= 589 725
imp 2519 89
all 2520
imp 2521 89
+ 1431 17
= 2523 725
imp 2524 89
imp 2522 2525
imp 2526 89
+ 434 1
= 2528 725
imp 2529 89
imp 2305 2530
imp 2531 89
= 137 5
imp 2533 611
imp 2534 89
imp 2532 2535
imp 2527 2536
= 568 1096
imp 2538 89
all 2539
imp 2540 89
* 725 433
+ 2542 122
= 2543 1096
imp 2544 89
imp 2541 2545
imp 2546 89
= 7 1096
imp 2548 89
all 2549
imp 2550 89
+ 1266 1
= 2552 1096
imp 2553 89
imp 2551 2554
imp 2555 89
= 433 5
imp 2507 89
imp 2557 2558
imp 2559 89
imp 2556 2560
imp 2547 2561
all 2562
= 589 1118
imp 2564 89
all 2565
imp 2566 89
* 1096 725
+ 2568 17
= 2569 1118
imp 2570 89
imp 2567 2571
imp 2572 89
= 7 1118
imp 2574 89
all 2575
imp 2576 89
+ 2085 1
= 2578 1118
imp 2579 89
imp 2577 2580
imp 2581 89
= 725 5
imp 2583 611
imp 2584 89
imp 2582 2585
imp 2573 2586
all 2587
all 2588
v n9
= 589 2590
imp 2591 89
all 2592
imp 2593 89
* 1118 122
+ 2595 17
= 2596 2590
imp 2597 89
imp 2594 2598
imp 2599 89
= 7 2590
imp 2601 89
all 2602
imp 2603 89
+ 2106 1
= 2605 2590
imp 2606 89
imp 2604 2607
imp 2608 89
imp 2609 613
imp 2600 2610
all 2611
all 2612
all 2613
v n10
= 595 2615
imp 2616 89
imp 593 2617
imp 2618 89
= 604 2615
imp 2620 89
imp 603 2621
imp 2622 89
imp 2623 613
imp 2619 2624
all 2625
all 2626
all 2627
all 2628
spec 620 433 815
spec 2629 137 2630
spec 2614 122 2631
spec 2589 5 2632
spec 2563 1 2633
spec 2537 17 2634
mp 2518 2635 815
mp 2501 2636 815
mp 648 815 815
intro 2638
intro 2639
mp 2509 2637 2640
intro 2641
dne 2642
subst 2506 5 17 2643 815
intro 2644
mp 593 815 815
mp 2493 2646 815
intro 2647
mp 2501 2645 2648
mp 599 815 2649
intro 2650
gen 2651
mp 2495 815 2652
intro 2653
dne 2654
intro 2655
mp 2496 815 815
intro 2657
intro 2658
mp 2498 815 2659
intro 2660
dne 2661
mp 2496 2656 2662
intro 2663
mp 657 815 815
intro 2665
intro 2666
mp 2498 815 2667
intro 2668
dne 2669
mp 657 2664 2670
intro 2671
imp 647 1911
imp 653 2499
imp 2674 89
imp 2673 2675
mp 2674 815 815
intro 2677
intro 2678
mp 2676 815 2679
intro 2680
dne 2681
mp 653 2682 815
mp 2499 2672 2683
intro 2684
mp 538 815 815
intro 2686
intro 2687
mp 540 815 2688
intro 2689
dne 2690
mp 538 2685 2691
intro 2692
mp 535 815 815
intro 2694
intro 2695
mp 540 815 2696
intro 2697
dne 2698
mp 535 2693 2699
intro 2700
mp 541 2701 815
mp 2492 815 2702
intro 2703
gen 2704
mp 543 2488 2705
intro 2706
dne 2707
intro 2708
intro 2709
intro 2710
gen 2711
gen 2712
gen 2713
gen 2714
mp 628 2481 2715
intro 2716
= 433 203
imp 2718 89
all 2719
spec 265 137 815
= 260 272
imp 2722 89
all 2723
imp 2724 89
= 260 567
imp 2726 89
all 2727
imp 2728 89
= 568 5
imp 2730 89
all 2731
imp 2732 89
imp 2733 264
imp 2729 2734
imp 118 264
imp 340 2736
all 2737
spec 135 51 815
spec 2738 178 2739
spec 2735 137 2740
imp 112 270
spec 185 0 815
spec 2742 17 2743
mp 1844 2744 1851
mp 2725 2741 2745
intro 2646
intro 2747
mp 598 815 2748
intro 2749
dne 2750
mp 593 2746 2751
mp 1887 2721 2752
= 137 17
imp 609 89
imp 2754 2755
imp 2756 89
= 568 6
imp 2758 89
all 2759
imp 2760 89
* 203 137
+ 2762 122
= 2763 725
imp 2764 89
imp 2761 2765
imp 2766 89
* 203 17
+ 2768 5
= 2769 725
imp 2770 89
imp 183 2771
imp 2772 89
= 123 433
imp 2774 89
all 2775
imp 2776 89
+ 433 1
= 2778 122
imp 2779 89
all 2780
imp 2781 89
+ 725 1
= 2783 5
imp 2784 89
all 2785
imp 2786 89
= 8 725
imp 2788 89
all 2789
imp 2790 89
= 433 1
imp 2791 2792
imp 2787 2793
spec 224 137 815
spec 2794 17 2795
= 589 178
imp 2797 89
all 2798
imp 2799 89
* 6 122
+ 2801 17
= 2802 1096
+ 58 137
= 2804 1096
imp 2805 1789
imp 2803 2806
imp 2800 2807
= 568 272
imp 2809 89
all 2810
imp 2811 89
* 178 5
+ 2813 122
= 2814 1118
* 178 1
+ 2816 433
= 2817 1118
imp 2818 214
imp 2815 2819
imp 2812 2820
all 2821
+ 569 1
= 2823 567
imp 2824 89
all 2825
imp 2826 89
* 272 5
+ 2828 137
= 2829 2590
+ 277 17
= 2831 2590
imp 2832 214
imp 2830 2833
imp 2827 2834
all 2835
all 2836
= 575 2615
= 578 2615
imp 2839 214
imp 2838 2840
imp 573 2841
all 2842
all 2843
all 2844
v n11
= 575 2846
= 578 2846
imp 2848 214
imp 2847 2849
imp 573 2850
all 2851
all 2852
all 2853
all 2854
spec 587 725 815
spec 2855 1 2856
spec 2845 5 2857
spec 2837 122 2858
spec 2822 17 2859
spec 2808 137 2860
mp 183 2861 815
mp 2770 2862 815
mp 2764 2863 815
mp 2782 2796 2864
= 2823 178
imp 2866 89
all 2867
imp 2868 89
* 6 433
+ 2870 137
= 2871 1096
+ 58 17
= 2873 1096
imp 2874 2791
imp 2872 2875
imp 2869 2876
s 725
+ 2878 1
= 2879 272
imp 2880 89
all 2881
imp 2882 89
+ 2813 433
= 2884 1118
+ 2816 122
= 2886 1118
imp 2887 214
imp 2885 2888
imp 2883 2889
all 2890
s 1096
+ 2892 1
= 2893 567
imp 2894 89
all 2895
imp 2896 89
+ 2828 725
= 2898 2590
imp 2899 2833
imp 2897 2900
all 2901
all 2902
spec 2845 122 2857
spec 2903 5 2904
spec 2891 137 2905
spec 2877 17 2906
mp 2761 2907 815
mp 2764 2908 815
mp 2770 2909 815
mp 2777 2865 2910
mp 2754 815 2911
+ 2762 5
= 2763 2913
+ 1 137
= 2915 42
imp 2916 2754
+ 1 433
= 2918 13
imp 2919 2557
all 2920
spec 46 122 815
spec 2921 5 2922
spec 2917 2762 2923
= 2871 1
= 1096 1
= 2802 2873
refl 137
law 2928
subst 2318 137 17 2911 2929
refl 2769
law 2931
subst 2927 17 137 2930 2932
= 1 2802
subst 2934 2769 725 815 2932
subst 2926 2769 2913 2933 2935
subst 2925 725 2913 2936 815
mp 2914 2924 2937
mp 609 2912 2938
intro 2939
intro 2940
mp 2770 815 815
intro 2942
intro 2943
mp 2772 815 2944
intro 2945
dne 2946
mp 2770 2941 2947
intro 2948
mp 183 815 815
intro 2950
intro 2951
mp 2772 815 2952
intro 2953
dne 2954
mp 183 2949 2955
intro 2956
+ 859 17
= 2958 1096
imp 2959 89
imp 1826 2960
imp 2961 89
subst 2962 433 203 815 815
mp 2773 2957 2963
intro 2964
mp 2764 815 815
intro 2966
intro 2967
mp 2766 815 2968
intro 2969
dne 2970
mp 2764 2965 2971
intro 2972
mp 2761 815 815
intro 2974
intro 2975
mp 2766 815 2976
intro 2977
dne 2978
mp 2761 2973 2979
intro 2980
= 2823 5
imp 2982 89
all 2983
imp 2984 89
+ 1434 137
= 2986 1096
imp 2987 89
imp 2985 2988
imp 2989 89
subst 2990 433 203 815 815
mp 2767 2981 2991
mp 2757 815 2992
intro 2993
gen 2994
mp 2720 2753 2995
intro 2996
dne 2997
intro 2998
intro 2999
gen 3000
gen 3001
gen 3002
gen 3003
gen 3004
gen 3005
mp 621 2717 3006
intro 3007
* 569 17
+ 3009 137
s 3010
+ 3011 1
= 3012 3010
imp 3013 89
all 3014
imp 3015 89
spec 191 575 815
* 569 5
+ 3018 122
+ 3019 1
= 3020 3010
imp 3021 89
all 3022
imp 3023 89
= 3012 3019
imp 3025 89
all 3026
imp 3027 89
* 2878 122
+ 3029 433
s 3030
+ 3031 1
* 2878 17
+ 3033 137
= 3032 3034
imp 3035 89
all 3036
imp 3037 89
+ 3034 1
= 3039 5
imp 3040 89
all 3041
imp 3042 89
= 3032 5
imp 3044 89
all 3045
imp 3046 89
imp 3043 3047
imp 3038 3048
* 2892 137
+ 3050 725
s 3051
+ 3052 1
= 3053 17
imp 3054 89
all 3055
imp 3056 89
= 3053 5
imp 3058 89
all 3059
imp 3060 89
imp 118 3061
imp 3057 3062
all 3063
s 575
spec 135 3065 815
spec 3064 578 3066
spec 3049 575 3067
+ 3009 569
+ 3069 1
= 3070 3019
imp 3071 89
all 3072
imp 3073 89
= 3012 3069
imp 3075 89
all 3076
imp 3077 89
+ 3029 2878
= 3032 3079
imp 3080 89
all 3081
imp 3082 89
+ 3079 1
= 3084 5
imp 3085 89
all 3086
imp 3087 89
imp 3088 3047
imp 3083 3089
+ 574 567
spec 3064 3091 3066
spec 3090 578 3092
+ 3009 567
+ 3094 1
= 3095 3069
imp 3096 89
all 3097
imp 3098 89
= 3012 3094
imp 3100 89
all 3101
imp 3102 89
+ 3029 569
= 3032 3104
imp 3105 89
all 3106
imp 3107 89
+ 3104 1
= 3109 5
imp 3110 89
all 3111
imp 3112 89
imp 3113 3047
imp 3108 3114
+ 574 272
spec 3064 3116 3066
spec 3115 3091 3117
= 3065 3116
= 3011 1
imp 3120 3047
spec 120 3065 815
spec 3121 3116 3122
= 1 3094
addS 574 122
law 3125
refl 3116
law 3127
subst 3124 3116 3065 3126 3128
mp 3119 3123 3129
mp 3103 3118 3130
+ 3009 1
= 3132 3009
imp 3133 89
all 3134
imp 3135 89
+ 3029 1
= 3137 3029
imp 3138 89
all 3139
imp 3140 89
+ 3029 5
= 3109 3142
imp 3143 89
all 3144
imp 3145 89
imp 2985 3146
imp 3141 3147
+ 3050 1
= 3149 3050
imp 3150 89
all 3151
imp 3152 89
+ 3050 17
+ 3154 1
+ 3050 5
= 3155 3156
imp 3157 89
all 3158
imp 3159 89
imp 118 3160
imp 3153 3161
all 3162
s 1118
* 3164 433
+ 3165 1
= 3166 122
imp 3167 89
all 3168
imp 3169 89
+ 3165 17
+ 3171 1
= 3172 145
imp 3173 89
all 3174
imp 3175 89
imp 118 3176
imp 3170 3177
all 3178
all 3179
spec 154 574 815
spec 3180 574 3181
spec 3163 272 3182
spec 3148 567 3183
spec 107 574 815
mp 3136 3184 3185
mp 573 3186 815
mp 3099 3131 3187
mp 3078 3093 3188
+ 3018 1
= 3190 3019
imp 3191 89
all 3192
imp 3193 89
= 3070 3018
imp 3195 89
all 3196
imp 3197 89
= 3084 3033
imp 3199 89
all 3200
imp 3201 89
+ 3033 1
= 3203 5
imp 3204 89
all 3205
imp 3206 89
imp 3207 3088
imp 3202 3208
+ 3050 2892
+ 3210 1
= 3211 17
imp 3212 89
all 3213
imp 3214 89
= 3211 5
imp 3216 89
all 3217
imp 3218 89
imp 118 3219
imp 3215 3220
all 3221
spec 135 3091 815
spec 3222 577 3223
spec 3209 578 3224
* 569 178
+ 3226 1
= 3227 3018
imp 3228 89
all 3229
imp 3230 89
= 3070 3226
imp 3232 89
all 3233
imp 3234 89
* 2878 272
= 3084 3236
imp 3237 89
all 3238
imp 3239 89
+ 3236 1
= 3241 5
imp 3242 89
all 3243
imp 3244 89
imp 3245 3088
imp 3240 3246
* 567 6
spec 3222 3248 3223
spec 3247 577 3249
= 3091 3248
= 3069 1
imp 3252 3088
spec 120 3091 815
spec 3253 3248 3254
= 1 3226
mulS 567 5
law 3257
refl 3248
law 3259
subst 3256 3248 3091 3258 3260
mp 3251 3255 3261
mp 3235 3250 3262
= 2823 569
imp 3264 89
all 3265
imp 3266 89
= 2879 2878
imp 3268 89
all 3269
imp 3270 89
* 2878 5
= 3241 3272
imp 3273 89
all 3274
imp 3275 89
imp 1826 3276
imp 3271 3277
= 2893 2892
imp 3279 89
all 3280
imp 3281 89
* 2892 17
+ 3283 1
* 2892 5
= 3284 3285
imp 3286 89
all 3287
imp 3288 89
imp 118 3289
imp 3282 3290
all 3291
+ 3164 1
= 3293 122
imp 3294 89
all 3295
imp 3296 89
* 3164 17
+ 3298 1
= 3299 158
imp 3300 89
all 3301
imp 3302 89
imp 118 3303
imp 3297 3304
all 3305
all 3306
spec 167 567 815
spec 3307 567 3308
spec 3292 6 3309
spec 3278 1 3310
spec 107 567 815
mp 3267 3311 3312
mp 196 3313 815
mp 3231 3263 3314
mp 3198 3225 3315
= 578 578
spec 3192 17 815
refl 578
law 3319
mp 3317 3318 3320
intro 3321
mp 3194 3316 3322
mp 3074 3189 3323
mp 3028 3068 3324
= 578 575
= 3019 1
imp 3327 3043
spec 120 578 815
spec 3328 575 3329
= 1 3010
refl 575
law 3332
subst 3331 575 433 815 3333
subst 3327 433 575 3334 815
mp 3326 3330 3335
mp 3024 3325 3336
mp 3016 3017 3337
intro 3338
imp 214 89
spec 565 1 815
spec 564 5 3341
mp 3340 3342 815
mp 196 3339 3343
intro 3344
dne 3345
intro 3346
intro 3347
intro 3348
gen 3349
gen 3350
gen 3351
gen 3352
gen 3353
gen 3354
mp 588 3008 3355
intro 3356
imp 1764 89
spec 220 1 815
spec 219 5 3359
imp 131 89
= 8 122
imp 3362 89
all 3363
imp 3364 89
imp 3361 3365
spec 216 5 815
spec 3366 1 3367
mp 210 3368 815
mp 214 3360 3369
imp 610 131
spec 120 5 815
spec 3371 1 3372
refl 1
law 3374
subst 1764 1 5 815 3375
mp 114 3373 3376
mp 118 815 3377
intro 3378
mp 3358 3370 3379
intro 3380
gen 3381
gen 3382
mp 566 3357 3383
intro 3384
= 295 137
imp 3386 89
imp 294 3387
imp 3388 89
imp 3389 89
all 3390
imp 3391 89
imp 3392 89
all 3393
imp 3394 89
imp 264 3395
spec 307 5 815
spec 3396 1 3397
spec 1848 1 1849
spec 112 1 815
mp 112 3399 3400
subst 201 0 1 815 1854
mp 201 815 3402
intro 3403
mp 1846 3401 3404
mp 264 3398 3405
imp 2207 89
imp 647 201
imp 608 89
all 3409
imp 3410 89
imp 653 3411
imp 3412 89
imp 3408 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
spec 3416 5 815
imp 541 2416
imp 608 2317
all 3421
imp 2426 2344
all 3423
all 3424
spec 552 122 815
spec 3425 17 3426
spec 3422 5 3427
spec 3420 1 3428
mp 299 3429 815
mp 548 3419 3430
intro 3431
mp 3418 815 3432
intro 3433
gen 3434
mp 301 815 3435
intro 3436
dne 3437
mp 3407 815 3438
intro 3439
gen 3440
mp 304 3406 3441
intro 3442
dne 3443
mp 561 815 3444
intro 3445
= 0 0
imp 201 3447
* 5 0
+ 3449 1
= 3450 17
imp 3451 89
imp 344 3452
imp 3453 89
imp 3454 89
all 3455
imp 3456 89
imp 264 3457
imp 3458 89
imp 3448 3459
imp 3460 89
spec 559 0 815
intro 1854
mp 3448 815 3463
imp 264 1846
spec 199 0 815
spec 3465 1 3466
mp 264 3467 815
subst 1764 1 0 815 3375
mp 1845 3468 3469
intro 3470
dne 3471
intro 3472
mp 3458 3464 3473
intro 3474
mp 3461 3462 3475
intro 3476
mp 561 815 3477
intro 3478
mp 202 3446 3479
intro 3480
dne 3481
gen 3482
gen 3483
mp 563 3385 3484
intro 3485
spec 3465 17 3466
= 260 178
imp 3488 89
all 3489
imp 3490 89
imp 196 264
imp 3491 3492
spec 2738 203 2739
spec 3493 17 3494
spec 2742 1 2743
mp 112 3496 3400
mp 270 3495 3497
mp 298 815 1862
intro 3499
dne 3500
mp 294 3498 3501
mp 315 3487 3502
refl 17
law 3504
subst 310 17 0 815 3505
mp 1839 3503 3506
intro 3507
dne 3508
intro 3509
mp 531 815 3510
spec 542 1 815
mp 299 3512 815
intro 3513
intro 3514
mp 545 3511 3515
intro 3516
intro 3517
gen 3518
gen 3519
gen 3520
gen 3521
mp 553 3486 3522
intro 3523
+ 122 69
+ 0 70
= 3525 3526
imp 3527 89
all 3528
imp 3529 89
imp 3530 89
all 3531
imp 3532 89
spec 431 1 815
spec 430 5 3534
+ 137 69
= 3536 3526
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
+ 137 70
= 3525 3544
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
+ 137 158
+ 433 316
= 3552 3553
imp 3554 89
all 3555
imp 3556 89
imp 3557 89
all 3558
imp 3559 89
+ 433 158
+ 17 316
= 3561 3562
imp 3563 89
all 3564
imp 3565 89
imp 3566 89
all 3567
imp 3568 89
= 3552 3562
imp 3570 89
all 3571
imp 3572 89
imp 3573 89
all 3574
imp 3575 89
imp 3569 3576
imp 3560 3577
+ 433 467
= 3579 479
imp 3580 89
all 3581
imp 3582 89
imp 3583 89
all 3584
imp 3585 89
= 3579 470
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 477 3593
imp 3586 3594
all 3595
spec 465 1 815
spec 464 5 3597
spec 3596 17 3598
spec 3578 0 3599
+ 122 70
= 3536 3601
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
= 417 3553
imp 3609 89
all 3610
imp 3611 89
imp 3612 89
all 3613
imp 3614 89
imp 3569 3615
spec 489 1 815
spec 488 17 3617
spec 3616 5 3618
= 70 433
imp 3620 89
all 3621
imp 3622 89
+ 433 1266
+ 17 1921
= 3624 3625
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
imp 3632 3569
imp 3623 3633
= 316 725
imp 3635 89
all 3636
imp 3637 89
+ 122 2085
+ 17 1964
= 3639 3640
imp 3641 89
all 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 477
imp 3638 3648
all 3649
spec 499 1 815
spec 498 122 3651
spec 3650 17 3652
spec 3634 5 3653
mp 513 815 815
intro 3655
intro 3656
mp 515 815 3657
intro 3658
dne 3659
mp 372 815 815
intro 3661
intro 3662
mp 512 3660 3663
intro 3664
dne 3665
mp 372 3654 3666
mp 444 3667 815
mp 3608 3619 3668
mp 3551 3600 3669
spec 502 1 815
spec 501 17 3671
mp 368 815 815
intro 3673
intro 3674
mp 515 815 3675
intro 3676
dne 3677
mp 368 3672 3678
mp 3543 3670 3679
mp 3533 3535 3680
mp 249 815 3681
mp 372 815 3666
imp 729 368
imp 507 3684
all 3685
imp 3686 89
imp 3623 3687
imp 3688 89
imp 3689 89
imp 995 3690
mp 3689 815 815
intro 3692
intro 3693
mp 3691 815 3694
intro 3695
dne 3696
mp 3686 815 815
intro 3698
intro 3699
mp 3688 3697 3700
intro 3701
dne 3702
spec 3685 1 3703
+ 433 69
= 3705 3526
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
spec 430 122 3534
= 3705 3544
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
+ 725 158
= 3721 3553
imp 3722 89
all 3723
imp 3724 89
imp 3725 89
all 3726
imp 3727 89
= 3721 3562
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
all 3733
imp 3734 89
imp 3569 3735
imp 3728 3736
+ 1096 467
= 3738 479
imp 3739 89
all 3740
imp 3741 89
imp 3742 89
all 3743
imp 3744 89
= 3738 470
imp 3746 89
all 3747
imp 3748 89
imp 3749 89
all 3750
imp 3751 89
imp 477 3752
imp 3745 3753
all 3754
spec 464 122 3597
spec 3755 17 3756
spec 3737 0 3757
+ 433 70
= 3536 3759
imp 3760 89
all 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
spec 3616 122 3618
= 70 725
imp 3768 89
all 3769
imp 3770 89
= 2086 3640
imp 3772 89
all 3773
imp 3774 89
imp 3775 89
all 3776
imp 3777 89
imp 3778 3569
imp 3771 3779
= 316 1096
imp 3781 89
all 3782
imp 3783 89
+ 122 2106
+ 17 2108
= 3785 3786
imp 3787 89
all 3788
imp 3789 89
imp 3790 89
all 3791
imp 3792 89
imp 3793 477
imp 3784 3794
all 3795
spec 498 137 3651
spec 3796 17 3797
spec 3780 122 3798
mp 507 3799 815
+ 137 1921
= 3624 3801
imp 3802 89
all 3803
imp 3804 89
imp 3805 89
all 3806
imp 3807 89
+ 725 2085
= 3809 3640
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
+ 17 2085
+ 725 1964
= 3817 3818
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3816 3825
+ 17 2106
= 3827 2109
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 3793 3834
all 3835
spec 489 137 815
spec 3836 122 3837
spec 3826 17 3838
mp 3808 3839 815
mp 2082 3800 3840
mp 3766 3767 3841
mp 3720 3758 3842
mp 368 3672 815
mp 3543 3843 3844
mp 3712 3713 3845
mp 372 3704 3846
mp 507 3847 815
intro 3848
intro 3849
gen 3850
mp 518 3683 3851
intro 3852
mp 521 3682 3853
intro 3854
intro 3855
intro 3856
gen 3857
gen 3858
gen 3859
gen 3860
mp 530 3524 3861
intro 3862
+ 0 469
= 468 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
all 3869
imp 3870 89
+ 17 2241
= 3872 418
imp 3873 89
all 3874
imp 3875 89
spec 3869 0 815
+ 5 2234
= 3878 3526
spec 3874 1 815
= 3872 1
= 158 1
+ 0 158
= 1 3883
= 3883 1
+ 0 977
spec 3 977 815
= 3883 2
refl 3526
law 3889
subst 3888 70 977 981 3890
subst 3885 3886 977 3887 3891
subst 3884 3526 977 3892 3890
subst 3882 977 3526 3893 981
subst 980 70 5 815 983
subst 610 70 3526 3894 3895
+ 5 0
add0 5
law 3898
= 3872 25
refl 3878
law 3901
subst 3900 2234 0 2250 3902
subst 3881 3897 5 3899 3903
subst 3881 5 3526 3896 3904
mp 3879 3880 3905
intro 3906
mp 3876 3877 3907
intro 3908
mp 3871 815 3909
intro 3910
gen 3911
mp 428 815 3912
intro 3913
dne 3914
intro 3915
gen 3916
gen 3917
mp 503 3863 3918
intro 3919
+ 122 1921
= 2074 3921
imp 3922 89
all 3923
imp 3924 89
imp 3925 89
all 3926
imp 3927 89
+ 137 1964
= 2086 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
+ 725 2106
+ 433 2108
= 3937 3938
imp 3939 89
all 3940
imp 3941 89
imp 3942 89
all 3943
imp 3944 89
* 1096 536
+ 433 3946
= 3947 3929
imp 3948 89
all 3949
imp 3950 89
spec 3943 69 815
* 725 69
+ 137 3953
* 725 70
+ 122 3955
= 3954 3956
spec 3949 70 815
= 3947 1
* 1264 5
+ 137 3960
* 1096 122
* 3962 17
+ 433 3963
= 3964 1
+ 433 1264
= 3966 1
= 2074 1
+ 122 1265
* 3962 5
+ 137 3970
= 3971 1
* 17 725
* 1 3973
+ 3974 122
* 1096 158
+ 137 3976
= 1 3977
= 3977 1
+ 122 3974
= 138 2915
spec 15 122 815
spec 3981 3974 3982
= 3977 138
= 3976 1
* 725 977
* 1096 1135
= 3987 1
* 1 1264
* 5 3962
= 3990 59
* 1 1096
= 1964 3992
spec 66 725 815
spec 3993 17 3994
refl 3989
law 3996
subst 3991 1264 3973 3995 3997
* 1 725
* 3999 17
* 5 1096
* 4001 1
* 5 1964
= 4002 4003
spec 85 725 1552
spec 4004 17 4005
* 1921 17
* 2085 122
= 4008 859
spec 3993 1 3994
refl 4007
law 4011
subst 4009 1921 3999 4010 4012
= 1 4008
* 2085 1
* 1096 59
= 4015 4016
* 2106 1
* 1118 59
= 4018 4019
all 4020
spec 86 725 815
spec 4021 1 4022
spec 4017 17 4023
subst 4014 4007 3986 4024 4012
subst 3988 4007 4000 4013 4025
subst 3988 4000 3989 4006 4026
subst 3988 3989 3974 3998 4027
= 3976 1964
refl 3955
law 4030
subst 4029 70 977 981 4031
subst 3985 3986 3974 4028 4032
refl 3956
law 4034
subst 3984 3955 3974 4033 4035
subst 3979 3980 3975 3983 4036
subst 3978 3956 3975 4037 4035
= 3971 138
= 3970 1
* 3973 1
* 122 1096
* 4042 5
= 4043 1
* 17 3999
* 122 4001
= 4046 1
* 977 725
spec 1578 725 1579
* 70 725
* 158 1096
= 4051 3992
refl 4050
law 4053
subst 4052 70 977 981 4054
= 1 4051
spec 1453 725 1589
subst 4056 4050 4045 4057 4054
subst 4047 4050 4048 4055 4058
subst 4047 4048 3974 4049 4059
* 17 1921
* 122 2085
= 4062 316
refl 4061
law 4064
subst 4063 1921 3999 4010 4065
* 4042 1
* 122 1964
= 4067 4068
spec 1587 725 1588
spec 4069 1 4070
subst 4044 4061 4045 4066 4071
subst 4044 4045 3974 4060 4072
= 3970 64
refl 1265
law 4075
subst 4074 1264 3973 3995 4076
subst 4040 4041 3974 4073 4077
refl 3969
law 4079
subst 4039 1265 3974 4078 4080
subst 3972 3980 3975 3983 4081
subst 3972 3975 3956 4038 4082
+ 137 64
= 2074 4084
= 1 3962
refl 1264
law 4087
subst 4086 1264 433 815 4088
refl 437
law 4090
subst 4085 433 1264 4089 4091
subst 3968 3969 3956 4083 4092
subst 3967 437 3956 4093 815
+ 433 977
= 3964 4095
refl 3961
law 4097
subst 4096 1264 433 815 4098
subst 3965 435 3956 4094 4099
* 5 3973
+ 4101 137
= 1 3964
+ 137 4101
= 2778 2918
spec 15 137 815
spec 4105 4101 4106
= 3964 2778
= 3963 1
* 3973 5
* 4042 17
= 4111 1
* 5 725
* 17 4113
* 17 1096
* 122 4115
= 4116 1
* 858 725
= 1571 1594
spec 1454 17 1455
spec 4119 725 4120
* 69 725
* 536 1096
= 4123 3992
refl 4122
law 4125
subst 4124 69 858 862 4126
= 1 4123
= 702 1529
spec 1587 5 1588
spec 4129 725 4130
subst 4128 4122 4114 4131 4126
subst 4117 4122 4118 4127 4132
subst 4117 4118 4101 4121 4133
* 17 1266
* 1096 17
* 122 4136
= 4137 316
spec 3993 5 3994
refl 4135
law 4140
subst 4138 1266 4113 4139 4141
spec 4069 5 4070
subst 4112 4135 4114 4142 4143
subst 4112 4114 4101 4134 4144
= 3963 977
refl 3960
law 4147
subst 4146 1264 3973 3995 4148
subst 4109 4110 4101 4145 4149
subst 4108 3960 4101 4150 4098
subst 3965 4104 4102 4107 4151
subst 4103 3961 4102 4152 4098
= 3947 2778
= 3946 1
* 725 858
* 1096 749
= 4157 1
* 5 1264
* 17 3962
= 4160 70
refl 4159
law 4162
subst 4161 1264 3973 3995 4163
* 4113 17
* 4115 1
* 17 1964
= 4166 4167
spec 1454 725 1455
spec 4168 17 4169
* 1266 17
* 4136 122
= 4172 859
refl 4171
law 4174
subst 4173 1266 4113 4139 4175
= 1 4172
* 4136 1
* 1096 70
= 4178 4179
spec 4021 5 4022
spec 4180 17 4181
subst 4177 4171 4156 4182 4175
subst 4158 4171 4165 4176 4183
subst 4158 4165 4159 4170 4184
subst 4158 4159 4101 4164 4185
= 3946 1964
refl 3953
law 4188
subst 4187 69 858 862 4189
subst 4155 4156 4101 4186 4190
refl 3954
law 4192
subst 4154 3953 4101 4191 4193
subst 3959 4104 4102 4107 4194
subst 3959 4102 3961 4153 4195
subst 3959 3961 3956 4100 4196
mp 3957 3958 4197
intro 4198
mp 3951 3952 4199
intro 4200
mp 3945 815 4201
intro 4202
gen 4203
mp 440 815 4204
intro 4205
dne 4206
mp 3936 815 4207
intro 4208
gen 4209
mp 443 815 4210
intro 4211
dne 4212
mp 3928 815 4213
intro 4214
gen 4215
mp 493 815 4216
intro 4217
dne 4218
intro 4219
intro 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 500 3920 4225
intro 4226
spec 2080 1 815
= 470 468
spec 2068 5 815
+ 137 1257
= 1 4231
refl 468
law 4233
subst 4232 468 470 815 4234
mp 4229 4230 4235
intro 4236
mp 2070 4228 4237
intro 4238
mp 2082 815 4239
intro 4240
gen 4241
mp 473 815 4242
intro 4243
dne 4244
mp 2073 815 4245
intro 4246
gen 4247
mp 476 815 4248
intro 4249
dne 4250
intro 4251
gen 4252
gen 4253
gen 4254
mp 490 4227 4255
intro 4256
= 3624 3921
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
= 3809 3929
imp 4265 89
all 4266
imp 4267 89
imp 4268 89
all 4269
imp 4270 89
+ 1096 2106
= 4272 3938
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
all 4277
imp 4278 89
* 2590 5
+ 1118 4280
* 2590 1
+ 725 4282
= 4281 4283
imp 4284 89
all 4285
imp 4286 89
imp 4287 89
all 4288
imp 4289 89
* 1118 143
+ 1096 4291
= 4292 3938
imp 4293 89
all 4294
imp 4295 89
spec 4288 145 815
* 1096 145
+ 725 4298
* 1096 25
+ 137 4300
= 4299 4301
spec 4294 25 815
= 4292 1
+ 725 3962
+ 4305 2085
* 1118 137
+ 1096 4307
* 1118 17
+ 4308 4309
= 4310 1
+ 433 4136
+ 4312 2085
+ 725 2595
+ 4314 4309
= 4315 1
+ 2086 4136
+ 725 4309
+ 4318 2595
= 4319 1
+ 3929 4136
+ 433 2106
+ 4322 2595
= 4323 1
+ 4115 137
+ 3992 4325
* 1118 145
+ 433 4327
= 1 4328
= 4328 1
+ 3992 4115
+ 137 4331
* 5 1118
* 122 1118
+ 4333 4334
+ 433 4335
= 4336 1
+ 137 4115
+ 3992 4338
+ 433 4334
+ 4333 4340
+ 4333 1
= 4341 4342
spec 4105 4115 4106
refl 4339
law 4345
subst 4343 4338 4325 4344 4346
+ 433 4342
+ 4333 2778
= 4348 4349
+ 725 8
+ 5 2783
= 4351 4352
all 4353
spec 34 137 815
spec 4354 3992 4355
spec 4350 4115 4356
subst 4337 4339 4326 4347 4357
= 4328 2778
= 4327 1
* 1096 42
+ 5 122
* 1118 4362
= 4363 1
+ 1964 4136
+ 2106 2595
= 4366 1
+ 3992 4136
+ 4333 2595
= 4369 4342
* 1 1118
= 2108 4371
spec 66 1096 815
spec 4372 17 4373
refl 4368
law 4375
subst 4370 4136 4115 4374 4376
+ 1 2595
= 4366 4378
spec 4372 1 4373
refl 4365
law 4381
subst 4379 1964 3992 4380 4382
subst 4367 4368 4331 4377 4383
* 1118 8
+ 2106 2108
= 4385 4386
* 2590 8
+ 4280 4282
= 4388 4389
all 4390
spec 74 1096 815
spec 4391 1 4392
spec 4387 17 4393
subst 4364 4365 4331 4384 4394
= 4327 2108
+ 1 122
= 123 4397
spec 15 17 815
spec 4398 1 4399
refl 4300
law 4401
subst 4396 25 42 4400 4402
subst 4360 4361 4331 4395 4403
refl 4301
law 4405
subst 4359 4300 4331 4404 4406
subst 4330 4332 4326 4358 4407
subst 4329 4301 4326 4408 4406
+ 3992 137
+ 4410 4115
+ 4333 433
+ 4412 4334
= 4413 1
+ 4412 1
= 4415 4349
* 17 2590
+ 4417 5
+ 4418 1
+ 4417 8
= 4419 4420
all 4421
spec 23 3992 815
spec 4422 137 4423
spec 4416 4115 4424
subst 4414 4339 4326 4347 4425
+ 4410 4136
+ 4412 2595
= 4428 4415
refl 4427
law 4430
subst 4429 4136 4115 4374 4431
= 4323 4378
= 4322 1
+ 137 3992
spec 4105 3992 4106
= 4322 2778
refl 3929
law 4438
subst 4437 1964 3992 4380 4439
subst 4434 4435 4410 4436 4440
refl 4321
law 4442
subst 4433 3929 4410 4441 4443
subst 4324 4427 4411 4432 4444
subst 4324 4411 4326 4426 4445
subst 4324 4326 4301 4409 4446
= 4319 4378
refl 4317
law 4449
subst 4448 2086 3929 815 4450
subst 4320 4321 4301 4447 4451
+ 4115 433
+ 4001 4453
= 1 4319
+ 4001 433
+ 4456 4115
* 17 1118
+ 4458 725
+ 4459 4334
= 4460 1
+ 433 4115
+ 4001 4462
+ 725 4334
+ 4458 4464
+ 4458 1
= 4465 4466
+ 1 725
= 2783 4468
spec 15 433 815
spec 4469 4115 4470
refl 4463
law 4472
subst 4467 4462 4453 4471 4473
+ 4459 1
+ 4458 2783
= 4475 4476
* 122 2590
+ 4478 5
+ 4479 1
+ 4478 8
= 4480 4481
all 4482
spec 23 4001 815
spec 4483 433 4484
spec 4477 4115 4485
subst 4461 4463 4454 4474 4486
+ 4456 4136
+ 4459 2595
= 4489 4475
refl 4488
law 4491
subst 4490 4136 4115 4374 4492
= 4318 1
+ 433 4001
spec 4469 4001 4470
= 4318 2783
spec 4372 5 4373
refl 2086
law 4499
subst 4497 2085 4001 4498 4500
subst 4494 4495 4456 4496 4501
subst 4448 2086 4456 4502 4450
subst 4320 4488 4457 4493 4503
subst 4320 4457 4454 4487 4504
subst 4455 4317 4454 4505 4450
+ 4453 4001
+ 4334 725
+ 4508 4458
= 4509 1
+ 4115 4456
+ 4334 4466
+ 4334 1
+ 4458 4513
= 4512 4514
* 137 2590
+ 4516 8
+ 4516 1
+ 5 4518
= 4517 4519
all 4520
spec 34 4115 815
spec 4521 4001 4522
spec 4515 433 4523
+ 4115 4495
+ 725 4458
+ 4334 4526
= 4527 4513
refl 4525
law 4529
subst 4528 4495 4456 4496 4530
+ 4508 1
+ 4334 2783
= 4532 4533
+ 4516 5
+ 4535 1
= 4536 4517
all 4537
spec 23 4115 815
spec 4538 433 4539
spec 4534 4001 4540
subst 4510 4525 4511 4531 4541
subst 4510 4511 4454 4524 4542
+ 4453 2085
+ 4508 4309
= 4545 4532
refl 4544
law 4547
subst 4546 2085 4001 4498 4548
+ 1 4309
= 4315 4550
= 4314 1
= 4314 2783
refl 4312
law 4554
subst 4553 4136 4115 4374 4555
subst 4552 4462 4453 4471 4556
refl 4313
law 4558
subst 4551 4312 4453 4557 4559
subst 4316 4544 4507 4549 4560
subst 4316 4507 4454 4543 4561
subst 4316 4454 4317 4506 4562
subst 4316 4317 4301 4452 4563
= 4310 4550
refl 4306
law 4566
subst 4565 4305 4312 815 4567
subst 4311 4313 4301 4564 4568
+ 4042 725
+ 4001 4570
= 1 4310
+ 4570 4001
* 137 1118
+ 4574 1096
+ 4575 4458
= 4576 1
+ 4001 725
+ 4042 4578
+ 4574 4466
+ 4574 1
+ 4458 4581
= 4580 4582
* 433 2590
+ 4584 8
+ 4584 1
+ 5 4586
= 4585 4587
all 4588
spec 34 4042 815
spec 4589 4001 4590
spec 4583 725 4591
+ 725 4001
+ 4042 4593
+ 1096 4458
+ 4574 4595
= 4596 4581
+ 1096 1
+ 1 1096
= 4598 4599
spec 15 725 815
spec 4600 4001 4601
refl 4594
law 4603
subst 4597 4593 4578 4602 4604
+ 4575 1
+ 4574 4598
= 4606 4607
+ 4584 5
+ 4609 1
= 4610 4585
all 4611
spec 23 4042 815
spec 4612 725 4613
spec 4608 4001 4614
subst 4577 4594 4579 4605 4615
subst 4577 4579 4571 4592 4616
+ 4570 2085
+ 4575 4309
= 4619 4606
refl 4618
law 4621
subst 4620 2085 4001 4498 4622
= 4308 1
+ 725 4042
spec 4600 4042 4601
= 4308 4598
spec 4372 122 4373
refl 4305
law 4629
subst 4627 3962 4042 4628 4630
subst 4624 4625 4570 4626 4631
subst 4565 4305 4570 4632 4567
subst 4311 4618 4573 4623 4633
subst 4311 4573 4571 4617 4634
subst 4572 4306 4571 4635 4567
+ 4001 4042
+ 725 4637
+ 4458 4574
+ 1096 4639
= 4640 1
+ 4001 4625
+ 1096 4574
+ 4458 4643
= 4644 4466
refl 4642
law 4646
subst 4645 4625 4570 4626 4647
+ 1096 4466
+ 4458 4598
= 4649 4650
+ 1118 8
+ 1118 1
+ 5 4653
= 4652 4654
all 4655
spec 34 725 815
spec 4656 4001 4657
spec 4651 4042 4658
subst 4641 4642 4571 4648 4659
= 4292 4598
= 4291 1
* 1096 4362
+ 17 137
* 1118 4664
= 4665 1
+ 2085 3962
+ 4309 4307
= 4668 1
+ 4001 3962
+ 4458 4307
= 4671 4466
refl 4670
law 4673
subst 4672 3962 4042 4628 4674
+ 1 4307
= 4668 4676
refl 4667
law 4678
subst 4677 2085 4001 4498 4679
subst 4669 4670 4637 4675 4680
* 1118 25
+ 4309 2108
= 4682 4683
spec 4391 5 4392
spec 4684 122 4685
subst 4666 4667 4637 4681 4686
= 4291 2108
spec 3981 5 3982
refl 4298
law 4690
subst 4688 145 4362 4689 4691
subst 4662 4663 4637 4687 4692
refl 4299
law 4694
subst 4661 4298 4637 4693 4695
subst 4304 4638 4571 4660 4696
subst 4304 4571 4306 4636 4697
subst 4304 4306 4301 4569 4698
mp 4302 4303 4699
intro 4700
mp 4296 4297 4701
intro 4702
mp 4290 815 4703
intro 4704
gen 4705
mp 3932 815 4706
intro 4707
dne 4708
mp 4279 815 4709
intro 4710
gen 4711
mp 3935 815 4712
intro 4713
dne 4714
mp 4271 815 4715
intro 4716
gen 4717
mp 440 815 4718
intro 4719
dne 4720
mp 4264 815 4721
intro 4722
gen 4723
mp 443 815 4724
intro 4725
dne 4726
intro 4727
intro 4728
gen 4729
gen 4730
gen 4731
gen 4732
mp 466 4257 4733
intro 4734
+ 122 156
= 469 4736
imp 4737 89
all 4738
imp 4739 89
= 469 156
imp 4741 89
all 4742
imp 4743 89
+ 137 5
= 436 4745
imp 4746 89
all 4747
imp 4748 89
= 436 137
imp 4750 89
all 4751
imp 4752 89
imp 4749 4753
imp 1200 4754
= 1921 5
imp 4756 89
all 4757
imp 4758 89
= 1921 18
imp 4760 89
all 4761
imp 4762 89
= 1921 17
imp 4764 89
all 4765
imp 4766 89
imp 4763 4767
imp 4759 4768
all 4769
spec 415 122 815
spec 4770 17 4771
spec 4755 158 4772
= 158 158
spec 4742 5 815
refl 158
law 4776
mp 4774 4775 4777
intro 4778
mp 4744 4773 4779
= 316 417
spec 4738 1 815
= 467 1
= 1 4736
refl 417
law 4785
subst 4784 417 418 815 4786
+ 0 467
= 1 4788
= 4788 1
+ 0 859
spec 3 859 815
= 4788 2
refl 418
law 4794
subst 4793 316 859 1558 4795
subst 4790 4791 859 4792 4796
subst 4789 418 859 4797 4795
subst 4783 859 418 4798 1558
subst 4783 418 417 4787 4799
mp 4781 4782 4800
intro 4801
mp 4740 4780 4802
mp 494 815 4803
intro 4804
gen 4805
mp 421 815 4806
intro 4807
dne 4808
mp 398 815 4809
intro 4810
gen 4811
mp 424 815 4812
intro 4813
dne 4814
intro 4815
gen 4816
gen 4817
mp 432 4735 4818
intro 4819
+ 5 17
= 316 4821
imp 4822 89
all 4823
imp 4824 89
= 469 18
imp 4826 89
all 4827
imp 4828 89
imp 4829 1190
imp 1630 4830
= 436 18
imp 4832 89
all 4833
imp 4834 89
imp 4835 1200
imp 1196 4836
all 4837
spec 410 17 815
spec 4838 1 4839
spec 4831 5 4840
mp 406 4841 815
spec 2378 1 2379
subst 1190 8 13 4843 815
mp 4825 4842 4844
intro 4845
intro 4846
gen 4847
gen 4848
gen 4849
mp 416 4820 4850
intro 4851
+ 122 17
= 469 4853
imp 4854 89
all 4855
+ 137 122
+ 4857 1
= 4858 137
imp 4859 89
all 4860
imp 4861 89
spec 102 137 815
subst 4759 0 17 3506 4863
intro 4864
= 123 0
imp 4866 89
all 4867
imp 4868 89
spec 244 17 815
+ 122 137
+ 4871 1
+ 0 137
= 4872 4873
imp 4874 89
all 4875
imp 4876 89
+ 4745 1
+ 0 5
= 4878 4879
imp 4880 89
all 4881
imp 4882 89
= 138 0
imp 4884 89
all 4885
imp 4886 89
imp 4883 4887
+ 433 5
+ 4889 1
= 4890 18
imp 4891 89
all 4892
imp 4893 89
= 2778 17
imp 4895 89
all 4896
imp 4897 89
imp 4894 4898
all 4899
spec 176 17 815
spec 4900 0 4901
spec 4888 122 4902
= 4858 4873
imp 4904 89
all 4905
imp 4906 89
= 4872 4857
imp 4908 89
all 4909
imp 4910 89
+ 137 433
+ 4912 1
+ 433 137
= 4913 4914
imp 4915 89
all 4916
imp 4917 89
+ 4914 1
= 4919 5
imp 4920 89
all 4921
imp 4922 89
= 4913 5
imp 4924 89
all 4925
imp 4926 89
imp 4923 4927
imp 4918 4928
+ 0 122
+ 433 725
+ 4931 1
= 4932 17
imp 4933 89
all 4934
imp 4935 89
= 4932 5
imp 4937 89
all 4938
imp 4939 89
imp 118 4940
imp 4936 4941
all 4942
+ 17 122
spec 135 4944 815
spec 4943 4853 4945
spec 4929 4930 4946
= 4944 4853
= 4871 1
imp 4949 4927
spec 120 4944 815
spec 4950 4853 4951
= 1 4857
spec 3981 17 3982
refl 4853
law 4955
subst 4953 4853 4944 4954 4956
mp 4948 4952 4957
mp 4911 4947 4958
= 138 4873
imp 4960 89
all 4961
imp 4962 89
= 4919 433
imp 4964 89
all 4965
imp 4966 89
= 2778 5
imp 4968 89
all 4969
imp 4970 89
imp 4971 4923
imp 4967 4972
+ 725 433
+ 4974 1
= 4975 17
imp 4976 89
all 4977
imp 4978 89
= 4975 5
imp 4980 89
all 4981
imp 4982 89
imp 118 4983
imp 4979 4984
all 4985
spec 135 4853 815
spec 4986 122 4987
spec 4973 4930 4988
mp 4862 4989 815
= 122 4930
= 137 1
imp 4992 4971
spec 120 122 815
spec 4993 4930 4994
= 1 4873
spec 3 122 815
refl 4930
law 4998
subst 4996 4930 122 4997 4999
mp 4991 4995 5000
mp 4963 4990 5001
mp 4907 4959 5002
mp 4877 4903 5003
mp 4869 4870 5004
mp 309 4865 5005
intro 5006
= 2528 137
imp 5008 89
all 5009
imp 5010 89
= 4858 434
imp 5012 89
all 5013
imp 5014 89
= 4919 1264
imp 5016 89
all 5017
imp 5018 89
+ 1264 1
= 5020 5
imp 5021 89
all 5022
imp 5023 89
imp 5024 4923
imp 5019 5025
spec 4986 469 4987
spec 5026 122 5027
= 4853 469
= 4857 1
imp 5030 4923
spec 120 4853 815
spec 5031 469 5032
= 1 434
refl 469
law 5035
subst 5034 469 4853 815 5036
mp 5029 5033 5037
mp 5015 5028 5038
= 2306 137
imp 5040 89
all 5041
imp 5042 89
= 2528 1257
imp 5044 89
all 5045
imp 5046 89
* 725 122
= 5020 5048
imp 5049 89
all 5050
imp 5051 89
+ 5048 1
= 5053 5
imp 5054 89
all 5055
imp 5056 89
imp 5057 5024
imp 5052 5058
+ 3962 1
= 5060 17
imp 5061 89
all 5062
imp 5063 89
= 5060 5
imp 5065 89
all 5066
imp 5067 89
imp 118 5068
imp 5064 5069
all 5070
spec 135 469 815
spec 5071 467 5072
spec 5059 122 5073
= 2778 433
imp 5075 89
all 5076
imp 5077 89
= 2783 725
imp 5079 89
all 5080
imp 5081 89
= 5020 1266
imp 5083 89
all 5084
imp 5085 89
imp 118 5086
imp 5082 5087
= 4598 1096
imp 5089 89
all 5090
imp 5091 89
+ 4136 1
= 5093 2085
imp 5094 89
all 5095
imp 5096 89
imp 118 5097
imp 5092 5098
all 5099
= 4653 122
imp 5101 89
all 5102
imp 5103 89
+ 4309 1
= 5105 158
imp 5106 89
all 5107
imp 5108 89
imp 118 5109
imp 5104 5110
all 5111
all 5112
spec 167 137 815
spec 5113 137 5114
spec 5100 1 5115
spec 5088 5 5116
spec 107 137 815
mp 5078 5117 5118
mp 214 5119 3369
mp 5047 5074 5120
= 467 122
= 1257 1
imp 5123 5057
spec 120 467 815
spec 5124 122 5125
mp 5122 5126 815
mp 5043 5121 5127
mp 5011 5039 5128
mp 4862 5007 5129
mp 1634 815 5130
intro 5131
= 1921 137
imp 5133 89
all 5134
imp 5135 89
spec 5134 1 815
= 2066 4857
+ 1 1266
= 5139 2915
= 1266 137
imp 5140 5141
+ 1 4136
= 5143 13
= 4136 5
imp 5144 5145
all 5146
spec 46 436 815
spec 5147 122 5148
spec 5142 137 5149
= 3624 1
+ 1257 436
+ 5048 1266
= 5153 1
* 433 25
* 725 145
= 5156 1
= 5156 1921
refl 5155
law 5159
subst 5158 25 5 815 5160
subst 5157 434 4857 815 5161
= 1 5156
* 725 123
+ 5048 1921
= 5164 5165
* 1096 8
+ 2085 1964
= 5167 5168
all 5169
spec 74 433 815
spec 5170 17 5171
spec 5166 1 5172
subst 5163 5155 5152 5173 5160
subst 5154 5155 4857 5162 5174
= 3624 5139
= 1 5048
refl 1257
law 5178
subst 5177 1257 137 815 5179
refl 2066
law 5181
subst 5176 137 1257 5180 5182
subst 5151 5152 4857 5175 5183
mp 5138 5150 5184
mp 1631 5137 5185
intro 5186
mp 5136 815 5187
intro 5188
gen 5189
mp 117 815 5190
intro 5191
dne 5192
mp 1634 815 5193
intro 5194
mp 210 5132 5195
intro 5196
dne 5197
mp 1634 815 5198
intro 5199
gen 5200
mp 4856 815 5201
intro 5202
dne 5203
mp 1630 815 5204
intro 5205
gen 5206
mp 397 815 5207
intro 5208
dne 5209
intro 5210
intro 5211
gen 5212
gen 5213
gen 5214
mp 411 4852 5215
intro 5216
mp 378 815 815
intro 5218
intro 5219
mp 380 815 5220
intro 5221
dne 5222
mp 249 815 815
intro 5224
intro 5225
mp 377 5223 5226
intro 5227
dne 5228
mp 249 815 5229
mp 380 815 3675
intro 5231
dne 5232
mp 368 815 5233
imp 372 368
imp 507 5235
all 5236
imp 5237 89
imp 874 5238
imp 5239 89
imp 5240 89
imp 995 5241
mp 5240 815 815
intro 5243
intro 5244
mp 5242 815 5245
intro 5246
dne 5247
mp 5237 815 815
intro 5249
intro 5250
mp 5239 5248 5251
intro 5252
dne 5253
spec 5236 1 5254
mp 372 5255 815
mp 368 5256 815
intro 5257
intro 5258
gen 5259
mp 384 5234 5260
intro 5261
mp 387 5230 5262
intro 5263
intro 5264
gen 5265
gen 5266
gen 5267
mp 394 5217 5268
intro 5269
+ 17 51
+ 5271 1
+ 5 51
= 5272 5273
imp 5274 89
all 5275
imp 5276 89
= 4878 18
imp 5278 89
all 5279
imp 5280 89
= 138 17
imp 5282 89
all 5283
imp 5284 89
imp 5281 5285
all 5286
spec 176 5 815
spec 5287 1 5288
spec 174 51 5289
= 179 5273
imp 5291 89
all 5292
imp 5293 89
= 5272 178
imp 5295 89
all 5296
imp 5297 89
+ 122 51
+ 5299 1
= 5300 272
imp 5301 89
all 5302
imp 5303 89
= 5300 5
imp 5305 89
all 5306
imp 5307 89
imp 1826 5308
imp 5304 5309
+ 1 51
+ 137 51
+ 5312 1
= 5313 17
imp 5314 89
all 5315
imp 5316 89
= 5313 5
imp 5318 89
all 5319
imp 5320 89
imp 118 5321
imp 5317 5322
all 5323
spec 135 5273 815
spec 5324 6 5325
spec 5310 5311 5326
= 5273 6
= 5271 1
imp 5329 5308
spec 120 5273 815
spec 5330 6 5331
+ 51 5
= 1 178
= 178 1
spec 2378 51 2379
= 1 5271
s 3897
+ 17 0
s 5339
= 5340 203
refl 5338
law 5342
subst 5341 3897 5 3899 5343
addS 5 0
law 5345
subst 5329 5338 6 5344 5346
refl 5273
law 5348
subst 5337 5273 6 5347 5349
subst 5335 5273 5333 5336 5350
refl 6
law 5352
subst 5334 6 5333 5351 5353
subst 5329 5333 6 5354 5336
mp 5328 5332 5355
mp 5298 5327 5356
= 7 5273
imp 5358 89
all 5359
imp 5360 89
imp 196 1826
imp 2800 5362
= 568 17
imp 5364 89
all 5365
imp 5366 89
imp 118 2733
imp 5367 5368
all 5369
spec 135 6 815
spec 5370 203 5371
spec 5363 5311 5372
mp 183 5373 815
= 203 5311
= 6 1
imp 5376 196
spec 120 203 815
spec 5377 5311 5378
= 1 5273
spec 15 1 815
spec 14 51 5381
refl 5311
law 5383
subst 5380 5311 260 5382 5384
= 5273 1
+ 1 0
s 5387
= 5338 203
add0 1
law 5390
refl 5388
law 5392
subst 5389 5387 1 5391 5393
addS 1 0
law 5395
subst 5386 5388 203 5394 5396
subst 5380 5311 203 5397 5384
subst 5376 5311 260 5382 5398
subst 5376 260 5311 5385 5399
mp 5375 5379 5400
mp 5361 5374 5401
mp 5294 5357 5402
mp 5277 5290 5403
intro 5404
gen 5405
gen 5406
mp 364 5270 5407
intro 5408
imp 328 89
all 5410
imp 5411 89
imp 2298 89
all 5413
imp 5414 89
spec 5413 1 815
imp 541 2298
imp 608 2330
all 5418
imp 2426 2357
all 5420
all 5421
spec 332 122 815
spec 5422 17 5423
spec 5419 5 5424
spec 5417 1 5425
mp 299 5426 815
mp 328 5416 5427
intro 5428
mp 5415 815 5429
intro 5430
gen 5431
mp 301 815 5432
intro 5433
dne 5434
mp 5412 815 5435
intro 5436
gen 5437
mp 304 3406 5438
intro 5439
dne 5440
mp 359 815 5441
intro 5442
= 5 5
imp 201 5444
+ 59 17
= 5446 17
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
imp 196 5451
imp 5452 89
imp 264 5453
imp 5454 89
imp 5445 5455
imp 5456 89
spec 357 5 815
intro 1379
mp 5445 815 5459
mp 5454 5460 3473
intro 5461
mp 5457 5458 5462
intro 5463
mp 359 815 5464
intro 5465
mp 202 5443 5466
intro 5467
dne 5468
gen 5469
gen 5470
mp 361 5409 5471
intro 5472
mp 311 815 3510
mp 294 815 3501
spec 319 5 815
mp 298 815 2441
intro 5477
dne 5478
mp 296 5476 5479
intro 5480
mp 321 5475 5481
intro 5482
intro 5483
mp 325 5474 5484
intro 5485
intro 5486
gen 5487
gen 5488
gen 5489
gen 5490
mp 333 5473 5491
intro 5492
spec 265 1 815
mp 264 5494 815
imp 2201 89
all 5496
imp 5497 89
imp 2214 89
all 5499
imp 5500 89
subst 335 5 203 815 1379
= 7 178
imp 5503 89
all 5504
imp 5505 89
+ 2816 5
= 5507 137
imp 5508 89
all 5509
imp 5510 89
imp 5511 89
imp 5506 5512
imp 5513 89
imp 5514 89
all 5515
spec 289 1 815
spec 288 17 5517
+ 2828 1
= 5519 433
imp 5520 89
imp 1806 5521
imp 5522 89
imp 5523 89
all 5524
imp 5525 89
imp 5526 89
all 5527
imp 5528 89
= 7 569
imp 5530 89
all 5531
imp 5532 89
+ 574 1
= 5534 725
imp 5535 89
imp 5533 5536
imp 5537 89
imp 5538 89
all 5539
imp 5540 89
imp 5541 89
all 5542
imp 5543 89
spec 5542 1 815
= 179 272
imp 5546 89
all 5547
imp 5548 89
imp 5549 5509
imp 5550 89
spec 5524 5 815
mp 5549 815 815
mp 5508 5553 815
intro 5554
mp 5551 5552 5555
intro 5556
mp 5526 5545 5557
intro 5558
mp 5544 815 5559
intro 5560
gen 5561
mp 5510 815 5562
intro 5563
dne 5564
intro 5565
mp 5511 815 815
intro 5567
intro 5568
mp 5513 815 5569
intro 5570
dne 5571
mp 5511 5566 5572
intro 5573
mp 5506 815 815
intro 5575
intro 5576
mp 5513 815 5577
intro 5578
dne 5579
mp 5506 5574 5580
intro 5581
mp 5514 5582 815
mp 5529 815 5583
intro 5584
gen 5585
mp 5516 5518 5586
intro 5587
dne 5588
subst 5501 203 5 5502 5589
mp 5498 815 5590
intro 5591
gen 5592
mp 206 5495 5593
intro 5594
dne 5595
intro 5596
gen 5597
gen 5598
mp 308 5493 5599
intro 5600
= 278 178
imp 5602 89
all 5603
imp 5604 89
imp 5605 89
imp 276 5606
imp 5607 89
imp 5608 89
all 5609
imp 5610 89
imp 288 5611
all 5612
= 5507 0
imp 5614 89
all 5615
imp 5616 89
imp 5617 89
imp 5506 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
ind 288
+ 58 0
= 5625 0
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 270 5630
imp 5631 89
spec 5621 0 815
spec 270 1 815
mp 270 815 5634
* 203 0
+ 5636 0
= 5637 0
spec 5627 0 815
* 6 0
+ 5640 0
= 5641 1
mul0 203
law 5643
add0 5636
law 5645
subst 5642 5636 0 5644 5646
mp 5638 5639 5647
intro 5648
mp 5629 5635 5649
intro 5650
mp 5632 5633 5651
intro 5652
mp 5623 5624 5653
+ 577 5
= 5655 272
imp 5656 89
all 5657
imp 5658 89
imp 5659 89
imp 1806 5660
imp 5661 89
imp 5662 89
all 5663
imp 5664 89
mp 282 815 815
intro 5666
intro 5667
mp 284 815 5668
intro 5669
dne 5670
* 569 1
+ 5672 5
= 5673 567
imp 5674 89
all 5675
imp 5676 89
imp 5677 89
imp 5533 5678
imp 5679 89
imp 5680 89
all 5681
imp 5682 89
= 6 272
imp 5684 89
s 178
+ 5686 1
= 5687 567
imp 5688 89
all 5689
imp 5690 89
+ 577 178
= 5692 272
imp 5693 89
all 5694
imp 5695 89
imp 5696 89
imp 5691 5697
imp 5698 89
spec 5681 6 815
= 179 567
imp 5701 89
all 5702
imp 5703 89
imp 5335 89
s 272
+ 5706 1
= 5707 5
imp 5708 89
all 5709
imp 5710 89
imp 5705 5711
imp 1826 5712
spec 220 6 815
spec 5713 272 5714
mp 5704 5715 815
mp 5685 5716 815
mp 5691 815 5717
+ 277 6
= 5719 178
spec 5694 1 815
+ 574 178
= 5722 1
s 278
+ 574 17
s 5725
= 5726 203
refl 5724
law 5728
subst 5727 278 17 815 5729
addS 277 5
law 5731
subst 5723 5724 178 5730 5732
mp 5720 5721 5733
intro 5734
mp 5696 5718 5735
intro 5736
mp 5699 5700 5737
intro 5738
mp 5683 815 5739
intro 5740
+ 577 0
= 5742 272
imp 5743 89
all 5744
imp 5745 89
imp 5746 89
imp 2729 5747
imp 5748 89
spec 5681 0 815
spec 270 122 815
mp 2729 815 5751
* 272 203
+ 5753 0
= 5754 178
spec 5744 203 815
+ 3248 0
= 5757 1
+ 277 272
= 3091 1
+ 64 1
+ 64 178
= 5761 5762
= 1 567
subst 5334 6 272 815 5353
refl 272
law 5766
subst 5764 272 6 5765 5767
+ 58 6
refl 5769
law 5770
subst 5763 6 272 5768 5771
subst 5760 5719 178 5733 5772
mulS 272 1
law 5774
add0 5753
law 5776
subst 5758 5753 5759 5775 5777
subst 5758 5759 178 5773 5778
mp 5755 5756 5779
intro 5780
mp 5746 5752 5781
intro 5782
mp 5749 5750 5783
intro 5784
mp 5683 815 5785
intro 5786
mp 5685 5741 5787
intro 5788
dne 5789
mp 5683 815 5790
intro 5791
gen 5792
mp 281 5671 5793
intro 5794
dne 5795
intro 5796
mp 276 815 815
intro 5798
intro 5799
mp 284 815 5800
intro 5801
dne 5802
mp 276 5797 5803
mp 5665 815 5804
intro 5805
gen 5806
mp 287 815 5807
intro 5808
dne 5809
intro 5810
gen 5811
mp 5613 5654 5812
gen 5813
mp 290 5601 5814
intro 5815
gen 3497
mp 271 5816 5817
intro 5818
spec 208 1 815
mp 202 5820 3471
intro 5821
gen 5822
mp 266 5819 5823
intro 5824
mp 102 815 1386
spec 92 1 815
mp 92 815 5827
intro 815
intro 5829
gen 5830
mp 252 5828 5831
intro 5832
mp 255 5826 5833
intro 5834
gen 5835
mp 259 5825 5836
intro 5837
spec 224 1 815
spec 223 0 5839
mp 243 5840 815
mp 112 5841 3400
intro 5842
gen 5843
mp 245 5838 5844
intro 5845
imp 127 89
= 231 230
= 123 137
imp 5849 89
all 5850
imp 5851 89
= 230 1413
imp 5853 1882
imp 5852 5854
= 1413 231
imp 5856 609
imp 5285 5857
all 5858
spec 236 5 815
spec 5859 17 5860
spec 5855 1 5861
imp 1816 89
imp 5863 1789
spec 216 17 815
spec 5864 5 5865
mp 5847 5866 815
mp 687 5862 5867
* 122 6
= 1 5869
refl 230
law 5871
subst 5870 230 231 815 5872
mp 5848 5868 5873
subst 335 5 17 5874 1379
mp 37 815 5875
intro 5876
= 1413 230
= 122 17
imp 5878 5879
imp 142 5880
* 137 203
= 5882 231
imp 5883 2533
imp 4898 5884
all 5885
spec 236 17 815
spec 5886 5 5887
spec 5881 1 5888
mp 127 5889 815
mp 232 5890 815
mp 37 815 5891
intro 5892
mp 5847 5877 5893
intro 5894
dne 5895
intro 5896
gen 5897
gen 5898
gen 5899
mp 240 5846 5900
intro 5901
* 1 6
= 5903 0
= 137 138
+ 137 0
= 1 5906
refl 2245
law 5908
subst 5907 2245 122 2247 5909
subst 5905 0 1 3469 5910
subst 4992 123 17 815 5911
intro 5912
= 5761 0
+ 858 1
= 5915 0
imp 5916 201
spec 228 64 815
spec 5917 1 5918
+ 858 5
= 5920 1
* 5 178
= 1 5922
mulS 1 5
law 5924
refl 5903
law 5926
subst 5923 5903 5761 5925 5927
subst 5921 5903 0 815 5928
mp 5914 5919 5929
mp 201 5913 5930
intro 5931
+ 5869 5903
+ 5869 0
= 5933 5934
+ 1 5922
= 5936 5387
= 5922 0
imp 5937 5938
* 17 272
+ 1 5940
= 5941 13
= 5940 5
imp 5942 5943
all 5944
spec 46 5903 815
spec 5945 0 5946
spec 5939 5869 5947
* 137 178
+ 5949 5922
= 5950 1
* 123 6
* 4745 178
= 5953 1
* 17 6
* 122 178
= 5956 1
+ 5949 0
= 1 5958
add0 5869
law 5960
refl 5934
law 5962
subst 5959 5934 5869 5961 5963
= 1 5949
refl 5869
law 5966
subst 5965 5869 5955 815 5967
subst 5957 5869 5934 5964 5968
* 1 178
= 5953 5970
refl 5952
law 5972
subst 5971 123 17 815 5973
subst 5954 5955 5934 5969 5974
+ 1135 122
+ 64 5976
+ 1 5977
= 1 5953
* 4397 5333
+ 5 137
+ 51 17
* 5981 5982
= 5983 1
+ 1 64
+ 5985 5976
+ 5 858
+ 5987 1
+ 5 5915
= 5988 5989
spec 23 1 815
spec 22 64 5991
spec 5990 5976 5992
* 1 5333
* 122 5333
+ 5994 5995
* 5 5982
* 137 5982
+ 5997 5998
= 5999 1
+ 5985 5995
+ 5987 5998
= 6002 5988
= 5998 1
+ 122 1135
spec 3981 1135 3982
* 122 51
+ 6007 158
+ 925 156
= 6009 1
+ 122 158
+ 137 156
= 6012 138
refl 6011
law 6014
subst 6013 158 1135 1463 6015
+ 1 156
= 6009 6017
spec 53 122 815
refl 6008
law 6020
subst 6018 6007 122 6019 6021
subst 6010 6011 6005 6016 6022
* 137 260
+ 925 469
= 6024 6025
* 433 8
+ 434 436
= 6027 6028
all 6029
spec 74 122 815
spec 6030 51 6031
spec 6026 5 6032
subst 6004 6008 6005 6023 6033
subst 6004 6005 5976 6006 6034
refl 6001
law 6036
subst 6003 5995 5976 6035 6037
+ 1 5998
= 5999 6039
= 5997 1
+ 52 64
* 5 51
+ 6043 858
+ 1 858
= 6044 6045
spec 53 1 815
refl 6042
law 6048
subst 6046 52 1 6047 6049
* 5 260
+ 6043 59
= 6051 6052
spec 74 1 815
spec 73 51 6054
spec 6053 5 6055
subst 6041 6042 5985 6050 6056
refl 5996
law 6058
subst 6040 5994 5985 6057 6059
subst 6000 6001 5986 6038 6060
* 5981 1
+ 59 469
= 6062 6063
spec 80 1 815
spec 79 122 6065
spec 6064 5333 6066
subst 5984 5996 5986 6061 6067
subst 5984 5986 5978 5993 6068
* 4397 6
* 5981 178
= 6071 6062
refl 6070
law 6073
subst 6072 6 5333 5351 6074
spec 3981 1 3982
subst 5971 123 4397 6076 5973
subst 5954 6070 5980 6075 6077
subst 5954 5980 5978 6069 6078
subst 5979 5952 5978 6079 5973
+ 5976 5985
+ 744 137
+ 6082 5987
= 6083 1
+ 64 122
+ 1 6085
+ 1135 6086
+ 858 137
+ 5 6088
+ 744 6089
= 6090 1
+ 1135 6085
+ 1 6092
+ 744 6088
+ 5 6094
= 6095 8
+ 744 5915
+ 744 1
+ 858 6098
= 6097 6099
+ 1091 8
+ 1091 1
+ 5 6102
= 6101 6103
all 6104
spec 34 1135 815
spec 6105 64 6106
spec 6100 122 6107
refl 6093
law 6109
subst 6096 6092 5977 6108 6110
+ 744 8
+ 5 6098
= 6112 6113
spec 6105 1 6106
spec 6114 6085 6115
subst 6091 6093 5978 6111 6116
+ 122 5985
+ 1135 6118
+ 137 5987
+ 744 6120
= 6121 6098
= 6120 1
+ 122 64
+ 1 6124
+ 137 858
+ 5 6126
= 6127 8
spec 3981 64 3982
refl 6125
law 6130
subst 6128 6124 6085 6129 6131
+ 137 8
+ 5 138
= 6133 6134
+ 433 8
+ 5 2778
= 6136 6137
all 6138
spec 34 122 815
spec 6139 1 6140
spec 6135 64 6141
subst 6123 6125 6086 6132 6142
refl 6119
law 6144
subst 6122 6118 6086 6143 6145
+ 6082 1
+ 744 138
= 6147 6148
+ 1091 5
+ 6150 1
= 6151 6101
all 6152
spec 23 1135 815
spec 6153 122 6154
spec 6149 5985 6155
subst 6084 6119 6087 6146 6156
subst 6084 6087 5978 6117 6157
+ 5976 5903
+ 6082 5922
= 6160 6147
= 5922 1
= 5922 59
subst 6163 6 5333 5351 5927
subst 6162 5994 5985 6057 6164
refl 6159
law 6166
subst 6161 5903 5985 6165 6167
= 5950 5936
= 5949 1
= 5949 469
subst 6171 6 5333 5351 5967
subst 6170 5995 5976 6035 6172
refl 5933
law 6174
subst 6169 5869 5976 6173 6175
subst 5951 6159 6081 6168 6176
subst 5951 6081 5978 6158 6177
subst 5951 5978 5952 6080 6178
subst 5951 5952 5934 5975 6179
mp 5935 5948 6180
mp 5904 5932 6181
mp 5879 815 6182
intro 6183
gen 6184
mp 126 815 6185
intro 6186
dne 6187
intro 6188
intro 6189
gen 6190
gen 6191
gen 6192
mp 237 5902 6193
intro 6194
+ 5 203
= 6196 0
= 203 0
imp 6197 6198
imp 227 6199
all 6200
= 5387 0
imp 6202 3447
ind 227
mp 6203 6204 3463
= 9 0
nz 8
law 6207
s 18
= 6209 1
+ 17 6
= 1 6211
addS 5 1
law 6213
refl 6196
law 6215
subst 6212 6196 9 6214 6216
subst 6210 6196 0 815 6217
mp 6206 6208 6218
intro 6219
dne 6220
intro 6221
intro 6222
gen 6223
mp 6201 6205 6224
gen 6225
mp 229 6195 6226
intro 6227
= 179 17
imp 6229 89
all 6230
imp 6231 89
spec 191 5 815
spec 5370 1 5371
spec 1828 5 6234
imp 611 1826
imp 131 6236
spec 220 5 815
spec 6237 1 6238
mp 118 6239 815
mp 197 6240 815
mp 196 6235 6241
mp 214 6242 815
mp 6232 6233 6243
intro 6244
dne 6245
intro 6246
intro 6247
gen 6248
gen 6249
mp 225 6228 6250
intro 6251
mp 202 5820 815
= 568 122
imp 6254 89
all 6255
imp 6256 89
spec 6255 1 815
+ 567 5
= 6259 1
= 1 143
refl 145
law 6262
subst 6261 145 17 815 6263
subst 310 17 145 6264 3505
= 6259 138
+ 51 4397
+ 122 203
+ 137 6
= 1 6269
= 6269 1
+ 122 260
+ 137 5333
= 6273 1
+ 51 123
+ 51 4745
= 6276 260
refl 6275
law 6278
subst 6277 123 4397 6076 6279
+ 137 260
+ 51 138
= 6281 6282
spec 6139 51 6140
spec 6283 1 6284
subst 6274 6275 6267 6280 6285
= 6269 138
refl 6268
law 6288
subst 6287 203 260 5399 6289
subst 6271 6272 6267 6286 6290
subst 6270 6268 6267 6291 6289
+ 51 122
+ 6293 1
+ 51 137
+ 6295 5
= 6296 1
+ 6295 1
= 6298 6282
+ 5333 1
+ 51 8
= 6300 6301
all 6302
spec 23 51 815
spec 6303 122 6304
spec 6299 1 6305
subst 6297 6275 6267 6280 6306
= 6259 13
= 567 1
spec 3981 51 3982
= 1 5312
= 5312 1
s 2245
s 5906
= 6314 203
refl 6313
law 6316
subst 6315 2245 122 2247 6317
addS 122 0
law 6319
subst 6312 6313 272 6318 6320
refl 5299
law 6322
subst 6311 5299 272 6321 6323
subst 6309 5299 6293 6310 6324
refl 589
law 6326
subst 6308 272 6293 6325 6327
subst 6260 6294 6267 6307 6328
subst 6260 6267 6268 6292 6329
subst 6266 203 5 5502 6330
subst 6260 145 17 6265 6331
mp 1819 6258 6332
intro 6333
mp 6257 815 6334
intro 6335
gen 6336
mp 206 6253 6337
intro 6338
dne 6339
mp 1822 815 6340
intro 6341
= 122 123
= 1 2245
add0 17
law 6345
refl 5339
law 6347
subst 6344 5339 17 6346 6348
subst 6343 0 1 3469 6349
subst 2507 25 5 815 6350
mp 37 815 6351
intro 6352
dne 6353
mp 1822 815 6354
intro 6355
mp 202 6342 6356
intro 6357
dne 6358
mp 1822 815 6359
intro 6360
gen 6361
mp 117 815 6362
intro 6363
dne 6364
intro 6365
intro 6366
gen 6367
gen 6368
mp 221 6252 6369
intro 6370
imp 196 89
= 8 178
imp 6373 89
all 6374
imp 6375 89
imp 6372 6376
all 6377
imp 216 6378
all 6379
imp 112 89
imp 6381 243
all 6382
ind 216
mp 112 815 3400
intro 6385
dne 6386
intro 6387
gen 6388
mp 6383 6384 6389
= 8 567
imp 6391 89
all 6392
imp 6393 89
spec 185 1 815
spec 184 17 6395
spec 5864 1 815
imp 1816 2761
spec 185 17 815
spec 6398 1 6399
mp 131 6400 815
subst 2733 203 5 5502 6401
mp 1822 815 6402
intro 6403
mp 3361 6397 6404
mp 3365 6396 6405
subst 6394 203 5 5502 6406
mp 1717 815 6407
intro 6408
gen 6409
mp 206 6253 6410
intro 6411
dne 6412
mp 6376 815 6413
intro 6414
= 8 272
imp 6416 89
all 6417
imp 6418 89
spec 112 6 815
subst 6419 0 1 3469 6420
mp 6376 815 6421
intro 6422
mp 202 6415 6423
intro 6424
dne 6425
intro 6426
gen 6427
intro 6428
gen 6429
mp 6380 6390 6430
mp 217 6371 6431
intro 6432
imp 6198 89
= 6 203
imp 6435 89
all 6436
imp 6437 89
imp 6434 6438
imp 208 6439
all 6440
imp 3447 89
= 0 203
imp 6443 89
all 6444
imp 6445 89
imp 6442 6446
ind 208
mp 3447 815 1854
intro 6449
dne 6450
intro 6451
mp 6447 6448 6452
= 203 203
spec 6436 1 815
refl 203
law 6456
mp 6454 6455 6457
intro 6458
intro 6459
intro 6460
gen 6461
mp 6441 6453 6462
mp 209 6433 6463
intro 6464
mp 196 6235 815
spec 120 1 815
spec 119 5 6467
subst 335 5 1 815 1379
mp 1764 6468 6469
mp 214 6466 6470
mp 6232 6233 6471
intro 6472
intro 6473
gen 6474
gen 6475
mp 200 6465 6476
intro 6477
nz 1
law 6479
= 6196 3897
+ 1 6
= 6482 5387
= 6 0
imp 6483 6484
+ 1 178
= 6486 13
= 178 5
imp 6487 6488
all 6489
spec 46 203 815
spec 6490 0 6491
spec 6485 5 6492
= 6211 1
+ 178 5
= 6495 1
= 1 5339
refl 3897
law 6498
subst 6497 3897 5 3899 6499
subst 6496 5 3897 6500 815
+ 51 13
= 1 6495
+ 5982 5
= 6504 1
+ 51 18
= 6506 260
refl 6301
law 6508
subst 6507 8 13 4843 6509
+ 5982 1
+ 51 25
= 6511 6512
spec 6303 5 6304
spec 6513 1 6514
subst 6505 6301 6502 6510 6515
= 6495 13
refl 7
law 6518
subst 6517 6 5333 5351 6519
subst 6496 6300 6502 6516 6520
subst 6503 7 6502 6521 6519
+ 5 260
+ 17 5333
= 6524 1
+ 17 260
= 6526 6512
+ 122 8
+ 5 123
= 6528 6529
all 6530
spec 34 5 815
spec 6531 51 6532
spec 6527 1 6533
subst 6525 6301 6502 6510 6534
= 6211 25
subst 6536 203 260 5399 6216
subst 6494 6523 6502 6535 6537
subst 6494 6502 7 6522 6538
subst 6494 7 3897 6501 6539
mp 6481 6493 6540
mp 6198 6480 6541
mp 89 815 6542
intro 6543
gen 6544
mp 189 815 6545
intro 6546
dne 6547
intro 6548
gen 6549
mp 192 6478 6550
intro 6551
spec 2798 1 815
+ 272 5
= 6554 203
= 1 145
refl 25
law 6557
subst 6556 25 5 815 6558
subst 335 5 25 6559 1379
= 6554 1
+ 51 42
s 25
s 145
= 1 6564
= 6564 1
+ 42 51
+ 4362 51
= 6568 1
+ 1 5982
= 6523 6301
spec 34 1 815
spec 33 51 6572
spec 6571 17 6573
+ 1 5271
+ 5 5299
= 6576 8
spec 4398 51 4399
refl 6575
law 6579
subst 6577 5271 5982 6578 6580
+ 4362 1
= 6582 6529
spec 22 17 5991
spec 6583 51 6584
subst 6569 6575 6570 6581 6585
subst 6569 6570 6562 6574 6586
s 42
= 1 6568
+ 42 0
s 6590
+ 4362 0
s 6592
= 6593 203
add0 42
law 6595
refl 6591
law 6597
subst 6594 6590 42 6596 6598
addS 42 0
law 6600
subst 6569 6591 6588 6599 6601
refl 6567
law 6603
subst 6589 6567 6588 6602 6604
= 6564 203
refl 6563
law 6607
subst 6606 25 42 4400 6608
subst 6566 6588 6567 6605 6609
subst 6566 6567 6562 6587 6610
subst 6565 6563 6562 6611 6608
+ 6293 5
= 6613 1
+ 51 145
= 6615 260
refl 6512
law 6617
subst 6616 25 42 4400 6618
= 6294 6275
spec 6303 17 6304
spec 6620 1 6621
subst 6614 6512 6562 6619 6622
= 6554 13
= 272 1
= 1 5299
= 5299 1
= 6313 203
refl 5340
law 6629
subst 6628 5339 17 6346 6630
addS 17 0
law 6632
subst 6627 5340 178 6631 6633
refl 5271
law 6635
subst 6626 5271 178 6634 6636
subst 6625 5271 5982 6578 6637
refl 179
law 6639
subst 6624 178 5982 6638 6640
subst 6561 6511 6562 6623 6641
subst 6561 6562 6563 6612 6642
subst 6555 25 5 6560 6643
mp 180 6553 6644
intro 6645
mp 2800 815 6646
intro 6647
gen 6648
mp 117 815 6649
intro 6650
dne 6651
intro 6652
gen 6653
gen 6654
mp 186 6552 6655
intro 6656
spec 140 1 815
+ 123 5
= 6659 18
= 4878 123
= 4745 122
imp 6661 6662
+ 433 17
+ 6664 1
= 6665 8
= 6664 5
imp 6666 6667
all 6668
spec 40 123 815
spec 6669 17 6670
spec 6663 5 6671
+ 4745 17
= 6673 1
+ 1 4362
+ 143 5
= 1 6676
= 6676 1
+ 4664 5
= 6679 1
+ 5 4397
spec 6531 1 6532
spec 32 122 6682
+ 17 4745
= 6684 25
refl 6529
law 6686
subst 6685 123 4397 6076 6687
+ 4664 1
+ 17 138
= 6689 6690
= 169 6528
all 6692
spec 23 5 815
spec 6693 122 6694
spec 6691 1 6695
subst 6680 6529 6681 6688 6696
subst 6680 6681 6675 6683 6697
= 6676 13
refl 169
law 6700
subst 6699 145 4362 4689 6701
subst 6678 6582 6675 6698 6702
subst 6677 169 6675 6703 6701
+ 4397 5
+ 5981 17
= 6706 1
+ 1 145
+ 5 143
= 6709 8
refl 6708
law 6711
subst 6710 145 4362 4689 6712
+ 5981 1
= 6714 6134
spec 22 122 5991
spec 6715 5 6716
subst 6707 6708 6675 6713 6717
= 6673 42
refl 6659
law 6720
subst 6719 123 4397 6076 6721
subst 6674 6705 6675 6718 6722
subst 6674 6675 169 6704 6723
subst 6674 169 18 815 6724
mp 6660 6672 6725
mp 124 6658 6726
intro 6727
mp 142 815 6728
intro 6729
gen 6730
mp 172 815 6731
intro 6732
dne 6733
intro 6734
gen 6735
gen 6736
gen 6737
mp 177 6657 6738
intro 6739
+ 1417 1
= 6741 156
imp 6742 89
all 6743
imp 6744 89
* 725 137
+ 6746 1
= 6747 1417
imp 6748 89
all 6749
imp 6750 89
+ 1135 469
+ 1417 6752
= 6753 156
spec 6749 6752 815
+ 744 64
+ 6746 6756
= 6757 859
+ 725 17
= 1 6759
refl 4889
law 6761
subst 6760 4889 137 815 6762
subst 2318 137 4889 6763 2929
* 6759 5
+ 744 6765
+ 6746 6766
* 6759 1
= 6767 6768
= 1 4745
refl 123
law 6771
subst 6770 123 17 815 6772
subst 310 17 123 6773 3505
= 6767 1
+ 1135 1091
+ 1434 6776
+ 64 6777
* 4889 123
* 6759 4745
= 1 6780
= 6780 1
+ 5 433
* 6783 4397
+ 17 725
* 6785 5981
= 6786 1
+ 64 1135
+ 1434 1091
+ 6788 6789
+ 858 744
+ 4113 1102
+ 6791 6792
= 6793 1
+ 1135 6789
+ 64 6795
+ 744 6792
+ 858 6797
= 6798 5915
+ 4113 1
+ 744 6800
+ 4113 6098
= 6801 6802
spec 6105 1434 6106
spec 6803 1091 6804
refl 6796
law 6806
subst 6799 6795 6777 6805 6807
+ 6791 1
= 6809 6099
+ 749 5
+ 6811 1
+ 749 8
= 6812 6813
all 6814
spec 23 64 815
spec 6815 1135 6816
spec 6810 6789 6817
subst 6794 6796 6778 6808 6818
* 5 4397
* 433 4397
+ 6820 6821
* 17 5981
* 725 5981
+ 6823 6824
= 6825 1
+ 6788 6821
+ 6791 6824
= 6828 6809
= 6824 1
+ 436 1417
+ 1266 6746
= 6832 1
+ 1434 1417
+ 4113 6746
= 6835 6800
= 1921 3999
spec 66 433 815
spec 6837 122 6838
refl 6834
law 6840
subst 6836 1417 1091 6839 6841
+ 1 6746
= 6832 6843
spec 6837 1 6838
refl 6831
law 6846
subst 6844 436 1434 6845 6847
subst 6833 6834 6789 6842 6848
* 725 8
+ 1266 1921
= 6850 6851
spec 5170 1 5171
spec 6852 122 6853
subst 6830 6831 6789 6849 6854
refl 6827
law 6856
subst 6829 6821 6789 6855 6857
+ 1 6824
= 6825 6859
= 6823 1
+ 59 1135
+ 69 744
+ 1 744
= 6863 6864
= 70 977
spec 66 5 815
spec 6866 1 6867
refl 6862
law 6869
subst 6865 59 64 6868 6870
* 122 8
+ 158 316
= 6872 6873
all 6874
spec 74 5 815
spec 6875 1 6876
spec 72 122 6877
subst 6861 6862 6788 6871 6878
refl 6822
law 6880
subst 6860 6820 6788 6879 6881
subst 6826 6827 6790 6858 6882
* 6785 1
+ 70 1921
= 6884 6885
* 145 1
+ 316 59
= 6887 6888
all 6889
spec 80 5 815
spec 6890 433 6891
spec 6886 4397 6892
subst 6787 6822 6790 6883 6893
subst 6787 6790 6778 6819 6894
* 6783 123
* 6785 4745
= 6897 6884
refl 6896
law 6899
subst 6898 123 4397 6076 6900
* 1 4745
= 6780 6902
spec 4469 5 4470
refl 6779
law 6905
subst 6903 4889 6783 6904 6906
subst 6782 6896 6784 6901 6907
subst 6782 6784 6778 6895 6908
subst 6781 6779 6778 6909 6906
+ 1434 1135
+ 64 6911
+ 1091 6912
+ 4113 744
+ 858 6914
+ 1102 6915
= 6916 1
+ 1091 6911
+ 64 6918
+ 1102 6914
+ 858 6920
= 6921 5915
= 6920 1
+ 1091 1135
+ 1434 6924
+ 1102 744
+ 4113 6926
= 6927 6800
+ 1102 1
+ 1 1102
= 6929 6930
spec 15 1091 815
spec 6931 1135 6932
refl 6925
law 6934
subst 6928 6924 6776 6933 6935
+ 1102 6800
+ 4113 6929
= 6937 6938
+ 1215 8
+ 1215 1
+ 5 6941
= 6940 6942
all 6943
spec 34 1091 815
spec 6944 1434 6945
spec 6939 1135 6946
subst 6923 6925 6777 6936 6947
refl 6919
law 6949
subst 6922 6918 6777 6948 6950
+ 1102 5915
+ 858 6929
= 6952 6953
spec 6944 64 6945
spec 6954 6911 6955
subst 6917 6919 6778 6951 6956
* 4889 1
+ 1135 6958
+ 1091 6959
+ 1102 6766
= 6961 6929
= 6766 1
+ 64 1434
+ 1135 6964
+ 858 4113
+ 744 6966
= 6967 1
+ 1135 1434
+ 64 6969
+ 744 4113
+ 858 6971
= 6972 5915
= 6098 6864
spec 15 1135 815
spec 6974 1434 6975
refl 6970
law 6977
subst 6973 6969 6911 6976 6978
spec 6100 1434 6107
subst 6968 6970 6912 6979 6980
= 6766 6098
= 6765 1
* 6783 1
* 6785 5
= 6985 1
+ 59 436
+ 69 1266
= 6988 1
+ 64 436
+ 858 1266
= 6991 5915
refl 6990
law 6993
subst 6992 436 1434 6845 6994
= 6988 5139
refl 6987
law 6997
subst 6996 59 64 6868 6998
subst 6989 6990 6964 6995 6999
spec 6886 1 6892
subst 6986 6987 6964 7000 7001
= 6765 64
refl 6958
law 7004
subst 7003 4889 6783 6904 7005
subst 6983 6984 6964 7002 7006
refl 6959
law 7008
subst 6982 6958 6964 7007 7009
subst 6963 6965 6912 6981 7010
refl 6960
law 7012
subst 6962 6959 6912 7011 7013
+ 1 6766
= 6767 7015
+ 1417 6959
refl 7017
law 7018
subst 7016 1417 1091 6839 7019
subst 6775 6960 6913 7014 7020
subst 6775 6913 6778 6957 7021
subst 6775 6778 6779 6910 7022
subst 6769 123 17 6774 7023
subst 6758 4889 137 6764 7024
mp 6754 6755 7025
intro 7026
mp 6751 815 7027
intro 7028
gen 7029
mp 126 815 7030
intro 7031
dne 7032
mp 6745 815 7033
intro 7034
gen 7035
mp 141 815 7036
intro 7037
dne 7038
intro 7039
intro 7040
gen 7041
gen 7042
gen 7043
gen 7044
mp 168 6740 7045
intro 7046
+ 433 122
+ 7048 1
= 7049 143
imp 7050 89
all 7051
imp 7052 89
+ 725 137
+ 7054 1
= 7055 7048
imp 7056 89
all 7057
imp 7058 89
+ 7048 8
= 7060 143
spec 7057 8 815
+ 7054 18
= 7063 4397
+ 6759 1
= 7063 7065
= 7063 1
+ 122 433
+ 5 7068
+ 1 7069
+ 4889 123
+ 6759 4745
= 1 7072
= 7072 1
+ 6783 4397
+ 6785 5981
= 7076 1
+ 1 7068
+ 5 7078
spec 32 7068 6682
+ 433 4397
+ 5 7081
+ 725 5981
+ 17 7083
= 7084 25
= 7083 1
+ 1 7048
+ 5 7054
= 7088 8
spec 4469 122 4470
refl 7087
law 7091
subst 7089 7048 7068 7090 7092
+ 1096 8
+ 5 4598
= 7094 7095
all 7096
spec 34 433 815
spec 7097 1 7098
spec 4353 122 7099
subst 7086 7087 7078 7093 7100
refl 7082
law 7102
subst 7085 7081 7078 7101 7103
+ 6785 1
+ 17 2783
= 7105 7106
spec 6693 433 6694
spec 7107 4397 7108
subst 7077 7082 7079 7104 7109
subst 7077 7079 7070 7080 7110
+ 6783 123
+ 6785 4745
= 7113 7105
refl 7112
law 7115
subst 7114 123 4397 6076 7116
+ 1 4745
= 7072 7118
refl 7071
law 7120
subst 7119 4889 6783 6904 7121
subst 7074 7112 7075 7117 7122
subst 7074 7075 7070 7111 7123
subst 7073 7071 7070 7124 7121
+ 7068 13
+ 137 725
+ 7127 4821
= 7128 1
+ 1 6783
+ 122 7130
+ 5 6785
+ 137 7132
= 7133 1
+ 122 6783
+ 1 7135
+ 137 6785
+ 5 7137
= 7138 8
+ 137 25
= 7140 6690
spec 6139 5 6140
spec 7141 433 7142
refl 7136
law 7144
subst 7139 7135 7069 7143 7145
spec 6135 6783 6141
subst 7134 7136 7070 7146 7147
+ 433 13
+ 122 7149
+ 725 4821
+ 137 7151
= 7152 138
= 7151 1
+ 1 4889
+ 5 6759
= 7156 8
refl 7155
law 7158
subst 7157 4889 6783 6904 7159
spec 4353 5 7099
subst 7154 7155 7130 7160 7161
refl 7150
law 7163
subst 7153 7149 7130 7162 7164
+ 7127 1
+ 137 2783
= 7166 7167
= 4890 6136
all 7169
spec 23 122 815
spec 7170 433 7171
spec 7168 13 7172
subst 7129 7150 7131 7165 7173
subst 7129 7131 7070 7148 7174
+ 7068 8
+ 7127 18
= 7177 7166
refl 7176
law 7179
subst 7178 8 13 4843 7180
+ 1 18
= 7063 7182
refl 7060
law 7184
subst 7183 7048 7068 7090 7185
subst 7067 7176 7126 7181 7186
subst 7067 7126 7070 7175 7187
subst 7067 7070 7071 7125 7188
subst 7066 123 17 6774 7189
subst 7064 4889 137 6764 7190
mp 7061 7062 7191
intro 7192
mp 7059 815 7193
intro 7194
gen 7195
mp 126 815 7196
intro 7197
dne 7198
mp 7053 815 7199
intro 7200
gen 7201
mp 141 815 7202
intro 7203
dne 7204
intro 7205
intro 7206
gen 7207
gen 7208
gen 7209
gen 7210
mp 155 7047 7211
intro 7212
= 6133 17
spec 2780 8 815
+ 433 18
= 7216 1
= 7216 13
= 1 6664
refl 4745
law 7220
subst 7219 4745 122 815 7221
refl 122
law 7223
subst 2155 122 4745 7222 7224
+ 1 5981
+ 6664 5
= 1 7227
= 7227 1
+ 17 433
+ 7230 5
= 7231 1
+ 5 2915
spec 32 137 6682
+ 17 4889
= 7235 25
spec 4105 1 4106
refl 6134
law 7238
subst 7236 138 2915 7237 7239
+ 7230 1
+ 17 2778
= 7241 7242
spec 6693 137 6694
spec 7243 1 7244
subst 7232 6134 7233 7240 7245
subst 7232 7233 7226 7234 7246
= 7227 13
spec 4105 5 4106
refl 4878
law 7250
subst 7248 4745 5981 7249 7251
subst 7229 6714 7226 7247 7252
subst 7228 4878 7226 7253 7251
+ 137 13
+ 433 4821
= 7256 1
+ 5 6664
= 7258 8
refl 7118
law 7260
subst 7259 4745 5981 7249 7261
spec 4354 1 4355
spec 6138 5 7263
subst 7257 7118 7226 7262 7264
= 7216 2778
refl 6133
law 7267
subst 7266 8 13 4843 7268
subst 7217 7255 7226 7265 7269
subst 7217 7226 4878 7254 7270
subst 7218 4745 122 7225 7271
subst 7217 123 17 6774 7272
mp 7214 7215 7273
intro 7274
mp 2782 815 7275
intro 7276
gen 7277
mp 126 815 7278
intro 7279
dne 7280
mp 5285 815 7281
intro 7282
gen 7283
mp 126 815 7284
intro 7285
dne 7286
intro 7287
intro 7288
gen 7289
gen 7290
gen 7291
mp 136 7213 7292
intro 7293
= 3897 1
spec 116 0 815
= 5339 1
subst 7297 5 1 815 3899
mp 7295 7296 7298
intro 7299
intro 7300
gen 7301
gen 7302
mp 121 7294 7303
intro 7304
spec 110 1 815
mp 3 7306 2456
intro 7307
gen 7308
mp 113 7305 7309
intro 7310
= 5387 1
spec 105 0 815
mp 7312 7313 5391
intro 7314
gen 7315
mp 108 7311 7316
intro 7317
* 1 0
= 7319 0
spec 100 0 815
mul0 1
law 7322
mp 7320 7321 7323
intro 7324
gen 7325
mp 103 7318 7326
intro 7327
spec 95 1 815
spec 56 1 815
mp 56 7329 7330
intro 7331
gen 7332
mp 98 7328 7333
intro 7334
spec 90 51 815
mp 53 7336 6047
intro 7337
gen 7338
mp 93 7335 7339
intro 7340
* 69 203
* 17 231
= 7342 7343
imp 84 7344
all 7345
* 59 0
* 5 7319
= 7347 7348
ind 84
* 69 0
= 7351 1
= 2234 70
= 1 3449
refl 7319
law 7355
subst 7354 7319 0 7323 7356
refl 3449
law 7358
subst 7353 0 7319 7357 7359
= 1 2234
mul0 5
law 7362
subst 7361 3449 0 7363 7359
subst 1845 3449 7348 7360 7364
mul0 59
law 7366
subst 7352 0 7348 7365 7367
mp 7349 7350 7368
* 536 6
= 7370 1
+ 82 69
* 536 5
+ 7373 536
= 7374 1
+ 83 69
* 122 69
+ 7377 536
= 7378 1
+ 59 5
* 17 7380
+ 69 17
* 122 7382
= 7383 316
= 1 5955
mulS 5 1
law 7386
refl 231
law 7388
subst 7385 231 7380 7387 7389
refl 7381
law 7391
subst 7384 7380 231 7390 7392
= 1 7383
* 122 295
+ 7377 316
= 7395 7396
* 137 8
+ 467 469
= 7398 7399
all 7400
spec 74 17 815
spec 7401 59 7402
spec 7397 5 7403
subst 7394 7381 7376 7404 7392
subst 7379 7381 7343 7393 7405
+ 1 536
= 7374 7407
refl 7372
law 7409
subst 7408 82 83 815 7410
subst 7375 7376 7343 7406 7411
mulS 69 1
law 7413
subst 7371 7372 7343 7412 7414
intro 7415
gen 7416
mp 7346 7369 7417
gen 7418
gen 7419
mp 87 7341 7420
intro 7421
* 4853 5
= 7423 1
* 1 18
* 5 4853
= 7426 1
+ 977 64
+ 1135 858
= 7429 1
+ 70 64
+ 158 858
= 7432 2194
spec 66 1 815
spec 65 5 7434
refl 7431
law 7436
subst 7433 64 59 7435 7437
= 7429 6045
spec 65 17 7434
refl 7428
law 7441
subst 7439 977 70 7440 7442
subst 7430 7431 77 7438 7443
* 5 123
+ 1135 59
= 7445 7446
spec 73 17 6054
spec 7447 5 7448
subst 7427 7428 77 7444 7449
* 4853 1
* 1 4853
= 7451 7452
spec 66 18 815
spec 7453 1 7454
subst 7424 7425 77 7450 7455
gen 7456
gen 7457
gen 7458
mp 81 7422 7459
intro 7460
* 17 6196
+ 69 230
= 7462 7463
imp 72 7464
all 7465
* 5 5387
+ 59 3449
= 7467 7468
ind 72
* 17 3897
= 7471 1
= 69 1
+ 59 0
+ 69 0
= 7475 295
refl 7474
law 7477
subst 7476 0 3449 7364 7478
= 1 7475
add0 59
law 7481
subst 7480 7474 59 7482 7478
subst 7473 7474 7468 7479 7483
= 7471 70
refl 7467
law 7486
subst 7485 5387 1 5391 7487
subst 7472 59 7468 7484 7488
mp 7469 7470 7489
* 122 6211
= 7491 1
* 17 9
* 122 6209
= 7494 1
+ 68 17
* 122 18
+ 7497 122
= 7498 1
+ 71 17
+ 536 158
+ 7501 122
= 7502 1
+ 70 17
+ 69 7504
+ 158 122
+ 536 7506
= 7507 537
mulS 17 1
law 7509
subst 5870 230 7504 7510 5872
refl 7505
law 7512
subst 7508 7504 230 7511 7513
+ 7501 1
+ 536 2194
= 7515 7516
+ 2514 1
+ 594 8
= 7518 7519
all 7520
spec 23 69 815
spec 7521 70 7522
spec 7517 17 7523
subst 7503 7505 7463 7514 7524
= 7498 4397
refl 7496
law 7527
subst 7526 68 71 815 7528
subst 7499 7500 7463 7525 7529
mulS 17 8
law 7531
subst 7495 7496 7463 7530 7532
= 7491 316
refl 7462
law 7535
subst 7534 6196 9 6214 7536
subst 7492 7493 7463 7533 7537
intro 7538
gen 7539
mp 7466 7490 7540
gen 7541
gen 7542
mp 75 7461 7543
intro 7544
* 203 5
= 231 7546
imp 65 7547
all 7548
= 7319 48
ind 65
= 3449 1
= 1 2459
spec 49 1 815
refl 48
law 7555
subst 7553 48 0 7554 7556
subst 7552 0 48 7557 7323
mp 7550 7551 7558
= 5955 1
= 7382 1
+ 64 5
* 6 17
= 1 7563
spec 62 1 815
spec 61 5 7565
refl 7546
law 7567
subst 7564 7546 7562 7566 7568
= 7382 42
refl 7380
law 7571
subst 7570 59 64 815 7572
subst 7561 7562 7546 7569 7573
subst 7560 7380 7546 7574 7387
intro 7575
gen 7576
mp 7549 7559 7577
gen 7578
mp 67 7545 7579
intro 7580
* 6 203
+ 231 203
= 7582 7583
imp 61 7584
all 7585
+ 7319 0
= 5636 7587
ind 61
= 5640 1
+ 3449 0
= 1 7591
add0 7319
law 7593
refl 7587
law 7595
subst 7592 7587 7319 7594 7596
subst 1845 7319 7587 7597 7357
subst 7590 0 7587 7598 5644
mp 7588 7589 7599
* 178 6
= 7601 1
+ 2813 178
= 7603 1
+ 60 6
+ 69 5
+ 7606 178
= 7607 1
+ 60 5
s 7609
+ 7606 17
s 7611
= 7612 1
+ 7380 1
s 7614
+ 7382 5
s 7616
= 7617 1
+ 7380 203
+ 7382 6
= 7620 6482
refl 7619
law 7622
subst 7621 7380 231 7390 7623
= 1 7620
addS 7380 1
law 7626
subst 7625 7619 7615 7627 7623
subst 7618 7619 7583 7624 7628
= 7612 203
+ 7606 1
+ 295 5
= 7631 7632
+ 2447 1
+ 537 5
= 7634 7635
all 7636
spec 29 59 815
spec 7637 1 7638
spec 7633 5 7639
refl 7610
law 7641
subst 7630 7609 7614 7640 7642
subst 7613 7615 7583 7629 7643
addS 60 5
law 7645
subst 7608 7610 7583 7644 7646
= 7603 6486
subst 7648 58 60 815 5771
subst 7604 7605 7583 7647 7649
mulS 6 1
law 7651
subst 7602 5769 7583 7650 7652
intro 7653
gen 7654
mp 7586 7600 7655
gen 7656
mp 63 7581 7657
intro 7658
* 51 203
= 7660 203
imp 56 7661
all 7662
* 51 0
= 7664 0
ind 56
mul0 51
law 7667
mp 7665 7666 7668
* 51 6
= 7670 1
+ 55 51
* 51 5
+ 7673 51
= 7674 1
+ 55 0
s 7676
+ 7673 0
s 7678
= 7679 1
s 55
s 7673
= 7682 203
refl 7681
law 7684
subst 7683 55 1 815 7685
= 7679 203
add0 55
law 7688
refl 7677
law 7690
subst 7687 7676 55 7689 7691
subst 7680 7681 203 7686 7692
addS 55 0
law 7694
subst 7675 7677 203 7693 7695
mulS 51 1
law 7697
subst 7671 7672 203 7696 7698
intro 7699
gen 7700
mp 7663 7669 7701
mp 57 7659 7702
intro 7703
= 6043 1
+ 7319 1
+ 3449 5
= 7707 1
= 7707 13
refl 7706
law 7710
subst 7709 7319 0 7323 7711
subst 7708 2 1 2456 7712
mulS 1 0
law 7714
subst 7705 7706 1 7713 7715
gen 7716
mp 54 7704 7717
intro 7718
* 0 203
= 7720 0
imp 49 7721
all 7722
* 0 0
= 7724 0
ind 49
mul0 0
law 7727
mp 7725 7726 7728
* 0 6
= 7730 1
+ 48 0
+ 2459 0
= 7733 1
add0 48
law 7735
subst 7734 48 0 815 7736
mulS 0 1
law 7738
subst 7731 7732 0 7737 7739
intro 7740
gen 7741
mp 7723 7729 7742
mp 50 7719 7743
intro 7744
= 123 25
imp 7746 5879
= 138 8
imp 7748 2533
all 7749
spec 40 17 815
spec 7750 5 7751
spec 7747 1 7752
= 145 1
= 4362 1
spec 14 5 5381
subst 7755 13 8 7756 815
subst 7754 42 8 7757 4400
mp 36 7753 7758
intro 7759
gen 7760
gen 7761
gen 7762
mp 47 7745 7763
intro 7764
+ 17 203
= 7766 6196
imp 7767 37
imp 38 7768
all 7769
= 3897 5387
imp 7771 114
ind 38
subst 7297 5387 1 5391 815
subst 610 3897 1 7774 6500
intro 7775
mp 7772 7773 7776
= 6563 9
inj 25 8
law 7779
+ 122 6
= 7781 1
subst 7782 6196 9 6214 815
= 1 7781
addS 17 1
law 7785
refl 7766
law 7787
subst 7784 7766 6563 7786 7788
subst 6566 7766 9 7783 7789
mp 7778 7780 7790
mp 36 815 7791
intro 7792
intro 7793
gen 7794
mp 7770 7777 7795
gen 7796
gen 7797
mp 41 7765 7798
intro 7799
+ 122 18
= 7801 1
+ 4853 5
= 7803 1
+ 4821 1
+ 4944 1
+ 17 123
= 7806 7807
spec 6693 17 6694
spec 7808 1 7809
= 7803 13
spec 4398 5 4399
refl 19
law 7813
subst 7811 18 4821 7812 7814
subst 7804 7805 31 7810 7815
= 1 7803
+ 4853 1
+ 122 25
= 7818 7819
= 4878 6133
all 7821
spec 23 17 815
spec 7822 5 7823
spec 7820 1 7824
subst 7817 19 20 7825 7814
subst 7802 19 31 7816 7826
gen 7827
gen 7828
gen 7829
mp 35 7800 7830
intro 7831
+ 17 13
+ 145 17
= 1 7834
spec 7822 1 7823
spec 6692 5 7836
refl 26
law 7838
subst 7835 26 7833 7837 7839
= 7801 123
refl 20
law 7842
subst 7841 8 13 4843 7843
subst 7802 7833 26 7840 7844
subst 7804 20 26 7845 7825
gen 7846
gen 7847
gen 7848
mp 30 7832 7849
intro 7850
+ 18 203
+ 17 6196
= 7852 7853
imp 21 7854
all 7855
+ 8 0
+ 5 5387
= 7857 7858
ind 21
+ 18 0
= 7861 1
= 18 25
= 1 3897
refl 5387
law 7865
subst 7864 5387 1 5391 7866
refl 8
law 7868
subst 7863 1 5387 7867 7869
add0 8
law 7871
subst 7862 8 7858 7870 7872
mp 7859 7860 7873
+ 4853 6
= 7875 1
s 19
s 7803
= 7878 1
s 20
s 7801
= 7881 1
+ 17 9
+ 122 6209
= 7884 123
refl 7883
law 7886
subst 7885 9 6196 6217 7887
= 1 7884
addS 17 8
law 7890
subst 7889 7883 7880 7891 7887
subst 7882 7883 7853 7888 7892
= 7878 203
refl 7877
law 7895
subst 7894 19 20 815 7896
subst 7879 7880 7853 7893 7897
addS 18 1
law 7899
subst 7876 7877 7853 7898 7900
intro 7901
gen 7902
mp 7856 7874 7903
gen 7904
gen 7905
mp 24 7851 7906
intro 7907
+ 203 5
= 6196 7909
imp 14 7910
all 7911
= 5387 2
ind 14
= 1 4879
refl 2
law 7916
subst 7915 2 1 2456 7917
subst 7295 1 2 7918 5391
mp 7913 7914 7919
s 13
+ 6 17
= 1 7922
spec 11 1 815
spec 10 5 7924
refl 7909
law 7926
subst 7923 7909 7921 7925 7927
= 6209 203
refl 9
law 7930
subst 7929 8 13 815 7931
subst 6210 7921 7909 7928 7932
subst 6494 9 7909 7933 6214
intro 7934
gen 7935
mp 7912 7920 7936
gen 7937
mp 16 7908 7938
intro 7939
+ 6 203
s 6196
= 7941 7942
imp 10 7943
all 7944
+ 203 0
= 7946 5388
ind 10
+ 6 0
= 7949 1
subst 6435 1 5387 7867 6457
add0 203
law 7952
subst 7950 203 5388 7951 7953
mp 7947 7948 7954
+ 178 6
= 7956 1
s 7
s 6495
= 7959 1
s 9
s 6209
= 7962 203
refl 7961
law 7964
subst 7963 9 6196 6217 7965
= 7959 203
refl 7958
law 7968
subst 7967 7 9 815 7969
subst 7960 7961 7942 7966 7970
addS 6 1
law 7972
subst 7957 7958 7942 7971 7973
intro 7974
gen 7975
mp 7945 7955 7976
gen 7977
mp 12 7940 7978
intro 7979
+ 0 203
= 7981 203
imp 3 7982
all 7983
+ 0 0
= 7985 0
ind 3
add0 0
law 7988
mp 7986 7987 7989
+ 0 6
= 7991 1
s 2
s 4879
= 7994 203
refl 7993
law 7996
subst 7995 2 1 815 7997
addS 0 1
law 7999
subst 7992 7993 203 7998 8000
intro 8001
gen 8002
mp 7984 7990 8003
mp 4 7980 8004"
open Peanis.ReplayBlock
theorem goalOk : allowed Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take Peanis.Theory.pa part0.rest 10
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take Peanis.Theory.pa part1.rest 12
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take Peanis.Theory.pa part2.rest 7
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take Peanis.Theory.pa part3.rest 8
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take Peanis.Theory.pa part4.rest 12
theorem result5 : part5.passed := by decide +kernel
theorem bodyOk : done Peanis.Theory.pa target part5.rest := by decide +kernel
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := 
  finish Peanis.Theory.pa target certificate goalOk
    (link Peanis.Theory.pa target (start certificate) 24 result0
    (link Peanis.Theory.pa target part0.rest 10 result1
    (link Peanis.Theory.pa target part1.rest 12 result2
    (link Peanis.Theory.pa target part2.rest 7 result3
    (link Peanis.Theory.pa target part3.rest 8 result4
    (link Peanis.Theory.pa target part4.rest 12 result5 bodyOk))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (n3 = (Nat.succ 0))))) → (((((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False)) → ((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((n2 * n3) = (n0 * n1)) → False)) → False)) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n2)) → ((∃ n4 : Nat, ((n3 * n4) = n0)) → (n3 = (Nat.succ 0))))) → (((∃ n3 : Nat, ((n2 * n3) = (n0 * n1))) → (∃ n3 : Nat, ((n2 * n3) = n1))) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) → (∃ n3 : Nat, ((n2 * n3) = (n0 * n1))))))))) :=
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
